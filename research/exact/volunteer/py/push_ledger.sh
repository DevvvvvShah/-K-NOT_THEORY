#!/usr/bin/env bash
# Commit what changed under PATH in the ledger checkout DIR and push it to BRANCH.
#
#   push_ledger.sh DIR BRANCH MESSAGE PATH [-- REGEN-COMMAND...]
#
# Several vol-collect runs can push at the same time, so a push can be refused. Then this script
# fetches the new tip of BRANCH and makes our one commit again on top of it. A collect only adds lines
# to the ndjson files, so exactly the lines that our commit added are appended to the files of the new
# tip. This is not a git merge on purpose: an epoch seal removes rows from active.ndjson, and a union
# merge puts the removed rows back. Other files are taken from our commit; state.json and status.json
# are then wrong, so REGEN-COMMAND (the transition) runs again and its output goes into the same commit.
#
# Exit status: 0 if the commit is on BRANCH (or there was nothing to commit); 1 if the push never
# succeeded. The caller must let the job fail then, so that nobody is told "accepted" for nothing.
set -euo pipefail
dir=$1; branch=$2; msg=$3; path=$4; shift 4
[ "${1:-}" = "--" ] && shift
tries=${PUSH_TRIES:-6}
pause() { sleep "${PUSH_PAUSE:-$(( (RANDOM % 4) + 1 ))}"; }   # a random wait, so that two collects do not collide again
cd "$dir"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

replay() {  # replay BASE OURS: apply what the commit OURS changed since BASE to the checked-out tip
  local f
  while IFS= read -r f; do
    if [[ $f == *.ndjson ]]; then
      git show "$1:$f" > "$tmp/base" 2>/dev/null || : > "$tmp/base"
      git show "$2:$f" > "$tmp/ours" 2>/dev/null || : > "$tmp/ours"
      if grep -Fxvf "$tmp/ours" "$tmp/base" > /dev/null; then
        echo "error: our commit removes lines from $f; only appended lines can be replayed" >&2
        return 1
      fi
      mkdir -p "$(dirname "$f")"
      touch "$f"
      { grep -Fxvf "$tmp/base" "$tmp/ours" || true; } | { grep -Fxvf "$f" || true; } > "$tmp/new"
      cat "$tmp/new" >> "$f"
      git add -- "$f"
    elif git cat-file -e "$2:$f" 2>/dev/null; then
      git checkout -q "$2" -- "$f"
    else
      git rm -q --ignore-unmatch -- "$f"
    fi
  done < <(git diff --name-only --no-renames "$1" "$2")
}

git add -A -- "$path"
if git diff --cached --quiet; then
  echo "nothing to commit"
  exit 0
fi
git commit -q -m "$msg"

for i in $(seq 1 "$tries"); do
  if git push -q origin "HEAD:$branch"; then
    echo "pushed (attempt $i)"
    exit 0
  fi
  echo "push refused (attempt $i of $tries)"
  if [ "$i" -ge "$tries" ]; then break; fi
  git fetch -q --depth 1 origin "$branch"
  # Both commits are present in a shallow clone too: HEAD~1 is the tip that our commit was made on.
  base=$(git rev-parse HEAD~1)
  ours=$(git rev-parse HEAD)
  git reset -q --hard "origin/$branch"
  replay "$base" "$ours"
  if git diff --cached --quiet; then
    echo "our commit is already part of $branch"
    exit 0
  fi
  git commit -q -C "$ours"
  if [ "$#" -gt 0 ]; then
    "$@"
    git add -A -- "$path"
    git commit -q --amend --no-edit
  fi
  pause
done
echo "error: the ledger push did not succeed after $tries attempts" >&2
exit 1
