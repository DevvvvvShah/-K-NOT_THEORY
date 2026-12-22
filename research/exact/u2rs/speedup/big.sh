T="-tau 1 -tauz 1 -tauax 1"; P="--preset rcPlane -stair -face -plane4 -aotp -crank -cycleaf $T -ax1d -hk 5 -hkw -pre1"; R="-perm affine-phi-v1 -range 6 30"
timeout 1700 ./r.sh b44base 44 --preset rcMain $R &
( export LIBM=6 LIBK=2 LIBS=4 SELF=1; timeout 1700 ./r.sh b44prime 44 $P -walk 8 28 $R; ONEMAX=1 timeout 1700 ./r.sh b44om 44 $P -walk 8 28 $R; timeout 1700 ./r.sh b44lean 44 --preset rcMain $T -face -cycleaf -walk 8 28 $R ) &
wait
