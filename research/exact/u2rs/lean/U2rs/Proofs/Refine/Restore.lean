import U2rs.Proofs.Refine.Restore.Part1
import U2rs.Proofs.Refine.Restore.Part2
import U2rs.Proofs.Refine.Restore.Part3

/-! # Every `ok` run of the search restores its state

`tests_frame`: the frame of `step_tests` (`Main.TestsFrame`), from any clean state of the campaign.
`treeFacts`: `step_body`, `dfs`, `dfs_from` restore the state and keep the walk rows of the nodes above. -/
