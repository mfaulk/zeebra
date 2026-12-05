# #1040 step 1: port cost of the retained #940 parallel symbolic branch

The note is [`docs/research/parallel-symbolic-port-cost.md`](../../docs/research/parallel-symbolic-port-cost.md).

`port_cost.sh [BRANCH] [MAIN] [SCRATCH_WORKTREE]` prints the branch's own change since its fork
point, what `main` changed under the files it edits, which of the names its module is written
against the engine still has, and, given a scratch worktree, the conflicts of a trial merge there.
It counts lines and commits and times nothing.

```sh
git fetch origin feat/940-parallel-symbolic
git worktree add --detach /path/to/scratch origin/main
bash research/1040-port-cost/port_cost.sh origin/feat/940-parallel-symbolic origin/main /path/to/scratch
```
