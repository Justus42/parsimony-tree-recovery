# parsimony-tree-recovery

Does maximum parsimony recover the true evolutionary tree when changes are few?

Maximum parsimony picks the tree that explains the data with the fewest changes. Take a binary tree T with n leaves and
all two-state characters that need exactly k changes on T. Mareike Fischer
([arXiv:2403.01282](https://arxiv.org/abs/2403.01282), Conjecture 2) conjectures that T is the unique most parsimonious
tree for these characters whenever k ≤ (n − 3)/3. This repository tries to prove or refute that conjecture, with proofs in
Lean 4.

**Status:** the conjecture is open. Proved in Lean, and checked within this project against Fischer's definitions: T is the
unique most parsimonious tree for every k ≥ 1 whenever n ≥ 4.25k + 12, and, for every ε > 0, whenever n ≥ (3 + ε)k and k is
large enough (how large is not known). No mathematician has checked this. See [`STATUS.md`](STATUS.md) (German).

## How this project works

The research is done by AI (Claude Opus 5.6): one coordinator and several parallel threads, following the rules in
[`PROTOKOLL.md`](PROTOKOLL.md) (German). The repository owner is a physician, not a mathematician. He starts the project,
sets the rules and decides what is published. No mathematician has checked the work.

It is also an experiment in how far such a project gets without human intervention. The criteria were fixed before the start,
and the outcome will be reported either way.

## License

Apache License 2.0
