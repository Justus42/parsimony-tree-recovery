# parsimony-tree-recovery

Does maximum parsimony recover the true evolutionary tree when changes are few?

Maximum parsimony picks the tree that explains the data with the fewest changes. Take a binary tree T with n leaves and
all two-state characters that need exactly k changes on T. Mareike Fischer
([arXiv:2403.01282](https://arxiv.org/abs/2403.01282), Conjecture 2) conjectures that T is the unique most parsimonious
tree for these characters whenever k ≤ (n − 3)/3. This repository tries to prove or refute that conjecture, with proofs in
Lean 4.

**The project has been paused since 24 December 2026.** Its last round looked for new ideas and found none that seemed worth a proof
attempt. It resumes only if the owner decides so. No counterexample to the conjecture is known to us in the range k ≤ (n − 3)/3.

**Status:** the conjecture is open. No mathematician has checked anything here. Proved in Lean, and checked within this project
against Fischer's definitions:

- **All trees, every k ≥ 1:** T is the unique most parsimonious tree whenever n ≥ 4.25k + 12. For large k less is enough:
  n ≥ 3.75k + 130, 3.5k + 200 or 3.25k + 520, which improve on 4.25k + 12 from k = 237, 252 and 509 on.
- **All trees, large k:** for every ε > 0 the same holds whenever n ≥ (3 + ε)k and k is large enough (how large is not known).
- **The whole conjectured range n ≥ 3k + 3, but only some trees:** for every k ≥ 1, T needs strictly fewer changes than
  - every other tree obtained from it by moving a single subtree,
  - every other tree assembled from the same at most six subtrees,
  - every tree obtained from it by moving the two leaves of a cherry (two neighbouring leaves of T) one by one, so that they are
    no longer a cherry. For this cherry J★ (see below) holds as well.
- **Implications only:** the full conjecture follows from any one of three statements, called D, P\* and J★ in this repository.
  All three are open, so this proves no new case. J★ says, roughly, that for n ≥ 3k + 3 T's lead
  over the other tree does not grow, suitably rescaled, when two neighbouring leaves of T are removed from both trees.

See [`STATUS.md`](STATUS.md) (German) for what is claimed but not proved in Lean, and for what is open.

## How this project works

The research is done by AI (Claude Opus 5.6, in some tasks Claude Opus 5.5): one coordinator and several parallel threads,
following the rules in [`PROTOKOLL.md`](PROTOKOLL.md) (German). The repository owner is a physician, not a mathematician. He
starts the project, sets the rules and decides what is published. No mathematician has checked the work.

The project began partly as an experiment in how far such work gets without human intervention. That is no longer a goal, and the
owner's interventions are no longer counted. The outcome will be reported either way.

## License

Apache License 2.0
