# Four-cycles in round-robin schedules

This repository contains the Lean 4 proofs for *Four-cycles in round-robin schedules and a conjecture on one-factorizations*.

Can the rounds of a tournament be arranged so that every two consecutive rounds split the teams into groups of four, with each team playing two different opponents in its group? We require this even for the last round followed by the first.

**For a round robin with at least four teams, this is possible exactly when the number of teams is divisible by four.** In graph terms, the complete graph admits a cyclically ordered one-factorization in which each pair of consecutive factors has a union consisting of disjoint four-cycles. This resolves the conjecture following Corollary 5.4 of [Dinitz, Dukes and Stinson (2005)](https://doi.org/10.37236/1898).

## Check the proof

The entire formalization is in [FourCycles.lean](FourCycles.lean). It uses only Lean's default imports and requires no Mathlib or external data.

With [Elan](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/) installed, open a terminal in this directory and run

```sh
lean --version
lean -j1 -DElab.async=false FourCycles.lean
```

The [toolchain file](lean-toolchain) selects [Lean 4.33.0](https://github.com/leanprover/lean4/releases/tag/v4.33.0). A successful check exits with status zero. The file includes nine `#print axioms` commands. The recorded check used Lean 4.33.0 compiled to WebAssembly and reported only `propext`, `Classical.choice` and `Quot.sound` across these declarations.

## Find a result

| Paper | Lean declaration | What it proves |
| --- | --- | --- |
| Theorem 1 | [`FourCycles.spectrum`](FourCycles.lean#L2158) | The cyclic four-cycle criterion, including the last-to-first transition. |
| Theorem 5 | [`FourCycles.Season.single_court`](FourCycles.lean#L4316) | For even team counts of at least four, both the games-played difference and the rest difference can be one exactly when four divides the team count. |
| Theorem 5, repeated seasons | [`FourCycles.Season.repeating_fair`](FourCycles.lean#L4295) | A schedule can repeat indefinitely while preserving the rest condition across seasons. |
| Proposition 6 | [`FourCycles.Season.sharing`](FourCycles.lean#L4267) | Given compatible successive rounds, games can be ordered so that each team's counts of longer and shorter rests differ by at most four in one season. |
| Eight-team example | [`FourCycles.Example.table`](FourCycles.lean#L4397) and [`FourCycles.Example.imbalance`](FourCycles.lean#L4391) | The displayed schedule satisfies the timing conditions and has the stated rest imbalances. |

## How the proofs relate to the paper

The formalization gives an explicit cyclic order in the exceptional case where the odd parameter is greater than three and divisible by three. The paper instead completes a collection of paths to a Hamilton cycle. For the single-court obstruction, Lean uses a parity argument and also verifies the paper's counting recurrence separately.

The order-12 construction comes from Figure 1 of Jeffrey H. Dinitz, Peter Dukes and Douglas R. Stinson, [*Sequentially Perfect and Uniform One-Factorizations of the Complete Graph*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r1), Electronic Journal of Combinatorics 12 (2005), R1.

## AI disclosure

A human proposed the sports-related research direction and requested formal verification. OpenAI Codex developed the construction, proofs, manuscript and Lean formalization. Additional AI agents reviewed the arguments and contributed to verification.
