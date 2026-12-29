# A sharp threshold for minimum slow coloring of k-trees

[Read the six-page paper](paper/Threshold.pdf) · [TeX source](paper/Threshold.tex) · [Lean statement index](formalization.yaml)

Begin with a clique on **h** vertices and add **c** vertices one at a time, each on a clique of order **h − 1**. These are the (h − 1)-trees of order h + c. Let T(i) = i(i + 1)/2 with T(−1) = 0. In the slow-coloring game Lister scores one point per marked vertex and Painter colors any nonempty independent subset of the mark.

## Results

For h ≥ 2 and c ≥ 5, the minimum score is **T(h) + T(c) exactly when h ≥ T(c − 1)**. Below the threshold it is strictly smaller. Above the threshold the following conditions are equivalent.

* The graph attains the minimum.
* No class of the proper h-coloring has size greater than two.
* Exactly h − c vertices have degree h + c − 1.
* The graph is the join of a clique on h − c vertices with a (c − 1)-tree on 2c vertices having no universal vertex.

By [Gainer-Dewar and Gessel, Proposition 4](https://arxiv.org/abs/1309.1429), this gives as many isomorphism classes of minimizers as ordinary unlabeled trees on c + 1 vertices. The counting step uses their published result outside Lean. The score theorem and the structural tests are proved in Lean.

At h = T(c − 1) every graph satisfying the class-size condition minimizes, but that condition can cease to be necessary. At c = 5 and h = 10 a graph with a class of size five ties with a graph whose largest class has size two. Both score 70.

For c ≤ 4 the minimum is T(h) + c + min(h − 1, T(c − 1)). For c = 5 it is T(h) + 5 + min(h, 10). The paper does not give the full minimum below the threshold for c ≥ 6 or classify all ties at the threshold.

This addresses part of [Dylan Ireland, Question 7.2](https://hexagonmath.org/2612.07336). The case of 2-trees for all orders is treated [separately](https://github.com/lostden/slow-coloring-two-trees/releases/tag/v1.0.0).

## Check the proofs

Use [elan](https://github.com/leanprover/elan) and the pinned Lean 4.35.0 and Mathlib versions. Run these commands at the project root.

```sh
lake exe cache get
lake build DenseTrees
lake env leanchecker --verbose DenseTrees
```

[DenseTrees.lean](DenseTrees.lean) prints the axioms for each of the 15 targets. All depend only on `propext`, `Classical.choice` and `Quot.sound`. The solution has no proof holes and never imports [Challenge.lean](Challenge.lean). That file is an independent list of statements for comparison, with 15 intentional placeholders. Building it separately with `lake build Challenge` produces expected warnings. [comparator.json](comparator.json) selects the targets.

In the code the graph type has a symmetric loopless adjacency relation and a position is a finite set of vertices. The parameter `t` is c, and `KTree G h S` uses clique order h. A `Win` strategy guarantees an excess over the number of vertices. `Price`, `Exact` and `Minimum` concern the total score. The existence and uniqueness theorem and the recursion connect these definitions to equation (1).

| Lean declaration in namespace `Dense` | Manuscript |
|---|---|
| [`exists_score`](DenseTrees/GameValue.lean) | Game convention |
| [`recurrence`](DenseTrees/GameValue.lean) | Equation (1) |
| [`KTree.colouring`](DenseTrees/Colour.lean) | Section 2 |
| [`Price.paired`](DenseTrees/Paired.lean) | The paired upper bound |
| [`Frame.paired_lower`](DenseTrees/Short.lean) | The paired lower bound |
| [`Frame.long_lower`](DenseTrees/Long.lean) | The large-class lower bound |
| [`Frame.large`](DenseTrees/Boundary.lean) | The strengthened lower bound |
| [`split_below`](DenseTrees/Fan.lean) | Strictness below the threshold |
| [`threshold_iff`](DenseTrees/Threshold.lean) | Theorem 1 |
| [`minimizing_trees`](DenseTrees/Threshold.lean) | Theorem 1 and Section 5 |
| [`small_minimum`](DenseTrees/Threshold.lean) | Theorem 2 |
| [`five_minimum`](DenseTrees/Five.lean) | Theorem 2 |
| [`boundary_tie`](DenseTrees/Five.lean) | Theorem 1 |
| [`count_criterion`](DenseTrees/Universal.lean) | Section 5, degree criterion |
| [`core_criterion`](DenseTrees/Core.lean) | Section 5, structural characterization |

## Finite checks

Run `python verify.py` with Python 3.10 or later and the standard library. It checks 2,314 construction histories through seven vertices, compares two game solvers on 300 combinations of base graph and clique, reproduces Table 1 and checks the six ordinary tree shapes for c = 5 at h = 11. The enumeration includes distinct histories yielding isomorphic graphs. The Lean arguments do not use the numerical outputs.

## Provenance

Manas Agarwal directed the research project. OpenAI Codex (GPT-6) selected the question, searched for prior work, developed the arguments, implemented the code and Lean proofs, and drafted the paper. This release is a preprint and computational research record. It carries no claim of peer review or independent priority certification.

The earlier results of Mahoney, Puleo and West, Graves, Ireland, and Gainer-Dewar and Gessel are cited in the paper and [formalization.yaml](formalization.yaml). Portions of the Lean game, isolated-vertex and book proofs were adapted from the [companion project](https://github.com/lostden/slow-coloring-two-trees/tree/v1.0.0) under Apache 2.0. This version changes the namespace, adds a total-score formulation and uses the adapted lemmas in the threshold proof.

Code is available under [Apache 2.0](LICENSE). The manuscript and PDF are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
