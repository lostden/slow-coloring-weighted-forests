# Weighted slow coloring of forests

[Paper](paper/Grove.pdf) · [TeX](paper/Grove.tex) · [Lean statements](Challenge.lean) · [Metadata](formalization.yaml) · [Finite checks](verify.py)

A path with weights $1,1,2,2,1,1$ has slow-coloring score 13. Its total weight is 8, so the ratio exceeds the familiar $3/2$ for a tree with unit weights. What can replace that bound for arbitrary positive vertex weights?

## Results

Lister scores the weight of a marked set and Painter removes an independent subset. Let $E$ be the value in excess of the total weight $W$. Root the trees of a forest in any way and write $R$ for the sum of the root weights. We prove

$$E \le \min\{W-R,\ (3-\sqrt{5})(W-R/2)\}.$$

The coefficient in the second bound is best possible even on paths. We describe all universal inequalities $E\le aW-bR$ in the range $a\ge 3-\sqrt{5}$. No such inequality can hold for $a<3/4$. The best coefficient of $W$ alone lies between $0.75$ and $3-\sqrt5$.

Equality in the first bound holds exactly when each vertex weighs at least as much as all its children and grandchildren together. Let $K$ be the sum of the positive parts of the violations, measured in units of weight. Then

$$K/16 \le W-R-E \le K.$$

A single pass down the trees decreases the weights to reach equality, preserving every root weight. It loses at most $2K$ in total. At equality on $n\ge 1$ vertices, $W/R\le (F_{n+2}-1)/F_n$, with equality on a Fibonacci path. A family of subcubic trees shows that any universal factor in place of 16 must be at least four. If four works it would imply the sharp bound $E\le 3W/4$.

## Reproduction

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the root of the project.

~~~sh
lake exe cache get
lake build Grove
lake env leanchecker --verbose Grove
python verify.py
~~~

[The project](Grove.lean) uses Lean 4.35.0 and Mathlib. It prints the axioms of twenty-four results. Only propositional extensionality, classical choice and quotient soundness occur among the standard axioms. The proofs in [Grove](Grove/) contain no placeholders. The separate [statement file](Challenge.lean) has intentional placeholders for comparison and is never imported by the proofs. The default build includes both libraries. [comparator.json](comparator.json) identifies the public targets.

A position is a finite set in a type with a parent map. A vertex is a root when its parent is absent or is itself. Present nontrivial parent edges must strictly decrease some natural-valued rank. The inductive predicate in [Value](Grove/Value.lean) states the max-min rule for both players. The chosen excess is uniquely determined by this rule.

| Result | Module | Declaration |
| --- | --- | --- |
| Existence of the game value in excess of the total weight | [Value](Grove/Value.lean) | Grove.has_value |
| Uniqueness of the game value | [Value](Grove/Value.lean) | Grove.unique_value |
| Specification of the chosen excess by the max-min recurrence | [Game](Grove/Game.lean) | Grove.value |
| Monotonicity under inclusion of positions | [Game](Grove/Game.lean) | Grove.mono_game |
| Superadditivity on disjoint positions | [Pair](Grove/Pair.lean) | Grove.serial |
| Restoration of a set of roots | [Peel](Grove/Peel.lean) | Grove.peel |
| The total weight minus root weight bound | [Bound](Grove/Bound.lean) | Grove.baseline |
| The corrected bound for a root of the quadratic | [Bound](Grove/Bound.lean) | Grove.corrected |
| Upper bound on the shortfall by marking a star | [Optimal](Grove/Optimal.lean) | Grove.star_play |
| Lower bound on the shortfall from local violations | [Stability](Grove/Stability.lean) | Grove.stability |
| Equality characterized by coverage of two generations | [Optimal](Grove/Optimal.lean) | Grove.saturation |
| A downward correction keeping every root fixed | [Repair](Grove/Repair.lean) | Grove.repair |
| Necessary cost of every downward correction | [Repair](Grove/Repair.lean) | Grove.cost_lower |
| Finite Fibonacci bound at equality | [Levels](Grove/Levels.lean) | Grove.finite_bound |
| Finite Fibonacci bound with two error terms | [Results](Grove/Results.lean) | Grove.near_bound |
| Realization by weighted paths for each order | [Path](Grove/Path.lean) | Grove.fib_path |
| The explicit smaller root satisfies all required conditions | [Formula](Grove/Formula.lean) | Grove.golden_ratio |
| Universal bound with an explicit radical | [Formula](Grove/Formula.lean) | Grove.main_bound |
| Best coefficient of twice the total weight minus the root weight | [Formula](Grove/Formula.lean) | Grove.sharp_coefficient |
| Admissible affine bounds above the coefficient threshold | [Affine](Grove/Affine.lean) | Grove.affine_criterion |
| A sequence of subcubic trees with a strategy that marks edges | [Binary](Grove/Binary.lean) | Grove.binary_trees |
| Necessary lower bound on the coefficient of total weight | [Binary](Grove/Binary.lean) | Grove.uncorrected |
| Lower bound of four on any uniform stability factor | [Results](Grove/Results.lean) | Grove.factor_obstruction |
| Implication of a stability factor for the uncorrected bound | [Extension](Grove/Extension.lean) | Grove.factor_implies_bound |

The [Python program](verify.py) needs Python 3.10 or newer and only the standard library. It computes the total score by enumerating all nonempty marks and all nonempty independent replies. It checks 17,157 cases on all rooted tree shapes through six vertices with weights in $\{1,2,3\}$ and all Fibonacci paths through order nine. There are 19 equality cases in the first set and the largest positive-denominator ratio $K/(W-R-E)$ there is $11/3$. The program also checks the opening example and its weight correction with exact fractions. These computations are independent of the formal proofs.

## Background and credit

* [Mahoney, Puleo and West](https://doi.org/10.1016/j.disc.2018.01.001) introduced the game with unit weights.
* [Puleo and West](https://doi.org/10.1016/j.dam.2019.02.003) characterized the extremal unweighted forests.
* The [earlier weighted paper](https://github.com/lostden/weighted-slow-coloring/tree/v1.0.0) compares the game with the weighted chromatic sum on all induced subgraphs. The files Grove.Basic and Grove.Value adapt its basic definitions and recurrence arguments under Apache 2.0.

Manas Agarwal directed this project. OpenAI Codex (GPT-6) selected the questions, searched the literature, developed the proofs, wrote the code and Lean formalization and drafted the preprint. This repository is a research preprint. It makes no claim of independent human review or journal acceptance.

The code is available under [Apache 2.0](LICENSE). The paper and its TeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
