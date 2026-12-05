/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin
   Győri, Casey Tompkins, Yichen Wang, "The Turán number of the Cartesian product of a star and an
   edge", arXiv:2604.11366v1, https://arxiv.org/abs/2604.11366. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11366.BipartiteBookTwo
public import Papers.arxiv_2604_11366.BipartiteTreeProduct
public import Papers.arxiv_2604_11366.BookTwoMinDegree
public import Papers.arxiv_2604_11366.BookUpperBounds
public import Papers.arxiv_2604_11366.CodegreeHypergraph
public import Papers.arxiv_2604_11366.Defs
public import Papers.arxiv_2604_11366.LowerBounds
public import Papers.arxiv_2604_11366.SpecialFourCycles

/-!
# The Turán Number of the Cartesian Product of a Star and an Edge (`arXiv:2604.11366v1`)

Complete, `sorry`-free Lean 4 formalization of Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin Győri,
Casey Tompkins, and Yichen Wang, *The Turán number of the Cartesian product of a star and an edge*
(`arXiv:2604.11366v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module map

* `Papers.arxiv_2604_11366.Defs`: book-cycle graph $B_t = K_2 \square K_{1, t}$, blow-up
  constructions, common-neighbor codegrees, good $t$-sets, $4$-cycle subgraphs, and auxiliary pair
  graphs $G_{uv}$.
* `Papers.arxiv_2604_11366.CodegreeHypergraph`: Claims 2.2–2.5 (`cla: 211`–`cla: 214`), Lemma 2.1
  (`lem: lower bound of number of C4 for Bt`), and Lemma 2.2
  (`lem: lower bound of number of C4 for Bt on bip`).
* `Papers.arxiv_2604_11366.SpecialFourCycles`: Section 2.3 (Claims 2.6–2.9, Lemma 2.3
  `lem: better lower bound of Bt`) and compiling counterexamples to two intermediate proof steps
  (see `README.md#formalization-notes`).
* `Papers.arxiv_2604_11366.LowerBounds`: Section 2.1 blow-up and random-matching constructions
  giving all lower bounds in Theorems 1.1, 1.4, and 1.5.
* `Papers.arxiv_2604_11366.BookUpperBounds`: Section 3 combinatorial $4 N(C_4, G)$ and
  $8 N(C_4, G)$ upper bounds (Claims 3.5–3.8).
* `Papers.arxiv_2604_11366.BookTwoMinDegree`: Section 3 asymptotic upper bounds — Theorem 1.1
  upper bound, Lemma 3.1 (`lem: with large min degree`), and Theorem 1.2.
* `Papers.arxiv_2604_11366.BipartiteTreeProduct`: Section 4 — Lemma 4.1 (`embedlemma`), Lemma 4.3
  (`generallemma`), Theorem 4.4 (`generalversion`), and Theorem 1.3 / 4.2 for $K_2 \square T$.
* `Papers.arxiv_2604_11366.BipartiteBookTwo`: Section 5 — Lemma 5.1 (`lem: B2 free bipartite`)
  and Theorem 1.5 upper bound on $\mathrm{ex}_{\mathrm{bip}}(n, B_2)$.

## Main results

* `theorem_1_1_odd`, `theorem_1_1_even`: Theorem 1.1 (`upper bound of Bt`).
* `theorem_1_2`: Theorem 1.2 (`thm: upper and lower bound of B2`).
* `theorem_1_3`: Theorem 1.3 (`thm: upper bound of K2 cross Tree`).
* `theorem_1_4_odd`, `theorem_1_4_even`: Theorem 1.4 (`bipartite upper bound of Bt`), paired with
  the $T = K_{1, t}$ specialization of Theorem 1.3.
* `theorem_1_5`: Theorem 1.5 (`thm: bipartite upper and lower bound of B2`).
-/

public section

open scoped SimpleGraph

namespace Papers.arxiv_2604_11366

/-- **Theorem 1.1 (`upper bound of Bt`, odd case)**: for every odd $t \ge 1$ and $\varepsilon > 0$,
eventually in $n$,
$\frac{\sqrt{(t + 1) / 2}}{2} (1 - \varepsilon) n^{3/2} \le \mathrm{ex}(n, B_t)
  \le \frac{\sqrt{t}}{2} (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_1_odd {t : ℕ} (ht : 1 ≤ t) (hodd : Odd t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt (((t : ℝ) + 1) / 2) / 2) * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.extremalNumber n (bookCycleGraph t) : ℝ) ∧
      (SimpleGraph.extremalNumber n (bookCycleGraph t) : ℝ) ≤
        (Real.sqrt (t : ℝ) / 2) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (eventually_extremalNumber_bookCycleGraph_ge_odd ht hodd hε).and
    (eventually_extremalNumber_bookCycleGraph_le ht hε)

/-- **Theorem 1.1 (`upper bound of Bt`, even case $t = 2s$)**: for every $s \ge 1$ and
$\varepsilon > 0$, eventually in $n$,
$\mathrm{evenBookLowerCoeff}(s) (1 - \varepsilon) n^{3/2} \le \mathrm{ex}(n, B_{2s})
  \le \frac{\sqrt{2s}}{2} (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_1_even {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      evenBookLowerCoeff s * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) : ℝ) ∧
      (SimpleGraph.extremalNumber n (bookCycleGraph (2 * s)) : ℝ) ≤
        (Real.sqrt ((2 * s : ℕ) : ℝ) / 2) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (eventually_extremalNumber_bookCycleGraph_ge_even hs hε).and
    (eventually_extremalNumber_bookCycleGraph_le (by omega) hε)

/-- **Theorem 1.2 (`thm: upper and lower bound of B2`)**: for every $\varepsilon > 0$, eventually
in $n$, $\mathrm{ex}(n, B_2) \le \frac{2}{\sqrt{11}} (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_2 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.extremalNumber n (bookCycleGraph 2) : ℝ) ≤
        (2 / Real.sqrt 11) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  eventually_extremalNumber_bookCycleGraph_two_le hε

/-- **Theorem 1.3 (`thm: upper bound of K2 cross Tree`)**: for every finite tree $T$ on $t$
vertices and every $\varepsilon > 0$, eventually in $n$,
$\mathrm{ex}_{\mathrm{bip}}(n, K_2 \square T)
  \le \frac{\sqrt{t - 1}}{2\sqrt{2}} (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_3 {U : Type*} [Fintype U] {T : SimpleGraph U} (hT : T.IsTree)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.bipartiteExtremalNumber n ((⊤ : SimpleGraph (Fin 2)) □ T) : ℝ) ≤
        (Real.sqrt ((Fintype.card U : ℝ) - 1) / (2 * Real.sqrt 2)) * (1 + ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) :=
  eventually_bipartiteExtremalNumber_boxProd_tree_le hT hε

/-- **Theorem 1.4 (`bipartite upper bound of Bt`, odd case)**: for every odd $t \ge 1$ and
$\varepsilon > 0$, eventually in $n$,
$\frac{\sqrt{(t + 1) / 2}}{2\sqrt{2}} (1 - \varepsilon) n^{3/2}
  \le \mathrm{ex}_{\mathrm{bip}}(n, B_t)
  \le \frac{\sqrt{t}}{2\sqrt{2}} (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_4_odd {t : ℕ} (ht : 1 ≤ t) (hodd : Odd t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt (((t : ℝ) + 1) / 2) / (2 * Real.sqrt 2)) * (1 - ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) ∧
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) ≤
        (Real.sqrt (t : ℝ) / (2 * Real.sqrt 2)) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (eventually_bipartiteExtremalNumber_bookCycleGraph_ge_odd ht hodd hε).and
    (eventually_bipartiteExtremalNumber_bookCycleGraph_le t hε)

/-- **Theorem 1.4 (`bipartite upper bound of Bt`, even case)**: for every even $t \ge 1$ and
$\varepsilon > 0$, eventually in $n$,
$\frac{1}{4}\frac{t(t + 2)}{(t + 1)^{3/2}} (1 - \varepsilon) n^{3/2}
  \le \mathrm{ex}_{\mathrm{bip}}(n, B_t)
  \le \frac{\sqrt{t}}{2\sqrt{2}} (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_4_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((1 / 4 : ℝ) * ((t : ℝ) * ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ ((3 : ℝ) / 2))) * (1 - ε) *
          (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) ∧
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph t) : ℝ) ≤
        (Real.sqrt (t : ℝ) / (2 * Real.sqrt 2)) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (eventually_bipartiteExtremalNumber_bookCycleGraph_ge_even ht heven hε).and
    (eventually_bipartiteExtremalNumber_bookCycleGraph_le t hε)

/-- **Theorem 1.5 (`thm: bipartite upper and lower bound of B2`)**: for every $\varepsilon > 0$,
eventually in $n$,
$\frac{2}{3\sqrt{3}} (1 - \varepsilon) n^{3/2}
  \le \mathrm{ex}_{\mathrm{bip}}(n, B_2)
  \le 0.468 (1 + \varepsilon) n^{3/2}$. -/
theorem theorem_1_5 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 / (3 * Real.sqrt 3)) * (1 - ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph 2) : ℝ) ∧
      (SimpleGraph.bipartiteExtremalNumber n (bookCycleGraph 2) : ℝ) ≤
        (468 / 1000 : ℝ) * (1 + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  (eventually_bipartiteExtremalNumber_bookCycleGraph_two_ge hε).and
    (eventually_bipartiteExtremalNumber_bookCycleGraph_two_le hε)

end Papers.arxiv_2604_11366
