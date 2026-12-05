module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AmalgamationDetachment
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.SimpleGraph.WaleckiCycleDecomp
public import PaperLib.Combinatorics.GraphFactor.Multigraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# New-Color Prerequisites, Division-Algorithm Bounds, and Bipartite Block $G_2$

This module formalizes the background decomposition results, Euclidean division bounds, and the
colored bipartite multigraph block $G_2$ on $\mathrm{Fin}\,n_1 \oplus \mathrm{ZMod}\,m$ used in
the new-color amalgamation construction for $2t_1 < t_2 < 4t_1$ with odd color-incidence parameter
$b \ge 3$ in Stacie Baumann, Mika Olufemi, and Stafford Yerger, *"Embedding equitable
$(s,p)$-edge-colorings of $K_n$"* (`arXiv:2610.07546v1`). All declarations in this module depend
only on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.07546».twoCompleteGraph_cycleDecomposition`,
  `Papers.«arxiv-2610.07546».doubleComplete_simpleCycleDecomposition`,
  `Papers.«arxiv-2610.07546».counterexample_kdecomp_fin_two`: decomposition of $2K_n$ into $n$
  cycles of length $n - 1$ for $n \ge 3$ (multigraph) and $n \ge 4$ (simple cycles), together
  with the $n = 2$ impossibility counterexample.
* `Papers.«arxiv-2610.07546».exists_oneFactorization_completeGraph`,
  `Papers.«arxiv-2610.07546».exists_twoFactorization_regular`: $1$-factorization of even-order
  complete graphs and Petersen's $2$-factorability theorem for finite $2k$-regular multigraphs.
* `Papers.«arxiv-2610.07546».divQuotientA`, `Papers.«arxiv-2610.07546».divRemainderR`,
  `Papers.«arxiv-2610.07546».g4CycleCopies`, `Papers.«arxiv-2610.07546».even_m_and_four_le`,
  `Papers.«arxiv-2610.07546».divalg_eq_and_lt`, `Papers.«arxiv-2610.07546».three_le_quotient_a`,
  `Papers.«arxiv-2610.07546».quotient_a_le_sq_sub_one`,
  `Papers.«arxiv-2610.07546».even_case_arith`, `Papers.«arxiv-2610.07546».odd_case_arith`:
  division-algorithm bounds and parity invariants for $n_1 b = a(m - 1) + r$.
* `Papers.«arxiv-2610.07546».g2Target`, `Papers.«arxiv-2610.07546».g2Color`,
  `Papers.«arxiv-2610.07546».g2Graph`: the colored bipartite multigraph block $G_2$ and its
  loop-freeness, pairwise edge multiplicities, and color-degree formulas.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Subsection 3.3 background results
(`\label{Kdecomp}`, `\label{1factKn}`, `\label{petersen}`), division-algorithm equations
(`\label{divalg}`, `\label{a>2}`), and step (ii) constructing $G_2$ (`L1112–1322`).
-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2610_07546

/-! ### Background Decomposition Theorems -/

/-- Decomposition of the doubled complete multigraph $2K_n$ on `Fin n` ($n \ge 3$) into $n$
edge-disjoint cycles of length $n - 1$, one avoiding each vertex. -/
theorem twoCompleteGraph_cycleDecomposition {n : ℕ} (hn : 3 ≤ n) :
    ∃ H : Fin n → Graph (Fin n) (Sym2 (Fin n) × Fin 2),
      (∀ p, H p ≤s Graph.twoCompleteGraph (Fin n)) ∧
      Pairwise (Disjoint on fun p ↦ E(H p)) ∧
      (⋃ p, E(H p)) = E(Graph.twoCompleteGraph (Fin n)) ∧
      ∀ p, ∃ (u : Fin n) (w : (H p).Walk u u),
        w.IsCycle ∧ w.length = n - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        {e | e ∈ w.edges} = E(H p) := by
  simpa only [Fintype.card_fin] using
    Graph.exists_doubleComplete_cycleDecomposition_of_three_le (V := Fin n) (by simpa using hn)

/-- Simple-graph cycle double cover of $K_n$ on `Fin n` ($n \ge 4$) by $n$ simple cycles of
length $n - 1$, one avoiding each vertex. -/
theorem doubleComplete_simpleCycleDecomposition {n : ℕ} (hn : 4 ≤ n) :
    ∃ C : Fin n → SimpleGraph (Fin n),
      (∀ p, ∃ (u : Fin n) (w : (C p).Walk u u),
        w.IsCycle ∧ w.length = n - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        ∀ x y, (C p).Adj x y ↔ s(x, y) ∈ w.edges) ∧
      (∀ p, (C p).neighborSet p = ∅) ∧
      (∀ p q, q ≠ p → ((C p).neighborSet q).encard = 2) ∧
      (∀ ⦃u v : Fin n⦄, u ≠ v → {p : Fin n | (C p).Adj u v}.ncard = 2) := by
  simpa only [Fintype.card_fin] using
    SimpleGraph.exists_doubleComplete_cycleDecomposition (V := Fin n) (by simpa using hn)

/-- Counterexample at $n = 2$: the doubled complete multigraph $2K_2$ on `Fin 2` admits no
decomposition into cycles of length $2 - 1 = 1$, since $2K_2$ is loopless whereas any cycle of
length $1$ is a loop. -/
theorem counterexample_kdecomp_fin_two :
    ¬ ∃ H : Fin 2 → Graph (Fin 2) (Sym2 (Fin 2) × Fin 2),
      (∀ p, H p ≤s Graph.twoCompleteGraph (Fin 2)) ∧
      Pairwise (Disjoint on fun p ↦ E(H p)) ∧
      (⋃ p, E(H p)) = E(Graph.twoCompleteGraph (Fin 2)) ∧
      ∀ p, ∃ (u : Fin 2) (w : (H p).Walk u u),
        w.IsCycle ∧ w.length = 2 - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        {e | e ∈ w.edges} = E(H p) := by
  simpa only [Fintype.card_fin] using Graph.not_exists_doubleComplete_cycleDecomposition_fin_two

/-- Every complete graph $K_n$ of even order admits a $1$-factorization into $n - 1$
edge-disjoint $1$-factors. -/
theorem exists_oneFactorization_completeGraph {n : ℕ} (hn : Even n) :
    ∃ H : Fin (n - 1) → SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin n)).IsKFactorization 1 H := by
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card (V := Fin n)
    (by simpa only [Fintype.card_fin] using hn)
  exact ⟨H ∘ Fin.castOrderIso (by simp),
    hH.comp_equiv (Fin.castOrderIso (by simp)).toEquiv⟩

/-- Petersen's $2$-factorization theorem: every finite $2k$-regular multigraph is
`(k, 2)`-factorable into `k` edge-disjoint `2`-factors. -/
theorem exists_twoFactorization_regular {α β : Type*} (G : Graph α β) [Finite V(G)]
    [Finite E(G)] {k : ℕ} (hdeg : ∀ x ∈ V(G), G.degree x = 2 * k) :
    G.IsKFactorable k 2 :=
  Graph.isKFactorable_two_of_degree_eq_two_mul fun v ↦ hdeg v.1 v.2

/-! ### Division-Algorithm Arithmetic for $2t_1 < t_2 < 4t_1$ -/

/-- Quotient $a = (n_1 b) / (m - 1)$ in the division algorithm $n_1 b = a(m - 1) + r$ for
$n_1 = 2t_1 b + 1$ and $m = 2t_2 - 2t_1$. -/
def divQuotientA (t₁ t₂ b : ℕ) : ℕ :=
  ((2 * t₁ * b + 1) * b) / (2 * t₂ - 2 * t₁ - 1)

/-- Unfolding characterization of `divQuotientA`. -/
theorem divQuotientA_def (t₁ t₂ b : ℕ) :
    divQuotientA t₁ t₂ b = ((2 * t₁ * b + 1) * b) / (2 * t₂ - 2 * t₁ - 1) := by
  rfl

/-- Remainder $r = (n_1 b) \bmod (m - 1)$ in the division algorithm $n_1 b = a(m - 1) + r$ for
$n_1 = 2t_1 b + 1$ and $m = 2t_2 - 2t_1$. -/
def divRemainderR (t₁ t₂ b : ℕ) : ℕ :=
  ((2 * t₁ * b + 1) * b) % (2 * t₂ - 2 * t₁ - 1)

/-- Unfolding characterization of `divRemainderR`. -/
theorem divRemainderR_def (t₁ t₂ b : ℕ) :
    divRemainderR t₁ t₂ b = ((2 * t₁ * b + 1) * b) % (2 * t₂ - 2 * t₁ - 1) := by
  rfl

/-- Number of copies $\lambda = (b^2 - (a + 1))/2$ (when $a$ is even) or $(b^2 - (a + 2))/2$
(when $a$ is odd) of the Walecki $(m - 1)$-cycle family used in block $G_4$. -/
def g4CycleCopies (t₁ t₂ b : ℕ) : ℕ :=
  (b ^ 2 - (if Even (divQuotientA t₁ t₂ b) then divQuotientA t₁ t₂ b + 1
    else divQuotientA t₁ t₂ b + 2)) / 2

/-- Unfolding characterization of `g4CycleCopies`. -/
theorem g4CycleCopies_def (t₁ t₂ b : ℕ) :
    g4CycleCopies t₁ t₂ b =
      (b ^ 2 - (if Even (divQuotientA t₁ t₂ b) then divQuotientA t₁ t₂ b + 1
        else divQuotientA t₁ t₂ b + 2)) / 2 := by
  rfl

/-- Basic bounds on the new-color count $m = 2t_2 - 2t_1$ when $2t_1 < t_2 < 4t_1$: $m$ is even,
$4 \le m$, and $s_1 = 2t_1 + 1 \le m - 1$. -/
theorem even_m_and_four_le {t₁ t₂ : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁) :
    Even (2 * t₂ - 2 * t₁) ∧ 4 ≤ 2 * t₂ - 2 * t₁ ∧ 2 * t₁ + 1 ≤ 2 * t₂ - 2 * t₁ - 1 := by
  refine ⟨⟨t₂ - t₁, by omega⟩, by omega, by omega⟩

/-- Euclidean division identity $n_1 b = a(m - 1) + r$ and remainder bound $r \le m - 2$. -/
theorem divalg_eq_and_lt {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁) :
    (2 * t₁ * b + 1) * b =
        divQuotientA t₁ t₂ b * (2 * t₂ - 2 * t₁ - 1) + divRemainderR t₁ t₂ b ∧
      divRemainderR t₁ t₂ b ≤ 2 * t₂ - 2 * t₁ - 2 := by
  rw [divQuotientA_def, divRemainderR_def]
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have hpos : 0 < 2 * t₂ - 2 * t₁ - 1 := by omega
  have hlt : ((2 * t₁ * b + 1) * b) % (2 * t₂ - 2 * t₁ - 1) < 2 * t₂ - 2 * t₁ - 1 :=
    Nat.mod_lt _ hpos
  have hdiv := Nat.div_add_mod ((2 * t₁ * b + 1) * b) (2 * t₂ - 2 * t₁ - 1)
  refine ⟨by nlinarith, by omega⟩

/-- Lower bound $a \ge 3$ ($a > 2$) on the quotient $a = (n_1 b) / (m - 1)$ when
$2t_1 < t_2 < 4t_1$ and $b \ge 3$. -/
theorem three_le_quotient_a {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) : 3 ≤ divQuotientA t₁ t₂ b := by
  rw [divQuotientA_def, Nat.le_div_iff_mul_le (by omega)]
  have h1 : 3 * (2 * t₂ - 2 * t₁ - 1) ≤ 18 * t₁ + 3 := by omega
  have hb9 : 9 ≤ b * b := Nat.mul_le_mul hb hb
  have h2 : 18 * t₁ + 3 ≤ 2 * t₁ * (b * b) + b := by nlinarith
  have h3 : 2 * t₁ * (b * b) + b = (2 * t₁ * b + 1) * b := by ring
  omega

/-- Upper bound $a \le b^2 - 1$ on the quotient $a = (n_1 b) / (m - 1)$ when
$2t_1 < t_2 < 4t_1$ and $b \ge 3$. -/
theorem quotient_a_le_sq_sub_one {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) : divQuotientA t₁ t₂ b ≤ b ^ 2 - 1 := by
  have hs₁ : 2 * t₁ + 1 ≤ 2 * t₂ - 2 * t₁ - 1 := (even_m_and_four_le ht₁₂ ht₂₁).2.2
  have hpos : 0 < 2 * t₂ - 2 * t₁ - 1 := by omega
  have hlt : divQuotientA t₁ t₂ b < b ^ 2 := by
    rw [divQuotientA_def, Nat.div_lt_iff_lt_mul hpos]
    nlinarith
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  omega

/-- Parity and positivity invariants when $a$ is even for odd $b \ge 3$. -/
theorem even_case_arith {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b)
    (hb_odd : Odd b) (ha : Even (divQuotientA t₁ t₂ b)) :
    Odd (divRemainderR t₁ t₂ b) ∧
      Even (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 1) ∧
      divQuotientA t₁ t₂ b + 1 ≤ b ^ 2 ∧
      Even (b ^ 2 - (divQuotientA t₁ t₂ b + 1)) := by
  obtain ⟨hdiv, hr_le⟩ := divalg_eq_and_lt (b := b) ht₁₂ ht₂₁
  have ha_le := quotient_a_le_sq_sub_one ht₁₂ ht₂₁ hb
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  rcases hb_odd with ⟨kb, rfl⟩
  rcases ha with ⟨ka, hka⟩
  have hm1_odd : Odd (2 * t₂ - 2 * t₁ - 1) := ⟨t₂ - t₁ - 1, by omega⟩
  rcases hm1_odd with ⟨km, hkm⟩
  have hprod : (ka + ka) * (2 * km + 1) = 2 * (ka * (2 * km + 1)) := by ring
  have hlhs : (2 * t₁ * (2 * kb + 1) + 1) * (2 * kb + 1) =
      2 * (2 * t₁ * (2 * kb + 1) * kb + t₁ * (2 * kb + 1) + kb) + 1 := by ring
  have hr_odd : Odd (divRemainderR t₁ t₂ (2 * kb + 1)) := by
    rw [Nat.odd_iff]
    have hdiv' : 2 * (2 * t₁ * (2 * kb + 1) * kb + t₁ * (2 * kb + 1) + kb) + 1 =
        2 * (ka * (2 * km + 1)) + divRemainderR t₁ t₂ (2 * kb + 1) := by
      simpa [hka, hkm, hprod, hlhs] using hdiv
    omega
  rcases hr_odd with ⟨kr, hkr⟩
  have hb2_eq : (2 * kb + 1) ^ 2 = 4 * kb ^ 2 + 4 * kb + 1 := by ring
  refine ⟨⟨kr, hkr⟩, ⟨t₂ - t₁ - kr - 1, by omega⟩, by omega,
    ⟨2 * kb ^ 2 + 2 * kb - ka, by omega⟩⟩

/-- Parity and positivity invariants when $a$ is odd for odd $b \ge 3$. -/
theorem odd_case_arith {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁) (hb : 3 ≤ b)
    (hb_odd : Odd b) (ha : Odd (divQuotientA t₁ t₂ b)) :
    Even (divRemainderR t₁ t₂ b) ∧
      Even (2 * t₂ - 2 * t₁ - divRemainderR t₁ t₂ b - 2) ∧
      divQuotientA t₁ t₂ b + 2 ≤ b ^ 2 ∧
      Even (b ^ 2 - (divQuotientA t₁ t₂ b + 2)) := by
  obtain ⟨hdiv, hr_le⟩ := divalg_eq_and_lt (b := b) ht₁₂ ht₂₁
  have ha_le := quotient_a_le_sq_sub_one ht₁₂ ht₂₁ hb
  have hm : 4 ≤ 2 * t₂ - 2 * t₁ := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  rcases hb_odd with ⟨kb, rfl⟩
  rcases ha with ⟨ka, hka⟩
  have hm1_odd : Odd (2 * t₂ - 2 * t₁ - 1) := ⟨t₂ - t₁ - 1, by omega⟩
  rcases hm1_odd with ⟨km, hkm⟩
  have hprod : (2 * ka + 1) * (2 * km + 1) = 2 * (2 * ka * km + ka + km) + 1 := by ring
  have hlhs : (2 * t₁ * (2 * kb + 1) + 1) * (2 * kb + 1) =
      2 * (2 * t₁ * (2 * kb + 1) * kb + t₁ * (2 * kb + 1) + kb) + 1 := by ring
  have hr_even : Even (divRemainderR t₁ t₂ (2 * kb + 1)) := by
    rw [Nat.even_iff]
    have hdiv' : 2 * (2 * t₁ * (2 * kb + 1) * kb + t₁ * (2 * kb + 1) + kb) + 1 =
        (2 * (2 * ka * km + ka + km) + 1) + divRemainderR t₁ t₂ (2 * kb + 1) := by
      simpa [hka, hkm, hprod, hlhs] using hdiv
    omega
  rcases hr_even with ⟨kr, hkr⟩
  have hb2_eq : (2 * kb + 1) ^ 2 = 4 * kb ^ 2 + 4 * kb + 1 := by ring
  refine ⟨⟨kr, hkr⟩, ⟨t₂ - t₁ - kr - 1, by omega⟩, by omega,
    ⟨2 * kb ^ 2 + 2 * kb - ka - 1, by omega⟩⟩

/-- Exact doubling identity for `g4CycleCopies`:
$2\lambda = b^2 - (a + 1)$ when $a$ is even and $b^2 - (a + 2)$ when $a$ is odd. -/
theorem two_mul_g4CycleCopies {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁)
    (hb : 3 ≤ b) (hb_odd : Odd b) :
    2 * g4CycleCopies t₁ t₂ b =
      b ^ 2 - (if Even (divQuotientA t₁ t₂ b) then divQuotientA t₁ t₂ b + 1
        else divQuotientA t₁ t₂ b + 2) := by
  rw [g4CycleCopies_def]
  split_ifs with ha
  · exact Nat.mul_div_cancel' (even_case_arith ht₁₂ ht₂₁ hb hb_odd ha).2.2.2.two_dvd
  · have ha_odd : Odd (divQuotientA t₁ t₂ b) := Nat.not_even_iff_odd.mp ha
    exact Nat.mul_div_cancel' (odd_case_arith ht₁₂ ht₂₁ hb hb_odd ha_odd).2.2.2.two_dvd

/-! ### Block $G_2$: Colored Bipartite Multigraph on $\mathrm{Fin}\,n_1 \oplus \mathrm{ZMod}\,m$ -/

/-- Endpoint in `ZMod m` of the $j$-th edge ($j \in \mathrm{Fin}\,b$) of new color $p$ incident
to old vertex $x_i$ ($i \in \mathrm{Fin}\,n_1$) in block $G_2$. -/
def g2Target (m b : ℕ) (p : ZMod m) {n₁ : ℕ} (i : Fin n₁) (j : Fin b) : ZMod m :=
  p + ((((j.1 + i.1 * b) % (m - 1) + 1 : ℕ)) : ZMod m)

/-- Unfolding characterization of `g2Target`. -/
theorem g2Target_def (m b : ℕ) (p : ZMod m) {n₁ : ℕ} (i : Fin n₁) (j : Fin b) :
    g2Target m b p i j = p + ((((j.1 + i.1 * b) % (m - 1) + 1 : ℕ)) : ZMod m) := by
  rfl

/-- Edge-coloring map of block $G_2$, assigning new color `.inr p` to `(p, i, j)`. -/
def g2Color (n₁ s₁ m b : ℕ) (e : ZMod m × Fin n₁ × Fin b) : Fin s₁ ⊕ ZMod m :=
  .inr e.1

/-- Unfolding characterization of `g2Color`. -/
theorem g2Color_def (n₁ s₁ m b : ℕ) :
    g2Color n₁ s₁ m b = fun e : ZMod m × Fin n₁ × Fin b ↦ (.inr e.1 : Fin s₁ ⊕ ZMod m) := by
  rfl

/-- Evaluation of `g2Color` on an edge `(p, i, j)`. -/
@[simp, grind =]
theorem g2Color_apply (n₁ s₁ m b : ℕ) (e : ZMod m × Fin n₁ × Fin b) :
    g2Color n₁ s₁ m b e = .inr e.1 := by
  rfl

/-- Bipartite multigraph block $G_2$ on `Fin n₁ ⊕ ZMod m`, where each edge
`(p, i, j) : ZMod m × Fin n₁ × Fin b` links `.inl i` and `.inr (g2Target m b p i j)`. -/
def g2Graph (n₁ m b : ℕ) : Graph (Fin n₁ ⊕ ZMod m) (ZMod m × Fin n₁ × Fin b) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := s(.inl e.2.1, .inr (g2Target m b e.1 e.2.1 e.2.2)) = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨.inl e.2.1, .inr (g2Target m b e.1 e.2.1 e.2.2), rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Unfolding characterization of `g2Graph` link relation. -/
theorem g2Graph_def (n₁ m b : ℕ) :
    (g2Graph n₁ m b).IsLink =
      fun e u v ↦ s(.inl e.2.1, .inr (g2Target m b e.1 e.2.1 e.2.2)) = s(u, v) := by
  rfl

/-- Vertex set of `g2Graph`. -/
@[simp, grind =]
theorem g2Graph_vertexSet (n₁ m b : ℕ) : V(g2Graph n₁ m b) = Set.univ := by
  rfl

/-- Edge set of `g2Graph`. -/
@[simp, grind =]
theorem g2Graph_edgeSet (n₁ m b : ℕ) : E(g2Graph n₁ m b) = Set.univ := by
  rfl

/-- Link characterization of `g2Graph`. -/
@[simp, grind =]
theorem g2Graph_isLink (n₁ m b : ℕ) (e : ZMod m × Fin n₁ × Fin b) (u v : Fin n₁ ⊕ ZMod m) :
    (g2Graph n₁ m b).IsLink e u v ↔
      (u = .inl e.2.1 ∧ v = .inr (g2Target m b e.1 e.2.1 e.2.2)) ∨
        (u = .inr (g2Target m b e.1 e.2.1 e.2.2) ∧ v = .inl e.2.1) := by
  change s(.inl e.2.1, .inr (g2Target m b e.1 e.2.1 e.2.2)) = s(u, v) ↔ _
  rw [Sym2.eq_iff]
  tauto

/-- Block $G_2$ is loopless since every edge connects `Sum.inl` to `Sum.inr`. -/
instance instLooplessG2Graph (n₁ m b : ℕ) : (g2Graph n₁ m b).Loopless where
  not_isLoopAt e u h := by
    rw [← Graph.isLink_self_iff, g2Graph_isLink] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases h₁.symm.trans h₂

/-- Loop set of `g2Graph` is empty at every vertex. -/
theorem g2Graph_loopSet (n₁ m b : ℕ) (v : Fin n₁ ⊕ ZMod m) :
    (g2Graph n₁ m b).loopSet v = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false, Graph.mem_loopSet]
  exact (g2Graph n₁ m b).not_isLoopAt e v

/-- Finite edge-set instance for `g2Graph` when `NeZero m`. -/
instance instFiniteEdgeSetG2Graph (n₁ m b : ℕ) [NeZero m] : Finite E(g2Graph n₁ m b) := by
  rw [g2Graph_edgeSet]
  infer_instance

/-- No edge in `g2Graph` connects two old vertices `.inl i₁` and `.inl i₂`. -/
@[simp]
theorem g2Graph_edgeMultiplicity_inl_inl (n₁ m b : ℕ) (i₁ i₂ : Fin n₁) :
    (g2Graph n₁ m b).edgeMultiplicity (.inl i₁) (.inl i₂) = 0 := by
  have hempty : (g2Graph n₁ m b).linkEdgeSet (.inl i₁) (.inl i₂) = ∅ := by
    ext e
    simp
  rw [Graph.edgeMultiplicity_def, hempty, Set.ncard_empty]

/-- No edge in `g2Graph` connects two new-vertex classes `.inr q₁` and `.inr q₂`. -/
@[simp]
theorem g2Graph_edgeMultiplicity_inr_inr (n₁ m b : ℕ) (q₁ q₂ : ZMod m) :
    (g2Graph n₁ m b).edgeMultiplicity (.inr q₁) (.inr q₂) = 0 := by
  have hempty : (g2Graph n₁ m b).linkEdgeSet (.inr q₁) (.inr q₂) = ∅ := by
    ext e
    simp
  rw [Graph.edgeMultiplicity_def, hempty, Set.ncard_empty]

/-- Every pair `(.inl i, .inr q)` has exact edge multiplicity `b` in `g2Graph`. -/
@[simp]
theorem g2Graph_edgeMultiplicity_inl_inr (n₁ m b : ℕ) (i : Fin n₁) (q : ZMod m) :
    (g2Graph n₁ m b).edgeMultiplicity (.inl i) (.inr q) = b := by
  rw [Graph.edgeMultiplicity_def]
  let f : Fin b → ZMod m × Fin n₁ × Fin b :=
    fun j ↦ (q - ((((j.1 + i.1 * b) % (m - 1) + 1 : ℕ)) : ZMod m), i, j)
  have hset : (g2Graph n₁ m b).linkEdgeSet (.inl i) (.inr q) = Set.range f := by
    ext ⟨p, i', j⟩
    simp only [Graph.mem_linkEdgeSet_iff, g2Graph_isLink, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and, or_false, Set.mem_range, f, Prod.mk.injEq, g2Target_def]
    refine ⟨fun ⟨hi, hq⟩ ↦ ⟨j, ?_, hi, rfl⟩, fun ⟨j', hp, hi, hj⟩ ↦ ?_⟩
    · subst hi
      rw [hq, add_sub_cancel_right]
    · subst hi; subst hj
      exact ⟨rfl, by rw [← hp, sub_add_cancel]⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Symmetric `(.inr q, .inl i)` edge multiplicity in `g2Graph`. -/
@[simp]
theorem g2Graph_edgeMultiplicity_inr_inl (n₁ m b : ℕ) (q : ZMod m) (i : Fin n₁) :
    (g2Graph n₁ m b).edgeMultiplicity (.inr q) (.inl i) = b := by
  rw [Graph.edgeMultiplicity_symm, g2Graph_edgeMultiplicity_inl_inr]

/-- Old colors `.inl c` have degree `0` everywhere in `g2Graph`. -/
theorem g2Graph_colorDegree_inl (n₁ s₁ m b : ℕ) (c : Fin s₁) (v : Fin n₁ ⊕ ZMod m) :
    ((g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inl c)).degree v = 0 := by
  let H := (g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inl c)
  have hempty : H.incidenceSet v = ∅ := by
    ext e
    simp [H, g2Color_apply]
  have hloop : H.loopSet v = ∅ := by
    rw [Graph.loopSet_edgeColorSubgraph, g2Graph_loopSet, Set.empty_inter]
  have hfin : (H.incidenceSet v).Finite := by
    rw [hempty]
    exact Set.finite_empty
  rw [Graph.degree_eq_ncard_add_ncard hfin, hempty, hloop, Set.ncard_empty]

/-- Every old vertex `.inl i` has degree `b` in every new color `.inr p` in `g2Graph`. -/
theorem g2Graph_colorDegree_inr_inl (n₁ s₁ m b : ℕ) (p : ZMod m) (i : Fin n₁) :
    ((g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)).degree (.inl i) = b := by
  let H := (g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)
  let f : Fin b → ZMod m × Fin n₁ × Fin b := fun j ↦ (p, i, j)
  have hinc : H.incidenceSet (.inl i) = Set.range f := by
    ext ⟨p', i', j⟩
    simp only [H, Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff,
      Graph.mem_incidenceSet, Set.mem_preimage, Set.mem_singleton_iff, g2Color_apply,
      Sum.inr.injEq, Set.mem_range, f, Prod.mk.injEq]
    refine ⟨fun ⟨⟨w, hlink⟩, hp⟩ ↦ ?_, fun ⟨j', hp, hi, hj⟩ ↦ ?_⟩
    · rw [g2Graph_isLink] at hlink
      rcases hlink with ⟨hi, _⟩ | ⟨hi, _⟩
      · exact ⟨j, hp.symm, Sum.inl.inj hi, rfl⟩
      · cases hi
    · subst hp; subst hi; subst hj
      refine ⟨⟨.inr (g2Target m b p i j'), ?_⟩, rfl⟩
      exact (g2Graph_isLink n₁ m b (p, i, j') _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have hloop : H.loopSet (.inl i) = ∅ := by
    rw [Graph.loopSet_edgeColorSubgraph, g2Graph_loopSet, Set.empty_inter]
  have hfin : (H.incidenceSet (.inl i)).Finite := by
    rw [hinc]
    exact Set.finite_range f
  rw [Graph.degree_eq_ncard_add_ncard hfin, hloop, Set.ncard_empty, add_zero, hinc,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Injectivity of `Nat.cast : ℕ → ZMod m` on natural numbers strictly below `m`. -/
theorem natCast_zmod_inj_of_lt {m x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have : NeZero m := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval

private theorem mem_g2ColorIncidence_inr_iff (n₁ s₁ m b : ℕ) (p q : ZMod m)
    (e : ZMod m × Fin n₁ × Fin b) :
    e ∈ ((g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)).incidenceSet (.inr q) ↔
      e.1 = p ∧ g2Target m b p e.2.1 e.2.2 = q := by
  simp only [Graph.incidenceSet_edgeColorSubgraph, Set.mem_inter_iff, Graph.mem_incidenceSet,
    Set.mem_preimage, Set.mem_singleton_iff, g2Color_apply, Sum.inr.injEq]
  refine ⟨fun ⟨⟨w, hlink⟩, hp⟩ ↦ ?_, fun ⟨hp, hq⟩ ↦ ?_⟩
  · rw [g2Graph_isLink] at hlink
    subst hp
    rcases hlink with ⟨hq, _⟩ | ⟨hq, _⟩
    · cases hq
    · exact ⟨rfl, (Sum.inr.inj hq).symm⟩
  · refine ⟨⟨.inl e.2.1, (g2Graph_isLink n₁ m b e (.inr q) (.inl e.2.1)).mpr ?_⟩, hp⟩
    rw [hp, hq]
    exact Or.inr ⟨rfl, rfl⟩

private theorem ncard_fin_mod_eq {N d h : ℕ} (hd : 0 < d) (hh : h < d) :
    {u : Fin N | u.1 % d = h}.ncard = if h < N % d then N / d + 1 else N / d := by
  let K := if h < N % d then N / d + 1 else N / d
  have hdiv : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have hcomm : d * (N / d) = (N / d) * d := Nat.mul_comm _ _
  have hnd : N % d < d := Nat.mod_lt N hd
  let f : Fin K → Fin N := fun ⟨k, hk⟩ ↦ ⟨h + k * d, by
    dsimp [K] at hk
    split_ifs at hk with hlt
    · have hk_le : k ≤ N / d := by omega
      have hmul : k * d ≤ (N / d) * d := Nat.mul_le_mul_right d hk_le
      omega
    · have hk1 : k + 1 ≤ N / d := by omega
      have hmul : (k + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hk1
      have hexp : (k + 1) * d = k * d + d := Nat.add_one_mul k d
      omega⟩
  have hset : {u : Fin N | u.1 % d = h} = Set.range f := by
    ext ⟨u, hu⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range, f, Fin.mk.injEq]
    refine ⟨fun hmod ↦ ?_, fun ⟨⟨k, hk⟩, heq⟩ ↦ ?_⟩
    · have hu_eq : h + (u / d) * d = u := by
        have h1 := Nat.div_add_mod u d
        have h2 : d * (u / d) = (u / d) * d := Nat.mul_comm _ _
        omega
      have hq₀ : u / d < K := by
        dsimp [K]
        split_ifs with hlt
        · have h1 : (u / d) * d < (N / d + 1) * d := by
            have hexp : (N / d + 1) * d = (N / d) * d + d := Nat.add_one_mul (N / d) d
            omega
          exact (Nat.mul_lt_mul_right hd).mp h1
        · have h1 : (u / d) * d < (N / d) * d := by omega
          exact (Nat.mul_lt_mul_right hd).mp h1
      exact ⟨⟨u / d, hq₀⟩, hu_eq⟩
    · rw [← heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  have hinj : Function.Injective f := by
    rintro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
    have heq' : h + k₁ * d = h + k₂ * d := congrArg Fin.val heq
    have hmul_eq : k₁ * d = k₂ * d := by omega
    exact Fin.ext (Nat.mul_right_cancel hd hmul_eq)
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- In block $G_2$, vertex `.inr p` has degree $0$ in new color `.inr p` whenever $m \ge 2$. -/
theorem g2Graph_colorDegree_inr_inr_self {n₁ s₁ m b : ℕ} (hm : 2 ≤ m) (p : ZMod m) :
    ((g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)).degree (.inr p) = 0 := by
  let H := (g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)
  have hempty : H.incidenceSet (.inr p) = ∅ := by
    ext e
    rw [Set.mem_empty_iff_false, iff_false, mem_g2ColorIncidence_inr_iff, g2Target_def]
    rintro ⟨_, hq⟩
    have hlt : (e.2.2.1 + e.2.1.1 * b) % (m - 1) + 1 < m := by
      have := Nat.mod_lt (e.2.2.1 + e.2.1.1 * b) (by omega : 0 < m - 1)
      omega
    have hzero : ((((e.2.2.1 + e.2.1.1 * b) % (m - 1) + 1 : ℕ)) : ZMod m) = (0 : ℕ) := by
      simpa using add_left_cancel (hq.trans (add_zero p).symm)
    have := natCast_zmod_inj_of_lt hlt (by omega) hzero
    omega
  have hloop : H.loopSet (.inr p) = ∅ := by
    rw [Graph.loopSet_edgeColorSubgraph, g2Graph_loopSet, Set.empty_inter]
  have hfin : (H.incidenceSet (.inr p)).Finite := by
    rw [hempty]
    exact Set.finite_empty
  rw [Graph.degree_eq_ncard_add_ncard hfin, hempty, hloop, Set.ncard_empty]

/-- Unified formula for the color-`.inr p` degree of `.inr (p + (h + 1))` ($h < m - 1$) in
block $G_2$: $(n_1 b) / (m - 1) + 1$ when $h < (n_1 b) \bmod (m - 1)$, and
$(n_1 b) / (m - 1)$ when $(n_1 b) \bmod (m - 1) \le h$. -/
theorem g2Graph_colorDegree_inr_inr_offset {n₁ s₁ m b h : ℕ} (hm : 2 ≤ m) (hb : 0 < b)
    (hh : h < m - 1) (p : ZMod m) :
    ((g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)).degree
        (.inr (p + ((h + 1 : ℕ) : ZMod m))) =
      if h < (n₁ * b) % (m - 1) then (n₁ * b) / (m - 1) + 1 else (n₁ * b) / (m - 1) := by
  let q : ZMod m := p + ((h + 1 : ℕ) : ZMod m)
  let H := (g2Graph n₁ m b).edgeColorSubgraph (g2Color n₁ s₁ m b) (.inr p)
  have hloop : H.loopSet (.inr q) = ∅ := by
    rw [Graph.loopSet_edgeColorSubgraph, g2Graph_loopSet, Set.empty_inter]
  let φ : {u : Fin (n₁ * b) | u.1 % (m - 1) = h} → ZMod m × Fin n₁ × Fin b :=
    fun u ↦ (p, ⟨u.1.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr u.1.2⟩,
      ⟨u.1.1 % b, Nat.mod_lt u.1.1 hb⟩)
  have hinc : H.incidenceSet (.inr q) = Set.range φ := by
    ext ⟨p', i, j⟩
    rw [mem_g2ColorIncidence_inr_iff, Set.mem_range]
    refine ⟨fun ⟨hp, hq⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · subst hp
      rw [g2Target_def] at hq
      have hlt₁ : (j.1 + i.1 * b) % (m - 1) + 1 < m := by
        have := Nat.mod_lt (j.1 + i.1 * b) (by omega : 0 < m - 1)
        omega
      have heq_h : (j.1 + i.1 * b) % (m - 1) = h := by
        have := natCast_zmod_inj_of_lt hlt₁ (by omega) (add_left_cancel hq)
        omega
      let u₀ : Fin (n₁ * b) := ⟨j.1 + i.1 * b, by
        have hi : i.1 + 1 ≤ n₁ := i.2
        have hj : j.1 < b := j.2
        have hmul : (i.1 + 1) * b ≤ n₁ * b := Nat.mul_le_mul_right b hi
        nlinarith⟩
      refine ⟨⟨u₀, heq_h⟩, ?_⟩
      simp only [φ, u₀, Prod.mk.injEq, Fin.ext_iff, true_and]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.2, zero_add]
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    · rcases u with ⟨u, hu_mod⟩
      have hp' : p = p' := (Prod.ext_iff.mp hu).1
      have hi' : u.1 / b = i.1 := congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp hu).2).1
      have hj' : u.1 % b = j.1 := congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp hu).2).2
      subst hp'
      refine ⟨rfl, ?_⟩
      rw [g2Target_def, ← hj', ← hi']
      have hu_eq : u.1 % b + (u.1 / b) * b = u.1 := by
        have := Nat.div_add_mod u.1 b
        nlinarith
      rw [hu_eq, hu_mod]
  have hinj : Function.Injective φ := by
    rintro ⟨⟨u₁, hu₁⟩, _⟩ ⟨⟨u₂, hu₂⟩, _⟩ heq
    have hdiv : u₁ / b = u₂ / b :=
      congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
    have hmod : u₁ % b = u₂ % b :=
      congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
    apply Subtype.ext
    apply Fin.ext
    change u₁ = u₂
    rw [← Nat.div_add_mod u₁ b, ← Nat.div_add_mod u₂ b, hdiv, hmod]
  have hfin : (H.incidenceSet (.inr q)).Finite := by
    rw [hinc]
    exact Set.finite_range φ
  rw [Graph.degree_eq_ncard_add_ncard hfin, hloop, Set.ncard_empty, add_zero, hinc,
    Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq,
    ncard_fin_mod_eq (by omega : 0 < m - 1) hh]

/-- In block $G_2$, if $q = p + (h + 1)$ with $h < r$, then `.inr q` has color-`.inr p` degree
$a + 1$. -/
theorem g2Graph_colorDegree_inr_inr_of_lt_rem {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 0 < b) {p q : ZMod (2 * t₂ - 2 * t₁)}
    (hh : ∃ h < divRemainderR t₁ t₂ b, q = p + ((h + 1 : ℕ) : ZMod (2 * t₂ - 2 * t₁))) :
    ((g2Graph (2 * t₁ * b + 1) (2 * t₂ - 2 * t₁) b).edgeColorSubgraph
      (g2Color (2 * t₁ * b + 1) (2 * t₁ + 1) (2 * t₂ - 2 * t₁) b) (.inr p)).degree (.inr q) =
      divQuotientA t₁ t₂ b + 1 := by
  rcases hh with ⟨h, hhr, rfl⟩
  have hm := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  have hr := (divalg_eq_and_lt (b := b) ht₁₂ ht₂₁).2
  rw [g2Graph_colorDegree_inr_inr_offset (by omega) hb (by omega) p,
    ← divRemainderR_def, ← divQuotientA_def, ite_eq_left_iff.mpr fun hc ↦ (hc hhr).elim]

/-- In block $G_2$, if $q = p + (h + 1)$ with $r \le h < m - 1$, then `.inr q` has color-`.inr p`
degree $a$. -/
theorem g2Graph_colorDegree_inr_inr_of_rem_le {t₁ t₂ b : ℕ} (ht₁₂ : 2 * t₁ < t₂)
    (ht₂₁ : t₂ < 4 * t₁) (hb : 0 < b) {p q : ZMod (2 * t₂ - 2 * t₁)}
    (hh : ∃ h, divRemainderR t₁ t₂ b ≤ h ∧ h < 2 * t₂ - 2 * t₁ - 1 ∧
      q = p + ((h + 1 : ℕ) : ZMod (2 * t₂ - 2 * t₁))) :
    ((g2Graph (2 * t₁ * b + 1) (2 * t₂ - 2 * t₁) b).edgeColorSubgraph
      (g2Color (2 * t₁ * b + 1) (2 * t₁ + 1) (2 * t₂ - 2 * t₁) b) (.inr p)).degree (.inr q) =
      divQuotientA t₁ t₂ b := by
  rcases hh with ⟨h, hrh, hhm, rfl⟩
  have hm := (even_m_and_four_le ht₁₂ ht₂₁).2.1
  rw [g2Graph_colorDegree_inr_inr_offset (by omega) hb hhm p,
    ← divRemainderR_def, ← divQuotientA_def,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)]

/-! ### Fiberwise Degree Identity -/

/-- Fiberwise decomposition of `Set.ncard` over a `Fintype` codomain. -/
theorem ncard_eq_sum_fiberwise {β ι : Type*} [Fintype ι] {S : Set β} (hS : S.Finite)
    (f : β → ι) :
    S.ncard = ∑ i : ι, (S ∩ f ⁻¹' {i}).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card S hS,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (S ∩ f ⁻¹' {i}).Finite := hS.subset Set.inter_subset_left
  rw [Set.ncard_eq_toFinset_card _ hsub]
  congr 1
  ext e
  simp

/-- Summing color-subgraph degrees over a finite color type recovers the total multigraph degree. -/
theorem degree_eq_sum_edgeColorSubgraph {α β ι : Type*} [Fintype ι] (G : Graph α β)
    [Finite E(G)] (f : β → ι) (x : α) :
    G.degree x = ∑ i : ι, (G.edgeColorSubgraph f i).degree x := by
  have hfin_inc : (G.incidenceSet x).Finite :=
    (Set.toFinite E(G)).subset fun _ h ↦ h.edge_mem
  have hfin_loop : (G.loopSet x).Finite :=
    (Set.toFinite E(G)).subset fun _ h ↦ h.edge_mem
  rw [G.degree_eq_ncard_add_ncard_of_finite x,
    ncard_eq_sum_fiberwise hfin_inc f, ncard_eq_sum_fiberwise hfin_loop f,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(G.edgeColorSubgraph f i).degree_eq_ncard_add_ncard_of_finite x,
    G.incidenceSet_edgeColorSubgraph f i x, G.loopSet_edgeColorSubgraph f i x]

end Papers.arxiv_2610_07546
