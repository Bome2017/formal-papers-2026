/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Vaidya, Jeff Chang, "Sharp Bounds for
   Kulli-Basava Indices of Graphs", arXiv:2609.28143, https://arxiv.org/abs/2609.28143. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.KulliBasava
public import PaperLib.Combinatorics.TopologicalIndex.ZerothOrder
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Preliminaries: Jensen's Inequality, Zagreb Bounds, and Secant Lemmas

This module formalizes Section 2 theorems (Jensen's inequality, Zhou's Zagreb bound, and
Filipovski's clique-number Zagreb bound), Section 3 analytic lemmas (`Lemma 3.1` and `Lemma 3.2`),
and the Vaidya--Chang secant upper bound for the general Zagreb index $M_1^a(G)$ used in
Corollary 3.11 of Sanju Vaidya and Jeff Chang, *Sharp Bounds for Kulli-Basava Indices of Graphs*
(`arXiv:2609.28143`).
-/

public section

open Finset

namespace Papers.arxiv_2609_28143

section Section2Theorems

/-- **Theorem 2.6 (Jensen's inequality, strictly convex case)**:
For any positive integer $k$ and strictly convex function $f$ on a convex set $s$,
$$f\left(\frac{1}{k}\sum_{i=1}^k x_i\right) \le \frac{1}{k}\sum_{i=1}^k f(x_i),$$
with equality if and only if $x_1 = x_2 = \cdots = x_k$. -/
theorem jensen_strictConvex {k : ℕ} (hk : 0 < k) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x : Fin k → ℝ} (hx : ∀ i, x i ∈ s) :
    f ((∑ i : Fin k, x i) / (k : ℝ)) ≤ (∑ i : Fin k, f (x i)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw0 : ∀ i ∈ (univ : Finset (Fin k)), (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _i ∈ (univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have h := hf.convexOn.map_sum_le hw0 hw1 (fun i _ ↦ hx i)
  simp only [smul_eq_mul, inv_mul_eq_div, ← sum_div] at h
  exact h

/-- Equality characterization in **Theorem 2.6 (strictly convex Jensen's inequality)**:
equality holds if and only if all $x_i$ are equal. -/
theorem jensen_strictConvex_eq_iff {k : ℕ} (hk : 0 < k) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x : Fin k → ℝ} (hx : ∀ i, x i ∈ s) :
    f ((∑ i : Fin k, x i) / (k : ℝ)) = (∑ i : Fin k, f (x i)) / (k : ℝ) ↔
      ∀ i j : Fin k, x i = x j := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw0 : ∀ i ∈ (univ : Finset (Fin k)), (0 : ℝ) < (k : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _i ∈ (univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  constructor
  · intro heq i j
    by_contra hne
    have hex : ∃ m ∈ (univ : Finset (Fin k)), (k : ℝ)⁻¹ ≠ 0 ∧
        x m ≠ ∑ l : Fin k, (k : ℝ)⁻¹ • x l := by
      by_cases hi : x i = ∑ l : Fin k, (k : ℝ)⁻¹ • x l
      · exact ⟨j, mem_univ j, (hw0 j (mem_univ j)).ne', fun hj ↦ hne (hi.trans hj.symm)⟩
      · exact ⟨i, mem_univ i, (hw0 i (mem_univ i)).ne', hi⟩
    have hlt := (hf.map_sum_lt_iff_of_nonneg' (fun m hm ↦ (hw0 m hm).le) hw1
      (fun m _ ↦ hx m)).mpr hex
    simp only [smul_eq_mul, inv_mul_eq_div, ← sum_div] at hlt
    linarith
  · intro hconst
    let i₀ : Fin k := ⟨0, hk⟩
    have hx_eq : ∀ i : Fin k, x i = x i₀ := fun i ↦ hconst i i₀
    simp_rw [hx_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hk_pos.ne', mul_div_cancel_left₀ _ hk_pos.ne']

/-- **Theorem 2.6 (Jensen's inequality, strictly concave case)**:
If $-f$ is strictly convex on $s$, then the Jensen inequality is reversed. -/
theorem jensen_strictConcave {k : ℕ} (hk : 0 < k) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s fun t ↦ -f t) {x : Fin k → ℝ} (hx : ∀ i, x i ∈ s) :
    (∑ i : Fin k, f (x i)) / (k : ℝ) ≤ f ((∑ i : Fin k, x i) / (k : ℝ)) := by
  have h := jensen_strictConvex hk hf hx
  simp only [sum_neg_distrib, neg_div, neg_le_neg_iff] at h
  exact h

/-- Equality characterization in **Theorem 2.6 (strictly concave Jensen's inequality)**. -/
theorem jensen_strictConcave_eq_iff {k : ℕ} (hk : 0 < k) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s fun t ↦ -f t) {x : Fin k → ℝ} (hx : ∀ i, x i ∈ s) :
    f ((∑ i : Fin k, x i) / (k : ℝ)) = (∑ i : Fin k, f (x i)) / (k : ℝ) ↔
      ∀ i j : Fin k, x i = x j := by
  have h := jensen_strictConvex_eq_iff hk hf hx
  simp only [sum_neg_distrib, neg_div, neg_inj] at h
  exact h

/-- **Theorem 2.7 (Zhou 2006)**:
For a triangle- and quadrangle-free graph $G$ on $n$ vertices, $M_1(G) \le n(n - 1)$. -/
theorem zhou_firstZagrebIndex_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (h4 : (SimpleGraph.cycleGraph 4).Free G) :
    G.firstZagrebIndex ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
  G.firstZagrebIndex_le_of_cliqueFree_three_of_cycleGraph_four_free h3 h4

/-- **Theorem 2.8 (Filipovski 2021)**:
For a nonempty graph $G$ with $n$ vertices, $m$ edges, and clique number $w$,
$M_1(G) \ge 4mn + n^3/w^2 - n^3$. -/
theorem filipovski_firstZagrebIndex_ge {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3 ≤
      G.firstZagrebIndex :=
  G.filipovski_firstZagrebIndex_ge

/-- Equality characterization in **Theorem 2.8 (Filipovski 2021)**:
equality holds iff $G$ is $k$-regular and $w = n / (n - k)$. -/
theorem filipovski_firstZagrebIndex_eq_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex =
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 3 / (G.cliqueNum : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 3 ↔
      ∃ k : ℕ, G.IsRegularOfDegree k ∧
        (G.cliqueNum : ℝ) = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ)) :=
  G.filipovski_firstZagrebIndex_eq_iff

end Section2Theorems

section ConvexityAndAnalyticLemmas

/-- Strict convexity of $x \mapsto x^\alpha$ on $(0, \infty)$ for $\alpha < 0$ or $\alpha > 1$. -/
theorem strictConvexOn_rpow_Ioi {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ α) := by
  have hd1 : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hd2 : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ α * t ^ (α - 1)) (α * ((α - 1) * x ^ (α - 1 - 1))) x :=
    fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul α
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)
  · intro x hx
    rw [interior_Ioi] at hx
    have h1 : deriv (fun t : ℝ ↦ t ^ α) =ᶠ[nhds x] (fun t : ℝ ↦ α * t ^ (α - 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hd1 t ht).deriv
    change 0 < deriv (deriv (fun t : ℝ ↦ t ^ α)) x
    rw [h1.deriv_eq, (hd2 x hx).deriv]
    have hcoeff : 0 < α * (α - 1) := by
      rcases hα with h | h <;> nlinarith
    have hrpow : 0 < x ^ (α - 1 - 1) := Real.rpow_pos_of_pos hx _
    nlinarith

/-- Strict convexity of $x \mapsto -x^\alpha$ on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem strictConvexOn_neg_rpow_Ioi {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -(x ^ α)) := by
  have hd1 : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(t ^ α)) (-(α * x ^ (α - 1))) x :=
    fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).neg
  have hd2 : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(α * t ^ (α - 1))) (-(α * ((α - 1) * x ^ (α - 1 - 1)))) x :=
    fun x hx ↦ ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul α).neg
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)).neg
  · intro x hx
    rw [interior_Ioi] at hx
    have hev : deriv (fun t : ℝ ↦ -(t ^ α)) =ᶠ[nhds x] (fun t : ℝ ↦ -(α * t ^ (α - 1))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hd1 t ht).deriv
    change 0 < deriv (deriv (fun t : ℝ ↦ -(t ^ α))) x
    rw [hev.deriv_eq, (hd2 x hx).deriv]
    have hcoeff : 0 < -(α * (α - 1)) := by nlinarith
    have hrpow : 0 < x ^ (α - 1 - 1) := Real.rpow_pos_of_pos hx _
    nlinarith

/-- Auxiliary: secant slope monotonicity for a strictly convex function on `(0, ∞)`. -/
private lemma secant_le_of_strictConvexOn {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) f) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (f b - f a) / (b - a) ≤ (f c - f a) / (c - a) := by
  have hac : 0 < c - a := by linarith
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have hw1 : 0 < (c - b) / (c - a) := div_pos hcb hac
  have hw2 : 0 < (b - a) / (c - a) := div_pos hba hac
  have hwsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
    field_simp [hac.ne']
    ring
  have hcomb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]
    field_simp [hac.ne']
    ring
  have hlt := hf.2 ha (ha.trans (hab.trans hbc)) (hab.trans hbc).ne hw1 hw2 hwsum
  rw [hcomb] at hlt
  simp only [smul_eq_mul] at hlt
  rw [div_le_div_iff₀ hba hac]
  have hmul : (c - a) * f b < (c - b) * f a + (b - a) * f c := by
    have := mul_lt_mul_of_pos_left hlt hac
    field_simp [hac.ne'] at this
    linarith
  nlinarith

/-- **Lemma 3.1, part (1) ($\alpha < 0$ or $\alpha > 1$)**:
For positive integers $p < q$ and $1 \le i \le q - p - 1$,
$$(p + i)^\alpha - p^\alpha - i \frac{q^\alpha - p^\alpha}{q - p} \le 0.$$ -/
theorem lemma1_part1_le_zero {p q i : ℕ} (hp : 0 < p) (hpq : p < q)
    (hi1 : 1 ≤ i) (hi2 : i ≤ q - p - 1) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    ((p + i : ℕ) : ℝ) ^ α - (p : ℝ) ^ α -
      (i : ℝ) * (((q : ℝ) ^ α - (p : ℝ) ^ α) / ((q : ℝ) - (p : ℝ))) ≤ 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpi : (p : ℝ) < ((p + i : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + i)
  have hiq : ((p + i : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : p + i < q)
  have hslope := secant_le_of_strictConvexOn (strictConvexOn_rpow_Ioi hα) hp_pos hpi hiq
  have hdiff : ((p + i : ℕ) : ℝ) - (p : ℝ) = (i : ℝ) := by push_cast; ring
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hdiff, div_le_iff₀ hi_pos] at hslope
  linarith

/-- **Lemma 3.1, part (1) ($0 < \alpha < 1$)**:
For positive integers $p < q$ and $1 \le i \le q - p - 1$,
$$(p + i)^\alpha - p^\alpha - i \frac{q^\alpha - p^\alpha}{q - p} \ge 0.$$ -/
theorem lemma1_part1_nonneg {p q i : ℕ} (hp : 0 < p) (hpq : p < q)
    (hi1 : 1 ≤ i) (hi2 : i ≤ q - p - 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 ≤ ((p + i : ℕ) : ℝ) ^ α - (p : ℝ) ^ α -
      (i : ℝ) * (((q : ℝ) ^ α - (p : ℝ) ^ α) / ((q : ℝ) - (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpi : (p : ℝ) < ((p + i : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + i)
  have hiq : ((p + i : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : p + i < q)
  have hslope := secant_le_of_strictConvexOn (strictConvexOn_neg_rpow_Ioi h0 h1) hp_pos hpi hiq
  have hdiff : ((p + i : ℕ) : ℝ) - (p : ℝ) = (i : ℝ) := by push_cast; ring
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hdiff, div_le_iff₀ hi_pos] at hslope
  have hneg : (-((q : ℝ) ^ α) - -((p : ℝ) ^ α)) / ((q : ℝ) - (p : ℝ)) =
      -(((q : ℝ) ^ α - (p : ℝ) ^ α) / ((q : ℝ) - (p : ℝ))) := by ring
  rw [hneg] at hslope
  linarith

/-- **Lemma 3.1, part (2) ($\alpha < 0$ or $\alpha > 1$)**:
For positive integers $p < q$ and $2 \le i \le q - p$,
$$(p + i)^\alpha - p^\alpha - i\bigl((p + 1)^\alpha - p^\alpha\bigr) \ge 0.$$ -/
theorem lemma1_part2_nonneg {p q i : ℕ} (hp : 0 < p) (_hpq : p < q)
    (hi1 : 2 ≤ i) (_hi2 : i ≤ q - p) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    0 ≤ ((p + i : ℕ) : ℝ) ^ α - (p : ℝ) ^ α -
      (i : ℝ) * (((p + 1 : ℕ) : ℝ) ^ α - (p : ℝ) ^ α) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp1 : (p : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + 1)
  have h1i : ((p + 1 : ℕ) : ℝ) < ((p + i : ℕ) : ℝ) := by exact_mod_cast (by omega : p + 1 < p + i)
  have hslope := secant_le_of_strictConvexOn (strictConvexOn_rpow_Ioi hα) hp_pos hp1 h1i
  have hd1 : ((p + 1 : ℕ) : ℝ) - (p : ℝ) = 1 := by push_cast; ring
  have hdi : ((p + i : ℕ) : ℝ) - (p : ℝ) = (i : ℝ) := by push_cast; ring
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hd1, div_one, hdi, le_div_iff₀ hi_pos] at hslope
  linarith

/-- **Lemma 3.1, part (2) ($0 < \alpha < 1$)**:
For positive integers $p < q$ and $2 \le i \le q - p$,
$$(p + i)^\alpha - p^\alpha - i\bigl((p + 1)^\alpha - p^\alpha\bigr) \le 0.$$ -/
theorem lemma1_part2_le_zero {p q i : ℕ} (hp : 0 < p) (_hpq : p < q)
    (hi1 : 2 ≤ i) (_hi2 : i ≤ q - p) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ((p + i : ℕ) : ℝ) ^ α - (p : ℝ) ^ α -
      (i : ℝ) * (((p + 1 : ℕ) : ℝ) ^ α - (p : ℝ) ^ α) ≤ 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp1 : (p : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + 1)
  have h1i : ((p + 1 : ℕ) : ℝ) < ((p + i : ℕ) : ℝ) := by exact_mod_cast (by omega : p + 1 < p + i)
  have hslope := secant_le_of_strictConvexOn (strictConvexOn_neg_rpow_Ioi h0 h1) hp_pos hp1 h1i
  have hd1 : ((p + 1 : ℕ) : ℝ) - (p : ℝ) = 1 := by push_cast; ring
  have hdi : ((p + i : ℕ) : ℝ) - (p : ℝ) = (i : ℝ) := by push_cast; ring
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hd1, div_one, hdi, le_div_iff₀ hi_pos] at hslope
  linarith

/-- Strict convexity of $x \mapsto -\ln(x)$ on $(0, \infty)$. -/
private lemma strictConvexOn_neg_log_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) := by
  have hd1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -Real.log t) (-x⁻¹) x :=
    fun x hx ↦ (Real.hasDerivAt_log (ne_of_gt hx)).neg
  have hd2 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    have h := (hasDerivAt_inv (ne_of_gt hx)).neg
    rw [neg_neg] at h
    exact h
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx).neg
  · intro x hx
    rw [interior_Ioi] at hx
    have hev : deriv (fun t : ℝ ↦ -Real.log t) =ᶠ[nhds x] (fun t : ℝ ↦ -t⁻¹) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hd1 t ht).deriv
    change 0 < deriv (deriv (fun t : ℝ ↦ -Real.log t)) x
    rw [hev.deriv_eq, (hd2 x hx).deriv]
    have hx' : 0 < x := hx
    positivity

/-- The logarithmic secant slope $x \mapsto \frac{\ln(x) - \ln(p)}{x - p}$ is strictly decreasing
for $x > p > 0$ (as used in the proof of Lemma 3.2). -/
theorem strictAntiOn_log_secant {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (fun x : ℝ ↦ (Real.log x - Real.log p) / (x - p)) (Set.Ioi p) := by
  intro x hx y hy hxy
  have hpx : 0 < x - p := sub_pos.mpr hx
  have hpy : 0 < y - p := sub_pos.mpr hy
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hw1 : 0 < (y - x) / (y - p) := div_pos hyx hpy
  have hw2 : 0 < (x - p) / (y - p) := div_pos hpx hpy
  have hwsum : (y - x) / (y - p) + (x - p) / (y - p) = 1 := by
    field_simp [hpy.ne']
    ring
  have hcomb : ((y - x) / (y - p)) • p + ((x - p) / (y - p)) • y = x := by
    simp only [smul_eq_mul]
    field_simp [hpy.ne']
    ring
  have hlt := strictConvexOn_neg_log_Ioi.2 hp (hp.trans hy) (ne_of_lt hy) hw1 hw2 hwsum
  rw [hcomb] at hlt
  simp only [smul_eq_mul] at hlt
  have hmul : (y - p) * (-Real.log x) < (y - x) * (-Real.log p) + (x - p) * (-Real.log y) := by
    have := mul_lt_mul_of_pos_left hlt hpy
    field_simp [hpy.ne'] at this
    linarith
  rw [div_lt_div_iff₀ hpy hpx]
  nlinarith

/-- **Lemma 3.2, part (1)**:
For positive integers $p < q$ and $1 \le i \le q - p - 1$,
$$\ln(p + i) - \ln(p) - i \frac{\ln(q) - \ln(p)}{q - p} \ge 0.$$ -/
theorem lemma2_part1_nonneg {p q i : ℕ} (hp : 0 < p) (hpq : p < q)
    (hi1 : 1 ≤ i) (hi2 : i ≤ q - p - 1) :
    0 ≤ Real.log ((p + i : ℕ) : ℝ) - Real.log (p : ℝ) -
      (i : ℝ) * ((Real.log (q : ℝ) - Real.log (p : ℝ)) / ((q : ℝ) - (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpi : (p : ℝ) < ((p + i : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + i)
  have hiq : ((p + i : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : p + i < q)
  have hanti := (strictAntiOn_log_secant hp_pos hpi (hpi.trans hiq) hiq).le
  dsimp only at hanti
  have hdiff : ((p + i : ℕ) : ℝ) - (p : ℝ) = (i : ℝ) := by push_cast; ring
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hdiff, le_div_iff₀ hi_pos] at hanti
  linarith

/-- **Lemma 3.2, part (2)**:
For positive integers $p < q$ and $2 \le i \le q - p$,
$$\ln(p + i) - \ln(p) - i\bigl(\ln(p + 1) - \ln(p)\bigr) \le 0.$$ -/
theorem lemma2_part2_le_zero {p q i : ℕ} (hp : 0 < p) (_hpq : p < q)
    (hi1 : 2 ≤ i) (_hi2 : i ≤ q - p) :
    Real.log ((p + i : ℕ) : ℝ) - Real.log (p : ℝ) -
      (i : ℝ) * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) ≤ 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp1 : (p : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p < p + 1)
  have h1i : ((p + 1 : ℕ) : ℝ) < ((p + i : ℕ) : ℝ) := by exact_mod_cast (by omega : p + 1 < p + i)
  have hanti := (strictAntiOn_log_secant hp_pos hp1 (hp1.trans h1i) h1i).le
  dsimp only at hanti
  have hd1 : ((p + 1 : ℕ) : ℝ) - (p : ℝ) = 1 := by push_cast; ring
  have hdi : ((p + i : ℕ) : ℝ) - (p : ℝ) = (i : ℝ) := by push_cast; ring
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hd1, div_one, hdi, div_le_iff₀ hi_pos] at hanti
  linarith

/-- **Vaidya--Chang (2024) secant upper bound for the general Zagreb index $M_1^a(G)$**:
For a graph $G$ with $n \ge 3$ vertices, $m$ edges, minimum degree $d \ge 1$, maximum degree
$D \neq d$, and $a > 1$,
$$M_1^a(G) \le n d^a + (2m - n d)\frac{D^a - d^a}{D - d}.$$ -/
theorem genZerothOrderRandicIndex_le_secant {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hdD : G.minDegree ≠ G.maxDegree) {a : ℝ} (ha : 1 < a) :
    G.genZerothOrderRandicIndex a ≤
      (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ a +
        (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) * (G.minDegree : ℝ)) *
          (((G.maxDegree : ℝ) ^ a - (G.minDegree : ℝ) ^ a) /
            ((G.maxDegree : ℝ) - (G.minDegree : ℝ))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd_pos : 0 < G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hadj _ =>
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
  have hd_le_D : G.minDegree ≤ G.maxDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact G.degree_le_maxDegree v
  have hd_lt_D : G.minDegree < G.maxDegree := lt_of_le_of_ne hd_le_D hdD
  set s := ((G.maxDegree : ℝ) ^ a - (G.minDegree : ℝ) ^ a) /
    ((G.maxDegree : ℝ) - (G.minDegree : ℝ))
  have hterm : ∀ v : V, (G.degree v : ℝ) ^ a ≤
      (G.minDegree : ℝ) ^ a + ((G.degree v : ℝ) - (G.minDegree : ℝ)) * s := by
    intro v
    have hlo : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hhi : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    by_cases heq1 : G.degree v = G.minDegree
    · rw [heq1]; ring_nf; exact le_rfl
    · by_cases heq2 : G.degree v = G.maxDegree
      · rw [heq2]
        have hD_ne : (G.maxDegree : ℝ) - (G.minDegree : ℝ) ≠ 0 := by
          have : (G.minDegree : ℝ) < (G.maxDegree : ℝ) := Nat.cast_lt.mpr hd_lt_D
          linarith
        dsimp only [s]
        rw [mul_div_cancel₀ _ hD_ne]
        linarith
      · set i := G.degree v - G.minDegree
        have hi1 : 1 ≤ i := by omega
        have hi2 : i ≤ G.maxDegree - G.minDegree - 1 := by omega
        have hlem := lemma1_part1_le_zero hd_pos hd_lt_D hi1 hi2 (Or.inr ha)
        have hpi : G.minDegree + i = G.degree v := by omega
        have hi_cast : (i : ℝ) = (G.degree v : ℝ) - (G.minDegree : ℝ) := by
          rw [Nat.cast_sub hlo]
        rw [hpi, hi_cast] at hlem
        linarith
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [G.genZerothOrderRandicIndex_def]
  calc ∑ v : V, (G.degree v : ℝ) ^ a
      ≤ ∑ v : V, ((G.minDegree : ℝ) ^ a + ((G.degree v : ℝ) - (G.minDegree : ℝ)) * s) :=
        sum_le_sum fun v _ ↦ hterm v
    _ = (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ a +
        (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) * (G.minDegree : ℝ)) * s := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sum_sub_distrib,
          hsum_deg, sum_const, card_univ, nsmul_eq_mul]

end ConvexityAndAnalyticLemmas

end Papers.arxiv_2609_28143
