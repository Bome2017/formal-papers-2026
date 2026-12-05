/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê, Khai-Hoan Nguyen-Dang,
   "Impossibility of a nontrivial Brunn--Minkowski inequality for higher Dirichlet eigenvalues",
   arXiv:2607.04418, https://arxiv.org/abs/2607.04418. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04418.BoxContinuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rectangular Box Perturbations for Higher Dirichlet Eigenvalues

Perturbation constructions for rectangular boxes whose `j`-th Dirichlet eigenvalue (`j ≥ 2`)
matches on endpoints while the midpoint realizes any prescribed ratio `σ` in a neighborhood
`[r₀⁻¹, r₀]` of `1`, first in dimension `2` (`lem_2D_wierdBox_pos`, `lem_2D_wierdBox_neg`) and
then in arbitrary dimension `N ≥ 2` (`claim_eigOnProduct`, `prop_wierdBox_rectBox`,
`prop_wierdBox`).

## Main declarations

* `Papers.arxiv_2607_04418.lem_2D_wierdBox_pos`: for `j ≥ 2`, existence of `rPlus > 1` such that
  every ratio `σ ∈ [1, rPlus]` is realized by the midpoint of two planar rectangles with equal
  `j`-th Dirichlet eigenvalue.
* `Papers.arxiv_2607_04418.lem_2D_wierdBox_neg`: for `j ≥ 2`, existence of `rMinus ∈ (0, 1)` such
  that every ratio `σ ∈ [rMinus, 1]` is realized by the midpoint of two planar rectangles with
  equal `j`-th Dirichlet eigenvalue.
* `Papers.arxiv_2607_04418.claim_eigOnProduct`,
  `Papers.arxiv_2607_04418.claim_eigOnProduct_closedBox`: product-box spectral separation
  lemmas giving `λ_i(A × P) = λ_i(A) + λ_1(P)` for `1 ≤ i ≤ j` whenever
  `λ_2(P) - λ_1(P) > λ_j(A)`.
* `Papers.arxiv_2607_04418.prop_wierdBox_rectBox`,
  `Papers.arxiv_2607_04418.prop_wierdBox`: for `N ≥ 2` and `j ≥ 2`, existence of `r₀ > 1` such
  that every ratio `σ ∈ [r₀⁻¹, r₀]` is realized by the midpoint of two `N`-dimensional
  rectangular convex bodies with equal `j`-th Dirichlet eigenvalue.

## Source correspondence

Corresponds to `LN_2026_NoBM.tex` (`arXiv:2607.04418`), Section 2:
* `\label{lem.2D_wierdBox+}`: `lem_2D_wierdBox_pos`.
* `\label{lem.2D_wierdBox-}`: `lem_2D_wierdBox_neg`.
* `\label{claim.EigOnProduct}`: `claim_eigOnProduct`, `claim_eigOnProduct_closedBox`.
* `\label{prop.wierdBox}`: `prop_wierdBox_rectBox`, `prop_wierdBox`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_04418

open Filter Set TopologicalSpace
open scoped Pointwise Real Topology

/-! ### Helper Lemmas for Boxes and Mode Eigenvalues -/

private theorem pos_vec2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ i : Fin 2, (0 : ℝ) < ![x, y] i
  | 0 => hx
  | 1 => hy

private theorem nonneg_of_pos {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) : 0 ≤ a :=
  fun i ↦ (ha i).le

private theorem openBoxDirichletEigenvalue_zero_eq {N : ℕ} (a : Fin N → ℝ) (m : Fin N → ℕ) :
    TauCeti.PDE.openBoxDirichletEigenvalue 0 a m = rectModeEigenvalue a m := by
  rw [TauCeti.PDE.openBoxDirichletEigenvalue_def, rectModeEigenvalue_def]
  simp only [Pi.zero_apply, sub_zero]

private theorem rectModeEigenvalue_nonneg {N : ℕ} (a : Fin N → ℝ) (m : Fin N → ℕ) :
    0 ≤ rectModeEigenvalue a m := by
  rw [rectModeEigenvalue_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem rectModeEigenvalue_pos {N : ℕ} (hN : 1 ≤ N) {a : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (m : Fin N → ℕ) : 0 < rectModeEigenvalue a m := by
  rw [rectModeEigenvalue_def]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  exact sq_pos_of_pos
    (div_pos (mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) Real.pi_pos) (ha _))

private theorem dirichletVariationalEigenvalue_rectBox_pos {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) {j : ℕ} (hj : 1 ≤ j) :
    0 < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨e, -, heq⟩ := fact_eigOnBox hN ha
  rw [heq k]
  exact rectModeEigenvalue_pos hN ha (e k)

private theorem dirichletVariationalEigenvalue_rectBox_le_of_finset {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) {S : Finset (Fin N → ℕ)} {k : ℕ}
    (hcard : k + 1 ≤ S.card) {M : ℝ} (hM : ∀ m ∈ S, rectModeEigenvalue a m ≤ M) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) (k + 1) ≤ M := by
  have hne : NeZero N := ⟨by omega⟩
  rw [opensInterior_rectBox a]
  exact Spectral.dirichletVariationalEigenvalue_openBox_le_of_finset ha hcard
    fun m hm ↦ (openBoxDirichletEigenvalue_zero_eq a m).symm ▸ hM m hm

private theorem le_dirichletVariationalEigenvalue_rectBox_of_finset {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) {S : Finset (Fin N → ℕ)} {k : ℕ}
    (hcard : S.card ≤ k) {M : ℝ} (hM : ∀ m ∉ S, M ≤ rectModeEigenvalue a m) :
    M ≤ TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) (k + 1) := by
  have hne : NeZero N := ⟨by omega⟩
  rw [opensInterior_rectBox a]
  exact Spectral.le_dirichletVariationalEigenvalue_openBox_of_finset ha hcard
    fun m hm ↦ (openBoxDirichletEigenvalue_zero_eq a m).symm ▸ hM m hm

private theorem lt_dirichletVariationalEigenvalue_rectBox_of_finset {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) {S : Finset (Fin N → ℕ)} {k : ℕ}
    (hcard : S.card ≤ k) {M : ℝ} (hM : ∀ m ∉ S, M < rectModeEigenvalue a m) :
    M < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) (k + 1) := by
  have hne : NeZero N := ⟨by omega⟩
  rw [opensInterior_rectBox a]
  exact Spectral.lt_dirichletVariationalEigenvalue_openBox_of_finset ha hcard
    fun m hm ↦ (openBoxDirichletEigenvalue_zero_eq a m).symm ▸ hM m hm

private theorem rect2Eigenvalue_eq_of_sets {j : ℕ} (hj : 1 ≤ j) {x y M : ℝ}
    (hx : 0 < x) (hy : 0 < y) {S_le S_lt : Finset (Fin 2 → ℕ)}
    (hcard_le : j ≤ S_le.card) (hM_le : ∀ m ∈ S_le, rectModeEigenvalue ![x, y] m ≤ M)
    (hcard_lt : S_lt.card ≤ j - 1) (hM_lt : ∀ m ∉ S_lt, M ≤ rectModeEigenvalue ![x, y] m) :
    rect2Eigenvalue j (x, y) = M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [rect2Eigenvalue_def]
  exact le_antisymm
    (dirichletVariationalEigenvalue_rectBox_le_of_finset (by norm_num) (pos_vec2 hx hy)
      hcard_le hM_le)
    (le_dirichletVariationalEigenvalue_rectBox_of_finset (by norm_num) (pos_vec2 hx hy)
      (by simpa using hcard_lt) hM_lt)

private theorem lt_rect2Eigenvalue_of_set {j : ℕ} (hj : 1 ≤ j) {x y M : ℝ}
    (hx : 0 < x) (hy : 0 < y) {S_lt : Finset (Fin 2 → ℕ)}
    (hcard_lt : S_lt.card ≤ j - 1) (hM_lt : ∀ m ∉ S_lt, M < rectModeEigenvalue ![x, y] m) :
    M < rect2Eigenvalue j (x, y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [rect2Eigenvalue_def]
  exact lt_dirichletVariationalEigenvalue_rectBox_of_finset (by norm_num) (pos_vec2 hx hy)
    (by simpa using hcard_lt) hM_lt

private theorem rectModeEigenvalue_vec2_eq {x y : ℝ} (m : Fin 2 → ℕ) :
    rectModeEigenvalue ![x, y] m =
      π ^ 2 * (((m 0 + 1 : ℕ) : ℝ) ^ 2 / x ^ 2 + ((m 1 + 1 : ℕ) : ℝ) ^ 2 / y ^ 2) := by
  rw [rectModeEigenvalue_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem midpoint_rectBox_eq {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (1 / 2 : ℝ) • rectBox a + (1 / 2 : ℝ) • rectBox b =
      rectBox ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ∀ i, 0 ≤ ((1 / 2 : ℝ) • a) i := fun i ↦ mul_nonneg hhalf (ha i).le
  have h2 : ∀ i, 0 ≤ ((1 / 2 : ℝ) • b) i := fun i ↦ mul_nonneg hhalf (hb i).le
  rw [smul_rectBox hhalf (nonneg_of_pos ha), smul_rectBox hhalf (nonneg_of_pos hb),
    rectBox_add_rectBox h1 h2]

/-! ### 2D Positive-Ratio Perturbation (`lem_2D_wierdBox_pos`) -/

private def invSqrtOneSub (c x : ℝ) : ℝ :=
  1 / Real.sqrt (1 - c / x ^ 2)

private theorem invSqrtOneSub_pos {c x : ℝ} (hc : 0 < c) (hx : Real.sqrt c < x) :
    0 < invSqrtOneSub c x := by
  have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg c) hx
  have hcx : c < x ^ 2 := by
    calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
      _ < x ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) hx
  have hsub : 0 < 1 - c / x ^ 2 := sub_pos.2 ((div_lt_one (sq_pos_of_pos hx0)).2 hcx)
  exact one_div_pos.2 (Real.sqrt_pos.2 hsub)

private theorem invSqrtOneSub_sq {c x : ℝ} (hc : 0 < c) (hx : Real.sqrt c < x) :
    invSqrtOneSub c x ^ 2 = 1 / (1 - c / x ^ 2) := by
  have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg c) hx
  have hcx : c < x ^ 2 := by
    calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
      _ < x ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) hx
  have hsub : 0 ≤ 1 - c / x ^ 2 := (sub_pos.2 ((div_lt_one (sq_pos_of_pos hx0)).2 hcx)).le
  rw [invSqrtOneSub, div_pow, one_pow, Real.sq_sqrt hsub]

private theorem continuousOn_invSqrtOneSub {c : ℝ} (hc : 0 < c) :
    ContinuousOn (invSqrtOneSub c) (Set.Ioi (Real.sqrt c)) := by
  have hsub : ContinuousOn (fun x : ℝ ↦ 1 - c / x ^ 2) (Set.Ioi (Real.sqrt c)) := by
    refine ContinuousOn.sub continuousOn_const
      (ContinuousOn.div continuousOn_const (continuous_id.pow 2).continuousOn fun x hx ↦ ?_)
    have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg c) hx
    exact pow_ne_zero 2 hx0.ne'
  refine ContinuousOn.div continuousOn_const hsub.sqrt fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg c) hx
  have hcx : c < x ^ 2 := by
    calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
      _ < x ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) hx
  exact (Real.sqrt_pos.2 (sub_pos.2 ((div_lt_one (sq_pos_of_pos hx0)).2 hcx))).ne'

private theorem hasDerivAt_invSqrtOneSub {c x : ℝ} (hc : 0 < c) (hx : Real.sqrt c < x) :
    HasDerivAt (invSqrtOneSub c)
      (-c / (x ^ 3 * (1 - c / x ^ 2) * Real.sqrt (1 - c / x ^ 2))) x := by
  have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg c) hx
  have hcx : c < x ^ 2 := by
    calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
      _ < x ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) hx
  have hsub_pos : 0 < 1 - c / x ^ 2 := sub_pos.2 ((div_lt_one (sq_pos_of_pos hx0)).2 hcx)
  have hsqrt_ne : Real.sqrt (1 - c / x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hsub_pos).ne'
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hdiv : HasDerivAt (fun y : ℝ ↦ c / y ^ 2) (-c * (2 * x) / (x ^ 2) ^ 2) x :=
    ((hasDerivAt_const x c).div hpow (pow_ne_zero 2 hx0.ne')).congr_deriv (by ring)
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - c / y ^ 2) (0 - -c * (2 * x) / (x ^ 2) ^ 2) x :=
    ((hasDerivAt_const x 1).sub hdiv).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - c / y ^ 2))
      ((0 - -c * (2 * x) / (x ^ 2) ^ 2) / (2 * Real.sqrt (1 - c / x ^ 2))) x :=
    hsub.sqrt hsub_pos.ne'
  have hinvFun : invSqrtOneSub c = fun y : ℝ ↦ (Real.sqrt (1 - c / y ^ 2))⁻¹ :=
    funext fun y ↦ by rw [invSqrtOneSub, one_div]
  have hinv : HasDerivAt (invSqrtOneSub c)
      (-((0 - -c * (2 * x) / (x ^ 2) ^ 2) / (2 * Real.sqrt (1 - c / x ^ 2))) /
        Real.sqrt (1 - c / x ^ 2) ^ 2) x := by
    rw [hinvFun]
    exact hsqrt.inv hsqrt_ne
  refine hinv.congr_deriv ?_
  rw [Real.sq_sqrt hsub_pos.le]
  field_simp [hx0.ne', hsub_pos.ne', hsqrt_ne]
  ring

private theorem neg_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) : ∀ᶠ δ : ℝ in 𝓝 0, 0 < δ → f δ < f 0 := by
  have htend : Tendsto (fun δ : ℝ ↦ (f δ - f 0) / δ) (𝓝[≠] 0) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.1 hf |>.congr fun δ ↦ by simp [slope_def_field]
  have hev : ∀ᶠ δ : ℝ in 𝓝[≠] 0, (f δ - f 0) / δ < 0 :=
    htend.eventually (isOpen_Iio.mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with δ hδ hδpos
  have hquot : (f δ - f 0) / δ < 0 := hδ hδpos.ne'
  rcases div_neg_iff.1 hquot with ⟨hlt, _⟩ | ⟨_, hneg⟩
  · linarith
  · linarith

private theorem firstColFinset_card (k : ℕ) :
    ((Finset.range k).image (fun p : ℕ ↦ ![p, 0])).card = k := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro p q hpq
  exact congrFun hpq 0

private theorem mem_firstColFinset_iff (k : ℕ) (m : Fin 2 → ℕ) :
    m ∈ (Finset.range k).image (fun p : ℕ ↦ ![p, 0]) ↔ m 0 < k ∧ m 1 = 0 := by
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, rfl⟩
  · rintro ⟨hm0, hm1⟩
    refine ⟨m 0, hm0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hm1.symm

private theorem rectModeEigenvalue_le_of_mem_firstCol {k : ℕ} {x y : ℝ} {m : Fin 2 → ℕ}
    (hm : m ∈ (Finset.range k).image (fun p : ℕ ↦ ![p, 0])) :
    rectModeEigenvalue ![x, y] m ≤ π ^ 2 * ((k : ℝ) ^ 2 / x ^ 2 + 1 / y ^ 2) := by
  obtain ⟨hm0, hm1⟩ := (mem_firstColFinset_iff k m).1 hm
  rw [rectModeEigenvalue_vec2_eq, hm1]
  have hm0_le : ((m 0 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm0
  have hsq : ((m 0 + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
  simp only [Nat.zero_add, Nat.cast_one, one_pow]
  exact add_le_add_left (div_le_div_of_nonneg_right hsq (sq_nonneg x)) (1 / y ^ 2)

private theorem rectModeEigenvalue_ge_cases {j : ℕ} (hj1 : 1 ≤ j) {x y : ℝ} {m : Fin 2 → ℕ}
    (hm : m ∉ (Finset.range (j - 1)).image (fun p : ℕ ↦ ![p, 0])) :
    π ^ 2 * ((j : ℝ) ^ 2 / x ^ 2 + 1 / y ^ 2) ≤ rectModeEigenvalue ![x, y] m ∨
      π ^ 2 * (1 / x ^ 2 + 4 / y ^ 2) ≤ rectModeEigenvalue ![x, y] m := by
  rw [rectModeEigenvalue_vec2_eq]
  by_cases hm1 : m 1 = 0
  · left
    have hj_le : j - 1 ≤ m 0 := by
      by_contra hnot
      exact hm ((mem_firstColFinset_iff (j - 1) m).2 ⟨not_le.1 hnot, hm1⟩)
    have hm0_ge : (j : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) := by
      have : j ≤ m 0 + 1 := by omega
      exact_mod_cast this
    have hsq : (j : ℝ) ^ 2 ≤ ((m 0 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
    rw [hm1]
    simp only [Nat.zero_add, Nat.cast_one, one_pow]
    exact add_le_add_left (div_le_div_of_nonneg_right hsq (sq_nonneg x)) (1 / y ^ 2)
  · right
    have hm0_ge : (1 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m 0)
    have hm1_ge : (2 : ℝ) ≤ ((m 1 + 1 : ℕ) : ℝ) := by
      have : 2 ≤ m 1 + 1 := by omega
      exact_mod_cast this
    have hsq0 : (1 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hsq1 : (4 : ℝ) ≤ ((m 1 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
    exact add_le_add (div_le_div_of_nonneg_right hsq0 (sq_nonneg x))
      (div_le_div_of_nonneg_right hsq1 (sq_nonneg y))

private def posBaseD (j : ℕ) : ℝ :=
  4 * (j : ℝ) ^ 2 - 1

private def posBaseA (j : ℕ) : ℝ :=
  Real.sqrt (posBaseD j / 3)

private def posBaseB (j : ℕ) : ℝ :=
  Real.sqrt (posBaseD j / ((j : ℝ) ^ 2 - 1))

private theorem posBaseD_pos {j : ℕ} (hj : 2 ≤ j) : 0 < posBaseD j := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  dsimp only [posBaseD]
  nlinarith

private theorem posBaseA_sq {j : ℕ} (hj : 2 ≤ j) : posBaseA j ^ 2 = posBaseD j / 3 :=
  Real.sq_sqrt (div_nonneg (posBaseD_pos hj).le (by norm_num))

private theorem posBaseB_sq {j : ℕ} (hj : 2 ≤ j) :
    posBaseB j ^ 2 = posBaseD j / ((j : ℝ) ^ 2 - 1) := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hden : 0 < (j : ℝ) ^ 2 - 1 := by nlinarith
  exact Real.sq_sqrt (div_nonneg (posBaseD_pos hj).le hden.le)

private theorem lt_posBaseA {j : ℕ} (hj : 2 ≤ j) : (j : ℝ) < posBaseA j := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  refine Real.lt_sqrt_of_sq_lt ?_
  dsimp only [posBaseD]
  nlinarith

private theorem one_lt_posBaseA {j : ℕ} (hj : 2 ≤ j) : 1 < posBaseA j := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  linarith [lt_posBaseA hj]

private theorem posBaseA_pos {j : ℕ} (hj : 2 ≤ j) : 0 < posBaseA j :=
  lt_trans zero_lt_one (one_lt_posBaseA hj)

private theorem posBaseB_pos {j : ℕ} (hj : 2 ≤ j) : 0 < posBaseB j := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hden : 0 < (j : ℝ) ^ 2 - 1 := by nlinarith
  exact Real.sqrt_pos.2 (div_pos (posBaseD_pos hj) hden)

private theorem inv_posBaseA_sq {j : ℕ} (hj : 2 ≤ j) : 1 / posBaseA j ^ 2 = 3 / posBaseD j := by
  rw [posBaseA_sq hj, one_div_div]

private theorem inv_posBaseB_sq {j : ℕ} (hj : 2 ≤ j) :
    1 / posBaseB j ^ 2 = ((j : ℝ) ^ 2 - 1) / posBaseD j := by
  rw [posBaseB_sq hj, one_div_div]

private theorem posBase_id_j1 {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / posBaseB j ^ 2 = 1 := by
  have hD := (posBaseD_pos hj).ne'
  rw [div_eq_mul_one_div ((j : ℝ) ^ 2), inv_posBaseA_sq hj, inv_posBaseB_sq hj]
  field_simp [hD]
  dsimp only [posBaseD]
  ring

private theorem posBase_id_12 {j : ℕ} (hj : 2 ≤ j) :
    1 / posBaseA j ^ 2 + 4 / posBaseB j ^ 2 = 1 := by
  have hD := (posBaseD_pos hj).ne'
  rw [inv_posBaseA_sq hj, div_eq_mul_one_div 4, inv_posBaseB_sq hj]
  field_simp [hD]
  dsimp only [posBaseD]
  ring

private theorem eig_posBase_eq {j : ℕ} (hj : 2 ≤ j) :
    rect2Eigenvalue j (posBaseA j, posBaseB j) = π ^ 2 := by
  have hj1 : 1 ≤ j := by omega
  refine rect2Eigenvalue_eq_of_sets hj1 (posBaseA_pos hj) (posBaseB_pos hj)
    (firstColFinset_card j).ge ?_ (firstColFinset_card (j - 1)).le ?_
  · intro m hm
    exact (rectModeEigenvalue_le_of_mem_firstCol hm).trans_eq
      (by rw [posBase_id_j1 hj, mul_one])
  · intro m hm
    rcases rectModeEigenvalue_ge_cases (x := posBaseA j) (y := posBaseB j) hj1 hm with h | h
    · linarith [show π ^ 2 * ((j : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / posBaseB j ^ 2) = π ^ 2 by
        rw [posBase_id_j1 hj, mul_one]]
    · linarith [show π ^ 2 * (1 / posBaseA j ^ 2 + 4 / posBaseB j ^ 2) = π ^ 2 by
        rw [posBase_id_12 hj, mul_one]]

private def phiV (x : ℝ) : ℝ :=
  2 * invSqrtOneSub 1 x

private def phiH (j : ℕ) (x : ℝ) : ℝ :=
  invSqrtOneSub ((j : ℝ) ^ 2) x

private theorem phiV_pos {x : ℝ} (hx : 1 < x) : 0 < phiV x :=
  mul_pos two_pos (invSqrtOneSub_pos zero_lt_one (by simpa using hx))

private theorem phiV_sq {x : ℝ} (hx : 1 < x) : phiV x ^ 2 = 4 / (1 - 1 / x ^ 2) := by
  dsimp only [phiV]
  rw [mul_pow, invSqrtOneSub_sq zero_lt_one (by simpa using hx)]
  ring

private theorem phiH_pos {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : (j : ℝ) < x) : 0 < phiH j x :=
  invSqrtOneSub_pos (pow_pos (Nat.cast_pos.2 hj) 2)
    (by simpa [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) j)] using hx)

private theorem phiH_sq {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : (j : ℝ) < x) :
    phiH j x ^ 2 = 1 / (1 - (j : ℝ) ^ 2 / x ^ 2) :=
  invSqrtOneSub_sq (pow_pos (Nat.cast_pos.2 hj) 2)
    (by simpa [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) j)] using hx)

private theorem one_sub_inv_posBaseA_sq {j : ℕ} (hj : 2 ≤ j) :
    1 - 1 / posBaseA j ^ 2 = 4 / posBaseB j ^ 2 := by
  have hD := (posBaseD_pos hj).ne'
  rw [inv_posBaseA_sq hj, div_eq_mul_one_div 4, inv_posBaseB_sq hj]
  field_simp [hD]
  dsimp only [posBaseD]
  ring

private theorem one_sub_j_sq_div_posBaseA_sq {j : ℕ} (hj : 2 ≤ j) :
    1 - (j : ℝ) ^ 2 / posBaseA j ^ 2 = 1 / posBaseB j ^ 2 := by
  have hD := (posBaseD_pos hj).ne'
  rw [div_eq_mul_one_div ((j : ℝ) ^ 2), inv_posBaseA_sq hj, inv_posBaseB_sq hj]
  field_simp [hD]
  dsimp only [posBaseD]
  ring

private theorem phiV_posBaseA {j : ℕ} (hj : 2 ≤ j) : phiV (posBaseA j) = posBaseB j := by
  refine (sq_eq_sq₀ (phiV_pos (one_lt_posBaseA hj)).le (posBaseB_pos hj).le).1 ?_
  rw [phiV_sq (one_lt_posBaseA hj), one_sub_inv_posBaseA_sq hj, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (by norm_num)]

private theorem phiH_posBaseA {j : ℕ} (hj : 2 ≤ j) : phiH j (posBaseA j) = posBaseB j := by
  refine (sq_eq_sq₀ (phiH_pos (by omega) (lt_posBaseA hj)).le (posBaseB_pos hj).le).1 ?_
  rw [phiH_sq (by omega) (lt_posBaseA hj), one_sub_j_sq_div_posBaseA_sq hj, one_div_one_div]

private theorem exists_delta_posBaseV {j : ℕ} (hj : 2 ≤ j) :
    ∃ δ₀ > 0, δ₀ < posBaseA j - 1 ∧
      ∀ δ, 0 ≤ δ → δ ≤ δ₀ → rect2Eigenvalue j (posBaseA j - δ, phiV (posBaseA j - δ)) = π ^ 2 := by
  have hj1 : 1 ≤ j := by omega
  have hA_pos : 0 < posBaseA j := posBaseA_pos hj
  have h1_lt_A : 1 < posBaseA j := one_lt_posBaseA hj
  have hB_pos : 0 < posBaseB j := posBaseB_pos hj
  have hcont_V : ContinuousAt
      (fun x ↦ ((j - 1 : ℕ) : ℝ) ^ 2 / x ^ 2 + 1 / phiV x ^ 2) (posBaseA j) := by
    refine ContinuousAt.add
      (ContinuousAt.div continuousAt_const (continuousAt_id.pow 2) (pow_ne_zero 2 hA_pos.ne'))
      (ContinuousAt.div continuousAt_const (ContinuousAt.pow ?_ 2)
        (pow_ne_zero 2 (phiV_pos h1_lt_A).ne'))
    exact continuousAt_const.mul ((continuousOn_invSqrtOneSub zero_lt_one).continuousAt
      (isOpen_Ioi.mem_nhds (by simpa using h1_lt_A)))
  have hval_V :
      ((j - 1 : ℕ) : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / phiV (posBaseA j) ^ 2 < 1 := by
    have hj_pred : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
      linarith
    have hsq : ((j - 1 : ℕ) : ℝ) ^ 2 < (j : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (j - 1)]) hj_pred
    calc ((j - 1 : ℕ) : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / phiV (posBaseA j) ^ 2
        = ((j - 1 : ℕ) : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / posBaseB j ^ 2 := by
            rw [phiV_posBaseA hj]
      _ < (j : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / posBaseB j ^ 2 :=
          add_lt_add_left (div_lt_div_of_pos_right hsq (sq_pos_of_pos hA_pos)) _
      _ = 1 := posBase_id_j1 hj
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ :=
    Metric.mem_nhds_iff.1 (hcont_V.eventually (isOpen_Iio.mem_nhds hval_V))
  let δ₀ : ℝ := min (δ' / 2) ((posBaseA j - 1) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ'_pos) (by linarith)
  have hδ₀_ltA : δ₀ < posBaseA j - 1 :=
    (min_le_right _ _).trans_lt (half_lt_self (by linarith))
  refine ⟨δ₀, hδ₀_pos, hδ₀_ltA, fun δ hδ_nn hδ_le ↦ ?_⟩
  obtain rfl | hδ_pos := hδ_nn.eq_or_lt
  · simpa [sub_zero, phiV_posBaseA hj] using eig_posBase_eq hj
  let x : ℝ := posBaseA j - δ
  let y : ℝ := phiV x
  have hx1 : 1 < x := by dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := phiV_pos hx1
  have hdist : dist x (posBaseA j) < δ' := by
    rw [Real.dist_eq]
    dsimp only [x]
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt hδ_le ((min_le_left _ _).trans_lt (half_lt_self hδ'_pos))
  have hprev : ((j - 1 : ℕ) : ℝ) ^ 2 / x ^ 2 + 1 / y ^ 2 < 1 := hδ'_ball hdist
  have h12 : 1 / x ^ 2 + 4 / y ^ 2 = 1 := by
    dsimp only [y]
    rw [phiV_sq hx1, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num), add_sub_cancel]
  have hj1_gt : 1 < (j : ℝ) ^ 2 / x ^ 2 + 1 / y ^ 2 := by
    dsimp only [y]
    rw [phiV_sq hx1, one_div_div]
    have hrewrite : (j : ℝ) ^ 2 / x ^ 2 + (1 - 1 / x ^ 2) / 4 =
        1 / 4 + ((j : ℝ) ^ 2 - 1 / 4) / x ^ 2 := by ring
    have hA_eq : 1 / 4 + ((j : ℝ) ^ 2 - 1 / 4) / posBaseA j ^ 2 = 1 := by
      rw [div_eq_mul_one_div ((j : ℝ) ^ 2 - 1 / 4), inv_posBaseA_sq hj]
      field_simp [(posBaseD_pos hj).ne']
      dsimp only [posBaseD]
      ring
    rw [hrewrite]
    conv_lhs => rw [← hA_eq]
    have hx_lt_A : x < posBaseA j := by dsimp only [x]; linarith
    have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_gt : (0 : ℝ) < (j : ℝ) ^ 2 - 1 / 4 := by nlinarith
    exact add_lt_add_right
      (div_lt_div_of_pos_left hj_gt (sq_pos_of_pos hx_pos) (sq_lt_sq' (by linarith) hx_lt_A)) _
  let S_lt : Finset (Fin 2 → ℕ) := (Finset.range (j - 1)).image (fun p ↦ ![p, 0])
  have hnot_mem : ![0, 1] ∉ S_lt := by
    intro hmem
    have h1 := (mem_firstColFinset_iff (j - 1) ![0, 1]).1 hmem
    simp at h1
  have hcard_le : (insert ![0, 1] S_lt).card = j := by
    rw [Finset.card_insert_of_notMem hnot_mem, firstColFinset_card (j - 1)]
    omega
  refine rect2Eigenvalue_eq_of_sets hj1 hx_pos hy_pos hcard_le.ge ?_
    (firstColFinset_card (j - 1)).le ?_
  · intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm_lt
    · rw [rectModeEigenvalue_vec2_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_add, Nat.cast_one,
        one_pow, show ((1 + 1 : ℕ) : ℝ) ^ 2 = 4 by norm_num]
      rw [h12, mul_one]
    · exact ((rectModeEigenvalue_le_of_mem_firstCol hm_lt).trans
        (mul_le_mul_of_nonneg_left hprev.le (sq_nonneg π))).trans_eq (mul_one _)
  · intro m hm
    rcases rectModeEigenvalue_ge_cases (x := x) (y := y) hj1 hm with h | h
    · exact ((mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left hj1_gt.le (sq_nonneg π))).trans h
    · linarith [show π ^ 2 * (1 / x ^ 2 + 4 / y ^ 2) = π ^ 2 by rw [h12, mul_one]]

private theorem eig_posBaseH {j : ℕ} (hj : 2 ≤ j) {δ : ℝ} (hδ : 0 ≤ δ) :
    rect2Eigenvalue j (posBaseA j + δ, phiH j (posBaseA j + δ)) = π ^ 2 := by
  have hj1 : 1 ≤ j := by omega
  obtain rfl | hδ_pos := hδ.eq_or_lt
  · simpa [add_zero, phiH_posBaseA hj] using eig_posBase_eq hj
  let x : ℝ := posBaseA j + δ
  let y : ℝ := phiH j x
  have hxj : (j : ℝ) < x := lt_of_lt_of_le (lt_posBaseA hj) (by dsimp only [x]; linarith)
  have hx_pos : 0 < x := by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    linarith
  have hy_pos : 0 < y := phiH_pos hj1 hxj
  have hj1_eq : (j : ℝ) ^ 2 / x ^ 2 + 1 / y ^ 2 = 1 := by
    dsimp only [y]
    rw [phiH_sq hj1 hxj, one_div_one_div, add_sub_cancel]
  have h12_gt : 1 < 1 / x ^ 2 + 4 / y ^ 2 := by
    dsimp only [y]
    rw [phiH_sq hj1 hxj, div_div_eq_mul_div, div_one]
    have hrewrite : 1 / x ^ 2 + 4 * (1 - (j : ℝ) ^ 2 / x ^ 2) = 4 - posBaseD j / x ^ 2 := by
      dsimp only [posBaseD]
      ring
    have hA_eq : 4 - posBaseD j / posBaseA j ^ 2 = 1 := by
      rw [div_eq_mul_one_div (posBaseD j), inv_posBaseA_sq hj,
        mul_div_cancel₀ _ (posBaseD_pos hj).ne']
      norm_num
    rw [hrewrite]
    conv_lhs => rw [← hA_eq]
    have hA_lt_x : posBaseA j < x := by dsimp only [x]; linarith
    exact sub_lt_sub_left (div_lt_div_of_pos_left (posBaseD_pos hj)
      (sq_pos_of_pos (posBaseA_pos hj)) (sq_lt_sq' (by linarith [posBaseA_pos hj]) hA_lt_x)) 4
  refine rect2Eigenvalue_eq_of_sets hj1 hx_pos hy_pos (firstColFinset_card j).ge ?_
    (firstColFinset_card (j - 1)).le ?_
  · intro m hm
    exact (rectModeEigenvalue_le_of_mem_firstCol hm).trans_eq (by rw [hj1_eq, mul_one])
  · intro m hm
    rcases rectModeEigenvalue_ge_cases (x := x) (y := y) hj1 hm with h | h
    · linarith [show π ^ 2 * ((j : ℝ) ^ 2 / x ^ 2 + 1 / y ^ 2) = π ^ 2 by rw [hj1_eq, mul_one]]
    · exact ((mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left h12_gt.le (sq_nonneg π))).trans h

private def barPhi (j : ℕ) (δ : ℝ) : ℝ :=
  (phiV (posBaseA j - δ) + phiH j (posBaseA j + δ)) / 2

private theorem barPhi_zero {j : ℕ} (hj : 2 ≤ j) : barPhi j 0 = posBaseB j := by
  dsimp only [barPhi]
  rw [sub_zero, add_zero, phiV_posBaseA hj, phiH_posBaseA hj]
  ring

private theorem exists_delta_barPhi_lt {j : ℕ} (hj : 2 ≤ j) :
    ∃ δ₂ > 0, ∀ δ, 0 < δ → δ ≤ δ₂ → barPhi j δ < posBaseB j := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hA_pos : 0 < posBaseA j := posBaseA_pos hj
  have hB_pos : 0 < posBaseB j := posBaseB_pos hj
  have hderiv_V : HasDerivAt (fun δ ↦ phiV (posBaseA j - δ))
      (posBaseB j ^ 3 / (4 * posBaseA j ^ 3)) 0 := by
    have h1 := hasDerivAt_invSqrtOneSub zero_lt_one (by simpa using one_lt_posBaseA hj)
    have h2 : HasDerivAt phiV (2 * (-1 / (posBaseA j ^ 3 * (1 - 1 / posBaseA j ^ 2) *
        Real.sqrt (1 - 1 / posBaseA j ^ 2)))) (posBaseA j - 0) := by
      change HasDerivAt (fun y ↦ 2 * invSqrtOneSub 1 y) _ (posBaseA j - 0)
      simpa only [sub_zero] using h1.const_mul 2
    have h3 : HasDerivAt (fun δ : ℝ ↦ posBaseA j - δ) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (posBaseA j)
    refine (h2.comp (0 : ℝ) h3).congr_deriv ?_
    have hsqrtA : Real.sqrt (1 - 1 / posBaseA j ^ 2) = 2 / posBaseB j := by
      rw [one_sub_inv_posBaseA_sq hj, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hB_pos.le]
    rw [hsqrtA, one_sub_inv_posBaseA_sq hj]
    field_simp [hA_pos.ne', hB_pos.ne']
  have hderiv_H : HasDerivAt (fun δ ↦ phiH j (posBaseA j + δ))
      (-(j : ℝ) ^ 2 * posBaseB j ^ 3 / posBaseA j ^ 3) 0 := by
    have h1 : HasDerivAt (invSqrtOneSub ((j : ℝ) ^ 2))
        (-(j : ℝ) ^ 2 / (posBaseA j ^ 3 * (1 - (j : ℝ) ^ 2 / posBaseA j ^ 2) *
          Real.sqrt (1 - (j : ℝ) ^ 2 / posBaseA j ^ 2))) (posBaseA j + 0) := by
      simpa only [add_zero] using hasDerivAt_invSqrtOneSub (by positivity)
        (by simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j)] using lt_posBaseA hj)
    have h2 : HasDerivAt (fun δ : ℝ ↦ posBaseA j + δ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (posBaseA j)
    refine (h1.comp (0 : ℝ) h2).congr_deriv ?_
    have hsqrtA : Real.sqrt (1 - (j : ℝ) ^ 2 / posBaseA j ^ 2) = 1 / posBaseB j := by
      rw [one_sub_j_sq_div_posBaseA_sq hj, Real.sqrt_div zero_le_one,
        Real.sqrt_one, Real.sqrt_sq hB_pos.le]
    rw [hsqrtA, one_sub_j_sq_div_posBaseA_sq hj]
    field_simp [hA_pos.ne', hB_pos.ne']
  have hderiv_bar : HasDerivAt (barPhi j)
      (-((j : ℝ) ^ 2 - 1 / 4) * posBaseB j ^ 3 / (2 * posBaseA j ^ 3)) 0 := by
    have hadd := (hderiv_V.add hderiv_H).div_const 2
    refine hadd.congr_deriv ?_
    field_simp [hA_pos.ne']
    ring
  have hd_neg : -((j : ℝ) ^ 2 - 1 / 4) * posBaseB j ^ 3 / (2 * posBaseA j ^ 3) < 0 := by
    have hj_gt : (0 : ℝ) < (j : ℝ) ^ 2 - 1 / 4 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hj_gt) (pow_pos hB_pos 3))
      (mul_pos two_pos (pow_pos hA_pos 3))
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ :=
    Metric.mem_nhds_iff.1 (neg_of_hasDerivAt_neg hderiv_bar hd_neg)
  refine ⟨δ' / 2, half_pos hδ'_pos, fun δ hδ_pos hδ_le ↦ ?_⟩
  rw [← barPhi_zero hj]
  refine hδ'_ball ?_ hδ_pos
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
  exact lt_of_le_of_lt hδ_le (half_lt_self hδ'_pos)

private theorem pi_sq_lt_rect2Eigenvalue_barPhi {j : ℕ} (hj : 2 ≤ j) {y : ℝ}
    (hy_pos : 0 < y) (hy_lt : y < posBaseB j) :
    π ^ 2 < rect2Eigenvalue j (posBaseA j, y) := by
  have hj1 : 1 ≤ j := by omega
  have hy_sq : y ^ 2 < posBaseB j ^ 2 := pow_lt_pow_left₀ hy_lt hy_pos.le (by norm_num)
  have hy_inv_gt : 1 / posBaseB j ^ 2 < 1 / y ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hy_pos) hy_sq
  refine lt_rect2Eigenvalue_of_set hj1 (posBaseA_pos hj) hy_pos
    (firstColFinset_card (j - 1)).le ?_
  intro m hm
  rcases rectModeEigenvalue_ge_cases (x := posBaseA j) (y := y) hj1 hm with h | h
  · refine lt_of_lt_of_le ?_ h
    calc π ^ 2 = π ^ 2 * ((j : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / posBaseB j ^ 2) := by
          rw [posBase_id_j1 hj, mul_one]
      _ < π ^ 2 * ((j : ℝ) ^ 2 / posBaseA j ^ 2 + 1 / y ^ 2) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hy_inv_gt)
            (sq_pos_of_pos Real.pi_pos)
  · refine lt_of_lt_of_le ?_ h
    have h4_lt : 4 / posBaseB j ^ 2 < 4 / y ^ 2 := by
      calc 4 / posBaseB j ^ 2 = 4 * (1 / posBaseB j ^ 2) := by ring
        _ < 4 * (1 / y ^ 2) := mul_lt_mul_of_pos_left hy_inv_gt (by norm_num)
        _ = 4 / y ^ 2 := by ring
    calc π ^ 2 = π ^ 2 * (1 / posBaseA j ^ 2 + 4 / posBaseB j ^ 2) := by
          rw [posBase_id_12 hj, mul_one]
      _ < π ^ 2 * (1 / posBaseA j ^ 2 + 4 / y ^ 2) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl h4_lt)
            (sq_pos_of_pos Real.pi_pos)

/-- Planar positive-ratio perturbation: for every `j ≥ 2`, there exists `rPlus > 1` such that
every `σ ∈ [1, rPlus]` is realized as `λ_j((K + L)/2) / λ_j(K)` for two planar rectangles
`K, L` with `λ_j(K) = λ_j(L)`. -/
theorem lem_2D_wierdBox_pos {j : ℕ} (hj : 2 ≤ j) :
    ∃ rPlus : ℝ, 1 < rPlus ∧
      ∀ {σ : ℝ}, σ ∈ Set.Icc (1 : ℝ) rPlus →
        ∃ a b : Fin 2 → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
          TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j =
            TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) j ∧
          TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior ((1 / 2 : ℝ) • rectBox a + (1 / 2 : ℝ) • rectBox b)) j =
            σ * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j := by
  have hj1 : 1 ≤ j := by omega
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ltA, heig_V⟩ := exists_delta_posBaseV hj
  obtain ⟨δ₂, hδ₂_pos, hbar_lt_B⟩ := exists_delta_barPhi_lt hj
  let δ_ast : ℝ := min δ₀ δ₂
  have hδ_ast_pos : 0 < δ_ast := lt_min hδ₀_pos hδ₂_pos
  have hbar_pos : ∀ δ, 0 ≤ δ → δ ≤ δ_ast → 0 < barPhi j δ := fun δ hδ_nn hδ_le ↦ by
    have h1 : 1 < posBaseA j - δ := by linarith [hδ_le.trans (min_le_left δ₀ δ₂)]
    have h2 : (j : ℝ) < posBaseA j + δ := by linarith [lt_posBaseA hj]
    exact half_pos (add_pos (phiV_pos h1) (phiH_pos hj1 h2))
  let ρ_pos : ℝ → ℝ := fun δ ↦ rect2Eigenvalue j (posBaseA j, barPhi j δ) / π ^ 2
  have hρ_cont : ContinuousOn ρ_pos (Set.Icc 0 δ_ast) := by
    refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ pow_ne_zero 2 Real.pi_ne_zero
    refine (lem_continuity hj1).comp ?_ fun δ hδ ↦
      ⟨posBaseA_pos hj, hbar_pos δ hδ.1 hδ.2⟩
    refine ContinuousOn.prodMk continuousOn_const (ContinuousOn.div_const ?_ 2)
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.mul continuousOn_const
        ((continuousOn_invSqrtOneSub zero_lt_one).comp
          (continuous_const.sub continuous_id).continuousOn fun δ hδ ↦ ?_)
      have h1 : 1 < posBaseA j - δ := by linarith [hδ.2.trans (min_le_left δ₀ δ₂)]
      simpa using h1
    · refine (continuousOn_invSqrtOneSub (by positivity)).comp
        (continuous_const.add continuous_id).continuousOn fun δ hδ ↦ ?_
      have h2 : (j : ℝ) < posBaseA j + δ := by linarith [hδ.1, lt_posBaseA hj]
      simpa [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) j)] using h2
  have hρ_0 : ρ_pos 0 = 1 := by
    dsimp only [ρ_pos]
    rw [barPhi_zero hj, eig_posBase_eq hj, div_self (pow_ne_zero 2 Real.pi_ne_zero)]
  have hρ_gt : ∀ δ ∈ Set.Ioc 0 δ_ast, 1 < ρ_pos δ := fun δ hδ ↦
    (one_lt_div (pow_pos Real.pi_pos 2)).2 (pi_sq_lt_rect2Eigenvalue_barPhi hj
      (hbar_pos δ hδ.1.le hδ.2) (hbar_lt_B δ hδ.1 (hδ.2.trans (min_le_right _ _))))
  obtain ⟨δ_max, hδ_max_mem, hδ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hδ_ast_pos.le) hρ_cont
  let rPlus : ℝ := ρ_pos δ_max
  have hrPlus_gt : 1 < rPlus :=
    lt_of_lt_of_le (hρ_gt δ_ast ⟨hδ_ast_pos, le_rfl⟩)
      (hδ_max ⟨hδ_ast_pos.le, le_rfl⟩)
  refine ⟨rPlus, hrPlus_gt, fun {σ} hσ ↦ ?_⟩
  have hsub_Icc : Set.Icc 0 δ_max ⊆ Set.Icc 0 δ_ast := Set.Icc_subset_Icc_right hδ_max_mem.2
  obtain ⟨δ, hδ_mem, hρδ⟩ :=
    intermediate_value_Icc hδ_max_mem.1 (hρ_cont.mono hsub_Icc) (hρ_0 ▸ hσ)
  have hδ_Icc : δ ∈ Set.Icc 0 δ_ast := hsub_Icc hδ_mem
  have ha0 : 0 < posBaseA j - δ := by linarith [hδ_Icc.2.trans (min_le_left δ₀ δ₂)]
  have ha1 : 0 < phiV (posBaseA j - δ) :=
    phiV_pos (by linarith [hδ_Icc.2.trans (min_le_left δ₀ δ₂)])
  have hb0 : 0 < posBaseA j + δ := by linarith [hδ_Icc.1, posBaseA_pos hj]
  have hb1 : 0 < phiH j (posBaseA j + δ) := phiH_pos hj1 (by linarith [hδ_Icc.1, lt_posBaseA hj])
  let a : Fin 2 → ℝ := ![posBaseA j - δ, phiV (posBaseA j - δ)]
  let b : Fin 2 → ℝ := ![posBaseA j + δ, phiH j (posBaseA j + δ)]
  have ha : ∀ i, 0 < a i := pos_vec2 ha0 ha1
  have hb : ∀ i, 0 < b i := pos_vec2 hb0 hb1
  have heig_a :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j = π ^ 2 := by
    simpa [rect2Eigenvalue_def] using heig_V δ hδ_Icc.1 (hδ_Icc.2.trans (min_le_left _ _))
  have heig_b :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) j = π ^ 2 := by
    simpa [rect2Eigenvalue_def] using eig_posBaseH hj hδ_Icc.1
  have hmid_vec : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = ![posBaseA j, barPhi j δ] := by
    ext i
    fin_cases i <;>
      · simp [a, b, barPhi]
        ring
  refine ⟨a, b, ha, hb, heig_a.trans heig_b.symm, ?_⟩
  rw [midpoint_rectBox_eq ha hb, hmid_vec,
    ← rect2Eigenvalue_def j (posBaseA j, barPhi j δ), heig_a]
  have hpi2 : (π ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  calc rect2Eigenvalue j (posBaseA j, barPhi j δ)
      = ρ_pos δ * π ^ 2 := (div_mul_cancel₀ _ hpi2).symm
    _ = σ * π ^ 2 := by rw [hρδ]

/-! ### 2D Negative-Ratio Perturbation (`lem_2D_wierdBox_neg`) -/

private theorem rect2Eigenvalue_swap (j : ℕ) (x y : ℝ) :
    rect2Eigenvalue j (y, x) = rect2Eigenvalue j (x, y) := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hcomp : ![x, y] ∘ σ = ![y, x] := by
    ext i
    fin_cases i <;> simp [σ]
  have hzero : (0 : Fin 2 → ℝ) ∘ σ = 0 := rfl
  rw [rect2Eigenvalue_def, rect2Eigenvalue_def,
    opensInterior_rectBox ![y, x], opensInterior_rectBox ![x, y], ← hcomp, ← hzero]
  exact Spectral.dirichletVariationalEigenvalue_openBox_comp_equiv σ 0 ![x, y] j

private theorem pi_sq_le_rect2Eigenvalue {j : ℕ} (hj : 1 ≤ j) {a : ℝ} (ha : 0 < a) :
    π ^ 2 ≤ rect2Eigenvalue j (a, 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨e, -, heq⟩ := fact_eigOnBox (N := 2) (by norm_num) (pos_vec2 ha zero_lt_one)
  rw [rect2Eigenvalue_def, heq k, rectModeEigenvalue_vec2_eq]
  have hm0_pos : (0 : ℝ) ≤ ((e k 0 + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 := by positivity
  have hm1_ge : (1 : ℝ) ≤ ((e k 1 + 1 : ℕ) : ℝ) ^ 2 / 1 ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((e k 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (e k 1)
    simpa using sq_le_sq' (by linarith) h1
  calc π ^ 2 = π ^ 2 * (0 + 1) := by ring
    _ ≤ π ^ 2 * (((e k 0 + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 + ((e k 1 + 1 : ℕ) : ℝ) ^ 2 / 1 ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hm0_pos hm1_ge) (sq_nonneg π)

/-- Planar negative-ratio perturbation: for every `j ≥ 2`, there exists `rMinus ∈ (0, 1)` such
that every `σ ∈ [rMinus, 1]` is realized as `λ_j((K + L)/2) / λ_j(K)` for two planar rectangles
`K, L` with `λ_j(K) = λ_j(L)`. -/
theorem lem_2D_wierdBox_neg {j : ℕ} (hj : 2 ≤ j) :
    ∃ rMinus : ℝ, rMinus ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {σ : ℝ}, σ ∈ Set.Icc rMinus 1 →
        ∃ a b : Fin 2 → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
          TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j =
            TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) j ∧
          TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior ((1 / 2 : ℝ) • rectBox a + (1 / 2 : ℝ) • rectBox b)) j =
            σ * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j := by
  have hj1 : 1 ≤ j := by omega
  let c₁ : ℝ := rect2Eigenvalue j (1, 1)
  have hc₁_pos : 0 < c₁ :=
    lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) (pi_sq_le_rect2Eigenvalue hj1 zero_lt_one)
  let ρ_neg : ℝ → ℝ := fun a ↦ 4 * c₁ / ((a + 1) ^ 2 * rect2Eigenvalue j (a, 1))
  have hρ_1 : ρ_neg 1 = 1 := by
    dsimp only [ρ_neg, c₁]
    have hne : rect2Eigenvalue j (1, 1) ≠ 0 := hc₁_pos.ne'
    field_simp [hne]
    ring
  have hρ_pos : ∀ a : ℝ, 0 < a → 0 < ρ_neg a := by
    intro a ha
    have ha1 : 0 < a + 1 := by linarith
    have heig : 0 < rect2Eigenvalue j (a, 1) :=
      lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) (pi_sq_le_rect2Eigenvalue hj1 ha)
    exact div_pos (mul_pos (by norm_num) hc₁_pos) (mul_pos (sq_pos_of_pos ha1) heig)
  have hρ_bound : ∀ a : ℝ, 0 < a → ρ_neg a ≤ 4 * c₁ / (π ^ 2 * (a + 1) ^ 2) := by
    intro a ha
    have ha1 : 0 < a + 1 := by linarith
    have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    have hle : π ^ 2 * (a + 1) ^ 2 ≤ (a + 1) ^ 2 * rect2Eigenvalue j (a, 1) := by
      rw [mul_comm (π ^ 2)]
      exact mul_le_mul_of_nonneg_left (pi_sq_le_rect2Eigenvalue hj1 ha) (sq_nonneg _)
    exact div_le_div_of_nonneg_left (mul_pos (by norm_num) hc₁_pos).le
      (mul_pos hpi2 (sq_pos_of_pos ha1)) hle
  have htend_den : Tendsto (fun a : ℝ ↦ π ^ 2 * (a + 1) ^ 2) atTop atTop := by
    refine Tendsto.const_mul_atTop (sq_pos_of_pos Real.pi_pos) ?_
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add (tendsto_const_nhds))
  have htend_ub : Tendsto (fun a : ℝ ↦ 4 * c₁ / (π ^ 2 * (a + 1) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend_den
  have hev_lt : ∀ᶠ a : ℝ in atTop, 4 * c₁ / (π ^ 2 * (a + 1) ^ 2) < 1 :=
    htend_ub.eventually (isOpen_Iio.mem_nhds zero_lt_one)
  obtain ⟨a_ast, ha_ast_gt, ha_ast_ub⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and hev_lt).exists
  have ha_ast_pos : 0 < a_ast := by linarith
  let rMinus : ℝ := ρ_neg a_ast
  have hrMinus_mem : rMinus ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hρ_pos a_ast ha_ast_pos, lt_of_le_of_lt (hρ_bound a_ast ha_ast_pos) ha_ast_ub⟩
  refine ⟨rMinus, hrMinus_mem, fun {σ} hσ ↦ ?_⟩
  have hρ_cont : ContinuousOn ρ_neg (Set.Icc 1 a_ast) := by
    refine ContinuousOn.div continuousOn_const (ContinuousOn.mul ?_ ?_) fun a ha ↦ ?_
    · exact ((continuous_id.add continuous_const).pow 2).continuousOn
    · exact (lem_continuity hj1).comp
        (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun x hx ↦ ⟨zero_lt_one.trans_le hx.1, zero_lt_one⟩
    · have ha0 : 0 < a := by linarith [ha.1]
      have ha1 : 0 < a + 1 := by linarith [ha.1]
      have heig : 0 < rect2Eigenvalue j (a, 1) :=
        lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) (pi_sq_le_rect2Eigenvalue hj1 ha0)
      exact mul_ne_zero (pow_ne_zero 2 ha1.ne') heig.ne'
  obtain ⟨a, ha_mem, hρa⟩ :=
    intermediate_value_Icc' ha_ast_gt.le hρ_cont (hρ_1 ▸ hσ)
  have ha0 : 0 < a := by linarith [ha_mem.1]
  let vecA : Fin 2 → ℝ := ![a, 1]
  let vecB : Fin 2 → ℝ := ![1, a]
  have hvecA : ∀ i, 0 < vecA i := pos_vec2 ha0 zero_lt_one
  have hvecB : ∀ i, 0 < vecB i := pos_vec2 zero_lt_one ha0
  have heig_eq :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox vecA)) j =
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox vecB)) j := by
    simpa [rect2Eigenvalue_def] using (rect2Eigenvalue_swap j a 1).symm
  have hmid_vec : (1 / 2 : ℝ) • vecA + (1 / 2 : ℝ) • vecB = ((a + 1) / 2) • ![1, 1] := by
    ext i
    fin_cases i <;>
      · simp [vecA, vecB]
        ring
  have hmid_box :
      (1 / 2 : ℝ) • rectBox vecA + (1 / 2 : ℝ) • rectBox vecB =
        ((a + 1) / 2) • rectBox ![1, 1] := by
    rw [midpoint_rectBox_eq hvecA hvecB, hmid_vec,
      smul_rectBox (by linarith : (0 : ℝ) ≤ (a + 1) / 2)
        (nonneg_of_pos (pos_vec2 zero_lt_one zero_lt_one))]
  have hmid_eig :
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • rectBox vecA + (1 / 2 : ℝ) • rectBox vecB)) j =
        4 * c₁ / (a + 1) ^ 2 := by
    rw [hmid_box, fact_eigHo (isConvexBody_rectBox (pos_vec2 zero_lt_one zero_lt_one)) hj1
      (by linarith : 0 < (a + 1) / 2), ← rect2Eigenvalue_def j (1, 1)]
    have ha1_pos : 0 < a + 1 := by linarith
    have hrpow : ((a + 1) / 2) ^ (-2 : ℝ) = 4 / (a + 1) ^ 2 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
      field_simp [ha1_pos.ne']
      ring
    rw [hrpow]
    change 4 / (a + 1) ^ 2 * c₁ = 4 * c₁ / (a + 1) ^ 2
    ring
  refine ⟨vecA, vecB, hvecA, hvecB, heig_eq, ?_⟩
  rw [hmid_eig, show vecA = ![a, 1] from rfl, ← rect2Eigenvalue_def j (a, 1)]
  have ha1_pos : 0 < a + 1 := by linarith
  have heig_a_pos : 0 < rect2Eigenvalue j (a, 1) :=
    lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) (pi_sq_le_rect2Eigenvalue hj1 ha0)
  have hρ_eq : 4 * c₁ = σ * ((a + 1) ^ 2 * rect2Eigenvalue j (a, 1)) := by
    dsimp only [ρ_neg] at hρa
    exact (div_eq_iff (mul_ne_zero (pow_ne_zero 2 ha1_pos.ne') heig_a_pos.ne')).1 hρa
  field_simp [ha1_pos.ne']
  linarith

/-! ### Product-Box Eigenvalues and Arbitrary-Dimension Perturbation (`prop_wierdBox`) -/

private def joinMode {N : ℕ} (hN : 3 ≤ N) (m2 : Fin 2 → ℕ) (mP : Fin (N - 2) → ℕ) :
    Fin N → ℕ :=
  Fin.append m2 mP ∘ Fin.cast (by omega)

private def splitMode {N : ℕ} (hN : 3 ≤ N) (m : Fin N → ℕ) :
    (Fin 2 → ℕ) × (Fin (N - 2) → ℕ) :=
  (fun i ↦ m (Fin.cast (by omega) (Fin.castAdd (N - 2) i)),
   fun i ↦ m (Fin.cast (by omega) (Fin.natAdd 2 i)))

private theorem splitMode_joinMode {N : ℕ} (hN : 3 ≤ N) (m2 : Fin 2 → ℕ) (mP : Fin (N - 2) → ℕ) :
    splitMode hN (joinMode hN m2 mP) = (m2, mP) := by
  ext i
  · simp [splitMode, joinMode]
  · simp [splitMode, joinMode]

private theorem joinMode_splitMode {N : ℕ} (hN : 3 ≤ N) (m : Fin N → ℕ) :
    joinMode hN (splitMode hN m).1 (splitMode hN m).2 = m := by
  ext idx
  have hidx : idx = Fin.cast (by omega : 2 + (N - 2) = N)
      (Fin.cast (by omega : N = 2 + (N - 2)) idx) := by
    ext
    rfl
  conv_rhs => rw [hidx]
  change Fin.append (splitMode hN m).1 (splitMode hN m).2
    (Fin.cast (by omega : N = 2 + (N - 2)) idx) = _
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) (Fin.cast (by omega : N = 2 + (N - 2)) idx)
  · simp [splitMode]
  · simp [splitMode]

private theorem joinMode_injective_left {N : ℕ} (hN : 3 ≤ N) (mP : Fin (N - 2) → ℕ) :
    Function.Injective (fun m2 : Fin 2 → ℕ ↦ joinMode hN m2 mP) := by
  intro m2 m2' h
  have hs := congrArg (fun x ↦ (splitMode hN x).1) h
  simpa [splitMode_joinMode] using hs

private theorem rectModeEigenvalue_joinMode {N : ℕ} (hN : 3 ≤ N)
    (a2 : Fin 2 → ℝ) (aP : Fin (N - 2) → ℝ) (m2 : Fin 2 → ℕ) (mP : Fin (N - 2) → ℕ) :
    rectModeEigenvalue (N := N) (Fin.append a2 aP ∘ Fin.cast (by omega)) (joinMode hN m2 mP) =
      rectModeEigenvalue a2 m2 + rectModeEigenvalue aP mP := by
  rw [rectModeEigenvalue_def, rectModeEigenvalue_def, rectModeEigenvalue_def]
  let eCast : Fin N ≃ Fin (2 + (N - 2)) :=
    { toFun := Fin.cast (by omega)
      invFun := Fin.cast (by omega)
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  have hsum : ∑ i : Fin N,
      (((joinMode hN m2 mP i + 1 : ℕ) : ℝ) * π /
        (Fin.append a2 aP ∘ Fin.cast (by omega)) i) ^ 2 =
      ∑ k : Fin (2 + (N - 2)),
        (((Fin.append m2 mP k + 1 : ℕ) : ℝ) * π / Fin.append a2 aP k) ^ 2 := by
    refine Fintype.sum_equiv eCast _ _ fun i ↦ ?_
    simp only [eCast, Equiv.coe_fn_mk, joinMode, Function.comp_apply]
  rw [hsum, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Product-box spectral separation: if `P` is a box in `ℝ^{N-2}` (`N ≥ 3`) and `A` is a planar
rectangle with `λ_2(P) - λ_1(P) > λ_j(A)`, then `λ_i(A × P) = λ_i(A) + λ_1(P)` for all
`1 ≤ i ≤ j`. -/
theorem claim_eigOnProduct {N : ℕ} (hN : 3 ≤ N) {j : ℕ} (hj : 1 ≤ j)
    {a2 : Fin 2 → ℝ} (ha2 : ∀ i, 0 < a2 i)
    {aP : Fin (N - 2) → ℝ} (haP : ∀ i, 0 < aP i)
    (hgap :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2 -
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 >
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) j) :
    ∀ i ∈ Finset.Icc 1 j,
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior (rectBox (N := N) (Fin.append a2 aP ∘ Fin.cast (by omega)))) i =
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) i +
          TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 := by
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi.1
  have hNP : 1 ≤ N - 2 := by omega
  obtain ⟨e2, hmono2, heq2⟩ := fact_eigOnBox (N := 2) (by norm_num) ha2
  obtain ⟨eP, hmonoP, heqP⟩ := fact_eigOnBox hNP haP
  let aProd : Fin N → ℝ := Fin.append a2 aP ∘ Fin.cast (by omega)
  have haProd : ∀ idx : Fin N, 0 < aProd idx := by
    intro idx
    change 0 < Fin.append a2 aP (Fin.cast (by omega) idx)
    refine Fin.addCases (fun i2 ↦ ?_) (fun iP ↦ ?_) (Fin.cast (by omega : N = 2 + (N - 2)) idx)
    · simpa using ha2 i2
    · simpa using haP iP
  let lam_i_A : ℝ :=
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) (k + 1)
  let lam_j_A : ℝ :=
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) j
  let lam_1_P : ℝ :=
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1
  let lam_2_P : ℝ :=
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2
  have hlam_i_eq : lam_i_A = rectModeEigenvalue a2 (e2 k) := heq2 k
  have hlam_j_eq : lam_j_A = rectModeEigenvalue a2 (e2 (j - 1)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj
    have hjm : j - 1 = m := by omega
    rw [hjm]
    conv_lhs => dsimp only [lam_j_A]; rw [hm]
    exact heq2 m
  have hlam_i_le_j : lam_i_A ≤ lam_j_A := by
    rw [hlam_i_eq, hlam_j_eq]
    exact hmono2 (by omega)
  have hlam_1_P_eq : lam_1_P = rectModeEigenvalue aP (eP 0) := heqP 0
  have hlam_2_P_eq : lam_2_P = rectModeEigenvalue aP (eP 1) := heqP 1
  let S : Finset (Fin N → ℕ) :=
    (Finset.range (k + 1)).image (fun p ↦ joinMode hN (e2 p) (eP 0))
  have hS_card : S.card = k + 1 := by
    have hinj : Function.Injective (fun p ↦ joinMode hN (e2 p) (eP 0)) :=
      (joinMode_injective_left hN (eP 0)).comp e2.injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hup :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aProd)) (k + 1) ≤
        lam_i_A + lam_1_P := by
    refine dirichletVariationalEigenvalue_rectBox_le_of_finset (by omega) haProd hS_card.ge ?_
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    rw [rectModeEigenvalue_joinMode, hlam_i_eq, hlam_1_P_eq]
    exact add_le_add_left (hmono2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))) _
  let S' : Finset (Fin N → ℕ) :=
    (Finset.range k).image (fun p ↦ joinMode hN (e2 p) (eP 0))
  have hS'_card : S'.card = k := by
    have hinj : Function.Injective (fun p ↦ joinMode hN (e2 p) (eP 0)) :=
      (joinMode_injective_left hN (eP 0)).comp e2.injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hlow :
      lam_i_A + lam_1_P ≤
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aProd)) (k + 1) := by
    refine le_dirichletVariationalEigenvalue_rectBox_of_finset (by omega) haProd hS'_card.le ?_
    intro m hm
    have hm_split : m = joinMode hN (splitMode hN m).1 (splitMode hN m).2 :=
      (joinMode_splitMode hN m).symm
    rw [hm_split, rectModeEigenvalue_joinMode]
    by_cases hmP : (splitMode hN m).2 = eP 0
    · have hk_le : k ≤ e2.symm (splitMode hN m).1 := by
        by_contra hnot
        refine hm (Finset.mem_image.2
          ⟨e2.symm (splitMode hN m).1, Finset.mem_range.2 (not_le.1 hnot), ?_⟩)
        rw [e2.apply_symm_apply, ← hmP, ← hm_split]
      have hle_m : rectModeEigenvalue a2 (e2 k) ≤ rectModeEigenvalue a2 (splitMode hN m).1 := by
        simpa using hmono2 hk_le
      rw [hlam_i_eq, hlam_1_P_eq, hmP]
      exact add_le_add_left hle_m _
    · have h1_le : 1 ≤ eP.symm (splitMode hN m).2 := by
        by_contra hnot
        have h0 : eP.symm (splitMode hN m).2 = 0 := by omega
        exact hmP (by simpa [h0] using (eP.apply_symm_apply (splitMode hN m).2).symm)
      have hP_ge : lam_2_P ≤ rectModeEigenvalue aP (splitMode hN m).2 := by
        rw [hlam_2_P_eq]
        simpa using hmonoP h1_le
      have hA_nn : 0 ≤ rectModeEigenvalue a2 (splitMode hN m).1 :=
        rectModeEigenvalue_nonneg _ _
      have hgap' : lam_i_A + lam_1_P < lam_2_P := by
        have hg : lam_j_A < lam_2_P - lam_1_P := hgap
        linarith
      linarith
  exact le_antisymm hup hlow

private theorem closedBox_eq_vadd_rectBox {d : ℕ} (c d' : Fin d → ℝ) :
    TauCeti.PDE.closedBox c d' = (WithLp.toLp 2 c) +ᵥ rectBox (d' - c) := by
  ext x
  simp only [TauCeti.PDE.mem_closedBox, Set.mem_vadd_set, mem_rectBox_iff, vadd_eq_add]
  constructor
  · intro hx
    refine ⟨x - WithLp.toLp 2 c, fun i ↦ ?_, add_sub_cancel _ _⟩
    change 0 ≤ x i - c i ∧ x i - c i ≤ d' i - c i
    exact ⟨sub_nonneg.2 (hx i).1, sub_le_sub_right (hx i).2 (c i)⟩
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    change 0 ≤ y i ∧ y i ≤ d' i - c i at hyi
    change c i ≤ c i + y i ∧ c i + y i ≤ d' i
    exact ⟨le_add_of_nonneg_right hyi.1, by linarith [hyi.2]⟩

private theorem dirichletVariationalEigenvalue_closedBox_eq_rectBox {d : ℕ}
    (c d' : Fin d → ℝ) (n : ℕ) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (TauCeti.PDE.closedBox c d')) n =
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox (d' - c))) n := by
  rw [closedBox_eq_vadd_rectBox, Spectral.dirichletVariationalEigenvalue_interior_vadd]

/-- Arbitrary-position closed-box form of `claim_eigOnProduct`: for any axis-aligned planar
rectangle `A = [c₂(0), d₂(0)] × [c₂(1), d₂(1)]` and `N - 2`-dimensional rectangular box
`P = ∏ [cP(k), dP(k)]` (`N ≥ 3`) with `λ_2(P) - λ_1(P) > λ_j(A)`, one has
`λ_i(A × P) = λ_i(A) + λ_1(P)` for all `1 ≤ i ≤ j`. -/
theorem claim_eigOnProduct_closedBox {N : ℕ} (hN : 3 ≤ N) {j : ℕ} (hj : 1 ≤ j)
    {c2 d2 : Fin 2 → ℝ} (hcd2 : ∀ i, c2 i < d2 i)
    {cP dP : Fin (N - 2) → ℝ} (hcdP : ∀ i, cP i < dP i)
    (hgap :
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior (TauCeti.PDE.closedBox cP dP)) 2 -
        TauCeti.PDE.dirichletVariationalEigenvalue
          (Opens.interior (TauCeti.PDE.closedBox cP dP)) 1 >
        TauCeti.PDE.dirichletVariationalEigenvalue
          (Opens.interior (TauCeti.PDE.closedBox c2 d2)) j) :
    ∀ i ∈ Finset.Icc 1 j,
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior (TauCeti.PDE.closedBox (d := N)
          (Fin.append c2 cP ∘ Fin.cast (by omega))
          (Fin.append d2 dP ∘ Fin.cast (by omega)))) i =
        TauCeti.PDE.dirichletVariationalEigenvalue
          (Opens.interior (TauCeti.PDE.closedBox c2 d2)) i +
          TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (TauCeti.PDE.closedBox cP dP)) 1 := by
  have ha2 : ∀ i, 0 < (d2 - c2) i := fun i ↦ sub_pos.2 (hcd2 i)
  have haP : ∀ i, 0 < (dP - cP) i := fun i ↦ sub_pos.2 (hcdP i)
  rw [dirichletVariationalEigenvalue_closedBox_eq_rectBox,
    dirichletVariationalEigenvalue_closedBox_eq_rectBox,
    dirichletVariationalEigenvalue_closedBox_eq_rectBox] at hgap
  have hdiff :
      (Fin.append d2 dP ∘ Fin.cast (by omega) : Fin N → ℝ) -
        Fin.append c2 cP ∘ Fin.cast (by omega) =
        Fin.append (d2 - c2) (dP - cP) ∘ Fin.cast (by omega) := by
    ext idx
    change Fin.append d2 dP (Fin.cast (by omega) idx) -
        Fin.append c2 cP (Fin.cast (by omega) idx) =
      Fin.append (d2 - c2) (dP - cP) (Fin.cast (by omega) idx)
    refine Fin.addCases (fun i2 ↦ by simp) (fun iP ↦ by simp)
      (Fin.cast (by omega : N = 2 + (N - 2)) idx)
  intro i hi
  rw [dirichletVariationalEigenvalue_closedBox_eq_rectBox, hdiff,
    dirichletVariationalEigenvalue_closedBox_eq_rectBox,
    dirichletVariationalEigenvalue_closedBox_eq_rectBox]
  exact claim_eigOnProduct hN hj ha2 haP hgap i hi

private theorem cube_eigenvalue_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox (fun _ : Fin d ↦ ε))) 1 =
      (d : ℝ) * π ^ 2 / ε ^ 2 := by
  let q : Fin d → ℝ := fun _ ↦ ε
  have hq : ∀ i, 0 < q i := fun _ ↦ hε
  let M : ℝ := (d : ℝ) * π ^ 2 / ε ^ 2
  have hS_le : ({0} : Finset (Fin d → ℕ)).card = 1 := Finset.card_singleton 0
  have hS_lt : (∅ : Finset (Fin d → ℕ)).card = 0 := Finset.card_empty
  have hup :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox q)) 1 ≤ M := by
    refine dirichletVariationalEigenvalue_rectBox_le_of_finset hd hq hS_le.ge ?_
    intro m hm
    rw [Finset.mem_singleton.1 hm, rectModeEigenvalue_def]
    simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, q]
    dsimp only [M]
    exact le_of_eq (by ring)
  have hlow :
      M ≤ TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox q)) 1 := by
    refine le_dirichletVariationalEigenvalue_rectBox_of_finset hd hq hS_lt.le ?_
    intro m _
    rw [rectModeEigenvalue_def]
    have hterm : ∀ i : Fin d, π ^ 2 / ε ^ 2 ≤ (((m i + 1 : ℕ) : ℝ) * π / ε) ^ 2 := by
      intro i
      have h1 : (1 : ℝ) ≤ ((m i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m i)
      have hdiv : π / ε ≤ ((m i + 1 : ℕ) : ℝ) * π / ε :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_nonneg h1) hε.le
      calc π ^ 2 / ε ^ 2 = (π / ε) ^ 2 := by ring
        _ ≤ (((m i + 1 : ℕ) : ℝ) * π / ε) ^ 2 :=
          sq_le_sq' (by linarith [div_nonneg Real.pi_nonneg hε.le]) hdiv
    calc M = ∑ _i : Fin d, π ^ 2 / ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
          ring
      _ ≤ ∑ i : Fin d, (((m i + 1 : ℕ) : ℝ) * π / q i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  exact le_antisymm hup hlow

private theorem cube_eigenvalue_two {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox (fun _ : Fin d ↦ ε))) 2 =
      ((d : ℝ) + 3) * π ^ 2 / ε ^ 2 := by
  let q : Fin d → ℝ := fun _ ↦ ε
  have hq : ∀ i, 0 < q i := fun _ ↦ hε
  let M : ℝ := ((d : ℝ) + 3) * π ^ 2 / ε ^ 2
  let i₀ : Fin d := ⟨0, by omega⟩
  let m₁ : Fin d → ℕ := fun i ↦ if i = i₀ then 1 else 0
  have hm₁_ne : m₁ ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [m₁] at this
  have hm₁_val : rectModeEigenvalue q m₁ = M := by
    rw [rectModeEigenvalue_def]
    have hsplit : ∑ i : Fin d, (((m₁ i + 1 : ℕ) : ℝ) * π / ε) ^ 2 =
        ∑ i : Fin d, (if i = i₀ then 4 * (π ^ 2 / ε ^ 2) else π ^ 2 / ε ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte, m₁]
        norm_num
        ring
      · simp only [hi, ↓reduceIte, m₁, zero_add, Nat.cast_one, one_mul]
        ring
    rw [hsplit]
    have hsum_ite : ∑ i : Fin d, (if i = i₀ then 4 * (π ^ 2 / ε ^ 2) else π ^ 2 / ε ^ 2) =
        ∑ i : Fin d, (π ^ 2 / ε ^ 2 + if i = i₀ then 3 * (π ^ 2 / ε ^ 2) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum_ite, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, M]
    ring
  let S_le : Finset (Fin d → ℕ) := {0, m₁}
  have hS_le_card : S_le.card = 2 := Finset.card_pair hm₁_ne.symm
  have hup :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox q)) 2 ≤ M := by
    refine dirichletVariationalEigenvalue_rectBox_le_of_finset hd hq hS_le_card.ge ?_
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm1
    · rw [rectModeEigenvalue_def]
      simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, q, M]
      have h1 : (d : ℝ) * π ^ 2 ≤ ((d : ℝ) + 3) * π ^ 2 := by nlinarith [sq_nonneg π]
      calc (d : ℝ) * (π / ε) ^ 2 = (d : ℝ) * π ^ 2 / ε ^ 2 := by ring
        _ ≤ ((d : ℝ) + 3) * π ^ 2 / ε ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg ε)
    · rw [Finset.mem_singleton.1 hm1, hm₁_val]
  let S_lt : Finset (Fin d → ℕ) := {0}
  have hS_lt_card : S_lt.card = 1 := Finset.card_singleton 0
  have hlow :
      M ≤ TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox q)) 2 := by
    refine le_dirichletVariationalEigenvalue_rectBox_of_finset hd hq hS_lt_card.le ?_
    intro m hm
    have hm_ne : m ≠ 0 := fun h ↦ hm (Finset.mem_singleton.2 h)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, m j₀ ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hm_ne (funext hnot)
    rw [rectModeEigenvalue_def]
    have hsum_ite : M =
        ∑ i : Fin d, (if i = j₀ then 4 * (π ^ 2 / ε ^ 2) else π ^ 2 / ε ^ 2) := by
      have h1 : ∑ i : Fin d, (if i = j₀ then 4 * (π ^ 2 / ε ^ 2) else π ^ 2 / ε ^ 2) =
          ∑ i : Fin d, (π ^ 2 / ε ^ 2 + if i = j₀ then 3 * (π ^ 2 / ε ^ 2) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, M]
      ring
    rw [hsum_ite]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = j₀
    · simp only [hi, ↓reduceIte, q]
      have h2 : (2 : ℝ) ≤ ((m j₀ + 1 : ℕ) : ℝ) := by
        have : 2 ≤ m j₀ + 1 := by omega
        exact_mod_cast this
      have hdiv : 2 * π / ε ≤ ((m j₀ + 1 : ℕ) : ℝ) * π / ε :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 Real.pi_nonneg) hε.le
      calc 4 * (π ^ 2 / ε ^ 2) = (2 * π / ε) ^ 2 := by ring
        _ ≤ (((m j₀ + 1 : ℕ) : ℝ) * π / ε) ^ 2 :=
          sq_le_sq' (by linarith [div_nonneg (mul_nonneg zero_le_two Real.pi_nonneg) hε.le]) hdiv
    · simp only [hi, ↓reduceIte, q]
      have h1 : (1 : ℝ) ≤ ((m i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m i)
      have hdiv : π / ε ≤ ((m i + 1 : ℕ) : ℝ) * π / ε :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_nonneg h1) hε.le
      calc π ^ 2 / ε ^ 2 = (π / ε) ^ 2 := by ring
        _ ≤ (((m i + 1 : ℕ) : ℝ) * π / ε) ^ 2 :=
          sq_le_sq' (by linarith [div_nonneg Real.pi_nonneg hε.le]) hdiv
  exact le_antisymm hup hlow

private theorem prop_wierdBox_rectBox_lift {N j : ℕ} (hN : 3 ≤ N) (hj : 2 ≤ j)
    {rPlus τ σ : ℝ} (hrPlus_gt : 1 < rPlus) (hτ_le : τ ≤ rPlus)
    (hτ_eq : τ = σ * (1 + ((N - 2 : ℕ) : ℝ) * rPlus) - ((N - 2 : ℕ) : ℝ) * rPlus)
    {a2 b2 : Fin 2 → ℝ} (ha2 : ∀ i, 0 < a2 i) (hb2 : ∀ i, 0 < b2 i)
    (heig2 :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) j =
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b2)) j)
    (hmid2 :
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • rectBox a2 + (1 / 2 : ℝ) • rectBox b2)) j =
        τ * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) j) :
    ∃ a b : Fin N → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j =
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) j ∧
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • rectBox a + (1 / 2 : ℝ) • rectBox b)) j =
        σ * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j := by
  have hNP : 1 ≤ N - 2 := by omega
  have hNm2_pos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hNP
  let r : ℝ := ((N - 2 : ℕ) : ℝ) * rPlus
  have hr_pos : 0 < r := mul_pos hNm2_pos (by linarith)
  let α : ℝ := TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) j
  have hα_pos : 0 < α := dirichletVariationalEigenvalue_rectBox_pos (by norm_num) ha2 (by omega)
  let ε : ℝ := Real.sqrt (((N - 2 : ℕ) : ℝ) * π ^ 2 / (r * α))
  have hε_pos : 0 < ε :=
    Real.sqrt_pos.2
      (div_pos (mul_pos hNm2_pos (sq_pos_of_pos Real.pi_pos)) (mul_pos hr_pos hα_pos))
  have hε_sq : ε ^ 2 = ((N - 2 : ℕ) : ℝ) * π ^ 2 / (r * α) :=
    Real.sq_sqrt (div_pos (mul_pos hNm2_pos (sq_pos_of_pos Real.pi_pos))
      (mul_pos hr_pos hα_pos)).le
  let aP : Fin (N - 2) → ℝ := fun _ ↦ ε
  have haP : ∀ i, 0 < aP i := fun _ ↦ hε_pos
  have hlam1_P :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 = r * α := by
    rw [cube_eigenvalue_one hNP hε_pos, hε_sq]
    field_simp [hNm2_pos.ne', (sq_pos_of_pos Real.pi_pos).ne', hr_pos.ne', hα_pos.ne']
  have hlam2_P :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2 =
        (r + 3 * rPlus) * α := by
    rw [cube_eigenvalue_two hNP hε_pos, hε_sq]
    dsimp only [r]
    field_simp [hNm2_pos.ne', (sq_pos_of_pos Real.pi_pos).ne', hrPlus_gt.ne', hα_pos.ne']
  have hgap_diff :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2 -
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 =
        3 * rPlus * α := by
    rw [hlam2_P, hlam1_P]
    ring
  have hgap_a2 :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2 -
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 >
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a2)) j := by
    rw [hgap_diff]
    change α < 3 * rPlus * α
    nlinarith
  have hgap_b2 :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2 -
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 >
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b2)) j := by
    rw [← heig2]
    exact hgap_a2
  let m2 : Fin 2 → ℝ := (1 / 2 : ℝ) • a2 + (1 / 2 : ℝ) • b2
  have hm2 : ∀ i, 0 < m2 i := fun i ↦
    add_pos (mul_pos (by norm_num) (ha2 i)) (mul_pos (by norm_num) (hb2 i))
  have hmid2_rect :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox m2)) j = τ * α := by
    rw [← midpoint_rectBox_eq ha2 hb2]
    exact hmid2
  have hgap_m2 :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 2 -
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox aP)) 1 >
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox m2)) j := by
    rw [hgap_diff, hmid2_rect]
    nlinarith
  let a : Fin N → ℝ := Fin.append a2 aP ∘ Fin.cast (by omega)
  let b : Fin N → ℝ := Fin.append b2 aP ∘ Fin.cast (by omega)
  have ha : ∀ idx : Fin N, 0 < a idx := by
    intro idx
    change 0 < Fin.append a2 aP (Fin.cast (by omega) idx)
    refine Fin.addCases (fun i2 ↦ ?_) (fun iP ↦ ?_) (Fin.cast (by omega : N = 2 + (N - 2)) idx)
    · simpa using ha2 i2
    · simpa using haP iP
  have hb : ∀ idx : Fin N, 0 < b idx := by
    intro idx
    change 0 < Fin.append b2 aP (Fin.cast (by omega) idx)
    refine Fin.addCases (fun i2 ↦ ?_) (fun iP ↦ ?_) (Fin.cast (by omega : N = 2 + (N - 2)) idx)
    · simpa using hb2 i2
    · simpa using haP iP
  have hj_mem : j ∈ Finset.Icc 1 j := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have heig_a :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j =
        (r + 1) * α := by
    rw [claim_eigOnProduct hN (by omega) ha2 haP hgap_a2 j hj_mem, hlam1_P]
    change α + r * α = (r + 1) * α
    ring
  have heig_b :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) j =
        (r + 1) * α := by
    rw [claim_eigOnProduct hN (by omega) hb2 haP hgap_b2 j hj_mem, ← heig2, hlam1_P]
    change α + r * α = (r + 1) * α
    ring
  have hmid_vec :
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = Fin.append m2 aP ∘ Fin.cast (by omega) := by
    ext idx
    change (1 / 2 : ℝ) * Fin.append a2 aP (Fin.cast (by omega) idx) +
        (1 / 2 : ℝ) * Fin.append b2 aP (Fin.cast (by omega) idx) =
      Fin.append m2 aP (Fin.cast (by omega) idx)
    refine Fin.addCases (fun i2 ↦ ?_) (fun iP ↦ ?_) (Fin.cast (by omega : N = 2 + (N - 2)) idx)
    · simp [m2]
    · simp only [Fin.append_right]
      ring
  refine ⟨a, b, ha, hb, heig_a.trans heig_b.symm, ?_⟩
  rw [midpoint_rectBox_eq ha hb, hmid_vec,
    claim_eigOnProduct hN (by omega) hm2 haP hgap_m2 j hj_mem,
    hmid2_rect, hlam1_P, heig_a, hτ_eq]
  dsimp only [r]
  ring

/-- Coordinate-box form of `prop_wierdBox`: for every `N ≥ 2` and `j ≥ 2`, there exists `r0 > 1`
such that every `σ ∈ [r0⁻¹, r0]` is realized by two coordinate boxes `rectBox a` and `rectBox b`
with positive side lengths. -/
theorem prop_wierdBox_rectBox {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj : 2 ≤ j) :
    ∃ r0 : ℝ, 1 < r0 ∧
      ∀ {σ : ℝ}, σ ∈ Set.Icc r0⁻¹ r0 →
        ∃ a b : Fin N → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
          TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j =
            TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) j ∧
          TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior ((1 / 2 : ℝ) • rectBox a + (1 / 2 : ℝ) • rectBox b)) j =
            σ * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) j := by
  obtain ⟨rPlus, hrPlus_gt, hpos⟩ := lem_2D_wierdBox_pos hj
  obtain ⟨rMinus, hrMinus_mem, hneg⟩ := lem_2D_wierdBox_neg hj
  rcases eq_or_lt_of_le hN with rfl | hN3
  · let r0 : ℝ := min rPlus rMinus⁻¹
    have hrMinus_inv_gt : 1 < rMinus⁻¹ := (one_lt_inv₀ hrMinus_mem.1).2 hrMinus_mem.2
    have hr0_gt : 1 < r0 := lt_min hrPlus_gt hrMinus_inv_gt
    have hr0_pos : 0 < r0 := by linarith
    refine ⟨r0, hr0_gt, fun {σ} hσ ↦ ?_⟩
    rcases le_total 1 σ with h1σ | hσ1
    · exact hpos ⟨h1σ, hσ.2.trans (min_le_left _ _)⟩
    · have hrMinus_le : rMinus ≤ r0⁻¹ := by
        rw [← inv_inv rMinus]
        exact inv_anti₀ hr0_pos (min_le_right _ _)
      exact hneg ⟨hrMinus_le.trans hσ.1, hσ1⟩
  · have hN3' : 3 ≤ N := hN3
    have hNP : 1 ≤ N - 2 := by omega
    have hNm2_pos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hNP
    let r : ℝ := ((N - 2 : ℕ) : ℝ) * rPlus
    have hr_pos : 0 < r := mul_pos hNm2_pos (by linarith)
    let r0 : ℝ := min (1 + (rPlus - 1) / (1 + r)) ((1 + r) / (r + rMinus))
    have h1_lt_left : 1 < 1 + (rPlus - 1) / (1 + r) := by
      have : 0 < (rPlus - 1) / (1 + r) := div_pos (by linarith) (by linarith)
      linarith
    have h1_lt_right : 1 < (1 + r) / (r + rMinus) :=
      (one_lt_div (by linarith [hrMinus_mem.1])).2 (by linarith [hrMinus_mem.2])
    have hr0_gt : 1 < r0 := lt_min h1_lt_left h1_lt_right
    have hr0_pos : 0 < r0 := by linarith
    refine ⟨r0, hr0_gt, fun {σ} hσ ↦ ?_⟩
    let τ : ℝ := σ * (1 + r) - r
    rcases le_total 1 σ with h1σ | hσ1
    · have hτ_ge : 1 ≤ τ := by
        dsimp only [τ]
        nlinarith
      have hτ_le : τ ≤ rPlus := by
        have hσ_le : σ ≤ 1 + (rPlus - 1) / (1 + r) := hσ.2.trans (min_le_left _ _)
        have h1r_pos : 0 < 1 + r := by nlinarith
        have hmul : σ * (1 + r) ≤ (1 + (rPlus - 1) / (1 + r)) * (1 + r) :=
          mul_le_mul_of_nonneg_right hσ_le h1r_pos.le
        have hrw : (1 + (rPlus - 1) / (1 + r)) * (1 + r) = rPlus + r := by
          field_simp [h1r_pos.ne']
          ring
        dsimp only [τ]
        linarith
      obtain ⟨a2, b2, ha2, hb2, heig2, hmid2⟩ := hpos ⟨hτ_ge, hτ_le⟩
      exact prop_wierdBox_rectBox_lift hN3' hj hrPlus_gt hτ_le rfl ha2 hb2 heig2 hmid2
    · have hτ_le1 : τ ≤ 1 := by
        dsimp only [τ]
        nlinarith
      have hτ_ge : rMinus ≤ τ := by
        have hr0_le : r0 ≤ (1 + r) / (r + rMinus) := min_le_right _ _
        have h1r_pos : 0 < 1 + r := by nlinarith
        have hinv : (r + rMinus) / (1 + r) ≤ r0⁻¹ := by
          rw [← inv_div]
          exact inv_anti₀ hr0_pos hr0_le
        have hmul : (r + rMinus) / (1 + r) * (1 + r) ≤ σ * (1 + r) :=
          mul_le_mul_of_nonneg_right (hinv.trans hσ.1) h1r_pos.le
        have hrw : (r + rMinus) / (1 + r) * (1 + r) = r + rMinus :=
          div_mul_cancel₀ _ h1r_pos.ne'
        dsimp only [τ]
        linarith
      obtain ⟨a2, b2, ha2, hb2, heig2, hmid2⟩ := hneg ⟨hτ_ge, hτ_le1⟩
      exact prop_wierdBox_rectBox_lift hN3' hj hrPlus_gt (hτ_le1.trans hrPlus_gt.le) rfl
        ha2 hb2 heig2 hmid2

/-- Existence of symmetric ratio neighborhoods `[r₀⁻¹, r₀]` around `1` for which every ratio `σ` is
realized as `λ_j((K + L)/2) / λ_j(K)` by rectangular convex bodies `K, L ⊂ ℝ^N` with
`λ_j(K) = λ_j(L)`, for every `N ≥ 2` and `j ≥ 2`. -/
theorem prop_wierdBox {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj : 2 ≤ j) :
    ∃ r0 : ℝ, 1 < r0 ∧
      ∀ {σ : ℝ}, σ ∈ Set.Icc r0⁻¹ r0 →
        ∃ K L : Set (EuclideanSpace ℝ (Fin N)),
          Convex.IsConvexBody K ∧ Convex.IsConvexBody L ∧
            (∃ c₁ d₁ : Fin N → ℝ, (∀ i, c₁ i < d₁ i) ∧ K = TauCeti.PDE.closedBox c₁ d₁) ∧
            (∃ c₂ d₂ : Fin N → ℝ, (∀ i, c₂ i < d₂ i) ∧ L = TauCeti.PDE.closedBox c₂ d₂) ∧
            TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j =
              TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) j ∧
            TauCeti.PDE.dirichletVariationalEigenvalue
              (Opens.interior ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)) j =
              σ * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j := by
  obtain ⟨r0, hr0, hbox⟩ := prop_wierdBox_rectBox hN hj
  refine ⟨r0, hr0, fun hσ ↦ ?_⟩
  obtain ⟨a, b, ha, hb, heq, hmid⟩ := hbox hσ
  exact ⟨rectBox a, rectBox b, isConvexBody_rectBox ha, isConvexBody_rectBox hb,
    ⟨0, a, ha, rectBox_def a⟩, ⟨0, b, hb, rectBox_def b⟩, heq, hmid⟩

end Papers.arxiv_2607_04418

end
