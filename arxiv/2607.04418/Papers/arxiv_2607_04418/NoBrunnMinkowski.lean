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

public import PaperLib.Analysis.Spectral.DirichletBrascampLieb.Basic
public import Papers.arxiv_2607_04418.RectangularPerturbation

/-!
# Impossibility of Brunn--Minkowski Inequalities for Higher Dirichlet Eigenvalues

Main theorem `thm_noBM` establishing that for any `j ≥ 2` and dimension `N ≥ 2`, any function
`f : (0, ∞) → ℝ` making `K ↦ f (λ_j(K))` Minkowski concave on convex bodies in `ℝ^N` must be
constant on `(0, ∞)` (proved unconditionally under standard Lean axioms), together with the
characterization `prop_BM1` for `λ_1` (`N ≥ 2`), the one-dimensional counterexample
`remark_dimOne_counterexample`, and joint non-vacuity checks.

## Main declarations

* `Papers.arxiv_2607_04418.thm_noBM`: for `j ≥ 2` and `N ≥ 2`, Minkowski concavity of
  `K ↦ f (λ_j(K))` forces `f` to be constant on `(0, ∞)` (unconditional).
* `Papers.arxiv_2607_04418.prop_BM1_mp`: unconditional `(a) → (b)` direction of
  Proposition `prop.BM1`: for `N ≥ 2`, Minkowski concavity of `f ∘ λ_1` implies that
  `r ↦ f (r⁻²)` is concave and nondecreasing on `(0, ∞)`.
* `Papers.arxiv_2607_04418.prop_BM1_mpr`: `(b) → (a)` direction of Proposition `prop.BM1` via
  `Spectral.concave_comp_firstDirichletEigenvalue`.
* `Papers.arxiv_2607_04418.prop_BM1`: equivalence between Minkowski concavity of `f ∘ λ_1` on
  convex bodies in `ℝ^N` (`N ≥ 2`) and concavity + monotonicity of `r ↦ f (r⁻²)` on `(0, ∞)`.
* `Papers.arxiv_2607_04418.remark_dimOne_counterexample`: in dimension `N = 1`,
  `f(r) = -r^(-1/2)` gives `g(r) = -r` (concave and strictly decreasing), yet `f ∘ λ_1` is
  affine and Minkowski concave on all 1D convex bodies.
* `Papers.arxiv_2607_04418.thm_noBM_nonvacuous`,
  `Papers.arxiv_2607_04418.prop_BM1_nonvacuous`: non-trivial joint satisfiability checks.

## Source correspondence

Corresponds to `LN_2026_NoBM.tex` (`arXiv:2607.04418`), Section 2:
* `\label{thm.noBM}`: `thm_noBM`.
* `\label{prop.BM1}`: `prop_BM1_mp`, `prop_BM1_mpr`, `prop_BM1`.
* `Remark` (lines 697–715): `remark_dimOne_counterexample`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_04418

open Filter Set TopologicalSpace
open scoped Pointwise Real Topology

/-! ### Helper Lemmas on Convex Bodies and Set Scaling -/

private theorem dirichletVariationalEigenvalue_pos_of_isConvexBody {N j : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) :
    0 < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j := by
  have hne : NeZero N := ⟨by omega⟩
  exact lt_of_lt_of_le (Spectral.dirichletVariationalEigenvalue_one_pos_of_isConvexBody hK)
    (TauCeti.PDE.dirichletVariationalEigenvalue_mono hK.nonempty_interior hj)

private theorem smul_convexCombination_set {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s t : ℝ) (K L : Set E) :
    t • (s • K) + (1 - t) • (s • L) = s • (t • K + (1 - t) • L) := by
  ext z
  simp only [Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨t • x + (1 - t) • y, ⟨t • x, ⟨x, hx, rfl⟩, (1 - t) • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [smul_add, smul_comm s t x, smul_comm s (1 - t) y]
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨t • (s • x), ⟨s • x, ⟨x, hx, rfl⟩, rfl⟩, (1 - t) • (s • y),
      ⟨s • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [smul_add, smul_comm t s x, smul_comm (1 - t) s y]

private theorem smul_add_smul_set_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • (a • K) + (1 - t) • (b • K) = (t * a + (1 - t) * b) • K := by
  have ht0 : 0 ≤ t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hc : 0 < t * a + (1 - t) * b := by
    by_cases htz : t = 0
    · subst htz; simpa using hb
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
      positivity
  ext z
  simp only [Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    set c := t * a + (1 - t) * b
    refine ⟨(t * a / c) • x + ((1 - t) * b / c) • y,
      hK hx hy (by positivity) (by positivity) (by field_simp [hc.ne']; ring), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne',
      smul_smul, smul_smul]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨t • (a • x), ⟨a • x, ⟨x, hx, rfl⟩, rfl⟩,
      (1 - t) • (b • x), ⟨b • x, ⟨x, hx, rfl⟩, rfl⟩, by rw [smul_smul, smul_smul, ← add_smul]⟩

/-! ### Impossibility of Brunn--Minkowski Concavity for Higher Eigenvalues (`thm_noBM`) -/

/-- **Main Theorem (`thm.noBM`)**: for any `j ≥ 2` and dimension `N ≥ 2`, if `f : (0, ∞) → ℝ`
makes `K ↦ f (λ_j(K))` Minkowski concave on all convex bodies in `ℝ^N`, then `f` must be constant
on `(0, ∞)`. -/
theorem thm_noBM {j N : ℕ} (hj : 2 ≤ j) (hN : 2 ≤ N) (f : ℝ → ℝ)
    (hconc : ∀ ⦃K L : Set (EuclideanSpace ℝ (Fin N))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) j) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) j)) :
    ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f x = f y := by
  obtain ⟨r0, hr0_gt, hbox⟩ := prop_wierdBox hN hj
  have hr0_pos : 0 < r0 := lt_trans zero_lt_one hr0_gt
  have hstep_le : ∀ {σ x : ℝ}, σ ∈ Set.Icc r0⁻¹ r0 → 0 < x → f x ≤ f (σ * x) := by
    intro σ x hσ hx
    obtain ⟨K, L, hK, hL, -, -, heq, hmid⟩ := hbox hσ
    have hlam_pos : 0 < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j :=
      dirichletVariationalEigenvalue_pos_of_isConvexBody (by omega) (by omega) hK
    let s : ℝ := Real.sqrt (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j / x)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hlam_pos hx)
    have hs_sq : s ^ 2 = TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j / x :=
      Real.sq_sqrt (div_pos hlam_pos hx).le
    have hs_neg2 : s ^ (-2 : ℝ) =
        x / TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j := by
      rw [Real.rpow_neg hs_pos.le, Real.rpow_two, hs_sq, inv_div]
    have hsK : Convex.IsConvexBody (s • K) := hK.smul hs_pos.ne'
    have hsL : Convex.IsConvexBody (s • L) := hL.smul hs_pos.ne'
    have hlam_sK :
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (s • K)) j = x := by
      rw [fact_eigHo hK (by omega) hs_pos, hs_neg2, div_mul_cancel₀ _ hlam_pos.ne']
    have hlam_sL :
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (s • L)) j = x := by
      rw [fact_eigHo hL (by omega) hs_pos, ← heq, hs_neg2, div_mul_cancel₀ _ hlam_pos.ne']
    have hmid_body : Convex.IsConvexBody ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) :=
      (hK.smul (by norm_num)).add (hL.smul (by norm_num))
    have hlam_mid :
        TauCeti.PDE.dirichletVariationalEigenvalue
          (Opens.interior ((1 / 2 : ℝ) • (s • K) + (1 - (1 / 2 : ℝ)) • (s • L))) j =
          σ * x := by
      rw [smul_convexCombination_set s (1 / 2) K L, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        fact_eigHo hmid_body (by omega) hs_pos, hmid, hs_neg2]
      field_simp [hlam_pos.ne']
    have hconc_half := hconc hsK hsL (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    rw [hlam_sK, hlam_sL, hlam_mid] at hconc_half
    linarith
  have hstep_eq : ∀ {σ x : ℝ}, σ ∈ Set.Icc r0⁻¹ r0 → 0 < x → f (σ * x) = f x := by
    intro σ x hσ hx
    have hσ_pos : 0 < σ := lt_of_lt_of_le (inv_pos.2 hr0_pos) hσ.1
    have hσ_inv : σ⁻¹ ∈ Set.Icc r0⁻¹ r0 := by
      refine ⟨?_, ?_⟩
      · exact inv_anti₀ hσ_pos hσ.2
      · rw [← inv_inv r0]
        exact inv_anti₀ (inv_pos.2 hr0_pos) hσ.1
    have h1 : f x ≤ f (σ * x) := hstep_le hσ hx
    have h2 : f (σ * x) ≤ f x := by
      have h2' := hstep_le hσ_inv (mul_pos hσ_pos hx)
      rwa [← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul] at h2'
    exact le_antisymm h2 h1
  intro x y hx hy
  have hratio_pos : 0 < max (y / x) (x / y) := lt_max_of_lt_left (div_pos hy hx)
  obtain ⟨d, hd_lt⟩ := pow_unbounded_of_one_lt (max (y / x) (x / y)) hr0_gt
  have hd_pos : 1 ≤ d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst hd0
    have h1 : (1 : ℝ) ≤ max (y / x) (x / y) := by
      rcases le_total x y with hxy | hyx
      · exact le_trans ((one_le_div hx).2 hxy) (le_max_left _ _)
      · exact le_trans ((one_le_div hy).2 hyx) (le_max_right _ _)
    linarith [hd_lt]
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  let σ : ℝ := (y / x) ^ ((1 : ℝ) / d)
  have hyx_pos : 0 < y / x := div_pos hy hx
  have hxy_pos : 0 < x / y := div_pos hx hy
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hyx_pos _
  have hσ_pow_d : σ ^ d = y / x := by
    dsimp only [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hyx_pos.le, one_div_mul_cancel hd_real.ne',
      Real.rpow_one]
  have hσ_upper : σ ≤ r0 := by
    have hle1 : σ ^ d ≤ r0 ^ d := hσ_pow_d.symm ▸ (le_max_left _ _).trans hd_lt.le
    exact (pow_le_pow_iff_left₀ hσ_pos.le hr0_pos.le (by omega : d ≠ 0)).1 hle1
  have hσ_lower : r0⁻¹ ≤ σ := by
    have hinv_pow : (σ⁻¹) ^ d = x / y := by
      rw [inv_pow, hσ_pow_d, inv_div]
    have hle2 : (σ⁻¹) ^ d ≤ r0 ^ d := hinv_pow.symm ▸ (le_max_right _ _).trans hd_lt.le
    have hinv_le : σ⁻¹ ≤ r0 :=
      (pow_le_pow_iff_left₀ (inv_pos.2 hσ_pos).le hr0_pos.le (by omega : d ≠ 0)).1 hle2
    rw [← inv_inv σ]
    exact inv_anti₀ (inv_pos.2 hσ_pos) hinv_le
  have hσ_mem : σ ∈ Set.Icc r0⁻¹ r0 := ⟨hσ_lower, hσ_upper⟩
  have hpow_eq : ∀ k : ℕ, f (σ ^ k * x) = f x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, hstep_eq hσ_mem (mul_pos (pow_pos hσ_pos k) hx), ih]
  have hy_eq : σ ^ d * x = y := by
    rw [hσ_pow_d, div_mul_cancel₀ _ hx.ne']
  rw [← hy_eq, hpow_eq d]

/-! ### Characterization for the First Dirichlet Eigenvalue (`prop_BM1`) -/

private theorem dirichletVariationalEigenvalue_rectBox_one {N : ℕ} (hN : 1 ≤ N)
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox b)) 1 =
      ∑ i : Fin N, (π / b i) ^ 2 := by
  have hne : NeZero N := ⟨by omega⟩
  have hopen : TauCeti.PDE.openBox (0 : Fin N → ℝ) b = TauCeti.PDE.boxDomain 0 b := by
    ext x
    change x ∈ TauCeti.PDE.openBox 0 b ↔ x ∈ TauCeti.PDE.boxDomain 0 b
    rw [TauCeti.PDE.mem_openBox_iff, TauCeti.PDE.mem_boxDomain]
    simp only [Set.mem_Ioo]
  rw [opensInterior_rectBox b, hopen,
    TauCeti.PDE.dirichletVariationalEigenvalue_box_one (a := (0 : Fin N → ℝ)) hb]
  simp only [Pi.zero_apply, sub_zero]

private theorem eta_ratio_calc {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let uVec : Fin N → ℝ := fun i ↦ if i = i₁ then 1 else a
    let wVec : Fin N → ℝ := fun i ↦ if i = i₀ ∨ i = i₁ then (a + 1) / 2 else a
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1 =
      π ^ 2 * (1 + ((N - 1 : ℕ) : ℝ) / a ^ 2) ∧
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox wVec)) 1 =
      π ^ 2 * (8 / (a + 1) ^ 2 + ((N - 2 : ℕ) : ℝ) / a ^ 2) := by
  intro i₀ i₁ uVec wVec
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have ha1 : 0 < (a + 1) / 2 := by linarith
  have hu_pos : ∀ i, 0 < uVec i := fun i ↦ by dsimp only [uVec]; split_ifs <;> linarith
  have hw_pos : ∀ i, 0 < wVec i := fun i ↦ by dsimp only [wVec]; split_ifs <;> linarith
  constructor
  · rw [dirichletVariationalEigenvalue_rectBox_one (by omega) hu_pos]
    have hsplit : ∑ i : Fin N, (π / uVec i) ^ 2 =
        ∑ i : Fin N, (π ^ 2 / a ^ 2 + if i = i₁ then π ^ 2 - π ^ 2 / a ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₁
      · simp [uVec, hi]
      · simp [uVec, hi, div_pow]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₁]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    ring
  · rw [dirichletVariationalEigenvalue_rectBox_one (by omega) hw_pos]
    have hsplit : ∑ i : Fin N, (π / wVec i) ^ 2 =
        ∑ i : Fin N, (π ^ 2 / a ^ 2 +
          (if i = i₀ then 4 * π ^ 2 / (a + 1) ^ 2 - π ^ 2 / a ^ 2 else 0) +
          (if i = i₁ then 4 * π ^ 2 / (a + 1) ^ 2 - π ^ 2 / a ^ 2 else 0)) := by
      have ha_plus_one : a + 1 ≠ 0 := by linarith
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi0 : i = i₀
      · subst hi0
        simp only [wVec, true_or, ↓reduceIte, h01]
        field_simp [ha1.ne', ha_plus_one]
        ring
      · by_cases hi1 : i = i₁
        · subst hi1
          simp only [wVec, or_true, ↓reduceIte, h01.symm]
          field_simp [ha1.ne', ha_plus_one]
          ring
        · simp only [wVec, hi0, hi1, or_self, ↓reduceIte, add_zero, div_pow]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i₀, Finset.sum_ite_eq' Finset.univ i₁]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two]
    ring

private theorem prop_BM1_mp_concave {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ)
    (hconc : ∀ ⦃K L : Set (EuclideanSpace ℝ (Fin N))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1)) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) := by
  let C₀ : Set (EuclideanSpace ℝ (Fin N)) := rectBox (fun _ ↦ 1)
  have hC₀ : Convex.IsConvexBody C₀ := isConvexBody_rectBox fun _ ↦ zero_lt_one
  have hlamC₀_pos : 0 < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior C₀) 1 :=
    dirichletVariationalEigenvalue_pos_of_isConvexBody (by omega) le_rfl hC₀
  let c : ℝ := Real.sqrt (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior C₀) 1)
  have hc_pos : 0 < c := Real.sqrt_pos.2 hlamC₀_pos
  let C : Set (EuclideanSpace ℝ (Fin N)) := c • C₀
  have hC : Convex.IsConvexBody C := hC₀.smul hc_pos.ne'
  have hlamC : TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior C) 1 = 1 := by
    dsimp only [C]
    rw [fact_eigHo hC₀ le_rfl hc_pos, Real.rpow_neg hc_pos.le, Real.rpow_two,
      Real.sq_sqrt hlamC₀_pos.le, inv_mul_cancel₀ hlamC₀_pos.ne']
  refine ⟨convex_Ioi (0 : ℝ), fun r hr s hs t u ht hu htu ↦ ?_⟩
  have hr_pos : 0 < r := hr
  have hs_pos : 0 < s := hs
  have hu_eq : u = 1 - t := by linarith
  subst hu_eq
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  have htr_pos : 0 < t * r + (1 - t) * s := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hs_pos
    · have h1t : 0 ≤ 1 - t := by linarith
      positivity
  have hscale (ρ : ℝ) (hρ : 0 < ρ) :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (ρ • C)) 1 = ρ ^ (-2 : ℝ) := by
    rw [fact_eigHo hC le_rfl hρ, hlamC, mul_one]
  have hcomb : t • (r • C) + (1 - t) • (s • C) = (t * r + (1 - t) * s) • C :=
    smul_add_smul_set_of_convex hC.convex hr_pos hs_pos ht_mem
  have hineq := hconc (hC.smul hr_pos.ne') (hC.smul hs_pos.ne') ht_mem
  rw [hcomb, hscale r hr_pos, hscale s hs_pos, hscale (t * r + (1 - t) * s) htr_pos] at hineq
  simpa only [smul_eq_mul] using hineq

private theorem exists_eta_eq {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ_ge : 1 ≤ ρ) :
    ∃ a : ℝ, 1 ≤ a ∧
      Real.sqrt ((1 + ((N - 1 : ℕ) : ℝ) / a ^ 2) /
        (8 / (a + 1) ^ 2 + ((N - 2 : ℕ) : ℝ) / a ^ 2)) = ρ := by
  let numFn : ℝ → ℝ := fun a ↦ 1 + ((N - 1 : ℕ) : ℝ) / a ^ 2
  let denFn : ℝ → ℝ := fun a ↦ 8 / (a + 1) ^ 2 + ((N - 2 : ℕ) : ℝ) / a ^ 2
  let eta : ℝ → ℝ := fun a ↦ Real.sqrt (numFn a / denFn a)
  have hnum_ge : ∀ a : ℝ, 0 < a → 1 ≤ numFn a := fun a _ ↦ by
    dsimp only [numFn]
    have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / a ^ 2 := by positivity
    linarith
  have hden_pos : ∀ a : ℝ, 0 < a → 0 < denFn a := fun a ha ↦ by
    dsimp only [denFn]
    have h8 : 0 < 8 / (a + 1) ^ 2 := div_pos (by norm_num) (sq_pos_of_pos (by linarith))
    have hN2 : 0 ≤ ((N - 2 : ℕ) : ℝ) / a ^ 2 := by positivity
    linarith
  have heta_1 : eta 1 = 1 := by
    dsimp only [eta, numFn, denFn]
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
      Nat.cast_one, Nat.cast_two]
    have hnum1 : (1 : ℝ) + ((N : ℝ) - 1) / 1 ^ 2 = (N : ℝ) := by ring
    have hden1 : 8 / ((1 : ℝ) + 1) ^ 2 + ((N : ℝ) - 2) / 1 ^ 2 = (N : ℝ) := by ring
    rw [hnum1, hden1, div_self (by exact_mod_cast (by omega : N ≠ 0)), Real.sqrt_one]
  have htend_den : Tendsto denFn atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ 8 / (a + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun a : ℝ ↦ ((N - 2 : ℕ) : ℝ) / a ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa only [denFn, add_zero] using h1.add h2
  have hev_small : ∀ᶠ a : ℝ in atTop, denFn a < 1 / ρ ^ 2 :=
    htend_den.eventually (isOpen_Iio.mem_nhds (div_pos zero_lt_one (sq_pos_of_pos (by linarith))))
  obtain ⟨a_ast, ha_ast_ge, ha_ast_den⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and hev_small).exists
  have ha_ast_pos : 0 < a_ast := by linarith
  have hρ_le_eta : ρ ≤ eta a_ast := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : 1 / denFn a_ast ≤ numFn a_ast / denFn a_ast :=
      div_le_div_of_nonneg_right (hnum_ge a_ast ha_ast_pos) (hden_pos a_ast ha_ast_pos).le
    have h2 : ρ ^ 2 < 1 / denFn a_ast := by
      rw [lt_one_div (sq_pos_of_pos (by linarith)) (hden_pos a_ast ha_ast_pos)]
      exact ha_ast_den
    exact h2.le.trans h1
  have heta_cont : ContinuousOn eta (Set.Icc 1 a_ast) := by
    refine ContinuousOn.sqrt (ContinuousOn.div ?_ ?_ fun a ha ↦
      (hden_pos a (by linarith [ha.1])).ne')
    · refine continuousOn_const.add (ContinuousOn.div continuousOn_const
        (continuous_id.pow 2).continuousOn fun a ha ↦ pow_ne_zero 2 (by linarith [ha.1]))
    · refine ContinuousOn.add
        (ContinuousOn.div continuousOn_const
          ((continuous_id.add continuous_const).pow 2).continuousOn
          fun a ha ↦ pow_ne_zero 2 (by linarith [ha.1]))
        (ContinuousOn.div continuousOn_const (continuous_id.pow 2).continuousOn
          fun a ha ↦ pow_ne_zero 2 (by linarith [ha.1]))
  obtain ⟨a, ha_mem, ha_eq⟩ :=
    intermediate_value_Icc ha_ast_ge heta_cont ⟨heta_1.le.trans hρ_ge, hρ_le_eta⟩
  exact ⟨a, ha_mem.1, ha_eq⟩

private theorem prop_BM1_mp_mono {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ)
    (hconc : ∀ ⦃K L : Set (EuclideanSpace ℝ (Fin N))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1)) :
    MonotoneOn (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hr12
  have hr₁_pos : 0 < r₁ := hr₁
  have hr₂_pos : 0 < r₂ := hr₂
  let ρ : ℝ := r₂ / r₁
  have hρ_ge : 1 ≤ ρ := (one_le_div hr₁_pos).2 hr12
  obtain ⟨a, ha_ge, ha_eq⟩ := exists_eta_eq hN hρ_ge
  have ha_pos : 0 < a := by linarith
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let uVec : Fin N → ℝ := fun i ↦ if i = i₁ then 1 else a
  let vVec : Fin N → ℝ := fun i ↦ if i = i₀ then 1 else a
  let wVec : Fin N → ℝ := fun i ↦ if i = i₀ ∨ i = i₁ then (a + 1) / 2 else a
  have hu_pos : ∀ i, 0 < uVec i := fun i ↦ by dsimp only [uVec]; split_ifs <;> linarith
  have hv_pos : ∀ i, 0 < vVec i := fun i ↦ by dsimp only [vVec]; split_ifs <;> linarith
  have hcomp_uv : uVec ∘ Equiv.swap i₀ i₁ = vVec := by
    ext i
    simp only [Function.comp_apply, uVec, vVec]
    by_cases hi0 : i = i₀
    · subst hi0; simp [Equiv.swap_apply_left]
    · by_cases hi1 : i = i₁
      · subst hi1; simp [Equiv.swap_apply_right, h01, hi0]
      · simp [Equiv.swap_apply_of_ne_of_ne hi0 hi1, hi0, hi1]
  have hlam_eq_uv :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1 =
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox vVec)) 1 := by
    rw [opensInterior_rectBox uVec, opensInterior_rectBox vVec, ← hcomp_uv]
    change _ = TauCeti.PDE.dirichletVariationalEigenvalue
      (TauCeti.PDE.openBox ((0 : Fin N → ℝ) ∘ Equiv.swap i₀ i₁) (uVec ∘ Equiv.swap i₀ i₁)) 1
    exact (Spectral.dirichletVariationalEigenvalue_openBox_comp_equiv
      (Equiv.swap i₀ i₁) 0 uVec 1).symm
  have hmid_vec : (1 / 2 : ℝ) • uVec + (1 / 2 : ℝ) • vVec = wVec := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uVec, vVec, wVec]
    by_cases hi0 : i = i₀
    · subst hi0; simp [h01]; ring
    · by_cases hi1 : i = i₁
      · subst hi1; simp [h01.symm]; ring
      · simp [hi0, hi1]; ring
  have hmid_box :
      (1 / 2 : ℝ) • rectBox uVec + (1 / 2 : ℝ) • rectBox vVec = rectBox wVec := by
    have h1 : (0 : Fin N → ℝ) ≤ (1 / 2 : ℝ) • uVec := fun i ↦ mul_nonneg (by norm_num) (hu_pos i).le
    have h2 : (0 : Fin N → ℝ) ≤ (1 / 2 : ℝ) • vVec := fun i ↦ mul_nonneg (by norm_num) (hv_pos i).le
    rw [← hmid_vec, smul_rectBox (by norm_num) (fun i ↦ (hu_pos i).le),
      smul_rectBox (by norm_num) (fun i ↦ (hv_pos i).le), rectBox_add_rectBox h1 h2]
  have ⟨hlam_u_eq, hlam_w_eq⟩ := eta_ratio_calc hN ha_pos
  have hU_body : Convex.IsConvexBody (rectBox uVec) := isConvexBody_rectBox hu_pos
  have hV_body : Convex.IsConvexBody (rectBox vVec) := isConvexBody_rectBox hv_pos
  have hW_body : Convex.IsConvexBody (rectBox wVec) :=
    isConvexBody_rectBox fun i ↦ by dsimp only [wVec]; split_ifs <;> linarith
  have hlamU_pos :
      0 < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1 :=
    dirichletVariationalEigenvalue_pos_of_isConvexBody (by omega) le_rfl hU_body
  have hlamW_pos :
      0 < TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox wVec)) 1 :=
    dirichletVariationalEigenvalue_pos_of_isConvexBody (by omega) le_rfl hW_body
  have hratio_sq :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1 /
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox wVec)) 1 = ρ ^ 2 := by
    rw [hlam_u_eq, hlam_w_eq, mul_div_mul_left _ _ (pow_ne_zero 2 Real.pi_ne_zero)]
    have hnum_nn : 0 ≤ 1 + ((N - 1 : ℕ) : ℝ) / a ^ 2 := by positivity
    have hden_pos : 0 < 8 / (a + 1) ^ 2 + ((N - 2 : ℕ) : ℝ) / a ^ 2 := by positivity
    calc (1 + ((N - 1 : ℕ) : ℝ) / a ^ 2) / (8 / (a + 1) ^ 2 + ((N - 2 : ℕ) : ℝ) / a ^ 2)
        = (Real.sqrt ((1 + ((N - 1 : ℕ) : ℝ) / a ^ 2) /
            (8 / (a + 1) ^ 2 + ((N - 2 : ℕ) : ℝ) / a ^ 2))) ^ 2 :=
          (Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le)).symm
      _ = ρ ^ 2 := by rw [← ha_eq]
  let γ : ℝ :=
    r₁ * Real.sqrt (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1)
  have hγ_pos : 0 < γ := mul_pos hr₁_pos (Real.sqrt_pos.2 hlamU_pos)
  have hγ_sq :
      γ ^ 2 =
        r₁ ^ 2 * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1 := by
    dsimp only [γ]
    rw [mul_pow, Real.sq_sqrt hlamU_pos.le]
  have hγ_neg2 :
      γ ^ (-2 : ℝ) =
        (r₁ ^ 2 *
          TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1)⁻¹ := by
    rw [Real.rpow_neg hγ_pos.le, Real.rpow_two, hγ_sq]
  let K : Set (EuclideanSpace ℝ (Fin N)) := γ • rectBox uVec
  let L : Set (EuclideanSpace ℝ (Fin N)) := γ • rectBox vVec
  have hK_eig :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1 = r₁ ^ (-2 : ℝ) := by
    dsimp only [K]
    rw [fact_eigHo hU_body le_rfl hγ_pos, hγ_neg2, Real.rpow_neg hr₁_pos.le, Real.rpow_two]
    field_simp [hr₁_pos.ne', hlamU_pos.ne']
  have hL_eig :
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1 = r₁ ^ (-2 : ℝ) := by
    dsimp only [L]
    rw [fact_eigHo hV_body le_rfl hγ_pos, ← hlam_eq_uv, hγ_neg2, Real.rpow_neg hr₁_pos.le,
      Real.rpow_two]
    field_simp [hr₁_pos.ne', hlamU_pos.ne']
  have hM_eig :
      TauCeti.PDE.dirichletVariationalEigenvalue
        (Opens.interior ((1 / 2 : ℝ) • K + (1 - (1 / 2 : ℝ)) • L)) 1 = r₂ ^ (-2 : ℝ) := by
    dsimp only [K, L]
    rw [smul_convexCombination_set γ (1 / 2) (rectBox uVec) (rectBox vVec),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hmid_box,
      fact_eigHo hW_body le_rfl hγ_pos, hγ_neg2]
    have hW_div :
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox wVec)) 1 =
          TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox uVec)) 1 / ρ ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 (by linarith : ρ ≠ 0)), mul_comm, ← hratio_sq]
      field_simp [hlamW_pos.ne']
    rw [hW_div, Real.rpow_neg hr₂_pos.le, Real.rpow_two]
    dsimp only [ρ]
    field_simp [hr₁_pos.ne', hr₂_pos.ne', hlamU_pos.ne']
  have hineq := hconc (hU_body.smul hγ_pos.ne') (hV_body.smul hγ_pos.ne')
    (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [hK_eig, hL_eig, hM_eig] at hineq
  linarith

/-- Unconditional `(a) → (b)` direction of Proposition `prop.BM1`: for `N ≥ 2`, if
`K ↦ f (λ_1(K))` is Minkowski concave on convex bodies in `ℝ^N`, then `g(r) := f (r⁻²)` is
concave and nondecreasing on `(0, ∞)`. -/
theorem prop_BM1_mp {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ)
    (hconc : ∀ ⦃K L : Set (EuclideanSpace ℝ (Fin N))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1)) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) ∧
      MonotoneOn (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) (Set.Ioi (0 : ℝ)) :=
  ⟨prop_BM1_mp_concave hN f hconc, prop_BM1_mp_mono hN f hconc⟩

/-- `(b) → (a)` direction of Proposition `prop.BM1`: for `N ≥ 2`, if `r ↦ f (r⁻²)` is concave
and nondecreasing on `(0, ∞)`, then `K ↦ f (λ_1(K))` is Minkowski concave on convex bodies in
`ℝ^N`. -/
theorem prop_BM1_mpr {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ f (r ^ (-2 : ℝ))))
    (hmono : MonotoneOn (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) (Set.Ioi (0 : ℝ))) :
    ∀ ⦃K L : Set (EuclideanSpace ℝ (Fin N))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1) :=
  fun _ _ hK hL _ ht ↦
    Spectral.concave_comp_firstDirichletEigenvalue (by omega) hconc hmono hK hL ht

/-- **Proposition (`prop.BM1`)**: for `N ≥ 2` and `f : (0, ∞) → ℝ`, `K ↦ f (λ_1(K))` is
Minkowski concave on the family of convex bodies in `ℝ^N` if and only if `r ↦ f (r⁻²)` is
concave and nondecreasing on `(0, ∞)`. -/
theorem prop_BM1 {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ) :
    (∀ ⦃K L : Set (EuclideanSpace ℝ (Fin N))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1)) ↔
    (ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) ∧
      MonotoneOn (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) (Set.Ioi (0 : ℝ))) :=
  ⟨prop_BM1_mp hN f, fun ⟨hconc, hmono⟩ ↦ prop_BM1_mpr hN f hconc hmono⟩

/-! ### Dimension-One Necessity Remark and Joint Non-Vacuity Witnesses -/

private theorem isConvexBody_finOne_eq_closedBox {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : Convex.IsConvexBody K) :
    ∃ a b : Fin 1 → ℝ, a 0 < b 0 ∧ K = TauCeti.PDE.closedBox a b := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ι₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
  have hπ₀_cont : Continuous π₀ := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hnorm_ι₀ (r : ℝ) : ‖ι₀ r‖ = |r| := by
    rw [EuclideanSpace.norm_eq]
    simp [ι₀, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  let I : Set ℝ := π₀ '' K
  have hI_comp : IsCompact I := hK.isCompact.image hπ₀_cont
  have hI_ne : I.Nonempty := hK.nonempty.image π₀
  have hI_conv : Convex ℝ I := hK.convex.linear_image π₀
  have hI_closed : IsClosed I := hI_comp.isClosed
  have hI_bddB : BddBelow I := hI_comp.isBounded.bddBelow
  have hI_bddA : BddAbove I := hI_comp.isBounded.bddAbove
  let a₀ : ℝ := sInf I
  let b₀ : ℝ := sSup I
  have ha₀_mem : a₀ ∈ I := hI_closed.csInf_mem hI_ne hI_bddB
  have hb₀_mem : b₀ ∈ I := hI_closed.csSup_mem hI_ne hI_bddA
  have hI_eq : I = Set.Icc a₀ b₀ := by
    refine Set.Subset.antisymm (fun y hy ↦ ⟨csInf_le hI_bddB hy, le_csSup hI_bddA hy⟩) ?_
    exact hI_conv.ordConnected.out ha₀_mem hb₀_mem
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  have hminus : x₀ - ι₀ (r / 2) ∈ K := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_ι₀,
      abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  have hplus : x₀ + ι₀ (r / 2) ∈ K := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm_ι₀,
      abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  have ha_le : a₀ ≤ x₀ 0 - r / 2 := csInf_le hI_bddB ⟨_, hminus, rfl⟩
  have hb_ge : x₀ 0 + r / 2 ≤ b₀ := le_csSup hI_bddA ⟨_, hplus, rfl⟩
  have hab : a₀ < b₀ := by linarith
  refine ⟨fun _ ↦ a₀, fun _ ↦ b₀, hab, ?_⟩
  ext x
  rw [TauCeti.PDE.mem_closedBox, Fin.forall_fin_one]
  constructor
  · intro hxK
    have hxI : x 0 ∈ Set.Icc a₀ b₀ := hI_eq ▸ ⟨x, hxK, rfl⟩
    exact hxI
  · intro hxab
    have hxI : x 0 ∈ I := hI_eq ▸ hxab
    obtain ⟨y, hyK, hyx⟩ := hxI
    have hy_eq : y = x := by
      ext i
      fin_cases i
      exact hyx
    rwa [← hy_eq]

/-- **Necessity of `N ≥ 2` in Proposition `prop.BM1`** (compiled `Remark`, lines 697–715): for
`f(r) = -r^(-1/2)`, the function `g(r) = f (r⁻²)` equals `-r` on `(0, ∞)`, which is concave and
strictly decreasing (`StrictAntiOn`), yet in dimension `N = 1` the composition `K ↦ f (λ_1(K))`
is affine (and in particular Minkowski concave) on all 1D convex bodies. -/
theorem remark_dimOne_counterexample :
    let f : ℝ → ℝ := fun r ↦ -(r ^ (-(1 / 2 : ℝ)))
    let g : ℝ → ℝ := fun r ↦ f (r ^ (-2 : ℝ))
    (∀ ⦃r : ℝ⦄, 0 < r → g r = -r) ∧
      ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧ StrictAntiOn g (Set.Ioi (0 : ℝ)) ∧
      (∀ ⦃K L : Set (EuclideanSpace ℝ (Fin 1))⦄,
        Convex.IsConvexBody K → Convex.IsConvexBody L →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1) =
            t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
              (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1)) ∧
      (∀ ⦃K L : Set (EuclideanSpace ℝ (Fin 1))⦄,
        Convex.IsConvexBody K → Convex.IsConvexBody L →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
            (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
            f (TauCeti.PDE.dirichletVariationalEigenvalue
              (Opens.interior (t • K + (1 - t) • L)) 1)) := by
  intro f g
  have hg_eq : ∀ {r : ℝ}, 0 < r → g r = -r := by
    intro r hr
    dsimp only [g, f]
    rw [← Real.rpow_mul hr.le]
    norm_num
  have hg_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hxy_pos : 0 < a • x + b • y := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_smul, zero_add] at *
        have hb1 : b = 1 := by linarith
        simpa [hb1] using hy_pos
      · simp only [smul_eq_mul]
        positivity
    rw [hg_eq hx_pos, hg_eq hy_pos, hg_eq hxy_pos]
    simp only [smul_eq_mul]
    linarith
  have hg_anti : StrictAntiOn g (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    rw [hg_eq hx, hg_eq hy]
    exact neg_lt_neg hxy
  have haff :
      ∀ ⦃K L : Set (EuclideanSpace ℝ (Fin 1))⦄,
        Convex.IsConvexBody K → Convex.IsConvexBody L →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 1) =
            t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
              (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) := by
    intro K L hK hL t ht
    obtain ⟨a₁, b₁, h₁, rfl⟩ := isConvexBody_finOne_eq_closedBox hK
    obtain ⟨a₂, b₂, h₂, rfl⟩ := isConvexBody_finOne_eq_closedBox hL
    have heq := Spectral.brascampLieb_interval_eq h₁ h₂ ht
    dsimp only [f]
    linarith
  refine ⟨fun {r} hr ↦ hg_eq hr, hg_conc, hg_anti, haff, fun K L hK hL t ht ↦ (haff hK hL ht).ge⟩

/-- Joint non-vacuity sanity check for `thm_noBM`: in dimension `N = 2` and eigenvalue index
`j = 2`, a constant function trivially satisfies all hypotheses of `thm_noBM`, witnessing joint
inhabitation of the theorem's binders on non-degenerate `ℝ^2` convex bodies. -/
theorem thm_noBM_nonvacuous :
    let f : ℝ → ℝ := fun _ ↦ (0 : ℝ)
    (∀ ⦃K L : Set (EuclideanSpace ℝ (Fin 2))⦄,
      Convex.IsConvexBody K → Convex.IsConvexBody L →
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 2) +
          (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 2) ≤
          f (TauCeti.PDE.dirichletVariationalEigenvalue
            (Opens.interior (t • K + (1 - t) • L)) 2)) ∧
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f x = f y) :=
  ⟨fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl⟩

/-- Non-trivial joint non-vacuity sanity check for `prop_BM1`: for `N = 2` and the nonlinear
strictly concave, strictly increasing function `f(r) = -r^(1/2)` (so `g(r) = -r⁻¹`), both
sides of `prop_BM1` hold on all convex bodies in `ℝ^2`. -/
theorem prop_BM1_nonvacuous :
    let f : ℝ → ℝ := fun r ↦ -(r ^ (1 / 2 : ℝ))
    (ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) ∧
      MonotoneOn (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) (Set.Ioi (0 : ℝ))) ∧
      (∀ ⦃K L : Set (EuclideanSpace ℝ (Fin 2))⦄,
        Convex.IsConvexBody K → Convex.IsConvexBody L →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          t * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1) +
            (1 - t) * f (TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior L) 1) ≤
            f (TauCeti.PDE.dirichletVariationalEigenvalue
              (Opens.interior (t • K + (1 - t) • L)) 1)) := by
  intro f
  have hg_eq : ∀ {r : ℝ}, 0 < r → f (r ^ (-2 : ℝ)) = -r⁻¹ := by
    intro r hr
    dsimp only [f]
    rw [← Real.rpow_mul hr.le]
    norm_num
    rw [Real.rpow_neg_one r]
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hxy_pos : 0 < a • x + b • y := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy_pos
      · simp only [smul_eq_mul]
        positivity
    dsimp only
    rw [hg_eq hx_pos, hg_eq hy_pos, hg_eq hxy_pos]
    simp only [smul_eq_mul]
    have hsq : 2 ≤ x / y + y / x := by
      have hdiff : 0 ≤ (x - y) ^ 2 / (x * y) := div_nonneg (sq_nonneg _) (mul_pos hx_pos hy_pos).le
      have hid : x / y + y / x - 2 = (x - y) ^ 2 / (x * y) := by
        field_simp [hx_pos.ne', hy_pos.ne']
        ring
      linarith
    have hprod : 1 ≤ (a * x + b * y) * (a * x⁻¹ + b * y⁻¹) := by
      calc (1 : ℝ) = (a + b) ^ 2 := by rw [hab, one_pow]
        _ = a ^ 2 + b ^ 2 + a * b * 2 := by ring
        _ ≤ a ^ 2 + b ^ 2 + a * b * (x / y + y / x) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (mul_nonneg ha hb))
        _ = (a * x + b * y) * (a * x⁻¹ + b * y⁻¹) := by
            field_simp [hx_pos.ne', hy_pos.ne']
            ring
    have hinv_le : (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ :=
      (inv_le_iff_one_le_mul₀' hxy_pos).2 hprod
    linarith
  have hmono : MonotoneOn (fun r : ℝ ↦ f (r ^ (-2 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    fun x hx y hy hxy ↦ by
      dsimp only
      rw [hg_eq hx, hg_eq hy]
      exact neg_le_neg (inv_anti₀ hx hxy)
  exact ⟨⟨hconc, hmono⟩, prop_BM1_mpr le_rfl f hconc hmono⟩

end Papers.arxiv_2607_04418

end
