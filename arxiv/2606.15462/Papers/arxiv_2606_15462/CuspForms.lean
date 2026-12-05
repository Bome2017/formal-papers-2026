module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.CuspLaurent
public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.FrickeIdentities

/-!
# Cusp-Adapted Forms `C`, `t C`, and `C / t^j` and Integrality

This module constructs `formCMF`, `tMulFormCMF`, and `formCDivTPowMF` in `M₅^!(Γ₀(3), χ₃)`,
proves their vanishing orders at the cusp `0` (`ord_0(C) = 1`, `ord_0(t C) = 0`,
`ord_0(C / t^j) = j + 1`), and establishes pole-order and `ℤ`-integrality properties of `C / t^j`
and `t C`.

## Main definitions

* `Papers.«arxiv-2606.15462».formCMF`: `C(τ)` in `M₅^!(Γ₀(3), χ₃)`.
* `Papers.«arxiv-2606.15462».tMulFormCMF`: `t(τ) C(τ)` in `M₅^!(Γ₀(3), χ₃)`.
* `Papers.«arxiv-2606.15462».formCDivTPowMF`: `C(τ) / t(τ)^j` in `M₅^!(Γ₀(3), χ₃)`.

## Main results

* `Papers.«arxiv-2606.15462».ordZero_formCMF`: `ord_0(C) = 1` with leading coefficient `-27 i`.
* `Papers.«arxiv-2606.15462».ordZero_tMulFormCMF`: `ord_0(t C) = 0` with constant term `-i / 27`.
* `Papers.«arxiv-2606.15462».ordZero_formCDivTPowMF`: `ord_0(C / t^j) = j + 1` with leading
  coefficient `-27 i · 3^{6j}`.
* `Papers.«arxiv-2606.15462».coeff_cLaurent_div_tLaurent_pow_isInt`: `ℤ`-integrality of `C / t^j`.

## Source correspondence

* Section 4 (`prop:fricke-C`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries PowerSeries
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Coefficient Support and Leading Terms of `t`, `Θ`, and `C` -/

/-- Negative-degree coefficients of `tLaurent R` vanish. -/
theorem coeff_tLaurent_of_le_zero (R : Type*) [CommRing R] {n : ℤ} (hn : n ≤ 0) :
    (tLaurent R).coeff n = 0 := by
  rw [tLaurent_def]
  by_cases h0 : 0 ≤ n
  · lift n to ℕ using h0
    have hn0 : n = 0 := by omega
    subst hn0; rw [coeff_ofPowerSeries_natCast]; simp
  · exact coeff_ofPowerSeries_of_lt_zero R _ (not_le.mp h0)

/-- The linear coefficient of `tLaurent R` is `1`. -/
theorem coeff_tLaurent_one (R : Type*) [CommRing R] :
    (tLaurent R).coeff 1 = 1 := by
  rw [tLaurent_def]; simpa using coeff_ofPowerSeries_natCast R (tSeries.map (Int.castRingHom R)) 1

/-- Negative-degree coefficients of `thetaLaurent R` vanish. -/
theorem coeff_thetaLaurent_of_lt_zero (R : Type*) [CommRing R] {n : ℤ} (hn : n < 0) :
    (thetaLaurent R).coeff n = 0 := by
  rw [thetaLaurent_def]; exact coeff_ofPowerSeries_of_lt_zero R _ hn

/-- The constant term of `thetaLaurent R` is `1`. -/
theorem coeff_thetaLaurent_zero (R : Type*) [CommRing R] :
    (thetaLaurent R).coeff 0 = 1 := by
  rw [thetaLaurent_def]
  simpa using coeff_ofPowerSeries_natCast R (thetaSeriesQ.map (Int.castRingHom R)) 0

private theorem coeff_hLaurent_of_lt_zero (R : Type*) [CommRing R] {n : ℤ} (hn : n < 0) :
    (hLaurent R).coeff n = 0 := by
  rw [hLaurent_def]; exact coeff_ofPowerSeries_of_lt_zero R _ hn

private theorem coeff_hLaurent_zero (R : Type*) [CommRing R] :
    (hLaurent R).coeff 0 = 1 := by
  rw [hLaurent_def]; simpa using coeff_ofPowerSeries_natCast R (hSeries.map (Int.castRingHom R)) 0

private theorem coeff_mul_of_lt_zero {R : Type*} [CommSemiring R] (A B : R⸨X⸩)
    (hA : ∀ m : ℤ, m < 0 → A.coeff m = 0) (hB : ∀ m : ℤ, m < 0 → B.coeff m = 0)
    {n : ℤ} (hn : n < 0) :
    (A * B).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 < 0
  · rw [hA x.1 hx1, zero_mul]
  · rw [hB x.2 (by omega), mul_zero]

private theorem coeff_mul_zero_of_lt_zero {R : Type*} [CommSemiring R] (A B : R⸨X⸩)
    (hA : ∀ m : ℤ, m < 0 → A.coeff m = 0) (hB : ∀ m : ℤ, m < 0 → B.coeff m = 0) :
    (A * B).coeff 0 = A.coeff 0 * B.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
  · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 < 0
    · rw [hA x.1 hx1, zero_mul]
    · by_cases hx2 : x.2 < 0
      · rw [hB x.2 hx2, mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) hne
  · intro hnot
    by_cases h0a : A.coeff 0 = 0
    · simp [h0a]
    · by_cases h0b : B.coeff 0 = 0
      · simp [h0b]
      · exact absurd (Finset.mem_antidiagonal.mpr
          ⟨(HahnSeries.mem_support A 0).2 h0a, (HahnSeries.mem_support B 0).2 h0b, zero_add 0⟩)
          hnot

/-- Negative-degree coefficients of `cLaurent R` vanish (`C` is holomorphic at `∞`). -/
theorem coeff_cLaurent_of_lt_zero (R : Type*) [Field R] {n : ℤ} (hn : n < 0) :
    (cLaurent R).coeff n = 0 := by
  have hc : cLaurent R =
      thetaLaurent R * ((HahnSeries.single (-1 : ℤ) 1 * laurentD R (tLaurent R)) * hLaurent R) := by
    rw [cLaurent_def, div_eq_mul_inv, inv_tLaurent_eq]; ring
  have hs_lt0 : ∀ m : ℤ, m < 0 →
      (HahnSeries.single (-1 : ℤ) 1 * laurentD R (tLaurent R)).coeff m = 0 := by
    intro m hm
    rw [coeff_single_mul, one_mul, coeff_laurentD, coeff_tLaurent_of_le_zero R (by omega),
      smul_zero]
  rw [hc]
  exact coeff_mul_of_lt_zero _ _ (fun m hm ↦ coeff_thetaLaurent_of_lt_zero R hm)
    (fun m hm ↦ coeff_mul_of_lt_zero _ _ hs_lt0 (fun k hk ↦ coeff_hLaurent_of_lt_zero R hk) hm) hn

/-- The constant term of `cLaurent R` is `1`. -/
theorem coeff_cLaurent_zero (R : Type*) [Field R] :
    (cLaurent R).coeff 0 = 1 := by
  have hc : cLaurent R =
      thetaLaurent R * ((HahnSeries.single (-1 : ℤ) 1 * laurentD R (tLaurent R)) * hLaurent R) := by
    rw [cLaurent_def, div_eq_mul_inv, inv_tLaurent_eq]; ring
  have hs_lt0 : ∀ m : ℤ, m < 0 →
      (HahnSeries.single (-1 : ℤ) 1 * laurentD R (tLaurent R)).coeff m = 0 := by
    intro m hm
    rw [coeff_single_mul, one_mul, coeff_laurentD, coeff_tLaurent_of_le_zero R (by omega),
      smul_zero]
  have hs0 : (HahnSeries.single (-1 : ℤ) 1 * laurentD R (tLaurent R)).coeff 0 = 1 := by
    rw [coeff_single_mul, one_mul, show (0 : ℤ) - -1 = 1 by ring, coeff_laurentD,
      coeff_tLaurent_one, one_smul]
  rw [hc, coeff_mul_zero_of_lt_zero _ _ (fun m hm ↦ coeff_thetaLaurent_of_lt_zero R hm)
    (fun m hm ↦ coeff_mul_of_lt_zero _ _ hs_lt0 (fun k hk ↦ coeff_hLaurent_of_lt_zero R hk) hm),
    coeff_mul_zero_of_lt_zero _ _ hs_lt0 (fun m hm ↦ coeff_hLaurent_of_lt_zero R hm),
    coeff_thetaLaurent_zero, hs0, coeff_hLaurent_zero]
  ring

private theorem coeff_tLaurent_mul_of_le_zero (R : Type*) [CommRing R] (A : R⸨X⸩)
    (hA : ∀ m : ℤ, m < 0 → A.coeff m = 0) {n : ℤ} (hn : n ≤ 0) :
    (tLaurent R * A).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ≤ 0
  · rw [coeff_tLaurent_of_le_zero R hx1, zero_mul]
  · rw [hA x.2 (by omega), mul_zero]

private theorem coeff_tLaurent_mul_one (R : Type*) [CommRing R] (A : R⸨X⸩)
    (hA : ∀ m : ℤ, m < 0 → A.coeff m = 0) :
    (tLaurent R * A).coeff 1 = A.coeff 0 := by
  have h1 : tLaurent R * A =
      HahnSeries.single 1 1 * (HahnSeries.single (-1 : ℤ) 1 * tLaurent R * A) := by
    rw [← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single]; simp
  rw [h1, coeff_single_mul, one_mul, sub_self,
    coeff_mul_zero_of_lt_zero _ _ (fun m hm ↦ by
      rw [coeff_single_mul, one_mul, coeff_tLaurent_of_le_zero R (by omega)]) hA,
    coeff_single_mul, one_mul, show (0 : ℤ) - -1 = 1 by ring, coeff_tLaurent_one, one_mul]

private theorem coeff_tLaurent_pow_of_lt_nat (R : Type*) [CommRing R] (j : ℕ) {n : ℤ}
    (hn : n < (j : ℤ)) :
    (tLaurent R ^ j).coeff n = 0 := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero]; have hn0 : n ≠ 0 := ne_of_lt hn; simp [HahnSeries.coeff_one, hn0]
  | succ j ih =>
    rw [pow_succ', HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 ≤ 0
    · rw [coeff_tLaurent_of_le_zero R hx1, zero_mul]
    · rw [ih (by omega), mul_zero]

private theorem coeff_tLaurent_pow_leading (R : Type*) [CommRing R] (j : ℕ) :
    (tLaurent R ^ j).coeff (j : ℤ) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    have hshift : tLaurent R * tLaurent R ^ j =
        HahnSeries.single (1 : ℤ) 1 *
          (HahnSeries.single (-1 : ℤ) 1 * tLaurent R * tLaurent R ^ j) := by
      rw [← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single]; simp
    rw [hshift, coeff_single_mul, one_mul, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring]
    have hpow_shift : (tLaurent R ^ j).coeff (j : ℤ) =
        (HahnSeries.single (-(j : ℤ)) 1 * tLaurent R ^ j).coeff 0 := by
      rw [coeff_single_mul, one_mul, zero_sub, neg_neg]
    have hsub : (HahnSeries.single (-1 : ℤ) 1 * tLaurent R * tLaurent R ^ j).coeff (j : ℤ) =
        ((HahnSeries.single (-1 : ℤ) 1 * tLaurent R) *
          (HahnSeries.single (-(j : ℤ)) 1 * tLaurent R ^ j)).coeff 0 := by
      have heq : HahnSeries.single (-(j : ℤ)) 1 *
          (HahnSeries.single (-1 : ℤ) 1 * tLaurent R * tLaurent R ^ j) =
          (HahnSeries.single (-1 : ℤ) 1 * tLaurent R) *
            (HahnSeries.single (-(j : ℤ)) 1 * tLaurent R ^ j) := by ring
      rw [← heq, coeff_single_mul, one_mul, zero_sub, neg_neg]
    rw [hsub, coeff_mul_zero_of_lt_zero _ _
      (fun m hm ↦ by rw [coeff_single_mul, one_mul, coeff_tLaurent_of_le_zero R (by omega)])
      (fun m hm ↦ by rw [coeff_single_mul, one_mul, coeff_tLaurent_pow_of_lt_nat R j (by omega)]),
      coeff_single_mul, one_mul, show (0 : ℤ) - -1 = 1 by ring, coeff_tLaurent_one, one_mul,
      ← hpow_shift, ih]

/-! ### 2. Cusp-Adapted Modular Forms and Cusp Orders at `0` -/

/-- The weight-five form `C` viewed in `M₅^!(Γ₀(3), χ₃)`, holomorphic at `0`. -/
noncomputable def formCMF : WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := formC
  mdifferentiable' := by
    have hform : formC = fun z ↦ weightThreeTheta z *
        (Derivative.normalizedDerivOfComplex hauptmodulT z / hauptmodulT z) := funext formC_def
    rw [hform]
    exact weightThreeTheta_mdifferentiable.mul
      ((Derivative.normalizedDerivOfComplex_mdifferentiable hauptmodulT_mdifferentiable).div
        hauptmodulT_mdifferentiable hauptmodulT_ne_zero)
  slash_gamma0' := fun _ hγ ↦ formC_slash_gamma0 hγ
  qExpansionInfty := cLaurent ℂ
  hasSum_infty' := (hasLaurentExpansion_def _ _).mp hasLaurentExpansion_formC
  qExpansionZero := (-27 * Complex.I) • (tLaurent ℂ * cLaurent ℂ)
  hasSum_zero' := by
    obtain ⟨Y, hY⟩ := (hasLaurentExpansion_def _ _).mp (hasLaurentExpansion_smul (-27 * Complex.I)
      (hasLaurentExpansion_mul hasLaurentExpansion_hauptmodulT hasLaurentExpansion_formC))
    refine ⟨Y, fun τ hτ ↦ ?_⟩
    rw [formC_fricke]; simpa [mul_assoc] using hY τ hτ

@[simp]
theorem formCMF_apply (τ : ℍ) : formCMF τ = formC τ := by
  rw [formCMF]

theorem formCMF_toFun : formCMF.toFun = formC := by
  rw [formCMF]

theorem formCMF_qExpansionInfty : formCMF.qExpansionInfty = cLaurent ℂ := by
  rw [formCMF]

theorem formCMF_qExpansionZero :
    formCMF.qExpansionZero = (-27 * Complex.I) • (tLaurent ℂ * cLaurent ℂ) := by
  rw [formCMF]

theorem formCMF_isHolomorphicAtZero : formCMF.IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def]
  intro n hn; rw [formCMF_qExpansionZero]; simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [coeff_tLaurent_mul_of_le_zero ℂ (cLaurent ℂ)
    (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm) hn.le, mul_zero]

/-- Vanishing order `ord_0(C) = 1` at the cusp `0` with leading coefficient `-27 i`. -/
theorem ordZero_formCMF :
    formCMF.qExpansionZero.coeff 0 = 0 ∧ formCMF.qExpansionZero.coeff 1 = -27 * Complex.I := by
  rw [formCMF_qExpansionZero]; simp only [HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [coeff_tLaurent_mul_of_le_zero ℂ (cLaurent ℂ)
      (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm) le_rfl, mul_zero]
  · rw [coeff_tLaurent_mul_one ℂ (cLaurent ℂ) (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm),
      coeff_cLaurent_zero, mul_one]

/-- The cusp form `t C ∈ S₅(Γ₀(3), χ₃)`. -/
noncomputable def tMulFormCMF : WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := fun τ ↦ hauptmodulT τ * formC τ
  mdifferentiable' := hauptmodulT_mdifferentiable.mul formCMF.mdifferentiable'
  slash_gamma0' := fun γ hγ ↦ by
    ext τ
    have hpos : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) := by
      simp [Matrix.SpecialLinearGroup.mapGL]
    rw [show (5 : ℤ) = 0 + 5 by ring, detSlash_mul_apply hpos,
      congrFun (hauptmodulT_slash_gamma0 hγ) τ, congrFun (formC_slash_gamma0 hγ) τ]
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  qExpansionInfty := tLaurent ℂ * cLaurent ℂ
  hasSum_infty' := (hasLaurentExpansion_def _ _).mp
    (hasLaurentExpansion_mul hasLaurentExpansion_hauptmodulT hasLaurentExpansion_formC)
  qExpansionZero := (-(Complex.I / 27)) • cLaurent ℂ
  hasSum_zero' := by
    obtain ⟨Y, hY⟩ := (hasLaurentExpansion_def _ _).mp
      (hasLaurentExpansion_smul (-(Complex.I / 27)) hasLaurentExpansion_formC)
    refine ⟨Y, fun τ hτ ↦ ?_⟩; rw [t_mul_formC_fricke]; exact hY τ hτ

@[simp]
theorem tMulFormCMF_apply (τ : ℍ) : tMulFormCMF τ = hauptmodulT τ * formC τ := by
  rw [tMulFormCMF]

theorem tMulFormCMF_toFun : tMulFormCMF.toFun = fun τ ↦ hauptmodulT τ * formC τ := by
  rw [tMulFormCMF]

theorem tMulFormCMF_qExpansionInfty : tMulFormCMF.qExpansionInfty = tLaurent ℂ * cLaurent ℂ := by
  rw [tMulFormCMF]

theorem tMulFormCMF_qExpansionZero :
    tMulFormCMF.qExpansionZero = (-(Complex.I / 27)) • cLaurent ℂ := by
  rw [tMulFormCMF]

theorem tMulFormCMF_isHolomorphicAtZero : tMulFormCMF.IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def]
  intro n hn; rw [tMulFormCMF_qExpansionZero]; simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [coeff_cLaurent_of_lt_zero ℂ hn, mul_zero]

/-- Vanishing order `ord_0(t C) = 0` at the cusp `0` with constant term `-i / 27`. -/
theorem ordZero_tMulFormCMF :
    tMulFormCMF.qExpansionZero.coeff 0 = -(Complex.I / 27) := by
  rw [tMulFormCMF_qExpansionZero]; simp [coeff_cLaurent_zero]

/-- The cusp-adapted basis element `C / t^j ∈ M₅^!(Γ₀(3), χ₃)`, holomorphic at `0`. -/
noncomputable def formCDivTPowMF (j : ℕ) : WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := fun τ ↦ formC τ / hauptmodulT τ ^ j
  mdifferentiable' :=
    formCMF.mdifferentiable'.div (hauptmodulT_mdifferentiable.pow j)
      (fun τ ↦ pow_ne_zero j (hauptmodulT_ne_zero τ))
  slash_gamma0' := fun γ hγ ↦ by
    ext τ
    have hpos : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) := by
      simp [Matrix.SpecialLinearGroup.mapGL]
    rw [show (5 : ℤ) = 5 - (j : ℤ) * 0 by ring, detSlash_div_apply hpos,
      detSlash_pow_apply hpos, congrFun (formC_slash_gamma0 hγ) τ,
      congrFun (hauptmodulT_slash_gamma0 hγ) τ]
    simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  qExpansionInfty := cLaurent ℂ / tLaurent ℂ ^ j
  hasSum_infty' := by
    have h1 : (fun τ ↦ formC τ / hauptmodulT τ ^ j) =
        fun τ ↦ formC τ * ((hauptmodulT τ)⁻¹) ^ j := by
      ext τ; rw [div_eq_mul_inv, inv_pow]
    simpa [h1, div_eq_mul_inv] using (hasLaurentExpansion_def _ _).mp
      (hasLaurentExpansion_mul hasLaurentExpansion_formC
        (hasLaurentExpansion_pow hasLaurentExpansion_inv_hauptmodulT j))
  qExpansionZero :=
    (-27 * Complex.I * (3 : ℂ) ^ (6 * (j : ℤ))) • (cLaurent ℂ * tLaurent ℂ ^ (j + 1))
  hasSum_zero' := by
    obtain ⟨Y, hY⟩ := (hasLaurentExpansion_def _ _).mp
      (hasLaurentExpansion_smul (-27 * Complex.I * (3 : ℂ) ^ (6 * (j : ℤ)))
        (hasLaurentExpansion_mul hasLaurentExpansion_formC
          (hasLaurentExpansion_pow hasLaurentExpansion_hauptmodulT (j + 1))))
    refine ⟨Y, fun τ hτ ↦ ?_⟩
    rw [formCDivTPow_fricke]; simpa [mul_assoc] using hY τ hτ

@[simp]
theorem formCDivTPowMF_apply (j : ℕ) (τ : ℍ) :
    formCDivTPowMF j τ = formC τ / hauptmodulT τ ^ j := by
  rw [formCDivTPowMF]

theorem formCDivTPowMF_toFun (j : ℕ) :
    (formCDivTPowMF j).toFun = fun τ ↦ formC τ / hauptmodulT τ ^ j := by
  rw [formCDivTPowMF]

theorem formCDivTPowMF_qExpansionInfty (j : ℕ) :
    (formCDivTPowMF j).qExpansionInfty = cLaurent ℂ / tLaurent ℂ ^ j := by
  rw [formCDivTPowMF]

theorem formCDivTPowMF_qExpansionZero (j : ℕ) :
    (formCDivTPowMF j).qExpansionZero =
      (-27 * Complex.I * (3 : ℂ) ^ (6 * (j : ℤ))) • (cLaurent ℂ * tLaurent ℂ ^ (j + 1)) := by
  rw [formCDivTPowMF]

theorem formCDivTPowMF_isHolomorphicAtZero (j : ℕ) :
    (formCDivTPowMF j).IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def]
  intro n hn; rw [formCDivTPowMF_qExpansionZero]; simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [coeff_mul_of_lt_zero _ _ (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm)
    (fun m hm ↦ coeff_tLaurent_pow_of_lt_nat ℂ (j + 1) (by omega)) hn, mul_zero]

/-- Vanishing order `ord_0(C / t^j) = j + 1` at the cusp `0` with leading coefficient
`-27 i · 3^{6j}`. -/
theorem ordZero_formCDivTPowMF (j : ℕ) :
    (∀ n : ℤ, n < (j : ℤ) + 1 → (formCDivTPowMF j).qExpansionZero.coeff n = 0) ∧
      (formCDivTPowMF j).qExpansionZero.coeff ((j : ℤ) + 1) =
        -27 * Complex.I * (3 : ℂ) ^ (6 * (j : ℤ)) := by
  rw [formCDivTPowMF_qExpansionZero]; simp only [HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hmul0 : (cLaurent ℂ * tLaurent ℂ ^ (j + 1)).coeff n = 0 := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < 0
      · rw [coeff_cLaurent_of_lt_zero ℂ hx1, zero_mul]
      · rw [coeff_tLaurent_pow_of_lt_nat ℂ (j + 1) (by omega), mul_zero]
    rw [hmul0, mul_zero]
  · have hshift : cLaurent ℂ * tLaurent ℂ ^ (j + 1) =
        HahnSeries.single ((j : ℤ) + 1) 1 *
          (cLaurent ℂ * (HahnSeries.single (-((j : ℤ) + 1)) 1 * tLaurent ℂ ^ (j + 1))) := by
      have hc : HahnSeries.single ((j : ℤ) + 1) (1 : ℂ) *
          (cLaurent ℂ * (HahnSeries.single (-((j : ℤ) + 1)) 1 * tLaurent ℂ ^ (j + 1))) =
          (HahnSeries.single ((j : ℤ) + 1) 1 * HahnSeries.single (-((j : ℤ) + 1)) 1) *
            (cLaurent ℂ * tLaurent ℂ ^ (j + 1)) := by ring
      rw [hc, HahnSeries.single_mul_single]; simp
    rw [hshift, coeff_single_mul, one_mul, sub_self,
      coeff_mul_zero_of_lt_zero _ _ (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm)
        (fun m hm ↦ by
          rw [coeff_single_mul, one_mul]
          exact coeff_tLaurent_pow_of_lt_nat ℂ (j + 1) (by omega)),
      coeff_cLaurent_zero, coeff_single_mul, one_mul, zero_sub, neg_neg,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      coeff_tLaurent_pow_leading, mul_one, mul_one]

/-! ### 3. Pole-Order and `ℤ`-Integrality Properties of `C / t^j` and `t C` -/

private theorem coeff_hLaurent_pow_of_lt_zero (R : Type*) [CommRing R] (j : ℕ) {m : ℤ}
    (hm : m < 0) :
    (hLaurent R ^ j).coeff m = 0 := by
  induction j generalizing m with
  | zero => rw [pow_zero]; have hm0 : m ≠ 0 := ne_of_lt hm; simp [HahnSeries.coeff_one, hm0]
  | succ j ih =>
    rw [pow_succ']
    exact coeff_mul_of_lt_zero _ _ (fun k hk ↦ coeff_hLaurent_of_lt_zero R hk)
      (fun k hk ↦ ih hk) hm

private theorem coeff_hLaurent_pow_zero (R : Type*) [CommRing R] (j : ℕ) :
    (hLaurent R ^ j).coeff 0 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', coeff_mul_zero_of_lt_zero _ _ (fun k hk ↦ coeff_hLaurent_of_lt_zero R hk)
      (fun k hk ↦ coeff_hLaurent_pow_of_lt_zero R j hk), coeff_hLaurent_zero, ih, one_mul]

private theorem inv_tLaurent_pow_eq (R : Type*) [Field R] (j : ℕ) :
    (tLaurent R ^ j)⁻¹ = HahnSeries.single (-(j : ℤ)) 1 * hLaurent R ^ j := by
  rw [← inv_pow, inv_tLaurent_eq, mul_pow, HahnSeries.single_pow, one_pow]
  congr 1; ring_nf

/-- `C / t^j` has no terms of degree `< -j`. -/
theorem coeff_cLaurent_div_tLaurent_pow_of_lt (R : Type*) [Field R] (j : ℕ) {n : ℤ}
    (hn : n < -(j : ℤ)) :
    (cLaurent R / tLaurent R ^ j).coeff n = 0 := by
  rw [div_eq_mul_inv, inv_tLaurent_pow_eq, ← mul_assoc, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_antidiagonal] at hx
  by_cases hx2 : x.2 < 0
  · rw [coeff_hLaurent_pow_of_lt_zero R j hx2, mul_zero]
  · rw [coeff_mul_single, coeff_cLaurent_of_lt_zero R (by omega), zero_mul, zero_mul]

/-- The leading `q^{-j}` coefficient of `C / t^j` is `1`. -/
theorem coeff_cLaurent_div_tLaurent_pow_leading (R : Type*) [Field R] (j : ℕ) :
    (cLaurent R / tLaurent R ^ j).coeff (-(j : ℤ)) = 1 := by
  rw [div_eq_mul_inv, inv_tLaurent_pow_eq, ← mul_assoc,
    show cLaurent R * HahnSeries.single (-(j : ℤ)) 1 =
      HahnSeries.single (-(j : ℤ)) 1 * cLaurent R by ring,
    mul_assoc, coeff_single_mul, one_mul, sub_self,
    coeff_mul_zero_of_lt_zero _ _ (fun m hm ↦ coeff_cLaurent_of_lt_zero R hm)
      (fun m hm ↦ coeff_hLaurent_pow_of_lt_zero R j hm),
    coeff_cLaurent_zero, coeff_hLaurent_pow_zero, mul_one]

private theorem mul_coeff_isInt (A B : ℚ⸨X⸩)
    (hA : ∀ i : ℤ, ∃ m : ℤ, A.coeff i = (m : ℚ))
    (hB : ∀ i : ℤ, ∃ m : ℤ, B.coeff i = (m : ℚ)) (i : ℤ) :
    ∃ m : ℤ, (A * B).coeff i = (m : ℚ) := by
  rw [HahnSeries.coeff_mul]; choose mA hmA using hA; choose mB hmB using hB
  refine ⟨∑ x ∈ Finset.antidiagonal A.isPWO_support' B.isPWO_support' i, mA x.1 * mB x.2, ?_⟩
  push_cast; exact Finset.sum_congr rfl fun x _ ↦ by rw [hmA x.1, hmB x.2]

private theorem coeff_tLaurent_isInt (i : ℤ) : ∃ m : ℤ, (tLaurent ℚ).coeff i = (m : ℚ) := by
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi
    exact ⟨tSeries.coeff i, by rw [tLaurent_def, coeff_ofPowerSeries_natCast]; simp⟩
  · exact ⟨0, by simp [coeff_tLaurent_of_le_zero ℚ (not_le.mp hi).le]⟩

private theorem coeff_cLaurent_isInt (k : ℤ) : ∃ m : ℤ, (cLaurent ℚ).coeff k = (m : ℚ) := by
  have hc : cLaurent ℚ =
      thetaLaurent ℚ * ((HahnSeries.single (-1 : ℤ) 1 * laurentD ℚ (tLaurent ℚ)) * hLaurent ℚ) := by
    rw [cLaurent_def, div_eq_mul_inv, inv_tLaurent_eq]; ring
  have hh_int : ∀ i : ℤ, ∃ m : ℤ, (hLaurent ℚ).coeff i = (m : ℚ) := fun i ↦ by
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      exact ⟨hSeries.coeff i, by rw [hLaurent_def, coeff_ofPowerSeries_natCast]; simp⟩
    · exact ⟨0, by simp [coeff_hLaurent_of_lt_zero ℚ (not_le.mp hi)]⟩
  rw [hc]
  refine mul_coeff_isInt _ _ (fun i ↦ ?_) (mul_coeff_isInt _ _ (fun i ↦ ?_) hh_int) k
  · by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      exact ⟨thetaSeriesQ.coeff i, by rw [thetaLaurent_def, coeff_ofPowerSeries_natCast]; simp⟩
    · exact ⟨0, by simp [coeff_thetaLaurent_of_lt_zero ℚ (not_le.mp hi)]⟩
  · rw [coeff_single_mul, one_mul, coeff_laurentD]
    by_cases hi : 0 ≤ i - -1
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, i - -1 = (d : ℤ) :=
        ⟨(i - -1).toNat, (Int.toNat_of_nonneg hi).symm⟩
      exact ⟨(i - -1) * tSeries.coeff d,
        by rw [tLaurent_def, hd, coeff_ofPowerSeries_natCast]; simp [zsmul_eq_mul]⟩
    · exact ⟨0, by rw [coeff_tLaurent_of_le_zero ℚ (by omega), smul_zero, Int.cast_zero]⟩

/-- Every coefficient of `C / t^j` over `ℚ` is an integer. -/
theorem coeff_cLaurent_div_tLaurent_pow_isInt (j : ℕ) (n : ℤ) :
    ∃ m : ℤ, (cLaurent ℚ / tLaurent ℚ ^ j).coeff n = (m : ℚ) := by
  have hh_int : ∀ i : ℤ, ∃ m : ℤ, (hLaurent ℚ).coeff i = (m : ℚ) := fun i ↦ by
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      exact ⟨hSeries.coeff i, by rw [hLaurent_def, coeff_ofPowerSeries_natCast]; simp⟩
    · exact ⟨0, by simp [coeff_hLaurent_of_lt_zero ℚ (not_le.mp hi)]⟩
  have hhh_int : ∀ (s : ℕ) (k : ℤ), ∃ m : ℤ, (hLaurent ℚ ^ s).coeff k = (m : ℚ) := by
    intro s; induction s with
    | zero =>
      intro k
      by_cases hk : k = 0
      · exact ⟨1, by subst hk; simp⟩
      · exact ⟨0, by simp [HahnSeries.coeff_one, hk]⟩
    | succ s ih => rw [pow_succ']; exact mul_coeff_isInt _ _ hh_int ih
  rw [div_eq_mul_inv, inv_tLaurent_pow_eq, ← mul_assoc]
  exact mul_coeff_isInt _ _ (fun i ↦ by
    obtain ⟨m, hm⟩ := coeff_cLaurent_isInt (i - -(j : ℤ))
    exact ⟨m, by rw [coeff_mul_single, hm, mul_one]⟩) (hhh_int j) n

/-- Every coefficient of `t C` over `ℚ` is an integer. -/
theorem coeff_tLaurent_mul_cLaurent_isInt (n : ℤ) :
    ∃ m : ℤ, (tLaurent ℚ * cLaurent ℚ).coeff n = (m : ℚ) :=
  mul_coeff_isInt _ _ coeff_tLaurent_isInt coeff_cLaurent_isInt n

/-- Rational-to-complex compatibility for coefficients of `C / t^j`. -/
theorem coeff_cLaurent_div_tLaurent_pow_map (j : ℕ) (n : ℤ) :
    (cLaurent ℂ / tLaurent ℂ ^ j).coeff n =
      algebraMap ℚ ℂ ((cLaurent ℚ / tLaurent ℚ ^ j).coeff n) := by
  let φ : ℚ⸨X⸩ →+* ℂ⸨X⸩ := HahnSeries.mapRingHom (algebraMap ℚ ℂ)
  have hφ_coeff : ∀ (A : ℚ⸨X⸩) (k : ℤ), (φ A).coeff k = algebraMap ℚ ℂ (A.coeff k) :=
    fun A k ↦ by simp [φ]
  have map_ps : ∀ (P : PowerSeries ℤ),
      φ (((P.map (Int.castRingHom ℚ) : PowerSeries ℚ) : ℚ⸨X⸩)) =
        ((P.map (Int.castRingHom ℂ) : PowerSeries ℂ) : ℂ⸨X⸩) := by
    intro P; ext k; rw [hφ_coeff]
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk; simp
    · rw [coeff_ofPowerSeries_of_lt_zero _ _ (not_le.mp hk),
        coeff_ofPowerSeries_of_lt_zero _ _ (not_le.mp hk), map_zero]
  have ht_map : φ (tLaurent ℚ) = tLaurent ℂ := by
    rw [tLaurent_def, tLaurent_def]; exact map_ps tSeries
  have hth_map : φ (thetaLaurent ℚ) = thetaLaurent ℂ := by
    rw [thetaLaurent_def, thetaLaurent_def]; exact map_ps thetaSeriesQ
  have hh_map : φ (hLaurent ℚ) = hLaurent ℂ := by
    rw [hLaurent_def, hLaurent_def]; exact map_ps hSeries
  have hd_map : φ (laurentD ℚ (tLaurent ℚ)) = laurentD ℂ (tLaurent ℂ) := by
    ext k; rw [hφ_coeff, coeff_laurentD, coeff_laurentD, ← ht_map, hφ_coeff]; simp [zsmul_eq_mul]
  have hs_map : φ (HahnSeries.single (-1 : ℤ) (1 : ℚ)) = HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
    ext k; rw [hφ_coeff]; simp [HahnSeries.coeff_single]
  have hc_map : φ (cLaurent ℚ) = cLaurent ℂ := by
    have hq : cLaurent ℚ = thetaLaurent ℚ *
        ((HahnSeries.single (-1 : ℤ) 1 * laurentD ℚ (tLaurent ℚ)) * hLaurent ℚ) := by
      rw [cLaurent_def, div_eq_mul_inv, inv_tLaurent_eq]; ring
    have hc : cLaurent ℂ = thetaLaurent ℂ *
        ((HahnSeries.single (-1 : ℤ) 1 * laurentD ℂ (tLaurent ℂ)) * hLaurent ℂ) := by
      rw [cLaurent_def, div_eq_mul_inv, inv_tLaurent_eq]; ring
    rw [hq, hc, map_mul, map_mul, map_mul, hth_map, hh_map, hd_map, hs_map]
  have hdiv_map : φ (cLaurent ℚ / tLaurent ℚ ^ j) = cLaurent ℂ / tLaurent ℂ ^ j := by
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, hc_map, map_inv₀, map_pow, ht_map]
  rw [← hdiv_map, hφ_coeff]

/-- Rational-to-complex compatibility for coefficients of `t C`. -/
theorem coeff_tLaurent_mul_cLaurent_map (n : ℤ) :
    (tLaurent ℂ * cLaurent ℂ).coeff n =
      algebraMap ℚ ℂ ((tLaurent ℚ * cLaurent ℚ).coeff n) := by
  let φ : ℚ⸨X⸩ →+* ℂ⸨X⸩ := HahnSeries.mapRingHom (algebraMap ℚ ℂ)
  have hφ_coeff : ∀ (A : ℚ⸨X⸩) (k : ℤ), (φ A).coeff k = algebraMap ℚ ℂ (A.coeff k) :=
    fun A k ↦ by simp [φ]
  have ht_map : φ (tLaurent ℚ) = tLaurent ℂ := by
    ext k; rw [hφ_coeff, tLaurent_def, tLaurent_def]
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk; simp
    · rw [coeff_ofPowerSeries_of_lt_zero _ _ (not_le.mp hk),
        coeff_ofPowerSeries_of_lt_zero _ _ (not_le.mp hk), map_zero]
  have hc_map : φ (cLaurent ℚ) = cLaurent ℂ := by
    ext k; rw [hφ_coeff]
    simpa using (coeff_cLaurent_div_tLaurent_pow_map 0 k).symm
  have hmul_map : φ (tLaurent ℚ * cLaurent ℚ) = tLaurent ℂ * cLaurent ℂ := by
    rw [map_mul, ht_map, hc_map]
  rw [← hmul_map, hφ_coeff]

end Papers.arxiv_2606_15462
