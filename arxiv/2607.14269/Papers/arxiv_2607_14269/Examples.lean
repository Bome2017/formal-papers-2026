module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic
public import Papers.arxiv_2607_14269.TmaxCriterion

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Worked Examples `ex:rad`, `ex:stab`, and Stability Discriminant Characterization

This module formalizes Examples `ex:rad` and `ex:stab` from Supplementary Material Section
`sec:discbound` of Graf, Kevrekidis, and Townsend, *Blow-up Parameter Landscapes for Polynomial
Dynamical Systems* (`arXiv:2607.14269v1`), together with explicit counterexamples disproving both
directions of the characteristic-polynomial coefficient-vanishing formula for `X_S`.

## Main declarations

* **Example `ex:rad`** (`exRadField`, `radDiscriminant_exRadField`, `posDiscriminant_exRadField`,
  `systemHasBlowup_exRadField`, `systemHasPositiveOrthantBlowup_exRadField`,
  `not_systemHasPositiveOrthantBlowup_exRadField`, `not_systemHasBlowup_exRadField_zero`):
  univariate quadratic system `ẋ = λ x²` with `X_R = {0}`, `X_P = ∅`, finite-time blow-up for
  all `λ ≠ 0`, and positive-orthant blow-up iff `λ > 0`.
* **Example `ex:stab`** (`exStabField`, `infTangentialField_exStabField`,
  `jacobian_exStabField`, `isEquilibriumAtInf_exStabField_iff`, `charpoly_exStabField_static`,
  `eigenvalues_exStabField_static_iff`, `algDiscriminant_exStabField`,
  `stabDiscriminant_exStabField`, `not_systemHasBlowup_exStabField`, `hasGrowUp_exStabField`):
  three-dimensional linear system `ẋ₁ = x₁`, `ẋ₂ = λ x₂ - x₃`, `ẋ₃ = x₂ + λ x₃` with Hopf
  bifurcation at infinity at `λ = 1`, `X_A = ∅`, `X_S = {1}`, no finite-time blow-up, and explicit
  grow-up trajectory `x(t) = (e^t, 0, 0)`.
* **Coefficient-vanishing counterexamples** (`erratum_stab_coeff_not_necessary`,
  `erratum_stab_coeff_not_sufficient`): disproving both necessity (`λ = 1`) and sufficiency
  (`λ = 2`) of the `c_i = 0` formulation on `exStabField`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Supplementary Material Section `sec:discbound`, Example `ex:rad`
  (`724–728`, `789`) and Example `ex:stab` (`734–736`, `740–766`).

## Formalization notes

* Section `sec:discbound` (`BlowupLandscapesarxiv.tex:734-736`) writes `X_S` as the
  projection of the vanishing sets of the characteristic polynomial coefficients `c_i`. Theorems
  `erratum_stab_coeff_not_necessary` (`λ = 1`) and `erratum_stab_coeff_not_sufficient` (`λ = 2`)
  prove that neither implication holds for `exStabField`.
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

/-! ### Private Helpers -/

section Helpers

private noncomputable def coordCLM {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordCLM k z = z k := rfl

private lemma coordCLM_single {d : ℕ} (k j : Fin d) :
    coordCLM k (EuclideanSpace.single j (1 : ℝ)) = if k = j then 1 else 0 := by
  simp [coordCLM_apply, PiLp.single_apply]

private lemma hasFDerivAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) (coordCLM k) z :=
  (coordCLM k).hasFDerivAt

private lemma hasFDerivAt_toLp {d : ℕ} {φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ' : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasFDerivAt (φ i) (φ' i) z) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi φ')) z :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hasFDerivAt_pi.mpr hφ)

private lemma norm_eq_one_fin1_iff (z : EuclideanSpace ℝ (Fin 1)) :
    ‖z‖ = 1 ↔ z = WithLp.toLp 2 ![1] ∨ z = WithLp.toLp 2 ![-1] := by
  constructor
  · intro hz
    have hsq : z 0 ^ 2 = 1 := by
      have h := congr_arg (· ^ 2) hz
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
      simpa using h
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · left; ext i; fin_cases i; simp [h0]
    · right; ext i; fin_cases i; simp [h0]
  · rintro (rfl | rfl) <;>
    · rw [EuclideanSpace.norm_eq]; simp

private lemma norm_eq_one_fin3_iff (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ = 1 ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
  constructor
  · intro hz
    have h := congr_arg (· ^ 2) hz
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [Fin.sum_univ_three, add_assoc] using h
  · intro hsq
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hsum : z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) = 1 := by linarith
    simp [hsum, add_assoc]

private lemma isHomogeneous_X_pow {d : ℕ} (i : Fin d) (k : ℕ) :
    (MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℝ).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow k

private lemma isHomogeneous_C_mul_X_pow {d : ℕ} (c : ℝ) (i : Fin d) (k : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℝ).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin d) c).mul (isHomogeneous_X_pow i k)

end Helpers

/-! ### Example `ex:rad`: Univariate Quadratic System (`X_R = {0}`, `X_P = ∅`) -/

section ExRad

/-- Parameterized univariate quadratic system `ẋ = λ x²` (`ex:rad`). -/
noncomputable def exRadField : ParamPolyField 1 1 :=
  ![MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) ^ 2]

theorem exRadField_def :
    exRadField = ![MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) ^ 2] := (rfl)

private lemma specializeParam_exRadField_zero (lam : ℝ) :
    specializeParam exRadField ![lam] 0 = MvPolynomial.C lam * MvPolynomial.X 0 ^ 2 := by
  rw [specializeParam_apply, exRadField_def]
  simp

private lemma finset_univ_fin_one : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext i; simp [Fin.eq_zero i]

/-- At `λ = 0`, `exRadField` has state degree `0`. -/
theorem polyFieldDeg_exRadField_zero :
    polyFieldDeg (specializeParam exRadField ![0]) = 0 := by
  rw [polyFieldDeg_def, finset_univ_fin_one, Finset.sup_singleton, specializeParam_exRadField_zero]
  simp

/-- For `λ ≠ 0`, `exRadField` has state degree `2`. -/
theorem polyFieldDeg_exRadField_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    polyFieldDeg (specializeParam exRadField ![lam]) = 2 := by
  rw [polyFieldDeg_def, finset_univ_fin_one, Finset.sup_singleton, specializeParam_exRadField_zero]
  have hhom :
      (MvPolynomial.C lam * MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ).IsHomogeneous 2 :=
    isHomogeneous_C_mul_X_pow lam 0 2
  refine hhom.totalDegree ?_
  intro h0
  have hev := congr_arg (MvPolynomial.eval ![1]) h0
  have hev' : lam = 0 := by simpa using hev
  exact hlam hev'

private lemma homogTerm_exRadField (lam : ℝ) :
    homogTerm (specializeParam exRadField ![lam]) 2 = specializeParam exRadField ![lam] := by
  ext1 i
  rw [homogTerm_apply]
  fin_cases i
  dsimp only
  change (MvPolynomial.homogeneousComponent 2) (specializeParam exRadField ![lam] (0 : Fin 1)) =
      specializeParam exRadField ![lam] (0 : Fin 1)
  rw [specializeParam_exRadField_zero]
  exact MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow lam 0 2)

/-- For every `λ ∈ ℝ`, `(1)` and `(-1)` are the exact equilibria at infinity of `exRadField`
(`BlowupLandscapesarxiv.tex:725-726`). -/
theorem isEquilibriumAtInf_exRadField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    IsEquilibriumAtInf (specializeParam exRadField ![lam]) 2 z ↔
      z = WithLp.toLp 2 ![1] ∨ z = WithLp.toLp 2 ![-1] := by
  rw [isEquilibriumAtInf_iff, norm_eq_one_fin1_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hz
    refine ⟨hz, ?_⟩
    rw [infTangentialField_apply, homogTerm_exRadField, ODE.sphereProject_apply]
    rcases hz with rfl | rfl <;>
    · ext i; fin_cases i
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
      simp [evalPolyField_apply, specializeParam_exRadField_zero]

/-- Radial eigenvalues `μ_⊥(1, 0) = -λ` and `μ_⊥(-1, 0) = λ` (`BlowupLandscapesarxiv.tex:726`). -/
theorem radialEigenvalue_exRadField (lam : ℝ) :
    radialEigenvalue (specializeParam exRadField ![lam]) 2 (WithLp.toLp 2 ![1]) = -lam ∧
      radialEigenvalue (specializeParam exRadField ![lam]) 2 (WithLp.toLp 2 ![-1]) = lam := by
  constructor <;>
  · rw [radialEigenvalue_apply, homogTerm_exRadField, PiLp.inner_apply, Fin.sum_univ_one]
    simp [evalPolyField_apply, specializeParam_exRadField_zero]

/-- The radial discriminant locus of `exRadField` is `X_R = {0}`
(`BlowupLandscapesarxiv.tex:727`). -/
theorem radDiscriminant_exRadField :
    radDiscriminant exRadField 2 = {lam | lam 0 = 0} := by
  ext lam
  rw [mem_radDiscriminant_iff, Set.mem_ofPred_eq]
  have hlam_eq : lam = ![lam 0] := by ext i; fin_cases i; rfl
  constructor
  · rintro ⟨z, hz, hμ⟩
    rw [hlam_eq] at hz hμ
    rcases (isEquilibriumAtInf_exRadField (lam 0) z).mp hz with rfl | rfl
    · rw [(radialEigenvalue_exRadField (lam 0)).1] at hμ; linarith
    · rw [(radialEigenvalue_exRadField (lam 0)).2] at hμ; exact hμ
  · intro h0
    refine ⟨WithLp.toLp 2 ![1], ?_, ?_⟩
    · rw [hlam_eq, isEquilibriumAtInf_exRadField]; left; rfl
    · rw [hlam_eq, (radialEigenvalue_exRadField (lam 0)).1, h0, neg_zero]

/-- The positive discriminant locus of `exRadField` is empty (`BlowupLandscapesarxiv.tex:789`). -/
theorem posDiscriminant_exRadField :
    posDiscriminant exRadField 2 = ∅ := by
  ext lam
  simp only [mem_posDiscriminant_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro z hz i hzi
  fin_cases i
  have hlam_eq : lam = ![lam 0] := by ext j; fin_cases j; rfl
  rw [hlam_eq] at hz
  rcases (isEquilibriumAtInf_exRadField (lam 0) z).mp hz with rfl | rfl <;>
    simp at hzi

/-- For `λ > 0`, `exRadField` admits positive-orthant finite-time blow-up via
`x(t) = (λ (1 - t))⁻¹` on `[0, 1)` (`BlowupLandscapesarxiv.tex:727-728`). -/
theorem systemHasPositiveOrthantBlowup_exRadField {lam : ℝ} (hlam : 0 < lam) :
    SystemHasPositiveOrthantBlowup (specializeParam exRadField ![lam]) := by
  rw [systemHasPositiveOrthantBlowup_iff]
  refine ⟨WithLp.toLp 2 ![lam⁻¹], ?_⟩
  rw [hasPositiveOrthantBlowup_iff]
  have hx0_pos : WithLp.toLp 2 ![lam⁻¹] ∈ PositiveOrthant 1 := by
    rw [mem_positiveOrthant_iff]
    intro i; fin_cases i; simp [inv_pos.mpr hlam]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (lam * (1 - t))⁻¹ • WithLp.toLp 2 ![1]
  have hunit : ‖(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  refine ⟨hx0_pos, 1, zero_lt_one, x, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i; simp [x]
  · rw [isSolutionOn_iff]
    intro t ht
    have hpos : 0 < lam * (1 - t) := mul_pos hlam (sub_pos.mpr ht.2)
    have hder : HasDerivAt (fun s : ℝ ↦ (lam * (1 - s))⁻¹) (lam * (lam * (1 - t))⁻¹ ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ lam * (1 - s)) (-lam) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul lam
      convert hlin.inv hpos.ne' using 1
      field_simp [hpos.ne']
    have hvec : HasDerivAt x ((lam * (lam * (1 - t))⁻¹ ^ 2) • WithLp.toLp 2 ![1]) t :=
      hder.smul_const _
    have hval : evalPolyField (specializeParam exRadField ![lam]) (x t) =
        (lam * (lam * (1 - t))⁻¹ ^ 2) • WithLp.toLp 2 ![1] := by
      ext i; fin_cases i
      simp [x, evalPolyField_apply, specializeParam_exRadField_zero]
    rw [hval]
    exact hvec.hasDerivWithinAt
  · intro t ht
    rw [mem_positiveOrthant_iff]
    intro i
    fin_cases i
    simp [x, sub_pos.mpr ht.2, hlam]
  · have hpos_tend : Tendsto (fun t : ℝ ↦ lam * (1 - t)) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).const_mul lam
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hlam (sub_pos.mpr ht)
    have hinv : Tendsto (fun t : ℝ ↦ (lam * (1 - t))⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hpos_tend
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    have hpos : 0 < (lam * (1 - t))⁻¹ := inv_pos.mpr (mul_pos hlam (sub_pos.mpr ht))
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hunit, mul_one]

/-- For every `λ ≠ 0`, `exRadField` has a finite-time blow-up trajectory
(`BlowupLandscapesarxiv.tex:727`). -/
theorem systemHasBlowup_exRadField {lam : ℝ} (hlam : lam ≠ 0) :
    SystemHasBlowup (specializeParam exRadField ![lam]) := by
  rw [systemHasBlowup_iff]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (lam * (1 - t))⁻¹ • WithLp.toLp 2 ![1]
  have hx0 : x 0 = WithLp.toLp 2 ![lam⁻¹] := by
    ext i; fin_cases i; simp [x]
  have hunit : ‖(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  refine ⟨WithLp.toLp 2 ![lam⁻¹], ?_⟩
  rw [← hx0]
  refine hasFiniteTimeBlowup_of_Ico (a := 0) (b := 1) zero_lt_one (x := x) ?_ ?_
  · rw [isSolutionOn_iff]
    intro t ht
    have hne : lam * (1 - t) ≠ 0 := mul_ne_zero hlam (sub_ne_zero.mpr ht.2.ne')
    have hder : HasDerivAt (fun s : ℝ ↦ (lam * (1 - s))⁻¹) (lam * (lam * (1 - t))⁻¹ ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ lam * (1 - s)) (-lam) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul lam
      convert hlin.inv hne using 1
      field_simp [hne]
    have hvec : HasDerivAt x ((lam * (lam * (1 - t))⁻¹ ^ 2) • WithLp.toLp 2 ![1]) t :=
      hder.smul_const _
    have hval : evalPolyField (specializeParam exRadField ![lam]) (x t) =
        (lam * (lam * (1 - t))⁻¹ ^ 2) • WithLp.toLp 2 ![1] := by
      ext i; fin_cases i
      simp [x, evalPolyField_apply, specializeParam_exRadField_zero]
    rw [hval]
    exact hvec.hasDerivWithinAt
  · have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    have hinv : Tendsto (fun t : ℝ ↦ |lam|⁻¹ * (1 - t)⁻¹) (𝓝[<] 1) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (inv_pos.mpr (abs_pos.mpr hlam))
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, hunit, mul_one, abs_inv, abs_mul,
      abs_of_pos (sub_pos.mpr ht), mul_inv]

/-- For `λ ≤ 0`, `exRadField` has no positive-orthant finite-time blow-up
(`BlowupLandscapesarxiv.tex:728`). -/
theorem not_systemHasPositiveOrthantBlowup_exRadField {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ SystemHasPositiveOrthantBlowup (specializeParam exRadField ![lam]) := by
  rw [systemHasPositiveOrthantBlowup_iff]
  rintro ⟨x₀, hx⟩
  rw [hasPositiveOrthantBlowup_iff] at hx
  rcases hx with ⟨_, tStar, htStar, x, _, hsol, hpos, hblow⟩
  let φ : ℝ → ℝ := fun t ↦ (x t) 0
  have hsol_φ : ∀ t ∈ Ico 0 tStar, HasDerivWithinAt φ (lam * φ t ^ 2) (Ico 0 tStar) t := by
    intro t ht
    have hproj := (coordCLM (0 : Fin 1)).hasFDerivAt.comp_hasDerivWithinAt t
      (((isSolutionOn_iff _ _ _).mp hsol) t ht)
    have hval : (evalPolyField (specializeParam exRadField ![lam]) (x t)) 0 = lam * φ t ^ 2 := by
      simp [φ, evalPolyField_apply, specializeParam_exRadField_zero]
    exact hproj.congr_deriv (by rw [coordCLM_apply, hval])
  have hle_init : ∀ t ∈ Ico 0 tStar, φ t ≤ φ 0 := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 tStar := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
      ((hsol_φ s (hsub hs)).mono hsub).continuousWithinAt
    have hanti : AntitoneOn φ (Icc 0 t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont
      · intro s hs
        have hsIoo : s ∈ Ioo 0 t := by simpa only [interior_Icc, Set.mem_Ioo] using hs
        exact (hsol_φ s (hsub (Ioo_subset_Icc_self hsIoo))).mono
          (by simpa only [interior_Icc] using Ioo_subset_Icc_self.trans hsub)
      · intro s _
        exact mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _)
    exact hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hbdd : ∀ t ∈ Ico 0 tStar, ‖x t‖ ≤ φ 0 := by
    intro t ht
    have hpt : 0 < φ t := (mem_positiveOrthant_iff.mp (hpos t ht)) 0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have hnorm : √(φ t ^ 2) = φ t := Real.sqrt_sq hpt.le
    simpa [φ, hnorm] using hle_init t ht
  have hbig := hblow.eventually (eventually_ge_atTop (φ 0 + 1))
  obtain ⟨t, htIoo, htbig⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT htStar) hbig).exists
  have hle := hbdd t ⟨htIoo.1.le, htIoo.2⟩
  linarith

/-- At `λ = 0`, `exRadField` has no finite-time blow-up (`BlowupLandscapesarxiv.tex:727`). -/
theorem not_systemHasBlowup_exRadField_zero :
    ¬ SystemHasBlowup (specializeParam exRadField ![0]) :=
  no_blowup_of_polyFieldDeg_le_one (by rw [polyFieldDeg_exRadField_zero]; norm_num)

end ExRad

/-! ### Example `ex:stab` and Stability-Discriminant Coefficient Counterexamples -/

section ExStab

/-- Parameterized 3D linear system `ẋ₁ = x₁`, `ẋ₂ = λ x₂ - x₃`, `ẋ₃ = x₂ + λ x₃` (`ex:stab`,
`BlowupLandscapesarxiv.tex:741`). -/
noncomputable def exStabField : ParamPolyField 3 1 :=
  ![MvPolynomial.X (Sum.inl 0),
    MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inl 2),
    MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 2)]

theorem exStabField_def :
    exStabField =
      ![MvPolynomial.X (Sum.inl 0),
        MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inl 2),
        MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 2)] :=
  (rfl)

private lemma specializeParam_exStabField_zero (lam : ℝ) :
    specializeParam exStabField ![lam] 0 = MvPolynomial.X 0 := by
  rw [specializeParam_apply, exStabField_def]; simp

private lemma specializeParam_exStabField_one (lam : ℝ) :
    specializeParam exStabField ![lam] 1 =
      MvPolynomial.C lam * MvPolynomial.X 1 - MvPolynomial.X 2 := by
  rw [specializeParam_apply, exStabField_def]; simp [MvPolynomial.eval₂_sub]

private lemma specializeParam_exStabField_two (lam : ℝ) :
    specializeParam exStabField ![lam] 2 =
      MvPolynomial.X 1 + MvPolynomial.C lam * MvPolynomial.X 2 := by
  rw [specializeParam_apply, exStabField_def]; simp

/-- The state degree of `exStabField` is `1` for every parameter `λ ∈ ℝ`. -/
theorem polyFieldDeg_exStabField (lam : ℝ) :
    polyFieldDeg (specializeParam exStabField ![lam]) = 1 := by
  have hd0 : (specializeParam exStabField ![lam] 0).totalDegree = 1 := by
    rw [specializeParam_exStabField_zero, MvPolynomial.totalDegree_X]
  have hd1 : (specializeParam exStabField ![lam] 1).totalDegree ≤ 1 := by
    rw [specializeParam_exStabField_one, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
    · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
  have hd2 : (specializeParam exStabField ![lam] 2).totalDegree ≤ 1 := by
    rw [specializeParam_exStabField_two]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  rw [polyFieldDeg_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ by
    fin_cases i <;> [exact hd0.le; exact hd1; exact hd2]) ?_
  calc
    1 = (specializeParam exStabField ![lam] 0).totalDegree := hd0.symm
    _ ≤ Finset.univ.sup fun i ↦ (specializeParam exStabField ![lam] i).totalDegree :=
        Finset.le_sup (f := fun i ↦ (specializeParam exStabField ![lam] i).totalDegree)
          (Finset.mem_univ (0 : Fin 3))

/-- `exStabField` is homogeneous of degree `1`, so `f₁ = f`. -/
theorem homogTerm_exStabField (lam : ℝ) :
    homogTerm (specializeParam exStabField ![lam]) 1 = specializeParam exStabField ![lam] := by
  ext1 i
  rw [homogTerm_apply]
  fin_cases i <;> dsimp only
  · change (MvPolynomial.homogeneousComponent 1) (specializeParam exStabField ![lam] (0 : Fin 3)) =
        specializeParam exStabField ![lam] (0 : Fin 3)
    rw [specializeParam_exStabField_zero]
    exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3))
  · change (MvPolynomial.homogeneousComponent 1) (specializeParam exStabField ![lam] (1 : Fin 3)) =
        specializeParam exStabField ![lam] (1 : Fin 3)
    rw [specializeParam_exStabField_one]
    exact MvPolynomial.homogeneousComponent_eq_self
      (((MvPolynomial.isHomogeneous_C (Fin 3) lam).mul
        (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3))).sub
          (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)))
  · change (MvPolynomial.homogeneousComponent 1) (specializeParam exStabField ![lam] (2 : Fin 3)) =
        specializeParam exStabField ![lam] (2 : Fin 3)
    rw [specializeParam_exStabField_two]
    exact MvPolynomial.homogeneousComponent_eq_self
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).add
        ((MvPolynomial.isHomogeneous_C (Fin 3) lam).mul
          (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3))))

private lemma eval_homogTerm_exStabField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    evalPolyField (homogTerm (specializeParam exStabField ![lam]) 1) z =
      WithLp.toLp 2 ![z 0, lam * z 1 - z 2, z 1 + lam * z 2] := by
  rw [homogTerm_exStabField]
  ext i
  fin_cases i
  · simp [evalPolyField_apply, specializeParam_exStabField_zero]
  · simp [evalPolyField_apply, specializeParam_exStabField_one]
  · simp [evalPolyField_apply, specializeParam_exStabField_two]

/-- Exact formula for `g̃(z, λ)` on `exStabField` (`BlowupLandscapesarxiv.tex:745-754`). -/
theorem infTangentialField_exStabField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    let r := z 0 ^ 2 + lam * (z 1 ^ 2 + z 2 ^ 2)
    infTangentialField (specializeParam exStabField ![lam]) 1 z =
      WithLp.toLp 2 ![z 0 * (1 - r), lam * z 1 - z 2 - r * z 1, z 1 + lam * z 2 - r * z 2] := by
  intro r
  rw [infTangentialField_apply, eval_homogTerm_exStabField, ODE.sphereProject_apply]
  have hinner : ⟪z, WithLp.toLp 2 ![z 0, lam * z 1 - z 2, z 1 + lam * z 2]⟫ = r := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [r]
    ring
  rw [hinner]
  ext i
  fin_cases i
  · simp; ring
  · simp
  · simp

/-- The points `(±1, 0, 0)` are the exact equilibria at infinity of `exStabField` for all `λ ∈ ℝ`
(`BlowupLandscapesarxiv.tex:764`). -/
theorem isEquilibriumAtInf_exStabField_iff (lam : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    IsEquilibriumAtInf (specializeParam exStabField ![lam]) 1 z ↔
      z = WithLp.toLp 2 ![1, 0, 0] ∨ z = WithLp.toLp 2 ![-1, 0, 0] := by
  rw [isEquilibriumAtInf_iff, norm_eq_one_fin3_iff, infTangentialField_exStabField]
  constructor
  · rintro ⟨hnorm, h0⟩
    have h1 : lam * z 1 - z 2 - (z 0 ^ 2 + lam * (z 1 ^ 2 + z 2 ^ 2)) * z 1 = 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
      simpa using this
    have h2 : z 1 + lam * z 2 - (z 0 ^ 2 + lam * (z 1 ^ 2 + z 2 ^ 2)) * z 2 = 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
      simpa using this
    have hsum_sq : z 1 ^ 2 + z 2 ^ 2 = 0 := by
      linear_combination z 1 * h2 - z 2 * h1
    have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
    have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
    have hz0 : z 0 ^ 2 = 1 := by linarith [hz1, hz2]
    rcases sq_eq_one_iff.mp hz0 with hz | hz
    · left; ext i; fin_cases i <;> simp [hz, hz1, hz2]
    · right; ext i; fin_cases i <;> simp [hz, hz1, hz2]
  · rintro (rfl | rfl) <;>
    · refine ⟨by norm_num, ?_⟩
      ext i; fin_cases i <;> simp

private lemma hasFDerivAt_infTangentialField_exStabField (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    let r := z 0 ^ 2 + lam * (z 1 ^ 2 + z 2 ^ 2)
    let c0 := coordCLM (0 : Fin 3)
    let c1 := coordCLM (1 : Fin 3)
    let c2 := coordCLM (2 : Fin 3)
    let L0 := (1 - r - 2 * z 0 ^ 2) • c0 + (-2 * lam * z 0 * z 1) • c1 +
      (-2 * lam * z 0 * z 2) • c2
    let L1 := (-2 * z 0 * z 1) • c0 + (lam - r - 2 * lam * z 1 ^ 2) • c1 +
      (-1 - 2 * lam * z 1 * z 2) • c2
    let L2 := (-2 * z 0 * z 2) • c0 + (1 - 2 * lam * z 1 * z 2) • c1 +
      (lam - r - 2 * lam * z 2 ^ 2) • c2
    HasFDerivAt (infTangentialField (specializeParam exStabField ![lam]) 1)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L0, L1, L2])) z := by
  intro r c0 c1 c2 L0 L1 L2
  have hfn : infTangentialField (specializeParam exStabField ![lam]) 1 =
      fun x ↦ WithLp.toLp 2 ![
        x 0 * (1 - (x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2))),
        lam * x 1 - x 2 - (x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2)) * x 1,
        x 1 + lam * x 2 - (x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2)) * x 2] := by
    ext x; rw [infTangentialField_exStabField]
  rw [hfn]
  have hc0 := hasFDerivAt_coord (0 : Fin 3) z
  have hc1 := hasFDerivAt_coord (1 : Fin 3) z
  have hc2 := hasFDerivAt_coord (2 : Fin 3) z
  have hr : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2))
      ((2 * z 0) • c0 + (2 * lam * z 1) • c1 + (2 * lam * z 2) • c2) z := by
    have h0 := (hc0.pow 2).add (((hc1.pow 2).add (hc2.pow 2)).const_mul lam)
    refine h0.congr_fderiv ?_
    ext v
    simp [c0, c1, c2, coordCLM_apply]
    ring
  have hd0 : HasFDerivAt
      (fun x ↦ x 0 * (1 - (x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2)))) L0 z := by
    refine (hc0.mul ((hasFDerivAt_const (1 : ℝ) z).sub hr)).congr_fderiv ?_
    ext v
    simp [L0, r, c0, c1, c2, coordCLM_apply]
    ring
  have hd1 : HasFDerivAt
      (fun x ↦ lam * x 1 - x 2 - (x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2)) * x 1) L1 z := by
    refine ((((hc1.const_mul lam).sub hc2).sub (hr.mul hc1))).congr_fderiv ?_
    ext v
    simp [L1, r, c0, c1, c2, coordCLM_apply]
    ring
  have hd2 : HasFDerivAt
      (fun x ↦ x 1 + lam * x 2 - (x 0 ^ 2 + lam * (x 1 ^ 2 + x 2 ^ 2)) * x 2) L2 z := by
    refine (((hc1.add (hc2.const_mul lam)).sub (hr.mul hc2))).congr_fderiv ?_
    ext v
    simp [L2, r, c0, c1, c2, coordCLM_apply]
    ring
  refine hasFDerivAt_toLp (φ' := ![L0, L1, L2]) fun i ↦ ?_
  fin_cases i
  · simpa using hd0
  · simpa using hd1
  · simpa using hd2

/-- Exact Jacobian matrix of `g̃(z, λ)` on `exStabField` (`BlowupLandscapesarxiv.tex:757-763`). -/
theorem jacobian_exStabField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    let r := z 0 ^ 2 + lam * (z 1 ^ 2 + z 2 ^ 2)
    (Matrix.of fun i j : Fin 3 ↦
      (fderiv ℝ (infTangentialField (specializeParam exStabField ![lam]) 1) z
        (EuclideanSpace.single j 1)) i) =
      ![![1 - r - 2 * z 0 ^ 2, -2 * lam * z 0 * z 1, -2 * lam * z 0 * z 2],
        ![-2 * z 0 * z 1, lam - r - 2 * lam * z 1 ^ 2, -1 - 2 * lam * z 1 * z 2],
        ![-2 * z 0 * z 2, 1 - 2 * lam * z 1 * z 2, lam - r - 2 * lam * z 2 ^ 2]] := by
  intro r
  rw [(hasFDerivAt_infTangentialField_exStabField lam z).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [r, coordCLM_single]

private lemma jacobian_exStabField_static (lam : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (Matrix.of fun i j : Fin 3 ↦
      (fderiv ℝ (infTangentialField (specializeParam exStabField ![lam]) 1)
        (WithLp.toLp 2 ![s, 0, 0]) (EuclideanSpace.single j 1)) i) =
      ![![-2, 0, 0], ![0, lam - 1, -1], ![0, 1, lam - 1]] := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [jacobian_exStabField]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs2]

/-- Exact characteristic polynomial `(X + 2) ((X - (λ - 1))² + 1)` at `(±1, 0, 0)`
(`BlowupLandscapesarxiv.tex:764`). -/
theorem charpoly_exStabField_static (lam : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (fderiv ℝ (infTangentialField (specializeParam exStabField ![lam]) 1)
      (WithLp.toLp 2 ![s, 0, 0]) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      (Polynomial.X + Polynomial.C 2) *
        ((Polynomial.X - Polynomial.C (lam - 1)) ^ 2 + 1) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-2, 0, 0], ![0, lam - 1, -1], ![0, 1, lam - 1]]
  have hJ : (Matrix.of fun i j : Fin 3 ↦
      (fderiv ℝ (infTangentialField (specializeParam exStabField ![lam]) 1)
        (WithLp.toLp 2 ![s, 0, 0]) (EuclideanSpace.single j 1)) i) = M :=
    jacobian_exStabField_static lam hs
  rw [charpoly_fderiv_eq_matrix_charpoly, hJ]
  change (Matrix.charmatrix M).det = _
  rw [Matrix.det_fin_three]
  simp [M]
  ring

/-- Eigenvalues at `(±1, 0, 0)` are `-2` and `λ - 1 ± i` (`BlowupLandscapesarxiv.tex:764`). -/
theorem eigenvalues_exStabField_static_iff (lam : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (μ : ℂ) :
    Polynomial.aeval μ
      (fderiv ℝ (infTangentialField (specializeParam exStabField ![lam]) 1)
        (WithLp.toLp 2 ![s, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly = 0 ↔
      μ = -2 ∨ μ = ⟨lam - 1, 1⟩ ∨ μ = ⟨lam - 1, -1⟩ := by
  rw [charpoly_exStabField_static lam hs]
  have hfac : ((μ - ((lam : ℂ) - 1)) ^ 2 + 1) =
      (μ - ⟨lam - 1, 1⟩) * (μ - ⟨lam - 1, -1⟩) := by
    apply Complex.ext
    · simp [sq, Complex.mul_re]; ring
    · simp [sq, Complex.mul_im]; ring
  simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
    Polynomial.aeval_C, Complex.coe_algebraMap]
  push_cast
  rw [hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, sub_eq_zero]

/-- `exStabField` has empty algebraic discriminant locus `X_A = ∅`
(`BlowupLandscapesarxiv.tex:765`). -/
theorem algDiscriminant_exStabField :
    algDiscriminant exStabField 1 = ∅ := by
  ext lam
  rw [mem_algDiscriminant_iff, mem_empty_iff_false, iff_false]
  rintro ⟨z, hz, hdet⟩
  have hlam : lam = ![lam 0] := by ext i; fin_cases i; rfl
  rw [hlam] at hz hdet
  rcases (isEquilibriumAtInf_exStabField_iff (lam 0) z).mp hz with rfl | rfl
  · have hμ0 := aeval_zero_charpoly_of_det_eq_zero hdet
    rcases (eigenvalues_exStabField_static_iff (lam 0) (Or.inl rfl) 0).mp hμ0 with h | h | h
    · exact absurd (congr_arg Complex.re h) (by norm_num)
    · exact absurd (congr_arg Complex.im h) (by norm_num)
    · exact absurd (congr_arg Complex.im h) (by norm_num)
  · have hμ0 := aeval_zero_charpoly_of_det_eq_zero hdet
    rcases (eigenvalues_exStabField_static_iff (lam 0) (Or.inr rfl) 0).mp hμ0 with h | h | h
    · exact absurd (congr_arg Complex.re h) (by norm_num)
    · exact absurd (congr_arg Complex.im h) (by norm_num)
    · exact absurd (congr_arg Complex.im h) (by norm_num)

/-- `exStabField` has stability discriminant locus `X_S = {1}` (`BlowupLandscapesarxiv.tex:765`). -/
theorem stabDiscriminant_exStabField :
    stabDiscriminant exStabField 1 = {lam | lam 0 = 1} := by
  ext lam
  rw [mem_stabDiscriminant_iff, Set.mem_ofPred_eq]
  have hlam : lam = ![lam 0] := by ext i; fin_cases i; rfl
  constructor
  · rintro ⟨z, hz, μ, hμ, hre⟩
    rw [hlam] at hz hμ
    rcases (isEquilibriumAtInf_exStabField_iff (lam 0) z).mp hz with rfl | rfl <;>
    · rcases (eigenvalues_exStabField_static_iff (lam 0)
        (by first | exact Or.inl rfl | exact Or.inr rfl) μ).mp hμ with h | h | h
      · exfalso; rw [h] at hre; norm_num at hre
      · have hre' := congr_arg Complex.re h; simp [hre] at hre'; linarith
      · have hre' := congr_arg Complex.re h; simp [hre] at hre'; linarith
  · intro h1
    refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, Complex.I, ?_, Complex.I_re⟩
    · rw [hlam, isEquilibriumAtInf_exStabField_iff]; left; rfl
    · rw [hlam, h1, eigenvalues_exStabField_static_iff 1 (Or.inl rfl)]
      right; left; apply Complex.ext <;> simp

/-- `exStabField` never blows up in finite time for any `λ ∈ ℝ`
(`BlowupLandscapesarxiv.tex:740`). -/
theorem not_systemHasBlowup_exStabField (lam : ℝ) :
    ¬ SystemHasBlowup (specializeParam exStabField ![lam]) :=
  no_blowup_of_polyFieldDeg_eq_one (polyFieldDeg_exStabField lam)

/-- `x(t) = (e^t, 0, 0)` is an explicit grow-up trajectory of `exStabField` for every `λ ∈ ℝ`
(`BlowupLandscapesarxiv.tex:741`). -/
theorem hasGrowUp_exStabField (lam : ℝ) :
    HasGrowUp (specializeParam exStabField ![lam]) 0
      (fun t ↦ Real.exp t • WithLp.toLp 2 ![1, 0, 0]) := by
  rw [hasGrowUp_iff, isSolutionOn_iff]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have hvec : HasDerivAt (fun s ↦ Real.exp s • WithLp.toLp 2 ![(1 : ℝ), 0, 0])
        (Real.exp t • WithLp.toLp 2 ![1, 0, 0]) t :=
      (Real.hasDerivAt_exp t).smul_const _
    have hval : evalPolyField (specializeParam exStabField ![lam])
        (Real.exp t • WithLp.toLp 2 ![1, 0, 0]) =
        Real.exp t • WithLp.toLp 2 ![1, 0, 0] := by
      ext i; fin_cases i <;>
        simp [evalPolyField_apply, specializeParam_exStabField_zero,
          specializeParam_exStabField_one, specializeParam_exStabField_two]
    rw [hval]
    exact hvec.hasDerivWithinAt
  · have heq : (fun t ↦ ‖Real.exp t • WithLp.toLp 2 ![(1 : ℝ), 0, 0]‖) = Real.exp := by
      ext t
      have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        rw [norm_eq_one_fin3_iff]; norm_num
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, h1, mul_one]
    rw [heq]
    exact Real.tendsto_exp_atTop

/-- **Counterexample (necessity fails)**: at `λ = 1 ∈ X_S`, every coefficient `c_i`
(`0 ≤ i ≤ 3`) of `charpoly(J_z g̃(z))` is nonzero at every equilibrium at infinity. -/
theorem erratum_stab_coeff_not_necessary :
    let lam : Fin 1 → ℝ := ![1]
    lam ∈ stabDiscriminant exStabField 1 ∧
      ∀ z, IsEquilibriumAtInf (specializeParam exStabField lam) 1 z →
        ∀ i ≤ 3,
          (fderiv ℝ (infTangentialField (specializeParam exStabField lam) 1) z :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly.coeff i ≠ 0 := by
  intro lam
  refine ⟨?_, ?_⟩
  · rw [stabDiscriminant_exStabField, Set.mem_ofPred_eq]
    rfl
  · intro z hz i hi
    have hlam : lam = ![lam 0] := by ext j; fin_cases j; rfl
    rcases (isEquilibriumAtInf_exStabField_iff 1 z).mp hz with rfl | rfl
    · have hcp := charpoly_exStabField_static (lam 0) (Or.inl rfl)
      have hcp' : (fderiv ℝ (infTangentialField (specializeParam exStabField lam) 1)
          (WithLp.toLp 2 ![1, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
          Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 2 := by
        rw [hlam, hcp]
        simp only [lam, Matrix.cons_val_zero, sub_self, Polynomial.C_0, sub_zero]
        ring
      rw [hcp']
      interval_cases i <;>
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    · have hcp := charpoly_exStabField_static (lam 0) (Or.inr rfl)
      have hcp' : (fderiv ℝ (infTangentialField (specializeParam exStabField lam) 1)
          (WithLp.toLp 2 ![-1, 0, 0]) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
          Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 2 := by
        rw [hlam, hcp]
        simp only [lam, Matrix.cons_val_zero, sub_self, Polynomial.C_0, sub_zero]
        ring
      rw [hcp']
      interval_cases i <;>
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

/-- **Counterexample (sufficiency fails)**: at `λ = 2`, the equilibrium `z = (1, 0, 0)`
has characteristic polynomial `X³ - 2 X + 4` with vanishing `X²` coefficient `c₂ = 0`, yet
`λ = 2 ∉ X_S`. -/
theorem erratum_stab_coeff_not_sufficient :
    let lam : Fin 1 → ℝ := ![2]
    let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    IsEquilibriumAtInf (specializeParam exStabField lam) 1 z ∧
      (fderiv ℝ (infTangentialField (specializeParam exStabField lam) 1) z :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly.coeff 2 = 0 ∧
      lam ∉ stabDiscriminant exStabField 1 := by
  intro lam z
  refine ⟨?_, ?_, ?_⟩
  · rw [isEquilibriumAtInf_exStabField_iff]; left; rfl
  · have hcp := charpoly_exStabField_static 2 (Or.inl rfl)
    have hcp' : (fderiv ℝ (infTangentialField (specializeParam exStabField lam) 1) z :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
        Polynomial.X ^ 3 - Polynomial.C 2 * Polynomial.X + Polynomial.C 4 := by
      rw [hcp]
      norm_num
      simp only [map_ofNat]
      ring
    rw [hcp']
    simp [Polynomial.coeff_X_pow]
  · rw [stabDiscriminant_exStabField, Set.mem_ofPred_eq]
    norm_num [lam]

end ExStab

end Papers.arxiv_2607_14269
