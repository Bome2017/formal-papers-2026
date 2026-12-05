module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Das, Nabadwip Sarkar, "Directional
   Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces",
   arXiv:2610.20849, https://arxiv.org/abs/2610.20849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20849.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Arg

/-!
# Slice Reduction and Lifting for Scalar-Profile Strongly Starlike Mappings

Formalizes Remark `pra6` and Section 3 (`pra8`–`pra20`) from Das and Sarkar (*Directional
Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces*,
`arXiv:2610.20849`).

## Main declarations

- `Papers.arxiv_2610_20849.IsScalarProfileMap.ringInverse_fderiv_profile_mul_id` and
  `Papers.arxiv_2610_20849.isScalarProfileStronglyStarlike_complex_iff`: radial Fréchet inverse
  formula and specialization to the classical one-variable class $\mathcal{S}^*_\alpha$ when
  $X = \mathbb{C}$ (Remark `pra6`).
- `Papers.arxiv_2610_20849.IsScalarProfileMap.iteratedFDeriv_zero_eq`: Fréchet-to-profile
  derivative identity at the origin (Proposition `pra8`).
- `Papers.arxiv_2610_20849.IsScalarProfileMap.slice_inverse_eq`: slice logarithmic derivative
  formula (Lemma `pra10`).
- `Papers.arxiv_2610_20849.IsScalarProfileStronglyStarlike.isStronglyStarlikeOfOrder_slice`,
  `Papers.arxiv_2610_20849.IsScalarProfileMap.directionalCoeff_eq_slice_taylorCoeff`,
  `Papers.arxiv_2610_20849.IsScalarProfileStronglyStarlike.directionalCoeff_eq_slice_taylorCoeff`,
  and
  `Papers.arxiv_2610_20849.IsScalarProfileStronglyStarlike.mvPolynomial_eval_directionalCoeff_eq`:
  slice reduction theorem and polynomial coefficient transfer (Theorem `pra12`, Corollary `pra16`).
- `Papers.arxiv_2610_20849.liftedMapping_isScalarProfileStronglyStarlike`,
  `Papers.arxiv_2610_20849.liftedMapping_ringInverse_eq`,
  `Papers.arxiv_2610_20849.liftedMapping_directionalCoeff_eq`, and
  `Papers.arxiv_2610_20849.liftedMapping_sliceFunction_eqOn`: lifting of one-variable
  functions via Sherman–Morrison inversion (Proposition `pra18`).
- `Papers.arxiv_2610_20849.mvPolynomial_eval_range_eq` and
  `Papers.arxiv_2610_20849.sSup_mvPolynomial_eval_directionalCoeff_eq`: equality of polynomial
  coefficient extremal problems between $\mathcal{S}^*_\alpha(\mathbb{B})$ and
  $\mathcal{S}^*_\alpha$ (Corollary `pra19`, Remark `pra20`).
-/

public section

namespace Papers.arxiv_2610_20849

open Complex Metric Set PaperLib
open scoped ContDiff Topology

section PrivateHelpers

private lemma smul_mem_ball_of_mem_sphere {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    ξ • x₀ ∈ Metric.ball (0 : X) 1 := by
  rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hx₀, mul_one]
  exact mem_ball_zero_iff.mp hξ

private lemma abs_arg_inv_eq {w : ℂ} : |Complex.arg w⁻¹| = |Complex.arg w| := by
  rw [Complex.arg_inv]
  split_ifs with h <;> simp [h]

private lemma normingState_apply_sphere {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) : T x₀ = 1 := by
  have h := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2
  rw [mem_sphere_zero_iff_norm.mp hx₀] at h
  simpa using h

private lemma normingState_complex_eval {z : ℂ} (hz0 : z ≠ 0) {T : StrongDual ℂ ℂ}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ ℂ z) (v : ℂ) :
    T v = v * ((‖z‖ : ℂ) / z) := by
  have hTz : T z = (‖z‖ : ℂ) := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2
  have hT1 : z * T 1 = (‖z‖ : ℂ) := by
    calc z * T 1 = T (z • (1 : ℂ)) := by rw [map_smul, smul_eq_mul]
      _ = T z := by simp
      _ = (‖z‖ : ℂ) := hTz
  have h1 : T 1 = (‖z‖ : ℂ) / z := eq_div_of_mul_eq hz0 (by simpa [mul_comm] using hT1)
  calc T v = T (v • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
    _ = v * T 1 := by rw [map_smul, smul_eq_mul]
    _ = v * ((‖z‖ : ℂ) / z) := by rw [h1]

private lemma isUnit_smul_id_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (c : ℂ) : IsUnit (c • ContinuousLinearMap.id ℂ X) ↔ c ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ hc
    subst hc
    rw [zero_smul] at hu
    have h1 : (1 : X →L[ℂ] X) = 0 := by
      calc (1 : X →L[ℂ] X) = u.inv * u.val := u.inv_val.symm
        _ = u.inv * 0 := by rw [hu]
        _ = 0 := mul_zero _
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv1 := congrArg (fun f : X →L[ℂ] X ↦ f v) h1
    simp only [one_apply_eq_self, zero_apply] at hv1
    exact hv hv1
  · intro hc
    refine ⟨⟨c • ContinuousLinearMap.id ℂ X, c⁻¹ • ContinuousLinearMap.id ℂ X, ?_, ?_⟩, rfl⟩
    · ext v; simp [smul_smul, hc]
    · ext v; simp [smul_smul, hc]

private lemma ringInverse_smul_id {c : ℂ} (hc : c ≠ 0) :
    Ring.inverse (c • ContinuousLinearMap.id ℂ ℂ) = c⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
  have hmul_r : (c • ContinuousLinearMap.id ℂ ℂ) * (c⁻¹ • ContinuousLinearMap.id ℂ ℂ) = 1 := by
    ext
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_apply,
      mul_apply_eq_comp, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, one_apply_eq_self]
    exact inv_mul_cancel₀ hc
  have hmul_l : (c⁻¹ • ContinuousLinearMap.id ℂ ℂ) * (c • ContinuousLinearMap.id ℂ ℂ) = 1 := by
    ext
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_apply,
      mul_apply_eq_comp, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, one_apply_eq_self]
    exact mul_inv_cancel₀ hc
  exact Ring.inverse_unit ⟨c • ContinuousLinearMap.id ℂ ℂ, c⁻¹ • ContinuousLinearMap.id ℂ ℂ,
    hmul_r, hmul_l⟩

private lemma complex_norming_ringInverse_eval {f : ℂ → ℂ} {z : ℂ} (hz0 : z ≠ 0)
    (hfz_ne : f z ≠ 0) (hdz : deriv f z ≠ 0) {T : StrongDual ℂ ℂ}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ ℂ z) :
    T ((Ring.inverse (fderiv ℂ f z)) (f z)) = (‖z‖ : ℂ) * (z * deriv f z / f z)⁻¹ := by
  have hfd : fderiv ℂ f z = deriv f z • ContinuousLinearMap.id ℂ ℂ := by
    ext; simp [fderiv_eq_smul_deriv]
  rw [hfd, ringInverse_smul_id hdz, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, normingState_complex_eval hz0 hT]
  field_simp [hz0, hfz_ne, hdz]

private lemma differentiableOn_sliceProfile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : X → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1)) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) :
    DifferentiableOn ℂ (fun ξ : ℂ ↦ g (ξ • x₀)) (Metric.ball (0 : ℂ) 1) := by
  intro ξ hξ
  have hg_at : DifferentiableAt ℂ g (ξ • x₀) :=
    hg.differentiableAt (isOpen_ball.mem_nhds (smul_mem_ball_of_mem_sphere hx₀ hξ))
  exact (hg_at.comp ξ (differentiableAt_id.smul_const x₀)).differentiableWithinAt

private lemma fderiv_scalarProfile_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x : X}
    (hx : x ∈ Metric.ball (0 : X) 1) :
    fderiv ℂ F x = g x • ContinuousLinearMap.id ℂ X + (fderiv ℂ g x).smulRight x := by
  have hg_at : DifferentiableAt ℂ g x :=
    hF.differentiableOn_profile.differentiableAt (isOpen_ball.mem_nhds hx)
  have hsmul : HasFDerivAt (fun y : X ↦ g y • y)
      (g x • ContinuousLinearMap.id ℂ X + (fderiv ℂ g x).smulRight x) x :=
    hg_at.hasFDerivAt.smul (hasFDerivAt_id x)
  have hev : F =ᶠ[𝓝 x] fun y ↦ g y • y :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hF.eqOn
  rw [hev.fderiv_eq, hsmul.fderiv]

private lemma sliceFunction_eq_mul_profile {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    sliceFunction F x₀ T ξ = ξ * g (ξ • x₀) := by
  rw [sliceFunction_apply, hF.eqOn (smul_mem_ball_of_mem_sphere hx₀ hξ), map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, normingState_apply_sphere hx₀ hT, mul_one, mul_comm]

private lemma deriv_sliceFunction_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    deriv (sliceFunction F x₀ T) ξ = g (ξ • x₀) + ξ * fderiv ℂ g (ξ • x₀) x₀ := by
  have hx_mem : ξ • x₀ ∈ Metric.ball (0 : X) 1 := smul_mem_ball_of_mem_sphere hx₀ hξ
  have hg_at : DifferentiableAt ℂ g (ξ • x₀) :=
    hF.differentiableOn_profile.differentiableAt (isOpen_ball.mem_nhds hx_mem)
  have hslice_g : HasDerivAt (fun t : ℂ ↦ g (t • x₀)) (fderiv ℂ g (ξ • x₀) x₀) ξ :=
    (hg_at.hasFDerivAt.comp_hasDerivAt ξ ((hasDerivAt_id ξ).smul_const x₀)).congr_deriv
      (by simp)
  have hmul : HasDerivAt (fun t : ℂ ↦ t * g (t • x₀))
      (1 * g (ξ • x₀) + ξ * fderiv ℂ g (ξ • x₀) x₀) ξ :=
    (hasDerivAt_id ξ).mul hslice_g
  have hev : sliceFunction F x₀ T =ᶠ[𝓝 ξ] fun t : ℂ ↦ t * g (t • x₀) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hξ) fun t ht ↦
      sliceFunction_eq_mul_profile hF hx₀ hT ht
  rw [hev.deriv_eq, hmul.deriv, one_mul]

private lemma iteratedDeriv_smul_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (n : ℕ) : ∀ (f : ℂ → ℂ) (x₀ : X) {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ f U →
    ∀ {z : ℂ}, z ∈ U → iteratedDeriv n (fun t : ℂ ↦ f t • x₀) z = iteratedDeriv n f z • x₀ := by
  induction n with
  | zero => intro f x₀ U _ _ z _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro f x₀ U hU hf z hz
    have hev : deriv (fun t : ℂ ↦ f t • x₀) =ᶠ[𝓝 z] fun w : ℂ ↦ deriv f w • x₀ :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
        ((hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt.smul_const x₀).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih (deriv f) x₀ hU (hf.deriv hU) hz,
      ← iteratedDeriv_succ']

end PrivateHelpers

section RemarkPra6

/-- **Remark `pra6` (Banach-space radial inverse)**: For a locally biholomorphic scalar-profile
mapping `F(x) = g(x) • x` with `g x ≠ 0`, `x` is an eigenvector of `fderiv ℂ F x` with nonzero
eigenvalue `g x + fderiv ℂ g x x`, giving the explicit formulas for
`Ring.inverse (fderiv ℂ F x) x` and `Ring.inverse (fderiv ℂ F x) (F x)`. Moreover, for `x ≠ 0`
and any `T ∈ normingStates ℂ X x`, `T ((Ring.inverse (fderiv ℂ F x)) (F x)) ≠ 0` and its value is
independent of the choice of `T`. -/
theorem IsScalarProfileMap.ringInverse_fderiv_profile_mul_id {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileMap F g) {x : X} (hx : x ∈ Metric.ball (0 : X) 1)
    (hunit : IsUnit (fderiv ℂ F x)) (hgx : g x ≠ 0) :
    g x + fderiv ℂ g x x ≠ 0 ∧
      Ring.inverse (fderiv ℂ F x) x = (g x + fderiv ℂ g x x)⁻¹ • x ∧
      Ring.inverse (fderiv ℂ F x) (F x) = (g x / (g x + fderiv ℂ g x x)) • x ∧
      (x ≠ 0 → ∀ T ∈ BishopPhelpsBollobas.normingStates ℂ X x,
        T ((Ring.inverse (fderiv ℂ F x)) (F x)) ≠ 0 ∧
        ∀ T₂ ∈ BishopPhelpsBollobas.normingStates ℂ X x,
          T ((Ring.inverse (fderiv ℂ F x)) (F x)) =
            T₂ ((Ring.inverse (fderiv ℂ F x)) (F x))) := by
  have hDFx : fderiv ℂ F x x = (g x + fderiv ℂ g x x) • x := by
    rw [fderiv_scalarProfile_eq hF hx]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [← add_smul]
  have heig : g x + fderiv ℂ g x x ≠ 0 := by
    intro h0
    by_cases hx0 : x = 0
    · subst hx0
      simp only [map_zero, add_zero] at h0
      exact hgx h0
    · have hDF0 : fderiv ℂ F x x = 0 := by rw [hDFx, h0, zero_smul]
      have hinv := congrArg (fun L : X →L[ℂ] X ↦ L x) (Ring.inverse_mul_cancel _ hunit)
      simp only [mul_apply_eq_comp, hDF0, map_zero, one_apply_eq_self] at hinv
      exact hx0 hinv.symm
  have hinv_x : Ring.inverse (fderiv ℂ F x) x = (g x + fderiv ℂ g x x)⁻¹ • x := by
    have hmul : fderiv ℂ F x ((g x + fderiv ℂ g x x)⁻¹ • x) = x := by
      rw [map_smul, hDFx, smul_smul, inv_mul_cancel₀ heig, one_smul]
    have hleft := congrArg (fun v : X ↦ Ring.inverse (fderiv ℂ F x) v) hmul
    have hcancel := congrArg (fun L : X →L[ℂ] X ↦ L ((g x + fderiv ℂ g x x)⁻¹ • x))
      (Ring.inverse_mul_cancel _ hunit)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hcancel
    rw [hcancel] at hleft
    exact hleft.symm
  have hinv_Fx : Ring.inverse (fderiv ℂ F x) (F x) = (g x / (g x + fderiv ℂ g x x)) • x := by
    rw [hF.eqOn hx, map_smul, hinv_x, smul_smul, div_eq_mul_inv]
  refine ⟨heig, hinv_x, hinv_Fx, fun hx0 T hT ↦ ⟨?_, fun T₂ hT₂ ↦ ?_⟩⟩
  · rw [hinv_Fx, map_smul, smul_eq_mul, (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2]
    exact mul_ne_zero (div_ne_zero hgx heig) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0))
  · exact normingState_eq_on_span hT hT₂
      (by rw [hinv_Fx]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x)))

/-- **Remark `pra6` (Specialization to `X = ℂ`)**: When `X = ℂ` and `0 < α ≤ 1`,
`Complex.IsStronglyStarlikeOfOrder α f` coincides with `IsScalarProfileStronglyStarlike α f
(dslope f 0)`. -/
theorem isScalarProfileStronglyStarlike_complex_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℂ → ℂ} :
    Complex.IsStronglyStarlikeOfOrder α f ↔ IsScalarProfileStronglyStarlike α f (dslope f 0) := by
  rw [Complex.isStronglyStarlikeOfOrder_iff_punctured hα₀, isScalarProfileStronglyStarlike_iff]
  constructor
  · rintro ⟨hf_norm, hpunc⟩
    have hDF0 : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ ℂ := by
      ext
      simp [fderiv_eq_smul_deriv, hf_norm.deriv_zero]
    have hprof : IsScalarProfileMap f (dslope f 0) :=
      isScalarProfileMap_iff.mpr
        ⟨isNormalizedBallMap_iff.mpr ⟨hf_norm.differentiableOn, hf_norm.map_zero, hDF0⟩,
          hf_norm.differentiableOn_dslope,
          fun z _ ↦ by
            change f z = dslope f 0 z • z
            rw [smul_eq_mul, mul_comm]
            exact hf_norm.eq_mul_dslope z⟩
    have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hf_norm.deriv_zero]; exact one_ne_zero
      · have hmul := (hpunc z hz hz0).2.1
        intro hdz
        simp [hdz] at hmul
    have hunit : ∀ z ∈ Metric.ball (0 : ℂ) 1, IsUnit (fderiv ℂ f z) := fun z hz ↦ by
      have hfd : fderiv ℂ f z = deriv f z • ContinuousLinearMap.id ℂ ℂ := by
        ext; simp [fderiv_eq_smul_deriv]
      rw [hfd]
      exact (isUnit_smul_id_iff (deriv f z)).mpr (hd_ne z hz)
    have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hf_norm.dslope_zero]; exact one_ne_zero
      · rw [hf_norm.dslope_eq_div hz0]
        exact div_ne_zero (hpunc z hz hz0).1 hz0
    refine ⟨hα₀, hα₁, hprof, hunit, hdslope_ne, fun z hz hz0 T hT ↦ ?_⟩
    have hdz := hd_ne z hz
    have hfz_ne := (hpunc z hz hz0).1
    have hquot_ne := (hpunc z hz hz0).2.1
    have harg := (hpunc z hz hz0).2.2
    rw [complex_norming_ringInverse_eval hz0 hfz_ne hdz hT]
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
      (inv_ne_zero hquot_ne), ?_⟩
    rw [Complex.arg_real_mul _ (norm_pos_iff.mpr hz0), abs_arg_inv_eq]
    calc |Complex.arg (z * deriv f z / f z)| < Real.pi * α / 2 := harg
      _ = α * (Real.pi / 2) := by ring
  · rintro ⟨_, _, hprof, hunit, hdslope_ne, hsec⟩
    have hnorm := hprof.isNormalizedBallMap
    have hf1 : deriv f 0 = 1 := by
      have h0 : deriv f 0 = fderiv ℂ f 0 1 := by simp [fderiv_eq_smul_deriv]
      rw [h0, hnorm.fderiv_zero, ContinuousLinearMap.id_apply]
    have hf_norm : Complex.IsNormalizedAnalytic f :=
      Complex.isNormalizedAnalytic_iff.mpr ⟨hnorm.differentiableOn, hnorm.map_zero, hf1⟩
    refine ⟨hf_norm, fun z hz hz0 ↦ ?_⟩
    have hfz_ne : f z ≠ 0 := by
      rw [hf_norm.eq_mul_dslope z]
      exact mul_ne_zero hz0 (hdslope_ne z hz)
    have hfd : fderiv ℂ f z = deriv f z • ContinuousLinearMap.id ℂ ℂ := by
      ext; simp [fderiv_eq_smul_deriv]
    have hdz : deriv f z ≠ 0 := by
      have hu := hunit z hz
      rw [hfd] at hu
      exact (isUnit_smul_id_iff (deriv f z)).mp hu
    have hquot_ne : z * deriv f z / f z ≠ 0 := div_ne_zero (mul_ne_zero hz0 hdz) hfz_ne
    obtain ⟨T, hT⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℂ)
      (norm_ne_zero_iff.mpr hz0)
    have harg := (hsec z hz hz0 T hT).2
    rw [complex_norming_ringInverse_eval hz0 hfz_ne hdz hT,
      Complex.arg_real_mul _ (norm_pos_iff.mpr hz0), abs_arg_inv_eq] at harg
    refine ⟨hfz_ne, hquot_ne, ?_⟩
    calc |Complex.arg (z * deriv f z / f z)| < α * (Real.pi / 2) := harg
      _ = Real.pi * α / 2 := by ring

end RemarkPra6

section SliceReduction

/-- **Proposition `pra8` (`pra9`)**: For any normalized scalar-profile holomorphic mapping
`F(x) = g(x) • x` on `Metric.ball (0 : X) 1`, every `x₀ ∈ Metric.sphere (0 : X) 1`, and every
`n ≥ 1`,
`(n!)⁻¹ • D^n F(0)(x₀ⁿ) = (((n - 1)!)⁻¹ * D^{n - 1} g(0)(x₀^{n - 1})) • x₀`. -/
theorem IsScalarProfileMap.iteratedFDeriv_zero_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n F 0 (fun _ ↦ x₀) =
      (((n - 1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (n - 1) g 0 (fun _ ↦ x₀)) • x₀ := by
  rcases n with _ | m
  · exact absurd hn (by omega)
  rw [Nat.add_sub_cancel]
  let φ : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight x₀
  have hg_cd : ContDiffOn ℂ ω g (Metric.ball (0 : X) 1) :=
    hF.differentiableOn_profile.contDiffOn_of_completeSpace Metric.isOpen_ball
  have hF_cd : ContDiffOn ℂ ω F (Metric.ball (0 : X) 1) :=
    (hg_cd.smul contDiffOn_id).congr (fun x hx ↦ hF.eqOn hx)
  have hV : IsOpen (φ ⁻¹' Metric.ball (0 : X) 1) := Metric.isOpen_ball.preimage φ.continuous
  have hφ0 : φ 0 ∈ Metric.ball (0 : X) 1 := by simp [φ]
  have hwithin := φ.iteratedFDerivWithin_comp_right hF_cd Metric.isOpen_ball.uniqueDiffOn
    hV.uniqueDiffOn hφ0 (le_top : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ω)
  rw [iteratedFDerivWithin_of_isOpen (m + 1) hV hφ0,
    iteratedFDerivWithin_of_isOpen (m + 1) Metric.isOpen_ball hφ0] at hwithin
  have hcomp_eq : (fun t : ℂ ↦ F (t • x₀)) = F ∘ φ := by ext t; simp [φ]
  have hF_slice : iteratedDeriv (m + 1) (fun t : ℂ ↦ F (t • x₀)) 0 =
      iteratedFDeriv ℂ (m + 1) F 0 (fun _ ↦ x₀) := by
    rw [hcomp_eq, iteratedDeriv_eq_iteratedFDeriv, hwithin,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp [φ]
  let ψ : ℂ → ℂ := fun t ↦ g (t • x₀)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_sliceProfile hF.differentiableOn_profile hx₀
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    hψ_diff.analyticAt_of_completeSpace (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hev : (fun t : ℂ ↦ F (t • x₀)) =ᶠ[𝓝 (0 : ℂ)] fun t ↦ (t * ψ t) • x₀ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun t ht ↦ by
      dsimp only
      rw [hF.eqOn (smul_mem_ball_of_mem_sphere hx₀ ht)]
      dsimp only
      rw [smul_smul, mul_comm]
  have hmul_diff : DifferentiableOn ℂ (fun t : ℂ ↦ t * ψ t) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_id.mul hψ_diff
  rw [← hF_slice, hev.iteratedDeriv_eq,
    iteratedDeriv_smul_const (m + 1) (fun t : ℂ ↦ t * ψ t) x₀ isOpen_ball hmul_diff
      (mem_ball_self one_pos),
    smul_smul, ← div_eq_inv_mul]
  have htaylor : iteratedDeriv (m + 1) (fun t : ℂ ↦ t * ψ t) 0 / ((m + 1).factorial : ℂ) =
      Complex.taylorCoeffZero ψ m := by
    rw [← Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_id_mul hψ_an m]
  rw [htaylor, Complex.taylorCoeffZero_def, div_eq_inv_mul]
  have hg_slice : iteratedDeriv m ψ 0 = iteratedFDeriv ℂ m g 0 (fun _ ↦ x₀) := by
    have h0 := hF.differentiableOn_profile.iteratedDeriv_smul_eq_iteratedFDeriv x₀
      (by rw [norm_zero, zero_mul]; exact one_pos) m
    rw [zero_smul] at h0
    exact h0
  rw [hg_slice]

/-- **Lemma `pra10` (`pra11`)**: For a locally biholomorphic scalar-profile mapping
`F(x) = g(x) • x` with nonvanishing `g` on `Metric.ball (0 : X) 1`, along any direction
`x₀ ∈ Metric.sphere (0 : X) 1` with `T ∈ normingStates ℂ X x₀`, the slice function
`f = sliceFunction F x₀ T` has nonvanishing derivative on `Metric.ball (0 : ℂ) 1` and satisfies
`Ring.inverse (fderiv ℂ F (ξ • x₀)) (F (ξ • x₀)) = (f ξ / deriv f ξ) • x₀` and
`T (Ring.inverse (fderiv ℂ F (ξ • x₀)) (F (ξ • x₀))) = f ξ / deriv f ξ`. -/
theorem IsScalarProfileMap.slice_inverse_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g)
    (hunit : ∀ x ∈ Metric.ball (0 : X) 1, IsUnit (fderiv ℂ F x))
    (hg_ne : ∀ x ∈ Metric.ball (0 : X) 1, g x ≠ 0)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    deriv (sliceFunction F x₀ T) ξ ≠ 0 ∧
      Ring.inverse (fderiv ℂ F (ξ • x₀)) (F (ξ • x₀)) =
        (sliceFunction F x₀ T ξ / deriv (sliceFunction F x₀ T) ξ) • x₀ ∧
      T (Ring.inverse (fderiv ℂ F (ξ • x₀)) (F (ξ • x₀))) =
        sliceFunction F x₀ T ξ / deriv (sliceFunction F x₀ T) ξ := by
  have hTx₀ : T x₀ = 1 := normingState_apply_sphere hx₀ hT
  have hx_mem : ξ • x₀ ∈ Metric.ball (0 : X) 1 := smul_mem_ball_of_mem_sphere hx₀ hξ
  have hu : IsUnit (fderiv ℂ F (ξ • x₀)) := hunit (ξ • x₀) hx_mem
  have hgξ : g (ξ • x₀) ≠ 0 := hg_ne (ξ • x₀) hx_mem
  have hf'_eq : deriv (sliceFunction F x₀ T) ξ =
      g (ξ • x₀) + ξ * fderiv ℂ g (ξ • x₀) x₀ :=
    deriv_sliceFunction_eq hF hx₀ hT hξ
  have hDF_x₀ : fderiv ℂ F (ξ • x₀) x₀ = deriv (sliceFunction F x₀ T) ξ • x₀ := by
    rw [fderiv_scalarProfile_eq hF hx_mem]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [smul_smul, ← add_smul, hf'_eq, mul_comm]
  have hf'_ne : deriv (sliceFunction F x₀ T) ξ ≠ 0 := by
    intro h0
    have hDF0 : fderiv ℂ F (ξ • x₀) x₀ = 0 := by rw [hDF_x₀, h0, zero_smul]
    have hinv := congrArg (fun L : X →L[ℂ] X ↦ L x₀) (Ring.inverse_mul_cancel _ hu)
    simp only [mul_apply_eq_comp, hDF0, map_zero, one_apply_eq_self] at hinv
    have hnorm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
    rw [← hinv, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  let v : X := Ring.inverse (fderiv ℂ F (ξ • x₀)) (F (ξ • x₀))
  let w : X := v - T v • x₀
  have hTw : T w = 0 := by
    dsimp only [w]
    rw [map_sub, map_smul, smul_eq_mul, hTx₀, mul_one, sub_self]
  have hDFv : fderiv ℂ F (ξ • x₀) v = (ξ * g (ξ • x₀)) • x₀ := by
    have hcancel := congrArg (fun L : X →L[ℂ] X ↦ L (F (ξ • x₀)))
      (Ring.mul_inverse_cancel _ hu)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hcancel
    change fderiv ℂ F (ξ • x₀) v = F (ξ • x₀) at hcancel
    rw [hcancel, hF.eqOn hx_mem]
    dsimp only
    rw [smul_smul, mul_comm]
  have hDFw : fderiv ℂ F (ξ • x₀) w =
      g (ξ • x₀) • w + (ξ * fderiv ℂ g (ξ • x₀) w) • x₀ := by
    rw [fderiv_scalarProfile_eq hF hx_mem]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm _ ξ]
  have hv_exp : (ξ * g (ξ • x₀)) • x₀ =
      g (ξ • x₀) • w +
        (T v * deriv (sliceFunction F x₀ T) ξ + ξ * fderiv ℂ g (ξ • x₀) w) • x₀ := by
    have hv_split : v = w + T v • x₀ := by simp [w]
    calc (ξ * g (ξ • x₀)) • x₀
        = fderiv ℂ F (ξ • x₀) v := hDFv.symm
      _ = fderiv ℂ F (ξ • x₀) w + T v • fderiv ℂ F (ξ • x₀) x₀ := by
          conv_lhs => rw [hv_split]
          rw [map_add, map_smul]
      _ = g (ξ • x₀) • w + (ξ * fderiv ℂ g (ξ • x₀) w) • x₀ +
            (T v * deriv (sliceFunction F x₀ T) ξ) • x₀ := by
          rw [hDFw, hDF_x₀, smul_smul]
      _ = g (ξ • x₀) • w +
            (T v * deriv (sliceFunction F x₀ T) ξ + ξ * fderiv ℂ g (ξ • x₀) w) • x₀ := by
          rw [add_assoc, ← add_smul, add_comm (ξ * fderiv ℂ g (ξ • x₀) w)]
  have hgw : g (ξ • x₀) • w =
      (ξ * g (ξ • x₀) - T v * deriv (sliceFunction F x₀ T) ξ -
        ξ * fderiv ℂ g (ξ • x₀) w) • x₀ := by
    have hsub := eq_sub_of_add_eq hv_exp.symm
    rw [hsub, ← sub_smul]
    congr 1
    ring
  have hcoef0 : ξ * g (ξ • x₀) - T v * deriv (sliceFunction F x₀ T) ξ -
      ξ * fderiv ℂ g (ξ • x₀) w = 0 := by
    have hT_eq := congrArg T hgw
    rw [map_smul, smul_eq_mul, hTw, mul_zero, map_smul, smul_eq_mul, hTx₀, mul_one] at hT_eq
    exact hT_eq.symm
  have hw0 : w = 0 := by
    rw [hcoef0, zero_smul] at hgw
    exact (smul_eq_zero.mp hgw).resolve_left hgξ
  have hTv_eq : T v = sliceFunction F x₀ T ξ / deriv (sliceFunction F x₀ T) ξ := by
    have hf_eq : sliceFunction F x₀ T ξ = ξ * g (ξ • x₀) :=
      sliceFunction_eq_mul_profile hF hx₀ hT hξ
    have hfg0 : fderiv ℂ g (ξ • x₀) w = 0 := by rw [hw0, map_zero]
    rw [hfg0, mul_zero, sub_zero, ← hf_eq, sub_eq_zero] at hcoef0
    exact eq_div_of_mul_eq hf'_ne hcoef0.symm
  have hv_eq : v = (sliceFunction F x₀ T ξ / deriv (sliceFunction F x₀ T) ξ) • x₀ := by
    have hvw : v = T v • x₀ := sub_eq_zero.mp hw0
    rw [hvw, hTv_eq]
  exact ⟨hf'_ne, hv_eq, hTv_eq⟩

/-- **Normalized analyticity of the slice function**: For any scalar-profile map
`F(x) = g(x) • x` on `Metric.ball (0 : X) 1`, `x₀ ∈ Metric.sphere (0 : X) 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, the slice function `sliceFunction F x₀ T` belongs
to `Complex.IsNormalizedAnalytic`. -/
theorem IsScalarProfileMap.isNormalizedAnalytic_slice {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    Complex.IsNormalizedAnalytic (sliceFunction F x₀ T) := by
  have hnorm := hF.isNormalizedBallMap
  have hdiff : DifferentiableOn ℂ (sliceFunction F x₀ T) (Metric.ball (0 : ℂ) 1) := by
    rw [sliceFunction_def]
    intro ξ hξ
    have hmem := smul_mem_ball_of_mem_sphere hx₀ hξ
    have hF_at := hnorm.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hmem)
    exact (T.differentiableAt.comp ξ
      (hF_at.comp ξ (differentiableAt_id.smul_const x₀))).differentiableWithinAt
  have h0 : sliceFunction F x₀ T 0 = 0 := by
    rw [sliceFunction_apply, zero_smul, hnorm.map_zero, map_zero]
  have h1 : deriv (sliceFunction F x₀ T) 0 = 1 := by
    have hF0 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • x₀) := by
      rw [zero_smul]
      exact (hnorm.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
    have hder : HasDerivAt (sliceFunction F x₀ T) (T (fderiv ℂ F 0 x₀)) 0 := by
      rw [sliceFunction_def]
      exact (T.hasFDerivAt.comp_hasDerivAt 0
        (hF0.comp_hasDerivAt 0 ((hasDerivAt_id 0).smul_const x₀))).congr_deriv (by simp)
    rw [hder.deriv, hnorm.fderiv_zero, ContinuousLinearMap.id_apply]
    exact normingState_apply_sphere hx₀ hT
  exact Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, h1⟩

/-- **Theorem `pra12` (Coefficient correspondence for `IsScalarProfileMap`)**: For any
normalized scalar-profile holomorphic mapping `F(x) = g(x) • x`, `x₀ ∈ Metric.sphere (0 : X) 1`,
and `T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, every directional coefficient equals the
corresponding Taylor coefficient of `sliceFunction F x₀ T`. -/
theorem IsScalarProfileMap.directionalCoeff_eq_slice_taylorCoeff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileMap F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) (n : ℕ) :
    directionalCoeff F x₀ T n = Complex.taylorCoeffZero (sliceFunction F x₀ T) n := by
  rcases n with _ | m
  · rw [directionalCoeff_zero hF.isNormalizedBallMap.map_zero, Complex.taylorCoeffZero_zero,
      (hF.isNormalizedAnalytic_slice hx₀ hT).map_zero]
  · have hTx₀ : T x₀ = 1 := normingState_apply_sphere hx₀ hT
    have hF_eq := hF.iteratedFDeriv_zero_eq hx₀ (Nat.le_add_left 1 m)
    have hLHS : directionalCoeff F x₀ T (m + 1) =
        (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m g 0 (fun _ ↦ x₀) := by
      rw [directionalCoeff_apply, ← smul_eq_mul, ← map_smul, hF_eq, map_smul, smul_eq_mul, hTx₀,
        mul_one, Nat.add_sub_cancel]
    let ψ : ℂ → ℂ := fun ξ ↦ g (ξ • x₀)
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_sliceProfile hF.differentiableOn_profile hx₀
    have hψ_an : AnalyticAt ℂ ψ 0 :=
      hψ_diff.analyticAt_of_completeSpace (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hev : sliceFunction F x₀ T =ᶠ[𝓝 (0 : ℂ)] fun ξ ↦ ξ * ψ ξ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun ξ hξ ↦
        sliceFunction_eq_mul_profile hF hx₀ hT hξ
    have hRHS : Complex.taylorCoeffZero (sliceFunction F x₀ T) (m + 1) =
        (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m g 0 (fun _ ↦ x₀) := by
      rw [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq, ← Complex.taylorCoeffZero_def,
        Complex.taylorCoeffZero_id_mul hψ_an m, Complex.taylorCoeffZero_def, div_eq_inv_mul]
      have hg_slice : iteratedDeriv m ψ 0 = iteratedFDeriv ℂ m g 0 (fun _ ↦ x₀) := by
        have h0 := hF.differentiableOn_profile.iteratedDeriv_smul_eq_iteratedFDeriv x₀
          (by rw [norm_zero, zero_mul]; exact one_pos) m
        rw [zero_smul] at h0
        exact h0
      rw [hg_slice]
    exact hLHS.trans hRHS.symm

/-- **Theorem `pra12` (Slice starlikeness)**: If `F ∈ S*_α(𝔹)` (`IsScalarProfileStronglyStarlike`)
and `x₀ ∈ Metric.sphere (0 : X) 1`, `T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, then the
slice function `sliceFunction F x₀ T` belongs to `Complex.IsStronglyStarlikeOfOrder α`. -/
theorem IsScalarProfileStronglyStarlike.isStronglyStarlikeOfOrder_slice {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    Complex.IsStronglyStarlikeOfOrder α (sliceFunction F x₀ T) := by
  have hprof := hF.isScalarProfileMap
  have hf_norm := hprof.isNormalizedAnalytic_slice hx₀ hT
  rw [Complex.isStronglyStarlikeOfOrder_iff_punctured hF.pos]
  refine ⟨hf_norm, fun ξ hξ hξ0 ↦ ?_⟩
  have h_inv := hprof.slice_inverse_eq (fun _ hx ↦ hF.isUnit_fderiv hx)
    (fun _ hx ↦ hF.profile_ne_zero hx) hx₀ hT hξ
  have hf'_ne := h_inv.1
  have hring := h_inv.2.1
  have hx_mem : ξ • x₀ ∈ Metric.ball (0 : X) 1 := smul_mem_ball_of_mem_sphere hx₀ hξ
  have hx_ne : ξ • x₀ ≠ 0 := by
    intro h0
    have hnorm : ‖ξ • x₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, mem_sphere_zero_iff_norm.mp hx₀, mul_one, norm_eq_zero] at hnorm
    exact hξ0 hnorm
  obtain ⟨S, hS⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℂ)
    (norm_ne_zero_iff.mpr hx_ne)
  have hsec := hF.arg_lt hx_mem hx_ne hS
  have hSx₀ : S x₀ = (‖ξ‖ : ℂ) / ξ := by
    have hSx : S (ξ • x₀) = (‖ξ • x₀‖ : ℂ) :=
      (BishopPhelpsBollobas.mem_normingStates_iff.mp hS).2
    rw [map_smul, smul_eq_mul, norm_smul, mem_sphere_zero_iff_norm.mp hx₀, mul_one] at hSx
    exact eq_div_of_mul_eq hξ0 (by simpa [mul_comm] using hSx)
  have hSw : S ((Ring.inverse (fderiv ℂ F (ξ • x₀))) (F (ξ • x₀))) =
      (‖ξ‖ : ℂ) * (sliceFunction F x₀ T ξ / (ξ * deriv (sliceFunction F x₀ T) ξ)) := by
    rw [hring, map_smul, smul_eq_mul, hSx₀]
    field_simp [hξ0, hf'_ne]
  have hSw_ne : sliceFunction F x₀ T ξ / (ξ * deriv (sliceFunction F x₀ T) ξ) ≠ 0 := by
    intro h0
    have hSw0 := hsec.1
    rw [hSw, h0, mul_zero] at hSw0
    exact hSw0 rfl
  have hfξ_ne : sliceFunction F x₀ T ξ ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hSw_ne
    exact hSw_ne rfl
  have hquot_ne : ξ * deriv (sliceFunction F x₀ T) ξ / sliceFunction F x₀ T ξ ≠ 0 :=
    div_ne_zero (mul_ne_zero hξ0 hf'_ne) hfξ_ne
  have harg : |Complex.arg (ξ * deriv (sliceFunction F x₀ T) ξ / sliceFunction F x₀ T ξ)| <
      Real.pi * α / 2 := by
    have h1 := hsec.2
    rw [hSw, Complex.arg_real_mul _ (norm_pos_iff.mpr hξ0),
      show sliceFunction F x₀ T ξ / (ξ * deriv (sliceFunction F x₀ T) ξ) =
        (ξ * deriv (sliceFunction F x₀ T) ξ / sliceFunction F x₀ T ξ)⁻¹ by
          field_simp [hξ0, hf'_ne, hfξ_ne],
      abs_arg_inv_eq] at h1
    calc |Complex.arg (ξ * deriv (sliceFunction F x₀ T) ξ / sliceFunction F x₀ T ξ)|
        < α * (Real.pi / 2) := h1
      _ = Real.pi * α / 2 := by ring
  exact ⟨hfξ_ne, hquot_ne, harg⟩

/-- **Theorem `pra12` (`pra13`)**: For `F ∈ S*_α(𝔹)`, `x₀ ∈ Metric.sphere (0 : X) 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, every directional coefficient `directionalCoeff F
x₀ T n` equals `Complex.taylorCoeffZero (sliceFunction F x₀ T) n`. -/
theorem IsScalarProfileStronglyStarlike.directionalCoeff_eq_slice_taylorCoeff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) (n : ℕ) :
    directionalCoeff F x₀ T n = Complex.taylorCoeffZero (sliceFunction F x₀ T) n :=
  hF.isScalarProfileMap.directionalCoeff_eq_slice_taylorCoeff hx₀ hT n

/-- **Corollary `pra16`**: Any multivariate polynomial `P : MvPolynomial (Fin m) ℂ` evaluated at
the directional coefficients `(A₁, ..., Aₘ)` equals `P` evaluated at the Taylor coefficients
`(a₁, ..., aₘ)` of the slice function `sliceFunction F x₀ T`. -/
theorem IsScalarProfileStronglyStarlike.mvPolynomial_eval_directionalCoeff_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.eval (fun i : Fin m ↦ directionalCoeff F x₀ T ((i : ℕ) + 1)) P =
      MvPolynomial.eval (fun i : Fin m ↦
        Complex.taylorCoeffZero (sliceFunction F x₀ T) ((i : ℕ) + 1)) P :=
  congrArg (fun v ↦ MvPolynomial.eval v P)
    (funext fun i ↦ hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT ((i : ℕ) + 1))

end SliceReduction

section LiftingAndRangeEquality

private lemma lifting_deriv_ne_zero {α : ℝ} {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.isNormalizedAnalytic.deriv_zero]; exact one_ne_zero
  · have hpunc := ((Complex.isStronglyStarlikeOfOrder_iff_punctured hf.pos).mp hf).2 z hz hz0
    intro hdz
    have hmul : z * deriv f z / f z = 0 := by simp [hdz]
    exact hpunc.2.1 hmul

private lemma lifting_dslope_add_mul_deriv {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z + z * deriv (dslope f 0) z = deriv f z := by
  have hd_at : DifferentiableAt ℂ (dslope f 0) z :=
    hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)
  have hmul : HasDerivAt (fun w : ℂ ↦ w * dslope f 0 w)
      (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    (hasDerivAt_id z).mul hd_at.hasDerivAt
  have heq : (fun w : ℂ ↦ w * dslope f 0 w) = f := funext fun w ↦ (hf.eq_mul_dslope w).symm
  have hd := hmul.deriv
  rw [heq, one_mul] at hd
  exact hd.symm

private lemma norm_dual_apply_lt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : X} {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    T x ∈ Metric.ball (0 : ℂ) 1 := by
  have hnormT : ‖T‖ = 1 := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).1
  rw [mem_ball_zero_iff] at hx ⊢
  calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ = ‖x‖ := by rw [hnormT, one_mul]
    _ < 1 := hx

private lemma liftedMapping_fderiv_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) {x : X}
    (hx : x ∈ Metric.ball (0 : X) 1) :
    fderiv ℂ (liftedMapping f T) x =
      dslope f 0 (T x) • ContinuousLinearMap.id ℂ X +
        deriv (dslope f 0) (T x) • T.smulRight x := by
  have hz : T x ∈ Metric.ball (0 : ℂ) 1 := norm_dual_apply_lt_one hT hx
  have hd_at : DifferentiableAt ℂ (dslope f 0) (T x) :=
    hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg_fderiv : HasFDerivAt (liftingProfile f T) (deriv (dslope f 0) (T x) • T) x := by
    rw [liftingProfile_def]
    exact hd_at.hasDerivAt.comp_hasFDerivAt x T.hasFDerivAt
  have hF_fderiv : HasFDerivAt (liftedMapping f T)
      (liftingProfile f T x • ContinuousLinearMap.id ℂ X +
        (deriv (dslope f 0) (T x) • T).smulRight x) x := by
    rw [liftedMapping_def]
    exact hg_fderiv.fun_smul (hasFDerivAt_id x)
  rw [hF_fderiv.fderiv, liftingProfile_apply]
  ext y
  simp [ContinuousLinearMap.smulRight_apply, smul_smul]

private lemma liftedMapping_isScalarProfileMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {u : X}
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    IsScalarProfileMap (liftedMapping f T) (liftingProfile f T) := by
  have hg_diff : DifferentiableOn ℂ (liftingProfile f T) (Metric.ball (0 : X) 1) := by
    rw [liftingProfile_def]
    intro x hx
    have hz : T x ∈ Metric.ball (0 : ℂ) 1 := norm_dual_apply_lt_one hT hx
    have hd_at := hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hd_at.comp x T.differentiableAt).differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ (liftedMapping f T) (Metric.ball (0 : X) 1) := by
    rw [liftedMapping_def]
    exact hg_diff.fun_smul differentiableOn_id
  have hF0 : liftedMapping f T 0 = 0 := by simp [liftedMapping_apply]
  have hDF0 : fderiv ℂ (liftedMapping f T) 0 = ContinuousLinearMap.id ℂ X := by
    rw [liftedMapping_fderiv_eq hf hT (mem_ball_self one_pos),
      map_zero, hf.dslope_zero, one_smul]
    ext y
    simp
  exact isScalarProfileMap_iff.mpr
    ⟨isNormalizedBallMap_iff.mpr ⟨hF_diff, hF0, hDF0⟩, hg_diff,
      fun x _ ↦ liftedMapping_apply f T x⟩

private lemma liftedMapping_sherman_morrison {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} {f : ℂ → ℂ} (hf : Complex.IsStronglyStarlikeOfOrder α f) {u : X}
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    let invOp : X →L[ℂ] X :=
      (dslope f 0 (T x))⁻¹ • ContinuousLinearMap.id ℂ X -
        (deriv (dslope f 0) (T x) / (dslope f 0 (T x) * deriv f (T x))) • T.smulRight x
    IsUnit (fderiv ℂ (liftedMapping f T) x) ∧
      Ring.inverse (fderiv ℂ (liftedMapping f T) x) = invOp := by
  intro invOp
  have hz : T x ∈ Metric.ball (0 : ℂ) 1 := norm_dual_apply_lt_one hT hx
  have h0z_ne : dslope f 0 (T x) ≠ 0 := hf.dslope_ne_zero hz
  have hf'z_ne : deriv f (T x) ≠ 0 := lifting_deriv_ne_zero hf hz
  have hsum : dslope f 0 (T x) + T x * deriv (dslope f 0) (T x) = deriv f (T x) :=
    lifting_dslope_add_mul_deriv hf.isNormalizedAnalytic hz
  have hDF : fderiv ℂ (liftedMapping f T) x =
      dslope f 0 (T x) • ContinuousLinearMap.id ℂ X +
        deriv (dslope f 0) (T x) • T.smulRight x :=
    liftedMapping_fderiv_eq hf.isNormalizedAnalytic hT hx
  let a := dslope f 0 (T x)
  let b := deriv (dslope f 0) (T x)
  let c := deriv f (T x)
  have hDF_apply : ∀ w : X, fderiv ℂ (liftedMapping f T) x w = a • w + (b * T w) • x := fun w ↦ by
    rw [hDF]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_smul, a, b]
  have hDF_x : fderiv ℂ (liftedMapping f T) x x = c • x := by
    rw [hDF_apply x, ← add_smul, mul_comm b (T x), hsum]
  have hinv_apply : ∀ w : X, invOp w = a⁻¹ • w - (b / (a * c) * T w) • x := fun w ↦ by
    simp only [invOp, sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_smul, a, b, c]
  have hinv_x : invOp x = c⁻¹ • x := by
    rw [hinv_apply x, ← sub_smul]
    congr 1
    apply mul_right_cancel₀ (mul_ne_zero h0z_ne hf'z_ne)
    calc (a⁻¹ - b / (a * c) * T x) * (a * c)
        = a⁻¹ * a * c - b / (a * c) * (a * c) * T x := by ring
      _ = c - T x * b := by
          rw [inv_mul_cancel₀ h0z_ne, one_mul, div_mul_cancel₀ _ (mul_ne_zero h0z_ne hf'z_ne),
            mul_comm b (T x)]
      _ = a := by linear_combination -hsum
      _ = c⁻¹ * (a * c) := by
          rw [mul_comm a c, ← mul_assoc, inv_mul_cancel₀ hf'z_ne, one_mul]
  have hright : fderiv ℂ (liftedMapping f T) x * invOp = 1 := by
    ext y
    rw [mul_apply_eq_comp, one_apply_eq_self, hinv_apply y, map_sub, map_smul, map_smul,
      hDF_apply y, hDF_x, smul_smul, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ h0z_ne, one_smul, add_sub_assoc, ← sub_smul]
    have h0 : a⁻¹ * (b * T y) - b / (a * c) * T y * c = 0 := by
      rw [div_eq_mul_inv, mul_inv]
      calc a⁻¹ * (b * T y) - b * (a⁻¹ * c⁻¹) * T y * c
          = a⁻¹ * (b * T y) - (c * c⁻¹) * (a⁻¹ * (b * T y)) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hf'z_ne, one_mul, sub_self]
    rw [h0, zero_smul, add_zero]
  have hleft : invOp * fderiv ℂ (liftedMapping f T) x = 1 := by
    ext y
    rw [mul_apply_eq_comp, one_apply_eq_self, hDF_apply y, map_add, map_smul, map_smul,
      hinv_apply y, hinv_x, smul_sub, smul_smul, mul_inv_cancel₀ h0z_ne, one_smul, smul_smul,
      smul_smul, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
    have h0 : -(a * (b / (a * c) * T y)) + b * T y * c⁻¹ = 0 := by
      rw [div_eq_mul_inv, mul_inv]
      calc -(a * (b * (a⁻¹ * c⁻¹) * T y)) + b * T y * c⁻¹
          = -((a * a⁻¹) * (b * T y * c⁻¹)) + b * T y * c⁻¹ := by ring
        _ = 0 := by rw [mul_inv_cancel₀ h0z_ne, one_mul, neg_add_cancel]
    rw [h0, zero_smul, add_zero]
  let u_unit : (X →L[ℂ] X)ˣ := ⟨fderiv ℂ (liftedMapping f T) x, invOp, hright, hleft⟩
  exact ⟨⟨u_unit, rfl⟩, Ring.inverse_unit u_unit⟩

/-- **Proposition `pra18` (Slice of lifted mapping)**: Along direction `u` with
`T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, the slice function of `liftedMapping f T` agrees
with `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem liftedMapping_sliceFunction_eqOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    Set.EqOn (sliceFunction (liftedMapping f T) u T) f (Metric.ball 0 1) := by
  intro ξ _
  rw [sliceFunction_apply, liftedMapping_apply, liftingProfile_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, normingState_apply_sphere hu hT, mul_one, mul_comm]
  exact (hf.eq_mul_dslope ξ).symm

/-- **Proposition `pra18` (Sherman–Morrison radial inverse)**: For `f ∈ S*_α`,
`T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, and `x ∈ Metric.ball (0 : X) 1`,
`Ring.inverse (fderiv ℂ (liftedMapping f T) x) (liftedMapping f T x) = liftingAuxPhi f (T x) • x`.
-/
theorem liftedMapping_ringInverse_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} {f : ℂ → ℂ} (hf : Complex.IsStronglyStarlikeOfOrder α f) {u : X}
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    Ring.inverse (fderiv ℂ (liftedMapping f T) x) (liftedMapping f T x) =
      liftingAuxPhi f (T x) • x := by
  have hz : T x ∈ Metric.ball (0 : ℂ) 1 := norm_dual_apply_lt_one hT hx
  have h0z_ne : dslope f 0 (T x) ≠ 0 := hf.dslope_ne_zero hz
  have hf'z_ne : deriv f (T x) ≠ 0 := lifting_deriv_ne_zero hf hz
  have hsum : dslope f 0 (T x) + T x * deriv (dslope f 0) (T x) = deriv f (T x) :=
    lifting_dslope_add_mul_deriv hf.isNormalizedAnalytic hz
  rw [(liftedMapping_sherman_morrison hf hT hx).2]
  simp only [liftedMapping_apply, liftingProfile_apply, sub_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  rw [smul_sub, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  have hleft' : dslope f 0 (T x) * (dslope f 0 (T x))⁻¹ -
      dslope f 0 (T x) * (deriv (dslope f 0) (T x) / (dslope f 0 (T x) * deriv f (T x))) * T x =
      dslope f 0 (T x) / deriv f (T x) := by
    rw [mul_inv_cancel₀ h0z_ne, div_eq_mul_inv, mul_inv]
    have h1 : dslope f 0 (T x) * (deriv (dslope f 0) (T x) *
        ((dslope f 0 (T x))⁻¹ * (deriv f (T x))⁻¹)) * T x =
        T x * deriv (dslope f 0) (T x) * (deriv f (T x))⁻¹ := by
      calc dslope f 0 (T x) * (deriv (dslope f 0) (T x) *
            ((dslope f 0 (T x))⁻¹ * (deriv f (T x))⁻¹)) * T x
          = (dslope f 0 (T x) * (dslope f 0 (T x))⁻¹) *
              (T x * deriv (dslope f 0) (T x) * (deriv f (T x))⁻¹) := by ring
        _ = T x * deriv (dslope f 0) (T x) * (deriv f (T x))⁻¹ := by
            rw [mul_inv_cancel₀ h0z_ne, one_mul]
    rw [h1]
    have hnum : deriv f (T x) - T x * deriv (dslope f 0) (T x) = dslope f 0 (T x) := by
      linear_combination -hsum
    calc 1 - T x * deriv (dslope f 0) (T x) * (deriv f (T x))⁻¹
        = (deriv f (T x) - T x * deriv (dslope f 0) (T x)) * (deriv f (T x))⁻¹ := by
            rw [sub_mul, mul_inv_cancel₀ hf'z_ne]
      _ = dslope f 0 (T x) * (deriv f (T x))⁻¹ := by rw [hnum]
  rw [hleft', liftingAuxPhi_apply]
  by_cases hz0 : T x = 0
  · simp [hz0, hf.isNormalizedAnalytic.deriv_zero]
  · simp [hz0, hf.isNormalizedAnalytic.dslope_eq_div hz0, div_div]

/-- **Proposition `pra18` (Lifting membership)**: For `0 < α ≤ 1`,
`f ∈ Complex.IsStronglyStarlikeOfOrder α`, and `T ∈ BishopPhelpsBollobas.normingStates ℂ X u`,
the lifted mapping `liftedMapping f T` with profile `liftingProfile f T` belongs to
`IsScalarProfileStronglyStarlike α`. -/
theorem liftedMapping_isScalarProfileStronglyStarlike {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    IsScalarProfileStronglyStarlike α (liftedMapping f T) (liftingProfile f T) := by
  have hprof := liftedMapping_isScalarProfileMap hf.isNormalizedAnalytic hT
  refine isScalarProfileStronglyStarlike_iff.mpr ⟨hα₀, hα₁, hprof, ?_, ?_, ?_⟩
  · intro x hx
    exact (liftedMapping_sherman_morrison hf hT hx).1
  · intro x hx
    rw [liftingProfile_apply]
    exact hf.dslope_ne_zero (norm_dual_apply_lt_one hT hx)
  · intro x hx hx0 S hS
    have hSx : S x = (‖x‖ : ℂ) := by
      simpa using (BishopPhelpsBollobas.mem_normingStates_iff.mp hS).2
    rw [liftedMapping_ringInverse_eq hf hT hx, map_smul, smul_eq_mul, hSx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnorm_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    by_cases hz0 : T x = 0
    · rw [liftingAuxPhi_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hz0 h), one_mul]
      refine ⟨hnorm_ne, ?_⟩
      rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
      exact mul_pos hα₀ (div_pos Real.pi_pos two_pos)
    · have hz : T x ∈ Metric.ball (0 : ℂ) 1 := norm_dual_apply_lt_one hT hx
      have hpunc := ((Complex.isStronglyStarlikeOfOrder_iff_punctured hf.pos).mp hf).2 (T x) hz hz0
      have hΦ_eq : liftingAuxPhi f (T x) = (T x * deriv f (T x) / f (T x))⁻¹ := by
        rw [liftingAuxPhi_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hz0), inv_div]
      have hΦ_ne : liftingAuxPhi f (T x) ≠ 0 := by
        rw [hΦ_eq]
        exact inv_ne_zero hpunc.2.1
      refine ⟨mul_ne_zero hΦ_ne hnorm_ne, ?_⟩
      rw [mul_comm, Complex.arg_real_mul _ hx_pos, hΦ_eq, abs_arg_inv_eq]
      calc |Complex.arg (T x * deriv f (T x) / f (T x))|
          < Real.pi * α / 2 := hpunc.2.2
        _ = α * (Real.pi / 2) := by ring

/-- **Proposition `pra18` (Coefficient preservation)**: Along `u ∈ Metric.sphere (0 : X) 1` with
`T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, the directional coefficients of `liftedMapping f T`
equal the Taylor coefficients of `f`. -/
theorem liftedMapping_directionalCoeff_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) (n : ℕ) :
    directionalCoeff (liftedMapping f T) u T n = Complex.taylorCoeffZero f n := by
  have hprof := liftedMapping_isScalarProfileMap hf hT
  rw [hprof.directionalCoeff_eq_slice_taylorCoeff hu hT n]
  have hev : sliceFunction (liftedMapping f T) u T =ᶠ[𝓝 (0 : ℂ)] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      (liftedMapping_sliceFunction_eqOn hf hu hT)
  rw [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq, ← Complex.taylorCoeffZero_def]

/-- **Corollary `pra19` (Range equality)**: On any nontrivial complex normed space `X` and for
`0 < α ≤ 1`, the range of `‖P(A₁, ..., Aₘ)‖` as `F` varies over `IsScalarProfileStronglyStarlike
α`, `x₀ ∈ Metric.sphere (0 : X) 1`, and `T ∈ normingStates ℂ X x₀` equals the range of
`‖P(a₁, ..., aₘ)‖` as `f` varies over `Complex.IsStronglyStarlikeOfOrder α`. -/
theorem mvPolynomial_eval_range_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {m : ℕ}
    (P : MvPolynomial (Fin m) ℂ) :
    {r : ℝ | ∃ F g x₀ T, IsScalarProfileStronglyStarlike α F g ∧
        x₀ ∈ Metric.sphere (0 : X) 1 ∧ T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀ ∧
        r = ‖MvPolynomial.eval (fun i : Fin m ↦ directionalCoeff F x₀ T ((i : ℕ) + 1)) P‖} =
      {r : ℝ | ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
        r = ‖MvPolynomial.eval (fun i : Fin m ↦ Complex.taylorCoeffZero f ((i : ℕ) + 1)) P‖} := by
  ext r
  constructor
  · rintro ⟨F, g, x₀, T, hF, hx₀, hT, rfl⟩
    refine ⟨sliceFunction F x₀ T, hF.isStronglyStarlikeOfOrder_slice hx₀ hT, ?_⟩
    rw [hF.mvPolynomial_eval_directionalCoeff_eq hx₀ hT P]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    let u : X := (‖v‖ : ℝ)⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hu : u ∈ Metric.sphere (0 : X) 1 := mem_sphere_zero_iff_norm.mpr hu_norm
    obtain ⟨T, hT⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℂ)
      (by rw [hu_norm]; exact one_ne_zero)
    refine ⟨liftedMapping f T, liftingProfile f T, u, T,
      liftedMapping_isScalarProfileStronglyStarlike hα₀ hα₁ hf hT, hu, hT, ?_⟩
    exact congrArg (fun w ↦ ‖MvPolynomial.eval w P‖)
      (funext fun i ↦ (liftedMapping_directionalCoeff_eq hf.isNormalizedAnalytic hu hT
        ((i : ℕ) + 1)).symm)

/-- **Corollary `pra19` (`pra20`, Supremum equality)**: On any nontrivial complex normed space `X`
and for `0 < α ≤ 1`, the supremum of `‖P(A₁, ..., Aₘ)‖` over the Banach-space class
`IsScalarProfileStronglyStarlike α` equals the supremum of `‖P(a₁, ..., aₘ)‖` over the
one-variable class `Complex.IsStronglyStarlikeOfOrder α`. -/
theorem sSup_mvPolynomial_eval_directionalCoeff_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {m : ℕ}
    (P : MvPolynomial (Fin m) ℂ) :
    sSup {r : ℝ | ∃ F g x₀ T, IsScalarProfileStronglyStarlike α F g ∧
        x₀ ∈ Metric.sphere (0 : X) 1 ∧ T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀ ∧
        r = ‖MvPolynomial.eval (fun i : Fin m ↦ directionalCoeff F x₀ T ((i : ℕ) + 1)) P‖} =
      sSup {r : ℝ | ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
        r = ‖MvPolynomial.eval (fun i : Fin m ↦ Complex.taylorCoeffZero f ((i : ℕ) + 1)) P‖} :=
  congrArg sSup (mvPolynomial_eval_range_eq hα₀ hα₁ P)

end LiftingAndRangeEquality

end Papers.arxiv_2610_20849
