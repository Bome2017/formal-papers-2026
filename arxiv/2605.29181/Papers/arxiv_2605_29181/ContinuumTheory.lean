module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Continuum Neo-Hookean Reduction, Variational Convexity, and Weak–Strong Equivalence

Three-dimensional to one-dimensional reduction of the compressible Neo-Hookean hyperelastic
model, `H¹(0, L)` first and second variations of the potential energy functional, strict
convexity and minimizer uniqueness on the physically admissible `H¹(0, L)` displacement space, and
equivalence of the weak and strong boundary-value formulations under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.neoHookeanDensity3D_uniaxial_zero_lame`,
  `hasDerivAt_neoHookeanGradDensity`, `strictConvexOn_neoHookeanGradDensity`: uniaxial reduction
  of the three-dimensional Neo-Hookean energy density, constitutive stress derivative, and strict
  convexity on `(-1, ∞)`.
- `Papers.arxiv_2605_29181.hasDerivAt_potentialEnergy1D`, `hasDerivAt_firstVariation1D`,
  `secondVariation1D_self_pos`: directional derivatives yielding the first and second variations
  and positive-definiteness of the second variation on nonzero `H¹(0, L)` test displacements.
- `Papers.arxiv_2605_29181.potentialEnergy1D_combo_lt`, `isWeakSolution1D_iff_isMinimizer`,
  `eqOn_of_isWeakSolution1D`, `IsStrongSolution1D.isWeakSolution1D`,
  `isStrongSolution1D_of_isWeakSolution1D`: strict convexity of the continuum energy functional,
  variational characterization and uniqueness of weak solutions, and weak–strong equivalence.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:math_model}`,
  `\ref{sec:NeoHookean_developement}`, and Appendix `\ref{app:energy_func}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_29181

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

private theorem hasDerivAt_congr {f g : ℝ → ℝ} {d₁ d₂ x : ℝ} (h : HasDerivAt f d₁ x)
    (hf : ∀ s, g s = f s) (hd : d₁ = d₂) : HasDerivAt g d₂ x :=
  hd ▸ h.congr_of_eventuallyEq (Eventually.of_forall hf)

private theorem hasDerivAt_one_add (ξ : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 ξ :=
  hasDerivAt_congr ((hasDerivAt_const ξ (1 : ℝ)).add (hasDerivAt_id ξ)) (fun s ↦ by simp) (by ring)

private theorem hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b x :=
  hasDerivAt_congr ((hasDerivAt_const x a).add ((hasDerivAt_id x).mul_const b))
    (fun s ↦ by simp) (by ring)

private theorem continuousOn_mul_fn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun x ↦ f x * g x) (Icc a b) :=
  (hf.mul hg).congr fun _ _ ↦ by simp

private theorem continuousOn_neg_fn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun x ↦ -f x) (Icc a b) :=
  hf.neg.congr fun _ _ ↦ by simp

private theorem intervalIntegrable_mul {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
  (continuousOn_mul_fn hf hg).intervalIntegrable_of_Icc hab

/-! ### 1. Uniaxial Reduction and Constitutive Convexity -/

/-- Determinant of the uniaxial deformation gradient `\mathrm{diag}(\lambda, 1, 1)` equals the
axial principal stretch `lam`. -/
@[simp] theorem det_uniaxialDeformationGradient (lam : ℝ) :
    (uniaxialDeformationGradient lam).det = lam := by
  rw [uniaxialDeformationGradient_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- Trace of the right Cauchy–Green tensor `Fᵀ F` for uniaxial stretch `lam` equals
`lam ^ 2 + 2`. -/
@[simp] theorem trace_transpose_mul_uniaxialDeformationGradient (lam : ℝ) :
    Matrix.trace ((uniaxialDeformationGradient lam)ᵀ * uniaxialDeformationGradient lam) =
      lam ^ 2 + 2 := by
  rw [uniaxialDeformationGradient_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_three]
  simp; ring

/-- With vanishing second Lamé parameter `Λ = 0`, the three-dimensional Neo-Hookean strain energy
density evaluated at a uniaxial deformation gradient reduces to `neoHookeanStretchDensity`. -/
theorem neoHookeanDensity3D_uniaxial_zero_lame (μ lam : ℝ) :
    neoHookeanDensity3D μ 0 (uniaxialDeformationGradient lam) =
      neoHookeanStretchDensity μ lam := by
  rw [neoHookeanDensity3D_apply, neoHookeanStretchDensity_apply, det_uniaxialDeformationGradient,
    trace_transpose_mul_uniaxialDeformationGradient]
  ring

/-- Rewriting the one-dimensional Neo-Hookean stretch energy density in terms of the axial
displacement gradient `ξ` via `lam = 1 + ξ` yields `neoHookeanGradDensity`. -/
theorem neoHookeanStretchDensity_one_add (μ ξ : ℝ) :
    neoHookeanStretchDensity μ (1 + ξ) = neoHookeanGradDensity μ ξ := by
  rw [neoHookeanStretchDensity_apply, neoHookeanGradDensity_apply]; ring

/-- Derivative of the one-dimensional Neo-Hookean stretch energy density at positive stretch
`lam > 0` equals the first Piola–Kirchhoff axial stress `piolaStress1D μ lam`. -/
theorem hasDerivAt_neoHookeanStretchDensity {μ lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (neoHookeanStretchDensity μ) (piolaStress1D μ lam) lam := by
  rw [neoHookeanStretchDensity_def, piolaStress1D_apply]
  have h1 := (((hasDerivAt_pow 2 lam).sub (hasDerivAt_const lam (1 : ℝ))).sub
    ((Real.hasDerivAt_log hlam.ne').const_mul 2)).const_mul (μ / 2)
  exact hasDerivAt_congr h1 (fun s ↦ by simp) (by norm_num; ring)

/-- Derivative of `neoHookeanGradDensity μ` at any admissible displacement gradient `1 + ξ > 0`
equals `piolaStress1D μ (1 + ξ)`. -/
theorem hasDerivAt_neoHookeanGradDensity {μ ξ : ℝ} (hξ : 0 < 1 + ξ) :
    HasDerivAt (neoHookeanGradDensity μ) (piolaStress1D μ (1 + ξ)) ξ :=
  hasDerivAt_congr
    ((hasDerivAt_neoHookeanStretchDensity (μ := μ) hξ).comp ξ (hasDerivAt_one_add ξ))
    (fun s ↦ (neoHookeanStretchDensity_one_add μ s).symm) (mul_one _)

/-- Tangent modulus derivative of the axial Piola–Kirchhoff stress `s ↦ piolaStress1D μ (1 + s)`
at `1 + ξ > 0` equals `μ * (1 + ((1 + ξ) ^ 2)⁻¹)`. -/
theorem hasDerivAt_piolaStress1D_one_add {μ ξ : ℝ} (hξ : 0 < 1 + ξ) :
    HasDerivAt (fun s ↦ piolaStress1D μ (1 + s)) (μ * (1 + ((1 + ξ) ^ 2)⁻¹)) ξ := by
  have hlin := hasDerivAt_one_add ξ
  have htot := (hlin.sub (hlin.inv hξ.ne')).const_mul μ
  exact hasDerivAt_congr htot (fun s ↦ by simp [piolaStress1D_apply]) (by ring)

/-- For nonzero shear modulus `μ ≠ 0`, the traction relation `piolaStress1D μ lam = pBar` is
equivalent to `lam - lam⁻¹ = pBar / μ`. -/
theorem piolaStress1D_eq_iff_div {μ lam pBar : ℝ} (hμ : μ ≠ 0) :
    piolaStress1D μ lam = pBar ↔ lam - lam⁻¹ = pBar / μ := by
  rw [piolaStress1D_apply, eq_div_iff hμ, mul_comm]

/-- For positive shear modulus `μ > 0`, the one-dimensional Neo-Hookean strain energy density is
strictly convex on the physically admissible strain domain `(-1, ∞)`. -/
theorem strictConvexOn_neoHookeanGradDensity {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ (Ioi (-1 : ℝ)) (neoHookeanGradDensity μ) := by
  have hdiff : ∀ ξ ∈ Ioi (-1 : ℝ), DifferentiableAt ℝ (neoHookeanGradDensity μ) ξ :=
    fun ξ hξ ↦ (hasDerivAt_neoHookeanGradDensity (by linarith [mem_Ioi.mp hξ])).differentiableAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (-1))
    (fun ξ hξ ↦ (hdiff ξ hξ).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  intro a ha b hb hab
  have ha' : 0 < 1 + a := by linarith [mem_Ioi.mp ha]
  have hb' : 0 < 1 + b := by linarith [mem_Ioi.mp hb]
  rw [(hasDerivAt_neoHookeanGradDensity ha').deriv, (hasDerivAt_neoHookeanGradDensity hb').deriv,
    piolaStress1D_apply, piolaStress1D_apply]
  exact mul_lt_mul_of_pos_left
    (by linarith [inv_strictAnti₀ ha' (show 1 + a < 1 + b by linarith)]) hμ

private theorem neoHookeanGradDensity_gt_linear {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < 1 + a)
    (hb : 0 < 1 + b) (hab : b ≠ a) :
    neoHookeanGradDensity μ a + piolaStress1D μ (1 + a) * (b - a) <
      neoHookeanGradDensity μ b := by
  have hconv := strictConvexOn_neoHookeanGradDensity hμ
  have ha_mem : a ∈ Ioi (-1 : ℝ) := by simp; linarith
  have hb_mem : b ∈ Ioi (-1 : ℝ) := by simp; linarith
  rcases hab.lt_or_gt with hlt | hgt
  · have hsl := hconv.slope_lt_of_hasDerivAt hb_mem ha_mem hlt
      (hasDerivAt_neoHookeanGradDensity ha)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := hconv.lt_slope_of_hasDerivAt ha_mem hb_mem hgt
      (hasDerivAt_neoHookeanGradDensity ha)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

private theorem neoHookeanGradDensity_ge_linear {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < 1 + a)
    (hb : 0 < 1 + b) :
    neoHookeanGradDensity μ a + piolaStress1D μ (1 + a) * (b - a) ≤
      neoHookeanGradDensity μ b := by
  rcases eq_or_ne b a with rfl | hne
  · simp
  · exact (neoHookeanGradDensity_gt_linear hμ ha hb hne).le

private theorem continuousOn_neoHookeanGradDensity_comp {α : Type*} [TopologicalSpace α]
    {s : Set α} {q : α → ℝ} (μ : ℝ) (hq : ContinuousOn q s) (hpos : ∀ x ∈ s, 0 < 1 + q x) :
    ContinuousOn (fun x ↦ neoHookeanGradDensity μ (q x)) s := fun x hx ↦ by
  simp only [neoHookeanGradDensity_apply]
  exact continuousWithinAt_const.mul
    (((hq x hx).add (continuousWithinAt_const.mul ((hq x hx).pow 2))).sub
      ((continuousWithinAt_const.add (hq x hx)).log (hpos x hx).ne'))

private theorem continuousOn_piolaStress1D_comp {α : Type*} [TopologicalSpace α]
    {s : Set α} {q : α → ℝ} (μ : ℝ) (hq : ContinuousOn q s) (hpos : ∀ x ∈ s, 0 < 1 + q x) :
    ContinuousOn (fun x ↦ piolaStress1D μ (1 + q x)) s := fun x hx ↦ by
  simp only [piolaStress1D_apply]
  have h1 : ContinuousWithinAt (fun y ↦ 1 + q y) s x := continuousWithinAt_const.add (hq x hx)
  exact continuousWithinAt_const.mul (h1.sub (h1.inv₀ (hpos x hx).ne'))

/-! ### 2. First and Second Variations, Positive-Definiteness, and Weak-Strong Equivalence -/

private theorem ae_mem_Ioo_of_lt {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂volume, x ∈ uIoc a b → x ∈ Ioo a b := by
  have hne_b : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne_b] with x hxb hx
  rw [uIoc_of_le hab.le] at hx
  exact ⟨hx.1, hx.2.lt_of_ne hxb⟩

private theorem integral_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · exact intervalIntegral.integral_congr_ae
      ((ae_mem_Ioo_of_lt hlt).mono fun x hx hmem ↦ h x (hx hmem))

private theorem integral_congr_ae_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact integral_congr_ae h

private theorem intervalIntegrable_of_integrableOn_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b) volume) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hf.congr_set_ae Ioo_ae_eq_Ioc.symm

private theorem hasDerivAt_of_contDiffOn_Icc {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt u (derivWithin u (Icc a b) x) x :=
  (hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private theorem deriv_eq_derivWithin_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv u x = derivWithin u (Icc a b) x :=
  (hasDerivAt_of_contDiffOn_Icc hu hx).deriv

private abbrev H1R (L : ℝ) (u : ℝ → ℝ) : Prop := TauCeti.IsInH1Interval 0 L (fun t ↦ (u t : ℂ))
private lemma h1R_cont {L : ℝ} {u : ℝ → ℝ} (hu : H1R L u) : ContinuousOn u (Icc 0 L) :=
  Complex.reCLM.continuous.comp_continuousOn hu.continuousOn
private lemma h1R_add {L : ℝ} {u v : ℝ → ℝ} (hu : H1R L u) (hv : H1R L v) :
    H1R L (fun t ↦ u t + v t) := by
  have h : (fun t ↦ ((u t + v t : ℝ) : ℂ)) = (fun t ↦ (u t : ℂ)) + fun t ↦ (v t : ℂ) :=
    funext fun t ↦ Complex.ofReal_add (u t) (v t)
  rw [H1R, h]; exact hu.add hv
private lemma h1R_sub {L : ℝ} {u v : ℝ → ℝ} (hu : H1R L u) (hv : H1R L v) :
    H1R L (fun t ↦ u t - v t) := by
  have h : (fun t ↦ ((u t - v t : ℝ) : ℂ)) = (fun t ↦ (u t : ℂ)) - fun t ↦ (v t : ℂ) :=
    funext fun t ↦ Complex.ofReal_sub (u t) (v t)
  rw [H1R, h]; exact hu.sub hv
private lemma h1R_smul {L : ℝ} {u : ℝ → ℝ} (hu : H1R L u) (c : ℝ) :
    H1R L (fun t ↦ c * u t) := by
  have h : (fun t ↦ ((c * u t : ℝ) : ℂ)) = (c : ℂ) • fun t ↦ (u t : ℂ) :=
    funext fun t ↦ Complex.ofReal_mul c (u t)
  rw [H1R, h]; exact hu.const_smul (c : ℂ)
private lemma h1R_of_c1 {L : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 L)) : H1R L u :=
  TauCeti.isInH1Interval_of_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hu)
private theorem memIntervalH1_ae_hasDerivAt {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : H1R L u) :
    ∀ᵐ x ∂volume, x ∈ uIoc 0 L → HasDerivAt u (deriv u x) x := by
  filter_upwards [hu.ae_hasDerivAt hL] with x hx hmem
  have hd : HasDerivAt (fun t ↦ Complex.reCLM (u t : ℂ))
      (Complex.reCLM (deriv (fun t ↦ (u t : ℂ)) x)) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hx hmem)
  change HasDerivAt u (Complex.reCLM (deriv (fun t ↦ (u t : ℂ)) x)) x at hd
  rw [hd.deriv]; exact hd
private theorem memIntervalH1_deriv_eq_re {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : H1R L u) :
    deriv u =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ (deriv (fun t ↦ (u t : ℂ)) x).re := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt hL] with x hx hmem
  have hmem' : x ∈ uIoc 0 L := by rw [uIoc_of_le hL]; exact Ioo_subset_Ioc_self hmem
  have hd : HasDerivAt (fun t ↦ Complex.reCLM (u t : ℂ))
      (Complex.reCLM (deriv (fun t ↦ (u t : ℂ)) x)) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hx hmem')
  change HasDerivAt u ((deriv (fun t ↦ (u t : ℂ)) x).re) x at hd; exact hd.deriv
private theorem memIntervalH1_memLp_deriv {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : H1R L u) :
    MemLp (deriv u) 2 (volume.restrict (Ioo 0 L)) :=
  (Complex.reCLM.comp_memLp' hu.memLp_deriv).ae_eq (memIntervalH1_deriv_eq_re hL hu).symm
private theorem memIntervalH1_integrableOn_deriv {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu : H1R L u) : IntegrableOn (deriv u) (Ioo 0 L) volume :=
  (memIntervalH1_memLp_deriv hL hu).integrable one_le_two
private theorem memIntervalH1_intervalIntegrable_deriv {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu : H1R L u) : IntervalIntegrable (deriv u) volume 0 L :=
  intervalIntegrable_of_integrableOn_Ioo hL (memIntervalH1_integrableOn_deriv hL hu)
private theorem memIntervalH1_integral_deriv_eq_sub {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu : H1R L u) {s r : ℝ} (hs : s ∈ Icc 0 L) (hr : r ∈ Icc 0 L) :
    (∫ x in s..r, deriv u x) = u r - u s := by
  have hs' : s ∈ uIcc 0 L := by simpa [Set.uIcc_of_le hL] using hs
  have hr' : r ∈ uIcc 0 L := by simpa [Set.uIcc_of_le hL] using hr
  have hintC : IntervalIntegrable (deriv (fun t ↦ (u t : ℂ))) volume s r :=
    (hu.intervalIntegrable_deriv hL).mono_set (uIcc_subset_uIcc hs' hr')
  have hre := congrArg Complex.re (hu.integral_deriv_eq_sub hs hr)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintC] at hre
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc s r →
      Complex.reCLM (deriv (fun t ↦ (u t : ℂ)) x) = deriv u x := by
    filter_upwards [hu.ae_hasDerivAt hL] with x hx hmem
    have hmem' : x ∈ uIoc 0 L := by
      rw [uIoc_of_le hL]; exact Ioc_subset_Ioc (le_min hs.1 hr.1) (max_le hs.2 hr.2) hmem
    have hd : HasDerivAt (fun t ↦ Complex.reCLM (u t : ℂ))
        (Complex.reCLM (deriv (fun t ↦ (u t : ℂ)) x)) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hx hmem')
    change HasDerivAt u (Complex.reCLM (deriv (fun t ↦ (u t : ℂ)) x)) x at hd; exact hd.deriv.symm
  rw [intervalIntegral.integral_congr_ae hae] at hre; simpa using hre
private theorem memIntervalH1_ae_deriv_linear {L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ}
    (hu : H1R L u) (hv : H1R L v) (a b : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      deriv (fun s ↦ a * u s + b * v s) x = a * deriv u x + b * deriv v x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [memIntervalH1_ae_hasDerivAt hL hu, memIntervalH1_ae_hasDerivAt hL hv]
    with x hdu hdv hx
  have hmem : x ∈ uIoc 0 L := by rw [uIoc_of_le hL]; exact Ioo_subset_Ioc_self hx
  exact (((hdu hmem).const_mul a).add ((hdv hmem).const_mul b)).deriv
private theorem memIntervalH1_eqOn_of_ae_deriv_eq {L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ}
    (hu : H1R L u) (hv : H1R L v) (h0 : u 0 = v 0)
    (hd : ∀ᵐ x ∂volume.restrict (Ioo 0 L), deriv u x = deriv v x) : EqOn u v (Icc 0 L) := by
  intro x hx
  have hd' : ∀ᵐ x ∂volume, x ∈ Ioo 0 L → deriv u x = deriv v x :=
    (ae_restrict_iff' measurableSet_Ioo).mp hd
  have hd_x : ∀ᵐ t ∂volume.restrict (Ioo 0 x), deriv u t = deriv v t :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (hd'.mono fun y hy hy_sub ↦
      hy (Ioo_subset_Ioo_right hx.2 hy_sub))
  have hint : (∫ t in (0 : ℝ)..x, deriv u t) = ∫ t in (0 : ℝ)..x, deriv v t :=
    integral_congr_ae_Ioo hx.1 hd_x
  have h1 := memIntervalH1_integral_deriv_eq_sub hL hu (left_mem_Icc.mpr hL) hx
  have h2 := memIntervalH1_integral_deriv_eq_sub hL hv (left_mem_Icc.mpr hL) hx
  linarith
private theorem measurable_comp_aestronglyMeasurable {g f : ℝ → ℝ} {ν : Measure ℝ}
    (hg : Measurable g) (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun x ↦ g (f x)) ν :=
  (hg.comp hf.stronglyMeasurable_mk.measurable).stronglyMeasurable.aestronglyMeasurable.congr
    (hf.ae_eq_mk.symm.fun_comp g)
private theorem integrableOn_neoHookeanGradDensity_of_adm {L μ δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu : H1R L u)
    (hpos : ∀ᵐ x ∂volume.restrict (Ioo 0 L), δ ≤ 1 + deriv u x) :
    IntegrableOn (fun x ↦ neoHookeanGradDensity μ (deriv u x)) (Ioo 0 L) volume := by
  have hlp := memIntervalH1_memLp_deriv hL hu
  have h1 : IntegrableOn (deriv u) (Ioo 0 L) volume := hlp.integrable one_le_two
  have h2 : IntegrableOn (fun x ↦ deriv u x ^ 2) (Ioo 0 L) volume := hlp.integrable_sq
  have hlog_meas : AEStronglyMeasurable (fun x ↦ Real.log (1 + deriv u x))
      (volume.restrict (Ioo 0 L)) :=
    measurable_comp_aestronglyMeasurable
      (g := fun s : ℝ ↦ Real.log (1 + s)) (by fun_prop) hlp.aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ |Real.log δ| + (1 + |deriv u x|))
      (volume.restrict (Ioo 0 L)) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add h1.norm)
  have hlog_int : IntegrableOn (fun x ↦ Real.log (1 + deriv u x)) (Ioo 0 L) volume := by
    refine hbound_int.mono' hlog_meas ?_
    filter_upwards [hpos] with x hx
    have h1x : 0 < 1 + deriv u x := hδ.trans_le hx
    have hlo : Real.log δ ≤ Real.log (1 + deriv u x) := Real.log_le_log hδ hx
    have hhi : Real.log (1 + deriv u x) ≤ 1 + deriv u x := by
      linarith [Real.log_le_sub_one_of_pos h1x]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [abs_nonneg (Real.log δ), neg_abs_le (Real.log δ), abs_nonneg (deriv u x)],
      by linarith [abs_nonneg (Real.log δ), le_abs_self (deriv u x)]⟩
  have htot : IntegrableOn (fun x ↦ μ * (deriv u x + 1 / 2 * deriv u x ^ 2 - Real.log (1 +
    deriv u x))) (Ioo 0 L) volume :=
    ((h1.add (h2.const_mul (1 / 2 : ℝ))).sub hlog_int).const_mul μ
  simpa only [neoHookeanGradDensity_apply] using htot
private theorem integrableOn_piolaStress_mul_of_adm {L μ δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {u v : ℝ → ℝ} (hu : H1R L u)
    (hpos : ∀ᵐ x ∂volume.restrict (Ioo 0 L), δ ≤ 1 + deriv u x) (hv : H1R L v) :
    IntegrableOn (fun x ↦ piolaStress1D μ (1 + deriv u x) * deriv v x) (Ioo 0 L) volume := by
  have hu2 := memIntervalH1_memLp_deriv hL hu
  have hv2 := memIntervalH1_memLp_deriv hL hv
  have hprod : IntegrableOn (fun x ↦ deriv u x * deriv v x) (Ioo 0 L) volume :=
    hu2.integrable_mul hv2
  have hv1 : IntegrableOn (deriv v) (Ioo 0 L) volume := hv2.integrable one_le_two
  have hmeas : AEStronglyMeasurable (fun x ↦ piolaStress1D μ (1 + deriv u x) * deriv v x)
      (volume.restrict (Ioo 0 L)) := by
    have hm1 : Measurable (fun s : ℝ ↦ piolaStress1D μ (1 + s)) := by
      simp only [piolaStress1D_apply]; fun_prop
    exact (measurable_comp_aestronglyMeasurable hm1 hu2.aestronglyMeasurable).mul
      hv2.aestronglyMeasurable
  have hbound : Integrable (fun x ↦ |μ| * (1 + δ⁻¹) * |deriv v x| + |μ| * |deriv u x * deriv v x|)
      (volume.restrict (Ioo 0 L)) :=
    (hv1.abs.const_mul _).add (hprod.abs.const_mul _)
  refine hbound.mono' hmeas ?_
  filter_upwards [hpos] with x hx
  have h1x : 0 < 1 + deriv u x := hδ.trans_le hx
  have hinv : |(1 + deriv u x)⁻¹| ≤ δ⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr h1x)]
    exact inv_anti₀ hδ hx
  have hp : |piolaStress1D μ (1 + deriv u x)| ≤ |μ| * (1 + δ⁻¹ + |deriv u x|) := by
    rw [piolaStress1D_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |1 + deriv u x - (1 + deriv u x)⁻¹|
        ≤ |1 + deriv u x| + |(1 + deriv u x)⁻¹| := abs_sub _ _
      _ ≤ (1 + |deriv u x|) + δ⁻¹ := add_le_add ((abs_add_le _ _).trans (by simp)) hinv
      _ = 1 + δ⁻¹ + |deriv u x| := by ring
  rw [Real.norm_eq_abs, abs_mul]
  calc |piolaStress1D μ (1 + deriv u x)| * |deriv v x|
      ≤ |μ| * (1 + δ⁻¹ + |deriv u x|) * |deriv v x| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = |μ| * (1 + δ⁻¹) * |deriv v x| + |μ| * |deriv u x * deriv v x| := by
        rw [abs_mul]; ring

private theorem eqOn_zero_of_integral_eq_zero {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hzero : (∫ x in a..b, g x) = 0) : ∀ x ∈ Icc a b, g x = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at hzero
  have hg_ae : g =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_nn x (Ioc_subset_Icc_self hx))
      (hg_cont.intervalIntegrable_of_Icc hab.le).1).mp hzero
  intro x₀ hx₀
  by_contra hne
  obtain ⟨ε, hε, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀) |g x₀| (abs_pos.mpr hne)
  set c := max a (x₀ - ε / 2)
  set d := min b (x₀ + ε / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.1, hx₀.2]⟩, ⟨by linarith [hx₀.1, hx₀.2], by linarith⟩⟩
  have hsub_Ioc : Ioc c d ⊆ Ioc a b :=
    fun y hy ↦ ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans (min_le_left _ _)⟩
  have hball_sub : ∀ y ∈ Ioc c d, g y ≠ 0 := fun y hy hy0 ↦ by
    have hdist : dist (g y) (g x₀) < |g x₀| := by
      apply hball (Ioc_subset_Icc_self (hsub_Ioc hy))
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (x₀ - ε / 2)).trans_lt hy.1],
        by linarith [hy.2.trans (min_le_right b (x₀ + ε / 2))]⟩
    rw [hy0, Real.dist_eq, zero_sub, abs_neg] at hdist
    exact lt_irrefl _ hdist
  have hzero_sub : volume (Ioc c d) = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hg_ae
    refine measure_mono_null ?_ hg_ae
    exact fun y hy ↦ ⟨hball_sub y hy, hsub_Ioc hy⟩
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hzero_sub
  linarith

private theorem hasDerivWithinAt_primitive_Icc {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) (Icc 0 L) t := by
  have : Fact (t ∈ Icc 0 L) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private theorem contDiffOn_primitive_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (Icc 0 L) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).mpr
    ⟨fun _ ht ↦ (hasDerivWithinAt_primitive_Icc hf ht).differentiableWithinAt,
      hf.congr fun _ ht ↦
        (hasDerivWithinAt_primitive_Icc hf ht).derivWithin (uniqueDiffOn_Icc hL _ ht)⟩

/-- Directional derivative of `potentialEnergy1D` at an `H¹(0, L)` admissible displacement `u`
along any test variation `v ∈ H¹(0, L)` with essentially bounded derivative equals
`firstVariation1D`. -/
theorem hasDerivAt_potentialEnergy1D {L μ uBar pBar : ℝ} {B u v : ℝ → ℝ} (hL : 0 ≤ L)
    (hB : ContinuousOn B (Icc 0 L)) (hu : IsAdmissibleDisplacement L uBar u)
    (hv : IsTestDisplacement L v)
    (hv_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv v x| ≤ M) :
    HasDerivAt (fun ε : ℝ ↦ potentialEnergy1D L μ pBar B (fun x ↦ u x + ε * v x))
      (firstVariation1D L μ pBar B u v) 0 := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [firstVariation1D_apply]
    simp only [intervalIntegral.integral_same, sub_zero]
    exact hasDerivAt_congr (((hasDerivAt_affine (u 0) (v 0) 0).const_mul pBar).neg)
      (fun ε ↦ by simp [potentialEnergy1D_apply]) (by ring)
  · rcases (isAdmissibleDisplacement_iff L uBar u).mp hu with ⟨hu_h1, _, δ, hδ, hu_ae⟩
    rcases (isTestDisplacement_iff L v).mp hv with ⟨hv_h1, _⟩
    obtain ⟨M₀, hv_ae₀⟩ := hv_bdd
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hv_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv v x| ≤ M :=
      hv_ae₀.mono fun _ hx ↦ hx.trans (le_max_left _ _)
    let r : ℝ := δ / (2 * (M + 1))
    have hr : 0 < r := by positivity
    let F : ℝ → ℝ → ℝ := fun ε x ↦
      neoHookeanGradDensity μ (deriv u x + ε * deriv v x) - B x * (u x + ε * v x)
    let F' : ℝ → ℝ → ℝ := fun ε x ↦
      piolaStress1D μ (1 + (deriv u x + ε * deriv v x)) * deriv v x - B x * v x
    have hu_lp := memIntervalH1_memLp_deriv hL_pos.le hu_h1
    have hv_lp := memIntervalH1_memLp_deriv hL_pos.le hv_h1
    have hBu_int : IntegrableOn (fun x ↦ B x * u x) (Ioo 0 L) volume :=
      ((hB.mul (h1R_cont hu_h1)).intervalIntegrable_of_Icc hL_pos.le).1.mono_set
        Ioo_subset_Ioc_self
    have hBv_int : IntegrableOn (fun x ↦ B x * v x) (Ioo 0 L) volume :=
      ((hB.mul (h1R_cont hv_h1)).intervalIntegrable_of_Icc hL_pos.le).1.mono_set
        Ioo_subset_Ioc_self
    have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (F ε) (volume.restrict (Ioc 0 L)) := by
      filter_upwards with ε
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hd_meas : AEStronglyMeasurable (fun x ↦ deriv u x + ε * deriv v x)
          (volume.restrict (Ioo 0 L)) :=
        hu_lp.aestronglyMeasurable.add (hv_lp.aestronglyMeasurable.const_mul ε)
      have hm_w : Measurable fun s : ℝ ↦ neoHookeanGradDensity μ s := by
        simp only [neoHookeanGradDensity_apply]; fun_prop
      have hgrad_meas : AEStronglyMeasurable
          (fun x ↦ neoHookeanGradDensity μ (deriv u x + ε * deriv v x))
          (volume.restrict (Ioo 0 L)) :=
        measurable_comp_aestronglyMeasurable
          (g := fun s : ℝ ↦ neoHookeanGradDensity μ s) hm_w hd_meas
      have hBuv_meas : AEStronglyMeasurable (fun x ↦ B x * (u x + ε * v x))
          (volume.restrict (Ioo 0 L)) :=
        ((hB.mul ((h1R_cont hu_h1).add
          (continuousOn_const.mul (h1R_cont hv_h1)))).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      exact hgrad_meas.sub hBuv_meas
    have hF0_int : Integrable (F 0) (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hW0 : Integrable (fun x ↦ neoHookeanGradDensity μ (deriv u x))
          (volume.restrict (Ioo 0 L)) :=
        integrableOn_neoHookeanGradDensity_of_adm (μ := μ) hL_pos.le hδ hu_h1 hu_ae
      have hBu : Integrable (fun x ↦ B x * u x) (volume.restrict (Ioo 0 L)) := hBu_int
      exact (hW0.sub hBu).congr (Eventually.of_forall fun x ↦ by simp [F])
    have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hm_p : Measurable (fun s : ℝ ↦ piolaStress1D μ (1 + s)) := by
        simp only [piolaStress1D_apply]; fun_prop
      have hp_meas : AEStronglyMeasurable
          (fun x ↦ piolaStress1D μ (1 + (deriv u x + 0 * deriv v x)) * deriv v x)
          (volume.restrict (Ioo 0 L)) :=
        (measurable_comp_aestronglyMeasurable
          (g := fun s : ℝ ↦ piolaStress1D μ (1 + s)) hm_p
          (hu_lp.aestronglyMeasurable.add (hv_lp.aestronglyMeasurable.const_mul 0))).mul
          hv_lp.aestronglyMeasurable
      exact hp_meas.sub hBv_int.aestronglyMeasurable
    let bound : ℝ → ℝ := fun x ↦
      |μ| * (1 + |deriv u x| + r * M + (δ / 2)⁻¹) * M + |B x * v x|
    have hbound_int : Integrable bound (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hu1 := hu_lp.integrable one_le_two
      have hc : Integrable (fun _ : ℝ ↦ (1 : ℝ) + r * M + (δ / 2)⁻¹)
          (volume.restrict (Ioo 0 L)) := integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have h1 : Integrable (fun x ↦ |μ| * (1 + |deriv u x| + r * M + (δ / 2)⁻¹) * M)
          (volume.restrict (Ioo 0 L)) := by
        have heq : (fun x ↦ |μ| * (1 + |deriv u x| + r * M + (δ / 2)⁻¹) * M) =
            fun x ↦ |μ| * (1 + r * M + (δ / 2)⁻¹ + ‖deriv u x‖) * M := by
          funext x; rw [Real.norm_eq_abs]; ring
        rw [heq]; exact ((hc.add hu1.norm).const_mul |μ|).mul_const M
      exact h1.add hBv_int.norm
    have hae_Ioo_to_Ioc : ∀ {P : ℝ → Prop},
        (∀ᵐ x ∂volume.restrict (Ioo 0 L), P x) → ∀ᵐ x ∂volume.restrict (Ioc 0 L), P x :=
      fun h ↦ by rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hbound_ae : ∀ᵐ x ∂volume.restrict (Ioc 0 L),
        ∀ ε ∈ Icc (-r) r, ‖F' ε x‖ ≤ bound x := by
      filter_upwards [hae_Ioo_to_Ioc hu_ae, hae_Ioo_to_Ioc hv_ae] with x hux hvx ε hε
      have hprod : |ε * deriv v x| ≤ δ / 2 := by
        rw [abs_mul]
        calc |ε| * |deriv v x| ≤ r * M := mul_le_mul (abs_le.mpr hε) hvx (abs_nonneg _) hr.le
          _ ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
          _ = δ / 2 := by dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]
      have hlam_ge : δ / 2 ≤ 1 + (deriv u x + ε * deriv v x) := by
        linarith [(abs_le.mp hprod).1]
      have hlam_pos : 0 < 1 + (deriv u x + ε * deriv v x) := (half_pos hδ).trans_le hlam_ge
      have hinv : |(1 + (deriv u x + ε * deriv v x))⁻¹| ≤ (δ / 2)⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hlam_pos)]
        exact inv_anti₀ (half_pos hδ) hlam_ge
      have hP_le : |piolaStress1D μ (1 + (deriv u x + ε * deriv v x))| ≤
          |μ| * (1 + |deriv u x| + r * M + (δ / 2)⁻¹) := by
        rw [piolaStress1D_apply, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |1 + (deriv u x + ε * deriv v x) - (1 + (deriv u x + ε * deriv v x))⁻¹|
            ≤ |1 + (deriv u x + ε * deriv v x)| +
                |(1 + (deriv u x + ε * deriv v x))⁻¹| := abs_sub _ _
          _ ≤ 1 + |deriv u x| + |ε * deriv v x| + (δ / 2)⁻¹ := by
              have ha1 : |1 + deriv u x| ≤ 1 + |deriv u x| := by
                simpa [abs_one] using abs_add_le (1 : ℝ) (deriv u x)
              have ha2 : |1 + (deriv u x + ε * deriv v x)| ≤
                  |1 + deriv u x| + |ε * deriv v x| := by
                rw [show 1 + (deriv u x + ε * deriv v x) = (1 + deriv u x) + ε * deriv v x by ring]
                exact abs_add_le _ _
              linarith
          _ ≤ 1 + |deriv u x| + r * M + (δ / 2)⁻¹ := by
              have hpm : |ε * deriv v x| ≤ r * M := by
                rw [abs_mul]; exact mul_le_mul (abs_le.mpr hε) hvx (abs_nonneg _) hr.le
              linarith
      rw [Real.norm_eq_abs]
      calc |piolaStress1D μ (1 + (deriv u x + ε * deriv v x)) * deriv v x - B x * v x|
          ≤ |piolaStress1D μ (1 + (deriv u x + ε * deriv v x))| * |deriv v x| + |B x * v x| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ |μ| * (1 + |deriv u x| + r * M + (δ / 2)⁻¹) * M + |B x * v x| := by gcongr
    have hderiv_ae : ∀ᵐ x ∂volume.restrict (Ioc 0 L),
        ∀ ε ∈ Icc (-r) r, HasDerivAt (fun s ↦ F s x) (F' ε x) ε := by
      filter_upwards [hae_Ioo_to_Ioc hu_ae, hae_Ioo_to_Ioc hv_ae] with x hux hvx ε hε
      have hprod : |ε * deriv v x| ≤ δ / 2 := by
        rw [abs_mul]
        calc |ε| * |deriv v x| ≤ r * M := mul_le_mul (abs_le.mpr hε) hvx (abs_nonneg _) hr.le
          _ ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
          _ = δ / 2 := by dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]
      have hpos_ε : 0 < 1 + (deriv u x + ε * deriv v x) := by linarith [(abs_le.mp hprod).1]
      have h1 := hasDerivAt_affine (deriv u x) (deriv v x) ε
      have h2 := (hasDerivAt_affine (u x) (v x) ε).const_mul (B x)
      exact hasDerivAt_congr (((hasDerivAt_neoHookeanGradDensity hpos_ε).comp ε h1).sub h2)
        (fun _ ↦ by simp [F]) rfl
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc 0 L)) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-r) r)
      (bound := bound) (Icc_mem_nhds (by linarith) hr) hF_meas hF0_int hF'0_meas hbound_ae
      hbound_int hderiv_ae).2
    have hmain' : HasDerivAt (fun ε ↦ ∫ x in (0 : ℝ)..L, F ε x) (∫ x in (0 : ℝ)..L, F' 0 x) 0 :=
      hasDerivAt_congr hmain (fun ε ↦ intervalIntegral.integral_of_le hL_pos.le)
        (intervalIntegral.integral_of_le hL_pos.le).symm
    have hint_P := intervalIntegrable_of_integrableOn_Ioo hL_pos.le
      (integrableOn_piolaStress_mul_of_adm (μ := μ) hL_pos.le hδ hu_h1 hu_ae hv_h1)
    have hint_B := intervalIntegrable_of_integrableOn_Ioo hL_pos.le hBv_int
    have hF'0_eq : (∫ x in (0 : ℝ)..L, F' 0 x) =
        (∫ x in (0 : ℝ)..L, piolaStress1D μ (1 + deriv u x) * deriv v x) -
          ∫ x in (0 : ℝ)..L, B x * v x := by
      have h0 : ∀ x, F' 0 x = piolaStress1D μ (1 + deriv u x) * deriv v x - B x * v x :=
        fun x ↦ by simp [F']
      simp only [h0, intervalIntegral.integral_sub hint_P hint_B]
    have htot := hmain'.sub ((hasDerivAt_affine (u L) (v L) 0).const_mul pBar)
    refine hasDerivAt_congr htot (fun ε ↦ ?_) ?_
    · simp only [potentialEnergy1D_apply]
      congr 1
      refine integral_congr_ae_Ioo hL_pos.le ?_
      filter_upwards [memIntervalH1_ae_deriv_linear hL_pos.le hu_h1 hv_h1 1 ε] with x hdx
      simp only [one_mul] at hdx
      simp [F, hdx]
    · rw [hF'0_eq, firstVariation1D_apply]

/-- Directional derivative of `firstVariation1D` with respect to `u` along a test variation `w`
with essentially bounded derivative equals `secondVariation1D`. -/
theorem hasDerivAt_firstVariation1D {L μ uBar pBar : ℝ} {B u v w : ℝ → ℝ} (hL : 0 ≤ L)
    (hu : IsAdmissibleDisplacement L uBar u) (hv : IsTestDisplacement L v)
    (hw : IsTestDisplacement L w)
    (hw_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv w x| ≤ M) :
    HasDerivAt (fun ε : ℝ ↦ firstVariation1D L μ pBar B (fun x ↦ u x + ε * w x) v)
      (secondVariation1D L μ u v w) 0 := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [secondVariation1D_apply]
    simp only [intervalIntegral.integral_same]
    exact hasDerivAt_congr (hasDerivAt_const (0 : ℝ) (-pBar * v 0))
      (fun ε ↦ by simp [firstVariation1D_apply]) rfl
  · rcases (isAdmissibleDisplacement_iff L uBar u).mp hu with ⟨hu_h1, _, δ, hδ, hu_ae⟩
    rcases (isTestDisplacement_iff L v).mp hv with ⟨hv_h1, _⟩
    rcases (isTestDisplacement_iff L w).mp hw with ⟨hw_h1, _⟩
    obtain ⟨M₀, hw_ae₀⟩ := hw_bdd
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hw_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv w x| ≤ M :=
      hw_ae₀.mono fun _ hx ↦ hx.trans (le_max_left _ _)
    let r : ℝ := δ / (2 * (M + 1))
    have hr : 0 < r := by positivity
    let G : ℝ → ℝ → ℝ := fun ε x ↦
      piolaStress1D μ (1 + (deriv u x + ε * deriv w x)) * deriv v x
    let G' : ℝ → ℝ → ℝ := fun ε x ↦
      μ * (1 + ((1 + (deriv u x + ε * deriv w x)) ^ 2)⁻¹) * deriv v x * deriv w x
    have hu_lp := memIntervalH1_memLp_deriv hL_pos.le hu_h1
    have hv_lp := memIntervalH1_memLp_deriv hL_pos.le hv_h1
    have hw_lp := memIntervalH1_memLp_deriv hL_pos.le hw_h1
    have hm_p : Measurable (fun s : ℝ ↦ piolaStress1D μ (1 + s)) := by
      simp only [piolaStress1D_apply]; fun_prop
    have hm_d : Measurable fun s : ℝ ↦ μ * (1 + ((1 + s) ^ 2)⁻¹) := by fun_prop
    have hG_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (G ε) (volume.restrict (Ioc 0 L)) := by
      filter_upwards with ε
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (measurable_comp_aestronglyMeasurable hm_p
        (hu_lp.aestronglyMeasurable.add (hw_lp.aestronglyMeasurable.const_mul ε))).mul
        hv_lp.aestronglyMeasurable
    have hG0_int : Integrable (G 0) (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have h0 := integrableOn_piolaStress_mul_of_adm (μ := μ) hL_pos.le hδ hu_h1 hu_ae hv_h1
      exact h0.congr_fun (fun _ _ ↦ by simp [G]) measurableSet_Ioo
    have hG'0_meas : AEStronglyMeasurable (G' 0) (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hm : AEStronglyMeasurable
          (fun x ↦ μ * (1 + ((1 + (deriv u x + 0 * deriv w x)) ^ 2)⁻¹))
          (volume.restrict (Ioo 0 L)) :=
        measurable_comp_aestronglyMeasurable
          (g := fun s : ℝ ↦ μ * (1 + ((1 + s) ^ 2)⁻¹)) hm_d
          (hu_lp.aestronglyMeasurable.add (hw_lp.aestronglyMeasurable.const_mul 0))
      exact (hm.mul hv_lp.aestronglyMeasurable).mul hw_lp.aestronglyMeasurable
    let bound : ℝ → ℝ := fun x ↦ |μ| * (1 + ((δ / 2) ^ 2)⁻¹) * M * |deriv v x|
    have hbound_int : Integrable bound (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hv_lp.integrable one_le_two).abs.const_mul _
    have hae_Ioo_to_Ioc : ∀ {P : ℝ → Prop},
        (∀ᵐ x ∂volume.restrict (Ioo 0 L), P x) → ∀ᵐ x ∂volume.restrict (Ioc 0 L), P x :=
      fun h ↦ by rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hbound_ae : ∀ᵐ x ∂volume.restrict (Ioc 0 L),
        ∀ ε ∈ Icc (-r) r, ‖G' ε x‖ ≤ bound x := by
      filter_upwards [hae_Ioo_to_Ioc hu_ae, hae_Ioo_to_Ioc hw_ae] with x hux hwx ε hε
      have hprod : |ε * deriv w x| ≤ δ / 2 := by
        rw [abs_mul]
        calc |ε| * |deriv w x|
            ≤ r * M := mul_le_mul (abs_le.mpr hε) hwx (abs_nonneg _) hr.le
          _ ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
          _ = δ / 2 := by dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]
      have hlam_ge : δ / 2 ≤ 1 + (deriv u x + ε * deriv w x) := by linarith [(abs_le.mp hprod).1]
      have hlam_sq : (δ / 2) ^ 2 ≤ (1 + (deriv u x + ε * deriv w x)) ^ 2 := by
        nlinarith [half_pos hδ]
      have hinv : ((1 + (deriv u x + ε * deriv w x)) ^ 2)⁻¹ ≤ ((δ / 2) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (half_pos hδ)) hlam_sq
      have hm_le : |μ * (1 + ((1 + (deriv u x + ε * deriv w x)) ^ 2)⁻¹)| ≤
          |μ| * (1 + ((δ / 2) ^ 2)⁻¹) := by
        rw [abs_mul, abs_of_nonneg (by positivity :
          0 ≤ 1 + ((1 + (deriv u x + ε * deriv w x)) ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      rw [Real.norm_eq_abs]
      dsimp only [G', bound]
      rw [abs_mul, abs_mul]
      calc |μ * (1 + ((1 + (deriv u x + ε * deriv w x)) ^ 2)⁻¹)| * |deriv v x| * |deriv w x|
          ≤ (|μ| * (1 + ((δ / 2) ^ 2)⁻¹)) * |deriv v x| * M := by gcongr
        _ = |μ| * (1 + ((δ / 2) ^ 2)⁻¹) * M * |deriv v x| := by ring
    have hderiv_ae : ∀ᵐ x ∂volume.restrict (Ioc 0 L),
        ∀ ε ∈ Icc (-r) r, HasDerivAt (fun s ↦ G s x) (G' ε x) ε := by
      filter_upwards [hae_Ioo_to_Ioc hu_ae, hae_Ioo_to_Ioc hw_ae] with x hux hwx ε hε
      have hprod : |ε * deriv w x| ≤ δ / 2 := by
        rw [abs_mul]
        calc |ε| * |deriv w x|
            ≤ r * M := mul_le_mul (abs_le.mpr hε) hwx (abs_nonneg _) hr.le
          _ ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
          _ = δ / 2 := by dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]
      have hpos_ε : 0 < 1 + (deriv u x + ε * deriv w x) := by linarith [(abs_le.mp hprod).1]
      have h1 := hasDerivAt_affine (deriv u x) (deriv w x) ε
      have hd := ((hasDerivAt_piolaStress1D_one_add (μ := μ) hpos_ε).comp ε h1).mul_const
        (deriv v x)
      exact hasDerivAt_congr hd (fun _ ↦ rfl) (by simp only [G']; ring)
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc 0 L)) (F := G) (F' := G') (x₀ := (0 : ℝ)) (s := Icc (-r) r)
      (bound := bound) (Icc_mem_nhds (by linarith) hr) hG_meas hG0_int hG'0_meas hbound_ae
      hbound_int hderiv_ae).2
    have hmain' : HasDerivAt (fun ε ↦ ∫ x in (0 : ℝ)..L, G ε x)
        (∫ x in (0 : ℝ)..L, G' 0 x) 0 :=
      hasDerivAt_congr hmain (fun ε ↦ intervalIntegral.integral_of_le hL_pos.le)
        (intervalIntegral.integral_of_le hL_pos.le).symm
    have htot := (hmain'.sub (hasDerivAt_const (0 : ℝ) (∫ x in (0 : ℝ)..L, B x * v x))).sub
      (hasDerivAt_const (0 : ℝ) (pBar * v L))
    refine hasDerivAt_congr htot (fun ε ↦ ?_) ?_
    · simp only [firstVariation1D_apply]
      congr 2
      refine integral_congr_ae_Ioo hL_pos.le ?_
      filter_upwards [memIntervalH1_ae_deriv_linear hL_pos.le hu_h1 hw_h1 1 ε] with x hdx
      simp only [one_mul] at hdx
      simp [G, hdx]
    · rw [sub_zero, sub_zero, secondVariation1D_apply]
      refine integral_congr_Ioo hL_pos.le fun x _ ↦ ?_
      simp [G']

/-- Symmetry of the second variation bilinear form in the test variations `v` and `w`. -/
theorem secondVariation1D_symm (L μ : ℝ) (u v w : ℝ → ℝ) :
    secondVariation1D L μ u v w = secondVariation1D L μ u w v := by
  rw [secondVariation1D_apply, secondVariation1D_apply]; congr 1 with x; ring

/-- Nonnegativity of the quadratic second variation for `L ≥ 0` and `μ ≥ 0`. -/
theorem secondVariation1D_self_nonneg {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (u v : ℝ → ℝ) :
    0 ≤ secondVariation1D L μ u v v := by
  rw [secondVariation1D_apply]
  refine intervalIntegral.integral_nonneg hL fun x _ ↦ ?_
  have hmod : 0 ≤ μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) := by positivity
  simpa only [mul_assoc] using mul_nonneg hmod (mul_self_nonneg (deriv v x))

/-- For `L > 0` and `μ > 0`, the quadratic second variation at an admissible displacement `u` on
`[0, L]` vanishes on an `H¹(0, L)` test variation `v` if and only if `v` vanishes everywhere on
`[0, L]`. -/
theorem secondVariation1D_self_eq_zero_iff {L μ uBar : ℝ} {u v : ℝ → ℝ} (hL : 0 < L)
    (hμ : 0 < μ) (hu : IsAdmissibleDisplacement L uBar u) (hv : IsTestDisplacement L v) :
    secondVariation1D L μ u v v = 0 ↔ ∀ x ∈ Icc 0 L, v x = 0 := by
  rcases (isAdmissibleDisplacement_iff L uBar u).mp hu with ⟨hu_h1, _, δ, hδ, hu_ae⟩
  rcases (isTestDisplacement_iff L v).mp hv with ⟨hv_h1, hv0⟩
  let g : ℝ → ℝ := fun x ↦ μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) * deriv v x * deriv v x
  constructor
  · intro hzero
    rw [secondVariation1D_apply, intervalIntegral.integral_of_le hL.le] at hzero
    have hu_lp := memIntervalH1_memLp_deriv hL.le hu_h1
    have hv_lp := memIntervalH1_memLp_deriv hL.le hv_h1
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hm_d : Measurable fun s : ℝ ↦ μ * (1 + ((1 + s) ^ 2)⁻¹) := by fun_prop
      exact ((measurable_comp_aestronglyMeasurable hm_d hu_lp.aestronglyMeasurable).mul
        hv_lp.aestronglyMeasurable).mul hv_lp.aestronglyMeasurable
    have hg_bound : Integrable (fun x ↦ μ * (1 + (δ ^ 2)⁻¹) * (deriv v x) ^ 2)
        (volume.restrict (Ioc 0 L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hv_lp.integrable_sq.const_mul _
    have hg_int : Integrable g (volume.restrict (Ioc 0 L)) := by
      refine hg_bound.mono' hg_meas ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [hu_ae] with x hux
      have hsq : δ ^ 2 ≤ (1 + deriv u x) ^ 2 := by nlinarith
      have hinv : ((1 + deriv u x) ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hδ) hsq
      have hg_nn : 0 ≤ g x := by
        have hmod : 0 ≤ μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) := by positivity
        simpa only [g, mul_assoc] using mul_nonneg hmod (mul_self_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
      calc g x = μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) * (deriv v x) ^ 2 := by dsimp [g]; ring
        _ ≤ μ * (1 + (δ ^ 2)⁻¹) * (deriv v x) ^ 2 := by gcongr
    have hg_ae : g =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.zero_apply]
          have hmod : 0 ≤ μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) := by positivity
          simpa only [g, mul_assoc] using mul_nonneg hmod (mul_self_nonneg _)) hg_int).mp hzero
    have hv'_ae : deriv v =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
      rw [Filter.EventuallyEq, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hg_ae
      filter_upwards [hg_ae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      have hpos : 0 < μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) := by positivity
      have hmul : (μ * (1 + ((1 + deriv u x) ^ 2)⁻¹)) * (deriv v x * deriv v x) = 0 := by
        simpa only [g, mul_assoc] using hx
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne')
    have hzero_on :=
      memIntervalH1_eqOn_of_ae_deriv_eq hL.le hv_h1 ((TauCeti.isInH1Interval_zero 0 L))
      (by simpa using hv0)
      (by
        filter_upwards [hv'_ae] with x hx
        simp only [Pi.zero_apply] at hx
        change deriv v x = deriv (fun _ : ℝ ↦ (0 : ℝ)) x
        rw [hx, deriv_const])
    exact fun x hx ↦ hzero_on hx
  · intro hv_zero
    rw [secondVariation1D_apply]
    refine (integral_congr_Ioo hL.le fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    have hloc : v =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ hv_zero y hy
    rw [hloc.deriv_eq, deriv_const]
    ring

/-- Strict positivity of the quadratic second variation on any nonzero test variation `v`. -/
theorem secondVariation1D_self_pos {L μ uBar : ℝ} {u v : ℝ → ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hu : IsAdmissibleDisplacement L uBar u) (hv : IsTestDisplacement L v)
    (hne : ∃ x ∈ Icc 0 L, v x ≠ 0) :
    0 < secondVariation1D L μ u v v := by
  refine (secondVariation1D_self_nonneg hL.le hμ.le u v).lt_of_ne' fun hzero ↦ ?_
  obtain ⟨x, hx, hvx⟩ := hne
  exact hvx ((secondVariation1D_self_eq_zero_iff hL hμ hu hv).mp hzero x hx)

/-- Strict convexity of `potentialEnergy1D` along interior convex combinations of distinct
admissible displacements in `H¹(0, L)`. -/
theorem potentialEnergy1D_combo_lt {L μ uBar pBar t : ℝ} {B u₁ u₂ : ℝ → ℝ} (hL : 0 < L)
    (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (hu₁ : IsAdmissibleDisplacement L uBar u₁) (hu₂ : IsAdmissibleDisplacement L uBar u₂)
    (hne : ∃ x ∈ Icc 0 L, u₁ x ≠ u₂ x) (ht : t ∈ Ioo (0 : ℝ) 1) :
    potentialEnergy1D L μ pBar B (fun x ↦ (1 - t) * u₁ x + t * u₂ x) <
      (1 - t) * potentialEnergy1D L μ pBar B u₁ + t * potentialEnergy1D L μ pBar B u₂ := by
  rcases (isAdmissibleDisplacement_iff L uBar u₁).mp hu₁ with ⟨h1_h1, h1_0, δ₁, hδ₁, h1_ae⟩
  rcases (isAdmissibleDisplacement_iff L uBar u₂).mp hu₂ with ⟨h2_h1, h2_0, δ₂, hδ₂, h2_ae⟩
  have ha : 0 < 1 - t := sub_pos.mpr ht.2
  have hb : 0 < t := ht.1
  have hab : (1 - t) + t = 1 := sub_add_cancel 1 t
  let m : ℝ → ℝ := fun x ↦ (1 - t) * u₁ x + t * u₂ x
  have hm_h1 : H1R L m := h1R_add (h1R_smul h1_h1 (1 - t)) (h1R_smul h2_h1 t)
  have hm_d_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), deriv m x =
    (1 - t) * deriv u₁ x + t * deriv u₂ x :=
    memIntervalH1_ae_deriv_linear hL.le h1_h1 h2_h1 (1 - t) t
  have hm_pos_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), min δ₁ δ₂ ≤ 1 + deriv m x := by
    filter_upwards [h1_ae, h2_ae, hm_d_ae] with x h1x h2x hmd
    have hid : 1 + deriv m x = (1 - t) * (1 + deriv u₁ x) + t * (1 + deriv u₂ x) := by
      rw [hmd]; ring
    rw [hid]
    calc min δ₁ δ₂ = (1 - t) * min δ₁ δ₂ + t * min δ₁ δ₂ := by ring
      _ ≤ (1 - t) * (1 + deriv u₁ x) + t * (1 + deriv u₂ x) := by
        gcongr
        · exact (min_le_left _ _).trans h1x
        · exact (min_le_right _ _).trans h2x
  let f₁ : ℝ → ℝ := fun x ↦ neoHookeanGradDensity μ (deriv u₁ x) - B x * u₁ x
  let f₂ : ℝ → ℝ := fun x ↦ neoHookeanGradDensity μ (deriv u₂ x) - B x * u₂ x
  let fc : ℝ → ℝ := fun x ↦ neoHookeanGradDensity μ (deriv m x) - B x * m x
  have hiB1 : IntegrableOn (fun x ↦ B x * u₁ x) (Ioo 0 L) volume :=
    ((hB.mul (h1R_cont h1_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set Ioo_subset_Ioc_self
  have hiB2 : IntegrableOn (fun x ↦ B x * u₂ x) (Ioo 0 L) volume :=
    ((hB.mul (h1R_cont h2_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set Ioo_subset_Ioc_self
  have hiBm : IntegrableOn (fun x ↦ B x * m x) (Ioo 0 L) volume :=
    ((hB.mul (h1R_cont hm_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set Ioo_subset_Ioc_self
  have hf₁_int : IntegrableOn f₁ (Ioo 0 L) volume :=
    (integrableOn_neoHookeanGradDensity_of_adm (μ := μ) hL.le hδ₁ h1_h1 h1_ae).sub hiB1
  have hf₂_int : IntegrableOn f₂ (Ioo 0 L) volume :=
    (integrableOn_neoHookeanGradDensity_of_adm (μ := μ) hL.le hδ₂ h2_h1 h2_ae).sub hiB2
  have hfc_int : IntegrableOn fc (Ioo 0 L) volume :=
    (integrableOn_neoHookeanGradDensity_of_adm (μ := μ) hL.le (lt_min hδ₁ hδ₂) hm_h1 hm_pos_ae).sub
      hiBm
  let Δ : ℝ → ℝ := fun x ↦ (1 - t) * f₁ x + t * f₂ x - fc x
  have hΔ_int : IntegrableOn Δ (Ioo 0 L) volume :=
    ((hf₁_int.const_mul (1 - t)).add (hf₂_int.const_mul t)).sub hfc_int
  have hconv := strictConvexOn_neoHookeanGradDensity hμ
  have hΔ_eq : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      Δ x = (1 - t) * neoHookeanGradDensity μ (deriv u₁ x) +
        t * neoHookeanGradDensity μ (deriv u₂ x) -
        neoHookeanGradDensity μ ((1 - t) * deriv u₁ x + t * deriv u₂ x) := by
    filter_upwards [hm_d_ae] with x hmd; simp only [Δ, f₁, f₂, fc, m, hmd]; ring
  have hΔ_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ Δ x := by
    filter_upwards [h1_ae, h2_ae, hΔ_eq] with x h1x h2x hdeq
    rw [hdeq]
    have hle := hconv.convexOn.2 (by simp; linarith : deriv u₁ x ∈ Ioi (-1 : ℝ))
      (by simp; linarith : deriv u₂ x ∈ Ioi (-1 : ℝ)) ha.le hb.le hab
    simp only [smul_eq_mul] at hle; linarith
  have hΔ_int_pos : 0 < ∫ x in Ioo 0 L, Δ x := by
    refine (MeasureTheory.integral_nonneg_of_ae hΔ_nn).lt_of_ne' fun hz ↦ ?_
    have hΔ_zero : Δ =ᵐ[volume.restrict (Ioo 0 L)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp hz
    have hd_eq : ∀ᵐ x ∂volume.restrict (Ioo 0 L), deriv u₁ x = deriv u₂ x := by
      filter_upwards [h1_ae, h2_ae, hΔ_eq, hΔ_zero] with x h1x h2x hdeq hd0
      by_contra hne_d
      have hlt := hconv.2 (by simp; linarith : deriv u₁ x ∈ Ioi (-1 : ℝ))
        (by simp; linarith : deriv u₂ x ∈ Ioi (-1 : ℝ)) hne_d ha hb hab
      simp only [smul_eq_mul] at hlt
      have hd0' : Δ x = 0 := hd0
      rw [hd0'] at hdeq; linarith
    obtain ⟨x, hx, hux⟩ :=
      hne
    exact hux (memIntervalH1_eqOn_of_ae_deriv_eq hL.le h1_h1 h2_h1 (by rw [h1_0, h2_0]) hd_eq hx)
  have hE1 : potentialEnergy1D L μ pBar B u₁ = (∫ x in Ioo 0 L, f₁ x) - pBar * u₁ L := by
    rw [potentialEnergy1D_apply, intervalIntegral.integral_of_le hL.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hE2 : potentialEnergy1D L μ pBar B u₂ = (∫ x in Ioo 0 L, f₂ x) - pBar * u₂ L := by
    rw [potentialEnergy1D_apply, intervalIntegral.integral_of_le hL.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hEm : potentialEnergy1D L μ pBar B m = (∫ x in Ioo 0 L, fc x) - pBar * m L := by
    rw [potentialEnergy1D_apply, intervalIntegral.integral_of_le hL.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint_lin : (∫ x in Ioo 0 L, Δ x) =
      (1 - t) * (∫ x in Ioo 0 L, f₁ x) + t * (∫ x in Ioo 0 L, f₂ x) -
        ∫ x in Ioo 0 L, fc x := by
    have hsub : (∫ x in Ioo 0 L, Δ x) =
        (∫ x in Ioo 0 L, ((1 - t) * f₁ x + t * f₂ x)) - ∫ x in Ioo 0 L, fc x :=
      integral_sub ((hf₁_int.const_mul (1 - t)).add (hf₂_int.const_mul t)) hfc_int
    have hadd : (∫ x in Ioo 0 L, ((1 - t) * f₁ x + t * f₂ x)) =
        (∫ x in Ioo 0 L, (1 - t) * f₁ x) + ∫ x in Ioo 0 L, t * f₂ x :=
      integral_add (hf₁_int.const_mul (1 - t)) (hf₂_int.const_mul t)
    rw [hsub, hadd, integral_const_mul, integral_const_mul]
  change potentialEnergy1D L μ pBar B m < _
  rw [hE1, hE2, hEm]; dsimp only [m]; linarith

/-- Subgradient lower bound for `potentialEnergy1D`: the energy increment from `u` to `w` is
bounded below by `firstVariation1D` along `w - u`. -/
theorem firstVariation1D_le_potentialEnergy1D_sub {L μ uBar pBar : ℝ} {B u w : ℝ → ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (hu : IsAdmissibleDisplacement L uBar u) (hw : IsAdmissibleDisplacement L uBar w) :
    firstVariation1D L μ pBar B u (fun x ↦ w x - u x) ≤
      potentialEnergy1D L μ pBar B w - potentialEnergy1D L μ pBar B u := by
  rcases (isAdmissibleDisplacement_iff L uBar u).mp hu with ⟨hu_h1, _, δu, hδu, hu_ae⟩
  rcases (isAdmissibleDisplacement_iff L uBar w).mp hw with ⟨hw_h1, _, δw, hδw, hw_ae⟩
  let d : ℝ → ℝ := fun x ↦ w x - u x
  have hd_h1 : H1R L d := h1R_sub hw_h1 hu_h1
  have hd_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), deriv d x = deriv w x - deriv u x := by
    filter_upwards [memIntervalH1_ae_deriv_linear hL.le hw_h1 hu_h1 1 (-1)] with x hx
    simpa [d, sub_eq_add_neg] using hx
  let R : ℝ → ℝ := fun x ↦
    neoHookeanGradDensity μ (deriv w x) - neoHookeanGradDensity μ (deriv u x) -
      piolaStress1D μ (1 + deriv u x) * (deriv w x - deriv u x)
  have hWu := integrableOn_neoHookeanGradDensity_of_adm (μ := μ) hL.le hδu hu_h1 hu_ae
  have hWw := integrableOn_neoHookeanGradDensity_of_adm (μ := μ) hL.le hδw hw_h1 hw_ae
  have hPd : IntegrableOn (fun x ↦ piolaStress1D μ (1 + deriv u x) * deriv d x)
      (Ioo 0 L) volume :=
    integrableOn_piolaStress_mul_of_adm (μ := μ) hL.le hδu hu_h1 hu_ae hd_h1
  have hPdiff : IntegrableOn (fun x ↦ piolaStress1D μ (1 + deriv u x) * (deriv w x - deriv u x))
      (Ioo 0 L) volume :=
    hPd.congr_fun_ae (hd_ae.mono fun x hx ↦ by dsimp; rw [hx])
  have hR_int : IntegrableOn R (Ioo 0 L) volume := (hWw.sub hWu).sub hPdiff
  have hR_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ R x := by
    filter_upwards [hu_ae, hw_ae] with x hux hwx
    have h := neoHookeanGradDensity_ge_linear hμ (hδu.trans_le hux) (hδw.trans_le hwx)
    simp only [R]; linarith
  have hR_nonneg : 0 ≤ ∫ x in Ioo 0 L, R x := MeasureTheory.integral_nonneg_of_ae hR_nn
  have hiBu : IntegrableOn (fun x ↦ B x * u x) (Ioo 0 L) volume :=
    ((hB.mul (h1R_cont hu_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set Ioo_subset_Ioc_self
  have hiBw : IntegrableOn (fun x ↦ B x * w x) (Ioo 0 L) volume :=
    ((hB.mul (h1R_cont hw_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set Ioo_subset_Ioc_self
  have hEu : potentialEnergy1D L μ pBar B u =
      (∫ x in Ioo 0 L, neoHookeanGradDensity μ (deriv u x)) -
        (∫ x in Ioo 0 L, B x * u x) - pBar * u L := by
    rw [potentialEnergy1D_apply, intervalIntegral.integral_of_le hL.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_sub hWu hiBu]
  have hEw : potentialEnergy1D L μ pBar B w =
      (∫ x in Ioo 0 L, neoHookeanGradDensity μ (deriv w x)) -
        (∫ x in Ioo 0 L, B x * w x) - pBar * w L := by
    rw [potentialEnergy1D_apply, intervalIntegral.integral_of_le hL.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_sub hWw hiBw]
  have hfv : firstVariation1D L μ pBar B u d =
      (∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv w x - deriv u x)) -
        ((∫ x in Ioo 0 L, B x * w x) - (∫ x in Ioo 0 L, B x * u x)) - pBar * (w L - u L) := by
    rw [firstVariation1D_apply]
    have h1 : (∫ x in (0 : ℝ)..L, piolaStress1D μ (1 + deriv u x) * deriv d x) =
        ∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv w x - deriv u x) := by
      rw [intervalIntegral.integral_of_le hL.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact integral_congr_ae (hd_ae.mono fun x hx ↦ by dsimp; rw [hx])
    have h2 : (∫ x in (0 : ℝ)..L, B x * d x) =
        (∫ x in Ioo 0 L, B x * w x) - (∫ x in Ioo 0 L, B x * u x) := by
      rw [intervalIntegral.integral_of_le hL.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← integral_sub hiBw hiBu]
      congr 1; funext x; dsimp [d]; ring
    rw [h1, h2]
  have hR_split : (∫ x in Ioo 0 L, R x) =
      (∫ x in Ioo 0 L, neoHookeanGradDensity μ (deriv w x)) -
        (∫ x in Ioo 0 L, neoHookeanGradDensity μ (deriv u x)) -
        ∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv w x - deriv u x) := by
    have hsub1 := integral_sub (hWw.sub hWu) hPdiff
    have hsub2 := integral_sub hWw hWu
    exact hsub1.trans (congrArg (· - _) hsub2)
  change firstVariation1D L μ pBar B u d ≤ _
  rw [hEu, hEw, hfv]; linarith

/-- Any weak solution `u` on `[0, L]` minimizes `potentialEnergy1D` among all admissible
displacements `w`, with strict inequality whenever `w` differs from `u` at some point of
`[0, L]`. -/
theorem potentialEnergy1D_lt_of_isWeakSolution1D {L μ uBar pBar : ℝ} {B u w : ℝ → ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (hu : IsWeakSolution1D L μ uBar pBar B u) (hw : IsAdmissibleDisplacement L uBar w)
    (hne : ∃ x ∈ Icc 0 L, w x ≠ u x) :
    potentialEnergy1D L μ pBar B u < potentialEnergy1D L μ pBar B w := by
  have hu_adm := ((isWeakSolution1D_iff L μ uBar pBar B u).mp hu).1
  rcases (isAdmissibleDisplacement_iff L uBar u).mp hu_adm with ⟨hu_h1, hu0, δu, hδu, hu_ae⟩
  rcases (isAdmissibleDisplacement_iff L uBar w).mp hw with ⟨hw_h1, hw0, δw, hδw, hw_ae⟩
  let m : ℝ → ℝ := fun x ↦ (1 - (1 / 2 : ℝ)) * u x + (1 / 2 : ℝ) * w x
  have hm_h1 : H1R L m := h1R_add (h1R_smul hu_h1 _) (h1R_smul hw_h1 _)
  have hm0 : m 0 = uBar := by simp only [m, hu0, hw0]; ring
  have hm_pos_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), min δu δw ≤ 1 + deriv m x := by
    filter_upwards [hu_ae, hw_ae,
        memIntervalH1_ae_deriv_linear hL.le hu_h1 hw_h1 (1 - 1 / 2) (1 / 2)]
      with x hux hwx hdm
    have hid : 1 + deriv m x = (1 - (1 / 2 : ℝ)) * (1 + deriv u x) + (1 / 2) * (1 + deriv w x) := by
      rw [hdm]; ring
    have h1 : min δu δw ≤ 1 + deriv u x := (min_le_left _ _).trans hux
    have h2 : min δu δw ≤ 1 + deriv w x := (min_le_right _ _).trans hwx
    linarith
  have hm_adm : IsAdmissibleDisplacement L uBar m :=
    (isAdmissibleDisplacement_iff L uBar m).mpr ⟨hm_h1, hm0, min δu δw, lt_min hδu hδw, hm_pos_ae⟩
  have hfv_mid : firstVariation1D L μ pBar B u (fun x ↦ m x - u x) = 0 :=
    ((isWeakSolution1D_iff L μ uBar pBar B u).mp hu).2 _
      ((isTestDisplacement_iff L _).mpr ⟨h1R_sub hm_h1 hu_h1, by simp [hm0, hu0]⟩)
  have hle_mid := firstVariation1D_le_potentialEnergy1D_sub (pBar := pBar) hL hμ hB hu_adm hm_adm
  rw [hfv_mid] at hle_mid
  obtain ⟨x₀, hx₀, hne₀⟩ := hne
  have hcombo : potentialEnergy1D L μ pBar B m <
      (1 - (1 / 2 : ℝ)) * potentialEnergy1D L μ pBar B u +
        (1 / 2 : ℝ) * potentialEnergy1D L μ pBar B w :=
    potentialEnergy1D_combo_lt (B := B) (pBar := pBar) (t := (1 / 2 : ℝ)) hL hμ hB
      hu_adm hw ⟨x₀, hx₀, hne₀.symm⟩ ⟨by norm_num, by norm_num⟩
  linarith

private theorem sq_integral_abs_mul_le_of_memLp {a b : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    (∫ x in Ioo a b, |f x * g x|) ^ 2 ≤ (∫ x in Ioo a b, f x ^ 2) * (∫ x in Ioo a b, g x ^ 2) := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) (volume.restrict (Ioo a b)) := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) (volume.restrict (Ioo a b)) := hg.integrable_sq
  have hfg : Integrable (fun x ↦ |f x * g x|) (volume.restrict (Ioo a b)) :=
    (hf.integrable_mul hg).abs
  set A := ∫ x in Ioo a b, f x ^ 2
  set C := ∫ x in Ioo a b, g x ^ 2
  set M := ∫ x in Ioo a b, |f x * g x|
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * M + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in Ioo a b, (t * |f x| - |g x|) ^ 2 :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp : ∀ x, (t * |f x| - |g x|) ^ 2 =
        t ^ 2 * (f x ^ 2) - 2 * t * |f x * g x| + g x ^ 2 := fun x ↦ by
      rw [abs_mul]; ring_nf; simp [sq_abs]
    simp_rw [hexp] at hnn
    have hi1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * |f x * g x|)
        (volume.restrict (Ioo a b)) :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [integral_add hi1 hg2] at hnn
    have hi1_eq : (∫ x in Ioo a b, t ^ 2 * f x ^ 2 - 2 * t * |f x * g x|) =
        t ^ 2 * A - 2 * t * M := by
      have hsub := integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
      simp only [integral_const_mul] at hsub
      exact hsub
    rw [hi1_eq] at hnn; exact hnn
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · by_contra hgt
    push Not at hgt
    have hMpos : 0 < M := by
      have : 0 ≤ M := integral_nonneg fun x ↦ abs_nonneg _
      nlinarith [hA0.symm]
    have hneg := hquad ((C + 1) / (2 * M))
    rw [← hA0] at hneg
    have hsimp : 2 * ((C + 1) / (2 * M)) * M = C + 1 := by field_simp [hMpos.ne']
    linarith
  · have hq := mul_nonneg (hquad (M / A)) hApos.le
    have hsimp : ((M / A) ^ 2 * A - 2 * (M / A) * M + C) * A = A * C - M ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- Variational equivalence: an `H¹(0, L)` admissible displacement `u` on `[0, L]` is a weak
solution if and only if it globally minimizes `potentialEnergy1D` over all `H¹(0, L)` admissible
displacements on `[0, L]`. -/
theorem isWeakSolution1D_iff_isMinimizer {L μ uBar pBar : ℝ} {B u : ℝ → ℝ} (hL : 0 < L)
    (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L)) (hu : IsAdmissibleDisplacement L uBar u) :
    IsWeakSolution1D L μ uBar pBar B u ↔
      ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
        potentialEnergy1D L μ pBar B u ≤ potentialEnergy1D L μ pBar B w := by
  constructor
  · intro hweak w hw
    by_cases hne : ∃ x ∈ Icc 0 L, w x ≠ u x
    · exact (potentialEnergy1D_lt_of_isWeakSolution1D hL hμ hB hweak hw hne).le
    · push Not at hne
      have heq_E : potentialEnergy1D L μ pBar B w = potentialEnergy1D L μ pBar B u := by
        rw [potentialEnergy1D_apply, potentialEnergy1D_apply, hne L (right_mem_Icc.mpr hL.le)]
        congr 1
        refine integral_congr_Ioo hL.le fun x hx ↦ ?_
        have hloc : w =ᶠ[𝓝 x] u :=
          Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ hne y hy
        rw [hloc.deriv_eq, hne x (Ioo_subset_Icc_self hx)]
      rw [heq_E]
  · intro hmin
    rw [isWeakSolution1D_iff]
    refine ⟨hu, fun v hv ↦ ?_⟩
    rcases (isAdmissibleDisplacement_iff L uBar u).mp hu with ⟨hu_h1, hu0, δ, hδ, hu_ae⟩
    rcases (isTestDisplacement_iff L v).mp hv with ⟨hv_h1, hv0⟩
    have hweak_bdd : ∀ w : ℝ → ℝ, IsTestDisplacement L w →
        (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv w x| ≤ M) →
        firstVariation1D L μ pBar B u w = 0 := fun w hw ⟨M₀, hw_ae₀⟩ ↦ by
      rcases (isTestDisplacement_iff L w).mp hw with ⟨hw_h1, hw0⟩
      let M : ℝ := max M₀ 0
      have hw_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv w x| ≤ M :=
        hw_ae₀.mono fun _ hx ↦ hx.trans (le_max_left _ _)
      let r : ℝ := δ / (2 * (M + 1))
      have hr : 0 < r := by positivity
      have hloc_min : IsLocalMin
          (fun ε : ℝ ↦ potentialEnergy1D L μ pBar B (fun x ↦ u x + ε * w x)) 0 := by
        filter_upwards [Icc_mem_nhds (show -r < 0 by linarith) hr] with ε hε
        have hw_pos : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
            δ / 2 ≤ 1 + deriv (fun s ↦ u s + ε * w s) x := by
          filter_upwards [hu_ae, hw_ae, memIntervalH1_ae_deriv_linear hL.le hu_h1 hw_h1 1 ε]
            with x hux hwx hdx
          simp only [one_mul] at hdx
          have hprod : |ε * deriv w x| ≤ δ / 2 := by
            rw [abs_mul]
            calc |ε| * |deriv w x| ≤ r * M := mul_le_mul (abs_le.mpr hε) hwx (abs_nonneg _) hr.le
              _ ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
              _ = δ / 2 := by dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]
          rw [hdx]; linarith [(abs_le.mp hprod).1]
        have hw_adm : IsAdmissibleDisplacement L uBar (fun x ↦ u x + ε * w x) :=
          (isAdmissibleDisplacement_iff L uBar _).mpr
            ⟨h1R_add hu_h1 (h1R_smul hw_h1 ε), by simp [hu0, hw0], δ / 2, half_pos hδ, hw_pos⟩
        simpa using hmin (fun x ↦ u x + ε * w x) hw_adm
      exact hloc_min.hasDerivAt_eq_zero (hasDerivAt_potentialEnergy1D hL.le hB hu hw ⟨M₀, hw_ae₀⟩)
    by_contra hfv_ne
    have hfv_pos : 0 < |firstVariation1D L μ pBar B u v| := abs_pos.mpr hfv_ne
    have hu_lp := memIntervalH1_memLp_deriv hL.le hu_h1
    have hv_lp := memIntervalH1_memLp_deriv hL.le hv_h1
    have hP_lp : MemLp (fun x ↦ piolaStress1D μ (1 + deriv u x)) 2
        (volume.restrict (Ioo 0 L)) := by
      have hm_p : Measurable (fun s : ℝ ↦ piolaStress1D μ (1 + s)) := by
        simp only [piolaStress1D_apply]; fun_prop
      have hm : AEStronglyMeasurable (fun x ↦ piolaStress1D μ (1 + deriv u x))
          (volume.restrict (Ioo 0 L)) :=
        measurable_comp_aestronglyMeasurable
          (g := fun s : ℝ ↦ piolaStress1D μ (1 + s)) hm_p hu_lp.aestronglyMeasurable
      have hbd : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
          ‖piolaStress1D μ (1 + deriv u x)‖ ≤ |μ| * (1 + δ⁻¹) + |μ| * ‖deriv u x‖ := by
        filter_upwards [hu_ae] with x hux
        have h1x : 0 < 1 + deriv u x := hδ.trans_le hux
        have hinv : |(1 + deriv u x)⁻¹| ≤ δ⁻¹ := by
          rw [abs_of_pos (inv_pos.mpr h1x)]; exact inv_anti₀ hδ hux
        rw [Real.norm_eq_abs, piolaStress1D_apply, abs_mul, Real.norm_eq_abs]
        have : |1 + deriv u x - (1 + deriv u x)⁻¹| ≤ 1 + δ⁻¹ + |deriv u x| := by
          calc |1 + deriv u x - (1 + deriv u x)⁻¹|
              ≤ |1 + deriv u x| + |(1 + deriv u x)⁻¹| := abs_sub _ _
            _ ≤ (1 + |deriv u x|) + δ⁻¹ := add_le_add ((abs_add_le _ _).trans (by simp)) hinv
            _ = 1 + δ⁻¹ + |deriv u x| := by ring
        calc |μ| * |1 + deriv u x - (1 + deriv u x)⁻¹|
            ≤ |μ| * (1 + δ⁻¹ + |deriv u x|) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |μ| * (1 + δ⁻¹) + |μ| * |deriv u x| := by ring
      exact (MemLp.add (memLp_const _) (hu_lp.norm.const_mul |μ|)).mono' hm hbd
    let C₁ : ℝ := Real.sqrt (∫ x in Ioo 0 L, (piolaStress1D μ (1 + deriv u x)) ^ 2)
    let C₂ : ℝ := (∫ x in Ioo 0 L, |B x|) * Real.sqrt L + |pBar| * Real.sqrt L
    let C : ℝ := C₁ + C₂ + 1
    have hB_int_abs : IntegrableOn (fun x ↦ |B x|) (Ioo 0 L) volume :=
      (hB.abs.intervalIntegrable_of_Icc hL.le).1.mono_set Ioo_subset_Ioc_self
    have hB_int_abs_nn : 0 ≤ ∫ x in Ioo 0 L, |B x| := integral_nonneg fun _ ↦ abs_nonneg _
    have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have hC_pos : 0 < C := by positivity
    let η : ℝ := (|firstVariation1D L μ pBar B u v| / (2 * C)) ^ 2
    have hη : 0 < η := by positivity
    have hv_lp' : MemLp (deriv v) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 L)) := by
      simpa using hv_lp
    obtain ⟨g, hg_int, hg_lp⟩ := hv_lp'.exists_boundedContinuous_integral_rpow_sub_le (p :=
      2) two_pos hη
    let w : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
    have hw_deriv : ∀ x : ℝ, HasDerivAt w (g x) x := fun x ↦
      (intervalIntegral.integral_hasStrictDerivAt_right (g.continuous.intervalIntegrable 0 x)
        (g.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) g.continuous.continuousAt).hasDerivAt
    have hw_c1 : ContDiffOn ℝ 1 w (Icc 0 L) :=
      (contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hw_deriv x).differentiableAt, by
        have hd : deriv w = g := funext fun x ↦ (hw_deriv x).deriv
        rw [hd]; exact g.continuous⟩).contDiffOn
    have hw_h1 : H1R L w := h1R_of_c1 hw_c1
    have hw_test : IsTestDisplacement L w := (isTestDisplacement_iff L w).mpr ⟨hw_h1, by simp [w]⟩
    have hw_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 L), |deriv w x| ≤ M :=
      ⟨‖g‖, Eventually.of_forall fun x ↦ by rw [(hw_deriv x).deriv]; exact g.norm_coe_le_norm x⟩
    have hfv_w : firstVariation1D L μ pBar B u w = 0 := hweak_bdd w hw_test hw_bdd
    have hg_lp2 : MemLp (fun x ↦ (g x : ℝ)) 2 (volume.restrict (Ioo 0 L)) := by simpa using hg_lp
    have hdiff_lp : MemLp (fun x ↦ deriv v x - g x) 2 (volume.restrict (Ioo 0 L)) :=
      hv_lp.sub hg_lp2
    have hdiff_sq : (∫ x in Ioo 0 L, (deriv v x - g x) ^ 2) ≤ η := by
      simpa only [Real.norm_eq_abs, sq_abs, Real.rpow_two] using hg_int
    let E : ℝ := Real.sqrt (∫ x in Ioo 0 L, (deriv v x - g x) ^ 2)
    have hE_le : E ≤ |firstVariation1D L μ pBar B u v| / (2 * C) :=
      (Real.sqrt_le_sqrt hdiff_sq).trans_eq (Real.sqrt_sq (by positivity))
    have hpt : ∀ x ∈ Icc 0 L, |v x - w x| ≤ Real.sqrt L * E := fun x hx ↦ by
      have hvw : v x - w x = ∫ s in (0 : ℝ)..x, (deriv v s - g s) := by
        have h0L : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
        have h1 := memIntervalH1_integral_deriv_eq_sub hL.le hv_h1 h0L hx
        have h2 : (∫ s in (0 : ℝ)..x, g s) = w x - w 0 := by simp [w]
        have h0u : (0 : ℝ) ∈ uIcc 0 L := by simpa [Set.uIcc_of_le hL.le] using h0L
        have hxu : x ∈ uIcc 0 L := by simpa [Set.uIcc_of_le hL.le] using hx
        have hi1 := (memIntervalH1_intervalIntegrable_deriv hL.le hv_h1).mono_set
          (uIcc_subset_uIcc h0u hxu)
        have hi2 : IntervalIntegrable (fun s ↦ g s) volume 0 x :=
          g.continuous.intervalIntegrable 0 x
        rw [intervalIntegral.integral_sub hi1 hi2, h1, h2, hv0, show w 0 = 0 by simp [w]]; ring
      rw [hvw, intervalIntegral.integral_of_le hx.1]
      have hsub_meas : Ioo 0 x ⊆ Ioo 0 L := Ioo_subset_Ioo_right hx.2
      have hd_lp_x : MemLp (fun s ↦ deriv v s - g s) 2 (volume.restrict (Ioo 0 x)) :=
        hdiff_lp.mono_measure (Measure.restrict_mono hsub_meas le_rfl)
      have h1_lp_x : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 x)) := memLp_const _
      have hcs := sq_integral_abs_mul_le_of_memLp h1_lp_x hd_lp_x
      have h1x : (∫ _ in Ioo 0 x, (1 : ℝ) ^ 2) = x := by
        simp only [one_pow, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, Real.volume_real_Ioo_of_le hx.1, smul_eq_mul, mul_one, sub_zero]
      have hint_mono : (∫ s in Ioo 0 x, (deriv v s - g s) ^ 2) ≤
          ∫ s in Ioo 0 L, (deriv v s - g s) ^ 2 :=
        setIntegral_mono_set (μ := volume) hdiff_lp.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hy ↦ hsub_meas hy)
      have hsq_bound : |∫ s in Ioc 0 x, (deriv v s - g s)| ^ 2 ≤ (Real.sqrt L * E) ^ 2 := by
        calc |∫ s in Ioc 0 x, (deriv v s - g s)| ^ 2
            = |∫ s in Ioo 0 x, (deriv v s - g s)| ^ 2 := by
              rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          _ ≤ (∫ s in Ioo 0 x, |deriv v s - g s|) ^ 2 := by
              have habs := abs_integral_le_integral_abs (f := fun s ↦ deriv v s - g s)
                (μ := volume.restrict (Ioo 0 x))
              exact sq_le_sq' (by linarith [abs_nonneg (∫ s in Ioo 0 x, (deriv v s - g s))]) habs
          _ ≤ x * (∫ s in Ioo 0 x, (deriv v s - g s) ^ 2) := by simpa only [one_mul, h1x] using hcs
          _ ≤ L * (∫ s in Ioo 0 L, (deriv v s - g s) ^ 2) :=
              mul_le_mul hx.2 hint_mono (integral_nonneg fun _ ↦ sq_nonneg _) hL.le
          _ = (Real.sqrt L * E) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2
    have hfv_diff : firstVariation1D L μ pBar B u v =
        (∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)) -
          (∫ x in Ioo 0 L, B x * (v x - w x)) - pBar * (v L - w L) := by
      have h1P := integrableOn_piolaStress_mul_of_adm (μ := μ) hL.le hδ hu_h1 hu_ae hv_h1
      have h2P := integrableOn_piolaStress_mul_of_adm (μ := μ) hL.le hδ hu_h1 hu_ae hw_h1
      have h1B : IntegrableOn (fun x ↦ B x * v x) (Ioo 0 L) volume :=
        ((hB.mul (h1R_cont hv_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set
          Ioo_subset_Ioc_self
      have h2B : IntegrableOn (fun x ↦ B x * w x) (Ioo 0 L) volume :=
        ((hB.mul (h1R_cont hw_h1)).intervalIntegrable_of_Icc hL.le).1.mono_set
          Ioo_subset_Ioc_self
      have hw_g : ∀ x, deriv w x = g x := fun x ↦ (hw_deriv x).deriv
      have hdiff_eq : firstVariation1D L μ pBar B u v - firstVariation1D L μ pBar B u w =
          (∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)) -
            (∫ x in Ioo 0 L, B x * (v x - w x)) - pBar * (v L - w L) := by
        rw [firstVariation1D_apply, firstVariation1D_apply,
          intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
          intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hP_sub : (∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * deriv v x) -
            (∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * deriv w x) =
            ∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv v x - g x) := by
          rw [← integral_sub h1P h2P]; congr 1; funext x; rw [hw_g x]; ring
        have hB_sub : (∫ x in Ioo 0 L, B x * v x) - (∫ x in Ioo 0 L, B x * w x) =
            ∫ x in Ioo 0 L, B x * (v x - w x) := by
          rw [← integral_sub h1B h2B]; congr 1; funext x; ring
        linarith
      linarith
    have ht1 : |∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)| ≤ C₁ * E := by
      have hcs := sq_integral_abs_mul_le_of_memLp hP_lp hdiff_lp
      have hle : |∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)| ≤
          ∫ x in Ioo 0 L, |piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)| :=
        abs_integral_le_integral_abs
      have habs : (∫ x in Ioo 0 L, |piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)|) ^ 2 ≤
          (C₁ * E) ^ 2 := by
        calc (∫ x in Ioo 0 L, |piolaStress1D μ (1 + deriv u x) * (deriv v x - g x)|) ^ 2
            ≤ (∫ x in Ioo 0 L, (piolaStress1D μ (1 + deriv u x)) ^ 2) *
                (∫ x in Ioo 0 L, (deriv v x - g x) ^ 2) := hcs
          _ = (C₁ * E) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
                Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hle.trans (abs_le_of_sq_le_sq' habs (by positivity)).2
    have ht2 : |∫ x in Ioo 0 L, B x * (v x - w x)| ≤
        (∫ x in Ioo 0 L, |B x|) * (Real.sqrt L * E) := by
      have hsub_le : (∫ x in Ioo 0 L, |B x * (v x - w x)|) ≤
          ∫ x in Ioo 0 L, |B x| * (Real.sqrt L * E) := by
        refine integral_mono_ae ?_ (hB_int_abs.mul_const _) ?_
        · exact (((hB.mul ((h1R_cont hv_h1).sub (h1R_cont hw_h1))).intervalIntegrable_of_Icc
            hL.le).1.mono_set Ioo_subset_Ioc_self).abs
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpt x (Ioo_subset_Icc_self hx))
            (abs_nonneg _)
      calc |∫ x in Ioo 0 L, B x * (v x - w x)|
          ≤ ∫ x in Ioo 0 L, |B x * (v x - w x)| := abs_integral_le_integral_abs
        _ ≤ ∫ x in Ioo 0 L, |B x| * (Real.sqrt L * E) := hsub_le
        _ = (∫ x in Ioo 0 L, |B x|) * (Real.sqrt L * E) := integral_mul_const _ _
    have ht3 : |pBar * (v L - w L)| ≤ |pBar| * (Real.sqrt L * E) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpt L (right_mem_Icc.mpr hL.le)) (abs_nonneg _)
    have htot : |firstVariation1D L μ pBar B u v| ≤ (C₁ + C₂) * E := by
      rw [hfv_diff]
      have ha1 := abs_sub ((∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) *
        (deriv v x - g x)) - (∫ x in Ioo 0 L, B x * (v x - w x))) (pBar * (v L - w L))
      have ha2 := abs_sub (∫ x in Ioo 0 L, piolaStress1D μ (1 + deriv u x) * (deriv v x - g x))
        (∫ x in Ioo 0 L, B x * (v x - w x))
      have ha3 : C₁ * E + (∫ x in Ioo 0 L, |B x|) * (Real.sqrt L * E) +
          |pBar| * (Real.sqrt L * E) = (C₁ + C₂) * E := by dsimp [C₂]; ring
      linarith
    have hlt_step : (C₁ + C₂) * E ≤ (C₁ + C₂) * (|firstVariation1D L μ pBar B u v| / (2 * C)) :=
      mul_le_mul_of_nonneg_left hE_le (by positivity)
    have hlt_C : (C₁ + C₂) * (|firstVariation1D L μ pBar B u v| / (2 * C)) <
        |firstVariation1D L μ pBar B u v| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * C)]
      nlinarith [show C₁ + C₂ < C by dsimp [C]; linarith]
    exact absurd (htot.trans_lt (hlt_step.trans_lt hlt_C)) (lt_irrefl _)

/-- Uniqueness of weak solutions on `[0, L]` (`0 < L`, `0 < μ`). -/
theorem eqOn_of_isWeakSolution1D {L μ uBar pBar : ℝ} {B u₁ u₂ : ℝ → ℝ} (hL : 0 < L)
    (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (hu₁ : IsWeakSolution1D L μ uBar pBar B u₁) (hu₂ : IsWeakSolution1D L μ uBar pBar B u₂) :
    EqOn u₁ u₂ (Icc 0 L) := fun x hx ↦ by
  by_contra hne
  exact lt_irrefl _ ((potentialEnergy1D_lt_of_isWeakSolution1D hL hμ hB hu₁
    ((isWeakSolution1D_iff L μ uBar pBar B u₂).mp hu₂).1 ⟨x, hx, Ne.symm hne⟩).trans
    (potentialEnergy1D_lt_of_isWeakSolution1D hL hμ hB hu₂
      ((isWeakSolution1D_iff L μ uBar pBar B u₁).mp hu₁).1 ⟨x, hx, hne⟩))

/-- Every strong equilibrium solution on `[0, L]` (`0 < L`) with continuous body force `B` is a
weak solution in `H¹(0, L)`. -/
theorem IsStrongSolution1D.isWeakSolution1D {L μ uBar pBar : ℝ} {B u : ℝ → ℝ} (hL : 0 < L)
    (hB : ContinuousOn B (Icc 0 L)) (hu : IsStrongSolution1D L μ uBar pBar B u) :
    IsWeakSolution1D L μ uBar pBar B u := by
  rcases (isStrongSolution1D_iff L μ uBar pBar B u).mp hu with ⟨hu_adm, hu_c1, hP_c1, heq, hPL⟩
  rw [isWeakSolution1D_iff]
  refine ⟨hu_adm, fun v hv ↦ ?_⟩
  rcases (isTestDisplacement_iff L v).mp hv with ⟨hv_h1, hv0⟩
  let P : ℝ → ℝ := fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x)
  let PC : ℝ → ℂ := fun x ↦ (P x : ℂ)
  let vC : ℝ → ℂ := fun x ↦ (v x : ℂ)
  have hP_c1_C : ContDiffOn ℝ 1 PC (Icc 0 L) := Complex.ofRealCLM.contDiff.comp_contDiffOn hP_c1
  have hPC_h1 : TauCeti.IsInH1Interval 0 L PC := TauCeti.isInH1Interval_of_contDiffOn hP_c1_C
  have hvC_h1 : TauCeti.IsInH1Interval 0 L vC := hv_h1
  have hibp := congrArg Complex.re (TauCeti.integral_deriv_mul_star_eq_sub hL.le hPC_h1 hvC_h1)
  have hdPC_eq : ∀ x ∈ Ioo 0 L, deriv PC x = ((-B x : ℝ) : ℂ) := fun x hx ↦ by
    have hdP : HasDerivAt P (-B x) x := by
      have hd0 := hasDerivAt_of_contDiffOn_Icc hP_c1 hx
      have hdeq : derivWithin P (Icc 0 L) x = -B x := by
        rw [← deriv_eq_derivWithin_Ioo hP_c1 hx]; linarith [heq x hx]
      rwa [hdeq] at hd0
    exact hdP.ofReal_comp.deriv
  have hlhs : (∫ x in (0 : ℝ)..L, deriv PC x * star (vC x)).re =
      -∫ x in (0 : ℝ)..L, B x * v x := by
    have hnegB_l2 : TauCeti.IsInL2Interval 0 L (fun x ↦ ((-B x : ℝ) : ℂ)) :=
      TauCeti.isInL2Interval_of_continuousOn
        (Complex.ofRealCLM.continuous.comp_continuousOn hB.neg)
    have hintC : IntervalIntegrable (fun x ↦ deriv PC x * star (vC x)) volume 0 L :=
      TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hL.le
        (hnegB_l2.congr_ae (by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
          filter_upwards with x hx; exact (hdPC_eq x hx).symm))
        hvC_h1.isInL2Interval
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintC]
    have heq_Ioo : ∀ x ∈ Ioo 0 L, Complex.reCLM (deriv PC x * star (vC x)) = -(B x * v x) :=
      fun x hx ↦ by
        simp only [Complex.reCLM_apply, hdPC_eq x hx, vC, Complex.star_def, Complex.conj_ofReal]
        norm_cast; ring
    rw [integral_congr_Ioo hL.le heq_Ioo, intervalIntegral.integral_neg]
  have hrhs_int : (∫ x in (0 : ℝ)..L, PC x * star (deriv vC x)).re =
      ∫ x in (0 : ℝ)..L, piolaStress1D μ (1 + deriv u x) * deriv v x := by
    have hderiv_ae : (fun x ↦ ((deriv v x : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioo 0 L)] deriv vC := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [memIntervalH1_ae_hasDerivAt hL.le hv_h1] with x hdx hx
      have hmem : x ∈ uIoc 0 L := by rw [uIoc_of_le hL.le]; exact Ioo_subset_Ioc_self hx
      exact (hdx hmem).ofReal_comp.deriv.symm
    have hvC_d_l2 : TauCeti.IsInL2Interval 0 L (deriv vC) :=
      (TauCeti.isInL2Interval_iff.mpr
        (Complex.ofRealCLM.comp_memLp' (memIntervalH1_memLp_deriv hL.le hv_h1))).congr_ae hderiv_ae
    have hintC : IntervalIntegrable (fun x ↦ PC x * star (deriv vC x)) volume 0 L :=
      TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hL.le hPC_h1.isInL2Interval hvC_d_l2
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintC]
    refine integral_congr_ae_Ioo hL.le ?_
    filter_upwards [hderiv_ae, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    have hu_eq : derivWithin u (Icc 0 L) x = deriv u x := (deriv_eq_derivWithin_Ioo hu_c1 hx).symm
    rw [← hdx]
    simp only [Complex.reCLM_apply, PC, Complex.star_def, Complex.conj_ofReal]
    norm_cast
    change P x * deriv v x = piolaStress1D μ (1 + deriv u x) * deriv v x
    rw [show P x = piolaStress1D μ (1 + deriv u x) by simp [P, hu_eq]]
  have hbdry : (PC L * star (vC L) - PC 0 * star (vC 0)).re = pBar * v L := by
    simp only [PC, vC, Complex.star_def, Complex.conj_ofReal, Complex.sub_re, ← Complex.ofReal_mul,
      Complex.ofReal_re, hv0, mul_zero, sub_zero]
    exact congrArg (· * v L) hPL
  rw [Complex.sub_re, hlhs, hrhs_int, hbdry] at hibp
  rw [firstVariation1D_apply]
  linarith

/-- Any `C¹` weak solution `u` on `[0, L]` (`0 < L`) whose axial stress
`piolaStress1D μ (1 + derivWithin u (Icc 0 L) ·)` is `C¹` on `[0, L]` satisfies the strong
equilibrium equation and traction boundary condition. -/
theorem isStrongSolution1D_of_isWeakSolution1D {L μ uBar pBar : ℝ} {B u : ℝ → ℝ} (hL : 0 < L)
    (hB : ContinuousOn B (Icc 0 L)) (hu : IsWeakSolution1D L μ uBar pBar B u)
    (hu_c1 : ContDiffOn ℝ 1 u (Icc 0 L))
    (hP : ContDiffOn ℝ 1 (fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x)) (Icc 0 L)) :
    IsStrongSolution1D L μ uBar pBar B u := by
  rcases (isWeakSolution1D_iff L μ uBar pBar B u).mp hu with ⟨hu_adm, hweak⟩
  have hud := uniqueDiffOn_Icc hL
  let Q : ℝ → ℝ := fun x ↦ (∫ s in (0 : ℝ)..L, B s) - (∫ s in (0 : ℝ)..x, B s) + pBar
  have hQ_c1 : ContDiffOn ℝ 1 Q (Icc 0 L) :=
    (contDiffOn_const.sub (contDiffOn_primitive_Icc hL hB)).add contDiffOn_const
  have hQ_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt Q (-B x) x := fun x hx ↦ by
    have hp := (hasDerivWithinAt_primitive_Icc hB (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    exact hasDerivAt_congr
      (((hasDerivAt_const x (∫ s in (0 : ℝ)..L, B s)).sub hp).add (hasDerivAt_const x pBar))
      (fun _ ↦ rfl) (by ring)
  have hQL : Q L = pBar := by simp [Q]
  have hdiff_orth : ∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc 0 L) → v 0 = 0 →
      (∫ x in (0 : ℝ)..L,
        (piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) - Q x) * derivWithin v (Icc 0 L) x) =
          0 := by
    intro v hv_c1 hv0
    have hprod_deriv : ∀ x ∈ Ioo 0 L,
        HasDerivAt (fun s ↦ Q s * v s) (-B x * v x + Q x * derivWithin v (Icc 0 L) x) x :=
      fun x hx ↦ hasDerivAt_congr
        ((hQ_deriv x hx).mul (hasDerivAt_of_contDiffOn_Icc hv_c1 hx)) (fun _ ↦ rfl) rfl
    have hi1 := intervalIntegrable_mul hL.le (continuousOn_neg_fn hB) hv_c1.continuousOn
    have hi2 := intervalIntegrable_mul hL.le hQ_c1.continuousOn
      (hv_c1.continuousOn_derivWithin hud le_rfl)
    have hiP := intervalIntegrable_mul hL.le hP.continuousOn
      (hv_c1.continuousOn_derivWithin hud le_rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      (continuousOn_mul_fn hQ_c1.continuousOn hv_c1.continuousOn) hprod_deriv (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, hQL, hv0, mul_zero, sub_zero] at hftc
    have hiB : (∫ x in (0 : ℝ)..L, -B x * v x) = -∫ x in (0 : ℝ)..L, B x * v x := by
      have heq_neg : (fun x ↦ -B x * v x) = fun x ↦ -(B x * v x) := by funext x; ring
      rw [heq_neg, intervalIntegral.integral_neg]
    have hwv := hweak v
      ((isTestDisplacement_iff L v).mpr ⟨h1R_of_c1 hv_c1, hv0⟩)
    rw [firstVariation1D_apply, integral_congr_Ioo hL.le fun x hx ↦ by
      rw [deriv_eq_derivWithin_Ioo hu_c1 hx, deriv_eq_derivWithin_Ioo hv_c1 hx]] at hwv
    have hsub : ∀ x,
        (piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) - Q x) * derivWithin v (Icc 0 L) x =
          piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) * derivWithin v (Icc 0 L) x -
            Q x * derivWithin v (Icc 0 L) x := fun x ↦ by ring
    simp only [hsub, intervalIntegral.integral_sub hiP hi2]; linarith
  have hPQ_c : ContinuousOn
      (fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) - Q x) (Icc 0 L) :=
    fun x hx ↦ (hP.continuousOn x hx).sub (hQ_c1.continuousOn x hx)
  let v₀ : ℝ → ℝ :=
    fun x ↦ ∫ s in (0 : ℝ)..x, (piolaStress1D μ (1 + derivWithin u (Icc 0 L) s) - Q s)
  have hsq_zero :
      (∫ x in (0 : ℝ)..L, (piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) - Q x) ^ 2) = 0 := by
    refine (integral_congr_Ioo hL.le fun x hx ↦ ?_).trans
      (hdiff_orth v₀ (contDiffOn_primitive_Icc hL hPQ_c) (by simp [v₀]))
    have hd0 : derivWithin v₀ (Icc 0 L) x =
        piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) - Q x :=
      (hasDerivWithinAt_primitive_Icc hPQ_c (Ioo_subset_Icc_self hx)).derivWithin
        (hud x (Ioo_subset_Icc_self hx))
    rw [hd0]; ring
  have hPQ_eq : ∀ x ∈ Icc 0 L, piolaStress1D μ (1 + derivWithin u (Icc 0 L) x) = Q x :=
    fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      (eqOn_zero_of_integral_eq_zero hL (fun y hy ↦ (hPQ_c y hy).pow 2)
        (fun _ _ ↦ sq_nonneg _) hsq_zero x hx))
  refine (isStrongSolution1D_iff L μ uBar pBar B u).mpr ⟨hu_adm, hu_c1, hP, ?_, ?_⟩
  · intro x hx
    have hloc : (fun s ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) s)) =ᶠ[𝓝 x] Q :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ hPQ_eq y hy
    rw [hloc.deriv_eq, (hQ_deriv x hx).deriv]; ring
  · rw [hPQ_eq L (right_mem_Icc.mpr hL.le), hQL]

end Papers.arxiv_2605_29181
