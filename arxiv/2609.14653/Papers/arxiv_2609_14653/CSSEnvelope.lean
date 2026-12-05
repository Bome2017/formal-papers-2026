module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BorelLemma
public import Papers.arxiv_2609_14653.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Foundations of Wigner Caustic and CSS Envelopes

Local analytic theory for angularly regular parallel pairs of cooriented planar frontals:
angular parametrization and cuspidal curvature of the Wigner caustic, envelope and affine
equidistant discriminant characterizations of the centre symmetry set (CSS), the chord-angle
front representation with its differential operator and signed-speed vanishing order, and the
cuspidal curvature of the CSS.

## Main declarations
- `HasCommonAnglePairAt.wignerCaustic_hasAngularParamAt`,
  `HasCommonAnglePairAt.wignerCaustic_isFrontAt`,
  `HasCommonAnglePairAt.wignerCaustic_iteratedDeriv_two`,
  `HasCommonAnglePairAt.wignerCaustic_iteratedDeriv_three`,
  `HasCommonAnglePairAt.wignerCaustic_isATypeAt_and_cuspidalCurvature`: Wigner caustic front
  structure and cuspidal curvature at a `3/2`-cusp.
- `HasCommonAnglePairAt.eventually_deriv_chordVec`,
  `HasCommonAnglePairAt.eventually_chordFamily_critical_iff`,
  `HasCommonAnglePairAt.chordFamily_critical_iff_zero`, `chordFamily_eq_cssCurve`,
  `HasCommonAnglePairAt.contDiffAt_cssCurve`, `HasCommonAnglePairAt.eventually_deriv_cssCurve`:
  CSS envelope and speed formulas.
- `HasCommonAnglePairAt.eventually_deriv_affineEquidistant`, `affineEquidistant_eq_cssCurve`,
  `HasCommonAnglePairAt.affineEquidistant_singular_iff`: discriminant of affine equidistants.
- `cssChordUnit`, `cssSignedSpeed`, `chordAngleOp`, `cssSigmaJet`,
  `HasCommonAnglePairAt.exists_cssChordAngle`, `HasCommonAnglePairAt.exists_cssAngularParamAt`,
  `HasCommonAnglePairAt.hasVanishingOrderAt_cssSignedSpeed_iff`: chord-angle front structure
  and vanishing-order equivalence for the CSS signed speed.
- `HasCommonAnglePairAt.cssRatio_second_deriv`,
  `HasCommonAnglePairAt.cssCurve_iteratedDeriv_two`,
  `HasCommonAnglePairAt.cssCurve_iteratedDeriv_three`,
  `HasCommonAnglePairAt.cssCurve_isATypeAt_and_cuspidalCurvature`: CSS cuspidal curvature at a
  `3/2`-cusp.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{prop:Wigner-cuspidal-curvature}`, and
  `\label{eq:CSS-cuspidal-curvature}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Smoothness and Calculus Helpers -/

private lemma contDiffAt_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∀ᶠ t in 𝓝 x, ContDiffAt ℝ k f t :=
  (hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).eventually (by simp)

private lemma eventually_differentiableAt_of_contDiffAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (contDiffAt_of_infty hf 1).mono fun _ ht ↦ ht.differentiableAt (by simp)

private lemma contDiffAt_deriv_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
  hf.derivWithin (by simp)

private lemma contDiffAt_iteratedDeriv_of_infty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) : ∀ n : ℕ, ContDiffAt ℝ ∞ (iteratedDeriv n f) x
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by
    have ih := contDiffAt_iteratedDeriv_of_infty hf n
    simpa [iteratedDeriv_succ] using contDiffAt_deriv_of_infty ih

private lemma contDiffAt_coord {f : ℝ → ℝ²} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun t ↦ f t i) x := by
  fin_cases i
  · convert hf.inner ℝ (contDiffAt_const (c := WithLp.toLp 2 ![(1 : ℝ), 0])) using 1
    funext t; rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]
  · convert hf.inner ℝ (contDiffAt_const (c := WithLp.toLp 2 ![(0 : ℝ), 1])) using 1
    funext t; rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]

private lemma contDiffAt_det2 {f g : ℝ → ℝ²} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t ↦ det2 (f t) (g t)) x := by
  have h : (fun t ↦ det2 (f t) (g t)) = fun t ↦ f t 0 * g t 1 - f t 1 * g t 0 := by
    funext t; exact det2_apply (f t) (g t)
  rw [h]
  exact ((contDiffAt_coord hf 0).mul (contDiffAt_coord hg 1)).sub
    ((contDiffAt_coord hf 1).mul (contDiffAt_coord hg 0))

private lemma hpair_γp {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) : ContDiffAt ℝ ∞ γp 0 :=
  (hasCommonAnglePairAt_iff.mp h).1

private lemma hpair_γm {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) : ContDiffAt ℝ ∞ γm 0 :=
  (hasCommonAnglePairAt_iff.mp h).2.1

private lemma hpair_ρp {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) : ContDiffAt ℝ ∞ ρp 0 :=
  (hasCommonAnglePairAt_iff.mp h).2.2.1

private lemma hpair_ρm {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) : ContDiffAt ℝ ∞ ρm 0 :=
  (hasCommonAnglePairAt_iff.mp h).2.2.2.1

private lemma contDiffAt_radiusDiff {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) : ContDiffAt ℝ ∞ (radiusDiff ρp ρm) 0 := by
  rw [radiusDiff_def]
  exact (hpair_ρp h).sub (hpair_ρm h)

private lemma contDiffAt_radiusSum {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := by
  rw [radiusSum_def]
  exact (hpair_ρp h).add (hpair_ρm h)

private lemma contDiffAt_chordDet {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ContDiffAt ℝ ∞ (fun u ↦ det2 (chordVec γp γm u) (unitTangent (u + θ₀))) 0 :=
  contDiffAt_det2 (by rw [chordVec_def]; exact (hpair_γp h).sub (hpair_γm h))
    (contDiff_unitTangent.contDiffAt.comp 0 (contDiffAt_id.add contDiffAt_const))

private lemma chordDet_ne_zero {γp γm : ℝ → ℝ²} {θ₀ : ℝ}
    (htrans : IsTransverseChordAt γp γm θ₀ 0) :
    det2 (chordVec γp γm 0) (unitTangent (0 + θ₀)) ≠ 0 :=
  isTransverseChordAt_iff.mp htrans

private lemma hasDerivAt_add_const_id (u θ₀ : ℝ) : HasDerivAt (fun s : ℝ ↦ s + θ₀) 1 u := by
  simpa using (hasDerivAt_id u).add_const θ₀

private lemma eventually_iteratedDeriv_two_of_angularParam {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    {θ₀ u₀ : ℝ} (h : HasAngularParamAt γ ρ θ₀ u₀) :
    ∀ᶠ u in 𝓝 u₀,
      iteratedDeriv 2 γ u = deriv ρ u • unitTangent (u + θ₀) + ρ u • unitNormal (u + θ₀) := by
  rw [hasAngularParamAt_iff] at h
  filter_upwards [h.2.2.eventually_nhds,
    eventually_differentiableAt_of_contDiffAt h.2.1] with u hu hρu
  have ht := hasDerivAt_unitTangent_comp (θ := fun s ↦ s + θ₀)
    (hasDerivAt_add_const_id u θ₀).differentiableAt
  rw [(hasDerivAt_add_const_id u θ₀).deriv, one_smul] at ht
  have hd := hρu.hasDerivAt.fun_smul ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hu, hd.deriv, add_comm]

private lemma iteratedDeriv_three_of_angularParam {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    {θ₀ u₀ : ℝ} (h : HasAngularParamAt γ ρ θ₀ u₀) :
    iteratedDeriv 3 γ u₀ =
      (iteratedDeriv 2 ρ u₀ - ρ u₀) • unitTangent (u₀ + θ₀) +
        (2 * deriv ρ u₀) • unitNormal (u₀ + θ₀) := by
  have h2 := eventually_iteratedDeriv_two_of_angularParam h
  rw [hasAngularParamAt_iff] at h
  have hdρ : DifferentiableAt ℝ (deriv ρ) u₀ :=
    (contDiffAt_deriv_of_infty h.2.1).differentiableAt (by simp)
  have hρ : DifferentiableAt ℝ ρ u₀ := h.2.1.differentiableAt (by simp)
  have ht := hasDerivAt_unitTangent_comp (θ := fun s ↦ s + θ₀)
    (hasDerivAt_add_const_id u₀ θ₀).differentiableAt
  rw [(hasDerivAt_add_const_id u₀ θ₀).deriv, one_smul] at ht
  have hn := hasDerivAt_unitNormal_comp (θ := fun s ↦ s + θ₀)
    (hasDerivAt_add_const_id u₀ θ₀).differentiableAt
  rw [(hasDerivAt_add_const_id u₀ θ₀).deriv, neg_smul, one_smul] at hn
  have hd1 := hdρ.hasDerivAt.fun_smul ht
  have hd2 := hρ.hasDerivAt.fun_smul hn
  rw [iteratedDeriv_succ (n := 2), Filter.EventuallyEq.deriv_eq h2, (hd1.fun_add hd2).deriv,
    ← iteratedDeriv_one, ← iteratedDeriv_succ]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

private lemma exists_angle_unitTangent (v : ℝ²) (hv : ‖v‖ = 1) :
    ∃ φ₀ : ℝ, unitTangent φ₀ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  let z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z]
    rw [show v 0 * v 0 + v 1 * v 1 = 1 by nlinarith, Real.sqrt_one]
  refine ⟨Complex.arg z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = v 0 := by
    have := Complex.cos_arg (by intro h0; simp [h0] at hz : z ≠ 0)
    simpa [z, hz] using this
  have hsin : Real.sin (Complex.arg z) = v 1 := by
    have := Complex.sin_arg z; simpa [z, hz] using this
  ext i; fin_cases i <;> simp [hcos, hsin]

private lemma abs_rpow_five_halves {a : ℝ} (ha : a ≠ 0) :
    |a| ^ ((5 : ℝ) / 2) = a ^ 2 * Real.sqrt |a| := by
  have hpos : 0 < |a| := abs_pos.mpr ha
  rw [Real.sqrt_eq_rpow, show ((5 : ℝ) / 2) = ((2 : ℕ) : ℝ) + (1 : ℝ) / 2 by norm_num,
    Real.rpow_add hpos, Real.rpow_natCast, sq_abs]

/-! ### 1. Wigner Caustic Front Structure and Proposition 3.5 -/

/-- For an angularly regular parallel pair, the Wigner caustic is parametrized by the same
common tangent angle `u + θ₀` with extended signed radius `(1 / 2) * Δ_ρ(u)`. -/
theorem HasCommonAnglePairAt.wignerCaustic_hasAngularParamAt
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    HasAngularParamAt (wignerCaustic γp γm) (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) θ₀ 0 := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, hρp, hρm, hdγp, hdγm⟩
  rw [hasAngularParamAt_iff]
  have hwc_cd : ContDiffAt ℝ ∞ (wignerCaustic γp γm) 0 := by
    rw [wignerCaustic_def]
    exact (hγp.add hγm).const_smul ((1 : ℝ) / 2)
  have hΔ_cd : ContDiffAt ℝ ∞ (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 := by
    simpa [radiusDiff_def] using (hρp.sub hρm).const_smul (1 / 2 : ℝ)
  refine ⟨hwc_cd, hΔ_cd, ?_⟩
  filter_upwards [hdγp, hdγm, eventually_differentiableAt_of_contDiffAt hγp,
    eventually_differentiableAt_of_contDiffAt hγm] with u hup hum hdp hdm
  have hd : HasDerivAt (wignerCaustic γp γm) (((1 : ℝ) / 2) • (deriv γp u + deriv γm u)) u := by
    rw [wignerCaustic_def]
    exact (hdp.hasDerivAt.fun_add hdm.hasDerivAt).const_smul ((1 : ℝ) / 2)
  rw [hd.deriv, hup, hum]
  ext i
  simp only [radiusDiff_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The Wigner caustic of an angularly regular parallel pair is a front at `0` with unit normal
`unitNormal (u + θ₀)`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isFrontAt
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    IsFrontAt (wignerCaustic γp γm) (unitNormal ∘ fun u ↦ u + θ₀) 0 := by
  have hang := hpair.wignerCaustic_hasAngularParamAt
  rw [hasAngularParamAt_iff] at hang
  have hleg : HasLegendreDataAt (wignerCaustic γp γm)
      (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) (fun u ↦ u + θ₀) 0 :=
    hasLegendreDataAt_iff.mpr ⟨hang.1, hang.2.1, contDiffAt_id.add contDiffAt_const, hang.2.2⟩
  refine hleg.isFrontAt_iff.mpr (Or.inr ?_)
  have hd : HasDerivAt (fun u : ℝ ↦ u + θ₀) 1 0 := hasDerivAt_add_const_id 0 θ₀
  rw [hd.deriv]
  exact one_ne_zero

/-- Second derivative of the Wigner caustic at an ordinary singular point `Δ_ρ(0) = 0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_iteratedDeriv_two
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (h0 : radiusDiff ρp ρm 0 = 0) :
    iteratedDeriv 2 (wignerCaustic γp γm) 0 =
      ((1 / 2 : ℝ) * deriv (radiusDiff ρp ρm) 0) • unitTangent θ₀ := by
  have h2 := (eventually_iteratedDeriv_two_of_angularParam
    hpair.wignerCaustic_hasAngularParamAt).self_of_nhds
  rw [h2, zero_add, h0, mul_zero, zero_smul, add_zero]
  have hd : deriv (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 =
      (1 / 2 : ℝ) * deriv (radiusDiff ρp ρm) 0 := by
    have hcd : DifferentiableAt ℝ (radiusDiff ρp ρm) 0 :=
      (contDiffAt_radiusDiff hpair).differentiableAt (by simp)
    exact ((hcd.hasDerivAt).const_mul (1 / 2 : ℝ)).deriv
  rw [hd]

/-- Third derivative of the Wigner caustic at an ordinary singular point `Δ_ρ(0) = 0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_iteratedDeriv_three
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (h0 : radiusDiff ρp ρm 0 = 0) :
    iteratedDeriv 3 (wignerCaustic γp γm) 0 =
      ((1 / 2 : ℝ) * iteratedDeriv 2 (radiusDiff ρp ρm) 0) • unitTangent θ₀ +
        deriv (radiusDiff ρp ρm) 0 • unitNormal θ₀ := by
  have h3 := iteratedDeriv_three_of_angularParam hpair.wignerCaustic_hasAngularParamAt
  rw [h3, zero_add, h0, mul_zero, sub_zero]
  have hd1 : deriv (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 =
      (1 / 2 : ℝ) * deriv (radiusDiff ρp ρm) 0 := by
    have hcd : DifferentiableAt ℝ (radiusDiff ρp ρm) 0 :=
      (contDiffAt_radiusDiff hpair).differentiableAt (by simp)
    exact ((hcd.hasDerivAt).const_mul (1 / 2 : ℝ)).deriv
  have hd2 : iteratedDeriv 2 (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 =
      (1 / 2 : ℝ) * iteratedDeriv 2 (radiusDiff ρp ρm) 0 := by
    change iteratedDeriv 2 (fun u ↦ (1 / 2 : ℝ) • radiusDiff ρp ρm u) 0 = _
    rw [iteratedDeriv_fun_const_smul_field, smul_eq_mul]
  rw [hd1, hd2, show 2 * ((1 / 2 : ℝ) * deriv (radiusDiff ρp ρm) 0) =
    deriv (radiusDiff ρp ρm) 0 by ring]

/-- **Proposition 3.5** (`\label{prop:Wigner-cuspidal-curvature}`, eq (10)): at an ordinary
`3/2`-cusp of the Wigner caustic (`Δ_ρ(0) = 0`, `Δ_ρ'(0) ≠ 0`), `E_{1/2}` is of A-type and has
cuspidal curvature `2√2 / √|Δ_ρ'(0)|`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isATypeAt_and_cuspidalCurvature
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (h0 : radiusDiff ρp ρm 0 = 0) (h1 : deriv (radiusDiff ρp ρm) 0 ≠ 0) :
    IsATypeAt (wignerCaustic γp γm) 0 ∧
      cuspidalCurvature (wignerCaustic γp γm) 0 =
        2 * Real.sqrt 2 / Real.sqrt |deriv (radiusDiff ρp ρm) 0| := by
  have hang := hpair.wignerCaustic_hasAngularParamAt
  rw [hasAngularParamAt_iff] at hang
  have hd0 : deriv (wignerCaustic γp γm) 0 = 0 := by
    rw [hang.2.2.self_of_nhds, h0, mul_zero, zero_smul]
  have hd2 := hpair.wignerCaustic_iteratedDeriv_two h0
  have hd3 := hpair.wignerCaustic_iteratedDeriv_three h0
  have hd2_ne : iteratedDeriv 2 (wignerCaustic γp γm) 0 ≠ 0 := by
    rw [hd2]
    exact smul_ne_zero (mul_ne_zero (by norm_num) h1) (unitTangent_ne_zero θ₀)
  refine ⟨isATypeAt_iff.mpr ⟨hang.1, hd0, hd2_ne⟩, ?_⟩
  rw [cuspidalCurvature_def, hd2, hd3, det2_add_right, det2_smul_left, det2_smul_right,
    det2_self, mul_zero, mul_zero, zero_add, det2_smul_left, det2_smul_right,
    det2_unitTangent_unitNormal, mul_one, norm_smul, Real.norm_eq_abs, norm_unitTangent, mul_one]
  set a := deriv (radiusDiff ρp ρm) 0
  have ha_ne : (1 / 2 : ℝ) * a ≠ 0 := mul_ne_zero (by norm_num) h1
  rw [abs_rpow_five_halves ha_ne, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * |a|) = Real.sqrt |a| / Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_div (by norm_num),
      Real.sqrt_one, one_div, inv_mul_eq_div]
  rw [hsqrt]
  have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqa : Real.sqrt |a| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr h1))
  field_simp

/-! ### 2. Proposition 3.7: CSS Envelope and Speed -/

/-- Smoothness of the chord vector `Δ_γ` at `0` for an angularly regular parallel pair. -/
theorem HasCommonAnglePairAt.contDiffAt_chordVec
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ContDiffAt ℝ ∞ (chordVec γp γm) 0 := by
  rw [chordVec_def]
  exact (hpair_γp hpair).sub (hpair_γm hpair)

/-- Derivative of the chord vector:
`Δ_γ'(u) = Σ_ρ(u) e(u)`. -/
theorem HasCommonAnglePairAt.eventually_deriv_chordVec
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ∀ᶠ u in 𝓝 0, deriv (chordVec γp γm) u = radiusSum ρp ρm u • unitTangent (u + θ₀) := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, _, _, hdγp, hdγm⟩
  filter_upwards [hdγp, hdγm, eventually_differentiableAt_of_contDiffAt hγp,
    eventually_differentiableAt_of_contDiffAt hγm] with u hup hum hdp hdm
  have hd : HasDerivAt (chordVec γp γm) (deriv γp u - deriv γm u) u := by
    rw [chordVec_def]
    exact hdp.hasDerivAt.fun_sub hdm.hasDerivAt
  rw [hd.deriv, hup, hum]
  ext i
  simp only [radiusSum_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Derivative of the chord family `L(u, λ)` with respect to the line parameter `λ`. -/
theorem deriv_chordFamily_snd (γp γm : ℝ → ℝ²) (u lam : ℝ) :
    deriv (fun l ↦ chordFamily γp γm (u, l)) lam = chordVec γp γm u := by
  have hd : HasDerivAt (fun l ↦ chordFamily γp γm (u, l)) (chordVec γp γm u) lam := by
    simpa [chordFamily_def] using
      ((hasDerivAt_id lam).smul_const (chordVec γp γm u)).const_add (γm u)
  exact hd.deriv

/-- Derivative of the chord family `L(u, λ)` with respect to the base angle `u`, uniformly in
`λ : ℝ` near `u = 0`. -/
theorem HasCommonAnglePairAt.eventually_deriv_chordFamily_fst
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ∀ᶠ u in 𝓝 0, ∀ lam : ℝ,
      deriv (fun s ↦ chordFamily γp γm (s, lam)) u =
        (lam * radiusSum ρp ρm u - ρm u) • unitTangent (u + θ₀) := by
  have hΔ := hpair.eventually_deriv_chordVec
  have hΔcd := hpair.contDiffAt_chordVec
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨_, hγm, _, _, _, hdγm⟩
  filter_upwards [hΔ, hdγm, eventually_differentiableAt_of_contDiffAt hγm,
    eventually_differentiableAt_of_contDiffAt hΔcd] with u huΔ hum hdm hdΔ lam
  have hd : HasDerivAt (fun s ↦ chordFamily γp γm (s, lam))
      (deriv γm u + lam • deriv (chordVec γp γm) u) u := by
    simpa [chordFamily_def] using hdm.hasDerivAt.fun_add (hdΔ.hasDerivAt.const_smul lam)
  rw [hd.deriv, hum, huΔ]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Evaluating the chord family `L(u, λ)` at the envelope parameter `λ = ρ_-(u) / Σ_ρ(u)` yields
the finite CSS branch `S(u)`. -/
theorem chordFamily_eq_cssCurve (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ) :
    chordFamily γp γm (u, ρm u / radiusSum ρp ρm u) = cssCurve γp γm ρp ρm u := by
  rw [chordFamily_apply, cssCurve_apply]

/-- **Proposition 3.7** (envelope criticality): near `0`, a point on
the chord family `L(u, λ)` is critical iff `λ = ρ_-(u) / Σ_ρ(u)`. -/
theorem HasCommonAnglePairAt.eventually_chordFamily_critical_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ᶠ u in 𝓝 0, ∀ lam : ℝ,
      det2 (deriv (fun s ↦ chordFamily γp γm (s, lam)) u)
        (deriv (fun l ↦ chordFamily γp γm (u, l)) lam) = 0 ↔
          lam = ρm u / radiusSum ρp ρm u := by
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hdet_cd := contDiffAt_chordDet hpair
  filter_upwards [hpair.eventually_deriv_chordFamily_fst, hsum_cd.continuousAt.eventually_ne hsum,
    hdet_cd.continuousAt.eventually_ne (chordDet_ne_zero htrans)] with u hu hsu hdu lam
  rw [hu lam, deriv_chordFamily_snd, det2_smul_left, det2_antisymm (unitTangent (u + θ₀)),
    mul_neg, neg_eq_zero, mul_eq_zero, or_iff_left hdu, sub_eq_zero,
    eq_div_iff hsu]

/-- Specialization of `eventually_chordFamily_critical_iff` at `u = 0`. -/
theorem HasCommonAnglePairAt.chordFamily_critical_iff_zero
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ lam : ℝ,
      det2 (deriv (fun s ↦ chordFamily γp γm (s, lam)) 0)
        (deriv (fun l ↦ chordFamily γp γm (0, l)) lam) = 0 ↔
          lam = ρm 0 / radiusSum ρp ρm 0 :=
  (hpair.eventually_chordFamily_critical_iff htrans hsum).self_of_nhds

/-- Smoothness of the finite CSS branch `S` at `0` when `Σ_ρ(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.contDiffAt_cssCurve
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ContDiffAt ℝ ∞ (cssCurve γp γm ρp ρm) 0 := by
  have hΔ := hpair.contDiffAt_chordVec
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨_, hγm, hρp, hρm, _, _⟩
  rw [cssCurve_def]
  exact hγm.add ((hρm.div (by simpa [radiusSum_def] using hρp.add hρm) hsum).smul hΔ)

/-- **Proposition 3.7** (CSS velocity): near `0`,
`S'(u) = (ρ_- / Σ_ρ)'(u) Δ_γ(u) = (J_ρ(u) / Σ_ρ(u)^2) Δ_γ(u)`. -/
theorem HasCommonAnglePairAt.eventually_deriv_cssCurve
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ᶠ u in 𝓝 0,
      deriv (cssCurve γp γm ρp ρm) u =
          deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u • chordVec γp γm u ∧
        deriv (cssCurve γp γm ρp ρm) u =
          (radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2) • chordVec γp γm u := by
  have hΔ := hpair.eventually_deriv_chordVec
  have hΔcd := hpair.contDiffAt_chordVec
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨_, hγm, hρp, hρm, _, hdγm⟩
  filter_upwards [hΔ, hdγm, hsum_cd.continuousAt.eventually_ne hsum,
    eventually_differentiableAt_of_contDiffAt hγm,
    eventually_differentiableAt_of_contDiffAt hρp,
    eventually_differentiableAt_of_contDiffAt hρm,
    eventually_differentiableAt_of_contDiffAt hΔcd] with u huΔ hum hsu hdm hdp hdmρ hdΔ
  have hsum_d : HasDerivAt (radiusSum ρp ρm) (deriv ρp u + deriv ρm u) u := by
    simpa [radiusSum_def] using hdp.hasDerivAt.fun_add hdmρ.hasDerivAt
  have hq : HasDerivAt (fun s ↦ ρm s / radiusSum ρp ρm s)
      ((deriv ρm u * radiusSum ρp ρm u - ρm u * (deriv ρp u + deriv ρm u)) /
        (radiusSum ρp ρm u) ^ 2) u :=
    hdmρ.hasDerivAt.fun_div hsum_d hsu
  have hq_val : deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u =
      radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2 := by
    rw [hq.deriv, radiusWronskian_apply, radiusSum_apply]
    ring_nf
  have hS : HasDerivAt (cssCurve γp γm ρp ρm)
      (deriv γm u +
        ((ρm u / radiusSum ρp ρm u) • deriv (chordVec γp γm) u +
          deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u • chordVec γp γm u)) u := by
    rw [cssCurve_def]
    exact hdm.hasDerivAt.fun_add (hq.differentiableAt.hasDerivAt.fun_smul hdΔ.hasDerivAt)
  have hS1 : deriv (cssCurve γp γm ρp ρm) u =
      deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u • chordVec γp γm u := by
    rw [hS.deriv, hum, huΔ, smul_smul, div_mul_cancel₀ _ hsu]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact ⟨hS1, by rw [hS1, hq_val]⟩

/-! ### 3. Corollary 3.8: Discriminant of Affine Equidistants -/

/-- **Corollary 3.8**: velocity of the affine `lam`-equidistant
`E_lam` near `0`. -/
theorem HasCommonAnglePairAt.eventually_deriv_affineEquidistant
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (lam : ℝ) :
    ∀ᶠ u in 𝓝 0,
      deriv (affineEquidistant γp γm lam) u =
          (lam * ρp u - (1 - lam) * ρm u) • unitTangent (u + θ₀) ∧
        deriv (affineEquidistant γp γm lam) u =
          (lam * radiusSum ρp ρm u - ρm u) • unitTangent (u + θ₀) := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, _, _, hdγp, hdγm⟩
  filter_upwards [hdγp, hdγm, eventually_differentiableAt_of_contDiffAt hγp,
    eventually_differentiableAt_of_contDiffAt hγm] with u hup hum hdp hdm
  have hd : HasDerivAt (affineEquidistant γp γm lam)
      (lam • deriv γp u + (1 - lam) • deriv γm u) u := by
    rw [affineEquidistant_def]
    exact (hdp.hasDerivAt.const_smul lam).fun_add (hdm.hasDerivAt.const_smul (1 - lam))
  rw [hd.deriv, hup, hum]
  refine ⟨?_, ?_⟩ <;>
  · ext i
    simp only [radiusSum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The affine equidistant `E_lam(u)` at `lam = ρ_-(u) / Σ_ρ(u)` coincides with `S(u)`. -/
theorem affineEquidistant_eq_cssCurve (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (u : ℝ) :
    affineEquidistant γp γm (ρm u / radiusSum ρp ρm u) u = cssCurve γp γm ρp ρm u :=
  (affineEquidistant_eq_chordFamily γp γm (ρm u / radiusSum ρp ρm u) u).trans
    (chordFamily_eq_cssCurve γp γm ρp ρm u)

/-- **Corollary 3.8**: near `0`, `E_lam` is
singular at `u` iff `lam = ρ_-(u) / Σ_ρ(u)`. -/
theorem HasCommonAnglePairAt.affineEquidistant_singular_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ᶠ u in 𝓝 0, ∀ lam : ℝ,
      deriv (affineEquidistant γp γm lam) u = 0 ↔ lam = ρm u / radiusSum ρp ρm u := by
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, _, _, hdγp, hdγm⟩
  filter_upwards [hdγp, hdγm, hsum_cd.continuousAt.eventually_ne hsum,
    eventually_differentiableAt_of_contDiffAt hγp,
    eventually_differentiableAt_of_contDiffAt hγm] with u hup hum hsu hdp hdm lam
  have hd : HasDerivAt (affineEquidistant γp γm lam)
      (lam • deriv γp u + (1 - lam) • deriv γm u) u := by
    rw [affineEquidistant_def]
    exact (hdp.hasDerivAt.const_smul lam).fun_add (hdm.hasDerivAt.const_smul (1 - lam))
  have hspeed : deriv (affineEquidistant γp γm lam) u =
      (lam * radiusSum ρp ρm u - ρm u) • unitTangent (u + θ₀) := by
    rw [hd.deriv, hup, hum]
    ext i
    simp only [radiusSum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hspeed, smul_eq_zero, or_iff_left (unitTangent_ne_zero _), sub_eq_zero, eq_div_iff hsu]

/-- At every singular point of `E_lam` near `0`, the singular value equals `S(u)`. -/
theorem HasCommonAnglePairAt.eventually_affineEquidistant_singular_value
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ᶠ u in 𝓝 0, ∀ lam : ℝ,
      deriv (affineEquidistant γp γm lam) u = 0 →
        affineEquidistant γp γm lam u = cssCurve γp γm ρp ρm u := by
  filter_upwards [hpair.affineEquidistant_singular_iff hsum] with u hu lam hsing
  rw [(hu lam).mp hsing, affineEquidistant_eq_cssCurve]

/-! ### 4. Chord-Angle Front Representation of the CSS (eqs (17)-(20)) -/

/-- Unit chord direction `e_Δ(u) = Δ_γ(u) / ‖Δ_γ(u)‖`. -/
noncomputable def cssChordUnit (γp γm : ℝ → ℝ²) (u : ℝ) : ℝ² :=
  ‖chordVec γp γm u‖⁻¹ • chordVec γp γm u

theorem cssChordUnit_def (γp γm : ℝ → ℝ²) :
    cssChordUnit γp γm = fun u ↦ ‖chordVec γp γm u‖⁻¹ • chordVec γp γm u := by rfl

@[simp]
theorem cssChordUnit_apply (γp γm : ℝ → ℝ²) (u : ℝ) :
    cssChordUnit γp γm u = ‖chordVec γp γm u‖⁻¹ • chordVec γp γm u := by rfl

/-- Signed speed `σ(u) = J_ρ(u) ‖Δ_γ(u)‖^3 / (Σ_ρ(u)^3 det(Δ_γ(u), e(u)))` of the CSS in the
chord-angle parameter. -/
noncomputable def cssSignedSpeed (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ u : ℝ) : ℝ :=
  radiusWronskian ρp ρm u * ‖chordVec γp γm u‖ ^ 3 /
    ((radiusSum ρp ρm u) ^ 3 * det2 (chordVec γp γm u) (unitTangent (u + θ₀)))

theorem cssSignedSpeed_def (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) :
    cssSignedSpeed γp γm ρp ρm θ₀ = fun u ↦
      radiusWronskian ρp ρm u * ‖chordVec γp γm u‖ ^ 3 /
        ((radiusSum ρp ρm u) ^ 3 * det2 (chordVec γp γm u) (unitTangent (u + θ₀))) := by rfl

@[simp]
theorem cssSignedSpeed_apply (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ u : ℝ) :
    cssSignedSpeed γp γm ρp ρm θ₀ u =
      radiusWronskian ρp ρm u * ‖chordVec γp γm u‖ ^ 3 /
        ((radiusSum ρp ρm u) ^ 3 * det2 (chordVec γp γm u) (unitTangent (u + θ₀))) := by rfl

/-- Chord-angle differential operator `D_φ = (‖Δ_γ‖^2 / (Σ_ρ det(Δ_γ, e))) d/du`. -/
noncomputable def chordAngleOp (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ)
    (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (‖chordVec γp γm u‖ ^ 2 /
    (radiusSum ρp ρm u * det2 (chordVec γp γm u) (unitTangent (u + θ₀)))) * deriv f u

theorem chordAngleOp_def (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) (f : ℝ → ℝ) :
    chordAngleOp γp γm ρp ρm θ₀ f = fun u ↦
      (‖chordVec γp γm u‖ ^ 2 /
        (radiusSum ρp ρm u * det2 (chordVec γp γm u) (unitTangent (u + θ₀)))) * deriv f u := by rfl

@[simp]
theorem chordAngleOp_apply (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ)
    (f : ℝ → ℝ) (u : ℝ) :
    chordAngleOp γp γm ρp ρm θ₀ f u =
      (‖chordVec γp γm u‖ ^ 2 /
        (radiusSum ρp ρm u * det2 (chordVec γp γm u) (unitTangent (u + θ₀)))) * deriv f u := by rfl

/-- Jet coefficient `σ_j = (D_φ^j σ)(0)` of the CSS signed speed. -/
noncomputable def cssSigmaJet (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) (j : ℕ) : ℝ :=
  ((chordAngleOp γp γm ρp ρm θ₀)^[j] (cssSignedSpeed γp γm ρp ρm θ₀)) 0

theorem cssSigmaJet_def (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) :
    cssSigmaJet γp γm ρp ρm θ₀ = fun j ↦
      ((chordAngleOp γp γm ρp ρm θ₀)^[j] (cssSignedSpeed γp γm ρp ρm θ₀)) 0 := by rfl

@[simp]
theorem cssSigmaJet_apply (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) (j : ℕ) :
    cssSigmaJet γp γm ρp ρm θ₀ j =
      ((chordAngleOp γp γm ρp ρm θ₀)^[j] (cssSignedSpeed γp γm ρp ρm θ₀)) 0 := by rfl

private lemma chordVec_ne_zero_of_transverse {γp γm : ℝ → ℝ²} {θ₀ : ℝ}
    (htrans : IsTransverseChordAt γp γm θ₀ 0) : chordVec γp γm 0 ≠ 0 := by
  intro h0
  rw [isTransverseChordAt_iff, h0, det2_zero_left] at htrans
  exact htrans rfl

private lemma contDiffAt_radiusWronskian {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ContDiffAt ℝ ∞ (radiusWronskian ρp ρm) 0 := by
  rw [radiusWronskian_def]
  exact ((hpair_ρp hpair).mul (contDiffAt_deriv_of_infty (hpair_ρm hpair))).sub
    ((hpair_ρm hpair).mul (contDiffAt_deriv_of_infty (hpair_ρp hpair)))

/-- Smoothness of `cssSignedSpeed` at `0` under transversality and `Σ_ρ(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.contDiffAt_cssSignedSpeed
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ContDiffAt ℝ ∞ (cssSignedSpeed γp γm ρp ρm θ₀) 0 := by
  have hΔ0 : chordVec γp γm 0 ≠ 0 := chordVec_ne_zero_of_transverse htrans
  have hnorm_cd : ContDiffAt ℝ ∞ (fun u ↦ ‖chordVec γp γm u‖) 0 :=
    hpair.contDiffAt_chordVec.norm ℝ hΔ0
  have hJ_cd : ContDiffAt ℝ ∞ (radiusWronskian ρp ρm) 0 := contDiffAt_radiusWronskian hpair
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hdet_cd := contDiffAt_chordDet hpair
  rw [cssSignedSpeed_def]
  exact (hJ_cd.mul (hnorm_cd.pow 3)).div ((hsum_cd.pow 3).mul hdet_cd)
    (mul_ne_zero (pow_ne_zero 3 hsum) (chordDet_ne_zero htrans))

/-- Existence of a smooth chord angle `φ` near `0`, realizing the CSS as a regular-angle front
with tangent `e_Δ`. -/
theorem HasCommonAnglePairAt.exists_cssChordAngle
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∃ φ : ℝ → ℝ,
      ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ u in 𝓝 0, unitTangent (φ u) = cssChordUnit γp γm u) ∧
      (∀ᶠ u in 𝓝 0, deriv φ u =
        radiusSum ρp ρm u * det2 (chordVec γp γm u) (unitTangent (u + θ₀)) /
          ‖chordVec γp γm u‖ ^ 2) ∧
      IsAngularlyRegularAt φ 0 ∧
      HasLegendreDataAt (cssCurve γp γm ρp ρm)
        (fun u ↦ (radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2) *
          ‖chordVec γp γm u‖) φ 0 ∧
      IsFrontAt (cssCurve γp γm ρp ρm) (unitNormal ∘ φ) 0 := by
  have hΔ0 : chordVec γp γm 0 ≠ 0 := chordVec_ne_zero_of_transverse htrans
  have hΔ_cd : ContDiffAt ℝ ∞ (chordVec γp γm) 0 := hpair.contDiffAt_chordVec
  have hnorm_cd : ContDiffAt ℝ ∞ (fun u ↦ ‖chordVec γp γm u‖) 0 := hΔ_cd.norm ℝ hΔ0
  have hnorm_inv_cd : ContDiffAt ℝ ∞ (fun u ↦ ‖chordVec γp γm u‖⁻¹) 0 :=
    hnorm_cd.inv (norm_ne_zero_iff.mpr hΔ0)
  have he_cd : ContDiffAt ℝ ∞ (cssChordUnit γp γm) 0 := by
    rw [cssChordUnit_def]
    exact hnorm_inv_cd.smul hΔ_cd
  have he0_norm : ‖cssChordUnit γp γm 0‖ = 1 := by
    rw [cssChordUnit_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔ0)]
  obtain ⟨φ₀, hφ₀⟩ := exists_angle_unitTangent (cssChordUnit γp γm 0) he0_norm
  let c : ℝ → ℝ := fun u ↦ inner ℝ (cssChordUnit γp γm u) (unitTangent φ₀)
  let s : ℝ → ℝ := fun u ↦ inner ℝ (cssChordUnit γp γm u) (unitNormal φ₀)
  let φ : ℝ → ℝ := fun u ↦ φ₀ + Real.arctan (s u / c u)
  have hc_cd : ContDiffAt ℝ ∞ c 0 := he_cd.inner ℝ contDiffAt_const
  have hs_cd : ContDiffAt ℝ ∞ s 0 := he_cd.inner ℝ contDiffAt_const
  have hc0 : c 0 = 1 := by dsimp [c]; rw [← hφ₀, inner_unitTangent_self]
  have hφ_cd : ContDiffAt ℝ ∞ φ 0 :=
    contDiffAt_const.add
      (Real.contDiff_arctan.contDiffAt.comp 0
        (hs_cd.div hc_cd (by rw [hc0]; exact one_ne_zero)))
  have hc_pos : ∀ᶠ u in 𝓝 0, 0 < c u :=
    hc_cd.continuousAt.eventually (lt_mem_nhds (by rw [hc0]; exact zero_lt_one))
  have hΔ_ne : ∀ᶠ u in 𝓝 0, chordVec γp γm u ≠ 0 := hΔ_cd.continuousAt.eventually_ne hΔ0
  have hunit : ∀ᶠ u in 𝓝 0, unitTangent (φ u) = cssChordUnit γp γm u := by
    filter_upwards [hc_pos, hΔ_ne] with u hcu hΔu
    have heu_norm : ‖cssChordUnit γp γm u‖ = 1 := by
      rw [cssChordUnit_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔu)]
    have hdecomp := eq_add_smul_unitTangent_unitNormal (cssChordUnit γp γm u) φ₀
    have hnorm_sq : s u ^ 2 + c u ^ 2 = 1 := by
      have h1 : inner ℝ (cssChordUnit γp γm u) (cssChordUnit γp γm u) = 1 := by
        rw [real_inner_self_eq_norm_sq, heu_norm, one_pow]
      have hd : cssChordUnit γp γm u = c u • unitTangent φ₀ + s u • unitNormal φ₀ := hdecomp
      rw [hd, inner_add_left, inner_add_right, inner_add_right] at h1
      simp only [real_inner_smul_left, real_inner_smul_right, inner_unitTangent_self,
        inner_unitTangent_unitNormal, inner_unitNormal_unitTangent, inner_unitNormal_self] at h1
      nlinarith
    have hdenom : Real.sqrt (1 + (s u / c u) ^ 2) = (c u)⁻¹ := by
      have hne : c u ≠ 0 := ne_of_gt hcu
      rw [show 1 + (s u / c u) ^ 2 = ((c u)⁻¹) ^ 2 by field_simp [hne]; linarith]
      exact Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hcu))
    have hcos_at : Real.cos (Real.arctan (s u / c u)) = c u := by
      rw [Real.cos_arctan, hdenom, one_div, inv_inv]
    have hsin_at : Real.sin (Real.arctan (s u / c u)) = s u := by
      rw [Real.sin_arctan, hdenom, div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt hcu)]
    have hrot : unitTangent (φ u) = c u • unitTangent φ₀ + s u • unitNormal φ₀ := by
      ext i; fin_cases i
      · simp [φ, Real.cos_add, hcos_at, hsin_at]; ring
      · simp [φ, Real.sin_add, hcos_at, hsin_at]; ring
    rw [hrot]; exact hdecomp.symm
  have hφ_deriv : ∀ᶠ u in 𝓝 0, deriv φ u =
      radiusSum ρp ρm u * det2 (chordVec γp γm u) (unitTangent (u + θ₀)) /
        ‖chordVec γp γm u‖ ^ 2 := by
    filter_upwards [hunit.eventually_nhds, eventually_differentiableAt_of_contDiffAt hφ_cd,
      eventually_differentiableAt_of_contDiffAt hnorm_inv_cd,
      eventually_differentiableAt_of_contDiffAt hΔ_cd,
      hpair.eventually_deriv_chordVec] with u hu hφu hinvu hΔu hΔ'
    have h1 : deriv (fun t ↦ unitTangent (φ t)) u = deriv φ u • unitNormal (φ u) :=
      deriv_unitTangent_comp hφu
    have h2 : deriv (cssChordUnit γp γm) u =
        ‖chordVec γp γm u‖⁻¹ • deriv (chordVec γp γm) u +
          deriv (fun t ↦ ‖chordVec γp γm t‖⁻¹) u • chordVec γp γm u := by
      rw [cssChordUnit_def]
      exact (hinvu.hasDerivAt.fun_smul hΔu.hasDerivAt).deriv
    have heq_d : deriv φ u • unitNormal (φ u) = deriv (cssChordUnit γp γm) u := by
      rw [← h1, Filter.EventuallyEq.deriv_eq hu]
    have hdet := congrArg (det2 (unitTangent (φ u))) heq_d
    rw [det2_smul_right, det2_unitTangent_unitNormal, mul_one, hu.self_of_nhds, h2,
      cssChordUnit_apply, det2_add_right, det2_smul_left, det2_smul_right, hΔ',
      det2_smul_right, det2_smul_left, det2_smul_right, det2_self,
      mul_zero, mul_zero, add_zero] at hdet
    rw [hdet]
    ring
  have hφ_reg : IsAngularlyRegularAt φ 0 := by
    rw [isAngularlyRegularAt_iff, hφ_deriv.self_of_nhds]
    rw [isTransverseChordAt_iff] at htrans
    exact div_ne_zero (mul_ne_zero hsum (by simpa using htrans))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hΔ0))
  let ℓ : ℝ → ℝ := fun u ↦
    (radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2) * ‖chordVec γp γm u‖
  have hℓ_cd : ContDiffAt ℝ ∞ ℓ 0 := by
    have hJ_cd := contDiffAt_radiusWronskian hpair
    have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
    exact ((hJ_cd.div (hsum_cd.pow 2) (pow_ne_zero 2 hsum)).mul hnorm_cd)
  have hleg : HasLegendreDataAt (cssCurve γp γm ρp ρm) ℓ φ 0 := by
    rw [hasLegendreDataAt_iff]
    refine ⟨hpair.contDiffAt_cssCurve hsum, hℓ_cd, hφ_cd, ?_⟩
    filter_upwards [hpair.eventually_deriv_cssCurve hsum, hunit, hΔ_ne] with u hSu htu hΔu
    rw [hSu.2, htu, cssChordUnit_apply, smul_smul]
    congr 1
    have hn : ‖chordVec γp γm u‖ ≠ 0 := norm_ne_zero_iff.mpr hΔu
    dsimp only [ℓ]
    field_simp [hn]
  refine ⟨φ, hφ_cd, hunit, hφ_deriv, hφ_reg, hleg, ?_⟩
  exact hleg.isFrontAt_iff.mpr (Or.inr (by simpa [isAngularlyRegularAt_iff] using hφ_reg))

/-- Chord-angle reparametrization `τ` of the CSS near `0`: `S ∘ τ` has angular parameter
`v + φ₀` with signed speed `σ ∘ τ`, and all iterated derivatives `(σ ∘ τ)^(j)(0)` equal the
operator jets `σ_j = (D_φ^j σ)(0)`. -/
theorem HasCommonAnglePairAt.exists_cssAngularParamAt
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∃ φ₀ : ℝ, ∃ τ : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ τ.source ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ τ.symm 0 ∧
      deriv τ 0 ≠ 0 ∧
      HasAngularParamAt (cssCurve γp γm ρp ρm ∘ τ)
        (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) φ₀ 0 ∧
      ∀ j : ℕ, iteratedDeriv j (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) 0 =
        cssSigmaJet γp γm ρp ρm θ₀ j := by
  obtain ⟨φ, hφ_cd, _, hφ_deriv, hφ_reg, hleg, _⟩ :=
    hpair.exists_cssChordAngle htrans hsum
  obtain ⟨τ, h0_src, hτ0, hτ_cd, hτs_cd, hφτ, hang⟩ := hleg.exists_angularParamAt hφ_reg
  have hσ_cd : ContDiffAt ℝ ∞ (cssSignedSpeed γp γm ρp ρm θ₀) 0 :=
    hpair.contDiffAt_cssSignedSpeed htrans hsum
  have hτ_tend : Tendsto τ (𝓝 0) (𝓝 0) := by simpa [hτ0] using hτ_cd.continuousAt.tendsto
  have hΔ0 : chordVec γp γm 0 ≠ 0 := chordVec_ne_zero_of_transverse htrans
  have hΔ_ne : ∀ᶠ u in 𝓝 0, chordVec γp γm u ≠ 0 :=
    hpair.contDiffAt_chordVec.continuousAt.eventually_ne hΔ0
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hsum_ne : ∀ᶠ u in 𝓝 0, radiusSum ρp ρm u ≠ 0 :=
    hsum_cd.continuousAt.eventually_ne hsum
  have hdet_cd := contDiffAt_chordDet hpair
  have hdet_ne : ∀ᶠ u in 𝓝 0, det2 (chordVec γp γm u) (unitTangent (u + θ₀)) ≠ 0 :=
    hdet_cd.continuousAt.eventually_ne (chordDet_ne_zero htrans)
  let w : ℝ → ℝ := fun u ↦ ‖chordVec γp γm u‖ ^ 2 /
    (radiusSum ρp ρm u * det2 (chordVec γp γm u) (unitTangent (u + θ₀)))
  have hw_cd : ContDiffAt ℝ ∞ w 0 := by
    have hnorm_cd := hpair.contDiffAt_chordVec.norm ℝ hΔ0
    exact (hnorm_cd.pow 2).div (hsum_cd.mul hdet_cd)
      (mul_ne_zero hsum (chordDet_ne_zero htrans))
  have hdτ_ev : ∀ᶠ v in 𝓝 0, deriv τ v = w (τ v) ∧ deriv τ v ≠ 0 := by
    filter_upwards [hφτ.eventually_nhds, eventually_differentiableAt_of_contDiffAt hτ_cd,
      hτ_tend.eventually (eventually_differentiableAt_of_contDiffAt hφ_cd),
      hτ_tend.eventually hφ_deriv, hτ_tend.eventually hΔ_ne,
      hτ_tend.eventually hsum_ne, hτ_tend.eventually hdet_ne] with
      v hv hτv hφv hφ' hΔv hsumv hdetv
    have hcomp : deriv (fun s ↦ φ (τ s)) v = 1 := by
      rw [Filter.EventuallyEq.deriv_eq hv]
      exact (hasDerivAt_add_const_id v (φ 0)).deriv
    have hmul : deriv φ (τ v) * deriv τ v = 1 :=
      (hφv.hasDerivAt.comp v hτv.hasDerivAt).deriv.symm.trans hcomp
    have hdτ_ne : deriv τ v ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have hdτ_inv : deriv τ v = (deriv φ (τ v))⁻¹ := eq_inv_of_mul_eq_one_right hmul
    refine ⟨?_, hdτ_ne⟩
    rw [hdτ_inv, hφ', inv_div]
  have hext_eq : extendedRadius
      (fun u ↦ (radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2) * ‖chordVec γp γm u‖) φ τ
      =ᶠ[𝓝 0] (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) := by
    filter_upwards [hτ_tend.eventually hφ_deriv, hτ_tend.eventually hΔ_ne,
      hτ_tend.eventually hsum_ne, hτ_tend.eventually hdet_ne] with v hφ' hΔv hsumv hdetv
    rw [extendedRadius_apply, hφ', Function.comp_apply, cssSignedSpeed_apply]
    have hnv : ‖chordVec γp γm (τ v)‖ ≠ 0 := norm_ne_zero_iff.mpr hΔv
    field_simp [hnv, hsumv, hdetv]
  have hangσ : HasAngularParamAt (cssCurve γp γm ρp ρm ∘ τ)
      (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) (φ 0) 0 := by
    rw [hasAngularParamAt_iff] at hang ⊢
    refine ⟨hang.1, (hτ0.symm ▸ hσ_cd).comp 0 hτ_cd, ?_⟩
    filter_upwards [hang.2.2, hext_eq] with v hv hev
    rw [hv, hev]
  let D := chordAngleOp γp γm ρp ρm θ₀
  let σ := cssSignedSpeed γp γm ρp ρm θ₀
  have hjet : ∀ j : ℕ, ContDiffAt ℝ ∞ (D^[j] σ) 0 ∧
      iteratedDeriv j (σ ∘ τ) =ᶠ[𝓝 0] (D^[j] σ) ∘ τ := by
    intro j
    induction j with
    | zero =>
      exact ⟨hσ_cd, Eventually.of_forall fun _ ↦ rfl⟩
    | succ j ih =>
      rcases ih with ⟨hg_cd, heq⟩
      have hDg_cd : ContDiffAt ℝ ∞ (D^[j + 1] σ) 0 := by
        rw [Function.iterate_succ_apply']
        have h : D (D^[j] σ) = fun u ↦ w u * deriv (D^[j] σ) u := funext fun _ ↦ rfl
        rw [h]
        exact hw_cd.mul (contDiffAt_deriv_of_infty hg_cd)
      refine ⟨hDg_cd, ?_⟩
      filter_upwards [heq.eventually_nhds, eventually_differentiableAt_of_contDiffAt hτ_cd,
        hτ_tend.eventually (eventually_differentiableAt_of_contDiffAt hg_cd),
        hdτ_ev] with v hv hτv hgv hdτv
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hv, Function.iterate_succ_apply',
        Function.comp_apply]
      dsimp only [D]
      rw [chordAngleOp_apply]
      have hc : deriv (fun s ↦ (D^[j] σ) (τ s)) v = deriv τ v * deriv (D^[j] σ) (τ v) := by
        rw [← Function.comp_def (D^[j] σ) τ, (hgv.hasDerivAt.comp v hτv.hasDerivAt).deriv, mul_comm]
      change deriv (fun s ↦ (D^[j] σ) (τ s)) v = w (τ v) * deriv (D^[j] σ) (τ v)
      rw [hc, hdτv.1]
  refine ⟨φ 0, τ, h0_src, hτ0, hτ_cd, hτs_cd, hdτ_ev.self_of_nhds.2, hangσ, fun j ↦ ?_⟩
  have h0 := (hjet j).2.self_of_nhds
  simpa [D, σ, cssSigmaJet_apply, hτ0] using h0

/-- Exact vanishing-order equivalence between the CSS signed speed `σ` and the radius Wronskian
`J_ρ` at `0`. -/
theorem HasCommonAnglePairAt.hasVanishingOrderAt_cssSignedSpeed_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {m : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ContDiff.HasVanishingOrderAt (cssSignedSpeed γp γm ρp ρm θ₀) 0 m ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 m := by
  have hΔ0 : chordVec γp γm 0 ≠ 0 := chordVec_ne_zero_of_transverse htrans
  have hnorm_cd : ContDiffAt ℝ ∞ (fun u ↦ ‖chordVec γp γm u‖) 0 :=
    hpair.contDiffAt_chordVec.norm ℝ hΔ0
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hdet_cd := contDiffAt_chordDet hpair
  let g : ℝ → ℝ := fun u ↦ ‖chordVec γp γm u‖ ^ 3 /
    ((radiusSum ρp ρm u) ^ 3 * det2 (chordVec γp γm u) (unitTangent (u + θ₀)))
  have hg_cd : ContDiffAt ℝ ∞ g 0 :=
    (hnorm_cd.pow 3).div ((hsum_cd.pow 3).mul hdet_cd)
      (mul_ne_zero (pow_ne_zero 3 hsum) (chordDet_ne_zero htrans))
  have hg0 : g 0 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr hΔ0))
      (mul_ne_zero (pow_ne_zero 3 hsum) (chordDet_ne_zero htrans))
  have hJ_cd : ContDiffAt ℝ ∞ (radiusWronskian ρp ρm) 0 := contDiffAt_radiusWronskian hpair
  have hfac : cssSignedSpeed γp γm ρp ρm θ₀ = fun u ↦ g u • radiusWronskian ρp ρm u := by
    funext u
    rw [cssSignedSpeed_apply, smul_eq_mul]
    dsimp only [g]
    ring
  rw [hfac]
  exact ContDiff.HasVanishingOrderAt.smul_left hg_cd hJ_cd hg0

/-! ### 5. Proposition 3.10: CSS Cuspidal Curvature -/

private lemma eventually_deriv_cssRatio
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ᶠ u in 𝓝 0, deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u =
      radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2 := by
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  filter_upwards [hsum_cd.continuousAt.eventually_ne hsum,
    eventually_differentiableAt_of_contDiffAt (hpair_ρp hpair),
    eventually_differentiableAt_of_contDiffAt (hpair_ρm hpair)] with u hsu hdp hdm
  have hsum_d : HasDerivAt (radiusSum ρp ρm) (deriv ρp u + deriv ρm u) u := by
    simpa [radiusSum_def] using hdp.hasDerivAt.fun_add hdm.hasDerivAt
  have hq := hdm.hasDerivAt.fun_div hsum_d hsu
  rw [hq.deriv, radiusWronskian_apply, radiusSum_apply]
  ring_nf

/-- Second derivative of the CSS division ratio `ρ_- / Σ_ρ` at a critical point `J_ρ(0) = 0`. -/
theorem HasCommonAnglePairAt.cssRatio_second_deriv
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hJ0 : radiusWronskian ρp ρm 0 = 0) :
    iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 =
      deriv (radiusWronskian ρp ρm) 0 / (radiusSum ρp ρm 0) ^ 2 := by
  have hq' := eventually_deriv_cssRatio hpair hsum
  have hJ_diff : DifferentiableAt ℝ (radiusWronskian ρp ρm) 0 :=
    (contDiffAt_radiusWronskian hpair).differentiableAt (by simp)
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hsum2_diff : DifferentiableAt ℝ (fun u ↦ (radiusSum ρp ρm u) ^ 2) 0 :=
    (hsum_cd.pow 2).differentiableAt (by simp)
  have hd : HasDerivAt (fun u ↦ radiusWronskian ρp ρm u / (radiusSum ρp ρm u) ^ 2)
      ((deriv (radiusWronskian ρp ρm) 0 * (radiusSum ρp ρm 0) ^ 2 -
        radiusWronskian ρp ρm 0 * deriv (fun u ↦ (radiusSum ρp ρm u) ^ 2) 0) /
          ((radiusSum ρp ρm 0) ^ 2) ^ 2) 0 :=
    hJ_diff.hasDerivAt.fun_div hsum2_diff.hasDerivAt (pow_ne_zero 2 hsum)
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hq', hd.deriv, hJ0,
    zero_mul, sub_zero]
  field_simp [hsum]

private lemma eventually_iteratedDeriv_two_cssCurve
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    ∀ᶠ u in 𝓝 0, iteratedDeriv 2 (cssCurve γp γm ρp ρm) u =
      iteratedDeriv 2 (fun s ↦ ρm s / radiusSum ρp ρm s) u • chordVec γp γm u +
        (deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u * radiusSum ρp ρm u) •
          unitTangent (u + θ₀) := by
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hq_cd : ContDiffAt ℝ ∞ (fun s ↦ ρm s / radiusSum ρp ρm s) 0 :=
    (hpair_ρm hpair).div hsum_cd hsum
  have hq'_cd := contDiffAt_deriv_of_infty hq_cd
  filter_upwards [(hpair.eventually_deriv_cssCurve hsum).eventually_nhds,
    hpair.eventually_deriv_chordVec, eventually_differentiableAt_of_contDiffAt hq'_cd,
    eventually_differentiableAt_of_contDiffAt hpair.contDiffAt_chordVec] with
    u hu hΔ' hq'u hΔu
  have h1 : deriv (cssCurve γp γm ρp ρm) =ᶠ[𝓝 u]
      fun s ↦ deriv (fun t ↦ ρm t / radiusSum ρp ρm t) s • chordVec γp γm s :=
    hu.mono fun _ h ↦ h.1
  have hd : HasDerivAt (fun s ↦ deriv (fun t ↦ ρm t / radiusSum ρp ρm t) s • chordVec γp γm s)
      (deriv (fun t ↦ ρm t / radiusSum ρp ρm t) u • deriv (chordVec γp γm) u +
        iteratedDeriv 2 (fun t ↦ ρm t / radiusSum ρp ρm t) u • chordVec γp γm u) u := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hq'u.hasDerivAt.fun_smul hΔu.hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1, hd.deriv, hΔ',
    smul_smul, add_comm]

/-- Second derivative of the finite CSS branch `S` at a critical point `J_ρ(0) = 0`. -/
theorem HasCommonAnglePairAt.cssCurve_iteratedDeriv_two
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hJ0 : radiusWronskian ρp ρm 0 = 0) :
    iteratedDeriv 2 (cssCurve γp γm ρp ρm) 0 =
      iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 • chordVec γp γm 0 := by
  have hq'0 : deriv (fun s ↦ ρm s / radiusSum ρp ρm s) 0 = 0 := by
    rw [(eventually_deriv_cssRatio hpair hsum).self_of_nhds, hJ0, zero_div]
  have h2 := (eventually_iteratedDeriv_two_cssCurve hpair hsum).self_of_nhds
  rw [h2, hq'0, zero_mul, zero_smul, add_zero]

/-- Third derivative of the finite CSS branch `S` at a critical point `J_ρ(0) = 0`. -/
theorem HasCommonAnglePairAt.cssCurve_iteratedDeriv_three
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hJ0 : radiusWronskian ρp ρm 0 = 0) :
    iteratedDeriv 3 (cssCurve γp γm ρp ρm) 0 =
      iteratedDeriv 3 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 • chordVec γp γm 0 +
        (2 * iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 *
          radiusSum ρp ρm 0) • unitTangent θ₀ := by
  have h2 := eventually_iteratedDeriv_two_cssCurve hpair hsum
  have hsum_cd : ContDiffAt ℝ ∞ (radiusSum ρp ρm) 0 := contDiffAt_radiusSum hpair
  have hq_cd : ContDiffAt ℝ ∞ (fun s ↦ ρm s / radiusSum ρp ρm s) 0 :=
    (hpair_ρm hpair).div hsum_cd hsum
  have hq'0 : deriv (fun s ↦ ρm s / radiusSum ρp ρm s) 0 = 0 := by
    rw [(eventually_deriv_cssRatio hpair hsum).self_of_nhds, hJ0, zero_div]
  have hq2_diff : DifferentiableAt ℝ (iteratedDeriv 2 (fun s ↦ ρm s / radiusSum ρp ρm s)) 0 :=
    (contDiffAt_iteratedDeriv_of_infty hq_cd 2).differentiableAt (by simp)
  have hΔ_diff : DifferentiableAt ℝ (chordVec γp γm) 0 :=
    hpair.contDiffAt_chordVec.differentiableAt (by simp)
  have hq1_diff : DifferentiableAt ℝ (deriv (fun s ↦ ρm s / radiusSum ρp ρm s)) 0 :=
    (contDiffAt_deriv_of_infty hq_cd).differentiableAt (by simp)
  have hsum_diff : DifferentiableAt ℝ (radiusSum ρp ρm) 0 := hsum_cd.differentiableAt (by simp)
  have ht := hasDerivAt_unitTangent_comp (θ := fun u ↦ u + θ₀)
    (hasDerivAt_add_const_id 0 θ₀).differentiableAt
  rw [(hasDerivAt_add_const_id 0 θ₀).deriv, one_smul, zero_add] at ht
  have hd1 : HasDerivAt
      (fun u ↦ iteratedDeriv 2 (fun s ↦ ρm s / radiusSum ρp ρm s) u • chordVec γp γm u)
      (iteratedDeriv 2 (fun s ↦ ρm s / radiusSum ρp ρm s) 0 • deriv (chordVec γp γm) 0 +
        iteratedDeriv 3 (fun s ↦ ρm s / radiusSum ρp ρm s) 0 • chordVec γp γm 0) 0 := by
    simpa [iteratedDeriv_succ (n := 2)] using hq2_diff.hasDerivAt.fun_smul hΔ_diff.hasDerivAt
  have hsc : HasDerivAt
      (fun u ↦ deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u * radiusSum ρp ρm u)
      (iteratedDeriv 2 (fun s ↦ ρm s / radiusSum ρp ρm s) 0 * radiusSum ρp ρm 0 +
        deriv (fun s ↦ ρm s / radiusSum ρp ρm s) 0 * deriv (radiusSum ρp ρm) 0) 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      hq1_diff.hasDerivAt.fun_mul hsum_diff.hasDerivAt
  have hd2 : HasDerivAt
      (fun u ↦ (deriv (fun s ↦ ρm s / radiusSum ρp ρm s) u * radiusSum ρp ρm u) •
        unitTangent (u + θ₀))
      ((deriv (fun s ↦ ρm s / radiusSum ρp ρm s) 0 * radiusSum ρp ρm 0) • unitNormal θ₀ +
        (iteratedDeriv 2 (fun s ↦ ρm s / radiusSum ρp ρm s) 0 * radiusSum ρp ρm 0 +
          deriv (fun s ↦ ρm s / radiusSum ρp ρm s) 0 * deriv (radiusSum ρp ρm) 0) •
            unitTangent θ₀) 0 := by
    simpa using hsc.fun_smul ht
  rw [iteratedDeriv_succ (n := 2), Filter.EventuallyEq.deriv_eq h2, (hd1.fun_add hd2).deriv,
    hpair.eventually_deriv_chordVec.self_of_nhds, zero_add, hq'0]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 3.10** (`\label{prop:CSS-cuspidal-curvature}`, eq (22)): at an ordinary
`3/2`-cusp of the CSS (`J_ρ(0) = 0`, `J_ρ'(0) ≠ 0`) under transversality and `Σ_ρ(0) ≠ 0`, `S` is
of A-type and has cuspidal curvature
`2 Σ_ρ(0) det(Δ_γ(0), e(0)) / (√|(ρ_- / Σ_ρ)''(0)| ‖Δ_γ(0)‖^(5/2))`. -/
theorem HasCommonAnglePairAt.cssCurve_isATypeAt_and_cuspidalCurvature
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hJ0 : radiusWronskian ρp ρm 0 = 0) (hJ1 : deriv (radiusWronskian ρp ρm) 0 ≠ 0) :
    IsATypeAt (cssCurve γp γm ρp ρm) 0 ∧
      cuspidalCurvature (cssCurve γp γm ρp ρm) 0 =
        2 * radiusSum ρp ρm 0 * det2 (chordVec γp γm 0) (unitTangent θ₀) /
          (Real.sqrt |iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0| *
            ‖chordVec γp γm 0‖ ^ ((5 : ℝ) / 2)) := by
  have hS_cd := hpair.contDiffAt_cssCurve hsum
  have hΔ0 : chordVec γp γm 0 ≠ 0 := chordVec_ne_zero_of_transverse htrans
  have hS'0 : deriv (cssCurve γp γm ρp ρm) 0 = 0 := by
    rw [(hpair.eventually_deriv_cssCurve hsum).self_of_nhds.2, hJ0, zero_div, zero_smul]
  have hq'' : iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 =
      deriv (radiusWronskian ρp ρm) 0 / (radiusSum ρp ρm 0) ^ 2 :=
    hpair.cssRatio_second_deriv hsum hJ0
  have hq''_ne : iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 ≠ 0 := by
    rw [hq'']
    exact div_ne_zero hJ1 (pow_ne_zero 2 hsum)
  have hS'' := hpair.cssCurve_iteratedDeriv_two hsum hJ0
  have hS''' := hpair.cssCurve_iteratedDeriv_three hsum hJ0
  have hS''_ne : iteratedDeriv 2 (cssCurve γp γm ρp ρm) 0 ≠ 0 := by
    rw [hS'']
    exact smul_ne_zero hq''_ne hΔ0
  refine ⟨isATypeAt_iff.mpr ⟨hS_cd, hS'0, hS''_ne⟩, ?_⟩
  rw [cuspidalCurvature_def, hS'', hS''', det2_add_right, det2_smul_left, det2_smul_right,
    det2_self, mul_zero, mul_zero, zero_add, det2_smul_left, det2_smul_right,
    norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
    abs_rpow_five_halves hq''_ne]
  set q2 := iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0
  have hq2_sq : q2 ^ 2 ≠ 0 := pow_ne_zero 2 hq''_ne
  have hsqrt_ne : Real.sqrt |q2| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hq''_ne))
  have hrpow_ne : ‖chordVec γp γm 0‖ ^ ((5 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hΔ0) _)
  field_simp [hq2_sq, hsqrt_ne, hrpow_ne]

end Papers.arxiv_2609_14653
