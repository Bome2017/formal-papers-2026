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
public import PaperLib.Geometry.WaveFront.CuspFiveFour
public import PaperLib.Geometry.WaveFront.FiveFourC1
public import Papers.arxiv_2609_14653.Defs
public import Papers.arxiv_2609_14653.LegendreCuspCriteria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Frontal $(4, 5)$-Cusp Criteria and the Universal Angular Invariant

Jet-space and angular-parameter characterizations of planar $C^1$ and smooth $(4, 5)$-cusps
together with the vanishing-order correspondence for the extended signed radius of curvature,
proved under standard Lean axioms.

## Main declarations
- `fiveFourJetInvariant`, `fiveFourJetInvariant_def`, `fiveFourJetInvariant_apply`,
  `fiveFourJetInvariant_eq_cusp54JetInvariant`, `five_four_jet_criterion_C1`,
  `five_four_jet_criterion_smooth`: general $7$-jet criteria for planar $(4, 5)$-cusps.
- `universalFiveFourInvariant`, `universalFiveFourInvariant_def`,
  `universalFiveFourInvariant_apply`, `universalFiveFourInvariant_const_mul`: universal
  angular $5/4$-invariant $\mathcal{Q}(\rho)$ and its quadratic scaling law.
- `HasAngularParamAt.deriv_one_to_three_zero_iff`,
  `HasAngularParamAt.iteratedDeriv_four_of_vanish`,
  `HasAngularParamAt.iteratedDeriv_five_of_vanish`,
  `HasAngularParamAt.iteratedDeriv_six_of_vanish`,
  `HasAngularParamAt.iteratedDeriv_seven_of_vanish`,
  `HasAngularParamAt.det2_four_five_of_vanish`,
  `HasAngularParamAt.fiveFourJetInvariant_of_vanish`: higher-order angular-parameter derivative
  expansions and jet-invariant factorization.
- `HasAngularParamAt.isCusp54C1At_iff`, `HasAngularParamAt.isCusp54C1At_iff_vanishingOrder`,
  `HasAngularParamAt.isCusp54At_iff`, `HasAngularParamAt.isCusp54PlusAt_iff`,
  `HasAngularParamAt.isCusp54MinusAt_iff`,
  `HasLegendreDataAt.isCusp54C1At_iff_extendedRadius`,
  `HasLegendreDataAt.isCusp54_smooth_iff_extendedRadius`,
  `HasAngularParamAt.cusp_vanishingOrder_correspondence`: angular-parameter and Legendre-data
  $(4, 5)$-cusp criteria and vanishing-order correspondence.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{prop:five-four-jet-criterion}`, `\label{lem:cusp-criteria}` items (v)–(vi), and
  `\label{rem:angular-radius}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### General Jet Criteria for Planar $(4, 5)$-Cusps -/

/-- Relative $7$-jet invariant classifying planar $(4, 5)$-cusp germs at `0`. -/
noncomputable def fiveFourJetInvariant (f : ℝ → ℝ²) : ℝ :=
  -77 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 6 f 0) ^ 2 +
    105 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) *
      det2 (iteratedDeriv 5 f 0) (iteratedDeriv 6 f 0) +
    60 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) *
      det2 (iteratedDeriv 4 f 0) (iteratedDeriv 7 f 0)

/-- Definitional unfolding of `fiveFourJetInvariant`. -/
theorem fiveFourJetInvariant_def :
    fiveFourJetInvariant = fun f ↦
      -77 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 6 f 0) ^ 2 +
        105 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) *
          det2 (iteratedDeriv 5 f 0) (iteratedDeriv 6 f 0) +
        60 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) *
          det2 (iteratedDeriv 4 f 0) (iteratedDeriv 7 f 0) := by
  rfl

/-- Evaluation of `fiveFourJetInvariant`. -/
@[simp]
theorem fiveFourJetInvariant_apply (f : ℝ → ℝ²) :
    fiveFourJetInvariant f =
      -77 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 6 f 0) ^ 2 +
        105 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) *
          det2 (iteratedDeriv 5 f 0) (iteratedDeriv 6 f 0) +
        60 * det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) *
          det2 (iteratedDeriv 4 f 0) (iteratedDeriv 7 f 0) := by
  rfl

/-- Compatibility between `fiveFourJetInvariant` and `WaveFront.cusp54JetInvariant`. -/
theorem fiveFourJetInvariant_eq_cusp54JetInvariant (f : ℝ → ℝ²) :
    fiveFourJetInvariant f = WaveFront.cusp54JetInvariant f 0 := by
  simp only [fiveFourJetInvariant_apply, WaveFront.cusp54JetInvariant_apply, det2_eq_curveDet2]

/-- General $C^1$ jet criterion for planar $(4, 5)$-cusps at `0`. -/
theorem five_four_jet_criterion_C1 {f : ℝ → ℝ²} (hf : ContDiffAt ℝ ∞ f 0)
    (h1 : deriv f 0 = 0) :
    WaveFront.IsCusp54C1At f 0 ↔
      iteratedDeriv 2 f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0 ∧
        det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) ≠ 0 := by
  rw [WaveFront.isCusp54C1At_iff hf, ← det2_eq_curveDet2]
  simp only [h1, true_and]

/-- General smooth jet criterion separating $(4, 5)$-, $(4, 5; +7)$-, and $(4, 5; -7)$-cusps
at `0` via the sign of `fiveFourJetInvariant f`. -/
theorem five_four_jet_criterion_smooth {f : ℝ → ℝ²} (hf : ContDiffAt ℝ ∞ f 0)
    (h1 : deriv f 0 = 0) (h2 : iteratedDeriv 2 f 0 = 0) (h3 : iteratedDeriv 3 f 0 = 0)
    (hdet : det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) ≠ 0) :
    (WaveFront.IsCusp54At f 0 ↔ fiveFourJetInvariant f = 0) ∧
      (WaveFront.IsCusp54PlusAt f 0 ↔ 0 < fiveFourJetInvariant f) ∧
      (WaveFront.IsCusp54MinusAt f 0 ↔ fiveFourJetInvariant f < 0) := by
  have hc := hf.continuousAt
  have hdet' : WaveFront.curveDet2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) ≠ 0 := by
    rwa [← det2_eq_curveDet2]
  rw [WaveFront.isCusp54At_iff hc, WaveFront.isCusp54PlusAt_iff hc,
    WaveFront.isCusp54MinusAt_iff hc, ← fiveFourJetInvariant_eq_cusp54JetInvariant]
  simp only [hf, h1, h2, h3, eq_true hdet', true_and]

/-! ### Universal Angular $(4, 5)$-Invariant -/

/-- Universal angular $(4, 5)$-invariant expressed in derivatives of the extended signed radius
of curvature at `0`. -/
noncomputable def universalFiveFourInvariant (ρ : ℝ → ℝ) : ℝ :=
  35 * iteratedDeriv 4 ρ 0 ^ 2 - 48 * iteratedDeriv 3 ρ 0 * iteratedDeriv 5 ρ 0 +
    2400 * iteratedDeriv 3 ρ 0 ^ 2

/-- Definitional unfolding of `universalFiveFourInvariant`. -/
theorem universalFiveFourInvariant_def :
    universalFiveFourInvariant = fun ρ ↦
      35 * iteratedDeriv 4 ρ 0 ^ 2 - 48 * iteratedDeriv 3 ρ 0 * iteratedDeriv 5 ρ 0 +
        2400 * iteratedDeriv 3 ρ 0 ^ 2 := by
  rfl

/-- Evaluation of `universalFiveFourInvariant`. -/
@[simp]
theorem universalFiveFourInvariant_apply (ρ : ℝ → ℝ) :
    universalFiveFourInvariant ρ =
      35 * iteratedDeriv 4 ρ 0 ^ 2 - 48 * iteratedDeriv 3 ρ 0 * iteratedDeriv 5 ρ 0 +
        2400 * iteratedDeriv 3 ρ 0 ^ 2 := by
  rfl

private lemma iteratedDeriv_const_mul_apply (c : ℝ) (ρ : ℝ → ℝ) :
    ∀ (k : ℕ) (u : ℝ), iteratedDeriv k (fun t ↦ c * ρ t) u = c * iteratedDeriv k ρ u
  | 0, u => by simp [iteratedDeriv_zero]
  | k + 1, u => by
    have hfun : iteratedDeriv k (fun t ↦ c * ρ t) = fun t ↦ c * iteratedDeriv k ρ t :=
      funext (iteratedDeriv_const_mul_apply c ρ k)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun, deriv_const_mul_field]

/-- Quadratic scaling of `universalFiveFourInvariant` under constant rescaling of `ρ`. -/
theorem universalFiveFourInvariant_const_mul (c : ℝ) (ρ : ℝ → ℝ) :
    universalFiveFourInvariant (fun u ↦ c * ρ u) = c ^ 2 * universalFiveFourInvariant ρ := by
  simp only [universalFiveFourInvariant_apply, iteratedDeriv_const_mul_apply]
  ring

/-! ### Angular-Parameter Higher-Order Derivative Formulas -/

private lemma det2_frame_combo (α a₁ b₁ a₂ b₂ : ℝ) :
    det2 (a₁ • unitTangent α + b₁ • unitNormal α) (a₂ • unitTangent α + b₂ • unitNormal α) =
      a₁ * b₂ - b₁ * a₂ := by
  rw [det2_add_left, det2_add_right, det2_add_right, det2_smul_left, det2_smul_right,
    det2_smul_left, det2_smul_right, det2_self, det2_unitTangent_unitNormal,
    det2_smul_left, det2_smul_right, det2_unitNormal_unitTangent, det2_smul_left,
    det2_smul_right, det2_self]
  ring

private lemma frame_combo_eq_zero_iff {a b α : ℝ} :
    a • unitTangent α + b • unitNormal α = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h1 : det2 (a • unitTangent α + b • unitNormal α) (unitNormal α) = 0 := by
      rw [h, det2_zero_left]
    have h2 : det2 (unitTangent α) (a • unitTangent α + b • unitNormal α) = 0 := by
      rw [h, det2_zero_right]
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right, det2_self,
      det2_unitTangent_unitNormal, mul_zero, add_zero, zero_add, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n j : ℕ}
    (hf : ContDiffAt ℝ (((n + j : ℕ) : ℕ∞) : ℕ∞ω) f t) :
    ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (iteratedDeriv j f) t := by
  have hfF : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) (iteratedFDeriv ℝ j f) t :=
    hf.iteratedFDeriv_right (m := ((n : ℕ∞) : ℕ∞ω)) (i := j) (by norm_cast)
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm.contDiff.contDiffAt.comp t
    hfF).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma differentiableAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n j : ℕ}
    (hjn : j + 1 ≤ n) (hf : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) f t) :
    DifferentiableAt ℝ (iteratedDeriv j f) t := by
  have hle : ContDiffAt ℝ (((1 + j : ℕ) : ℕ∞) : ℕ∞ω) f t :=
    hf.of_le (by norm_cast; omega)
  exact ((contDiffAt_iteratedDeriv hle).of_le le_rfl).differentiableAt one_ne_zero

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n j : ℕ}
    (hjn : j + 1 ≤ n) (hf : ContDiffAt ℝ ((n : ℕ∞) : ℕ∞ω) f t) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv hjn hf).hasDerivAt

private noncomputable def angularCoeff (ρ : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (ρ, fun _ ↦ 0)
  | k + 1 =>
    let p := angularCoeff ρ k
    (fun u ↦ deriv p.1 u - p.2 u, fun u ↦ deriv p.2 u + p.1 u)

private def angularCoeffWeights : ℕ → ℕ → ℝ × ℝ
  | 0, j => (if j = 0 then 1 else 0, 0)
  | k + 1, j =>
    let prev1 := if j = 0 then 0 else (angularCoeffWeights k (j - 1)).1
    let prev2 := if j = 0 then 0 else (angularCoeffWeights k (j - 1)).2
    let curr := angularCoeffWeights k j
    (prev1 - curr.2, prev2 + curr.1)

private lemma angularCoeffWeights_eq_zero_of_lt :
    ∀ {k j : ℕ}, k < j → angularCoeffWeights k j = (0, 0)
  | 0, j, hj => by simp [angularCoeffWeights, hj.ne']
  | k + 1, j, hj => by
    have h1 : k < j - 1 := by omega
    have h2 : k < j := by omega
    have hj0 : j ≠ 0 := by omega
    simp [angularCoeffWeights, hj0, angularCoeffWeights_eq_zero_of_lt h1,
      angularCoeffWeights_eq_zero_of_lt h2]

private lemma angularCoeff_eq_sum (ρ : ℝ → ℝ) :
    ∀ (k : ℕ) {u : ℝ}, ContDiffAt ℝ ((k : ℕ∞) : ℕ∞ω) ρ u →
      (angularCoeff ρ k).1 u =
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).1 * iteratedDeriv j ρ u ∧
      (angularCoeff ρ k).2 u =
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).2 * iteratedDeriv j ρ u
  | 0, u, _ => by simp [angularCoeff, angularCoeffWeights, iteratedDeriv_zero]
  | k + 1, u, hρ => by
    have hρk : ContDiffAt ℝ ((k : ℕ∞) : ℕ∞ω) ρ u := hρ.of_le (by norm_cast; omega)
    have hρ_ev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ((k : ℕ∞) : ℕ∞ω) ρ v :=
      hρk.eventually (by exact_mod_cast ENat.natCast_ne_top k)
    have heq1 : (angularCoeff ρ k).1 =ᶠ[𝓝 u] fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).1 * iteratedDeriv j ρ v := by
      filter_upwards [hρ_ev] with v hv
      exact (angularCoeff_eq_sum ρ k hv).1
    have heq2 : (angularCoeff ρ k).2 =ᶠ[𝓝 u] fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).2 * iteratedDeriv j ρ v := by
      filter_upwards [hρ_ev] with v hv
      exact (angularCoeff_eq_sum ρ k hv).2
    have hd1 : HasDerivAt (fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).1 * iteratedDeriv j ρ v)
        (∑ j ∈ Finset.range (k + 1),
          (angularCoeffWeights k j).1 * iteratedDeriv (j + 1) ρ u) u := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hj_le : j + 1 ≤ k + 1 := by simp only [Finset.mem_range] at hj; omega
      exact (hasDerivAt_iteratedDeriv hj_le hρ).const_mul _
    have hd2 : HasDerivAt (fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).2 * iteratedDeriv j ρ v)
        (∑ j ∈ Finset.range (k + 1),
          (angularCoeffWeights k j).2 * iteratedDeriv (j + 1) ρ u) u := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hj_le : j + 1 ≤ k + 1 := by simp only [Finset.mem_range] at hj; omega
      exact (hasDerivAt_iteratedDeriv hj_le hρ).const_mul _
    obtain ⟨ih1, ih2⟩ := angularCoeff_eq_sum ρ k hρk
    have hzero := angularCoeffWeights_eq_zero_of_lt (Nat.lt_succ_self k)
    have hzero1 : (angularCoeffWeights k (k + 1)).1 = 0 := congrArg Prod.fst hzero
    have hzero2 : (angularCoeffWeights k (k + 1)).2 = 0 := congrArg Prod.snd hzero
    change deriv (angularCoeff ρ k).1 u - (angularCoeff ρ k).2 u = _ ∧
      deriv (angularCoeff ρ k).2 u + (angularCoeff ρ k).1 u = _
    rw [heq1.deriv_eq, heq2.deriv_eq, hd1.deriv, hd2.deriv, ih1, ih2]
    constructor
    · simp only [angularCoeffWeights, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ' (fun j ↦
        (if j = 0 then 0 else (angularCoeffWeights k (j - 1)).1) * iteratedDeriv j ρ u) (k + 1)]
      rw [Finset.sum_range_succ (fun j ↦ (angularCoeffWeights k j).2 * iteratedDeriv j ρ u)
        (k + 1), hzero2]
      simp
    · simp only [angularCoeffWeights, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j ↦
        (if j = 0 then 0 else (angularCoeffWeights k (j - 1)).2) * iteratedDeriv j ρ u) (k + 1)]
      rw [Finset.sum_range_succ (fun j ↦ (angularCoeffWeights k j).1 * iteratedDeriv j ρ u)
        (k + 1), hzero1]
      simp

private lemma deriv_frame_combo_shift {a b : ℝ → ℝ} {θ₀ u : ℝ}
    (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u) :
    deriv (fun v ↦ a v • unitTangent (v + θ₀) + b v • unitNormal (v + θ₀)) u =
      (deriv a u - b u) • unitTangent (u + θ₀) + (deriv b u + a u) • unitNormal (u + θ₀) := by
  have hθ : DifferentiableAt ℝ (fun v : ℝ ↦ v + θ₀) u := differentiableAt_id.add_const θ₀
  have hdθ : deriv (fun v : ℝ ↦ v + θ₀) u = 1 := ((hasDerivAt_id u).add_const θ₀).deriv
  have h1 := ha.hasDerivAt.fun_smul (hasDerivAt_unitTangent_comp hθ)
  have h2 := hb.hasDerivAt.fun_smul (hasDerivAt_unitNormal_comp hθ)
  rw [(h1.fun_add h2).deriv, hdθ]
  simp only [one_smul, neg_smul]
  module

private lemma hasAngularParamAt_iteratedDeriv_succ {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) :
    ∀ k : ℕ, ∀ᶠ u in 𝓝 0,
      iteratedDeriv (k + 1) f u =
        (angularCoeff ρ k).1 u • unitTangent (u + θ₀) +
          (angularCoeff ρ k).2 u • unitNormal (u + θ₀)
  | 0 => by
    filter_upwards [(hasAngularParamAt_iff.mp h).2.2] with u hu
    simp [iteratedDeriv_one, angularCoeff, hu]
  | k + 1 => by
    have ih := hasAngularParamAt_iteratedDeriv_succ h k
    have hρ : ContDiffAt ℝ ∞ ρ 0 := (hasAngularParamAt_iff.mp h).2.1
    have hρ_ev : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ (((k + 1 : ℕ) : ℕ∞) : ℕ∞ω) ρ u :=
      (hρ.of_le (by simp)).eventually (by exact_mod_cast ENat.natCast_ne_top (k + 1))
    filter_upwards [ih.eventually_nhds, hρ_ev.eventually_nhds] with u hu_eq hρu
    have hρu_cd := hρu.self_of_nhds
    have hρu_ev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ((k : ℕ∞) : ℕ∞ω) ρ v :=
      (hρu_cd.of_le (by norm_cast; omega)).eventually (by exact_mod_cast ENat.natCast_ne_top k)
    have heq1 : (angularCoeff ρ k).1 =ᶠ[𝓝 u] fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).1 * iteratedDeriv j ρ v := by
      filter_upwards [hρu_ev] with v hv
      exact (angularCoeff_eq_sum ρ k hv).1
    have heq2 : (angularCoeff ρ k).2 =ᶠ[𝓝 u] fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).2 * iteratedDeriv j ρ v := by
      filter_upwards [hρu_ev] with v hv
      exact (angularCoeff_eq_sum ρ k hv).2
    have hdiff_sum1 : DifferentiableAt ℝ (fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).1 * iteratedDeriv j ρ v) u :=
      DifferentiableAt.fun_sum fun j hj ↦
        (differentiableAt_iteratedDeriv (by simp only [Finset.mem_range] at hj; omega)
          hρu_cd).const_mul _
    have hdiff_sum2 : DifferentiableAt ℝ (fun v ↦
        ∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).2 * iteratedDeriv j ρ v) u :=
      DifferentiableAt.fun_sum fun j hj ↦
        (differentiableAt_iteratedDeriv (by simp only [Finset.mem_range] at hj; omega)
          hρu_cd).const_mul _
    have hda : DifferentiableAt ℝ (angularCoeff ρ k).1 u := hdiff_sum1.congr_of_eventuallyEq heq1
    have hdb : DifferentiableAt ℝ (angularCoeff ρ k).2 u := hdiff_sum2.congr_of_eventuallyEq heq2
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hu_eq, deriv_frame_combo_shift hda hdb]
    rfl

private lemma hasAngularParamAt_iteratedDeriv_eval {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (k : ℕ) :
    iteratedDeriv (k + 1) f 0 =
      (∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).1 * iteratedDeriv j ρ 0) •
          unitTangent θ₀ +
        (∑ j ∈ Finset.range (k + 1), (angularCoeffWeights k j).2 * iteratedDeriv j ρ 0) •
          unitNormal θ₀ := by
  have hρ : ContDiffAt ℝ ((k : ℕ∞) : ℕ∞ω) ρ 0 := (hasAngularParamAt_iff.mp h).2.1.of_le (by simp)
  have heq := (hasAngularParamAt_iteratedDeriv_succ h k).self_of_nhds
  obtain ⟨h1, h2⟩ := angularCoeff_eq_sum ρ k hρ
  simpa [h1, h2] using heq

/-- Simultaneous vanishing of `f'`, `f''`, and `f'''` at `0` in an angular parameter is
equivalent to simultaneous vanishing of `ρ`, `ρ'`, and `ρ''` at `0`. -/
theorem HasAngularParamAt.deriv_one_to_three_zero_iff {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) :
    (deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0) ↔
      (ρ 0 = 0 ∧ deriv ρ 0 = 0 ∧ iteratedDeriv 2 ρ 0 = 0) := by
  have hd1 : deriv f 0 = ρ 0 • unitTangent θ₀ + (0 : ℝ) • unitNormal θ₀ := by
    have := hasAngularParamAt_iteratedDeriv_eval h 0
    simpa [iteratedDeriv_one, angularCoeffWeights, iteratedDeriv_zero] using this
  have hd2 : iteratedDeriv 2 f 0 = deriv ρ 0 • unitTangent θ₀ + ρ 0 • unitNormal θ₀ := by
    have := hasAngularParamAt_iteratedDeriv_eval h 1
    simpa [Finset.sum_range_succ, angularCoeffWeights, iteratedDeriv_zero, iteratedDeriv_one]
      using this
  have hd3 : iteratedDeriv 3 f 0 =
      (iteratedDeriv 2 ρ 0 - ρ 0) • unitTangent θ₀ + (2 * deriv ρ 0) • unitNormal θ₀ := by
    have := hasAngularParamAt_iteratedDeriv_eval h 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      angularCoeffWeights, iteratedDeriv_zero, iteratedDeriv_one] at this
    norm_num at this
    rw [this]
    congr 1
    congr 1
    ring
  rw [hd1, hd2, hd3, frame_combo_eq_zero_iff, frame_combo_eq_zero_iff, frame_combo_eq_zero_iff]
  constructor
  · rintro ⟨⟨h0, _⟩, ⟨h1, _⟩, ⟨h2, _⟩⟩
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, rfl⟩, ⟨h1, h0⟩, ⟨by linarith, by linarith⟩⟩

/-- Fourth derivative at `0` in an angular parameter when `ρ(0) = ρ'(0) = ρ''(0) = 0`. -/
theorem HasAngularParamAt.iteratedDeriv_four_of_vanish {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) :
    iteratedDeriv 4 f 0 = iteratedDeriv 3 ρ 0 • unitTangent θ₀ := by
  have heq := hasAngularParamAt_iteratedDeriv_eval h 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    angularCoeffWeights, iteratedDeriv_zero, iteratedDeriv_one, h0, h1, h2] at heq
  norm_num at heq
  rw [heq]

/-- Fifth derivative at `0` in an angular parameter when `ρ(0) = ρ'(0) = ρ''(0) = 0`. -/
theorem HasAngularParamAt.iteratedDeriv_five_of_vanish {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) :
    iteratedDeriv 5 f 0 =
      iteratedDeriv 4 ρ 0 • unitTangent θ₀ + (4 * iteratedDeriv 3 ρ 0) • unitNormal θ₀ := by
  have heq := hasAngularParamAt_iteratedDeriv_eval h 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    angularCoeffWeights, iteratedDeriv_zero, iteratedDeriv_one, h0, h1, h2] at heq
  norm_num at heq
  rw [heq]

/-- Sixth derivative at `0` in an angular parameter when `ρ(0) = ρ'(0) = ρ''(0) = 0`. -/
theorem HasAngularParamAt.iteratedDeriv_six_of_vanish {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) :
    iteratedDeriv 6 f 0 =
      (iteratedDeriv 5 ρ 0 - 10 * iteratedDeriv 3 ρ 0) • unitTangent θ₀ +
        (5 * iteratedDeriv 4 ρ 0) • unitNormal θ₀ := by
  have heq := hasAngularParamAt_iteratedDeriv_eval h 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    angularCoeffWeights, iteratedDeriv_zero, iteratedDeriv_one, h0, h1, h2] at heq
  norm_num at heq
  rw [heq]
  congr 1
  congr 1
  ring

/-- Seventh derivative at `0` in an angular parameter when `ρ(0) = ρ'(0) = ρ''(0) = 0`. -/
theorem HasAngularParamAt.iteratedDeriv_seven_of_vanish {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) :
    iteratedDeriv 7 f 0 =
      (iteratedDeriv 6 ρ 0 - 15 * iteratedDeriv 4 ρ 0) • unitTangent θ₀ +
        (6 * iteratedDeriv 5 ρ 0 - 20 * iteratedDeriv 3 ρ 0) • unitNormal θ₀ := by
  have heq := hasAngularParamAt_iteratedDeriv_eval h 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    angularCoeffWeights, iteratedDeriv_zero, iteratedDeriv_one, h0, h1, h2] at heq
  norm_num at heq
  rw [heq]
  congr 1 <;> congr 1 <;> ring

/-- Determinant `det(f^(4)(0), f^(5)(0)) = 4 ρ'''(0)^2` under vanishing of `ρ`, `ρ'`, `ρ''`. -/
theorem HasAngularParamAt.det2_four_five_of_vanish {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) :
    det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) = 4 * iteratedDeriv 3 ρ 0 ^ 2 := by
  rw [h.iteratedDeriv_four_of_vanish h0 h1 h2, h.iteratedDeriv_five_of_vanish h0 h1 h2]
  have hf4 : iteratedDeriv 3 ρ 0 • unitTangent θ₀ =
      iteratedDeriv 3 ρ 0 • unitTangent θ₀ + (0 : ℝ) • unitNormal θ₀ := by simp
  rw [hf4, det2_frame_combo]
  ring

/-- Factorization `fiveFourJetInvariant f = 5 * ρ'''(0)^2 * universalFiveFourInvariant ρ`
under vanishing of `ρ`, `ρ'`, and `ρ''`. -/
theorem HasAngularParamAt.fiveFourJetInvariant_of_vanish {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) :
    fiveFourJetInvariant f = 5 * iteratedDeriv 3 ρ 0 ^ 2 * universalFiveFourInvariant ρ := by
  rw [fiveFourJetInvariant_apply, universalFiveFourInvariant_apply,
    h.iteratedDeriv_four_of_vanish h0 h1 h2, h.iteratedDeriv_five_of_vanish h0 h1 h2,
    h.iteratedDeriv_six_of_vanish h0 h1 h2, h.iteratedDeriv_seven_of_vanish h0 h1 h2]
  have hf4 : iteratedDeriv 3 ρ 0 • unitTangent θ₀ =
      iteratedDeriv 3 ρ 0 • unitTangent θ₀ + (0 : ℝ) • unitNormal θ₀ := by simp
  rw [hf4, det2_frame_combo, det2_frame_combo, det2_frame_combo, det2_frame_combo]
  ring

/-! ### Angular-Parameter and Legendre-Data $(4, 5)$-Cusp Criteria -/

/-- A planar frontal germ in an angular parameter is a $C^1$ $(4, 5)$-cusp at `0` iff
`ρ(0) = ρ'(0) = ρ''(0) = 0` and `ρ'''(0) ≠ 0`. -/
theorem HasAngularParamAt.isCusp54C1At_iff {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) :
    WaveFront.IsCusp54C1At f 0 ↔
      ρ 0 = 0 ∧ deriv ρ 0 = 0 ∧ iteratedDeriv 2 ρ 0 = 0 ∧ iteratedDeriv 3 ρ 0 ≠ 0 := by
  have hf : ContDiffAt ℝ ∞ f 0 := (hasAngularParamAt_iff.mp h).1
  rw [WaveFront.isCusp54C1At_iff hf, ← det2_eq_curveDet2]
  constructor
  · rintro ⟨h1, h2, h3, hdet⟩
    obtain ⟨hr0, hr1, hr2⟩ := h.deriv_one_to_three_zero_iff.mp ⟨h1, h2, h3⟩
    rw [h.det2_four_five_of_vanish hr0 hr1 hr2] at hdet
    exact ⟨hr0, hr1, hr2, fun hr3 ↦ hdet (by simp [hr3])⟩
  · rintro ⟨hr0, hr1, hr2, hr3⟩
    obtain ⟨h1, h2, h3⟩ := h.deriv_one_to_three_zero_iff.mpr ⟨hr0, hr1, hr2⟩
    refine ⟨h1, h2, h3, ?_⟩
    rw [h.det2_four_five_of_vanish hr0 hr1 hr2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr3)

/-- Vanishing-order characterization of a $C^1$ $(4, 5)$-cusp in an angular parameter:
`f` has a $C^1$ $(4, 5)$-cusp at `0` iff `ρ` vanishes to exact order `3` at `0`. -/
theorem HasAngularParamAt.isCusp54C1At_iff_vanishingOrder {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) :
    WaveFront.IsCusp54C1At f 0 ↔ ContDiff.HasVanishingOrderAt ρ 0 3 := by
  rw [h.isCusp54C1At_iff, ContDiff.hasVanishingOrderAt_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun k hk ↦ ?_, h3⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simpa [iteratedDeriv_zero] using h0
    · simpa [iteratedDeriv_one] using h1
    · exact h2
  · rintro ⟨hvan, h3⟩
    exact ⟨by simpa [iteratedDeriv_zero] using hvan 0 (by decide),
      by simpa [iteratedDeriv_one] using hvan 1 (by decide), hvan 2 (by decide), h3⟩

private lemma HasAngularParamAt.smooth_54_criteria {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) (h3 : iteratedDeriv 3 ρ 0 ≠ 0) :
    (WaveFront.IsCusp54At f 0 ↔ universalFiveFourInvariant ρ = 0) ∧
      (WaveFront.IsCusp54PlusAt f 0 ↔ 0 < universalFiveFourInvariant ρ) ∧
      (WaveFront.IsCusp54MinusAt f 0 ↔ universalFiveFourInvariant ρ < 0) := by
  have hf : ContDiffAt ℝ ∞ f 0 := (hasAngularParamAt_iff.mp h).1
  obtain ⟨hf1, hf2, hf3⟩ := h.deriv_one_to_three_zero_iff.mpr ⟨h0, h1, h2⟩
  have hdet : det2 (iteratedDeriv 4 f 0) (iteratedDeriv 5 f 0) ≠ 0 := by
    rw [h.det2_four_five_of_vanish h0 h1 h2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)
  have hs := five_four_jet_criterion_smooth hf hf1 hf2 hf3 hdet
  rw [h.fiveFourJetInvariant_of_vanish h0 h1 h2] at hs
  have hc : 0 < 5 * iteratedDeriv 3 ρ 0 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h3)
  refine ⟨hs.1.trans ?_, hs.2.1.trans ?_, hs.2.2.trans ?_⟩
  · simp [mul_eq_zero, hc.ne']
  · exact mul_pos_iff_of_pos_left hc
  · exact ⟨fun hn ↦ by nlinarith, fun hn ↦ mul_neg_of_pos_of_neg hc hn⟩

/-- Smooth $(4, 5)$-cusp criterion in an angular parameter via `universalFiveFourInvariant`. -/
theorem HasAngularParamAt.isCusp54At_iff {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) (h3 : iteratedDeriv 3 ρ 0 ≠ 0) :
    WaveFront.IsCusp54At f 0 ↔ universalFiveFourInvariant ρ = 0 :=
  (h.smooth_54_criteria h0 h1 h2 h3).1

/-- Positive smooth $(4, 5)$-cusp criterion in an angular parameter via
`universalFiveFourInvariant`. -/
theorem HasAngularParamAt.isCusp54PlusAt_iff {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) (h3 : iteratedDeriv 3 ρ 0 ≠ 0) :
    WaveFront.IsCusp54PlusAt f 0 ↔ 0 < universalFiveFourInvariant ρ :=
  (h.smooth_54_criteria h0 h1 h2 h3).2.1

/-- Negative smooth $(4, 5)$-cusp criterion in an angular parameter via
`universalFiveFourInvariant`. -/
theorem HasAngularParamAt.isCusp54MinusAt_iff {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) (h0 : ρ 0 = 0) (h1 : deriv ρ 0 = 0)
    (h2 : iteratedDeriv 2 ρ 0 = 0) (h3 : iteratedDeriv 3 ρ 0 ≠ 0) :
    WaveFront.IsCusp54MinusAt f 0 ↔ universalFiveFourInvariant ρ < 0 :=
  (h.smooth_54_criteria h0 h1 h2 h3).2.2

private lemma hasAngularParamAt_comp_of_theta {γ : ℝ → ℝ²} {ℓ θ τ : ℝ → ℝ}
    (h : HasLegendreDataAt γ ℓ θ 0) (hθreg : IsAngularlyRegularAt θ 0)
    (hτ0 : τ 0 = 0) (hτ : ContDiffAt ℝ ∞ τ 0)
    (hθτ : ∀ᶠ u in 𝓝 0, θ (τ u) = u + θ 0) :
    deriv τ 0 ≠ 0 ∧ HasAngularParamAt (γ ∘ τ) (extendedRadius ℓ θ τ) (θ 0) 0 := by
  rw [hasLegendreDataAt_iff] at h
  rw [isAngularlyRegularAt_iff] at hθreg
  rcases h with ⟨hγ, hℓ, hθ, hderiv⟩
  have hγτ : ContDiffAt ℝ ∞ (γ ∘ τ) 0 := (hτ0.symm ▸ hγ).comp 0 hτ
  have hdθ : ContDiffAt ℝ ∞ (deriv θ) 0 := hθ.derivWithin (by simp)
  have hρ : ContDiffAt ℝ ∞ (extendedRadius ℓ θ τ) 0 := by
    rw [extendedRadius_def]
    exact ((hτ0.symm ▸ hℓ).comp 0 hτ).div ((hτ0.symm ▸ hdθ).comp 0 hτ)
      (by simpa [hτ0] using hθreg)
  have hτ_tendsto : Tendsto τ (𝓝 0) (𝓝 0) := by simpa [hτ0] using hτ.continuousAt.tendsto
  have hθ_diff_ev : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ θ t :=
    ((hθ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun t ht ↦ ht.differentiableAt (by simp)
  have hγ_diff_ev : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ γ t :=
    ((hγ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun t ht ↦ ht.differentiableAt (by simp)
  have hτ_diff_ev : ∀ᶠ u in 𝓝 0, DifferentiableAt ℝ τ u :=
    ((hτ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun u hu ↦ hu.differentiableAt (by simp)
  have hcomp_deriv :
      ∀ᶠ u in 𝓝 0, deriv (γ ∘ τ) u = extendedRadius ℓ θ τ u • unitTangent (u + θ 0) := by
    filter_upwards [hθτ.eventually_nhds, hτ_tendsto.eventually hderiv,
      hτ_tendsto.eventually hθ_diff_ev, hτ_tendsto.eventually hγ_diff_ev, hτ_diff_ev] with
      u hu_eq hγd hθd hγdiff hτdiff
    have hcomp_id : deriv (fun s ↦ θ (τ s)) u = 1 := by
      rw [Filter.EventuallyEq.deriv_eq hu_eq]
      exact ((hasDerivAt_id u).add_const (θ 0)).deriv
    have hderiv_τ : deriv τ u = (deriv θ (τ u))⁻¹ :=
      eq_inv_of_mul_eq_one_right
        ((hθd.hasDerivAt.comp u hτdiff.hasDerivAt).deriv.symm.trans hcomp_id)
    have hchain_γ : deriv (γ ∘ τ) u = deriv τ u • deriv γ (τ u) :=
      (hγdiff.hasDerivAt.scomp u hτdiff.hasDerivAt).deriv
    rw [hchain_γ, hderiv_τ, hγd, hu_eq.self_of_nhds, smul_smul, extendedRadius_apply,
      div_eq_inv_mul]
  have hτ' : deriv τ 0 ≠ 0 := by
    have hcomp0 : deriv (fun s ↦ θ (τ s)) 0 = 1 := by
      rw [Filter.EventuallyEq.deriv_eq hθτ]
      exact ((hasDerivAt_id (0 : ℝ)).add_const (θ 0)).deriv
    have hchain0 : deriv (fun s ↦ θ (τ s)) 0 = deriv θ (τ 0) * deriv τ 0 :=
      ((hτ0.symm ▸ hθ).differentiableAt (by simp)).hasDerivAt.comp 0
        (hτ.differentiableAt (by simp)).hasDerivAt |>.deriv
    intro hz
    rw [hchain0, hz, mul_zero] at hcomp0
    exact zero_ne_one hcomp0
  exact ⟨hτ', hasAngularParamAt_iff.mpr ⟨hγτ, hρ, hcomp_deriv⟩⟩

/-- $C^1$ $(4, 5)$-cusp criterion directly from Legendre data `(ℓ, θ)` and an angular
reparametrization `τ` in terms of `extendedRadius ℓ θ τ`. -/
theorem HasLegendreDataAt.isCusp54C1At_iff_extendedRadius {γ : ℝ → ℝ²} {ℓ θ τ : ℝ → ℝ}
    (h : HasLegendreDataAt γ ℓ θ 0) (hθreg : IsAngularlyRegularAt θ 0)
    (hτ0 : τ 0 = 0) (hτ : ContDiffAt ℝ ∞ τ 0)
    (hθτ : ∀ᶠ u in 𝓝 0, θ (τ u) = u + θ 0) :
    WaveFront.IsCusp54C1At γ 0 ↔
      extendedRadius ℓ θ τ 0 = 0 ∧ deriv (extendedRadius ℓ θ τ) 0 = 0 ∧
        iteratedDeriv 2 (extendedRadius ℓ θ τ) 0 = 0 ∧
        iteratedDeriv 3 (extendedRadius ℓ θ τ) 0 ≠ 0 := by
  obtain ⟨hτ', hang⟩ := hasAngularParamAt_comp_of_theta h hθreg hτ0 hτ hθτ
  rw [← hang.isCusp54C1At_iff, WaveFront.IsCusp54C1At.comp_reparam (hτ.of_le (by simp)) hτ', hτ0]

/-- Smooth $(4, 5)$-cusp criteria directly from Legendre data `(ℓ, θ)` and an angular
reparametrization `τ` in terms of `universalFiveFourInvariant (extendedRadius ℓ θ τ)`. -/
theorem HasLegendreDataAt.isCusp54_smooth_iff_extendedRadius {γ : ℝ → ℝ²} {ℓ θ τ : ℝ → ℝ}
    (h : HasLegendreDataAt γ ℓ θ 0) (hθreg : IsAngularlyRegularAt θ 0)
    (hτ0 : τ 0 = 0) (hτ : ContDiffAt ℝ ∞ τ 0)
    (hθτ : ∀ᶠ u in 𝓝 0, θ (τ u) = u + θ 0)
    (h0 : extendedRadius ℓ θ τ 0 = 0) (h1 : deriv (extendedRadius ℓ θ τ) 0 = 0)
    (h2 : iteratedDeriv 2 (extendedRadius ℓ θ τ) 0 = 0)
    (h3 : iteratedDeriv 3 (extendedRadius ℓ θ τ) 0 ≠ 0) :
    (WaveFront.IsCusp54At γ 0 ↔ universalFiveFourInvariant (extendedRadius ℓ θ τ) = 0) ∧
      (WaveFront.IsCusp54PlusAt γ 0 ↔ 0 < universalFiveFourInvariant (extendedRadius ℓ θ τ)) ∧
      (WaveFront.IsCusp54MinusAt γ 0 ↔
        universalFiveFourInvariant (extendedRadius ℓ θ τ) < 0) := by
  obtain ⟨hτ', hang⟩ := hasAngularParamAt_comp_of_theta h hθreg hτ0 hτ hθτ
  rw [← hang.isCusp54At_iff h0 h1 h2 h3, ← hang.isCusp54PlusAt_iff h0 h1 h2 h3,
    ← hang.isCusp54MinusAt_iff h0 h1 h2 h3,
    WaveFront.IsCusp54At.comp_reparam hτ hτ',
    WaveFront.IsCusp54PlusAt.comp_reparam hτ hτ',
    WaveFront.IsCusp54MinusAt.comp_reparam hτ hτ', hτ0]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Vanishing-order correspondence for $3/2$-, $4/3$-, and $C^1$ $(4, 5)$-cusps in terms of the
extended signed radius of curvature `ρ`. -/
theorem HasAngularParamAt.cusp_vanishingOrder_correspondence {f : ℝ → ℝ²} {ρ : ℝ → ℝ} {θ₀ : ℝ}
    (h : HasAngularParamAt f ρ θ₀ 0) :
    (WaveFront.IsCusp32At f 0 ↔ ContDiff.HasVanishingOrderAt ρ 0 1) ∧
      (WaveFront.IsCusp43At f 0 ↔ ContDiff.HasVanishingOrderAt ρ 0 2) ∧
      (WaveFront.IsCusp54C1At f 0 ↔ ContDiff.HasVanishingOrderAt ρ 0 3) :=
  ⟨h.isCusp32At_iff_vanishingOrder, h.isCusp43At_iff_vanishingOrder,
    h.isCusp54C1At_iff_vanishingOrder⟩

end Papers.arxiv_2609_14653
