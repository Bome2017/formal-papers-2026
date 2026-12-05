module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.BallObservables
public import Papers.arxiv_2608_10612.BallLatticeBounds
public import Papers.arxiv_2608_10612.BallMeasurability

import PaperLib.Analysis.CompressibleEuler.RadialEquations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Microscopic Liouville Operator and Irving–Kirkwood Conservation Laws

Formalization of the microscopic Liouville operator and Irving–Kirkwood conservation laws in
Section 1.2 (`\label{subsec:motivation}`, `(1.10)`–`(1.12)`) of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612v1`) under
standard Lean axioms. Unit-ball observables and lattice moment bounds on `PhaseConfig` live in
`BallObservables.lean`; the Gibbs characterization, Gaussian–virial closure, and local-equilibrium
derivation of the compressible Euler equations (Theorem 1.1, `(1.13a)`–`(1.13c)`) follow in
`LocalEquilibriumEuler.lean`.

* **Microscopic Liouville operator and Irving–Kirkwood conservation identities**:
  smooth finite-range radial pair potentials `IsFiniteRangeSmoothPotential`, `1`- and `2`-body
  local observables `pairLocalObs` and `IsSmoothLocalObservable`, generator
  `phaseConfigLiouville`, and exact Irving–Kirkwood identities for smeared mass, momentum, and
  total energy.

## Main declarations
* `Papers.«arxiv-2608.10612».IsFiniteRangeSmoothPotential`,
  `Papers.«arxiv-2608.10612».isFiniteRangeSmoothPotential_cubicBump`,
  `Papers.«arxiv-2608.10612».pairForceKernel`, `Papers.«arxiv-2608.10612».oneBodyObs`,
  `Papers.«arxiv-2608.10612».twoBodyObs`, `Papers.«arxiv-2608.10612».pairLocalObs`,
  `Papers.«arxiv-2608.10612».IsSmoothLocalObservable`,
  `Papers.«arxiv-2608.10612».microPairForce`, `Papers.«arxiv-2608.10612».microTransportOp`,
  `Papers.«arxiv-2608.10612».phaseConfigLiouville`,
  `Papers.«arxiv-2608.10612».irving_kirkwood_{mass,momentum,energy}`

## Source correspondence
* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–354):
  `phaseConfigLiouville`, `IsSmoothLocalObservable`, and `irving_kirkwood_{mass,momentum,energy}`
  (`(1.10)`–`(1.12)`).

## Formalization notes
* Equation `(1.10)` (line 301) follows De Masi–Ianiro–Pellegrinotti–Presutti (1984, Section 0) in
  writing `(d / dτ) μ^ε(T_τ^* g) = -μ^ε(T_τ^* ℒ g)` with skew-adjoint generator
  `ℒ = -∑_j (u_j · ∇_{x_j} + F_j · ∇_{u_j})`, opposite in sign to `(1.8)`.
  See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/
public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private def finSpatiallyBoundedPts (ω : PhaseConfig) (Λ : Set Space3)
    (hΛ : IsBounded Λ) (hω : IsSpatiallyLocallyFinite ω) : Finset ω.pts :=
  (Set.Finite.of_finite_image (s := {p : ω.pts | p.1.1 ∈ Λ}) (f := Subtype.val)
    (((isSpatiallyLocallyFinite_iff.mp hω) hΛ).subset
      (by rintro _ ⟨p, hpΛ, rfl⟩; exact ⟨p.2, hpΛ, trivial⟩))
    Subtype.val_injective.injOn).toFinset

private lemma mem_finSpatiallyBoundedPts_iff {ω : PhaseConfig} {Λ : Set Space3}
    {hΛ : IsBounded Λ} {hω : IsSpatiallyLocallyFinite ω} {p : ω.pts} :
    p ∈ finSpatiallyBoundedPts ω Λ hΛ hω ↔ p.1.1 ∈ Λ := by simp [finSpatiallyBoundedPts]

/-! ### 1. Microscopic Liouville Operator and Irving–Kirkwood Conservation Identities -/

/-- Smooth finite-range radial pair potential hypothesis: `Φ` has range `R₀ > 0`, derivative `Φ'`
on `(0, ∞)` with `Φ'(0) = 0`, vanishes with `Φ'` on `[R₀, ∞)`, and `ξ ↦ Φ ‖ξ‖` is `C²` on `ℝ³`. -/
def IsFiniteRangeSmoothPotential (Φ Φ' : ℝ → ℝ) (R₀ : ℝ) : Prop :=
  0 < R₀ ∧ Φ' 0 = 0 ∧ (∀ r > 0, HasDerivAt Φ (Φ' r) r) ∧
    (∀ r ≥ R₀, Φ r = 0 ∧ Φ' r = 0) ∧ ContDiff ℝ 2 (fun ξ : Space3 ↦ Φ ‖ξ‖)

@[simp, grind =]
theorem isFiniteRangeSmoothPotential_iff {Φ Φ' : ℝ → ℝ} {R₀ : ℝ} :
    IsFiniteRangeSmoothPotential Φ Φ' R₀ ↔
      0 < R₀ ∧ Φ' 0 = 0 ∧ (∀ r > 0, HasDerivAt Φ (Φ' r) r) ∧
        (∀ r ≥ R₀, Φ r = 0 ∧ Φ' r = 0) ∧ ContDiff ℝ 2 (fun ξ : Space3 ↦ Φ ‖ξ‖) := by rfl

/-- Concrete positive smooth finite-range radial potential witness: the cubic bump
`Φ(r) = max (1 - r²) 0 ^ 3` of range `R₀ = 1` with `Φ(0) = 1`. -/
theorem isFiniteRangeSmoothPotential_cubicBump :
    IsFiniteRangeSmoothPotential (fun r ↦ (max (1 - r ^ 2) 0) ^ 3)
      (fun r ↦ if r < 1 then -6 * r * (1 - r ^ 2) ^ 2 else 0) 1 ∧
      (max (1 - (0 : ℝ) ^ 2) 0) ^ 3 = 1 := by
  let g : ℝ → ℝ := fun t ↦ (max t 0) ^ 3
  let g₁ : ℝ → ℝ := fun t ↦ if 0 ≤ t then 3 * t ^ 2 else 0
  let g₂ : ℝ → ℝ := fun t ↦ max (6 * t) 0
  have hg_d : ∀ t : ℝ, HasDerivAt g (g₁ t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 0)
        dsimp only [g]; rw [max_eq_right hs.le, zero_pow (by norm_num)]
      refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp only [g₁]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]
    · have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
      have hg10 : g₁ 0 = 0 := by
        dsimp only [g₁]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num
      rw [hasDerivAt_iff_tendsto, hg0, hg10]
      have hlim : Tendsto (fun x : ℝ ↦ |x| ^ 2) (𝓝 0) (𝓝 0) := by
        simpa only [sq_abs, zero_pow (by norm_num : 2 ≠ 0)] using
          (continuous_pow 2).tendsto (0 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun x ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0
        rw [sub_zero, smul_zero, sub_zero, sub_zero, norm_zero, inv_zero, zero_mul, abs_zero]
        norm_num
      · rw [sub_zero, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        have hle : |max x 0| ^ 3 ≤ |x| ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _)
            (by rw [abs_of_nonneg (le_max_right x 0)]; exact max_le (le_abs_self x) (abs_nonneg x))
            3
        calc |x|⁻¹ * |g x|
            = |x|⁻¹ * |max x 0| ^ 3 := by dsimp only [g]; rw [abs_pow]
          _ ≤ |x|⁻¹ * |x| ^ 3 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg x))
          _ = |x| ^ 2 := by
              rw [show |x| ^ 3 = |x| * |x| ^ 2 by ring, ← mul_assoc,
                inv_mul_cancel₀ (abs_ne_zero.mpr hx0), one_mul]
    · have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 3 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        dsimp only [g]; rw [max_eq_left hs.le]
      refine ((hasDerivAt_pow 3 t).congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp only [g₁]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h)]; norm_num
  have hg₁_d : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : g₁ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 0)
        dsimp only [g₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs.not_ge
      refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp only [g₂]; rw [max_eq_right (by linarith)]
    · have hg10 : g₁ 0 = 0 := by
        dsimp only [g₁]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num
      have hg20 : g₂ 0 = 0 := by dsimp only [g₂]; norm_num
      rw [hasDerivAt_iff_tendsto, hg10, hg20]
      have hlim : Tendsto (fun x : ℝ ↦ 3 * |x|) (𝓝 0) (𝓝 0) := by
        simpa only [id_eq, abs_zero, mul_zero] using
          (continuous_id.abs.const_mul (3 : ℝ)).tendsto (0 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun x ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0
        rw [sub_zero, smul_zero, sub_zero, sub_zero, norm_zero, inv_zero, zero_mul, abs_zero,
          mul_zero]
      · rw [sub_zero, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hxp : 0 ≤ x
        · dsimp only [g₁]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxp h)]
          exact le_of_eq (by
            calc |x|⁻¹ * |3 * x ^ 2|
                = |x|⁻¹ * (3 * |x| ^ 2) := by
                    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
              _ = 3 * |x| := by
                    rw [show 3 * |x| ^ 2 = |x| * (3 * |x|) by ring, ← mul_assoc,
                      inv_mul_cancel₀ (abs_ne_zero.mpr hx0), one_mul])
        · dsimp only [g₁]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxp), abs_zero, mul_zero]
          positivity
    · have hev : g₁ =ᶠ[𝓝 t] fun s : ℝ ↦ 3 * s ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        dsimp only [g₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
      refine (((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp only [g₂]; rw [max_eq_left (by linarith)]; norm_num; ring
  have hg₁_diff : Differentiable ℝ g₁ := fun t ↦ (hg₁_d t).differentiableAt
  have hg₁_deriv : deriv g₁ = g₂ := funext fun t ↦ (hg₁_d t).deriv
  have hg₂_cont : Continuous g₂ := (continuous_const.mul continuous_id).max continuous_const
  have hg₁_c1 : ContDiff ℝ 1 g₁ :=
    contDiff_one_iff_deriv.mpr ⟨hg₁_diff, by rw [hg₁_deriv]; exact hg₂_cont⟩
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_d t).differentiableAt
  have hg_deriv : deriv g = g₁ := funext fun t ↦ (hg_d t).deriv
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
    exact ⟨hg_diff, fun h ↦ absurd h WithTop.one_ne_top, by rw [hg_deriv]; exact hg₁_c1⟩
  have hξ : ContDiff ℝ 2 (fun ξ : Space3 ↦ 1 - ‖ξ‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have h0_der : (fun r : ℝ ↦ if r < 1 then -6 * r * (1 - r ^ 2) ^ 2 else 0) 0 = 0 := by simp
  refine ⟨⟨zero_lt_one, h0_der, fun r hr ↦ ?_, fun r hr ↦ ?_, hg_c2.comp hξ⟩, by norm_num⟩
  · have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).congr_deriv (by simp)
    refine ((hg_d (1 - r ^ 2)).comp r hsub).congr_deriv ?_
    dsimp only [g₁]
    by_cases hlt : r < 1
    · have hnonneg : 0 ≤ 1 - r ^ 2 := by nlinarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnonneg h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      ring
    · have hnonpos : 1 - r ^ 2 ≤ 0 := by nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      by_cases h0 : 0 ≤ 1 - r ^ 2
      · have heq : 1 - r ^ 2 = 0 := le_antisymm hnonpos h0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), heq]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), zero_mul]
  · have hnonpos : 1 - r ^ 2 ≤ 0 := by nlinarith
    refine ⟨?_, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hr))⟩
    dsimp only; rw [max_eq_right hnonpos]; norm_num

/-- Pairwise force kernel `(Φ' ‖ξ‖ / ‖ξ‖) • ξ` on `ℝ³`. -/
def pairForceKernel (Φ' : ℝ → ℝ) (ξ : Space3) : Space3 := (Φ' ‖ξ‖ / ‖ξ‖) • ξ

theorem pairForceKernel_def (Φ' : ℝ → ℝ) (ξ : Space3) :
    pairForceKernel Φ' ξ = (Φ' ‖ξ‖ / ‖ξ‖) • ξ := by rfl

@[simp]
theorem pairForceKernel_zero (Φ' : ℝ → ℝ) : pairForceKernel Φ' 0 = 0 := by
  simp [pairForceKernel_def]

theorem pairForceKernel_neg (Φ' : ℝ → ℝ) (ξ : Space3) :
    pairForceKernel Φ' (-ξ) = -pairForceKernel Φ' ξ := by
  rw [pairForceKernel_def, pairForceKernel_def, norm_neg, smul_neg]

/-- Fréchet derivative of `ξ ↦ Φ ‖ξ‖` at every `ξ ∈ ℝ³` (including `ξ = 0`). -/
theorem hasFDerivAt_radialPairPotential {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) (ξ : Space3) :
    HasFDerivAt (fun y : Space3 ↦ Φ ‖y‖) (innerSL ℝ (pairForceKernel Φ' ξ)) ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hf0 := ((hΦ.2.2.2.2.differentiable (by norm_num)).differentiableAt (x := 0)).hasFDerivAt
    have hf0' : HasFDerivAt (fun y : Space3 ↦ Φ ‖y‖) (fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) 0)
        (-(0 : Space3)) := by rwa [neg_zero]
    have heven : ∀ w : Space3, fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) 0 w = 0 := fun w ↦ by
      have hneg : HasFDerivAt (fun y : Space3 ↦ Φ ‖-y‖)
          ((fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) 0).comp (-ContinuousLinearMap.id ℝ Space3)) 0 :=
        hf0'.comp (0 : Space3) (hasFDerivAt_id (0 : Space3)).neg
      rw [show (fun y : Space3 ↦ Φ ‖-y‖) = fun y ↦ Φ ‖y‖ from funext fun y ↦ by rw [norm_neg]]
        at hneg
      have hw := ContinuousLinearMap.ext_iff.mp (hf0.unique hneg) w
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        map_neg] at hw
      linarith
    have hfderiv0 : fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) 0 = 0 := ContinuousLinearMap.ext heven
    rwa [pairForceKernel_zero, map_zero, ← hfderiv0]
  · have hc := CompressibleEuler.hasFDerivAt_radialScalarField hξ
      (hΦ.2.2.1 ‖ξ‖ (norm_pos_iff.mpr hξ))
    rw [show CompressibleEuler.radialScalarField Φ = fun y : Space3 ↦ Φ ‖y‖ from
      funext fun _ ↦ rfl] at hc
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [pairForceKernel_def, CompressibleEuler.radialUnitDir_def, innerSL_apply_apply,
      smul_apply, real_inner_smul_left, smul_eq_mul, div_eq_mul_inv]; ring

private lemma contDiff_pairForceKernel {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) : ContDiff ℝ 1 (pairForceKernel Φ') := by
  have heq : pairForceKernel Φ' = fun ξ : Space3 ↦ WithLp.toLp 2 fun α : Fin 3 ↦
      fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) ξ (EuclideanSpace.single α 1) := by
    ext ξ α; dsimp only
    rw [(hasFDerivAt_radialPairPotential hΦ ξ).fderiv, innerSL_apply_apply,
      EuclideanSpace.inner_single_right]; simp
  rw [heq]
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 ↦ ℝ) (n := 1)).comp
    (contDiff_pi.mpr fun α ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).contDiff.comp
    (hΦ.2.2.2.2.fderiv_right (m := 1) (by norm_num))

private lemma pairForceKernel_eq_zero_of_le {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ξ : Space3} (hξ : R₀ ≤ ‖ξ‖) :
    pairForceKernel Φ' ξ = 0 := by
  rw [pairForceKernel_def, (hΦ.2.2.2.1 ‖ξ‖ hξ).2, zero_div, zero_smul]

/-- Empirical `1`-body observable `∑_{(q, v) ∈ ω} f₁(q, v)`. -/
def oneBodyObs (f₁ : Space3 × Space3 → ℝ) (ω : PhaseConfig) : ℝ := ∑' p : ω.pts, f₁ p.1

theorem oneBodyObs_def (f₁ : Space3 × Space3 → ℝ) (ω : PhaseConfig) :
    oneBodyObs f₁ ω = ∑' p : ω.pts, f₁ p.1 := by unfold oneBodyObs; rfl

/-- Empirical `2`-body observable `(1 / 2) ∑_{(p₀, p₁) ∈ distinctTuples 2 ω} f₂(p₀, p₁)`. -/
def twoBodyObs (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (ω : PhaseConfig) : ℝ :=
  (1 / 2 : ℝ) * ∑' p : distinctTuples 2 ω.pts, f₂ p.1

theorem twoBodyObs_def (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (ω : PhaseConfig) :
    twoBodyObs f₂ ω = (1 / 2 : ℝ) * ∑' p : distinctTuples 2 ω.pts, f₂ p.1 := by
  unfold twoBodyObs; rfl

/-- Combined `1`-body and `2`-body local observable on `PhaseConfig`. -/
def pairLocalObs (f₁ : Space3 × Space3 → ℝ) (f₂ : (Fin 2 → Space3 × Space3) → ℝ)
    (ω : PhaseConfig) : ℝ := oneBodyObs f₁ ω + twoBodyObs f₂ ω

theorem pairLocalObs_def (f₁ : Space3 × Space3 → ℝ) (f₂ : (Fin 2 → Space3 × Space3) → ℝ)
    (ω : PhaseConfig) : pairLocalObs f₁ f₂ ω = oneBodyObs f₁ ω + twoBodyObs f₂ ω := by
  unfold pairLocalObs; rfl

/-- Ordered `2`-tuple `![a, b] : Fin 2 → α`. -/
def pairTuple {α : Type*} (a b : α) : Fin 2 → α := ![a, b]
@[simp] theorem pairTuple_zero {α : Type*} (a b : α) : pairTuple a b 0 = a := by
  unfold pairTuple; rfl
@[simp] theorem pairTuple_one {α : Type*} (a b : α) : pairTuple a b 1 = b := by
  unfold pairTuple; rfl

private lemma mem_distinctTuples_pairTuple {α : Type*} {ξ : Set α} {a b : α}
    (ha : a ∈ ξ) (hb : b ∈ ξ) (hab : a ≠ b) : pairTuple a b ∈ distinctTuples 2 ξ :=
  mem_distinctTuples_iff.mpr
    ⟨by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [pairTuple],
      by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [ha, hb]⟩

private def pairSwapEquiv {α : Type*} (ξ : Set α) : distinctTuples 2 ξ ≃ distinctTuples 2 ξ where
  toFun u := ⟨pairTuple (u.1 1) (u.1 0), mem_distinctTuples_pairTuple
    ((mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩) ((mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩)
    fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)⟩
  invFun u := ⟨pairTuple (u.1 1) (u.1 0), mem_distinctTuples_pairTuple
    ((mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩) ((mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩)
    fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)⟩
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv u := by ext i; fin_cases i <;> rfl

private lemma twoBodyObs_swap (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (ω : PhaseConfig) :
    twoBodyObs (fun u ↦ f₂ (pairTuple (u 1) (u 0))) ω = twoBodyObs f₂ ω := by
  rw [twoBodyObs_def, twoBodyObs_def]; congr 1
  exact (pairSwapEquiv ω.pts).tsum_eq fun u ↦ f₂ u.1

private def sigmaEraseEquivDistinctTuples2 (ω : PhaseConfig) :
    (Σ p : ω.pts, (ω.erasePt p.1).pts) ≃ distinctTuples 2 ω.pts where
  toFun z := ⟨pairTuple z.1.1 z.2.1, by
    have hz : z.2.1 ∈ ω.pts \ {z.1.1} := by simpa [PointConfig.pts_erasePt] using z.2.2
    exact mem_distinctTuples_pairTuple z.1.2 hz.1 fun h ↦ hz.2 h.symm⟩
  invFun u := ⟨⟨u.1 0, (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩⟩,
    ⟨u.1 1, by rw [PointConfig.pts_erasePt]; exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
      fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)⟩⟩⟩
  left_inv z := Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext rfl))
  right_inv u := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)

private lemma summable_sigma_erase_row {ω : PhaseConfig}
    {g : Space3 × Space3 → Space3 × Space3 → ℝ}
    (hg : Summable fun u : distinctTuples 2 ω.pts ↦ g (u.1 0) (u.1 1)) :
    Summable fun p : ω.pts ↦ ∑' y : (ω.erasePt p.1).pts, g p.1 y.1 :=
  ((sigmaEraseEquivDistinctTuples2 ω).summable_iff.mpr hg).sigma

private lemma tsum_row_erase_eq_twoBody {ω : PhaseConfig}
    {g : Space3 × Space3 → Space3 × Space3 → ℝ}
    (hg : Summable fun u : distinctTuples 2 ω.pts ↦ g (u.1 0) (u.1 1)) :
    (∑' p : ω.pts, ∑' y : (ω.erasePt p.1).pts, g p.1 y.1) =
      2 * twoBodyObs (fun u ↦ g (u 0) (u 1)) ω := by
  have hpt : Summable fun z : Σ p : ω.pts, (ω.erasePt p.1).pts ↦ g z.1.1 z.2.1 :=
    (sigmaEraseEquivDistinctTuples2 ω).summable_iff.mpr hg
  have hcol : ∀ b : ω.pts, Summable fun c : (ω.erasePt b.1).pts ↦ g b.1 c.1 := fun b ↦
    hpt.comp_injective (show Function.Injective (Sigma.mk b) from
      fun _ _ h ↦ by injection h)
  rw [← hpt.tsum_sigma' hcol, twoBodyObs_def, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 from by norm_num, one_mul,
    ← (sigmaEraseEquivDistinctTuples2 ω).tsum_eq fun u ↦ g (u.1 0) (u.1 1)]; rfl

private lemma twoBodyObs_eq_row_pairTuple {ω : PhaseConfig}
    {f₂ : (Fin 2 → Space3 × Space3) → ℝ}
    (hf : Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1) :
    twoBodyObs f₂ ω =
      (1 / 2 : ℝ) * ∑' p : ω.pts, ∑' y : (ω.erasePt p.1).pts, f₂ (pairTuple p.1 y.1) := by
  have hpt : Summable fun z : Σ p : ω.pts, (ω.erasePt p.1).pts ↦ f₂ (pairTuple z.1.1 z.2.1) :=
    (sigmaEraseEquivDistinctTuples2 ω).summable_iff.mpr hf
  have hcol : ∀ b : ω.pts, Summable fun c : (ω.erasePt b.1).pts ↦ f₂ (pairTuple b.1 c.1) :=
    fun b ↦ hpt.comp_injective (show Function.Injective (Sigma.mk b) from
      fun _ _ h ↦ by injection h)
  rw [twoBodyObs_def, ← (sigmaEraseEquivDistinctTuples2 ω).tsum_eq fun u ↦ f₂ u.1,
    show (∑' z : Σ p : ω.pts, (ω.erasePt p.1).pts, f₂ (sigmaEraseEquivDistinctTuples2 ω z).1) =
      ∑' z : Σ p : ω.pts, (ω.erasePt p.1).pts, f₂ (pairTuple z.1.1 z.2.1) from rfl,
    hpt.tsum_sigma' hcol]

private lemma summable_oneBody_of_bounded {ω : PhaseConfig} {Λ : Set Space3} (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) {f₁ : Space3 × Space3 → ℝ}
    (hf₁ : ∀ q v, q ∉ Λ → f₁ (q, v) = 0) : Summable fun p : ω.pts ↦ f₁ p.1 :=
  summable_of_ne_finset_zero (s := finSpatiallyBoundedPts ω Λ hΛ hω) fun p hp ↦
    hf₁ p.1.1 p.1.2 (mt mem_finSpatiallyBoundedPts_iff.mpr hp)

private lemma summable_twoBody_of_bounded {ω : PhaseConfig} {Λ : Set Space3} (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) {f₂ : (Fin 2 → Space3 × Space3) → ℝ}
    (hf₂ : ∀ u : Fin 2 → Space3 × Space3, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ → f₂ u = 0) :
    Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1 := by
  have hfin : (distinctTuples 2 (ω.pts ∩ (Λ ×ˢ univ))).Finite :=
    finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω hΛ)
  let supp : Set (distinctTuples 2 ω.pts) := {u : distinctTuples 2 ω.pts | f₂ u.1 ≠ 0}
  have hsupp_fin : supp.Finite :=
    Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
      rintro _ ⟨u, hu, rfl⟩
      have hboth : (u.1 0).1 ∈ Λ ∧ (u.1 1).1 ∈ Λ := by
        by_contra hnot; exact hu (hf₂ u.1 (by tauto))
      refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩, hboth.1, trivial⟩
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩, hboth.2, trivial⟩))
      Subtype.val_injective.injOn
  exact summable_of_ne_finset_zero (s := hsupp_fin.toFinset) fun u hu ↦ by
    by_contra hne; exact hu (hsupp_fin.mem_toFinset.mpr hne)

/-- Smooth cylindrical/local observable predicate on `PhaseConfig` (`C¹` compactly supported
`1`-body and `2`-body kernels with cubic/linear polynomial velocity bounds). -/
def IsSmoothLocalObservable (g : PhaseConfig → ℝ) : Prop :=
  ∃ (f₁ : Space3 × Space3 → ℝ) (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (R C : ℝ),
    g = pairLocalObs f₁ f₂ ∧ 0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 f₂ ∧
    (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) ∧
    (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) ∧
    (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) ∧
    (∀ q v, ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ ≤ C * (1 + ‖v‖ ^ 3)) ∧
    (∀ q v, ‖fderiv ℝ (fun v' ↦ f₁ (q, v')) v‖ ≤ C * (1 + ‖v‖ ^ 2)) ∧
    (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) ∧
    (∀ u : Fin 2 → Space3 × Space3, ‖fderiv ℝ f₂ u‖ ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))

@[simp, grind =]
theorem isSmoothLocalObservable_iff {g : PhaseConfig → ℝ} :
    IsSmoothLocalObservable g ↔ ∃ (f₁ : Space3 × Space3 → ℝ) (f₂ : (Fin 2 → Space3 × Space3) → ℝ)
      (R C : ℝ), g = pairLocalObs f₁ f₂ ∧ 0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 f₂ ∧
      (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) ∧
      (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) ∧
      (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) ∧
      (∀ q v, ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ ≤ C * (1 + ‖v‖ ^ 3)) ∧
      (∀ q v, ‖fderiv ℝ (fun v' ↦ f₁ (q, v')) v‖ ≤ C * (1 + ‖v‖ ^ 2)) ∧
      (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) ∧
      (∀ u : Fin 2 → Space3 × Space3, ‖fderiv ℝ f₂ u‖ ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) := by
  unfold IsSmoothLocalObservable; rfl

/-- Net pairwise force `-∑_{p' ∈ ω \ {p}} pairForceKernel Φ' (p.1 - p'.1)` on particle `p`. -/
def microPairForce (Φ' : ℝ → ℝ) (ω : PhaseConfig) (p : Space3 × Space3) : Space3 :=
  -∑' y : (ω.erasePt p).pts, pairForceKernel Φ' (p.1 - y.1.1)

theorem microPairForce_def (Φ' : ℝ → ℝ) (ω : PhaseConfig) (p : Space3 × Space3) :
    microPairForce Φ' ω p =
      -∑' y : (ω.erasePt p).pts, pairForceKernel Φ' (p.1 - y.1.1) := by
  unfold microPairForce; rfl

/-- Forward Newtonian transport generator `∑_{p ∈ ω} (v · ∇_q g + F_p · ∇_v g)` on `PhaseConfig`. -/
def microTransportOp (Φ' : ℝ → ℝ) (g : PhaseConfig → ℝ) (ω : PhaseConfig) : ℝ :=
  ∑' p : ω.pts, (fderiv ℝ (fun q' ↦ g ((ω.erasePt p.1).insertPt (q', p.1.2))) p.1.1 p.1.2 +
    fderiv ℝ (fun v' ↦ g ((ω.erasePt p.1).insertPt (p.1.1, v'))) p.1.2
      (microPairForce Φ' ω p.1))

theorem microTransportOp_def (Φ' : ℝ → ℝ) (g : PhaseConfig → ℝ) (ω : PhaseConfig) :
    microTransportOp Φ' g ω = ∑' p : ω.pts, (fderiv ℝ (fun q' ↦
      g ((ω.erasePt p.1).insertPt (q', p.1.2))) p.1.1 p.1.2 +
        fderiv ℝ (fun v' ↦ g ((ω.erasePt p.1).insertPt (p.1.1, v'))) p.1.2
          (microPairForce Φ' ω p.1)) := by unfold microTransportOp; rfl

/-- Microscopic skew-adjoint Liouville operator `ℒ = -microTransportOp` matching `(1.10)`. -/
def phaseConfigLiouville (Φ' : ℝ → ℝ) (g : PhaseConfig → ℝ) (ω : PhaseConfig) : ℝ :=
  -microTransportOp Φ' g ω

theorem phaseConfigLiouville_def (Φ' : ℝ → ℝ) (g : PhaseConfig → ℝ) (ω : PhaseConfig) :
    phaseConfigLiouville Φ' g ω = -microTransportOp Φ' g ω := by
  unfold phaseConfigLiouville; rfl

@[simp] theorem neg_phaseConfigLiouville_apply (Φ' : ℝ → ℝ) (g : PhaseConfig → ℝ)
    (ω : PhaseConfig) : -phaseConfigLiouville Φ' g ω = microTransportOp Φ' g ω := by
  rw [phaseConfigLiouville_def, neg_neg]

private lemma eventually_notMem_pts_of_notMem {η : PhaseConfig} {p₀ : Space3 × Space3}
    (hp₀ : p₀ ∉ η.pts) : ∀ᶠ p' in 𝓝 p₀, p' ∉ η.pts := by
  have hcl := (η.finite_inter (Metric.isBounded_closedBall (x := p₀) (r := 1))).isClosed
  filter_upwards [(Metric.isOpen_ball.sdiff hcl).mem_nhds
    ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ hp₀ h.1⟩] with p' hp' hp'_in
  exact hp'.2 ⟨hp'_in, Metric.ball_subset_closedBall hp'.1⟩

private lemma isSpatiallyLocallyFinite_erasePt {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (p : Space3 × Space3) :
    IsSpatiallyLocallyFinite (ω.erasePt p) := isSpatiallyLocallyFinite_iff.mpr fun Λ hΛ ↦
  ((isSpatiallyLocallyFinite_iff.mp hω) hΛ).subset
    (inter_subset_inter_left _ (by rw [PointConfig.pts_erasePt]; exact sdiff_subset))

private def insertPtEquivOption {η : PhaseConfig} {p' : Space3 × Space3} (hp' : p' ∉ η.pts) :
    Option η.pts ≃ (η.insertPt p').pts where
  toFun
    | none => ⟨p', by simp⟩
    | some y => ⟨y.1, by simp [y.2]⟩
  invFun z := by
    classical
    exact if h : z.1 = p' then none else some ⟨z.1,
      (by simpa [PointConfig.pts_insertPt] using z.2 : z.1 = p' ∨ _).resolve_left h⟩
  left_inv
    | none => by
        classical
        dsimp only; split_ifs with h <;> [rfl; exact absurd rfl h]
    | some y => by
        classical
        have hne : y.1 ≠ p' := fun h ↦ hp' (h ▸ y.2)
        dsimp only; split_ifs with h <;> [exact absurd h hne; rfl]
  right_inv z := by
    classical
    dsimp only; split_ifs with h <;> [exact Subtype.ext h.symm; rfl]

private lemma tsum_option_eq {α : Type*} {f : Option α → ℝ}
    (hf : Summable fun x : α ↦ f (some x)) :
    (∑' o : Option α, f o) = f none + ∑' x : α, f (some x) := by
  have h0 : HasSum (fun o : Option α ↦ if o = none then f none else 0) (f none) :=
    hasSum_ite_eq (none : Option α) (f none)
  have h1 : HasSum (fun o : Option α ↦ if o = none then (0 : ℝ) else f o)
      (∑' x : α, f (some x)) := by
    refine ((Option.some_injective α).hasSum_iff
      (f := fun o : Option α ↦ if o = none then (0 : ℝ) else f o) ?_).mp ?_
    · rintro (_ | x) hx <;> [rfl; exact absurd ⟨x, rfl⟩ hx]
    · simpa [Function.comp_def] using hf.hasSum
  have hsum : HasSum (fun o : Option α ↦ f o) (f none + ∑' x : α, f (some x)) := by
    simpa [Function.const_def] using by convert h0.add h1 using 1; ext (_ | x) <;> simp
  exact hsum.tsum_eq

private lemma tsum_insertPt_of_notMem {η : PhaseConfig} {p' : Space3 × Space3} (hp' : p' ∉ η.pts)
    (g : Space3 × Space3 → ℝ) (hg : Summable fun x : η.pts ↦ g x.1) :
    (∑' b : (η.insertPt p').pts, g b.1) = g p' + ∑' x : η.pts, g x.1 := by
  rw [← (insertPtEquivOption hp').tsum_eq fun b ↦ g b.1]
  exact tsum_option_eq (f := fun o : Option η.pts ↦ g (insertPtEquivOption hp' o).1) hg

private lemma oneBodyObs_insertPt_of_notMem {η : PhaseConfig} (hη : IsSpatiallyLocallyFinite η)
    {Λ : Set Space3} (hΛ : IsBounded Λ) {f₁ : Space3 × Space3 → ℝ}
    (hf₁ : ∀ q v, q ∉ Λ → f₁ (q, v) = 0) {p' : Space3 × Space3} (hp' : p' ∉ η.pts) :
    oneBodyObs f₁ (η.insertPt p') = f₁ p' + oneBodyObs f₁ η := by
  rw [oneBodyObs_def, oneBodyObs_def]
  exact tsum_insertPt_of_notMem hp' f₁ (summable_oneBody_of_bounded hΛ hη hf₁)

private lemma twoBodyObs_insertPt_of_notMem {η : PhaseConfig} (hη : IsSpatiallyLocallyFinite η)
    {Λ : Set Space3} (hΛ : IsBounded Λ) {f₂ : (Fin 2 → Space3 × Space3) → ℝ}
    (hf₂ : ∀ u : Fin 2 → Space3 × Space3, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ → f₂ u = 0)
    {p' : Space3 × Space3} (hp' : p' ∉ η.pts) :
    twoBodyObs f₂ (η.insertPt p') =
      (1 / 2 : ℝ) * (∑' y : η.pts, (f₂ (pairTuple p' y.1) + f₂ (pairTuple y.1 p'))) +
        twoBodyObs f₂ η := by
  have hη' : IsSpatiallyLocallyFinite (η.insertPt p') := isSpatiallyLocallyFinite_iff.mpr fun B hB ↦
    (((isSpatiallyLocallyFinite_iff.mp hη) hB).insert p').subset fun x ⟨hx₁, hx₂⟩ ↦ by
      rw [PointConfig.pts_insertPt] at hx₁
      exact hx₁.elim (fun h ↦ h ▸ mem_insert _ _) fun hxη ↦ mem_insert_of_mem _ ⟨hxη, hx₂⟩
  have hsum_u' := summable_twoBody_of_bounded hΛ hη' hf₂
  have hsum_u := summable_twoBody_of_bounded hΛ hη hf₂
  have hsum_sig : Summable fun z : Σ p : (η.insertPt p').pts, ((η.insertPt p').erasePt p.1).pts ↦
      f₂ (pairTuple z.1.1 z.2.1) :=
    (sigmaEraseEquivDistinctTuples2 (η.insertPt p')).summable_iff.mpr hsum_u'
  let rowSum (x : Space3 × Space3) : ℝ :=
    ∑' y : ((η.insertPt p').erasePt x).pts, f₂ (pairTuple x y.1)
  have hg_η : Summable fun x : η.pts ↦ rowSum x.1 :=
    ((insertPtEquivOption hp').summable_iff.mpr hsum_sig.sigma).comp_injective
      (Option.some_injective _)
  have hnone : rowSum p' = ∑' y : η.pts, f₂ (pairTuple p' y.1) := by
    dsimp only [rowSum]; rw [PointConfig.erasePt_insertPt_of_notMem hp']
  have hsome : ∀ y : η.pts, rowSum y.1 =
      f₂ (pairTuple y.1 p') + ∑' z : (η.erasePt y.1).pts, f₂ (pairTuple y.1 z.1) := fun y ↦ by
    have hp'_not : p' ∉ (η.erasePt y.1).pts := fun h ↦
      hp' (by rw [PointConfig.pts_erasePt] at h; exact h.1)
    have hins : (η.insertPt p').erasePt y.1 = (η.erasePt y.1).insertPt p' := by
      ext x; simp only [PointConfig.pts_erasePt, PointConfig.pts_insertPt, Set.mem_sdiff,
        Set.mem_insert_iff]; grind
    rw [show rowSum y.1 = ∑' z : ((η.insertPt p').erasePt y.1).pts, f₂ (pairTuple y.1 z.1)
      from rfl, hins]
    exact tsum_insertPt_of_notMem hp'_not (fun q ↦ f₂ (pairTuple y.1 q))
      (summable_oneBody_of_bounded hΛ (isSpatiallyLocallyFinite_erasePt hη y.1)
        (f₁ := fun q ↦ f₂ (pairTuple y.1 q)) fun q v hq ↦ hf₂ _ (Or.inr hq))
  have hs1 : Summable fun y : η.pts ↦ f₂ (pairTuple p' y.1) :=
    summable_oneBody_of_bounded hΛ hη (f₁ := fun q ↦ f₂ (pairTuple p' q))
      fun q v hq ↦ hf₂ _ (Or.inr hq)
  have hs2 : Summable fun y : η.pts ↦ f₂ (pairTuple y.1 p') :=
    summable_oneBody_of_bounded hΛ hη (f₁ := fun q ↦ f₂ (pairTuple q p'))
      fun q v hq ↦ hf₂ _ (Or.inl hq)
  have hsum_η : Summable fun z : Σ y : η.pts, (η.erasePt y.1).pts ↦ f₂ (pairTuple z.1.1 z.2.1) :=
    (sigmaEraseEquivDistinctTuples2 η).summable_iff.mpr hsum_u
  rw [twoBodyObs_eq_row_pairTuple hsum_u',
    show (∑' b : (η.insertPt p').pts, ∑' c : ((η.insertPt p').erasePt b.1).pts,
      f₂ (pairTuple b.1 c.1)) = ∑' b : (η.insertPt p').pts, rowSum b.1 from rfl,
    tsum_insertPt_of_notMem hp' rowSum hg_η, hnone, tsum_congr hsome,
    hs2.tsum_add hsum_η.sigma, ← add_assoc, ← hs1.tsum_add hs2, mul_add,
    ← twoBodyObs_eq_row_pairTuple hsum_u]

private lemma microTransportOp_pairLocalObs_term {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) {f₁ : Space3 × Space3 → ℝ}
    {K₂ : Space3 → Space3 → ℝ} {R : ℝ} (hR : 0 < R)
    (hf₁_diff : ContDiff ℝ 1 f₁) (hK₂_diff : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ K₂ q.1 q.2))
    (hf₁_supp : ∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0)
    (hK₂_supp : ∀ q₁ q₂, R ≤ ‖q₁‖ ∨ R ≤ ‖q₂‖ → K₂ q₁ q₂ = 0) (p : ω.pts) :
    let f₂ : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦ K₂ (u 0).1 (u 1).1
    fderiv ℝ (fun q' ↦ pairLocalObs f₁ f₂ ((ω.erasePt p.1).insertPt (q', p.1.2))) p.1.1 p.1.2 +
      fderiv ℝ (fun v' ↦ pairLocalObs f₁ f₂ ((ω.erasePt p.1).insertPt (p.1.1, v'))) p.1.2
        (microPairForce Φ' ω p.1) =
    fderiv ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1 p.1.2 -
      (∑' y : (ω.erasePt p.1).pts, fderiv ℝ (fun v' ↦ f₁ (p.1.1, v')) p.1.2
        (pairForceKernel Φ' (p.1.1 - y.1.1))) +
      (1 / 2 : ℝ) * ∑' y : (ω.erasePt p.1).pts,
        (fderiv ℝ (fun q' ↦ K₂ q' y.1.1) p.1.1 p.1.2 +
          fderiv ℝ (fun q' ↦ K₂ y.1.1 q') p.1.1 p.1.2) := by
  intro f₂
  let η := ω.erasePt p.1; have hη := isSpatiallyLocallyFinite_erasePt hω p.1
  let Λp := Metric.ball (0 : Space3) (‖p.1.1‖ + R + R₀ + 2)
  have hf₁_Λp : ∀ q v, q ∉ Λp → f₁ (q, v) = 0 := fun q v hq ↦ by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
    exact hf₁_supp q v (by linarith [norm_nonneg p.1.1, hΦ.1])
  have hf₂_Λp : ∀ u : Fin 2 → Space3 × Space3, (u 0).1 ∉ Λp ∨ (u 1).1 ∉ Λp → f₂ u = 0 :=
    fun u hu ↦ hK₂_supp (u 0).1 (u 1).1 (hu.imp
      (fun h0 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h0
                   linarith [norm_nonneg p.1.1, hΦ.1])
      (fun h1 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h1
                   linarith [norm_nonneg p.1.1, hΦ.1]))
  let S_η := finSpatiallyBoundedPts η Λp Metric.isBounded_ball hη
  have hev_p : ∀ᶠ p' : Space3 × Space3 in 𝓝 p.1, pairLocalObs f₁ f₂ (η.insertPt p') =
      f₁ p' + (1 / 2 : ℝ) * ∑ y ∈ S_η, (K₂ p'.1 y.1.1 + K₂ y.1.1 p'.1) +
        (oneBodyObs f₁ η + twoBodyObs f₂ η) := by
    filter_upwards [eventually_notMem_pts_of_notMem (by simp [η] : p.1 ∉ η.pts),
      continuous_fst.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))] with p' hp'_not _
    rw [pairLocalObs_def, oneBodyObs_insertPt_of_notMem hη Metric.isBounded_ball hf₁_Λp hp'_not,
      twoBodyObs_insertPt_of_notMem hη Metric.isBounded_ball hf₂_Λp hp'_not]
    have htsum_eq : (∑' y : η.pts, (f₂ (pairTuple p' y.1) + f₂ (pairTuple y.1 p'))) =
        ∑ y ∈ S_η, (K₂ p'.1 y.1.1 + K₂ y.1.1 p'.1) := by
      rw [tsum_eq_sum (s := S_η)]
      · rfl
      · intro y hy; rw [mem_finSpatiallyBoundedPts_iff, Metric.mem_ball, dist_zero_right,
          not_lt] at hy
        have hyR : R ≤ ‖y.1.1‖ := by linarith [norm_nonneg p.1.1, hΦ.1]
        dsimp only [f₂]; simp only [pairTuple_zero, pairTuple_one]
        rw [hK₂_supp p'.1 y.1.1 (Or.inr hyR), hK₂_supp y.1.1 p'.1 (Or.inl hyR), add_zero]
    rw [htsum_eq]; ring
  have hdf₁q : DifferentiableAt ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1 :=
    ((hf₁_diff.differentiable (by norm_num)).comp (by fun_prop)).differentiableAt
  have hdKl : ∀ y : Space3, DifferentiableAt ℝ (fun q' ↦ K₂ q' y) p.1.1 := fun y ↦
    ((hK₂_diff.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const y))).differentiableAt
  have hdKr : ∀ y : Space3, DifferentiableAt ℝ (fun q' ↦ K₂ y q') p.1.1 := fun y ↦
    ((hK₂_diff.differentiable (by norm_num)).comp
      ((differentiable_const y).prodMk differentiable_id)).differentiableAt
  have hhd_sum : HasFDerivAt (fun q' ↦ ∑ y ∈ S_η, (K₂ q' y.1.1 + K₂ y.1.1 q'))
      (∑ y ∈ S_η, (fderiv ℝ (fun q' ↦ K₂ q' y.1.1) p.1.1 + fderiv ℝ (fun q' ↦ K₂ y.1.1 q') p.1.1))
      p.1.1 := by
    simpa [Finset.sum_apply] using
      HasFDerivAt.fun_sum (u := S_η) fun (y : η.pts) _ ↦
        (hdKl y.1.1).hasFDerivAt.add (hdKr y.1.1).hasFDerivAt
  have hhd_q : HasFDerivAt
      (fun q' ↦ f₁ (q', p.1.2) + (1 / 2 : ℝ) * ∑ y ∈ S_η, (K₂ q' y.1.1 + K₂ y.1.1 q') +
        (oneBodyObs f₁ η + twoBodyObs f₂ η))
      (fderiv ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1 + (1 / 2 : ℝ) • ∑ y ∈ S_η,
        (fderiv ℝ (fun q' ↦ K₂ q' y.1.1) p.1.1 + fderiv ℝ (fun q' ↦ K₂ y.1.1 q') p.1.1) + 0)
      p.1.1 :=
    (hdf₁q.hasFDerivAt.add (hhd_sum.const_smul (1 / 2 : ℝ))).add (hasFDerivAt_const _ p.1.1)
  have hev_q : (fun q' ↦ pairLocalObs f₁ f₂ (η.insertPt (q', p.1.2))) =ᶠ[𝓝 p.1.1]
      fun q' ↦ f₁ (q', p.1.2) + (1 / 2 : ℝ) * ∑ y ∈ S_η, (K₂ q' y.1.1 + K₂ y.1.1 q') +
        (oneBodyObs f₁ η + twoBodyObs f₂ η) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hev_p
  have hq_eq : fderiv ℝ (fun q' ↦ pairLocalObs f₁ f₂ (η.insertPt (q', p.1.2))) p.1.1 p.1.2 =
      fderiv ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1 p.1.2 + (1 / 2 : ℝ) * ∑' y : η.pts,
        (fderiv ℝ (fun q' ↦ K₂ q' y.1.1) p.1.1 p.1.2 +
          fderiv ℝ (fun q' ↦ K₂ y.1.1 q') p.1.1 p.1.2) := by
    rw [hev_q.fderiv_eq, hhd_q.fderiv]
    simp only [add_zero, add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    congr 2; symm; refine tsum_eq_sum (s := S_η) fun y hy ↦ ?_
    rw [mem_finSpatiallyBoundedPts_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    have hyR : R ≤ ‖y.1.1‖ := by linarith [norm_nonneg p.1.1, hΦ.1]
    rw [(show (fun q' ↦ K₂ q' y.1.1) =ᶠ[𝓝 p.1.1] fun _ ↦ (0 : ℝ) from
          Eventually.of_forall fun q' ↦ hK₂_supp q' y.1.1 (Or.inr hyR)).fderiv_eq,
      (show (fun q' ↦ K₂ y.1.1 q') =ᶠ[𝓝 p.1.1] fun _ ↦ (0 : ℝ) from
          Eventually.of_forall fun q' ↦ hK₂_supp y.1.1 q' (Or.inl hyR)).fderiv_eq]; simp
  have hev_v : (fun v' ↦ pairLocalObs f₁ f₂ (η.insertPt (p.1.1, v'))) =ᶠ[𝓝 p.1.2]
      fun v' ↦ f₁ (p.1.1, v') + ((1 / 2 : ℝ) * ∑ y ∈ S_η, (K₂ p.1.1 y.1.1 + K₂ y.1.1 p.1.1) +
        (oneBodyObs f₁ η + twoBodyObs f₂ η)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev_p]
      with v' hv'
    dsimp only [id_eq] at hv'; linarith
  have hdf₁v : DifferentiableAt ℝ (fun v' ↦ f₁ (p.1.1, v')) p.1.2 :=
    ((hf₁_diff.differentiable (by norm_num)).comp (by fun_prop)).differentiableAt
  have hhd_v : HasFDerivAt
      (fun v' ↦ f₁ (p.1.1, v') + ((1 / 2 : ℝ) * ∑ y ∈ S_η, (K₂ p.1.1 y.1.1 + K₂ y.1.1 p.1.1) +
        (oneBodyObs f₁ η + twoBodyObs f₂ η)))
      (fderiv ℝ (fun v' ↦ f₁ (p.1.1, v')) p.1.2 + 0) p.1.2 :=
    hdf₁v.hasFDerivAt.add (hasFDerivAt_const _ p.1.2)
  have hforce : microPairForce Φ' ω p.1 = -∑ y ∈ S_η, pairForceKernel Φ' (p.1.1 - y.1.1) := by
    rw [microPairForce_def]; congr 1
    refine tsum_eq_sum (s := S_η) fun y hy ↦ pairForceKernel_eq_zero_of_le hΦ ?_
    rw [mem_finSpatiallyBoundedPts_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    have htri := norm_add_le (y.1.1 - p.1.1) p.1.1
    rw [sub_add_cancel, norm_sub_rev] at htri; linarith [hR]
  have hv_eq : fderiv ℝ (fun v' ↦ pairLocalObs f₁ f₂ (η.insertPt (p.1.1, v'))) p.1.2
        (microPairForce Φ' ω p.1) =
      -∑' y : η.pts, fderiv ℝ (fun v' ↦ f₁ (p.1.1, v')) p.1.2
        (pairForceKernel Φ' (p.1.1 - y.1.1)) := by
    rw [hev_v.fderiv_eq, hhd_v.fderiv,
      add_zero, hforce, map_neg, map_sum]; congr 1; symm
    refine tsum_eq_sum (s := S_η) fun y hy ↦ ?_
    rw [mem_finSpatiallyBoundedPts_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    have htri := norm_add_le (y.1.1 - p.1.1) p.1.1
    rw [sub_add_cancel, norm_sub_rev] at htri
    rw [pairForceKernel_eq_zero_of_le hΦ (by linarith [hR]), map_zero]
  rw [hq_eq, hv_eq]; ring

/-- Evaluation of `microTransportOp` on a `C¹` compactly supported `pairLocalObs f₁ f₂` (with
velocity-independent pair kernel `K₂`) at any spatially locally finite configuration `ω`. -/
theorem microTransportOp_pairLocalObs_of_velIndep {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) {f₁ : Space3 × Space3 → ℝ}
    {K₂ : Space3 → Space3 → ℝ} {R : ℝ} (hR : 0 < R)
    (hf₁_diff : ContDiff ℝ 1 f₁) (hK₂_diff : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ K₂ q.1 q.2))
    (hf₁_supp : ∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0)
    (hK₂_supp : ∀ q₁ q₂, R ≤ ‖q₁‖ ∨ R ≤ ‖q₂‖ → K₂ q₁ q₂ = 0) :
    let f₂ : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦ K₂ (u 0).1 (u 1).1
    microTransportOp Φ' (pairLocalObs f₁ f₂) ω =
      oneBodyObs (fun p ↦ fderiv ℝ (fun q' ↦ f₁ (q', p.2)) p.1 p.2) ω -
      2 * twoBodyObs (fun u ↦ fderiv ℝ (fun v' ↦ f₁ ((u 0).1, v')) (u 0).2
        (pairForceKernel Φ' ((u 0).1 - (u 1).1))) ω +
      twoBodyObs (fun u ↦
        fderiv ℝ (fun q' ↦ K₂ q' (u 1).1) (u 0).1 (u 0).2 +
          fderiv ℝ (fun q' ↦ K₂ (u 1).1 q') (u 0).1 (u 0).2) ω := by
  intro f₂
  let B_R := Metric.ball (0 : Space3) (R + 1)
  have hterm := fun p : ω.pts ↦ microTransportOp_pairLocalObs_term hΦ hω hR hf₁_diff hK₂_diff
    hf₁_supp hK₂_supp p
  have hs_1 : Summable fun p : ω.pts ↦ fderiv ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1 p.1.2 :=
    summable_oneBody_of_bounded Metric.isBounded_ball hω (Λ := B_R)
      (f₁ := fun p : Space3 × Space3 ↦ fderiv ℝ (fun q' ↦ f₁ (q', p.2)) p.1 p.2)
      fun q v hq ↦ by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
      rw [(show (fun q' ↦ f₁ (q', v)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) by
        filter_upwards [(isOpen_lt (continuous_const (y := R)) continuous_norm).mem_nhds
          (show R < ‖q‖ by linarith)] with q' hq' using hf₁_supp q' v hq'.le).fderiv_eq]; simp
  have hs_v : Summable fun u : distinctTuples 2 ω.pts ↦
      fderiv ℝ (fun v' ↦ f₁ ((u.1 0).1, v')) (u.1 0).2
        (pairForceKernel Φ' ((u.1 0).1 - (u.1 1).1)) :=
    summable_twoBody_of_bounded (Λ := Metric.ball (0 : Space3) (R + R₀ + 1))
      Metric.isBounded_ball hω
      (f₂ := fun u : Fin 2 → Space3 × Space3 ↦
        fderiv ℝ (fun v' ↦ f₁ ((u 0).1, v')) (u 0).2 (pairForceKernel Φ' ((u 0).1 - (u 1).1)))
      fun u hu ↦ by
        by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
        · rw [pairForceKernel_eq_zero_of_le hΦ hd, map_zero]
        · have hR0 : R ≤ ‖(u 0).1‖ := by
            rcases hu with h0 | h1
            · rw [Metric.mem_ball, dist_zero_right, not_lt] at h0; linarith [hΦ.1]
            · rw [Metric.mem_ball, dist_zero_right, not_lt] at h1
              have ht := norm_add_le (u 0).1 ((u 1).1 - (u 0).1)
              rw [add_sub_cancel, norm_sub_rev] at ht; linarith
          rw [show (fun v' ↦ f₁ ((u 0).1, v')) = fun _ ↦ (0 : ℝ) from
            funext fun v' ↦ hf₁_supp (u 0).1 v' hR0]; simp
  have hs_K : Summable fun u : distinctTuples 2 ω.pts ↦
      fderiv ℝ (fun q' ↦ K₂ q' (u.1 1).1) (u.1 0).1 (u.1 0).2 +
        fderiv ℝ (fun q' ↦ K₂ (u.1 1).1 q') (u.1 0).1 (u.1 0).2 :=
    summable_twoBody_of_bounded Metric.isBounded_ball hω (Λ := B_R)
      (f₂ := fun u : Fin 2 → Space3 × Space3 ↦
        fderiv ℝ (fun q' ↦ K₂ q' (u 1).1) (u 0).1 (u 0).2 +
          fderiv ℝ (fun q' ↦ K₂ (u 1).1 q') (u 0).1 (u 0).2)
      fun u hu ↦ by
      rcases hu with h0 | h1
      · rw [Metric.mem_ball, dist_zero_right, not_lt] at h0
        have hnhds := (isOpen_lt (continuous_const (y := R)) continuous_norm).mem_nhds
          (show R < ‖(u 0).1‖ by linarith)
        rw [(show (fun q' ↦ K₂ q' (u 1).1) =ᶠ[𝓝 (u 0).1] fun _ ↦ (0 : ℝ) by
            filter_upwards [hnhds] with q' hq' using hK₂_supp q' _ (Or.inl hq'.le)).fderiv_eq,
          (show (fun q' ↦ K₂ (u 1).1 q') =ᶠ[𝓝 (u 0).1] fun _ ↦ (0 : ℝ) by
            filter_upwards [hnhds] with q' hq' using hK₂_supp _ q' (Or.inr hq'.le)).fderiv_eq]; simp
      · rw [Metric.mem_ball, dist_zero_right, not_lt] at h1
        have hR1 : R ≤ ‖(u 1).1‖ := by linarith
        rw [show (fun q' ↦ K₂ q' (u 1).1) = fun _ ↦ (0 : ℝ) from
            funext fun q' ↦ hK₂_supp q' (u 1).1 (Or.inr hR1),
          show (fun q' ↦ K₂ (u 1).1 q') = fun _ ↦ (0 : ℝ) from
            funext fun q' ↦ hK₂_supp (u 1).1 q' (Or.inl hR1)]; simp
  let gv (a b : Space3 × Space3) : ℝ :=
    fderiv ℝ (fun v' ↦ f₁ (a.1, v')) a.2 (pairForceKernel Φ' (a.1 - b.1))
  let gK (a b : Space3 × Space3) : ℝ :=
    fderiv ℝ (fun q' ↦ K₂ q' b.1) a.1 a.2 + fderiv ℝ (fun q' ↦ K₂ b.1 q') a.1 a.2
  have hs_v_row := summable_sigma_erase_row (g := gv) hs_v
  have hs_K_row := summable_sigma_erase_row (g := gK) hs_K
  rw [microTransportOp_def, tsum_congr hterm,
    (hs_1.sub hs_v_row).tsum_add (hs_K_row.mul_left (1 / 2)),
    hs_1.tsum_sub hs_v_row, tsum_mul_left,
    tsum_row_erase_eq_twoBody (g := gv) hs_v, tsum_row_erase_eq_twoBody (g := gK) hs_K,
    oneBodyObs_def]
  dsimp only [gv, gK]
  exact (show ∀ a b c : ℝ, a - 2 * b + (1 / 2 : ℝ) * (2 * c) = a - 2 * b + c from
    fun _ _ _ ↦ by ring) _ _ _

/-- Smeared empirical mass observable `ε³ ∑_{(q, v) ∈ ω} φ(ε q)` at scale `ε`. -/
def smearedMassObs (ε : ℝ) (φ : Space3 → ℝ) (ω : PhaseConfig) : ℝ :=
  pairLocalObs (fun p ↦ ε ^ 3 * φ (ε • p.1)) 0 ω
theorem smearedMassObs_def (ε : ℝ) (φ : Space3 → ℝ) (ω : PhaseConfig) :
    smearedMassObs ε φ ω = pairLocalObs (fun p ↦ ε ^ 3 * φ (ε • p.1)) 0 ω := by
  unfold smearedMassObs; rfl
/-- Smeared empirical momentum observable `ε³ ∑_{(q, v) ∈ ω} φ(ε q) v^β` at scale `ε`. -/
def smearedMomentumObs (ε : ℝ) (φ : Space3 → ℝ) (β : Fin 3) (ω : PhaseConfig) : ℝ :=
  pairLocalObs (fun p ↦ ε ^ 3 * φ (ε • p.1) * p.2 β) 0 ω
theorem smearedMomentumObs_def (ε : ℝ) (φ : Space3 → ℝ) (β : Fin 3) (ω : PhaseConfig) :
    smearedMomentumObs ε φ β ω =
      pairLocalObs (fun p ↦ ε ^ 3 * φ (ε • p.1) * p.2 β) 0 ω := by
  unfold smearedMomentumObs; rfl
/-- Smeared empirical total energy observable at scale `ε`. -/
def smearedEnergyObs (Φ : ℝ → ℝ) (ε : ℝ) (φ : Space3 → ℝ) (ω : PhaseConfig) : ℝ :=
  pairLocalObs (fun p ↦ (1 / 2 : ℝ) * ε ^ 3 * φ (ε • p.1) * ‖p.2‖ ^ 2)
    (fun u ↦ ε ^ 3 * ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) * Φ ‖(u 0).1 - (u 1).1‖) ω
theorem smearedEnergyObs_def (Φ : ℝ → ℝ) (ε : ℝ) (φ : Space3 → ℝ) (ω : PhaseConfig) :
    smearedEnergyObs Φ ε φ ω = pairLocalObs (fun p ↦ (1 / 2 : ℝ) * ε ^ 3 * φ (ε • p.1) *
      ‖p.2‖ ^ 2) (fun u ↦ ε ^ 3 * ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) *
        Φ ‖(u 0).1 - (u 1).1‖) ω := by unfold smearedEnergyObs; rfl
/-- Segment-averaged partial derivative `∫_0^1 ∂_α φ(ε q₂ + s ε (q₁ - q₂)) ds`. -/
def segmentAvgPartial (ε : ℝ) (φ : Space3 → ℝ) (α : Fin 3) (q₁ q₂ : Space3) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ φ (ε • q₂ + (s * ε) • (q₁ - q₂)) (EuclideanSpace.single α 1)
theorem segmentAvgPartial_def (ε : ℝ) (φ : Space3 → ℝ) (α : Fin 3) (q₁ q₂ : Space3) :
    segmentAvgPartial ε φ α q₁ q₂ = ∫ s in (0 : ℝ)..1,
      fderiv ℝ φ (ε • q₂ + (s * ε) • (q₁ - q₂)) (EuclideanSpace.single α 1) := by
  unfold segmentAvgPartial; rfl

private lemma fderiv_apply_eq_sum_single (φ : Space3 → ℝ) (y w : Space3) :
    fderiv ℝ φ y w = ∑ α : Fin 3, fderiv ℝ φ y (EuclideanSpace.single α 1) * w α := by
  conv_lhs => rw [show w = ∑ α : Fin 3, w α • EuclideanSpace.single α (1 : ℝ) by
    ext β; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_const_mul_comp_smul {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (c ε : ℝ) (q v : Space3) :
    fderiv ℝ (fun q' : Space3 ↦ c * φ (ε • q')) q v =
      ε * ∑ α : Fin 3, c * fderiv ℝ φ (ε • q) (EuclideanSpace.single α 1) * v α := by
  have hhd : HasFDerivAt (fun q' : Space3 ↦ c * φ (ε • q'))
      (c • (fderiv ℝ φ (ε • q)).comp (ε • ContinuousLinearMap.id ℝ Space3)) q :=
    (((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
      ((hasFDerivAt_id q).const_smul ε)).const_smul c
  rw [hhd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    fderiv_apply_eq_sum_single φ (ε • q) (ε • v), PiLp.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fderiv_eq_zero_of_zero_outside {φ : Space3 → ℝ} {R_φ : ℝ}
    (hsupp : ∀ x : Space3, R_φ ≤ ‖x‖ → φ x = 0) {y : Space3} (hy : R_φ < ‖y‖) :
    fderiv ℝ φ y = 0 := by
  rw [(show φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      using hsupp z hz.le).fderiv_eq, fderiv_const_apply]

private lemma segmentAvgPartial_eq_zero_of_outside {φ : Space3 → ℝ} {R_φ R₀ ε : ℝ}
    (hε : 0 < ε) (hsupp : ∀ x : Space3, R_φ ≤ ‖x‖ → φ x = 0) (α : Fin 3) {q₁ q₂ : Space3}
    (hdist : ‖q₁ - q₂‖ < R₀) (hout : R_φ / ε + R₀ < ‖q₁‖ ∨ R_φ / ε + R₀ < ‖q₂‖) :
    segmentAvgPartial ε φ α q₁ q₂ = 0 := by
  rw [segmentAvgPartial_def]
  refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at hs
  have hgt : R_φ < ‖ε • q₂ + (s * ε) • (q₁ - q₂)‖ := by
    rcases hout with h1 | h2
    · rw [show ε • q₂ + (s * ε) • (q₁ - q₂) = ε • (q₁ - (1 - s) • (q₁ - q₂)) by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have htri := norm_add_le (q₁ - (1 - s) • (q₁ - q₂)) ((1 - s) • (q₁ - q₂))
      rw [sub_add_cancel] at htri
      have hsm : ‖(1 - s) • (q₁ - q₂)‖ ≤ R₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
        nlinarith [hs.1, norm_nonneg (q₁ - q₂)]
      exact (div_lt_iff₀' hε).mp (by linarith)
    · rw [show ε • q₂ + (s * ε) • (q₁ - q₂) = ε • (q₂ + s • (q₁ - q₂)) by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have htri := norm_add_le (q₂ + s • (q₁ - q₂)) (-(s • (q₁ - q₂)))
      rw [add_neg_cancel_right, norm_neg] at htri
      have hsm : ‖s • (q₁ - q₂)‖ ≤ R₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg (q₁ - q₂)]
      exact (div_lt_iff₀' hε).mp (by linarith)
  rw [fderiv_eq_zero_of_zero_outside hsupp hgt]; simp

private lemma sub_comp_smul_eq_sum_segmentAvgPartial {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (ε : ℝ) (q₁ q₂ : Space3) :
    φ (ε • q₁) - φ (ε • q₂) =
      ε * ∑ α : Fin 3, (q₁ α - q₂ α) * segmentAvgPartial ε φ α q₁ q₂ := by
  let γ : ℝ → Space3 := fun s ↦ ε • q₂ + (s * ε) • (q₁ - q₂)
  have hγc : Continuous γ := by fun_prop
  have hcomp_d : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ φ (γ t))
      (ε * ∑ α : Fin 3, (q₁ α - q₂ α) * fderiv ℝ φ (γ s) (EuclideanSpace.single α 1)) s := by
    intro s _
    have hγd : HasDerivAt γ (ε • (q₁ - q₂)) s :=
      (((hasDerivAt_const s (ε • q₂)).add
        (((hasDerivAt_id s).mul_const ε).smul_const (q₁ - q₂))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hd := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
      hγd
    refine hd.congr_deriv ?_
    rw [fderiv_apply_eq_sum_single, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      simp [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hcont_α : ∀ α : Fin 3, Continuous fun s : ℝ ↦
      (q₁ α - q₂ α) * fderiv ℝ φ (γ s) (EuclideanSpace.single α 1) := fun α ↦
    continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single α (1 : ℝ))).continuous.comp
      ((hφ.continuous_fderiv (by norm_num)).comp hγc))
  have hcont_sum : Continuous fun s : ℝ ↦
      ∑ α : Fin 3, (q₁ α - q₂ α) * fderiv ℝ φ (γ s) (EuclideanSpace.single α 1) := by
    simp_rw [Fin.sum_univ_three]
    exact ((hcont_α 0).add (hcont_α 1)).add (hcont_α 2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_d
    ((continuous_const.mul hcont_sum).intervalIntegrable (μ := volume) 0 1)
  have hγ1 : γ 1 = ε • q₁ := by
    ext α; simp only [γ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, one_mul]
    ring
  have hγ0 : γ 0 = ε • q₂ := by ext α; simp [γ]
  rw [hγ1, hγ0] at hint
  let fα (α : Fin 3) (s : ℝ) : ℝ := (q₁ α - q₂ α) * fderiv ℝ φ (γ s) (EuclideanSpace.single α 1)
  have hi : ∀ α : Fin 3, IntervalIntegrable (fα α) volume 0 1 := fun α ↦
    (hcont_α α).intervalIntegrable (μ := volume) 0 1
  have hint_sum : (∫ s in (0 : ℝ)..1, ∑ α : Fin 3, fα α s) =
      ∑ α : Fin 3, ∫ s in (0 : ℝ)..1, fα α s := by
    simp_rw [Fin.sum_univ_three]
    rw [intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
      intervalIntegral.integral_add (hi 0) (hi 1)]
  rw [← hint, intervalIntegral.integral_const_mul]; congr 1
  refine hint_sum.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
  simp only [fα, intervalIntegral.integral_const_mul, segmentAvgPartial_def, γ]

private lemma exists_radius_zero_outside {φ : Space3 → ℝ} (hφc : HasCompactSupport φ) :
    ∃ R > 0, ∀ x : Space3, R ≤ ‖x‖ → φ x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball (0 : Space3)
  refine ⟨max 1 R₀, by positivity, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem := hR₀ (subset_tsupport φ hne)
  rw [Metric.mem_ball, dist_zero_right] at hmem; linarith [le_max_right (1 : ℝ) R₀]

private lemma oneBodyObs_finset_sum {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    {Λ : Set Space3} (hΛ : IsBounded Λ) {g : Fin 3 → Space3 × Space3 → ℝ}
    (hg : ∀ α q v, q ∉ Λ → g α (q, v) = 0) :
    oneBodyObs (fun p ↦ ∑ α : Fin 3, g α p) ω = ∑ α : Fin 3, oneBodyObs (g α) ω := by
  have hs : ∀ α : Fin 3, Summable fun p : ω.pts ↦ g α p.1 := fun α ↦
    summable_oneBody_of_bounded hΛ hω (hg α)
  simp only [oneBodyObs_def, Fin.sum_univ_three]
  rw [((hs 0).add (hs 1)).tsum_add (hs 2), (hs 0).tsum_add (hs 1)]

private lemma twoBodyObs_finset_sum {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    {Λ : Set Space3} (hΛ : IsBounded Λ) {g : Fin 3 → (Fin 2 → Space3 × Space3) → ℝ}
    (hg : ∀ α u, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ → g α u = 0) :
    twoBodyObs (fun u ↦ ∑ α : Fin 3, g α u) ω = ∑ α : Fin 3, twoBodyObs (g α) ω := by
  have hs : ∀ α : Fin 3, Summable fun u : distinctTuples 2 ω.pts ↦ g α u.1 := fun α ↦
    summable_twoBody_of_bounded hΛ hω (hg α)
  simp only [twoBodyObs_def, Fin.sum_univ_three]
  rw [((hs 0).add (hs 1)).tsum_add (hs 2), (hs 0).tsum_add (hs 1)]; ring

private lemma twoBodyObs_eps_sum {ω : PhaseConfig} (hω : IsSpatiallyLocallyFinite ω)
    {Λ : Set Space3} (hΛ : IsBounded Λ) (ε : ℝ) (F : Fin 3 → (Fin 2 → Space3 × Space3) → ℝ)
    (hF : ∀ α u, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ → F α u = 0) :
    twoBodyObs (fun u ↦ ε * ∑ α : Fin 3, F α u) ω = ε * ∑ α : Fin 3, twoBodyObs (F α) ω := by
  rw [twoBodyObs_def, tsum_mul_left, ← mul_assoc, mul_comm (1 / 2 : ℝ) ε, mul_assoc]
  exact congrArg (ε * ·) (twoBodyObs_finset_sum hω hΛ hF)

private lemma scaled_norm_gt_of_pair {R_φ R₀ ε M : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀)
    (hM : R_φ / ε + R₀ ≤ M) {q₁ q₂ : Space3} (hd : ‖q₁ - q₂‖ < R₀)
    (hq : M ≤ ‖q₁‖ ∨ M ≤ ‖q₂‖) : R_φ < ‖ε • q₁‖ ∧ R_φ < ‖ε • q₂‖ := by
  have hlt : R_φ / ε < ‖q₁‖ ∧ R_φ / ε < ‖q₂‖ := by
    have h1 := norm_add_le q₁ (q₂ - q₁); rw [add_sub_cancel, norm_sub_rev] at h1
    have h2 := norm_add_le (q₁ - q₂) q₂; rw [sub_add_cancel] at h2
    rcases hq with hq1 | hq2 <;> constructor <;> linarith
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  exact ⟨(div_lt_iff₀' hε).mp hlt.1, (div_lt_iff₀' hε).mp hlt.2⟩

/-- **Irving–Kirkwood microscopic mass conservation identity**. -/
theorem irving_kirkwood_mass {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) {ε : ℝ} (hε : 0 < ε)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    -phaseConfigLiouville Φ' (smearedMassObs ε φ) ω =
      ε * oneBodyObs (fun p ↦ ε ^ 3 * ∑ α : Fin 3,
        fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * p.2 α) ω := by
  obtain ⟨R_φ, hR_φ, hsupp_φ⟩ := exists_radius_zero_outside hφc
  have hf₁_d : ContDiff ℝ 1 (fun p : Space3 × Space3 ↦ ε ^ 3 * φ (ε • p.1)) :=
    contDiff_const.mul (hφ.comp (by fun_prop))
  have hf₁_s : ∀ q (_ : Space3), R_φ / ε ≤ ‖q‖ → ε ^ 3 * φ (ε • q) = 0 := fun q _ hq ↦ by
    rw [hsupp_φ _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; exact (div_le_iff₀' hε).mp hq), mul_zero]
  rw [neg_phaseConfigLiouville_apply,
    show smearedMassObs ε φ = pairLocalObs (fun p ↦ ε ^ 3 * φ (ε • p.1)) 0 from
      funext fun _ ↦ rfl,
    show (0 : (Fin 2 → Space3 × Space3) → ℝ) = fun _ ↦ 0 from rfl,
    microTransportOp_pairLocalObs_of_velIndep hΦ hω (div_pos hR_φ hε) hf₁_d
      (K₂ := fun _ _ ↦ 0) contDiff_const hf₁_s (fun _ _ _ ↦ rfl)]
  simp only [fderiv_const_apply, zero_apply, twoBodyObs_def, tsum_zero,
    mul_zero, sub_zero, add_zero, oneBodyObs_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [fderiv_const_mul_comp_smul hφ (ε ^ 3) ε p.1.1 p.1.2]
  simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Irving–Kirkwood microscopic momentum conservation identity**. -/
theorem irving_kirkwood_momentum {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) {ε : ℝ} (hε : 0 < ε)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (β : Fin 3) :
    -phaseConfigLiouville Φ' (smearedMomentumObs ε φ β) ω =
      ε * ∑ α : Fin 3,
        (oneBodyObs (fun p ↦ ε ^ 3 *
            fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (p.2 α * p.2 β)) ω -
          twoBodyObs (fun u ↦ ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 *
            ((u 0).1 α - (u 1).1 α) * pairForceKernel Φ' ((u 0).1 - (u 1).1) β) ω) := by
  obtain ⟨R_φ, hR_φ, hsupp_φ⟩ := exists_radius_zero_outside hφc
  let cβ : Space3 →L[ℝ] ℝ := EuclideanSpace.proj β
  have hf₁_d : ContDiff ℝ 1 (fun p : Space3 × Space3 ↦ ε ^ 3 * φ (ε • p.1) * p.2 β) :=
    (contDiff_const.mul (hφ.comp (by fun_prop))).mul (cβ.contDiff.comp contDiff_snd)
  have hf₁_s : ∀ q v : Space3, R_φ / ε ≤ ‖q‖ → ε ^ 3 * φ (ε • q) * v β = 0 := fun q _ hq ↦ by
    rw [hsupp_φ _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; exact (div_le_iff₀' hε).mp hq),
      mul_zero, zero_mul]
  rw [neg_phaseConfigLiouville_apply,
    show smearedMomentumObs ε φ β =
        pairLocalObs (fun p ↦ ε ^ 3 * φ (ε • p.1) * p.2 β) 0 from funext fun _ ↦ rfl,
    show (0 : (Fin 2 → Space3 × Space3) → ℝ) = fun _ ↦ 0 from rfl,
    microTransportOp_pairLocalObs_of_velIndep hΦ hω (div_pos hR_φ hε) hf₁_d
      (K₂ := fun _ _ ↦ 0) contDiff_const hf₁_s (fun _ _ _ ↦ rfl)]
  simp only [fderiv_const_apply, zero_apply, add_zero]
  have hk0 : twoBodyObs (fun _ ↦ (0 : ℝ)) ω = 0 := by simp [twoBodyObs_def]
  rw [hk0, add_zero]
  let Λ := Metric.ball (0 : Space3) (R_φ / ε + R₀ + 1)
  have h1 : oneBodyObs (fun p ↦ fderiv ℝ (fun q' ↦ ε ^ 3 * φ (ε • q') * p.2 β) p.1 p.2) ω =
      ε * ∑ α : Fin 3, oneBodyObs (fun p ↦ ε ^ 3 *
        fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (p.2 α * p.2 β)) ω := by
    have heq : (fun p : Space3 × Space3 ↦
        fderiv ℝ (fun q' ↦ ε ^ 3 * φ (ε • q') * p.2 β) p.1 p.2) =
        fun p ↦ ε * ∑ α : Fin 3, ε ^ 3 *
          fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (p.2 α * p.2 β) := funext fun p ↦ by
      rw [show (fun q' : Space3 ↦ ε ^ 3 * φ (ε • q') * p.2 β) =
          fun q' ↦ (ε ^ 3 * p.2 β) * φ (ε • q') from funext fun _ ↦ by ring,
        fderiv_const_mul_comp_smul hφ (ε ^ 3 * p.2 β) ε p.1 p.2]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, oneBodyObs_def, tsum_mul_left,
      show (∑' p : ω.pts, ∑ α : Fin 3,
          ε ^ 3 * fderiv ℝ φ (ε • p.1.1) (EuclideanSpace.single α 1) * (p.1.2 α * p.1.2 β)) =
        oneBodyObs (fun p ↦ ∑ α : Fin 3,
          ε ^ 3 * fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (p.2 α * p.2 β)) ω from rfl,
      oneBodyObs_finset_sum hω Metric.isBounded_ball (Λ := Λ)]
    intro α q v hq; rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
    rw [fderiv_eq_zero_of_zero_outside hsupp_φ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact (div_lt_iff₀' hε).mp (by linarith [hΦ.1]))]; simp
  have h2 : 2 * twoBodyObs (fun u ↦ fderiv ℝ (fun v' : Space3 ↦ ε ^ 3 * φ (ε • (u 0).1) * v' β)
        (u 0).2 (pairForceKernel Φ' ((u 0).1 - (u 1).1))) ω =
      ε * ∑ α : Fin 3, twoBodyObs (fun u ↦ ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 *
        ((u 0).1 α - (u 1).1 α) * pairForceKernel Φ' ((u 0).1 - (u 1).1) β) ω := by
    have hfd : (fun u : Fin 2 → Space3 × Space3 ↦
        fderiv ℝ (fun v' : Space3 ↦ ε ^ 3 * φ (ε • (u 0).1) * v' β) (u 0).2
          (pairForceKernel Φ' ((u 0).1 - (u 1).1))) =
        fun u ↦ ε ^ 3 * φ (ε • (u 0).1) * pairForceKernel Φ' ((u 0).1 - (u 1).1) β :=
      funext fun u ↦ congrArg (fun L ↦ L (pairForceKernel Φ' ((u 0).1 - (u 1).1)))
        ((cβ.hasFDerivAt (x := (u 0).2)).const_smul (ε ^ 3 * φ (ε • (u 0).1))).fderiv
    rw [hfd]
    let g₀ : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
      ε ^ 3 * φ (ε • (u 0).1) * pairForceKernel Φ' ((u 0).1 - (u 1).1) β
    have hg₀_s : Summable fun u : distinctTuples 2 ω.pts ↦ g₀ u.1 :=
      summable_twoBody_of_bounded Metric.isBounded_ball hω (Λ := Λ) fun u hu ↦ by
        by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
        · dsimp only [g₀]; rw [pairForceKernel_eq_zero_of_le hΦ hd]; simp
        · have h0 := (scaled_norm_gt_of_pair (R_φ := R_φ) hε hΦ.1 le_rfl (lt_of_not_ge hd)
            (hu.imp
              (fun h ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h; linarith)
              (fun h ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h; linarith))).1
          dsimp only [g₀]; rw [hsupp_φ _ h0.le]; ring
    have hg₀_sw_s : Summable fun u : distinctTuples 2 ω.pts ↦ g₀ (pairTuple (u.1 1) (u.1 0)) :=
      (pairSwapEquiv ω.pts).summable_iff.mpr hg₀_s
    have hanti : 2 * twoBodyObs g₀ ω =
        twoBodyObs (fun u ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
          pairForceKernel Φ' ((u 0).1 - (u 1).1) β) ω := by
      have hsw := twoBodyObs_swap g₀ ω
      have hsum : twoBodyObs g₀ ω + twoBodyObs (fun u ↦ g₀ (pairTuple (u 1) (u 0))) ω =
          twoBodyObs (fun u ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
            pairForceKernel Φ' ((u 0).1 - (u 1).1) β) ω := by
        rw [twoBodyObs_def, twoBodyObs_def, twoBodyObs_def, ← mul_add, ← hg₀_s.tsum_add hg₀_sw_s]
        congr 1; refine tsum_congr fun u ↦ ?_
        dsimp only [g₀]; simp only [pairTuple_zero, pairTuple_one]
        have hk := congrArg (fun w : Space3 ↦ w β) (pairForceKernel_neg Φ' ((u.1 0).1 - (u.1 1).1))
        simp only [neg_sub, PiLp.neg_apply] at hk; rw [hk]; ring
      linarith
    rw [show twoBodyObs (fun u ↦ ε ^ 3 * φ (ε • (u 0).1) *
          pairForceKernel Φ' ((u 0).1 - (u 1).1) β) ω = twoBodyObs g₀ ω from rfl, hanti,
      show (fun u : Fin 2 → Space3 × Space3 ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
          pairForceKernel Φ' ((u 0).1 - (u 1).1) β) = fun u ↦ ε * ∑ α : Fin 3,
            ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 * ((u 0).1 α - (u 1).1 α) *
              pairForceKernel Φ' ((u 0).1 - (u 1).1) β from funext fun u ↦ by
        rw [sub_comp_smul_eq_sum_segmentAvgPartial hφ ε (u 0).1 (u 1).1]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine twoBodyObs_eps_sum hω (Λ := Λ) Metric.isBounded_ball ε _ fun α u hu ↦ ?_
    by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
    · rw [pairForceKernel_eq_zero_of_le hΦ hd]; simp
    · rw [segmentAvgPartial_eq_zero_of_outside hε hsupp_φ α (lt_of_not_ge hd) (hu.imp
        (fun h0 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h0; linarith)
        (fun h1 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h1; linarith))]; ring
  rw [h1, h2, Finset.sum_sub_distrib]; ring

/-- **Irving–Kirkwood microscopic total-energy conservation identity**. -/
theorem irving_kirkwood_energy {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) {ε : ℝ} (hε : 0 < ε)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    -phaseConfigLiouville Φ' (smearedEnergyObs Φ ε φ) ω =
      ε * ∑ α : Fin 3,
        (oneBodyObs (fun p ↦ (1 / 2 : ℝ) * ε ^ 3 *
            fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (‖p.2‖ ^ 2 * p.2 α)) ω +
          twoBodyObs (fun u ↦ ε ^ 3 *
            fderiv ℝ φ (ε • (u 0).1) (EuclideanSpace.single α 1) *
            (u 0).2 α * Φ ‖(u 0).1 - (u 1).1‖) ω -
          (1 / 2 : ℝ) * twoBodyObs (fun u ↦ ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 *
            ((u 0).1 α - (u 1).1 α) *
            ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω) := by
  obtain ⟨R_φ, hR_φ, hsupp_φ⟩ := exists_radius_zero_outside hφc
  let R := R_φ / ε + R₀
  let Λ := Metric.ball (0 : Space3) (R + R₀ + 1)
  let f₁ : Space3 × Space3 → ℝ := fun p ↦ (1 / 2 : ℝ) * ε ^ 3 * φ (ε • p.1) * ‖p.2‖ ^ 2
  let K₂ : Space3 → Space3 → ℝ := fun q₁ q₂ ↦
    ε ^ 3 * ((φ (ε • q₁) + φ (ε • q₂)) / 2) * Φ ‖q₁ - q₂‖
  have hf₁_d : ContDiff ℝ 1 f₁ :=
    (contDiff_const.mul (hφ.comp (by fun_prop))).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hK₂_d : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ K₂ q.1 q.2) :=
    (contDiff_const.mul (((hφ.comp (by fun_prop)).add (hφ.comp (by fun_prop))).div_const 2)).mul
      ((hΦ.2.2.2.2.of_le (by norm_num)).comp (contDiff_fst.sub contDiff_snd))
  have hf₁_s : ∀ q v : Space3, R ≤ ‖q‖ → f₁ (q, v) = 0 := fun q _ hq ↦ by
    dsimp only [f₁]; rw [hsupp_φ _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact (div_le_iff₀' hε).mp (by linarith [hΦ.1]))]; ring
  have hK₂_s : ∀ q₁ q₂ : Space3, R ≤ ‖q₁‖ ∨ R ≤ ‖q₂‖ → K₂ q₁ q₂ = 0 := fun q₁ q₂ hq ↦ by
    dsimp only [K₂]; by_cases hd : R₀ ≤ ‖q₁ - q₂‖
    · rw [(hΦ.2.2.2.1 _ hd).1, mul_zero]
    · have ⟨hq1, hq2⟩ := scaled_norm_gt_of_pair hε hΦ.1 le_rfl (lt_of_not_ge hd) hq
      rw [hsupp_φ _ hq1.le, hsupp_φ _ hq2.le]; ring
  rw [neg_phaseConfigLiouville_apply,
    show smearedEnergyObs Φ ε φ = pairLocalObs f₁ (fun u ↦ K₂ (u 0).1 (u 1).1) from
      funext fun _ ↦ rfl,
    microTransportOp_pairLocalObs_of_velIndep hΦ hω (add_pos (div_pos hR_φ hε) hΦ.1)
      hf₁_d hK₂_d hf₁_s hK₂_s]
  have h1_q : oneBodyObs (fun p ↦ fderiv ℝ (fun q' ↦ f₁ (q', p.2)) p.1 p.2) ω =
      ε * ∑ α : Fin 3, oneBodyObs (fun p ↦ (1 / 2 : ℝ) * ε ^ 3 *
        fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (‖p.2‖ ^ 2 * p.2 α)) ω := by
    have heq : (fun p : Space3 × Space3 ↦ fderiv ℝ (fun q' ↦ f₁ (q', p.2)) p.1 p.2) =
        fun p ↦ ε * ∑ α : Fin 3, (1 / 2 : ℝ) * ε ^ 3 *
          fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (‖p.2‖ ^ 2 * p.2 α) :=
      funext fun p ↦ by
        rw [show (fun q' ↦ f₁ (q', p.2)) =
            fun q' ↦ ((1 / 2 : ℝ) * ε ^ 3 * ‖p.2‖ ^ 2) * φ (ε • q') from
            funext fun _ ↦ by dsimp only [f₁]; ring,
          fderiv_const_mul_comp_smul hφ ((1 / 2 : ℝ) * ε ^ 3 * ‖p.2‖ ^ 2) ε p.1 p.2]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, oneBodyObs_def, tsum_mul_left,
      show (∑' p : ω.pts, ∑ α : Fin 3, (1 / 2 : ℝ) * ε ^ 3 *
          fderiv ℝ φ (ε • p.1.1) (EuclideanSpace.single α 1) * (‖p.1.2‖ ^ 2 * p.1.2 α)) =
        oneBodyObs (fun p ↦ ∑ α : Fin 3, (1 / 2 : ℝ) * ε ^ 3 *
          fderiv ℝ φ (ε • p.1) (EuclideanSpace.single α 1) * (‖p.2‖ ^ 2 * p.2 α)) ω from rfl,
      oneBodyObs_finset_sum hω Metric.isBounded_ball (Λ := Λ)]
    intro α q v hq; rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
    rw [fderiv_eq_zero_of_zero_outside hsupp_φ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact (div_lt_iff₀' hε).mp (by linarith [hΦ.1]))]; simp
  have h1_v_pt : (fun u : Fin 2 → Space3 × Space3 ↦
      fderiv ℝ (fun v' ↦ f₁ ((u 0).1, v')) (u 0).2 (pairForceKernel Φ' ((u 0).1 - (u 1).1))) =
      fun u ↦ ε ^ 3 * φ (ε • (u 0).1) * ⟪(u 0).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ :=
    funext fun u ↦ by
      have hd := ((hasStrictFDerivAt_norm_sq (u 0).2).hasFDerivAt).const_smul
        ((1 / 2 : ℝ) * ε ^ 3 * φ (ε • (u 0).1))
      rw [show (fun v' : Space3 ↦ f₁ ((u 0).1, v')) =
          ((1 / 2 : ℝ) * ε ^ 3 * φ (ε • (u 0).1)) • fun v' : Space3 ↦ ‖v'‖ ^ 2 from
          funext fun _ ↦ by dsimp only [f₁, Pi.smul_apply, smul_eq_mul], hd.fderiv]
      simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hsmul_hd : ∀ q : Space3, HasFDerivAt (fun q' : Space3 ↦ φ (ε • q'))
      ((fderiv ℝ φ (ε • q)).comp (ε • ContinuousLinearMap.id ℝ Space3)) q := fun q ↦
    ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
      ((hasFDerivAt_id q).const_smul ε)
  have h2_q_pt : (fun u : Fin 2 → Space3 × Space3 ↦
      fderiv ℝ (fun q' ↦ K₂ q' (u 1).1) (u 0).1 (u 0).2 +
        fderiv ℝ (fun q' ↦ K₂ (u 1).1 q') (u 0).1 (u 0).2) =
      fun u ↦ ε ^ 3 * fderiv ℝ φ (ε • (u 0).1) (ε • (u 0).2) * Φ ‖(u 0).1 - (u 1).1‖ +
        ε ^ 3 * (φ (ε • (u 0).1) + φ (ε • (u 1).1)) *
          ⟪(u 0).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ := funext fun u ↦ by
    have hpot1 := (hasFDerivAt_radialPairPotential hΦ ((u 0).1 - (u 1).1)).comp (u 0).1
      ((hasFDerivAt_id (u 0).1).sub (hasFDerivAt_const (u 1).1 (u 0).1))
    have hpot2 := (hasFDerivAt_radialPairPotential hΦ ((u 1).1 - (u 0).1)).comp (u 0).1
      ((hasFDerivAt_const (u 1).1 (u 0).1).sub (hasFDerivAt_id (u 0).1))
    have hphi1 : HasFDerivAt (fun q' : Space3 ↦ ε ^ 3 * ((φ (ε • q') + φ (ε • (u 1).1)) / 2))
        (((ε ^ 3 / 2 : ℝ)) •
          ((fderiv ℝ φ (ε • (u 0).1)).comp (ε • ContinuousLinearMap.id ℝ Space3))) (u 0).1 :=
      ((((hsmul_hd (u 0).1).add (hasFDerivAt_const (φ (ε • (u 1).1)) (u 0).1)).const_smul
        (ε ^ 3 / 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp; ring)
        ).congr_fderiv (by ext v; simp [add_zero])
    have hphi2 : HasFDerivAt (fun q' : Space3 ↦ ε ^ 3 * ((φ (ε • (u 1).1) + φ (ε • q')) / 2))
        (((ε ^ 3 / 2 : ℝ)) •
          ((fderiv ℝ φ (ε • (u 0).1)).comp (ε • ContinuousLinearMap.id ℝ Space3))) (u 0).1 :=
      ((((hasFDerivAt_const (φ (ε • (u 1).1)) (u 0).1).add (hsmul_hd (u 0).1)).const_smul
        (ε ^ 3 / 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp; ring)
        ).congr_fderiv (by ext v; simp [zero_add])
    have hp1 := hphi1.mul hpot1; have hp2 := hphi2.mul hpot2
    change HasFDerivAt (fun q' ↦ K₂ q' (u 1).1) _ (u 0).1 at hp1
    change HasFDerivAt (fun q' ↦ K₂ (u 1).1 q') _ (u 0).1 at hp2
    rw [hp1.fderiv, hp2.fderiv]
    have hrev : pairForceKernel Φ' ((u 1).1 - (u 0).1) =
        -pairForceKernel Φ' ((u 0).1 - (u 1).1) := by
      simpa [neg_sub] using pairForceKernel_neg Φ' ((u 0).1 - (u 1).1)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      neg_apply, Function.comp_apply, Pi.sub_apply, id_eq, sub_zero, zero_sub, innerSL_apply_apply,
      hrev, inner_neg_left, inner_neg_right, smul_eq_mul, norm_sub_rev (u 1).1 (u 0).1,
      real_inner_comm (pairForceKernel Φ' ((u 0).1 - (u 1).1)) (u 0).2]; ring
  rw [h1_q, h1_v_pt, h2_q_pt]
  let g_adv : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    ε ^ 3 * fderiv ℝ φ (ε • (u 0).1) (ε • (u 0).2) * Φ ‖(u 0).1 - (u 1).1‖
  let g_f1 : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    ε ^ 3 * φ (ε • (u 0).1) * ⟪(u 0).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ
  let g_f2 : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    ε ^ 3 * (φ (ε • (u 0).1) + φ (ε • (u 1).1)) *
      ⟪(u 0).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ
  let g_diff : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
      ⟪(u 0).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ
  have h_out : ∀ u : Fin 2 → Space3 × Space3, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ →
      R₀ ≤ ‖(u 0).1 - (u 1).1‖ ∨ (R_φ < ‖ε • (u 0).1‖ ∧ R_φ < ‖ε • (u 1).1‖) := fun u hu ↦ by
    by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
    · exact Or.inl hd
    · exact Or.inr (scaled_norm_gt_of_pair (M := R + R₀ + 1) hε hΦ.1
        (by dsimp only [R]; linarith [hΦ.1]) (lt_of_not_ge hd) (hu.imp
          (fun h0 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h0; exact h0)
          (fun h1 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h1; exact h1)))
  have hs_adv : Summable fun u : distinctTuples 2 ω.pts ↦ g_adv u.1 :=
    summable_twoBody_of_bounded Metric.isBounded_ball hω (Λ := Λ) fun u hu ↦ by
      rcases h_out u hu with hd | ⟨h0, _⟩
      · dsimp only [g_adv]; rw [(hΦ.2.2.2.1 _ hd).1, mul_zero]
      · dsimp only [g_adv]; rw [fderiv_eq_zero_of_zero_outside hsupp_φ h0]; simp
  have hs_k : ∀ c : (Fin 2 → Space3 × Space3) → ℝ,
      (∀ u, R₀ ≤ ‖(u 0).1 - (u 1).1‖ ∨ (R_φ < ‖ε • (u 0).1‖ ∧ R_φ < ‖ε • (u 1).1‖) →
        c u * ⟪(u 0).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ = 0) →
      Summable fun u : distinctTuples 2 ω.pts ↦
        c u.1 * ⟪(u.1 0).2, pairForceKernel Φ' ((u.1 0).1 - (u.1 1).1)⟫_ℝ := fun c hc ↦
    summable_twoBody_of_bounded Metric.isBounded_ball hω (Λ := Λ) fun u hu ↦ hc u (h_out u hu)
  have hs_f1 : Summable fun u : distinctTuples 2 ω.pts ↦ g_f1 u.1 :=
    hs_k (fun u ↦ ε ^ 3 * φ (ε • (u 0).1)) fun u hu ↦ by
      rcases hu with hd | ⟨h0, _⟩
      · rw [pairForceKernel_eq_zero_of_le hΦ hd, inner_zero_right, mul_zero]
      · rw [hsupp_φ _ h0.le]; ring
  have hs_f2 : Summable fun u : distinctTuples 2 ω.pts ↦ g_f2 u.1 :=
    hs_k (fun u ↦ ε ^ 3 * (φ (ε • (u 0).1) + φ (ε • (u 1).1))) fun u hu ↦ by
      rcases hu with hd | ⟨h0, h1⟩
      · rw [pairForceKernel_eq_zero_of_le hΦ hd, inner_zero_right, mul_zero]
      · rw [hsupp_φ _ h0.le, hsupp_φ _ h1.le]; ring
  have hs_diff : Summable fun u : distinctTuples 2 ω.pts ↦ g_diff u.1 :=
    hs_k (fun u ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1))) fun u hu ↦ by
      rcases hu with hd | ⟨h0, h1⟩
      · rw [pairForceKernel_eq_zero_of_le hΦ hd, inner_zero_right, mul_zero]
      · rw [hsupp_φ _ h0.le, hsupp_φ _ h1.le]; ring
  have hsplit : twoBodyObs (fun u ↦ g_adv u + g_f2 u) ω - 2 * twoBodyObs g_f1 ω =
      twoBodyObs g_adv ω - twoBodyObs g_diff ω := by
    rw [twoBodyObs_def, twoBodyObs_def, twoBodyObs_def, twoBodyObs_def, hs_adv.tsum_add hs_f2]
    have hc : (∑' u : distinctTuples 2 ω.pts, g_f2 u.1) -
        2 * ∑' u : distinctTuples 2 ω.pts, g_f1 u.1 =
        -∑' u : distinctTuples 2 ω.pts, g_diff u.1 := by
      rw [← hs_f1.tsum_mul_left, ← hs_f2.tsum_sub (hs_f1.mul_left 2), ← tsum_neg]
      exact tsum_congr fun u ↦ by dsimp only [g_f1, g_f2, g_diff]; ring
    linarith
  have hadv_eq : twoBodyObs g_adv ω = ε * ∑ α : Fin 3, twoBodyObs (fun u ↦ ε ^ 3 *
      fderiv ℝ φ (ε • (u 0).1) (EuclideanSpace.single α 1) *
      (u 0).2 α * Φ ‖(u 0).1 - (u 1).1‖) ω := by
    rw [show g_adv = fun u : Fin 2 → Space3 × Space3 ↦ ε * ∑ α : Fin 3, ε ^ 3 *
        fderiv ℝ φ (ε • (u 0).1) (EuclideanSpace.single α 1) *
          (u 0).2 α * Φ ‖(u 0).1 - (u 1).1‖ from
      funext fun u ↦ by
        dsimp only [g_adv]; rw [fderiv_apply_eq_sum_single φ (ε • (u 0).1) (ε • (u 0).2)]
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine twoBodyObs_eps_sum hω (Λ := Λ) Metric.isBounded_ball ε _ fun α u hu ↦ ?_
    rcases h_out u hu with hd | ⟨h0, _⟩
    · rw [(hΦ.2.2.2.1 _ hd).1, mul_zero]
    · rw [fderiv_eq_zero_of_zero_outside hsupp_φ h0]; simp
  have hvir_eq : twoBodyObs g_diff ω = ε * ∑ α : Fin 3, (1 / 2 : ℝ) * twoBodyObs (fun u ↦ ε ^ 3 *
      segmentAvgPartial ε φ α (u 0).1 (u 1).1 * ((u 0).1 α - (u 1).1 α) *
      ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω := by
    have hsw := twoBodyObs_swap g_diff ω
    have hs_sw : Summable fun u : distinctTuples 2 ω.pts ↦ g_diff (pairTuple (u.1 1) (u.1 0)) :=
      (pairSwapEquiv ω.pts).summable_iff.mpr hs_diff
    have hsymm : 2 * twoBodyObs g_diff ω = twoBodyObs (fun u ↦ ε ^ 3 *
        (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
        ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω := by
      have hsum : twoBodyObs g_diff ω + twoBodyObs (fun u ↦ g_diff (pairTuple (u 1) (u 0))) ω =
          twoBodyObs (fun u ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
            ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω := by
        rw [twoBodyObs_def, twoBodyObs_def, twoBodyObs_def, ← mul_add, ← hs_diff.tsum_add hs_sw]
        congr 1; refine tsum_congr fun u ↦ ?_
        dsimp only [g_diff]; simp only [pairTuple_zero, pairTuple_one]
        have hk : pairForceKernel Φ' ((u.1 1).1 - (u.1 0).1) =
            -pairForceKernel Φ' ((u.1 0).1 - (u.1 1).1) := by
          simpa [neg_sub] using pairForceKernel_neg Φ' ((u.1 0).1 - (u.1 1).1)
        rw [hk, inner_neg_right, inner_add_left]; ring
      linarith
    have hrhs : twoBodyObs (fun u ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
        ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω =
        ε * ∑ α : Fin 3, twoBodyObs (fun u ↦ ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 *
          ((u 0).1 α - (u 1).1 α) *
          ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) ω := by
      rw [show (fun u : Fin 2 → Space3 × Space3 ↦ ε ^ 3 * (φ (ε • (u 0).1) - φ (ε • (u 1).1)) *
          ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ) =
          fun u ↦ ε * ∑ α : Fin 3, ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 *
            ((u 0).1 α - (u 1).1 α) *
            ⟪(u 0).2 + (u 1).2, pairForceKernel Φ' ((u 0).1 - (u 1).1)⟫_ℝ from funext fun u ↦ by
        rw [sub_comp_smul_eq_sum_segmentAvgPartial hφ ε (u 0).1 (u 1).1]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine twoBodyObs_eps_sum hω (Λ := Λ) Metric.isBounded_ball ε _ fun α u hu ↦ ?_
      by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
      · rw [pairForceKernel_eq_zero_of_le hΦ hd, inner_zero_right, mul_zero]
      · rw [segmentAvgPartial_eq_zero_of_outside hε hsupp_φ α (lt_of_not_ge hd) (hu.imp
          (fun h0 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h0; linarith [hΦ.1])
          (fun h1 ↦ by rw [Metric.mem_ball, dist_zero_right, not_lt] at h1; linarith [hΦ.1]))]; ring
    rw [← Finset.mul_sum]; linarith
  change _ - 2 * twoBodyObs g_f1 ω + twoBodyObs (fun u ↦ g_adv u + g_f2 u) ω = _
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith [hsplit, hadv_eq, hvir_eq]

end Papers.arxiv_2608_10612
