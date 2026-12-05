module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_05928.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Annulus Bounds, Energy Identity, and Riesz-Potential Lipschitz Regularity

Analytic preliminaries, Tonelli energy identity for $L^{q_1 + 1} \times L^{q_2 + 1}$ solutions,
and local Lipschitz regularity on compact Euclidean annuli for the Herbst-type integral system,
from `arXiv:2607.05928v1` (*Reversed inequality of the Herbst-type and the related Euler–Lagrange
system* by Tiantian Zhou and Yutian Lei), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».ae_ne_zero_euc`,
  `Papers.«arxiv-2607.05928».ae_prod_ne_diag_zero`: full-measure non-degeneracy on `ℝⁿ` and
  `ℝⁿ × ℝⁿ`.
- `Papers.«arxiv-2607.05928».closedAnnulus`, `measurableSet_closedAnnulus`,
  `closedAnnulus_subset_compl_zero`, `exists_pos_bounds_on_closedAnnulus`: compact Euclidean annuli
  and positive continuous-function bounds.
- `Papers.«arxiv-2607.05928».herbstKernel`, `herbstSystem_bochner_eq`,
  `herbstSystem_energy_identity`: Bochner integral representation and Tonelli energy conservation
  `∫ u^{q₁ + 1} = ∫ v^{q₂ + 1}`.
- `Papers.«arxiv-2607.05928».uv_lipschitzOn_closedAnnulus`: local Lipschitz regularity of `v` (or
  `u`) on compact annuli when `u ∈ L^s` with `s > n q₁ / (γ - 1)` (resp. `v ∈ L^s` with
  `s > n q₂ / (γ - 1)`).

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Section 8 (`L1816-2095`, specifically `\eqref{zxc}` at `L1971-1978` and local Lipschitz
    regularity replacing formal singular integration by parts across `L1822-2069`):
    `herbstSystem_bochner_eq`, `herbstSystem_energy_identity`, `uv_lipschitzOn_closedAnnulus`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Analytic preliminaries, `MemLp` integrability, and Tonelli energy identity -/

private lemma nontrivial_euc (n : ℕ) (hn : 1 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    have h1 : ‖(EuclideanSpace.single ⟨0, hn⟩ 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simp [PiLp.norm_single]
    simp [h] at h1⟩⟩

/-- Almost every point in `ℝⁿ` (`1 ≤ n`) is nonzero. -/
lemma ae_ne_zero_euc {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 :=
  have := nontrivial_euc n hn; (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0

/-- Almost every pair `(p.1, p.2) ∈ ℝⁿ × ℝⁿ` (`1 ≤ n`) satisfies `p.1 ≠ 0`, `p.2 ≠ 0`, and
`p.1 ≠ p.2`. -/
lemma ae_prod_ne_diag_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  have := nontrivial_euc n hn
  let E := EuclideanSpace ℝ (Fin n); let D : Set (E × E) := {p | p.1 = p.2}
  have hD0 : (volume.prod volume : Measure (E × E)) D = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    exact (lintegral_congr fun x ↦ by
      have hsub : Prod.mk x ⁻¹' D ⊆ ({x} : Set E) := fun y (hy : x = y) ↦ hy.symm
      exact measure_mono_null hsub (measure_singleton x)).trans lintegral_zero
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_ne_zero_euc hn)).and
    ((Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero_euc hn)).and
      (ae_iff.2 (by simpa [D] using hD0)))

/-- Upper bound `exp s ≤ 2` whenever `s ≤ 1 / 2`. -/
lemma exp_le_two_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) : Real.exp s ≤ 2 := by
  have h1 : 1 / 2 ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (Real.exp_pos s).le)
  rw [Real.exp_neg] at h2
  have h3 : (Real.exp s)⁻¹ * (2 * Real.exp s) = 2 := by field_simp [(Real.exp_pos s).ne']
  linarith

/-- Two-sided and Lipschitz estimates for `exp u` when `|u| ≤ 1 / 2`. -/
lemma exp_bounds_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    1 / 2 ≤ Real.exp u ∧ Real.exp u ≤ 2 ∧ |Real.exp u - 1| ≤ 2 * |u| := by
  have hle : Real.exp u ≤ 2 := exp_le_two_of_le_half (abs_le.1 hu).2
  have hge : 1 / 2 ≤ Real.exp u := by
    have h1 := mul_le_mul_of_nonneg_right
      (exp_le_two_of_le_half (by linarith [(abs_le.1 hu).1] : -u ≤ 1 / 2)) (Real.exp_pos u).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at h1; linarith
  have hbd : ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖deriv Real.exp s‖ ≤ 2 := fun s hs ↦ by
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos s).le]
    exact exp_le_two_of_le_half hs.2
  have hlip := (convex_Icc (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Real.differentiableAt_exp) hbd
    (by norm_num : (0 : ℝ) ∈ Icc (-1 / 2) (1 / 2)) ⟨by linarith [(abs_le.1 hu).1], (abs_le.1 hu).2⟩
  exact ⟨hge, hle, by simpa [Real.exp_zero, Real.norm_eq_abs] using hlip⟩

/-- Mean-value Lipschitz estimate for `r ↦ r ^ α` on `[m, M]` (`0 < m`). -/
lemma abs_rpow_sub_rpow_le_Icc {α m M x y : ℝ} (hm : 0 < m) (hx_lo : m ≤ x)
    (hx_hi : x ≤ M) (hy_lo : m ≤ y) (hy_hi : y ≤ M) :
    |x ^ α - y ^ α| ≤ |α| * max (m ^ (α - 1)) (M ^ (α - 1)) * |x - y| := by
  have hbd : ∀ r ∈ Icc m M,
      ‖deriv (fun u : ℝ ↦ u ^ α) r‖ ≤ |α| * max (m ^ (α - 1)) (M ^ (α - 1)) := fun r hr ↦ by
    have hr_pos : 0 < r := hm.trans_le hr.1
    rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl hr_pos.ne')).deriv, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    rcases le_or_gt (α - 1) 0 with hle | hgt
    · exact (Real.rpow_le_rpow_of_nonpos hm hr.1 hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hr_pos.le hr.2 hgt.le).trans (le_max_right _ _)
  simpa [Real.norm_eq_abs] using (convex_Icc m M).norm_image_sub_le_of_norm_deriv_le
    (fun r (hr : r ∈ Icc m M) ↦ Real.differentiableAt_rpow_const_of_ne α (hm.trans_le hr.1).ne')
    hbd ⟨hy_lo, hy_hi⟩ ⟨hx_lo, hx_hi⟩

/-- Mean-value Lipschitz estimate for `r ↦ r ^ α` on `[m, ∞)` when `α ≤ 1` and `0 < m`. -/
lemma abs_rpow_sub_rpow_le_of_le_one {α m x y : ℝ} (hα : α ≤ 1) (hm : 0 < m)
    (hx : m ≤ x) (hy : m ≤ y) : |x ^ α - y ^ α| ≤ |α| * m ^ (α - 1) * |x - y| := by
  have h := abs_rpow_sub_rpow_le_Icc (α := α) hm hx (le_max_left x y) hy (le_max_right x y)
  rwa [max_eq_left (Real.rpow_le_rpow_of_nonpos hm (hx.trans (le_max_left x y))
    (by linarith))] at h

/-- The closed Euclidean annulus `{x : ℝⁿ | r₁ ≤ ‖x‖ ≤ r₂}`. -/
def closedAnnulus (n : ℕ) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

/-- Definitional unfolding of membership in `closedAnnulus`. -/
lemma closedAnnulus_def (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ closedAnnulus n r₁ r₂) = (r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂) := by rfl

@[simp, grind =]
lemma mem_closedAnnulus {n : ℕ} {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedAnnulus n r₁ r₂ ↔ r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂ := by rfl

private lemma isCompact_closedAnnulus (n : ℕ) (r₁ r₂ : ℝ) : IsCompact (closedAnnulus n r₁ r₂) := by
  rw [show closedAnnulus n r₁ r₂ = closedBall 0 r₂ ∩ {x | r₁ ≤ ‖x‖} by
    ext x; simp [closedAnnulus, mem_closedBall, dist_zero_right, and_comm]]
  exact (isCompact_closedBall 0 r₂).inter_right (isClosed_le continuous_const continuous_norm)

/-- The closed annulus `closedAnnulus n r₁ r₂` is measurable. -/
lemma measurableSet_closedAnnulus (n : ℕ) (r₁ r₂ : ℝ) :
    MeasurableSet (closedAnnulus n r₁ r₂) :=
  (isCompact_closedAnnulus n r₁ r₂).isClosed.measurableSet

/-- Any `closedAnnulus n r₁ r₂` with `0 < r₁` avoids the origin. -/
lemma closedAnnulus_subset_compl_zero {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    closedAnnulus n r₁ r₂ ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := fun x hx h0 ↦ by
  rw [mem_singleton_iff] at h0; subst h0
  linarith [show r₁ ≤ 0 by simpa [closedAnnulus] using hx.1]

/-- Any positive function continuous on `ℝⁿ \ {0}` achieves positive minimum and maximum bounds on
any nonempty compact annulus `closedAnnulus n r₁ r₂` (`0 < r₁ ≤ r₂`). -/
lemma exists_pos_bounds_on_closedAnnulus {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_pos : ∀ x, x ≠ 0 → 0 < f x) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ closedAnnulus n r₁ r₂, m ≤ f x ∧ f x ≤ M := by
  have hne : (closedAnnulus n r₁ r₂).Nonempty := ⟨r₁ • EuclideanSpace.single ⟨0, hn⟩ 1, by
    have hnrm : ‖r₁ • (EuclideanSpace.single ⟨0, hn⟩ 1 : EuclideanSpace ℝ (Fin n))‖ = r₁ := by
      simp [norm_smul, Real.norm_of_nonneg hr₁.le, PiLp.norm_single]
    exact ⟨hnrm.ge, hnrm.le.trans hr₁₂⟩⟩
  have hsub := closedAnnulus_subset_compl_zero (n := n) (r₂ := r₂) hr₁
  obtain ⟨xm, hxm, hmin⟩ :=
    (isCompact_closedAnnulus n r₁ r₂).exists_isMinOn hne (hf_cont.mono hsub)
  obtain ⟨xM, _, hmax⟩ := (isCompact_closedAnnulus n r₁ r₂).exists_isMaxOn hne (hf_cont.mono hsub)
  exact ⟨f xm, f xM, hf_pos xm (hsub hxm), hmin (by assumption), fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- An a.e.-positive function in `L^p(ℝⁿ)` (`0 < p`, `1 ≤ n`) has integrable `p`-th power. -/
lemma integrable_rpow_of_memLp {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_pos : ∀ x, x ≠ 0 → 0 < f x)
    (hf_lp : MemLp f (ENNReal.ofReal p) volume) : Integrable (fun x ↦ f x ^ p) volume := by
  have hint := hf_lp.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  exact hint.congr ((ae_ne_zero_euc hn).mono fun x hx0 ↦ by
    dsimp only; rw [Real.norm_of_nonneg (hf_pos x hx0).le])

/-- The asymmetric Herbst-system integral kernel `‖x - y‖ ^ (γ - n) * ‖y‖ ^ (-γ)`. -/
def herbstKernel {n : ℕ} (γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - y‖ ^ (γ - (n : ℝ)) * ‖y‖ ^ (-γ)

/-- Evaluation lemma for `herbstKernel`. -/
lemma herbstKernel_apply {n : ℕ} (γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    herbstKernel γ x y = ‖x - y‖ ^ (γ - (n : ℝ)) * ‖y‖ ^ (-γ) := by rfl

/-- Joint measurability of `herbstKernel γ` on `ℝⁿ × ℝⁿ`. -/
lemma measurable_herbstKernel {n : ℕ} (γ : ℝ) :
    Measurable (Function.uncurry (herbstKernel (n := n) γ)) :=
  (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).mul
    ((continuous_snd.norm.measurable).pow_const _)

/-- Nonnegativity of `herbstKernel γ x y`. -/
lemma herbstKernel_nonneg {n : ℕ} (γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ herbstKernel γ x y :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Product-measure `AEMeasurable` for `u (f p.1) ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2`
under a quasi-measure-preserving map `f`. -/
lemma herbstProduct_aemeasurable {n : ℕ} {q₁ q₂ γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_qmp : QuasiMeasurePreserving f volume volume)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEMeasurable u volume) (hv : AEMeasurable v volume) :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (u (f p.1) ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2))
      (volume.prod volume) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (((((hu.comp_quasiMeasurePreserving hf_qmp).pow_const q₁).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((hv.pow_const q₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      (measurable_herbstKernel γ).aemeasurable)

/-- Bochner integrability and exact integral identities at every `x ≠ 0` for a positive solution of
the Herbst-type integral system. -/
lemma herbstSystem_bochner_eq {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : AEMeasurable u volume)
    (hv_meas : AEMeasurable v volume) (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) :
    (Integrable (fun y ↦ v y ^ q₂ * herbstKernel γ x y) volume ∧
      u x = ∫ y, v y ^ q₂ * herbstKernel γ x y) ∧
    (Integrable (fun z ↦ u z ^ q₁ * herbstKernel γ z x) volume ∧
      v x = ∫ z, u z ^ q₁ * herbstKernel γ z x) ∧
    (Integrable (fun y ↦ u y ^ q₁ * ‖x - y‖ ^ (γ - (n : ℝ))) volume ∧
      ‖x‖ ^ γ * v x = ∫ y, u y ^ q₁ * ‖x - y‖ ^ (γ - (n : ℝ))) := by
  have := nontrivial_euc n hn
  rcases (isHerbstSystemSolution_def n γ q₁ q₂ u v).1 hsol with ⟨hu_pos, hv_pos, hu_eq, hv_eq⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hae_x := (ae_ne_zero_euc hn).and ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne x)
  have h1_ae : (fun y ↦ ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)))
      =ᵐ[volume] fun y ↦ ENNReal.ofReal (v y ^ q₂ * herbstKernel γ x y) :=
    hae_x.mono fun y _ ↦ congr_arg ENNReal.ofReal (by
      dsimp only [herbstKernel]; rw [show γ - (n : ℝ) = -((n : ℝ) - γ) by ring,
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv, mul_inv])
  have h1_boch := (ofReal_eq_lintegral_ofReal_iff_integrable (hu_pos x hx0).le
    ((hv_meas.pow_const q₂).mul
      (((continuous_const.sub continuous_id).norm.measurable.pow_const _).mul
        (continuous_norm.measurable.pow_const _)).aemeasurable)
    ((ae_ne_zero_euc hn).mono fun y hy0 ↦ mul_nonneg (Real.rpow_nonneg (hv_pos y hy0).le _)
      (herbstKernel_nonneg γ x y))).1 ((hu_eq x hx0).trans (lintegral_congr_ae h1_ae))
  have h2_ae : (fun z ↦ ENNReal.ofReal (u z ^ q₁ / (‖x - z‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)))
      =ᵐ[volume] fun z ↦ ENNReal.ofReal (u z ^ q₁ * herbstKernel γ z x) :=
    hae_x.mono fun z _ ↦ congr_arg ENNReal.ofReal (by
      dsimp only [herbstKernel]; rw [norm_sub_rev x z, show γ - (n : ℝ) = -((n : ℝ) - γ) by ring,
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg hx_pos.le, div_eq_mul_inv, mul_inv])
  have h2_boch := (ofReal_eq_lintegral_ofReal_iff_integrable (hv_pos x hx0).le
    ((hu_meas.pow_const q₁).mul
      (((continuous_id.sub continuous_const).norm.measurable.pow_const _).mul
        measurable_const).aemeasurable)
    ((ae_ne_zero_euc hn).mono fun z hz0 ↦ mul_nonneg (Real.rpow_nonneg (hu_pos z hz0).le _)
      (herbstKernel_nonneg γ z x))).1 ((hv_eq x hx0).trans (lintegral_congr_ae h2_ae))
  have hcancel : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖x‖ ^ γ * (u y ^ q₁ * herbstKernel γ y x) = u y ^ q₁ * ‖x - y‖ ^ (γ - (n : ℝ)) := fun y ↦ by
    have hc : ‖x‖ ^ γ * ‖x‖ ^ (-γ) = 1 := by
      rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
    dsimp only [herbstKernel]; rw [norm_sub_rev y x]
    calc ‖x‖ ^ γ * (u y ^ q₁ * (‖x - y‖ ^ (γ - (n : ℝ)) * ‖x‖ ^ (-γ)))
        = u y ^ q₁ * ‖x - y‖ ^ (γ - (n : ℝ)) * (‖x‖ ^ γ * ‖x‖ ^ (-γ)) := by ring
      _ = u y ^ q₁ * ‖x - y‖ ^ (γ - (n : ℝ)) := by rw [hc, mul_one]
  refine ⟨h1_boch, h2_boch, (h2_boch.1.const_mul (‖x‖ ^ γ)).congr (.of_forall hcancel), ?_⟩
  rw [h2_boch.2, ← integral_const_mul]; exact integral_congr_ae (.of_forall hcancel)

private lemma ofReal_mul_integral_eq_lintegral {n : ℕ} {c val : ℝ} (hc : 0 ≤ c)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : Integrable g volume) (hg_nn : 0 ≤ᵐ[volume] g)
    (hval : val = ∫ y, g y) (hh : (fun y ↦ ENNReal.ofReal (c * g y)) =ᵐ[volume] fun y ↦
      ENNReal.ofReal (h y)) :
    ENNReal.ofReal (c * val) = ∫⁻ y, ENNReal.ofReal (h y) := by
  rw [ENNReal.ofReal_mul hc, hval, ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (lintegral_congr_ae ((ae_of_all _ fun y ↦ (ENNReal.ofReal_mul hc).symm))).trans
    (lintegral_congr_ae hh)

/-- Tonelli energy identity `∫ u^{q₁ + 1} = ∫ v^{q₂ + 1}` and finiteness of the product integral
for positive solutions in `L^{q₁ + 1} × L^{q₂ + 1}`. -/
lemma herbstSystem_energy_identity {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : AEMeasurable u volume)
    (hv_meas : AEMeasurable v volume) (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v)
    (hu_int : Integrable (fun x ↦ u x ^ (q₁ + 1)) volume)
    (hv_int : Integrable (fun y ↦ v y ^ (q₂ + 1)) volume) :
    0 < (∫ x, u x ^ (q₁ + 1)) ∧ (∫ x, u x ^ (q₁ + 1)) = (∫ y, v y ^ (q₂ + 1)) ∧
      (∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (u p.1 ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
        ∂(volume.prod volume)) = ENNReal.ofReal (∫ x, u x ^ (q₁ + 1)) := by
  have := nontrivial_euc n hn
  rcases (isHerbstSystemSolution_def n γ q₁ q₂ u v).1 hsol with ⟨hu_pos, hv_pos, _, _⟩
  have hu_nn : 0 ≤ᵐ[volume] fun x ↦ u x ^ (q₁ + 1) :=
    (ae_ne_zero_euc hn).mono fun x hx0 ↦ Real.rpow_nonneg (hu_pos x hx0).le _
  have hv_nn : 0 ≤ᵐ[volume] fun y ↦ v y ^ (q₂ + 1) :=
    (ae_ne_zero_euc hn).mono fun y hy0 ↦ Real.rpow_nonneg (hv_pos y hy0).le _
  have hI_pos : 0 < ∫ x, u x ^ (q₁ + 1) := by
    rw [integral_pos_iff_support_of_nonneg_ae hu_nn hu_int]
    have hball : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) := by
      rw [measure_congr (sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right
        (measure_singleton 0)))]; exact measure_ball_pos volume 0 zero_lt_one
    exact hball.trans_le (measure_mono fun x hx ↦
      (Real.rpow_pos_of_pos (hu_pos x (by simpa using hx.2)) _).ne')
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (u p.1 ^ q₁ * v p.2 ^ q₂ * herbstKernel γ p.1 p.2)
  have hF_meas : AEMeasurable F (volume.prod volume) :=
    herbstProduct_aemeasurable (QuasiMeasurePreserving.id _) hu_meas hv_meas
  have hprod_u : (∫⁻ p, F p ∂(volume.prod volume)) = ENNReal.ofReal (∫ x, u x ^ (q₁ + 1)) := by
    rw [lintegral_prod F hF_meas, ofReal_integral_eq_lintegral_ofReal hu_int hu_nn]
    refine lintegral_congr_ae ((ae_ne_zero_euc hn).mono fun x hx0 ↦ ?_); dsimp only
    obtain ⟨⟨h1_int, h1_eq⟩, _, _⟩ := herbstSystem_bochner_eq hn hu_meas hv_meas hsol hx0
    rw [Real.rpow_add_one (hu_pos x hx0).ne' q₁]
    exact (ofReal_mul_integral_eq_lintegral
      (h := fun y ↦ u x ^ q₁ * v y ^ q₂ * herbstKernel γ x y)
      (Real.rpow_nonneg (hu_pos x hx0).le q₁) h1_int ((ae_ne_zero_euc hn).mono fun y hy0 ↦
        mul_nonneg (Real.rpow_nonneg (hv_pos y hy0).le _) (herbstKernel_nonneg γ x y))
      h1_eq (.of_forall fun y ↦ congr_arg ENNReal.ofReal (by ring))).symm
  have hprod_v : (∫⁻ p, F p ∂(volume.prod volume)) = ENNReal.ofReal (∫ y, v y ^ (q₂ + 1)) := by
    rw [lintegral_prod_symm F hF_meas, ofReal_integral_eq_lintegral_ofReal hv_int hv_nn]
    refine lintegral_congr_ae ((ae_ne_zero_euc hn).mono fun y hy0 ↦ ?_); dsimp only
    obtain ⟨_, ⟨h2_int, h2_eq⟩, _⟩ := herbstSystem_bochner_eq hn hu_meas hv_meas hsol hy0
    rw [Real.rpow_add_one (hv_pos y hy0).ne' q₂]
    exact (ofReal_mul_integral_eq_lintegral
      (h := fun x ↦ u x ^ q₁ * v y ^ q₂ * herbstKernel γ x y)
      (Real.rpow_nonneg (hv_pos y hy0).le q₂) h2_int ((ae_ne_zero_euc hn).mono fun x hx0 ↦
        mul_nonneg (Real.rpow_nonneg (hu_pos x hx0).le _) (herbstKernel_nonneg γ x y))
      h2_eq (.of_forall fun x ↦ congr_arg ENNReal.ofReal (by ring))).symm
  exact ⟨hI_pos, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hu_nn)
    (integral_nonneg_of_ae hv_nn)).1 (hprod_u.symm.trans hprod_v), hprod_u⟩

/-! ### Part 2: Unified Riesz-potential local Lipschitz regularity on compact annuli -/

private lemma holder_rpow_ball_bound {n : ℕ} (hn : 1 ≤ n) {p p' α R C_g : ℝ}
    (hpq : p.HolderConjugate p') (hC_g : 0 ≤ C_g) (hR : 0 < R) (hα : -(n : ℝ) < p' * α)
    {S : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} (hS_ball : S ⊆ ball x₀ R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEMeasurable g volume)
    (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hg_lp : (∫⁻ y in S, ENNReal.ofReal (g y ^ p)) ≤ ENNReal.ofReal C_g) :
    (∫⁻ y in S, ENNReal.ofReal (g y * ‖x₀ - y‖ ^ α)) ≤
      ENNReal.ofReal (C_g ^ (1 / p) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (R ^ ((n : ℝ) + p' * α) / ((n : ℝ) + p' * α))) ^ (1 / p')) := by
  have hp_pos := hpq.pos; have hp'_pos := hpq.symm.pos
  let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict S
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖x₀ - y‖ ^ α)
  have hf₁ : AEMeasurable f₁ μS := (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas).restrict
  have hf₂ : AEMeasurable f₂ μS := (ENNReal.measurable_ofReal.comp
    ((continuous_const.sub continuous_id).norm.measurable.pow_const α)).aemeasurable
  have hpow1 : (∫⁻ y, f₁ y ^ p ∂μS) ≤ ENNReal.ofReal C_g :=
    (lintegral_congr_ae ((ae_restrict_of_ae hg_nn).mono fun y hy ↦
      ENNReal.ofReal_rpow_of_nonneg hy hp_pos.le)).le.trans hg_lp
  have hs_fin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < p' * α := by
    rwa [finrank_euclideanSpace_fin]
  have hint_ball := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs_fin x₀ (R := R)
  have hval_ball := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs_fin hR.le x₀
  rw [finrank_euclideanSpace_fin] at hval_ball
  let K_ball : ℝ := (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
    (R ^ ((n : ℝ) + p' * α) / ((n : ℝ) + p' * α))
  have hK_nn : 0 ≤ K_ball := by
    have : 0 < (n : ℝ) + p' * α := by linarith
    have : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := measureReal_nonneg
    dsimp only [K_ball]; positivity
  have hpow2 : (∫⁻ y, f₂ y ^ p' ∂μS) ≤ ENNReal.ofReal K_ball := by
    have hae_x : ∀ᵐ y ∂μS, f₂ y ^ p' = ENNReal.ofReal (‖x₀ - y‖ ^ (p' * α)) := by
      have := nontrivial_euc n hn
      filter_upwards [ae_restrict_of_ae
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne x₀)] with y hyx
      have hxy : 0 < ‖x₀ - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)
      dsimp only [f₂]; rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxy α),
        ← Real.rpow_mul hxy.le, mul_comm α p']
    rw [lintegral_congr_ae hae_x]
    refine (lintegral_mono_set hS_ball).trans_eq ?_
    dsimp only [K_ball]; rw [← hval_ball, ofReal_integral_eq_lintegral_ofReal hint_ball
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [lintegral_congr_ae ((ae_restrict_of_ae hg_nn).mono fun y hy ↦ ENNReal.ofReal_mul hy)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μS hpq hf₁ hf₂).trans
    ((mul_le_mul (ENNReal.rpow_le_rpow hpow1 (by positivity))
      (ENNReal.rpow_le_rpow hpow2 (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hC_g (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hK_nn (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_g _)]

private lemma riesz_potential_lipschitz_on_annulus {n : ℕ} (hn : 1 ≤ n) {γ r₁ r₂ p : ℝ}
    (hγ1 : 1 < γ) (hγn : γ < (n : ℝ)) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hp : (n : ℝ) / (γ - 1) < p) {g P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEMeasurable g volume) (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hP_eq : ∀ x ∈ closedAnnulus n r₁ r₂,
      Integrable (fun y ↦ g y * ‖x - y‖ ^ (γ - (n : ℝ))) volume ∧
        P x = ∫ y, g y * ‖x - y‖ ^ (γ - (n : ℝ)))
    (hP_bdd : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ x ∈ closedAnnulus n r₁ r₂, 0 ≤ P x ∧ P x ≤ M_A)
    (hg_lp : (∫⁻ y in closedAnnulus n (r₁ / 2) (5 * r₂), ENNReal.ofReal (g y ^ p)) < ⊤) :
    ∃ L > 0, ∀ x₁ ∈ closedAnnulus n r₁ r₂, ∀ x₂ ∈ closedAnnulus n r₁ r₂,
      |P x₁ - P x₂| ≤ L * ‖x₁ - x₂‖ := by
  have := nontrivial_euc n hn; obtain ⟨M_A, hM_A0, hP_M⟩ := hP_bdd
  have hγ_sub1 : 0 < γ - 1 := sub_pos.2 hγ1; have hn_pos : 0 < (n : ℝ) := by linarith
  have hp1 : 1 < p := ((one_lt_div hγ_sub1).2 (by linarith)).trans hp
  have hp_pos : 0 < p := zero_lt_one.trans hp1; let p' : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate p' := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hp'_pos := hpq.symm.pos
  have hp'_key : p' * ((n : ℝ) - γ + 1) < (n : ℝ) := by
    have h1p : p⁻¹ < (γ - 1) / (n : ℝ) := by
      rw [← one_div, div_lt_div_iff₀ hp_pos hn_pos]; linarith [(div_lt_iff₀ hγ_sub1).1 hp]
    have h1p' : ((n : ℝ) - γ + 1) / (n : ℝ) < p'⁻¹ := by
      have hid : 1 - (γ - 1) / (n : ℝ) = ((n : ℝ) - γ + 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      linarith [hpq.inv_add_inv_eq_one]
    have hmul := mul_lt_mul_of_pos_left h1p' (mul_pos hp'_pos hn_pos)
    field_simp [hp'_pos.ne', hn_pos.ne'] at hmul; linarith
  have hexp1 : -(n : ℝ) < p' * (γ - (n : ℝ)) := by nlinarith [hp'_pos, sub_pos.2 hγn]
  have hexp2 : -(n : ℝ) < p' * (γ - (n : ℝ) - 1) := by linarith
  let A_ext := closedAnnulus n (r₁ / 2) (5 * r₂)
  have hA_ext_meas : MeasurableSet A_ext := (isCompact_closedAnnulus n _ _).isClosed.measurableSet
  let C_g : ℝ := (∫⁻ y in A_ext, ENNReal.ofReal (g y ^ p)).toReal
  have hC_g0 : 0 ≤ C_g := ENNReal.toReal_nonneg
  have hg_le_Cg : (∫⁻ y in A_ext, ENNReal.ofReal (g y ^ p)) ≤ ENNReal.ofReal C_g :=
    (ENNReal.ofReal_toReal hg_lp.ne).ge
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let θ : ℝ := (n : ℝ) / p' - ((n : ℝ) - γ)
  have hθ_gt1 : 1 < θ := by dsimp only [θ]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hp'_pos]; linarith
  let K₃ : ℝ := (n : ℝ) * V₁ *
    ((3 : ℝ) ^ ((n : ℝ) + p' * (γ - (n : ℝ))) / ((n : ℝ) + p' * (γ - (n : ℝ))))
  let c_near : ℝ := 2 * C_g ^ (1 / p) * K₃ ^ (1 / p') * (r₁ / 8) ^ (θ - 1)
  let C_mvt : ℝ := ((n : ℝ) - γ) * (1 / 2 : ℝ) ^ (γ - (n : ℝ) - 1)
  let K_mid : ℝ := (n : ℝ) * V₁ *
    ((6 * r₂ + 1) ^ ((n : ℝ) + p' * (γ - (n : ℝ) - 1)) / ((n : ℝ) + p' * (γ - (n : ℝ) - 1)))
  let c_mid : ℝ := C_mvt * C_g ^ (1 / p) * K_mid ^ (1 / p')
  let c_far : ℝ := C_mvt * (2 / r₁) * M_A; let c_large : ℝ := 16 * M_A / r₁
  let L : ℝ := c_near + c_mid + c_far + c_large + 1
  have hV₁_nn : 0 ≤ V₁ := measureReal_nonneg; have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hK₃_nn : 0 ≤ K₃ := by
    have : 0 < (n : ℝ) + p' * (γ - (n : ℝ)) := by linarith
    dsimp only [K₃]; positivity
  have hC_mvt_nn : 0 ≤ C_mvt := by have := sub_pos.2 hγn; dsimp only [C_mvt]; positivity
  have hc_near_nn : 0 ≤ c_near := by dsimp only [c_near]; positivity
  have hc_mid_nn : 0 ≤ c_mid := by
    have : 0 < (n : ℝ) + p' * (γ - (n : ℝ) - 1) := by linarith
    dsimp only [c_mid, K_mid]; positivity
  have hc_far_nn : 0 ≤ c_far := by dsimp only [c_far]; positivity
  have hc_large_nn : 0 ≤ c_large := by dsimp only [c_large]; positivity
  refine ⟨L, by dsimp only [L]; positivity, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  let δ := ‖x₁ - x₂‖
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with hδ0 | hδ_pos
  · have heq : x₁ = x₂ := sub_eq_zero.1 (norm_eq_zero.1 hδ0.symm); subst heq; simp
  rcases le_or_gt (r₁ / 8) δ with hδ_big | hδ_small
  · have habs : |P x₁ - P x₂| ≤ 2 * M_A := by
      rw [abs_le]; constructor <;> linarith [hP_M x₁ hx₁, hP_M x₂ hx₂]
    have hle : 2 * M_A ≤ c_large * δ := by
      have hm := mul_le_mul_of_nonneg_left hδ_big hc_large_nn
      have hs : c_large * (r₁ / 8) = 2 * M_A := by dsimp only [c_large]; field_simp [hr₁.ne']; ring
      linarith
    exact habs.trans (hle.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [L]; linarith) hδ_pos.le))
  · obtain ⟨hint1, hval1⟩ := hP_eq x₁ hx₁; obtain ⟨hint2, hval2⟩ := hP_eq x₂ hx₂
    let D : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ g y * |‖x₁ - y‖ ^ (γ - (n : ℝ)) - ‖x₂ - y‖ ^ (γ - (n : ℝ))|
    have hD_meas : AEStronglyMeasurable D volume :=
      (hg_meas.mul (continuous_abs.measurable.comp
        (((continuous_const.sub continuous_id).norm.measurable.pow_const _).sub
          ((continuous_const.sub continuous_id).norm.measurable.pow_const _))).aemeasurable
        ).aestronglyMeasurable
    have hD_int : Integrable D volume := (hint1.norm.add hint2.norm).mono' hD_meas
      (hg_nn.mono fun y hy ↦ by
        simp only [D, Pi.add_apply, Real.norm_of_nonneg (mul_nonneg hy (abs_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _))]
        exact (mul_le_mul_of_nonneg_left (abs_sub _ _) hy).trans_eq (by
          rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_add]))
    have hdiff_le : |P x₁ - P x₂| ≤ ∫ y, D y := by
      rw [hval1, hval2, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint1.sub hint2).norm
        hD_int (hg_nn.mono fun y hy ↦ by
          dsimp only [D]; rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hy]))
    have hD_nn : 0 ≤ᵐ[volume] D := hg_nn.mono fun y hy ↦ mul_nonneg hy (abs_nonneg _)
    let B₁ := ball x₁ (2 * δ); let B₂ := A_ext \ B₁; let B₃ := A_extᶜ
    have hB₁_ext : B₁ ⊆ A_ext := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
      have h1 : ‖x₁‖ ≤ ‖x₁ - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x₁ - y) y
      have h2 : ‖y‖ ≤ ‖x₁‖ + ‖x₁ - y‖ := by simpa [sub_sub_cancel] using norm_sub_le x₁ (x₁ - y)
      exact ⟨by linarith [hx₁.1], by linarith [hx₁.2, hr₁₂]⟩
    have hB₁_x₂ : B₁ ⊆ ball x₂ (3 * δ) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy ⊢
      have htri := norm_add_le (x₂ - x₁) (x₁ - y)
      rw [sub_add_sub_cancel, norm_sub_rev x₂ x₁] at htri; linarith
    have hreg1 : (∫⁻ y in B₁, ENNReal.ofReal (D y)) ≤ ENNReal.ofReal (c_near * δ) := by
      have h1a := holder_rpow_ball_bound hn hpq hC_g0 (by positivity : 0 < 3 * δ) hexp1
        (ball_subset_ball (by linarith : 2 * δ ≤ 3 * δ)) hg_meas hg_nn
        ((lintegral_mono_set hB₁_ext).trans hg_le_Cg)
      have h1b := holder_rpow_ball_bound hn hpq hC_g0 (by positivity : 0 < 3 * δ) hexp1
        hB₁_x₂ hg_meas hg_nn ((lintegral_mono_set hB₁_ext).trans hg_le_Cg)
      have hm1 : AEMeasurable
          (fun y ↦ ENNReal.ofReal (g y * ‖x₁ - y‖ ^ (γ - (n : ℝ)))) (volume.restrict B₁) :=
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (hg_meas.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
            _).aemeasurable)).restrict
      have hle_sum : (∫⁻ y in B₁, ENNReal.ofReal (D y)) ≤
          (∫⁻ y in B₁, ENNReal.ofReal (g y * ‖x₁ - y‖ ^ (γ - (n : ℝ)))) +
          (∫⁻ y in B₁, ENNReal.ofReal (g y * ‖x₂ - y‖ ^ (γ - (n : ℝ)))) := by
        rw [← lintegral_add_left' hm1]
        refine lintegral_mono_ae ((ae_restrict_of_ae hg_nn).mono fun y hy ↦ ?_)
        rw [← ENNReal.ofReal_add (mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _))
          (mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _))]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (abs_sub _ _) hy).trans_eq ?_)
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_add]
      have hscale : ((n : ℝ) * V₁ * ((3 * δ) ^ ((n : ℝ) + p' * (γ - (n : ℝ))) /
            ((n : ℝ) + p' * (γ - (n : ℝ))))) ^ (1 / p') = K₃ ^ (1 / p') * δ ^ θ := by
        have hrew : (n : ℝ) * V₁ * ((3 * δ) ^ ((n : ℝ) + p' * (γ - (n : ℝ))) /
            ((n : ℝ) + p' * (γ - (n : ℝ)))) = K₃ * δ ^ ((n : ℝ) + p' * (γ - (n : ℝ))) := by
          dsimp only [K₃]; rw [Real.mul_rpow (by positivity) hδ_pos.le]; ring
        have hexp_θ : ((n : ℝ) + p' * (γ - (n : ℝ))) * (1 / p') = θ := by
          dsimp only [θ]; field_simp [hp'_pos.ne']; ring
        rw [hrew, Real.mul_rpow hK₃_nn (Real.rpow_nonneg hδ_pos.le _),
          ← Real.rpow_mul hδ_pos.le, hexp_θ]
      have hδ_pow : δ ^ θ ≤ (r₁ / 8) ^ (θ - 1) * δ := by
        conv_lhs => rw [show θ = (θ - 1) + 1 by ring]
        rw [Real.rpow_add hδ_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hδ_pos.le hδ_small.le (by linarith)) hδ_pos.le
      have hterm_le : C_g ^ (1 / p) * ((n : ℝ) * V₁ * ((3 * δ) ^ ((n : ℝ) + p' * (γ - (n : ℝ))) /
            ((n : ℝ) + p' * (γ - (n : ℝ))))) ^ (1 / p') ≤ (c_near / 2) * δ := by
        rw [hscale]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_pow
          (Real.rpow_nonneg hK₃_nn _)) (Real.rpow_nonneg hC_g0 _)).trans_eq
          (by dsimp only [c_near]; ring)
      refine (hle_sum.trans (add_le_add (h1a.trans (ENNReal.ofReal_le_ofReal hterm_le))
        (h1b.trans (ENNReal.ofReal_le_ofReal hterm_le)))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hmvt_diff : ∀ {y : EuclideanSpace ℝ (Fin n)}, 2 * δ ≤ ‖x₁ - y‖ →
        |‖x₁ - y‖ ^ (γ - (n : ℝ)) - ‖x₂ - y‖ ^ (γ - (n : ℝ))| ≤
          C_mvt * δ * ‖x₁ - y‖ ^ (γ - (n : ℝ) - 1) := fun {y} hy_far ↦ by
      have hx1y_pos : 0 < ‖x₁ - y‖ := by linarith
      have htri := norm_add_le (x₁ - x₂) (x₂ - y); rw [sub_add_sub_cancel] at htri
      have hmvt := abs_rpow_sub_rpow_le_of_le_one (α := γ - (n : ℝ)) (m := ‖x₁ - y‖ / 2)
        (by linarith) (half_pos hx1y_pos) (by linarith : ‖x₁ - y‖ / 2 ≤ ‖x₁ - y‖)
        (by linarith : ‖x₁ - y‖ / 2 ≤ ‖x₂ - y‖)
      have habs_α : |γ - (n : ℝ)| = (n : ℝ) - γ := by rw [abs_of_neg (by linarith)]; ring
      have hdist : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ δ := (abs_norm_sub_norm_le (x₁ - y) (x₂ - y)).trans_eq
        (congr_arg norm (show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel))
      rw [habs_α, show ‖x₁ - y‖ / 2 = (1 / 2 : ℝ) * ‖x₁ - y‖ by ring,
        Real.mul_rpow (by positivity) hx1y_pos.le] at hmvt
      exact (hmvt.trans (mul_le_mul_of_nonneg_left hdist (by
        have := sub_pos.2 hγn; positivity))).trans_eq (by dsimp only [C_mvt]; ring)
    have hreg2 : (∫⁻ y in B₂, ENNReal.ofReal (D y)) ≤ ENNReal.ofReal (c_mid * δ) := by
      have hB₂_meas : MeasurableSet B₂ := hA_ext_meas.diff measurableSet_ball
      have hB₂_ball : B₂ ⊆ ball x₁ (6 * r₂ + 1) := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith [norm_sub_le x₁ y, hx₁.2, hy.1.2]
      have hhold := holder_rpow_ball_bound hn hpq hC_g0 (by positivity : 0 < 6 * r₂ + 1) hexp2
        hB₂_ball hg_meas hg_nn ((lintegral_mono_set Set.sdiff_subset).trans hg_le_Cg)
      have hstep : (∫⁻ y in B₂, ENNReal.ofReal (D y)) ≤ ENNReal.ofReal (C_mvt * δ) *
          ∫⁻ y in B₂, ENNReal.ofReal (g y * ‖x₁ - y‖ ^ (γ - (n : ℝ) - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hB₂_meas, ae_restrict_of_ae hg_nn] with y hyB₂ hy
        have hy_far : 2 * δ ≤ ‖x₁ - y‖ := by
          have hnot : ¬ dist y x₁ < 2 * δ := hyB₂.2
          rw [dist_eq_norm, norm_sub_rev] at hnot; linarith
        rw [← ENNReal.ofReal_mul (mul_nonneg hC_mvt_nn hδ_pos.le)]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hmvt_diff hy_far) hy
          ).trans_eq (by ring))
      refine (hstep.trans (mul_le_mul_of_nonneg_left hhold (by positivity))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hC_mvt_nn hδ_pos.le)]; congr 1; dsimp only [c_mid]; ring
    have hreg3 : (∫⁻ y in B₃, ENNReal.ofReal (D y)) ≤ ENNReal.ofReal (c_far * δ) := by
      have hB₃_meas : MeasurableSet B₃ := hA_ext_meas.compl
      have hstep : (∫⁻ y in B₃, ENNReal.ofReal (D y)) ≤ ENNReal.ofReal (C_mvt * (2 / r₁) * δ) *
          ∫⁻ y in B₃, ENNReal.ofReal (g y * ‖x₁ - y‖ ^ (γ - (n : ℝ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hB₃_meas, ae_restrict_of_ae hg_nn] with y hyB₃ hy
        have hx1y_lo : r₁ / 2 ≤ ‖x₁ - y‖ := by
          by_cases hy_sm : ‖y‖ < r₁ / 2
          · have h1 : ‖x₁‖ ≤ ‖x₁ - y‖ + ‖y‖ := by
              simpa [sub_add_cancel] using norm_add_le (x₁ - y) y
            linarith [hx₁.1]
          · push Not at hy_sm
            have hy_lg : 5 * r₂ < ‖y‖ := by by_contra hle; push Not at hle; exact hyB₃ ⟨hy_sm, hle⟩
            have h2 : ‖y‖ ≤ ‖x₁‖ + ‖x₁ - y‖ := by
              simpa [sub_sub_cancel] using norm_sub_le x₁ (x₁ - y)
            linarith [hx₁.2, hr₁₂]
        have hx1y_pos : 0 < ‖x₁ - y‖ := by linarith
        have hinv : ‖x₁ - y‖ ^ (-1 : ℝ) ≤ 2 / r₁ := by
          rw [Real.rpow_neg_one, inv_le_comm₀ hx1y_pos (by positivity), inv_div]; exact hx1y_lo
        have hpow_step : ‖x₁ - y‖ ^ (γ - (n : ℝ) - 1) ≤ (2 / r₁) * ‖x₁ - y‖ ^ (γ - (n : ℝ)) := by
          rw [show γ - (n : ℝ) - 1 = (-1 : ℝ) + (γ - (n : ℝ)) by ring, Real.rpow_add hx1y_pos]
          exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hx1y_pos.le _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((hmvt_diff (by linarith)).trans
          (mul_le_mul_of_nonneg_left hpow_step (by positivity))) hy).trans_eq (by ring))
      calc (∫⁻ y in B₃, ENNReal.ofReal (D y))
          ≤ ENNReal.ofReal (C_mvt * (2 / r₁) * δ) *
              ∫⁻ y, ENNReal.ofReal (g y * ‖x₁ - y‖ ^ (γ - (n : ℝ))) :=
            hstep.trans (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) (by positivity))
        _ = ENNReal.ofReal (C_mvt * (2 / r₁) * δ) * ENNReal.ofReal (P x₁) := by
            rw [hval1, ofReal_integral_eq_lintegral_ofReal hint1
              (hg_nn.mono fun y hy ↦ mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _))]
        _ ≤ ENNReal.ofReal (C_mvt * (2 / r₁) * δ) * ENNReal.ofReal M_A :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hP_M x₁ hx₁).2) (by positivity)
        _ = ENNReal.ofReal (c_far * δ) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [c_far]; ring
    have hsplit : (∫⁻ y, ENNReal.ofReal (D y)) ≤ (∫⁻ y in B₁, ENNReal.ofReal (D y)) +
        (∫⁻ y in B₂, ENNReal.ofReal (D y)) + (∫⁻ y in B₃, ENNReal.ofReal (D y)) := by
      have hu : B₁ ∪ B₂ ∪ B₃ = Set.univ := by
        rw [union_sdiff_self, union_eq_self_of_subset_left hB₁_ext, union_compl_self]
      calc (∫⁻ y, ENNReal.ofReal (D y)) = ∫⁻ y in B₁ ∪ B₂ ∪ B₃, ENNReal.ofReal (D y) := by
            rw [hu, Measure.restrict_univ]
        _ ≤ (∫⁻ y in B₁ ∪ B₂, _) + (∫⁻ y in B₃, _) := lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in B₁, _) + (∫⁻ y in B₂, _) + (∫⁻ y in B₃, _) := by
            gcongr; exact lintegral_union_le _ _ _
    have htot : ENNReal.ofReal (∫ y, D y) ≤ ENNReal.ofReal ((c_near + c_mid + c_far) * δ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hD_int hD_nn]
      refine (hsplit.trans (add_le_add (add_le_add hreg1 hreg2) hreg3)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact hdiff_le.trans (((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htot).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) hδ_pos.le))

/-- Local Lipschitz regularity on compact Euclidean annuli `closedAnnulus n r₁ r₂` (`0 < r₁ ≤ r₂`)
for positive continuous solutions `(u, v)` of the Herbst-type integral system when either
`u ∈ L^s` with `s > n q₁ / (γ - 1)` (yielding Lipschitz regularity of `v`) or
`v ∈ L^s` with `s > n q₂ / (γ - 1)` (yielding Lipschitz regularity of `u`). -/
lemma uv_lipschitzOn_closedAnnulus {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ s r₁ r₂ : ℝ}
    (hγ1 : 1 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂) (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hv_cont : ContinuousOn v {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v) :
    ((n : ℝ) * q₁ / (γ - 1) < s → MemLp u (ENNReal.ofReal s) volume →
      ∃ L > 0, ∀ x₁ ∈ closedAnnulus n r₁ r₂, ∀ x₂ ∈ closedAnnulus n r₁ r₂,
        |v x₁ - v x₂| ≤ L * ‖x₁ - x₂‖) ∧
    ((n : ℝ) * q₂ / (γ - 1) < s → MemLp v (ENNReal.ofReal s) volume →
      ∃ L > 0, ∀ x₁ ∈ closedAnnulus n r₁ r₂, ∀ x₂ ∈ closedAnnulus n r₁ r₂,
        |u x₁ - u x₂| ≤ L * ‖x₁ - x₂‖) := by
  rcases (isHerbstSystemSolution_def n γ q₁ q₂ u v).1 hsol with ⟨hu_pos, hv_pos, _, _⟩
  have hu_meas := ((MemLocLpTop.of_continuousOn hu_cont).aestronglyMeasurable_compl_zero
    hn).aemeasurable
  have hv_meas := ((MemLocLpTop.of_continuousOn hv_cont).aestronglyMeasurable_compl_zero
    hn).aemeasurable
  have hγ_sub1 : 0 < γ - 1 := sub_pos.2 hγ1; refine ⟨fun hs hu_s ↦ ?_, fun hs hv_s ↦ ?_⟩
  · have hu_s_int := integrable_rpow_of_memLp hn
      ((div_pos (mul_pos (by linarith) hq₁0) hγ_sub1).trans hs) hu_pos hu_s
    let P : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ γ * v x; let p : ℝ := s / q₁
    have hp : (n : ℝ) / (γ - 1) < p := by
      dsimp only [p]; rw [div_lt_div_iff₀ hγ_sub1 hq₁0]; linarith [(div_lt_iff₀ hγ_sub1).1 hs]
    obtain ⟨m_P, M_P, hm_P0, hm_P_le, hP_bd⟩ := exists_pos_bounds_on_closedAnnulus hn hr₁ hr₁₂
      ((continuous_norm.continuousOn.rpow_const fun x hx ↦ Or.inl (norm_ne_zero_iff.2 hx)).mul
        hv_cont) (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) γ) (hv_pos x hx))
    have hg_lp : (∫⁻ y in closedAnnulus n (r₁ / 2) (5 * r₂),
        ENNReal.ofReal ((u y ^ q₁) ^ p)) < ⊤ := by
      have hae : ∀ᵐ y ∂volume, ENNReal.ofReal ((u y ^ q₁) ^ p) = ENNReal.ofReal (u y ^ s) :=
        (ae_ne_zero_euc hn).mono fun y hy0 ↦ by
          dsimp only [p]; rw [← Real.rpow_mul (hu_pos y hy0).le, mul_div_cancel₀ _ hq₁0.ne']
      refine (setLIntegral_le_lintegral _ _).trans_lt ?_
      rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hu_s_int
        ((ae_ne_zero_euc hn).mono fun y hy0 ↦ Real.rpow_nonneg (hu_pos y hy0).le s)]
      exact ENNReal.ofReal_lt_top
    obtain ⟨L_P, hL_P0, hP_lip⟩ := riesz_potential_lipschitz_on_annulus hn hγ1 hγn hr₁ hr₁₂ hp
      (hu_meas.pow_const q₁)
      ((ae_ne_zero_euc hn).mono fun y hy0 ↦ Real.rpow_nonneg (hu_pos y hy0).le q₁)
      (fun x hx ↦ (herbstSystem_bochner_eq hn hu_meas hv_meas hsol
        (closedAnnulus_subset_compl_zero hr₁ hx)).2.2)
      ⟨M_P, (hm_P0.trans_le hm_P_le).le, fun x hx ↦ ⟨(mul_pos (Real.rpow_pos_of_pos
        (norm_pos_iff.2 (closedAnnulus_subset_compl_zero hr₁ hx)) γ)
        (hv_pos x (closedAnnulus_subset_compl_zero hr₁ hx))).le, (hP_bd x hx).2⟩⟩ hg_lp
    let L_w : ℝ := γ * r₁ ^ (-γ - 1)
    have hL_w_nn : 0 ≤ L_w := by dsimp only [L_w]; positivity
    refine ⟨r₁ ^ (-γ) * L_P + L_w * M_P + 1, by
      have : 0 ≤ M_P := (hm_P0.trans_le hm_P_le).le; positivity, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hv_eq : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 → v x = ‖x‖ ^ (-γ) * P x := fun {x} hx ↦ by
      dsimp only [P]; rw [← mul_assoc, ← Real.rpow_add (norm_pos_iff.2 hx),
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hw_lip : |‖x₁‖ ^ (-γ) - ‖x₂‖ ^ (-γ)| ≤ L_w * ‖x₁ - x₂‖ := by
      have hmvt := abs_rpow_sub_rpow_le_of_le_one (α := -γ) (by linarith) hr₁ hx₁.1 hx₂.1
      rw [abs_of_neg (by linarith : -γ < 0), neg_neg] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x₁ x₂) hL_w_nn)
    rw [hv_eq (closedAnnulus_subset_compl_zero hr₁ hx₁),
      hv_eq (closedAnnulus_subset_compl_zero hr₁ hx₂)]
    calc |‖x₁‖ ^ (-γ) * P x₁ - ‖x₂‖ ^ (-γ) * P x₂|
        = |‖x₁‖ ^ (-γ) * (P x₁ - P x₂) + (‖x₁‖ ^ (-γ) - ‖x₂‖ ^ (-γ)) * P x₂| := by ring_nf
      _ ≤ ‖x₁‖ ^ (-γ) * |P x₁ - P x₂| + |‖x₁‖ ^ (-γ) - ‖x₂‖ ^ (-γ)| * P x₂ :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x₁) _), abs_of_nonneg (mul_pos
              (Real.rpow_pos_of_pos (norm_pos_iff.2 (closedAnnulus_subset_compl_zero hr₁ hx₂)) γ)
              (hv_pos x₂ (closedAnnulus_subset_compl_zero hr₁ hx₂))).le])
      _ ≤ r₁ ^ (-γ) * (L_P * ‖x₁ - x₂‖) + (L_w * ‖x₁ - x₂‖) * M_P := add_le_add
          (mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ hx₁.1 (by linarith))
            (hP_lip x₁ hx₁ x₂ hx₂) (abs_nonneg _) (by positivity))
          (mul_le_mul hw_lip (hP_bd x₂ hx₂).2 (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2
            (closedAnnulus_subset_compl_zero hr₁ hx₂)) γ) (hv_pos x₂
            (closedAnnulus_subset_compl_zero hr₁ hx₂))).le (mul_nonneg hL_w_nn (norm_nonneg _)))
      _ ≤ (r₁ ^ (-γ) * L_P + L_w * M_P + 1) * ‖x₁ - x₂‖ := by nlinarith [norm_nonneg (x₁ - x₂)]
  · have hs_pos : 0 < s := (div_pos (mul_pos (by linarith) hq₂0) hγ_sub1).trans hs
    have hv_s_int := integrable_rpow_of_memLp hn hs_pos hv_pos hv_s
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v y ^ q₂ * ‖y‖ ^ (-γ); let p : ℝ := s / q₂
    have hp : (n : ℝ) / (γ - 1) < p := by
      dsimp only [p]; rw [div_lt_div_iff₀ hγ_sub1 hq₂0]; linarith [(div_lt_iff₀ hγ_sub1).1 hs]
    obtain ⟨m_u, M_u, hm_u0, hm_le_M, hu_bd⟩ :=
      exists_pos_bounds_on_closedAnnulus hn hr₁ hr₁₂ hu_cont hu_pos
    have hg_lp : (∫⁻ y in closedAnnulus n (r₁ / 2) (5 * r₂), ENNReal.ofReal (g y ^ p)) < ⊤ := by
      let c_w : ℝ := ((r₁ / 2) ^ (-γ)) ^ p
      have h1 : (∫⁻ y in closedAnnulus n (r₁ / 2) (5 * r₂), ENNReal.ofReal (g y ^ p)) ≤
          ∫⁻ y in closedAnnulus n (r₁ / 2) (5 * r₂), ENNReal.ofReal (c_w * v y ^ s) := by
        refine setLIntegral_mono' (isCompact_closedAnnulus n _ _).isClosed.measurableSet
          fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        have hvy := hv_pos y (closedAnnulus_subset_compl_zero (half_pos hr₁) hy)
        dsimp only [g, c_w, p]
        rw [Real.mul_rpow (Real.rpow_nonneg hvy.le q₂) (Real.rpow_nonneg (norm_nonneg y) (-γ)),
          ← Real.rpow_mul hvy.le, mul_div_cancel₀ _ hq₂0.ne', mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg y) _)
          (Real.rpow_le_rpow_of_nonpos (half_pos hr₁) hy.1 (by linarith))
          (div_pos hs_pos hq₂0).le) (Real.rpow_nonneg hvy.le s)
      refine (h1.trans (setLIntegral_le_lintegral _ _)).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hv_s_int.const_mul c_w)
        ((ae_ne_zero_euc hn).mono fun y hy0 ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg (hv_pos y hy0).le s))]
      exact ENNReal.ofReal_lt_top
    refine riesz_potential_lipschitz_on_annulus (g := g) (P := u) hn hγ1 hγn hr₁ hr₁₂ hp
      ((hv_meas.pow_const q₂).mul (continuous_norm.measurable.pow_const (-γ)).aemeasurable)
      ((ae_ne_zero_euc hn).mono fun y hy0 ↦ mul_nonneg (Real.rpow_nonneg (hv_pos y hy0).le _)
        (Real.rpow_nonneg (norm_nonneg y) _)) (fun x hx ↦ ?_)
      ⟨M_u, (hm_u0.trans_le hm_le_M).le, fun x hx ↦ ⟨(hu_pos x
        (closedAnnulus_subset_compl_zero hr₁ hx)).le, (hu_bd x hx).2⟩⟩ hg_lp
    obtain ⟨⟨h1_int, h1_eq⟩, _, _⟩ :=
      herbstSystem_bochner_eq hn hu_meas hv_meas hsol (closedAnnulus_subset_compl_zero hr₁ hx)
    exact ⟨h1_int.congr (.of_forall fun y ↦ by dsimp only [g, herbstKernel]; ring),
      h1_eq.trans (integral_congr_ae (.of_forall fun y ↦ by dsimp only [g, herbstKernel]; ring))⟩

end Papers.arxiv_2607_05928

end
