module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Weak Derivative Tail Bounds and Shifted Convolution Kernel Increments

This module formalizes the Sobolev weak-derivative tail condition for families of convolution
kernel approximations on finite time horizons `(0, T)` and proves the resulting `L^q(0, s)`
Hölder-rate estimates for shifted kernel increments `v ↦ Δ(t - v) - Δ(s - v)`, together with
bridges from pointwise classical derivatives with continuous derivative fields and power-law
singularity tails `u ↦ u ^ (β - 1)` on `(0, T)`.

## Main declarations

* `Papers.«arxiv-2609.17472».HasConvWeakDerivTailBound`: weak-derivative tail hypothesis on `(0, T)`
  for a pair of convolution kernels `(k₁, k₂)` and parameterized approximations `(kHat₁, kHat₂)`
  with accuracy profile `θ_T`, integrable singularity envelope `g_T ∈ L^1(0, T)`, and Hölder
  exponent `β_T ∈ (0, 1]`.
* `Papers.«arxiv-2609.17472».hasConvWeakDerivTailBound_def`,
  `Papers.«arxiv-2609.17472».hasConvWeakDerivTailBound_iff`: definitional and `simp`/`grind`
  characterization of `HasConvWeakDerivTailBound`.
* `Papers.«arxiv-2609.17472».hasWeakLineDerivOn_Ioo_of_hasDerivAt`: classical-to-weak derivative
  bridge on an open interval `(a, b)` when the pointwise derivative is continuous on `(a, b)`.
* `Papers.«arxiv-2609.17472».norm_lp_shift_sub_le_of_hasWeakLineDerivOn`: general `L^q(0, s)`
  (`1 ≤ q`) integrability and Hölder increment bound `η'_T * θ * (t - s) ^ β_T` for
  `v ↦ Δ(t - v) - Δ(s - v)` from a weak derivative tail bound on `(0, T)`.
* `Papers.«arxiv-2609.17472».norm_lp_conv_diff_increment_one_le`,
  `Papers.«arxiv-2609.17472».norm_lp_conv_diff_increment_two_le`: `L^1(0, s)` and `L^2(0, s)`
  shifted-increment estimates under `HasConvWeakDerivTailBound`.
* `Papers.«arxiv-2609.17472».eLpNorm_one_rpow_sub_one_Ioo_eq`,
  `Papers.«arxiv-2609.17472».hasConvWeakDerivTailBound_of_hasDerivAt_rpow_tail`,
  `Papers.«arxiv-2609.17472».hasConvWeakDerivTailBound_rpow_one`: verification of
  `HasConvWeakDerivTailBound` for classically differentiable kernel errors on `(0, T)` with
  power-law singularity envelope `u ↦ u ^ (β - 1)` and singular fractional kernels `u ↦ u ^ β`.

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Sections 3.3 and 5:

* `\label{ass:convker_holder_assu}` (`\label{item:diff_diff_holder_conv_ii}`) —
  `Papers.«arxiv-2609.17472».HasConvWeakDerivTailBound`.
* `\label{lma:kernel_increments_holder_and_rate}` —
  `Papers.«arxiv-2609.17472».norm_lp_shift_sub_le_of_hasWeakLineDerivOn`,
  `Papers.«arxiv-2609.17472».norm_lp_conv_diff_increment_one_le`,
  `Papers.«arxiv-2609.17472».norm_lp_conv_diff_increment_two_le`.
* `\label{prop:verification_conv_holder}` (classical-to-weak and power-law envelope verification
  on `(0, T)`) — `Papers.«arxiv-2609.17472».hasWeakLineDerivOn_Ioo_of_hasDerivAt`,
  `Papers.«arxiv-2609.17472».eLpNorm_one_rpow_sub_one_Ioo_eq`,
  `Papers.«arxiv-2609.17472».hasConvWeakDerivTailBound_of_hasDerivAt_rpow_tail`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_17472

open MeasureTheory
open scoped ENNReal Interval

/-! ### Weak-derivative tail condition for convolution kernel approximations -/

/-- Weak-derivative tail condition on `(0, T)` for convolution kernels `k₁, k₂ : ℝ → ℝ` and
parameterized approximations `kHat₁, kHat₂ : Ξ → ℝ → ℝ`: `0 < T`, `β_T ∈ (0, 1]`, `0 < η'_T`,
`0 < θ_T ξ` for every `ξ`, `g_T` is integrable on `(0, T)` with
`‖g_T‖_{L^1(0, t)} ≤ η'_T * t ^ β_T` on `[0, T]`, and for every `ξ`, `k₁ - kHat₁ ξ` and
`k₂ - kHat₂ ξ` admit weak derivatives on `(0, T)` whose `L^1(u, T)` and `L^2(u, T)` tail norms are
bounded almost everywhere by `θ_T ξ * g_T u`. -/
def HasConvWeakDerivTailBound {Ξ : Type*} (k₁ k₂ : ℝ → ℝ) (kHat₁ kHat₂ : Ξ → ℝ → ℝ)
    (T : ℝ) (θ_T : Ξ → ℝ) (g_T : ℝ → ℝ) (β_T η'_T : ℝ) : Prop :=
  0 < T ∧ β_T ∈ Set.Ioc 0 1 ∧ 0 < η'_T ∧ (∀ ξ, 0 < θ_T ξ) ∧
    IntegrableOn g_T (Set.Ioo 0 T) volume ∧
    (∀ t ∈ Set.Icc 0 T,
      (eLpNorm g_T 1 (volume.restrict (Set.Ioo 0 t))).toReal ≤ η'_T * t ^ β_T) ∧
    (∀ ξ : Ξ, ∃ d₁ : ℝ → ℝ,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun u ↦ k₁ u - kHat₁ ξ u) d₁ 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₁ 1 (volume.restrict (Set.Ioo u T)) ∧
        (eLpNorm d₁ 1 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u) ∧
    (∀ ξ : Ξ, ∃ d₂ : ℝ → ℝ,
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun u ↦ k₂ u - kHat₂ ξ u) d₂ 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₂ 2 (volume.restrict (Set.Ioo u T)) ∧
        (eLpNorm d₂ 2 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u)

theorem hasConvWeakDerivTailBound_def {Ξ : Type*} (k₁ k₂ : ℝ → ℝ) (kHat₁ kHat₂ : Ξ → ℝ → ℝ)
    (T : ℝ) (θ_T : Ξ → ℝ) (g_T : ℝ → ℝ) (β_T η'_T : ℝ) :
    HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T =
      (0 < T ∧ β_T ∈ Set.Ioc 0 1 ∧ 0 < η'_T ∧ (∀ ξ, 0 < θ_T ξ) ∧
        IntegrableOn g_T (Set.Ioo 0 T) volume ∧
        (∀ t ∈ Set.Icc 0 T,
          (eLpNorm g_T 1 (volume.restrict (Set.Ioo 0 t))).toReal ≤ η'_T * t ^ β_T) ∧
        (∀ ξ : Ξ, ∃ d₁ : ℝ → ℝ,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
            (fun u ↦ k₁ u - kHat₁ ξ u) d₁ 1 ∧
          ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₁ 1 (volume.restrict (Set.Ioo u T)) ∧
            (eLpNorm d₁ 1 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u) ∧
        (∀ ξ : Ξ, ∃ d₂ : ℝ → ℝ,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
            (fun u ↦ k₂ u - kHat₂ ξ u) d₂ 1 ∧
          ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₂ 2 (volume.restrict (Set.Ioo u T)) ∧
            (eLpNorm d₂ 2 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u)) := rfl

@[simp, grind =]
theorem hasConvWeakDerivTailBound_iff {Ξ : Type*} (k₁ k₂ : ℝ → ℝ) (kHat₁ kHat₂ : Ξ → ℝ → ℝ)
    (T : ℝ) (θ_T : Ξ → ℝ) (g_T : ℝ → ℝ) (β_T η'_T : ℝ) :
    HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T ↔
      0 < T ∧ β_T ∈ Set.Ioc 0 1 ∧ 0 < η'_T ∧ (∀ ξ, 0 < θ_T ξ) ∧
        IntegrableOn g_T (Set.Ioo 0 T) volume ∧
        (∀ t ∈ Set.Icc 0 T,
          (eLpNorm g_T 1 (volume.restrict (Set.Ioo 0 t))).toReal ≤ η'_T * t ^ β_T) ∧
        (∀ ξ : Ξ, ∃ d₁ : ℝ → ℝ,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
            (fun u ↦ k₁ u - kHat₁ ξ u) d₁ 1 ∧
          ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₁ 1 (volume.restrict (Set.Ioo u T)) ∧
            (eLpNorm d₁ 1 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u) ∧
        (∀ ξ : Ξ, ∃ d₂ : ℝ → ℝ,
          TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
            (fun u ↦ k₂ u - kHat₂ ξ u) d₂ 1 ∧
          ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₂ 2 (volume.restrict (Set.Ioo u T)) ∧
            (eLpNorm d₂ 2 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u) := Iff.rfl

section Projections

variable {Ξ : Type*} {k₁ k₂ : ℝ → ℝ} {kHat₁ kHat₂ : Ξ → ℝ → ℝ}
  {T : ℝ} {θ_T : Ξ → ℝ} {g_T : ℝ → ℝ} {β_T η'_T : ℝ}

/-- The horizon `T` is positive under `HasConvWeakDerivTailBound`. -/
theorem HasConvWeakDerivTailBound.horizon_pos
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) : 0 < T := h.1

/-- The Hölder exponent `β_T` lies in `(0, 1]` under `HasConvWeakDerivTailBound`. -/
theorem HasConvWeakDerivTailBound.exponent_mem_Ioc
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) : β_T ∈ Set.Ioc 0 1 :=
  h.2.1

/-- The envelope constant `η'_T` is positive under `HasConvWeakDerivTailBound`. -/
theorem HasConvWeakDerivTailBound.rateConst_pos
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) : 0 < η'_T := h.2.2.1

/-- The approximation accuracy `θ_T ξ` is positive for every `ξ` under
`HasConvWeakDerivTailBound`. -/
theorem HasConvWeakDerivTailBound.errorRate_pos
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) (ξ : Ξ) : 0 < θ_T ξ :=
  h.2.2.2.1 ξ

/-- The envelope `g_T` is integrable on `(0, T)` under `HasConvWeakDerivTailBound`. -/
theorem HasConvWeakDerivTailBound.integrableOn
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) :
    IntegrableOn g_T (Set.Ioo 0 T) volume := h.2.2.2.2.1

/-- Cumulative `L^1(0, t)` bound on the envelope `g_T` under `HasConvWeakDerivTailBound`. -/
theorem HasConvWeakDerivTailBound.eLpNorm_le
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (eLpNorm g_T 1 (volume.restrict (Set.Ioo 0 t))).toReal ≤ η'_T * t ^ β_T :=
  h.2.2.2.2.2.1 t ht

/-- Existence of a weak derivative on `(0, T)` for `k₁ - kHat₁ ξ` with `L^1(u, T)` tail bound. -/
theorem HasConvWeakDerivTailBound.exists_weakDeriv_one
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) (ξ : Ξ) :
    ∃ d₁ : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun u ↦ k₁ u - kHat₁ ξ u) d₁ 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₁ 1 (volume.restrict (Set.Ioo u T)) ∧
        (eLpNorm d₁ 1 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u :=
  h.2.2.2.2.2.2.1 ξ

/-- Existence of a weak derivative on `(0, T)` for `k₂ - kHat₂ ξ` with `L^2(u, T)` tail bound. -/
theorem HasConvWeakDerivTailBound.exists_weakDeriv_two
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T) (ξ : Ξ) :
    ∃ d₂ : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun u ↦ k₂ u - kHat₂ ξ u) d₂ 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)), MemLp d₂ 2 (volume.restrict (Set.Ioo u T)) ∧
        (eLpNorm d₂ 2 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * g_T u :=
  h.2.2.2.2.2.2.2 ξ

end Projections

/-! ### Classical-to-weak derivative bridge on open intervals -/

/-- If `f : ℝ → ℝ` has pointwise derivative `f' x` at every `x ∈ (a, b)` and `f'` is continuous on
`(a, b)`, then `f'` is the weak derivative of `f` on `(a, b)` in direction `1` with respect to
Lebesgue measure. Neither `f` nor `f'` need be integrable up to the endpoints `a` and `b`. -/
theorem hasWeakLineDerivOn_Ioo_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Set.Ioo a b)) (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ f f' 1 := by
  have hf_cont : ContinuousOn f (Set.Ioo a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hf_cont.locallyIntegrableOn measurableSet_Ioo)
    (hf'.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
  simpa using (hf x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)

/-! ### Shifted increment bounds in `L^q(0, s)` from weak-derivative tail bounds -/

private lemma exists_continuousOn_shift_sub_enorm_le {T : ℝ} {Δ dm : ℝ → ℝ}
    (hΔm : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ Δ dm 1)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Set.Ioo 0 s) ∧
      (fun v ↦ Δ (t - v) - Δ (s - v)) =ᵐ[volume.restrict (Set.Ioo 0 s)] h ∧
      ∀ v ∈ Set.Ioo 0 s, ‖h v‖ₑ ≤ ∫⁻ u in Set.Ioo 0 (t - s), ‖dm (u + s - v)‖ₑ := by
  have hT : 0 < T := (hs.trans hst).trans_le htT
  have ht₀ : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc⟩ := hΔm.exists_ae_eq_add_intervalIntegral ht₀
  set Δ_tilde : ℝ → ℝ := fun x ↦ c + ∫ w in (T / 2)..x, dm w with hΔ_tilde_def
  have hΔ_tilde_cont : ContinuousOn Δ_tilde (Set.Ioo 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_locallyIntegrableOn
        hΔm.locallyIntegrableOn_deriv ht₀)
  have hshift_ae (r : ℝ) (hsr : s ≤ r) (hrT : r ≤ T) :
      (fun v ↦ Δ (r - v)) =ᵐ[volume.restrict (Set.Ioo 0 s)] fun v ↦ Δ_tilde (r - v) := by
    have hc_all : ∀ᵐ x ∂volume, x ∈ Set.Ioo 0 T → Δ x = Δ_tilde x :=
      (ae_restrict_iff' measurableSet_Ioo).1 hc
    filter_upwards [ae_restrict_of_ae
      ((Measure.measurePreserving_sub_left volume r).quasiMeasurePreserving.ae hc_all),
      ae_restrict_mem measurableSet_Ioo] with v hv hv_mem
    exact hv ⟨by linarith [hv_mem.2], by linarith [hv_mem.1]⟩
  refine ⟨fun v ↦ Δ_tilde (t - v) - Δ_tilde (s - v), ?_,
    (hshift_ae t hst.le htT).sub (hshift_ae s le_rfl (hst.le.trans htT)), fun v hv ↦ ?_⟩
  · refine (hΔ_tilde_cont.comp (by fun_prop : Continuous fun v ↦ t - v).continuousOn
        fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩).sub
      (hΔ_tilde_cont.comp (by fun_prop : Continuous fun v ↦ s - v).continuousOn
        fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩)
  · have hint_pt (x : ℝ) (hx : x ∈ Set.Ioo 0 T) : IntervalIntegrable dm volume (T / 2) x := by
      have hsub : Set.uIcc (T / 2) x ⊆ Set.Ioo 0 T :=
        Set.Icc_subset_Ioo (lt_min ht₀.1 hx.1) (max_lt ht₀.2 hx.2)
      exact intervalIntegrable_iff.2
        ((hΔm.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub isCompact_uIcc).mono_set
          Set.uIoc_subset_uIcc)
    have hftc : Δ_tilde (t - v) - Δ_tilde (s - v) = ∫ w in (s - v)..(t - v), dm w := by
      rw [hΔ_tilde_def, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hint_pt (t - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
        (hint_pt (s - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)]
    have hcov₁ : ∫⁻ w in Set.Ioo (s - v) (t - v), ‖dm w‖ₑ =
        ∫⁻ u in Set.Ioo 0 (t - s), ‖dm (u + s - v)‖ₑ := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      conv_lhs => rw [← lintegral_add_right_eq_self _ (s - v)]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo 0 (t - s)
      · have hw : u + (s - v) ∈ Set.Ioo (s - v) (t - v) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hu, add_sub_assoc]
      · have hw : u + (s - v) ∉ Set.Ioo (s - v) (t - v) :=
          fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hu]
    dsimp only
    rw [hftc, intervalIntegral.integral_of_le (by linarith : s - v ≤ t - v),
      integral_Ioc_eq_integral_Ioo]
    exact (eNorm_integral_le_lintegral_eNorm _).trans hcov₁.le

private lemma eLpNorm_shift_sub_le_ofReal_of_lt {T q θ β_T η'_T : ℝ}
    {Δ Δ' g_T : ℝ → ℝ} (hq : 1 ≤ q) (hθ : 0 ≤ θ)
    (hg : IntegrableOn g_T (Set.Ioo 0 T) volume)
    (hg_le : ∀ r ∈ Set.Icc 0 T,
      (eLpNorm g_T 1 (volume.restrict (Set.Ioo 0 r))).toReal ≤ η'_T * r ^ β_T)
    (hΔ : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ Δ Δ' 1)
    (hΔ' : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T)) ∧
      (eLpNorm Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T))).toReal ≤ θ * g_T u)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
    eLpNorm (fun v ↦ Δ (t - v) - Δ (s - v)) (ENNReal.ofReal q)
      (volume.restrict (Set.Ioo 0 s)) ≤ ENNReal.ofReal (η'_T * θ * (t - s) ^ β_T) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hΔ'_aesm : AEStronglyMeasurable Δ' (volume.restrict (Set.Ioo 0 T)) :=
    hΔ.locallyIntegrableOn_deriv.aestronglyMeasurable
  set dm : ℝ → ℝ := hΔ'_aesm.mk Δ'
  have hdm_meas : Measurable dm := hΔ'_aesm.stronglyMeasurable_mk.measurable
  have hdm_ae : Δ' =ᵐ[volume.restrict (Set.Ioo 0 T)] dm := hΔ'_aesm.ae_eq_mk
  obtain ⟨h, hh_cont, hdiff_ae, hpt⟩ :=
    exists_continuousOn_shift_sub_enorm_le (hΔ.congr_ae_deriv hdm_ae) hs hst htT
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 s)
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 (t - s))
  have hp_ne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hp_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
    (hh_cont.aestronglyMeasurable measurableSet_Ioo), ENNReal.toReal_ofReal hq0.le]
  have hF_meas : Measurable (Function.uncurry fun v u : ℝ ↦ ‖dm (u + s - v)‖ₑ) :=
    (hdm_meas.comp ((measurable_snd.add_const s).sub measurable_fst)).eNorm
  have hmink : (∫⁻ v, ‖h v‖ₑ ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ u, (∫⁻ v, ‖dm (u + s - v)‖ₑ ^ q ∂μ) ^ (1 / q) ∂ν := by
    calc (∫⁻ v, ‖h v‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ (∫⁻ v, (∫⁻ u, ‖dm (u + s - v)‖ₑ ∂ν) ^ q ∂μ) ^ (1 / q) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact ENNReal.rpow_le_rpow (hpt v hv) hq0.le
      _ ≤ ∫⁻ u, (∫⁻ v, ‖dm (u + s - v)‖ₑ ^ q ∂μ) ^ (1 / q) ∂ν :=
          TauCeti.lintegral_Lp_lintegral_le hF_meas.aemeasurable hq
  have hinner : ∀ u ∈ Set.Ioo 0 (t - s),
      (∫⁻ v, ‖dm (u + s - v)‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        eLpNorm Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T)) := by
    intro u hu
    have hcov₂ : ∫⁻ v, ‖dm (u + s - v)‖ₑ ^ q ∂μ =
        ∫⁻ w in Set.Ioo u (u + s), ‖dm w‖ₑ ^ q := by
      change ∫⁻ v in Set.Ioo 0 s, ‖dm (u + s - v)‖ₑ ^ q = _
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      conv_rhs => rw [← lintegral_sub_left_eq_self _ (u + s)]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Set.Ioo 0 s
      · have hw : u + s - v ∈ Set.Ioo u (u + s) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hw]
      · have hw : u + s - v ∉ Set.Ioo u (u + s) :=
          fun h' ↦ hv ⟨by linarith [h'.2], by linarith [h'.1]⟩
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hw]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_left hu.1.le) hdm_ae),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hdm_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, hcov₂]
    exact ENNReal.rpow_le_rpow
      (lintegral_mono_set (Set.Ioo_subset_Ioo_right (by linarith [hu.2]))) (by positivity)
  have hsub_ts : Set.Ioo 0 (t - s) ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right (by linarith)
  have htail_ae : ∀ᵐ u ∂ν,
      (∫⁻ v, ‖dm (u + s - v)‖ₑ ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal θ * ‖g_T u‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_ts hΔ'] with u hu ⟨hmem, hbound⟩
    calc (∫⁻ v, ‖dm (u + s - v)‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ eLpNorm Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T)) := hinner u hu
      _ = ENNReal.ofReal
            (eLpNorm Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T))).toReal :=
          (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (θ * ‖g_T u‖) := ENNReal.ofReal_le_ofReal
          (hbound.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hθ))
      _ = ENNReal.ofReal θ * ‖g_T u‖ₑ := by rw [ENNReal.ofReal_mul hθ, ofReal_norm]
  have hg_ts : IntegrableOn g_T (Set.Ioo 0 (t - s)) volume := hg.mono_set hsub_ts
  have hg_mem : MemLp g_T 1 ν := memLp_one_iff_integrable.2 hg_ts
  calc (∫⁻ v, ‖h v‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ ∫⁻ u, ENNReal.ofReal θ * ‖g_T u‖ₑ ∂ν := hmink.trans (lintegral_mono_ae htail_ae)
    _ = ENNReal.ofReal θ * ENNReal.ofReal (eLpNorm g_T 1 ν).toReal := by
        rw [lintegral_const_mul'' _ hg_ts.aestronglyMeasurable.eNorm,
          ← eLpNorm_one_eq_lintegral_eNorm hg_ts.aestronglyMeasurable,
          ENNReal.ofReal_toReal hg_mem.eLpNorm_ne_top]
    _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (η'_T * (t - s) ^ β_T) := by
        gcongr
        exact hg_le (t - s) ⟨by linarith, by linarith⟩
    _ = ENNReal.ofReal (η'_T * θ * (t - s) ^ β_T) := by
        rw [← ENNReal.ofReal_mul hθ, show θ * (η'_T * (t - s) ^ β_T) = η'_T * θ * (t - s) ^ β_T
          by ring]

/-- For `1 ≤ q`, `0 ≤ θ`, `g_T ∈ L^1(0, T)` satisfying
`‖g_T‖_{L^1(0, r)} ≤ η'_T * r ^ β_T` on `[0, T]`, and `Δ` weakly differentiable on `(0, T)` with
weak derivative `Δ'` satisfying `‖Δ'‖_{L^q(u, T)} ≤ θ * g_T u` for almost every `u ∈ (0, T)`,
every ordered pair `0 ≤ s ≤ t ≤ T` satisfies `v ↦ Δ (t - v) - Δ (s - v) ∈ L^q(0, s)` and
`‖Δ (t - ·) - Δ (s - ·)‖_{L^q(0, s)} ≤ η'_T * θ * (t - s) ^ β_T`. -/
theorem norm_lp_shift_sub_le_of_hasWeakLineDerivOn {T q θ β_T η'_T : ℝ}
    {Δ Δ' g_T : ℝ → ℝ} (hq : 1 ≤ q) (hθ : 0 ≤ θ)
    (hg : IntegrableOn g_T (Set.Ioo 0 T) volume)
    (hg_le : ∀ r ∈ Set.Icc 0 T,
      (eLpNorm g_T 1 (volume.restrict (Set.Ioo 0 r))).toReal ≤ η'_T * r ^ β_T)
    (hΔ : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ Δ Δ' 1)
    (hΔ' : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T)) ∧
      (eLpNorm Δ' (ENNReal.ofReal q) (volume.restrict (Set.Ioo u T))).toReal ≤ θ * g_T u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    MemLp (fun v ↦ Δ (t - v) - Δ (s - v)) (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 s)) ∧
      (eLpNorm (fun v ↦ Δ (t - v) - Δ (s - v)) (ENNReal.ofReal q)
        (volume.restrict (Set.Ioo 0 s))).toReal ≤ η'_T * θ * (t - s) ^ β_T := by
  have hrhs_nonneg : 0 ≤ η'_T * θ * (t - s) ^ β_T := by
    have h0 : 0 ≤ η'_T * (t - s) ^ β_T :=
      ENNReal.toReal_nonneg.trans (hg_le (t - s) ⟨by linarith, by linarith⟩)
    nlinarith
  rcases hs.eq_or_lt with rfl | hs_pos
  · exact ⟨by simp, by simpa using hrhs_nonneg⟩
  rcases hst.eq_or_lt with rfl | hst_lt
  · exact ⟨by simp, by simpa using hrhs_nonneg⟩
  have hle := eLpNorm_shift_sub_le_ofReal_of_lt hq hθ hg hg_le hΔ hΔ' hs_pos hst_lt htT
  exact ⟨memLp_iff.2 (hle.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hrhs_nonneg)⟩

/-- Under `HasConvWeakDerivTailBound`, for every `ξ` and `0 ≤ s ≤ t ≤ T`, the shifted first-kernel
difference increment `v ↦ (k₁ (t - v) - kHat₁ ξ (t - v)) - (k₁ (s - v) - kHat₁ ξ (s - v))` lies in
`L^1(0, s)` with `L^1(0, s)` norm at most `η'_T * θ_T ξ * (t - s) ^ β_T`. -/
theorem norm_lp_conv_diff_increment_one_le {Ξ : Type*} {k₁ k₂ : ℝ → ℝ}
    {kHat₁ kHat₂ : Ξ → ℝ → ℝ} {T : ℝ} {θ_T : Ξ → ℝ} {g_T : ℝ → ℝ} {β_T η'_T : ℝ}
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T)
    (ξ : Ξ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    MemLp (fun v ↦ (k₁ (t - v) - kHat₁ ξ (t - v)) - (k₁ (s - v) - kHat₁ ξ (s - v))) 1
        (volume.restrict (Set.Ioo 0 s)) ∧
      (eLpNorm (fun v ↦ (k₁ (t - v) - kHat₁ ξ (t - v)) - (k₁ (s - v) - kHat₁ ξ (s - v))) 1
        (volume.restrict (Set.Ioo 0 s))).toReal ≤ η'_T * θ_T ξ * (t - s) ^ β_T := by
  obtain ⟨d₁, hd₁, htail₁⟩ := h.exists_weakDeriv_one ξ
  simpa using norm_lp_shift_sub_le_of_hasWeakLineDerivOn (q := 1) le_rfl (h.errorRate_pos ξ).le
    h.integrableOn (fun r hr ↦ h.eLpNorm_le hr) hd₁ (by simpa using htail₁) hs hst htT

/-- Under `HasConvWeakDerivTailBound`, for every `ξ` and `0 ≤ s ≤ t ≤ T`, the shifted second-kernel
difference increment `v ↦ (k₂ (t - v) - kHat₂ ξ (t - v)) - (k₂ (s - v) - kHat₂ ξ (s - v))` lies in
`L^2(0, s)` with `L^2(0, s)` norm at most `η'_T * θ_T ξ * (t - s) ^ β_T`. -/
theorem norm_lp_conv_diff_increment_two_le {Ξ : Type*} {k₁ k₂ : ℝ → ℝ}
    {kHat₁ kHat₂ : Ξ → ℝ → ℝ} {T : ℝ} {θ_T : Ξ → ℝ} {g_T : ℝ → ℝ} {β_T η'_T : ℝ}
    (h : HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T g_T β_T η'_T)
    (ξ : Ξ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    MemLp (fun v ↦ (k₂ (t - v) - kHat₂ ξ (t - v)) - (k₂ (s - v) - kHat₂ ξ (s - v))) 2
        (volume.restrict (Set.Ioo 0 s)) ∧
      (eLpNorm (fun v ↦ (k₂ (t - v) - kHat₂ ξ (t - v)) - (k₂ (s - v) - kHat₂ ξ (s - v))) 2
        (volume.restrict (Set.Ioo 0 s))).toReal ≤ η'_T * θ_T ξ * (t - s) ^ β_T := by
  obtain ⟨d₂, hd₂, htail₂⟩ := h.exists_weakDeriv_two ξ
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := ENNReal.ofReal_ofNat 2
  simpa [htwo] using norm_lp_shift_sub_le_of_hasWeakLineDerivOn (q := 2) (by norm_num)
    (h.errorRate_pos ξ).le h.integrableOn (fun r hr ↦ h.eLpNorm_le hr) hd₂
    (by simpa [htwo] using htail₂) hs hst htT

/-! ### Power-law singularity envelope `u ↦ u ^ (β - 1)` and classical verification -/

/-- For `0 < β` and `0 ≤ t`, the power-law singularity profile `u ↦ u ^ (β - 1)` is integrable on
`(0, t)` when `0 < t` and satisfies `‖u ↦ u ^ (β - 1)‖_{L^1(0, t)} = β⁻¹ * t ^ β`. -/
theorem eLpNorm_one_rpow_sub_one_Ioo_eq {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    (eLpNorm (fun u : ℝ ↦ u ^ (β - 1)) 1 (volume.restrict (Set.Ioo 0 t))).toReal =
      β⁻¹ * t ^ β := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow hβ.ne']
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (β - 1)) (Set.Ioo 0 t) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht_pos).2 (by linarith)
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hnorm_ae : (fun u : ℝ ↦ ‖u ^ (β - 1)‖) =ᵐ[volume.restrict (Set.Ioo 0 t)]
      fun u : ℝ ↦ u ^ (β - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)
  rw [integral_congr_ae hnorm_ae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht_pos.le,
    integral_rpow (Or.inl (by linarith : -1 < β - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero, div_eq_inv_mul]

/-- Verification criterion for `HasConvWeakDerivTailBound` with power-law envelope
`g_T u = u ^ (β - 1)` and constant `η'_T = β⁻¹` from classical differentiability on `(0, T)` with
continuous derivatives and pointwise `L^1(u, T)` and `L^2(u, T)` tail bounds. -/
theorem hasConvWeakDerivTailBound_of_hasDerivAt_rpow_tail {Ξ : Type*} {k₁ k₂ : ℝ → ℝ}
    {kHat₁ kHat₂ d₁ d₂ : Ξ → ℝ → ℝ} {T β : ℝ} {θ_T : Ξ → ℝ}
    (hT : 0 < T) (hβ : β ∈ Set.Ioc 0 1) (hθ : ∀ ξ, 0 < θ_T ξ)
    (hd₁_cont : ∀ ξ, ContinuousOn (d₁ ξ) (Set.Ioo 0 T))
    (hd₁_deriv : ∀ ξ, ∀ u ∈ Set.Ioo 0 T, HasDerivAt (fun x ↦ k₁ x - kHat₁ ξ x) (d₁ ξ u) u)
    (hd₁_tail : ∀ ξ, ∀ u ∈ Set.Ioo 0 T, MemLp (d₁ ξ) 1 (volume.restrict (Set.Ioo u T)) ∧
      (eLpNorm (d₁ ξ) 1 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * u ^ (β - 1))
    (hd₂_cont : ∀ ξ, ContinuousOn (d₂ ξ) (Set.Ioo 0 T))
    (hd₂_deriv : ∀ ξ, ∀ u ∈ Set.Ioo 0 T, HasDerivAt (fun x ↦ k₂ x - kHat₂ ξ x) (d₂ ξ u) u)
    (hd₂_tail : ∀ ξ, ∀ u ∈ Set.Ioo 0 T, MemLp (d₂ ξ) 2 (volume.restrict (Set.Ioo u T)) ∧
      (eLpNorm (d₂ ξ) 2 (volume.restrict (Set.Ioo u T))).toReal ≤ θ_T ξ * u ^ (β - 1)) :
    HasConvWeakDerivTailBound k₁ k₂ kHat₁ kHat₂ T θ_T (fun u ↦ u ^ (β - 1)) β β⁻¹ := by
  refine ⟨hT, hβ, inv_pos.2 hβ.1, hθ,
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 (by linarith [hβ.1]),
    fun t ht ↦ (eLpNorm_one_rpow_sub_one_Ioo_eq hβ.1 ht.1).le,
    fun ξ ↦ ⟨d₁ ξ, hasWeakLineDerivOn_Ioo_of_hasDerivAt (hd₁_cont ξ) (hd₁_deriv ξ), ?_⟩,
    fun ξ ↦ ⟨d₂ ξ, hasWeakLineDerivOn_Ioo_of_hasDerivAt (hd₂_cont ξ) (hd₂_deriv ξ), ?_⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hd₁_tail ξ u hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hd₂_tail ξ u hu

/-- Intended-domain inhabitation on `(0, 1)` for fractional power kernels `u ↦ u ^ β` with
`β ∈ (0, 1]`, whose weak derivative `u ↦ β * u ^ (β - 1)` has a genuine power-law singularity at
`0` whenever `β < 1`. -/
theorem hasConvWeakDerivTailBound_rpow_one {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    HasConvWeakDerivTailBound (fun u ↦ u ^ β) (fun u ↦ u ^ β) (fun (_ : Unit) _ ↦ 0)
      (fun (_ : Unit) _ ↦ 0) 1 (fun _ ↦ 1) (fun u ↦ u ^ (β - 1)) β β⁻¹ := by
  have hd_cont : ContinuousOn (fun u : ℝ ↦ β * u ^ (β - 1)) (Set.Ioo 0 1) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne')
  have hd_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt (fun x : ℝ ↦ x ^ β - 0) (β * u ^ (β - 1)) u :=
    fun u hu ↦ by simpa using (Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.1.ne')).sub_const 0
  have hd_lp (p : ℝ≥0∞) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
      MemLp (fun x : ℝ ↦ β * x ^ (β - 1)) p (volume.restrict (Set.Ioo u 1)) ∧
        (eLpNorm (fun x : ℝ ↦ β * x ^ (β - 1)) p (volume.restrict (Set.Ioo u 1))).toReal ≤
          1 * u ^ (β - 1) := by
    have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioo u 1)), ‖β * x ^ (β - 1)‖ ≤ 1 * u ^ (β - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hβ.1.le (Real.rpow_nonneg (hu.1.trans hx.1).le _))]
      exact mul_le_mul hβ.2 (Real.rpow_le_rpow_of_nonpos hu.1 hx.1.le (sub_nonpos.2 hβ.2))
        (Real.rpow_nonneg (hu.1.trans hx.1).le _) zero_le_one
    have hvol : volume.restrict (Set.Ioo u 1) Set.univ ≤ 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_le_one.2 (by linarith [hu.1])
    have hle : eLpNorm (fun x : ℝ ↦ β * x ^ (β - 1)) p (volume.restrict (Set.Ioo u 1)) ≤
        ENNReal.ofReal (1 * u ^ (β - 1)) :=
      (eLpNorm_le_of_ae_bound ((hd_cont.mono (Set.Ioo_subset_Ioo_left hu.1.le)).aestronglyMeasurable
          measurableSet_Ioo) hbound).trans <| by
        calc volume.restrict (Set.Ioo u 1) Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal (1 * u ^ (β - 1))
            ≤ 1 ^ p.toReal⁻¹ * ENNReal.ofReal (1 * u ^ (β - 1)) := by gcongr
          _ = ENNReal.ofReal (1 * u ^ (β - 1)) := by simp
    exact ⟨memLp_iff.2 (hle.trans_lt ENNReal.ofReal_lt_top),
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg zero_le_one (Real.rpow_nonneg hu.1.le _)))⟩
  exact hasConvWeakDerivTailBound_of_hasDerivAt_rpow_tail zero_lt_one hβ (fun _ ↦ zero_lt_one)
    (fun _ ↦ hd_cont) (fun _ ↦ hd_deriv) (fun _ u hu ↦ hd_lp 1 u hu)
    (fun _ ↦ hd_cont) (fun _ ↦ hd_deriv) (fun _ u hu ↦ hd_lp 2 u hu)

end Papers.arxiv_2609_17472
