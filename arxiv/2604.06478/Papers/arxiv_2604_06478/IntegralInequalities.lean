module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, "On the blow-up of
   solutions to scale-invariant wave equations with damping and mass: Beyond the positive
   discriminant restriction", arXiv:2604.06478, https://arxiv.org/abs/2604.06478. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_06478/README.md.
-/

public import Papers.arxiv_2604_06478.Defs
public import Papers.arxiv_2604_06478.TestFunctions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Order.ProjIcc

/-!
# Integrating Factors, Volterra Comparison, and Integral Lifespan Estimates

This module develops the one-dimensional differential-integral comparison principles and power-law
integral blow-up estimates under standard Lean axioms for the scalar test-function functionals
associated with energy solutions of the scale-invariant damped wave equation with mass term.

Crucially, for an energy solution with $\partial_t u \in L^p_{\mathrm{loc}}(\mathbb{R}^n \times
(0, T))$, the spatial nonlinear slice $N(t) = \int_{\mathbb{R}^n} |\partial_t u(x, t)|^p
\psi_d^\eta(x, t)\, dx$ is only locally integrable in time rather than classically continuous, so
the velocity functional $G(t)$ need not be classically $C^1$. All first- and second-order
comparison identities are established directly from the first-order derivative law for $F$ and the
integral balance for $G$ without any extra smoothness assumptions.

## Main declarations

* `Papers.arxiv_2604_06478.intFactorGamma`: first-order integrating factor
  $\Gamma(t) = e^{2 \eta t} (1 + t)^{\mu - d}$, with smoothness (`contDiffAt_intFactorGamma`,
  `contDiffOn_intFactorGamma`) and derivative identity (`hasDerivAt_intFactorGamma`,
  `deriv_intFactorGamma`).
* `Papers.arxiv_2604_06478.intFactorGamma_mul_eq`,
  `Papers.arxiv_2604_06478.volterra_lower_bound_F`,
  `Papers.arxiv_2604_06478.pos_of_volterra_strict_ineq`: integrated first-order Volterra
  identity and general strict Volterra comparison principle.
* `Papers.arxiv_2604_06478.first_functional_nonneg`,
  `Papers.arxiv_2604_06478.first_functional_ge_integral_intFactorGamma`,
  `Papers.arxiv_2604_06478.first_functional_pos_of_pos_init`,
  `Papers.arxiv_2604_06478.first_functional_ge_one_sub_exp`,
  `Papers.arxiv_2604_06478.first_functional_ge_const_on_Ico_one`: non-negativity, strict
  positivity, exponential transient lower bound, and uniform coercive lower bound for $F(t)$.

## Source correspondence

* `Hamza_ARxiv1.tex` (`arXiv:2604.06478`), Section 3.2 (Lemma 3.4
  `\label{F1-n}`, `\eqref{wwF1+}`–`\eqref{F1postive}`, lines 428–481): `intFactorGamma`,
  `volterra_lower_bound_F`, `first_functional_nonneg`,
  `first_functional_ge_integral_intFactorGamma`, `first_functional_pos_of_pos_init`,
  `first_functional_ge_one_sub_exp`, `first_functional_ge_const_on_Ico_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06478

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-! ### Private one-dimensional calculus and primitive lemmas -/

private lemma hasDerivAt_one_add_rpow_local (a : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ a) ((a / (1 + t)) * (1 + t) ^ a) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  refine (((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := a)
    (Or.inl h1t.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one h1t.ne']; ring

private lemma continuousOn_of_hasDerivWithinAt_Ico {F F' : ℝ → ℝ} {T : ℝ}
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ico 0 T) t) :
    ContinuousOn F (Ico 0 T) :=
  fun t ht ↦ (hderiv t ht).continuousWithinAt

private lemma hasDerivAt_of_hasDerivWithinAt_Ico {F F' : ℝ → ℝ} {T t : ℝ}
    (hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (F' s) (Ico 0 T) s) (ht : t ∈ Ioo 0 T) :
    HasDerivAt F (F' t) t :=
  (hderiv t (Ioo_subset_Ico_self ht)).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)

private lemma continuousOn_primitive_zero_Ico {h : ℝ → ℝ} {T : ℝ}
    (hh : ∀ t ∈ Ico 0 T, IntervalIntegrable h volume 0 t) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (Ico 0 T) := by
  intro t₀ ht₀
  obtain ⟨ht₀_ge, ht₀_ltT⟩ := ht₀
  set t₁ : ℝ := (t₀ + T) / 2
  have ht₁ : t₁ ∈ Ico 0 T := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₁]; linarith⟩
  have ht₀_lt : t₀ < t₁ := by dsimp only [t₁]; linarith
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (Icc 0 t₁) := by
    simpa [uIcc_of_le ht₁.1] using
      intervalIntegral.continuousOn_primitive_interval' (hh t₁ ht₁) left_mem_uIcc
  have hmem : Icc 0 t₁ ∈ 𝓝[Ico 0 T] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio t₁, Iio_mem_nhds ht₀_lt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  exact (hcont_Icc.continuousWithinAt ⟨ht₀_ge, ht₀_lt.le⟩).mono_of_mem_nhdsWithin hmem

private lemma hasDerivAt_primitive_of_continuousOn_Ico {h : ℝ → ℝ} {T t : ℝ}
    (hh : ContinuousOn h (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, h τ) (h t) t := by
  obtain ⟨ht_pos, ht_ltT⟩ := ht
  set b : ℝ := (t + T) / 2
  have hb : b ∈ Ico 0 T := ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩
  have htb : t < b := by dsimp only [b]; linarith
  obtain ⟨g, hg_cont, hg_eq⟩ := (hh.mono (Icc_subset_Ico_right hb.2)).exists_continuous_eqOn_Icc
  have hg_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  rw [hg_eq ⟨ht_pos.le, htb.le⟩] at hg_deriv
  refine hg_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht_pos htb] with s hs
  exact intervalIntegral.integral_congr (hg_eq.symm.mono (by
    rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le))

private lemma continuousOn_G_of_eq5bis {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ico 0 T))
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁) :
    ContinuousOn G (Ico 0 T) := by
  have hKF_cont : ContinuousOn (fun s ↦ kernelK μ ν d η s * F s) (Ico 0 T) :=
    ((continuousOn_kernelK_nonneg μ ν d η).mono Ico_subset_Ici_self).mul hF_cont
  have hKF_int : ∀ t ∈ Ico 0 T,
      IntervalIntegrable (fun s ↦ kernelK μ ν d η s * F s) volume 0 t := fun t ht ↦
    (hKF_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Ico_right ht.2)).intervalIntegrable
  have hγ1_cont : ContinuousOn (coeffGamma1 μ d η) (Ico 0 T) := fun t ht ↦
    (hasDerivAt_coeffGamma1 μ d η (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hrhs_cont : ContinuousOn
      (fun t ↦ (∫ s in (0 : ℝ)..t, N s) + ε * C₁ - coeffGamma1 μ d η t * F t -
        ∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) (Ico 0 T) :=
    (((continuousOn_primitive_zero_Ico hN_int).add continuousOn_const).sub
      (hγ1_cont.mul hF_cont)).sub (continuousOn_primitive_zero_Ico hKF_int)
  exact hrhs_cont.congr fun t ht ↦ by linarith [heq5bis t ht]

private lemma intervalIntegral_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have h : 0 ≤ ∫ x in a..b, -f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at h
  linarith

/-! ### First-order integrating factor `intFactorGamma` and positivity of `F` -/

/-- First-order integrating factor $\Gamma(t) = e^{2 \eta t} (1 + t)^{\mu - d}$. -/
@[expose] def intFactorGamma (μ d η t : ℝ) : ℝ := Real.exp (2 * η * t) * (1 + t) ^ (μ - d)

/-- Definitional unfolding of `intFactorGamma`. -/
@[simp, grind =]
theorem intFactorGamma_def (μ d η t : ℝ) :
    intFactorGamma μ d η t = Real.exp (2 * η * t) * (1 + t) ^ (μ - d) := rfl

/-- Initial value $\Gamma(0) = 1$. -/
@[grind =]
theorem intFactorGamma_zero (μ d η : ℝ) : intFactorGamma μ d η 0 = 1 := by simp

/-- Strict positivity of `intFactorGamma μ d η t` for $t > -1$. -/
theorem intFactorGamma_pos (μ d η : ℝ) {t : ℝ} (ht : -1 < t) : 0 < intFactorGamma μ d η t :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)

/-- Nonnegativity of `intFactorGamma μ d η t` for $t > -1$. -/
theorem intFactorGamma_nonneg (μ d η : ℝ) {t : ℝ} (ht : -1 < t) : 0 ≤ intFactorGamma μ d η t :=
  (intFactorGamma_pos μ d η ht).le

/-- Nonvanishing of `intFactorGamma μ d η t` for $t > -1$. -/
theorem intFactorGamma_ne_zero (μ d η : ℝ) {t : ℝ} (ht : -1 < t) : intFactorGamma μ d η t ≠ 0 :=
  (intFactorGamma_pos μ d η ht).ne'

/-- Pointwise smoothness of `intFactorGamma μ d η` at any $t > -1$. -/
theorem contDiffAt_intFactorGamma (μ d η : ℝ) {t : ℝ} (ht : -1 < t) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (intFactorGamma μ d η) t :=
  (Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_id)).mul
    ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by dsimp only [id]; linarith))

/-- Smoothness of `intFactorGamma μ d η` on $(-1, \infty)$. -/
theorem contDiffOn_intFactorGamma (μ d η : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (intFactorGamma μ d η) (Ioi (-1)) :=
  fun _ ht ↦ (contDiffAt_intFactorGamma μ d η ht).contDiffWithinAt

/-- Continuity of `intFactorGamma μ d η` on $[0, \infty)$. -/
theorem continuousOn_intFactorGamma_nonneg (μ d η : ℝ) :
    ContinuousOn (intFactorGamma μ d η) (Ici 0) :=
  ((contDiffOn_intFactorGamma μ d η (k := 0)).continuousOn).mono fun _ ht ↦
    by simp only [mem_Ici, mem_Ioi] at ht ⊢; linarith

/-- Exact derivative $\Gamma'(t) = \gamma(t) \Gamma(t)$ for $t > -1$. -/
theorem hasDerivAt_intFactorGamma (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (intFactorGamma μ d η) (coeffGamma μ d η t * intFactorGamma μ d η t) t := by
  refine (((hasDerivAt_id' t).const_mul (2 * η)).exp.mul
    (hasDerivAt_one_add_rpow_local (μ - d) ht)).congr_deriv ?_
  simp only [intFactorGamma_def, coeffGamma_def]; ring

/-- `deriv` form of the first derivative of `intFactorGamma` for $t > -1$. -/
theorem deriv_intFactorGamma (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (intFactorGamma μ d η) t = coeffGamma μ d η t * intFactorGamma μ d η t :=
  (hasDerivAt_intFactorGamma μ d η ht).deriv

/-- Exact first-order integrating-factor identity for a pair $(F, G)$ satisfying the first-order
derivative relation and Volterra balance on $[0, T)$. -/
theorem intFactorGamma_mul_eq {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    intFactorGamma μ d η t * F t - F 0 +
        (∫ s in (0 : ℝ)..t,
          intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ)) =
      ∫ s in (0 : ℝ)..t, intFactorGamma μ d η s * ((∫ τ in (0 : ℝ)..s, N τ) + ε * C₁) := by
  have hF_cont := continuousOn_of_hasDerivWithinAt_Ico hF_deriv
  have hG_cont := continuousOn_G_of_eq5bis hF_cont hN_int heq5bis
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hΓ_cont : ContinuousOn (intFactorGamma μ d η) (Icc 0 t) :=
    (continuousOn_intFactorGamma_nonneg μ d η).mono Icc_subset_Ici_self
  have hprod_cont : ContinuousOn (fun s ↦ intFactorGamma μ d η s * F s) (Icc 0 t) :=
    hΓ_cont.mul (hF_cont.mono hsub)
  have hprod_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ ↦ intFactorGamma μ d η τ * F τ)
      (intFactorGamma μ d η s * (G s + coeffGamma1 μ d η s * F s)) s := fun s hs ↦ by
    refine ((hasDerivAt_intFactorGamma μ d η (by linarith [hs.1])).mul
      (hasDerivAt_of_hasDerivWithinAt_Ico hF_deriv ⟨hs.1, hs.2.trans_le ht.2.le⟩)).congr_deriv ?_
    simp only [coeffGamma_def, coeffGamma1_def, div_eq_mul_inv, mul_inv_rev]; ring
  have hγ1_cont : ContinuousOn (coeffGamma1 μ d η) (Icc 0 t) := fun s hs ↦
    (hasDerivAt_coeffGamma1 μ d η (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hrhs_cont : ContinuousOn
      (fun s ↦ intFactorGamma μ d η s * (G s + coeffGamma1 μ d η s * F s)) (Icc 0 t) :=
    hΓ_cont.mul ((hG_cont.mono hsub).add (hγ1_cont.mul (hF_cont.mono hsub)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hprod_cont hprod_deriv
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1]))
  rw [intFactorGamma_zero, one_mul] at hftc
  have hKF_cont : ContinuousOn (fun s ↦ kernelK μ ν d η s * F s) (Ico 0 T) :=
    ((continuousOn_kernelK_nonneg μ ν d η).mono Ico_subset_Ici_self).mul hF_cont
  have hKF_int : ∀ s ∈ Ico 0 T,
      IntervalIntegrable (fun τ ↦ kernelK μ ν d η τ * F τ) volume 0 s := fun s hs ↦
    (hKF_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ico_right hs.2)).intervalIntegrable
  have hint_K : IntervalIntegrable
      (fun s ↦ intFactorGamma μ d η s * ∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ)
      volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]; exact hΓ_cont.mul ((continuousOn_primitive_zero_Ico hKF_int).mono hsub))
  have hint_N : IntervalIntegrable
      (fun s ↦ intFactorGamma μ d η s * ((∫ τ in (0 : ℝ)..s, N τ) + ε * C₁)) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]
      exact hΓ_cont.mul
        (((continuousOn_primitive_zero_Ico hN_int).mono hsub).add continuousOn_const))
  have hcongr : ∫ s in (0 : ℝ)..t,
        intFactorGamma μ d η s * (G s + coeffGamma1 μ d η s * F s) =
      (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s * ((∫ τ in (0 : ℝ)..s, N τ) + ε * C₁)) -
        ∫ s in (0 : ℝ)..t,
          intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ) := by
    rw [← intervalIntegral.integral_sub hint_N hint_K]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have heq := heq5bis s (hsub hs)
    have hsub_eq : G s + coeffGamma1 μ d η s * F s =
        ((∫ τ in (0 : ℝ)..s, N τ) + ε * C₁) -
          ∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ := by linarith
    rw [hsub_eq]; ring
  linarith [hftc, hcongr]

/-- First-order Volterra lower bound for $F(t)$ obtained after dropping the non-negative nonlinear
term $N \ge 0$. -/
theorem volterra_lower_bound_F {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    F 0 / intFactorGamma μ d η t +
        (ε * C₁ / intFactorGamma μ d η t) * (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) ≤
      F t + (intFactorGamma μ d η t)⁻¹ *
        ∫ s in (0 : ℝ)..t,
          intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ) := by
  have hΓt_pos : 0 < intFactorGamma μ d η t := intFactorGamma_pos μ d η (by linarith [ht.1])
  have hid := intFactorGamma_mul_eq hN_int hF_deriv heq5bis ht
  have hΓ_cont : ContinuousOn (intFactorGamma μ d η) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact (continuousOn_intFactorGamma_nonneg μ d η).mono Icc_subset_Ici_self
  have hint_full : IntervalIntegrable
      (fun s ↦ intFactorGamma μ d η s * ((∫ τ in (0 : ℝ)..s, N τ) + ε * C₁)) volume 0 t := by
    refine (hΓ_cont.mul ?_).intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact ((continuousOn_primitive_zero_Ico hN_int).mono
      (Icc_subset_Ico_right ht.2)).add continuousOn_const
  have hmono : (ε * C₁) * (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) ≤
      ∫ s in (0 : ℝ)..t, intFactorGamma μ d η s * ((∫ τ in (0 : ℝ)..s, N τ) + ε * C₁) := by
    rw [show (ε * C₁) * (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) =
        ∫ s in (0 : ℝ)..t, intFactorGamma μ d η s * (ε * C₁) by
      rw [intervalIntegral.integral_mul_const]; ring]
    refine intervalIntegral.integral_mono_on ht.1
      (hΓ_cont.mul continuousOn_const).intervalIntegrable hint_full fun s hs ↦ ?_
    have hIN_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, N τ :=
      intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
        hN_nonneg τ ⟨hτ.1, hτ.2.trans_lt (hs.2.trans_lt ht.2)⟩
    exact mul_le_mul_of_nonneg_left (by linarith)
      (intFactorGamma_nonneg μ d η (by linarith [hs.1]))
  have hdiv := mul_le_mul_of_nonneg_left (by linarith [hid, hmono] :
      F 0 + (ε * C₁) * (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) ≤
        intFactorGamma μ d η t * F t +
          ∫ s in (0 : ℝ)..t,
            intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ))
    (inv_nonneg.mpr hΓt_pos.le)
  rw [mul_add, mul_add, inv_mul_cancel_left₀ hΓt_pos.ne'] at hdiv
  convert hdiv using 1; ring

/-- General Volterra comparison principle: if $\Phi$ is continuous on $[0, t_1]$ with $\Phi(0) > 0$
and satisfies the strict Volterra inequality with non-positive kernel $\mathcal{K}_d^\eta \le 0$,
then $\Phi > 0$ throughout $[0, t_1]$. -/
theorem pos_of_volterra_strict_ineq {μ ν d η t₁ : ℝ} {Φ : ℝ → ℝ}
    (ht₁ : 0 ≤ t₁) (hμd : μ < d) (hη : etaTilde d μ ν ≤ η)
    (hΦ_cont : ContinuousOn Φ (Icc 0 t₁)) (hΦ0 : 0 < Φ 0)
    (hvolt : ∀ t ∈ Icc 0 t₁,
      0 < Φ t + (intFactorGamma μ d η t)⁻¹ *
        ∫ s in (0 : ℝ)..t,
          intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * Φ τ)) :
    ∀ t ∈ Icc 0 t₁, 0 < Φ t := by
  rcases ht₁.eq_or_lt with rfl | _
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rwa [ht0]
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_le⟩ := hnot
  set S : Set ℝ := Icc 0 t₁ ∩ {s : ℝ | Φ s ≤ 0}
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_Icc : t₀ ∈ Icc 0 t₁ := ⟨le_csInf ⟨t_bad, ht_bad_mem, ht_bad_le⟩ fun s hs ↦ hs.1.1,
    (csInf_le hS_bdd ⟨ht_bad_mem, ht_bad_le⟩).trans ht_bad_mem.2⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]; intro x hx
    have hx_Icc : x ∈ Icc 0 t₁ :=
      isClosed_Icc.closure_subset (closure_mono inter_subset_left hx)
    obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hx
    have hlim : Tendsto (fun k : ℕ ↦ Φ (u k)) atTop (𝓝 (Φ x)) :=
      (hΦ_cont.continuousWithinAt hx_Icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
          (Eventually.of_forall fun k ↦ (hu_mem k).1))
    exact ⟨hx_Icc, le_of_tendsto hlim (Eventually.of_forall fun k ↦ (hu_mem k).2)⟩
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨t_bad, ht_bad_mem, ht_bad_le⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0 ↦ by
    rw [← h0] at ht₀_mem; have hΦ0_le : Φ 0 ≤ 0 := ht₀_mem.2; linarith
  have hΦ_pos_Ico : ∀ τ ∈ Ico 0 t₀, 0 < Φ τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hτ.1, hτ.2.le.trans ht₀_Icc.2⟩, hle⟩) hτ.2
  have hΦ_t₀_eq : Φ t₀ = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    have hseq : Tendsto (fun k : ℕ ↦ t₀ - t₀ / ((k : ℝ) + 2)) atTop (𝓝 t₀) := by
      have hlim : Tendsto (fun k : ℕ ↦ t₀ - t₀ / ((k : ℝ) + 2)) atTop (𝓝 (t₀ - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rwa [sub_zero] at hlim
    have hmem_seq : ∀ k : ℕ, t₀ - t₀ / ((k : ℝ) + 2) ∈ Ico 0 t₀ := fun k ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      have hdiv_pos : 0 < t₀ / ((k : ℝ) + 2) := by positivity
      have hdiv_lt : t₀ / ((k : ℝ) + 2) < t₀ := div_lt_self ht₀_pos (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hlim_t₀ : Tendsto (fun k : ℕ ↦ Φ (t₀ - t₀ / ((k : ℝ) + 2))) atTop (𝓝 (Φ t₀)) :=
      (hΦ_cont.continuousWithinAt ht₀_Icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Eventually.of_forall fun k ↦ ⟨(hmem_seq k).1, (hmem_seq k).2.le.trans ht₀_Icc.2⟩))
    exact ge_of_tendsto hlim_t₀ (Eventually.of_forall fun k ↦ (hΦ_pos_Ico _ (hmem_seq k)).le)
  have hΦ_nn_Icc : ∀ τ ∈ Icc 0 t₀, 0 ≤ Φ τ := fun τ hτ ↦ by
    rcases hτ.2.eq_or_lt with rfl | hlt
    · simp [hΦ_t₀_eq]
    · exact (hΦ_pos_Ico τ ⟨hτ.1, hlt⟩).le
  have hdbl_nonpos : ∫ s in (0 : ℝ)..t₀,
      intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * Φ τ) ≤ 0 :=
    intervalIntegral_nonpos ht₀_pos.le fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
      (intFactorGamma_nonneg μ d η (by linarith [hs.1]))
      (intervalIntegral_nonpos hs.1 fun τ hτ ↦ mul_nonpos_of_nonpos_of_nonneg
        (kernelK_nonpos hμd hη hτ.1) (hΦ_nn_Icc τ ⟨hτ.1, hτ.2.trans hs.2⟩))
  have hterm_nonpos : (intFactorGamma μ d η t₀)⁻¹ *
      (∫ s in (0 : ℝ)..t₀,
        intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * Φ τ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (intFactorGamma_nonneg μ d η (by linarith [ht₀_pos]))) hdbl_nonpos
  linarith [hvolt t₀ ht₀_Icc, hΦ_t₀_eq]

/-- Nonnegativity $F(t) \ge 0$ for all $t \in [0, T)$ whenever $0 < \mu < d$,
$\tilde{\eta}(d, \mu, \nu) \le \eta$, $F(0) \ge 0$, and $\varepsilon C_1 \ge 0$, proved without
requiring strict initial positivity $F(0) > 0$. -/
theorem first_functional_nonneg {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaTilde d μ ν ≤ η)
    (hF0 : 0 ≤ F 0) (hεC₁ : 0 ≤ ε * C₁)
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ F t := by
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaTilde d μ ν).trans hη)
  set K₀ : ℝ := |4 * ν ^ 2 + (d - 2 * μ) * (d - 2)| + η * (d - μ) + 1
  have hK₀_ge_one : 1 ≤ K₀ := by
    have : 0 ≤ |4 * ν ^ 2 + (d - 2 * μ) * (d - 2)| + η * (d - μ) :=
      add_nonneg (abs_nonneg _) (mul_nonneg hη_pos.le (by linarith))
    linarith
  set A : ℝ := K₀ + d
  have hA_pos : 0 < A := by linarith
  have hK_lower : ∀ τ : ℝ, 0 ≤ τ → -K₀ ≤ kernelK μ ν d η τ := fun τ hτ ↦ by
    have hnum_le : -((4 * ν ^ 2 + (d - 2 * μ) * (d - 2)) / (4 * (1 + τ) ^ 2)) ≤
        |4 * ν ^ 2 + (d - 2 * μ) * (d - 2)| := by
      rw [← neg_div]
      exact (div_le_div_of_nonneg_right (neg_le_abs _) (by positivity)).trans
        (div_le_self (abs_nonneg _) (by nlinarith : (1 : ℝ) ≤ 4 * (1 + τ) ^ 2))
    have hlin_le : η * (d - μ) / (1 + τ) ≤ η * (d - μ) :=
      div_le_self (mul_nonneg hη_pos.le (by linarith)) (by linarith)
    rw [kernelK_def]; linarith
  set E : ℝ → ℝ := fun s ↦ Real.exp (A * s)
  have hE_cont : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hE_d : ∀ r : ℝ, HasDerivAt E (A * E r) r := fun r ↦ by
    simpa [E, mul_comm] using ((hasDerivAt_id' r).const_mul A).exp
  have hKE_cont : ContinuousOn (fun τ ↦ kernelK μ ν d η τ * E τ) (Ici 0) :=
    (continuousOn_kernelK_nonneg μ ν d η).mul hE_cont.continuousOn
  have hKE_int : ∀ r : ℝ, 0 ≤ r →
      IntervalIntegrable (fun τ ↦ kernelK μ ν d η τ * E τ) volume 0 r := fun r hr ↦
    (hKE_cont.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hE_volt : ∀ s : ℝ, 0 ≤ s →
      (intFactorGamma μ d η s)⁻¹ ≤
        E s + (intFactorGamma μ d η s)⁻¹ *
          ∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ) := by
    intro s hs
    have hΓc : ContinuousOn (intFactorGamma μ d η) (uIcc 0 s) := by
      rw [uIcc_of_le hs]; exact (continuousOn_intFactorGamma_nonneg μ d η).mono Icc_subset_Ici_self
    have hΓE_deriv : ∀ r ∈ uIcc 0 s, HasDerivAt (fun u ↦ intFactorGamma μ d η u * E u)
        (intFactorGamma μ d η r * ((A + coeffGamma μ d η r) * E r)) r := fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      exact ((hasDerivAt_intFactorGamma μ d η (by linarith [hr.1])).mul
        (hE_d r)).congr_deriv (by ring)
    have hΓE_cont : ContinuousOn
        (fun r ↦ intFactorGamma μ d η r * ((A + coeffGamma μ d η r) * E r)) (uIcc 0 s) := by
      rw [uIcc_of_le hs]
      have hγ_c : ContinuousOn (coeffGamma μ d η) (Icc 0 s) := fun r hr ↦ by
        rw [funext (coeffGamma_def μ d η)]
        exact (continuousAt_const.add (continuousAt_const.div
          (continuousAt_const.add continuousAt_id)
          (by dsimp; linarith [hr.1]))).continuousWithinAt
      exact ((continuousOn_intFactorGamma_nonneg μ d η).mono Icc_subset_Ici_self).mul
        ((continuousOn_const.add hγ_c).mul hE_cont.continuousOn)
    have hftc_E := intervalIntegral.integral_eq_sub_of_hasDerivAt hΓE_deriv
      hΓE_cont.intervalIntegrable
    simp only [intFactorGamma_zero, E, mul_zero, Real.exp_zero, mul_one] at hftc_E
    have hinner_bound : ∀ r ∈ Icc 0 s,
        -E r ≤ ∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ := fun r hr ↦ by
      have hE_int : IntervalIntegrable E volume 0 r := hE_cont.intervalIntegrable 0 r
      have hE_ftc : ∫ τ in (0 : ℝ)..r, E τ = (E r - 1) / A := by
        have hderiv : ∀ τ ∈ uIcc 0 r, HasDerivAt (fun u ↦ E u / A) (E τ) τ := fun τ _ ↦
          ((hE_d τ).div_const A).congr_deriv (by field_simp [hA_pos.ne'])
        simpa [E, mul_zero, Real.exp_zero, sub_div] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hE_int
      have hmono_k : ∫ τ in (0 : ℝ)..r, (-K₀) * E τ ≤
          ∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ :=
        intervalIntegral.integral_mono_on hr.1 (hE_int.const_mul (-K₀)) (hKE_int r hr.1)
          fun τ hτ ↦ mul_le_mul_of_nonneg_right (hK_lower τ hτ.1) (Real.exp_pos _).le
      have hK_eval : ∫ τ in (0 : ℝ)..r, (-K₀) * E τ = -(K₀ / A) * (E r - 1) := by
        rw [intervalIntegral.integral_const_mul, hE_ftc]; ring
      have hEr_ge_one : 1 ≤ E r := Real.one_le_exp (mul_nonneg hA_pos.le hr.1)
      have hprod_le : (K₀ / A) * (E r - 1) ≤ E r :=
        (mul_le_mul_of_nonneg_right ((div_le_one hA_pos).mpr (by linarith))
          (by linarith)).trans (by linarith)
      linarith [hmono_k, hK_eval]
    have hint_outer_cont : ContinuousOn
        (fun r ↦ intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ))
        (uIcc 0 s) :=
      hΓc.mul (intervalIntegral.continuousOn_primitive_interval' (hKE_int s hs) left_mem_uIcc)
    have hsum_nonneg : 0 ≤
        (∫ r in (0 : ℝ)..s, intFactorGamma μ d η r * ((A + coeffGamma μ d η r) * E r)) +
          ∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ) := by
      rw [← intervalIntegral.integral_add hΓE_cont.intervalIntegrable
        hint_outer_cont.intervalIntegrable]
      refine intervalIntegral.integral_nonneg hs fun r hr ↦ ?_
      have hr0 : 0 ≤ r := hr.1
      have hγ_ge : 1 ≤ A + coeffGamma μ d η r := by
        have hdiv_ge : -d ≤ (μ - d) / (1 + r) := by
          rw [le_div_iff₀ (by linarith : 0 < 1 + r)]; nlinarith [hμ.le]
        rw [coeffGamma_def]; linarith [hK₀_ge_one, hη_pos]
      have hEr_pos : 0 < E r := Real.exp_pos _
      have h1 : E r ≤ (A + coeffGamma μ d η r) * E r := by nlinarith
      have h2 := hinner_bound r hr
      rw [← mul_add]
      exact mul_nonneg (intFactorGamma_nonneg μ d η (by linarith)) (by linarith [h1, h2])
    have hΓs_pos : 0 < intFactorGamma μ d η s := intFactorGamma_pos μ d η (by linarith)
    have hmul_s := mul_le_mul_of_nonneg_left (by linarith [hftc_E, hsum_nonneg] :
        1 ≤ intFactorGamma μ d η s * E s +
          ∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ))
      (inv_nonneg.mpr hΓs_pos.le)
    rwa [mul_one, mul_add, inv_mul_cancel_left₀ hΓs_pos.ne'] at hmul_s
  have hF_cont : ContinuousOn F (Ico 0 T) := continuousOn_of_hasDerivWithinAt_Ico hF_deriv
  have hKF_cont : ContinuousOn (fun τ ↦ kernelK μ ν d η τ * F τ) (Ico 0 T) :=
    ((continuousOn_kernelK_nonneg μ ν d η).mono Ico_subset_Ici_self).mul hF_cont
  have hKF_int : ∀ r ∈ Ico 0 T,
      IntervalIntegrable (fun τ ↦ kernelK μ ν d η τ * F τ) volume 0 r := fun r hr ↦
    (hKF_cont.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Ico_right hr.2)).intervalIntegrable
  have hpos_add : ∀ δ : ℝ, 0 < δ → 0 < F t + δ * E t := fun δ hδ ↦ by
    set Φ : ℝ → ℝ := fun s ↦ F s + δ * E s
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
      (hF_cont.mono (Icc_subset_Ico_right ht.2)).add (continuousOn_const.mul hE_cont.continuousOn)
    have hΦ0 : 0 < Φ 0 := by
      have hE0 : E 0 = 1 := by simp [E]
      dsimp only [Φ]; rw [hE0]; linarith
    have hvolt : ∀ s ∈ Icc 0 t,
        0 < Φ s + (intFactorGamma μ d η s)⁻¹ *
          ∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * Φ τ) := by
      intro s hs
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hvF := volterra_lower_bound_F hN_nonneg hN_int hF_deriv heq5bis hs_Ico
      have hΓs_pos : 0 < intFactorGamma μ d η s := intFactorGamma_pos μ d η (by linarith [hs.1])
      have hvF_nonneg : 0 ≤ F s + (intFactorGamma μ d η s)⁻¹ *
          ∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * F τ) := by
        have h1 : 0 ≤ F 0 / intFactorGamma μ d η s := div_nonneg hF0 hΓs_pos.le
        have h2 : 0 ≤ (ε * C₁ / intFactorGamma μ d η s) *
            ∫ r in (0 : ℝ)..s, intFactorGamma μ d η r :=
          mul_nonneg (div_nonneg hεC₁ hΓs_pos.le)
            (intervalIntegral.integral_nonneg hs.1 fun r hr ↦
              intFactorGamma_nonneg μ d η (by linarith [hr.1]))
        linarith
      have hvE : 0 < δ * (E s + (intFactorGamma μ d η s)⁻¹ *
          ∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ)) :=
        lt_of_lt_of_le (mul_pos hδ (inv_pos.mpr hΓs_pos))
          (mul_le_mul_of_nonneg_left (hE_volt s hs.1) hδ.le)
      have hΓc : ContinuousOn (intFactorGamma μ d η) (uIcc 0 s) := by
        rw [uIcc_of_le hs.1]
        exact (continuousOn_intFactorGamma_nonneg μ d η).mono Icc_subset_Ici_self
      have hinner_lin : ∀ r ∈ Icc 0 s,
          (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * Φ τ) =
            (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * F τ) +
              δ * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ) := fun r hr ↦ by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hKF_int r ⟨hr.1, hr.2.trans_lt hs_Ico.2⟩)
            ((hKE_int r hr.1).const_mul δ)]
        exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [Φ]; ring
      have houter_lin :
          (∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * Φ τ)) =
          (∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * F τ)) +
          δ * (∫ r in (0 : ℝ)..s,
            intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ)) := by
        have h1_cont : ContinuousOn
            (fun r ↦ ∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * F τ) (uIcc 0 s) := by
          rw [uIcc_of_le hs.1]
          exact (continuousOn_primitive_zero_Ico hKF_int).mono (Icc_subset_Ico_right hs_Ico.2)
        have h1_int : IntervalIntegrable
            (fun r ↦ intFactorGamma μ d η r * (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * F τ))
            volume 0 s := (hΓc.mul h1_cont).intervalIntegrable
        have h2_int : IntervalIntegrable
            (fun r ↦ δ * (intFactorGamma μ d η r *
              (∫ τ in (0 : ℝ)..r, kernelK μ ν d η τ * E τ))) volume 0 s :=
          (continuousOn_const.mul (hΓc.mul
            (intervalIntegral.continuousOn_primitive_interval'
              (hKE_int s hs.1) left_mem_uIcc))).intervalIntegrable
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1_int h2_int]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr; rw [hinner_lin r hr]; ring
      rw [houter_lin]
      have hΦs : Φ s = F s + δ * E s := rfl
      linarith [hvF_nonneg, hvE, hΦs]
    exact pos_of_volterra_strict_ineq ht.1 hμd hη hΦ_cont hΦ0 hvolt t ⟨ht.1, le_rfl⟩
  by_contra hnot
  push Not at hnot
  have hEt_pos : 0 < E t := Real.exp_pos _
  have hstrict := hpos_add (-F t / E t) (div_pos (neg_pos.mpr hnot) hEt_pos)
  rw [div_mul_cancel₀ _ hEt_pos.ne', add_neg_cancel] at hstrict
  exact lt_irrefl 0 hstrict

/-- Explicit first-order Volterra lower bound for $F(t)$ after dropping both the non-negative
nonlinear term $N \ge 0$ and the non-positive kernel term $\mathcal{K}_d^\eta(\tau) F(\tau) \le 0$.
-/
theorem first_functional_ge_integral_intFactorGamma {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaTilde d μ ν ≤ η)
    (hF0 : 0 ≤ F 0) (hεC₁ : 0 ≤ ε * C₁)
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    F 0 / intFactorGamma μ d η t +
        (ε * C₁ / intFactorGamma μ d η t) * (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) ≤
      F t := by
  have hF_nn : ∀ s ∈ Ico 0 T, 0 ≤ F s := fun s hs ↦
    first_functional_nonneg hμ hμd hη hF0 hεC₁ hN_nonneg hN_int hF_deriv heq5bis hs
  have hvolt := volterra_lower_bound_F hN_nonneg hN_int hF_deriv heq5bis ht
  have hterm_nonpos : (intFactorGamma μ d η t)⁻¹ *
      (∫ s in (0 : ℝ)..t,
        intFactorGamma μ d η s * (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (intFactorGamma_nonneg μ d η (by linarith [ht.1])))
      (intervalIntegral_nonpos ht.1 fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
        (intFactorGamma_nonneg μ d η (by linarith [hs.1]))
        (intervalIntegral_nonpos hs.1 fun τ hτ ↦ mul_nonpos_of_nonpos_of_nonneg
          (kernelK_nonpos hμd hη hτ.1) (hF_nn τ ⟨hτ.1, (hτ.2.trans hs.2).trans_lt ht.2⟩)))
  linarith

/-- Strict positivity $F(t) > 0$ on $[0, T)$ when $0 < \mu < d$,
$\tilde{\eta}(d, \mu, \nu) \le \eta$, $F(0) > 0$, and $\varepsilon C_1 \ge 0$. -/
theorem first_functional_pos_of_pos_init {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaTilde d μ ν ≤ η)
    (hF0 : 0 < F 0) (hεC₁ : 0 ≤ ε * C₁)
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < F t := by
  have hge := first_functional_ge_integral_intFactorGamma
    hμ hμd hη hF0.le hεC₁ hN_nonneg hN_int hF_deriv heq5bis ht
  have hΓt_pos : 0 < intFactorGamma μ d η t := intFactorGamma_pos μ d η (by linarith [ht.1])
  have hint_nn : 0 ≤ (ε * C₁ / intFactorGamma μ d η t) *
      (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) :=
    mul_nonneg (div_nonneg hεC₁ hΓt_pos.le)
      (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        intFactorGamma_nonneg μ d η (by linarith [hs.1]))
  linarith [div_pos hF0 hΓt_pos]

/-- Quantitative exponential-transient lower bound
$F(t) \ge \frac{\varepsilon C_0}{2\eta}(1 - e^{-\eta t})$ on $[0, T)$ when $0 < \mu < d$,
$\tilde{\eta}(d, \mu, \nu) \le \eta$, $\varepsilon > 0$, $0 \le C_0 \le C_1$, and $F(0) \ge 0$. -/
theorem first_functional_ge_one_sub_exp {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaTilde d μ ν ≤ η)
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hF0 : 0 ≤ F 0)
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (ε * C₀ / (2 * η)) * (1 - Real.exp (-η * t)) ≤ F t := by
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaTilde d μ ν).trans hη)
  have hge := first_functional_ge_integral_intFactorGamma
    hμ hμd hη hF0 (mul_nonneg hε.le (hC₀.trans hC₀C₁)) hN_nonneg hN_int hF_deriv heq5bis ht
  have hΓt_pos : 0 < intFactorGamma μ d η t := intFactorGamma_pos μ d η (by linarith [ht.1])
  have hΓ_cont := continuousOn_intFactorGamma_nonneg μ d η
  have hΓ_ht_cont : ContinuousOn (intFactorGamma μ d η) (uIcc (t / 2) t) := by
    rw [uIcc_of_le (by linarith [ht.1])]
    exact hΓ_cont.mono fun s hs ↦ by simp only [mem_Icc, mem_Ici] at hs ⊢; linarith [ht.1]
  have hint_ge_half : ∫ s in (t / 2)..t, intFactorGamma μ d η s ≤
      ∫ s in (0 : ℝ)..t, intFactorGamma μ d η s := by
    have h0h_cont : ContinuousOn (intFactorGamma μ d η) (uIcc 0 (t / 2)) := by
      rw [uIcc_of_le (by linarith [ht.1])]; exact hΓ_cont.mono Icc_subset_Ici_self
    have hsplit : (∫ s in (0 : ℝ)..(t / 2), intFactorGamma μ d η s) +
        (∫ s in (t / 2)..t, intFactorGamma μ d η s) =
          ∫ s in (0 : ℝ)..t, intFactorGamma μ d η s :=
      intervalIntegral.integral_add_adjacent_intervals
        h0h_cont.intervalIntegrable hΓ_ht_cont.intervalIntegrable
    have h0h_nn : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), intFactorGamma μ d η s :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) fun s hs ↦
        intFactorGamma_nonneg μ d η (by linarith [hs.1])
    linarith
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (2 * η * s)) volume (t / 2) t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hmono_rpow : (∫ s in (t / 2)..t, Real.exp (2 * η * s)) * (1 + t) ^ (μ - d) ≤
      ∫ s in (t / 2)..t, intFactorGamma μ d η s := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on (by linarith [ht.1])
      (hexp_int.mul_const _) hΓ_ht_cont.intervalIntegrable fun s hs ↦ ?_
    rw [intFactorGamma_def]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by linarith [ht.1, hs.1]) (by linarith [hs.2]) (by linarith)) (Real.exp_pos _).le
  have hexp_eval : ∫ s in (t / 2)..t, Real.exp (2 * η * s) =
      (Real.exp (2 * η * t) - Real.exp (η * t)) / (2 * η) := by
    have hderiv : ∀ s ∈ uIcc (t / 2) t,
        HasDerivAt (fun u ↦ Real.exp (2 * η * u) / (2 * η)) (Real.exp (2 * η * s)) s := fun s _ ↦ by
      have hed : HasDerivAt (fun u ↦ Real.exp (2 * η * u)) ((2 * η) * Real.exp (2 * η * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (2 * η)).exp
      refine (hed.div_const (2 * η)).congr_deriv ?_
      field_simp [hη_pos.ne']
    simpa [show 2 * η * (t / 2) = η * t by ring, sub_div] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hexp_int
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, intFactorGamma μ d η s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      intFactorGamma_nonneg μ d η (by linarith [hs.1])
  have hC₀_le : (ε * C₀ / intFactorGamma μ d η t) *
      (∫ s in (0 : ℝ)..t, intFactorGamma μ d η s) ≤ F t := by
    have hmul_le := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀C₁ hε.le) hΓt_pos.le) hint_nn
    linarith [div_nonneg hF0 hΓt_pos.le]
  have hlow_mul := mul_le_mul_of_nonneg_left (hmono_rpow.trans hint_ge_half)
    (div_nonneg (mul_nonneg hε.le hC₀) hΓt_pos.le)
  have hident : (ε * C₀ / intFactorGamma μ d η t) *
        (((Real.exp (2 * η * t) - Real.exp (η * t)) / (2 * η)) * (1 + t) ^ (μ - d)) =
      (ε * C₀ / (2 * η)) * (1 - Real.exp (-η * t)) := by
    have hrpow_pos : 0 < (1 + t) ^ (μ - d) := Real.rpow_pos_of_pos (by linarith [ht.1]) _
    have hexp_pos : 0 < Real.exp (η * t) := Real.exp_pos _
    have hexp2 : Real.exp (2 * η * t) = Real.exp (η * t) * Real.exp (η * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [intFactorGamma_def, hexp2, show -η * t = -(η * t) by ring, Real.exp_neg]
    field_simp [hrpow_pos.ne', hexp_pos.ne']
  rw [hexp_eval, hident] at hlow_mul
  exact hlow_mul.trans hC₀_le

/-- Coercive uniform lower bound $F(t) \ge \frac{C_0}{4\eta} \varepsilon$ on $[1, T)$ when
$0 < \mu < d$, $\tilde{\eta}(d, \mu, \nu) \le \eta$, $\varepsilon > 0$, $0 \le C_0 \le C_1$, and
$F(0) \ge 0$. -/
theorem first_functional_ge_const_on_Ico_one {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaTilde d μ ν ≤ η)
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hF0 : 0 ≤ F 0)
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 1 T) :
    (C₀ / (4 * η)) * ε ≤ F t := by
  have hge := first_functional_ge_one_sub_exp hμ hμd hη hε hC₀ hC₀C₁ hF0
    hN_nonneg hN_int hF_deriv heq5bis ⟨zero_le_one.trans ht.1, ht.2⟩
  have hη_ge2 : 2 ≤ η := (two_le_etaTilde d μ ν).trans hη
  have hexp_le : Real.exp (-η * t) ≤ 1 / 2 := by
    rw [show -η * t = -(η * t) by ring, Real.exp_neg]
    exact (inv_anti₀ zero_lt_two (by nlinarith [ht.1, Real.add_one_le_exp (η * t)])).trans_eq
      (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - Real.exp (-η * t))
    (div_nonneg (mul_nonneg hε.le hC₀) (by linarith) : 0 ≤ ε * C₀ / (2 * η))
  linarith [show (C₀ / (4 * η)) * ε = (ε * C₀ / (2 * η)) * (1 / 2) by ring]
end Papers.arxiv_2604_06478
