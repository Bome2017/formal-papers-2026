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
# Second-Order Shifted Integrating-Factor Estimates and Nonlinear Volterra Blow-Up

This module develops the second-order differential-integral comparison estimates and nonlinear
power-law lifespan bounds under standard Lean axioms for the scalar test-function functionals
associated with energy solutions of the scale-invariant damped wave equation with mass term.

Because an energy solution satisfies only $\partial_t u \in L^p_{\mathrm{loc}}(\mathbb{R}^n
\times (0, T))$, the nonlinear slice $N(t) = \int_{\mathbb{R}^n} |\partial_t u(x, t)|^p
\psi_d^\eta(x, t)\,dx$ is locally integrable rather than continuous in time, so $G(t)$ need not be
classically $C^1$. Both the shifted second-order balance and the nonlinear power-law comparison
are proved directly via weak line derivatives and interval-integral primitives without extra
smoothness hypotheses.

## Main declarations

* `Papers.arxiv_2604_06478.intFactorM`: second-order integrating factor
  $M(t) = (1 + t)^{\frac{3}{4}(\mu - d)} e^{\frac{3}{2} \eta t}$, exact shifted balance
  `intFactorM_mul_sub_eq_integral`, and coercive lower bounds for $G$
  (`second_functional_add_coeffGamma1_mul_ge`, `intFactorM_mul_sub_ge_integral`,
  `second_functional_nonneg`, `second_functional_ge_one_sub_exp`,
  `second_functional_ge_const_on_Ico_one`).
* `Papers.arxiv_2604_06478.functionalL`, `Papers.arxiv_2604_06478.functionalH`: auxiliary
  nonlinear integral functional $L_d^\eta(t)$ and comparison difference $\mathcal{H}_d^\eta(t) =
  G(t) - L_d^\eta(t)$, with monotonicity (`functionalH_ge_mul_ratio`) and coercivity
  `functionalL N C₀ ε t ≤ G t` on $[1, T)$ (`functionalL_le_second_functional`).
* `Papers.arxiv_2604_06478.lifespanThresholdEps0`,
  `Papers.arxiv_2604_06478.lifespanConstCd`: explicit small-data threshold $\varepsilon_0 > 0$
  and lifespan constant $C_d > 0$, weak chain-rule power-law integral inequalities
  (`functionalL_rpow_sub_ge`, `eps_rpow_neg_ge_growth`), and lifespan upper bounds
  (`lifespan_le_of_growth_bound`, `lifespan_upper_bound_of_functional_system`).

## Source correspondence

* `Hamza_ARxiv1.tex` (`arXiv:2604.06478`):
  * Section 3.3 (Lemma 3.5 `\label{F21}`, `\eqref{F1+bis}`–`\eqref{bb}`, lines 492–636):
    `intFactorM`, `intFactorM_mul_sub_eq_integral`, `second_functional_add_coeffGamma1_mul_ge`,
    `intFactorM_mul_sub_ge_integral`, `second_functional_nonneg`,
    `second_functional_ge_one_sub_exp`, `second_functional_ge_const_on_Ico_one`.
  * Section 4 (Proof of Theorem 2.2 `\label{blowup01}`, `\eqref{L1}`–`\eqref{ep0}`, lines
    650–728): `functionalL`, `functionalH`, `functionalH_ge_mul_ratio`,
    `functionalL_le_second_functional`, `functionalL_rpow_sub_ge`, `eps_rpow_neg_ge_growth`,
    `lifespanThresholdEps0`, `lifespanConstCd`, `lifespan_le_of_growth_bound`,
    `lifespan_upper_bound_of_functional_system`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06478

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-! ### Private one-dimensional calculus and primitive helpers -/

private lemma hasDerivAt_one_add_rpow_local (a : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ a) ((a / (1 + t)) * (1 + t) ^ a) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  refine (((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := a)
    (Or.inl h1t.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one h1t.ne']; ring

private lemma continuousOn_of_hasDerivWithinAt_Ico {F F' : ℝ → ℝ} {T : ℝ}
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ico 0 T) t) :
    ContinuousOn F (Ico 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt

private lemma hasDerivAt_of_hasDerivWithinAt_Ico {F F' : ℝ → ℝ} {T t : ℝ}
    (hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (F' s) (Ico 0 T) s) (ht : t ∈ Ioo 0 T) :
    HasDerivAt F (F' t) t :=
  (hderiv t (Ioo_subset_Ico_self ht)).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)

private lemma continuousOn_coeffGamma_Icc (μ d η : ℝ) {a b : ℝ} (ha : -1 < a) :
    ContinuousOn (coeffGamma μ d η) (Icc a b) := fun x hx ↦ by
  rw [funext (coeffGamma_def μ d η)]
  have h1x : 0 < 1 + x := by linarith [hx.1]
  exact (continuousAt_const.add (continuousAt_const.div
    (continuousAt_const.add continuousAt_id) (by dsimp; positivity))).continuousWithinAt

private lemma continuousOn_coeffGamma1_Icc (μ d η : ℝ) {a b : ℝ} (ha : -1 < a) :
    ContinuousOn (coeffGamma1 μ d η) (Icc a b) := fun _ hx ↦
  (hasDerivAt_coeffGamma1 μ d η (by linarith [hx.1])).continuousAt.continuousWithinAt

private lemma continuousOn_primitive_zero_Ico {h : ℝ → ℝ} {T : ℝ}
    (hh : ∀ t ∈ Ico 0 T, IntervalIntegrable h volume 0 t) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (Ico 0 T) := by
  intro t₀ ht₀
  set t₁ : ℝ := (t₀ + T) / 2
  have ht₁ : t₁ ∈ Ico 0 T :=
    ⟨by dsimp only [t₁]; linarith [ht₀.1, ht₀.2], by dsimp only [t₁]; linarith [ht₀.1, ht₀.2]⟩
  have ht₀_lt : t₀ < t₁ := by dsimp only [t₁]; linarith [ht₀.2]
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (Icc 0 t₁) := by
    simpa [uIcc_of_le ht₁.1] using
      intervalIntegral.continuousOn_primitive_interval' (hh t₁ ht₁) left_mem_uIcc
  have hmem : Icc 0 t₁ ∈ 𝓝[Ico 0 T] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio t₁, Iio_mem_nhds ht₀_lt, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  exact (hcont_Icc.continuousWithinAt ⟨ht₀.1, ht₀_lt.le⟩).mono_of_mem_nhdsWithin hmem

private lemma continuousOn_const_mul_primitive_zero {N : ℝ → ℝ} {T a b : ℝ} (c : ℝ)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t) (hsub : Icc a b ⊆ Ico 0 T) :
    ContinuousOn (fun t ↦ c * ∫ s in (0 : ℝ)..t, N s) (Icc a b) :=
  continuousOn_const.mul ((continuousOn_primitive_zero_Ico hN_int).mono hsub)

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
  rw [intervalIntegral.integral_neg] at h; linarith

private lemma mul_primitive_sub_eq_integral {a b : ℝ} (hab : a ≤ b) {φ φ' g : ℝ → ℝ}
    (hφ'_cont : ContinuousOn φ' (Icc a b)) (hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hg : IntervalIntegrable g volume a b) (c : ℝ) :
    φ b * (c + ∫ s in a..b, g s) - φ a * c =
      ∫ t in a..b, (φ' t * (c + ∫ s in a..t, g s) + φ t * g t) := by
  obtain ⟨ψ', hψ'_cont, hψ'_eq⟩ := ContinuousOn.exists_continuous_eqOn_Icc hφ'_cont
  set Ψ : ℝ → ℝ := fun t ↦ φ a + ∫ s in a..t, ψ' s
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (ψ' t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hψ'_cont.intervalIntegrable a t)
      hψ'_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hψ'_cont.continuousAt).const_add (φ a)
  have hΨ_diff : Differentiable ℝ Ψ := fun t ↦ (hΨ_deriv t).differentiableAt
  have hderiv_Ψ : deriv Ψ = ψ' := funext fun t ↦ (hΨ_deriv t).deriv
  have hΨ_eq : EqOn Ψ φ (Icc a b) := fun t ht ↦ by
    have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hφ_deriv s (hsub hs)) (hφ'_cont.mono hsub).intervalIntegrable
    calc Ψ t = φ a + ∫ s in a..t, ψ' s := rfl
      _ = φ a + ∫ s in a..t, φ' s := by rw [intervalIntegral.integral_congr (hψ'_eq.mono hsub)]
      _ = φ t := by linarith
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab
    (contDiff_one_iff_deriv.mpr ⟨hΨ_diff, by rw [hderiv_Ψ]; exact hψ'_cont⟩) hg
  simp only [smul_eq_mul] at hibp
  have hconst : ∫ t in a..b, deriv Ψ t * c = (Ψ b - Ψ a) * c := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hΨ_diff x) (by rw [hderiv_Ψ]; exact hψ'_cont.intervalIntegrable a b)]
  have hP_cont : ContinuousOn (fun t ↦ c + ∫ s in a..t, g s) (uIcc a b) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc)
  have hφ_cont : ContinuousOn φ (uIcc a b) := by
    rw [uIcc_of_le hab]; exact fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_uIcc : ContinuousOn φ' (uIcc a b) := by rwa [uIcc_of_le hab]
  have h1_int : IntervalIntegrable (fun t ↦ deriv Ψ t * c) volume a b := by
    rw [hderiv_Ψ]; exact (hψ'_cont.mul continuous_const).intervalIntegrable a b
  have h2_int : IntervalIntegrable (fun t ↦ deriv Ψ t * ∫ s in a..t, g s) volume a b := by
    rw [hderiv_Ψ]
    exact (hψ'_cont.continuousOn.mul
      (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc)).intervalIntegrable
  have hInt1_eq : (∫ t in a..b, φ' t * (c + ∫ s in a..t, g s)) =
      (∫ t in a..b, deriv Ψ t * c) + ∫ t in a..b, deriv Ψ t * ∫ s in a..t, g s := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht; rw [hderiv_Ψ, hψ'_eq ht]; ring
  have hInt2_eq : (∫ t in a..b, φ t * g t) = ∫ t in a..b, Ψ t * g t :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hab] at ht; rw [hΨ_eq ht]
  have h1_phi : IntervalIntegrable (fun t ↦ φ' t * (c + ∫ s in a..t, g s)) volume a b :=
    (hφ'_uIcc.mul hP_cont).intervalIntegrable
  rw [intervalIntegral.integral_add h1_phi (hg.continuousOn_mul hφ_cont),
    hInt1_eq, hInt2_eq, hconst, hibp, hΨ_eq ⟨hab, le_rfl⟩, hΨ_eq ⟨le_rfl, hab⟩]; ring

/-! ### Second-order integrating factor `intFactorM` -/

/-- Second-order integrating factor
$M(t) = (1 + t)^{\frac{3}{4}(\mu - d)} e^{\frac{3}{2}\eta t}$. -/
@[expose] def intFactorM (μ d η t : ℝ) : ℝ :=
  (1 + t) ^ ((3 / 4 : ℝ) * (μ - d)) * Real.exp ((3 / 2 : ℝ) * η * t)

/-- Definitional unfolding of `intFactorM`. -/
@[simp, grind =]
theorem intFactorM_def (μ d η t : ℝ) :
    intFactorM μ d η t = (1 + t) ^ ((3 / 4 : ℝ) * (μ - d)) * Real.exp ((3 / 2 : ℝ) * η * t) :=
  rfl

/-- Initial value $M(0) = 1$. -/
@[grind =]
theorem intFactorM_zero (μ d η : ℝ) : intFactorM μ d η 0 = 1 := by simp [intFactorM]

/-- Strict positivity of `intFactorM μ d η t` for $t > -1$. -/
theorem intFactorM_pos (μ d η : ℝ) {t : ℝ} (ht : -1 < t) : 0 < intFactorM μ d η t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

/-- Nonnegativity of `intFactorM μ d η t` for $t > -1$. -/
theorem intFactorM_nonneg (μ d η : ℝ) {t : ℝ} (ht : -1 < t) : 0 ≤ intFactorM μ d η t :=
  (intFactorM_pos μ d η ht).le

/-- Nonvanishing of `intFactorM μ d η t` for $t > -1$. -/
theorem intFactorM_ne_zero (μ d η : ℝ) {t : ℝ} (ht : -1 < t) : intFactorM μ d η t ≠ 0 :=
  (intFactorM_pos μ d η ht).ne'

/-- Pointwise smoothness of `intFactorM μ d η` at any $t > -1$. -/
theorem contDiffAt_intFactorM (μ d η : ℝ) {t : ℝ} (ht : -1 < t) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (intFactorM μ d η) t :=
  ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by dsimp only [id]; linarith)).mul
    (Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_id))

/-- Continuity of `intFactorM μ d η` on $[0, \infty)$. -/
theorem continuousOn_intFactorM_nonneg (μ d η : ℝ) : ContinuousOn (intFactorM μ d η) (Ici 0) :=
  fun _ ht ↦
    (contDiffAt_intFactorM μ d η (k := 0) (by simp only [mem_Ici] at ht; linarith)).continuousAt
      |>.continuousWithinAt

/-- Exact derivative $M'(t) = \frac{3 \gamma(t)}{4} M(t)$ for $t > -1$. -/
theorem hasDerivAt_intFactorM (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (intFactorM μ d η) ((3 * coeffGamma μ d η t / 4) * intFactorM μ d η t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((3 / 2 : ℝ) * η * s))
      (((3 / 2 : ℝ) * η) * Real.exp ((3 / 2 : ℝ) * η * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ((3 / 2 : ℝ) * η)).exp
  refine ((hasDerivAt_one_add_rpow_local ((3 / 4 : ℝ) * (μ - d)) ht).mul hexp).congr_deriv ?_
  simp only [intFactorM_def, coeffGamma_def]; ring

/-- `deriv` form of the first derivative of `intFactorM` for $t > -1$. -/
theorem deriv_intFactorM (μ d η : ℝ) {t : ℝ} (ht : -1 < t) :
    deriv (intFactorM μ d η) t = (3 * coeffGamma μ d η t / 4) * intFactorM μ d η t :=
  (hasDerivAt_intFactorM μ d η ht).deriv

private lemma intFactorM_mul_primitive_sub (μ d η : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) (c : ℝ) :
    intFactorM μ d η b * (c + ∫ s in a..b, g s) - intFactorM μ d η a * c =
      ∫ t in a..b,
        ((3 * coeffGamma μ d η t / 4) * intFactorM μ d η t * (c + ∫ s in a..t, g s) +
          intFactorM μ d η t * g t) :=
  mul_primitive_sub_eq_integral hab
    (((continuousOn_const.mul (continuousOn_coeffGamma_Icc μ d η (by linarith))).div_const 4).mul
      ((continuousOn_intFactorM_nonneg μ d η).mono fun _ hs ↦ ha.trans hs.1))
    (fun s hs ↦ hasDerivAt_intFactorM μ d η (by linarith [hs.1])) hg c

private lemma intervalIntegrable_intFactorM_mul_add (μ d η : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {N R : ℝ → ℝ} (hN : IntervalIntegrable N volume a b)
    (hR : ContinuousOn R (Icc a b)) :
    IntervalIntegrable (fun t ↦ intFactorM μ d η t * (N t + R t)) volume a b := by
  have hM_u : ContinuousOn (intFactorM μ d η) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact (continuousOn_intFactorM_nonneg μ d η).mono fun _ hs ↦ ha.trans hs.1
  have hR_u : ContinuousOn R (uIcc a b) := by rwa [uIcc_of_le hab]
  have heq : (fun t ↦ intFactorM μ d η t * (N t + R t)) =
      fun t ↦ intFactorM μ d η t * N t + intFactorM μ d η t * R t := by ext t; ring
  rw [heq]; exact (hN.continuousOn_mul hM_u).add ((hM_u.mul hR_u).intervalIntegrable)

private lemma intervalIntegrable_intFactorM_mul_add3 (μ d η : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {N R₁ R₂ : ℝ → ℝ} (hN : IntervalIntegrable N volume a b)
    (hR₁ : ContinuousOn R₁ (Icc a b)) (hR₂ : ContinuousOn R₂ (Icc a b)) :
    IntervalIntegrable (fun t ↦ intFactorM μ d η t * (N t + R₁ t + R₂ t)) volume a b := by
  have heq : (fun t ↦ intFactorM μ d η t * (N t + R₁ t + R₂ t)) =
      fun t ↦ intFactorM μ d η t * (N t + (R₁ t + R₂ t)) := by ext t; ring
  rw [heq]; exact intervalIntegrable_intFactorM_mul_add μ d η ha hab hN (hR₁.add hR₂)

/-! ### Exact shifted integrating-factor balance (`\eqref{G2+bis3}`) -/

/-- Exact integrated shifted ODE balance on $[a, b] \subseteq [0, T)$ without assuming $C^1$
regularity of $G$. -/
theorem intFactorM_mul_sub_eq_integral {μ ν d η ε C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T,
      G t + coeffGamma1 μ d η t * F t + (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) =
        (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {a b : ℝ} (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T) (hab : a ≤ b) :
    intFactorM μ d η b * G b - intFactorM μ d η a * G a =
      ∫ t in a..b, intFactorM μ d η t *
        (N t + coeffLambda μ ν d η t * F t +
          (η / 2 - (μ + d) / (4 * (1 + t))) * (G t + coeffGamma1 μ d η t * F t)) := by
  have hF_c := continuousOn_of_hasDerivWithinAt_Ico hF_deriv
  have hG_c := continuousOn_G_of_eq5bis hF_c hN_int heq5bis
  have hsub_ab : Icc a b ⊆ Ico 0 T := fun _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩
  have hM_c : ContinuousOn (intFactorM μ d η) (Icc a b) :=
    (continuousOn_intFactorM_nonneg μ d η).mono fun _ hs ↦ ha.1.trans hs.1
  have hγ_c := continuousOn_coeffGamma_Icc μ d η (a := a) (b := b) (by linarith [ha.1])
  have hγ1_c := continuousOn_coeffGamma1_Icc μ d η (a := a) (b := b) (by linarith [ha.1])
  have hKF_c : ContinuousOn (fun s ↦ kernelK μ ν d η s * F s) (Ico 0 T) :=
    ((continuousOn_kernelK_nonneg μ ν d η).mono Ico_subset_Ici_self).mul hF_c
  have hg_0b : IntervalIntegrable (fun s ↦ N s - kernelK μ ν d η s * F s) volume 0 b :=
    (hN_int b hb).sub
      ((hKF_c.mono (by rw [uIcc_of_le hb.1]; exact Icc_subset_Ico_right hb.2)).intervalIntegrable)
  have hg_ab : IntervalIntegrable (fun s ↦ N s - kernelK μ ν d η s * F s) volume a b :=
    hg_0b.mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le hb.1]; exact Icc_subset_Icc_left (b := b) ha.1)
  set c : ℝ := ε * C₁ + ∫ s in (0 : ℝ)..a, (N s - kernelK μ ν d η s * F s)
  have hP_eq : ∀ t ∈ Icc a b,
      c + (∫ s in a..t, (N s - kernelK μ ν d η s * F s)) = G t + coeffGamma1 μ d η t * F t := by
    intro t ht
    have hg_0a := hg_0b.mono_set
      (by rw [uIcc_of_le ha.1, uIcc_of_le hb.1]; exact Icc_subset_Icc_right hab)
    have hg_at := hg_ab.mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    have hK_0t : IntervalIntegrable (fun s ↦ kernelK μ ν d η s * F s) volume 0 t :=
      (hKF_c.mono (by
        rw [uIcc_of_le (ha.1.trans ht.1)]
        exact Icc_subset_Ico_right (ht.2.trans_lt hb.2))).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hg_0a hg_at
    have hsub_int := intervalIntegral.integral_sub (hN_int t (hsub_ab ht)) hK_0t
    have heq := heq5bis t (hsub_ab ht); dsimp only [c]; linarith
  have hprim := intFactorM_mul_primitive_sub μ d η ha.1 hab hg_ab c
  set Φ₂' : ℝ → ℝ := fun s ↦ intFactorM μ d η s *
    ((3 * coeffGamma μ d η s / 4) * (coeffGamma1 μ d η s * F s) +
      (-(2 * μ - d) / (2 * (1 + s) ^ 2)) * F s +
      coeffGamma1 μ d η s * (G s + (d / (2 * (1 + s)) - η) * F s))
  have hΦ₂'_c : ContinuousOn Φ₂' (Icc a b) := by
    have hinv_c : ContinuousOn (fun s : ℝ ↦ -(2 * μ - d) / (2 * (1 + s) ^ 2)) (Icc a b) :=
      fun x hx ↦ by
        have h1x : 0 < 1 + x := by linarith [ha.1, hx.1]
        exact (continuousAt_const.div (continuousAt_const.mul
          ((continuousAt_const.add continuousAt_id).pow 2))
          (by dsimp; positivity)).continuousWithinAt
    have hlin_c : ContinuousOn (fun s : ℝ ↦ d / (2 * (1 + s)) - η) (Icc a b) :=
      fun x hx ↦ by
        have h1x : 0 < 1 + x := by linarith [ha.1, hx.1]
        exact ((continuousAt_const.div (continuousAt_const.mul
          (continuousAt_const.add continuousAt_id)) (by dsimp; positivity)).sub
          continuousAt_const).continuousWithinAt
    exact hM_c.mul (((((continuousOn_const.mul hγ_c).div_const 4).mul
      (hγ1_c.mul (hF_c.mono hsub_ab))).add (hinv_c.mul (hF_c.mono hsub_ab))).add
      (hγ1_c.mul ((hG_c.mono hsub_ab).add (hlin_c.mul (hF_c.mono hsub_ab)))))
  have hΦ₂'_u : ContinuousOn Φ₂' (uIcc a b) := by rwa [uIcc_of_le hab]
  have hΦ₂'_int : IntervalIntegrable Φ₂' volume a b := hΦ₂'_u.intervalIntegrable
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hM_c.mul (hγ1_c.mul (hF_c.mono hsub_ab)))
    (fun s hs ↦ (((hasDerivAt_intFactorM μ d η (by linarith [ha.1, hs.1])).mul
      ((hasDerivAt_coeffGamma1 μ d η (by linarith [ha.1, hs.1])).mul
        (hasDerivAt_of_hasDerivWithinAt_Ico hF_deriv
          ⟨ha.1.trans_lt hs.1, hs.2.trans hb.2⟩)))).congr_deriv
      (by dsimp only [Φ₂', Pi.mul_apply]; ring))
    hΦ₂'_int
  simp only [Pi.mul_apply] at hftc2
  have hint1 : IntervalIntegrable
      (fun t ↦ (3 * coeffGamma μ d η t / 4) * intFactorM μ d η t *
        (c + ∫ s in a..t, (N s - kernelK μ ν d η s * F s)) +
        intFactorM μ d η t * (N t - kernelK μ ν d η t * F t)) volume a b := by
    have hP_u : ContinuousOn
        (fun t ↦ c + ∫ s in a..t, (N s - kernelK μ ν d η s * F s)) (uIcc a b) :=
      continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' hg_ab left_mem_uIcc)
    have hM'_u : ContinuousOn
        (fun t ↦ (3 * coeffGamma μ d η t / 4) * intFactorM μ d η t) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact ((continuousOn_const.mul hγ_c).div_const 4).mul hM_c
    have hM_u : ContinuousOn (intFactorM μ d η) (uIcc a b) := by rwa [uIcc_of_le hab]
    exact ((hM'_u.mul hP_u).intervalIntegrable).add (hg_ab.continuousOn_mul hM_u)
  have hPa := hP_eq a ⟨le_rfl, hab⟩; have hPb := hP_eq b ⟨hab, le_rfl⟩
  rw [intervalIntegral.integral_same] at hPa
  have hlhs_eq : intFactorM μ d η b * G b - intFactorM μ d η a * G a =
      (intFactorM μ d η b * (c + ∫ s in a..b, (N s - kernelK μ ν d η s * F s)) -
        intFactorM μ d η a * c) -
      (intFactorM μ d η b * (coeffGamma1 μ d η b * F b) -
        intFactorM μ d η a * (coeffGamma1 μ d η a * F a)) := by
    rw [hPb]; linear_combination intFactorM μ d η a * hPa
  rw [hlhs_eq, hprim, ← hftc2, ← intervalIntegral.integral_sub hint1 hΦ₂'_int]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  set rhsF : ℝ := ((η - d / (2 * (1 + t))) * coeffGamma1 μ d η t +
    (2 * μ - d) / (2 * (1 + t) ^ 2) - kernelK μ ν d η t) * F t
  have hreorg := shifted_ode_reorganization μ ν d η t 0 (G t) (F t)
    (coeffGamma1 μ d η t * G t - rhsF) (by ring)
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ha.1, ht.1]
  have halg : (3 * coeffGamma μ d η t / 4) * (G t + coeffGamma1 μ d η t * F t) +
      (N t - kernelK μ ν d η t * F t) -
      ((3 * coeffGamma μ d η t / 4) * (coeffGamma1 μ d η t * F t) +
        (-(2 * μ - d) / (2 * (1 + t) ^ 2)) * F t +
        coeffGamma1 μ d η t * (G t + (d / (2 * (1 + t)) - η) * F t)) =
      N t + coeffLambda μ ν d η t * F t +
        (η / 2 - (μ + d) / (4 * (1 + t))) * (G t + coeffGamma1 μ d η t * F t) := by
    have hdiff_id : (3 * coeffGamma μ d η t / 4) * (G t + coeffGamma1 μ d η t * F t) +
        (N t - kernelK μ ν d η t * F t) -
        ((3 * coeffGamma μ d η t / 4) * (coeffGamma1 μ d η t * F t) +
          (-(2 * μ - d) / (2 * (1 + t) ^ 2)) * F t +
          coeffGamma1 μ d η t * (G t + (d / (2 * (1 + t)) - η) * F t)) =
        (0 + (3 * coeffGamma μ d η t / 4) * G t) - (coeffGamma1 μ d η t * G t - rhsF) + N t := by
      dsimp only [rhsF]; field_simp [h1t]; ring
    linarith [hdiff_id, hreorg]
  calc (3 * coeffGamma μ d η t / 4) * intFactorM μ d η t *
        (c + ∫ s in a..t, (N s - kernelK μ ν d η s * F s)) +
        intFactorM μ d η t * (N t - kernelK μ ν d η t * F t) - Φ₂' t
      = intFactorM μ d η t *
          ((3 * coeffGamma μ d η t / 4) * (G t + coeffGamma1 μ d η t * F t) +
            (N t - kernelK μ ν d η t * F t) -
            ((3 * coeffGamma μ d η t / 4) * (coeffGamma1 μ d η t * F t) +
              (-(2 * μ - d) / (2 * (1 + t) ^ 2)) * F t +
              coeffGamma1 μ d η t * (G t + (d / (2 * (1 + t)) - η) * F t))) := by
        rw [hP_eq t ht]; dsimp only [Φ₂']; ring
    _ = _ := by rw [halg]

/-! ### Lower bounds for the second functional `G` (Lemma 3.5 `\label{F21}`) -/

/-- Volterra lower bound for $G + \gamma_1 F$ on $[0, T)$ when $0 < \mu < d$,
$\eta_1(d, \mu, \nu) \le \eta$, $C_0 \le C_1$, $0 \le \varepsilon$, and $F \ge 0$ on $[0, T)$:
$\int_0^t N(s)\,ds + \varepsilon C_0 \le G(t) + \gamma_1(t) F(t)$. -/
theorem second_functional_add_coeffGamma1_mul_ge {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ s in (0 : ℝ)..t, N s) + ε * C₀ ≤ G t + coeffGamma1 μ d η t * F t := by
  have hK_nonpos : ∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s ≤ 0 :=
    intervalIntegral_nonpos ht.1 fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg
        (kernelK_nonpos hμd ((etaTilde_le_etaOne hμ hμd ν).trans hη) hs.1)
        (hF_nonneg s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hεC : ε * C₀ ≤ ε * C₁ := mul_le_mul_of_nonneg_left hC₀C₁ hε
  linarith [heq5bis t ht]

/-- Integrated shifted second-order differential inequality on $[a, b] \subseteq [0, T)$:
when $0 < \mu < d$, $\eta_1(d, \mu, \nu) \le \eta$, $0 \le C_0 \le C_1$, $0 \le \varepsilon$,
and $F, N \ge 0$ on $[0, T)$,
$$\int_a^b M(t)\Big(N(t) + \frac{\eta}{4}\int_0^t N(s)\,ds + \frac{\eta \varepsilon}{4}C_0\Big)\,dt
  \le M(b)G(b) - M(a)G(a).$$ -/
theorem intFactorM_mul_sub_ge_integral {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {a b : ℝ} (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T) (hab : a ≤ b) :
    ∫ t in a..b, intFactorM μ d η t *
        (N t + (η / 4) * (∫ s in (0 : ℝ)..t, N s) + (η * ε / 4) * C₀) ≤
      intFactorM μ d η b * G b - intFactorM μ d η a * G a := by
  rw [intFactorM_mul_sub_eq_integral hN_int hF_deriv heq5bis ha hb hab]
  have hF_c := continuousOn_of_hasDerivWithinAt_Ico hF_deriv
  have hG_c := continuousOn_G_of_eq5bis hF_c hN_int heq5bis
  have hsub_ab : Icc a b ⊆ Ico 0 T := fun _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩
  have hN_ab : IntervalIntegrable N volume a b :=
    (hN_int b hb).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le hb.1]; exact Icc_subset_Icc_left (b := b) ha.1)
  have hint_lo := intervalIntegrable_intFactorM_mul_add3 μ d η ha.1 hab hN_ab
    (continuousOn_const_mul_primitive_zero (η / 4) hN_int hsub_ab)
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (η * ε / 4) * C₀) (Icc a b))
  have hlam_c : ContinuousOn (coeffLambda μ ν d η) (Icc a b) := fun x hx ↦ by
    rw [funext (coeffLambda_def μ ν d η)]
    have h1x : 0 < 1 + x := by linarith [ha.1, hx.1]
    exact (((continuousAt_const.add ((continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (by dsimp; positivity)).mul continuousAt_const)).sub
      (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
      (by dsimp; positivity))).sub
      (continuousAt_const.div (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).pow 2))
      (by dsimp; positivity))).continuousWithinAt
  have hsig_c : ContinuousOn (fun t : ℝ ↦ η / 2 - (μ + d) / (4 * (1 + t))) (Icc a b) :=
    fun x hx ↦ by
      have h1x : 0 < 1 + x := by linarith [ha.1, hx.1]
      exact (continuousAt_const.sub (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
        (by dsimp; positivity))).continuousWithinAt
  have hint_hi := intervalIntegrable_intFactorM_mul_add3 μ d η ha.1 hab hN_ab
    (hlam_c.mul (hF_c.mono hsub_ab))
    (hsig_c.mul ((hG_c.mono hsub_ab).add
      ((continuousOn_coeffGamma1_Icc μ d η (by linarith [ha.1])).mul (hF_c.mono hsub_ab))))
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaOne hμ hμd ν).trans hη)
  refine intervalIntegral.integral_mono_on hab hint_lo hint_hi fun t ht ↦ ?_
  have ht_Ico : t ∈ Ico 0 T := hsub_ab ht
  have hlamF : 0 ≤ coeffLambda μ ν d η t * F t :=
    mul_nonneg (coeffLambda_nonneg_of_etaOne hμ hμd hη ht_Ico.1) (hF_nonneg t ht_Ico)
  have hIN_nn : 0 ≤ ∫ s in (0 : ℝ)..t, N s :=
    intervalIntegral.integral_nonneg ht_Ico.1 fun s hs ↦ hN_nonneg s ⟨hs.1, hs.2.trans_lt ht_Ico.2⟩
  have hsig_ge : η / 4 ≤ η / 2 - (μ + d) / (4 * (1 + t)) :=
    div_four_le_sigma_factor hμ hμd ((add_le_etaOne hμ hμd ν).trans hη) ht_Ico.1
  have hsig_prod := mul_le_mul hsig_ge
    (second_functional_add_coeffGamma1_mul_ge hμ hμd hη hC₀C₁ hε hF_nonneg heq5bis ht_Ico)
    (add_nonneg hIN_nn (mul_nonneg hε hC₀)) (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (intFactorM_nonneg μ d η (by linarith [ht_Ico.1]))
  linarith

/-- Nonnegativity $0 \le G(t)$ for all $t \in [0, T)$ when $0 < \mu < d$,
$\eta_1(d, \mu, \nu) \le \eta$, $0 \le G(0)$, $0 \le C_0 \le C_1$, $0 \le \varepsilon$, and
$F, N \ge 0$ satisfy the Volterra balance. -/
theorem second_functional_nonneg {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ G t := by
  have hge := intFactorM_mul_sub_ge_integral hμ hμd hη hC₀ hC₀C₁ hε
    hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
  rw [intFactorM_zero, one_mul] at hge
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaOne hμ hμd ν).trans hη)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, intFactorM μ d η s *
      (N s + (η / 4) * (∫ τ in (0 : ℝ)..s, N τ) + (η * ε / 4) * C₀) := by
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
    have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hIN_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, N τ :=
      intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦ hN_nonneg τ ⟨hτ.1, hτ.2.trans_lt hs_Ico.2⟩
    have hNs := hN_nonneg s hs_Ico
    refine mul_nonneg (intFactorM_nonneg μ d η (by linarith [hs.1])) ?_
    have h1 : 0 ≤ (η / 4) * ∫ τ in (0 : ℝ)..s, N τ := by positivity
    have h2 : 0 ≤ (η * ε / 4) * C₀ := mul_nonneg (by positivity) hC₀
    linarith
  exact nonneg_of_mul_nonneg_right (by linarith) (intFactorM_pos μ d η (by linarith [ht.1]))

/-- Exponential lower bound $\frac{\varepsilon C_0}{6}(1 - e^{-3\eta t / 4}) \le G(t)$ for all
$t \in [0, T)$ when $0 < \mu < d$, $\eta_1(d, \mu, \nu) \le \eta$, $0 \le G(0)$,
$0 \le C_0 \le C_1$, $0 \le \varepsilon$, and $F, N \ge 0$ satisfy the Volterra balance. -/
theorem second_functional_ge_one_sub_exp {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (ε * C₀ / 6) * (1 - Real.exp (-(3 * η * t / 4))) ≤ G t := by
  have hge := intFactorM_mul_sub_ge_integral hμ hμd hη hC₀ hC₀C₁ hε
    hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
  rw [intFactorM_zero, one_mul] at hge
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaOne hμ hμd ν).trans hη)
  have hM_u : ContinuousOn (intFactorM μ d η) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]; exact (continuousOn_intFactorM_nonneg μ d η).mono Icc_subset_Ici_self
  have hint_full := intervalIntegrable_intFactorM_mul_add3 μ d η le_rfl ht.1 (hN_int t ht)
    (continuousOn_const_mul_primitive_zero (η / 4) hN_int (Icc_subset_Ico_right ht.2))
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (η * ε / 4) * C₀) (Icc 0 t))
  have hdrop_N : ((η * ε / 4) * C₀) * (∫ s in (0 : ℝ)..t, intFactorM μ d η s) ≤
      intFactorM μ d η t * G t := by
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((hM_u.mul_const ((η * ε / 4) * C₀)).intervalIntegrable) hint_full fun s hs ↦ by
        have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hIN_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, N τ :=
          intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
            hN_nonneg τ ⟨hτ.1, hτ.2.trans_lt hs_Ico.2⟩
        have hNs := hN_nonneg s hs_Ico
        refine mul_le_mul_of_nonneg_left ?_ (intFactorM_nonneg μ d η (by linarith [hs.1]))
        have h1 : 0 ≤ (η / 4) * ∫ τ in (0 : ℝ)..s, N τ := by positivity
        exact le_add_of_nonneg_of_le (add_nonneg hNs h1) le_rfl
    rw [intervalIntegral.integral_mul_const, mul_comm] at hmono; linarith
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp ((3 / 2 : ℝ) * η * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hrpow_le : (1 + t) ^ ((3 / 4 : ℝ) * (μ - d)) *
      (∫ s in (0 : ℝ)..t, Real.exp ((3 / 2 : ℝ) * η * s)) ≤
      ∫ s in (0 : ℝ)..t, intFactorM μ d η s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      ((continuous_const.mul hexp_cont).intervalIntegrable 0 t)
      hM_u.intervalIntegrable fun s hs ↦ ?_
    rw [intFactorM_def]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs.2]) (by linarith))
      (Real.exp_pos _).le
  have hhalf_le : ∫ s in (t / 2)..t, Real.exp ((3 / 2 : ℝ) * η * s) ≤
      ∫ s in (0 : ℝ)..t, Real.exp ((3 / 2 : ℝ) * η * s) :=
    intervalIntegral.integral_mono_interval (by linarith [ht.1]) (by linarith [ht.1]) le_rfl
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hexp_cont.intervalIntegrable 0 t)
  have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((3 / 2 : ℝ) * η * τ))
          (((3 / 2 : ℝ) * η) * Real.exp ((3 / 2 : ℝ) * η * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul ((3 / 2 : ℝ) * η)).exp
      exact (hexp.const_mul (2 / (3 * η))).congr_deriv (by field_simp [hη_pos.ne']))
    (hexp_cont.intervalIntegrable (t / 2) t)
  have hftc_val : ∫ s in (t / 2)..t, Real.exp ((3 / 2 : ℝ) * η * s) =
      (2 / (3 * η)) * Real.exp ((3 / 2 : ℝ) * η * t) * (1 - Real.exp (-(3 * η * t / 4))) := by
    have hexp_split : Real.exp ((3 / 2 : ℝ) * η * (t / 2)) =
        Real.exp ((3 / 2 : ℝ) * η * t) * Real.exp (-(3 * η * t / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hftc_exp, hexp_split]; ring
  have h1 := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hhalf_le
      (Real.rpow_pos_of_pos (by linarith [ht.1]) _).le).trans hrpow_le)
    (mul_nonneg (by positivity) hC₀)).trans hdrop_N
  rw [hftc_val] at h1
  have hprod_le : ((ε * C₀ / 6) * (1 - Real.exp (-(3 * η * t / 4)))) * intFactorM μ d η t ≤
      G t * intFactorM μ d η t := by
    calc ((ε * C₀ / 6) * (1 - Real.exp (-(3 * η * t / 4)))) * intFactorM μ d η t
        = ((η * ε / 4) * C₀) * ((1 + t) ^ ((3 / 4 : ℝ) * (μ - d)) *
            ((2 / (3 * η)) * Real.exp ((3 / 2 : ℝ) * η * t) *
              (1 - Real.exp (-(3 * η * t / 4))))) := by
            rw [intFactorM_def]; field_simp [hη_pos.ne']; ring
      _ ≤ intFactorM μ d η t * G t := h1
      _ = G t * intFactorM μ d η t := mul_comm _ _
  exact le_of_mul_le_mul_right hprod_le (intFactorM_pos μ d η (by linarith [ht.1]))

/-- Uniform coercive lower bound $\frac{C_0}{18} \varepsilon \le G(t)$ for all $t \in [1, T)$ when
$0 < \mu < d$, $\eta_1(d, \mu, \nu) \le \eta$, $0 \le G(0)$, $0 \le C_0 \le C_1$,
$0 \le \varepsilon$, and $F, N \ge 0$ satisfy the Volterra balance. -/
theorem second_functional_ge_const_on_Ico_one {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 1 T) :
    (C₀ / 18) * ε ≤ G t := by
  have hge := second_functional_ge_one_sub_exp hμ hμd hη hG0 hC₀ hC₀C₁ hε
    hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ⟨zero_le_one.trans ht.1, ht.2⟩
  have h2η : 2 ≤ η := (two_le_etaOne hμ hμd ν).trans hη
  have harg : 3 / 2 ≤ 3 * η * t / 4 := by nlinarith [ht.1]
  have hexp_le : Real.exp (-(3 * η * t / 4)) ≤ 2 / 3 := by
    rw [Real.exp_neg]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith [Real.add_one_le_exp (3 * η * t / 4)] : (3 / 2 : ℝ) ≤ Real.exp (3 * η * t / 4))]
  have hstep : (C₀ / 18) * ε ≤ (ε * C₀ / 6) * (1 - Real.exp (-(3 * η * t / 4))) := by
    rw [show (C₀ / 18) * ε = (ε * C₀ / 6) * (1 - 2 / 3) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg hε hC₀) (by norm_num))
  exact hstep.trans hge

/-! ### Nonlinear functionals `functionalL`, `functionalH`, and lifespan upper bounds -/

/-- Auxiliary nonlinear integral functional
$L_d^\eta(t) := \frac{1}{8} \int_1^t N(s)\, ds + \frac{C_0 \varepsilon}{24}$. -/
@[expose] def functionalL (N : ℝ → ℝ) (C₀ ε t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (∫ s in (1 : ℝ)..t, N s) + C₀ * ε / 24

/-- Definitional unfolding of `functionalL`. -/
@[simp, grind =]
theorem functionalL_def (N : ℝ → ℝ) (C₀ ε t : ℝ) :
    functionalL N C₀ ε t = (1 / 8 : ℝ) * (∫ s in (1 : ℝ)..t, N s) + C₀ * ε / 24 := rfl

/-- Initial value $L_d^\eta(1) = \frac{C_0 \varepsilon}{24}$. -/
@[grind =]
theorem functionalL_one (N : ℝ → ℝ) (C₀ ε : ℝ) :
    functionalL N C₀ ε 1 = C₀ * ε / 24 := by simp [functionalL]

/-- Strict positivity $0 < L_d^\eta(t)$ on $[1, T)$ whenever $0 < C_0$, $0 < \varepsilon$, and
$N \ge 0$. -/
theorem functionalL_pos {N : ℝ → ℝ} {C₀ ε T t : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s) (ht : t ∈ Ico 1 T) :
    0 < functionalL N C₀ ε t := by
  have hint_nn : 0 ≤ ∫ s in (1 : ℝ)..t, N s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      hN_nonneg s ⟨zero_le_one.trans hs.1, hs.2.trans_lt ht.2⟩
  rw [functionalL_def]; positivity

/-- Comparison difference $\mathcal{H}_d^\eta(t) := G(t) - L_d^\eta(t)$. -/
@[expose] def functionalH (G N : ℝ → ℝ) (C₀ ε t : ℝ) : ℝ := G t - functionalL N C₀ ε t

/-- Definitional unfolding of `functionalH`. -/
@[simp, grind =]
theorem functionalH_def (G N : ℝ → ℝ) (C₀ ε t : ℝ) :
    functionalH G N C₀ ε t = G t - functionalL N C₀ ε t := rfl

/-- Initial value $\mathcal{H}_d^\eta(1) = G(1) - \frac{C_0 \varepsilon}{24}$. -/
@[grind =]
theorem functionalH_one (G N : ℝ → ℝ) (C₀ ε : ℝ) :
    functionalH G N C₀ ε 1 = G 1 - C₀ * ε / 24 := by simp [functionalH]

/-- Monotonicity estimate for the comparison difference $\mathcal{H}_d^\eta = G - L_d^\eta$:
$\mathcal{H}_d^\eta(1) \frac{M(1)}{M(t)} \le \mathcal{H}_d^\eta(t)$ for all $t \in [1, T)$ when
$0 < \mu < d$, $\eta_1(d, \mu, \nu) \le \eta$, $0 \le C_0 \le C_1$, $0 \le \varepsilon$, and
$F, N \ge 0$ satisfy the Volterra balance. -/
theorem functionalH_ge_mul_ratio {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 1 T) :
    functionalH G N C₀ ε 1 * (intFactorM μ d η 1 / intFactorM μ d η t) ≤
      functionalH G N C₀ ε t := by
  have ht_Ico : t ∈ Ico 0 T := ⟨zero_le_one.trans ht.1, ht.2⟩
  have hG_ge := intFactorM_mul_sub_ge_integral hμ hμd hη hC₀ hC₀C₁ hε
    hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ⟨zero_le_one, ht.1.trans_lt ht.2⟩ ht_Ico ht.1
  have hγ_c := continuousOn_coeffGamma_Icc μ d η (a := 1) (b := t) (by norm_num)
  have hN_1t : IntervalIntegrable N volume 1 t :=
    (hN_int t ht_Ico).mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le ht_Ico.1]; exact Icc_subset_Icc_left zero_le_one)
  have hL_prim := intFactorM_mul_primitive_sub μ d η zero_le_one ht.1
    (hN_1t.const_mul (-(1 / 8 : ℝ))) (-(C₀ * ε / 24))
  have h1L : ∀ s : ℝ, -(C₀ * ε / 24) + ∫ τ in (1 : ℝ)..s, (-(1 / 8 : ℝ)) * N τ =
      -functionalL N C₀ ε s := fun s ↦ by
    rw [intervalIntegral.integral_const_mul, functionalL_def]; ring
  have hL_eq : intFactorM μ d η t * (-functionalL N C₀ ε t) -
      intFactorM μ d η 1 * (-functionalL N C₀ ε 1) =
      ∫ s in (1 : ℝ)..t,
        ((3 * coeffGamma μ d η s / 4) * intFactorM μ d η s * (-functionalL N C₀ ε s) +
          intFactorM μ d η s * (-(1 / 8 : ℝ) * N s)) := by
    rw [← h1L t, ← (by simp [functionalL] : -(C₀ * ε / 24) = -functionalL N C₀ ε 1)]
    convert hL_prim using 2
    ext s; rw [h1L s]
  have hint_G := intervalIntegrable_intFactorM_mul_add3 μ d η zero_le_one ht.1 hN_1t
    (continuousOn_const_mul_primitive_zero (η / 4) hN_int
      fun _ hs ↦ ⟨zero_le_one.trans hs.1, hs.2.trans_lt ht.2⟩)
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (η * ε / 4) * C₀) (Icc 1 t))
  have hIN1_c : ContinuousOn (fun s ↦ ∫ τ in (1 : ℝ)..s, N τ) (Icc 1 t) := by
    simpa [uIcc_of_le ht.1] using
      intervalIntegral.continuousOn_primitive_interval' hN_1t left_mem_uIcc
  have hint_L : IntervalIntegrable
      (fun s ↦ (3 * coeffGamma μ d η s / 4) * intFactorM μ d η s * (-functionalL N C₀ ε s) +
        intFactorM μ d η s * (-(1 / 8 : ℝ) * N s)) volume 1 t := by
    have heq : (fun s ↦ (3 * coeffGamma μ d η s / 4) * intFactorM μ d η s *
          (-functionalL N C₀ ε s) + intFactorM μ d η s * (-(1 / 8 : ℝ) * N s)) =
        fun s ↦ intFactorM μ d η s * ((-(1 / 8 : ℝ)) * N s +
          (3 * coeffGamma μ d η s / 4) * (-functionalL N C₀ ε s)) := by ext s; ring
    rw [heq]
    exact intervalIntegrable_intFactorM_mul_add μ d η zero_le_one ht.1 (hN_1t.const_mul _)
      (((continuousOn_const.mul hγ_c).div_const 4).mul
        (((continuousOn_const.mul hIN1_c).add continuousOn_const).neg))
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaOne hμ hμd ν).trans hη)
  have hsum_int : 0 ≤ (∫ s in (1 : ℝ)..t, intFactorM μ d η s *
        (N s + (η / 4) * (∫ τ in (0 : ℝ)..s, N τ) + (η * ε / 4) * C₀)) +
      ∫ s in (1 : ℝ)..t,
        ((3 * coeffGamma μ d η s / 4) * intFactorM μ d η s * (-functionalL N C₀ ε s) +
          intFactorM μ d η s * (-(1 / 8 : ℝ) * N s)) := by
    rw [← intervalIntegral.integral_add hint_G hint_L]
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
    have hs0 : s ∈ Ico 0 T := ⟨zero_le_one.trans hs.1, hs.2.trans_lt ht.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hN_int s hs0).mono_set
        (by rw [uIcc_of_le zero_le_one, uIcc_of_le hs0.1]; exact Icc_subset_Icc_right hs.1))
      ((hN_int s hs0).mono_set
        (by rw [uIcc_of_le hs.1, uIcc_of_le hs0.1]; exact Icc_subset_Icc_left zero_le_one))
    have hI01_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, N τ :=
      intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
        hN_nonneg τ ⟨hτ.1, hτ.2.trans_lt (hs.1.trans_lt hs0.2)⟩
    have hI1s_nn : 0 ≤ ∫ τ in (1 : ℝ)..s, N τ :=
      intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
        hN_nonneg τ ⟨zero_le_one.trans hτ.1, hτ.2.trans_lt hs0.2⟩
    have hmargin1 := eta_div_sixteen_le_sub_coeffGamma hμd.le η (by linarith [hs.1] : -1 < s)
    have hmargin2 := three_mul_eta_div_four_le_sub_coeffGamma hμd.le η (by linarith [hs.1] : -1 < s)
    have hterm1 : 0 ≤ (η / 4 - 3 * coeffGamma μ d η s / 32) * (∫ τ in (1 : ℝ)..s, N τ) :=
      mul_nonneg (by linarith) hI1s_nn
    have hterm2 : 0 ≤ (ε * C₀ / 4) * (η - 3 * coeffGamma μ d η s / 24) :=
      mul_nonneg (div_nonneg (mul_nonneg hε hC₀) (by norm_num)) (by linarith)
    have halg : intFactorM μ d η s *
          (N s + (η / 4) * (∫ τ in (0 : ℝ)..s, N τ) + (η * ε / 4) * C₀) +
        ((3 * coeffGamma μ d η s / 4) * intFactorM μ d η s * (-functionalL N C₀ ε s) +
          intFactorM μ d η s * (-(1 / 8 : ℝ) * N s)) =
        intFactorM μ d η s * ((7 / 8 : ℝ) * N s + (η / 4) * (∫ τ in (0 : ℝ)..1, N τ) +
          (η / 4 - 3 * coeffGamma μ d η s / 32) * (∫ τ in (1 : ℝ)..s, N τ) +
          (ε * C₀ / 4) * (η - 3 * coeffGamma μ d η s / 24)) := by
      rw [← hsplit, functionalL_def]; ring
    rw [halg]
    refine mul_nonneg (intFactorM_nonneg μ d η (by linarith [hs.1])) ?_
    have hNs : 0 ≤ N s := hN_nonneg s hs0
    linarith [show (0 : ℝ) ≤ (7 / 8 : ℝ) * N s by linarith,
      show (0 : ℝ) ≤ (η / 4) * (∫ τ in (0 : ℝ)..1, N τ) by positivity]
  have hsub : intFactorM μ d η t * functionalH G N C₀ ε t -
      intFactorM μ d η 1 * functionalH G N C₀ ε 1 =
      (intFactorM μ d η t * G t - intFactorM μ d η 1 * G 1) +
      (intFactorM μ d η t * (-functionalL N C₀ ε t) -
        intFactorM μ d η 1 * (-functionalL N C₀ ε 1)) := by
    simp only [functionalH_def]; ring
  have hMt_pos : 0 < intFactorM μ d η t := intFactorM_pos μ d η (by linarith [ht.1])
  calc functionalH G N C₀ ε 1 * (intFactorM μ d η 1 / intFactorM μ d η t)
      = (intFactorM μ d η 1 * functionalH G N C₀ ε 1) / intFactorM μ d η t := by ring
    _ ≤ (intFactorM μ d η t * functionalH G N C₀ ε t) / intFactorM μ d η t :=
        div_le_div_of_nonneg_right (by linarith) hMt_pos.le
    _ = functionalH G N C₀ ε t := mul_div_cancel_left₀ _ hMt_pos.ne'

/-- Coercive comparison $L_d^\eta(t) \le G(t)$ for all $t \in [1, T)$ when $0 < \mu < d$,
$\eta_1(d, \mu, \nu) \le \eta$, $0 \le G(0)$, $0 \le C_0 \le C_1$, $0 \le \varepsilon$, and
$F, N \ge 0$ satisfy the Volterra balance. -/
theorem functionalL_le_second_functional {μ ν d η ε C₀ C₁ T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 ≤ C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 ≤ ε)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ t ∈ Ico 0 T, IntervalIntegrable N volume 0 t)
    (hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (G t + (d / (2 * (1 + t)) - η) * F t) (Ico 0 T) t)
    (heq5bis : ∀ t ∈ Ico 0 T, G t + coeffGamma1 μ d η t * F t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * F s) = (∫ s in (0 : ℝ)..t, N s) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 1 T) :
    functionalL N C₀ ε t ≤ G t := by
  have hG1 := second_functional_ge_const_on_Ico_one hμ hμd hη hG0 hC₀ hC₀C₁ hε
    hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hH1_nn : 0 ≤ functionalH G N C₀ ε 1 := by
    rw [functionalH_one]; linarith [mul_nonneg hC₀ hε]
  have hHt_nn : 0 ≤ functionalH G N C₀ ε t :=
    (mul_nonneg hH1_nn (div_nonneg (intFactorM_nonneg μ d η (by norm_num))
      (intFactorM_nonneg μ d η (by linarith [ht.1])))).trans
      (functionalH_ge_mul_ratio hμ hμd hη hC₀ hC₀C₁ hε
        hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ht)
  rw [functionalH_def] at hHt_nn; linarith

/-- Weak chain-rule power-law integral inequality on $[1, T)$ under $1 < p$, $0 < \theta(n, d, p)$,
and the almost-everywhere nonlinear slice lower bound on $(1, t)$:
$$\frac{1}{p - 1}\Big(\big(L_d^\eta(1)\big)^{-(p - 1)} - \big(L_d^\eta(t)\big)^{-(p - 1)}\Big)
  \ge \frac{C_{\mathrm{nonlin}}}{8 \theta} \big((1 + t)^\theta - 2^\theta\big).$$ -/
theorem functionalL_rpow_sub_ge {n : ℕ} {μ ν d η ε C₀ C₁ p C_nonlin T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 < C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 < ε)
    (hp : 1 < p) (hθ : 0 < blowUpTheta n d p) (hC_nonlin : 0 < C_nonlin)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ s ∈ Ico 0 T, IntervalIntegrable N volume 0 s)
    (hF_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (G s + (d / (2 * (1 + s)) - η) * F s) (Ico 0 T) s)
    (heq5bis : ∀ s ∈ Ico 0 T, G s + coeffGamma1 μ d η s * F s +
      (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ) = (∫ τ in (0 : ℝ)..s, N τ) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 1 T)
    (hN_lower : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 1 t),
      C_nonlin * (G s) ^ p * (1 + s) ^ (-(((n : ℝ) + d - 1) * (p - 1) / 2)) ≤ N s) :
    (C_nonlin / (8 * blowUpTheta n d p)) *
      ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p) ≤
      (1 / (p - 1)) *
        ((functionalL N C₀ ε 1) ^ (-(p - 1)) - (functionalL N C₀ ε t) ^ (-(p - 1))) := by
  rcases ht.1.eq_or_lt with rfl | h1t
  · norm_num
  have ht0 : t ∈ Ico 0 T := ⟨zero_le_one.trans ht.1, ht.2⟩
  have hN_1t : IntervalIntegrable N volume 1 t :=
    (hN_int t ht0).mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le ht0.1]; exact Icc_subset_Icc_left zero_le_one)
  have hN_Ioo : IntegrableOn N (Ioo 1 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hN_1t
  set u : ℝ → ℝ := functionalL N C₀ ε
  set u' : ℝ → ℝ := fun s ↦ (1 / 8 : ℝ) * N s
  have hu'_Ioo : IntegrableOn u' (Ioo 1 t) := hN_Ioo.const_mul (1 / 8)
  have hu_wld : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 1 t, isOpen_Ioo⟩ u u' 1 := by
    have hprim := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu'_Ioo
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := (⟨Ioo 1 t, isOpen_Ioo⟩ : Opens ℝ)) (v := (1 : ℝ)) (C₀ * ε / 24)
    have h1 : u = (fun t ↦ ∫ s in 1..t, u' s) + (fun _ ↦ C₀ * ε / 24) := funext fun s ↦ by
      dsimp only [u, u', Pi.add_apply]
      rw [functionalL_def, intervalIntegral.integral_const_mul]
    rw [h1]
    exact (hprim.add hconst).congr_ae_deriv (ae_of_all _ fun s ↦ by simp)
  have hu_wfd : TauCeti.HasWeakFDerivOn volume ⟨Ioo 1 t, isOpen_Ioo⟩ u
      (fun s ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u' s)) := by
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
    have hdir : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 1 t, isOpen_Ioo⟩ u (v • u') v := by
      simpa using hu_wld.smul_direction v
    exact hdir.congr_ae_deriv (ae_of_all _ fun s ↦ by simp [smul_eq_mul])
  have hu_cont_Icc : ContinuousOn u (Icc 1 t) := by
    rw [← uIcc_of_le ht.1]
    exact (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval' hN_1t left_mem_uIcc)).add
      continuousOn_const
  have hu_pos_Icc : ∀ s ∈ Icc 1 t, 0 < u s := fun s hs ↦
    functionalL_pos hC₀ hε hN_nonneg ⟨hs.1, hs.2.trans_lt ht.2⟩
  set g : ℝ → ℝ := fun y ↦ y ^ (1 - p) / (1 - p)
  have hp1 : 1 - p ≠ 0 := by linarith
  have hg_cd : ContDiffOn ℝ 1 g (Ioi 0) := fun y hy ↦
    ((contDiffAt_id.rpow_const_of_ne (by dsimp; exact ne_of_gt hy)).div_const
      (1 - p)).contDiffWithinAt
  have hg_deriv : ∀ y : ℝ, 0 < y → HasDerivAt g (y ^ (-p)) y := fun y hy ↦ by
    refine (((hasDerivAt_id' y).rpow_const (p := 1 - p) (Or.inl hy.ne')).div_const
      (1 - p)).congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]; field_simp [hp1]
  have hcomp_wfd := hu_wfd.contDiffOn_comp (hu_cont_Icc.mono Ioo_subset_Icc_self) isOpen_Ioi
    hg_cd fun s hs ↦ hu_pos_Icc s (Ioo_subset_Icc_self hs)
  have hcomp_wld : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 1 t, isOpen_Ioo⟩
      (fun s ↦ g (u s)) (fun s ↦ (u s) ^ (-p) * u' s) 1 := by
    refine (hcomp_wfd.hasWeakLineDerivOn 1).congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hfd : fderiv ℝ g (u s) 1 = (u s) ^ (-p) := by
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        (hg_deriv (u s) (hu_pos_Icc s (Ioo_subset_Icc_self hs))).hasFDerivAt.fderiv
    have h1 : (fderiv ℝ g (u s)) (u' s) = (fderiv ℝ g (u s)) (u' s • (1 : ℝ)) := by simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, one_mul, h1, map_smul, smul_eq_mul, hfd]; ring
  have hupow_cont : ContinuousOn (fun s ↦ (u s) ^ (-p)) (Icc 1 t) :=
    hu_cont_Icc.rpow_const fun s hs ↦ Or.inl (hu_pos_Icc s hs).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hupow_cont
  have hprod_Ioo : IntegrableOn (fun s ↦ (u s) ^ (-p) * u' s) (Ioo 1 t) :=
    hu'_Ioo.bdd_mul
      ((hupow_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hB s (Ioo_subset_Icc_self hs))
  have hgu_cont : ContinuousOn (fun s ↦ g (u s)) (Icc 1 t) :=
    hg_cd.continuousOn.comp hu_cont_Icc fun s hs ↦ hu_pos_Icc s hs
  have hae_gu : (fun s ↦ g (u s)) =ᵐ[volume.restrict (Ioo 1 t)] (fun s ↦ g (u s)) :=
    EventuallyEq.rfl
  have h1_mem : (1 : ℝ) ∈ Icc 1 t := ⟨le_refl (1 : ℝ), ht.1⟩
  have ht_mem : t ∈ Icc 1 t := ⟨ht.1, le_refl t⟩
  have hftc_gu := hcomp_wld.integral_eq_sub hprod_Ioo hgu_cont hae_gu h1_mem ht_mem
  have hgu_diff : g (u t) - g (u 1) =
      (1 / (p - 1)) * ((u 1) ^ (-(p - 1)) - (u t) ^ (-(p - 1))) := by
    dsimp only [g]; rw [show 1 - p = -(p - 1) by ring]
    field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hlower_cont : ContinuousOn
      (fun s : ℝ ↦ (C_nonlin / 8) * (1 + s) ^ (blowUpTheta n d p - 1)) (Icc 1 t) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun _ hs ↦ Or.inl (by dsimp; linarith [hs.1]))
  have hlower_int : IntervalIntegrable
      (fun s : ℝ ↦ (C_nonlin / 8) * (1 + s) ^ (blowUpTheta n d p - 1)) volume 1 t := by
    refine ContinuousOn.intervalIntegrable ?_; rwa [uIcc_of_le ht.1]
  have hae_mono :
      (fun s ↦ (C_nonlin / 8) * (1 + s) ^ (blowUpTheta n d p - 1)) ≤ᵐ[volume.restrict (Ioo 1 t)]
        fun s ↦ (u s) ^ (-p) * u' s := by
    filter_upwards [hN_lower, ae_restrict_mem measurableSet_Ioo] with s hNs hs_Ioo
    have hs : s ∈ Icc 1 t := Ioo_subset_Icc_self hs_Ioo
    have hs_Ico : s ∈ Ico 1 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hus_pos : 0 < u s := hu_pos_Icc s hs
    have hpow_le : (u s) ^ p ≤ (G s) ^ p := Real.rpow_le_rpow hus_pos.le
      (functionalL_le_second_functional hμ hμd hη hG0 hC₀.le hC₀C₁ hε.le
        hF_nonneg hN_nonneg hN_int hF_deriv heq5bis hs_Ico) (by linarith)
    have hu'_ge : (C_nonlin / 8) * ((u s) ^ p * (1 + s) ^ (blowUpTheta n d p - 1)) ≤ u' s := by
      rw [← show -(((n : ℝ) + d - 1) * (p - 1) / 2) = blowUpTheta n d p - 1 by
        rw [blowUpTheta_def]; ring]
      have h1 : C_nonlin * (u s) ^ p * (1 + s) ^ (-(((n : ℝ) + d - 1) * (p - 1) / 2)) ≤ N s :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC_nonlin.le)
          (Real.rpow_pos_of_pos (by linarith [hs.1]) _).le).trans hNs
      dsimp only [u']; linarith
    calc (C_nonlin / 8) * (1 + s) ^ (blowUpTheta n d p - 1)
        = (C_nonlin / 8) * (((u s) ^ (-p) * (u s) ^ p) *
            (1 + s) ^ (blowUpTheta n d p - 1)) := by
          have hcancel : (u s) ^ (-p) * (u s) ^ p = 1 := by
            rw [← Real.rpow_add hus_pos, neg_add_cancel, Real.rpow_zero]
          rw [hcancel, one_mul]
      _ = (u s) ^ (-p) * ((C_nonlin / 8) * ((u s) ^ p * (1 + s) ^ (blowUpTheta n d p - 1))) := by
          ring
      _ ≤ (u s) ^ (-p) * u' s :=
          mul_le_mul_of_nonneg_left hu'_ge (Real.rpow_pos_of_pos hus_pos _).le
  have hmono : (∫ s in (1 : ℝ)..t, (C_nonlin / 8) * (1 + s) ^ (blowUpTheta n d p - 1)) ≤
      ∫ s in (1 : ℝ)..t, (u s) ^ (-p) * u' s := by
    simp only [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hlower_int) hprod_Ioo hae_mono
  have hantideriv_cont : ContinuousOn
      (fun s : ℝ ↦ (C_nonlin / 8) * ((1 + s) ^ blowUpTheta n d p / blowUpTheta n d p))
      (Icc 1 t) :=
    continuousOn_const.mul (((continuousOn_const.add continuousOn_id).rpow_const
      fun _ hs ↦ Or.inl (by dsimp; linarith [hs.1])).div_const _)
  have hftc_th := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hantideriv_cont
    (fun s hs ↦ by
      have h1s : 0 < 1 + s := by linarith [hs.1]
      refine (((hasDerivAt_one_add_rpow_local (blowUpTheta n d p)
        (by linarith [hs.1])).div_const (blowUpTheta n d p)).const_mul
        (C_nonlin / 8)).congr_deriv ?_
      rw [Real.rpow_sub_one h1s.ne']; field_simp [hθ.ne', h1s.ne'])
    hlower_int
  rw [← hgu_diff, ← hftc_gu]
  have hval_th : (C_nonlin / 8) * ((1 + t) ^ blowUpTheta n d p / blowUpTheta n d p) -
      (C_nonlin / 8) * ((1 + 1) ^ blowUpTheta n d p / blowUpTheta n d p) =
      (C_nonlin / (8 * blowUpTheta n d p)) *
        ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]; field_simp [hθ.ne']
  linarith [hmono, hftc_th, hval_th]

/-- Small-data power-law growth inequality on $[1, T)$ under $1 < p$, $0 < \theta(n, d, p)$,
$0 < C_0 \le C_1$, $0 < \varepsilon$, and the nonlinear slice lower bound on $(1, t)$:
$$\frac{(p - 1) C_{\mathrm{nonlin}}}{8 \theta} \left(\frac{C_0}{24}\right)^{p - 1}
  \big((1 + t)^\theta - 2^\theta\big) \le \varepsilon^{-(p - 1)}.$$ -/
theorem eps_rpow_neg_ge_growth {n : ℕ} {μ ν d η ε C₀ C₁ p C_nonlin T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 < C₀) (hC₀C₁ : C₀ ≤ C₁) (hε : 0 < ε)
    (hp : 1 < p) (hθ : 0 < blowUpTheta n d p) (hC_nonlin : 0 < C_nonlin)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ s ∈ Ico 0 T, IntervalIntegrable N volume 0 s)
    (hF_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (G s + (d / (2 * (1 + s)) - η) * F s) (Ico 0 T) s)
    (heq5bis : ∀ s ∈ Ico 0 T, G s + coeffGamma1 μ d η s * F s +
      (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ) = (∫ τ in (0 : ℝ)..s, N τ) + ε * C₁)
    {t : ℝ} (ht : t ∈ Ico 1 T)
    (hN_lower : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 1 t),
      C_nonlin * (G s) ^ p * (1 + s) ^ (-(((n : ℝ) + d - 1) * (p - 1) / 2)) ≤ N s) :
    ((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1) *
        ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p) ≤
      ε ^ (-(p - 1)) := by
  have hint6 := functionalL_rpow_sub_ge hμ hμd hη hG0 hC₀ hC₀C₁ hε hp hθ hC_nonlin
    hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ht hN_lower
  have hLt_pow_nn : 0 ≤ (functionalL N C₀ ε t) ^ (-(p - 1)) :=
    (Real.rpow_pos_of_pos (functionalL_pos hC₀ hε hN_nonneg ht) _).le
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hL1_pow : (functionalL N C₀ ε 1) ^ (-(p - 1)) =
      (C₀ / 24) ^ (-(p - 1)) * ε ^ (-(p - 1)) := by
    rw [functionalL_one, show C₀ * ε / 24 = (C₀ / 24) * ε by ring,
      Real.mul_rpow (by positivity) hε.le]
  have hdrop : (C_nonlin / (8 * blowUpTheta n d p)) *
      ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p) ≤
      (1 / (p - 1)) * ((C₀ / 24) ^ (-(p - 1)) * ε ^ (-(p - 1))) := by
    rw [← hL1_pow]
    exact hint6.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hC24_pos : 0 < C₀ / 24 := div_pos hC₀ (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hdrop
    (mul_pos hp1 (Real.rpow_pos_of_pos hC24_pos (p - 1))).le
  have hpow_c : (C₀ / 24) ^ (p - 1) * (C₀ / 24) ^ (-(p - 1)) = 1 := by
    rw [← Real.rpow_add hC24_pos, add_neg_cancel, Real.rpow_zero]
  have hcancel : (p - 1) * (C₀ / 24) ^ (p - 1) *
      ((1 / (p - 1)) * ((C₀ / 24) ^ (-(p - 1)) * ε ^ (-(p - 1)))) = ε ^ (-(p - 1)) := by
    calc (p - 1) * (C₀ / 24) ^ (p - 1) *
          ((1 / (p - 1)) * ((C₀ / 24) ^ (-(p - 1)) * ε ^ (-(p - 1))))
        = ((p - 1) * (1 / (p - 1))) *
            ((C₀ / 24) ^ (p - 1) * (C₀ / 24) ^ (-(p - 1))) * ε ^ (-(p - 1)) := by ring
      _ = ε ^ (-(p - 1)) := by rw [mul_one_div_cancel hp1.ne', hpow_c, one_mul, one_mul]
  have hlhs_eq : (p - 1) * (C₀ / 24) ^ (p - 1) *
      ((C_nonlin / (8 * blowUpTheta n d p)) *
        ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p)) =
      ((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1) *
        ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p) := by ring
  linarith

/-- Explicit small-data threshold $\varepsilon_0 > 0$ ensuring $2^\theta \varepsilon^{p - 1} \le
K_{\mathrm{grow}}^{-1}$. -/
@[expose] def lifespanThresholdEps0 (n : ℕ) (d p C₀ C_nonlin : ℝ) : ℝ :=
  ((2 : ℝ) ^ blowUpTheta n d p *
    (((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1))) ^ (-(1 / (p - 1)))

/-- Definitional unfolding of `lifespanThresholdEps0`. -/
theorem lifespanThresholdEps0_def (n : ℕ) (d p C₀ C_nonlin : ℝ) :
    lifespanThresholdEps0 n d p C₀ C_nonlin =
      ((2 : ℝ) ^ blowUpTheta n d p *
        (((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1))) ^
          (-(1 / (p - 1))) := rfl

/-- Explicit lifespan constant $C_d > 0$ in
$T \le C_d \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}$. -/
@[expose] def lifespanConstCd (n : ℕ) (d p C₀ C_nonlin : ℝ) : ℝ :=
  (2 / (((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1))) ^
    (1 / blowUpTheta n d p)

/-- Definitional unfolding of `lifespanConstCd`. -/
theorem lifespanConstCd_def (n : ℕ) (d p C₀ C_nonlin : ℝ) :
    lifespanConstCd n d p C₀ C_nonlin =
      (2 / (((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1))) ^
        (1 / blowUpTheta n d p) := rfl

/-- Positivity of `lifespanThresholdEps0` under subcritical data assumptions. -/
theorem lifespanThresholdEps0_pos {n : ℕ} {d p C₀ C_nonlin : ℝ}
    (hp : 1 < p) (hθ : 0 < blowUpTheta n d p) (hC₀ : 0 < C₀) (hC_nonlin : 0 < C_nonlin) :
    0 < lifespanThresholdEps0 n d p C₀ C_nonlin := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (mul_pos (div_pos (mul_pos hp1 hC_nonlin) (by positivity))
      (Real.rpow_pos_of_pos (by positivity) _))) _

/-- Positivity of `lifespanConstCd` under subcritical data assumptions. -/
theorem lifespanConstCd_pos {n : ℕ} {d p C₀ C_nonlin : ℝ}
    (hp : 1 < p) (hθ : 0 < blowUpTheta n d p) (hC₀ : 0 < C₀) (hC_nonlin : 0 < C_nonlin) :
    0 < lifespanConstCd n d p C₀ C_nonlin := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  exact Real.rpow_pos_of_pos (div_pos two_pos
    (mul_pos (div_pos (mul_pos hp1 hC_nonlin) (by positivity))
      (Real.rpow_pos_of_pos (by positivity) _))) _

/-- Small-data lifespan upper bound
$T \le C_d \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}$ deduced from the power-law growth
inequality on $[1, T)$ whenever $0 < \varepsilon \le \varepsilon_0$. -/
theorem lifespan_le_of_growth_bound {n : ℕ} {d p C₀ C_nonlin ε T : ℝ}
    (hp : 1 < p) (hθ : 0 < blowUpTheta n d p) (hC₀ : 0 < C₀) (hC_nonlin : 0 < C_nonlin)
    (hε : 0 < ε) (hε0 : ε ≤ lifespanThresholdEps0 n d p C₀ C_nonlin)
    (hgrowth : ∀ t ∈ Ico 1 T,
      ((p - 1) * C_nonlin / (8 * blowUpTheta n d p)) * (C₀ / 24) ^ (p - 1) *
          ((1 + t) ^ blowUpTheta n d p - (2 : ℝ) ^ blowUpTheta n d p) ≤
        ε ^ (-(p - 1))) :
    T ≤ lifespanConstCd n d p C₀ C_nonlin *
      ε ^ (-(2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))) := by
  rw [lifespanExponent_eq_div_blowUpTheta]
  set θ : ℝ := blowUpTheta n d p
  set K : ℝ := ((p - 1) * C_nonlin / (8 * θ)) * (C₀ / 24) ^ (p - 1)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK_pos : 0 < K :=
    mul_pos (div_pos (mul_pos hp1 hC_nonlin) (by positivity))
      (Real.rpow_pos_of_pos (by positivity) _)
  have h2θ_pos : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos zero_lt_two _
  have hε_pow_le : (2 : ℝ) ^ θ * K * ε ^ (p - 1) ≤ 1 := by
    have hpow := Real.rpow_le_rpow hε.le hε0 hp1.le
    have hcancel : (((2 : ℝ) ^ θ * K) ^ (-(1 / (p - 1)))) ^ (p - 1) = ((2 : ℝ) ^ θ * K)⁻¹ := by
      rw [← Real.rpow_mul (mul_pos h2θ_pos hK_pos).le,
        show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'], Real.rpow_neg_one]
    have hle_inv : ε ^ (p - 1) ≤ ((2 : ℝ) ^ θ * K)⁻¹ := by
      have htmp : ε ^ (p - 1) ≤ (((2 : ℝ) ^ θ * K) ^ (-(1 / (p - 1)))) ^ (p - 1) := hpow
      rwa [hcancel] at htmp
    calc (2 : ℝ) ^ θ * K * ε ^ (p - 1)
        ≤ (2 : ℝ) ^ θ * K * ((2 : ℝ) ^ θ * K)⁻¹ :=
          mul_le_mul_of_nonneg_left hle_inv (mul_pos h2θ_pos hK_pos).le
      _ = 1 := mul_inv_cancel₀ (mul_pos h2θ_pos hK_pos).ne'
  have h2θ_le : (2 : ℝ) ^ θ ≤ K⁻¹ * ε ^ (-(p - 1)) := by
    rw [Real.rpow_neg hε.le _, ← mul_inv]
    have hinv : (2 : ℝ) ^ θ ≤ 1 * (K * ε ^ (p - 1))⁻¹ :=
      (le_mul_inv_iff₀ (mul_pos hK_pos (Real.rpow_pos_of_pos hε _))).mpr
        (by linarith [show (2 : ℝ) ^ θ * (K * ε ^ (p - 1)) = (2 : ℝ) ^ θ * K * ε ^ (p - 1) by ring])
    simpa using hinv
  set B : ℝ := lifespanConstCd n d p C₀ C_nonlin * ε ^ (-((p - 1) / θ))
  have hB_eq : B = ((2 / K) * ε ^ (-(p - 1))) ^ (1 / θ) := by
    dsimp only [B, lifespanConstCd, θ, K]
    rw [Real.mul_rpow (div_nonneg zero_le_two hK_pos.le) (Real.rpow_pos_of_pos hε _).le,
      ← Real.rpow_mul hε.le, show -(p - 1) * (1 / θ) = -((p - 1) / θ) by ring]
  have hB_gt_one : 1 < B := by
    have hbase : 1 < (2 / K) * ε ^ (-(p - 1)) := by
      have h2θ_gt_one : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow one_lt_two hθ
      have h2K : (2 / K) * ε ^ (-(p - 1)) = 2 * (K⁻¹ * ε ^ (-(p - 1))) := by ring
      linarith
    rw [hB_eq]; exact Real.one_lt_rpow hbase (one_div_pos.mpr hθ)
  by_cases hT1 : T ≤ 1
  · exact hT1.trans hB_gt_one.le
  · push Not at hT1
    by_contra hnot
    push Not at hnot
    set t₀ : ℝ := (B + T) / 2
    have ht₀_Ico : t₀ ∈ Ico 1 T := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have h1t₀_θ : (1 + t₀) ^ θ ≤ (2 / K) * ε ^ (-(p - 1)) := by
      have hdiv := (le_div_iff₀' hK_pos).mpr (hgrowth t₀ ht₀_Ico)
      rw [div_eq_inv_mul] at hdiv
      have h2K : (2 / K) * ε ^ (-(p - 1)) = 2 * (K⁻¹ * ε ^ (-(p - 1))) := by ring
      linarith
    have h1t₀_le : 1 + t₀ ≤ B := by
      have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith [ht₀_Ico.1]) _).le
        h1t₀_θ (one_div_pos.mpr hθ).le
      rw [← Real.rpow_mul (by linarith [ht₀_Ico.1]), mul_one_div_cancel hθ.ne',
        Real.rpow_one] at hrpow
      rwa [← hB_eq] at hrpow
    dsimp [t₀] at h1t₀_le; linarith

/-- Complete abstract ODE-to-lifespan upper bound
$T \le C_d \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}$ for the coupled functional
system $(F, G, N)$ on $[0, T)$ under subcritical parameters and $0 < \varepsilon \le \varepsilon_0$.
-/
theorem lifespan_upper_bound_of_functional_system
    {n : ℕ} {μ ν d η ε C₀ C₁ p C_nonlin T : ℝ} {F G N : ℝ → ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η)
    (hG0 : 0 ≤ G 0) (hC₀ : 0 < C₀) (hC₀C₁ : C₀ ≤ C₁)
    (hε : 0 < ε) (hε0 : ε ≤ lifespanThresholdEps0 n d p C₀ C_nonlin)
    (hp : 1 < p) (hθ : 0 < blowUpTheta n d p) (hC_nonlin : 0 < C_nonlin)
    (hF_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ F s) (hN_nonneg : ∀ s ∈ Ico 0 T, 0 ≤ N s)
    (hN_int : ∀ s ∈ Ico 0 T, IntervalIntegrable N volume 0 s)
    (hF_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (G s + (d / (2 * (1 + s)) - η) * F s) (Ico 0 T) s)
    (heq5bis : ∀ s ∈ Ico 0 T, G s + coeffGamma1 μ d η s * F s +
      (∫ τ in (0 : ℝ)..s, kernelK μ ν d η τ * F τ) = (∫ τ in (0 : ℝ)..s, N τ) + ε * C₁)
    (hN_lower : ∀ t ∈ Ico 1 T, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 1 t),
      C_nonlin * (G s) ^ p * (1 + s) ^ (-(((n : ℝ) + d - 1) * (p - 1) / 2)) ≤ N s) :
    T ≤ lifespanConstCd n d p C₀ C_nonlin *
      ε ^ (-(2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))) :=
  lifespan_le_of_growth_bound hp hθ hC₀ hC_nonlin hε hε0 fun t ht ↦
    eps_rpow_neg_ge_growth hμ hμd hη hG0 hC₀ hC₀C₁ hε hp hθ hC_nonlin
      hF_nonneg hN_nonneg hN_int hF_deriv heq5bis ht (hN_lower t ht)

end Papers.arxiv_2604_06478
