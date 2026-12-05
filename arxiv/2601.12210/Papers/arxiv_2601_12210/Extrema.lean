module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Papers.arxiv_2601_12210.Basic
public import Papers.arxiv_2601_12210.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# Impulse Response Peak and Extremal Properties of 1-Cycle Output

This module formalizes Proposition 3.2 (`\label{prop:corridor}`), Proposition 6.1
(`\label{prop:impulse}`), the extremal definitions $z_{\min}(T)$, $z_{\max}(T)$, $y_{\min}$,
$y_{\max}$, and the first part $0 < \tau_1(T) < \tau_2(T) < t_*$ of Corollary 6.2 from Sections 3,
4, and 6.1 of `arXiv:2601.12210v2` (`solvability-arxiv.tex`).

## Main declarations

* `Papers.arxiv_2601_12210.CascadeSystem.modalWeight`: modal divided-difference weights
  $w_0, w_1, w_2$.
* `Papers.arxiv_2601_12210.CascadeSystem.impulseResponse`,
  `Papers.arxiv_2601_12210.CascadeSystem.impulseResponseDeriv`: impulse response
  $g(t) = C \mathrm{e}^{t A} B$ and its time derivative $\dot{g}(t)$.
* `Papers.arxiv_2601_12210.CascadeSystem.tStar`: unique positive stationary peak time $t_* > 0$ of
  $g(t)$.
* `Papers.arxiv_2601_12210.CascadeSystem.zDerivTau`,
  `Papers.arxiv_2601_12210.CascadeSystem.tau1`, `Papers.arxiv_2601_12210.CascadeSystem.tau2`:
  partial derivative $\frac{\partial z}{\partial \tau}(\tau, T)$ and interior stationary times
  $0 < \tau_1(T) < \tau_2(T) < T$.
* `Papers.arxiv_2601_12210.CascadeSystem.zMin`, `Papers.arxiv_2601_12210.CascadeSystem.zMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMin`, `Papers.arxiv_2601_12210.CascadeSystem.yMax`:
  extremal values on $[0, T]$.
* `Papers.arxiv_2601_12210.CascadeSystem.tau2_lt_tStar`: Corollary 6.2 bound $\tau_2(T) < t_*$.

## Source correspondence

* `\label{prop:impulse}` -> `Papers.arxiv_2601_12210.CascadeSystem.tStar`,
  `Papers.arxiv_2601_12210.CascadeSystem.tStar_pos`,
  `Papers.arxiv_2601_12210.CascadeSystem.impulseResponseDeriv_eq_zero_iff`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictMonoOn_impulseResponse_Icc`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_impulseResponse_Ici`,
  `Papers.arxiv_2601_12210.CascadeSystem.impulseResponse_le_tStar`
* `\label{prop:corridor}`, `\label{eq:roots_dy}`, `\label{eq:y_max}`, `\label{eq:y_min}` ->
  `Papers.arxiv_2601_12210.CascadeSystem.zDerivTau`, `Papers.arxiv_2601_12210.CascadeSystem.tau1`,
  `Papers.arxiv_2601_12210.CascadeSystem.tau2`,
  `Papers.arxiv_2601_12210.CascadeSystem.zDerivTau_eq_zero_iff`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMin`, `Papers.arxiv_2601_12210.CascadeSystem.yMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMin_lt_fixedPointVec_two`,
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_two_lt_yMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMin_le_yOneCycle_and_le_yMax`
* `\label{eq:z_max}`, `\label{eq:z_min}` -> `Papers.arxiv_2601_12210.CascadeSystem.zMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.zMin`
* Corollary 6.2 (`0 < \tau_1(T) < \tau_2(T) < t_*`) ->
  `Papers.arxiv_2601_12210.CascadeSystem.hasSum_impulseResponseDeriv_zDerivTau`,
  `Papers.arxiv_2601_12210.CascadeSystem.zDerivTau_neg_of_tStar_le`,
  `Papers.arxiv_2601_12210.CascadeSystem.tau2_lt_tStar`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12210

open Matrix NormedSpace

private lemma pos_of_continuous_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ}
    (hfx : 0 < f x) (hnz : ∀ z ∈ Set.uIcc x y, f z ≠ 0) : 0 < f y := by
  by_contra hfy
  have hlt : f y < 0 := lt_of_le_of_ne (not_lt.mp hfy) (hnz y Set.right_mem_uIcc)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hf.continuousOn
    (Set.mem_uIcc.mpr (Or.inr ⟨hlt.le, hfx.le⟩))
  exact hnz z hz hfz

private lemma neg_of_continuous_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ}
    (hfx : f x < 0) (hnz : ∀ z ∈ Set.uIcc x y, f z ≠ 0) : f y < 0 := by
  by_contra hfy
  have hgt : 0 < f y := lt_of_le_of_ne (not_lt.mp hfy) (hnz y Set.right_mem_uIcc).symm
  obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hf.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hfx.le, hgt.le⟩))
  exact hnz z hz hfz

private lemma not_isMinOn_Icc_left_of_deriv_neg {f : ℝ → ℝ} {a b f' : ℝ}
    (hab : a < b) (hd : HasDerivAt f f' a) (hf' : f' < 0) : ¬ IsMinOn f (Set.Icc a b) a := by
  intro hmin
  have hmem : Set.Ioo a b ∈ nhdsWithin a (Set.Ioi a) :=
    mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hab, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hpos : ∀ᶠ x in nhdsWithin a (Set.Ioi a), 0 ≤ (x - a)⁻¹ • (f x - f a) := by
    filter_upwards [hmem] with x hx
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonneg (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩)) (sub_nonneg.mpr hx.1.le)
  have hsub : Set.Ioi a ⊆ ({a}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono a hsub)
  linarith [ge_of_tendsto hlim hpos]

private lemma not_isMaxOn_Icc_right_of_deriv_neg {f : ℝ → ℝ} {a b f' : ℝ}
    (hab : a < b) (hd : HasDerivAt f f' b) (hf' : f' < 0) : ¬ IsMaxOn f (Set.Icc a b) b := by
  intro hmax
  have hmem : Set.Ioo a b ∈ nhdsWithin b (Set.Iio b) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, hab, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hpos : ∀ᶠ x in nhdsWithin b (Set.Iio b), 0 ≤ (x - b)⁻¹ • (f x - f b) := by
    filter_upwards [hmem] with x hx
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hx.1.le, hx.2.le⟩)) (sub_nonpos.mpr hx.2.le)
  have hsub : Set.Iio b ⊆ ({b}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_lt hx
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono b hsub)
  linarith [ge_of_tendsto hlim hpos]

namespace CascadeSystem

variable (sys : CascadeSystem)

/-! ### Modal Divided-Difference Weights and Exponential-Polynomial Bridge -/

/-- The three modal partial-fraction weights $(w_0, w_1, w_2)$ of the cascade system:
$w_0 = \frac{g_1 g_2}{(a_2 - a_1)(a_3 - a_1)}$, $w_1 = \frac{g_1 g_2}{(a_1 - a_2)(a_3 - a_2)}$,
$w_2 = \frac{g_1 g_2}{(a_1 - a_3)(a_2 - a_3)}$. -/
def modalWeight : Fin 3 → ℝ :=
  ![sys.g₁ * sys.g₂ / ((sys.a₂ - sys.a₁) * (sys.a₃ - sys.a₁)),
    sys.g₁ * sys.g₂ / ((sys.a₁ - sys.a₂) * (sys.a₃ - sys.a₂)),
    sys.g₁ * sys.g₂ / ((sys.a₁ - sys.a₃) * (sys.a₂ - sys.a₃))]

theorem modalWeight_def : sys.modalWeight =
    ![sys.g₁ * sys.g₂ / ((sys.a₂ - sys.a₁) * (sys.a₃ - sys.a₁)),
      sys.g₁ * sys.g₂ / ((sys.a₁ - sys.a₂) * (sys.a₃ - sys.a₂)),
      sys.g₁ * sys.g₂ / ((sys.a₁ - sys.a₃) * (sys.a₂ - sys.a₃))] := by rfl
@[simp, grind =] theorem modalWeight_zero :
    sys.modalWeight 0 = sys.g₁ * sys.g₂ / ((sys.a₂ - sys.a₁) * (sys.a₃ - sys.a₁)) := by rfl
@[simp, grind =] theorem modalWeight_one :
    sys.modalWeight 1 = sys.g₁ * sys.g₂ / ((sys.a₁ - sys.a₂) * (sys.a₃ - sys.a₂)) := by rfl
@[simp, grind =] theorem modalWeight_two :
    sys.modalWeight 2 = sys.g₁ * sys.g₂ / ((sys.a₁ - sys.a₃) * (sys.a₂ - sys.a₃)) := by rfl

/-- Each modal weight $w_i$ of `sys` is nonzero. -/
theorem modalWeight_ne_zero (i : Fin 3) : sys.modalWeight i ≠ 0 := by
  have hg : sys.g₁ * sys.g₂ ≠ 0 := (mul_pos sys.g₁_pos sys.g₂_pos).ne'
  fin_cases i
  · exact div_ne_zero hg (mul_ne_zero (sub_ne_zero.mpr sys.a₁_ne_a₂.symm)
      (sub_ne_zero.mpr sys.a₁_ne_a₃.symm))
  · exact div_ne_zero hg (mul_ne_zero (sub_ne_zero.mpr sys.a₁_ne_a₂)
      (sub_ne_zero.mpr sys.a₂_ne_a₃.symm))
  · exact div_ne_zero hg (mul_ne_zero (sub_ne_zero.mpr sys.a₁_ne_a₃)
      (sub_ne_zero.mpr sys.a₂_ne_a₃))
/-- The product $w_i (-a_i)$ is nonzero for every $i \in \{0, 1, 2\}$. -/
theorem modalWeight_mul_poles_ne_zero (i : Fin 3) : sys.modalWeight i * sys.poles i ≠ 0 :=
  mul_ne_zero (sys.modalWeight_ne_zero i) (sys.poles_neg i).ne
/-- Positivity of $\sum_{i=1}^3 |w_i| > 0$. -/
theorem sum_abs_modalWeight_pos : 0 < ∑ i : Fin 3, |sys.modalWeight i| :=
  sum_abs_pos_iff_exists_ne_zero.mpr ⟨0, sys.modalWeight_ne_zero 0⟩
/-- Positivity of $\sum_{i=1}^3 |w_i (-a_i)| > 0$. -/
theorem sum_abs_modalWeight_mul_poles_pos :
    0 < ∑ i : Fin 3, |sys.modalWeight i * sys.poles i| :=
  sum_abs_pos_iff_exists_ne_zero.mpr ⟨0, sys.modalWeight_mul_poles_ne_zero 0⟩

/-- Partial-fraction expansion: $g_1 g_2 \psi[-a_1, -a_2, -a_3] = \sum_{i=1}^3 w_i \psi(-a_i)$. -/
theorem mul_divDiff2_eq_sum_modalWeight (ψ : ℝ → ℝ) :
    sys.g₁ * sys.g₂ * divDiff2 ψ (-sys.a₁) (-sys.a₂) (-sys.a₃) =
      ∑ i : Fin 3, sys.modalWeight i * ψ (sys.poles i) := by
  rw [divDiff2_eq_sum_fractions ψ (neg_inj.ne.mpr sys.a₁_ne_a₂) (neg_inj.ne.mpr sys.a₁_ne_a₃)
    (neg_inj.ne.mpr sys.a₂_ne_a₃), Fin.sum_univ_three]
  simp only [modalWeight_zero, modalWeight_one, modalWeight_two,
    poles_zero, poles_one, poles_two]; ring
/-- Expression of the second divided difference $\psi[-a_1, -a_2, -a_3]$ as a modal sum. -/
theorem divDiff2_eq_inv_mul_sum_modalWeight (ψ : ℝ → ℝ) :
    divDiff2 ψ (-sys.a₁) (-sys.a₂) (-sys.a₃) =
      (sys.g₁ * sys.g₂)⁻¹ * ∑ i : Fin 3, sys.modalWeight i * ψ (sys.poles i) := by
  rw [← sys.mul_divDiff2_eq_sum_modalWeight ψ,
    inv_mul_cancel_left₀ (mul_pos sys.g₁_pos sys.g₂_pos).ne']
/-- The output of `sys.opitzMatrix ψ` applied to $B$ equals $\sum_{i=1}^3 w_i \psi(-a_i)$. -/
theorem output_opitzMatrix_mulVec_B (ψ : ℝ → ℝ) :
    sys.output ((sys.opitzMatrix ψ).mulVec sys.B) =
      ∑ i : Fin 3, sys.modalWeight i * ψ (sys.poles i) := by
  rw [output_apply, sys.opitzMatrix_mulVec_B]; exact sys.mul_divDiff2_eq_sum_modalWeight ψ

/-- Zeroth moment identity for the modal weights: $\sum_{i=1}^3 w_i = 0$. -/
@[simp, grind =] theorem sum_modalWeight : ∑ i : Fin 3, sys.modalWeight i = 0 := by
  simpa [sys.opitzMatrix_one] using (sys.output_opitzMatrix_mulVec_B (fun _ ↦ 1)).symm
/-- First moment identity for the modal weights: $\sum_{i=1}^3 (-a_i) w_i = 0$. -/
@[simp] theorem sum_poles_mul_modalWeight : ∑ i : Fin 3, sys.poles i * sys.modalWeight i = 0 := by
  have h := sys.output_opitzMatrix_mulVec_B (fun s ↦ s)
  rw [sys.opitzMatrix_id, sys.output_A_mulVec_B] at h; simpa [mul_comm] using h.symm
/-- Commuted first moment identity: $\sum_{i=1}^3 w_i (-a_i) = 0$. -/
@[simp] theorem sum_modalWeight_mul_poles : ∑ i : Fin 3, sys.modalWeight i * sys.poles i = 0 := by
  simpa [mul_comm] using sys.sum_poles_mul_modalWeight
/-- Second moment identity for the modal weights: $\sum_{i=1}^3 (-a_i)^2 w_i = g_1 g_2$. -/
@[simp] theorem sum_poles_sq_mul_modalWeight :
    ∑ i : Fin 3, (sys.poles i) ^ 2 * sys.modalWeight i = sys.g₁ * sys.g₂ := by
  have h := sys.output_opitzMatrix_mulVec_B (fun s ↦ s * s)
  rw [sys.opitzMatrix_mul, sys.opitzMatrix_id, sys.output_A_sq_mulVec_B] at h
  simpa [sq, mul_comm] using h.symm
/-- Commuted second moment identity: $\sum_{i=1}^3 w_i (-a_i)^2 = g_1 g_2$. -/
@[simp] theorem sum_modalWeight_mul_poles_sq :
    ∑ i : Fin 3, sys.modalWeight i * (sys.poles i) ^ 2 = sys.g₁ * sys.g₂ := by
  simpa [mul_comm] using sys.sum_poles_sq_mul_modalWeight

/-! ### Impulse Response $g(t) = C \mathrm{e}^{t A} B$ and Proposition 4 (`\label{prop:impulse}`) -/

/-- The scalar impulse response $g(t) = C \mathrm{e}^{t A} B$ of the cascade system. -/
def impulseResponse (t : ℝ) : ℝ := sys.output ((NormedSpace.exp (t • sys.A)).mulVec sys.B)
theorem impulseResponse_def (t : ℝ) :
    sys.impulseResponse t = sys.output ((NormedSpace.exp (t • sys.A)).mulVec sys.B) := by rfl
@[simp, grind =] theorem impulseResponse_apply (t : ℝ) :
    sys.impulseResponse t = ((NormedSpace.exp (t • sys.A)).mulVec sys.B) 2 := by
  rw [impulseResponse_def, output_apply]
/-- The time derivative $\dot{g}(t) = C \mathrm{e}^{t A} A B$ of the impulse response. -/
def impulseResponseDeriv (t : ℝ) : ℝ :=
  sys.output ((NormedSpace.exp (t • sys.A) * sys.A).mulVec sys.B)
theorem impulseResponseDeriv_def (t : ℝ) :
    sys.impulseResponseDeriv t =
      sys.output ((NormedSpace.exp (t • sys.A) * sys.A).mulVec sys.B) := by rfl
@[simp, grind =] theorem impulseResponseDeriv_apply (t : ℝ) :
    sys.impulseResponseDeriv t = ((NormedSpace.exp (t • sys.A) * sys.A).mulVec sys.B) 2 := by
  rw [impulseResponseDeriv_def, output_apply]
/-- Since $A$ commutes with $\mathrm{e}^{t A}$, $C A \mathrm{e}^{t A} B = \dot{g}(t)$. -/
theorem output_A_mul_exp_mulVec_B (t : ℝ) :
    sys.output ((sys.A * NormedSpace.exp (t • sys.A)).mulVec sys.B) =
      sys.impulseResponseDeriv t := by
  rw [impulseResponseDeriv_def, sys.exp_smul_A t, ← sys.opitzMatrix_id,
    (sys.opitzMatrix_comm _ _).eq]

/-- Divided-difference formula: $g(t) = g_1 g_2 (\mathrm{e}^{t \cdot})[-a_1, -a_2, -a_3]$. -/
theorem impulseResponse_eq_divDiff2 (t : ℝ) :
    sys.impulseResponse t =
      sys.g₁ * sys.g₂ * divDiff2 (fun s ↦ Real.exp (t * s)) (-sys.a₁) (-sys.a₂) (-sys.a₃) := by
  rw [impulseResponse_def, sys.exp_smul_A t, output_apply, sys.opitzMatrix_mulVec_B]; rfl
/-- Exponential-polynomial representation: $g(t) = \sum_{i=1}^3 w_i \mathrm{e}^{-a_i t}$. -/
theorem impulseResponse_eq_expPoly (t : ℝ) :
    sys.impulseResponse t = expPoly sys.poles sys.modalWeight t := by
  rw [impulseResponse_def, sys.exp_smul_A t, sys.output_opitzMatrix_mulVec_B, expPoly_apply]
/-- Modal representation: $\dot{g}(t) = \sum_{i=1}^3 w_i (-a_i) \mathrm{e}^{-a_i t}$. -/
theorem impulseResponseDeriv_eq_expPoly (t : ℝ) :
    sys.impulseResponseDeriv t =
      expPoly sys.poles (fun i ↦ sys.modalWeight i * sys.poles i) t := by
  rw [impulseResponseDeriv_def, sys.exp_smul_A t, ← sys.opitzMatrix_id, ← sys.opitzMatrix_mul,
    sys.output_opitzMatrix_mulVec_B, expPoly_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The derivative of `sys.impulseResponse` at $t$ is `sys.impulseResponseDeriv t`. -/
theorem hasDerivAt_impulseResponse (t : ℝ) :
    HasDerivAt sys.impulseResponse (sys.impulseResponseDeriv t) t := by
  rw [funext sys.impulseResponse_eq_expPoly, sys.impulseResponseDeriv_eq_expPoly t]
  exact hasDerivAt_expPoly sys.poles sys.modalWeight t
@[simp] theorem deriv_impulseResponse (t : ℝ) :
    deriv sys.impulseResponse t = sys.impulseResponseDeriv t :=
  (sys.hasDerivAt_impulseResponse t).deriv
/-- `sys.impulseResponse` is differentiable on $\mathbb{R}$. -/
theorem differentiable_impulseResponse : Differentiable ℝ sys.impulseResponse :=
  fun t ↦ (sys.hasDerivAt_impulseResponse t).differentiableAt
/-- `sys.impulseResponse` is continuous on $\mathbb{R}$. -/
theorem continuous_impulseResponse : Continuous sys.impulseResponse :=
  sys.differentiable_impulseResponse.continuous
/-- The derivative of `sys.impulseResponseDeriv` at $t$ is
$\sum_{i=1}^3 w_i (-a_i)^2 \mathrm{e}^{-a_i t}$. -/
theorem hasDerivAt_impulseResponseDeriv (t : ℝ) :
    HasDerivAt sys.impulseResponseDeriv
      (expPoly sys.poles (fun i ↦ sys.modalWeight i * sys.poles i * sys.poles i) t) t := by
  rw [funext sys.impulseResponseDeriv_eq_expPoly]
  exact hasDerivAt_expPoly sys.poles (fun i ↦ sys.modalWeight i * sys.poles i) t
/-- `sys.impulseResponseDeriv` is differentiable on $\mathbb{R}$. -/
theorem differentiable_impulseResponseDeriv : Differentiable ℝ sys.impulseResponseDeriv :=
  fun t ↦ (sys.hasDerivAt_impulseResponseDeriv t).differentiableAt
/-- `sys.impulseResponseDeriv` is continuous on $\mathbb{R}$. -/
theorem continuous_impulseResponseDeriv : Continuous sys.impulseResponseDeriv :=
  sys.differentiable_impulseResponseDeriv.continuous
/-- At $t = 0$, $\ddot{g}(0) = C A^2 B = g_1 g_2$. -/
theorem hasDerivAt_impulseResponseDeriv_zero :
    HasDerivAt sys.impulseResponseDeriv (sys.g₁ * sys.g₂) 0 := by
  have hd := sys.hasDerivAt_impulseResponseDeriv 0
  have hval : expPoly sys.poles (fun i ↦ sys.modalWeight i * sys.poles i * sys.poles i) 0 =
      sys.g₁ * sys.g₂ := by
    simp only [expPoly_apply, zero_mul, Real.exp_zero, mul_one, mul_assoc, ← sq]
    exact sys.sum_modalWeight_mul_poles_sq
  rwa [hval] at hd
@[simp] theorem deriv_impulseResponseDeriv_zero :
    deriv sys.impulseResponseDeriv 0 = sys.g₁ * sys.g₂ :=
  sys.hasDerivAt_impulseResponseDeriv_zero.deriv
/-- Positivity of the second derivative at $0$: $\ddot{g}(0) = g_1 g_2 > 0$. -/
theorem deriv_impulseResponseDeriv_zero_pos : 0 < deriv sys.impulseResponseDeriv 0 := by
  rw [sys.deriv_impulseResponseDeriv_zero]; exact mul_pos sys.g₁_pos sys.g₂_pos
/-- Initial value of the impulse response: $g(0) = C B = 0$. -/
@[grind =] theorem impulseResponse_zero : sys.impulseResponse 0 = 0 := by
  rw [sys.impulseResponse_eq_expPoly]; simp
/-- Initial value of the impulse response derivative: $\dot{g}(0) = C A B = 0$. -/
@[grind =] theorem impulseResponseDeriv_zero : sys.impulseResponseDeriv 0 = 0 := by
  rw [sys.impulseResponseDeriv_eq_expPoly]; simp
/-- For all $t > 0$, the impulse response is strictly positive: $g(t) > 0$. -/
theorem impulseResponse_pos {t : ℝ} (ht : 0 < t) : 0 < sys.impulseResponse t := by
  rw [impulseResponse_apply]
  have h : ((NormedSpace.exp (t • sys.A)).mulVec sys.B) 2 = NormedSpace.exp (t • sys.A) 2 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three]
  rw [h]; exact sys.exp_smul_A_pos_of_le ht (by decide)
/-- For all $t \ge 0$, the impulse response is nonnegative: $g(t) \ge 0$. -/
theorem impulseResponse_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sys.impulseResponse t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [sys.impulseResponse_zero]
  · exact (sys.impulseResponse_pos hpos).le
/-- The impulse response vanishes asymptotically: $\lim_{t \to \infty} g(t) = 0$. -/
theorem tendsto_impulseResponse_atTop :
    Filter.Tendsto sys.impulseResponse Filter.atTop (nhds 0) := by
  have hterm (i : Fin 3) :
      Filter.Tendsto (fun t : ℝ ↦ sys.modalWeight i * Real.exp (t * sys.poles i))
        Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ t * sys.poles i) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (sys.poles_neg i) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (sys.modalWeight i)
  have hfun : sys.impulseResponse = fun t ↦
      sys.modalWeight 0 * Real.exp (t * sys.poles 0) +
        sys.modalWeight 1 * Real.exp (t * sys.poles 1) +
        sys.modalWeight 2 * Real.exp (t * sys.poles 2) := by
    ext t; rw [sys.impulseResponse_eq_expPoly, expPoly_apply, Fin.sum_univ_three]
  rw [hfun]; simpa using ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma exists_pos_impulseResponseDeriv_eq_zero :
    ∃ t₀ : ℝ, 0 < t₀ ∧ sys.impulseResponseDeriv t₀ = 0 := by
  have hg1 : 0 < sys.impulseResponse 1 := sys.impulseResponse_pos zero_lt_one
  rcases Filter.eventually_atTop.mp
      (sys.tendsto_impulseResponse_atTop.eventually (gt_mem_nhds hg1)) with ⟨M, hM⟩
  let T : ℝ := max M 2
  have h1T : (1 : ℝ) ∈ Set.Icc 0 T := ⟨zero_le_one, by grind⟩
  have h0T : (0 : ℝ) ≤ T := by grind
  have hT_lt : sys.impulseResponse T < sys.impulseResponse 1 := hM T (le_max_left M 2)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h0T)
    sys.continuous_impulseResponse.continuousOn
  have ht₀_ge1 : sys.impulseResponse 1 ≤ sys.impulseResponse t₀ := ht₀_max h1T
  have ht₀_ne0 : t₀ ≠ 0 := by rintro rfl; rw [sys.impulseResponse_zero] at ht₀_ge1; linarith
  have ht₀_neT : t₀ ≠ T := by rintro rfl; linarith
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_neT⟩
  have hloc : IsLocalMax sys.impulseResponse t₀ :=
    ht₀_max.isLocalMax (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
  exact ⟨t₀, ht₀_Ioo.1, hloc.hasDerivAt_eq_zero (sys.hasDerivAt_impulseResponse t₀)⟩

/-- The unique positive stationary peak time $t_* > 0$ of $g(t)$, defined as
$\sup \{t \in \mathbb{R} \mid \dot{g}(t) = 0\}$. -/
def tStar : ℝ := sSup {t : ℝ | sys.impulseResponseDeriv t = 0}
theorem tStar_def : sys.tStar = sSup {t : ℝ | sys.impulseResponseDeriv t = 0} := by rfl

private lemma isGreatest_roots_impulseResponseDeriv :
    ∃ t₀ : ℝ, 0 < t₀ ∧ sys.impulseResponseDeriv t₀ = 0 ∧
      IsGreatest {t : ℝ | sys.impulseResponseDeriv t = 0} t₀ := by
  obtain ⟨t₀, ht₀_pos, ht₀_eq⟩ := sys.exists_pos_impulseResponseDeriv_eq_zero
  refine ⟨t₀, ht₀_pos, ht₀_eq, ht₀_eq, fun t ht ↦ ?_⟩
  have hroots : t = 0 ∨ t = t₀ := by
    refine eq_or_eq_of_expPoly_fin3_eq_zero sys.poles_injective
      sys.sum_abs_modalWeight_mul_poles_pos ?_ ?_ ht₀_pos.ne ?_
    · rw [← sys.impulseResponseDeriv_eq_expPoly, sys.impulseResponseDeriv_zero]
    · rw [← sys.impulseResponseDeriv_eq_expPoly, ht₀_eq]
    · rw [← sys.impulseResponseDeriv_eq_expPoly]; exact ht
  rcases hroots with rfl | rfl; exacts [ht₀_pos.le, le_rfl]

/-- The stationary peak time $t_*$ of the impulse response is strictly positive: $t_* > 0$. -/
theorem tStar_pos : 0 < sys.tStar := by
  obtain ⟨t₀, ht₀_pos, -, hgreat⟩ := sys.isGreatest_roots_impulseResponseDeriv
  rwa [tStar_def, hgreat.csSup_eq]
/-- The impulse response derivative vanishes at $t_*$: $\dot{g}(t_*) = 0$. -/
@[grind =] theorem impulseResponseDeriv_tStar : sys.impulseResponseDeriv sys.tStar = 0 := by
  obtain ⟨t₀, -, ht₀_eq, hgreat⟩ := sys.isGreatest_roots_impulseResponseDeriv
  rwa [tStar_def, hgreat.csSup_eq]
/-- **Proposition 4 (stationary point characterization)**: $\dot{g}(t) = 0 \leftrightarrow
t = 0 \vee t = t_*$. -/
theorem impulseResponseDeriv_eq_zero_iff {t : ℝ} :
    sys.impulseResponseDeriv t = 0 ↔ t = 0 ∨ t = sys.tStar := by
  refine ⟨fun ht ↦ eq_or_eq_of_expPoly_fin3_eq_zero sys.poles_injective
    sys.sum_abs_modalWeight_mul_poles_pos ?_ ?_ sys.tStar_pos.ne ?_, ?_⟩
  · rw [← sys.impulseResponseDeriv_eq_expPoly, sys.impulseResponseDeriv_zero]
  · rw [← sys.impulseResponseDeriv_eq_expPoly, sys.impulseResponseDeriv_tStar]
  · rw [← sys.impulseResponseDeriv_eq_expPoly, ht]
  · rintro (rfl | rfl); exacts [sys.impulseResponseDeriv_zero, sys.impulseResponseDeriv_tStar]
/-- Uniqueness of the positive stationary point $t_*$: any $t > 0$ with $\dot{g}(t) = 0$ equals
$t_*$. -/
theorem eq_tStar_of_impulseResponseDeriv_eq_zero {t : ℝ} (ht : 0 < t)
    (h : sys.impulseResponseDeriv t = 0) : t = sys.tStar :=
  (sys.impulseResponseDeriv_eq_zero_iff.mp h).resolve_left ht.ne'
/-- On $(0, t_*)$, the derivative of the impulse response is strictly positive: $\dot{g}(t) > 0$. -/
theorem impulseResponseDeriv_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 sys.tStar) :
    0 < sys.impulseResponseDeriv t := by
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope sys.impulseResponse
    sys.impulseResponseDeriv sys.tStar_pos sys.continuous_impulseResponse.continuousOn
    (fun x _ ↦ sys.hasDerivAt_impulseResponse x)
  have hc_pos : 0 < sys.impulseResponseDeriv c := by
    rw [hce, sys.impulseResponse_zero, sub_zero, sub_zero]
    exact div_pos (sys.impulseResponse_pos sys.tStar_pos) sys.tStar_pos
  refine pos_of_continuous_of_ne_zero sys.continuous_impulseResponseDeriv hc_pos fun z hz ↦ ?_
  have hz_mem : z ∈ Set.Ioo 0 sys.tStar :=
    (convex_Ioo 0 sys.tStar).ordConnected.uIcc_subset hc ht hz
  rw [ne_eq, sys.impulseResponseDeriv_eq_zero_iff]
  rintro (rfl | rfl); exacts [lt_irrefl 0 hz_mem.1, lt_irrefl sys.tStar hz_mem.2]
/-- On $(t_*, \infty)$, the derivative of the impulse response is strictly negative:
$\dot{g}(t) < 0$. -/
theorem impulseResponseDeriv_neg_of_gt {t : ℝ} (ht : t ∈ Set.Ioi sys.tStar) :
    sys.impulseResponseDeriv t < 0 := by
  have hg_pos : 0 < sys.impulseResponse sys.tStar := sys.impulseResponse_pos sys.tStar_pos
  rcases Filter.eventually_atTop.mp
      (sys.tendsto_impulseResponse_atTop.eventually (gt_mem_nhds hg_pos)) with ⟨M, hM⟩
  let T : ℝ := max M (sys.tStar + 1)
  have hT_gt : sys.tStar < T := by grind
  have hT_lt : sys.impulseResponse T < sys.impulseResponse sys.tStar :=
    hM T (le_max_left M (sys.tStar + 1))
  obtain ⟨d, hd, hde⟩ := exists_hasDerivAt_eq_slope sys.impulseResponse
    sys.impulseResponseDeriv hT_gt sys.continuous_impulseResponse.continuousOn
    (fun x _ ↦ sys.hasDerivAt_impulseResponse x)
  have hd_neg : sys.impulseResponseDeriv d < 0 :=
    hde ▸ div_neg_of_neg_of_pos (sub_neg.mpr hT_lt) (sub_pos.mpr hT_gt)
  refine neg_of_continuous_of_ne_zero sys.continuous_impulseResponseDeriv hd_neg fun z hz ↦ ?_
  have hz_gt : sys.tStar < z := (convex_Ioi sys.tStar).ordConnected.uIcc_subset hd.1 ht hz
  rw [ne_eq, sys.impulseResponseDeriv_eq_zero_iff]
  rintro (rfl | rfl); exacts [not_lt_of_gt sys.tStar_pos hz_gt, lt_irrefl sys.tStar hz_gt]
/-- On $[t_*, \infty)$, the derivative of $g$ is nonpositive: $\dot{g}(t) \le 0$. -/
theorem impulseResponseDeriv_nonpos_of_ge {t : ℝ} (ht : sys.tStar ≤ t) :
    sys.impulseResponseDeriv t ≤ 0 := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [sys.impulseResponseDeriv_tStar]
  · exact (sys.impulseResponseDeriv_neg_of_gt hgt).le
/-- **Proposition 4**: the impulse response $g(t)$ is strictly increasing on $[0, t_*]$. -/
theorem strictMonoOn_impulseResponse_Icc :
    StrictMonoOn sys.impulseResponse (Set.Icc 0 sys.tStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 sys.tStar)
    sys.continuous_impulseResponse.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [sys.deriv_impulseResponse]; exact sys.impulseResponseDeriv_pos ht
/-- The impulse response $g(t)$ is strictly increasing on $[0, t_*)$. -/
theorem strictMonoOn_impulseResponse_Ico : StrictMonoOn sys.impulseResponse (Set.Ico 0 sys.tStar) :=
  sys.strictMonoOn_impulseResponse_Icc.mono Set.Ico_subset_Icc_self
/-- **Proposition 4**: the impulse response $g(t)$ is strictly decreasing on $[t_*, \infty)$. -/
theorem strictAntiOn_impulseResponse_Ici :
    StrictAntiOn sys.impulseResponse (Set.Ici sys.tStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici sys.tStar)
    sys.continuous_impulseResponse.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [sys.deriv_impulseResponse]
  exact sys.impulseResponseDeriv_neg_of_gt ht
/-- The impulse response $g(t)$ is strictly decreasing on $(t_*, \infty)$. -/
theorem strictAntiOn_impulseResponse_Ioi : StrictAntiOn sys.impulseResponse (Set.Ioi sys.tStar) :=
  sys.strictAntiOn_impulseResponse_Ici.mono Set.Ioi_subset_Ici_self
/-- **Proposition 4 (global peak on $[0, \infty)$)**: for all $t \ge 0$, $g(t) \le g(t_*)$. -/
theorem impulseResponse_le_tStar {t : ℝ} (ht : 0 ≤ t) :
    sys.impulseResponse t ≤ sys.impulseResponse sys.tStar := by
  rcases le_or_gt t sys.tStar with hle | hgt
  · exact sys.strictMonoOn_impulseResponse_Icc.monotoneOn ⟨ht, hle⟩ ⟨sys.tStar_pos.le, le_rfl⟩ hle
  · exact sys.strictAntiOn_impulseResponse_Ici.antitoneOn le_rfl hgt.le hgt.le
/-- Strict global maximum of $g$ at $t_*$ on $[0, \infty)$: for $t \ge 0$ with $t \ne t_*$,
$g(t) < g(t_*)$. -/
theorem impulseResponse_lt_tStar {t : ℝ} (ht : 0 ≤ t) (hne : t ≠ sys.tStar) :
    sys.impulseResponse t < sys.impulseResponse sys.tStar := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact sys.strictMonoOn_impulseResponse_Icc ⟨ht, hlt.le⟩ ⟨sys.tStar_pos.le, le_rfl⟩ hlt
  · exact sys.strictAntiOn_impulseResponse_Ici le_rfl hgt.le hgt
/-- For $t \ge 0$, $g(t) = g(t_*)$ if and only if $t = t_*$. -/
theorem impulseResponse_eq_tStar_iff {t : ℝ} (ht : 0 ≤ t) :
    sys.impulseResponse t = sys.impulseResponse sys.tStar ↔ t = sys.tStar :=
  ⟨fun heq ↦ by_contra fun hne ↦ (sys.impulseResponse_lt_tStar ht hne).ne heq, fun h ↦ h ▸ rfl⟩

/-! ### Partial Derivative $\frac{\partial z}{\partial \tau}(\tau, T)$ and Proposition 2 -/

/-- The partial derivative
$\frac{\partial z}{\partial \tau}(\tau, T) = C \mathrm{e}^{\tau A} (I - \mathrm{e}^{T A})^{-1} A B$
of the normalized 1-cycle output $z(\tau, T)$ with respect to $\tau$. -/
def zDerivTau (τ T : ℝ) : ℝ :=
  sys.output
    ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹ * sys.A).mulVec sys.B)
theorem zDerivTau_def (τ T : ℝ) : sys.zDerivTau τ T =
    sys.output ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹ *
      sys.A).mulVec sys.B) := by rfl
@[simp, grind =] theorem zDerivTau_apply (τ T : ℝ) : sys.zDerivTau τ T =
    ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹ *
      sys.A).mulVec sys.B) 2 := by rw [zDerivTau_def, output_apply]
/-- Modal coefficients $c_i(T) = \frac{w_i}{1 - \mathrm{e}^{-a_i T}}$ of $z(\cdot, T)$. -/
def zModalCoeff (T : ℝ) (i : Fin 3) : ℝ := sys.modalWeight i / (1 - Real.exp (T * sys.poles i))
theorem zModalCoeff_def (T : ℝ) (i : Fin 3) :
    sys.zModalCoeff T i = sys.modalWeight i / (1 - Real.exp (T * sys.poles i)) := by rfl
@[simp, grind =] theorem zModalCoeff_apply (T : ℝ) (i : Fin 3) :
    sys.zModalCoeff T i = sys.modalWeight i / (1 - Real.exp (T * sys.poles i)) := by rfl
/-- For $T > 0$, each modal coefficient $c_i(T)$ is nonzero. -/
theorem zModalCoeff_ne_zero {T : ℝ} (hT : 0 < T) (i : Fin 3) : sys.zModalCoeff T i ≠ 0 := by
  rw [zModalCoeff_apply]
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  exact div_ne_zero (sys.modalWeight_ne_zero i) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)).ne'
/-- For $T > 0$, $\sum_{i=1}^3 |c_i(T) (-a_i)| > 0$. -/
theorem sum_abs_zModalCoeff_mul_poles_pos {T : ℝ} (hT : 0 < T) :
    0 < ∑ i : Fin 3, |sys.zModalCoeff T i * sys.poles i| :=
  sum_abs_pos_iff_exists_ne_zero.mpr
    ⟨0, mul_ne_zero (sys.zModalCoeff_ne_zero hT 0) (sys.poles_neg 0).ne⟩
/-- Modal representation: $z(\tau, T) = \sum_{i=1}^3 c_i(T) \mathrm{e}^{-a_i \tau}$ for $T > 0$. -/
theorem zOutput_eq_expPoly (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zOutput τ T = expPoly sys.poles (sys.zModalCoeff T) τ := by
  rw [zOutput_def, sys.exp_smul_A τ, sys.inv_one_sub_exp_smul_A hT, ← sys.opitzMatrix_mul,
    sys.output_opitzMatrix_mulVec_B, expPoly_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [zModalCoeff_apply, div_eq_mul_inv]; ring
/-- Modal representation of $\frac{\partial z}{\partial \tau}(\tau, T)$ for $T > 0$. -/
theorem zDerivTau_eq_expPoly (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zDerivTau τ T = expPoly sys.poles (fun i ↦ sys.zModalCoeff T i * sys.poles i) τ := by
  rw [zDerivTau_def, sys.exp_smul_A τ, sys.inv_one_sub_exp_smul_A hT, ← sys.opitzMatrix_id,
    ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul, sys.output_opitzMatrix_mulVec_B, expPoly_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [zModalCoeff_apply, div_eq_mul_inv]; ring
/-- For $T > 0$, $\tau \mapsto z(\tau, T)$ has derivative `sys.zDerivTau τ T` at $\tau$. -/
theorem hasDerivAt_zOutput (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s ↦ sys.zOutput s T) (sys.zDerivTau τ T) τ := by
  rw [funext fun s ↦ sys.zOutput_eq_expPoly s hT, sys.zDerivTau_eq_expPoly τ hT]
  exact hasDerivAt_expPoly sys.poles (sys.zModalCoeff T) τ
theorem deriv_zOutput (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    deriv (fun s ↦ sys.zOutput s T) τ = sys.zDerivTau τ T := (sys.hasDerivAt_zOutput τ hT).deriv
/-- For $T > 0$, $\tau \mapsto z(\tau, T)$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_zOutput {T : ℝ} (hT : 0 < T) : Differentiable ℝ (fun s ↦ sys.zOutput s T) :=
  fun τ ↦ (sys.hasDerivAt_zOutput τ hT).differentiableAt
/-- For $T > 0$, $\tau \mapsto z(\tau, T)$ is continuous on $\mathbb{R}$. -/
theorem continuous_zOutput {T : ℝ} (hT : 0 < T) : Continuous (fun s ↦ sys.zOutput s T) :=
  (sys.differentiable_zOutput hT).continuous
/-- For $T > 0$, $\tau \mapsto \frac{\partial z}{\partial \tau}(\tau, T)$ is continuous. -/
theorem continuous_zDerivTau {T : ℝ} (hT : 0 < T) : Continuous (fun s ↦ sys.zDerivTau s T) := by
  rw [funext fun s ↦ sys.zDerivTau_eq_expPoly s hT]
  exact continuous_expPoly sys.poles (fun i ↦ sys.zModalCoeff T i * sys.poles i)
/-- Boundary value at $\tau = 0$ for $T > 0$: $\frac{\partial z}{\partial \tau}(0, T) = C A X_T$. -/
theorem zDerivTau_zero {T : ℝ} (hT : 0 < T) :
    sys.zDerivTau 0 T = sys.output (sys.A.mulVec (sys.fixedPointUnit T)) := by
  rw [zDerivTau_def, zero_smul, NormedSpace.exp_zero, one_mul,
    sys.inv_one_sub_exp_smul_A hT, ← sys.opitzMatrix_id,
    (sys.opitzMatrix_comm _ _).eq, sys.opitzMatrix_id, ← sys.inv_one_sub_exp_smul_A hT,
    ← mulVec_mulVec, sys.inv_one_sub_exp_smul_A_mulVec_B hT, mulVec_add, output_add,
    sys.output_A_mulVec_B, add_zero]
/-- Periodicity at the endpoints of $[0, T]$ for $T > 0$:
$\frac{\partial z}{\partial \tau}(T, T) = \frac{\partial z}{\partial \tau}(0, T)$. -/
theorem zDerivTau_self {T : ℝ} (hT : 0 < T) : sys.zDerivTau T T = sys.zDerivTau 0 T := by
  rw [← sub_eq_zero, sys.zDerivTau_eq_expPoly T hT, sys.zDerivTau_eq_expPoly 0 hT,
    expPoly_apply, expPoly_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      sys.zModalCoeff T i * sys.poles i * Real.exp (T * sys.poles i) -
        sys.zModalCoeff T i * sys.poles i * Real.exp (0 * sys.poles i) =
      -(sys.modalWeight i * sys.poles i) := by
    intro i _
    have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
    have hne : 1 - Real.exp (T * sys.poles i) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)).ne'
    rw [zModalCoeff_apply, zero_mul, Real.exp_zero, mul_one]; field_simp; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sys.sum_modalWeight_mul_poles, neg_zero]
/-- Strict negativity of $\frac{\partial z}{\partial \tau}(0, T) < 0$ for $T > 0$. -/
theorem zDerivTau_zero_neg {T : ℝ} (hT : 0 < T) : sys.zDerivTau 0 T < 0 := by
  rw [sys.zDerivTau_zero hT]; exact sys.output_A_mulVec_fixedPointUnit_neg hT
/-- Strict negativity of $\frac{\partial z}{\partial \tau}(T, T) < 0$ for $T > 0$. -/
theorem zDerivTau_self_neg {T : ℝ} (hT : 0 < T) : sys.zDerivTau T T < 0 := by
  rw [sys.zDerivTau_self hT]; exact sys.zDerivTau_zero_neg hT

private lemma exists_zDerivTau_roots {T : ℝ} (hT : 0 < T) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < T ∧
      IsMinOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) τ₁ ∧
      IsMaxOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) τ₂ ∧
      sys.zOutput τ₁ T < sys.zOutput 0 T ∧ sys.zOutput 0 T < sys.zOutput τ₂ T ∧
      (∀ τ : ℝ, sys.zDerivTau τ T = 0 ↔ τ = τ₁ ∨ τ = τ₂) := by
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hcont : ContinuousOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) :=
    (sys.continuous_zOutput hT).continuousOn
  obtain ⟨τ₁, hτ₁_mem, hτ₁_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0T⟩ hcont
  obtain ⟨τ₂, hτ₂_mem, hτ₂_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0T⟩ hcont
  have hnot_min0 : ¬ IsMinOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) 0 :=
    not_isMinOn_Icc_left_of_deriv_neg hT (sys.hasDerivAt_zOutput 0 hT) (sys.zDerivTau_zero_neg hT)
  have hnot_maxT : ¬ IsMaxOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) T :=
    not_isMaxOn_Icc_right_of_deriv_neg hT (sys.hasDerivAt_zOutput T hT) (sys.zDerivTau_self_neg hT)
  have hτ₁_lt0 : sys.zOutput τ₁ T < sys.zOutput 0 T :=
    lt_of_le_of_ne (hτ₁_min h0T) fun heq ↦ hnot_min0 fun τ hτ ↦ by
      change sys.zOutput 0 T ≤ sys.zOutput τ T; rw [← heq]; exact hτ₁_min hτ
  have hτ₂_gtT : sys.zOutput T T < sys.zOutput τ₂ T :=
    lt_of_le_of_ne (hτ₂_max hTT) fun heq ↦ hnot_maxT fun τ hτ ↦ by
      change sys.zOutput τ T ≤ sys.zOutput T T; rw [heq]; exact hτ₂_max hτ
  have hτ₂_gt0 : sys.zOutput 0 T < sys.zOutput τ₂ T := by rwa [sys.zOutput_zero_eq_self hT]
  have hτ₁_Ioo : τ₁ ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne hτ₁_mem.1 (by rintro rfl; exact lt_irrefl _ hτ₁_lt0),
      lt_of_le_of_ne hτ₁_mem.2
        (by rintro rfl; rw [← sys.zOutput_zero_eq_self hT] at hτ₁_lt0; exact lt_irrefl _ hτ₁_lt0)⟩
  have hτ₂_Ioo : τ₂ ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne hτ₂_mem.1 (by rintro rfl; exact lt_irrefl _ hτ₂_gt0),
      lt_of_le_of_ne hτ₂_mem.2 (by rintro rfl; exact lt_irrefl _ hτ₂_gtT)⟩
  have hderiv₁ : sys.zDerivTau τ₁ T = 0 :=
    (hτ₁_min.isLocalMin (Icc_mem_nhds hτ₁_Ioo.1 hτ₁_Ioo.2)).hasDerivAt_eq_zero
      (sys.hasDerivAt_zOutput τ₁ hT)
  have hderiv₂ : sys.zDerivTau τ₂ T = 0 :=
    (hτ₂_max.isLocalMax (Icc_mem_nhds hτ₂_Ioo.1 hτ₂_Ioo.2)).hasDerivAt_eq_zero
      (sys.hasDerivAt_zOutput τ₂ hT)
  have hne₁₂ : τ₁ ≠ τ₂ := fun h ↦ lt_asymm hτ₁_lt0 (h ▸ hτ₂_gt0)
  have hroots : ∀ τ : ℝ, sys.zDerivTau τ T = 0 ↔ τ = τ₁ ∨ τ = τ₂ := fun τ ↦ by
    refine ⟨fun hτ ↦ eq_or_eq_of_expPoly_fin3_eq_zero sys.poles_injective
      (sys.sum_abs_zModalCoeff_mul_poles_pos hT) ?_ ?_ hne₁₂ ?_, ?_⟩
    · rw [← sys.zDerivTau_eq_expPoly τ₁ hT, hderiv₁]
    · rw [← sys.zDerivTau_eq_expPoly τ₂ hT, hderiv₂]
    · rw [← sys.zDerivTau_eq_expPoly τ hT, hτ]
    · rintro (rfl | rfl); exacts [hderiv₁, hderiv₂]
  have hlt₁₂ : τ₁ < τ₂ := by
    rcases hne₁₂.lt_or_gt with hlt | hgt
    · exact hlt
    · exfalso
      have hneg_Ioo : ∀ τ ∈ Set.Ioo 0 τ₂, sys.zDerivTau τ T < 0 := fun τ hτ ↦ by
        refine neg_of_continuous_of_ne_zero (sys.continuous_zDerivTau hT)
          (sys.zDerivTau_zero_neg hT) fun z hz ↦ ?_
        have hz_lt : z < τ₂ := lt_of_le_of_lt ((Set.uIcc_of_le hτ.1.le ▸ hz).2) hτ.2
        rw [ne_eq, hroots]; rintro (rfl | rfl); exacts [lt_asymm hgt hz_lt, lt_irrefl _ hz_lt]
      have hanti : StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 τ₂) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ₂)
          (sys.continuous_zOutput hT).continuousOn fun τ hτ ↦ ?_
        rw [interior_Icc] at hτ; rw [sys.deriv_zOutput τ hT]; exact hneg_Ioo τ hτ
      exact lt_asymm hτ₂_gt0 (hanti ⟨le_rfl, hτ₂_Ioo.1.le⟩ ⟨hτ₂_Ioo.1.le, le_rfl⟩ hτ₂_Ioo.1)
  exact ⟨τ₁, τ₂, hτ₁_Ioo.1, hlt₁₂, hτ₂_Ioo.2, hτ₁_min, hτ₂_max, hτ₁_lt0, hτ₂_gt0, hroots⟩

/-- The interior minimum time $\tau_1(T)$ of $z(\cdot, T)$ on $[0, T]$. -/
def tau1 (T : ℝ) : ℝ := sInf {τ : ℝ | sys.zDerivTau τ T = 0}
theorem tau1_def (T : ℝ) : sys.tau1 T = sInf {τ : ℝ | sys.zDerivTau τ T = 0} := by rfl
/-- The interior maximum time $\tau_2(T)$ of $z(\cdot, T)$ on $[0, T]$. -/
def tau2 (T : ℝ) : ℝ := sSup {τ : ℝ | sys.zDerivTau τ T = 0}
theorem tau2_def (T : ℝ) : sys.tau2 T = sSup {τ : ℝ | sys.zDerivTau τ T = 0} := by rfl

private lemma tau1_tau2_spec {T : ℝ} (hT : 0 < T) :
    0 < sys.tau1 T ∧ sys.tau1 T < sys.tau2 T ∧ sys.tau2 T < T ∧
      IsMinOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) (sys.tau1 T) ∧
      IsMaxOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 T) (sys.tau2 T) ∧
      sys.zOutput (sys.tau1 T) T < sys.zOutput 0 T ∧
      sys.zOutput 0 T < sys.zOutput (sys.tau2 T) T ∧
      (∀ τ : ℝ, sys.zDerivTau τ T = 0 ↔ τ = sys.tau1 T ∨ τ = sys.tau2 T) := by
  obtain ⟨τ₁, τ₂, h0₁, h₁₂, h₂T, hmin, hmax, hlt0, hgt0, hroots⟩ := sys.exists_zDerivTau_roots hT
  have hleast : IsLeast {τ : ℝ | sys.zDerivTau τ T = 0} τ₁ :=
    ⟨(hroots τ₁).mpr (Or.inl rfl), fun τ hτ ↦ by
      rcases (hroots τ).mp hτ with rfl | rfl; exacts [le_rfl, h₁₂.le]⟩
  have hgreat : IsGreatest {τ : ℝ | sys.zDerivTau τ T = 0} τ₂ :=
    ⟨(hroots τ₂).mpr (Or.inr rfl), fun τ hτ ↦ by
      rcases (hroots τ).mp hτ with rfl | rfl; exacts [h₁₂.le, le_rfl]⟩
  rw [tau1_def, hleast.csInf_eq, tau2_def, hgreat.csSup_eq]
  exact ⟨h0₁, h₁₂, h₂T, hmin, hmax, hlt0, hgt0, hroots⟩

/-- **Proposition 2**: for $T > 0$, $0 < \tau_1(T)$. -/
theorem tau1_pos {T : ℝ} (hT : 0 < T) : 0 < sys.tau1 T := (sys.tau1_tau2_spec hT).1
/-- **Proposition 2**: for $T > 0$, $\tau_1(T) < \tau_2(T)$. -/
theorem tau1_lt_tau2 {T : ℝ} (hT : 0 < T) : sys.tau1 T < sys.tau2 T := (sys.tau1_tau2_spec hT).2.1
/-- **Proposition 2**: for $T > 0$, $\tau_2(T) < T$. -/
theorem tau2_lt_self {T : ℝ} (hT : 0 < T) : sys.tau2 T < T := (sys.tau1_tau2_spec hT).2.2.1
/-- For $T > 0$, $\tau_1(T) < T$. -/
theorem tau1_lt_self {T : ℝ} (hT : 0 < T) : sys.tau1 T < T :=
  (sys.tau1_lt_tau2 hT).trans (sys.tau2_lt_self hT)
/-- For $T > 0$, $0 < \tau_2(T)$. -/
theorem tau2_pos {T : ℝ} (hT : 0 < T) : 0 < sys.tau2 T :=
  (sys.tau1_pos hT).trans (sys.tau1_lt_tau2 hT)
/-- For $T > 0$, $\tau_1(T) \in (0, T)$. -/
theorem tau1_mem_Ioo {T : ℝ} (hT : 0 < T) : sys.tau1 T ∈ Set.Ioo 0 T :=
  ⟨sys.tau1_pos hT, sys.tau1_lt_self hT⟩
/-- For $T > 0$, $\tau_2(T) \in (0, T)$. -/
theorem tau2_mem_Ioo {T : ℝ} (hT : 0 < T) : sys.tau2 T ∈ Set.Ioo 0 T :=
  ⟨sys.tau2_pos hT, sys.tau2_lt_self hT⟩
/-- For $T > 0$, $\tau_1(T) \in [0, T]$. -/
theorem tau1_mem_Icc {T : ℝ} (hT : 0 < T) : sys.tau1 T ∈ Set.Icc 0 T :=
  ⟨(sys.tau1_pos hT).le, (sys.tau1_lt_self hT).le⟩
/-- For $T > 0$, $\tau_2(T) \in [0, T]$. -/
theorem tau2_mem_Icc {T : ℝ} (hT : 0 < T) : sys.tau2 T ∈ Set.Icc 0 T :=
  ⟨(sys.tau2_pos hT).le, (sys.tau2_lt_self hT).le⟩

/-- **Proposition 2 (`\label{eq:roots_dy}`)**: for $T > 0$,
$\frac{\partial z}{\partial \tau}(\tau, T) = 0 \leftrightarrow
\tau = \tau_1(T) \vee \tau = \tau_2(T)$. -/
theorem zDerivTau_eq_zero_iff {T : ℝ} (hT : 0 < T) (τ : ℝ) :
    sys.zDerivTau τ T = 0 ↔ τ = sys.tau1 T ∨ τ = sys.tau2 T :=
  (sys.tau1_tau2_spec hT).2.2.2.2.2.2.2 τ
/-- For $T > 0$, $\frac{\partial z}{\partial \tau}(\tau_1(T), T) = 0$. -/
theorem zDerivTau_tau1 {T : ℝ} (hT : 0 < T) : sys.zDerivTau (sys.tau1 T) T = 0 :=
  (sys.zDerivTau_eq_zero_iff hT (sys.tau1 T)).mpr (Or.inl rfl)
/-- For $T > 0$, $\frac{\partial z}{\partial \tau}(\tau_2(T), T) = 0$. -/
theorem zDerivTau_tau2 {T : ℝ} (hT : 0 < T) : sys.zDerivTau (sys.tau2 T) T = 0 :=
  (sys.zDerivTau_eq_zero_iff hT (sys.tau2 T)).mpr (Or.inr rfl)

/-- The minimum value $z_{\min}(T) = z(\tau_1(T), T)$ on $[0, T]$ (`\label{eq:z_min}`). -/
def zMin (T : ℝ) : ℝ := sys.zOutput (sys.tau1 T) T
theorem zMin_def (T : ℝ) : sys.zMin T = sys.zOutput (sys.tau1 T) T := by rfl
@[simp, grind =] theorem zMin_apply (T : ℝ) : sys.zMin T = sys.zOutput (sys.tau1 T) T := by rfl
/-- The maximum value $z_{\max}(T) = z(\tau_2(T), T)$ on $[0, T]$ (`\label{eq:z_max}`). -/
def zMax (T : ℝ) : ℝ := sys.zOutput (sys.tau2 T) T
theorem zMax_def (T : ℝ) : sys.zMax T = sys.zOutput (sys.tau2 T) T := by rfl
@[simp, grind =] theorem zMax_apply (T : ℝ) : sys.zMax T = sys.zOutput (sys.tau2 T) T := by rfl
/-- The minimum value $y_{\min}(\lambda, T) = \lambda z_{\min}(T)$ (`\label{eq:y_min}`). -/
def yMin (lam T : ℝ) : ℝ := lam * sys.zMin T
theorem yMin_def (lam T : ℝ) : sys.yMin lam T = lam * sys.zMin T := by rfl
@[simp, grind =] theorem yMin_apply (lam T : ℝ) :
    sys.yMin lam T = lam * sys.zOutput (sys.tau1 T) T := by rfl
/-- The maximum value $y_{\max}(\lambda, T) = \lambda z_{\max}(T)$ (`\label{eq:y_max}`). -/
def yMax (lam T : ℝ) : ℝ := lam * sys.zMax T
theorem yMax_def (lam T : ℝ) : sys.yMax lam T = lam * sys.zMax T := by rfl
@[simp, grind =] theorem yMax_apply (lam T : ℝ) :
    sys.yMax lam T = lam * sys.zOutput (sys.tau2 T) T := by rfl

/-- For $T > 0$, $z_{\min}(T) < z(0, T)$. -/
theorem zMin_lt_zOutput_zero {T : ℝ} (hT : 0 < T) : sys.zMin T < sys.zOutput 0 T :=
  (sys.tau1_tau2_spec hT).2.2.2.2.2.1
/-- For $T > 0$, $z(0, T) < z_{\max}(T)$. -/
theorem zOutput_zero_lt_zMax {T : ℝ} (hT : 0 < T) : sys.zOutput 0 T < sys.zMax T :=
  (sys.tau1_tau2_spec hT).2.2.2.2.2.2.1
/-- For $T > 0$, $z_{\min}(T) < z_{\max}(T)$. -/
theorem zMin_lt_zMax {T : ℝ} (hT : 0 < T) : sys.zMin T < sys.zMax T :=
  (sys.zMin_lt_zOutput_zero hT).trans (sys.zOutput_zero_lt_zMax hT)

/-- **Proposition 2**: for $T > 0$ and $\tau < \tau_1(T)$,
$\frac{\partial z}{\partial \tau}(\tau, T) < 0$. -/
theorem zDerivTau_neg_of_lt_tau1 {τ T : ℝ} (hT : 0 < T) (hτ : τ < sys.tau1 T) :
    sys.zDerivTau τ T < 0 := by
  refine neg_of_continuous_of_ne_zero (sys.continuous_zDerivTau hT)
    (sys.zDerivTau_zero_neg hT) fun z hz ↦ ?_
  have hz_lt : z < sys.tau1 T :=
    (convex_Iio (sys.tau1 T)).ordConnected.uIcc_subset (sys.tau1_pos hT) hτ hz
  rw [ne_eq, sys.zDerivTau_eq_zero_iff hT]
  rintro (rfl | rfl); exacts [lt_irrefl _ hz_lt, lt_asymm (sys.tau1_lt_tau2 hT) hz_lt]
/-- On $(0, \tau_1(T))$, $\frac{\partial z}{\partial \tau}(\tau, T) < 0$. -/
theorem zDerivTau_neg_on_Ioo_zero_tau1 {τ T : ℝ} (hT : 0 < T)
    (hτ : τ ∈ Set.Ioo 0 (sys.tau1 T)) : sys.zDerivTau τ T < 0 :=
  sys.zDerivTau_neg_of_lt_tau1 hT hτ.2
/-- **Proposition 2**: for $T > 0$ and $\tau \in (\tau_1(T), \tau_2(T))$,
$\frac{\partial z}{\partial \tau}(\tau, T) > 0$. -/
theorem zDerivTau_pos_of_mem_Ioo {τ T : ℝ} (hT : 0 < T)
    (hτ : τ ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T)) : 0 < sys.zDerivTau τ T := by
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s ↦ sys.zOutput s T)
    (fun s ↦ sys.zDerivTau s T) (sys.tau1_lt_tau2 hT) (sys.continuous_zOutput hT).continuousOn
    (fun x _ ↦ sys.hasDerivAt_zOutput x hT)
  have hc_pos : 0 < sys.zDerivTau c T :=
    hce ▸ div_pos (sub_pos.mpr (sys.zMin_lt_zMax hT)) (sub_pos.mpr (sys.tau1_lt_tau2 hT))
  refine pos_of_continuous_of_ne_zero (sys.continuous_zDerivTau hT) hc_pos fun z hz ↦ ?_
  have hz_mem : z ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T) :=
    (convex_Ioo (sys.tau1 T) (sys.tau2 T)).ordConnected.uIcc_subset hc hτ hz
  rw [ne_eq, sys.zDerivTau_eq_zero_iff hT]
  rintro (rfl | rfl); exacts [lt_irrefl _ hz_mem.1, lt_irrefl _ hz_mem.2]
/-- **Proposition 2**: for $T > 0$ and $\tau > \tau_2(T)$,
$\frac{\partial z}{\partial \tau}(\tau, T) < 0$. -/
theorem zDerivTau_neg_of_tau2_lt {τ T : ℝ} (hT : 0 < T) (hτ : sys.tau2 T < τ) :
    sys.zDerivTau τ T < 0 := by
  refine neg_of_continuous_of_ne_zero (sys.continuous_zDerivTau hT)
    (sys.zDerivTau_self_neg hT) fun z hz ↦ ?_
  have hz_gt : sys.tau2 T < z :=
    (convex_Ioi (sys.tau2 T)).ordConnected.uIcc_subset (sys.tau2_lt_self hT) hτ hz
  rw [ne_eq, sys.zDerivTau_eq_zero_iff hT]
  rintro (rfl | rfl); exacts [lt_asymm (sys.tau1_lt_tau2 hT) hz_gt, lt_irrefl _ hz_gt]
/-- On $(\tau_2(T), T)$, $\frac{\partial z}{\partial \tau}(\tau, T) < 0$. -/
theorem zDerivTau_neg_on_Ioo_tau2_self {τ T : ℝ} (hT : 0 < T)
    (hτ : τ ∈ Set.Ioo (sys.tau2 T) T) : sys.zDerivTau τ T < 0 :=
  sys.zDerivTau_neg_of_tau2_lt hT hτ.1

/-- **Proposition 2**: for $T > 0$, $z(\cdot, T)$ is strictly decreasing on $(-\infty, \tau_1]$. -/
theorem strictAntiOn_zOutput_Iic_tau1 {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Iic (sys.tau1 T)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (sys.tau1 T))
    (sys.continuous_zOutput hT).continuousOn fun τ hτ ↦ ?_
  rw [interior_Iic] at hτ; rw [sys.deriv_zOutput τ hT]; exact sys.zDerivTau_neg_of_lt_tau1 hT hτ
/-- For $T > 0$, $z(\cdot, T)$ is strictly decreasing on $[0, \tau_1(T)]$. -/
theorem strictAntiOn_zOutput_Icc_zero_tau1 {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Icc 0 (sys.tau1 T)) :=
  (sys.strictAntiOn_zOutput_Iic_tau1 hT).mono Set.Icc_subset_Iic_self
/-- For $T > 0$, $z(\cdot, T)$ is strictly decreasing on $(0, \tau_1(T))$. -/
theorem strictAntiOn_zOutput_Ioo_zero_tau1 {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Ioo 0 (sys.tau1 T)) :=
  (sys.strictAntiOn_zOutput_Icc_zero_tau1 hT).mono Set.Ioo_subset_Icc_self
/-- **Proposition 2**: for $T > 0$, $z(\cdot, T)$ is strictly increasing on $[\tau_1, \tau_2]$. -/
theorem strictMonoOn_zOutput_Icc_tau1_tau2 {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (fun τ ↦ sys.zOutput τ T) (Set.Icc (sys.tau1 T) (sys.tau2 T)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (sys.tau1 T) (sys.tau2 T))
    (sys.continuous_zOutput hT).continuousOn fun τ hτ ↦ ?_
  rw [interior_Icc] at hτ; rw [sys.deriv_zOutput τ hT]; exact sys.zDerivTau_pos_of_mem_Ioo hT hτ
/-- For $T > 0$, $z(\cdot, T)$ is strictly increasing on $(\tau_1(T), \tau_2(T))$. -/
theorem strictMonoOn_zOutput_Ioo_tau1_tau2 {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (fun τ ↦ sys.zOutput τ T) (Set.Ioo (sys.tau1 T) (sys.tau2 T)) :=
  (sys.strictMonoOn_zOutput_Icc_tau1_tau2 hT).mono Set.Ioo_subset_Icc_self
/-- **Proposition 2**: for $T > 0$, $z(\cdot, T)$ is strictly decreasing on $[\tau_2, \infty)$. -/
theorem strictAntiOn_zOutput_Ici_tau2 {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Ici (sys.tau2 T)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (sys.tau2 T))
    (sys.continuous_zOutput hT).continuousOn fun τ hτ ↦ ?_
  rw [interior_Ici] at hτ; rw [sys.deriv_zOutput τ hT]; exact sys.zDerivTau_neg_of_tau2_lt hT hτ
/-- For $T > 0$, $z(\cdot, T)$ is strictly decreasing on $[\tau_2(T), T]$. -/
theorem strictAntiOn_zOutput_Icc_tau2_self {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Icc (sys.tau2 T) T) :=
  (sys.strictAntiOn_zOutput_Ici_tau2 hT).mono Set.Icc_subset_Ici_self
/-- For $T > 0$, $z(\cdot, T)$ is strictly decreasing on $(\tau_2(T), T)$. -/
theorem strictAntiOn_zOutput_Ioo_tau2_self {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.zOutput τ T) (Set.Ioo (sys.tau2 T) T) :=
  (sys.strictAntiOn_zOutput_Icc_tau2_self hT).mono Set.Ioo_subset_Icc_self

/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly decreasing on $(-\infty, \tau_1(T)]$. -/
theorem strictAntiOn_yOneCycle_Iic_tau1 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Iic (sys.tau1 T)) := by
  intro x hx y hy hxy; simp only [yOneCycle_apply]
  exact mul_lt_mul_of_pos_left (sys.strictAntiOn_zOutput_Iic_tau1 hT hx hy hxy) hlam
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly decreasing on $[0, \tau_1(T)]$. -/
theorem strictAntiOn_yOneCycle_Icc_zero_tau1 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Icc 0 (sys.tau1 T)) :=
  (sys.strictAntiOn_yOneCycle_Iic_tau1 hlam hT).mono Set.Icc_subset_Iic_self
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly decreasing on $(0, \tau_1(T))$. -/
theorem strictAntiOn_yOneCycle_Ioo_zero_tau1 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Ioo 0 (sys.tau1 T)) :=
  (sys.strictAntiOn_yOneCycle_Icc_zero_tau1 hlam hT).mono Set.Ioo_subset_Icc_self
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly increasing on $[\tau_1(T), \tau_2(T)]$. -/
theorem strictMonoOn_yOneCycle_Icc_tau1_tau2 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictMonoOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Icc (sys.tau1 T) (sys.tau2 T)) := by
  intro x hx y hy hxy; simp only [yOneCycle_apply]
  exact mul_lt_mul_of_pos_left (sys.strictMonoOn_zOutput_Icc_tau1_tau2 hT hx hy hxy) hlam
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly increasing on $(\tau_1(T), \tau_2(T))$. -/
theorem strictMonoOn_yOneCycle_Ioo_tau1_tau2 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictMonoOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Ioo (sys.tau1 T) (sys.tau2 T)) :=
  (sys.strictMonoOn_yOneCycle_Icc_tau1_tau2 hlam hT).mono Set.Ioo_subset_Icc_self
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly decreasing on $[\tau_2(T), \infty)$. -/
theorem strictAntiOn_yOneCycle_Ici_tau2 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Ici (sys.tau2 T)) := by
  intro x hx y hy hxy; simp only [yOneCycle_apply]
  exact mul_lt_mul_of_pos_left (sys.strictAntiOn_zOutput_Ici_tau2 hT hx hy hxy) hlam
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly decreasing on $[\tau_2(T), T]$. -/
theorem strictAntiOn_yOneCycle_Icc_tau2_self {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Icc (sys.tau2 T) T) :=
  (sys.strictAntiOn_yOneCycle_Ici_tau2 hlam hT).mono Set.Icc_subset_Ici_self
/-- For $\lambda > 0$ and $T > 0$, $y(\cdot)$ is strictly decreasing on $(\tau_2(T), T)$. -/
theorem strictAntiOn_yOneCycle_Ioo_tau2_self {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (fun τ ↦ sys.yOneCycle lam τ T) (Set.Ioo (sys.tau2 T) T) :=
  (sys.strictAntiOn_yOneCycle_Icc_tau2_self hlam hT).mono Set.Ioo_subset_Icc_self

/-- **Proposition 2**: for $T > 0$ and $\tau \in [0, T]$, $z_{\min}(T) \le z(\tau, T)$. -/
theorem zMin_le_zOutput {τ T : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T) :
    sys.zMin T ≤ sys.zOutput τ T := (sys.tau1_tau2_spec hT).2.2.2.1 hτ
/-- Strict minimum on $[0, T]$: for $\tau \in [0, T]$ with $\tau \ne \tau_1(T)$,
$z_{\min}(T) < z(\tau, T)$. -/
theorem zMin_lt_zOutput {τ T : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T)
    (hne : τ ≠ sys.tau1 T) : sys.zMin T < sys.zOutput τ T := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact sys.strictAntiOn_zOutput_Iic_tau1 hT hlt.le le_rfl hlt
  · rcases le_or_gt τ (sys.tau2 T) with hle₂ | hgt₂
    · exact sys.strictMonoOn_zOutput_Icc_tau1_tau2 hT
        ⟨le_rfl, (sys.tau1_lt_tau2 hT).le⟩ ⟨hgt.le, hle₂⟩ hgt
    · have h1 : sys.zMin T < sys.zOutput 0 T := sys.zMin_lt_zOutput_zero hT
      have h2 : sys.zOutput 0 T = sys.zOutput T T := sys.zOutput_zero_eq_self hT
      have h3 : sys.zOutput T T ≤ sys.zOutput τ T :=
        (sys.strictAntiOn_zOutput_Ici_tau2 hT).antitoneOn hgt₂.le (sys.tau2_lt_self hT).le hτ.2
      linarith
/-- For $T > 0$ and $\tau \in [0, T]$, $z(\tau, T) = z_{\min}(T) \leftrightarrow
\tau = \tau_1(T)$. -/
theorem zOutput_eq_zMin_iff {τ T : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T) :
    sys.zOutput τ T = sys.zMin T ↔ τ = sys.tau1 T :=
  ⟨fun heq ↦ by_contra fun hne ↦ (sys.zMin_lt_zOutput hT hτ hne).ne' heq, fun h ↦ h ▸ rfl⟩
/-- **Proposition 2**: for $T > 0$ and $\tau \in [0, T]$, $z(\tau, T) \le z_{\max}(T)$. -/
theorem zOutput_le_zMax {τ T : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T) :
    sys.zOutput τ T ≤ sys.zMax T := (sys.tau1_tau2_spec hT).2.2.2.2.1 hτ
/-- Strict maximum on $[0, T]$: for $\tau \in [0, T]$ with $\tau \ne \tau_2(T)$,
$z(\tau, T) < z_{\max}(T)$. -/
theorem zOutput_lt_zMax {τ T : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T)
    (hne : τ ≠ sys.tau2 T) : sys.zOutput τ T < sys.zMax T := by
  rcases hne.lt_or_gt with hlt | hgt
  · rcases le_or_gt (sys.tau1 T) τ with hge₁ | hlt₁
    · exact sys.strictMonoOn_zOutput_Icc_tau1_tau2 hT
        ⟨hge₁, hlt.le⟩ ⟨(sys.tau1_lt_tau2 hT).le, le_rfl⟩ hlt
    · have h1 : sys.zOutput τ T ≤ sys.zOutput 0 T :=
        (sys.strictAntiOn_zOutput_Iic_tau1 hT).antitoneOn (sys.tau1_pos hT).le hlt₁.le hτ.1
      exact lt_of_le_of_lt h1 (sys.zOutput_zero_lt_zMax hT)
  · exact sys.strictAntiOn_zOutput_Ici_tau2 hT le_rfl hgt.le hgt
/-- For $T > 0$ and $\tau \in [0, T]$, $z(\tau, T) = z_{\max}(T) \leftrightarrow
\tau = \tau_2(T)$. -/
theorem zOutput_eq_zMax_iff {τ T : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T) :
    sys.zOutput τ T = sys.zMax T ↔ τ = sys.tau2 T :=
  ⟨fun heq ↦ by_contra fun hne ↦ (sys.zOutput_lt_zMax hT hτ hne).ne heq, fun h ↦ h ▸ rfl⟩

/-- **Proposition 2**: for $T > 0$, $0 < z_{\min}(T)$. -/
theorem zMin_pos {T : ℝ} (hT : 0 < T) : 0 < sys.zMin T := sys.zOutput_pos (sys.tau1_pos hT).le hT
/-- **Proposition 2**: for $T > 0$, $0 < z_{\max}(T)$. -/
theorem zMax_pos {T : ℝ} (hT : 0 < T) : 0 < sys.zMax T :=
  (sys.zMin_pos hT).trans (sys.zMin_lt_zMax hT)
/-- **Proposition 2**: for $T > 0$, $z_{\min}(T) < X_{T, 3}$. -/
theorem zMin_lt_fixedPointUnit_two {T : ℝ} (hT : 0 < T) : sys.zMin T < sys.fixedPointUnit T 2 := by
  rw [← sys.zOutput_self hT, ← sys.zOutput_zero_eq_self hT]; exact sys.zMin_lt_zOutput_zero hT
/-- **Proposition 2**: for $T > 0$, $X_{T, 3} < z_{\max}(T)$. -/
theorem fixedPointUnit_two_lt_zMax {T : ℝ} (hT : 0 < T) : sys.fixedPointUnit T 2 < sys.zMax T := by
  rw [← sys.zOutput_self hT, ← sys.zOutput_zero_eq_self hT]; exact sys.zOutput_zero_lt_zMax hT

/-- **Proposition 2 (`\label{eq:y_min}`)**: for $\lambda, T > 0$, $0 < y_{\min}(\lambda, T)$. -/
theorem yMin_pos {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) : 0 < sys.yMin lam T :=
  mul_pos hlam (sys.zMin_pos hT)
/-- **Proposition 2 (`\label{eq:y_min}`)**: for $\lambda, T > 0$, $y_{\min}(\lambda, T) < X_3$. -/
theorem yMin_lt_fixedPointVec_two {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    sys.yMin lam T < sys.fixedPointVec lam T 2 := by
  rw [yMin_def, fixedPointVec_apply]
  exact mul_lt_mul_of_pos_left (sys.zMin_lt_fixedPointUnit_two hT) hlam
/-- **Proposition 2 (`\label{eq:y_max}`)**: for $\lambda, T > 0$, $X_3 < y_{\max}(\lambda, T)$. -/
theorem fixedPointVec_two_lt_yMax {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    sys.fixedPointVec lam T 2 < sys.yMax lam T := by
  rw [yMax_def, fixedPointVec_apply]
  exact mul_lt_mul_of_pos_left (sys.fixedPointUnit_two_lt_zMax hT) hlam
/-- For $\lambda > 0$ and $T > 0$, $y_{\min}(\lambda, T) < y_{\max}(\lambda, T)$. -/
theorem yMin_lt_yMax {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    sys.yMin lam T < sys.yMax lam T := mul_lt_mul_of_pos_left (sys.zMin_lt_zMax hT) hlam
/-- **Proposition 2 (`\label{eq:y_min}`)**: for $\lambda, T > 0$ and $\tau \in [0, T]$,
$y_{\min}(\lambda, T) \le y(\tau)$. -/
theorem yMin_le_yOneCycle {lam τ T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hτ : τ ∈ Set.Icc 0 T) : sys.yMin lam T ≤ sys.yOneCycle lam τ T := by
  rw [yMin_def, yOneCycle_def]; exact mul_le_mul_of_nonneg_left (sys.zMin_le_zOutput hT hτ) hlam.le
/-- **Proposition 2 (`\label{eq:y_max}`)**: for $\lambda, T > 0$ and $\tau \in [0, T]$,
$y(\tau) \le y_{\max}(\lambda, T)$. -/
theorem yOneCycle_le_yMax {lam τ T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hτ : τ ∈ Set.Icc 0 T) : sys.yOneCycle lam τ T ≤ sys.yMax lam T := by
  rw [yMax_def, yOneCycle_def]; exact mul_le_mul_of_nonneg_left (sys.zOutput_le_zMax hT hτ) hlam.le
/-- **Proposition 2**: for $\lambda, T > 0$ and $\tau \in [0, T]$,
$y_{\min}(\lambda, T) \le y(\tau) \le y_{\max}(\lambda, T)$. -/
theorem yMin_le_yOneCycle_and_le_yMax {lam τ T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hτ : τ ∈ Set.Icc 0 T) :
    sys.yMin lam T ≤ sys.yOneCycle lam τ T ∧ sys.yOneCycle lam τ T ≤ sys.yMax lam T :=
  ⟨sys.yMin_le_yOneCycle hlam hT hτ, sys.yOneCycle_le_yMax hlam hT hτ⟩

/-! ### Geometric Series Expansion and Corollary 5 (`0 < \tau_1(T) < \tau_2(T) < t_*`) -/

private lemma hasSum_modal_exp (τ : ℝ) {T : ℝ} (hT : 0 < T) (i : Fin 3) :
    HasSum (fun k : ℕ ↦ Real.exp ((τ + (k : ℝ) * T) * sys.poles i))
      (Real.exp (τ * sys.poles i) / (1 - Real.exp (T * sys.poles i))) := by
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hlt : Real.exp (T * sys.poles i) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
    (Real.exp (τ * sys.poles i))
  rw [← div_eq_mul_inv] at hgeom
  have hfun : (fun k : ℕ ↦ Real.exp (τ * sys.poles i) * Real.exp (T * sys.poles i) ^ k) =
      fun k : ℕ ↦ Real.exp ((τ + (k : ℝ) * T) * sys.poles i) := by
    ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rwa [hfun] at hgeom

/-- Series expansion of $z(\tau, T)$ for $T > 0$: $z(\tau, T) = \sum_{k=0}^\infty g(\tau + k T)$. -/
theorem hasSum_impulseResponse_zOutput (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasSum (fun k : ℕ ↦ sys.impulseResponse (τ + (k : ℝ) * T)) (sys.zOutput τ T) := by
  have hsum : HasSum
      (fun k : ℕ ↦ ∑ i : Fin 3, sys.modalWeight i * Real.exp ((τ + (k : ℝ) * T) * sys.poles i))
      (∑ i : Fin 3,
        sys.modalWeight i * (Real.exp (τ * sys.poles i) / (1 - Real.exp (T * sys.poles i)))) :=
    hasSum_sum fun i _ ↦ (sys.hasSum_modal_exp τ hT i).mul_left (sys.modalWeight i)
  have hfun :
      (fun k : ℕ ↦ ∑ i : Fin 3, sys.modalWeight i * Real.exp ((τ + (k : ℝ) * T) * sys.poles i)) =
        fun k : ℕ ↦ sys.impulseResponse (τ + (k : ℝ) * T) := by
    ext k; rw [sys.impulseResponse_eq_expPoly, expPoly_apply]
  have hrhs : (∑ i : Fin 3,
      sys.modalWeight i * (Real.exp (τ * sys.poles i) / (1 - Real.exp (T * sys.poles i)))) =
        sys.zOutput τ T := by
    rw [sys.zOutput_eq_expPoly τ hT, expPoly_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [zModalCoeff_apply]; ring
  rwa [hfun, hrhs] at hsum
/-- Series expansion of $\frac{\partial z}{\partial \tau}(\tau, T)$ for $T > 0$ (line 345):
$\frac{\partial z}{\partial \tau}(\tau, T) = \sum_{k=0}^\infty \dot{g}(\tau + k T)$. -/
theorem hasSum_impulseResponseDeriv_zDerivTau (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasSum (fun k : ℕ ↦ sys.impulseResponseDeriv (τ + (k : ℝ) * T)) (sys.zDerivTau τ T) := by
  have hsum : HasSum
      (fun k : ℕ ↦ ∑ i : Fin 3,
        (sys.modalWeight i * sys.poles i) * Real.exp ((τ + (k : ℝ) * T) * sys.poles i))
      (∑ i : Fin 3,
        (sys.modalWeight i * sys.poles i) *
          (Real.exp (τ * sys.poles i) / (1 - Real.exp (T * sys.poles i)))) :=
    hasSum_sum fun i _ ↦
      (sys.hasSum_modal_exp τ hT i).mul_left (sys.modalWeight i * sys.poles i)
  have hfun : (fun k : ℕ ↦ ∑ i : Fin 3,
      (sys.modalWeight i * sys.poles i) * Real.exp ((τ + (k : ℝ) * T) * sys.poles i)) =
        fun k : ℕ ↦ sys.impulseResponseDeriv (τ + (k : ℝ) * T) := by
    ext k; rw [sys.impulseResponseDeriv_eq_expPoly, expPoly_apply]
  have hrhs : (∑ i : Fin 3,
      (sys.modalWeight i * sys.poles i) *
        (Real.exp (τ * sys.poles i) / (1 - Real.exp (T * sys.poles i)))) =
        sys.zDerivTau τ T := by
    rw [sys.zDerivTau_eq_expPoly τ hT, expPoly_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [zModalCoeff_apply]; ring
  rwa [hfun, hrhs] at hsum

/-- For $T > 0$ and $\tau \ge t_*$, $\frac{\partial z}{\partial \tau}(\tau, T) < 0$ (line 345). -/
theorem zDerivTau_neg_of_tStar_le {τ T : ℝ} (hT : 0 < T) (hτ : sys.tStar ≤ τ) :
    sys.zDerivTau τ T < 0 := by
  have hsum := (sys.hasSum_impulseResponseDeriv_zDerivTau τ hT).neg
  have hnonneg : ∀ k : ℕ, 0 ≤ -sys.impulseResponseDeriv (τ + (k : ℝ) * T) := fun k ↦
    neg_nonneg.mpr (sys.impulseResponseDeriv_nonpos_of_ge
      (le_add_of_le_of_nonneg hτ (mul_nonneg k.cast_nonneg hT.le)))
  have hle : -sys.impulseResponseDeriv (τ + (1 : ℕ) * T) ≤ -sys.zDerivTau τ T :=
    le_hasSum hsum 1 (fun k _ ↦ hnonneg k)
  have hgt : sys.tStar < τ + (1 : ℕ) * T := by simp only [Nat.cast_one, one_mul]; linarith
  linarith [neg_pos.mpr (sys.impulseResponseDeriv_neg_of_gt hgt)]
/-- **Corollary 5 (upper bound on $\tau_2(T)`)**: for any period $T > 0$, $\tau_2(T) < t_*$. -/
theorem tau2_lt_tStar {T : ℝ} (hT : 0 < T) : sys.tau2 T < sys.tStar := by
  by_contra hge
  exact (sys.zDerivTau_neg_of_tStar_le hT (not_lt.mp hge)).ne (sys.zDerivTau_tau2 hT)
/-- For any period $T > 0$, $\tau_1(T) < t_*$. -/
theorem tau1_lt_tStar {T : ℝ} (hT : 0 < T) : sys.tau1 T < sys.tStar :=
  (sys.tau1_lt_tau2 hT).trans (sys.tau2_lt_tStar hT)
/-- **Corollary 5**: for any period $T > 0$, $0 < \tau_1(T) < \tau_2(T) < t_*$. -/
theorem tau1_pos_and_lt_tau2_and_lt_tStar {T : ℝ} (hT : 0 < T) :
    0 < sys.tau1 T ∧ sys.tau1 T < sys.tau2 T ∧ sys.tau2 T < sys.tStar :=
  ⟨sys.tau1_pos hT, sys.tau1_lt_tau2 hT, sys.tau2_lt_tStar hT⟩

end CascadeSystem

end Papers.arxiv_2601_12210

end
