module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2609_16426.Defs
public import Papers.arxiv_2609_16426.SeqOperators
public import Papers.arxiv_2609_16426.ZModOperators

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Transference from $\mathbb{Z}/Q\mathbb{Z}$ to $\mathbb{Z}$

Formalization of Section 3 (`sec:transference`, `main.tex`
lines 430–581) of Wojciech Słomian, *Sharp bounds in Ionescu--Wainger multiplier theorem for
canonical fractions* (`arXiv:2609.16426`):

- Band-limited nonzero Schwartz function $\varphi$ (`bandlimitedTestSchwartz`) with
  $\mathrm{supp}(\mathcal{F}_{\mathbb{R}} \varphi) \subseteq [-1, 1]$.
- Transfer sequence $f_L(x) = \varphi(x/L) F(x \bmod Q)$ (`transferSeq`), Poisson summation
  (`discreteFourier_transferSeq`), and filtered test function $\varphi_{L,N}$ (`filteredTestFn`).
- Support isolation and exact formula (`ionescuWaingerOp_transferSeq_eq`):
  $\mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon, \mathcal{R}_{\leq N}}[\mathfrak{m}]
  \mathcal{F}_{\mathbb{Z}} f_L)(x) = \varphi_{L,N}(x/L) (P_N^{(Q)} F)(x \bmod Q)$.
- Riemann sum convergence (`tendsto_inv_mul_seqLpNorm_rpow_transferSeq`,
  `tendsto_inv_mul_seqLpNorm_rpow_filtered`) and transference inequality
  (`zmodLpOpNorm_projCanonical_le_ionescuWaingerOpNorm`).

## Source correspondence

- `main.tex` (Section 3, `eq:2:def`, `eq:phiLN`, `eq:1form`,
  `eq:3:trans`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators ContDiff FourierTransform SchwartzMap
open AddCircle MeasureTheory

public section

/-! ### Band-Limited Schwartz Test Function -/

private noncomputable def bandlimitedBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bandlimitedBumpSchwartz : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : ℝ ↦ ((bandlimitedBump x : ℝ) : ℂ))
    (bandlimitedBump.hasCompactSupport.comp_left Complex.ofReal_zero)
    ((Complex.ofRealCLM.contDiff.of_le (mod_cast le_top)).comp bandlimitedBump.contDiff)

/-- A nonzero Schwartz test function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ whose
Fourier transform is supported in $[-1, 1]$. -/
noncomputable def bandlimitedTestSchwartz : 𝓢(ℝ, ℂ) :=
  𝓕⁻ bandlimitedBumpSchwartz

private lemma fourier_bandlimitedTestSchwartz_eq :
    𝓕 (bandlimitedTestSchwartz : ℝ → ℂ) = (bandlimitedBumpSchwartz : ℝ → ℂ) := by
  rw [← SchwartzMap.fourier_coe, bandlimitedTestSchwartz, FourierInvPair.fourier_fourierInv_eq]

lemma support_fourier_bandlimitedTestSchwartz :
    Function.support (𝓕 (bandlimitedTestSchwartz : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1 := by
  rw [fourier_bandlimitedTestSchwartz_eq]; intro x hx
  have hx' : bandlimitedBump x ≠ 0 :=
    fun h0 ↦ hx (by change ((bandlimitedBump x : ℝ) : ℂ) = 0; simp [h0])
  have hball : x ∈ Metric.ball (0 : ℝ) 1 := by
    change x ∈ Metric.ball (0 : ℝ) bandlimitedBump.rOut
    rw [← bandlimitedBump.support_eq]; exact Function.mem_support.mpr hx'
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hball
  exact ⟨hball.1.le, hball.2.le⟩

lemma bandlimitedTestSchwartz_ne_zero : bandlimitedTestSchwartz ≠ 0 := by
  intro h0
  have h1 : ((bandlimitedBump 0 : ℝ) : ℂ) = 0 := by
    change (bandlimitedBumpSchwartz : ℝ → ℂ) 0 = 0
    rw [← fourier_bandlimitedTestSchwartz_eq, h0]; simp [Real.fourier_eq']
  simp [bandlimitedBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self bandlimitedBump.rIn_pos.le)] at h1

private lemma schwartz_bound_inv_one_add_sq (f : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖f t‖ ≤ B * (1 + t ^ 2)⁻¹ := by
  rcases f.decay 0 0 with ⟨C₀, hC₀0, hC₀⟩; rcases f.decay 2 0 with ⟨C₂, hC₂0, hC₂⟩
  refine ⟨C₀ + C₂, add_nonneg hC₀0.le hC₂0.le, fun t ↦ ?_⟩
  have h0 := hC₀ t; have h2 := hC₂ t
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h0 h2
  rw [le_mul_inv_iff₀ (by positivity)]; linarith

private lemma integrable_norm_rpow_of_bound {u : ℝ → ℂ} {B p : ℝ} (hp : 1 ≤ p)
    (hB : 0 ≤ B) (hcont : Continuous u) (hb : ∀ t : ℝ, ‖u t‖ ≤ B * (1 + t ^ 2)⁻¹) :
    Integrable fun t : ℝ ↦ ‖u t‖ ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine (integrable_inv_one_add_sq.const_mul (B ^ p)).mono'
    (hcont.norm.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  calc ‖u t‖ ^ p ≤ (B * (1 + t ^ 2)⁻¹) ^ p := Real.rpow_le_rpow (norm_nonneg _) (hb t) hp0
    _ = B ^ p * ((1 + t ^ 2)⁻¹) ^ p := Real.mul_rpow hB (by positivity)
    _ ≤ B ^ p * (1 + t ^ 2)⁻¹ := by
        gcongr; exact Real.rpow_le_self_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])) hp

lemma integral_norm_rpow_bandlimitedTestSchwartz_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < ∫ t : ℝ, ‖bandlimitedTestSchwartz t‖ ^ p := by
  obtain ⟨B, hB0, hB⟩ := schwartz_bound_inv_one_add_sq bandlimitedTestSchwartz
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, bandlimitedTestSchwartz t₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact bandlimitedTestSchwartz_ne_zero (DFunLike.ext _ _ hnone)
  exact integral_pos_of_integrable_nonneg_ne_zero
    (bandlimitedTestSchwartz.continuous.norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp))
    (integrable_norm_rpow_of_bound hp hB0 bandlimitedTestSchwartz.continuous hB)
    (fun t ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht₀) p).ne'

/-! ### Transfer Sequence, Poisson Summation, and Filtered Test Function -/

/-- The transfer sequence $f_L(x) = \varphi(x / L) F(x \bmod Q)$ on $\mathbb{Z}$. -/
noncomputable def transferSeq (Q : ℕ) (F : ZMod Q → ℂ) (φ : 𝓢(ℝ, ℂ))
    (L : ℝ) (x : ℤ) : ℂ :=
  φ ((x : ℝ) / L) * F (x : ZMod Q)

lemma transferSeq_def (Q : ℕ) (F : ZMod Q → ℂ) (φ : 𝓢(ℝ, ℂ))
    (L : ℝ) (x : ℤ) :
    transferSeq Q F φ L x = φ ((x : ℝ) / L) * F (x : ZMod Q) := by
  rfl

private lemma inv_one_add_div_sq_le {L u : ℝ} (hL : 0 < L) (hu : 0 < |u|) :
    (1 + (u / L) ^ 2)⁻¹ ≤ L ^ 2 * |u| ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast, sq_abs]
  calc (1 + (u / L) ^ 2)⁻¹ ≤ ((u / L) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_ne_zero (div_ne_zero (abs_pos.mp hu) hL.ne')) (by linarith)
    _ = L ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]

private lemma summable_schwartz_div (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) :
    Summable fun x : ℤ ↦ ‖φ ((x : ℝ) / L)‖ := by
  obtain ⟨B, hB0, hB⟩ := schwartz_bound_inv_one_add_sq φ
  have hbase : Summable fun x : ℤ ↦
      max B (B * L ^ 2) * (|(x : ℝ)| ^ (-2 : ℝ) + if x = 0 then (1 : ℝ) else 0) :=
    ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hbase
  by_cases hx : x = 0
  · subst hx; simpa using (hB 0).trans (le_max_left _ _)
  · simp only [hx, ↓reduceIte, add_zero]
    calc ‖φ ((x : ℝ) / L)‖ ≤ B * (1 + ((x : ℝ) / L) ^ 2)⁻¹ := hB _
      _ ≤ B * (L ^ 2 * |(x : ℝ)| ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left
          (inv_one_add_div_sq_le hL (abs_pos.mpr (Int.cast_ne_zero.mpr hx))) hB0
      _ ≤ max B (B * L ^ 2) * |(x : ℝ)| ^ (-2 : ℝ) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma summable_norm_transferSeq (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (φ : 𝓢(ℝ, ℂ))
    {L : ℝ} (hL : 0 < L) :
    Summable fun x : ℤ ↦ ‖transferSeq Q F φ L x‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    ((summable_schwartz_div φ hL).mul_right (∑ y : ZMod Q, ‖F y‖))
  rw [transferSeq_def, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)

private lemma eChar_continuous : Continuous eChar :=
  (show eChar = fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * z) from funext eChar_def) ▸
    Complex.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma fourier_scaled_shifted_schwartz (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) (s w : ℝ) :
    𝓕 (fun v : ℝ ↦ φ (v / L) * eChar (-v * s)) w =
      (L : ℂ) * 𝓕 (φ : ℝ → ℂ) (L * (s + w)) := by
  rw [Real.fourier_eq' _ w, Real.fourier_eq' (φ : ℝ → ℂ) (L * (s + w))]
  simp only [show ∀ u v : ℝ, inner ℝ u v = u * v from fun u v ↦ by simp [mul_comm]]
  have hmatch : (fun v : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * (v * w)) : ℂ) * Complex.I) •
        (φ (v / L) * eChar (-v * s))) = fun v : ℝ ↦
      Complex.exp ((↑(-2 * Real.pi * ((L⁻¹ * v) * (L * (s + w)))) : ℂ) * Complex.I) *
        φ (L⁻¹ * v) := funext fun v ↦ by
    rw [smul_eq_mul, eChar_def, mul_comm (φ _), ← mul_assoc, ← Complex.exp_add,
      show (↑(-2 * Real.pi * (v * w)) : ℂ) * Complex.I + 2 * Real.pi * Complex.I * (-(v : ℂ) * s)
        = (↑(-2 * Real.pi * ((L⁻¹ * v) * (L * (s + w)))) : ℂ) * Complex.I by
        push_cast; field_simp [hL.ne']; ring,
      show v / L = L⁻¹ * v by ring]
  rw [hmatch, Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * (y * (L * (s + w)))) : ℂ) * Complex.I) * φ y) L⁻¹,
    inv_inv, abs_of_pos hL, Complex.real_smul]; simp only [smul_eq_mul]

private lemma poisson_shifted_scaled_schwartz (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∑' k : ℤ, φ ((k : ℝ) / L) * eChar (-((k : ℝ) : ℂ) * s) =
      (L : ℂ) * ∑' k : ℤ, 𝓕 (φ : ℝ → ℂ) (L * (s - k)) := by
  let u : ℝ → ℂ := fun v ↦ φ (v / L) * eChar (-v * s)
  have hu_cont : Continuous u :=
    (φ.continuous.comp (continuous_id.div_const L)).mul (eChar_continuous.comp (by fun_prop))
  obtain ⟨B, hB0, hB⟩ := schwartz_bound_inv_one_add_sq φ
  have hu_decay : u =O[Filter.cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨B * L ^ 2, ?_⟩
    filter_upwards [(isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact] with v hv
    rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hv
    rw [show ‖u v‖ = ‖φ (v / L)‖ by
        dsimp [u]; rw [show -(v : ℂ) * s = ((-(v * s) : ℝ) : ℂ) by push_cast; ring,
          norm_mul, norm_eChar_real, mul_one], Real.norm_of_nonneg (by positivity)]
    exact (hB _).trans ((mul_le_mul_of_nonneg_left
      (inv_one_add_div_sq_le hL (by linarith)) hB0).trans_eq (by ring))
  obtain ⟨Bf, hBf0, hBf⟩ := schwartz_bound_inv_one_add_sq (𝓕 φ)
  have hFu_eq := fourier_scaled_shifted_schwartz φ hL s
  have hFu_decay : (𝓕 u) =O[Filter.cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨4 * Bf / L, ?_⟩
    filter_upwards [(isCompact_closedBall (0 : ℝ) (max 1 (2 * |s|))).compl_mem_cocompact]
      with w hw
    rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
    have hw1 : 1 < |w| := lt_of_le_of_lt (le_max_left _ _) hw
    have hws : 2 * |s| < |w| := lt_of_le_of_lt (le_max_right _ _) hw
    have hhalf : |w| / 2 ≤ |s + w| := by
      have : |w| ≤ |s + w| + |s| := (show |w| = |(s + w) - s| by ring_nf).symm ▸ abs_sub _ _
      linarith
    have hsq_ge : (L * (|w| / 2)) ^ 2 ≤ (L * (s + w)) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq.mpr (by
        rw [abs_mul, abs_mul, abs_of_pos hL, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left hhalf hL.le)
    have hinv : (1 + (L * (s + w)) ^ 2)⁻¹ ≤ (4 / L ^ 2) * |w| ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith : 0 ≤ |w|),
        Real.rpow_natCast, sq_abs]
      calc (1 + (L * (s + w)) ^ 2)⁻¹ ≤ ((L * (|w| / 2)) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
        _ = (4 / L ^ 2) * (w ^ 2)⁻¹ := by
            rw [← sq_abs w]; field_simp [hL.ne', (by linarith : 0 < |w|).ne']; norm_num
    rw [hFu_eq w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le,
      Real.norm_of_nonneg (by positivity), ← SchwartzMap.fourier_coe φ]
    exact ((mul_le_mul_of_nonneg_left (hBf _) hL.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hBf0) hL.le)).trans_eq
      (by field_simp [hL.ne'])
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay hu_cont one_lt_two hu_decay hFu_decay 0
  rw [show (∑' k : ℤ, u ((0 : ℝ) + k)) = ∑' k : ℤ, φ ((k : ℝ) / L) * eChar (-((k : ℝ) : ℂ) * s)
      from tsum_congr fun k ↦ by simp [u]] at hps
  refine hps.trans ?_
  have h1 : (∑' k : ℤ, 𝓕 u k * fourier k ((0 : ℝ) : UnitAddCircle)) =
      ∑' k : ℤ, (L : ℂ) * 𝓕 (φ : ℝ → ℂ) (L * (s + k)) :=
    tsum_congr fun k ↦ by rw [hFu_eq k, fourier_coe_eq_eChar]; simp [eChar_zero]
  rw [h1, tsum_mul_left]; congr 1
  exact ((Equiv.neg ℤ).tsum_eq fun k : ℤ ↦ 𝓕 (φ : ℝ → ℂ) (L * (s + k))).symm.trans
    (tsum_congr fun k ↦ by simp [sub_eq_add_neg])

lemma discreteFourier_transferSeq (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (φ : 𝓢(ℝ, ℂ))
    {L : ℝ} (hL : 0 < L) (t : ℝ) :
    discreteFourier (transferSeq Q F φ L) (t : UnitAddCircle) =
      (L : ℂ) * ∑ a : ZMod Q, zmodFourier Q F a *
        ∑' k : ℤ, 𝓕 (φ : ℝ → ℂ) (L * (t - (a.val : ℝ) / (Q : ℝ) - k)) := by
  rw [discreteFourier_def]
  let g : ZMod Q → ℤ → ℂ := fun a x ↦
    φ ((x : ℝ) / L) * eChar (-((x : ℝ) : ℂ) * ((t - (a.val : ℝ) / (Q : ℝ) : ℝ) : ℂ))
  have hterm : ∀ x : ℤ, transferSeq Q F φ L x * fourier (-x) (t : UnitAddCircle) =
      ∑ a : ZMod Q, zmodFourier Q F a * g a x := fun x ↦ by
    rw [transferSeq_def, fourier_neg_coe_eq_eChar, ← zmodFourierInv_zmodFourier Q F (x : ZMod Q),
      zmodFourierInv_def, mul_comm (φ ((x : ℝ) / L)), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hchar : zmodChar Q (x : ZMod Q) a = eChar (((x : ℝ) : ℂ) * (a.val : ℝ) / (Q : ℝ)) := by
      conv_lhs => rw [← (by simp : ((a.val : ℤ) : ZMod Q) = a)]
      rw [zmodChar_eq_eChar_int]; push_cast; rfl
    rw [hchar, mul_assoc, mul_assoc]; dsimp only [g]; congr 1
    rw [← show eChar (((x : ℝ) : ℂ) * (a.val : ℝ) / (Q : ℝ)) * eChar (-((x : ℤ) : ℂ) * t) =
        eChar (-((x : ℝ) : ℂ) * ((t - (a.val : ℝ) / (Q : ℝ) : ℝ) : ℂ)) by
      rw [← eChar_add]; congr 1; push_cast; ring]
    ring
  have hsum_a : ∀ a : ZMod Q, Summable fun x : ℤ ↦ zmodFourier Q F a * g a x := fun a ↦ by
    refine Summable.mul_left _ (Summable.of_norm ((summable_schwartz_div φ hL).congr fun x ↦ ?_))
    dsimp only [g]
    rw [show -((x : ℝ) : ℂ) * ((t - (a.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) =
      ((-((x : ℝ) * (t - (a.val : ℝ) / (Q : ℝ))) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_eChar_real, mul_one]
  calc ∑' x : ℤ, transferSeq Q F φ L x * fourier (-x) (t : UnitAddCircle)
      = ∑' x : ℤ, ∑ a : ZMod Q, zmodFourier Q F a * g a x := tsum_congr hterm
    _ = ∑ a : ZMod Q, zmodFourier Q F a * ∑' x : ℤ, g a x := by
        rw [Summable.tsum_finsetSum (fun a _ ↦ hsum_a a)]
        exact Finset.sum_congr rfl fun a _ ↦ tsum_mul_left
    _ = (L : ℂ) * ∑ a : ZMod Q, zmodFourier Q F a *
          ∑' k : ℤ, 𝓕 (φ : ℝ → ℂ) (L * (t - (a.val : ℝ) / (Q : ℝ) - k)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [g]
        rw [poisson_shifted_scaled_schwartz φ hL (t - (a.val : ℝ) / (Q : ℝ))]; ring

/-- The filtered test function $\varphi_{L,N}(y) =
\mathcal{F}_{\mathbb{R}}^{-1}(\mathfrak{m}((\varepsilon L)^{-1} \cdot)
\mathcal{F}_{\mathbb{R}} \varphi)(y)$. -/
noncomputable def filteredTestFn (φ m : 𝓢(ℝ, ℂ)) (ε L : ℝ) (y : ℝ) : ℂ :=
  𝓕⁻ (fun η : ℝ ↦ m ((ε * L)⁻¹ * η) * 𝓕 (φ : ℝ → ℂ) η) y

lemma filteredTestFn_def (φ m : 𝓢(ℝ, ℂ)) (ε L : ℝ) (y : ℝ) :
    filteredTestFn φ m ε L y = 𝓕⁻ (fun η : ℝ ↦ m ((ε * L)⁻¹ * η) * 𝓕 (φ : ℝ → ℂ) η) y := by
  rfl

/-! ### Support Isolation and Exact Multiplier Action -/

private lemma continuous_periodized_of_supp {g : ℝ → ℂ} (hg_cont : Continuous g)
    {R : ℝ} (hg_supp : Function.support g ⊆ Set.Icc (-R) R) (c : ℝ) :
    Continuous fun t : ℝ ↦ ∑' k : ℤ, g (t - c - k) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let M : ℤ := ⌈|t₀ - c| + R + 1⌉
  have heq : (fun t : ℝ ↦ ∑' k : ℤ, g (t - c - k)) =ᶠ[nhds t₀]
      fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-M) M, g (t - c - k) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht; rw [tsum_eq_sum]; intro k hk; by_contra hne
    have hmem := hg_supp (Function.mem_support.mpr hne)
    have hle : |t - c - k| ≤ R := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have htri : |(k : ℝ)| ≤ |t - t₀ + (t₀ - c)| + |t - c - k| :=
      (show |(k : ℝ)| = |(t - t₀ + (t₀ - c)) - (t - c - k)| by ring_nf).symm ▸ abs_sub _ _
    have hk_abs : (k : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) :=
      abs_le.mp ((by linarith [ht.le, abs_add_le (t - t₀) (t₀ - c)] :
        |(k : ℝ)| ≤ |t₀ - c| + R + 1).trans (Int.le_ceil _))
    exact hk (Finset.mem_Icc.mpr ⟨by exact_mod_cast hk_abs.1, by exact_mod_cast hk_abs.2⟩)
  exact (continuous_finsetSum _ fun k _ ↦ hg_cont.comp (by fun_prop)).continuousAt.congr heq.symm

private noncomputable def periodizedFourier (φ : 𝓢(ℝ, ℂ)) (L c : ℝ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, 𝓕 (φ : ℝ → ℂ) (L * (t - c - k))

private lemma periodizedFourier_periodic (φ : 𝓢(ℝ, ℂ)) (L c : ℝ) :
    Function.Periodic (periodizedFourier φ L c) 1 := fun t ↦ by
  rw [periodizedFourier, periodizedFourier]
  exact (tsum_congr fun k ↦ by
    simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one]; ring_nf).trans
    ((Equiv.subRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ 𝓕 (φ : ℝ → ℂ) (L * (t - c - k)))

private lemma fourier_eq_zero_of_abs_gt {φ : 𝓢(ℝ, ℂ)}
    (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1) {u : ℝ} (hu : 1 < |u|) :
    𝓕 (φ : ℝ → ℂ) u = 0 := by
  by_contra hne; have := hφ_supp (Function.mem_support.mpr hne)
  linarith [abs_le.mpr ⟨this.1, this.2⟩]

private lemma periodizedFourier_eq_single {φ : 𝓢(ℝ, ℂ)}
    (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℝ} (hL2 : 2 < L) (c t : ℝ) (ht : t ∈ Set.Ioc (c - 1 / 2) (c + 1 / 2)) :
    periodizedFourier φ L c t = 𝓕 (φ : ℝ → ℂ) (L * (t - c)) := by
  have hL0 : 0 < L := by linarith
  rw [periodizedFourier, tsum_eq_single (0 : ℤ)]; · simp
  · intro k hk; by_contra hne
    have hmem := hφ_supp (Function.mem_support.mpr hne)
    have hle : |L * (t - c - k)| ≤ 1 := abs_le.mpr ⟨hmem.1, hmem.2⟩
    rw [abs_mul, abs_of_pos hL0] at hle
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have htc : |t - c| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri : |(k : ℝ)| ≤ |t - c - k| + |t - c| :=
      ((show |(k : ℝ)| = |(t - c) - (t - c - k)| by ring_nf).symm ▸ abs_sub _ _).trans_eq
        (add_comm _ _)
    nlinarith

private lemma continuous_periodizedFourier {φ : 𝓢(ℝ, ℂ)}
    (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℝ} (hL1 : 1 ≤ L) (c : ℝ) :
    Continuous (periodizedFourier φ L c) := by
  have hL0 : 0 < L := by linarith
  have hcont_f : Continuous (𝓕 (φ : ℝ → ℂ)) := (SchwartzMap.fourier_coe φ) ▸ (𝓕 φ).continuous
  refine continuous_periodized_of_supp (g := fun u ↦ 𝓕 (φ : ℝ → ℂ) (L * u))
    (hcont_f.comp (by fun_prop)) (R := L⁻¹) (fun u hu ↦ ?_) c
  have hmem := hφ_supp hu; have hle : |L * u| ≤ 1 := abs_le.mpr ⟨hmem.1, hmem.2⟩
  rw [abs_mul, abs_of_pos hL0] at hle
  exact abs_le.mp ((le_inv_mul_iff₀ hL0).mpr hle |>.trans_eq (by ring))

private lemma continuous_majorArcMultiplier_of_supp {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    {m : 𝓢(ℝ, ℂ)} (hm_supp : Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    Continuous (majorArcMultiplier ε N m) := by
  have heq : majorArcMultiplier ε N m = fun ξ : UnitAddCircle ↦
      ∑ p ∈ canonicalFractions N,
        (singleArcKernel_periodic ε (canonicalFractionVal p) m).lift ξ :=
    funext fun ξ ↦ QuotientAddGroup.induction_on ξ fun x ↦ by
      rw [majorArcMultiplier_coe]
      exact Finset.sum_congr rfl fun p _ ↦ (Function.Periodic.lift_coe _ x).symm
  rw [heq]; refine continuous_finsetSum _ fun p _ ↦ continuous_coinduced_dom.mpr ?_
  change Continuous fun t : ℝ ↦
    (singleArcKernel_periodic ε (canonicalFractionVal p) m).lift (t : UnitAddCircle)
  rw [show (fun t : ℝ ↦
      (singleArcKernel_periodic ε (canonicalFractionVal p) m).lift (t : UnitAddCircle)) =
      fun t : ℝ ↦ ∑' k : ℤ, m (ε⁻¹ * (t - canonicalFractionVal p - k)) from
    funext fun t ↦ by rw [Function.Periodic.lift_coe, singleArcKernel_def]]
  refine continuous_periodized_of_supp (g := fun u ↦ m (ε⁻¹ * u))
    (m.continuous.comp (by fun_prop)) (R := ε / 2) (fun u hu ↦ ?_) _
  have hmem := hm_supp hu
  have hle : |ε⁻¹ * u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε] at hle
  exact abs_le.mp (hle.trans_eq (by ring))

private lemma fourier_scaled_eq_zero_of_inv_lt {φ : 𝓢(ℝ, ℂ)}
    (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℝ} (hL0 : 0 < L) {d : ℝ} (hd : L⁻¹ < |d|) :
    𝓕 (φ : ℝ → ℂ) (L * d) = 0 :=
  fourier_eq_zero_of_abs_gt hφ_supp <| by
    rw [abs_mul, abs_of_pos hL0]
    exact (mul_inv_cancel₀ hL0.ne').symm.trans_lt (mul_lt_mul_of_pos_left hd hL0)

private lemma ionescuWaingerOp_transferSeq_term {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ ((N : ℝ) ^ 2)⁻¹)
    {m : 𝓢(ℝ, ℂ)} (hm_supp : Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {φ : 𝓢(ℝ, ℂ)} (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℝ} (hL1 : 1 ≤ L)
    (hL_large : L⁻¹ < min (ε / 2) ((((N + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ - ε / 2))
    (x : ℤ) (a : ZMod (N + 1)) :
    (∫ ξ : UnitAddCircle, (L : ℂ) * (majorArcMultiplier ε N m ξ *
        (periodizedFourier_periodic φ L ((a.val : ℝ) / ((N + 1 : ℕ) : ℝ))).lift ξ *
        fourier x ξ) ∂AddCircle.haarAddCircle) =
      (if (N + 1) / Nat.gcd a.val (N + 1) ≤ N then (1 : ℂ) else 0) *
        filteredTestFn φ m ε L ((x : ℝ) / L) * zmodChar (N + 1) (x : ZMod (N + 1)) a := by
  let Q : ℕ := N + 1; let c : ℝ := (a.val : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hL0 : 0 < L := by linarith
  have ⟨hL_eps, hL_sep⟩ := lt_min_iff.mp hL_large
  have h2_lt_L : 2 < L := by
    have hε1 : ε ≤ 1 :=
      hεN.trans (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow 2 N (by omega)))
    have hL_half : L⁻¹ < 1 / 2 := lt_of_lt_of_le hL_eps (by linarith)
    rw [inv_lt_iff_one_lt_mul₀ hL0] at hL_half; linarith
  have haar_eq : (∫ ξ : UnitAddCircle, (L : ℂ) * (majorArcMultiplier ε N m ξ *
        (periodizedFourier_periodic φ L c).lift ξ * fourier x ξ) ∂AddCircle.haarAddCircle) =
      ∫ t in Set.Ioc (c - 1 / 2) (c + 1 / 2),
        (L : ℂ) * (majorArcMultiplier ε N m (t : UnitAddCircle) *
          𝓕 (φ : ℝ → ℂ) (L * (t - c)) * fourier x (t : UnitAddCircle)) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.integral_preimage (c - 1 / 2), show c - 1 / 2 + 1 = c + 1 / 2 by ring]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [Function.Periodic.lift_coe, periodizedFourier_eq_single hφ_supp h2_lt_L c t ht]
  rw [haar_eq]; split_ifs with hq_le
  · rw [one_mul]
    set d : ℕ := Nat.gcd a.val Q; set q : ℕ := Q / d; set b : ℤ := ((a.val / d : ℕ) : ℤ)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    have hd_dvd_a : d ∣ a.val := Nat.gcd_dvd_left a.val Q
    have hd_dvd_Q : d ∣ Q := Nat.gcd_dvd_right a.val Q
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_Q) hd_pos
    have hp₀ : (b, q) ∈ canonicalFractions N := mem_canonicalFractions.mpr
      ⟨hq_pos, hq_le, Int.natCast_nonneg _, Nat.cast_lt.mpr ((Nat.div_lt_iff_lt_mul hd_pos).mpr
          ((Nat.div_mul_cancel hd_dvd_Q).symm ▸ ZMod.val_lt a)),
        by change Nat.Coprime ((a.val / d : ℕ) : ℤ).natAbs (Q / d); rw [Int.natAbs_natCast]
           exact Nat.coprime_div_gcd_div_gcd hd_pos⟩
    have hc_eq : canonicalFractionVal (b, q) = c := by
      rw [canonicalFractionVal_def, Int.cast_natCast (a.val / d)]
      change ((a.val / d : ℕ) : ℝ) / (q : ℝ) = (a.val : ℝ) / (Q : ℝ)
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hq_pos.ne') (Nat.cast_ne_zero.mpr (by omega))]
      have h1 := Nat.div_mul_cancel hd_dvd_a; have h2 := Nat.div_mul_cancel hd_dvd_Q
      exact_mod_cast (by dsimp [q]; nlinarith)
    have hrepl : (∫ t in Set.Ioc (c - 1 / 2) (c + 1 / 2),
          (L : ℂ) * (majorArcMultiplier ε N m (t : UnitAddCircle) *
            𝓕 (φ : ℝ → ℂ) (L * (t - c)) * fourier x (t : UnitAddCircle))) =
        ∫ t in Set.Ioc (c - 1 / 2) (c + 1 / 2),
          (L : ℂ) * (m (ε⁻¹ * (t - c)) * 𝓕 (φ : ℝ → ℂ) (L * (t - c)) *
            eChar ((x : ℂ) * t)) := setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [fourier_coe_eq_eChar]
      by_cases hnear : |t - c| ≤ L⁻¹
      · have hm_eq := majorArcMultiplier_eq_of_near (by omega : 1 ≤ N) hε0 hεN hm_supp hp₀
          (by simpa [hc_eq] using lt_of_le_of_lt hnear hL_eps :
            |t - canonicalFractionVal (b, q) - (0 : ℤ)| < ε / 2)
        simp only [Int.cast_zero, sub_zero, hc_eq] at hm_eq; rw [hm_eq]
      · simp [fourier_scaled_eq_zero_of_inv_lt hφ_supp hL0 (not_le.mp hnear)]
    have hcompl : ∀ t ∉ Set.Ioc (c - 1 / 2) (c + 1 / 2),
        (L : ℂ) * (m (ε⁻¹ * (t - c)) * 𝓕 (φ : ℝ → ℂ) (L * (t - c)) *
          eChar ((x : ℂ) * t)) = 0 := fun t ht ↦ by
      have hge : 1 / 2 ≤ |t - c| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2 <;>
          [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> linarith
      have hgt : 1 < |L * (t - c)| := by rw [abs_mul, abs_of_pos hL0]; nlinarith
      simp [fourier_eq_zero_of_abs_gt hφ_supp hgt]
    have hshift_match : (∫ t : ℝ, (L : ℂ) * (m (ε⁻¹ * (t - c)) * 𝓕 (φ : ℝ → ℂ) (L * (t - c)) *
          eChar ((x : ℂ) * t))) =
        (L : ℂ) * ∫ u : ℝ, (m ((ε * L)⁻¹ * (L * u)) * 𝓕 (φ : ℝ → ℂ) (L * u)) *
          (zmodChar Q (x : ZMod Q) a *
            Complex.exp ((↑(2 * Real.pi * ((L * u) * ((x : ℝ) / L))) : ℂ) * Complex.I)) := by
      rw [← integral_const_mul, ← (integral_add_right_eq_self
        (fun t : ℝ ↦ (L : ℂ) * (m (ε⁻¹ * (t - c)) * 𝓕 (φ : ℝ → ℂ) (L * (t - c)) *
          eChar ((x : ℂ) * t))) c)]
      congr 1; ext u; simp only [add_sub_cancel_right]
      have hchar : zmodChar Q (x : ZMod Q) a = eChar ((x : ℂ) * c) := by
        conv_lhs => rw [← (by simp : ((a.val : ℤ) : ZMod Q) = a)]
        rw [zmodChar_eq_eChar_int]; simp only [c, Q]; push_cast; rw [mul_div_assoc]
      have hexp : eChar ((x : ℂ) * (u + c)) = eChar ((x : ℂ) * c) *
          Complex.exp ((↑(2 * Real.pi * ((L * u) * ((x : ℝ) / L))) : ℂ) * Complex.I) := by
        rw [mul_add, eChar_add, mul_comm (eChar ((x : ℂ) * u))]
        congr 1; rw [eChar_def]; congr 1; push_cast; field_simp [hL0.ne']
      rw [show (ε * L)⁻¹ * (L * u) = ε⁻¹ * u by
          rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hL0.ne'],
        Complex.ofReal_add, hexp, hchar]
    have hcomp := Measure.integral_comp_mul_left
      (fun η : ℝ ↦ (m ((ε * L)⁻¹ * η) * 𝓕 (φ : ℝ → ℂ) η) * (zmodChar Q (x : ZMod Q) a *
        Complex.exp ((↑(2 * Real.pi * (η * ((x : ℝ) / L))) : ℂ) * Complex.I))) L
    rw [hrepl, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hshift_match,
      hcomp, abs_of_pos (inv_pos.mpr hL0), Complex.real_smul, ← mul_assoc,
      show (L : ℂ) * ((L⁻¹ : ℝ) : ℂ) = 1 by simp [Complex.ofReal_ne_zero.mpr hL0.ne'],
      one_mul, filteredTestFn_def, Real.fourierInv_eq']
    simp only [show ∀ u v : ℝ, inner ℝ u v = u * v from fun u v ↦ by simp [mul_comm]]
    rw [show (∫ η : ℝ, (m ((ε * L)⁻¹ * η) * 𝓕 (φ : ℝ → ℂ) η) * (zmodChar Q (x : ZMod Q) a *
        Complex.exp ((↑(2 * Real.pi * (η * ((x : ℝ) / L))) : ℂ) * Complex.I))) =
        zmodChar Q (x : ZMod Q) a * ∫ η : ℝ, Complex.exp ((↑(2 * Real.pi *
          (η * ((x : ℝ) / L))) : ℂ) * Complex.I) • (m ((ε * L)⁻¹ * η) * 𝓕 (φ : ℝ → ℂ) η) by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
        dsimp only; rw [smul_eq_mul]; ring)]
    ring
  · rw [zero_mul, zero_mul]
    have hd_pos : 0 < Nat.gcd a.val Q := Nat.gcd_pos_of_pos_right _ (by omega)
    have hd1 : Nat.gcd a.val Q = 1 := by
      by_contra hne
      exact hq_le (Nat.div_le_of_le_mul (by nlinarith [show 2 ≤ Nat.gcd a.val Q by omega]))
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases hnear : |t - c| ≤ L⁻¹
    · simp [majorArcMultiplier_eq_zero_of_reduced_Q (by omega : 1 ≤ N) hε0 hm_supp (a.val : ℤ)
        (by rw [Int.natAbs_natCast]; exact hd1) (by simpa [c] using lt_of_le_of_lt hnear hL_sep :
          |t - (a.val : ℝ) / ((N + 1 : ℕ) : ℝ) - (0 : ℤ)| <
            (((N + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ - ε / 2)]
    · simp [fourier_scaled_eq_zero_of_inv_lt hφ_supp hL0 (not_le.mp hnear)]

/-- Exact action of the canonical-fraction Ionescu--Wainger multiplier operator on the transfer
sequence $f_L(x) = \varphi(x/L) F(x \bmod (N+1))$: for sufficiently large $L$,
$\mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon,\mathcal{R}_{\le N}}[m]
\mathcal{F}_{\mathbb{Z}} f_L)(x) = \varphi_{L,N}(x/L) (P_N^{(N+1)} F)(x \bmod (N+1))$. -/
theorem ionescuWaingerOp_transferSeq_eq {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ ((N : ℝ) ^ 2)⁻¹)
    {m : 𝓢(ℝ, ℂ)} (hm_supp : Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {φ : 𝓢(ℝ, ℂ)} (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℝ} (hL1 : 1 ≤ L)
    (hL_large : L⁻¹ < min (ε / 2) ((((N + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ - ε / 2))
    (F : ZMod (N + 1) → ℂ) (x : ℤ) :
    ionescuWaingerOp ε N m (transferSeq (N + 1) F φ L) x =
      filteredTestFn φ m ε L ((x : ℝ) / L) *
        projCanonicalZMod (N + 1) N F (x : ZMod (N + 1)) := by
  have hL0 : 0 < L := by linarith
  let S : ZMod (N + 1) → UnitAddCircle → ℂ := fun a ↦
    (periodizedFourier_periodic φ L ((a.val : ℝ) / ((N + 1 : ℕ) : ℝ))).lift
  have hS_cont : ∀ a : ZMod (N + 1), Continuous (S a) := fun a ↦
    continuous_coinduced_dom.mpr (continuous_periodizedFourier hφ_supp hL1 _)
  have hm_cont := continuous_majorArcMultiplier_of_supp hε0 N hm_supp
  have hfour_eq : ∀ ξ : UnitAddCircle, discreteFourier (transferSeq (N + 1) F φ L) ξ =
      (L : ℂ) * ∑ a : ZMod (N + 1), zmodFourier (N + 1) F a * S a ξ := fun ξ ↦
    QuotientAddGroup.induction_on ξ fun t ↦ by
      rw [discreteFourier_transferSeq (N + 1) F φ hL0 t]; rfl
  rw [ionescuWaingerOp_def, discreteFourierInv_def]
  have hint_fn : (fun ξ : UnitAddCircle ↦
        majorArcMultiplier ε N m ξ * discreteFourier (transferSeq (N + 1) F φ L) ξ *
          fourier x ξ) =
      fun ξ : UnitAddCircle ↦ ∑ a : ZMod (N + 1), zmodFourier (N + 1) F a *
        ((L : ℂ) * (majorArcMultiplier ε N m ξ * S a ξ * fourier x ξ)) := by
    ext ξ; rw [hfour_eq ξ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hint_fn, integral_finsetSum]
  · calc ∑ a : ZMod (N + 1), ∫ ξ : UnitAddCircle, zmodFourier (N + 1) F a *
            ((L : ℂ) * (majorArcMultiplier ε N m ξ * S a ξ * fourier x ξ))
            ∂AddCircle.haarAddCircle
        = ∑ a : ZMod (N + 1), zmodFourier (N + 1) F a *
            ((if (N + 1) / Nat.gcd a.val (N + 1) ≤ N then (1 : ℂ) else 0) *
              filteredTestFn φ m ε L ((x : ℝ) / L) * zmodChar (N + 1) (x : ZMod (N + 1)) a) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [integral_const_mul,
              ionescuWaingerOp_transferSeq_term hN hε0 hεN hm_supp hφ_supp hL1 hL_large x a]
      _ = filteredTestFn φ m ε L ((x : ℝ) / L) *
            projCanonicalZMod (N + 1) N F (x : ZMod (N + 1)) := by
          rw [projCanonicalZMod_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  · intro a _
    exact (continuous_const.mul (continuous_const.mul
      ((hm_cont.mul (hS_cont a)).mul (fourier x).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-! ### Riemann Sum Limits and Filtered Test Function Convergence -/

private lemma abs_rpow_sub_rpow_le {p a b B : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) :
    |a ^ p - b ^ p| ≤ p * B ^ (p - 1) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ p), abs_sub_comm a]; exact this hb ha hbB haB (le_of_not_ge hab)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hp)
        (Real.rpow_nonneg (ha.trans hx.1) _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.trans hx.1) (hx.2.le.trans hbB)
        (sub_nonneg.mpr hp)) (zero_le_one.trans hp))
    b (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_sub_comm (b ^ p)] at hmvt
  simpa only [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt

private lemma hasSum_intervalIntegral_scaled {f : ℝ → ℝ} (hf : Integrable f)
    {h : ℝ} (hh : 0 < h) (x₀ : ℝ) :
    HasSum (fun k : ℤ ↦ ∫ t in (x₀ + h * k)..(x₀ + h * (k + 1)), f t) (∫ t : ℝ, f t) := by
  have hsum := ((hf.comp_mul_left' hh.ne').hasSum_intervalIntegral (x₀ / h)).mul_left h
  rw [show h * ∫ u : ℝ, f (h * u) = ∫ t : ℝ, f t by
    rw [Measure.integral_comp_mul_left f h, smul_eq_mul, abs_of_pos (inv_pos.mpr hh)]
    field_simp [hh.ne']] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  conv_rhs => rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left]
  congr 2 <;> [simp only [mul_add, mul_div_cancel₀ _ hh.ne'];
    (simp only [mul_add, mul_div_cancel₀ _ hh.ne']; ring)]

private lemma riemannSum_norm_rpow_bound {u u' : ℝ → ℂ} {B p h : ℝ} (hp : 1 ≤ p)
    (hB : 0 < B) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t)
    (hu_bound : ∀ t : ℝ, ‖u t‖ ≤ B * (1 + t ^ 2)⁻¹)
    (hu'_bound : ∀ t : ℝ, ‖u' t‖ ≤ B * (1 + t ^ 2)⁻¹) (x₀ : ℝ) :
    Summable (fun k : ℤ ↦ ‖u (x₀ + h * k)‖ ^ p) ∧
      |h * (∑' k : ℤ, ‖u (x₀ + h * k)‖ ^ p) - ∫ t : ℝ, ‖u t‖ ^ p| ≤
        (3 * p * B ^ p * ∫ t : ℝ, (1 + t ^ 2)⁻¹) * h := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  let f : ℝ → ℝ := fun t ↦ ‖u t‖ ^ p
  have hu_leB : ∀ t : ℝ, ‖u t‖ ≤ B := fun t ↦ (hu_bound t).trans
    (mul_le_of_le_one_right hB.le (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])))
  have hf_int : Integrable f := integrable_norm_rpow_of_bound hp hB.le hu_cont hu_bound
  let a : ℤ → ℝ := fun k ↦ x₀ + h * k; let b : ℤ → ℝ := fun k ↦ x₀ + h * (k + 1)
  have hab : ∀ k : ℤ, a k ≤ b k := fun k ↦ by dsimp [a, b]; linarith
  have hcell : ∀ k : ℤ, |h * f (a k) - ∫ t in a k..b k, f t| ≤
      (3 * p * B ^ p * h) * ∫ t in a k..b k, (1 + t ^ 2)⁻¹ := fun k ↦ by
    rw [show h * f (a k) = ∫ _ in a k..b k, f (a k) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; dsimp [a, b]; ring,
      ← intervalIntegral.integral_sub intervalIntegrable_const hf_int.intervalIntegrable]
    have hpt : ∀ t ∈ Set.Icc (a k) (b k),
        |f (a k) - f t| ≤ (3 * p * B ^ p * h) * (1 + t ^ 2)⁻¹ := fun t ht ↦ by
      have hba : b k - a k = h := by dsimp [a, b]; ring
      have hmvt : ‖u t - u (a k)‖ ≤ (3 * B * (1 + t ^ 2)⁻¹) * (t - a k) := by
        refine norm_image_sub_le_of_norm_deriv_le_segment'
          (fun s _ ↦ (hu_deriv s).hasDerivWithinAt) (fun s hs ↦ ?_) t ht
        have hd2 : (t - s) ^ 2 ≤ 1 := by
          have : |t - s| ≤ 1 := abs_le.mpr
            ⟨by linarith [ht.1, hs.2, hba], by linarith [hs.1, ht.2, hba]⟩
          nlinarith [abs_le.mp this]
        have hinv_le : (1 + s ^ 2)⁻¹ ≤ 3 * (1 + t ^ 2)⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (s - (t - s)), sq_nonneg s]
        exact (hu'_bound s).trans (mul_le_mul_of_nonneg_left hinv_le hB.le) |>.trans_eq (by ring)
      have hdiff_u : |‖u (a k)‖ - ‖u t‖| ≤ 3 * B * h * (1 + t ^ 2)⁻¹ :=
        ((abs_sub_comm _ _).trans_le (abs_norm_sub_norm_le _ _)).trans <| hmvt.trans
          ((mul_le_mul_of_nonneg_left (show t - a k ≤ h by linarith [ht.2, hba])
            (by positivity)).trans_eq (by ring))
      have hBp : B ^ (p - 1) * B = B ^ p := by
        nth_rw 2 [← Real.rpow_one B]; rw [← Real.rpow_add hB]; congr 1; ring
      exact ((abs_rpow_sub_rpow_le hp (norm_nonneg _) (norm_nonneg _) (hu_leB _) (hu_leB _)).trans
        (mul_le_mul_of_nonneg_left hdiff_u (by positivity))).trans_eq (by rw [← hBp]; ring)
    have hnorm_le : |∫ t in a k..b k, f (a k) - f t| ≤ ∫ t in a k..b k, |f (a k) - f t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ f (a k) - f t) (hab k)
    exact hnorm_le.trans ((intervalIntegral.integral_mono_on (hab k)
      (intervalIntegrable_const.sub hf_int.intervalIntegrable).abs
      (integrable_inv_one_add_sq.const_mul _).intervalIntegrable hpt).trans_eq
      (intervalIntegral.integral_const_mul _ _))
  have hsum_f := hasSum_intervalIntegral_scaled hf_int hh0 x₀
  have hsum_inv := hasSum_intervalIntegral_scaled integrable_inv_one_add_sq hh0 x₀
  have hsum_ak : Summable fun k : ℤ ↦ f (a k) := by
    have hsum_hf : Summable fun k : ℤ ↦ h * f (a k) := Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg hh0.le (Real.rpow_nonneg (norm_nonneg _) p))
      (fun k ↦ by linarith [(abs_le.mp (hcell k)).2])
      (hsum_f.summable.add (hsum_inv.summable.mul_left (3 * p * B ^ p * h)))
    simpa [hh0.ne'] using hsum_hf.mul_left h⁻¹
  have hdiff_sum : HasSum (fun k : ℤ ↦ h * f (a k) - ∫ t in a k..b k, f t)
      (h * (∑' k : ℤ, f (a k)) - ∫ t : ℝ, f t) := by
    simpa only [← tsum_mul_left] using (hsum_ak.hasSum.mul_left h).sub hsum_f
  refine ⟨hsum_ak, ?_⟩
  calc |h * (∑' k : ℤ, f (a k)) - ∫ t : ℝ, f t|
      = |∑' k : ℤ, (h * f (a k) - ∫ t in a k..b k, f t)| := by rw [hdiff_sum.tsum_eq]
    _ ≤ ∑' k : ℤ, |h * f (a k) - ∫ t in a k..b k, f t| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_sum.summable.norm
    _ ≤ ∑' k : ℤ, (3 * p * B ^ p * h) * ∫ t in a k..b k, (1 + t ^ 2)⁻¹ :=
        Summable.tsum_le_tsum hcell hdiff_sum.summable.abs (hsum_inv.summable.mul_left _)
    _ = (3 * p * B ^ p * ∫ t : ℝ, (1 + t ^ 2)⁻¹) * h := by
        rw [tsum_mul_left, hsum_inv.tsum_eq]; ring

private def zmodProdIntEquiv (Q : ℕ) [NeZero Q] : ZMod Q × ℤ ≃ ℤ where
  toFun p := (Q : ℤ) * p.2 + (p.1.val : ℤ)
  invFun x := ((x : ZMod Q), x / (Q : ℤ))
  left_inv := fun ⟨y, k⟩ ↦ by
    have hQpos : (0 : ℤ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    ext1; · simp
    · dsimp only
      rw [Int.add_ediv_of_dvd_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hQpos.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt y)),
        add_zero]
  right_inv x := by dsimp only; rw [ZMod.val_intCast, Int.mul_ediv_add_emod]

private lemma inv_mul_seqLpNorm_rpow_eq_sum (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (H : ZMod Q → ℂ) {u : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hu_sum : ∀ y : ZMod Q, Summable fun k : ℤ ↦ ‖u (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p) :
    L⁻¹ * seqLpNorm p (fun x : ℤ ↦ u ((x : ℝ) / L) * H (x : ZMod Q)) ^ p =
      ∑ y : ZMod Q, (1 / (Q : ℝ)) * ‖H y‖ ^ p *
        ((Q / L) * ∑' k : ℤ, ‖u (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let f : ZMod Q × ℤ → ℝ := fun q ↦ ‖H q.1‖ ^ p * ‖u (L⁻¹ * (q.1.val : ℝ) + (L⁻¹ * Q) * q.2)‖ ^ p
  have hsupp : ∀ y : ZMod Q, ∀ q ∉ Set.range (fun k : ℤ ↦ (y, k)),
      (if q.1 = y then f q else 0) = 0 := fun y q hq ↦
    ite_eq_right_iff.mpr fun heq ↦ False.elim (hq ⟨q.2, Prod.ext heq.symm rfl⟩)
  have hf_split : ∀ y : ZMod Q, Summable fun q : ZMod Q × ℤ ↦ if q.1 = y then f q else 0 :=
    fun y ↦ by
      have he : Function.Injective (fun k : ℤ ↦ (y, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
      rw [← he.summable_iff (f := fun q : ZMod Q × ℤ ↦ if q.1 = y then f q else 0) (hsupp y)]
      exact ((hu_sum y).mul_left (‖H y‖ ^ p)).congr fun k ↦ by simp [f]
  have htsum_f : ∑' q : ZMod Q × ℤ, f q =
      ∑ y : ZMod Q, ‖H y‖ ^ p * ∑' k : ℤ, ‖u (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p := by
    calc ∑' q : ZMod Q × ℤ, f q
        = ∑' q : ZMod Q × ℤ, ∑ y : ZMod Q, (if q.1 = y then f q else 0) :=
          tsum_congr fun q ↦ by simp
      _ = ∑ y : ZMod Q, ∑' k : ℤ, f (y, k) := by
          rw [Summable.tsum_finsetSum fun y _ ↦ hf_split y]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have he : Function.Injective (fun k : ℤ ↦ (y, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
          exact (he.tsum_eq (Function.support_subset_iff'.mpr (hsupp y))).symm.trans
            (tsum_congr fun k ↦ by simp)
      _ = ∑ y : ZMod Q, ‖H y‖ ^ p * ∑' k : ℤ, ‖u (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p :=
          Finset.sum_congr rfl fun y _ ↦ by simpa [f] using tsum_mul_left
  have hmatch : ∀ q : ZMod Q × ℤ, ‖u (((zmodProdIntEquiv Q q : ℤ) : ℝ) / L) *
      H (zmodProdIntEquiv Q q : ZMod Q)‖ ^ p = f q := fun ⟨y, k⟩ ↦ by
    simp only [zmodProdIntEquiv, Equiv.coe_fn_mk, f]
    rw [show (((Q : ℤ) * k + (y.val : ℤ) : ℤ) : ZMod Q) = y by simp,
      show (((Q : ℤ) * k + (y.val : ℤ) : ℤ) : ℝ) / L = L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k by
        push_cast; ring,
      norm_mul, mul_comm (‖u _‖), Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hrpow_cancel : seqLpNorm p (fun x : ℤ ↦ u ((x : ℝ) / L) * H (x : ZMod Q)) ^ p =
      ∑' x : ℤ, ‖u ((x : ℝ) / L) * H (x : ZMod Q)‖ ^ p := by
    rw [seqLpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hrpow_cancel, ← (zmodProdIntEquiv Q).tsum_eq, tsum_congr hmatch, htsum_f, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by field_simp [hQpos.ne', hL.ne']

private lemma tendsto_zmod_sum_of_term (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (H : ZMod Q → ℂ) (I : ℝ) (g : ℝ → ZMod Q → ℝ)
    (hg : ∀ y : ZMod Q, Filter.Tendsto (fun L ↦ g L y) Filter.atTop (nhds I)) :
    Filter.Tendsto (fun L ↦ ∑ y : ZMod Q, (1 / (Q : ℝ)) * ‖H y‖ ^ p * g L y)
      Filter.atTop (nhds (I * zmodLpNorm Q p H ^ p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrpow_H : zmodLpNorm Q p H ^ p = (1 / (Q : ℝ)) * ∑ y : ZMod Q, ‖H y‖ ^ p := by
    rw [zmodLpNorm_def, ← Real.rpow_mul (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [← show (∑ y : ZMod Q, (1 / (Q : ℝ)) * ‖H y‖ ^ p * I) = I * zmodLpNorm Q p H ^ p by
    rw [hrpow_H, ← Finset.sum_mul, Finset.mul_sum, mul_comm I]]
  exact tendsto_finsetSum _ fun y _ ↦ (hg y).const_mul _

private lemma tendsto_inv_mul_seqLpNorm_rpow_family (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (H : ZMod Q → ℂ) (φ : 𝓢(ℝ, ℂ)) (u : ℝ → ℝ → ℂ) {L₀ B C : ℝ}
    (hB : 0 < B) (hφ_b : ∀ t : ℝ, ‖φ t‖ ≤ B * (1 + t ^ 2)⁻¹)
    (hu_unif : ∀ L : ℝ, L₀ ≤ L →
      (∀ t : ℝ, HasDerivAt (u L) (deriv (u L) t) t) ∧
      (∀ t : ℝ, ‖u L t‖ ≤ B * (1 + t ^ 2)⁻¹) ∧
      (∀ t : ℝ, ‖deriv (u L) t‖ ≤ B * (1 + t ^ 2)⁻¹) ∧
      (∀ t : ℝ, ‖u L t - φ t‖ ≤ C * L⁻¹ * (1 + t ^ 2)⁻¹)) :
    Filter.Tendsto
      (fun L : ℝ ↦ L⁻¹ * seqLpNorm p (fun x : ℤ ↦ u L ((x : ℝ) / L) * H (x : ZMod Q)) ^ p)
      Filter.atTop (nhds ((∫ t : ℝ, ‖φ t‖ ^ p) * zmodLpNorm Q p H ^ p)) := by
  have hφ_leB : ∀ t : ℝ, ‖φ t‖ ≤ B := fun t ↦ (hφ_b t).trans
    (mul_le_of_le_one_right hB.le (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])))
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let Cerr : ℝ := 3 * p * B ^ p * ∫ t : ℝ, (1 + t ^ 2)⁻¹
  let Cdiff : ℝ := p * B ^ (p - 1) * C * ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hφ_int : Integrable fun t : ℝ ↦ ‖φ t‖ ^ p :=
    integrable_norm_rpow_of_bound hp hB.le φ.continuous hφ_b
  have hterm : ∀ y : ZMod Q, Filter.Tendsto (fun L : ℝ ↦
      (Q / L) * ∑' k : ℤ, ‖u L (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p)
      Filter.atTop (nhds (∫ t : ℝ, ‖φ t‖ ^ p)) := fun y ↦ by
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦
      ⟨max (max (Q : ℝ) L₀) ((Cerr * Q + Cdiff) / δ + 1), fun L hL ↦ ?_⟩
    have hQL : (Q : ℝ) ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
    have hL0 : 0 < L := lt_of_lt_of_le hQpos hQL
    obtain ⟨hu_deriv, hu_b, hu'_b, hdiff_b⟩ := hu_unif L
      ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
    have hriem := riemannSum_norm_rpow_bound hp hB (div_pos hQpos hL0) ((div_le_one hL0).mpr hQL)
      hu_deriv hu_b hu'_b (L⁻¹ * (y.val : ℝ))
    have hu_leB : ∀ t : ℝ, ‖u L t‖ ≤ B := fun t ↦ (hu_b t).trans
      (mul_le_of_le_one_right hB.le (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])))
    have hu_int : Integrable fun t : ℝ ↦ ‖u L t‖ ^ p := integrable_norm_rpow_of_bound hp hB.le
      (continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt) hu_b
    have hint_diff : |(∫ t : ℝ, ‖u L t‖ ^ p) - (∫ t : ℝ, ‖φ t‖ ^ p)| ≤ Cdiff * L⁻¹ := by
      rw [← integral_sub hu_int hφ_int]
      have hnorm_le : |∫ t : ℝ, ‖u L t‖ ^ p - ‖φ t‖ ^ p| ≤
          ∫ t : ℝ, |‖u L t‖ ^ p - ‖φ t‖ ^ p| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t : ℝ ↦ ‖u L t‖ ^ p - ‖φ t‖ ^ p)
      refine hnorm_le.trans ((integral_mono (hu_int.sub hφ_int).abs
        (integrable_inv_one_add_sq.const_mul (p * B ^ (p - 1) * C * L⁻¹)) fun t ↦ ?_).trans_eq
        (by rw [integral_const_mul]; dsimp [Cdiff]; ring))
      exact ((abs_rpow_sub_rpow_le hp (norm_nonneg _) (norm_nonneg _) (hu_leB t) (hφ_leB t)).trans
        (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (hdiff_b t))
          (by positivity))).trans_eq (by ring)
    have htri : |((Q : ℝ) / L) * (∑' k : ℤ, ‖u L (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p) -
        (∫ t : ℝ, ‖φ t‖ ^ p)| ≤ (Cerr * Q + Cdiff) * L⁻¹ := by
      have hsub := abs_add_le
        (((Q : ℝ) / L) * (∑' k : ℤ, ‖u L (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p) -
          (∫ t : ℝ, ‖u L t‖ ^ p)) ((∫ t : ℝ, ‖u L t‖ ^ p) - (∫ t : ℝ, ‖φ t‖ ^ p))
      rw [sub_add_sub_cancel] at hsub
      have hriem_err : |((Q : ℝ) / L) * (∑' k : ℤ,
          ‖u L (L⁻¹ * (y.val : ℝ) + (L⁻¹ * Q) * k)‖ ^ p) - (∫ t : ℝ, ‖u L t‖ ^ p)| ≤
          Cerr * ((Q : ℝ) / L) := by
        simpa only [show (Q : ℝ) / L = L⁻¹ * Q by ring] using hriem.2
      exact (hsub.trans (add_le_add hriem_err hint_diff)).trans_eq (by ring)
    have hmul_lt : Cerr * Q + Cdiff < δ * L := mul_comm L δ ▸
      (div_lt_iff₀ hδ).mp (lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hL))
    rw [Real.dist_eq]; exact lt_of_le_of_lt htri ((mul_inv_lt_iff₀ hL0).mpr hmul_lt)
  refine (tendsto_zmod_sum_of_term Q hp H _ _ hterm).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max (Q : ℝ) L₀)] with L hL
  have hQL : (Q : ℝ) ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le hQpos hQL
  obtain ⟨hu_deriv, hu_b, hu'_b, _⟩ := hu_unif L ((le_max_right _ _).trans hL)
  exact (inv_mul_seqLpNorm_rpow_eq_sum Q hp H hL0 fun y ↦ (riemannSum_norm_rpow_bound hp hB
    (mul_pos (inv_pos.mpr hL0) hQpos) (by rw [inv_mul_le_iff₀ hL0, mul_one]; exact hQL)
    hu_deriv hu_b hu'_b (L⁻¹ * (y.val : ℝ))).1).symm

lemma tendsto_inv_mul_seqLpNorm_rpow_transferSeq (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (H : ZMod Q → ℂ) (φ : 𝓢(ℝ, ℂ)) :
    Filter.Tendsto (fun L : ℝ ↦ L⁻¹ * seqLpNorm p (transferSeq Q H φ L) ^ p)
      Filter.atTop (nhds ((∫ t : ℝ, ‖φ t‖ ^ p) * zmodLpNorm Q p H ^ p)) := by
  obtain ⟨B₀, _, hB₀⟩ := schwartz_bound_inv_one_add_sq φ
  obtain ⟨B₁, _, hB₁⟩ := schwartz_bound_inv_one_add_sq (SchwartzMap.derivCLM ℂ ℂ φ)
  let B : ℝ := max (max B₀ B₁) 1
  have hφ_b : ∀ t : ℝ, ‖φ t‖ ≤ B * (1 + t ^ 2)⁻¹ := fun t ↦ (hB₀ t).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  have hφ'_b : ∀ t : ℝ, ‖deriv (φ : ℝ → ℂ) t‖ ≤ B * (1 + t ^ 2)⁻¹ := fun t ↦ by
    rw [← SchwartzMap.derivCLM_apply ℂ φ t]
    exact (hB₁ t).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  simp_rw [show ∀ L, transferSeq Q H φ L = fun x : ℤ ↦ φ ((x : ℝ) / L) * H (x : ZMod Q)
    from fun L ↦ funext (transferSeq_def Q H φ L)]
  exact tendsto_inv_mul_seqLpNorm_rpow_family Q hp H φ (fun _ ↦ (φ : ℝ → ℂ)) (L₀ := 1) (C := 0)
    (by positivity) hφ_b fun _ _ ↦
    ⟨fun t ↦ φ.differentiableAt.hasDerivAt, hφ_b, hφ'_b, fun t ↦ by simp⟩

open scoped LineDeriv in
private lemma fourierInv_bound_of_support_Icc {g : 𝓢(ℝ, ℂ)}
    (hg_supp : Function.support (g : ℝ → ℂ) ⊆ Set.Icc (-1 : ℝ) 1)
    {M₀ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (h0 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖g η‖ ≤ M₀)
    (h2 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (deriv (g : ℝ → ℂ)) η‖ ≤ M₂) (t : ℝ) :
    ‖(𝓕⁻ g) t‖ ≤ (2 * M₀ + M₂ / (2 * Real.pi ^ 2)) * (1 + t ^ 2)⁻¹ := by
  have hIcc_bound : ∀ (h : 𝓢(ℝ, ℂ)) {M : ℝ}, 0 ≤ M →
      Function.support (h : ℝ → ℂ) ⊆ Set.Icc (-1 : ℝ) 1 →
      (∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖h η‖ ≤ M) → ∀ y : ℝ, ‖(𝓕⁻ h) y‖ ≤ 2 * M := by
    intro h M _ hh_supp hh_b y; rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hnorm : ∀ η : ℝ,
        ‖Complex.exp ((↑(2 * Real.pi * inner ℝ η y) : ℂ) * Complex.I) • h η‖ = ‖h η‖ :=
      fun η ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcompl : ∀ η ∉ Set.Icc (-1 : ℝ) 1,
        ‖Complex.exp ((↑(2 * Real.pi * inner ℝ η y) : ℂ) * Complex.I) • h η‖ = 0 := fun η hη ↦ by
      rw [hnorm]; by_contra hne
      exact hη (hh_supp (Function.mem_support.mpr (norm_ne_zero_iff.mp hne)))
    refine ((norm_integral_le_integral_norm _).trans_eq
      (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm).trans ?_
    refine (setIntegral_mono_on
      ((h.integrable.norm.congr
        (Filter.Eventually.of_forall fun η ↦ (hnorm η).symm)).integrableOn)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      fun η hη ↦ (hnorm η).symm ▸ hh_b η hη).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]; norm_num
  have hsupp_ld : ∀ f : 𝓢(ℝ, ℂ), Function.support (f : ℝ → ℂ) ⊆ Set.Icc (-1 : ℝ) 1 →
      Function.support ((∂_{(1 : ℝ)} f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆ Set.Icc (-1 : ℝ) 1 := fun f hf ↦
    (subset_tsupport _).trans
      ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans (closure_minimal hf isClosed_Icc))
  let g₁ : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} g; let g₂ : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} g₁
  have hg₁_eq : (g₁ : ℝ → ℂ) = deriv (g : ℝ → ℂ) := funext fun x ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hg₂_eq : ∀ η : ℝ, g₂ η = deriv (deriv (g : ℝ → ℂ)) η := fun η ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, hg₁_eq]
  have h2_bound : ‖(𝓕⁻ g₂) t‖ ≤ 2 * M₂ := hIcc_bound g₂ hM₂
    (hsupp_ld g₁ (hsupp_ld g hg_supp)) (fun η hη ↦ by rw [hg₂_eq]; exact h2 η hη) t
  have hlin : (inner ℝ · (1 : ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  have hfg₂ : (𝓕⁻ g₂) t = (-(2 * Real.pi * Complex.I)) ^ 2 * ((t : ℂ) ^ 2 * (𝓕⁻ g) t) := by
    have hstep : ∀ f : 𝓢(ℝ, ℂ),
        (𝓕⁻ (∂_{(1 : ℝ)} f)) t = -(2 * Real.pi * Complex.I) * ((t : ℂ) * (𝓕⁻ f) t) := fun f ↦ by
      have hcoe := congrFun (SchwartzMap.smulLeftCLM_apply hlin (𝓕⁻ f)) t
      rw [SchwartzMap.fourierInv_lineDerivOp_eq f (1 : ℝ), smul_apply, hcoe]; simp [smul_eq_mul]
    rw [show g₂ = ∂_{(1 : ℝ)} g₁ from rfl, hstep g₁, show g₁ = ∂_{(1 : ℝ)} g from rfl, hstep g]
    ring
  have hnorm_coeff : ‖(-(2 * Real.pi * Complex.I)) ^ 2‖ = 4 * Real.pi ^ 2 := by
    rw [norm_pow, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]; ring
  have hsq : t ^ 2 * ‖(𝓕⁻ g) t‖ ≤ M₂ / (2 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : (4 * Real.pi ^ 2) * (t ^ 2 * ‖(𝓕⁻ g) t‖) ≤ 2 * M₂ :=
      (show (4 * Real.pi ^ 2) * (t ^ 2 * ‖(𝓕⁻ g) t‖) = ‖(𝓕⁻ g₂) t‖ by
        rw [hfg₂, norm_mul, norm_mul, hnorm_coeff, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]).trans_le h2_bound
    linarith
  have h1 := hIcc_bound g hM₀ hg_supp h0 t
  rw [le_mul_inv_iff₀ (by positivity)]; linarith

private lemma deriv_deriv_mul_eq {a b : ℝ → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (η : ℝ) :
    deriv (deriv (fun x ↦ a x * b x)) η =
      deriv (deriv a) η * b η + 2 * (deriv a η * deriv b η) + a η * deriv (deriv b) η := by
  have had := ha.differentiable (by norm_num); have hbd := hb.differentiable (by norm_num)
  have ha1 : DifferentiableAt ℝ (deriv a) η :=
    (((ha.of_le le_rfl : ContDiff ℝ (1 + 1) a).deriv').differentiable
      (by norm_num)).differentiableAt
  have hb1 : DifferentiableAt ℝ (deriv b) η :=
    (((hb.of_le le_rfl : ContDiff ℝ (1 + 1) b).deriv').differentiable
      (by norm_num)).differentiableAt
  rw [show deriv (fun x ↦ a x * b x) = fun x ↦ deriv a x * b x + a x * deriv b x from
      funext fun x ↦ deriv_fun_mul had.differentiableAt hbd.differentiableAt,
    deriv_fun_add (ha1.fun_mul hbd.differentiableAt) (had.differentiableAt.fun_mul hb1),
    deriv_fun_mul ha1 hbd.differentiableAt, deriv_fun_mul had.differentiableAt hb1]
  ring

private lemma fourierInv_mul_schwartz_bound {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (f₀ : 𝓢(ℝ, ℂ)) (hf_supp : Function.support (f₀ : ℝ → ℂ) ⊆ Set.Icc (-1 : ℝ) 1)
    {A₀ A₁ A₂ L₀ L₁ L₂ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (ha₀ : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖a η‖ ≤ A₀)
    (ha₁ : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv a η‖ ≤ A₁)
    (ha₂ : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (deriv a) η‖ ≤ A₂)
    (hf₀ : ∀ η : ℝ, ‖f₀ η‖ ≤ L₀) (hf₁ : ∀ η : ℝ, ‖deriv (f₀ : ℝ → ℂ) η‖ ≤ L₁)
    (hf₂ : ∀ η : ℝ, ‖deriv (deriv (f₀ : ℝ → ℂ)) η‖ ≤ L₂) (t : ℝ) :
    ‖𝓕⁻ (fun η : ℝ ↦ a η * f₀ η) t‖ ≤
      (2 * (A₀ * L₀) + (A₂ * L₀ + 2 * (A₁ * L₁) + A₀ * L₂) / (2 * Real.pi ^ 2)) *
        (1 + t ^ 2)⁻¹ := by
  have hcs : HasCompactSupport fun η : ℝ ↦ a η * f₀ η :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun η hη ↦
      hf_supp fun h0 ↦ hη (by simp [h0])
  let ψ : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap (ha.mul ((f₀.smooth ⊤).of_le (mod_cast le_top)))
  have hψ_coe : (ψ : ℝ → ℂ) = fun η : ℝ ↦ a η * f₀ η := rfl
  have h0 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖ψ η‖ ≤ A₀ * L₀ := fun η hη ↦ by
    rw [hψ_coe, norm_mul]; exact mul_le_mul (ha₀ η hη) (hf₀ η) (norm_nonneg _) hA₀
  have h2 : ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      ‖deriv (deriv (ψ : ℝ → ℂ)) η‖ ≤ A₂ * L₀ + 2 * (A₁ * L₁) + A₀ * L₂ := fun η hη ↦ by
    rw [hψ_coe, deriv_deriv_mul_eq (contDiff_infty.mp ha 2) (f₀.smooth 2) η]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul]; exact mul_le_mul (ha₂ η hη) (hf₀ η) (norm_nonneg _) hA₂
    · rw [norm_mul, Complex.norm_ofNat, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ha₁ η hη) (hf₁ η) (norm_nonneg _) hA₁)
        (by positivity)
    · rw [norm_mul]; exact mul_le_mul (ha₀ η hη) (hf₂ η) (norm_nonneg _) hA₀
  rw [← hψ_coe, ← SchwartzMap.fourierInv_coe]
  exact fourierInv_bound_of_support_Icc
    (fun η hη ↦ hf_supp fun h0 ↦ hη (by simp [hψ_coe, h0]))
    (by positivity) (by positivity) h0 h2 t

private lemma schwartz_deriv_bounds (f : 𝓢(ℝ, ℂ)) :
    ∃ K₀ K₁ K₂ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ x : ℝ, ‖f x‖ ≤ K₀) ∧ (∀ x : ℝ, ‖deriv (f : ℝ → ℂ) x‖ ≤ K₁) ∧
      (∀ x : ℝ, ‖deriv (deriv (f : ℝ → ℂ)) x‖ ≤ K₂) := by
  let f₁ := SchwartzMap.derivCLM ℂ ℂ f; let f₂ := SchwartzMap.derivCLM ℂ ℂ f₁
  obtain ⟨K₀, hK₀, hb₀⟩ := f.decay 0 0; obtain ⟨K₁, hK₁, hb₁⟩ := f₁.decay 0 0
  obtain ⟨K₂, hK₂, hb₂⟩ := f₂.decay 0 0
  have hf₁ : (f₁ : ℝ → ℂ) = deriv (f : ℝ → ℂ) := funext (SchwartzMap.derivCLM_apply ℂ f)
  have hf₂ : (f₂ : ℝ → ℂ) = deriv (deriv (f : ℝ → ℂ)) :=
    funext fun x ↦ by rw [SchwartzMap.derivCLM_apply ℂ f₁ x, hf₁]
  refine ⟨K₀, K₁, K₂, hK₀.le, hK₁.le, hK₂.le,
    fun x ↦ by simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hb₀ x,
    fun x ↦ by simpa [← hf₁, pow_zero, one_mul, norm_iteratedFDeriv_zero] using hb₁ x,
    fun x ↦ by simpa [← hf₂, pow_zero, one_mul, norm_iteratedFDeriv_zero] using hb₂ x⟩

private lemma deriv_scale_schwartz (m : 𝓢(ℝ, ℂ)) (r η : ℝ) :
    deriv (fun x : ℝ ↦ m (r * x)) η = (r : ℂ) * deriv (m : ℝ → ℂ) (r * η) := by
  have hcomp :=
    m.differentiableAt.hasDerivAt.scomp η (by simpa using (hasDerivAt_id η).const_mul r)
  change deriv (m ∘ fun x : ℝ ↦ r * x) η = _; rw [hcomp.deriv, Complex.real_smul]

private lemma deriv_deriv_scale_schwartz (m : 𝓢(ℝ, ℂ)) (r η : ℝ) :
    deriv (deriv (fun x : ℝ ↦ m (r * x))) η =
      (r ^ 2 : ℂ) * deriv (deriv (m : ℝ → ℂ)) (r * η) := by
  let m₁ := SchwartzMap.derivCLM ℂ ℂ m
  have hmd : deriv (m : ℝ → ℂ) = (m₁ : ℝ → ℂ) := funext (SchwartzMap.derivCLM_apply ℂ m)
  have hcomp :=
    m₁.differentiableAt.hasDerivAt.scomp η (by simpa using (hasDerivAt_id η).const_mul r)
  rw [show deriv (fun x : ℝ ↦ m (r * x)) = fun x : ℝ ↦ (r : ℂ) * m₁ (r * x) from
    funext fun x ↦ by rw [deriv_scale_schwartz, hmd], hmd]
  change deriv (fun x : ℝ ↦ (r : ℂ) * (m₁ ∘ fun y : ℝ ↦ r * y) x) η = _
  rw [(hcomp.const_mul (r : ℂ)).deriv, Complex.real_smul]; ring

private lemma filteredTestFn_uniform_bounds {φ m : 𝓢(ℝ, ℂ)}
    (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1) (hm0 : m 0 = 1) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧
      (∀ (r : ℝ), 0 < r → r ≤ 1 →
        let g : ℝ → ℂ := fun y ↦ 𝓕⁻ (fun η : ℝ ↦ m (r * η) * 𝓕 (φ : ℝ → ℂ) η) y
        (∀ t : ℝ, HasDerivAt g (deriv g t) t) ∧
        (∀ t : ℝ, ‖g t‖ ≤ B * (1 + t ^ 2)⁻¹) ∧
        (∀ t : ℝ, ‖deriv g t‖ ≤ B * (1 + t ^ 2)⁻¹) ∧
        (∀ t : ℝ, ‖g t - φ t‖ ≤ C * r * (1 + t ^ 2)⁻¹)) := by
  obtain ⟨K₀, K₁, K₂, hK₀, hK₁, hK₂, hm_b, hm₁_b, hm₂_b⟩ := schwartz_deriv_bounds m
  let f₀ := 𝓕 φ
  obtain ⟨L₀, L₁, L₂, hL₀, hL₁, hL₂, hf₀_b, hf₁_b, hf₂_b⟩ := schwartz_deriv_bounds f₀
  have hf_supp : Function.support (f₀ : ℝ → ℂ) ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun η hη ↦ hφ_supp (by rwa [← SchwartzMap.fourier_coe φ])
  let B₁ := 2 * (K₀ * L₀) + (K₂ * L₀ + 2 * (K₁ * L₁) + K₀ * L₂) / (2 * Real.pi ^ 2)
  let N₀ := 2 * Real.pi * K₀; let N₁ := 2 * Real.pi * (K₀ + K₁)
  let N₂ := 2 * Real.pi * (2 * K₁ + K₂)
  let B₂ := 2 * (N₀ * L₀) + (N₂ * L₀ + 2 * (N₁ * L₁) + N₀ * L₂) / (2 * Real.pi ^ 2)
  let B := max (max B₁ B₂) 1
  let C := 2 * (K₁ * L₀) + (K₂ * L₀ + 2 * (K₁ * L₁) + K₁ * L₂) / (2 * Real.pi ^ 2)
  refine ⟨B, C, by positivity, by positivity, fun r hr0 hr1 ↦ ?_⟩
  have hm_r_cd : ContDiff ℝ ∞ fun η : ℝ ↦ m (r * η) :=
    ((m.smooth ⊤).of_le (mod_cast le_top)).comp (contDiff_const.mul contDiff_id)
  have hcs : HasCompactSupport fun η : ℝ ↦ m (r * η) * 𝓕 (φ : ℝ → ℂ) η :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun η hη ↦
      hφ_supp fun h0 ↦ hη (by simp [h0])
  let ψ : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap (hm_r_cd.mul
    (by rw [← SchwartzMap.fourier_coe φ]; exact (f₀.smooth ⊤).of_le (mod_cast le_top)))
  have hψ_coe : (ψ : ℝ → ℂ) = fun η : ℝ ↦ m (r * η) * 𝓕 (φ : ℝ → ℂ) η := rfl
  have hFψ_coe : ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      fun y : ℝ ↦ 𝓕⁻ (fun η : ℝ ↦ m (r * η) * 𝓕 (φ : ℝ → ℂ) η) y := by
    rw [SchwartzMap.fourierInv_coe, hψ_coe]
  have hm_r_1_r : ∀ η : ℝ, ‖deriv (fun x : ℝ ↦ m (r * x)) η‖ ≤ K₁ * r := fun η ↦ by
    rw [deriv_scale_schwartz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_mul_of_nonneg_left (hm₁_b _) hr0.le).trans_eq (by ring)
  have hm_r_2_r : ∀ η : ℝ, ‖deriv (deriv (fun x : ℝ ↦ m (r * x))) η‖ ≤ K₂ * r := fun η ↦ by
    rw [deriv_deriv_scale_schwartz, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    exact (mul_le_mul (by nlinarith [sq_nonneg r] : r ^ 2 ≤ r) (hm₂_b _)
      (norm_nonneg _) hr0.le).trans_eq (by ring)
  have hm_r_1 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (fun x : ℝ ↦ m (r * x)) η‖ ≤ K₁ :=
    fun η _ ↦ (hm_r_1_r η).trans (mul_le_of_le_one_right hK₁ hr1)
  have hm_r_2 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (deriv (fun x : ℝ ↦ m (r * x))) η‖ ≤ K₂ :=
    fun η _ ↦ (hm_r_2_r η).trans (mul_le_of_le_one_right hK₂ hr1)
  have hg_b : ∀ t : ℝ, ‖(𝓕⁻ ψ) t‖ ≤ B * (1 + t ^ 2)⁻¹ := fun t ↦ by
    have hb := fourierInv_mul_schwartz_bound hm_r_cd f₀ hf_supp hK₀ hK₁ hK₂ hL₀ hL₁ hL₂
      (fun η _ ↦ hm_b _) hm_r_1 hm_r_2 hf₀_b hf₁_b hf₂_b t
    rw [SchwartzMap.fourierInv_coe, hψ_coe, ← SchwartzMap.fourier_coe φ]
    exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by positivity))
  let c : ℝ → ℂ := fun η ↦ (2 * Real.pi * Complex.I) * (η : ℂ)
  have hc_cd : ContDiff ℝ ∞ c :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le (mod_cast le_top))
  let a₂ : ℝ → ℂ := fun η ↦ c η * m (r * η)
  have hc_d1 : ∀ η : ℝ, deriv c η = 2 * Real.pi * Complex.I := fun η ↦
    ((hasDerivAt_id η).ofReal_comp.const_mul (2 * Real.pi * Complex.I)).deriv.trans (mul_one _)
  have hc_d2 : ∀ η : ℝ, deriv (deriv c) η = 0 := fun η ↦ by
    rw [show deriv c = fun _ : ℝ ↦ 2 * Real.pi * Complex.I from funext hc_d1, deriv_const]
  have hpi2 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have ha₂_0 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖a₂ η‖ ≤ N₀ := fun η hη ↦ by
    dsimp [a₂, c, N₀]; rw [norm_mul, norm_mul, hpi2, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * Real.pi * |η| * ‖m (r * η)‖ ≤ 2 * Real.pi * 1 * K₀ := by
          gcongr; exacts [abs_le.mpr hη, hm_b _]
      _ = 2 * Real.pi * K₀ := by ring
  have ha₂_1 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv a₂ η‖ ≤ N₁ := fun η hη ↦ by
    have hd := deriv_fun_mul
      ((hasDerivAt_id η).ofReal_comp.const_mul (2 * Real.pi * Complex.I)).differentiableAt
      (m.differentiableAt.comp η (differentiableAt_id.const_mul r))
    dsimp only [Function.comp_def, id_eq] at hd
    change deriv a₂ η = _ at hd; rw [hd, hc_d1 η]; dsimp only [c, N₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hpi2, norm_mul, norm_mul, hpi2, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * Real.pi * ‖m (r * η)‖ + 2 * Real.pi * |η| * ‖deriv (fun x ↦ m (r * x)) η‖
        ≤ 2 * Real.pi * K₀ + 2 * Real.pi * 1 * K₁ := by
          gcongr; exacts [hm_b _, abs_le.mpr hη, hm_r_1 η hη]
      _ = 2 * Real.pi * (K₀ + K₁) := by ring
  have ha₂_2 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖deriv (deriv a₂) η‖ ≤ N₂ := fun η hη ↦ by
    rw [deriv_deriv_mul_eq (contDiff_infty.mp hc_cd 2) (contDiff_infty.mp hm_r_cd 2) η, hc_d1 η,
      hc_d2 η, zero_mul, zero_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat, norm_mul, hpi2, norm_mul]
    dsimp only [c, N₂]; rw [norm_mul, hpi2, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * (2 * Real.pi * ‖deriv (fun x ↦ m (r * x)) η‖) +
          2 * Real.pi * |η| * ‖deriv (deriv (fun x ↦ m (r * x))) η‖
        ≤ 2 * (2 * Real.pi * K₁) + 2 * Real.pi * 1 * K₂ := by
          gcongr; exacts [hm_r_1 η hη, abs_le.mpr hη, hm_r_2 η hη]
      _ = 2 * Real.pi * (2 * K₁ + K₂) := by ring
  have hderiv_b : ∀ t : ℝ, ‖deriv ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t‖ ≤ B * (1 + t ^ 2)⁻¹ := fun t ↦ by
    have hlin : (inner ℝ · (1 : ℝ)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
    let ψ₁ : 𝓢(ℝ, ℂ) :=
      (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) ψ
    have hψ₁_eq : (ψ₁ : ℝ → ℂ) = fun η : ℝ ↦ a₂ η * f₀ η := by
      ext η; have hcoe := congrFun (SchwartzMap.smulLeftCLM_apply hlin ψ) η
      rw [smul_apply, hcoe, hψ_coe, ← SchwartzMap.fourier_coe φ]; simp [a₂, c, smul_eq_mul]; ring
    have hd := congrFun (congrArg DFunLike.coe (SchwartzMap.lineDerivOp_fourierInv_eq ψ 1)) t
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] at hd
    change deriv ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t = (𝓕⁻ ψ₁) t at hd
    rw [hd, SchwartzMap.fourierInv_coe, hψ₁_eq]
    exact (fourierInv_mul_schwartz_bound (hc_cd.mul hm_r_cd) f₀ hf_supp (A₀ := N₀) (A₁ := N₁)
      (A₂ := N₂) (by positivity) (by positivity) (by positivity) hL₀ hL₁ hL₂ ha₂_0 ha₂_1 ha₂_2
      hf₀_b hf₁_b hf₂_b t).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  let a₃ : ℝ → ℂ := fun η ↦ m (r * η) - 1
  have ha₃_0 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖a₃ η‖ ≤ K₁ * r := fun η hη ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ m.differentiableAt)
      (fun x _ ↦ hm₁_b x) (Set.mem_univ 0) (Set.mem_univ (r * η))
    rw [hm0, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hr0] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr0.le (abs_le.mpr hη))
      hK₁).trans_eq (by ring))
  have hdiff_b : ∀ t : ℝ, ‖(𝓕⁻ ψ) t - φ t‖ ≤ C * r * (1 + t ^ 2)⁻¹ := fun t ↦ by
    have hcs_δ : HasCompactSupport fun η : ℝ ↦ a₃ η * f₀ η :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun η hη ↦
        hf_supp fun h0 ↦ hη (by simp [h0])
    let δ : 𝓢(ℝ, ℂ) := hcs_δ.toSchwartzMap
      ((hm_r_cd.sub contDiff_const).mul ((f₀.smooth ⊤).of_le (mod_cast le_top)))
    have hδ_eq : δ + f₀ = ψ := by
      ext η; simp [δ, ψ, a₃, f₀, ← SchwartzMap.fourier_coe φ, sub_mul]
    have heq : (𝓕⁻ ψ) t - φ t = (𝓕⁻ δ) t := by
      have hadd := congrFun (congrArg DFunLike.coe (FourierTransform.fourierInv_add δ f₀)) t
      rw [hδ_eq, FourierPair.fourierInv_fourier_eq φ] at hadd
      exact (eq_sub_of_add_eq hadd.symm).symm
    rw [heq, SchwartzMap.fourierInv_coe]
    refine (fourierInv_mul_schwartz_bound (hm_r_cd.sub contDiff_const) f₀ hf_supp (A₀ := K₁ * r)
      (A₁ := K₁ * r) (A₂ := K₂ * r) (by positivity) (by positivity) (by positivity) hL₀ hL₁ hL₂
      ha₃_0 (fun η _ ↦ by rw [show deriv a₃ η = deriv (fun x ↦ m (r * x)) η from
        deriv_sub_const 1]; exact hm_r_1_r η)
      (fun η _ ↦ by rw [show deriv a₃ = deriv (fun x ↦ m (r * x)) from
        funext fun _ ↦ deriv_sub_const 1]; exact hm_r_2_r η)
      hf₀_b hf₁_b hf₂_b t).trans_eq (by dsimp [C]; ring)
  exact ⟨fun t ↦ by simpa only [← hFψ_coe] using (𝓕⁻ ψ).differentiableAt.hasDerivAt,
    fun t ↦ by simpa only [← hFψ_coe, ← SchwartzMap.fourierInv_coe] using hg_b t,
    fun t ↦ by simpa only [← hFψ_coe] using hderiv_b t,
    fun t ↦ by simpa only [← hFψ_coe, ← SchwartzMap.fourierInv_coe] using hdiff_b t⟩

lemma tendsto_inv_mul_seqLpNorm_rpow_filtered (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (H : ZMod Q → ℂ) {φ m : 𝓢(ℝ, ℂ)}
    (hφ_supp : Function.support (𝓕 (φ : ℝ → ℂ)) ⊆ Set.Icc (-1 : ℝ) 1)
    (hm0 : m 0 = 1) {ε : ℝ} (hε0 : 0 < ε) :
    Filter.Tendsto
      (fun L : ℝ ↦ L⁻¹ * seqLpNorm p
        (fun x : ℤ ↦ filteredTestFn φ m ε L ((x : ℝ) / L) * H (x : ZMod Q)) ^ p)
      Filter.atTop (nhds ((∫ t : ℝ, ‖φ t‖ ^ p) * zmodLpNorm Q p H ^ p)) := by
  obtain ⟨B₀, C₀, hB₀, _, h_unif⟩ := filteredTestFn_uniform_bounds hφ_supp hm0
  obtain ⟨Bφ, _, hBφ⟩ := schwartz_bound_inv_one_add_sq φ
  let B : ℝ := max B₀ Bφ
  have hφ_b : ∀ t : ℝ, ‖φ t‖ ≤ B * (1 + t ^ 2)⁻¹ := fun t ↦
    (hBφ t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine tendsto_inv_mul_seqLpNorm_rpow_family Q hp H φ (fun L ↦ filteredTestFn φ m ε L)
    (L₀ := ε⁻¹) (C := C₀ * ε⁻¹) (lt_of_lt_of_le hB₀ (le_max_left _ _)) hφ_b fun L hεL ↦ ?_
  have hL0 : 0 < L := lt_of_lt_of_le (inv_pos.mpr hε0) hεL
  have hr1 : (ε * L)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hε0).mp hεL
  obtain ⟨hd, hb, hdb, hdiff⟩ := h_unif ((ε * L)⁻¹) (inv_pos.mpr (mul_pos hε0 hL0)) hr1
  rw [show filteredTestFn φ m ε L = fun y ↦ 𝓕⁻ (fun η ↦ m ((ε * L)⁻¹ * η) * 𝓕 (φ : ℝ → ℂ) η) y
    from funext (filteredTestFn_def φ m ε L)]
  exact ⟨hd, fun t ↦ (hb t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun t ↦ (hdb t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun t ↦ (hdiff t).trans_eq (by rw [mul_inv]; ring)⟩

/-! ### Main Transference Theorem -/

/-- Transference inequality bounding the $\ell^p(\mathbb{Z}/(N+1)\mathbb{Z})$ operator norm of
$P_N^{(N+1)}$ by the $\ell^p(\mathbb{Z})$ operator norm of the canonical-fraction multiplier
$\Delta_{\varepsilon,\mathcal{R}_{\le N}}[m]$ for $N \ge 3$, $0 < \varepsilon \le N^{-2}$,
$\mathrm{supp}(m) \subseteq [-1/2, 1/2]$, $m(0) = 1$, and $1 \le p$. -/
theorem zmodLpOpNorm_projCanonical_le_ionescuWaingerOpNorm {N : ℕ} (hN : 3 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ ((N : ℝ) ^ 2)⁻¹)
    {m : 𝓢(ℝ, ℂ)} (hm_supp : Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hm0 : m 0 = 1) {p : ℝ} (hp : 1 ≤ p) :
    let Q := N + 1
    have : NeZero Q := ⟨by omega⟩
    zmodLpOpNorm Q p hp (projCanonicalZModLM Q N) ≤ ionescuWaingerOpNorm ε hε0 N m p hp := by
  intro Q; have : NeZero Q := ⟨by omega⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let M : ℝ := ionescuWaingerOpNorm ε hε0 N m p hp
  have hM0 : 0 ≤ M := ionescuWaingerOpNorm_nonneg ε hε0 N m p hp
  refine zmodLpOpNorm_le_of_bound Q hp (projCanonicalZModLM Q N) hM0 fun F ↦ ?_
  by_cases hF : F = 0
  · subst hF; simp only [map_zero]
    rw [show zmodLpNorm Q p 0 = 0 by simpa using zmodLpNorm_smul Q hp (0 : ℂ) 0, mul_zero]
  · have hF_pos : 0 < zmodLpNorm Q p F := zmodLpNorm_pos Q p hF
    let φ : 𝓢(ℝ, ℂ) := bandlimitedTestSchwartz
    have hφ_supp := support_fourier_bandlimitedTestSchwartz
    let I : ℝ := ∫ t : ℝ, ‖φ t‖ ^ p
    have hI_pos : 0 < I := integral_norm_rpow_bandlimitedTestSchwartz_pos hp
    let c : ℝ := min (ε / 2) ((((N + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ - ε / 2)
    have hc_pos : 0 < c := by
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      have hN1 : ((N + 1 : ℕ) : ℝ) * (N : ℝ) < 2 * (N : ℝ) ^ 2 := by push_cast; nlinarith
      have hsep : ε / 2 ≤ (2 * (N : ℝ) ^ 2)⁻¹ :=
        (div_le_div_of_nonneg_right hεN (by positivity)).trans_eq (by ring)
      exact lt_min (by positivity) (by linarith [inv_strictAnti₀ (by positivity) hN1])
    have h_ev_L : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L ∧ L⁻¹ < c ∧ transferSeq Q F φ L ≠ 0 := by
      refine (Filter.eventually_ge_atTop 1).and (Filter.Eventually.and ?_ ?_)
      · filter_upwards [Filter.eventually_gt_atTop c⁻¹] with L hL
        exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr hc_pos) hL) hc_pos).mpr hL
      · filter_upwards [(tendsto_inv_mul_seqLpNorm_rpow_transferSeq Q hp F φ).eventually
          (isOpen_Ioi.mem_nhds (mul_pos hI_pos (Real.rpow_pos_of_pos hF_pos p)))]
          with L hnorm_pos hzero
        simp [seqLpNorm_def, hzero, hp0.ne'] at hnorm_pos
    have h_ev_le : ∀ᶠ L : ℝ in Filter.atTop,
        L⁻¹ * seqLpNorm p (fun x : ℤ ↦ filteredTestFn φ m ε L ((x : ℝ) / L) *
          projCanonicalZMod Q N F (x : ZMod Q)) ^ p ≤
        M ^ p * (L⁻¹ * seqLpNorm p (transferSeq Q F φ L) ^ p) := by
      filter_upwards [h_ev_L] with L ⟨hL1, hL_large, hne⟩
      have hsum1 := summable_norm_transferSeq Q F φ (by linarith : 0 < L)
      have hle_p : seqLpNorm p (ionescuWaingerOp ε N m (transferSeq Q F φ L)) ^ p ≤
          M ^ p * seqLpNorm p (transferSeq Q F φ L) ^ p := by
        rw [← Real.mul_rpow hM0 (seqLpNorm_nonneg _ _)]
        exact Real.rpow_le_rpow (seqLpNorm_nonneg _ _)
          ((div_le_iff₀ (seqLpNorm_pos (summable_rpow_of_summable_norm hp hsum1) hne)).mp
            (le_ionescuWaingerOpNorm_of_witness hp hε0 hne hsum1).2) hp0.le
      rw [← funext fun x ↦
        ionescuWaingerOp_transferSeq_eq hN hε0 hεN hm_supp hφ_supp hL1 hL_large F x]
      exact (mul_le_mul_of_nonneg_left hle_p (by positivity)).trans_eq (by ring)
    have hlim_le : I * zmodLpNorm Q p (projCanonicalZMod Q N F) ^ p ≤
        M ^ p * (I * zmodLpNorm Q p F ^ p) :=
      le_of_tendsto_of_tendsto
        (tendsto_inv_mul_seqLpNorm_rpow_filtered Q hp (projCanonicalZMod Q N F) hφ_supp hm0 hε0)
        ((tendsto_inv_mul_seqLpNorm_rpow_transferSeq Q hp F φ).const_mul (M ^ p)) h_ev_le
    have hpow_le : zmodLpNorm Q p (projCanonicalZMod Q N F) ^ p ≤ (M * zmodLpNorm Q p F) ^ p :=
      (Real.mul_rpow hM0 (zmodLpNorm_nonneg Q p F)).symm ▸
        le_of_mul_le_mul_left (by linarith) hI_pos
    have hfinal := Real.rpow_le_rpow
      (Real.rpow_nonneg (zmodLpNorm_nonneg Q p (projCanonicalZMod Q N F)) p) hpow_le
      (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (zmodLpNorm_nonneg _ _ _), ← Real.rpow_mul
      (mul_nonneg hM0 (zmodLpNorm_nonneg _ _ _)), mul_one_div_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one] at hfinal
    rw [funext (projCanonicalZModLM_apply Q N F)]; exact hfinal

end

end Papers.arxiv_2609_16426
