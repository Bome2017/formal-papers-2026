module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "Cesaro Means along
   Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points", arXiv:2608.14008v1,
   https://arxiv.org/abs/2608.14008v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2608_14008.CesaroKernel

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Majorant Convergence Criterion for Subsequential Cesàro Means at Lebesgue Points

This module formalizes the abstract majorant criterion for pointwise convergence of subsequential
$(C, \alpha)$ Fourier means at Lebesgue points on $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$ in
standard Lean axioms:

1. Global pointwise bounds for the Dirichlet trigonometric quotient
   $|\sin((n + 1/2) t) / (2 \sin(t/2))| \le n + 1/2$ and the subsequential Cesàro kernel
   $|K_{N,\alpha}(t)| \le a_N + 1/2$, interval integrability of $t \mapsto K_{N,\alpha}(t)
   \varphi_x(t)$, and the near-zero integral estimate on $[0, a_N^{-1}]$.
2. Integration by parts for locally absolutely continuous, nonnegative, nonincreasing majorants
   $M_N$ against the cumulative symmetric-difference integral $\Phi_x(t) = \int_0^t \|\varphi_x(s)\|
   \,ds$ on $[a_N^{-1}, \delta]$, reducing the middle-zone error to
   $\varepsilon \bigl(a_N^{-1} M_N(a_N^{-1}) + \int_{a_N^{-1}}^{\delta_0} M_N(t)\,dt\bigr)$.
3. Decay of the oscillatory tail integrals $c_k = \int_\delta^\pi \sin((a_k + 1/2) t)
   (2 \sin(t/2))^{-1} \varphi_x(t)\,dt \to 0$ via the Riemann–Lebesgue lemma on $\mathbb{R}$,
   combined with $(C, \alpha)$ Toeplitz summability for $0 < \alpha \le 1$ to show
   $\int_\delta^\pi K_{N,\alpha}(t) \varphi_x(t)\,dt \to 0$.
4. Synthesis of the three zone estimates with the kernel error formula to deduce
   $\sigma_{N,\alpha}^a f(x) \to f(x)$ as $N \to \infty$ at every Lebesgue point $x$ of every
   $f \in L^1(\mathbb{T})$.

## Main declarations

* `Papers.«arxiv-2608.14008».abs_dirichlet_quotient_le`,
  `Papers.«arxiv-2608.14008».abs_cesaroSubseqKernel_le`: pointwise bounds on the Dirichlet
  quotient and the subsequential Cesàro kernel $K_{N,\alpha}$.
* `Papers.«arxiv-2608.14008».Integrable.intervalIntegrable_cesaroSubseqKernel_smul_symmDiff`,
  `Papers.«arxiv-2608.14008».norm_integral_small_cesaroSubseqKernel_le`: interval integrability of
  the kernel integrand and the near-zero $[0, a_N^{-1}]$ integral bound.
* `Papers.«arxiv-2608.14008».norm_integral_middle_cesaroSubseqKernel_le`: integration-by-parts
  majorant bound on the intermediate interval $[a_N^{-1}, \delta]$.
* `Papers.«arxiv-2608.14008».tendsto_cesaroSubseq_toeplitz`,
  `Papers.«arxiv-2608.14008».tendsto_integral_tail_cesaroSubseqKernel`: $(C, \alpha)$ Toeplitz
  averaging of null sequences and vanishing of the tail integral on $[\delta, \pi]$.
* `Papers.«arxiv-2608.14008».tendsto_cesaroSubseqMean_of_majorant`: pointwise convergence
  $\sigma_{N,\alpha}^a f(x) \to f(x)$ at Lebesgue points under uniform majorant hypotheses.

## Source correspondence

* Section 2 (Proof of the Main Result, lines 255–362 of `Cesaro_polynomial_subsequences.tex`):
  Lemma `\label{mainlemma}` (`tendsto_cesaroSubseqMean_of_majorant`) under majorant hypotheses
  `\label{l1}` and `\label{l2}`, Lebesgue-point scale choice `\label{phi-small}`, three-zone
  decomposition `\label{1-3}`, near-zero estimate `\label{small-part}`
  (`abs_dirichlet_quotient_le`, `abs_cesaroSubseqKernel_le`,
  `norm_integral_small_cesaroSubseqKernel_le`), middle integration-by-parts estimate
  `\label{middle-part}` (`norm_integral_middle_cesaroSubseqKernel_le`), and Riemann–Lebesgue plus
  Toeplitz tail limit `\label{tail-sum}`–`\label{tail-part}` (`tendsto_cesaroSubseq_toeplitz`,
  `tendsto_integral_tail_cesaroSubseqKernel`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Finset Topology FourierTransform

namespace Papers.arxiv_2608_14008

/-! ### 1. Sequence Growth, Dirichlet Bounds, and Near-Zero Integral Estimate -/

private lemma sum_cesaroNum_Icc_eq (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) = cesaroNum α (N - 1) := by
  rw [← sum_cesaroNum_sub_one α (N - 1), Nat.sub_add_cancel hN]
  refine Finset.sum_nbij (fun k ↦ N - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at heq; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨N - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩

private lemma le_seq_of_strictMonoOn {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k)
    (ha_mono : StrictMonoOn a (Set.Ici 1)) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ a k := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.succ_le_of_lt (ha_pos 1 le_rfl)
    · exact Nat.succ_le_of_lt
        ((ih hn).trans_lt (ha_mono hn (Nat.le_add_right_of_le hn) (Nat.lt_succ_self n)))

private lemma tendsto_seq_atTop_of_strictMonoOn {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k)
    (ha_mono : StrictMonoOn a (Set.Ici 1)) :
    Filter.Tendsto a Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_id
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact le_seq_of_strictMonoOn ha_pos ha_mono hk

private lemma ae_sin_half_ne_zero : ∀ᵐ t : ℝ, Real.sin (t / 2) ≠ 0 := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ Real.sin (t / 2) ≠ 0} ⊆
      Set.range (fun m : ℤ ↦ (m : ℝ) * (2 * Real.pi)) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Classical.not_not, Real.sin_eq_zero_iff] at ht
    obtain ⟨m, hm⟩ := ht
    exact ⟨m, by linarith⟩
  exact ((Set.countable_range _).mono hsub).measure_zero volume

private lemma dirichlet_quotient_eq_of_sin_ne_zero (n : ℕ) {t : ℝ}
    (hsin : Real.sin (t / 2) ≠ 0) :
    ((Real.sin (((n : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)) : ℝ) : ℂ) =
      (2 : ℝ)⁻¹ • AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi)) := by
  have harg1 : Real.pi * t / (2 * Real.pi) = t / 2 := by field_simp [Real.pi_ne_zero]
  have harg2 : (2 * (n : ℝ) + 1) * Real.pi * t / (2 * Real.pi) = ((n : ℝ) + 1 / 2) * t := by
    field_simp [Real.pi_ne_zero]
  have hsin_pi : Real.sin (Real.pi * t / (2 * Real.pi)) ≠ 0 := by rwa [harg1]
  rw [AddCircle.circleDirichletKernel_coe_of_sin_ne_zero n hsin_pi, harg1, harg2,
    Complex.real_smul, Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1; ring

private lemma norm_circleDirichletKernel_le (n : ℕ) (x : AddCircle (2 * Real.pi)) :
    ‖AddCircle.circleDirichletKernel n x‖ ≤ 2 * (n : ℝ) + 1 := by
  rw [AddCircle.circleDirichletKernel_def]
  refine (norm_sum_le _ _).trans ?_
  have hunit : ∀ k ∈ Finset.Icc (-(n : ℤ)) n, ‖fourier k x‖ = (1 : ℝ) := fun k _ ↦ by
    rw [fourier_apply, Circle.norm_coe]
  rw [Finset.sum_congr rfl hunit, Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul,
    mul_one, (by omega : ((n : ℤ) + 1 + n).toNat = 2 * n + 1)]
  push_cast; exact le_rfl

/-- Global pointwise bound $|\sin((n + 1/2) t) / (2 \sin(t / 2))| \le n + 1/2$ for all
$n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem abs_dirichlet_quotient_le (n : ℕ) (t : ℝ) :
    |Real.sin (((n : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))| ≤ (n : ℝ) + 1 / 2 := by
  by_cases hsin : Real.sin (t / 2) = 0
  · rw [hsin, mul_zero, div_zero, abs_zero]; positivity
  · have heq := congrArg norm (dirichlet_quotient_eq_of_sin_ne_zero n hsin)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at heq
    have hbd := mul_le_mul_of_nonneg_left
      (norm_circleDirichletKernel_le n (t : AddCircle (2 * Real.pi)))
      (by positivity : (0 : ℝ) ≤ 2⁻¹)
    linarith

/-- Pointwise bound $|K_{N,\alpha}(t)| \le a_N + 1/2$ for the subsequential Cesàro kernel whenever
$\alpha > 0$, $a$ is nondecreasing on $[1, \infty)$, and $N \ge 1$. -/
theorem abs_cesaroSubseqKernel_le {α : ℝ} (hα_pos : 0 < α)
    {a : ℕ → ℕ} (ha_mono : MonotoneOn a (Set.Ici 1)) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    |cesaroSubseqKernel α a N t| ≤ (a N : ℝ) + 1 / 2 := by
  have hα_gt : -1 < α := neg_one_lt_zero.trans hα_pos
  have hα_sub_gt : -1 < α - 1 := by simpa using sub_lt_sub_right hα_pos 1
  have hA_pos : 0 < cesaroNum α (N - 1) := cesaroNum_pos hα_gt (N - 1)
  have hrew : cesaroSubseqKernel α a N t =
      (cesaroNum α (N - 1))⁻¹ *
        ∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) *
            (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := by
    rw [cesaroSubseqKernel_apply, cesaroSubseqNumer_apply, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _)
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hA_pos)]
  have hsum_le : |∑ k ∈ Finset.Icc 1 N,
        cesaroNum (α - 1) (N - k) *
          (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
      cesaroNum α (N - 1) * ((a N : ℝ) + 1 / 2) := by
    calc
      |∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) *
            (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))|
          ≤ ∑ k ∈ Finset.Icc 1 N,
              |cesaroNum (α - 1) (N - k) *
                (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) * ((a N : ℝ) + 1 / 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hc_nonneg : 0 ≤ cesaroNum (α - 1) (N - k) :=
              cesaroNum_nonneg hα_sub_gt (N - k)
            have hak_le : (a k : ℝ) ≤ (a N : ℝ) := Nat.cast_le.mpr (ha_mono hk.1 hN hk.2)
            rw [abs_mul, abs_of_nonneg hc_nonneg]
            exact mul_le_mul_of_nonneg_left
              ((abs_dirichlet_quotient_le (a k) t).trans (by linarith)) hc_nonneg
      _ = (∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k)) * ((a N : ℝ) + 1 / 2) :=
            (Finset.sum_mul _ _ _).symm
      _ = cesaroNum α (N - 1) * ((a N : ℝ) + 1 / 2) := by rw [sum_cesaroNum_Icc_eq α hN]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hA_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hA_pos.ne' _)

private lemma intervalIntegrable_dirichlet_quotient_smul_symmDiff (n : ℕ)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    (x : AddCircle (2 * Real.pi)) (u v : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (Real.sin (((n : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) • symmDiff f x t)
      MeasureTheory.volume u v := by
  have hcont : Continuous (fun t : ℝ ↦
      ((2 : ℝ)⁻¹ • AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi)))) :=
    ((AddCircle.continuous_circleDirichletKernel n).comp
      (AddCircle.continuous_mk' (2 * Real.pi))).const_smul (2 : ℝ)⁻¹
  have hbase : IntervalIntegrable
      (fun t : ℝ ↦
        ((2 : ℝ)⁻¹ • AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi))) •
          symmDiff f x t) MeasureTheory.volume u v :=
    (Integrable.intervalIntegrable_symmDiff hf x u v).continuousOn_smul hcont.continuousOn
  refine hbase.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_sin_half_ne_zero] with t hsin
  rw [← dirichlet_quotient_eq_of_sin_ne_zero n hsin, smul_eq_mul, Complex.real_smul]

/-- Interval integrability of $t \mapsto K_{N,\alpha}(t) \cdot \varphi_x(t)$ on $[u, v]$ for any
integrable function $f \in L^1(\mathbb{T})$. -/
theorem Integrable.intervalIntegrable_cesaroSubseqKernel_smul_symmDiff
    (α : ℝ) (a : ℕ → ℕ) (N : ℕ) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.Integrable f) (x : AddCircle (2 * Real.pi)) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ cesaroSubseqKernel α a N t • symmDiff f x t)
      MeasureTheory.volume u v := by
  have hsum := IntervalIntegrable.sum (Finset.Icc 1 N) fun k _ ↦
    ((intervalIntegrable_dirichlet_quotient_smul_symmDiff (a k) hf x u v).smul
      (cesaroNum (α - 1) (N - k))).smul (cesaroNum α (N - 1))⁻¹
  refine hsum.congr fun t _ ↦ ?_
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [cesaroSubseqKernel_apply, cesaroSubseqNumer_apply, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Near-zero integral estimate on $[0, a_N^{-1}]$: when $\alpha > 0$, $a$ is nondecreasing on
$[1, \infty)$, $N \ge 1$, $a_N > 0$, and $\Phi_x(a_N^{-1}) \le \varepsilon a_N^{-1}$,
$$\left\|\int_0^{a_N^{-1}} K_{N,\alpha}(t) \cdot \varphi_x(t)\, dt\right\| \le 2 \varepsilon.$$ -/
theorem norm_integral_small_cesaroSubseqKernel_le {α : ℝ} (hα_pos : 0 < α)
    {a : ℕ → ℕ} (ha_mono : MonotoneOn a (Set.Ici 1)) {N : ℕ} (hN : 1 ≤ N) (haN_pos : 0 < a N)
    {ε : ℝ} {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    {x : AddCircle (2 * Real.pi)}
    (hΦ : symmDiffIntegral f x (a N : ℝ)⁻¹ ≤ ε * (a N : ℝ)⁻¹) :
    ‖∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤ 2 * ε := by
  have haN_one : (1 : ℝ) ≤ (a N : ℝ) := Nat.one_le_cast.mpr haN_pos
  have haN_real_pos : (0 : ℝ) < (a N : ℝ) := by linarith
  have hu_pos : (0 : ℝ) < (a N : ℝ)⁻¹ := inv_pos.mpr haN_real_pos
  have hbound_ivl : IntervalIntegrable (fun t ↦ (2 * (a N : ℝ)) * ‖symmDiff f x t‖)
      MeasureTheory.volume 0 (a N : ℝ)⁻¹ :=
    (Integrable.intervalIntegrable_norm_symmDiff hf x 0 (a N : ℝ)⁻¹).const_mul (2 * (a N : ℝ))
  have hpt : ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 (a N : ℝ)⁻¹ →
      ‖cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤ (2 * (a N : ℝ)) * ‖symmDiff f x t‖ := by
    refine Eventually.of_forall fun t _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hK := abs_cesaroSubseqKernel_le hα_pos ha_mono hN t
    exact mul_le_mul_of_nonneg_right (hK.trans (by linarith)) (norm_nonneg _)
  calc
    ‖∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, cesaroSubseqKernel α a N t • symmDiff f x t‖
        ≤ ∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, (2 * (a N : ℝ)) * ‖symmDiff f x t‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hu_pos.le hpt hbound_ivl
    _ = 2 * (a N : ℝ) * symmDiffIntegral f x (a N : ℝ)⁻¹ := by
          rw [intervalIntegral.integral_const_mul, symmDiffIntegral_apply]
    _ ≤ 2 * (a N : ℝ) * (ε * (a N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hΦ (by positivity)
    _ = 2 * ε := by field_simp [haN_real_pos.ne']

/-! ### 2. Integration-by-Parts Estimate on the Intermediate Interval $[u, \delta]$ -/

/-- Integration-by-parts majorant estimate on $[u, \delta] \subseteq (0, \delta_0]$: for a
nonnegative, nonincreasing majorant $M$ that is absolutely continuous on compact subintervals of
$(0, \delta_0]$ and dominates $|K_{N,\alpha}|$ on $[u, \delta_0]$, if $\Phi_x(h) \le \varepsilon h$
for $0 < h \le \delta$ (with $\varepsilon \ge 0$), then
$$\left\|\int_u^\delta K_{N,\alpha}(t) \cdot \varphi_x(t)\, dt\right\|
  \le \varepsilon \left(u M(u) + \int_u^{\delta_0} M(t)\, dt\right).$$ -/
theorem norm_integral_middle_cesaroSubseqKernel_le (α : ℝ) (a : ℕ → ℕ) (N : ℕ)
    {u δ δ₀ ε : ℝ} (hu_pos : 0 < u) (huδ : u ≤ δ) (hδδ₀ : δ ≤ δ₀) (hε : 0 ≤ ε)
    {M : ℝ → ℝ} (hM_nonneg : ∀ t ∈ Set.Ioc 0 δ₀, 0 ≤ M t)
    (hM_anti : AntitoneOn M (Set.Ioc 0 δ₀))
    (hM_ac : ∀ p q, 0 < p → p ≤ q → q ≤ δ₀ → AbsolutelyContinuousOnInterval M p q)
    (hK_le : ∀ t, u ≤ t → t ≤ δ₀ → |cesaroSubseqKernel α a N t| ≤ M t)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    {x : AddCircle (2 * Real.pi)}
    (hΦ : ∀ h, 0 < h → h ≤ δ → symmDiffIntegral f x h ≤ ε * h) :
    ‖∫ t in u..δ, cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤
      ε * (u * M u + ∫ t in u..δ₀, M t) := by
  have hδ_pos : 0 < δ := hu_pos.trans_le huδ
  have hM_ac_uδ : AbsolutelyContinuousOnInterval M u δ := hM_ac u δ hu_pos huδ hδδ₀
  have hnorm_0δ : IntervalIntegrable (fun t ↦ ‖symmDiff f x t‖) MeasureTheory.volume 0 δ :=
    Integrable.intervalIntegrable_norm_symmDiff hf x 0 δ
  have hsub_uIcc : uIcc u δ ⊆ uIcc 0 δ := by
    rw [uIcc_of_le huδ, uIcc_of_le hδ_pos.le]
    exact Icc_subset_Icc hu_pos.le le_rfl
  have hΦ_ac : AbsolutelyContinuousOnInterval (symmDiffIntegral f x) u δ := by
    rw [symmDiffIntegral_def]
    exact (hnorm_0δ.absolutelyContinuousOnInterval_intervalIntegral
      (left_mem_uIcc)).mono hsub_uIcc
  have hM_norm_ivl : IntervalIntegrable (fun t ↦ M t * ‖symmDiff f x t‖)
      MeasureTheory.volume u δ :=
    (Integrable.intervalIntegrable_norm_symmDiff hf x u δ).continuousOn_mul hM_ac_uδ.continuousOn
  have hstep1 : ‖∫ t in u..δ, cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤
      ∫ t in u..δ, M t * ‖symmDiff f x t‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le huδ (Eventually.of_forall fun t ht ↦ ?_)
      hM_norm_ivl
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK_le t ht.1.le (ht.2.trans hδδ₀)) (norm_nonneg _)
  have hstep2 : ∫ t in u..δ, M t * ‖symmDiff f x t‖ =
      ∫ t in u..δ, M t * deriv (symmDiffIntegral f x) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hnorm_0δ.ae_hasDerivAt_integral] with t ht hmem
    have ht_0δ : t ∈ uIcc 0 δ := hsub_uIcc (uIoc_subset_uIcc hmem)
    have hderiv := (ht ht_0δ 0 left_mem_uIcc).deriv
    rw [← symmDiffIntegral_def] at hderiv
    rw [hderiv]
  have hibp_Φ := hM_ac_uδ.integral_mul_deriv_eq_deriv_mul hΦ_ac
  have hderiv_nonpos : ∀ t ∈ Set.Ioo u δ, deriv M t ≤ 0 := fun t ht ↦ by
    rw [← derivWithin_of_mem_nhds (Ioc_mem_nhds (hu_pos.trans ht.1) (ht.2.trans_le hδδ₀))]
    exact hM_anti.derivWithin_nonpos
  have hint_dM_Φ : IntervalIntegrable (fun t ↦ (-deriv M t) * symmDiffIntegral f x t)
      MeasureTheory.volume u δ :=
    hM_ac_uδ.intervalIntegrable_deriv.neg.mul_continuousOn hΦ_ac.continuousOn
  have hint_dM_id : IntervalIntegrable (fun t ↦ ε * ((-deriv M t) * t))
      MeasureTheory.volume u δ :=
    (hM_ac_uδ.intervalIntegrable_deriv.neg.mul_continuousOn continuousOn_id).const_mul ε
  have hint_mono : ∫ t in u..δ, (-deriv M t) * symmDiffIntegral f x t ≤
      ε * ∫ t in u..δ, (-deriv M t) * t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo huδ hint_dM_Φ hint_dM_id fun t ht ↦ ?_
    have hnonneg : 0 ≤ -deriv M t := neg_nonneg.mpr (hderiv_nonpos t ht)
    have hΦ_t : symmDiffIntegral f x t ≤ ε * t := hΦ t (hu_pos.trans ht.1) ht.2.le
    exact (mul_le_mul_of_nonneg_left hΦ_t hnonneg).trans_eq (by ring)
  have hneg_int_Φ : -(∫ t in u..δ, deriv M t * symmDiffIntegral f x t) =
      ∫ t in u..δ, (-deriv M t) * symmDiffIntegral f x t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ (neg_mul _ _).symm
  have hibp_id : u * M u + ∫ t in u..δ, M t =
      δ * M δ + ∫ t in u..δ, (-deriv M t) * t := by
    have hid_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) u δ :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hraw := hM_ac_uδ.integral_mul_deriv_eq_deriv_mul hid_ac
    have h1 : (∫ t in u..δ, M t * deriv (fun s : ℝ ↦ s) t) = ∫ t in u..δ, M t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [deriv_id'', mul_one]
    have h2 : -(∫ t in u..δ, deriv M t * t) = ∫ t in u..δ, (-deriv M t) * t := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ (neg_mul _ _).symm
    linarith
  have hMu_Φu : 0 ≤ M u * symmDiffIntegral f x u := by
    refine mul_nonneg (hM_nonneg u ⟨hu_pos, huδ.trans hδδ₀⟩) ?_
    rw [symmDiffIntegral_apply]
    exact intervalIntegral.integral_nonneg hu_pos.le fun _ _ ↦ norm_nonneg _
  have hMδ_Φδ : M δ * symmDiffIntegral f x δ ≤ ε * (δ * M δ) :=
    (mul_le_mul_of_nonneg_left (hΦ δ hδ_pos le_rfl) (hM_nonneg δ ⟨hδ_pos, hδδ₀⟩)).trans_eq
      (by ring)
  have hint_M_le : ∫ t in u..δ, M t ≤ ∫ t in u..δ₀, M t := by
    have hM_ivl1 : IntervalIntegrable M MeasureTheory.volume u δ :=
      hM_ac_uδ.continuousOn.intervalIntegrable
    have hM_ivl2 : IntervalIntegrable M MeasureTheory.volume δ δ₀ :=
      (hM_ac δ δ₀ hδ_pos hδδ₀ le_rfl).continuousOn.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hM_ivl1 hM_ivl2]
    have htail_nonneg : 0 ≤ ∫ t in δ..δ₀, M t :=
      intervalIntegral.integral_nonneg hδδ₀ fun t ht ↦
        hM_nonneg t ⟨hδ_pos.trans_le ht.1, ht.2⟩
    linarith
  have hmid_uδ : ∫ t in u..δ, M t * deriv (symmDiffIntegral f x) t ≤
      ε * (u * M u + ∫ t in u..δ, M t) := by
    have hmul_id : ε * (δ * M δ) + ε * ∫ t in u..δ, (-deriv M t) * t =
        ε * (u * M u + ∫ t in u..δ, M t) := by
      rw [← mul_add, hibp_id]
    linarith [hibp_Φ, hneg_int_Φ, hint_mono, hmul_id, hMu_Φu, hMδ_Φδ]
  exact (hstep1.trans_eq hstep2).trans
    (hmid_uδ.trans (mul_le_mul_of_nonneg_left (add_le_add_right hint_M_le (u * M u)) hε))

/-! ### 3. Cesàro-Toeplitz Averaging and Oscillatory Tail Integral Limit -/

/-- **$(C, \alpha)$ Toeplitz summability** for $0 < \alpha \le 1$: if a complex sequence $c_k$
converges to $0$ as $k \to \infty$, then its $(C, \alpha)$ weighted averages
$(A_{N-1}^\alpha)^{-1} \sum_{k=1}^N A_{N-k}^{\alpha-1} c_k$ converge to $0$ as $N \to \infty$. -/
theorem tendsto_cesaroSubseq_toeplitz {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {c : ℕ → ℂ} (hc : Filter.Tendsto c Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ (cesaroNum α (N - 1))⁻¹ • ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • c k)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
  let S : ℝ := ∑ k ∈ Finset.Icc 1 K, ‖c k‖
  obtain ⟨c₁, hc₁_pos, _, _, hb⟩ := exists_pos_cesaroNum_bounds (by linarith : -1 < α)
  have hA_atTop : Filter.Tendsto (fun N : ℕ ↦ cesaroNum α (N - 1)) Filter.atTop Filter.atTop := by
    have hrpow : Filter.Tendsto (fun N : ℕ ↦ c₁ * (N : ℝ) ^ α) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc₁_pos
        ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hrpow
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    simpa [hcast] using (hb (N - 1)).1
  have hhead_zero : Filter.Tendsto (fun N : ℕ ↦ (cesaroNum α (N - 1))⁻¹ * S)
      Filter.atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_inv_atTop_zero.comp hA_atTop).mul_const S
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hhead_zero (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun N hN_max ↦ ?_⟩
  have hN₀_le : N₀ ≤ N := (le_max_left N₀ 1).trans hN_max
  have hN : 1 ≤ N := (le_max_right N₀ 1).trans hN_max
  have hA_pos : 0 < cesaroNum α (N - 1) := cesaroNum_pos (by linarith) (N - 1)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA_pos)]
  have hsplit : ∑ k ∈ Finset.Icc 1 N, ‖cesaroNum (α - 1) (N - k) • c k‖ =
      (∑ k ∈ Finset.Icc 1 N with k ≤ K, ‖cesaroNum (α - 1) (N - k) • c k‖) +
        ∑ k ∈ Finset.Icc 1 N with ¬ k ≤ K, ‖cesaroNum (α - 1) (N - k) • c k‖ :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun k ↦ k ≤ K) _).symm
  have hhead_le : (∑ k ∈ Finset.Icc 1 N with k ≤ K, ‖cesaroNum (α - 1) (N - k) • c k‖) ≤ S := by
    calc
      (∑ k ∈ Finset.Icc 1 N with k ≤ K, ‖cesaroNum (α - 1) (N - k) • c k‖)
          ≤ ∑ k ∈ Finset.Icc 1 N with k ≤ K, ‖c k‖ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hc_nonneg : 0 ≤ cesaroNum (α - 1) (N - k) :=
              cesaroNum_nonneg (by linarith) (N - k)
            have hc_le_one : cesaroNum (α - 1) (N - k) ≤ 1 := by
              simpa [cesaroNum_zero] using
                cesaroNum_sub_one_antitone hα_pos hα_le (Nat.zero_le (N - k))
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) hc_le_one
      _ ≤ S := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ norm_nonneg _)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            exact ⟨hk.1.1, hk.2⟩
  have htail_le : (∑ k ∈ Finset.Icc 1 N with ¬ k ≤ K, ‖cesaroNum (α - 1) (N - k) • c k‖) ≤
      cesaroNum α (N - 1) * (ε / 2) := by
    calc
      (∑ k ∈ Finset.Icc 1 N with ¬ k ≤ K, ‖cesaroNum (α - 1) (N - k) • c k‖)
          ≤ ∑ k ∈ Finset.Icc 1 N with ¬ k ≤ K, cesaroNum (α - 1) (N - k) * (ε / 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_filter, not_le] at hk
            have hc_nonneg : 0 ≤ cesaroNum (α - 1) (N - k) :=
              cesaroNum_nonneg (by linarith) (N - k)
            have hck : ‖c k‖ ≤ ε / 2 := by
              simpa [dist_zero_right] using (hK k hk.2.le).le
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
            exact mul_le_mul_of_nonneg_left hck hc_nonneg
      _ ≤ ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) * (ε / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
              mul_nonneg (cesaroNum_nonneg (by linarith) (N - k)) (half_pos hε).le
      _ = cesaroNum α (N - 1) * (ε / 2) := by
            rw [← Finset.sum_mul, sum_cesaroNum_Icc_eq α hN]
  have hhead_lt : (cesaroNum α (N - 1))⁻¹ * S < ε / 2 := by
    have hd := hN₀ N hN₀_le
    have hS_nonneg : 0 ≤ (cesaroNum α (N - 1))⁻¹ * S :=
      mul_nonneg (inv_nonneg.mpr hA_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hS_nonneg] at hd
  calc
    (cesaroNum α (N - 1))⁻¹ * ‖∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • c k‖
        ≤ (cesaroNum α (N - 1))⁻¹ *
            ∑ k ∈ Finset.Icc 1 N, ‖cesaroNum (α - 1) (N - k) • c k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hA_pos.le)
    _ ≤ (cesaroNum α (N - 1))⁻¹ * (S + cesaroNum α (N - 1) * (ε / 2)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (add_le_add hhead_le htail_le) (inv_nonneg.mpr hA_pos.le)
    _ = (cesaroNum α (N - 1))⁻¹ * S + ε / 2 := by
          rw [mul_add, inv_mul_cancel_left₀ hA_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma tendsto_integral_sin_smul_atTop {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) :
    Filter.Tendsto (fun ω : ℝ ↦ ∫ t : ℝ, Real.sin (ω * t) • G t) Filter.atTop (nhds 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact G
  have hw_pos : Filter.Tendsto (fun ω : ℝ ↦ ω / (2 * Real.pi)) Filter.atTop (cocompact ℝ) :=
    (Filter.Tendsto.atTop_div_const Real.two_pi_pos tendsto_id).mono_right atTop_le_cocompact
  have hw_neg : Filter.Tendsto (fun ω : ℝ ↦ -(ω / (2 * Real.pi))) Filter.atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.atTop_div_const Real.two_pi_pos tendsto_id)).mono_right atBot_le_cocompact
  have hcomb : Filter.Tendsto
      (fun ω : ℝ ↦ (Complex.I / 2) *
        ((∫ t : ℝ, 𝐞 (-(t * (ω / (2 * Real.pi)))) • G t) -
          ∫ t : ℝ, 𝐞 (-(t * -(ω / (2 * Real.pi)))) • G t))
      Filter.atTop (nhds 0) := by
    simpa using ((hRL.comp hw_pos).sub (hRL.comp hw_neg)).const_mul (Complex.I / 2)
  refine hcomb.congr fun ω ↦ ?_
  have hint1 : MeasureTheory.Integrable
      (fun t : ℝ ↦ 𝐞 (-(t * (ω / (2 * Real.pi)))) • G t) :=
    ((Real.fourierIntegral_convergent_iff (ω / (2 * Real.pi))).2 hG).congr
      (Eventually.of_forall fun t ↦ by simp [mul_comm])
  have hint2 : MeasureTheory.Integrable
      (fun t : ℝ ↦ 𝐞 (-(t * -(ω / (2 * Real.pi)))) • G t) :=
    ((Real.fourierIntegral_convergent_iff (-(ω / (2 * Real.pi)))).2 hG).congr
      (Eventually.of_forall fun t ↦ by simp [mul_comm])
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Circle.smul_def, Real.fourierChar_apply, Real.fourierChar_apply,
    Complex.real_smul, Complex.ofReal_sin]
  have hsin_def : Complex.sin ((ω * t : ℝ) : ℂ) =
      (Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := rfl
  rw [hsin_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he1 : ((2 * Real.pi * -(t * (ω / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I =
      -((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  have he2 : ((2 * Real.pi * -(t * -(ω / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I =
      ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [he1, he2]
  ring

/-- Vanishing of the oscillatory tail integral on $[\delta, \pi]$: for $0 < \alpha \le 1$, any
sequence $a_k \to \infty$, $\delta \in (0, \pi]$, and $f \in L^1(\mathbb{T})$,
$$\int_\delta^\pi K_{N,\alpha}(t) \cdot \varphi_x(t)\, dt \longrightarrow 0 \qquad (N \to \infty).$$
-/
theorem tendsto_integral_tail_cesaroSubseqKernel {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {a : ℕ → ℕ} (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    (x : AddCircle (2 * Real.pi)) :
    Filter.Tendsto
      (fun N ↦ ∫ t in δ..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t)
      Filter.atTop (nhds 0) := by
  let g : ℝ → ℂ := fun t ↦ (2 * Real.sin (t / 2))⁻¹ • symmDiff f x t
  have hsin_δ : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨half_pos hδ_pos, by linarith [Real.pi_pos]⟩
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (2 * Real.sin (t / 2))⁻¹) (uIcc δ Real.pi) := by
    rw [uIcc_of_le hδ_le]
    refine ContinuousOn.inv₀ ((Real.continuous_sin.comp
      (continuous_id.div_const 2)).continuousOn.const_mul 2) fun t ht ↦ ?_
    have hge : Real.sin (δ / 2) ≤ Real.sin (t / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [ht.2])
        (by linarith [ht.1])
    linarith
  have hg_ivl : IntervalIntegrable g MeasureTheory.volume δ Real.pi :=
    (Integrable.intervalIntegrable_symmDiff hf x δ Real.pi).continuousOn_smul hcont_inv
  let G : ℝ → ℂ := Set.indicator (Set.Ioc δ Real.pi) g
  have hG_int : MeasureTheory.Integrable G :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hg_ivl.1
  let c : ℕ → ℂ := fun k ↦ ∫ t in δ..Real.pi, Real.sin (((a k : ℝ) + 1 / 2) * t) • g t
  have hc_eq : ∀ k : ℕ, c k = ∫ t : ℝ, Real.sin (((a k : ℝ) + 1 / 2) * t) • G t := fun k ↦ by
    dsimp only [c, G]
    rw [intervalIntegral.integral_of_le hδ_le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc δ Real.pi <;> simp [ht]
  have hω_atTop : Filter.Tendsto (fun k : ℕ ↦ (a k : ℝ) + 1 / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.comp ha) tendsto_const_nhds
  have hc_zero : Filter.Tendsto c Filter.atTop (nhds 0) :=
    ((tendsto_integral_sin_smul_atTop hG_int).comp hω_atTop).congr fun k ↦ (hc_eq k).symm
  refine (tendsto_cesaroSubseq_toeplitz hα_pos hα_le hc_zero).congr fun N ↦ ?_
  dsimp only [c, g]
  have hterm_ivl : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun t : ℝ ↦ cesaroNum (α - 1) (N - k) •
          (Real.sin (((a k : ℝ) + 1 / 2) * t) • ((2 * Real.sin (t / 2))⁻¹ • symmDiff f x t)))
        MeasureTheory.volume δ Real.pi := by
    intro k _
    have hcont_sin : Continuous (fun t : ℝ ↦ Real.sin (((a k : ℝ) + 1 / 2) * t)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact ((hg_ivl.continuousOn_smul hcont_sin.continuousOn).smul
      (cesaroNum (α - 1) (N - k))).congr fun _ _ ↦ rfl
  have hpull : ∑ k ∈ Finset.Icc 1 N,
        cesaroNum (α - 1) (N - k) •
          ∫ t in δ..Real.pi,
            Real.sin (((a k : ℝ) + 1 / 2) * t) • ((2 * Real.sin (t / 2))⁻¹ • symmDiff f x t) =
      ∫ t in δ..Real.pi,
        ∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) •
            (Real.sin (((a k : ℝ) + 1 / 2) * t) • ((2 * Real.sin (t / 2))⁻¹ • symmDiff f x t)) := by
    rw [intervalIntegral.integral_finsetSum hterm_ivl]
    exact Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_smul _ _).symm
  rw [hpull, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  rw [smul_smul]
  congr 1
  rw [cesaroSubseqKernel_apply, cesaroSubseqNumer_apply, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Main Majorant Convergence Criterion at Lebesgue Points -/

/-- **Majorant convergence criterion at Lebesgue points**: let $0 < \alpha \le 1$, let
$a = (a_k)_{k \ge 1}$ be a strictly increasing sequence of positive integers, and suppose there
exist $\delta_0 \in (0, \pi]$ and nonnegative, nonincreasing functions $M_N$ on $(0, \delta_0]$
that are absolutely continuous on every compact subinterval $[u, v] \subseteq (0, \delta_0]$,
satisfy $|K_{N,\alpha}(t)| \le M_N(t)$ for $a_N^{-1} \le t \le \delta_0$, and have uniformly
bounded quantities $a_N^{-1} M_N(a_N^{-1}) + \int_{a_N^{-1}}^{\delta_0} M_N(t)\,dt$ over $N \ge 1$.
Then for every $f \in L^1(\mathbb{T})$ and every Lebesgue point $x$ of $f$,
$\sigma_{N,\alpha}^a f(x) \to f(x)$ as $N \to \infty$. -/
theorem tendsto_cesaroSubseqMean_of_majorant {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k) (ha_mono : StrictMonoOn a (Set.Ici 1))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ Real.pi)
    {M : ℕ → ℝ → ℝ}
    (hM_nonneg : ∀ N, 1 ≤ N → ∀ t ∈ Set.Ioc 0 δ₀, 0 ≤ M N t)
    (hM_anti : ∀ N, 1 ≤ N → AntitoneOn (M N) (Set.Ioc 0 δ₀))
    (hM_ac : ∀ N, 1 ≤ N → ∀ u v, 0 < u → u ≤ v → v ≤ δ₀ →
      AbsolutelyContinuousOnInterval (M N) u v)
    (hK_le : ∀ N, 1 ≤ N → ∀ t, (a N : ℝ)⁻¹ ≤ t → t ≤ δ₀ →
      |cesaroSubseqKernel α a N t| ≤ M N t)
    (hM_sup : BddAbove
      ((fun N : ℕ ↦ (a N : ℝ)⁻¹ * M N (a N : ℝ)⁻¹ + ∫ t in (a N : ℝ)⁻¹..δ₀, M N t) ''
        Set.Ici 1))
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    {x : AddCircle (2 * Real.pi)} (hx : IsLebesguePoint f x) :
    Filter.Tendsto (fun N ↦ cesaroSubseqMean α a N f x) Filter.atTop (nhds (f x)) := by
  suffices hsub : Filter.Tendsto
      (fun N ↦ cesaroSubseqMean α a N f x - f x) Filter.atTop (nhds 0) by
    simpa using hsub.add_const (f x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B₀, hB₀⟩ := hM_sup
  let B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
  have hC_pos : 0 < B + 3 := by linarith
  let η : ℝ := Real.pi * ε / (2 * (B + 3))
  have hη_pos : 0 < η := div_pos (mul_pos Real.pi_pos hε) (by positivity)
  have hlittle := (hx.symmDiffIntegral_isLittleO hf).bound hη_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlittle
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlittle
  let δ : ℝ := min δ₀ (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hδ₁_pos)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left δ₀ (δ₁ / 2)
  have hδ_le_pi : δ ≤ Real.pi := hδ_le_δ₀.trans hδ₀_le
  have hΦ_le : ∀ h, 0 < h → h ≤ δ → symmDiffIntegral f x h ≤ η * h := by
    intro h hh_pos hh_le
    have hh_lt_δ₁ : dist h 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      linarith [min_le_right δ₀ (δ₁ / 2)]
    have hbd := hδ₁ hh_lt_δ₁ hh_pos
    have hΦ_nonneg : 0 ≤ symmDiffIntegral f x h := by
      rw [symmDiffIntegral_apply]
      exact intervalIntegral.integral_nonneg hh_pos.le fun _ _ ↦ norm_nonneg _
    rwa [Real.norm_of_nonneg hΦ_nonneg, id_eq, Real.norm_of_nonneg hh_pos.le] at hbd
  have ha_atTop : Filter.Tendsto a Filter.atTop Filter.atTop :=
    tendsto_seq_atTop_of_strictMonoOn ha_pos ha_mono
  have hinv_zero : Filter.Tendsto (fun N : ℕ ↦ (a N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ha_atTop)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinv_zero δ hδ_pos
  have htail := tendsto_integral_tail_cesaroSubseqKernel hα_pos hα_le ha_atTop hδ_pos hδ_le_pi hf x
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail (Real.pi * ε / 2)
    (half_pos (mul_pos Real.pi_pos hε))
  refine ⟨max (max N₁ N₂) 1, fun N hN_max ↦ ?_⟩
  have hN₁_le : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hN_max
  have hN₂_le : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hN_max
  have hN : 1 ≤ N := (le_max_right _ 1).trans hN_max
  have haN_pos : 0 < a N := ha_pos N hN
  have hu_pos : 0 < (a N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr haN_pos)
  have hu_lt_δ : (a N : ℝ)⁻¹ < δ := by
    have hd := hN₁ N hN₁_le
    rwa [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hd
  have hsplit_int : ∫ t in (0 : ℝ)..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t =
      ((∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, cesaroSubseqKernel α a N t • symmDiff f x t) +
        ∫ t in (a N : ℝ)⁻¹..δ, cesaroSubseqKernel α a N t • symmDiff f x t) +
        ∫ t in δ..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t := by
    have hivl := Integrable.intervalIntegrable_cesaroSubseqKernel_smul_symmDiff α a N hf x
    rw [intervalIntegral.integral_add_adjacent_intervals (hivl 0 (a N : ℝ)⁻¹)
      (hivl (a N : ℝ)⁻¹ δ),
      intervalIntegral.integral_add_adjacent_intervals (hivl 0 δ) (hivl δ Real.pi)]
  have hsmall_le : ‖∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤
      2 * η :=
    norm_integral_small_cesaroSubseqKernel_le hα_pos ha_mono.monotoneOn hN haN_pos hf
      (hΦ_le (a N : ℝ)⁻¹ hu_pos hu_lt_δ.le)
  have hB_N : (a N : ℝ)⁻¹ * M N (a N : ℝ)⁻¹ + ∫ t in (a N : ℝ)⁻¹..δ₀, M N t ≤ B :=
    (hB₀ ⟨N, hN, rfl⟩).trans (le_max_left B₀ 0)
  have hmid_le : ‖∫ t in (a N : ℝ)⁻¹..δ, cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤
      η * B :=
    (norm_integral_middle_cesaroSubseqKernel_le α a N hu_pos hu_lt_δ.le hδ_le_δ₀ hη_pos.le
      (hM_nonneg N hN) (hM_anti N hN) (hM_ac N hN) (hK_le N hN) hf hΦ_le).trans
      (mul_le_mul_of_nonneg_left hB_N hη_pos.le)
  have htail_lt : ‖∫ t in δ..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t‖ <
      Real.pi * ε / 2 := by
    simpa [dist_zero_right] using hN₂ N hN₂_le
  have htot_lt : ‖∫ t in (0 : ℝ)..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t‖ <
      Real.pi * ε := by
    rw [hsplit_int]
    have htri : ‖((∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, cesaroSubseqKernel α a N t • symmDiff f x t) +
          ∫ t in (a N : ℝ)⁻¹..δ, cesaroSubseqKernel α a N t • symmDiff f x t) +
          ∫ t in δ..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t‖ ≤
        (‖∫ t in (0 : ℝ)..(a N : ℝ)⁻¹, cesaroSubseqKernel α a N t • symmDiff f x t‖ +
          ‖∫ t in (a N : ℝ)⁻¹..δ, cesaroSubseqKernel α a N t • symmDiff f x t‖) +
          ‖∫ t in δ..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hη_calc : 2 * η + η * B < Real.pi * ε / 2 := by
      have hrew : 2 * η + η * B = Real.pi * ε / 2 * ((B + 2) / (B + 3)) := by
        dsimp only [η]
        field_simp [hC_pos.ne']
        ring
      have hfrac : (B + 2) / (B + 3) < 1 := (div_lt_one hC_pos).mpr (by linarith)
      rw [hrew]
      exact mul_lt_of_lt_one_right (half_pos (mul_pos Real.pi_pos hε)) hfrac
    linarith
  rw [dist_zero_right, cesaroSubseqMean_sub_eq_integral_kernel (by linarith) a hN hf x,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  exact (inv_mul_lt_iff₀ Real.pi_pos).mpr htot_lt

end Papers.arxiv_2608_14008
