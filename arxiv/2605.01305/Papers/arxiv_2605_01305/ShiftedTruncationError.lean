module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01305.ComplementaryKernels

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted-Level Temporal Truncation Error Estimates

Formalization of the shifted-level temporal truncation error
$\mathcal{R}^k[v] = v(t_{k-\theta}) - v^{k-\theta}$, its exact Peano integral representation on
weakly singular functions $v \in C([0, T]) \cap C^2((0, T])$, single-step error estimates, and
global complementary-kernel convolution bounds on nonuniform and graded temporal meshes from
Section 2.2.3 of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs:
Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform Meshes*
(`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».shiftedTruncError`, `shiftedTruncError_eq_sub_shiftedGridValue`,
  `shiftedTruncError_def`, `shiftedTruncError_congr`, `shiftedTruncError_affine`.
* `Papers.«arxiv-2605.01305».shiftedTruncError_eq_integral`: exact Peano integral representation
  valid on all subintervals $[t_{i-1}, t_i]$, including $i = 1$ with weak singularity at $t = 0$.
* `Papers.«arxiv-2605.01305».abs_shiftedTruncError_first_le`,
  `Papers.«arxiv-2605.01305».abs_shiftedTruncError_first_le_rpow`, and
  `Papers.«arxiv-2605.01305».abs_shiftedTruncError_step_le`: single-step truncation error bounds.
* `Papers.«arxiv-2605.01305».theorem25_M1` and
  `Papers.«arxiv-2605.01305».theorem25_M1_factored`: global complementary-kernel convolution error
  bounds under step-ratio condition **M1** with explicit prefactor.
* `Papers.«arxiv-2605.01305».firstStep_le_of_M2`,
  `Papers.«arxiv-2605.01305».timeLevel_pred_rpow_mul_localStep_sq_le_of_M2`,
  `Papers.«arxiv-2605.01305».theorem25_M2`, and
  `Papers.«arxiv-2605.01305».theorem25_optimal_grading`: graded-mesh convergence bounds of order
  $\tau^{\min(\gamma\upsilon, 2)}$ under **M1** + **M2**, attaining second-order convergence
  $O(\tau^2)$ for $\gamma \ge 2 / \upsilon$.
* `Papers.«arxiv-2605.01305».benchmarkGradedGrid_shiftedTruncError`: concrete non-vacuity witness
  for the weakly singular function $v(t) = t^{1/2}$ on `benchmarkGradedGrid`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3, Theorem 2.5
  (`\label{err_thm2}`, lines 569–585).

## Formalization notes

The printed statement of Theorem 2.5 (`\label{err_thm2}`, `arXiv:2605.01305`) omits the step-ratio
hypothesis **M1** required to ensure positivity and boundedness of the complementary kernels
$\mathsf{C}^{(k-i,k)}$, omits continuity of $v$ at $t = 0$, and omits the explicit prefactor
depending on $\alpha$ and $T$ (counterexamples are proved in
`Papers/arxiv-2605.01305/Errata.lean`). The theorems in this file state and prove the sharp
repaired estimates under **M1** (and **M1** + **M2**) with explicit constants.
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1. Shifted-Level Temporal Truncation Error -/

section ShiftedTruncError

/-- Local temporal truncation error $\mathcal{R}^k[v] = v(t_{k-\theta}) - v^{k-\theta}$ at the
shifted time level $t_{k-\theta}$ with offset parameter $\theta = \alpha / 2$. -/
noncomputable def shiftedTruncError {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
    shiftedGridValue (fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0) (offsetParam α) k

/-- Definitional form of `shiftedTruncError` in terms of `shiftedGridValue`. -/
theorem shiftedTruncError_eq_sub_shiftedGridValue {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    shiftedTruncError G α v k hk1 hkK =
      v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
        shiftedGridValue (fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0)
          (offsetParam α) k :=
  rfl

/-- Explicit unfolding of `shiftedTruncError` at grid levels $t_{k-1}$, $t_{k-\theta}$, and $t_k$.
-/
theorem shiftedTruncError_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α : ℝ) (v : ℝ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    shiftedTruncError G α v k hk1 hkK =
      v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
        (offsetParam α * v (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) +
          (1 - offsetParam α) * v (G.timeLevel k hkK)) := by
  have hk1_le : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  simp only [shiftedTruncError, shiftedGridValue_def, hk1_le, hkK, ↓reduceDIte]

/-- Proof-irrelevance and index congruence for `shiftedTruncError`. -/
theorem shiftedTruncError_congr {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (α : ℝ)
    (v : ℝ → ℝ) {k k' : ℕ} (hk : k = k') (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hk1' : 1 ≤ k') (hkK' : k' ≤ K) :
    shiftedTruncError G α v k hk1 hkK = shiftedTruncError G α v k' hk1' hkK' := by
  subst hk; rfl

/-- Exact vanishing of the shifted truncation error on every affine function $t \mapsto A t + B$. -/
theorem shiftedTruncError_affine {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (α A B : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    shiftedTruncError G α (fun t ↦ A * t + B) k hk1 hkK = 0 := by
  rw [shiftedTruncError_def, G.shiftedTimeLevel_def]; ring

end ShiftedTruncError

/-! ### 2. Exact Peano Integral Representation -/

section PeanoRepresentation

private lemma not_tendsto_sub_mul_deriv_pos {a c L : ℝ} (hac : a < c) (hL : 0 < L)
    {v v' : ℝ → ℝ}
    (hv_lim : Tendsto v (𝓝[>] a) (𝓝 (v a)))
    (hv_deriv : ∀ s ∈ Ioc a c, HasDerivAt v (v' s) s)
    (hlim : Tendsto (fun s ↦ (s - a) * v' s) (𝓝[>] a) (𝓝 L)) : False := by
  have hev := ((hlim.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))).and
    (hv_lim.eventually (Ioi_mem_nhds (by linarith : v a - 1 < v a)))).and (Ioo_mem_nhdsGT hac)
  obtain ⟨b₀, hb₀, hδ⟩ := (nhdsGT_basis_of_exists_gt ⟨c, hac⟩).eventually_iff.mp hev
  let d : ℝ := (a + min b₀ c) / 2
  have hmin : a < min b₀ c := lt_min hb₀ hac
  have hda : 0 < d - a := by simp only [d]; linarith
  have hd_lt_b₀ : d < b₀ := by simp only [d]; linarith [min_le_left b₀ c]
  have hd_lt_c : d < c := by simp only [d]; linarith [min_le_right b₀ c]
  have hmem_δ : ∀ s ∈ Ioc a d, L / 2 < (s - a) * v' s ∧ v a - 1 < v s :=
    fun s hs ↦ (hδ ⟨hs.1, hs.2.trans_lt hd_lt_b₀⟩).1
  let ψ : ℝ → ℝ := fun s ↦ v s - (L / 2) * Real.log (s - a)
  have hψ_deriv : ∀ s ∈ Ioc a d, HasDerivAt ψ (v' s - (L / 2) * (s - a)⁻¹) s := by
    intro s hs
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - a)) (s - a)⁻¹ s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log (sub_pos.mpr hs.1).ne').comp s ((hasDerivAt_id s).sub_const a)
    exact (hv_deriv s ⟨hs.1, hs.2.trans hd_lt_c.le⟩).sub (hlog.const_mul (L / 2))
  have hψ_mono : MonotoneOn ψ (Ioc a d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc a d)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Ioc a d := interior_subset hs
    rw [(hψ_deriv s hs').deriv]
    have hdiv : (L / 2) * (s - a)⁻¹ < v' s := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (sub_pos.mpr hs'.1), mul_comm]
      exact (hmem_δ s hs').1
    linarith
  let M : ℝ := |v d - v a| + 2
  have hM_pos : 0 < M := by positivity
  let s₀ : ℝ := a + (d - a) * Real.exp (-2 * M / L)
  have hexp_pos : 0 < Real.exp (-2 * M / L) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 * M / L) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hL)
  have hs₀_mem : s₀ ∈ Ioc a d := by
    refine ⟨by simp only [s₀]; linarith [mul_pos hda hexp_pos], ?_⟩
    have : (d - a) * Real.exp (-2 * M / L) < d - a := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hexp_lt hda
    simp only [s₀]; linarith
  have hψ_le : ψ s₀ ≤ ψ d := hψ_mono hs₀_mem ⟨by linarith, le_rfl⟩ hs₀_mem.2
  have hlog_eq : Real.log (s₀ - a) = Real.log (d - a) + (-2 * M / L) := by
    have hsub : s₀ - a = (d - a) * Real.exp (-2 * M / L) := by simp only [s₀]; ring
    rw [hsub, Real.log_mul hda.ne' hexp_pos.ne', Real.log_exp]
  have hmul_cancel : (L / 2) * (-2 * M / L) = -M := by field_simp [hL.ne']
  have hv_ub : v s₀ ≤ v d - M := by
    simp only [ψ] at hψ_le; rw [hlog_eq, mul_add, hmul_cancel] at hψ_le; linarith
  linarith [(hmem_δ s₀ hs₀_mem).2, le_abs_self (v d - v a)]

private lemma integral_sub_left_mul_secondDeriv {a c : ℝ} (hac : a < c)
    {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc a c))
    (hv_deriv : ∀ s ∈ Ioc a c, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc a c, HasDerivAt v' (v'' s) s)
    (hint : IntervalIntegrable (fun s ↦ (s - a) * v'' s) volume a c) :
    ∫ s in a..c, (s - a) * v'' s = (c - a) * v' c - v c + v a := by
  let F : ℝ → ℝ := fun s ↦ (s - a) * v' s - v s
  have hF_deriv : ∀ s ∈ Ioc a c, HasDerivAt F ((s - a) * v'' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 s := by simpa using (hasDerivAt_id s).sub_const a
    convert (h1.mul (hv'_deriv s hs)).sub (hv_deriv s hs) using 1; ring
  have h_eq_on : ∀ ε ∈ Ioc a c,
      (ε - a) * v' ε = (F c - ∫ s in a..c, (s - a) * v'' s) + v ε +
        ∫ s in a..ε, (s - a) * v'' s := by
    intro ε hε
    have hint_aε : IntervalIntegrable (fun s ↦ (s - a) * v'' s) volume a ε :=
      hint.mono_set (by
        rw [uIcc_of_le hε.1.le, uIcc_of_le hac.le]
        exact Icc_subset_Icc le_rfl hε.2)
    have hint_εc : IntervalIntegrable (fun s ↦ (s - a) * v'' s) volume ε c :=
      hint.mono_set (by
        rw [uIcc_of_le hε.2, uIcc_of_le hac.le]
        exact Icc_subset_Icc hε.1.le le_rfl)
    have hftc : ∫ s in ε..c, (s - a) * v'' s = F c - F ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by rw [uIcc_of_le hε.2] at hs; exact hF_deriv s ⟨hε.1.trans_le hs.1, hs.2⟩)
        hint_εc
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_aε hint_εc
    simp only [F] at hftc ⊢; linarith
  have hnhds_le : 𝓝[>] a ≤ 𝓝[Icc a c] a :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hac) Ioo_subset_Icc_self)
  have hv_lim : Tendsto v (𝓝[>] a) (𝓝 (v a)) :=
    (hv_cont a ⟨le_rfl, hac.le⟩).mono_left hnhds_le
  have hprim_cont : ContinuousOn (fun ε ↦ ∫ s in a..ε, (s - a) * v'' s) (Icc a c) := by
    simpa [uIcc_of_le hac.le] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hprim_lim : Tendsto (fun ε ↦ ∫ s in a..ε, (s - a) * v'' s) (𝓝[>] a) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using
      (hprim_cont a ⟨le_rfl, hac.le⟩).mono_left hnhds_le
  let L : ℝ := (F c - ∫ s in a..c, (s - a) * v'' s) + v a
  have hlim_rhs : Tendsto
      (fun ε ↦ (F c - ∫ s in a..c, (s - a) * v'' s) + v ε + ∫ s in a..ε, (s - a) * v'' s)
      (𝓝[>] a) (𝓝 L) := by
    simpa only [L, add_zero] using ((tendsto_const_nhds.add hv_lim).add hprim_lim)
  have hlim : Tendsto (fun ε ↦ (ε - a) * v' ε) (𝓝[>] a) (𝓝 L) :=
    hlim_rhs.congr' (Filter.mem_of_superset (Ioc_mem_nhdsGT hac) fun ε hε ↦ (h_eq_on ε hε).symm)
  have hL0 : L = 0 := by
    rcases lt_trichotomy L 0 with hL_neg | hL_eq | hL_pos
    · exact False.elim (not_tendsto_sub_mul_deriv_pos hac (neg_pos.mpr hL_neg)
        hv_lim.neg (fun s hs ↦ (hv_deriv s hs).neg) (by simpa only [mul_neg] using hlim.neg))
    · exact hL_eq
    · exact False.elim (not_tendsto_sub_mul_deriv_pos hac hL_pos hv_lim hv_deriv hlim)
  simp only [L, F] at hL0; linarith

private lemma integral_right_sub_mul_secondDeriv {c b : ℝ} (hcb : c ≤ b)
    {v v' v'' : ℝ → ℝ}
    (hv_deriv : ∀ s ∈ Icc c b, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Icc c b, HasDerivAt v' (v'' s) s)
    (hint : IntervalIntegrable (fun s ↦ (b - s) * v'' s) volume c b) :
    ∫ s in c..b, (b - s) * v'' s = v b - v c - (b - c) * v' c := by
  let H : ℝ → ℝ := fun s ↦ v s + (b - s) * v' s
  have hH_deriv : ∀ s ∈ uIcc c b, HasDerivAt H ((b - s) * v'' s) s := fun s hs ↦ by
    rw [uIcc_of_le hcb] at hs
    have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub b
    convert (hv_deriv s hs).add (h1.mul (hv'_deriv s hs)) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint
  simp only [H, sub_self, zero_mul, add_zero] at hftc; linarith

/-- Exact Peano integral representation of the shifted-level temporal truncation error on any
subinterval $[t_{i-1}, t_i]$ ($1 \le i \le K$) for $0 < \alpha < 1$, requiring only continuity of
$v$ at the left endpoint $t_{i-1}$ and integrability of the weighted second derivative. -/
theorem shiftedTruncError_eq_integral {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v v' v'' : ℝ → ℝ} (i : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ K)
    (hv_cont : ContinuousOn v
      (Icc (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)) (G.timeLevel i hiK)))
    (hv_deriv : ∀ s ∈ Ioc (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)) (G.timeLevel i hiK),
      HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)) (G.timeLevel i hiK),
      HasDerivAt v' (v'' s) s)
    (hintL : IntervalIntegrable
      (fun s ↦ (s - G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)) * v'' s) volume
      (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK))
      (G.shiftedTimeLevel (offsetParam α) i hi1 hiK))
    (hintR : IntervalIntegrable (fun s ↦ (G.timeLevel i hiK - s) * v'' s) volume
      (G.shiftedTimeLevel (offsetParam α) i hi1 hiK) (G.timeLevel i hiK)) :
    shiftedTruncError G α v i hi1 hiK =
      -(offsetParam α *
          (∫ s in (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK))..
            (G.shiftedTimeLevel (offsetParam α) i hi1 hiK),
            (s - G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)) * v'' s) +
        (1 - offsetParam α) *
          (∫ s in (G.shiftedTimeLevel (offsetParam α) i hi1 hiK)..(G.timeLevel i hiK),
            (G.timeLevel i hiK - s) * v'' s)) := by
  rw [shiftedTruncError_def]
  set θ := offsetParam α
  set a := G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)
  set c := G.shiftedTimeLevel θ i hi1 hiK
  set b := G.timeLevel i hiK
  have hac : a < c := G.timeLevel_pred_lt_shiftedTimeLevel θ i hi1 hiK (offsetParam_lt_one hα1)
  have hcb : c < b := G.shiftedTimeLevel_lt_timeLevel θ i hi1 hiK (offsetParam_pos hα0)
  have hL := integral_sub_left_mul_secondDeriv hac
    (hv_cont.mono (Icc_subset_Icc le_rfl hcb.le))
    (fun s hs ↦ hv_deriv s ⟨hs.1, hs.2.trans hcb.le⟩)
    (fun s hs ↦ hv'_deriv s ⟨hs.1, hs.2.trans hcb.le⟩) hintL
  have hR := integral_right_sub_mul_secondDeriv hcb.le
    (fun s hs ↦ hv_deriv s ⟨hac.trans_le hs.1, hs.2⟩)
    (fun s hs ↦ hv'_deriv s ⟨hac.trans_le hs.1, hs.2⟩) hintR
  have hca : c - a = (1 - θ) * G.localStep i hi1 hiK := G.shiftedTimeLevel_sub_eq θ i hi1 hiK
  have hbc : b - c = θ * G.localStep i hi1 hiK := G.sub_shiftedTimeLevel_eq θ i hi1 hiK
  rw [hL, hR, hca, hbc]; ring

end PeanoRepresentation

/-! ### 3. Single-Step Truncation Error Bounds -/

section SingleStepBounds

private lemma mul_rpow_sub_two {s υ : ℝ} (hs : 0 < s) :
    s * s ^ (υ - 2) = s ^ (υ - 1) := by
  rw [mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; ring

private lemma intervalIntegrable_firstStep_weight_mul {T b υ Cv : ℝ}
    (hb0 : 0 ≤ b) (hbT : b ≤ T) (hυ0 : 0 < υ)
    {v'' : ℝ → ℝ}
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    IntervalIntegrable (fun s ↦ s * v'' s) volume 0 b ∧
      IntervalIntegrable (fun s ↦ Cv * (s + s ^ (υ - 1))) volume 0 b := by
  have hint_dom : IntervalIntegrable (fun s : ℝ ↦ Cv * (s + s ^ (υ - 1))) volume 0 b :=
    ((continuous_id.intervalIntegrable 0 b).add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul Cv
  refine ⟨?_, hint_dom⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0] at hint_dom ⊢
  have hmeas : AEStronglyMeasurable (fun s ↦ s * v'' s) (volume.restrict (Ioc 0 b)) :=
    (continuousOn_id.mul (hv''_cont.mono (Ioc_subset_Ioc_right hbT))).aestronglyMeasurable
      measurableSet_Ioc
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
  calc s * |v'' s| ≤ s * (Cv * (1 + s ^ (υ - 2))) :=
        mul_le_mul_of_nonneg_left (hv''_bd s ⟨hs.1, hs.2.trans hbT⟩) hs.1.le
    _ = Cv * (s + s * s ^ (υ - 2)) := by ring
    _ = Cv * (s + s ^ (υ - 1)) := by rw [mul_rpow_sub_two hs.1]

private lemma integral_add_rpow_firstStep {τ₁ υ : ℝ} (hυ0 : 0 < υ) :
    ∫ s in (0 : ℝ)..τ₁, (s + s ^ (υ - 1)) = τ₁ ^ 2 / 2 + τ₁ ^ υ / υ := by
  have hint_id : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 τ₁ :=
    continuous_id.intervalIntegrable 0 τ₁
  rw [intervalIntegral.integral_add hint_id
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
    integral_id, integral_rpow (Or.inl (by linarith : -1 < υ - 1))]
  have hexp : υ - 1 + 1 = υ := by ring
  rw [hexp, Real.zero_rpow hυ0.ne']; ring

/-- First-step shifted truncation error bound: for $0 < \alpha < 1$, $\upsilon > 0$,
$C_v > 0$, and $v \in C([0, T]) \cap C^2((0, T])$ with $|v''(s)| \le C_v (1 + s^{\upsilon - 2})$,
$|\mathcal{R}^1[v]| \le C_v (\tau_1^2 / 2 + \tau_1^\upsilon / \upsilon)$. -/
theorem abs_shiftedTruncError_first_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hCv : 0 < Cv)
    (h1K : 1 ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    |shiftedTruncError G α v 1 le_rfl h1K| ≤
      Cv * ((G.localStep 1 le_rfl h1K) ^ 2 / 2 + (G.localStep 1 le_rfl h1K) ^ υ / υ) := by
  set θ := offsetParam α
  set c := G.shiftedTimeLevel θ 1 le_rfl h1K
  set τ₁ := G.localStep 1 le_rfl h1K
  have hθ_pos : 0 < θ := offsetParam_pos hα0
  have hθ_half : θ < 1 / 2 := offsetParam_lt_half hα1
  have h1θ_pos : 0 < 1 - θ := one_sub_offsetParam_pos hα1
  have ht0 : G.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans h1K) = 0 :=
    (G.timeLevel_congr (Nat.sub_self 1) _ (Nat.zero_le K)).trans G.timeLevel_zero
  have ht1 : G.timeLevel 1 h1K = τ₁ := by
    simp only [τ₁, G.localStep_def, ht0, sub_zero]
  have hτ₁_pos : 0 < τ₁ := G.localStep_pos 1 le_rfl h1K
  have hτ₁_le_T : τ₁ ≤ T := G.localStep_le_T 1 le_rfl h1K
  have hc_pos : 0 < c := G.shiftedTimeLevel_pos θ 1 le_rfl h1K (offsetParam_lt_one hα1)
  have hc_lt : c < τ₁ := by
    simpa only [ht1] using G.shiftedTimeLevel_lt_timeLevel θ 1 le_rfl h1K hθ_pos
  have hc_eq : c = (1 - θ) * τ₁ := by
    simpa only [ht0, sub_zero] using G.shiftedTimeLevel_sub_eq θ 1 le_rfl h1K
  have hL_pair := intervalIntegrable_firstStep_weight_mul hc_pos.le (hc_lt.le.trans hτ₁_le_T)
    hυ0 hv''_cont hv''_bd
  have hv''_cτ : ContinuousOn v'' (Icc c τ₁) :=
    hv''_cont.mono fun s hs ↦ ⟨hc_pos.trans_le hs.1, hs.2.trans hτ₁_le_T⟩
  have hR_int : IntervalIntegrable (fun s ↦ (τ₁ - s) * v'' s) volume c τ₁ :=
    ((continuousOn_const.sub continuousOn_id).mul hv''_cτ).intervalIntegrable_of_Icc hc_lt.le
  have hpeano := shiftedTruncError_eq_integral G hα0 hα1 1 le_rfl h1K
    (hv_cont.mono (by rw [ht0, ht1]; exact Icc_subset_Icc le_rfl hτ₁_le_T))
    (fun s hs ↦ hv_deriv s (by rw [ht0, ht1] at hs; exact ⟨hs.1, hs.2.trans hτ₁_le_T⟩))
    (fun s hs ↦ hv'_deriv s (by rw [ht0, ht1] at hs; exact ⟨hs.1, hs.2.trans hτ₁_le_T⟩))
    (by simpa only [ht0, sub_zero] using hL_pair.1)
    (by simpa only [ht1] using hR_int)
  simp only [ht0, sub_zero, ht1] at hpeano
  have hdom_cτ : IntervalIntegrable (fun s ↦ Cv * (s + s ^ (υ - 1))) volume c τ₁ :=
    ((continuousOn_id.add (continuousOn_id.rpow_const fun s (hs : s ∈ Icc c τ₁) ↦
      Or.inl (hc_pos.trans_le hs.1).ne')).const_mul Cv).intervalIntegrable_of_Icc hc_lt.le
  have hbound_L : |∫ s in (0 : ℝ)..c, s * v'' s| ≤ ∫ s in (0 : ℝ)..c, Cv * (s + s ^ (υ - 1)) := by
    have hnorm : ‖∫ s in (0 : ℝ)..c, s * v'' s‖ ≤ ∫ s in (0 : ℝ)..c, Cv * (s + s ^ (υ - 1)) :=
      intervalIntegral.norm_integral_le_of_norm_le hc_pos.le
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
          calc s * |v'' s| ≤ s * (Cv * (1 + s ^ (υ - 2))) :=
                mul_le_mul_of_nonneg_left
                  (hv''_bd s ⟨hs.1, hs.2.trans (hc_lt.le.trans hτ₁_le_T)⟩) hs.1.le
            _ = Cv * (s + s * s ^ (υ - 2)) := by ring
            _ = Cv * (s + s ^ (υ - 1)) := by rw [mul_rpow_sub_two hs.1])
        hL_pair.2
    simpa only [Real.norm_eq_abs] using hnorm
  have hbound_R : |∫ s in c..τ₁, (τ₁ - s) * v'' s| ≤ ∫ s in c..τ₁, Cv * (s + s ^ (υ - 1)) := by
    have hnorm : ‖∫ s in c..τ₁, (τ₁ - s) * v'' s‖ ≤ ∫ s in c..τ₁, Cv * (s + s ^ (υ - 1)) :=
      intervalIntegral.norm_integral_le_of_norm_le hc_lt.le
        (Filter.Eventually.of_forall fun s hs ↦ by
          have hs_pos : 0 < s := hc_pos.trans hs.1
          have hsub_le_s : τ₁ - s ≤ s := by nlinarith [hs.1, hc_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          calc (τ₁ - s) * |v'' s| ≤ s * (Cv * (1 + s ^ (υ - 2))) :=
                mul_le_mul hsub_le_s (hv''_bd s ⟨hs_pos, hs.2.trans hτ₁_le_T⟩)
                  (abs_nonneg _) hs_pos.le
            _ = Cv * (s + s * s ^ (υ - 2)) := by ring
            _ = Cv * (s + s ^ (υ - 1)) := by rw [mul_rpow_sub_two hs_pos])
        hdom_cτ
    simpa only [Real.norm_eq_abs] using hnorm
  have hL_nonneg : 0 ≤ ∫ s in (0 : ℝ)..c, Cv * (s + s ^ (υ - 1)) :=
    intervalIntegral.integral_nonneg hc_pos.le fun s hs ↦
      mul_nonneg hCv.le (add_nonneg hs.1 (Real.rpow_nonneg hs.1 _))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hL_pair.2 hdom_cτ
  rw [hpeano, abs_neg]
  calc |θ * (∫ s in (0 : ℝ)..c, s * v'' s) + (1 - θ) * (∫ s in c..τ₁, (τ₁ - s) * v'' s)|
      ≤ |θ * (∫ s in (0 : ℝ)..c, s * v'' s)| + |(1 - θ) * (∫ s in c..τ₁, (τ₁ - s) * v'' s)| :=
        abs_add_le _ _
    _ = θ * |∫ s in (0 : ℝ)..c, s * v'' s| + (1 - θ) * |∫ s in c..τ₁, (τ₁ - s) * v'' s| := by
        rw [abs_mul, abs_mul, abs_of_pos hθ_pos, abs_of_pos h1θ_pos]
    _ ≤ θ * (∫ s in (0 : ℝ)..c, Cv * (s + s ^ (υ - 1))) +
          (1 - θ) * (∫ s in c..τ₁, Cv * (s + s ^ (υ - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hbound_L hθ_pos.le)
          (mul_le_mul_of_nonneg_left hbound_R h1θ_pos.le)
    _ ≤ (1 - θ) * (∫ s in (0 : ℝ)..c, Cv * (s + s ^ (υ - 1))) +
          (1 - θ) * (∫ s in c..τ₁, Cv * (s + s ^ (υ - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith : θ ≤ 1 - θ) hL_nonneg) le_rfl
    _ = (1 - θ) * ∫ s in (0 : ℝ)..τ₁, Cv * (s + s ^ (υ - 1)) := by rw [← mul_add, hadd]
    _ = (1 - θ) * (Cv * (τ₁ ^ 2 / 2 + τ₁ ^ υ / υ)) := by
        rw [intervalIntegral.integral_const_mul, integral_add_rpow_firstStep hυ0]
    _ ≤ 1 * (Cv * (τ₁ ^ 2 / 2 + τ₁ ^ υ / υ)) :=
        mul_le_mul_of_nonneg_right (by linarith : 1 - θ ≤ 1)
          (mul_nonneg hCv.le (add_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hτ₁_pos.le _)
            hυ0.le)))
    _ = Cv * (τ₁ ^ 2 / 2 + τ₁ ^ υ / υ) := one_mul _

/-- Power-factored first-step shifted truncation error bound:
$|\mathcal{R}^1[v]| \le C_v (1 + T^{2 - \upsilon}) \tau_1^\upsilon / \upsilon$. -/
theorem abs_shiftedTruncError_first_le_rpow {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (h1K : 1 ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    |shiftedTruncError G α v 1 le_rfl h1K| ≤
      Cv * (1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by
  have h1 := abs_shiftedTruncError_first_le G hα0 hα1 hυ0 hCv h1K
    hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd
  set τ₁ := G.localStep 1 le_rfl h1K
  have hτ₁_pos : 0 < τ₁ := G.localStep_pos 1 le_rfl h1K
  have hsq : τ₁ ^ 2 = τ₁ ^ (2 - υ) * τ₁ ^ υ := by
    rw [← Real.rpow_add hτ₁_pos, sub_add_cancel, Real.rpow_two]
  have hpow_le : τ₁ ^ (2 - υ) ≤ T ^ (2 - υ) :=
    Real.rpow_le_rpow hτ₁_pos.le (G.localStep_le_T 1 le_rfl h1K) (by linarith)
  have hterm : τ₁ ^ 2 / 2 ≤ T ^ (2 - υ) * τ₁ ^ υ / υ := by
    rw [hsq]
    calc τ₁ ^ (2 - υ) * τ₁ ^ υ / 2
        ≤ T ^ (2 - υ) * τ₁ ^ υ / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hτ₁_pos.le υ)) (by norm_num)
      _ ≤ T ^ (2 - υ) * τ₁ ^ υ / υ :=
          div_le_div_of_nonneg_left
            (mul_nonneg (Real.rpow_nonneg G.T_nonneg _) (Real.rpow_nonneg hτ₁_pos.le _))
            hυ0 (by linarith)
  have hsum : τ₁ ^ 2 / 2 + τ₁ ^ υ / υ ≤ (1 + T ^ (2 - υ)) * τ₁ ^ υ / υ := by
    have : (1 + T ^ (2 - υ)) * τ₁ ^ υ / υ = T ^ (2 - υ) * τ₁ ^ υ / υ + τ₁ ^ υ / υ := by ring
    linarith
  calc |shiftedTruncError G α v 1 le_rfl h1K|
      ≤ Cv * (τ₁ ^ 2 / 2 + τ₁ ^ υ / υ) := h1
    _ ≤ Cv * ((1 + T ^ (2 - υ)) * τ₁ ^ υ / υ) := mul_le_mul_of_nonneg_left hsum hCv.le
    _ = Cv * (1 + T ^ (2 - υ)) * τ₁ ^ υ / υ := by ring

/-- Interior-step shifted truncation error bound for $2 \le i \le K$:
$|\mathcal{R}^i[v]| \le \frac{1}{8} C_v (1 + t_{i-1}^{\upsilon - 2}) \tau_i^2$. -/
theorem abs_shiftedTruncError_step_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (i : ℕ) (hi2 : 2 ≤ i) (hiK : i ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    |shiftedTruncError G α v i (by omega) hiK| ≤
      (1 / 8 : ℝ) * Cv *
        (1 + (G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)) ^ (υ - 2)) *
        (G.localStep i (by omega) hiK) ^ 2 := by
  have hi1 : 1 ≤ i := by omega
  have him1K : i - 1 ≤ K := (Nat.sub_le i 1).trans hiK
  set θ := offsetParam α
  set a := G.timeLevel (i - 1) him1K
  set c := G.shiftedTimeLevel θ i hi1 hiK
  set b := G.timeLevel i hiK
  set τi := G.localStep i hi1 hiK
  let M : ℝ := Cv * (1 + a ^ (υ - 2))
  have hθ_pos : 0 < θ := offsetParam_pos hα0
  have h1θ_pos : 0 < 1 - θ := one_sub_offsetParam_pos hα1
  have ha_pos : 0 < a := G.timeLevel_pos (by omega) him1K
  have hac : a < c := G.timeLevel_pred_lt_shiftedTimeLevel θ i hi1 hiK (offsetParam_lt_one hα1)
  have hcb : c < b := G.shiftedTimeLevel_lt_timeLevel θ i hi1 hiK hθ_pos
  have hbT : b ≤ T := G.timeLevel_le_T i hiK
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg hCv.le (add_nonneg zero_le_one (Real.rpow_nonneg ha_pos.le _))
  have hv''_ab : ContinuousOn v'' (Icc a b) :=
    hv''_cont.mono fun s hs ↦ ⟨ha_pos.trans_le hs.1, hs.2.trans hbT⟩
  have hintL : IntervalIntegrable (fun s ↦ (s - a) * v'' s) volume a c :=
    ((continuousOn_id.sub continuousOn_const).mul
      (hv''_ab.mono (Icc_subset_Icc le_rfl hcb.le))).intervalIntegrable_of_Icc hac.le
  have hintR : IntervalIntegrable (fun s ↦ (b - s) * v'' s) volume c b :=
    ((continuousOn_const.sub continuousOn_id).mul
      (hv''_ab.mono (Icc_subset_Icc hac.le le_rfl))).intervalIntegrable_of_Icc hcb.le
  have hpeano := shiftedTruncError_eq_integral G hα0 hα1 i hi1 hiK
    (hv_cont.mono (Icc_subset_Icc ha_pos.le hbT))
    (fun s hs ↦ hv_deriv s ⟨ha_pos.trans hs.1, hs.2.trans hbT⟩)
    (fun s hs ↦ hv'_deriv s ⟨ha_pos.trans hs.1, hs.2.trans hbT⟩) hintL hintR
  have hbd_M : ∀ s ∈ Ioc a b, |v'' s| ≤ M := fun s hs ↦
    (hv''_bd s ⟨ha_pos.trans hs.1, hs.2.trans hbT⟩).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos ha_pos hs.1.le (by linarith))) hCv.le)
  have hint_id_ac : IntervalIntegrable (fun s : ℝ ↦ s) volume a c :=
    continuous_id.intervalIntegrable a c
  have hint_id_cb : IntervalIntegrable (fun s : ℝ ↦ s) volume c b :=
    continuous_id.intervalIntegrable c b
  have hint_L_eval : ∫ s in a..c, (s - a) * M = M * ((c - a) ^ 2 / 2) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hint_id_ac intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_R_eval : ∫ s in c..b, (b - s) * M = M * ((b - c) ^ 2 / 2) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hint_id_cb,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hbound_L : |∫ s in a..c, (s - a) * v'' s| ≤ M * ((c - a) ^ 2 / 2) := by
    rw [← hint_L_eval]
    have hnorm : ‖∫ s in a..c, (s - a) * v'' s‖ ≤ ∫ s in a..c, (s - a) * M :=
      intervalIntegral.norm_integral_le_of_norm_le hac.le
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr hs.1)]
          exact mul_le_mul_of_nonneg_left (hbd_M s ⟨hs.1, hs.2.trans hcb.le⟩) (sub_pos.mpr hs.1).le)
        ((hint_id_ac.sub intervalIntegrable_const).mul_const M)
    simpa only [Real.norm_eq_abs] using hnorm
  have hbound_R : |∫ s in c..b, (b - s) * v'' s| ≤ M * ((b - c) ^ 2 / 2) := by
    rw [← hint_R_eval]
    have hnorm : ‖∫ s in c..b, (b - s) * v'' s‖ ≤ ∫ s in c..b, (b - s) * M :=
      intervalIntegral.norm_integral_le_of_norm_le hcb.le
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_mul_of_nonneg_left (hbd_M s ⟨hac.trans hs.1, hs.2⟩) (sub_nonneg.mpr hs.2))
        ((intervalIntegrable_const.sub hint_id_cb).mul_const M)
    simpa only [Real.norm_eq_abs] using hnorm
  have hca : c - a = (1 - θ) * τi := G.shiftedTimeLevel_sub_eq θ i hi1 hiK
  have hbc : b - c = θ * τi := G.sub_shiftedTimeLevel_eq θ i hi1 hiK
  rw [hpeano, abs_neg]
  calc |θ * (∫ s in a..c, (s - a) * v'' s) + (1 - θ) * (∫ s in c..b, (b - s) * v'' s)|
      ≤ |θ * (∫ s in a..c, (s - a) * v'' s)| + |(1 - θ) * (∫ s in c..b, (b - s) * v'' s)| :=
        abs_add_le _ _
    _ = θ * |∫ s in a..c, (s - a) * v'' s| + (1 - θ) * |∫ s in c..b, (b - s) * v'' s| := by
        rw [abs_mul, abs_mul, abs_of_pos hθ_pos, abs_of_pos h1θ_pos]
    _ ≤ θ * (M * ((c - a) ^ 2 / 2)) + (1 - θ) * (M * ((b - c) ^ 2 / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hbound_L hθ_pos.le)
          (mul_le_mul_of_nonneg_left hbound_R h1θ_pos.le)
    _ = (θ * (1 - θ) / 2) * (M * τi ^ 2) := by rw [hca, hbc]; ring
    _ ≤ (1 / 8 : ℝ) * (M * τi ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (θ - 1 / 2)])
          (mul_nonneg hM_nonneg (sq_nonneg τi))
    _ = (1 / 8 : ℝ) * Cv * (1 + a ^ (υ - 2)) * τi ^ 2 := by simp only [M]; ring

end SingleStepBounds

/-! ### 4. Global Consistency Error Bounds under M1 and M1 + M2 -/

section GlobalBounds

private lemma sum_Icc_attach_split_first {k : ℕ} (hk2 : 2 ≤ k) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 k, f i) = f 1 + ∑ i ∈ Finset.Icc 2 k, f i := by
  have h1 : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h2 : Finset.Icc 2 k = Finset.Ico 2 (k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)]

/-- Global complementary-kernel convolution bound on the shifted truncation error under step-ratio
condition **M1**, with explicit prefactor $\frac{11}{4}\Gamma(2 - \alpha)$ and unfactored interior
weights $(1 + t_{n-1}^{\upsilon - 2})\tau_n^2$. -/
theorem theorem25_M1 {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |shiftedTruncError G α v i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv *
        ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl (hk1.trans hkK)) ^ (υ + α) / υ +
          (G.timeLevel k hkK) ^ α *
            if hk2 : 2 ≤ k then
              (Finset.Icc 2 k).attach.sup'
                (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
                (fun n ↦ (1 + (G.timeLevel (n.1 - 1)
                    ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2)) *
                  (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                    ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2)
            else 0) := by
  classical
  have h1K : 1 ≤ K := hk1.trans hkK
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hτ₁_pos : 0 < G.localStep 1 le_rfl h1K := G.localStep_pos 1 le_rfl h1K
  have hC1 := complementaryKernel_first_le G hM1 hα0 hα1 k hk1 hkK
  have hR1 := abs_shiftedTruncError_first_le_rpow G hα0 hα1 hυ0 hυ1 hCv h1K
    hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd
  have hterm1 : complementaryKernel G α k 1 hk1 hkK le_rfl hk1 *
      |shiftedTruncError G α v 1 le_rfl h1K| ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv *
        ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ) := by
    have hpow : (G.localStep 1 le_rfl h1K) ^ α * (G.localStep 1 le_rfl h1K) ^ υ =
        (G.localStep 1 le_rfl h1K) ^ (υ + α) := by
      rw [← Real.rpow_add hτ₁_pos, add_comm]
    have h1 := mul_le_mul hC1 hR1 (abs_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two hG_pos.le) (Real.rpow_nonneg hτ₁_pos.le α))
    have h2 : (2 * Real.Gamma (2 - α) * (G.localStep 1 le_rfl h1K) ^ α) *
        (Cv * (1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ) =
        2 * (Real.Gamma (2 - α) * Cv *
          ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ)) := by
      rw [← hpow]; ring
    have hfac_nonneg : 0 ≤ Real.Gamma (2 - α) * Cv *
        ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ) :=
      mul_nonneg (mul_nonneg hG_pos.le hCv.le)
        (div_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg G.T_nonneg _))
          (Real.rpow_nonneg hτ₁_pos.le _)) hυ0.le)
    rw [h2] at h1
    exact h1.trans (by
      calc _ ≤ (11 / 4 : ℝ) * (Real.Gamma (2 - α) * Cv *
              ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hfac_nonneg
        _ = _ := by ring)
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceDIte]
    let gSup : {n // n ∈ Finset.Icc 2 k} → ℝ := fun n ↦
      (1 + (G.timeLevel (n.1 - 1)
          ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2)) *
        (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2
    let Msup : ℝ := (Finset.Icc 2 k).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) gSup
    have hMsup_nonneg : 0 ≤ Msup := by
      have h2K : 2 - 1 ≤ K := (Nat.sub_le 2 1).trans (hk2.trans hkK)
      have hpos : 0 ≤ gSup ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩⟩ :=
        mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (G.timeLevel_nonneg _ h2K) _))
          (sq_nonneg _)
      exact hpos.trans (Finset.le_sup' gSup (Finset.mem_attach _ _))
    let f : ℕ → ℝ := fun i ↦
      if hi : 1 ≤ i ∧ i ≤ k then
        complementaryKernel G α k i hk1 hkK hi.1 hi.2 *
          |shiftedTruncError G α v i hi.1 (hi.2.trans hkK)|
      else 0
    let cFun : ℕ → ℝ := fun i ↦
      if hi : 1 ≤ i ∧ i ≤ k then complementaryKernel G α k i hk1 hkK hi.1 hi.2 else 0
    have hsum_eq : (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |shiftedTruncError G α v i.1 (Finset.mem_Icc.mp i.2).1
            ((Finset.mem_Icc.mp i.2).2.trans hkK)|) = ∑ i ∈ Finset.Icc 1 k, f i := by
      rw [← Finset.sum_attach (Finset.Icc 1 k) f]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hi := Finset.mem_Icc.mp i.2; simp [f, hi.1, hi.2]
    have htail_le : ∑ i ∈ Finset.Icc 2 k, f i ≤
        ((1 / 8 : ℝ) * Cv * Msup) *
          ∑ i ∈ (Finset.Icc 1 k).attach,
            complementaryKernel G α k i.1 hk1 hkK
              (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 := by
      have htail_sub : ∑ i ∈ Finset.Icc 2 k, f i ≤
          ∑ i ∈ Finset.Icc 2 k, ((1 / 8 : ℝ) * Cv * Msup) * cFun i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        have hi1 : 1 ≤ i := by omega
        have hstep := abs_shiftedTruncError_step_le G hα0 hα1 hυ1 hCv i hi'.1
          (hi'.2.trans hkK) hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd
        have hle_sup : gSup ⟨i, hi⟩ ≤ Msup := Finset.le_sup' gSup (Finset.mem_attach _ ⟨i, hi⟩)
        have hCi_pos := complementaryKernel_pos G hM1 hα0 hα1 k i hk1 hkK hi1 hi'.2
        simp only [f, cFun, hi1, hi'.2, and_self, ↓reduceDIte]
        have hstep' : |shiftedTruncError G α v i hi1 (hi'.2.trans hkK)| ≤
            (1 / 8 : ℝ) * Cv * Msup := by
          calc _ ≤ (1 / 8 : ℝ) * Cv * gSup ⟨i, hi⟩ := by
                simp only [gSup]; linarith
            _ ≤ (1 / 8 : ℝ) * Cv * Msup := mul_le_mul_of_nonneg_left hle_sup (by positivity)
        rw [mul_comm ((1 / 8 : ℝ) * Cv * Msup)]
        exact mul_le_mul_of_nonneg_left hstep' hCi_pos.le
      have hsub_sum : ∑ i ∈ Finset.Icc 2 k, cFun i ≤ ∑ i ∈ Finset.Icc 1 k, cFun i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc (by decide) le_rfl) fun i hi _ ↦ by
            have hi' := Finset.mem_Icc.mp hi
            simp only [cFun, hi'.1, hi'.2, and_self, ↓reduceDIte]
            exact (complementaryKernel_pos G hM1 hα0 hα1 k i hk1 hkK hi'.1 hi'.2).le
      have hcFun_eq : ∑ i ∈ Finset.Icc 1 k, cFun i =
          ∑ i ∈ (Finset.Icc 1 k).attach,
            complementaryKernel G α k i.1 hk1 hkK
              (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 := by
        rw [← Finset.sum_attach (Finset.Icc 1 k) cFun]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hi := Finset.mem_Icc.mp i.2; simp [cFun, hi.1, hi.2]
      calc ∑ i ∈ Finset.Icc 2 k, f i
          ≤ ((1 / 8 : ℝ) * Cv * Msup) * ∑ i ∈ Finset.Icc 2 k, cFun i := by
            rw [Finset.mul_sum]; exact htail_sub
        _ ≤ ((1 / 8 : ℝ) * Cv * Msup) * ∑ i ∈ Finset.Icc 1 k, cFun i :=
            mul_le_mul_of_nonneg_left hsub_sum (by positivity)
        _ = _ := by rw [hcFun_eq]
    have htail_final : ∑ i ∈ Finset.Icc 2 k, f i ≤
        (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv * ((G.timeLevel k hkK) ^ α * Msup) := by
      have h1 := htail_le.trans (mul_le_mul_of_nonneg_left
        (sum_complementaryKernel_le_gamma_two_sub G hM1 hα0 hα1 k hk1 hkK) (by positivity))
      have htk : 0 ≤ (G.timeLevel k hkK) ^ α := Real.rpow_nonneg (G.timeLevel_nonneg k hkK) α
      have hpos : 0 ≤ (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv *
          ((G.timeLevel k hkK) ^ α * Msup) := by positivity
      calc ∑ i ∈ Finset.Icc 2 k, f i
          ≤ (1 / 8 : ℝ) * ((11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv *
              ((G.timeLevel k hkK) ^ α * Msup)) := by linarith
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = _ := one_mul _
    rw [hsum_eq, sum_Icc_attach_split_first hk2 f]
    have hf1 : f 1 = complementaryKernel G α k 1 hk1 hkK le_rfl hk1 *
        |shiftedTruncError G α v 1 le_rfl h1K| := by simp [f, hk1]
    rw [hf1]
    calc _ ≤ (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv *
            ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ) +
          (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv * ((G.timeLevel k hkK) ^ α * Msup) :=
        add_le_add hterm1 htail_final
      _ = _ := by ring
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    simp only [hk2, ↓reduceDIte, mul_zero, add_zero]
    rw [Finset.sum_eq_single ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
      (fun x _ hx ↦ absurd (Subtype.ext
        (le_antisymm (Finset.mem_Icc.mp x.2).2 (Finset.mem_Icc.mp x.2).1)) hx)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)]
    exact hterm1

/-- Factored global complementary-kernel convolution bound under step-ratio condition **M1** with
explicit prefactor $\frac{11}{4}\Gamma(2 - \alpha)(1 + T^{2 - \upsilon})$. -/
theorem theorem25_M1_factored {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |shiftedTruncError G α v i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) * Cv *
        ((G.localStep 1 le_rfl (hk1.trans hkK)) ^ (υ + α) / υ +
          (G.timeLevel k hkK) ^ α *
            if hk2 : 2 ≤ k then
              (Finset.Icc 2 k).attach.sup'
                (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
                (fun n ↦ (G.timeLevel (n.1 - 1)
                    ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2) *
                  (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
                    ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2)
            else 0) := by
  have hbase := theorem25_M1 G hM1 hα0 hα1 hυ0 hυ1 hCv k hk1 hkK
    hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have htk_nonneg : 0 ≤ (G.timeLevel k hkK) ^ α := Real.rpow_nonneg (G.timeLevel_nonneg k hkK) α
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceDIte] at hbase ⊢
    let g₂ : {n // n ∈ Finset.Icc 2 k} → ℝ := fun n ↦
      (G.timeLevel (n.1 - 1)
          ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2) *
        (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2
    let S₂ := (Finset.Icc 2 k).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) g₂
    have hS_le : (Finset.Icc 2 k).attach.sup'
        (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
        (fun n ↦ (1 + (G.timeLevel (n.1 - 1)
            ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2)) *
          (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
            ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2) ≤ (1 + T ^ (2 - υ)) * S₂ := by
      refine Finset.sup'_le _ _ fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp n.2
      have hnm1K : n.1 - 1 ≤ K := (Nat.sub_le n.1 1).trans (hn'.2.trans hkK)
      let tprev := G.timeLevel (n.1 - 1) hnm1K
      have htprev_pos : 0 < tprev := G.timeLevel_pos (by omega) hnm1K
      have h1_le : 1 ≤ T ^ (2 - υ) * tprev ^ (υ - 2) := by
        have hmul : tprev ^ (2 - υ) * tprev ^ (υ - 2) = 1 := by
          rw [← Real.rpow_add htprev_pos, show (2 - υ) + (υ - 2) = 0 by ring, Real.rpow_zero]
        rw [← hmul]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow htprev_pos.le (G.timeLevel_le_T (n.1 - 1) hnm1K) (by linarith))
          (Real.rpow_nonneg htprev_pos.le _)
      have hTpow : 0 ≤ 1 + T ^ (2 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg G.T_nonneg _)
      calc (1 + tprev ^ (υ - 2)) * (G.localStep n.1 (by omega) (hn'.2.trans hkK)) ^ 2
          ≤ ((1 + T ^ (2 - υ)) * tprev ^ (υ - 2)) *
              (G.localStep n.1 (by omega) (hn'.2.trans hkK)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (1 + T ^ (2 - υ)) * g₂ n := by simp only [g₂, tprev]; ring
        _ ≤ (1 + T ^ (2 - υ)) * S₂ := mul_le_mul_of_nonneg_left (Finset.le_sup' g₂ hn) hTpow
    refine hbase.trans ?_
    have hrhs_eq : (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) * Cv *
        ((G.localStep 1 le_rfl (hk1.trans hkK)) ^ (υ + α) / υ +
          (G.timeLevel k hkK) ^ α * S₂) =
        (11 / 4 : ℝ) * Real.Gamma (2 - α) * Cv *
          ((1 + T ^ (2 - υ)) * (G.localStep 1 le_rfl (hk1.trans hkK)) ^ (υ + α) / υ +
            (G.timeLevel k hkK) ^ α * ((1 + T ^ (2 - υ)) * S₂)) := by ring
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_le htk_nonneg)) (by positivity)
  · simp only [hk2, ↓reduceDIte, mul_zero, add_zero] at hbase ⊢
    convert hbase using 1; ring

/-- Under graded mesh regularity **M2**, the initial time step satisfies
$\tau_1 \le (C_1 \tau)^\gamma$. -/
theorem firstStep_le_of_M2 {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K} {γ C₁ C₂ : ℝ}
    (hM2 : MeshGradedRegularity G γ C₁ C₂) (hK : 1 ≤ K) :
    G.localStep 1 le_rfl hK ≤ (C₁ * G.maxStep) ^ γ := by
  obtain ⟨hC1, _, hγ, hstep, _⟩ := (meshGradedRegularity_iff G γ C₁ C₂).mp hM2
  have hγ_pos : 0 < γ := by linarith
  have hτ₁_pos : 0 < G.localStep 1 le_rfl hK := G.localStep_pos 1 le_rfl hK
  have hτ_pos : 0 < G.maxStep := G.maxStep_pos hK
  have ht0 : G.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans hK) = 0 :=
    (G.timeLevel_congr (Nat.sub_self 1) _ (Nat.zero_le K)).trans G.timeLevel_zero
  have ht1_eq : G.timeLevel 1 hK = G.localStep 1 le_rfl hK := by
    simp only [G.localStep_def, ht0, sub_zero]
  have h1 : G.localStep 1 le_rfl hK ≤
      G.maxStep * (C₁ * (G.localStep 1 le_rfl hK) ^ (1 - 1 / γ)) := by
    have h := hstep 1 le_rfl hK
    rw [ht1_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hτ_pos.le)
  have h2 : (G.localStep 1 le_rfl hK) ^ (1 / γ) ≤ C₁ * G.maxStep := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hτ₁_pos.le (1 / γ - 1))
    have hlhs : G.localStep 1 le_rfl hK * (G.localStep 1 le_rfl hK) ^ (1 / γ - 1) =
        (G.localStep 1 le_rfl hK) ^ (1 / γ) := by
      rw [mul_comm, ← Real.rpow_add_one hτ₁_pos.ne']; congr 1; ring
    have hrhs : G.maxStep * (C₁ * (G.localStep 1 le_rfl hK) ^ (1 - 1 / γ)) *
        (G.localStep 1 le_rfl hK) ^ (1 / γ - 1) = C₁ * G.maxStep := by
      calc _ = (C₁ * G.maxStep) *
            ((G.localStep 1 le_rfl hK) ^ (1 - 1 / γ) *
              (G.localStep 1 le_rfl hK) ^ (1 / γ - 1)) := by ring
        _ = (C₁ * G.maxStep) * 1 := by
            rw [← Real.rpow_add hτ₁_pos, show (1 - 1 / γ) + (1 / γ - 1) = 0 by ring,
              Real.rpow_zero]
        _ = C₁ * G.maxStep := mul_one _
    rwa [hlhs, hrhs] at hmul
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hτ₁_pos.le _) h2 hγ_pos.le
  rw [← Real.rpow_mul hτ₁_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- Under graded mesh regularity **M2**, every interior step $2 \le n \le K$ satisfies
$t_{n-1}^{\upsilon - 2} \tau_n^2 \le C_2^{2 - \upsilon} C_1^q T^{\upsilon - q / \gamma} \tau^q$
with $q = \min(\gamma\upsilon, 2)$. -/
theorem timeLevel_pred_rpow_mul_localStep_sq_le_of_M2 {T : ℝ} {K : ℕ}
    {G : NonuniformTimeGrid T K} {γ C₁ C₂ υ : ℝ}
    (hM2 : MeshGradedRegularity G γ C₁ C₂) (hυ0 : 0 < υ) (hυ1 : υ < 1)
    (n : ℕ) (hn2 : 2 ≤ n) (hnK : n ≤ K) :
    (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hnK)) ^ (υ - 2) *
        (G.localStep n (by omega) hnK) ^ 2 ≤
      C₂ ^ (2 - υ) * C₁ ^ (min (γ * υ) 2) * T ^ (υ - min (γ * υ) 2 / γ) *
        G.maxStep ^ (min (γ * υ) 2) := by
  obtain ⟨hC1, hC2, hγ, hstep, hratio⟩ := (meshGradedRegularity_iff G γ C₁ C₂).mp hM2
  have hn1 : 1 ≤ n := by omega
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  have hγ_pos : 0 < γ := by linarith
  have hq_pos : 0 < min (γ * υ) 2 := lt_min (mul_pos hγ_pos hυ0) zero_lt_two
  have hυ_sub_q : 0 ≤ υ - min (γ * υ) 2 / γ := by
    rw [sub_nonneg, div_le_iff₀ hγ_pos, mul_comm]; exact min_le_left _ _
  let q := min (γ * υ) 2
  let tn := G.timeLevel n hnK
  let tprev := G.timeLevel (n - 1) hnm1K
  let τn := G.localStep n hn1 hnK
  have htn_pos : 0 < tn := G.timeLevel_pos hn1 hnK
  have htprev_pos : 0 < tprev := G.timeLevel_pos (by omega) hnm1K
  have hτn_pos : 0 < τn := G.localStep_pos n hn1 hnK
  have hτ_pos : 0 < G.maxStep := G.maxStep_pos (hn1.trans hnK)
  have htprev_rpow : tprev ^ (υ - 2) ≤ C₂ ^ (2 - υ) * tn ^ (υ - 2) := by
    have h1 : (C₂ * tprev) ^ (υ - 2) ≤ tn ^ (υ - 2) :=
      Real.rpow_le_rpow_of_nonpos htn_pos (hratio n hn2 hnK) (by linarith)
    rw [Real.mul_rpow hC2.le htprev_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC2.le (2 - υ))
    rw [← mul_assoc, ← Real.rpow_add hC2, show (2 - υ) + (υ - 2) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
    exact hmul
  have hτn_le_tn : τn ≤ tn := by simp only [τn, G.localStep_def]; linarith [htprev_pos]
  have hτn_le_M2 : τn ≤ C₁ * G.maxStep * tn ^ (1 - 1 / γ) := by
    have h := (hstep n hn1 hnK).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hτ_pos.le)
    linarith
  have hpow1 : τn ^ (2 - q) ≤ tn ^ (2 - q) :=
    Real.rpow_le_rpow hτn_pos.le hτn_le_tn (sub_nonneg.mpr (min_le_right _ _))
  have hpow2 : τn ^ q ≤ C₁ ^ q * G.maxStep ^ q * tn ^ (q - q / γ) := by
    have h := Real.rpow_le_rpow hτn_pos.le hτn_le_M2 hq_pos.le
    rw [Real.mul_rpow (mul_nonneg hC1.le hτ_pos.le) (Real.rpow_nonneg htn_pos.le _),
      Real.mul_rpow hC1.le hτ_pos.le, ← Real.rpow_mul htn_pos.le] at h
    rwa [show (1 - 1 / γ) * q = q - q / γ by ring] at h
  have hτn_sq : τn ^ 2 = τn ^ (2 - q) * τn ^ q := by
    rw [← Real.rpow_add hτn_pos, sub_add_cancel, Real.rpow_two]
  have htn_comb : tn ^ (υ - 2) * (tn ^ (2 - q) * tn ^ (q - q / γ)) = tn ^ (υ - q / γ) := by
    rw [← Real.rpow_add htn_pos, ← Real.rpow_add htn_pos]; congr 1; ring
  calc tprev ^ (υ - 2) * τn ^ 2
      ≤ (C₂ ^ (2 - υ) * tn ^ (υ - 2)) * (τn ^ (2 - q) * τn ^ q) := by
        rw [hτn_sq]; exact mul_le_mul_of_nonneg_right htprev_rpow (by positivity)
    _ ≤ (C₂ ^ (2 - υ) * tn ^ (υ - 2)) *
          (tn ^ (2 - q) * (C₁ ^ q * G.maxStep ^ q * tn ^ (q - q / γ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hτn_pos.le _) (Real.rpow_nonneg htn_pos.le _))
          (by positivity)
    _ = C₂ ^ (2 - υ) * C₁ ^ q * (tn ^ (υ - 2) * (tn ^ (2 - q) * tn ^ (q - q / γ))) *
          G.maxStep ^ q := by ring
    _ = C₂ ^ (2 - υ) * C₁ ^ q * tn ^ (υ - q / γ) * G.maxStep ^ q := by rw [htn_comb]
    _ ≤ C₂ ^ (2 - υ) * C₁ ^ q * T ^ (υ - q / γ) * G.maxStep ^ q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow htn_pos.le (G.timeLevel_le_T n hnK) hυ_sub_q) (by positivity))
          (Real.rpow_nonneg hτ_pos.le _)

/-- Global graded-mesh consistency error bound under **M1** and **M2**: for $0 < \alpha < 1$,
$0 < \upsilon < 1$, $\gamma \ge 1$, and $v \in C([0, T]) \cap C^2((0, T])$ with
$|v''(s)| \le C_v (1 + s^{\upsilon - 2})$, the global complementary-kernel error decays at rate
$O(\tau^{\min(\gamma\upsilon, 2)})$ with an explicit mesh-independent prefactor. -/
theorem theorem25_M2 {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {γ C₁ C₂ : ℝ} (hM2 : MeshGradedRegularity G γ C₁ C₂)
    {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |shiftedTruncError G α v i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) *
        (C₁ ^ (γ * (υ + α)) * T ^ (γ * (υ + α) - min (γ * υ) 2) / υ +
          C₂ ^ (2 - υ) * C₁ ^ (min (γ * υ) 2) * T ^ (α + υ - min (γ * υ) 2 / γ)) *
        Cv * G.maxStep ^ (min (γ * υ) 2) := by
  obtain ⟨hC1, hC2, hγ, _, _⟩ := (meshGradedRegularity_iff G γ C₁ C₂).mp hM2
  have h1K : 1 ≤ K := hk1.trans hkK
  have hT_pos : 0 < T := G.T_pos h1K
  have hτ_pos : 0 < G.maxStep := G.maxStep_pos h1K
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hbase := theorem25_M1_factored G hM1 hα0 hα1 hυ0 hυ1 hCv k hk1 hkK
    hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd
  let q := min (γ * υ) 2
  have hq_le : q ≤ γ * (υ + α) := (min_le_left _ _).trans (by nlinarith)
  have h1_step : (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ ≤
      (C₁ ^ (γ * (υ + α)) * T ^ (γ * (υ + α) - q) / υ) * G.maxStep ^ q := by
    have hpow := Real.rpow_le_rpow (G.localStep_pos 1 le_rfl h1K).le
      (firstStep_le_of_M2 hM2 h1K) (by linarith : 0 ≤ υ + α)
    rw [← Real.rpow_mul (mul_nonneg hC1.le hτ_pos.le), Real.mul_rpow hC1.le hτ_pos.le] at hpow
    have hτ_split : G.maxStep ^ (γ * (υ + α)) =
        G.maxStep ^ (γ * (υ + α) - q) * G.maxStep ^ q := by
      rw [← Real.rpow_add hτ_pos, sub_add_cancel]
    have hτ_ub : G.maxStep ^ (γ * (υ + α) - q) ≤ T ^ (γ * (υ + α) - q) :=
      Real.rpow_le_rpow hτ_pos.le G.maxStep_le_T (sub_nonneg.mpr hq_le)
    have hmul : (G.localStep 1 le_rfl h1K) ^ (υ + α) ≤
        C₁ ^ (γ * (υ + α)) * T ^ (γ * (υ + α) - q) * G.maxStep ^ q := by
      calc (G.localStep 1 le_rfl h1K) ^ (υ + α)
          ≤ C₁ ^ (γ * (υ + α)) * (G.maxStep ^ (γ * (υ + α) - q) * G.maxStep ^ q) := by
            rwa [hτ_split] at hpow
        _ ≤ C₁ ^ (γ * (υ + α)) * (T ^ (γ * (υ + α) - q) * G.maxStep ^ q) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hτ_ub (Real.rpow_nonneg hτ_pos.le _))
              (Real.rpow_nonneg hC1.le _)
        _ = _ := by ring
    calc (G.localStep 1 le_rfl h1K) ^ (υ + α) / υ
        ≤ (C₁ ^ (γ * (υ + α)) * T ^ (γ * (υ + α) - q) * G.maxStep ^ q) / υ :=
          div_le_div_of_nonneg_right hmul hυ0.le
      _ = _ := by ring
  have h2_step : (G.timeLevel k hkK) ^ α *
      (if hk2 : 2 ≤ k then
        (Finset.Icc 2 k).attach.sup'
          (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2))
          (fun n ↦ (G.timeLevel (n.1 - 1)
              ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2) *
            (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
              ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2)
      else 0) ≤
      (C₂ ^ (2 - υ) * C₁ ^ q * T ^ (α + υ - q / γ)) * G.maxStep ^ q := by
    by_cases hk2 : 2 ≤ k
    · simp only [hk2, ↓reduceDIte]
      let g₂ : {n // n ∈ Finset.Icc 2 k} → ℝ := fun n ↦
        (G.timeLevel (n.1 - 1)
            ((Nat.sub_le n.1 1).trans ((Finset.mem_Icc.mp n.2).2.trans hkK))) ^ (υ - 2) *
          (G.localStep n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
            ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ 2
      have hsup_le : (Finset.Icc 2 k).attach.sup'
          (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) g₂ ≤
          C₂ ^ (2 - υ) * C₁ ^ q * T ^ (υ - q / γ) * G.maxStep ^ q :=
        Finset.sup'_le _ _ fun n _ ↦
          timeLevel_pred_rpow_mul_localStep_sq_le_of_M2 hM2 hυ0 hυ1 n.1
            (Finset.mem_Icc.mp n.2).1 ((Finset.mem_Icc.mp n.2).2.trans hkK)
      have hsup_nonneg : 0 ≤ (Finset.Icc 2 k).attach.sup'
          (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hk2)) g₂ :=
        (mul_nonneg (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _) (sq_nonneg _)).trans
          (Finset.le_sup' g₂ (Finset.mem_attach _ ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩⟩))
      have htk_le : (G.timeLevel k hkK) ^ α ≤ T ^ α :=
        Real.rpow_le_rpow (G.timeLevel_nonneg k hkK) (G.timeLevel_le_T k hkK) hα0.le
      have hT_comb : T ^ α * T ^ (υ - q / γ) = T ^ (α + υ - q / γ) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      calc (G.timeLevel k hkK) ^ α * _
          ≤ T ^ α * (C₂ ^ (2 - υ) * C₁ ^ q * T ^ (υ - q / γ) * G.maxStep ^ q) :=
            mul_le_mul htk_le hsup_le hsup_nonneg (Real.rpow_nonneg hT_pos.le α)
        _ = C₂ ^ (2 - υ) * C₁ ^ q * (T ^ α * T ^ (υ - q / γ)) * G.maxStep ^ q := by ring
        _ = (C₂ ^ (2 - υ) * C₁ ^ q * T ^ (α + υ - q / γ)) * G.maxStep ^ q := by rw [hT_comb]
    · simp only [hk2, ↓reduceDIte, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC2.le _)
        (Real.rpow_nonneg hC1.le _)) (Real.rpow_nonneg hT_pos.le _))
        (Real.rpow_nonneg hτ_pos.le _)
  have hpre_nonneg : 0 ≤ (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) * Cv :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG_pos.le)
      (add_nonneg zero_le_one (Real.rpow_nonneg hT_pos.le _))) hCv.le
  refine hbase.trans ?_
  calc (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) * Cv * _
      ≤ (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) * Cv *
          ((C₁ ^ (γ * (υ + α)) * T ^ (γ * (υ + α) - q) / υ) * G.maxStep ^ q +
            (C₂ ^ (2 - υ) * C₁ ^ q * T ^ (α + υ - q / γ)) * G.maxStep ^ q) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_step h2_step) hpre_nonneg
    _ = _ := by ring

/-- Optimal-grading specialization under **M1** and **M2**: whenever $\gamma \ge 2 / \upsilon$, the
global shifted truncation error attains second-order convergence $O(\tau^2)$. -/
theorem theorem25_optimal_grading {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {γ C₁ C₂ : ℝ} (hM2 : MeshGradedRegularity G γ C₁ C₂)
    {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    (hγ_opt : 2 / υ ≤ γ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv''_cont : ContinuousOn v'' (Ioc 0 T))
    (hv''_bd : ∀ s ∈ Ioc 0 T, |v'' s| ≤ Cv * (1 + s ^ (υ - 2))) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |shiftedTruncError G α v i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (11 / 4 : ℝ) * Real.Gamma (2 - α) * (1 + T ^ (2 - υ)) *
        (C₁ ^ (γ * (υ + α)) * T ^ (γ * (υ + α) - 2) / υ +
          C₂ ^ (2 - υ) * C₁ ^ 2 * T ^ (α + υ - 2 / γ)) *
        Cv * G.maxStep ^ 2 := by
  have hmin : min (γ * υ) 2 = 2 := min_eq_right (by linarith [(div_le_iff₀ hυ0).mp hγ_opt])
  simpa only [hmin, Real.rpow_two] using theorem25_M2 G hM1 hM2 hα0 hα1 hυ0 hυ1 hCv k hk1 hkK
    hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd

end GlobalBounds

/-! ### 5. Benchmark Non-Vacuity Witness -/

section BenchmarkWitness

/-- Benchmark non-vacuity witness on `benchmarkGradedGrid` ($T = 1$, $K = 8$, $\alpha = 1/2$,
$\gamma = 4$) for the genuinely weakly singular function $v(t) = t^{1/2}$ ($\upsilon = 1/2$,
$C_v = 1/4$): the first-step shifted truncation error is strictly positive, and the optimal-grading
second-order bound holds at $k = 8$ with explicit constant $2112\,\Gamma(3/2)$. -/
theorem benchmarkGradedGrid_shiftedTruncError :
    let v : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    0 < shiftedTruncError benchmarkGradedGrid (1 / 2) v 1 le_rfl (by decide) ∧
      (∑ i ∈ (Finset.Icc 1 8).attach,
        complementaryKernel benchmarkGradedGrid (1 / 2) 8 i.1 (by decide) le_rfl
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |shiftedTruncError benchmarkGradedGrid (1 / 2) v i.1
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2|) ≤
        2112 * Real.Gamma (3 / 2) * benchmarkGradedGrid.maxStep ^ 2 := by
  intro v
  let v' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)
  let v'' : ℝ → ℝ := fun t ↦ -(1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ)
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hv_deriv : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt v (v' s) s := fun s hs ↦ by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 2 : ℝ)) (Or.inl hs.1.ne')
    have hder : (1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1) = v' s := by
      simp only [v', show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    rwa [hder] at h
  have hv'_deriv : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt v' (v'' s) s := fun s hs ↦ by
    have h := (Real.hasDerivAt_rpow_const (x := s) (p := (-1 / 2 : ℝ)) (Or.inl hs.1.ne')).const_mul
      (1 / 2 : ℝ)
    have hder : (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * s ^ ((-1 / 2 : ℝ) - 1)) = v'' s := by
      simp only [v'', show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
      ring
    rwa [hder] at h
  have hv''_cont : ContinuousOn v'' (Ioc 0 1) :=
    (continuousOn_id.rpow_const fun s (hs : s ∈ Ioc 0 1) ↦ Or.inl hs.1.ne').const_mul _
  have hv''_bd : ∀ s ∈ Ioc (0 : ℝ) 1,
      |v'' s| ≤ (1 / 4 : ℝ) * (1 + s ^ ((1 / 2 : ℝ) - 2)) := fun s hs ↦ by
    have hexp : ((1 / 2 : ℝ) - 2) = -3 / 2 := by norm_num
    rw [hexp]
    simp only [v'', abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    linarith
  have hR1_pos : 0 < shiftedTruncError benchmarkGradedGrid (1 / 2) v 1 le_rfl (by decide) := by
    have hθ : offsetParam (1 / 2) = 1 / 4 := by norm_num [offsetParam_def]
    have ht0 : benchmarkGradedGrid.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans (by decide)) = 0 :=
      (benchmarkGradedGrid.timeLevel_congr (Nat.sub_self 1) _ (Nat.zero_le 8)).trans
        benchmarkGradedGrid.timeLevel_zero
    have ht1 : benchmarkGradedGrid.timeLevel 1 (by decide) = 1 / 4096 := by
      have h := benchmarkGradedGrid_firstStep.1
      rw [benchmarkGradedGrid.localStep_def, ht0, sub_zero] at h
      exact h
    have ht1θ : benchmarkGradedGrid.shiftedTimeLevel (offsetParam (1 / 2)) 1 le_rfl (by decide) =
        3 / 16384 := by
      rw [benchmarkGradedGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
    rw [shiftedTruncError_def, ht1θ, hθ, ht0, ht1]
    simp only [v]
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_add]
    have h1 : ((1 / 4096 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 64 := by
      have h := benchmarkGradedGrid_firstStep.2
      rw [benchmarkGradedGrid.localStep_def, ht0, sub_zero, ht1] at h
      exact h
    rw [h1]
    have hsq : ((1 - 1 / 4 : ℝ) * (1 / 64)) ^ 2 < 3 / 16384 := by norm_num
    have hlhs : ((3 / 16384 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 / 16384 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlt : (1 - 1 / 4 : ℝ) * (1 / 64) < (3 / 16384 : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16384) (1 / 2 : ℝ)]
    linarith
  have hopt := theorem25_optimal_grading benchmarkGradedGrid benchmarkGradedGrid_satisfies_M1
    benchmarkGradedGrid_satisfies_M2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (2 : ℝ) / (1 / 2) ≤ 4) 8 (by decide) le_rfl
    hv_cont hv_deriv hv'_deriv hv''_cont hv''_bd
  refine ⟨hR1_pos, hopt.trans_eq ?_⟩
  have h16 : (16 : ℝ) ^ ((2 : ℝ) - 1 / 2) = 64 := by
    have h4 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4pow : (4 : ℝ) ^ ((4 : ℝ) * (1 / 2 + 1 / 2)) = 256 := by norm_num
  have h2m : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [h16, h4pow, Real.one_rpow, Real.one_rpow, Real.one_rpow, h2m]
  ring

end BenchmarkWitness

end

end Papers.arxiv_2605_01305
