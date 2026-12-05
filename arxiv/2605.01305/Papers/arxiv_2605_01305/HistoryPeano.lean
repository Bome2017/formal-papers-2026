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

public import Papers.arxiv_2605_01305.FastAlikhanov

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# History Peano Bounds and Caputo Derivative Integral Decomposition

Formalization of the history Peano kernel bounds and exact piecewise integral decomposition of
the Caputo fractional derivative on weakly singular functions $v \in C([0, T]) \cap C^3((0, T])$
from Section 2.2.3 of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev,
*Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform
Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* **History Peano bounds**:
  `Papers.«arxiv-2605.01305».peano_history_bound_refined` and
  `Papers.«arxiv-2605.01305».peano_history_bound`.
* **Caputo integral representation**:
  `Papers.«arxiv-2605.01305».intervalIntegrable_rlKernel_mul_deriv_of_v3` and
  `Papers.«arxiv-2605.01305».caputoDeriv_eq_integral_of_v3`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3, Lemma 2.3
  (`\label{lemma23}`, lines 511–538).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-! ### 1. History Peano Kernel Bounds -/

section HistoryPeano

private lemma alikhanovA_eq_add_deriv_integral {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {α : ℝ} (hα1 : α < 1)
    (k i : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hi1 : 1 ≤ i) (hik : i < k) :
    let hiK : i ≤ K := hik.le.trans hkK
    let him1K : i - 1 ≤ K := (Nat.sub_le i 1).trans hiK
    let a := G.timeLevel (i - 1) him1K
    let b := G.timeLevel i hiK
    let τi := G.localStep i hi1 hiK
    alikhanovA G α k i hk1 hkK hi1 hik.le =
      shiftedKernel G α k hk1 hkK a +
        (1 / τi) * ∫ s in a..b, (b - s) * shiftedKernelDeriv G α k hk1 hkK s := by
  intro hiK him1K a b τi
  have hab : a ≤ b := G.timeLevel_mono him1K hiK (Nat.sub_le i 1)
  have hbt := timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hik
  have hτ_pos := G.localStep_pos i hi1 hiK
  have hτ_eq : τi = b - a := G.localStep_def i hi1 hiK
  have hg_cont : ContinuousOn (shiftedKernel G α k hk1 hkK) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact continuousOn_shiftedKernel G α k hk1 hkK hbt
  have hg'_cont : ContinuousOn (shiftedKernelDeriv G α k hk1 hkK) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact continuousOn_shiftedKernelDeriv G α k hk1 hkK hbt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s : ℝ ↦ b - s) (u' := fun _ : ℝ ↦ (-1 : ℝ))
    (v := shiftedKernel G α k hk1 hkK) (v' := shiftedKernelDeriv G α k hk1 hkK)
    (Continuous.continuousOn (by fun_prop)) hg_cont
    (fun s _ ↦ by simpa using (hasDerivAt_id s).const_sub b)
    (fun s hs ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hs
      exact hasDerivAt_shiftedKernel G α k hk1 hkK (lt_trans hs.2 hbt))
    continuousOn_const.intervalIntegrable hg'_cont.intervalIntegrable
  have hA := alikhanovA_eq_integral_of_lt G hα1 k i hk1 hkK hi1 hik
  have hneg : ∫ s in a..b, (-1 : ℝ) * shiftedKernel G α k hk1 hkK s =
      -(τi * alikhanovA G α k i hk1 hkK hi1 hik.le) := by
    rw [intervalIntegral.integral_const_mul, hA]
    dsimp only [τi, a, b]
    change (-1 : ℝ) * _ = _
    field_simp [hτ_pos.ne']
  rw [hibp, hneg, sub_self, zero_mul, zero_sub, ← hτ_eq]
  dsimp only [τi]
  field_simp [hτ_pos.ne']; ring

private lemma integral_shiftedKernel_mul_sub_eq {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (α : ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) {a ξ b : ℝ}
    (haξ : a ≤ ξ) (hξb : ξ ≤ b) (hbt : b < G.shiftedTimeLevel (offsetParam α) k hk1 hkK) :
    ∫ s in a..ξ, shiftedKernel G α k hk1 hkK s * (ξ - s) =
      (1 / 2 : ℝ) * shiftedKernel G α k hk1 hkK a * (ξ - a) ^ 2 +
        (1 / 2 : ℝ) * ∫ s in a..ξ, (ξ - s) ^ 2 * shiftedKernelDeriv G α k hk1 hkK s := by
  have hξt := hξb.trans_lt hbt
  have hg_cont : ContinuousOn (shiftedKernel G α k hk1 hkK) (uIcc a ξ) := by
    rw [uIcc_of_le haξ]; exact continuousOn_shiftedKernel G α k hk1 hkK hξt
  have hg'_cont : ContinuousOn (shiftedKernelDeriv G α k hk1 hkK) (uIcc a ξ) := by
    rw [uIcc_of_le haξ]; exact continuousOn_shiftedKernelDeriv G α k hk1 hkK hξt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := shiftedKernel G α k hk1 hkK) (u' := shiftedKernelDeriv G α k hk1 hkK)
    (v := fun s : ℝ ↦ -((ξ - s) ^ 2) / 2) (v' := fun s : ℝ ↦ ξ - s)
    hg_cont (Continuous.continuousOn (by fun_prop))
    (fun s hs ↦ by
      rw [min_eq_left haξ, max_eq_right haξ] at hs
      exact hasDerivAt_shiftedKernel G α k hk1 hkK (lt_trans hs.2 hξt))
    (fun s _ ↦ hasDerivAt_neg_sub_sq_div_two ξ s)
    hg'_cont.intervalIntegrable (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hmul : ∫ s in a..ξ, shiftedKernelDeriv G α k hk1 hkK s * (-((ξ - s) ^ 2) / 2) =
      -((1 / 2 : ℝ) * ∫ s in a..ξ, (ξ - s) ^ 2 * shiftedKernelDeriv G α k hk1 hkK s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hibp, hmul]; ring

/-- History Peano consistency bound (refined form with step-ratio weight): for $0 < \alpha < 1$,
$1 \le i \le k - 1$, $k \le K$, and $v \in C([0, T]) \cap C^3((0, T])$ with
$\int_0^T s^2 |v'''(s)|\,\mathrm{d}s < \infty$, under **M1**,
$\bigl|\int_{t_{i-1}}^{t_i} \omega_{1-\alpha}(t_{k-\theta} - s)
(v'(s) - (\mathcal{Q}_{2,i} v)'(s))\,\mathrm{d}s\bigr| \le
(\mathcal{D}^{(k-i-1,k)} - \mathcal{D}^{(k-i,k)}) \mathcal{G}_{\mathrm{his,ref}}^i[v''']$. -/
theorem peano_history_bound_refined {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v v' v'' v3 : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T)
    (k i : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hi1 : 1 ≤ i) (hik : i + 1 ≤ k) :
    let hiK : i ≤ K := (Nat.le_of_succ_le hik).trans hkK
    let him1K : i - 1 ≤ K := (Nat.sub_le i 1).trans hiK
    let vGrid : ℕ → ℝ := fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0
    |∫ s in (G.timeLevel (i - 1) him1K)..(G.timeLevel i hiK),
        shiftedKernel G α k hk1 hkK s *
          (v' s - quadInterpDeriv G vGrid i hi1 (hik.trans hkK) s)| ≤
      (alikhanovKernel G α k (i + 1) hk1 hkK (Nat.le_add_left 1 i) hik -
        alikhanovKernel G α k i hk1 hkK hi1 (Nat.le_of_succ_le hik)) *
        peanoHisRefined G v3 i hi1 (hik.trans hkK) := by
  intro hiK him1K vGrid
  have hi1K : i + 1 ≤ K := hik.trans hkK
  let a := G.timeLevel (i - 1) him1K
  let b := G.timeLevel i hiK
  let c := G.timeLevel (i + 1) hi1K
  let τi := G.localStep i hi1 hiK
  let τi1 := G.localStep (i + 1) (Nat.le_add_left 1 i) hi1K
  let ρi := G.stepRatio i hi1 hi1K
  let g := shiftedKernel G α k hk1 hkK
  let g' := shiftedKernelDeriv G α k hk1 hkK
  let Ai := alikhanovA G α k i hk1 hkK hi1 (Nat.le_of_succ_le hik)
  let Bi := alikhanovB G α k i hk1 hkK hi1 hik
  let ΔD := alikhanovKernel G α k (i + 1) hk1 hkK (Nat.le_add_left 1 i) hik -
    alikhanovKernel G α k i hk1 hkK hi1 (Nat.le_of_succ_le hik)
  have ha0 : 0 ≤ a := G.timeLevel_nonneg _ _
  have hab : a < b := G.timeLevel_strictMono _ _ (Nat.sub_lt hi1 Nat.zero_lt_one)
  have hb0 : 0 < b := ha0.trans_lt hab
  have hbc : b < c := G.timeLevel_strictMono _ _ (Nat.lt_succ_self i)
  have hcT : c ≤ T := G.timeLevel_le_T _ _
  have hbT : b ≤ T := hbc.le.trans hcT
  have hτi_pos : 0 < τi := G.localStep_pos i hi1 hiK
  have hτi1_pos : 0 < τi1 := G.localStep_pos (i + 1) (Nat.le_add_left 1 i) hi1K
  have hρi_pos : 0 < ρi := G.stepRatio_pos i hi1 hi1K
  have hτi_eq : τi = b - a := G.localStep_def i hi1 hiK
  have hτi1_eq : τi1 = c - b := by
    simpa only [Nat.add_sub_cancel] using G.localStep_def (i + 1) (Nat.le_add_left 1 i) hi1K
  have hρi_eq : ρi = τi / τi1 := G.stepRatio_def i hi1 hi1K
  have hik_lt : i < k := Nat.lt_of_succ_le hik
  have hbt : b < G.shiftedTimeLevel (offsetParam α) k hk1 hkK :=
    timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK hik_lt
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_shiftedKernel G α k hk1 hkK hbt
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  have hg'_cont : ContinuousOn g' (Icc a b) := continuousOn_shiftedKernelDeriv G α k hk1 hkK hbt
  have hdom_ab : IntegrableOn (fun ξ ↦ (ξ - a) ^ 2 * |v3 ξ|) (Ioo a b) :=
    integrableOn_sub_sq_mul_abs ha0 hab.le hbT hv3_cont hv3_int
  have hdom_ab_int : IntervalIntegrable (fun ξ ↦ (ξ - a) ^ 2 * |v3 ξ|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hdom_ab
  have hv3_ab_int : IntervalIntegrable (fun ξ ↦ (ξ - a) ^ 2 * v3 ξ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    refine hdom_ab.mono' (((Continuous.continuousOn (by fun_prop)).mul
      (hv3_cont.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha0 hbT)))).aestronglyMeasurable
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hv3_bc_cont : ContinuousOn v3 (Icc b c) :=
    hv3_cont.mono fun ξ hξ ↦ ⟨hb0.trans_le hξ.1, hξ.2.trans hcT⟩
  have hdom_bc_int : IntervalIntegrable (fun ξ ↦ (c - ξ) ^ 2 * |v3 ξ|) volume b c :=
    ((Continuous.continuousOn (by fun_prop)).mul hv3_bc_cont.abs).intervalIntegrable_of_Icc hbc.le
  have hv3_bc_int : IntervalIntegrable (fun ξ ↦ (c - ξ) ^ 2 * v3 ξ) volume b c :=
    ((Continuous.continuousOn (by fun_prop)).mul hv3_bc_cont).intervalIntegrable_of_Icc hbc.le
  let IL : ℝ := ∫ ξ in a..b, (ξ - a) ^ 2 * v3 ξ
  let IR : ℝ := ∫ ξ in b..c, (c - ξ) ^ 2 * v3 ξ
  have hIL_eq : v b - v a = v' b * τi - (1 / 2 : ℝ) * v'' b * τi ^ 2 + (1 / 2 : ℝ) * IL := by
    rw [taylor2_left_val ha0 hab hbT hv_cont hv1 hv2 hv3 hv3_cont hv3_int, hτi_eq]; ring
  have hIR_eq : v c - v b = v' b * τi1 + (1 / 2 : ℝ) * v'' b * τi1 ^ 2 + (1 / 2 : ℝ) * IR := by
    rw [taylor2_right_val hb0 hbc.le hcT hv1 hv2 hv3 hv3_cont, hτi1_eq]; ring
  have hbd_i : backwardDiff vGrid i = v b - v a := by
    dsimp only [a, b, vGrid]
    simp only [backwardDiff_def, him1K, hiK, ↓reduceDIte]
  have hbd_i1 : backwardDiff vGrid (i + 1) = v c - v b := by
    dsimp only [b, c, vGrid]
    simp only [backwardDiff_def, hi1K, Nat.add_sub_cancel, hiK, ↓reduceDIte]
  have hdiff1 : backwardDiff vGrid i / τi =
      v' b - (1 / 2 : ℝ) * v'' b * τi + (1 / (2 * τi)) * IL := by
    rw [hbd_i, hIL_eq]; field_simp [hτi_pos.ne']
  have hdiff2 : ρi * backwardDiff vGrid (i + 1) - backwardDiff vGrid i =
      (1 / 2 : ℝ) * v'' b * (τi * (τi + τi1)) + ((ρi / 2) * IR - (1 / 2 : ℝ) * IL) := by
    rw [hbd_i, hbd_i1, hIL_eq, hIR_eq, hρi_eq]; field_simp [hτi1_pos.ne']; ring
  let wQuad : ℝ → ℝ := fun s ↦ 2 * (s - (a + b) / 2) / (τi * (τi + τi1))
  have hwQuad_eq : ∀ s : ℝ, quadInterpDeriv G vGrid i hi1 hi1K s =
      (v' b - (1 / 2 : ℝ) * v'' b * τi + (1 / (2 * τi)) * IL) +
        wQuad s * ((1 / 2 : ℝ) * v'' b * (τi * (τi + τi1)) +
          ((ρi / 2) * IR - (1 / 2 : ℝ) * IL)) := fun s ↦ by
    rw [quadInterpDeriv_def]; simp only [a, b, τi, τi1, ρi, wQuad, hdiff1, hdiff2]
  have hwQuad_cont : Continuous wQuad := by dsimp only [wQuad]; fun_prop
  have hK_ub : ∀ ξ ∈ Ioo a b, ∫ s in Ioo a (min ξ b), g s * (ξ - s) ≤ g b * (ξ - a) ^ 2 := by
    intro ξ hξ
    rw [min_eq_left hξ.2.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hξ.1.le]
    have hmono : ∫ s in a..ξ, g s * (ξ - s) ≤ ∫ s in a..ξ, g b * (ξ - s) := by
      refine intervalIntegral.integral_mono_on hξ.1.le
        ((hg_cont.mono (Icc_subset_Icc_right hξ.2.le)).intervalIntegrable_of_Icc hξ.1.le
          |>.mul_continuousOn (Continuous.continuousOn (by fun_prop)))
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right
        ((shiftedKernel_strictMonoOn_Iio G hα0 hα1 k hk1 hkK).monotoneOn
          ((hs.2.trans_lt hξ.2).trans hbt) hbt (hs.2.trans hξ.2.le))
        (sub_nonneg.mpr hs.2)
    have hlin : ∫ s in a..ξ, g b * (ξ - s) = g b * ((ξ - a) ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_neg_sub_sq_div_two ξ s)
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; ring
    rw [hlin] at hmono
    have hgb_nn : 0 ≤ g b := shiftedKernel_nonneg G hα1 k hk1 hkK hbt.le
    nlinarith [sq_nonneg (ξ - a)]
  have hfub := fubini_triangle_integral (g := g) (v3 := v3) hab le_rfl
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hg_int).aestronglyMeasurable
    (fun s hs ↦ shiftedKernel_nonneg G hα1 k hk1 hkK (hs.2.le.trans hbt.le))
    (hv3_cont.mono fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans hbT⟩) hdom_ab
    (fun ξ hξ ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_min hξ.1.le hab.le)).mp
      (((hg_cont.mono (Icc_subset_Icc_right (min_le_right _ _))).mul
        (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦ ξ - s)))
        |>.intervalIntegrable_of_Icc (le_min hξ.1.le hab.le))) hK_ub
  have hAi_int : ∫ s in a..b, g s * (1 / (2 * τi)) = (1 / 2 : ℝ) * Ai := by
    rw [intervalIntegral.integral_mul_const]
    dsimp only [Ai, τi, g, a, b]
    rw [alikhanovA_eq_integral_of_lt G hα1 k i hk1 hkK hi1 hik_lt]
    field_simp [hτi_pos.ne']
  have hBi_int : ∫ s in a..b, g s * wQuad s = Bi := by
    dsimp only [Bi, wQuad, τi, τi1, a, b]; rw [alikhanovB_def]
    rw [show (fun s ↦ g s * (2 * (s - (a + b) / 2) / (τi * (τi + τi1)))) =
        fun s ↦ (2 / (τi * (τi + τi1))) * ((s - (a + b) / 2) * g s) by ext s; ring,
      intervalIntegral.integral_const_mul]
  have hIR_deriv_int : IntervalIntegrable (fun s ↦ (b - s) * g' s) volume a b :=
    ((Continuous.continuousOn (by fun_prop)).mul hg'_cont).intervalIntegrable_of_Icc hab.le
  let I_R : ℝ := (1 / τi) * ∫ s in a..b, (b - s) * g' s
  have hAi_eq : Ai = g a + I_R := alikhanovA_eq_add_deriv_integral G hα1 k i hk1 hkK hi1 hik_lt
  let P0 : ℝ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * ∫ s in a..ξ, (ξ - s) ^ 2 * g' s
  let K0 : ℝ → ℝ := fun ξ ↦ P0 ξ - (1 / 2 : ℝ) * (I_R - Bi) * (ξ - a) ^ 2
  have hP0_eq : ∀ ξ ∈ Ioo a b, ∫ s in a..(min ξ b), g s * (ξ - s) =
      (1 / 2 : ℝ) * g a * (ξ - a) ^ 2 + P0 ξ := fun ξ hξ ↦ by
    rw [min_eq_left hξ.2.le]
    exact integral_shiftedKernel_mul_sub_eq G α k hk1 hkK hξ.1.le hξ.2.le hbt
  have hI_split :
      ∫ s in a..b, g s * (v' s - quadInterpDeriv G vGrid i hi1 hi1K s) =
        (∫ ξ in a..b, K0 ξ * v3 ξ) - ((1 / 2 : ℝ) * ρi * Bi) * IR := by
    have h1 : (∫ s in a..b, g s * (v' s - quadInterpDeriv G vGrid i hi1 hi1K s)) =
        ∫ s in a..b, (g s * ∫ ξ in s..b, (ξ - s) * v3 ξ) -
          (g s * (1 / (2 * τi)) * IL + g s * wQuad s * ((ρi / 2) * IR - (1 / 2 : ℝ) * IL)) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [taylor2_left_deriv (ha0.trans_lt hs.1) hs.2.le hbT hv2 hv3 hv3_cont, hwQuad_eq]
      have hwb : g s * (v'' b * (s - b)) -
          g s * (-(1 / 2 : ℝ) * v'' b * τi +
            wQuad s * ((1 / 2 : ℝ) * v'' b * (τi * (τi + τi1)))) = 0 := by
        dsimp only [wQuad]; rw [hτi_eq]; field_simp [hτi_pos.ne', (add_pos hτi_pos hτi1_pos).ne']
        ring
      linear_combination hwb
    have hiA : IntervalIntegrable (fun s ↦ g s * (1 / (2 * τi)) * IL) volume a b :=
      ((hg_int.mul_const _).mul_const _)
    have hiB : IntervalIntegrable (fun s ↦ g s * wQuad s * ((ρi / 2) * IR - (1 / 2 : ℝ) * IL))
        volume a b :=
      ((hg_int.mul_continuousOn hwQuad_cont.continuousOn).mul_const _)
    have hA_mul : ∫ s in a..b, g s * (1 / (2 * τi)) * IL = ((1 / 2 : ℝ) * Ai) * IL := by
      rw [intervalIntegral.integral_mul_const, hAi_int]
    have hB_mul : ∫ s in a..b, g s * wQuad s * ((ρi / 2) * IR - (1 / 2 : ℝ) * IL) =
        Bi * ((ρi / 2) * IR - (1 / 2 : ℝ) * IL) := by
      rw [intervalIntegral.integral_mul_const, hBi_int]
    rw [h1, intervalIntegral.integral_sub hfub.1 (hiA.add hiB),
      intervalIntegral.integral_add hiA hiB, hA_mul, hB_mul, hfub.2.2]
    have hsub_K0 :
        (∫ ξ in a..b, (∫ s in a..(min ξ b), g s * (ξ - s)) * v3 ξ) -
          ((1 / 2 : ℝ) * (Ai - Bi)) * IL =
          ∫ ξ in a..b, K0 ξ * v3 ξ := by
      have hi_lin : IntervalIntegrable
          (fun ξ ↦ ((1 / 2 : ℝ) * (Ai - Bi) * (ξ - a) ^ 2) * v3 ξ) volume a b := by
        simpa [mul_assoc] using hv3_ab_int.const_mul ((1 / 2 : ℝ) * (Ai - Bi))
      have hcl : (1 / 2 : ℝ) * (Ai - Bi) * IL =
          ∫ ξ in a..b, ((1 / 2 : ℝ) * (Ai - Bi) * (ξ - a) ^ 2) * v3 ξ := by
        dsimp only [IL]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcl, ← intervalIntegral.integral_sub hfub.2.1 hi_lin,
        intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
      rw [hP0_eq ξ hξ, hAi_eq]; dsimp only [K0]; ring
    linear_combination hsub_K0
  have hK0_bd : ∀ ξ ∈ Ioo a b, |K0 ξ| ≤ (1 / 2 : ℝ) * (I_R + Bi) * (ξ - a) ^ 2 := fun ξ hξ ↦ by
    have hP_nn : 0 ≤ P0 ξ := mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hξ.1.le fun s hs ↦ mul_nonneg (sq_nonneg _)
        (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK ((hs.2.trans_lt hξ.2).trans hbt)).le)
    have hP_le : P0 ξ ≤ (1 / 2 : ℝ) * I_R * (ξ - a) ^ 2 := by
      have hint_lhs : IntervalIntegrable (fun s ↦ (ξ - s) ^ 2 * g' s) volume a ξ :=
        ((Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦ (ξ - s) ^ 2)).mul
          (hg'_cont.mono (Icc_subset_Icc_right hξ.2.le))).intervalIntegrable_of_Icc hξ.1.le
      have hint_rhs :
          IntervalIntegrable (fun s ↦ ((ξ - a) ^ 2 / τi) * ((b - s) * g' s)) volume a ξ :=
        (((Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦ b - s)).mul
          (hg'_cont.mono (Icc_subset_Icc_right hξ.2.le))).intervalIntegrable_of_Icc
          hξ.1.le).const_mul _
      have hint_mono : ∫ s in a..ξ, (ξ - s) ^ 2 * g' s ≤
          ∫ s in a..ξ, ((ξ - a) ^ 2 / τi) * ((b - s) * g' s) := by
        refine intervalIntegral.integral_mono_on hξ.1.le hint_lhs hint_rhs fun s hs ↦ ?_
        have hg's_nn : 0 ≤ g' s :=
          (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK ((hs.2.trans_lt hξ.2).trans hbt)).le
        have hcross : (ξ - s) * (b - a) ≤ (b - s) * (ξ - a) := by
          nlinarith [hs.1, hξ.2]
        have hsq : (ξ - s) ^ 2 * τi ≤ (b - s) * (ξ - a) ^ 2 := by
          rw [hτi_eq]
          calc (ξ - s) ^ 2 * (b - a) = (ξ - s) * ((ξ - s) * (b - a)) := by ring
            _ ≤ (ξ - a) * ((b - s) * (ξ - a)) :=
                mul_le_mul (by linarith [hs.1]) hcross (mul_nonneg (by linarith [hs.2])
                  (by linarith [hab])) (by linarith [hξ.1])
            _ = (b - s) * (ξ - a) ^ 2 := by ring
        have hsq_div : (ξ - s) ^ 2 ≤ ((ξ - a) ^ 2 / τi) * (b - s) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hτi_pos]; linarith
        calc (ξ - s) ^ 2 * g' s ≤ (((ξ - a) ^ 2 / τi) * (b - s)) * g' s :=
              mul_le_mul_of_nonneg_right hsq_div hg's_nn
          _ = ((ξ - a) ^ 2 / τi) * ((b - s) * g' s) := by ring
      have hint_ext : ∫ s in a..ξ, (b - s) * g' s ≤ ∫ s in a..b, (b - s) * g' s :=
        intervalIntegral.integral_mono_interval le_rfl hξ.1.le hξ.2.le
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact mul_nonneg (sub_nonneg.mpr hs.2)
                (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hs.2.trans_lt hbt)).le)
          hIR_deriv_int
      rw [intervalIntegral.integral_const_mul] at hint_mono
      have hmul := mul_le_mul_of_nonneg_left hint_ext (div_nonneg (sq_nonneg (ξ - a)) hτi_pos.le)
      have hP' := (mul_le_mul_of_nonneg_left (hint_mono.trans hmul) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      dsimp only [P0, I_R]; exact hP'.trans_eq (by ring)
    have hBi_nn : 0 ≤ Bi := (alikhanovB_pos G hα0 hα1 k i hk1 hkK hi1 hik).le
    have hIR_nn : 0 ≤ I_R := mul_nonneg (one_div_pos.mpr hτi_pos).le
      (intervalIntegral.integral_nonneg hab.le fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.2)
        (shiftedKernelDeriv_pos G hα0 hα1 k hk1 hkK (hs.2.trans_lt hbt)).le)
    have h1 : 0 ≤ (1 / 2 : ℝ) * I_R * (ξ - a) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * Bi * (ξ - a) ^ 2 := by positivity
    dsimp only [K0]; rw [abs_le]; constructor <;> linarith
  have hΔD_pos : 0 < ΔD :=
    sub_pos.mpr (alikhanovKernel_strictMono_step hM1 hα0 hα1 k i hk1 hkK hi1 hik)
  have hDiff_bd : (1 / 2 : ℝ) * (I_R + Bi) ≤ (5 / 2 : ℝ) * ΔD := by
    have hstep :=
      stepRatio_add_one_mul_alikhanovB_add_deriv_lt_diff hM1 hα0 hα1 k i hk1 hkK hi1 hik
    change (1 + ρi) * Bi + (11 / 20 : ℝ) * (1 / τi) * ∫ s in a..b, (b - s) * g' s < ΔD at hstep
    rw [mul_assoc (11 / 20 : ℝ) (1 / τi)] at hstep
    change (1 + ρi) * Bi + (11 / 20 : ℝ) * I_R < ΔD at hstep
    have hBi_pos : 0 < Bi := alikhanovB_pos G hα0 hα1 k i hk1 hkK hi1 hik
    have hBi_le : (11 / 20 : ℝ) * Bi ≤ (1 + ρi) * Bi :=
      mul_le_mul_of_nonneg_right (by linarith only [hρi_pos]) hBi_pos.le
    have hsum_lt : (11 / 20 : ℝ) * (I_R + Bi) < ΔD := by
      linarith only [hstep, hBi_le]
    linarith only [hsum_lt, hΔD_pos]
  have hR_bd : (1 / 2 : ℝ) * ρi * Bi ≤ (5 / 2 : ℝ) * (ρi / (1 + ρi)) * ΔD := by
    have hstep := stepRatio_mul_alikhanovB_lt_frac_diff hM1 hα0 hα1 k i hk1 hkK hi1 hik
    change ρi * Bi < (ρi / (1 + ρi)) * ΔD at hstep
    have hfrac_nn : 0 ≤ ρi / (1 + ρi) := div_nonneg hρi_pos.le (by linarith only [hρi_pos])
    have h0 : 0 ≤ (ρi / (1 + ρi)) * ΔD := mul_nonneg hfrac_nn hΔD_pos.le
    linarith only [hstep, h0]
  have hAB_int : |∫ ξ in a..b, K0 ξ * v3 ξ| ≤
      (1 / 2 : ℝ) * (I_R + Bi) * ∫ ξ in a..b, (ξ - a) ^ 2 * |v3 ξ| := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hdom_ab.const_mul ((1 / 2 : ℝ) * (I_R + Bi))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hK0_bd ξ hξ) (abs_nonneg _)).trans_eq (by ring)
  have hBC_int : |((1 / 2 : ℝ) * ρi * Bi) * IR| ≤
      (1 / 2 : ℝ) * ρi * Bi * ∫ ξ in b..c, (c - ξ) ^ 2 * |v3 ξ| := by
    have hBi_nn := (alikhanovB_pos G hα0 hα1 k i hk1 hkK hi1 hik).le
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hbc.le (ae_of_all _ fun ξ _ ↦ ?_)
      hdom_bc_int
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hIL_nn : 0 ≤ ∫ ξ in a..b, (ξ - a) ^ 2 * |v3 ξ| :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
  have hIR_nn : 0 ≤ ∫ ξ in b..c, (c - ξ) ^ 2 * |v3 ξ| :=
    intervalIntegral.integral_nonneg hbc.le fun _ _ ↦ by positivity
  rw [hI_split, peanoHisRefined_def]
  calc |(∫ ξ in a..b, K0 ξ * v3 ξ) - ((1 / 2 : ℝ) * ρi * Bi) * IR|
      ≤ |∫ ξ in a..b, K0 ξ * v3 ξ| + |((1 / 2 : ℝ) * ρi * Bi) * IR| := abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * (I_R + Bi) * (∫ ξ in a..b, (ξ - a) ^ 2 * |v3 ξ|) +
          ((1 / 2 : ℝ) * ρi * Bi) * ∫ ξ in b..c, (c - ξ) ^ 2 * |v3 ξ| := add_le_add hAB_int hBC_int
    _ ≤ (5 / 2 : ℝ) * ΔD * (∫ ξ in a..b, (ξ - a) ^ 2 * |v3 ξ|) +
          (5 / 2 : ℝ) * (ρi / (1 + ρi)) * ΔD * ∫ ξ in b..c, (c - ξ) ^ 2 * |v3 ξ| :=
        add_le_add (mul_le_mul_of_nonneg_right hDiff_bd hIL_nn)
          (mul_le_mul_of_nonneg_right hR_bd hIR_nn)
    _ = _ := by simp only [a, b, c, ρi]; ring

/-- History Peano consistency bound (unrefined form): under the hypotheses of
`peano_history_bound_refined`,
$\bigl|\int_{t_{i-1}}^{t_i} \omega_{1-\alpha}(t_{k-\theta} - s)
(v'(s) - (\mathcal{Q}_{2,i} v)'(s))\,\mathrm{d}s\bigr| \le
(\mathcal{D}^{(k-i-1,k)} - \mathcal{D}^{(k-i,k)}) \mathcal{G}_{\mathrm{his}}^i[v''']$. -/
theorem peano_history_bound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v v' v'' v3 : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T)
    (k i : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hi1 : 1 ≤ i) (hik : i + 1 ≤ k) :
    let hiK : i ≤ K := (Nat.le_of_succ_le hik).trans hkK
    let him1K : i - 1 ≤ K := (Nat.sub_le i 1).trans hiK
    let vGrid : ℕ → ℝ := fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0
    |∫ s in (G.timeLevel (i - 1) him1K)..(G.timeLevel i hiK),
        shiftedKernel G α k hk1 hkK s *
          (v' s - quadInterpDeriv G vGrid i hi1 (hik.trans hkK) s)| ≤
      (alikhanovKernel G α k (i + 1) hk1 hkK (Nat.le_add_left 1 i) hik -
        alikhanovKernel G α k i hk1 hkK hi1 (Nat.le_of_succ_le hik)) *
        peanoHisBound G v3 i hi1 (hik.trans hkK) := by
  have h1 := peano_history_bound_refined G hM1 hα0 hα1 hv_cont hv1 hv2 hv3 hv3_cont hv3_int
    k i hk1 hkK hi1 hik
  have h2 := peanoHisRefined_le_peanoHisBound G v3 i hi1 (hik.trans hkK)
  have hΔ_pos :=
    sub_pos.mpr (alikhanovKernel_strictMono_step hM1 hα0 hα1 k i hk1 hkK hi1 hik)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hΔ_pos.le)

end HistoryPeano

/-! ### 2. Caputo Derivative Integral Form and SOE Quadrature Truncation Bound -/

section CaputoAndSOE

/-- Interval integrability of $\omega_{1-\alpha}(t - s) v'(s)$ on $[0, t]$ for $0 < t \le T$
under $v \in C^3((0, T])$ and $\int_0^T s^2 |v'''(s)|\,\mathrm{d}s < \infty$. -/
theorem intervalIntegrable_rlKernel_mul_deriv_of_v3 {T t : ℝ} {α : ℝ}
    (hα1 : α < 1) (ht0 : 0 < t) (htT : t ≤ T) {v' v'' v3 : ℝ → ℝ}
    (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T) :
    IntervalIntegrable (fun s ↦ rlKernel (1 - α) (t - s) * v' s) volume 0 t := by
  have hT : 0 < T := ht0.trans_le htT
  have hint_abs := intervalIntegrable_abs_deriv_of_v3 hT hv2 hv3 hv3_cont hv3_int
  have hv'_meas : AEStronglyMeasurable v' (volume.restrict (Ioo 0 (t / 2))) := by
    have hv'_cont : ContinuousOn v' (Ioo 0 (t / 2)) := fun s hs ↦
      (hv2 s ⟨hs.1, hs.2.le.trans (by linarith)⟩).continuousAt.continuousWithinAt
    exact hv'_cont.aestronglyMeasurable measurableSet_Ioo
  have h1 : IntervalIntegrable (fun s ↦ rlKernel (1 - α) (t - s) * v' s) volume 0 (t / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    have hdom_v' : IntegrableOn (fun s ↦ |v' s|) (Ioo 0 (t / 2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hint_abs).mono_set
        (Ioo_subset_Ioo_right (by linarith))
    have hg_cont : ContinuousOn (fun s ↦ rlKernel (1 - α) (t - s)) (Ioo 0 (t / 2)) := by
      refine ContinuousOn.div_const ((continuousOn_const.sub continuousOn_id).rpow_const
        fun s (hs : s ∈ Ioo 0 (t / 2)) ↦ Or.inl (sub_pos.mpr (hs.2.trans (by linarith))).ne') _
    let Cg : ℝ := max (rlKernel (1 - α) (t / 2)) (rlKernel (1 - α) t)
    refine (hdom_v'.const_mul Cg).mono'
      ((hg_cont.aestronglyMeasurable measurableSet_Ioo).mul hv'_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts_pos : 0 < t - s := sub_pos.mpr (hs.2.trans (by linarith))
    have hts_ge : t / 2 ≤ t - s := by linarith [hs.2]
    have hts_le : t - s ≤ t := by linarith [hs.1]
    have hg_le : rlKernel (1 - α) (t - s) ≤ Cg := by
      have hG_nn : 0 ≤ Real.Gamma (1 - α) := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
      rcases le_or_gt α 0 with hα_le | hα_pos
      · refine le_trans ?_ (le_max_right _ _)
        simp only [rlKernel_def, show (1 - α : ℝ) - 1 = -α by ring]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hts_pos.le hts_le (by linarith)) hG_nn
      · refine le_trans ?_ (le_max_left _ _)
        simp only [rlKernel_def, show (1 - α : ℝ) - 1 = -α by ring]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) hts_ge (by linarith)) hG_nn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (rlKernel_nonneg (sub_pos.mpr hα1).le hts_pos.le)]
    exact (mul_le_mul_of_nonneg_right hg_le (abs_nonneg _)).trans_eq (by ring)
  have h2 : IntervalIntegrable (fun s ↦ rlKernel (1 - α) (t - s) * v' s) volume (t / 2) t := by
    have hv'_cont : ContinuousOn v' (uIcc (t / 2) t) := by
      rw [uIcc_of_le (by linarith)]
      exact fun s hs ↦ (hv2 s ⟨lt_of_lt_of_le (by positivity) hs.1, hs.2.trans htT⟩)
        |>.continuousAt.continuousWithinAt
    exact (intervalIntegrable_rlKernel_sub hα1 (by linarith) le_rfl).mul_continuousOn hv'_cont
  exact h1.trans h2

private lemma integral_piecewise_grid_split {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα1 : α < 1) {f : ℝ → ℝ}
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hf : IntervalIntegrable f volume 0 (G.shiftedTimeLevel (offsetParam α) k hk1 hkK)) :
    ∫ s in (0 : ℝ)..(G.shiftedTimeLevel (offsetParam α) k hk1 hkK), f s =
      (∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK), f s) +
        ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ s in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            f s := by
  classical
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hkm1K : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  have ht0 : 0 ≤ G.timeLevel (k - 1) hkm1K := G.timeLevel_nonneg _ _
  have hlt : G.timeLevel (k - 1) hkm1K ≤ tStar :=
    (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK
      (offsetParam_lt_one hα1)).le
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ tStar → IntervalIntegrable f volume a b :=
    fun ha hab hbt ↦ hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ht0.trans hlt)]; exact Icc_subset_Icc ha hbt)
  have hpref : ∀ j (hj : j ≤ k - 1),
      ∑ m ∈ (Finset.Icc 1 j).attach,
        ∫ s in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans (hj.trans hkm1K |>.trans'
            (Finset.mem_Icc.mp m.2).2)))..
          (G.timeLevel m.1 ((Finset.mem_Icc.mp m.2).2.trans (hj.trans hkm1K))), f s =
        ∫ s in (0 : ℝ)..(G.timeLevel j (hj.trans hkm1K)), f s := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [G.timeLevel_zero, intervalIntegral.integral_same, Finset.sum_eq_zero]
      intro m; exfalso; have := Finset.mem_Icc.mp m.2; omega
    | succ r ih =>
      intro hr
      let F : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ r + 1 then
        ∫ s in (G.timeLevel (m - 1) ((Nat.sub_le m 1).trans ((hm.2.trans hr).trans hkm1K)))..
          (G.timeLevel m ((hm.2.trans hr).trans hkm1K)), f s else 0
      have hsum_eq : (∑ m ∈ (Finset.Icc 1 (r + 1)).attach,
          ∫ s in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans (hr.trans hkm1K |>.trans'
              (Finset.mem_Icc.mp m.2).2)))..
            (G.timeLevel m.1 ((Finset.mem_Icc.mp m.2).2.trans (hr.trans hkm1K))), f s) =
          (∑ m ∈ Finset.Icc 1 r, F m) + F (r + 1) := by
        rw [← Finset.sum_Icc_succ_top (Nat.le_add_left 1 r),
          ← Finset.sum_attach (Finset.Icc 1 (r + 1)) F]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm := Finset.mem_Icc.mp m.2
        simp only [F, hm.1, hm.2, and_self, ↓reduceDIte]
      have hr_le : r ≤ k - 1 := Nat.le_of_succ_le hr
      have hih : ∑ m ∈ Finset.Icc 1 r, F m =
          ∫ s in (0 : ℝ)..(G.timeLevel r (hr_le.trans hkm1K)), f s := by
        rw [← ih hr_le, ← Finset.sum_attach (Finset.Icc 1 r) F]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm := Finset.mem_Icc.mp m.2
        simp only [F, hm.1, Nat.le_succ_of_le hm.2, and_self, ↓reduceDIte]
      have hlast : F (r + 1) =
          ∫ s in (G.timeLevel r (hr_le.trans hkm1K))..(G.timeLevel (r + 1) (hr.trans hkm1K)),
            f s := by
        simp only [F, Nat.le_add_left 1 r, le_rfl, and_self, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hsum_eq, hih, hlast]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (G.timeLevel_nonneg _ _)
          ((G.timeLevel_mono _ hkm1K hr_le).trans hlt))
        (hint_sub (G.timeLevel_nonneg _ _) (G.timeLevel_mono _ _ (Nat.le_succ r))
          ((G.timeLevel_mono _ hkm1K hr).trans hlt))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub le_rfl ht0 hlt) (hint_sub ht0 hlt le_rfl)
  rw [← hsplit, hpref (k - 1) le_rfl, add_comm]

/-- Exact piecewise integral decomposition of `MeasureTheory.caputoDeriv α 0 v t_{k-θ}` over the
local step $[t_{k-1}, t_{k-\theta}]$ and the history subintervals $[t_{m-1}, t_m]$
($1 \le m \le k - 1$). -/
theorem caputoDeriv_eq_integral_of_v3 {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {v v' v'' v3 : ℝ → ℝ}
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv2 : ∀ s ∈ Ioc 0 T, HasDerivAt v' (v'' s) s)
    (hv3 : ∀ s ∈ Ioc 0 T, HasDerivAt v'' (v3 s) s)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    MeasureTheory.caputoDeriv α 0 v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) =
      (∫ s in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
          shiftedKernel G α k hk1 hkK s * v' s) +
        ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ s in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            shiftedKernel G α k hk1 hkK s * v' s := by
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have ht0 : 0 < tStar :=
    G.shiftedTimeLevel_pos (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)
  have htT : tStar ≤ T :=
    (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)).le.trans
      (G.timeLevel_le_T k hkK)
  have hint := intervalIntegrable_rlKernel_mul_deriv_of_v3 hα1 ht0 htT hv2 hv3 hv3_cont hv3_int
  have hcap : MeasureTheory.caputoDeriv α 0 v tStar =
      ∫ s in (0 : ℝ)..tStar, shiftedKernel G α k hk1 hkK s * v' s := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, (hv1 s ⟨hs.1, hs.2.le.trans htT⟩).deriv, shiftedKernel_def, rlKernel_def]
  rw [hcap]
  exact integral_piecewise_grid_split G hα1 k hk1 hkK hint


end CaputoAndSOE

end

end Papers.arxiv_2605_01305
