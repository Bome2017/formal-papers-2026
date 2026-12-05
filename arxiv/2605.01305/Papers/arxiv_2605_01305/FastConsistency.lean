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

public import Papers.arxiv_2605_01305.HistoryPeano

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Alikhanov Consistency Analysis (Lemma 2.3)

Formalization of the SOE quadrature truncation error estimate and the local and global fast
Alikhanov consistency bounds of Lemma 2.3 (`\label{lemma23}`) from Section 2.2.3 of Himanshu Kumar
Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for
Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>).

## Main declarations

* **SOE quadrature truncation bound**:
  `Papers.«arxiv-2605.01305».fastAlikhanovCaputo_soeError_bound`.
* **Repaired Lemma 2.3 (`\label{lemma23}`) — local and global fast consistency bounds**:
  `Papers.«arxiv-2605.01305».lemma23_local_refined`,
  `Papers.«arxiv-2605.01305».lemma23_local`,
  `Papers.«arxiv-2605.01305».lemma23_global_refined`,
  `Papers.«arxiv-2605.01305».lemma23_global`, and non-vacuity benchmark witness
  `Papers.«arxiv-2605.01305».fastAlikhanov_benchmark_witness`.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3, Lemma 3
  (lines 511–538).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-! ### 1. SOE Quadrature Truncation Bound -/

section CaputoAndSOE

private lemma intervalIntegrable_v'_of_bd {T υ Cv : ℝ} (hT : 0 < T) (hυ0 : 0 < υ)
    {v' : ℝ → ℝ} (hv'_cont : ContinuousOn v' (Ioc 0 T))
    (hv'_bd : ∀ s ∈ Ioc 0 T, |v' s| ≤ Cv * (1 + s ^ (υ - 1))) :
    IntervalIntegrable v' volume 0 T ∧ IntervalIntegrable (fun s ↦ |v' s|) volume 0 T := by
  have hdom : IntervalIntegrable (fun s : ℝ ↦ Cv * (1 + s ^ (υ - 1))) volume 0 T :=
    (intervalIntegrable_const.add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul Cv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hdom
  have hi_abs : IntegrableOn (fun s ↦ |v' s|) (Ioc 0 T) :=
    hdom.mono' (hv'_cont.abs.aestronglyMeasurable measurableSet_Ioc) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_abs]
      exact hv'_bd s hs)
  have hi_v' : IntegrableOn v' (Ioc 0 T) :=
    hi_abs.mono' (hv'_cont.aestronglyMeasurable measurableSet_Ioc) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs])
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hi_v',
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hi_abs⟩

private lemma integral_abs_v'_le {T b υ Cv : ℝ} (hT : 0 < T) (hb0 : 0 ≤ b) (hbT : b ≤ T)
    (hυ0 : 0 < υ) {v' : ℝ → ℝ} (hv'_cont : ContinuousOn v' (Ioc 0 T))
    (hv'_bd : ∀ s ∈ Ioc 0 T, |v' s| ≤ Cv * (1 + s ^ (υ - 1))) :
    ∫ s in (0 : ℝ)..b, |v' s| ≤ Cv * (b + b ^ υ / υ) := by
  have hdom : IntervalIntegrable (fun s : ℝ ↦ Cv * (1 + s ^ (υ - 1))) volume 0 b :=
    (intervalIntegrable_const.add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul Cv
  have hi_abs := (intervalIntegrable_v'_of_bd hT hυ0 hv'_cont hv'_bd).2.mono_set
    (by rw [uIcc_of_le hb0, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hbT)
  have hmono : ∫ s in (0 : ℝ)..b, |v' s| ≤ ∫ s in (0 : ℝ)..b, Cv * (1 + s ^ (υ - 1)) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hb0 hi_abs hdom fun s hs ↦
      hv'_bd s ⟨hs.1, hs.2.le.trans hbT⟩
  have heval : ∫ s in (0 : ℝ)..b, Cv * (1 + s ^ (υ - 1)) = Cv * (b + b ^ υ / υ) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hυ0.ne', sub_zero]
  exact hmono.trans_eq heval

private lemma v_sub_eq_integral_v' {T a b υ Cv : ℝ} (hT : 0 < T) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbT : b ≤ T) (hυ0 : 0 < υ) {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ s ∈ Ioc 0 T, HasDerivAt v (v' s) s)
    (hv'_cont : ContinuousOn v' (Ioc 0 T))
    (hv'_bd : ∀ s ∈ Ioc 0 T, |v' s| ≤ Cv * (1 + s ^ (υ - 1))) :
    v b - v a = ∫ s in a..b, v' s := by
  have hint_all := intervalIntegrable_v'_of_bd hT hυ0 hv'_cont hv'_bd
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · have hdom : IntegrableOn (fun s ↦ |v' s|) (Ioo 0 b) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hint_all.2).mono_set
          (Ioo_subset_Ioo_right hbT)
      let F : ℝ → ℝ → ℝ := fun δ s ↦ (Ioo δ b).indicator v' s
      have htend : Tendsto (fun δ ↦ ∫ s in Ioo 0 b, F δ s) (𝓝[>] (0 : ℝ))
          (𝓝 (∫ s in Ioo 0 b, v' s)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ |v' s|) ?_ ?_ hdom ?_
        · filter_upwards [self_mem_nhdsWithin] with δ _
          exact ((hv'_cont.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hbT)))
            |>.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioo
        · filter_upwards [self_mem_nhdsWithin] with δ _
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          by_cases hm : s ∈ Ioo δ b
          · simp [F, hm, Real.norm_eq_abs]
          · simp [F, hm, norm_zero]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hs.1] with δ hδ
          simp only [F, indicator_of_mem (show s ∈ Ioo δ b from ⟨hδ.2, hs.2⟩)]
      have hev : (fun δ ↦ v b - v δ) =ᶠ[𝓝[>] (0 : ℝ)] fun δ ↦ ∫ s in Ioo 0 b, F δ s := by
        filter_upwards [Ioo_mem_nhdsGT hab_lt] with δ hδ
        have hftc : ∫ s in δ..b, v' s = v b - v δ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ by
              rw [uIcc_of_le hδ.2.le] at hs
              exact hv1 s ⟨hδ.1.trans_le hs.1, hs.2.trans hbT⟩)
            (hint_all.1.mono_set (by
              rw [uIcc_of_le hδ.2.le, uIcc_of_le hT.le]; exact Icc_subset_Icc hδ.1.le hbT))
        rw [← hftc, intervalIntegral.integral_of_le hδ.2.le, integral_Ioc_eq_integral_Ioo]
        dsimp only [F]
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hδ.1.le)]
      have hlhs : Tendsto (fun δ ↦ v b - v δ) (𝓝[>] (0 : ℝ)) (𝓝 (v b - v 0)) :=
        tendsto_const_nhds.sub ((hv_cont 0 ⟨le_rfl, hT.le⟩).mono_left
          (nhdsWithin_le_iff.mpr
            (mem_of_superset (Ioo_mem_nhdsGT (hab_lt.trans_le hbT)) Ioo_subset_Icc_self)))
      rw [tendsto_nhds_unique (hlhs.congr' hev) htend,
        intervalIntegral.integral_of_le hab_lt.le, integral_Ioc_eq_integral_Ioo]
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [uIcc_of_le hab_lt.le] at hs
          exact hv1 s ⟨ha_pos.trans_le hs.1, hs.2.trans hbT⟩)
        (hint_all.1.mono_set (by
          rw [uIcc_of_le hab_lt.le, uIcc_of_le hT.le]; exact Icc_subset_Icc ha0 hbT))).symm

private lemma integral_abs_sub_mid {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, |s - (a + b) / 2| = (b - a) ^ 2 / 4 := by
  let c := (a + b) / 2
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have h1 : ∫ s in a..c, |s - c| = (c - a) ^ 2 / 2 := by
    have hcongr : ∫ s in a..c, |s - c| = ∫ s in a..c, c - s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hac] at hs
        exact (abs_of_nonpos (sub_nonpos.mpr hs.2)).trans (by ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_neg_sub_sq_div_two c s)
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; ring
  have h2 : ∫ s in c..b, |s - c| = (b - c) ^ 2 / 2 := by
    have hcongr : ∫ s in c..b, |s - c| = ∫ s in c..b, s - c :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hcb] at hs; exact abs_of_nonneg (sub_nonneg.mpr hs.1)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        have h := ((hasDerivAt_id s).sub_const c).pow 2
        simpa [Function.comp_def] using h.div_const 2)
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; ring
  have hsplit : ∫ s in a..b, |s - (a + b) / 2| =
      (∫ s in a..c, |s - c|) + ∫ s in c..b, |s - c| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ ↦ |s - c|) a c)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ ↦ |s - c|) c b)).symm
  rw [hsplit, h1, h2]
  dsimp [c]; ring

private lemma quadInterpDeriv_abs_integral_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (v : ℕ → ℝ) (m : ℕ) (hm1 : 1 ≤ m) (hmK : m + 1 ≤ K) :
    let hmle : m ≤ K := Nat.le_of_succ_le hmK
    let hmm1K : m - 1 ≤ K := (Nat.sub_le m 1).trans hmle
    ∫ ξ in (G.timeLevel (m - 1) hmm1K)..(G.timeLevel m hmle),
        |quadInterpDeriv G v m hm1 hmK ξ| ≤
      (3 / 2 : ℝ) * |backwardDiff v m| +
        (1 / 2 : ℝ) * G.stepRatio m hm1 hmK * |backwardDiff v (m + 1)| := by
  intro hmle hmm1K
  let a := G.timeLevel (m - 1) hmm1K
  let b := G.timeLevel m hmle
  let τm := G.localStep m hm1 hmle
  let τm1 := G.localStep (m + 1) (Nat.le_add_left 1 m) hmK
  let ρm := G.stepRatio m hm1 hmK
  let Δ := backwardDiff v m
  let Δ1 := backwardDiff v (m + 1)
  have hab : a ≤ b := G.timeLevel_mono hmm1K hmle (Nat.sub_le m 1)
  have hτm_pos : 0 < τm := G.localStep_pos m hm1 hmle
  have hτm1_pos : 0 < τm1 := G.localStep_pos (m + 1) (Nat.le_add_left 1 m) hmK
  have hρm_pos : 0 < ρm := G.stepRatio_pos m hm1 hmK
  have hτm_eq : b - a = τm := (G.localStep_def m hm1 hmle).symm
  have hw_nn : ∀ ξ : ℝ, 0 ≤ |ξ - (a + b) / 2| := fun _ ↦ abs_nonneg _
  have hpt : ∀ ξ : ℝ, |quadInterpDeriv G v m hm1 hmK ξ| ≤
      |Δ| / τm + (2 / (τm * (τm + τm1))) * (ρm * |Δ1| + |Δ|) * |ξ - (a + b) / 2| := fun ξ ↦ by
    rw [quadInterpDeriv_def]
    dsimp only [a, b, τm, τm1, ρm, Δ, Δ1]
    have h1 := abs_add_le (backwardDiff v m / G.localStep m hm1 hmle)
      ((2 * (ξ - (G.timeLevel (m - 1) hmm1K + G.timeLevel m hmle) / 2) /
          (G.localStep m hm1 hmle *
            (G.localStep m hm1 hmle + G.localStep (m + 1) (Nat.le_add_left 1 m) hmK))) *
        (G.stepRatio m hm1 hmK * backwardDiff v (m + 1) - backwardDiff v m))
    have h2 : |2 * (ξ - (G.timeLevel (m - 1) hmm1K + G.timeLevel m hmle) / 2) /
        (G.localStep m hm1 hmle *
          (G.localStep m hm1 hmle + G.localStep (m + 1) (Nat.le_add_left 1 m) hmK))| =
        (2 / (G.localStep m hm1 hmle *
          (G.localStep m hm1 hmle + G.localStep (m + 1) (Nat.le_add_left 1 m) hmK))) *
          |ξ - (G.timeLevel (m - 1) hmm1K + G.timeLevel m hmle) / 2| := by
      rw [abs_div, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos (mul_pos hτm_pos (add_pos hτm_pos hτm1_pos))]; ring
    have h3 : |G.stepRatio m hm1 hmK * backwardDiff v (m + 1) - backwardDiff v m| ≤
        G.stepRatio m hm1 hmK * |backwardDiff v (m + 1)| + |backwardDiff v m| := by
      calc |G.stepRatio m hm1 hmK * backwardDiff v (m + 1) - backwardDiff v m|
          ≤ |G.stepRatio m hm1 hmK * backwardDiff v (m + 1)| + |backwardDiff v m| := abs_sub _ _
        _ = G.stepRatio m hm1 hmK * |backwardDiff v (m + 1)| + |backwardDiff v m| := by
            rw [abs_mul, abs_of_pos hρm_pos]
    have h4 : |backwardDiff v m / G.localStep m hm1 hmle| =
        |backwardDiff v m| / G.localStep m hm1 hmle := by
      rw [abs_div, abs_of_pos hτm_pos]
    rw [h4, abs_mul, h2] at h1
    nlinarith [mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by positivity : 0 ≤ 2 / (τm * (τm + τm1)))
        (abs_nonneg (ξ - (G.timeLevel (m - 1) hmm1K + G.timeLevel m hmle) / 2)))]
  have hcont_q : Continuous (fun ξ ↦ |quadInterpDeriv G v m hm1 hmK ξ|) := by
    simp_rw [quadInterpDeriv_def]; fun_prop
  have hcont_r : Continuous (fun ξ ↦
      |Δ| / τm + (2 / (τm * (τm + τm1))) * (ρm * |Δ1| + |Δ|) * |ξ - (a + b) / 2|) := by
    fun_prop
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hcont_q.intervalIntegrable a b)
    (hcont_r.intervalIntegrable a b) fun ξ _ ↦ hpt ξ
  have heval : (∫ ξ in a..b,
      |Δ| / τm + (2 / (τm * (τm + τm1))) * (ρm * |Δ1| + |Δ|) * |ξ - (a + b) / 2|) =
      |Δ| + (τm / (2 * (τm + τm1))) * (ρm * |Δ1| + |Δ|) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
        (Continuous.intervalIntegrable (by
          fun_prop : Continuous fun ξ : ℝ ↦
            (2 / (τm * (τm + τm1))) * (ρm * |Δ1| + |Δ|) * |ξ - (a + b) / 2|) a b),
      intervalIntegral.integral_const, smul_eq_mul, hτm_eq,
      intervalIntegral.integral_const_mul, integral_abs_sub_mid hab, hτm_eq]
    field_simp [hτm_pos.ne', (add_pos hτm_pos hτm1_pos).ne']
    ring
  have hfrac_le : τm / (2 * (τm + τm1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hnn : 0 ≤ ρm * |Δ1| + |Δ| := by positivity
  rw [heval] at hint_mono
  exact hint_mono.trans (by nlinarith)

private lemma rpow_le_max_one {x υ : ℝ} (hx : 0 ≤ x) (hυ0 : 0 < υ) (hυ1 : υ < 1) :
    x ^ υ ≤ max 1 x := by
  rcases le_or_gt x 1 with hx1 | h1x
  · exact (Real.rpow_le_rpow hx hx1 hυ0.le).trans (by simp)
  · exact (Real.rpow_le_rpow_of_exponent_le h1x.le hυ1.le).trans (by
      rw [Real.rpow_one]; exact le_max_right _ _)

/-- SOE history truncation bound: under **M1**, $0 < \alpha < 1$, $\upsilon \in (0, 1)$,
$v \in C([0, T]) \cap C^1((0, T])$ with $|v'(t)| \le C_v(1 + t^{\upsilon - 1})$, and SOE
approximation accuracy $\epsilon$ on $[(1 - \theta)\tau_k, t_{k-\theta}]$,
$\bigl|({}_0^{\mathcal{C}}\partial_t^\alpha v)^{k-\theta} -
({}_0^{\mathcal{FC}}\partial_t^\alpha v)^{k-\theta}\bigr| \le
\frac{11}{2} \frac{C_v}{\upsilon} \max\{1, t_{k-1}\} \epsilon$. -/
theorem fastAlikhanovCaputo_soeError_bound {T : ℝ} {K Nq : ℕ}
    (G : NonuniformTimeGrid T K) (hM1 : MeshStepRatioBound G)
    {α υ Cv ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv'_cont : ContinuousOn v' (Ioc 0 T))
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep k hk1 hkK)
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    let vGrid : ℕ → ℝ := fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0
    |alikhanovDiscreteCaputo G α vGrid k hk1 hkK -
        fastAlikhanovCaputo G α s ν vGrid k hk1 hkK| ≤
      (11 / 2 : ℝ) * (Cv / υ) *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
  intro vGrid
  have h1K : 1 ≤ K := hk1.trans hkK
  have hT_pos : 0 < T := G.T_pos h1K
  have hkm1K : k - 1 ≤ K := (Nat.sub_le k 1).trans hkK
  let tkm1 := G.timeLevel (k - 1) hkm1K
  let tStar := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
  have hε0 : 0 ≤ ε := by
    have ht_lo : (1 - offsetParam α) * G.localStep k hk1 hkK ≤ tStar := by
      have := G.shiftedTimeLevel_eq_add (offsetParam α) k hk1 hkK
      linarith [G.timeLevel_nonneg (k - 1) hkm1K]
    exact (abs_nonneg _).trans (hSOE tStar ⟨ht_lo, le_rfl⟩)
  rw [alikhanovDiscreteCaputo_sub_fastAlikhanovCaputo G hα0 hα1 s ν vGrid k hk1 hkK]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [Finset.sum_eq_zero (fun m _ ↦ False.elim (by have := Finset.mem_Icc.mp m.2; omega)),
      abs_zero]
    have hmax_pos : 0 ≤ max 1 (G.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans hkK)) :=
      le_max_of_le_left zero_le_one
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 2) (div_pos hCv hυ0).le) hmax_pos)
      hε0
  · have hterm_le : ∀ m ∈ (Finset.Icc 1 (k - 1)).attach,
        |∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
            (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
          (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
          (shiftedKernel G α k hk1 hkK ξ - soeSurrogate s ν (tStar - ξ)) *
            quadInterpDeriv G vGrid m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ| ≤
          ε * ((3 / 2 : ℝ) * |backwardDiff vGrid m.1| +
            (1 / 2 : ℝ) * G.stepRatio m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) *
              |backwardDiff vGrid (m.1 + 1)|) := by
      intro m _
      have hm := Finset.mem_Icc.mp m.2
      have hmk_lt : m.1 + 1 ≤ k := by omega
      have hmK : m.1 ≤ K := (hm.2.trans (Nat.sub_le k 1)).trans hkK
      have hmm1K : m.1 - 1 ≤ K := (Nat.sub_le m.1 1).trans hmK
      let a := G.timeLevel (m.1 - 1) hmm1K
      let b := G.timeLevel m.1 hmK
      have hab : a ≤ b := G.timeLevel_mono hmm1K hmK (Nat.sub_le m.1 1)
      have hb_le : b ≤ tkm1 := G.timeLevel_mono hmK hkm1K hm.2
      have hcont_q : Continuous
          (fun ξ ↦ |quadInterpDeriv G vGrid m.1 hm.1 (hmk_lt.trans hkK) ξ|) := by
        simp_rw [quadInterpDeriv_def]; fun_prop
      have hnorm : |∫ ξ in a..b,
          (shiftedKernel G α k hk1 hkK ξ - soeSurrogate s ν (tStar - ξ)) *
            quadInterpDeriv G vGrid m.1 hm.1 (hmk_lt.trans hkK) ξ| ≤
          ∫ ξ in a..b, ε * |quadInterpDeriv G vGrid m.1 hm.1 (hmk_lt.trans hkK) ξ| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun ξ hξ ↦ ?_)
          (hcont_q.continuousOn.const_mul ε).intervalIntegrable
        have hξ_nn : 0 ≤ ξ := (G.timeLevel_nonneg _ _).trans hξ.1.le
        have ht_mem : tStar - ξ ∈ Icc ((1 - offsetParam α) * G.localStep k hk1 hkK) tStar := by
          have h1 := G.shiftedTimeLevel_sub_eq (offsetParam α) k hk1 hkK
          exact ⟨by linarith [hξ.2.trans hb_le], by linarith⟩
        rw [Real.norm_eq_abs, abs_mul, shiftedKernel_def]
        exact mul_le_mul_of_nonneg_right (hSOE (tStar - ξ) ht_mem) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left
        (quadInterpDeriv_abs_integral_le G vGrid m.1 hm.1 (hmk_lt.trans hkK)) hε0)
    have hsum_abs : |∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
        ∫ ξ in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
            (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
          (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
          (shiftedKernel G α k hk1 hkK ξ - soeSurrogate s ν (tStar - ξ)) *
            quadInterpDeriv G vGrid m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) ξ| ≤
        ε * ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ((3 / 2 : ℝ) * |backwardDiff vGrid m.1| +
            (1 / 2 : ℝ) * G.stepRatio m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) *
              |backwardDiff vGrid (m.1 + 1)|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm)
    have htele_sum : (∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
        ((3 / 2 : ℝ) * |backwardDiff vGrid m.1| +
          (1 / 2 : ℝ) * G.stepRatio m.1 (Finset.mem_Icc.mp m.2).1
            ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) *
            |backwardDiff vGrid (m.1 + 1)|)) ≤
        (9 / 4 : ℝ) * (∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m|) +
          (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) * |backwardDiff vGrid k| := by
      let S1 : ℕ → ℝ := fun m ↦ (3 / 2 : ℝ) * |backwardDiff vGrid m|
      let S2 : ℕ → ℝ := fun m ↦
        if hm : 1 ≤ m ∧ m + 1 ≤ k then
          (1 / 2 : ℝ) * G.stepRatio m hm.1 (hm.2.trans hkK) * |backwardDiff vGrid (m + 1)|
        else 0
      have h1 : (∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ((3 / 2 : ℝ) * |backwardDiff vGrid m.1| +
            (1 / 2 : ℝ) * G.stepRatio m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) *
              |backwardDiff vGrid (m.1 + 1)|)) =
          (∑ m ∈ Finset.Icc 1 (k - 1), S1 m) + ∑ m ∈ Finset.Icc 1 (k - 1), S2 m := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_attach (Finset.Icc 1 (k - 1))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm := Finset.mem_Icc.mp m.2
        have hm_lt : m.1 + 1 ≤ k := by omega
        simp only [S1, S2, hm.1, hm_lt, and_self, ↓reduceDIte]
      have h2 : ∑ m ∈ Finset.Icc 1 (k - 1), S2 m =
          (∑ m ∈ Finset.Icc 1 (k - 2), S2 m) +
            (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) * |backwardDiff vGrid k| := by
        obtain ⟨r, hr⟩ : ∃ r, k - 1 = r + 1 := ⟨k - 2, by omega⟩
        have hsplit := Finset.sum_Icc_succ_top (f := S2) (a := 1) (by omega : 1 ≤ r + 1)
        have hreq : r = k - 2 := by omega
        rw [← hr, hreq] at hsplit
        rw [hsplit]
        congr 1
        have hm1 : 1 ≤ k - 1 := by omega
        have hmk : (k - 1) + 1 ≤ k := by omega
        have hk_eq : (k - 1) + 1 = k := by omega
        have hS2_eq : S2 (k - 1) =
            (1 / 2 : ℝ) * G.stepRatio (k - 1) hm1 (hmk.trans hkK) *
              |backwardDiff vGrid ((k - 1) + 1)| := by
          simp only [S2, hm1, hmk, and_self, ↓reduceDIte]
        rw [hS2_eq]
        exact congrArg₂ (· * ·) rfl (congrArg (fun x ↦ |backwardDiff vGrid x|) hk_eq)
      have h3 : ∑ m ∈ Finset.Icc 1 (k - 2), S2 m ≤
          (3 / 4 : ℝ) * ∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m| := by
        have hpt : ∑ m ∈ Finset.Icc 1 (k - 2), S2 m ≤
            ∑ m ∈ Finset.Icc 1 (k - 2), (3 / 4 : ℝ) * |backwardDiff vGrid (m + 1)| := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm' := Finset.mem_Icc.mp hm
          have hmk : m + 1 ≤ k := by omega
          simp only [S2, hm'.1, hmk, and_self, ↓reduceDIte]
          have hρ := hM1 m hm'.1 (hmk.trans hkK)
          nlinarith [abs_nonneg (backwardDiff vGrid (m + 1))]
        have hshift : ∑ m ∈ Finset.Icc 1 (k - 2), (3 / 4 : ℝ) * |backwardDiff vGrid (m + 1)| =
            ∑ j ∈ Finset.Icc 2 (k - 1), (3 / 4 : ℝ) * |backwardDiff vGrid j| := by
          refine Finset.sum_nbij (· + 1)
            (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
            (fun _ _ _ _ h ↦ Nat.succ.inj h)
            (fun j hj ↦ by
              rw [Finset.mem_coe, Finset.mem_Icc] at hj
              exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩)
            (fun _ _ ↦ rfl)
        have hsub : ∑ j ∈ Finset.Icc 2 (k - 1), (3 / 4 : ℝ) * |backwardDiff vGrid j| ≤
            ∑ j ∈ Finset.Icc 1 (k - 1), (3 / 4 : ℝ) * |backwardDiff vGrid j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by decide) le_rfl)
            fun _ _ _ ↦ by positivity
        exact hpt.trans (hshift.trans_le (hsub.trans_eq (Finset.mul_sum _ _ _).symm))
      have h1sum : ∑ m ∈ Finset.Icc 1 (k - 1), S1 m =
          (3 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m| := by
        simp only [S1, ← Finset.mul_sum]
      linarith
    have hbd_int : ∀ m (hm1 : 1 ≤ m) (hmk : m ≤ k - 1),
        |backwardDiff vGrid m| ≤
          ∫ s in (G.timeLevel (m - 1) ((Nat.sub_le m 1).trans (hmk.trans hkm1K)))..
            (G.timeLevel m (hmk.trans hkm1K)), |v' s| := by
      intro m hm1 hmk
      have hmK : m ≤ K := hmk.trans hkm1K
      have hmm1K : m - 1 ≤ K := (Nat.sub_le m 1).trans hmK
      have hab : G.timeLevel (m - 1) hmm1K ≤ G.timeLevel m hmK :=
        G.timeLevel_mono hmm1K hmK (Nat.sub_le m 1)
      have hdiff : backwardDiff vGrid m =
          ∫ s in (G.timeLevel (m - 1) hmm1K)..(G.timeLevel m hmK), v' s := by
        rw [backwardDiff_def]
        simp only [vGrid, hmK, hmm1K, ↓reduceDIte]
        exact v_sub_eq_integral_v' hT_pos (G.timeLevel_nonneg _ _) hab (G.timeLevel_le_T _ _)
          hυ0 hv_cont hv1 hv'_cont hv'_bd
      rw [hdiff, ← Real.norm_eq_abs]
      have hint_abs := (intervalIntegrable_v'_of_bd hT_pos hυ0 hv'_cont hv'_bd).2.mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le hT_pos.le]
            exact Icc_subset_Icc (G.timeLevel_nonneg _ _) (G.timeLevel_le_T _ _))
      exact intervalIntegral.norm_integral_le_of_norm_le hab
        (ae_of_all _ fun _ _ ↦ by rw [Real.norm_eq_abs]) hint_abs
    have hsum_diff_le : ∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m| ≤
        ∫ s in (0 : ℝ)..tkm1, |v' s| := by
      have hint_all := (intervalIntegrable_v'_of_bd hT_pos hυ0 hv'_cont hv'_bd).2
      have hsplit_sum : ∀ j (hj : j ≤ k - 1),
          ∑ m ∈ Finset.Icc 1 j,
            (if hm : 1 ≤ m ∧ m ≤ j then
              ∫ s in (G.timeLevel (m - 1) ((Nat.sub_le m 1).trans
                  ((hm.2.trans hj).trans hkm1K)))..
                (G.timeLevel m ((hm.2.trans hj).trans hkm1K)), |v' s|
            else 0) =
            ∫ s in (0 : ℝ)..(G.timeLevel j (hj.trans hkm1K)), |v' s| := by
        intro j
        induction j with
        | zero => intro _; rw [G.timeLevel_zero, intervalIntegral.integral_same]; simp
        | succ r ih =>
          intro hr
          rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 r)]
          have hr_le : r ≤ k - 1 := Nat.le_of_succ_le hr
          have h1 : (∑ m ∈ Finset.Icc 1 r,
              if hm : 1 ≤ m ∧ m ≤ r + 1 then
                ∫ s in (G.timeLevel (m - 1) ((Nat.sub_le m 1).trans
                    ((hm.2.trans hr).trans hkm1K)))..
                  (G.timeLevel m ((hm.2.trans hr).trans hkm1K)), |v' s|
              else 0) =
              ∫ s in (0 : ℝ)..(G.timeLevel r (hr_le.trans hkm1K)), |v' s| := by
            rw [← ih hr_le]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm' := Finset.mem_Icc.mp hm
            simp only [hm'.1, hm'.2, Nat.le_succ_of_le hm'.2, and_self, ↓reduceDIte]
          have h2 : (if hm : 1 ≤ r + 1 ∧ r + 1 ≤ r + 1 then
              ∫ s in (G.timeLevel (r + 1 - 1) ((Nat.sub_le (r + 1) 1).trans
                  ((hm.2.trans hr).trans hkm1K)))..
                (G.timeLevel (r + 1) ((hm.2.trans hr).trans hkm1K)), |v' s|
              else 0) =
              ∫ s in (G.timeLevel r (hr_le.trans hkm1K))..(G.timeLevel (r + 1) (hr.trans hkm1K)),
                |v' s| := by
            simp only [Nat.le_add_left 1 r, le_rfl, and_self, ↓reduceDIte, Nat.add_sub_cancel]
          rw [h1, h2]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_all.mono_set (by
              rw [uIcc_of_le (G.timeLevel_nonneg _ _), uIcc_of_le hT_pos.le]
              exact Icc_subset_Icc le_rfl (G.timeLevel_le_T _ _)))
            (hint_all.mono_set (by
              rw [uIcc_of_le (G.timeLevel_mono _ _ (Nat.le_succ r)), uIcc_of_le hT_pos.le]
              exact Icc_subset_Icc (G.timeLevel_nonneg _ _) (G.timeLevel_le_T _ _)))
      have hterm_s : ∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m| ≤
          ∑ m ∈ Finset.Icc 1 (k - 1),
            if hm : 1 ≤ m ∧ m ≤ k - 1 then
              ∫ s in (G.timeLevel (m - 1) ((Nat.sub_le m 1).trans (hm.2.trans hkm1K)))..
                (G.timeLevel m (hm.2.trans hkm1K)), |v' s|
            else 0 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm' := Finset.mem_Icc.mp hm
        simp only [hm'.1, hm'.2, and_self, ↓reduceDIte]
        exact hbd_int m hm'.1 hm'.2
      exact hterm_s.trans_eq (hsplit_sum (k - 1) le_rfl)
    have hpref_v' : ∫ s in (0 : ℝ)..tkm1, |v' s| ≤ Cv * (tkm1 + tkm1 ^ υ / υ) :=
      integral_abs_v'_le hT_pos (G.timeLevel_nonneg _ _) (G.timeLevel_le_T _ _)
        hυ0 hv'_cont hv'_bd
    have hlast_term : (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) *
        |backwardDiff vGrid k| ≤ (1 / 2 : ℝ) * Cv * (tkm1 + tkm1 ^ υ) := by
      have htkm1_pos : 0 < tkm1 := G.timeLevel_pos (by omega) hkm1K
      have hτkm1_le : G.localStep (k - 1) (by omega) hkm1K ≤ tkm1 := by
        rw [NonuniformTimeGrid.localStep_def]; linarith [G.timeLevel_nonneg (k - 1 - 1) (by omega)]
      have hτk_pos : 0 < G.localStep k hk1 hkK := G.localStep_pos k hk1 hkK
      have hsub_eq : backwardDiff vGrid k =
          ∫ s in tkm1..(G.timeLevel k hkK), v' s := by
        rw [backwardDiff_def]
        simp only [vGrid, hkK, hkm1K, ↓reduceDIte]
        exact v_sub_eq_integral_v' hT_pos htkm1_pos.le (G.timeLevel_mono hkm1K hkK (Nat.sub_le k 1))
          (G.timeLevel_le_T _ _) hυ0 hv_cont hv1 hv'_cont hv'_bd
      have hdiff_le : |backwardDiff vGrid k| ≤
          G.localStep k hk1 hkK * (Cv * (1 + tkm1 ^ (υ - 1))) := by
        rw [hsub_eq, ← Real.norm_eq_abs]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le
          (G.timeLevel_mono hkm1K hkK (Nat.sub_le k 1))
          (ae_of_all _ fun s hs ↦ by
            have hs_gt : 0 < s := htkm1_pos.trans hs.1
            have hs_bd := hv'_bd s ⟨hs_gt, hs.2.trans (G.timeLevel_le_T k hkK)⟩
            have hrpow : s ^ (υ - 1) ≤ tkm1 ^ (υ - 1) :=
              Real.rpow_le_rpow_of_nonpos htkm1_pos hs.1.le (by linarith)
            rw [Real.norm_eq_abs]
            exact hs_bd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrpow) hCv.le))
          (intervalIntegrable_const (μ := volume) (a := tkm1) (b := G.timeLevel k hkK)
            (c := Cv * (1 + tkm1 ^ (υ - 1))))
        rwa [intervalIntegral.integral_const, smul_eq_mul, ← G.localStep_def k hk1 hkK] at h1
      have hmul_cancel : G.stepRatio (k - 1) (by omega) (by omega) *
          (G.localStep k hk1 hkK * (Cv * (1 + tkm1 ^ (υ - 1)))) =
          G.localStep (k - 1) (by omega) hkm1K * (Cv * (1 + tkm1 ^ (υ - 1))) := by
        have hk_step : G.localStep ((k - 1) + 1) (Nat.le_add_left 1 (k - 1)) (by omega) =
            G.localStep k hk1 hkK := by
          simp only [NonuniformTimeGrid.localStep_def]
          exact congrArg₂ (· - ·) (G.timeLevel_congr (by omega) _ _)
            (G.timeLevel_congr (by omega) _ _)
        rw [NonuniformTimeGrid.stepRatio_def, hk_step]; field_simp [hτk_pos.ne']
      have hmul_t : tkm1 * (1 + tkm1 ^ (υ - 1)) = tkm1 + tkm1 ^ υ := by
        have hp : tkm1 * tkm1 ^ (υ - 1) = tkm1 ^ υ := by
          rw [mul_comm, ← Real.rpow_add_one htkm1_pos.ne']; congr 1; ring
        linarith
      calc (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) * |backwardDiff vGrid k|
          ≤ (1 / 2 : ℝ) * (G.stepRatio (k - 1) (by omega) (by omega) *
              (G.localStep k hk1 hkK * (Cv * (1 + tkm1 ^ (υ - 1))))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiff_le (G.stepRatio_pos _ _ _).le) (by norm_num)
        _ = (1 / 2 : ℝ) * G.localStep (k - 1) (by omega) hkm1K * (Cv * (1 + tkm1 ^ (υ - 1))) := by
            rw [hmul_cancel]; ring
        _ ≤ (1 / 2 : ℝ) * tkm1 * (Cv * (1 + tkm1 ^ (υ - 1))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτkm1_le (by norm_num))
              (by positivity)
        _ = (1 / 2 : ℝ) * Cv * (tkm1 * (1 + tkm1 ^ (υ - 1))) := by ring
        _ = (1 / 2 : ℝ) * Cv * (tkm1 + tkm1 ^ υ) := by rw [hmul_t]
    have htkm1_le_max : tkm1 ≤ max 1 tkm1 := le_max_right _ _
    have hrpow_le_max : tkm1 ^ υ ≤ max 1 tkm1 :=
      rpow_le_max_one (G.timeLevel_nonneg _ _) hυ0 hυ1
    have hmax_pos : 0 ≤ max 1 tkm1 := by positivity
    have hdiv_υ : tkm1 ≤ max 1 tkm1 / υ := by
      have h1 : 1 ≤ 1 / υ := one_le_one_div hυ0 hυ1.le
      calc tkm1 ≤ max 1 tkm1 := htkm1_le_max
        _ = max 1 tkm1 * 1 := (mul_one _).symm
        _ ≤ max 1 tkm1 * (1 / υ) := mul_le_mul_of_nonneg_left h1 hmax_pos
        _ = max 1 tkm1 / υ := by ring
    have hrpow_div_υ : tkm1 ^ υ ≤ max 1 tkm1 / υ := by
      have h1 : 1 ≤ 1 / υ := one_le_one_div hυ0 hυ1.le
      calc tkm1 ^ υ ≤ max 1 tkm1 := hrpow_le_max
        _ = max 1 tkm1 * 1 := (mul_one _).symm
        _ ≤ max 1 tkm1 * (1 / υ) := mul_le_mul_of_nonneg_left h1 hmax_pos
        _ = max 1 tkm1 / υ := by ring
    have hrpow_div_υ' : tkm1 ^ υ / υ ≤ max 1 tkm1 / υ :=
      div_le_div_of_nonneg_right hrpow_le_max hυ0.le
    have hcomb : (9 / 4 : ℝ) * (∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m|) +
        (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) * |backwardDiff vGrid k| ≤
        (11 / 2 : ℝ) * (Cv / υ) * max 1 tkm1 := by
      have h9 : (9 / 4 : ℝ) * (∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m|) ≤
          (9 / 4 : ℝ) * (Cv * (max 1 tkm1 / υ + max 1 tkm1 / υ)) := by
        refine mul_le_mul_of_nonneg_left (hsum_diff_le.trans (hpref_v'.trans ?_)) (by norm_num)
        exact mul_le_mul_of_nonneg_left (add_le_add hdiv_υ hrpow_div_υ') hCv.le
      have h12 : (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) *
          |backwardDiff vGrid k| ≤ (1 / 2 : ℝ) * Cv * (max 1 tkm1 / υ + max 1 tkm1 / υ) :=
        hlast_term.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv_υ hrpow_div_υ) (by positivity))
      calc (9 / 4 : ℝ) * (∑ m ∈ Finset.Icc 1 (k - 1), |backwardDiff vGrid m|) +
          (1 / 2 : ℝ) * G.stepRatio (k - 1) (by omega) (by omega) * |backwardDiff vGrid k|
          ≤ (9 / 4 : ℝ) * (Cv * (max 1 tkm1 / υ + max 1 tkm1 / υ)) +
            (1 / 2 : ℝ) * Cv * (max 1 tkm1 / υ + max 1 tkm1 / υ) := add_le_add h9 h12
        _ = (11 / 2 : ℝ) * (Cv / υ) * max 1 tkm1 := by ring
    exact hsum_abs.trans ((mul_le_mul_of_nonneg_left (htele_sum.trans hcomb) hε0).trans_eq
      (by ring))

end CaputoAndSOE

/-! ### 3. Repaired Lemma 2.3 (Local and Global Fast Consistency Bounds) -/

section Lemma23

private lemma fastConsistencyError_eq_split {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s ν : Fin Nq → ℝ) {v v' v'' v3 : ℝ → ℝ}
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 T)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    let vGrid : ℕ → ℝ := fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0
    fastConsistencyError G α s ν v k hk1 hkK =
      ((∫ t in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
          shiftedKernel G α k hk1 hkK t *
            (v' t - (v (G.timeLevel k hkK) -
              v (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))) /
              G.localStep k hk1 hkK)) +
        ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ t in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            shiftedKernel G α k hk1 hkK t *
              (v' t - quadInterpDeriv G vGrid m.1 (Finset.mem_Icc.mp m.2).1
                ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) t)) +
      (alikhanovDiscreteCaputo G α vGrid k hk1 hkK -
        fastAlikhanovCaputo G α s ν vGrid k hk1 hkK) := by
  intro vGrid
  have hcap := caputoDeriv_eq_integral_of_v3 G hα0 hα1 hv1 hv2 hv3 hv3_cont hv3_int k hk1 hkK
  have hdisc := alikhanovDiscreteCaputo_eq_interpolant_integral G hα0 hα1 vGrid k hk1 hkK
  have hloc_eq :
      (∫ t in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
          shiftedKernel G α k hk1 hkK t * v' t) -
        (∫ t in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
            (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
            shiftedKernel G α k hk1 hkK t * (backwardDiff vGrid k / G.localStep k hk1 hkK)) =
      ∫ t in (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))..
          (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
          shiftedKernel G α k hk1 hkK t *
            (v' t - (v (G.timeLevel k hkK) -
              v (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK))) /
              G.localStep k hk1 hkK) := by
    let a := G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)
    let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
    have hat : a ≤ tS :=
      (G.timeLevel_pred_lt_shiftedTimeLevel (offsetParam α) k hk1 hkK
        (offsetParam_lt_one hα1)).le
    have htS0 : 0 < tS := G.shiftedTimeLevel_pos (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)
    have htST : tS ≤ T :=
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)).le.trans
        (G.timeLevel_le_T k hkK)
    have hi1 : IntervalIntegrable (fun t ↦ shiftedKernel G α k hk1 hkK t * v' t) volume a tS :=
      (intervalIntegrable_rlKernel_mul_deriv_of_v3 hα1 htS0 htST hv2 hv3 hv3_cont hv3_int).mono_set
        (by rw [uIcc_of_le hat, uIcc_of_le htS0.le]
            exact Icc_subset_Icc (G.timeLevel_nonneg _ _) le_rfl)
    have hi2 : IntervalIntegrable
        (fun t ↦ shiftedKernel G α k hk1 hkK t * (backwardDiff vGrid k / G.localStep k hk1 hkK))
        volume a tS :=
      (intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hat le_rfl).mul_const _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hbd_eq : backwardDiff vGrid k =
        v (G.timeLevel k hkK) - v (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) := by
      simp only [backwardDiff_def, vGrid, hkK, (Nat.sub_le k 1).trans hkK, ↓reduceDIte]
    rw [hbd_eq]; ring
  have hhis_eq :
      (∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ t in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            shiftedKernel G α k hk1 hkK t * v' t) -
        (∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
          ∫ t in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
              (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            shiftedKernel G α k hk1 hkK t *
              (backwardDiff vGrid m.1 /
                  G.localStep m.1 (Finset.mem_Icc.mp m.2).1
                    (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK) +
                (2 * (t - (G.timeLevel (m.1 - 1)
                      ((Nat.sub_le m.1 1).trans
                        (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)) +
                    G.timeLevel m.1
                      (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)) / 2) /
                  (G.localStep m.1 (Finset.mem_Icc.mp m.2).1
                      (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK) *
                    (G.localStep m.1 (Finset.mem_Icc.mp m.2).1
                        (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK) +
                      G.localStep (m.1 + 1) (Nat.le_add_left 1 m.1)
                        ((by have := (Finset.mem_Icc.mp m.2).2; omega :
                          m.1 + 1 ≤ k).trans hkK)))) *
                  (G.stepRatio m.1 (Finset.mem_Icc.mp m.2).1
                      ((by have := (Finset.mem_Icc.mp m.2).2; omega :
                        m.1 + 1 ≤ k).trans hkK) *
                    backwardDiff vGrid (m.1 + 1) - backwardDiff vGrid m.1))) =
      ∑ m ∈ (Finset.Icc 1 (k - 1)).attach,
        ∫ t in (G.timeLevel (m.1 - 1) ((Nat.sub_le m.1 1).trans
            (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
          (G.timeLevel m.1 (((Finset.mem_Icc.mp m.2).2.trans (Nat.sub_le k 1)).trans hkK)),
          shiftedKernel G α k hk1 hkK t *
            (v' t - quadInterpDeriv G vGrid m.1 (Finset.mem_Icc.mp m.2).1
              ((by have := (Finset.mem_Icc.mp m.2).2; omega : m.1 + 1 ≤ k).trans hkK) t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := Finset.mem_Icc.mp m.2
    have hmK : m.1 ≤ K := (hm.2.trans (Nat.sub_le k 1)).trans hkK
    have hmm1K : m.1 - 1 ≤ K := (Nat.sub_le m.1 1).trans hmK
    have hm1K : m.1 + 1 ≤ K := (by omega : m.1 + 1 ≤ k).trans hkK
    let a := G.timeLevel (m.1 - 1) hmm1K
    let b := G.timeLevel m.1 hmK
    have hab : a ≤ b := G.timeLevel_mono hmm1K hmK (Nat.sub_le m.1 1)
    let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
    have htS0 : 0 < tS := G.shiftedTimeLevel_pos (offsetParam α) k hk1 hkK (offsetParam_lt_one hα1)
    have htST : tS ≤ T :=
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) k hk1 hkK (offsetParam_pos hα0)).le.trans
        (G.timeLevel_le_T k hkK)
    have hbt : b ≤ tS := (timeLevel_lt_shiftedTimeLevel G hα1 hk1 hkK (by omega)).le
    have hi1 : IntervalIntegrable (fun t ↦ shiftedKernel G α k hk1 hkK t * v' t) volume a b :=
      (intervalIntegrable_rlKernel_mul_deriv_of_v3 hα1 htS0 htST hv2 hv3 hv3_cont hv3_int).mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le htS0.le]
            exact Icc_subset_Icc (G.timeLevel_nonneg _ _) hbt)
    have hq_cont : Continuous (fun ξ ↦ quadInterpDeriv G vGrid m.1 hm.1 hm1K ξ) := by
      simp_rw [quadInterpDeriv_def]; fun_prop
    have hi2 : IntervalIntegrable
        (fun t ↦ shiftedKernel G α k hk1 hkK t * quadInterpDeriv G vGrid m.1 hm.1 hm1K t)
        volume a b :=
      (intervalIntegrable_shiftedKernel G hα1 k hk1 hkK hab hbt).mul_continuousOn
        hq_cont.continuousOn
    simp_rw [← quadInterpDeriv_def]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [fastConsistencyError_def]
  change MeasureTheory.caputoDeriv α 0 v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
      fastAlikhanovCaputo G α s ν vGrid k hk1 hkK = _
  rw [show MeasureTheory.caputoDeriv α 0 v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
        fastAlikhanovCaputo G α s ν vGrid k hk1 hkK =
      (MeasureTheory.caputoDeriv α 0 v (G.shiftedTimeLevel (offsetParam α) k hk1 hkK) -
        alikhanovDiscreteCaputo G α vGrid k hk1 hkK) +
      (alikhanovDiscreteCaputo G α vGrid k hk1 hkK -
        fastAlikhanovCaputo G α s ν vGrid k hk1 hkK) by ring]
  congr 1
  rw [hcap, hdisc]
  linear_combination hloc_eq + hhis_eq

/-- Repaired Lemma 2.3 (`\label{lemma23}`), local convolution bound (refined step-ratio form):
for $0 < \alpha < 1$, $\upsilon \in (0, 1)$, $v \in C([0, T]) \cap C^3((0, T])$ with
$\int_0^T t^2 |v'''(t)|\,\mathrm{d}t < \infty$ and $|v'(t)| \le C_v(1 + t^{\upsilon - 1})$, under
**M1** and SOE accuracy $\epsilon$,
$|\Upsilon^k[v]| \le \mathcal{D}^{(0,k)} \mathcal{G}_{\mathrm{loc}}^k[v'''] +
\sum_{i=1}^{k-1} (\mathcal{D}^{(k-i-1,k)} - \mathcal{D}^{(k-i,k)})
\mathcal{G}_{\mathrm{his,ref}}^i[v'''] +
\frac{11}{2}\frac{C_v}{\upsilon}\max\{1, t_{k-1}\}\epsilon$. -/
theorem lemma23_local_refined {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 T)
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep k hk1 hkK)
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    |fastConsistencyError G α s ν v k hk1 hkK| ≤
      alikhanovKernel G α k k hk1 hkK hk1 le_rfl * peanoLocBound G v3 k hk1 hkK +
        (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
          (alikhanovKernel G α k (i.1 + 1) hk1 hkK (Nat.le_add_left 1 i.1)
              (by have := (Finset.mem_Icc.mp i.2).2; omega) -
            alikhanovKernel G α k i.1 hk1 hkK (Finset.mem_Icc.mp i.2).1
              ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1))) *
            peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
              ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)) +
        (11 / 2 : ℝ) * (Cv / υ) *
          max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
  let vGrid : ℕ → ℝ := fun j ↦ if hj : j ≤ K then v (G.timeLevel j hj) else 0
  have hsplit := fastConsistencyError_eq_split G hα0 hα1 s ν hv1 hv2 hv3 hv3_cont hv3_int k hk1 hkK
  have hloc := peano_local_bound G hα0 hα1 hv_cont hv1 hv2 hv3 hv3_cont hv3_int k hk1 hkK
  have hhis : ∀ i ∈ (Finset.Icc 1 (k - 1)).attach,
      |∫ t in (G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
        (G.timeLevel i.1 (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)),
        shiftedKernel G α k hk1 hkK t *
          (v' t - quadInterpDeriv G vGrid i.1 (Finset.mem_Icc.mp i.2).1
            ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) t)| ≤
      (alikhanovKernel G α k (i.1 + 1) hk1 hkK (Nat.le_add_left 1 i.1)
          (by have := (Finset.mem_Icc.mp i.2).2; omega) -
        alikhanovKernel G α k i.1 hk1 hkK (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1))) *
        peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) :=
    fun i _ ↦ peano_history_bound_refined G hM1 hα0 hα1 hv_cont hv1 hv2 hv3 hv3_cont hv3_int
      k i.1 hk1 hkK (Finset.mem_Icc.mp i.2).1 (by have := (Finset.mem_Icc.mp i.2).2; omega)
  have hsoe := fastAlikhanovCaputo_soeError_bound G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1
    (fun t ht ↦ (hv2 t ht).continuousAt.continuousWithinAt) hv'_bd k hk1 hkK hSOE
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hloc
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hhis))))
    hsoe))

/-- Repaired Lemma 2.3 (`\label{lemma23}`), local convolution bound (unrefined form with
$\mathcal{G}_{\mathrm{his}}^i$). -/
theorem lemma23_local {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 T)
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep k hk1 hkK)
        (G.shiftedTimeLevel (offsetParam α) k hk1 hkK),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    |fastConsistencyError G α s ν v k hk1 hkK| ≤
      alikhanovKernel G α k k hk1 hkK hk1 le_rfl * peanoLocBound G v3 k hk1 hkK +
        (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
          (alikhanovKernel G α k (i.1 + 1) hk1 hkK (Nat.le_add_left 1 i.1)
              (by have := (Finset.mem_Icc.mp i.2).2; omega) -
            alikhanovKernel G α k i.1 hk1 hkK (Finset.mem_Icc.mp i.2).1
              ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1))) *
            peanoHisBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
              ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)) +
        (11 / 2 : ℝ) * (Cv / υ) *
          max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
  refine (lemma23_local_refined G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont hv3_int
    hv'_bd k hk1 hkK hSOE).trans ?_
  gcongr with i
  · exact (sub_pos.mpr (alikhanovKernel_strictMono_step hM1 hα0 hα1 k i.1 hk1 hkK
      (Finset.mem_Icc.mp i.2).1 (by have := (Finset.mem_Icc.mp i.2).2; omega))).le
  · exact peanoHisRefined_le_peanoHisBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
      ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)

/-- Repaired Lemma 2.3 (`\label{lemma23}`), global complementary-kernel convolution bound (refined
step-ratio form):
$\sum_{i=1}^k \mathsf{C}^{(k-i,k)} |\Upsilon^i[v]| \le
\sum_{i=1}^k \mathsf{C}^{(k-i,k)} \mathcal{D}^{(0,i)} \mathcal{G}_{\mathrm{loc}}^i[v'''] +
\sum_{i=1}^{k-1} \mathsf{C}^{(k-i,k)} \mathcal{D}^{(0,i)} \mathcal{G}_{\mathrm{his,ref}}^i[v''']
+ \frac{121}{8} \Gamma(2 - \alpha) \frac{C_v}{\upsilon} t_k^\alpha \max\{1, t_{k-1}\} \epsilon$.
-/
theorem lemma23_global_refined {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 T)
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 (hik.trans hkK))
        (G.shiftedTimeLevel (offsetParam α) i hi1 (hik.trans hkK)),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoLocBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)) +
      (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)) +
      (121 / 8 : ℝ) * Real.Gamma (2 - α) * (Cv / υ) *
        (G.timeLevel k hkK) ^ α *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
  classical
  have hε0 : 0 ≤ ε := by
    let tS := G.shiftedTimeLevel (offsetParam α) k hk1 hkK
    have ht_lo : (1 - offsetParam α) * G.localStep k hk1 hkK ≤ tS := by
      have := G.shiftedTimeLevel_eq_add (offsetParam α) k hk1 hkK
      linarith [G.timeLevel_nonneg (k - 1) ((Nat.sub_le k 1).trans hkK)]
    exact (abs_nonneg _).trans (hSOE k hk1 le_rfl tS ⟨ht_lo, le_rfl⟩)
  let gHis : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n ∧ n + 1 ≤ K then peanoHisRefined G v3 n hn.1 hn.2 else 0
  have hsum_terms : ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoLocBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)) +
      (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        ∑ n ∈ (Finset.Icc 1 (i.1 - 1)).attach,
          (alikhanovKernel G α i.1 (n.1 + 1) (Finset.mem_Icc.mp i.2).1
              ((Finset.mem_Icc.mp i.2).2.trans hkK) (Nat.le_add_left 1 n.1)
              (by have := (Finset.mem_Icc.mp n.2).2; have := (Finset.mem_Icc.mp i.2).1; omega) -
            alikhanovKernel G α i.1 n.1 (Finset.mem_Icc.mp i.2).1
              ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp n.2).1
              ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i.1 1))) * gHis n.1) +
      ((11 / 2 : ℝ) * (Cv / υ) *
          max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε) *
        ∑ i ∈ (Finset.Icc 1 k).attach,
          complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    have hCi := (complementaryKernel_pos G hM1 hα0 hα1 k i.1 hk1 hkK hi.1 hi.2).le
    have hloc := lemma23_local_refined G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont
      hv3_int hv'_bd i.1 hi.1 (hi.2.trans hkK) (hSOE i.1 hi.1 hi.2)
    have himax : max 1 (G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans (hi.2.trans hkK))) ≤
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) :=
      max_le_max_left 1 (G.timeLevel_mono _ _ (Nat.sub_le_sub_right hi.2 1))
    have hsoe_mono : (11 / 2 : ℝ) * (Cv / υ) *
        max 1 (G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans (hi.2.trans hkK))) * ε ≤
        (11 / 2 : ℝ) * (Cv / υ) *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
      gcongr
    have hhis_eq : (∑ n ∈ (Finset.Icc 1 (i.1 - 1)).attach,
        (alikhanovKernel G α i.1 (n.1 + 1) hi.1 (hi.2.trans hkK) (Nat.le_add_left 1 n.1)
            (by have := (Finset.mem_Icc.mp n.2).2; omega) -
          alikhanovKernel G α i.1 n.1 hi.1 (hi.2.trans hkK) (Finset.mem_Icc.mp n.2).1
            ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i.1 1))) *
          peanoHisRefined G v3 n.1 (Finset.mem_Icc.mp n.2).1
            ((by have := (Finset.mem_Icc.mp n.2).2; omega : n.1 + 1 ≤ i.1).trans
              (hi.2.trans hkK))) =
        ∑ n ∈ (Finset.Icc 1 (i.1 - 1)).attach,
          (alikhanovKernel G α i.1 (n.1 + 1) hi.1 (hi.2.trans hkK) (Nat.le_add_left 1 n.1)
              (by have := (Finset.mem_Icc.mp n.2).2; omega) -
            alikhanovKernel G α i.1 n.1 hi.1 (hi.2.trans hkK) (Finset.mem_Icc.mp n.2).1
              ((Finset.mem_Icc.mp n.2).2.trans (Nat.sub_le i.1 1))) * gHis n.1 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn := Finset.mem_Icc.mp n.2
      have hnp1 : n.1 + 1 ≤ K := (by omega : n.1 + 1 ≤ i.1).trans (hi.2.trans hkK)
      simp only [gHis, hn.1, hnp1, and_self, ↓reduceDIte]
    rw [hhis_eq] at hloc
    have hmul := mul_le_mul_of_nonneg_left (hloc.trans (add_le_add le_rfl hsoe_mono)) hCi
    exact hmul.trans_eq (by ring)
  have htele := sum_complementaryKernel_mul_difference G hM1 hα0 hα1 gHis k hk1 hkK
  have htele_eq : (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
      alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
        (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
        (Finset.mem_Icc.mp i.2).1 le_rfl * gHis i.1) =
      ∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoHisRefined G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    have hip1 : i.1 + 1 ≤ K := (by omega : i.1 + 1 ≤ k).trans hkK
    simp only [gHis, hi.1, hip1, and_self, ↓reduceDIte]
  have hCsum := sum_complementaryKernel_le_gamma_two_sub G hM1 hα0 hα1 k hk1 hkK
  have hpre_nn : 0 ≤ (11 / 2 : ℝ) * (Cv / υ) *
      max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
    have : 0 ≤ max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) := by positivity
    positivity
  have hsoe_global : ((11 / 2 : ℝ) * (Cv / υ) *
      max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε) *
      (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2) ≤
      (121 / 8 : ℝ) * Real.Gamma (2 - α) * (Cv / υ) *
        (G.timeLevel k hkK) ^ α *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
    exact (mul_le_mul_of_nonneg_left hCsum hpre_nn).trans_eq (by ring)
  rw [htele, htele_eq] at hsum_terms
  linarith

/-- Repaired Lemma 2.3 (`\label{lemma23}`), global complementary-kernel convolution bound
(unrefined form with $\mathcal{G}_{\mathrm{his}}^i$ for $1 \le i \le k - 1$). -/
theorem lemma23_global {T : ℝ} {K Nq : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) (hCv : 0 < Cv)
    {s ν : Fin Nq → ℝ} {v v' v'' v3 : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv1 : ∀ t ∈ Ioc 0 T, HasDerivAt v (v' t) t)
    (hv2 : ∀ t ∈ Ioc 0 T, HasDerivAt v' (v'' t) t)
    (hv3 : ∀ t ∈ Ioc 0 T, HasDerivAt v'' (v3 t) t)
    (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_int : IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 T)
    (hv'_bd : ∀ t ∈ Ioc 0 T, |v' t| ≤ Cv * (1 + t ^ (υ - 1)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hSOE : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ k),
      ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 (hik.trans hkK))
        (G.shiftedTimeLevel (offsetParam α) i hi1 (hik.trans hkK)),
      |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) :
    ∑ i ∈ (Finset.Icc 1 k).attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans hkK)| ≤
      (∑ i ∈ (Finset.Icc 1 k).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK) (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoLocBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((Finset.mem_Icc.mp i.2).2.trans hkK)) +
      (∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp i.2).1 le_rfl *
        peanoHisBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
          ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)) +
      (121 / 8 : ℝ) * Real.Gamma (2 - α) * (Cv / υ) *
        (G.timeLevel k hkK) ^ α *
        max 1 (G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK)) * ε := by
  refine (lemma23_global_refined G hM1 hα0 hα1 hυ0 hυ1 hCv hv_cont hv1 hv2 hv3 hv3_cont hv3_int
    hv'_bd k hk1 hkK hSOE).trans ?_
  gcongr with i
  · have hi := Finset.mem_Icc.mp i.2
    have hCi := (complementaryKernel_pos G hM1 hα0 hα1 k i.1 hk1 hkK hi.1
      (hi.2.trans (Nat.sub_le k 1))).le
    have hDi := (alikhanovKernel_pos G hM1 hα0 hα1 i.1 i.1 hi.1
      ((hi.2.trans (Nat.sub_le k 1)).trans hkK) hi.1 le_rfl).le
    exact mul_nonneg hCi hDi
  · exact peanoHisRefined_le_peanoHisBound G v3 i.1 (Finset.mem_Icc.mp i.2).1
      ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)

/-- Benchmark non-vacuity witness jointly satisfying all hypotheses of Lemma 2.3 on
`benchmarkGradedGrid` ($T = 1$, $K = 8$, $\gamma = 4$, $\alpha = 1/2$) for the weakly singular
function $v(t) = t^{1/2}$ ($\upsilon = 1/2$, $C_v = 1/2$) and an SOE rule at tolerance
$\epsilon = 1/4$ from `soeApproximation_exists`. -/
theorem fastAlikhanov_benchmark_witness :
    let v : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    let v3 : ℝ → ℝ := fun t ↦ (3 / 8 : ℝ) * t ^ (-5 / 2 : ℝ)
    ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
      1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ t ∈ Icc ((3 / 4 : ℝ) * (1 / 4096)) 1,
        |rlKernel (1 - 1 / 2) t - soeSurrogate s ν t| ≤ 1 / 4) ∧
      |fastConsistencyError benchmarkGradedGrid (1 / 2) s ν v 8 (by decide) le_rfl| ≤
        alikhanovKernel benchmarkGradedGrid (1 / 2) 8 8 (by decide) le_rfl (by decide) le_rfl *
          peanoLocBound benchmarkGradedGrid v3 8 (by decide) le_rfl +
          (∑ i ∈ (Finset.Icc 1 7).attach,
            (alikhanovKernel benchmarkGradedGrid (1 / 2) 8 (i.1 + 1) (by decide) le_rfl
                (Nat.le_add_left 1 i.1) (by have := (Finset.mem_Icc.mp i.2).2; omega) -
              alikhanovKernel benchmarkGradedGrid (1 / 2) 8 i.1 (by decide) le_rfl
                (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (by decide))) *
              peanoHisRefined benchmarkGradedGrid v3 i.1 (Finset.mem_Icc.mp i.2).1
                (by have := (Finset.mem_Icc.mp i.2).2; omega)) +
          (11 / 8 : ℝ) := by
  intro v v3
  obtain ⟨_, _, hSOE_ex⟩ := soeApproximation_exists
  obtain ⟨Nq, s, ν, hNq, hs, hν, herr, _⟩ :=
    hSOE_ex (1 / 2) (1 / 4) ((3 / 4 : ℝ) * (1 / 4096)) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Nq, s, ν, hNq, hs, hν, herr, ?_⟩
  let v' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)
  let v'' : ℝ → ℝ := fun t ↦ -(1 / 4 : ℝ) * t ^ (-3 / 2 : ℝ)
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hv1 : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t ht ↦ by
    have h := Real.hasDerivAt_rpow_const (x := t) (p := (1 / 2 : ℝ)) (Or.inl ht.1.ne')
    convert h using 1; dsimp [v']; norm_num
  have hv2 : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt v' (v'' t) t := fun t ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := (-1 / 2 : ℝ)) (Or.inl ht.1.ne')).const_mul
      (1 / 2 : ℝ)
    convert h using 1; dsimp [v'']; norm_num; ring
  have hv3 : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt v'' (v3 t) t := fun t ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := (-3 / 2 : ℝ)) (Or.inl ht.1.ne')).const_mul
      (-(1 / 4 : ℝ))
    convert h using 1; dsimp [v3]; norm_num; ring
  have hv3_cont : ContinuousOn v3 (Ioc (0 : ℝ) 1) :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ Ioc 0 1) ↦ Or.inl ht.1.ne').const_mul _
  have hv3_int : IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 1 := by
    have hcongr : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ 2 * |v3 t| = (3 / 8 : ℝ) * t ^ (-1 / 2 : ℝ) := by
      intro t ht
      rw [abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _))]
      have hpow : t ^ 2 * t ^ (-5 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_two t, ← Real.rpow_add ht.1]; norm_num
      linarith [hpow]
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ (3 / 8 : ℝ) * t ^ (-1 / 2 : ℝ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_rpow ⊢
    exact hint_rpow.congr_fun (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioc
  have hv'_bd : ∀ t ∈ Ioc (0 : ℝ) 1, |v' t| ≤ (1 / 2 : ℝ) * (1 + t ^ ((1 / 2 : ℝ) - 1)) :=
    fun t ht ↦ by
      rw [show ((1 / 2 : ℝ) - 1) = -1 / 2 by norm_num, abs_of_pos
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _))]
      linarith
  have hSOE8 : ∀ t ∈ Icc ((1 - offsetParam (1 / 2)) *
        benchmarkGradedGrid.localStep 8 (by decide) le_rfl)
      (benchmarkGradedGrid.shiftedTimeLevel (offsetParam (1 / 2)) 8 (by decide) le_rfl),
      |rlKernel (1 - 1 / 2) t - soeSurrogate s ν t| ≤ 1 / 4 := by
    intro t ht
    have hθ : (1 - offsetParam (1 / 2)) = 3 / 4 := by norm_num [offsetParam_def]
    have hstep : (1 / 4096 : ℝ) ≤ benchmarkGradedGrid.localStep 8 (by decide) le_rfl := by
      rw [benchmarkGradedGrid_lastStep]; norm_num
    have ht_hi : benchmarkGradedGrid.shiftedTimeLevel (offsetParam (1 / 2)) 8 (by decide) le_rfl ≤
        1 :=
      (benchmarkGradedGrid.shiftedTimeLevel_lt_timeLevel (offsetParam (1 / 2)) 8 (by decide) le_rfl
        (offsetParam_pos (by norm_num))).le.trans (benchmarkGradedGrid.timeLevel_le_T 8 le_rfl)
    refine herr t ⟨?_, ht.2.trans ht_hi⟩
    rw [hθ] at ht; linarith [ht.1, hstep]
  have hloc := lemma23_local_refined benchmarkGradedGrid benchmarkGradedGrid_satisfies_M1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    hv_cont hv1 hv2 hv3 hv3_cont hv3_int hv'_bd 8 (by decide) le_rfl hSOE8
  have ht7_le : benchmarkGradedGrid.timeLevel 7 (by decide) ≤ 1 :=
    benchmarkGradedGrid.timeLevel_le_T 7 (by decide)
  have hmax_eq : max 1 (benchmarkGradedGrid.timeLevel (8 - 1) (by decide)) = 1 :=
    max_eq_left ht7_le
  rw [hmax_eq] at hloc
  exact hloc.trans_eq (by norm_num)

end Lemma23

end

end Papers.arxiv_2605_01305
