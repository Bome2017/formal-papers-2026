module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2609_06881.LASEDRegretSplit
public import Papers.arxiv_2609_06881.SEDBusyReturnMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Overflow Tail Bound for LASED Episodes

Defines the uniform compact-interval constants $\theta_*$, $p_*$, and $\xi_*$ over
$[r_{\min}, r_{\max}]$ from `\eqref{eq:def_inf_sup_p_xi_theta}`, bounds the single-episode
exploitation-only overflow probability via `lem_overflow_bp`, and proves the uniform conditional
overflow bound `\label{lem:overflow}` for `arXiv:2609.06881v1` under standard Lean axioms.

## Main declarations

`thetaStar`, `pStar`, `xiStar`, `thetaStar_pos`, `thetaStar_le`, `pStar_mem_Ioo`, `pStar_le`,
`xiStar_pos`, `le_xiStar`, `lem_overflow_inter`, `lem_overflow_cond`, `lem_overflow`,
`lem_overflow_exists`.

## Source correspondence

* `\label{lem:overflow}`, `\label{eq:def_inf_sup_p_xi_theta}` (`ProofOutline.tex`, `Appendix.tex`):
  `thetaStar`, `pStar`, `xiStar`, `lem_overflow_inter`, `lem_overflow_cond`, `lem_overflow`,
  `lem_overflow_exists`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Uniform compact-interval constants on `[r_min, r_max]` -/

/-- Uniform exponential overflow decay rate
$\theta_* = \inf_{r \in [r_{\min}, r_{\max}]} \theta_r \sqrt{(r \wedge 1) / 2}$. -/
noncomputable def thetaStar (lam μ₁ μ₂ μMin μMax : ℝ) : ℝ :=
  sInf ((fun r ↦ thetaExp lam μ₁ μ₂ r * Real.sqrt (min r 1 / 2)) ''
    Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax))

lemma thetaStar_def (lam μ₁ μ₂ μMin μMax : ℝ) :
    thetaStar lam μ₁ μ₂ μMin μMax =
      sInf ((fun r ↦ thetaExp lam μ₁ μ₂ r * Real.sqrt (min r 1 / 2)) ''
        Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)) := by rfl

/-- Uniform compact-set emptying probability lower bound
$p_* = \inf_{r \in [r_{\min}, r_{\max}]} p_r$. -/
noncomputable def pStar (lam μ₁ μ₂ μMin μMax : ℝ) : ℝ :=
  sInf (emptyProbP lam μ₁ μ₂ '' Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax))

lemma pStar_def (lam μ₁ μ₂ μMin μMax : ℝ) :
    pStar lam μ₁ μ₂ μMin μMax =
      sInf (emptyProbP lam μ₁ μ₂ '' Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)) := by rfl

/-- Uniform scaled boundary offset
$\xi_* = \sup_{r \in [r_{\min}, r_{\max}]} \sqrt{\xi_r / ((r \wedge 1) / 2)}$. -/
noncomputable def xiStar (lam μ₁ μ₂ μMin μMax : ℝ) : ℝ :=
  sSup ((fun r ↦ Real.sqrt (boundaryXi lam μ₁ μ₂ r / (min r 1 / 2))) ''
    Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax))

lemma xiStar_def (lam μ₁ μ₂ μMin μMax : ℝ) :
    xiStar lam μ₁ μ₂ μMin μMax =
      sSup ((fun r ↦ Real.sqrt (boundaryXi lam μ₁ μ₂ r / (min r 1 / 2))) ''
        Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)) := by rfl

private lemma continuousOn_thetaScaled {lam μ₁ μ₂ : ℝ} (hsum : lam + μ₁ + μ₂ ≠ 0) :
    ContinuousOn (fun r ↦ thetaExp lam μ₁ μ₂ r * Real.sqrt (min r 1 / 2)) (Set.Ioi 0) :=
  (continuousOn_thetaExp hsum).mul
    (Real.continuous_sqrt.comp ((continuous_id.min continuous_const).div_const 2)).continuousOn

private lemma continuousOn_xiScaled (lam μ₁ μ₂ : ℝ) :
    ContinuousOn (fun r ↦ Real.sqrt (boundaryXi lam μ₁ μ₂ r / (min r 1 / 2))) (Set.Ioi 0) :=
  ((continuousOn_boundaryXi lam μ₁ μ₂).div
    ((continuous_id.min continuous_const).div_const 2).continuousOn
    fun _ hr ↦ div_ne_zero (lt_min hr zero_lt_one).ne' (by norm_num)).sqrt

private lemma Icc_rMinMax_subset_Ioi {μMin μMax : ℝ} (hMin : 0 < μMin) (hMax : 0 < μMax) :
    Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) ⊆ Set.Ioi 0 :=
  fun _ hr ↦ (rMinParam_pos hMin hMax).trans_le hr.1

private lemma boundaryXi_pos {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hr : 0 < r) : 0 < boundaryXi lam μ₁ μ₂ r := by
  let q : ℕ × ℕ := (0, ⌊kappaBound lam μ₁ μ₂ r⌋₊ + 1)
  have hk : 0 < kappaBound lam μ₁ μ₂ r :=
    (by norm_num : (0 : ℝ) < 8).trans (eight_lt_kappaBound (r := r) hlam hμ₁ hμ₂ hstab)
  have hqB : q ∈ boundarySetB lam μ₁ μ₂ r := by
    rw [mem_boundarySetB_iff]
    have hfl := Nat.lt_floor_add_one (kappaBound lam μ₁ μ₂ r)
    have hfl_le : (⌊kappaBound lam μ₁ μ₂ r⌋₊ : ℝ) ≤ kappaBound lam μ₁ μ₂ r := Nat.floor_le hk.le
    refine ⟨?_, ?_⟩ <;> simp only [q, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add,
      Nat.cast_one] <;> linarith [le_max_right r 1]
  exact (lyapunovPhi_pos_of_ne_zero hr (by simp [q])).trans_le (lyapunovPhi_le_boundaryXi hr hqB)

/-- Uniform exponential decay constant $\theta_* > 0$ when $\lambda < \mu_1 + \mu_2$ and
$0 < \mu_{\min} < \mu_{\max}$. -/
theorem thetaStar_pos {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax) :
    0 < thetaStar lam μ₁ μ₂ μMin μMax := by
  let I := Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)
  have hne : I.Nonempty := ⟨rMinParam μMin μMax,
    left_mem_Icc.mpr (rMinParam_lt_rMaxParam hMin hMinMax).le⟩
  have hcont : ContinuousOn (fun r ↦ thetaExp lam μ₁ μ₂ r * Real.sqrt (min r 1 / 2)) I :=
    (continuousOn_thetaScaled (by positivity)).mono
      (Icc_rMinMax_subset_Ioi hMin (hMin.trans hMinMax))
  obtain ⟨r₀, hr₀I, hr₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hr₀_pos : 0 < r₀ := (Icc_rMinMax_subset_Ioi hMin (hMin.trans hMinMax)) hr₀I
  have hθ₀ : 0 < thetaExp lam μ₁ μ₂ r₀ * Real.sqrt (min r₀ 1 / 2) :=
    mul_pos (thetaExp_pos hlam hμ₁ hμ₂ hstab hr₀_pos)
      (Real.sqrt_pos.mpr (div_pos (lt_min hr₀_pos zero_lt_one) (by norm_num)))
  have hInf_eq : thetaStar lam μ₁ μ₂ μMin μMax =
      thetaExp lam μ₁ μ₂ r₀ * Real.sqrt (min r₀ 1 / 2) := by
    rw [thetaStar_def]
    refine le_antisymm (csInf_le (isCompact_Icc.bddBelow_image hcont) ⟨r₀, hr₀I, rfl⟩) ?_
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hr₀_min hr
  rwa [hInf_eq]

/-- Pointwise dominance $\theta_* \le \theta_r \sqrt{(r \wedge 1) / 2}$ on
$r \in [r_{\min}, r_{\max}]$. -/
lemma thetaStar_le {lam μ₁ μ₂ μMin μMax r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hMin : 0 < μMin) (hMax : 0 < μMax)
    (hr : r ∈ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)) :
    thetaStar lam μ₁ μ₂ μMin μMax ≤ thetaExp lam μ₁ μ₂ r * Real.sqrt (min r 1 / 2) := by
  have hcont := (continuousOn_thetaScaled (by positivity : lam + μ₁ + μ₂ ≠ 0)).mono
    (Icc_rMinMax_subset_Ioi hMin hMax)
  rw [thetaStar_def]
  exact csInf_le (isCompact_Icc.bddBelow_image hcont) ⟨r, hr, rfl⟩

/-- Uniform emptying probability constant $p_* \in (0, 1)$ when $\lambda < \mu_1 + \mu_2$ and
$0 < \mu_{\min} < \mu_{\max}$. -/
theorem pStar_mem_Ioo {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax) :
    0 < pStar lam μ₁ μ₂ μMin μMax ∧ pStar lam μ₁ μ₂ μMin μMax < 1 := by
  let I := Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)
  have hne : I.Nonempty := ⟨rMinParam μMin μMax,
    left_mem_Icc.mpr (rMinParam_lt_rMaxParam hMin hMinMax).le⟩
  have hcont : ContinuousOn (emptyProbP lam μ₁ μ₂) I :=
    (continuousOn_emptyProbP hlam hμ₁ hμ₂).mono
      (Icc_rMinMax_subset_Ioi hMin (hMin.trans hMinMax))
  obtain ⟨r₀, hr₀I, hr₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hInf_eq : pStar lam μ₁ μ₂ μMin μMax = emptyProbP lam μ₁ μ₂ r₀ := by
    rw [pStar_def]
    refine le_antisymm (csInf_le (isCompact_Icc.bddBelow_image hcont) ⟨r₀, hr₀I, rfl⟩) ?_
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hr₀_min hr
  rw [hInf_eq]
  exact emptyProbP_mem_Ioo hlam hμ₁ hμ₂ hstab

/-- Pointwise dominance $p_* \le p_r$ on $r \in [r_{\min}, r_{\max}]$. -/
lemma pStar_le {lam μ₁ μ₂ μMin μMax r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hMin : 0 < μMin) (hMax : 0 < μMax)
    (hr : r ∈ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)) :
    pStar lam μ₁ μ₂ μMin μMax ≤ emptyProbP lam μ₁ μ₂ r := by
  have hcont := (continuousOn_emptyProbP hlam hμ₁ hμ₂).mono (Icc_rMinMax_subset_Ioi hMin hMax)
  rw [pStar_def]
  exact csInf_le (isCompact_Icc.bddBelow_image hcont) ⟨r, hr, rfl⟩

/-- Positivity of the uniform scaled boundary offset $\xi_* > 0$ when $\lambda < \mu_1 + \mu_2$
and $0 < \mu_{\min} < \mu_{\max}$. -/
theorem xiStar_pos {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax) :
    0 < xiStar lam μ₁ μ₂ μMin μMax := by
  let I := Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)
  have hne : I.Nonempty := ⟨rMinParam μMin μMax,
    left_mem_Icc.mpr (rMinParam_lt_rMaxParam hMin hMinMax).le⟩
  have hcont : ContinuousOn (fun r ↦ Real.sqrt (boundaryXi lam μ₁ μ₂ r / (min r 1 / 2))) I :=
    (continuousOn_xiScaled lam μ₁ μ₂).mono (Icc_rMinMax_subset_Ioi hMin (hMin.trans hMinMax))
  obtain ⟨r₀, hr₀I, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hr₀_pos : 0 < r₀ := (Icc_rMinMax_subset_Ioi hMin (hMin.trans hMinMax)) hr₀I
  have hξ₀ : 0 < Real.sqrt (boundaryXi lam μ₁ μ₂ r₀ / (min r₀ 1 / 2)) :=
    Real.sqrt_pos.mpr (div_pos (boundaryXi_pos hlam hμ₁ hμ₂ hstab hr₀_pos)
      (div_pos (lt_min hr₀_pos zero_lt_one) (by norm_num)))
  have hSup_eq : xiStar lam μ₁ μ₂ μMin μMax =
      Real.sqrt (boundaryXi lam μ₁ μ₂ r₀ / (min r₀ 1 / 2)) := by
    rw [xiStar_def]
    refine le_antisymm ?_ (le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨r₀, hr₀I, rfl⟩)
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hr₀_max hr
  rwa [hSup_eq]

/-- Pointwise dominance $\sqrt{\xi_r / ((r \wedge 1) / 2)} \le \xi_*$ on
$r \in [r_{\min}, r_{\max}]$. -/
lemma le_xiStar {lam μ₁ μ₂ μMin μMax r : ℝ} (hMin : 0 < μMin) (hMax : 0 < μMax)
    (hr : r ∈ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax)) :
    Real.sqrt (boundaryXi lam μ₁ μ₂ r / (min r 1 / 2)) ≤ xiStar lam μ₁ μ₂ μMin μMax := by
  have hcont := (continuousOn_xiScaled lam μ₁ μ₂).mono (Icc_rMinMax_subset_Ioi hMin hMax)
  rw [xiStar_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨r, hr, rfl⟩

/-! ### 2. Single-episode exploitation overflow reduction and conditional bound -/

private lemma routeArrival_sedDecision_zero (r : ℝ) :
    routeArrival (sedDecision r (0, 0)) (0, 0) = sedFirstArrivalState r := by
  rw [sedFirstArrivalState_def]
  cases sedDecision r (0, 0) <;> rfl

private lemma singleEpisode_overflow_subset_busyReturn {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (st : LasedSummary) (α_k : ℕ)
    (hexpl : α_k ≤ min st.N₁ st.N₂) (m : ℕ) :
    {ω' : SystemSample | ∃ n : ℕ, (n : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω' ∧
        m < max (singleEpisodeRun st α_k n ω').q.1 (singleEpisodeRun st α_k n ω').q.2}
      ≤ᵐ[systemMeasure lam μ₁ μ₂]
    {ω' : SystemSample | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ sedBusyReturnTime st.rBar ω' ∧
        m < max (sedQueueProcess st.rBar (0, 0) t ω').1
          (sedQueueProcess st.rBar (0, 0) t ω').2} := by
  filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
    ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω' ⟨hpos, hω'⟩ harr
  rintro ⟨n, hn_le, hn_gt⟩
  obtain ⟨j₀, hj₀⟩ := WithTop.ne_top_iff_exists.mp harr
  have hj₀' : sedFirstArrivalEpoch ω' = WithTop.some j₀ := hj₀.symm
  have hj₀_hit : hittingAfter epochMark {EventMark.arrival} 0 ω' = WithTop.some j₀ := by
    simpa only [sedFirstArrivalEpoch_apply] using hj₀'
  obtain ⟨hzero, hchain, hend⟩ :=
    (singleEpisodeRun_after_firstArrival_of_exploitOnly hexpl ω').2 j₀ hj₀_hit
  have hn_gt_j₀ : j₀ < n := by
    by_contra hle
    rw [hzero n (not_lt.mp hle)] at hn_gt
    simp at hn_gt
  set u : ℕ := n - (j₀ + 1)
  have hn_eq : j₀ + 1 + u = n := by omega
  have hch_eq : exploitChain st.rBar (routeArrival (sedDecision st.rBar (0, 0)) (0, 0)) =
      sedEpochChain st.rBar (sedFirstArrivalState st.rBar) := by
    ext k ω₁ : 2
    rw [routeArrival_sedDecision_zero, exploitChain_eq_sedEpochChain]
  let τ₁ : WithTop ℕ :=
    sedEpochEntrance st.rBar (sedFirstArrivalState st.rBar) {(0, 0)} (shiftSample (j₀ + 1) ω')
  have hend' : singleEpisodeEndEpoch st α_k ω' = ((j₀ + 1 : ℕ) : WithTop ℕ) + τ₁ := by
    simpa only [τ₁, sedEpochEntrance_apply, hch_eq] using hend
  have hu_le : (u : WithTop ℕ) ≤ τ₁ := by
    cases hτ : τ₁ with
    | top => exact le_top
    | coe U =>
      rw [hend', hτ, ← hn_eq, Nat.cast_withTop, Nat.cast_withTop, ← WithTop.coe_add,
        WithTop.coe_le_coe] at hn_le
      exact WithTop.coe_le_coe.mpr (Nat.le_of_add_le_add_left hn_le)
  have hu_hit : (u : WithTop ℕ) ≤ hittingAfter
      (exploitChain st.rBar (routeArrival (sedDecision st.rBar (0, 0)) (0, 0))) {(0, 0)} 0
      (shiftSample (j₀ + 1) ω') := by
    simpa only [τ₁, sedEpochEntrance_apply, hch_eq] using hu_le
  have hsh_pos : ∀ j, 0 < epochDelta j (shiftSample (j₀ + 1) ω') := fun j ↦ by
    rw [epochDelta_shiftSample]; exact hpos (j₀ + 1 + j)
  have hsh_ω' : Tendsto (fun j ↦ epochTime j (shiftSample (j₀ + 1) ω')) atTop atTop :=
    tendsto_epochTime_shiftSample hω' (j₀ + 1)
  let t : ℝ≥0 := epochTime (j₀ + 1) ω' + epochTime u (shiftSample (j₀ + 1) ω')
  refine ⟨t, ?_, ?_⟩
  · rw [sedBusyReturnTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h harr, hj₀',
      WithTop.untopD_coe]
    cases hτ : τ₁ with
    | top =>
      have htop : sedEntranceTime st.rBar (sedFirstArrivalState st.rBar) {(0, 0)}
          (shiftSample (j₀ + 1) ω') = ⊤ := by
        by_contra hne
        have he := (sedEntranceTime_ne_top_iff_sedEpochEntrance_ne_top st.rBar
          (sedFirstArrivalState st.rBar) {(0, 0)} hsh_pos hsh_ω').mp hne
        exact he hτ
      rw [htop, WithTop.add_top]
      exact le_top
    | coe U =>
      have huU : u ≤ U := WithTop.coe_le_coe.mp (hτ ▸ hu_le)
      have hEnt := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq st.rBar
        (sedFirstArrivalState st.rBar) {(0, 0)} hsh_pos hsh_ω' hτ).1
      rw [hEnt, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact add_le_add le_rfl (monotone_epochTime (shiftSample (j₀ + 1) ω') huU)
  · have hq_eq : sedQueueProcess st.rBar (0, 0) t ω' = (singleEpisodeRun st α_k n ω').q := by
      dsimp only [t]
      rw [sedQueueProcess_add_firstArrival_eq_shiftSample st.rBar hω' hj₀' _,
        sedQueueProcess_epochTime st.rBar (sedFirstArrivalState st.rBar) hsh_pos hsh_ω' u,
        ← routeArrival_sedDecision_zero, ← exploitChain_eq_sedEpochChain, ← hchain u hu_hit,
        hn_eq]
    rwa [hq_eq]

private lemma probReal_singleEpisode_overflow_le {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) (st : LasedSummary)
    (hr_mem : st.rBar ∈ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax))
    (α_k : ℕ) (hexpl : α_k ≤ min st.N₁ st.N₂) {m : ℕ}
    (hm_xi : xiStar lam μ₁ μ₂ μMin μMax ≤ (m : ℝ)) :
    (systemMeasure lam μ₁ μ₂).real
        {ω' : SystemSample | ∃ n : ℕ, (n : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω' ∧
          m < max (singleEpisodeRun st α_k n ω').q.1 (singleEpisodeRun st α_k n ω').q.2} ≤
      (pStar lam μ₁ μ₂ μMin μMax)⁻¹ *
        Real.exp (-thetaStar lam μ₁ μ₂ μMin μMax *
          ((m : ℝ) - xiStar lam μ₁ μ₂ μMin μMax)) := by
  let P := systemMeasure lam μ₁ μ₂
  have hMax : 0 < μMax := hMin.trans hMinMax
  have hr_pos : 0 < st.rBar := (rMinParam_pos hMin hMax).trans_le hr_mem.1
  have hmono : P.real {ω' | ∃ n : ℕ, (n : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω' ∧
        m < max (singleEpisodeRun st α_k n ω').q.1 (singleEpisodeRun st α_k n ω').q.2} ≤
      P.real {ω' | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ sedBusyReturnTime st.rBar ω' ∧
        m < max (sedQueueProcess st.rBar (0, 0) t ω').1
          (sedQueueProcess st.rBar (0, 0) t ω').2} :=
    ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (singleEpisode_overflow_subset_busyReturn hlam hμ₁ hμ₂ st α_k hexpl m))
  have hbp := lem_overflow_bp hlam hμ₁ hμ₂ hstab hr_pos (m := m)
  have hp_pos : 0 < pStar lam μ₁ μ₂ μMin μMax :=
    (pStar_mem_Ioo hlam hμ₁ hμ₂ hstab hMin hMinMax).1
  have hp_inv_le : (emptyProbP lam μ₁ μ₂ st.rBar)⁻¹ ≤ (pStar lam μ₁ μ₂ μMin μMax)⁻¹ :=
    inv_anti₀ hp_pos (pStar_le hlam hμ₁ hμ₂ hMin hMax hr_mem)
  let s : ℝ := Real.sqrt (min st.rBar 1 / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (lt_min hr_pos zero_lt_one) (by norm_num))
  have hξ_eq : Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar) / s =
      Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar / (min st.rBar 1 / 2)) :=
    (Real.sqrt_div (boundaryXi_pos hlam hμ₁ hμ₂ hstab hr_pos).le (min st.rBar 1 / 2)).symm
  have hξ_le : Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar) / s ≤ xiStar lam μ₁ μ₂ μMin μMax :=
    hξ_eq ▸ le_xiStar hMin hMax hr_mem
  have hθ_pos : 0 < thetaStar lam μ₁ μ₂ μMin μMax :=
    thetaStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax
  have hθ_le : thetaStar lam μ₁ μ₂ μMin μMax ≤ thetaExp lam μ₁ μ₂ st.rBar * s :=
    thetaStar_le hlam hμ₁ hμ₂ hMin hMax hr_mem
  have hsub_nn : 0 ≤ (m : ℝ) - xiStar lam μ₁ μ₂ μMin μMax := sub_nonneg.mpr hm_xi
  have hsub_le : (m : ℝ) - xiStar lam μ₁ μ₂ μMin μMax ≤
      (m : ℝ) - Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar) / s := sub_le_sub_left hξ_le _
  have hprod_eq : thetaExp lam μ₁ μ₂ st.rBar * ((m : ℝ) * s -
      Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar)) =
      (thetaExp lam μ₁ μ₂ st.rBar * s) *
        ((m : ℝ) - Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar) / s) := by
    field_simp [hs_pos.ne']
  have hexp_arg : thetaStar lam μ₁ μ₂ μMin μMax * ((m : ℝ) - xiStar lam μ₁ μ₂ μMin μMax) ≤
      thetaExp lam μ₁ μ₂ st.rBar * ((m : ℝ) * s - Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar)) := by
    rw [hprod_eq]
    exact mul_le_mul hθ_le hsub_le hsub_nn (hθ_pos.le.trans hθ_le)
  have hexp_le : Real.exp (-thetaExp lam μ₁ μ₂ st.rBar *
        ((m : ℝ) * s - Real.sqrt (boundaryXi lam μ₁ μ₂ st.rBar))) ≤
      Real.exp (-thetaStar lam μ₁ μ₂ μMin μMax * ((m : ℝ) - xiStar lam μ₁ μ₂ μMin μMax)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hpr_pos : 0 < (emptyProbP lam μ₁ μ₂ st.rBar)⁻¹ :=
    inv_pos.mpr (emptyProbP_mem_Ioo hlam hμ₁ hμ₂ hstab).1
  refine hmono.trans (hbp.trans ?_)
  exact mul_le_mul hp_inv_le hexp_le (Real.exp_pos _).le (inv_nonneg.mpr hp_pos.le)

/-- **Joint Overflow--No-Exploration Tail Bound**: for $k \ge 2$ with safety radius
$m(k) \ge \xi_*$,
$\mathbb{P}(\mathcal{E}_{\mathrm{ovf}}^{(k)} \cap (\mathcal{E}_{\mathrm{explr}}^{(k)})^c) \le
\mathbb{P}((\mathcal{E}_{\mathrm{explr}}^{(k)})^c) \, p_*^{-1}
\exp(-\theta_* (m(k) - \xi_*))$. -/
theorem lem_overflow_inter {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (c₁ : ℝ) (α : ℕ → ℕ) {k : ℕ} (hk2 : 2 ≤ k)
    (hxi : xiStar lam μ₁ μ₂ μMin μMax ≤ (safetyRadius c₁ k : ℝ)) :
    (systemMeasure lam μ₁ μ₂).real
        (ovfEvent μMin μMax c₁ α k ∩ (explrEvent μMin μMax α k)ᶜ) ≤
      (systemMeasure lam μ₁ μ₂).real (explrEvent μMin μMax α k)ᶜ *
        ((pStar lam μ₁ μ₂ μMin μMax)⁻¹ *
          Real.exp (-thetaStar lam μ₁ μ₂ μMin μMax *
            ((safetyRadius c₁ k : ℝ) - xiStar lam μ₁ μ₂ μMin μMax))) := by
  let P := systemMeasure lam μ₁ μ₂
  have hk1 : 1 ≤ k := by omega
  have hfin_k := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax α k hk1
  let E : Set SystemSample := (explrEvent μMin μMax α k)ᶜ
  have hE_F : MeasurableSet[episodeFiltration μMin μMax α (k - 1)] E := by
    rw [show E = (explrEvent μMin μMax α k)ᶜ from rfl, explrEvent_def]
    have hZ := measurable_lasedSummaryAt_episodeFiltration μMin μMax α hk1
    have hN : Measurable[episodeFiltration μMin μMax α (k - 1)] fun ω ↦
        min (lasedCumDepartures μMin μMax α k .one ω)
          (lasedCumDepartures μMin μMax α k .two ω) := by
      simp only [lasedCumDepartures_one, lasedCumDepartures_two]
      exact (measurable_lasedSummary_N₁.comp hZ).min (measurable_lasedSummary_N₂.comp hZ)
    exact (hN (MeasurableSet.of_discrete (s := Set.Iio (α k)))).compl
  have hE_amb : MeasurableSet E := (measurableSet_explrEvent μMin μMax α k).compl
  have hOvf_amb : MeasurableSet (ovfEvent μMin μMax c₁ α k) :=
    measurableSet_ovfEvent μMin μMax c₁ α k
  let S_ovf : Set (LasedSummary × SystemSample) :=
    {p | ∃ m : ℕ, (m : WithTop ℕ) ≤ singleEpisodeEndEpoch p.1 (α k) p.2 ∧
      safetyRadius c₁ k < max (singleEpisodeRun p.1 (α k) m p.2).q.1
        (singleEpisodeRun p.1 (α k) m p.2).q.2}
  have hS_m : MeasurableSet S_ovf :=
    measurableSet_singleEpisode_overflow_uncurry (α k) (safetyRadius c₁ k)
  let g : LasedSummary × SystemSample → ℝ := S_ovf.indicator (fun _ ↦ (1 : ℝ))
  have hg_m : StronglyMeasurable g := (measurable_const.indicator hS_m).stronglyMeasurable
  have hg_bdd : ∀ p, |g p| ≤ 1 := fun p ↦ by
    dsimp only [g, Set.indicator]
    split_ifs <;> norm_num
  let h : SystemSample → ℝ := fun ω ↦
    if episodeStartEpoch μMin μMax α k ω ≠ ⊤ then
      g (lasedSummaryAt μMin μMax α k ω,
        shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)
    else 0
  have hh_m : Measurable h := by
    have hm_top : MeasurableSet {ω | episodeStartEpoch μMin μMax α k ω ≠ ⊤} :=
      ((measurable_episodeStartEpoch μMin μMax α k) (measurableSet_singleton ⊤)).compl
    have hm_arg : Measurable fun ω ↦ (lasedSummaryAt μMin μMax α k ω,
        shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) :=
      (measurable_lasedSummaryAt μMin μMax α k).prodMk
        (measurable_shiftSample_episodeStartEpoch μMin μMax α k)
    exact Measurable.ite hm_top (hg_m.measurable.comp hm_arg) measurable_const
  have hh_int : Integrable h P :=
    Integrable.of_bound hh_m.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp only [h]
      split_ifs
      · exact hg_bdd _
      · norm_num)
  have hLHS_eq : P.real (ovfEvent μMin μMax c₁ α k ∩ E) = ∫ ω in E, h ω ∂P := by
    have hind_int : Integrable ((ovfEvent μMin μMax c₁ α k).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hOvf_amb
    have hae : (ovfEvent μMin μMax c₁ α k).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] h := by
      filter_upwards [hfin_k] with ω hfin
      dsimp only [h, g, S_ovf]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hfin hn]
      by_cases hω : ω ∈ ovfEvent μMin μMax c₁ α k
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (by simpa [ovfEvent_def] using hω)]
      · rw [Set.indicator_of_notMem hω,
          Set.indicator_of_notMem (by simpa [ovfEvent_def] using hω)]
    rw [← setIntegral_congr_ae hE_amb (hae.mono fun _ hω _ ↦ hω),
      setIntegral_indicator hOvf_amb, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  let B : ℝ := (pStar lam μ₁ μ₂ μMin μMax)⁻¹ *
    Real.exp (-thetaStar lam μ₁ μ₂ μMin μMax *
      ((safetyRadius c₁ k : ℝ) - xiStar lam μ₁ μ₂ μMin μMax))
  have hce := condExp_singleEpisode_eq_integral hlam hμ₁ hμ₂ α hk1 hfin_k hg_m hg_bdd
  have hRHS_ae : ∀ᵐ ω ∂P, ω ∈ E →
      P[h | episodeFiltration μMin μMax α (k - 1)] ω ≤ B := by
    filter_upwards [hce, hfin_k] with ω hω_ce hω_fin hω_E
    rw [hω_ce, ite_eq_left_iff.mpr fun hn ↦ absurd hω_fin hn]
    have hslice_eq : ∫ ω', g (lasedSummaryAt μMin μMax α k ω, ω') ∂P =
        P.real {ω' : SystemSample | ∃ m : ℕ,
          (m : WithTop ℕ) ≤ singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k) ω' ∧
          safetyRadius c₁ k < max (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m ω').q.1
            (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) m ω').q.2} := by
      let st := lasedSummaryAt μMin μMax α k ω
      let T : Set SystemSample := {ω' | (st, ω') ∈ S_ovf}
      have hT_m : MeasurableSet T := hS_m.preimage (measurable_const.prodMk measurable_id)
      have heq_g : (fun ω' ↦ g (st, ω')) = T.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'
        simp [g, T, Set.indicator]
      rw [heq_g, integral_indicator_const (1 : ℝ) hT_m, smul_eq_mul, mul_one]
      rfl
    have hr_mem : (lasedSummaryAt μMin μMax α k ω).rBar ∈
        Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
      rw [← lasedRBar_def]
      exact lasedRBar_mem_Icc hMin hMinMax α hk2 hω_fin
    have hexpl : α k ≤ min (lasedSummaryAt μMin μMax α k ω).N₁
        (lasedSummaryAt μMin μMax α k ω).N₂ := by
      simpa only [E, explrEvent_def, lasedCumDepartures_one, lasedCumDepartures_two,
        mem_compl_iff, mem_ofPred_eq, not_lt] using hω_E
    rw [hslice_eq]
    exact probReal_singleEpisode_overflow_le hlam hμ₁ hμ₂ hstab hMin hMinMax _ hr_mem (α k) hexpl
      hxi
  have hset_ce := setIntegral_condExp ((episodeFiltration μMin μMax α).le (k - 1)) hh_int hE_F
  rw [hLHS_eq, ← hset_ce]
  refine (setIntegral_mono_ae_restrict integrable_condExp.integrableOn
    (integrable_const B).integrableOn ((ae_restrict_iff' hE_amb).mpr hRHS_ae)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

/-- **Conditional Overflow Bound**: for $k \ge 2$ with
$m(k) \ge \xi_*$, the conditional probability $\mathbb{P}(\mathcal{E}_{\mathrm{ovf}}^{(k)}
\mid (\mathcal{E}_{\mathrm{explr}}^{(k)})^c)$ is at most
$p_*^{-1} \exp(-\theta_* (m(k) - \xi_*))$. -/
theorem lem_overflow_cond {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (c₁ : ℝ) (α : ℕ → ℕ) {k : ℕ} (hk2 : 2 ≤ k)
    (hxi : xiStar lam μ₁ μ₂ μMin μMax ≤ (safetyRadius c₁ k : ℝ)) :
    ((systemMeasure lam μ₁ μ₂)[| (explrEvent μMin μMax α k)ᶜ]).real
        (ovfEvent μMin μMax c₁ α k) ≤
      (pStar lam μ₁ μ₂ μMin μMax)⁻¹ *
        Real.exp (-thetaStar lam μ₁ μ₂ μMin μMax *
          ((safetyRadius c₁ k : ℝ) - xiStar lam μ₁ μ₂ μMin μMax)) := by
  let P := systemMeasure lam μ₁ μ₂
  let E : Set SystemSample := (explrEvent μMin μMax α k)ᶜ
  have hE_m : MeasurableSet E := (measurableSet_explrEvent μMin μMax α k).compl
  by_cases hE0 : P E = 0
  · rw [show P[| E] = 0 from cond_eq_zero_of_meas_eq_zero hE0]
    simp only [FunLike.coe_zero, Pi.zero_apply, measureReal_def, ENNReal.toReal_zero]
    have hp := (pStar_mem_Ioo hlam hμ₁ hμ₂ hstab hMin hMinMax).1
    positivity
  · have hE_pos : 0 < P.real E := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hE0 (measure_ne_top P E)
    have hcond_eq : (P[| E]).real (ovfEvent μMin μMax c₁ α k) =
        P.real (ovfEvent μMin μMax c₁ α k ∩ E) / P.real E := by
      change (P[ovfEvent μMin μMax c₁ α k | E]).toReal = _
      rw [cond_apply hE_m P (ovfEvent μMin μMax c₁ α k), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, Set.inter_comm, inv_mul_eq_div]
    rw [hcond_eq, div_le_iff₀ hE_pos, mul_comm _ (P.real E)]
    exact lem_overflow_inter hlam hμ₁ hμ₂ hstab hMin hMinMax c₁ α hk2 hxi

/-- **Asymptotic Conditional Overflow Bound (`\label{lem:overflow}`, explicit constants)**:
for any $c_1 > 0$ and exploration schedule $\alpha$, there exists $k_0 \ge 1$ such that for all
$k \ge k_0$, $\mathbb{P}(\mathcal{E}_{\mathrm{ovf}}^{(k)} \mid
(\mathcal{E}_{\mathrm{explr}}^{(k)})^c) \le p_*^{-1} \exp(-\theta_* (m(k) - \xi_*))$. -/
theorem lem_overflow {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (α : ℕ → ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      ((systemMeasure lam μ₁ μ₂)[| (explrEvent μMin μMax α k)ᶜ]).real
          (ovfEvent μMin μMax c₁ α k) ≤
        (pStar lam μ₁ μ₂ μMin μMax)⁻¹ *
          Real.exp (-thetaStar lam μ₁ μ₂ μMin μMax *
            ((safetyRadius c₁ k : ℝ) - xiStar lam μ₁ μ₂ μMin μMax)) := by
  let N : ℕ := ⌈xiStar lam μ₁ μ₂ μMin μMax⌉₊
  obtain ⟨k₁, hk₁⟩ := (tendsto_atTop_atTop.mp (tendsto_safetyRadius_atTop hc₁)) N
  refine ⟨max k₁ 2, le_trans (by omega) (le_max_right k₁ 2), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right k₁ 2).trans hk
  have hkN : N ≤ safetyRadius c₁ k := hk₁ k ((le_max_left k₁ 2).trans hk)
  have hxi : xiStar lam μ₁ μ₂ μMin μMax ≤ (safetyRadius c₁ k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hkN)
  exact lem_overflow_cond hlam hμ₁ hμ₂ hstab hMin hMinMax c₁ α hk2 hxi

/-- **Asymptotic Conditional Overflow Bound (`\label{lem:overflow}`, existential constants)**:
statement matching `\label{lem:overflow}` (`ProofOutline.tex:246-256`) with
$p_*, \xi_*, \theta_* \in (0, \infty)$. -/
theorem lem_overflow_exists {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (α : ℕ → ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ p_s ξ_s θ_s : ℝ, 0 < p_s ∧ 0 < ξ_s ∧ 0 < θ_s ∧
      ∀ k ≥ k₀,
        ((systemMeasure lam μ₁ μ₂)[| (explrEvent μMin μMax α k)ᶜ]).real
            (ovfEvent μMin μMax c₁ α k) ≤
          p_s⁻¹ * Real.exp (-θ_s * ((safetyRadius c₁ k : ℝ) - ξ_s)) := by
  obtain ⟨k₀, hk₀, h⟩ := lem_overflow hlam hμ₁ hμ₂ hstab hMin hMinMax hc₁ α
  exact ⟨k₀, hk₀, pStar lam μ₁ μ₂ μMin μMax, xiStar lam μ₁ μ₂ μMin μMax,
    thetaStar lam μ₁ μ₂ μMin μMax,
    (pStar_mem_Ioo hlam hμ₁ hμ₂ hstab hMin hMinMax).1,
    xiStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax,
    thetaStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax, h⟩

end Papers.arxiv_2609_06881
end
