module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Xu, Bohui Wang, Shuai Liu, Chao
   Shen, Xiangyu Meng, Guanghui Wen, "A Network Transformation Mapping Approach to
   Synchronization of Multi-Agent Systems With Disconnected Switching Topologies",
   arXiv:2604.23203, https://arxiv.org/abs/2604.23203. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23203.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Disproofs of Adaptive Pinning and Jointly Connected Synchronization Claims

`0`-`sorry` refutations under standard Lean axioms for Theorem 3 (`\label{thm1}`) and Corollary 1,
together with non-vacuity witnesses (`exists_nonvacuous_adaptive_witness`) and universal exponential
divergence bounds (`adaptiveTrajectory_exp_lower_bound`) on `adaptiveNets2`.
-/

namespace Papers.arxiv_2604_23203
open Filter Matrix MeasureTheory ProbabilityTheory BigOperators
open scoped NNReal ENNReal
public section
noncomputable section

/-! ### 1. General ODE Gluing, A Priori Extension, and MVT Barrier Helpers -/

private lemma exists_unique_find_index {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    {s : ℝ} (hs : 0 ≤ s) : ∃ k : ℕ, t k ≤ s ∧ s < t (k + 1) := by
  obtain ⟨ht0, _, htend⟩ := isSwitchingPartition_def t ▸ ht
  have hex : ∃ n : ℕ, s < t (n + 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp htend) (s + 1))
    exact ⟨N, lt_of_lt_of_le (by linarith) (hN (N + 1) (Nat.le_succ N))⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero => simpa [ht0] using hs
  | succ m => exact not_lt.mp (Nat.find_min hex (hk ▸ Nat.lt_succ_self m))

private noncomputable def switchIndex {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    {s : ℝ} (hs : 0 ≤ s) : ℕ := by
  classical
  exact Nat.find (exists_unique_find_index ht hs)

private lemma switchIndex_mem_Ico {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    {s : ℝ} (hs : 0 ≤ s) : t (switchIndex ht hs) ≤ s ∧ s < t (switchIndex ht hs + 1) := by
  classical
  exact Nat.find_spec (exists_unique_find_index ht hs)

private lemma switchIndex_eq_of_mem_Ico {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    {k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsk : s ∈ Set.Ico (t k) (t (k + 1))) :
    switchIndex ht hs = k := by
  have hmem := switchIndex_mem_Ico ht hs
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hmem.2, hsk.1, hmono.monotone (Nat.succ_le_of_lt hlt)]
  · linarith [hmem.1, hsk.2, hmono.monotone (Nat.succ_le_of_lt hgt)]

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hnn : ∀ s ∈ Set.Ioo a b, 0 ≤ f' s) : MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hfc.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun s hs ↦ hff' s (Set.Ioo_subset_Ioo hx.1 hy.2 hs))
    have hdiv : 0 ≤ (f y - f x) / (y - x) := hslope ▸ hnn c (Set.Ioo_subset_Ioo hx.1 hy.2 hc)
    linarith [(div_nonneg_iff.mp hdiv).elim (·.1) (fun h ↦ by linarith)]

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hnp : ∀ s ∈ Set.Ioo a b, f' s ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hfc.neg
    (fun s hs ↦ (hff' s hs).neg) (fun s hs ↦ neg_nonneg.mpr (hnp s hs))
  exact fun x hx y hy hxy ↦ by simpa [neg_le_neg_iff] using hmono hx hy hxy

/-- A continuous piecewise-differentiable function starting `≥ 1` with nonnegative derivative
remains `≥ 1` on `[0, ∞)`. -/
theorem nonneg_ge_one_of_piecewise_hasDerivAt_nonneg {t : ℕ → ℝ}
    (ht : IsSwitchingPartition t) {γ : ℝ → ℝ} (hγc : ContinuousOn γ (Set.Ici 0))
    (hγ0 : 1 ≤ γ 0)
    (hd : ∀ k : ℕ, ∃ γ' : ℝ → ℝ,
      ∀ r ∈ Set.Ioo (t k) (t (k + 1)), HasDerivAt γ (γ' r) r ∧ 0 ≤ γ' r) :
    ∀ s : ℝ, 0 ≤ s → 1 ≤ γ s := by
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  have hstep : ∀ k : ℕ, 1 ≤ γ (t k) → ∀ τ ∈ Set.Icc (t k) (t (k + 1)), 1 ≤ γ τ := fun k hk τ hτ ↦ by
    obtain ⟨γ', hγ'⟩ := hd k
    exact hk.trans (monotoneOn_Icc_of_hasDerivAt_nonneg
      (hγc.mono (fun _ h ↦ (ht0 ▸ hmono.monotone (Nat.zero_le k)).trans h.1))
      (fun r hr ↦ (hγ' r hr).1) (fun r hr ↦ (hγ' r hr).2)
      ⟨le_rfl, (hmono (Nat.lt_succ_self k)).le⟩ hτ hτ.1)
  have hind : ∀ k : ℕ, 1 ≤ γ (t k) ∧ ∀ τ ∈ Set.Icc (t k) (t (k + 1)), 1 ≤ γ τ := fun k ↦ by
    induction k with
    | zero =>
      have h0 : 1 ≤ γ (t 0) := by simpa [ht0] using hγ0
      exact ⟨h0, hstep 0 h0⟩
    | succ k ih =>
      have hk := ih.2 (t (k + 1)) ⟨(hmono (Nat.lt_succ_self k)).le, le_rfl⟩
      exact ⟨hk, hstep (k + 1) hk⟩
  intro s hs; have hmem := switchIndex_mem_Ico ht hs
  exact (hind (switchIndex ht hs)).2 s ⟨hmem.1, hmem.2.le⟩

private lemma barrier_nonneg_of_exp_deriv_pos {a b r : ℝ} {g w α : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hga : 0 ≤ g a)
    (hw_pos : ∀ s ∈ Set.Icc a b, (∀ τ ∈ Set.Icc a s, 0 ≤ g τ) → 0 < w s)
    (hα_nn : ∀ s ∈ Set.Ioo a b, 0 ≤ α s)
    (hg_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt g (w s + (r - α s) * g s) s) :
    ∀ s ∈ Set.Icc a b, 0 ≤ g s := by
  by_contra hnot; push Not at hnot
  obtain ⟨s_neg, hs_neg_mem, hs_neg⟩ := hnot
  let E : Set ℝ := {s ∈ Set.Icc a b | g s < 0}
  have hE_ne : E.Nonempty := ⟨s_neg, hs_neg_mem, hs_neg⟩
  have hE_bdd : BddBelow E := ⟨a, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf E
  have hs₀_mem : s₀ ∈ Set.Icc a b :=
    ⟨le_csInf hE_ne (fun _ hs ↦ hs.1.1), (csInf_le hE_bdd ⟨hs_neg_mem, hs_neg⟩).trans hs_neg_mem.2⟩
  have hge_before : ∀ τ ∈ Set.Ico a s₀, 0 ≤ g τ := fun τ hτ ↦
    not_lt.mp fun hlt ↦ absurd (csInf_le hE_bdd ⟨⟨hτ.1, hτ.2.le.trans hs₀_mem.2⟩, hlt⟩)
      (not_le.mpr hτ.2)
  have hgs₀ : 0 ≤ g s₀ := by
    rcases eq_or_lt_of_le hs₀_mem.1 with heq | hlt
    · exact heq ▸ hga
    · by_contra hlt_neg; push Not at hlt_neg
      have hnh := ((hg_cont s₀ hs₀_mem).mono
        (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs₀_mem.2))).eventually
        (Iio_mem_nhds hlt_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnh
      obtain ⟨ε, hε, hε_lt⟩ := hnh
      have hτ : max a (s₀ - ε / 2) ∈ Set.Ico a s₀ := ⟨le_max_left _ _, max_lt hlt (by linarith)⟩
      have hd : dist (max a (s₀ - ε / 2)) s₀ < ε := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hτ.2])]
        linarith [le_max_right a (s₀ - ε / 2)]
      linarith [hge_before _ hτ, hε_lt hd hτ]
  have hs₀_lt_b : s₀ < b := lt_of_le_of_ne hs₀_mem.2 fun heq ↦ by
    have : s_neg = s₀ := le_antisymm (hs_neg_mem.2.trans_eq heq.symm)
      (csInf_le hE_bdd ⟨hs_neg_mem, hs_neg⟩)
    linarith [this ▸ hs_neg, hgs₀]
  have hw₀ := hw_pos s₀ hs₀_mem fun τ hτ ↦
    (eq_or_lt_of_le hτ.2).elim (· ▸ hgs₀) (fun hlt ↦ hge_before τ ⟨hτ.1, hlt⟩)
  have hnhds := (hw_cont s₀ hs₀_mem).eventually (Ioi_mem_nhds hw₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  obtain ⟨s₁, hs₁_E, hs₁_lt⟩ := (csInf_lt_iff hE_bdd hE_ne).mp
    (lt_min hs₀_lt_b (show s₀ < s₀ + δ by linarith))
  have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne (csInf_le hE_bdd hs₁_E)
    fun heq ↦ absurd (heq ▸ hs₁_E).2 (not_lt.mpr hgs₀)
  let F : Set ℝ := {s ∈ Set.Icc s₀ s₁ | 0 ≤ g s}
  have hF_closed : IsClosed F :=
    (hg_cont.mono (Set.Icc_subset_Icc hs₀_mem.1 hs₁_E.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hF_bdd : BddAbove F := ⟨s₁, fun _ hs ↦ hs.1.2⟩
  let s' : ℝ := sSup F
  have hs'_mem : s' ∈ F := hF_closed.csSup_mem ⟨s₀, ⟨le_rfl, hs₀_lt_s₁.le⟩, hgs₀⟩ hF_bdd
  have hs'_lt_s₁ : s' < s₁ :=
    lt_of_le_of_ne hs'_mem.1.2 fun heq ↦ by linarith [heq ▸ hs'_mem.2, hs₁_E.2]
  have hs'_neg : ∀ s ∈ Set.Ioo s' s₁, g s < 0 := fun s hs ↦ not_le.mp fun hge ↦
    absurd (le_csSup hF_bdd ⟨⟨hs'_mem.1.1.trans hs.1.le, hs.2.le⟩, hge⟩) (not_le.mpr hs.1)
  let h : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * g s
  have hh_deriv : ∀ s ∈ Set.Ioo s' s₁,
      HasDerivAt h (Real.exp (-r * s) * (w s - α s * g s)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-r * τ)) (-r * Real.exp (-r * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r)).exp
    exact (hexp.mul (hg_deriv s ⟨hs₀_mem.1.trans_lt (hs'_mem.1.1.trans_lt hs.1),
      hs.2.trans_le hs₁_E.1.2⟩)).congr_deriv (by ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun s ↦ Real.exp (-r * s) * (w s - α s * g s)) hs'_lt_s₁
    ((by fun_prop : Continuous (fun s ↦ Real.exp (-r * s))).continuousOn.mul
      (hg_cont.mono (Set.Icc_subset_Icc (hs₀_mem.1.trans hs'_mem.1.1) hs₁_E.1.2))) hh_deriv
  have hc_ab : c ∈ Set.Ioo a b :=
    ⟨hs₀_mem.1.trans_lt (hs'_mem.1.1.trans_lt hc.1), hc.2.trans_le hs₁_E.1.2⟩
  have hc_dist : dist c s₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs'_mem.1.1, hc.1])]
    linarith [hc.2, (lt_min_iff.mp hs₁_lt).2]
  have hwc := hδ hc_dist ⟨hc_ab.1.le, hc_ab.2.le⟩
  have hneg : 0 ≤ -(α c * g c) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (hα_nn c hc_ab) (hs'_neg c hc).le)
  have hderiv_pos : 0 < Real.exp (-r * c) * (w c - α c * g c) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have hhs' : 0 ≤ h s' := mul_nonneg (Real.exp_pos _).le hs'_mem.2
  have hhs₁ : h s₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hs₁_E.2
  have hdiv_neg : (h s₁ - h s') / (s₁ - s') < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hs'_lt_s₁)
  linarith

/-- Triangle-inequality product difference bound `|a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d|`.
-/
theorem abs_mul_sub_mul_le (a b c d : ℝ) :
    |a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d| := by
  calc |a * b - c * d| = |(a - c) * b + c * (b - d)| := by ring_nf
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by simp only [abs_mul]

/-- Global Picard–Lindelöf ODE existence on `[a, b]` for `Fin 3 → ℝ` under a priori bounds. -/
theorem exists_Icc_ode_of_fin3_apriori {a b : ℝ} (hab : a < b)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y₀ : Fin 3 → ℝ) (R L K : ℝ≥0)
    (hy₀ : ∀ j : Fin 3, |y₀ j| ≤ R)
    (hL : ∀ y : Fin 3 → ℝ, (∀ j, |y j| ≤ (R : ℝ) + 1) → ∀ k : Fin 3, |F y k| ≤ L)
    (hK : ∀ y y' : Fin 3 → ℝ, (∀ j, |y j| ≤ (R : ℝ) + 1) → (∀ j, |y' j| ≤ (R : ℝ) + 1) →
      ∀ k : Fin 3, |F y k - F y' k| ≤ K * ‖y - y'‖)
    (hBound : ∀ (c : ℝ) (y : ℝ → Fin 3 → ℝ), a ≤ c → c ≤ b → y a = y₀ →
      (∀ s ∈ Set.Icc a c, HasDerivWithinAt y (F (y s)) (Set.Icc a c) s) →
      ∀ s ∈ Set.Icc a c, ∀ j : Fin 3, |y s j| ≤ R) :
    ∃ y : ℝ → Fin 3 → ℝ, y a = y₀ ∧
      ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (F (y s)) (Set.Icc a b) s := by
  have hmem : ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) ↑(R + 1), ∀ j, |y j| ≤ (R : ℝ) + 1 := by
    intro y hy j
    have hy' : ‖y‖ ≤ (R : ℝ) + 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, NNReal.coe_add, NNReal.coe_one] using hy
    exact (Real.norm_eq_abs (y j) ▸ norm_le_pi_norm y j).trans hy'
  have hLb : ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) ↑(R + 1), ‖F y‖ ≤ L := fun y hy ↦ by
    rw [pi_norm_le_iff_of_nonneg L.coe_nonneg]
    exact fun k ↦ by simpa [Real.norm_eq_abs] using hL y (hmem y hy) k
  have hKb : LipschitzOnWith K F (Metric.closedBall (0 : Fin 3 → ℝ) ↑(R + 1)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy y' hy'
    rw [dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))]
    exact fun k ↦ by simpa [Real.norm_eq_abs] using hK y y' (hmem y hy) (hmem y' hy') k
  let N : ℕ := Nat.ceil ((L : ℝ) * (b - a)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := (b - a) / N
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) hNr_pos
  have hLδ : (L : ℝ) * δ ≤ 1 := by
    rw [show (L : ℝ) * δ = ((L : ℝ) * (b - a)) / N by dsimp [δ]; ring]
    exact (div_le_one hNr_pos).mpr ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let tpt : ℕ → ℝ := fun m ↦ a + m * δ
  have htpt_zero : tpt 0 = a := by simp [tpt]
  have htpt_N : tpt N = b := by dsimp [tpt, δ]; field_simp; ring
  have htpt_le : ∀ m ≤ N, tpt m ≤ b := fun m hm ↦ by
    rw [← htpt_N]; dsimp [tpt]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m : ℝ) ≤ N) hδ_pos.le]
  have hstep : ∀ m ≤ N, ∃ y : ℝ → Fin 3 → ℝ, y a = y₀ ∧
      (m = 0 → y (tpt m) ∈ Metric.closedBall 0 R) ∧
      (0 < m → ∀ s ∈ Set.Icc a (tpt m), HasDerivWithinAt y (F (y s)) (Set.Icc a (tpt m)) s) := by
    intro m; induction m with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ y₀, rfl, fun _ ↦ ?_, fun h ↦ (Nat.not_lt_zero 0 h).elim⟩
      rw [htpt_zero, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg R.coe_nonneg]
      simpa [Real.norm_eq_abs] using hy₀
    | succ m ih =>
      intro hm_succ
      obtain ⟨ym, hym_a, hym_zero, hym_ode⟩ := ih (Nat.le_of_succ_le hm_succ)
      have hym_ball : ym (tpt m) ∈ Metric.closedBall 0 R := by
        cases m with
        | zero => exact hym_zero rfl
        | succ k =>
          have hm_ge : a ≤ tpt (k + 1) := by
            dsimp [tpt]; linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hδ_pos.le]
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg R.coe_nonneg]
          simpa [Real.norm_eq_abs] using hBound (tpt (k + 1)) ym hm_ge
            (htpt_le _ (Nat.le_of_succ_le hm_succ)) hym_a (hym_ode (Nat.succ_pos k))
            (tpt (k + 1)) ⟨hm_ge, le_rfl⟩
      let tmin : ℝ := tpt m; let tmax : ℝ := tpt (m + 1)
      have htmin_le_max : tmin ≤ tmax := by dsimp [tmin, tmax, tpt]; push_cast; linarith
      let t₀ : Set.Icc tmin tmax := ⟨tmin, le_rfl, htmin_le_max⟩
      have hpl : IsPicardLindelof (fun _ ↦ F) t₀ 0 (R + 1) R L K := by
        refine IsPicardLindelof.of_time_independent hLb hKb ?_
        have h1 : tmax - t₀.1 = δ := by dsimp [t₀, tmin, tmax, tpt]; push_cast; ring
        rw [h1, sub_self, max_eq_left hδ_pos.le]
        simpa [NNReal.coe_add, NNReal.coe_one, add_sub_cancel_left] using hLδ
      obtain ⟨α, hα_init, hα_ode⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hym_ball
      change α tmin = ym tmin at hα_init
      cases m with
      | zero =>
        refine ⟨α, ?_, fun h ↦ absurd h (Nat.succ_ne_zero 0), fun _ s hs ↦ ?_⟩
        · simpa [tmin, htpt_zero, hym_a] using hα_init
        · simpa [tmin, htpt_zero] using hα_ode s (by simpa [tmin, htpt_zero] using hs)
      | succ k =>
        let y : ℝ → Fin 3 → ℝ := fun s ↦ if s ≤ tmin then ym s else α s
        have hy_le : ∀ s ≤ tmin, y s = ym s := fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs h)
        have hy_ge : ∀ s, tmin ≤ s → y s = α s := fun s hs ↦ by
          dsimp [y]; split_ifs with h
          · rw [le_antisymm h hs, hα_init]
          · rfl
        have ha_tmin : a ≤ tmin := by
          dsimp [tmin, tpt]; linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hδ_pos.le]
        refine ⟨y, ?_, fun h ↦ absurd h (Nat.succ_ne_zero _), fun _ s hs ↦ ?_⟩
        · rw [hy_le a ha_tmin, hym_a]
        · rcases lt_trichotomy s tmin with hlt | rfl | hgt
          · have hy_ev : y =ᶠ[nhdsWithin s (Set.Icc a tmax)] ym := by
              change ∀ᶠ τ in nhdsWithin s (Set.Icc a tmax), y τ = ym τ
              rw [eventually_nhdsWithin_iff]
              filter_upwards [Iio_mem_nhds hlt] with τ hτ _ using hy_le τ hτ.le
            have hmem' : Set.Icc a tmin ∈ nhdsWithin s (Set.Icc a tmax) := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Set.Iio tmin, Iio_mem_nhds hlt, fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩
            have hd := (hym_ode (Nat.succ_pos k) s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem'
            rw [← hy_le s hlt.le] at hd; exact hd.congr_of_eventuallyEq hy_ev (hy_le s hlt.le)
          · have hL' := hym_ode (Nat.succ_pos k) tmin ⟨ha_tmin, le_rfl⟩
            have hR' := hα_ode tmin ⟨le_rfl, htmin_le_max⟩
            rw [← hy_le tmin le_rfl] at hL'; rw [← hy_ge tmin le_rfl] at hR'
            rw [← Set.Icc_union_Icc_eq_Icc ha_tmin htmin_le_max]
            exact (hL'.congr (fun τ hτ ↦ hy_le τ hτ.2) (hy_le tmin le_rfl)).union
              (hR'.congr (fun τ hτ ↦ hy_ge τ hτ.1) (hy_ge tmin le_rfl))
          · have hy_ev : y =ᶠ[nhdsWithin s (Set.Icc a tmax)] α := by
              change ∀ᶠ τ in nhdsWithin s (Set.Icc a tmax), y τ = α τ
              rw [eventually_nhdsWithin_iff]
              filter_upwards [Ioi_mem_nhds hgt] with τ hτ _ using hy_ge τ hτ.le
            have hmem' : Set.Icc tmin tmax ∈ nhdsWithin s (Set.Icc a tmax) := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Set.Ioi tmin, Ioi_mem_nhds hgt, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.2⟩⟩
            have hd := (hα_ode s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin hmem'
            rw [← hy_ge s hgt.le] at hd; exact hd.congr_of_eventuallyEq hy_ev (hy_ge s hgt.le)
  obtain ⟨y, hy_a, _, hy_ode⟩ := hstep N le_rfl
  exact ⟨y, hy_a, by simpa [htpt_N] using hy_ode hN_pos⟩

/-- Segment `k` of a piecewise trajectory glued from local ODE step functions. -/
noncomputable def gluedSeg {E : Type*} (t : ℕ → ℝ) (y₀ : E)
    (step : ℕ → E → ℝ → E) : ℕ → ℝ → E
  | 0 => step 0 y₀
  | k + 1 => step (k + 1) (gluedSeg t y₀ step k (t (k + 1)))

/-- Global piecewise trajectory on `[0, ∞)` glued along a switching partition `t`. -/
noncomputable def gluedTraj {E : Type*} {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    (y₀ : E) (step : ℕ → E → ℝ → E) (s : ℝ) : E :=
  if hs : 0 ≤ s then gluedSeg t y₀ step (switchIndex ht hs) s else y₀

/-- On `[t k, t (k + 1)]`, `gluedTraj` agrees with `gluedSeg` `k`. -/
theorem gluedTraj_eq_on_Icc {E : Type*} {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    (y₀ : E) (step : ℕ → E → ℝ → E) (hinit : ∀ k y, step k y (t k) = y)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t k) (t (k + 1))) :
    gluedTraj ht y₀ step s = gluedSeg t y₀ step k s := by
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  have hs_nn : 0 ≤ s := ht0 ▸ (hmono.monotone (Nat.zero_le k)).trans hs.1
  rw [gluedTraj]; split_ifs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [switchIndex_eq_of_mem_Ico ht hs_nn ⟨le_rfl, hmono (Nat.lt_succ_self (k + 1))⟩,
      gluedSeg, hinit]
  · rw [switchIndex_eq_of_mem_Ico ht hs_nn ⟨hs.1, hlt⟩]

/-- Value of `gluedTraj` at `0`. -/
theorem gluedTraj_zero {E : Type*} {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    (y₀ : E) (step : ℕ → E → ℝ → E) (hinit : ∀ k y, step k y (t k) = y) :
    gluedTraj ht y₀ step 0 = y₀ := by
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  rw [gluedTraj_eq_on_Icc ht y₀ step hinit 0 ⟨ht0.le, ht0 ▸ (hmono zero_lt_one).le⟩,
    gluedSeg, ← ht0, hinit]

/-- Continuity of `gluedTraj` on `[0, ∞)` when each step is continuous on `[t k, t (k + 1)]`. -/
theorem continuousOn_gluedTraj {E : Type*} [TopologicalSpace E]
    {t : ℕ → ℝ} (ht : IsSwitchingPartition t) (y₀ : E) (step : ℕ → E → ℝ → E)
    (hinit : ∀ k y, step k y (t k) = y)
    (hcont : ∀ k y, ContinuousOn (step k y) (Set.Icc (t k) (t (k + 1)))) :
    ContinuousOn (gluedTraj ht y₀ step) (Set.Ici 0) := by
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  have hpiece : ∀ k : ℕ, ContinuousOn (gluedTraj ht y₀ step) (Set.Icc (t k) (t (k + 1))) := by
    intro k; cases k with
    | zero => exact (hcont 0 y₀).congr (fun τ hτ ↦ gluedTraj_eq_on_Icc ht y₀ step hinit 0 hτ)
    | succ m =>
      exact (hcont (m + 1) _).congr (fun τ hτ ↦ gluedTraj_eq_on_Icc ht y₀ step hinit (m + 1) hτ)
  intro s hs; have hmem := switchIndex_mem_Ico ht hs
  cases hk : switchIndex ht hs with
  | zero =>
    rw [hk] at hmem
    rcases eq_or_lt_of_le hmem.1 with hsk | hlt
    · have hs0 : s = 0 := by rw [← hsk, ht0]
      subst hs0
      have hnh : Set.Icc (t 0) (t 1) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio (t 1), Iio_mem_nhds (ht0 ▸ hmono zero_lt_one),
          fun _ ⟨h1, h2⟩ ↦ ⟨ht0.le.trans h2, h1.le⟩⟩
      exact (hpiece 0 0 ⟨ht0.le, (ht0 ▸ hmono zero_lt_one).le⟩).mono_of_mem_nhdsWithin hnh
    · exact ((hpiece 0 s ⟨hmem.1, hmem.2.le⟩).continuousAt
        (Icc_mem_nhds hlt hmem.2)).continuousWithinAt
  | succ m =>
    rw [hk] at hmem
    rcases eq_or_lt_of_le hmem.1 with hsk | hlt
    · have hunion := (hpiece m s ⟨(hmono (Nat.lt_succ_self m)).le.trans hsk.le, hsk.symm.le⟩).union
        (hpiece (m + 1) s ⟨hsk.le, hmem.2.le⟩)
      rw [Set.Icc_union_Icc_eq_Icc (hmono (Nat.lt_succ_self m)).le
        (hsk.le.trans hmem.2.le)] at hunion
      exact (hunion.continuousAt
        (Icc_mem_nhds (hsk ▸ hmono (Nat.lt_succ_self m)) hmem.2)).continuousWithinAt
    · exact ((hpiece (m + 1) s ⟨hmem.1, hmem.2.le⟩).continuousAt
        (Icc_mem_nhds hlt hmem.2)).continuousWithinAt

/-- Interior differentiability of `gluedTraj` on `(t k, t (k + 1))`. -/
theorem hasDerivAt_gluedTraj_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ} (ht : IsSwitchingPartition t) (y₀ : E) (step : ℕ → E → ℝ → E)
    (hinit : ∀ k y, step k y (t k) = y) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1)))
    {D : E} (hd : HasDerivWithinAt (gluedSeg t y₀ step k) D (Set.Icc (t k) (t (k + 1))) s) :
    HasDerivAt (gluedTraj ht y₀ step) D s :=
  (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
    exact gluedTraj_eq_on_Icc ht y₀ step hinit k ⟨hτ.1.le, hτ.2.le⟩

/-- Interior differentiability of `gluedTraj` on `(t k, t (k + 1))` from `step k`'s derivative. -/
theorem hasDerivAt_gluedTraj_of_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ} (ht : IsSwitchingPartition t) (y₀ : E) (step : ℕ → E → ℝ → E)
    (hinit : ∀ k y, step k y (t k) = y) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (t k) (t (k + 1)))
    {D : E} (hd : HasDerivAt (step k (gluedSeg t y₀ step k (t k))) D s) :
    HasDerivAt (gluedTraj ht y₀ step) D s := by
  refine hasDerivAt_gluedTraj_of_Ioo ht y₀ step hinit hs ?_
  cases k <;> simp only [gluedSeg, hinit] at hd ⊢ <;> exact hd.hasDerivWithinAt

/-- Evaluation of `gluedSeg` `k` at `s` in terms of `step k`. -/
theorem gluedSeg_eq_step {E : Type*} {t : ℕ → ℝ} (y₀ : E) (step : ℕ → E → ℝ → E)
    (hinit : ∀ k y, step k y (t k) = y) (k : ℕ) (s : ℝ) :
    gluedSeg t y₀ step k s = step k (gluedSeg t y₀ step k (t k)) s := by
  cases k <;> simp only [gluedSeg, hinit]

/-- Gronwall energy bound `u s ≤ exp (C * (b - a)) * u a` from `u' ≤ C * u`. -/
theorem energy_bound_of_hasDerivAt_le {a c b C : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hC : 0 ≤ C) {u u' : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc a c)) (hua : 0 ≤ u a)
    (hu_deriv : ∀ s ∈ Set.Ioo a c, HasDerivAt u (u' s) s)
    (hu_le : ∀ s ∈ Set.Ioo a c, u' s ≤ C * u s) :
    ∀ s ∈ Set.Icc a c, u s ≤ Real.exp (C * (b - a)) * u a := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-C * (s - a)) * u s
  have hφ_anti := antitoneOn_Icc_of_hasDerivAt_nonpos
    ((by fun_prop : Continuous (fun s ↦ Real.exp (-C * (s - a)))).continuousOn.mul hu_cont)
    (fun s hs ↦ by
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-C * (τ - a)))
          (-C * Real.exp (-C * (s - a))) s := by
        simpa [mul_comm] using (((hasDerivAt_id s).sub_const a).const_mul (-C)).exp
      exact (hexp.mul (hu_deriv s hs)).congr_deriv (by ring))
    (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hu_le s hs)))
  intro s hs
  have hle : φ s ≤ φ a := hφ_anti ⟨le_rfl, hac⟩ hs hs.1
  have hφa : φ a = u a := by simp [φ]
  have hmul : u s ≤ Real.exp (C * (s - a)) * u a := by
    calc u s = Real.exp (C * (s - a)) * φ s := by
          dsimp [φ]; rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (C * (s - a)) * u a := by
          rw [← hφa]; exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  exact hmul.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC)) hua)

private lemma posDef_fin2_of_quad {P : Matrix (Fin 2) (Fin 2) ℝ} (hSym : P.IsHermitian)
    (hQuad : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) : P.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hSym (fun x hx ↦ by simpa using hQuad x hx)

/-- `1`-Lipschitz bound for `x ↦ max x c`. -/
theorem abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb, sub_self, abs_zero]
  · exact abs_nonneg _
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · exact le_rfl

/-- Nonnegativity of `weightedQuadNorm P v` for positive definite `P`. -/
theorem weightedQuadNorm_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (v : Fin n → ℝ) : 0 ≤ weightedQuadNorm P v := by
  rw [weightedQuadNorm_def]
  by_cases hv : v = 0
  · simp [hv]
  · exact (hP.dotProduct_mulVec_pos hv).le

/-- Local Lipschitz bound for binary quadratic forms on `Fin 3 → ℝ`. -/
theorem quadForm_lip (a b c B : ℝ) (hB : 0 ≤ B) (y y' : Fin 3 → ℝ)
    (hy : ∀ j, |y j| ≤ B) (hy' : ∀ j, |y' j| ≤ B) :
    |(a * y 0 ^ 2 + b * y 0 * y 1 + c * y 1 ^ 2) -
      (a * y' 0 ^ 2 + b * y' 0 * y' 1 + c * y' 1 ^ 2)| ≤
      2 * (|a| + |b| + |c|) * B * ‖y - y'‖ := by
  let d := ‖y - y'‖
  have hd_nn : 0 ≤ d := norm_nonneg (y - y')
  have hd : ∀ j, |y j - y' j| ≤ d := fun j ↦ norm_le_pi_norm (y - y') j
  have ha0 : |y 0 + y' 0| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [hy 0, hy' 0])
  have ha1 : |y 1 + y' 1| ≤ 2 * B := (abs_add_le _ _).trans (by linarith [hy 1, hy' 1])
  rw [show a * y 0 ^ 2 + b * y 0 * y 1 + c * y 1 ^ 2 -
      (a * y' 0 ^ 2 + b * y' 0 * y' 1 + c * y' 1 ^ 2) =
      a * (y 0 + y' 0) * (y 0 - y' 0) + b * (y 0 * y 1 - y' 0 * y' 1) +
        c * (y 1 + y' 1) * (y 1 - y' 1) by ring]
  have hadd12 : |a * (y 0 + y' 0) * (y 0 - y' 0) + b * (y 0 * y 1 - y' 0 * y' 1) +
      c * (y 1 + y' 1) * (y 1 - y' 1)| ≤
      |a * (y 0 + y' 0) * (y 0 - y' 0)| + |b * (y 0 * y 1 - y' 0 * y' 1)| +
        |c * (y 1 + y' 1) * (y 1 - y' 1)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h1 : |a * (y 0 + y' 0) * (y 0 - y' 0)| ≤ 2 * |a| * B * d := by
    rw [abs_mul, abs_mul]
    calc |a| * |y 0 + y' 0| * |y 0 - y' 0|
        ≤ |a| * (2 * B) * d := mul_le_mul (mul_le_mul_of_nonneg_left ha0 (abs_nonneg _))
          (hd 0) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith))
      _ = 2 * |a| * B * d := by ring
  have h2 : |b * (y 0 * y 1 - y' 0 * y' 1)| ≤ 2 * |b| * B * d := by
    rw [abs_mul]
    have h21 : |y 0 - y' 0| * |y 1| ≤ d * B :=
      mul_le_mul (hd 0) (hy 1) (abs_nonneg _) hd_nn
    have h22 : |y' 0| * |y 1 - y' 1| ≤ B * d :=
      mul_le_mul (hy' 0) (hd 1) (abs_nonneg _) hB
    calc |b| * |y 0 * y 1 - y' 0 * y' 1|
        ≤ |b| * (|y 0 - y' 0| * |y 1| + |y' 0| * |y 1 - y' 1|) :=
          mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le _ _ _ _) (abs_nonneg _)
      _ ≤ |b| * (d * B + B * d) :=
          mul_le_mul_of_nonneg_left (add_le_add h21 h22) (abs_nonneg _)
      _ = 2 * |b| * B * d := by ring
  have h3 : |c * (y 1 + y' 1) * (y 1 - y' 1)| ≤ 2 * |c| * B * d := by
    rw [abs_mul, abs_mul]
    calc |c| * |y 1 + y' 1| * |y 1 - y' 1|
        ≤ |c| * (2 * B) * d := mul_le_mul (mul_le_mul_of_nonneg_left ha1 (abs_nonneg _))
          (hd 1) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith))
      _ = 2 * |c| * B * d := by ring
  linarith

/-- Coordinate-2 growth bound `|y s 2| ≤ |y₀ 2| + C * (b - a)` when `0 ≤ dy₂/dt ≤ C`. -/
theorem coord2_abs_le_of_hasDerivAt_bounds {a c b C : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hC : 0 ≤ C) {y : ℝ → Fin 3 → ℝ} {y₀ : Fin 3 → ℝ} (hya : y a = y₀)
    (hy_cont : ContinuousOn y (Set.Icc a c)) {d₂ : ℝ → ℝ}
    (hd : ∀ τ ∈ Set.Ioo a c, HasDerivAt (fun t ↦ y t 2) (d₂ τ) τ)
    (hlo : ∀ τ ∈ Set.Ioo a c, 0 ≤ d₂ τ) (hhi : ∀ τ ∈ Set.Ioo a c, d₂ τ ≤ C) :
    ∀ s ∈ Set.Icc a c, |y s 2| ≤ |y₀ 2| + C * (b - a) := by
  have hy2c := (continuous_apply 2).comp_continuousOn hy_cont
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hy2c hd hlo
  have hanti := antitoneOn_Icc_of_hasDerivAt_nonpos
    (hy2c.sub (Continuous.continuousOn (by fun_prop : Continuous fun τ ↦ C * (τ - a))))
    (fun τ hτ ↦ (hd τ hτ).sub (by simpa using ((hasDerivAt_id τ).sub_const a).const_mul C))
    (fun τ hτ ↦ sub_nonpos.mpr (hhi τ hτ))
  intro s hs
  have h1 : y₀ 2 ≤ y s 2 := hya ▸ hmono ⟨le_rfl, hac⟩ hs hs.1
  have h2 := hanti ⟨le_rfl, hac⟩ hs hs.1
  dsimp only [Function.comp_apply, Pi.sub_apply] at h2
  rw [hya, sub_self, mul_zero, sub_zero] at h2
  exact abs_le.mpr ⟨by linarith [neg_abs_le (y₀ 2), mul_nonneg hC (sub_nonneg.mpr (hac.trans hcb))],
    by linarith [le_abs_self (y₀ 2),
      mul_le_mul_of_nonneg_left (show s - a ≤ b - a by linarith [hs.2]) hC]⟩

/-- Failure of `IsSynchronized` when some agent's coordinate-0 error stays `≥ 1` on `[0, ∞)`. -/
theorem not_isSynchronized_of_exp_lb {V : Type*} {n : ℕ} [NeZero n]
    {x₀ : ℝ → Fin n → ℝ} {x : V → ℝ → Fin n → ℝ}
    (h : ∃ i : V, ∀ s : ℝ, 0 ≤ s → 1 ≤ (x i s - x₀ s) 0) : ¬ IsSynchronized x₀ x := by
  obtain ⟨i, hi⟩ := h
  rw [isSynchronized_iff_tendsto_euclidNorm]; intro hsync
  rcases (Metric.tendsto_atTop.mp (hsync i)) (1 / 2) (by norm_num) with ⟨N, hN⟩
  have h1 := hi (max N 0) (le_max_right _ _)
  have h2 := hN (max N 0) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg _)] at h2
  linarith [(le_abs_self _).trans (abs_apply_le_euclidNorm (x i (max N 0) - x₀ (max N 0)) 0)]

/-- Coupled piecewise barrier inequality yielding `0 ≤ g s` and `c₀ * exp (μ * s) ≤ w s` on
`[0, ∞)`. -/
theorem coupled_barrier_lower_bound {t : ℕ → ℝ} (ht : IsSwitchingPartition t)
    {w g : ℝ → ℝ} {α : ℕ → ℝ → ℝ} {c₀ μ lam r : ℝ}
    (hc₀ : 0 < c₀) (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hw0 : c₀ ≤ w 0) (hg0 : 0 ≤ g 0)
    (hw_der : ∀ k, ∀ s ∈ Set.Ioo (t k) (t (k + 1)), HasDerivAt w (μ * w s + μ * g s) s)
    (hg_der : ∀ k, ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
      HasDerivAt g (lam * w s + (r - α k s) * g s) s)
    (hα_nn : ∀ k, ∀ s ∈ Set.Ioo (t k) (t (k + 1)), 0 ≤ α k s) :
    ∀ s : ℝ, 0 ≤ s → 0 ≤ g s ∧ c₀ * Real.exp (μ * s) ≤ w s := by
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  have he_step : ∀ k : ℕ, 0 ≤ g (t k) ∧ c₀ * Real.exp (μ * t k) ≤ w (t k) →
      ∀ s ∈ Set.Icc (t k) (t (k + 1)), 0 ≤ g s ∧ c₀ * Real.exp (μ * s) ≤ w s := by
    intro k ⟨hga, hwa⟩
    let a := t k; let b := t (k + 1)
    have ha_nn : 0 ≤ a := ht0 ▸ hmono.monotone (Nat.zero_le k)
    have hsub_ci : Set.Icc a b ⊆ Set.Ici 0 := fun _ h ↦ ha_nn.trans h.1
    have hexp_prop : ∀ s ∈ Set.Icc a b,
        (∀ τ ∈ Set.Icc a s, 0 ≤ g τ) → c₀ * Real.exp (μ * s) ≤ w s := by
      intro s hs hg_pos
      rcases eq_or_lt_of_le hs.1 with rfl | has
      · exact hwa
      · have hφ_mono := monotoneOn_Icc_of_hasDerivAt_nonneg
          ((by fun_prop : Continuous (fun τ ↦ Real.exp (-μ * τ))).continuousOn.mul
            (hw_cont.mono (fun _ h ↦ ha_nn.trans h.1)))
          (fun τ hτ ↦ by
            have hexp : HasDerivAt (fun τ' ↦ Real.exp (-μ * τ'))
                (-μ * Real.exp (-μ * τ)) τ := by
              simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-μ)).exp
            exact (hexp.mul (hw_der k τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)).congr_deriv (by ring))
          (fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le
            (mul_nonneg hμ (hg_pos τ ⟨hτ.1.le, hτ.2.le⟩)))
        have hle := hφ_mono ⟨le_rfl, has.le⟩ ⟨has.le, le_rfl⟩ has.le
        have h1 : c₀ ≤ Real.exp (-μ * a) * w a := by
          calc c₀ = Real.exp (-μ * a) * (c₀ * Real.exp (μ * a)) := by
                rw [mul_left_comm, ← Real.exp_add]; simp
            _ ≤ Real.exp (-μ * a) * w a :=
                mul_le_mul_of_nonneg_left hwa (Real.exp_pos _).le
        calc c₀ * Real.exp (μ * s) = Real.exp (μ * s) * c₀ := mul_comm _ _
          _ ≤ Real.exp (μ * s) * (Real.exp (-μ * s) * w s) :=
              mul_le_mul_of_nonneg_left (h1.trans hle) (Real.exp_pos _).le
          _ = w s := by rw [← mul_assoc, ← Real.exp_add]; simp
    have hg_all := barrier_nonneg_of_exp_deriv_pos (hg_cont.mono hsub_ci)
      (continuousOn_const.mul (hw_cont.mono hsub_ci)) hga
      (fun s hs hg_pos ↦ mul_pos hlam ((mul_pos hc₀ (Real.exp_pos _)).trans_le
        (hexp_prop s hs hg_pos))) (hα_nn k) (hg_der k)
    exact fun s hs ↦ ⟨hg_all s hs, hexp_prop s hs (fun τ hτ ↦ hg_all τ ⟨hτ.1, hτ.2.trans hs.2⟩)⟩
  have hind : ∀ k : ℕ, (0 ≤ g (t k) ∧ c₀ * Real.exp (μ * t k) ≤ w (t k)) ∧
      ∀ s ∈ Set.Icc (t k) (t (k + 1)), 0 ≤ g s ∧ c₀ * Real.exp (μ * s) ≤ w s := fun k ↦ by
    induction k with
    | zero =>
      have h0 : 0 ≤ g (t 0) ∧ c₀ * Real.exp (μ * t 0) ≤ w (t 0) := by simpa [ht0] using ⟨hg0, hw0⟩
      exact ⟨h0, he_step 0 h0⟩
    | succ k ih =>
      have hk := ih.2 (t (k + 1)) ⟨(hmono (Nat.lt_succ_self k)).le, le_rfl⟩
      exact ⟨hk, he_step (k + 1) hk⟩
  intro s hs; have hmem := switchIndex_mem_Ico ht hs
  exact (hind (switchIndex ht hs)).2 s ⟨hmem.1, hmem.2.le⟩

/-! ### 2. Disproof of Theorem 3 (`\label{thm1}`) and Corollary 1 -/

/-- Counterexample state matrix $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
def adaptiveA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Counterexample input matrix $B = [0, 1]^T$. -/
def adaptiveB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Counterexample nonlinear vector field $f(x) = [2 x_1, 0]^T$. -/
def adaptiveF (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![2 * x 0, 0]

/-- Counterexample Riccati feedback matrix $K = [1/2, 1]$. -/
def adaptiveK : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1]

/-- Counterexample Lyapunov matrix $P = \begin{bmatrix} 3 & 1 \\ 1 & 1 \end{bmatrix}$. -/
def adaptiveP : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 1]

/-- Unbounded leader trajectory $x_0(t) = [e^{2t}, 0]^T$. -/
def adaptiveX0 (t : ℝ) : Fin 2 → ℝ := ![Real.exp (2 * t), 0]

/-- Evaluation of `adaptiveF`. -/
@[simp]
theorem adaptiveF_apply (x : Fin 2 → ℝ) : adaptiveF x = ![2 * x 0, 0] := by rfl

/-- Evaluation of `adaptiveX0`. -/
@[simp]
theorem adaptiveX0_apply (t : ℝ) : adaptiveX0 t = ![Real.exp (2 * t), 0] := by rfl

/-- `adaptiveF` satisfies `IsElementwiseLipschitz adaptiveF 2`. -/
theorem isElementwiseLipschitz_adaptiveF : IsElementwiseLipschitz adaptiveF 2 := by
  refine (isElementwiseLipschitz_def adaptiveF 2).mpr ⟨by norm_num, fun x y k ↦ ?_⟩
  fin_cases k <;> dsimp only
  · have h0 : |adaptiveF x 0 - adaptiveF y 0| = 2 * |(x - y) 0| := by
      simp only [adaptiveF_apply, Matrix.cons_val_zero, Pi.sub_apply]
      rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by norm_num)]
    exact h0.le.trans (mul_le_mul_of_nonneg_left (abs_apply_le_euclidNorm (x - y) 0) (by norm_num))
  · simp [adaptiveF_apply, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (euclidNorm_nonneg (x - y))]

/-- `(adaptiveA, adaptiveB)` is controllable. -/
theorem isControllable_adaptiveA_adaptiveB : adaptiveA.IsControllable adaptiveB := by
  rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
  have h0 : (![0, 1] : Fin 2 → ℝ) ∈ adaptiveA.reachableSubmodule adaptiveB := by
    convert Matrix.pow_mul_mulVec_mem_reachableSubmodule adaptiveA adaptiveB 0 ![1] using 1
    ext i; fin_cases i <;> simp [adaptiveB]
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ adaptiveA.reachableSubmodule adaptiveB := by
    convert Matrix.pow_mul_mulVec_mem_reachableSubmodule adaptiveA adaptiveB 1 ![1] using 1
    ext i; fin_cases i <;> simp [adaptiveA, adaptiveB, Matrix.mulVec, dotProduct]
  rw [show v = v 0 • ![1, 0] + v 1 • ![0, 1] by ext i; fin_cases i <;> simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h0)

/-- `(adaptiveA, adaptiveB, 2, adaptiveK, adaptiveP)` satisfies `IsHurwitzRiccatiPair`. -/
theorem isHurwitzRiccatiPair_adaptive :
    IsHurwitzRiccatiPair adaptiveA adaptiveB 2 adaptiveK adaptiveP := by
  rw [isHurwitzRiccatiPair_def]
  have hM : adaptiveA - (2 : ℝ) • (adaptiveB * adaptiveK) = !![0, 1; -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adaptiveA, adaptiveB, adaptiveK]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [hM, Matrix.isHurwitzStable_fin_two_iff]; norm_num [Matrix.trace, Matrix.det_fin_two]
  · refine posDef_fin2_of_quad ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [adaptiveP]
    · have hq : x ⬝ᵥ (adaptiveP *ᵥ x) = 2 * x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, adaptiveP]; norm_num; ring
      rw [hq]; by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
        linarith [sq_nonneg (x 0), sq_pos_of_ne_zero (show x 0 + x 1 ≠ 0 by simp [h0, h1])]
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1)]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [symMat_apply, hM, adaptiveP] <;> norm_num

/-- `feedbackGainMatrix adaptiveB adaptiveK adaptiveP = !![5 / 4, 5 / 4]`. -/
theorem feedbackGainMatrix_adaptive :
    feedbackGainMatrix adaptiveB adaptiveK adaptiveP = !![5 / 4, 5 / 4] := by
  rw [feedbackGainMatrix_def]; ext i j; fin_cases i; fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
      adaptiveB, adaptiveK, adaptiveP, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num

/-- Leader dynamics for `adaptiveX0`. -/
theorem hasDerivAt_adaptiveX0 (t : ℝ) :
    HasDerivAt adaptiveX0 (adaptiveA *ᵥ adaptiveX0 t + adaptiveF (adaptiveX0 t)) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp only
  · simpa [adaptiveA, adaptiveF_apply, adaptiveX0_apply, mul_comm] using
      ((hasDerivAt_id t).const_mul 2).exp
  · simpa [adaptiveA, adaptiveF_apply, adaptiveX0_apply] using hasDerivAt_const t (0 : ℝ)

/-- `adaptiveX0` is unbounded on `[0, ∞)`. -/
theorem isUnboundedOnNonneg_adaptiveX0 : IsUnboundedOnNonneg adaptiveX0 := by
  rw [isUnboundedOnNonneg_def]; intro M; refine ⟨max 0 M, le_max_left 0 M, ?_⟩
  have h1 : M < Real.exp (2 * max 0 M) := by
    linarith [le_max_right (0 : ℝ) M, le_max_left (0 : ℝ) M, Real.add_one_le_exp (2 * max 0 M)]
  exact h1.trans_le (by simpa [adaptiveX0_apply, abs_of_pos (Real.exp_pos _)] using
    abs_apply_le_euclidNorm (adaptiveX0 (max 0 M)) 0)

/-- Disconnected 2-node alternating pinning topology (`adj = false`, mode `false` pins `0`,
mode `true` pins `1`). -/
def adaptiveNets2 (p : Bool) : DirectedCommNetwork (Fin 2) where
  adj _ _ := false
  pinning i := decide (i = if p then 1 else 0)
  adj_self _ := rfl

/-- Reachability in `adaptiveNets2 p` holds iff `i = if p then 1 else 0`. -/
theorem isLeaderReachable_adaptiveNets2_iff (p : Bool) (i : Fin 2) :
    isLeaderReachable (adaptiveNets2 p) i ↔ i = if p then 1 else 0 := by
  rw [isLeaderReachable_iff]; constructor
  · rintro ⟨k, hk, hpath⟩; rw [hasDirectedPath_def] at hpath
    cases Relation.ReflTransGen.cases_head hpath with
    | inl heq => subst heq; simpa [adaptiveNets2] using hk
    | inr hstep => rcases hstep with ⟨_, hbad, _⟩; simp [adaptiveNets2] at hbad
  · intro hi; refine ⟨i, by simp [adaptiveNets2, hi], ?_⟩; rw [hasDirectedPath_def]

/-- Transformed neighbor synchronization signal on `adaptiveNets2 p`. -/
theorem neighborSyncSignal_adaptiveNets2 (p : Bool)
    [DecidablePred (isLeaderReachable (adaptiveNets2 p))]
    (x₀ : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    neighborSyncSignal (adaptiveNets2 p) x₀ x i =
      if i = (if p then 1 else 0) then x₀ - x i else 0 := by
  rw [neighborSyncSignal_def]
  have hadj : ∀ j : Fin 2, (transformNetwork (adaptiveNets2 p)).adjMatrix i j = 0 := fun j ↦ by
    rw [DirectedCommNetwork.adjMatrix_apply, transformNetwork_adj]; simp [adaptiveNets2]
  simp only [hadj, zero_smul, Finset.sum_const_zero, zero_add]
  by_cases hi : i = (if p then 1 else 0) <;> simp [adaptiveNets2, hi]

/-- `adaptiveNets2` is real-time disconnected and jointly connected. -/
theorem isRealTimeDisconnectedJointlyConnected_adaptiveNets2 :
    IsRealTimeDisconnectedJointlyConnected adaptiveNets2 := by
  rw [isRealTimeDisconnectedJointlyConnected_def]
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [hasLeaderSpanningTree_def] at hp; cases p
    · exact absurd ((isLeaderReachable_adaptiveNets2_iff false 1).mp (hp 1)) (by simp)
    · exact absurd ((isLeaderReachable_adaptiveNets2_iff true 0).mp (hp 0)) (by simp)
  · rw [hasLeaderSpanningTree_def]; intro i; rw [isLeaderReachable_iff]
    refine ⟨i, ?_, by rw [hasDirectedPath_def]⟩
    rw [unionNetwork_pinning, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
    fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- Product probability space `Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`. -/
def adaptiveProb : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)

private lemma isProb_exp1 : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos

private lemma hasLaw_eval_adaptiveProb (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) (expMeasure 1) adaptiveProb :=
  HasLaw.mk (measurable_pi_apply k).aemeasurable
    (@Measure.infinitePi_map_eval ℕ (fun _ ↦ ℝ) _ (fun _ ↦ expMeasure 1)
      (fun _ ↦ isProb_exp1) k)

private def goodExpPath (ω : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < ω k) ∧ Tendsto (fun N ↦ ∑ j ∈ Finset.range N, ω j) atTop atTop

private lemma ae_goodExpPath_adaptiveProb : ∀ᵐ ω ∂adaptiveProb, goodExpPath ω := by
  have hpos : ∀ᵐ ω ∂adaptiveProb, ∀ k : ℕ, 0 < ω k :=
    ae_all_iff.mpr fun k ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_eval_adaptiveProb k)
  have htail : ∀ᵐ ω ∂adaptiveProb, ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ 1 < ω m := by
    rw [ae_all_iff]; intro n
    have hp_lt : expMeasure (1 : ℝ) (Set.Iic 1) < 1 := by
      have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProb_exp1
      rw [show (Set.Iic (1 : ℝ)) = (Set.Ioi 1)ᶜ by ext x; simp,
        measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
      have hioi : expMeasure (1 : ℝ) (Set.Ioi 1) = ENNReal.ofReal (Real.exp (-1)) := by
        simp [TauCeti.Probability.measure_Ioi_expMeasure (r := 1) one_pos 1]
      rw [hioi]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top (by simp)
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hbound : ∀ K : ℕ,
        adaptiveProb {ω : ℕ → ℝ | ∀ m : ℕ, n ≤ m → ω m ≤ 1} ≤
          (expMeasure (1 : ℝ) (Set.Iic 1)) ^ K := fun K ↦ by
      let s : Finset ℕ := (Finset.range K).image (n + ·)
      have hsub : {ω : ℕ → ℝ | ∀ m : ℕ, n ≤ m → ω m ≤ 1} ⊆
          (s : Set ℕ).pi (fun _ ↦ Set.Iic 1) := fun ω hω i hi ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hi) with ⟨j, _, rfl⟩
        exact hω (n + j) (Nat.le_add_right n j)
      have hpi := @Measure.infinitePi_pi ℕ (fun _ ↦ ℝ) _ (fun _ ↦ expMeasure 1)
        (fun _ ↦ isProb_exp1) s (fun _ ↦ Set.Iic 1) (fun _ _ ↦ measurableSet_Iic)
      rw [Finset.prod_const, Finset.card_image_of_injective _ (add_right_injective n),
        Finset.card_range] at hpi
      exact (measure_mono hsub).trans hpi.le
    have hnull := le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt) hbound)
    simpa [ae_iff] using hnull
  filter_upwards [hpos, htail] with ω hω_pos hω_tail
  refine ⟨hω_pos, ?_⟩
  have hnat : ∀ M : ℕ, ∃ N : ℕ, (M : ℝ) ≤ ∑ j ∈ Finset.range N, ω j := fun M ↦ by
    induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨m, hmN, hm1⟩ := hω_tail N; refine ⟨m + 1, ?_⟩
      have hsplit := (Finset.sum_range_add_sum_Ico ω (hmN.trans (Nat.le_succ m))).symm
      have hterm := Finset.single_le_sum (fun j _ ↦ (hω_pos j).le)
        (Finset.mem_Ico.mpr ⟨hmN, Nat.lt_succ_self m⟩)
      push_cast; linarith
  rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := hnat (Nat.ceil b)
  exact ⟨N, fun k hk ↦ (Nat.le_ceil b).trans (hN.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hk) (fun j _ _ ↦ (hω_pos j).le)))⟩

/-- Switching instants on sample path `ω`. -/
def adaptivePart (ω : ℕ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if goodExpPath ω then ∑ j ∈ Finset.range k, ω j else (k : ℝ)

private lemma isSwitchingPartition_adaptivePart (ω : ℕ → ℝ) :
    IsSwitchingPartition (adaptivePart ω) := by
  classical
  rw [isSwitchingPartition_def]
  change _ ∧ _ ∧ Tendsto (fun k ↦ adaptivePart ω k) atTop atTop
  by_cases hω : goodExpPath ω
  · refine ⟨by simp [adaptivePart, hω], strictMono_nat_of_lt_succ fun k ↦ ?_,
      by simpa [adaptivePart, hω] using hω.2⟩
    simp only [adaptivePart, hω, ↓reduceIte, Finset.sum_range_succ]; linarith [hω.1 k]
  · refine ⟨by simp [adaptivePart, hω], fun i j hij ↦ by simpa [adaptivePart, hω] using hij, ?_⟩
    simpa [adaptivePart, hω] using tendsto_natCast_atTop_atTop

/-- Alternating piecewise-constant switching signal on sample path `ω`. -/
def adaptiveSigma (ω : ℕ → ℝ) (s : ℝ) : Bool :=
  if hs : 0 ≤ s then decide (switchIndex (isSwitchingPartition_adaptivePart ω) hs % 2 = 1)
  else false

private lemma isPiecewiseConstantOn_adaptiveSigma (ω : ℕ → ℝ) :
    IsPiecewiseConstantOn (adaptivePart ω) (adaptiveSigma ω) := by
  rw [isPiecewiseConstantOn_def]
  refine ⟨isSwitchingPartition_adaptivePart ω, fun k s hs ↦ ?_⟩
  have ht := isSwitchingPartition_adaptivePart ω
  have htk_nn : 0 ≤ adaptivePart ω k :=
    (isSwitchingPartition_def _ ▸ ht).1 ▸
      (isSwitchingPartition_def _ ▸ ht).2.1.monotone (Nat.zero_le k)
  have hs_nn : 0 ≤ s := htk_nn.trans hs.1
  have htk_mem : adaptivePart ω k ∈ Set.Ico (adaptivePart ω k) (adaptivePart ω (k + 1)) :=
    ⟨le_rfl, (isSwitchingPartition_def _ ▸ ht).2.1 (Nat.lt_succ_self k)⟩
  simp only [adaptiveSigma, hs_nn, htk_nn, ↓reduceDIte,
    switchIndex_eq_of_mem_Ico ht hs_nn hs, switchIndex_eq_of_mem_Ico ht htk_nn htk_mem]

/-- `(adaptiveProb, adaptiveNets2, 1, 1, adaptiveSigma, adaptivePart)` satisfies Assumption 1. -/
theorem satisfiesAssumption1_adaptive :
    SatisfiesAssumption1 adaptiveProb adaptiveNets2 1 1 adaptiveSigma adaptivePart := by
  rw [satisfiesAssumption1_def]
  have : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProb_exp1
  have hprob : IsProbabilityMeasure adaptiveProb := by rw [adaptiveProb]; infer_instance
  refine ⟨hprob, one_pos, one_pos, isRealTimeDisconnectedJointlyConnected_adaptiveNets2,
    Eventually.of_forall isPiecewiseConstantOn_adaptiveSigma, fun e ↦ ?_⟩
  rw [hasAlternatingRenewalSchedule_def]
  rcases e with ⟨⟨i, j⟩, hadj⟩ | ⟨i, hi⟩
  · simp [unionNetwork_adj, adaptiveNets2] at hadj
  · have hmk : ∀ (initUp : Bool) (upDur downDur : ℕ → (ℕ → ℝ) → ℝ),
        (∀ k, HasLaw (upDur k) (expMeasure 1) adaptiveProb) →
        (∀ k, HasLaw (downDur k) (expMeasure 1) adaptiveProb) →
        iIndepFun (fun k ω ↦ if k % 2 = 0 then upDur (k / 2) ω else downDur (k / 2) ω)
          adaptiveProb →
        (∀ ω k, (if k % 2 = 0 then (if initUp then upDur (k / 2) ω else downDur (k / 2) ω)
          else (if initUp then downDur (k / 2) ω else upDur (k / 2) ω)) = ω k) →
        (∀ b : Bool, (adaptiveNets2 b).pinning i = if b then !initUp else initUp) →
        HasAlternatingRenewalSchedule adaptiveProb adaptiveNets2 1 1 adaptiveSigma
          (Sum.inr ⟨i, hi⟩) := by
      intro initUp upDur downDur hup hdn hind hseq hact
      rw [hasAlternatingRenewalSchedule_def]
      refine ⟨initUp, upDur, downDur, hup, hdn, hind, ?_⟩
      filter_upwards [ae_goodExpPath_adaptiveProb] with ω hω
      simp only [hseq ω]; refine ⟨hω.1, hω.2, fun k s hs ↦ ?_⟩
      have hpart : ∀ n, ∑ j ∈ Finset.range n, ω j = adaptivePart ω n := fun n ↦ by
        classical
        simp [adaptivePart, hω]
      rw [hpart k, hpart (k + 1)] at hs
      have ht := isSwitchingPartition_adaptivePart ω
      have hs_nn : 0 ≤ s := ((isSwitchingPartition_def _ ▸ ht).1 ▸
        (isSwitchingPartition_def _ ▸ ht).2.1.monotone (Nat.zero_le k)).trans hs.1
      have hs_eq : adaptiveSigma ω s = decide (k % 2 = 1) := by
        simp [adaptiveSigma, hs_nn, switchIndex_eq_of_mem_Ico ht hs_nn hs]
      rw [isUnionLinkActive_inr, hs_eq, hact]
      by_cases hk : k % 2 = 0
      · simp [hk]
      · simp [show k % 2 = 1 by omega]
    rw [← hasAlternatingRenewalSchedule_def]
    fin_cases i
    · refine hmk true (fun k ω ↦ ω (2 * k)) (fun k ω ↦ ω (2 * k + 1))
        (fun k ↦ hasLaw_eval_adaptiveProb (2 * k)) (fun k ↦ hasLaw_eval_adaptiveProb (2 * k + 1))
        ?_ (fun ω k ↦ by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hmod : (m + m) % 2 = 0 := by omega
            have hdiv : (m + m) / 2 = m := by omega
            simp [hmod, hdiv, two_mul]
          · have hmod : (2 * m + 1) % 2 = 1 := by omega
            have hdiv : (2 * m + 1) / 2 = m := by omega
            simp [hmod, hdiv])
        (fun b ↦ by cases b <;> simp [adaptiveNets2])
      rw [show (fun (k : ℕ) (ω : ℕ → ℝ) ↦
          if k % 2 = 0 then ω (2 * (k / 2)) else ω (2 * (k / 2) + 1)) =
        fun k ω ↦ ω k by ext k ω; split_ifs <;> congr 1 <;> omega]
      exact @iIndepFun_infinitePi ℕ (fun _ ↦ ℝ) _ (fun _ ↦ ℝ) _
        (fun _ ↦ expMeasure 1) (fun _ ↦ isProb_exp1) (fun _ ↦ id) (fun _ ↦ measurable_id)
    · refine hmk false (fun k ω ↦ ω (2 * k + 1)) (fun k ω ↦ ω (2 * k))
        (fun k ↦ hasLaw_eval_adaptiveProb (2 * k + 1)) (fun k ↦ hasLaw_eval_adaptiveProb (2 * k))
        ?_ (fun ω k ↦ by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hmod : (m + m) % 2 = 0 := by omega
            have hdiv : (m + m) / 2 = m := by omega
            simp [hmod, hdiv, two_mul]
          · have hmod : (2 * m + 1) % 2 = 1 := by omega
            have hdiv : (2 * m + 1) / 2 = m := by omega
            simp [hmod, hdiv])
        (fun b ↦ by cases b <;> simp [adaptiveNets2])
      let g : ℕ → ℕ := fun k ↦ if k % 2 = 0 then k + 1 else k - 1
      have hginj : Function.Injective g := fun a b hab ↦ by
        dsimp [g] at hab; split_ifs at hab <;> omega
      rw [show (fun (k : ℕ) (ω : ℕ → ℝ) ↦
          if k % 2 = 0 then ω (2 * (k / 2) + 1) else ω (2 * (k / 2))) =
        fun k ω ↦ ω (g k) by ext k ω; dsimp [g]; split_ifs <;> congr 1 <;> omega]
      exact (@iIndepFun_infinitePi ℕ (fun _ ↦ ℝ) _ (fun _ ↦ ℝ) _
        (fun _ ↦ expMeasure 1) (fun _ ↦ isProb_exp1) (fun _ ↦ id)
        (fun _ ↦ measurable_id)).precomp hginj

/-- Periodic dwell-1 switching partition `t k = k`. -/
def adaptivePartPeriodic (k : ℕ) : ℝ := (k : ℝ)

/-- Periodic alternating switching signal `σ s = decide (⌊s⌋ % 2 = 1)`. -/
def adaptiveSigmaPeriodic (s : ℝ) : Bool := decide (Int.floor s % 2 = 1)

/-- `adaptiveSigmaPeriodic` is piecewise constant on `adaptivePartPeriodic`. -/
theorem isPiecewiseConstantOn_adaptivePeriodic :
    IsPiecewiseConstantOn adaptivePartPeriodic adaptiveSigmaPeriodic := by
  rw [isPiecewiseConstantOn_def]
  refine ⟨?_, fun k s hs ↦ ?_⟩
  · rw [isSwitchingPartition_def]
    exact ⟨by simp [adaptivePartPeriodic], fun i j hij ↦ by simpa [adaptivePartPeriodic] using hij,
      tendsto_natCast_atTop_atTop⟩
  · have hfl : Int.floor s = (k : ℤ) := Int.floor_eq_iff.mpr
      ⟨by simpa [adaptivePartPeriodic] using hs.1, by simpa [adaptivePartPeriodic] using hs.2⟩
    simp [adaptiveSigmaPeriodic, adaptivePartPeriodic, hfl]

/-- `adaptiveNets2` with `(adaptivePartPeriodic, adaptiveSigmaPeriodic)` satisfies
`IsJointlyConnectedWithDirectedPath`. -/
theorem isJointlyConnectedWithDirectedPath_adaptivePeriodic :
    IsJointlyConnectedWithDirectedPath adaptiveNets2
      adaptivePartPeriodic adaptiveSigmaPeriodic := by
  rw [isJointlyConnectedWithDirectedPath_def]
  have hsig : ∀ k : ℕ, adaptiveSigmaPeriodic (adaptivePartPeriodic k) = decide (k % 2 = 1) :=
    fun k ↦ by
      rw [adaptiveSigmaPeriodic, adaptivePartPeriodic, Int.floor_natCast]
      exact decide_eq_decide.mpr (by omega)
  refine ⟨isRealTimeDisconnectedJointlyConnected_adaptiveNets2,
    isPiecewiseConstantOn_adaptivePeriodic,
    fun m ↦ 2 * m, 2, rfl, fun a b hab ↦ by dsimp only; omega, by norm_num,
    fun m ↦ by simp [adaptivePartPeriodic]; linarith, fun m ↦ ?_, fun m i ↦ ?_⟩
  · rw [hasLeaderSpanningTree_def]; intro i; rw [isLeaderReachable_iff]
    refine ⟨i, ?_, by rw [hasDirectedPath_def]⟩
    rw [unionNetwork_pinning, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
    fin_cases i
    · refine ⟨⟨2 * m, Finset.mem_Ico.mpr ⟨le_rfl, by dsimp only; omega⟩⟩, ?_⟩
      simp [hsig (2 * m), adaptiveNets2]
    · refine ⟨⟨2 * m + 1, Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩
      simp [hsig (2 * m + 1), adaptiveNets2]
  · fin_cases i
    · refine ⟨2 * m, le_rfl, by dsimp only; omega, ?_⟩
      rw [isLeaderReachable_adaptiveNets2_iff]; simp [hsig (2 * m)]
    · refine ⟨2 * m + 1, by dsimp only; omega, by dsimp only; omega, ?_⟩
      rw [isLeaderReachable_adaptiveNets2_iff]; simp [hsig (2 * m + 1)]

private noncomputable def primalPinnedF (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ω := 3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2
  ![2 * y 0 + y 1, -(5 / 4) * (max (y 2) 1 + ω) * (y 0 + y 1), ω]

private lemma primalPinnedF_0 (y : Fin 3 → ℝ) : primalPinnedF y 0 = 2 * y 0 + y 1 := rfl
private lemma primalPinnedF_1 (y : Fin 3 → ℝ) :
    primalPinnedF y 1 = -(5 / 4) * (max (y 2) 1 + (3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2)) *
      (y 0 + y 1) := rfl
private lemma primalPinnedF_2 (y : Fin 3 → ℝ) :
    primalPinnedF y 2 = 3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2 := rfl

private lemma primalPinned_ode_box {a b : ℝ} (hab : a < b) (y₀ : Fin 3 → ℝ)
    (E₀ M₀ R₀ B : ℝ) (hE₀ : y₀ 0 ^ 2 + (y₀ 0 + y₀ 1) ^ 2 = E₀)
    (hM₀ : Real.exp (4 * (b - a)) * E₀ = M₀)
    (hR₀ : 2 * Real.sqrt M₀ + |y₀ 2| + 2 * M₀ * (b - a) + 1 = R₀)
    (hB : R₀ + 1 = B) :
    ∃ y : ℝ → Fin 3 → ℝ, y a = y₀ ∧
      ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (primalPinnedF (y s)) (Set.Icc a b) s := by
  have hE₀_nn : 0 ≤ E₀ := hE₀ ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hM₀_nn : 0 ≤ M₀ := hM₀ ▸ mul_nonneg (Real.exp_pos _).le hE₀_nn
  have hR₀_nn : 0 ≤ R₀ := by
    rw [← hR₀]
    linarith [Real.sqrt_nonneg M₀, abs_nonneg (y₀ 2), mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
  have hB1 : 1 ≤ B := by linarith
  have hBB : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hBB2 : B ^ 2 ≤ B ^ 3 := by nlinarith only [hB1, hBB]
  have hEM : Real.sqrt E₀ ≤ Real.sqrt M₀ := Real.sqrt_le_sqrt <| by
    rw [← hM₀]; exact le_mul_of_one_le_left hE₀_nn (Real.one_le_exp (by linarith))
  refine exists_Icc_ode_of_fin3_apriori hab primalPinnedF y₀
    ⟨R₀, hR₀_nn⟩ ⟨20 * B ^ 3, by positivity⟩ ⟨50 * B ^ 2, by positivity⟩ ?_ ?_ ?_ ?_
  · intro j
    have h0 : |y₀ 0| ≤ Real.sqrt E₀ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y₀ 0 + y₀ 1)])
    have hz : |y₀ 0 + y₀ 1| ≤ Real.sqrt E₀ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y₀ 0)])
    have h1 : |y₀ 1| ≤ |y₀ 0 + y₀ 1| + |y₀ 0| := by
      simpa [sub_eq_add_neg] using abs_sub (y₀ 0 + y₀ 1) (y₀ 0)
    have hle0 : |y₀ 0| ≤ R₀ := by
      linarith only [h0, hEM, hR₀, abs_nonneg (y₀ 2),
        mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le), Real.sqrt_nonneg M₀]
    have hle1 : |y₀ 1| ≤ R₀ := by
      linarith only [h0, hz, h1, hEM, hR₀, abs_nonneg (y₀ 2),
        mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le), Real.sqrt_nonneg M₀]
    have hle2 : |y₀ 2| ≤ R₀ := by
      linarith only [hR₀, Real.sqrt_nonneg M₀, mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
    fin_cases j
    · exact hle0
    · exact hle1
    · exact hle2
  · intro y hy k
    have hyB : ∀ j, |y j| ≤ B := fun j ↦ (hy j).trans hB.le
    have hω_nn : 0 ≤ 3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2 := by
      nlinarith only [sq_nonneg (y 0), sq_nonneg (y 0 + y 1)]
    have hω_le : 3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2 ≤ 6 * B ^ 2 := by
      nlinarith only [abs_le.mp (hyB 0), abs_le.mp (hyB 1)]
    have hm_le : max (y 2) 1 + (3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2) ≤ 7 * B ^ 2 := by
      linarith only [max_le (abs_le.mp (hyB 2)).2 hB1, hω_le, hBB]
    have hm_nn : 0 ≤ max (y 2) 1 + (3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2) :=
      add_nonneg (le_trans zero_le_one (le_max_right _ _)) hω_nn
    have hk0 : |primalPinnedF y 0| ≤ 20 * B ^ 3 := by
      rw [primalPinnedF_0]
      have h0 : |2 * y 0 + y 1| ≤ 3 * B := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hyB 0, hyB 1])
      nlinarith only [h0, hB1, hBB, hBB2]
    have hk1 : |primalPinnedF y 1| ≤ 20 * B ^ 3 := by
      rw [primalPinnedF_1, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4), abs_of_nonneg hm_nn]
      have hz : |y 0 + y 1| ≤ 2 * B := (abs_add_le _ _).trans (by linarith only [hyB 0, hyB 1])
      nlinarith only [hm_nn, hm_le, hz, hB1, hBB, hBB2, abs_nonneg (y 0 + y 1)]
    have hk2 : |primalPinnedF y 2| ≤ 20 * B ^ 3 := by
      rw [primalPinnedF_2, abs_of_nonneg hω_nn]; nlinarith only [hω_nn, hω_le, hB1, hBB]
    fin_cases k
    · exact hk0
    · exact hk1
    · exact hk2
  · intro y y' hy hy' k
    have hyB : ∀ j, |y j| ≤ B := fun j ↦ (hy j).trans hB.le
    have hyB' : ∀ j, |y' j| ≤ B := fun j ↦ (hy' j).trans hB.le
    let d : ℝ := ‖y - y'‖
    have hd_nn : 0 ≤ d := norm_nonneg (y - y')
    have hd : ∀ j, |y j - y' j| ≤ d := fun j ↦ norm_le_pi_norm (y - y') j
    have hω_diff := quadForm_lip 3 2 1 B (by linarith) y y' hyB hyB'
    have hq : |(3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2) -
        (3 * y' 0 ^ 2 + 2 * y' 0 * y' 1 + y' 1 ^ 2)| ≤ 12 * B * d := by
      have hω1 : |(3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2) -
          (3 * y' 0 ^ 2 + 2 * y' 0 * y' 1 + y' 1 ^ 2)| ≤
          2 * (|(3 : ℝ)| + |(2 : ℝ)| + |(1 : ℝ)|) * B * ‖y - y'‖ := by
        simpa only [one_mul] using hω_diff
      have hcoef : 2 * (|(3 : ℝ)| + |(2 : ℝ)| + |(1 : ℝ)|) = 12 := by norm_num
      rw [hcoef] at hω1; exact hω1
    have hk0 : |primalPinnedF y 0 - primalPinnedF y' 0| ≤ 50 * B ^ 2 * d := by
      rw [primalPinnedF_0, primalPinnedF_0,
        show 2 * y 0 + y 1 - (2 * y' 0 + y' 1) = 2 * (y 0 - y' 0) + (y 1 - y' 1) by ring]
      have h0 : |2 * (y 0 - y' 0) + (y 1 - y' 1)| ≤ 3 * d := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hd 0, hd 1])
      nlinarith only [h0, hB1, hBB, hd_nn]
    have hk1 : |primalPinnedF y 1 - primalPinnedF y' 1| ≤ 50 * B ^ 2 * d := by
      rw [primalPinnedF_1, primalPinnedF_1]
      let m := max (y 2) 1 + (3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2)
      let m' := max (y' 2) 1 + (3 * y' 0 ^ 2 + 2 * y' 0 * y' 1 + y' 1 ^ 2)
      have hm_le : |m| ≤ 7 * B ^ 2 := by
        rw [abs_of_nonneg (add_nonneg (le_trans zero_le_one (le_max_right _ _))
          (by nlinarith only [sq_nonneg (y 0), sq_nonneg (y 0 + y 1)]))]
        dsimp [m]
        nlinarith only [max_le (abs_le.mp (hyB 2)).2 hB1, abs_le.mp (hyB 0),
          abs_le.mp (hyB 1), hB1]
      have hm_diff : |m - m'| ≤ (1 + 12 * B) * d := by
        have htri : |m - m'| ≤ |max (y 2) 1 - max (y' 2) 1| +
            |(3 * y 0 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2) -
              (3 * y' 0 ^ 2 + 2 * y' 0 * y' 1 + y' 1 ^ 2)| := by
          simpa [m, m', add_sub_add_comm] using abs_add_le
            (max (y 2) 1 - max (y' 2) 1) _
        have hmax := (abs_max_sub_max_le (y 2) (y' 2) 1).trans (hd 2)
        linarith only [htri, hmax, hq]
      have hz' : |y' 0 + y' 1| ≤ 2 * B := (abs_add_le _ _).trans (by linarith only [hyB' 0, hyB' 1])
      have hzd : |(y 0 + y 1) - (y' 0 + y' 1)| ≤ 2 * d := by
        rw [show (y 0 + y 1) - (y' 0 + y' 1) = (y 0 - y' 0) + (y 1 - y' 1) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hd 0, hd 1])
      rw [show -(5 / 4) * m * (y 0 + y 1) - -(5 / 4) * m' * (y' 0 + y' 1) =
        -(5 / 4) * (m * (y 0 + y 1) - m' * (y' 0 + y' 1)) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      have hmul2 : |(y 0 + y 1) * m - (y' 0 + y' 1) * m'| ≤
          (2 * d) * (7 * B ^ 2) + (2 * B) * ((1 + 12 * B) * d) := by
        have h1 : |(y 0 + y 1) - (y' 0 + y' 1)| * |m| ≤ (2 * d) * (7 * B ^ 2) :=
          mul_le_mul hzd hm_le (abs_nonneg _) (by linarith)
        have h2 : |y' 0 + y' 1| * |m - m'| ≤ (2 * B) * ((1 + 12 * B) * d) :=
          mul_le_mul hz' hm_diff (abs_nonneg _) (by linarith)
        exact (abs_mul_sub_mul_le (y 0 + y 1) m (y' 0 + y' 1) m').trans (by linarith only [h1, h2])
      rw [mul_comm m (y 0 + y 1), mul_comm m' (y' 0 + y' 1)]
      nlinarith only [hmul2, hB1, hBB, hd_nn]
    have hk2 : |primalPinnedF y 2 - primalPinnedF y' 2| ≤ 50 * B ^ 2 * d := by
      rw [primalPinnedF_2, primalPinnedF_2]
      nlinarith only [hq, hB1, hBB, hd_nn]
    fin_cases k
    · exact hk0
    · exact hk1
    · exact hk2
  · intro c y hac hcb hya hy_ode s hs j
    have hy_cont : ContinuousOn y (Set.Icc a c) := fun τ hτ ↦ (hy_ode τ hτ).continuousWithinAt
    have hcoord : ∀ j : Fin 3, ∀ τ ∈ Set.Ioo a c,
        HasDerivAt (fun t ↦ y t j) (primalPinnedF (y τ) j) τ := fun j τ hτ ↦
      (hasDerivAt_pi.mp ((hy_ode τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))) j
    let u : ℝ → ℝ := fun τ ↦ y τ 0 ^ 2 + (y τ 0 + y τ 1) ^ 2
    have hu_cont : ContinuousOn u (Set.Icc a c) :=
      ((continuous_apply 0).comp_continuousOn hy_cont).pow 2 |>.add
        ((((continuous_apply 0).comp_continuousOn hy_cont).add
          ((continuous_apply 1).comp_continuousOn hy_cont)).pow 2)
    have hu_bnd : ∀ τ ∈ Set.Icc a c, u τ ≤ M₀ := fun τ hτ ↦ by
      have hu_d : ∀ r ∈ Set.Ioo a c, HasDerivAt u
          (2 * y r 0 * primalPinnedF (y r) 0 +
            2 * (y r 0 + y r 1) * (primalPinnedF (y r) 0 + primalPinnedF (y r) 1)) r :=
        fun r hr ↦ by
          simpa using ((hcoord 0 r hr).fun_pow 2).fun_add
            (((hcoord 0 r hr).fun_add (hcoord 1 r hr)).fun_pow 2)
      have hu_le : ∀ r ∈ Set.Ioo a c,
          2 * y r 0 * primalPinnedF (y r) 0 +
            2 * (y r 0 + y r 1) * (primalPinnedF (y r) 0 + primalPinnedF (y r) 1) ≤ 4 * u r :=
        fun r _ ↦ by
          rw [primalPinnedF_0, primalPinnedF_1]
          have hω_nn : 0 ≤ 3 * y r 0 ^ 2 + 2 * y r 0 * y r 1 + y r 1 ^ 2 := by
            nlinarith only [sq_nonneg (y r 0), sq_nonneg (y r 0 + y r 1)]
          have hm1 : 1 ≤ max (y r 2) 1 + (3 * y r 0 ^ 2 + 2 * y r 0 * y r 1 + y r 1 ^ 2) := by
            linarith only [le_max_right (y r 2) 1, hω_nn]
          dsimp only [u]
          nlinarith only [hm1, sq_nonneg (y r 0 - (y r 0 + y r 1)), sq_nonneg (y r 0 + y r 1)]
      simpa [u, hya, hE₀, hM₀] using energy_bound_of_hasDerivAt_le hac hcb
        (by norm_num : (0 : ℝ) ≤ 4) hu_cont (by dsimp [u]; positivity) hu_d hu_le τ hτ
    have hs0 : |y s 0| ≤ Real.sqrt M₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (y s 0 + y s 1), hu_bnd s hs])
    have hsz : |y s 0 + y s 1| ≤ Real.sqrt M₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (y s 0), hu_bnd s hs])
    have hs1 : |y s 1| ≤ 2 * Real.sqrt M₀ :=
      ((abs_sub (y s 0 + y s 1) (y s 0)).trans' (by simp [sub_eq_add_neg])).trans (by linarith)
    have h2M_nn : 0 ≤ 2 * M₀ := by linarith only [hM₀_nn]
    have hs2 := coord2_abs_le_of_hasDerivAt_bounds hac hcb h2M_nn hya hy_cont
      (hcoord 2)
      (fun τ _ ↦ by
        rw [primalPinnedF_2]
        nlinarith only [sq_nonneg (y τ 0), sq_nonneg (y τ 0 + y τ 1)])
      (fun τ hτ ↦ by
        have huτ := hu_bnd τ ⟨hτ.1.le, hτ.2.le⟩
        rw [primalPinnedF_2]; dsimp only [u] at huτ
        nlinarith only [huτ, sq_nonneg (y τ 0)]) s hs
    have hle0 : |y s 0| ≤ R₀ := by
      linarith only [hs0, hR₀, abs_nonneg (y₀ 2),
        mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le), Real.sqrt_nonneg M₀]
    have hle1 : |y s 1| ≤ R₀ := by
      linarith only [hs1, hR₀, abs_nonneg (y₀ 2),
        mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
    have hle2 : |y s 2| ≤ R₀ := by
      linarith only [hs2, hR₀, Real.sqrt_nonneg M₀]
    fin_cases j
    · exact hle0
    · exact hle1
    · exact hle2

private lemma exists_primalPinned_on_Icc {a b : ℝ} (hab : a < b) (y₀ : Fin 3 → ℝ) :
    ∃ y : ℝ → Fin 3 → ℝ, y a = y₀ ∧
      ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (primalPinnedF (y s)) (Set.Icc a b) s :=
  primalPinned_ode_box hab y₀ _ _ _ _ rfl rfl rfl rfl

/-- For ANY piecewise-constant switching signal on `adaptiveNets2`, there exists a global
`IsSwitchingAdaptiveTrajectory` starting at `x i 0 - adaptiveX0 0 = ![1, 0]` and `γ i 0 = 1`. -/
theorem exists_switchingAdaptiveTrajectory_of_piecewise
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (t : ℕ → ℝ) (σ : ℝ → Bool) (htσ : IsPiecewiseConstantOn t σ) :
    ∃ (x : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
      IsSwitchingAdaptiveTrajectory adaptiveA adaptiveB adaptiveF ⟨adaptiveNets2, σ⟩
        adaptiveP (feedbackGainMatrix adaptiveB adaptiveK adaptiveP) t adaptiveX0 x γ ∧
      (∀ i : Fin 2, x i 0 - adaptiveX0 0 = ![1, 0] ∧ γ i 0 = 1) := by
  have ht : IsSwitchingPartition t := (isPiecewiseConstantOn_def t σ ▸ htσ).1
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  let step : Fin 2 → ℕ → (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) := fun i k y₀ s ↦
    if (adaptiveNets2 (σ (t k))).pinning i = true then
      Classical.choose (exists_primalPinned_on_Icc (hmono (Nat.lt_succ_self k)) y₀) s
    else
      ![Real.exp (2 * (s - t k)) * y₀ 0 + ((Real.exp (2 * (s - t k)) - 1) / 2) * y₀ 1,
        y₀ 1, y₀ 2]
  have hstep_init : ∀ i k y₀, step i k y₀ (t k) = y₀ := fun i k y₀ ↦ by
    dsimp [step]; split_ifs
    · exact (Classical.choose_spec (exists_primalPinned_on_Icc (hmono (Nat.lt_succ_self k)) y₀)).1
    · ext j; fin_cases j <;> simp
  have hstep_ode : ∀ i k y₀ s, s ∈ Set.Icc (t k) (t (k + 1)) →
      HasDerivWithinAt (step i k y₀)
        (if (adaptiveNets2 (σ (t k))).pinning i = true then primalPinnedF (step i k y₀ s)
          else ![2 * (step i k y₀ s 0) + step i k y₀ s 1, 0, 0])
        (Set.Icc (t k) (t (k + 1))) s := fun i k y₀ s hs ↦ by
    dsimp [step]; split_ifs
    · exact
        (Classical.choose_spec (exists_primalPinned_on_Icc (hmono (Nat.lt_succ_self k)) y₀)).2 s hs
    · rw [hasDerivWithinAt_pi]; intro j; fin_cases j <;> dsimp only
      · have hexp :
            HasDerivAt (fun τ ↦ Real.exp (2 * (τ - t k))) (2 * Real.exp (2 * (s - t k))) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).sub_const (t k)).const_mul 2).exp
        exact ((hexp.mul_const (y₀ 0)).add
          (((hexp.sub_const 1).div_const 2).mul_const (y₀ 1))).hasDerivWithinAt.congr_deriv
          (by dsimp; ring)
      · exact hasDerivWithinAt_const s _ (y₀ 1)
      · exact hasDerivWithinAt_const s _ (y₀ 2)
  let y : Fin 2 → ℝ → Fin 3 → ℝ := fun i ↦ gluedTraj ht ![1, 0, 1] (step i)
  let x : Fin 2 → ℝ → Fin 2 → ℝ := fun i s ↦ ![y i s 0 + adaptiveX0 s 0, y i s 1 + adaptiveX0 s 1]
  let γ : Fin 2 → ℝ → ℝ := fun i s ↦ y i s 2
  have hy_cont : ∀ i : Fin 2, ContinuousOn (y i) (Set.Ici 0) := fun i ↦
    continuousOn_gluedTraj ht ![1, 0, 1] (step i) (hstep_init i)
      (fun k y₀ s hs ↦ (hstep_ode i k y₀ s hs).continuousWithinAt)
  have hseg_ode : ∀ (i : Fin 2) (k : ℕ) (r : ℝ), r ∈ Set.Ioo (t k) (t (k + 1)) →
      HasDerivWithinAt (gluedSeg t ![1, 0, 1] (step i) k)
        (if (adaptiveNets2 (σ (t k))).pinning i = true then
          primalPinnedF (gluedSeg t ![1, 0, 1] (step i) k r)
        else ![2 * gluedSeg t ![1, 0, 1] (step i) k r 0 +
          gluedSeg t ![1, 0, 1] (step i) k r 1, 0, 0])
        (Set.Icc (t k) (t (k + 1))) r := fun i k r hr ↦ by
    cases k <;> exact hstep_ode i _ _ r ⟨hr.1.le, hr.2.le⟩
  have hγ_ge_one : ∀ i : Fin 2, ∀ s : ℝ, 0 ≤ s → 1 ≤ γ i s := fun i ↦
    nonneg_ge_one_of_piecewise_hasDerivAt_nonneg ht
      ((continuous_apply 2).comp_continuousOn (hy_cont i))
      (by dsimp only [γ, y]; rw [gluedTraj_zero ht ![1, 0, 1] (step i) (hstep_init i)]; norm_num)
      fun k ↦
      ⟨fun r ↦ if (adaptiveNets2 (σ (t k))).pinning i = true then
        primalPinnedF (gluedSeg t ![1, 0, 1] (step i) k r) 2 else 0, fun r hr ↦ by
        have hd := (hasDerivAt_pi.mp (hasDerivAt_gluedTraj_of_Ioo ht ![1, 0, 1] (step i)
          (hstep_init i) hr (hseg_ode i k r hr))) 2
        by_cases hp : (adaptiveNets2 (σ (t k))).pinning i = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)] at hd
          dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
          refine ⟨hd, ?_⟩
          rw [primalPinnedF_2]
          nlinarith only [sq_nonneg (gluedSeg t ![1, 0, 1] (step i) k r 0),
            sq_nonneg (gluedSeg t ![1, 0, 1] (step i) k r 0 +
              gluedSeg t ![1, 0, 1] (step i) k r 1)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)] at hd
          dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
          exact ⟨hd, le_rfl⟩⟩
  refine ⟨x, γ, ?_, fun i ↦ ?_⟩
  · rw [isSwitchingAdaptiveTrajectory_def]
    refine ⟨htσ, fun τ _ ↦ (hasDerivAt_adaptiveX0 τ).continuousAt.continuousWithinAt, fun i ↦ ?_,
      fun i ↦ (continuous_apply 2).comp_continuousOn (hy_cont i), fun k ↦ ?_⟩
    · have hx0c : ContinuousOn adaptiveX0 (Set.Ici 0) :=
        fun τ _ ↦ (hasDerivAt_adaptiveX0 τ).continuousAt.continuousWithinAt
      rw [continuousOn_pi]; intro j; fin_cases j <;> dsimp only
      · exact ((continuous_apply 0).comp_continuousOn (hy_cont i)).add
          ((continuous_apply 0).comp_continuousOn hx0c)
      · exact ((continuous_apply 1).comp_continuousOn (hy_cont i)).add
          ((continuous_apply 1).comp_continuousOn hx0c)
    · rw [isAdaptiveTrajectoryOn_def]; intro s' hs'
      refine ⟨hasDerivAt_adaptiveX0 s', fun i ↦ ?_⟩
      have hs_nn : 0 ≤ s' := (ht0 ▸ hmono.monotone (Nat.zero_le k)).trans hs'.1.le
      have hder := hasDerivAt_gluedTraj_of_Ioo ht ![1, 0, 1] (step i) (hstep_init i) hs'
        (hseg_ode i k s' hs')
      rw [← gluedTraj_eq_on_Icc ht ![1, 0, 1] (step i) (hstep_init i) k
        ⟨hs'.1.le, hs'.2.le⟩] at hder
      have hd := hasDerivAt_pi.mp hder
      have hx_der := hasDerivAt_pi.mp (hasDerivAt_adaptiveX0 s')
      have hsub : adaptiveX0 s' - x i s' = ![-y i s' 0, -y i s' 1] := by
        ext j; fin_cases j <;> simp [x, adaptiveX0_apply]
      dsimp only
      rw [SwitchingNetwork.activeGraph_def, neighborSyncSignal_adaptiveNets2, hsub]
      have hpin : (adaptiveNets2 (σ (t k))).pinning i = true ↔ i = (if σ (t k) then 1 else 0) := by
        simp [adaptiveNets2]
      by_cases hp : (adaptiveNets2 (σ (t k))).pinning i = true
      · have hpi := hpin.mp hp
        have hω : weightedQuadNorm adaptiveP ![-y i s' 0, -y i s' 1] =
            3 * y i s' 0 ^ 2 + 2 * y i s' 0 * y i s' 1 + y i s' 1 ^ 2 := by
          simp [weightedQuadNorm_def, adaptiveP, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        have hmax : max (y i s' 2) 1 = γ i s' := max_eq_left (hγ_ge_one i s' hs_nn)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)] at hd
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpi h), hω]
        refine ⟨(hd 2).congr_deriv (by rw [primalPinnedF_2]), ?_⟩
        rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp only
        · refine ((hd 0).add (hx_der 0)).congr_deriv ?_
          rw [primalPinnedF_0, feedbackGainMatrix_adaptive]
          simp [x, adaptiveA, adaptiveB, adaptiveF_apply,
            dotProduct, Matrix.vecHead, Matrix.vecTail]; ring
        · refine ((hd 1).add (hx_der 1)).congr_deriv ?_
          rw [primalPinnedF_1, feedbackGainMatrix_adaptive, hmax]
          simp [x, adaptiveA, adaptiveB, adaptiveF_apply,
            dotProduct, Matrix.vecHead, Matrix.vecTail, γ]; ring
      · have hpi : i ≠ (if σ (t k) then 1 else 0) := fun h ↦ hp (hpin.mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)] at hd
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpi)]
        simp only [weightedQuadNorm_def, zero_dotProduct]
        refine ⟨hd 2, ?_⟩
        rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp only
        · refine ((hd 0).add (hx_der 0)).congr_deriv ?_
          simp [x, adaptiveA, adaptiveF_apply, Matrix.vecHead, Matrix.vecTail]; ring
        · refine ((hd 1).add (hx_der 1)).congr_deriv ?_
          simp [x, adaptiveA, adaptiveF_apply, Matrix.vecHead, Matrix.vecTail]
  · change x i 0 - adaptiveX0 0 = ![1, 0] ∧ y i 0 2 = 1
    have hy0 : y i 0 = ![1, 0, 1] := gluedTraj_zero ht ![1, 0, 1] (step i) (hstep_init i)
    refine ⟨?_, by simp [hy0]⟩
    ext j; fin_cases j <;> simp [x, hy0]

/-- Universal exponential lower bound for ANY switching adaptive trajectory on `adaptiveNets2`
starting from `x i 0 - adaptiveX0 0 = ![1, 0]` and `1 ≤ γ i 0`. -/
theorem adaptiveTrajectory_exp_lower_bound
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (t : ℕ → ℝ) (σ : ℝ → Bool) (x : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ)
    (htraj : IsSwitchingAdaptiveTrajectory adaptiveA adaptiveB adaptiveF ⟨adaptiveNets2, σ⟩
      adaptiveP (feedbackGainMatrix adaptiveB adaptiveK adaptiveP) t adaptiveX0 x γ)
    (hinit : ∀ i : Fin 2, x i 0 - adaptiveX0 0 = ![1, 0] ∧ 1 ≤ γ i 0) :
    ∀ (i : Fin 2) (s : ℝ), 0 ≤ s →
      0 ≤ (x i s - adaptiveX0 s) 0 + (x i s - adaptiveX0 s) 1 ∧
      Real.exp s ≤ (x i s - adaptiveX0 s) 0 := by
  rw [isSwitchingAdaptiveTrajectory_def] at htraj
  obtain ⟨htσ, hx0_c, hx_c, hγ_c, hode⟩ := htraj
  simp_rw [isAdaptiveTrajectoryOn_def] at hode
  have ht : IsSwitchingPartition t := (isPiecewiseConstantOn_def t σ ▸ htσ).1
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  have hp : adaptiveP.PosDef :=
    (isHurwitzRiccatiPair_def _ _ _ _ _ ▸ isHurwitzRiccatiPair_adaptive).2.2.1
  intro i
  have hγ_ge1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ γ i s :=
    nonneg_ge_one_of_piecewise_hasDerivAt_nonneg ht (hγ_c i) (hinit i).2 fun k ↦
      ⟨fun r ↦ weightedQuadNorm adaptiveP (neighborSyncSignal
        ((⟨adaptiveNets2, σ⟩ : SwitchingNetwork Bool (Fin 2)).activeGraph (t k))
        (adaptiveX0 r) (fun j ↦ x j r) i), fun r hr ↦
        ⟨(hode k r hr).2 i |>.1, weightedQuadNorm_nonneg hp _⟩⟩
  let e : ℝ → Fin 2 → ℝ := fun s ↦ x i s - adaptiveX0 s
  let w : ℝ → ℝ := fun s ↦ e s 0
  let g : ℝ → ℝ := fun s ↦ e s 0 + e s 1
  let α : ℕ → ℝ → ℝ := fun k s ↦
    if i = (if σ (t k) then 1 else 0) then
      (5 / 4) * (γ i s + weightedQuadNorm adaptiveP (-e s))
    else 0
  have he_cont : ContinuousOn e (Set.Ici 0) := (hx_c i).sub hx0_c
  have hw_cont : ContinuousOn w (Set.Ici 0) := (continuous_apply 0).comp_continuousOn he_cont
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_apply 0).comp_continuousOn he_cont).add
      ((continuous_apply 1).comp_continuousOn he_cont)
  have hw_der : ∀ k s, s ∈ Set.Ioo (t k) (t (k + 1)) → HasDerivAt w (1 * w s + 1 * g s) s := by
    intro k s hs
    obtain ⟨hx0d, hxd⟩ := hode k s hs
    refine (((hasDerivAt_pi.mp (hxd i).2) 0).sub ((hasDerivAt_pi.mp hx0d) 0)).congr_deriv ?_
    rw [SwitchingNetwork.activeGraph_def, neighborSyncSignal_adaptiveNets2]
    by_cases hi : i = (if σ (t k) then 1 else 0)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      simp [w, g, e, adaptiveA, adaptiveB, adaptiveF_apply,
        dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      simp [w, g, e, adaptiveA, adaptiveB, adaptiveF_apply,
        dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]; ring
  have hg_der : ∀ k s, s ∈ Set.Ioo (t k) (t (k + 1)) →
      HasDerivAt g (1 * w s + (1 - α k s) * g s) s := by
    intro k s hs
    obtain ⟨hx0d, hxd⟩ := hode k s hs
    have he0 := ((hasDerivAt_pi.mp (hxd i).2) 0).sub ((hasDerivAt_pi.mp hx0d) 0)
    have he1 := ((hasDerivAt_pi.mp (hxd i).2) 1).sub ((hasDerivAt_pi.mp hx0d) 1)
    refine (he0.add he1).congr_deriv ?_
    have hsub : adaptiveX0 s - x i s = -e s := by simp [e]
    dsimp only [w, g, α]
    rw [SwitchingNetwork.activeGraph_def, neighborSyncSignal_adaptiveNets2, hsub]
    by_cases hi : i = (if σ (t k) then 1 else 0)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), feedbackGainMatrix_adaptive]
      simp [e, adaptiveA, adaptiveB, adaptiveF_apply,
        dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      simp [e, adaptiveA, adaptiveB, adaptiveF_apply,
        dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]; ring
  have hα_nn : ∀ k s, s ∈ Set.Ioo (t k) (t (k + 1)) → 0 ≤ α k s := fun k s hs ↦ by
    by_cases hmatch : i = (if σ (t k) then 1 else 0)
    · simp only [α, hmatch, ↓reduceIte]
      have hs_nn : 0 ≤ s := (ht0 ▸ hmono.monotone (Nat.zero_le k)).trans hs.1.le
      have hγs := hγ_ge1 s hs_nn; rw [hmatch] at hγs
      nlinarith only [hγs, weightedQuadNorm_nonneg hp (-e s)]
    · simp only [α, hmatch, ↓reduceIte]; exact le_rfl
  have he0_init : e 0 = ![1, 0] := (hinit i).1
  have hres := coupled_barrier_lower_bound ht one_pos zero_le_one one_pos hw_cont hg_cont
    (by simp [w, he0_init]) (by simp [g, he0_init]) hw_der hg_der hα_nn
  intro s hs; simpa only [w, g, e, Pi.sub_apply, one_mul] using hres s hs

/-- Non-vacuity witness for the adaptive control setting (Theorem 3 / Assumption 1). -/
theorem exists_nonvacuous_adaptive_witness
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (prob : Measure (ℕ → ℝ)) (nets : Bool → DirectedCommNetwork (Fin 2)) (lam mu : ℝ)
      (σ : (ℕ → ℝ) → ℝ → Bool) (part : (ℕ → ℝ) → ℕ → ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ρ γstar : ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : ℝ → Fin 2 → ℝ),
      SatisfiesAssumption1 prob nets lam mu σ part ∧ IsElementwiseLipschitz f ρ ∧
      A.IsControllable B ∧ 1 < γstar ∧ IsHurwitzRiccatiPair A B γstar K P ∧
      IsUnboundedOnNonneg x₀ ∧
      ∀ᵐ ω ∂prob, ∃ x γ,
        IsSwitchingAdaptiveTrajectory A B f ⟨nets, σ ω⟩ P (feedbackGainMatrix B K P)
          (part ω) x₀ x γ ∧ (∀ i, x i 0 - x₀ 0 = ![1, 0] ∧ γ i 0 = 1) := by
  refine ⟨adaptiveProb, adaptiveNets2, 1, 1, adaptiveSigma, adaptivePart, adaptiveA, adaptiveB,
    adaptiveF, 2, 2, adaptiveK, adaptiveP, adaptiveX0, satisfiesAssumption1_adaptive,
    isElementwiseLipschitz_adaptiveF, isControllable_adaptiveA_adaptiveB, by norm_num,
    isHurwitzRiccatiPair_adaptive, isUnboundedOnNonneg_adaptiveX0, ?_⟩
  have hpc := ((satisfiesAssumption1_def _ _ _ _ _ _).mp satisfiesAssumption1_adaptive).2.2.2.2.1
  filter_upwards [hpc] with ω hω
  exact exists_switchingAdaptiveTrajectory_of_piecewise (adaptivePart ω) (adaptiveSigma ω) hω

/-- Disproof of Theorem 3 (`\label{thm1}`): adaptive pinning synchronization fails under
Assumption 1, Assumptions 2–3, `1 < γstar`, and Hurwitz–Riccati pair conditions. -/
theorem refute_thm1_adaptive
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (prob : Measure (ℕ → ℝ)) (nets : Bool → DirectedCommNetwork (Fin 2)) (lam mu : ℝ)
      (σ : (ℕ → ℝ) → ℝ → Bool) (part : (ℕ → ℝ) → ℕ → ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ρ γstar : ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : ℝ → Fin 2 → ℝ),
      SatisfiesAssumption1 prob nets lam mu σ part ∧ IsElementwiseLipschitz f ρ ∧
      A.IsControllable B ∧ 1 < γstar ∧ IsHurwitzRiccatiPair A B γstar K P ∧
      IsUnboundedOnNonneg x₀ ∧
      (∀ᵐ ω ∂prob, ∃ x γ,
        (∀ i, x i 0 - x₀ 0 = ![1, 0] ∧ γ i 0 = 1) ∧
        IsSwitchingAdaptiveTrajectory A B f ⟨nets, σ ω⟩ P (feedbackGainMatrix B K P)
          (part ω) x₀ x γ ∧ ¬ IsSynchronized x₀ x) ∧
      (∀ (ω : ℕ → ℝ) (x : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
        IsSwitchingAdaptiveTrajectory A B f ⟨nets, σ ω⟩ P (feedbackGainMatrix B K P)
          (part ω) x₀ x γ → (∀ i, x i 0 - x₀ 0 = ![1, 0] ∧ 1 ≤ γ i 0) →
        (∀ i s, 0 ≤ s → Real.exp s ≤ (x i s - x₀ s) 0) ∧ ¬ IsSynchronized x₀ x) := by
  refine ⟨adaptiveProb, adaptiveNets2, 1, 1, adaptiveSigma, adaptivePart, adaptiveA, adaptiveB,
    adaptiveF, 2, 2, adaptiveK, adaptiveP, adaptiveX0, satisfiesAssumption1_adaptive,
    isElementwiseLipschitz_adaptiveF, isControllable_adaptiveA_adaptiveB, by norm_num,
    isHurwitzRiccatiPair_adaptive, isUnboundedOnNonneg_adaptiveX0, ?_, ?_⟩
  · have hpc := ((satisfiesAssumption1_def _ _ _ _ _ _).mp satisfiesAssumption1_adaptive).2.2.2.2.1
    filter_upwards [hpc] with ω hω
    obtain ⟨x, γ, htraj, hinit⟩ :=
      exists_switchingAdaptiveTrajectory_of_piecewise (adaptivePart ω) (adaptiveSigma ω) hω
    refine ⟨x, γ, hinit, htraj, not_isSynchronized_of_exp_lb ⟨0, fun s hs ↦ ?_⟩⟩
    exact (Real.one_le_exp hs).trans (adaptiveTrajectory_exp_lower_bound (adaptivePart ω)
      (adaptiveSigma ω) x γ htraj (fun i ↦ ⟨(hinit i).1, (hinit i).2.ge⟩) 0 s hs).2
  · intro ω x γ htraj hinit
    have hlb := fun i s hs ↦ (adaptiveTrajectory_exp_lower_bound (adaptivePart ω)
      (adaptiveSigma ω) x γ htraj hinit i s hs).2
    exact ⟨hlb, not_isSynchronized_of_exp_lb
      ⟨0, fun s hs ↦ (Real.one_le_exp hs).trans (hlb 0 s hs)⟩⟩

/-- Disproof of Corollary 1: adaptive pinning synchronization fails under jointly connected
switching topologies satisfying the directed path condition. -/
theorem refute_cor1_jointly_connected_adaptive
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (nets : Bool → DirectedCommNetwork (Fin 2)) (t : ℕ → ℝ) (σ : ℝ → Bool)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ρ γstar : ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : ℝ → Fin 2 → ℝ),
      IsJointlyConnectedWithDirectedPath nets t σ ∧ IsElementwiseLipschitz f ρ ∧
      A.IsControllable B ∧ 1 < γstar ∧ IsHurwitzRiccatiPair A B γstar K P ∧
      IsUnboundedOnNonneg x₀ ∧
      (∃ x γ, (∀ i, x i 0 - x₀ 0 = ![1, 0] ∧ γ i 0 = 1) ∧
        IsSwitchingAdaptiveTrajectory A B f ⟨nets, σ⟩ P (feedbackGainMatrix B K P) t x₀ x γ ∧
        ¬ IsSynchronized x₀ x) ∧
      (∀ x γ, IsSwitchingAdaptiveTrajectory A B f ⟨nets, σ⟩ P (feedbackGainMatrix B K P)
          t x₀ x γ → (∀ i, x i 0 - x₀ 0 = ![1, 0] ∧ 1 ≤ γ i 0) →
        (∀ i s, 0 ≤ s → Real.exp s ≤ (x i s - x₀ s) 0) ∧ ¬ IsSynchronized x₀ x) := by
  refine ⟨adaptiveNets2, adaptivePartPeriodic, adaptiveSigmaPeriodic, adaptiveA, adaptiveB,
    adaptiveF, 2, 2, adaptiveK, adaptiveP, adaptiveX0,
    isJointlyConnectedWithDirectedPath_adaptivePeriodic, isElementwiseLipschitz_adaptiveF,
    isControllable_adaptiveA_adaptiveB, by norm_num, isHurwitzRiccatiPair_adaptive,
    isUnboundedOnNonneg_adaptiveX0, ?_, ?_⟩
  · obtain ⟨x, γ, htraj, hinit⟩ := exists_switchingAdaptiveTrajectory_of_piecewise
      adaptivePartPeriodic adaptiveSigmaPeriodic isPiecewiseConstantOn_adaptivePeriodic
    refine ⟨x, γ, hinit, htraj, not_isSynchronized_of_exp_lb ⟨0, fun s hs ↦ ?_⟩⟩
    exact (Real.one_le_exp hs).trans (adaptiveTrajectory_exp_lower_bound adaptivePartPeriodic
      adaptiveSigmaPeriodic x γ htraj (fun i ↦ ⟨(hinit i).1, (hinit i).2.ge⟩) 0 s hs).2
  · intro x γ htraj hinit
    have hlb := fun i s hs ↦ (adaptiveTrajectory_exp_lower_bound adaptivePartPeriodic
      adaptiveSigmaPeriodic x γ htraj hinit i s hs).2
    exact ⟨hlb, not_isSynchronized_of_exp_lb
      ⟨0, fun s hs ↦ (Real.one_le_exp hs).trans (hlb 0 s hs)⟩⟩

end

end

end Papers.arxiv_2604_23203
