module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kagan Akcay, MohammadJavad Salehi, Giuseppe
   Caire, "Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks",
   arXiv:2603.28372 (v1), https://arxiv.org/abs/2603.28372v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2603_28372.Defs
public import Papers.arxiv_2603_28372.FairnessScheduling

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dynamic Scheduling via Lyapunov DPP and Reduced-Complexity WSRM
Formalizes `main.tex` Sections V and V-A (`arXiv:2603.28372v1`):
virtual arrivals (19)-(20), Lyapunov DPP $O(1/V)$ convergence (18), and reduced WSRM (21). -/

public section
namespace Papers.arxiv_2603_28372
open Finset
/-! ### Elementary Instantaneous Rate Bounds and Plateau Helpers -/
theorem transmissionSlots_mono {L t m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : transmissionSlots L t m₁ ≤
    transmissionSlots L t m₂ := (transmissionSlots_def ..).symm ▸ (transmissionSlots_def ..).symm ▸
  Nat.sub_le_sub_left (Nat.choose_le_choose _ (Nat.sub_le_sub_left h L)) _
/-- Plateau of `transmissionSlots` for `L - t ≤ m`. -/ theorem transmissionSlots_plateau
    {L t m : ℕ} (hm : L - t ≤ m) : transmissionSlots L t m = L.choose (t + 1) := by
  rw [transmissionSlots_def, Nat.choose_eq_zero_of_lt (by omega : L - m < t + 1), Nat.sub_zero]
/-- Nonnegative `instantRate`. -/ theorem instantRate_nonneg (L t m : ℕ) : 0 ≤ instantRate L t m :=
  (instantRate_def ..).symm ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
private lemma instantRate_le_choose_uncond (L t m : ℕ) :
    instantRate L t m ≤ (L.choose t : ℝ) := by
  rw [instantRate_def]; by_cases h0 : transmissionSlots L t m = 0
  · simp [h0]
  · exact div_le_self (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0))
/-- Plateau of `instantRate` for `L - t ≤ m`. -/ theorem instantRate_plateau {L t m : ℕ}
    (hm : L - t ≤ m) : instantRate L t m = instantRate L t (L - t) := by
  simp only [instantRate_def, transmissionSlots_plateau hm, transmissionSlots_plateau le_rfl]
private lemma scheduleRateVector_le_choose_uncond {H K L : ℕ}
    (net : MultiAPNetwork H K L) (t : ℕ) (p : ActivationPattern H) (sched : PatternSchedule net p)
    (k : Fin K) : scheduleRateVector net t p sched k ≤ (L.choose t : ℝ) := by
  by_cases hk : ∃ i : { i : Fin H // p.isActive i = true }, k ∈ sched.subset i
  · exact (scheduleRateVector_apply_of_mem hk.choose_spec).trans_le
      (instantRate_le_choose_uncond ..)
  · push Not at hk; rw [scheduleRateVector_apply_of_notMem hk]; positivity
/-! ### Section V: Network Utilities and Closed-Form DPP Virtual Arrivals -/
/-- PF box `(0, Amax]^K`. -/ def pfAdmissibleSet (K : ℕ) (Amax : ℝ) : Set (Fin K → ℝ) :=
  { a | ∀ k, a k ∈ Set.Ioc 0 Amax }
/-- Definitional unfolding of `pfAdmissibleSet`. -/ theorem pfAdmissibleSet_def (K : ℕ) (Amax : ℝ) :
    pfAdmissibleSet K Amax = { a | ∀ k, a k ∈ Set.Ioc 0 Amax } := by rfl
theorem convex_pfAdmissibleSet (K : ℕ) (Amax : ℝ) : Convex ℝ (pfAdmissibleSet K Amax) :=
  fun _ hx _ hy _ _ ha hb hab k ↦ convex_Ioc 0 Amax (hx k) (hy k) ha hb hab
/-- HF cube `[0, Amax]^K`. -/ def hfAdmissibleSet (K : ℕ) (Amax : ℝ) : Set (Fin K → ℝ) :=
  { a | ∀ k, a k ∈ Set.Icc 0 Amax }
/-- Definitional unfolding of `hfAdmissibleSet`. -/ theorem hfAdmissibleSet_def (K : ℕ) (Amax : ℝ) :
    hfAdmissibleSet K Amax = { a | ∀ k, a k ∈ Set.Icc 0 Amax } := by rfl
theorem convex_hfAdmissibleSet (K : ℕ) (Amax : ℝ) : Convex ℝ (hfAdmissibleSet K Amax) :=
  fun _ hx _ hy _ _ ha hb hab k ↦ convex_Icc 0 Amax (hx k) (hy k) ha hb hab
/-- Closed-form PF virtual arrival coordinate `min (V / Qk) Amax` (`Amax` if `Qk ≤ 0`) (19). -/
noncomputable def pfArrivalScalar (V Qk Amax : ℝ) : ℝ := if 0 < Qk then min (V / Qk) Amax else Amax
/-- Definitional unfolding of `pfArrivalScalar`. -/ theorem pfArrivalScalar_def (V Qk Amax : ℝ) :
    pfArrivalScalar V Qk Amax = if 0 < Qk then min (V / Qk) Amax else Amax := by rfl
/-- `pfArrivalScalar ∈ (0, Amax]`. -/ theorem pfArrivalScalar_mem {V Qk Amax : ℝ} (hV : 0 < V)
    (hAmax : 0 < Amax) : pfArrivalScalar V Qk Amax ∈ Set.Ioc 0 Amax := by
  rw [pfArrivalScalar_def]; split_ifs with hq
  exacts [⟨lt_min (div_pos hV hq) hAmax, min_le_right _ _⟩, ⟨hAmax, le_rfl⟩]
/-- `pfArrivalScalar * Qk ≤ V`. -/ theorem pfArrivalScalar_mul_le {V Qk Amax : ℝ} (hV : 0 ≤ V)
    (hQ : 0 ≤ Qk) : pfArrivalScalar V Qk Amax * Qk ≤ V := by
  rw [pfArrivalScalar_def]; split_ifs with hpos
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ).trans_eq (div_mul_cancel₀ V hpos.ne')
  · simp [le_antisymm (not_lt.mp hpos) hQ, hV]
theorem pfArrivalScalar_nonneg_le {V Qk Amax : ℝ} (hV : 0 ≤ V) (hAmax : 0 ≤ Amax) :
    0 ≤ pfArrivalScalar V Qk Amax ∧ pfArrivalScalar V Qk Amax ≤ Amax := by
  rw [pfArrivalScalar_def]; split_ifs with hpos
  exacts [⟨le_min (div_nonneg hV hpos.le) hAmax, min_le_right _ _⟩, ⟨hAmax, le_rfl⟩]
private lemma log_sub_le_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := (Real.log_div hx.ne' hy.ne').symm ▸
  (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by field_simp [hy.ne'])
/-- Closed-form optimality of `pfArrivalScalar` for the PF virtual-arrival problem (19). -/
theorem isMaxOn_pfArrival {K : ℕ} {V Amax : ℝ} {Q : Fin K → ℝ} (hV : 0 < V) (hAmax : 0 < Amax)
    (hQ : ∀ k, 0 ≤ Q k) : IsMaxOn (fun a : Fin K → ℝ ↦ V * pfUtility a - ∑ k, Q k * a k)
    (pfAdmissibleSet K Amax) (fun k ↦ pfArrivalScalar V (Q k) Amax) := by
  rw [isMaxOn_iff]; intro a ha
  simp only [pfUtility_def, pfAdmissibleSet_def] at ha ⊢
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun k _ ↦ ?_; rw [pfArrivalScalar_def]; split_ifs with hpos
  · set a₀ := min (V / Q k) Amax; have ha₀ : 0 < a₀ := lt_min (div_pos hV hpos) hAmax
    have hlog := mul_le_mul_of_nonneg_left (log_sub_le_div (ha k).1 ha₀) hV.le
    rcases le_or_gt (V / Q k) Amax with hmin | hmin
    · rw [show V * ((a k - a₀) / a₀) = Q k * (a k - a₀) by
        rw [show a₀ = V / Q k from min_eq_left hmin]; field_simp [hpos.ne']] at hlog; linarith
    · have h1 : a₀ = Amax := min_eq_right hmin.le; have hQlt : Q k ≤ V / a₀ := by
        rw [h1, le_div_iff₀ hAmax]; linarith [(lt_div_iff₀ hpos).mp hmin]
      have := mul_le_mul_of_nonpos_right hQlt (sub_nonpos.mpr (h1 ▸ (ha k).2))
      rw [show V * ((a k - a₀) / a₀) = (V / a₀) * (a k - a₀) by ring] at hlog; linarith
  · simp only [le_antisymm (not_lt.mp hpos) (hQ k), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (ha k).1 (ha k).2) hV.le
/-- Closed-form HF arrival (20). -/ noncomputable def hfArrivalVec (K : ℕ) (V : ℝ) (Q : Fin K → ℝ)
    (Amax : ℝ) : Fin K → ℝ := fun _ ↦ if ∑ k, Q k < V then Amax else 0
/-- Unfolds `hfArrivalVec`. -/ theorem hfArrivalVec_def (K : ℕ) (V : ℝ) (Q : Fin K → ℝ)
    (Amax : ℝ) : hfArrivalVec K V Q Amax = fun _ ↦ if ∑ k, Q k < V then Amax else 0 := by rfl
/-- `hfArrivalVec ∈ [0, Amax]^K`. -/ theorem hfArrivalVec_mem {K : ℕ} {V Amax : ℝ} {Q : Fin K → ℝ}
    (hAmax : 0 ≤ Amax) : hfArrivalVec K V Q Amax ∈ hfAdmissibleSet K Amax :=
  fun _ ↦ by rw [hfArrivalVec_def]; split_ifs <;> simp [hAmax]
/-- HF optimality (20). -/ theorem isMaxOn_hfArrival {K : ℕ} (hK : 0 < K) {V Amax : ℝ}
    {Q : Fin K → ℝ} (hQ : ∀ k, 0 ≤ Q k) :
    IsMaxOn (fun a : Fin K → ℝ ↦ V * hfUtility hK a - ∑ k, Q k * a k)
      (hfAdmissibleSet K Amax) (hfArrivalVec K V Q Amax) := by
  rw [isMaxOn_iff]; intro a ha
  simp only [hfUtility_def, hfAdmissibleSet_def] at ha ⊢
  set hne := univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  have hsum : (∑ k, Q k) * univ.inf' hne a ≤ ∑ k, Q k * a k := (Finset.sum_mul univ Q _).symm ▸
    sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (inf'_le a (mem_univ k)) (hQ k)
  rw [hfArrivalVec_def]; split_ifs with hlt
  · rw [inf'_const hne Amax, ← Finset.sum_mul]
    nlinarith [(inf'_le a (mem_univ hne.choose)).trans (ha hne.choose).2]
  · rw [inf'_const hne 0]; simp only [mul_zero, sum_const_zero, sub_zero]
    nlinarith [le_inf' hne a fun k _ ↦ (ha k).1]
/-! ### Section V: Deterministic Lyapunov DPP $O(1/V)$ Convergence -/
/-- Virtual queue backlog update (15): `max (Q k - R k) 0 + A k`. -/
def dppQueueUpdate {K : ℕ} (Q R A : Fin K → ℝ) : Fin K → ℝ := fun k ↦ max (Q k - R k) 0 + A k
/-- Unfolds `dppQueueUpdate`. -/ theorem dppQueueUpdate_def {K : ℕ} (Q R A : Fin K → ℝ) :
    dppQueueUpdate Q R A = fun k ↦ max (Q k - R k) 0 + A k := by rfl
/-- Nonnegativity of `dppQueueUpdate`. -/ theorem dppQueueUpdate_nonneg {K : ℕ} {Q R A : Fin K → ℝ}
    (hA : ∀ k, 0 ≤ A k) (k : Fin K) : 0 ≤ dppQueueUpdate Q R A k :=
  (dppQueueUpdate_def ..).symm ▸ add_nonneg (le_max_right _ _) (hA k)
/-- One-step quadratic Lyapunov drift bound. -/ theorem lyapunov_one_step_drift {K : ℕ} {Amax : ℝ}
    (Q R A : Fin K → ℝ) (hQ : ∀ k, 0 ≤ Q k) (hR₀ : ∀ k, 0 ≤ R k) (hR₁ : ∀ k, R k ≤ Amax)
    (hA₀ : ∀ k, 0 ≤ A k) (hA₁ : ∀ k, A k ≤ Amax) : (1 / 2 : ℝ) * (∑ k, dppQueueUpdate Q R A k ^ 2
      - ∑ k, Q k ^ 2) ≤ (K : ℝ) * Amax ^ 2 - ∑ k, Q k * (R k - A k) := by
  have hc k : dppQueueUpdate Q R A k ^ 2 - Q k ^ 2 ≤ 2 * Amax ^ 2 - 2 * (Q k * (R k - A k)) := by
    rw [dppQueueUpdate_def]; dsimp only; set m := max (Q k - R k) 0
    have hm_sq : m ^ 2 ≤ (Q k - R k) ^ 2 := by
      rcases le_total (Q k - R k) 0 with h | h
      · dsimp only [m]; rw [max_eq_right h, zero_pow two_ne_zero]; positivity
      · dsimp only [m]; rw [max_eq_left h]
    nlinarith [sq_nonneg (Q k - R k), hA₀ k, max_le (sub_le_self _ (hR₀ k)) (hQ k),
      sq_le_sq' (by linarith [hR₀ k, hR₁ k]) (hR₁ k),
      sq_le_sq' (by linarith [hA₀ k, hA₁ k]) (hA₁ k)]
  rw [← sum_sub_distrib]; exact (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hc k)
    (by norm_num)).trans_eq (by simp [sum_sub_distrib, nsmul_eq_mul, ← mul_sum]; ring)
/-- A deterministic Lyapunov DPP trajectory satisfying (15)-(17) at every slot `s`. -/
@[ext] structure DPPTrajectory {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (V : ℝ)
    (f : (Fin K → ℝ) → ℝ) (S_adm : Set (Fin K → ℝ)) where
  /-- Virtual queue backlog vector $\mathbf{Q}_s$. -/ Q : ℕ → Fin K → ℝ
  /-- Virtual arrival vector $\mathbf{A}_s$. -/ A : ℕ → Fin K → ℝ
  /-- Activation pattern $\mathbf{p}_s$. -/ p : ℕ → ActivationPattern H
  /-- Feasible schedule under `p s`. -/ sched : ∀ s : ℕ, PatternSchedule net (p s)
  /-- Initial queues are nonnegative. -/ Q_zero_nonneg : ∀ k, 0 ≤ Q 0 k
  /-- Virtual queue update (15). -/ Q_succ :
    ∀ s, Q (s + 1) = dppQueueUpdate (Q s) (scheduleRateVector net t (p s) (sched s)) (A s)
  /-- Virtual arrival admissibility. -/ A_mem : ∀ s, A s ∈ S_adm
  /-- Step 1 (16). -/ A_max : ∀ s, IsMaxOn (fun a ↦ V * f a - ∑ k, Q s k * a k) S_adm (A s)
  /-- Step 2 WSRM optimality (17). -/ R_max : ∀ s (p' : ActivationPattern H)
    (sched' : PatternSchedule net p'), ∑ k, scheduleRateVector net t p' sched' k * Q s k ≤
      ∑ k, scheduleRateVector net t (p s) (sched s) k * Q s k
private lemma sum_mul_le_hull {K : ℕ} {S : Set (Fin K → ℝ)} {Q rStar R : Fin K → ℝ}
    (hr : rStar ∈ convexHull ℝ S) (hmax : ∀ r ∈ S, ∑ k, r k * Q k ≤ ∑ k, R k * Q k) :
    ∑ k, Q k * rStar k ≤ ∑ k, Q k * R k := by
  simpa [mul_comm] using convexHull_min (t := { r : Fin K → ℝ | ∑ k, r k * Q k ≤ ∑ k, R k * Q k })
    hmax (fun x hx y hy a b ha hb hab ↦ by
      change ∑ k, (a • x + b • y) k * Q k ≤ _; simp only [Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])) hr
section DPPTraj
variable {H K L : ℕ} {net : MultiAPNetwork H K L} {t : ℕ} {V : ℝ} {f : (Fin K → ℝ) → ℝ}
  {S_adm : Set (Fin K → ℝ)} (traj : DPPTrajectory net t V f S_adm)
/-- Slot rate vector $\mathbf{R}_s$. -/ noncomputable def DPPTrajectory.R (s : ℕ) : Fin K → ℝ :=
  scheduleRateVector net t (traj.p s) (traj.sched s)
/-- Definitional unfolding of `DPPTrajectory.R`. -/ theorem DPPTrajectory.R_def (s : ℕ) :
    traj.R s = scheduleRateVector net t (traj.p s) (traj.sched s) := by rfl
/-- Nonnegativity of virtual queues along any `DPPTrajectory` when `S_adm ⊆ [0, Amax]^K`. -/
theorem DPPTrajectory.Q_nonneg (hS : S_adm ⊆ hfAdmissibleSet K (L.choose t : ℝ)) (s : ℕ)
    (k : Fin K) : 0 ≤ traj.Q s k := Nat.rec (traj.Q_zero_nonneg k) (fun s' _ ↦ traj.Q_succ s' ▸
  dppQueueUpdate_nonneg (fun j ↦ (hS (traj.A_mem s') j).1) k) s
/-- Cesàro arrival bound. -/ theorem dpp_arrival_cesaro_bound (hV : 0 < V) {T : ℕ} (hT : 0 < T)
    (hS_sub : S_adm ⊆ hfAdmissibleSet K (L.choose t : ℝ)) (hf : ConcaveOn ℝ S_adm f) {rStar :
    Fin K → ℝ} (hrStar_hull : rStar ∈ convexHull ℝ (Set.range (fun x : Σ p : ActivationPattern H,
    PatternSchedule net p ↦ scheduleRateVector net t x.1 x.2))) (hrStar_adm : rStar ∈ S_adm) :
    f ((1 / (T : ℝ)) • ∑ s : Fin T, traj.A s) ≥ f rStar - ((K : ℝ) * (L.choose t : ℝ) ^ 2) / V -
      (∑ k, traj.Q 0 k ^ 2) / (2 * V * (T : ℝ)) := by
  let Amax : ℝ := (L.choose t : ℝ); have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hstep (s : ℕ) : V * f rStar - V * f (traj.A s) ≤ (K : ℝ) * Amax ^ 2 +
      (1 / 2 : ℝ) * (∑ k, traj.Q s k ^ 2 - ∑ k, traj.Q (s + 1) k ^ 2) := by
    have hdrift := lyapunov_one_step_drift (traj.Q s) (traj.R s) (traj.A s) (traj.Q_nonneg hS_sub s)
      (fun _ ↦ scheduleRateVector_nonneg ..) (fun _ ↦ scheduleRateVector_le_choose_uncond ..)
      (fun k ↦ (hS_sub (traj.A_mem s) k).1) (fun k ↦ (hS_sub (traj.A_mem s) k).2)
    simp only [DPPTrajectory.R_def, ← traj.Q_succ s, mul_sub, sum_sub_distrib] at hdrift
    linarith [isMaxOn_iff.mp (traj.A_max s) rStar hrStar_adm, sum_mul_le_hull hrStar_hull
      fun r ⟨⟨p', s'⟩, h⟩ ↦ by dsimp at h; subst h; exact traj.R_max s p' s']
  have h1 := sum_le_sum (s := (univ : Finset (Fin T))) fun s _ ↦ hstep s.1
  rw [sum_sub_distrib, sum_add_distrib] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h1
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ k, traj.Q s k ^ 2 - ∑ k, traj.Q (s + 1) k ^ 2) T,
    sum_range_sub' (fun s ↦ ∑ k, traj.Q s k ^ 2) T] at h1
  have hdiv : f rStar - (1 / (T : ℝ)) * ∑ s : Fin T, f (traj.A s) ≤ ((K : ℝ) * Amax ^ 2) / V +
      (∑ k, traj.Q 0 k ^ 2) / (2 * V * (T : ℝ)) := by
    have hQT : 0 ≤ ∑ k, traj.Q T k ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    convert div_le_div_of_nonneg_right (show (T : ℝ) * V * f rStar - V * ∑ s : Fin T, f (traj.A s)
      ≤ (T : ℝ) * ((K : ℝ) * Amax ^ 2) + (1 / 2 : ℝ) * ∑ k, traj.Q 0 k ^ 2 by nlinarith)
      (by positivity : (0 : ℝ) ≤ V * (T : ℝ)) using 1 <;> field_simp [hV.ne', hTpos.ne']
  have hjensen := hf.le_map_sum (t := univ) (w := fun _ : Fin T ↦ 1 / (T : ℝ))
    (p := fun s : Fin T ↦ traj.A s.1) (fun _ _ ↦ by positivity) (by simp [hTpos.ne'])
    fun s _ ↦ traj.A_mem s; simp only [← smul_sum, ← mul_sum, smul_eq_mul] at hjensen; linarith
/-- Cesàro rate vs. arrival bound. -/ theorem dpp_rate_ge_arrival_sub_queue {T : ℕ} (hT : 0 < T)
    (k : Fin K) : ((1 / (T : ℝ)) • ∑ s : Fin T, traj.R s) k ≥
      ((1 / (T : ℝ)) • ∑ s : Fin T, traj.A s) k - (traj.Q T k - traj.Q 0 k) / (T : ℝ) := by
  have hsum : ∑ s : Fin T, (traj.A s k - traj.R s k) ≤ traj.Q T k - traj.Q 0 k := (sum_le_sum
    fun s _ ↦ by rw [traj.Q_succ s.1, dppQueueUpdate_def, DPPTrajectory.R_def]; linarith
      [le_max_left (traj.Q s.1 k - scheduleRateVector net t (traj.p s.1) (traj.sched s.1) k) 0]
    ).trans_eq ((Fin.sum_univ_eq_sum_range (fun s ↦ traj.Q (s + 1) k - traj.Q s k) T).trans
      (sum_range_sub (traj.Q · k) T))
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_pos.mpr hT).le
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sum_sub_distrib,
    div_eq_inv_mul] at *; linarith
/-- $O(\sqrt{T})$ PF queue bound. -/ theorem pf_queue_bound (hV : 0 ≤ V) (hA : ∀ s k, traj.A s k =
    pfArrivalScalar V (traj.Q s k) (L.choose t : ℝ)) (T : ℕ) (k : Fin K) :
    traj.Q T k ^ 2 ≤ traj.Q 0 k ^ 2 + (T : ℝ) * (2 * V + (L.choose t : ℝ) ^ 2) := by
  have hQnn : ∀ s, 0 ≤ traj.Q s k := Nat.rec (traj.Q_zero_nonneg k) fun s' _ ↦ traj.Q_succ s' ▸
    dppQueueUpdate_nonneg (fun j ↦ hA s' j ▸ (pfArrivalScalar_nonneg_le hV (Nat.cast_nonneg _)).1) k
  induction T with | zero => simp | succ T ih =>
    have hAb := hA T k ▸ pfArrivalScalar_nonneg_le hV (Nat.cast_nonneg _)
    have hAq : traj.A T k * traj.Q T k ≤ V := hA T k ▸ pfArrivalScalar_mul_le hV (hQnn T)
    simp only [traj.Q_succ T, dppQueueUpdate_def]
    set m := max (traj.Q T k - scheduleRateVector net t (traj.p T) (traj.sched T) k) 0
    push_cast; nlinarith [hAb.1, hAb.2, hAq, (le_max_right _ 0 : 0 ≤ m),
      (max_le (sub_le_self _ (scheduleRateVector_nonneg ..)) (hQnn T) : m ≤ traj.Q T k)]
/-- Uniform queue sum bound under hard fairness virtual arrivals. -/
theorem hf_queue_bound (hA : ∀ s, traj.A s = hfArrivalVec K V (traj.Q s) (L.choose t : ℝ))
    (T : ℕ) : ∑ k, traj.Q T k ≤ max (∑ k, traj.Q 0 k) (V + (K : ℝ) * (L.choose t : ℝ)) := by
  have hQnn : ∀ s k, 0 ≤ traj.Q s k := Nat.rec traj.Q_zero_nonneg fun s' _ k ↦ traj.Q_succ s' ▸
    dppQueueUpdate_nonneg (fun j ↦ hA s' ▸ (hfArrivalVec_mem (Nat.cast_nonneg _) j).1) k
  induction T with | zero => exact le_max_left _ _ | succ T ih =>
    have hsum_le : ∑ k, traj.Q (T + 1) k ≤ (∑ k, traj.Q T k) + ∑ k, traj.A T k := by
      simp only [traj.Q_succ T, dppQueueUpdate_def, ← sum_add_distrib]; exact sum_le_sum fun k _ ↦
        add_le_add (max_le (sub_le_self _ (scheduleRateVector_nonneg ..)) (hQnn T k)) le_rfl
    rw [hA T, hfArrivalVec_def] at hsum_le; split_ifs at hsum_le with hlt
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      linarith [le_max_right (∑ k, traj.Q 0 k) (V + (K : ℝ) * (L.choose t : ℝ))]
    · simp only [sum_const_zero, add_zero] at hsum_le; exact hsum_le.trans ih
end DPPTraj
/-- Existence of a valid `(p, sched)` pair when some user lies within `rTrans` of some AP. -/
theorem nonempty_patternSchedule_sigma {H K L : ℕ} (net : MultiAPNetwork H K L)
    (hreach : ∃ (i : Fin H) (k : Fin K), dist (net.apPos i) (net.userPos k) ≤ net.rTrans) :
    Nonempty (Σ p : ActivationPattern H, PatternSchedule net p) := by
  obtain ⟨i₀, k₀, hdist⟩ := hreach
  let p₀ : ActivationPattern H := ⟨fun i ↦ decide (i = i₀), ⟨i₀, by simp⟩⟩
  refine ⟨⟨p₀, ⟨fun _ ↦ {k₀}, fun i ↦ (net.isFeasibleSubset_iff ..).mpr ⟨singleton_nonempty k₀,
    fun k hk ↦ (mem_singleton.mp hk ▸ (net.mem_servableUsers_iff ..).mpr ((net.canServe_iff ..).mpr
      ⟨i.2, (of_decide_eq_true i.2) ▸ hdist, fun i' hne hi' ↦ absurd ((of_decide_eq_true hi').trans
        (of_decide_eq_true i.2).symm) hne⟩)), by simp [Set.InjOn]⟩⟩⟩⟩
private noncomputable def mkDPPTrajectory {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (V : ℝ)
    (f : (Fin K → ℝ) → ℝ) (S_adm : Set (Fin K → ℝ)) (A_rule : (Fin K → ℝ) → Fin K → ℝ)
    (hA_mem : ∀ q, (∀ k, 0 ≤ q k) → A_rule q ∈ S_adm) (hA_max : ∀ q, (∀ k, 0 ≤ q k) →
      IsMaxOn (fun a ↦ V * f a - ∑ k, q k * a k) S_adm (A_rule q)) (hA_nn : ∀ q k, (∀ j, 0 ≤ q j) →
      0 ≤ A_rule q k) (hreach : ∃ (i : Fin H) (k : Fin K), dist (net.apPos i) (net.userPos k) ≤
      net.rTrans) (Q₀ : Fin K → ℝ) (hQ₀ : ∀ k, 0 ≤ Q₀ k) : DPPTrajectory net t V f S_adm :=
  let hne := univ_nonempty_iff.mpr (nonempty_patternSchedule_sigma net hreach)
  let obj q (x : Σ p, PatternSchedule net p) := ∑ k, scheduleRateVector net t x.1 x.2 k * q k
  let pick q := Classical.choose (univ.exists_max_image (obj q) hne)
  let state : ℕ → Fin K → ℝ := Nat.rec Q₀ fun _ q ↦
    dppQueueUpdate q (scheduleRateVector net t (pick q).1 (pick q).2) (A_rule q)
  have hnn : ∀ s k, 0 ≤ state s k :=
    Nat.rec hQ₀ fun _ ih k ↦ dppQueueUpdate_nonneg (fun j ↦ hA_nn _ j ih) k
  ⟨state, fun s ↦ A_rule (state s), fun s ↦ (pick (state s)).1, fun s ↦ (pick (state s)).2, hQ₀,
    fun _ ↦ rfl, fun s ↦ hA_mem _ (hnn s), fun s ↦ hA_max _ (hnn s), fun s p' s' ↦
      (Classical.choose_spec (univ.exists_max_image (obj (state s)) hne)).2 ⟨p', s'⟩ (mem_univ _)⟩
/-- PF DPP trajectory. -/ noncomputable def pfDPPTrajectory {H K L : ℕ} (net : MultiAPNetwork H K L)
    (t : ℕ) (V : ℝ) (hV : 0 < V) (ht : t ≤ L) (hreach : ∃ (i : Fin H) (k : Fin K),
      dist (net.apPos i) (net.userPos k) ≤ net.rTrans) (Q₀ : Fin K → ℝ) (hQ₀ : ∀ k, 0 ≤ Q₀ k) :
    DPPTrajectory net t V pfUtility (pfAdmissibleSet K (L.choose t : ℝ)) :=
  mkDPPTrajectory net t V pfUtility _ (fun q k ↦ pfArrivalScalar V (q k) (L.choose t : ℝ))
    (fun _ _ _ ↦ pfArrivalScalar_mem hV (Nat.cast_pos.mpr (Nat.choose_pos ht)))
    (fun _ hq ↦ isMaxOn_pfArrival hV (Nat.cast_pos.mpr (Nat.choose_pos ht)) hq)
    (fun _ _ _ ↦ (pfArrivalScalar_nonneg_le hV.le (Nat.cast_nonneg _)).1) hreach Q₀ hQ₀
/-- Virtual arrival formula satisfied by `pfDPPTrajectory`. -/
theorem pfDPPTrajectory_A {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (V : ℝ) (hV : 0 < V)
    (ht : t ≤ L) (hreach : ∃ (i : Fin H) (k : Fin K), dist (net.apPos i) (net.userPos k) ≤
      net.rTrans) (Q₀ : Fin K → ℝ) (hQ₀ : ∀ k, 0 ≤ Q₀ k) (s : ℕ) (k : Fin K) :
    (pfDPPTrajectory net t V hV ht hreach Q₀ hQ₀).A s k =
      pfArrivalScalar V ((pfDPPTrajectory net t V hV ht hreach Q₀ hQ₀).Q s k) (L.choose t : ℝ) := by
  rfl
/-- HF DPP trajectory. -/ noncomputable def hfDPPTrajectory {H K L : ℕ} (net : MultiAPNetwork H K L)
    (t : ℕ) (hK : 0 < K) (V : ℝ) (hreach : ∃ (i : Fin H) (k : Fin K), dist (net.apPos i)
      (net.userPos k) ≤ net.rTrans) (Q₀ : Fin K → ℝ) (hQ₀ : ∀ k, 0 ≤ Q₀ k) :
    DPPTrajectory net t V (hfUtility hK) (hfAdmissibleSet K (L.choose t : ℝ)) :=
  mkDPPTrajectory net t V (hfUtility hK) _ (fun q ↦ hfArrivalVec K V q (L.choose t : ℝ))
    (fun _ _ ↦ hfArrivalVec_mem (Nat.cast_nonneg _)) (fun _ hq ↦ isMaxOn_hfArrival hK hq)
    (fun _ j _ ↦ (hfArrivalVec_mem (Nat.cast_nonneg _) j).1) hreach Q₀ hQ₀
/-- Virtual arrival formula satisfied by `hfDPPTrajectory`. -/
theorem hfDPPTrajectory_A {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (hK : 0 < K) (V : ℝ)
    (hreach : ∃ (i : Fin H) (k : Fin K), dist (net.apPos i) (net.userPos k) ≤ net.rTrans)
    (Q₀ : Fin K → ℝ) (hQ₀ : ∀ k, 0 ≤ Q₀ k) (s : ℕ) :
    (hfDPPTrajectory net t hK V hreach Q₀ hQ₀).A s =
      hfArrivalVec K V ((hfDPPTrajectory net t hK V hreach Q₀ hQ₀).Q s) (L.choose t : ℝ) := by
  rfl
/-- Asymptotic PF DPP $O(1/V)$ bound. -/ theorem dpp_pf_asymptotic_bound {H K L : ℕ}
    {net : MultiAPNetwork H K L} {t : ℕ} {V ε : ℝ} (traj : DPPTrajectory net t V pfUtility
      (pfAdmissibleSet K (L.choose t : ℝ))) (hV : 0 < V) (hε : 0 < ε) (hA : ∀ s k, traj.A s k =
      pfArrivalScalar V (traj.Q s k) (L.choose t : ℝ)) {rStar : Fin K → ℝ} (hrStar_hull : rStar ∈
      convexHull ℝ (Set.range (fun x : Σ p : ActivationPattern H, PatternSchedule net p ↦
      scheduleRateVector net t x.1 x.2))) (hrStar_adm : rStar ∈ pfAdmissibleSet K
      (L.choose t : ℝ)) : ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀, (∀ k, 0 < ((1 / (T : ℝ)) •
        ∑ s : Fin T, traj.R s) k) ∧ pfUtility ((1 / (T : ℝ)) • ∑ s : Fin T, traj.R s) ≥
      pfUtility rStar - ((K : ℝ) * (L.choose t : ℝ) ^ 2) / V - ε := by
  let Amax : ℝ := (L.choose t : ℝ); by_cases hK0 : K = 0
  · subst hK0; exact ⟨1, Nat.one_pos, fun _ _ ↦ ⟨(Fin.elim0 ·), by simp [pfUtility_def]; linarith⟩⟩
  set M_Q := ∑ k, traj.Q 0 k ^ 2; set B_Q := M_Q / (2 * V); set c := Real.exp (pfUtility rStar -
    ((K : ℝ) * Amax ^ 2) / V - B_Q - ((K - 1 : ℕ) : ℝ) * Real.log Amax)
  have hc : 0 < c := Real.exp_pos _; set δ := min (c / 2) (ε * c / (4 * (K : ℝ)))
  have hδ : 0 < δ := lt_min (half_pos hc) (div_pos (mul_pos hε hc) (by positivity))
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max ((M_Q + (2 * V + Amax ^ 2)) / δ ^ 2) (B_Q / (ε / 2)))
  refine ⟨max 1 T₀, by omega, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := (by omega); have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT_pos
  have hT_lt := hT₀.trans_le (Nat.cast_le.mpr (by omega : T₀ ≤ T))
  have hQ k : traj.Q T k / (T : ℝ) ≤ δ := (le_abs_self _).trans ((sq_le_sq.mp (by
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith [pf_queue_bound traj hV.le hA T k,
      single_le_sum (fun j _ ↦ sq_nonneg (traj.Q 0 j)) (mem_univ k), le_mul_of_one_le_left
        (by positivity : 0 ≤ M_Q) hT1, (div_lt_iff₀ (sq_pos_of_pos hδ)).mp
        ((le_max_left _ _).trans_lt hT_lt)])).trans_eq (abs_of_pos hδ))
  have hces := dpp_arrival_cesaro_bound traj hV hT_pos (fun _ h k ↦ ⟨(h k).1.le, (h k).2⟩)
    ⟨convex_pfAdmissibleSet K Amax, fun _ hx _ hy _ _ ha hb hab ↦
      (concaveOn_pfUtility K).2 (fun k ↦ (hx k).1) (fun k ↦ (hy k).1) ha hb hab⟩
    hrStar_hull hrStar_adm
  let avg (x : ℕ → Fin K → ℝ) := (1 / (T : ℝ)) • ∑ s : Fin T, x s
  have hAmem : avg traj.A ∈ pfAdmissibleSet K Amax := by
    simpa [avg, smul_sum] using (convex_pfAdmissibleSet K Amax).sum_mem (t := univ) (w := fun _ :
      Fin T ↦ 1 / (T : ℝ)) (z := traj.A ∘ Fin.val) (fun _ _ ↦ by positivity)
      (by simp [show (T : ℝ) ≠ 0 by positivity]) fun s _ ↦ traj.A_mem s
  have hAlb k₀ : c ≤ avg traj.A k₀ := (Real.exp_le_exp.mpr (by
    have h1 : ∑ k ∈ univ.erase k₀, Real.log (avg traj.A k) ≤
        ((K - 1 : ℕ) : ℝ) * Real.log Amax := (sum_le_sum fun k _ ↦ Real.log_le_log (hAmem k).1
      (hAmem k).2).trans_eq (by simp [card_erase_of_mem (mem_univ k₀), nsmul_eq_mul])
    linarith [pfUtility_def (avg traj.A), add_sum_erase univ (fun k ↦ Real.log (avg traj.A k))
      (mem_univ k₀), (div_div M_Q (2 * V) (T : ℝ)).symm.trans_le
        (div_le_self (by positivity) hT1)])).trans_eq (Real.exp_log (hAmem k₀).1)
  have hgap k : avg traj.A k - avg traj.R k ≤ δ := by
    linarith [dpp_rate_ge_arrival_sub_queue traj hT_pos k, hQ k, div_le_div_of_nonneg_right
      (sub_le_self (traj.Q T k) (traj.Q_zero_nonneg k)) (Nat.cast_nonneg T)]
  have hRlb k : c / 2 ≤ avg traj.R k := by
    linarith [hAlb k, hgap k, min_le_left (c / 2) (ε * c / (4 * (K : ℝ)))]
  have hRpos k : 0 < avg traj.R k := lt_of_lt_of_le (half_pos hc) (hRlb k); refine ⟨hRpos, ?_⟩
  have hsum : pfUtility (avg traj.A) - pfUtility (avg traj.R) ≤ ε / 2 := by
    rw [pfUtility_def, pfUtility_def, ← sum_sub_distrib]
    refine (sum_le_sum (g := fun _ ↦ ε / (2 * (K : ℝ))) fun k _ ↦ (log_sub_le_div (hAmem k).1
      (hRpos k)).trans ((div_le_div_of_nonneg_right (hgap k) (hRpos k).le).trans
      ((div_le_div_of_nonneg_left hδ.le (half_pos hc) (hRlb k)).trans
      ((div_le_div_of_nonneg_right (min_le_right (c / 2) _) (by positivity)).trans_eq
      (by field_simp [hc.ne']; ring))))).trans_eq (by
        simp [nsmul_eq_mul, mul_comm (2 : ℝ) K]; field_simp [Nat.cast_ne_zero.mpr hK0])
  have hBQs : M_Q / (2 * V * (T : ℝ)) ≤ ε / 2 := (div_div M_Q (2 * V) (T : ℝ)).symm.trans_le
    ((div_le_iff₀ (by positivity : (0 : ℝ) < T)).mpr (by
      linarith [(div_lt_iff₀ (half_pos hε)).mp ((le_max_right _ _).trans_lt hT_lt)])); linarith
/-- Asymptotic HF DPP $O(1/V)$ bound. -/ theorem dpp_hf_asymptotic_bound {H K L : ℕ}
    {net : MultiAPNetwork H K L} {t : ℕ} (hK : 0 < K) {V ε : ℝ} (traj : DPPTrajectory net t V
      (hfUtility hK) (hfAdmissibleSet K (L.choose t : ℝ))) (hV : 0 < V) (hε : 0 < ε)
    (hA : ∀ s, traj.A s = hfArrivalVec K V (traj.Q s) (L.choose t : ℝ)) {rStar : Fin K → ℝ}
    (hrStar_hull : rStar ∈ convexHull ℝ (Set.range (fun x : Σ p : ActivationPattern H,
      PatternSchedule net p ↦ scheduleRateVector net t x.1 x.2))) : ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      hfUtility hK ((1 / (T : ℝ)) • ∑ s : Fin T, traj.R s) ≥
        hfUtility hK rStar - ((K : ℝ) * (L.choose t : ℝ) ^ 2) / V - ε := by
  let Amax : ℝ := (L.choose t : ℝ)
  have hrStar_adm : rStar ∈ hfAdmissibleSet K Amax := convexHull_min (by
    rintro _ ⟨_, rfl⟩ k
    exact ⟨scheduleRateVector_nonneg .., scheduleRateVector_le_choose_uncond ..⟩)
    (convex_hfAdmissibleSet K Amax) hrStar_hull; set B := max (∑ k, traj.Q 0 k) (V + (K : ℝ) * Amax)
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (((∑ k, traj.Q 0 k ^ 2) / (2 * V) + B) / ε)
  refine ⟨max 1 T₁, by omega, fun T hT ↦ ?_⟩; have hT_pos : 0 < T := (by omega)
  let avg (x : ℕ → Fin K → ℝ) := (1 / (T : ℝ)) • ∑ s : Fin T, x s
  have hces := dpp_arrival_cesaro_bound traj hV hT_pos le_rfl
    ⟨convex_hfAdmissibleSet K Amax, fun _ _ _ _ _ _ ha hb hab ↦
      (concaveOn_hfUtility hK).2 trivial trivial ha hb hab⟩ hrStar_hull hrStar_adm
  have hinf : hfUtility hK (avg traj.A) - B / (T : ℝ) ≤ hfUtility hK (avg traj.R) := by
    rw [hfUtility_def, hfUtility_def]; refine le_inf' _ _ fun k _ ↦ ?_
    linarith [dpp_rate_ge_arrival_sub_queue traj hT_pos k, inf'_le (avg traj.A) (mem_univ k),
      div_le_div_of_nonneg_right (by linarith [traj.Q_zero_nonneg k, (single_le_sum
        (fun j _ ↦ traj.Q_nonneg le_rfl T j) (mem_univ k)).trans (hf_queue_bound traj hA T)] :
        traj.Q T k - traj.Q 0 k ≤ B) (Nat.cast_nonneg T)]
  linarith [show (∑ k, traj.Q 0 k ^ 2) / (2 * V * (T : ℝ)) + B / (T : ℝ) ≤ ε from by
    rw [← div_div, ← add_div, div_le_iff₀ (by positivity : (0 : ℝ) < T)]
    linarith [(div_lt_iff₀ hε).mp (hT₁.trans_le (Nat.cast_le.mpr (by omega : T₁ ≤ T)))]]
/-! ### Section V-A: Reduced-Complexity Dynamic WSRM Solution -/
private lemma csSup_set_eq_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    sSup { w : ℝ | ∃ a ∈ s, w = f a } = s.sup' hs f :=
  let ⟨a₀, ha₀, heq⟩ := exists_mem_eq_sup' hs f
  IsGreatest.csSup_eq ⟨⟨a₀, ha₀, heq⟩, fun _ ⟨_, ha, hw⟩ ↦ hw ▸ le_sup' f ha⟩
private lemma sSup_pred_eq_sup' {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (hs : (univ.filter P).Nonempty) (f : α → ℝ) :
    sSup { w : ℝ | ∃ a : α, P a ∧ w = f a } = (univ.filter P).sup' hs f :=
  (congrArg sSup (Set.ext fun _ ↦ by simp)).trans (csSup_set_eq_sup' _ hs f)
private lemma sSup_univ_eq_sup' {α : Type*} [Fintype α] (hne : Nonempty α) (f : α → ℝ) :
    sSup { w : ℝ | ∃ a : α, w = f a } = univ.sup' (univ_nonempty_iff.mpr hne) f :=
  (congrArg sSup (Set.ext fun _ ↦ by simp)).trans (csSup_set_eq_sup' _ _ f)
private def repRel {K : ℕ} (Q : Fin K → ℝ) (u v : Fin K) := Q v < Q u ∨ Q v = Q u ∧ u ≤ v
private local instance instIsTransRepRel {K : ℕ} (Q : Fin K → ℝ) : IsTrans (Fin K) (repRel Q) :=
  ⟨fun _ _ _ h1 h2 ↦ by rcases h1 with h | ⟨h, a⟩ <;> rcases h2 with h' | ⟨h', b⟩ <;>
    first | exact .inl (by linarith) | exact .inr ⟨h'.trans h, a.trans b⟩⟩
private local instance instAntisymmRepRel {K : ℕ} (Q : Fin K → ℝ) : Std.Antisymm (repRel Q) :=
  ⟨fun _ _ h1 h2 ↦ by rcases h1 with _ | ⟨_, a⟩ <;> rcases h2 with _ | ⟨_, b⟩ <;>
    first | linarith | exact le_antisymm a b⟩
private local instance instTotalRepRel {K : ℕ} (Q : Fin K → ℝ) : Std.Total (repRel Q) := ⟨fun a b ↦
  (lt_trichotomy (Q b) (Q a)).elim (.inl ∘ .inl) fun h ↦ h.elim (fun h ↦ (le_total a b).elim
    (fun ha ↦ .inl (.inr ⟨h, ha⟩)) (fun hb ↦ .inr (.inr ⟨h.symm, hb⟩))) (.inr ∘ .inl)⟩
private noncomputable local instance instDecidableRelRepRel {K : ℕ} (Q : Fin K → ℝ) :
    DecidableRel (repRel Q) := Classical.decRel _
private lemma prefix_sum_ge {K : ℕ} (Q : Fin K → ℝ) (L_C : List (Fin K)) (hnodup : L_C.Nodup)
    (hpw : L_C.Pairwise (fun u v ↦ Q v ≤ Q u)) {V' : Finset (Fin K)} (hsub : V' ⊆ L_C.toFinset)
    (hg : V'.card ≤ L_C.length) : ∑ k ∈ V', Q k ≤ ∑ k ∈ (L_C.take V'.card).toFinset, Q k := by
  set P := (L_C.take V'.card).toFinset; have hPcard : P.card = V'.card :=
    (List.toFinset_card_of_nodup hnodup.take).trans (List.length_take_of_le hg)
  by_cases hne : (V' \ P).Nonempty
  · obtain ⟨v₀, hv₀, hv₀_max⟩ := exists_max_image (V' \ P) Q hne
    have hsc : (P \ V').card = (V' \ P).card := by
      have h1 := card_sdiff_add_card_inter P V'; have h2 := card_sdiff_add_card_inter V' P
      rw [inter_comm] at h2; omega
    have hsl : ∑ v ∈ V' \ P, Q v ≤ ∑ u ∈ P \ V', Q u := (sum_le_card_nsmul _ _ _ hv₀_max).trans
      (hsc ▸ card_nsmul_le_sum _ _ _ fun u hu ↦ by
        have hvL := List.mem_toFinset.mp (hsub (mem_sdiff.mp hv₀).1)
        rw [← List.take_append_drop V'.card L_C] at hvL hpw
        exact (List.pairwise_append.mp hpw).2.2 u (List.mem_toFinset.mp (mem_sdiff.mp hu).1) v₀
          ((List.mem_append.mp hvL).resolve_left fun h ↦
            (mem_sdiff.mp hv₀).2 (List.mem_toFinset.mpr h)))
    have hVs := sum_sdiff (@inter_subset_left _ _ V' P) (f := Q)
    have hPs := sum_sdiff (@inter_subset_left _ _ P V') (f := Q)
    simp only [sdiff_inter_self_left] at hVs hPs; rw [inter_comm] at hPs; linarith
  · rw [eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
      (not_nonempty_iff_eq_empty.mp hne)) hPcard.le]
section RepSetSec
variable {H K L : ℕ} (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) (Q : Fin K → ℝ)
/-- Selects a user `k ∈ servableUsersByProfile p i l` maximizing the queue weight `Q k`. -/
noncomputable def bestUserInProfile (l : Fin L) (hl : (net.servableUsersByProfile p i l).Nonempty) :
    Fin K := Classical.choose (exists_max_image (net.servableUsersByProfile p i l) Q hl)
theorem bestUserInProfile_mem (l : Fin L) (hl : (net.servableUsersByProfile p i l).Nonempty) :
    bestUserInProfile net p i Q l hl ∈ net.servableUsersByProfile p i l :=
  (Classical.choose_spec (exists_max_image (net.servableUsersByProfile p i l) Q hl)).1
/-- `Q`-max in profile. -/ theorem bestUserInProfile_max (l : Fin L)
    (hl : (net.servableUsersByProfile p i l).Nonempty) {k : Fin K}
    (hk : k ∈ net.servableUsersByProfile p i l) : Q k ≤ Q (bestUserInProfile net p i Q l hl) :=
  (Classical.choose_spec (exists_max_image (net.servableUsersByProfile p i l) Q hl)).2 k hk
/-- Profile of `bestUserInProfile`. -/ @[simp] theorem bestUserInProfile_cacheAssign (l : Fin L)
    (hl : (net.servableUsersByProfile p i l).Nonempty) :
    net.cacheAssign (bestUserInProfile net p i Q l hl) = l :=
  ((net.mem_servableUsersByProfile_iff p i l _).mp (bestUserInProfile_mem net p i Q l hl)).2
/-- Representatives `repSet`. -/ noncomputable def repSet : Finset (Fin K) := univ.biUnion fun l ↦
  if hl : (net.servableUsersByProfile p i l).Nonempty then {bestUserInProfile net p i Q l hl} else ∅
theorem mem_repSet_iff (k : Fin K) : k ∈ repSet net p i Q ↔ ∃ (l : Fin L)
    (hl : (net.servableUsersByProfile p i l).Nonempty), bestUserInProfile net p i Q l hl = k := by
  unfold repSet; simp only [mem_biUnion, mem_univ, true_and]
  refine ⟨fun ⟨l, hl⟩ ↦ ?_,
    fun ⟨l, hl, h⟩ ↦ ⟨l, by rw [dite_eq_left hl]; exact mem_singleton.mpr h.symm⟩⟩
  split_ifs at hl with hne
  exacts [⟨l, hne, (mem_singleton.mp hl).symm⟩, False.elim (notMem_empty k hl)]
theorem repSet_subset_servableUsers : repSet net p i Q ⊆ net.servableUsers p i := fun k hk ↦ by
  obtain ⟨l, hl, rfl⟩ := (mem_repSet_iff net p i Q k).mp hk
  exact ((net.mem_servableUsersByProfile_iff p i l _).mp (bestUserInProfile_mem net p i Q l hl)).1
theorem repSet_injOn : Set.InjOn net.cacheAssign (repSet net p i Q : Set (Fin K)) := by
  intro k₁ hk₁ k₂ hk₂ heq; obtain ⟨l₁, _, rfl⟩ := (mem_repSet_iff net p i Q k₁).mp hk₁
  obtain ⟨l₂, _, rfl⟩ := (mem_repSet_iff net p i Q k₂).mp hk₂
  simp only [bestUserInProfile_cacheAssign] at heq; subst heq; rfl
/-- Exact cardinality $|\mathcal{C}_i| = L - \mathsf{l}(i)$. -/
theorem repSet_card : (repSet net p i Q).card = L - net.emptyProfileCount p i := by
  let f l := if hl : (net.servableUsersByProfile p i l).Nonempty then
    ({bestUserInProfile net p i Q l hl} : Finset (Fin K)) else ∅
  rw [show repSet net p i Q = univ.biUnion f from rfl, card_biUnion fun l₁ _ l₂ _ hne ↦
    disjoint_left.mpr fun k h₁ h₂ ↦ by
      dsimp only [f] at h₁ h₂; split_ifs at h₁ h₂ <;>
        simp only [mem_singleton, notMem_empty] at h₁ h₂
      exact hne (by simpa [h₁, h₂] using congrArg net.cacheAssign (h₁.symm.trans h₂)),
    ← net.card_nonemptyProfiles_eq, card_filter]
  exact sum_congr rfl fun l _ ↦ by dsimp only [f]; split_ifs <;> simp
theorem repSet_nonempty_iff : (repSet net p i Q).Nonempty ↔ (net.servableUsers p i).Nonempty :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, repSet_subset_servableUsers net p i Q hk⟩, fun ⟨k, hk⟩ ↦ ⟨_,
    (mem_repSet_iff net p i Q _).mpr ⟨net.cacheAssign k,
      ⟨k, (net.mem_servableUsersByProfile_iff ..).mpr ⟨hk, rfl⟩⟩, rfl⟩⟩⟩
/-- Feasibility of `repSet`. -/ theorem repSet_feasible (hne : (net.servableUsers p i).Nonempty) :
    net.IsFeasibleSubset p i (repSet net p i Q) := (net.isFeasibleSubset_iff ..).mpr
  ⟨(repSet_nonempty_iff net p i Q).mpr hne, repSet_subset_servableUsers .., repSet_injOn ..⟩
/-- `Q`-sorted `repSet` list. -/ noncomputable def sortedRepList : List (Fin K) :=
  (repSet net p i Q).sort (repRel Q)
/-- Prefix $\mathcal{V}_{i,g}$. -/ noncomputable def prefixSubset (t g : ℕ) : Finset (Fin K) :=
  if g < min (L - net.emptyProfileCount p i) (L - t) then
    ((sortedRepList net p i Q).take g).toFinset else repSet net p i Q
/-- Unfolds `prefixSubset`. -/ theorem prefixSubset_def (t g : ℕ) : prefixSubset net p i Q t g =
    if g < min (L - net.emptyProfileCount p i) (L - t) then
      ((sortedRepList net p i Q).take g).toFinset else repSet net p i Q := by rfl
/-- Every candidate `prefixSubset` for `1 ≤ g ≤ min (L - l(i)) (L - t)` is feasible. -/
theorem prefixSubset_feasible (t g : ℕ) (hne : (net.servableUsers p i).Nonempty) (hg₁ : 1 ≤ g)
    (hg₂ : g ≤ min (L - net.emptyProfileCount p i) (L - t)) :
    net.IsFeasibleSubset p i (prefixSubset net p i Q t g) := by
  rw [prefixSubset_def]; split_ifs with hlt
  · unfold sortedRepList; set L_C := (repSet net p i Q).sort (repRel Q)
    have hlen : g ≤ L_C.length :=
      (hg₂.trans (min_le_left _ _)).trans_eq ((length_sort ..).trans (repSet_card ..)).symm
    have hsub : (L_C.take g).toFinset ⊆ repSet net p i Q := fun k hk ↦
      (sort_toFinset (repSet net p i Q) (repRel Q)) ▸
        List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hk))
    exact (net.isFeasibleSubset_iff ..).mpr ⟨card_pos.mp (by rw [(List.toFinset_card_of_nodup
      (sort_nodup _ _).take).trans (List.length_take_of_le hlen)]; omega),
      hsub.trans (repSet_subset_servableUsers ..),
      (repSet_injOn net p i Q).mono (coe_subset.mpr hsub)⟩
  · exact repSet_feasible net p i Q hne
end RepSetSec
section SortedPriv
variable {H K L : ℕ} {net : MultiAPNetwork H K L} {p : Fin H → Bool} {i : Fin H}
private lemma z_pos {t : ℕ} (ht : t < L) (hne : (net.servableUsers p i).Nonempty) :
    1 ≤ min (L - net.emptyProfileCount p i) (L - t) :=
  le_min (repSet_card net p i 0 ▸ card_pos.mpr ((repSet_nonempty_iff net p i 0).mpr hne)) (by omega)
private lemma singleton_feasible {k : Fin K} (hk : k ∈ net.servableUsers p i) :
    net.IsFeasibleSubset p i {k} := (net.isFeasibleSubset_iff ..).mpr
  ⟨singleton_nonempty k, singleton_subset_iff.mpr hk, by simp [Set.InjOn]⟩
private noncomputable def pWSR (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H)
    (Q : Fin K → ℝ) (t g : ℕ) : ℝ :=
  ∑ k ∈ prefixSubset net p i Q t g, Q k * instantRate L t (prefixSubset net p i Q t g).card
private lemma wsr_le_prefix {Q : Fin K → ℝ} {t : ℕ} (ht : t < L)
    (hne : (net.servableUsers p i).Nonempty) (hQ : ∀ k, 0 ≤ Q k) {V : Finset (Fin K)}
    (hV : net.IsFeasibleSubset p i V) : ∃ g ∈ Finset.Icc 1
      (min (L - net.emptyProfileCount p i) (L - t)),
      ∑ k ∈ V, Q k * instantRate L t V.card ≤ pWSR net p i Q t g := by
  have hVf := (net.isFeasibleSubset_iff ..).mp hV; let f (k : { k : Fin K // k ∈ V }) :=
    bestUserInProfile net p i Q (net.cacheAssign k.1) ⟨k.1, (net.mem_servableUsersByProfile_iff
      ..).mpr ⟨hVf.2.1 k.2, rfl⟩⟩; let V' := V.attach.image f
  have hfinj : Set.InjOn f (V.attach : Set _) := fun ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq ↦ Subtype.ext
    (hVf.2.2 hk₁ hk₂ ((bestUserInProfile_cacheAssign ..).symm.trans
      ((congrArg net.cacheAssign heq).trans (bestUserInProfile_cacheAssign ..))))
  have hV'card : V'.card = V.card := (card_image_of_injOn hfinj).trans card_attach
  have hV'sub : V' ⊆ repSet net p i Q := fun c hc ↦ let ⟨⟨k, _⟩, _, h⟩ := mem_image.mp hc
    h ▸ (mem_repSet_iff net p i Q _).mpr ⟨net.cacheAssign k, _, rfl⟩
  have hV'_ge : ∑ k ∈ V, Q k ≤ ∑ c ∈ V', Q c := (sum_attach V Q).symm.trans_le
    ((sum_le_sum fun ⟨k, hk⟩ _ ↦ bestUserInProfile_max net p i Q _ _
      ((net.mem_servableUsersByProfile_iff ..).mpr ⟨hVf.2.1 hk, rfl⟩)).trans_eq
      (sum_image hfinj).symm); by_cases hlt : V.card < min (L - net.emptyProfileCount p i) (L - t)
  · refine ⟨V.card, mem_Icc.mpr ⟨card_pos.mpr hVf.1, hlt.le⟩, ?_⟩
    let L_C := (repSet net p i Q).sort (repRel Q)
    have hPeq : prefixSubset net p i Q t V.card = (L_C.take V.card).toFinset := by
      rw [prefixSubset_def, ite_eq_left hlt]; rfl
    have hlen := (length_sort (s := repSet net p i Q) (repRel Q)).trans (repSet_card net p i Q)
    have hsumP := prefix_sum_ge Q L_C (sort_nodup _ _) ((pairwise_sort _ _).imp fun huv ↦ by
      rcases huv with h | ⟨h, _⟩ <;> linarith) (hV'sub.trans_eq (sort_toFinset _ _).symm)
      (hV'card.symm ▸ hlen.symm ▸ hV.card_le)
    have hPcard : (prefixSubset net p i Q t V.card).card = V.card := hPeq ▸
      (List.toFinset_card_of_nodup (sort_nodup _ _).take).trans
        (List.length_take_of_le (hlen.symm ▸ hV.card_le))
    rw [hV'card, ← hPeq] at hsumP; unfold pWSR; simp only [← Finset.sum_mul]; rw [hPcard]
    exact mul_le_mul_of_nonneg_right (hV'_ge.trans hsumP) (instantRate_nonneg L t V.card)
  · set z := min (L - net.emptyProfileCount p i) (L - t)
    refine ⟨z, mem_Icc.mpr ⟨z_pos ht hne, le_rfl⟩, ?_⟩
    have hPeq : prefixSubset net p i Q t z = repSet net p i Q := by
      rw [prefixSubset_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl z)]
    have hrate : instantRate L t V.card = instantRate L t (prefixSubset net p i Q t z).card := by
      rw [hPeq, repSet_card]; by_cases hz : z = L - net.emptyProfileCount p i
      · rw [le_antisymm hV.card_le (hz ▸ not_lt.mp hlt)]
      · have hz_t : z = L - t := (min_cases _ _).elim (fun h ↦ absurd h.1 hz) (·.1)
        rw [instantRate_plateau (by omega : L - t ≤ V.card),
          instantRate_plateau (by omega : L - t ≤ L - net.emptyProfileCount p i)]
    unfold pWSR; simp only [← Finset.sum_mul, ← hrate]
    exact mul_le_mul_of_nonneg_right (hV'_ge.trans (hPeq ▸ sum_le_sum_of_subset_of_nonneg
      hV'sub fun c _ _ ↦ hQ c)) (instantRate_nonneg L t V.card)
end SortedPriv
section WSRM
variable {H K L : ℕ} (net : MultiAPNetwork H K L)
/-- Per-AP WSRM equivalence (Section V-A). -/ theorem wsrm_per_ap_exact (p : Fin H → Bool)
    (i : Fin H) (Q : Fin K → ℝ) (t : ℕ) (ht : t < L) (hne : (net.servableUsers p i).Nonempty)
    (hQ : ∀ k, 0 ≤ Q k) : sSup { w : ℝ | ∃ V : Finset (Fin K), net.IsFeasibleSubset p i V ∧
      w = ∑ k ∈ V, Q k * instantRate L t V.card } = sSup { w : ℝ | ∃ g ∈ Finset.Icc 1
        (min (L - net.emptyProfileCount p i) (L - t)), w = ∑ k ∈ prefixSubset net p i Q t g,
          Q k * instantRate L t (prefixSubset net p i Q t g).card } := by
  classical
  have hsV : (univ.filter fun V : Finset (Fin K) ↦ net.IsFeasibleSubset p i V).Nonempty :=
    ⟨{hne.choose}, mem_filter.mpr ⟨mem_univ _, singleton_feasible hne.choose_spec⟩⟩
  have hsI : (Finset.Icc 1 (min (L - net.emptyProfileCount p i) (L - t))).Nonempty :=
    ⟨1, mem_Icc.mpr ⟨le_rfl, z_pos ht hne⟩⟩; rw [sSup_pred_eq_sup' _ hsV, csSup_set_eq_sup' _ hsI]
  refine le_antisymm (sup'_le hsV _ fun V hV ↦ ?_) (sup'_le hsI _ fun g hg ↦ le_sup'
    (fun V : Finset (Fin K) ↦ ∑ k ∈ V, Q k * instantRate L t V.card) (mem_filter.mpr ⟨mem_univ _,
      prefixSubset_feasible net p i Q t g hne (mem_Icc.mp hg).1 (mem_Icc.mp hg).2⟩))
  obtain ⟨_, hg, hle⟩ := wsr_le_prefix ht hne hQ (mem_filter.mp hV).2
  exact hle.trans (le_sup' (pWSR net p i Q t) hg)
private abbrev ActiveAP {H : ℕ} (p : ActivationPattern H) := { i : Fin H // p.isActive i = true }
private lemma obj_eq_sum (t : ℕ) (p : ActivationPattern H) (sched : PatternSchedule net p)
    (Q : Fin K → ℝ) : ∑ k : Fin K, scheduleRateVector net t p sched k * Q k =
      ∑ i : ActiveAP p, ∑ k ∈ sched.subset i, Q k * instantRate L t (sched.subset i).card := by
  simp only [scheduleRateVector_def, Finset.sum_mul, ite_mul, zero_mul]; rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_; rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Per-pattern WSRM equivalence (Section V-A). -/ theorem wsrm_pattern_exact
    (p : ActivationPattern H) (Q : Fin K → ℝ) (t : ℕ) (ht : t < L) (hact : ∀ i :
      { i : Fin H // p.isActive i = true }, (net.servableUsers p.isActive i.1).Nonempty)
    (hQ : ∀ k, 0 ≤ Q k) : sSup { w : ℝ | ∃ sched : PatternSchedule net p,
      w = ∑ k, scheduleRateVector net t p sched k * Q k } =
    ∑ i : { i : Fin H // p.isActive i = true }, sSup { w : ℝ | ∃ g ∈ Finset.Icc 1
      (min (L - net.emptyProfileCount p.isActive i.1) (L - t)), w =
      ∑ k ∈ prefixSubset net p.isActive i.1 Q t g,
        Q k * instantRate L t (prefixSubset net p.isActive i.1 Q t g).card } := by
  classical
  have hIcc_ne (i : ActiveAP p) : (Finset.Icc 1 (min (L - net.emptyProfileCount p.isActive i.1)
    (L - t))).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, z_pos ht (hact i)⟩⟩
  rw [sSup_univ_eq_sup' ⟨⟨fun i ↦ prefixSubset net p.isActive i.1 Q t 1, fun i ↦
    prefixSubset_feasible net p.isActive i.1 Q t 1 (hact i) le_rfl (z_pos ht (hact i))⟩⟩]
  simp_rw [csSup_set_eq_sup' _ (hIcc_ne _)]; refine le_antisymm (sup'_le _ _ fun sched _ ↦ ?_) ?_
  · rw [obj_eq_sum]; refine sum_le_sum fun i _ ↦ ?_
    obtain ⟨_, hg, hle⟩ := wsr_le_prefix ht (hact i) hQ (sched.feasible i)
    exact hle.trans (le_sup' (pWSR net p.isActive i.1 Q t) hg)
  · choose g hg_mem hg_eq using fun i ↦ exists_mem_eq_sup' (hIcc_ne i) (pWSR net p.isActive i.1 Q t)
    let schedOpt : PatternSchedule net p := ⟨fun i ↦ prefixSubset net p.isActive i.1 Q t (g i),
      fun i ↦ prefixSubset_feasible net p.isActive i.1 Q t (g i) (hact i)
        (mem_Icc.mp (hg_mem i)).1 (mem_Icc.mp (hg_mem i)).2⟩
    exact (Eq.trans (sum_congr rfl fun i _ ↦ hg_eq i) (obj_eq_sum net t p schedOpt Q).symm).trans_le
      (le_sup' (fun s : PatternSchedule net p ↦ ∑ k, scheduleRateVector net t p s k * Q k)
        (mem_univ schedOpt))
/-- Per-AP reduced score (`0` if no servable users). -/ noncomputable def reducedAPScore
    (p : Fin H → Bool) (i : Fin H) (Q : Fin K → ℝ) (t : ℕ) : ℝ :=
  if h : 1 ≤ min (L - net.emptyProfileCount p i) (L - t) then (Finset.Icc 1 (min (L -
    net.emptyProfileCount p i) (L - t))).sup' ⟨1, mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun g ↦ ∑ k ∈
    prefixSubset net p i Q t g, Q k * instantRate L t (prefixSubset net p i Q t g).card) else 0
section
variable {net} {q : Fin H → Bool} {i : Fin H} {Q : Fin K → ℝ} {t : ℕ}
private lemma score_eq_sSup (ht : t < L) (hne : (net.servableUsers q i).Nonempty) :
    reducedAPScore net q i Q t = sSup { w : ℝ | ∃ g ∈ Finset.Icc 1 (min (L -
      net.emptyProfileCount q i) (L - t)), w = pWSR net q i Q t g } := by
  unfold reducedAPScore; rw [dite_eq_left (z_pos ht hne)]; exact (csSup_set_eq_sup' _ _ _).symm
private lemma score_eq_zero (hne : ¬(net.servableUsers q i).Nonempty) :
    reducedAPScore net q i Q t = 0 := by
  unfold reducedAPScore; simp [(repSet_card net q i Q).symm ▸
    card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (repSet_nonempty_iff net q i Q).mp hne))]
private lemma score_nonneg (hQ : ∀ k, 0 ≤ Q k) : 0 ≤ reducedAPScore net q i Q t := by
  unfold reducedAPScore; split_ifs with h1
  · exact (sum_nonneg fun k _ ↦ mul_nonneg (hQ k) (instantRate_nonneg _ _ _)).trans
      (le_sup' (pWSR net q i Q t) (mem_Icc.mpr ⟨le_rfl, h1⟩))
  · exact le_rfl
private lemma score_mono {q₁ q₂ : Fin H → Bool} (ht : t < L) (hQ : ∀ k, 0 ≤ Q k)
    (hne₁ : (net.servableUsers q₁ i).Nonempty)
    (hsub : net.servableUsers q₁ i ⊆ net.servableUsers q₂ i) :
    reducedAPScore net q₁ i Q t ≤ reducedAPScore net q₂ i Q t := by
  obtain ⟨k₁, hk₁⟩ := id hne₁; have hne₂ : (net.servableUsers q₂ i).Nonempty := ⟨k₁, hsub hk₁⟩
  rw [score_eq_sSup ht hne₁, score_eq_sSup ht hne₂]; unfold pWSR
  rw [← wsrm_per_ap_exact net q₁ i Q t ht hne₁ hQ, ← wsrm_per_ap_exact net q₂ i Q t ht hne₂ hQ]
  exact csSup_le_csSup ⟨∑ k : Fin K, Q k * (L.choose t : ℝ), fun _ ⟨V, _, h⟩ ↦ h ▸
    (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (instantRate_le_choose_uncond _ _ _)
      (hQ k)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦
      mul_nonneg (hQ k) (Nat.cast_nonneg _))⟩ ⟨_, {k₁}, singleton_feasible hk₁, rfl⟩
      fun _ ⟨V, hV, h⟩ ↦
    let hVf := (net.isFeasibleSubset_iff ..).mp hV
    ⟨V, (net.isFeasibleSubset_iff ..).mpr ⟨hVf.1, hVf.2.1.trans hsub, hVf.2.2⟩, h⟩
private lemma sum_active_score :
    ∑ j : { j : Fin H // q j = true }, reducedAPScore net q j.1 Q t =
      ∑ j : Fin H, reducedAPScore net q j Q t := by
  let s := univ.filter (q · = true)
  rw [← sum_subtype s (fun x ↦ mem_filter.trans (and_iff_right (mem_univ x)))
    (fun j ↦ reducedAPScore net q j Q t)]
  exact sum_subset (subset_univ s) fun j _ hj ↦ score_eq_zero fun ⟨_, hk⟩ ↦
    hj (mem_filter.mpr ⟨mem_univ _,
      ((net.canServe_iff ..).mp ((net.mem_servableUsers_iff ..).mp hk)).1⟩)
private lemma active_nonempty {p : ActivationPattern H} (s : PatternSchedule net p)
    (j : ActiveAP p) : (net.servableUsers p.isActive j.1).Nonempty :=
  let h := (net.isFeasibleSubset_iff ..).mp (s.feasible j); ⟨h.1.choose, h.2.1 h.1.choose_spec⟩
end
/-- Global WSRM equivalence (Section V-A). -/ theorem wsrm_global_exact (Q : Fin K → ℝ) (t : ℕ)
    (ht : t < L) (hQ : ∀ k, 0 ≤ Q k) (hreach : ∃ (i : Fin H) (k : Fin K), dist (net.apPos i)
      (net.userPos k) ≤ net.rTrans) : sSup { w : ℝ | ∃ (p : ActivationPattern H)
        (sched : PatternSchedule net p), w = ∑ k, scheduleRateVector net t p sched k * Q k } =
      sSup { w : ℝ | ∃ p : ActivationPattern H, (∀ i : { i : Fin H // p.isActive i = true },
        (net.servableUsers p.isActive i.1).Nonempty) ∧ w = ∑ i : { i : Fin H //
        p.isActive i = true }, reducedAPScore net p.isActive i.1 Q t } ∧
    sSup { w : ℝ | ∃ (p : ActivationPattern H) (sched : PatternSchedule net p),
        w = ∑ k, scheduleRateVector net t p sched k * Q k } = sSup { w : ℝ | ∃ p :
        ActivationPattern H, w = ∑ i : { i : Fin H // p.isActive i = true },
        reducedAPScore net p.isActive i.1 Q t } := by
  classical
  let obj (x : Σ p : ActivationPattern H, PatternSchedule net p) :=
    ∑ k, scheduleRateVector net t x.1 x.2 k * Q k
  let score (p : ActivationPattern H) := ∑ i : ActiveAP p, reducedAPScore net p.isActive i.1 Q t
  have hsigma := nonempty_patternSchedule_sigma net hreach; let valid := univ.filter fun p :
    ActivationPattern H ↦ ∀ i : ActiveAP p, (net.servableUsers p.isActive i.1).Nonempty
  have hvalid_ne : valid.Nonempty :=
    let ⟨⟨p, s⟩⟩ := hsigma; ⟨p, mem_filter.mpr ⟨mem_univ _, active_nonempty s⟩⟩
  rw [(congrArg sSup (Set.ext fun _ ↦ by simp [obj])).trans (sSup_univ_eq_sup' hsigma obj),
    sSup_pred_eq_sup' _ hvalid_ne score, sSup_univ_eq_sup' ⟨hvalid_ne.choose⟩ score]
  have hscore_eq p hact : score p = sSup { w : ℝ | ∃ s : PatternSchedule net p, w = obj ⟨p, s⟩ } :=
    ((wsrm_pattern_exact net p Q t ht hact hQ).trans
      (sum_congr rfl fun i _ ↦ (score_eq_sSup ht (hact i)).symm)).symm
  have hvalid_eq : univ.sup' (univ_nonempty_iff.mpr hsigma) obj = valid.sup' hvalid_ne score := by
    refine le_antisymm (sup'_le _ _ fun ⟨p, sched⟩ _ ↦ ?_) (sup'_le hvalid_ne _ fun p hp ↦ ?_)
    · have hle : obj ⟨p, sched⟩ ≤ sSup { w : ℝ | ∃ s : PatternSchedule net p, w = obj ⟨p, s⟩ } :=
        le_csSup ⟨∑ k, (L.choose t : ℝ) * Q k, fun _ ⟨_, hs⟩ ↦ hs ▸ sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (scheduleRateVector_le_choose_uncond ..) (hQ k)⟩ ⟨sched, rfl⟩
      rw [← hscore_eq p (active_nonempty sched)] at hle
      exact hle.trans (le_sup' score (mem_filter.mpr ⟨mem_univ _, active_nonempty sched⟩))
    · have hp2 := (mem_filter.mp hp).2
      rw [hscore_eq p hp2]; refine csSup_le ?_ fun _ ⟨s, h⟩ ↦ h ▸ le_sup' obj (mem_univ ⟨p, s⟩)
      exact ⟨_, ⟨⟨fun i ↦ prefixSubset net p.isActive i.1 Q t 1, fun i ↦ prefixSubset_feasible net
        p.isActive i.1 Q t 1 (hp2 i) le_rfl (z_pos ht (hp2 i))⟩, rfl⟩⟩
  refine ⟨hvalid_eq, hvalid_eq.trans (le_antisymm (sup'_le hvalid_ne _ fun p _ ↦
    le_sup' score (mem_univ p)) (sup'_le _ _ fun p _ ↦ ?_))⟩
  by_cases hsome : ∃ i : ActiveAP p, (net.servableUsers p.isActive i.1).Nonempty
  · let p' : ActivationPattern H := ⟨fun i ↦ p.isActive i && decide
      (net.servableUsers p.isActive i).Nonempty, let ⟨i, hi⟩ := hsome; ⟨i.1, by simp [i.2, hi]⟩⟩
    have hmono i (hi' : p'.isActive i = true) : net.servableUsers p.isActive i ⊆
        net.servableUsers p'.isActive i := fun k hk ↦ (net.mem_servableUsers_iff ..).mpr
      (net.canServe_mono_pattern (fun i' (h : p'.isActive i' = true) ↦
        ((Bool.and_eq_true _ _).mp h).1) hi' ((net.mem_servableUsers_iff ..).mp hk))
    refine (?_ : score p ≤ score p').trans (le_sup' score (mem_filter.mpr ⟨mem_univ p', fun i ↦
      let h := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp i.2).2
      ⟨h.choose, hmono i.1 i.2 h.choose_spec⟩⟩))
    simp only [score, sum_active_score]; refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : (net.servableUsers p.isActive i).Nonempty
    · exact score_mono ht hQ hi (hmono i (by simp [p', ((net.canServe_iff ..).mp
        ((net.mem_servableUsers_iff ..).mp hi.choose_spec)).1, hi]))
    · rw [score_eq_zero hi]; exact score_nonneg hQ
  · push Not at hsome; exact (sum_eq_zero fun i _ ↦ score_eq_zero
      (not_nonempty_iff_eq_empty.mpr (hsome i))).trans_le
      ((sum_nonneg fun i _ ↦ score_nonneg hQ).trans (le_sup' score hvalid_ne.choose_spec))
private lemma sum_le_prod_ge_two {α : Type*} (s : Finset α) (b : α → ℕ) (hs : s.Nonempty)
    (hb : ∀ i ∈ s, 2 ≤ b i) : ∑ i ∈ s, b i ≤ ∏ i ∈ s, b i := by
  induction hs using Nonempty.cons_induction with | singleton a => simp | cons a s has hne ih =>
    have ha := hb a (mem_cons_self a s); have hsb i (hi : i ∈ s) := hb i (mem_cons_of_mem hi)
    rw [sum_cons, prod_cons]; nlinarith [ih hsb, (hsb hne.choose hne.choose_spec).trans
      (single_le_prod (fun i hi ↦ Nat.one_le_of_lt (hsb i hi)) hne.choose_spec)]
/-- Candidate count (`eq:dynamic_complexity`). -/ theorem reduced_wsrm_candidate_count (t : ℕ) :
    ∑ p : ActivationPattern H, ∑ i : { i : Fin H // p.isActive i = true },
        min (L - net.emptyProfileCount p.isActive i.1) (L - t) ≤
      ∑ p : ActivationPattern H, ∏ i : { i : Fin H // p.isActive i = true },
        ∏ l : Fin L, ((net.servableUsersByProfile p.isActive i.1 l).card + 1) := by
  refine sum_le_sum fun p _ ↦ ?_
  let b (i : ActiveAP p) := ∏ l : Fin L, ((net.servableUsersByProfile p.isActive i.1 l).card + 1)
  have hpow i : 2 ^ (L - net.emptyProfileCount p.isActive i.1) ≤ b i := by
    rw [← net.card_nonemptyProfiles_eq]; exact (by simp : 2 ^ _ = ∏ _ ∈ univ.filter _, 2).trans_le
      ((prod_le_prod fun l hl ↦ Nat.succ_le_succ (card_pos.mpr (mem_filter.mp hl).2)).trans
        (prod_le_prod_of_subset_of_one_le (subset_univ _) fun _ _ _ ↦ Nat.succ_pos _))
  let S₁ := univ.filter fun i : ActiveAP p ↦
    1 ≤ min (L - net.emptyProfileCount p.isActive i.1) (L - t); by_cases hS₁ : S₁.Nonempty
  · exact (sum_subset (filter_subset _ _) fun i _ hi ↦ Nat.eq_zero_of_not_pos fun hpos ↦
      hi (mem_filter.mpr ⟨mem_univ i, hpos⟩)).symm.trans_le ((sum_le_sum fun i _ ↦
      (min_le_left _ _).trans (Nat.lt_two_pow_self.le.trans (hpow i))).trans ((sum_le_prod_ge_two S₁
      b hS₁ fun i hi ↦ (Nat.pow_le_pow_right (by norm_num) ((mem_filter.mp hi).2.trans
      (min_le_left _ _))).trans (hpow i)).trans (prod_le_prod_of_subset_of_one_le (subset_univ _)
      fun _ _ _ ↦ prod_pos fun _ _ ↦ Nat.succ_pos _)))
  · exact (sum_eq_zero fun i _ ↦ Nat.eq_zero_of_not_pos fun hpos ↦
      hS₁ ⟨i, mem_filter.mpr ⟨mem_univ i, hpos⟩⟩).le.trans (Nat.zero_le _)
end WSRM
end Papers.arxiv_2603_28372
