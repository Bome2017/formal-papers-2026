module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Bienkowski, Julien Dallot, Dominik
   Danelski, Maciej Pacut, Stefan Schmid, "Competitive Transaction Admission in PCNs: Online
   Knapsack with Positive and Negative Items", arXiv:2604.08205,
   https://arxiv.org/abs/2604.08205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08205.Model

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Algorithm Analysis (Section 4)

This module formalizes Section 4 of `arXiv:2604.08205`: the greedy online
algorithm (`greedyAlg`), a counterexample showing that the literal competitive ratio lower bound
`c ≥ m` of Theorem 1 fails when `B` is not divisible by `m`
(`B = 120`, `m = 100`, where greedy is `94`-competitive), the exact `c ≥ m` theorem under the
proof's divisibility hypothesis `B = k * m` with `B ∈ ℕ`, and an unconditional `Ω(m)` lower
bound (`⌊2B - 1⌋ / ⌈2B / m⌉`, hence `≥ m / 3` for `B ≥ 2`) for all real `1 ≤ m ≤ B` and every
valid initial state `s₀ ∈ [-B, B]`.

## Main definitions

* `Papers.arxiv_2604_08205.greedyRule`: memoryless greedy acceptance rule `|s + x| ≤ B`.
* `Papers.arxiv_2604_08205.greedyAlg`: greedy deterministic online algorithm.

## Main results

* `Papers.arxiv_2604_08205.greedy_isCompetitive_94_at_120_100` and
  `Papers.arxiv_2604_08205.not_greedy_competitive_ratio_ge_m_unqualified`: counterexample to
  the unqualified literal statement of Theorem 1 (`main.tex:351-355`).
* `Papers.arxiv_2604_08205.greedy_competitive_ratio_ge_m_of_divisible`: repaired Theorem 1
  under the divisibility and `s₀ = 0` assumptions used in the paper's proof (`main.tex:358`).
* `Papers.arxiv_2604_08205.greedy_competitive_ratio_lower_bound` and
  `Papers.arxiv_2604_08205.greedy_competitive_ratio_ge_m_div_three`: unconditional `Ω(m)`
  lower bound for all real `1 ≤ m ≤ B` and all `s₀ ∈ [-B, B]`.
-/

public section

namespace Papers.arxiv_2604_08205

/-! ### Greedy algorithm definition -/

/-- The greedy acceptance rule: accept `x` at state `s` if and only if `|s + x| ≤ B`. -/
noncomputable def greedyRule (B s x : ℝ) : Bool := by
  classical exact decide (|s + x| ≤ B)

theorem greedyRule_eq_true_iff {B s x : ℝ} :
    greedyRule B s x = true ↔ |s + x| ≤ B := by
  classical
  simp [greedyRule]

theorem greedyRule_eq_false_iff {B s x : ℝ} :
    greedyRule B s x = false ↔ B < |s + x| := by
  classical
  simp [greedyRule]

theorem validState_stepState_greedyRule {B s x : ℝ} (hs : ValidState B s) :
    ValidState B (stepState s x (greedyRule B s x)) := by
  cases h : greedyRule B s x
  · simpa using hs
  · exact greedyRule_eq_true_iff.mp h

/-- The greedy deterministic online algorithm: accepts every item that fits in `[-B, B]`. -/
noncomputable def greedyAlg (B m : ℝ) : DetAlg B m :=
  DetAlg.ofMemoryless (greedyRule B) (fun _ _ hs _ => validState_stepState_greedyRule hs)

theorem greedyAlg_gain (B m s₀ : ℝ) (σ : List ℝ) :
    (greedyAlg B m).gain s₀ σ = scheduleGain (DetAlg.memorylessChoices (greedyRule B) s₀ σ) :=
  DetAlg.gain_ofMemoryless _ _ s₀ σ

/-! ### Counterexample to unqualified Theorem 1 (`B = 120`, `m = 100`) -/

private noncomputable def phiGreedy (s sp : ℝ) : ℝ :=
  if 110 < s then 120 - sp
  else if 10 < s then max (120 - sp - 94) (52 + (120 - sp) / 10)
  else if -10 ≤ s then 52
  else if -110 ≤ s then max (120 + sp - 94) (52 + (120 + sp) / 10)
  else 120 + sp

private theorem phiGreedy_bounds {s sp : ℝ} (hsp : ValidState 120 sp) :
    0 ≤ phiGreedy s sp ∧ phiGreedy s sp ≤ 240 := by
  rw [validState_iff] at hsp
  unfold phiGreedy
  split_ifs
  · constructor <;> linarith
  · constructor
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact max_le (by linarith) (by linarith)
  · constructor <;> linarith
  · constructor
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact max_le (by linarith) (by linarith)
  · constructor <;> linarith

private theorem phiGreedy_neg (s sp : ℝ) :
    phiGreedy (-s) (-sp) = phiGreedy s sp := by
  unfold phiGreedy
  split_ifs <;> first | (exfalso; linarith) | simp only [sub_neg_eq_add, ← sub_eq_add_neg]

private theorem phiGreedy_step_reject_nonneg {s sp x : ℝ} {opt : Bool}
    (hs : ValidState 120 s) (hx : ValidItem 100 x)
    (hopt : ValidState 120 (stepState sp x opt))
    (hrej : greedyRule 120 s x = false) (hs0 : 0 ≤ s) :
    phiGreedy s (stepState sp x opt) - phiGreedy s sp + (if opt then 1 else 0) ≤ 0 := by
  rw [validState_iff] at hs hopt
  rw [greedyRule_eq_false_iff] at hrej
  rcases hx with ⟨hx1, hxm⟩
  cases opt with
  | false =>
    simp
  | true =>
    simp only [stepState_true, ↓reduceIte]
    have hxpos : 0 < x := by
      by_contra hle
      push Not at hle
      have h1 : |s + x| ≤ 120 := abs_le.mpr ⟨by linarith [abs_le.mp hxm], by linarith⟩
      linarith
    have hx_gt : 120 - s < x := by
      have : |s + x| = s + x := abs_of_nonneg (by linarith)
      linarith
    have hx_ge1 : 1 ≤ x := by
      rwa [abs_of_pos hxpos] at hx1
    have hs_gt20 : 20 < s := by
      have : x ≤ 100 := by rwa [abs_of_pos hxpos] at hxm
      linarith
    unfold phiGreedy
    by_cases h1 : 110 < s
    · simp only [h1, ↓reduceIte]; linarith
    · have h2 : 10 < s := by linarith
      simp only [h1, h2, ↓reduceIte]
      have hx_gt10 : 10 < x := by linarith
      have hm1 : 120 - (sp + x) - 94 ≤ max (120 - sp - 94) (52 + (120 - sp) / 10) - 1 := by
        have := le_max_left (120 - sp - 94) (52 + (120 - sp) / 10)
        linarith
      have hm2 : 52 + (120 - (sp + x)) / 10 ≤ max (120 - sp - 94) (52 + (120 - sp) / 10) - 1 := by
        have := le_max_right (120 - sp - 94) (52 + (120 - sp) / 10)
        linarith
      linarith [max_le hm1 hm2]

private theorem phiGreedy_step_accept_nonneg {s sp x : ℝ} {opt : Bool}
    (hs : ValidState 120 s) (hsp : ValidState 120 sp) (hx : ValidItem 100 x)
    (hns : ValidState 120 (s + x)) (hopt : ValidState 120 (stepState sp x opt))
    (hs0 : 0 ≤ s) :
    phiGreedy (s + x) (stepState sp x opt) - phiGreedy s sp + (if opt then 1 else 0) ≤ 94 := by
  rw [validState_iff] at hs hsp hns hopt
  rcases hx with ⟨hx1, hxm⟩
  have hxm' : -100 ≤ x ∧ x ≤ 100 := abs_le.mp hxm
  have hns_bound : -100 ≤ s + x := by linarith
  have hopt_val : -120 ≤ stepState sp x opt ∧ stepState sp x opt ≤ 120 := hopt
  have hphi_ns_r1 : ∀ y : ℝ, -120 ≤ y → y ≤ 120 →
      max (120 - y - 94) (52 + (120 - y) / 10) ≤ 146 := fun y hy1 hy2 =>
    max_le (by linarith) (by linarith)
  have hphi_ns_rm1 : ∀ y : ℝ, -120 ≤ y → y ≤ 120 →
      max (120 + y - 94) (52 + (120 + y) / 10) ≤ 146 := fun y hy1 hy2 =>
    max_le (by linarith) (by linarith)
  unfold phiGreedy
  -- Split cleanly on the region of s (since 0 ≤ s, s is in R+2, R+1, or R0)
  by_cases hs2 : 110 < s
  · -- s ∈ R+2 (110 < s ≤ 120), so s + x > 10 (only R+2 or R+1 reachable)
    have hns1 : 10 < s + x := by linarith
    simp only [hs2, ↓reduceIte]
    by_cases hns2 : 110 < s + x
    · simp only [hns2, ↓reduceIte]
      cases opt
      · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [stepState_true, ↓reduceIte] at hopt ⊢; linarith
    · simp only [hns2, hns1, ↓reduceIte]
      cases opt
      · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]
        have := max_le (by linarith : 120 - sp - 94 ≤ 120 - sp + 94)
          (by linarith : 52 + (120 - sp) / 10 ≤ 120 - sp + 94)
        linarith
      · simp only [stepState_true, ↓reduceIte] at hopt ⊢
        have := max_le (by linarith : 120 - (sp + x) - 94 ≤ 120 - sp + 93)
          (by linarith : 52 + (120 - (sp + x)) / 10 ≤ 120 - sp + 93)
        linarith
  · by_cases hs1 : 10 < s
    · -- s ∈ R+1 (10 < s ≤ 110), so s + x > -90 (R-2 unreachable)
      have hns_ge : -110 ≤ s + x := by linarith
      have hl := le_max_left (120 - sp - 94) (52 + (120 - sp) / 10)
      have hr := le_max_right (120 - sp - 94) (52 + (120 - sp) / 10)
      simp only [hs2, hs1, ↓reduceIte]
      by_cases hns2 : 110 < s + x
      · simp only [hns2, ↓reduceIte]
        have hxpos : 1 ≤ x := by
          have : 0 < x := by linarith
          rwa [abs_of_pos this] at hx1
        cases opt
        · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [stepState_true, ↓reduceIte] at hopt ⊢; linarith
      · by_cases hns1 : 10 < s + x
        · simp only [hns2, hns1, ↓reduceIte]
          cases opt
          · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]; linarith
          · simp only [stepState_true, ↓reduceIte] at hopt ⊢
            have := max_le (by linarith : 120 - (sp + x) - 94 ≤
                max (120 - sp - 94) (52 + (120 - sp) / 10) + 93)
              (by linarith : 52 + (120 - (sp + x)) / 10 ≤
                max (120 - sp - 94) (52 + (120 - sp) / 10) + 93)
            linarith
        · by_cases hns0 : -10 ≤ s + x
          · simp only [hns2, hns1, hns0, ↓reduceIte]
            cases opt
            · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
            · simp only [↓reduceIte]; linarith
          · simp only [hns2, hns1, hns0, hns_ge, ↓reduceIte]
            cases opt
            · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]
              have := hphi_ns_rm1 sp hsp.1 hsp.2
              linarith
            · simp only [stepState_true, ↓reduceIte] at hopt ⊢
              have hx20 : x < -20 := by linarith
              have := max_le (by linarith : 120 + (sp + x) - 94 ≤
                  52 + (120 - sp) / 10 + 93)
                (by linarith : 52 + (120 + (sp + x)) / 10 ≤
                  52 + (120 - sp) / 10 + 93)
              linarith
    · -- s ∈ R0 (0 ≤ s ≤ 10), so -100 ≤ s + x ≤ 110 (R+2 and R-2 unreachable)
      have hs0' : -10 ≤ s := by linarith
      have hns2 : ¬ (110 < s + x) := by linarith
      have hns_ge : -110 ≤ s + x := by linarith
      simp only [hs2, hs1, hs0', hns2, ↓reduceIte]
      by_cases hns1 : 10 < s + x
      · simp only [hns1, ↓reduceIte]
        have hxpos : 1 ≤ x := by
          have : 0 < x := by linarith
          rwa [abs_of_pos this] at hx1
        cases opt
        · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]
          linarith [hphi_ns_r1 sp hsp.1 hsp.2]
        · simp only [stepState_true, ↓reduceIte] at hopt ⊢
          have := max_le (by linarith : 120 - (sp + x) - 94 ≤ 52 + 93)
            (by linarith : 52 + (120 - (sp + x)) / 10 ≤ 52 + 93)
          linarith
      · by_cases hns0 : -10 ≤ s + x
        · simp only [hns1, hns0, ↓reduceIte]
          cases opt
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
          · simp only [↓reduceIte]; linarith
        · simp only [hns1, hns0, hns_ge, ↓reduceIte]
          have hxneg : x ≤ -1 := by
            have : x < 0 := by linarith
            rw [abs_of_neg this] at hx1
            linarith
          cases opt
          · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte]
            linarith [hphi_ns_rm1 sp hsp.1 hsp.2]
          · simp only [stepState_true, ↓reduceIte] at hopt ⊢
            have := max_le (by linarith : 120 + (sp + x) - 94 ≤ 52 + 93)
              (by linarith : 52 + (120 + (sp + x)) / 10 ≤ 52 + 93)
            linarith

private theorem phiGreedy_step {s sp x : ℝ} {opt : Bool}
    (hs : ValidState 120 s) (hsp : ValidState 120 sp) (hx : ValidItem 100 x)
    (hopt : ValidState 120 (stepState sp x opt)) :
    phiGreedy (stepState s x (greedyRule 120 s x)) (stepState sp x opt) - phiGreedy s sp +
      (if opt then 1 else 0) ≤ 94 * (if greedyRule 120 s x then 1 else 0) := by
  by_cases hs0 : 0 ≤ s
  · cases hgr : greedyRule 120 s x
    · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact phiGreedy_step_reject_nonneg hs hx hopt hgr hs0
    · simp only [stepState_true, ↓reduceIte, mul_one]
      exact phiGreedy_step_accept_nonneg hs hsp hx (greedyRule_eq_true_iff.mp hgr) hopt hs0
  · push Not at hs0
    have hgr_sym : greedyRule 120 (-s) (-x) = greedyRule 120 s x := by
      classical
      simp only [greedyRule]
      have : |-s + -x| = |s + x| := by
        rw [show -s + -x = -(s + x) by ring, abs_neg]
      rw [this]
    have hstep_g : stepState (-s) (-x) (greedyRule 120 (-s) (-x)) =
        -(stepState s x (greedyRule 120 s x)) := by
      rw [hgr_sym, stepState_neg]
    have hstep_o : stepState (-sp) (-x) opt = -(stepState sp x opt) :=
      stepState_neg sp x opt
    have hs' : ValidState 120 (-s) := validState_neg_iff.mpr hs
    have hsp' : ValidState 120 (-sp) := validState_neg_iff.mpr hsp
    have hx' : ValidItem 100 (-x) := validItem_neg hx
    have hopt' : ValidState 120 (stepState (-sp) (-x) opt) := by
      rw [hstep_o]; exact validState_neg_iff.mpr hopt
    have hmain : phiGreedy (stepState (-s) (-x) (greedyRule 120 (-s) (-x)))
        (stepState (-sp) (-x) opt) - phiGreedy (-s) (-sp) + (if opt then 1 else 0) ≤
        94 * (if greedyRule 120 (-s) (-x) then 1 else 0) := by
      cases hgr : greedyRule 120 (-s) (-x)
      · simp only [stepState_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact phiGreedy_step_reject_nonneg hs' hx' hopt' hgr (by linarith)
      · simp only [stepState_true, ↓reduceIte, mul_one]
        exact phiGreedy_step_accept_nonneg hs' hsp' hx' (greedyRule_eq_true_iff.mp hgr)
          hopt' (by linarith)
    rw [hstep_g, hstep_o, phiGreedy_neg, phiGreedy_neg, hgr_sym] at hmain
    exact hmain

private theorem phiGreedy_telescope {s sp : ℝ} {σ : List ℝ} {cs : List Bool}
    (hs : ValidState 120 s) (hσ : ValidSeq 100 σ) (hcs : ValidSchedule 120 sp σ cs) :
    phiGreedy (DetAlg.memorylessState (greedyRule 120) s σ) (scheduleState sp σ cs) -
      phiGreedy s sp + (scheduleGain cs : ℝ) ≤
      94 * (scheduleGain (DetAlg.memorylessChoices (greedyRule 120) s σ) : ℝ) := by
  induction σ generalizing s sp cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => exact False.elim hcs
  | cons x σ ih =>
    cases cs with
    | nil => exact False.elim hcs
    | cons c cs =>
      rw [validSeq_cons] at hσ
      rw [validSchedule_cons_iff] at hcs
      have hstep := phiGreedy_step hs hcs.1 hσ.1 hcs.2.init_valid (opt := c)
      have hrest := ih (validState_stepState_greedyRule (x := x) hs) hσ.2 hcs.2
      simp only [DetAlg.memorylessState_cons, scheduleState_cons, scheduleGain_cons,
        DetAlg.memorylessChoices_cons, Nat.cast_add]
      cases c <;> cases hgr : greedyRule 120 s x
      all_goals
        simp only [hgr, Bool.false_eq_true, ↓reduceIte,
          Nat.cast_one, Nat.cast_zero] at hstep hrest ⊢
        linarith

/-- **Counterexample to the unqualified literal statement of Theorem 1**: for `B = 120` and
`m = 100` (satisfying `1 ≤ m ≤ B`), the greedy algorithm is `94`-competitive uniformly over
all initial states `s₀ ∈ [-120, 120]`, with `94 < 100 = m`. -/
theorem greedy_isCompetitive_94_at_120_100 :
    (greedyAlg 120 100).IsCompetitive 94 := by
  refine ⟨240, fun s₀ hs₀ σ hσ => ?_⟩
  obtain ⟨cs, hcs, hgain⟩ := exists_validSchedule_optGain hs₀ σ
  have htel := phiGreedy_telescope hs₀ hσ hcs
  have hb0 := phiGreedy_bounds (s := s₀) hs₀
  have hb1 := phiGreedy_bounds (s := DetAlg.memorylessState (greedyRule 120) s₀ σ) hcs.final_valid
  rw [← hgain, greedyAlg, DetAlg.gain_ofMemoryless]
  linarith

/-- Disproof of the unqualified statement `∀ B m, 1 ≤ m → m ≤ B → c ≥ m` for `greedyAlg`
(`main.tex:351-355`), witnessed by `B = 120`, `m = 100`, `c = 94`. -/
theorem not_greedy_competitive_ratio_ge_m_unqualified :
    ¬ (∀ B m : ℝ, 1 ≤ m → m ≤ B → ∀ c : ℝ,
      (greedyAlg B m).IsCompetitiveFrom 0 c → m ≤ c) := by
  intro h
  have h0 : ValidState 120 0 := validState_zero (by norm_num)
  have h94 := h 120 100 (by norm_num) (by norm_num) 94
    (DetAlg.IsCompetitive.toFrom (greedyAlg 120 100) greedy_isCompetitive_94_at_120_100 h0)
  linarith

/-! ### Helper lemmas for Greedy lower-bound sequences -/

private theorem greedy_accept_replicate_pos {B s x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hlo : -B ≤ s) (hhi : s + n * x ≤ B) :
    DetAlg.memorylessState (greedyRule B) s (List.replicate n x) = s + n * x ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) s (List.replicate n x)) = n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, DetAlg.memorylessState_cons, DetAlg.memorylessChoices_cons,
      scheduleGain_cons]
    have hfit : |s + x| ≤ B := by
      rw [abs_le]
      push_cast at hhi
      constructor <;> nlinarith
    have hgr : greedyRule B s x = true := greedyRule_eq_true_iff.mpr hfit
    simp only [hgr, stepState_true, ↓reduceIte]
    have hih := ih (s := s + x) (by linarith) (by push_cast at hhi ⊢; linarith)
    refine ⟨?_, ?_⟩
    · rw [hih.1]; push_cast; ring
    · rw [hih.2]; omega

private theorem greedy_accept_replicate_neg {B s x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hlo : -B ≤ s - n * x) (hhi : s ≤ B) :
    DetAlg.memorylessState (greedyRule B) s (List.replicate n (-x)) = s - n * x ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) s (List.replicate n (-x))) = n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, DetAlg.memorylessState_cons, DetAlg.memorylessChoices_cons,
      scheduleGain_cons]
    have hfit : |s + -x| ≤ B := by
      rw [abs_le]
      push_cast at hlo
      constructor <;> nlinarith
    have hgr : greedyRule B s (-x) = true := greedyRule_eq_true_iff.mpr hfit
    simp only [hgr, stepState_true, ↓reduceIte]
    have hih := ih (s := s + -x) (by push_cast at hlo ⊢; linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [hih.1]; push_cast; ring
    · rw [hih.2]; omega

private theorem greedy_reject_replicate {B s x : ℝ} (n : ℕ) (hrej : B < |s + x|) :
    DetAlg.memorylessState (greedyRule B) s (List.replicate n x) = s ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) s (List.replicate n x)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, DetAlg.memorylessState_cons, DetAlg.memorylessChoices_cons,
      scheduleGain_cons]
    have hgr : greedyRule B s x = false := greedyRule_eq_false_iff.mpr hrej
    rw [hgr, stepState_false]
    simpa using ih

private theorem validSchedule_replicate_true_pos {B s x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hlo : -B ≤ s) (hhi : s + n * x ≤ B) :
    ValidSchedule B s (List.replicate n x) (List.replicate n true) ∧
      scheduleState s (List.replicate n x) (List.replicate n true) = s + n * x := by
  induction n generalizing s with
  | zero =>
    refine ⟨abs_le.mpr ⟨hlo, by simpa using hhi⟩, by simp⟩
  | succ n ih =>
    have hs : ValidState B s := abs_le.mpr ⟨hlo, by push_cast at hhi; nlinarith⟩
    have hih := ih (s := s + x) (by linarith) (by push_cast at hhi ⊢; linarith)
    refine ⟨⟨hs, hih.1⟩, ?_⟩
    simp only [List.replicate_succ, scheduleState_cons, stepState_true, hih.2]
    push_cast; ring

private theorem validSchedule_replicate_true_neg {B s x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hlo : -B ≤ s - n * x) (hhi : s ≤ B) :
    ValidSchedule B s (List.replicate n (-x)) (List.replicate n true) ∧
      scheduleState s (List.replicate n (-x)) (List.replicate n true) = s - n * x := by
  induction n generalizing s with
  | zero =>
    refine ⟨abs_le.mpr ⟨by simpa using hlo, hhi⟩, by simp⟩
  | succ n ih =>
    have hs : ValidState B s := abs_le.mpr ⟨by push_cast at hlo; nlinarith, hhi⟩
    have hih := ih (s := s + -x) (by push_cast at hlo ⊢; linarith) (by linarith)
    refine ⟨⟨hs, hih.1⟩, ?_⟩
    simp only [List.replicate_succ, scheduleState_cons, stepState_true, hih.2]
    push_cast; ring

/-! ### Repaired Theorem 1a: exact `c ≥ m` under divisibility (`main.tex:357-382`) -/

private def greedyEvenPhase (m : ℝ) (k N : ℕ) : List ℝ :=
  List.replicate (2 * k) (-m) ++ List.replicate (2 * N) (-1)

private def greedyOddPhase (m : ℝ) (k N : ℕ) : List ℝ :=
  List.replicate (2 * k) m ++ List.replicate (2 * N) 1

private def greedyRound (m : ℝ) (k N : ℕ) : List ℝ :=
  greedyEvenPhase m k N ++ greedyOddPhase m k N

private def greedyRounds (m : ℝ) (k N : ℕ) : ℕ → List ℝ
  | 0 => []
  | r + 1 => greedyRound m k N ++ greedyRounds m k N r

private def offRoundChoices (k N : ℕ) : List Bool :=
  (List.replicate (2 * k) false ++ List.replicate (2 * N) true) ++
    (List.replicate (2 * k) false ++ List.replicate (2 * N) true)

private def offRoundsChoices (k N : ℕ) : ℕ → List Bool
  | 0 => []
  | r + 1 => offRoundChoices k N ++ offRoundsChoices k N r

private theorem validSeq_greedyRounds {m : ℝ} (hm : 1 ≤ m) (k N r : ℕ) :
    ValidSeq m (greedyRounds m k N r) := by
  have h1 : ValidItem m 1 := ⟨by norm_num, by simpa using hm⟩
  have hm_item : ValidItem m m := ⟨by rw [abs_of_nonneg (by linarith)]; exact hm,
    by rw [abs_of_nonneg (by linarith)]⟩
  have hround : ValidSeq m (greedyRound m k N) := by
    rw [greedyRound, greedyEvenPhase, greedyOddPhase, validSeq_append, validSeq_append,
      validSeq_append]
    exact ⟨⟨validSeq_replicate _ (validItem_neg hm_item),
      validSeq_replicate _ (validItem_neg h1)⟩,
      ⟨validSeq_replicate _ hm_item, validSeq_replicate _ h1⟩⟩
  induction r with
  | zero => exact validSeq_nil m
  | succ r ih => exact validSeq_append.mpr ⟨hround, ih⟩

private theorem greedy_round_run {B m : ℝ} {k N : ℕ} (hm : 1 ≤ m) (hB_pos : 0 < B)
    (hBkm : B = (k : ℝ) * m) :
    DetAlg.memorylessState (greedyRule B) B (greedyRound m k N) = B ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) B (greedyRound m k N)) = 4 * k := by
  have hm0 : 0 ≤ m := by linarith
  have he1 := greedy_accept_replicate_neg (B := B) (s := B) (x := m) (2 * k) hm0
    (by push_cast; linarith) le_rfl
  have he1s : B - (2 * k : ℕ) * m = -B := by push_cast; linarith
  have he2 := greedy_reject_replicate (B := B) (s := -B) (x := -1) (2 * N)
    (by rw [abs_of_neg (by linarith)]; linarith)
  have ho1 := greedy_accept_replicate_pos (B := B) (s := -B) (x := m) (2 * k) hm0
    le_rfl (by push_cast; linarith)
  have ho1s : -B + (2 * k : ℕ) * m = B := by push_cast; linarith
  have ho2 := greedy_reject_replicate (B := B) (s := B) (x := 1) (2 * N)
    (by rw [abs_of_pos (by linarith)]; linarith)
  simp only [greedyRound, greedyEvenPhase, greedyOddPhase, DetAlg.memorylessState_append,
    DetAlg.memorylessChoices_append, scheduleGain_append]
  rw [he1.1, he1s, he2.1, ho1.1, ho1s, ho2.1, he1.2, he2.2, ho1.2, ho2.2]
  exact ⟨rfl, by omega⟩

private theorem off_round_run {B m : ℝ} {k N : ℕ} (hB_pos : 0 < B) (hBN : B = (N : ℝ)) :
    ValidSchedule B B (greedyRound m k N) (offRoundChoices k N) ∧
      scheduleState B (greedyRound m k N) (offRoundChoices k N) = B ∧
      scheduleGain (offRoundChoices k N) = 4 * N := by
  have hB : ValidState B B := validState_iff.mpr ⟨by linarith, le_rfl⟩
  have hnB : ValidState B (-B) := validState_neg_iff.mpr hB
  have he1 : ValidSchedule B B (List.replicate (2 * k) (-m)) (List.replicate (2 * k) false) := by
    simpa using validSchedule_replicate_false hB (List.replicate (2 * k) (-m))
  have he1s : scheduleState B (List.replicate (2 * k) (-m)) (List.replicate (2 * k) false) = B := by
    simpa using scheduleState_replicate_false B (List.replicate (2 * k) (-m))
  have he2 := validSchedule_replicate_true_neg (B := B) (s := B) (x := 1) (2 * N)
    (by norm_num) (by push_cast; linarith) le_rfl
  have he2s : B - (2 * N : ℕ) * (1 : ℝ) = -B := by push_cast; linarith
  have ho1 : ValidSchedule B (-B) (List.replicate (2 * k) m) (List.replicate (2 * k) false) := by
    simpa using validSchedule_replicate_false hnB (List.replicate (2 * k) m)
  have ho1s : scheduleState (-B) (List.replicate (2 * k) m)
      (List.replicate (2 * k) false) = -B := by
    simpa using scheduleState_replicate_false (-B) (List.replicate (2 * k) m)
  have ho2 := validSchedule_replicate_true_pos (B := B) (s := -B) (x := 1) (2 * N)
    (by norm_num) le_rfl (by push_cast; linarith)
  have ho2s : -B + (2 * N : ℕ) * (1 : ℝ) = B := by push_cast; linarith
  have heven : ValidSchedule B B (greedyEvenPhase m k N)
      (List.replicate (2 * k) false ++ List.replicate (2 * N) true) :=
    he1.append (by rw [he1s]; exact he2.1)
  have heven_s : scheduleState B (greedyEvenPhase m k N)
      (List.replicate (2 * k) false ++ List.replicate (2 * N) true) = -B := by
    rw [greedyEvenPhase, scheduleState_append B (by simp), he1s, he2.2, he2s]
  have hodd : ValidSchedule B (-B) (greedyOddPhase m k N)
      (List.replicate (2 * k) false ++ List.replicate (2 * N) true) :=
    ho1.append (by rw [ho1s]; exact ho2.1)
  have hodd_s : scheduleState (-B) (greedyOddPhase m k N)
      (List.replicate (2 * k) false ++ List.replicate (2 * N) true) = B := by
    rw [greedyOddPhase, scheduleState_append (-B) (by simp), ho1s, ho2.2, ho2s]
  refine ⟨heven.append (by rw [heven_s]; exact hodd), ?_, ?_⟩
  · rw [greedyRound, offRoundChoices,
      scheduleState_append B (by simp [greedyEvenPhase]), heven_s, hodd_s]
  · simp [offRoundChoices, scheduleGain_append, scheduleGain_replicate_false,
      scheduleGain_replicate_true]
    omega

/-- **Theorem 1 (`\label{thm:greedy_lineary_cr}`, repaired with proof hypotheses)**: when the
knapsack capacity `B` is a positive integer divisible by `m` (`B = N = k * m`) and the initial
state is `s₀ = 0`, the competitive ratio of the greedy algorithm is at least `m`. -/
theorem greedy_competitive_ratio_ge_m_of_divisible {B m c : ℝ} {k N : ℕ}
    (hm : 1 ≤ m) (hk : 0 < k) (hBN : B = (N : ℝ)) (hBkm : B = (k : ℝ) * m)
    (hcomp : (greedyAlg B m).IsCompetitiveFrom 0 c) :
    m ≤ c := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hB_pos : 0 < B := by nlinarith
  have hm0 : 0 ≤ m := by linarith
  rcases hcomp with ⟨β, hβ⟩
  by_contra hlt
  push Not at hlt
  have hgap : 0 < (m - c) * (4 * (k : ℝ)) := by nlinarith
  obtain ⟨r, hr⟩ := exists_nat_gt ((β + (k : ℝ) * c) / ((m - c) * (4 * (k : ℝ))))
  let phase1 : List ℝ := List.replicate k m ++ List.replicate N 1
  let σ : List ℝ := phase1 ++ greedyRounds m k N r
  have h1_item : ValidItem m 1 := ⟨by norm_num, by simpa using hm⟩
  have hm_item : ValidItem m m := ⟨by rw [abs_of_nonneg hm0]; exact hm,
    by rw [abs_of_nonneg hm0]⟩
  have hσ : ValidSeq m σ := by
    rw [validSeq_append, validSeq_append]
    exact ⟨⟨validSeq_replicate k hm_item, validSeq_replicate N h1_item⟩,
      validSeq_greedyRounds hm k N r⟩
  -- Greedy behavior on phase1
  have hg1a := greedy_accept_replicate_pos (B := B) (s := 0) (x := m) k hm0
    (by linarith) (by linarith)
  have hg1b := greedy_reject_replicate (B := B) (s := B) (x := 1) N
    (by rw [abs_of_pos (by linarith)]; linarith)
  have hg_phase1_s : DetAlg.memorylessState (greedyRule B) 0 phase1 = B := by
    simp only [phase1, DetAlg.memorylessState_append, hg1a.1, zero_add, ← hBkm, hg1b.1]
  have hg_phase1_g : scheduleGain (DetAlg.memorylessChoices (greedyRule B) 0 phase1) = k := by
    simp only [phase1, DetAlg.memorylessChoices_append, scheduleGain_append, hg1a.1, zero_add,
      ← hBkm, hg1a.2, hg1b.2, add_zero]
  -- Greedy behavior on r rounds
  have hg_rounds : ∀ t, DetAlg.memorylessState (greedyRule B) B (greedyRounds m k N t) = B ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) B (greedyRounds m k N t)) =
        4 * k * t := by
    intro t
    induction t with
    | zero => simp [greedyRounds]
    | succ t ih =>
      have hr1 := greedy_round_run (N := N) hm hB_pos hBkm
      simp only [greedyRounds, DetAlg.memorylessState_append, DetAlg.memorylessChoices_append,
        scheduleGain_append, hr1.1, hr1.2, ih.1, ih.2]
      exact ⟨trivial, by ring⟩
  have hgreedy_gain : (greedyAlg B m).gain 0 σ = k + 4 * k * r := by
    rw [greedyAlg, DetAlg.gain_ofMemoryless, DetAlg.memorylessChoices_append, scheduleGain_append,
      hg_phase1_s, hg_phase1_g, (hg_rounds r).2]
  -- Offline schedule on phase1 + r rounds
  have h0 : ValidState B 0 := validState_zero hB_pos.le
  have ho1a : ValidSchedule B 0 (List.replicate k m) (List.replicate k false) := by
    simpa using validSchedule_replicate_false h0 (List.replicate k m)
  have ho1as : scheduleState 0 (List.replicate k m) (List.replicate k false) = 0 := by
    simpa using scheduleState_replicate_false 0 (List.replicate k m)
  have ho1b := validSchedule_replicate_true_pos (B := B) (s := 0) (x := 1) N
    (by norm_num) (by linarith) (by linarith)
  have ho_phase1 : ValidSchedule B 0 phase1 (List.replicate k false ++ List.replicate N true) :=
    ho1a.append (by rw [ho1as]; exact ho1b.1)
  have ho_phase1_s : scheduleState 0 phase1
      (List.replicate k false ++ List.replicate N true) = B := by
    dsimp only [phase1]
    rw [scheduleState_append 0 (by simp), ho1as, ho1b.2]
    linarith
  have ho_rounds : ∀ t, ValidSchedule B B (greedyRounds m k N t) (offRoundsChoices k N t) ∧
      scheduleState B (greedyRounds m k N t) (offRoundsChoices k N t) = B ∧
      scheduleGain (offRoundsChoices k N t) = 4 * N * t := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, rfl, by simp [offRoundsChoices]⟩
      change ValidState B B
      exact validState_iff.mpr ⟨by linarith, le_rfl⟩
    | succ t ih =>
      have hr1 := off_round_run (m := m) (k := k) hB_pos hBN
      refine ⟨hr1.1.append (by rw [hr1.2.1]; exact ih.1), ?_, ?_⟩
      · rw [greedyRounds, offRoundsChoices,
          scheduleState_append B hr1.1.length_eq, hr1.2.1, ih.2.1]
      · simp only [offRoundsChoices, scheduleGain_append, hr1.2.2, ih.2.2]
        ring
  have hoff_valid : ValidSchedule B 0 σ
      ((List.replicate k false ++ List.replicate N true) ++ offRoundsChoices k N r) :=
    ho_phase1.append (by rw [ho_phase1_s]; exact (ho_rounds r).1)
  have hoff_gain : scheduleGain
      ((List.replicate k false ++ List.replicate N true) ++ offRoundsChoices k N r) =
      N + 4 * N * r := by
    simp only [scheduleGain_append, scheduleGain_replicate_false, scheduleGain_replicate_true,
      (ho_rounds r).2.2, zero_add]
  have hopt_ge : (N + 4 * N * r : ℕ) ≤ optGain B 0 σ :=
    hoff_gain ▸ scheduleGain_le_optGain hoff_valid
  have hbound := hβ σ hσ
  rw [hgreedy_gain] at hbound
  have hopt_cast : ((N : ℝ) + 4 * (N : ℝ) * (r : ℝ)) ≤ (optGain B 0 σ : ℝ) := by
    exact_mod_cast hopt_ge
  have hN_eq : (N : ℝ) = (k : ℝ) * m := by linarith
  have hhr : β + (k : ℝ) * c < (r : ℝ) * ((m - c) * (4 * (k : ℝ))) :=
    (div_lt_iff₀ hgap).mp hr
  have hbound' : ((k : ℝ) * m + 4 * ((k : ℝ) * m) * (r : ℝ)) - β ≤
      c * ((k : ℝ) + 4 * (k : ℝ) * (r : ℝ)) := by
    have h1 : ((k + 4 * k * r : ℕ) : ℝ) = (k : ℝ) + 4 * (k : ℝ) * (r : ℝ) := by push_cast; ring
    rw [h1] at hbound
    rw [hN_eq] at hopt_cast
    linarith
  have hkm_gt : (k : ℝ) * c < (k : ℝ) * m := by nlinarith
  have hexp1 : c * ((k : ℝ) + 4 * (k : ℝ) * (r : ℝ)) =
      (k : ℝ) * c + c * (4 * (k : ℝ) * (r : ℝ)) := by ring
  have hexp2 : (r : ℝ) * ((m - c) * (4 * (k : ℝ))) =
      4 * ((k : ℝ) * m) * (r : ℝ) - c * (4 * (k : ℝ) * (r : ℝ)) := by ring
  linarith

/-! ### Repaired Theorem 1b: unconditional `Ω(m)` lower bound for all real `1 ≤ m ≤ B` -/

private def altSeq (step : ℝ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => [step, -step] ++ altSeq step k

/-- Any algorithm (in particular `greedyAlg`) has competitive ratio at least `1` when `B ≥ 1`. -/
theorem competitive_ratio_ge_one {B m s₀ c : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hs₀ : ValidState B s₀) (μ : RandAlg B m) (hcomp : μ.IsCompetitiveFrom s₀ c) :
    1 ≤ c := by
  rcases hcomp with ⟨β, hβ⟩
  by_contra hlt
  push Not at hlt
  have hgap : 0 < 2 * (1 - c) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (β / (2 * (1 - c))) (β / 2))
  have hhn1 : β < (n : ℝ) * (2 * (1 - c)) :=
    (div_lt_iff₀ hgap).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have hhn2 : β < 2 * (n : ℝ) := by
    have : β / 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    linarith
  let step : ℝ := if s₀ ≤ 0 then 1 else -1
  have hstep_abs : |step| = 1 := by
    dsimp [step]
    split_ifs <;> norm_num
  have hstep_valid : ValidItem m step := ⟨by rw [hstep_abs], by rw [hstep_abs]; exact hm⟩
  have hpair_valid : ValidSeq m [step, -step] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hstep_valid
    · exact validItem_neg hstep_valid
  have hseq_valid : ∀ k, ValidSeq m (altSeq step k) := by
    intro k
    induction k with
    | zero => exact validSeq_nil m
    | succ k ih => exact validSeq_append.mpr ⟨hpair_valid, ih⟩
  have hseq_len : ∀ k, (altSeq step k).length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [altSeq, ih]; omega
  have hmid : ValidState B (s₀ + step) := by
    rw [validState_iff] at hs₀ ⊢
    dsimp [step]
    split_ifs <;> constructor <;> linarith
  have hopt_all : ∀ k, ValidSchedule B s₀ (altSeq step k) (List.replicate (2 * k) true) ∧
      scheduleState s₀ (altSeq step k) (List.replicate (2 * k) true) = s₀ := by
    intro k
    induction k with
    | zero => exact ⟨hs₀, rfl⟩
    | succ k ih =>
      have hrep : List.replicate (2 * (k + 1)) true =
          [true, true] ++ List.replicate (2 * k) true := by
        change List.replicate (2 * k + 2) true = true :: true :: List.replicate (2 * k) true
        simp [List.replicate_succ]
      rw [hrep]
      have hpair_sched : ValidSchedule B s₀ [step, -step] [true, true] := by
        refine ⟨hs₀, hmid, ?_⟩
        rw [validSchedule_nil_iff]
        simpa using hs₀
      have hpair_state : scheduleState s₀ [step, -step] [true, true] = s₀ := by
        simp
      refine ⟨hpair_sched.append (by rw [hpair_state]; exact ih.1), ?_⟩
      rw [altSeq, scheduleState_append s₀ (by simp), hpair_state, ih.2]
  have hopt_ge : 2 * n ≤ optGain B s₀ (altSeq step n) := by
    have := scheduleGain_le_optGain (hopt_all n).1
    rwa [scheduleGain_replicate_true] at this
  have hexp_le : μ.expectedGain s₀ (altSeq step n) ≤ (2 * n : ℝ) := by
    have := μ.expectedGain_le_length s₀ (altSeq step n)
    rw [hseq_len n] at this
    simpa [Nat.cast_mul] using this
  have hbound := hβ (altSeq step n) (hseq_valid n)
  have h2 : (2 * n : ℝ) ≤ (optGain B s₀ (altSeq step n) : ℝ) := by exact_mod_cast hopt_ge
  by_cases hc0 : 0 ≤ c
  · have h1 : c * μ.expectedGain s₀ (altSeq step n) ≤ c * (2 * n : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le hc0
    linarith
  · push Not at hc0
    have h1 : c * μ.expectedGain s₀ (altSeq step n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc0.le (μ.expectedGain_nonneg s₀ (altSeq step n))
    linarith

/-- Move greedy from any state `s ∈ [-B, B]` into `(B - 1, B]` using at most `⌈2B / m⌉`
valid positive items. -/
private theorem greedy_reach_top {B m s : ℝ} (hm : 1 ≤ m) (hmB : m ≤ B) (hs : ValidState B s) :
    ∃ σ : List ℝ, ValidSeq m σ ∧
      B - 1 < DetAlg.memorylessState (greedyRule B) s σ ∧
      DetAlg.memorylessState (greedyRule B) s σ ≤ B ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) s σ) ≤ Nat.ceil (2 * B / m) := by
  rw [validState_iff] at hs
  have hm0 : 0 < m := by linarith
  let q : ℕ := Nat.floor ((B - s) / m)
  have hq_nonneg : 0 ≤ (B - s) / m := div_nonneg (by linarith) hm0.le
  have hq_le : (q : ℝ) ≤ (B - s) / m := Nat.floor_le hq_nonneg
  have hq_lt : (B - s) / m < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqm_le : (q : ℝ) * m ≤ B - s := (le_div_iff₀ hm0).mp hq_le
  have hqm_gt : B - s < ((q : ℝ) + 1) * m := (div_lt_iff₀ hm0).mp hq_lt
  let r : ℝ := B - (s + (q : ℝ) * m)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
  have hr_lt : r < m := by dsimp [r]; linarith
  have hm_item : ValidItem m m := ⟨by rw [abs_of_pos hm0]; exact hm, by rw [abs_of_pos hm0]⟩
  have hq_run := greedy_accept_replicate_pos (B := B) (s := s) (x := m) q hm0.le hs.1
    (by linarith)
  by_cases hr1 : r < 1
  · refine ⟨List.replicate q m, validSeq_replicate q hm_item, ?_, ?_, ?_⟩
    · rw [hq_run.1]; dsimp [r] at hr1; linarith
    · rw [hq_run.1]; linarith
    · rw [hq_run.2]
      have h1 : (q : ℝ) ≤ 2 * B / m :=
        hq_le.trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  · push Not at hr1
    have hr_item : ValidItem m r := ⟨by rw [abs_of_nonneg (by linarith)]; exact hr1,
      by rw [abs_of_nonneg (by linarith)]; exact hr_lt.le⟩
    have hq_lt_div : (q : ℝ) < 2 * B / m := by
      have hpos : 0 < r := by linarith
      have h1 : (q : ℝ) * m < B - s := by dsimp [r] at hpos; linarith
      have h2 : (q : ℝ) < (B - s) / m := (lt_div_iff₀ hm0).mpr h1
      exact h2.trans_le (div_le_div_of_nonneg_right (by linarith) hm0.le)
    have hq1_le : q + 1 ≤ Nat.ceil (2 * B / m) := by
      have : q < Nat.ceil (2 * B / m) := Nat.lt_ceil.mpr hq_lt_div
      omega
    have hlast_fit : |s + (q : ℝ) * m + r| ≤ B := by
      have : s + (q : ℝ) * m + r = B := by dsimp [r]; ring
      rw [this, abs_of_pos (by linarith)]
    refine ⟨List.replicate q m ++ [r], validSeq_append.mpr ⟨validSeq_replicate q hm_item,
      validSeq_cons.mpr ⟨hr_item, validSeq_nil m⟩⟩, ?_, ?_, ?_⟩
    · rw [DetAlg.memorylessState_append, hq_run.1, DetAlg.memorylessState_cons,
        DetAlg.memorylessState_nil, greedyRule_eq_true_iff.mpr hlast_fit, stepState_true]
      dsimp [r]; linarith
    · rw [DetAlg.memorylessState_append, hq_run.1, DetAlg.memorylessState_cons,
        DetAlg.memorylessState_nil, greedyRule_eq_true_iff.mpr hlast_fit, stepState_true]
      dsimp [r]; linarith
    · rw [DetAlg.memorylessChoices_append, scheduleGain_append, hq_run.1, hq_run.2,
        DetAlg.memorylessChoices_cons, DetAlg.memorylessChoices_nil,
        greedyRule_eq_true_iff.mpr hlast_fit]
      simpa using hq1_le

/-- Symmetric version: move greedy from any state `s ∈ [-B, B]` into `[-B, -B + 1)` using at
most `⌈2B / m⌉` valid negative items. -/
private theorem greedy_reach_bot {B m s : ℝ} (hm : 1 ≤ m) (hmB : m ≤ B) (hs : ValidState B s) :
    ∃ σ : List ℝ, ValidSeq m σ ∧
      -B ≤ DetAlg.memorylessState (greedyRule B) s σ ∧
      DetAlg.memorylessState (greedyRule B) s σ < -B + 1 ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) s σ) ≤ Nat.ceil (2 * B / m) := by
  have hs' : ValidState B (-s) := validState_neg_iff.mpr hs
  obtain ⟨σ, hσ, hlo, hhi, hgain⟩ := greedy_reach_top hm hmB hs'
  have hsym : ∀ t (l : List ℝ),
      DetAlg.memorylessState (greedyRule B) (-t) (l.map Neg.neg) =
        -(DetAlg.memorylessState (greedyRule B) t l) ∧
      DetAlg.memorylessChoices (greedyRule B) (-t) (l.map Neg.neg) =
        DetAlg.memorylessChoices (greedyRule B) t l := by
    intro t l
    induction l generalizing t with
    | nil => simp
    | cons x l ih =>
      have hgr : greedyRule B (-t) (-x) = greedyRule B t x := by
        classical
        simp only [greedyRule]
        rw [show -t + -x = -(t + x) by ring, abs_neg]
      have hst : stepState (-t) (-x) (greedyRule B t x) =
          -(stepState t x (greedyRule B t x)) :=
        stepState_neg t x (greedyRule B t x)
      simp only [List.map_cons, DetAlg.memorylessState_cons, DetAlg.memorylessChoices_cons,
        hgr, hst]
      exact ⟨(ih _).1, congrArg _ (ih _).2⟩
  have h := hsym (-s) σ
  rw [neg_neg] at h
  refine ⟨σ.map Neg.neg, validSeq_map_neg hσ, ?_, ?_, ?_⟩
  · rw [h.1]; linarith
  · rw [h.1]; linarith
  · rw [h.2]; exact hgain

/-- **Theorem 1 (`\label{thm:greedy_lineary_cr}`, universal `Ω(m)` lower bound)**: for all
real `1 ≤ m ≤ B` and any valid initial state `s₀ ∈ [-B, B]`, if `greedyAlg B m` is
`c`-competitive from `s₀`, then `c ≥ max 1 (⌊2B - 1⌋₊ / ⌈2B / m⌉₊)`. -/
theorem greedy_competitive_ratio_lower_bound {B m s₀ c : ℝ}
    (hm : 1 ≤ m) (hmB : m ≤ B) (hs₀ : ValidState B s₀)
    (hcomp : (greedyAlg B m).IsCompetitiveFrom s₀ c) :
    1 ≤ c ∧ (Nat.floor (2 * B - 1) : ℝ) / (Nat.ceil (2 * B / m) : ℝ) ≤ c := by
  have hB1 : 1 ≤ B := hm.trans hmB
  have hc1 : 1 ≤ c := competitive_ratio_ge_one hB1 hm hs₀ (PMF.pure (greedyAlg B m))
    ((RandAlg.isCompetitiveFrom_pure_iff _ _ _).mpr hcomp)
  refine ⟨hc1, ?_⟩
  let L : ℕ := Nat.floor (2 * B - 1)
  let K : ℕ := Nat.ceil (2 * B / m)
  have hK_pos : (0 : ℝ) < K := by
    have : 0 < 2 * B / m := div_pos (by linarith) (by linarith)
    exact_mod_cast Nat.ceil_pos.mpr this
  rcases hcomp with ⟨β, hβ⟩
  by_contra hlt
  push Not at hlt
  have hgap : 0 < (L : ℝ) - c * (K : ℝ) := by
    have := (lt_div_iff₀ hK_pos).mp hlt
    linarith
  -- Phase 0: move greedy to top (B - 1, B], then send ⌊B - s₀⌋ copies of +1 for OFF
  obtain ⟨σ₀, hσ₀, htop_lo, htop_hi, htop_g⟩ := greedy_reach_top hm hmB hs₀
  let sG₀ := DetAlg.memorylessState (greedyRule B) s₀ σ₀
  have h1_item : ValidItem m 1 := ⟨by norm_num, by simpa using hm⟩
  let q₀ : ℕ := Nat.floor (B - s₀)
  have hq₀_le : (q₀ : ℝ) ≤ B - s₀ := Nat.floor_le (by rw [validState_iff] at hs₀; linarith)
  have hq₀_gt : B - s₀ < (q₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  let sO₀ : ℝ := s₀ + (q₀ : ℝ)
  have hsO₀_lo : B - 1 < sO₀ := by dsimp [sO₀]; linarith
  have hsO₀_hi : sO₀ ≤ B := by dsimp [sO₀]; linarith
  have hsO₀_valid : ValidState B sO₀ := abs_le.mpr ⟨by linarith, hsO₀_hi⟩
  -- Build r full phases starting from (sG ∈ (B-1, B], sO = sO₀)
  have hstep_iter : ∀ r : ℕ, ∃ σ : List ℝ, ∃ cs : List Bool,
      ValidSeq m σ ∧ ValidSchedule B sO₀ σ cs ∧
      scheduleGain cs = r * (2 * L) ∧
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) sG₀ σ) ≤ r * (2 * K) := by
    -- Stronger induction tracking final greedy state in (B-1, B] and final OFF state = sO₀
    suffices ∀ r : ℕ, ∃ σ : List ℝ, ∃ cs : List Bool,
        ValidSeq m σ ∧ ValidSchedule B sO₀ σ cs ∧
        scheduleState sO₀ σ cs = sO₀ ∧
        B - 1 < DetAlg.memorylessState (greedyRule B) sG₀ σ ∧
        DetAlg.memorylessState (greedyRule B) sG₀ σ ≤ B ∧
        scheduleGain cs = r * (2 * L) ∧
        scheduleGain (DetAlg.memorylessChoices (greedyRule B) sG₀ σ) ≤ r * (2 * K) by
      intro r
      obtain ⟨σ, cs, h1, h2, _, _, _, h6, h7⟩ := this r
      exact ⟨σ, cs, h1, h2, h6, h7⟩
    intro r
    induction r with
    | zero =>
      exact ⟨[], [], validSeq_nil m, hsO₀_valid, rfl, htop_lo, htop_hi, by simp, Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨σ, cs, hσ, hcs, hO_end, hG_lo, hG_hi, hO_gain, hG_gain⟩ := ih
      let sG := DetAlg.memorylessState (greedyRule B) sG₀ σ
      have hsG_valid : ValidState B sG := abs_le.mpr ⟨by linarith, hG_hi⟩
      -- Negative half-phase: move greedy to [-B, -B + 1), then L copies of -1
      obtain ⟨τ₁, hτ₁, hb_lo, hb_hi, hb_g⟩ := greedy_reach_bot hm hmB hsG_valid
      let sG1 := DetAlg.memorylessState (greedyRule B) sG τ₁
      have hsG1_valid : ValidState B sG1 := abs_le.mpr ⟨hb_lo, by linarith⟩
      have hg_rej1 := greedy_reject_replicate (B := B) (s := sG1) (x := -1) L
        (by rw [abs_of_neg (by linarith)]; linarith)
      have hL_le : (L : ℝ) ≤ 2 * B - 1 := Nat.floor_le (by linarith)
      have ho_neg := validSchedule_replicate_true_neg (B := B) (s := sO₀) (x := 1) L
        (by norm_num) (by linarith) hsO₀_hi
      -- Positive half-phase: move greedy to (B - 1, B], then L copies of +1
      obtain ⟨τ₂, hτ₂, ht_lo, ht_hi, ht_g⟩ := greedy_reach_top hm hmB hsG1_valid
      let sG2 := DetAlg.memorylessState (greedyRule B) sG1 τ₂
      have hg_rej2 := greedy_reject_replicate (B := B) (s := sG2) (x := 1) L
        (by rw [abs_of_pos (by linarith)]; linarith)
      have ho_pos := validSchedule_replicate_true_pos (B := B) (s := sO₀ - (L : ℝ) * 1) (x := 1) L
        (by norm_num) (by linarith) (by linarith)
      let roundσ := (τ₁ ++ List.replicate L (-1)) ++ (τ₂ ++ List.replicate L 1)
      let roundcs := (List.replicate τ₁.length false ++ List.replicate L true) ++
        (List.replicate τ₂.length false ++ List.replicate L true)
      have hround_seq : ValidSeq m roundσ := by
        rw [validSeq_append, validSeq_append, validSeq_append]
        exact ⟨⟨hτ₁, validSeq_replicate L (validItem_neg h1_item)⟩,
          ⟨hτ₂, validSeq_replicate L h1_item⟩⟩
      have hO_half1 : ValidSchedule B sO₀ (τ₁ ++ List.replicate L (-1))
          (List.replicate τ₁.length false ++ List.replicate L true) :=
        (validSchedule_replicate_false hsO₀_valid τ₁).append
          (by rw [scheduleState_replicate_false]; exact ho_neg.1)
      have hO_half1_s : scheduleState sO₀ (τ₁ ++ List.replicate L (-1))
          (List.replicate τ₁.length false ++ List.replicate L true) = sO₀ - (L : ℝ) * 1 := by
        rw [scheduleState_append sO₀ (by simp), scheduleState_replicate_false, ho_neg.2]
      have hO_mid_valid : ValidState B (sO₀ - (L : ℝ) * 1) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hO_half2 : ValidSchedule B (sO₀ - (L : ℝ) * 1) (τ₂ ++ List.replicate L 1)
          (List.replicate τ₂.length false ++ List.replicate L true) :=
        (validSchedule_replicate_false hO_mid_valid τ₂).append
          (by rw [scheduleState_replicate_false]; exact ho_pos.1)
      have hO_half2_s : scheduleState (sO₀ - (L : ℝ) * 1) (τ₂ ++ List.replicate L 1)
          (List.replicate τ₂.length false ++ List.replicate L true) = sO₀ := by
        rw [scheduleState_append _ (by simp), scheduleState_replicate_false, ho_pos.2]
        ring
      have hO_round : ValidSchedule B sO₀ roundσ roundcs :=
        hO_half1.append (by rw [hO_half1_s]; exact hO_half2)
      have hO_round_s : scheduleState sO₀ roundσ roundcs = sO₀ := by
        rw [scheduleState_append sO₀ (by simp), hO_half1_s, hO_half2_s]
      refine ⟨σ ++ roundσ, cs ++ roundcs, validSeq_append.mpr ⟨hσ, hround_seq⟩,
        hcs.append (by rw [hO_end]; exact hO_round), ?_, ?_, ?_, ?_, ?_⟩
      · rw [scheduleState_append sO₀ hcs.length_eq, hO_end, hO_round_s]
      · simp only [roundσ, DetAlg.memorylessState_append]
        change B - 1 < DetAlg.memorylessState (greedyRule B)
          (DetAlg.memorylessState (greedyRule B)
            (DetAlg.memorylessState (greedyRule B)
              (DetAlg.memorylessState (greedyRule B) sG τ₁) (List.replicate L (-1))) τ₂)
          (List.replicate L 1)
        rw [show DetAlg.memorylessState (greedyRule B) sG τ₁ = sG1 from rfl,
          hg_rej1.1, show DetAlg.memorylessState (greedyRule B) sG1 τ₂ = sG2 from rfl,
          hg_rej2.1]
        exact ht_lo
      · simp only [roundσ, DetAlg.memorylessState_append]
        change DetAlg.memorylessState (greedyRule B)
          (DetAlg.memorylessState (greedyRule B)
            (DetAlg.memorylessState (greedyRule B)
              (DetAlg.memorylessState (greedyRule B) sG τ₁) (List.replicate L (-1))) τ₂)
          (List.replicate L 1) ≤ B
        rw [show DetAlg.memorylessState (greedyRule B) sG τ₁ = sG1 from rfl,
          hg_rej1.1, show DetAlg.memorylessState (greedyRule B) sG1 τ₂ = sG2 from rfl,
          hg_rej2.1]
        exact ht_hi
      · simp only [roundcs, scheduleGain_append, scheduleGain_replicate_false,
          scheduleGain_replicate_true, hO_gain]
        ring
      · simp only [roundσ, DetAlg.memorylessChoices_append, scheduleGain_append,
          DetAlg.memorylessState_append]
        have hstep_g :
            scheduleGain (DetAlg.memorylessChoices (greedyRule B) sG τ₁) +
              scheduleGain (DetAlg.memorylessChoices (greedyRule B)
                (DetAlg.memorylessState (greedyRule B) sG τ₁) (List.replicate L (-1))) +
              (scheduleGain (DetAlg.memorylessChoices (greedyRule B)
                (DetAlg.memorylessState (greedyRule B)
                  (DetAlg.memorylessState (greedyRule B) sG τ₁) (List.replicate L (-1))) τ₂) +
              scheduleGain (DetAlg.memorylessChoices (greedyRule B)
                (DetAlg.memorylessState (greedyRule B)
                  (DetAlg.memorylessState (greedyRule B)
                    (DetAlg.memorylessState (greedyRule B) sG τ₁) (List.replicate L (-1))) τ₂)
                (List.replicate L 1))) ≤ 2 * K := by
          rw [show DetAlg.memorylessState (greedyRule B) sG τ₁ = sG1 from rfl,
            hg_rej1.1, hg_rej1.2,
            show DetAlg.memorylessState (greedyRule B) sG1 τ₂ = sG2 from rfl,
            hg_rej2.2]
          omega
        change scheduleGain (DetAlg.memorylessChoices (greedyRule B) sG₀ σ) + _ ≤ _
        linarith
  -- Choose r large enough to beat β + c * K
  obtain ⟨r, hr⟩ := exists_nat_gt ((β + c * (K : ℝ)) / (2 * ((L : ℝ) - c * (K : ℝ))))
  have h2gap : 0 < 2 * ((L : ℝ) - c * (K : ℝ)) := by linarith
  have hhr : β + c * (K : ℝ) < (r : ℝ) * (2 * ((L : ℝ) - c * (K : ℝ))) :=
    (div_lt_iff₀ h2gap).mp hr
  obtain ⟨σr, csr, hσr, hcsr, hOr_gain, hGr_gain⟩ := hstep_iter r
  let initσ := σ₀ ++ List.replicate q₀ 1
  let fullσ := initσ ++ σr
  have hfull_seq : ValidSeq m fullσ :=
    validSeq_append.mpr ⟨validSeq_append.mpr ⟨hσ₀, validSeq_replicate q₀ h1_item⟩, hσr⟩
  -- Greedy on initσ: rejects all q₀ copies of +1
  have hg_rej0 := greedy_reject_replicate (B := B) (s := sG₀) (x := 1) q₀
    (by rw [abs_of_pos (by linarith)]; linarith)
  have hfull_G : (greedyAlg B m).gain s₀ fullσ ≤ K + r * (2 * K) := by
    rw [greedyAlg, DetAlg.gain_ofMemoryless, DetAlg.memorylessChoices_append,
      DetAlg.memorylessChoices_append, DetAlg.memorylessState_append,
      scheduleGain_append, scheduleGain_append]
    change scheduleGain (DetAlg.memorylessChoices (greedyRule B) s₀ σ₀) +
      scheduleGain (DetAlg.memorylessChoices (greedyRule B) sG₀ (List.replicate q₀ 1)) +
      scheduleGain (DetAlg.memorylessChoices (greedyRule B)
        (DetAlg.memorylessState (greedyRule B) sG₀ (List.replicate q₀ 1)) σr) ≤ _
    rw [hg_rej0.1, hg_rej0.2]
    omega
  -- OFF on initσ + σr
  have ho_init1 := validSchedule_replicate_false hs₀ σ₀
  have ho_init2 := validSchedule_replicate_true_pos (B := B) (s := s₀) (x := 1) q₀
    (by norm_num) (by rw [validState_iff] at hs₀; linarith) (by linarith)
  have ho_init : ValidSchedule B s₀ initσ
      (List.replicate σ₀.length false ++ List.replicate q₀ true) :=
    ho_init1.append (by rw [scheduleState_replicate_false]; exact ho_init2.1)
  have ho_init_s : scheduleState s₀ initσ
      (List.replicate σ₀.length false ++ List.replicate q₀ true) = sO₀ := by
    rw [scheduleState_append s₀ (by simp), scheduleState_replicate_false, ho_init2.2]
    dsimp [sO₀]; ring
  have hfull_O := ho_init.append (by rw [ho_init_s]; exact hcsr)
  have hfull_O_gain : r * (2 * L) ≤ optGain B s₀ fullσ := by
    have h1 : scheduleGain ((List.replicate σ₀.length false ++ List.replicate q₀ true) ++ csr) ≤
        optGain B s₀ fullσ := scheduleGain_le_optGain hfull_O
    simp only [scheduleGain_append, scheduleGain_replicate_false, scheduleGain_replicate_true,
      hOr_gain, zero_add] at h1
    omega
  have hbound := hβ fullσ hfull_seq
  have hO_cast : ((r : ℝ) * (2 * (L : ℝ))) ≤ (optGain B s₀ fullσ : ℝ) := by
    exact_mod_cast hfull_O_gain
  have hG_cast : ((greedyAlg B m).gain s₀ fullσ : ℝ) ≤ (K : ℝ) + (r : ℝ) * (2 * (K : ℝ)) := by
    exact_mod_cast hfull_G
  have hbound' : (r : ℝ) * (2 * (L : ℝ)) - β ≤ c * ((K : ℝ) + (r : ℝ) * (2 * (K : ℝ))) :=
    le_trans (by linarith) (hbound.trans (mul_le_mul_of_nonneg_left hG_cast (by linarith)))
  nlinarith

/-- Explicit `Ω(m)` corollary of `greedy_competitive_ratio_lower_bound`: for all real `B ≥ 2`,
`1 ≤ m ≤ B`, and any valid initial state `s₀ ∈ [-B, B]`, greedy's competitive ratio is at least
`m / 3`. -/
theorem greedy_competitive_ratio_ge_m_div_three {B m s₀ c : ℝ}
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hmB : m ≤ B) (hs₀ : ValidState B s₀)
    (hcomp : (greedyAlg B m).IsCompetitiveFrom s₀ c) :
    m / 3 ≤ c := by
  have hlb := (greedy_competitive_ratio_lower_bound hm hmB hs₀ hcomp).2
  have hm0 : 0 < m := by linarith
  have hL : B ≤ (Nat.floor (2 * B - 1) : ℝ) := by
    have : 2 * B - 1 < (Nat.floor (2 * B - 1) : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hK_pos : (0 : ℝ) < (Nat.ceil (2 * B / m) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos (by linarith) hm0)
  have hK : (Nat.ceil (2 * B / m) : ℝ) ≤ 3 * B / m := by
    have h1 : (Nat.ceil (2 * B / m) : ℝ) < 2 * B / m + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hm0.le)
    have h2 : (1 : ℝ) ≤ B / m := (one_le_div hm0).mpr hmB
    have h3 : 2 * B / m + B / m = 3 * B / m := by ring
    linarith
  have hratio : m / 3 ≤ (Nat.floor (2 * B - 1) : ℝ) / (Nat.ceil (2 * B / m) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hK_pos]
    have hmul : m * (Nat.ceil (2 * B / m) : ℝ) ≤ 3 * B := by
      calc m * (Nat.ceil (2 * B / m) : ℝ) ≤ m * (3 * B / m) :=
            mul_le_mul_of_nonneg_left hK hm0.le
        _ = 3 * B := by field_simp
    linarith
  exact hratio.trans hlb

end Papers.arxiv_2604_08205
