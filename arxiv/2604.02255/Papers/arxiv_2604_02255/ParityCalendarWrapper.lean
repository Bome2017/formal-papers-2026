module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_02255.«ChannelZeroError»
public import «Papers».arxiv_2604_02255.«BanditChannel»
public import «Papers».arxiv_2604_02255.«MeasurableTraces»

/-!
# Scheme 2 Public Parity Schedule Wrapper on $C_6$

This module formalizes Section 4.2 and Appendix B of Merve Karakas, Osama Hanna, Lin F. Yang, and
Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"*, `arXiv:2604.02255v1`:

1. **Alternating parity schedule on $C_6$ (`activeParitySet`, `calendarSlot`, `calendarStopTime`)**:
   In 0-indexed physical slot `t : ℕ` (1-indexed slot `t + 1`), the public schedule alternates
   between $\mathcal{S}_{\mathrm{even}} = \{0, 2, 4\}$ (when `t % 2 = 0`) and
   $\mathcal{S}_{\mathrm{odd}} = \{1, 3, 5\}$ (when `t % 2 = 1`), decoding each transmitted arm in
   a single channel use via `parityDecode`.
2. **Counted-slot recurrence & exact stopping-time formula (`eq:C6-calendar-bound`)**:
   For an arm request sequence $(a_0, a_1, \dots)$ in $\mathrm{Fin}\,6$, the $i$-th request is
   served at slot `calendarSlot aSeq i`, yielding the exact physical stopping time
   $$\tau = \tau_{\mathrm{clean}} + \mathbf{1}_{\{p_1 = O\}}
     + \sum_{i=2}^{\tau_{\mathrm{clean}}} \mathbf{1}_{\{p_i = p_{i-1}\}}
     \le 2\tau_{\mathrm{clean}}.$$
3. **Adapted subsequence coupling & Proposition 3
   (`isDeltaCorrectActuation_scheme2ParityProtocol`)**:
   Under `typewriterChannel 6 ε _ _` with `ε ∈ (0, 1)`, the physical counted slots form an adapted
   strictly increasing sequence (`measurePreserving_subseq_infinitePi`), so `scheme2ParityProtocol`
   simulates any `δ`-correct clean BAI algorithm with identical error probability and
   instance-dependent multiplicative slowdown in $[1, 2]$.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Public Parity Schedule & Counted-Slot Recurrence on $C_6$ -/

section ParitySchedule

/-- Active independent set on $C_6$ at 0-indexed physical slot `t`:
`evenParitySet = {0, 2, 4}` for even `t` (1-indexed odd slots) and `oddParitySet = {1, 3, 5}`
for odd `t` (1-indexed even slots). -/
def activeParitySet (t : ℕ) : Finset (Fin 6) :=
  if t % 2 = 0 then evenParitySet else oddParitySet

/-- Default admissible arm in `activeParitySet t` transmitted during uncounted wait slots. -/
def calendarDefaultArm (t : ℕ) : Fin 6 :=
  if t % 2 = 0 then 0 else 1

/-- Membership in `activeParitySet t` is equivalent to parity matching `t % 2`. -/
lemma mem_activeParitySet_iff (t : ℕ) (a : Fin 6) :
    a ∈ activeParitySet t ↔ a.val % 2 = t % 2 := by
  dsimp only [activeParitySet]
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;>
    simp only [ht, ↓reduceIte, one_ne_zero] <;>
    fin_cases a <;> decide

/-- `calendarDefaultArm t` always belongs to `activeParitySet t`. -/
lemma calendarDefaultArm_mem_activeParitySet (t : ℕ) :
    calendarDefaultArm t ∈ activeParitySet t := by
  rw [mem_activeParitySet_iff]
  dsimp only [calendarDefaultArm]
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> simp [ht]

/-- Single-use zero-error decoding under `activeParitySet t` on the $C_6$ typewriter channel
(`Lemma \ref{lem:oneuse-indset}`). -/
lemma parityDecode_activeParitySet_eq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (t : ℕ)
    {x y : Fin 6} (hx : x ∈ activeParitySet t)
    (hy : y ∈ outputSupport (typewriterChannel 6 ε hε₀.le hε₁.le) x) :
    parityDecode (activeParitySet t) y = x := by
  have hS : activeParitySet t = evenParitySet ∨ activeParitySet t = oddParitySet := by
    dsimp only [activeParitySet]
    split_ifs <;> simp
  exact parityDecode_eq_of_mem_outputSupport hε₀ hε₁ hS hx hy

/-- 0-indexed physical slot at which the `i`-th clean arm request `aSeq i` is served under the
alternating parity schedule (`Appendix B`, equations for $t_1$ and $t_i$). -/
def calendarSlot (aSeq : ℕ → Fin 6) : ℕ → ℕ
  | 0 => (aSeq 0).val % 2
  | i + 1 =>
    calendarSlot aSeq i + 1 +
      if (aSeq (i + 1)).val % 2 = (aSeq i).val % 2 then 1 else 0

/-- Parity invariant: at slot `calendarSlot aSeq i`, the active schedule parity matches `aSeq i`. -/
lemma calendarSlot_mod_two (aSeq : ℕ → Fin 6) (i : ℕ) :
    calendarSlot aSeq i % 2 = (aSeq i).val % 2 := by
  induction i with
  | zero =>
    dsimp only [calendarSlot]
    have hlt : (aSeq 0).val % 2 < 2 := Nat.mod_lt _ (by omega)
    exact Nat.mod_eq_of_lt hlt
  | succ i ih =>
    dsimp only [calendarSlot]
    have h0 : (aSeq i).val % 2 = 0 ∨ (aSeq i).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have h1 : (aSeq (i + 1)).val % 2 = 0 ∨ (aSeq (i + 1)).val % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one _
    split_ifs with hp <;> omega

/-- At `calendarSlot aSeq i`, the requested arm `aSeq i` belongs to `activeParitySet`. -/
lemma calendarSlot_mem_activeParitySet (aSeq : ℕ → Fin 6) (i : ℕ) :
    aSeq i ∈ activeParitySet (calendarSlot aSeq i) := by
  rw [mem_activeParitySet_iff, calendarSlot_mod_two]

/-- `calendarSlot aSeq` is strictly increasing in the virtual step `i`. -/
lemma calendarSlot_strictMono (aSeq : ℕ → Fin 6) : StrictMono (calendarSlot aSeq) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  dsimp only [calendarSlot]
  omega

/-- Closed-form sum expansion for `calendarSlot aSeq i + 1` (1-indexed service time $t_{i+1}$). -/
lemma calendarSlot_succ_eq_sum (aSeq : ℕ → Fin 6) (i : ℕ) :
    calendarSlot aSeq i + 1 =
      (i + 1) + (if (aSeq 0).val % 2 = 1 then 1 else 0) +
        ∑ j ∈ Finset.range i, (if (aSeq (j + 1)).val % 2 = (aSeq j).val % 2 then 1 else 0) := by
  induction i with
  | zero =>
    dsimp only [calendarSlot]
    rw [Finset.range_zero, Finset.sum_empty]
    have h0 : (aSeq 0).val % 2 = 0 ∨ (aSeq 0).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases h0 with h | h <;> simp [h]
  | succ i ih =>
    rw [Finset.sum_range_succ, calendarSlot]
    omega

/-- Physical stopping time of Scheme 2 after `m` clean pulls. -/
def calendarStopTime (aSeq : ℕ → Fin 6) : ℕ → ℕ
  | 0 => 0
  | m + 1 => calendarSlot aSeq m + 1

/-- Exact parity-transition formula for `calendarStopTime`. -/
theorem calendarStopTime_eq_sum (aSeq : ℕ → Fin 6) {m : ℕ} (hm : 1 ≤ m) :
    calendarStopTime aSeq m =
      m + (if aSeq 0 ∈ oddParitySet then 1 else 0) +
        ∑ j ∈ Finset.range (m - 1),
          (if (aSeq (j + 1) ∈ evenParitySet ↔ aSeq j ∈ evenParitySet) then 1 else 0) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [calendarStopTime, Nat.succ_sub_one, calendarSlot_succ_eq_sum]
    have h0 : aSeq 0 ∈ oddParitySet ↔ (aSeq 0).val % 2 = 1 := by
      have h := mem_activeParitySet_iff 1 (aSeq 0)
      simpa [activeParitySet] using h
    have hj : ∀ j : ℕ,
        (aSeq (j + 1) ∈ evenParitySet ↔ aSeq j ∈ evenParitySet) ↔
          (aSeq (j + 1)).val % 2 = (aSeq j).val % 2 := by
      intro j
      have h1 : aSeq (j + 1) ∈ evenParitySet ↔ (aSeq (j + 1)).val % 2 = 0 := by
        simpa [activeParitySet] using mem_activeParitySet_iff 0 (aSeq (j + 1))
      have h2 : aSeq j ∈ evenParitySet ↔ (aSeq j).val % 2 = 0 := by
        simpa [activeParitySet] using mem_activeParitySet_iff 0 (aSeq j)
      have hm1 := Nat.mod_two_eq_zero_or_one (aSeq (j + 1)).val
      have hm2 := Nat.mod_two_eq_zero_or_one (aSeq j).val
      rw [h1, h2]
      omega
    simp only [h0, hj]

/-- Worst-case factor-2 upper bound `calendarStopTime aSeq m ≤ 2 * m`. -/
theorem calendarStopTime_le_two_mul (aSeq : ℕ → Fin 6) (m : ℕ) :
    calendarStopTime aSeq m ≤ 2 * m := by
  cases m with
  | zero => simp [calendarStopTime]
  | succ k =>
    rw [calendarStopTime, calendarSlot_succ_eq_sum]
    have hsum : ∑ j ∈ Finset.range k,
        (if (aSeq (j + 1)).val % 2 = (aSeq j).val % 2 then 1 else 0) ≤ k := by
      calc
        ∑ j ∈ Finset.range k, (if (aSeq (j + 1)).val % 2 = (aSeq j).val % 2 then 1 else 0)
            ≤ ∑ _j ∈ Finset.range k, 1 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs <;> omega
        _ = k := by simp
    split_ifs <;> omega

end ParitySchedule

/-! ### 2. Scheme 2 Parity Wrapper Protocol & Counted-Slot Coupling -/

section Scheme2ParityWrapper

/-- Reconstruct the current virtual clean step count and virtual clean history by scanning the
physical actuation history `h : Fin t → Fin 6 × ℝ` against the public parity schedule. -/
def parityScanState {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) :
    ∀ t : ℕ, (Fin t → Fin 6 × ℝ) → Σ i : ℕ, Fin i → Fin 6 × ℝ
  | 0, _ => ⟨0, Fin.elim0⟩
  | t + 1, h =>
    let st := parityScanState alg u t (fun s : Fin t ↦ h s.castSucc)
    match alg.decide st.1 u st.2 with
    | Sum.inl a =>
      if a ∈ activeParitySet t then
        ⟨st.1 + 1, Fin.snoc st.2 (a, (h (Fin.last t)).2)⟩
      else st
    | Sum.inr _ => st

private lemma parityScanState_fst_le {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) :
    ∀ (t : ℕ) (h : Fin t → Fin 6 × ℝ), (parityScanState alg u t h).1 ≤ t
  | 0, _ => le_rfl
  | t + 1, h => by
    dsimp only [parityScanState]
    have ih := parityScanState_fst_le alg u t (fun s : Fin t ↦ h s.castSucc)
    cases alg.decide (parityScanState alg u t (fun s : Fin t ↦ h s.castSucc)).1 u
      (parityScanState alg u t (fun s : Fin t ↦ h s.castSucc)).2 with
    | inr _ => exact Nat.le_succ_of_le ih
    | inl a =>
      dsimp only
      split_ifs
      · exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih

/-- Scheme 2 public parity schedule actuation protocol on $C_6$.
At slot `t`, the learner transmits the virtual clean algorithm's requested arm `a` if
`a ∈ activeParitySet t`, and otherwise transmits `calendarDefaultArm t ∈ activeParitySet t`
(an uncounted wait slot); the agent decodes via `parityDecode (activeParitySet t)`. -/
def scheme2ParityProtocol {U : Type*} (alg : CleanBAIAlgorithm 6 U) : ActuationProtocol 6 U where
  learner t u h :=
    let st := parityScanState alg u t h
    match alg.decide st.1 u st.2 with
    | Sum.inl a => Sum.inl (if a ∈ activeParitySet t then a else calendarDefaultArm t)
    | Sum.inr aHat => Sum.inr aHat
  agent t y := parityDecode (activeParitySet t) (y (Fin.last t))

private lemma measurableSingletonClass_sum_fin6 :
    MeasurableSingletonClass (Fin 6 ⊕ Fin 6) := by
  refine ⟨fun x ↦ ?_⟩
  rw [measurableSet_sum_iff]
  constructor <;> simp

private lemma measurable_piecewise_finite {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {g : α → ι} (hg : Measurable g) {h : ι → α → β} (hh : ∀ d : ι, Measurable (h d)) :
    Measurable (fun x : α ↦ h (g x) x) := by
  intro S hS
  have hpre : (fun x : α ↦ h (g x) x) ⁻¹' S =
      ⋃ d : ι, (g ⁻¹' {d} ∩ (h d) ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨g x, rfl, hx⟩, fun ⟨d, hd, hx⟩ ↦ hd ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun d ↦
    (hg (measurableSet_singleton d)).inter ((hh d) hS)

private def parityScanHistFixed {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) :
    ∀ (t i : ℕ), (Fin t → Fin 6 × ℝ) → (Fin i → Fin 6 × ℝ)
  | 0, 0, _ => Fin.elim0
  | 0, _ + 1, _ => fun _ ↦ (0, 0)
  | t + 1, i, h =>
    let hPrev : Fin t → Fin 6 × ℝ := fun s ↦ h s.castSucc
    let st := parityScanState alg u t hPrev
    match alg.decide st.1 u st.2 with
    | Sum.inl a =>
      if a ∈ activeParitySet t then
        if hi : st.1 + 1 = i then
          hi ▸ Fin.snoc st.2 (a, (h (Fin.last t)).2)
        else fun _ ↦ (0, 0)
      else parityScanHistFixed alg u t i hPrev
    | Sum.inr _ => parityScanHistFixed alg u t i hPrev

private lemma parityScanHistFixed_eq {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) :
    ∀ (t : ℕ) (h : Fin t → Fin 6 × ℝ),
      parityScanHistFixed alg u t (parityScanState alg u t h).1 h =
        (parityScanState alg u t h).2
  | 0, _ => rfl
  | t + 1, h => by
    cases hdec : alg.decide (parityScanState alg u t (fun s ↦ h s.castSucc)).1 u
      (parityScanState alg u t (fun s ↦ h s.castSucc)).2 with
    | inr _ =>
      have hst_eq : parityScanState alg u (t + 1) h =
          parityScanState alg u t (fun s ↦ h s.castSucc) := by
        dsimp only [parityScanState]
        rw [hdec]
      rw [hst_eq]
      dsimp only [parityScanHistFixed]
      rw [hdec]
      exact parityScanHistFixed_eq alg u t (fun s ↦ h s.castSucc)
    | inl a =>
      by_cases ha : a ∈ activeParitySet t
      · have hst_eq : parityScanState alg u (t + 1) h =
            ⟨(parityScanState alg u t (fun s ↦ h s.castSucc)).1 + 1,
              Fin.snoc (parityScanState alg u t (fun s ↦ h s.castSucc)).snd
                (a, (h (Fin.last t)).2)⟩ := by
          dsimp only [parityScanState]
          rw [hdec]
          simp [ha]
        rw [hst_eq]
        dsimp only [parityScanHistFixed]
        rw [hdec]
        simp [ha]
      · have hst_eq : parityScanState alg u (t + 1) h =
            parityScanState alg u t (fun s ↦ h s.castSucc) := by
          dsimp only [parityScanState]
          rw [hdec]
          simp [ha]
        rw [hst_eq]
        dsimp only [parityScanHistFixed]
        rw [hdec]
        simp only [ha, ↓reduceIte]
        exact parityScanHistFixed_eq alg u t (fun s ↦ h s.castSucc)

private lemma measurable_parityScan {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm 6 U} (halg : IsMeasurableCleanAlg alg) (t : ℕ) :
    Measurable (fun p : U × (Fin t → Fin 6 × ℝ) ↦
      (⟨(parityScanState alg p.1 t p.2).1,
        Nat.lt_succ_of_le (parityScanState_fst_le alg p.1 t p.2)⟩ : Fin (t + 1))) ∧
    ∀ i : ℕ, Measurable (fun p : U × (Fin t → Fin 6 × ℝ) ↦
      parityScanHistFixed alg p.1 t i p.2) := by
  have := measurableSingletonClass_sum_fin6
  induction t with
  | zero =>
    let zConst : U × (Fin 0 → Fin 6 × ℝ) → Fin 1 := fun _ ↦ 0
    refine ⟨(measurable_const : Measurable zConst), fun i ↦ ?_⟩
    cases i <;> exact measurable_const
  | succ t ih =>
    obtain ⟨ih_cnt, ih_hist⟩ := ih
    let prevProj : U × (Fin (t + 1) → Fin 6 × ℝ) → U × (Fin t → Fin 6 × ℝ) :=
      fun p ↦ (p.1, fun s ↦ p.2 s.castSucc)
    have hprev_meas : Measurable prevProj :=
      measurable_fst.prodMk
        (Measurable.of_eval fun s ↦ (measurable_pi_apply s.castSucc).comp measurable_snd)
    let prevCnt : U × (Fin (t + 1) → Fin 6 × ℝ) → Fin (t + 1) := fun p ↦
      ⟨(parityScanState alg p.1 t (fun s ↦ p.2 s.castSucc)).1,
        Nat.lt_succ_of_le (parityScanState_fst_le alg p.1 t _)⟩
    have hprevCnt_meas : Measurable prevCnt := ih_cnt.comp hprev_meas
    let decByK : Fin (t + 1) → U × (Fin (t + 1) → Fin 6 × ℝ) → Fin 6 ⊕ Fin 6 := fun k p ↦
      alg.decide k.val p.1 (parityScanHistFixed alg p.1 t k.val (fun s ↦ p.2 s.castSucc))
    have hprevDec_meas : Measurable (fun p ↦ decByK (prevCnt p) p) := by
      refine measurable_piecewise_finite hprevCnt_meas fun k ↦ ?_
      exact (halg k.val).comp (measurable_fst.prodMk ((ih_hist k.val).comp hprev_meas))
    let disp : U × (Fin (t + 1) → Fin 6 × ℝ) → Fin (t + 1) × (Fin 6 ⊕ Fin 6) :=
      fun p ↦ (prevCnt p, decByK (prevCnt p) p)
    have hdisp_meas : Measurable disp := hprevCnt_meas.prodMk hprevDec_meas
    refine ⟨?_, fun i ↦ ?_⟩
    · let stepCnt : Fin (t + 1) × (Fin 6 ⊕ Fin 6) →
          U × (Fin (t + 1) → Fin 6 × ℝ) → Fin (t + 2) := fun d _ ↦
        match d.2 with
        | Sum.inl a =>
          if a ∈ activeParitySet t then ⟨d.1.val + 1, by omega⟩
          else ⟨d.1.val, by omega⟩
        | Sum.inr _ => ⟨d.1.val, by omega⟩
      have heq_cnt :
          (fun p : U × (Fin (t + 1) → Fin 6 × ℝ) ↦
            (⟨(parityScanState alg p.1 (t + 1) p.2).1,
              Nat.lt_succ_of_le (parityScanState_fst_le alg p.1 (t + 1) p.2)⟩ : Fin (t + 2))) =
          fun p ↦ stepCnt (disp p) p := by
        funext p
        apply Fin.ext
        dsimp only [stepCnt, disp, prevCnt, decByK, parityScanState]
        rw [parityScanHistFixed_eq]
        cases alg.decide (parityScanState alg p.1 t (fun s ↦ p.2 s.castSucc)).1 p.1
          (parityScanState alg p.1 t (fun s ↦ p.2 s.castSucc)).2 with
        | inr _ => rfl
        | inl a =>
          by_cases ha : a ∈ activeParitySet t <;> simp [ha]
      rw [heq_cnt]
      exact measurable_piecewise_finite hdisp_meas fun _ ↦ measurable_const
    · let stepHist : Fin (t + 1) × (Fin 6 ⊕ Fin 6) →
          U × (Fin (t + 1) → Fin 6 × ℝ) → Fin i → Fin 6 × ℝ := fun d p ↦
        match d.2 with
        | Sum.inl a =>
          if a ∈ activeParitySet t then
            if hi : d.1.val + 1 = i then
              hi ▸ Fin.snoc (parityScanHistFixed alg p.1 t d.1.val (fun s ↦ p.2 s.castSucc))
                (a, (p.2 (Fin.last t)).2)
            else fun _ ↦ (0, 0)
          else parityScanHistFixed alg p.1 t i (fun s ↦ p.2 s.castSucc)
        | Sum.inr _ => parityScanHistFixed alg p.1 t i (fun s ↦ p.2 s.castSucc)
      have heq_hist :
          (fun p : U × (Fin (t + 1) → Fin 6 × ℝ) ↦ parityScanHistFixed alg p.1 (t + 1) i p.2) =
          fun p ↦ stepHist (disp p) p := by
        funext p
        dsimp only [stepHist, disp, prevCnt, decByK, parityScanHistFixed]
        rw [parityScanHistFixed_eq]
      rw [heq_hist]
      refine measurable_piecewise_finite hdisp_meas fun d ↦ ?_
      dsimp only [stepHist]
      cases d.2 with
      | inr _ => exact (ih_hist i).comp hprev_meas
      | inl a =>
        by_cases ha : a ∈ activeParitySet t
        · simp only [ha, ↓reduceIte]
          by_cases hi : d.1.val + 1 = i
          · simp only [hi, ↓reduceDIte]
            subst hi
            have hsnoc : Measurable (fun p : U × (Fin (t + 1) → Fin 6 × ℝ) ↦
                Fin.snoc (α := fun _ ↦ Fin 6 × ℝ)
                  (parityScanHistFixed alg p.1 t d.1.val (fun s ↦ p.2 s.castSucc))
                  (a, (p.2 (Fin.last t)).2)) :=
              (measurable_snoc_history d.1.val).comp
                (((ih_hist d.1.val).comp hprev_meas).prodMk
                  (measurable_const.prodMk
                    (measurable_snd.comp ((measurable_pi_apply (Fin.last t)).comp measurable_snd))))
            exact hsnoc
          · simp only [hi, ↓reduceDIte]
            exact measurable_const
        · simp only [ha, ↓reduceIte]
          exact (ih_hist i).comp hprev_meas

/-- `scheme2ParityProtocol` is measurable whenever `alg` is measurable. -/
lemma isMeasurableProtocol_scheme2ParityProtocol {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm 6 U} (halg : IsMeasurableCleanAlg alg) :
    IsMeasurableProtocol (scheme2ParityProtocol alg) := by
  have := measurableSingletonClass_sum_fin6
  intro t
  obtain ⟨hcnt, hhist⟩ := measurable_parityScan halg t
  let post : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 :=
    Sum.elim (fun a ↦ Sum.inl (if a ∈ activeParitySet t then a else calendarDefaultArm t)) Sum.inr
  let cntT : U × (Fin t → Fin 6 × ℝ) → Fin (t + 1) := fun p ↦
    ⟨(parityScanState alg p.1 t p.2).1,
      Nat.lt_succ_of_le (parityScanState_fst_le alg p.1 t p.2)⟩
  let lrnByK : Fin (t + 1) → U × (Fin t → Fin 6 × ℝ) → Fin 6 ⊕ Fin 6 := fun k p ↦
    post (alg.decide k.val p.1 (parityScanHistFixed alg p.1 t k.val p.2))
  have heq : (fun p : U × (Fin t → Fin 6 × ℝ) ↦ (scheme2ParityProtocol alg).learner t p.1 p.2) =
      fun p ↦ lrnByK (cntT p) p := by
    funext p
    dsimp only [scheme2ParityProtocol, lrnByK, cntT, post]
    rw [parityScanHistFixed_eq]
    cases alg.decide (parityScanState alg p.1 t p.2).1 p.1 (parityScanState alg p.1 t p.2).2 <;>
      rfl
  rw [heq]
  refine measurable_piecewise_finite hcnt fun k ↦ ?_
  exact (measurable_of_fintype_domain post).comp
    ((halg k.val).comp (measurable_fst.prodMk (hhist k.val)))

/-- Auxiliary predicate: at physical slot `t`, given
`actuationTrace (scheme2ParityProtocol alg) u ω t`, the learner is continuing with a requested arm
`a ∉ activeParitySet t` (so `t` is a wait slot and `t + 1` is the counted slot). -/
def isWaitBeforeCounted {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) (t : ℕ) : Bool :=
  match actuationTrace (scheme2ParityProtocol alg) u ω t with
  | none => false
  | some (hT, _) =>
    let st := parityScanState alg u t hT
    match alg.decide st.1 u st.2 with
    | Sum.inl a => decide (a ∉ activeParitySet t)
    | Sum.inr _ => false

/-- Paired physical start slot and counted slot `(t_start, t_cnt)` for virtual step `s : ℕ`. -/
def countedSlotPair {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) (ω : ActuationOmega 6) :
    ℕ → ℕ × ℕ
  | 0 => (0, if isWaitBeforeCounted alg u ω 0 then 1 else 0)
  | s + 1 =>
    let tStart := (countedSlotPair alg u ω s).2 + 1
    (tStart, if isWaitBeforeCounted alg u ω tStart then tStart + 1 else tStart)

/-- Physical start slot of virtual step `s` under `scheme2ParityProtocol`. -/
def prevCountedEnd {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) (ω : ActuationOmega 6)
    (s : ℕ) : ℕ :=
  (countedSlotPair alg u ω s).1

/-- Physical slot at which the `s`-th counted reward is observed under `scheme2ParityProtocol`. -/
def countedSlot {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U) (ω : ActuationOmega 6)
    (s : ℕ) : ℕ :=
  (countedSlotPair alg u ω s).2

lemma prevCountedEnd_zero {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) : prevCountedEnd alg u ω 0 = 0 := rfl

lemma prevCountedEnd_succ {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) (s : ℕ) :
    prevCountedEnd alg u ω (s + 1) = countedSlot alg u ω s + 1 := rfl

lemma prevCountedEnd_le_countedSlot {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) (s : ℕ) :
    prevCountedEnd alg u ω s ≤ countedSlot alg u ω s := by
  cases s <;> dsimp only [prevCountedEnd, countedSlot, countedSlotPair] <;> split_ifs <;> omega

lemma countedSlot_strictMono {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) : StrictMono (countedSlot alg u ω) := by
  refine strictMono_nat_of_lt_succ fun s ↦ ?_
  have h1 : countedSlot alg u ω s < prevCountedEnd alg u ω (s + 1) := by
    rw [prevCountedEnd_succ]; omega
  exact lt_of_lt_of_le h1 (prevCountedEnd_le_countedSlot alg u ω (s + 1))

private def actuationTracePrefix {U : Type*} (P : ActuationProtocol 6 U) (u : U) :
    ∀ (t : ℕ), (Fin t → ActuationStep 6) →
      Option ((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6))
  | 0, _ => some (Fin.elim0, Fin.elim0)
  | t + 1, ωPref =>
    match actuationTracePrefix P u t (fun s : Fin t ↦ ωPref s.castSucc) with
    | none => none
    | some (h, y) =>
      match P.learner t u h with
      | Sum.inl cmd =>
        let y' := Fin.snoc (α := fun _ ↦ Fin 6) y ((ωPref (Fin.last t)).1 cmd)
        some (Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) h
          (cmd, (ωPref (Fin.last t)).2 (P.agent t y')), y')
      | Sum.inr _ => none

private lemma actuationTrace_eq_prefix {U : Type*} (P : ActuationProtocol 6 U) (u : U)
    (ω : ActuationOmega 6) :
    ∀ t : ℕ, actuationTrace P u ω t = actuationTracePrefix P u t (prefixProj t ω)
  | 0 => rfl
  | t + 1 => by
    have hpref : (fun s : Fin t ↦ prefixProj (t + 1) ω s.castSucc) = prefixProj t ω := rfl
    rw [actuationTrace, actuationTracePrefix, hpref, actuationTrace_eq_prefix P u ω t]
    cases actuationTracePrefix P u t (prefixProj t ω) with
    | none => rfl
    | some hy =>
      dsimp only
      cases P.learner t u hy.1 <;> rfl

private lemma measurable_actuationTracePrefix {U : Type*} [MeasurableSpace U]
    {P : ActuationProtocol 6 U} (hP : IsMeasurableProtocol P) (u : U) :
    ∀ t : ℕ, Measurable (actuationTracePrefix P u t)
  | 0 => measurable_const
  | t + 1 => by
    have ih := measurable_actuationTracePrefix hP u t
    let projPrev : (Fin (t + 1) → ActuationStep 6) → (Fin t → ActuationStep 6) :=
      fun ωPref s ↦ ωPref s.castSucc
    have hproj_meas : Measurable projPrev :=
      Measurable.of_eval fun s ↦ measurable_pi_apply s.castSucc
    have hcomp : actuationTracePrefix P u (t + 1) =
        fun ωPref : Fin (t + 1) → ActuationStep 6 ↦
          Option.elim (actuationTracePrefix P u t (projPrev ωPref)) none fun hy ↦
            match P.learner t u hy.1 with
            | Sum.inl cmd =>
              let y' := Fin.snoc (α := fun _ ↦ Fin 6) hy.2 ((ωPref (Fin.last t)).1 cmd)
              some (Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) hy.1
                (cmd, (ωPref (Fin.last t)).2 (P.agent t y')), y')
            | Sum.inr _ => none := by
      ext ωPref
      dsimp only [actuationTracePrefix, projPrev]
      cases actuationTracePrefix P u t (fun s ↦ ωPref s.castSucc) with
      | none => rfl
      | some hy =>
        cases P.learner t u hy.1 <;> rfl
    rw [hcomp]
    have hyNew : Measurable (fun ax : Fin 6 ×
        (((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) × (Fin (t + 1) → ActuationStep 6)) ↦
        (ax.2.2 (Fin.last t)).1 ax.1) :=
      measurable_eval_fintype.comp
        (measurable_fst.prodMk
          (measurable_fst.comp ((measurable_pi_apply (Fin.last t)).comp
            (measurable_snd.comp measurable_snd))))
    have hy' : Measurable (fun ax : Fin 6 ×
        (((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) × (Fin (t + 1) → ActuationStep 6)) ↦
        Fin.snoc (α := fun _ ↦ Fin 6) ax.2.1.2 ((ax.2.2 (Fin.last t)).1 ax.1)) :=
      (measurable_snoc_symbols t).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk hyNew)
    have haTilde : Measurable (fun ax : Fin 6 ×
        (((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) × (Fin (t + 1) → ActuationStep 6)) ↦
        P.agent t (Fin.snoc (α := fun _ ↦ Fin 6) ax.2.1.2 ((ax.2.2 (Fin.last t)).1 ax.1))) :=
      (measurable_of_fintype_domain (P.agent t)).comp hy'
    have hrNew : Measurable (fun ax : Fin 6 ×
        (((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) × (Fin (t + 1) → ActuationStep 6)) ↦
        (ax.2.2 (Fin.last t)).2
          (P.agent t (Fin.snoc (α := fun _ ↦ Fin 6) ax.2.1.2 ((ax.2.2 (Fin.last t)).1 ax.1)))) :=
      measurable_eval_fintype.comp
        (haTilde.prodMk
          (measurable_snd.comp ((measurable_pi_apply (Fin.last t)).comp
            (measurable_snd.comp measurable_snd))))
    have hsnocH : Measurable (fun ax : Fin 6 ×
        (((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) × (Fin (t + 1) → ActuationStep 6)) ↦
        Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) ax.2.1.1 (ax.1, (ax.2.2 (Fin.last t)).2
          (P.agent t (Fin.snoc (α := fun _ ↦ Fin 6) ax.2.1.2 ((ax.2.2 (Fin.last t)).1 ax.1))))) :=
      (measurable_snoc_history t).comp
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.prodMk hrNew))
    have hlrn_u : Measurable (fun h : Fin t → Fin 6 × ℝ ↦ P.learner t u h) :=
      (hP t).comp (measurable_const.prodMk measurable_id)
    have hstep := measurable_option_sum_step (ih.comp hproj_meas) measurable_id none
      (hlrn_u.comp (measurable_fst.comp measurable_fst))
      (Option.measurable_some.comp (hsnocH.prodMk hy'))
      (f₂ := fun _ ↦ none) measurable_const
    convert hstep using 1
    ext ωPref
    apply iff_of_eq
    congr 1
    dsimp only [Function.comp_apply, id_eq]
    cases actuationTracePrefix P u t (projPrev ωPref) with
    | none => simp
    | some hy =>
      simp only [Option.elim_some]
      cases P.learner t u hy.1 <;> rfl

private lemma isWaitBeforeCounted_dependsOnlyOnPrefix {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm 6 U} (halg : IsMeasurableCleanAlg alg) (u : U) (t : ℕ) (b : Bool) :
    DependsOnlyOnPrefix t (fun ω : ActuationOmega 6 ↦ isWaitBeforeCounted alg u ω t = b) := by
  have := measurableSingletonClass_sum_fin6
  let P := scheme2ParityProtocol alg
  have hP := isMeasurableProtocol_scheme2ParityProtocol halg
  have htr_meas := measurable_actuationTracePrefix hP u t
  let decFun : (Fin t → Fin 6 × ℝ) → Fin 6 ⊕ Fin 6 := fun hT ↦
    let st := parityScanState alg u t hT
    alg.decide st.1 u st.2
  have hdec_meas : Measurable decFun := by
    obtain ⟨hcnt, hhist⟩ := measurable_parityScan halg t
    let cntT : (Fin t → Fin 6 × ℝ) → Fin (t + 1) := fun hT ↦
      ⟨(parityScanState alg u t hT).1,
        Nat.lt_succ_of_le (parityScanState_fst_le alg u t hT)⟩
    have hcntT_meas : Measurable cntT := hcnt.comp (measurable_const.prodMk measurable_id)
    let decByK : Fin (t + 1) → (Fin t → Fin 6 × ℝ) → Fin 6 ⊕ Fin 6 := fun k hT ↦
      alg.decide k.val u (parityScanHistFixed alg u t k.val hT)
    have heq_dec : decFun = fun hT ↦ decByK (cntT hT) hT := by
      funext hT
      dsimp only [decFun, decByK, cntT]
      rw [parityScanHistFixed_eq]
    rw [heq_dec]
    refine measurable_piecewise_finite hcntT_meas fun k ↦ ?_
    exact (halg k.val).comp
      (measurable_const.prodMk ((hhist k.val).comp (measurable_const.prodMk measurable_id)))
  let evalWait : Option ((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) → Bool := fun opt ↦
    match opt with
    | none => false
    | some (hT, _) =>
      match decFun hT with
      | Sum.inl a => decide (a ∉ activeParitySet t)
      | Sum.inr _ => false
  have heval_meas : Measurable evalWait := by
    let pSpace := Fin 6 × (((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)) ×
      Option ((Fin t → Fin 6 × ℝ) × (Fin t → Fin 6)))
    have h1 := measurable_option_sum_step measurable_id measurable_id false
      (hdec_meas.comp (measurable_fst.comp measurable_fst))
      (f₁ := fun p : pSpace ↦ decide (p.1 ∉ activeParitySet t))
      ((measurable_of_fintype_domain (fun a : Fin 6 ↦ decide (a ∉ activeParitySet t))).comp
        measurable_fst)
      (f₂ := fun _ ↦ false) measurable_const
    convert h1 using 1
    ext opt
    cases opt with
    | none => rfl
    | some val =>
      dsimp only [evalWait, Function.comp_apply, id_eq]
      cases hdec : decFun val.1 <;> simp [hdec]
  refine ⟨(evalWait ∘ actuationTracePrefix P u t) ⁻¹' {b},
    (heval_meas.comp htr_meas) (measurableSet_singleton b), ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
    isWaitBeforeCounted, actuationTrace_eq_prefix]
  rfl

/-- `countedSlot alg u ω s = n` depends only on the first `n` physical steps of `ω`
(`DependsOnlyOnPrefix n`). -/
lemma countedSlot_dependsOnlyOnPrefix {U : Type*} [MeasurableSpace U]
    {alg : CleanBAIAlgorithm 6 U} (halg : IsMeasurableCleanAlg alg)
    (u : U) :
    ∀ (s n : ℕ),
      DependsOnlyOnPrefix n (fun ω : ActuationOmega 6 ↦ prevCountedEnd alg u ω s = n) ∧
      DependsOnlyOnPrefix n (fun ω : ActuationOmega 6 ↦ countedSlot alg u ω s = n)
  | 0, n => by
    have hprev :
        DependsOnlyOnPrefix n (fun ω : ActuationOmega 6 ↦ prevCountedEnd alg u ω 0 = n) := by
      by_cases hn : n = 0
      · subst hn
        exact ⟨Set.univ, MeasurableSet.univ, by ext; simp [prevCountedEnd_zero]⟩
      · exact ⟨∅, MeasurableSet.empty, by ext; simp [prevCountedEnd_zero, Ne.symm hn]⟩
    refine ⟨hprev, ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      have heq : (fun ω : ActuationOmega 6 ↦ countedSlot alg u ω 0 = 0) =
          fun ω ↦ isWaitBeforeCounted alg u ω 0 = false := by
        ext ω
        unfold countedSlot countedSlotPair
        split_ifs with hw <;> simp [hw]
      rw [heq]
      exact isWaitBeforeCounted_dependsOnlyOnPrefix halg u 0 false
    · by_cases hn1 : n = 1
      · subst hn1
        have heq : (fun ω : ActuationOmega 6 ↦ countedSlot alg u ω 0 = 1) =
            fun ω ↦ isWaitBeforeCounted alg u ω 0 = true := by
          ext ω
          unfold countedSlot countedSlotPair
          split_ifs with hw <;> simp [hw]
        rw [heq]
        exact (isWaitBeforeCounted_dependsOnlyOnPrefix halg u 0 true).mono (by omega)
      · exact ⟨∅, MeasurableSet.empty, by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro h
          unfold countedSlot countedSlotPair at h
          split_ifs at h <;> omega⟩
  | s + 1, n => by
    have hprev : DependsOnlyOnPrefix n
        (fun ω : ActuationOmega 6 ↦ prevCountedEnd alg u ω (s + 1) = n) := by
      cases n with
      | zero =>
        exact ⟨∅, MeasurableSet.empty, by ext; simp [prevCountedEnd_succ]⟩
      | succ m =>
        have heq : (fun ω : ActuationOmega 6 ↦ prevCountedEnd alg u ω (s + 1) = m + 1) =
            fun ω ↦ countedSlot alg u ω s = m := by
          ext ω
          simp [prevCountedEnd_succ]
        rw [heq]
        exact ((countedSlot_dependsOnlyOnPrefix halg u s m).2).mono (Nat.le_succ m)
    refine ⟨hprev, ?_⟩
    cases n with
    | zero =>
      exact ⟨∅, MeasurableSet.empty, by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h
        unfold countedSlot countedSlotPair at h
        dsimp only at h
        split_ifs at h⟩
    | succ m =>
      have hprev_m : DependsOnlyOnPrefix (m + 1)
          (fun ω : ActuationOmega 6 ↦ prevCountedEnd alg u ω (s + 1) = m) := by
        cases m with
        | zero =>
          exact ⟨∅, MeasurableSet.empty, by ext; simp [prevCountedEnd_succ]⟩
        | succ k =>
          have heq : (fun ω : ActuationOmega 6 ↦ prevCountedEnd alg u ω (s + 1) = k + 1) =
              fun ω ↦ countedSlot alg u ω s = k := by
            ext ω
            simp [prevCountedEnd_succ]
          rw [heq]
          exact ((countedSlot_dependsOnlyOnPrefix halg u s k).2).mono (by omega)
      have heq_cnt : (fun ω : ActuationOmega 6 ↦ countedSlot alg u ω (s + 1) = m + 1) =
          fun ω ↦
            (prevCountedEnd alg u ω (s + 1) = m + 1 ∧ isWaitBeforeCounted alg u ω (m + 1) = false) ∨
            (prevCountedEnd alg u ω (s + 1) = m ∧ isWaitBeforeCounted alg u ω m = true) := by
        ext ω
        unfold countedSlot countedSlotPair prevCountedEnd
        dsimp only
        set tStart := (countedSlotPair alg u ω s).2 + 1
        by_cases hw : isWaitBeforeCounted alg u ω tStart = true
        · simp only [hw, ↓reduceIte]
          constructor
          · intro h
            right
            have htm : tStart = m := by omega
            refine ⟨htm, ?_⟩
            rwa [← htm]
          · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
            · change tStart = m + 1 at h1
              exfalso
              rw [h1] at hw
              simp [hw] at h2
            · change tStart = m at h1
              omega
        · simp only [Bool.not_eq_true] at hw
          simp only [hw, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h
            left
            refine ⟨h, ?_⟩
            change tStart = m + 1 at h
            rwa [h] at hw
          · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
            · exact h1
            · change tStart = m at h1
              exfalso
              rw [h1] at hw
              simp [hw] at h2
      rw [heq_cnt]
      have hd1 := hprev.and (isWaitBeforeCounted_dependsOnlyOnPrefix halg u (m + 1) false)
      have hd2 := hprev_m.and
        ((isWaitBeforeCounted_dependsOnlyOnPrefix halg u m true).mono (Nat.le_succ m))
      have hd_or := dependsOnlyOnPrefix_finset_exists ({0, 1} : Finset (Fin 2))
        (p := fun idx ω ↦ if idx = 0 then
          (prevCountedEnd alg u ω (s + 1) = m + 1 ∧ isWaitBeforeCounted alg u ω (m + 1) = false)
          else (prevCountedEnd alg u ω (s + 1) = m ∧ isWaitBeforeCounted alg u ω m = true))
        (fun idx _ ↦ by
          fin_cases idx
          · simpa using hd1
          · simpa using hd2)
      obtain ⟨S, hS, heqS⟩ := hd_or
      refine ⟨S, hS, ?_⟩
      rw [← heqS]
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact ⟨0, Or.inl rfl, by simp [h]⟩
        · exact ⟨1, Or.inr rfl, by simp [h]⟩
      · rintro ⟨idx, rfl | rfl, hi⟩
        · left; simpa using hi
        · right; simpa using hi

/-- Extract the virtual clean reward process `(ω (countedSlot alg u ω s)).2` along the counted
slots of `scheme2ParityProtocol`. -/
def countedCleanOmega {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) : CleanOmega 6 :=
  fun s ↦ (ω (countedSlot alg u ω s)).2

/-- Under `actuationMeasure W B`, the counted reward sequence `countedCleanOmega alg u` has the
exact law `cleanMeasure B` (`Appendix B`, Correctness & coupling). -/
lemma map_countedCleanOmega {U : Type*} [MeasurableSpace U]
    (W : DiscreteChannel (Fin 6) (Fin 6)) {B : BanditInstance 6} (hB : IsProbBandit B)
    {alg : CleanBAIAlgorithm 6 U} (halg : IsMeasurableCleanAlg alg) (u : U) :
    (actuationMeasure W B).map (countedCleanOmega alg u) = cleanMeasure B := by
  have : ∀ a : Fin 6, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have hmp := measurePreserving_subseq_infinitePi (stepMeasure W B)
    (fun s ω ↦ countedSlot alg u ω s) (countedSlot_strictMono alg u)
    (fun s n ↦ (countedSlot_dependsOnlyOnPrefix halg u s n).2)
  have hmap_mp : (actuationMeasure W B).map (fun ω s ↦ ω (countedSlot alg u ω s)) =
      actuationMeasure W B := hmp.map_eq
  have hcomp : countedCleanOmega alg u =
      (fun ω' : ActuationOmega 6 ↦ fun s ↦ (ω' s).2) ∘
        (fun ω : ActuationOmega 6 ↦ fun s ↦ ω (countedSlot alg u ω s)) := rfl
  have hmeas_snd : Measurable (fun ω' : ActuationOmega 6 ↦ fun s ↦ (ω' s).2) :=
    Measurable.of_eval fun s ↦ measurable_snd.comp (measurable_pi_apply s)
  have hstep_snd : (stepMeasure W B).map Prod.snd = Measure.pi B.rewardMeasure := by
    rw [stepMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hcomp, ← Measure.map_map hmeas_snd hmp.measurable, hmap_mp,
    actuationMeasure_def, cleanMeasure_def,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ stepMeasure W B) (fun _ ↦ measurable_snd)]
  simp only [hstep_snd]

end Scheme2ParityWrapper

/-! ### 3. Pathwise Trace Coupling & Proposition 3 (`prop:C6-calendar-wrapper`) -/

section Proposition3

/-- Clean arm request sequence `(a_0, a_1, ...)` generated by `alg` on `ωCln` (defaulting to `0`
after stopping). -/
def cleanArmSeq {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ωCln : CleanOmega 6) (i : ℕ) : Fin 6 :=
  match cleanTrace alg u ωCln i with
  | none => 0
  | some hCln =>
    match alg.decide i u hCln with
    | Sum.inl a => a
    | Sum.inr _ => 0

private lemma parityScanState_snoc_wait {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (t : ℕ) (h : Fin t → Fin 6 × ℝ) (x : Fin 6 × ℝ)
    {i : ℕ} {hCln : Fin i → Fin 6 × ℝ}
    (hst : parityScanState alg u t h = ⟨i, hCln⟩)
    (hwait : ∀ a : Fin 6, alg.decide i u hCln = Sum.inl a → a ∉ activeParitySet t) :
    parityScanState alg u (t + 1) (Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) h x) = ⟨i, hCln⟩ := by
  dsimp only [parityScanState]
  have hprev : (fun s : Fin t ↦ (Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) h x) s.castSucc) = h := by
    funext s; exact Fin.snoc_castSucc (α := fun _ ↦ Fin 6 × ℝ) x h s
  rw [hprev, hst]
  cases hdec : alg.decide i u hCln with
  | inr _ => rfl
  | inl a =>
    simp only [hwait a hdec, ↓reduceIte]

private lemma parityScanState_snoc_counted {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (t : ℕ) (h : Fin t → Fin 6 × ℝ) (x : Fin 6 × ℝ)
    {i : ℕ} {hCln : Fin i → Fin 6 × ℝ}
    (hst : parityScanState alg u t h = ⟨i, hCln⟩)
    {a : Fin 6} (hdec : alg.decide i u hCln = Sum.inl a) (hadm : a ∈ activeParitySet t) :
    parityScanState alg u (t + 1) (Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) h x) =
      ⟨i + 1, Fin.snoc hCln (a, x.2)⟩ := by
  dsimp only [parityScanState]
  have hprev : (fun s : Fin t ↦ (Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) h x) s.castSucc) = h := by
    funext s; exact Fin.snoc_castSucc (α := fun _ ↦ Fin 6 × ℝ) x h s
  rw [hprev, hst, hdec]
  simp only [hadm, ↓reduceIte, Fin.snoc_last]

private lemma countedSlot_eq_of_isWait {U : Type*} (alg : CleanBAIAlgorithm 6 U) (u : U)
    (ω : ActuationOmega 6) (i : ℕ) {b : Bool}
    (hb : isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = b) :
    countedSlot alg u ω i =
      if b then prevCountedEnd alg u ω i + 1 else prevCountedEnd alg u ω i := by
  cases i with
  | zero =>
    rw [prevCountedEnd_zero] at hb ⊢
    dsimp only [countedSlot, countedSlotPair]
    rw [hb]
  | succ k =>
    rw [prevCountedEnd_succ] at hb
    dsimp only [countedSlot] at hb
    dsimp only [countedSlot, countedSlotPair, prevCountedEnd]
    rw [hb]

private lemma scheme2Parity_trace_invariant {U : Type*} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (alg : CleanBAIAlgorithm 6 U) (u : U) {ω : ActuationOmega 6}
    (hω : InOutputSupportOmega (typewriterChannel 6 ε hε₀.le hε₁.le) ω) (i : ℕ) :
    let P := scheme2ParityProtocol alg
    let ωCln := countedCleanOmega alg u ω
    match cleanTrace alg u ωCln i with
    | none => actuationTrace P u ω (prevCountedEnd alg u ω i) = none
    | some hCln =>
      (0 < i →
        prevCountedEnd alg u ω i = calendarSlot (cleanArmSeq alg u ωCln) (i - 1) + 1) ∧
      ∃ (hAct : Fin (prevCountedEnd alg u ω i) → Fin 6 × ℝ)
        (yAct : Fin (prevCountedEnd alg u ω i) → Fin 6),
        actuationTrace P u ω (prevCountedEnd alg u ω i) = some (hAct, yAct) ∧
        parityScanState alg u (prevCountedEnd alg u ω i) hAct = ⟨i, hCln⟩ := by
  dsimp only
  let P := scheme2ParityProtocol alg
  let ωCln := countedCleanOmega alg u ω
  induction i with
  | zero =>
    rw [cleanTrace, prevCountedEnd_zero]
    dsimp only
    exact ⟨fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), Fin.elim0, Fin.elim0, rfl, rfl⟩
  | succ i ih =>
    rw [cleanTrace]
    cases htr_cln : cleanTrace alg u ωCln i with
    | none =>
      rw [htr_cln] at ih
      dsimp only
      have hle : prevCountedEnd alg u ω i ≤ prevCountedEnd alg u ω (i + 1) :=
        le_trans (prevCountedEnd_le_countedSlot alg u ω i) (Nat.le_succ _)
      exact actuationTrace_none_of_le P u ω hle ih
    | some hCln =>
      rw [htr_cln] at ih
      obtain ⟨hslot_prev, hAct, yAct, htr_act, hst⟩ := ih
      let t₀ := prevCountedEnd alg u ω i
      have haSeq_i : ∀ a : Fin 6, alg.decide i u hCln = Sum.inl a →
          cleanArmSeq alg u ωCln i = a := by
        intro a hdec
        dsimp only [cleanArmSeq]
        rw [htr_cln]
        dsimp only
        rw [hdec]
      cases hdec : alg.decide i u hCln with
      | inr aHat =>
        dsimp only
        have hwait0 : isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = false := by
          dsimp only [isWaitBeforeCounted]
          rw [htr_act]
          dsimp only
          rw [hst, hdec]
        have hcnt_eq : countedSlot alg u ω i = t₀ := by
          rw [countedSlot_eq_of_isWait alg u ω i hwait0]; rfl
        have hnext_eq : prevCountedEnd alg u ω (i + 1) = t₀ + 1 := by
          rw [prevCountedEnd_succ, hcnt_eq]
        rw [hnext_eq]
        unfold actuationTrace
        rw [htr_act]
        dsimp only [P, scheme2ParityProtocol]
        rw [hst, hdec]
      | inl a =>
        dsimp only
        have haSeq_eq : cleanArmSeq alg u ωCln i = a := haSeq_i a hdec
        have hslot_i_eq : ∀ b : Bool,
            isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = b →
            (if b then t₀ + 1 else t₀) = calendarSlot (cleanArmSeq alg u ωCln) i := by
          intro b hb
          have hadm_iff : (a ∈ activeParitySet t₀) ↔ b = false := by
            dsimp only [isWaitBeforeCounted] at hb
            rw [htr_act] at hb
            dsimp only at hb
            rw [hst, hdec] at hb
            change (!decide (a ∈ activeParitySet t₀)) = b at hb
            by_cases ha : a ∈ activeParitySet t₀
            · simp only [ha, decide_true, Bool.not_true] at hb
              exact ⟨fun _ ↦ hb.symm, fun _ ↦ ha⟩
            · simp only [ha, decide_false, Bool.not_false] at hb
              exact ⟨fun h ↦ absurd h ha, fun hb0 ↦ by cases hb.trans hb0⟩
          cases i with
          | zero =>
            have ht0 : t₀ = 0 := rfl
            rw [ht0, calendarSlot, haSeq_eq]
            have hm0 : a ∈ activeParitySet 0 ↔ a.val % 2 = 0 := mem_activeParitySet_iff 0 a
            cases b
            · have ha0 : a ∈ activeParitySet 0 := hadm_iff.mpr rfl
              rw [hm0] at ha0; simp [ha0]
            · have ha0 : a ∉ activeParitySet 0 := fun h ↦ Bool.noConfusion (hadm_iff.mp h)
              rw [hm0] at ha0
              rcases Nat.mod_two_eq_zero_or_one a.val with h | h
              · exact absurd h ha0
              · simp only [↓reduceIte, zero_add]; exact h.symm
          | succ k =>
            have ht0 : t₀ = calendarSlot (cleanArmSeq alg u ωCln) k + 1 :=
              hslot_prev (Nat.zero_lt_succ k)
            rw [calendarSlot, haSeq_eq, ← ht0]
            have hmod_k : t₀ % 2 ≠ (cleanArmSeq alg u ωCln k).val % 2 := by
              rw [ht0, ← calendarSlot_mod_two]
              omega
            have hm_t0 := mem_activeParitySet_iff t₀ a
            cases b
            · have ha0 : a ∈ activeParitySet t₀ := hadm_iff.mpr rfl
              rw [hm_t0] at ha0
              have hne : a.val % 2 ≠ (cleanArmSeq alg u ωCln k).val % 2 := by omega
              simp [hne]
            · have ha0 : a ∉ activeParitySet t₀ := by simp [hadm_iff]
              rw [hm_t0] at ha0
              have heq_p : a.val % 2 = (cleanArmSeq alg u ωCln k).val % 2 := by
                rcases Nat.mod_two_eq_zero_or_one t₀ with ht | ht <;>
                  rcases Nat.mod_two_eq_zero_or_one a.val with ha' | ha' <;>
                  rcases Nat.mod_two_eq_zero_or_one (cleanArmSeq alg u ωCln k).val with hk | hk <;>
                  omega
              simp [heq_p]
        by_cases ha : a ∈ activeParitySet t₀
        · have hwait0 : isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = false := by
            dsimp only [isWaitBeforeCounted]
            rw [htr_act]
            dsimp only
            rw [hst, hdec]
            exact decide_eq_false (not_not_intro ha)
          have hcnt_eq : countedSlot alg u ω i = t₀ := by
            rw [countedSlot_eq_of_isWait alg u ω i hwait0]; rfl
          have hnext_eq : prevCountedEnd alg u ω (i + 1) = t₀ + 1 := by
            rw [prevCountedEnd_succ, hcnt_eq]
          have hcal_eq : t₀ = calendarSlot (cleanArmSeq alg u ωCln) i := by
            simpa using hslot_i_eq false hwait0
          rw [hnext_eq]
          simp only [hdec]
          let yAct' := Fin.snoc (α := fun _ ↦ Fin 6) yAct ((ω t₀).1 a)
          let hAct' := Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) hAct (a, (ω t₀).2 (P.agent t₀ yAct'))
          refine ⟨fun _ ↦ by simpa [ωCln] using hcal_eq, hAct', yAct', ?_, ?_⟩
          · unfold actuationTrace
            rw [htr_act]
            dsimp only [P, scheme2ParityProtocol, hAct', yAct']
            rw [hst, hdec]
            simp only [ha, ↓reduceIte]
          · have hdec_ag : P.agent t₀ yAct' = a := by
              dsimp only [P, scheme2ParityProtocol, yAct']
              rw [Fin.snoc_last]
              exact parityDecode_activeParitySet_eq hε₀ hε₁ t₀ ha (hω t₀ a)
            have hrw : (ω t₀).2 (P.agent t₀ yAct') = ωCln i a := by
              rw [hdec_ag]
              dsimp only [ωCln, countedCleanOmega]
              rw [hcnt_eq]
            dsimp only [hAct']
            rw [hrw]
            exact parityScanState_snoc_counted alg u t₀ hAct _ hst hdec ha
        · have hwait0 : isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = true := by
            dsimp only [isWaitBeforeCounted]
            rw [htr_act]
            dsimp only
            rw [hst, hdec]
            exact decide_eq_true ha
          have hcnt_eq : countedSlot alg u ω i = t₀ + 1 := by
            rw [countedSlot_eq_of_isWait alg u ω i hwait0]; rfl
          have hnext_eq : prevCountedEnd alg u ω (i + 1) = t₀ + 2 := by
            rw [prevCountedEnd_succ, hcnt_eq]
          have hcal_eq : t₀ + 1 = calendarSlot (cleanArmSeq alg u ωCln) i := by
            simpa using hslot_i_eq true hwait0
          have ha_next : a ∈ activeParitySet (t₀ + 1) := by
            rw [mem_activeParitySet_iff] at ha ⊢
            have hm2 := Nat.mod_two_eq_zero_or_one a.val
            omega
          let y1 := Fin.snoc (α := fun _ ↦ Fin 6) yAct ((ω t₀).1 (calendarDefaultArm t₀))
          let h1 := Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) hAct
            (calendarDefaultArm t₀, (ω t₀).2 (P.agent t₀ y1))
          have htr1 : actuationTrace P u ω (t₀ + 1) = some (h1, y1) := by
            unfold actuationTrace
            rw [htr_act]
            dsimp only [P, scheme2ParityProtocol, h1, y1]
            rw [hst, hdec]
            simp only [ha, ↓reduceIte]
          have hst1 : parityScanState alg u (t₀ + 1) h1 = ⟨i, hCln⟩ := by
            refine parityScanState_snoc_wait alg u t₀ hAct _ hst fun a' hdec' ↦ ?_
            rw [hdec] at hdec'
            cases Sum.inl.inj hdec'
            exact ha
          rw [hnext_eq]
          simp only [hdec]
          let yAct2 := Fin.snoc (α := fun _ ↦ Fin 6) y1 ((ω (t₀ + 1)).1 a)
          let hAct2 := Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) h1
            (a, (ω (t₀ + 1)).2 (P.agent (t₀ + 1) yAct2))
          refine ⟨fun _ ↦ by simpa [ωCln] using hcal_eq, hAct2, yAct2, ?_, ?_⟩
          · unfold actuationTrace
            rw [htr1]
            dsimp only [P, scheme2ParityProtocol, hAct2, yAct2]
            rw [hst1, hdec]
            simp only [ha_next, ↓reduceIte]
          · have hdec_ag : P.agent (t₀ + 1) yAct2 = a := by
              dsimp only [P, scheme2ParityProtocol, yAct2]
              rw [Fin.snoc_last]
              exact parityDecode_activeParitySet_eq hε₀ hε₁ (t₀ + 1) ha_next (hω (t₀ + 1) a)
            have hrw : (ω (t₀ + 1)).2 (P.agent (t₀ + 1) yAct2) = ωCln i a := by
              rw [hdec_ag]
              dsimp only [ωCln, countedCleanOmega]
              rw [hcnt_eq]
            dsimp only [hAct2]
            rw [hrw]
            exact parityScanState_snoc_counted alg u (t₀ + 1) h1 _ hst1 hdec ha_next

/-- Pathwise coupling of stopping time and output estimate under `InOutputSupportOmega` on $C_6$
(`Proposition \ref{prop:C6-calendar-wrapper}`, `Appendix B`):
1. `actuationEstimate (scheme2ParityProtocol alg) u ω =
   cleanEstimate alg u (countedCleanOmega alg u ω)`;
2. When `cleanStopTime alg u (countedCleanOmega alg u ω) = m` (`m : ℕ`),
   `actuationStopTime (scheme2ParityProtocol alg) u ω =
   calendarStopTime (cleanArmSeq alg u (countedCleanOmega alg u ω)) m ≤ 2 * m`. -/
theorem scheme2ParityProtocol_stopTime_and_estimate {U : Type*} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (alg : CleanBAIAlgorithm 6 U) (u : U) {ω : ActuationOmega 6}
    (hω : InOutputSupportOmega (typewriterChannel 6 ε hε₀.le hε₁.le) ω) :
    let P := scheme2ParityProtocol alg
    let ωCln := countedCleanOmega alg u ω
    actuationEstimate P u ω = cleanEstimate alg u ωCln ∧
    (∀ m : ℕ, cleanStopTime alg u ωCln = m →
      actuationStopTime P u ω = (calendarStopTime (cleanArmSeq alg u ωCln) m : ℕ∞) ∧
      calendarStopTime (cleanArmSeq alg u ωCln) m ≤ 2 * m) ∧
    (cleanStopTime alg u ωCln = ⊤ → actuationStopTime P u ω = ⊤) := by
  dsimp only
  let P := scheme2ParityProtocol alg
  let ωCln := countedCleanOmega alg u ω
  have hiff : ∀ (i : ℕ) (aHat : Fin 6),
      (cleanStoppedAt alg u ωCln i ∧ cleanEstimate alg u ωCln = some aHat) ↔
      (actuationStoppedAt P u ω (prevCountedEnd alg u ω i) ∧
        actuationEstimate P u ω = some aHat) := by
    intro i aHat
    have hinv := scheme2Parity_trace_invariant hε₀ hε₁ alg u hω i
    dsimp only at hinv
    constructor
    · rintro ⟨⟨hCln, htr_cln, aHat', hdec⟩, hest⟩
      have ha_eq : aHat' = aHat := by
        have h1 := cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec
        rw [hest] at h1
        exact (Option.some.inj h1).symm
      subst ha_eq
      rw [htr_cln] at hinv
      obtain ⟨_, hAct, yAct, htr_act, hst⟩ := hinv
      have hlrn : P.learner (prevCountedEnd alg u ω i) u hAct = Sum.inr aHat' := by
        dsimp only [P, scheme2ParityProtocol]
        rw [hst, hdec]
      exact ⟨⟨hAct, yAct, htr_act, aHat', hlrn⟩,
        actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn⟩
    · rintro ⟨⟨hAct, yAct, htr_act, aHat', hlrn⟩, hest⟩
      have ha_eq : aHat' = aHat := by
        have h1 := actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn
        rw [hest] at h1
        exact (Option.some.inj h1).symm
      subst ha_eq
      cases htr_cln : cleanTrace alg u ωCln i with
      | none =>
        rw [htr_cln] at hinv
        rw [hinv] at htr_act
        cases htr_act
      | some hCln =>
        rw [htr_cln] at hinv
        obtain ⟨_, hAct', yAct', htr_act', hst⟩ := hinv
        rw [htr_act] at htr_act'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htr_act')
        dsimp only [P, scheme2ParityProtocol] at hlrn
        rw [hst] at hlrn
        cases hdec : alg.decide i u hCln with
        | inl a => rw [hdec] at hlrn; simp at hlrn
        | inr aHat'' =>
          rw [hdec] at hlrn
          have heq_a : aHat'' = aHat' := Sum.inr.inj hlrn
          subst heq_a
          exact ⟨⟨hCln, htr_cln, aHat'', hdec⟩,
            cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec⟩
  have hstop_only : ∀ t : ℕ, actuationStoppedAt P u ω t →
      ∃ i : ℕ, t = prevCountedEnd alg u ω i := by
    have hstep_pos : ∀ t : ℕ, actuationTrace P u ω t ≠ none →
        ∃ i : ℕ,
          (t = prevCountedEnd alg u ω i) ∨
          (∃ (hCln : Fin i → Fin 6 × ℝ) (a : Fin 6),
            cleanTrace alg u ωCln i = some hCln ∧
            alg.decide i u hCln = Sum.inl a ∧
            a ∉ activeParitySet (prevCountedEnd alg u ω i) ∧
            t = prevCountedEnd alg u ω i + 1) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨0, Or.inl rfl⟩
      | succ t ih =>
        intro hne_succ
        have hne_t : actuationTrace P u ω t ≠ none := by
          intro hnone
          exact hne_succ (actuationTrace_none_of_le P u ω (Nat.le_succ t) hnone)
        rcases ih hne_t with ⟨i, rfl | ⟨hCln, a, htr_cln, hdec, ha, rfl⟩⟩
        · have hinv := scheme2Parity_trace_invariant hε₀ hε₁ alg u hω i
          dsimp only at hinv
          cases htr_cln : cleanTrace alg u ωCln i with
          | none =>
            rw [htr_cln] at hinv
            exact absurd hinv hne_t
          | some hCln =>
            rw [htr_cln] at hinv
            obtain ⟨_, hAct, yAct, htr_act, hst⟩ := hinv
            cases hdec : alg.decide i u hCln with
            | inr aHat =>
              have hnone_s : actuationTrace P u ω (prevCountedEnd alg u ω i + 1) = none := by
                unfold actuationTrace
                rw [htr_act]
                dsimp only [P, scheme2ParityProtocol]
                rw [hst, hdec]
              exact absurd hnone_s hne_succ
            | inl a =>
              by_cases ha : a ∈ activeParitySet (prevCountedEnd alg u ω i)
              · have hwait0 : isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = false := by
                  dsimp only [isWaitBeforeCounted]
                  rw [htr_act]
                  dsimp only
                  rw [hst, hdec]
                  exact decide_eq_false (not_not_intro ha)
                have hnext : prevCountedEnd alg u ω (i + 1) = prevCountedEnd alg u ω i + 1 := by
                  rw [prevCountedEnd_succ, countedSlot_eq_of_isWait alg u ω i hwait0]; rfl
                exact ⟨i + 1, Or.inl hnext.symm⟩
              · exact ⟨i, Or.inr ⟨hCln, a, htr_cln, hdec, ha, rfl⟩⟩
        · have hinv := scheme2Parity_trace_invariant hε₀ hε₁ alg u hω i
          dsimp only at hinv
          rw [htr_cln] at hinv
          obtain ⟨_, hAct, yAct, htr_act, hst⟩ := hinv
          have hwait0 : isWaitBeforeCounted alg u ω (prevCountedEnd alg u ω i) = true := by
            dsimp only [isWaitBeforeCounted]
            rw [htr_act]
            dsimp only
            rw [hst, hdec]
            exact decide_eq_true ha
          have hnext : prevCountedEnd alg u ω (i + 1) = (prevCountedEnd alg u ω i + 1) + 1 := by
            rw [prevCountedEnd_succ, countedSlot_eq_of_isWait alg u ω i hwait0]; rfl
          exact ⟨i + 1, Or.inl hnext.symm⟩
    intro t ⟨hAct, yAct, htr_act, aHat, hlrn⟩
    have hne : actuationTrace P u ω t ≠ none := by rw [htr_act]; simp
    rcases hstep_pos t hne with ⟨i, rfl | ⟨hCln, a, htr_cln, hdec, ha, rfl⟩⟩
    · exact ⟨i, rfl⟩
    · exfalso
      have hinv := scheme2Parity_trace_invariant hε₀ hε₁ alg u hω i
      dsimp only at hinv
      rw [htr_cln] at hinv
      obtain ⟨_, hAct0, yAct0, htr_act0, hst0⟩ := hinv
      let t₀ := prevCountedEnd alg u ω i
      have ha_next : a ∈ activeParitySet (t₀ + 1) := by
        rw [mem_activeParitySet_iff] at ha ⊢
        have hm2 := Nat.mod_two_eq_zero_or_one a.val
        omega
      let y1 := Fin.snoc (α := fun _ ↦ Fin 6) yAct0 ((ω t₀).1 (calendarDefaultArm t₀))
      let h1 := Fin.snoc (α := fun _ ↦ Fin 6 × ℝ) hAct0
        (calendarDefaultArm t₀, (ω t₀).2 (P.agent t₀ y1))
      have htr1 : actuationTrace P u ω (t₀ + 1) = some (h1, y1) := by
        unfold actuationTrace
        rw [htr_act0]
        dsimp only [P, scheme2ParityProtocol, t₀, h1, y1]
        rw [hst0, hdec]
        simp only [ha, ↓reduceIte]
      have hst1 : parityScanState alg u (t₀ + 1) h1 = ⟨i, hCln⟩ := by
        refine parityScanState_snoc_wait alg u t₀ hAct0 _ hst0 fun a' hdec' ↦ ?_
        rw [hdec] at hdec'
        cases Sum.inl.inj hdec'
        exact ha
      rw [htr1] at htr_act
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj htr_act)
      dsimp only [P, scheme2ParityProtocol] at hlrn
      change (match alg.decide (parityScanState alg u (t₀ + 1) h1).1 u
          (parityScanState alg u (t₀ + 1) h1).2 with
        | Sum.inl a => Sum.inl (if a ∈ activeParitySet (t₀ + 1) then a
            else calendarDefaultArm (t₀ + 1))
        | Sum.inr aHat => Sum.inr aHat) = Sum.inr aHat at hlrn
      rw [hst1, hdec] at hlrn
      simp only [ha_next, ↓reduceIte] at hlrn
      cases hlrn
  refine ⟨?_, ?_, ?_⟩
  · by_cases hex : ∃ i : ℕ, cleanStoppedAt alg u ωCln i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hCln, htr_cln, aHat, hdec⟩ := hi
      have hest_cln := cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec
      obtain ⟨_, hest_act⟩ := (hiff i aHat).mp ⟨⟨hCln, htr_cln, aHat, hdec⟩, hest_cln⟩
      rw [hest_act, hest_cln]
    · have hest_cln : cleanEstimate alg u ωCln = none := by
        classical
        unfold cleanEstimate
        rw [dite_eq_right hex]
      have hest_act : actuationEstimate P u ω = none := by
        classical
        unfold actuationEstimate
        refine dite_eq_right ?_
        rintro ⟨t, ht⟩
        obtain ⟨i, rfl⟩ := hstop_only t ht
        obtain ⟨hAct, yAct, htr_act, aHat, hlrn⟩ := ht
        have h1 := actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn
        obtain ⟨hst_i, _⟩ := (hiff i aHat).mpr ⟨⟨hAct, yAct, htr_act, aHat, hlrn⟩, h1⟩
        exact hex ⟨i, hst_i⟩
      rw [hest_act, hest_cln]
  · intro m hm
    have hex : ∃ i : ℕ, cleanStoppedAt alg u ωCln i := by
      by_contra hno
      have htop : cleanStopTime alg u ωCln = ⊤ :=
        eq_top_iff.mpr (le_iInf₂ fun i hi ↦ False.elim (hno ⟨i, hi⟩))
      rw [htop] at hm
      cases hm
    obtain ⟨i, hi⟩ := hex
    have hst_cln := cleanStopTime_eq_of_stoppedAt alg u ωCln hi
    rw [hst_cln] at hm
    have him : i = m := Nat.cast_injective hm
    subst him
    obtain ⟨hCln, htr_cln, aHat, hdec⟩ := hi
    have hest_cln := cleanEstimate_eq_of_stoppedAt alg u ωCln htr_cln hdec
    obtain ⟨hst_act, _⟩ := (hiff i aHat).mp ⟨⟨hCln, htr_cln, aHat, hdec⟩, hest_cln⟩
    have hinv := scheme2Parity_trace_invariant hε₀ hε₁ alg u hω i
    dsimp only at hinv
    rw [htr_cln] at hinv
    obtain ⟨hprev_cal, _⟩ := hinv
    have hprev_eq : prevCountedEnd alg u ω i = calendarStopTime (cleanArmSeq alg u ωCln) i := by
      cases i with
      | zero => rfl
      | succ k =>
        rw [hprev_cal (Nat.zero_lt_succ k)]
        rfl
    rw [actuationStopTime_eq_of_stoppedAt P u ω hst_act, hprev_eq]
    exact ⟨rfl, calendarStopTime_le_two_mul (cleanArmSeq alg u ωCln) i⟩
  · intro htop
    unfold actuationStopTime
    refine eq_top_iff.mpr (le_iInf₂ fun t ht ↦ ?_)
    obtain ⟨i, rfl⟩ := hstop_only t ht
    obtain ⟨hAct, yAct, htr_act, aHat, hlrn⟩ := ht
    have h1 := actuationEstimate_eq_of_stoppedAt P u ω htr_act hlrn
    obtain ⟨hst_i, _⟩ := (hiff i aHat).mpr ⟨⟨hAct, yAct, htr_act, aHat, hlrn⟩, h1⟩
    have hst_eq := cleanStopTime_eq_of_stoppedAt alg u ωCln hst_i
    rw [htop] at hst_eq
    cases hst_eq

/-- Proposition 3: on the $C_6$ typewriter channel with
`ε ∈ (0, 1)`, `scheme2ParityProtocol alg` is `δ`-correct whenever `alg` is measurable and
`δ`-correct on `B`. -/
theorem isDeltaCorrectActuation_scheme2ParityProtocol {U : Type*} [MeasurableSpace U]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {B : BanditInstance 6} (hB : IsProbBandit B)
    (ρ : Measure U) (δ : ℝ) {alg : CleanBAIAlgorithm 6 U}
    (halg : IsMeasurableCleanAlg alg) (aStar : Fin 6)
    (hcorr : IsDeltaCorrectClean B ρ δ alg aStar) :
    IsDeltaCorrectActuation (typewriterChannel 6 ε hε₀.le hε₁.le) B ρ δ
      (scheme2ParityProtocol alg) aStar := by
  let W := typewriterChannel 6 ε hε₀.le hε₁.le
  have : ∀ a : Fin 6, IsProbabilityMeasure (B.rewardMeasure a) := hB
  have : IsProbabilityMeasure (stepMeasure W B) := isProbabilityMeasure_stepMeasure W hB
  have : IsProbabilityMeasure (actuationMeasure W B) := isProbabilityMeasure_actuationMeasure W hB
  have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
  let P := scheme2ParityProtocol alg
  let EAct : Set (U × ActuationOmega 6) :=
    {p : U × ActuationOmega 6 | actuationEstimate P p.1 p.2 = some aStar}
  let ECln : Set (U × CleanOmega 6) :=
    {p : U × CleanOmega 6 | cleanEstimate alg p.1 p.2 = some aStar}
  have hEAct_meas : MeasurableSet EAct :=
    measurableSet_actuationEstimate_eq_some (isMeasurableProtocol_scheme2ParityProtocol halg) aStar
  have hECln_meas : MeasurableSet ECln :=
    measurableSet_cleanEstimate_eq_some halg aStar
  have hsec : ∀ u : U,
      (actuationMeasure W B) (Prod.mk u ⁻¹' EAct) =
        (cleanMeasure B) (Prod.mk u ⁻¹' ECln) := by
    intro u
    have hae_u : ∀ᵐ ω : ActuationOmega 6 ∂(actuationMeasure W B),
        (ω ∈ Prod.mk u ⁻¹' EAct) ↔
          (ω ∈ countedCleanOmega alg u ⁻¹' (Prod.mk u ⁻¹' ECln)) := by
      filter_upwards [ae_inOutputSupportOmega W hB] with ω hω
      simp only [EAct, ECln, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [(scheme2ParityProtocol_stopTime_and_estimate hε₀ hε₁ alg u hω).1]
    have hmeas_cnt : Measurable (countedCleanOmega alg u) := by
      refine Measurable.of_eval fun s ↦ ?_
      have hmp := measurePreserving_subseq_infinitePi (stepMeasure W B)
        (fun s' ω' ↦ countedSlot alg u ω' s') (countedSlot_strictMono alg u)
        (fun s' n ↦ (countedSlot_dependsOnlyOnPrefix halg u s' n).2)
      exact (measurable_snd.comp (measurable_pi_apply s)).comp hmp.measurable
    have hsec_cln_meas : MeasurableSet (Prod.mk u ⁻¹' ECln) :=
      hECln_meas.preimage (measurable_const.prodMk measurable_id)
    rw [measure_congr (Filter.eventuallyEqSet_iff.mpr hae_u),
      ← map_countedCleanOmega W hB halg u,
      Measure.map_apply hmeas_cnt hsec_cln_meas]
  have hmeas_eq : (ρ.prod (actuationMeasure W B)) EAct = (ρ.prod (cleanMeasure B)) ECln := by
    rw [Measure.prod_apply hEAct_meas, Measure.prod_apply hECln_meas]
    simp_rw [hsec]
  rw [isDeltaCorrectActuation_def, hmeas_eq]
  exact hcorr

end Proposition3

end Papers.arxiv_2604_02255
