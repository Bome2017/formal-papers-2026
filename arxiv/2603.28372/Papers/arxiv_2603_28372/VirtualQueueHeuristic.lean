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

public import Papers.arxiv_2603_28372.Defs

import Mathlib.Tactic.Positivity

/-!
# Virtual Queue Heuristic (`Algorithm 1`) and Schedule Feasibility Invariants

Formalizes the Section V-B Virtual Queue Heuristic (`Algorithm 1`, `main.tex:1491-1576`) of
`arXiv:2603.28372v1`: greedy backlog-sorted AP selection, interference-exclusion state updates,
loop invariant preservation, nonempty activation under reachability, and equivalence to a valid
`PatternSchedule` rate vector.

## Main declarations

- `Papers.arxiv_2603_28372.VQHState`, `Papers.arxiv_2603_28372.vqhInit`,
  `Papers.arxiv_2603_28372.vqhLocalSet`, `Papers.arxiv_2603_28372.vqhWsr`: heuristic state,
  per-AP multicast set, and weighted sum-rate helper.
- `Papers.arxiv_2603_28372.vqhInter`, `Papers.arxiv_2603_28372.vqhTrans`,
  `Papers.arxiv_2603_28372.vqhRemoveInterfering`, `Papers.arxiv_2603_28372.vqhStep`,
  `Papers.arxiv_2603_28372.vqhRun`, `Papers.arxiv_2603_28372.vqhRateVector`: slot
  execution of `Algorithm 1`.
- `Papers.arxiv_2603_28372.VQHInvariant`, `Papers.arxiv_2603_28372.vqhStep_preserves_invariant`,
  `Papers.arxiv_2603_28372.vqhRun_invariant`, `Papers.arxiv_2603_28372.vqhRun_active_nonempty`,
  `Papers.arxiv_2603_28372.vqhSchedule`,
  `Papers.arxiv_2603_28372.vqhRateVector_eq_scheduleRateVector`: feasibility invariants and
  exact equivalence with `scheduleRateVector`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.28372v1`):
- Section V-B & Algorithm 1 (`\label{section:vq_heur}`,
  `main.tex:1437-1576`).

## Formalization Notes

See `README.md#formalization-notes` for the minor $w_i^{\mathrm{temp}}$ refresh note on
`main.tex:1533-1541`.
-/

public section

namespace Papers.arxiv_2603_28372

/-- Mutable state maintained across user iterations in `Algorithm 1` (`Virtual Queue Heuristic`). -/
@[ext]
structure VQHState (H K L : ℕ) where
  /-- Candidate AP set $\mathcal{H}$ remaining available for activation without interference. -/
  cand : Finset (Fin H)
  /-- Active AP set $\mathcal{H}_{\mathrm{on}}$. -/
  active : Finset (Fin H)
  /-- Local cache population map $\mathbf{m}_i[l]$ (`none` encodes `0`). -/
  assign : Fin H → Fin L → Option (Fin K)
  /-- Temporary weighted sum-rate $w_i^{\mathrm{temp}}$ recorded per AP. -/
  wTemp : Fin H → ℝ

/-- Initial state at the beginning of each scheduling slot (`Algorithm 1`, line 1). -/
def vqhInit (H K L : ℕ) : VQHState H K L where
  cand := Finset.univ
  active := ∅
  assign := fun _ _ ↦ none
  wTemp := 0

/-- Definitional unfolding of `vqhInit`. -/
theorem vqhInit_def (H K L : ℕ) :
    vqhInit H K L = ⟨Finset.univ, ∅, fun _ _ ↦ none, 0⟩ := by rfl

/-- Set $\{\mathbf{m}_i\}_s$ of users currently assigned to AP `i`. -/
def vqhLocalSet {K L : ℕ} (m : Fin L → Option (Fin K)) : Finset (Fin K) :=
  Finset.univ.biUnion fun l ↦ Option.elim (m l) ∅ ({·})

/-- Definitional unfolding of `vqhLocalSet`. -/
theorem vqhLocalSet_def {K L : ℕ} (m : Fin L → Option (Fin K)) :
    vqhLocalSet m = Finset.univ.biUnion fun l ↦ Option.elim (m l) ∅ ({·}) := by rfl

/-- Membership characterization for `vqhLocalSet`. -/
@[simp]
theorem mem_vqhLocalSet_iff {K L : ℕ} (m : Fin L → Option (Fin K)) (k : Fin K) :
    k ∈ vqhLocalSet m ↔ ∃ l : Fin L, m l = some k := by
  rw [vqhLocalSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨l, _, hl⟩
    cases hm : m l with
    | none => simp [hm] at hl
    | some k' => rw [hm] at hl; exact ⟨l, (Finset.mem_singleton.mp hl).symm ▸ hm⟩
  · rintro ⟨l, hl⟩; exact ⟨l, Finset.mem_univ l, by simp [hl]⟩

/-- Weighted sum-rate helper $\textsc{Wsr}(\mathbf{m}_i)$ for AP `i`. -/
noncomputable def vqhWsr {K L : ℕ} (t : ℕ) (Q : Fin K → ℝ) (m : Fin L → Option (Fin K)) : ℝ :=
  ∑ k ∈ vqhLocalSet m, Q k * instantRate L t (vqhLocalSet m).card

/-- Definitional unfolding of `vqhWsr`. -/
theorem vqhWsr_def {K L : ℕ} (t : ℕ) (Q : Fin K → ℝ) (m : Fin L → Option (Fin K)) :
    vqhWsr t Q m = ∑ k ∈ vqhLocalSet m, Q k * instantRate L t (vqhLocalSet m).card := by rfl

/-- Active interfering AP set $\textsc{Inter}(u_k) = \{ i \in \mathcal{H}_{\mathrm{on}} \mid
\mathrm{dist}(h_i, u_k) \le r_{\mathrm{inter}} \}$. -/
noncomputable def vqhInter {H K L : ℕ} (net : MultiAPNetwork H K L) (active : Finset (Fin H))
    (k : Fin K) : Finset (Fin H) := by
  classical
  exact active.filter fun i ↦ dist (net.apPos i) (net.userPos k) ≤ net.rInter

/-- Membership characterization for `vqhInter`. -/
@[simp]
theorem mem_vqhInter_iff {H K L : ℕ} (net : MultiAPNetwork H K L) (active : Finset (Fin H))
    (k : Fin K) (i : Fin H) :
    i ∈ vqhInter net active k ↔ i ∈ active ∧ dist (net.apPos i) (net.userPos k) ≤ net.rInter := by
  classical
  unfold vqhInter
  simp

/-- Candidate serving AP set $\textsc{Trans}(u_k) = \{ i \in \mathcal{H} \mid
\mathrm{dist}(h_i, u_k) \le r_{\mathrm{trans}} \}$. -/
noncomputable def vqhTrans {H K L : ℕ} (net : MultiAPNetwork H K L) (cand : Finset (Fin H))
    (k : Fin K) : Finset (Fin H) := by
  classical
  exact cand.filter fun i ↦ dist (net.apPos i) (net.userPos k) ≤ net.rTrans

/-- Membership characterization for `vqhTrans`. -/
@[simp]
theorem mem_vqhTrans_iff {H K L : ℕ} (net : MultiAPNetwork H K L) (cand : Finset (Fin H))
    (k : Fin K) (i : Fin H) :
    i ∈ vqhTrans net cand k ↔ i ∈ cand ∧ dist (net.apPos i) (net.userPos k) ≤ net.rTrans := by
  classical
  unfold vqhTrans
  simp

/-- Removes candidate APs `i' ≠ i` within `rInter` of user `k`. -/
noncomputable def vqhRemoveInterfering {H K L : ℕ} (net : MultiAPNetwork H K L)
    (cand : Finset (Fin H)) (i : Fin H) (k : Fin K) : Finset (Fin H) := by
  classical
  exact cand.filter fun i' ↦ i' = i ∨ net.rInter < dist (net.apPos i') (net.userPos k)

/-- Membership characterization for `vqhRemoveInterfering`. -/
@[simp]
theorem mem_vqhRemoveInterfering_iff {H K L : ℕ} (net : MultiAPNetwork H K L)
    (cand : Finset (Fin H)) (i : Fin H) (k : Fin K) (i' : Fin H) :
    i' ∈ vqhRemoveInterfering net cand i k ↔
      i' ∈ cand ∧ (i' = i ∨ net.rInter < dist (net.apPos i') (net.userPos k)) := by
  classical
  unfold vqhRemoveInterfering
  simp

/-- Single-user body of `Algorithm 1` (`main.tex:1525-1558`), parameterized by the random
selector `pickAP` for `CT_k[rng]`. -/
noncomputable def vqhStep {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (Q : Fin K → ℝ)
    (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H)
    (st : VQHState H K L) (k : Fin K) : VQHState H K L := by
  classical
  exact
    let I_k := vqhInter net st.active k
    if h1 : I_k.card = 1 then
      let i := (Finset.card_eq_one.mp h1).choose
      if dist (net.apPos i) (net.userPos k) ≤ net.rTrans ∧
          (st.assign i (net.cacheAssign k)).isNone then
        let m_i' := Function.update (st.assign i) (net.cacheAssign k) (some k)
        let w' := vqhWsr t Q m_i'
        if w' < st.wTemp i then st
        else
          { cand := vqhRemoveInterfering net st.cand i k
            active := st.active
            assign := Function.update st.assign i m_i'
            wTemp := Function.update st.wTemp i w' }
      else st
    else if I_k.card = 0 then
      let T_k := vqhTrans net st.cand k
      if hne : T_k.Nonempty then
        let i := pickAP T_k hne
        let m_i' := Function.update (st.assign i) (net.cacheAssign k) (some k)
        let w' := vqhWsr t Q m_i'
        { cand := vqhRemoveInterfering net st.cand i k
          active := insert i st.active
          assign := Function.update st.assign i m_i'
          wTemp := Function.update st.wTemp i w' }
      else st
    else st

/-- Runs `vqhStep` across an ordered list of user indices (`Algorithm 1`, lines 2-24). -/
noncomputable def vqhRun {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (Q : Fin K → ℝ)
    (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H) (order : List (Fin K)) : VQHState H K L :=
  order.foldl (vqhStep net t Q pickAP) (vqhInit H K L)

/-- Definitional unfolding of `vqhRun`. -/
theorem vqhRun_def {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (Q : Fin K → ℝ)
    (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H) (order : List (Fin K)) :
    vqhRun net t Q pickAP order = order.foldl (vqhStep net t Q pickAP) (vqhInit H K L) := by rfl

/-- Rate vector computed by `Algorithm 1`, lines 25-27. -/
noncomputable def vqhRateVector {H K L : ℕ} (t : ℕ) (st : VQHState H K L) : Fin K → ℝ :=
  fun k ↦ ∑ i ∈ st.cand,
    if k ∈ vqhLocalSet (st.assign i) then instantRate L t (vqhLocalSet (st.assign i)).card else 0

/-- Definitional unfolding of `vqhRateVector`. -/
theorem vqhRateVector_def {H K L : ℕ} (t : ℕ) (st : VQHState H K L) :
    vqhRateVector t st = fun k ↦ ∑ i ∈ st.cand,
      if k ∈ vqhLocalSet (st.assign i) then instantRate L t (vqhLocalSet (st.assign i)).card
      else 0 := by rfl

/-- Loop invariant preserved by `vqhStep`: active APs stay inside `cand`, assigned users lie in
`rTrans` of their serving active AP and outside `rInter` of all other active and candidate APs. -/
structure VQHInvariant {H K L : ℕ} (net : MultiAPNetwork H K L) (st : VQHState H K L) : Prop where
  /-- Active APs are never eliminated from candidate set `cand`. -/
  active_sub_cand : st.active ⊆ st.cand
  /-- Inactive APs have empty local cache populations. -/
  inactive_none : ∀ i ∉ st.active, ∀ l, st.assign i l = none
  /-- Every active AP serves at least one user. -/
  active_nonempty : ∀ i ∈ st.active, (vqhLocalSet (st.assign i)).Nonempty
  /-- Slot index matches user cache profile. -/
  assign_profile : ∀ i l k, st.assign i l = some k → net.cacheAssign k = l
  /-- Assigned users belong to active APs. -/
  assign_active : ∀ i l k, st.assign i l = some k → i ∈ st.active
  /-- Assigned users lie within `rTrans` of their serving AP. -/
  assign_rTrans : ∀ i l k, st.assign i l = some k → dist (net.apPos i) (net.userPos k) ≤ net.rTrans
  /-- Assigned users suffer no interference from other active APs. -/
  assign_no_inter_active : ∀ i l k, st.assign i l = some k →
    ∀ i' ∈ st.active, i' ≠ i → net.rInter < dist (net.apPos i') (net.userPos k)
  /-- Assigned users suffer no interference from remaining other candidate APs. -/
  assign_no_inter_cand : ∀ i l k, st.assign i l = some k →
    ∀ i' ∈ st.cand, i' ≠ i → net.rInter < dist (net.apPos i') (net.userPos k)

/-- `vqhInit` satisfies `VQHInvariant`. -/
theorem vqhInit_invariant {H K L : ℕ} (net : MultiAPNetwork H K L) :
    VQHInvariant net (vqhInit H K L) := by
  have hnone : ∀ i l k, (vqhInit H K L).assign i l = some k → False := fun i l k h ↦ by
    rw [vqhInit_def] at h
    cases h
  exact
    { active_sub_cand := Finset.empty_subset _
      inactive_none := fun _ _ _ ↦ rfl
      active_nonempty := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
      assign_profile := fun i l k h ↦ False.elim (hnone i l k h)
      assign_active := fun i l k h ↦ False.elim (hnone i l k h)
      assign_rTrans := fun i l k h ↦ False.elim (hnone i l k h)
      assign_no_inter_active := fun i l k h ↦ False.elim (hnone i l k h)
      assign_no_inter_cand := fun i l k h ↦ False.elim (hnone i l k h) }

private lemma vqhStep_preserves_invariant_accept {H K L : ℕ} {net : MultiAPNetwork H K L}
    {st : VQHState H K L} (hinv : VQHInvariant net st) {i : Fin H} {k : Fin K} {w' : ℝ}
    (hi_cand : i ∈ st.cand)
    (hdist : dist (net.apPos i) (net.userPos k) ≤ net.rTrans)
    (hno_act : ∀ i' ∈ st.active, i' ≠ i → net.rInter < dist (net.apPos i') (net.userPos k))
    (hnew_act : i ∉ st.active → ∀ i₀ l₀ k₀, st.assign i₀ l₀ = some k₀ →
      net.rInter < dist (net.apPos i) (net.userPos k₀)) :
    VQHInvariant net
      { cand := vqhRemoveInterfering net st.cand i k
        active := insert i st.active
        assign := Function.update st.assign i
          (Function.update (st.assign i) (net.cacheAssign k) (some k))
        wTemp := Function.update st.wTemp i w' } := by
  let st' : VQHState H K L :=
    { cand := vqhRemoveInterfering net st.cand i k
      active := insert i st.active
      assign := Function.update st.assign i
        (Function.update (st.assign i) (net.cacheAssign k) (some k))
      wTemp := Function.update st.wTemp i w' }
  change VQHInvariant net st'
  have hmem_sub : ∀ {i₀ l₀ k₀}, st'.assign i₀ l₀ = some k₀ →
      (i₀ = i ∧ l₀ = net.cacheAssign k ∧ k₀ = k) ∨ st.assign i₀ l₀ = some k₀ := by
    intro i₀ l₀ k₀ h
    dsimp only [st'] at h
    rcases eq_or_ne i₀ i with rfl | hi₀
    · rw [Function.update_self] at h
      rcases eq_or_ne l₀ (net.cacheAssign k) with rfl | hl₀
      · rw [Function.update_self] at h; exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
      · rw [Function.update_of_ne hl₀] at h; exact .inr h
    · rw [Function.update_of_ne hi₀] at h; exact .inr h
  refine ⟨fun j hj ↦ (mem_vqhRemoveInterfering_iff ..).mpr ?_, fun j hj l ↦ ?_, fun j hj ↦ ?_,
    fun i₀ l₀ k₀ h ↦ ?_, fun i₀ l₀ k₀ h ↦ ?_, fun i₀ l₀ k₀ h ↦ ?_, fun i₀ l₀ k₀ h i' hi' hne ↦ ?_,
    fun i₀ l₀ k₀ h i' hi' hne ↦ ?_⟩
  · dsimp only [st'] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj_act
    · exact ⟨hi_cand, .inl rfl⟩
    · refine ⟨hinv.active_sub_cand hj_act, ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact .inl rfl
      · exact .inr (hno_act j hj_act hji)
  · dsimp only [st'] at hj ⊢
    have hji : j ≠ i := fun h ↦ hj (by rw [h]; exact Finset.mem_insert_self _ _)
    have hj_not : j ∉ st.active := fun h ↦ hj (Finset.mem_insert_of_mem h)
    rw [Function.update_of_ne hji]; exact hinv.inactive_none j hj_not l
  · dsimp only [st'] at hj ⊢
    rcases Finset.mem_insert.mp hj with hji | hj_act
    · rw [hji]
      exact ⟨k, (mem_vqhLocalSet_iff ..).mpr
        ⟨net.cacheAssign k, by rw [Function.update_self, Function.update_self]⟩⟩
    · rcases eq_or_ne j i with hji | hji
      · rw [hji]
        exact ⟨k, (mem_vqhLocalSet_iff ..).mpr
          ⟨net.cacheAssign k, by rw [Function.update_self, Function.update_self]⟩⟩
      · rw [Function.update_of_ne hji]; exact hinv.active_nonempty j hj_act
  · rcases hmem_sub h with ⟨_, rfl, rfl⟩ | hold
    · rfl
    · exact hinv.assign_profile _ _ _ hold
  · dsimp only [st']
    rcases hmem_sub h with ⟨rfl, _, _⟩ | hold
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hinv.assign_active _ _ _ hold)
  · rcases hmem_sub h with ⟨rfl, _, rfl⟩ | hold
    · exact hdist
    · exact hinv.assign_rTrans _ _ _ hold
  · dsimp only [st'] at hi'
    rcases Finset.mem_insert.mp hi' with hi'_eq | hi'_act
    · rw [hi'_eq] at hne ⊢
      rcases hmem_sub h with ⟨hi₀_eq, _, _⟩ | hold
      · exact absurd hi₀_eq.symm hne
      · by_cases hi_in : i ∈ st.active
        · exact hinv.assign_no_inter_active _ _ _ hold i hi_in hne
        · exact hnew_act hi_in _ _ _ hold
    · rcases hmem_sub h with ⟨hi₀_eq, _, hk₀_eq⟩ | hold
      · rw [hi₀_eq] at hne; rw [hk₀_eq]; exact hno_act i' hi'_act hne
      · exact hinv.assign_no_inter_active _ _ _ hold i' hi'_act hne
  · dsimp only [st'] at hi'
    obtain ⟨hi'_cand, hi'_cond⟩ := (mem_vqhRemoveInterfering_iff ..).mp hi'
    rcases hmem_sub h with ⟨hi₀_eq, _, hk₀_eq⟩ | hold
    · rw [hi₀_eq] at hne; rw [hk₀_eq]; exact hi'_cond.resolve_left hne
    · exact hinv.assign_no_inter_cand _ _ _ hold i' hi'_cand hne

/-- `vqhStep` preserves `VQHInvariant` whenever `pickAP` returns a member of `s`. -/
theorem vqhStep_preserves_invariant {H K L : ℕ} {net : MultiAPNetwork H K L} {t : ℕ}
    {Q : Fin K → ℝ} {pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H}
    (hpick : ∀ s hs, pickAP s hs ∈ s) {st : VQHState H K L} (hinv : VQHInvariant net st)
    (k : Fin K) : VQHInvariant net (vqhStep net t Q pickAP st k) := by
  classical
  unfold vqhStep
  dsimp only
  split_ifs with h1 hcond hw h0 hne
  · exact hinv
  · set i := (Finset.card_eq_one.mp h1).choose
    have hi_spec : vqhInter net st.active k = {i} := (Finset.card_eq_one.mp h1).choose_spec
    have hi_inter : i ∈ vqhInter net st.active k := hi_spec ▸ Finset.mem_singleton_self i
    have hi_act : i ∈ st.active := (mem_vqhInter_iff ..).mp hi_inter |>.1
    have hres := vqhStep_preserves_invariant_accept hinv
      (w' := vqhWsr t Q (Function.update (st.assign i) (net.cacheAssign k) (some k)))
      (hinv.active_sub_cand hi_act) hcond.1
      (fun i' hi' hne' ↦ by
        by_contra hle
        rw [not_lt] at hle
        have himem : i' ∈ vqhInter net st.active k := (mem_vqhInter_iff ..).mpr ⟨hi', hle⟩
        rw [hi_spec, Finset.mem_singleton] at himem
        exact hne' himem)
      (fun hni ↦ False.elim (hni hi_act))
    rwa [Finset.insert_eq_of_mem hi_act] at hres
  · exact hinv
  · set i := pickAP (vqhTrans net st.cand k) hne
    have hi_mem : i ∈ vqhTrans net st.cand k := hpick _ hne
    have ⟨hi_cand, hdist⟩ := (mem_vqhTrans_iff ..).mp hi_mem
    have hno_act : ∀ i' ∈ st.active, i' ≠ i →
        net.rInter < dist (net.apPos i') (net.userPos k) := fun i' hi' _ ↦ by
      by_contra hle
      rw [not_lt] at hle
      have himem : i' ∈ vqhInter net st.active k := (mem_vqhInter_iff ..).mpr ⟨hi', hle⟩
      rw [Finset.card_eq_zero.mp h0] at himem
      exact Finset.notMem_empty _ himem
    have hnew_act : i ∉ st.active → ∀ i₀ l₀ k₀, st.assign i₀ l₀ = some k₀ →
        net.rInter < dist (net.apPos i) (net.userPos k₀) := fun hni i₀ l₀ k₀ hold ↦ by
      have hi₀_act := hinv.assign_active _ _ _ hold
      exact hinv.assign_no_inter_cand _ _ _ hold i hi_cand (fun heq ↦ hni (heq ▸ hi₀_act))
    exact vqhStep_preserves_invariant_accept hinv hi_cand hdist hno_act hnew_act
  · exact hinv
  · exact hinv

/-- Every run of `Algorithm 1` satisfies `VQHInvariant`. -/
theorem vqhRun_invariant {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (Q : Fin K → ℝ)
    (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H) (hpick : ∀ s hs, pickAP s hs ∈ s)
    (order : List (Fin K)) : VQHInvariant net (vqhRun net t Q pickAP order) := by
  rw [vqhRun_def]
  suffices h : ∀ (l : List (Fin K)) (st : VQHState H K L),
      VQHInvariant net st → VQHInvariant net (l.foldl (vqhStep net t Q pickAP) st) from
    h order _ (vqhInit_invariant net)
  intro l
  induction l with
  | nil => intro st hst; exact hst
  | cons a tl ih => intro st hst; exact ih _ (vqhStep_preserves_invariant hpick hst a)

private lemma vqhStep_active_mono {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (Q : Fin K → ℝ)
    (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H) (st : VQHState H K L) (k : Fin K) :
    st.active ⊆ (vqhStep net t Q pickAP st k).active := by
  classical
  unfold vqhStep
  dsimp only
  split_ifs
  all_goals first | exact Finset.Subset.rfl | exact Finset.subset_insert _ _

private lemma vqhStep_of_inter_zero {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ)
    (Q : Fin K → ℝ) (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H)
    {st : VQHState H K L} {k : Fin K} (h0 : (vqhInter net st.active k).card = 0) :
    vqhStep net t Q pickAP st k =
      if hne : (vqhTrans net st.cand k).Nonempty then
        let i := pickAP (vqhTrans net st.cand k) hne
        let m_i' := Function.update (st.assign i) (net.cacheAssign k) (some k)
        { cand := vqhRemoveInterfering net st.cand i k
          active := insert i st.active
          assign := Function.update st.assign i m_i'
          wTemp := Function.update st.wTemp i (vqhWsr t Q m_i') }
      else st := by
  classical
  unfold vqhStep
  dsimp only
  split_ifs <;> first | omega | rfl

private lemma vqhStep_cand_eq_univ_of_active_empty {H K L : ℕ} (net : MultiAPNetwork H K L)
    (t : ℕ) (Q : Fin K → ℝ) (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H)
    {st : VQHState H K L} (hcand : st.cand = Finset.univ) (hact : st.active = ∅) (k : Fin K)
    (hstep : (vqhStep net t Q pickAP st k).active = ∅) :
    (vqhStep net t Q pickAP st k).cand = Finset.univ := by
  classical
  have hcard0 : (vqhInter net st.active k).card = 0 := by simp [vqhInter, hact]
  rw [vqhStep_of_inter_zero net t Q pickAP hcard0] at hstep ⊢
  split_ifs at hstep ⊢
  · simp at hstep
  · exact hcand

/-- If at least one user `k ∈ order` lies within `rTrans` of some AP, then `Algorithm 1` activates
at least one AP. -/
theorem vqhRun_active_nonempty {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ) (Q : Fin K → ℝ)
    (pickAP : ∀ s : Finset (Fin H), s.Nonempty → Fin H) {order : List (Fin K)}
    (hreach : ∃ k ∈ order, ∃ i : Fin H, dist (net.apPos i) (net.userPos k) ≤ net.rTrans) :
    (vqhRun net t Q pickAP order).active.Nonempty := by
  classical
  rw [vqhRun_def]
  suffices h : ∀ (l : List (Fin K)) (st : VQHState H K L),
      (st.active.Nonempty ∨ (st.cand = Finset.univ ∧ st.active = ∅ ∧
        ∃ k ∈ l, ∃ i : Fin H, dist (net.apPos i) (net.userPos k) ≤ net.rTrans)) →
      (l.foldl (vqhStep net t Q pickAP) st).active.Nonempty from
    h order _ (.inr ⟨rfl, rfl, hreach⟩)
  intro l
  induction l with
  | nil =>
    rintro st (hne | ⟨_, _, ⟨k, hk, _⟩⟩)
    · exact hne
    · simp at hk
  | cons a tl ih =>
    intro st hcond
    apply ih
    rcases hcond with hne | ⟨hcand, hact, ⟨k, hk, i, hdist⟩⟩
    · left; exact hne.mono (vqhStep_active_mono net t Q pickAP st a)
    · rcases List.mem_cons.mp hk with rfl | htl
      · left
        have hcard0 : (vqhInter net st.active k).card = 0 := by simp [vqhInter, hact]
        have hne_T : (vqhTrans net st.cand k).Nonempty :=
          ⟨i, (mem_vqhTrans_iff ..).mpr ⟨hcand ▸ Finset.mem_univ i, hdist⟩⟩
        rw [vqhStep_of_inter_zero net t Q pickAP hcard0]
        split_ifs
        exact Finset.insert_nonempty _ _
      · by_cases ha_ne : (vqhStep net t Q pickAP st a).active.Nonempty
        · exact .inl ha_ne
        · rw [Finset.not_nonempty_iff_eq_empty] at ha_ne
          exact .inr ⟨vqhStep_cand_eq_univ_of_active_empty net t Q pickAP hcand hact a ha_ne,
            ha_ne, ⟨k, htl, i, hdist⟩⟩

/-- Activation pattern induced by active APs `st.active`. -/
def vqhPattern {H K L : ℕ} (st : VQHState H K L) (hne : st.active.Nonempty) :
    ActivationPattern H where
  isActive i := decide (i ∈ st.active)
  exists_active := let ⟨i, hi⟩ := hne; ⟨i, decide_eq_true hi⟩

/-- Valid `PatternSchedule` extracted from any `VQHInvariant` state with nonempty `active`. -/
def vqhSchedule {H K L : ℕ} (net : MultiAPNetwork H K L) (st : VQHState H K L)
    (hinv : VQHInvariant net st) (hne : st.active.Nonempty) :
    PatternSchedule net (vqhPattern st hne) where
  subset i := vqhLocalSet (st.assign i.1)
  feasible i := by
    have hi_act : i.1 ∈ st.active := of_decide_eq_true i.2
    refine (net.isFeasibleSubset_iff ..).mpr ⟨hinv.active_nonempty i.1 hi_act, ?_, ?_⟩
    · intro k hk
      obtain ⟨l, hl⟩ := (mem_vqhLocalSet_iff ..).mp hk
      exact (net.mem_servableUsers_iff ..).mpr <| (net.canServe_iff ..).mpr
        ⟨i.2, hinv.assign_rTrans _ _ _ hl, fun i' hi'neq hi'act ↦
          hinv.assign_no_inter_active _ _ _ hl i' (of_decide_eq_true hi'act) hi'neq⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨l₁, hl₁⟩ := (mem_vqhLocalSet_iff ..).mp hk₁
      obtain ⟨l₂, hl₂⟩ := (mem_vqhLocalSet_iff ..).mp hk₂
      have hl_eq : l₁ = l₂ :=
        (hinv.assign_profile _ _ _ hl₁).symm.trans (heq.trans (hinv.assign_profile _ _ _ hl₂))
      subst hl_eq
      exact Option.some.inj (hl₁.symm.trans hl₂)

/-- The rate vector output by `Algorithm 1` (`vqhRateVector`) equals `scheduleRateVector` on the
feasible schedule `vqhSchedule`. -/
theorem vqhRateVector_eq_scheduleRateVector {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ)
    (st : VQHState H K L) (hinv : VQHInvariant net st) (hne : st.active.Nonempty) :
    vqhRateVector t st =
      scheduleRateVector net t (vqhPattern st hne) (vqhSchedule net st hinv hne) :=
  funext fun k ↦ by
    classical
    rw [vqhRateVector_def, scheduleRateVector_def]
    dsimp only
    have hact_eq : (st.cand.filter fun i ↦ i ∈ st.active) = st.active := by
      ext i
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hi ↦ hinv.active_sub_cand hi
    have hzero : ∀ i ∈ st.cand, i ∉ st.cand.filter (fun i ↦ i ∈ st.active) →
        (if k ∈ vqhLocalSet (st.assign i) then instantRate L t (vqhLocalSet (st.assign i)).card
        else 0) = 0 := fun i _ hi ↦ by
      rw [hact_eq] at hi
      have hempty : vqhLocalSet (st.assign i) = ∅ := Finset.eq_empty_of_forall_notMem fun k' hk' ↦
        let ⟨l, hl⟩ := (mem_vqhLocalSet_iff ..).mp hk'
        Option.some_ne_none k' (hl.symm.trans (hinv.inactive_none i hi l))
      simp [hempty]
    rw [← Finset.sum_subset (Finset.filter_subset _ st.cand) hzero, hact_eq]
    symm
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ of_decide_eq_true i.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, decide_eq_true hi⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl

end Papers.arxiv_2603_28372
