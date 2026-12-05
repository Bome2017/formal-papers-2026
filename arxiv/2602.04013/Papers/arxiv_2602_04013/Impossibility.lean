module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Kuznetsov, Pierre Sutra, Guillermo
   Toyos-Marfurt, "Pending Conflicts Make Progress Impossible", arXiv:2602.04013,
   https://arxiv.org/abs/2602.04013, DOI: https://doi.org/10.1016/j.ipl.2026.106668. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04013.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Impossibility of Conflict-Obstruction-Free Consensus (Section 4)

Formalization of the FLP-style bivalency impossibility proof in Section 4 of Petr Kuznetsov,
Pierre Sutra, and Guillermo Toyos-Marfurt, *"Pending Conflicts Make Progress Impossible"*
(`arXiv:2602.04013`, `main.tex` lines 643–1120).

We establish that no read-write shared-memory protocol over three or more processes implements
conflict-obstruction-free (COF) binary consensus (`SolvesCOFConsensus` on
`Cslib.Distributed.SharedMemory.Protocol`). The companion module
`Papers.arxiv_2602_04013.UniversalConstruction` lifts this result to general multi-shot
linearizable `RWImpl` implementations and deduces Corollary 7 (impossibility of COF universal
constructions).

## Main definitions

* `Papers.arxiv_2602_04013.execAt`, `Papers.arxiv_2602_04013.SolvesCOFConsensus`: infinite
  execution schedule and single-shot COF binary consensus specification on
  `Cslib.Distributed.SharedMemory.Protocol` (`main.tex`, Section 4.1).
* `Papers.arxiv_2602_04013.initInput`, `Papers.arxiv_2602_04013.CanReachVia`,
  `Papers.arxiv_2602_04013.IsValent`, `Papers.arxiv_2602_04013.IsUnivalent`,
  `Papers.arxiv_2602_04013.IsBivalent`: initial input vector `(0, 1, 1, …)` and `{p₁, p₂}`-only
  valency notions (`main.tex`, Section 4.2).

## Main results

* `Papers.arxiv_2602_04013.init_config_one_valent` (Lemma 3, `lemma:init_config_1valent`,
  `main.tex` L874–876): the initial configuration `I` with `p₀ ↦ 0` and `p₁, p₂ ↦ 1` is `1`-valent.
* `Papers.arxiv_2602_04013.exists_reachable_bivalent` (Lemma 4, `lemma:init_tobivalent`,
  `main.tex` L892–895): there exists a bivalent configuration reachable from `I`.
* `Papers.arxiv_2602_04013.exists_bivalent_step_p1_p2` (Lemma 5, `lemma:bivalent_to_bivalent`,
  `main.tex` L1001–1005): every reachable bivalent configuration has an enabled step by a process
  in `{p₁, p₂}` reaching a bivalent configuration.
* `Papers.arxiv_2602_04013.no_cof_consensus_protocol`,
  `Papers.arxiv_2602_04013.no_cof_consensus_protocol_of_card` (Theorem 6, `th:no_quasi_cons`,
  `main.tex` L1097–1099): no algorithm implements COF binary consensus in the read-write shared
  memory model of three or more processes.
-/

public section

namespace Papers.arxiv_2602_04013

open Cslib
open Cslib.Distributed.SharedMemory
open Cslib.Distributed.ConcurrentObjects

/-! ### Single-shot COF binary consensus on `Cslib.Distributed.SharedMemory.Protocol` -/

section COFConsensusDefs

variable {P I S : Type*} {Op Resp ObjState : I → Type*}
  {objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)}
  [DecidableEq P] [DecidableEq I]

/-- Configuration reached from `c` after executing the first `k` steps of infinite schedule
`sched : ℕ → P` under protocol `π`. -/
@[expose]
def execAt (π : Protocol P objs S Bool) (c : Config P ObjState S Bool) (sched : ℕ → P) :
    ℕ → Config P ObjState S Bool
  | 0 => c
  | k + 1 => π.step (sched k) (execAt π c sched k)

@[simp]
theorem execAt_zero (π : Protocol P objs S Bool) (c : Config P ObjState S Bool) (sched : ℕ → P) :
    execAt π c sched 0 = c :=
  rfl

@[simp]
theorem execAt_succ (π : Protocol P objs S Bool) (c : Config P ObjState S Bool) (sched : ℕ → P)
    (k : ℕ) :
    execAt π c sched (k + 1) = π.step (sched k) (execAt π c sched k) :=
  rfl

private theorem run_append (π : Protocol P objs S Bool) (ps₁ ps₂ : List P)
    (c : Config P ObjState S Bool) :
    π.run (ps₁ ++ ps₂) c = π.run ps₂ (π.run ps₁ c) := by
  simp only [Protocol.run, List.foldl_append]

theorem run_eq_of_mtr (π : Protocol P objs S Bool) {c c' : Config P ObjState S Bool}
    {ps : List P} (hmtr : π.lts.MTr c ps c') : π.run ps c = c' := by
  induction hmtr with
  | refl => rfl
  | stepL htr _ ih =>
    rw [Protocol.run_cons, htr.2]
    exact ih

theorem canReach_execAt (π : Protocol P objs S Bool) (c : Config P ObjState S Bool)
    (sched : ℕ → P) (k : ℕ) :
    π.lts.CanReach c (execAt π c sched k) := by
  induction k with
  | zero => exact LTS.CanReach.refl _ _
  | succ k ih =>
    obtain ⟨ps₁, h₁⟩ := ih
    obtain ⟨ps₂, h₂⟩ := π.canReach_step (sched k) (execAt π c sched k)
    exact ⟨ps₁ ++ ps₂, h₁.comp _ h₂⟩

theorem execAt_add (π : Protocol P objs S Bool) (c : Config P ObjState S Bool)
    (sched : ℕ → P) (m n : ℕ) :
    execAt π c sched (m + n) = execAt π (execAt π c sched m) (fun k => sched (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, execAt_succ, execAt_succ, ih]

theorem execAt_of_prefix (π : Protocol P objs S Bool) (c : Config P ObjState S Bool)
    (pre : List P) (tail : ℕ → P) :
    let sched : ℕ → P := fun n => if h : n < pre.length then pre[n] else tail (n - pre.length)
    execAt π c sched pre.length = π.run pre c := by
  intro sched
  have htake : ∀ k (hk : k ≤ pre.length),
      execAt π c sched k = π.run (pre.take k) c := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < pre.length := Nat.lt_of_succ_le hk
      have htake_succ : pre.take (k + 1) = pre.take k ++ [pre[k]] :=
        List.take_succ_eq_append_getElem hk_lt
      rw [execAt_succ, ih (Nat.le_of_succ_le hk), htake_succ, run_append,
        Protocol.run_cons, Protocol.run_nil]
      simp only [sched, hk_lt, ↓reduceDIte]
  simpa only [List.take_length] using htake pre.length le_rfl

/-- Conflict-obstruction-free binary consensus specification for a shared-memory protocol `π`
(`main.tex`, Section 4.1): agreement, validity, and COF termination (every process taking
infinitely many steps decides whenever from some point on all active steps are taken by processes
with the same input). -/
structure SolvesCOFConsensus (π : Protocol P objs S Bool) : Prop where
  /-- No reachable configuration decides both `false` and `true`. -/
  agreement : ∀ inp c, π.Reachable inp c → c.Agreed
  /-- Every decided value in a reachable configuration equals some process's input. -/
  validity : ∀ inp c v, π.Reachable inp c → c.Decided v → ∃ q, inp q = v
  /-- Every process scheduled infinitely often eventually decides whenever from some index on all
  active steps are taken by processes sharing its input value. -/
  cofTermination : ∀ (inp : P → Bool) (sched : ℕ → P) (p : P),
    (∀ N : ℕ, ∃ k ≥ N, sched k = p) →
    (∃ K : ℕ, ∀ k ≥ K, (execAt π (π.initConfig inp) sched k).Active (sched k) →
      inp (sched k) = inp p) →
    ∃ k : ℕ, ¬ (execAt π (π.initConfig inp) sched k).Active p

/-- Every wait-free binary consensus protocol also solves COF binary consensus. -/
theorem solvesCOFConsensus_of_waitFree {π : Protocol P objs S Bool}
    (hcons : π.SolvesWaitFreeConsensus) : SolvesCOFConsensus π where
  agreement := hcons.agreement
  validity := hcons.validity
  cofTermination inp sched p hinf _ := by
    by_contra hall_act
    push Not at hall_act
    have hno : ∀ {c : Config P ObjState S Bool}, Acc π.StepRel c →
        ∀ m, execAt π (π.initConfig inp) sched m = c → False := by
      intro c ha
      induction ha with
      | intro c _ ih =>
        intro m hm
        obtain ⟨k, hkm, hkp⟩ := hinf m
        have hreach_mk : ∃ j ≥ m, (execAt π (π.initConfig inp) sched j).Active (sched j) :=
          ⟨k, hkm, hkp.symm ▸ hall_act k⟩
        classical
        let j := Nat.find hreach_mk
        have hj_spec : j ≥ m ∧ (execAt π (π.initConfig inp) sched j).Active (sched j) :=
          Nat.find_spec hreach_mk
        have heq_j : execAt π (π.initConfig inp) sched j = c := by
          have hstep : ∀ t, m ≤ t → t ≤ j → execAt π (π.initConfig inp) sched t = c := by
            intro t hmt htj
            induction t, hmt using Nat.le_induction with
            | base => exact hm
            | succ u hmu ihu =>
              have hu_inact : ¬ (execAt π (π.initConfig inp) sched u).Active (sched u) := fun ha =>
                Nat.find_min hreach_mk (by omega : u < j) ⟨hmu, ha⟩
              rw [execAt_succ, π.step_of_not_active hu_inact]
              exact ihu (by omega)
          exact hstep j hj_spec.1 le_rfl
        have hact_c : c.Active (sched j) := heq_j ▸ hj_spec.2
        exact ih (π.step (sched j) c) ⟨sched j, hact_c, rfl⟩ (j + 1)
          (by rw [execAt_succ, heq_j])
    exact hno (hcons.waitFree inp) 0 rfl

/-- Indistinguishability of single steps on a process subset `S_p`. -/
theorem step_indistinguishable (π : Protocol P objs S Bool) {S_p : Set P}
    {c₁ c₂ : Config P ObjState S Bool} {q : P} (hq : q ∈ S_p)
    (hmem : c₁.mem = c₂.mem) (hproc : ∀ p ∈ S_p, c₁.proc p = c₂.proc p) :
    (π.step q c₁).mem = (π.step q c₂).mem ∧
      ∀ p ∈ S_p, (π.step q c₁).proc p = (π.step q c₂).proc p := by
  have hq_eq : c₁.proc q = c₂.proc q := hproc q hq
  by_cases hact₁ : c₁.Active q
  · have hact₂ : c₂.Active q := by simpa only [Config.Active, ← hq_eq] using hact₁
    rw [π.step_of_active hact₁, π.step_of_active hact₂]
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [hmem]
      rw [hq_eq]
    · rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, hmem]
        rw [hq_eq]
      · simp only [Function.update_of_ne hpq, hproc p hp]
  · have hact₂ : ¬ c₂.Active q := by simpa only [Config.Active, ← hq_eq] using hact₁
    rw [π.step_of_not_active hact₁, π.step_of_not_active hact₂]
    exact ⟨hmem, hproc⟩

/-- Indistinguishability of `S_p`-only finite runs. -/
theorem run_indistinguishable (π : Protocol P objs S Bool) {S_p : Set P}
    (ps : List P) (hps : ∀ q ∈ ps, q ∈ S_p)
    {c₁ c₂ : Config P ObjState S Bool}
    (hmem : c₁.mem = c₂.mem) (hproc : ∀ p ∈ S_p, c₁.proc p = c₂.proc p) :
    (π.run ps c₁).mem = (π.run ps c₂).mem ∧
      ∀ p ∈ S_p, (π.run ps c₁).proc p = (π.run ps c₂).proc p := by
  induction ps generalizing c₁ c₂ with
  | nil => exact ⟨hmem, hproc⟩
  | cons q rest ih =>
    have hq : q ∈ S_p := hps q List.mem_cons_self
    have hrest : ∀ r ∈ rest, r ∈ S_p := fun r hr => hps r (List.mem_cons_of_mem q hr)
    obtain ⟨hmem', hproc'⟩ := step_indistinguishable π hq hmem hproc
    exact ih hrest hmem' hproc'

/-- Indistinguishability of `S_p`-only infinite schedules at every index `k`. -/
theorem execAt_indistinguishable (π : Protocol P objs S Bool) {S_p : Set P}
    (sched : ℕ → P) (hsched : ∀ k, sched k ∈ S_p)
    {c₁ c₂ : Config P ObjState S Bool}
    (hmem : c₁.mem = c₂.mem) (hproc : ∀ p ∈ S_p, c₁.proc p = c₂.proc p) (k : ℕ) :
    (execAt π c₁ sched k).mem = (execAt π c₂ sched k).mem ∧
      ∀ p ∈ S_p, (execAt π c₁ sched k).proc p = (execAt π c₂ sched k).proc p := by
  induction k with
  | zero => exact ⟨hmem, hproc⟩
  | succ k ih =>
    exact step_indistinguishable π (hsched k) ih.1 ih.2

/-- Running a single process `p` solo from any reachable configuration of a COF consensus
protocol eventually decides some value `v : Bool`. -/
theorem exists_solo_decided {π : Protocol P objs S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {c : Config P ObjState S Bool}
    (hr : π.Reachable inp c) (p : P) :
    ∃ k : ℕ, ∃ v : Bool, ((execAt π c (fun _ => p) k).proc p).decided = some v := by
  obtain ⟨pre, hmtr⟩ := hr
  have hrun : π.run pre (π.initConfig inp) = c := run_eq_of_mtr π hmtr
  let sched : ℕ → P := fun n => if h : n < pre.length then pre[n] else p
  have hpre_eq : execAt π (π.initConfig inp) sched pre.length = c := by
    rw [← hrun]
    exact execAt_of_prefix π (π.initConfig inp) pre (fun _ => p)
  have hinf : ∀ N, ∃ k ≥ N, sched k = p := fun N =>
    ⟨max N pre.length, le_max_left _ _, by
      have hnotlt : ¬ max N pre.length < pre.length := not_lt.mpr (le_max_right _ _)
      simp only [sched, hnotlt, ↓reduceDIte]⟩
  have hnoc : ∃ K, ∀ k ≥ K, (execAt π (π.initConfig inp) sched k).Active (sched k) →
      inp (sched k) = inp p :=
    ⟨pre.length, fun k hk _ => by
      have hnotlt : ¬ k < pre.length := not_lt.mpr hk
      simp only [sched, hnotlt, ↓reduceDIte]⟩
  obtain ⟨m, hm_inact⟩ := hcons.cofTermination inp sched p hinf hnoc
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hm_inact
  let d := m - pre.length
  have hle : m ≤ pre.length + d := by omega
  have hreach_md : π.lts.CanReach (execAt π (π.initConfig inp) sched m)
      (execAt π (π.initConfig inp) sched (pre.length + d)) := by
    have hsplit : pre.length + d = m + (pre.length + d - m) := by omega
    rw [hsplit, execAt_add]
    exact canReach_execAt π _ _ _
  have hv_md : ((execAt π (π.initConfig inp) sched (pre.length + d)).proc p).decided = some v :=
    π.procDecided_stable hv hreach_md
  have htail_eq : execAt π (π.initConfig inp) sched (pre.length + d) =
      execAt π c (fun _ => p) d := by
    rw [execAt_add, hpre_eq]
    congr 1
    funext k
    have hnotlt : ¬ pre.length + k < pre.length := by omega
    simp only [sched, hnotlt, ↓reduceDIte]
  rw [htail_eq] at hv_md
  exact ⟨d, v, hv_md⟩

/-- Reachability via a finite `S_p`-only execution fragment (`C ⇝^π C'` with `π` `S_p`-only in
`main.tex`, Section 4.2). -/
@[expose]
def CanReachVia (π : Protocol P objs S Bool) (S_p : Set P)
    (c c' : Config P ObjState S Bool) : Prop :=
  ∃ ps : List P, (∀ q ∈ ps, q ∈ S_p) ∧ π.run ps c = c'

theorem CanReachVia.refl (π : Protocol P objs S Bool) (S_p : Set P)
    (c : Config P ObjState S Bool) : CanReachVia π S_p c c :=
  ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩

theorem CanReachVia.trans {π : Protocol P objs S Bool} {S_p : Set P}
    {c₁ c₂ c₃ : Config P ObjState S Bool}
    (h₁ : CanReachVia π S_p c₁ c₂) (h₂ : CanReachVia π S_p c₂ c₃) :
    CanReachVia π S_p c₁ c₃ := by
  obtain ⟨ps₁, hps₁, rfl⟩ := h₁
  obtain ⟨ps₂, hps₂, rfl⟩ := h₂
  exact ⟨ps₁ ++ ps₂, fun q hq => (List.mem_append.mp hq).elim (hps₁ q) (hps₂ q),
    run_append π ps₁ ps₂ c₁⟩

theorem CanReachVia.single {π : Protocol P objs S Bool} {S_p : Set P}
    {q : P} (hq : q ∈ S_p) (c : Config P ObjState S Bool) :
    CanReachVia π S_p c (π.step q c) :=
  ⟨[q], fun r hr => by rw [List.mem_singleton.mp hr]; exact hq, rfl⟩

theorem CanReachVia.canReach {π : Protocol P objs S Bool} {S_p : Set P}
    {c c' : Config P ObjState S Bool} (h : CanReachVia π S_p c c') :
    π.lts.CanReach c c' := by
  obtain ⟨ps, _, rfl⟩ := h
  exact π.canReach_run ps c

theorem canReachVia_execAt (π : Protocol P objs S Bool) {S_p : Set P}
    (c : Config P ObjState S Bool) (sched : ℕ → P) (hsched : ∀ k, sched k ∈ S_p) (k : ℕ) :
    CanReachVia π S_p c (execAt π c sched k) := by
  induction k with
  | zero => exact CanReachVia.refl π S_p c
  | succ k ih => exact ih.trans (CanReachVia.single (hsched k) _)

end COFConsensusDefs

/-! ### Valency framework and Lemmas 3, 4, 5, Theorem 6 (Section 4.2) -/

section ValencyAndImpossibility

variable {P I S : Type*} {Val : I → Type*} {init : ∀ i, Val i}
  [DecidableEq P] [DecidableEq I]

/-- Initial input vector `I` (`main.tex`, Section 4.2): process `p₀` proposes `0` (`false`) and
every other process (in particular `p₁` and `p₂`) proposes `1` (`true`). On `Fin 3` with
`p₀ = 0, p₁ = 1, p₂ = 2`, this is `(0, 1, 1)`. -/
@[expose]
def initInput (p₀ : P) : P → Bool :=
  fun p => decide (p ≠ p₀)

@[simp]
theorem initInput_self (p₀ : P) : initInput p₀ p₀ = false := by
  simp only [initInput, ne_eq, not_true_eq_false, decide_false]

theorem initInput_of_ne {p₀ p : P} (h : p ≠ p₀) : initInput p₀ p = true := by
  simp only [initInput, ne_eq, h, not_false_eq_true, decide_true]

/-- Configuration `c` is `v`-valent with respect to `{p₁, p₂}` (`main.tex`, Section 4.2, L824–825):
no `{p₁, p₂}`-only sequence from `c` reaches a `(!v)`-deciding configuration. -/
@[expose]
def IsValent (π : Protocol P (fun i => registerObj (init i)) S Bool) (p₁ p₂ : P)
    (c : Config P Val S Bool) (v : Bool) : Prop :=
  ∀ c', CanReachVia π ({p₁, p₂} : Set P) c c' → ¬ c'.Decided (!v)

/-- Configuration `c` is univalent if it is `0`-valent or `1`-valent (`main.tex`, L827). -/
@[expose]
def IsUnivalent (π : Protocol P (fun i => registerObj (init i)) S Bool) (p₁ p₂ : P)
    (c : Config P Val S Bool) : Prop :=
  IsValent π p₁ p₂ c false ∨ IsValent π p₁ p₂ c true

/-- Configuration `c` is bivalent if it is neither `0`-valent nor `1`-valent (`main.tex`, L830). -/
@[expose]
def IsBivalent (π : Protocol P (fun i => registerObj (init i)) S Bool) (p₁ p₂ : P)
    (c : Config P Val S Bool) : Prop :=
  ¬ IsUnivalent π p₁ p₂ c

theorem isBivalent_iff (π : Protocol P (fun i => registerObj (init i)) S Bool) (p₁ p₂ : P)
    (c : Config P Val S Bool) :
    IsBivalent π p₁ p₂ c ↔
      (∃ c₀, CanReachVia π ({p₁, p₂} : Set P) c c₀ ∧ c₀.Decided false) ∧
      (∃ c₁, CanReachVia π ({p₁, p₂} : Set P) c c₁ ∧ c₁.Decided true) := by
  simp only [IsBivalent, IsUnivalent, IsValent, not_or, not_forall, not_not, Bool.not_false,
    Bool.not_true, exists_prop]
  exact and_comm

/-- `{p₁, p₂}`-only descendants of a `v`-valent configuration remain `v`-valent
(`main.tex`, L832). -/
theorem IsValent.mono {π : Protocol P (fun i => registerObj (init i)) S Bool}
    {p₁ p₂ : P} {c c' : Config P Val S Bool} {v : Bool}
    (hv : IsValent π p₁ p₂ c v) (hreach : CanReachVia π ({p₁, p₂} : Set P) c c') :
    IsValent π p₁ p₂ c' v :=
  fun c'' hreach' => hv c'' (hreach.trans hreach')

/-- Any reachable `v`-deciding configuration is `v`-valent by Agreement. -/
theorem isValent_of_decided {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ : P} {c : Config P Val S Bool}
    (hr : π.Reachable inp c) {v : Bool} (hdec : c.Decided v) :
    IsValent π p₁ p₂ c v := by
  intro c' hreach hdec_opp
  obtain ⟨q, hq⟩ := hdec
  have hq' : c'.Decided v := ⟨q, π.procDecided_stable hq hreach.canReach⟩
  have heq := hcons.agreement inp c' (hr.trans hreach.canReach) v (!v) hq' hdec_opp
  exact Bool.not_ne_self v heq.symm

/-- Every process in a reachable bivalent configuration is still active (undecided). -/
theorem isBivalent_active {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ : P} {c : Config P Val S Bool}
    (hr : π.Reachable inp c) (hbiv : IsBivalent π p₁ p₂ c) (q : P) :
    c.Active q := by
  simp only [Config.Active]
  cases hd : (c.proc q).decided with
  | none => rfl
  | some v =>
    have hval : IsValent π p₁ p₂ c v := isValent_of_decided hcons hr ⟨q, hd⟩
    cases v with
    | false => exact False.elim (hbiv (Or.inl hval))
    | true => exact False.elim (hbiv (Or.inr hval))

/-- No reachable configuration can be simultaneously `0`-valent and `1`-valent. -/
theorem not_isValent_false_and_true {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ : P} {c : Config P Val S Bool}
    (hr : π.Reachable inp c) (h0 : IsValent π p₁ p₂ c false) (h1 : IsValent π p₁ p₂ c true) :
    False := by
  obtain ⟨k, v, hv⟩ := exists_solo_decided hcons hr p₁
  have hreach : CanReachVia π ({p₁, p₂} : Set P) c (execAt π c (fun _ => p₁) k) :=
    canReachVia_execAt π c (fun _ => p₁) (fun _ => Set.mem_insert p₁ {p₂}) k
  cases v with
  | false => exact h1 _ hreach ⟨p₁, hv⟩
  | true => exact h0 _ hreach ⟨p₁, hv⟩

/-- Running a witness process `w ∈ {p₁, p₂}` solo from a reachable `v`-valent configuration
decides `v`. -/
private theorem solo_decides_of_isValent {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ w : P} (hw : w ∈ ({p₁, p₂} : Set P))
    {c : Config P Val S Bool} (hr : π.Reachable inp c) {v : Bool} (hval : IsValent π p₁ p₂ c v) :
    ∃ k : ℕ, ((execAt π c (fun _ => w) k).proc w).decided = some v := by
  obtain ⟨k, d, hd⟩ := exists_solo_decided hcons hr w
  have hreach : CanReachVia π ({p₁, p₂} : Set P) c (execAt π c (fun _ => w) k) :=
    canReachVia_execAt π c (fun _ => w) (fun _ => hw) k
  have hdv : d = v := by
    cases d <;> cases v
    · rfl
    · exact False.elim (hval _ hreach ⟨w, hd⟩)
    · exact False.elim (hval _ hreach ⟨w, hd⟩)
    · rfl
  exact ⟨k, hdv ▸ hd⟩

/-- Two reachable configurations with opposite valencies cannot be indistinguishable to any
witness process `w ∈ {p₁, p₂}`. -/
private theorem not_opposite_valent_of_indistinguishable
    {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ w : P} (hw : w ∈ ({p₁, p₂} : Set P))
    {c₀ c₁ : Config P Val S Bool} (hr₀ : π.Reachable inp c₀) (hr₁ : π.Reachable inp c₁)
    (hv₀ : IsValent π p₁ p₂ c₀ false) (hv₁ : IsValent π p₁ p₂ c₁ true)
    (hmem : c₀.mem = c₁.mem) (hproc : c₀.proc w = c₁.proc w) : False := by
  obtain ⟨k₀, hk₀⟩ := solo_decides_of_isValent hcons hw hr₀ hv₀
  obtain ⟨k₁, hk₁⟩ := solo_decides_of_isValent hcons hw hr₁ hv₁
  let k := max k₀ k₁
  have hreach₀ : π.lts.CanReach (execAt π c₀ (fun _ => w) k₀) (execAt π c₀ (fun _ => w) k) := by
    have hs : k = k₀ + (k - k₀) := by omega
    rw [hs, execAt_add]
    exact canReach_execAt π _ _ _
  have hreach₁ : π.lts.CanReach (execAt π c₁ (fun _ => w) k₁) (execAt π c₁ (fun _ => w) k) := by
    have hs : k = k₁ + (k - k₁) := by omega
    rw [hs, execAt_add]
    exact canReach_execAt π _ _ _
  have hd₀ : ((execAt π c₀ (fun _ => w) k).proc w).decided = some false :=
    π.procDecided_stable hk₀ hreach₀
  have hd₁ : ((execAt π c₁ (fun _ => w) k).proc w).decided = some true :=
    π.procDecided_stable hk₁ hreach₁
  have hind := (execAt_indistinguishable π (S_p := ({w} : Set P)) (fun _ => w)
    (fun _ => Set.mem_singleton w) hmem
    (fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hproc) k).2 w (Set.mem_singleton w)
  have heq : (some false : Option Bool) = some true := by
    rw [← hd₀, ← hd₁, hind]
  exact Bool.noConfusion (Option.some.inj heq)

/-- **Lemma 3 (`lemma:init_config_1valent`, `main.tex` L874–876)**: The initial configuration `I`
with input vector `initInput p₀` (`p₀ ↦ 0`, all other processes `↦ 1`, i.e., `(0, 1, 1)` on 3
processes) is `1`-valent. -/
theorem init_config_one_valent
    {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {p₀ p₁ p₂ : P} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) :
    IsValent π p₁ p₂ (π.initConfig (initInput p₀)) true := by
  intro c' ⟨ps, hps, hrun⟩ ⟨q, hq⟩
  have hrun_unch : ∀ (ls : List P) (c : Config P Val S Bool),
      (∀ x ∈ ls, x ≠ q) → (π.run ls c).proc q = c.proc q := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro c hxs
      rw [Protocol.run_cons, ih _ (fun y hy => hxs y (List.mem_cons_of_mem x hy)),
        π.step_proc_of_ne c (hxs x List.mem_cons_self).symm]
  have hq_mem : q ∈ ({p₁, p₂} : Set P) := by
    by_contra hq_notin
    have hinit_q := hrun_unch ps (π.initConfig (initInput p₀))
      (fun x hx heq => hq_notin (heq ▸ hps x hx))
    rw [hrun] at hinit_q
    rw [hinit_q] at hq
    simp only [Protocol.initConfig, reduceCtorEq] at hq
  let inp₁ : P → Bool := fun _ => true
  have hproc_eq : ∀ p ∈ ({p₁, p₂} : Set P),
      (π.initConfig (initInput p₀)).proc p = (π.initConfig inp₁).proc p := by
    intro p hp
    have hp0 : p ≠ p₀ := by
      rcases hp with rfl | rfl
      · exact h01.symm
      · exact h02.symm
    simp only [Protocol.initConfig, initInput_of_ne hp0, inp₁]
  have hind := run_indistinguishable π ps hps
    (c₁ := π.initConfig (initInput p₀)) (c₂ := π.initConfig inp₁) rfl hproc_eq
  have hq_in₁ : ((π.run ps (π.initConfig inp₁)).proc q).decided = some false := by
    rw [← hind.2 q hq_mem, hrun]
    exact hq
  obtain ⟨r, hr_val⟩ := hcons.validity inp₁ (π.run ps (π.initConfig inp₁)) false
    (π.reachable_run inp₁ ps) ⟨q, hq_in₁⟩
  exact Bool.noConfusion hr_val

/-- Discrete intermediate-value helper: along a finite sequence of univalent configurations
starting `1`-valent and ending `0`-valent (none simultaneously both), there is an index `s`
transitioning from `1`-valent to `0`-valent. -/
private theorem exists_switch_true_false {n : ℕ} {P0 P1 : ℕ → Prop}
    (hstart : P1 0) (hend : P0 n)
    (huniv : ∀ i ≤ n, P0 i ∨ P1 i)
    (hdisj : ∀ i ≤ n, ¬ (P0 i ∧ P1 i)) :
    ∃ s < n, P1 s ∧ P0 (s + 1) := by
  by_contra hno
  push Not at hno
  have hall : ∀ i ≤ n, P1 i := by
    intro i
    induction i with
    | zero => intro _; exact hstart
    | succ k ih =>
      intro hk
      have hk1 : P1 k := ih (by omega)
      exact (huniv (k + 1) hk).resolve_left (hno k (by omega) hk1)
  exact hdisj n le_rfl ⟨hend, hall n le_rfl⟩

/-- Discrete intermediate-value helper: transitioning from `0`-valent at `0` to `1`-valent at
`n`. -/
private theorem exists_switch_false_true {n : ℕ} {P0 P1 : ℕ → Prop}
    (hstart : P0 0) (hend : P1 n)
    (huniv : ∀ i ≤ n, P0 i ∨ P1 i)
    (hdisj : ∀ i ≤ n, ¬ (P0 i ∧ P1 i)) :
    ∃ s < n, P0 s ∧ P1 (s + 1) :=
  exists_switch_true_false (P0 := P1) (P1 := P0) hstart hend
    (fun i hi => (huniv i hi).symm) (fun i hi h => hdisj i hi h.symm)

/-- **Lemma 4 (`lemma:init_tobivalent`, `main.tex` L892–895)**: There exists a bivalent
configuration reachable from the initial configuration `I = π.initConfig (initInput p₀)`. -/
theorem exists_reachable_bivalent
    {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {p₀ p₁ p₂ : P}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    ∃ c, π.Reachable (initInput p₀) c ∧ IsBivalent π p₁ p₂ c := by
  by_contra hall_univ
  push Not at hall_univ
  -- Every reachable configuration is univalent.
  have huniv : ∀ c, π.Reachable (initInput p₀) c → IsUnivalent π p₁ p₂ c := fun c hr =>
    not_not.mp (hall_univ c hr)
  let I₀ := π.initConfig (initInput p₀)
  have hI_1val : IsValent π p₁ p₂ I₀ true := init_config_one_valent hcons h01 h02
  -- Step 1: Run `p₀` solo from `I₀`; by COF termination and validity, `p₀` decides `0`.
  obtain ⟨k₀, v₀, hv₀⟩ := exists_solo_decided hcons (π.reachable_initConfig (initInput p₀)) p₀
  have hv₀_false : v₀ = false := by
    let inp₀ : P → Bool := fun _ => false
    have hind := execAt_indistinguishable π (S_p := ({p₀} : Set P)) (fun _ => p₀)
      (fun _ => Set.mem_singleton p₀) (c₁ := I₀) (c₂ := π.initConfig inp₀) rfl
      (fun p hp => by
        rw [Set.mem_singleton_iff.mp hp]
        simp only [I₀, Protocol.initConfig, initInput_self, inp₀]) k₀
    have hv₀' : ((execAt π (π.initConfig inp₀) (fun _ => p₀) k₀).proc p₀).decided = some v₀ := by
      rw [← hind.2 p₀ (Set.mem_singleton p₀)]
      exact hv₀
    have hreach₀ : π.Reachable inp₀ (execAt π (π.initConfig inp₀) (fun _ => p₀) k₀) :=
      (π.reachable_initConfig inp₀).trans (canReach_execAt π _ _ _)
    obtain ⟨q, hq⟩ := hcons.validity inp₀ _ v₀ hreach₀ ⟨p₀, hv₀'⟩
    exact hq.symm
  subst hv₀_false
  let σ : ℕ → Config P Val S Bool := execAt π I₀ (fun _ => p₀)
  have hσ_reach : ∀ i, π.Reachable (initInput p₀) (σ i) := fun i =>
    (π.reachable_initConfig (initInput p₀)).trans (canReach_execAt π I₀ (fun _ => p₀) i)
  have hD0_0val : IsValent π p₁ p₂ (σ k₀) false :=
    isValent_of_decided hcons (hσ_reach k₀) ⟨p₀, hv₀⟩
  -- Step 2: Find critical step `e` of `p₀` switching from `1`-valent `C` to `0`-valent `C₀`.
  obtain ⟨r, _, hC_1val, hC0_0val⟩ := exists_switch_true_false (n := k₀)
    (P0 := fun i => IsValent π p₁ p₂ (σ i) false)
    (P1 := fun i => IsValent π p₁ p₂ (σ i) true)
    hI_1val hD0_0val
    (fun i _ => huniv (σ i) (hσ_reach i))
    (fun i _ h => not_isValent_false_and_true hcons (hσ_reach i) h.1 h.2)
  let C := σ r
  let C₀ := σ (r + 1)
  have hC_reach : π.Reachable (initInput p₀) C := hσ_reach r
  have hC0_eq : C₀ = π.step p₀ C := rfl
  have hp0_act_C : C.Active p₀ := by
    by_contra hnotact
    have heq : C₀ = C := by rw [hC0_eq, π.step_of_not_active hnotact]
    exact not_isValent_false_and_true hcons hC_reach (heq ▸ hC0_0val) hC_1val
  -- Step 3: Run `p₁` solo from `C` until `p₁` decides `1` at `D₁ = Z k`.
  obtain ⟨k, v₁, hv₁⟩ := exists_solo_decided hcons hC_reach p₁
  let Z : ℕ → Config P Val S Bool := execAt π C (fun _ => p₁)
  have hZ_via : ∀ i, CanReachVia π ({p₁, p₂} : Set P) C (Z i) := fun i =>
    canReachVia_execAt π C (fun _ => p₁) (fun _ => Set.mem_insert p₁ {p₂}) i
  have hZ_reach : ∀ i, π.Reachable (initInput p₀) (Z i) := fun i =>
    hC_reach.trans (hZ_via i).canReach
  have hZ_1val : ∀ i, IsValent π p₁ p₂ (Z i) true := fun i => hC_1val.mono (hZ_via i)
  have hv₁_true : v₁ = true := by
    cases v₁ with
    | false => exact False.elim (hC_1val (Z k) (hZ_via k) ⟨p₁, hv₁⟩)
    | true => rfl
  subst hv₁_true
  -- Step 4: Apply `p₀`'s critical step `e` to each `Z i`, forming `Z' i`.
  let Z' : ℕ → Config P Val S Bool := fun i => π.step p₀ (Z i)
  have hZ'_reach : ∀ i, π.Reachable (initInput p₀) (Z' i) := fun i =>
    (hZ_reach i).trans (π.canReach_step p₀ (Z i))
  have hZ'0_0val : IsValent π p₁ p₂ (Z' 0) false := hC0_0val
  have hZ'k_1val : IsValent π p₁ p₂ (Z' k) true := by
    have hp1_dec : ((Z' k).proc p₁).decided = some true := by
      dsimp only [Z']
      rw [π.step_proc_of_ne (Z k) h01.symm]
      exact hv₁
    exact isValent_of_decided hcons (hZ'_reach k) ⟨p₁, hp1_dec⟩
  -- Find index `s < k` where `Z' s` is `0`-valent and `Z' (s + 1)` is `1`-valent.
  obtain ⟨s, _, hZs'_0val, hZs1'_1val⟩ := exists_switch_false_true (n := k)
    (P0 := fun i => IsValent π p₁ p₂ (Z' i) false)
    (P1 := fun i => IsValent π p₁ p₂ (Z' i) true)
    hZ'0_0val hZ'k_1val
    (fun i _ => huniv (Z' i) (hZ'_reach i))
    (fun i _ h => not_isValent_false_and_true hcons (hZ'_reach i) h.1 h.2)
  -- `p₀` never stepped along `Z`, so `p₀` has the exact same local state and is active in `Z s`.
  have hp0_proc_Z : ∀ i, (Z i).proc p₀ = C.proc p₀ := fun i => by
    induction i with
    | zero => rfl
    | succ j ih =>
      simp only [Z, execAt_succ, π.step_proc_of_ne _ h01]
      exact ih
  have hp0_act_Zs : (Z s).Active p₀ := by
    simpa only [Config.Active, hp0_proc_Z s] using hp0_act_C
  have hp0_act_Zs1 : (Z (s + 1)).Active p₀ := by
    simpa only [Config.Active, hp0_proc_Z (s + 1)] using hp0_act_C
  have hp1_act_Zs : (Z s).Active p₁ := by
    by_contra hnotact
    have heq : Z (s + 1) = Z s := by
      simp only [Z, execAt_succ, π.step_of_not_active hnotact]
    have heq' : Z' (s + 1) = Z' s := congrArg (π.step p₀) heq
    exact not_isValent_false_and_true hcons (hZ'_reach s) hZs'_0val (heq' ▸ hZs1'_1val)
  have hp1_act_Zs' : (Z' s).Active p₁ := (π.active_step_of_ne h01.symm).mpr hp1_act_Zs
  let H := π.step p₁ (Z' s)
  have hH_via : CanReachVia π ({p₁, p₂} : Set P) (Z' s) H :=
    CanReachVia.single (Set.mem_insert p₁ {p₂}) (Z' s)
  have hH_reach : π.Reachable (initInput p₀) H := (hZ'_reach s).trans hH_via.canReach
  have hH_0val : IsValent π p₁ p₂ H false := hZs'_0val.mono hH_via
  have hZs1_1val : IsValent π p₁ p₂ (Z (s + 1)) true := hZ_1val (s + 1)
  -- Step 5: Analyze the register operations `e` (by `p₀` at `Z s`) and `e'` (by `p₁` at `Z s`).
  have hp2_mem : p₂ ∈ ({p₁, p₂} : Set P) := Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂)
  cases hop0 : π.op p₀ ((Z s).proc p₀).state with
  | read =>
    -- If `e` is a read, `Z' s` and `Z s` agree on shared memory, so `H` and `Z (s + 1)` are
    -- indistinguishable to `p₂`, contradicting opposite valencies.
    have hmem_Zs' : (Z' s).mem = (Z s).mem := by
      dsimp only [Z']
      rw [π.step_of_active hp0_act_Zs]
      simp only [hop0, registerObj, Function.update_eq_self]
    have hproc_p1_Zs' : (Z' s).proc p₁ = (Z s).proc p₁ := π.step_proc_of_ne (Z s) h01.symm
    have hproc_p2_Zs' : (Z' s).proc p₂ = (Z s).proc p₂ := π.step_proc_of_ne (Z s) h02.symm
    have hind_H := step_indistinguishable π (S_p := ({p₁, p₂} : Set P))
      (Set.mem_insert p₁ {p₂}) hmem_Zs' (fun p hp => by
        rcases hp with rfl | rfl
        · exact hproc_p1_Zs'
        · exact hproc_p2_Zs')
    exact not_opposite_valent_of_indistinguishable hcons hp2_mem hH_reach (hZ_reach (s + 1))
      hH_0val hZs1_1val hind_H.1 (hind_H.2 p₂ hp2_mem)
  | write v₀w =>
    cases hop1 : π.op p₁ ((Z s).proc p₁).state with
    | read =>
      -- If `e'` is a read, `Z (s + 1)` and `Z s` agree on shared memory, so `Z' s` and `Z' (s + 1)`
      -- are indistinguishable to `p₂`, contradicting opposite valencies.
      have hmem_Zs1 : (Z (s + 1)).mem = (Z s).mem := by
        have hstep : Z (s + 1) = π.step p₁ (Z s) := rfl
        rw [hstep, π.step_of_active hp1_act_Zs]
        simp only [hop1, registerObj, Function.update_eq_self]
      have hproc_p0_Zs1 : (Z (s + 1)).proc p₀ = (Z s).proc p₀ :=
        π.step_proc_of_ne (Z s) h01
      have hproc_p2_Zs1 : (Z (s + 1)).proc p₂ = (Z s).proc p₂ :=
        π.step_proc_of_ne (Z s) h12.symm
      have hind_Z' := step_indistinguishable π (S_p := ({p₀, p₂} : Set P))
        (Set.mem_insert p₀ {p₂}) hmem_Zs1.symm (fun p hp => by
          rcases hp with rfl | rfl
          · exact hproc_p0_Zs1.symm
          · exact hproc_p2_Zs1.symm)
      exact not_opposite_valent_of_indistinguishable hcons hp2_mem (hZ'_reach s) (hZ'_reach (s + 1))
        hZs'_0val hZs1'_1val hind_Z'.1
        (hind_Z'.2 p₂ (Set.mem_insert_of_mem p₀ (Set.mem_singleton p₂)))
    | write v₁w =>
      -- Both `e` and `e'` are writes. Split on whether they target the same register `m = m'`.
      by_cases htarget : π.target p₀ ((Z s).proc p₀).state = π.target p₁ ((Z s).proc p₁).state
      · -- Same register (`m = m'`): `p₀`'s write overwrites `p₁`'s write, so `Z' s` and
        -- `Z' (s + 1)` have identical shared memory and identical local state for `p₂`.
        have hmem_eq : (Z' s).mem = (Z' (s + 1)).mem := by
          dsimp only [Z']
          rw [π.step_of_active hp0_act_Zs, π.step_of_active hp0_act_Zs1]
          have hZs1_step : Z (s + 1) = π.step p₁ (Z s) := rfl
          rw [hZs1_step, π.step_proc_of_ne (Z s) h01, π.step_of_active hp1_act_Zs]
          simp only [hop0, hop1, registerObj]
          -- Generalize the shared target register to apply `Function.update_idem`.
          have hcast : ∀ {i₀ i₁ : I} (heq : i₀ = i₁) (w₀ : Val i₀) (w₁ : Val i₁)
              (m : ∀ i, Val i),
              Function.update m i₀ w₀ = Function.update (Function.update m i₁ w₁) i₀ w₀ := by
            rintro i₀ _ rfl w₀ w₁ m
            exact (Function.update_idem w₁ w₀ m).symm
          exact hcast htarget v₀w v₁w (Z s).mem
        have hp2_eq : (Z' s).proc p₂ = (Z' (s + 1)).proc p₂ := by
          dsimp only [Z']
          rw [π.step_proc_of_ne (Z s) h02.symm, π.step_proc_of_ne (Z (s + 1)) h02.symm]
          exact (π.step_proc_of_ne (Z s) h12.symm).symm
        exact not_opposite_valent_of_indistinguishable hcons hp2_mem (hZ'_reach s)
          (hZ'_reach (s + 1)) hZs'_0val hZs1'_1val hmem_eq hp2_eq
      · -- Different registers (`m ≠ m'`): `e` and `e'` commute, so `H = Z' (s + 1)`.
        have hcomm : H = Z' (s + 1) :=
          π.step_comm_of_ne_target hp0_act_Zs hp1_act_Zs h01 htarget
        exact not_isValent_false_and_true hcons hH_reach hH_0val (hcomm ▸ hZs1'_1val)

/-- Core register-case contradiction used in Lemma 5 when `step p C` is `v`-valent and `step q C`
is `(!v)`-valent for distinct active `p, q ∈ {p₁, p₂}` in a reachable configuration `C`. -/
private theorem false_of_opposite_steps_p1_p2
    {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ p q : P}
    (hp_mem : p ∈ ({p₁, p₂} : Set P)) (hq_mem : q ∈ ({p₁, p₂} : Set P)) (hpq : p ≠ q)
    {C : Config P Val S Bool} (hr : π.Reachable inp C)
    (hp_act : C.Active p) (hq_act : C.Active q)
    (hp_0val : IsValent π p₁ p₂ (π.step p C) false)
    (hq_1val : IsValent π p₁ p₂ (π.step q C) true) : False := by
  let C₁ := π.step p C
  let C₂ := π.step q C
  let C₁' := π.step q C₁
  let C₂' := π.step p C₂
  have hr₁ : π.Reachable inp C₁ := hr.trans (π.canReach_step p C)
  have hr₂ : π.Reachable inp C₂ := hr.trans (π.canReach_step q C)
  have hr₁' : π.Reachable inp C₁' := hr₁.trans (π.canReach_step q C₁)
  have hr₂' : π.Reachable inp C₂' := hr₂.trans (π.canReach_step p C₂)
  have hC₁'_0val : IsValent π p₁ p₂ C₁' false := hp_0val.mono (CanReachVia.single hq_mem C₁)
  have hC₂'_1val : IsValent π p₁ p₂ C₂' true := hq_1val.mono (CanReachVia.single hp_mem C₂)
  by_cases htarget : π.target p (C.proc p).state = π.target q (C.proc q).state
  · have hq_act₁ : C₁.Active q := (π.active_step_of_ne hpq.symm).mpr hq_act
    have hp_act₂ : C₂.Active p := (π.active_step_of_ne hpq).mpr hp_act
    cases hop_p : π.op p (C.proc p).state with
    | read =>
      cases hop_q : π.op q (C.proc q).state with
      | read =>
        -- Both reads: `C₁' = C₂'`.
        have heq : C₁' = C₂' := by
          dsimp only [C₁', C₂']
          rw [π.step_of_active hq_act₁, π.step_of_active hp_act₂]
          dsimp only [C₁, C₂]
          rw [π.step_proc_of_ne C hpq.symm, π.step_proc_of_ne C hpq,
            π.step_of_active hp_act, π.step_of_active hq_act]
          simp only [hop_p, hop_q, registerObj, Function.update_eq_self]
          exact Config.ext rfl (Function.update_comm hpq _ _ C.proc)
        exact not_isValent_false_and_true hcons hr₁' hC₁'_0val (heq ▸ hC₂'_1val)
      | write vq =>
        -- `p` reads, `q` writes: `q` cannot distinguish `C₂` from `C₁'`.
        have hmem_eq : C₁'.mem = C₂.mem := by
          dsimp only [C₁']
          rw [π.step_of_active hq_act₁]
          dsimp only [C₁, C₂]
          rw [π.step_proc_of_ne C hpq.symm,
            π.step_of_active hp_act, π.step_of_active hq_act]
          simp only [hop_p, hop_q, registerObj, Function.update_eq_self]
        have hproc_eq : C₁'.proc q = C₂.proc q := by
          dsimp only [C₁']
          rw [π.step_of_active hq_act₁]
          dsimp only [C₁, C₂]
          rw [π.step_proc_of_ne C hpq.symm,
            π.step_of_active hp_act, π.step_of_active hq_act]
          simp only [hop_p, hop_q, registerObj, Function.update_eq_self, Function.update_self]
        exact not_opposite_valent_of_indistinguishable hcons hq_mem hr₁' hr₂
          hC₁'_0val hq_1val hmem_eq hproc_eq
    | write vp =>
      -- `p` writes (and `q` either reads or writes the same register): `p` cannot distinguish
      -- `C₁` from `C₂'`.
      have hproc_eq : C₁.proc p = C₂'.proc p := by
        dsimp only [C₂']
        rw [π.step_of_active hp_act₂]
        dsimp only [C₁, C₂]
        rw [π.step_proc_of_ne C hpq, π.step_of_active hp_act]
        simp only [hop_p, registerObj, Function.update_self]
      have hmem_eq : C₁.mem = C₂'.mem := by
        dsimp only [C₂']
        rw [π.step_of_active hp_act₂]
        dsimp only [C₁, C₂]
        rw [π.step_proc_of_ne C hpq,
          π.step_of_active hp_act, π.step_of_active hq_act]
        cases hop_q : π.op q (C.proc q).state with
        | read =>
          simp only [hop_p, registerObj, Function.update_eq_self]
        | write vq =>
          simp only [hop_p, registerObj]
          have hcast : ∀ {i₀ i₁ : I} (heq : i₀ = i₁) (w₀ : Val i₀) (w₁ : Val i₁)
              (m : ∀ i, Val i),
              Function.update m i₀ w₀ = Function.update (Function.update m i₁ w₁) i₀ w₀ := by
            rintro i₀ _ rfl w₀ w₁ m
            exact (Function.update_idem w₁ w₀ m).symm
          exact hcast htarget vp vq C.mem
      exact not_opposite_valent_of_indistinguishable hcons hp_mem hr₁ hr₂'
        hp_0val hC₂'_1val hmem_eq hproc_eq
  · have hcomm : C₁' = C₂' := π.step_comm_of_ne_target hp_act hq_act hpq htarget
    exact not_isValent_false_and_true hcons hr₁' hC₁'_0val (hcomm ▸ hC₂'_1val)

/-- **Lemma 5 (`lemma:bivalent_to_bivalent`, `main.tex` L1001–1005)**: Any reachable bivalent
configuration `C` has an enabled step by a process `q ∈ {p₁, p₂}` whose resulting configuration
`π.step q C` is bivalent. -/
theorem exists_bivalent_step_p1_p2
    {π : Protocol P (fun i => registerObj (init i)) S Bool}
    (hcons : SolvesCOFConsensus π) {inp : P → Bool} {p₁ p₂ : P} (h12 : p₁ ≠ p₂)
    {C : Config P Val S Bool} (hr : π.Reachable inp C) (hbiv : IsBivalent π p₁ p₂ C) :
    ∃ q ∈ ({p₁, p₂} : Set P), C.Active q ∧ IsBivalent π p₁ p₂ (π.step q C) := by
  have hp1_act : C.Active p₁ := isBivalent_active hcons hr hbiv p₁
  have hp2_act : C.Active p₂ := isBivalent_active hcons hr hbiv p₂
  by_contra hnone
  push Not at hnone
  have hu1 : IsUnivalent π p₁ p₂ (π.step p₁ C) :=
    not_not.mp (hnone p₁ (Set.mem_insert p₁ {p₂}) hp1_act)
  have hu2 : IsUnivalent π p₁ p₂ (π.step p₂ C) :=
    not_not.mp (hnone p₂ (Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂)) hp2_act)
  -- `step p₁ C` and `step p₂ C` cannot share the same valency `v`, otherwise `C` is `v`-valent.
  have hdiff : ∀ v : Bool,
      ¬ (IsValent π p₁ p₂ (π.step p₁ C) v ∧ IsValent π p₁ p₂ (π.step p₂ C) v) := by
    rintro v ⟨hv1, hv2⟩
    have hCv : IsValent π p₁ p₂ C v := by
      intro c' ⟨ps, hps, hrun⟩ hdec
      cases ps with
      | nil =>
        rw [Protocol.run_nil] at hrun
        subst hrun
        have hC_opp : IsValent π p₁ p₂ C (!v) := isValent_of_decided hcons hr hdec
        cases v with
        | false => exact hbiv (Or.inr hC_opp)
        | true => exact hbiv (Or.inl hC_opp)
      | cons q rest =>
        have hq : q ∈ ({p₁, p₂} : Set P) := hps q List.mem_cons_self
        have hrest : ∀ r ∈ rest, r ∈ ({p₁, p₂} : Set P) :=
          fun r hr => hps r (List.mem_cons_of_mem q hr)
        rw [Protocol.run_cons] at hrun
        rcases hq with rfl | rfl
        · exact hv1 c' ⟨rest, hrest, hrun⟩ hdec
        · exact hv2 c' ⟨rest, hrest, hrun⟩ hdec
    cases v with
    | false => exact hbiv (Or.inl hCv)
    | true => exact hbiv (Or.inr hCv)
  have hp1_mem : p₁ ∈ ({p₁, p₂} : Set P) := Set.mem_insert p₁ {p₂}
  have hp2_mem : p₂ ∈ ({p₁, p₂} : Set P) := Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂)
  rcases hu1 with h1f | h1t <;> rcases hu2 with h2f | h2t
  · exact hdiff false ⟨h1f, h2f⟩
  · exact false_of_opposite_steps_p1_p2 hcons hp1_mem hp2_mem h12 hr hp1_act hp2_act h1f h2t
  · exact false_of_opposite_steps_p1_p2 hcons hp2_mem hp1_mem h12.symm hr hp2_act hp1_act h2f h1t
  · exact hdiff true ⟨h1t, h2t⟩

/-- **Theorem 6 (`th:no_quasi_cons`, `main.tex` L1097–1099) — protocol form**: No read-write
shared-memory protocol over a process set containing three distinct processes `{p₀, p₁, p₂}`
implements conflict-obstruction-free binary consensus. -/
theorem no_cof_consensus_protocol
    (π : Protocol P (fun i => registerObj (init i)) S Bool)
    {p₀ p₁ p₂ : P} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    ¬ SolvesCOFConsensus π := by
  intro hcons
  -- Step 1: Reach a bivalent configuration `c₀` from `I = initInput p₀` via Lemma 4.
  obtain ⟨c₀, hr₀, hbiv₀⟩ := exists_reachable_bivalent hcons h01 h02 h12
  have hr₀_copy := hr₀
  obtain ⟨pre, hmtr⟩ := hr₀_copy
  have hrun_pre : π.run pre (π.initConfig (initInput p₀)) = c₀ := run_eq_of_mtr π hmtr
  -- Step 2: Inductively build an infinite `{p₁, p₂}`-only sequence of bivalent configurations
  -- using Lemma 5.
  let BivNode := { c : Config P Val S Bool // π.Reachable (initInput p₀) c ∧ IsBivalent π p₁ p₂ c }
  have hstep_node : ∀ x : BivNode,
      ∃ q : P, q ∈ ({p₁, p₂} : Set P) ∧ x.1.Active q ∧
        π.Reachable (initInput p₀) (π.step q x.1) ∧ IsBivalent π p₁ p₂ (π.step q x.1) := by
    intro x
    obtain ⟨q, hq_mem, hq_act, hbiv'⟩ := exists_bivalent_step_p1_p2 hcons h12 x.2.1 x.2.2
    exact ⟨q, hq_mem, hq_act, x.2.1.trans (π.canReach_step q x.1), hbiv'⟩
  let nextProc : BivNode → P := fun x => Classical.choose (hstep_node x)
  have nextProc_spec : ∀ x : BivNode,
      nextProc x ∈ ({p₁, p₂} : Set P) ∧ x.1.Active (nextProc x) ∧
        π.Reachable (initInput p₀) (π.step (nextProc x) x.1) ∧
        IsBivalent π p₁ p₂ (π.step (nextProc x) x.1) :=
    fun x => Classical.choose_spec (hstep_node x)
  let node : ℕ → BivNode := Nat.rec ⟨c₀, hr₀, hbiv₀⟩ fun _ x =>
    ⟨π.step (nextProc x) x.1, (nextProc_spec x).2.2.1, (nextProc_spec x).2.2.2⟩
  let tail : ℕ → P := fun k => nextProc (node k)
  have htail_mem : ∀ k, tail k ∈ ({p₁, p₂} : Set P) := fun k => (nextProc_spec (node k)).1
  have hnode_exec : ∀ k, execAt π c₀ tail k = (node k).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [execAt_succ, ih]
  -- Step 3: Concatenate `pre` and `tail` into an infinite schedule from `I`.
  let sched : ℕ → P := fun n => if h : n < pre.length then pre[n] else tail (n - pre.length)
  have hpre_eq : execAt π (π.initConfig (initInput p₀)) sched pre.length = c₀ := by
    rw [← hrun_pre]
    exact execAt_of_prefix π (π.initConfig (initInput p₀)) pre tail
  have hsched_tail : ∀ k,
      execAt π (π.initConfig (initInput p₀)) sched (pre.length + k) = (node k).1 := by
    intro k
    rw [execAt_add, hpre_eq, ← hnode_exec k]
    congr 1
    funext j
    have hnotlt : ¬ pre.length + j < pre.length := by omega
    simp only [sched, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left]
  -- Step 4: By 2-element pigeonhole on `{p₁, p₂}`, some `p* ∈ {p₁, p₂}` appears infinitely often.
  have hex_inf : ∃ pstar ∈ ({p₁, p₂} : Set P), ∀ N, ∃ k ≥ N, sched k = pstar := by
    by_cases h1 : ∀ N, ∃ k ≥ N, tail k = p₁
    · refine ⟨p₁, Set.mem_insert p₁ {p₂}, fun N => ?_⟩
      obtain ⟨k, hk, htk⟩ := h1 N
      refine ⟨pre.length + k, by omega, ?_⟩
      have hnotlt : ¬ pre.length + k < pre.length := by omega
      simp only [sched, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, htk]
    · push Not at h1
      obtain ⟨N₁, hN₁⟩ := h1
      refine ⟨p₂, Set.mem_insert_of_mem p₁ (Set.mem_singleton p₂), fun N => ?_⟩
      let k := max N N₁
      have htk : tail k = p₂ :=
        (htail_mem k).resolve_left (hN₁ k (le_max_right N N₁))
      refine ⟨pre.length + k, by omega, ?_⟩
      have hnotlt : ¬ pre.length + k < pre.length := by omega
      simp only [sched, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, htk]
  obtain ⟨pstar, hpstar_mem, hpstar_inf⟩ := hex_inf
  have hpstar_inp : initInput p₀ pstar = true := by
    rcases hpstar_mem with rfl | rfl
    · exact initInput_of_ne h01.symm
    · exact initInput_of_ne h02.symm
  -- Step 5: From `pre.length` on, every step is by `{p₁, p₂}`, all of whom propose `1`, so COF
  -- termination forces `pstar` to decide, contradicting that every `node k` is bivalent.
  have hnoc : ∃ K, ∀ k ≥ K, (execAt π (π.initConfig (initInput p₀)) sched k).Active (sched k) →
      initInput p₀ (sched k) = initInput p₀ pstar := by
    refine ⟨pre.length, fun k hk _ => ?_⟩
    have hnotlt : ¬ k < pre.length := not_lt.mpr hk
    have hsk : sched k = tail (k - pre.length) := by simp only [sched, hnotlt, ↓reduceDIte]
    rw [hsk, hpstar_inp]
    rcases htail_mem (k - pre.length) with h | h <;> rw [h]
    · exact initInput_of_ne h01.symm
    · exact initInput_of_ne h02.symm
  obtain ⟨m, hm_inact⟩ := hcons.cofTermination (initInput p₀) sched pstar hpstar_inf hnoc
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hm_inact
  let d := m - pre.length
  have hreach_md : π.lts.CanReach (execAt π (π.initConfig (initInput p₀)) sched m)
      (execAt π (π.initConfig (initInput p₀)) sched (pre.length + d)) := by
    have hs : pre.length + d = m + (pre.length + d - m) := by omega
    rw [hs, execAt_add]
    exact canReach_execAt π _ _ _
  have hv_node : (((node d).1).proc pstar).decided = some v := by
    rw [← hsched_tail d]
    exact π.procDecided_stable hv hreach_md
  have hact_node : (node d).1.Active pstar :=
    isBivalent_active hcons (node d).2.1 (node d).2.2 pstar
  rw [Config.Active] at hact_node
  exact absurd (hact_node.symm.trans hv_node) (by simp)

/-- Extract three pairwise distinct elements from any finite type of cardinality at least `3`. -/
theorem exists_three_distinct {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hne : (Finset.univ : Finset α).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨a, -⟩ := hne
  have hlt1 : ({a} : Finset α).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_singleton, Finset.card_univ]; omega
  obtain ⟨b, -, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
  have hab : a ≠ b := Ne.symm (Finset.notMem_singleton.mp hb_not)
  have hlt2 : ({a, b} : Finset α).card < (Finset.univ : Finset α).card :=
    Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
  obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
  exact ⟨a, b, c, hab, Ne.symm hc_not.1, Ne.symm hc_not.2⟩

/-- **Theorem 6 (`th:no_quasi_cons`, `main.tex` L1097–1099) — finite process set form**: No
read-write shared-memory protocol over `[Fintype P]` with `3 ≤ Fintype.card P` implements
conflict-obstruction-free binary consensus. -/
theorem no_cof_consensus_protocol_of_card [Fintype P]
    (π : Protocol P (fun i => registerObj (init i)) S Bool)
    (hcard : 3 ≤ Fintype.card P) :
    ¬ SolvesCOFConsensus π := by
  obtain ⟨p₀, p₁, p₂, h01, h02, h12⟩ := exists_three_distinct hcard
  exact no_cof_consensus_protocol π h01 h02 h12

end ValencyAndImpossibility

end Papers.arxiv_2602_04013
