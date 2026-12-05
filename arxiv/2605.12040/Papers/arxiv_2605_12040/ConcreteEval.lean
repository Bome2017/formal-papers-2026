module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12040.Defs
public import Papers.arxiv_2605_12040.AugmGreedy
import Mathlib.Data.Rat.Cast.Order

/-!
# Computable Rational Trace Evaluator

Provides an exact computable rational mirror of the augmented greedy state machine (under both the
primary `examined` re-insertion semantics and the alternative `prevAssigned` Reading-A semantics),
together with kernel-verified bisimulation theorems showing exact agreement with the real-valued
definitions in `Defs.lean`. This enables fast, axiom-clean (`decide` / `rfl`) verification of
concrete rational counterexamples and finite traces.

## Main definitions

* `RatMatchingInstance`: rational-valued matching instance casting to `MatchingInstance`.
* `ratAugmGreedyTrace`, `ratAugmGreedyFinal`: computable rational trace under `AugmGreedyMode`.
* `ratReadingATrace`: computable rational trace under Reading-A (`prevAssigned`) semantics.

## Main results

* `augmGreedyTrace_eq_ratTrace`: exact bisimulation between `augmGreedyTrace` and
  `ratAugmGreedyTrace` whenever `∀ i, 0 < r.size i`.
* `augmGreedyFixTraceReadingA_eq_ratReadingATrace`: exact bisimulation between
  `augmGreedyFixTraceReadingA` and `ratReadingATrace` whenever `∀ i, 0 < r.size i`.
-/

public section

namespace Papers.arxiv_2605_12040

/-- Rational-valued capacity-constrained matching instance for exact trace computation. -/
@[ext] structure RatMatchingInstance (n k : ℕ) where
  /-- Rational valuation `v_{ij}`. -/
  val : Fin n → Fin k → ℚ
  /-- Rational agent size `s_i`. -/
  size : Fin n → ℚ
  /-- Rational capacity `W`. -/
  cap : ℚ

/-- Cast a rational matching instance to a real-valued `MatchingInstance`. -/
@[expose] def RatMatchingInstance.toReal {n k : ℕ} (r : RatMatchingInstance n k) :
    MatchingInstance n k where
  val := fun i j ↦ (r.val i j : ℝ)
  size := fun i ↦ (r.size i : ℝ)
  cap := (r.cap : ℝ)

/-- Value projection of `RatMatchingInstance.toReal`. -/
@[simp] theorem RatMatchingInstance.toReal_val {n k : ℕ} (r : RatMatchingInstance n k)
    (i : Fin n) (j : Fin k) : r.toReal.val i j = (r.val i j : ℝ) := rfl

/-- Size projection of `RatMatchingInstance.toReal`. -/
@[simp] theorem RatMatchingInstance.toReal_size {n k : ℕ} (r : RatMatchingInstance n k)
    (i : Fin n) : r.toReal.size i = (r.size i : ℝ) := rfl

/-- Capacity projection of `RatMatchingInstance.toReal`. -/
@[simp] theorem RatMatchingInstance.toReal_cap {n k : ℕ} (r : RatMatchingInstance n k) :
    r.toReal.cap = (r.cap : ℝ) := rfl

/-- Rational priority comparison matching `pairLt r.toReal` (using cross-multiplication to avoid
division when sizes are positive). -/
@[expose] def ratPairLt {n k : ℕ} (r : RatMatchingInstance n k)
    (p q : Fin n × Fin k) : Bool :=
  let lhs := r.val q.1 q.2 * r.size p.1
  let rhs := r.val p.1 p.2 * r.size q.1
  decide (lhs < rhs) ||
    (decide (lhs = rhs) &&
      (decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 < q.2))))

/-- For strictly positive rational sizes, `ratPairLt r p q = true ↔ pairLt r.toReal p q`. -/
theorem ratPairLt_eq_true_iff {n k : ℕ} (r : RatMatchingInstance n k)
    (hsize : ∀ i, 0 < r.size i) (p q : Fin n × Fin k) :
    ratPairLt r p q = true ↔ pairLt r.toReal p q := by
  unfold ratPairLt
  rw [pairLt_iff, MatchingInstance.density_eq, MatchingInstance.density_eq]
  simp only [RatMatchingInstance.toReal_val, RatMatchingInstance.toReal_size]
  have hp : (0 : ℝ) < (r.size p.1 : ℝ) := by exact_mod_cast hsize p.1
  have hq : (0 : ℝ) < (r.size q.1 : ℝ) := by exact_mod_cast hsize q.1
  have hlt : (r.val q.1 q.2 : ℝ) / (r.size q.1 : ℝ) < (r.val p.1 p.2 : ℝ) / (r.size p.1 : ℝ) ↔
      r.val q.1 q.2 * r.size p.1 < r.val p.1 p.2 * r.size q.1 := by
    rw [div_lt_div_iff₀ hq hp]
    exact_mod_cast Iff.rfl
  have heq : (r.val p.1 p.2 : ℝ) / (r.size p.1 : ℝ) = (r.val q.1 q.2 : ℝ) / (r.size q.1 : ℝ) ↔
      r.val q.1 q.2 * r.size p.1 = r.val p.1 p.2 * r.size q.1 := by
    rw [div_eq_div_iff hp.ne' hq.ne', eq_comm]
    exact_mod_cast Iff.rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hlt, heq]

/-- Minimum element of a list under a Boolean comparator `lt`. -/
@[expose] def listMinBy {α : Type*} (lt : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun best y ↦ if lt y best then y else best) x)

private theorem foldl_min_spec {α : Type*} (lt : α → α → Bool)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htrich : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    (xs : List α) (best : α) :
    let res := xs.foldl (fun b y ↦ if lt y b then y else b) best
    res ∈ best :: xs ∧
    (res = best ∨ lt res best = true) ∧
    (∀ y ∈ xs, y = res ∨ lt res y = true) := by
  induction xs generalizing best with
  | nil =>
    exact ⟨List.mem_cons_self, Or.inl rfl, fun _ h ↦ nomatch h⟩
  | cons a rest ih =>
    dsimp only [List.foldl]
    set b' := if lt a best then a else best
    obtain ⟨hmem, hle_b', hrest⟩ := ih b'
    set res := rest.foldl (fun b y ↦ if lt y b then y else b) b'
    have hb'_mem : b' ∈ best :: a :: rest := by
      dsimp only [b']
      split_ifs
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
    have hmem' : res ∈ best :: a :: rest := by
      rcases List.mem_cons.1 hmem with hrb | hmr
      · rw [hrb]; exact hb'_mem
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmr)
    cases hab : lt a best with
    | true =>
      have hb'_eq : b' = a := by simp [b', hab]
      rw [hb'_eq] at hle_b'
      refine ⟨hmem', ?_, fun y hy ↦ ?_⟩
      · rcases hle_b' with hra | hlt
        · rw [hra]; exact Or.inr hab
        · exact Or.inr (htrans res a best hlt hab)
      · rcases List.mem_cons.1 hy with rfl | hmr
        · rcases hle_b' with hra | hlt
          · exact Or.inl hra.symm
          · exact Or.inr hlt
        · exact hrest y hmr
    | false =>
      have hb'_eq : b' = best := by simp [b', hab]
      rw [hb'_eq] at hle_b'
      have hba : a = best ∨ lt best a = true := by
        rcases htrich a best with h | h | h
        · rw [h] at hab; exact Bool.noConfusion hab
        · exact Or.inl h
        · exact Or.inr h
      refine ⟨hmem', hle_b', fun y hy ↦ ?_⟩
      · rcases List.mem_cons.1 hy with hya | hmr
        · rw [hya]
          rcases hle_b' with hrb | hlt
          · rw [hrb]; exact hba
          · rcases hba with hab' | hlt2
            · rw [hab']; exact Or.inr hlt
            · exact Or.inr (htrans res best a hlt hlt2)
        · exact hrest y hmr

/-- Enumeration of all pairs in `Fin n × Fin k`. -/
@[expose] def allPairsList (n k : ℕ) : List (Fin n × Fin k) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange k).map fun j ↦ (i, j)

/-- Every pair `(i, j) : Fin n × Fin k` belongs to `allPairsList n k`. -/
theorem mem_allPairsList {n k : ℕ} (p : Fin n × Fin k) : p ∈ allPairsList n k := by
  unfold allPairsList
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_finRange p.2, rfl⟩

/-- Computable rational occupied-position fit check matching `AugmGreedyMode.fitsOccupied`. -/
@[expose] def ratFitsOccupied (mode : AugmGreedyMode) (w s_i s_ip : ℚ) : Bool :=
  match mode with
  | .mech1Literal | .mech1Repaired => decide (s_i ≤ w + s_ip)
  | .mech3Fix | .mech3NoStop => decide (s_i ≤ w)

/-- Computable rational replacement check matching `AugmGreedyMode.replaces`. -/
@[expose] def ratReplaces {n k : ℕ} (mode : AugmGreedyMode) (r : RatMatchingInstance n k)
    (i ip : Fin n) (j : Fin k) : Bool :=
  match mode with
  | .mech1Literal => decide (r.val ip j < r.val i j) && decide (r.size ip ≤ r.size i)
  | .mech1Repaired => decide (r.val ip j < r.val i j)
  | .mech3Fix | .mech3NoStop =>
    decide (r.val ip j < r.val i j) ||
      (decide (r.val i j = r.val ip j) && decide (r.size i < r.size ip)) ||
      (decide (r.val i j = r.val ip j) && decide (r.size i = r.size ip) && decide (i < ip))

private theorem ratFitsOccupied_iff (mode : AugmGreedyMode) (w s_i s_ip : ℚ) :
    ratFitsOccupied mode w s_i s_ip = true ↔
      mode.fitsOccupied (w : ℝ) (s_i : ℝ) (s_ip : ℝ) := by
  cases mode <;>
    simp only [ratFitsOccupied, AugmGreedyMode.fitsOccupied_mech1Literal,
      AugmGreedyMode.fitsOccupied_mech1Repaired, AugmGreedyMode.fitsOccupied_mech3Fix,
      AugmGreedyMode.fitsOccupied_mech3NoStop, decide_eq_true_eq] <;>
    exact_mod_cast Iff.rfl

private theorem ratReplaces_iff {n k : ℕ} (mode : AugmGreedyMode) (r : RatMatchingInstance n k)
    (i ip : Fin n) (j : Fin k) :
    ratReplaces mode r i ip j = true ↔ mode.replaces r.toReal i ip j := by
  cases mode <;>
    simp only [ratReplaces, AugmGreedyMode.replaces_mech1Literal,
      AugmGreedyMode.replaces_mech1Repaired, AugmGreedyMode.replaces_mech3Fix,
      AugmGreedyMode.replaces_mech3NoStop, RatMatchingInstance.toReal_val,
      RatMatchingInstance.toReal_size, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      or_assoc, and_assoc] <;>
    exact_mod_cast Iff.rfl

/-- Computable rational state mirroring `AugmGreedyState n k`. -/
@[ext] structure RatAugmGreedyState (n k : ℕ) where
  /-- Current partial matching. -/
  occ : Fin k → Option (Fin n)
  /-- Indicator of examined pairs. -/
  examined : Fin n → Fin k → Bool
  /-- Indicator of active pairs. -/
  active : Fin n → Fin k → Bool
  /-- Remaining capacity `w`. -/
  remCap : ℚ
  /-- Capacity-stop pair, if any. -/
  stopPair : Option (Fin n × Fin k)
  /-- Most recently popped pair, if any. -/
  lastPopped : Option (Fin n × Fin k)
  /-- Halted flag. -/
  halted : Bool

/-- Initial computable rational state mirroring `initState`. -/
@[expose] def ratInitState {n k : ℕ} (r : RatMatchingInstance n k) : RatAugmGreedyState n k where
  occ := fun _ ↦ none
  examined := fun _ _ ↦ false
  active := fun _ _ ↦ true
  remCap := r.cap
  stopPair := none
  lastPopped := none
  halted := false

/-- Single computable step mirroring `augmGreedyStep`. -/
@[expose] def ratAugmGreedyStep {n k : ℕ} (mode : AugmGreedyMode) (r : RatMatchingInstance n k)
    (st : RatAugmGreedyState n k) : RatAugmGreedyState n k :=
  if st.halted then st
  else
    let actList := (allPairsList n k).filter fun p ↦ st.active p.1 p.2
    match listMinBy (ratPairLt r) actList with
    | none => { st with halted := true }
    | some p =>
      let i := p.1
      let j := p.2
      let exam' : Fin n → Fin k → Bool := fun i' j' ↦ decide ((i', j') = p) || st.examined i' j'
      match st.occ j with
      | none =>
        if decide (r.size i ≤ st.remCap) then
          { occ := fun j' ↦ if j' = j then some i else st.occ j'
            examined := exam'
            active := fun i' j' ↦ st.active i' j' && decide ((i', j') ≠ p) && decide (i' ≠ i)
            remCap := st.remCap - r.size i
            stopPair := none
            lastPopped := some p
            halted := false }
        else if mode.stopOnFail then
          { st with stopPair := some p, lastPopped := some p, halted := true }
        else
          { st with
            examined := exam'
            active := fun i' j' ↦ st.active i' j' && decide ((i', j') ≠ p)
            lastPopped := some p }
      | some ip =>
        if ratFitsOccupied mode st.remCap (r.size i) (r.size ip) then
          if ratReplaces mode r i ip j then
            { occ := fun j' ↦ if j' = j then some i else st.occ j'
              examined := exam'
              active := fun i' j' ↦
                (st.active i' j' && decide ((i', j') ≠ p) && decide (i' ≠ i)) ||
                  (decide (i' = ip) && !exam' i' j')
              remCap := st.remCap + r.size ip - r.size i
              stopPair := none
              lastPopped := some p
              halted := false }
          else
            { st with
              examined := exam'
              active := fun i' j' ↦ st.active i' j' && decide ((i', j') ≠ p)
              lastPopped := some p }
        else if mode.stopOnFail then
          { st with stopPair := some p, lastPopped := some p, halted := true }
        else
          { st with
            examined := exam'
            active := fun i' j' ↦ st.active i' j' && decide ((i', j') ≠ p)
            lastPopped := some p }

/-- Iterate `ratAugmGreedyStep` for `t` steps. -/
@[expose] def ratAugmGreedyTrace {n k : ℕ} (mode : AugmGreedyMode) (r : RatMatchingInstance n k) :
    ℕ → RatAugmGreedyState n k
  | 0 => ratInitState r
  | t + 1 => ratAugmGreedyStep mode r (ratAugmGreedyTrace mode r t)

/-- Final computable rational state after `n * k + 1` steps. -/
@[expose] def ratAugmGreedyFinal {n k : ℕ} (mode : AugmGreedyMode) (r : RatMatchingInstance n k) :
    RatAugmGreedyState n k :=
  ratAugmGreedyTrace mode r (n * k + 1)

/-- Exact bisimulation between `augmGreedyTrace mode r.toReal t` and `ratAugmGreedyTrace mode r t`
whenever all rational sizes are strictly positive. -/
theorem augmGreedyTrace_eq_ratTrace {n k : ℕ} (mode : AugmGreedyMode)
    (r : RatMatchingInstance n k) (hsize : ∀ i, 0 < r.size i) (t : ℕ) :
    let s := augmGreedyTrace mode r.toReal t
    let q := ratAugmGreedyTrace mode r t
    s.occ = q.occ ∧
    (∀ p, p ∈ s.examined ↔ q.examined p.1 p.2 = true) ∧
    (∀ p, p ∈ s.active ↔ q.active p.1 p.2 = true) ∧
    s.remCap = (q.remCap : ℝ) ∧
    s.stopPair = q.stopPair ∧
    s.lastPopped = q.lastPopped ∧
    s.halted = q.halted := by
  classical
  have htrans : ∀ a b c, ratPairLt r a b = true → ratPairLt r b c = true →
      ratPairLt r a c = true := fun a b c hab hbc ↦
    (ratPairLt_eq_true_iff r hsize a c).2
      (pairLt_trans r.toReal ((ratPairLt_eq_true_iff r hsize a b).1 hab)
        ((ratPairLt_eq_true_iff r hsize b c).1 hbc))
  have htrich : ∀ a b, ratPairLt r a b = true ∨ a = b ∨ ratPairLt r b a = true := fun a b ↦ by
    rcases pairLt_trichotomy r.toReal a b with h | h | h
    · exact Or.inl ((ratPairLt_eq_true_iff r hsize a b).2 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((ratPairLt_eq_true_iff r hsize b a).2 h))
  induction t with
  | zero =>
    refine ⟨rfl, fun p ↦ by simp [augmGreedyTrace_zero, ratAugmGreedyTrace, ratInitState],
      fun p ↦ by simp [augmGreedyTrace_zero, ratAugmGreedyTrace, ratInitState],
      rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hocc, hex, hact, hrem, hstop, hlast, hhalt⟩
    dsimp only
    rw [augmGreedyTrace_succ, ratAugmGreedyTrace]
    set s := augmGreedyTrace mode r.toReal t
    set q := ratAugmGreedyTrace mode r t
    unfold ratAugmGreedyStep
    cases hqh : q.halted with
    | true =>
      have hsh : s.halted = true := hhalt.trans hqh
      rw [augmGreedyStep_of_halted mode r.toReal hsh]
      simp only [↓reduceIte]
      exact ⟨hocc, hex, hact, hrem, hstop, hlast, hhalt⟩
    | false =>
      have hsh : s.halted = false := hhalt.trans hqh
      simp only [Bool.false_eq_true, ↓reduceIte]
      set actList := (allPairsList n k).filter fun p ↦ q.active p.1 p.2
      have hmem_list : ∀ p, p ∈ actList ↔ p ∈ s.active := fun p ↦ by
        simp only [actList, List.mem_filter, mem_allPairsList, true_and, hact]
      cases hlm : actList with
      | nil =>
        have hempty : ¬ s.active.Nonempty := by
          rintro ⟨p, hp⟩
          have := (hmem_list p).2 hp
          rw [hlm] at this
          exact List.not_mem_nil this
        rw [augmGreedyStep_of_empty mode r.toReal hsh hempty]
        simp only [listMinBy]
        exact ⟨hocc, hex, hact, hrem, hstop, hlast, trivial⟩
      | cons x xs =>
        have hne : s.active.Nonempty := ⟨x, (hmem_list x).1 (by rw [hlm]; exact List.mem_cons_self)⟩
        have hspec := foldl_min_spec (ratPairLt r) htrans htrich xs x
        set p := xs.foldl (fun b y ↦ if ratPairLt r y b then y else b) x
        have hmp_list : listMinBy (ratPairLt r) (x :: xs) = some p := rfl
        have hp_mem_list : p ∈ actList := by rw [hlm]; exact hspec.1
        have hp_mem : p ∈ s.active := (hmem_list p).1 hp_mem_list
        have hmin : ∀ u ∈ s.active, u = p ∨ pairLt r.toReal p u := by
          intro u hu
          have hu_list : u ∈ x :: xs := by rw [← hlm]; exact (hmem_list u).2 hu
          rcases List.mem_cons.1 hu_list with hux | huxs
          · rw [hux]
            rcases hspec.2.1 with hpx | hpx
            · exact Or.inl hpx.symm
            · exact Or.inr ((ratPairLt_eq_true_iff r hsize p x).1 hpx)
          · rcases hspec.2.2 u huxs with hup | hpu
            · exact Or.inl hup
            · exact Or.inr ((ratPairLt_eq_true_iff r hsize p u).1 hpu)
        have hmp : minPair r.toReal s.active hne = p :=
          minPair_eq_of_mem_of_le r.toReal s.active hne hp_mem hmin
        simp only [hmp_list]
        have hex_upd : ∀ u, u ∈ insert p s.examined ↔
            (decide (u = p) || q.examined u.1 u.2) = true := fun u ↦ by
          simp only [Finset.mem_insert, Bool.or_eq_true, decide_eq_true_eq, hex]
        have hact_erase : ∀ u, u ∈ s.active.erase p ↔
            (q.active u.1 u.2 && decide (u ≠ p)) = true := fun u ↦ by
          simp only [Finset.mem_erase, Bool.and_eq_true, decide_eq_true_eq, hact, and_comm]
        have hocc_upd : Function.update s.occ p.2 (some p.1) =
            (fun j' ↦ if j' = p.2 then some p.1 else q.occ j') := by
          rw [hocc]; ext j'; by_cases hj : j' = p.2 <;> simp [hj]
        cases hj : q.occ p.2 with
        | none =>
          have hjs : s.occ p.2 = none := (congrFun hocc p.2).trans hj
          dsimp only
          have hfit_iff : r.toReal.size p.1 ≤ s.remCap ↔ decide (r.size p.1 ≤ q.remCap) = true := by
            rw [hrem, decide_eq_true_eq, RatMatchingInstance.toReal_size]
            exact_mod_cast Iff.rfl
          by_cases hfit : decide (r.size p.1 ≤ q.remCap) = true
          · have hfitR : r.toReal.size p.1 ≤ s.remCap := hfit_iff.2 hfit
            rw [augmGreedyStep_none_fit mode r.toReal hsh hne hmp hjs hfitR]
            simp only [hfit, ↓reduceIte]
            refine ⟨hocc_upd, hex_upd, fun ⟨u1, u2⟩ ↦ ?_, ?_, trivial, trivial, trivial⟩
            · simp only [Finset.mem_filter, hact_erase, Bool.and_eq_true, decide_eq_true_eq]
            · rw [hrem, RatMatchingInstance.toReal_size]; push_cast; rfl
          · have hfitR : ¬ r.toReal.size p.1 ≤ s.remCap := fun h ↦ hfit (hfit_iff.1 h)
            simp only [hfit, Bool.false_eq_true, ↓reduceIte]
            cases hs : mode.stopOnFail with
            | true =>
              rw [augmGreedyStep_none_fail_stop mode r.toReal hsh hne hmp hjs hfitR hs]
              simp only [↓reduceIte]
              exact ⟨hocc, hex, hact, hrem, trivial, trivial, trivial⟩
            | false =>
              rw [augmGreedyStep_none_fail_cont mode r.toReal hsh hne hmp hjs hfitR hs]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hocc, hex_upd, hact_erase, hrem, hstop, trivial, hsh⟩
        | some ip =>
          have hjs : s.occ p.2 = some ip := (congrFun hocc p.2).trans hj
          dsimp only
          have hfit_iff : mode.fitsOccupied s.remCap (r.toReal.size p.1) (r.toReal.size ip) ↔
              ratFitsOccupied mode q.remCap (r.size p.1) (r.size ip) = true := by
            rw [hrem]; exact (ratFitsOccupied_iff mode q.remCap (r.size p.1) (r.size ip)).symm
          by_cases hfit : ratFitsOccupied mode q.remCap (r.size p.1) (r.size ip) = true
          · have hfitR : mode.fitsOccupied s.remCap (r.toReal.size p.1) (r.toReal.size ip) :=
              hfit_iff.2 hfit
            simp only [hfit, ↓reduceIte]
            by_cases hrep : ratReplaces mode r p.1 ip p.2 = true
            · have hrepR : mode.replaces r.toReal p.1 ip p.2 :=
                (ratReplaces_iff mode r p.1 ip p.2).1 hrep
              rw [augmGreedyStep_some_replace mode r.toReal hsh hne hmp hjs hfitR hrepR]
              simp only [hrep, ↓reduceIte]
              refine ⟨hocc_upd, hex_upd, fun ⟨u1, u2⟩ ↦ ?_, ?_, trivial, trivial, trivial⟩
              · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  hact_erase, hex_upd, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_or]
              · rw [hrem, RatMatchingInstance.toReal_size, RatMatchingInstance.toReal_size]
                push_cast; rfl
            · have hrepR : ¬ mode.replaces r.toReal p.1 ip p.2 :=
                fun h ↦ hrep ((ratReplaces_iff mode r p.1 ip p.2).2 h)
              rw [augmGreedyStep_some_reject mode r.toReal hsh hne hmp hjs hfitR hrepR]
              simp only [hrep, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hocc, hex_upd, hact_erase, hrem, hstop, trivial, hsh⟩
          · have hfitR : ¬ mode.fitsOccupied s.remCap (r.toReal.size p.1) (r.toReal.size ip) :=
              fun h ↦ hfit (hfit_iff.1 h)
            simp only [hfit, Bool.false_eq_true, ↓reduceIte]
            cases hs : mode.stopOnFail with
            | true =>
              rw [augmGreedyStep_some_fail_stop mode r.toReal hsh hne hmp hjs hfitR hs]
              simp only [↓reduceIte]
              exact ⟨hocc, hex, hact, hrem, trivial, trivial, trivial⟩
            | false =>
              rw [augmGreedyStep_some_fail_cont mode r.toReal hsh hne hmp hjs hfitR hs]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hocc, hex_upd, hact_erase, hrem, hstop, trivial, hsh⟩

/-- Allocation equivalence corollary for `augmGreedyAlloc`. -/
theorem augmGreedyAlloc_eq_ratFinal_occ {n k : ℕ} (mode : AugmGreedyMode)
    (r : RatMatchingInstance n k) (hsize : ∀ i, 0 < r.size i) :
    augmGreedyAlloc mode r.toReal = (ratAugmGreedyFinal mode r).occ :=
  (augmGreedyTrace_eq_ratTrace mode r hsize (n * k + 1)).1

/-! ### Computable Rational Evaluator for Reading A (`prevAssigned`) -/

/-- Computable rational state mirroring `AugmGreedyStateReadingA n k`. -/
@[ext] structure RatReadingAState (n k : ℕ) where
  /-- Current partial matching. -/
  occ : Fin k → Option (Fin n)
  /-- Indicator of pairs `(i, j)` where `i` has previously been assigned to `j`. -/
  prevAssigned : Fin n → Fin k → Bool
  /-- Indicator of currently active pairs. -/
  active : Fin n → Fin k → Bool
  /-- Remaining capacity `w`. -/
  remCap : ℚ
  /-- Halted flag. -/
  halted : Bool

/-- Initial computable rational state for Reading A. -/
@[expose] def ratReadingAInit {n k : ℕ} (r : RatMatchingInstance n k) : RatReadingAState n k where
  occ := fun _ ↦ none
  prevAssigned := fun _ _ ↦ false
  active := fun _ _ ↦ true
  remCap := r.cap
  halted := false

/-- Single computable step mirroring `augmGreedyFixStepReadingA`. -/
@[expose] def ratReadingAStep {n k : ℕ} (r : RatMatchingInstance n k)
    (st : RatReadingAState n k) : RatReadingAState n k :=
  if st.halted then st
  else
    let actList := (allPairsList n k).filter fun p ↦ st.active p.1 p.2
    match listMinBy (ratPairLt r) actList with
    | none => { st with halted := true }
    | some p =>
      let i := p.1
      let j := p.2
      match st.occ j with
      | none =>
        if decide (r.size i ≤ st.remCap) then
          { occ := fun j' ↦ if j' = j then some i else st.occ j'
            prevAssigned := fun i' j' ↦ decide ((i', j') = p) || st.prevAssigned i' j'
            active := fun i' j' ↦ st.active i' j' && decide ((i', j') ≠ p) && decide (i' ≠ i)
            remCap := st.remCap - r.size i
            halted := false }
        else
          { st with halted := true }
      | some ip =>
        if decide (r.size i ≤ st.remCap) then
          if ratReplaces .mech3Fix r i ip j then
            let pa' : Fin n → Fin k → Bool :=
              fun i' j' ↦ decide ((i', j') = p) || st.prevAssigned i' j'
            { occ := fun j' ↦ if j' = j then some i else st.occ j'
              prevAssigned := pa'
              active := fun i' j' ↦
                (st.active i' j' && decide ((i', j') ≠ p) && decide (i' ≠ i)) ||
                  (decide (i' = ip) && !pa' i' j')
              remCap := st.remCap + r.size ip - r.size i
              halted := false }
          else
            { st with active := fun i' j' ↦ st.active i' j' && decide ((i', j') ≠ p) }
        else
          { st with halted := true }

/-- Iterate `ratReadingAStep` for `t` steps. -/
@[expose] def ratReadingATrace {n k : ℕ} (r : RatMatchingInstance n k) :
    ℕ → RatReadingAState n k
  | 0 => ratReadingAInit r
  | t + 1 => ratReadingAStep r (ratReadingATrace r t)

/-- Exact bisimulation between `augmGreedyFixTraceReadingA r.toReal t` and
`ratReadingATrace r t` whenever all rational sizes are strictly positive. -/
theorem augmGreedyFixTraceReadingA_eq_ratReadingATrace {n k : ℕ}
    (r : RatMatchingInstance n k) (hsize : ∀ i, 0 < r.size i) (t : ℕ) :
    let s := augmGreedyFixTraceReadingA r.toReal t
    let q := ratReadingATrace r t
    s.occ = q.occ ∧
    (∀ p, p ∈ s.prevAssigned ↔ q.prevAssigned p.1 p.2 = true) ∧
    (∀ p, p ∈ s.active ↔ q.active p.1 p.2 = true) ∧
    s.remCap = (q.remCap : ℝ) ∧
    s.halted = q.halted := by
  classical
  have htrans : ∀ a b c, ratPairLt r a b = true → ratPairLt r b c = true →
      ratPairLt r a c = true := fun a b c hab hbc ↦
    (ratPairLt_eq_true_iff r hsize a c).2
      (pairLt_trans r.toReal ((ratPairLt_eq_true_iff r hsize a b).1 hab)
        ((ratPairLt_eq_true_iff r hsize b c).1 hbc))
  have htrich : ∀ a b, ratPairLt r a b = true ∨ a = b ∨ ratPairLt r b a = true := fun a b ↦ by
    rcases pairLt_trichotomy r.toReal a b with h | h | h
    · exact Or.inl ((ratPairLt_eq_true_iff r hsize a b).2 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((ratPairLt_eq_true_iff r hsize b a).2 h))
  induction t with
  | zero =>
    refine ⟨rfl,
      fun p ↦ by simp [augmGreedyFixTraceReadingA_zero, ratReadingATrace, ratReadingAInit],
      fun p ↦ by simp [augmGreedyFixTraceReadingA_zero, ratReadingATrace, ratReadingAInit],
      rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hocc, hpa, hact, hrem, hhalt⟩
    dsimp only
    rw [augmGreedyFixTraceReadingA_succ, ratReadingATrace]
    set s := augmGreedyFixTraceReadingA r.toReal t
    set q := ratReadingATrace r t
    unfold ratReadingAStep
    cases hqh : q.halted with
    | true =>
      have hsh : s.halted = true := hhalt.trans hqh
      rw [augmGreedyFixStepReadingA_of_halted r.toReal hsh]
      simp only [↓reduceIte]
      exact ⟨hocc, hpa, hact, hrem, hhalt⟩
    | false =>
      have hsh : s.halted = false := hhalt.trans hqh
      simp only [Bool.false_eq_true, ↓reduceIte]
      set actList := (allPairsList n k).filter fun p ↦ q.active p.1 p.2
      have hmem_list : ∀ p, p ∈ actList ↔ p ∈ s.active := fun p ↦ by
        simp only [actList, List.mem_filter, mem_allPairsList, true_and, hact]
      cases hlm : actList with
      | nil =>
        have hempty : ¬ s.active.Nonempty := by
          rintro ⟨p, hp⟩
          have := (hmem_list p).2 hp
          rw [hlm] at this
          exact List.not_mem_nil this
        rw [augmGreedyFixStepReadingA_of_empty r.toReal hsh hempty]
        simp only [listMinBy]
        exact ⟨hocc, hpa, hact, hrem, trivial⟩
      | cons x xs =>
        have hne : s.active.Nonempty := ⟨x, (hmem_list x).1 (by rw [hlm]; exact List.mem_cons_self)⟩
        have hspec := foldl_min_spec (ratPairLt r) htrans htrich xs x
        set p := xs.foldl (fun b y ↦ if ratPairLt r y b then y else b) x
        have hmp_list : listMinBy (ratPairLt r) (x :: xs) = some p := rfl
        have hp_mem_list : p ∈ actList := by rw [hlm]; exact hspec.1
        have hp_mem : p ∈ s.active := (hmem_list p).1 hp_mem_list
        have hmin : ∀ u ∈ s.active, u = p ∨ pairLt r.toReal p u := by
          intro u hu
          have hu_list : u ∈ x :: xs := by rw [← hlm]; exact (hmem_list u).2 hu
          rcases List.mem_cons.1 hu_list with hux | huxs
          · rw [hux]
            rcases hspec.2.1 with hpx | hpx
            · exact Or.inl hpx.symm
            · exact Or.inr ((ratPairLt_eq_true_iff r hsize p x).1 hpx)
          · rcases hspec.2.2 u huxs with hup | hpu
            · exact Or.inl hup
            · exact Or.inr ((ratPairLt_eq_true_iff r hsize p u).1 hpu)
        have hmp : minPair r.toReal s.active hne = p :=
          minPair_eq_of_mem_of_le r.toReal s.active hne hp_mem hmin
        simp only [hmp_list]
        have hpa_upd : ∀ u, u ∈ insert p s.prevAssigned ↔
            (decide (u = p) || q.prevAssigned u.1 u.2) = true := fun u ↦ by
          simp only [Finset.mem_insert, Bool.or_eq_true, decide_eq_true_eq, hpa]
        have hact_erase : ∀ u, u ∈ s.active.erase p ↔
            (q.active u.1 u.2 && decide (u ≠ p)) = true := fun u ↦ by
          simp only [Finset.mem_erase, Bool.and_eq_true, decide_eq_true_eq, hact, and_comm]
        have hocc_upd : Function.update s.occ p.2 (some p.1) =
            (fun j' ↦ if j' = p.2 then some p.1 else q.occ j') := by
          rw [hocc]; ext j'; by_cases hj : j' = p.2 <;> simp [hj]
        have hfit_iff : r.toReal.size p.1 ≤ s.remCap ↔ decide (r.size p.1 ≤ q.remCap) = true := by
          rw [hrem, decide_eq_true_eq, RatMatchingInstance.toReal_size]
          exact_mod_cast Iff.rfl
        cases hj : q.occ p.2 with
        | none =>
          have hjs : s.occ p.2 = none := (congrFun hocc p.2).trans hj
          dsimp only
          by_cases hfit : decide (r.size p.1 ≤ q.remCap) = true
          · have hfitR : r.toReal.size p.1 ≤ s.remCap := hfit_iff.2 hfit
            rw [augmGreedyFixStepReadingA_none_fit r.toReal hsh hne hmp hjs hfitR]
            simp only [hfit, ↓reduceIte]
            refine ⟨hocc_upd, hpa_upd, fun ⟨u1, u2⟩ ↦ ?_, ?_, trivial⟩
            · simp only [Finset.mem_filter, hact_erase, Bool.and_eq_true, decide_eq_true_eq]
            · rw [hrem, RatMatchingInstance.toReal_size]; push_cast; rfl
          · have hfitR : ¬ r.toReal.size p.1 ≤ s.remCap := fun h ↦ hfit (hfit_iff.1 h)
            rw [augmGreedyFixStepReadingA_none_fail r.toReal hsh hne hmp hjs hfitR]
            simp only [hfit, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hocc, hpa, hact, hrem, trivial⟩
        | some ip =>
          have hjs : s.occ p.2 = some ip := (congrFun hocc p.2).trans hj
          dsimp only
          by_cases hfit : decide (r.size p.1 ≤ q.remCap) = true
          · have hfitR : r.toReal.size p.1 ≤ s.remCap := hfit_iff.2 hfit
            simp only [hfit, ↓reduceIte]
            by_cases hrep : ratReplaces .mech3Fix r p.1 ip p.2 = true
            · have hrepR : AugmGreedyMode.mech3Fix.replaces r.toReal p.1 ip p.2 :=
                (ratReplaces_iff .mech3Fix r p.1 ip p.2).1 hrep
              rw [augmGreedyFixStepReadingA_some_replace r.toReal hsh hne hmp hjs hfitR hrepR]
              simp only [hrep, ↓reduceIte]
              refine ⟨hocc_upd, hpa_upd, fun ⟨u1, u2⟩ ↦ ?_, ?_, trivial⟩
              · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  hact_erase, hpa_upd, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_or]
              · rw [hrem, RatMatchingInstance.toReal_size, RatMatchingInstance.toReal_size]
                push_cast; rfl
            · have hrepR : ¬ AugmGreedyMode.mech3Fix.replaces r.toReal p.1 ip p.2 :=
                fun h ↦ hrep ((ratReplaces_iff .mech3Fix r p.1 ip p.2).2 h)
              rw [augmGreedyFixStepReadingA_some_reject r.toReal hsh hne hmp hjs hfitR hrepR]
              simp only [hrep, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hocc, hpa, hact_erase, hrem, hsh⟩
          · have hfitR : ¬ r.toReal.size p.1 ≤ s.remCap := fun h ↦ hfit (hfit_iff.1 h)
            rw [augmGreedyFixStepReadingA_some_fail r.toReal hsh hne hmp hjs hfitR]
            simp only [hfit, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hocc, hpa, hact, hrem, trivial⟩

/-- Fast Reading-A allocation evaluation whenever the rational trace halts at step
`t ≤ (n * k + 1)^2`. -/
theorem augmGreedyFixReadingA_eq_ratReadingA_occ {n k : ℕ} (r : RatMatchingInstance n k)
    (hsize : ∀ i, 0 < r.size i) {t : ℕ} (hh : (ratReadingATrace r t).halted = true)
    (ht : t ≤ (n * k + 1) * (n * k + 1)) :
    augmGreedyFixReadingA r.toReal = (ratReadingATrace r t).occ := by
  have hsim := augmGreedyFixTraceReadingA_eq_ratReadingATrace r hsize t
  have hhR : (augmGreedyFixTraceReadingA r.toReal t).halted = true := hsim.2.2.2.2.trans hh
  rw [augmGreedyFixReadingA_eq_occ, augmGreedyFixTraceReadingA_eq_of_halted r.toReal hhR ht]
  exact hsim.1

end Papers.arxiv_2605_12040
