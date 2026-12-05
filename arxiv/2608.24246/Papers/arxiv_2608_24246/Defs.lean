module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Da-Jung Cho, Szilárd Zsolt Fazekas, Max
   Wiedenhöft, "Deterministic Bandwidth of Finite Languages", arXiv:2608.24246,
   https://arxiv.org/abs/2608.24246, DOI: https://doi.org/10.4204/EPTCS.451.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-! # Core Definitions for Deterministic Bandwidth of Finite Languages

Core automata carriers, circular bandwidth metrics, language classes, and minimum DFA bandwidth
for `arXiv:2608.24246` (*Deterministic Bandwidth of Finite Languages*, Cho–Fazekas–Wiedenhöft).

## Main definitions

* `PartialDFA`: partial deterministic finite automaton with single-valued partial transition
  function `step : Q → α → Option Q`, initial state `start : Q`, and accepting set `accept : Set Q`.
* `circularDist`: circular forward distance `(j - i) mod n` on `{0, ..., n - 1}`.
* `HasNFABandwidth`: $k$-bandwidth NFA (`definition:k-bandwidth-NFA`, `main.tex:140-142`) on
  `Cslib.Automata.εNA.FinAcc`.
* `PartialDFA.HasBandwidth`: $k$-bandwidth partial DFA (`definition:k-bandwidth-DFA`,
  `main.tex:146-148`), defined directly via `HasNFABandwidth` on the embedded `εNA.FinAcc`.
* `dfaBandwidthClass` ($\mathcal{L}_{d, k}$) and `finiteDFABandwidthClass` ($\mathcal{L}_{f, k}$).
* `dfaBandwidth` ($\mathrm{bw}_{\mathrm{DFA}}(L)$, `main.tex:544-547`).

## Main results

* `PartialDFA.toEpsilonNA_language_eq`, `PartialDFA.ofDFA_accepts`, `PartialDFA.ofDAFinAcc_accepts`:
  exact language preservation across `Mathlib.Computability.DFA`, `Cslib.Automata.DA.FinAcc`,
  `Cslib.Automata.NA.FinAcc`, and `Cslib.Automata.εNA.FinAcc`.
* `PartialDFA.hasBandwidth_iff`, `PartialDFA.hasBandwidth_iff_start_zero`: circular-shift-invariant
  characterizations of $k$-bandwidth partial DFAs.
* `dfaBandwidth_zero`, `dfaBandwidth_one`: $\mathrm{bw}_{\mathrm{DFA}}(\emptyset) = 1$ and
  $\mathrm{bw}_{\mathrm{DFA}}(\{\varepsilon\}) = 1$ (`main.tex:499`).
* `PartialDFA.length_lt_card_of_mem_accepts_finite`: every word accepted by a finite-state
  partial DFA recognizing a finite language has length strictly less than $|Q|$.
-/

public section

namespace Papers.arxiv_2608_24246

open Cslib.Automata

/-! ## Partial Deterministic Finite Automata -/

/-- A partial deterministic finite automaton (partial DFA) over state type `Q` and alphabet `Σ`.
Transitions are given by a single-valued partial function `step : Q → α → Option Q`, avoiding the
need for an explicit sink state (`main.tex:135, 144`). -/
@[ext]
structure PartialDFA (Q α : Type*) where
  /-- Single-valued partial transition function. -/
  step : Q → α → Option Q
  /-- Initial state. -/
  start : Q
  /-- Set of accepting (final) states. -/
  accept : Set Q

namespace PartialDFA

variable {Q Q' α : Type*}

/-- Extended partial transition function $\hat\delta(q, w)$ starting from state `q`. -/
@[expose]
def evalFrom (M : PartialDFA Q α) (q : Q) : List α → Option Q
  | [] => some q
  | a :: w => (M.step q a).bind (fun q' ↦ M.evalFrom q' w)

/-- Extended partial transition function $\hat\delta(q_0, w)$ starting from `M.start`. -/
@[expose]
def eval (M : PartialDFA Q α) (w : List α) : Option Q :=
  M.evalFrom M.start w

@[simp]
theorem evalFrom_nil (M : PartialDFA Q α) (q : Q) : M.evalFrom q [] = some q := rfl

@[simp]
theorem evalFrom_cons (M : PartialDFA Q α) (q : Q) (a : α) (w : List α) :
    M.evalFrom q (a :: w) = (M.step q a).bind (fun q' ↦ M.evalFrom q' w) := rfl

theorem evalFrom_singleton (M : PartialDFA Q α) (q : Q) (a : α) :
    M.evalFrom q [a] = M.step q a := by
  cases h : M.step q a <;> simp [evalFrom, h]

theorem eval_eq_evalFrom (M : PartialDFA Q α) (w : List α) :
    M.eval w = M.evalFrom M.start w := rfl

@[simp]
theorem eval_nil (M : PartialDFA Q α) : M.eval [] = some M.start := rfl

theorem eval_cons (M : PartialDFA Q α) (a : α) (w : List α) :
    M.eval (a :: w) = (M.step M.start a).bind (fun q' ↦ M.evalFrom q' w) := rfl

@[simp]
theorem eval_singleton (M : PartialDFA Q α) (a : α) : M.eval [a] = M.step M.start a :=
  M.evalFrom_singleton M.start a

/-- Composition of `evalFrom` along word concatenation. -/
theorem evalFrom_append (M : PartialDFA Q α) (q : Q) (u v : List α) :
    M.evalFrom q (u ++ v) = (M.evalFrom q u).bind (fun q' ↦ M.evalFrom q' v) := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases h : M.step q a with
    | none => simp
    | some q' => simp [ih q']

/-- If `evalFrom q (u ++ v) = some r`, then `evalFrom q u` is defined and reaches `r` along `v`. -/
theorem evalFrom_append_eq_some_iff (M : PartialDFA Q α) (q r : Q) (u v : List α) :
    M.evalFrom q (u ++ v) = some r ↔
      ∃ p, M.evalFrom q u = some p ∧ M.evalFrom p v = some r := by
  rw [evalFrom_append]
  cases M.evalFrom q u <;> simp

/-- Right-extension equation for `evalFrom`. -/
theorem evalFrom_append_singleton (M : PartialDFA Q α) (q : Q) (u : List α) (a : α) :
    M.evalFrom q (u ++ [a]) = (M.evalFrom q u).bind (fun q' ↦ M.step q' a) := by
  rw [evalFrom_append]
  cases M.evalFrom q u <;> simp

/-- Composition of `eval` along word concatenation. -/
theorem eval_append (M : PartialDFA Q α) (u v : List α) :
    M.eval (u ++ v) = (M.eval u).bind (fun q' ↦ M.evalFrom q' v) :=
  M.evalFrom_append M.start u v

/-- Right-extension equation for `eval`. -/
theorem eval_append_singleton (M : PartialDFA Q α) (u : List α) (a : α) :
    M.eval (u ++ [a]) = (M.eval u).bind (fun q' ↦ M.step q' a) :=
  M.evalFrom_append_singleton M.start u a

/-- If `eval (u ++ v) = some r`, then `eval u` is defined and reaches `r` along `v`. -/
theorem eval_append_eq_some_iff (M : PartialDFA Q α) (r : Q) (u v : List α) :
    M.eval (u ++ v) = some r ↔ ∃ p, M.eval u = some p ∧ M.evalFrom p v = some r :=
  M.evalFrom_append_eq_some_iff M.start r u v

/-- Residual language $R_M(q) = \{w \in \Sigma^* \mid \hat\delta(q, w) \in F\}$ of a state `q`
(`main.tex:693-695`). -/
def acceptsFrom (M : PartialDFA Q α) (q : Q) : Language α :=
  {w | ∃ r ∈ M.accept, M.evalFrom q w = some r}

/-- Language $L(M)$ accepted by the partial DFA `M` (`main.tex:134-135`). -/
def accepts (M : PartialDFA Q α) : Language α :=
  M.acceptsFrom M.start

/-- `M.accepts` equals the residual language of `M.start`. -/
theorem accepts_eq_acceptsFrom_start (M : PartialDFA Q α) :
    M.accepts = M.acceptsFrom M.start := by rfl

/-- Membership in `M.acceptsFrom q`. -/
theorem mem_acceptsFrom (M : PartialDFA Q α) (q : Q) (w : List α) :
    w ∈ M.acceptsFrom q ↔ ∃ r ∈ M.accept, M.evalFrom q w = some r := Iff.rfl

/-- Membership in `M.accepts`. -/
theorem mem_accepts (M : PartialDFA Q α) (w : List α) :
    w ∈ M.accepts ↔ ∃ r ∈ M.accept, M.eval w = some r := Iff.rfl

@[simp]
theorem nil_mem_acceptsFrom (M : PartialDFA Q α) (q : Q) :
    [] ∈ M.acceptsFrom q ↔ q ∈ M.accept := by
  simp [mem_acceptsFrom]

@[simp]
theorem nil_mem_accepts (M : PartialDFA Q α) :
    [] ∈ M.accepts ↔ M.start ∈ M.accept :=
  M.nil_mem_acceptsFrom M.start

/-- Residual language identity $R_M(\hat\delta(q, u)) = u^{-1} R_M(q)$ (`main.tex:696-698`). -/
theorem mem_acceptsFrom_of_evalFrom {M : PartialDFA Q α} {q p : Q} {u v : List α}
    (hu : M.evalFrom q u = some p) :
    v ∈ M.acceptsFrom p ↔ u ++ v ∈ M.acceptsFrom q := by
  simp [mem_acceptsFrom, evalFrom_append, hu]

/-- Residual language identity for states reached from `M.start`. -/
theorem mem_acceptsFrom_of_eval {M : PartialDFA Q α} {p : Q} {u v : List α}
    (hu : M.eval u = some p) :
    v ∈ M.acceptsFrom p ↔ u ++ v ∈ M.accepts :=
  M.mem_acceptsFrom_of_evalFrom hu

/-- Every prefix of an accepted word has a defined run in `M`. -/
theorem eval_ne_none_of_append_mem {M : PartialDFA Q α} {u v : List α}
    (h : u ++ v ∈ M.accepts) : ∃ p, M.eval u = some p := by
  obtain ⟨r, -, hr⟩ := (M.mem_accepts (u ++ v)).mp h
  obtain ⟨p, hp, -⟩ := (M.eval_append_eq_some_iff r u v).mp hr
  exact ⟨p, hp⟩

/-- `Cslib.Automata.Acceptor` instance for `PartialDFA`. -/
instance : Acceptor (PartialDFA Q α) α where
  Accepts M w := w ∈ M.accepts

@[simp]
theorem acceptor_language_eq (M : PartialDFA Q α) : Acceptor.language M = M.accepts := rfl

/-! ### Bridges to Mathlib and Cslib Automata -/

/-- View a total `Mathlib.Computability.DFA` as a `PartialDFA`. -/
def ofDFA (M : DFA α Q) : PartialDFA Q α where
  step q a := some (M.step q a)
  start := M.start
  accept := M.accept

@[simp]
theorem ofDFA_evalFrom (M : DFA α Q) (q : Q) (w : List α) :
    (ofDFA M).evalFrom q w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom_cons]
    exact ih (M.step q a)

@[simp]
theorem ofDFA_accepts (M : DFA α Q) : (ofDFA M).accepts = M.accepts := by
  ext w
  rw [accepts, mem_acceptsFrom, ofDFA_evalFrom]
  simp [DFA.mem_accepts, DFA.eval, ofDFA]

/-- View a total `Cslib.Automata.DA.FinAcc` as a `PartialDFA`. -/
def ofDAFinAcc (M : DA.FinAcc Q α) : PartialDFA Q α where
  step q a := some (M.tr q a)
  start := M.start
  accept := M.accept

@[simp]
theorem ofDAFinAcc_evalFrom (M : DA.FinAcc Q α) (q : Q) (w : List α) :
    (ofDAFinAcc M).evalFrom q w = some (M.mtr q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom_cons]
    exact ih (M.tr q a)

@[simp]
theorem ofDAFinAcc_accepts (M : DA.FinAcc Q α) :
    (ofDAFinAcc M).accepts = Acceptor.language M := by
  ext w
  rw [accepts, mem_acceptsFrom, ofDAFinAcc_evalFrom]
  simp [Acceptor.mem_language, Acceptor.Accepts, ofDAFinAcc]

/-- View a `PartialDFA` as a `Cslib.Automata.NA.FinAcc` (without $\varepsilon$-transitions). -/
def toNA (M : PartialDFA Q α) : NA.FinAcc Q α where
  Tr q a q' := M.step q a = some q'
  start := {M.start}
  accept := M.accept

/-- View a `PartialDFA` as a `Cslib.Automata.εNA.FinAcc` (with no $\varepsilon$-transitions),
matching Definition 2 (`definition:k-bandwidth-DFA`, `main.tex:146-148`). -/
def toEpsilonNA (M : PartialDFA Q α) : εNA.FinAcc Q α where
  Tr q oa q' := match oa with
    | none => False
    | some a => M.step q a = some q'
  start := {M.start}
  accept := M.accept

private theorem toEpsilonNA_mTr_iff (M : PartialDFA Q α) (q q' : Q) (μs : List (Option α)) :
    M.toEpsilonNA.MTr q μs q' ↔
      ∃ w : List α, μs = w.map some ∧ M.evalFrom q w = some q' := by
  induction μs generalizing q with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨w, hw, hq⟩
      cases w with
      | nil =>
        simp only [evalFrom_nil, Option.some.injEq] at hq
        subst hq
        exact Cslib.LTS.MTr.refl
      | cons _ _ => simp at hw
  | cons μ μs ih =>
    constructor
    · intro h
      cases h with
      | stepL htr hm =>
        cases μ with
        | none => exact False.elim htr
        | some a =>
          obtain ⟨w, rfl, hw⟩ := (ih _).mp hm
          exact ⟨a :: w, rfl, by rw [evalFrom_cons, htr, Option.bind_some, hw]⟩
    · rintro ⟨w, hw, hev⟩
      cases w with
      | nil => simp at hw
      | cons a w =>
        simp only [List.map_cons, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        simp only [evalFrom_cons] at hev
        cases hstep : M.step q a with
        | none => simp [hstep] at hev
        | some q₁ =>
          simp only [hstep, Option.bind_some] at hev
          exact Cslib.LTS.MTr.stepL hstep ((ih q₁).mpr ⟨w, rfl, hev⟩)

private lemma reduceOption_map_some {α : Type*} (w : List α) :
    (w.map some).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a w _ => simp [List.reduceOption]

/-- The `εNA.FinAcc` embedding of a `PartialDFA` accepts the exact same language. -/
@[simp]
theorem toEpsilonNA_language_eq (M : PartialDFA Q α) :
    Acceptor.language M.toEpsilonNA = M.accepts := by
  ext w
  rw [εNA.FinAcc.mem_language_iff, M.mem_accepts]
  constructor
  · rintro ⟨s, hs, t, ht, μs, hred, hm⟩
    have hs' : s = M.start := hs
    subst hs'
    obtain ⟨w', rfl, hw'⟩ := (M.toEpsilonNA_mTr_iff M.start t μs).mp hm
    have hw_eq : w' = w := by rwa [reduceOption_map_some] at hred
    subst hw_eq
    exact ⟨t, ht, hw'⟩
  · rintro ⟨t, ht, hev⟩
    exact ⟨M.start, rfl, t, ht, w.map some, reduceOption_map_some w,
      (M.toEpsilonNA_mTr_iff M.start t _).mpr ⟨w, rfl, hev⟩⟩

/-- Reindex the state space of a `PartialDFA` along a bijection `e : Q ≃ Q'`. -/
def reindex (e : Q ≃ Q') (M : PartialDFA Q α) : PartialDFA Q' α where
  step q' a := (M.step (e.symm q') a).map e
  start := e M.start
  accept := e.symm ⁻¹' M.accept

@[simp]
theorem evalFrom_reindex (e : Q ≃ Q') (M : PartialDFA Q α) (q' : Q') (w : List α) :
    (M.reindex e).evalFrom q' w = (M.evalFrom (e.symm q') w).map e := by
  induction w generalizing q' with
  | nil => simp
  | cons a w ih =>
    rw [evalFrom_cons, evalFrom_cons]
    change ((M.step (e.symm q') a).map e).bind _ = _
    cases h : M.step (e.symm q') a with
    | none => simp
    | some q₁ =>
      simp only [Option.map_some, Option.bind_some]
      simpa using ih (e q₁)

@[simp]
theorem eval_reindex (e : Q ≃ Q') (M : PartialDFA Q α) (w : List α) :
    (M.reindex e).eval w = (M.eval w).map e := by
  simpa [eval, reindex] using M.evalFrom_reindex e (e M.start) w

@[simp]
theorem accepts_reindex (e : Q ≃ Q') (M : PartialDFA Q α) :
    (M.reindex e).accepts = M.accepts := by
  ext w
  rw [mem_accepts, mem_accepts, eval_reindex]
  constructor
  · rintro ⟨r', hr', hmap⟩
    cases h : M.eval w with
    | none => simp [h] at hmap
    | some r =>
      simp only [h, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      exact ⟨r, by simpa [reindex] using hr', rfl⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨e r, by simpa [reindex] using hr, by simp [h]⟩

/-! ### Pumping / Maximum Word Length Bound for Finite-Language Partial DFAs -/

/-- If a state `q` reaches itself via a nonempty word `v`, then repeating `v` stays at `q`. -/
private theorem evalFrom_loop (M : PartialDFA Q α) {q : Q} {v : List α}
    (hv : M.evalFrom q v = some q) :
    ∀ m : ℕ, M.evalFrom q (List.replicate m v).flatten = some q
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, evalFrom_append, hv, Option.bind_some]
    exact evalFrom_loop M hv m

/-- Every word accepted by a finite-state partial DFA recognizing a finite language has length
strictly less than the number of states `Fintype.card Q` (`main.tex:430`). -/
theorem length_lt_card_of_mem_accepts_finite [Fintype Q] (M : PartialDFA Q α)
    (hfin : M.accepts.Finite) {w : List α} (hw : w ∈ M.accepts) :
    w.length < Fintype.card Q := by
  by_contra hge
  push Not at hge
  obtain ⟨r, hr_acc, hr_eval⟩ := (M.mem_accepts w).mp hw
  have hpref : ∀ i : Fin (w.length + 1), ∃ q, M.eval (w.take i) = some q := by
    intro i
    have hsplit : w.take i ++ w.drop i = w := List.take_append_drop i w
    exact M.eval_ne_none_of_append_mem (hsplit.symm ▸ hw)
  classical
  let f : Fin (w.length + 1) → Q := fun i ↦ (hpref i).choose
  have hf : ∀ i : Fin (w.length + 1), M.eval (w.take i) = some (f i) :=
    fun i ↦ (hpref i).choose_spec
  have hlt : Fintype.card Q < Fintype.card (Fin (w.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  wlog hile : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  let u := w.take i
  let v := (w.drop i).take (j - i)
  let z := w.drop j
  have huv : u ++ v = w.take j := by
    have h1 : w.take i ++ (w.drop i).take (j - i) = w.take (i + (j - i)) := by
      rw [← List.take_add]
    rw [Nat.add_sub_of_le (Nat.le_of_lt hile)] at h1
    exact h1
  have huvz : (u ++ v) ++ z = w := by
    rw [huv, List.take_append_drop]
  have hv_ne : v ≠ [] := by
    intro hnil
    have hlen : v.length = j - i := by
      simp only [v, List.length_take, List.length_drop]
      omega
    rw [hnil, List.length_nil] at hlen
    omega
  have hu_eval : M.eval u = some (f i) := hf i
  have huv_eval : M.eval (u ++ v) = some (f j) := by rw [huv]; exact hf j
  have hv_loop : M.evalFrom (f i) v = some (f i) := by
    rw [eval_append, hu_eval, Option.bind_some] at huv_eval
    rw [hfeq] at huv_eval ⊢
    exact huv_eval
  have hz_eval : M.evalFrom (f i) z = some r := by
    rw [← huvz, eval_append, huv_eval, Option.bind_some, ← hfeq] at hr_eval
    exact hr_eval
  let pump : ℕ → List α := fun m ↦ u ++ (List.replicate m v).flatten ++ z
  have hpump_mem : ∀ m, pump m ∈ M.accepts := by
    intro m
    rw [mem_accepts]
    refine ⟨r, hr_acc, ?_⟩
    simp only [pump, eval_append, hu_eval, Option.bind_some, evalFrom_loop M hv_loop m, hz_eval]
  have hpump_inj : Function.Injective pump := by
    intro m₁ m₂ hEq
    have hlen := congrArg List.length hEq
    simp only [pump, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hlen
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv_ne
    nlinarith
  exact Set.infinite_range_of_injective hpump_inj (hfin.subset (Set.range_subset_iff.mpr hpump_mem))

end PartialDFA

/-! ## Circular Distance and Bandwidth Definitions -/

/-- Circular forward distance `(j - i) mod n` on `{0, ..., n - 1}`.
For `i, j < n`, this equals the unique `d < n` with `i + d ≡ j (mod n)` (`main.tex:141`). -/
@[expose]
def circularDist (n i j : ℕ) : ℕ :=
  (j + n - i) % n

theorem circularDist_lt {n i j : ℕ} (hn : 0 < n) : circularDist n i j < n :=
  Nat.mod_lt _ hn

theorem circularDist_self (n i : ℕ) : circularDist n i i = 0 := by
  simp [circularDist]

theorem circularDist_eq_sub {n i j : ℕ} (hij : i ≤ j) (hjn : j < n) :
    circularDist n i j = j - i := by
  unfold circularDist
  have h1 : j + n - i = (j - i) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem circularDist_pos_iff {n i j : ℕ} (hi : i < n) (hj : j < n) :
    0 < circularDist n i j ↔ i ≠ j := by
  unfold circularDist
  constructor
  · intro h heq
    subst heq
    simp at h
  · intro hne
    by_cases hle : i ≤ j
    · have h1 : j + n - i = (j - i) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Advancing from `i` by `circularDist n i j` modulo `n` lands at `j`. -/
theorem circularDist_add_mod {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (i + circularDist n i j) % n = j := by
  unfold circularDist
  rw [Nat.add_mod_mod]
  have hsum : i + (j + n - i) = j + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Circular distance is invariant under cyclic shifts `(· + c) % n`. -/
theorem circularDist_shift {n i j c : ℕ} (hi : i < n) :
    circularDist n ((i + c) % n) ((j + c) % n) = circularDist n i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  unfold circularDist
  set x := ((j + c) % n + n - (i + c) % n) % n
  set y := (j + n - i) % n
  set z := (i + c) % n
  have hlt1 : x < n := Nat.mod_lt _ hn
  have hlt2 : y < n := Nat.mod_lt _ hn
  have hz : z < n := Nat.mod_lt _ hn
  have hsub : (j + c) % n + n - z + z = (j + c) % n + n := by omega
  have hcongr1 : (x + z) % n = (j + c) % n := by
    change (((j + c) % n + n - z) % n + z) % n = (j + c) % n
    rw [Nat.mod_add_mod, hsub, Nat.add_mod_right, Nat.mod_mod]
  have hcongr2 : (y + z) % n = (j + c) % n := by
    change ((j + n - i) % n + (i + c) % n) % n = (j + c) % n
    rw [← Nat.add_mod]
    have h2 : (j + n - i) + (i + c) = (j + c) + n := by omega
    rw [h2, Nat.add_mod_right]
  have heq : (x + z) % n = (y + z) % n := hcongr1.trans hcongr2.symm
  have hmod_cases : ∀ u < n, (u + z) % n = if u + z < n then u + z else u + z - n := by
    intro u hu
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub' : u + z = (u + z - n) + n := by omega
      have hlt' : u + z - n < n := by omega
      rw [hsub', Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
      omega
  rw [hmod_cases x hlt1, hmod_cases y hlt2] at heq
  split_ifs at heq <;> omega

/-- If `i + k < n` and `circularDist n i j ≤ k` (with `j < n`), then no wrap-around occurs
and `i ≤ j ≤ i + k`. -/
theorem le_of_circularDist_le {n i j k : ℕ} (hj : j < n)
    (hno : i + k < n) (hd : circularDist n i j ≤ k) :
    i ≤ j ∧ j ≤ i + k := by
  by_cases hij : i ≤ j
  · rw [circularDist_eq_sub hij hj] at hd
    omega
  · unfold circularDist at hd
    rw [Nat.mod_eq_of_lt (by omega)] at hd
    omega

/-- Crossing a cut after position `cut` in a circular ordering of size `n`: if `u ≤ cut < v < n`
and `circularDist n u v ≤ h`, then `cut + 1 - h ≤ u`. -/
theorem cut_crossing_lower_bound {n u v cut h : ℕ} (hu : u ≤ cut) (hcut : cut < v) (hv : v < n)
    (hd : circularDist n u v ≤ h) :
    cut + 1 - h ≤ u := by
  rw [circularDist_eq_sub (by omega) hv] at hd
  omega

/-- Definition 1 (`definition:k-bandwidth-NFA`, `main.tex:140-142`):
Given $k \in \mathbb{N}$ ($k \ge 1$), an NFA with $\varepsilon$-transitions
`A : Cslib.Automata.εNA.FinAcc Q α` is $k$-bandwidth if its states can be indexed as
$Q = \{q_0, \dots, q_{n-1}\}$ such that every transition $q_i \xrightarrow{a} q_j$
($a \in \Sigma \cup \{\varepsilon\}$) satisfies $0 < (j - i) \bmod n \le k$. -/
def HasNFABandwidth {Q α : Type*} (A : εNA.FinAcc Q α) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (n : ℕ) (idx : Q ≃ Fin n),
    ∀ q₁ q₂ (a : Option α), A.Tr q₁ a q₂ →
      0 < circularDist n (idx q₁) (idx q₂) ∧ circularDist n (idx q₁) (idx q₂) ≤ k

/-- Definition 2 (`definition:k-bandwidth-DFA`, `main.tex:146-148`):
Given $k \in \mathbb{N}$ ($k \ge 1$), a partial DFA `A` is $k$-bandwidth ($k$-BW-DFA) if it is also
a $k$-bandwidth NFA (via its canonical `εNA.FinAcc` embedding). -/
def PartialDFA.HasBandwidth {Q α : Type*} (A : PartialDFA Q α) (k : ℕ) : Prop :=
  HasNFABandwidth A.toEpsilonNA k

namespace PartialDFA

variable {Q Q' α : Type*}

/-- Direct characterization of `A.HasBandwidth k` in terms of `A.step`. -/
theorem hasBandwidth_iff (A : PartialDFA Q α) (k : ℕ) :
    A.HasBandwidth k ↔
      0 < k ∧ ∃ (n : ℕ) (idx : Q ≃ Fin n),
        ∀ q₁ a q₂, A.step q₁ a = some q₂ →
          0 < circularDist n (idx q₁) (idx q₂) ∧ circularDist n (idx q₁) (idx q₂) ≤ k := by
  unfold HasBandwidth HasNFABandwidth
  constructor
  · rintro ⟨hk, n, idx, htr⟩
    exact ⟨hk, n, idx, fun q₁ a q₂ hstep ↦ htr q₁ q₂ (some a) hstep⟩
  · rintro ⟨hk, n, idx, hstep⟩
    refine ⟨hk, n, idx, fun q₁ q₂ oa htr ↦ ?_⟩
    cases oa with
    | none => exact False.elim htr
    | some a => exact hstep q₁ a q₂ htr

/-- Cyclic shift of `Fin n` sending a designated element `p` to `0`. -/
private def shiftEquiv {n : ℕ} (p : Fin n) : Fin n ≃ Fin n where
  toFun x := ⟨(x.val + (n - p.val)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 p))⟩
  invFun y := ⟨(y.val + p.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 p))⟩
  left_inv x := by
    ext
    dsimp only
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
    have h1 : ((x.val + (n - p.val)) % n + p.val) % n = (x.val + n) % n := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    ext
    dsimp only
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
    have h1 : ((y.val + p.val) % n + (n - p.val)) % n = (y.val + n) % n := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

/-- Any $k$-bandwidth ordering of `A` can be cyclically shifted so that any chosen state `q₀`
receives index `0` (`main.tex:336, 770`). -/
theorem hasBandwidth_exists_idx_zero {A : PartialDFA Q α} {k : ℕ} (h : A.HasBandwidth k) (q₀ : Q) :
    ∃ (n : ℕ) (idx : Q ≃ Fin n),
      (idx q₀ : ℕ) = 0 ∧
      ∀ q₁ a q₂, A.step q₁ a = some q₂ →
        0 < circularDist n (idx q₁) (idx q₂) ∧ circularDist n (idx q₁) (idx q₂) ≤ k := by
  obtain ⟨-, n, idx, hstep⟩ := (A.hasBandwidth_iff k).mp h
  let e : Q ≃ Fin n := idx.trans (shiftEquiv (idx q₀))
  refine ⟨n, e, ?_, ?_⟩
  · have hq := (idx q₀).isLt
    change (idx q₀ + (n - idx q₀)) % n = 0
    rw [Nat.add_sub_of_le (Nat.le_of_lt hq), Nat.mod_self]
  · intro q₁ a q₂ hs
    have hdist : circularDist n (e q₁) (e q₂) = circularDist n (idx q₁) (idx q₂) :=
      circularDist_shift (idx q₁).isLt
    rw [hdist]
    exact hstep q₁ a q₂ hs

/-- Characterization of `HasBandwidth` with `A.start` pinned to index `0`. -/
theorem hasBandwidth_iff_start_zero (A : PartialDFA Q α) (k : ℕ) :
    A.HasBandwidth k ↔
      0 < k ∧ ∃ (n : ℕ) (idx : Q ≃ Fin n),
        (idx A.start : ℕ) = 0 ∧
        ∀ q₁ a q₂, A.step q₁ a = some q₂ →
          0 < circularDist n (idx q₁) (idx q₂) ∧ circularDist n (idx q₁) (idx q₂) ≤ k := by
  constructor
  · intro h
    exact ⟨((A.hasBandwidth_iff k).mp h).1, hasBandwidth_exists_idx_zero h A.start⟩
  · rintro ⟨hk, n, idx, -, hstep⟩
    exact (A.hasBandwidth_iff k).mpr ⟨hk, n, idx, hstep⟩

/-- Monotonicity of bandwidth: every $k$-BW-DFA is a $k'$-BW-DFA for $k \le k'$. -/
theorem HasBandwidth.mono {A : PartialDFA Q α} {k k' : ℕ} (h : A.HasBandwidth k) (hle : k ≤ k') :
    A.HasBandwidth k' := by
  obtain ⟨hk, n, idx, hstep⟩ := (A.hasBandwidth_iff k).mp h
  exact (A.hasBandwidth_iff k').mpr ⟨lt_of_lt_of_le hk hle, n, idx, fun q₁ a q₂ hs ↦
    ⟨(hstep q₁ a q₂ hs).1, (hstep q₁ a q₂ hs).2.trans hle⟩⟩

/-- Bandwidth is preserved by reindexing states along a bijection. -/
theorem HasBandwidth.reindex {A : PartialDFA Q α} {k : ℕ} (h : A.HasBandwidth k) (e : Q ≃ Q') :
    (A.reindex e).HasBandwidth k := by
  obtain ⟨hk, n, idx, hstep⟩ := (A.hasBandwidth_iff k).mp h
  refine (PartialDFA.hasBandwidth_iff _ k).mpr ⟨hk, n, e.symm.trans idx, ?_⟩
  intro q₁' a q₂' hs
  simp only [PartialDFA.reindex] at hs
  cases h1 : A.step (e.symm q₁') a with
  | none => simp [h1] at hs
  | some q₂ =>
    simp only [h1, Option.map_some, Option.some.injEq] at hs
    subst hs
    simpa using hstep (e.symm q₁') a q₂ h1

/-- A $k$-BW-DFA has no self-loops (`main.tex:141, 997`). -/
theorem HasBandwidth.ne_of_step {A : PartialDFA Q α} {k : ℕ} (h : A.HasBandwidth k)
    {q₁ q₂ : Q} {a : α} (hs : A.step q₁ a = some q₂) : q₁ ≠ q₂ := by
  obtain ⟨-, n, idx, hstep⟩ := (A.hasBandwidth_iff k).mp h
  intro heq
  subst heq
  have hpos := (hstep q₁ a q₁ hs).1
  rw [circularDist_self] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Bounded-length paths in a $k$-BW-DFA cannot wrap around when `w.length * k < n`. -/
theorem evalFrom_idx_le_of_bandwidth {A : PartialDFA Q α} {n k : ℕ} (idx : Q ≃ Fin n)
    (hstep : ∀ q₁ a q₂, A.step q₁ a = some q₂ →
      0 < circularDist n (idx q₁) (idx q₂) ∧ circularDist n (idx q₁) (idx q₂) ≤ k)
    {q₀ q : Q} (hq₀ : (idx q₀ : ℕ) = 0) {w : List α}
    (hno : w.length * k < n) (hev : A.evalFrom q₀ w = some q) :
    (idx q : ℕ) ≤ w.length * k := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    simp only [evalFrom_nil, Option.some.injEq] at hev
    subst hev
    simp [hq₀]
  | append_singleton u a ih =>
    rw [evalFrom_append_singleton] at hev
    cases hu : A.evalFrom q₀ u with
    | none => simp [hu] at hev
    | some p =>
      simp only [hu, Option.bind_some] at hev
      have hlen : (u ++ [a]).length = u.length + 1 := by simp
      have hno_u : u.length * k < n := by
        rw [hlen, Nat.add_mul, Nat.one_mul] at hno
        omega
      have hp_le : (idx p : ℕ) ≤ u.length * k := ih hno_u hu
      have hno_step : (idx p : ℕ) + k < n := by
        rw [hlen, Nat.add_mul, Nat.one_mul] at hno
        omega
      have hd := (hstep p a q hev).2
      have hq_le := (le_of_circularDist_le (idx q).isLt hno_step hd).2
      rw [hlen, Nat.add_mul, Nat.one_mul]
      omega

end PartialDFA

/-! ## Language Classes and Minimum DFA Bandwidth -/

/-- A language $L \subseteq \Sigma^*$ is recognizable by a $k$-BW-DFA ($L \in \mathcal{L}_{d, k}$,
`main.tex:188`). -/
def IsBandwidthDFALanguage {α : Type*} (k : ℕ) (L : Language α) : Prop :=
  ∃ (n : ℕ) (A : PartialDFA (Fin n) α), A.HasBandwidth k ∧ A.accepts = L

/-- Characterization of `IsBandwidthDFALanguage`. -/
theorem isBandwidthDFALanguage_iff {α : Type*} {k : ℕ} {L : Language α} :
    IsBandwidthDFALanguage k L ↔
      ∃ (n : ℕ) (A : PartialDFA (Fin n) α), A.HasBandwidth k ∧ A.accepts = L := Iff.rfl

/-- Any finite-state $k$-BW-DFA over an arbitrary state universe witnesses
`IsBandwidthDFALanguage k`. -/
theorem IsBandwidthDFALanguage.of_partialDFA {Q α : Type*} {k : ℕ} {A : PartialDFA Q α}
    (hbw : A.HasBandwidth k) : IsBandwidthDFALanguage k A.accepts := by
  obtain ⟨-, n, idx, -⟩ := (A.hasBandwidth_iff k).mp hbw
  exact ⟨n, A.reindex idx, hbw.reindex idx, A.accepts_reindex idx⟩

/-- Monotonicity of `IsBandwidthDFALanguage` in `k`. -/
theorem IsBandwidthDFALanguage.mono {α : Type*} {k k' : ℕ} {L : Language α}
    (h : IsBandwidthDFALanguage k L) (hle : k ≤ k') : IsBandwidthDFALanguage k' L := by
  obtain ⟨n, A, hbw, hacc⟩ := h
  exact ⟨n, A, hbw.mono hle, hacc⟩

/-- Every $k$-BW-DFA language requires $k \ge 1$. -/
theorem IsBandwidthDFALanguage.pos {α : Type*} {k : ℕ} {L : Language α}
    (h : IsBandwidthDFALanguage k L) : 0 < k := by
  obtain ⟨_, A, hbw, _⟩ := h
  exact ((A.hasBandwidth_iff k).mp hbw).1

/-- The class $\mathcal{L}_{d, k}$ of languages over $\Sigma$ recognized by $k$-BW-DFAs
(`main.tex:188`). -/
def dfaBandwidthClass (α : Type*) (k : ℕ) : Set (Language α) :=
  {L | IsBandwidthDFALanguage k L}

/-- The class $\mathcal{L}_{f, k}$ of finite languages over $\Sigma$ recognized by $k$-BW-DFAs
(`main.tex:194`). -/
def finiteDFABandwidthClass (α : Type*) (k : ℕ) : Set (Language α) :=
  {L | L.Finite ∧ IsBandwidthDFALanguage k L}

@[simp]
theorem mem_dfaBandwidthClass_iff {α : Type*} {k : ℕ} {L : Language α} :
    L ∈ dfaBandwidthClass α k ↔ IsBandwidthDFALanguage k L := Iff.rfl

/-- Membership in $\mathcal{L}_{f, k}$. -/
theorem mem_finiteDFABandwidthClass_iff {α : Type*} {k : ℕ} {L : Language α} :
    L ∈ finiteDFABandwidthClass α k ↔ L.Finite ∧ IsBandwidthDFALanguage k L := Iff.rfl

theorem dfaBandwidthClass_mono (α : Type*) {k k' : ℕ} (hle : k ≤ k') :
    dfaBandwidthClass α k ⊆ dfaBandwidthClass α k' :=
  fun _ hL ↦ hL.mono hle

theorem finiteDFABandwidthClass_mono (α : Type*) {k k' : ℕ} (hle : k ≤ k') :
    finiteDFABandwidthClass α k ⊆ finiteDFABandwidthClass α k' :=
  fun _ ⟨hfin, hL⟩ ↦ ⟨hfin, hL.mono hle⟩

/-- Definition 3 (`main.tex:544-547`):
For a language $L$, $\mathrm{bw}_{\mathrm{DFA}}(L)$ is the minimum bandwidth $k \ge 1$ among
all partial DFAs recognizing $L$. -/
noncomputable def dfaBandwidth {α : Type*} (L : Language α) : ℕ :=
  sInf {k : ℕ | IsBandwidthDFALanguage k L}

/-- Upper bound criterion for `dfaBandwidth`. -/
theorem dfaBandwidth_le_of_isBandwidth {α : Type*} {k : ℕ} {L : Language α}
    (h : IsBandwidthDFALanguage k L) : dfaBandwidth L ≤ k :=
  Nat.sInf_le h

/-- Lower bound criterion for `dfaBandwidth`: if every $k$-BW-DFA recognizing $L$ has $m \le k$,
and at least one exists, then $m \le \mathrm{bw}_{\mathrm{DFA}}(L)$. -/
theorem le_dfaBandwidth {α : Type*} {m : ℕ} {L : Language α}
    (hex : ∃ k, IsBandwidthDFALanguage k L)
    (hlb : ∀ k, IsBandwidthDFALanguage k L → m ≤ k) :
    m ≤ dfaBandwidth L :=
  le_csInf hex hlb

/-- Attainment: whenever $L$ admits some $k$-BW-DFA, `dfaBandwidth L` itself is attained. -/
theorem isBandwidthDFALanguage_dfaBandwidth {α : Type*} {L : Language α}
    (hex : ∃ k, IsBandwidthDFALanguage k L) :
    IsBandwidthDFALanguage (dfaBandwidth L) L :=
  Nat.sInf_mem (s := {k : ℕ | IsBandwidthDFALanguage k L}) hex

/-- Whenever $L$ admits some $k$-BW-DFA, `0 < dfaBandwidth L`. -/
theorem dfaBandwidth_pos {α : Type*} {L : Language α}
    (hex : ∃ k, IsBandwidthDFALanguage k L) : 0 < dfaBandwidth L :=
  (isBandwidthDFALanguage_dfaBandwidth hex).pos

/-- The empty language $\emptyset$ is recognized by a 1-BW-DFA (`main.tex:499`). -/
theorem isBandwidthDFALanguage_one_zero (α : Type*) :
    IsBandwidthDFALanguage 1 (0 : Language α) := by
  let A : PartialDFA (Fin 1) α := ⟨fun _ _ ↦ none, 0, ∅⟩
  refine ⟨1, A, (A.hasBandwidth_iff 1).mpr ⟨Nat.zero_lt_one, 1, Equiv.refl _, ?_⟩, ?_⟩
  · intro _ _ _ h; cases h
  · ext w
    simp [A, PartialDFA.mem_accepts, Language.notMem_zero]

/-- The singleton empty-word language $\{\varepsilon\}$ is recognized by a 1-BW-DFA
(`main.tex:499`). -/
theorem isBandwidthDFALanguage_one_one (α : Type*) :
    IsBandwidthDFALanguage 1 (1 : Language α) := by
  let A : PartialDFA (Fin 1) α := ⟨fun _ _ ↦ none, 0, {0}⟩
  refine ⟨1, A, (A.hasBandwidth_iff 1).mpr ⟨Nat.zero_lt_one, 1, Equiv.refl _, ?_⟩, ?_⟩
  · intro _ _ _ h; cases h
  · ext w
    cases w with
    | nil => simp [A, PartialDFA.mem_accepts]
    | cons a w => simp [A, PartialDFA.mem_accepts, PartialDFA.eval]

/-- $\mathrm{bw}_{\mathrm{DFA}}(\emptyset) = 1$ (`main.tex:499`). -/
theorem dfaBandwidth_zero (α : Type*) : dfaBandwidth (0 : Language α) = 1 :=
  le_antisymm (dfaBandwidth_le_of_isBandwidth (isBandwidthDFALanguage_one_zero α))
    (dfaBandwidth_pos ⟨1, isBandwidthDFALanguage_one_zero α⟩)

/-- $\mathrm{bw}_{\mathrm{DFA}}(\{\varepsilon\}) = 1$ (`main.tex:499`). -/
theorem dfaBandwidth_one (α : Type*) : dfaBandwidth (1 : Language α) = 1 :=
  le_antisymm (dfaBandwidth_le_of_isBandwidth (isBandwidthDFALanguage_one_one α))
    (dfaBandwidth_pos ⟨1, isBandwidthDFALanguage_one_one α⟩)

end Papers.arxiv_2608_24246
