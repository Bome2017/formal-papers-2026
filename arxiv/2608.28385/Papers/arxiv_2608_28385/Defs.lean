module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, "Separating Words with
   Automata in the Half-adversarial Case", arXiv:2608.28385, https://arxiv.org/abs/2608.28385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.GetD
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions: Separating Words, DFAs, and Deterministic Finite Transducers

This module defines the core automata-theoretic objects from Section 2 and Section 4 of
Gabriel Bathie, *"Separating Words with Automata in the Half-adversarial Case"* (`arXiv:2608.28385`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2608_28385.Separates`: a Mathlib `DFA` separates two words `u` and `v`.
* `Papers.arxiv_2608_28385.sep`: the minimum number of states of a finite `DFA` separating `u`
  and `v` (`main.tex` L147–148).
* `Papers.arxiv_2608_28385.sepMax`: maximum separating DFA size over distinct words of length
  at most `n` (`main.tex` L149).
* `Papers.arxiv_2608_28385.DFT`: deterministic finite transducer with single-letter or empty
  outputs (`main.tex` Definition 2.2, L157–173), equipped with a `Cslib.Automata.Transducer`
  instance.
* `Papers.arxiv_2608_28385.DFT.composeDFA`: product DFA recognizing `{u | T.transduce u ∈ L(A)}`.
* `Papers.arxiv_2608_28385.IsSparse`: `t`-sparse binary words (`main.tex` Definition 4.1,
  L270–272).
* `Papers.arxiv_2608_28385.blockTransducer`: the `(2k - 1)`-state block-matching transducer
  `T_w` (`main.tex` L360–380).
* `Papers.arxiv_2608_28385.suffixMatchDFA`, `Papers.arxiv_2608_28385.factorMatchDFA`:
  `(k + 1)`-state suffix-matching and factor-matching DFAs (KMP construction).

## Main results

* `Papers.arxiv_2608_28385.DFT.lemma_compose_transducer`: transducer-automaton composition
  (`main.tex` Lemma 2.3).
* `Papers.arxiv_2608_28385.DFT.cor_compose`: separation transfer through transducers
  (`main.tex` Corollary 2.4).
* `Papers.arxiv_2608_28385.sep_le_comap`: alphabet-morphism monotonicity of `sep`
  (`main.tex` §2.2, L212–222).
-/

public section

namespace Papers.arxiv_2608_28385

section Separation

variable {α : Type*} {σ : Type*}

/-- A deterministic finite automaton `M` separates words `u` and `v` if it accepts exactly one of
them (`main.tex` L145–146). -/
def Separates (M : DFA α σ) (u v : List α) : Prop :=
  (u ∈ M.accepts) ↔ (v ∉ M.accepts)

theorem separates_iff (M : DFA α σ) (u v : List α) :
    Separates M u v ↔ (u ∈ M.accepts ↔ v ∉ M.accepts) :=
  Iff.rfl

theorem separates_iff_or (M : DFA α σ) (u v : List α) :
    Separates M u v ↔ (u ∈ M.accepts ∧ v ∉ M.accepts) ∨ (u ∉ M.accepts ∧ v ∈ M.accepts) := by
  rw [separates_iff]
  tauto

theorem Separates.symm {M : DFA α σ} {u v : List α} (h : Separates M u v) :
    Separates M v u := by
  rw [separates_iff_or] at h ⊢
  tauto

theorem Separates.ne {M : DFA α σ} {u v : List α} (h : Separates M u v) : u ≠ v := by
  intro heq
  subst heq
  rw [separates_iff_or] at h
  tauto

theorem separates_of_eval_ne {M : DFA α σ} {u v : List α} (h : M.eval u ≠ M.eval v) :
    Separates { step := M.step, start := M.start, accept := {M.eval u} } u v := by
  rw [separates_iff]
  simp only [DFA.mem_accepts, Set.mem_singleton_iff]
  exact ⟨fun _ hv => h hv.symm, fun _ => rfl⟩

/-- Reindexing states along an equivalence preserves separation. -/
theorem separates_reindex {σ' : Type*} (e : σ ≃ σ') {M : DFA α σ} {u v : List α} :
    Separates (M.reindex e) u v ↔ Separates M u v := by
  simp only [separates_iff, DFA.accepts_reindex]

/-- Pulling back a DFA along a letter morphism preserves separation. -/
theorem separates_comap {α' : Type*} (f : α' → α) {M : DFA α σ} {u v : List α'} :
    Separates (M.comap f) u v ↔ Separates M (u.map f) (v.map f) := by
  simp only [separates_iff, DFA.accepts_comap]
  rfl

/-- A finite-state DFA separating `u` and `v` with `s` states exists iff one exists on `Fin s`. -/
theorem exists_dfa_separates_iff_fin {u v : List α} {s : ℕ} :
    (∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), Fintype.card σ = s ∧ Separates M u v) ↔
      ∃ M : DFA α (Fin s), Separates M u v := by
  constructor
  · rintro ⟨σ, hfin, M, hcard, hsep⟩
    let e : σ ≃ Fin s := (Fintype.equivFin σ).trans (finCongr hcard)
    exact ⟨M.reindex e, (separates_reindex e).mpr hsep⟩
  · rintro ⟨M, hsep⟩
    exact ⟨Fin s, inferInstance, M, Fintype.card_fin s, hsep⟩

/-- Exact-word DFA accepting `{w}` using `w.length + 2` states (`Fin (w.length + 2)`). -/
def exactWordDFA [DecidableEq α] (w : List α) : DFA α (Fin (w.length + 2)) where
  step q x :=
    if hq : q.val < w.length then
      if w[q.val] = x then ⟨q.val + 1, by omega⟩ else ⟨w.length + 1, by omega⟩
    else
      ⟨w.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨w.length, by omega⟩}

private theorem exactWordDFA_evalFrom_sink [DecidableEq α] (w u : List α) :
    (exactWordDFA w).evalFrom ⟨w.length + 1, by omega⟩ u = ⟨w.length + 1, by omega⟩ := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    have hstep : (exactWordDFA w).step ⟨w.length + 1, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by
      simp [exactWordDFA]
    rw [hstep, ih]

private theorem exactWordDFA_evalFrom_prefix [DecidableEq α] (w u : List α) (i : ℕ)
    (hi : i ≤ w.length) :
    (exactWordDFA w).evalFrom ⟨i, by omega⟩ u = ⟨w.length, by omega⟩ ↔
      u = w.drop i := by
  induction u generalizing i with
  | nil =>
    simp only [DFA.evalFrom_nil, Fin.mk.injEq, List.nil_eq, List.drop_eq_nil_iff]
    omega
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    by_cases hlt : i < w.length
    · by_cases hmatch : w[i] = a
      · have hstep : (exactWordDFA w).step ⟨i, by omega⟩ a = ⟨i + 1, by omega⟩ := by
          simp [exactWordDFA, hlt, hmatch]
        rw [hstep, ih (i + 1) (by omega), List.drop_eq_getElem_cons hlt]
        simp [hmatch]
      · have hstep : (exactWordDFA w).step ⟨i, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by
          simp [exactWordDFA, hlt, hmatch]
        rw [hstep, exactWordDFA_evalFrom_sink, List.drop_eq_getElem_cons hlt]
        constructor
        · intro h
          have hv : w.length + 1 = w.length := congrArg Fin.val h
          omega
        · intro h
          exact absurd (List.cons.inj h).1.symm hmatch
    · have heq : i = w.length := by omega
      subst heq
      have hstep : (exactWordDFA w).step ⟨w.length, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by
        simp [exactWordDFA]
      rw [hstep, exactWordDFA_evalFrom_sink]
      simp [Fin.ext_iff]

theorem exactWordDFA_mem_accepts [DecidableEq α] (w u : List α) :
    u ∈ (exactWordDFA w).accepts ↔ u = w := by
  rw [DFA.mem_accepts, DFA.eval]
  change (exactWordDFA w).evalFrom ⟨0, by omega⟩ u = ⟨w.length, by omega⟩ ↔ u = w
  simpa using exactWordDFA_evalFrom_prefix w u 0 (Nat.zero_le _)

theorem exactWordDFA_separates [DecidableEq α] {u v : List α} (h : u ≠ v) :
    Separates (exactWordDFA u) u v := by
  rw [separates_iff, exactWordDFA_mem_accepts, exactWordDFA_mem_accepts]
  simp [h.symm]

/-- Minimum number of states of a DFA separating `u` and `v` (`main.tex` L147–148). -/
noncomputable def sep (u v : List α) : ℕ :=
  sInf {s : ℕ | ∃ M : DFA α (Fin s), Separates M u v}

theorem sep_le_of_separates [Fintype σ] {M : DFA α σ} {u v : List α} (h : Separates M u v) :
    sep u v ≤ Fintype.card σ := by
  apply Nat.sInf_le
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  exact ⟨M.reindex e, (separates_reindex e).mpr h⟩

theorem sep_le_of_eval_ne [Fintype σ] {M : DFA α σ} {u v : List α} (h : M.eval u ≠ M.eval v) :
    sep u v ≤ Fintype.card σ :=
  sep_le_of_separates (separates_of_eval_ne h)

theorem sep_comm (u v : List α) : sep u v = sep v u := by
  unfold sep
  congr 1
  ext s
  exact ⟨fun ⟨M, h⟩ => ⟨M, h.symm⟩, fun ⟨M, h⟩ => ⟨M, h.symm⟩⟩

theorem exists_dfa_card_eq_sep {u v : List α} (h : u ≠ v) :
    ∃ M : DFA α (Fin (sep u v)), Separates M u v := by
  classical
  have hne : {s : ℕ | ∃ M : DFA α (Fin s), Separates M u v}.Nonempty :=
    ⟨u.length + 2, exactWordDFA u, exactWordDFA_separates h⟩
  exact Nat.sInf_mem hne

theorem sep_le_length_add_two {u v : List α} (h : u ≠ v) :
    sep u v ≤ u.length + 2 := by
  classical
  simpa [Fintype.card_fin] using sep_le_of_separates (exactWordDFA_separates h)

theorem two_le_sep {u v : List α} (h : u ≠ v) : 2 ≤ sep u v := by
  obtain ⟨M, hsep⟩ := exists_dfa_card_eq_sep h
  by_contra hlt
  have hle : sep u v ≤ 1 := by omega
  have hsub : Subsingleton (Fin (sep u v)) := by
    refine ⟨fun a b => Fin.ext ?_⟩
    omega
  have heq : M.eval u = M.eval v := Subsingleton.elim _ _
  rw [separates_iff] at hsep
  simp only [DFA.mem_accepts, heq] at hsep
  exact hsep.mp (by tauto) (by tauto)

/-- Alphabet morphism monotonicity (`main.tex` §2.2, L212–222): `sep u v ≤ sep (u.map f) (v.map f)`
whenever `u.map f ≠ v.map f`. -/
theorem sep_le_comap {α' : Type*} (f : α' → α) {u v : List α'}
    (h : u.map f ≠ v.map f) : sep u v ≤ sep (u.map f) (v.map f) := by
  obtain ⟨M, hsep⟩ := exists_dfa_card_eq_sep h
  have hsep' : Separates (M.comap f) u v := (separates_comap f).mpr hsep
  simpa [Fintype.card_fin] using sep_le_of_separates hsep'

/-- Prefix-matching DFA accepting `{w | p <+: w}` using `p.length + 2` states.
In particular, if `u` and `v` differ at index `i < d`, then `p = u.take (i + 1)` has length
`i + 1 ≤ d`, giving at most `i + 3 ≤ d + 2` states (`main.tex` L98). -/
def prefixMatchDFA [DecidableEq α] (p : List α) : DFA α (Fin (p.length + 2)) where
  step q x :=
    if hq : q.val < p.length then
      if p[q.val] = x then ⟨q.val + 1, by omega⟩ else ⟨p.length + 1, by omega⟩
    else if q.val = p.length then
      ⟨p.length, by omega⟩
    else
      ⟨p.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨p.length, by omega⟩}

private theorem prefixMatchDFA_evalFrom_accept [DecidableEq α] (p u : List α) :
    (prefixMatchDFA p).evalFrom ⟨p.length, by omega⟩ u = ⟨p.length, by omega⟩ := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    have hs : (prefixMatchDFA p).step ⟨p.length, by omega⟩ a = ⟨p.length, by omega⟩ := by
      simp [prefixMatchDFA]
    rw [hs, ih]

private theorem prefixMatchDFA_evalFrom_reject [DecidableEq α] (p u : List α) :
    (prefixMatchDFA p).evalFrom ⟨p.length + 1, by omega⟩ u = ⟨p.length + 1, by omega⟩ := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    have hs : (prefixMatchDFA p).step ⟨p.length + 1, by omega⟩ a = ⟨p.length + 1, by omega⟩ := by
      simp [prefixMatchDFA]
    rw [hs, ih]

private theorem prefixMatchDFA_evalFrom_iff [DecidableEq α] (p u : List α) (i : ℕ)
    (hi : i ≤ p.length) :
    (prefixMatchDFA p).evalFrom ⟨i, by omega⟩ u = ⟨p.length, by omega⟩ ↔ p.drop i <+: u := by
  induction u generalizing i with
  | nil =>
    simp only [DFA.evalFrom_nil, Fin.mk.injEq, List.prefix_nil, List.drop_eq_nil_iff]
    omega
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    by_cases hlt : i < p.length
    · by_cases hmatch : p[i] = a
      · have hs : (prefixMatchDFA p).step ⟨i, by omega⟩ a = ⟨i + 1, by omega⟩ := by
          simp [prefixMatchDFA, hlt, hmatch]
        rw [hs, ih (i + 1) (by omega), List.drop_eq_getElem_cons hlt]
        simp [hmatch]
      · have hs : (prefixMatchDFA p).step ⟨i, by omega⟩ a = ⟨p.length + 1, by omega⟩ := by
          simp [prefixMatchDFA, hlt, hmatch]
        rw [hs, prefixMatchDFA_evalFrom_reject, List.drop_eq_getElem_cons hlt]
        constructor
        · intro h
          have hv : p.length + 1 = p.length := congrArg Fin.val h
          omega
        · rintro ⟨t, ht⟩
          exact absurd (List.cons.inj ht).1 hmatch
    · have heq : i = p.length := by omega
      subst heq
      have hs : (prefixMatchDFA p).step ⟨p.length, by omega⟩ a = ⟨p.length, by omega⟩ := by
        simp [prefixMatchDFA]
      rw [hs, prefixMatchDFA_evalFrom_accept]
      simp

theorem prefixMatchDFA_mem_accepts [DecidableEq α] (p u : List α) :
    u ∈ (prefixMatchDFA p).accepts ↔ p <+: u := by
  rw [DFA.mem_accepts, DFA.eval]
  change (prefixMatchDFA p).evalFrom ⟨0, by omega⟩ u = ⟨p.length, by omega⟩ ↔ p <+: u
  simpa using prefixMatchDFA_evalFrom_iff p u 0 (Nat.zero_le _)

theorem sep_le_of_prefix_ne {u v : List α} {d : ℕ}
    (hu : d ≤ u.length) (hne : u.take d ≠ v.take d) :
    sep u v ≤ d + 2 := by
  classical
  let p := u.take d
  have hp_len : p.length = d := List.length_take_of_le hu
  have hsep : Separates (prefixMatchDFA p) u v := by
    rw [separates_iff, prefixMatchDFA_mem_accepts, prefixMatchDFA_mem_accepts]
    constructor
    · intro _ hv
      obtain ⟨t, ht⟩ := hv
      apply hne
      have : v.take d = p := by
        rw [← ht, List.take_left' hp_len]
      exact this.symm
    · intro _
      exact List.take_prefix d u
  have hle := sep_le_of_separates hsep
  simpa [Fintype.card_fin, hp_len] using hle

/-- If `u` and `v` differ at position `i`, they can be separated by a DFA with `i + 3` states. -/
theorem sep_le_of_getElem_ne {u v : List α} {i : ℕ}
    (hiu : i < u.length) (hiv : i < v.length) (hne : u[i] ≠ v[i]) :
    sep u v ≤ i + 3 := by
  apply sep_le_of_prefix_ne (d := i + 1) (by omega)
  intro heq
  have h1 : (u.take (i + 1))[i]'(by simp; omega) = u[i] := List.getElem_take
  have h2 : (v.take (i + 1))[i]'(by simp; omega) = v[i] := List.getElem_take
  have h3 : (u.take (i + 1))[i]'(by simp; omega) = (v.take (i + 1))[i]'(by simp; omega) := by
    simp [heq]
  exact hne (h1.symm.trans (h3.trans h2))

/-- Maximum separating DFA size over distinct words of length at most `n` (`main.tex` L149). -/
noncomputable def sepMax (α : Type*) (n : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ u v : List α, u.length ≤ n ∧ v.length ≤ n ∧ u ≠ v ∧ s = sep u v}

theorem sep_le_sepMax {u v : List α} {n : ℕ}
    (hu : u.length ≤ n) (hv : v.length ≤ n) (hne : u ≠ v) :
    sep u v ≤ sepMax α n := by
  apply le_csSup
  · refine ⟨n + 2, ?_⟩
    rintro s ⟨u', v', hu', _, hne', rfl⟩
    exact le_trans (sep_le_length_add_two hne') (by omega)
  · exact ⟨u, v, hu, hv, hne, rfl⟩

end Separation

section Transducers

/-- Deterministic finite transducer with output in `Option β` (`β ∪ {ε}`) (`main.tex`
Definition 2.2, L157–173). -/
@[ext]
structure DFT (α β σ : Type*) where
  /-- State transition function `δ : Q × Σ₁ → Q`. -/
  step : σ → α → σ
  /-- Output function `μ : Q × Σ₁ → Σ₂ ∪ {ε}`. -/
  output : σ → α → Option β
  /-- Initial state `q₀ ∈ Q`. -/
  start : σ

namespace DFT

variable {α β σ : Type*}

/-- Extended state transition function `δ* : Q × Σ₁* → Q`. -/
def evalFrom (T : DFT α β σ) (q : σ) : List α → σ
  | [] => q
  | a :: w => T.evalFrom (T.step q a) w

/-- Extended output function `μ* : Q × Σ₁* → Σ₂*` (`main.tex` L164–170). -/
def transduceFrom (T : DFT α β σ) (q : σ) : List α → List β
  | [] => []
  | a :: w => (T.output q a).toList ++ T.transduceFrom (T.step q a) w

/-- The transduction `T(u) = μ*(q₀, u)` (`main.tex` L171–172). -/
def transduce (T : DFT α β σ) (u : List α) : List β :=
  T.transduceFrom T.start u

theorem transduce_eq_transduceFrom (T : DFT α β σ) (u : List α) :
    T.transduce u = T.transduceFrom T.start u := by
  rfl

@[simp] theorem evalFrom_nil (T : DFT α β σ) (q : σ) : T.evalFrom q [] = q := by
  rfl

@[simp] theorem evalFrom_cons (T : DFT α β σ) (q : σ) (a : α) (w : List α) :
    T.evalFrom q (a :: w) = T.evalFrom (T.step q a) w := by
  rfl

theorem evalFrom_append (T : DFT α β σ) (q : σ) (u v : List α) :
    T.evalFrom q (u ++ v) = T.evalFrom (T.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a rest ih => exact ih (T.step q a)

@[simp] theorem transduceFrom_nil (T : DFT α β σ) (q : σ) : T.transduceFrom q [] = [] := by
  rfl

@[simp] theorem transduceFrom_cons (T : DFT α β σ) (q : σ) (a : α) (w : List α) :
    T.transduceFrom q (a :: w) = (T.output q a).toList ++ T.transduceFrom (T.step q a) w := by
  rfl

theorem transduceFrom_append (T : DFT α β σ) (q : σ) (u v : List α) :
    T.transduceFrom q (u ++ v) = T.transduceFrom q u ++ T.transduceFrom (T.evalFrom q u) v := by
  induction u generalizing q with
  | nil => simp
  | cons a rest ih =>
    simp only [List.cons_append, transduceFrom_cons, evalFrom_cons, ih, List.append_assoc]

theorem transduceFrom_length_le (T : DFT α β σ) (q : σ) (u : List α) :
    (T.transduceFrom q u).length ≤ u.length := by
  induction u generalizing q with
  | nil => simp
  | cons a rest ih =>
    simp only [transduceFrom_cons, List.length_append, List.length_cons]
    have hopt : (T.output q a).toList.length ≤ 1 := by
      cases T.output q a <;> simp
    have := ih (T.step q a)
    omega

theorem transduce_length_le (T : DFT α β σ) (u : List α) :
    (T.transduce u).length ≤ u.length :=
  T.transduceFrom_length_le T.start u

instance instCslibTransducer.{u, v} {α β : Type v} {σ : Type u} :
    Cslib.Automata.Transducer (DFT α β σ) α β where
  Translates T u v := T.transduce u = v

/-- Product automaton `A_T` composing a transducer `T` with a DFA `A` (`main.tex` L184–189). -/
def composeDFA {σA : Type*} (T : DFT α β σ) (A : DFA β σA) : DFA α (σ × σA) where
  step q x :=
    (T.step q.1 x, match T.output q.1 x with | none => q.2 | some b => A.step q.2 b)
  start := (T.start, A.start)
  accept := Set.univ ×ˢ A.accept

theorem composeDFA_evalFrom {σA : Type*} (T : DFT α β σ) (A : DFA β σA)
    (qt : σ) (qa : σA) (w : List α) :
    (T.composeDFA A).evalFrom (qt, qa) w =
      (T.evalFrom qt w, A.evalFrom qa (T.transduceFrom qt w)) := by
  induction w generalizing qt qa with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons, evalFrom_cons, transduceFrom_cons]
    cases h : T.output qt a with
    | none =>
      simpa [composeDFA, h] using ih (T.step qt a) qa
    | some b =>
      simpa [composeDFA, h, DFA.evalFrom_cons] using ih (T.step qt a) (A.step qa b)

theorem composeDFA_mem_accepts {σA : Type*} (T : DFT α β σ) (A : DFA β σA) (u : List α) :
    u ∈ (T.composeDFA A).accepts ↔ T.transduce u ∈ A.accepts := by
  rw [DFA.mem_accepts, DFA.eval, DFA.mem_accepts, DFA.eval]
  change (T.composeDFA A).evalFrom (T.start, A.start) u ∈ Set.univ ×ˢ A.accept ↔ _
  rw [composeDFA_evalFrom]
  simp [transduce]

/-- **Lemma 2.3** (`main.tex` `\label{lemma:compose-transducer}`, L177–180): composing a `t`-state
transducer `T` and an `s`-state DFA `A` produces an `(s * t)`-state DFA recognizing
`{u | T(u) ∈ L(A)}`. -/
theorem lemma_compose_transducer {σA : Type*} [Fintype σ] [Fintype σA]
    (T : DFT α β σ) (A : DFA β σA) :
    Fintype.card (σ × σA) = Fintype.card σA * Fintype.card σ ∧
      (T.composeDFA A).accepts = {u | T.transduce u ∈ A.accepts} := by
  refine ⟨by rw [Fintype.card_prod, Nat.mul_comm], ?_⟩
  ext u
  exact composeDFA_mem_accepts T A u

/-- **Corollary 2.4** (`main.tex` `\label{cor:compose}`, L195–198): if `T` is a `t`-state
transducer and `T(u), T(v)` are separated by an `s`-state DFA, then `u, v` are separated by an
`(s * t)`-state DFA. -/
theorem cor_compose {σA : Type*} [Fintype σ] [Fintype σA]
    (T : DFT α β σ) (A : DFA β σA) {u v : List α}
    (hsep : Separates A (T.transduce u) (T.transduce v)) :
    Fintype.card (σ × σA) = Fintype.card σA * Fintype.card σ ∧
      Separates (T.composeDFA A) u v := by
  refine ⟨by rw [Fintype.card_prod, Nat.mul_comm], ?_⟩
  rw [separates_iff, composeDFA_mem_accepts, composeDFA_mem_accepts]
  exact hsep

/-- Separation bound form of Corollary 2.4: `sep u v ≤ sep (T.transduce u) (T.transduce v) * |Q_T|`.
-/
theorem sep_le_transduce_mul [Fintype σ] (T : DFT α β σ) {u v : List α}
    (hne : T.transduce u ≠ T.transduce v) :
    sep u v ≤ sep (T.transduce u) (T.transduce v) * Fintype.card σ := by
  obtain ⟨A, hsep⟩ := exists_dfa_card_eq_sep hne
  have hcomp := (cor_compose T A hsep).2
  have hle := sep_le_of_separates hcomp
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hle

end DFT

end Transducers

section SparseAndBlocks

/-- **Definition 4.1** (`main.tex` L270–272): a binary word over `{a, b}` (`true = a`, `false = b`)
is `t`-sparse if it contains at most `t` occurrences of `a` (`true`). -/
def IsSparse (t : ℕ) (u : List Bool) : Prop :=
  u.count true ≤ t

theorem isSparse_iff (t : ℕ) (u : List Bool) : IsSparse t u ↔ u.count true ≤ t :=
  Iff.rfl

theorem IsSparse.mono {t₁ t₂ : ℕ} {u : List Bool} (h : IsSparse t₁ u) (hle : t₁ ≤ t₂) :
    IsSparse t₂ u :=
  le_trans h hle

/-- Reachable state space of the block transducer `T_w` (`main.tex` L362, L380):
`{0, ..., k - 1} × {⊤, ⊥}` excluding the unreachable state `(0, ⊥)`, which has `2k - 1` states. -/
abbrev BlockState (k : ℕ) := {s : Fin k × Bool // ¬(s.1.val = 0 ∧ s.2 = false)}

theorem card_blockState {k : ℕ} (hk : 0 < k) : Fintype.card (BlockState k) = 2 * k - 1 := by
  have hcard : Fintype.card {s : Fin k × Bool // s.1.val = 0 ∧ s.2 = false} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(⟨0, hk⟩, false), rfl, rfl⟩, fun ⟨⟨i, b⟩, hi, hb⟩ => ?_⟩
    apply Subtype.ext
    exact Prod.ext (Fin.ext hi) hb
  have hsum : Fintype.card (BlockState k) =
      Fintype.card (Fin k × Bool) - Fintype.card {s : Fin k × Bool // s.1.val = 0 ∧ s.2 = false} :=
    Fintype.card_subtype_compl (fun s : Fin k × Bool => s.1.val = 0 ∧ s.2 = false)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard] at hsum
  omega

/-- The `(2k - 1)`-state block-matching transducer `T_w` (`main.tex` L360–380).
Given `w` of length `k > 0`, `blockTransducer w hw` divides its input into complete blocks of
length `k` and outputs `true` (`a`) if the block equals `w`, and `false` (`b`) otherwise. -/
def blockTransducer (w : List Bool) (hw : 0 < w.length) :
    DFT Bool Bool (BlockState w.length) where
  step q x :=
    if hlt : q.1.1.val + 1 < w.length then
      let nextBool := q.1.2 && decide (x = w[q.1.1.val])
      ⟨(⟨q.1.1.val + 1, hlt⟩, nextBool), by simp⟩
    else
      ⟨(⟨0, hw⟩, true), by simp⟩
  output q x :=
    if q.1.1.val + 1 < w.length then
      none
    else
      some (q.1.2 && decide (x = w[q.1.1.val]))
  start := ⟨(⟨0, hw⟩, true), by simp⟩

/-- Exact evaluation of `blockTransducer w hw` on a single full block `b` of length `w.length`. -/
private theorem blockTransducer_eval_block_aux (w : List Bool) (hw : 0 < w.length) :
    ∀ (i : ℕ) (hi : i < w.length) (b : List Bool), b.length + i = w.length →
      ∀ (ok : Bool) (hok : ¬(i = 0 ∧ ok = false)),
      (blockTransducer w hw).evalFrom ⟨(⟨i, hi⟩, ok), hok⟩ b =
        ⟨(⟨0, hw⟩, true), by simp⟩ ∧
      (blockTransducer w hw).transduceFrom ⟨(⟨i, hi⟩, ok), hok⟩ b =
        [ok && decide (b = w.drop i)] := by
  intro i hi b hb ok hok
  induction b generalizing i ok with
  | nil =>
    simp only [List.length_nil, zero_add] at hb
    omega
  | cons x rest ih =>
    simp only [List.length_cons] at hb
    rw [DFT.evalFrom_cons, DFT.transduceFrom_cons]
    by_cases hlt : i + 1 < w.length
    · have hstep : (blockTransducer w hw).step ⟨(⟨i, hi⟩, ok), hok⟩ x =
          ⟨(⟨i + 1, hlt⟩, ok && decide (x = w[i])), by simp⟩ := by
        simp [blockTransducer, hlt]
      have hout : (blockTransducer w hw).output ⟨(⟨i, hi⟩, ok), hok⟩ x = none := by
        simp [blockTransducer, hlt]
      rw [hstep, hout]
      obtain ⟨heval, htrans⟩ := ih (i + 1) hlt (by omega) (ok && decide (x = w[i])) (by simp)
      refine ⟨heval, ?_⟩
      simp only [Option.toList_none, List.nil_append, htrans]
      congr 1
      cases ok
      · rfl
      · by_cases hx : x = w[i]
        · subst hx
          simp only [Bool.true_and, decide_true, decide_eq_decide]
          rw [List.drop_eq_getElem_cons hi, List.cons.injEq]
          exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
        · simp only [Bool.true_and, decide_eq_false_iff_not.mpr hx, Bool.false_and,
            Bool.false_eq, decide_eq_false_iff_not]
          rw [List.drop_eq_getElem_cons hi, List.cons.injEq]
          exact fun h => hx h.1
    · have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrest_nil
      have hstep : (blockTransducer w hw).step ⟨(⟨i, hi⟩, ok), hok⟩ x =
          ⟨(⟨0, hw⟩, true), by simp⟩ := by
        simp [blockTransducer, hlt]
      have hout : (blockTransducer w hw).output ⟨(⟨i, hi⟩, ok), hok⟩ x =
          some (ok && decide (x = w[i])) := by
        simp [blockTransducer, hlt]
      rw [hstep, hout]
      refine ⟨rfl, ?_⟩
      simp only [Option.toList_some, DFT.transduceFrom_nil, List.append_nil]
      rw [List.drop_eq_getElem_cons hi]
      have hdrop : w.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      congr 1
      cases ok <;> by_cases hx : x = w[i] <;> simp [hx]

theorem blockTransducer_eval_block (w : List Bool) (hw : 0 < w.length)
    (b : List Bool) (hb : b.length = w.length) :
    (blockTransducer w hw).evalFrom (blockTransducer w hw).start b =
      (blockTransducer w hw).start ∧
    (blockTransducer w hw).transduceFrom (blockTransducer w hw).start b =
      [decide (b = w)] := by
  have h := blockTransducer_eval_block_aux w hw 0 hw b (by omega) true (by simp)
  simpa [blockTransducer] using h

/-- On a trailing incomplete block of length `< w.length`, `blockTransducer w hw` outputs `[]`. -/
theorem blockTransducer_transduce_short (w : List Bool) (hw : 0 < w.length) :
    ∀ (i : ℕ) (hi : i < w.length) (r : List Bool), r.length + i < w.length →
      ∀ (ok : Bool) (hok : ¬(i = 0 ∧ ok = false)),
        (blockTransducer w hw).transduceFrom ⟨(⟨i, hi⟩, ok), hok⟩ r = [] := by
  intro i hi r
  induction r generalizing i with
  | nil => intro _ _ _; rfl
  | cons x rest ih =>
    intro hr ok hok
    simp only [List.length_cons] at hr
    have hlt : i + 1 < w.length := by omega
    rw [DFT.transduceFrom_cons]
    have hstep : (blockTransducer w hw).step ⟨(⟨i, hi⟩, ok), hok⟩ x =
        ⟨(⟨i + 1, hlt⟩, ok && decide (x = w[i])), by simp⟩ := by
      simp [blockTransducer, hlt]
    have hout : (blockTransducer w hw).output ⟨(⟨i, hi⟩, ok), hok⟩ x = none := by
      simp [blockTransducer, hlt]
    rw [hstep, hout]
    simpa using ih (i + 1) hlt (by omega) (ok && decide (x = w[i])) (by simp)

/-- Split `u` into its `⌊|u| / k⌋` complete blocks of length `k`. -/
def splitBlocks (k : ℕ) (u : List Bool) : List (List Bool) :=
  List.ofFn fun j : Fin (u.length / k) => (u.drop (j.val * k)).take k

theorem splitBlocks_length (k : ℕ) (u : List Bool) :
    (splitBlocks k u).length = u.length / k := by
  simp [splitBlocks]

theorem splitBlocks_getElem (k : ℕ) (u : List Bool) {j : ℕ} (hj : j < u.length / k) :
    (splitBlocks k u)[j]'(by rw [splitBlocks_length]; exact hj) = (u.drop (j * k)).take k := by
  simp [splitBlocks]

theorem splitBlocks_elem_length {k : ℕ} (hk : 0 < k) (u : List Bool) {j : ℕ}
    (hj : j < u.length / k) :
    ((u.drop (j * k)).take k).length = k := by
  rw [List.length_take, List.length_drop]
  have hmul : (j + 1) * k ≤ u.length := by
    calc (j + 1) * k ≤ (u.length / k) * k := Nat.mul_le_mul_right k hj
      _ ≤ u.length := Nat.div_mul_le_self u.length k
  have : j * k + k ≤ u.length := by nlinarith
  omega

/-- Exact block-wise specification of `(blockTransducer w hw).transduce u`. -/
theorem blockTransducer_transduce_eq (w : List Bool) (hw : 0 < w.length) (u : List Bool) :
    (blockTransducer w hw).transduce u =
      (splitBlocks w.length u).map (fun b => decide (b = w)) := by
  let k := w.length
  have hrec : ∀ (m : ℕ) (v : List Bool), v.length / k = m →
      (blockTransducer w hw).transduce v =
        (splitBlocks k v).map (fun b => decide (b = w)) := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have hlt : v.length < k := by
        by_contra hge
        have hpos : 1 ≤ v.length / k := Nat.div_pos (by omega) hw
        omega
      have htr := blockTransducer_transduce_short w hw 0 hw v (by omega) true (by simp)
      simp only [DFT.transduce, blockTransducer] at htr ⊢
      rw [htr]
      simp [splitBlocks, hv]
    | succ m ih =>
      intro v hv
      have hge : k ≤ v.length := by
        have hmul : (m + 1) * k ≤ v.length := by
          rw [← hv]
          exact Nat.div_mul_le_self v.length k
        nlinarith
      have hv_split : v = v.take k ++ v.drop k := (List.take_append_drop k v).symm
      have htake_len : (v.take k).length = k := List.length_take_of_le hge
      have hdrop_div : (v.drop k).length / k = m := by
        rw [List.length_drop]
        have hsub : v.length - k + k = v.length := Nat.sub_add_cancel hge
        have hdiv : (v.length - k + k) / k = (v.length - k) / k + 1 := Nat.add_div_right _ hw
        rw [hsub, hv] at hdiv
        omega
      rw [DFT.transduce]
      conv_lhs => rw [hv_split]
      rw [DFT.transduceFrom_append]
      obtain ⟨heval, htrans⟩ := blockTransducer_eval_block w hw (v.take k) htake_len
      rw [htrans, heval]
      have hih := ih (v.drop k) hdrop_div
      rw [DFT.transduce] at hih
      rw [hih]
      apply List.ext_getElem
      · rw [List.length_append, List.length_singleton, List.length_map, List.length_map,
          splitBlocks_length, splitBlocks_length, hdrop_div, hv]
        omega
      · intro j hj1 hj2
        cases j with
        | zero =>
          simp [splitBlocks]
        | succ j' =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
            List.getElem_map, splitBlocks, List.getElem_ofFn, List.drop_drop]
          congr 2
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm k (j' * k)]
  exact hrec (u.length / k) u rfl

end SparseAndBlocks

section KMP

variable {α : Type*}

/-- Length of the longest prefix of `w` that is a suffix of `u`. -/
def longestPrefixSuffixLen [DecidableEq α] (w u : List α) : ℕ :=
  ((List.range (min w.length u.length + 1)).filter
    fun k => w.take k = u.drop (u.length - k)).getLast
      (by
        apply List.ne_nil_of_mem (a := 0)
        simp)

private theorem longestPrefixSuffixLen_mem [DecidableEq α] (w u : List α) :
    longestPrefixSuffixLen w u ∈
      (List.range (min w.length u.length + 1)).filter
        fun k => w.take k = u.drop (u.length - k) :=
  List.getLast_mem _

theorem longestPrefixSuffixLen_le [DecidableEq α] (w u : List α) :
    longestPrefixSuffixLen w u ≤ w.length := by
  have hm := longestPrefixSuffixLen_mem w u
  simp only [List.mem_filter, List.mem_range] at hm
  omega

theorem longestPrefixSuffixLen_le_word [DecidableEq α] (w u : List α) :
    longestPrefixSuffixLen w u ≤ u.length := by
  have hm := longestPrefixSuffixLen_mem w u
  simp only [List.mem_filter, List.mem_range] at hm
  omega

theorem longestPrefixSuffixLen_eq_take [DecidableEq α] (w u : List α) :
    w.take (longestPrefixSuffixLen w u) = u.drop (u.length - longestPrefixSuffixLen w u) := by
  have hm := longestPrefixSuffixLen_mem w u
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  exact hm.2

theorem le_longestPrefixSuffixLen [DecidableEq α] {w u : List α} {k : ℕ}
    (hkw : k ≤ w.length) (hku : k ≤ u.length) (heq : w.take k = u.drop (u.length - k)) :
    k ≤ longestPrefixSuffixLen w u := by
  let L := (List.range (min w.length u.length + 1)).filter
    fun m => w.take m = u.drop (u.length - m)
  have hmem : k ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, heq⟩
  have hsort : L.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have hlast : ∀ x ∈ L, x ≤ longestPrefixSuffixLen w u := by
    intro x hx
    change x ≤ L.getLast _
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    rw [List.getLast_eq_getElem]
    by_cases he : idx = L.length - 1
    · simp [he]
    · exact le_of_lt (List.pairwise_iff_getElem.mp hsort idx (L.length - 1) hidx (by omega)
        (by omega))
  exact hlast k hmem

/-- Step function of the `(w.length + 1)`-state KMP / suffix-prefix automaton for `w`. -/
def kmpStep [DecidableEq α] (w : List α) (q : Fin (w.length + 1)) (x : α) : Fin (w.length + 1) :=
  ⟨longestPrefixSuffixLen w (w.take q.val ++ [x]),
    Nat.lt_succ_of_le (longestPrefixSuffixLen_le w _)⟩

private theorem kmpStep_spec [DecidableEq α] (w u : List α) (x : α) :
    longestPrefixSuffixLen w (w.take (longestPrefixSuffixLen w u) ++ [x]) =
      longestPrefixSuffixLen w (u ++ [x]) := by
  set k := longestPrefixSuffixLen w u
  set v := w.take k ++ [x]
  have hk_w : k ≤ w.length := longestPrefixSuffixLen_le w u
  have hk_u : k ≤ u.length := longestPrefixSuffixLen_le_word w u
  have hk_eq : w.take k = u.drop (u.length - k) := longestPrefixSuffixLen_eq_take w u
  have hv_len : v.length = k + 1 := by simp [v, List.length_take_of_le hk_w]
  apply le_antisymm
  · set m := longestPrefixSuffixLen w v
    have hm_w : m ≤ w.length := longestPrefixSuffixLen_le w v
    have hm_v : m ≤ k + 1 := by simpa [hv_len] using longestPrefixSuffixLen_le_word w v
    have hm_eq : w.take m = v.drop (v.length - m) := longestPrefixSuffixLen_eq_take w v
    by_cases hm0 : m = 0
    · rw [hm0]
      exact Nat.zero_le _
    · apply le_longestPrefixSuffixLen hm_w (by simp; omega)
      rw [hm_eq, hv_len]
      have hv_eq : v = u.drop (u.length - k) ++ [x] := by simp [v, hk_eq]
      rw [hv_eq, List.length_append, List.length_singleton]
      rw [List.drop_append_of_le_length (by rw [List.length_drop]; omega)]
      rw [List.drop_drop, List.drop_append_of_le_length (by omega)]
      congr 2
      omega
  · set m := longestPrefixSuffixLen w (u ++ [x])
    have hm_w : m ≤ w.length := longestPrefixSuffixLen_le w (u ++ [x])
    have hm_ux : m ≤ u.length + 1 := by simpa using longestPrefixSuffixLen_le_word w (u ++ [x])
    have hm_eq : w.take m = (u ++ [x]).drop (u.length + 1 - m) := by
      simpa using longestPrefixSuffixLen_eq_take w (u ++ [x])
    by_cases hm0 : m = 0
    · rw [hm0]
      exact Nat.zero_le _
    · have hm_pred_le : m - 1 ≤ k := by
        apply le_longestPrefixSuffixLen (by omega) (by omega)
        have hdrop1 : (u ++ [x]).drop (u.length + 1 - m) =
            u.drop (u.length - (m - 1)) ++ [x] := by
          rw [List.drop_append_of_le_length (by omega)]
          congr 2
          omega
        rw [hdrop1] at hm_eq
        have htake1 : w.take ((m - 1) + 1) = w.take (m - 1) ++ [w[m - 1]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [show (m - 1) + 1 = m by omega] at htake1
        rw [htake1] at hm_eq
        exact List.append_inj_left' hm_eq rfl
      apply le_longestPrefixSuffixLen hm_w (by omega)
      rw [hm_eq, hv_len]
      have hv_eq : v = u.drop (u.length - k) ++ [x] := by simp [v, hk_eq]
      rw [hv_eq]
      have hdrop2 : (u ++ [x]).drop (u.length + 1 - m) =
          u.drop (u.length - (m - 1)) ++ [x] := by
        rw [List.drop_append_of_le_length (by omega)]
        congr 2
        omega
      rw [hdrop2, List.drop_append_of_le_length (by rw [List.length_drop]; omega), List.drop_drop]
      congr 2
      omega

/-- The `(w.length + 1)`-state KMP suffix-matching DFA accepting `{u | w <:+ u}`. -/
def suffixMatchDFA [DecidableEq α] (w : List α) : DFA α (Fin (w.length + 1)) where
  step := kmpStep w
  start := ⟨0, Nat.zero_lt_succ _⟩
  accept := {⟨w.length, Nat.lt_succ_self _⟩}

theorem suffixMatchDFA_eval [DecidableEq α] (w u : List α) :
    (suffixMatchDFA w).eval u =
      ⟨longestPrefixSuffixLen w u, Nat.lt_succ_of_le (longestPrefixSuffixLen_le w u)⟩ := by
  induction u using List.reverseRecOn with
  | nil =>
    apply Fin.ext
    have hle : longestPrefixSuffixLen w [] ≤ 0 := longestPrefixSuffixLen_le_word w []
    simp only [DFA.eval_nil, suffixMatchDFA]
    omega
  | append_singleton xs x ih =>
    rw [DFA.eval_append_singleton, ih]
    apply Fin.ext
    exact kmpStep_spec w xs x

theorem suffixMatchDFA_mem_accepts [DecidableEq α] (w u : List α) :
    u ∈ (suffixMatchDFA w).accepts ↔ w <:+ u := by
  rw [DFA.mem_accepts, suffixMatchDFA_eval]
  change (⟨longestPrefixSuffixLen w u, _⟩ : Fin (w.length + 1)) =
    ⟨w.length, Nat.lt_succ_self _⟩ ↔ w <:+ u
  rw [Fin.mk.injEq]
  constructor
  · intro heq
    have htake := longestPrefixSuffixLen_eq_take w u
    rw [heq, List.take_length] at htake
    rw [htake]
    exact List.drop_suffix _ u
  · intro hsuf
    obtain ⟨t, ht⟩ := hsuf
    have hlen : w.length ≤ u.length := by rw [← ht]; simp
    have hdrop : u.drop (u.length - w.length) = w := by
      rw [← ht, List.length_append, Nat.add_sub_cancel, List.drop_left]
    apply le_antisymm (longestPrefixSuffixLen_le w u)
    exact le_longestPrefixSuffixLen le_rfl hlen (by rw [List.take_length, hdrop])

/-- If `u` and `v` differ in their last `d` positions (with `d ≤ u.length`), then they can be
separated by a DFA with `d + 1` states (`suffixMatchDFA`). -/
theorem sep_le_of_suffix_ne {u v : List α} {d : ℕ}
    (hu : d ≤ u.length) (hne : u.drop (u.length - d) ≠ v.drop (v.length - d)) :
    sep u v ≤ d + 1 := by
  classical
  let w := u.drop (u.length - d)
  have hw_len : w.length = d := by simp [w]; omega
  have hsep : Separates (suffixMatchDFA w) u v := by
    rw [separates_iff, suffixMatchDFA_mem_accepts, suffixMatchDFA_mem_accepts]
    constructor
    · intro _ hv
      obtain ⟨t, ht⟩ := hv
      apply hne
      have : v.drop (v.length - d) = w := by
        rw [← ht, List.length_append, hw_len, Nat.add_sub_cancel, List.drop_left]
      exact this.symm
    · intro _
      exact List.drop_suffix _ u
  have hle := sep_le_of_separates hsep
  simpa [Fintype.card_fin, hw_len] using hle

/-- The `(w.length + 1)`-state KMP factor-matching DFA accepting `{u | w <:+: u}` (using state
`w.length` as an absorbing accepting state). -/
def factorMatchDFA [DecidableEq α] (w : List α) : DFA α (Fin (w.length + 1)) where
  step q x :=
    if q.val = w.length then q else kmpStep w q x
  start := ⟨0, Nat.zero_lt_succ _⟩
  accept := {⟨w.length, Nat.lt_succ_self _⟩}

private theorem factorMatchDFA_evalFrom_accept [DecidableEq α] (w u : List α) :
    (factorMatchDFA w).evalFrom ⟨w.length, Nat.lt_succ_self _⟩ u =
      ⟨w.length, Nat.lt_succ_self _⟩ := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    have hs : (factorMatchDFA w).step ⟨w.length, Nat.lt_succ_self _⟩ a =
        ⟨w.length, Nat.lt_succ_self _⟩ := by
      simp [factorMatchDFA]
    rw [hs, ih]

theorem factorMatchDFA_eval_eq_of_not_infix [DecidableEq α] (w u : List α) (h : ¬ w <:+: u) :
    (factorMatchDFA w).eval u = (suffixMatchDFA w).eval u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hxs : ¬ w <:+: xs := fun hx => h (hx.trans (List.prefix_append xs [x]).isInfix)
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih hxs]
    have hne : ((suffixMatchDFA w).eval xs).val ≠ w.length := by
      intro heq
      have hmem : xs ∈ (suffixMatchDFA w).accepts := by
        rw [DFA.mem_accepts]
        exact Fin.ext heq
      rw [suffixMatchDFA_mem_accepts] at hmem
      exact hxs hmem.isInfix
    change (if ((suffixMatchDFA w).eval xs).val = w.length then
        (suffixMatchDFA w).eval xs else kmpStep w ((suffixMatchDFA w).eval xs) x) =
      kmpStep w ((suffixMatchDFA w).eval xs) x
    simp [hne]

theorem factorMatchDFA_mem_accepts [DecidableEq α] (w u : List α) :
    u ∈ (factorMatchDFA w).accepts ↔ w <:+: u := by
  rw [DFA.mem_accepts]
  change (factorMatchDFA w).eval u = ⟨w.length, Nat.lt_succ_self _⟩ ↔ w <:+: u
  constructor
  · intro heval
    by_contra hnot
    have heq := factorMatchDFA_eval_eq_of_not_infix w u hnot
    rw [heval] at heq
    have hsuf : u ∈ (suffixMatchDFA w).accepts := by
      rw [DFA.mem_accepts]
      exact heq.symm
    rw [suffixMatchDFA_mem_accepts] at hsuf
    exact hnot hsuf.isInfix
  · intro hinf
    obtain ⟨s, t, hst⟩ := hinf
    rw [← hst]
    change (factorMatchDFA w).evalFrom (factorMatchDFA w).start ((s ++ w) ++ t) = _
    rw [DFA.evalFrom_of_append]
    by_cases hsw : (factorMatchDFA w).eval (s ++ w) = ⟨w.length, Nat.lt_succ_self _⟩
    · rw [DFA.eval] at hsw
      rw [hsw, factorMatchDFA_evalFrom_accept]
    · exfalso
      have hsuf : w <:+ s ++ w := List.suffix_append s w
      have hne_pref : ∀ p : List α, p <+: s ++ w →
          (factorMatchDFA w).eval p ≠ ⟨w.length, Nat.lt_succ_self _⟩ := by
        intro p hp hpe
        obtain ⟨r, hr⟩ := hp
        apply hsw
        rw [← hr, DFA.eval, DFA.evalFrom_of_append]
        rw [DFA.eval] at hpe
        rw [hpe, factorMatchDFA_evalFrom_accept]
      have hagree : ∀ p : List α, (∀ q, q <+: p → q ≠ p →
          (factorMatchDFA w).eval q ≠ ⟨w.length, Nat.lt_succ_self _⟩) →
          (factorMatchDFA w).eval p = (suffixMatchDFA w).eval p := by
        intro p
        induction p using List.reverseRecOn with
        | nil => intro _; rfl
        | append_singleton xs x ih =>
          intro hq
          have hxs : (factorMatchDFA w).eval xs = (suffixMatchDFA w).eval xs :=
            ih (fun q hqp _ => hq q (hqp.trans (List.prefix_append xs [x]))
              (by intro he; have := hqp.length_le; rw [he] at this; simp at this))
          have hxs_ne : ((suffixMatchDFA w).eval xs).val ≠ w.length := by
            intro hval
            have := hq xs (List.prefix_append xs [x]) (by simp)
            rw [hxs] at this
            exact this (Fin.ext hval)
          rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hxs]
          change (if ((suffixMatchDFA w).eval xs).val = w.length then
              (suffixMatchDFA w).eval xs else kmpStep w ((suffixMatchDFA w).eval xs) x) =
            kmpStep w ((suffixMatchDFA w).eval xs) x
          simp [hxs_ne]
      have heq := hagree (s ++ w) (fun q hqp _ => hne_pref q hqp)
      have hmem : s ++ w ∈ (suffixMatchDFA w).accepts := by
        rw [suffixMatchDFA_mem_accepts]
        exact hsuf
      rw [DFA.mem_accepts] at hmem
      exact hsw (heq.trans hmem)

theorem sep_le_of_infix_ne {u v w : List α}
    (hu : w <:+: u) (hv : ¬ w <:+: v) : sep u v ≤ w.length + 1 := by
  classical
  have hsep : Separates (factorMatchDFA w) u v := by
    rw [separates_iff, factorMatchDFA_mem_accepts, factorMatchDFA_mem_accepts]
    simp [hu, hv]
  simpa [Fintype.card_fin] using sep_le_of_separates hsep

end KMP

end Papers.arxiv_2608_28385
