module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.BoundedLagNFA
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Multi-Output Sequential Transducers, Domain Partitioning, and Product Construction

This module formalizes the domain-partitioning setup of Section 4.1 (`main.tex:487-522`):

* `MultiOutSeq`: deterministic `SeqAutomaton` carrying one reference sequential output and `m`
  target sequential outputs, together with homomorphism lemmas and trimming.
* Domain partition classes $C_P$ and **Equation (1)** (`eq: rel`, `main.tex:493`).
* Computable product sequential transducer $\mathcal{T}_P$ (`main.tex:499-522`).
* Computable domain inclusion test `seqSubsetMultiDecide` (`main.tex:488`).

## Main definitions

* `Papers.arxiv_2605_06269.MultiOutSeq`, `Papers.arxiv_2605_06269.MultiOutSeq.trim`:
  multi-output sequential transducers and trimming.
* `Papers.arxiv_2605_06269.partitionClass`, `Papers.arxiv_2605_06269.partitionProd`: domain
  partition class $C_P$ and product sequential transducer $\mathcal{T}_P$.
* `Papers.arxiv_2605_06269.seqSubsetMultiDecide`: computable test for `dom(D0) ⊆ dom(R)`.

## Main results

* `Papers.arxiv_2605_06269.relDist_eq_sup_partition`: Equation (1) (`eq: rel`, `main.tex:493`).
* `Papers.arxiv_2605_06269.partitionProd_relDistVal_le_iff`: exact relative-distance reduction
  to $\mathcal{T}_P$.
* `Papers.arxiv_2605_06269.seqSubsetMultiDecide_eq_true_iff`: exactness of domain inclusion.
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Multi-output sequential transducers, homomorphisms, and trimming -/

section MultiOutSeq

variable {Q Q' A B : Type*} {m : ℕ}

/-- A deterministic `SeqAutomaton` equipped with one reference sequential output (`out0, fin0`) and
`m` target sequential outputs (`outT i, finT i`), modeling $\mathcal{T}_P$ (`main.tex:499-522`),
condensation-path subtransducers $\mathcal{T}_\pi$, and DFA restrictions. -/
@[ext] structure MultiOutSeq (Q A B : Type*) (m : ℕ) where
  /-- Common underlying deterministic automaton. -/
  auto : SeqAutomaton Q A
  /-- Reference transition output (`f`). -/
  out0 : Q → A → List B
  /-- Reference final-state output (`f`). -/
  fin0 : Q → List B
  /-- Target transition outputs (`D_i` for `i : Fin m`). -/
  outT : Fin m → Q → A → List B
  /-- Target final-state outputs (`D_i` for `i : Fin m`). -/
  finT : Fin m → Q → List B

/-- Reference sequential transducer $\mathcal{T}_{(0)}$. -/
@[expose] def MultiOutSeq.refTrans (T : MultiOutSeq Q A B m) : SeqTransducer Q A B :=
  T.auto.withOutputs T.out0 T.fin0

@[simp] theorem MultiOutSeq.refTrans_start (T : MultiOutSeq Q A B m) :
    T.refTrans.start = T.auto.start := rfl

@[simp] theorem MultiOutSeq.refTrans_step (T : MultiOutSeq Q A B m) (q : Q) (a : A) :
    T.refTrans.step q a = (T.auto.step q a).map fun q' ↦ (q', T.out0 q a) := rfl

@[simp] theorem MultiOutSeq.refTrans_accept (T : MultiOutSeq Q A B m) (q : Q) :
    T.refTrans.accept q = T.auto.accept q := rfl

@[simp] theorem MultiOutSeq.refTrans_finalOut (T : MultiOutSeq Q A B m) (q : Q) :
    T.refTrans.finalOut q = T.fin0 q := rfl

/-- Target sequential transducer $\mathcal{T}_{(i)}$ for `i : Fin m`. -/
@[expose] def MultiOutSeq.tgtTrans (T : MultiOutSeq Q A B m) (i : Fin m) : SeqTransducer Q A B :=
  T.auto.withOutputs (T.outT i) (T.finT i)

@[simp] theorem MultiOutSeq.tgtTrans_start (T : MultiOutSeq Q A B m) (i : Fin m) :
    (T.tgtTrans i).start = T.auto.start := rfl

@[simp] theorem MultiOutSeq.tgtTrans_step (T : MultiOutSeq Q A B m) (i : Fin m) (q : Q) (a : A) :
    (T.tgtTrans i).step q a = (T.auto.step q a).map fun q' ↦ (q', T.outT i q a) := rfl

@[simp] theorem MultiOutSeq.tgtTrans_accept (T : MultiOutSeq Q A B m) (i : Fin m) (q : Q) :
    (T.tgtTrans i).accept q = T.auto.accept q := rfl

@[simp] theorem MultiOutSeq.tgtTrans_finalOut (T : MultiOutSeq Q A B m) (i : Fin m) (q : Q) :
    (T.tgtTrans i).finalOut q = T.finT i q := rfl

/-- Relation recognized by the union of the `m` target outputs of `T`. -/
@[expose] def MultiOutSeq.tgtRel (T : MultiOutSeq Q A B m) : WordRel A B :=
  {p | ∃ i : Fin m, p ∈ (T.tgtTrans i).rel}

/-- Relative distance from `T.refTrans` to `T.tgtRel`. -/
@[expose] noncomputable def MultiOutSeq.relDistVal [DecidableEq B] (d : EditMetric)
    (T : MultiOutSeq Q A B m) : ℕ∞ :=
  relDist (wordDist d) T.refTrans.eval T.tgtRel

theorem MultiOutSeq.dom_refTrans (T : MultiOutSeq Q A B m) :
    relDom T.refTrans.rel = T.auto.lang := by
  rw [SeqTransducer.dom_eq_underlying_lang, refTrans, SeqAutomaton.withOutputs_underlying]

theorem MultiOutSeq.dom_tgtTrans (T : MultiOutSeq Q A B m) (i : Fin m) :
    relDom (T.tgtTrans i).rel = T.auto.lang := by
  rw [SeqTransducer.dom_eq_underlying_lang, tgtTrans, SeqAutomaton.withOutputs_underlying]

theorem MultiOutSeq.relDistVal_le_nat_iff [DecidableEq B] (d : EditMetric)
    (T : MultiOutSeq Q A B m) (k : ℕ) :
    T.relDistVal d ≤ k ↔
      ∀ w ∈ T.auto.lang, ∃ i : Fin m, ∃ v₀ vᵢ,
        T.refTrans.eval w = some v₀ ∧ (T.tgtTrans i).eval w = some vᵢ ∧ wordDist d v₀ vᵢ ≤ k := by
  rw [relDistVal, relDist_le_nat_iff]
  constructor
  · intro hbd w hw
    have hdom : w ∈ relDom T.refTrans.rel := T.dom_refTrans.symm ▸ hw
    obtain ⟨v₀, hv₀⟩ := hdom
    obtain ⟨vᵢ, ⟨i, hi⟩, hdist⟩ := hbd w v₀ hv₀
    exact ⟨i, v₀, vᵢ, hv₀, hi, hdist⟩
  · intro h w v₀ hv₀
    have hwL : w ∈ T.auto.lang := T.dom_refTrans ▸ (⟨v₀, hv₀⟩ : w ∈ relDom T.refTrans.rel)
    obtain ⟨i, v₀', vᵢ, hv₀', hi, hdist⟩ := h w hwL
    have heq : v₀ = v₀' := Option.some.inj (hv₀.symm.trans hv₀')
    exact ⟨vᵢ, ⟨i, hi⟩, heq ▸ hdist⟩

theorem MultiOutSeq.relDistVal_lt_top_iff [DecidableEq B] (d : EditMetric)
    (T : MultiOutSeq Q A B m) :
    T.relDistVal d < ⊤ ↔ ∃ k : ℕ, T.relDistVal d ≤ k :=
  relDist_lt_top_iff

/-- State-projection homomorphism lemma for `SeqAutomaton.withOutputs`. -/
theorem seqAuto_hom_runFrom {M' : SeqAutomaton Q' A} {M : SeqAutomaton Q A}
    (π : Q' → Q) (hstep : ∀ p a q, M'.step p a = some q → M.step (π p) a = some (π q))
    (out : Q → A → List B) (fin : Q → List B)
    (p : Q') (w : List A) (q : Q') (v : List B)
    (h : (M'.withOutputs (fun r a ↦ out (π r) a) (fun r ↦ fin (π r))).runFrom p w = some (q, v)) :
    (M.withOutputs out fin).runFrom (π p) w = some (π q, v) := by
  induction w generalizing p v with
  | nil =>
    simp only [SeqTransducer.runFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons a w ih =>
    rw [SeqTransducer.runFrom_cons] at h ⊢
    change (match (M'.step p a).map fun r ↦ (r, out (π p) a) with
      | none => none
      | some (r, u) =>
        ((M'.withOutputs (fun r a ↦ out (π r) a) (fun r ↦ fin (π r))).runFrom r w).map
          fun x : Q' × List B ↦ (x.1, u ++ x.2)) = some (q, v) at h
    change (match (M.step (π p) a).map fun r ↦ (r, out (π p) a) with
      | none => none
      | some (r, u) => ((M.withOutputs out fin).runFrom r w).map
          fun x : Q × List B ↦ (x.1, u ++ x.2)) = some (π q, v)
    cases hs : M'.step p a with
    | none => rw [hs] at h; simp at h
    | some r =>
      rw [hs, Option.map_some] at h
      rw [hstep p a r hs, Option.map_some]
      dsimp only at h ⊢
      cases hr : (M'.withOutputs (fun r a ↦ out (π r) a) (fun r ↦ fin (π r))).runFrom r w with
      | none => rw [hr] at h; simp at h
      | some pr =>
        rw [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [ih r pr.2 hr, Option.map_some]

/-- Homomorphism corollary for `eval`: on any word accepted by `M'`, projected outputs agree. -/
theorem seqAuto_hom_eval {M' : SeqAutomaton Q' A} {M : SeqAutomaton Q A}
    (π : Q' → Q) (hstart : π M'.start = M.start)
    (hstep : ∀ p a q, M'.step p a = some q → M.step (π p) a = some (π q))
    (hacc : ∀ q, M'.accept q = true → M.accept (π q) = true)
    (out : Q → A → List B) (fin : Q → List B)
    {w : List A} (hw : w ∈ M'.lang) :
    (M'.withOutputs (fun r a ↦ out (π r) a) (fun r ↦ fin (π r))).eval w =
      (M.withOutputs out fin).eval w := by
  let T' := M'.withOutputs (fun r a ↦ out (π r) a) (fun r ↦ fin (π r))
  let T := M.withOutputs out fin
  obtain ⟨q, hrunM', hacc'⟩ := hw
  have hrun_some : ∃ v, T'.runFrom M'.start w = some (q, v) := by
    have hfst := T'.runFrom_fst M'.start w
    rw [M'.withOutputs_underlying, hrunM'] at hfst
    cases h : T'.runFrom M'.start w with
    | none => rw [h] at hfst; cases hfst
    | some pv =>
      rw [h, Option.map_some, Option.some.injEq] at hfst
      exact ⟨pv.2, by rw [← hfst]⟩
  obtain ⟨v, hv⟩ := hrun_some
  have hvM : T.runFrom M.start w = some (π q, v) := by
    rw [← hstart]; exact seqAuto_hom_runFrom π hstep out fin M'.start w q v hv
  rw [T'.eval_of_runFrom_some hv, T.eval_of_runFrom_some hvM]
  simp [T', T, hacc', hacc q hacc']

/-- Helper extracting the transition output of `M.withOutputs out fin` from `M.runFrom`. -/
theorem seqAuto_withOutputs_runFrom_of_runFrom (M : SeqAutomaton Q A)
    (out : Q → A → List B) (fin : Q → List B) {p q : Q} {w : List A}
    (h : M.runFrom p w = some q) :
    ∃ v : List B, (M.withOutputs out fin).runFrom p w = some (q, v) := by
  have hfst := (M.withOutputs out fin).runFrom_fst p w
  rw [M.withOutputs_underlying, h] at hfst
  cases hr : (M.withOutputs out fin).runFrom p w with
  | none => rw [hr] at hfst; cases hfst
  | some pv =>
    rw [hr, Option.map_some, Option.some.injEq] at hfst
    exact ⟨pv.2, by rw [← hfst]⟩

/-- Trim a `SeqAutomaton` to `{q // q ∈ M.trimStates}` given `M.start ∈ M.trimStates`. -/
@[expose] def SeqAutomaton.trim [Fintype Q] [DecidableEq Q] [Fintype A] (M : SeqAutomaton Q A)
    (hstart : M.start ∈ M.trimStates) : SeqAutomaton {q : Q // q ∈ M.trimStates} A where
  start := ⟨M.start, hstart⟩
  step p a := match M.step p.1 a with
    | none => none
    | some q => if hq : q ∈ M.trimStates then some ⟨q, hq⟩ else none
  accept p := M.accept p.1

theorem SeqAutomaton.runFrom_trim_eq_some [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) (hstart : M.start ∈ M.trimStates)
    (p : {q : Q // q ∈ M.trimStates}) (w : List A) (q : {q : Q // q ∈ M.trimStates}) :
    (M.trim hstart).runFrom p w = some q ↔ M.runFrom p.1 w = some q.1 := by
  induction w generalizing p with
  | nil => simp only [SeqAutomaton.runFrom_nil, Option.some.injEq, Subtype.ext_iff]
  | cons a w ih =>
    simp only [SeqAutomaton.runFrom_cons, trim]
    cases hs : M.step p.1 a with
    | none => simp
    | some r =>
      dsimp only
      by_cases hr : r ∈ M.trimStates
      · simp only [hr, ↓reduceDIte]; exact ih ⟨r, hr⟩
      · simp only [hr, ↓reduceDIte]
        constructor
        · intro h; cases h
        · intro hrun
          exfalso; apply hr
          obtain ⟨⟨w₁, hw₁⟩, _⟩ := (M.mem_trimStates_iff p.1).mp p.2
          obtain ⟨_, ⟨w₂, qf, hw₂, hacc⟩⟩ := (M.mem_trimStates_iff q.1).mp q.2
          refine (M.mem_trimStates_iff r).mpr ⟨⟨w₁ ++ [a], ?_⟩, ⟨w ++ w₂, qf, ?_, hacc⟩⟩
          · rw [M.runFrom_append, hw₁, Option.bind_some, SeqAutomaton.runFrom_cons, hs]; rfl
          · rw [M.runFrom_append, hrun, Option.bind_some, hw₂]

theorem SeqAutomaton.trim_isTrim [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) (hstart : M.start ∈ M.trimStates) :
    (M.trim hstart).IsTrim := by
  intro p
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, qf, hw₂, hacc⟩⟩ := (M.mem_trimStates_iff p.1).mp p.2
  have hqf : qf ∈ M.trimStates := (M.mem_trimStates_iff qf).mpr
    ⟨⟨w₁ ++ w₂, by rw [M.runFrom_append, hw₁, Option.bind_some, hw₂]⟩, ⟨[], qf, rfl, hacc⟩⟩
  refine ⟨⟨w₁, (M.runFrom_trim_eq_some hstart ⟨M.start, hstart⟩ w₁ p).mpr hw₁⟩,
    ⟨w₂, ⟨qf, hqf⟩, (M.runFrom_trim_eq_some hstart p w₂ ⟨qf, hqf⟩).mpr hw₂, hacc⟩⟩

theorem SeqAutomaton.trim_lang [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) (hstart : M.start ∈ M.trimStates) :
    (M.trim hstart).lang = M.lang := by
  ext w
  simp only [SeqAutomaton.mem_lang_iff]
  constructor
  · rintro ⟨q, hr, hacc⟩
    exact ⟨q.1, (M.runFrom_trim_eq_some hstart ⟨M.start, hstart⟩ w q).mp hr, hacc⟩
  · rintro ⟨q, hr, hacc⟩
    have hq : q ∈ M.trimStates := (M.mem_trimStates_iff q).mpr ⟨⟨w, hr⟩, ⟨[], q, rfl, hacc⟩⟩
    exact ⟨⟨q, hq⟩, (M.runFrom_trim_eq_some hstart ⟨M.start, hstart⟩ w ⟨q, hq⟩).mpr hr, hacc⟩

theorem SeqAutomaton.start_mem_trimStates_iff [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) :
    M.start ∈ M.trimStates ↔ M.lang.Nonempty := by
  rw [M.mem_trimStates_iff]
  constructor
  · rintro ⟨_, w, qf, hw, hacc⟩; exact ⟨w, qf, hw, hacc⟩
  · rintro ⟨w, qf, hw, hacc⟩; exact ⟨⟨[], rfl⟩, w, qf, hw, hacc⟩

/-- Trim a `MultiOutSeq` to its trim state subtype when `T.auto.start ∈ T.auto.trimStates`. -/
@[expose] def MultiOutSeq.trim [Fintype Q] [DecidableEq Q] [Fintype A]
    (T : MultiOutSeq Q A B m) (hstart : T.auto.start ∈ T.auto.trimStates) :
    MultiOutSeq {q : Q // q ∈ T.auto.trimStates} A B m where
  auto := T.auto.trim hstart
  out0 p a := T.out0 p.1 a
  fin0 p := T.fin0 p.1
  outT i p a := T.outT i p.1 a
  finT i p := T.finT i p.1

theorem MultiOutSeq.trim_step_hom [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) (hstart : M.start ∈ M.trimStates)
    (p : {q : Q // q ∈ M.trimStates}) (a : A) (q : {q : Q // q ∈ M.trimStates})
    (h : (M.trim hstart).step p a = some q) : M.step p.1 a = some q.1 := by
  simp only [SeqAutomaton.trim] at h
  cases hs : M.step p.1 a with
  | none => rw [hs] at h; simp at h
  | some r =>
    rw [hs] at h; dsimp only at h
    by_cases hr : r ∈ M.trimStates
    · simp only [hr, ↓reduceDIte, Option.some.injEq] at h
      rw [← h]
    · simp [hr] at h

theorem MultiOutSeq.trim_relDistVal_le_iff [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq B]
    (d : EditMetric) (T : MultiOutSeq Q A B m)
    (hstart : T.auto.start ∈ T.auto.trimStates) (k : ℕ) :
    (T.trim hstart).relDistVal d ≤ k ↔ T.relDistVal d ≤ k := by
  rw [relDistVal_le_nat_iff, relDistVal_le_nat_iff]
  have hlang : (T.trim hstart).auto.lang = T.auto.lang := T.auto.trim_lang hstart
  constructor <;> intro h w hw
  · have hw' : w ∈ (T.trim hstart).auto.lang := hlang.symm ▸ hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := h w hw'
    have he0 := seqAuto_hom_eval Subtype.val rfl (trim_step_hom T.auto hstart) (fun _ ha ↦ ha)
      T.out0 T.fin0 hw'
    have hei := seqAuto_hom_eval Subtype.val rfl (trim_step_hom T.auto hstart) (fun _ ha ↦ ha)
      (T.outT i) (T.finT i) hw'
    exact ⟨i, v₀, vᵢ, he0.symm.trans h0, hei.symm.trans hi, hdist⟩
  · have hw' : w ∈ T.auto.lang := hlang ▸ hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := h w hw'
    have he0 := seqAuto_hom_eval Subtype.val rfl (trim_step_hom T.auto hstart) (fun _ ha ↦ ha)
      T.out0 T.fin0 hw
    have hei := seqAuto_hom_eval Subtype.val rfl (trim_step_hom T.auto hstart) (fun _ ha ↦ ha)
      (T.outT i) (T.finT i) hw
    exact ⟨i, v₀, vᵢ, he0.trans h0, hei.trans hi, hdist⟩

theorem MultiOutSeq.trim_relDistVal_lt_top_iff [Fintype Q] [DecidableEq Q] [Fintype A]
    [DecidableEq B] (d : EditMetric) (T : MultiOutSeq Q A B m)
    (hstart : T.auto.start ∈ T.auto.trimStates) :
    (T.trim hstart).relDistVal d < ⊤ ↔ T.relDistVal d < ⊤ := by
  simp only [relDistVal_lt_top_iff, T.trim_relDistVal_le_iff d hstart]

end MultiOutSeq

/-! ### Domain partitioning $C_P$, Equation (1) (`eq: rel`), and product $\mathcal{T}_P$ -/

section DomainPartition

variable {Q₀ Q A B : Type*}

/-- Partition class $C_P$ (`main.tex:490`): words in `dom(D0)` accepted by `R[i]` iff `mask i`. -/
@[expose] def partitionClass (D0 : SeqTransducer Q₀ A B) (R : List (SeqTransducer Q A B))
    (mask : Fin R.length → Bool) : Set (List A) :=
  {w | w ∈ relDom D0.rel ∧ ∀ i : Fin R.length, w ∈ relDom (R[i]).rel ↔ mask i = true}

/-- Function `f` restricted to a subset `C ⊆ A^*` (`f_{|P}`, `main.tex:491`). -/
@[expose] noncomputable def restrictPartialFun (f : List A → Option (List B)) (C : Set (List A)) :
    List A → Option (List B) :=
  fun w ↦ by classical exact if w ∈ C then f w else none

/-- **Equation (1) (`eq: rel`, `main.tex:493`)**: when `dom(D0) ⊆ dom(R)`, the relative distance
$\overrightarrow{d}(f, R)$ equals $\sup_{P \neq \emptyset} \overrightarrow{d}(f_{|P}, R)$. -/
theorem relDist_eq_sup_partition [DecidableEq B] (d : EditMetric)
    (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B)
    (hsub : relDom D0.rel ⊆ relDom R.rel) :
    relDist (wordDist d) D0.eval R.rel =
      ⨆ (mask : Fin R.components.length → Bool) (_ : ∃ i, mask i = true),
        relDist (wordDist d) (restrictPartialFun D0.eval (partitionClass D0 R.components mask))
          R.rel := by
  classical
  apply le_antisymm
  · by_cases htop : (⨆ (mask : Fin R.components.length → Bool) (_ : ∃ i, mask i = true),
        relDist (wordDist d) (restrictPartialFun D0.eval (partitionClass D0 R.components mask))
          R.rel) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk]
      refine relDist_le_nat_iff.mpr fun w v₀ hv₀ ↦ ?_
      have hw0 : w ∈ relDom D0.rel := ⟨v₀, hv₀⟩
      have hwR : w ∈ relDom R.rel := hsub hw0
      let mask : Fin R.components.length → Bool := fun i ↦ decide (w ∈ relDom (R.components[i]).rel)
      have hne : ∃ i, mask i = true := by
        obtain ⟨v, T, hTm, hvT⟩ := hwR
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hTm
        exact ⟨⟨idx, hidx⟩, by simp only [mask, decide_eq_true_eq]; exact ⟨v, hvT⟩⟩
      have hwP : w ∈ partitionClass D0 R.components mask :=
        ⟨hw0, fun i ↦ by simp [mask]⟩
      have hleP : relDist (wordDist d)
          (restrictPartialFun D0.eval (partitionClass D0 R.components mask)) R.rel ≤ k := by
        rw [hk]
        exact le_iSup₂ (f := fun (m' : Fin R.components.length → Bool) (_ : ∃ i, m' i = true) ↦
          relDist (wordDist d) (restrictPartialFun D0.eval (partitionClass D0 R.components m'))
            R.rel) mask hne
      have hres : restrictPartialFun D0.eval (partitionClass D0 R.components mask) w = some v₀ := by
        simp only [restrictPartialFun, hwP, ↓reduceIte]
        exact hv₀
      exact relDist_le_nat_iff.mp hleP w v₀ hres
  · refine iSup₂_le fun mask _ ↦ ?_
    by_cases htop : relDist (wordDist d) D0.eval R.rel = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk]
      have hbd := relDist_le_nat_iff.mp (le_of_eq hk.symm)
      refine relDist_le_nat_iff.mpr fun w v₀ hv₀ ↦ ?_
      simp only [restrictPartialFun] at hv₀
      by_cases hwC : w ∈ partitionClass D0 R.components mask
      · simp only [hwC, ↓reduceIte] at hv₀
        exact hbd w v₀ hv₀
      · simp only [hwC, ↓reduceIte] at hv₀
        cases hv₀

/-- Active component indices of a partition mask `mask : Fin m → Bool`. -/
@[expose] def activeIndices {m : ℕ} (mask : Fin m → Bool) : List (Fin m) :=
  (List.finRange m).filter fun i ↦ mask i

theorem mem_activeIndices_iff {m : ℕ} (mask : Fin m → Bool) (i : Fin m) :
    i ∈ activeIndices mask ↔ mask i = true := by
  simp [activeIndices]

/-- Computable product sequential transducer $\mathcal{T}_P$ (`main.tex:499-522`) for partition
`mask : Fin R.length → Bool`. Uses `Option Q` as totalized states for each component `R[i]`. -/
@[expose] def partitionProd (D0 : SeqTransducer Q₀ A B) (R : List (SeqTransducer Q A B))
    (mask : Fin R.length → Bool) :
    MultiOutSeq (Q₀ × (Fin R.length → Option Q)) A B (activeIndices mask).length where
  auto := {
    start := (D0.start, fun i ↦ some (R[i]).start)
    step := fun st a ↦
      match D0.step st.1 a with
      | none => none
      | some (q0', _) =>
        some (q0', fun i ↦ (st.2 i).bind fun qi ↦ ((R[i]).step qi a).map Prod.fst)
    accept := fun st ↦
      D0.accept st.1 &&
      decide (∀ i : Fin R.length,
        (match st.2 i with | none => false | some qi => (R[i]).accept qi) = mask i)
  }
  out0 st a := match D0.step st.1 a with | none => [] | some (_, v) => v
  fin0 st := D0.finalOut st.1
  outT j st a :=
    let i := (activeIndices mask)[j]
    match st.2 i with
    | none => []
    | some qi => match (R[i]).step qi a with | none => [] | some (_, v) => v
  finT j st :=
    let i := (activeIndices mask)[j]
    match st.2 i with | none => [] | some qi => (R[i]).finalOut qi

private theorem partitionProd_runFrom_auto (D0 : SeqTransducer Q₀ A B)
    (R : List (SeqTransducer Q A B)) (mask : Fin R.length → Bool)
    (q0 : Q₀) (f : Fin R.length → Option Q) (w : List A) :
    (partitionProd D0 R mask).auto.runFrom (q0, f) w =
      (D0.underlying.runFrom q0 w).map fun q0' ↦
        (q0', fun i ↦ (f i).bind fun qi ↦ (R[i]).underlying.runFrom qi w) := by
  induction w generalizing q0 f with
  | nil =>
    simp only [SeqAutomaton.runFrom_nil, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      true_and]
    funext i; cases f i <;> rfl
  | cons a w ih =>
    rw [SeqAutomaton.runFrom_cons, SeqAutomaton.runFrom_cons]
    have hstep : (partitionProd D0 R mask).auto.step (q0, f) a =
        match D0.step q0 a with
        | none => none
        | some (q0', _) =>
          some (q0', fun i ↦ (f i).bind fun qi ↦ ((R[i]).step qi a).map Prod.fst) := rfl
    have hstep0 : D0.underlying.step q0 a = (D0.step q0 a).map Prod.fst := rfl
    rw [hstep, hstep0]
    cases hs0 : D0.step q0 a with
    | none => simp
    | some p0 =>
      rcases p0 with ⟨q0', v0⟩
      simp only [Option.map_some]
      rw [ih q0' _]
      congr 1; funext q0''
      congr 1; funext i
      cases hfi : f i with
      | none => rfl
      | some qi =>
        simp only [Option.bind_some, SeqAutomaton.runFrom_cons, SeqTransducer.underlying_step]
        cases (R[i]).step qi a <;> rfl

private theorem partitionProd_runFrom_ref (D0 : SeqTransducer Q₀ A B)
    (R : List (SeqTransducer Q A B)) (mask : Fin R.length → Bool)
    (q0 : Q₀) (f : Fin R.length → Option Q) (w : List A) :
    (partitionProd D0 R mask).refTrans.runFrom (q0, f) w =
      (D0.runFrom q0 w).map fun p0 ↦
        ((p0.1, fun i ↦ (f i).bind fun qi ↦ (R[i]).underlying.runFrom qi w), p0.2) := by
  induction w generalizing q0 f with
  | nil =>
    simp only [SeqTransducer.runFrom_nil, SeqAutomaton.runFrom_nil, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    funext i; cases f i <;> rfl
  | cons a w ih =>
    rw [SeqTransducer.runFrom_cons, SeqTransducer.runFrom_cons]
    have hstep : (partitionProd D0 R mask).refTrans.step (q0, f) a =
        ((partitionProd D0 R mask).auto.step (q0, f) a).map
          fun r ↦ (r, (partitionProd D0 R mask).out0 (q0, f) a) := rfl
    rw [hstep]
    have hstepA : (partitionProd D0 R mask).auto.step (q0, f) a =
        match D0.step q0 a with
        | none => none
        | some (q0', _) =>
          some (q0', fun i ↦ (f i).bind fun qi ↦ ((R[i]).step qi a).map Prod.fst) := rfl
    have hout0 : (partitionProd D0 R mask).out0 (q0, f) a =
        match D0.step q0 a with | none => [] | some (_, v) => v := rfl
    rw [hstepA, hout0]
    cases hs0 : D0.step q0 a with
    | none => simp
    | some p0 =>
      rcases p0 with ⟨q0', v0⟩
      simp only [Option.map_some]
      rw [ih q0' _, Option.map_map, Option.map_map]
      congr 1; funext x
      simp only [Function.comp_apply, Prod.mk.injEq, true_and, and_true]
      funext i
      cases hfi : f i with
      | none => rfl
      | some qi =>
        simp only [Option.bind_some, SeqAutomaton.runFrom_cons, SeqTransducer.underlying_step]
        cases (R[i]).step qi a <;> rfl

private theorem partitionProd_runFrom_tgt (D0 : SeqTransducer Q₀ A B)
    (R : List (SeqTransducer Q A B)) (mask : Fin R.length → Bool)
    (j : Fin (activeIndices mask).length) (q0 : Q₀) (f : Fin R.length → Option Q)
    (w : List A) (q0' : Q₀) (qi qi' : Q) (v : List B)
    (h0 : D0.underlying.runFrom q0 w = some q0')
    (hf : f (activeIndices mask)[j] = some qi)
    (hi : (R[(activeIndices mask)[j]]).runFrom qi w = some (qi', v)) :
    ((partitionProd D0 R mask).tgtTrans j).runFrom (q0, f) w =
      some ((q0', fun i ↦ (f i).bind fun r ↦ (R[i]).underlying.runFrom r w), v) := by
  induction w generalizing q0 f qi v with
  | nil =>
    simp only [SeqAutomaton.runFrom_nil, Option.some.injEq] at h0
    simp only [SeqTransducer.runFrom_nil, Option.some.injEq, Prod.mk.injEq] at hi
    rcases h0 with rfl; rcases hi with ⟨_, rfl⟩
    simp only [SeqTransducer.runFrom_nil, SeqAutomaton.runFrom_nil, Option.some.injEq,
      Prod.mk.injEq, true_and, and_true]
    funext i; cases f i <;> rfl
  | cons a w ih =>
    rw [SeqAutomaton.runFrom_cons] at h0
    have hstep0 : D0.underlying.step q0 a = (D0.step q0 a).map Prod.fst := rfl
    rw [hstep0] at h0
    rw [SeqTransducer.runFrom_cons] at hi ⊢
    have hstep : ((partitionProd D0 R mask).tgtTrans j).step (q0, f) a =
        ((partitionProd D0 R mask).auto.step (q0, f) a).map
          fun r ↦ (r, (partitionProd D0 R mask).outT j (q0, f) a) := rfl
    have hstepA : (partitionProd D0 R mask).auto.step (q0, f) a =
        match D0.step q0 a with
        | none => none
        | some (q0', _) =>
          some (q0', fun i ↦ (f i).bind fun qi ↦ ((R[i]).step qi a).map Prod.fst) := rfl
    have houtT : (partitionProd D0 R mask).outT j (q0, f) a =
        match f (activeIndices mask)[j] with
        | none => []
        | some qi => match (R[(activeIndices mask)[j]]).step qi a with
          | none => [] | some (_, v) => v := rfl
    rw [hstep, hstepA, houtT]
    cases hs0 : D0.step q0 a with
    | none => rw [hs0] at h0; simp at h0
    | some p0 =>
      rcases p0 with ⟨r0, _⟩
      rw [hs0, Option.map_some] at h0; dsimp only at h0
      cases hsi : (R[(activeIndices mask)[j]]).step qi a with
      | none => rw [hsi] at hi; simp at hi
      | some pi =>
        rcases pi with ⟨ri, ui⟩
        rw [hsi] at hi; dsimp only at hi
        cases hrest : (R[(activeIndices mask)[j]]).runFrom ri w with
        | none => rw [hrest] at hi; simp at hi
        | some pr =>
          rw [hrest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
          rcases hi with ⟨rfl, rfl⟩
          have hf' : (fun i ↦ (f i).bind fun r ↦ ((R[i]).step r a).map Prod.fst)
              (activeIndices mask)[j] = some ri := by
            dsimp only; rw [hf, Option.bind_some, hsi]; rfl
          simp only [hf, hsi, Option.map_some]
          rw [ih r0 _ ri pr.2 h0 hf' hrest, Option.map_some, Option.some.injEq, Prod.mk.injEq,
            Prod.mk.injEq]
          refine ⟨⟨rfl, funext fun i ↦ ?_⟩, rfl⟩
          cases hfi : f i with
          | none => rfl
          | some r =>
            simp only [Option.bind_some, SeqAutomaton.runFrom_cons, SeqTransducer.underlying_step]
            cases (R[i]).step r a <;> rfl

theorem partitionProd_lang (D0 : SeqTransducer Q₀ A B) (R : List (SeqTransducer Q A B))
    (mask : Fin R.length → Bool) :
    (partitionProd D0 R mask).auto.lang = partitionClass D0 R mask := by
  ext w
  simp only [SeqAutomaton.mem_lang_iff, partitionClass, Set.mem_ofPred_eq,
    SeqTransducer.dom_eq_underlying_lang]
  change (∃ st, (partitionProd D0 R mask).auto.runFrom (D0.start, fun i ↦ some (R[i]).start) w =
      some st ∧ (partitionProd D0 R mask).auto.accept st = true) ↔
    (∃ q0, D0.underlying.runFrom D0.start w = some q0 ∧ D0.accept q0 = true) ∧
    ∀ i : Fin R.length,
      (∃ qi, (R[i]).underlying.runFrom (R[i]).start w = some qi ∧ (R[i]).accept qi = true) ↔
        mask i = true
  rw [partitionProd_runFrom_auto]
  constructor
  · rintro ⟨st, hrun, hacc⟩
    cases h0 : D0.underlying.runFrom D0.start w with
    | none => rw [h0] at hrun; simp at hrun
    | some q0' =>
      rw [h0, Option.map_some, Option.some.injEq] at hrun; subst hrun
      simp only [partitionProd, Bool.and_eq_true, decide_eq_true_eq, Option.bind_some] at hacc
      refine ⟨⟨q0', rfl, hacc.1⟩, fun i ↦ ?_⟩
      have hi := hacc.2 i
      cases hri : (R[i]).underlying.runFrom (R[i]).start w with
      | none =>
        rw [hri] at hi
        simp only [reduceCtorEq, false_and, exists_false, ← hi, Bool.false_eq_true]
      | some qi' =>
        rw [hri] at hi
        simp only [Option.some.injEq, exists_eq_left', ← hi]
  · rintro ⟨⟨q0', h0, hacc0⟩, hmask⟩
    refine ⟨(q0', fun i ↦ (R[i]).underlying.runFrom (R[i]).start w), ?_, ?_⟩
    · simp only [h0, Option.map_some, Option.bind_some]
    · simp only [partitionProd, hacc0, Bool.true_and, decide_eq_true_eq]
      intro i
      have hi := hmask i
      cases hri : (R[i]).underlying.runFrom (R[i]).start w with
      | none =>
        rw [hri] at hi
        cases hm : mask i with
        | false => rfl
        | true =>
          obtain ⟨qi, hq, _⟩ := hi.mpr hm
          cases hq
      | some qi' =>
        rw [hri] at hi
        cases ha : (R[i]).accept qi' <;> cases hm : mask i
        · exact ha
        · obtain ⟨qi, hq, ha'⟩ := hi.mpr hm
          have : qi = qi' := (Option.some.inj hq).symm
          subst this; rw [ha] at ha'; cases ha'
        · have hm' := hi.mp ⟨qi', rfl, ha⟩
          rw [hm] at hm'; cases hm'
        · exact ha

theorem partitionProd_relDistVal_le_iff [DecidableEq B] (d : EditMetric)
    (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B)
    (mask : Fin R.components.length → Bool) (k : ℕ) :
    (partitionProd D0 R.components mask).relDistVal d ≤ k ↔
      relDist (wordDist d)
        (restrictPartialFun D0.eval (partitionClass D0 R.components mask)) R.rel ≤ k := by
  let T := partitionProd D0 R.components mask
  have hlang : T.auto.lang = partitionClass D0 R.components mask :=
    partitionProd_lang D0 R.components mask
  have heval_ref : ∀ w ∈ T.auto.lang, T.refTrans.eval w = D0.eval w := by
    intro w hw
    have hwC : w ∈ partitionClass D0 R.components mask := hlang ▸ hw
    obtain ⟨q0', h0, hacc0⟩ := (D0.dom_eq_underlying_lang ▸ hwC.1 : w ∈ D0.underlying.lang)
    change D0.underlying.runFrom D0.start w = some q0' at h0
    change D0.accept q0' = true at hacc0
    have ⟨v0, hv0⟩ : ∃ v0, D0.runFrom D0.start w = some (q0', v0) := by
      have hfst := D0.runFrom_fst D0.start w
      rw [h0] at hfst
      cases hr : D0.runFrom D0.start w with
      | none => rw [hr] at hfst; cases hfst
      | some p =>
        rw [hr, Option.map_some, Option.some.injEq] at hfst
        exact ⟨p.2, by rw [← hfst]⟩
    have hrun := partitionProd_runFrom_ref D0 R.components mask D0.start
      (fun i ↦ some (R.components[i]).start) w
    rw [hv0, Option.map_some] at hrun
    have haccT : T.auto.accept (q0', fun i ↦ (R.components[i]).underlying.runFrom
        (R.components[i]).start w) = true := by
      obtain ⟨st, hst, hacc⟩ := hw
      have hst' := partitionProd_runFrom_auto D0 R.components mask D0.start
        (fun i ↦ some (R.components[i]).start) w
      rw [h0, Option.map_some] at hst'
      have heq : st = (q0', fun i ↦ (R.components[i]).underlying.runFrom
          (R.components[i]).start w) := by
        simpa using Option.some.inj (hst.symm.trans hst')
      exact heq ▸ hacc
    simp only [Option.bind_some] at hrun
    have hrun' : T.refTrans.runFrom T.refTrans.start w =
        some ((q0', fun i ↦ (R.components[i]).underlying.runFrom (R.components[i]).start w), v0) :=
      hrun
    rw [T.refTrans.eval_of_runFrom_some hrun', D0.eval_of_runFrom_some hv0,
      MultiOutSeq.refTrans_accept, haccT, hacc0]
    simp [T, partitionProd]
  have heval_tgt : ∀ w ∈ T.auto.lang, ∀ j : Fin (activeIndices mask).length,
      (T.tgtTrans j).eval w = (R.components[(activeIndices mask)[j]]).eval w := by
    intro w hw j
    have hwC : w ∈ partitionClass D0 R.components mask := hlang ▸ hw
    let i := (activeIndices mask)[j]
    have hmi : mask i = true := (mem_activeIndices_iff mask i).mp (List.getElem_mem j.2)
    have hwi : w ∈ (R.components[i]).underlying.lang := by
      rw [← (R.components[i]).dom_eq_underlying_lang]; exact (hwC.2 i).mpr hmi
    obtain ⟨q0', h0, _⟩ := (D0.dom_eq_underlying_lang ▸ hwC.1 : w ∈ D0.underlying.lang)
    change D0.underlying.runFrom D0.start w = some q0' at h0
    obtain ⟨qi', hi_run, hi_acc⟩ := hwi
    change (R.components[i]).underlying.runFrom (R.components[i]).start w = some qi' at hi_run
    change (R.components[i]).accept qi' = true at hi_acc
    have ⟨vi, hvi⟩ :
        ∃ vi, (R.components[i]).runFrom (R.components[i]).start w = some (qi', vi) := by
      have hfst := (R.components[i]).runFrom_fst (R.components[i]).start w
      rw [hi_run] at hfst
      cases hr : (R.components[i]).runFrom (R.components[i]).start w with
      | none => rw [hr] at hfst; cases hfst
      | some p =>
        rw [hr, Option.map_some, Option.some.injEq] at hfst
        exact ⟨p.2, by rw [← hfst]⟩
    have hrun := partitionProd_runFrom_tgt D0 R.components mask j D0.start
      (fun r ↦ some (R.components[r]).start) w q0' (R.components[i]).start qi' vi h0 rfl hvi
    have haccT : T.auto.accept (q0', fun r ↦ (R.components[r]).underlying.runFrom
        (R.components[r]).start w) = true := by
      obtain ⟨st, hst, hacc⟩ := hw
      have hst' := partitionProd_runFrom_auto D0 R.components mask D0.start
        (fun r ↦ some (R.components[r]).start) w
      rw [h0, Option.map_some] at hst'
      have heq : st = (q0', fun r ↦ (R.components[r]).underlying.runFrom
          (R.components[r]).start w) := by
        simpa using Option.some.inj (hst.symm.trans hst')
      exact heq ▸ hacc
    simp only [Option.bind_some] at hrun
    have hrun' : (T.tgtTrans j).runFrom (T.tgtTrans j).start w =
        some ((q0', fun r ↦ (R.components[r]).underlying.runFrom (R.components[r]).start w), vi) :=
      hrun
    rw [(T.tgtTrans j).eval_of_runFrom_some hrun', (R.components[i]).eval_of_runFrom_some hvi,
      MultiOutSeq.tgtTrans_accept, haccT, hi_acc]
    simp only [↓reduceIte, MultiOutSeq.tgtTrans_finalOut, T, partitionProd]
    change some (vi ++ match (R.components[i]).underlying.runFrom (R.components[i]).start w with
      | none => []
      | some qi => (R.components[i]).finalOut qi) = some (vi ++ (R.components[i]).finalOut qi')
    rw [hi_run]
  rw [T.relDistVal_le_nat_iff, relDist_le_nat_iff]
  constructor
  · intro h w v₀ hv₀
    simp only [restrictPartialFun] at hv₀
    by_cases hwC : w ∈ partitionClass D0 R.components mask
    · simp only [hwC, ↓reduceIte] at hv₀
      obtain ⟨j, v₀', vᵢ, h0', hj, hdist⟩ := h w (hlang.symm ▸ hwC)
      rw [heval_ref w (hlang.symm ▸ hwC)] at h0'
      have hv0eq : v₀ = v₀' := Option.some.inj (hv₀.symm.trans h0')
      have hji : (R.components[(activeIndices mask)[j]]).eval w = some vᵢ := by
        rw [← heval_tgt w (hlang.symm ▸ hwC) j]; exact hj
      exact ⟨vᵢ, ⟨R.components[(activeIndices mask)[j]], List.getElem_mem _, hji⟩,
        hv0eq ▸ hdist⟩
    · simp only [hwC, ↓reduceIte] at hv₀
      cases hv₀
  · intro hbd w hw
    have hwC : w ∈ partitionClass D0 R.components mask := hlang ▸ hw
    obtain ⟨v₀, hv₀⟩ := hwC.1
    have hres : restrictPartialFun D0.eval (partitionClass D0 R.components mask) w = some v₀ := by
      simp only [restrictPartialFun, hwC, ↓reduceIte]
      exact hv₀
    obtain ⟨vᵢ, ⟨S, hSm, hvS⟩, hdist⟩ := hbd w v₀ hres
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hSm
    have hmask_idx : mask ⟨idx, hidx⟩ = true := (hwC.2 ⟨idx, hidx⟩).mp ⟨vᵢ, hvS⟩
    have hmem_act : (⟨idx, hidx⟩ : Fin R.components.length) ∈ activeIndices mask :=
      (mem_activeIndices_iff mask _).mpr hmask_idx
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_act
    refine ⟨⟨j, hj_lt⟩, v₀, vᵢ, ?_, ?_, hdist⟩
    · rw [heval_ref w hw]; exact hv₀
    · rw [heval_tgt w hw ⟨j, hj_lt⟩]
      have hidx_eq : ((activeIndices mask)[j]'hj_lt).1 = idx := congrArg Fin.val hj_eq
      change (R.components[idx]).eval w = some vᵢ at hvS
      simpa [hidx_eq] using hvS

end DomainPartition

/-! ### Computable domain inclusion check `dom(D0) ⊆ dom(R)` (`main.tex:488`) -/

section DomainInclusion

variable {Q₀ Q A B : Type*}

/-- Computable decision procedure testing `relDom D0.rel ⊆ relDom R.rel` via the deterministic
product difference automaton (`main.tex:488`). -/
def seqSubsetMultiDecide [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q] [Fintype A]
    (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) : Bool :=
  let D : TotalDFA (Option Q₀ × (Fin R.components.length → Option Q)) A := {
    start := (some D0.start, fun i ↦ some (R.components[i]).start)
    step := fun st a ↦
      (st.1.bind fun q0 ↦ D0.underlying.step q0 a,
       fun i ↦ (st.2 i).bind fun qi ↦ (R.components[i]).underlying.step qi a)
    accept := fun st ↦
      (match st.1 with | none => false | some q0 => D0.accept q0) &&
      decide (∀ i : Fin R.components.length,
        (match st.2 i with | none => false | some qi => (R.components[i]).accept qi) = false)
  }
  D.isEmptyDecide

theorem seqSubsetMultiDecide_eq_true_iff [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q]
    [Fintype A] (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) :
    seqSubsetMultiDecide D0 R = true ↔ relDom D0.rel ⊆ relDom R.rel := by
  let D : TotalDFA (Option Q₀ × (Fin R.components.length → Option Q)) A := {
    start := (some D0.start, fun i ↦ some (R.components[i]).start)
    step := fun st a ↦
      (st.1.bind fun q0 ↦ D0.underlying.step q0 a,
       fun i ↦ (st.2 i).bind fun qi ↦ (R.components[i]).underlying.step qi a)
    accept := fun st ↦
      (match st.1 with | none => false | some q0 => D0.accept q0) &&
      decide (∀ i : Fin R.components.length,
        (match st.2 i with | none => false | some qi => (R.components[i]).accept qi) = false)
  }
  have heval : ∀ (st : Option Q₀ × (Fin R.components.length → Option Q)) (w : List A),
      D.evalFrom st w =
        (st.1.bind fun q0 ↦ D0.underlying.runFrom q0 w,
         fun i ↦ (st.2 i).bind fun qi ↦ (R.components[i]).underlying.runFrom qi w) := by
    intro st w
    induction w generalizing st with
    | nil =>
      rcases st with ⟨s0, sf⟩
      refine Prod.ext (by cases s0 <;> rfl)
        (funext fun i ↦ by cases hfi : sf i <;> simp [hfi])
    | cons a w ih =>
      rcases st with ⟨s0, sf⟩
      simp only [TotalDFA.evalFrom_cons]
      rw [ih]
      refine Prod.ext ?_ ?_
      · cases s0 with
        | none => rfl
        | some q0 =>
          simp only [D, Option.bind_some, SeqAutomaton.runFrom_cons]
          cases D0.underlying.step q0 a <;> rfl
      · funext i
        cases hfi : sf i with
        | none => simp [D, hfi]
        | some qi =>
          simp only [D, hfi, Option.bind_some, SeqAutomaton.runFrom_cons]
          cases (R.components[i]).underlying.step qi a <;> rfl
  change D.isEmptyDecide = true ↔ relDom D0.rel ⊆ relDom R.rel
  rw [TotalDFA.isEmptyDecide_eq_true_iff, Set.eq_empty_iff_forall_notMem]
  have hmemD : ∀ w, w ∈ D.lang ↔ w ∈ relDom D0.rel ∧ w ∉ relDom R.rel := by
    intro w
    simp only [TotalDFA.mem_lang_iff, heval, D, Option.bind_some, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [D0.dom_eq_underlying_lang]
    have hRdom : w ∈ relDom R.rel ↔ ∃ i : Fin R.components.length,
        w ∈ (R.components[i]).underlying.lang := by
      simp only [mem_relDom_iff, Set.Nonempty, mem_relImage_iff, MultiSeqTransducer.mem_rel_iff]
      constructor
      · rintro ⟨v, T, hTm, hv⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hTm
        exact ⟨⟨idx, hidx⟩, (R.components[idx]).dom_eq_underlying_lang ▸ ⟨v, hv⟩⟩
      · rintro ⟨i, hw⟩
        obtain ⟨v, hv⟩ := (R.components[i]).dom_eq_underlying_lang.symm ▸ hw
        exact ⟨v, R.components[i], List.getElem_mem i.2, hv⟩
    rw [hRdom]
    push Not
    constructor
    · rintro ⟨h0, hall⟩
      refine ⟨?_, fun i ↦ ?_⟩
      · cases hr0 : D0.underlying.runFrom D0.start w with
        | none => rw [hr0] at h0; cases h0
        | some q0 => rw [hr0] at h0; exact ⟨q0, hr0, h0⟩
      · have hi := hall i
        rintro ⟨qi, hri, haci⟩
        change (R.components[i]).underlying.runFrom (R.components[i]).start w = some qi at hri
        change (R.components[i]).accept qi = true at haci
        rw [hri] at hi; dsimp only at hi; rw [haci] at hi; cases hi
    · rintro ⟨⟨q0, hr0, hac0⟩, hall⟩
      change D0.underlying.runFrom D0.start w = some q0 at hr0
      change D0.accept q0 = true at hac0
      refine ⟨by rw [hr0]; exact hac0, fun i ↦ ?_⟩
      cases hri : (R.components[i]).underlying.runFrom (R.components[i]).start w with
      | none => rfl
      | some qi =>
        dsimp only
        cases haci : (R.components[i]).accept qi with
        | false => rfl
        | true => exact absurd ⟨qi, hri, haci⟩ (hall i)
  constructor
  · intro h w hw0
    by_contra hwR
    exact h w ((hmemD w).mpr ⟨hw0, hwR⟩)
  · intro h w hwD
    obtain ⟨hw0, hwR⟩ := (hmemD w).mp hwD
    exact hwR (h hw0)

end DomainInclusion

end Papers.arxiv_2605_06269
