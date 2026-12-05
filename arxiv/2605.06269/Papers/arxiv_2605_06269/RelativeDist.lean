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

public import Papers.arxiv_2605_06269.RelativeDistFinite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Deciding `k`-Finiteness and Computing Relative Distance (Lemma 11 and Theorem 8)

This module formalizes Section 4.2 (`lem:kclosemult`, `main.tex:676-729`) and **Theorem 8**
(`th:relativeDist`, `main.tex:483-485`):

* `MultiOutSeq.restrictByDFA`, `MultiOutSeq.selectTargets`, `MultiOutSeq.ulift`: automaton
  restrictions and universe lifting preserving sequential outputs.
* `uncoveredDFA`: deterministic complement of the union of exact `boundedLagNFA` recognizers for
  all conjugate (bounded-lag) components along an SCC condensation path.
* `decideMultiOutLeCore` / `decideMultiOutLe`: computable recursive decision procedure (by strong
  recursion on the number of remaining target components `m`) deciding `T.relDistVal d ≤ k`
  unconditionally for all `d ∈ {lcs, lev, dl}`.
* **Lemma `lem:kclosemult`** (`decideRelDistLe`, `decideRelDistLe_eq_true_iff`,
  `main.tex:679-681`): decidability of $\overrightarrow{d}(D_0, R) \le k$.
* **Theorem `th:relativeDist`** (`computeRelDist`, `optionToENat_computeRelDist`,
  `main.tex:483-485`): computable exact value of $\overrightarrow{d}(D_0, R)$ in `Option ℕ`.

## Main definitions

* `Papers.arxiv_2605_06269.decideRelDistLe`: computable decision procedure for
  $\overrightarrow{d}(D_0, R) \le k$ (Lemma `lem:kclosemult`).
* `Papers.arxiv_2605_06269.computeRelDist`: computable procedure returning
  $\overrightarrow{d}(D_0, R)$ as an `Option ℕ` (Theorem `th:relativeDist`).

## Main results

* `Papers.arxiv_2605_06269.decideRelDistLe_eq_true_iff`: Lemma `lem:kclosemult`
  (`main.tex:679-681`).
* `Papers.arxiv_2605_06269.optionToENat_computeRelDist`: Theorem `th:relativeDist`
  (`main.tex:483-485`).
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### DFA restriction, target selection, universe lifting, and `uncoveredDFA` -/

section MultiOutOps

variable {Q Q_D A B : Type*} {m : ℕ}

/-- Restrict a `MultiOutSeq` to the intersection of its underlying language with a `TotalDFA`. -/
@[expose] def MultiOutSeq.restrictByDFA (T : MultiOutSeq Q A B m) (D : TotalDFA Q_D A) :
    MultiOutSeq (Q × Q_D) A B m where
  auto := {
    start := (T.auto.start, D.start)
    step := fun p a ↦ (T.auto.step p.1 a).map fun q' ↦ (q', D.step p.2 a)
    accept := fun p ↦ T.auto.accept p.1 && D.accept p.2
  }
  out0 p a := T.out0 p.1 a
  fin0 p := T.fin0 p.1
  outT i p a := T.outT i p.1 a
  finT i p := T.finT i p.1

private theorem restrictByDFA_runFrom (T : MultiOutSeq Q A B m) (D : TotalDFA Q_D A)
    (q : Q) (r : Q_D) (w : List A) :
    (T.restrictByDFA D).auto.runFrom (q, r) w =
      (T.auto.runFrom q w).map fun q' ↦ (q', D.evalFrom r w) := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih =>
    rw [SeqAutomaton.runFrom_cons, SeqAutomaton.runFrom_cons]
    have hstep : (T.restrictByDFA D).auto.step (q, r) a =
        (T.auto.step q a).map fun q' ↦ (q', D.step r a) := rfl
    rw [hstep]
    cases hs : T.auto.step q a with
    | none => rfl
    | some q' =>
      simp only [Option.map_some, TotalDFA.evalFrom_cons]
      exact ih q' (D.step r a)

theorem MultiOutSeq.restrictByDFA_lang (T : MultiOutSeq Q A B m) (D : TotalDFA Q_D A) :
    (T.restrictByDFA D).auto.lang = T.auto.lang ∩ D.lang := by
  ext w
  simp only [SeqAutomaton.mem_lang_iff, TotalDFA.mem_lang_iff, Set.mem_inter_iff]
  change (∃ p, (T.restrictByDFA D).auto.runFrom (T.auto.start, D.start) w = some p ∧
      (T.auto.accept p.1 && D.accept p.2) = true) ↔ _
  rw [restrictByDFA_runFrom]
  constructor
  · rintro ⟨p, hr, ha⟩
    cases hr0 : T.auto.runFrom T.auto.start w with
    | none => rw [hr0] at hr; cases hr
    | some q' =>
      rw [hr0, Option.map_some, Option.some.injEq] at hr; subst hr
      simp only [Bool.and_eq_true] at ha
      exact ⟨⟨q', rfl, ha.1⟩, ha.2⟩
  · rintro ⟨⟨q', hr0, ha0⟩, haD⟩
    exact ⟨(q', D.evalFrom D.start w), by rw [hr0, Option.map_some],
      by simp [ha0, haD]⟩

private theorem restrictByDFA_step_hom (T : MultiOutSeq Q A B m) (D : TotalDFA Q_D A)
    (p : Q × Q_D) (a : A) (q : Q × Q_D)
    (h : (T.restrictByDFA D).auto.step p a = some q) : T.auto.step p.1 a = some q.1 := by
  simp only [MultiOutSeq.restrictByDFA] at h
  cases hs : T.auto.step p.1 a with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs, Option.map_some, Option.some.injEq] at h
    rw [← h]

private theorem restrictByDFA_accept_hom (T : MultiOutSeq Q A B m) (D : TotalDFA Q_D A)
    (p : Q × Q_D) (h : (T.restrictByDFA D).auto.accept p = true) : T.auto.accept p.1 = true := by
  simp only [MultiOutSeq.restrictByDFA, Bool.and_eq_true] at h
  exact h.1

/-- Select a sublist `idxs` of target components from a `MultiOutSeq`. -/
@[expose] def MultiOutSeq.selectTargets (T : MultiOutSeq Q A B m) (idxs : List (Fin m)) :
    MultiOutSeq Q A B idxs.length where
  auto := T.auto
  out0 := T.out0
  fin0 := T.fin0
  outT j := T.outT idxs[j]
  finT j := T.finT idxs[j]

/-- Universe-lift the state space of a `MultiOutSeq` without changing its language or outputs. -/
@[expose] def MultiOutSeq.ulift.{u, uQ, uA, uB} {Q : Type uQ} {A : Type uA} {B : Type uB} {m : ℕ}
    (T : MultiOutSeq Q A B m) :
    MultiOutSeq (ULift.{u} Q) A B m where
  auto := {
    start := ULift.up T.auto.start
    step := fun p a ↦ (T.auto.step p.down a).map ULift.up
    accept := fun p ↦ T.auto.accept p.down
  }
  out0 p a := T.out0 p.down a
  fin0 p := T.fin0 p.down
  outT i p a := T.outT i p.down a
  finT i p := T.finT i p.down

private theorem ulift_runFrom.{u, uQ, uA, uB} {Q : Type uQ} {A : Type uA} {B : Type uB} {m : ℕ}
    (T : MultiOutSeq Q A B m) (q : Q) (w : List A) :
    (MultiOutSeq.ulift.{u} T).auto.runFrom (ULift.up q) w =
      (T.auto.runFrom q w).map ULift.up := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [SeqAutomaton.runFrom_cons, SeqAutomaton.runFrom_cons]
    have hstep : (MultiOutSeq.ulift.{u} T).auto.step (ULift.up q) a =
        (T.auto.step q a).map ULift.up := rfl
    rw [hstep]
    cases hs : T.auto.step q a with
    | none => rfl
    | some q' =>
      simp only [Option.map_some]
      exact ih q'

private theorem ulift_step_hom.{u, uQ, uA, uB} {Q : Type uQ} {A : Type uA} {B : Type uB} {m : ℕ}
    (T : MultiOutSeq Q A B m) (p : ULift.{u} Q) (a : A)
    (q : ULift.{u} Q) (h : (MultiOutSeq.ulift.{u} T).auto.step p a = some q) :
    T.auto.step p.down a = some q.down := by
  simp only [MultiOutSeq.ulift] at h
  cases hs : T.auto.step p.down a with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs, Option.map_some, Option.some.injEq] at h
    rw [← h]

theorem MultiOutSeq.ulift_lang.{u, uQ, uA, uB} {Q : Type uQ} {A : Type uA} {B : Type uB} {m : ℕ}
    (T : MultiOutSeq Q A B m) :
    (MultiOutSeq.ulift.{u} T).auto.lang = T.auto.lang := by
  ext w
  simp only [SeqAutomaton.mem_lang_iff]
  change (∃ p, (MultiOutSeq.ulift.{u} T).auto.runFrom (ULift.up T.auto.start) w = some p ∧
      T.auto.accept p.down = true) ↔ _
  rw [ulift_runFrom.{u}]
  constructor
  · rintro ⟨p, hr, ha⟩
    cases hr0 : T.auto.runFrom T.auto.start w with
    | none => rw [hr0] at hr; cases hr
    | some q' =>
      rw [hr0, Option.map_some, Option.some.injEq] at hr; subst hr
      exact ⟨q', rfl, ha⟩
  · rintro ⟨q', hr0, ha0⟩
    exact ⟨ULift.up q', by rw [hr0, Option.map_some], ha0⟩

theorem MultiOutSeq.ulift_relDistVal_le_iff.{u, uQ, uA, uB} {Q : Type uQ} {A : Type uA}
    {B : Type uB} {m : ℕ} [DecidableEq B] (d : EditMetric)
    (T : MultiOutSeq Q A B m) (k : ℕ) :
    (MultiOutSeq.ulift.{u} T).relDistVal d ≤ k ↔ T.relDistVal d ≤ k := by
  rw [relDistVal_le_nat_iff, relDistVal_le_nat_iff]
  have hlang : (MultiOutSeq.ulift.{u} T).auto.lang = T.auto.lang :=
    MultiOutSeq.ulift_lang.{u} T
  constructor <;> intro h w hw
  · have hw' : w ∈ (MultiOutSeq.ulift.{u} T).auto.lang := hlang.symm ▸ hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := h w hw'
    have he0 := seqAuto_hom_eval ULift.down rfl (ulift_step_hom.{u} T) (fun _ ha ↦ ha)
      T.out0 T.fin0 hw'
    have hei := seqAuto_hom_eval ULift.down rfl (ulift_step_hom.{u} T) (fun _ ha ↦ ha)
      (T.outT i) (T.finT i) hw'
    exact ⟨i, v₀, vᵢ, he0.symm.trans h0, hei.symm.trans hi, hdist⟩
  · have hw' : w ∈ T.auto.lang := hlang ▸ hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := h w hw'
    have he0 := seqAuto_hom_eval ULift.down rfl (ulift_step_hom.{u} T) (fun _ ha ↦ ha)
      T.out0 T.fin0 hw
    have hei := seqAuto_hom_eval ULift.down rfl (ulift_step_hom.{u} T) (fun _ ha ↦ ha)
      (T.outT i) (T.finT i) hw
    exact ⟨i, v₀, vᵢ, he0.trans h0, hei.trans hi, hdist⟩

/-- Computable product DFA recognizing all words NOT accepted by any `boundedLagNFA` for target
indices in `goodIdxs` (with uniform prefix-lag bound `maxLag`). -/
def uncoveredDFA [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (T : MultiOutSeq Q A B m)
    (goodIdxs : List (Fin m)) (maxLag : ℕ) :
    TotalDFA (Fin goodIdxs.length → Finset (BoundedLagState Q B maxLag k)) A where
  start idx :=
    (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
      maxLag k).toDFA.start
  step f a idx :=
    (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
      maxLag k).toDFA.step (f idx) a
  accept f := decide (∀ idx : Fin goodIdxs.length,
    (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
      maxLag k).toDFA.accept (f idx) = false)

private theorem uncoveredDFA_evalFrom [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (T : MultiOutSeq Q A B m)
    (goodIdxs : List (Fin m)) (maxLag : ℕ)
    (f : Fin goodIdxs.length → Finset (BoundedLagState Q B maxLag k))
    (w : List A) (idx : Fin goodIdxs.length) :
    (uncoveredDFA d k T goodIdxs maxLag).evalFrom f w idx =
      (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
        maxLag k).toDFA.evalFrom (f idx) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => exact ih _

theorem uncoveredDFA_lang [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (T : MultiOutSeq Q A B m)
    (goodIdxs : List (Fin m)) (maxLag : ℕ) (w : List A) :
    w ∈ (uncoveredDFA d k T goodIdxs maxLag).lang ↔
      ∀ idx : Fin goodIdxs.length,
        w ∉ (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
          maxLag k).lang := by
  simp only [TotalDFA.mem_lang_iff]
  change decide (∀ idx : Fin goodIdxs.length,
    (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
      maxLag k).toDFA.accept ((uncoveredDFA d k T goodIdxs maxLag).evalFrom
        (uncoveredDFA d k T goodIdxs maxLag).start w idx) = false) = true ↔ _
  rw [decide_eq_true_eq]
  constructor <;> intro h idx
  · have hi := h idx
    rw [uncoveredDFA_evalFrom] at hi
    dsimp only [uncoveredDFA] at hi
    rw [← RealTimeNFA.toDFA_lang]
    intro hmem
    change (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0 (T.finT goodIdxs[idx])
      maxLag k).toDFA.accept _ = true at hmem
    rw [hmem] at hi; cases hi
  · rw [uncoveredDFA_evalFrom]
    have hnot : w ∉ (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0
        (T.finT goodIdxs[idx]) maxLag k).toDFA.lang := by
      rw [RealTimeNFA.toDFA_lang]; exact h idx
    cases ha : (boundedLagNFA d T.auto T.out0 (T.outT goodIdxs[idx]) T.fin0
        (T.finT goodIdxs[idx]) maxLag k).toDFA.accept _ with
    | false => rfl
    | true => exact absurd ha hnot

end MultiOutOps

/-! ### Recursive `k`-finiteness decision procedure (`lem:kclosemult`, `main.tex:679-681`) -/

section KCloseness

private theorem multiOut_relDistVal_le_iff_pathRestrict {Q A B : Type*} {m : ℕ}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [DecidableEq B]
    (d : EditMetric) (T : MultiOutSeq Q A B m) (k : ℕ) :
    T.relDistVal d ≤ k ↔
      ∀ edges ∈ condPaths T.auto, (T.pathRestrict edges).relDistVal d ≤ k := by
  simp only [MultiOutSeq.relDistVal_le_nat_iff]
  constructor
  · intro h edges hedges w hw
    have hwT : w ∈ T.auto.lang := by
      rw [lang_eq_biUnion_pathAuto T.auto]; exact Set.mem_biUnion hedges hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := h w hwT
    have he0 := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
      (pathAuto_accept_hom T.auto edges) T.out0 T.fin0 hw
    have hei := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
      (pathAuto_accept_hom T.auto edges) (T.outT i) (T.finT i) hw
    exact ⟨i, v₀, vᵢ, he0.trans h0, hei.trans hi, hdist⟩
  · intro h w hw
    rw [lang_eq_biUnion_pathAuto T.auto] at hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨edges, hedges, hwπ⟩ := hw
    obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := h edges hedges w hwπ
    have he0 := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
      (pathAuto_accept_hom T.auto edges) T.out0 T.fin0 hwπ
    have hei := seqAuto_hom_eval Subtype.val rfl (pathAuto_step_hom T.auto edges)
      (pathAuto_accept_hom T.auto edges) (T.outT i) (T.finT i) hwπ
    exact ⟨i, v₀, vᵢ, he0.symm.trans h0, hei.symm.trans hi, hdist⟩

/-- Universe-uniform computable recursive decision procedure testing `T.relDistVal d ≤ k` by
strong recursion on the number `m` of target components. On each SCC condensation path `edges`,
every conjugate target component `i ∈ goodIdxs` has exact regular `k`-closeness language
recognized by `boundedLagNFA`; removing their union via `uncoveredDFA` leaves strictly fewer
remaining targets `badIdxs.length < m`. -/
def decideMultiOutLeCore.{uQ, uA, uB} {A : Type uA} {B : Type uB}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (m : ℕ) :
    ∀ {Q : Type (max uQ uB)} [Fintype Q] [DecidableEq Q], MultiOutSeq Q A B m → Bool :=
  Nat.lt_wfRel.wf.fix (C := fun m ↦ ∀ {Q : Type (max uQ uB)} [Fintype Q] [DecidableEq Q],
      MultiOutSeq Q A B m → Bool)
    (fun m rec {Q} _ _ T ↦
      if decideMultiOutFinite T = true then
        decide (∀ edges ∈ condPaths T.auto,
          let Tπ := T.pathRestrict edges
          let isGood (i : Fin m) : Bool :=
            (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).decideAllSCCsConjugate
          let goodIdxs := (List.finRange m).filter isGood
          let badIdxs := (List.finRange m).filter fun i ↦ !isGood i
          if hlt : badIdxs.length < m then
            let maxLag := (Finset.univ : Finset (Fin m)).sup fun i ↦
              Fintype.card {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} *
                (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).maxEdgeOutLen
            let D := uncoveredDFA d k Tπ goodIdxs maxLag
            let T' := (Tπ.restrictByDFA D).selectTargets badIdxs
            have : DecidableEq (BoundedLagState
                {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k) := inferInstance
            have : DecidableEq (Finset (BoundedLagState
                {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
            have : DecidableEq (Fin goodIdxs.length → Finset (BoundedLagState
                {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
            rec badIdxs.length hlt T' = true
          else false)
      else false) m

theorem decideMultiOutLeCore_eq_true_iff.{uQ, uA, uB} {A : Type uA} {B : Type uB}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (m : ℕ) :
    ∀ {Q : Type (max uQ uB)} [Fintype Q] [DecidableEq Q] (T : MultiOutSeq Q A B m),
      decideMultiOutLeCore.{uQ, uA, uB} d k m T = true ↔ T.relDistVal d ≤ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Q _ _ T
    conv_lhs => rw [decideMultiOutLeCore, WellFounded.fix_eq]
    change (if decideMultiOutFinite T = true then
      decide (∀ edges ∈ condPaths T.auto,
        let Tπ := T.pathRestrict edges
        let isGood (i : Fin m) : Bool :=
          (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).decideAllSCCsConjugate
        let goodIdxs := (List.finRange m).filter isGood
        let badIdxs := (List.finRange m).filter fun i ↦ !isGood i
        if _hlt : badIdxs.length < m then
          let maxLag := (Finset.univ : Finset (Fin m)).sup fun i ↦
            Fintype.card {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} *
              (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).maxEdgeOutLen
          let D := uncoveredDFA d k Tπ goodIdxs maxLag
          let T' := (Tπ.restrictByDFA D).selectTargets badIdxs
          have : DecidableEq (BoundedLagState
              {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k) := inferInstance
          have : DecidableEq (Finset (BoundedLagState
              {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
          have : DecidableEq (Fin goodIdxs.length → Finset (BoundedLagState
              {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
          decideMultiOutLeCore.{uQ, uA, uB} d k badIdxs.length T' = true
        else false)
      else false) = true ↔ T.relDistVal d ≤ k
    by_cases hfin : decideMultiOutFinite T = true
    · simp only [hfin, ↓reduceIte, decide_eq_true_eq]
      rw [multiOut_relDistVal_le_iff_pathRestrict d T k]
      have hfin_cond : ∀ edges ∈ condPaths T.auto, ∃ i : Fin m,
          (pairedSeqGraph (T.pathRestrict edges).auto (T.pathRestrict edges).out0
            ((T.pathRestrict edges).outT i)).decideAllSCCsConjugate = true := by
        intro edges hedges
        have hlt : T.relDistVal d < ⊤ := (decideMultiOutFinite_eq_true_iff d T).mp hfin
        obtain ⟨i, hi⟩ := (claim_distclaim d T).mp hlt edges hedges
        have htrim := pathAuto_isTrim T.auto edges ((mem_condPaths_iff T.auto edges).mp hedges)
        exact ⟨i, (decidePairedSeqDistFinite_eq_true_iff d
          (pathAuto T.auto edges) htrim _ _ _ _).mpr hi⟩
      constructor <;> intro hall edges hedges
      · have hstep := hall edges hedges
        set Tπ := T.pathRestrict edges
        let isGood (i : Fin m) : Bool :=
          (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).decideAllSCCsConjugate
        set goodIdxs := (List.finRange m).filter isGood
        set badIdxs := (List.finRange m).filter fun i ↦ !isGood i
        obtain ⟨i₀, hi₀⟩ := hfin_cond edges hedges
        have hlt : badIdxs.length < m := by
          have hmem : i₀ ∈ List.finRange m := List.mem_finRange i₀
          have hfalse : (!isGood i₀) = false := by
            dsimp only [isGood, Tπ]; rw [hi₀]; rfl
          have hlen := List.length_filter_lt_length_iff_exists (l := List.finRange m)
            (p := fun i ↦ !isGood i)
          rw [List.length_finRange] at hlen
          exact hlen.mpr ⟨i₀, hmem, by rw [hfalse]; exact Bool.false_ne_true⟩
        simp only [hlt, ↓reduceDIte] at hstep
        set maxLag := (Finset.univ : Finset (Fin m)).sup fun i ↦
          Fintype.card {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} *
            (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).maxEdgeOutLen
        set D := uncoveredDFA d k Tπ goodIdxs maxLag
        set T' := (Tπ.restrictByDFA D).selectTargets badIdxs
        let _ : DecidableEq (BoundedLagState
            {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k) := inferInstance
        let _ : DecidableEq (Finset (BoundedLagState
            {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
        let _ : DecidableEq (Fin goodIdxs.length → Finset (BoundedLagState
            {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
        have hT' : T'.relDistVal d ≤ k := (ih badIdxs.length hlt T').mp (by convert hstep)
        rw [MultiOutSeq.relDistVal_le_nat_iff] at hT' ⊢
        intro w hwπ
        by_cases hwD : w ∈ D.lang
        · have hwT' : w ∈ T'.auto.lang := by
            change w ∈ (Tπ.restrictByDFA D).auto.lang
            rw [MultiOutSeq.restrictByDFA_lang]; exact ⟨hwπ, hwD⟩
          obtain ⟨j, v₀, vⱼ, h0, hj, hdist⟩ := hT' w hwT'
          have he0 := seqAuto_hom_eval Prod.fst rfl (restrictByDFA_step_hom Tπ D)
            (restrictByDFA_accept_hom Tπ D) Tπ.out0 Tπ.fin0 hwT'
          have hej := seqAuto_hom_eval Prod.fst rfl (restrictByDFA_step_hom Tπ D)
            (restrictByDFA_accept_hom Tπ D) (Tπ.outT badIdxs[j]) (Tπ.finT badIdxs[j]) hwT'
          exact ⟨badIdxs[j], v₀, vⱼ, he0.symm.trans h0, hej.symm.trans hj, hdist⟩
        · rw [uncoveredDFA_lang] at hwD
          push Not at hwD
          obtain ⟨idx, hmemN⟩ := hwD
          obtain ⟨v₀, vᵢ, h0, hi, hdist⟩ := boundedLagNFA_sound d Tπ.auto Tπ.out0
            (Tπ.outT goodIdxs[idx]) Tπ.fin0 (Tπ.finT goodIdxs[idx]) maxLag k hmemN
          exact ⟨goodIdxs[idx], v₀, vᵢ, h0, hi, hdist⟩
      · have hπ := hall edges hedges
        set Tπ := T.pathRestrict edges
        let isGood (i : Fin m) : Bool :=
          (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).decideAllSCCsConjugate
        set goodIdxs := (List.finRange m).filter isGood
        set badIdxs := (List.finRange m).filter fun i ↦ !isGood i
        obtain ⟨i₀, hi₀⟩ := hfin_cond edges hedges
        have hlt : badIdxs.length < m := by
          have hmem : i₀ ∈ List.finRange m := List.mem_finRange i₀
          have hfalse : (!isGood i₀) = false := by
            dsimp only [isGood, Tπ]; rw [hi₀]; rfl
          have hlen := List.length_filter_lt_length_iff_exists (l := List.finRange m)
            (p := fun i ↦ !isGood i)
          rw [List.length_finRange] at hlen
          exact hlen.mpr ⟨i₀, hmem, by rw [hfalse]; exact Bool.false_ne_true⟩
        simp only [hlt, ↓reduceDIte]
        set maxLag := (Finset.univ : Finset (Fin m)).sup fun i ↦
          Fintype.card {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} *
            (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).maxEdgeOutLen
        set D := uncoveredDFA d k Tπ goodIdxs maxLag
        set T' := (Tπ.restrictByDFA D).selectTargets badIdxs
        let _ : DecidableEq (BoundedLagState
            {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k) := inferInstance
        let _ : DecidableEq (Finset (BoundedLagState
            {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
        let _ : DecidableEq (Fin goodIdxs.length → Finset (BoundedLagState
            {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} B maxLag k)) := inferInstance
        suffices hgoal : T'.relDistVal d ≤ k by
          have htrue := (ih badIdxs.length hlt T').mpr hgoal
          convert htrue
        rw [MultiOutSeq.relDistVal_le_nat_iff]
        rw [MultiOutSeq.relDistVal_le_nat_iff] at hπ
        intro w hwT'
        have hwRD : w ∈ Tπ.auto.lang ∧ w ∈ D.lang := by
          have h1 : w ∈ (Tπ.restrictByDFA D).auto.lang := hwT'
          rwa [MultiOutSeq.restrictByDFA_lang] at h1
        obtain ⟨i, v₀, vᵢ, h0, hi, hdist⟩ := hπ w hwRD.1
        -- `i` cannot belong to `goodIdxs` because `w ∈ D.lang` excludes all exact bounded-lag NFAs
        have hnot_good : isGood i = false := by
          by_contra hg
          have hgt : isGood i = true := by cases h : isGood i <;> simp [h] at hg ⊢
          have himem : i ∈ goodIdxs := List.mem_filter.mpr ⟨List.mem_finRange i, hgt⟩
          obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp himem
          have hnotN := (uncoveredDFA_lang d k Tπ goodIdxs maxLag w).mp hwRD.2 ⟨idx, hidx⟩
          have hconj : (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).AllLoopsConjugate :=
            (PairedGraph.decideAllSCCsConjugate_eq_true_iff _).mp hgt
          have hlag_le : Fintype.card {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} *
              (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT i)).maxEdgeOutLen ≤ maxLag :=
            Finset.le_sup (f := fun j : Fin m ↦
              Fintype.card {q : Q // q ∈ pathSCCs T.auto T.auto.start edges} *
                (pairedSeqGraph Tπ.auto Tπ.out0 (Tπ.outT j)).maxEdgeOutLen) (Finset.mem_univ i)
          have hlag : ∀ (w' : List A) (q' : {q : Q // q ∈ pathSCCs T.auto T.auto.start edges})
              (U' V' : List B),
              (Tπ.auto.withOutputs Tπ.out0 Tπ.fin0).runFrom Tπ.auto.start w' = some (q', U') →
              (Tπ.auto.withOutputs (Tπ.outT i) (Tπ.finT i)).runFrom Tπ.auto.start w' =
                some (q', V') →
              U'.length ≤ V'.length + maxLag ∧ V'.length ≤ U'.length + maxLag := by
            intro w' q' U' V' hr0 hr1
            have hb := prefix_lag_bound_of_allLoopsConjugate Tπ.auto Tπ.out0 (Tπ.outT i)
              Tπ.fin0 (Tπ.finT i) hconj w' q' U' V' hr0 hr1
            omega
          have hlangN := boundedLagNFA_lang d Tπ.auto Tπ.out0 (Tπ.outT i) Tπ.fin0 (Tπ.finT i)
            maxLag k hlag
          have hmemN : w ∈ (boundedLagNFA d Tπ.auto Tπ.out0 (Tπ.outT i) Tπ.fin0 (Tπ.finT i)
              maxLag k).lang := by
            rw [hlangN]; exact ⟨v₀, vᵢ, h0, hi, hdist⟩
          rw [← hidx_eq] at hmemN
          exact hnotN hmemN
        have hbad_mem : i ∈ badIdxs :=
          List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hnot_good]⟩
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hbad_mem
        have he0 := seqAuto_hom_eval Prod.fst rfl (restrictByDFA_step_hom Tπ D)
          (restrictByDFA_accept_hom Tπ D) Tπ.out0 Tπ.fin0 hwT'
        have hei := seqAuto_hom_eval Prod.fst rfl (restrictByDFA_step_hom Tπ D)
          (restrictByDFA_accept_hom Tπ D) (Tπ.outT badIdxs[j]) (Tπ.finT badIdxs[j]) hwT'
        refine ⟨⟨j, hj_lt⟩, v₀, vᵢ, he0.trans h0, ?_, hdist⟩
        have hj_eval : (Tπ.tgtTrans badIdxs[j]).eval w = some vᵢ := by
          simpa [hj_eq] using hi
        exact hei.trans hj_eval
    · simp only [hfin, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hle
      have hlt : T.relDistVal d < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top k)
      exact hfin ((decideMultiOutFinite_eq_true_iff d T).mpr hlt)

/-- Computable decision procedure testing `T.relDistVal d ≤ k` for any universe-polymorphic
`MultiOutSeq`. -/
def decideMultiOutLe.{uQ, uA, uB} {Q : Type uQ} {A : Type uA} {B : Type uB}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {m : ℕ} (d : EditMetric) (k : ℕ) (T : MultiOutSeq Q A B m) : Bool :=
  decideMultiOutLeCore.{uQ, uA, uB} d k m (MultiOutSeq.ulift.{uB} T)

theorem decideMultiOutLe_eq_true_iff.{uQ, uA, uB} {Q : Type uQ} {A : Type uA} {B : Type uB}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {m : ℕ} (d : EditMetric) (k : ℕ) (T : MultiOutSeq Q A B m) :
    decideMultiOutLe d k T = true ↔ T.relDistVal d ≤ k := by
  rw [decideMultiOutLe, decideMultiOutLeCore_eq_true_iff,
    MultiOutSeq.ulift_relDistVal_le_iff.{uB}]

/-- **Lemma `lem:kclosemult`** (`main.tex:679-681`): computable decision procedure checking whether
the relative distance $\overrightarrow{d}(D_0, R)$ between a sequential transducer `D0` and a
multi-sequential transducer `R` is at most `k` for any metric `d ∈ {d_lcs, d_l, d_dl}`. -/
def decideRelDistLe {Q₀ Q A B : Type*}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) : Bool :=
  seqSubsetMultiDecide D0 R &&
  decide (∀ mask : Fin R.components.length → Bool, (∃ i, mask i = true) →
    decideMultiOutLe d k (partitionProd D0 R.components mask) = true)

theorem decideRelDistLe_eq_true_iff {Q₀ Q A B : Type*}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (k : ℕ) (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) :
    decideRelDistLe d k D0 R = true ↔ relDist (wordDist d) D0.eval R.rel ≤ k := by
  rw [decideRelDistLe, Bool.and_eq_true, seqSubsetMultiDecide_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, hall⟩
    rw [relDist_eq_sup_partition d D0 R hsub]
    refine iSup₂_le fun mask hne ↦ ?_
    exact (partitionProd_relDistVal_le_iff d D0 R mask k).mp
      ((decideMultiOutLe_eq_true_iff d k _).mp (hall mask hne))
  · intro hle
    have hsub : relDom D0.rel ⊆ relDom R.rel := fun w ⟨v₀, hv₀⟩ ↦
      let ⟨v', hv', _⟩ := relDist_le_nat_iff.mp hle w v₀ hv₀
      ⟨v', hv'⟩
    refine ⟨hsub, fun mask hne ↦ ?_⟩
    rw [decideMultiOutLe_eq_true_iff, partitionProd_relDistVal_le_iff]
    rw [relDist_eq_sup_partition d D0 R hsub] at hle
    exact (le_iSup₂ (f := fun (m' : Fin R.components.length → Bool) (_ : ∃ i, m' i = true) ↦
      relDist (wordDist d) (restrictPartialFun D0.eval (partitionClass D0 R.components m'))
        R.rel) mask hne).trans hle

end KCloseness

/-! ### Computable exponential-binary search and Theorem `th:relativeDist` (`main.tex:483-485`) -/

section ComputeRelativeDist

/-- Purely computable exponential-and-binary search avoiding any `noncomputable` `ℕ∞` data
argument, matching Proposition `prop:disttoclose` (`main.tex:479`). -/
def expBinarySearchDec (isFin : Bool) (isLe : ℕ → Bool)
    (hBound : isFin = true → ∃ n : ℕ, isLe (2 ^ n) = true) : Option ℕ :=
  if h : isFin = true then
    if isLe 0 = true then some 0
    else
      let e := Nat.find (hBound h)
      some (binarySearchAux isLe (2 ^ e) (2 ^ (e - 1)) (2 ^ e))
  else none

theorem optionToENat_expBinarySearchDec (val : ℕ∞) (isFin : Bool) (isLe : ℕ → Bool)
    (hFin : isFin = true ↔ val < ⊤) (hLe : ∀ k, isLe k = true ↔ val ≤ k)
    (hBound : isFin = true → ∃ n : ℕ, isLe (2 ^ n) = true) :
    optionToENat (expBinarySearchDec isFin isLe hBound) = val := by
  have heq : expBinarySearchDec isFin isLe hBound = expBinarySearch val isFin isLe hFin hLe := by
    unfold expBinarySearchDec
    split_ifs with h1 h2
    · exact (expBinarySearch_eq_zero val isFin isLe hFin hLe h1 h2).symm
    · exact (expBinarySearch_eq_binarySearchAux val isFin isLe hFin hLe h1 h2 (hBound h1)).symm
    · exact (expBinarySearch_eq_none val isFin isLe hFin hLe h1).symm
  rw [heq]
  exact optionToENat_expBinarySearch val isFin isLe hFin hLe

/-- **Theorem `th:relativeDist`** (`main.tex:483-485`): computable procedure returning the exact
relative distance $\overrightarrow{d}(D_0, R)$ (as `Option ℕ`, where `none` denotes $\infty$) for
any sequential transducer `D0`, multi-sequential transducer `R`, and metric
`d ∈ {d_lcs, d_l, d_dl}`. -/
def computeRelDist {Q₀ Q A B : Type*}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) : Option ℕ :=
  expBinarySearchDec (decideRelDistFinite D0 R) (fun k ↦ decideRelDistLe d k D0 R) fun hfin ↦ by
    have hlt : relDist (wordDist d) D0.eval R.rel < ⊤ :=
      (decideRelDistFinite_eq_true_iff d D0 R).mp hfin
    obtain ⟨k, hk⟩ := relDist_lt_top_iff.mp hlt
    refine ⟨k, (decideRelDistLe_eq_true_iff d (2 ^ k) D0 R).mpr ?_⟩
    exact hk.trans (Nat.cast_le.mpr (Nat.le_of_lt Nat.lt_two_pow_self))

/-- Exactness of `computeRelDist` (**Theorem `th:relativeDist`**, `main.tex:483-485`). -/
theorem optionToENat_computeRelDist {Q₀ Q A B : Type*}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (d : EditMetric) (D0 : SeqTransducer Q₀ A B) (R : MultiSeqTransducer Q A B) :
    optionToENat (computeRelDist d D0 R) = relDist (wordDist d) D0.eval R.rel :=
  optionToENat_expBinarySearchDec (relDist (wordDist d) D0.eval R.rel)
    (decideRelDistFinite D0 R) (fun k ↦ decideRelDistLe d k D0 R)
    (decideRelDistFinite_eq_true_iff d D0 R)
    (fun k ↦ decideRelDistLe_eq_true_iff d k D0 R) _

end ComputeRelativeDist

end Papers.arxiv_2605_06269
