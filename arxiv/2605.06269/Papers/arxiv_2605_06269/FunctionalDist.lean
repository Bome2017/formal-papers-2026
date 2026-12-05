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

public import Papers.arxiv_2605_06269.SCCPotential
public import Papers.arxiv_2605_06269.Transducers
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# Bounded Edit Distance of Functional and Paired Sequential Transducers

This module formalizes Proposition `prop:levboundconj` (`main.tex:296-298`) characterizing finite
edit distance between functional real-time transducers in terms of domain equality and loop-output
conjugacy in their trim Cartesian product, along with a computable decision procedure and a direct
specialization to paired sequential transducers sharing a trim underlying automaton.

## Main definitions

* `Papers.arxiv_2605_06269.prodTrimStates`, `Papers.arxiv_2605_06269.trimProdGraph`: trim
  Cartesian product of two real-time transducers as a `PairedGraph`.
* `Papers.arxiv_2605_06269.ProdTrimLoopsConjugate`: every loop in the trim Cartesian product
  generates conjugate paired outputs.
* `Papers.arxiv_2605_06269.decideFunctionalDistFinite`: computable finiteness test for edit
  distance of functional real-time transducers.
* `Papers.arxiv_2605_06269.SeqAutomaton.withOutputs`,
  `Papers.arxiv_2605_06269.pairedSeqGraph`: sequential transducers sharing an underlying
  `SeqAutomaton`.

## Main results

* `Papers.arxiv_2605_06269.prop_levboundconj`: Proposition `prop:levboundconj`
  (`main.tex:296-298`).
* `Papers.arxiv_2605_06269.decideFunctionalDistFinite_eq_true_iff`: exact correctness of
  `decideFunctionalDistFinite`.
* `Papers.arxiv_2605_06269.pairedSeq_dist_finite_iff`,
  `Papers.arxiv_2605_06269.decidePairedSeqDistFinite_eq_true_iff`: finiteness characterization
  and decision procedure for paired sequential transducers.
-/

public section

namespace Papers.arxiv_2605_06269

section PropLevBoundConj

variable {Q₁ Q₂ Q A B : Type*}

/-- Trim states of the Cartesian product `T.prod S` of two real-time transducers. -/
def prodTrimStates [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype A]
    (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B) : Finset (Q₁ × Q₂) :=
  let P := (T.prod S).underlying
  let edge : (Q₁ × Q₂) → (Q₁ × Q₂) → Bool := fun p q ↦ decide (∃ a : A, P.step p a q = true)
  let initSet : Finset (Q₁ × Q₂) := Finset.univ.filter fun p ↦ P.init p
  let accSet : Finset (Q₁ × Q₂) := Finset.univ.filter fun p ↦ P.accept p
  reachableSet edge initSet ∩ reachableSet (fun p q ↦ edge q p) accSet

/-- A state `p` of `T.prod S` is trim iff it lies on some accepting run of `T.prod S`. -/
theorem mem_prodTrimStates_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B) (p : Q₁ × Q₂) :
    p ∈ prodTrimStates T S ↔
      (∃ q₀ w₁ qs₁, (T.prod S).underlying.init q₀ = true ∧
        (T.prod S).underlying.IsRunFrom q₀ w₁ qs₁ ∧ pathEnd q₀ qs₁ = p) ∧
      (∃ w₂ qs₂, (T.prod S).underlying.IsRunFrom p w₂ qs₂ ∧
        (T.prod S).underlying.accept (pathEnd p qs₂) = true) := by
  let P := (T.prod S).underlying
  let edge : (Q₁ × Q₂) → (Q₁ × Q₂) → Bool := fun x y ↦ decide (∃ a : A, P.step x a y = true)
  have hgw_iff : ∀ x y n, GraphWalk edge x y n ↔
      ∃ w qs, w.length = n ∧ P.IsRunFrom x w qs ∧ pathEnd x qs = y := by
    intro x y n
    constructor
    · intro h
      induction h with
      | nil r => exact ⟨[], [], rfl, trivial, rfl⟩
      | cons he _ ih =>
        obtain ⟨w, qs, hlen, hr, hend⟩ := ih
        simp only [edge, decide_eq_true_eq] at he
        obtain ⟨a, ha⟩ := he
        exact ⟨a :: w, _ :: qs, by simp [hlen], ⟨ha, hr⟩, hend⟩
    · rintro ⟨w, qs, hlen, hr, hend⟩
      induction w generalizing x qs n with
      | nil =>
        cases qs with
        | nil => cases hlen; cases hend; exact .nil x
        | cons _ _ => exact hr.elim
      | cons a w ih =>
        cases qs with
        | nil => exact hr.elim
        | cons r qs =>
          cases hlen
          exact .cons (by simp only [edge, decide_eq_true_eq]; exact ⟨a, hr.1⟩)
            (ih (x := r) (qs := qs) (n := w.length) rfl hr.2 hend)
  simp only [prodTrimStates, Finset.mem_inter, mem_reachableSet_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨q₀, hq₀, n₁, hg₁⟩, ⟨qf, hqf, n₂, hg₂⟩⟩
    obtain ⟨w₁, qs₁, _, hr₁, he₁⟩ := (hgw_iff q₀ p n₁).mp hg₁
    obtain ⟨w₂, qs₂, _, hr₂, he₂⟩ := (hgw_iff p qf n₂).mp hg₂.reverse
    exact ⟨⟨q₀, w₁, qs₁, hq₀, hr₁, he₁⟩, ⟨w₂, qs₂, hr₂, he₂.symm ▸ hqf⟩⟩
  · rintro ⟨⟨q₀, w₁, qs₁, hq₀, hr₁, he₁⟩, ⟨w₂, qs₂, hr₂, hacc⟩⟩
    refine ⟨⟨q₀, hq₀, w₁.length, (hgw_iff q₀ p w₁.length).mpr ⟨w₁, qs₁, rfl, hr₁, he₁⟩⟩,
      ⟨pathEnd p qs₂, hacc, w₂.length,
        ((hgw_iff p (pathEnd p qs₂) w₂.length).mpr ⟨w₂, qs₂, rfl, hr₂, rfl⟩).reverse⟩⟩

/-- `PairedGraph` on the trim states of `T.prod S`. -/
def trimProdGraph [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype A]
    (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B) :
    PairedGraph {p : Q₁ × Q₂ // p ∈ prodTrimStates T S} A B where
  edge p a q := T.step p.1.1 a q.1.1 && S.step p.1.2 a q.1.2
  outL p a q := T.out p.1.1 a q.1.1
  outR p a q := S.out p.1.2 a q.1.2

private theorem prod_isRunFrom_iff (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B)
    (p : Q₁ × Q₂) (w : List A) (qs : List (Q₁ × Q₂)) :
    (T.prod S).underlying.IsRunFrom p w qs ↔
      T.underlying.IsRunFrom p.1 w (qs.map Prod.fst) ∧
      S.underlying.IsRunFrom p.2 w (qs.map Prod.snd) := by
  induction w generalizing p qs with
  | nil => cases qs <;> simp
  | cons a w ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      change ((T.step p.1 a q.1 && S.step p.2 a q.2) = true ∧
          (T.prod S).underlying.IsRunFrom q w qs) ↔
        (T.step p.1 a q.1 = true ∧ T.underlying.IsRunFrom q.1 w (qs.map Prod.fst)) ∧
        (S.step p.2 a q.2 = true ∧ S.underlying.IsRunFrom q.2 w (qs.map Prod.snd))
      rw [Bool.and_eq_true, ih]
      tauto

private theorem pathEnd_map_fst (p : Q₁ × Q₂) (qs : List (Q₁ × Q₂)) :
    pathEnd p.1 (qs.map Prod.fst) = (pathEnd p qs).1 := by
  induction qs generalizing p with | nil => rfl | cons q qs ih => exact ih q

private theorem pathEnd_map_snd (p : Q₁ × Q₂) (qs : List (Q₁ × Q₂)) :
    pathEnd p.2 (qs.map Prod.snd) = (pathEnd p qs).2 := by
  induction qs generalizing p with | nil => rfl | cons q qs ih => exact ih q

private theorem runOut_repeat (T : RealTimeTransducer Q A B) {p : Q} {w : List A} {qs : List Q}
    (hr : T.underlying.IsRunFrom p w qs) (he : pathEnd p qs = p) (k : ℕ) :
    T.underlying.IsRunFrom p (wordPow w k) (wordPow qs k) ∧
    pathEnd p (wordPow qs k) = p ∧
    T.runOut p (wordPow w k) (wordPow qs k) = wordPow (T.runOut p w qs) k := by
  induction k with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hrk, hek, houtk⟩ := ih
    have hlen := T.underlying.isRunFrom_length hr
    refine ⟨(T.underlying.isRunFrom_append hlen).mpr ⟨hr, by rw [he]; exact hrk⟩, ?_, ?_⟩
    · rw [wordPow_succ, pathEnd_append, he, hek]
    · rw [wordPow_succ, wordPow_succ, T.runOut_append hlen, he, houtk, wordPow_succ]

/-- Every pair of output words generated by a loop in the trim Cartesian product of `T` and `S`
is conjugate. -/
@[expose] def ProdTrimLoopsConjugate [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B) : Prop :=
  ∀ (p : Q₁ × Q₂), p ∈ prodTrimStates T S → ∀ (w : List A) (qs : List (Q₁ × Q₂)),
    (T.prod S).underlying.IsRunFrom p w qs → pathEnd p qs = p →
    WordConjugate (T.runOut p.1 w (qs.map Prod.fst)) (S.runOut p.2 w (qs.map Prod.snd))

theorem prodTrimLoopsConjugate_iff_trimProdGraph [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
    [DecidableEq Q₂] [Fintype A] (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B) :
    ProdTrimLoopsConjugate T S ↔ (trimProdGraph T S).AllLoopsConjugate := by
  have hlift : ∀ (p : {x : Q₁ × Q₂ // x ∈ prodTrimStates T S}) (w : List A)
      (qs : List {x : Q₁ × Q₂ // x ∈ prodTrimStates T S}),
      ((trimProdGraph T S).IsWalk p w qs ↔
        (T.prod S).underlying.IsRunFrom p.1 w (qs.map Subtype.val)) ∧
      ((trimProdGraph T S).walkOutL p w qs = T.runOut p.1.1 w ((qs.map Subtype.val).map Prod.fst)) ∧
      ((trimProdGraph T S).walkOutR p w qs = S.runOut p.1.2 w ((qs.map Subtype.val).map Prod.snd)) ∧
      (pathEnd p qs).1 = pathEnd p.1 (qs.map Subtype.val) := by
    intro p w qs
    induction w generalizing p qs with
    | nil =>
      cases qs with
      | nil => exact ⟨by simp, rfl, rfl, rfl⟩
      | cons q qs =>
        refine ⟨by simp, rfl, rfl, ?_⟩
        induction qs generalizing q with
        | nil => rfl
        | cons r qs ihq => exact ihq r
    | cons a w ih =>
      cases qs with
      | nil => exact ⟨by simp, rfl, rfl, rfl⟩
      | cons q qs =>
        obtain ⟨h1, h2, h3, h4⟩ := ih q qs
        refine ⟨?_, ?_, ?_, h4⟩
        · change (T.step p.1.1 a q.1.1 && S.step p.1.2 a q.1.2) = true ∧
              (trimProdGraph T S).IsWalk q w qs ↔
            (T.step p.1.1 a q.1.1 && S.step p.1.2 a q.1.2) = true ∧
              (T.prod S).underlying.IsRunFrom q.1 w (qs.map Subtype.val)
          rw [h1]
        · change T.out p.1.1 a q.1.1 ++ (trimProdGraph T S).walkOutL q w qs =
            T.out p.1.1 a q.1.1 ++ T.runOut q.1.1 w ((qs.map Subtype.val).map Prod.fst)
          rw [h2]
        · change S.out p.1.2 a q.1.2 ++ (trimProdGraph T S).walkOutR q w qs =
            S.out p.1.2 a q.1.2 ++ S.runOut q.1.2 w ((qs.map Subtype.val).map Prod.snd)
          rw [h3]
  constructor
  · intro h p w qs hw hend
    obtain ⟨h1, h2, h3, h4⟩ := hlift p w qs
    rw [h2, h3]
    exact h p.1 p.2 w (qs.map Subtype.val) (h1.mp hw) (h4.symm.trans (congrArg Subtype.val hend))
  · intro h p hp w qs hr hend
    have hall_trim : ∀ (x : Q₁ × Q₂) (w' : List A) (qs' : List (Q₁ × Q₂)),
        x ∈ prodTrimStates T S → (T.prod S).underlying.IsRunFrom x w' qs' →
        pathEnd x qs' ∈ prodTrimStates T S →
        ∃ qs'' : List {z : Q₁ × Q₂ // z ∈ prodTrimStates T S}, qs''.map Subtype.val = qs' := by
      intro x w'
      induction w' generalizing x with
      | nil =>
        intro qs' _ hr' _
        cases qs' with | nil => exact ⟨[], rfl⟩ | cons _ _ => exact hr'.elim
      | cons a w' ih =>
        intro qs' hx hr' hend'
        cases qs' with
        | nil => exact hr'.elim
        | cons r qs' =>
          have hr_trim : r ∈ prodTrimStates T S := by
            obtain ⟨⟨q₀, w₁, qs₁, hq₀, hr₁, he₁⟩, _⟩ := (mem_prodTrimStates_iff T S x).mp hx
            obtain ⟨_, ⟨w₂, qs₂, hr₂, hacc⟩⟩ := (mem_prodTrimStates_iff T S _).mp hend'
            refine (mem_prodTrimStates_iff T S r).mpr ⟨?_, ?_⟩
            · have hl1 := (T.prod S).underlying.isRunFrom_length hr₁
              exact ⟨q₀, w₁ ++ [a], qs₁ ++ [r], hq₀,
                ((T.prod S).underlying.isRunFrom_append hl1).mpr
                  ⟨hr₁, by rw [he₁]; exact ⟨hr'.1, trivial⟩⟩,
                by rw [pathEnd_append, he₁, pathEnd_cons, pathEnd_nil]⟩
            · have hl' := (T.prod S).underlying.isRunFrom_length hr'.2
              exact ⟨w' ++ w₂, qs' ++ qs₂,
                ((T.prod S).underlying.isRunFrom_append hl').mpr ⟨hr'.2, hr₂⟩,
                by rw [pathEnd_append]; exact hacc⟩
          obtain ⟨qs'', hqs''⟩ := ih r qs' hr_trim hr'.2 hend'
          exact ⟨⟨r, hr_trim⟩ :: qs'', by simp [hqs'']⟩
    obtain ⟨qs'', hqs''⟩ := hall_trim p w qs hp hr (by rw [hend]; exact hp)
    obtain ⟨h1, h2, h3, h4⟩ := hlift ⟨p, hp⟩ w qs''
    rw [hqs''] at h1 h2 h3 h4
    rw [← h2, ← h3]
    exact h ⟨p, hp⟩ w qs'' (h1.mpr hr) (Subtype.ext (h4.trans hend))

/-- **Proposition `prop:levboundconj`** (`main.tex:296-298`): for two functional real-time
transducers `T` and `S` and any metric `d ∈ {d_lcs, d_l, d_dl}`, `d(T, S) < ∞` if and only if
`dom(T) = dom(S)` and every loop in the trim Cartesian product of `T` and `S` produces conjugate
output words. -/
theorem prop_levboundconj [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] [DecidableEq B] (d : EditMetric)
    (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B)
    (_hT : IsFunctional T.rel) (hS : IsFunctional S.rel) :
    relDistance (wordDist d) T.rel S.rel < ⊤ ↔
      relDom T.rel = relDom S.rel ∧ ProdTrimLoopsConjugate T S := by
  constructor
  · intro hlt
    obtain ⟨C, hC⟩ := relDistance_lt_top_iff.mp hlt
    obtain ⟨hdom, hbound1, _⟩ := relDistance_le_nat_iff.mp hC
    refine ⟨hdom, fun p hp w qs hr hend ↦ ?_⟩
    obtain ⟨⟨q₀, w₁, qs₁, hq₀, hr₁, he₁⟩, ⟨w₂, qs₂, hr₂, hacc⟩⟩ :=
      (mem_prodTrimStates_iff T S p).mp hp
    have ⟨hr1T, hr1S⟩ := (prod_isRunFrom_iff T S q₀ w₁ qs₁).mp hr₁
    have ⟨hrT, hrS⟩ := (prod_isRunFrom_iff T S p w qs).mp hr
    have ⟨hr2T, hr2S⟩ := (prod_isRunFrom_iff T S p w₂ qs₂).mp hr₂
    simp only [RealTimeTransducer.underlying_init, RealTimeTransducer.underlying_accept,
      RealTimeTransducer.prod_init, RealTimeTransducer.prod_accept, Bool.and_eq_true] at hq₀ hacc
    let x := T.runOut q₀.1 w₁ (qs₁.map Prod.fst)
    let x' := S.runOut q₀.2 w₁ (qs₁.map Prod.snd)
    let u := T.runOut p.1 w (qs.map Prod.fst)
    let v := S.runOut p.2 w (qs.map Prod.snd)
    let y := T.runOut p.1 w₂ (qs₂.map Prod.fst) ++ T.finalOut (pathEnd p qs₂).1
    let y' := S.runOut p.2 w₂ (qs₂.map Prod.snd) ++ S.finalOut (pathEnd p qs₂).2
    refine (prop_conj d x y x' y' u v).mp ⟨C, Set.univ, Set.infinite_univ, fun k _ ↦ ?_⟩
    have hheT : pathEnd p.1 (qs.map Prod.fst) = p.1 := by rw [pathEnd_map_fst, hend]
    have hheS : pathEnd p.2 (qs.map Prod.snd) = p.2 := by rw [pathEnd_map_snd, hend]
    obtain ⟨hrTk, heTk, houtTk⟩ := runOut_repeat T hrT hheT k
    obtain ⟨hrSk, heSk, houtSk⟩ := runOut_repeat S hrS hheS k
    have hl1T := T.underlying.isRunFrom_length hr1T
    have hlkT := T.underlying.isRunFrom_length hrTk
    have hl1S := S.underlying.isRunFrom_length hr1S
    have hlkS := S.underlying.isRunFrom_length hrSk
    have hpe1T : pathEnd q₀.1 (qs₁.map Prod.fst) = p.1 := by rw [pathEnd_map_fst, he₁]
    have hpe1S : pathEnd q₀.2 (qs₁.map Prod.snd) = p.2 := by rw [pathEnd_map_snd, he₁]
    let wk := w₁ ++ wordPow w k ++ w₂
    let qsTk := qs₁.map Prod.fst ++ wordPow (qs.map Prod.fst) k ++ qs₂.map Prod.fst
    let qsSk := qs₁.map Prod.snd ++ wordPow (qs.map Prod.snd) k ++ qs₂.map Prod.snd
    have haccT : T.underlying.IsAcceptingRun q₀.1 wk qsTk := by
      refine ⟨hq₀.1, ?_, ?_⟩
      · have h12 : T.underlying.IsRunFrom q₀.1 (w₁ ++ wordPow w k)
            (qs₁.map Prod.fst ++ wordPow (qs.map Prod.fst) k) :=
          (T.underlying.isRunFrom_append hl1T).mpr ⟨hr1T, by rw [hpe1T]; exact hrTk⟩
        have hlen12 : (qs₁.map Prod.fst ++ wordPow (qs.map Prod.fst) k).length =
            (w₁ ++ wordPow w k).length := by simp [hl1T, hlkT]
        have hpe12 : pathEnd q₀.1 (qs₁.map Prod.fst ++ wordPow (qs.map Prod.fst) k) = p.1 := by
          rw [pathEnd_append, hpe1T, heTk]
        exact (T.underlying.isRunFrom_append hlen12).mpr ⟨h12, by rw [hpe12]; exact hr2T⟩
      · rw [pathEnd_append, pathEnd_append, hpe1T, heTk, pathEnd_map_fst]
        exact hacc.1
    have haccS : S.underlying.IsAcceptingRun q₀.2 wk qsSk := by
      refine ⟨hq₀.2, ?_, ?_⟩
      · have h12 : S.underlying.IsRunFrom q₀.2 (w₁ ++ wordPow w k)
            (qs₁.map Prod.snd ++ wordPow (qs.map Prod.snd) k) :=
          (S.underlying.isRunFrom_append hl1S).mpr ⟨hr1S, by rw [hpe1S]; exact hrSk⟩
        have hlen12 : (qs₁.map Prod.snd ++ wordPow (qs.map Prod.snd) k).length =
            (w₁ ++ wordPow w k).length := by simp [hl1S, hlkS]
        have hpe12 : pathEnd q₀.2 (qs₁.map Prod.snd ++ wordPow (qs.map Prod.snd) k) = p.2 := by
          rw [pathEnd_append, hpe1S, heSk]
        exact (S.underlying.isRunFrom_append hlen12).mpr ⟨h12, by rw [hpe12]; exact hr2S⟩
      · rw [pathEnd_append, pathEnd_append, hpe1S, heSk, pathEnd_map_snd]
        exact hacc.2
    have houtT : T.acceptingOutput q₀.1 wk qsTk = x ++ wordPow u k ++ y := by
      have hlen12 : (qs₁.map Prod.fst ++ wordPow (qs.map Prod.fst) k).length =
          (w₁ ++ wordPow w k).length := by simp [hl1T, hlkT]
      have hpe12 : pathEnd q₀.1 (qs₁.map Prod.fst ++ wordPow (qs.map Prod.fst) k) = p.1 := by
        rw [pathEnd_append, hpe1T, heTk]
      simp only [RealTimeTransducer.acceptingOutput_eq_append, wk, qsTk]
      rw [T.runOut_append hlen12, T.runOut_append hl1T, hpe1T, hpe12, houtTk,
        pathEnd_append, hpe12, pathEnd_map_fst, List.append_assoc]
    have houtS : S.acceptingOutput q₀.2 wk qsSk = x' ++ wordPow v k ++ y' := by
      have hlen12 : (qs₁.map Prod.snd ++ wordPow (qs.map Prod.snd) k).length =
          (w₁ ++ wordPow w k).length := by simp [hl1S, hlkS]
      have hpe12 : pathEnd q₀.2 (qs₁.map Prod.snd ++ wordPow (qs.map Prod.snd) k) = p.2 := by
        rw [pathEnd_append, hpe1S, heSk]
      simp only [RealTimeTransducer.acceptingOutput_eq_append, wk, qsSk]
      rw [S.runOut_append hlen12, S.runOut_append hl1S, hpe1S, hpe12, houtSk,
        pathEnd_append, hpe12, pathEnd_map_snd, List.append_assoc]
    have hmemT : (wk, x ++ wordPow u k ++ y) ∈ T.rel := ⟨q₀.1, qsTk, haccT, houtT.symm⟩
    have hmemS : (wk, x' ++ wordPow v k ++ y') ∈ S.rel := ⟨q₀.2, qsSk, haccS, houtS.symm⟩
    obtain ⟨v', hv'S, hdv'⟩ := hbound1 wk _ hmemT
    have hv'_eq : v' = x' ++ wordPow v k ++ y' := hS wk v' _ hv'S hmemS
    exact hv'_eq ▸ hdv'
  · rintro ⟨hdom, hloops⟩
    have hall := (prodTrimLoopsConjugate_iff_trimProdGraph T S).mp hloops
    obtain ⟨K, hK⟩ := (trimProdGraph T S).exists_walkDist_bound_of_allLoopsConjugate d hall
    let Mfin := (Finset.univ : Finset (Q₁ × Q₂)).sup fun p ↦
      (T.finalOut p.1).length + (S.finalOut p.2).length
    have hpair_dist : ∀ w v₁ v₂, (w, v₁) ∈ T.rel → (w, v₂) ∈ S.rel →
        wordDist d v₁ v₂ ≤ K + Mfin := by
      rintro w v₁ v₂ ⟨q₁, qs₁, ⟨hi₁, hr₁, ha₁⟩, hv₁⟩ ⟨q₂, qs₂, ⟨hi₂, hr₂, ha₂⟩, hv₂⟩
      dsimp only at hv₁ hv₂ hr₁ hr₂
      rw [hv₁, hv₂]
      have hlen1 := T.underlying.isRunFrom_length hr₁
      have hlen2 := S.underlying.isRunFrom_length hr₂
      let qs : List (Q₁ × Q₂) := qs₁.zip qs₂
      have hmap1 : qs.map Prod.fst = qs₁ := List.map_fst_zip (by omega)
      have hmap2 : qs.map Prod.snd = qs₂ := List.map_snd_zip (by omega)
      have hrP : (T.prod S).underlying.IsRunFrom (q₁, q₂) w qs :=
        (prod_isRunFrom_iff T S (q₁, q₂) w qs).mpr ⟨hmap1.symm ▸ hr₁, hmap2.symm ▸ hr₂⟩
      have hiP : (T.prod S).underlying.init (q₁, q₂) = true := by
        change (T.init q₁ && S.init q₂) = true
        exact Bool.and_eq_true_iff.mpr ⟨hi₁, hi₂⟩
      have haP : (T.prod S).underlying.accept (pathEnd (q₁, q₂) qs) = true := by
        simp only [RealTimeTransducer.underlying_accept, RealTimeTransducer.prod_accept,
          Bool.and_eq_true]
        rw [← pathEnd_map_fst, hmap1, ← pathEnd_map_snd, hmap2]
        exact ⟨ha₁, ha₂⟩
      have hlift_trim : ∀ (x : Q₁ × Q₂) (w' : List A) (rs : List (Q₁ × Q₂)),
          (∃ q₀ w₀ qs₀, (T.prod S).underlying.init q₀ = true ∧
            (T.prod S).underlying.IsRunFrom q₀ w₀ qs₀ ∧ pathEnd q₀ qs₀ = x) →
          (T.prod S).underlying.IsRunFrom x w' rs →
          (T.prod S).underlying.accept (pathEnd x rs) = true →
          ∃ hx : x ∈ prodTrimStates T S,
          ∃ rs' : List {p : Q₁ × Q₂ // p ∈ prodTrimStates T S},
            (trimProdGraph T S).IsWalk ⟨x, hx⟩ w' rs' ∧
            (trimProdGraph T S).walkOutL ⟨x, hx⟩ w' rs' =
              T.runOut x.1 w' (rs.map Prod.fst) ∧
            (trimProdGraph T S).walkOutR ⟨x, hx⟩ w' rs' =
              S.runOut x.2 w' (rs.map Prod.snd) := by
        intro x w'
        induction w' generalizing x with
        | nil =>
          intro rs hreach hr' ha'
          cases rs with
          | nil =>
            have hx : x ∈ prodTrimStates T S :=
              (mem_prodTrimStates_iff T S x).mpr ⟨hreach, ⟨[], [], trivial, ha'⟩⟩
            exact ⟨hx, [], trivial, rfl, rfl⟩
          | cons _ _ => exact hr'.elim
        | cons a w' ih =>
          intro rs hreach hr' ha'
          cases rs with
          | nil => exact hr'.elim
          | cons r rs =>
            have hx : x ∈ prodTrimStates T S :=
              (mem_prodTrimStates_iff T S x).mpr ⟨hreach, ⟨a :: w', r :: rs, hr', ha'⟩⟩
            obtain ⟨q₀, w₀, qs₀, hq₀, hr₀, he₀⟩ := hreach
            have hreach_r : ∃ q₀ w₀ qs₀, (T.prod S).underlying.init q₀ = true ∧
                (T.prod S).underlying.IsRunFrom q₀ w₀ qs₀ ∧ pathEnd q₀ qs₀ = r := by
              have hl0 := (T.prod S).underlying.isRunFrom_length hr₀
              exact ⟨q₀, w₀ ++ [a], qs₀ ++ [r], hq₀,
                ((T.prod S).underlying.isRunFrom_append hl0).mpr
                  ⟨hr₀, by rw [he₀]; exact ⟨hr'.1, trivial⟩⟩,
                by rw [pathEnd_append, he₀, pathEnd_cons, pathEnd_nil]⟩
            obtain ⟨hr_trim, rs', hwalk', hL', hR'⟩ := ih r rs hreach_r hr'.2 ha'
            refine ⟨hx, ⟨r, hr_trim⟩ :: rs', ⟨hr'.1, hwalk'⟩, ?_, ?_⟩
            · change T.out x.1 a r.1 ++ (trimProdGraph T S).walkOutL ⟨r, hr_trim⟩ w' rs' =
                T.out x.1 a r.1 ++ T.runOut r.1 w' (rs.map Prod.fst)
              rw [hL']
            · change S.out x.2 a r.2 ++ (trimProdGraph T S).walkOutR ⟨r, hr_trim⟩ w' rs' =
                S.out x.2 a r.2 ++ S.runOut r.2 w' (rs.map Prod.snd)
              rw [hR']
      obtain ⟨hstart_trim, rs', hwalk', hL', hR'⟩ :=
        hlift_trim (q₁, q₂) w qs ⟨(q₁, q₂), [], [], hiP, trivial, rfl⟩ hrP haP
      have hrun_dist : wordDist d (T.runOut q₁ w qs₁) (S.runOut q₂ w qs₂) ≤ K := by
        rw [← hmap1, ← hmap2, ← hL', ← hR']
        exact hK ⟨(q₁, q₂), hstart_trim⟩ w rs' hwalk'
      have hfin_dist : wordDist d (T.finalOut (pathEnd q₁ qs₁)) (S.finalOut (pathEnd q₂ qs₂)) ≤
          Mfin :=
        (wordDist_le_length_add d _ _).trans
          (Finset.le_sup (f := fun p : Q₁ × Q₂ ↦ (T.finalOut p.1).length + (S.finalOut p.2).length)
            (Finset.mem_univ (pathEnd q₁ qs₁, pathEnd q₂ qs₂)))
      exact (wordDist_append_le d _ _ _ _).trans (Nat.add_le_add hrun_dist hfin_dist)
    refine relDistance_lt_top_iff.mpr ⟨K + Mfin, relDistance_le_nat_iff.mpr ⟨hdom, ?_, ?_⟩⟩
    · intro w v₁ hv₁
      have hwS : w ∈ relDom S.rel := hdom ▸ ⟨v₁, hv₁⟩
      obtain ⟨v₂, hv₂⟩ := hwS
      exact ⟨v₂, hv₂, hpair_dist w v₁ v₂ hv₁ hv₂⟩
    · intro w v₂ hv₂
      have hwT : w ∈ relDom T.rel := hdom.symm ▸ ⟨v₂, hv₂⟩
      obtain ⟨v₁, hv₁⟩ := hwT
      exact ⟨v₁, hv₁, wordDist_comm d v₂ v₁ ▸ hpair_dist w v₁ v₂ hv₁ hv₂⟩

/-- Computable decision procedure for finiteness of edit distance between two functional real-time
transducers. -/
def decideFunctionalDistFinite [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Fintype A] [DecidableEq B]
    (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B) : Bool :=
  T.underlying.equivDecide S.underlying && (trimProdGraph T S).decideAllSCCsConjugate

theorem decideFunctionalDistFinite_eq_true_iff [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
    [DecidableEq Q₂] [Fintype A] [DecidableEq B] (d : EditMetric)
    (T : RealTimeTransducer Q₁ A B) (S : RealTimeTransducer Q₂ A B)
    (hT : IsFunctional T.rel) (hS : IsFunctional S.rel) :
    decideFunctionalDistFinite T S = true ↔ relDistance (wordDist d) T.rel S.rel < ⊤ := by
  rw [decideFunctionalDistFinite, Bool.and_eq_true, RealTimeNFA.equivDecide_eq_true_iff,
    ← T.dom_eq_underlying_lang, ← S.dom_eq_underlying_lang,
    PairedGraph.decideAllSCCsConjugate_eq_true_iff,
    ← prodTrimLoopsConjugate_iff_trimProdGraph, prop_levboundconj d T S hT hS]

/-! ### Specialization to paired sequential transducers sharing a trim automaton -/

/-- Convert two sequential transducers sharing a common underlying `SeqAutomaton` into a
`PairedGraph`. -/
@[expose] def pairedSeqGraph [DecidableEq Q] (M : SeqAutomaton Q A) (out₁ out₂ : Q → A → List B) :
    PairedGraph Q A B where
  edge p a q := match M.step p a with | none => false | some q' => decide (q = q')
  outL p a _ := out₁ p a
  outR p a _ := out₂ p a

@[simp] theorem pairedSeqGraph_edge [DecidableEq Q] (M : SeqAutomaton Q A)
    (out₁ out₂ : Q → A → List B) (p : Q) (a : A) (q : Q) :
    (pairedSeqGraph M out₁ out₂).edge p a q =
      match M.step p a with | none => false | some q' => decide (q = q') := rfl

@[simp] theorem pairedSeqGraph_outL [DecidableEq Q] (M : SeqAutomaton Q A)
    (out₁ out₂ : Q → A → List B) (p : Q) (a : A) (q : Q) :
    (pairedSeqGraph M out₁ out₂).outL p a q = out₁ p a := rfl

@[simp] theorem pairedSeqGraph_outR [DecidableEq Q] (M : SeqAutomaton Q A)
    (out₁ out₂ : Q → A → List B) (p : Q) (a : A) (q : Q) :
    (pairedSeqGraph M out₁ out₂).outR p a q = out₂ p a := rfl

/-- Build a `SeqTransducer` from a `SeqAutomaton` and output labellings. -/
@[expose] def SeqAutomaton.withOutputs (M : SeqAutomaton Q A) (out : Q → A → List B)
    (finalOut : Q → List B) : SeqTransducer Q A B where
  start := M.start
  step q a := (M.step q a).map fun q' ↦ (q', out q a)
  accept := M.accept
  finalOut := finalOut

@[simp] theorem SeqAutomaton.withOutputs_start (M : SeqAutomaton Q A) (out : Q → A → List B)
    (finalOut : Q → List B) : (M.withOutputs out finalOut).start = M.start := rfl

@[simp] theorem SeqAutomaton.withOutputs_step (M : SeqAutomaton Q A) (out : Q → A → List B)
    (finalOut : Q → List B) (q : Q) (a : A) :
    (M.withOutputs out finalOut).step q a = (M.step q a).map fun q' ↦ (q', out q a) := rfl

@[simp] theorem SeqAutomaton.withOutputs_accept (M : SeqAutomaton Q A) (out : Q → A → List B)
    (finalOut : Q → List B) (q : Q) :
    (M.withOutputs out finalOut).accept q = M.accept q := rfl

@[simp] theorem SeqAutomaton.withOutputs_finalOut (M : SeqAutomaton Q A) (out : Q → A → List B)
    (finalOut : Q → List B) (q : Q) :
    (M.withOutputs out finalOut).finalOut q = finalOut q := rfl

theorem SeqAutomaton.withOutputs_underlying (M : SeqAutomaton Q A) (out : Q → A → List B)
    (finalOut : Q → List B) :
    (M.withOutputs out finalOut).underlying = M := by
  ext q a <;> simp

/-- Finiteness of edit distance between two sequential transducers sharing a trim underlying
automaton `M` is equivalent to `AllLoopsConjugate` on `pairedSeqGraph` (and is decidable via
`decideAllSCCsConjugate`). -/
theorem pairedSeq_dist_finite_iff [Finite Q] [DecidableEq Q] [Finite A] [DecidableEq B]
    (d : EditMetric) (M : SeqAutomaton Q A) (hM : M.IsTrim)
    (out₁ out₂ : Q → A → List B) (fin₁ fin₂ : Q → List B) :
    relDistance (wordDist d) (M.withOutputs out₁ fin₁).rel (M.withOutputs out₂ fin₂).rel < ⊤ ↔
      (pairedSeqGraph M out₁ out₂).AllLoopsConjugate := by
  have : Fintype Q := Fintype.ofFinite Q
  let T₁ := M.withOutputs out₁ fin₁
  let T₂ := M.withOutputs out₂ fin₂
  let G := pairedSeqGraph M out₁ out₂
  have hrun_walk : ∀ (p : Q) (w : List A) (q : Q),
      M.runFrom p w = some q →
      ∃ qs : List Q, G.IsWalk p w qs ∧ pathEnd p qs = q ∧
        T₁.runFrom p w = some (q, G.walkOutL p w qs) ∧
        T₂.runFrom p w = some (q, G.walkOutR p w qs) := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q h
      simp only [SeqAutomaton.runFrom_nil] at h; cases h
      exact ⟨[], trivial, rfl, rfl, rfl⟩
    | cons a w ih =>
      intro q h
      rw [SeqAutomaton.runFrom_cons] at h
      cases hs : M.step p a with
      | none => rw [hs] at h; cases h
      | some r =>
        rw [hs] at h
        obtain ⟨qs, hw, he, h1, h2⟩ := ih r q h
        refine ⟨r :: qs, ⟨?_, hw⟩, he, ?_, ?_⟩
        · simp [G, pairedSeqGraph, hs]
        · rw [SeqTransducer.runFrom_cons]
          change (match (M.step p a).map fun q' ↦ (q', out₁ p a) with
            | none => none
            | some (q', v) => (T₁.runFrom q' w).map fun p : Q × List B ↦ (p.1, v ++ p.2)) = _
          rw [hs, Option.map_some]; dsimp only; rw [h1, Option.map_some]; rfl
        · rw [SeqTransducer.runFrom_cons]
          change (match (M.step p a).map fun q' ↦ (q', out₂ p a) with
            | none => none
            | some (q', v) => (T₂.runFrom q' w).map fun p : Q × List B ↦ (p.1, v ++ p.2)) = _
          rw [hs, Option.map_some]; dsimp only; rw [h2, Option.map_some]; rfl
  have hwalk_run : ∀ (p : Q) (w : List A) (qs : List Q),
      G.IsWalk p w qs →
      M.runFrom p w = some (pathEnd p qs) ∧
      T₁.runFrom p w = some (pathEnd p qs, G.walkOutL p w qs) ∧
      T₂.runFrom p w = some (pathEnd p qs, G.walkOutR p w qs) := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro qs hw
      cases qs with | nil => exact ⟨rfl, rfl, rfl⟩ | cons _ _ => exact hw.elim
    | cons a w ih =>
      intro qs hw
      cases qs with
      | nil => exact hw.elim
      | cons r qs =>
        have hed := hw.1
        simp only [G, pairedSeqGraph] at hed
        cases hs : M.step p a with
        | none => rw [hs] at hed; cases hed
        | some r' =>
          rw [hs, decide_eq_true_eq] at hed; subst hed
          obtain ⟨hm, h1, h2⟩ := ih r qs hw.2
          refine ⟨by rw [SeqAutomaton.runFrom_cons, hs]; exact hm, ?_, ?_⟩
          · rw [SeqTransducer.runFrom_cons]
            change (match (M.step p a).map fun q' ↦ (q', out₁ p a) with
              | none => none
              | some (q', v) => (T₁.runFrom q' w).map fun p : Q × List B ↦ (p.1, v ++ p.2)) = _
            rw [hs, Option.map_some]; dsimp only; rw [h1, Option.map_some]; rfl
          · rw [SeqTransducer.runFrom_cons]
            change (match (M.step p a).map fun q' ↦ (q', out₂ p a) with
              | none => none
              | some (q', v) => (T₂.runFrom q' w).map fun p : Q × List B ↦ (p.1, v ++ p.2)) = _
            rw [hs, Option.map_some]; dsimp only; rw [h2, Option.map_some]; rfl
  have hdom1 : relDom T₁.rel = M.lang := by
    rw [T₁.dom_eq_underlying_lang, M.withOutputs_underlying]
  have hdom2 : relDom T₂.rel = M.lang := by
    rw [T₂.dom_eq_underlying_lang, M.withOutputs_underlying]
  constructor
  · intro hlt
    obtain ⟨C, hC⟩ := relDistance_lt_top_iff.mp hlt
    obtain ⟨_, hbound1, _⟩ := relDistance_le_nat_iff.mp hC
    intro p w qs hw hend
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, qf, hw₂, hqf⟩⟩ := hM p
    obtain ⟨qs₁, _, _, h1_in, h2_in⟩ := hrun_walk M.start w₁ p hw₁
    obtain ⟨qs₂, _, _, h1_out, h2_out⟩ := hrun_walk p w₂ qf hw₂
    obtain ⟨_, h1_loop, h2_loop⟩ := hwalk_run p w qs hw
    rw [hend] at h1_loop h2_loop
    let x := G.walkOutL M.start w₁ qs₁
    let x' := G.walkOutR M.start w₁ qs₁
    let u := G.walkOutL p w qs
    let v := G.walkOutR p w qs
    let y := G.walkOutL p w₂ qs₂ ++ fin₁ qf
    let y' := G.walkOutR p w₂ qs₂ ++ fin₂ qf
    have hpow_run : ∀ k, T₁.runFrom p (wordPow w k) = some (p, wordPow u k) ∧
        T₂.runFrom p (wordPow w k) = some (p, wordPow v k) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        rw [wordPow_succ, T₁.runFrom_append, T₂.runFrom_append, h1_loop, h2_loop,
          Option.bind_some, Option.bind_some, ih.1, ih.2]
        exact ⟨by simp [wordPow_succ, u], by simp [wordPow_succ, v]⟩
    refine (prop_conj d x y x' y' u v).mp ⟨C, Set.univ, Set.infinite_univ, fun k _ ↦ ?_⟩
    let wk := w₁ ++ wordPow w k ++ w₂
    have hev1 : T₁.eval wk = some (x ++ wordPow u k ++ y) := by
      have hrun1 : T₁.runFrom T₁.start wk = some (qf, x ++ wordPow u k ++ G.walkOutL p w₂ qs₂) := by
        simp only [wk, T₁.runFrom_append, T₁, SeqAutomaton.withOutputs_start]
        rw [h1_in, Option.bind_some, (hpow_run k).1, Option.map_some, Option.bind_some, h1_out,
          Option.map_some]
      rw [T₁.eval_of_runFrom_some hrun1]
      simp [T₁, hqf, y, List.append_assoc]
    have hev2 : T₂.eval wk = some (x' ++ wordPow v k ++ y') := by
      have hrun2 : T₂.runFrom T₂.start wk =
          some (qf, x' ++ wordPow v k ++ G.walkOutR p w₂ qs₂) := by
        simp only [wk, T₂.runFrom_append, T₂, SeqAutomaton.withOutputs_start]
        rw [h2_in, Option.bind_some, (hpow_run k).2, Option.map_some, Option.bind_some, h2_out,
          Option.map_some]
      rw [T₂.eval_of_runFrom_some hrun2]
      simp [T₂, hqf, y', List.append_assoc]
    have hm1 : (wk, x ++ wordPow u k ++ y) ∈ T₁.rel := hev1
    have hm2 : (wk, x' ++ wordPow v k ++ y') ∈ T₂.rel := hev2
    obtain ⟨z, hz2, hdz⟩ := hbound1 wk _ hm1
    have hzeq : z = x' ++ wordPow v k ++ y' := T₂.isFunctional wk z _ hz2 hm2
    exact hzeq ▸ hdz
  · intro hloops
    obtain ⟨K, hK⟩ := G.exists_walkDist_bound_of_allLoopsConjugate d hloops
    let Mfin := (Finset.univ : Finset Q).sup fun q ↦ (fin₁ q).length + (fin₂ q).length
    have hpair : ∀ w, w ∈ M.lang →
        ∃ v₁ v₂, T₁.eval w = some v₁ ∧ T₂.eval w = some v₂ ∧ wordDist d v₁ v₂ ≤ K + Mfin := by
      rintro w ⟨q, hrunM, hacc⟩
      obtain ⟨qs, hwalk, _, h1, h2⟩ := hrun_walk M.start w q hrunM
      refine ⟨G.walkOutL M.start w qs ++ fin₁ q, G.walkOutR M.start w qs ++ fin₂ q, ?_, ?_, ?_⟩
      · rw [T₁.eval_of_runFrom_some h1]; simp [T₁, hacc]
      · rw [T₂.eval_of_runFrom_some h2]; simp [T₂, hacc]
      · exact (wordDist_append_le d _ _ _ _).trans (Nat.add_le_add (hK M.start w qs hwalk)
          ((wordDist_le_length_add d _ _).trans
            (Finset.le_sup (f := fun r ↦ (fin₁ r).length + (fin₂ r).length) (Finset.mem_univ q))))
    refine relDistance_lt_top_iff.mpr ⟨K + Mfin, relDistance_le_nat_iff.mpr
      ⟨hdom1.trans hdom2.symm, ?_, ?_⟩⟩
    · intro w u hu
      have hw : w ∈ M.lang := hdom1 ▸ ⟨u, hu⟩
      obtain ⟨v₁, v₂, hev1, hev2, hdist⟩ := hpair w hw
      have hu' : u = v₁ := by
        change T₁.eval w = some u at hu
        rw [hev1] at hu
        exact Option.some.inj hu.symm
      exact ⟨v₂, hev2, hu' ▸ hdist⟩
    · intro w v hv
      have hw : w ∈ M.lang := hdom2 ▸ ⟨v, hv⟩
      obtain ⟨v₁, v₂, hev1, hev2, hdist⟩ := hpair w hw
      have hv' : v = v₂ := by
        change T₂.eval w = some v at hv
        rw [hev2] at hv
        exact Option.some.inj hv.symm
      exact ⟨v₁, hev1, hv' ▸ wordDist_comm d v₁ v₂ ▸ hdist⟩

theorem decidePairedSeqDistFinite_eq_true_iff [Fintype Q] [DecidableEq Q] [Fintype A]
    [DecidableEq B] (d : EditMetric) (M : SeqAutomaton Q A) (hM : M.IsTrim)
    (out₁ out₂ : Q → A → List B) (fin₁ fin₂ : Q → List B) :
    (pairedSeqGraph M out₁ out₂).decideAllSCCsConjugate = true ↔
      relDistance (wordDist d) (M.withOutputs out₁ fin₁).rel (M.withOutputs out₂ fin₂).rel < ⊤ := by
  rw [PairedGraph.decideAllSCCsConjugate_eq_true_iff, pairedSeq_dist_finite_iff d M hM]

end PropLevBoundConj

end Papers.arxiv_2605_06269
