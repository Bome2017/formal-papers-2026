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

public import Papers.arxiv_2605_06269.FunctionalDist
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Image

/-!
# Bounded-Lag `k`-Closeness NFA for Paired Sequential Transducers

Given two sequential transducers sharing an underlying `SeqAutomaton` whose prefix outputs maintain
a bounded length difference `lagBound` (in particular whenever all loops have conjugate outputs,
with `lagBound = |Q| * maxEdgeOutLen`), this module constructs a computable real-time NFA
`boundedLagNFA` whose language is *exact*:
`{ w ∈ M.lang | wordDist d (T₀ w) (T₁ w) ≤ k }` for all three edit metrics `d ∈ {lcs, lev, dl}`.

## Main definitions

* `Papers.arxiv_2605_06269.boundedWords`: computable `Finset` of all words of length `≤ L`.
* `Papers.arxiv_2605_06269.boundedLagNFA`: computable NFA recognizing `k`-closeness of a
  bounded-lag pair of sequential transducers for any `d ∈ {lcs, lev, dl}`.

## Main results

* `Papers.arxiv_2605_06269.prefix_lag_bound_of_allLoopsConjugate`: loop-output conjugacy implies
  uniform prefix length-lag bound `|Q| * maxEdgeOutLen`.
* `Papers.arxiv_2605_06269.boundedLagNFA_lang`: exact language characterization of
  `boundedLagNFA` under the prefix-lag bound.
-/

public section

namespace Papers.arxiv_2605_06269

section BoundedWords

variable {B : Type*}

/-- Computable `Finset` of all words over `B` of length at most `L`. -/
def boundedWords [Fintype B] [DecidableEq B] : ℕ → Finset (List B)
  | 0 => {[]}
  | L + 1 =>
    let prev := boundedWords L
    prev ∪ (Finset.univ : Finset B).biUnion fun b ↦ prev.image (b :: ·)

theorem mem_boundedWords_iff [Fintype B] [DecidableEq B] (L : ℕ) (w : List B) :
    w ∈ boundedWords L ↔ w.length ≤ L := by
  induction L generalizing w with
  | zero =>
    simp only [boundedWords, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ L ih =>
    simp only [boundedWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    constructor
    · rintro (h | ⟨b, u, hu, rfl⟩)
      · omega
      · simp only [List.length_cons]; omega
    · intro hlen
      cases w with
      | nil => left; exact Nat.zero_le L
      | cons b u =>
        right
        exact ⟨b, u, by simp only [List.length_cons] at hlen; omega, rfl⟩

end BoundedWords

section PrefixLagBound

variable {Q A B : Type*}

/-- If every loop in `pairedSeqGraph M out₀ out₁` has conjugate outputs (hence equal output
lengths), then along every run of `M`, the prefix outputs of `out₀` and `out₁` differ in length
by at most `|Q| * maxEdgeOutLen`. -/
theorem prefix_lag_bound_of_allLoopsConjugate [Fintype Q] [DecidableEq Q] [Fintype A]
    (M : SeqAutomaton Q A) (out₀ out₁ : Q → A → List B) (fin₀ fin₁ : Q → List B)
    (hconj : (pairedSeqGraph M out₀ out₁).AllLoopsConjugate)
    (w : List A) (q : Q) (U V : List B)
    (h0 : (M.withOutputs out₀ fin₀).runFrom M.start w = some (q, U))
    (h1 : (M.withOutputs out₁ fin₁).runFrom M.start w = some (q, V)) :
    U.length ≤ V.length + Fintype.card Q * (pairedSeqGraph M out₀ out₁).maxEdgeOutLen ∧
    V.length ≤ U.length + Fintype.card Q * (pairedSeqGraph M out₀ out₁).maxEdgeOutLen := by
  let G := pairedSeqGraph M out₀ out₁
  let T₀ := M.withOutputs out₀ fin₀
  let T₁ := M.withOutputs out₁ fin₁
  have hrun_walk : ∀ (p : Q) (w' : List A) (q' : Q) (u' v' : List B),
      T₀.runFrom p w' = some (q', u') → T₁.runFrom p w' = some (q', v') →
      ∃ qs : List Q, G.IsWalk p w' qs ∧ pathEnd p qs = q' ∧
        G.walkOutL p w' qs = u' ∧ G.walkOutR p w' qs = v' := by
    intro p w'
    induction w' generalizing p with
    | nil =>
      intro q' u' v' ha hb
      simp only [SeqTransducer.runFrom_nil, Option.some.injEq, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩
      rcases hb with ⟨_, rfl⟩
      exact ⟨[], trivial, rfl, rfl, rfl⟩
    | cons a w' ih =>
      intro q' u' v' ha hb
      rw [SeqTransducer.runFrom_cons] at ha hb
      change (match (M.step p a).map fun r ↦ (r, out₀ p a) with
        | none => none
        | some (r, v) => (T₀.runFrom r w').map fun x : Q × List B ↦ (x.1, v ++ x.2)) =
        some (q', u') at ha
      change (match (M.step p a).map fun r ↦ (r, out₁ p a) with
        | none => none
        | some (r, v) => (T₁.runFrom r w').map fun x : Q × List B ↦ (x.1, v ++ x.2)) =
        some (q', v') at hb
      cases hs : M.step p a with
      | none => rw [hs] at ha; simp at ha
      | some r =>
        rw [hs, Option.map_some] at ha hb
        dsimp only at ha hb
        cases hr0 : T₀.runFrom r w' with
        | none => rw [hr0] at ha; simp at ha
        | some p0 =>
          rcases p0 with ⟨q0, u0⟩
          cases hr1 : T₁.runFrom r w' with
          | none => rw [hr1] at hb; simp at hb
          | some p1 =>
            rcases p1 with ⟨q1, v1⟩
            rw [hr0] at ha; rw [hr1] at hb
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha hb
            rcases ha with ⟨rfl, rfl⟩
            rcases hb with ⟨rfl, rfl⟩
            obtain ⟨qs, hwalk, hend, hL, hR⟩ := ih r q1 u0 v1 hr0 hr1
            refine ⟨r :: qs, ⟨?_, hwalk⟩, hend, ?_, ?_⟩
            · simp [G, hs]
            · change out₀ p a ++ G.walkOutL r w' qs = out₀ p a ++ u0; rw [hL]
            · change out₁ p a ++ G.walkOutR r w' qs = out₁ p a ++ v1; rw [hR]
  have hwalk_lag : ∀ (n : ℕ) (p : Q) (w' : List A) (qs : List Q),
      w'.length = n → G.IsWalk p w' qs →
      (G.walkOutL p w' qs).length ≤
        (G.walkOutR p w' qs).length + Fintype.card Q * G.maxEdgeOutLen ∧
      (G.walkOutR p w' qs).length ≤
        (G.walkOutL p w' qs).length + Fintype.card Q * G.maxEdgeOutLen := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p w' qs hlen hw
      by_cases hlt : n ≤ Fintype.card Q
      · have hL := G.walkOutL_length_le hw
        have hR := G.walkOutR_length_le hw
        have hmul : w'.length * G.maxEdgeOutLen ≤ Fintype.card Q * G.maxEdgeOutLen :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hqlen := G.isWalk_length hw
        let vs : List Q := p :: qs
        have hvs_len : Fintype.card Q < vs.length := by simp only [vs, List.length_cons]; omega
        have hnot_nd : ¬ vs.Nodup := fun hnd ↦ by
          have := hnd.length_le_card; omega
        have hdup : ∃ i j : Fin vs.length, i < j ∧ vs[i.1] = vs[j.1] := by
          by_contra hno; push Not at hno; apply hnot_nd
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          rcases lt_trichotomy i j with h1 | h2 | h3
          · exact absurd hij (hno i j h1)
          · exact h2
          · exact absurd hij.symm (hno j i h3)
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, heqv⟩ := hdup
        have hij' : i < j := hij
        have hj_le : j ≤ qs.length := by simp only [vs, List.length_cons] at hj; omega
        have hi_le : i ≤ qs.length := by omega
        let w₁ := w'.take i
        let w₂ := (w'.drop i).take (j - i)
        let w₃ := w'.drop j
        let qs₁ := qs.take i
        let qs₂ := (qs.drop i).take (j - i)
        let qs₃ := qs.drop j
        have hw_split : w' = w₁ ++ (w₂ ++ w₃) := by
          have hdrop : (w'.drop i).drop (j - i) = w₃ := by
            simp only [w₃, List.drop_drop]; congr 1; omega
          have h1 : w₂ ++ w₃ = w'.drop i := by
            rw [← hdrop]; exact List.take_append_drop (j - i) (w'.drop i)
          rw [h1]; exact (List.take_append_drop i w').symm
        have hqs_split : qs = qs₁ ++ (qs₂ ++ qs₃) := by
          have hdrop : (qs.drop i).drop (j - i) = qs₃ := by
            simp only [qs₃, List.drop_drop]; congr 1; omega
          have h1 : qs₂ ++ qs₃ = qs.drop i := by
            rw [← hdrop]; exact List.take_append_drop (j - i) (qs.drop i)
          rw [h1]; exact (List.take_append_drop i qs).symm
        have hlen1 : qs₁.length = w₁.length := by simp [qs₁, w₁, hqlen]
        have hlen2 : qs₂.length = w₂.length := by simp [qs₂, w₂, hqlen]
        have hwalk_split := (G.isWalk_append hlen1).mp (hw_split ▸ hqs_split ▸ hw)
        have hwalk23 := (G.isWalk_append hlen2).mp hwalk_split.2
        have hend_vs : ∀ (k : ℕ) (hk : k < vs.length), pathEnd p (qs.take k) = vs[k]'hk := by
          intro k hk
          cases k with
          | zero => rfl
          | succ k =>
            have hkqs : k < qs.length := by simp only [vs, List.length_cons] at hk; omega
            have htake : qs.take (k + 1) = qs.take k ++ [qs[k]'hkqs] :=
              List.take_succ_eq_append_getElem hkqs
            rw [htake, pathEnd_append, pathEnd_cons, pathEnd_nil]
            rfl
        have hmid_eq : qs₁ ++ qs₂ = qs.take j := by
          have h1 : (qs.take j).take i = qs₁ := by
            simp only [qs₁, List.take_take, min_eq_left (Nat.le_of_lt hij')]
          have h2 : (qs.take j).drop i = qs₂ := by simp only [qs₂, List.drop_take]
          rw [← h1, ← h2, List.take_append_drop]
        have hvi : pathEnd p qs₁ = vs[i]'hi := hend_vs i hi
        have hvj : pathEnd (pathEnd p qs₁) qs₂ = vs[j]'hj := by
          rw [← pathEnd_append, hmid_eq]; exact hend_vs j hj
        have hloop_end : pathEnd (pathEnd p qs₁) qs₂ = pathEnd p qs₁ :=
          hvj.trans (heqv.symm.trans hvi.symm)
        have hloop_conj : WordConjugate (G.walkOutL (pathEnd p qs₁) w₂ qs₂)
            (G.walkOutR (pathEnd p qs₁) w₂ qs₂) :=
          hconj (pathEnd p qs₁) w₂ qs₂ hwalk23.1 hloop_end
        have hloop_len_eq : (G.walkOutL (pathEnd p qs₁) w₂ qs₂).length =
            (G.walkOutR (pathEnd p qs₁) w₂ qs₂).length :=
          wordConjugate_length_eq hloop_conj
        have hwalk_short : G.IsWalk p (w₁ ++ w₃) (qs₁ ++ qs₃) :=
          (G.isWalk_append hlen1).mpr ⟨hwalk_split.1, hloop_end ▸ hwalk23.2⟩
        have hshort_lt : (w₁ ++ w₃).length < n := by
          simp only [w₁, w₃, List.length_append, List.length_take, List.length_drop]
          omega
        have hih := ih (w₁ ++ w₃).length hshort_lt p (w₁ ++ w₃) (qs₁ ++ qs₃) rfl hwalk_short
        have hL_full : (G.walkOutL p w' qs).length =
            (G.walkOutL p (w₁ ++ w₃) (qs₁ ++ qs₃)).length +
              (G.walkOutL (pathEnd p qs₁) w₂ qs₂).length := by
          conv_lhs => rw [hw_split, hqs_split]
          rw [G.walkOutL_append hlen1, G.walkOutL_append hlen2, G.walkOutL_append hlen1, hloop_end]
          simp only [List.length_append]; omega
        have hR_full : (G.walkOutR p w' qs).length =
            (G.walkOutR p (w₁ ++ w₃) (qs₁ ++ qs₃)).length +
              (G.walkOutR (pathEnd p qs₁) w₂ qs₂).length := by
          conv_lhs => rw [hw_split, hqs_split]
          rw [G.walkOutR_append hlen1, G.walkOutR_append hlen2, G.walkOutR_append hlen1, hloop_end]
          simp only [List.length_append]; omega
        omega
  obtain ⟨qs, hw, _, hL, hR⟩ := hrun_walk M.start w q U V h0 h1
  rw [← hL, ← hR]
  exact hwalk_lag w.length M.start w qs rfl hw

end PrefixLagBound

section BoundedLagNFA

variable {Q A B : Type*}

/-- State type of the bounded-lag `k`-closeness NFA. -/
abbrev BoundedLagState (Q B : Type*) [Fintype B] [DecidableEq B] (lagBound k : ℕ) : Type _ :=
  Q × Fin (k + 1) ×
    {w : List B // w ∈ boundedWords (lagBound + k + 1)} ×
    {w : List B // w ∈ boundedWords (lagBound + k + 1)}

/-- Computable real-time NFA checking whether two sequential transducers sharing `M` have edit
distance `≤ k` (for any metric `d ∈ {lcs, lev, dl}`), tracking partial unmatched buffers up to
length `lagBound + k + 1`. -/
def boundedLagNFA [DecidableEq Q] [Fintype B] [DecidableEq B]
    (d : EditMetric) (M : SeqAutomaton Q A) (out₀ out₁ : Q → A → List B)
    (fin₀ fin₁ : Q → List B) (lagBound k : ℕ) :
    RealTimeNFA (BoundedLagState Q B lagBound k) A where
  init s := decide (s.1 = M.start ∧ s.2.1.1 = 0 ∧ s.2.2.1.1 = [] ∧ s.2.2.2.1 = [])
  step s a t :=
    match M.step s.1 a with
    | none => false
    | some q' =>
      let u := s.2.2.1.1 ++ out₀ s.1 a
      let v := s.2.2.2.1 ++ out₁ s.1 a
      decide (t.1 = q') && decide (s.2.1.1 ≤ t.2.1.1) &&
        (List.range (u.length + 1)).any fun i ↦
          (List.range (v.length + 1)).any fun j ↦
            decide (t.2.2.1.1 = u.drop i ∧ t.2.2.2.1 = v.drop j ∧
              wordDist d (u.take i) (v.take j) ≤ t.2.1.1 - s.2.1.1)
  accept s := M.accept s.1 &&
    decide (wordDist d (s.2.2.1.1 ++ fin₀ s.1) (s.2.2.2.1 ++ fin₁ s.1) ≤ k - s.2.1.1)

private theorem unifiedOp_len_bounds [DecidableEq B] (o : UnifiedOp B) :
    1 ≤ o.src.length + o.tgt.length ∧ o.src.length ≤ o.cost + 1 ∧ o.tgt.length ≤ o.cost + 1 := by
  cases o with
  | del a => simp
  | ins b => simp
  | sub a b =>
    by_cases h : a = b <;> simp [h]
  | cross a₁ uMid a₂ b₂ vMid b₁ =>
    simp only [UnifiedOp.src_cross, UnifiedOp.tgt_cross, UnifiedOp.cost_cross,
      List.length_cons, List.length_append, List.length_nil]
    omega

/-- Largest prefix length `m ≤ scr.length` whose `src` and `tgt` lengths fit inside `(a, b)`. -/
private def maxFitIdx (scr : UnifiedScript B) (a b : ℕ) : ℕ :=
  match scr with
  | [] => 0
  | o :: rest =>
    if o.src.length ≤ a ∧ o.tgt.length ≤ b then
      1 + maxFitIdx rest (a - o.src.length) (b - o.tgt.length)
    else 0

private theorem maxFitIdx_spec (scr : UnifiedScript B) (a b : ℕ) :
    let m := maxFitIdx scr a b
    m ≤ scr.length ∧
    (UnifiedScript.src (scr.take m)).length ≤ a ∧
    (UnifiedScript.tgt (scr.take m)).length ≤ b ∧
    (m < scr.length →
      a < (UnifiedScript.src (scr.take (m + 1))).length ∨
      b < (UnifiedScript.tgt (scr.take (m + 1))).length) := by
  induction scr generalizing a b with
  | nil => simp [maxFitIdx]
  | cons o rest ih =>
    dsimp only [maxFitIdx]
    split_ifs with hfit
    · set m' := maxFitIdx rest (a - o.src.length) (b - o.tgt.length)
      obtain ⟨hle, hsrc, htgt, hmax⟩ := ih (a - o.src.length) (b - o.tgt.length)
      change m' ≤ rest.length at hle
      change (UnifiedScript.src (rest.take m')).length ≤ a - o.src.length at hsrc
      change (UnifiedScript.tgt (rest.take m')).length ≤ b - o.tgt.length at htgt
      change m' < rest.length → a - o.src.length < (UnifiedScript.src (rest.take (m' + 1))).length ∨
        b - o.tgt.length < (UnifiedScript.tgt (rest.take (m' + 1))).length at hmax
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · rw [Nat.add_comm 1 m', List.take_succ_cons]
        have heq : UnifiedScript.src (o :: rest.take m') =
            o.src ++ UnifiedScript.src (rest.take m') := rfl
        rw [heq, List.length_append]; omega
      · rw [Nat.add_comm 1 m', List.take_succ_cons]
        have heq : UnifiedScript.tgt (o :: rest.take m') =
            o.tgt ++ UnifiedScript.tgt (rest.take m') := rfl
        rw [heq, List.length_append]; omega
      · intro hlt
        simp only [List.length_cons] at hlt
        have hlt' : m' < rest.length := by omega
        rcases hmax hlt' with hs | ht
        · left
          rw [show 1 + m' + 1 = (m' + 1) + 1 by omega, List.take_succ_cons]
          have heq : UnifiedScript.src (o :: rest.take (m' + 1)) =
              o.src ++ UnifiedScript.src (rest.take (m' + 1)) := rfl
          rw [heq, List.length_append]; omega
        · right
          rw [show 1 + m' + 1 = (m' + 1) + 1 by omega, List.take_succ_cons]
          have heq : UnifiedScript.tgt (o :: rest.take (m' + 1)) =
              o.tgt ++ UnifiedScript.tgt (rest.take (m' + 1)) := rfl
          rw [heq, List.length_append]; omega
    · refine ⟨Nat.zero_le _, by simp, by simp, fun _ ↦ ?_⟩
      simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, UnifiedScript.src_cons,
        UnifiedScript.src_nil, UnifiedScript.tgt_cons, UnifiedScript.tgt_nil, List.append_nil]
      push Not at hfit
      by_cases ha : o.src.length ≤ a
      · exact Or.inr (hfit ha)
      · exact Or.inl (Nat.lt_of_not_ge ha)

private theorem maxFitIdx_mono (scr : UnifiedScript B) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    maxFitIdx scr a₁ b₁ ≤ maxFitIdx scr a₂ b₂ := by
  induction scr generalizing a₁ a₂ b₁ b₂ with
  | nil => rfl
  | cons o rest ih =>
    dsimp only [maxFitIdx]
    split_ifs with h1 h2
    · have := ih (a₁ := a₁ - o.src.length) (a₂ := a₂ - o.src.length)
        (b₁ := b₁ - o.tgt.length) (b₂ := b₂ - o.tgt.length) (by omega) (by omega)
      omega
    · exact absurd ⟨h1.1.trans ha, h1.2.trans hb⟩ h2
    · exact Nat.zero_le _
    · exact Nat.zero_le _

private theorem maxFitIdx_zero (scr : UnifiedScript B) :
    maxFitIdx scr 0 0 = 0 := by
  cases scr with
  | nil => rfl
  | cons o rest =>
    cases o <;> simp [maxFitIdx]

/-- Soundness of `boundedLagNFA` (holds unconditionally, even without a prefix-lag bound). -/
theorem boundedLagNFA_sound [DecidableEq Q] [Fintype B] [DecidableEq B]
    (d : EditMetric) (M : SeqAutomaton Q A) (out₀ out₁ : Q → A → List B)
    (fin₀ fin₁ : Q → List B) (lagBound k : ℕ) {w : List A}
    (hw : w ∈ (boundedLagNFA d M out₀ out₁ fin₀ fin₁ lagBound k).lang) :
    ∃ v₀ v₁, (M.withOutputs out₀ fin₀).eval w = some v₀ ∧
      (M.withOutputs out₁ fin₁).eval w = some v₁ ∧ wordDist d v₀ v₁ ≤ k := by
  let N := boundedLagNFA d M out₀ out₁ fin₀ fin₁ lagBound k
  let T₀ := M.withOutputs out₀ fin₀
  let T₁ := M.withOutputs out₁ fin₁
  obtain ⟨s₀, ss, hinit, hrun, hacc⟩ := hw
  simp only [boundedLagNFA, decide_eq_true_eq] at hinit
  have hinv : ∀ (w' : List A) (s : BoundedLagState Q B lagBound k)
      (rs : List (BoundedLagState Q B lagBound k)) (U_done V_done : List B),
      wordDist d U_done V_done ≤ s.2.1.1 →
      N.IsRunFrom s w' rs →
      ∃ U_fin V_fin,
        T₀.runFrom s.1 w' = some ((pathEnd s rs).1, U_fin) ∧
        T₁.runFrom s.1 w' = some ((pathEnd s rs).1, V_fin) ∧
        ∃ Ud Vd,
          U_done ++ s.2.2.1.1 ++ U_fin = Ud ++ (pathEnd s rs).2.2.1.1 ∧
          V_done ++ s.2.2.2.1 ++ V_fin = Vd ++ (pathEnd s rs).2.2.2.1 ∧
          wordDist d Ud Vd ≤ (pathEnd s rs).2.1.1 := by
    intro w'
    induction w' with
    | nil =>
      intro s rs Ud Vd hd hr
      cases rs with
      | nil => exact ⟨[], [], rfl, rfl, Ud, Vd, by simp, by simp, hd⟩
      | cons _ _ => exact hr.elim
    | cons a w' ih =>
      intro s rs Ud Vd hd hr
      cases rs with
      | nil => exact hr.elim
      | cons s' rs =>
        have hstep := hr.1
        simp only [N, boundedLagNFA] at hstep
        cases hm : M.step s.1 a with
        | none => rw [hm] at hstep; cases hstep
        | some q' =>
          rw [hm] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hstep
          obtain ⟨⟨hq', hc_le⟩, i, hi, j, hj, hU', hV', hdist_step⟩ := hstep
          let u := s.2.2.1.1 ++ out₀ s.1 a
          let v := s.2.2.2.1 ++ out₁ s.1 a
          let Ud' := Ud ++ u.take i
          let Vd' := Vd ++ v.take j
          have hd' : wordDist d Ud' Vd' ≤ s'.2.1.1 := by
            have h1 : wordDist d Ud' Vd' ≤ wordDist d Ud Vd + wordDist d (u.take i) (v.take j) :=
              wordDist_append_le d Ud (u.take i) Vd (v.take j)
            change wordDist d (u.take i) (v.take j) ≤ s'.2.1.1 - s.2.1.1 at hdist_step
            omega
          obtain ⟨Uf, Vf, hT0, hT1, Ud2, Vd2, hU2, hV2, hd2⟩ := ih s' rs Ud' Vd' hd' hr.2
          refine ⟨out₀ s.1 a ++ Uf, out₁ s.1 a ++ Vf, ?_, ?_, Ud2, Vd2, ?_, ?_, hd2⟩
          · rw [SeqTransducer.runFrom_cons]
            change (match (M.step s.1 a).map fun r ↦ (r, out₀ s.1 a) with
              | none => none
              | some (r, v) => (T₀.runFrom r w').map fun x : Q × List B ↦ (x.1, v ++ x.2)) = _
            rw [hm, Option.map_some]; dsimp only; rw [← hq', hT0, Option.map_some]; rfl
          · rw [SeqTransducer.runFrom_cons]
            change (match (M.step s.1 a).map fun r ↦ (r, out₁ s.1 a) with
              | none => none
              | some (r, v) => (T₁.runFrom r w').map fun x : Q × List B ↦ (x.1, v ++ x.2)) = _
            rw [hm, Option.map_some]; dsimp only; rw [← hq', hT1, Option.map_some]; rfl
          · rw [pathEnd_cons, ← hU2]
            calc Ud ++ s.2.2.1.1 ++ (out₀ s.1 a ++ Uf)
                = Ud ++ ((u.take i ++ u.drop i) ++ Uf) := by
                  rw [List.take_append_drop]; simp [u, List.append_assoc]
              _ = Ud' ++ s'.2.2.1.1 ++ Uf := by simp [Ud', hU', u, List.append_assoc]
          · rw [pathEnd_cons, ← hV2]
            calc Vd ++ s.2.2.2.1 ++ (out₁ s.1 a ++ Vf)
                = Vd ++ ((v.take j ++ v.drop j) ++ Vf) := by
                  rw [List.take_append_drop]; simp [v, List.append_assoc]
              _ = Vd' ++ s'.2.2.2.1 ++ Vf := by simp [Vd', hV', v, List.append_assoc]
  obtain ⟨Uf, Vf, hT0, hT1, Ud, Vd, hUeq, hVeq, hd⟩ := hinv w s₀ ss [] [] (by simp) hrun
  rw [hinit.1] at hT0 hT1
  rw [hinit.2.2.1, List.nil_append, List.nil_append] at hUeq
  rw [hinit.2.2.2, List.nil_append, List.nil_append] at hVeq
  simp only [boundedLagNFA, Bool.and_eq_true, decide_eq_true_eq] at hacc
  refine ⟨Uf ++ fin₀ (pathEnd s₀ ss).1, Vf ++ fin₁ (pathEnd s₀ ss).1, ?_, ?_, ?_⟩
  · rw [T₀.eval_of_runFrom_some hT0]; simp [T₀, hacc.1]
  · rw [T₁.eval_of_runFrom_some hT1]; simp [T₁, hacc.1]
  · rw [hUeq, hVeq, List.append_assoc, List.append_assoc]
    have htri := wordDist_append_le d Ud ((pathEnd s₀ ss).2.2.1.1 ++ fin₀ (pathEnd s₀ ss).1)
      Vd ((pathEnd s₀ ss).2.2.2.1 ++ fin₁ (pathEnd s₀ ss).1)
    have hcle : (pathEnd s₀ ss).2.1.1 ≤ k := Nat.le_of_lt_succ (pathEnd s₀ ss).2.1.2
    omega

/-- Exact language characterization of `boundedLagNFA` whenever prefix outputs satisfy
`lagBound`. -/
theorem boundedLagNFA_lang [DecidableEq Q] [Fintype B] [DecidableEq B]
    (d : EditMetric) (M : SeqAutomaton Q A) (out₀ out₁ : Q → A → List B)
    (fin₀ fin₁ : Q → List B) (lagBound k : ℕ)
    (hlag : ∀ (w' : List A) (q' : Q) (U' V' : List B),
      (M.withOutputs out₀ fin₀).runFrom M.start w' = some (q', U') →
      (M.withOutputs out₁ fin₁).runFrom M.start w' = some (q', V') →
      U'.length ≤ V'.length + lagBound ∧ V'.length ≤ U'.length + lagBound) :
    (boundedLagNFA d M out₀ out₁ fin₀ fin₁ lagBound k).lang =
      {w | ∃ v₀ v₁, (M.withOutputs out₀ fin₀).eval w = some v₀ ∧
        (M.withOutputs out₁ fin₁).eval w = some v₁ ∧ wordDist d v₀ v₁ ≤ k} := by
  let N := boundedLagNFA d M out₀ out₁ fin₀ fin₁ lagBound k
  let T₀ := M.withOutputs out₀ fin₀
  let T₁ := M.withOutputs out₁ fin₁
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact boundedLagNFA_sound d M out₀ out₁ fin₀ fin₁ lagBound k
  · rintro ⟨v₀, v₁, hev0, hev1, hdist⟩
    rw [SeqTransducer.eval_eq_some_iff] at hev0 hev1
    obtain ⟨q0, u0, hr0, hacc_p0, hv0_eq⟩ := hev0
    obtain ⟨q1, u1, hr1, _, hv1_eq⟩ := hev1
    have hcases : ∃ (p0 p1 : Q × List B), T₀.runFrom M.start w = some p0 ∧
        T₁.runFrom M.start w = some p1 ∧ M.accept p0.1 = true ∧
        p0.2 ++ fin₀ p0.1 = v₀ ∧ p1.2 ++ fin₁ p1.1 = v₁ :=
      ⟨(q0, u0), (q1, u1), hr0, hr1, hacc_p0, hv0_eq.symm, hv1_eq.symm⟩
    obtain ⟨p0, p1, hr0, hr1, hacc_p0, hv0_eq, hv1_eq'⟩ := hcases
    have hqeq : p0.1 = p1.1 := by
      have h1 := T₀.runFrom_fst M.start w
      have h2 := T₁.runFrom_fst M.start w
      rw [hr0, M.withOutputs_underlying] at h1
      rw [hr1, M.withOutputs_underlying] at h2
      exact Option.some.inj (h1.trans h2.symm)
    have hv1_eq : p1.2 ++ fin₁ p0.1 = v₁ := hqeq.symm ▸ hv1_eq'
    obtain ⟨scr, hall, hsrc, htgt, hcost⟩ :=
      (wordDist_le_iff_exists_unifiedScript (d := d)).mp hdist
    -- Shared buffer bound helper for any prefix `(w_pre, q, U, V)` with `U <+: v₀`
    have hbuf_ok : ∀ (w_pre : List A) (q : Q) (U V : List B),
        T₀.runFrom M.start w_pre = some (q, U) →
        T₁.runFrom M.start w_pre = some (q, V) →
        U.length ≤ v₀.length →
        let m := maxFitIdx scr U.length V.length
        let sU := U.drop (UnifiedScript.src (scr.take m)).length
        let sV := V.drop (UnifiedScript.tgt (scr.take m)).length
        UnifiedScript.cost (scr.take m) ≤ k ∧
        sU ∈ boundedWords (lagBound + k + 1) ∧
        sV ∈ boundedWords (lagBound + k + 1) := by
      intro w_pre q U V hpre0 hpre1 hU_le_v0
      set m := maxFitIdx scr U.length V.length
      set sU := U.drop (UnifiedScript.src (scr.take m)).length
      set sV := V.drop (UnifiedScript.tgt (scr.take m)).length
      set c := UnifiedScript.cost (scr.take m)
      obtain ⟨hm_le, hmU, hmV, hm_max⟩ := maxFitIdx_spec scr U.length V.length
      change m ≤ scr.length at hm_le
      change (UnifiedScript.src (scr.take m)).length ≤ U.length at hmU
      change (UnifiedScript.tgt (scr.take m)).length ≤ V.length at hmV
      change m < scr.length →
        U.length < (UnifiedScript.src (scr.take (m + 1))).length ∨
        V.length < (UnifiedScript.tgt (scr.take (m + 1))).length at hm_max
      have hc_le : c ≤ k := by
        have hsp : scr = scr.take m ++ scr.drop m := (List.take_append_drop m scr).symm
        have h1 := congrArg UnifiedScript.cost hsp
        rw [UnifiedScript.cost_append] at h1
        change UnifiedScript.cost scr = c + UnifiedScript.cost (scr.drop m) at h1
        omega
      have hlag_uv := hlag w_pre q U V hpre0 hpre1
      have hdiff_scr := UnifiedScript.length_diff_le_cost (scr.take m)
      change (UnifiedScript.src (scr.take m)).length ≤
          (UnifiedScript.tgt (scr.take m)).length + c ∧
        (UnifiedScript.tgt (scr.take m)).length ≤
          (UnifiedScript.src (scr.take m)).length + c at hdiff_scr
      have hrem_bd : sU.length ≤ k - c ∨ sV.length ≤ k - c := by
        by_cases hlt : m < scr.length
        · have hoc_le : (scr[m]'hlt).cost ≤ k - c := by
            have hsp : scr = scr.take (m + 1) ++ scr.drop (m + 1) :=
              (List.take_append_drop (m + 1) scr).symm
            have htk : scr.take (m + 1) = scr.take m ++ [scr[m]'hlt] :=
              List.take_succ_eq_append_getElem hlt
            have h1 := congrArg UnifiedScript.cost hsp
            rw [htk, UnifiedScript.cost_append, UnifiedScript.cost_append] at h1
            have hsingle : UnifiedScript.cost [scr[m]'hlt] = (scr[m]'hlt).cost := by simp
            rw [hsingle] at h1
            change UnifiedScript.cost scr =
              c + (scr[m]'hlt).cost + UnifiedScript.cost (scr.drop (m + 1)) at h1
            omega
          rcases hm_max hlt with hs | ht
          · left
            have htk : scr.take (m + 1) = scr.take m ++ [scr[m]'hlt] :=
              List.take_succ_eq_append_getElem hlt
            rw [htk, UnifiedScript.src_append, List.length_append] at hs
            have hsingle : UnifiedScript.src [scr[m]'hlt] = (scr[m]'hlt).src := by simp
            rw [hsingle] at hs
            have h2 := (unifiedOp_len_bounds (scr[m]'hlt)).2.1
            have hsU_len : sU.length = U.length - (UnifiedScript.src (scr.take m)).length :=
              List.length_drop ..
            omega
          · right
            have htk : scr.take (m + 1) = scr.take m ++ [scr[m]'hlt] :=
              List.take_succ_eq_append_getElem hlt
            rw [htk, UnifiedScript.tgt_append, List.length_append] at ht
            have hsingle : UnifiedScript.tgt [scr[m]'hlt] = (scr[m]'hlt).tgt := by simp
            rw [hsingle] at ht
            have h2 := (unifiedOp_len_bounds (scr[m]'hlt)).2.2
            have hsV_len : sV.length = V.length - (UnifiedScript.tgt (scr.take m)).length :=
              List.length_drop ..
            omega
        · have hmeq : m = scr.length := by omega
          have htake_all : scr.take m = scr := by rw [hmeq, List.take_length]
          have hsU_len : sU.length = U.length - (UnifiedScript.src (scr.take m)).length :=
            List.length_drop ..
          rw [htake_all, hsrc] at hmU hsU_len
          left; omega
      have hsU_len : sU.length = U.length - (UnifiedScript.src (scr.take m)).length :=
        List.length_drop ..
      have hsV_len : sV.length = V.length - (UnifiedScript.tgt (scr.take m)).length :=
        List.length_drop ..
      refine ⟨hc_le, ?_, ?_⟩
      · rw [mem_boundedWords_iff]
        change sU.length ≤ lagBound + k + 1
        omega
      · rw [mem_boundedWords_iff]
        change sV.length ≤ lagBound + k + 1
        omega
    have hbuild : ∀ (w_suf w_pre : List A) (q : Q) (U V : List B),
        w = w_pre ++ w_suf →
        T₀.runFrom M.start w_pre = some (q, U) →
        T₁.runFrom M.start w_pre = some (q, V) →
        let m := maxFitIdx scr U.length V.length
        let sU := U.drop (UnifiedScript.src (scr.take m)).length
        let sV := V.drop (UnifiedScript.tgt (scr.take m)).length
        let c := UnifiedScript.cost (scr.take m)
        ∃ (hc : c < k + 1) (hsU : sU ∈ boundedWords (lagBound + k + 1))
          (hsV : sV ∈ boundedWords (lagBound + k + 1))
          (rs : List (BoundedLagState Q B lagBound k)),
          N.IsRunFrom (q, ⟨c, hc⟩, ⟨sU, hsU⟩, ⟨sV, hsV⟩) w_suf rs ∧
          N.accept (pathEnd (q, ⟨c, hc⟩, ⟨sU, hsU⟩, ⟨sV, hsV⟩) rs) = true := by
      intro w_suf
      induction w_suf with
      | nil =>
        intro w_pre q U V hw_eq hpre0 hpre1
        rw [List.append_nil] at hw_eq; subst hw_eq
        rw [hpre0] at hr0; rw [hpre1] at hr1
        cases hr0; cases hr1
        dsimp only at hv0_eq hv1_eq
        let m := maxFitIdx scr U.length V.length
        let sU := U.drop (UnifiedScript.src (scr.take m)).length
        let sV := V.drop (UnifiedScript.tgt (scr.take m)).length
        let c := UnifiedScript.cost (scr.take m)
        obtain ⟨hm_le, hmU, hmV, _⟩ := maxFitIdx_spec scr U.length V.length
        obtain ⟨hc_le, hsU_mem, hsV_mem⟩ :=
          hbuf_ok w q U V hpre0 hpre1 (by rw [← hv0_eq, List.length_append]; omega)
        refine ⟨Nat.lt_succ_of_le hc_le, hsU_mem, hsV_mem, [], trivial, ?_⟩
        simp only [N, boundedLagNFA, pathEnd_nil, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hacc_p0, ?_⟩
        have hscr_split : scr = scr.take m ++ scr.drop m := (List.take_append_drop m scr).symm
        have hsrc_split : U ++ fin₀ q =
            UnifiedScript.src (scr.take m) ++ UnifiedScript.src (scr.drop m) := by
          rw [← UnifiedScript.src_append, ← hscr_split, hsrc, ← hv0_eq]
        have htgt_split : V ++ fin₁ q =
            UnifiedScript.tgt (scr.take m) ++ UnifiedScript.tgt (scr.drop m) := by
          rw [← UnifiedScript.tgt_append, ← hscr_split, htgt, ← hv1_eq]
        have hpreU : UnifiedScript.src (scr.take m) ++ sU = U := by
          have h1 := congrArg (List.take (UnifiedScript.src (scr.take m)).length) hsrc_split
          rw [List.take_left, List.take_append_of_le_length hmU] at h1
          rw [← h1]; exact List.take_append_drop _ U
        have hpreV : UnifiedScript.tgt (scr.take m) ++ sV = V := by
          have h1 := congrArg (List.take (UnifiedScript.tgt (scr.take m)).length) htgt_split
          rw [List.take_left, List.take_append_of_le_length hmV] at h1
          rw [← h1]; exact List.take_append_drop _ V
        have hrem_src : UnifiedScript.src (scr.drop m) = sU ++ fin₀ q :=
          List.append_cancel_left (by rw [← hsrc_split, ← List.append_assoc, hpreU])
        have hrem_tgt : UnifiedScript.tgt (scr.drop m) = sV ++ fin₁ q :=
          List.append_cancel_left (by rw [← htgt_split, ← List.append_assoc, hpreV])
        have hrem_all : UnifiedScript.Allowed d (scr.drop m) :=
          (UnifiedScript.allowed_append.mp (hscr_split ▸ hall)).2
        have hrem_cost : UnifiedScript.cost (scr.drop m) ≤ k - c := by
          have := congrArg UnifiedScript.cost hscr_split
          rw [UnifiedScript.cost_append] at this; omega
        exact (wordDist_le_iff_exists_unifiedScript (d := d)).mpr
          ⟨scr.drop m, hrem_all, hrem_src, hrem_tgt, hrem_cost⟩
      | cons a w_suf ih =>
        intro w_pre q U V hw_eq hpre0 hpre1
        have hstepM : ∃ q', M.step q a = some q' := by
          have hm1 := T₀.runFrom_fst M.start w
          have hm2 := T₀.runFrom_fst M.start w_pre
          rw [hr0, M.withOutputs_underlying] at hm1
          rw [hpre0, M.withOutputs_underlying] at hm2
          rw [hw_eq, M.runFrom_append, ← hm2] at hm1
          simp only [Option.map_some, Option.bind_some, SeqAutomaton.runFrom_cons] at hm1
          cases hs : M.step q a with
          | none => rw [hs] at hm1; simp at hm1
          | some q' => exact ⟨q', rfl⟩
        obtain ⟨q', hq'⟩ := hstepM
        have hpre0' : T₀.runFrom M.start (w_pre ++ [a]) = some (q', U ++ out₀ q a) := by
          rw [T₀.runFrom_append, hpre0, Option.bind_some]
          rw [SeqTransducer.runFrom_cons]
          change ((match (M.step q a).map fun r ↦ (r, out₀ q a) with
            | none => none
            | some (r, v) => (T₀.runFrom r []).map fun x : Q × List B ↦ (x.1, v ++ x.2)).map
              fun x : Q × List B ↦ (x.1, U ++ x.2)) = _
          rw [hq', Option.map_some]; simp [SeqTransducer.runFrom_nil]
        have hpre1' : T₁.runFrom M.start (w_pre ++ [a]) = some (q', V ++ out₁ q a) := by
          rw [T₁.runFrom_append, hpre1, Option.bind_some]
          rw [SeqTransducer.runFrom_cons]
          change ((match (M.step q a).map fun r ↦ (r, out₁ q a) with
            | none => none
            | some (r, v) => (T₁.runFrom r []).map fun x : Q × List B ↦ (x.1, v ++ x.2)).map
              fun x : Q × List B ↦ (x.1, V ++ x.2)) = _
          rw [hq', Option.map_some]; simp [SeqTransducer.runFrom_nil]
        have hw_eq' : w = (w_pre ++ [a]) ++ w_suf := by
          rw [hw_eq, List.append_assoc]; rfl
        obtain ⟨hc', hsU', hsV', rs, hrun_next, hacc_next⟩ :=
          ih (w_pre ++ [a]) q' (U ++ out₀ q a) (V ++ out₁ q a) hw_eq' hpre0' hpre1'
        set m := maxFitIdx scr U.length V.length
        set m' := maxFitIdx scr (U ++ out₀ q a).length (V ++ out₁ q a).length
        set sU := U.drop (UnifiedScript.src (scr.take m)).length
        set sV := V.drop (UnifiedScript.tgt (scr.take m)).length
        set c := UnifiedScript.cost (scr.take m)
        obtain ⟨hm_le, hmU, hmV, _⟩ := maxFitIdx_spec scr U.length V.length
        obtain ⟨hm'_le, hm'U, hm'V, _⟩ :=
          maxFitIdx_spec scr (U ++ out₀ q a).length (V ++ out₁ q a).length
        have hm_mono : m ≤ m' := maxFitIdx_mono scr
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        have hU_pref : ∃ sufU, U ++ sufU = v₀ := by
          have hrun := T₀.runFrom_append M.start w_pre (a :: w_suf)
          rw [← hw_eq, hr0, hpre0, Option.bind_some] at hrun
          cases hsuf : T₀.runFrom q (a :: w_suf) with
          | none => rw [hsuf] at hrun; simp at hrun
          | some ps =>
            rw [hsuf] at hrun
            simp only [Option.map_some, Option.some.injEq] at hrun
            have hsnd : p0.2 = U ++ ps.2 := congrArg Prod.snd hrun
            exact ⟨ps.2 ++ fin₀ p0.1, by rw [← List.append_assoc, ← hsnd, hv0_eq]⟩
        have hV_pref : ∃ sufV, V ++ sufV = v₁ := by
          have hrun := T₁.runFrom_append M.start w_pre (a :: w_suf)
          rw [← hw_eq, hr1, hpre1, Option.bind_some] at hrun
          cases hsuf : T₁.runFrom q (a :: w_suf) with
          | none => rw [hsuf] at hrun; simp at hrun
          | some ps =>
            rw [hsuf] at hrun
            simp only [Option.map_some, Option.some.injEq] at hrun
            have hsnd : p1.2 = V ++ ps.2 := congrArg Prod.snd hrun
            exact ⟨ps.2 ++ fin₁ p0.1, by rw [← List.append_assoc, ← hsnd, hv1_eq]⟩
        have hU'_pref : ∃ sufU', (U ++ out₀ q a) ++ sufU' = v₀ := by
          have hrun := T₀.runFrom_append M.start (w_pre ++ [a]) w_suf
          rw [← hw_eq', hr0, hpre0', Option.bind_some] at hrun
          cases hsuf : T₀.runFrom q' w_suf with
          | none => rw [hsuf] at hrun; simp at hrun
          | some ps =>
            rw [hsuf] at hrun
            simp only [Option.map_some, Option.some.injEq] at hrun
            have hsnd : p0.2 = U ++ out₀ q a ++ ps.2 := congrArg Prod.snd hrun
            exact ⟨ps.2 ++ fin₀ p0.1, by rw [← List.append_assoc, ← hsnd, hv0_eq]⟩
        have hV'_pref : ∃ sufV', (V ++ out₁ q a) ++ sufV' = v₁ := by
          have hrun := T₁.runFrom_append M.start (w_pre ++ [a]) w_suf
          rw [← hw_eq', hr1, hpre1', Option.bind_some] at hrun
          cases hsuf : T₁.runFrom q' w_suf with
          | none => rw [hsuf] at hrun; simp at hrun
          | some ps =>
            rw [hsuf] at hrun
            simp only [Option.map_some, Option.some.injEq] at hrun
            have hsnd : p1.2 = V ++ out₁ q a ++ ps.2 := congrArg Prod.snd hrun
            exact ⟨ps.2 ++ fin₁ p0.1, by rw [← List.append_assoc, ← hsnd, hv1_eq]⟩
        obtain ⟨hc_le, hsU_mem, hsV_mem⟩ := hbuf_ok w_pre q U V hpre0 hpre1 (by
          obtain ⟨sufU, hsufU⟩ := hU_pref; rw [← hsufU, List.length_append]; omega)
        let Δscr := (scr.drop m).take (m' - m)
        have htake_split : scr.take m' = scr.take m ++ Δscr := by
          have h1 : (scr.take m').take m = scr.take m := by
            rw [List.take_take, min_eq_left hm_mono]
          have h2 : (scr.take m').drop m = Δscr := by simp only [Δscr, List.drop_take]
          rw [← h1, ← h2, List.take_append_drop]
        have hΔ_all : UnifiedScript.Allowed d Δscr := by
          have hsp : scr = scr.take m' ++ scr.drop m' := (List.take_append_drop m' scr).symm
          have hall1 := (UnifiedScript.allowed_append.mp (hsp ▸ hall)).1
          rw [htake_split] at hall1
          exact (UnifiedScript.allowed_append.mp hall1).2
        have hcost_add : UnifiedScript.cost (scr.take m') = c + UnifiedScript.cost Δscr := by
          rw [htake_split, UnifiedScript.cost_append]
        have hpreU : UnifiedScript.src (scr.take m) ++ sU = U := by
          obtain ⟨sufU, hsufU⟩ := hU_pref
          have hsp : scr = scr.take m ++ scr.drop m := (List.take_append_drop m scr).symm
          have hv : U ++ sufU =
              UnifiedScript.src (scr.take m) ++ UnifiedScript.src (scr.drop m) := by
            rw [hsufU, ← hsrc, ← UnifiedScript.src_append, ← hsp]
          have h1 := congrArg (List.take (UnifiedScript.src (scr.take m)).length) hv
          rw [List.take_left, List.take_append_of_le_length hmU] at h1
          rw [← h1]; exact List.take_append_drop _ U
        have hpreV : UnifiedScript.tgt (scr.take m) ++ sV = V := by
          obtain ⟨sufV, hsufV⟩ := hV_pref
          have hsp : scr = scr.take m ++ scr.drop m := (List.take_append_drop m scr).symm
          have hv : V ++ sufV =
              UnifiedScript.tgt (scr.take m) ++ UnifiedScript.tgt (scr.drop m) := by
            rw [hsufV, ← htgt, ← UnifiedScript.tgt_append, ← hsp]
          have h1 := congrArg (List.take (UnifiedScript.tgt (scr.take m)).length) hv
          rw [List.take_left, List.take_append_of_le_length hmV] at h1
          rw [← h1]; exact List.take_append_drop _ V
        let sU' := (U ++ out₀ q a).drop (UnifiedScript.src (scr.take m')).length
        let sV' := (V ++ out₁ q a).drop (UnifiedScript.tgt (scr.take m')).length
        have hpreU' : UnifiedScript.src (scr.take m') ++ sU' = U ++ out₀ q a := by
          obtain ⟨sufU', hsufU'⟩ := hU'_pref
          have hsp : scr = scr.take m' ++ scr.drop m' := (List.take_append_drop m' scr).symm
          have hv : (U ++ out₀ q a) ++ sufU' =
              UnifiedScript.src (scr.take m') ++ UnifiedScript.src (scr.drop m') := by
            rw [hsufU', ← hsrc, ← UnifiedScript.src_append, ← hsp]
          have h1 := congrArg (List.take (UnifiedScript.src (scr.take m')).length) hv
          rw [List.take_left, List.take_append_of_le_length hm'U] at h1
          rw [← h1]; exact List.take_append_drop _ (U ++ out₀ q a)
        have hpreV' : UnifiedScript.tgt (scr.take m') ++ sV' = V ++ out₁ q a := by
          obtain ⟨sufV', hsufV'⟩ := hV'_pref
          have hsp : scr = scr.take m' ++ scr.drop m' := (List.take_append_drop m' scr).symm
          have hv : (V ++ out₁ q a) ++ sufV' =
              UnifiedScript.tgt (scr.take m') ++ UnifiedScript.tgt (scr.drop m') := by
            rw [hsufV', ← htgt, ← UnifiedScript.tgt_append, ← hsp]
          have h1 := congrArg (List.take (UnifiedScript.tgt (scr.take m')).length) hv
          rw [List.take_left, List.take_append_of_le_length hm'V] at h1
          rw [← h1]; exact List.take_append_drop _ (V ++ out₁ q a)
        have hbufU_eq : sU ++ out₀ q a = UnifiedScript.src Δscr ++ sU' :=
          List.append_cancel_left <| by
            calc UnifiedScript.src (scr.take m) ++ (sU ++ out₀ q a)
                = U ++ out₀ q a := by rw [← List.append_assoc, hpreU]
              _ = UnifiedScript.src (scr.take m') ++ sU' := hpreU'.symm
              _ = UnifiedScript.src (scr.take m) ++ (UnifiedScript.src Δscr ++ sU') := by
                  rw [htake_split, UnifiedScript.src_append, List.append_assoc]
        have hbufV_eq : sV ++ out₁ q a = UnifiedScript.tgt Δscr ++ sV' :=
          List.append_cancel_left <| by
            calc UnifiedScript.tgt (scr.take m) ++ (sV ++ out₁ q a)
                = V ++ out₁ q a := by rw [← List.append_assoc, hpreV]
              _ = UnifiedScript.tgt (scr.take m') ++ sV' := hpreV'.symm
              _ = UnifiedScript.tgt (scr.take m) ++ (UnifiedScript.tgt Δscr ++ sV') := by
                  rw [htake_split, UnifiedScript.tgt_append, List.append_assoc]
        refine ⟨Nat.lt_succ_of_le hc_le, hsU_mem, hsV_mem,
          (q', ⟨UnifiedScript.cost (scr.take m'), hc'⟩, ⟨sU', hsU'⟩, ⟨sV', hsV'⟩) :: rs,
          ⟨?_, hrun_next⟩, hacc_next⟩
        simp only [N, boundedLagNFA, hq', Bool.and_eq_true, decide_eq_true_eq,
          List.any_eq_true, List.mem_range]
        refine ⟨⟨trivial, by omega⟩, (UnifiedScript.src Δscr).length,
          by rw [hbufU_eq, List.length_append]; omega,
          (UnifiedScript.tgt Δscr).length,
          by rw [hbufV_eq, List.length_append]; omega,
          ?_, ?_, ?_⟩
        · rw [hbufU_eq, List.drop_left]
        · rw [hbufV_eq, List.drop_left]
        · rw [hbufU_eq, hbufV_eq, List.take_left, List.take_left]
          exact (wordDist_le_iff_exists_unifiedScript (d := d)).mpr
            ⟨Δscr, hΔ_all, rfl, rfl, by omega⟩
    obtain ⟨hc0, hsU0, hsV0, rs, hrun0, hacc0⟩ :=
      hbuild w [] M.start [] [] rfl rfl rfl
    have hm0 : maxFitIdx scr 0 0 = 0 := maxFitIdx_zero scr
    refine ⟨(M.start, ⟨UnifiedScript.cost (scr.take (maxFitIdx scr 0 0)), hc0⟩,
        ⟨[].drop _, hsU0⟩, ⟨[].drop _, hsV0⟩), rs, ?_, hrun0, hacc0⟩
    simp [boundedLagNFA, hm0]

end BoundedLagNFA

end Papers.arxiv_2605_06269
