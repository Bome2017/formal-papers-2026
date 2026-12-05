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

public import Papers.arxiv_2605_06269.ConjugacyMonoid
public import Papers.arxiv_2605_06269.Automata
import CslibFrontier.Algorithms.Lean.DFS.SCC
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# Paired-Output Graphs, SCC Delay Potentials, and Computable Loop-Conjugacy Decision

This module provides the graph-theoretic core used to prove Proposition `prop:levboundconj`
(`main.tex:296-298`) and Lemma `lem:compreldis` (`main.tex:672-674`):

* Free-monoid middle cancellation for word powers (`wordPow_cancel_middle`) and longest common
  prefix reduction (`reducePair`).
* Strongly connected component delay potentials (`SCCDelayPotential`) built from the Conjugacy
  Monoid Theorem (`ConjugacyMonoid.lean`).
* A computable decision procedure (`PairedGraph.decideAllSCCsConjugate`) testing whether every
  loop in a finite paired-output graph has conjugate outputs.
* A global walk edit-distance bound (`PairedGraph.exists_walkDist_bound_of_allLoopsConjugate`)
  via SCC condensation (`Cslib.Algorithms.Lean.DFS.sccs`).

## Main definitions

* `Papers.arxiv_2605_06269.reducePair`: strips the longest common prefix of two words.
* `Papers.arxiv_2605_06269.PairedGraph`: finite directed labeled graph with paired outputs.
* `Papers.arxiv_2605_06269.SCCDelayPotential`: consistent reduced-lag potential on an SCC.
* `Papers.arxiv_2605_06269.PairedGraph.decideAllSCCsConjugate`: computable loop-conjugacy test.

## Main results

* `Papers.arxiv_2605_06269.PairedGraph.decideAllSCCsConjugate_eq_true_iff`: soundness and
  completeness of `decideAllSCCsConjugate`.
* `Papers.arxiv_2605_06269.PairedGraph.exists_walkDist_bound_of_allLoopsConjugate`: uniform
  edit-distance bound on all walks of a loop-conjugate `PairedGraph`.
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Free-monoid cancellation for powers and longest common prefix reduction -/

section WordCancelAndReduce

variable {B : Type*}

/-- Middle cancellation for powers of a word: if `A ++ y = r^a`, `x ++ B' = r^b`, and
`x ++ y = r^c`, then `A ++ B' = r^(a + b - c)`. -/
theorem wordPow_cancel_middle {r A B' x y : List B} {a b c : ℕ}
    (h1 : A ++ y = wordPow r a) (h2 : x ++ B' = wordPow r b) (h3 : x ++ y = wordPow r c) :
    A ++ B' = wordPow r (a + b - c) := by
  by_cases hr : r = []
  · subst hr
    simp only [wordPow_nil] at h1 h2 ⊢
    have hA : A = [] := (List.append_eq_nil_iff.mp h1).1
    have hB : B' = [] := (List.append_eq_nil_iff.mp h2).2
    simp [hA, hB]
  · have hrpos : 0 < r.length := List.length_pos_of_ne_nil hr
    have hl1 : A.length + y.length = a * r.length := by
      have := congrArg List.length h1; simpa [length_wordPow] using this
    have hl2 : x.length + B'.length = b * r.length := by
      have := congrArg List.length h2; simpa [length_wordPow] using this
    have hl3 : x.length + y.length = c * r.length := by
      have := congrArg List.length h3; simpa [length_wordPow] using this
    have hc_le : c ≤ a + b := by
      have hmul : c * r.length ≤ (a + b) * r.length := by rw [Nat.add_mul]; omega
      exact (Nat.mul_le_mul_right_iff hrpos).mp hmul
    have hlen : (A ++ B').length = (wordPow r (a + b - c)).length := by
      rw [List.length_append, length_wordPow, Nat.sub_mul, Nat.add_mul]; omega
    apply List.ext_getElem hlen
    intro i hi1 hi2
    rw [wordPow_getElem hr (a + b - c) i hi2]
    by_cases hiA : i < A.length
    · rw [List.getElem_append_left hiA]
      have hiAy : i < (A ++ y).length := by simp only [List.length_append]; omega
      have hget : A[i]'hiA = (A ++ y)[i]'hiAy := (List.getElem_append_left hiA).symm
      rw [hget, List.getElem_of_eq h1 hiAy]
      exact wordPow_getElem hr a i (h1 ▸ hiAy)
    · have hiA' : A.length ≤ i := Nat.le_of_not_lt hiA
      rw [List.getElem_append_right hiA']
      have hsub : i - A.length < B'.length := by simp only [List.length_append] at hi1; omega
      have hxj : x.length + (i - A.length) < (x ++ B').length := by
        simp only [List.length_append]; omega
      have hget : B'[i - A.length]'hsub = (x ++ B')[x.length + (i - A.length)]'hxj := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      rw [hget, List.getElem_of_eq h2 hxj, wordPow_getElem hr b _ (h2 ▸ hxj)]
      congr 1
      have hmod_eq : (x.length + (i - A.length)) + a * r.length = i + c * r.length := by omega
      calc (x.length + (i - A.length)) % r.length
          = ((x.length + (i - A.length)) + a * r.length) % r.length := by
            rw [Nat.add_mul_mod_self_right]
        _ = (i + c * r.length) % r.length := by rw [hmod_eq]
        _ = i % r.length := Nat.add_mul_mod_self_right i c r.length

/-- Strip the longest common prefix of two words. -/
@[expose] def reducePair [DecidableEq B] : List B → List B → List B × List B
  | a :: u, b :: v => if a = b then reducePair u v else (a :: u, b :: v)
  | u, v => (u, v)

theorem reducePair_nil_left [DecidableEq B] (v : List B) : reducePair [] v = ([], v) := by
  cases v <;> rfl

theorem reducePair_nil_right [DecidableEq B] (u : List B) : reducePair u [] = (u, []) := by
  cases u <;> rfl

theorem reducePair_spec [DecidableEq B] (u v : List B) :
    ∃ w : List B, u = w ++ (reducePair u v).1 ∧ v = w ++ (reducePair u v).2 := by
  induction u generalizing v with
  | nil => exact ⟨[], by simp [reducePair_nil_left], by simp [reducePair_nil_left]⟩
  | cons a u ih =>
    cases v with
    | nil => exact ⟨[], by simp [reducePair_nil_right], by simp [reducePair_nil_right]⟩
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨w, hu, hv⟩ := ih v
        exact ⟨a :: w, by simpa [reducePair] using hu, by simpa [reducePair] using hv⟩
      · exact ⟨[], by simp [reducePair, hab], by simp [reducePair, hab]⟩

theorem reducePair_append_left [DecidableEq B] (w u v : List B) :
    reducePair (w ++ u) (w ++ v) = reducePair u v := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [reducePair, ih]

theorem reducePair_self [DecidableEq B] (w : List B) :
    reducePair w w = ([], []) := by
  simpa [reducePair_nil_left] using reducePair_append_left w [] []

theorem reducePair_append_right_self [DecidableEq B] (u v : List B) :
    reducePair u (u ++ v) = ([], v) := by
  simpa [reducePair_nil_left] using reducePair_append_left u [] v

theorem reducePair_append_left_self [DecidableEq B] (u v : List B) :
    reducePair (u ++ v) u = (v, []) := by
  simpa [reducePair_nil_right] using reducePair_append_left u v []

theorem reducePair_swap [DecidableEq B] (u v : List B) :
    (reducePair v u).swap = reducePair u v := by
  induction u generalizing v with
  | nil => rw [reducePair_nil_left, reducePair_nil_right]; rfl
  | cons a u ih =>
    cases v with
    | nil => rw [reducePair_nil_left, reducePair_nil_right]; rfl
    | cons b v =>
      by_cases hab : a = b
      · subst hab; simpa [reducePair] using ih v
      · have hba : b ≠ a := Ne.symm hab
        simp [reducePair, hab, hba]

theorem reducePair_prefix_comp [DecidableEq B] {u v W : List B}
    (hu : u <+: W) (hv : v <+: W) :
    (reducePair u v).1 = [] ∨ (reducePair u v).2 = [] := by
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨v', hv'⟩ := hv
  have heq : u ++ u' = v ++ v' := hu'.trans hv'.symm
  by_cases hlen : u.length ≤ v.length
  · have htake : u = v.take u.length := by
      have := congrArg (List.take u.length) heq
      rw [List.take_left, List.take_append_of_le_length hlen] at this
      exact this
    have hv_eq : v = u ++ v.drop u.length := by
      conv_lhs => rw [← List.take_append_drop u.length v]
      rw [← htake]
    rw [hv_eq, reducePair_append_right_self]
    exact Or.inl rfl
  · have hlen' : v.length ≤ u.length := Nat.le_of_not_ge hlen
    have htake : v = u.take v.length := by
      have := congrArg (List.take v.length) heq.symm
      rw [List.take_left, List.take_append_of_le_length hlen'] at this
      exact this
    have hu_eq : u = v ++ u.drop v.length := by
      conv_lhs => rw [← List.take_append_drop v.length u]
      rw [← htake]
    rw [hu_eq, reducePair_append_left_self]
    exact Or.inr rfl

theorem reducePair_step [DecidableEq B] (a b u v : List B) :
    reducePair ((reducePair a b).1 ++ u) ((reducePair a b).2 ++ v) =
      reducePair (a ++ u) (b ++ v) := by
  obtain ⟨w, ha, hb⟩ := reducePair_spec a b
  set p := reducePair a b
  have h1 : a ++ u = w ++ (p.1 ++ u) := by rw [ha, List.append_assoc]
  have h2 : b ++ v = w ++ (p.2 ++ v) := by rw [hb, List.append_assoc]
  rw [h1, h2, reducePair_append_left]

/-- Prefix characterization of conjugators: if `u ++ s = s ++ v` and `u ≠ []` with `|s| ≤ k`,
then `s = (wordPow u k).take s.length`. -/
theorem eq_take_wordPow_of_comm_right {u v s : List B} (hu : u ≠ []) {k : ℕ}
    (hcomm : u ++ s = s ++ v) (hsk : s.length ≤ k) :
    s = (wordPow u k).take s.length := by
  have hpow := wordPow_comm_of_comm hcomm k
  have hupos : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hle : s.length ≤ (wordPow u k).length := by
    rw [length_wordPow]
    calc s.length ≤ k := hsk
      _ = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * u.length := Nat.mul_le_mul_left k hupos
  have := congrArg (List.take s.length) hpow
  rw [List.take_append_of_le_length hle, List.take_left] at this
  exact this.symm

/-- Symmetric prefix characterization: if `s ++ u = v ++ s` and `v ≠ []` with `|s| ≤ k`,
then `s = (wordPow v k).take s.length`. -/
theorem eq_take_wordPow_of_comm_left {u v s : List B} (hv : v ≠ []) {k : ℕ}
    (hcomm : s ++ u = v ++ s) (hsk : s.length ≤ k) :
    s = (wordPow v k).take s.length :=
  eq_take_wordPow_of_comm_right hv hcomm.symm hsk

/-- Distance bound from a reduced-lag transition equation. -/
theorem wordDist_le_of_lag_eq [DecidableEq B] (d : EditMetric) {a₁ b₁ a₂ b₂ U V w : List B}
    (hL : a₁ ++ U = w ++ a₂) (hR : b₁ ++ V = w ++ b₂) :
    wordDist d U V ≤ a₁.length + b₁.length + a₂.length + b₂.length := by
  have h1 : wordDist d U (a₁ ++ U) ≤ a₁.length := by
    have ha := wordDist_append_right_le d [] a₁ U
    have hb := wordDist_le_length_add d [] a₁
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at ha hb
    exact ha.trans hb
  have h2 : wordDist d (w ++ a₂) (w ++ b₂) ≤ a₂.length + b₂.length :=
    (wordDist_append_left_le d w a₂ b₂).trans (wordDist_le_length_add d a₂ b₂)
  have h3 : wordDist d (b₁ ++ V) V ≤ b₁.length := by
    have ha := wordDist_append_right_le d b₁ [] V
    have hb := wordDist_le_length_add d b₁ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at ha hb
    exact ha.trans hb
  calc wordDist d U V
      ≤ wordDist d U (a₁ ++ U) + wordDist d (a₁ ++ U) V := wordDist_triangle d _ _ _
    _ ≤ wordDist d U (a₁ ++ U) + (wordDist d (w ++ a₂) (w ++ b₂) + wordDist d (b₁ ++ V) V) := by
        rw [hL, ← hR]; exact Nat.add_le_add_left (wordDist_triangle d _ _ _) _
    _ ≤ a₁.length + (a₂.length + b₂.length + b₁.length) := by omega
    _ = a₁.length + b₁.length + a₂.length + b₂.length := by omega

end WordCancelAndReduce

/-! ### Paired-output graphs, SCC delay potentials, and computable conjugacy test -/

section PairedGraphs

variable {V A B : Type*}

/-- A finite directed labeled graph with paired word outputs `(outL, outR)` on each edge. -/
@[ext] structure PairedGraph (V A B : Type*) where
  /-- Edge predicate `p —a→ q`. -/
  edge : V → A → V → Bool
  /-- Left output word on edge `(p, a, q)`. -/
  outL : V → A → V → List B
  /-- Right output word on edge `(p, a, q)`. -/
  outR : V → A → V → List B

/-- Swap the left and right outputs of a `PairedGraph`. -/
@[expose] def PairedGraph.swap (G : PairedGraph V A B) : PairedGraph V A B where
  edge := G.edge
  outL := G.outR
  outR := G.outL

/-- Underlying unlabeled directed graph of a `PairedGraph`. -/
def PairedGraph.edgeGraph [Fintype A] (G : PairedGraph V A B) (p q : V) : Bool :=
  decide (∃ a : A, G.edge p a q = true)

/-- Adjacency list of a `PairedGraph` for interfacing with `Cslib.Algorithms.Lean.DFS.SCC`. -/
def PairedGraph.adjList [Fintype A] (G : PairedGraph V A B) (vs : List V)
    (p : V) : List V :=
  vs.filter fun q ↦ G.edgeGraph p q

/-- Valid labeled walk in `G` from `p` along labels `w` visiting states `qs`. -/
@[expose] def PairedGraph.IsWalk (G : PairedGraph V A B) : V → List A → List V → Prop
  | _, [], [] => True
  | p, a :: w, q :: qs => G.edge p a q = true ∧ G.IsWalk q w qs
  | _, _, _ => False

@[simp] theorem PairedGraph.isWalk_nil_nil (G : PairedGraph V A B) (p : V) :
    G.IsWalk p [] [] ↔ True := Iff.rfl

@[simp] theorem PairedGraph.isWalk_nil_cons (G : PairedGraph V A B) (p q : V) (qs : List V) :
    G.IsWalk p [] (q :: qs) ↔ False := Iff.rfl

@[simp] theorem PairedGraph.isWalk_cons_nil (G : PairedGraph V A B) (p : V) (a : A) (w : List A) :
    G.IsWalk p (a :: w) [] ↔ False := Iff.rfl

theorem PairedGraph.isWalk_cons_cons (G : PairedGraph V A B) (p q : V) (a : A) (w : List A)
    (qs : List V) : G.IsWalk p (a :: w) (q :: qs) ↔ G.edge p a q = true ∧ G.IsWalk q w qs := Iff.rfl

/-- Left output accumulated along a walk in `G`. -/
@[expose] def PairedGraph.walkOutL (G : PairedGraph V A B) : V → List A → List V → List B
  | _, [], [] => []
  | p, a :: w, q :: qs => G.outL p a q ++ G.walkOutL q w qs
  | _, _, _ => []

@[simp] theorem PairedGraph.walkOutL_nil_nil (G : PairedGraph V A B) (p : V) :
    G.walkOutL p [] [] = [] := rfl

@[simp] theorem PairedGraph.walkOutL_cons_cons (G : PairedGraph V A B) (p q : V) (a : A)
    (w : List A) (qs : List V) :
    G.walkOutL p (a :: w) (q :: qs) = G.outL p a q ++ G.walkOutL q w qs := rfl

/-- Right output accumulated along a walk in `G`. -/
@[expose] def PairedGraph.walkOutR (G : PairedGraph V A B) : V → List A → List V → List B
  | _, [], [] => []
  | p, a :: w, q :: qs => G.outR p a q ++ G.walkOutR q w qs
  | _, _, _ => []

@[simp] theorem PairedGraph.walkOutR_nil_nil (G : PairedGraph V A B) (p : V) :
    G.walkOutR p [] [] = [] := rfl

@[simp] theorem PairedGraph.walkOutR_cons_cons (G : PairedGraph V A B) (p q : V) (a : A)
    (w : List A) (qs : List V) :
    G.walkOutR p (a :: w) (q :: qs) = G.outR p a q ++ G.walkOutR q w qs := rfl

theorem PairedGraph.isWalk_length {G : PairedGraph V A B} {p : V} {w : List A} {qs : List V}
    (h : G.IsWalk p w qs) : qs.length = w.length := by
  induction w generalizing p qs with
  | nil => cases qs with | nil => rfl | cons _ _ => exact h.elim
  | cons a w ih =>
    cases qs with
    | nil => exact h.elim
    | cons q qs => simp [ih h.2]

theorem PairedGraph.isWalk_append {G : PairedGraph V A B} {p : V} {w₁ w₂ : List A}
    {qs₁ qs₂ : List V} (hlen : qs₁.length = w₁.length) :
    G.IsWalk p (w₁ ++ w₂) (qs₁ ++ qs₂) ↔
      G.IsWalk p w₁ qs₁ ∧ G.IsWalk (pathEnd p qs₁) w₂ qs₂ := by
  induction w₁ generalizing p qs₁ with
  | nil =>
    cases qs₁ with
    | nil => simp [IsWalk]
    | cons _ _ => simp at hlen
  | cons a w₁ ih =>
    cases qs₁ with
    | nil => simp at hlen
    | cons q qs₁ =>
      simp only [List.cons_append, IsWalk, pathEnd_cons, ih (Nat.succ.inj hlen), and_assoc]

theorem PairedGraph.walkOutL_append (G : PairedGraph V A B) {p : V} {w₁ w₂ : List A}
    {qs₁ qs₂ : List V} (hlen : qs₁.length = w₁.length) :
    G.walkOutL p (w₁ ++ w₂) (qs₁ ++ qs₂) =
      G.walkOutL p w₁ qs₁ ++ G.walkOutL (pathEnd p qs₁) w₂ qs₂ := by
  induction w₁ generalizing p qs₁ with
  | nil =>
    cases qs₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a w₁ ih =>
    cases qs₁ with
    | nil => simp at hlen
    | cons q qs₁ =>
      simp only [List.cons_append, walkOutL, pathEnd_cons, ih (Nat.succ.inj hlen),
        List.append_assoc]

theorem PairedGraph.walkOutR_append (G : PairedGraph V A B) {p : V} {w₁ w₂ : List A}
    {qs₁ qs₂ : List V} (hlen : qs₁.length = w₁.length) :
    G.walkOutR p (w₁ ++ w₂) (qs₁ ++ qs₂) =
      G.walkOutR p w₁ qs₁ ++ G.walkOutR (pathEnd p qs₁) w₂ qs₂ := by
  induction w₁ generalizing p qs₁ with
  | nil =>
    cases qs₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a w₁ ih =>
    cases qs₁ with
    | nil => simp at hlen
    | cons q qs₁ =>
      simp only [List.cons_append, walkOutR, pathEnd_cons, ih (Nat.succ.inj hlen),
        List.append_assoc]

theorem PairedGraph.graphWalk_iff_exists_walk [Fintype A] (G : PairedGraph V A B)
    (p q : V) (n : ℕ) :
    GraphWalk G.edgeGraph p q n ↔
      ∃ w : List A, ∃ qs : List V, w.length = n ∧ G.IsWalk p w qs ∧ pathEnd p qs = q := by
  constructor
  · intro h
    induction h with
    | nil r => exact ⟨[], [], rfl, trivial, rfl⟩
    | cons he _ ih =>
      obtain ⟨w, qs, hlen, hwalk, hend⟩ := ih
      simp only [edgeGraph, decide_eq_true_eq] at he
      obtain ⟨a, ha⟩ := he
      exact ⟨a :: w, _ :: qs, by simp [hlen], ⟨ha, hwalk⟩, hend⟩
  · rintro ⟨w, qs, hlen, hwalk, hend⟩
    induction w generalizing p qs n with
    | nil =>
      cases qs with
      | nil => cases hlen; cases hend; exact .nil p
      | cons _ _ => exact hwalk.elim
    | cons a w ih =>
      cases qs with
      | nil => exact hwalk.elim
      | cons r qs =>
        cases hlen
        have hed : G.edgeGraph p r = true := by
          simp only [edgeGraph, decide_eq_true_eq]
          exact ⟨a, hwalk.1⟩
        exact .cons hed (ih (p := r) (qs := qs) (n := w.length) rfl hwalk.2 hend)

/-- Every loop in `G` produces conjugate paired outputs. -/
@[expose] def PairedGraph.AllLoopsConjugate (G : PairedGraph V A B) : Prop :=
  ∀ p : V, ∀ w : List A, ∀ qs : List V,
    G.IsWalk p w qs → pathEnd p qs = p → WordConjugate (G.walkOutL p w qs) (G.walkOutR p w qs)

/-- Computable test for whether `u` and `v` lie in the same SCC of `G`. -/
def PairedGraph.sameSCC [Fintype V] [DecidableEq V] [Fintype A] (G : PairedGraph V A B)
    (u v : V) : Bool :=
  decide (v ∈ reachableSet G.edgeGraph {u} ∧ u ∈ reachableSet G.edgeGraph {v})

/-- Computable SCC containing vertex `u` in `G`. -/
def PairedGraph.sccOf [Fintype V] [DecidableEq V] [Fintype A] (G : PairedGraph V A B)
    (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ G.sameSCC u v

theorem PairedGraph.mem_sccOf_iff [Fintype V] [DecidableEq V] [Fintype A]
    (G : PairedGraph V A B) (u v : V) :
    v ∈ G.sccOf u ↔ (∃ n, GraphWalk G.edgeGraph u v n) ∧ (∃ m, GraphWalk G.edgeGraph v u m) := by
  simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [sameSCC, decide_eq_true_eq, mem_reachableSet_iff, Finset.mem_singleton, exists_eq_left]

theorem PairedGraph.self_mem_sccOf [Fintype V] [DecidableEq V] [Fintype A]
    (G : PairedGraph V A B) (u : V) : u ∈ G.sccOf u :=
  (G.mem_sccOf_iff u u).mpr ⟨⟨0, .nil u⟩, ⟨0, .nil u⟩⟩

/-- Bridge between `GraphWalk G.edgeGraph` and `Cslib.Algorithms.Lean.DFS.Edge`. -/
private theorem PairedGraph.reflTransGen_adjList_iff [Fintype A]
    (G : PairedGraph V A B) {vs : List V} (hvs : ∀ v, v ∈ vs) (u v : V) :
    Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge (G.adjList vs)) u v ↔
      ∃ n, GraphWalk G.edgeGraph u v n := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .nil u⟩
    | tail _ hstep ih =>
      obtain ⟨n, hw⟩ := ih
      simp only [Cslib.Algorithms.Lean.DFS.Edge, adjList, List.mem_filter] at hstep
      exact ⟨n + 1, hw.trans (.cons hstep.2 (.nil _))⟩
  · rintro ⟨n, hw⟩
    induction hw with
    | nil r => exact .refl
    | @cons p r _ _ he _ ih =>
      have hedge : Cslib.Algorithms.Lean.DFS.Edge (G.adjList vs) p r := by
        simp only [Cslib.Algorithms.Lean.DFS.Edge, adjList, List.mem_filter]
        exact ⟨hvs r, he⟩
      exact Relation.ReflTransGen.head hedge ih

/-- `sccOf` agrees with `Cslib.Algorithms.Lean.DFS.StronglyConnected`. -/
private theorem PairedGraph.mem_sccOf_iff_stronglyConnected [Fintype V] [DecidableEq V] [Fintype A]
    (G : PairedGraph V A B) {vs : List V} (hvs : ∀ v, v ∈ vs) (u v : V) :
    v ∈ G.sccOf u ↔ Cslib.Algorithms.Lean.DFS.StronglyConnected (G.adjList vs) u v := by
  rw [G.mem_sccOf_iff, Cslib.Algorithms.Lean.DFS.StronglyConnected,
    G.reflTransGen_adjList_iff hvs u v, G.reflTransGen_adjList_iff hvs v u]

/-- Maximum single-edge output length in `G`. -/
def PairedGraph.maxEdgeOutLen [Fintype V] [Fintype A] (G : PairedGraph V A B) : ℕ :=
  (Finset.univ : Finset (V × A × V)).sup fun t ↦
    if G.edge t.1 t.2.1 t.2.2 then
      max (G.outL t.1 t.2.1 t.2.2).length (G.outR t.1 t.2.1 t.2.2).length
    else 0

theorem PairedGraph.walkOutL_length_le [Fintype V] [Fintype A] (G : PairedGraph V A B)
    {p : V} {w : List A} {qs : List V} (hw : G.IsWalk p w qs) :
    (G.walkOutL p w qs).length ≤ w.length * G.maxEdgeOutLen := by
  induction w generalizing p qs with
  | nil => cases qs with | nil => simp [walkOutL] | cons _ _ => exact hw.elim
  | cons a w ih =>
    cases qs with
    | nil => exact hw.elim
    | cons q qs =>
      have hed : (G.outL p a q).length ≤ G.maxEdgeOutLen := by
        have hmem : (p, a, q) ∈ (Finset.univ : Finset (V × A × V)) := Finset.mem_univ _
        have hle := Finset.le_sup (f := fun t : V × A × V ↦
          if G.edge t.1 t.2.1 t.2.2 then
            max (G.outL t.1 t.2.1 t.2.2).length (G.outR t.1 t.2.1 t.2.2).length
          else 0) hmem
        simp only [hw.1, ↓reduceIte] at hle
        exact (le_max_left _ _).trans hle
      have hrest := ih hw.2
      simp only [walkOutL, List.length_append, List.length_cons, Nat.succ_mul]
      omega

theorem PairedGraph.walkOutR_length_le [Fintype V] [Fintype A] (G : PairedGraph V A B)
    {p : V} {w : List A} {qs : List V} (hw : G.IsWalk p w qs) :
    (G.walkOutR p w qs).length ≤ w.length * G.maxEdgeOutLen := by
  induction w generalizing p qs with
  | nil => cases qs with | nil => simp [walkOutR] | cons _ _ => exact hw.elim
  | cons a w ih =>
    cases qs with
    | nil => exact hw.elim
    | cons q qs =>
      have hed : (G.outR p a q).length ≤ G.maxEdgeOutLen := by
        have hmem : (p, a, q) ∈ (Finset.univ : Finset (V × A × V)) := Finset.mem_univ _
        have hle := Finset.le_sup (f := fun t : V × A × V ↦
          if G.edge t.1 t.2.1 t.2.2 then
            max (G.outL t.1 t.2.1 t.2.2).length (G.outR t.1 t.2.1 t.2.2).length
          else 0) hmem
        simp only [hw.1, ↓reduceIte] at hle
        exact (le_max_right _ _).trans hle
      have hrest := ih hw.2
      simp only [walkOutR, List.length_append, List.length_cons, Nat.succ_mul]
      omega

/-- Every intermediate vertex on a walk between two vertices of `G.sccOf q₀` stays in
`G.sccOf q₀`. -/
theorem PairedGraph.walk_stays_in_scc [Fintype V] [DecidableEq V] [Fintype A]
    (G : PairedGraph V A B) {q₀ p : V} {w : List A} {qs : List V}
    (hp : p ∈ G.sccOf q₀) (hw : G.IsWalk p w qs) (hend : pathEnd p qs ∈ G.sccOf q₀) :
    ∀ q ∈ qs, q ∈ G.sccOf q₀ := by
  induction w generalizing p qs with
  | nil => cases qs with | nil => intro _ h; cases h | cons _ _ => exact hw.elim
  | cons a w ih =>
    cases qs with
    | nil => exact hw.elim
    | cons r qs =>
      have hr_in : r ∈ G.sccOf q₀ := by
        rw [G.mem_sccOf_iff] at hp hend ⊢
        have hed : G.edgeGraph p r = true := by
          simp only [edgeGraph, decide_eq_true_eq]; exact ⟨a, hw.1⟩
        have hwalk_end : ∃ n, GraphWalk G.edgeGraph r (pathEnd r qs) n :=
          ⟨w.length, (G.graphWalk_iff_exists_walk r (pathEnd r qs) w.length).mpr
            ⟨w, qs, rfl, hw.2, rfl⟩⟩
        obtain ⟨⟨n1, h1⟩, _⟩ := hp
        obtain ⟨_, ⟨n2, h2⟩⟩ := hend
        obtain ⟨n3, h3⟩ := hwalk_end
        exact ⟨⟨n1 + 1, h1.trans (.cons hed (.nil r))⟩, ⟨n3 + n2, h3.trans h2⟩⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact hr_in
      · exact ih hr_in hw.2 hend q hq'

/-- A consistent reduced-lag potential `φ` on an SCC `S` of `G`. -/
structure SCCDelayPotential [DecidableEq B] (G : PairedGraph V A B) (S : Finset V) where
  /-- Assigned reduced lag `(a_p, b_p)` at each vertex `p`. -/
  lag : V → List B × List B
  /-- At every vertex of `S`, at least one component of the lag is empty. -/
  one_nil : ∀ p ∈ S, (lag p).1 = [] ∨ (lag p).2 = []
  /-- Along every edge inside `S`, reducing the extended lag reproduces the target lag. -/
  step : ∀ p ∈ S, ∀ a : A, ∀ q ∈ S, G.edge p a q = true →
    reducePair ((lag p).1 ++ G.outL p a q) ((lag p).2 ++ G.outR p a q) = lag q

theorem SCCDelayPotential.walk_eq [DecidableEq B] {G : PairedGraph V A B} {S : Finset V}
    (φ : SCCDelayPotential G S) {p : V} {w : List A} {qs : List V}
    (hp : p ∈ S) (hqs : ∀ q ∈ qs, q ∈ S) (hw : G.IsWalk p w qs) :
    reducePair ((φ.lag p).1 ++ G.walkOutL p w qs) ((φ.lag p).2 ++ G.walkOutR p w qs) =
      φ.lag (pathEnd p qs) := by
  induction w generalizing p qs with
  | nil =>
    cases qs with
    | nil =>
      simp only [PairedGraph.walkOutL, PairedGraph.walkOutR, List.append_nil, pathEnd_nil]
      have hnil := φ.one_nil p hp
      rcases hlag : φ.lag p with ⟨a, b⟩
      rw [hlag] at hnil
      rcases hnil with rfl | rfl
      · exact reducePair_nil_left b
      · exact reducePair_nil_right a
    | cons _ _ => exact hw.elim
  | cons a w ih =>
    cases qs with
    | nil => exact hw.elim
    | cons r qs =>
      have hr : r ∈ S := hqs r (List.mem_cons_self ..)
      have hqs' : ∀ q ∈ qs, q ∈ S := fun q hq ↦ hqs q (List.mem_cons_of_mem r hq)
      have hstep := φ.step p hp a r hr hw.1
      have hih := ih hr hqs' hw.2
      simp only [PairedGraph.walkOutL, PairedGraph.walkOutR, pathEnd_cons, ← List.append_assoc]
      rw [← reducePair_step, hstep]
      exact hih

theorem SCCDelayPotential.loop_conjugate [DecidableEq B] {G : PairedGraph V A B} {S : Finset V}
    (φ : SCCDelayPotential G S) {p : V} {w : List A} {qs : List V}
    (hp : p ∈ S) (hqs : ∀ q ∈ qs, q ∈ S) (hw : G.IsWalk p w qs) (hend : pathEnd p qs = p) :
    WordConjugate (G.walkOutL p w qs) (G.walkOutR p w qs) := by
  have hred := φ.walk_eq hp hqs hw
  rw [hend] at hred
  obtain ⟨u, hL, hR⟩ := reducePair_spec ((φ.lag p).1 ++ G.walkOutL p w qs)
    ((φ.lag p).2 ++ G.walkOutR p w qs)
  rw [hred] at hL hR
  rcases φ.one_nil p hp with h1 | h2
  · rw [h1, List.nil_append, List.append_nil] at hL
    rw [← hL] at hR
    exact wordConjugate_iff_exists_comm.mpr ⟨(φ.lag p).2, hR.symm⟩
  · rw [h2, List.nil_append, List.append_nil] at hR
    rw [← hR] at hL
    exact (wordConjugate_iff_exists_comm.mpr ⟨(φ.lag p).1, hL.symm⟩).symm

theorem SCCDelayPotential.walk_wordDist_le [DecidableEq B] {G : PairedGraph V A B} {S : Finset V}
    (φ : SCCDelayPotential G S) (d : EditMetric) {p : V} {w : List A} {qs : List V}
    (hp : p ∈ S) (hqs : ∀ q ∈ qs, q ∈ S) (hw : G.IsWalk p w qs) :
    wordDist d (G.walkOutL p w qs) (G.walkOutR p w qs) ≤
      (φ.lag p).1.length + (φ.lag p).2.length +
        (φ.lag (pathEnd p qs)).1.length + (φ.lag (pathEnd p qs)).2.length := by
  have hred := φ.walk_eq hp hqs hw
  obtain ⟨u, hL, hR⟩ := reducePair_spec ((φ.lag p).1 ++ G.walkOutL p w qs)
    ((φ.lag p).2 ++ G.walkOutR p w qs)
  rw [hred] at hL hR
  exact wordDist_le_of_lag_eq d hL hR

/-- Build an `SCCDelayPotential` on `G.sccOf q₀` with initial lag `([], s)` from a common right
conjugator `s` on all loops at `q₀`. -/
private theorem sccDelayPotential_of_comm_right [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq B] (G : PairedGraph V A B) (q₀ : V) (s : List B)
    (hright : ∀ w : List A, ∀ qs : List V, G.IsWalk q₀ w qs → pathEnd q₀ qs = q₀ →
      G.walkOutL q₀ w qs ++ s = s ++ G.walkOutR q₀ w qs) :
    ∃ φ : SCCDelayPotential G (G.sccOf q₀), φ.lag q₀ = ([], s) := by
  classical
  let S := G.sccOf q₀
  have hex_in : ∀ p ∈ S, ∃ w qs, G.IsWalk q₀ w qs ∧ pathEnd q₀ qs = p := fun p hp ↦ by
    obtain ⟨⟨n, hg⟩, _⟩ := (G.mem_sccOf_iff q₀ p).mp hp
    obtain ⟨w, qs, _, hw, he⟩ := (G.graphWalk_iff_exists_walk q₀ p n).mp hg
    exact ⟨w, qs, hw, he⟩
  have hex_out : ∀ p ∈ S, ∃ w qs, G.IsWalk p w qs ∧ pathEnd p qs = q₀ := fun p hp ↦ by
    obtain ⟨_, ⟨n, hg⟩⟩ := (G.mem_sccOf_iff q₀ p).mp hp
    obtain ⟨w, qs, _, hw, he⟩ := (G.graphWalk_iff_exists_walk p q₀ n).mp hg
    exact ⟨w, qs, hw, he⟩
  let πw (p : V) : List A :=
    if h : p = q₀ then [] else if hp : p ∈ S then (hex_in p hp).choose else []
  let πqs (p : V) : List V :=
    if h : p = q₀ then [] else if hp : p ∈ S then (hex_in p hp).choose_spec.choose else []
  have hπ : ∀ p ∈ S, G.IsWalk q₀ (πw p) (πqs p) ∧ pathEnd q₀ (πqs p) = p := by
    intro p hp
    by_cases h : p = q₀
    · subst h; simp [πw, πqs]
    · simp only [πw, πqs, h, hp, ↓reduceDIte]
      exact (hex_in p hp).choose_spec.choose_spec
  have hpath_indep : ∀ (p : V) (_ : p ∈ S) (w₁ w₂ : List A) (qs₁ qs₂ : List V),
      G.IsWalk q₀ w₁ qs₁ → pathEnd q₀ qs₁ = p →
      G.IsWalk q₀ w₂ qs₂ → pathEnd q₀ qs₂ = p →
      reducePair (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁) =
        reducePair (G.walkOutL q₀ w₂ qs₂) (s ++ G.walkOutR q₀ w₂ qs₂) ∧
      ((reducePair (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁)).1 = [] ∨
        (reducePair (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁)).2 = []) := by
    intro p hp w₁ w₂ qs₁ qs₂ hw₁ he₁ hw₂ he₂
    obtain ⟨σw, σqs, hσw, hσe⟩ := hex_out p hp
    let yL := G.walkOutL p σw σqs
    let yR := G.walkOutR p σw σqs
    have hloop : ∀ w qs, G.IsWalk q₀ w qs → pathEnd q₀ qs = p →
        G.walkOutL q₀ w qs ++ yL ++ s = s ++ (G.walkOutR q₀ w qs ++ yR) := by
      intro w qs hw he
      have hlen := G.isWalk_length hw
      have hw' : G.IsWalk q₀ (w ++ σw) (qs ++ σqs) :=
        (G.isWalk_append hlen).mpr ⟨hw, by rw [he]; exact hσw⟩
      have he' : pathEnd q₀ (qs ++ σqs) = q₀ := by rw [pathEnd_append, he, hσe]
      have hL := hright _ _ hw' he'
      rw [G.walkOutL_append hlen, G.walkOutR_append hlen, he] at hL
      simpa [yL, yR, List.append_assoc] using hL
    have hloop1 := hloop w₁ qs₁ hw₁ he₁
    have hloop2 := hloop w₂ qs₂ hw₂ he₂
    have honenil1 : (reducePair (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁)).1 = [] ∨
        (reducePair (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁)).2 = [] :=
      reducePair_prefix_comp (W := G.walkOutL q₀ w₁ qs₁ ++ yL ++ s)
        ⟨yL ++ s, by simp [List.append_assoc]⟩
        ⟨yR, by rw [hloop1, List.append_assoc]⟩
    have honenil2 : (reducePair (G.walkOutL q₀ w₂ qs₂) (s ++ G.walkOutR q₀ w₂ qs₂)).1 = [] ∨
        (reducePair (G.walkOutL q₀ w₂ qs₂) (s ++ G.walkOutR q₀ w₂ qs₂)).2 = [] :=
      reducePair_prefix_comp (W := G.walkOutL q₀ w₂ qs₂ ++ yL ++ s)
        ⟨yL ++ s, by simp [List.append_assoc]⟩
        ⟨yR, by rw [hloop2, List.append_assoc]⟩
    obtain ⟨c₁, hcL₁, hcR₁⟩ := reducePair_spec (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁)
    obtain ⟨c₂, hcL₂, hcR₂⟩ := reducePair_spec (G.walkOutL q₀ w₂ qs₂) (s ++ G.walkOutR q₀ w₂ qs₂)
    set r₁ := reducePair (G.walkOutL q₀ w₁ qs₁) (s ++ G.walkOutR q₀ w₁ qs₁)
    set r₂ := reducePair (G.walkOutL q₀ w₂ qs₂) (s ++ G.walkOutR q₀ w₂ qs₂)
    have hrel1 : r₁.1 ++ (yL ++ s) = r₁.2 ++ yR := List.append_cancel_left <| by
      calc c₁ ++ (r₁.1 ++ (yL ++ s))
          = (c₁ ++ r₁.1) ++ yL ++ s := by simp [List.append_assoc]
        _ = G.walkOutL q₀ w₁ qs₁ ++ yL ++ s := by rw [← hcL₁]
        _ = s ++ (G.walkOutR q₀ w₁ qs₁ ++ yR) := hloop1
        _ = (c₁ ++ r₁.2) ++ yR := by rw [← hcR₁, List.append_assoc]
        _ = c₁ ++ (r₁.2 ++ yR) := by simp [List.append_assoc]
    have hrel2 : r₂.1 ++ (yL ++ s) = r₂.2 ++ yR := List.append_cancel_left <| by
      calc c₂ ++ (r₂.1 ++ (yL ++ s))
          = (c₂ ++ r₂.1) ++ yL ++ s := by simp [List.append_assoc]
        _ = G.walkOutL q₀ w₂ qs₂ ++ yL ++ s := by rw [← hcL₂]
        _ = s ++ (G.walkOutR q₀ w₂ qs₂ ++ yR) := hloop2
        _ = (c₂ ++ r₂.2) ++ yR := by rw [← hcR₂, List.append_assoc]
        _ = c₂ ++ (r₂.2 ++ yR) := by simp [List.append_assoc]
    refine ⟨?_, honenil1⟩
    rcases honenil1 with h1a | h1b <;> rcases honenil2 with h2a | h2b
    · rw [h1a, List.nil_append] at hrel1
      rw [h2a, List.nil_append] at hrel2
      exact Prod.ext (h1a.trans h2a.symm) (List.append_cancel_right (hrel1.symm.trans hrel2))
    · rw [h1a, List.nil_append] at hrel1
      rw [h2b, List.nil_append] at hrel2
      have hlen1 := congrArg List.length hrel1
      have hlen2 := congrArg List.length hrel2
      simp only [List.length_append] at hlen1 hlen2
      have h10 : r₁.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h20 : r₂.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact Prod.ext (h1a.trans h20.symm) (h10.trans h2b.symm)
    · rw [h1b, List.nil_append] at hrel1
      rw [h2a, List.nil_append] at hrel2
      have hlen1 := congrArg List.length hrel1
      have hlen2 := congrArg List.length hrel2
      simp only [List.length_append] at hlen1 hlen2
      have h10 : r₁.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h20 : r₂.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact Prod.ext (h10.trans h2a.symm) (h1b.trans h20.symm)
    · rw [h1b, List.nil_append] at hrel1
      rw [h2b, List.nil_append] at hrel2
      exact Prod.ext (List.append_cancel_right (hrel1.trans hrel2.symm)) (h1b.trans h2b.symm)
  refine ⟨{
    lag := fun p ↦ reducePair (G.walkOutL q₀ (πw p) (πqs p)) (s ++ G.walkOutR q₀ (πw p) (πqs p))
    one_nil := fun p hp ↦ by
      obtain ⟨hπw, hπe⟩ := hπ p hp
      exact (hpath_indep p hp (πw p) (πw p) (πqs p) (πqs p) hπw hπe hπw hπe).2
    step := fun p hp a q hq hed ↦ by
      obtain ⟨hπpw, hπpe⟩ := hπ p hp
      obtain ⟨hπqw, hπqe⟩ := hπ q hq
      have hlen := G.isWalk_length hπpw
      have hw_ext : G.IsWalk q₀ (πw p ++ [a]) (πqs p ++ [q]) :=
        (G.isWalk_append hlen).mpr ⟨hπpw, by rw [hπpe]; exact ⟨hed, trivial⟩⟩
      have he_ext : pathEnd q₀ (πqs p ++ [q]) = q := by
        rw [pathEnd_append, hπpe, pathEnd_cons, pathEnd_nil]
      have hind := (hpath_indep q hq (πw p ++ [a]) (πw q) (πqs p ++ [q]) (πqs q)
        hw_ext he_ext hπqw hπqe).1
      rw [G.walkOutL_append hlen, G.walkOutR_append hlen, hπpe] at hind
      simp only [PairedGraph.walkOutL, PairedGraph.walkOutR, List.append_nil] at hind
      rw [reducePair_step]
      simpa [List.append_assoc] using hind
  }, ?_⟩
  simp [πw, πqs, reducePair_nil_left]

/-- Existence of a bounded-lag `SCCDelayPotential` on any SCC `S = G.sccOf q₀` when all loops at
`q₀` have conjugate outputs. -/
theorem PairedGraph.exists_sccDelayPotential_of_loops_conjugate [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq B] (G : PairedGraph V A B) (q₀ : V)
    (hloops : ∀ w : List A, ∀ qs : List V, G.IsWalk q₀ w qs → pathEnd q₀ qs = q₀ →
      WordConjugate (G.walkOutL q₀ w qs) (G.walkOutR q₀ w qs)) :
    ∃ s : List B, s.length ≤ 8 * Fintype.card V * G.maxEdgeOutLen ∧
      ∃ φ : SCCDelayPotential G (G.sccOf q₀),
        (φ.lag q₀ = (s, []) ∨ φ.lag q₀ = ([], s)) := by
  classical
  let S := G.sccOf q₀
  let N := Fintype.card V
  let M := G.maxEdgeOutLen
  have hex_in : ∀ p : V, p ∈ S →
      ∃ w : List A, ∃ qs : List V, w.length < N ∧ G.IsWalk q₀ w qs ∧ pathEnd q₀ qs = p := by
    intro p hp
    by_cases hpq : p = q₀
    · subst hpq
      exact ⟨[], [], Fintype.card_pos_iff.mpr ⟨p⟩, trivial, rfl⟩
    · obtain ⟨⟨n, hgw⟩, _⟩ := (G.mem_sccOf_iff q₀ p).mp hp
      obtain ⟨m, hm, hgw'⟩ := exists_short_graphWalk hgw
      obtain ⟨w, qs, hlen, hwalk, hend⟩ := (G.graphWalk_iff_exists_walk q₀ p m).mp hgw'
      exact ⟨w, qs, by omega, hwalk, hend⟩
  have hex_out : ∀ p : V, p ∈ S →
      ∃ w : List A, ∃ qs : List V, w.length < N ∧ G.IsWalk p w qs ∧ pathEnd p qs = q₀ := by
    intro p hp
    by_cases hpq : p = q₀
    · subst hpq
      exact ⟨[], [], Fintype.card_pos_iff.mpr ⟨p⟩, trivial, rfl⟩
    · obtain ⟨_, ⟨n, hgw⟩⟩ := (G.mem_sccOf_iff q₀ p).mp hp
      obtain ⟨m, hm, hgw'⟩ := exists_short_graphWalk hgw
      obtain ⟨w, qs, hlen, hwalk, hend⟩ := (G.graphWalk_iff_exists_walk p q₀ m).mp hgw'
      exact ⟨w, qs, by omega, hwalk, hend⟩
  let πw (p : V) : List A :=
    if h : p = q₀ then [] else if hp : p ∈ S then (hex_in p hp).choose else []
  let πqs (p : V) : List V :=
    if h : p = q₀ then [] else if hp : p ∈ S then (hex_in p hp).choose_spec.choose else []
  let σw (p : V) : List A :=
    if h : p = q₀ then [] else if hp : p ∈ S then (hex_out p hp).choose else []
  let σqs (p : V) : List V :=
    if h : p = q₀ then [] else if hp : p ∈ S then (hex_out p hp).choose_spec.choose else []
  have hπ : ∀ p ∈ S, (πw p).length < N ∧ G.IsWalk q₀ (πw p) (πqs p) ∧ pathEnd q₀ (πqs p) = p := by
    intro p hp
    by_cases h : p = q₀
    · subst h
      have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨p⟩
      simp [πw, πqs, hN]
    · simp only [πw, πqs, h, hp, ↓reduceDIte]; exact (hex_in p hp).choose_spec.choose_spec
  have hσ : ∀ p ∈ S, (σw p).length < N ∧ G.IsWalk p (σw p) (σqs p) ∧ pathEnd p (σqs p) = q₀ := by
    intro p hp
    by_cases h : p = q₀
    · subst h
      have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨p⟩
      simp [σw, σqs, hN]
    · simp only [σw, σqs, h, hp, ↓reduceDIte]; exact (hex_out p hp).choose_spec.choose_spec
  let xL (p : V) : List B := G.walkOutL q₀ (πw p) (πqs p)
  let xR (p : V) : List B := G.walkOutR q₀ (πw p) (πqs p)
  let yL (p : V) : List B := G.walkOutL p (σw p) (σqs p)
  let yR (p : V) : List B := G.walkOutR p (σw p) (σqs p)
  have hxL0 : xL q₀ = [] := by simp [xL, πw, πqs]
  have hyL0 : yL q₀ = [] := by simp [yL, σw, σqs]
  let LoopMon : List B × List B → Prop := fun pr ↦
    ∃ w : List A, ∃ qs : List V, G.IsWalk q₀ w qs ∧ pathEnd q₀ qs = q₀ ∧
      G.walkOutL q₀ w qs = pr.1 ∧ G.walkOutR q₀ w qs = pr.2
  have hmul : ∀ u₁ v₁ u₂ v₂, LoopMon (u₁, v₁) → LoopMon (u₂, v₂) →
      LoopMon (u₁ ++ u₂, v₁ ++ v₂) := by
    rintro u₁ v₁ u₂ v₂ ⟨w₁, qs₁, hw₁, he₁, hL₁, hR₁⟩ ⟨w₂, qs₂, hw₂, he₂, hL₂, hR₂⟩
    have hlen₁ := G.isWalk_length hw₁
    refine ⟨w₁ ++ w₂, qs₁ ++ qs₂, ?_, ?_, ?_, ?_⟩
    · exact (G.isWalk_append hlen₁).mpr ⟨hw₁, by rw [he₁]; exact hw₂⟩
    · rw [pathEnd_append, he₁, he₂]
    · rw [G.walkOutL_append hlen₁, he₁, hL₁, hL₂]
    · rw [G.walkOutR_append hlen₁, he₁, hR₁, hR₂]
  have hconj : ∀ u v, LoopMon (u, v) → WordConjugate u v := by
    rintro u v ⟨w, qs, hw, he, rfl, rfl⟩; exact hloops w qs hw he
  let IsFundLoop : List B × List B → Prop := fun pr ↦
    (∃ p ∈ S, pr = (xL p ++ yL p, xR p ++ yR p)) ∨
    (∃ p ∈ S, ∃ a : A, ∃ q ∈ S, G.edge p a q = true ∧
      pr = (xL p ++ G.outL p a q ++ yL q, xR p ++ G.outR p a q ++ yR q))
  have hfund_mem : ∀ pr, IsFundLoop pr → LoopMon pr ∧ pr.1.length ≤ 2 * N * M := by
    rintro ⟨u, v⟩ (⟨p, hp, hpr⟩ | ⟨p, hp, a, q, hq, hed, hpr⟩)
    · cases hpr
      obtain ⟨hπlen, hπw, hπe⟩ := hπ p hp
      obtain ⟨hσlen, hσw, hσe⟩ := hσ p hp
      have hlen1 := G.isWalk_length hπw
      have hw : G.IsWalk q₀ (πw p ++ σw p) (πqs p ++ σqs p) :=
        (G.isWalk_append hlen1).mpr ⟨hπw, by rw [hπe]; exact hσw⟩
      refine ⟨⟨πw p ++ σw p, πqs p ++ σqs p, hw, ?_, ?_, ?_⟩, ?_⟩
      · rw [pathEnd_append, hπe, hσe]
      · rw [G.walkOutL_append hlen1, hπe]
      · rw [G.walkOutR_append hlen1, hπe]
      · have hbd := G.walkOutL_length_le hw
        rw [G.walkOutL_append hlen1, hπe] at hbd
        have hwl : (πw p ++ σw p).length ≤ 2 * N := by rw [List.length_append]; omega
        exact hbd.trans (Nat.mul_le_mul_right M hwl)
    · cases hpr
      obtain ⟨hπlen, hπw, hπe⟩ := hπ p hp
      obtain ⟨hσlen, hσw, hσe⟩ := hσ q hq
      have hlen1 := G.isWalk_length hπw
      have hw12 : G.IsWalk q₀ (πw p ++ a :: σw q) (πqs p ++ q :: σqs q) :=
        (G.isWalk_append hlen1).mpr ⟨hπw, by rw [hπe]; exact ⟨hed, hσw⟩⟩
      refine ⟨⟨πw p ++ a :: σw q, πqs p ++ q :: σqs q, hw12, ?_, ?_, ?_⟩, ?_⟩
      · rw [pathEnd_append, hπe, pathEnd_cons, hσe]
      · simp only [xL, yL, G.walkOutL_append hlen1, hπe, PairedGraph.walkOutL, List.append_assoc]
      · simp only [xR, yR, G.walkOutR_append hlen1, hπe, PairedGraph.walkOutR, List.append_assoc]
      · have hbd := G.walkOutL_length_le hw12
        simp only [G.walkOutL_append hlen1, hπe, PairedGraph.walkOutL] at hbd
        have hwl : (πw p ++ a :: σw q).length ≤ 2 * N := by
          simp only [List.length_append, List.length_cons]; omega
        simpa [xL, yL, List.append_assoc] using hbd.trans (Nat.mul_le_mul_right M hwl)
  have hcommon : ∃ s : List B, s.length ≤ 8 * N * M ∧
      ((∀ u v, LoopMon (u, v) → u ++ s = s ++ v) ∨ (∀ u v, LoopMon (u, v) → s ++ u = v ++ s)) := by
    by_cases hall_nil : ∀ pr, IsFundLoop pr → pr.1 = []
    · refine ⟨[], Nat.zero_le _, Or.inl fun u v hM ↦ ?_⟩
      obtain ⟨w, qs, hw, hend, rfl, rfl⟩ := hM
      have hqs_in : ∀ q ∈ qs, q ∈ S :=
        G.walk_stays_in_scc (G.self_mem_sccOf q₀) hw (by rw [hend]; exact G.self_mem_sccOf q₀)
      have hall_outL : ∀ p ∈ S, ∀ a : A, ∀ q ∈ S, G.edge p a q = true → G.outL p a q = [] := by
        intro p hp a q hq hed
        have hf := hall_nil _ (Or.inr ⟨p, hp, a, q, hq, hed, rfl⟩)
        exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hf).1).2
      have hu_nil : ∀ (p : V) (w' : List A) (qs' : List V),
          p ∈ S → (∀ q ∈ qs', q ∈ S) → G.IsWalk p w' qs' → G.walkOutL p w' qs' = [] := by
        intro p w'
        induction w' generalizing p with
        | nil => intro qs' _ _ h; cases qs' with | nil => rfl | cons _ _ => exact h.elim
        | cons a w' ih =>
          intro qs' hp hq' h
          cases qs' with
          | nil => exact h.elim
          | cons r qs' =>
            have hr : r ∈ S := hq' r (List.mem_cons_self ..)
            simp only [PairedGraph.walkOutL, hall_outL p hp a r hr h.1, List.nil_append]
            exact ih r qs' hr (fun q hq ↦ hq' q (List.mem_cons_of_mem r hq)) h.2
      have hu0 : G.walkOutL q₀ w qs = [] := hu_nil q₀ w qs (G.self_mem_sccOf q₀) hqs_in hw
      have hv0 : G.walkOutR q₀ w qs = [] := List.eq_nil_of_length_eq_zero (by
        have := wordConjugate_length_eq (hloops w qs hw hend)
        rw [hu0] at this; simpa using this.symm)
      simp [hu0, hv0]
    · push Not at hall_nil
      obtain ⟨⟨u₁, v₁⟩, hF1, hu1_ne⟩ := hall_nil
      obtain ⟨r₁, hr₁, a₁, ha₁, hu1_eq⟩ := exists_primitive_root hu1_ne
      obtain ⟨hM1, hu1_len⟩ := hfund_mem (u₁, v₁) hF1
      have hr1_len : r₁.length ≤ 2 * N * M := by
        have hlen := congrArg List.length hu1_eq
        rw [length_wordPow] at hlen
        have : r₁.length ≤ a₁ * r₁.length := Nat.le_mul_of_pos_left r₁.length (by omega)
        omega
      by_cases htwo : ∃ pr, IsFundLoop pr ∧ pr.1 ≠ [] ∧ ¬ ∃ a ≥ 1, pr.1 = wordPow r₁ a
      · obtain ⟨⟨u₂, v₂⟩, hF2, hu2_ne, hnot_r1⟩ := htwo
        obtain ⟨r₂, hr₂, a₂, ha₂, hu2_eq⟩ := exists_primitive_root hu2_ne
        obtain ⟨hM2, hu2_len⟩ := hfund_mem (u₂, v₂) hF2
        have hne : r₁ ≠ r₂ := fun heq ↦ hnot_r1 ⟨a₂, ha₂, heq ▸ hu2_eq⟩
        have hr2_len : r₂.length ≤ 2 * N * M := by
          have hlen := congrArg List.length hu2_eq
          rw [length_wordPow] at hlen
          have : r₂.length ≤ a₂ * r₂.length := Nat.le_mul_of_pos_left r₂.length (by omega)
          omega
        obtain ⟨s, hslen, hs⟩ :=
          conjugacy_monoid_two_roots hmul hconj hM1 hM2 hr₁ hr₂ hne ha₁ ha₂ hu1_eq hu2_eq
        have hbd8 : 2 * (r₁.length + r₂.length) ≤ 8 * N * M := by
          have h4 : 2 * (2 * N * M + 2 * N * M) = 8 * N * M := by
            calc 2 * (2 * N * M + 2 * N * M) = 2 * (2 * (2 * N * M)) := by omega
              _ = (2 * 2 * 2) * N * M := by simp only [Nat.mul_assoc]
              _ = 8 * N * M := rfl
          omega
        exact ⟨s, hslen.trans hbd8, hs⟩
      · push Not at htwo
        have hfund_pow : ∀ pr, IsFundLoop pr → ∃ a : ℕ, pr.1 = wordPow r₁ a := by
          intro pr hF
          by_cases hne : pr.1 = []
          · exact ⟨0, hne⟩
          · obtain ⟨a, _, ha⟩ := htwo pr hF hne
            exact ⟨a, ha⟩
        have hwalk_pow : ∀ (w : List A) (p : V) (qs : List V),
            p ∈ S → (∀ q ∈ qs, q ∈ S) → G.IsWalk p w qs →
            ∃ a : ℕ, xL p ++ G.walkOutL p w qs ++ yL (pathEnd p qs) = wordPow r₁ a := by
          intro w
          induction w with
          | nil =>
            intro p qs hp _ hw
            cases qs with
            | nil =>
              simpa [PairedGraph.walkOutL, pathEnd_nil] using
                hfund_pow _ (Or.inl ⟨p, hp, rfl⟩)
            | cons _ _ => exact hw.elim
          | cons a w ih =>
            intro p qs hp hqs hw
            cases qs with
            | nil => exact hw.elim
            | cons r qs =>
              have hr : r ∈ S := hqs r (List.mem_cons_self ..)
              have hqs' : ∀ q ∈ qs, q ∈ S := fun q hq ↦ hqs q (List.mem_cons_of_mem r hq)
              obtain ⟨k1, hk1⟩ := hfund_pow _ (Or.inr ⟨p, hp, a, r, hr, hw.1, rfl⟩)
              obtain ⟨k2, hk2⟩ := ih r qs hr hqs' hw.2
              obtain ⟨k3, hk3⟩ := hfund_pow _ (Or.inl ⟨r, hr, rfl⟩)
              refine ⟨k1 + k2 - k3, ?_⟩
              have hcancel := wordPow_cancel_middle (r := r₁)
                (A := xL p ++ G.outL p a r) (B' := G.walkOutL r w qs ++ yL (pathEnd r qs))
                (x := xL r) (y := yL r)
                hk1 (by simpa [List.append_assoc] using hk2) hk3
              simpa [PairedGraph.walkOutL, pathEnd_cons, List.append_assoc] using hcancel
        have hall_root : ∀ u v, LoopMon (u, v) → u ≠ [] → ∃ a ≥ 1, u = wordPow r₁ a := by
          rintro u v ⟨w, qs, hw, hend, rfl, rfl⟩ hne
          have hqs_in := G.walk_stays_in_scc (G.self_mem_sccOf q₀) hw
            (by rw [hend]; exact G.self_mem_sccOf q₀)
          obtain ⟨a, ha⟩ := hwalk_pow w q₀ qs (G.self_mem_sccOf q₀) hqs_in hw
          rw [hend, hxL0, hyL0, List.nil_append, List.append_nil] at ha
          refine ⟨a, ?_, ha⟩
          by_contra ha0
          have : a = 0 := by omega
          subst this; exact hne ha
        obtain ⟨s, hslen, hs⟩ := conjugacy_monoid_single_root hmul hconj hr₁ hall_root
        have hbd8 : r₁.length ≤ 8 * N * M := by
          have hle : 2 * N * M ≤ 8 * N * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_right N (by decide))
          exact hr1_len.trans hle
        exact ⟨s, hslen.trans hbd8, Or.inl hs⟩
  obtain ⟨s, hslen, hright | hleft⟩ := hcommon
  · obtain ⟨φ, hφ0⟩ := sccDelayPotential_of_comm_right G q₀ s
      (fun w qs hw he ↦ hright _ _ ⟨w, qs, hw, he, rfl, rfl⟩)
    exact ⟨s, hslen, φ, Or.inr hφ0⟩
  · -- Reduce left conjugator `s ++ U = V ++ s` to right conjugator on `G.swap`!
    have hscc_swap : G.swap.sccOf q₀ = G.sccOf q₀ := rfl
    have hswap_walk : ∀ (p : V) (w : List A) (qs : List V),
        (G.swap.IsWalk p w qs ↔ G.IsWalk p w qs) ∧
        G.swap.walkOutL p w qs = G.walkOutR p w qs ∧
        G.swap.walkOutR p w qs = G.walkOutL p w qs := by
      intro p w qs
      induction w generalizing p qs with
      | nil => cases qs <;> simp [PairedGraph.IsWalk, PairedGraph.walkOutL, PairedGraph.walkOutR]
      | cons a w ih =>
        cases qs with
        | nil => simp [PairedGraph.IsWalk, PairedGraph.walkOutL, PairedGraph.walkOutR]
        | cons r qs =>
          obtain ⟨h1, h2, h3⟩ := ih r qs
          refine ⟨?_, ?_, ?_⟩
          · change G.edge p a r = true ∧ G.swap.IsWalk r w qs ↔
              G.edge p a r = true ∧ G.IsWalk r w qs
            rw [h1]
          · change G.outR p a r ++ G.swap.walkOutL r w qs = G.outR p a r ++ G.walkOutR r w qs
            rw [h2]
          · change G.outL p a r ++ G.swap.walkOutR r w qs = G.outL p a r ++ G.walkOutL r w qs
            rw [h3]
    obtain ⟨φs, hφs0⟩ := sccDelayPotential_of_comm_right G.swap q₀ s fun w qs hw he ↦ by
      obtain ⟨h1, h2, h3⟩ := hswap_walk q₀ w qs
      rw [h2, h3]
      exact (hleft _ _ ⟨w, qs, h1.mp hw, he, rfl, rfl⟩).symm
    let φ : SCCDelayPotential G (G.sccOf q₀) := {
      lag := fun p ↦ (φs.lag p).swap
      one_nil := fun p hp ↦ (φs.one_nil p (hscc_swap.symm ▸ hp)).symm
      step := fun p hp a q hq hed ↦ by
        have hstep := φs.step p (hscc_swap.symm ▸ hp) a q (hscc_swap.symm ▸ hq) hed
        rw [← reducePair_swap]
        exact congrArg Prod.swap hstep
    }
    exact ⟨s, hslen, φ, Or.inl (by simp [φ, hφs0])⟩

/-! ### Computable SCC conjugacy decision procedure -/

/-- All `(vertex, leftOut, rightOut)` reachable from `q₀` inside `S` in at most `k` steps. -/
def PairedGraph.sccWalkPairs [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) (S : Finset V) (q₀ : V) : ℕ → Finset (V × List B × List B)
  | 0 => {(q₀, [], [])}
  | k + 1 =>
    let prev := G.sccWalkPairs S q₀ k
    prev ∪ prev.biUnion fun t ↦
      (Finset.univ : Finset (A × V)).biUnion fun e ↦
        if e.2 ∈ S ∧ G.edge t.1 e.1 e.2 then
          {(e.2, t.2.1 ++ G.outL t.1 e.1 e.2, t.2.2 ++ G.outR t.1 e.1 e.2)}
        else ∅

theorem PairedGraph.mem_sccWalkPairs_of_walk [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) {S : Finset V} {q₀ : V} {k : ℕ} {w : List A} {qs : List V}
    (hwlen : w.length ≤ k) (hqs : ∀ q ∈ qs, q ∈ S) (hw : G.IsWalk q₀ w qs) :
    (pathEnd q₀ qs, G.walkOutL q₀ w qs, G.walkOutR q₀ w qs) ∈ G.sccWalkPairs S q₀ k := by
  induction k generalizing w qs with
  | zero =>
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hwlen)
    subst hw0
    cases qs with
    | nil => simp [sccWalkPairs, walkOutL, walkOutR, pathEnd_nil]
    | cons _ _ => exact hw.elim
  | succ k ih =>
    by_cases hle : w.length ≤ k
    · exact Finset.mem_union_left _ (ih hle hqs hw)
    · have hlen_eq : w.length = k + 1 := by omega
      have hne : w ≠ [] := fun h ↦ by simp [h] at hlen_eq
      let w' := w.dropLast
      let a := w.getLast hne
      have hw_eq : w = w' ++ [a] := (List.dropLast_append_getLast hne).symm
      have hqlen : qs.length = w.length := G.isWalk_length hw
      have hqne : qs ≠ [] := fun h ↦ by simp [h] at hqlen; omega
      let qs' := qs.dropLast
      let q := qs.getLast hqne
      have hqs_eq : qs = qs' ++ [q] := (List.dropLast_append_getLast hqne).symm
      have hlen' : qs'.length = w'.length := by
        simp [qs', w', hqlen]
      rw [hw_eq] at hw ⊢
      rw [hqs_eq] at hw hqs ⊢
      have ⟨hw', hstep⟩ := (G.isWalk_append hlen').mp hw
      have hqs' : ∀ r ∈ qs', r ∈ S := fun r hr ↦ hqs r (List.mem_append_left _ hr)
      have hqS : q ∈ S := hqs q (List.mem_append_right _ (List.mem_singleton_self q))
      have hprev := ih (by simp only [w', List.length_dropLast, hlen_eq]; omega) hqs' hw'
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨(pathEnd q₀ qs', G.walkOutL q₀ w' qs', G.walkOutR q₀ w' qs'), hprev, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨(a, q), Finset.mem_univ _, ?_⟩
      have hed : G.edge (pathEnd q₀ qs') a q = true := hstep.1
      simp only [hqS, hed, and_self, ↓reduceIte, Finset.mem_singleton]
      rw [pathEnd_append, G.walkOutL_append hlen', G.walkOutR_append hlen']
      simp [pathEnd_cons, pathEnd_nil, walkOutL, walkOutR]

/-- Finite computable set of candidate initial lags `(a₀, b₀)` at `q₀` for `G.sccOf q₀`. -/
def PairedGraph.sccLagCandidates [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) (q₀ : V) : Finset (List B × List B) :=
  let S := G.sccOf q₀
  let N := Fintype.card V
  let bound := 8 * N * G.maxEdgeOutLen
  let loops := G.sccWalkPairs S q₀ (2 * N)
  insert ([], []) <| loops.biUnion fun t ↦
    if t.1 = q₀ ∧ t.2.1 ≠ [] ∧ t.2.2 ≠ [] then
      (Finset.range (bound + 1)).biUnion fun k ↦
        {((wordPow t.2.2 bound).take k, []), ([], (wordPow t.2.1 bound).take k)}
    else ∅

/-- One step of lag BFS propagation inside `S`. -/
def PairedGraph.propagateLagStep [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) (S : Finset V) (T : Finset (V × List B × List B)) :
    Finset (V × List B × List B) :=
  T ∪ T.biUnion fun t ↦
    (Finset.univ : Finset (A × V)).biUnion fun e ↦
      if e.2 ∈ S ∧ G.edge t.1 e.1 e.2 then
        {(e.2, reducePair (t.2.1 ++ G.outL t.1 e.1 e.2) (t.2.2 ++ G.outR t.1 e.1 e.2))}
      else ∅

/-- `k` iterations of lag propagation. -/
def PairedGraph.propagateLagIter [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) (S : Finset V) :
    ℕ → Finset (V × List B × List B) → Finset (V × List B × List B)
  | 0, T => T
  | k + 1, T => G.propagateLagIter S k (G.propagateLagStep S T)

/-- Check whether a propagated lag relation `R` defines a consistent `SCCDelayPotential` on `S`. -/
def PairedGraph.isConsistentLagSet [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) (S : Finset V) (R : Finset (V × List B × List B)) : Bool :=
  decide (∀ p ∈ S, ∃ t ∈ R, t.1 = p) &&
  decide (∀ t ∈ R, t.2.1 = [] ∨ t.2.2 = []) &&
  decide (∀ t₁ ∈ R, ∀ t₂ ∈ R, t₁.1 = t₂.1 → t₁.2 = t₂.2) &&
  decide (∀ t ∈ R, ∀ a : A, ∀ q ∈ S, G.edge t.1 a q = true →
    (q, reducePair (t.2.1 ++ G.outL t.1 a q) (t.2.2 ++ G.outR t.1 a q)) ∈ R)

/-- Computable decision procedure checking whether all loops in `G.sccOf q₀` have conjugate
outputs. -/
def PairedGraph.decideSCCConjugate [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) (q₀ : V) : Bool :=
  let S := G.sccOf q₀
  decide (∃ cand ∈ G.sccLagCandidates q₀,
    G.isConsistentLagSet S (G.propagateLagIter S (Fintype.card V) {(q₀, cand)}) = true)

/-- Computable decision procedure checking whether EVERY loop in `G` has conjugate outputs. -/
def PairedGraph.decideAllSCCsConjugate [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PairedGraph V A B) : Bool :=
  decide (∀ q₀ : V, G.decideSCCConjugate q₀ = true)

private theorem propagateLagIter_subset_graph [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq B] (G : PairedGraph V A B) {S : Finset V} (φ : SCCDelayPotential G S)
    (k : ℕ) {T : Finset (V × List B × List B)}
    (hT : ∀ t ∈ T, t.1 ∈ S ∧ t.2 = φ.lag t.1) :
    ∀ t ∈ G.propagateLagIter S k T, t.1 ∈ S ∧ t.2 = φ.lag t.1 := by
  induction k generalizing T with
  | zero => exact hT
  | succ k ih =>
    apply ih
    intro t ht
    simp only [PairedGraph.propagateLagStep, Finset.mem_union, Finset.mem_biUnion] at ht
    rcases ht with ht | ⟨t0, ht0, e, _, he⟩
    · exact hT t ht
    · by_cases hcond : e.2 ∈ S ∧ G.edge t0.1 e.1 e.2 = true
      · simp only [hcond, and_self, ↓reduceIte, Finset.mem_singleton] at he
        subst he
        obtain ⟨ht0S, ht0eq⟩ := hT t0 ht0
        exact ⟨hcond.1, by rw [ht0eq]; exact φ.step t0.1 ht0S e.1 e.2 hcond.1 hcond.2⟩
      · simp [hcond] at he

private theorem mem_propagateLagIter_of_walk [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq B] (G : PairedGraph V A B) {S : Finset V} (φ : SCCDelayPotential G S)
    (k : ℕ) {T : Finset (V × List B × List B)} {p : V} {w : List A} {qs : List V}
    (hp : p ∈ S) (hT : (p, φ.lag p) ∈ T) (hqs : ∀ q ∈ qs, q ∈ S)
    (hw : G.IsWalk p w qs) (hlen : w.length ≤ k) :
    (pathEnd p qs, φ.lag (pathEnd p qs)) ∈ G.propagateLagIter S k T := by
  induction k generalizing T p w qs with
  | zero =>
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw0
    cases qs with
    | nil => simpa [PairedGraph.propagateLagIter, pathEnd_nil] using hT
    | cons _ _ => exact hw.elim
  | succ k ih =>
    cases w with
    | nil =>
      cases qs with
      | nil =>
        have hT' : (p, φ.lag p) ∈ G.propagateLagStep S T := Finset.mem_union_left _ hT
        simpa [PairedGraph.propagateLagIter, pathEnd_nil] using
          ih (T := G.propagateLagStep S T) (w := []) (qs := []) hp hT' (fun _ h ↦ by cases h)
            trivial (Nat.zero_le k)
      | cons _ _ => exact hw.elim
    | cons a w =>
      cases qs with
      | nil => exact hw.elim
      | cons r qs =>
        have hr : r ∈ S := hqs r (List.mem_cons_self ..)
        have hqs' : ∀ q ∈ qs, q ∈ S := fun q hq ↦ hqs q (List.mem_cons_of_mem r hq)
        have hr_in : (r, φ.lag r) ∈ G.propagateLagStep S T := by
          refine Finset.mem_union_right _ ?_
          rw [Finset.mem_biUnion]
          refine ⟨(p, φ.lag p), hT, ?_⟩
          rw [Finset.mem_biUnion]
          refine ⟨(a, r), Finset.mem_univ _, ?_⟩
          simp only [hr, hw.1, and_self, ↓reduceIte, Finset.mem_singleton]
          rw [φ.step p hp a r hr hw.1]
        simpa [PairedGraph.propagateLagIter, pathEnd_cons] using
          ih hr hr_in hqs' hw.2 (by simp only [List.length_cons] at hlen; omega)

theorem PairedGraph.decideSCCConjugate_eq_true_iff [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq B] (G : PairedGraph V A B) (q₀ : V) :
    G.decideSCCConjugate q₀ = true ↔
      (∀ w : List A, ∀ qs : List V, G.IsWalk q₀ w qs → pathEnd q₀ qs = q₀ →
        WordConjugate (G.walkOutL q₀ w qs) (G.walkOutR q₀ w qs)) := by
  classical
  let S := G.sccOf q₀
  constructor
  · intro hdec
    simp only [decideSCCConjugate, decide_eq_true_eq] at hdec
    obtain ⟨cand, _, hcons⟩ := hdec
    set R := G.propagateLagIter S (Fintype.card V) {(q₀, cand)}
    simp only [isConsistentLagSet, Bool.and_eq_true, decide_eq_true_eq] at hcons
    obtain ⟨⟨⟨hcov, honenil⟩, huniq⟩, hstep⟩ := hcons
    let φ : SCCDelayPotential G S := {
      lag := fun p ↦ if hp : p ∈ S then (hcov p hp).choose.2 else ([], [])
      one_nil := fun p hp ↦ by
        simp only [hp, ↓reduceDIte]
        exact honenil _ (hcov p hp).choose_spec.1
      step := fun p hp a q hq hed ↦ by
        simp only [hp, hq, ↓reduceDIte]
        set tp := (hcov p hp).choose
        have htp_mem : tp ∈ R := (hcov p hp).choose_spec.1
        have htp_eq : tp.1 = p := (hcov p hp).choose_spec.2
        have hnext_mem : (q, reducePair (tp.2.1 ++ G.outL p a q) (tp.2.2 ++ G.outR p a q)) ∈ R := by
          have := hstep tp htp_mem a q hq (htp_eq.symm ▸ hed)
          simpa [htp_eq] using this
        set tq := (hcov q hq).choose
        have htq_mem : tq ∈ R := (hcov q hq).choose_spec.1
        have htq_eq : tq.1 = q := (hcov q hq).choose_spec.2
        exact huniq _ hnext_mem tq htq_mem htq_eq.symm
    }
    intro w qs hw hend
    have hqs_in := G.walk_stays_in_scc (G.self_mem_sccOf q₀) hw
      (by rw [hend]; exact G.self_mem_sccOf q₀)
    exact φ.loop_conjugate (G.self_mem_sccOf q₀) hqs_in hw hend
  · intro hloops
    obtain ⟨s, hslen, φ, hφ0⟩ := G.exists_sccDelayPotential_of_loops_conjugate q₀ hloops
    simp only [decideSCCConjugate, decide_eq_true_eq]
    have hcand : ∃ cand ∈ G.sccLagCandidates q₀,
        ∃ φ' : SCCDelayPotential G S, φ'.lag q₀ = cand := by
      by_cases hsilent : ∀ p ∈ S, ∀ a : A, ∀ q ∈ S,
          G.edge p a q = true → G.outL p a q = [] ∧ G.outR p a q = []
      · refine ⟨([], []), Finset.mem_insert_self _ _, {
          lag := fun _ ↦ ([], [])
          one_nil := fun _ _ ↦ Or.inl rfl
          step := fun p hp a q hq hed ↦ by
            obtain ⟨h1, h2⟩ := hsilent p hp a q hq hed
            simp [h1, h2, reducePair]
        }, rfl⟩
      · push Not at hsilent
        obtain ⟨p, hp, a, q, hq, hed, hne⟩ := hsilent
        obtain ⟨⟨n1, hg1⟩, _⟩ := (G.mem_sccOf_iff q₀ p).mp hp
        obtain ⟨m1, hm1, hg1'⟩ := exists_short_graphWalk hg1
        obtain ⟨w1, qs1, hlen1, hw1, he1⟩ := (G.graphWalk_iff_exists_walk q₀ p m1).mp hg1'
        obtain ⟨_, ⟨n2, hg2⟩⟩ := (G.mem_sccOf_iff q₀ q).mp hq
        obtain ⟨m2, hm2, hg2'⟩ := exists_short_graphWalk hg2
        obtain ⟨w2, qs2, hlen2, hw2, he2⟩ := (G.graphWalk_iff_exists_walk q q₀ m2).mp hg2'
        have hqs1_len := G.isWalk_length hw1
        let wL := w1 ++ a :: w2
        let qsL := qs1 ++ q :: qs2
        have hwL : G.IsWalk q₀ wL qsL :=
          (G.isWalk_append hqs1_len).mpr ⟨hw1, by rw [he1]; exact ⟨hed, hw2⟩⟩
        have heL : pathEnd q₀ qsL = q₀ := by rw [pathEnd_append, he1, pathEnd_cons, he2]
        have hqsL_in := G.walk_stays_in_scc (G.self_mem_sccOf q₀) hwL
          (by rw [heL]; exact G.self_mem_sccOf q₀)
        have hwL_len : wL.length ≤ 2 * Fintype.card V := by
          simp only [wL, List.length_append, List.length_cons]; omega
        have hmem_pairs : (q₀, G.walkOutL q₀ wL qsL, G.walkOutR q₀ wL qsL) ∈
            G.sccWalkPairs S q₀ (2 * Fintype.card V) := by
          simpa [heL] using G.mem_sccWalkPairs_of_walk hwL_len hqsL_in hwL
        set u₁ := G.walkOutL q₀ wL qsL
        set v₁ := G.walkOutR q₀ wL qsL
        have hu1_or_v1 : u₁ ≠ [] ∨ v₁ ≠ [] := by
          have hL : u₁ = G.walkOutL q₀ w1 qs1 ++ G.outL p a q ++ G.walkOutL q w2 qs2 := by
            simp only [u₁, wL, qsL, G.walkOutL_append hqs1_len, he1, PairedGraph.walkOutL,
              List.append_assoc]
          have hR : v₁ = G.walkOutR q₀ w1 qs1 ++ G.outR p a q ++ G.walkOutR q w2 qs2 := by
            simp only [v₁, wL, qsL, G.walkOutR_append hqs1_len, he1, PairedGraph.walkOutR,
              List.append_assoc]
          by_cases h1 : G.outL p a q = []
          · right
            have h2 := hne h1
            intro hv; rw [hv] at hR
            exact h2 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hR.symm).1).2
          · left
            intro hu; rw [hu] at hL
            exact h1 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hL.symm).1).2
        have hconj1 : WordConjugate u₁ v₁ := hloops wL qsL hwL heL
        have hlen12 : u₁.length = v₁.length := wordConjugate_length_eq hconj1
        have hu1_ne : u₁ ≠ [] := by
          rcases hu1_or_v1 with h | h
          · exact h
          · intro hu; exact h (List.eq_nil_of_length_eq_zero (by rw [← hlen12, hu]; rfl))
        have hv1_ne : v₁ ≠ [] := fun hv ↦
          hu1_ne (List.eq_nil_of_length_eq_zero (by rw [hlen12, hv]; rfl))
        have hred := φ.walk_eq (G.self_mem_sccOf q₀) hqsL_in hwL
        rw [heL] at hred
        obtain ⟨z, hzL, hzR⟩ := reducePair_spec ((φ.lag q₀).1 ++ u₁) ((φ.lag q₀).2 ++ v₁)
        rw [hred] at hzL hzR
        set bound := 8 * Fintype.card V * G.maxEdgeOutLen
        refine ⟨φ.lag q₀, Finset.mem_insert_of_mem ?_, φ, rfl⟩
        rw [Finset.mem_biUnion]
        refine ⟨(q₀, u₁, v₁), hmem_pairs, ?_⟩
        have hcond : (q₀, u₁, v₁).1 = q₀ ∧ (q₀, u₁, v₁).2.1 ≠ [] ∧ (q₀, u₁, v₁).2.2 ≠ [] :=
          ⟨rfl, hu1_ne, hv1_ne⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, Finset.mem_biUnion]
        refine ⟨s.length, Finset.mem_range.mpr (by omega), ?_⟩
        rcases hφ0 with hleft | hright
        · rw [hleft] at hzL hzR ⊢
          simp only [List.nil_append, List.append_nil] at hzR
          rw [← hzR] at hzL
          have hs_eq := eq_take_wordPow_of_comm_left hv1_ne hzL hslen
          rw [← hs_eq]
          exact Finset.mem_insert_self _ _
        · rw [hright] at hzL hzR ⊢
          simp only [List.nil_append, List.append_nil] at hzL
          rw [← hzL] at hzR
          have hs_eq := eq_take_wordPow_of_comm_right hu1_ne hzR.symm hslen
          rw [← hs_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨cand, hcand_mem, φ', hφ'0⟩ := hcand
    refine ⟨cand, hcand_mem, ?_⟩
    set R := G.propagateLagIter S (Fintype.card V) {(q₀, cand)}
    have hinit : ∀ t ∈ ({(q₀, cand)} : Finset (V × List B × List B)),
        t.1 ∈ S ∧ t.2 = φ'.lag t.1 := by
      intro t ht
      rw [Finset.mem_singleton] at ht; subst ht
      exact ⟨G.self_mem_sccOf q₀, hφ'0.symm⟩
    have hsub : ∀ t ∈ R, t.1 ∈ S ∧ t.2 = φ'.lag t.1 :=
      propagateLagIter_subset_graph G φ' (Fintype.card V) hinit
    have hcov : ∀ p ∈ S, (p, φ'.lag p) ∈ R := by
      intro p hp
      obtain ⟨⟨n, hgw⟩, _⟩ := (G.mem_sccOf_iff q₀ p).mp hp
      obtain ⟨m, hm, hgw'⟩ := exists_short_graphWalk hgw
      obtain ⟨w, qs, hlen, hw, hend⟩ := (G.graphWalk_iff_exists_walk q₀ p m).mp hgw'
      have hqs_in := G.walk_stays_in_scc (G.self_mem_sccOf q₀) hw (by rw [hend]; exact hp)
      have := mem_propagateLagIter_of_walk G φ' (Fintype.card V) (G.self_mem_sccOf q₀)
        (by rw [hφ'0]; exact Finset.mem_singleton_self _) hqs_in hw (by omega)
      rwa [hend] at this
    simp only [isConsistentLagSet, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨fun p hp ↦ ⟨(p, φ'.lag p), hcov p hp, rfl⟩,
      fun t ht ↦ by obtain ⟨h1, h2⟩ := hsub t ht; rw [h2]; exact φ'.one_nil t.1 h1⟩,
      fun t₁ ht₁ t₂ ht₂ heq ↦ by
        obtain ⟨_, h1⟩ := hsub t₁ ht₁
        obtain ⟨_, h2⟩ := hsub t₂ ht₂
        rw [h1, h2, heq]⟩,
      fun t ht a q hq hed ↦ by
        obtain ⟨htS, hteq⟩ := hsub t ht
        rw [hteq, φ'.step t.1 htS a q hq hed]
        exact hcov q hq⟩

theorem PairedGraph.decideAllSCCsConjugate_eq_true_iff [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq B] (G : PairedGraph V A B) :
    G.decideAllSCCsConjugate = true ↔ G.AllLoopsConjugate := by
  simp only [decideAllSCCsConjugate, AllLoopsConjugate, decide_eq_true_eq,
    G.decideSCCConjugate_eq_true_iff]

/-- Global walk edit-distance bound from `AllLoopsConjugate`, proved via SCC condensation
(`Cslib.Algorithms.Lean.DFS.sccs`) and SCC delay potentials. -/
theorem PairedGraph.exists_walkDist_bound_of_allLoopsConjugate [Finite V] [Finite A]
    [DecidableEq B] (G : PairedGraph V A B) (d : EditMetric) (hconj : G.AllLoopsConjugate) :
    ∃ K : ℕ, ∀ (p : V) (w : List A) (qs : List V),
      G.IsWalk p w qs → wordDist d (G.walkOutL p w qs) (G.walkOutR p w qs) ≤ K := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype A := Fintype.ofFinite A
  have hscc_bound : ∀ q₀ : V, ∃ B_q : ℕ, ∀ (p : V) (w : List A) (qs : List V),
      p ∈ G.sccOf q₀ → (∀ r ∈ qs, r ∈ G.sccOf q₀) → G.IsWalk p w qs →
      wordDist d (G.walkOutL p w qs) (G.walkOutR p w qs) ≤ B_q := by
    intro q₀
    obtain ⟨_, _, φ, _⟩ := G.exists_sccDelayPotential_of_loops_conjugate q₀ (hconj q₀)
    let Mφ := (Finset.univ : Finset V).sup fun v ↦ (φ.lag v).1.length + (φ.lag v).2.length
    refine ⟨2 * Mφ, fun p w qs hp hqs hw ↦ ?_⟩
    have h1 := φ.walk_wordDist_le d hp hqs hw
    have hp_le : (φ.lag p).1.length + (φ.lag p).2.length ≤ Mφ :=
      Finset.le_sup (f := fun v ↦ (φ.lag v).1.length + (φ.lag v).2.length) (Finset.mem_univ p)
    have hq_le : (φ.lag (pathEnd p qs)).1.length + (φ.lag (pathEnd p qs)).2.length ≤ Mφ :=
      Finset.le_sup (f := fun v ↦ (φ.lag v).1.length + (φ.lag v).2.length) (Finset.mem_univ _)
    omega
  let B_all := (Finset.univ : Finset V).sup fun q₀ ↦ (hscc_bound q₀).choose
  have hB_scc : ∀ (q₀ p : V) (w : List A) (qs : List V),
      p ∈ G.sccOf q₀ → (∀ r ∈ qs, r ∈ G.sccOf q₀) → G.IsWalk p w qs →
      wordDist d (G.walkOutL p w qs) (G.walkOutR p w qs) ≤ B_all := by
    intro q₀ p w qs hp hqs hw
    exact ((hscc_bound q₀).choose_spec p w qs hp hqs hw).trans
      (Finset.le_sup (f := fun q ↦ (hscc_bound q).choose) (Finset.mem_univ q₀))
  let vs := (Finset.univ : Finset V).toList
  have hvs : ∀ v : V, v ∈ vs := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  let adj := G.adjList vs
  let comps := Cslib.Algorithms.Lean.DFS.sccs adj vs
  have hcond : Cslib.Algorithms.Lean.DFS.IsSCCCondensation adj comps :=
    Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs hvs
  let idx := Cslib.Algorithms.Lean.DFS.indexComponents comps
  have hidx_edge : ∀ {u v : V} {a : A}, G.edge u a v = true → idx u ≤ idx v := by
    intro u v a hed
    apply hcond.indexComponents_le_of_edge
    simp only [Cslib.Algorithms.Lean.DFS.Edge, adj, adjList, List.mem_filter, edgeGraph,
      decide_eq_true_eq]
    exact ⟨hvs v, a, hed⟩
  have hidx_walk : ∀ {p : V} {w : List A} {qs : List V}, G.IsWalk p w qs →
      idx p ≤ idx (pathEnd p qs) := by
    intro p w qs hw
    induction w generalizing p qs with
    | nil => cases qs with | nil => exact le_rfl | cons _ _ => exact hw.elim
    | cons a w ih =>
      cases qs with
      | nil => exact hw.elim
      | cons r qs => exact (hidx_edge hw.1).trans (ih hw.2)
  let M := G.maxEdgeOutLen
  have hmain : ∀ (k : ℕ) (p : V) (w : List A) (qs : List V),
      G.IsWalk p w qs → idx (pathEnd p qs) - idx p ≤ k →
      wordDist d (G.walkOutL p w qs) (G.walkOutR p w qs) ≤ (k + 1) * B_all + k * (2 * M) := by
    intro k
    induction k with
    | zero =>
      intro p w qs hw hdiff
      have heq_idx : idx (pathEnd p qs) = idx p := by
        have hle := hidx_walk hw; omega
      have hsc : Cslib.Algorithms.Lean.DFS.StronglyConnected adj p (pathEnd p qs) :=
        (hcond.indexComponents_eq_iff p (pathEnd p qs)).mp heq_idx.symm
      have hend_in : pathEnd p qs ∈ G.sccOf p :=
        (G.mem_sccOf_iff_stronglyConnected hvs p (pathEnd p qs)).mpr hsc
      have hqs_in := G.walk_stays_in_scc (G.self_mem_sccOf p) hw hend_in
      simpa using hB_scc p p w qs (G.self_mem_sccOf p) hqs_in hw
    | succ k ih =>
      intro p w qs hw hdiff
      by_cases hsame : idx (pathEnd p qs) = idx p
      · have hle := ih p w qs hw (by omega)
        have hstep1 : (k + 1) * B_all ≤ (k + 2) * B_all := Nat.mul_le_mul_right B_all (by omega)
        have hstep2 : k * (2 * M) ≤ (k + 1) * (2 * M) := Nat.mul_le_mul_right (2 * M) (by omega)
        exact hle.trans (Nat.add_le_add hstep1 hstep2)
      · have hsplit : ∀ (p' : V) (w' : List A) (qs' : List V),
            idx p' = idx p → G.IsWalk p' w' qs' → idx p < idx (pathEnd p' qs') →
            ∃ (w₁ w₂ : List A) (a : A) (qs₁ qs₂ : List V) (r : V),
              w' = w₁ ++ a :: w₂ ∧ qs' = qs₁ ++ r :: qs₂ ∧ qs₁.length = w₁.length ∧
              G.IsWalk p' w₁ qs₁ ∧ idx (pathEnd p' qs₁) = idx p ∧
              G.edge (pathEnd p' qs₁) a r = true ∧ idx p < idx r ∧ G.IsWalk r w₂ qs₂ := by
          intro p' w'
          induction w' generalizing p' with
          | nil =>
            intro qs' hp' hw' hgt
            cases qs' with
            | nil => simp [pathEnd_nil, hp'] at hgt
            | cons _ _ => exact hw'.elim
          | cons a w' ih' =>
            intro qs' hp' hw' hgt
            cases qs' with
            | nil => exact hw'.elim
            | cons r qs' =>
              have hge : idx p ≤ idx r := hp' ▸ hidx_edge hw'.1
              by_cases hlt : idx p < idx r
              · exact ⟨[], w', a, [], qs', r, rfl, rfl, rfl, trivial, hp', hw'.1, hlt, hw'.2⟩
              · have hr_eq : idx r = idx p := by omega
                obtain ⟨w₁, w₂, b, qs₁, qs₂, r₂, rfl, rfl, hlen1, hw1, he1, hed2, hlt2, hw2⟩ :=
                  ih' r qs' hr_eq hw'.2 hgt
                exact ⟨a :: w₁, w₂, b, r :: qs₁, qs₂, r₂, rfl, rfl, by simp [hlen1],
                  ⟨hw'.1, hw1⟩, he1, hed2, hlt2, hw2⟩
        have hlt_end : idx p < idx (pathEnd p qs) := by
          have := hidx_walk hw; omega
        obtain ⟨w₁, w₂, a, qs₁, qs₂, r, rfl, rfl, hlen1, hw1, he1, hed, hlt_r, hw2⟩ :=
          hsplit p w qs rfl hw hlt_end
        have hend_in1 : pathEnd p qs₁ ∈ G.sccOf p :=
          (G.mem_sccOf_iff_stronglyConnected hvs p _).mpr
            ((hcond.indexComponents_eq_iff p _).mp he1.symm)
        have hqs1_in := G.walk_stays_in_scc (G.self_mem_sccOf p) hw1 hend_in1
        have hd1 : wordDist d (G.walkOutL p w₁ qs₁) (G.walkOutR p w₁ qs₁) ≤ B_all :=
          hB_scc p p w₁ qs₁ (G.self_mem_sccOf p) hqs1_in hw1
        have hde : wordDist d (G.outL (pathEnd p qs₁) a r) (G.outR (pathEnd p qs₁) a r) ≤
            2 * M := by
          have h1 : (G.outL (pathEnd p qs₁) a r).length ≤ M := by
            have := G.walkOutL_length_le (p := pathEnd p qs₁) (w := [a]) (qs := [r]) ⟨hed, trivial⟩
            simpa [walkOutL] using this
          have h2 : (G.outR (pathEnd p qs₁) a r).length ≤ M := by
            have := G.walkOutR_length_le (p := pathEnd p qs₁) (w := [a]) (qs := [r]) ⟨hed, trivial⟩
            simpa [walkOutR] using this
          exact (wordDist_le_length_add d _ _).trans (by omega)
        have hend_eq : pathEnd p (qs₁ ++ r :: qs₂) = pathEnd r qs₂ := by
          rw [pathEnd_append, pathEnd_cons]
        have hdiff' : idx (pathEnd r qs₂) - idx p ≤ k + 1 := by rwa [hend_eq] at hdiff
        have hle_end2 : idx r ≤ idx (pathEnd r qs₂) := hidx_walk hw2
        have hd2 : wordDist d (G.walkOutL r w₂ qs₂) (G.walkOutR r w₂ qs₂) ≤
            (k + 1) * B_all + k * (2 * M) :=
          ih r w₂ qs₂ hw2 (by omega)
        rw [G.walkOutL_append hlen1, G.walkOutR_append hlen1]
        simp only [PairedGraph.walkOutL, PairedGraph.walkOutR]
        have hstep_sum : B_all + (2 * M + ((k + 1) * B_all + k * (2 * M))) =
            (k + 2) * B_all + (k + 1) * (2 * M) := by
          have hA : B_all + (k + 1) * B_all = (k + 2) * B_all := by
            rw [Nat.add_comm B_all, ← Nat.succ_mul]
          have hB : 2 * M + k * (2 * M) = (k + 1) * (2 * M) := by
            rw [Nat.add_comm (2 * M), ← Nat.succ_mul]
          omega
        calc wordDist d (G.walkOutL p w₁ qs₁ ++ (G.outL (pathEnd p qs₁) a r ++ G.walkOutL r w₂ qs₂))
              (G.walkOutR p w₁ qs₁ ++ (G.outR (pathEnd p qs₁) a r ++ G.walkOutR r w₂ qs₂))
            ≤ wordDist d (G.walkOutL p w₁ qs₁) (G.walkOutR p w₁ qs₁) +
              wordDist d (G.outL (pathEnd p qs₁) a r ++ G.walkOutL r w₂ qs₂)
                (G.outR (pathEnd p qs₁) a r ++ G.walkOutR r w₂ qs₂) :=
              wordDist_append_le d _ _ _ _
          _ ≤ B_all + (wordDist d (G.outL (pathEnd p qs₁) a r) (G.outR (pathEnd p qs₁) a r) +
                wordDist d (G.walkOutL r w₂ qs₂) (G.walkOutR r w₂ qs₂)) :=
              Nat.add_le_add hd1 (wordDist_append_le d _ _ _ _)
          _ ≤ B_all + (2 * M + ((k + 1) * B_all + k * (2 * M))) :=
              Nat.add_le_add_left (Nat.add_le_add hde hd2) _
          _ = (k + 2) * B_all + (k + 1) * (2 * M) := hstep_sum
  refine ⟨(Fintype.card V + 1) * B_all + Fintype.card V * (2 * M), fun p w qs hw ↦ ?_⟩
  apply hmain (Fintype.card V) p w qs hw
  have hlt : idx (pathEnd p qs) < comps.length := hcond.indexComponents_lt (pathEnd p qs)
  have hle : comps.length ≤ Fintype.card V := hcond.length_le_card
  omega

end PairedGraphs

end Papers.arxiv_2605_06269
