module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2609_17027.LaminarContour

/-!
# Supports, Cores, and Literal Contours Carried by Noncrossing Matchings

Given a stutter-free word `v : List B` (equivalently a reduced word in any universal Coxeter
system on `B`) and any noncrossing equal-label partial matching `P : NoncrossingMatching v` with
`0 < P.unmatchedCount` unmatched positions, this module decomposes supports into boundary words
plus cores, partitions each nonsingleton core across maximal proper laminar-family children, and
builds a literal multi-way contour tree `matchingMultiContour P` together with its ordered full
binary tree refinement reproducing `v` letter for letter, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17027.supportStart`, `Papers.arxiv_2609_17027.supportEnd`,
  `Papers.arxiv_2609_17027.supportWord`, `Papers.arxiv_2609_17027.coreStart`,
  `Papers.arxiv_2609_17027.coreEnd`, `Papers.arxiv_2609_17027.coreWord`,
  `Papers.arxiv_2609_17027.maximalChildrenSet`,
  `Papers.arxiv_2609_17027.maximalChildren`: supports, cores, and ordered maximal proper
  children of laminar-family intervals, together with the support-partition results
  (`supportWord_univ`, `coreWord_singleton`, `coreWord_eq_flatten_maximalChildren`,
  `maximalChildren_support_partition`, `sum_card_maximalChildren`).
* `Papers.arxiv_2609_17027.matchingMultiContourAt`,
  `Papers.arxiv_2609_17027.matchingMultiContour`,
  `Papers.arxiv_2609_17027.wellFormed_matchingMultiContour`,
  `Papers.arxiv_2609_17027.leafCount_matchingMultiContour`,
  `Papers.arxiv_2609_17027.word_matchingMultiContour`,
  `Papers.arxiv_2609_17027.exists_coxeterContour_of_isChain_ne`,
  `Papers.arxiv_2609_17027.exists_coxeterContour_of_isReduced`: literal multi-way and full
  binary Coxeter contour decompositions for arbitrary noncrossing matchings with at least one
  unmatched position.

## Source correspondence

Section 4 (`Contours carried by noncrossing matchings`, lines 752–900) of
`main_.tex` (`arXiv:2609.17027v1`, `2026-09-15`):
* Lines 752–762 & `\label{lem:support-partition}` (Lemma 4.3): `supportStart`, `supportEnd`,
  `supportWord`, `coreStart`, `coreEnd`, `coreWord`, `supportWord_eq_boundary_core_reverse`,
  `supportStart_univ`, `supportEnd_univ`, `supportWord_univ`, `coreStart_singleton`,
  `coreEnd_singleton`, `coreWord_singleton`, `supportWord_singleton`,
  `supportWord_singleton_odd_palindrome`, `maximalChildrenSet`, `maximalChildren`,
  `two_le_length_maximalChildren`, `maximalChildren_support_partition`,
  `coreWord_eq_flatten_maximalChildren`, `sum_card_maximalChildren`.
* `\label{prop:contour}` (Proposition 4.4) and Remark 4.5: `matchingMultiContourAt`,
  `matchingMultiContour`, `wellFormed_matchingMultiContour`, `leafCount_matchingMultiContour`,
  `word_matchingMultiContour`, `exists_coxeterContour_of_isChain_ne`,
  `exists_coxeterContour_of_isReduced`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

private lemma slice_append_slice {B : Type*} (v : List B) {L M R : ℕ}
    (hLM : L ≤ M) (hMR : M ≤ R) (hRv : R ≤ v.length) :
    (v.drop L).take (R - L) = (v.drop L).take (M - L) ++ (v.drop M).take (R - M) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_take, List.getElem_drop]
  by_cases hlt : i < M - L
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop]
    congr 1; omega

/-! ### 5. Supports, cores, and the support-partition lemma -/

/-- Left endpoint (inclusive) of the half-open support interval `[supportStart P J, supportEnd P J)`
of a laminar-family member `J`. -/
def supportStart {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : ℕ :=
  if hE : (boundaryArcs P J).Nonempty then
    (outerLeft P J hE).1
  else if h1 : J.card = 1 then
    (unmatchedPos P (J.min' (Finset.card_pos.mp (by omega)))).1
  else
    0

/-- Right endpoint (exclusive) of the half-open support interval
`[supportStart P J, supportEnd P J)` of a laminar-family member `J`. -/
def supportEnd {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : ℕ :=
  if hE : (boundaryArcs P J).Nonempty then
    (P.perm (outerLeft P J hE)).1 + 1
  else if h1 : J.card = 1 then
    (unmatchedPos P (J.min' (Finset.card_pos.mp (by omega)))).1 + 1
  else
    v.length

/-- Definitional unfolding of `supportStart`. -/
theorem supportStart_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    supportStart P J =
      if hE : (boundaryArcs P J).Nonempty then
        (outerLeft P J hE).1
      else if h1 : J.card = 1 then
        (unmatchedPos P (J.min' (Finset.card_pos.mp (by omega)))).1
      else
        0 := by rfl

/-- Definitional unfolding of `supportEnd`. -/
theorem supportEnd_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    supportEnd P J =
      if hE : (boundaryArcs P J).Nonempty then
        (P.perm (outerLeft P J hE)).1 + 1
      else if h1 : J.card = 1 then
        (unmatchedPos P (J.min' (Finset.card_pos.mp (by omega)))).1 + 1
      else
        v.length := by rfl

/-- Left endpoint (inclusive) of the half-open core interval of `J`, obtained by removing the
`(boundaryArcs P J).card` left boundary positions from `supportStart P J`. -/
def coreStart {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : ℕ :=
  supportStart P J + (boundaryArcs P J).card

/-- Right endpoint (exclusive) of the half-open core interval of `J`, obtained by removing the
`(boundaryArcs P J).card` right boundary positions from `supportEnd P J`. -/
def coreEnd {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : ℕ :=
  supportEnd P J - (boundaryArcs P J).card

/-- Definitional unfolding of `coreStart`. -/
theorem coreStart_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    coreStart P J = supportStart P J + (boundaryArcs P J).card := by rfl

/-- Definitional unfolding of `coreEnd`. -/
theorem coreEnd_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    coreEnd P J = supportEnd P J - (boundaryArcs P J).card := by rfl

/-- The literal subword of `v` supported on `[supportStart P J, supportEnd P J)`. -/
def supportWord {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : List B :=
  (v.drop (supportStart P J)).take (supportEnd P J - supportStart P J)

/-- Definitional unfolding of `supportWord`. -/
theorem supportWord_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    supportWord P J = (v.drop (supportStart P J)).take (supportEnd P J - supportStart P J) := by rfl

/-- The literal core subword of `v` supported on `[coreStart P J, coreEnd P J)`. -/
def coreWord {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : List B :=
  (v.drop (coreStart P J)).take (coreEnd P J - coreStart P J)

/-- Definitional unfolding of `coreWord`. -/
theorem coreWord_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    coreWord P J = (v.drop (coreStart P J)).take (coreEnd P J - coreStart P J) := by rfl

/-- Well-ordering bounds linking the support and core endpoints of any `J` when `v` is stutter-free
and `0 < P.unmatchedCount`. -/
theorem core_bounds {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} :
    supportStart P J ≤ coreStart P J ∧ coreStart P J < coreEnd P J ∧
      coreEnd P J ≤ supportEnd P J ∧ supportEnd P J ≤ v.length := by
  have hvpos : 0 < v.length := lt_of_lt_of_le hm P.toPartialMatching.unmatchedCount_le
  by_cases hE : (boundaryArcs P J).Nonempty
  · obtain ⟨hgap, -, -⟩ := boundaryChain_structure hv P hE
    have hb := (P.perm (outerLeft P J hE)).isLt
    simp only [coreStart_def, coreEnd_def, supportStart_def, supportEnd_def, dite_eq_left hE]
    omega
  · have hcard0 : (boundaryArcs P J).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hE)
    simp only [coreStart_def, coreEnd_def, hcard0, Nat.add_zero, Nat.sub_zero,
      supportStart_def, supportEnd_def, dite_eq_right hE]
    split_ifs with h1
    · have hlt := (unmatchedPos P (J.min' (Finset.card_pos.mp (by omega)))).isLt
      omega
    · omega

/-- Every support subword decomposes literally as
`boundaryWord P J ++ coreWord P J ++ (boundaryWord P J).reverse`. -/
theorem supportWord_eq_boundary_core_reverse {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    (J : Finset (Fin P.unmatchedCount)) :
    supportWord P J = boundaryWord P J ++ coreWord P J ++ (boundaryWord P J).reverse := by
  by_cases hE : (boundaryArcs P J).Nonempty
  · obtain ⟨h1, h2, h3, h4⟩ := core_bounds hv P hm (J := J)
    have hL : supportStart P J = (outerLeft P J hE).1 := by rw [supportStart_def, dite_eq_left hE]
    have hR : supportEnd P J = (P.perm (outerLeft P J hE)).1 + 1 := by
      rw [supportEnd_def, dite_eq_left hE]
    have hq1 : coreStart P J - supportStart P J = (boundaryArcs P J).card := by
      rw [coreStart_def]; omega
    have hq2 : supportEnd P J - coreEnd P J = (boundaryArcs P J).card := by
      rw [coreEnd_def]; omega
    have hs1 := slice_append_slice v h1 (h2.le.trans h3) h4
    have hs2 := slice_append_slice v h2.le h3 h4
    rw [supportWord_def, hs1, hs2, hq1, hq2, ← List.append_assoc]
    rw [coreWord_def]
    congr 1
    · congr 1
      rw [boundaryWord_def, dite_eq_left hE, hL]
    · rw [coreEnd_def, hR]
      exact rightBoundaryWord_eq_reverse hv P hE
  · have hE_eq : boundaryArcs P J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    have hcard0 : (boundaryArcs P J).card = 0 := Finset.card_eq_zero.mpr hE_eq
    rw [boundaryWord_of_empty P hE_eq, List.reverse_nil, List.nil_append, List.append_nil,
      supportWord_def, coreWord_def, coreStart_def, coreEnd_def, hcard0, Nat.add_zero, Nat.sub_zero]

/-- The support of the root interval `Finset.univ` starts at `0`. -/
theorem supportStart_univ {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (_hm : 0 < P.unmatchedCount) :
    supportStart P Finset.univ = 0 := by
  by_cases hE : (boundaryArcs P Finset.univ).Nonempty
  · rw [supportStart_def, dite_eq_left hE]
    set a₁ := outerLeft P Finset.univ hE
    set b₁ := P.perm a₁
    have ha₁b₁ : (a₁, b₁) ∈ boundaryArcs P Finset.univ := outerArc_mem P Finset.univ hE
    rcases mem_boundaryArcs.mp ha₁b₁ with ⟨harc₁, hI₁⟩
    by_contra hne0
    have ha₁_pos : 0 < a₁.1 := Nat.pos_of_ne_zero hne0
    have hvpos : 0 < v.length := lt_trans ha₁_pos a₁.isLt
    let p : Fin v.length := ⟨0, hvpos⟩
    have hp_lt : p < a₁ := Fin.lt_def.mpr ha₁_pos
    have hp_matched : P.perm p ≠ p := by
      intro hfix
      obtain ⟨r, hr⟩ := exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
      have hr_mem : r ∈ leafInterval P (a₁, b₁) := hI₁.symm ▸ Finset.mem_univ r
      have ha₁_lt : a₁ < p := hr ▸ (mem_leafInterval.mp hr_mem).1
      exact lt_asymm hp_lt ha₁_lt
    let q := P.perm p
    have hp_lt_q : p < q := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hq0 ↦ hp_matched (Fin.ext hq0))
    have hpq_arc : (p, q) ∈ P.arcs := PartialMatching.mem_arcs.mpr ⟨rfl, hp_lt_q⟩
    have hne_arc : (p, q) ≠ (a₁, b₁) := fun h ↦ hp_lt.ne (congrArg Prod.fst h)
    rcases arc_trichotomy hpq_arc harc₁ hne_arc with h | h | ⟨h1, h2⟩ | ⟨h1, _⟩
    · obtain ⟨r, hr⟩ := leafInterval_nonempty hv P hpq_arc
      have hr_univ : r ∈ leafInterval P (a₁, b₁) := hI₁.symm ▸ Finset.mem_univ r
      exact lt_asymm (mem_leafInterval.mp hr).2 (h.trans (mem_leafInterval.mp hr_univ).1)
    · exact lt_asymm (hp_lt.trans (arc_lt harc₁)) h
    · have hI_pq : leafInterval P (p, q) = Finset.univ := by
        refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
        rw [← hI₁]; exact leafInterval_subset_of_nested P h1.le h2.le
      have hpq_bd : (p, q) ∈ boundaryArcs P Finset.univ := mem_boundaryArcs.mpr ⟨hpq_arc, hI_pq⟩
      exact lt_irrefl _ (lt_of_lt_of_le hp_lt (outerLeft_le P Finset.univ hE hpq_bd))
    · exact lt_asymm hp_lt h1
  · rw [supportStart_def, dite_eq_right hE]
    split_ifs with h1
    · have hno_arcs : P.arcs = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
        obtain ⟨r, hr⟩ := leafInterval_nonempty hv P he
        have hI : leafInterval P e = Finset.univ := by
          ext x
          simp only [Finset.mem_univ, iff_true]
          have hx : x = r :=
            Finset.card_le_one.mp (le_of_eq h1) x (Finset.mem_univ x) r (Finset.mem_univ r)
          exact hx ▸ hr
        exact hE ⟨e, mem_boundaryArcs.mpr ⟨he, hI⟩⟩
      have hlen : v.length = 1 := by
        have hsum := P.two_mul_card_arcs_add_unmatchedCount
        have hcard_univ : (Finset.univ : Finset (Fin P.unmatchedCount)).card = P.unmatchedCount :=
          Fintype.card_fin _
        rw [hno_arcs, Finset.card_empty] at hsum
        omega
      have hlt := (unmatchedPos P (Finset.univ.min' (Finset.card_pos.mp (by omega)))).isLt
      omega
    · rfl

/-- The support of the root interval `Finset.univ` ends at `v.length`. -/
theorem supportEnd_univ {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (_hm : 0 < P.unmatchedCount) :
    supportEnd P Finset.univ = v.length := by
  by_cases hE : (boundaryArcs P Finset.univ).Nonempty
  · rw [supportEnd_def, dite_eq_left hE]
    set a₁ := outerLeft P Finset.univ hE
    set b₁ := P.perm a₁
    have ha₁b₁ : (a₁, b₁) ∈ boundaryArcs P Finset.univ := outerArc_mem P Finset.univ hE
    rcases mem_boundaryArcs.mp ha₁b₁ with ⟨harc₁, hI₁⟩
    by_contra hne
    have hb₁_lt : b₁.1 + 1 < v.length := by have := b₁.isLt; omega
    let p : Fin v.length := ⟨v.length - 1, by omega⟩
    have hp_val : p.1 = v.length - 1 := rfl
    have hp_gt : b₁ < p := Fin.lt_def.mpr (by dsimp [p]; omega)
    have hp_matched : P.perm p ≠ p := by
      intro hfix
      obtain ⟨r, hr⟩ := exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
      have hr_mem : r ∈ leafInterval P (a₁, b₁) := hI₁.symm ▸ Finset.mem_univ r
      have hb₁_gt : p < b₁ := hr ▸ (mem_leafInterval.mp hr_mem).2
      exact lt_asymm hp_gt hb₁_gt
    let q := P.perm p
    have hq_lt_p : q < p := Fin.lt_def.mpr (by
      have hq_le : q.1 ≤ v.length - 1 := by have := q.isLt; omega
      have hne_val : q.1 ≠ v.length - 1 := fun h ↦ hp_matched (Fin.ext h)
      omega)
    have hqp_arc : (q, p) ∈ P.arcs := PartialMatching.mem_arcs.mpr ⟨P.perm_apply_perm p, hq_lt_p⟩
    have hne_arc : (q, p) ≠ (a₁, b₁) := fun h ↦ hp_gt.ne' (congrArg Prod.snd h)
    rcases arc_trichotomy hqp_arc harc₁ hne_arc with h | h | ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact lt_asymm ((arc_lt harc₁).trans hp_gt) h
    · obtain ⟨r, hr⟩ := leafInterval_nonempty hv P hqp_arc
      have hr_univ : r ∈ leafInterval P (a₁, b₁) := hI₁.symm ▸ Finset.mem_univ r
      exact lt_asymm (mem_leafInterval.mp hr).1 ((mem_leafInterval.mp hr_univ).2.trans h)
    · have hI_qp : leafInterval P (q, p) = Finset.univ := by
        refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
        rw [← hI₁]; exact leafInterval_subset_of_nested P h1.le h2.le
      have hqp_bd : (q, p) ∈ boundaryArcs P Finset.univ := mem_boundaryArcs.mpr ⟨hqp_arc, hI_qp⟩
      exact lt_irrefl _ (lt_of_lt_of_le h1 (outerLeft_le P Finset.univ hE hqp_bd))
    · exact lt_asymm hp_gt h2
  · rw [supportEnd_def, dite_eq_right hE]
    split_ifs with h1
    · have hno_arcs : P.arcs = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
        obtain ⟨r, hr⟩ := leafInterval_nonempty hv P he
        have hI : leafInterval P e = Finset.univ := by
          ext x
          simp only [Finset.mem_univ, iff_true]
          have hx : x = r :=
            Finset.card_le_one.mp (le_of_eq h1) x (Finset.mem_univ x) r (Finset.mem_univ r)
          exact hx ▸ hr
        exact hE ⟨e, mem_boundaryArcs.mpr ⟨he, hI⟩⟩
      have hlen : v.length = 1 := by
        have hsum := P.two_mul_card_arcs_add_unmatchedCount
        have hcard_univ : (Finset.univ : Finset (Fin P.unmatchedCount)).card = P.unmatchedCount :=
          Fintype.card_fin _
        rw [hno_arcs, Finset.card_empty] at hsum
        omega
      have hlt := (unmatchedPos P (Finset.univ.min' (Finset.card_pos.mp (by omega)))).isLt
      omega
    · rfl

/-- The support subword of the root interval `Finset.univ` is the entire word `v`. -/
theorem supportWord_univ {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    supportWord P Finset.univ = v := by
  rw [supportWord_def, supportStart_univ hv P hm, supportEnd_univ hv P hm]
  simp

private lemma singleton_core_eq {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (r : Fin P.unmatchedCount) :
    coreStart P {r} = (unmatchedPos P r).1 ∧ coreEnd P {r} = (unmatchedPos P r).1 + 1 := by
  by_cases hE : (boundaryArcs P {r}).Nonempty
  · obtain ⟨hgap, hchain, hbd⟩ := boundaryChain_structure hv P hE
    set a₁ := outerLeft P {r} hE
    set b₁ := P.perm a₁
    set q := (boundaryArcs P {r}).card
    have hq_pos : 0 < q := Finset.card_pos.mpr hE
    have hcs : coreStart P {r} = a₁.1 + q := by
      rw [coreStart_def, supportStart_def, dite_eq_left hE]
    have hce : coreEnd P {r} = b₁.1 + 1 - q := by
      rw [coreEnd_def, supportEnd_def, dite_eq_left hE]
    obtain ⟨ha_lt, hb_lt, hinner⟩ := hchain (q - 1) (by omega)
    let a_q : Fin v.length := ⟨a₁.1 + (q - 1), ha_lt⟩
    let b_q : Fin v.length := ⟨b₁.1 - (q - 1), hb_lt⟩
    rcases mem_boundaryArcs.mp hinner with ⟨hinner_arc, hinner_I⟩
    have hr_in : r ∈ leafInterval P (a_q, b_q) := hinner_I.symm ▸ Finset.mem_singleton_self r
    rcases mem_leafInterval.mp hr_in with ⟨hr1, hr2⟩
    have hr1_val : a₁.1 + q ≤ (unmatchedPos P r).1 := by
      have : a_q.1 < (unmatchedPos P r).1 := hr1
      dsimp [a_q] at this; omega
    have hr2_val : (unmatchedPos P r).1 + 1 ≤ b₁.1 + 1 - q := by
      have : (unmatchedPos P r).1 < b_q.1 := hr2
      dsimp [b_q] at this; omega
    have hno_other : ∀ p : Fin v.length, a_q < p → p < b_q → p = unmatchedPos P r := by
      intro p hp1 hp2
      by_cases hfix : P.perm p = p
      · obtain ⟨r', hr'⟩ :=
          exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
        have hr'_mem : r' ∈ ({r} : Finset _) :=
          hinner_I ▸ mem_leafInterval.mpr ⟨hr' ▸ hp1, hr' ▸ hp2⟩
        rw [Finset.mem_singleton] at hr'_mem
        rw [← hr', hr'_mem]
      · exfalso
        have hq_in := perm_mem_Ioo_of_arc hinner_arc hp1 hp2
        obtain ⟨e', he', hp_eq⟩ := exists_arc_of_matched hfix
        have he'_in : a_q < e'.1 ∧ e'.2 < b_q := by
          rcases hp_eq with rfl | rfl
          · exact ⟨hp1, (arc_perm_left he') ▸ hq_in.2⟩
          · exact ⟨(arc_perm_right he') ▸ hq_in.1, hp2⟩
        have hsub : leafInterval P e' ⊆ {r} :=
          hinner_I ▸ leafInterval_subset_of_nested P he'_in.1.le he'_in.2.le
        obtain ⟨r', hr'⟩ := leafInterval_nonempty hv P he'
        have hr'_eq : r' = r := Finset.mem_singleton.mp (hsub hr')
        have hI_eq : leafInterval P e' = {r} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hr'_eq ▸ hr'))
        have he'_lt := (hbd e' (mem_boundaryArcs.mpr ⟨he', hI_eq⟩)).2.1
        have : a_q.1 < e'.1.1 := he'_in.1
        dsimp [a_q] at this
        omega
    have hcs_eq : a₁.1 + q = (unmatchedPos P r).1 := by
      by_contra hne
      let p : Fin v.length := ⟨a₁.1 + q, by have := b₁.isLt; omega⟩
      have hp_eq := hno_other p (Fin.lt_def.mpr (by dsimp [a_q, p]; omega))
        (Fin.lt_def.mpr (by dsimp [b_q, p]; omega))
      have : p.1 = (unmatchedPos P r).1 := congrArg Fin.val hp_eq
      dsimp [p] at this; exact hne this
    have hce_eq : b₁.1 + 1 - q = (unmatchedPos P r).1 + 1 := by
      by_contra hne
      let p : Fin v.length := ⟨b₁.1 - q, by have := b₁.isLt; omega⟩
      have hp_eq := hno_other p (Fin.lt_def.mpr (by dsimp [a_q, p]; omega))
        (Fin.lt_def.mpr (by dsimp [b_q, p]; omega))
      have : p.1 = (unmatchedPos P r).1 := congrArg Fin.val hp_eq
      dsimp [p] at this; omega
    exact ⟨hcs.trans hcs_eq, hce.trans hce_eq⟩
  · have hE_eq : boundaryArcs P {r} = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    have hcard0 : (boundaryArcs P {r}).card = 0 := Finset.card_eq_zero.mpr hE_eq
    have hmin : ({r} : Finset _).min' (Finset.card_pos.mp (by simp)) = r := Finset.min'_singleton r
    simp only [coreStart_def, coreEnd_def, hcard0, Nat.add_zero, Nat.sub_zero,
      supportStart_def, supportEnd_def, dite_eq_right hE, Finset.card_singleton, ↓reduceDIte, hmin,
      and_self]

/-- The core of a singleton leaf `{r}` starts at `(unmatchedPos P r).1`. -/
theorem coreStart_singleton {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (r : Fin P.unmatchedCount) :
    coreStart P {r} = (unmatchedPos P r).1 :=
  (singleton_core_eq hv P r).1

/-- The core of a singleton leaf `{r}` ends at `(unmatchedPos P r).1 + 1`. -/
theorem coreEnd_singleton {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (r : Fin P.unmatchedCount) :
    coreEnd P {r} = (unmatchedPos P r).1 + 1 :=
  (singleton_core_eq hv P r).2

/-- The core word of a singleton leaf `{r}` is the single-letter word
`[v[(unmatchedPos P r).1]]`. -/
theorem coreWord_singleton {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (r : Fin P.unmatchedCount) :
    coreWord P {r} = [v[(unmatchedPos P r).1]] := by
  rw [coreWord_def, coreStart_singleton hv P r, coreEnd_singleton hv P r, Nat.add_sub_cancel_left]
  have hlt := (unmatchedPos P r).isLt
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero]

/-- Explicit odd-palindrome decomposition of the support word of a singleton leaf `{r}`. -/
theorem supportWord_singleton {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (r : Fin P.unmatchedCount) :
    supportWord P {r} =
      boundaryWord P {r} ++ [v[(unmatchedPos P r).1]] ++ (boundaryWord P {r}).reverse := by
  have hm : 0 < P.unmatchedCount := Nat.pos_of_ne_zero (Fin.pos r).ne'
  rw [supportWord_eq_boundary_core_reverse hv P hm {r}, coreWord_singleton hv P r]

/-- The support word of every singleton leaf `{r}` is an odd-length palindrome. -/
theorem supportWord_singleton_odd_palindrome {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (r : Fin P.unmatchedCount) :
    Odd (supportWord P {r}).length ∧ (supportWord P {r}).reverse = supportWord P {r} := by
  rw [supportWord_singleton hv P r]
  refine ⟨⟨(boundaryWord P {r}).length, by simp; omega⟩, ?_⟩
  simp [List.append_assoc]

/-! #### Maximal proper children and core partition -/

/-- The finset of maximal proper members of `laminarFamily P` strictly contained in `J`. -/
def maximalChildrenSet {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : Finset (Finset (Fin P.unmatchedCount)) :=
  (laminarFamily P).filter fun K ↦ K ⊂ J ∧ ∀ K' ∈ laminarFamily P, K ⊂ K' → ¬ (K' ⊂ J)

/-- Definitional unfolding of `maximalChildrenSet`. -/
theorem maximalChildrenSet_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    maximalChildrenSet P J =
      (laminarFamily P).filter fun K ↦ K ⊂ J ∧ ∀ K' ∈ laminarFamily P, K ⊂ K' → ¬ (K' ⊂ J) := by
  rfl

@[simp]
theorem mem_maximalChildrenSet {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {J K : Finset (Fin P.unmatchedCount)} :
    K ∈ maximalChildrenSet P J ↔
      K ∈ laminarFamily P ∧ K ⊂ J ∧ ∀ K' ∈ laminarFamily P, K ⊂ K' → ¬ (K' ⊂ J) := by
  simp [maximalChildrenSet]

private lemma maximalChildrenSet_disjoint {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {J K₁ K₂ : Finset (Fin P.unmatchedCount)}
    (h₁ : K₁ ∈ maximalChildrenSet P J) (h₂ : K₂ ∈ maximalChildrenSet P J) (hne : K₁ ≠ K₂) :
    Disjoint K₁ K₂ := by
  rcases mem_maximalChildrenSet.mp h₁ with ⟨hL₁, hsub₁, hmax₁⟩
  rcases mem_maximalChildrenSet.mp h₂ with ⟨hL₂, hsub₂, hmax₂⟩
  rcases laminarFamily_laminar P hL₁ hL₂ with hdisj | hle | hle
  · exact hdisj
  · exact False.elim (hmax₁ K₂ hL₂ (ssubset_iff_subset_ne.mpr ⟨hle, hne⟩) hsub₂)
  · exact False.elim (hmax₂ K₁ hL₁ (ssubset_iff_subset_ne.mpr ⟨hle, hne.symm⟩) hsub₁)

private lemma exists_maximalChild_of_ssubset {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {J K₀ : Finset (Fin P.unmatchedCount)} (hK₀L : K₀ ∈ laminarFamily P) (hK₀sub : K₀ ⊂ J) :
    ∃ K ∈ maximalChildrenSet P J, K₀ ⊆ K := by
  let C := (laminarFamily P).filter fun K ↦ K₀ ⊆ K ∧ K ⊂ J
  have hCne : C.Nonempty := ⟨K₀, Finset.mem_filter.mpr ⟨hK₀L, subset_rfl, hK₀sub⟩⟩
  obtain ⟨K, hKC, hKmax⟩ := Finset.exists_max_image C Finset.card hCne
  rcases Finset.mem_filter.mp hKC with ⟨hKL, hK₀K, hKJ⟩
  refine ⟨K, mem_maximalChildrenSet.mpr ⟨hKL, hKJ, fun K' hK'L hKK' hK'J ↦ ?_⟩, hK₀K⟩
  have hK'C : K' ∈ C := Finset.mem_filter.mpr ⟨hK'L, hK₀K.trans hKK'.subset, hK'J⟩
  have hle := hKmax K' hK'C
  exact not_lt_of_ge hle (Finset.card_lt_card hKK')

/-- Left-to-right ordered list of maximal proper members of `laminarFamily P` contained in `J`,
ordered by their minimum leaf index. -/
noncomputable def maximalChildren {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : List (Finset (Fin P.unmatchedCount)) :=
  (List.finRange P.unmatchedCount).filterMap fun r ↦
    if h : ∃ K ∈ maximalChildrenSet P J, r ∈ K ∧ ∀ x ∈ K, r ≤ x then
      some h.choose
    else
      none

/-- Definitional unfolding of `maximalChildren`. -/
theorem maximalChildren_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    maximalChildren P J =
      (List.finRange P.unmatchedCount).filterMap fun r ↦
        if h : ∃ K ∈ maximalChildrenSet P J, r ∈ K ∧ ∀ x ∈ K, r ≤ x then
          some h.choose
        else
          none := by rfl

private lemma mem_maximalChildren_ssubset {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {J K : Finset (Fin P.unmatchedCount)} (hK : K ∈ maximalChildren P J) : K ⊂ J := by
  rw [maximalChildren_def, List.mem_filterMap] at hK
  obtain ⟨r, _, hr⟩ := hK
  split_ifs at hr with h
  have hEq : h.choose = K := Option.some.inj hr
  exact hEq ▸ (mem_maximalChildrenSet.mp h.choose_spec.1).2.1

/-- Membership in the ordered list `maximalChildren P J` coincides with membership in
`maximalChildrenSet P J`. -/
theorem mem_maximalChildren_iff {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J K : Finset (Fin P.unmatchedCount)} :
    K ∈ maximalChildren P J ↔ K ∈ maximalChildrenSet P J := by
  rw [maximalChildren_def, List.mem_filterMap]
  constructor
  · rintro ⟨r, _, hr⟩
    split_ifs at hr with h
    exact Option.some.inj hr ▸ h.choose_spec.1
  · intro hK
    have hKne := laminarFamily_nonempty hv P hm (mem_maximalChildrenSet.mp hK).1
    let r := K.min' hKne
    refine ⟨r, List.mem_finRange r, ?_⟩
    have hex : ∃ K' ∈ maximalChildrenSet P J, r ∈ K' ∧ ∀ x ∈ K', r ≤ x :=
      ⟨K, hK, Finset.min'_mem K hKne, fun x hx ↦ Finset.min'_le K x hx⟩
    rw [dite_eq_left hex]
    congr 1
    by_contra hne
    have hdisj := maximalChildrenSet_disjoint P hex.choose_spec.1 hK hne
    exact Finset.disjoint_left.mp hdisj hex.choose_spec.2.1 (Finset.min'_mem K hKne)

private lemma maximalChildren_pairwise_lt {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    (J : Finset (Fin P.unmatchedCount)) :
    (maximalChildren P J).Pairwise fun K₁ K₂ ↦ ∀ r₁ ∈ K₁, ∀ r₂ ∈ K₂, r₁ < r₂ := by
  rw [maximalChildren_def]
  have hfin : (List.finRange P.unmatchedCount).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [Fin.lt_def, hij]
  refine List.Pairwise.filterMap _ (fun {r₁ r₂} hlt {K₁} h₁ {K₂} h₂ ↦ ?_) hfin
  split_ifs at h₁ with hex₁
  split_ifs at h₂ with hex₂
  have hEq₁ := Option.some.inj h₁
  have hEq₂ := Option.some.inj h₂
  subst hEq₁; subst hEq₂
  rcases hex₁.choose_spec with ⟨hK₁, hr₁_mem, hr₁_min⟩
  rcases hex₂.choose_spec with ⟨hK₂, hr₂_mem, hr₂_min⟩
  have hne : hex₁.choose ≠ hex₂.choose := by
    intro hEq
    have hle := hr₂_min r₁ (hEq ▸ hr₁_mem)
    exact not_lt_of_ge hle hlt
  have hdisj := maximalChildrenSet_disjoint P hK₁ hK₂ hne
  obtain ⟨a₁, b₁, _, hI₁⟩ := laminarFamily_eq_Icc hv P hm (mem_maximalChildrenSet.mp hK₁).1
  intro x hx y hy
  by_contra hnot
  have hyx : y ≤ x := not_lt.mp hnot
  have ha₁_le : a₁ ≤ r₁ := (Finset.mem_Icc.mp (hI₁ ▸ hr₁_mem)).1
  have hx_le : x ≤ b₁ := (Finset.mem_Icc.mp (hI₁ ▸ hx)).2
  have hr₂_le : r₂ ≤ y := hr₂_min y hy
  have hr₂_in : r₂ ∈ hex₁.choose :=
    hI₁ ▸ Finset.mem_Icc.mpr ⟨ha₁_le.trans hlt.le, hr₂_le.trans (hyx.trans hx_le)⟩
  exact Finset.disjoint_left.mp hdisj hr₂_in hr₂_mem

private lemma maximalChildren_nodup {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    (J : Finset (Fin P.unmatchedCount)) : (maximalChildren P J).Nodup := by
  refine List.Pairwise.imp_of_mem (fun {K₁ K₂} hK₁ _ hlt hEq ↦ ?_)
    (maximalChildren_pairwise_lt hv P hm J)
  subst hEq
  have hne := laminarFamily_nonempty hv P hm
    (mem_maximalChildrenSet.mp ((mem_maximalChildren_iff hv P hm).mp hK₁)).1
  obtain ⟨r, hr⟩ := hne
  exact lt_irrefl r (hlt r hr r hr)

/-- The cardinalities of the maximal proper children of a nonsingleton `J ∈ laminarFamily P`
sum to `J.card`. -/
theorem sum_card_maximalChildren {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJcard : 1 < J.card) :
    ((maximalChildren P J).map Finset.card).sum = J.card := by
  have hnodup := maximalChildren_nodup hv P hm J
  have hpw := maximalChildren_pairwise_lt hv P hm J
  have hdisj :
      ((maximalChildren P J).toFinset : Set (Finset (Fin P.unmatchedCount))).PairwiseDisjoint
        id := by
    intro K₁ hK₁ K₂ hK₂ hne
    exact maximalChildrenSet_disjoint P
      ((mem_maximalChildren_iff hv P hm).mp (List.mem_toFinset.mp hK₁))
      ((mem_maximalChildren_iff hv P hm).mp (List.mem_toFinset.mp hK₂)) hne
  have hunion : (maximalChildren P J).toFinset.biUnion id = J := by
    ext r
    simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq]
    constructor
    · rintro ⟨K, hK, hrK⟩
      exact (mem_maximalChildren_ssubset hK).subset hrK
    · intro hrJ
      have hssub : ({r} : Finset _) ⊂ J := by
        refine ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hrJ, fun hEq ↦ ?_⟩
        rw [← hEq, Finset.card_singleton] at hJcard
        exact lt_irrefl 1 hJcard
      obtain ⟨K, hK, hrK⟩ :=
        exists_maximalChild_of_ssubset P (singleton_mem_laminarFamily P r) hssub
      exact ⟨K, (mem_maximalChildren_iff hv P hm).mpr hK, Finset.singleton_subset_iff.mp hrK⟩
  rw [show J.card = ((maximalChildren P J).toFinset.biUnion id).card from
    congrArg Finset.card hunion.symm, Finset.card_biUnion hdisj, List.sum_toFinset _ hnodup]
  simp

/-- Every nonsingleton member `J ∈ laminarFamily P` has at least two maximal proper children. -/
theorem two_le_length_maximalChildren {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJcard : 1 < J.card) :
    2 ≤ (maximalChildren P J).length := by
  have hsum := sum_card_maximalChildren hv P hm hJcard
  rcases hmc : maximalChildren P J with _ | ⟨K, _ | ⟨K', rest⟩⟩
  · rw [hmc] at hsum; simp at hsum; omega
  · rw [hmc] at hsum; simp at hsum
    have hK_mem : K ∈ maximalChildren P J := hmc ▸ List.mem_cons_self
    have hlt := Finset.card_lt_card (mem_maximalChildren_ssubset hK_mem)
    omega
  · simp

private lemma mem_laminarFamily_iff_unmatchedPos_in_support {B : Type*} {v : List B}
    (P : NoncrossingMatching v) {K : Finset (Fin P.unmatchedCount)} (hK : K ∈ laminarFamily P)
    (r : Fin P.unmatchedCount) :
    r ∈ K ↔ supportStart P K ≤ (unmatchedPos P r).1 ∧ (unmatchedPos P r).1 < supportEnd P K := by
  by_cases hE : (boundaryArcs P K).Nonempty
  · rw [supportStart_def, supportEnd_def, dite_eq_left hE, dite_eq_left hE]
    set a₁ := outerLeft P K hE
    set b₁ := P.perm a₁
    have ha₁b₁ := outerArc_mem P K hE
    rcases mem_boundaryArcs.mp ha₁b₁ with ⟨harc, hI⟩
    have hne := unmatchedPos_ne_arc_endpoints P harc r
    rw [← hI, mem_leafInterval]
    have hne1 : (unmatchedPos P r).1 ≠ a₁.1 := fun h ↦ hne.1 (Fin.ext h)
    have hne2 : (unmatchedPos P r).1 ≠ b₁.1 := fun h ↦ hne.2 (Fin.ext h)
    change (a₁.1 < (unmatchedPos P r).1 ∧ (unmatchedPos P r).1 < b₁.1) ↔ _
    omega
  · rw [supportStart_def, supportEnd_def, dite_eq_right hE, dite_eq_right hE]
    by_cases h1 : K.card = 1
    · rw [dite_eq_left h1, dite_eq_left h1]
      set r₀ := K.min' (Finset.card_pos.mp (by omega))
      have hKeq : K = {r₀} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hr₀ : r₀ = x := Finset.mem_singleton.mp (hx ▸ Finset.min'_mem K _)
        exact hr₀ ▸ hx
      rw [hKeq, Finset.mem_singleton]
      constructor
      · rintro rfl; omega
      · intro ⟨hlo, hhi⟩
        exact (unmatchedPos P).injective (Fin.ext (by omega))
    · rw [dite_eq_right h1, dite_eq_right h1]
      have hKuniv : K = Finset.univ := by
        rcases mem_laminarFamily.mp hK with ⟨e, he, rfl⟩ | ⟨r₀, rfl⟩ | hU
        · exact False.elim (hE ⟨e, mem_boundaryArcs.mpr ⟨he, rfl⟩⟩)
        · exact False.elim (h1 (Finset.card_singleton r₀))
        · exact hU
      rw [hKuniv]
      simp [(unmatchedPos P r).isLt]

private lemma supportEnd_le_supportStart_of_lt {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {K₁ K₂ : Finset (Fin P.unmatchedCount)}
    (hK₁ : K₁ ∈ laminarFamily P) (hK₂ : K₂ ∈ laminarFamily P)
    (hlt : ∀ r₁ ∈ K₁, ∀ r₂ ∈ K₂, r₁ < r₂) :
    supportEnd P K₁ ≤ supportStart P K₂ := by
  obtain ⟨r₁, hr₁⟩ := laminarFamily_nonempty hv P hm hK₁
  obtain ⟨r₂, hr₂⟩ := laminarFamily_nonempty hv P hm hK₂
  have hr₁₂ : r₁ < r₂ := hlt r₁ hr₁ r₂ hr₂
  have hdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ lt_irrefl r (hlt r h1 r h2)
  have hK₁_ne_univ : K₁ ≠ Finset.univ := fun h ↦
    Finset.disjoint_left.mp hdisj (h ▸ Finset.mem_univ r₂) hr₂
  have hK₂_ne_univ : K₂ ≠ Finset.univ := fun h ↦
    Finset.disjoint_left.mp hdisj hr₁ (h ▸ Finset.mem_univ r₁)
  have hK_case : ∀ {K : Finset (Fin P.unmatchedCount)}, K ∈ laminarFamily P → K ≠ Finset.univ →
      (boundaryArcs P K).Nonempty ∨ K.card = 1 := fun hKL hneU ↦ by
    rcases mem_laminarFamily.mp hKL with ⟨e, he, rfl⟩ | ⟨r, rfl⟩ | hU
    · exact Or.inl ⟨e, mem_boundaryArcs.mpr ⟨he, rfl⟩⟩
    · exact Or.inr (Finset.card_singleton r)
    · exact False.elim (hneU hU)
  by_cases hE₁ : (boundaryArcs P K₁).Nonempty <;> by_cases hE₂ : (boundaryArcs P K₂).Nonempty
  · rw [supportEnd_def, supportStart_def, dite_eq_left hE₁, dite_eq_left hE₂]
    set a₁ := outerLeft P K₁ hE₁; set b₁ := P.perm a₁
    set a₂ := outerLeft P K₂ hE₂; set b₂ := P.perm a₂
    rcases mem_boundaryArcs.mp (outerArc_mem P K₁ hE₁) with ⟨harc₁, hI₁⟩
    rcases mem_boundaryArcs.mp (outerArc_mem P K₂ hE₂) with ⟨harc₂, hI₂⟩
    have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ by
      have hKeq : K₁ = K₂ := by rw [← hI₁, h, hI₂]
      exact Finset.disjoint_left.mp hdisj hr₁ (hKeq ▸ hr₁)
    rcases arc_trichotomy harc₁ harc₂ hne with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have hu₁ := (mem_leafInterval.mp (hI₁.symm ▸ hr₁)).1
      have hu₂ := (mem_leafInterval.mp (hI₂.symm ▸ hr₂)).2
      exact lt_asymm ((unmatchedPos P).lt_iff_lt.mpr hr₁₂) (hu₂.trans (h.trans hu₁))
    · exfalso
      have hsub : K₂ ⊆ K₁ := by
        rw [← hI₁, ← hI₂]; exact leafInterval_subset_of_nested P h1.le h2.le
      exact Finset.disjoint_left.mp hdisj (hsub hr₂) hr₂
    · exfalso
      have hsub : K₁ ⊆ K₂ := by
        rw [← hI₁, ← hI₂]; exact leafInterval_subset_of_nested P h1.le h2.le
      exact Finset.disjoint_left.mp hdisj hr₁ (hsub hr₁)
  · have h2card : K₂.card = 1 := (hK_case hK₂ hK₂_ne_univ).resolve_left hE₂
    rw [supportEnd_def, supportStart_def, dite_eq_left hE₁, dite_eq_right hE₂,
      dite_eq_left h2card]
    set a₁ := outerLeft P K₁ hE₁; set b₁ := P.perm a₁
    set s₂ := K₂.min' (Finset.card_pos.mp (by omega))
    have hs₂_mem : s₂ ∈ K₂ := Finset.min'_mem K₂ _
    rcases mem_boundaryArcs.mp (outerArc_mem P K₁ hE₁) with ⟨harc₁, hI₁⟩
    have hs₂_not : s₂ ∉ leafInterval P (a₁, b₁) := by
      rw [hI₁]; exact Finset.disjoint_right.mp hdisj hs₂_mem
    have hne := unmatchedPos_ne_arc_endpoints P harc₁ s₂
    rw [mem_leafInterval, not_and_or, not_lt, not_lt] at hs₂_not
    rcases hs₂_not with hle | hle
    · exfalso
      have hu₁ := (mem_leafInterval.mp (hI₁.symm ▸ hr₁)).1
      have hlt_u : unmatchedPos P r₁ < unmatchedPos P s₂ :=
        (unmatchedPos P).lt_iff_lt.mpr (hlt r₁ hr₁ s₂ hs₂_mem)
      exact lt_asymm hlt_u (lt_of_le_of_lt hle hu₁)
    · have hlt_b : b₁ < unmatchedPos P s₂ := lt_of_le_of_ne hle hne.2.symm
      exact hlt_b
  · have h1card : K₁.card = 1 := (hK_case hK₁ hK₁_ne_univ).resolve_left hE₁
    rw [supportEnd_def, supportStart_def, dite_eq_right hE₁, dite_eq_left h1card,
      dite_eq_left hE₂]
    set a₂ := outerLeft P K₂ hE₂; set b₂ := P.perm a₂
    set s₁ := K₁.min' (Finset.card_pos.mp (by omega))
    have hs₁_mem : s₁ ∈ K₁ := Finset.min'_mem K₁ _
    rcases mem_boundaryArcs.mp (outerArc_mem P K₂ hE₂) with ⟨harc₂, hI₂⟩
    have hs₁_not : s₁ ∉ leafInterval P (a₂, b₂) := by
      rw [hI₂]; exact Finset.disjoint_left.mp hdisj hs₁_mem
    have hne := unmatchedPos_ne_arc_endpoints P harc₂ s₁
    rw [mem_leafInterval, not_and_or, not_lt, not_lt] at hs₁_not
    rcases hs₁_not with hle | hle
    · have hlt_a : unmatchedPos P s₁ < a₂ := lt_of_le_of_ne hle hne.1
      exact hlt_a
    · exfalso
      have hu₂ := (mem_leafInterval.mp (hI₂.symm ▸ hr₂)).2
      have hlt_u : unmatchedPos P s₁ < unmatchedPos P r₂ :=
        (unmatchedPos P).lt_iff_lt.mpr (hlt s₁ hs₁_mem r₂ hr₂)
      exact lt_asymm hlt_u (lt_of_lt_of_le hu₂ hle)
  · have h1card : K₁.card = 1 := (hK_case hK₁ hK₁_ne_univ).resolve_left hE₁
    have h2card : K₂.card = 1 := (hK_case hK₂ hK₂_ne_univ).resolve_left hE₂
    rw [supportEnd_def, supportStart_def, dite_eq_right hE₁, dite_eq_left h1card,
      dite_eq_right hE₂, dite_eq_left h2card]
    set s₁ := K₁.min' (Finset.card_pos.mp (by omega))
    set s₂ := K₂.min' (Finset.card_pos.mp (by omega))
    have hs₁₂ : s₁ < s₂ := hlt s₁ (Finset.min'_mem K₁ _) s₂ (Finset.min'_mem K₂ _)
    exact (unmatchedPos P).lt_iff_lt.mpr hs₁₂

private lemma child_support_subset_core {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J K : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) (hJcard : 1 < J.card)
    (hK : K ∈ maximalChildrenSet P J) :
    coreStart P J ≤ supportStart P K ∧ supportEnd P K ≤ coreEnd P J := by
  rcases mem_maximalChildrenSet.mp hK with ⟨hKL, hKJ, _⟩
  by_cases hEJ : (boundaryArcs P J).Nonempty
  · obtain ⟨hgap, hchain, -⟩ := boundaryChain_structure hv P hEJ
    set a₁ := outerLeft P J hEJ
    set b₁ := P.perm a₁
    set q := (boundaryArcs P J).card
    have hq_pos : 0 < q := Finset.card_pos.mpr hEJ
    obtain ⟨ha_lt, hb_lt, hinner⟩ := hchain (q - 1) (by omega)
    let a_q : Fin v.length := ⟨a₁.1 + (q - 1), ha_lt⟩
    let b_q : Fin v.length := ⟨b₁.1 - (q - 1), hb_lt⟩
    rcases mem_boundaryArcs.mp hinner with ⟨hinner_arc, hinner_I⟩
    have hcs : coreStart P J = a_q.1 + 1 := by
      rw [coreStart_def, supportStart_def, dite_eq_left hEJ]
      change a₁.1 + q = a_q.1 + 1
      dsimp [a_q]; omega
    have hce : coreEnd P J = b_q.1 := by
      rw [coreEnd_def, supportEnd_def, dite_eq_left hEJ]
      change b₁.1 + 1 - q = b_q.1
      dsimp [b_q]; omega
    rw [hcs, hce]
    by_cases hEK : (boundaryArcs P K).Nonempty
    · rw [supportStart_def, supportEnd_def, dite_eq_left hEK, dite_eq_left hEK]
      set aK := outerLeft P K hEK; set bK := P.perm aK
      rcases mem_boundaryArcs.mp (outerArc_mem P K hEK) with ⟨hKarc, hKI⟩
      have hne : (a_q, b_q) ≠ (aK, bK) := fun h ↦
        hKJ.ne (by rw [← hKI, ← h, hinner_I])
      obtain ⟨r, hrK⟩ := laminarFamily_nonempty hv P hm hKL
      rcases arc_trichotomy hinner_arc hKarc hne with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        exact Finset.disjoint_left.mp (leafInterval_disjoint_of_lt P h.le)
          (hinner_I.symm ▸ hKJ.subset hrK) (hKI.symm ▸ hrK)
      · exfalso
        exact Finset.disjoint_left.mp (leafInterval_disjoint_of_lt P h.le)
          (hKI.symm ▸ hrK) (hinner_I.symm ▸ hKJ.subset hrK)
      · exact ⟨h1, h2⟩
      · exfalso
        have hsub : J ⊆ K := by
          rw [← hinner_I, ← hKI]; exact leafInterval_subset_of_nested P h1.le h2.le
        exact hKJ.not_subset hsub
    · have hK_ne_univ : K ≠ Finset.univ := fun h ↦ hKJ.not_subset (h ▸ Finset.subset_univ J)
      have hKcard1 : K.card = 1 := by
        rcases mem_laminarFamily.mp hKL with ⟨e, he, rfl⟩ | ⟨r, rfl⟩ | hU
        · exact False.elim (hEK ⟨e, mem_boundaryArcs.mpr ⟨he, rfl⟩⟩)
        · exact Finset.card_singleton r
        · exact False.elim (hK_ne_univ hU)
      rw [supportStart_def, supportEnd_def, dite_eq_right hEK, dite_eq_left hKcard1,
        dite_eq_right hEK, dite_eq_left hKcard1]
      set r := K.min' (Finset.card_pos.mp (by omega))
      have hrJ : r ∈ leafInterval P (a_q, b_q) :=
        hinner_I.symm ▸ hKJ.subset (Finset.min'_mem K _)
      rcases mem_leafInterval.mp hrJ with ⟨h1, h2⟩
      exact ⟨h1, h2⟩
  · have hJ_univ : J = Finset.univ := by
      rcases mem_laminarFamily.mp hJ with ⟨e, he, rfl⟩ | ⟨r, rfl⟩ | hU
      · exact False.elim (hEJ ⟨e, mem_boundaryArcs.mpr ⟨he, rfl⟩⟩)
      · rw [Finset.card_singleton] at hJcard; exact False.elim (lt_irrefl 1 hJcard)
      · exact hU
    have hcard0 : (boundaryArcs P J).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEJ)
    have hsJ : supportStart P J = 0 := by
      rw [supportStart_def, dite_eq_right hEJ, dite_eq_right (by omega : J.card ≠ 1)]
    have heJ : supportEnd P J = v.length := by
      rw [supportEnd_def, dite_eq_right hEJ, dite_eq_right (by omega : J.card ≠ 1)]
    rw [coreStart_def, coreEnd_def, hcard0, Nat.add_zero, Nat.sub_zero, hsJ, heJ]
    exact ⟨Nat.zero_le _, (core_bounds hv P hm (J := K)).2.2.2⟩

private lemma core_covered_by_maximalChildren {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) (hJcard : 1 < J.card)
    {p : ℕ} (hp1 : coreStart P J ≤ p) (hp2 : p < coreEnd P J) :
    ∃ K ∈ maximalChildren P J, supportStart P K ≤ p ∧ p < supportEnd P K := by
  have hp_lt : p < v.length := lt_of_lt_of_le hp2
    ((core_bounds hv P hm (J := J)).2.2.1.trans (core_bounds hv P hm (J := J)).2.2.2)
  let pf : Fin v.length := ⟨p, hp_lt⟩
  by_cases hfix : P.perm pf = pf
  · obtain ⟨r, hr⟩ := exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
    have hrJ : r ∈ J := by
      rw [mem_laminarFamily_iff_unmatchedPos_in_support P hJ r, hr]
      have hb := core_bounds hv P hm (J := J)
      dsimp [pf]; omega
    have hssub : ({r} : Finset _) ⊂ J := by
      refine ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hrJ, fun hEq ↦ ?_⟩
      rw [← hEq, Finset.card_singleton] at hJcard; exact lt_irrefl 1 hJcard
    obtain ⟨K, hK, hrK⟩ := exists_maximalChild_of_ssubset P (singleton_mem_laminarFamily P r) hssub
    refine ⟨K, (mem_maximalChildren_iff hv P hm).mpr hK, ?_⟩
    have hmem := (mem_laminarFamily_iff_unmatchedPos_in_support P
      (mem_maximalChildrenSet.mp hK).1 r).mp (Finset.singleton_subset_iff.mp hrK)
    rw [hr] at hmem
    exact hmem
  · obtain ⟨e, he, hp_eq⟩ := exists_arc_of_matched hfix
    have hIe_sub : leafInterval P e ⊆ J := by
      by_cases hEJ : (boundaryArcs P J).Nonempty
      · obtain ⟨hgap, hchain, -⟩ := boundaryChain_structure hv P hEJ
        set a₁ := outerLeft P J hEJ; set b₁ := P.perm a₁; set q := (boundaryArcs P J).card
        have hq_pos : 0 < q := Finset.card_pos.mpr hEJ
        obtain ⟨ha_lt, hb_lt, hinner_bd⟩ := hchain (q - 1) (by omega)
        let a_q : Fin v.length := ⟨a₁.1 + (q - 1), ha_lt⟩
        let b_q : Fin v.length := ⟨b₁.1 - (q - 1), hb_lt⟩
        rcases mem_boundaryArcs.mp hinner_bd with ⟨hinner_arc, hinner_I⟩
        have hcs : coreStart P J = a_q.1 + 1 := by
          rw [coreStart_def, supportStart_def, dite_eq_left hEJ]
          change a₁.1 + q = a_q.1 + 1
          dsimp [a_q]; omega
        have hce : coreEnd P J = b_q.1 := by
          rw [coreEnd_def, supportEnd_def, dite_eq_left hEJ]
          change b₁.1 + 1 - q = b_q.1
          dsimp [b_q]; omega
        have hpf1 : a_q < pf := Fin.lt_def.mpr (by dsimp [pf]; omega)
        have hpf2 : pf < b_q := Fin.lt_def.mpr (by dsimp [pf]; omega)
        have hq_in := perm_mem_Ioo_of_arc hinner_arc hpf1 hpf2
        have he_in : a_q < e.1 ∧ e.2 < b_q := by
          rcases hp_eq with h1 | h2
          · exact ⟨h1.symm ▸ hpf1, (arc_perm_left he) ▸ h1.symm ▸ hq_in.2⟩
          · exact ⟨(arc_perm_right he) ▸ h2.symm ▸ hq_in.1, h2.symm ▸ hpf2⟩
        rw [← hinner_I]
        exact leafInterval_subset_of_nested P he_in.1.le he_in.2.le
      · rcases mem_laminarFamily.mp hJ with ⟨e', he', rfl⟩ | ⟨r, rfl⟩ | rfl
        · exact False.elim (hEJ ⟨e', mem_boundaryArcs.mpr ⟨he', rfl⟩⟩)
        · rw [Finset.card_singleton] at hJcard; exact False.elim (lt_irrefl 1 hJcard)
        · exact Finset.subset_univ _
    have hIe_ne : leafInterval P e ≠ J := by
      intro hEq
      have he_bd : e ∈ boundaryArcs P J := mem_boundaryArcs.mpr ⟨he, hEq⟩
      have hEJ : (boundaryArcs P J).Nonempty := ⟨e, he_bd⟩
      obtain ⟨-, -, hbd⟩ := boundaryChain_structure hv P hEJ
      have he_bounds := hbd e he_bd
      have hcs : coreStart P J = (outerLeft P J hEJ).1 + (boundaryArcs P J).card := by
        rw [coreStart_def, supportStart_def, dite_eq_left hEJ]
      have hce : coreEnd P J = (P.perm (outerLeft P J hEJ)).1 + 1 - (boundaryArcs P J).card := by
        rw [coreEnd_def, supportEnd_def, dite_eq_left hEJ]
      rcases hp_eq with h1 | h2
      · have : e.1.1 = p := congrArg Fin.val h1
        omega
      · have : e.2.1 = p := congrArg Fin.val h2
        omega
    obtain ⟨K, hK, heK⟩ := exists_maximalChild_of_ssubset P (leafInterval_mem_laminarFamily P he)
      (ssubset_iff_subset_ne.mpr ⟨hIe_sub, hIe_ne⟩)
    have hEK : (boundaryArcs P K).Nonempty := by
      by_cases hEq : leafInterval P e = K
      · exact ⟨e, mem_boundaryArcs.mpr ⟨he, hEq⟩⟩
      · have hKcard : 1 < K.card := by
          have hss : leafInterval P e ⊂ K := ssubset_iff_subset_ne.mpr ⟨heK, hEq⟩
          have hpos := Finset.card_pos.mpr (leafInterval_nonempty hv P he)
          have hlt := Finset.card_lt_card hss
          omega
        rcases mem_laminarFamily.mp (mem_maximalChildrenSet.mp hK).1 with
            ⟨e', he', rfl⟩ | ⟨r, rfl⟩ | hU
        · exact ⟨e', mem_boundaryArcs.mpr ⟨he', rfl⟩⟩
        · rw [Finset.card_singleton] at hKcard; exact False.elim (lt_irrefl 1 hKcard)
        · exact False.elim
            ((mem_maximalChildrenSet.mp hK).2.1.not_subset (hU ▸ Finset.subset_univ J))
    refine ⟨K, (mem_maximalChildren_iff hv P hm).mpr hK, ?_⟩
    rw [supportStart_def, supportEnd_def, dite_eq_left hEK, dite_eq_left hEK]
    set aK := outerLeft P K hEK; set bK := P.perm aK
    rcases mem_boundaryArcs.mp (outerArc_mem P K hEK) with ⟨hKarc, hKI⟩
    have he_in_K : aK.1 ≤ e.1.1 ∧ e.2.1 ≤ bK.1 := by
      by_cases hEq : leafInterval P e = K
      · have hb := (boundaryChain_structure hv P hEK).2.2 e (mem_boundaryArcs.mpr ⟨he, hEq⟩)
        exact ⟨hb.1, hb.2.2.2⟩
      · have hne : (aK, bK) ≠ e := fun h ↦ hEq (by rw [← h, hKI])
        obtain ⟨r, hr⟩ := leafInterval_nonempty hv P he
        rcases arc_trichotomy hKarc he hne with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso
          exact Finset.disjoint_left.mp (leafInterval_disjoint_of_lt P h.le)
            (hKI.symm ▸ heK hr) hr
        · exfalso
          exact Finset.disjoint_left.mp (leafInterval_disjoint_of_lt P h.le)
            hr (hKI.symm ▸ heK hr)
        · exact ⟨h1.le, h2.le⟩
        · exfalso
          have hsub : K ⊆ leafInterval P e := by
            rw [← hKI]; exact leafInterval_subset_of_nested P h1.le h2.le
          exact hEq (Finset.Subset.antisymm heK hsub)
    have hlt_e : e.1.1 < e.2.1 := arc_lt he
    rcases hp_eq with h1 | h2
    · have : e.1.1 = p := congrArg Fin.val h1; omega
    · have : e.2.1 = p := congrArg Fin.val h2; omega

private lemma interval_partition_consecutive {B : Type*} (v : List B) :
    ∀ (I : List (ℕ × ℕ)) (A B' : ℕ),
      A < B' → B' ≤ v.length →
      (∀ x ∈ I, x.1 < x.2) →
      I.Pairwise (fun x y ↦ x.2 ≤ y.1) →
      (∀ x ∈ I, A ≤ x.1 ∧ x.2 ≤ B') →
      (∀ p, A ≤ p → p < B' → ∃ x ∈ I, x.1 ≤ p ∧ p < x.2) →
      (I ≠ [] ∧
        (∀ hne : I ≠ [], (I.head hne).1 = A ∧ (I.getLast hne).2 = B') ∧
        (∀ i (hi : i + 1 < I.length), (I[i]'(by omega)).2 = (I[i + 1]'hi).1) ∧
        (v.drop A).take (B' - A) =
          (I.map fun x ↦ (v.drop x.1).take (x.2 - x.1)).flatten)
  | [], A, B', hAB, _, _, _, _, hcov => by
    obtain ⟨x, hx, -⟩ := hcov A (le_refl A) hAB
    simp at hx
  | [x], A, B', hAB, _, hne, _, hin, hcov => by
    have hx_in := hin x List.mem_cons_self
    have hx_A : x.1 ≤ A := by
      obtain ⟨y, hy, hy1, _⟩ := hcov A (le_refl A) hAB
      rw [List.mem_singleton] at hy; exact hy ▸ hy1
    have hx_B : B' - 1 < x.2 := by
      obtain ⟨y, hy, _, hy2⟩ := hcov (B' - 1) (by omega) (by omega)
      rw [List.mem_singleton] at hy; exact hy ▸ hy2
    have h1 : x.1 = A := by omega
    have h2 : x.2 = B' := by omega
    refine ⟨List.cons_ne_nil _ _, fun _ ↦ ⟨h1, h2⟩, fun i hi ↦ by simp at hi, ?_⟩
    simp [h1, h2]
  | x :: y :: rest, A, B', hAB, hBv, hne, hpw, hin, hcov => by
    have hx_lt := hne x List.mem_cons_self
    have hx_in := hin x List.mem_cons_self
    have hpw_cons := List.pairwise_cons.mp hpw
    have hx_le_all : ∀ z ∈ y :: rest, x.2 ≤ z.1 := hpw_cons.1
    have hx_A : x.1 = A := by
      obtain ⟨z, hz, hz1, _⟩ := hcov A (le_refl A) hAB
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · have := hx_le_all z hz'; omega
    have hx2_lt_B : x.2 < B' := by
      have hy_lt := hne y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hy_in := hin y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hxy := hx_le_all y List.mem_cons_self
      omega
    have hrec := interval_partition_consecutive v (y :: rest) x.2 B' hx2_lt_B hBv
      (fun z hz ↦ hne z (List.mem_cons_of_mem _ hz)) hpw_cons.2
      (fun z hz ↦ ⟨hx_le_all z hz, (hin z (List.mem_cons_of_mem _ hz)).2⟩)
      (fun p hp1 hp2 ↦ by
        obtain ⟨z, hz, hz1, hz2⟩ := hcov p (by omega) hp2
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact ⟨z, hz', hz1, hz2⟩)
    rcases hrec with ⟨_, hhead_last, htouch, hflat⟩
    have hxy_eq : x.2 = y.1 := (hhead_last (List.cons_ne_nil _ _)).1.symm
    refine ⟨List.cons_ne_nil _ _, fun _ ↦ ⟨hx_A, (hhead_last (List.cons_ne_nil _ _)).2⟩, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hxy_eq
      | succ j => exact htouch j (by simpa using hi)
    · rw [List.map_cons, List.flatten_cons, ← hflat, hx_A]
      exact slice_append_slice v (by omega) hx2_lt_B.le hBv

/-- For a nonsingleton `J ∈ laminarFamily P`, the supports of the ordered maximal children
`maximalChildren P J` are nonempty, pairwise disjoint, consecutive intervals partitioning
`[coreStart P J, coreEnd P J)`. -/
theorem maximalChildren_support_partition {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) (hJcard : 1 < J.card) :
    let cs := maximalChildren P J
    (∀ K ∈ cs, supportStart P K < supportEnd P K) ∧
      (cs.Pairwise fun K₁ K₂ ↦ supportEnd P K₁ ≤ supportStart P K₂) ∧
      (∀ hne : cs ≠ [],
        supportStart P (cs.head hne) = coreStart P J ∧
          supportEnd P (cs.getLast hne) = coreEnd P J) ∧
      (∀ i (hi : i + 1 < cs.length),
        supportEnd P (cs[i]'(by omega)) = supportStart P (cs[i + 1]'hi)) := by
  intro cs
  let I : List (ℕ × ℕ) := cs.map fun K ↦ (supportStart P K, supportEnd P K)
  have hcb := core_bounds hv P hm (J := J)
  have hne_K : ∀ K ∈ cs, supportStart P K < supportEnd P K := fun K _ ↦ by
    have h := core_bounds hv P hm (J := K); omega
  have hpw_K : cs.Pairwise fun K₁ K₂ ↦ supportEnd P K₁ ≤ supportStart P K₂ := by
    refine List.Pairwise.imp_of_mem (fun {K₁ K₂} hK₁ hK₂ hlt ↦ ?_)
      (maximalChildren_pairwise_lt hv P hm J)
    exact supportEnd_le_supportStart_of_lt hv P hm
      (mem_maximalChildrenSet.mp ((mem_maximalChildren_iff hv P hm).mp hK₁)).1
      (mem_maximalChildrenSet.mp ((mem_maximalChildren_iff hv P hm).mp hK₂)).1 hlt
  have hrec := interval_partition_consecutive v I (coreStart P J) (coreEnd P J) hcb.2.1
    (hcb.2.2.1.trans hcb.2.2.2)
    (by intro x hx; obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx; exact hne_K K hK)
    (List.pairwise_map.mpr hpw_K)
    (by
      intro x hx
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx
      exact child_support_subset_core hv P hm hJ hJcard ((mem_maximalChildren_iff hv P hm).mp hK))
    (by
      intro p hp1 hp2
      obtain ⟨K, hK, h1, h2⟩ := core_covered_by_maximalChildren hv P hm hJ hJcard hp1 hp2
      exact ⟨(supportStart P K, supportEnd P K), List.mem_map.mpr ⟨K, hK, rfl⟩, h1, h2⟩)
  refine ⟨hne_K, hpw_K, fun hne ↦ ?_, fun i hi ↦ ?_⟩
  · have hIne : I ≠ [] := by simpa [I] using hne
    have hl := hrec.2.1 hIne
    rw [List.head_map, List.getLast_map] at hl
    exact hl
  · have ht := hrec.2.2.1 i (by simpa [I] using hi)
    simpa [I] using ht

/-- For a nonsingleton `J ∈ laminarFamily P`, the core word of `J` is literally the concatenation
of the support words of `maximalChildren P J`. -/
theorem coreWord_eq_flatten_maximalChildren {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) (hJcard : 1 < J.card) :
    coreWord P J = ((maximalChildren P J).map (supportWord P)).flatten := by
  let cs := maximalChildren P J
  let I : List (ℕ × ℕ) := cs.map fun K ↦ (supportStart P K, supportEnd P K)
  have hcb := core_bounds hv P hm (J := J)
  have hne_K : ∀ K ∈ cs, supportStart P K < supportEnd P K := fun K _ ↦ by
    have h := core_bounds hv P hm (J := K); omega
  have hpw_K : cs.Pairwise fun K₁ K₂ ↦ supportEnd P K₁ ≤ supportStart P K₂ := by
    refine List.Pairwise.imp_of_mem (fun {K₁ K₂} hK₁ hK₂ hlt ↦ ?_)
      (maximalChildren_pairwise_lt hv P hm J)
    exact supportEnd_le_supportStart_of_lt hv P hm
      (mem_maximalChildrenSet.mp ((mem_maximalChildren_iff hv P hm).mp hK₁)).1
      (mem_maximalChildrenSet.mp ((mem_maximalChildren_iff hv P hm).mp hK₂)).1 hlt
  have hrec := interval_partition_consecutive v I (coreStart P J) (coreEnd P J) hcb.2.1
    (hcb.2.2.1.trans hcb.2.2.2)
    (by intro x hx; obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx; exact hne_K K hK)
    (List.pairwise_map.mpr hpw_K)
    (by
      intro x hx
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx
      exact child_support_subset_core hv P hm hJ hJcard ((mem_maximalChildren_iff hv P hm).mp hK))
    (by
      intro p hp1 hp2
      obtain ⟨K, hK, h1, h2⟩ := core_covered_by_maximalChildren hv P hm hJ hJcard hp1 hp2
      exact ⟨(supportStart P K, supportEnd P K), List.mem_map.mpr ⟨K, hK, rfl⟩, h1, h2⟩)
  rw [coreWord_def, hrec.2.2.2, List.map_map]
  rfl

/-! ### 6. Literal multi-way and binary Coxeter contour decompositions -/

/-- Recursive multi-way contour tree attached to a laminar-family member `J`: singletons become
leaves carrying `supportWord P J`, and nonsingletons branch with boundary word `boundaryWord P J`
over `maximalChildren P J`. -/
noncomputable def matchingMultiContourAt {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : MultiContour B :=
  if J.card ≤ 1 then
    MultiContour.leaf (supportWord P J)
  else
    MultiContour.branch (boundaryWord P J)
      ((maximalChildren P J).attach.map fun ⟨K, _⟩ ↦ matchingMultiContourAt P K)
termination_by J.card
decreasing_by
  exact Finset.card_lt_card (mem_maximalChildren_ssubset ‹_›)

/-- Root multi-way contour tree carried by a noncrossing equal-label matching `P`. -/
noncomputable def matchingMultiContour {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    MultiContour B :=
  matchingMultiContourAt P Finset.univ

/-- Definitional unfolding of `matchingMultiContour`. -/
theorem matchingMultiContour_def {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    matchingMultiContour P = matchingMultiContourAt P Finset.univ := by rfl

private theorem matchingMultiContourAt_of_card_le_one {B : Type*} {v : List B}
    (P : NoncrossingMatching v) {J : Finset (Fin P.unmatchedCount)} (h : J.card ≤ 1) :
    matchingMultiContourAt P J = MultiContour.leaf (supportWord P J) := by
  rw [matchingMultiContourAt, ite_eq_left h]

private theorem matchingMultiContourAt_of_one_lt_card {B : Type*} {v : List B}
    (P : NoncrossingMatching v) {J : Finset (Fin P.unmatchedCount)} (h : 1 < J.card) :
    matchingMultiContourAt P J =
      MultiContour.branch (boundaryWord P J)
        ((maximalChildren P J).map (matchingMultiContourAt P)) := by
  rw [matchingMultiContourAt, ite_eq_right (not_le.mpr h), List.map_attach_eq_pmap]
  simp [List.pmap_eq_map]

private theorem matchingMultiContourAt_spec {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    ∀ (n : ℕ) (J : Finset (Fin P.unmatchedCount)), J.card = n → J ∈ laminarFamily P →
      (matchingMultiContourAt P J).WellFormed ∧
        (matchingMultiContourAt P J).leafCount = J.card ∧
        (matchingMultiContourAt P J).word = supportWord P J := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J hcard hJ
    by_cases hle1 : J.card ≤ 1
    · have hpos := Finset.card_pos.mpr (laminarFamily_nonempty hv P hm hJ)
      have hcard1 : J.card = 1 := by omega
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hcard1
      rw [matchingMultiContourAt_of_card_le_one P hle1]
      refine ⟨MultiContour.wellFormed_leaf.mpr (supportWord_singleton_odd_palindrome hv P r),
        by simp, by simp⟩
    · have hgt1 : 1 < J.card := lt_of_not_ge hle1
      rw [matchingMultiContourAt_of_one_lt_card P hgt1]
      have hchild : ∀ K ∈ maximalChildren P J,
          (matchingMultiContourAt P K).WellFormed ∧
            (matchingMultiContourAt P K).leafCount = K.card ∧
            (matchingMultiContourAt P K).word = supportWord P K := by
        intro K hK
        have hKset := (mem_maximalChildren_iff hv P hm).mp hK
        exact ih K.card (hcard ▸ Finset.card_lt_card (mem_maximalChildren_ssubset hK)) K rfl
          (mem_maximalChildrenSet.mp hKset).1
      refine ⟨?_, ?_, ?_⟩
      · rw [MultiContour.wellFormed_branch, List.length_map]
        refine ⟨two_le_length_maximalChildren hv P hm hgt1, fun c hc ↦ ?_⟩
        obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hc
        exact (hchild K hK).1
      · rw [MultiContour.leafCount_branch, List.map_map]
        have hmap :
            (maximalChildren P J).map (MultiContour.leafCount ∘ matchingMultiContourAt P) =
              (maximalChildren P J).map Finset.card :=
          List.map_congr_left fun K hK ↦ (hchild K hK).2.1
        rw [hmap, sum_card_maximalChildren hv P hm hgt1]
      · rw [MultiContour.word_branch, List.map_map]
        have hmap : ((maximalChildren P J).map (MultiContour.word ∘ matchingMultiContourAt P)) =
            (maximalChildren P J).map (supportWord P) :=
          List.map_congr_left fun K hK ↦ (hchild K hK).2.2
        rw [hmap, ← coreWord_eq_flatten_maximalChildren hv P hm hJ hgt1,
          ← supportWord_eq_boundary_core_reverse hv P hm J]

/-- For every `J ∈ laminarFamily P`, `matchingMultiContourAt P J` is well-formed. -/
theorem wellFormed_matchingMultiContourAt {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) :
    (matchingMultiContourAt P J).WellFormed :=
  (matchingMultiContourAt_spec hv P hm J.card J rfl hJ).1

/-- For every `J ∈ laminarFamily P`, `(matchingMultiContourAt P J).leafCount = J.card`. -/
theorem leafCount_matchingMultiContourAt {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) :
    (matchingMultiContourAt P J).leafCount = J.card :=
  (matchingMultiContourAt_spec hv P hm J.card J rfl hJ).2.1

/-- For every `J ∈ laminarFamily P`, `(matchingMultiContourAt P J).word = supportWord P J`. -/
theorem word_matchingMultiContourAt {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) :
    (matchingMultiContourAt P J).word = supportWord P J :=
  (matchingMultiContourAt_spec hv P hm J.card J rfl hJ).2.2

/-- The root multi-way contour tree `matchingMultiContour P` is well-formed for any noncrossing
matching `P` with `0 < P.unmatchedCount` on a stutter-free word `v`. -/
theorem wellFormed_matchingMultiContour {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    (matchingMultiContour P).WellFormed :=
  wellFormed_matchingMultiContourAt hv P hm (univ_mem_laminarFamily P)

/-- The leaf count of `matchingMultiContour P` equals `P.unmatchedCount`. -/
theorem leafCount_matchingMultiContour {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    (matchingMultiContour P).leafCount = P.unmatchedCount := by
  simpa [matchingMultiContour_def] using
    leafCount_matchingMultiContourAt hv P hm (univ_mem_laminarFamily P)

/-- The contour word `(matchingMultiContour P).word` literally equals `v`. -/
theorem word_matchingMultiContour {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    (matchingMultiContour P).word = v := by
  rw [matchingMultiContour_def,
    word_matchingMultiContourAt hv P hm (univ_mem_laminarFamily P),
    supportWord_univ hv P hm]

/-- Literal binary Coxeter contour decomposition: for any stutter-free word `v : List B` and any
noncrossing equal-label partial matching `P` with `0 < P.unmatchedCount` (not assumed optimal),
`v` is literally the contour word of an ordered full binary tree with `P.unmatchedCount` leaves
whose leaf labels are odd-length palindromes. -/
theorem exists_coxeterContour_of_isChain_ne {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
      leafCount T = P.unmatchedCount ∧
        (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
        coxeterContourWord T U Q = v := by
  obtain ⟨T, U, Q, hleaf, hQ, hword⟩ :=
    (matchingMultiContour P).exists_binary_refinement (wellFormed_matchingMultiContour hv P hm)
  exact ⟨T, U, Q, hleaf.trans (leafCount_matchingMultiContour hv P hm), hQ,
    hword.trans (word_matchingMultiContour hv P hm)⟩

/-- Wrapper of `exists_coxeterContour_of_isChain_ne` for any reduced word `v` in a universal
Coxeter system `cs : CoxeterSystem M W` (`hM : M.IsUniversal`). -/
theorem exists_coxeterContour_of_isReduced {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsUniversal) {v : List B} (hv : cs.IsReduced v)
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount) :
    ∃ (T : BinaryTree Unit) (U : InternalVertex T → List B) (Q : LeafVertex T → List B),
      leafCount T = P.unmatchedCount ∧
        (∀ x, Odd (Q x).length ∧ (Q x).reverse = Q x) ∧
        coxeterContourWord T U Q = v :=
  exists_coxeterContour_of_isChain_ne ((cs.isReduced_iff_isChain_ne hM).mp hv) P hm

end Papers.arxiv_2609_17027
