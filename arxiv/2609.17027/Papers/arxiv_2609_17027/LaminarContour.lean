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

public import Papers.arxiv_2609_17027.Matchings
public import Papers.arxiv_2609_17027.Trees

/-!
# Laminar Leaf Intervals and Boundary Chains of Noncrossing Matchings

Given a stutter-free word `v : List B` (equivalently a reduced word in any universal Coxeter
system on `B`) and any noncrossing equal-label partial matching `P : NoncrossingMatching v`, this
module constructs the increasing enumeration of unmatched positions `unmatchedPos P`, the leaf
interval `leafInterval P e` enclosed by each arc, the augmented laminar family `laminarFamily P`,
and the concentric boundary chains `boundaryArcs P J` together with their left/right boundary words
`boundaryWord P J`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17027.unmatchedPos`, `Papers.arxiv_2609_17027.leafInterval`: increasing
  enumeration of unmatched positions and the leaf interval enclosed by a matched arc.
* `Papers.arxiv_2609_17027.leafInterval_nonempty`,
  `Papers.arxiv_2609_17027.leafInterval_nonempty_of_isReduced`,
  `Papers.arxiv_2609_17027.leafInterval_eq_Icc`: every matched arc of a stutter-free (or
  universal-Coxeter reduced) word encloses a nonempty consecutive interval of unmatched positions.
* `Papers.arxiv_2609_17027.laminarFamily`, `Papers.arxiv_2609_17027.boundaryArcs`,
  `Papers.arxiv_2609_17027.laminarFamily_laminar`,
  `Papers.arxiv_2609_17027.laminarFamily_eq_Icc`: the augmented laminar family of leaf
  intervals and the boundary chains of equal-interval arcs.
* `Papers.arxiv_2609_17027.boundaryArcs_nested`,
  `Papers.arxiv_2609_17027.boundaryArcs_consecutive`,
  `Papers.arxiv_2609_17027.outerLeft`, `Papers.arxiv_2609_17027.boundaryChain_structure`,
  `Papers.arxiv_2609_17027.boundaryWord`,
  `Papers.arxiv_2609_17027.rightBoundaryWord_eq_reverse`: concentric nesting, gap-free
  consecutiveness, explicit chain bounds, and literal reversal of boundary chains.

## Source correspondence

Section 4 (`Contours carried by noncrossing matchings`, lines 622–751) of
`main_.tex` (`arXiv:2609.17027v1`, `2026-09-15`):
* Lines 662–670: `unmatchedPos`, `leafInterval`.
* `\label{lem:arc-leaf}` (Lemma 4.1): `leafInterval_nonempty`,
  `leafInterval_nonempty_of_isReduced`, `leafInterval_eq_Icc`.
* Lines 693–705: `laminarFamily`, `boundaryArcs`, `laminarFamily_laminar`, `laminarFamily_eq_Icc`.
* `\label{lem:chain}` (Lemma 4.2): `boundaryArcs_nested`, `boundaryArcs_consecutive`,
  `outerLeft`, `boundaryChain_structure`, `boundaryWord`, `rightBoundaryWord_eq_reverse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### List slicing helpers and basic arc geometry -/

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

private lemma slice_isInfix {B : Type*} (v : List B) {L R : ℕ}
    (hLR : L ≤ R) (hRv : R ≤ v.length) : (v.drop L).take (R - L) <:+: v := by
  refine ⟨v.take L, v.drop R, ?_⟩
  have h1 := slice_append_slice v (Nat.zero_le L) hLR hRv
  have h2 := slice_append_slice v (Nat.zero_le R) hRv (le_refl v.length)
  simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1 h2
  rw [h1] at h2
  have h3 : (v.drop R).take (v.length - R) = v.drop R := by
    rw [List.take_of_length_le]; simp
  rw [h3] at h2
  exact h2.symm

private lemma subwordAtIndices_Icc {B : Type*} (v : List B) (a b : Fin v.length) (hab : a ≤ b) :
    CoxeterSystem.subwordAtIndices v (Finset.Icc a b) = (v.drop a.1).take (b.1 + 1 - a.1) := by
  let S : Finset (Fin v.length) := Finset.Icc a b
  let l : List (Fin v.length) := S.sort (· ≤ ·)
  have hcard : S.card = b.1 + 1 - a.1 := by rw [Fin.card_Icc]
  have hlen : l.length = b.1 + 1 - a.1 := by
    rw [Finset.length_sort, hcard]
  have hsorted : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hmem : ∀ (k : ℕ) (hk : k < l.length), a.1 ≤ (l[k]'hk).1 ∧ (l[k]'hk).1 ≤ b.1 := by
    intro k hk
    have h : l[k] ∈ Finset.Icc a b := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
    have h' := Finset.mem_Icc.mp h
    exact ⟨h'.1, h'.2⟩
  have hstep : ∀ (k : ℕ) (hk : k + 1 < l.length), (l[k]'(by omega)).1 + 1 ≤ (l[k + 1]'hk).1 := by
    intro k hk
    have hlt := List.pairwise_iff_getElem.mp hsorted k (k + 1) (by omega) hk (Nat.lt_succ_self k)
    exact hlt
  have hlo : ∀ (k : ℕ) (hk : k < l.length), a.1 + k ≤ (l[k]'hk).1 := by
    intro k
    induction k with
    | zero => intro hk; simpa using (hmem 0 hk).1
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k hk
      omega
  have hhi : ∀ (d : ℕ) (k : ℕ) (hk : k < l.length), k + d + 1 = l.length →
      (l[k]'hk).1 + d ≤ b.1 := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      simpa using (hmem k hk).2
    | succ d ih =>
      intro k hk hkd
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := hstep k (by omega)
      omega
  have hval : ∀ (k : ℕ) (hk : k < l.length), (l[k]'hk).1 = a.1 + k := by
    intro k hk
    have h1 := hlo k hk
    have h2 := hhi (l.length - 1 - k) k hk (by omega)
    omega
  rw [CoxeterSystem.subwordAtIndices_def]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_map, List.getElem_take, List.getElem_drop]
  congr 1
  have hk_l : k < l.length := by simp only [List.length_map] at hk₁; exact hk₁
  exact hval k hk_l

/-- If `e ∈ P.arcs`, then `P.perm e.1 = e.2`. -/
theorem arc_perm_left {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) : P.perm e.1 = e.2 :=
  (PartialMatching.mem_arcs.mp he).1

/-- If `e ∈ P.arcs`, then `P.perm e.2 = e.1`. -/
theorem arc_perm_right {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) : P.perm e.2 = e.1 :=
  (P.toPartialMatching.perm_eq_iff).mp (arc_perm_left he)

/-- Every arc `e ∈ P.arcs` satisfies `e.1 < e.2`. -/
theorem arc_lt {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) : e.1 < e.2 :=
  (PartialMatching.mem_arcs.mp he).2

/-- Every arc `e ∈ P.arcs` pairs equal letters `v[e.1.1] = v[e.2.1]`. -/
theorem arc_label_eq {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) : v[e.1.1] = v[e.2.1] :=
  (isNoncrossingEqualLabelArcs_iff.mp P.isNoncrossingEqualLabelArcs_arcs).2.1 e he

/-- Two distinct arcs in a noncrossing matching `P` are either separated or strictly nested. -/
theorem arc_trichotomy {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e₁ e₂ : Fin v.length × Fin v.length} (he₁ : e₁ ∈ P.arcs) (he₂ : e₂ ∈ P.arcs) (hne : e₁ ≠ e₂) :
    e₁.2 < e₂.1 ∨ e₂.2 < e₁.1 ∨ (e₁.1 < e₂.1 ∧ e₂.2 < e₁.2) ∨ (e₂.1 < e₁.1 ∧ e₁.2 < e₂.2) := by
  have hpm := isNoncrossingEqualLabelArcs_iff.mp P.isNoncrossingEqualLabelArcs_arcs
  have hdisj := (isPartialMatchingArcs_iff.mp hpm.1).2 e₁ he₁ e₂ he₂ hne
  have hnc := hpm.2.2
  have hlt₁ := arc_lt he₁
  have hlt₂ := arc_lt he₂
  rcases lt_or_gt_of_ne hdisj.1 with h11 | h11
  · rcases lt_or_gt_of_ne hdisj.2.2.1 with h21 | h21
    · exact Or.inl h21
    · rcases lt_or_gt_of_ne hdisj.2.2.2 with h22 | h22
      · exact False.elim (hnc e₁ he₁ e₂ he₂ ⟨h11, h21, h22⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h11, h22⟩))
  · rcases lt_or_gt_of_ne hdisj.2.1 with h12 | h12
    · rcases lt_or_gt_of_ne hdisj.2.2.2 with h22 | h22
      · exact Or.inr (Or.inr (Or.inr ⟨h11, h22⟩))
      · exact False.elim (hnc e₂ he₂ e₁ he₁ ⟨h11, h12, h22⟩)
    · exact Or.inr (Or.inl h12)

/-- Every matched position `p` (`P.perm p ≠ p`) is an endpoint of some arc `e ∈ P.arcs`. -/
theorem exists_arc_of_matched {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {p : Fin v.length} (hp : P.perm p ≠ p) :
    ∃ e ∈ P.arcs, e.1 = p ∨ e.2 = p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact ⟨(P.perm p, p), PartialMatching.mem_arcs.mpr ⟨P.perm_apply_perm p, hlt⟩, Or.inr rfl⟩
  · exact ⟨(p, P.perm p), PartialMatching.mem_arcs.mpr ⟨rfl, hgt⟩, Or.inl rfl⟩

/-- Any position strictly inside a matched arc `e ∈ P.arcs` has its partner strictly inside `e`. -/
theorem perm_mem_Ioo_of_arc {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) {p : Fin v.length}
    (hp₁ : e.1 < p) (hp₂ : p < e.2) :
    e.1 < P.perm p ∧ P.perm p < e.2 := by
  by_cases hfix : P.perm p = p
  · rw [hfix]; exact ⟨hp₁, hp₂⟩
  · obtain ⟨e', he', hp_eq⟩ := exists_arc_of_matched hfix
    have hne : e ≠ e' := by
      rintro rfl
      rcases hp_eq with h | h
      · exact lt_irrefl _ (h ▸ hp₁)
      · exact lt_irrefl _ (h ▸ hp₂)
    have hother : (e'.1 = p ∧ e'.2 = P.perm p) ∨ (e'.2 = p ∧ e'.1 = P.perm p) := by
      rcases hp_eq with rfl | rfl
      · exact Or.inl ⟨rfl, (arc_perm_left he').symm⟩
      · exact Or.inr ⟨rfl, (arc_perm_right he').symm⟩
    rcases arc_trichotomy he he' hne with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hother with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim (lt_asymm hp₂ h)
      · exact False.elim (lt_asymm hp₂ (h.trans (arc_lt he')))
    · rcases hother with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim (lt_asymm hp₁ ((arc_lt he').trans h))
      · exact False.elim (lt_asymm hp₁ h)
    · rcases hother with ⟨_, hP⟩ | ⟨_, hP⟩
      · rw [← hP]; exact ⟨h1.trans (arc_lt he'), h2⟩
      · rw [← hP]; exact ⟨h1, (arc_lt he').trans h2⟩
    · rcases hother with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact False.elim (lt_asymm hp₁ h1)
      · exact False.elim (lt_asymm hp₂ h2)

/-! ### 1. Unmatched order embedding and leaf intervals -/

/-- Increasing enumeration `u₁ < u₂ < ⋯ < uₘ` of the unmatched positions of `P`. -/
def unmatchedPos {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    Fin P.unmatchedCount ↪o Fin v.length :=
  P.unmatchedPositions.orderEmbOfFin P.toPartialMatching.unmatchedCount_def.symm

/-- Definitional unfolding of `unmatchedPos`. -/
theorem unmatchedPos_def {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    unmatchedPos P =
      P.unmatchedPositions.orderEmbOfFin P.toPartialMatching.unmatchedCount_def.symm := by rfl

/-- Every enumerated position `unmatchedPos P r` lies in `P.unmatchedPositions`. -/
theorem unmatchedPos_mem {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (r : Fin P.unmatchedCount) : unmatchedPos P r ∈ P.unmatchedPositions :=
  Finset.orderEmbOfFin_mem P.unmatchedPositions P.toPartialMatching.unmatchedCount_def.symm r

@[simp, grind =]
theorem perm_unmatchedPos {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (r : Fin P.unmatchedCount) : P.perm (unmatchedPos P r) = unmatchedPos P r :=
  PartialMatching.mem_unmatchedPositions.mp (unmatchedPos_mem P r)

/-- Every position in `P.unmatchedPositions` appears in the enumeration `unmatchedPos P`. -/
theorem exists_unmatchedPos_eq {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {p : Fin v.length} (hp : p ∈ P.unmatchedPositions) :
    ∃ r : Fin P.unmatchedCount, unmatchedPos P r = p := by
  have hmem : p ∈ Set.range (unmatchedPos P) := by
    rw [unmatchedPos_def, Finset.range_orderEmbOfFin]
    exact hp
  exact hmem

/-- No unmatched position equals either endpoint of an arc `e ∈ P.arcs`. -/
theorem unmatchedPos_ne_arc_endpoints {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) (r : Fin P.unmatchedCount) :
    unmatchedPos P r ≠ e.1 ∧ unmatchedPos P r ≠ e.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := perm_unmatchedPos P r
    rw [h, arc_perm_left he] at h1
    exact lt_irrefl _ (h1 ▸ arc_lt he)
  · have h1 := perm_unmatchedPos P r
    rw [h, arc_perm_right he] at h1
    exact lt_irrefl _ (h1.symm ▸ arc_lt he)

/-- The leaf interval `I(e) = {r : e.1 < u_r < e.2}` enclosed by an ordered pair `e`. -/
def leafInterval {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (e : Fin v.length × Fin v.length) : Finset (Fin P.unmatchedCount) :=
  Finset.univ.filter fun r ↦ e.1 < unmatchedPos P r ∧ unmatchedPos P r < e.2

/-- Definitional unfolding of `leafInterval`. -/
theorem leafInterval_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (e : Fin v.length × Fin v.length) :
    leafInterval P e =
      Finset.univ.filter fun r ↦ e.1 < unmatchedPos P r ∧ unmatchedPos P r < e.2 := by rfl

@[simp, grind =]
theorem mem_leafInterval {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {e : Fin v.length × Fin v.length} {r : Fin P.unmatchedCount} :
    r ∈ leafInterval P e ↔ e.1 < unmatchedPos P r ∧ unmatchedPos P r < e.2 := by
  simp [leafInterval]

/-- Nested intervals in `Fin v.length` induce subset inclusions on `leafInterval`. -/
theorem leafInterval_subset_of_nested {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {e₁ e₂ : Fin v.length × Fin v.length} (h1 : e₁.1 ≤ e₂.1) (h2 : e₂.2 ≤ e₁.2) :
    leafInterval P e₂ ⊆ leafInterval P e₁ := by
  intro r hr
  rcases mem_leafInterval.mp hr with ⟨ha, hb⟩
  exact mem_leafInterval.mpr ⟨lt_of_le_of_lt h1 ha, lt_of_lt_of_le hb h2⟩

/-- Separated pairs (`e₁.2 ≤ e₂.1`) enclose disjoint leaf intervals. -/
theorem leafInterval_disjoint_of_lt {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {e₁ e₂ : Fin v.length × Fin v.length} (h : e₁.2 ≤ e₂.1) :
    Disjoint (leafInterval P e₁) (leafInterval P e₂) := by
  refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_
  have h1 := (mem_leafInterval.mp hr₁).2
  have h2 := (mem_leafInterval.mp hr₂).1
  exact lt_asymm h1 (lt_of_le_of_lt h h2)

/-! ### 2. Every matched arc encloses a nonempty interval of unmatched positions -/

/-- For a stutter-free word `v`, every matched pair `e ∈ P.arcs` encloses at least one unmatched
position in its interior. -/
theorem leafInterval_nonempty {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) :
    (leafInterval P e).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  let S : Finset (Fin v.length) := Finset.Icc e.1 e.2
  have hmemS : ∀ x : S, P.perm x.1 ∈ S ∧ P.perm x.1 ≠ x.1 := by
    intro ⟨p, hp⟩
    rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
    by_cases hpe1 : p = e.1
    · subst hpe1
      rw [arc_perm_left he]
      exact ⟨Finset.mem_Icc.mpr ⟨(arc_lt he).le, le_refl _⟩, (arc_lt he).ne'⟩
    by_cases hpe2 : p = e.2
    · subst hpe2
      rw [arc_perm_right he]
      exact ⟨Finset.mem_Icc.mpr ⟨le_refl _, (arc_lt he).le⟩, (arc_lt he).ne⟩
    have hlt1 : e.1 < p := lt_of_le_of_ne hp1 (Ne.symm hpe1)
    have hlt2 : p < e.2 := lt_of_le_of_ne hp2 hpe2
    have hne : P.perm p ≠ p := by
      intro hfix
      obtain ⟨r, hr⟩ := exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
      have hr_mem : r ∈ leafInterval P e := mem_leafInterval.mpr ⟨hr ▸ hlt1, hr ▸ hlt2⟩
      rw [hemp] at hr_mem
      exact Finset.notMem_empty r hr_mem
    have hoo := perm_mem_Ioo_of_arc he hlt1 hlt2
    exact ⟨Finset.mem_Icc.mpr ⟨hoo.1.le, hoo.2.le⟩, hne⟩
  let f : S → S := fun x ↦ ⟨P.perm x.1, (hmemS x).1⟩
  have hinv : Function.Involutive f := fun x ↦ Subtype.ext (P.perm_apply_perm x.1)
  have hne : ∀ x : S, f x ≠ x := fun x hx ↦ (hmemS x).2 (congrArg Subtype.val hx)
  let D := TauCeti.PerfectMatching.ofInvolutive hinv hne
  have hcoe : ∀ x : S, (D.val x).1 = P.perm x.1 := fun x ↦
    congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne x)
  have hnc : D.val.IsNoncrossingMatching :=
    P.noncrossing.of_semiconj (Subtype.strictMono_coe _) hcoe
  have hlab : ∀ x : S, v[(D.val x).1.1] = v[x.1.1] := fun x ↦
    (congrArg (fun k : Fin v.length ↦ v[k.1]) (hcoe x)).trans (P.label_eq x.1)
  let cs := (CoxeterMatrix.universal B).toCoxeterSystem
  have h1 : cs.wordProd (CoxeterSystem.subwordAtIndices v S) = 1 :=
    wordProd_subwordAtIndices_eq_one_of_perfectMatching cs D hnc hlab
  have hsub : CoxeterSystem.subwordAtIndices v S = (v.drop e.1.1).take (e.2.1 + 1 - e.1.1) :=
    subwordAtIndices_Icc v e.1 e.2 (arc_lt he).le
  have hinf : CoxeterSystem.subwordAtIndices v S <:+: v := by
    rw [hsub]
    exact slice_isInfix v (by have := arc_lt he; omega) (by have := e.2.isLt; omega)
  have hne_nil : CoxeterSystem.subwordAtIndices v S ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [hsub, List.length_take, List.length_drop, List.length_nil] at hlen
    have hlt := arc_lt he
    have he2 := e.2.isLt
    omega
  exact cs.wordProd_ne_one_of_isChain_ne_of_infix (CoxeterMatrix.isUniversal_universal B)
    hv hinf hne_nil h1

/-- Wrapper of `leafInterval_nonempty` for reduced words in any universal Coxeter system. -/
theorem leafInterval_nonempty_of_isReduced {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsUniversal) {v : List B} (hv : cs.IsReduced v)
    (P : NoncrossingMatching v) {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) :
    (leafInterval P e).Nonempty :=
  leafInterval_nonempty ((cs.isReduced_iff_isChain_ne hM).mp hv) P he

/-- Every matched arc of a stutter-free word encloses a nonempty closed interval `Finset.Icc a b`
of consecutive leaf indices. -/
theorem leafInterval_eq_Icc {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) :
    ∃ a b : Fin P.unmatchedCount, a ≤ b ∧ leafInterval P e = Finset.Icc a b := by
  have hne := leafInterval_nonempty hv P he
  let a := (leafInterval P e).min' hne
  let b := (leafInterval P e).max' hne
  refine ⟨a, b, Finset.min'_le _ b (Finset.max'_mem _ hne), ?_⟩
  ext r
  rw [Finset.mem_Icc]
  refine ⟨fun hr ↦ ⟨Finset.min'_le _ r hr, Finset.le_max' _ r hr⟩, fun ⟨har, hrb⟩ ↦ ?_⟩
  have ha := mem_leafInterval.mp (Finset.min'_mem _ hne)
  have hb := mem_leafInterval.mp (Finset.max'_mem _ hne)
  exact mem_leafInterval.mpr
    ⟨lt_of_lt_of_le ha.1 ((unmatchedPos P).le_iff_le.mpr har),
      lt_of_le_of_lt ((unmatchedPos P).le_iff_le.mpr hrb) hb.2⟩

/-! ### 3. The augmented laminar family and boundary chains -/

/-- The augmented laminar family `\mathcal L` consisting of all arc leaf intervals, all singleton
leaves `{r}`, and the root interval `Finset.univ`. -/
def laminarFamily {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    Finset (Finset (Fin P.unmatchedCount)) :=
  P.arcs.image (leafInterval P) ∪ (Finset.univ.image fun r ↦ ({r} : Finset _)) ∪ {Finset.univ}

/-- Definitional unfolding of `laminarFamily`. -/
theorem laminarFamily_def {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    laminarFamily P =
      P.arcs.image (leafInterval P) ∪ (Finset.univ.image fun r ↦ ({r} : Finset _)) ∪
        {Finset.univ} := by rfl

@[simp]
theorem mem_laminarFamily {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {J : Finset (Fin P.unmatchedCount)} :
    J ∈ laminarFamily P ↔
      (∃ e ∈ P.arcs, leafInterval P e = J) ∨ (∃ r : Fin P.unmatchedCount, J = {r}) ∨
        J = Finset.univ := by
  simp only [laminarFamily, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ((h | ⟨r, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨r, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨r, rfl⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨r, rfl⟩)
    · exact Or.inr h

/-- Every singleton leaf `{r}` belongs to `laminarFamily P`. -/
theorem singleton_mem_laminarFamily {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (r : Fin P.unmatchedCount) : ({r} : Finset (Fin P.unmatchedCount)) ∈ laminarFamily P :=
  mem_laminarFamily.mpr (Or.inr (Or.inl ⟨r, rfl⟩))

/-- The root interval `Finset.univ` belongs to `laminarFamily P`. -/
theorem univ_mem_laminarFamily {B : Type*} {v : List B} (P : NoncrossingMatching v) :
    (Finset.univ : Finset (Fin P.unmatchedCount)) ∈ laminarFamily P :=
  mem_laminarFamily.mpr (Or.inr (Or.inr rfl))

/-- Every arc leaf interval `leafInterval P e` (`e ∈ P.arcs`) belongs to `laminarFamily P`. -/
theorem leafInterval_mem_laminarFamily {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {e : Fin v.length × Fin v.length} (he : e ∈ P.arcs) :
    leafInterval P e ∈ laminarFamily P :=
  mem_laminarFamily.mpr (Or.inl ⟨e, he, rfl⟩)

/-- The set `\mathcal E(J)` of matched arcs whose leaf interval equals `J`. -/
def boundaryArcs {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : Finset (Fin v.length × Fin v.length) :=
  P.arcs.filter fun e ↦ leafInterval P e = J

/-- Definitional unfolding of `boundaryArcs`. -/
theorem boundaryArcs_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    boundaryArcs P J = P.arcs.filter fun e ↦ leafInterval P e = J := by rfl

@[simp, grind =]
theorem mem_boundaryArcs {B : Type*} {v : List B} {P : NoncrossingMatching v}
    {J : Finset (Fin P.unmatchedCount)} {e : Fin v.length × Fin v.length} :
    e ∈ boundaryArcs P J ↔ e ∈ P.arcs ∧ leafInterval P e = J := by
  simp [boundaryArcs]

/-- Every member of `laminarFamily P` is nonempty when `v` is stutter-free and
`0 < P.unmatchedCount`. -/
theorem laminarFamily_nonempty {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) : J.Nonempty := by
  rcases mem_laminarFamily.mp hJ with ⟨e, he, rfl⟩ | ⟨r, rfl⟩ | rfl
  · exact leafInterval_nonempty hv P he
  · exact Finset.singleton_nonempty r
  · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Every member of `laminarFamily P` is a nonempty consecutive interval `Finset.Icc a b`. -/
theorem laminarFamily_eq_Icc {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) (hm : 0 < P.unmatchedCount)
    {J : Finset (Fin P.unmatchedCount)} (hJ : J ∈ laminarFamily P) :
    ∃ a b : Fin P.unmatchedCount, a ≤ b ∧ J = Finset.Icc a b := by
  rcases mem_laminarFamily.mp hJ with ⟨e, he, rfl⟩ | ⟨r, rfl⟩ | rfl
  · exact leafInterval_eq_Icc hv P he
  · exact ⟨r, r, le_refl r, (Finset.Icc_self r).symm⟩
  · refine ⟨⟨0, hm⟩, ⟨P.unmatchedCount - 1, Nat.sub_lt hm Nat.one_pos⟩,
      Fin.mk_le_mk.mpr (Nat.zero_le _), ?_⟩
    ext r
    simp only [Finset.mem_univ, Finset.mem_Icc, Fin.le_def, Nat.zero_le, true_and, true_iff]
    omega

private lemma leafInterval_laminar {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {e₁ e₂ : Fin v.length × Fin v.length} (he₁ : e₁ ∈ P.arcs) (he₂ : e₂ ∈ P.arcs) :
    Disjoint (leafInterval P e₁) (leafInterval P e₂) ∨
      leafInterval P e₁ ⊆ leafInterval P e₂ ∨ leafInterval P e₂ ⊆ leafInterval P e₁ := by
  by_cases heq : e₁ = e₂
  · subst heq; exact Or.inr (Or.inl subset_rfl)
  · rcases arc_trichotomy he₁ he₂ heq with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (leafInterval_disjoint_of_lt P h.le)
    · exact Or.inl (leafInterval_disjoint_of_lt P h.le).symm
    · exact Or.inr (Or.inr (leafInterval_subset_of_nested P h1.le h2.le))
    · exact Or.inr (Or.inl (leafInterval_subset_of_nested P h1.le h2.le))

/-- Laminarity of `\mathcal L`: any two members of `laminarFamily P` are disjoint or nested. -/
theorem laminarFamily_laminar {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {J₁ J₂ : Finset (Fin P.unmatchedCount)}
    (hJ₁ : J₁ ∈ laminarFamily P) (hJ₂ : J₂ ∈ laminarFamily P) :
    Disjoint J₁ J₂ ∨ J₁ ⊆ J₂ ∨ J₂ ⊆ J₁ := by
  rcases mem_laminarFamily.mp hJ₁ with ⟨e₁, he₁, rfl⟩ | ⟨r₁, rfl⟩ | rfl
  · rcases mem_laminarFamily.mp hJ₂ with ⟨e₂, he₂, rfl⟩ | ⟨r₂, rfl⟩ | rfl
    · exact leafInterval_laminar P he₁ he₂
    · by_cases hr : r₂ ∈ leafInterval P e₁
      · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hr))
      · exact Or.inl (Finset.disjoint_singleton_right.mpr hr)
    · exact Or.inr (Or.inl (Finset.subset_univ _))
  · by_cases hr : r₁ ∈ J₂
    · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hr))
    · exact Or.inl (Finset.disjoint_singleton_left.mpr hr)
  · exact Or.inr (Or.inr (Finset.subset_univ _))

/-! ### 4. Boundary-chain structure and reversal -/

/-- Any two distinct arcs in `boundaryArcs P J` are strictly nested. -/
theorem boundaryArcs_nested {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) {J : Finset (Fin P.unmatchedCount)}
    {e₁ e₂ : Fin v.length × Fin v.length}
    (he₁ : e₁ ∈ boundaryArcs P J) (he₂ : e₂ ∈ boundaryArcs P J) (hne : e₁ ≠ e₂) :
    (e₁.1 < e₂.1 ∧ e₂.2 < e₁.2) ∨ (e₂.1 < e₁.1 ∧ e₁.2 < e₂.2) := by
  rcases mem_boundaryArcs.mp he₁ with ⟨ha₁, hI₁⟩
  rcases mem_boundaryArcs.mp he₂ with ⟨ha₂, hI₂⟩
  rcases arc_trichotomy ha₁ ha₂ hne with h | h | h | h
  · exfalso
    have hdisj := leafInterval_disjoint_of_lt P h.le
    rw [hI₁, hI₂] at hdisj
    obtain ⟨r, hr⟩ := hI₁ ▸ leafInterval_nonempty hv P ha₁
    exact Finset.disjoint_left.mp hdisj hr hr
  · exfalso
    have hdisj := leafInterval_disjoint_of_lt P h.le
    rw [hI₁, hI₂] at hdisj
    obtain ⟨r, hr⟩ := hI₁ ▸ leafInterval_nonempty hv P ha₁
    exact Finset.disjoint_left.mp hdisj hr hr
  · exact Or.inl h
  · exact Or.inr h

/-- Consecutive nested arcs in `boundaryArcs P J` have adjacent left endpoints and adjacent right
endpoints (`e₂.1 = e₁.1 + 1` and `e₂.2 + 1 = e₁.2`). -/
theorem boundaryArcs_consecutive {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) {J : Finset (Fin P.unmatchedCount)}
    {e₁ e₂ : Fin v.length × Fin v.length}
    (he₁ : e₁ ∈ boundaryArcs P J) (he₂ : e₂ ∈ boundaryArcs P J)
    (hnest : e₁.1 < e₂.1 ∧ e₂.2 < e₁.2)
    (hconsec : ∀ e₃ ∈ boundaryArcs P J, ¬ (e₁.1 < e₃.1 ∧ e₃.1 < e₂.1)) :
    e₂.1.1 = e₁.1.1 + 1 ∧ e₂.2.1 + 1 = e₁.2.1 := by
  rcases mem_boundaryArcs.mp he₁ with ⟨ha₁, hI₁⟩
  rcases mem_boundaryArcs.mp he₂ with ⟨ha₂, hI₂⟩
  have hlt₁ : e₁.1.1 < e₂.1.1 := hnest.1
  have hlt₂ : e₂.2.1 < e₁.2.1 := hnest.2
  have hmid_e₂ : e₂.1 < e₂.2 := arc_lt ha₂
  constructor
  · by_contra hne_step
    have hgap : e₁.1.1 + 1 < e₂.1.1 := by omega
    let p : Fin v.length := ⟨e₁.1.1 + 1, lt_trans hgap e₂.1.isLt⟩
    have hp_gt : e₁.1 < p := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hp_lt : p < e₂.1 := Fin.lt_def.mpr hgap
    have hp_lt2 : p < e₁.2 := hp_lt.trans (hmid_e₂.trans hnest.2)
    have hmatched : P.perm p ≠ p := by
      intro hfix
      obtain ⟨r, hr⟩ := exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
      have hr₁ : r ∈ J := hI₁ ▸ mem_leafInterval.mpr ⟨hr ▸ hp_gt, hr ▸ hp_lt2⟩
      have hr₂ := (mem_leafInterval.mp (hI₂.symm ▸ hr₁)).1
      exact lt_asymm hp_lt (hr ▸ hr₂)
    have hq_in := perm_mem_Ioo_of_arc ha₁ hp_gt hp_lt2
    let q := P.perm p
    have hq_ne1 : q ≠ e₂.1 := fun hq ↦ by
      have hp_eq : p = e₂.2 := by
        have hperm := P.perm_apply_perm p
        change P.perm q = p at hperm
        rw [hq, arc_perm_left ha₂] at hperm
        exact hperm.symm
      exact (hp_lt.trans hmid_e₂).ne hp_eq
    have hq_ne2 : q ≠ e₂.2 := fun hq ↦ by
      have hp_eq : p = e₂.1 := by
        have hperm := P.perm_apply_perm p
        change P.perm q = p at hperm
        rw [hq, arc_perm_right ha₂] at hperm
        exact hperm.symm
      exact hp_lt.ne hp_eq
    by_cases hq_lt : q < e₂.1
    · have h_arc_in : ∃ e' ∈ P.arcs, e₁.1 < e'.1 ∧ e'.2 < e₂.1 := by
        rcases lt_or_gt_of_ne hmatched with hlt | hgt
        · exact ⟨(q, p), PartialMatching.mem_arcs.mpr ⟨P.perm_apply_perm p, hlt⟩,
            hq_in.1, hp_lt⟩
        · exact ⟨(p, q), PartialMatching.mem_arcs.mpr ⟨rfl, hgt⟩, hp_gt, hq_lt⟩
      obtain ⟨e', he', he'1, he'2⟩ := h_arc_in
      obtain ⟨r, hr⟩ := leafInterval_nonempty hv P he'
      rcases mem_leafInterval.mp hr with ⟨hr1, hr2⟩
      have hrJ : r ∈ J := hI₁ ▸ mem_leafInterval.mpr
        ⟨he'1.trans hr1, hr2.trans (he'2.trans (hmid_e₂.trans hnest.2))⟩
      have hr_e₂ := (mem_leafInterval.mp (hI₂.symm ▸ hrJ)).1
      exact lt_asymm hr2 (hr_e₂.trans' he'2)
    · have hq_gt1 : e₂.1 < q := lt_of_le_of_ne (not_lt.mp hq_lt) hq_ne1.symm
      have hp_lt_q : p < q := hp_lt.trans hq_gt1
      have hpq_arc : (p, q) ∈ P.arcs := PartialMatching.mem_arcs.mpr ⟨rfl, hp_lt_q⟩
      by_cases hq_lt2 : q < e₂.2
      · have hnc := (isNoncrossingEqualLabelArcs_iff.mp P.isNoncrossingEqualLabelArcs_arcs).2.2
        exact hnc (p, q) hpq_arc e₂ ha₂ ⟨hp_lt, hq_gt1, hq_lt2⟩
      · have hq_gt2 : e₂.2 < q := lt_of_le_of_ne (not_lt.mp hq_lt2) hq_ne2.symm
        have hI_eq : leafInterval P (p, q) = J := by
          refine Finset.Subset.antisymm ?_ ?_
          · rw [← hI₁]; exact leafInterval_subset_of_nested P hp_gt.le hq_in.2.le
          · rw [← hI₂]; exact leafInterval_subset_of_nested P hp_lt.le hq_gt2.le
        exact hconsec (p, q) (mem_boundaryArcs.mpr ⟨hpq_arc, hI_eq⟩) ⟨hp_gt, hp_lt⟩
  · by_contra hne_step
    have hgap : e₂.2.1 < e₁.2.1 - 1 := by omega
    let p : Fin v.length := ⟨e₁.2.1 - 1, by have := e₁.2.isLt; omega⟩
    have hp_gt : e₂.2 < p := Fin.lt_def.mpr hgap
    have hp_lt : p < e₁.2 := Fin.lt_def.mpr (by dsimp [p]; omega)
    have hp_gt1 : e₁.1 < p := (hnest.1.trans hmid_e₂).trans hp_gt
    have hmatched : P.perm p ≠ p := by
      intro hfix
      obtain ⟨r, hr⟩ := exists_unmatchedPos_eq P (PartialMatching.mem_unmatchedPositions.mpr hfix)
      have hr₁ : r ∈ J := hI₁ ▸ mem_leafInterval.mpr ⟨hr ▸ hp_gt1, hr ▸ hp_lt⟩
      have hr₂ := (mem_leafInterval.mp (hI₂.symm ▸ hr₁)).2
      exact lt_asymm hp_gt (hr ▸ hr₂)
    have hq_in := perm_mem_Ioo_of_arc ha₁ hp_gt1 hp_lt
    let q := P.perm p
    have hq_ne1 : q ≠ e₂.1 := fun hq ↦ by
      have hp_eq : p = e₂.2 := by
        have hperm := P.perm_apply_perm p
        change P.perm q = p at hperm
        rw [hq, arc_perm_left ha₂] at hperm
        exact hperm.symm
      exact hp_gt.ne' hp_eq
    have hq_ne2 : q ≠ e₂.2 := fun hq ↦ by
      have hp_eq : p = e₂.1 := by
        have hperm := P.perm_apply_perm p
        change P.perm q = p at hperm
        rw [hq, arc_perm_right ha₂] at hperm
        exact hperm.symm
      exact (hmid_e₂.trans hp_gt).ne' hp_eq
    by_cases hq_gt : e₂.2 < q
    · have h_arc_in : ∃ e' ∈ P.arcs, e₂.2 < e'.1 ∧ e'.2 < e₁.2 := by
        rcases lt_or_gt_of_ne hmatched with hlt | hgt
        · exact ⟨(q, p), PartialMatching.mem_arcs.mpr ⟨P.perm_apply_perm p, hlt⟩,
            hq_gt, hp_lt⟩
        · exact ⟨(p, q), PartialMatching.mem_arcs.mpr ⟨rfl, hgt⟩, hp_gt, hq_in.2⟩
      obtain ⟨e', he', he'1, he'2⟩ := h_arc_in
      obtain ⟨r, hr⟩ := leafInterval_nonempty hv P he'
      rcases mem_leafInterval.mp hr with ⟨hr1, hr2⟩
      have hrJ : r ∈ J := hI₁ ▸ mem_leafInterval.mpr
        ⟨((hnest.1.trans hmid_e₂).trans he'1).trans hr1, hr2.trans he'2⟩
      have hr_e₂ := (mem_leafInterval.mp (hI₂.symm ▸ hrJ)).2
      exact lt_asymm hr1 (hr_e₂.trans he'1)
    · have hq_lt2 : q < e₂.2 := lt_of_le_of_ne (not_lt.mp hq_gt) hq_ne2
      have hq_lt_p : q < p := hq_lt2.trans hp_gt
      have hqp_arc : (q, p) ∈ P.arcs := PartialMatching.mem_arcs.mpr ⟨P.perm_apply_perm p, hq_lt_p⟩
      by_cases hq_gt1 : e₂.1 < q
      · have hnc := (isNoncrossingEqualLabelArcs_iff.mp P.isNoncrossingEqualLabelArcs_arcs).2.2
        exact hnc e₂ ha₂ (q, p) hqp_arc ⟨hq_gt1, hq_lt2, hp_gt⟩
      · have hq_lt1 : q < e₂.1 := lt_of_le_of_ne (not_lt.mp hq_gt1) hq_ne1
        have hI_eq : leafInterval P (q, p) = J := by
          refine Finset.Subset.antisymm ?_ ?_
          · rw [← hI₁]; exact leafInterval_subset_of_nested P hq_in.1.le hp_lt.le
          · rw [← hI₂]; exact leafInterval_subset_of_nested P hq_lt1.le hp_gt.le
        exact hconsec (q, p) (mem_boundaryArcs.mpr ⟨hqp_arc, hI_eq⟩) ⟨hq_in.1, hq_lt1⟩

/-- The outermost left endpoint of a nonempty boundary chain `boundaryArcs P J`. -/
def outerLeft {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) (hE : (boundaryArcs P J).Nonempty) : Fin v.length :=
  ((boundaryArcs P J).image Prod.fst).min' (hE.image Prod.fst)

/-- Definitional unfolding of `outerLeft`. -/
theorem outerLeft_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) (hE : (boundaryArcs P J).Nonempty) :
    outerLeft P J hE = ((boundaryArcs P J).image Prod.fst).min' (hE.image Prod.fst) := by rfl

/-- Every arc in `boundaryArcs P J` has left endpoint at least `outerLeft P J hE`. -/
theorem outerLeft_le {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) (hE : (boundaryArcs P J).Nonempty)
    {e : Fin v.length × Fin v.length} (he : e ∈ boundaryArcs P J) :
    outerLeft P J hE ≤ e.1 :=
  Finset.min'_le ((boundaryArcs P J).image Prod.fst) e.1 (Finset.mem_image.mpr ⟨e, he, rfl⟩)

/-- The outermost boundary arc `(outerLeft P J hE, P.perm (outerLeft P J hE))` lies in
`boundaryArcs P J`. -/
theorem outerArc_mem {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) (hE : (boundaryArcs P J).Nonempty) :
    (outerLeft P J hE, P.perm (outerLeft P J hE)) ∈ boundaryArcs P J := by
  have hmem := Finset.min'_mem ((boundaryArcs P J).image Prod.fst) (hE.image Prod.fst)
  obtain ⟨⟨a, b⟩, hab, ha_eq⟩ := Finset.mem_image.mp hmem
  dsimp at ha_eq
  have hb : P.perm a = b := arc_perm_left (mem_boundaryArcs.mp hab).1
  rw [outerLeft_def, ← ha_eq, hb]
  exact hab

private lemma card_image_fst_boundaryArcs {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    ((boundaryArcs P J).image Prod.fst).card = (boundaryArcs P J).card := by
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h1 ↦ ?_
  have h1' := (mem_boundaryArcs.mp he₁).1
  have h2' := (mem_boundaryArcs.mp he₂).1
  exact Prod.ext h1
    ((arc_perm_left h1').symm.trans ((congrArg P.perm h1).trans (arc_perm_left h2')))

/-- Explicit interval and coordinate structure of a nonempty boundary chain `boundaryArcs P J` of
length `q`: its arcs occupy consecutive indices `[a₁, a₁ + q)` and `(b₁ - q, b₁]` flanking a
nonempty interior `[a₁ + q, b₁ + 1 - q)`. -/
theorem boundaryChain_structure {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) {J : Finset (Fin P.unmatchedCount)}
    (hE : (boundaryArcs P J).Nonempty) :
    let a₁ := outerLeft P J hE
    let b₁ := P.perm a₁
    let q := (boundaryArcs P J).card
    a₁.1 + q < b₁.1 + 1 - q ∧
      (∀ k < q, ∃ (ha : a₁.1 + k < v.length) (hb : b₁.1 - k < v.length),
        (⟨a₁.1 + k, ha⟩, ⟨b₁.1 - k, hb⟩) ∈ boundaryArcs P J) ∧
      (∀ e ∈ boundaryArcs P J,
        a₁.1 ≤ e.1.1 ∧ e.1.1 < a₁.1 + q ∧ b₁.1 + 1 - q ≤ e.2.1 ∧ e.2.1 ≤ b₁.1) := by
  intro a₁ b₁ q
  let L := (boundaryArcs P J).image Prod.fst
  have hLcard : L.card = q := card_image_fst_boundaryArcs P J
  let f : Fin q ↪o Fin v.length := L.orderEmbOfFin hLcard
  have hf_mem : ∀ k : Fin q, (f k, P.perm (f k)) ∈ boundaryArcs P J := fun k ↦ by
    have hk := Finset.orderEmbOfFin_mem L hLcard k
    obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp hk
    dsimp at ha
    have ha' : f k = a := ha.symm
    have hb : P.perm a = b := arc_perm_left (mem_boundaryArcs.mp hab).1
    rw [ha', hb]
    exact hab
  have hq_pos : 0 < q := Finset.card_pos.mpr hE
  have hf0 : f ⟨0, hq_pos⟩ = a₁ := by
    refine le_antisymm ?_ (Finset.min'_le L _ (Finset.orderEmbOfFin_mem L hLcard ⟨0, hq_pos⟩))
    have ha_mem : a₁ ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.min'_mem L (hE.image Prod.fst)
    obtain ⟨k, hk⟩ := ha_mem
    rw [← hk]
    exact f.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  have hstep : ∀ (k : ℕ) (hk : k + 1 < q),
      (f ⟨k + 1, hk⟩).1 = (f ⟨k, by omega⟩).1 + 1 ∧
      (P.perm (f ⟨k + 1, hk⟩)).1 + 1 = (P.perm (f ⟨k, by omega⟩)).1 := by
    intro k hk
    let e₁ := (f ⟨k, by omega⟩, P.perm (f ⟨k, by omega⟩))
    let e₂ := (f ⟨k + 1, hk⟩, P.perm (f ⟨k + 1, hk⟩))
    have he₁ : e₁ ∈ boundaryArcs P J := hf_mem ⟨k, by omega⟩
    have he₂ : e₂ ∈ boundaryArcs P J := hf_mem ⟨k + 1, hk⟩
    have hlt : e₁.1 < e₂.1 := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hne : e₁ ≠ e₂ := fun h ↦ hlt.ne (congrArg Prod.fst h)
    have hnest : e₁.1 < e₂.1 ∧ e₂.2 < e₁.2 := by
      rcases boundaryArcs_nested hv P he₁ he₂ hne with h | h
      · exact h
      · exact False.elim (lt_asymm hlt h.1)
    refine boundaryArcs_consecutive hv P he₁ he₂ hnest fun e₃ he₃ ⟨h31, h32⟩ ↦ ?_
    have he3_mem : e₃.1 ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨e₃, he₃, rfl⟩
    obtain ⟨j, hj⟩ := he3_mem
    rw [← hj] at h31 h32
    have hkj : k < j.1 := f.lt_iff_lt.mp h31
    have hjk : j.1 < k + 1 := f.lt_iff_lt.mp h32
    omega
  have hfk : ∀ (k : ℕ) (hk : k < q),
      (f ⟨k, hk⟩).1 = a₁.1 + k ∧ (P.perm (f ⟨k, hk⟩)).1 + k = b₁.1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hf0]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k hk
      omega
  have hinner_arc := hf_mem ⟨q - 1, by omega⟩
  have hinner_eq := hfk (q - 1) (by omega)
  obtain ⟨r₀, hr₀⟩ := leafInterval_nonempty hv P (mem_boundaryArcs.mp hinner_arc).1
  rcases mem_leafInterval.mp hr₀ with ⟨hr1, hr2⟩
  have hr1' : (f ⟨q - 1, by omega⟩).1 < (unmatchedPos P r₀).1 := hr1
  have hr2' : (unmatchedPos P r₀).1 < (P.perm (f ⟨q - 1, by omega⟩)).1 := hr2
  have hcore_nonempty : a₁.1 + q < b₁.1 + 1 - q := by omega
  refine ⟨hcore_nonempty, ?_, ?_⟩
  · intro k hk
    have h1 := hfk k hk
    have ha_lt : a₁.1 + k < v.length := by have := b₁.isLt; omega
    have hb_lt : b₁.1 - k < v.length := by have := b₁.isLt; omega
    refine ⟨ha_lt, hb_lt, ?_⟩
    have hmem := hf_mem ⟨k, hk⟩
    have hfst : f ⟨k, hk⟩ = ⟨a₁.1 + k, ha_lt⟩ := Fin.ext h1.1
    have hsnd : P.perm (f ⟨k, hk⟩) = ⟨b₁.1 - k, hb_lt⟩ := Fin.ext (by dsimp; omega)
    rw [hfst] at hsnd hmem
    rw [hsnd] at hmem
    exact hmem
  · intro e he
    have he_mem : e.1 ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    obtain ⟨k, hk⟩ := he_mem
    have h1 := hfk k.1 k.isLt
    have he2 : e.2 = P.perm (f k) := by
      rw [hk]; exact (arc_perm_left (mem_boundaryArcs.mp he).1).symm
    have he1_val : e.1.1 = a₁.1 + k.1 := by rw [← hk]; exact h1.1
    have he2_val : e.2.1 + k.1 = b₁.1 := by rw [he2]; exact h1.2
    omega

/-- The left boundary word `U_J = v_{a₁} ⋯ v_{a_q}` carried by `boundaryArcs P J`. -/
def boundaryWord {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) : List B :=
  if hE : (boundaryArcs P J).Nonempty then
    (v.drop (outerLeft P J hE).1).take (boundaryArcs P J).card
  else
    []

/-- Definitional unfolding of `boundaryWord`. -/
theorem boundaryWord_def {B : Type*} {v : List B} (P : NoncrossingMatching v)
    (J : Finset (Fin P.unmatchedCount)) :
    boundaryWord P J =
      if hE : (boundaryArcs P J).Nonempty then
        (v.drop (outerLeft P J hE).1).take (boundaryArcs P J).card
      else
        [] := by rfl

/-- When `boundaryArcs P J` is empty, `boundaryWord P J` is empty. -/
theorem boundaryWord_of_empty {B : Type*} {v : List B} (P : NoncrossingMatching v)
    {J : Finset (Fin P.unmatchedCount)} (hE : boundaryArcs P J = ∅) :
    boundaryWord P J = [] := by
  rw [boundaryWord_def, dite_eq_right fun h ↦ False.elim (by simp [hE] at h)]

/-- The right boundary subword corresponding to `boundaryArcs P J` is literally
`(boundaryWord P J).reverse`. -/
theorem rightBoundaryWord_eq_reverse {B : Type*} {v : List B} (hv : v.IsChain (· ≠ ·))
    (P : NoncrossingMatching v) {J : Finset (Fin P.unmatchedCount)}
    (hE : (boundaryArcs P J).Nonempty) :
    (v.drop ((P.perm (outerLeft P J hE)).1 + 1 - (boundaryArcs P J).card)).take
        (boundaryArcs P J).card =
      (boundaryWord P J).reverse := by
  obtain ⟨hgap, hchain, -⟩ := boundaryChain_structure hv P hE
  set a₁ := outerLeft P J hE
  set b₁ := P.perm a₁
  set q := (boundaryArcs P J).card
  rw [boundaryWord_def, dite_eq_left hE]
  have hb₁ : b₁.1 < v.length := b₁.isLt
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  have hiq : i < q := by simp at hi₁; omega
  rw [List.getElem_take, List.getElem_drop, List.getElem_reverse, List.getElem_take,
    List.getElem_drop]
  have hk_lt : q - 1 - i < q := by omega
  obtain ⟨_, _, harc⟩ := hchain (q - 1 - i) hk_lt
  have hlab := arc_label_eq (mem_boundaryArcs.mp harc).1
  dsimp at hlab
  have hlen_u : ((v.drop a₁.1).take q).length = q := by
    rw [List.length_take, List.length_drop]; omega
  have hidx1 : b₁.1 + 1 - q + i = b₁.1 - (q - 1 - i) := by omega
  have hidx2 : (outerLeft P J hE).1 +
      (((v.drop (outerLeft P J hE).1).take q).length - 1 - i) =
      a₁.1 + (q - 1 - i) := by
    change a₁.1 + (((v.drop a₁.1).take q).length - 1 - i) = a₁.1 + (q - 1 - i)
    omega
  have hget1 : v[b₁.1 + 1 - q + i] = v[b₁.1 - (q - 1 - i)] := by congr 1
  have hget2 :
      v[(outerLeft P J hE).1 +
          (((v.drop (outerLeft P J hE).1).take q).length - 1 - i)] =
        v[a₁.1 + (q - 1 - i)] := by
    congr 1
  rw [hget1, hget2, hlab]

end Papers.arxiv_2609_17027
