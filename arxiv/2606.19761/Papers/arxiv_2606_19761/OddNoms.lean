module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.VarSubstitutions
public import Papers.arxiv_2606_19761.NomSubstitutions
public import Papers.arxiv_2606_19761.Truth

/-!
# Odd-Nominal Embedding and Sorted Nominal-List Machinery

Develops the sorted descending nominal inventory invariants (`list_noms_sorted_ge`,
`list_noms_nodup`, `list_noms_sorted_gt`, `list_noms_chain'`), descending-list utilities
(`descending`, `descending'`, `descending_equiv`, `descending_property`, `descending_ndup`), the
bulk-substitution freshness invariant (`nocc_bulk_property`, `has_nocc_bulk_property`,
`nocc_bulk_property_induction`), the odd-nominal renaming `Form.odd_noms` and its structural
characterization `Form.odd_map` (`bulk_eq_odd_map`, `odd_impl`, `odd_conj`, `odd_conj_rev`), and
the dual Kripke model translations `Model.odd_noms` and `Model.odd_noms_inv` preserving
satisfaction (`sat_odd_noms`, `sat_odd_noms'`).

## Main declarations

- `Papers.arxiv_2606_19761.Form.odd_list_noms`, `Form.odd_noms`, `Set.odd_noms`,
  `nocc_bulk_property`: odd-nominal renaming and bulk-substitution freshness invariant.
- `Papers.arxiv_2606_19761.list_noms_sorted_ge`, `list_noms_nodup`, `list_noms_sorted_gt`,
  `list_noms_chain'`: ordering and duplicate-freeness of `Form.list_noms`.
- `Papers.arxiv_2606_19761.descending`, `descending'`, `descending_equiv`,
  `descending_property`, `descending_ndup`, `has_nocc_bulk_property`,
  `nocc_bulk_property_induction`: descending nominal lists and inductive freshness.
- `Papers.arxiv_2606_19761.Form.odd_map`, `bulk_eq_odd_map`, `odd_impl`, `odd_bttm`,
  `odd_box`, `odd_bind`, `odd_conj_two`, `List.to_odd`, `List.odd_to`, `odd_conj`,
  `odd_conj_rev`: structural homomorphism laws for `Form.odd_noms`.
- `Papers.arxiv_2606_19761.Model.odd_noms`, `Model.odd_noms_inv`, `sat_odd_noms`,
  `sat_odd_noms'`: Kripke model odd-nominal translations and satisfaction equivalences.

## Source correspondence

- `lean-listings/Hybrid-Form.lean`: lines 309–339.
- `lean-listings/Hybrid-Substitutions.lean`: lines 781–857,
  988–1043, and 1073–1229.
- `lean-listings/Hybrid-Truth.lean`: lines 223–293.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section OddListDefinitions

/-- List of odd-shifted nominals `2 * i + 1` corresponding to `φ.list_noms`. -/
def Form.odd_list_noms (φ : Form TotalSet) : List (NOM TotalSet) :=
  φ.list_noms.map (fun i ↦ 2 * i + 1)

/-- Definitional expansion of `Form.odd_list_noms`. -/
lemma Form.odd_list_noms_def (φ : Form TotalSet) :
    φ.odd_list_noms = φ.list_noms.map (fun i ↦ 2 * i + 1) := rfl

/-- Formula obtained from `φ` by bulk-substituting each nominal `i` with `2 * i + 1`. -/
def Form.odd_noms (φ : Form TotalSet) : Form TotalSet :=
  φ.bulk_subst φ.odd_list_noms φ.list_noms

/-- Definitional expansion of `Form.odd_noms`. -/
lemma Form.odd_noms_def (φ : Form TotalSet) :
    φ.odd_noms = φ.bulk_subst φ.odd_list_noms φ.list_noms := rfl

/-- Image of a formula set `Γ` under the odd-nominal renaming `Form.odd_noms`. -/
def Set.odd_noms (Γ : Set (Form TotalSet)) : Set (Form TotalSet) :=
  {Form.odd_noms φ | φ ∈ Γ}

/-- Definitional expansion of `Set.odd_noms`. -/
lemma Set.odd_noms_def (Γ : Set (Form TotalSet)) :
    Set.odd_noms Γ = {Form.odd_noms φ | φ ∈ Γ} := rfl

/-- Membership characterization for `Set.odd_noms Γ`. -/
lemma mem_set_odd_noms_iff {Γ : Set (Form TotalSet)} {ψ : Form TotalSet} :
    ψ ∈ Set.odd_noms Γ ↔ ∃ φ ∈ Γ, Form.odd_noms φ = ψ := Iff.rfl

/-- Bulk-substitution freshness invariant: every replacement nominal `i = l1[n]` either is
absent from `φ` or already appeared in `l2.take n`, and does not recur in `l1.take n`. -/
def nocc_bulk_property (l1 l2 : List (NOM TotalSet)) (φ : Form TotalSet) : Prop :=
  ∀ {n : Fin l1.length} {i : NOM TotalSet},
    i = l1[n] → (i ∉ φ.list_noms ∨ i ∈ l2.take n) ∧ i ∉ l1.take n

/-- Definitional expansion of `nocc_bulk_property`. -/
lemma nocc_bulk_property_def (l1 l2 : List (NOM TotalSet)) (φ : Form TotalSet) :
    nocc_bulk_property l1 l2 φ =
      ∀ {n : Fin l1.length} {i : NOM TotalSet},
        i = l1[n] → (i ∉ φ.list_noms ∨ i ∈ l2.take n) ∧ i ∉ l1.take n := rfl

/-- Unfolding equivalence for `nocc_bulk_property`. -/
lemma nocc_bulk_property_iff {l1 l2 : List (NOM TotalSet)} {φ : Form TotalSet} :
    nocc_bulk_property l1 l2 φ ↔
      ∀ {n : Fin l1.length} {i : NOM TotalSet},
        i = l1[n] → (i ∉ φ.list_noms ∨ i ∈ l2.take n) ∧ i ∉ l1.take n := Iff.rfl

end OddListDefinitions

section SortedListNoms

/-- `φ.list_noms` is pairwise descending under `≥`. -/
theorem list_noms_sorted_ge {N : Set ℕ} {φ : Form N} : φ.list_noms.Pairwise GE.ge := by
  induction φ with
  | bttm => simp only [Form.list_noms_bttm, _root_.List.Pairwise.nil]
  | prop _ => simp only [Form.list_noms_prop, _root_.List.Pairwise.nil]
  | svar _ => simp only [Form.list_noms_svar, _root_.List.Pairwise.nil]
  | nom _ => simp only [Form.list_noms_nom, _root_.List.pairwise_singleton]
  | impl ψ χ ih1 ih2 =>
      rw [Form.list_noms_impl]
      exact _root_.List.Pairwise.sublist
        ((_root_.List.merge ψ.list_noms χ.list_noms (GE.ge · ·)).dedup_sublist)
        (_root_.List.Pairwise.merge ih1 ih2)
  | box _ ih => simp only [Form.list_noms_box]; exact ih
  | bind _ _ ih => simp only [Form.list_noms_bind]; exact ih

/-- `φ.list_noms` contains no duplicate nominals. -/
theorem list_noms_nodup {N : Set ℕ} {φ : Form N} : φ.list_noms.Nodup := by
  induction φ with
  | bttm => simp only [Form.list_noms_bttm, _root_.List.nodup_nil]
  | prop _ => simp only [Form.list_noms_prop, _root_.List.nodup_nil]
  | svar _ => simp only [Form.list_noms_svar, _root_.List.nodup_nil]
  | nom _ => simp only [Form.list_noms_nom, _root_.List.nodup_singleton]
  | impl _ _ => rw [Form.list_noms_impl]; exact _root_.List.nodup_dedup _
  | box _ ih => simp only [Form.list_noms_box]; exact ih
  | bind _ _ ih => simp only [Form.list_noms_bind]; exact ih

/-- `φ.list_noms` is pairwise strictly descending under `>`. -/
theorem list_noms_sorted_gt {N : Set ℕ} {φ : Form N} : φ.list_noms.Pairwise GT.gt := by
  have h := _root_.List.Pairwise.and (@list_noms_sorted_ge N φ) (@list_noms_nodup N φ)
  exact _root_.List.Pairwise.imp (fun {a b} hab ↦ NOM.gt_iff_ge_and_ne.mpr hab) h

/-- `φ.list_noms` forms a strictly descending chain under `>`. -/
theorem list_noms_chain' {N : Set ℕ} {φ : Form N} : φ.list_noms.IsChain GT.gt := by
  rw [_root_.List.isChain_iff_pairwise]
  exact list_noms_sorted_gt

end SortedListNoms

section DescendingLists

/-- Recursive predicate expressing that a list of nominals is strictly descending under `>`. -/
def descending {N : Set ℕ} : List (NOM N) → Prop
  | [] => True
  | h :: t => (∀ i ∈ t, h > i) ∧ descending t

/-- The empty nominal list is `descending`. -/
@[simp] theorem descending_nil {N : Set ℕ} : descending ([] : List (NOM N)) := trivial

/-- Cons clause for `descending`: head exceeds all tail elements and tail is `descending`. -/
@[simp] theorem descending_cons {N : Set ℕ} (h : NOM N) (t : List (NOM N)) :
    descending (h :: t) ↔ (∀ i ∈ t, h > i) ∧ descending t := Iff.rfl

/-- Chain-based characterization of a strictly descending nominal list. -/
def descending' {N : Set ℕ} (l : List (NOM N)) : Prop := _root_.List.IsChain GT.gt l

/-- Definitional expansion of `descending'`. -/
lemma descending'_def {N : Set ℕ} (l : List (NOM N)) :
    descending' l = _root_.List.IsChain GT.gt l := rfl

/-- Unfolding equivalence for `descending'`. -/
lemma descending'_iff {N : Set ℕ} {l : List (NOM N)} :
    descending' l ↔ _root_.List.IsChain GT.gt l := Iff.rfl

/-- `φ.list_noms` and `φ.odd_list_noms` have the same length. -/
theorem eq_len {φ : Form TotalSet} : φ.list_noms.length = φ.odd_list_noms.length := by
  simp only [Form.odd_list_noms_def, _root_.List.length_map]

/-- Each entry of `φ.odd_list_noms` equals `2 * i + 1` for the corresponding entry `i` of
`φ.list_noms`. -/
theorem odd_is_odd {φ : Form TotalSet} {n : ℕ} (h1 : n < φ.list_noms.length)
    (h2 : n < φ.odd_list_noms.length) :
    φ.odd_list_noms.get ⟨n, h2⟩ = 2 * φ.list_noms.get ⟨n, h1⟩ + 1 := by
  simp only [Form.odd_list_noms_def, _root_.List.get_eq_getElem, _root_.List.getElem_map]

/-- Recursive `descending` coincides with chain-based `descending'`. -/
theorem descending_equiv {N : Set ℕ} (l : List (NOM N)) : descending l ↔ descending' l := by
  induction l with
  | nil => simp only [descending_nil, descending'_def, _root_.List.isChain_nil]
  | cons h t ih =>
      simp only [descending_cons, ih, descending'_def, _root_.List.isChain_iff_pairwise,
        _root_.List.pairwise_cons]

/-- In a descending list, any element strictly greater than `l[pos]` lies in `l.take pos`. -/
theorem descending_property {N : Set ℕ} {l : List (NOM N)} {pos : ℕ} {i : NOM N}
    (desc : descending l) (h0 : pos < l.length) (h1 : i ∈ l) (h2 : i > l[pos]) :
    i ∈ l.take pos := by
  induction l generalizing pos with
  | nil => simp only [_root_.List.not_mem_nil] at h1
  | cons h t ih =>
      cases pos with
      | zero =>
          simp only [_root_.List.getElem_cons_zero] at h2
          simp only [_root_.List.mem_cons] at h1
          rcases h1 with rfl | ht
          · exact False.elim (Nat.lt_irrefl _ h2)
          · exact False.elim (Nat.lt_asymm h2 ((descending_cons h t |>.mp desc).1 i ht))
      | succ pos =>
          simp only [_root_.List.take_succ_cons, _root_.List.mem_cons]
          simp only [_root_.List.mem_cons] at h1
          rcases h1 with rfl | ht
          · exact Or.inl rfl
          · refine Or.inr (ih (descending_cons h t |>.mp desc).2 ?_ ht ?_)
            · simp only [_root_.List.length_cons] at h0; omega
            · simpa only [_root_.List.getElem_cons_succ] using h2

/-- In a descending list, the element `l[pos]` does not occur in the prefix `l.take pos`. -/
theorem descending_ndup {N : Set ℕ} {l : List (NOM N)} {pos : ℕ} {i : NOM N}
    (desc : descending l) (h0 : pos < l.length) (h1 : i = l[pos]) : ¬i ∈ l.take pos := by
  rw [descending_equiv, descending'_def, _root_.List.isChain_iff_pairwise,
    _root_.List.pairwise_iff_getElem] at desc
  intro habs
  rw [_root_.List.mem_iff_getElem] at habs
  obtain ⟨k, hk, hik⟩ := habs
  rw [_root_.List.length_take] at hk
  have hkpos : k < pos := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hklen : k < l.length := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
  rw [_root_.List.getElem_take] at hik
  have hgt : l[k] > l[pos] := desc k pos hklen h0 hkpos
  rw [hik, h1] at hgt
  exact Nat.lt_irrefl l[pos].letter.1 hgt

/-- The sorted nominal list `φ.list_noms` satisfies `descending`. -/
theorem descending_list_noms {φ : Form TotalSet} : descending φ.list_noms := by
  rw [descending_equiv, descending'_def]
  exact list_noms_chain'

/-- The odd-shifted nominal list `φ.odd_list_noms` satisfies `descending`. -/
theorem descending_odd_list_noms {φ : Form TotalSet} : descending φ.odd_list_noms := by
  have dln := @descending_list_noms φ
  have hiff : ∀ a b : NOM TotalSet, (2 * b + 1 < 2 * a + 1) ↔ (b < a) := by
    intro a b
    change ((b.letter : ℕ) * 2 + 1 < (a.letter : ℕ) * 2 + 1) ↔
      ((b.letter : ℕ) < (a.letter : ℕ))
    omega
  rw [descending_equiv, descending'_def, _root_.List.isChain_iff_pairwise] at dln ⊢
  rw [Form.odd_list_noms_def, _root_.List.pairwise_map]
  exact _root_.List.Pairwise.imp (fun {a b} hab ↦ (hiff a b).mpr hab) dln

/-- Every formula satisfies `nocc_bulk_property` for `φ.odd_list_noms` and `φ.list_noms`. -/
theorem has_nocc_bulk_property :
    ∀ φ : Form TotalSet, nocc_bulk_property φ.odd_list_noms φ.list_noms φ := by
  intro φ
  rw [nocc_bulk_property_iff]
  intro n i h
  rcases n with ⟨pos, lt_pos⟩
  constructor
  · by_cases c : i ∈ φ.list_noms
    · apply Or.inr
      have lt_pos_2 : pos < φ.list_noms.length := eq_len ▸ lt_pos
      have hpos : i = 2 * φ.list_noms[pos] + 1 := h.trans (odd_is_odd lt_pos_2 lt_pos)
      have hlt : φ.list_noms[pos] < i := by
        rw [hpos]
        change (φ.list_noms[pos].letter : ℕ) < (φ.list_noms[pos].letter : ℕ) * 2 + 1
        omega
      exact descending_property descending_list_noms lt_pos_2 c hlt
    · exact Or.inl c
  · exact descending_ndup descending_odd_list_noms lt_pos h

/-- Stepping along one nominal replacement preserves `nocc_bulk_property`. -/
theorem nocc_bulk_property_induction {h_new : NOM TotalSet} {t_new : List (NOM TotalSet)}
    {h_old : NOM TotalSet} {t_old : List (NOM TotalSet)} {φ : Form TotalSet} :
    nocc_bulk_property (h_new :: t_new) (h_old :: t_old) φ →
      nocc_bulk_property t_new t_old (φ[h_new // h_old]) := by
  rw [nocc_bulk_property_iff, nocc_bulk_property_iff]
  intro h n i eq_i
  let m : Fin (h_new :: t_new).length := ⟨n.val + 1, Nat.succ_lt_succ n.2⟩
  have hm : (m : ℕ) = n.val + 1 := rfl
  have hmem : i = (h_new :: t_new)[m] := eq_i
  obtain ⟨l, r⟩ := h hmem
  rw [hm] at l r
  have hr : i ≠ h_new ∧ i ∉ t_new.take n.val := by
    simpa only [_root_.List.take_succ_cons, _root_.List.mem_cons, not_or] using r
  refine ⟨?_, hr.2⟩
  simp only [_root_.List.take_succ_cons, _root_.List.mem_cons] at l
  by_cases hmem_tail : i ∈ t_old.take n.val
  · exact Or.inr hmem_tail
  · refine Or.inl fun hi ↦ ?_
    rcases list_noms_subst hi with ⟨hφ, hne⟩ | hnew
    · rcases l with hnmem | rfl | htail
      · exact hnmem hφ
      · exact hne rfl
      · exact hmem_tail htail
    · exact hr.1 hnew

end DescendingLists

section OddMapAndHomomorphisms

/-- Odd-nominal renaming on an isolated nominal atom `i` yields `2 * i + 1`. -/
theorem odd_nom {i : NOM TotalSet} : (Form.nom i).odd_noms = Form.nom (2 * i + 1) := by
  simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_nom, _root_.List.map_cons,
    _root_.List.map_nil, Form.bulk_subst_cons, nom_subst_nom_nom, ite_true,
    Form.bulk_subst_nil_left]

/-- Bulk nominal substitution distributes over implication. -/
theorem bulk_subst_impl {φ ψ : Form TotalSet} {l₁ l₂ : List (NOM TotalSet)} :
    (φ ⟶ ψ).bulk_subst l₁ l₂ = φ.bulk_subst l₁ l₂ ⟶ ψ.bulk_subst l₁ l₂ := by
  induction l₁ generalizing φ ψ l₂ with
  | nil => simp only [Form.bulk_subst_nil_left]
  | cons _ _ ih =>
      cases l₂ with
      | nil => simp only [Form.bulk_subst_nil_right]
      | cons _ _ => simp only [Form.bulk_subst_cons, nom_subst_nom_impl]; exact ih

/-- Bulk nominal substitution distributes over necessity `□`. -/
theorem bulk_subst_box {φ : Form TotalSet} {l₁ l₂ : List (NOM TotalSet)} :
    (□ φ).bulk_subst l₁ l₂ = □ (φ.bulk_subst l₁ l₂) := by
  induction l₁ generalizing φ l₂ with
  | nil => simp only [Form.bulk_subst_nil_left]
  | cons _ _ ih =>
      cases l₂ with
      | nil => simp only [Form.bulk_subst_nil_right]
      | cons _ _ => simp only [Form.bulk_subst_cons, nom_subst_nom_box]; exact ih

/-- Bulk nominal substitution distributes over universal binding `all x, _`. -/
theorem bulk_subst_bind {φ : Form TotalSet} {x : SVAR} {l₁ l₂ : List (NOM TotalSet)} :
    (all x, φ).bulk_subst l₁ l₂ = all x, (φ.bulk_subst l₁ l₂) := by
  induction l₁ generalizing φ l₂ with
  | nil => simp only [Form.bulk_subst_nil_left]
  | cons _ _ ih =>
      cases l₂ with
      | nil => simp only [Form.bulk_subst_nil_right]
      | cons _ _ => simp only [Form.bulk_subst_cons, nom_subst_nom_bind]; exact ih

/-- Structural renaming sending every nominal `i` in `φ` to `2 * i + 1`. -/
def Form.odd_map : Form TotalSet → Form TotalSet
  | .nom i => Form.nom (2 * i + 1)
  | .impl φ ψ => φ.odd_map ⟶ ψ.odd_map
  | .box φ => □ φ.odd_map
  | .bind x φ => all x, φ.odd_map
  | φ => φ

/-- `Form.odd_map` fixes `⊥`. -/
@[simp] theorem Form.odd_map_bttm : (Form.bttm : Form TotalSet).odd_map = Form.bttm := rfl
/-- `Form.odd_map` fixes propositional symbols. -/
@[simp] theorem Form.odd_map_prop (p : PROP) :
    (Form.prop p : Form TotalSet).odd_map = Form.prop p := rfl
/-- `Form.odd_map` fixes state variables. -/
@[simp] theorem Form.odd_map_svar (x : SVAR) :
    (Form.svar x : Form TotalSet).odd_map = Form.svar x := rfl
/-- `Form.odd_map` shifts nominal `i` to `2 * i + 1`. -/
@[simp] theorem Form.odd_map_nom (i : NOM TotalSet) :
    (Form.nom i).odd_map = Form.nom (2 * i + 1) := rfl
/-- `Form.odd_map` distributes over implication. -/
@[simp] theorem Form.odd_map_impl (φ ψ : Form TotalSet) :
    (φ ⟶ ψ).odd_map = (φ.odd_map ⟶ ψ.odd_map) := rfl
/-- `Form.odd_map` distributes over necessity `□`. -/
@[simp] theorem Form.odd_map_box (φ : Form TotalSet) : (□ φ).odd_map = □ φ.odd_map := rfl
/-- `Form.odd_map` distributes over universal binding `all x, _`. -/
@[simp] theorem Form.odd_map_bind (x : SVAR) (φ : Form TotalSet) :
    (all x, φ).odd_map = all x, φ.odd_map := rfl

/-- Bulk substitution fixes any formula invariant under single nominal substitutions. -/
theorem bulk_subst_const {φ : Form TotalSet} (h : ∀ (i j : NOM TotalSet), φ[i//j] = φ)
    {L₁ L₂ : List (NOM TotalSet)} : φ.bulk_subst L₁ L₂ = φ := by
  induction L₁ generalizing L₂ with
  | nil => simp only [Form.bulk_subst_nil_left]
  | cons _ _ ih =>
      cases L₂ with
      | nil => simp only [Form.bulk_subst_nil_right]
      | cons _ _ => rw [Form.bulk_subst_cons, h]; exact ih

/-- Bulk substitution on `Form.nom j` is a no-op when `j` does not occur in `L₂`. -/
theorem nom_bulk_noop {j : NOM TotalSet} {L₁ L₂ : List (NOM TotalSet)} (h : j ∉ L₂) :
    (Form.nom j).bulk_subst L₁ L₂ = Form.nom j := by
  induction L₁ generalizing L₂ with
  | nil => simp only [Form.bulk_subst_nil_left]
  | cons _ _ ih =>
      cases L₂ with
      | nil => simp only [Form.bulk_subst_nil_right]
      | cons _ _ =>
          simp only [_root_.List.mem_cons, not_or] at h
          simp only [Form.bulk_subst_cons, nom_subst_nom_nom, h.1, ite_false]
          exact ih h.2

/-- Bulk-substituting `j ↦ 2 * j + 1` along any descending list containing `i` sends `i` to
`2 * i + 1`. -/
theorem nom_bulk {i : NOM TotalSet} :
    ∀ {L : List (NOM TotalSet)}, i ∈ L → descending L →
      (Form.nom i).bulk_subst (L.map (fun j ↦ 2 * j + 1)) L = Form.nom (2 * i + 1) := by
  intro L
  induction L with
  | nil => intro hmem _; simp only [_root_.List.not_mem_nil] at hmem
  | cons o os ih =>
      intro hmem hdesc
      rw [_root_.List.map_cons]
      by_cases hio : i = o
      · subst hio
        have hnotin : (2 * i + 1) ∉ os := by
          intro habs
          have h : i > 2 * i + 1 := (descending_cons i os |>.mp hdesc).1 _ habs
          change ((i.letter : ℕ) * 2 + 1 < (i.letter : ℕ)) at h
          omega
        simp only [Form.bulk_subst_cons, nom_subst_nom_nom, ite_true]
        exact nom_bulk_noop hnotin
      · have hios : i ∈ os := (_root_.List.mem_cons.mp hmem).resolve_left hio
        simp only [Form.bulk_subst_cons, nom_subst_nom_nom, hio, ite_false]
        exact ih hios (descending_cons o os |>.mp hdesc).2

/-- Bulk-substituting `j ↦ 2 * j + 1` along any descending superlist of `φ.list_noms` agrees with
`φ.odd_map`. -/
theorem bulk_eq_odd_map {L : List (NOM TotalSet)} (hdesc : descending L) :
    ∀ φ : Form TotalSet, (∀ i ∈ φ.list_noms, i ∈ L) →
      φ.bulk_subst (L.map (fun j ↦ 2 * j + 1)) L = φ.odd_map := by
  intro φ
  induction φ with
  | bttm =>
      intro _
      exact bulk_subst_const (fun i j ↦ nom_subst_nom_bttm i j)
  | prop p =>
      intro _
      exact bulk_subst_const (fun i j ↦ nom_subst_nom_prop p i j)
  | svar x =>
      intro _
      exact bulk_subst_const (fun i j ↦ nom_subst_nom_svar x i j)
  | nom i =>
      intro hsub
      exact nom_bulk (hsub i (by simp only [Form.list_noms_nom, _root_.List.mem_singleton])) hdesc
  | impl φ ψ ihφ ihψ =>
      intro hsub
      simp only [Form.odd_map_impl]
      have mφ : ∀ i ∈ φ.list_noms, i ∈ L := fun i hi ↦ hsub i <| occurs_list_noms.mp
        (by simp only [nom_occurs_impl, occurs_list_noms.mpr hi, Bool.true_or])
      have mψ : ∀ i ∈ ψ.list_noms, i ∈ L := fun i hi ↦ hsub i <| occurs_list_noms.mp
        (by simp only [nom_occurs_impl, occurs_list_noms.mpr hi, Bool.or_true])
      rw [bulk_subst_impl, ihφ mφ, ihψ mψ]
  | box φ ih =>
      intro hsub
      simp only [Form.odd_map_box, Form.list_noms_box] at hsub ⊢
      rw [bulk_subst_box, ih hsub]
  | bind x φ ih =>
      intro hsub
      simp only [Form.odd_map_bind, Form.list_noms_bind] at hsub ⊢
      rw [bulk_subst_bind, ih hsub]

/-- Bulk substitution on `φ` using `(φ ⟶ ψ).list_noms` agrees with using `φ.list_noms`. -/
theorem list_noms_impl_r {φ ψ : Form TotalSet} :
    φ.bulk_subst φ.odd_list_noms φ.list_noms =
      φ.bulk_subst (φ ⟶ ψ).odd_list_noms (φ ⟶ ψ).list_noms := by
  simp only [Form.odd_list_noms_def]
  rw [bulk_eq_odd_map (@descending_list_noms φ) φ (fun _ hi ↦ hi),
    bulk_eq_odd_map (@descending_list_noms (φ ⟶ ψ)) φ
      (fun i hi ↦ occurs_list_noms.mp
        (by simp only [nom_occurs_impl, occurs_list_noms.mpr hi, Bool.true_or]))]

/-- Bulk substitution on `φ` using `(ψ ⟶ φ).list_noms` agrees with using `φ.list_noms`. -/
theorem list_noms_impl_l {φ ψ : Form TotalSet} :
    φ.bulk_subst φ.odd_list_noms φ.list_noms =
      φ.bulk_subst (ψ ⟶ φ).odd_list_noms (ψ ⟶ φ).list_noms := by
  simp only [Form.odd_list_noms_def]
  rw [bulk_eq_odd_map (@descending_list_noms φ) φ (fun _ hi ↦ hi),
    bulk_eq_odd_map (@descending_list_noms (ψ ⟶ φ)) φ
      (fun i hi ↦ occurs_list_noms.mp
        (by simp only [nom_occurs_impl, occurs_list_noms.mpr hi, Bool.or_true]))]

/-- `Form.odd_noms` distributes over implication. -/
theorem odd_impl {φ ψ : Form TotalSet} : (φ ⟶ ψ).odd_noms = φ.odd_noms ⟶ ψ.odd_noms := by
  rw [Form.odd_noms_def, Form.odd_noms_def, Form.odd_noms_def]
  conv => rhs; rw [@list_noms_impl_r φ ψ, @list_noms_impl_l ψ φ]
  rw [bulk_subst_impl]

/-- `Form.odd_noms` fixes `⊥`. -/
theorem odd_bttm : (Form.bttm : Form TotalSet).odd_noms = Form.bttm := by
  simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_bttm, _root_.List.map_nil,
    Form.bulk_subst_nil_left]

/-- `Form.odd_noms` distributes over necessity `□`. -/
theorem odd_box {φ : Form TotalSet} : (□ φ).odd_noms = □ φ.odd_noms := by
  rw [Form.odd_noms_def, Form.odd_noms_def, Form.odd_list_noms_def, Form.odd_list_noms_def,
    Form.list_noms_box, bulk_subst_box]

/-- `Form.odd_noms` distributes over universal binding `all x, _`. -/
theorem odd_bind {x : SVAR} {φ : Form TotalSet} : (all x, φ).odd_noms = all x, φ.odd_noms := by
  rw [Form.odd_noms_def, Form.odd_noms_def, Form.odd_list_noms_def, Form.odd_list_noms_def,
    Form.list_noms_bind, bulk_subst_bind]

/-- `Form.odd_noms` distributes over binary conjunction `φ ⋀ ψ`. -/
theorem odd_conj_two {φ ψ : Form TotalSet} : (φ ⋀ ψ).odd_noms = φ.odd_noms ⋀ ψ.odd_noms := by
  simp only [Form.conj_def, Form.neg_def, odd_impl, odd_bttm]

/-- Map a list of formulas in `Γ` to the corresponding list in `Set.odd_noms Γ`. -/
def List.to_odd {Γ : Set (Form TotalSet)} : List Γ → List (Set.odd_noms Γ)
  | [] => []
  | h :: t => ⟨h.val.odd_noms, ⟨h.val, h.2, rfl⟩⟩ :: List.to_odd t

/-- Empty-list clause for `List.to_odd`. -/
@[simp] theorem List.to_odd_nil {Γ : Set (Form TotalSet)} :
    List.to_odd ([] : List Γ) = [] := rfl
/-- Cons clause for `List.to_odd`. -/
@[simp] theorem List.to_odd_cons {Γ : Set (Form TotalSet)} (h : Γ) (t : List Γ) :
    List.to_odd (h :: t) = ⟨h.val.odd_noms, ⟨h.val, h.2, rfl⟩⟩ :: List.to_odd t := rfl

/-- Map a list of formulas in `Set.odd_noms Γ` back to a list of preimages in `Γ`. -/
noncomputable def List.odd_to {Γ : Set (Form TotalSet)} : List (Set.odd_noms Γ) → List Γ
  | [] => []
  | h :: t => ⟨h.2.choose, h.2.choose_spec.1⟩ :: List.odd_to t

/-- Empty-list clause for `List.odd_to`. -/
@[simp] theorem List.odd_to_nil {Γ : Set (Form TotalSet)} :
    List.odd_to ([] : List (Set.odd_noms Γ)) = [] := rfl
/-- Cons clause for `List.odd_to`. -/
@[simp] theorem List.odd_to_cons {Γ : Set (Form TotalSet)}
    (h : Set.odd_noms Γ) (t : List (Set.odd_noms Γ)) :
    List.odd_to (h :: t) = ⟨h.2.choose, h.2.choose_spec.1⟩ :: List.odd_to t := rfl

/-- `Form.odd_noms` maps a finite conjunction from `Γ` to the conjunction of `List.to_odd L`. -/
theorem odd_conj (Γ : Set (Form TotalSet)) (L : List Γ) :
    (conjunction Γ L).odd_noms = conjunction (Set.odd_noms Γ) (List.to_odd L) := by
  induction L with
  | nil => simp only [conjunction_nil, List.to_odd_nil, odd_impl, odd_bttm]
  | cons head tail ih =>
      rw [conjunction_cons, List.to_odd_cons, conjunction_cons, odd_conj_two, ih]

/-- `Form.odd_noms` maps the conjunction of `List.odd_to L'` back to the conjunction of `L'`. -/
theorem odd_conj_rev (Γ : Set (Form TotalSet)) (L' : List (Set.odd_noms Γ)) :
    (conjunction Γ (List.odd_to L')).odd_noms = conjunction (Set.odd_noms Γ) L' := by
  induction L' with
  | nil => simp only [List.odd_to_nil, conjunction_nil, odd_impl, odd_bttm]
  | cons head tail ih =>
      rw [List.odd_to_cons, conjunction_cons, conjunction_cons, odd_conj_two, ih,
        head.2.choose_spec.2]

end OddMapAndHomomorphisms

section ModelOddNoms

private lemma odd_prop (p : PROP) :
    (Form.prop p : Form TotalSet).odd_noms = Form.prop p := by
  simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_prop, _root_.List.map_nil,
    Form.bulk_subst_nil_left]

private lemma odd_svar (x : SVAR) :
    (Form.svar x : Form TotalSet).odd_noms = Form.svar x := by
  simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_svar, _root_.List.map_nil,
    Form.bulk_subst_nil_left]

/-- Kripke model obtained by decoding odd-numbered nominals `i` via `(i - 1) / 2`. -/
@[reducible]
def Model.odd_noms (M : Model TotalSet) : Model TotalSet where
  W := M.W
  R := M.R
  Vₚ := M.Vₚ
  Vₙ := fun i ↦ M.Vₙ ((i - 1) / 2)

/-- World universe of `M.odd_noms`. -/
@[simp] theorem Model.odd_noms_W (M : Model TotalSet) : M.odd_noms.W = M.W := rfl
/-- Accessibility relation of `M.odd_noms`. -/
@[simp] theorem Model.odd_noms_R (M : Model TotalSet) : M.odd_noms.R = M.R := rfl
/-- Propositional valuation of `M.odd_noms`. -/
@[simp] theorem Model.odd_noms_Vp (M : Model TotalSet) : M.odd_noms.Vₚ = M.Vₚ := rfl
/-- Nominal valuation of `M.odd_noms`. -/
@[simp] theorem Model.odd_noms_Vn (M : Model TotalSet) (i : NOM TotalSet) :
    M.odd_noms.Vₙ i = M.Vₙ ((i - 1) / 2) := rfl

/-- Kripke model obtained by encoding nominals `i` via `2 * i + 1`. -/
@[reducible]
def Model.odd_noms_inv (M : Model TotalSet) : Model TotalSet where
  W := M.W
  R := M.R
  Vₚ := M.Vₚ
  Vₙ := fun i ↦ M.Vₙ (2 * i + 1)

/-- World universe of `M.odd_noms_inv`. -/
@[simp] theorem Model.odd_noms_inv_W (M : Model TotalSet) : M.odd_noms_inv.W = M.W := rfl
/-- Accessibility relation of `M.odd_noms_inv`. -/
@[simp] theorem Model.odd_noms_inv_R (M : Model TotalSet) : M.odd_noms_inv.R = M.R := rfl
/-- Propositional valuation of `M.odd_noms_inv`. -/
@[simp] theorem Model.odd_noms_inv_Vp (M : Model TotalSet) : M.odd_noms_inv.Vₚ = M.Vₚ := rfl
/-- Nominal valuation of `M.odd_noms_inv`. -/
@[simp] theorem Model.odd_noms_inv_Vn (M : Model TotalSet) (i : NOM TotalSet) :
    M.odd_noms_inv.Vₙ i = M.Vₙ (2 * i + 1) := rfl

/-- Satisfaction of `φ` in `M` coincides with satisfaction of `φ.odd_noms` in `M.odd_noms`. -/
theorem sat_odd_noms {φ : Form TotalSet} {M : Model TotalSet} {s : M.W} {g : I M.W} :
    ((M, s, g) ⊨ φ) ↔ ((M.odd_noms, s, g) ⊨ φ.odd_noms) := by
  induction φ generalizing s g with
  | bttm => simp only [odd_bttm, Sat_bttm]
  | prop p => simp only [odd_prop, Sat_prop]
  | svar x => simp only [odd_svar, Sat_svar]
  | nom i =>
      have h : ((2 * i + 1 - 1) / 2 : NOM TotalSet) = i := by
        rw [NOM_eq, Subtype.ext_iff]
        change ((i.letter : ℕ) * 2 + 1 - 1) / 2 = (i.letter : ℕ)
        omega
      simp only [odd_nom, Sat_nom, h]
  | impl _ _ ih1 ih2 => rw [odd_impl, Sat_impl, Sat_impl, ih1, ih2]
  | box _ ih =>
      rw [odd_box, Sat_box, Sat_box]
      exact ⟨fun h1 s' h2 ↦ ih.mp (h1 s' h2), fun h1 s' h2 ↦ ih.mpr (h1 s' h2)⟩
  | bind _ _ ih =>
      rw [odd_bind, Sat_bind, Sat_bind]
      exact ⟨fun h1 g' h2 ↦ ih.mp (h1 g' h2), fun h1 g' h2 ↦ ih.mpr (h1 g' h2)⟩

/-- Satisfaction of `φ.odd_noms` in `M` coincides with satisfaction of `φ` in `M.odd_noms_inv`. -/
theorem sat_odd_noms' {φ : Form TotalSet} {M : Model TotalSet} {s : M.W} {g : I M.W} :
    ((M, s, g) ⊨ φ.odd_noms) ↔ ((M.odd_noms_inv, s, g) ⊨ φ) := by
  induction φ generalizing s g with
  | bttm => simp only [odd_bttm, Sat_bttm]
  | prop p => simp only [odd_prop, Sat_prop]
  | svar x => simp only [odd_svar, Sat_svar]
  | nom _ => simp only [odd_nom, Sat_nom]
  | impl _ _ ih1 ih2 => rw [odd_impl, Sat_impl, Sat_impl, ih1, ih2]
  | box _ ih =>
      rw [odd_box, Sat_box, Sat_box]
      exact ⟨fun h1 s' h2 ↦ ih.mp (h1 s' h2), fun h1 s' h2 ↦ ih.mpr (h1 s' h2)⟩
  | bind _ _ ih =>
      rw [odd_bind, Sat_bind, Sat_bind]
      exact ⟨fun h1 g' h2 ↦ ih.mp (h1 g' h2), fun h1 g' h2 ↦ ih.mpr (h1 g' h2)⟩

end ModelOddNoms

end Papers.arxiv_2606_19761
