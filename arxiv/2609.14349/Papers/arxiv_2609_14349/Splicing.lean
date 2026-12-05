module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.FiniteBases
public import Papers.arxiv_2609_14349.EndpointGraph

/-!
# Endpoint-Graph Splicing Lemma and Zero-Derivation Criterion

This module formalizes the three-step Splicing Lemma (`\label{lem:splicing}`) and the finite
zero-derivation criterion (`\label{cor:zero-derived}`) in the expanded signature `(+, *, 0)`
(`aiZeroLang`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `NoBoundaryConflict`, `noBoundaryConflict_def`, `noBoundaryConflict_iff`,
  `noBoundaryConflict_iff_tail`, `noBoundaryConflict_iff_wrapList`,
  `derives_basisC_zero_of_not_noBoundaryConflict`: absence of first/non-first and last/non-last
  variable conflicts and immediate `0`-reduction from `(L)` and `(E)` when a conflict exists.
- `endpointSource_ne_endpointSink_of_noBoundaryConflict`,
  `isEmpty_hom_to_endpointSource_of_noBoundaryConflict`,
  `isEmpty_hom_from_endpointSink_of_noBoundaryConflict`,
  `exists_head_eq_of_endpointLeft_eq_source`, `exists_last_eq_of_endpointRight_eq_sink`:
  Step 1 boundary isolation of `s` and `t` under `NoBoundaryConflict P`.
- `derives_basisC_poly_absorb_cut_eq`: Step 2 internal-vertex cut splicing via
  `Relation.EqvGen.rec` on `EndpointGenRel P` using `(M)` and `(R)`.
- `derives_basisC_poly_absorb_of_stWalk`, `derives_basisC_zero_or_forall_stWalk_absorb`:
  Step 3 Splicing Lemma (`\label{lem:splicing}`).
- `derives_basisFin_zero_of_satisfies_zero`: Corollary 3.5 (`\label{cor:zero-derived}`), deriving
  `P ≈ 0` in `basisFin m` whenever `IntervalSemiringFin m` satisfies `P ≈ 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`, Section 3.2):
- `\label{lem:splicing}` (Lemma 3.4, Steps 1–3): `NoBoundaryConflict` through
  `derives_basisC_zero_or_forall_stWalk_absorb`.
- `\label{cor:zero-derived}` (Corollary 3.5): `derives_basisFin_zero_of_satisfies_zero`.
-/

public section

namespace Papers.arxiv_2609_14349

universe u

open _root_.Quiver FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Boundary Conflicts and Step 1 Boundary Isolation -/

section BoundaryConflicts

private lemma exists_wrapList_of_mem_toList {α : Type*} {w : FreeSemigroup α} {x : α}
    (hx : x ∈ w.toList) : ∃ l r : List α, w = FreeSemigroup.wrapList l (.of x) r := by
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hx
  exact ⟨l, r, FreeSemigroup.toList_injective (by simp [hlr])⟩

private lemma exists_mul_of_mem_tail {α : Type*} {w : FreeSemigroup α} {x : α} (hx : x ∈ w.tail) :
    ∃ u v : FreeSemigroup α, u * v = w ∧ v.head = x := by
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hx
  refine ⟨FreeSemigroup.ofList (w.head :: l) (List.cons_ne_nil _ _),
    FreeSemigroup.ofList (x :: r) (List.cons_ne_nil _ _), ?_, rfl⟩
  refine FreeSemigroup.toList_injective ?_
  rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList, FreeSemigroup.toList_ofList,
    FreeSemigroup.toList_def, List.cons_append, ← hlr]

private lemma mem_tail_of_mul {α : Type*} {u v w : FreeSemigroup α} {x : α} (huv : u * v = w)
    (hv : v.head = x) : x ∈ w.tail := by
  subst huv hv
  have htl : (u * v).tail = u.tail ++ v.head :: v.tail := rfl
  rw [htl]; simp

private lemma exists_mul_of_mem_dropLast {α : Type*} {w : FreeSemigroup α} {x : α}
    (hx : x ∈ w.toList.dropLast) : ∃ u v : FreeSemigroup α, u * v = w ∧ u.last = x := by
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hx
  have hdrop := List.dropLast_append_getLast w.toList_ne_nil
  rw [hlr, ← FreeSemigroup.last_def] at hdrop
  refine ⟨FreeSemigroup.ofList (l ++ [x]) (by simp),
    FreeSemigroup.ofList (r ++ [w.last]) (by simp), ?_, ?_⟩
  · refine FreeSemigroup.toList_injective ?_
    rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList,
      FreeSemigroup.toList_ofList, ← hdrop]
    simp [List.append_assoc]
  · simp [FreeSemigroup.last_def]

private lemma mem_dropLast_of_mul {α : Type*} {u v w : FreeSemigroup α} {x : α} (huv : u * v = w)
    (hu : u.last = x) : x ∈ w.toList.dropLast := by
  subst huv hu
  rw [FreeSemigroup.toList_mul, List.dropLast_append_of_ne_nil v.toList_ne_nil, List.mem_append]
  exact Or.inl (FreeSemigroup.last_def u ▸ List.getLast_mem u.toList_ne_nil)

private lemma eq_appendList_of_head_eq {α : Type*} {w : FreeSemigroup α} {x : α}
    (h : w.head = x) : w = FreeSemigroup.appendList (.of x) w.tail := by
  refine FreeSemigroup.toList_injective ?_
  rw [FreeSemigroup.toList_appendList, FreeSemigroup.toList_of, FreeSemigroup.toList_def, h]; rfl

private lemma eq_prependList_of_last_eq {α : Type*} {w : FreeSemigroup α} {x : α}
    (h : w.last = x) : w = FreeSemigroup.prependList w.toList.dropLast (.of x) := by
  have hdrop := List.dropLast_append_getLast w.toList_ne_nil
  rw [← FreeSemigroup.last_def, h] at hdrop
  refine FreeSemigroup.toList_injective ?_
  rw [FreeSemigroup.toList_prependList, FreeSemigroup.toList_of, hdrop]

private lemma mul_eq_wrapList_head {α : Type*} (u : FreeSemigroup α) {v : FreeSemigroup α} {x : α}
    (hv : v.head = x) : u * v = FreeSemigroup.wrapList u.toList (.of x) v.tail := by
  refine FreeSemigroup.toList_injective ?_
  rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_wrapList, FreeSemigroup.toList_of,
    FreeSemigroup.toList_def v, hv]; simp

private lemma mul_eq_wrapList_last {α : Type*} {u : FreeSemigroup α} (v : FreeSemigroup α) {x : α}
    (hu : u.last = x) : u * v = FreeSemigroup.wrapList u.toList.dropLast (.of x) v.toList := by
  have hdrop := List.dropLast_append_getLast u.toList_ne_nil
  rw [← FreeSemigroup.last_def, hu] at hdrop
  refine FreeSemigroup.toList_injective ?_
  rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_wrapList, FreeSemigroup.toList_of,
    ← hdrop, List.append_assoc]; simp

/-- Absence of left (`xu, vxz`) and right (`ux, vxz`) boundary variable conflicts in `P`. -/
def NoBoundaryConflict {α : Type*} (P : Finset (FreeSemigroup α)) : Prop :=
  (∀ w₁ ∈ P, ∀ u v : FreeSemigroup α, u * v ∈ P → w₁.head ≠ v.head) ∧
  (∀ w₁ ∈ P, ∀ u v : FreeSemigroup α, u * v ∈ P → w₁.last ≠ u.last)

/-- Definitional equation for `NoBoundaryConflict P`. -/
theorem noBoundaryConflict_def {α : Type*} (P : Finset (FreeSemigroup α)) :
    NoBoundaryConflict P =
      ((∀ w₁ ∈ P, ∀ u v : FreeSemigroup α, u * v ∈ P → w₁.head ≠ v.head) ∧
       (∀ w₁ ∈ P, ∀ u v : FreeSemigroup α, u * v ∈ P → w₁.last ≠ u.last)) := (rfl)

/-- Disjointness characterization of `NoBoundaryConflict P` for first/non-first and last/non-last
occurrences of variables in `P`. -/
theorem noBoundaryConflict_iff {α : Type*} (P : Finset (FreeSemigroup α)) :
    NoBoundaryConflict P ↔
      (∀ x : α, ¬ ((∃ w ∈ P, w.head = x) ∧ (∃ u v : FreeSemigroup α, u * v ∈ P ∧ v.head = x))) ∧
      (∀ x : α, ¬ ((∃ w ∈ P, w.last = x) ∧
        (∃ u v : FreeSemigroup α, u * v ∈ P ∧ u.last = x))) := by
  rw [noBoundaryConflict_def]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨fun _ ⟨⟨w₁, hw₁, hh⟩, ⟨u, v, huv, hvh⟩⟩ ↦ hL w₁ hw₁ u v huv (hh.trans hvh.symm),
      fun _ ⟨⟨w₁, hw₁, hl⟩, ⟨u, v, huv, hul⟩⟩ ↦ hR w₁ hw₁ u v huv (hl.trans hul.symm)⟩
  · rintro ⟨hL, hR⟩
    exact ⟨fun w₁ hw₁ u v huv h ↦ hL w₁.head ⟨⟨w₁, hw₁, rfl⟩, ⟨u, v, huv, h.symm⟩⟩,
      fun w₁ hw₁ u v huv h ↦ hR w₁.last ⟨⟨w₁, hw₁, rfl⟩, ⟨u, v, huv, h.symm⟩⟩⟩

/-- Tail/dropLast characterization of `NoBoundaryConflict P`. -/
theorem noBoundaryConflict_iff_tail {α : Type*} (P : Finset (FreeSemigroup α)) :
    NoBoundaryConflict P ↔
      (∀ x : α, ¬ ((∃ w ∈ P, w.head = x) ∧ (∃ w ∈ P, x ∈ w.tail))) ∧
      (∀ x : α, ¬ ((∃ w ∈ P, w.last = x) ∧ (∃ w ∈ P, x ∈ w.toList.dropLast))) := by
  rw [noBoundaryConflict_iff]
  refine and_congr (forall_congr' fun x ↦ not_congr (and_congr_right fun _ ↦ ?_))
    (forall_congr' fun x ↦ not_congr (and_congr_right fun _ ↦ ?_))
  · constructor
    · rintro ⟨u, v, huv, hv⟩; exact ⟨u * v, huv, mem_tail_of_mul rfl hv⟩
    · rintro ⟨w, hw, hx⟩
      obtain ⟨u, v, rfl, hv⟩ := exists_mul_of_mem_tail hx; exact ⟨u, v, hw, hv⟩
  · constructor
    · rintro ⟨u, v, huv, hu⟩; exact ⟨u * v, huv, mem_dropLast_of_mul rfl hu⟩
    · rintro ⟨w, hw, hx⟩
      obtain ⟨u, v, rfl, hu⟩ := exists_mul_of_mem_dropLast hx; exact ⟨u, v, hw, hu⟩

/-- List-context characterization of `NoBoundaryConflict P` matching `(L)` and `(E)`. -/
theorem noBoundaryConflict_iff_wrapList {α : Type*} (P : Finset (FreeSemigroup α)) :
    NoBoundaryConflict P ↔
      (∀ (x : α) (u : List α) (v : FreeSemigroup α) (z : List α),
        FreeSemigroup.appendList (.of x) u ∈ P →
        FreeSemigroup.wrapList v.toList (.of x) z ∈ P → False) ∧
      (∀ (x : α) (u v : List α) (z : FreeSemigroup α),
        FreeSemigroup.prependList u (.of x) ∈ P →
        FreeSemigroup.wrapList v (.of x) z.toList ∈ P → False) := by
  rw [noBoundaryConflict_def]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun x u v z h₁ h₂ ↦ ?_, fun x u v z h₁ h₂ ↦ ?_⟩
    · let z' := FreeSemigroup.ofList (x :: z) (List.cons_ne_nil _ _)
      have hz' : v * z' = FreeSemigroup.wrapList v.toList (.of x) z :=
        FreeSemigroup.toList_injective (by simp [z'])
      exact hL _ h₁ v z' (hz'.symm ▸ h₂) rfl
    · let v' := FreeSemigroup.ofList (v ++ [x]) (by simp)
      have hv' : v' * z = FreeSemigroup.wrapList v (.of x) z.toList :=
        FreeSemigroup.toList_injective (by simp [v', List.append_assoc])
      exact hR _ h₁ v' z (hv'.symm ▸ h₂) (by simp [v', FreeSemigroup.last_def])
  · rintro ⟨hL, hR⟩
    refine ⟨fun w₁ hw₁ u v huv h ↦ ?_, fun w₁ hw₁ u v huv h ↦ ?_⟩
    · rw [eq_appendList_of_head_eq h] at hw₁
      rw [mul_eq_wrapList_head u rfl] at huv
      exact hL v.head w₁.tail u v.tail hw₁ huv
    · rw [eq_prependList_of_last_eq h] at hw₁
      rw [mul_eq_wrapList_last v rfl] at huv
      exact hR u.last w₁.toList.dropLast u.toList.dropLast v hw₁ huv

/-- If `P` has a boundary conflict, `(L)` or `(E)` derives `P ≈ 0` in `basisC`. -/
theorem derives_basisC_zero_of_not_noBoundaryConflict {α : Type u} {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) (h : ¬ NoBoundaryConflict P) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP) zeroTerm := by
  classical
  rw [noBoundaryConflict_def, not_and_or] at h
  rcases h with hL | hR
  · push Not at hL
    obtain ⟨w₁, hw₁, u, v, huv, hhd⟩ := hL
    have hw₁' : w₁ = FreeSemigroup.appendList (.of v.head) w₁.tail := eq_appendList_of_head_eq hhd
    have huv' : u * v = FreeSemigroup.wrapList u.toList (.of v.head) v.tail :=
      mul_eq_wrapList_head u rfl
    have hconf := derives_basisC_conflict_L v.head w₁.tail u v.tail
    rw [← hw₁', ← huv'] at hconf
    exact derives_polyZeroTerm_zero_of_pair_zero coe_aiZeroAiAxioms_subset_basisC
      coe_zeroLaws_subset_basisC hP hw₁ huv hconf
  · push Not at hR
    obtain ⟨w₁, hw₁, u, v, huv, hlt⟩ := hR
    have hw₁' : w₁ = FreeSemigroup.prependList w₁.toList.dropLast (.of u.last) :=
      eq_prependList_of_last_eq hlt
    have huv' : u * v = FreeSemigroup.wrapList u.toList.dropLast (.of u.last) v.toList :=
      mul_eq_wrapList_last v rfl
    have hconf := derives_basisC_conflict_E u.last w₁.toList.dropLast u.toList.dropLast v
    rw [← hw₁', ← huv'] at hconf
    exact derives_polyZeroTerm_zero_of_pair_zero coe_aiZeroAiAxioms_subset_basisC
      coe_zeroLaws_subset_basisC hP hw₁ huv hconf

private def IsSourceSide {α : Type*} [DecidableEq α] (P : Finset (FreeSemigroup α)) :
    EndpointSym P → Prop
  | .source => True
  | .sink => False
  | .left x => ∃ w ∈ P, w.head = x.1
  | .right _ => False

private def IsSinkSide {α : Type*} [DecidableEq α] (P : Finset (FreeSemigroup α)) :
    EndpointSym P → Prop
  | .source => False
  | .sink => True
  | .left _ => False
  | .right x => ∃ w ∈ P, w.last = x.1

private lemma isSourceSide_iff_of_eqvGen {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) {a b : EndpointSym P}
    (h : Relation.EqvGen (EndpointGenRel P) a b) : IsSourceSide P a ↔ IsSourceSide P b := by
  induction h with
  | rel _ _ hrel =>
    cases hrel with
    | head_source hw => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨_, hw, rfl⟩⟩
    | mul_adj huv =>
      exact ⟨False.elim, fun ⟨w₁, hw₁, hh⟩ ↦ (hnbc.1 w₁ hw₁ _ _ huv hh).elim⟩
    | last_sink _ => exact Iff.rfl
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma isSinkSide_iff_of_eqvGen {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) {a b : EndpointSym P}
    (h : Relation.EqvGen (EndpointGenRel P) a b) : IsSinkSide P a ↔ IsSinkSide P b := by
  induction h with
  | rel _ _ hrel =>
    cases hrel with
    | head_source _ => exact Iff.rfl
    | mul_adj huv =>
      exact ⟨fun ⟨w₁, hw₁, hl⟩ ↦ (hnbc.2 w₁ hw₁ _ _ huv hl).elim, False.elim⟩
    | last_sink hw => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨_, hw, rfl⟩⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Step 1: Under `NoBoundaryConflict P`, the distinguished source `s` and sink `t` are
distinct. -/
theorem endpointSource_ne_endpointSink_of_noBoundaryConflict {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) :
    endpointSource P ≠ endpointSink P := by
  intro h
  rw [endpointSource_def, endpointSink_def, endpointMk_eq_iff] at h
  exact (isSourceSide_iff_of_eqvGen hnbc h).mp trivial

/-- Step 1: Under `NoBoundaryConflict P`, no edge enters `endpointSource P`. -/
theorem isEmpty_hom_to_endpointSource_of_noBoundaryConflict {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) (u : EndpointGraph P) :
    IsEmpty (u ⟶ endpointSource P) := by
  refine ⟨fun e ↦ ?_⟩
  rcases e with ⟨x, _, hright⟩
  rw [endpointRight_def, endpointSource_def, endpointMk_eq_iff] at hright
  exact (isSourceSide_iff_of_eqvGen hnbc hright).mpr trivial

/-- Step 1: Under `NoBoundaryConflict P`, no edge leaves `endpointSink P`. -/
theorem isEmpty_hom_from_endpointSink_of_noBoundaryConflict {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) (v : EndpointGraph P) :
    IsEmpty (endpointSink P ⟶ v) := by
  refine ⟨fun e ↦ ?_⟩
  rcases e with ⟨x, hleft, _⟩
  rw [endpointLeft_def, endpointSink_def, endpointMk_eq_iff] at hleft
  exact (isSinkSide_iff_of_eqvGen hnbc hleft).mpr trivial

/-- Step 1: Every variable with `\lambda_x = s` under `NoBoundaryConflict P` occurs first in some
monomial of `P`. -/
theorem exists_head_eq_of_endpointLeft_eq_source {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) {x : α} (hx : x ∈ suppVars P)
    (hs : endpointLeft P x hx = endpointSource P) : ∃ w ∈ P, w.head = x := by
  rw [endpointLeft_def, endpointSource_def, endpointMk_eq_iff] at hs
  exact (isSourceSide_iff_of_eqvGen hnbc hs).mpr trivial

/-- Step 1: Every variable with `\rho_x = t` under `NoBoundaryConflict P` occurs last in some
monomial of `P`. -/
theorem exists_last_eq_of_endpointRight_eq_sink {α : Type*} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hnbc : NoBoundaryConflict P) {x : α} (hx : x ∈ suppVars P)
    (ht : endpointRight P x hx = endpointSink P) : ∃ w ∈ P, w.last = x := by
  rw [endpointRight_def, endpointSink_def, endpointMk_eq_iff] at ht
  exact (isSinkSide_iff_of_eqvGen hnbc ht).mpr trivial

end BoundaryConflicts

/-! ### 2. Step 2: Internal-Vertex Cut Splicing via `(M)` and `(R)` -/

section InternalCutSplicing

private def IsCutAt {α : Type*} [DecidableEq α] (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (s : EndpointSym P) (A B : FreeSemigroup α) : Prop :=
  match s with
  | .source => False
  | .sink => False
  | .left x => B.head = x.1 ∧
      Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
        (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A * B)))
  | .right x => A.last = x.1 ∧
      Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
        (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A * B)))

private lemma isCutAt_derives {α : Type*} [DecidableEq α] {P : Finset (FreeSemigroup α)}
    {hP : P.Nonempty} {s : EndpointSym P} {A B : FreeSemigroup α} (hc : IsCutAt P hP s A B) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A * B))) := by
  cases s with
  | source | sink => exact hc.elim
  | left _ | right _ => exact hc.2

private lemma exists_isCutAt_of_ne_source_ne_sink {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (s : EndpointSym P)
    (hs : endpointMk P s ≠ endpointSource P) (ht : endpointMk P s ≠ endpointSink P) :
    ∃ A B : FreeSemigroup α, IsCutAt P hP s A B := by
  cases s with
  | source => exact absurd (endpointMk_source P) hs
  | sink => exact absurd (endpointMk_sink P) ht
  | left x =>
    obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp x.2
    obtain ⟨l, r, hw_eq⟩ := exists_wrapList_of_mem_toList (FreeSemigroup.mem_vars.mp hxw)
    rcases l with _ | ⟨a, l'⟩
    · have hwh : w.head = x.1 := by
        have htl := congrArg FreeSemigroup.toList hw_eq
        rw [FreeSemigroup.toList_wrapList, FreeSemigroup.toList_of, List.nil_append,
          List.singleton_append, FreeSemigroup.toList_def] at htl
        exact (List.cons.inj htl).1
      have hsrc : endpointMk P (.left x) = endpointSource P := by
        rw [endpointMk_left]
        exact (endpointLeft_congr hwh.symm x.2 (head_mem_suppVars hw)).trans
          (endpointLeft_head_eq_source hw)
      exact absurd hsrc hs
    · refine ⟨FreeSemigroup.ofList (a :: l') (List.cons_ne_nil _ _),
        FreeSemigroup.ofList (x.1 :: r) (List.cons_ne_nil _ _), rfl, ?_⟩
      have hmul : FreeSemigroup.ofList (a :: l') (List.cons_ne_nil _ _) *
          FreeSemigroup.ofList (x.1 :: r) (List.cons_ne_nil _ _) = w :=
        FreeSemigroup.toList_injective (by simp [hw_eq])
      rw [hmul]
      exact (derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hw).mono
        coe_aiZeroAiAxioms_subset_basisC
  | right x =>
    obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp x.2
    obtain ⟨l, r, hw_eq⟩ := exists_wrapList_of_mem_toList (FreeSemigroup.mem_vars.mp hxw)
    rcases r with _ | ⟨b, r'⟩
    · have hwl : w.last = x.1 := by
        have htl := congrArg FreeSemigroup.toList hw_eq
        rw [FreeSemigroup.toList_wrapList, FreeSemigroup.toList_of, List.append_nil] at htl
        simp only [FreeSemigroup.last_def, htl, List.getLast_append_singleton]
      have hsnk : endpointMk P (.right x) = endpointSink P := by
        rw [endpointMk_right]
        exact (endpointRight_congr hwl.symm x.2 (last_mem_suppVars hw)).trans
          (endpointRight_last_eq_sink hw)
      exact absurd hsnk ht
    · refine ⟨FreeSemigroup.ofList (l ++ [x.1]) (by simp),
        FreeSemigroup.ofList (b :: r') (List.cons_ne_nil _ _),
        by simp [FreeSemigroup.last_def], ?_⟩
      have hmul : FreeSemigroup.ofList (l ++ [x.1]) (by simp) *
          FreeSemigroup.ofList (b :: r') (List.cons_ne_nil _ _) = w :=
        FreeSemigroup.toList_injective (by simp [hw_eq, List.append_assoc])
      rw [hmul]
      exact (derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hw).mono
        coe_aiZeroAiAxioms_subset_basisC

private lemma derives_basisC_absorb_M_left {α : Type u} {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) {x : α} {A₁ B₁ A₂ B₂ : FreeSemigroup α} (hB₁ : B₁.head = x)
    (hB₂ : B₂.head = x)
    (h₁ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₁))))
    (h₂ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₂ * B₂)))) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₂))) := by
  rw [mul_eq_wrapList_head A₁ hB₁] at h₁
  rw [mul_eq_wrapList_head A₂ hB₂] at h₂
  rw [mul_eq_wrapList_head A₁ hB₂]
  exact derives_basisC_poly_absorb_M hP A₁.toList B₁.tail A₂.toList B₂.tail x h₁ h₂

private lemma derives_basisC_absorb_M_right {α : Type u} {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) {x : α} {A₁ B₁ A₂ B₂ : FreeSemigroup α} (hA₁ : A₁.last = x)
    (hA₂ : A₂.last = x)
    (h₁ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₁))))
    (h₂ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₂ * B₂)))) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₂))) := by
  rw [mul_eq_wrapList_last B₁ hA₁] at h₁
  rw [mul_eq_wrapList_last B₂ hA₂] at h₂
  rw [mul_eq_wrapList_last B₂ hA₁]
  exact derives_basisC_poly_absorb_M hP A₁.toList.dropLast B₁.toList
    A₂.toList.dropLast B₂.toList x h₁ h₂

private lemma derives_basisC_poly_absorb_cut_eqvGen {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) {s₁ s₂ : EndpointSym P}
    (h : Relation.EqvGen (EndpointGenRel P) s₁ s₂)
    (hs : endpointMk P s₁ ≠ endpointSource P) (ht : endpointMk P s₁ ≠ endpointSink P)
    {A₁ B₁ A₂ B₂ : FreeSemigroup α} (hc₁ : IsCutAt P hP s₁ A₁ B₁) (hc₂ : IsCutAt P hP s₂ A₂ B₂) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₂))) ∧
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₂ * B₁))) := by
  induction h generalizing A₁ B₁ A₂ B₂ with
  | rel a b hab =>
    cases hab with
    | head_source hw =>
      exact absurd ((endpointMk_eq_iff.mpr (.rel _ _ (.head_source hw))).trans
        (endpointMk_source P)) hs
    | last_sink hw =>
      exact absurd ((endpointMk_eq_iff.mpr (.rel _ _ (.last_sink hw))).trans
        (endpointMk_sink P)) ht
    | @mul_adj u v huv =>
      have huv_abs : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
          (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (u * v))) :=
        (derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP huv).mono
          coe_aiZeroAiAxioms_subset_basisC
      have hA₁v := derives_basisC_absorb_M_right hP hc₁.1 rfl hc₁.2 huv_abs
      have hA₁B₂ := derives_basisC_absorb_M_left hP rfl hc₂.1 hA₁v hc₂.2
      have hA₂v := derives_basisC_absorb_M_left hP hc₂.1 rfl hc₂.2 huv_abs
      have huB₁ := derives_basisC_absorb_M_right hP rfl hc₁.1 huv_abs hc₁.2
      have hA₂B₁ := derives_basisC_poly_absorb_R hP A₂ v u B₁ hA₂v huv_abs huB₁
      exact ⟨hA₁B₂, hA₂B₁⟩
  | refl a =>
    cases a with
    | source | sink => exact hc₁.elim
    | left x =>
      exact ⟨derives_basisC_absorb_M_left hP hc₁.1 hc₂.1 hc₁.2 hc₂.2,
        derives_basisC_absorb_M_left hP hc₂.1 hc₁.1 hc₂.2 hc₁.2⟩
    | right x =>
      exact ⟨derives_basisC_absorb_M_right hP hc₁.1 hc₂.1 hc₁.2 hc₂.2,
        derives_basisC_absorb_M_right hP hc₂.1 hc₁.1 hc₂.2 hc₁.2⟩
  | symm a b hab ih =>
    have heq : endpointMk P a = endpointMk P b := endpointMk_eq_iff.mpr hab
    obtain ⟨h₂₁, h₁₂⟩ := ih (heq.symm ▸ hs) (heq.symm ▸ ht) hc₂ hc₁
    exact ⟨h₁₂, h₂₁⟩
  | trans a b c hab hbc ihab ihbc =>
    have heq : endpointMk P a = endpointMk P b := endpointMk_eq_iff.mpr hab
    obtain ⟨Am, Bm, hcm⟩ := exists_isCutAt_of_ne_source_ne_sink hP b (heq ▸ hs) (heq ▸ ht)
    obtain ⟨h₁m, hm₁⟩ := ihab hs ht hc₁ hcm
    obtain ⟨hm₂, h₂m⟩ := ihbc (heq ▸ hs) (heq ▸ ht) hcm hc₂
    have hm_abs := isCutAt_derives hcm
    exact ⟨derives_basisC_poly_absorb_R hP A₁ Bm Am B₂ h₁m hm_abs hm₂,
      derives_basisC_poly_absorb_R hP A₂ Bm Am B₁ h₂m hm_abs hm₁⟩

/-- Step 2: If `P` absorbs `A₁ * B₁` and `A₂ * B₂` at the same internal vertex `v` (`v ≠ s`,
`v ≠ t`), then `P` absorbs `A₁ * B₂` and `A₂ * B₁`. -/
theorem derives_basisC_poly_absorb_cut_eq {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (v : EndpointGraph P)
    (hvs : v ≠ endpointSource P) (hvt : v ≠ endpointSink P)
    {A₁ B₁ A₂ B₂ : FreeSemigroup α}
    (hA₁ : A₁.last ∈ suppVars P) (hB₁ : B₁.head ∈ suppVars P)
    (hvA₁ : endpointRight P A₁.last hA₁ = v) (hvB₁ : endpointLeft P B₁.head hB₁ = v)
    (hA₂ : A₂.last ∈ suppVars P) (hB₂ : B₂.head ∈ suppVars P)
    (hvA₂ : endpointRight P A₂.last hA₂ = v) (hvB₂ : endpointLeft P B₂.head hB₂ = v)
    (h₁ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₁))))
    (h₂ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₂ * B₂)))) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₁ * B₂))) ∧
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₂ * B₁))) := by
  have h12 : Relation.EqvGen (EndpointGenRel P)
      (.right ⟨A₁.last, hA₁⟩) (.left ⟨B₂.head, hB₂⟩) := by
    rw [← endpointMk_eq_iff, endpointMk_right, endpointMk_left]
    exact hvA₁.trans hvB₂.symm
  have h21 : Relation.EqvGen (EndpointGenRel P)
      (.right ⟨A₂.last, hA₂⟩) (.left ⟨B₁.head, hB₁⟩) := by
    rw [← endpointMk_eq_iff, endpointMk_right, endpointMk_left]
    exact hvA₂.trans hvB₁.symm
  have hs₁ : endpointMk P (.right ⟨A₁.last, hA₁⟩) ≠ endpointSource P := by
    rw [endpointMk_right, hvA₁]; exact hvs
  have ht₁ : endpointMk P (.right ⟨A₁.last, hA₁⟩) ≠ endpointSink P := by
    rw [endpointMk_right, hvA₁]; exact hvt
  have hs₂ : endpointMk P (.right ⟨A₂.last, hA₂⟩) ≠ endpointSource P := by
    rw [endpointMk_right, hvA₂]; exact hvs
  have ht₂ : endpointMk P (.right ⟨A₂.last, hA₂⟩) ≠ endpointSink P := by
    rw [endpointMk_right, hvA₂]; exact hvt
  exact ⟨(derives_basisC_poly_absorb_cut_eqvGen hP h12 hs₁ ht₁ ⟨rfl, h₁⟩ ⟨rfl, h₂⟩).1,
    (derives_basisC_poly_absorb_cut_eqvGen hP h21 hs₂ ht₂ ⟨rfl, h₂⟩ ⟨rfl, h₁⟩).1⟩

end InternalCutSplicing

/-! ### 3. Step 3: Splicing Lemma and Corollary 3.5 (`cor:zero-derived`) -/

section SplicingAndZeroDerived

private lemma derives_basisC_poly_absorb_walkWord_prefix {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (hnbc : NoBoundaryConflict P)
    {v : EndpointGraph P} (p : Path (endpointSource P) v) (hp : 1 ≤ p.length) :
    (v = endpointSink P →
      Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
        (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (walkWord p hp)))) ∧
    (v ≠ endpointSink P → ∃ B : FreeSemigroup α,
      ∃ hB : B.head ∈ suppVars P, endpointLeft P B.head hB = v ∧
      Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
        (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (walkWord p hp * B)))) := by
  induction p with
  | nil => simp at hp
  | @cons u v p' e ih =>
    rcases e with ⟨⟨x, hx⟩, hleft, hright⟩
    cases p' with
    | nil =>
      have hw_walk : walkWord ((Path.nil : Path (endpointSource P) (endpointSource P)).cons
          ⟨⟨x, hx⟩, hleft, hright⟩) hp = FreeSemigroup.of x :=
        walkWord_toPath (⟨⟨x, hx⟩, hleft, hright⟩ : endpointSource P ⟶ v) hp
      obtain ⟨w, hw, hwh⟩ := exists_head_eq_of_endpointLeft_eq_source hnbc hx hleft
      have habs_w : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
          (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm w)) :=
        (derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hw).mono
          coe_aiZeroAiAxioms_subset_basisC
      cases htail : w.tail with
      | nil =>
        have hw_of : w = FreeSemigroup.of x :=
          FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_def, hwh, htail])
        have hv_sink : v = endpointSink P := by
          rw [← hright]
          exact (endpointRight_congr (by rw [hw_of, FreeSemigroup.last_of]) hx
            (last_mem_suppVars hw)).trans (endpointRight_last_eq_sink hw)
        refine ⟨fun _ ↦ by rwa [hw_walk, ← hw_of], fun hvne ↦ absurd hv_sink hvne⟩
      | cons a ts =>
        let B := FreeSemigroup.ofList w.tail (by simp [htail])
        have hmul : FreeSemigroup.of x * B = w := by
          refine FreeSemigroup.toList_injective ?_
          rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, FreeSemigroup.toList_ofList,
            FreeSemigroup.toList_def, hwh]; rfl
        have hB : B.head ∈ suppVars P := head_right_mem_suppVars (hmul.symm ▸ hw)
        have hvB : endpointLeft P B.head hB = v := by
          have hx' : endpointRight P (FreeSemigroup.of x).last
              (last_left_mem_suppVars (hmul.symm ▸ hw)) = endpointRight P x hx :=
            endpointRight_congr (FreeSemigroup.last_of x) _ hx
          exact (endpointRight_last_eq_left_head (hmul.symm ▸ hw) _ hB).symm.trans
            (hx'.trans hright)
        have hv_ne : v ≠ endpointSink P := by
          intro hvsink
          obtain ⟨w', hw', hwl⟩ := exists_last_eq_of_endpointRight_eq_sink hnbc hx
            (hright.trans hvsink)
          exact hnbc.2 w' hw' (.of x) B (hmul.symm ▸ hw) hwl
        refine ⟨fun hvsink ↦ absurd hvsink hv_ne, fun _ ↦ ⟨B, hB, hvB, ?_⟩⟩
        rwa [hw_walk, hmul]
    | @cons w₀ u p'' e' =>
      have hp' : 1 ≤ (p''.cons e').length := by simp
      have hus : u ≠ endpointSource P := fun hu ↦
        (isEmpty_hom_to_endpointSource_of_noBoundaryConflict hnbc w₀).false (hu ▸ e')
      have hut : u ≠ endpointSink P := fun hu ↦
        (isEmpty_hom_from_endpointSink_of_noBoundaryConflict hnbc v).false
          (hu ▸ (⟨⟨x, hx⟩, hleft, hright⟩ : u ⟶ v))
      obtain ⟨B₁, hB₁, huB₁, habs₁⟩ := (ih hp').2 hut
      have hA₁ : (walkWord (p''.cons e') hp').last ∈ suppVars P :=
        vars_walkWord_subset_suppVars (p''.cons e') hp'
          (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))
      have huA₁ : endpointRight P (walkWord (p''.cons e') hp').last hA₁ = u :=
        (walkWord_endpoint_eq (p''.cons e') hp').2.1
      obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp hx
      obtain ⟨l, r, hw_eq⟩ := exists_wrapList_of_mem_toList (FreeSemigroup.mem_vars.mp hxw)
      have hl_ne : l ≠ [] := by
        rintro rfl
        have hwh : w.head = x := by
          have htl := congrArg FreeSemigroup.toList hw_eq
          rw [FreeSemigroup.toList_wrapList, FreeSemigroup.toList_of, List.nil_append,
            List.singleton_append, FreeSemigroup.toList_def] at htl
          exact (List.cons.inj htl).1
        have hu_src : u = endpointSource P := by
          rw [← hleft]
          exact (endpointLeft_congr hwh.symm hx (head_mem_suppVars hw)).trans
            (endpointLeft_head_eq_source hw)
        exact hus hu_src
      let A₂ := FreeSemigroup.ofList l hl_ne
      let B₂ := FreeSemigroup.ofList (x :: r) (List.cons_ne_nil _ _)
      have hmul₂ : A₂ * B₂ = w := FreeSemigroup.toList_injective (by simp [A₂, B₂, hw_eq])
      have hA₂ : A₂.last ∈ suppVars P := last_left_mem_suppVars (hmul₂.symm ▸ hw)
      have hB₂ : B₂.head ∈ suppVars P := head_right_mem_suppVars (hmul₂.symm ▸ hw)
      have huB₂ : endpointLeft P B₂.head hB₂ = u :=
        (endpointLeft_congr (rfl : B₂.head = x) hB₂ hx).trans hleft
      have huA₂ : endpointRight P A₂.last hA₂ = u :=
        (endpointRight_last_eq_left_head (hmul₂.symm ▸ hw) hA₂ hB₂).trans huB₂
      have habs₂ : Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
          (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (A₂ * B₂))) := by
        rw [hmul₂]
        exact (derives_aiZeroAiAxioms_polyZeroTerm_add_of_mem hP hw).mono
          coe_aiZeroAiAxioms_subset_basisC
      have habs_mid := (derives_basisC_poly_absorb_cut_eq hP u hus hut hA₁ hB₁ huA₁ huB₁ hA₂ hB₂
        huA₂ huB₂ habs₁ habs₂).1
      have hw_cons : walkWord ((p''.cons e').cons ⟨⟨x, hx⟩, hleft, hright⟩) hp =
          walkWord (p''.cons e') hp' * FreeSemigroup.of x := by
        simpa using walkWord_cons (p''.cons e') ⟨⟨x, hx⟩, hleft, hright⟩ hp'
      cases hr : r with
      | nil =>
        have hB₂_of : B₂ = FreeSemigroup.of x := FreeSemigroup.toList_injective (by simp [B₂, hr])
        have hw_last : w.last = x := by
          have htl := congrArg FreeSemigroup.toList hw_eq
          rw [FreeSemigroup.toList_wrapList, FreeSemigroup.toList_of, hr, List.append_nil] at htl
          simp only [FreeSemigroup.last_def, htl, List.getLast_append_singleton]
        have hv_sink : v = endpointSink P := by
          rw [← hright]
          exact (endpointRight_congr hw_last.symm hx (last_mem_suppVars hw)).trans
            (endpointRight_last_eq_sink hw)
        refine ⟨fun _ ↦ ?_, fun hvne ↦ absurd hv_sink hvne⟩
        rwa [hw_cons, ← hB₂_of]
      | cons b rs =>
        let B₃ := FreeSemigroup.ofList r (by simp [hr])
        have hB₂_mul : B₂ = FreeSemigroup.of x * B₃ :=
          FreeSemigroup.toList_injective (by simp [B₂, B₃, hr])
        have hmul_w : (A₂ * FreeSemigroup.of x) * B₃ = w := by
          rw [mul_assoc, ← hB₂_mul, hmul₂]
        have hB₃ : B₃.head ∈ suppVars P := head_right_mem_suppVars (hmul_w.symm ▸ hw)
        have hvB₃ : endpointLeft P B₃.head hB₃ = v := by
          have hx_last : (A₂ * FreeSemigroup.of x).last = x := by simp
          have hx' := endpointRight_congr hx_last (last_left_mem_suppVars (hmul_w.symm ▸ hw)) hx
          exact (endpointRight_last_eq_left_head (hmul_w.symm ▸ hw) _ hB₃).symm.trans
            (hx'.trans hright)
        have hv_ne : v ≠ endpointSink P := by
          intro hvsink
          obtain ⟨w', hw', hwl⟩ := exists_last_eq_of_endpointRight_eq_sink hnbc hx
            (hright.trans hvsink)
          exact hnbc.2 w' hw' (A₂ * FreeSemigroup.of x) B₃ (hmul_w.symm ▸ hw) (by simp [hwl])
        refine ⟨fun hvsink ↦ absurd hvsink hv_ne, fun _ ↦ ⟨B₃, hB₃, hvB₃, ?_⟩⟩
        rwa [hw_cons, mul_assoc, ← hB₂_mul]

/-- Step 3 of the Splicing Lemma (`\label{lem:splicing}`): under `NoBoundaryConflict P`,
`basisC` derives `P ≈ P + walkWord p hp` for every nonempty `s`--`t` walk `p` in
`EndpointGraph P`. -/
theorem derives_basisC_poly_absorb_of_stWalk {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) (hnbc : NoBoundaryConflict P)
    (p : Path (endpointSource P) (endpointSink P)) (hp : 1 ≤ p.length) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
      (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (walkWord p hp))) :=
  (derives_basisC_poly_absorb_walkWord_prefix hP hnbc p hp).1 rfl

/-- **Splicing Lemma** (`\label{lem:splicing}`): for every nonempty polynomial `P`, either
`basisC ⊢ P ≈ 0`, or `basisC ⊢ P ≈ P + walkWord p hp` for every nonempty `s`--`t` walk `p` in
`EndpointGraph P`. -/
theorem derives_basisC_zero_or_forall_stWalk_absorb {α : Type u} [DecidableEq α]
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) :
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP) zeroTerm ∨
      ∀ (p : Path (endpointSource P) (endpointSink P)) (hp : 1 ≤ p.length),
        Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
          (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (walkWord p hp))) := by
  by_cases hnbc : NoBoundaryConflict P
  · exact Or.inr fun p hp ↦ derives_basisC_poly_absorb_of_stWalk hP hnbc p hp
  · exact Or.inl (derives_basisC_zero_of_not_noBoundaryConflict hP hnbc)

/-- **Corollary 3.5** (`\label{cor:zero-derived}`): if `IntervalSemiringFin m` (`A_m`) satisfies
`P ≈ 0`, then `basisFin m` (`\mathcal{B}_m`) derives `P ≈ 0`. -/
theorem derives_basisFin_zero_of_satisfies_zero {α : Type u} {m : ℕ}
    {P : Finset (FreeSemigroup α)} (hP : P.Nonempty)
    (hSat : SatisfiesEquation (IntervalSemiringFin m) (polyZeroTerm P hP) zeroTerm) :
    Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP) zeroTerm := by
  classical
  have derive_of_long_walk :
      (∀ (p : Path (endpointSource P) (endpointSink P)) (hp : 1 ≤ p.length),
        Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P hP)
          (addTerm₀ (polyZeroTerm P hP) (wordZeroTerm (walkWord p hp)))) →
      ∀ (p : Path (endpointSource P) (endpointSink P)), m + 1 ≤ p.length →
        Derives (basisFin m : Set aiZeroLang.FinEquation) (polyZeroTerm P hP) zeroTerm := by
    intro hwalks p hlen
    have hp : 1 ≤ p.length := by omega
    have habs := (hwalks p hp).mono (coe_basisC_subset_basisFin m)
    have hw0 := derives_basisFin_word_zero_of_length_gt (m := m) (w := walkWord p hp)
      (by rwa [length_walkWord])
    exact derives_zero_of_absorb_zero
      (coe_aiZeroAiAxioms_subset_basisC.trans (coe_basisC_subset_basisFin m))
      (coe_zeroLaws_subset_basisC.trans (coe_basisC_subset_basisFin m)) habs hw0
  rcases derives_basisC_zero_or_forall_stWalk_absorb hP with hC0 | hwalks
  · exact hC0.mono (coe_basisC_subset_basisFin m)
  · rcases (satisfies_polyZero_intervalFin_iff hP m).mp hSat with hcyc | ⟨p, _, hlen⟩
    · obtain ⟨p, hp⟩ :=
        exists_walk_length_ge_of_hasDirectedCycle hcyc (endpointGraph_reachable hP) (m + 1)
      exact derive_of_long_walk hwalks p hp
    · exact derive_of_long_walk hwalks p hlen

end SplicingAndZeroDerived

/-! ### 4. Non-Vacuity Witness -/

section NonVacuityWitness

private lemma mul_eq_of_mul_of {α : Type*} {a b : α} {u v : FreeSemigroup α}
    (h : u * v = FreeSemigroup.of a * FreeSemigroup.of b) :
    u = FreeSemigroup.of a ∧ v = FreeSemigroup.of b := by
  have htl := congrArg FreeSemigroup.toList h
  rcases u with ⟨u₀, _ | ⟨u₁, us⟩⟩ <;> rcases v with ⟨v₀, _ | ⟨v₁, vs⟩⟩
  · have hpair : u₀ = a ∧ v₀ = b := by
      simpa [FreeSemigroup.toList_def] using htl
    exact ⟨FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_def, hpair.1]),
      FreeSemigroup.toList_injective (by simp [FreeSemigroup.toList_def, hpair.2])⟩
  · exfalso; simp [FreeSemigroup.toList_def] at htl
  · exfalso; simp [FreeSemigroup.toList_def] at htl
  · exfalso; simp [FreeSemigroup.toList_def] at htl

private theorem splicing_nonvacuity_witness :
    let w01 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 1
    let w21 : FreeSemigroup (Fin 4) := FreeSemigroup.of 2 * FreeSemigroup.of 1
    let w23 : FreeSemigroup (Fin 4) := FreeSemigroup.of 2 * FreeSemigroup.of 3
    let w03 : FreeSemigroup (Fin 4) := FreeSemigroup.of 0 * FreeSemigroup.of 3
    let w20 : FreeSemigroup (Fin 4) := FreeSemigroup.of 2 * FreeSemigroup.of 0
    let P₁ : Finset (FreeSemigroup (Fin 4)) := {w01, w21, w23}
    let P₂ : Finset (FreeSemigroup (Fin 4)) := {w01, w20}
    NoBoundaryConflict P₁ ∧ ¬ NoBoundaryConflict P₂ ∧
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P₁ (by simp [P₁]))
      (addTerm₀ (polyZeroTerm P₁ (by simp [P₁])) (wordZeroTerm w03)) ∧
    Derives (basisC : Set aiZeroLang.FinEquation) (polyZeroTerm P₂ (by simp [P₂])) zeroTerm ∧
    Derives (basisFin 1 : Set aiZeroLang.FinEquation)
      (polyZeroTerm P₁ (by simp [P₁])) zeroTerm ∧
    ¬ SatisfiesEquation (IntervalSemiringFin 2) (polyZeroTerm P₁ (by simp [P₁])) zeroTerm := by
  intro w01 w21 w23 w03 w20 P₁ P₂
  have hP₁_ne : P₁.Nonempty := by simp [P₁]
  have hP₂_ne : P₂.Nonempty := by simp [P₂]
  have hw01 : w01 ∈ P₁ := by simp [P₁]
  have hw21 : w21 ∈ P₁ := by simp [P₁]
  have hw23 : w23 ∈ P₁ := by simp [P₁]
  have hnbc₁ : NoBoundaryConflict P₁ := by
    rw [noBoundaryConflict_def]
    refine ⟨fun a ha u v huv ↦ ?_, fun a ha u v huv ↦ ?_⟩
    · have ha_mem : a = w01 ∨ a = w21 ∨ a = w23 := by simpa [P₁] using ha
      have huv_mem : u * v = w01 ∨ u * v = w21 ∨ u * v = w23 := by simpa [P₁] using huv
      rcases ha_mem with rfl | rfl | rfl <;> rcases huv_mem with h | h | h <;>
        obtain ⟨rfl, rfl⟩ := mul_eq_of_mul_of h <;> decide
    · have ha_mem : a = w01 ∨ a = w21 ∨ a = w23 := by simpa [P₁] using ha
      have huv_mem : u * v = w01 ∨ u * v = w21 ∨ u * v = w23 := by simpa [P₁] using huv
      rcases ha_mem with rfl | rfl | rfl <;> rcases huv_mem with h | h | h <;>
        obtain ⟨rfl, rfl⟩ := mul_eq_of_mul_of h <;> decide
  have hnbc₂ : ¬ NoBoundaryConflict P₂ := by
    intro h
    exact h.1 w01 (by simp [P₂]) (.of 2) (.of 0) (by simp [P₂, w20]) rfl
  let v_mid := endpointRight P₁ 0 (head_mem_suppVars hw01)
  let e₁ : endpointSource P₁ ⟶ v_mid :=
    ⟨⟨0, head_mem_suppVars hw01⟩, endpointLeft_head_eq_source hw01, rfl⟩
  let e₂ : v_mid ⟶ endpointSink P₁ :=
    ⟨⟨3, last_mem_suppVars hw23⟩,
      (endpointRight_last_eq_left_head hw23).symm.trans
        ((endpointRight_last_eq_left_head hw21).trans
          (endpointRight_last_eq_left_head hw01).symm),
      endpointRight_last_eq_sink hw23⟩
  let p03 : Path (endpointSource P₁) (endpointSink P₁) := e₁.toPath.cons e₂
  have hp03 : 1 ≤ p03.length := by simp [p03]
  have habs03 := derives_basisC_poly_absorb_of_stWalk hP₁_ne hnbc₁ p03 hp03
  have hw03_eq : walkWord p03 hp03 = w03 := by
    change walkWord (e₁.toPath.cons e₂) hp03 = w03
    rw [walkWord_cons e₁.toPath e₂ (by simp), walkWord_toPath]
  rw [hw03_eq] at habs03
  have hP₂_zero := derives_basisC_zero_of_not_noBoundaryConflict hP₂_ne hnbc₂
  have hSat1 : SatisfiesEquation (IntervalSemiringFin 1) (polyZeroTerm P₁ hP₁_ne) zeroTerm := by
    rw [satisfiesEquation_iff]; intro v
    simp only [realize_polyZeroTerm, realize_zeroTerm]
    rw [polyEval_def]
    have hconst : ∀ w ∈ P₁, FreeSemigroup.lift v w = 0 := fun w hw ↦ by
      have hw_mem : w = w01 ∨ w = w21 ∨ w = w23 := by simpa [P₁] using hw
      rcases hw_mem with rfl | rfl | rfl
      · simp only [w01, map_mul, FreeSemigroup.lift_of]
        rcases v 0 with _ | ⟨i, j, hij, hj1⟩; · exact zero_mul _
        rcases v 1 with _ | ⟨k, l, hkl, hl1⟩; · exact mul_zero _
        exact IntervalSemiringFin.mul_interval_of_ne hij hj1 hkl hl1
          ((Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hkl hl1)).symm ▸
            (Nat.lt_of_le_of_lt (Nat.zero_le i) hij).ne')
      · simp only [w21, map_mul, FreeSemigroup.lift_of]
        rcases v 2 with _ | ⟨i, j, hij, hj1⟩; · exact zero_mul _
        rcases v 1 with _ | ⟨k, l, hkl, hl1⟩; · exact mul_zero _
        exact IntervalSemiringFin.mul_interval_of_ne hij hj1 hkl hl1
          ((Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hkl hl1)).symm ▸
            (Nat.lt_of_le_of_lt (Nat.zero_le i) hij).ne')
      · simp only [w23, map_mul, FreeSemigroup.lift_of]
        rcases v 2 with _ | ⟨i, j, hij, hj1⟩; · exact zero_mul _
        rcases v 3 with _ | ⟨k, l, hkl, hl1⟩; · exact mul_zero _
        exact IntervalSemiringFin.mul_interval_of_ne hij hj1 hkl hl1
          ((Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hkl hl1)).symm ▸
            (Nat.lt_of_le_of_lt (Nat.zero_le i) hij).ne')
    exact natLE_antisymm
      ((finsetSum_natLE_iff hP₁_ne _).mpr fun w hw ↦
        hconst w hw ▸ natLE_refl (0 : IntervalSemiringFin 1))
      (hconst _ hw01 ▸ natLE_finsetSum hP₁_ne _ hw01)
  have hP₁_zero1 := derives_basisFin_zero_of_satisfies_zero hP₁_ne hSat1
  have hNSat2 :
      ¬ SatisfiesEquation (IntervalSemiringFin 2) (polyZeroTerm P₁ hP₁_ne) zeroTerm := by
    rw [satisfiesEquation_iff]; push Not
    let v₂ : Fin 4 → IntervalSemiringFin 2 :=
      ![IntervalSemiringFin.interval 0 1 (by decide) (by decide),
        IntervalSemiringFin.interval 1 2 (by decide) (by decide),
        IntervalSemiringFin.interval 0 1 (by decide) (by decide),
        IntervalSemiringFin.interval 1 2 (by decide) (by decide)]
    refine ⟨v₂, ?_⟩
    simp only [realize_polyZeroTerm, realize_zeroTerm]
    rw [polyEval_def]
    have hconst : ∀ w ∈ P₁, FreeSemigroup.lift v₂ w =
        IntervalSemiringFin.interval 0 2 (by decide) (by decide) := fun w hw ↦ by
      have hw_mem : w = w01 ∨ w = w21 ∨ w = w23 := by simpa [P₁] using hw
      rcases hw_mem with rfl | rfl | rfl <;>
        simp [v₂, w01, w21, w23]
    have hsum : AddIdempSemiring.finsetSum P₁ hP₁_ne (FreeSemigroup.lift v₂) =
        IntervalSemiringFin.interval 0 2 (by decide) (by decide) :=
      natLE_antisymm
        ((finsetSum_natLE_iff hP₁_ne _).mpr fun w hw ↦ hconst w hw ▸ natLE_refl _)
        (hconst _ hw01 ▸ natLE_finsetSum hP₁_ne _ hw01)
    rw [hsum]
    exact IntervalSemiringFin.interval_ne_zero 0 2 _ _
  exact ⟨hnbc₁, hnbc₂, habs03, hP₂_zero, hP₁_zero1, hNSat2⟩

end NonVacuityWitness

end Papers.arxiv_2609_14349
