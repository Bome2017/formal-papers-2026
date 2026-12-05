module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Karpov, Klas Markstrom, Soren
   Riis, Bei Zhou, "Improved lower bounds for the maximum size of Condorcet domains",
   arXiv:2601.07336, https://arxiv.org/abs/2601.07336. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07336.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card

/-!
# Inductive extension step and Algorithm 1 soundness (Section 5.1 & Appendix A)

Formalization of the inductive extension step (`main.tex`, Section 5.1 & Algorithm 1 in Appendix A):
embedding complete never-condition assignments on `n` alternatives into `[n + 1] \ {i}` and
`[n + 1] \ {j}` via the unique order-preserving injections (`Fin.succAbove`), checking
compatibility on the overlap `[n + 1] \ {i, j}`, merging the partial assignments, counting the
exact `n - 1` unassigned triples `{i, j, k}`, and proving automatic compatibility for the
deterministic adjacent-pair shortcut (`j = i + 1`).

## Main definitions

* `pullbackTripleOmit`: pull back an ordered triple in `Fin (n + 1)` avoiding `i` to `Fin n`.
* `embedAssignmentOmit`: order-preserving embedding `\mathcal{N}^{\setminus i}`.
* `AreCompatibleOmit`: compatibility of `\mathcal{N}_1^{\setminus i}` and
  `\mathcal{N}_2^{\setminus j}` on the overlap `[n + 1] \ {i, j}`.
* `mergeCompatibleOmit`: merged partial assignment `\mathcal{N}_1^{\setminus i} \cup
  \mathcal{N}_2^{\setminus j}`.
* `IsCompletionOf`: complete assignment extending a partial assignment.

## Main results

* `mem_unassignedTriples_mergeCompatibleOmit`: unassigned triples are precisely those containing
  both `i` and `j`.
* `ncard_unassignedTriples_mergeCompatibleOmit`: there are exactly `n - 1` unassigned triples.
* `areCompatibleOmit_adjacent_self`: automatic compatibility for `i.castSucc` and `i.succ`
  (the deterministic shortcut of Section 5.1).
* `isPeakPitDomain_of_isCompletionOf` and `restrict_subset_of_isCompletionOf`: soundness of
  Algorithm 1 completions.
-/

public section

namespace Papers.arxiv_2601_07336

open Cslib.GameTheory.SocialChoice

section InductiveStep

variable {n : ℕ}

/-- Order-preserving inverse of `Fin.succAbove i` on elements `x ≠ i` of `Fin (n + 1)`. -/
def omitIdx (i x : Fin (n + 1)) (hx : x ≠ i) : Fin n :=
  if h : x.val < i.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ i.val := fun heq ↦ hx (Fin.ext heq)
      omega⟩

private theorem omitIdx_lt_omitIdx {i x y : Fin (n + 1)} (hx : x ≠ i) (hy : y ≠ i)
    (hxy : x < y) :
    omitIdx i x hx < omitIdx i y hy := by
  have hnx : x.val ≠ i.val := fun h ↦ hx (Fin.ext h)
  have hny : y.val ≠ i.val := fun h ↦ hy (Fin.ext h)
  have hlt : x.val < y.val := hxy
  unfold omitIdx
  split_ifs <;> simp only [Fin.lt_def] <;> omega

private theorem omitIdx_succAbove (i : Fin (n + 1)) (a : Fin n) :
    omitIdx i (i.succAbove a) (Fin.succAbove_ne i a) = a := by
  apply Fin.ext
  unfold omitIdx
  by_cases h : a.castSucc < i
  · have h' : a.val < i.val := h
    have hv : (i.succAbove a).val = a.val := by
      simp [Fin.succAbove, h]
    split_ifs <;> omega
  · have h' : ¬ a.val < i.val := h
    have hv : (i.succAbove a).val = a.val + 1 := by
      simp [Fin.succAbove, h]
    split_ifs <;> dsimp only <;> omega

/-- Pull back an ordered triple in `Fin (n + 1)` avoiding `i` along the unique order-preserving
bijection `Fin n ≃ {x : Fin (n + 1) // x ≠ i}`. -/
def pullbackTripleOmit (i : Fin (n + 1)) (t : OrderedTriple (Fin (n + 1)))
    (h1 : t.fst ≠ i) (h2 : t.snd ≠ i) (h3 : t.thd ≠ i) : OrderedTriple (Fin n) where
  fst := omitIdx i t.fst h1
  snd := omitIdx i t.snd h2
  thd := omitIdx i t.thd h3
  fst_lt_snd := omitIdx_lt_omitIdx h1 h2 t.fst_lt_snd
  snd_lt_thd := omitIdx_lt_omitIdx h2 h3 t.snd_lt_thd

/-- Push forward an ordered triple in `Fin n` along `Fin.succAbove i`. -/
def pushforwardTripleOmit (i : Fin (n + 1)) (t : OrderedTriple (Fin n)) :
    OrderedTriple (Fin (n + 1)) where
  fst := i.succAbove t.fst
  snd := i.succAbove t.snd
  thd := i.succAbove t.thd
  fst_lt_snd := Fin.succAbove_lt_succAbove_iff.2 t.fst_lt_snd
  snd_lt_thd := Fin.succAbove_lt_succAbove_iff.2 t.snd_lt_thd

/-- Embed a complete assignment on `Fin n` as a partial assignment on `Fin (n + 1)` avoiding `i`
(`\mathcal{N}^{\setminus i}` in `main.tex`, Section 5.1). -/
def embedAssignmentOmit (N : TripleAssignment (Fin n)) (i : Fin (n + 1)) :
    PartialTripleAssignment (Fin (n + 1)) := fun t ↦
  if h : t.fst ≠ i ∧ t.snd ≠ i ∧ t.thd ≠ i then
    some (N (pullbackTripleOmit i t h.1 h.2.1 h.2.2))
  else
    none

theorem embedAssignmentOmit_eq_none_iff (N : TripleAssignment (Fin n)) (i : Fin (n + 1))
    (t : OrderedTriple (Fin (n + 1))) :
    embedAssignmentOmit N i t = none ↔ t.fst = i ∨ t.snd = i ∨ t.thd = i := by
  unfold embedAssignmentOmit
  split_ifs with h
  · constructor
    · intro hno; cases hno
    · rintro (rfl | rfl | rfl)
      · exact h.1 rfl
      · exact h.2.1 rfl
      · exact h.2.2 rfl
  · constructor
    · intro _; by_contra hne; push Not at hne; exact h hne
    · intro _; rfl

theorem embedAssignmentOmit_pushforward (N : TripleAssignment (Fin n)) (i : Fin (n + 1))
    (t : OrderedTriple (Fin n)) :
    embedAssignmentOmit N i (pushforwardTripleOmit i t) = some (N t) := by
  have h1 : i.succAbove t.fst ≠ i := Fin.succAbove_ne i t.fst
  have h2 : i.succAbove t.snd ≠ i := Fin.succAbove_ne i t.snd
  have h3 : i.succAbove t.thd ≠ i := Fin.succAbove_ne i t.thd
  have hne : (pushforwardTripleOmit i t).fst ≠ i ∧ (pushforwardTripleOmit i t).snd ≠ i ∧
      (pushforwardTripleOmit i t).thd ≠ i := ⟨h1, h2, h3⟩
  unfold embedAssignmentOmit
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  congr 2
  exact OrderedTriple.ext
    (omitIdx_succAbove i t.fst)
    (omitIdx_succAbove i t.snd)
    (omitIdx_succAbove i t.thd)

/-- Two embedded assignments `\mathcal{N}_1^{\setminus i}` and `\mathcal{N}_2^{\setminus j}` are
**compatible** if they assign the same never condition to every triple avoiding both `i` and `j`
(`main.tex`, Section 5.1, Step 2). -/
def AreCompatibleOmit (N₁ N₂ : TripleAssignment (Fin n)) (i j : Fin (n + 1)) : Prop :=
  ∀ t : OrderedTriple (Fin (n + 1)),
    t.fst ≠ i → t.snd ≠ i → t.thd ≠ i →
    t.fst ≠ j → t.snd ≠ j → t.thd ≠ j →
    embedAssignmentOmit N₁ i t = embedAssignmentOmit N₂ j t

/-- Merged partial assignment `\mathcal{N}_{\mathrm{partial}} = \mathcal{N}_1^{\setminus i} \cup
\mathcal{N}_2^{\setminus j}` (`main.tex`, Section 5.1 & Algorithm 1). -/
def mergeCompatibleOmit (N₁ N₂ : TripleAssignment (Fin n)) (i j : Fin (n + 1)) :
    PartialTripleAssignment (Fin (n + 1)) := fun t ↦
  (embedAssignmentOmit N₁ i t).or (embedAssignmentOmit N₂ j t)

/-- A complete assignment `\widehat{\mathcal{N}}` extends a partial assignment `P`. -/
def IsCompletionOf (Nhat : TripleAssignment (Fin (n + 1)))
    (P : PartialTripleAssignment (Fin (n + 1))) : Prop :=
  ∀ t rule, P t = some rule → Nhat t = rule

/-- Exact characterization of the unassigned triples `\mathcal{U}(\mathcal{N}_1^{\setminus i} \cup
\mathcal{N}_2^{\setminus j})`: a triple is unassigned iff it contains both `i` and `j`
(`main.tex`, Section 5.1). -/
theorem mem_unassignedTriples_mergeCompatibleOmit (N₁ N₂ : TripleAssignment (Fin n))
    {i j : Fin (n + 1)} (t : OrderedTriple (Fin (n + 1))) :
    t ∈ unassignedTriples (mergeCompatibleOmit N₁ N₂ i j) ↔
      (t.fst = i ∨ t.snd = i ∨ t.thd = i) ∧ (t.fst = j ∨ t.snd = j ∨ t.thd = j) := by
  rw [mem_unassignedTriples_iff]
  unfold mergeCompatibleOmit
  rw [Option.or_eq_none_iff, embedAssignmentOmit_eq_none_iff, embedAssignmentOmit_eq_none_iff]

/-- Build the unique ordered triple containing distinct `i, j, k` in `Fin (n + 1)`. -/
private def mkTripleOfThree {i j k : Fin (n + 1)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : OrderedTriple (Fin (n + 1)) :=
  if h1 : i < j then
    if h2 : j < k then ⟨i, j, k, h1, h2⟩
    else if h3 : i < k then ⟨i, k, j, h3, lt_of_le_of_ne (not_lt.1 h2) hjk.symm⟩
    else ⟨k, i, j, lt_of_le_of_ne (not_lt.1 h3) hik.symm, h1⟩
  else
    have hji : j < i := lt_of_le_of_ne (not_lt.1 h1) hij.symm
    if h2 : i < k then ⟨j, i, k, hji, h2⟩
    else if h3 : j < k then ⟨j, k, i, h3, lt_of_le_of_ne (not_lt.1 h2) hik.symm⟩
    else ⟨k, j, i, lt_of_le_of_ne (not_lt.1 h3) hjk.symm, hji⟩

private theorem mkTripleOfThree_mem {i j k : Fin (n + 1)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let t := mkTripleOfThree hij hik hjk
    (t.fst = i ∨ t.snd = i ∨ t.thd = i) ∧
    (t.fst = j ∨ t.snd = j ∨ t.thd = j) ∧
    (t.fst = k ∨ t.snd = k ∨ t.thd = k) := by
  dsimp only [mkTripleOfThree]
  split_ifs <;> simp

private theorem mkTripleOfThree_third {i j k : Fin (n + 1)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin (n + 1))
    (hx : x = (mkTripleOfThree hij hik hjk).fst ∨
          x = (mkTripleOfThree hij hik hjk).snd ∨
          x = (mkTripleOfThree hij hik hjk).thd)
    (hxi : x ≠ i) (hxj : x ≠ j) : x = k := by
  dsimp only [mkTripleOfThree] at hx
  split_ifs at hx <;> rcases hx with rfl | rfl | rfl <;>
    first | rfl | exact absurd rfl hxi | exact absurd rfl hxj

/-- Every finite type of `OrderedTriple (Fin m)` is finite. -/
theorem finite_orderedTriple (m : ℕ) : Finite (OrderedTriple (Fin m)) := by
  refine Finite.of_injective (fun t : OrderedTriple (Fin m) ↦ (t.fst, t.snd, t.thd)) ?_
  intro t₁ t₂ h
  simp only [Prod.mk.injEq] at h
  exact OrderedTriple.ext h.1 h.2.1 h.2.2

/-- For distinct `i, j ∈ Fin (n + 1)`, the number of unassigned triples in the merged partial
assignment `\mathcal{N}_1^{\setminus i} \cup \mathcal{N}_2^{\setminus j}` is exactly `n - 1`
(`main.tex`, Section 5.1). -/
theorem ncard_unassignedTriples_mergeCompatibleOmit (N₁ N₂ : TripleAssignment (Fin n))
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    (unassignedTriples (mergeCompatibleOmit N₁ N₂ i j)).ncard = n - 1 := by
  classical
  have : Finite (OrderedTriple (Fin (n + 1))) := finite_orderedTriple (n + 1)
  let C : Set (Fin (n + 1)) := {k | k ≠ i ∧ k ≠ j}
  have hCcard : C.ncard = n - 1 := by
    have hcomp : C = ({i, j}ᶜ : Set (Fin (n + 1))) := by
      ext k; simp [C]
    rw [hcomp, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_pair hij]
    omega
  -- Bijection between `C` and `unassignedTriples (mergeCompatibleOmit N₁ N₂ i j)`.
  let f : C → OrderedTriple (Fin (n + 1)) := fun k ↦
    mkTripleOfThree hij k.2.1.symm k.2.2.symm
  have hfinj : Function.Injective f := by
    intro k₁ k₂ heq
    apply Subtype.ext
    have hmem := (mkTripleOfThree_mem hij k₁.2.1.symm k₁.2.2.symm).2.2
    have hmem' : k₁.1 = (f k₂).fst ∨ k₁.1 = (f k₂).snd ∨ k₁.1 = (f k₂).thd := by
      rw [← heq]
      rcases hmem with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    exact mkTripleOfThree_third hij k₂.2.1.symm k₂.2.2.symm k₁.1 hmem' k₁.2.1 k₁.2.2
  have hrange : Set.range f = unassignedTriples (mergeCompatibleOmit N₁ N₂ i j) := by
    ext t
    rw [mem_unassignedTriples_mergeCompatibleOmit]
    constructor
    · rintro ⟨k, rfl⟩
      have hm := mkTripleOfThree_mem hij k.2.1.symm k.2.2.symm
      exact ⟨hm.1, hm.2.1⟩
    · rintro ⟨hi, hj⟩
      -- Identify the third element `k ∉ {i, j}` in `{t.fst, t.snd, t.thd}`.
      have hthird : ∃ k : Fin (n + 1), (k = t.fst ∨ k = t.snd ∨ k = t.thd) ∧ k ≠ i ∧ k ≠ j := by
        rcases hi with h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2
        · exact absurd (h1.symm.trans h2) hij
        · exact ⟨t.thd, Or.inr (Or.inr rfl), h1 ▸ t.fst_ne_thd.symm, h2 ▸ t.snd_ne_thd.symm⟩
        · exact ⟨t.snd, Or.inr (Or.inl rfl), h1 ▸ t.fst_ne_snd.symm, h2 ▸ t.snd_ne_thd⟩
        · exact ⟨t.thd, Or.inr (Or.inr rfl), h1 ▸ t.snd_ne_thd.symm, h2 ▸ t.fst_ne_thd.symm⟩
        · exact absurd (h1.symm.trans h2) hij
        · exact ⟨t.fst, Or.inl rfl, h1 ▸ t.fst_ne_snd, h2 ▸ t.fst_ne_thd⟩
        · exact ⟨t.snd, Or.inr (Or.inl rfl), h1 ▸ t.snd_ne_thd, h2 ▸ t.fst_ne_snd.symm⟩
        · exact ⟨t.fst, Or.inl rfl, h1 ▸ t.fst_ne_thd, h2 ▸ t.fst_ne_snd⟩
        · exact absurd (h1.symm.trans h2) hij
      obtain ⟨k, hkmem, hki, hkj⟩ := hthird
      refine ⟨⟨k, hki, hkj⟩, ?_⟩
      -- Both `f ⟨k, ...⟩` and `t` are strictly sorted triples with the exact same 3 elements!
      have hset : ({(f ⟨k, hki, hkj⟩).fst, (f ⟨k, hki, hkj⟩).snd, (f ⟨k, hki, hkj⟩).thd} :
          Set (Fin (n + 1))) = {t.fst, t.snd, t.thd} := by
        have hm := mkTripleOfThree_mem hij hki.symm hkj.symm
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hx
          have hx' : x = i ∨ x = j ∨ x = k := by
            by_contra hnot; push Not at hnot
            exact hnot.2.2 (mkTripleOfThree_third hij hki.symm hkj.symm x hx hnot.1 hnot.2.1)
          rcases hx' with rfl | rfl | rfl
          · exact hi.imp Eq.symm (Or.imp Eq.symm Eq.symm)
          · exact hj.imp Eq.symm (Or.imp Eq.symm Eq.symm)
          · exact hkmem
        · intro hx
          have hx' : x = i ∨ x = j ∨ x = k := by
            rcases hi with h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2 <;>
              rcases hkmem with h3 | h3 | h3 <;>
              rcases hx with rfl | rfl | rfl <;>
              first
              | exact Or.inl h1 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr h3.symm)
              | exact absurd (h1.symm.trans h2) hij
              | exact absurd (h3.trans h1) hki
              | exact absurd (h3.trans h2) hkj
          rcases hx' with rfl | rfl | rfl
          · exact hm.1.imp Eq.symm (Or.imp Eq.symm Eq.symm)
          · exact hm.2.1.imp Eq.symm (Or.imp Eq.symm Eq.symm)
          · exact hm.2.2.imp Eq.symm (Or.imp Eq.symm Eq.symm)
      -- Two strictly increasing triples with the same underlying 3-element set are equal!
      let u := f ⟨k, hki, hkj⟩
      have hmem_u : ∀ x, x ∈ ({u.fst, u.snd, u.thd} : Set (Fin (n + 1))) ↔
          x ∈ ({t.fst, t.snd, t.thd} : Set (Fin (n + 1))) := fun x ↦ by rw [hset]
      have huf : u.fst = t.fst := by
        have h1 : u.fst = t.fst ∨ u.fst = t.snd ∨ u.fst = t.thd := by
          simpa using (hmem_u u.fst).1 (by simp)
        have h2 : t.fst = u.fst ∨ t.fst = u.snd ∨ t.fst = u.thd := by
          simpa using (hmem_u t.fst).2 (by simp)
        have := u.fst_lt_snd; have := u.snd_lt_thd
        have := t.fst_lt_snd; have := t.snd_lt_thd
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
      have hut : u.thd = t.thd := by
        have h1 : u.thd = t.fst ∨ u.thd = t.snd ∨ u.thd = t.thd := by
          simpa using (hmem_u u.thd).1 (by simp)
        have h2 : t.thd = u.fst ∨ t.thd = u.snd ∨ t.thd = u.thd := by
          simpa using (hmem_u t.thd).2 (by simp)
        have := u.fst_lt_snd; have := u.snd_lt_thd
        have := t.fst_lt_snd; have := t.snd_lt_thd
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
      have hus : u.snd = t.snd := by
        have h1 : u.snd = t.fst ∨ u.snd = t.snd ∨ u.snd = t.thd := by
          simpa using (hmem_u u.snd).1 (by simp)
        have := u.fst_lt_snd; have := u.snd_lt_thd
        have := t.fst_lt_snd; have := t.snd_lt_thd
        rcases h1 with h1 | h1 | h1 <;> omega
      exact OrderedTriple.ext huf hus hut
  rw [← hrange, Set.ncard_range_of_injective hfinj, Nat.card_coe_set_eq, hCcard]

/-- **Deterministic adjacent-pair shortcut** (`main.tex`, Section 5.1): embedding the same
assignment `N` on `[n + 1] \ {i}` and `[n + 1] \ {i + 1}` automatically satisfies compatibility on
the overlap `[n + 1] \ {i, i + 1}`! -/
theorem areCompatibleOmit_adjacent_self (N : TripleAssignment (Fin n)) (i : Fin n) :
    AreCompatibleOmit N N i.castSucc i.succ := by
  intro t h1 h2 h3 h4 h5 h6
  unfold embedAssignmentOmit
  rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2, h3⟩),
    dite_eq_left_of_eq_true (eq_true ⟨h4, h5, h6⟩)]
  have hpred_eq : ∀ (x : Fin (n + 1)) (hxi : x ≠ i.castSucc) (hxs : x ≠ i.succ),
      omitIdx i.castSucc x hxi = omitIdx i.succ x hxs := by
    intro x hxi hxs
    apply Fin.ext
    have hne1 : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h)
    have hne2 : x.val ≠ i.val + 1 := fun h ↦ hxs (Fin.ext h)
    have hv1 : i.castSucc.val = i.val := rfl
    have hv2 : i.succ.val = i.val + 1 := rfl
    unfold omitIdx
    split_ifs <;> simp only [] at * <;> omega
  congr 2
  exact OrderedTriple.ext
    (hpred_eq t.fst h1 h4)
    (hpred_eq t.snd h2 h5)
    (hpred_eq t.thd h3 h6)

/-- Any completion of `mergeCompatibleOmit N₁ N₂ i j` using peak-pit rules on unassigned triples
defines a peak-pit Condorcet domain when `N₁` and `N₂` are peak-pit (`main.tex`, Algorithm 1). -/
theorem isPeakPitDomain_of_isCompletionOf {N₁ N₂ : TripleAssignment (Fin n)} {i j : Fin (n + 1)}
    (h1 : ∀ t, (N₁ t).IsPeakPit) (h2 : ∀ t, (N₂ t).IsPeakPit)
    {Nhat : TripleAssignment (Fin (n + 1))}
    (hcomp : IsCompletionOf Nhat (mergeCompatibleOmit N₁ N₂ i j))
    (hun : ∀ t ∈ unassignedTriples (mergeCompatibleOmit N₁ N₂ i j), (Nhat t).IsPeakPit) :
    IsPeakPitDomain (domainOfAssignment Nhat) := by
  rw [isPeakPitDomain_iff]
  refine ⟨Nhat, fun t ↦ ?_, rfl⟩
  cases hval : mergeCompatibleOmit N₁ N₂ i j t with
  | none => exact hun t (mem_unassignedTriples_iff.2 hval)
  | some rule =>
    rw [hcomp t rule hval]
    unfold mergeCompatibleOmit at hval
    cases hA : embedAssignmentOmit N₁ i t with
    | some rA =>
      rw [hA] at hval
      cases hval
      unfold embedAssignmentOmit at hA
      split_ifs at hA with hne
      · cases hA
        exact h1 _
    | none =>
      rw [hA, Option.none_or] at hval
      unfold embedAssignmentOmit at hval
      split_ifs at hval with hne
      · cases hval
        exact h2 _

/-- Pull back a ranking on `Fin (n + 1)` to `Fin n` by deleting alternative `i` via
`Fin.succAbove i`. -/
def pullbackRankingOmit (i : Fin (n + 1)) (r : Ranking (Fin (n + 1))) : Ranking (Fin n) where
  Prefers a b := r.Prefers (i.succAbove a) (i.succAbove b)
  irrefl _ := r.irrefl _
  trans _ _ _ := r.trans _ _ _
  total _ _ hab := r.total _ _ (fun h ↦ hab (Fin.succAbove_right_injective h))

theorem pullbackRankingOmit_prefers (i : Fin (n + 1)) (r : Ranking (Fin (n + 1))) (a b : Fin n) :
    (pullbackRankingOmit i r).Prefers a b ↔ r.Prefers (i.succAbove a) (i.succAbove b) := Iff.rfl

/-- For any completion `Nhat` of a compatible merge `mergeCompatibleOmit N₁ N₂ i j`, pulling back
every ranking in `domainOfAssignment Nhat` along `Fin.succAbove i` (resp. `Fin.succAbove j`)
yields a ranking in `domainOfAssignment N₁` (resp. `domainOfAssignment N₂`). -/
theorem pullback_mem_of_isCompletionOf {N₁ N₂ : TripleAssignment (Fin n)} {i j : Fin (n + 1)}
    (hcompat : AreCompatibleOmit N₁ N₂ i j)
    {Nhat : TripleAssignment (Fin (n + 1))}
    (hcomp : IsCompletionOf Nhat (mergeCompatibleOmit N₁ N₂ i j))
    {r : Ranking (Fin (n + 1))} (hr : r ∈ domainOfAssignment Nhat) :
    pullbackRankingOmit i r ∈ domainOfAssignment N₁ ∧
    pullbackRankingOmit j r ∈ domainOfAssignment N₂ := by
  have hmem : ∀ t : OrderedTriple (Fin (n + 1)),
      SatisfiesAxisRule r t.fst t.snd t.thd (Nhat t) := mem_domainOfAssignment_iff.1 hr
  constructor
  · rw [mem_domainOfAssignment_iff]
    intro t
    have hemb : embedAssignmentOmit N₁ i (pushforwardTripleOmit i t) = some (N₁ t) :=
      embedAssignmentOmit_pushforward N₁ i t
    have hmerge : mergeCompatibleOmit N₁ N₂ i j (pushforwardTripleOmit i t) = some (N₁ t) := by
      unfold mergeCompatibleOmit
      rw [hemb]; rfl
    have hrule : Nhat (pushforwardTripleOmit i t) = N₁ t := hcomp _ _ hmerge
    have hsat := hmem (pushforwardTripleOmit i t)
    rw [hrule] at hsat
    dsimp only [pushforwardTripleOmit] at hsat
    exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) (r₂ := pullbackRankingOmit i r) (N₁ t)
      Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat
  · rw [mem_domainOfAssignment_iff]
    intro t
    have hembB : embedAssignmentOmit N₂ j (pushforwardTripleOmit j t) = some (N₂ t) :=
      embedAssignmentOmit_pushforward N₂ j t
    have hmerge : mergeCompatibleOmit N₁ N₂ i j (pushforwardTripleOmit j t) = some (N₂ t) := by
      unfold mergeCompatibleOmit
      cases hA : embedAssignmentOmit N₁ i (pushforwardTripleOmit j t) with
      | none => rw [Option.none_or, hembB]
      | some rA =>
        have hne_i : (pushforwardTripleOmit j t).fst ≠ i ∧
            (pushforwardTripleOmit j t).snd ≠ i ∧ (pushforwardTripleOmit j t).thd ≠ i := by
          by_contra hnot
          have hnone : embedAssignmentOmit N₁ i (pushforwardTripleOmit j t) = none :=
            (embedAssignmentOmit_eq_none_iff N₁ i _).2 (by
              by_contra h'; push Not at h'; exact hnot h')
          rw [hnone] at hA; cases hA
        have heq := hcompat (pushforwardTripleOmit j t) hne_i.1 hne_i.2.1 hne_i.2.2
          (Fin.succAbove_ne j t.fst) (Fin.succAbove_ne j t.snd) (Fin.succAbove_ne j t.thd)
        rw [hA, hembB] at heq
        cases heq
        rfl
    have hrule : Nhat (pushforwardTripleOmit j t) = N₂ t := hcomp _ _ hmerge
    have hsat := hmem (pushforwardTripleOmit j t)
    rw [hrule] at hsat
    dsimp only [pushforwardTripleOmit] at hsat
    exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) (r₂ := pullbackRankingOmit j r) (N₂ t)
      Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat

end InductiveStep

end Papers.arxiv_2601_07336
