module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Li, Siyong Tao, "On the relations
   among algebraic models for the MinRank problem", arXiv:2609.07223,
   https://arxiv.org/abs/2609.07223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Order.Hom.PowersetCard

import TauCeti.Data.Finset.Sort

/-!
# Index Combinatorics for MinRank Algebraic Models

This module formalizes the subset and sign combinatorics on `Fin n` used across the Kipnis–Shamir,
Support Minors, and Grassmann–Plücker formulations of the MinRank problem in Peigen Li and Siyong
Tao, *"On the relations among algebraic models for the MinRank problem"* (`arXiv:2609.07223`), in
standard Lean axioms.

## Main declarations

* `sgnFinset`: the count `#{i ∈ S | i < j}` governing Laplace and Grassmann–Plücker signs, together
  with singleton, insertion, erasure, difference, and `orderEmbOfFin` evaluation lemmas.
* `topBlockT₀`: the terminal `r`-subset `T₀ = {n - r, ..., n - 1}` of `Fin n`.
* `singleReplaceT`, `isSingleReplaceT`, `singleReplaceEquiv`: the single-replacement `r`-subsets
  `T_{i, j} = (T₀ ∪ {j}) \ {n - r + i}` (`i : Fin r`, `j : Fin (n - r)`), injectivity, and
  explicit bijection with `Fin r × Fin (n - r)`.
* `singleSupportS`: the `(r + 1)`-subsets `S_j = {j} ∪ T₀` (`j : Fin (n - r)`), together with
  erasure and sign formulas.

## Source correspondence

* `Reg.tex`, Sections 1 and 3:
  - Sign exponent `\mathrm{sgn}(j, S)`: `sgnFinset`.
  - Terminal block `T_0 = \{n - r + 1, \dots, n\}`: `topBlockT₀`.
  - Single-replacement subsets `T_{i,j}`: `singleReplaceT`, `isSingleReplaceT`,
    `singleReplaceEquiv`.
  - Single-support subsets `S_j = \{j, n - r + 1, \dots, n\}`: `singleSupportS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07223

open Finset

/-! ### Index combinatorics on `Fin n` -/

section IndexCombinatorics

/-- The number of elements of `S` strictly smaller than `j`, giving the sign exponent in
row-0 Laplace expansions and support-minors / Grassmann–Plücker equations. -/
def sgnFinset {n : ℕ} (j : Fin n) (S : Finset (Fin n)) : ℕ :=
  (S.filter (· < j)).card

/-- Definitional equation for `sgnFinset`. -/
theorem sgnFinset_def {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    sgnFinset j S = (S.filter (· < j)).card := rfl

@[simp]
theorem sgnFinset_empty {n : ℕ} (j : Fin n) : sgnFinset j ∅ = 0 := by
  simp [sgnFinset]

@[simp]
theorem sgnFinset_singleton_self {n : ℕ} (j : Fin n) : sgnFinset j {j} = 0 := by
  simp [sgnFinset]

@[simp]
theorem sgnFinset_singleton_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    sgnFinset j {i} = 1 := by
  rw [sgnFinset, Finset.filter_singleton, ite_eq_left h, Finset.card_singleton]

@[simp]
theorem sgnFinset_singleton_of_le {n : ℕ} {i j : Fin n} (h : j ≤ i) :
    sgnFinset j {i} = 0 := by
  rw [sgnFinset, Finset.filter_singleton, ite_eq_right (not_lt.mpr h), Finset.card_empty]

@[simp]
theorem sgnFinset_insert_of_le {n : ℕ} {a j : Fin n} (S : Finset (Fin n)) (h : j ≤ a) :
    sgnFinset j (insert a S) = sgnFinset j S := by
  simp [sgnFinset, Finset.filter_insert, not_lt.mpr h]

@[simp]
theorem sgnFinset_insert_of_lt_of_notMem {n : ℕ} {a j : Fin n} {S : Finset (Fin n)}
    (hlt : a < j) (ha : a ∉ S) :
    sgnFinset j (insert a S) = sgnFinset j S + 1 := by
  simp [sgnFinset, Finset.filter_insert, hlt, ha]

theorem sgnFinset_insert_of_notMem {n : ℕ} {a j : Fin n} {S : Finset (Fin n)} (ha : a ∉ S) :
    sgnFinset j (insert a S) = if a < j then sgnFinset j S + 1 else sgnFinset j S := by
  split_ifs with h
  · exact sgnFinset_insert_of_lt_of_notMem h ha
  · exact sgnFinset_insert_of_le S (not_lt.mp h)

@[simp]
theorem sgnFinset_erase_self {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    sgnFinset j (S.erase j) = sgnFinset j S := by
  simp only [sgnFinset, Finset.filter_erase]
  exact congrArg Finset.card (Finset.erase_eq_of_notMem (by simp))

@[simp]
theorem sgnFinset_erase_of_le {n : ℕ} {a j : Fin n} (S : Finset (Fin n)) (h : j ≤ a) :
    sgnFinset j (S.erase a) = sgnFinset j S := by
  simp only [sgnFinset, Finset.filter_erase]
  exact congrArg Finset.card (Finset.erase_eq_of_notMem (by simp [not_lt.mpr h]))

theorem sgnFinset_erase_of_lt_of_mem_add {n : ℕ} {a j : Fin n} {S : Finset (Fin n)}
    (hlt : a < j) (ha : a ∈ S) :
    sgnFinset j (S.erase a) + 1 = sgnFinset j S := by
  simp only [sgnFinset, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hlt⟩)

@[simp]
theorem sgnFinset_erase_of_lt_of_mem {n : ℕ} {a j : Fin n} {S : Finset (Fin n)}
    (hlt : a < j) (ha : a ∈ S) :
    sgnFinset j (S.erase a) = sgnFinset j S - 1 := by
  have h := sgnFinset_erase_of_lt_of_mem_add hlt ha
  omega

theorem sgnFinset_sdiff_singleton {n : ℕ} (a j : Fin n) (S : Finset (Fin n)) :
    sgnFinset j (S \ {a}) = sgnFinset j (S.erase a) := by
  rw [Finset.sdiff_singleton_eq_erase]

theorem sgnFinset_sdiff_singleton_self {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    sgnFinset j (S \ {j}) = sgnFinset j S := by
  rw [Finset.sdiff_singleton_eq_erase, sgnFinset_erase_self]

theorem sgnFinset_orderEmbOfFin {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (m : Fin k) :
    sgnFinset (S.orderEmbOfFin hS m) S = m.val :=
  Finset.card_filter_lt_orderEmbOfFin S hS m

theorem sgnFinset_ofFinEmbEquiv_symm {n k : ℕ} (S : Set.powersetCard (Fin n) k) (m : Fin k) :
    sgnFinset (Set.powersetCard.ofFinEmbEquiv.symm S m) S.val = m.val := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact sgnFinset_orderEmbOfFin S.val S.prop m

theorem sgnFinset_lt_card_of_mem {n r : ℕ} (T : Set.powersetCard (Fin n) r)
    {x : Fin n} (hx : x ∈ T.val) : sgnFinset x T.val < r := by
  rw [sgnFinset_def]
  refine Nat.lt_of_lt_of_eq ?_ T.prop
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hm : x ∈ T.val.filter (· < x) := by rw [heq]; exact hx
  exact lt_irrefl _ (Finset.mem_filter.mp hm).2

/-- The terminal `r`-subset `T₀ = {n - r, ..., n - 1}` of `Fin n`. -/
def topBlockT₀ (n r : ℕ) (hrn : r ≤ n) : Set.powersetCard (Fin n) r :=
  TauCeti.topBlock (Nat.sub_add_cancel hrn)

theorem topBlockT₀_def (n r : ℕ) (hrn : r ≤ n) :
    topBlockT₀ n r hrn = TauCeti.topBlock (Nat.sub_add_cancel hrn) := rfl

/-- Membership in `topBlockT₀`: `j ∈ T₀` iff `n - r ≤ j.val`. -/
@[simp]
theorem mem_topBlockT₀_iff {n r : ℕ} (hrn : r ≤ n) {j : Fin n} :
    j ∈ topBlockT₀ n r hrn ↔ n - r ≤ j.val :=
  TauCeti.mem_topBlock (Nat.sub_add_cancel hrn)

/-- Increasing enumeration of `topBlockT₀`: the `i`-th element is `n - r + i`. -/
@[simp]
theorem ofFinEmbEquiv_symm_topBlockT₀ {n r : ℕ} (hrn : r ≤ n) (i : Fin r) :
    Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ n r hrn) i =
      ⟨n - r + i.val, by omega⟩ :=
  Fin.ext (TauCeti.val_ofFinEmbEquiv_symm_topBlock (Nat.sub_add_cancel hrn) i)

/-- Increasing enumeration of `topBlockT₀ r r le_rfl` is the identity on `Fin r`. -/
@[simp]
theorem ofFinEmbEquiv_symm_topBlockT₀_self (r : ℕ) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ r r le_rfl)) = id := by
  ext a
  simp

/-- The single-replacement `r`-subset `T_{i, j} = (T₀ ∪ {j}) \ {n - r + i}` of `Fin n`. -/
def singleReplaceT (n r : ℕ) (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r)) :
    Set.powersetCard (Fin n) r :=
  ⟨insert (Fin.castLE (Nat.sub_le n r) j)
      ((topBlockT₀ n r hrn).val.erase ⟨n - r + i.val, by omega⟩), by
    have hmem : (⟨n - r + i.val, by omega⟩ : Fin n) ∈ (topBlockT₀ n r hrn).val :=
      (mem_topBlockT₀_iff hrn).mpr (Nat.le_add_right _ _)
    have hnot : Fin.castLE (Nat.sub_le n r) j ∉
        (topBlockT₀ n r hrn).val.erase ⟨n - r + i.val, by omega⟩ := by
      intro hc
      have h1 := (mem_topBlockT₀_iff hrn).mp (Finset.mem_of_mem_erase hc)
      simp only [Fin.val_castLE] at h1
      omega
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_of_mem hmem, (topBlockT₀ n r hrn).prop]
    have hrpos : 0 < r := i.pos
    omega⟩

theorem singleReplaceT_def (n r : ℕ) (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r)) :
    (singleReplaceT n r hrn i j).val =
      insert (Fin.castLE (Nat.sub_le n r) j)
        ((topBlockT₀ n r hrn).val.erase ⟨n - r + i.val, by omega⟩) := rfl

/-- Membership characterization for `singleReplaceT`. -/
@[simp]
theorem mem_singleReplaceT_iff {n r : ℕ} (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r))
    (x : Fin n) :
    x ∈ singleReplaceT n r hrn i j ↔
      x.val = j.val ∨ (n - r ≤ x.val ∧ x.val ≠ n - r + i.val) := by
  change x ∈ insert (Fin.castLE (Nat.sub_le n r) j)
    ((topBlockT₀ n r hrn).val.erase ⟨n - r + i.val, by omega⟩) ↔ _
  simp only [Finset.mem_insert, Finset.mem_erase, Set.powersetCard.mem_coe_iff,
    mem_topBlockT₀_iff hrn, ne_eq, Fin.ext_iff, Fin.val_castLE]
  tauto

/-- Every single-replacement subset `T_{i, j}` differs from `T₀`. -/
@[simp]
theorem singleReplaceT_ne_topBlockT₀ (n r : ℕ) (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r)) :
    singleReplaceT n r hrn i j ≠ topBlockT₀ n r hrn := by
  intro h
  have hj : Fin.castLE (Nat.sub_le n r) j ∈ topBlockT₀ n r hrn := by
    rw [← h, mem_singleReplaceT_iff]
    exact Or.inl rfl
  rw [mem_topBlockT₀_iff] at hj
  simp only [Fin.val_castLE] at hj
  omega

/-- The map `(i, j) ↦ T_{i, j}` is injective. -/
theorem singleReplaceT_injective (n r : ℕ) (hrn : r ≤ n) :
    Function.Injective (fun p : Fin r × Fin (n - r) => singleReplaceT n r hrn p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only at h
  have hi₁ := i₁.isLt
  have hi₂ := i₂.isLt
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hj : Fin.castLE (Nat.sub_le n r) j₁ ∈ singleReplaceT n r hrn i₂ j₂ := by
    rw [← h, mem_singleReplaceT_iff]
    exact Or.inl rfl
  rw [mem_singleReplaceT_iff] at hj
  rcases hj with hj | ⟨hj, _⟩
  · have hj_eq : j₁ = j₂ := Fin.ext hj
    subst hj_eq
    have hi : (⟨n - r + i₂.val, by omega⟩ : Fin n) ∉ singleReplaceT n r hrn i₁ j₁ := by
      rw [h, mem_singleReplaceT_iff]
      intro hc
      rcases hc with hc | ⟨_, hc⟩
      · change n - r + i₂.val = j₁.val at hc
        omega
      · exact hc rfl
    rw [mem_singleReplaceT_iff] at hi
    dsimp only at hi
    have hi_eq : i₁ = i₂ := by
      ext
      by_contra hne
      exact hi (Or.inr ⟨Nat.le_add_right _ _, fun he => hne (by omega)⟩)
    simp [hi_eq]
  · simp only [Fin.val_castLE] at hj
    omega

/-- Predicate identifying `r`-subsets of `Fin n` of the form `T_{i, j}`. -/
def isSingleReplaceT (n r : ℕ) (hrn : r ≤ n) (T : Set.powersetCard (Fin n) r) : Prop :=
  ∃ i j, T = singleReplaceT n r hrn i j

theorem isSingleReplaceT_def (n r : ℕ) (hrn : r ≤ n) (T : Set.powersetCard (Fin n) r) :
    isSingleReplaceT n r hrn T ↔ ∃ i j, T = singleReplaceT n r hrn i j := Iff.rfl

theorem isSingleReplaceT.ne_topBlockT₀ {n r : ℕ} {hrn : r ≤ n}
    {T : Set.powersetCard (Fin n) r} (hT : isSingleReplaceT n r hrn T) :
    T ≠ topBlockT₀ n r hrn := by
  rcases hT with ⟨i, j, rfl⟩
  exact singleReplaceT_ne_topBlockT₀ n r hrn i j

/-- Equivalence between `Fin r × Fin (n - r)` and single-replacement `r`-subsets `T_{i, j}`. -/
noncomputable def singleReplaceEquiv (n r : ℕ) (hrn : r ≤ n) :
    Fin r × Fin (n - r) ≃ {T : Set.powersetCard (Fin n) r // isSingleReplaceT n r hrn T} :=
  Equiv.ofBijective
    (fun p => ⟨singleReplaceT n r hrn p.1 p.2, p.1, p.2, rfl⟩)
    ⟨fun _ _ h => singleReplaceT_injective n r hrn (congrArg Subtype.val h),
     fun ⟨_, i, j, rfl⟩ => ⟨(i, j), rfl⟩⟩

@[simp]
theorem singleReplaceEquiv_apply (n r : ℕ) (hrn : r ≤ n) (p : Fin r × Fin (n - r)) :
    (singleReplaceEquiv n r hrn p).1 = singleReplaceT n r hrn p.1 p.2 := rfl

@[simp]
theorem singleReplaceEquiv_symm_apply (n r : ℕ) (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r))
    (h : isSingleReplaceT n r hrn (singleReplaceT n r hrn i j)) :
    (singleReplaceEquiv n r hrn).symm ⟨singleReplaceT n r hrn i j, h⟩ = (i, j) := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- Increasing enumeration of `singleReplaceT` when `r = r' + 1`. -/
theorem ofFinEmbEquiv_symm_singleReplaceT {n r' : ℕ} (hrn : r' + 1 ≤ n) (i : Fin (r' + 1))
    (j : Fin (n - (r' + 1))) :
    (Set.powersetCard.ofFinEmbEquiv.symm (singleReplaceT n (r' + 1) hrn i j) :
        Fin (r' + 1) → Fin n) =
      Fin.cases (Fin.castLE (Nat.sub_le n (r' + 1)) j) (fun k =>
        ⟨n - (r' + 1) + (i.succAbove k).val, by have := (i.succAbove k).isLt; omega⟩) := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  refine (Finset.orderEmbOfFin_unique (singleReplaceT n (r' + 1) hrn i j).prop ?_ ?_).symm
  · intro m
    cases m using Fin.cases with
    | zero =>
      change Fin.castLE (Nat.sub_le n (r' + 1)) j ∈ singleReplaceT n (r' + 1) hrn i j
      rw [mem_singleReplaceT_iff]
      exact Or.inl rfl
    | succ k =>
      have hkl := (i.succAbove k).isLt
      change (⟨n - (r' + 1) + (i.succAbove k).val, by omega⟩ : Fin n) ∈
        singleReplaceT n (r' + 1) hrn i j
      rw [mem_singleReplaceT_iff]
      refine Or.inr ⟨Nat.le_add_right _ _, fun h => ?_⟩
      dsimp only at h
      exact i.succAbove_ne k (Fin.ext (by omega))
  · intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ k =>
        have hkl := (i.succAbove k).isLt
        have hjlt := j.isLt
        change Fin.castLE (Nat.sub_le n (r' + 1)) j <
          ⟨n - (r' + 1) + (i.succAbove k).val, by omega⟩
        rw [Fin.lt_def, Fin.val_castLE]
        dsimp only
        omega
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.succ_pos a').not_gt
      | succ b' =>
        have hlt : a' < b' := Fin.succ_lt_succ_iff.mp hab
        have hs : i.succAbove a' < i.succAbove b' := Fin.strictMono_succAbove i hlt
        have ha' := (i.succAbove a').isLt
        have hb' := (i.succAbove b').isLt
        change (⟨n - (r' + 1) + (i.succAbove a').val, by omega⟩ : Fin n) <
          ⟨n - (r' + 1) + (i.succAbove b').val, by omega⟩
        rw [Fin.lt_def] at hs ⊢
        dsimp only
        omega

/-- The single-element support `(r + 1)`-subset `S_j = {j} ∪ T₀` of `Fin n`, for `r < n`. -/
def singleSupportS (n r : ℕ) (hrn : r < n) (j : Fin (n - r)) :
    Set.powersetCard (Fin n) (r + 1) :=
  ⟨insert (Fin.castLE (Nat.sub_le n r) j) (topBlockT₀ n r hrn.le).val, by
    have hnot : Fin.castLE (Nat.sub_le n r) j ∉ (topBlockT₀ n r hrn.le).val := by
      rw [Set.powersetCard.mem_coe_iff, mem_topBlockT₀_iff]
      simp only [Fin.val_castLE]
      omega
    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot,
      (topBlockT₀ n r hrn.le).prop]⟩

theorem singleSupportS_def (n r : ℕ) (hrn : r < n) (j : Fin (n - r)) :
    (singleSupportS n r hrn j).val =
      insert (Fin.castLE (Nat.sub_le n r) j) (topBlockT₀ n r hrn.le).val := rfl

/-- Membership characterization for `singleSupportS`. -/
@[simp]
theorem mem_singleSupportS_iff {n r : ℕ} (hrn : r < n) (j : Fin (n - r)) (x : Fin n) :
    x ∈ singleSupportS n r hrn j ↔ x.val = j.val ∨ n - r ≤ x.val := by
  change x ∈ insert (Fin.castLE (Nat.sub_le n r) j) (topBlockT₀ n r hrn.le).val ↔ _
  rw [Finset.mem_insert, Set.powersetCard.mem_coe_iff, mem_topBlockT₀_iff hrn.le,
    Fin.ext_iff, Fin.val_castLE]

/-- Increasing enumeration of `S_j = {j} ∪ T₀` equals `Fin.cons j` prepended to `T₀`. -/
theorem ofFinEmbEquiv_symm_singleSupportS {n r : ℕ} (hrlt : r < n) (j : Fin (n - r)) :
    (Set.powersetCard.ofFinEmbEquiv.symm (singleSupportS n r hrlt j) : Fin (r + 1) → Fin n) =
      Fin.cons (Fin.castLE (Nat.sub_le n r) j)
        (Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ n r hrlt.le)) := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  refine (Finset.orderEmbOfFin_unique (singleSupportS n r hrlt j).prop ?_ ?_).symm
  · intro m
    cases m using Fin.cases with
    | zero =>
      change Fin.castLE (Nat.sub_le n r) j ∈ singleSupportS n r hrlt j
      rw [mem_singleSupportS_iff]
      exact Or.inl rfl
    | succ k =>
      rw [Fin.cons_succ, ofFinEmbEquiv_symm_topBlockT₀ hrlt.le k]
      change (⟨n - r + k.val, by omega⟩ : Fin n) ∈ singleSupportS n r hrlt j
      rw [mem_singleSupportS_iff]
      exact Or.inr (Nat.le_add_right _ _)
  · intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ k =>
        simp only [Fin.cons_zero, Fin.cons_succ, ofFinEmbEquiv_symm_topBlockT₀]
        change Fin.castLE (Nat.sub_le n r) j < ⟨n - r + k.val, by omega⟩
        rw [Fin.lt_def, Fin.val_castLE]
        have hj := j.isLt
        dsimp only
        omega
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.succ_pos a').not_gt
      | succ b' =>
        simp only [Fin.cons_succ, ofFinEmbEquiv_symm_topBlockT₀]
        have hlt : a' < b' := Fin.succ_lt_succ_iff.mp hab
        change (⟨n - r + a'.val, by omega⟩ : Fin n) < ⟨n - r + b'.val, by omega⟩
        rw [Fin.lt_def]
        dsimp only
        omega

/-- Erasing `j` from `S_j` recovers `T₀`. -/
@[simp]
theorem erase_singleSupportS_left {n r : ℕ} (hrn : r < n) (j : Fin (n - r)) :
    (singleSupportS n r hrn j).val.erase (Fin.castLE (Nat.sub_le n r) j) =
      (topBlockT₀ n r hrn.le).val := by
  have hnot : Fin.castLE (Nat.sub_le n r) j ∉ (topBlockT₀ n r hrn.le).val := by
    rw [Set.powersetCard.mem_coe_iff, mem_topBlockT₀_iff]
    simp only [Fin.val_castLE]
    omega
  exact Finset.erase_insert hnot

/-- Erasing `n - r + i` from `S_j` recovers `T_{i, j}`. -/
@[simp]
theorem erase_singleSupportS_right {n r : ℕ} (hrn : r < n) (i : Fin r) (j : Fin (n - r)) :
    (singleSupportS n r hrn j).val.erase ⟨n - r + i.val, by omega⟩ =
      (singleReplaceT n r hrn.le i j).val := by
  have hi := i.isLt
  have hj := j.isLt
  ext x
  simp only [Finset.mem_erase, Set.powersetCard.mem_coe_iff, mem_singleSupportS_iff,
    mem_singleReplaceT_iff, ne_eq, Fin.ext_iff]
  omega

/-- No element of `S_j` precedes `j`, so `sgnFinset j S_j = 0`. -/
@[simp]
theorem sgnFinset_singleSupportS_left {n r : ℕ} (hrn : r < n) (j : Fin (n - r)) :
    sgnFinset (Fin.castLE (Nat.sub_le n r) j) (singleSupportS n r hrn j).val = 0 := by
  rw [sgnFinset_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  have hmem : x.val = j.val ∨ n - r ≤ x.val := (mem_singleSupportS_iff hrn j x).mp hx
  rw [not_lt, Fin.le_def, Fin.val_castLE]
  omega

/-- Exactly `i + 1` elements of `S_j` precede `n - r + i` (`j` and `n - r, ..., n - r + i - 1`). -/
@[simp]
theorem sgnFinset_singleSupportS_right {n r : ℕ} (hrn : r < n) (i : Fin r) (j : Fin (n - r)) :
    sgnFinset ⟨n - r + i.val, by omega⟩ (singleSupportS n r hrn j).val = i.val + 1 := by
  rw [sgnFinset_def]
  have hi := i.isLt
  have hj := j.isLt
  have hcard :
      ((singleSupportS n r hrn j).val.filter
        (· < (⟨n - r + i.val, by omega⟩ : Fin n))).card =
        (Finset.univ : Finset (Fin (i.val + 1))).card := by
    refine Finset.card_bij
      (fun x hx =>
        if h : x.val = j.val then 0 else ⟨x.val - (n - r) + 1, by
          have hx' := Finset.mem_filter.mp hx
          have hmem := (mem_singleSupportS_iff hrn j x).mp hx'.1
          have hlt : x.val < n - r + i.val := hx'.2
          omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_filter.mp hx₁
      have hx₂' := Finset.mem_filter.mp hx₂
      have hm₁ := (mem_singleSupportS_iff hrn j x₁).mp hx₁'.1
      have hm₂ := (mem_singleSupportS_iff hrn j x₂).mp hx₂'.1
      split_ifs at heq with h1 h2
      · exact Fin.ext (h1.trans h2.symm)
      · have h0 := congrArg Fin.val heq
        simp only [Fin.val_zero] at h0
        omega
      · have h0 := congrArg Fin.val heq
        simp only [Fin.val_zero] at h0
        omega
      · have h0 := congrArg Fin.val heq
        change x₁.val - (n - r) + 1 = x₂.val - (n - r) + 1 at h0
        ext
        omega
    · intro k _
      cases k using Fin.cases with
      | zero =>
        refine ⟨Fin.castLE (Nat.sub_le n r) j, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨(mem_singleSupportS_iff hrn j _).mpr (Or.inl rfl), ?_⟩
          change j.val < n - r + i.val
          omega
        · simp
      | succ k' =>
        have hk' := k'.isLt
        refine ⟨⟨n - r + k'.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨(mem_singleSupportS_iff hrn j _).mpr (Or.inr (Nat.le_add_right _ _)), ?_⟩
          change n - r + k'.val < n - r + i.val
          omega
        · have hne : n - r + k'.val ≠ j.val := by omega
          rw [dite_eq_right hne]
          ext
          change n - r + k'.val - (n - r) + 1 = k'.val + 1
          omega
  simpa using hcard

end IndexCombinatorics

end Papers.arxiv_2609_07223
