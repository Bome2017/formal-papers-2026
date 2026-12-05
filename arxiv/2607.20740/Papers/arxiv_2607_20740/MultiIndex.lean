module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Multi-Indices, Locations Sets, and Finite-Set Möbius Decomposition

This module formalizes the multi-index combinatorics and inclusion-exclusion decomposition used in
Kaja Krhac and Frederic P. Schuller, *High-resolution decomposition of canonical Hamiltonian
systems* (`arXiv:2607.20740v1`):

1. **Strictly increasing multi-indices**: `MultiIndex N r` (`\mathcal{I}(r)`) and
   `TotalMultiIndex N` (`\mathcal{I} = \bigcup_{r=1}^N \mathcal{I}(r)`), with `Fintype` instances,
   cardinality formulas `card_multiIndex` (`\binom{N}{r}`) and `card_totalMultiIndex` (`2^N - 1`),
   and lexicographic ordering.
2. **Locations sets and sorted unions**: `locationsSet i j` (`L_{i,j}`) recording common factor
   positions between two multi-indices `i` and `j`, and `solderUnion i j` giving the strictly
   increasing union multi-index for soldered bundle bases.
3. **Finite-set Möbius inclusion-exclusion**: `mobiusComponent Φ S` and
   `sum_mobiusComponent_eq` / `mobiusComponent_eq_zero_of_eq`, establishing existence and
   uniqueness of rank-`r` interaction functions vanishing on lower-rank coordinate slices.

## Main declarations

- `Papers.«arxiv-2607.20740».MultiIndex`, `Papers.«arxiv-2607.20740».TotalMultiIndex`.
- `Papers.«arxiv-2607.20740».card_multiIndex`, `Papers.«arxiv-2607.20740».card_totalMultiIndex`.
- `Papers.«arxiv-2607.20740».locationsSet`, `Papers.«arxiv-2607.20740».solderUnion`.
- `Papers.«arxiv-2607.20740».mobiusComponent`, `Papers.«arxiv-2607.20740».sum_mobiusComponent_eq`,
  `Papers.«arxiv-2607.20740».mobiusComponent_eq_zero_of_eq`,
  `Papers.«arxiv-2607.20740».eq_mobiusComponent_of_sum_eq`.

## Source correspondence

- `main.tex`: Section 1 (multi-index notation `\mathcal{I}(r)` and
  `\mathcal{I}`), Section 3.4 (`\label{locationsset}`), Section 4.1 (`\label{Hdecomp}`).
-/

@[expose] public section

namespace Papers.arxiv_2607_20740

open Finset

/-! ### Strictly increasing multi-indices -/

/-- A strictly increasing multi-index `i : Fin r → Fin N` (`i ∈ \mathcal{I}(r)`). -/
abbrev MultiIndex (N r : ℕ) : Type :=
  { i : Fin r → Fin N // StrictMono i }

/-- Extensionality for `MultiIndex N r`. -/
@[ext]
theorem MultiIndex.ext {N r : ℕ} {i j : MultiIndex N r} (h : ∀ k, i.1 k = j.1 k) : i = j :=
  Subtype.ext (funext h)

/-- The image finset of a strictly increasing multi-index `i : MultiIndex N r` in `Fin N`. -/
def MultiIndex.toFinset {N r : ℕ} (i : MultiIndex N r) : Finset (Fin N) :=
  univ.image i.1

theorem MultiIndex.toFinset_def {N r : ℕ} (i : MultiIndex N r) :
    i.toFinset = univ.image i.1 :=
  rfl

/-- Membership in `i.toFinset` is membership in the range of `i.1`. -/
@[simp, grind =]
theorem MultiIndex.mem_toFinset {N r : ℕ} (i : MultiIndex N r) (n : Fin N) :
    n ∈ i.toFinset ↔ ∃ k : Fin r, i.1 k = n := by
  simp [MultiIndex.toFinset]

/-- The image finset of `i : MultiIndex N r` has cardinality `r`. -/
@[simp]
theorem MultiIndex.card_toFinset {N r : ℕ} (i : MultiIndex N r) :
    i.toFinset.card = r := by
  rw [MultiIndex.toFinset, card_image_of_injective _ i.2.injective, card_fin]

/-- Equivalence between `MultiIndex N r` and `r`-element subsets of `Fin N`. -/
def multiIndexEquivFinset (N r : ℕ) :
    MultiIndex N r ≃ { s : Finset (Fin N) // s.card = r } where
  toFun i := ⟨i.toFinset, i.card_toFinset⟩
  invFun s :=
    ⟨fun k ↦ s.1.orderEmbOfFin s.2 k, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv i := by
    apply MultiIndex.ext
    intro k
    have h := Finset.orderEmbOfFin_unique' (f := OrderEmbedding.ofStrictMono i.1 i.2)
      i.card_toFinset (fun a ↦ (i.mem_toFinset (i.1 a)).mpr ⟨a, rfl⟩)
    exact DFunLike.congr_fun h.symm k
  right_inv s := by
    apply Subtype.ext
    ext n
    simp only [MultiIndex.mem_toFinset]
    constructor
    · rintro ⟨k, rfl⟩
      exact orderEmbOfFin_mem s.1 s.2 k
    · intro hn
      have hr : n ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hn
      exact hr

/-- `MultiIndex N r` has cardinality `Nat.choose N r`. -/
@[simp]
theorem card_multiIndex (N r : ℕ) :
    Fintype.card (MultiIndex N r) = Nat.choose N r := by
  rw [Fintype.card_congr (multiIndexEquivFinset N r), Fintype.card_subtype]
  have h := Finset.card_powersetCard r (univ : Finset (Fin N))
  simp [h]

/-- The total index set `\mathcal{I} = \bigcup_{r=1}^N \mathcal{I}(r)` of non-empty strictly
increasing multi-indices in `Fin N`. -/
abbrev TotalMultiIndex (N : ℕ) : Type :=
  Σ r : { r : ℕ // 1 ≤ r ∧ r ≤ N }, MultiIndex N r.1

/-- Equivalence between `TotalMultiIndex N` and nonempty subsets of `Fin N`. -/
def totalMultiIndexEquivNonemptyFinset (N : ℕ) :
    TotalMultiIndex N ≃ { s : Finset (Fin N) // s.Nonempty } where
  toFun idx := ⟨idx.2.toFinset, by
    rw [← Finset.card_pos, idx.2.card_toFinset]
    have := idx.1.2.1
    omega⟩
  invFun s :=
    ⟨⟨s.1.card, Nat.succ_le_of_lt (Finset.card_pos.mpr s.2),
      le_trans (card_le_univ s.1) (by simp)⟩,
      (multiIndexEquivFinset N s.1.card).symm ⟨s.1, rfl⟩⟩
  left_inv idx := by
    rcases idx with ⟨⟨r, hr1, hr2⟩, i⟩
    change MultiIndex N r at i
    have hc : i.toFinset.card = r := i.card_toFinset
    refine Sigma.ext (Subtype.ext hc) ?_
    have hl := (multiIndexEquivFinset N r).left_inv i
    have hsymm : ∀ (r' : ℕ) (h : i.toFinset.card = r'),
        ((multiIndexEquivFinset N i.toFinset.card).symm ⟨i.toFinset, rfl⟩ :
          MultiIndex N i.toFinset.card) ≍
        ((multiIndexEquivFinset N r').symm ⟨i.toFinset, h⟩ : MultiIndex N r') := by
      intro r' h
      cases h
      exact HEq.rfl
    exact (hsymm r hc).trans (heq_of_eq hl)
  right_inv s := by
    apply Subtype.ext
    ext n
    change n ∈ ((multiIndexEquivFinset N s.1.card).symm ⟨s.1, rfl⟩).toFinset ↔ n ∈ s.1
    have h := congrArg Subtype.val ((multiIndexEquivFinset N s.1.card).right_inv ⟨s.1, rfl⟩)
    exact Iff.of_eq (congrArg (n ∈ ·) h)

/-- `Fintype` instance on `TotalMultiIndex N` induced by nonempty subsets of `Fin N`. -/
noncomputable instance instFintypeTotalMultiIndex (N : ℕ) : Fintype (TotalMultiIndex N) :=
  Fintype.ofEquiv _ (totalMultiIndexEquivNonemptyFinset N).symm

/-- `TotalMultiIndex N` has cardinality `2 ^ N - 1`. -/
@[simp]
theorem card_totalMultiIndex (N : ℕ) :
    Fintype.card (TotalMultiIndex N) = 2 ^ N - 1 := by
  rw [Fintype.card_congr (totalMultiIndexEquivNonemptyFinset N), Fintype.card_subtype]
  have hne : (univ.filter fun s : Finset (Fin N) ↦ s.Nonempty) =
      (univ : Finset (Finset (Fin N))).erase ∅ := by
    ext s
    simp [Finset.nonempty_iff_ne_empty]
  rw [hne, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Lexicographic comparison on `TotalMultiIndex N` induced by list lexicographic order on
sorted multi-indices. -/
def TotalMultiIndex.toList {N : ℕ} (idx : TotalMultiIndex N) : List (Fin N) :=
  List.ofFn idx.2.1

theorem TotalMultiIndex.toList_injective {N : ℕ} :
    Function.Injective (TotalMultiIndex.toList (N := N)) := by
  intro a b h
  have hlen : a.1.1 = b.1.1 := by
    have := congrArg List.length h
    simpa [TotalMultiIndex.toList] using this
  rcases a with ⟨⟨ra, hra1, hra2⟩, ia⟩
  rcases b with ⟨⟨rb, hrb1, hrb2⟩, ib⟩
  dsimp at hlen
  subst hlen
  refine Sigma.ext rfl (heq_of_eq (MultiIndex.ext fun k ↦ ?_))
  have hk := congrArg (fun l : List (Fin N) ↦ l[k.1]?) h
  simpa [TotalMultiIndex.toList] using hk

/-- Lexicographic linear order on `TotalMultiIndex N` matching `\bigolist^{\mathrm{lex}}`. -/
noncomputable instance instLinearOrderTotalMultiIndex (N : ℕ) :
    LinearOrder (TotalMultiIndex N) :=
  LinearOrder.lift' TotalMultiIndex.toList TotalMultiIndex.toList_injective

/-- The rank-one multi-index `(n)` in `TotalMultiIndex N` for `n : Fin N` (requiring `1 ≤ N`). -/
def singletonMultiIndex {N : ℕ} [NeZero N] (n : Fin N) : TotalMultiIndex N :=
  ⟨⟨1, le_rfl, Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))⟩,
    ⟨fun _ ↦ n, fun a b hab ↦ absurd (Subsingleton.elim a b) (ne_of_lt hab)⟩⟩

@[simp]
theorem singletonMultiIndex_fst {N : ℕ} [NeZero N] (n : Fin N) :
    (singletonMultiIndex n).1.1 = 1 :=
  rfl

@[simp]
theorem singletonMultiIndex_apply {N : ℕ} [NeZero N] (n : Fin N) (k : Fin 1) :
    (singletonMultiIndex n).2.1 k = n :=
  rfl

/-! ### Locations sets and sorted unions for soldered bundles -/

/-- The locations set `L_{i,j} = {(a, b) ∈ Fin r × Fin s | i_a = j_b}` recording positions of
common factor indices in two multi-indices `i` and `j`. -/
def locationsSet {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s) :
    Finset (Fin r × Fin s) :=
  univ.filter fun p ↦ i.1 p.1 = j.1 p.2

theorem locationsSet_def {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s) :
    locationsSet i j = univ.filter fun p ↦ i.1 p.1 = j.1 p.2 :=
  rfl

/-- Membership characterization for `locationsSet`. -/
@[simp, grind =]
theorem mem_locationsSet {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s)
    (p : Fin r × Fin s) :
    p ∈ locationsSet i j ↔ i.1 p.1 = j.1 p.2 := by
  simp [locationsSet]

/-- The union finset of indices appearing in `i` or `j`. -/
def unionFinset {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s) : Finset (Fin N) :=
  i.toFinset ∪ j.toFinset

theorem unionFinset_def {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s) :
    unionFinset i j = i.toFinset ∪ j.toFinset :=
  rfl

/-- The strictly increasing union multi-index `k` enumerating `{i_1, ..., i_r} ∪ {j_1, ..., j_s}`.
-/
def solderUnion {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s) :
    MultiIndex N (unionFinset i j).card :=
  (multiIndexEquivFinset N (unionFinset i j).card).symm ⟨unionFinset i j, rfl⟩

/-- Every entry of `solderUnion i j` belongs either to `i` or to `j`. -/
theorem mem_solderUnion_cases {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s)
    (m : Fin (unionFinset i j).card) :
    (∃ a : Fin r, i.1 a = (solderUnion i j).1 m) ∨
      (∃ b : Fin s, j.1 b = (solderUnion i j).1 m) := by
  have hm : (solderUnion i j).1 m ∈ unionFinset i j :=
    orderEmbOfFin_mem (unionFinset i j) rfl m
  dsimp only [unionFinset] at hm
  rw [mem_union, MultiIndex.mem_toFinset, MultiIndex.mem_toFinset] at hm
  exact hm

/-- Every entry of `i` appears uniquely in `solderUnion i j`. -/
theorem existsUnique_solderUnion_left {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s)
    (a : Fin r) :
    ∃! m : Fin (unionFinset i j).card, (solderUnion i j).1 m = i.1 a := by
  have ha : i.1 a ∈ unionFinset i j :=
    mem_union_left _ ((i.mem_toFinset (i.1 a)).mpr ⟨a, rfl⟩)
  have hr : i.1 a ∈ Set.range ((unionFinset i j).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact ha
  rcases hr with ⟨m, hm⟩
  exact ⟨m, hm, fun m' hm' ↦ (solderUnion i j).2.injective (hm'.trans hm.symm)⟩

/-- Every entry of `j` appears uniquely in `solderUnion i j`. -/
theorem existsUnique_solderUnion_right {N r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s)
    (b : Fin s) :
    ∃! m : Fin (unionFinset i j).card, (solderUnion i j).1 m = j.1 b := by
  have hb : j.1 b ∈ unionFinset i j :=
    mem_union_right _ ((j.mem_toFinset (j.1 b)).mpr ⟨b, rfl⟩)
  have hr : j.1 b ∈ Set.range ((unionFinset i j).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hb
  rcases hr with ⟨m, hm⟩
  exact ⟨m, hm, fun m' hm' ↦ (solderUnion i j).2.injective (hm'.trans hm.symm)⟩

/-! ### Finite-set Möbius inclusion-exclusion for energy storage decomposition -/

/-- Restrict a tuple `z : ∀ n : Fin N, α n` to the coordinate subset `S`, filling the complement
with a reference tuple `z₀`. -/
def restrictTuple {N : ℕ} {α : Fin N → Type*} [DecidableEq (Fin N)]
    (S : Finset (Fin N)) (z z₀ : ∀ n, α n) (n : Fin N) : α n :=
  if n ∈ S then z n else z₀ n

@[simp]
theorem restrictTuple_of_mem {N : ℕ} {α : Fin N → Type*} [DecidableEq (Fin N)]
    {S : Finset (Fin N)} {z z₀ : ∀ n, α n} {n : Fin N} (hn : n ∈ S) :
    restrictTuple S z z₀ n = z n :=
  ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem restrictTuple_of_notMem {N : ℕ} {α : Fin N → Type*} [DecidableEq (Fin N)]
    {S : Finset (Fin N)} {z z₀ : ∀ n, α n} {n : Fin N} (hn : n ∉ S) :
    restrictTuple S z z₀ n = z₀ n :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

@[simp]
theorem restrictTuple_univ {N : ℕ} {α : Fin N → Type*} [DecidableEq (Fin N)]
    (z z₀ : ∀ n, α n) :
    restrictTuple univ z z₀ = z := by
  ext n
  simp

@[simp]
theorem restrictTuple_empty {N : ℕ} {α : Fin N → Type*} [DecidableEq (Fin N)]
    (z z₀ : ∀ n, α n) :
    restrictTuple ∅ z z₀ = z₀ := by
  ext n
  simp

/-- The Möbius inclusion-exclusion component `H_S` of a set function `Φ : Finset (Fin N) → G`
supported on nonempty subsets. -/
def mobiusComponent {N : ℕ} {G : Type*} [AddCommGroup G]
    (Φ : Finset (Fin N) → G) (S : Finset (Fin N)) : G :=
  ∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - J.card) • Φ J

theorem mobiusComponent_def {N : ℕ} {G : Type*} [AddCommGroup G]
    (Φ : Finset (Fin N) → G) (S : Finset (Fin N)) :
    mobiusComponent Φ S =
      ∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - J.card) • Φ J :=
  rfl

/-- **Möbius inversion reconstruction**: summing `mobiusComponent Φ T` over all nonempty subsets
`T ⊆ S` recovers `Φ S` whenever `Φ ∅ = 0`. -/
theorem sum_mobiusComponent_eq {N : ℕ} {G : Type*} [AddCommGroup G]
    (Φ : Finset (Fin N) → G) (hΦ0 : Φ ∅ = 0) (S : Finset (Fin N)) :
    (∑ T ∈ S.powerset.filter Finset.Nonempty, mobiusComponent Φ T) = Φ S := by
  classical
  simp only [mobiusComponent, sum_filter]
  have hrewrite_inner : ∀ T ∈ S.powerset,
      (if T.Nonempty then ∑ J ∈ T.powerset,
        if J.Nonempty then (-1 : ℤ) ^ (T.card - J.card) • Φ J else 0 else 0) =
      ∑ J ∈ S.powerset, if T.Nonempty ∧ J ⊆ T ∧ J.Nonempty then
        (-1 : ℤ) ^ (T.card - J.card) • Φ J else 0 := by
    intro T hT
    by_cases hTne : T.Nonempty
    · simp only [hTne, true_and, ↓reduceIte]
      rw [← sum_filter, ← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext J
      simp only [mem_filter, mem_powerset]
      exact ⟨fun ⟨hJT, hJne⟩ ↦ ⟨Subset.trans hJT (mem_powerset.mp hT), hJT, hJne⟩,
        fun ⟨_, hJT, hJne⟩ ↦ ⟨hJT, hJne⟩⟩
    · simp [hTne]
  rw [sum_congr rfl hrewrite_inner, sum_comm]
  have hinner : ∀ J ∈ S.powerset,
      (∑ T ∈ S.powerset, if T.Nonempty ∧ J ⊆ T ∧ J.Nonempty then
        (-1 : ℤ) ^ (T.card - J.card) • Φ J else 0) =
      if J = S ∧ J.Nonempty then Φ S else 0 := by
    intro J hJ
    by_cases hJne : J.Nonempty
    · have hsimp : ∀ T ∈ S.powerset,
          (if T.Nonempty ∧ J ⊆ T ∧ J.Nonempty then
            (-1 : ℤ) ^ (T.card - J.card) • Φ J else 0) =
          if J ⊆ T then (-1 : ℤ) ^ (T.card - J.card) • Φ J else 0 := by
        intro T _
        by_cases hJT : J ⊆ T
        · have hTne : T.Nonempty := hJne.mono hJT
          simp [hTne, hJT, hJne]
        · simp [hJT]
      rw [sum_congr rfl hsimp, ← sum_filter]
      have hsum_zsmul : ∀ (s : Finset (Finset (Fin N))) (c : Finset (Fin N) → ℤ) (v : G),
          (∑ x ∈ s, c x • v) = (∑ x ∈ s, c x) • v := by
        intro s c v
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ha, ih, add_zsmul]
      rw [hsum_zsmul]
      have hpow : (S.powerset.filter (fun T ↦ J ⊆ T)) =
          (S \ J).powerset.image (fun U ↦ J ∪ U) := by
        ext T
        simp only [mem_filter, mem_powerset, mem_image]
        constructor
        · rintro ⟨hTS, hJT⟩
          refine ⟨T \ J, sdiff_subset_sdiff hTS (Subset.refl J), ?_⟩
          exact Finset.union_sdiff_of_subset hJT
        · rintro ⟨U, hU, rfl⟩
          refine ⟨union_subset (mem_powerset.mp hJ) (Subset.trans hU sdiff_subset),
            subset_union_left⟩
      rw [hpow, sum_image]
      · have hcard : ∀ U ∈ (S \ J).powerset,
            (-1 : ℤ) ^ ((J ∪ U).card - J.card) = (-1 : ℤ) ^ U.card := by
          intro U hU
          have hdisj : Disjoint J U :=
            disjoint_left.mpr fun x hxJ hxU ↦ (mem_sdiff.mp (mem_powerset.mp hU hxU)).2 hxJ
          rw [card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
        have halt : ∀ (W : Finset (Fin N)),
            (∑ U ∈ W.powerset, (-1 : ℤ) ^ U.card) = if W = ∅ then 1 else 0 := by
          intro W
          induction W using Finset.induction_on with
          | empty => simp
          | insert a W ha ih =>
            rw [powerset_insert, sum_union, sum_image]
            · have hneg : (∑ x ∈ W.powerset, (-1 : ℤ) ^ (insert a x).card) =
                  -(∑ x ∈ W.powerset, (-1 : ℤ) ^ x.card) := by
                rw [← Finset.sum_neg_distrib]
                refine sum_congr rfl fun x hxW ↦ ?_
                have hax : a ∉ x := fun h ↦ ha (mem_powerset.mp hxW h)
                rw [card_insert_of_notMem hax, pow_succ, mul_neg_one]
              rw [hneg, add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ absurd h (insert_ne_empty a W)]
            · intro x hxW y hyW hxy
              have hx : a ∉ x := fun h ↦ ha (mem_powerset.mp hxW h)
              have hy : a ∉ y := fun h ↦ ha (mem_powerset.mp hyW h)
              ext z
              rcases eq_or_ne z a with rfl | hz
              · simp [hx, hy]
              · have := congrArg (z ∈ ·) hxy
                simpa [hz] using this
            · rw [disjoint_left]
              intro x hx1 hx2
              rcases mem_image.mp hx2 with ⟨y, _, rfl⟩
              exact ha (mem_powerset.mp hx1 (mem_insert_self a y))
        rw [sum_congr rfl hcard, halt]
        by_cases hSJ : S \ J = ∅
        · have hJS : J = S :=
            Subset.antisymm (mem_powerset.mp hJ) (sdiff_eq_empty_iff_subset.mp hSJ)
          subst hJS
          simp [hJne]
        · have hJS : J ≠ S := fun h ↦ hSJ (by simp [h])
          simp [hSJ, hJS]
      · intro U₁ hU₁ U₂ hU₂ heq
        have hd1 : Disjoint J U₁ :=
          disjoint_left.mpr fun x hxJ hxU ↦ (mem_sdiff.mp (mem_powerset.mp hU₁ hxU)).2 hxJ
        have hd2 : Disjoint J U₂ :=
          disjoint_left.mpr fun x hxJ hxU ↦ (mem_sdiff.mp (mem_powerset.mp hU₂ hxU)).2 hxJ
        ext x
        constructor
        · intro hx
          have hxJ : x ∉ J := fun h ↦ disjoint_left.mp hd1 h hx
          have := congrArg (x ∈ ·) heq
          simpa [hx, hxJ] using this
        · intro hx
          have hxJ : x ∉ J := fun h ↦ disjoint_left.mp hd2 h hx
          have := congrArg (x ∈ ·) heq
          simpa [hx, hxJ] using this
    · simp [hJne]
  rw [sum_congr rfl hinner]
  by_cases hSne : S.Nonempty
  · rw [Finset.sum_eq_single S]
    · simp [hSne]
    · intro x _ hxS
      simp [hxS]
    · intro hSmem
      exact absurd (mem_powerset_self S) hSmem
  · rw [not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp [hΦ0]

/-- **Vanishing on lower-rank slices**: if `f : (∀ n, α n) → G` vanishes at the reference tuple
`z₀` (`f z₀ = 0`) and is evaluated along `restrictTuple J z z₀`, and `z n₀ = z₀ n₀` for some
`n₀ ∈ S`, then the rank-`S` Möbius component vanishes (i.e. `H_{i_1...i_r}` carries no lower-rank
contribution and no constant term). -/
theorem mobiusComponent_eq_zero_of_eq {N : ℕ} {α : Fin N → Type*} {G : Type*} [AddCommGroup G]
    (f : (∀ n, α n) → G) (z z₀ : ∀ n, α n) (hf0 : f z₀ = 0) (S : Finset (Fin N))
    {n₀ : Fin N} (hn₀ : n₀ ∈ S) (heq : z n₀ = z₀ n₀) :
    mobiusComponent (fun J ↦ f (restrictTuple J z z₀)) S = 0 := by
  classical
  simp only [mobiusComponent, sum_filter]
  have hpart : S.powerset =
      (S.erase n₀).powerset ∪ (S.erase n₀).powerset.image (insert n₀) := by
    ext J
    simp only [mem_powerset, mem_union, mem_image]
    constructor
    · intro hJS
      by_cases hnJ : n₀ ∈ J
      · refine Or.inr ⟨J.erase n₀, ?_, insert_erase hnJ⟩
        intro x hx
        rcases mem_erase.mp hx with ⟨hxne, hxJ⟩
        exact mem_erase.mpr ⟨hxne, hJS hxJ⟩
      · refine Or.inl fun x hxJ ↦ mem_erase.mpr ⟨fun h ↦ hnJ (h ▸ hxJ), hJS hxJ⟩
    · rintro (hJ | ⟨U, hU, rfl⟩)
      · exact Subset.trans hJ (erase_subset _ _)
      · exact insert_subset hn₀ (Subset.trans hU (erase_subset _ _))
  have hdisj : Disjoint (S.erase n₀).powerset ((S.erase n₀).powerset.image (insert n₀)) := by
    rw [disjoint_left]
    intro J hJ1 hJ2
    rcases mem_image.mp hJ2 with ⟨U, _, rfl⟩
    exact (mem_erase.mp (mem_powerset.mp hJ1 (mem_insert_self n₀ U))).1 rfl
  rw [hpart, sum_union hdisj, sum_image]
  · rw [← sum_add_distrib]
    refine sum_eq_zero fun U hU ↦ ?_
    have hnU : n₀ ∉ U := fun h ↦ (mem_erase.mp (mem_powerset.mp hU h)).1 rfl
    have hUS : U ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Subset.trans (mem_powerset.mp hU) (erase_subset _ _), fun h ↦ hnU (h ▸ hn₀)⟩
    have hcard_lt : U.card < S.card := card_lt_card hUS
    have hrest : restrictTuple (insert n₀ U) z z₀ = restrictTuple U z z₀ := by
      ext m
      rcases eq_or_ne m n₀ with rfl | hm
      · simp [heq, restrictTuple_of_notMem hnU]
      · simp [restrictTuple, hm]
    have hne_ins : (insert n₀ U).Nonempty := insert_nonempty n₀ U
    by_cases hUne : U.Nonempty
    · simp only [hUne, hne_ins, ↓reduceIte, card_insert_of_notMem hnU, hrest]
      have hpow : (-1 : ℤ) ^ (S.card - U.card) =
          (-1 : ℤ) ^ (S.card - (U.card + 1) + 1) := by
        congr 1
        omega
      have hzero : (-1 : ℤ) ^ (S.card - U.card) + (-1 : ℤ) ^ (S.card - (U.card + 1)) = 0 := by
        rw [hpow, pow_succ, mul_neg_one]
        exact neg_add_cancel _
      rw [← add_zsmul, hzero, zero_zsmul]
    · rw [not_nonempty_iff_eq_empty] at hUne
      subst hUne
      simp only [Finset.not_nonempty_empty, hne_ins, ↓reduceIte, zero_add]
      rw [hrest, restrictTuple_empty, hf0, zsmul_zero]
  · intro U₁ hU₁ U₂ hU₂ heqU
    have hn1 : n₀ ∉ U₁ := fun h ↦ (mem_erase.mp (mem_powerset.mp hU₁ h)).1 rfl
    have hn2 : n₀ ∉ U₂ := fun h ↦ (mem_erase.mp (mem_powerset.mp hU₂ h)).1 rfl
    ext x
    rcases eq_or_ne x n₀ with rfl | hx
    · simp [hn1, hn2]
    · have := congrArg (x ∈ ·) heqU
      simpa [hx] using this

/-- **Uniqueness of Möbius decomposition**: if `ψ` sums over nonempty subsets of `S` to `Φ S` for
every `S : Finset (Fin N)`, then `ψ S = mobiusComponent Φ S` for every nonempty `S`. -/
theorem eq_mobiusComponent_of_sum_eq {N : ℕ} {G : Type*} [AddCommGroup G]
    {Φ ψ : Finset (Fin N) → G} (hΦ0 : Φ ∅ = 0)
    (hsum : ∀ S : Finset (Fin N), (∑ T ∈ S.powerset.filter Finset.Nonempty, ψ T) = Φ S)
    {S : Finset (Fin N)} (hSne : S.Nonempty) :
    ψ S = mobiusComponent Φ S := by
  have hboth : ∀ U : Finset (Fin N),
      (∑ T ∈ U.powerset.filter Finset.Nonempty, ψ T) =
        ∑ T ∈ U.powerset.filter Finset.Nonempty, mobiusComponent Φ T :=
    fun U ↦ (hsum U).trans (sum_mobiusComponent_eq Φ hΦ0 U).symm
  revert hSne
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSne
    have hS := hboth S
    rw [← Finset.add_sum_erase _ _ (mem_filter.mpr ⟨mem_powerset_self S, hSne⟩),
      ← Finset.add_sum_erase _ _ (mem_filter.mpr ⟨mem_powerset_self S, hSne⟩)] at hS
    have herase : (∑ T ∈ (S.powerset.filter Finset.Nonempty).erase S, ψ T) =
        ∑ T ∈ (S.powerset.filter Finset.Nonempty).erase S, mobiusComponent Φ T := by
      refine sum_congr rfl fun T hT ↦ ?_
      rcases mem_erase.mp hT with ⟨hTS, hTpow⟩
      rcases mem_filter.mp hTpow with ⟨hTsub, hTne⟩
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hTsub, hTS⟩) hTne
    rw [herase] at hS
    exact add_right_cancel hS

end Papers.arxiv_2607_20740
