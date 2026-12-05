module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Papers.arxiv_2602_09965.StarTransposition

/-!
# Proper Edge Colorings and Position-List Colorings of $ST_k^\ell$

Formalizes Section 4 (`\label{list}`, lines 200–246) of Italo J. Dejter, *"List and total
colorings of multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`):

- **Proper edge coloring (Theorem 8, `\label{pec}`, lines 203–227)**: Assigning to each edge
  `s(u, v)` of $ST_k^\ell$ the unique nonzero star-transposition index `i ∈ {1, ..., k * ℓ - 1}`
  (`starEdgePos` and `starEdgeColoring` on `Fin (k * ℓ - 1)`) yields a proper edge coloring,
  hence `(starTranspositionGraph k ℓ).lineGraph.Colorable (k * ℓ - 1)` for `0 < k` and `1 < ℓ`.
- **Position-list colorings and non-efficiency (Theorem 9, `\label{choo}`, lines 231–241)**:
  The position list `starPosList hk hℓ v = {j ∈ {1, ..., k * ℓ - 1} | v j = v 0}` has cardinality
  `ℓ - 1`, adjacent vertices have disjoint lists (`disjoint_starPosList_of_adj`), and every
  vertex selector gives a proper `starPosList`-list coloring (`isListColorable_starPosList`).
  Conversely, for `1 < k` and `2 < ℓ`, every proper `starPosList`-list coloring `c` admits two
  distinct vertices at distance `2` sharing a color
  (`exists_dist_two_eq_of_isListColoring_starPosList`), so not every nonempty color class can be
  an efficient dominating set (`not_all_isPerfectCode_of_isListColoring_starPosList`).
- **Counterexample to general `(ℓ - 1)`-choosability**: An explicit $\theta_{1,5,5}$ list
  assignment `thetaWitness` of list size `2` on the Desargues graph $ST_2^3$ proves
  `¬ (starTranspositionGraph 2 3).IsChoosable 2`.
- **Desargues graph witness (Example 10, `\label{tax}`, lines 243–246)**: Specialized witnesses
  for `k = 2, ℓ = 3`.

## Main declarations

- `starDiffPosSet`, `starDiffPosSet_def`, `mem_starDiffPosSet_iff`, `starEdgePos`,
  `starEdgePos_def`, `starEdgePos_mk_swapZero`, `starEdgePos_get_swapZero`,
  `starEdgePos_ne_zeroFin`, `swapZero_starEdgePos`, `mem_starEdgePos_ne`,
  `isProperEdgeColoring_starEdgePos`, `starEdgeColoring`, `starEdgeColoring_def`,
  `starEdgeColoring_apply`, `isProperEdgeColoring_starEdgeColoring`,
  `colorable_lineGraph_starTranspositionGraph`.
- `starPosList`, `starPosList_def`, `mem_starPosList_iff`, `card_starPosList`,
  `starPosList_nonempty`, `disjoint_starPosList_of_adj`,
  `isListColoring_of_forall_mem_starPosList`, `starPosColoring`, `starPosColoring_def`,
  `starPosColoring_mem_starPosList`, `isListColoring_starPosColoring`,
  `isListColorable_starPosList`.
- `wordTwoThree`, `thetaWitness`, `thetaWitness_def`, `card_thetaWitness`,
  `not_isListColorable_thetaWitness_two_three`, `not_isChoosable_two_starTransposition_two_three`.
- `exists_dist_two_eq_of_isListColoring_starPosList`,
  `not_all_isPerfectCode_of_isListColoring_starPosList`.
- `card_starPosList_two_three`, `isListColorable_starPosList_two_three`,
  `isListColoring_starPosColoring_two_three`, `not_all_isPerfectCode_two_three`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 4 (`\label{list}`, lines 200–246): Theorem 8 (`\label{pec}`), Theorem 9
  (`\label{choo}`), and Example 10 (`\label{tax}`).

-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Proper Edge Coloring of $ST_k^\ell$ -/

section ProperEdgeColoring

/-- The finset of nonzero positions at which two `MultisetPerm k ℓ` words differ. -/
def starDiffPosSet {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u v : MultisetPerm k ℓ) :
    Finset (Fin (k * ℓ)) :=
  Finset.univ.filter fun j ↦ j ≠ MultisetPerm.zeroFin hk hℓ ∧ u j ≠ v j

/-- Definitional expansion of `starDiffPosSet`. -/
theorem starDiffPosSet_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u v : MultisetPerm k ℓ) :
    starDiffPosSet hk hℓ u v =
      Finset.univ.filter fun j ↦ j ≠ MultisetPerm.zeroFin hk hℓ ∧ u j ≠ v j := by
  rfl

@[simp, grind =]
theorem mem_starDiffPosSet_iff {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u v : MultisetPerm k ℓ)
    (j : Fin (k * ℓ)) :
    j ∈ starDiffPosSet hk hℓ u v ↔ j ≠ MultisetPerm.zeroFin hk hℓ ∧ u j ≠ v j := by
  simp [starDiffPosSet]

/-- Symmetry of `starDiffPosSet` in its two word arguments. -/
theorem starDiffPosSet_comm {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u v : MultisetPerm k ℓ) :
    starDiffPosSet hk hℓ u v = starDiffPosSet hk hℓ v u := by
  ext j
  simp [ne_comm]

/-- On an edge obtained by swapping position `0` with position `i`, `starDiffPosSet` is `{i}`. -/
theorem starDiffPosSet_swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {u : MultisetPerm k ℓ}
    {i : Fin (k * ℓ)} (hne : u (MultisetPerm.zeroFin hk hℓ) ≠ u i) :
    starDiffPosSet hk hℓ u (u.swapZero hk hℓ i) = {i} := by
  have hiz : i ≠ MultisetPerm.zeroFin hk hℓ := fun h ↦ hne (congrArg u h.symm)
  ext j
  simp only [mem_starDiffPosSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hjz, hne'⟩
    by_contra hji
    rw [MultisetPerm.swapZero_apply_of_ne hk hℓ u hjz hji] at hne'
    exact hne' rfl
  · rintro rfl
    refine ⟨hiz, ?_⟩
    rw [MultisetPerm.swapZero_apply_self]
    exact hne.symm

/-- Edge labeling of `starTranspositionGraph k ℓ` sending each edge `s(u, v)` to the unique
nonzero star-transposition position `i : Fin (k * ℓ)` relating `u` and `v`. -/
def starEdgePos {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).EdgeLabeling (Fin (k * ℓ)) :=
  fun e ↦
    Sym2.lift ⟨fun u v ↦
      if h : (starDiffPosSet hk hℓ u v).Nonempty then (starDiffPosSet hk hℓ u v).min' h
      else MultisetPerm.zeroFin hk hℓ,
      fun u v ↦ by simp [starDiffPosSet_comm]⟩ e.1

/-- Definitional expansion of `starEdgePos`. -/
theorem starEdgePos_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (e : (starTranspositionGraph k ℓ).edgeSet) :
    starEdgePos hk hℓ e =
      Sym2.lift ⟨fun u v ↦
        if h : (starDiffPosSet hk hℓ u v).Nonempty then (starDiffPosSet hk hℓ u v).min' h
        else MultisetPerm.zeroFin hk hℓ,
        fun u v ↦ by simp [starDiffPosSet_comm]⟩ e.1 := by
  rfl

@[simp]
theorem starEdgePos_mk_swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u : MultisetPerm k ℓ)
    (i : Fin (k * ℓ)) (hadj : (starTranspositionGraph k ℓ).Adj u (u.swapZero hk hℓ i)) :
    starEdgePos hk hℓ ⟨s(u, u.swapZero hk hℓ i), hadj⟩ = i := by
  have hne : u (MultisetPerm.zeroFin hk hℓ) ≠ u i :=
    (starTranspositionGraph_adj_swapZero_iff hk hℓ u i).mp hadj
  change (if h : (starDiffPosSet hk hℓ u (u.swapZero hk hℓ i)).Nonempty then
      (starDiffPosSet hk hℓ u (u.swapZero hk hℓ i)).min' h
    else MultisetPerm.zeroFin hk hℓ) = i
  simp [starDiffPosSet_swapZero hk hℓ hne]

@[simp]
theorem starEdgePos_get_swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u : MultisetPerm k ℓ)
    (i : Fin (k * ℓ)) (hadj : (starTranspositionGraph k ℓ).Adj u (u.swapZero hk hℓ i)) :
    (starEdgePos hk hℓ).get u (u.swapZero hk hℓ i) hadj = i :=
  starEdgePos_mk_swapZero hk hℓ u i hadj

/-- Every edge label under `starEdgePos` is a nonzero position in `Fin (k * ℓ)`. -/
theorem starEdgePos_ne_zeroFin {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (e : (starTranspositionGraph k ℓ).edgeSet) :
    starEdgePos hk hℓ e ≠ MultisetPerm.zeroFin hk hℓ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : (starTranspositionGraph k ℓ).Adj u v := he
  obtain ⟨i, hiz, _, rfl⟩ := (starTranspositionGraph_adj_iff hk hℓ).mp hadj
  rw [starEdgePos_mk_swapZero hk hℓ u i he]
  exact hiz

/-- Applying `swapZero` at `starEdgePos hk hℓ ⟨s(u, v), hadj⟩` sends `u` to `v`. -/
theorem swapZero_starEdgePos {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {u v : MultisetPerm k ℓ}
    (hadj : (starTranspositionGraph k ℓ).Adj u v) :
    u.swapZero hk hℓ (starEdgePos hk hℓ ⟨s(u, v), hadj⟩) = v := by
  obtain ⟨i, _, _, rfl⟩ := (starTranspositionGraph_adj_iff hk hℓ).mp hadj
  rw [starEdgePos_mk_swapZero]

/-- At any endpoint `v` of an edge `e`, the entry at `starEdgePos hk hℓ e` differs from the
initial entry `v 0`. -/
theorem mem_starEdgePos_ne {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {v : MultisetPerm k ℓ}
    {e : (starTranspositionGraph k ℓ).edgeSet} (hv : v ∈ (e : Sym2 (MultisetPerm k ℓ))) :
    v (MultisetPerm.zeroFin hk hℓ) ≠ v (starEdgePos hk hℓ e) := by
  rcases e with ⟨e, he⟩
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
  subst hw
  obtain ⟨i, _, hne, hweq⟩ :=
    (starTranspositionGraph_adj_iff hk hℓ).mp (he : (starTranspositionGraph k ℓ).Adj v w)
  have hweq' : w = v.swapZero hk hℓ i := hweq
  have hadj' : (starTranspositionGraph k ℓ).Adj v (v.swapZero hk hℓ i) := hweq' ▸ he
  have hedge : (⟨s(v, w), he⟩ : (starTranspositionGraph k ℓ).edgeSet) =
      ⟨s(v, v.swapZero hk hℓ i), hadj'⟩ :=
    Subtype.ext (congrArg (fun x ↦ s(v, x)) hweq')
  rw [hedge, starEdgePos_mk_swapZero]
  exact hne

/-- The transposition-position labeling `starEdgePos` is a proper edge coloring of
`starTranspositionGraph k ℓ`. -/
theorem isProperEdgeColoring_starEdgePos {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).IsProperEdgeColoring (starEdgePos hk hℓ) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  rw [← swapZero_starEdgePos hk hℓ h₁, ← swapZero_starEdgePos hk hℓ h₂, hcol]

/-- Proper edge coloring of `starTranspositionGraph k ℓ` taking values in `Fin (k * ℓ - 1)` by
shifting the nonzero transposition position `starEdgePos` down by `1`. -/
def starEdgeColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).EdgeLabeling (Fin (k * ℓ - 1)) :=
  fun e ↦ ⟨(starEdgePos hk hℓ e).val - 1, by
    have hne := starEdgePos_ne_zeroFin hk hℓ e
    have hval : (starEdgePos hk hℓ e).val ≠ 0 := fun h ↦ hne (Fin.ext h)
    have hlt := (starEdgePos hk hℓ e).isLt
    omega⟩

/-- Definitional expansion of `starEdgeColoring`. -/
theorem starEdgeColoring_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (e : (starTranspositionGraph k ℓ).edgeSet) :
    starEdgeColoring hk hℓ e =
      ⟨(starEdgePos hk hℓ e).val - 1, by
        have hne := starEdgePos_ne_zeroFin hk hℓ e
        have hval : (starEdgePos hk hℓ e).val ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hlt := (starEdgePos hk hℓ e).isLt
        omega⟩ := by
  rfl

@[simp, grind =]
theorem starEdgeColoring_apply {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (e : (starTranspositionGraph k ℓ).edgeSet) :
    (starEdgeColoring hk hℓ e).val = (starEdgePos hk hℓ e).val - 1 := by
  rfl

/-- `starEdgeColoring` is a proper edge coloring of `starTranspositionGraph k ℓ`. -/
theorem isProperEdgeColoring_starEdgeColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).IsProperEdgeColoring (starEdgeColoring hk hℓ) := by
  intro e₁ e₂ hadj hcol
  apply isProperEdgeColoring_starEdgePos hk hℓ hadj
  have h1 : (starEdgePos hk hℓ e₁).val ≠ 0 :=
    fun h ↦ starEdgePos_ne_zeroFin hk hℓ e₁ (Fin.ext h)
  have h2 : (starEdgePos hk hℓ e₂).val ≠ 0 :=
    fun h ↦ starEdgePos_ne_zeroFin hk hℓ e₂ (Fin.ext h)
  have hv := congrArg Fin.val hcol
  simp only [starEdgeColoring_apply] at hv
  exact Fin.ext (by omega)

/-- For `0 < k` and `1 < ℓ`, the line graph of `starTranspositionGraph k ℓ` is
`(k * ℓ - 1)`-colorable (proper `(k * ℓ - 1)`-edge-colorability). -/
theorem colorable_lineGraph_starTranspositionGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) :
    (starTranspositionGraph k ℓ).lineGraph.Colorable (k * ℓ - 1) :=
  colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
    ⟨starEdgeColoring hk (Nat.zero_lt_of_lt hℓ),
      isProperEdgeColoring_starEdgeColoring hk (Nat.zero_lt_of_lt hℓ)⟩

end ProperEdgeColoring

/-! ### 2. Position Lists `starPosList` and Proper List Colorings -/

section PositionListColoring

/-- The color list `L(v)` of nonzero positions in `{1, ..., k * ℓ - 1}` whose symbol matches
the initial entry `v 0`. -/
def starPosList {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin (k * ℓ) ↦
    j ≠ MultisetPerm.zeroFin hk hℓ ∧ v j = v (MultisetPerm.zeroFin hk hℓ)).image Fin.val

/-- Definitional expansion of `starPosList`. -/
theorem starPosList_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ) :
    starPosList hk hℓ v =
      (Finset.univ.filter fun j : Fin (k * ℓ) ↦
        j ≠ MultisetPerm.zeroFin hk hℓ ∧
          v j = v (MultisetPerm.zeroFin hk hℓ)).image Fin.val := by
  rfl

@[simp, grind =]
theorem mem_starPosList_iff {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ)
    (n : ℕ) :
    n ∈ starPosList hk hℓ v ↔
      ∃ h : n < k * ℓ, 0 < n ∧ v ⟨n, h⟩ = v (MultisetPerm.zeroFin hk hℓ) := by
  simp only [starPosList, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hj0, heq⟩, rfl⟩
    exact ⟨j.isLt, Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h), heq⟩
  · rintro ⟨hn, hn0, heq⟩
    refine ⟨⟨n, hn⟩, ⟨fun h ↦ ?_, heq⟩, rfl⟩
    have hval := congrArg Fin.val h
    simp only [MultisetPerm.val_zeroFin] at hval
    omega

/-- Every position list `starPosList hk hℓ v` has cardinality `ℓ - 1`. -/
theorem card_starPosList {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (v : MultisetPerm k ℓ) :
    (starPosList hk hℓ v).card = ℓ - 1 := by
  let z := MultisetPerm.zeroFin hk hℓ
  have hfilter :
      (Finset.univ.filter fun j : Fin (k * ℓ) ↦ j ≠ z ∧ v j = v z) =
        (Finset.univ.filter fun j : Fin (k * ℓ) ↦ v j = v z).erase z := by
    ext j
    simp [Finset.mem_erase]
  have hzmem : z ∈ Finset.univ.filter fun j : Fin (k * ℓ) ↦ v j = v z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [starPosList, Finset.card_image_of_injective _ Fin.val_injective, hfilter,
    Finset.card_erase_of_mem hzmem, MultisetPerm.card_filter_coe_eq]

/-- When `1 < ℓ`, every position list `starPosList hk hℓ v` is nonempty. -/
theorem starPosList_nonempty {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) (v : MultisetPerm k ℓ) :
    (starPosList hk (Nat.zero_lt_of_lt hℓ) v).Nonempty := by
  rw [← Finset.card_pos, card_starPosList]
  omega

/-- Adjacent vertices in `starTranspositionGraph k ℓ` have disjoint `starPosList` color lists. -/
theorem disjoint_starPosList_of_adj {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {u v : MultisetPerm k ℓ} (hadj : (starTranspositionGraph k ℓ).Adj u v) :
    Disjoint (starPosList hk hℓ u) (starPosList hk hℓ v) := by
  obtain ⟨i, _, hui, rfl⟩ := (starTranspositionGraph_adj_iff hk hℓ).mp hadj
  rw [Finset.disjoint_left]
  intro n hnu hnv
  obtain ⟨hn, hn0, hu⟩ := (mem_starPosList_iff hk hℓ u n).mp hnu
  obtain ⟨_, _, hv⟩ := (mem_starPosList_iff hk hℓ (u.swapZero hk hℓ i) n).mp hnv
  let j : Fin (k * ℓ) := ⟨n, hn⟩
  have hjz : j ≠ MultisetPerm.zeroFin hk hℓ := fun h ↦ by
    have hval := congrArg Fin.val h
    simp only [j, MultisetPerm.val_zeroFin] at hval
    omega
  rw [MultisetPerm.swapZero_apply_zeroFin] at hv
  by_cases hji : j = i
  · exact hui (hu.symm.trans (hji ▸ rfl))
  · rw [MultisetPerm.swapZero_apply_of_ne hk hℓ u hjz hji] at hv
    exact hui (hu.symm.trans hv)

/-- Any selector choosing `c v ∈ starPosList hk hℓ v` for every vertex `v` is a proper
`starPosList`-list coloring of `starTranspositionGraph k ℓ`. -/
theorem isListColoring_of_forall_mem_starPosList {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {c : MultisetPerm k ℓ → ℕ} (hc : ∀ v : MultisetPerm k ℓ, c v ∈ starPosList hk hℓ v) :
    (starTranspositionGraph k ℓ).IsListColoring (starPosList hk hℓ) c :=
  ⟨hc, fun u v hadj heq ↦
    Finset.disjoint_left.mp (disjoint_starPosList_of_adj hk hℓ hadj) (hc u) (heq ▸ hc v)⟩

/-- Canonical `starPosList`-list coloring selecting the least available index in
`starPosList hk hℓ v`. -/
def starPosColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) (v : MultisetPerm k ℓ) : ℕ :=
  (starPosList hk (Nat.zero_lt_of_lt hℓ) v).min' (starPosList_nonempty hk hℓ v)

/-- Definitional expansion of `starPosColoring`. -/
theorem starPosColoring_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) (v : MultisetPerm k ℓ) :
    starPosColoring hk hℓ v =
      (starPosList hk (Nat.zero_lt_of_lt hℓ) v).min' (starPosList_nonempty hk hℓ v) := by
  rfl

/-- Each vertex color `starPosColoring hk hℓ v` belongs to `starPosList hk hℓ v`. -/
theorem starPosColoring_mem_starPosList {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    (v : MultisetPerm k ℓ) :
    starPosColoring hk hℓ v ∈ starPosList hk (Nat.zero_lt_of_lt hℓ) v :=
  Finset.min'_mem _ _

/-- `starPosColoring` is a proper `starPosList`-list coloring of `starTranspositionGraph k ℓ`. -/
theorem isListColoring_starPosColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) :
    (starTranspositionGraph k ℓ).IsListColoring (starPosList hk (Nat.zero_lt_of_lt hℓ))
      (starPosColoring hk hℓ) :=
  isListColoring_of_forall_mem_starPosList hk (Nat.zero_lt_of_lt hℓ)
    (starPosColoring_mem_starPosList hk hℓ)

/-- For `0 < k` and `1 < ℓ`, `starTranspositionGraph k ℓ` is `starPosList`-list-colorable
(with all lists of size `ℓ - 1`). -/
theorem isListColorable_starPosList {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) :
    (starTranspositionGraph k ℓ).IsListColorable (starPosList hk (Nat.zero_lt_of_lt hℓ)) :=
  ⟨starPosColoring hk hℓ, isListColoring_starPosColoring hk hℓ⟩

end PositionListColoring

/-! ### 3. Counterexample to General `2`-Choosability of the Desargues Graph $ST_2^3$ -/

section NonChoosableDesargues

/-- Construct a `3`-set permutation on `Fin 2` from six explicit entries having three `0`s and
three `1`s. -/
def wordTwoThree (a b c d e f : Fin 2)
    (h : (Finset.univ.filter fun j : Fin (2 * 3) ↦ ![a, b, c, d, e, f] j = 0).card = 3 ∧
         (Finset.univ.filter fun j : Fin (2 * 3) ↦ ![a, b, c, d, e, f] j = 1).card = 3) :
    MultisetPerm 2 3 where
  toFun := ![a, b, c, d, e, f]
  card_filter_eq i := by fin_cases i <;> [exact h.1; exact h.2]

/-- A size-`2` list assignment on the Desargues graph $ST_2^3$ supported on a $\theta_{1,5,5}$
subgraph that admits no proper list coloring. -/
def thetaWitness (w : MultisetPerm 2 3) : Finset ℕ :=
  if w = wordTwoThree 0 0 0 1 1 1 ⟨by decide, by decide⟩ then {0, 1}
  else if w = wordTwoThree 1 0 0 0 1 1 ⟨by decide, by decide⟩ then {0, 1}
  else if w = wordTwoThree 1 0 0 1 0 1 ⟨by decide, by decide⟩ then {0, 2}
  else if w = wordTwoThree 0 0 1 1 0 1 ⟨by decide, by decide⟩ then {0, 2}
  else if w = wordTwoThree 1 0 1 0 0 1 ⟨by decide, by decide⟩ then {0, 2}
  else if w = wordTwoThree 0 0 1 0 1 1 ⟨by decide, by decide⟩ then {1, 2}
  else if w = wordTwoThree 1 0 0 1 1 0 ⟨by decide, by decide⟩ then {1, 2}
  else if w = wordTwoThree 0 1 0 1 1 0 ⟨by decide, by decide⟩ then {1, 2}
  else if w = wordTwoThree 1 1 0 0 1 0 ⟨by decide, by decide⟩ then {1, 2}
  else if w = wordTwoThree 0 1 0 0 1 1 ⟨by decide, by decide⟩ then {0, 2}
  else {0, 1}

/-- Definitional expansion of `thetaWitness`. -/
theorem thetaWitness_def (w : MultisetPerm 2 3) :
    thetaWitness w =
      if w = wordTwoThree 0 0 0 1 1 1 ⟨by decide, by decide⟩ then {0, 1}
      else if w = wordTwoThree 1 0 0 0 1 1 ⟨by decide, by decide⟩ then {0, 1}
      else if w = wordTwoThree 1 0 0 1 0 1 ⟨by decide, by decide⟩ then {0, 2}
      else if w = wordTwoThree 0 0 1 1 0 1 ⟨by decide, by decide⟩ then {0, 2}
      else if w = wordTwoThree 1 0 1 0 0 1 ⟨by decide, by decide⟩ then {0, 2}
      else if w = wordTwoThree 0 0 1 0 1 1 ⟨by decide, by decide⟩ then {1, 2}
      else if w = wordTwoThree 1 0 0 1 1 0 ⟨by decide, by decide⟩ then {1, 2}
      else if w = wordTwoThree 0 1 0 1 1 0 ⟨by decide, by decide⟩ then {1, 2}
      else if w = wordTwoThree 1 1 0 0 1 0 ⟨by decide, by decide⟩ then {1, 2}
      else if w = wordTwoThree 0 1 0 0 1 1 ⟨by decide, by decide⟩ then {0, 2}
      else {0, 1} := by
  rfl

/-- Every vertex receives a list of cardinality `2` under `thetaWitness`. -/
theorem card_thetaWitness (w : MultisetPerm 2 3) : (thetaWitness w).card = 2 := by
  rw [thetaWitness_def]
  split_ifs <;> decide

/-- `starTranspositionGraph 2 3` admits no proper `thetaWitness`-list coloring. -/
theorem not_isListColorable_thetaWitness_two_three :
    ¬ (starTranspositionGraph 2 3).IsListColorable thetaWitness := by
  rintro ⟨c, hcL, hcadj⟩
  let u := wordTwoThree 0 0 0 1 1 1 ⟨by decide, by decide⟩
  let v := wordTwoThree 1 0 0 0 1 1 ⟨by decide, by decide⟩
  let p10 := wordTwoThree 1 0 0 1 0 1 ⟨by decide, by decide⟩
  let p11 := wordTwoThree 0 0 1 1 0 1 ⟨by decide, by decide⟩
  let p12 := wordTwoThree 1 0 1 0 0 1 ⟨by decide, by decide⟩
  let p13 := wordTwoThree 0 0 1 0 1 1 ⟨by decide, by decide⟩
  let p20 := wordTwoThree 1 0 0 1 1 0 ⟨by decide, by decide⟩
  let p21 := wordTwoThree 0 1 0 1 1 0 ⟨by decide, by decide⟩
  let p22 := wordTwoThree 1 1 0 0 1 0 ⟨by decide, by decide⟩
  let p23 := wordTwoThree 0 1 0 0 1 1 ⟨by decide, by decide⟩
  have mem_pair : ∀ {x : MultisetPerm 2 3} {a b : ℕ},
      thetaWitness x = {a, b} → c x = a ∨ c x = b := fun {x} {a} {b} h ↦ by simpa [h] using hcL x
  have hcu := mem_pair (by decide : thetaWitness u = {0, 1})
  have hcv := mem_pair (by decide : thetaWitness v = {0, 1})
  have hcp10 := mem_pair (by decide : thetaWitness p10 = {0, 2})
  have hcp11 := mem_pair (by decide : thetaWitness p11 = {0, 2})
  have hcp12 := mem_pair (by decide : thetaWitness p12 = {0, 2})
  have hcp13 := mem_pair (by decide : thetaWitness p13 = {1, 2})
  have hcp20 := mem_pair (by decide : thetaWitness p20 = {1, 2})
  have hcp21 := mem_pair (by decide : thetaWitness p21 = {1, 2})
  have hcp22 := mem_pair (by decide : thetaWitness p22 = {1, 2})
  have hcp23 := mem_pair (by decide : thetaWitness p23 = {0, 2})
  have h0 : c u ≠ c v := hcadj (by decide : (starTranspositionGraph 2 3).Adj u v)
  have h1 : c u ≠ c p10 := hcadj (by decide : (starTranspositionGraph 2 3).Adj u p10)
  have h2 : c p10 ≠ c p11 := hcadj (by decide : (starTranspositionGraph 2 3).Adj p10 p11)
  have h3 : c p11 ≠ c p12 := hcadj (by decide : (starTranspositionGraph 2 3).Adj p11 p12)
  have h4 : c p12 ≠ c p13 := hcadj (by decide : (starTranspositionGraph 2 3).Adj p12 p13)
  have h5 : c p13 ≠ c v := hcadj (by decide : (starTranspositionGraph 2 3).Adj p13 v)
  have g1 : c u ≠ c p20 := hcadj (by decide : (starTranspositionGraph 2 3).Adj u p20)
  have g2 : c p20 ≠ c p21 := hcadj (by decide : (starTranspositionGraph 2 3).Adj p20 p21)
  have g3 : c p21 ≠ c p22 := hcadj (by decide : (starTranspositionGraph 2 3).Adj p21 p22)
  have g4 : c p22 ≠ c p23 := hcadj (by decide : (starTranspositionGraph 2 3).Adj p22 p23)
  have g5 : c p23 ≠ c v := hcadj (by decide : (starTranspositionGraph 2 3).Adj p23 v)
  omega

/-- The Desargues graph `starTranspositionGraph 2 3` is not `2`-choosable. -/
theorem not_isChoosable_two_starTransposition_two_three :
    ¬ (starTranspositionGraph 2 3).IsChoosable 2 :=
  fun h ↦ not_isListColorable_thetaWitness_two_three
    (h thetaWitness fun w ↦ (card_thetaWitness w).ge)

end NonChoosableDesargues

/-! ### 4. Non-Efficiency of All `starPosList`-List Colorings ($k > 1, \ell > 2$) -/

section NonEfficiencyStarPosList

private lemma ne_of_mem_isPerfectCode_of_common_adj {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : G.IsPerfectCode C) {u v w : V} (hu : u ∈ C) (hv : v ∈ C) (huw : G.Adj u w)
    (hwv : G.Adj w v) : u = v := by
  by_cases hw : w ∈ C
  · exact False.elim (hC.isIndepSet hu hw huw.ne huw)
  · obtain ⟨_, _, huniq⟩ := hC.existsUnique_adj hw
    exact (huniq u ⟨hu, huw.symm⟩).trans (huniq v ⟨hv, hwv⟩).symm

/-- For `1 < k` and `2 < ℓ`, every proper `starPosList`-list coloring of
`starTranspositionGraph k ℓ` assigns the same color to some two distinct vertices at distance `2`
(sharing a common neighbor). -/
theorem exists_dist_two_eq_of_isListColoring_starPosList {k ℓ : ℕ} (hk : 1 < k) (hℓ : 2 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hℓ)) c) :
    ∃ u v w : MultisetPerm k ℓ,
      u ≠ v ∧ (starTranspositionGraph k ℓ).Adj u w ∧ (starTranspositionGraph k ℓ).Adj w v ∧
        c u = c v := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hℓ0 : 0 < ℓ := Nat.zero_lt_of_lt hℓ
  have h2ℓ_le : 2 * ℓ ≤ k * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  let z : Fin (k * ℓ) := MultisetPerm.zeroFin hk0 hℓ0
  let s0 : Fin k := ⟨0, hk0⟩
  let s1 : Fin k := ⟨1, hk⟩
  have h01 : s0 ≠ s1 := fun h ↦ by have hv := congrArg Fin.val h; simp [s0, s1] at hv
  have fin_ne : ∀ {m n : ℕ} {hm : m < k * ℓ} {hn : n < k * ℓ},
      m ≠ n → (⟨m, hm⟩ : Fin (k * ℓ)) ≠ ⟨n, hn⟩ := fun hmn h ↦ hmn (congrArg Fin.val h)
  have fin_ne_z : ∀ {m : ℕ} {hm : m < k * ℓ}, m ≠ 0 → (⟨m, hm⟩ : Fin (k * ℓ)) ≠ z :=
    fun hm0 h ↦ hm0 (by simpa [z] using congrArg Fin.val h)
  let x₀ : MultisetPerm k ℓ := MultisetPerm.canonicalWord k ℓ hℓ0
  have hx₀_zero : x₀ z = s0 := Fin.ext (by
    simp [x₀, z, s0, MultisetPerm.canonicalWord_apply, Nat.div_eq_of_lt hℓ0])
  have hx₀_low : ∀ {p : ℕ} (hp : p < ℓ), x₀ ⟨p, lt_of_lt_of_le (by omega) h2ℓ_le⟩ = s0 :=
    fun hp ↦ Fin.ext (by simp [x₀, s0, MultisetPerm.canonicalWord_apply, Nat.div_eq_of_lt hp])
  have hx₀_mid : ∀ {q : ℕ} (hq₁ : ℓ ≤ q) (hq₂ : q < 2 * ℓ),
      x₀ ⟨q, lt_of_lt_of_le hq₂ h2ℓ_le⟩ = s1 := by
    intro q hq₁ hq₂
    refine Fin.ext ?_
    simp only [x₀, s1, MultisetPerm.canonicalWord_apply, Fin.val_mk]
    have hlt : q / ℓ < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hge : 1 ≤ q / ℓ := Nat.div_pos hq₁ hℓ0
    omega
  have hx₀_list : starPosList hk0 hℓ0 x₀ = Finset.Ico 1 ℓ := by
    ext n
    simp only [mem_starPosList_iff, Finset.mem_Ico]
    refine ⟨fun ⟨hn, hn0, heq⟩ ↦ ?_, fun ⟨hn1, hnℓ⟩ ↦
      ⟨lt_of_lt_of_le (by omega) h2ℓ_le, by omega, by rw [hx₀_low hnℓ, hx₀_zero]⟩⟩
    have hdiv0 : n / ℓ = 0 := by
      have hv := congrArg Fin.val heq
      simpa [x₀, hx₀_zero, s0, MultisetPerm.canonicalWord_apply] using hv
    exact ⟨hn0, (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.ne_of_gt hℓ0)⟩
  let a : ℕ := c x₀
  have ha_mem : a ∈ Finset.Ico 1 ℓ := hx₀_list ▸ hc.1 x₀
  have ha_ne_empty : ((Finset.Ico 1 ℓ).erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha_mem, Nat.card_Ico]; omega
  obtain ⟨b, hb_erase⟩ := ha_ne_empty
  have hba : b ≠ a := (Finset.mem_erase.mp hb_erase).1
  have hb_mem : b ∈ Finset.Ico 1 ℓ := (Finset.mem_erase.mp hb_erase).2
  let m : ℕ → MultisetPerm k ℓ :=
    fun q ↦ if hq : q < k * ℓ then x₀.swapZero hk0 hℓ0 ⟨q, hq⟩ else x₀
  let y : ℕ → ℕ → MultisetPerm k ℓ :=
    fun q p ↦ if hp : p < k * ℓ then (m q).swapZero hk0 hℓ0 ⟨p, hp⟩ else m q
  have hm_eq : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)),
      m q = x₀.swapZero hk0 hℓ0 ⟨q, lt_of_lt_of_le (Finset.mem_Ico.mp hq).2 h2ℓ_le⟩ := by
    intro q hq
    simp only [m, dite_eq_left (lt_of_lt_of_le (Finset.mem_Ico.mp hq).2 h2ℓ_le)]
  have hy_eq : ∀ {q : ℕ} (_ : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ),
      y q p = (m q).swapZero hk0 hℓ0
        ⟨p, lt_of_lt_of_le (by have := (Finset.mem_Ico.mp hp).2; omega) h2ℓ_le⟩ := by
    intro q _ p hp
    have hp_lt : p < k * ℓ := lt_of_lt_of_le (by have := (Finset.mem_Ico.mp hp).2; omega) h2ℓ_le
    simp only [y, dite_eq_left hp_lt]
  have hm_adj : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)),
      (starTranspositionGraph k ℓ).Adj x₀ (m q) := by
    intro q hq
    rw [hm_eq hq, starTranspositionGraph_adj_swapZero_iff, hx₀_zero,
      hx₀_mid (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2]
    exact h01
  have hy_adj_m : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ),
      (starTranspositionGraph k ℓ).Adj (m q) (y q p) := by
    intro q hq p hp
    have hq' := Finset.mem_Ico.mp hq; have hp' := Finset.mem_Ico.mp hp
    rw [hy_eq hq hp, starTranspositionGraph_adj_swapZero_iff, hm_eq hq,
      MultisetPerm.swapZero_apply_zeroFin,
      MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 x₀ (fin_ne_z (by omega)) (fin_ne (by omega)),
      hx₀_mid hq'.1 hq'.2, hx₀_low hp'.2]
    exact h01.symm
  have hy_at_p : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ),
      y q p ⟨p, lt_of_lt_of_le (by have := (Finset.mem_Ico.mp hp).2; omega) h2ℓ_le⟩ = s1 := by
    intro q hq p hp
    rw [hy_eq hq hp, MultisetPerm.swapZero_apply_self, hm_eq hq,
      MultisetPerm.swapZero_apply_zeroFin,
      hx₀_mid (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2]
  have hy_zero : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ),
      y q p z = s0 := by
    intro q hq p hp
    have hq' := Finset.mem_Ico.mp hq; have hp' := Finset.mem_Ico.mp hp
    rw [hy_eq hq hp, MultisetPerm.swapZero_apply_zeroFin, hm_eq hq,
      MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 x₀ (fin_ne_z (by omega)) (fin_ne (by omega)),
      hx₀_low hp'.2]
  have hy_at_q : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ),
      y q p ⟨q, lt_of_lt_of_le (Finset.mem_Ico.mp hq).2 h2ℓ_le⟩ = s0 := by
    intro q hq p hp
    have hq' := Finset.mem_Ico.mp hq; have hp' := Finset.mem_Ico.mp hp
    rw [hy_eq hq hp,
      MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ (fin_ne_z (by omega)) (fin_ne (by omega)),
      hm_eq hq, MultisetPerm.swapZero_apply_self, hx₀_zero]
  have hy_at_other : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ)
      {j : Fin (k * ℓ)} (hjz : j ≠ z) (hjp : j.val ≠ p) (hjq : j.val ≠ q),
      y q p j = x₀ j := by
    intro q hq p hp j hjz hjp hjq
    have hq' := Finset.mem_Ico.mp hq; have hp' := Finset.mem_Ico.mp hp
    rw [hy_eq hq hp,
      MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ hjz (fun h ↦ hjp (congrArg Fin.val h)),
      hm_eq hq,
      MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ hjz (fun h ↦ hjq (congrArg Fin.val h))]
  have hy_ne_self : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ))
      {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ Finset.Ico 1 ℓ) (hp₂ : p₂ ∈ Finset.Ico 1 ℓ),
      p₁ ≠ p₂ → y q p₁ ≠ y q p₂ := by
    intro q hq p₁ p₂ hp₁ hp₂ hpne heq
    have hp₁' := Finset.mem_Ico.mp hp₁; have hq' := Finset.mem_Ico.mp hq
    let p₁Fin : Fin (k * ℓ) := ⟨p₁, lt_of_lt_of_le (by omega) h2ℓ_le⟩
    have h1 : y q p₁ p₁Fin = s1 := hy_at_p hq hp₁
    have h2 : y q p₂ p₁Fin = s0 := by
      rw [hy_at_other hq hp₂ (fin_ne_z (by omega)) hpne (by dsimp; omega)]
      exact hx₀_low hp₁'.2
    exact h01 (h2.symm.trans ((congrArg (fun w ↦ w p₁Fin) heq).symm.trans h1))
  by_cases hhit : ∃ q ∈ Finset.Ico ℓ (2 * ℓ), ∃ p ∈ Finset.Ico 1 ℓ, c (y q p) = a
  · obtain ⟨q, hq, p, hp, hca⟩ := hhit
    have hne : x₀ ≠ y q p := fun heq ↦ by
      have hp' := Finset.mem_Ico.mp hp
      let pFin : Fin (k * ℓ) := ⟨p, lt_of_lt_of_le (by omega) h2ℓ_le⟩
      exact h01 ((hx₀_low hp'.2).symm.trans ((congrArg (fun w ↦ w pFin) heq).trans (hy_at_p hq hp)))
    exact ⟨x₀, y q p, m q, hne, hm_adj hq, hy_adj_m hq hp, hca.symm⟩
  · push Not at hhit
    by_cases hcol : ∃ q ∈ Finset.Ico ℓ (2 * ℓ), ∃ p₁ ∈ Finset.Ico 1 ℓ,
        ∃ p₂ ∈ Finset.Ico 1 ℓ, p₁ ≠ p₂ ∧ c (y q p₁) = c (y q p₂)
    · obtain ⟨q, hq, p₁, hp₁, p₂, hp₂, hpne, hceq⟩ := hcol
      exact ⟨y q p₁, y q p₂, m q, hy_ne_self hq hp₁ hp₂ hpne, (hy_adj_m hq hp₁).symm,
        hy_adj_m hq hp₂, hceq⟩
    · push Not at hcol
      have hinj : ∀ q ∈ Finset.Ico ℓ (2 * ℓ),
          Set.InjOn (fun p ↦ c (y q p)) (Finset.Ico 1 ℓ) :=
        fun q hq p₁ hp₁ p₂ hp₂ heq ↦ by_contra fun hpne ↦ hcol q hq p₁ hp₁ p₂ hp₂ hpne heq
      have hy_list : ∀ {q : ℕ} (hq : q ∈ Finset.Ico ℓ (2 * ℓ)) {p : ℕ} (hp : p ∈ Finset.Ico 1 ℓ),
          starPosList hk0 hℓ0 (y q p) = insert q ((Finset.Ico 1 ℓ).erase p) := by
        intro q hq p hp
        have hq' := Finset.mem_Ico.mp hq; have hp' := Finset.mem_Ico.mp hp
        ext n
        simp only [mem_starPosList_iff, Finset.mem_insert, Finset.mem_erase, Finset.mem_Ico]
        constructor
        · rintro ⟨hn, hn0, heq⟩
          by_cases hnq : n = q
          · exact Or.inl hnq
          · right
            have hnp : n ≠ p := fun hnp ↦ by
              subst hnp
              exact h01 ((heq.trans (hy_zero hq hp)).symm.trans (hy_at_p hq hp))
            have hother :=
              hy_at_other hq hp (j := ⟨n, hn⟩) (fin_ne_z (Nat.ne_of_gt hn0)) hnp hnq
            rw [heq, hy_zero hq hp] at hother
            have hdiv0 : n / ℓ = 0 := by
              simpa [x₀, s0, MultisetPerm.canonicalWord_apply] using congrArg Fin.val hother.symm
            exact ⟨hnp, hn0, (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.ne_of_gt hℓ0)⟩
        · rintro (rfl | ⟨hnp, hn1, hnℓ⟩)
          · exact ⟨lt_of_lt_of_le hq'.2 h2ℓ_le, by omega,
              (hy_at_q hq hp).trans (hy_zero hq hp).symm⟩
          · refine ⟨lt_of_lt_of_le (by omega) h2ℓ_le, by omega, ?_⟩
            rw [hy_at_other hq hp (fin_ne_z (by omega)) hnp (by dsimp; omega), hx₀_low hnℓ,
              hy_zero hq hp]
      have hex_p : ∀ q ∈ Finset.Ico ℓ (2 * ℓ),
          ∃ p ∈ (Finset.Ico 1 ℓ).erase b, c (y q p) = b := fun q hq ↦ by
        have hq' := Finset.mem_Ico.mp hq
        have hmaps : (Finset.Ico 1 ℓ).image (fun p ↦ c (y q p)) ⊆
            (insert q (Finset.Ico 1 ℓ)).erase a := by
          intro col hcol
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcol
          refine Finset.mem_erase.mpr ⟨hhit q hq p hp, ?_⟩
          have hmem := (hy_list hq hp) ▸ hc.1 (y q p)
          rcases Finset.mem_insert.mp hmem with h | h
          · exact Finset.mem_insert.mpr (Or.inl h)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp h).2
        have hq_not_mem : q ∉ Finset.Ico 1 ℓ := by rw [Finset.mem_Ico]; omega
        have hcard_eq : ((Finset.Ico 1 ℓ).image (fun p ↦ c (y q p))).card =
            ((insert q (Finset.Ico 1 ℓ)).erase a).card := by
          rw [Finset.card_image_of_injOn (hinj q hq),
            Finset.card_erase_of_mem (Finset.mem_insert_of_mem ha_mem),
            Finset.card_insert_of_notMem hq_not_mem, Nat.card_Ico]; omega
        have himg := Finset.eq_of_subset_of_card_le hmaps (le_of_eq hcard_eq.symm)
        have hb_target : b ∈ (Finset.Ico 1 ℓ).image (fun p ↦ c (y q p)) :=
          himg ▸ Finset.mem_erase.mpr ⟨hba, Finset.mem_insert_of_mem hb_mem⟩
        obtain ⟨p, hp_mem, hcpb⟩ := Finset.mem_image.mp hb_target
        have hp' := Finset.mem_Ico.mp hp_mem
        have hpb : p ≠ b := fun hpb ↦ by
          subst hpb
          have hmem := (hy_list hq hp_mem) ▸ hc.1 (y q p)
          rw [hcpb] at hmem
          rcases Finset.mem_insert.mp hmem with hpq | hp_erase
          · omega
          · exact (Finset.mem_erase.mp hp_erase).1 rfl
        exact ⟨p, Finset.mem_erase.mpr ⟨hpb, hp_mem⟩, hcpb⟩
      let pick : ℕ → ℕ :=
        fun q ↦ if hq : q ∈ Finset.Ico ℓ (2 * ℓ) then (hex_p q hq).choose else 0
      have hmaps_pick : ∀ q ∈ Finset.Ico ℓ (2 * ℓ), pick q ∈ (Finset.Ico 1 ℓ).erase b :=
        fun q hq ↦ by simp only [pick, hq, ↓reduceDIte]; exact (hex_p q hq).choose_spec.1
      have hcard_lt : ((Finset.Ico 1 ℓ).erase b).card < (Finset.Ico ℓ (2 * ℓ)).card := by
        rw [Finset.card_erase_of_mem hb_mem, Nat.card_Ico, Nat.card_Ico]; omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hqne, hpeq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps_pick
      let p₀ := pick q₁
      have hp₀_mem : p₀ ∈ Finset.Ico 1 ℓ := (Finset.mem_erase.mp (hmaps_pick q₁ hq₁)).2
      have hcp₁ : c (y q₁ p₀) = b := by
        simp only [p₀, pick, hq₁, ↓reduceDIte]; exact (hex_p q₁ hq₁).choose_spec.2
      have hcp₂ : c (y q₂ p₀) = b := by
        have hp₀_eq : p₀ = pick q₂ := hpeq
        rw [hp₀_eq]; simp only [pick, hq₂, ↓reduceDIte]; exact (hex_p q₂ hq₂).choose_spec.2
      have hq₁' := Finset.mem_Ico.mp hq₁; have hq₂' := Finset.mem_Ico.mp hq₂
      have hp₀' := Finset.mem_Ico.mp hp₀_mem
      let q₁Fin : Fin (k * ℓ) := ⟨q₁, lt_of_lt_of_le hq₁'.2 h2ℓ_le⟩
      let q₂Fin : Fin (k * ℓ) := ⟨q₂, lt_of_lt_of_le hq₂'.2 h2ℓ_le⟩
      let p₀Fin : Fin (k * ℓ) := ⟨p₀, lt_of_lt_of_le (by omega) h2ℓ_le⟩
      have hq₁z : q₁Fin ≠ z := fin_ne_z (by omega : q₁ ≠ 0)
      have hq₂z : q₂Fin ≠ z := fin_ne_z (by omega : q₂ ≠ 0)
      have hq₁₂Fin : q₁Fin ≠ q₂Fin := fin_ne hqne
      have hy_q₂_at_q₁ : y q₂ p₀ q₁Fin = s1 := by
        rw [hy_at_other hq₂ hp₀_mem hq₁z (by simp only [q₁Fin]; omega) hqne]
        exact hx₀_mid hq₁'.1 hq₁'.2
      have hy_q₁_at_q₂ : y q₁ p₀ q₂Fin = s1 := by
        rw [hy_at_other hq₁ hp₀_mem hq₂z (by simp only [q₂Fin]; omega) hqne.symm]
        exact hx₀_mid hq₂'.1 hq₂'.2
      have hne_y : y q₁ p₀ ≠ y q₂ p₀ := fun heq ↦
        h01 ((hy_at_q hq₁ hp₀_mem).symm.trans
          ((congrArg (fun w ↦ w q₁Fin) heq).trans hy_q₂_at_q₁))
      let w : MultisetPerm k ℓ := (y q₁ p₀).swapZero hk0 hℓ0 q₂Fin
      have hw_eq : w = (y q₂ p₀).swapZero hk0 hℓ0 q₁Fin := by
        refine MultisetPerm.ext fun j ↦ ?_
        by_cases hjz : j = z
        · subst hjz
          simp only [w]
          exact hy_q₁_at_q₂.trans hy_q₂_at_q₁.symm
        · by_cases hjq₂ : j = q₂Fin
          · subst hjq₂
            simp only [w, MultisetPerm.swapZero_apply_self]
            rw [MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ hq₂z hq₁₂Fin.symm,
              hy_zero hq₁ hp₀_mem, hy_at_q hq₂ hp₀_mem]
          · by_cases hjq₁ : j = q₁Fin
            · subst hjq₁
              rw [MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ hq₁z hq₁₂Fin,
                MultisetPerm.swapZero_apply_self, hy_at_q hq₁ hp₀_mem, hy_zero hq₂ hp₀_mem]
            · rw [MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ hjz hjq₂,
                MultisetPerm.swapZero_apply_of_ne hk0 hℓ0 _ hjz hjq₁]
              by_cases hjp₀ : j = p₀Fin
              · subst hjp₀; rw [hy_at_p hq₁ hp₀_mem, hy_at_p hq₂ hp₀_mem]
              · rw [hy_at_other hq₁ hp₀_mem hjz (fun h ↦ hjp₀ (Fin.ext h))
                    (fun h ↦ hjq₁ (Fin.ext h)),
                  hy_at_other hq₂ hp₀_mem hjz (fun h ↦ hjp₀ (Fin.ext h))
                    (fun h ↦ hjq₂ (Fin.ext h))]
      have hadj₁ : (starTranspositionGraph k ℓ).Adj (y q₁ p₀) w := by
        rw [starTranspositionGraph_adj_swapZero_iff, hy_zero hq₁ hp₀_mem, hy_q₁_at_q₂]; exact h01
      have hadj₂ : (starTranspositionGraph k ℓ).Adj w (y q₂ p₀) := by
        refine SimpleGraph.adj_symm _ ?_
        rw [hw_eq, starTranspositionGraph_adj_swapZero_iff, hy_zero hq₂ hp₀_mem, hy_q₂_at_q₁]
        exact h01
      exact ⟨y q₁ p₀, y q₂ p₀, w, hne_y, hadj₁, hadj₂, hcp₁.trans hcp₂.symm⟩

/-- For `1 < k` and `2 < ℓ`, no proper `starPosList`-list coloring of `starTranspositionGraph k ℓ`
has every nonempty color class an efficient dominating set (`SimpleGraph.IsPerfectCode`). -/
theorem not_all_isPerfectCode_of_isListColoring_starPosList {k ℓ : ℕ} (hk : 1 < k) (hℓ : 2 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hℓ)) c) :
    ¬ ∀ a : ℕ, (∃ v : MultisetPerm k ℓ, c v = a) →
      (starTranspositionGraph k ℓ).IsPerfectCode {v : MultisetPerm k ℓ | c v = a} := by
  intro hall
  obtain ⟨u, v, w, huv, huw, hwv, hcol⟩ :=
    exists_dist_two_eq_of_isListColoring_starPosList hk hℓ hc
  have hPC := hall (c u) ⟨u, rfl⟩
  exact huv (ne_of_mem_isPerfectCode_of_common_adj hPC rfl hcol.symm huw hwv)

end NonEfficiencyStarPosList

/-! ### 5. Concrete Desargues Graph Witnesses ($k = 2, \ell = 3$) -/

section DesarguesExample

/-- Every vertex of the Desargues graph `starTranspositionGraph 2 3` has a `starPosList` of
cardinality `2`. -/
theorem card_starPosList_two_three (v : MultisetPerm 2 3) :
    (starPosList (by decide) (by decide) v).card = 2 :=
  card_starPosList (by decide) (by decide) v

/-- The Desargues graph `starTranspositionGraph 2 3` admits a proper `starPosList`-list coloring. -/
theorem isListColorable_starPosList_two_three :
    (starTranspositionGraph 2 3).IsListColorable (starPosList (by decide) (by decide)) :=
  isListColorable_starPosList (by decide) (by decide)

/-- The canonical selector `starPosColoring` yields a proper `starPosList`-list coloring of the
Desargues graph `starTranspositionGraph 2 3`. -/
theorem isListColoring_starPosColoring_two_three :
    (starTranspositionGraph 2 3).IsListColoring (starPosList (by decide) (by decide))
      (starPosColoring (by decide) (by decide)) :=
  isListColoring_starPosColoring (by decide) (by decide)

/-- No proper `starPosList`-list coloring of the Desargues graph `starTranspositionGraph 2 3`
consists solely of efficient dominating color classes. -/
theorem not_all_isPerfectCode_two_three {c : MultisetPerm 2 3 → ℕ}
    (hc : (starTranspositionGraph 2 3).IsListColoring
      (starPosList (by decide) (by decide)) c) :
    ¬ ∀ a : ℕ, (∃ v : MultisetPerm 2 3, c v = a) →
      (starTranspositionGraph 2 3).IsPerfectCode {v : MultisetPerm 2 3 | c v = a} :=
  not_all_isPerfectCode_of_isListColoring_starPosList (by decide) (by decide) hc

end DesarguesExample

end Papers.arxiv_2602_09965
