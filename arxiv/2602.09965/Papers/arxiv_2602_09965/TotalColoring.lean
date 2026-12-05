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

public import Papers.arxiv_2602_09965.ListColoring
public import Papers.arxiv_2602_09965.StarDomination

/-!
# Total Colorings, Colored Six-Cycles, and Toroidal Cutouts of $ST_k^\ell$

Formalizes Section 5 (`\label{nuevo}`, lines 248–288) and the foundational $\Sigma E$-set
properties of $ST_k^2$ from Italo J. Dejter, *"List and total colorings of multiset permutation
graphs"* (`arXiv:2602.09965`, `te021026.tex`) under standard Lean axioms.

## Main declarations

- **Total colorings of $ST_k^\ell$ ($1 < \ell$)**: `starVertexColoringOfListColoring`,
  `starTotalColoringOfListColoring`, `starTotalColoring`,
  `colorable_totalGraph_starTranspositionGraph`, `starPosList_two_eq_singleton`,
  `starPosColoring_two_eq`.
- **$\Sigma E$-sets and efficient total coloring of $ST_k^2$**: `isPerfectCode_sigmaSet`,
  `isEllPerfectCode_one_sigmaSet`, `sigmaSet_partition_perfectCodes`, `starTotalColoringTwo`,
  `colorClass_starTotalColoringTwo_eq_sigmaSet`,
  `isEfficientTotalColoring_starTotalColoringTwo`,
  `chromaticNumber_totalGraph_starTranspositionTwo`, `three_le_edist_of_mem_sigmaSet`.
- **Type-1 and Type-2 colored `6`-cycles and toroidal cutouts**: `typeOneCycleVertex`,
  `typeOneCycleEmb`, `typeOneCycleEmb_opposite_edgePos`,
  `typeOneCycleEmb_external_mem_sigmaSet`, `typeTwoCycleVertex`, `typeTwoCycleEmb`,
  `typeTwoCycleEmb_alternating_edgePos`, `typeTwoCycleEmb_separates_three_typeOneCycles`,
  `card_starDiffPosSet_le_walk_length`, `wordThreeTwo`, `example13BaseWord`,
  `example13CycleEmb`, `example13CycleEmb_external_sigmaSet`, `edist_example13_adj_eq_three`,
  `edist_example13_antipodal_eq_five`, `toroidalCutoutGraph`,
  `toroidalCutoutGraph_disjoint_sigmaSet`, `toroidalCutoutGraph_contains_typeOneCycle`,
  `toroidalCutoutGraph_disjoint_adjacent_typeOneCycles`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 5 (`\label{nuevo}`, lines 248–288): Theorem 11 (lines 250–258), Theorem 12
  (`\label{teofig2}`, lines 260–271), Example 13 (`\label{exfig2}`, lines 273–275), and
  Corollary 14 (`\label{cutout}`, lines 277–288).
- Section 7 (`\label{s3}`, lines 334–344): `isPerfectCode_sigmaSet` and
  `sigmaSet_partition_perfectCodes` (Theorem 18, `\label{ultimo}`, also re-exported and extended
  in `SigmaDomination.lean`).

-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Total Colorings of $ST_k^\ell$ from Position-List Colorings -/

section TotalColoring

/-- Proper vertex coloring of `starTranspositionGraph k ℓ` on `Fin (k * ℓ - 1)` induced by any
proper `starPosList`-list coloring `c` by shifting nonzero position indices down by `1`. -/
def starVertexColoringOfListColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList hk (Nat.zero_lt_of_lt hℓ)) c) :
    (starTranspositionGraph k ℓ).Coloring (Fin (k * ℓ - 1)) :=
  Coloring.mk
    (fun v ↦ ⟨c v - 1, by
      obtain ⟨hlt, hpos, _⟩ :=
        (mem_starPosList_iff hk (Nat.zero_lt_of_lt hℓ) v (c v)).mp (hc.1 v)
      omega⟩)
    (fun {u v} hadj heq ↦ by
      obtain ⟨_, hpos_u, _⟩ :=
        (mem_starPosList_iff hk (Nat.zero_lt_of_lt hℓ) u (c u)).mp (hc.1 u)
      obtain ⟨_, hpos_v, _⟩ :=
        (mem_starPosList_iff hk (Nat.zero_lt_of_lt hℓ) v (c v)).mp (hc.1 v)
      have hval : c u - 1 = c v - 1 := congrArg Fin.val heq
      exact hc.2 hadj (by omega))

@[simp, grind =]
theorem starVertexColoringOfListColoring_apply_val {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList hk (Nat.zero_lt_of_lt hℓ)) c)
    (v : MultisetPerm k ℓ) :
    (starVertexColoringOfListColoring hk hℓ hc v).val = c v - 1 := by
  rfl

/-- Total coloring of `starTranspositionGraph k ℓ` on `Fin (k * ℓ - 1)` combining any proper
`starPosList`-list coloring `c` on vertices with `starEdgeColoring` on edges. -/
def starTotalColoringOfListColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList hk (Nat.zero_lt_of_lt hℓ)) c) :
    (starTranspositionGraph k ℓ).totalGraph.Coloring (Fin (k * ℓ - 1)) :=
  let hℓ0 : 0 < ℓ := Nat.zero_lt_of_lt hℓ
  totalColoringOfVertexAndEdge (starTranspositionGraph k ℓ)
    (starVertexColoringOfListColoring hk hℓ hc)
    (starEdgeColoring hk hℓ0)
    (isProperEdgeColoring_starEdgeColoring hk hℓ0)
    (fun v e hv heq ↦ by
      obtain ⟨hlt, hpos, hv_eq⟩ := (mem_starPosList_iff hk hℓ0 v (c v)).mp (hc.1 v)
      have he_ne0 : (starEdgePos hk hℓ0 e).val ≠ 0 :=
        fun h ↦ starEdgePos_ne_zeroFin hk hℓ0 e (Fin.ext h)
      have hval := congrArg Fin.val heq
      simp only [starVertexColoringOfListColoring_apply_val, starEdgeColoring_apply] at hval
      have hfin : (⟨c v, hlt⟩ : Fin (k * ℓ)) = starEdgePos hk hℓ0 e :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hv_eq
      exact mem_starEdgePos_ne hk hℓ0 hv hv_eq.symm)

/-- Definitional expansion of `starTotalColoringOfListColoring` on `V ⊕ edgeSet`. -/
theorem starTotalColoringOfListColoring_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList hk (Nat.zero_lt_of_lt hℓ)) c)
    (x : MultisetPerm k ℓ ⊕ (starTranspositionGraph k ℓ).edgeSet) :
    starTotalColoringOfListColoring hk hℓ hc x =
      match x with
      | Sum.inl v => starVertexColoringOfListColoring hk hℓ hc v
      | Sum.inr e => starEdgeColoring hk (Nat.zero_lt_of_lt hℓ) e := by
  rcases x with v | e <;> rfl

@[simp, grind =]
theorem starTotalColoringOfListColoring_inl_val {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList hk (Nat.zero_lt_of_lt hℓ)) c)
    (v : MultisetPerm k ℓ) :
    (starTotalColoringOfListColoring hk hℓ hc (Sum.inl v)).val = c v - 1 := by
  rfl

@[simp, grind =]
theorem starTotalColoringOfListColoring_inr {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    {c : MultisetPerm k ℓ → ℕ}
    (hc : (starTranspositionGraph k ℓ).IsListColoring
      (starPosList hk (Nat.zero_lt_of_lt hℓ)) c)
    (e : (starTranspositionGraph k ℓ).edgeSet) :
    starTotalColoringOfListColoring hk hℓ hc (Sum.inr e) =
      starEdgeColoring hk (Nat.zero_lt_of_lt hℓ) e := by
  rfl

/-- Canonical `(k * ℓ - 1)`-total coloring of `starTranspositionGraph k ℓ` for `0 < k` and
`1 < ℓ`, using `starPosColoring` on vertices and `starEdgeColoring` on edges. -/
def starTotalColoring {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) :
    (starTranspositionGraph k ℓ).totalGraph.Coloring (Fin (k * ℓ - 1)) :=
  starTotalColoringOfListColoring hk hℓ (isListColoring_starPosColoring hk hℓ)

/-- Definitional unfolding of `starTotalColoring`. -/
theorem starTotalColoring_def {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) :
    starTotalColoring hk hℓ =
      starTotalColoringOfListColoring hk hℓ (isListColoring_starPosColoring hk hℓ) := by
  rfl

@[simp, grind =]
theorem starTotalColoring_inl_val {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) (v : MultisetPerm k ℓ) :
    (starTotalColoring hk hℓ (Sum.inl v)).val = starPosColoring hk hℓ v - 1 := by
  rfl

@[simp, grind =]
theorem starTotalColoring_inr {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ)
    (e : (starTranspositionGraph k ℓ).edgeSet) :
    starTotalColoring hk hℓ (Sum.inr e) = starEdgeColoring hk (Nat.zero_lt_of_lt hℓ) e := by
  rfl

/-- For `0 < k` and `1 < ℓ`, the total graph of `starTranspositionGraph k ℓ` is
`(k * ℓ - 1)`-colorable. -/
theorem colorable_totalGraph_starTranspositionGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 < ℓ) :
    (starTranspositionGraph k ℓ).totalGraph.Colorable (k * ℓ - 1) :=
  ⟨starTotalColoring hk hℓ⟩

/-- When `ℓ = 2`, the position list `starPosList hk two_pos v` of any `v ∈ sigmaSet k hk i`
(`i ≠ 0`) is the singleton `{i.val}`. -/
theorem starPosList_two_eq_singleton {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) {v : MultisetPerm k 2}
    (hv : v ∈ MultisetPerm.sigmaSet k hk i) :
    starPosList hk two_pos v = {i.val} := by
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
  have hi_mem : i.val ∈ starPosList hk two_pos v :=
    (mem_starPosList_iff hk two_pos v i.val).mpr
      ⟨Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm 2 k), hi_pos, hv.symm⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (card_starPosList hk two_pos v)
  rw [ha] at hi_mem ⊢
  rw [Finset.mem_singleton.mp hi_mem]

/-- When `ℓ = 2`, `starPosColoring` sends every `v ∈ sigmaSet k hk i` (`i ≠ 0`) to `i.val`. -/
theorem starPosColoring_two_eq {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) {v : MultisetPerm k 2}
    (hv : v ∈ MultisetPerm.sigmaSet k hk i) :
    starPosColoring hk one_lt_two v = i.val := by
  have hmem := starPosColoring_mem_starPosList hk one_lt_two v
  rwa [starPosList_two_eq_singleton hk hi hv, Finset.mem_singleton] at hmem

end TotalColoring

/-! ### 2. $\Sigma E$-Sets and Efficient Total Colorings of $ST_k^2$ -/

section SigmaPerfectCodes

private lemma existsUnique_other_pos_two {k : ℕ} {v : MultisetPerm k 2} {p : Fin (k * 2)}
    {a : Fin k} (hvp : v p = a) :
    ∃! q : Fin (k * 2), q ≠ p ∧ v q = a := by
  let S : Finset (Fin (k * 2)) := Finset.univ.filter fun j ↦ v j = a
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  have hcard : (S.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hpS, v.card_filter_coe_eq a]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hqMem : q ∈ S.erase p := by rw [hq]; exact Finset.mem_singleton_self q
  have hqPair := Finset.mem_erase.mp hqMem
  refine ⟨q, ⟨hqPair.1, (Finset.mem_filter.mp hqPair.2).2⟩, fun q' ⟨hq'ne, hq'eq⟩ ↦ ?_⟩
  have hq'Mem : q' ∈ S.erase p :=
    Finset.mem_erase.mpr ⟨hq'ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'eq⟩⟩
  rwa [hq, Finset.mem_singleton] at hq'Mem

/-- Every pair-matching subset `MultisetPerm.sigmaSet k hk i` (`i ≠ 0`) is a `1`-perfect code
(`SimpleGraph.IsPerfectCode`, or $\Sigma E$-set) of `starTranspositionGraph k 2`. -/
theorem isPerfectCode_sigmaSet {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    (starTranspositionGraph k 2).IsPerfectCode (MultisetPerm.sigmaSet k hk i) := by
  let z : Fin (k * 2) := MultisetPerm.zeroFin hk two_pos
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  have hi'z : i' ≠ z := fun h ↦ hi (Fin.ext (by simpa [i', z] using congrArg Fin.val h))
  rw [isPerfectCode_iff]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · intro u hu w hw _ hadj
    obtain ⟨j, _, huj, rfl⟩ := (starTranspositionGraph_adj_iff hk two_pos).mp hadj
    have hui' : u z = u i' := hu
    have hwi' : u.swapZero hk two_pos j z = u.swapZero hk two_pos j i' := hw
    by_cases hji' : j = i'
    · exact huj (hji' ▸ hui')
    · rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos u hi'z (Ne.symm hji')] at hwi'
      exact huj (hui'.trans hwi'.symm)
  · have hvi' : v z ≠ v i' := hv
    obtain ⟨q, ⟨hqi', hvq⟩, hquniq⟩ := existsUnique_other_pos_two (p := i') (a := v i') rfl
    have hvzq : v z ≠ v q := fun h ↦ hvi' (h.trans hvq)
    refine ⟨v.swapZero hk two_pos q, ⟨?_, starTranspositionGraph_adj_swapZero hk two_pos v hvzq⟩,
      fun w ⟨hwS, hadj⟩ ↦ ?_⟩
    · rw [MultisetPerm.mem_sigmaSet_iff]
      change v.swapZero hk two_pos q z = v.swapZero hk two_pos q i'
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hi'z hqi'.symm]
      exact hvq
    · obtain ⟨m, _, hvm, rfl⟩ := (starTranspositionGraph_adj_iff hk two_pos).mp hadj
      have hwi' : v.swapZero hk two_pos m z = v.swapZero hk two_pos m i' := hwS
      have hmi' : m ≠ i' := fun h ↦ by
        subst h
        rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self] at hwi'
        exact hvi' hwi'.symm
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hi'z hmi'.symm] at hwi'
      rw [hquniq m ⟨hmi', hwi'⟩]

/-- Every `MultisetPerm.sigmaSet k hk i` (`i ≠ 0`) is also an `IsEllPerfectCode` at `ℓ = 1`. -/
theorem isEllPerfectCode_one_sigmaSet {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    IsEllPerfectCode (starTranspositionGraph k 2) 1 (MultisetPerm.sigmaSet k hk i) :=
  (isEllPerfectCode_one_iff_isPerfectCode_of_isIndepSet
    (three_lt_egirth_starTranspositionGraph k 2)
    (isPerfectCode_sigmaSet hk hi).isIndepSet).mpr (isPerfectCode_sigmaSet hk hi)

/-- The `2 * k - 1` subsets `MultisetPerm.sigmaSet k hk i` (`i ≠ 0`) are pairwise disjoint, cover
`MultisetPerm k 2`, and are each `1`-perfect codes of `starTranspositionGraph k 2`. -/
theorem sigmaSet_partition_perfectCodes {k : ℕ} (hk : 0 < k) :
    let I : Set (Fin (2 * k)) := {i : Fin (2 * k) | i ≠ ⟨0, Nat.mul_pos two_pos hk⟩}
    I.PairwiseDisjoint (MultisetPerm.sigmaSet k hk) ∧
      (⋃ i ∈ I, MultisetPerm.sigmaSet k hk i) = Set.univ ∧
      ∀ i ∈ I, (starTranspositionGraph k 2).IsPerfectCode (MultisetPerm.sigmaSet k hk i) :=
  ⟨MultisetPerm.pairwiseDisjoint_sigmaSet k hk,
    MultisetPerm.iUnion_sigmaSet k hk,
    fun _ hi ↦ isPerfectCode_sigmaSet hk hi⟩

/-- Canonical `(2 * k - 1)`-total coloring of `starTranspositionGraph k 2` for `0 < k`. -/
def starTotalColoringTwo {k : ℕ} (hk : 0 < k) :
    (starTranspositionGraph k 2).totalGraph.Coloring (Fin (2 * k - 1)) :=
  Coloring.mk
    (fun x ↦ (starTotalColoring hk one_lt_two x).cast (by rw [Nat.mul_comm]))
    (fun hadj heq ↦ (starTotalColoring hk one_lt_two).valid hadj (by
      have hv := congrArg Fin.val heq
      simp only [Fin.val_cast] at hv
      exact Fin.ext hv))

/-- Definitional expansion of `starTotalColoringTwo`. -/
theorem starTotalColoringTwo_def {k : ℕ} (hk : 0 < k)
    (x : MultisetPerm k 2 ⊕ (starTranspositionGraph k 2).edgeSet) :
    starTotalColoringTwo hk x =
      (starTotalColoring hk one_lt_two x).cast (by rw [Nat.mul_comm]) := by
  rfl

@[simp, grind =]
theorem starTotalColoringTwo_inl_val {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2) :
    (starTotalColoringTwo hk (Sum.inl v)).val = starPosColoring hk one_lt_two v - 1 := by
  rfl

@[simp, grind =]
theorem starTotalColoringTwo_inr_val {k : ℕ} (hk : 0 < k)
    (e : (starTranspositionGraph k 2).edgeSet) :
    (starTotalColoringTwo hk (Sum.inr e)).val = (starEdgePos hk two_pos e).val - 1 := by
  rw [starTotalColoringTwo_def, Fin.val_cast, starTotalColoring_inr, starEdgeColoring_apply]

/-- Vertex color class `a : Fin (2 * k - 1)` of `starTotalColoringTwo hk` coincides with
`MultisetPerm.sigmaSet k hk ⟨a.val + 1, ...⟩`. -/
theorem colorClass_starTotalColoringTwo_eq_sigmaSet {k : ℕ} (hk : 0 < k)
    (a : Fin (2 * k - 1)) :
    {v : MultisetPerm k 2 | starTotalColoringTwo hk (Sum.inl v) = a} =
      MultisetPerm.sigmaSet k hk ⟨a.val + 1, by omega⟩ := by
  ext v
  simp only [Set.mem_ofPred_eq]
  let idx : Fin (2 * k) := ⟨a.val + 1, by omega⟩
  have hidx_ne : idx ≠ ⟨0, Nat.mul_pos two_pos hk⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; simp [idx] at hv
  constructor
  · intro hcol
    obtain ⟨i, ⟨hi_ne, hvi⟩, _⟩ := MultisetPerm.existsUnique_eq_zero_of_two hk v
    have hpos := starPosColoring_two_eq hk hi_ne hvi
    have hval : starPosColoring hk one_lt_two v - 1 = a.val := congrArg Fin.val hcol
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi_ne (Fin.ext h)
    have hidx_eq : i = idx := Fin.ext (by dsimp [idx]; omega)
    change v ∈ MultisetPerm.sigmaSet k hk idx
    rwa [← hidx_eq]
  · intro hv
    refine Fin.ext ?_
    rw [starTotalColoringTwo_inl_val, starPosColoring_two_eq hk hidx_ne hv]
    dsimp [idx]

/-- For every `0 < k`, `starTotalColoringTwo hk` is an efficient total coloring of
`starTranspositionGraph k 2` whose vertex color classes are the $\Sigma E$-sets `sigmaSet k hk i`.
-/
theorem isEfficientTotalColoring_starTotalColoringTwo {k : ℕ} (hk : 0 < k) :
    IsEfficientTotalColoring (starTranspositionGraph k 2) (starTotalColoringTwo hk) := by
  have symm_cns : ∀ {u w : MultisetPerm k 2},
      u ∈ (starTranspositionGraph k 2).closedNeighborSet w →
      w ∈ (starTranspositionGraph k 2).closedNeighborSet u := fun h ↦ by
    rcases ((starTranspositionGraph k 2).mem_closedNeighborSet _ _).mp h with rfl | hadj
    · exact (starTranspositionGraph k 2).self_mem_closedNeighborSet _
    · exact ((starTranspositionGraph k 2).mem_closedNeighborSet _ _).mpr (Or.inr hadj.symm)
  intro v
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun a _ ↦ ?_⟩
  · let a := starTotalColoringTwo hk (Sum.inl w₁)
    have hPC := isPerfectCode_sigmaSet hk (i := ⟨a.val + 1, by omega⟩)
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv)
    rw [← colorClass_starTotalColoringTwo_eq_sigmaSet hk a] at hPC
    obtain ⟨_, _, huniq⟩ := hPC.existsUnique_closedNeighborSet v
    exact (huniq w₁ ⟨rfl, symm_cns hw₁⟩).trans (huniq w₂ ⟨heq.symm, symm_cns hw₂⟩).symm
  · have hPC := isPerfectCode_sigmaSet hk (i := ⟨a.val + 1, by omega⟩)
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv)
    rw [← colorClass_starTotalColoringTwo_eq_sigmaSet hk a] at hPC
    obtain ⟨u, ⟨hu_col, huv⟩, _⟩ := hPC.existsUnique_closedNeighborSet v
    exact ⟨u, symm_cns huv, hu_col⟩

/-- For every `0 < k`, the total chromatic number of `starTranspositionGraph k 2` equals
`2 * k - 1` (`Δ + 1`). -/
theorem chromaticNumber_totalGraph_starTranspositionTwo {k : ℕ} (hk : 0 < k) :
    (starTranspositionGraph k 2).totalGraph.chromaticNumber = (2 * k - 1 : ℕ) := by
  apply le_antisymm
  · exact Colorable.chromaticNumber_le ⟨starTotalColoringTwo hk⟩
  · let v₀ := MultisetPerm.canonicalWord k 2 two_pos
    have hdeg := isRegularOfDegree_starTranspositionGraph hk two_pos v₀
    have hle := degree_add_one_le_chromaticNumber_totalGraph (starTranspositionGraph k 2) v₀
    rw [hdeg] at hle
    have hcast : ((2 * k - 1 : ℕ) : ℕ∞) = (((k - 1) * 2 : ℕ) : ℕ∞) + 1 := by
      norm_cast; omega
    rwa [hcast]

/-- Distinct vertices belonging to the same $\Sigma E$-set `sigmaSet k hk i` (`i ≠ 0`) lie at graph
distance at least `3` in `starTranspositionGraph k 2`. -/
theorem three_le_edist_of_mem_sigmaSet {k : ℕ} (hk : 0 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos hk⟩) {u v : MultisetPerm k 2}
    (hu : u ∈ MultisetPerm.sigmaSet k hk i) (hv : v ∈ MultisetPerm.sigmaSet k hk i)
    (hne : u ≠ v) :
    (3 : ℕ∞) ≤ (starTranspositionGraph k 2).edist u v := by
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
  let a : Fin (2 * k - 1) := ⟨i.val - 1, by omega⟩
  have ha_eq : (⟨a.val + 1, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by dsimp [a]; omega)
  have hcol : ∀ {w : MultisetPerm k 2}, w ∈ MultisetPerm.sigmaSet k hk i →
      starTotalColoringTwo hk (Sum.inl w) = a := fun hw ↦ by
    change _ ∈ {x : MultisetPerm k 2 | starTotalColoringTwo hk (Sum.inl x) = a}
    rwa [colorClass_starTotalColoringTwo_eq_sigmaSet hk a, ha_eq]
  exact (isEfficientTotalColoring_starTotalColoringTwo hk).three_le_edist_of_eq hne
    ((hcol hu).trans (hcol hv).symm)

end SigmaPerfectCodes

/-! ### 3. Type-1 and Type-2 Colored Six-Cycles, Distance Witnesses, and Toroidal Cutouts -/

section ColoredSixCycles

/-- Vertex sequence of a Type-1 `6`-cycle $C(c_1, c_2, c_3)$ in `starTranspositionGraph k 2`
generated by permuting two distinct symbols `v 0 = v c₁` and `v c₂ = v c₃` across
`{0, c₁, c₂, c₃}`. -/
def typeOneCycleVertex {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) (r : Fin 6) : MultisetPerm k 2 :=
  let v₁ := v.swapZero hk two_pos c₃
  let v₂ := v₁.swapZero hk two_pos c₁
  let v₃ := v₂.swapZero hk two_pos c₂
  let v₄ := v₃.swapZero hk two_pos c₃
  let v₅ := v₄.swapZero hk two_pos c₁
  match r.val with
  | 0 => v
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | _ => v₅

@[simp]
theorem typeOneCycleVertex_zero {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) : typeOneCycleVertex hk v c₁ c₂ c₃ 0 = v := by rfl

@[simp]
theorem typeOneCycleVertex_one {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) :
    typeOneCycleVertex hk v c₁ c₂ c₃ 1 = v.swapZero hk two_pos c₃ := by rfl

@[simp]
theorem typeOneCycleVertex_two {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) :
    typeOneCycleVertex hk v c₁ c₂ c₃ 2 =
      (typeOneCycleVertex hk v c₁ c₂ c₃ 1).swapZero hk two_pos c₁ := by rfl

@[simp]
theorem typeOneCycleVertex_three {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) :
    typeOneCycleVertex hk v c₁ c₂ c₃ 3 =
      (typeOneCycleVertex hk v c₁ c₂ c₃ 2).swapZero hk two_pos c₂ := by rfl

@[simp]
theorem typeOneCycleVertex_four {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) :
    typeOneCycleVertex hk v c₁ c₂ c₃ 4 =
      (typeOneCycleVertex hk v c₁ c₂ c₃ 3).swapZero hk two_pos c₃ := by rfl

@[simp]
theorem typeOneCycleVertex_five {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (c₁ c₂ c₃ : Fin (k * 2)) :
    typeOneCycleVertex hk v c₁ c₂ c₃ 5 =
      (typeOneCycleVertex hk v c₁ c₂ c₃ 4).swapZero hk two_pos c₁ := by rfl

private lemma typeOneCycleVertex_eval {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {c₁ c₂ c₃ : Fin (k * 2)}
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃) (r : Fin 6) :
    let z := MultisetPerm.zeroFin hk two_pos
    let a := v z
    let b := v c₂
    let u := typeOneCycleVertex hk v c₁ c₂ c₃ r
    (u z = ![a, b, a, b, a, b] r ∧
      u c₁ = ![a, a, b, b, b, a] r ∧
      u c₂ = ![b, b, b, a, a, a] r ∧
      u c₃ = ![b, a, a, a, b, b] r) ∧
      (∀ {j : Fin (k * 2)}, j ≠ z → j ≠ c₁ → j ≠ c₂ → j ≠ c₃ → u j = v j) := by
  dsimp only
  have s0 := MultisetPerm.swapZero_apply_zeroFin hk two_pos
  have ss := MultisetPerm.swapZero_apply_self hk two_pos
  have so := @MultisetPerm.swapZero_apply_of_ne k 2 hk two_pos
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [typeOneCycleVertex_zero, Fin.isValue, Matrix.cons_val_zero]
    exact ⟨⟨trivial, hzc₁.symm, trivial, hc₂₃eq.symm⟩, fun _ _ _ _ ↦ trivial⟩
  · simp only [typeOneCycleVertex_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨⟨by rw [s0, ← hc₂₃eq], by rw [so _ hc₁z hc₁₃, ← hzc₁],
      by rw [so _ hc₂z hc₂₃], by rw [ss]⟩, fun hjz _ _ hj3 ↦ so _ hjz hj3⟩
  · simp only [typeOneCycleVertex_two, typeOneCycleVertex_one, Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hc₁z hc₁₃, ← hzc₁], by rw [ss, s0, ← hc₂₃eq],
      by rw [so _ hc₂z hc₁₂.symm, so _ hc₂z hc₂₃], by rw [so _ hc₃z hc₁₃.symm, ss]⟩,
      fun hjz hj1 _ hj3 ↦ by rw [so _ hjz hj1, so _ hjz hj3]⟩
  · simp only [typeOneCycleVertex_three, typeOneCycleVertex_two, typeOneCycleVertex_one,
      Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hc₂z hc₁₂.symm, so _ hc₂z hc₂₃],
      by rw [so _ hc₁z hc₁₂, ss, s0, ← hc₂₃eq], by rw [ss, s0, so _ hc₁z hc₁₃, ← hzc₁],
      by rw [so _ hc₃z hc₂₃.symm, so _ hc₃z hc₁₃.symm, ss]⟩,
      fun hjz hj1 hj2 hj3 ↦ by rw [so _ hjz hj2, so _ hjz hj1, so _ hjz hj3]⟩
  · simp only [typeOneCycleVertex_four, typeOneCycleVertex_three, typeOneCycleVertex_two,
      typeOneCycleVertex_one, Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hc₃z hc₂₃.symm, so _ hc₃z hc₁₃.symm, ss],
      by rw [so _ hc₁z hc₁₃, so _ hc₁z hc₁₂, ss, s0, ← hc₂₃eq],
      by rw [so _ hc₂z hc₂₃, ss, s0, so _ hc₁z hc₁₃, ← hzc₁],
      by rw [ss, s0, so _ hc₂z hc₁₂.symm, so _ hc₂z hc₂₃]⟩,
      fun hjz hj1 hj2 hj3 ↦ by rw [so _ hjz hj3, so _ hjz hj2, so _ hjz hj1, so _ hjz hj3]⟩
  · simp only [typeOneCycleVertex_five, typeOneCycleVertex_four, typeOneCycleVertex_three,
      typeOneCycleVertex_two, typeOneCycleVertex_one, Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hc₁z hc₁₃, so _ hc₁z hc₁₂, ss, s0, ← hc₂₃eq],
      by rw [ss, s0, so _ hc₃z hc₂₃.symm, so _ hc₃z hc₁₃.symm, ss],
      by rw [so _ hc₂z hc₁₂.symm, so _ hc₂z hc₂₃, ss, s0, so _ hc₁z hc₁₃, ← hzc₁],
      by rw [so _ hc₃z hc₁₃.symm, ss, s0, so _ hc₂z hc₁₂.symm, so _ hc₂z hc₂₃]⟩,
      fun hjz hj1 hj2 hj3 ↦ by
        rw [so _ hjz hj1, so _ hjz hj3, so _ hjz hj2, so _ hjz hj1, so _ hjz hj3]⟩

private lemma typeOneCycleVertex_five_swap_eq_zero {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {c₁ c₂ c₃ : Fin (k * 2)}
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃) :
    (typeOneCycleVertex hk v c₁ c₂ c₃ 5).swapZero hk two_pos c₂ = v := by
  obtain ⟨⟨h5z, h51, h52, h53⟩, hrest⟩ :=
    typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq 5
  dsimp at h5z h51 h52 h53
  refine MultisetPerm.ext fun j ↦ ?_
  by_cases hjz : j = MultisetPerm.zeroFin hk two_pos
  · rw [hjz, MultisetPerm.swapZero_apply_zeroFin, h52]
  · by_cases hj2 : j = c₂
    · rw [hj2, MultisetPerm.swapZero_apply_self, h5z]
    · rw [MultisetPerm.swapZero_apply_of_ne hk two_pos _ hjz hj2]
      by_cases hj1 : j = c₁
      · rw [hj1, h51, hzc₁]
      · by_cases hj3 : j = c₃
        · rw [hj3, h53, hc₂₃eq]
        · exact hrest hjz hj1 hj2 hj3

private lemma not_adj_of_same_zero {k : ℕ} (hk : 0 < k) {u w : MultisetPerm k 2}
    (heqz : u (MultisetPerm.zeroFin hk two_pos) = w (MultisetPerm.zeroFin hk two_pos)) :
    ¬ (starTranspositionGraph k 2).Adj u w := fun hadj ↦ by
  obtain ⟨j, _, hne, rfl⟩ := (starTranspositionGraph_adj_iff hk two_pos).mp hadj
  rw [MultisetPerm.swapZero_apply_zeroFin] at heqz
  exact hne heqz

private lemma not_adj_of_two_diff {k : ℕ} (hk : 0 < k) {u w : MultisetPerm k 2}
    {p q : Fin (k * 2)} (hpz : p ≠ MultisetPerm.zeroFin hk two_pos)
    (hqz : q ≠ MultisetPerm.zeroFin hk two_pos) (hpq : p ≠ q)
    (hup : u p ≠ w p) (huq : u q ≠ w q) :
    ¬ (starTranspositionGraph k 2).Adj u w := fun hadj ↦ by
  obtain ⟨j, _, hne, rfl⟩ := (starTranspositionGraph_adj_iff hk two_pos).mp hadj
  have hdiff := starDiffPosSet_swapZero hk two_pos hne
  have hp_mem := (mem_starDiffPosSet_iff hk two_pos u _ p).mpr ⟨hpz, hup⟩
  have hq_mem := (mem_starDiffPosSet_iff hk two_pos u _ q).mpr ⟨hqz, huq⟩
  rw [hdiff, Finset.mem_singleton] at hp_mem hq_mem
  exact hpq (hp_mem.trans hq_mem.symm)

private lemma cycleGraph_six_adj_iff {r₁ r₂ : Fin 6} :
    (cycleGraph 6).Adj r₁ r₂ ↔ r₂ = r₁ + 1 ∨ r₁ = r₂ + 1 := by
  fin_cases r₁ <;> fin_cases r₂ <;> decide

/-- Induced `6`-cycle embedding `cycleGraph 6 ↪g starTranspositionGraph k 2` of Type 1
($C(c_1, c_2, c_3)$), whose three pairs of opposite edges carry the three colors `c₁, c₂, c₃`. -/
def typeOneCycleEmb {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {c₁ c₂ c₃ : Fin (k * 2)}
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin hk two_pos) ≠ v c₂) :
    cycleGraph 6 ↪g starTranspositionGraph k 2 where
  toFun := typeOneCycleVertex hk v c₁ c₂ c₃
  inj' r₁ r₂ heq := by
    obtain ⟨⟨hz1, hc1_1, hc2_1, _⟩, _⟩ :=
      typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r₁
    obtain ⟨⟨hz2, hc1_2, hc2_2, _⟩, _⟩ :=
      typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r₂
    have ez := hz1.symm.trans ((congrArg (· (MultisetPerm.zeroFin hk two_pos)) heq).trans hz2)
    have e1 := hc1_1.symm.trans ((congrArg (· c₁) heq).trans hc1_2)
    have e2 := hc2_1.symm.trans ((congrArg (· c₂) heq).trans hc2_2)
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp at ez e1 e2
    all_goals first
      | rfl
      | exact absurd ez hab
      | exact absurd ez.symm hab
      | exact absurd e1 hab
      | exact absurd e1.symm hab
      | exact absurd e2 hab
      | exact absurd e2.symm hab
  map_rel_iff' {r₁ r₂} := by
    have ev := fun r ↦
      (typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r).1
    have hwrap :=
      typeOneCycleVertex_five_swap_eq_zero hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq
    let f := typeOneCycleVertex hk v c₁ c₂ c₃
    have hadj : ∀ r : Fin 6, (starTranspositionGraph k 2).Adj (f r) (f (r + 1)) := by
      intro r
      fin_cases r <;> dsimp [f]
      · rw [typeOneCycleVertex_zero, typeOneCycleVertex_one]
        exact starTranspositionGraph_adj_swapZero hk two_pos v
          (by rw [← hc₂₃eq]; exact hab)
      · rw [typeOneCycleVertex_two]
        exact starTranspositionGraph_adj_swapZero hk two_pos (f 1)
          (by rw [(ev 1).1, (ev 1).2.1]; exact hab.symm)
      · rw [typeOneCycleVertex_three]
        exact starTranspositionGraph_adj_swapZero hk two_pos (f 2)
          (by rw [(ev 2).1, (ev 2).2.2.1]; exact hab)
      · rw [typeOneCycleVertex_four]
        exact starTranspositionGraph_adj_swapZero hk two_pos (f 3)
          (by rw [(ev 3).1, (ev 3).2.2.2]; exact hab.symm)
      · rw [typeOneCycleVertex_five]
        exact starTranspositionGraph_adj_swapZero hk two_pos (f 4)
          (by rw [(ev 4).1, (ev 4).2.1]; exact hab)
      · change (starTranspositionGraph k 2).Adj (f 5) (f 0)
        rw [show f 0 = (f 5).swapZero hk two_pos c₂ from hwrap.symm]
        exact starTranspositionGraph_adj_swapZero hk two_pos (f 5)
          (by rw [(ev 5).1, (ev 5).2.2.1]; exact hab.symm)
    have hn03 : ¬ (starTranspositionGraph k 2).Adj (f 0) (f 3) :=
      not_adj_of_two_diff hk hc₁z hc₂z hc₁₂
        (by rw [(ev 0).2.1, (ev 3).2.1]; exact hab)
        (by rw [(ev 0).2.2.1, (ev 3).2.2.1]; exact hab.symm)
    have hn14 : ¬ (starTranspositionGraph k 2).Adj (f 1) (f 4) :=
      not_adj_of_two_diff hk hc₁z hc₂z hc₁₂
        (by rw [(ev 1).2.1, (ev 4).2.1]; exact hab)
        (by rw [(ev 1).2.2.1, (ev 4).2.2.1]; exact hab.symm)
    have hn25 : ¬ (starTranspositionGraph k 2).Adj (f 2) (f 5) :=
      not_adj_of_two_diff hk hc₁z hc₃z hc₁₃
        (by rw [(ev 2).2.1, (ev 5).2.1]; exact hab.symm)
        (by rw [(ev 2).2.2.2, (ev 5).2.2.2]; exact hab)
    have hnsame : ∀ (x y : Fin 6),
        (![v (MultisetPerm.zeroFin hk two_pos), v c₂, v (MultisetPerm.zeroFin hk two_pos),
           v c₂, v (MultisetPerm.zeroFin hk two_pos), v c₂] : Fin 6 → Fin k) x =
        (![v (MultisetPerm.zeroFin hk two_pos), v c₂, v (MultisetPerm.zeroFin hk two_pos),
           v c₂, v (MultisetPerm.zeroFin hk two_pos), v c₂] : Fin 6 → Fin k) y →
        ¬ (starTranspositionGraph k 2).Adj (f x) (f y) :=
      fun x y h ↦ not_adj_of_same_zero hk (by rw [(ev x).1, (ev y).1]; exact h)
    change (starTranspositionGraph k 2).Adj (f r₁) (f r₂) ↔ (cycleGraph 6).Adj r₁ r₂
    refine ⟨fun hadj_g ↦ by_contra fun hnc ↦ ?_, fun hcyc ↦ ?_⟩
    · have hnon : ¬ (starTranspositionGraph k 2).Adj (f r₁) (f r₂) := by
        fin_cases r₁ <;> fin_cases r₂
        all_goals first
          | exact absurd (by decide : (cycleGraph 6).Adj _ _) hnc
          | exact hnsame _ _ rfl
          | exact hn03
          | exact fun h ↦ hn03 h.symm
          | exact hn14
          | exact fun h ↦ hn14 h.symm
          | exact hn25
          | exact fun h ↦ hn25 h.symm
      exact hnon hadj_g
    · rcases cycleGraph_six_adj_iff.mp hcyc with rfl | rfl
      · exact hadj r₁
      · exact (hadj r₂).symm

@[simp, grind =]
theorem typeOneCycleEmb_apply {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {c₁ c₂ c₃ : Fin (k * 2)}
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin hk two_pos) ≠ v c₂) (r : Fin 6) :
    typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab r =
      typeOneCycleVertex hk v c₁ c₂ c₃ r := by
  rfl

/-- Opposite edges of a Type-1 `6`-cycle `typeOneCycleEmb` carry identical `starEdgePos` colors
in `{c₁, c₂, c₃}`: `(c₃, c₁, c₂, c₃, c₁, c₂)`. -/
theorem typeOneCycleEmb_opposite_edgePos {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {c₁ c₂ c₃ : Fin (k * 2)}
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin hk two_pos) ≠ v c₂) :
    let C := typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
    starEdgePos hk two_pos ⟨s(C 0, C 1), C.map_adj_iff.mpr (by decide)⟩ = c₃ ∧
    starEdgePos hk two_pos ⟨s(C 3, C 4), C.map_adj_iff.mpr (by decide)⟩ = c₃ ∧
    starEdgePos hk two_pos ⟨s(C 1, C 2), C.map_adj_iff.mpr (by decide)⟩ = c₁ ∧
    starEdgePos hk two_pos ⟨s(C 4, C 5), C.map_adj_iff.mpr (by decide)⟩ = c₁ ∧
    starEdgePos hk two_pos ⟨s(C 2, C 3), C.map_adj_iff.mpr (by decide)⟩ = c₂ ∧
    starEdgePos hk two_pos ⟨s(C 5, C 0), C.map_adj_iff.mpr (by decide)⟩ = c₂ := by
  dsimp only
  have hwrap := typeOneCycleVertex_five_swap_eq_zero hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq
  refine ⟨starEdgePos_mk_swapZero hk two_pos _ c₃ _,
    starEdgePos_mk_swapZero hk two_pos _ c₃ _,
    starEdgePos_mk_swapZero hk two_pos _ c₁ _,
    starEdgePos_mk_swapZero hk two_pos _ c₁ _,
    starEdgePos_mk_swapZero hk two_pos _ c₂ _, ?_⟩
  let C := typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
  have hadj50 : (starTranspositionGraph k 2).Adj (C 5) (C 0) := C.map_adj_iff.mpr (by decide)
  have h50eq : C 0 = (C 5).swapZero hk two_pos c₂ := hwrap.symm
  have hadj' : (starTranspositionGraph k 2).Adj (C 5) ((C 5).swapZero hk two_pos c₂) :=
    h50eq ▸ hadj50
  have hedge : (⟨s(C 5, C 0), hadj50⟩ : (starTranspositionGraph k 2).edgeSet) =
      ⟨s(C 5, (C 5).swapZero hk two_pos c₂), hadj'⟩ :=
    Subtype.ext (congrArg (fun w ↦ s(C 5, w)) h50eq)
  rw [hedge, starEdgePos_mk_swapZero]

/-- Every external neighbor of a Type-1 `6`-cycle `C(c₁, c₂, c₃)` along an unused edge color `d`
carrying a third symbol `v d = v d'` (`d ≠ d'`, `d, d' ∉ {0, c₁, c₂, c₃}`) belongs to the common
$\Sigma E$-set `sigmaSet k hk (d'.cast _)`. -/
theorem typeOneCycleEmb_external_mem_sigmaSet {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {c₁ c₂ c₃ d d' : Fin (k * 2)}
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin hk two_pos) ≠ v c₂)
    (hdz : d ≠ MultisetPerm.zeroFin hk two_pos)
    (hdc₁ : d ≠ c₁) (hdc₂ : d ≠ c₂) (hdc₃ : d ≠ c₃)
    (hd'z : d' ≠ MultisetPerm.zeroFin hk two_pos)
    (hd'c₁ : d' ≠ c₁) (hd'c₂ : d' ≠ c₂) (hd'c₃ : d' ≠ c₃)
    (hdd' : d ≠ d') (hvdd' : v d = v d')
    (hvda : v d ≠ v (MultisetPerm.zeroFin hk two_pos)) (hvdb : v d ≠ v c₂)
    (r : Fin 6) :
    let u := typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab r
    (starTranspositionGraph k 2).Adj u (u.swapZero hk two_pos d) ∧
      u.swapZero hk two_pos d ∈ MultisetPerm.sigmaSet k hk (d'.cast (Nat.mul_comm k 2)) := by
  dsimp only
  obtain ⟨⟨hrz, _⟩, hrest⟩ :=
    typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r
  let u := typeOneCycleVertex hk v c₁ c₂ c₃ r
  have hud : u d = v d := hrest hdz hdc₁ hdc₂ hdc₃
  have hud' : u d' = v d' := hrest hd'z hd'c₁ hd'c₂ hd'c₃
  have huz_ne : u (MultisetPerm.zeroFin hk two_pos) ≠ u d := by
    change typeOneCycleVertex hk v c₁ c₂ c₃ r (MultisetPerm.zeroFin hk two_pos) ≠ u d
    rw [hrz, hud]
    fin_cases r <;> dsimp <;> first | exact hvda.symm | exact hvdb.symm
  refine ⟨starTranspositionGraph_adj_swapZero hk two_pos u huz_ne, ?_⟩
  rw [MultisetPerm.mem_sigmaSet_iff]
  change u.swapZero hk two_pos d (MultisetPerm.zeroFin hk two_pos) = u.swapZero hk two_pos d d'
  rw [MultisetPerm.swapZero_apply_zeroFin,
    MultisetPerm.swapZero_apply_of_ne hk two_pos u hd'z hdd'.symm, hud, hud', hvdd']

/-- Vertex sequence of a Type-2 `6`-cycle $C(d_1, d_2)$ in `starTranspositionGraph k 2` generated
by alternating star transpositions at `d₁` and `d₂` on three distinct symbols `{v 0, v d₁, v d₂}`.
-/
def typeTwoCycleVertex {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) (r : Fin 6) : MultisetPerm k 2 :=
  let v₁ := v.swapZero hk two_pos d₁
  let v₂ := v₁.swapZero hk two_pos d₂
  let v₃ := v₂.swapZero hk two_pos d₁
  let v₄ := v₃.swapZero hk two_pos d₂
  let v₅ := v₄.swapZero hk two_pos d₁
  match r.val with
  | 0 => v
  | 1 => v₁
  | 2 => v₂
  | 3 => v₃
  | 4 => v₄
  | _ => v₅

@[simp]
theorem typeTwoCycleVertex_zero {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) : typeTwoCycleVertex hk v d₁ d₂ 0 = v := by rfl

@[simp]
theorem typeTwoCycleVertex_one {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) :
    typeTwoCycleVertex hk v d₁ d₂ 1 = v.swapZero hk two_pos d₁ := by rfl

@[simp]
theorem typeTwoCycleVertex_two {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) :
    typeTwoCycleVertex hk v d₁ d₂ 2 =
      (typeTwoCycleVertex hk v d₁ d₂ 1).swapZero hk two_pos d₂ := by rfl

@[simp]
theorem typeTwoCycleVertex_three {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) :
    typeTwoCycleVertex hk v d₁ d₂ 3 =
      (typeTwoCycleVertex hk v d₁ d₂ 2).swapZero hk two_pos d₁ := by rfl

@[simp]
theorem typeTwoCycleVertex_four {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) :
    typeTwoCycleVertex hk v d₁ d₂ 4 =
      (typeTwoCycleVertex hk v d₁ d₂ 3).swapZero hk two_pos d₂ := by rfl

@[simp]
theorem typeTwoCycleVertex_five {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    (d₁ d₂ : Fin (k * 2)) :
    typeTwoCycleVertex hk v d₁ d₂ 5 =
      (typeTwoCycleVertex hk v d₁ d₂ 4).swapZero hk two_pos d₁ := by rfl

private lemma typeTwoCycleVertex_eval {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {d₁ d₂ : Fin (k * 2)}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₂z : d₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₁₂ : d₁ ≠ d₂) (r : Fin 6) :
    let z := MultisetPerm.zeroFin hk two_pos
    let a := v z
    let b := v d₁
    let c := v d₂
    let u := typeTwoCycleVertex hk v d₁ d₂ r
    (u z = ![a, b, c, a, b, c] r ∧
      u d₁ = ![b, a, a, c, c, b] r ∧
      u d₂ = ![c, c, b, b, a, a] r) ∧
      (∀ {j : Fin (k * 2)}, j ≠ z → j ≠ d₁ → j ≠ d₂ → u j = v j) := by
  dsimp only
  have s0 := MultisetPerm.swapZero_apply_zeroFin hk two_pos
  have ss := MultisetPerm.swapZero_apply_self hk two_pos
  have so := @MultisetPerm.swapZero_apply_of_ne k 2 hk two_pos
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [typeTwoCycleVertex_zero, Fin.isValue, Matrix.cons_val_zero]
    exact ⟨⟨trivial, trivial, trivial⟩, fun _ _ _ ↦ trivial⟩
  · simp only [typeTwoCycleVertex_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨⟨by rw [s0], by rw [ss], by rw [so _ hd₂z hd₁₂.symm]⟩, fun hjz hj1 _ ↦ so _ hjz hj1⟩
  · simp only [typeTwoCycleVertex_two, typeTwoCycleVertex_one, Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hd₂z hd₁₂.symm], by rw [so _ hd₁z hd₁₂, ss], by rw [ss, s0]⟩,
      fun hjz hj1 hj2 ↦ by rw [so _ hjz hj2, so _ hjz hj1]⟩
  · simp only [typeTwoCycleVertex_three, typeTwoCycleVertex_two, typeTwoCycleVertex_one,
      Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hd₁z hd₁₂, ss], by rw [ss, s0, so _ hd₂z hd₁₂.symm],
      by rw [so _ hd₂z hd₁₂.symm, ss, s0]⟩,
      fun hjz hj1 hj2 ↦ by rw [so _ hjz hj1, so _ hjz hj2, so _ hjz hj1]⟩
  · simp only [typeTwoCycleVertex_four, typeTwoCycleVertex_three, typeTwoCycleVertex_two,
      typeTwoCycleVertex_one, Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hd₂z hd₁₂.symm, ss, s0],
      by rw [so _ hd₁z hd₁₂, ss, s0, so _ hd₂z hd₁₂.symm],
      by rw [ss, s0, so _ hd₁z hd₁₂, ss]⟩,
      fun hjz hj1 hj2 ↦ by rw [so _ hjz hj2, so _ hjz hj1, so _ hjz hj2, so _ hjz hj1]⟩
  · simp only [typeTwoCycleVertex_five, typeTwoCycleVertex_four, typeTwoCycleVertex_three,
      typeTwoCycleVertex_two, typeTwoCycleVertex_one, Fin.isValue, Matrix.cons_val]
    exact ⟨⟨by rw [s0, so _ hd₁z hd₁₂, ss, s0, so _ hd₂z hd₁₂.symm],
      by rw [ss, s0, so _ hd₂z hd₁₂.symm, ss, s0],
      by rw [so _ hd₂z hd₁₂.symm, ss, s0, so _ hd₁z hd₁₂, ss]⟩,
      fun hjz hj1 hj2 ↦ by
        rw [so _ hjz hj1, so _ hjz hj2, so _ hjz hj1, so _ hjz hj2, so _ hjz hj1]⟩

private lemma typeTwoCycleVertex_five_swap_eq_zero {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {d₁ d₂ : Fin (k * 2)}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₂z : d₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₁₂ : d₁ ≠ d₂) :
    (typeTwoCycleVertex hk v d₁ d₂ 5).swapZero hk two_pos d₂ = v := by
  obtain ⟨⟨h5z, h51, h52⟩, hrest⟩ := typeTwoCycleVertex_eval hk v hd₁z hd₂z hd₁₂ 5
  dsimp at h5z h51 h52
  refine MultisetPerm.ext fun j ↦ ?_
  by_cases hjz : j = MultisetPerm.zeroFin hk two_pos
  · rw [hjz, MultisetPerm.swapZero_apply_zeroFin, h52]
  · by_cases hj2 : j = d₂
    · rw [hj2, MultisetPerm.swapZero_apply_self, h5z]
    · rw [MultisetPerm.swapZero_apply_of_ne hk two_pos _ hjz hj2]
      by_cases hj1 : j = d₁
      · rw [hj1, h51]
      · exact hrest hjz hj1 hj2

/-- Induced `6`-cycle embedding `cycleGraph 6 ↪g starTranspositionGraph k 2` of Type 2
($C(d_1, d_2)$), whose edges alternate between the two colors `d₁` and `d₂`. -/
def typeTwoCycleEmb {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {d₁ d₂ : Fin (k * 2)}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₂z : d₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₁₂ : d₁ ≠ d₂)
    (h01 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₁)
    (h02 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₂)
    (h12 : v d₁ ≠ v d₂) :
    cycleGraph 6 ↪g starTranspositionGraph k 2 where
  toFun := typeTwoCycleVertex hk v d₁ d₂
  inj' r₁ r₂ heq := by
    obtain ⟨⟨hz1, hd1_1, _⟩, _⟩ := typeTwoCycleVertex_eval hk v hd₁z hd₂z hd₁₂ r₁
    obtain ⟨⟨hz2, hd1_2, _⟩, _⟩ := typeTwoCycleVertex_eval hk v hd₁z hd₂z hd₁₂ r₂
    have ez := hz1.symm.trans ((congrArg (· (MultisetPerm.zeroFin hk two_pos)) heq).trans hz2)
    have e1 := hd1_1.symm.trans ((congrArg (· d₁) heq).trans hd1_2)
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp at ez e1
    all_goals first
      | rfl
      | exact absurd ez h01
      | exact absurd ez.symm h01
      | exact absurd ez h02
      | exact absurd ez.symm h02
      | exact absurd ez h12
      | exact absurd ez.symm h12
      | exact absurd e1 h01
      | exact absurd e1.symm h01
      | exact absurd e1 h02
      | exact absurd e1.symm h02
      | exact absurd e1 h12
      | exact absurd e1.symm h12
  map_rel_iff' {r₁ r₂} := by
    have ev := fun r ↦ (typeTwoCycleVertex_eval hk v hd₁z hd₂z hd₁₂ r).1
    have hwrap := typeTwoCycleVertex_five_swap_eq_zero hk v hd₁z hd₂z hd₁₂
    let g := typeTwoCycleVertex hk v d₁ d₂
    have hadj : ∀ r : Fin 6, (starTranspositionGraph k 2).Adj (g r) (g (r + 1)) := by
      intro r
      fin_cases r <;> dsimp [g]
      · rw [typeTwoCycleVertex_zero, typeTwoCycleVertex_one]
        exact starTranspositionGraph_adj_swapZero hk two_pos v h01
      · rw [typeTwoCycleVertex_two]
        exact starTranspositionGraph_adj_swapZero hk two_pos (g 1)
          (by rw [(ev 1).1, (ev 1).2.2]; exact h12)
      · rw [typeTwoCycleVertex_three]
        exact starTranspositionGraph_adj_swapZero hk two_pos (g 2)
          (by rw [(ev 2).1, (ev 2).2.1]; exact h02.symm)
      · rw [typeTwoCycleVertex_four]
        exact starTranspositionGraph_adj_swapZero hk two_pos (g 3)
          (by rw [(ev 3).1, (ev 3).2.2]; exact h01)
      · rw [typeTwoCycleVertex_five]
        exact starTranspositionGraph_adj_swapZero hk two_pos (g 4)
          (by rw [(ev 4).1, (ev 4).2.1]; exact h12)
      · change (starTranspositionGraph k 2).Adj (g 5) (g 0)
        rw [show g 0 = (g 5).swapZero hk two_pos d₂ from hwrap.symm]
        exact starTranspositionGraph_adj_swapZero hk two_pos (g 5)
          (by rw [(ev 5).1, (ev 5).2.2]; exact h02.symm)
    have hnsame : ∀ (x y : Fin 6),
        (![v (MultisetPerm.zeroFin hk two_pos), v d₁, v d₂,
           v (MultisetPerm.zeroFin hk two_pos), v d₁, v d₂] : Fin 6 → Fin k) x =
        (![v (MultisetPerm.zeroFin hk two_pos), v d₁, v d₂,
           v (MultisetPerm.zeroFin hk two_pos), v d₁, v d₂] : Fin 6 → Fin k) y →
        ¬ (starTranspositionGraph k 2).Adj (g x) (g y) :=
      fun x y h ↦ not_adj_of_same_zero hk (by rw [(ev x).1, (ev y).1]; exact h)
    have hn02 : ¬ (starTranspositionGraph k 2).Adj (g 0) (g 2) :=
      not_adj_of_two_diff hk hd₁z hd₂z hd₁₂
        (by rw [(ev 0).2.1, (ev 2).2.1]; exact h01.symm)
        (by rw [(ev 0).2.2, (ev 2).2.2]; exact h12.symm)
    have hn04 : ¬ (starTranspositionGraph k 2).Adj (g 0) (g 4) :=
      not_adj_of_two_diff hk hd₁z hd₂z hd₁₂
        (by rw [(ev 0).2.1, (ev 4).2.1]; exact h12)
        (by rw [(ev 0).2.2, (ev 4).2.2]; exact h02.symm)
    have hn13 : ¬ (starTranspositionGraph k 2).Adj (g 1) (g 3) :=
      not_adj_of_two_diff hk hd₁z hd₂z hd₁₂
        (by rw [(ev 1).2.1, (ev 3).2.1]; exact h02)
        (by rw [(ev 1).2.2, (ev 3).2.2]; exact h12.symm)
    have hn15 : ¬ (starTranspositionGraph k 2).Adj (g 1) (g 5) :=
      not_adj_of_two_diff hk hd₁z hd₂z hd₁₂
        (by rw [(ev 1).2.1, (ev 5).2.1]; exact h01)
        (by rw [(ev 1).2.2, (ev 5).2.2]; exact h02.symm)
    have hn24 : ¬ (starTranspositionGraph k 2).Adj (g 2) (g 4) :=
      not_adj_of_two_diff hk hd₁z hd₂z hd₁₂
        (by rw [(ev 2).2.1, (ev 4).2.1]; exact h02)
        (by rw [(ev 2).2.2, (ev 4).2.2]; exact h01.symm)
    have hn35 : ¬ (starTranspositionGraph k 2).Adj (g 3) (g 5) :=
      not_adj_of_two_diff hk hd₁z hd₂z hd₁₂
        (by rw [(ev 3).2.1, (ev 5).2.1]; exact h12.symm)
        (by rw [(ev 3).2.2, (ev 5).2.2]; exact h01.symm)
    change (starTranspositionGraph k 2).Adj (g r₁) (g r₂) ↔ (cycleGraph 6).Adj r₁ r₂
    refine ⟨fun hadj_g ↦ by_contra fun hnc ↦ ?_, fun hcyc ↦ ?_⟩
    · have hnon : ¬ (starTranspositionGraph k 2).Adj (g r₁) (g r₂) := by
        fin_cases r₁ <;> fin_cases r₂
        all_goals first
          | exact absurd (by decide : (cycleGraph 6).Adj _ _) hnc
          | exact hnsame _ _ rfl
          | exact hn02 | exact fun h ↦ hn02 h.symm
          | exact hn04 | exact fun h ↦ hn04 h.symm
          | exact hn13 | exact fun h ↦ hn13 h.symm
          | exact hn15 | exact fun h ↦ hn15 h.symm
          | exact hn24 | exact fun h ↦ hn24 h.symm
          | exact hn35 | exact fun h ↦ hn35 h.symm
      exact hnon hadj_g
    · rcases cycleGraph_six_adj_iff.mp hcyc with rfl | rfl
      · exact hadj r₁
      · exact (hadj r₂).symm

@[simp, grind =]
theorem typeTwoCycleEmb_apply {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {d₁ d₂ : Fin (k * 2)}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₂z : d₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₁₂ : d₁ ≠ d₂)
    (h01 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₁)
    (h02 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₂)
    (h12 : v d₁ ≠ v d₂) (r : Fin 6) :
    typeTwoCycleEmb hk v hd₁z hd₂z hd₁₂ h01 h02 h12 r = typeTwoCycleVertex hk v d₁ d₂ r := by
  rfl

/-- Alternating edge colors on a Type-2 `6`-cycle `typeTwoCycleEmb`: edges `(0,1), (2,3), (4,5)`
have `starEdgePos = d₁`, while `(1,2), (3,4), (5,0)` have `starEdgePos = d₂`. -/
theorem typeTwoCycleEmb_alternating_edgePos {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {d₁ d₂ : Fin (k * 2)}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₂z : d₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hd₁₂ : d₁ ≠ d₂)
    (h01 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₁)
    (h02 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₂)
    (h12 : v d₁ ≠ v d₂) :
    let C := typeTwoCycleEmb hk v hd₁z hd₂z hd₁₂ h01 h02 h12
    starEdgePos hk two_pos ⟨s(C 0, C 1), C.map_adj_iff.mpr (by decide)⟩ = d₁ ∧
    starEdgePos hk two_pos ⟨s(C 2, C 3), C.map_adj_iff.mpr (by decide)⟩ = d₁ ∧
    starEdgePos hk two_pos ⟨s(C 4, C 5), C.map_adj_iff.mpr (by decide)⟩ = d₁ ∧
    starEdgePos hk two_pos ⟨s(C 1, C 2), C.map_adj_iff.mpr (by decide)⟩ = d₂ ∧
    starEdgePos hk two_pos ⟨s(C 3, C 4), C.map_adj_iff.mpr (by decide)⟩ = d₂ ∧
    starEdgePos hk two_pos ⟨s(C 5, C 0), C.map_adj_iff.mpr (by decide)⟩ = d₂ := by
  dsimp only
  have hwrap := typeTwoCycleVertex_five_swap_eq_zero hk v hd₁z hd₂z hd₁₂
  refine ⟨starEdgePos_mk_swapZero hk two_pos _ d₁ _,
    starEdgePos_mk_swapZero hk two_pos _ d₁ _,
    starEdgePos_mk_swapZero hk two_pos _ d₁ _,
    starEdgePos_mk_swapZero hk two_pos _ d₂ _,
    starEdgePos_mk_swapZero hk two_pos _ d₂ _, ?_⟩
  let C := typeTwoCycleEmb hk v hd₁z hd₂z hd₁₂ h01 h02 h12
  have hadj50 : (starTranspositionGraph k 2).Adj (C 5) (C 0) := C.map_adj_iff.mpr (by decide)
  have h50eq : C 0 = (C 5).swapZero hk two_pos d₂ := hwrap.symm
  have hadj' : (starTranspositionGraph k 2).Adj (C 5) ((C 5).swapZero hk two_pos d₂) :=
    h50eq ▸ hadj50
  have hedge : (⟨s(C 5, C 0), hadj50⟩ : (starTranspositionGraph k 2).edgeSet) =
      ⟨s(C 5, (C 5).swapZero hk two_pos d₂), hadj'⟩ :=
    Subtype.ext (congrArg (fun w ↦ s(C 5, w)) h50eq)
  rw [hedge, starEdgePos_mk_swapZero]

/-- Along any walk in `starTranspositionGraph k ℓ`, the number of differing nonzero positions
`starDiffPosSet` is bounded above by the walk length. -/
theorem card_starDiffPosSet_le_walk_length {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {u v : MultisetPerm k ℓ} (p : (starTranspositionGraph k ℓ).Walk u v) :
    (starDiffPosSet hk hℓ u v).card ≤ p.length := by
  induction p with
  | @nil w =>
    have hempty : starDiffPosSet hk hℓ w w = ∅ := by ext j; simp
    simp [hempty]
  | @cons u w v hadj p' ih =>
    obtain ⟨i, _, _, rfl⟩ := (starTranspositionGraph_adj_iff hk hℓ).mp hadj
    have hsub : starDiffPosSet hk hℓ u v ⊆
        insert i (starDiffPosSet hk hℓ (u.swapZero hk hℓ i) v) := by
      intro j hj
      obtain ⟨hjz, hne⟩ := (mem_starDiffPosSet_iff hk hℓ u v j).mp hj
      by_cases hji : j = i
      · exact Finset.mem_insert.mpr (Or.inl hji)
      · refine Finset.mem_insert.mpr (Or.inr ((mem_starDiffPosSet_iff hk hℓ _ v j).mpr ⟨hjz, ?_⟩))
        rwa [MultisetPerm.swapZero_apply_of_ne hk hℓ u hjz hji]
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ih 1))

/-- Construct an explicit `2`-set permutation in `MultisetPerm 3 2` from six entries in `Fin 3`. -/
def wordThreeTwo (a b c d e f : Fin 3)
    (h : (Finset.univ.filter fun j : Fin (3 * 2) ↦ ![a, b, c, d, e, f] j = 0).card = 2 ∧
         (Finset.univ.filter fun j : Fin (3 * 2) ↦ ![a, b, c, d, e, f] j = 1).card = 2 ∧
         (Finset.univ.filter fun j : Fin (3 * 2) ↦ ![a, b, c, d, e, f] j = 2).card = 2) :
    MultisetPerm 3 2 where
  toFun := ![a, b, c, d, e, f]
  card_filter_eq i := by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]

/-- Base word `020112` for the concrete Type-1 `6`-cycle $C(2, 3, 4)$ in $ST_3^2$. -/
def example13BaseWord : MultisetPerm 3 2 :=
  wordThreeTwo 0 2 0 1 1 2 ⟨by decide, by decide, by decide⟩

/-- Concrete Type-1 `6`-cycle $C(2, 3, 4)$ in `starTranspositionGraph 3 2`. -/
def example13CycleEmb : cycleGraph 6 ↪g starTranspositionGraph 3 2 :=
  typeOneCycleEmb (k := 3) (by decide) example13BaseWord
    (c₁ := ⟨2, by decide⟩) (c₂ := ⟨3, by decide⟩) (c₃ := ⟨4, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Every vertex of `example13CycleEmb` (`C(2, 3, 4)` in $ST_3^2$) sends its color-`5` edge into
$\Sigma_1^3$ and its color-`1` edge into $\Sigma_5^3$. -/
theorem example13CycleEmb_external_sigmaSet (r : Fin 6) :
    let u := example13CycleEmb r
    (u.swapZero (by decide) two_pos ⟨5, by decide⟩ ∈
        MultisetPerm.sigmaSet 3 (by decide) ⟨1, by decide⟩) ∧
      (u.swapZero (by decide) two_pos ⟨1, by decide⟩ ∈
        MultisetPerm.sigmaSet 3 (by decide) ⟨5, by decide⟩) :=
  ⟨(typeOneCycleEmb_external_mem_sigmaSet (by decide) example13BaseWord
    (c₁ := ⟨2, by decide⟩) (c₂ := ⟨3, by decide⟩) (c₃ := ⟨4, by decide⟩)
    (d := ⟨5, by decide⟩) (d' := ⟨1, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r).2,
   (typeOneCycleEmb_external_mem_sigmaSet (by decide) example13BaseWord
    (c₁ := ⟨2, by decide⟩) (c₂ := ⟨3, by decide⟩) (c₃ := ⟨4, by decide⟩)
    (d := ⟨1, by decide⟩) (d' := ⟨5, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r).2⟩

/-- Consecutive external color-`5` neighbors `w₀ = 220110` and `w₁ = 220101` of `example13CycleEmb`
in $\Sigma_1^3$ lie at exact graph distance `3` in `starTranspositionGraph 3 2`. -/
theorem edist_example13_adj_eq_three :
    let w₀ := (example13CycleEmb 0).swapZero (by decide) two_pos ⟨5, by decide⟩
    let w₁ := (example13CycleEmb 1).swapZero (by decide) two_pos ⟨5, by decide⟩
    (starTranspositionGraph 3 2).edist w₀ w₁ = 3 := by
  dsimp only
  let w₀ := (example13CycleEmb 0).swapZero (by decide) two_pos ⟨5, by decide⟩
  let w₁ := (example13CycleEmb 1).swapZero (by decide) two_pos ⟨5, by decide⟩
  apply le_antisymm
  · let m₁ := w₀.swapZero (by decide) two_pos ⟨4, by decide⟩
    let m₂ := m₁.swapZero (by decide) two_pos ⟨5, by decide⟩
    have h1 : (starTranspositionGraph 3 2).Adj w₀ m₁ := by decide
    have h2 : (starTranspositionGraph 3 2).Adj m₁ m₂ := by decide
    have h3 : (starTranspositionGraph 3 2).Adj m₂ w₁ := by decide
    exact edist_le (.cons h1 (.cons h2 (.cons h3 .nil)))
  · exact three_le_edist_of_mem_sigmaSet (by decide) (by decide)
      (example13CycleEmb_external_sigmaSet 0).1 (example13CycleEmb_external_sigmaSet 1).1
      (by decide)

private lemma walk_length_ge_five_of_first_diff_four
    {x y : MultisetPerm 3 2} (hne : x ≠ y)
    (hstep : ∀ j : Fin (3 * 2),
      x (MultisetPerm.zeroFin (by decide) two_pos) ≠ x j →
      (starDiffPosSet (by decide) two_pos (x.swapZero (by decide) two_pos j) y).card = 4)
    (p : (starTranspositionGraph 3 2).Walk x y) :
    5 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj p' =>
    obtain ⟨j, _, hnej, rfl⟩ := (starTranspositionGraph_adj_iff (by decide) two_pos).mp hadj
    have hle := card_starDiffPosSet_le_walk_length (by decide) two_pos p'
    rw [hstep j hnej] at hle
    simp only [Walk.length_cons]
    omega

/-- Antipodal external color-`5` neighbors `w₀ = 220110` and `w₃ = 221001` of `example13CycleEmb`
in $\Sigma_1^3$ lie at exact graph distance `5` (`≠ 3`) in `starTranspositionGraph 3 2`. -/
theorem edist_example13_antipodal_eq_five :
    let w₀ := (example13CycleEmb 0).swapZero (by decide) two_pos ⟨5, by decide⟩
    let w₃ := (example13CycleEmb 3).swapZero (by decide) two_pos ⟨5, by decide⟩
    (starTranspositionGraph 3 2).edist w₀ w₃ = 5 := by
  dsimp only
  let w₀ := (example13CycleEmb 0).swapZero (by decide) two_pos ⟨5, by decide⟩
  let w₃ := (example13CycleEmb 3).swapZero (by decide) two_pos ⟨5, by decide⟩
  let m₁ := w₀.swapZero (by decide) two_pos ⟨2, by decide⟩
  let m₂ := m₁.swapZero (by decide) two_pos ⟨3, by decide⟩
  let m₃ := m₂.swapZero (by decide) two_pos ⟨5, by decide⟩
  let m₄ := m₃.swapZero (by decide) two_pos ⟨4, by decide⟩
  have h1 : (starTranspositionGraph 3 2).Adj w₀ m₁ := by decide
  have h2 : (starTranspositionGraph 3 2).Adj m₁ m₂ := by decide
  have h3 : (starTranspositionGraph 3 2).Adj m₂ m₃ := by decide
  have h4 : (starTranspositionGraph 3 2).Adj m₃ m₄ := by decide
  have h5 : (starTranspositionGraph 3 2).Adj m₄ w₃ := by decide
  let p₅ : (starTranspositionGraph 3 2).Walk w₀ w₃ :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
  apply le_antisymm (edist_le p₅)
  obtain ⟨p, hp⟩ := p₅.reachable.exists_walk_length_eq_edist
  rw [← hp]
  exact_mod_cast walk_length_ge_five_of_first_diff_four (x := w₀) (y := w₃) (by decide)
    (fun j hnej ↦ by rw [starDiffPosSet_def]; revert j hnej; decide) p

/-- Subgraph $T_{d_1}(D)$ of `starTranspositionGraph k 2` formed by the union of all Type-2
`6`-cycles $C(d_1, d')$ with `d' ∈ D`. -/
@[expose] def toroidalCutoutGraph {k : ℕ} (hk : 0 < k) (d₁ : Fin (k * 2))
    (D : Finset (Fin (k * 2))) : (starTranspositionGraph k 2).Subgraph where
  verts := {u | ∃ (v : MultisetPerm k 2) (d' : Fin (k * 2))
      (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
      (hd'z : d' ≠ MultisetPerm.zeroFin hk two_pos)
      (hd₁' : d₁ ≠ d')
      (h01 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₁)
      (h02 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d')
      (h12 : v d₁ ≠ v d'),
      d' ∈ D ∧ ∃ r : Fin 6, u = typeTwoCycleEmb hk v hd₁z hd'z hd₁' h01 h02 h12 r}
  Adj u w := ∃ (v : MultisetPerm k 2) (d' : Fin (k * 2))
      (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
      (hd'z : d' ≠ MultisetPerm.zeroFin hk two_pos)
      (hd₁' : d₁ ≠ d')
      (h01 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d₁)
      (h02 : v (MultisetPerm.zeroFin hk two_pos) ≠ v d')
      (h12 : v d₁ ≠ v d'),
      d' ∈ D ∧ ∃ r₁ r₂ : Fin 6,
        (cycleGraph 6).Adj r₁ r₂ ∧
          u = typeTwoCycleEmb hk v hd₁z hd'z hd₁' h01 h02 h12 r₁ ∧
          w = typeTwoCycleEmb hk v hd₁z hd'z hd₁' h01 h02 h12 r₂
  adj_sub := by
    rintro u w ⟨v, d', hd₁z, hd'z, hd₁', h01, h02, h12, _, r₁, r₂, hradj, rfl, rfl⟩
    exact (typeTwoCycleEmb hk v hd₁z hd'z hd₁' h01 h02 h12).map_adj_iff.mpr hradj
  edge_vert := by
    rintro u w ⟨v, d', hd₁z, hd'z, hd₁', h01, h02, h12, hd'D, r₁, _, _, rfl, _⟩
    exact ⟨v, d', hd₁z, hd'z, hd₁', h01, h02, h12, hd'D, ⟨r₁, rfl⟩⟩
  symm := ⟨fun _ _ ⟨v, d', hd₁z, hd'z, hd₁', h01, h02, h12, hd'D, r₁, r₂, hradj, hu, hw⟩ ↦
    ⟨v, d', hd₁z, hd'z, hd₁', h01, h02, h12, hd'D, r₂, r₁, hradj.symm, hw, hu⟩⟩

/-- No vertex of `toroidalCutoutGraph hk d₁ D` belongs to `sigmaSet k hk (d₁.cast _)`. -/
theorem toroidalCutoutGraph_disjoint_sigmaSet {k : ℕ} (hk : 0 < k) (d₁ : Fin (k * 2))
    (D : Finset (Fin (k * 2))) {u : MultisetPerm k 2}
    (hu : u ∈ (toroidalCutoutGraph hk d₁ D).verts) :
    u ∉ MultisetPerm.sigmaSet k hk (d₁.cast (Nat.mul_comm k 2)) := by
  obtain ⟨v, d', hd₁z, hd'z, hd₁', h01, h02, h12, _, r, rfl⟩ := hu
  obtain ⟨⟨hrz, hrd1, _⟩, _⟩ := typeTwoCycleVertex_eval hk v hd₁z hd'z hd₁' r
  rw [MultisetPerm.mem_sigmaSet_iff, typeTwoCycleEmb_apply]
  change typeTwoCycleVertex hk v d₁ d' r (MultisetPerm.zeroFin hk two_pos) ≠
    typeTwoCycleVertex hk v d₁ d' r d₁
  rw [hrz, hrd1]
  fin_cases r <;> dsimp <;>
    first | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm

/-- Every Type-1 `6`-cycle $C(c_1, c_2, c_3)$ (`{c₁, c₂, c₃} ⊆ D`) whose initial vertex satisfies
`v d = v d₁` (`d ∈ D \ {c₁, c₂, c₃}` carrying a third symbol distinct from `v 0` and `v c₂`) lies
entirely inside `toroidalCutoutGraph hk d₁ D`, connects by six color-`d₁` edges in
`toroidalCutoutGraph hk d₁ D` to vertices at distance `1`, and sends six edges of leftover color `d`
into `sigmaSet k hk (d₁.cast _)`. -/
theorem toroidalCutoutGraph_contains_typeOneCycle {k : ℕ} (hk : 0 < k) (v : MultisetPerm k 2)
    {d₁ c₁ c₂ c₃ d : Fin (k * 2)} {D : Finset (Fin (k * 2))}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hdz : d ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hd₁c₁ : d₁ ≠ c₁) (hd₁c₂ : d₁ ≠ c₂) (hd₁c₃ : d₁ ≠ c₃) (hd₁d : d₁ ≠ d)
    (hdc₁ : d ≠ c₁) (hdc₂ : d ≠ c₂) (hdc₃ : d ≠ c₃)
    (hc₁D : c₁ ∈ D) (hc₂D : c₂ ∈ D) (hc₃D : c₃ ∈ D)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin hk two_pos) ≠ v c₂)
    (hvdd₁ : v d = v d₁)
    (hd₁a : v d₁ ≠ v (MultisetPerm.zeroFin hk two_pos))
    (hd₁b : v d₁ ≠ v c₂) :
    let C := typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
    (∀ r₁ r₂ : Fin 6, (cycleGraph 6).Adj r₁ r₂ →
      (toroidalCutoutGraph hk d₁ D).Adj (C r₁) (C r₂)) ∧
    (∀ r : Fin 6,
      (toroidalCutoutGraph hk d₁ D).Adj (C r) ((C r).swapZero hk two_pos d₁)) ∧
    (∀ r : Fin 6,
      (starTranspositionGraph k 2).Adj (C r) ((C r).swapZero hk two_pos d) ∧
        (C r).swapZero hk two_pos d ∈
          MultisetPerm.sigmaSet k hk (d₁.cast (Nat.mul_comm k 2))) := by
  dsimp only
  let f := typeOneCycleVertex hk v c₁ c₂ c₃
  have ev := fun r ↦
    (typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r).1
  have hd₁_at : ∀ r : Fin 6, f r d₁ = v d₁ := fun r ↦
    (typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r).2
      hd₁z hd₁c₁ hd₁c₂ hd₁c₃
  have hmem_swap : ∀ (u : MultisetPerm k 2) (c' : Fin (k * 2))
      (hc'z : c' ≠ MultisetPerm.zeroFin hk two_pos) (hd₁c' : d₁ ≠ c') (hc'D : c' ∈ D)
      (huz1 : u (MultisetPerm.zeroFin hk two_pos) ≠ u d₁)
      (huz2 : u (MultisetPerm.zeroFin hk two_pos) ≠ u c')
      (hu12 : u d₁ ≠ u c'),
      (toroidalCutoutGraph hk d₁ D).Adj u (u.swapZero hk two_pos c') ∧
        (toroidalCutoutGraph hk d₁ D).Adj u (u.swapZero hk two_pos d₁) := by
    intro u c' hc'z hd₁c' hc'D huz1 huz2 hu12
    let w := u.swapZero hk two_pos d₁
    have hwz : w (MultisetPerm.zeroFin hk two_pos) ≠ w d₁ := by
      rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self]
      exact huz1.symm
    have hwc' : w (MultisetPerm.zeroFin hk two_pos) ≠ w c' := by
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos u hc'z hd₁c'.symm]
      exact hu12
    have hwd1c' : w d₁ ≠ w c' := by
      rw [MultisetPerm.swapZero_apply_self,
        MultisetPerm.swapZero_apply_of_ne hk two_pos u hc'z hd₁c'.symm]
      exact huz2
    have hw0 : typeTwoCycleEmb hk w hd₁z hc'z hd₁c' hwz hwc' hwd1c' 0 = w := by
      rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_zero]
    have hw1 : typeTwoCycleEmb hk w hd₁z hc'z hd₁c' hwz hwc' hwd1c' 1 = u := by
      rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_one]
      exact MultisetPerm.swapZero_swapZero hk two_pos u d₁
    have hw2 : typeTwoCycleEmb hk w hd₁z hc'z hd₁c' hwz hwc' hwd1c' 2 =
        u.swapZero hk two_pos c' := by
      rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_two, typeTwoCycleVertex_one]
      change (w.swapZero hk two_pos d₁).swapZero hk two_pos c' = u.swapZero hk two_pos c'
      rw [MultisetPerm.swapZero_swapZero]
    exact ⟨⟨w, c', hd₁z, hc'z, hd₁c', hwz, hwc', hwd1c', hc'D, 1, 2, by decide, hw1.symm,
        hw2.symm⟩,
      ⟨w, c', hd₁z, hc'z, hd₁c', hwz, hwc', hwd1c', hc'D, 1, 0, by decide, hw1.symm, hw0.symm⟩⟩
  have hwrap := typeOneCycleVertex_five_swap_eq_zero hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq
  have hp0 := hmem_swap (f 0) c₃ hc₃z hd₁c₃ hc₃D (by rw [(ev 0).1, hd₁_at 0]; exact hd₁a.symm)
    (by rw [(ev 0).1, (ev 0).2.2.2]; exact hab) (by rw [hd₁_at 0, (ev 0).2.2.2]; exact hd₁b)
  have hp1 := hmem_swap (f 1) c₁ hc₁z hd₁c₁ hc₁D (by rw [(ev 1).1, hd₁_at 1]; exact hd₁b.symm)
    (by rw [(ev 1).1, (ev 1).2.1]; exact hab.symm) (by rw [hd₁_at 1, (ev 1).2.1]; exact hd₁a)
  have hp2 := hmem_swap (f 2) c₂ hc₂z hd₁c₂ hc₂D (by rw [(ev 2).1, hd₁_at 2]; exact hd₁a.symm)
    (by rw [(ev 2).1, (ev 2).2.2.1]; exact hab) (by rw [hd₁_at 2, (ev 2).2.2.1]; exact hd₁b)
  have hp3 := hmem_swap (f 3) c₃ hc₃z hd₁c₃ hc₃D (by rw [(ev 3).1, hd₁_at 3]; exact hd₁b.symm)
    (by rw [(ev 3).1, (ev 3).2.2.2]; exact hab.symm) (by rw [hd₁_at 3, (ev 3).2.2.2]; exact hd₁a)
  have hp4 := hmem_swap (f 4) c₁ hc₁z hd₁c₁ hc₁D (by rw [(ev 4).1, hd₁_at 4]; exact hd₁a.symm)
    (by rw [(ev 4).1, (ev 4).2.1]; exact hab) (by rw [hd₁_at 4, (ev 4).2.1]; exact hd₁b)
  have hp5 := hmem_swap (f 5) c₂ hc₂z hd₁c₂ hc₂D (by rw [(ev 5).1, hd₁_at 5]; exact hd₁b.symm)
    (by rw [(ev 5).1, (ev 5).2.2.1]; exact hab.symm) (by rw [hd₁_at 5, (ev 5).2.2.1]; exact hd₁a)
  have he50 : (toroidalCutoutGraph hk d₁ D).Adj (f 5) (f 0) := by
    have h := hp5.1; rwa [hwrap] at h
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ hradj
    rw [typeOneCycleEmb_apply, typeOneCycleEmb_apply]
    fin_cases r₁ <;> fin_cases r₂ <;> first
      | exact absurd hradj (by decide)
      | exact hp0.1 | exact hp0.1.symm
      | exact hp1.1 | exact hp1.1.symm
      | exact hp2.1 | exact hp2.1.symm
      | exact hp3.1 | exact hp3.1.symm
      | exact hp4.1 | exact hp4.1.symm
      | exact he50 | exact he50.symm
  · intro r
    rw [typeOneCycleEmb_apply]
    fin_cases r
    · exact hp0.2
    · exact hp1.2
    · exact hp2.2
    · exact hp3.2
    · exact hp4.2
    · exact hp5.2
  · intro r
    exact typeOneCycleEmb_external_mem_sigmaSet hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
      hdz hdc₁ hdc₂ hdc₃ hd₁z hd₁c₁ hd₁c₂ hd₁c₃ hd₁d.symm hvdd₁
      (hvdd₁ ▸ hd₁a) (hvdd₁ ▸ hd₁b) r

/-- Stepping across the color-`d₁` edge from `v` on a Type-1 cycle $C(c_1, c_2, c_3)$ reaches a
vertex-disjoint Type-1 cycle $C'(d, c_2, c_3)$ inside `toroidalCutoutGraph hk d₁ D` at minimum
graph distance `1` realized by that color-`d₁` edge (Corollary 14, `\label{cutout}`). -/
theorem toroidalCutoutGraph_disjoint_adjacent_typeOneCycles {k : ℕ} (hk : 0 < k)
    (v : MultisetPerm k 2) {d₁ c₁ c₂ c₃ d : Fin (k * 2)} {D : Finset (Fin (k * 2))}
    (hd₁z : d₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁z : c₁ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₂z : c₂ ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₃z : c₃ ≠ MultisetPerm.zeroFin hk two_pos)
    (hdz : d ≠ MultisetPerm.zeroFin hk two_pos)
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (hd₁c₁ : d₁ ≠ c₁) (hd₁c₂ : d₁ ≠ c₂) (hd₁c₃ : d₁ ≠ c₃) (hd₁d : d₁ ≠ d)
    (hdc₁ : d ≠ c₁) (hdc₂ : d ≠ c₂) (hdc₃ : d ≠ c₃)
    (hc₁D : c₁ ∈ D) (hc₂D : c₂ ∈ D) (hc₃D : c₃ ∈ D) (hdD : d ∈ D)
    (hzc₁ : v (MultisetPerm.zeroFin hk two_pos) = v c₁)
    (hc₂₃eq : v c₂ = v c₃)
    (hab : v (MultisetPerm.zeroFin hk two_pos) ≠ v c₂)
    (hvdd₁ : v d = v d₁)
    (hd₁a : v d₁ ≠ v (MultisetPerm.zeroFin hk two_pos))
    (hd₁b : v d₁ ≠ v c₂) :
    let v' := v.swapZero hk two_pos d₁
    have hzd : v' (MultisetPerm.zeroFin hk two_pos) = v' d := by
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hdz hd₁d.symm, hvdd₁]
    have hc₂₃eq' : v' c₂ = v' c₃ := by
      rw [MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₃z hd₁c₃.symm, hc₂₃eq]
    have hab' : v' (MultisetPerm.zeroFin hk two_pos) ≠ v' c₂ := by
      rw [MultisetPerm.swapZero_apply_zeroFin,
        MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm]
      exact hd₁b
    let C := typeOneCycleEmb hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq hab
    let C' := typeOneCycleEmb hk v' hdz hc₂z hc₃z hdc₂ hdc₃ hc₂₃ hzd hc₂₃eq' hab'
    Disjoint (Set.range C) (Set.range C') ∧
      (∀ r₁ r₂ : Fin 6, (cycleGraph 6).Adj r₁ r₂ →
        (toroidalCutoutGraph hk d₁ D).Adj (C' r₁) (C' r₂)) ∧
      (toroidalCutoutGraph hk d₁ D).Adj (C 0) (C' 0) ∧
      (starTranspositionGraph k 2).edist (C 0) (C' 0) = 1 := by
  dsimp only
  let v' := v.swapZero hk two_pos d₁
  have hzd : v' (MultisetPerm.zeroFin hk two_pos) = v' d := by
    rw [MultisetPerm.swapZero_apply_zeroFin,
      MultisetPerm.swapZero_apply_of_ne hk two_pos v hdz hd₁d.symm, hvdd₁]
  have hc₂₃eq' : v' c₂ = v' c₃ := by
    rw [MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm,
      MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₃z hd₁c₃.symm, hc₂₃eq]
  have hab' : v' (MultisetPerm.zeroFin hk two_pos) ≠ v' c₂ := by
    rw [MultisetPerm.swapZero_apply_zeroFin,
      MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm]
    exact hd₁b
  have hv'c₁d₁ : v' c₁ = v' d₁ := by
    rw [MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₁z hd₁c₁.symm,
      MultisetPerm.swapZero_apply_self, hzc₁]
  have hv'd₁z : v' d₁ ≠ v' (MultisetPerm.zeroFin hk two_pos) := by
    rw [MultisetPerm.swapZero_apply_self, MultisetPerm.swapZero_apply_zeroFin]
    exact hd₁a.symm
  have hv'd₁c₂ : v' d₁ ≠ v' c₂ := by
    rw [MultisetPerm.swapZero_apply_self,
      MultisetPerm.swapZero_apply_of_ne hk two_pos v hc₂z hd₁c₂.symm]
    exact hab
  refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · rintro w ⟨r₁, rfl⟩ ⟨r₂, hC'⟩
    have hw1 : typeOneCycleVertex hk v c₁ c₂ c₃ r₁ d₁ = v d₁ :=
      (typeOneCycleVertex_eval hk v hc₁z hc₂z hc₃z hc₁₂ hc₁₃ hc₂₃ hzc₁ hc₂₃eq r₁).2
        hd₁z hd₁c₁ hd₁c₂ hd₁c₃
    have hw2 : typeOneCycleVertex hk v' d c₂ c₃ r₂ d₁ = v' d₁ :=
      (typeOneCycleVertex_eval hk v' hdz hc₂z hc₃z hdc₂ hdc₃ hc₂₃ hzd hc₂₃eq' r₂).2
        hd₁z hd₁d hd₁c₂ hd₁c₃
    have heq : typeOneCycleVertex hk v' d c₂ c₃ r₂ d₁ =
        typeOneCycleVertex hk v c₁ c₂ c₃ r₁ d₁ := congrArg (· d₁) hC'
    rw [hw1, hw2, MultisetPerm.swapZero_apply_self] at heq
    exact hd₁a heq.symm
  · exact (toroidalCutoutGraph_contains_typeOneCycle hk v' hd₁z hdz hc₂z hc₃z hc₁z hdc₂ hdc₃ hc₂₃
      hd₁d hd₁c₂ hd₁c₃ hd₁c₁ hdc₁.symm hc₁₂ hc₁₃ hdD hc₂D hc₃D hzd hc₂₃eq' hab' hv'c₁d₁
      hv'd₁z hv'd₁c₂).1
  · exact (toroidalCutoutGraph_contains_typeOneCycle hk v hd₁z hc₁z hc₂z hc₃z hdz hc₁₂ hc₁₃ hc₂₃
      hd₁c₁ hd₁c₂ hd₁c₃ hd₁d hdc₁ hdc₂ hdc₃ hc₁D hc₂D hc₃D hzc₁ hc₂₃eq hab hvdd₁ hd₁a hd₁b).2.1 0
  · exact edist_eq_one_iff_adj.mpr (starTranspositionGraph_adj_swapZero hk two_pos v hd₁a.symm)

/-- Theorem 12 (`\label{teofig2}`, line 270): each Type-2 `6`-cycle `C' = C(d, c_e)` sharing a
color-`c_e` edge `(C₁ 0, C₁ 1)` with a Type-1 `6`-cycle `C₁ = C(c_a, c_b, c_e)` sends its
color-`d` external neighbors `(C₁ 0).swapZero d = C' 1` and `(C₁ 1).swapZero d = C' 4` into
$\Sigma_{d'}^k$ (`u d = u d'`), while its remaining three color-`c_e` edges `(5, 0), (1, 2),
(3, 4)` lie in three pairwise vertex-disjoint Type-1 `6`-cycles `C₁`, `C₂`, and `C₃`. -/
theorem typeTwoCycleEmb_separates_three_typeOneCycles {k : ℕ} (hk : 0 < k)
    (u : MultisetPerm k 2) {c_a c_b c_e d d' : Fin (k * 2)}
    (hcaz : c_a ≠ MultisetPerm.zeroFin hk two_pos)
    (hcbz : c_b ≠ MultisetPerm.zeroFin hk two_pos)
    (hcez : c_e ≠ MultisetPerm.zeroFin hk two_pos)
    (hdz : d ≠ MultisetPerm.zeroFin hk two_pos)
    (hd'z : d' ≠ MultisetPerm.zeroFin hk two_pos)
    (hcab : c_a ≠ c_b) (hcae : c_a ≠ c_e) (hcad : c_a ≠ d) (hcad' : c_a ≠ d')
    (hcbe : c_b ≠ c_e) (hcbd : c_b ≠ d) (hcbd' : c_b ≠ d')
    (hced : c_e ≠ d) (hced' : c_e ≠ d') (hdd' : d ≠ d')
    (hzca : u (MultisetPerm.zeroFin hk two_pos) = u c_a)
    (hcbeq : u c_b = u c_e) (hdd'eq : u d = u d')
    (hab : u (MultisetPerm.zeroFin hk two_pos) ≠ u c_e)
    (had : u (MultisetPerm.zeroFin hk two_pos) ≠ u d)
    (hbd : u c_e ≠ u d) :
    let hab_cb : u (MultisetPerm.zeroFin hk two_pos) ≠ u c_b := by rwa [hcbeq]
    let C₁ := typeOneCycleEmb hk u hcaz hcbz hcez hcab hcae hcbe hzca hcbeq hab_cb
    let C' := typeTwoCycleEmb hk u hdz hcez hced.symm had hab hbd.symm
    let d'₀ : Fin (2 * k) := d'.cast (Nat.mul_comm k 2)
    (C' 0 = C₁ 0 ∧ C' 5 = C₁ 1 ∧
      C' 1 = (C₁ 0).swapZero hk two_pos d ∧ C' 1 ∈ MultisetPerm.sigmaSet k hk d'₀ ∧
      C' 4 = (C₁ 1).swapZero hk two_pos d ∧ C' 4 ∈ MultisetPerm.sigmaSet k hk d'₀) ∧
    ∃ (C₂ C₃ : cycleGraph 6 ↪g starTranspositionGraph k 2),
      Disjoint (Set.range C₁) (Set.range C₂) ∧
      Disjoint (Set.range C₁) (Set.range C₃) ∧
      Disjoint (Set.range C₂) (Set.range C₃) ∧
      (C' 2 = C₂ 0 ∧ C' 1 = C₂ 1) ∧
      (C' 3 = C₃ 0 ∧ C' 4 = C₃ 1) := by
  dsimp only
  let hab_cb : u (MultisetPerm.zeroFin hk two_pos) ≠ u c_b := by rwa [hcbeq]
  let C₁ := typeOneCycleEmb hk u hcaz hcbz hcez hcab hcae hcbe hzca hcbeq hab_cb
  let C' := typeTwoCycleEmb hk u hdz hcez hced.symm had hab hbd.symm
  let d'₀ : Fin (2 * k) := d'.cast (Nat.mul_comm k 2)
  have hc0 : C' 0 = C₁ 0 := by rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_zero,
    typeOneCycleEmb_apply, typeOneCycleVertex_zero]
  have hwrap : (C' 5).swapZero hk two_pos c_e = u :=
    typeTwoCycleVertex_five_swap_eq_zero hk u hdz hcez hced.symm
  have hc5 : C' 5 = C₁ 1 := by
    rw [typeOneCycleEmb_apply, typeOneCycleVertex_one, ← hwrap, MultisetPerm.swapZero_swapZero]
  have hc1 : C' 1 = (C₁ 0).swapZero hk two_pos d := by
    rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_one, typeOneCycleEmb_apply,
      typeOneCycleVertex_zero]
  have hc4 : C' 4 = (C₁ 1).swapZero hk two_pos d := by
    have h45 : C' 5 = (C' 4).swapZero hk two_pos d := by
      rw [typeTwoCycleEmb_apply, typeTwoCycleVertex_five, typeTwoCycleEmb_apply]
    rw [← hc5, h45, MultisetPerm.swapZero_swapZero]
  have h1mem : C' 1 ∈ MultisetPerm.sigmaSet k hk d'₀ := by
    rw [MultisetPerm.mem_sigmaSet_iff, typeTwoCycleEmb_apply, typeTwoCycleVertex_one]
    change (u.swapZero hk two_pos d) (MultisetPerm.zeroFin hk two_pos) =
      (u.swapZero hk two_pos d) d'
    rw [MultisetPerm.swapZero_apply_zeroFin,
      MultisetPerm.swapZero_apply_of_ne hk two_pos u hd'z hdd'.symm, hdd'eq]
  have h4eval := typeTwoCycleVertex_eval hk u hdz hcez hced.symm 4
  have h4mem : C' 4 ∈ MultisetPerm.sigmaSet k hk d'₀ := by
    rw [MultisetPerm.mem_sigmaSet_iff, typeTwoCycleEmb_apply]
    change (typeTwoCycleVertex hk u d c_e 4) (MultisetPerm.zeroFin hk two_pos) =
      (typeTwoCycleVertex hk u d c_e 4) d'
    rw [h4eval.1.1, h4eval.2 hd'z hdd'.symm hced'.symm]; exact hdd'eq
  let u₂ := C' 2
  have h2eval := typeTwoCycleVertex_eval hk u hdz hcez hced.symm 2
  have hu₂_def : u₂ = typeTwoCycleVertex hk u d c_e 2 := by rfl
  have hzcb₂ : u₂ (MultisetPerm.zeroFin hk two_pos) = u₂ c_b := by
    rw [hu₂_def, h2eval.1.1, h2eval.2 hcbz hcbd hcbe]; exact hcbeq.symm
  have hd'e₂ : u₂ d' = u₂ c_e := by
    rw [hu₂_def, h2eval.1.2.2, h2eval.2 hd'z hdd'.symm hced'.symm]; exact hdd'eq.symm
  have hab₂ : u₂ (MultisetPerm.zeroFin hk two_pos) ≠ u₂ d' := by
    rw [hu₂_def, h2eval.1.1, h2eval.2 hd'z hdd'.symm hced'.symm, ← hdd'eq]; exact hbd
  let C₂ := typeOneCycleEmb hk u₂ hcbz hd'z hcez hcbd' hcbe hced'.symm hzcb₂ hd'e₂ hab₂
  let u₃ := C' 3
  have h3eval := typeTwoCycleVertex_eval hk u hdz hcez hced.symm 3
  have hu₃_def : u₃ = typeTwoCycleVertex hk u d c_e 3 := by rfl
  have hzca₃ : u₃ (MultisetPerm.zeroFin hk two_pos) = u₃ c_a := by
    rw [hu₃_def, h3eval.1.1, h3eval.2 hcaz hcad hcae]; exact hzca
  have hd'e₃ : u₃ d' = u₃ c_e := by
    rw [hu₃_def, h3eval.1.2.2, h3eval.2 hd'z hdd'.symm hced'.symm]; exact hdd'eq.symm
  have hab₃ : u₃ (MultisetPerm.zeroFin hk two_pos) ≠ u₃ d' := by
    rw [hu₃_def, h3eval.1.1, h3eval.2 hd'z hdd'.symm hced'.symm, ← hdd'eq]; exact had
  let C₃ := typeOneCycleEmb hk u₃ hcaz hd'z hcez hcad' hcae hced'.symm hzca₃ hd'e₃ hab₃
  have hd_C₁ : ∀ r : Fin 6, C₁ r d = u d := fun r ↦ by
    rw [typeOneCycleEmb_apply]
    exact (typeOneCycleVertex_eval hk u hcaz hcbz hcez hcab hcae hcbe hzca hcbeq r).2
      hdz hcad.symm hcbd.symm hced.symm
  have hd_C₂ : ∀ r : Fin 6, C₂ r d = u (MultisetPerm.zeroFin hk two_pos) := fun r ↦ by
    rw [typeOneCycleEmb_apply,
      (typeOneCycleVertex_eval hk u₂ hcbz hd'z hcez hcbd' hcbe hced'.symm hzcb₂ hd'e₂ r).2
        hdz hcbd.symm hdd' hced.symm, hu₂_def]
    exact h2eval.1.2.1
  have hd_C₃ : ∀ r : Fin 6, C₃ r d = u c_e := fun r ↦ by
    rw [typeOneCycleEmb_apply,
      (typeOneCycleVertex_eval hk u₃ hcaz hd'z hcez hcad' hcae hced'.symm hzca₃ hd'e₃ r).2
        hdz hcad.symm hdd' hced.symm, hu₃_def]
    exact h3eval.1.2.1
  refine ⟨⟨hc0, hc5, hc1, h1mem, hc4, h4mem⟩, C₂, C₃,
    Set.disjoint_left.mpr fun _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦
      had (by rw [← hd_C₂ r₂, hr₂, ← hr₁, hd_C₁ r₁]),
    Set.disjoint_left.mpr fun _ ⟨r₁, hr₁⟩ ⟨r₃, hr₃⟩ ↦
      hbd (by rw [← hd_C₃ r₃, hr₃, ← hr₁, hd_C₁ r₁]),
    Set.disjoint_left.mpr fun _ ⟨r₂, hr₂⟩ ⟨r₃, hr₃⟩ ↦
      hab (by rw [← hd_C₂ r₂, hr₂, ← hr₃, hd_C₃ r₃]),
    ⟨(typeOneCycleEmb_apply hk u₂ hcbz hd'z hcez hcbd' hcbe hced'.symm hzcb₂ hd'e₂ hab₂ 0).symm
      |>.trans (typeOneCycleVertex_zero hk u₂ c_b d' c_e).symm, ?_⟩,
    ⟨(typeOneCycleEmb_apply hk u₃ hcaz hd'z hcez hcad' hcae hced'.symm hzca₃ hd'e₃ hab₃ 0).symm
      |>.trans (typeOneCycleVertex_zero hk u₃ c_a d' c_e).symm, ?_⟩⟩
  · rw [typeOneCycleEmb_apply, typeOneCycleVertex_one, hu₂_def, typeTwoCycleVertex_two,
      MultisetPerm.swapZero_swapZero]; rfl
  · rw [typeOneCycleEmb_apply, typeOneCycleVertex_one, hu₃_def, typeTwoCycleEmb_apply,
      typeTwoCycleVertex_four]

end ColoredSixCycles

end Papers.arxiv_2602_09965
