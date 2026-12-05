module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.ConstructionCounts
public import Papers.arxiv_2608_01870.ClassImbalance

/-!
# Active-Block Profile Counts `A_{k, \ell}` and Admissible Cut `S_n`

This module formalizes the active-block profile counts and admissible cut size bound
(, , , lines 668–709) of
Section 4 of Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion*
(`arXiv:2608.01870`), under standard Lean axioms:

1. **Active-block profile counts**: `profileCountA n k l = n.choose k * n.choose l * 3 ^ k * 2 ^ l`
   (`A_{k, \ell}`), diagonal specialization `profileCountA_diag` (`A_{r, r} = \binom{n}{r}^2 6^r`),
   total sum `sum_profileCountA` (`\sum_{k, \ell} A_{k, \ell} = 12^n`), and exact layer fiber
   counts `card_lowerLayerFinset_profile` and `card_upperLayerFinset_profile`.
2. **Admissible cut `S_n` and cardinality**:
   `cutSetS n = {u ∈ V_n : |I(u)| < |J(u)|}`, `card_cutSetS_eq`, and `lemma_cut_size` proving
   `0 < |S_n| = 12^n - \sum_{r=0}^n A_{r, r} < 12^n = |V_n| / 2`.

## Main declarations

- `Papers.arxiv_2608_01870.profileCountA`,
  `Papers.arxiv_2608_01870.profileCountA_diag`,
  `Papers.arxiv_2608_01870.sum_profileCountA`.
- `Papers.arxiv_2608_01870.lowerLayerFinset`,
  `Papers.arxiv_2608_01870.upperLayerFinset`,
  `Papers.arxiv_2608_01870.card_lowerLayerFinset_profile`,
  `Papers.arxiv_2608_01870.card_upperLayerFinset_profile`.
- `Papers.arxiv_2608_01870.cutSetS`,
  `Papers.arxiv_2608_01870.card_cutSetS_eq`,
  `Papers.arxiv_2608_01870.lemma_cut_size`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 4 (, lines 668–677): `profileCountA` (`A_{k, \ell}`),
  `card_lowerLayerFinset_profile`, `card_upperLayerFinset_profile`.
- Section 4,  &  (lines 680–709): `cutSetS`,
  `card_cutSetS_eq`, `lemma_cut_size`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

/-! ### 1. Active-Block Profile Counts `A_{k, \ell}` -/

section ProfileCounts

/-- The active-block profile count `A_{k, \ell} = \binom{n}{k} \binom{n}{\ell} 3^k 2^\ell`. -/
def profileCountA (n k l : ℕ) : ℕ :=
  n.choose k * n.choose l * 3 ^ k * 2 ^ l

/-- Diagonal profile count `A_{r, r} = \binom{n}{r}^2 6^r`. -/
theorem profileCountA_diag (n r : ℕ) :
    profileCountA n r r = n.choose r ^ 2 * 6 ^ r := by
  dsimp [profileCountA]
  have h6 : (6 : ℕ) ^ r = 3 ^ r * 2 ^ r := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.mul_pow]
  rw [sq, h6]
  ring

/-- Sum of `A_{k, \ell}` over all `0 \le k, \ell \le n` equals `12^n`. -/
theorem sum_profileCountA (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), profileCountA n k l = 12 ^ n := by
  have hfactor :
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), profileCountA n k l) =
        (∑ k ∈ Finset.range (n + 1), n.choose k * 3 ^ k) *
          (∑ l ∈ Finset.range (n + 1), n.choose l * 2 ^ l) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [profileCountA]
    ring
  have h4 : ∑ k ∈ Finset.range (n + 1), n.choose k * 3 ^ k = 4 ^ n := by
    have h := add_pow 3 1 n
    simp only [one_pow, mul_one] at h
    norm_num at h
    calc ∑ k ∈ Finset.range (n + 1), n.choose k * 3 ^ k
        = ∑ k ∈ Finset.range (n + 1), 3 ^ k * n.choose k :=
          Finset.sum_congr rfl fun k _ ↦ Nat.mul_comm _ _
      _ = 4 ^ n := h.symm
  have h3 : ∑ l ∈ Finset.range (n + 1), n.choose l * 2 ^ l = 3 ^ n := by
    have h := add_pow 2 1 n
    simp only [one_pow, mul_one] at h
    norm_num at h
    calc ∑ l ∈ Finset.range (n + 1), n.choose l * 2 ^ l
        = ∑ l ∈ Finset.range (n + 1), 2 ^ l * n.choose l :=
          Finset.sum_congr rfl fun l _ ↦ Nat.mul_comm _ _
      _ = 3 ^ n := h.symm
  rw [hfactor, h4, h3, ← Nat.mul_pow]

/-- Lower-layer vertices `X_n \times \{0\}` as a `Finset` in `vertexSet (polytopeP n)`. -/
noncomputable def lowerLayerFinset (n : ℕ) : Finset (vertexSet (polytopeP n)) :=
  (finsetLowerPointsX n).attach.map
    ⟨fun x ↦ ⟨Fin.snoc x.1 0,
        snoc_zero_mem_vertexSet_polytopeP_iff.mpr
          ((Set.ext_iff.mp (coe_finsetLowerPointsX n) x.1).mp x.2)⟩,
      fun _ _ h ↦ Subtype.ext (snoc_zero_inj (congrArg Subtype.val h))⟩

/-- Upper-layer vertices `Y_n \times \{1\}` as a `Finset` in `vertexSet (polytopeP n)`. -/
noncomputable def upperLayerFinset (n : ℕ) : Finset (vertexSet (polytopeP n)) :=
  (finsetUpperPointsY n).attach.map
    ⟨fun y ↦ ⟨Fin.snoc y.1 1,
        snoc_one_mem_vertexSet_polytopeP_iff.mpr
          ((Set.ext_iff.mp (coe_finsetUpperPointsY n) y.1).mp y.2)⟩,
      fun _ _ h ↦ Subtype.ext (snoc_one_inj (congrArg Subtype.val h))⟩

@[simp]
theorem mem_lowerLayerFinset_iff {n : ℕ} {u : vertexSet (polytopeP n)} :
    u ∈ lowerLayerFinset n ↔ ∃ x ∈ lowerPointsX n, u.1 = Fin.snoc x 0 := by
  simp only [lowerLayerFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hx, rfl⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨x, (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mpr hx, Subtype.ext hu.symm⟩

@[simp]
theorem mem_upperLayerFinset_iff {n : ℕ} {u : vertexSet (polytopeP n)} :
    u ∈ upperLayerFinset n ↔ ∃ y ∈ upperPointsY n, u.1 = Fin.snoc y 1 := by
  simp only [upperLayerFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hy, rfl⟩
  · rintro ⟨y, hy, hu⟩
    exact ⟨y, (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mpr hy, Subtype.ext hu.symm⟩

theorem disjoint_lowerLayerFinset_upperLayerFinset (n : ℕ) :
    Disjoint (lowerLayerFinset n) (upperLayerFinset n) := by
  rw [Finset.disjoint_left]
  intro u hu0 hu1
  obtain ⟨x, -, hx⟩ := mem_lowerLayerFinset_iff.mp hu0
  obtain ⟨y, -, hy⟩ := mem_upperLayerFinset_iff.mp hu1
  exact snoc_zero_ne_snoc_one x y (hx.symm.trans hy)

theorem lowerLayerFinset_union_upperLayerFinset (n : ℕ) [Fintype (vertexSet (polytopeP n))] :
    lowerLayerFinset n ∪ upperLayerFinset n = Finset.univ := by
  ext u
  simp only [Finset.mem_union, mem_lowerLayerFinset_iff, mem_upperLayerFinset_iff, Finset.mem_univ,
    iff_true]
  exact mem_vertexSet_polytopeP_cases u.2

@[simp]
theorem card_lowerLayerFinset (n : ℕ) : (lowerLayerFinset n).card = 12 ^ n := by
  simp [lowerLayerFinset]

@[simp]
theorem card_upperLayerFinset (n : ℕ) : (upperLayerFinset n).card = 12 ^ n := by
  simp [upperLayerFinset]

/-- Number of lower-layer vertices with active-block profile `(k, l)` equals `A_{k, l}`. -/
theorem card_lowerLayerFinset_profile (n k l : ℕ) :
    ((lowerLayerFinset n).filter fun u ↦
      (activeFirstGroup n u.1).card = k ∧ (activeSecondGroup n u.1).card = l).card =
        profileCountA n k l := by
  classical
  let idxSet : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard l)
  let fiber : Finset (Fin n) × Finset (Fin n) → Finset (vertexSet (polytopeP n)) :=
    fun p ↦ (componentLowerFinset n p.1 p.2).attach.map
      ⟨fun x ↦ ⟨Fin.snoc x.1 0,
          snoc_zero_mem_vertexSet_polytopeP_iff.mpr (mem_componentLowerFinset_iff.mp x.2).1⟩,
        fun _ _ h ↦ Subtype.ext (snoc_zero_inj (congrArg Subtype.val h))⟩
  have hpart :
      ((lowerLayerFinset n).filter fun u ↦
        (activeFirstGroup n u.1).card = k ∧ (activeSecondGroup n u.1).card = l) =
          idxSet.biUnion fiber := by
    ext u
    simp only [Finset.mem_filter, mem_lowerLayerFinset_iff, idxSet, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and, fiber,
      Finset.mem_map, Finset.mem_attach, Subtype.exists, mem_componentLowerFinset_iff]
    constructor
    · rintro ⟨⟨x, hx, hu⟩, hk, hl⟩
      have hu' : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
        Subtype.ext hu
      refine ⟨(activeFirstGroup n u.1, activeSecondGroup n u.1), ⟨hk, hl⟩, x,
        ⟨hx, ?_, ?_⟩, hu'.symm⟩
      · simp [hu]
      · simp [hu]
    · rintro ⟨⟨K, L⟩, ⟨rfl, rfl⟩, x, ⟨hx, hI, hJ⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, congrArg Finset.card hI, congrArg Finset.card hJ⟩
  have hdisj : ∀ p ∈ idxSet, ∀ q ∈ idxSet, p ≠ q → Disjoint (fiber p) (fiber q) := by
    intro p _ q _ hpq
    rw [Finset.disjoint_left]
    intro u hup huq
    simp only [fiber, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      mem_componentLowerFinset_iff] at hup huq
    obtain ⟨x, ⟨_, hIp, hJp⟩, rfl⟩ := hup
    obtain ⟨y, ⟨_, hIq, hJq⟩, hy⟩ := huq
    have hxy : x = y := snoc_zero_inj (congrArg Subtype.val hy).symm
    subst hxy
    exact hpq (Prod.ext (hIp.symm.trans hIq) (hJp.symm.trans hJq))
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ p ∈ idxSet, (fiber p).card
      = ∑ p ∈ idxSet, 3 ^ k * 2 ^ l := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [idxSet, Finset.mem_product, Finset.mem_powersetCard] at hp
          simp [fiber, hp.1.2, hp.2.2]
    _ = idxSet.card * (3 ^ k * 2 ^ l) := by simp
    _ = profileCountA n k l := by
          simp only [idxSet, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, profileCountA]
          ring

/-- Number of upper-layer vertices with active-block profile `(k, l)` equals `A_{l, k}`. -/
theorem card_upperLayerFinset_profile (n k l : ℕ) :
    ((upperLayerFinset n).filter fun u ↦
      (activeFirstGroup n u.1).card = k ∧ (activeSecondGroup n u.1).card = l).card =
        profileCountA n l k := by
  classical
  let idxSet : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard l)
  let fiber : Finset (Fin n) × Finset (Fin n) → Finset (vertexSet (polytopeP n)) :=
    fun p ↦ (componentUpperFinset n p.1 p.2).attach.map
      ⟨fun y ↦ ⟨Fin.snoc y.1 1,
          snoc_one_mem_vertexSet_polytopeP_iff.mpr (mem_componentUpperFinset_iff.mp y.2).1⟩,
        fun _ _ h ↦ Subtype.ext (snoc_one_inj (congrArg Subtype.val h))⟩
  have hpart :
      ((upperLayerFinset n).filter fun u ↦
        (activeFirstGroup n u.1).card = k ∧ (activeSecondGroup n u.1).card = l) =
          idxSet.biUnion fiber := by
    ext u
    simp only [Finset.mem_filter, mem_upperLayerFinset_iff, idxSet, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and, fiber,
      Finset.mem_map, Finset.mem_attach, Subtype.exists, mem_componentUpperFinset_iff]
    constructor
    · rintro ⟨⟨y, hy, hu⟩, hk, hl⟩
      have hu' : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
        Subtype.ext hu
      refine ⟨(activeFirstGroup n u.1, activeSecondGroup n u.1), ⟨hk, hl⟩, y,
        ⟨hy, ?_, ?_⟩, hu'.symm⟩
      · simp [hu]
      · simp [hu]
    · rintro ⟨⟨K, L⟩, ⟨rfl, rfl⟩, y, ⟨hy, hI, hJ⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, congrArg Finset.card hI, congrArg Finset.card hJ⟩
  have hdisj : ∀ p ∈ idxSet, ∀ q ∈ idxSet, p ≠ q → Disjoint (fiber p) (fiber q) := by
    intro p _ q _ hpq
    rw [Finset.disjoint_left]
    intro u hup huq
    simp only [fiber, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      mem_componentUpperFinset_iff] at hup huq
    obtain ⟨y, ⟨_, hIp, hJp⟩, rfl⟩ := hup
    obtain ⟨z, ⟨_, hIq, hJq⟩, hz⟩ := huq
    have hyz : y = z := snoc_one_inj (congrArg Subtype.val hz).symm
    subst hyz
    exact hpq (Prod.ext (hIp.symm.trans hIq) (hJp.symm.trans hJq))
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ p ∈ idxSet, (fiber p).card
      = ∑ p ∈ idxSet, 2 ^ k * 3 ^ l := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [idxSet, Finset.mem_product, Finset.mem_powersetCard] at hp
          simp [fiber, hp.1.2, hp.2.2]
    _ = idxSet.card * (2 ^ k * 3 ^ l) := by simp
    _ = profileCountA n l k := by
          simp only [idxSet, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, profileCountA]
          ring

end ProfileCounts

/-! ### 2. Admissible Cut `S_n` and Cardinality -/

section CutSize

/-- The cut set `S_n = \{u \in V_n : |I(u)| < |J(u)|\}`. -/
noncomputable def cutSetS (n : ℕ) [Fintype (vertexSet (polytopeP n))] :
    Finset (vertexSet (polytopeP n)) :=
  Finset.univ.filter fun u ↦ (activeFirstGroup n u.1).card < (activeSecondGroup n u.1).card

@[simp]
theorem mem_cutSetS_iff {n : ℕ} [Fintype (vertexSet (polytopeP n))]
    {u : vertexSet (polytopeP n)} :
    u ∈ cutSetS n ↔ (activeFirstGroup n u.1).card < (activeSecondGroup n u.1).card := by
  simp [cutSetS]

/-- Exact formula `|S_n| = 12^n - \sum_{r=0}^n A_{r, r}`. -/
theorem card_cutSetS_eq (n : ℕ) [Fintype (vertexSet (polytopeP n))] :
    (cutSetS n).card = 12 ^ n - ∑ r ∈ Finset.range (n + 1), profileCountA n r r := by
  classical
  let R := Finset.range (n + 1)
  have hsplit : (cutSetS n).card =
      (cutSetS n ∩ lowerLayerFinset n).card + (cutSetS n ∩ upperLayerFinset n).card := by
    rw [← Finset.card_union_of_disjoint
        ((disjoint_lowerLayerFinset_upperLayerFinset n).mono inf_le_right inf_le_right),
      ← Finset.inter_union_distrib_left, lowerLayerFinset_union_upperLayerFinset,
      Finset.inter_univ]
  have hlow : (cutSetS n ∩ lowerLayerFinset n).card =
      ∑ k ∈ R, ∑ l ∈ R.filter (fun l ↦ k < l), profileCountA n k l := by
    have heq : cutSetS n ∩ lowerLayerFinset n =
        ((R ×ˢ R).filter fun p ↦ p.1 < p.2).biUnion fun p ↦
          (lowerLayerFinset n).filter fun u ↦
            (activeFirstGroup n u.1).card = p.1 ∧ (activeSecondGroup n u.1).card = p.2 := by
      ext u
      simp only [Finset.mem_inter, mem_cutSetS_iff, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_product, R, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hu⟩
        have h1 : (activeFirstGroup n u.1).card < n + 1 :=
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        have h2 : (activeSecondGroup n u.1).card < n + 1 :=
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        refine ⟨((activeFirstGroup n u.1).card, (activeSecondGroup n u.1).card),
          ⟨⟨h1, h2⟩, hlt⟩, hu, rfl, rfl⟩
      · rintro ⟨⟨k, l⟩, ⟨-, hlt⟩, hu, hk, hl⟩
        exact ⟨hk ▸ hl ▸ hlt, hu⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hlt
      · exact card_lowerLayerFinset_profile n k l
      · rfl
    · intro p _ q _ hpq
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro u hup huq
      exact hpq (Prod.ext (hup.2.1.symm.trans huq.2.1) (hup.2.2.symm.trans huq.2.2))
  have hup : (cutSetS n ∩ upperLayerFinset n).card =
      ∑ k ∈ R, ∑ l ∈ R.filter (fun l ↦ k < l), profileCountA n l k := by
    have heq : cutSetS n ∩ upperLayerFinset n =
        ((R ×ˢ R).filter fun p ↦ p.1 < p.2).biUnion fun p ↦
          (upperLayerFinset n).filter fun u ↦
            (activeFirstGroup n u.1).card = p.1 ∧ (activeSecondGroup n u.1).card = p.2 := by
      ext u
      simp only [Finset.mem_inter, mem_cutSetS_iff, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_product, R, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hu⟩
        have h1 : (activeFirstGroup n u.1).card < n + 1 :=
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        have h2 : (activeSecondGroup n u.1).card < n + 1 :=
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        refine ⟨((activeFirstGroup n u.1).card, (activeSecondGroup n u.1).card),
          ⟨⟨h1, h2⟩, hlt⟩, hu, rfl, rfl⟩
      · rintro ⟨⟨k, l⟩, ⟨-, hlt⟩, hu, hk, hl⟩
        exact ⟨hk ▸ hl ▸ hlt, hu⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hlt
      · exact card_upperLayerFinset_profile n k l
      · rfl
    · intro p _ q _ hpq
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro u hup huq
      exact hpq (Prod.ext (hup.2.1.symm.trans huq.2.1) (hup.2.2.symm.trans huq.2.2))
  have hswap :
      (∑ k ∈ R, ∑ l ∈ R.filter (fun l ↦ k < l), profileCountA n l k) =
        ∑ k ∈ R, ∑ l ∈ R.filter (fun l ↦ l < k), profileCountA n k l := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  have htot :
      (cutSetS n).card + ∑ r ∈ R, profileCountA n r r = 12 ^ n := by
    rw [hsplit, hlow, hup, hswap]
    have hsum_all : (∑ k ∈ R, ∑ l ∈ R, profileCountA n k l) =
        (∑ k ∈ R, ∑ l ∈ R.filter (fun l ↦ k < l), profileCountA n k l) +
          (∑ k ∈ R, ∑ l ∈ R.filter (fun l ↦ l < k), profileCountA n k l) +
            ∑ r ∈ R, profileCountA n r r := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hdecomp : ∀ l ∈ R,
          profileCountA n k l =
            (if k < l then profileCountA n k l else 0) +
              (if l < k then profileCountA n k l else 0) +
                (if l = k then profileCountA n k l else 0) := by
        intro l _
        rcases lt_trichotomy k l with h1 | rfl | h2
        · have hnot1 : ¬ l < k := Nat.not_lt.mpr h1.le
          have hnot2 : l ≠ k := h1.ne'
          simp [h1, hnot1, hnot2]
        · simp
        · have hnot1 : ¬ k < l := Nat.not_lt.mpr h2.le
          have hnot2 : l ≠ k := h2.ne
          simp [h2, hnot1, hnot2]
      calc ∑ l ∈ R, profileCountA n k l
          = ∑ l ∈ R, ((if k < l then profileCountA n k l else 0) +
              (if l < k then profileCountA n k l else 0) +
                (if l = k then profileCountA n k l else 0)) :=
            Finset.sum_congr rfl hdecomp
        _ = (∑ l ∈ R.filter (fun l ↦ k < l), profileCountA n k l) +
              (∑ l ∈ R.filter (fun l ↦ l < k), profileCountA n k l) +
                profileCountA n k k := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.sum_filter, ← Finset.sum_filter]
            congr 1
            rw [Finset.sum_ite_eq' R k]
            simp [hk]
    rw [← hsum_all]
    exact sum_profileCountA n
  dsimp [R] at htot
  omega

/-- **Lemma (`lem:cut-size`)**: for every `n \ge 1`, `S_n` is nonempty and strictly smaller than
`12^n = |V_n| / 2`, with `|S_n| = 12^n - \sum_{r=0}^n A_{r, r}`. -/
theorem lemma_cut_size {n : ℕ} (hn : 1 ≤ n) [Fintype (vertexSet (polytopeP n))] :
    0 < (cutSetS n).card ∧
      (cutSetS n).card = 12 ^ n - ∑ r ∈ Finset.range (n + 1), profileCountA n r r ∧
      (cutSetS n).card < 12 ^ n ∧
      Fintype.card (vertexSet (polytopeP n)) = 2 * 12 ^ n := by
  have heq := card_cutSetS_eq n
  have hdiag_pos : 0 < ∑ r ∈ Finset.range (n + 1), profileCountA n r r := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp [profileCountA]
  have h01_le : profileCountA n 0 1 ≤ (cutSetS n).card := by
    have hsub : ((lowerLayerFinset n).filter fun u ↦
        (activeFirstGroup n u.1).card = 0 ∧ (activeSecondGroup n u.1).card = 1) ⊆ cutSetS n := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      exact mem_cutSetS_iff.mpr (by omega)
    calc profileCountA n 0 1
        = ((lowerLayerFinset n).filter fun u ↦
            (activeFirstGroup n u.1).card = 0 ∧ (activeSecondGroup n u.1).card = 1).card :=
          (card_lowerLayerFinset_profile n 0 1).symm
      _ ≤ (cutSetS n).card := Finset.card_le_card hsub
  have h01_pos : 0 < profileCountA n 0 1 := by
    simp only [profileCountA, Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one]
    omega
  refine ⟨by omega, heq, by omega, card_vertexSet_polytopeP n⟩

end CutSize

end Papers.arxiv_2608_01870
