module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Preliminaries

/-!
# Structural Decomposition, Path Domination, and Lemma 3.9 for `arXiv:2610.06899v1`

This module formalizes the structural and domination results from Sections 1, 3, and 4 of Jiaxin
Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less than one"*
(`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Path reversal and residue-label symmetry**: `pathGraphRevIso`, behavior of `modThreeLabel`
   and `admissibleSetD1` under reversal, and reversal of diametral paths.
2. **Minimum dominating sets on paths**: uniqueness of `{v₁, v₄, …, v_{3k+1}}` for $d = 3k + 2$,
   admissible sets $V_s$ for $d = 3k + 1$, and gap-1 / gap-2 admissible sets together with
   `modThreeLabel` monotonicity for $d = 3k$.
3. **Distance-`≤ 2` tree decomposition and pendant subtree restoration**: boundary exclusions
   (`no_outside_adj_endpoints_of_diametralPath`,
   `no_dist_two_at_one_or_pred_diam_of_diametralPath`), star decomposition of $T - V(P)$, and
   general subtree monotonicity under `adjoinLeaf` (`exists_isPendant_not_mem_of_ssubset_subtree`,
   `subtree_monotone_of_adjoinLeaf`).
4. **Lemma 3.9 (`lem:C-structure`)**: exact characterization of Class (i) and Class (ii) extremal
   trees of diameter $3k$ ($k \ge 2$) via avoidance of `(C1)`–`(C3)` under both orientations of $P$.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Matrix Finset

/-! ### 1. Path Reversal Isomorphism and `modThreeLabel` Symmetry -/

/-- Reversal automorphism of the path graph `pathGraph n`, sending `i` to `n - 1 - i`. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv :=
    { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i ↦ by ext; dsimp only; omega
      right_inv := fun i ↦ by ext; dsimp only; omega }
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, pathGraph_adj]; omega

/-- Coordinate formula for `pathGraphRevIso`. -/
@[simp]
theorem pathGraphRevIso_apply_val (n : ℕ) (i : Fin n) :
    (pathGraphRevIso n i).val = n - 1 - i.val := by rfl

/-- `pathGraphRevIso n` is an involution. -/
@[simp]
theorem pathGraphRevIso_symm (n : ℕ) : (pathGraphRevIso n).symm = pathGraphRevIso n := by rfl

/-- `pathGraphRevIso n` applied twice is the identity. -/
@[simp]
theorem pathGraphRevIso_apply_apply (n : ℕ) (i : Fin n) :
    pathGraphRevIso n (pathGraphRevIso n i) = i := by
  ext; simp only [pathGraphRevIso_apply_val]; omega

/-- Every `modThreeLabel` value is at most `2`. -/
theorem modThreeLabel_le_two (i : ℕ) : modThreeLabel i ≤ 2 := by
  rw [modThreeLabel_def]; split_ifs <;> omega

/-- `modThreeLabel i = 0` iff `i % 3 = 1`. -/
@[simp]
theorem modThreeLabel_eq_zero_iff (i : ℕ) : modThreeLabel i = 0 ↔ i % 3 = 1 := by
  rw [modThreeLabel_def]; split_ifs <;> simp <;> omega

/-- `modThreeLabel i = 1` iff `i % 3 = 0`. -/
@[simp]
theorem modThreeLabel_eq_one_iff (i : ℕ) : modThreeLabel i = 1 ↔ i % 3 = 0 := by
  rw [modThreeLabel_def]; split_ifs <;> simp <;> omega

/-- `modThreeLabel i = 2` iff `i % 3 = 2`. -/
@[simp]
theorem modThreeLabel_eq_two_iff (i : ℕ) : modThreeLabel i = 2 ↔ i % 3 = 2 := by
  rw [modThreeLabel_def]; split_ifs <;> simp <;> omega

/-- Under path reversal `i ↦ 3 * k - i` on $P_{3k+1}$, `modThreeLabel` reverses order:
$\ell(3k - i) = 2 - \ell(i)$. -/
theorem modThreeLabel_three_mul_sub {k i : ℕ} (hi : i ≤ 3 * k) :
    modThreeLabel (3 * k - i) = 2 - modThreeLabel i := by
  rw [modThreeLabel_def, modThreeLabel_def]; split_ifs <;> omega

/-- Reversing `P_{3k+2}` sends `admissibleSetD1 k s` to `admissibleSetD1 k (k + 1 - s)`. -/
theorem mem_admissibleSetD1_rev_iff {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (i : Fin (3 * k + 2)) :
    pathGraphRevIso (3 * k + 2) i ∈ admissibleSetD1 k s ↔
      i ∈ admissibleSetD1 k (k + 1 - s) := by
  rw [mem_admissibleSetD1, mem_admissibleSetD1]; simp only [pathGraphRevIso_apply_val]; omega

/-- Reversing a diametral path yields a diametral path. -/
theorem IsDiametralPath.reverse {U : Type*} {G : SimpleGraph U} {u v : U} {p : G.Walk u v}
    (hp : IsDiametralPath G p) : IsDiametralPath G p.reverse := by
  rw [isDiametralPath_iff] at hp ⊢
  exact ⟨hp.1.reverse, by rw [Walk.length_reverse, hp.2.1], by rw [G.dist_comm, hp.2.2]⟩

/-- The distance-`≤ 2` property is invariant under reversing the path. -/
theorem hasMaxDistFromPathTwo_reverse_iff {U : Type*} {T : SimpleGraph U} {u v : U}
    (p : T.Walk u v) : HasMaxDistFromPathTwo T p.reverse ↔ HasMaxDistFromPathTwo T p := by
  simp [hasMaxDistFromPathTwo_iff]

/-! ### 2. Minimum Dominating Sets on Paths -/

private lemma mem_closedNeighborSet_pathGraph_iff {n : ℕ} {a b : Fin n} :
    b ∈ (pathGraph n).closedNeighborSet a ↔ a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1 := by
  simp only [mem_closedNeighborSet, pathGraph_adj, Fin.ext_iff]; omega

/-- The unique minimum dominating set `{v₁, v₄, …, v_{3k+1}}` of `pathGraph (3 * k + 3)`
($d = 3k + 2$). -/
def uniqueDomSetD2 (k : ℕ) : Finset (Fin (3 * k + 3)) :=
  Finset.univ.filter fun i : Fin (3 * k + 3) ↦ i.val % 3 = 1

/-- Definitional unfolding of `uniqueDomSetD2`. -/
theorem uniqueDomSetD2_def (k : ℕ) :
    uniqueDomSetD2 k = Finset.univ.filter fun i : Fin (3 * k + 3) ↦ i.val % 3 = 1 := by rfl

/-- Membership characterization for `uniqueDomSetD2`. -/
@[simp]
theorem mem_uniqueDomSetD2 (k : ℕ) (i : Fin (3 * k + 3)) :
    i ∈ uniqueDomSetD2 k ↔ i.val % 3 = 1 := by simp [uniqueDomSetD2]

/-- `uniqueDomSetD2 k` is invariant under `pathGraphRevIso (3 * k + 3)`. -/
theorem mem_uniqueDomSetD2_rev_iff (k : ℕ) (i : Fin (3 * k + 3)) :
    pathGraphRevIso (3 * k + 3) i ∈ uniqueDomSetD2 k ↔ i ∈ uniqueDomSetD2 k := by
  simp only [mem_uniqueDomSetD2, pathGraphRevIso_apply_val]; omega

/-- Cardinality of `uniqueDomSetD2 k` is `k + 1`. -/
theorem card_uniqueDomSetD2 (k : ℕ) : (uniqueDomSetD2 k).card = k + 1 := by
  have heq : uniqueDomSetD2 k =
      Finset.univ.image (fun j : Fin (k + 1) ↦ (⟨3 * j.val + 1, by omega⟩ : Fin (3 * k + 3))) := by
    ext x
    simp only [mem_uniqueDomSetD2, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨⟨x.val / 3, by omega⟩, by dsimp only; omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
    have := congrArg Fin.val h; dsimp only at this; ext; omega), Finset.card_fin]

/-- `uniqueDomSetD2 k` dominates `pathGraph (3 * k + 3)`. -/
theorem isDominatingSet_uniqueDomSetD2 (k : ℕ) :
    (pathGraph (3 * k + 3)).IsDominatingSet (uniqueDomSetD2 k : Set (Fin (3 * k + 3))) := by
  rw [isDominatingSet_iff]
  intro ⟨u, hu⟩ hunot
  simp only [Finset.mem_coe, mem_uniqueDomSetD2] at hunot
  by_cases h0 : u % 3 = 0
  · exact ⟨⟨u + 1, by omega⟩, (by simp only [Finset.mem_coe, mem_uniqueDomSetD2]; omega),
      (by rw [pathGraph_adj]; left; rfl)⟩
  · exact ⟨⟨u - 1, by omega⟩, (by simp only [Finset.mem_coe, mem_uniqueDomSetD2]; omega),
      (by rw [pathGraph_adj]; right; dsimp only; omega)⟩

private lemma pairwiseDisjoint_closedNeighborSet_uniqueDomSetD2 (k : ℕ) :
    (uniqueDomSetD2 k : Set (Fin (3 * k + 3))).PairwiseDisjoint
      (pathGraph (3 * k + 3)).closedNeighborSet := by
  intro a ha b hb hne
  rw [Finset.mem_coe, mem_uniqueDomSetD2] at ha hb
  dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro x hxa hxb
  rw [mem_closedNeighborSet_pathGraph_iff] at hxa hxb
  exact hne (Fin.ext (by omega))

private lemma uniqueDomSetD2_block_le {k : ℕ} {D : Finset (Fin (3 * k + 3))}
    (hD : (pathGraph (3 * k + 3)).IsMinDominatingSet D) :
    ∀ j : ℕ, j ≤ k → ∃ d ∈ D, 3 * j ≤ d.val ∧ d.val ≤ 3 * j + 1 := by
  have hDcard : D.card = (uniqueDomSetD2 k).card := by
    rw [hD.card_eq, card_uniqueDomSetD2, dominationNumber_pathGraph]; omega
  have hcov : ∀ w : Fin (3 * k + 3), ∃ d ∈ D, d ∈ (pathGraph (3 * k + 3)).closedNeighborSet w :=
    fun w ↦ by
      by_cases hw : w ∈ D
      · exact ⟨w, hw, by rw [mem_closedNeighborSet_pathGraph_iff]; omega⟩
      · obtain ⟨d, hd, hadj⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet w hw
        exact ⟨d, hd, by rw [mem_closedNeighborSet]; exact Or.inr hadj⟩
  intro j; induction j with
  | zero =>
    intro _; obtain ⟨d, hdD, hd0⟩ := hcov ⟨0, by omega⟩
    rw [mem_closedNeighborSet_pathGraph_iff] at hd0; dsimp only at hd0
    exact ⟨d, hdD, by omega, by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨d₀, hd₀D, h0lo, h0hi⟩ := ih (by omega)
    obtain ⟨d, hdD, hd3⟩ := hcov ⟨3 * j + 3, by omega⟩
    rw [mem_closedNeighborSet_pathGraph_iff] at hd3; dsimp only at hd3
    have hne2 : d.val ≠ 3 * j + 2 := fun h2 ↦ by
      have hu := existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq
        (pairwiseDisjoint_closedNeighborSet_uniqueDomSetD2 k) hD.isDominatingSet hDcard
        (d := ⟨3 * j + 1, by omega⟩) (by rw [mem_uniqueDomSetD2]; dsimp only; omega)
      have heq := hu.unique ⟨hd₀D, by rw [mem_closedNeighborSet_pathGraph_iff]; dsimp only; omega⟩
        ⟨hdD, by rw [mem_closedNeighborSet_pathGraph_iff]; dsimp only; omega⟩
      have := congrArg Fin.val heq; omega
    exact ⟨d, hdD, by omega, by omega⟩

/-- The path $P_{3k+3}$ ($d = 3k + 2$) has a unique minimum dominating set, namely
`uniqueDomSetD2 k = {v₁, v₄, …, v_{3k+1}}` (Corollary `cor:d-mod-2`, line 753). -/
theorem isUniqueMinDominatingSet_pathGraph_three_mul_add_three (k : ℕ) :
    (pathGraph (3 * k + 3)).IsUniqueMinDominatingSet (uniqueDomSetD2 k) := by
  rw [isUniqueMinDominatingSet_iff]
  refine ⟨by rw [isMinDominatingSet_iff, card_uniqueDomSetD2, dominationNumber_pathGraph]
             exact ⟨isDominatingSet_uniqueDomSetD2 k, by omega⟩, fun D hD ↦ ?_⟩
  let e := pathGraphRevIso (3 * k + 3)
  have hDrev := (e.isMinDominatingSet_map_iff D).mpr hD
  have hDcard : D.card = (uniqueDomSetD2 k).card := by
    rw [hD.card_eq, card_uniqueDomSetD2, dominationNumber_pathGraph]; omega
  have hsub : uniqueDomSetD2 k ⊆ D := by
    intro x hx; rw [mem_uniqueDomSetD2] at hx; set j := x.val / 3
    obtain ⟨d₁, hd₁D, h1lo, h1hi⟩ := uniqueDomSetD2_block_le hD j (by omega)
    obtain ⟨d₂', hd₂'M, h2lo, h2hi⟩ := uniqueDomSetD2_block_le hDrev (k - j) (by omega)
    obtain ⟨d₂, hd₂D, hd₂eq⟩ := Finset.mem_map.mp hd₂'M
    have hd₂v : d₂'.val = 3 * k + 2 - d₂.val := by rw [← hd₂eq]; simp [e]
    have hu := existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq
      (pairwiseDisjoint_closedNeighborSet_uniqueDomSetD2 k) hD.isDominatingSet hDcard
      (d := ⟨3 * j + 1, by omega⟩) (by rw [mem_uniqueDomSetD2]; dsimp only; omega)
    have hdeq := hu.unique ⟨hd₁D, by rw [mem_closedNeighborSet_pathGraph_iff]; dsimp only; omega⟩
      ⟨hd₂D, by rw [mem_closedNeighborSet_pathGraph_iff]; dsimp only; omega⟩
    have := congrArg Fin.val hdeq
    exact (by ext; omega : x = d₁) ▸ hd₁D
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hDcard)).symm

/-- Admissible minimum dominating set of $P_{3k+1}$ ($d = 3k$) with one gap of length `1`:
`{1, 4, …, 3s - 2} ∪ {3s - 1, 3s + 2, …, 3k - 1}` for `1 ≤ s ≤ k` (Section 1, item (c)). -/
def admissibleSetD0Gap1 (k s : ℕ) : Finset (Fin (3 * k + 1)) :=
  Finset.univ.filter fun i : Fin (3 * k + 1) ↦
    (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
      (3 * s - 1 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)

/-- Definitional unfolding of `admissibleSetD0Gap1`. -/
theorem admissibleSetD0Gap1_def (k s : ℕ) :
    admissibleSetD0Gap1 k s =
      Finset.univ.filter fun i : Fin (3 * k + 1) ↦
        (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
          (3 * s - 1 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2) := by rfl

/-- Membership characterization for `admissibleSetD0Gap1`. -/
@[simp]
theorem mem_admissibleSetD0Gap1 (k s : ℕ) (i : Fin (3 * k + 1)) :
    i ∈ admissibleSetD0Gap1 k s ↔
      (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
        (3 * s - 1 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2) := by simp [admissibleSetD0Gap1]

/-- For `1 ≤ s ≤ k`, `admissibleSetD0Gap1 k s` is a minimum dominating set of
`pathGraph (3 * k + 1)`. -/
theorem isMinDominatingSet_admissibleSetD0Gap1 {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (pathGraph (3 * k + 1)).IsMinDominatingSet (admissibleSetD0Gap1 k s) := by
  rw [isMinDominatingSet_iff, dominationNumber_pathGraph]
  refine ⟨?_, ?_⟩
  · rw [isDominatingSet_iff]; intro ⟨u, hu⟩ hunot
    simp only [Finset.mem_coe, mem_admissibleSetD0Gap1] at hunot
    by_cases hlt : u < 3 * s - 1
    · by_cases h0 : u % 3 = 0
      · exact ⟨⟨u + 1, by omega⟩,
          (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap1]; left; omega),
          (by rw [pathGraph_adj]; left; rfl)⟩
      · exact ⟨⟨u - 1, by omega⟩,
          (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap1]; left; omega),
          (by rw [pathGraph_adj]; right; dsimp only; omega)⟩
    · by_cases h0 : u % 3 = 0
      · exact ⟨⟨u - 1, by omega⟩,
          (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap1]; right; omega),
          (by rw [pathGraph_adj]; right; dsimp only; omega)⟩
      · exact ⟨⟨u + 1, by omega⟩,
          (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap1]; right; omega),
          (by rw [pathGraph_adj]; left; rfl)⟩
  · let g : Fin (k + 1) → Fin (3 * k + 1) := fun j ↦
      if h : j.val < s then ⟨3 * j.val + 1, by omega⟩ else ⟨3 * j.val - 1, by omega⟩
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have hv := congrArg Fin.val hab; dsimp only [g] at hv
      split_ifs at hv <;> (dsimp only at hv; ext; omega)
    have heq : admissibleSetD0Gap1 k s = Finset.univ.image g := by
      ext x; simp only [mem_admissibleSetD0Gap1, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ by
        dsimp only [g] at hj; split_ifs at hj <;> (dsimp only at hj; omega)⟩
      rcases h with h | h
      · exact ⟨⟨(x.val - 1) / 3, by omega⟩, by dsimp only [g]; split_ifs <;> (dsimp only; omega)⟩
      · exact ⟨⟨(x.val + 1) / 3, by omega⟩, by dsimp only [g]; split_ifs <;> (dsimp only; omega)⟩
    rw [heq, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]; omega

/-- Admissible minimum dominating set of $P_{3k+1}$ ($d = 3k$, $k \ge 2$) with two gaps of length
`2`: `{1, 4, …, 3s - 2} ∪ {3s, 3s + 3, …, 3t} ∪ {3t + 2, …, 3k - 1}` for `1 ≤ s ≤ t ≤ k - 1`
(Section 1, item (c)). -/
def admissibleSetD0Gap2 (k s t : ℕ) : Finset (Fin (3 * k + 1)) :=
  Finset.univ.filter fun i : Fin (3 * k + 1) ↦
    (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
      (3 * s ≤ i.val ∧ i.val ≤ 3 * t ∧ i.val % 3 = 0) ∨
      (3 * t + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)

/-- Definitional unfolding of `admissibleSetD0Gap2`. -/
theorem admissibleSetD0Gap2_def (k s t : ℕ) :
    admissibleSetD0Gap2 k s t =
      Finset.univ.filter fun i : Fin (3 * k + 1) ↦
        (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
          (3 * s ≤ i.val ∧ i.val ≤ 3 * t ∧ i.val % 3 = 0) ∨
          (3 * t + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2) := by rfl

/-- Membership characterization for `admissibleSetD0Gap2`. -/
@[simp]
theorem mem_admissibleSetD0Gap2 (k s t : ℕ) (i : Fin (3 * k + 1)) :
    i ∈ admissibleSetD0Gap2 k s t ↔
      (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
        (3 * s ≤ i.val ∧ i.val ≤ 3 * t ∧ i.val % 3 = 0) ∨
        (3 * t + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2) := by simp [admissibleSetD0Gap2]

/-- For `1 ≤ s ≤ t ≤ k - 1`, `admissibleSetD0Gap2 k s t` is a minimum dominating set of
`pathGraph (3 * k + 1)`. -/
theorem isMinDominatingSet_admissibleSetD0Gap2 {k s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t)
    (htk : t + 1 ≤ k) :
    (pathGraph (3 * k + 1)).IsMinDominatingSet (admissibleSetD0Gap2 k s t) := by
  rw [isMinDominatingSet_iff, dominationNumber_pathGraph]
  refine ⟨?_, ?_⟩
  · rw [isDominatingSet_iff]; intro ⟨u, hu⟩ hunot
    simp only [Finset.mem_coe, mem_admissibleSetD0Gap2] at hunot
    by_cases h1 : u < 3 * s - 1
    · by_cases h0 : u % 3 = 0
      · exact ⟨⟨u + 1, by omega⟩,
          (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap2]; left; omega),
          (by rw [pathGraph_adj]; left; rfl)⟩
      · exact ⟨⟨u - 1, by omega⟩,
          (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap2]; left; omega),
          (by rw [pathGraph_adj]; right; dsimp only; omega)⟩
    · by_cases h2 : u ≤ 3 * t + 1
      · by_cases h1m : u % 3 = 1
        · exact ⟨⟨u - 1, by omega⟩,
            (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap2]; right; left; omega),
            (by rw [pathGraph_adj]; right; dsimp only; omega)⟩
        · exact ⟨⟨u + 1, by omega⟩,
            (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap2]; right; left; omega),
            (by rw [pathGraph_adj]; left; rfl)⟩
      · by_cases h0 : u % 3 = 0
        · exact ⟨⟨u - 1, by omega⟩,
            (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap2]; right; right; omega),
            (by rw [pathGraph_adj]; right; dsimp only; omega)⟩
        · exact ⟨⟨u + 1, by omega⟩,
            (by simp only [Finset.mem_coe, mem_admissibleSetD0Gap2]; right; right; omega),
            (by rw [pathGraph_adj]; left; rfl)⟩
  · let g : Fin (k + 1) → Fin (3 * k + 1) := fun j ↦
      if h1 : j.val < s then ⟨3 * j.val + 1, by omega⟩
      else if h2 : j.val ≤ t then ⟨3 * j.val, by omega⟩
      else ⟨3 * j.val - 1, by omega⟩
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have hv := congrArg Fin.val hab; dsimp only [g] at hv
      split_ifs at hv <;> (dsimp only at hv; ext; omega)
    have heq : admissibleSetD0Gap2 k s t = Finset.univ.image g := by
      ext x; simp only [mem_admissibleSetD0Gap2, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ by
        dsimp only [g] at hj; split_ifs at hj <;> (dsimp only at hj; omega)⟩
      rcases h with h | h | h
      · exact ⟨⟨(x.val - 1) / 3, by omega⟩, by dsimp only [g]; split_ifs <;> (dsimp only; omega)⟩
      · exact ⟨⟨x.val / 3, by omega⟩, by dsimp only [g]; split_ifs <;> (dsimp only; omega)⟩
      · exact ⟨⟨(x.val + 1) / 3, by omega⟩, by dsimp only [g]; split_ifs <;> (dsimp only; omega)⟩
    rw [heq, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]; omega

private lemma exists_zero_notMem_minDom_path {n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin (n + 1))} (hD : (pathGraph (n + 1)).IsMinDominatingSet D) :
    ∃ D₁ : Finset (Fin (n + 1)),
      (pathGraph (n + 1)).IsMinDominatingSet D₁ ∧ (⟨0, by omega⟩ : Fin (n + 1)) ∉ D₁ ∧
      (∀ x ∈ D, 1 ≤ x.val → x ∈ D₁) ∧ (∀ x ∈ D₁, x.val ≠ 1 → x ∈ D) := by
  by_cases h0 : (⟨0, by omega⟩ : Fin (n + 1)) ∈ D
  · have h1_not : (⟨1, by omega⟩ : Fin (n + 1)) ∉ D := fun h1 ↦ by
      have hdom_er : (pathGraph (n + 1)).IsDominatingSet
          ((D.erase ⟨0, by omega⟩ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
        rw [isDominatingSet_iff]; intro w hw
        simp only [Finset.mem_coe, Finset.mem_erase] at hw
        by_cases hw0 : w = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩,
            (by simp only [Finset.mem_coe, Finset.mem_erase]
                exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, h1⟩),
            (by rw [hw0, pathGraph_adj]; left; rfl)⟩
        · obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet w
            (fun h ↦ hw ⟨hw0, h⟩)
          by_cases hu0 : u = ⟨0, by omega⟩
          · rw [hu0, pathGraph_adj] at hadj
            exact absurd ⟨hw0, (by ext; dsimp only at hadj ⊢; omega : w = ⟨1, by omega⟩) ▸ h1⟩ hw
          · exact ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hu0, hu⟩), hadj⟩
      have := dominationNumber_le_of_isDominatingSet hdom_er
      have := Finset.card_erase_lt_of_mem h0; have := hD.card_eq; omega
    let D₁ := insert (⟨1, by omega⟩ : Fin (n + 1)) (D.erase ⟨0, by omega⟩)
    refine ⟨D₁, ?_, ?_, ?_, ?_⟩
    · rw [isMinDominatingSet_iff]; refine ⟨?_, ?_⟩
      · rw [isDominatingSet_iff]; intro w hw
        simp only [D₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hw
        by_cases hw0 : w = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by simp [D₁], by rw [hw0, pathGraph_adj]; left; rfl⟩
        · obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet w
            (fun h ↦ hw (Or.inr ⟨hw0, h⟩))
          by_cases hu0 : u = ⟨0, by omega⟩
          · rw [hu0, pathGraph_adj] at hadj
            exact absurd (Or.inl (by ext; dsimp only at hadj ⊢; omega : w = ⟨1, by omega⟩)) hw
          · exact ⟨u, Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu0, hu⟩)), hadj⟩
      · have hpos : 0 < D.card := Finset.card_pos.mpr ⟨_, h0⟩
        rw [Finset.card_insert_of_notMem (fun h ↦ h1_not (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem h0, ← hD.card_eq]; omega
    · simp only [D₁, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, fun h _ ↦ h rfl⟩
    · intro x hx hx1
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, hx⟩)
    · intro x hx hx1
      simp only [D₁, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hxD⟩
      · exact absurd rfl hx1
      · exact hxD
  · exact ⟨D, hD, h0, fun _ hx _ ↦ hx, fun _ hx _ ↦ hx⟩

/-- Normalized internal order embedding for any minimum dominating set of `pathGraph (n + 1)`
(`n ≥ 3`, domination number `k + 1`): gives `f : Fin (k + 1) ↪o Fin (n + 1)` with `f 0 = 1`,
`f k = n - 1`, gaps `≤ 3`, and containing all internal vertices of `D`. -/
private lemma pathGraph_minDom_orderEmb {n k : ℕ} (hn : 3 ≤ n)
    {D : Finset (Fin (n + 1))} (hD : (pathGraph (n + 1)).IsMinDominatingSet D)
    (hdom_eq : (pathGraph (n + 1)).dominationNumber = k + 1) :
    ∃ f : Fin (k + 1) ↪o Fin (n + 1),
      (f ⟨0, by omega⟩).val = 1 ∧ (f ⟨k, by omega⟩).val = n - 1 ∧
      (∀ r₁ r₂ : Fin (k + 1), r₁.val ≤ r₂.val →
        (f r₂).val ≤ (f r₁).val + 3 * (r₂.val - r₁.val)) ∧
      (∀ x ∈ D, 1 ≤ x.val → x.val ≤ n - 1 → ∃ r : Fin (k + 1), f r = x) := by
  obtain ⟨D₁, hD₁, h0_not, hD_sub1, _⟩ := exists_zero_notMem_minDom_path (by omega) hD
  let e := pathGraphRevIso (n + 1)
  obtain ⟨D₂, hD₂, h0_not₂, hD₁_sub₂, hD₂_sub₁⟩ :=
    exists_zero_notMem_minDom_path (by omega) ((e.isMinDominatingSet_map_iff D₁).mpr hD₁)
  let D' := D₂.map e.toEquiv.toEmbedding
  have hD' := (e.isMinDominatingSet_map_iff D₂).mpr hD₂
  have h0' : (⟨0, by omega⟩ : Fin (n + 1)) ∉ D' := fun hm ↦ by
    obtain ⟨y, hyD₂, hy0⟩ := Finset.mem_map.mp hm
    have hyn : y.val = n := by
      have := congrArg Fin.val hy0
      simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, pathGraphRevIso_apply_val,
        e] at this
      omega
    obtain ⟨x, hxD₁, hxy⟩ := Finset.mem_map.mp (hD₂_sub₁ y hyD₂ (by omega))
    have := congrArg Fin.val hxy
    simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, pathGraphRevIso_apply_val, e] at this
    exact h0_not ((by ext; dsimp only; omega : x = ⟨0, by omega⟩) ▸ hxD₁)
  have hn' : (⟨n, by omega⟩ : Fin (n + 1)) ∉ D' := fun hm ↦ by
    obtain ⟨y, hyD₂, hyn⟩ := Finset.mem_map.mp hm
    have := congrArg Fin.val hyn
    simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, pathGraphRevIso_apply_val, e] at this
    exact h0_not₂ ((by ext; dsimp only; omega : y = ⟨0, by omega⟩) ▸ hyD₂)
  have h1_mem : (⟨1, by omega⟩ : Fin (n + 1)) ∈ D' := by
    obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff _ _).mp hD'.isDominatingSet ⟨0, by omega⟩ h0'
    rw [pathGraph_adj] at hadj; exact (by ext; dsimp only at hadj ⊢; omega : u = ⟨1, by omega⟩) ▸ hu
  have hnm1_mem : (⟨n - 1, by omega⟩ : Fin (n + 1)) ∈ D' := by
    obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff _ _).mp hD'.isDominatingSet ⟨n, by omega⟩ hn'
    rw [pathGraph_adj] at hadj
    exact (by ext; dsimp only at hadj ⊢; omega : u = ⟨n - 1, by omega⟩) ▸ hu
  have hint : ∀ x ∈ D', 1 ≤ x.val ∧ x.val ≤ n - 1 := fun x hx ↦ by
    have : x.val ≠ 0 := fun h ↦ h0' ((by ext; exact h : x = ⟨0, by omega⟩) ▸ hx)
    have : x.val ≠ n := fun h ↦ hn' ((by ext; exact h : x = ⟨n, by omega⟩) ▸ hx)
    omega
  have hcard : D'.card = k + 1 := hD'.card_eq.trans hdom_eq
  set f := D'.orderEmbOfFin hcard
  have hstep : ∀ r : ℕ, (hr : r < k) → (f ⟨r + 1, by omega⟩).val ≤ (f ⟨r, by omega⟩).val + 3 := by
    intro r hr; by_contra hgt; push Not at hgt
    set w : Fin (n + 1) := ⟨(f ⟨r, by omega⟩).val + 2, by
      have := (f ⟨r + 1, by omega⟩).isLt; omega⟩
    have hno : ∀ x ∈ D', x ≠ w ∧ ¬ (pathGraph (n + 1)).Adj w x := fun x hx ↦ by
      obtain ⟨idx, rfl⟩ : ∃ idx, f idx = x := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hx
      by_cases hle' : idx.val ≤ r
      · have hm : (f idx).val ≤ (f ⟨r, by omega⟩).val :=
          f.monotone (show idx ≤ ⟨r, by omega⟩ from hle')
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [w] at this; omega,
          by rw [pathGraph_adj]; dsimp only [w]; omega⟩
      · have hm : (f ⟨r + 1, by omega⟩).val ≤ (f idx).val :=
          f.monotone (show (⟨r + 1, by omega⟩ : Fin (k + 1)) ≤ idx from by
            change r + 1 ≤ idx.val; omega)
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [w] at this; omega,
          by rw [pathGraph_adj]; dsimp only [w]; omega⟩
    obtain ⟨u, hu, hadj⟩ :=
      (isDominatingSet_iff _ _).mp hD'.isDominatingSet w (fun hw ↦ (hno w hw).1 rfl)
    exact (hno u hu).2 hadj
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have hge := (hint (f ⟨0, by omega⟩) (Finset.orderEmbOfFin_mem D' hcard _)).1
    obtain ⟨idx, hidx⟩ : ∃ idx, f idx = ⟨1, by omega⟩ := by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact h1_mem
    have hle : (f ⟨0, by omega⟩).val ≤ (f idx).val := f.monotone (Fin.zero_le idx)
    rw [hidx] at hle; dsimp only at hle; omega
  · have hle := (hint (f ⟨k, by omega⟩) (Finset.orderEmbOfFin_mem D' hcard _)).2
    obtain ⟨idx, hidx⟩ : ∃ idx, f idx = ⟨n - 1, by omega⟩ := by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hnm1_mem
    have hge : (f idx).val ≤ (f ⟨k, by omega⟩).val :=
      f.monotone (show idx ≤ ⟨k, by omega⟩ from by change idx.val ≤ k; omega)
    rw [hidx] at hge; dsimp only at hge; omega
  · intro r₁ r₂ hle
    have haux : ∀ d : ℕ, (hd : r₁.val + d < k + 1) →
        (f ⟨r₁.val + d, hd⟩).val ≤ (f r₁).val + 3 * d := by
      intro d; induction d with
      | zero => intro hd; have : (⟨r₁.val + 0, hd⟩ : Fin (k + 1)) = r₁ := by ext; simp
                rw [this]; omega
      | succ d ih =>
        intro hd; have h1 := ih (by omega); have h2 := hstep (r₁.val + d) (by omega)
        have : (⟨r₁.val + (d + 1), hd⟩ : Fin (k + 1)) = ⟨(r₁.val + d) + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [this]; omega
    have hfin : (⟨r₁.val + (r₂.val - r₁.val), by omega⟩ : Fin (k + 1)) = r₂ := by
      ext; dsimp only; omega
    simpa [hfin] using haux (r₂.val - r₁.val) (by omega)
  · intro x hx hx1 hxn
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    have hex2 := hD₁_sub₂ (e x) (Finset.mem_map.mpr ⟨x, hD_sub1 x hx hx1, rfl⟩)
      (by simp only [pathGraphRevIso_apply_val, e]; omega)
    exact Finset.mem_map.mpr ⟨e x, hex2, by simp [e]⟩

/-- Every internal vertex subset `I` of `pathGraph (3 * k + 2)` ($k \ge 1$) is contained in some
`admissibleSetD1 k s` ($1 \le s \le k$) iff no element of `I` is `≡ 2 (mod 3)` and every element
`≡ 1 (mod 3)` precedes every element `≡ 0 (mod 3)` (Section 3.1, line 505). -/
theorem exists_admissibleSetD1_superset_iff {k : ℕ} (hk : 1 ≤ k)
    {I : Finset (Fin (3 * k + 2))} (hI : ∀ i ∈ I, 1 ≤ i.val ∧ i.val ≤ 3 * k) :
    (∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ I ⊆ admissibleSetD1 k s) ↔
      (∀ i ∈ I, i.val % 3 ≠ 2) ∧
        (∀ i ∈ I, ∀ j ∈ I, i.val % 3 = 1 → j.val % 3 = 0 → i.val < j.val) := by
  constructor
  · rintro ⟨s, _, _, hsub⟩
    exact ⟨fun i hi ↦ by have := (mem_admissibleSetD1 k s i).mp (hsub hi); omega,
      fun i hi j hj hi1 hj0 ↦ by
        have := (mem_admissibleSetD1 k s i).mp (hsub hi)
        have := (mem_admissibleSetD1 k s j).mp (hsub hj); omega⟩
  · rintro ⟨hno2, hord⟩
    set I₁ := I.filter fun i : Fin (3 * k + 2) ↦ i.val % 3 = 1
    by_cases hne : I₁.Nonempty
    · obtain ⟨m, hmI1, hm_max⟩ := I₁.exists_max_image Fin.val hne
      have hmI := (Finset.mem_filter.mp hmI1).1; have hm_m := (Finset.mem_filter.mp hmI1).2
      have := hI m hmI
      refine ⟨m.val / 3 + 1, by omega, by omega, fun i hi ↦ ?_⟩
      rw [mem_admissibleSetD1]; have := hI i hi; have := hno2 i hi
      by_cases hi1 : i.val % 3 = 1
      · left; have := hm_max i (Finset.mem_filter.mpr ⟨hi, hi1⟩); omega
      · right; have := hord m hmI i hi hm_m (by omega); omega
    · refine ⟨1, le_rfl, hk, fun i hi ↦ ?_⟩
      rw [mem_admissibleSetD1]; have := hI i hi; have := hno2 i hi
      have : i.val % 3 ≠ 1 := fun h1 ↦ hne ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩⟩
      right; omega

/-- For $d = 3k + 1$ ($k \ge 1$), an internal vertex set `I` of $P_{3k+2}$ is contained in some
minimum dominating set of $P_{3k+2}$ iff it is contained in some `admissibleSetD1 k s`
($1 \le s \le k$). -/
theorem exists_isMinDominatingSet_superset_d1_iff {k : ℕ} (hk : 1 ≤ k)
    {I : Finset (Fin (3 * k + 2))} (hI : ∀ i ∈ I, 1 ≤ i.val ∧ i.val ≤ 3 * k) :
    (∃ D : Finset (Fin (3 * k + 2)), (pathGraph (3 * k + 2)).IsMinDominatingSet D ∧ I ⊆ D) ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ I ⊆ admissibleSetD1 k s := by
  refine ⟨?_, fun ⟨s, hs1, hsk, hsub⟩ ↦
    ⟨admissibleSetD1 k s, isMinDominatingSet_admissibleSetD1 hs1 hsk, hsub⟩⟩
  rintro ⟨D, hD, hID⟩
  obtain ⟨f, hf0, hfk, hdiff, hidx⟩ := pathGraph_minDom_orderEmb (n := 3 * k + 1) (k := k)
    (by omega) hD (by rw [dominationNumber_pathGraph]; omega)
  have hbd : ∀ r : Fin (k + 1), 3 * r.val ≤ (f r).val ∧ (f r).val ≤ 1 + 3 * r.val := fun r ↦ by
    have := hdiff ⟨0, by omega⟩ r (by simp)
    have := hdiff r ⟨k, by omega⟩ (by dsimp only; omega); omega
  rw [exists_admissibleSetD1_superset_iff hk hI]
  refine ⟨fun i hi ↦ by
      obtain ⟨r, hr⟩ := hidx i (hID hi) (hI i hi).1 (by have := (hI i hi).2; omega)
      have := hbd r; rw [← hr]; omega,
    fun i hi j hj hi1 hj0 ↦ ?_⟩
  obtain ⟨r₁, hr₁⟩ := hidx i (hID hi) (hI i hi).1 (by have := (hI i hi).2; omega)
  obtain ⟨r₂, hr₂⟩ := hidx j (hID hj) (hI j hj).1 (by have := (hI j hj).2; omega)
  have := hbd r₁; have := hbd r₂
  by_contra hge; push Not at hge
  have hr_le : r₂.val ≤ r₁.val := by
    by_contra hlt; push Not at hlt
    have := f.strictMono (show r₁ < r₂ from hlt); rw [hr₁, hr₂] at this; omega
  have := hdiff r₂ r₁ hr_le; rw [hr₁, hr₂] at *; omega

/-- On a minimum dominating set `D` of $P_{3k+1}$ ($k \ge 1$), `modThreeLabel` is nondecreasing on
the internal vertices of `D` (Section 3.2, lines 595–599). -/
theorem modThreeLabel_mono_of_isMinDominatingSet_d0 {k : ℕ} (hk : 1 ≤ k)
    {D : Finset (Fin (3 * k + 1))} (hD : (pathGraph (3 * k + 1)).IsMinDominatingSet D)
    {i j : Fin (3 * k + 1)} (hi : i ∈ D) (hj : j ∈ D)
    (hi_int : 1 ≤ i.val ∧ i.val ≤ 3 * k - 1) (hj_int : 1 ≤ j.val ∧ j.val ≤ 3 * k - 1)
    (hij : i.val < j.val) :
    modThreeLabel i.val ≤ modThreeLabel j.val := by
  obtain ⟨f, hf0, hfk, hdiff, hidx⟩ := pathGraph_minDom_orderEmb (n := 3 * k) (k := k)
    (by omega) hD (by rw [dominationNumber_pathGraph]; omega)
  have hbd : ∀ r : Fin (k + 1),
      (f r).val ≤ 1 + 3 * r.val ∧ 1 + 3 * r.val ≤ (f r).val + 2 := fun r ↦ by
    have := hdiff ⟨0, by omega⟩ r (by simp)
    have := hdiff r ⟨k, by omega⟩ (by dsimp only; omega); omega
  have hlab : ∀ r : Fin (k + 1), modThreeLabel (f r).val = 1 + 3 * r.val - (f r).val :=
    fun r ↦ by have := hbd r; rw [modThreeLabel_def]; split_ifs <;> omega
  obtain ⟨r₁, hr₁⟩ := hidx i hi hi_int.1 hi_int.2
  obtain ⟨r₂, hr₂⟩ := hidx j hj hj_int.1 hj_int.2
  have hr_le : r₁.val ≤ r₂.val := by
    by_contra hgt; push Not at hgt
    have := f.strictMono (show r₂ < r₁ from hgt); rw [hr₁, hr₂] at this; omega
  rw [← hr₁, ← hr₂, hlab r₁, hlab r₂]
  have := hdiff r₁ r₂ hr_le; have := hbd r₁; have := hbd r₂; omega

/-- For $d = 3k$ ($k \ge 1$), an internal vertex subset `I` of $P_{3k+1}$ is contained in some
minimum dominating set of $P_{3k+1}$ iff `modThreeLabel` is monotone nondecreasing on `I`
(Section 3.2, lines 594–600). -/
theorem exists_isMinDominatingSet_superset_d0_iff {k : ℕ} (hk : 1 ≤ k)
    {I : Finset (Fin (3 * k + 1))} (hI : ∀ i ∈ I, 1 ≤ i.val ∧ i.val ≤ 3 * k - 1) :
    (∃ D : Finset (Fin (3 * k + 1)), (pathGraph (3 * k + 1)).IsMinDominatingSet D ∧ I ⊆ D) ↔
      ∀ i ∈ I, ∀ j ∈ I, i.val < j.val → modThreeLabel i.val ≤ modThreeLabel j.val := by
  refine ⟨fun ⟨D, hD, hsub⟩ i hi j hj hij ↦
    modThreeLabel_mono_of_isMinDominatingSet_d0 hk hD (hsub hi) (hsub hj) (hI i hi) (hI j hj) hij,
    fun hmono ↦ ?_⟩
  set I₀ := I.filter fun i : Fin (3 * k + 1) ↦ i.val % 3 = 1
  set I₁ := I.filter fun i : Fin (3 * k + 1) ↦ i.val % 3 = 0
  by_cases hI1 : I₁.Nonempty
  · obtain ⟨m₁, hm₁, hm₁_min⟩ := I₁.exists_min_image Fin.val hI1
    obtain ⟨M₁, hM₁, hM₁_max⟩ := I₁.exists_max_image Fin.val hI1
    have hm₁I := (Finset.mem_filter.mp hm₁).1; have hm₁_m := (Finset.mem_filter.mp hm₁).2
    have hM₁I := (Finset.mem_filter.mp hM₁).1; have hM₁_m := (Finset.mem_filter.mp hM₁).2
    have := hI m₁ hm₁I; have := hI M₁ hM₁I; have := hm₁_min M₁ hM₁
    refine ⟨admissibleSetD0Gap2 k (m₁.val / 3) (M₁.val / 3),
      isMinDominatingSet_admissibleSetD0Gap2 (by omega) (by omega) (by omega), fun i hi ↦ ?_⟩
    rw [mem_admissibleSetD0Gap2]; have := hI i hi
    by_cases hi1 : i.val % 3 = 1
    · left; by_contra hge
      have hl := hmono m₁ hm₁I i hi (by omega)
      rw [(modThreeLabel_eq_one_iff m₁.val).mpr hm₁_m,
        (modThreeLabel_eq_zero_iff i.val).mpr hi1] at hl; omega
    · by_cases hi0 : i.val % 3 = 0
      · right; left
        have := hm₁_min i (Finset.mem_filter.mpr ⟨hi, hi0⟩)
        have := hM₁_max i (Finset.mem_filter.mpr ⟨hi, hi0⟩); omega
      · right; right; by_contra hle
        have hl := hmono i hi M₁ hM₁I (by omega)
        rw [(modThreeLabel_eq_two_iff i.val).mpr (by omega),
          (modThreeLabel_eq_one_iff M₁.val).mpr hM₁_m] at hl; omega
  · by_cases hI0 : I₀.Nonempty
    · obtain ⟨m₀, hm₀, hm₀_max⟩ := I₀.exists_max_image Fin.val hI0
      have hm₀I := (Finset.mem_filter.mp hm₀).1; have hm₀_m := (Finset.mem_filter.mp hm₀).2
      have := hI m₀ hm₀I
      refine ⟨admissibleSetD0Gap1 k (m₀.val / 3 + 1),
        isMinDominatingSet_admissibleSetD0Gap1 (by omega) (by omega), fun i hi ↦ ?_⟩
      rw [mem_admissibleSetD0Gap1]; have := hI i hi
      have : i.val % 3 ≠ 0 := fun h0 ↦ hI1 ⟨i, Finset.mem_filter.mpr ⟨hi, h0⟩⟩
      by_cases hi1 : i.val % 3 = 1
      · left; have := hm₀_max i (Finset.mem_filter.mpr ⟨hi, hi1⟩); omega
      · right; by_contra hle
        have hl := hmono i hi m₀ hm₀I (by omega)
        rw [(modThreeLabel_eq_two_iff i.val).mpr (by omega),
          (modThreeLabel_eq_zero_iff m₀.val).mpr hm₀_m] at hl; omega
    · refine ⟨admissibleSetD0Gap1 k 1, isMinDominatingSet_admissibleSetD0Gap1 le_rfl hk,
        fun i hi ↦ ?_⟩
      rw [mem_admissibleSetD0Gap1]; have := hI i hi
      have : i.val % 3 ≠ 0 := fun h0 ↦ hI1 ⟨i, Finset.mem_filter.mpr ⟨hi, h0⟩⟩
      have : i.val % 3 ≠ 1 := fun h1 ↦ hI0 ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩⟩
      right; omega

/-! ### 3. Distance-`≤ 2` Structural Decomposition and Subtree Pendant Restoration -/

private lemma isTree_path_length_eq_dist {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u v : U} {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.toPath.1 = p := (hT.existsUnique_path u v).unique q.toPath.2 hp
  have hsub : q.toPath.1.support.toFinset ⊆ q.support.toFinset := fun x hx ↦ by
    rw [List.mem_toFinset] at hx ⊢; exact Walk.support_toPath_subset_support q hx
  have hlen_supp : q.toPath.1.support.length ≤ q.support.length :=
    (List.toFinset_card_of_nodup q.toPath.2.support_nodup).symm.trans_le
      ((Finset.card_le_card hsub).trans (List.toFinset_card_le _))
  have h1 : p.length ≤ q.length := by
    rw [← hqp]; have := Walk.length_support q.toPath.1; have := Walk.length_support q; omega
  have h2 := T.dist_le p; omega

private lemma walk_cons_of_ne {U : Type*} {G : SimpleGraph U} {a b : U}
    (hab : a ≠ b) (p : G.Walk a b) :
    ∃ (c : U) (h : G.Adj a c) (q : G.Walk c b), p = Walk.cons h q := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h q => exact ⟨_, h, q, rfl⟩

private lemma exists_prefix_getVert {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (p : G.Walk u v), p.IsPath → ∀ {j : ℕ}, j ≤ p.length →
      ∃ q : G.Walk u (p.getVert j), q.IsPath ∧ q.length = j ∧ ∀ z ∈ q.support, z ∈ p.support
  | _, _, .nil, _, j, hj => by
    have : j = 0 := by simpa using hj
    subst this; exact ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by simpa using hz⟩
  | u, _, .cons hadj p', hp, j, hj => by
    cases j with
    | zero => exact ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
                rcases List.mem_singleton.mp hz with rfl; exact Walk.start_mem_support _⟩
    | succ j' =>
      obtain ⟨q', h1, h2, h3⟩ := exists_prefix_getVert p' hp.of_cons (j := j')
        (by simp only [Walk.length_cons] at hj; omega)
      have hu_not := ((Walk.cons_isPath_iff hadj p').mp hp).2
      refine ⟨Walk.cons hadj q', Walk.IsPath.cons h1 (fun h ↦ hu_not (h3 u h)),
        by simp [Walk.length_cons, h2], fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (h3 z hz')

private lemma exists_subpath_getVert_le {U : Type*} {G : SimpleGraph U} :
    ∀ {u v : U} (p : G.Walk u v), p.IsPath → ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert j),
        q.IsPath ∧ q.length = j - i ∧ ∀ z ∈ q.support, z ∈ p.support
  | _, _, .nil, _, i, j, hij, hj => by
    have h1 : i = 0 := by simpa using hij.trans hj
    have h2 : j = 0 := by simpa using hj
    subst h1; subst h2; exact ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by simpa using hz⟩
  | u, _, .cons hadj p', hp, i, j, hij, hj => by
    cases i with
    | zero =>
      obtain ⟨q, h1, h2, h3⟩ := exists_prefix_getVert (Walk.cons hadj p') hp hj
      exact ⟨q.copy (Walk.getVert_zero _).symm rfl, by simpa using h1,
        by simp [h2], fun z hz ↦ h3 z (by simpa using hz)⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        obtain ⟨q, h1, h2, h3⟩ := exists_subpath_getVert_le p' hp.of_cons (i := i') (j := j')
          (by omega) (by simp only [Walk.length_cons] at hj; omega)
        exact ⟨q.copy (Walk.getVert_cons_succ p' hadj).symm (Walk.getVert_cons_succ p' hadj).symm,
          by simpa using h1, by simp [h2],
          fun z hz ↦ List.mem_cons_of_mem u (h3 z (by simpa using hz))⟩

private lemma exists_subpath_getVert {U : Type*} {G : SimpleGraph U} {u v : U}
    (p : G.Walk u v) (hp : p.IsPath) (i j : Fin (p.length + 1)) :
    ∃ q : G.Walk (p.getVert i.val) (p.getVert j.val),
      q.IsPath ∧ q.length = (i.val - j.val) + (j.val - i.val) ∧
      ∀ z ∈ q.support, z ∈ p.support := by
  by_cases hij : i.val ≤ j.val
  · obtain ⟨q, h1, h2, h3⟩ := exists_subpath_getVert_le p hp (i := i.val) (j :=
    j.val) hij (by omega)
    exact ⟨q, h1, by omega, h3⟩
  · obtain ⟨q, h1, h2, h3⟩ :=
      exists_subpath_getVert_le p hp (i := j.val) (j := i.val) (by omega) (by omega)
    exact ⟨q.reverse, h1.reverse, by rw [Walk.length_reverse, h2]; omega,
      fun z hz ↦ h3 z (by simpa using hz)⟩

/-- Along any path `P` in a tree `T`, the graph distance between `P.getVert i` and `P.getVert j`
equals `|i - j|` (written `(i - j) + (j - i)` in `ℕ`). -/
theorem dist_getVert_eq_absDiff {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) (i j : Fin (P.length + 1)) :
    T.dist (P.getVert i.val) (P.getVert j.val) = (i.val - j.val) + (j.val - i.val) := by
  obtain ⟨q, h1, h2, _⟩ := exists_subpath_getVert P hP i j
  rw [← isTree_path_length_eq_dist hT h1, h2]

/-- Along any path `P` in a tree `T`, `P.getVert` is an induced embedding of
`pathGraph (P.length + 1)`. -/
theorem adj_getVert_iff_pathGraph {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) (i j : Fin (P.length + 1)) :
    T.Adj (P.getVert i.val) (P.getVert j.val) ↔ (pathGraph (P.length + 1)).Adj i j := by
  rw [← T.dist_eq_one_iff_adj, dist_getVert_eq_absDiff hT hP i j, pathGraph_adj]; omega

/-- Along any path `P` in a tree `T`, `P.getVert` is injective on `Fin (P.length + 1)`. -/
theorem getVert_injective_of_isTree {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) :
    Function.Injective (fun i : Fin (P.length + 1) ↦ P.getVert i.val) := by
  intro i j heq; dsimp only at heq
  have hd := dist_getVert_eq_absDiff hT hP i j; rw [heq, T.dist_self] at hd; ext; omega

/-- Every vertex in `P.support` equals `P.getVert i.val` for some `i : Fin (P.length + 1)`. -/
theorem mem_support_iff_exists_getVert {U : Type*} {G : SimpleGraph U} {u₀ v₀ : U}
    (P : G.Walk u₀ v₀) (x : U) :
    x ∈ P.support ↔ ∃ i : Fin (P.length + 1), P.getVert i.val = x := by
  rw [Walk.mem_support_iff_exists_getVert]
  exact ⟨fun ⟨i, hix, hi⟩ ↦ ⟨⟨i, by omega⟩, hix⟩, fun ⟨i, hix⟩ ↦ ⟨i.val, hix, by omega⟩⟩

private lemma walk_not_mem_support_tail_start {U : Type*} {G : SimpleGraph U} {a b : U}
    (q : G.Walk a b) (hq : q.IsPath) : a ∉ q.support.tail := by
  cases q with
  | nil => simp
  | cons hadj q' => simpa [Walk.support_cons] using ((Walk.cons_isPath_iff hadj q').mp hq).2

/-- Every vertex `w` in a tree `T` has a unique closest projection `P.getVert i` on a path `P`,
satisfying `T.dist w (P.getVert j) = T.dist w (P.getVert i) + |i - j|` for all `j`. -/
theorem existsUnique_proj_on_path {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) (w : U) :
    ∃! i : Fin (P.length + 1),
      ∀ j : Fin (P.length + 1),
        T.dist w (P.getVert j.val) =
          T.dist w (P.getVert i.val) + ((i.val - j.val) + (j.val - i.val)) := by
  classical
  obtain ⟨i, _, hi_min⟩ :=
    (Finset.univ : Finset (Fin (P.length + 1))).exists_min_image
      (fun m ↦ T.dist w (P.getVert m.val)) ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j ↦ ?_, fun i' hi' ↦ by
    have := hi' i; have := hi_min i' (Finset.mem_univ i'); ext; omega⟩
  obtain ⟨pw, hpw_path, _⟩ := hT.existsUnique_path w (P.getVert i.val)
  have hpw_len := isTree_path_length_eq_dist hT hpw_path
  have hpw_inter : ∀ z ∈ pw.support, z ∈ P.support → z = P.getVert i.val := fun z hz_pw hz_P ↦ by
    by_contra hne_z
    obtain ⟨m, rfl⟩ := (mem_support_iff_exists_getVert P z).mp hz_P
    have htake : (pw.takeUntil (P.getVert m.val) hz_pw).length +
        (pw.dropUntil (P.getVert m.val) hz_pw).length = pw.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hpos : 0 < (pw.dropUntil (P.getVert m.val) hz_pw).length := by
      by_contra h0
      exact hne_z (Walk.eq_of_length_eq_zero (by omega :
        (pw.dropUntil (P.getVert m.val) hz_pw).length = 0))
    have := T.dist_le (pw.takeUntil (P.getVert m.val) hz_pw)
    have := hi_min m (Finset.mem_univ m); omega
  obtain ⟨q, hq_path, hq_len, hq_supp⟩ := exists_subpath_getVert P hP i j
  have happ : (pw.append q).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    exact ⟨hpw_path.support_nodup, hq_path.support_nodup.tail, fun z hz1 z' hz2 hzz ↦ by
      subst hzz; exact walk_not_mem_support_tail_start q hq_path
        (hpw_inter z hz1 (hq_supp z (List.mem_of_mem_tail hz2)) ▸ hz2)⟩
  have hlen := isTree_path_length_eq_dist hT happ
  rw [Walk.length_append, hpw_len, hq_len] at hlen; exact hlen.symm

private lemma proj_of_adj_path {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) {w : U} (hw : w ∉ P.support)
    {i : Fin (P.length + 1)} (hadj : T.Adj w (P.getVert i.val)) :
    ∀ j : Fin (P.length + 1),
      T.dist w (P.getVert j.val) = 1 + ((i.val - j.val) + (j.val - i.val)) := by
  obtain ⟨i₀, hi₀, _⟩ := existsUnique_proj_on_path hT hP w
  have hd_i := T.dist_eq_one_iff_adj.mpr hadj
  have hd_pos : 1 ≤ T.dist w (P.getVert i₀.val) := by
    by_contra hlt; have h0 : T.dist w (P.getVert i₀.val) = 0 := by omega
    exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support P i₀.val)
  have := hi₀ i; have hi_eq : i₀ = i := by ext; omega
  subst hi_eq; intro j; rw [hi₀ j, hd_i]

private lemma not_adj_of_both_adj_path {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) {w₁ w₂ : U}
    (hw₁ : w₁ ∉ P.support) (hw₂ : w₂ ∉ P.support)
    {i₁ i₂ : Fin (P.length + 1)} (h1 : T.Adj w₁ (P.getVert i₁.val))
    (h2 : T.Adj w₂ (P.getVert i₂.val)) : ¬ T.Adj w₁ w₂ := fun h12 ↦ by
  obtain ⟨q, hq_path, _, hq_supp⟩ := exists_subpath_getVert P hP i₁ i₂
  have hp_long : (Walk.cons h1 (q.append (Walk.cons h2.symm .nil))).IsPath := by
    rw [Walk.cons_isPath_iff]; refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil]
      simp only [List.tail_cons, List.nodup_append, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, ne_eq, true_and]
      exact ⟨hq_path.support_nodup, fun z hz _ hz2 heq ↦ by
        subst hz2; subst heq; exact hw₂ (hq_supp z hz)⟩
    · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_append, List.mem_singleton]
      push Not; exact ⟨fun h ↦ hw₁ (hq_supp w₁ h), h12.ne⟩
  have hp_short : (Walk.cons h12 .nil).IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [h12.ne]⟩
  have hlen := congrArg Walk.length ((hT.existsUnique_path w₁ w₂).unique hp_long hp_short)
  simp only [Walk.length_cons, Walk.length_append, Walk.length_nil] at hlen; omega

/-- In a finite tree `T`, no vertex outside a diametral path `P` is adjacent to either endpoint
`v₀` or `v_d` of `P`. -/
theorem no_outside_adj_endpoints_of_diametralPath {U : Type*} [Finite U] {T : SimpleGraph U}
    (hT : T.IsTree) {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : IsDiametralPath T P)
    {w : U} (hw : w ∉ P.support) :
    ¬ T.Adj w (P.getVert 0) ∧ ¬ T.Adj w (P.getVert P.length) := by
  have : Nonempty U := ⟨u₀⟩
  have hed : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨hP_path, hP_len, _⟩ := (isDiametralPath_iff T P).mp hP
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · have hd := proj_of_adj_path hT hP_path hw (i := ⟨0, Nat.succ_pos _⟩) hadj
      ⟨P.length, Nat.lt_succ_self _⟩
    have := T.dist_le_diam hed (u := w) (v := P.getVert P.length); dsimp only at hd; omega
  · have hd := proj_of_adj_path hT hP_path hw (i := ⟨P.length, Nat.lt_succ_self _⟩) hadj
      ⟨0, Nat.succ_pos _⟩
    have := T.dist_le_diam hed (u := w) (v := P.getVert 0); dsimp only at hd; omega

private lemma proj_of_dist_two_path {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) {w u : U}
    (hw : w ∉ P.support) (hu : u ∉ P.support)
    (hwu : T.Adj w u) {i : Fin (P.length + 1)} (hui : T.Adj u (P.getVert i.val)) :
    ∀ j : Fin (P.length + 1),
      T.dist w (P.getVert j.val) = 2 + ((i.val - j.val) + (j.val - i.val)) := by
  obtain ⟨i₀, hi₀, _⟩ := existsUnique_proj_on_path hT hP w
  have hd_ge2 : 2 ≤ T.dist w (P.getVert i₀.val) := by
    by_contra hlt
    rcases (by omega : T.dist w (P.getVert i₀.val) = 0 ∨ T.dist w (P.getVert i₀.val) = 1) with
      h0 | h1
    · exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support P i₀.val)
    · exact not_adj_of_both_adj_path hT hP hw hu (T.dist_eq_one_iff_adj.mp h1) hui hwu
  have hd_le2 : T.dist w (P.getVert i.val) ≤ 2 := T.dist_le (Walk.cons hwu (Walk.cons hui .nil))
  have := hi₀ i; have hi_eq : i₀ = i := by ext; omega
  subst hi_eq; intro j; rw [hi₀ j]; omega

/-- In a finite tree `T` with diametral path `P`, no vertex outside `P` is at distance `2` from
`v₀`, `v₁`, `v_{d-1}`, or `v_d`. -/
theorem no_dist_two_at_one_or_pred_diam_of_diametralPath {U : Type*} [Finite U] {T : SimpleGraph U}
    (hT : T.IsTree) {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : IsDiametralPath T P)
    {w u : U} (hw : w ∉ P.support) (hu : u ∉ P.support)
    (hwu : T.Adj w u) {i : Fin (P.length + 1)} (hui : T.Adj u (P.getVert i.val)) :
    2 ≤ i.val ∧ i.val + 2 ≤ P.length := by
  have : Nonempty U := ⟨u₀⟩
  have hed : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨hP_path, hP_len, _⟩ := (isDiametralPath_iff T P).mp hP
  have hproj := proj_of_dist_two_path hT hP_path hw hu hwu hui
  have h0 := hproj ⟨0, Nat.succ_pos _⟩; have hd := hproj ⟨P.length, Nat.lt_succ_self _⟩
  have := T.dist_le_diam hed (u := w) (v := P.getVert 0)
  have := T.dist_le_diam hed (u := w) (v := P.getVert P.length)
  dsimp only at h0 hd; omega

/-- Under `HasMaxDistFromPathTwo T P`, every vertex `w ∉ P.support` at distance `2` from `P`
has `u` as its unique neighbor in `T`, hence is a pendant vertex (`IsPendant T w`). -/
theorem isPendant_of_dist_two_from_path {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath)
    (hdist : HasMaxDistFromPathTwo T P) {w u : V} (hw : w ∉ P.support) (hu : u ∉ P.support)
    (hwu : T.Adj w u) {i : Fin (P.length + 1)} (hui : T.Adj u (P.getVert i.val)) :
    IsPendant T w := by
  classical
  have hproj_w := proj_of_dist_two_path hT hP hw hu hwu hui
  rw [isPendant_iff, ← card_neighborFinset_eq_degree]
  suffices hnb : T.neighborFinset w = {u} by rw [hnb, Finset.card_singleton]
  ext z; simp only [mem_neighborFinset, Finset.mem_singleton]
  refine ⟨fun hwz ↦ ?_, fun h ↦ h ▸ hwu⟩
  by_contra hzu
  have hzP : z ∉ P.support := fun hzp ↦ by
    obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert P z).mp hzp
    have := T.dist_eq_one_iff_adj.mpr hwz; have := hproj_w j; omega
  have hwi : w ≠ P.getVert i.val := fun h ↦ hw (h ▸ Walk.getVert_mem_support P i.val)
  have hzi : z ≠ P.getVert i.val := fun h ↦ hzP (h ▸ Walk.getVert_mem_support P i.val)
  have hp3 : (Walk.cons hwz.symm (Walk.cons hwu (Walk.cons hui .nil))).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    exact ⟨⟨⟨Walk.IsPath.nil, by simp [hui.ne]⟩, by simp [hwu.ne, hwi]⟩,
      by simp [hwz.ne', hzu, hzi]⟩
  obtain ⟨x, hxP, hzx⟩ := (hasMaxDistFromPathTwo_iff T P).mp hdist z
  obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert P x).mp hxP
  obtain ⟨q, hq_path, _, hq_supp⟩ := exists_subpath_getVert P hP i j
  have happ : ((Walk.cons hwz.symm (Walk.cons hwu (Walk.cons hui .nil))).append q).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp3.support_nodup, hq_path.support_nodup.tail, fun y hy1 _ hy2 hyy ↦ ?_⟩
    subst hyy; have hyP := hq_supp y (List.mem_of_mem_tail hy2)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy1
    rcases hy1 with rfl | rfl | rfl | rfl
    · exact hzP hyP
    · exact hw hyP
    · exact hu hyP
    · exact walk_not_mem_support_tail_start q hq_path hy2
  have hlen := isTree_path_length_eq_dist hT happ
  rw [Walk.length_append] at hlen; simp only [Walk.length_cons, Walk.length_nil] at hlen; omega

/-- Structural dichotomy for vertices outside `P` under `HasMaxDistFromPathTwo T P`
(Section 3, lines 385–387). -/
theorem outside_vertex_dichotomy_of_hasMaxDistFromPathTwo {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀}
    (hP : IsDiametralPath T P) (hdist : HasMaxDistFromPathTwo T P)
    {w : V} (hw : w ∉ P.support) :
    (∃! i : Fin (P.length + 1), T.Adj w (P.getVert i.val)) ∨
      (IsPendant T w ∧ ∃ u : V, u ∉ P.support ∧ T.Adj w u ∧
        ∃! i : Fin (P.length + 1), T.Adj u (P.getVert i.val)) := by
  have hP_path := ((isDiametralPath_iff T P).mp hP).1
  obtain ⟨i, hi, _⟩ := existsUnique_proj_on_path hT hP_path w
  obtain ⟨x, hxP, hwx⟩ := (hasMaxDistFromPathTwo_iff T P).mp hdist w
  obtain ⟨j, rfl⟩ := (mem_support_iff_exists_getVert P x).mp hxP
  have hle2 : T.dist w (P.getVert i.val) ≤ 2 := by have := hi j; omega
  have hge1 : 1 ≤ T.dist w (P.getVert i.val) := by
    by_contra hlt; have h0 : T.dist w (P.getVert i.val) = 0 := by omega
    exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support P i.val)
  rcases (by omega : T.dist w (P.getVert i.val) = 1 ∨ T.dist w (P.getVert i.val) = 2) with h1 | h2
  · exact Or.inl ⟨i, T.dist_eq_one_iff_adj.mp h1, fun j' hj' ↦ by
      have := T.dist_eq_one_iff_adj.mpr hj'; have := hi j'; ext; omega⟩
  · right
    obtain ⟨pw, hpw_path, _⟩ := hT.existsUnique_path w (P.getVert i.val)
    have hpw_len : pw.length = 2 := (isTree_path_length_eq_dist hT hpw_path).trans h2
    cases pw with
    | nil => simp at hpw_len
    | @cons _ u _ hwu pw1 =>
      cases pw1 with
      | nil => simp at hpw_len
      | cons hui pw2 =>
        cases pw2 with
        | nil =>
          have huP : u ∉ P.support := fun hup ↦ by
            obtain ⟨m, rfl⟩ := (mem_support_iff_exists_getVert P u).mp hup
            have := T.dist_eq_one_iff_adj.mpr hwu; have := hi m; omega
          exact ⟨isPendant_of_dist_two_from_path hT hP_path hdist hw huP hwu hui,
            u, huP, hwu, i, hui, fun j' hj' ↦ by
              have := proj_of_adj_path hT hP_path huP hui j'
              have := T.dist_eq_one_iff_adj.mpr hj'; ext; omega⟩
        | cons _ _ => simp at hpw_len

private lemma isPendant_neighborFinset_eq_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x u : V}
    (hx : IsPendant G x) (hxu : G.Adj x u) : G.neighborFinset x = {u} := by
  have hcard : (G.neighborFinset x).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (isPendant_iff G x).mp hx
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hmem : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hxu
  rw [hy, Finset.mem_singleton] at hmem
  rw [hy, hmem]

private lemma isPendant_existsUnique_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} (hx : IsPendant G x) :
    ∃! u : V, G.Adj x u :=
  SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ((isPendant_iff G x).mp hx)

/-- Every connected component of `T - V(P)` is a star whose center is adjacent in `T` to a unique
vertex of `P` (Section 3, lines 385–387). -/
theorem component_outside_path_is_star {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀}
    (hP : IsDiametralPath T P) (hdist : HasMaxDistFromPathTwo T P)
    (C : (T.induce {w : V | w ∉ P.support}).ConnectedComponent) :
    ∃ c : C.supp,
      (T.induce {w : V | w ∉ P.support}).induce C.supp = starGraph c ∧
        ∃! i : Fin (P.length + 1), T.Adj c.1.1 (P.getVert i.val) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hP_path := ((isDiametralPath_iff T P).mp hP).1
  obtain ⟨v₀_out, hv₀_eq⟩ := C.exists_rep
  have hcenter : ∃ c : C.supp, ∃! i : Fin (P.length + 1), T.Adj c.1.1 (P.getVert i.val) := by
    rcases outside_vertex_dichotomy_of_hasMaxDistFromPathTwo hT hP hdist v₀_out.2 with
      h1 | ⟨_, u, huP, hvu, hu1⟩
    · exact ⟨⟨v₀_out, hv₀_eq⟩, h1⟩
    · have hreach : (T.induce {w : V | w ∉ P.support}).Reachable v₀_out ⟨u, huP⟩ :=
      Adj.reachable hvu
      exact ⟨⟨⟨u, huP⟩, (ConnectedComponent.eq.mpr hreach.symm).trans hv₀_eq⟩, hu1⟩
  obtain ⟨c, ic, hic_adj, hic_u⟩ := hcenter
  have hreach_adj : ∀ x : C.supp, x ≠ c → (T.induce {w : V | w ∉ P.support}).Adj c.1 x.1 := by
    intro x hxc
    obtain ⟨q⟩ : (T.induce {w : V | w ∉ P.support}).Reachable c.1 x.1 := by
      rw [← ConnectedComponent.eq, c.2, x.2]
    obtain ⟨w, hcw, q1, hq_eq⟩ := walk_cons_of_ne (fun h ↦ hxc (Subtype.ext h.symm)) q.toPath.1
    have hw_pend := isPendant_of_dist_two_from_path hT hP_path hdist w.2 c.1.2 hcw.symm hic_adj
    cases q1 with
    | nil => exact hcw
    | @cons _ z _ hwz q2 =>
      exfalso
      have hz_mem : z.1 ∈ T.neighborFinset w.1 := (mem_neighborFinset T w.1 z.1).mpr hwz
      rw [isPendant_neighborFinset_eq_singleton hw_pend hcw.symm, Finset.mem_singleton] at hz_mem
      have hnodup := q.toPath.2.support_nodup; rw [hq_eq] at hnodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
      exact hnodup.1 (Or.inr ((Subtype.ext hz_mem : z = c.1) ▸ Walk.start_mem_support q2))
  refine ⟨c, ?_, ⟨ic, hic_adj, hic_u⟩⟩
  ext x y; simp only [comap_adj, starGraph_adj]
  constructor
  · intro hxy
    refine ⟨fun h ↦ T.ne_of_adj hxy (congrArg (fun a : C.supp ↦ a.1.1) h), ?_⟩
    by_contra hnot; push Not at hnot
    have hx_adj : T.Adj c.1.1 x.1.1 := hreach_adj x hnot.1
    have hx_pend := isPendant_of_dist_two_from_path hT hP_path hdist x.1.2 c.1.2 hx_adj.symm hic_adj
    have hy_mem : y.1.1 ∈ T.neighborFinset x.1.1 := (mem_neighborFinset T x.1.1 y.1.1).mpr hxy
    rw [isPendant_neighborFinset_eq_singleton hx_pend hx_adj.symm, Finset.mem_singleton] at hy_mem
    exact hnot.2 (Subtype.ext (Subtype.ext hy_mem))
  · rintro ⟨hne, rfl | rfl⟩
    · exact hreach_adj y hne.symm
    · exact (hreach_adj x hne).symm

/-- If `T` is a finite tree and `S` is a proper nonempty vertex subset inducing a connected
subtree of `T`, then there exists a pendant vertex `l ∉ S` of `T`. -/
theorem exists_isPendant_not_mem_of_ssubset_subtree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {S : Set V} (hS_ne : S.Nonempty) (hS_conn : (T.induce S).Connected)
    (hS_ne_univ : S ≠ Set.univ) :
    ∃ l : V, l ∉ S ∧ IsPendant T l := by
  classical
  obtain ⟨o, hoS⟩ := hS_ne
  have hA_ne : (Finset.univ.filter fun w : V ↦ w ∉ S).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hS_ne_univ; ext w; simp only [Set.mem_univ, iff_true]; by_contra hw
    exact Finset.notMem_empty w (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
  obtain ⟨l, hlA, hl_max⟩ :=
    (Finset.univ.filter fun w : V ↦ w ∉ S).exists_max_image (fun w ↦ T.dist o w) hA_ne
  have hlS : l ∉ S := (Finset.mem_filter.mp hlA).2
  obtain ⟨p, hp_path, _⟩ := hT.existsUnique_path o l
  have hp_len := isTree_path_length_eq_dist hT hp_path
  have hlo : l ≠ o := fun h ↦ hlS (h ▸ hoS)
  obtain ⟨u, hlu, q, hrev⟩ := walk_cons_of_ne hlo p.reverse
  refine ⟨l, hlS, ?_⟩; rw [isPendant_iff, ← card_neighborFinset_eq_degree]
  suffices hnb : T.neighborFinset l = {u} by rw [hnb, Finset.card_singleton]
  ext z; simp only [mem_neighborFinset, Finset.mem_singleton]
  refine ⟨fun hlz ↦ ?_, fun h ↦ h ▸ hlu⟩
  by_contra hzu
  have hz_not_p : z ∉ p.support := fun hzp ↦ by
    have hz_rev : z ∈ p.reverse.support := by simpa using hzp
    rw [hrev] at hz_rev
    rcases List.mem_cons.mp hz_rev with rfl | hz_q
    · exact hlz.ne rfl
    · have hpr := hp_path.reverse; rw [hrev] at hpr
      have hl_not_q := ((Walk.cons_isPath_iff hlu q).mp hpr).2
      have hp_long : (Walk.cons hlu (q.takeUntil z hz_q)).IsPath :=
        Walk.IsPath.cons (hpr.of_cons.takeUntil hz_q)
          (fun h ↦ hl_not_q (Walk.support_takeUntil_subset_support q hz_q h))
      have hp_short : (Walk.cons hlz .nil).IsPath := by
        rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hlz.ne]⟩
      have hlen_eq := congrArg Walk.length ((hT.existsUnique_path l z).unique hp_long hp_short)
      simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
      exact hzu (Walk.eq_of_length_eq_zero (by omega : (q.takeUntil z hz_q).length = 0)).symm
  have hp'_path : (Walk.cons hlz.symm p.reverse).IsPath :=
    Walk.IsPath.cons hp_path.reverse (by simpa using hz_not_p)
  have hdz : T.dist o z = T.dist o l + 1 := by
    rw [T.dist_comm, ← isTree_path_length_eq_dist hT hp'_path,
      Walk.length_cons, Walk.length_reverse, hp_len]
  have hz_not_S : z ∉ S := fun hzS ↦ by
    obtain ⟨wS⟩ := hS_conn ⟨o, hoS⟩ ⟨z, hzS⟩
    let wT := wS.map (Embedding.induce S).toHom
    have heq_p := (hT.existsUnique_path o z).unique wT.toPath.2 hp'_path.reverse
    have hl_in_wT := Walk.support_toPath_subset_support wT
      (heq_p.symm ▸ (by simp [Walk.support_cons] :
        l ∈ (Walk.cons hlz.symm p.reverse).reverse.support))
    rw [Walk.support_map, List.mem_map] at hl_in_wT
    obtain ⟨y, _, rfl⟩ := hl_in_wT; exact hlS y.2
  have := hl_max z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_not_S⟩); omega

private def iso_adjoinLeaf_deleteVertex {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {l u : V}
    (hl : IsPendant T l) (hlu : T.Adj l u) :
    T ≃g (T.deleteVertex l).adjoinLeaf ⟨u, hlu.ne'⟩ where
  toEquiv :=
    { toFun := fun x ↦ if hx : x = l then none else some ⟨x, hx⟩
      invFun := fun | none => l | some y => y.1
      left_inv := fun x ↦ by by_cases hx : x = l <;> simp [hx]
      right_inv := fun | none => by simp | some y => by simp [y.2] }
  map_rel_iff' {x y} := by
    dsimp only [Equiv.coe_fn_mk]
    by_cases hx : x = l <;> by_cases hy : y = l
    · rw [hx, hy]; simp
    · rw [hx]; simp only [↓reduceDIte, hy, attachLeaf_adj_none_some, Subtype.mk.injEq]
      refine ⟨fun h ↦ h ▸ hlu, fun hly ↦ ?_⟩
      have : y ∈ T.neighborFinset l := (mem_neighborFinset T l y).mpr hly
      rw [isPendant_neighborFinset_eq_singleton hl hlu, Finset.mem_singleton] at this; exact this
    · rw [hy]; simp only [hx, ↓reduceDIte, attachLeaf_adj_some_none, Subtype.mk.injEq]
      refine ⟨fun h ↦ h ▸ hlu.symm, fun hxl ↦ ?_⟩
      have : x ∈ T.neighborFinset l := (mem_neighborFinset T l x).mpr hxl.symm
      rw [isPendant_neighborFinset_eq_singleton hl hlu, Finset.mem_singleton] at this; exact this
    · simp only [hx, hy, ↓reduceDIte, attachLeaf_adj_some_some, deleteVertex_adj]

/-- General subtree restoration induction (Section 3, lines 568 and 681): any isomorphism-invariant
graph property `Q` preserved by `adjoinLeaf` on finite trees passes from any connected nonempty
induced subtree `T.induce S` to the full finite tree `T`. -/
theorem subtree_monotone_of_adjoinLeaf.{u}
    {Q : ∀ {U : Type u} [Fintype U], SimpleGraph U → Prop}
    (h_iso : ∀ {U₁ U₂ : Type u} [Fintype U₁] [Fintype U₂]
      {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}, (G₁ ≃g G₂) → Q G₁ → Q G₂)
    (h_adjoin : ∀ {U : Type u} [Fintype U] {G : SimpleGraph U} (v : U),
      G.IsTree → Q G → Q (G.adjoinLeaf v))
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} [Fintype S] (hS_ne : S.Nonempty) (hS_conn : (T.induce S).Connected)
    (hQS : Q (T.induce S)) : Q T := by
  classical
  have hind : ∀ (n : ℕ) {U : Type u} [Fintype U] {G : SimpleGraph U},
      G.IsTree → ∀ {A : Set U} [Fintype A], A.Nonempty → (G.induce A).Connected →
        Fintype.card U - Fintype.card A = n → Q (G.induce A) → Q G := by
    intro n; induction n with
    | zero =>
      intro U _ G _ A _ _ _ hdiff hQA
      have hcard_le : Fintype.card A ≤ Fintype.card U := Fintype.card_subtype_le _
      have hA_univ : ∀ x : U, x ∈ A := by
        have hfin : (Finset.univ.filter (· ∈ A)).card = (Finset.univ : Finset U).card := by
          have h1 : Fintype.card A = (Finset.univ.filter (· ∈ A)).card :=
            Fintype.card_of_subtype (Finset.univ.filter (· ∈ A)) (fun _ ↦ by simp)
          rw [← h1, Finset.card_univ]; omega
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfin.symm)
        intro x; exact (Finset.mem_filter.mp (heq ▸ Finset.mem_univ x)).2
      exact h_iso { toEquiv := { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hA_univ x⟩,
                                 left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
                    map_rel_iff' := Iff.rfl } hQA
    | succ m ih =>
      intro U _ G hG A _ hA_ne hA_conn hdiff hQA
      have hA_ne_univ : A ≠ Set.univ := fun huniv ↦ by
        have hcu : Fintype.card A = Fintype.card U := by
          rw [Fintype.card_of_subtype Finset.univ (fun x ↦ by
            simp only [Finset.mem_univ, true_iff]; rw [huniv]; exact Set.mem_univ x),
            Finset.card_univ]
        omega
      obtain ⟨l, hlA, hl_pend⟩ :=
        exists_isPendant_not_mem_of_ssubset_subtree hG hA_ne hA_conn hA_ne_univ
      obtain ⟨v, hlv, _⟩ := isPendant_existsUnique_adj hl_pend
      have hG'_tree := hG.isTree_deleteVertex_of_degree_eq_one ((isPendant_iff G l).mp hl_pend)
      let A' : Set {x : U // x ≠ l} := {x | x.1 ∈ A}
      let eA : G.induce A ≃g (G.deleteVertex l).induce A' :=
        { toEquiv := { toFun := fun x ↦ ⟨⟨x.1, fun h ↦ hlA (h ▸ x.2)⟩, x.2⟩,
                       invFun := fun y ↦ ⟨y.1.1, y.2⟩,
                       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      obtain ⟨a, ha⟩ := hA_ne
      have hcard_del : Fintype.card {x : U // x ≠ l} + 1 = Fintype.card U := by
        rw [Fintype.card_of_subtype (Finset.univ.erase l) (fun x ↦ by simp),
          Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
        have := Fintype.card_pos_iff.mpr ⟨l⟩; omega
      have hcard_A' : Fintype.card A' = Fintype.card A := (Fintype.card_congr eA.toEquiv).symm
      have hcard_le : Fintype.card A ≤ Fintype.card {x : U // x ≠ l} :=
        hcard_A' ▸ Fintype.card_subtype_le _
      exact h_iso (iso_adjoinLeaf_deleteVertex hl_pend hlv).symm
        (h_adjoin ⟨v, hlv.ne'⟩ hG'_tree
          (ih hG'_tree ⟨⟨a, fun h ↦ hlA (h ▸ ha)⟩, ha⟩
            (eA.connected_iff.mp hA_conn) (by omega) (h_iso eA hQA)))
  exact hind (Fintype.card V - Fintype.card S) hT hS_ne hS_conn rfl hQS

/-- Subtree restoration along any graph embedding `f : H ↪g T` of a connected nonempty graph `H`
into a finite tree `T`. -/
theorem subtree_monotone_of_adjoinLeaf_of_embedding.{u}
    {Q : ∀ {U : Type u} [Fintype U], SimpleGraph U → Prop}
    (h_iso : ∀ {U₁ U₂ : Type u} [Fintype U₁] [Fintype U₂]
      {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}, (G₁ ≃g G₂) → Q G₁ → Q G₂)
    (h_adjoin : ∀ {U : Type u} [Fintype U] {G : SimpleGraph U} (v : U),
      G.IsTree → Q G → Q (G.adjoinLeaf v))
    {V W : Type u} [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {H : SimpleGraph W} (hT : T.IsTree) (hH : H.Connected)
    (f : H ↪g T) (hQH : Q H) : Q T := by
  classical
  let e : H ≃g T.induce (Set.range f) :=
    { toEquiv := Equiv.ofInjective f f.injective, map_rel_iff' := fun {_ _} ↦ f.map_rel_iff }
  exact subtree_monotone_of_adjoinLeaf h_iso h_adjoin hT (Set.range_nonempty f)
    (e.connected_iff.mp hH) (h_iso e hQH)

/-- Every injective graph homomorphism from a connected graph `H` into a tree `T` is automatically
an induced graph embedding `H ↪g T`. -/
def embeddingOfInjectiveHomToTree {V W : Type*} {T : SimpleGraph V} {H : SimpleGraph W}
    (hT : T.IsTree) (hH : H.Connected) (f : H →g T) (hf : Function.Injective f) :
    H ↪g T where
  toFun := f; inj' := hf
  map_rel_iff' {a b} := by
    classical
    refine ⟨fun hadj ↦ ?_, fun h ↦ f.map_rel h⟩
    by_contra hnot; obtain ⟨w⟩ := hH a b; let p := w.toPath
    have hp_map : (p.1.map f).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]; exact p.2.support_nodup.map hf
    have hne : f a ≠ f b := hadj.ne
    have hshort : (Walk.cons hadj .nil).IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simpa using hne⟩
    have hlen : p.1.length = 1 := by
      simpa using congrArg Walk.length ((hT.existsUnique_path (f a) (f b)).unique hp_map hshort)
    cases hp1 : p.1 with
    | nil => simp [hp1] at hlen
    | cons h1 p2 => cases p2 with | nil => exact hnot h1 | cons _ _ => simp [hp1] at hlen

/-- Subtree restoration along any injective graph homomorphism `f : H →g T` from a connected
nonempty graph `H` into a finite tree `T`. -/
theorem subtree_monotone_of_adjoinLeaf_of_hom.{u}
    {Q : ∀ {U : Type u} [Fintype U], SimpleGraph U → Prop}
    (h_iso : ∀ {U₁ U₂ : Type u} [Fintype U₁] [Fintype U₂]
      {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}, (G₁ ≃g G₂) → Q G₁ → Q G₂)
    (h_adjoin : ∀ {U : Type u} [Fintype U] {G : SimpleGraph U} (v : U),
      G.IsTree → Q G → Q (G.adjoinLeaf v))
    {V W : Type u} [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {H : SimpleGraph W} (hT : T.IsTree) (hH : H.Connected)
    (f : H →g T) (hf : Function.Injective f) (hQH : Q H) : Q T :=
  subtree_monotone_of_adjoinLeaf_of_embedding h_iso h_adjoin hT hH
    (embeddingOfInjectiveHomToTree hT hH f hf) hQH

/-! ### 4. Forbidden Subtree Containment and Adjunction Equivalence -/

/-- `ContainsSubtreeAtPath T P H f₀` holds when a graph `H` with base path map
`f₀ : Fin (P.length + 1) → W` embeds into `T` sending `f₀ i` to `P.getVert i.val`. -/
def ContainsSubtreeAtPath {V W : Type*} (T : SimpleGraph V) {u₀ v₀ : V} (P : T.Walk u₀ v₀)
    (H : SimpleGraph W) (f₀ : Fin (P.length + 1) → W) : Prop :=
  ∃ φ : H ↪g T, ∀ i : Fin (P.length + 1), φ (f₀ i) = P.getVert i.val

/-- Definitional unfolding of `ContainsSubtreeAtPath`. -/
theorem containsSubtreeAtPath_def {V W : Type*} (T : SimpleGraph V) {u₀ v₀ : V}
    (P : T.Walk u₀ v₀) (H : SimpleGraph W) (f₀ : Fin (P.length + 1) → W) :
    ContainsSubtreeAtPath T P H f₀ ↔
      ∃ φ : H ↪g T, ∀ i : Fin (P.length + 1), φ (f₀ i) = P.getVert i.val := by rfl

/-- `ContainsForbiddenC1 k T P` holds when `T` contains `(C1)` relative to `P` (line 582):
`1 ≤ i < j ≤ 3k - 1` with `modThreeLabel j < modThreeLabel i`. -/
def ContainsForbiddenC1 (k : ℕ) {V : Type*} (T : SimpleGraph V) {u₀ v₀ : V}
    (P : T.Walk u₀ v₀) (hP : P.length = 3 * k) : Prop :=
  ∃ (i j : ℕ) (hi : i < 3 * k + 1) (hj : j < 3 * k + 1),
    1 ≤ i ∧ i < j ∧ j ≤ 3 * k - 1 ∧ modThreeLabel j < modThreeLabel i ∧
      ContainsSubtreeAtPath T P (forbiddenC1 k i j hi hj)
        (fun idx ↦ some (some ⟨idx.val, by omega⟩))

/-- `ContainsForbiddenC2 k T P` holds when `T` contains `(C2)` relative to `P` (line 583):
`2 ≤ i ≤ 3k - 2`, `¬ 3 ∣ i`. -/
def ContainsForbiddenC2 (k : ℕ) {V : Type*} (T : SimpleGraph V) {u₀ v₀ : V}
    (P : T.Walk u₀ v₀) (hP : P.length = 3 * k) : Prop :=
  ∃ (i : ℕ) (hi : i < 3 * k + 1),
    2 ≤ i ∧ i ≤ 3 * k - 2 ∧ ¬ 3 ∣ i ∧
      ContainsSubtreeAtPath T P (forbiddenC2 k i hi)
        (fun idx ↦ .inl ⟨idx.val, by omega⟩)

/-- `ContainsForbiddenC3 k T P` holds when `T` contains `(C3)` relative to `P` (line 584):
`1 ≤ a ≤ b ≤ k - 1` with pendant `P_2` at `3a` and pendant leaf at `3b`. -/
def ContainsForbiddenC3 (k : ℕ) {V : Type*} (T : SimpleGraph V) {u₀ v₀ : V}
    (P : T.Walk u₀ v₀) (hP : P.length = 3 * k) : Prop :=
  ∃ (a b : ℕ) (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1),
    1 ≤ a ∧ a ≤ b ∧ b ≤ k - 1 ∧
      ContainsSubtreeAtPath T P (forbiddenC3 k a b ha hb)
        (fun idx ↦ some (.inl ⟨idx.val, by omega⟩))

/-- `AvoidsForbiddenC k T P` holds when `T` contains none of `(C1)`–`(C3)` under either
orientation `P` or `P.reverse` (lines 580–591). -/
def AvoidsForbiddenC (k : ℕ) {V : Type*} (T : SimpleGraph V) {u₀ v₀ : V}
    (P : T.Walk u₀ v₀) (hP : P.length = 3 * k) : Prop :=
  ¬ ContainsForbiddenC1 k T P hP ∧ ¬ ContainsForbiddenC2 k T P hP ∧
    ¬ ContainsForbiddenC3 k T P hP ∧
  ¬ ContainsForbiddenC1 k T P.reverse (by simp [hP]) ∧
    ¬ ContainsForbiddenC2 k T P.reverse (by simp [hP]) ∧
    ¬ ContainsForbiddenC3 k T P.reverse (by simp [hP])

/-- Definitional unfolding of `AvoidsForbiddenC`. -/
theorem avoidsForbiddenC_def (k : ℕ) {V : Type*} (T : SimpleGraph V) {u₀ v₀ : V}
    (P : T.Walk u₀ v₀) (hP : P.length = 3 * k) :
    AvoidsForbiddenC k T P hP ↔
      ¬ ContainsForbiddenC1 k T P hP ∧ ¬ ContainsForbiddenC2 k T P hP ∧
        ¬ ContainsForbiddenC3 k T P hP ∧
      ¬ ContainsForbiddenC1 k T P.reverse (by simp [hP]) ∧
        ¬ ContainsForbiddenC2 k T P.reverse (by simp [hP]) ∧
        ¬ ContainsForbiddenC3 k T P.reverse (by simp [hP]) := by rfl

private lemma notMem_support_of_embedding {V W : Type*} {T : SimpleGraph V} {u₀ v₀ : V}
    {P : T.Walk u₀ v₀} {H : SimpleGraph W} {f₀ : Fin (P.length + 1) → W}
    (φ : H ↪g T) (hφ : ∀ i, φ (f₀ i) = P.getVert i.val)
    {x : W} (hx : ∀ i, f₀ i ≠ x) : φ x ∉ P.support := fun hm ↦ by
  obtain ⟨m, hm_eq⟩ := (mem_support_iff_exists_getVert P _).mp hm
  exact hx m (φ.injective ((hφ m).trans hm_eq))

private lemma ne_getVert_of_notMem_support {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V}
    {P : G.Walk u₀ v₀} {x : V} (hx : x ∉ P.support) (n : ℕ) : x ≠ P.getVert n :=
  fun h ↦ hx (h ▸ Walk.getVert_mem_support P n)

private lemma adj_getVert_of_pathGraph_adj {k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    {a b : Fin (3 * k + 1)} (hab : (pathGraph (3 * k + 1)).Adj a b) :
    T.Adj (P.getVert a.val) (P.getVert b.val) :=
  (adj_getVert_iff_pathGraph hT hP ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).mpr
    (by simpa only [pathGraph_adj] using hab)

private lemma getVert_val_eq_of_eq {k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    {a b : Fin (3 * k + 1)} (heq : P.getVert a.val = P.getVert b.val) : a = b :=
  Fin.ext (congrArg (fun x : Fin (P.length + 1) ↦ x.val) (getVert_injective_of_isTree hT hP
    (show P.getVert (⟨a.val, by omega⟩ : Fin (P.length + 1)).val =
      P.getVert (⟨b.val, by omega⟩ : Fin (P.length + 1)).val from heq)))

private theorem forbiddenC1_eq (k i j : ℕ) (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    forbiddenC1 k i j hi hj =
      ((pathGraph (3 * k + 1)).adjoinLeaf ⟨i, hi⟩).adjoinLeaf (some ⟨j, hj⟩) := rfl

private theorem forbiddenC2_eq (k i : ℕ) (hi : i < 3 * k + 1) :
    forbiddenC2 k i hi = bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨i, hi⟩ 0 := rfl

private theorem forbiddenC3_eq (k a b : ℕ) (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1) :
    forbiddenC3 k a b ha hb =
      (bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨3 * a, ha⟩ 0).adjoinLeaf
        (.inl ⟨3 * b, hb⟩) := rfl

/-- In a tree `T`, containing `(C1)` relative to `P` is equivalent to the existence of
outside neighbors of `P.getVert i` and `P.getVert j` with `1 ≤ i < j ≤ 3k - 1` and
`modThreeLabel j < modThreeLabel i`. -/
theorem containsForbiddenC1_iff_exists_adj {k : ℕ} {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) (hPlen : P.length = 3 * k) :
    ContainsForbiddenC1 k T P hPlen ↔
      ∃ i j : Fin (3 * k + 1), 1 ≤ i.val ∧ i.val < j.val ∧ j.val ≤ 3 * k - 1 ∧
        modThreeLabel j.val < modThreeLabel i.val ∧
        (∃ w₁ ∉ P.support, T.Adj w₁ (P.getVert i.val)) ∧
        (∃ w₂ ∉ P.support, T.Adj w₂ (P.getVert j.val)) := by
  constructor
  · rintro ⟨i, j, hi, hj, hi1, hij, hjk, hlab, φ, hφ⟩
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, hi1, hij, hjk, hlab,
      ⟨φ (some none), notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h), ?_⟩,
      ⟨φ none, notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h), ?_⟩⟩
    · rw [← hφ ⟨i, by omega⟩]; exact φ.map_rel_iff.mpr (by simp [forbiddenC1_eq])
    · rw [← hφ ⟨j, by omega⟩]; exact φ.map_rel_iff.mpr (by simp [forbiddenC1_eq])
  · rintro ⟨i, j, hi1, hij, hjk, hlab, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩
    have hne12 : w₁ ≠ w₂ := fun heq ↦ by
      subst heq
      have h1 := proj_of_adj_path hT hP hw₁ (i := ⟨i.val, by omega⟩) hadj1 ⟨j.val, by omega⟩
      have h2 := T.dist_eq_one_iff_adj.mpr hadj2
      simp only at h1; rw [h2] at h1; omega
    let f : forbiddenC1 k i.val j.val i.isLt j.isLt →g T :=
      { toFun := fun | none => w₂ | some none => w₁ | some (some idx) => P.getVert idx.val
        map_rel' := by
          rintro (_ | _ | a) (_ | _ | b) hab <;>
            simp only [forbiddenC1_eq, attachLeaf_adj_none_none, attachLeaf_adj_none_some,
              attachLeaf_adj_some_none, attachLeaf_adj_some_some] at hab
          · cases hab
          · obtain rfl := Option.some.inj hab; exact hadj2
          · cases hab
          · obtain rfl := hab; exact hadj1
          · obtain rfl := Option.some.inj hab; exact hadj2.symm
          · obtain rfl := hab; exact hadj1.symm
          · exact adj_getVert_of_pathGraph_adj hT hP hPlen hab }
    have hf_inj : Function.Injective f := by
      rintro (_ | _ | a) (_ | _ | b) hab
      · rfl
      · exact absurd hab hne12.symm
      · exact absurd hab (ne_getVert_of_notMem_support hw₂ b.val)
      · exact absurd hab hne12
      · rfl
      · exact absurd hab (ne_getVert_of_notMem_support hw₁ b.val)
      · exact absurd hab.symm (ne_getVert_of_notMem_support hw₂ a.val)
      · exact absurd hab.symm (ne_getVert_of_notMem_support hw₁ a.val)
      · congr 2; exact getVert_val_eq_of_eq hT hP hPlen hab
    have hHconn : (forbiddenC1 k i.val j.val i.isLt j.isLt).Connected :=
      (isTree_attachLeaf (isTree_attachLeaf (isTree_pathGraph.mpr (by omega)) ⟨i.val, i.isLt⟩)
        (some ⟨j.val, j.isLt⟩)).connected
    exact ⟨i.val, j.val, i.isLt, j.isLt, hi1, hij, hjk, hlab,
      embeddingOfInjectiveHomToTree hT hHconn f hf_inj, fun _ ↦ rfl⟩

/-- In a tree `T`, containing `(C2)` relative to `P` is equivalent to the existence of a
pendant path of length `2` outside `P` attached at `P.getVert i` (`2 ≤ i ≤ 3k - 2`, `¬ 3 ∣ i`). -/
theorem containsForbiddenC2_iff_exists_adj {k : ℕ} {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) (hPlen : P.length = 3 * k) :
    ContainsForbiddenC2 k T P hPlen ↔
      ∃ i : Fin (3 * k + 1), 2 ≤ i.val ∧ i.val ≤ 3 * k - 2 ∧ ¬ 3 ∣ i.val ∧
        ∃ u w : V, u ∉ P.support ∧ w ∉ P.support ∧ T.Adj u (P.getVert i.val) ∧ T.Adj w u := by
  constructor
  · rintro ⟨i, hi, hi2, hik, hndiv, φ, hφ⟩
    refine ⟨⟨i, hi⟩, hi2, hik, hndiv, φ (.inr 0), φ (.inr 1),
      notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h),
      notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h), ?_, ?_⟩
    · rw [← hφ ⟨i, by omega⟩]; exact φ.map_rel_iff.mpr (by simp [forbiddenC2_eq])
    · exact φ.map_rel_iff.mpr (by simp [forbiddenC2_eq, pathGraph_adj])
  · rintro ⟨i, hi2, hik, hndiv, u, w, hu, hw, hui, hwu⟩
    let f : forbiddenC2 k i.val i.isLt →g T :=
      { toFun := fun | .inl idx => P.getVert idx.val | .inr s => if s.val = 0 then u else w
        map_rel' := by
          rintro (a | a) (b | b) hab <;>
            simp only [forbiddenC2_eq, bridgeJoin_adj_inl_inl, bridgeJoin_adj_inl_inr,
              bridgeJoin_adj_inr_inl, bridgeJoin_adj_inr_inr] at hab
          · exact adj_getVert_of_pathGraph_adj hT hP hPlen hab
          · obtain ⟨rfl, rfl⟩ := hab; exact hui.symm
          · obtain ⟨rfl, rfl⟩ := hab; exact hui
          · rw [pathGraph_adj] at hab
            fin_cases a <;> fin_cases b <;>
              first | exact absurd hab (by decide) | exact hwu.symm | exact hwu }
    have hf_inj : Function.Injective f := by
      rintro (a | a) (b | b) hab
      · congr 1; exact getVert_val_eq_of_eq hT hP hPlen hab
      · fin_cases b <;> exact absurd hab.symm (ne_getVert_of_notMem_support (by assumption) _)
      · fin_cases a <;> exact absurd hab (ne_getVert_of_notMem_support (by assumption) _)
      · fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab hwu.ne | exact absurd hab hwu.ne.symm
    have hHconn : (forbiddenC2 k i.val i.isLt).Connected :=
      (bridgeJoin_isTree (isTree_pathGraph.mpr (by omega))
        (isTree_pathGraph.mpr (by decide)) ⟨i.val, i.isLt⟩ 0).connected
    exact ⟨i.val, i.isLt, hi2, hik, hndiv,
      embeddingOfInjectiveHomToTree hT hHconn f hf_inj, fun _ ↦ rfl⟩

/-- In a tree `T`, containing `(C3)` relative to `P` is equivalent to the existence of
`1 ≤ a ≤ b ≤ k - 1`, a pendant `P_2` outside `P` at `P.getVert (3 * a)`, and an additional
outside neighbor of `P.getVert (3 * b)`. -/
theorem containsForbiddenC3_iff_exists_adj {k : ℕ} {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀}
    (hP : P.IsPath) (hPlen : P.length = 3 * k) :
    ContainsForbiddenC3 k T P hPlen ↔
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ k - 1 ∧
        ∃ u w z : V, u ∉ P.support ∧ w ∉ P.support ∧ z ∉ P.support ∧ z ≠ u ∧
          T.Adj u (P.getVert (3 * a)) ∧ T.Adj w u ∧ T.Adj z (P.getVert (3 * b)) := by
  constructor
  · rintro ⟨a, b, ha, hb, ha1, hab, hbk, φ, hφ⟩
    refine ⟨a, b, ha1, hab, hbk, φ (some (.inr 0)), φ (some (.inr 1)), φ none,
      notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h),
      notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h),
      notMem_support_of_embedding φ hφ (fun _ h ↦ by simp at h),
      (fun heq ↦ by cases φ.injective heq), ?_, ?_, ?_⟩
    · rw [← hφ ⟨3 * a, by omega⟩]; exact φ.map_rel_iff.mpr (by simp [forbiddenC3_eq])
    · exact φ.map_rel_iff.mpr (by simp [forbiddenC3_eq, pathGraph_adj])
    · rw [← hφ ⟨3 * b, by omega⟩]; exact φ.map_rel_iff.mpr (by simp [forbiddenC3_eq])
  · rintro ⟨a, b, ha1, hab, hbk, u, w, z, hu, hw, hz, hzu, hua, hwu, hzb⟩
    have ha : 3 * a < 3 * k + 1 := by omega
    have hb : 3 * b < 3 * k + 1 := by omega
    have hzw : z ≠ w := fun heq ↦ by
      subst heq
      have h1 := proj_of_dist_two_path hT hP hw hu hwu (i := ⟨3 * a, by omega⟩) hua
        ⟨3 * b, by omega⟩
      have h2 := T.dist_eq_one_iff_adj.mpr hzb; simp only at h1; rw [h2] at h1; omega
    let f : forbiddenC3 k a b ha hb →g T :=
      { toFun := fun
          | none => z | some (.inl idx) => P.getVert idx.val
          | some (.inr s) => if s.val = 0 then u else w
        map_rel' := by
          rintro (_ | (x | x)) (_ | (y | y)) hxy <;>
            simp only [forbiddenC3_eq, attachLeaf_adj_none_none, attachLeaf_adj_none_some,
              attachLeaf_adj_some_none, attachLeaf_adj_some_some, bridgeJoin_adj_inl_inl,
              bridgeJoin_adj_inl_inr, bridgeJoin_adj_inr_inl, bridgeJoin_adj_inr_inr] at hxy
          · obtain rfl := Sum.inl.inj hxy; exact hzb
          · cases hxy
          · obtain rfl := Sum.inl.inj hxy; exact hzb.symm
          · exact adj_getVert_of_pathGraph_adj hT hP hPlen hxy
          · obtain ⟨rfl, rfl⟩ := hxy; exact hua.symm
          · cases hxy
          · obtain ⟨rfl, rfl⟩ := hxy; exact hua
          · rw [pathGraph_adj] at hxy
            fin_cases x <;> fin_cases y <;>
              first | exact absurd hxy (by decide) | exact hwu.symm | exact hwu }
    have hf_inj : Function.Injective f := by
      rintro (_ | (x | x)) (_ | (y | y)) heq
      · rfl
      · exact absurd heq (ne_getVert_of_notMem_support hz y.val)
      · fin_cases y <;> first | exact absurd heq hzu | exact absurd heq hzw
      · exact absurd heq.symm (ne_getVert_of_notMem_support hz x.val)
      · congr 2; exact getVert_val_eq_of_eq hT hP hPlen heq
      · fin_cases y <;> exact absurd heq.symm (ne_getVert_of_notMem_support (by assumption) _)
      · fin_cases x <;> first | exact absurd heq.symm hzu | exact absurd heq.symm hzw
      · fin_cases x <;> exact absurd heq (ne_getVert_of_notMem_support (by assumption) _)
      · fin_cases x <;> fin_cases y <;>
          first | rfl | exact absurd heq hwu.ne | exact absurd heq hwu.ne.symm
    have hHconn : (forbiddenC3 k a b ha hb).Connected :=
      (isTree_attachLeaf (bridgeJoin_isTree (isTree_pathGraph.mpr (by omega))
        (isTree_pathGraph.mpr (by decide)) ⟨3 * a, ha⟩ 0) (.inl ⟨3 * b, hb⟩)).connected
    exact ⟨a, b, ha, hb, ha1, hab, hbk,
      embeddingOfInjectiveHomToTree hT hHconn f hf_inj, fun _ ↦ rfl⟩

end Papers.arxiv_2610_06899

