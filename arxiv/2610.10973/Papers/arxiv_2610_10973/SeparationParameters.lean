module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SemiregularPacking
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `t`-Separated Subsets, Separation Parameters, and Containment Bounds

Formalizes the group-action preliminaries, `t`-separated subsets, excess pair counts, separation and
codegree parameters, and hypergeometric containment inequalities for `arXiv:2610.10973` under
standard Lean axioms:

- Semiregular non-free subset identities and free `G`-invariant packing upper bound
  (`semiregular_nonFreeSubsetCount_two_eq`, `semiregular_nonFreeSubsetCount_le_pow`,
  `freeInvariantPackingNum_le_choose_sub_nonFree_div`).
- Separation predicate (`IsTSeparated`), excess pair count (`sepExcessCount`), and separation
  parameter (`packingAlpha`).
- Pair overlap count (`pairOverlapCount`), conditional overlap expectation (`condPairOverlapExp`),
  and codegree parameter (`packingBeta`).
- Concrete realizations on `ZMod 5` under cyclic translation (`isTSeparated_zmod_five_pair`,
  `not_isTSeparated_zmod_five_triple`, `isFreeInvariantTPacking_orbit_zmod_five`,
  `packingAlpha_zmod_five_pos`, `packingBeta_zmod_five_pos`).

## Main declarations

- `Papers.arxiv_2610_10973.semiregular_nonFreeSubsetCount_two_eq`,
  `Papers.arxiv_2610_10973.semiregular_nonFreeSubsetCount_le_pow`,
  `Papers.arxiv_2610_10973.freeInvariantPackingNum_le_choose_sub_nonFree_div`.
- `Papers.arxiv_2610_10973.IsTSeparated`, `Papers.arxiv_2610_10973.IsTSeparated.smul`,
  `Papers.arxiv_2610_10973.IsTSeparated.stabilizer_eq_bot`,
  `Papers.arxiv_2610_10973.IsTSeparated.stabilizer_subset_eq_bot`,
  `Papers.arxiv_2610_10973.IsTSeparated.not_orbitRel_of_ne`,
  `Papers.arxiv_2610_10973.IsTSeparated.eq_one_of_subset_smul`,
  `Papers.arxiv_2610_10973.IsTSeparated.isFreeInvariantTPacking_orbit`,
  `Papers.arxiv_2610_10973.sepExcessCount`,
  `Papers.arxiv_2610_10973.isTSeparated_iff_sepExcessCount_eq_zero`.
- `Papers.arxiv_2610_10973.packingAlpha`,
  `Papers.arxiv_2610_10973.card_filter_not_isTSeparated_le`,
  `Papers.arxiv_2610_10973.one_sub_packingAlpha_mul_choose_le_card_filter_isTSeparated`,
  `Papers.arxiv_2610_10973.choose_mul_nonFreeSubsetCount_div_le_packingAlpha`,
  `Papers.arxiv_2610_10973.packingAlpha_eq_sum`.
- `Papers.arxiv_2610_10973.card_filter_powersetCard_subset_div_le`,
  `Papers.arxiv_2610_10973.card_filter_powersetCard_subset_cond_div_le`,
  `Papers.arxiv_2610_10973.pairOverlapCount`,
  `Papers.arxiv_2610_10973.condPairOverlapExp`,
  `Papers.arxiv_2610_10973.packingBeta`,
  `Papers.arxiv_2610_10973.card_filter_subset_and_exists_smul_subset_le`,
  `Papers.arxiv_2610_10973.packingBeta_of_subsingleton`.
- `Papers.arxiv_2610_10973.isTSeparated_zmod_five_pair`,
  `Papers.arxiv_2610_10973.not_isTSeparated_zmod_five_triple`,
  `Papers.arxiv_2610_10973.packingAlpha_zmod_five_pos`,
  `Papers.arxiv_2610_10973.packingBeta_zmod_five_pos`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Sections 2–3:
  `lem:nu`, `prop:pairs`, `\eqref{eq:sep}`, `\eqref{eq:alpha}`, `\eqref{eq:alpha-nu}`,
  `\eqref{eq:beta}`, `\eqref{eq:codeg}`, `lem:sep-basic`, `lem:sep-count`, `\eqref{eq:prob}`,
  `\eqref{eq:condprob}`, `\eqref{eq:alpha-sum}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction
open scoped Finset Pointwise Multiplicative

section SemiregularAndUpperBounds

/-- Exact count of non-free `2`-subsets for a semiregular finite group action:
`nonFreeSubsetCount G V 2 = Group.involutionCount G * Fintype.card V / 2`. -/
theorem semiregular_nonFreeSubsetCount_two_eq (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] :
    nonFreeSubsetCount G V 2 = Group.involutionCount G * Fintype.card V / 2 :=
  MulAction.nonFreeSubsetCount_two_eq G V

/-- Polynomial upper bound on non-free `t`-subsets for a semiregular action when `3 ≤ t`:
`nonFreeSubsetCount G V t ≤ (Fintype.card V) ^ (t - 1)`. -/
theorem semiregular_nonFreeSubsetCount_le_pow (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] {t : ℕ} (ht : 3 ≤ t) :
    nonFreeSubsetCount G V t ≤ (Fintype.card V) ^ (t - 1) :=
  MulAction.nonFreeSubsetCount_le_pow G V ht

/-- Upper bound on the free `G`-invariant packing number subtracting non-free `t`-subsets. -/
theorem freeInvariantPackingNum_le_choose_sub_nonFree_div (G V : Type*) [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] {k t : ℕ} (htk : t ≤ k) :
    (freeInvariantPackingNum G V k t : ℝ) ≤
      (((Fintype.card V).choose t : ℝ) - (nonFreeSubsetCount G V t : ℝ)) / (k.choose t : ℝ) :=
  Finset.freeInvariantPackingNum_le_sub_nonFree_div G V htk

end SemiregularAndUpperBounds

private lemma conj_ne_one {G : Type*} [Group G] {g h : G} (hh : h ≠ 1) :
    g⁻¹ * h * g ≠ 1 := fun heq ↦ hh (by
  have hrec : g * (g⁻¹ * h * g) * g⁻¹ = h := by simp [mul_assoc]
  rw [← hrec, heq]; simp)

private lemma smul_inter_smul_conj {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g h : G) (B : Finset V) : g • B ∩ h • (g • B) = g • (B ∩ (g⁻¹ * h * g) • B) := by
  rw [smul_finset_inter, ← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel_left]

/-- A subset `B : Finset V` is `t`-separated under `G` if `#(B ∩ g • B) < t` for all `g ≠ 1`. -/
@[expose]
def IsTSeparated (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (t : ℕ) (B : Finset V) : Prop :=
  ∀ g : G, g ≠ 1 → #(B ∩ g • B) < t

/-- Definitional equality unfolding `IsTSeparated`. -/
lemma isTSeparated_def (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (t : ℕ) (B : Finset V) : IsTSeparated G t B = (∀ g : G, g ≠ 1 → #(B ∩ g • B) < t) := rfl

section TSepBasic
variable {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]

@[simp, grind =]
lemma isTSeparated_iff {t : ℕ} {B : Finset V} :
    IsTSeparated G t B ↔ ∀ g : G, g ≠ 1 → #(B ∩ g • B) < t := Iff.rfl

/-- Decidability of `IsTSeparated` when `G` is finite with decidable equality. -/
instance instDecidableIsTSeparated [Fintype G] [DecidableEq G] (t : ℕ) (B : Finset V) :
    Decidable (IsTSeparated G t B) :=
  decidable_of_iff (∀ g : G, g ≠ 1 → #(B ∩ g • B) < t) isTSeparated_iff.symm

/-- Monotonicity of `IsTSeparated` in the threshold `t`. -/
lemma IsTSeparated.of_le {t₁ t₂ : ℕ} {B : Finset V} (hB : IsTSeparated G t₁ B)
    (hle : t₁ ≤ t₂) : IsTSeparated G t₂ B := fun g hg ↦ (hB g hg).trans_le hle

/-- Every group translate `g • B` of a `t`-separated set `B` is again `t`-separated. -/
theorem IsTSeparated.smul {t : ℕ} {B : Finset V} (hB : IsTSeparated G t B) (g : G) :
    IsTSeparated G t (g • B) := fun h hh ↦ by
  rw [smul_inter_smul_conj, card_smul_finset]; exact hB (g⁻¹ * h * g) (conj_ne_one hh)

lemma isTSeparated_smul_iff {t : ℕ} {B : Finset V} {g : G} :
    IsTSeparated G t (g • B) ↔ IsTSeparated G t B :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- A `t`-separated set `B` with `t ≤ #B` has trivial setwise stabilizer in `G`. -/
theorem IsTSeparated.stabilizer_eq_bot {t : ℕ} {B : Finset V} (hB : IsTSeparated G t B)
    (htB : t ≤ #B) : MulAction.stabilizer G B = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_; by_contra hne
  rw [MulAction.mem_stabilizer_iff] at hg
  have hlt := hB g hne; rw [hg, inter_self] at hlt; omega

/-- If `B` is `t`-separated and `T ⊆ B` has `#T = t`, then `T ⊆ g • B` forces `g = 1`. -/
theorem IsTSeparated.eq_one_of_subset_smul {t : ℕ} {B T : Finset V} (hB : IsTSeparated G t B)
    (hTB : T ⊆ B) (hT : #T = t) {g : G} (hTgB : T ⊆ g • B) : g = 1 := by
  by_contra hne
  have hle : #T ≤ #(B ∩ g • B) := card_le_card (subset_inter hTB hTgB)
  have hlt := hB g hne; omega

/-- Every `t`-element subset of a `t`-separated set `B` has trivial setwise stabilizer in `G`. -/
theorem IsTSeparated.stabilizer_subset_eq_bot {t : ℕ} {B T : Finset V} (hB : IsTSeparated G t B)
    (hTB : T ⊆ B) (hT : #T = t) : MulAction.stabilizer G T = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun _ hg ↦ hB.eq_one_of_subset_smul hTB hT
    ((MulAction.mem_stabilizer_iff.mp hg) ▸ smul_finset_subset_smul_finset_iff.mpr hTB)

/-- Distinct `t`-element subsets of a `t`-separated set `B` lie in distinct `G`-orbits. -/
theorem IsTSeparated.not_orbitRel_of_ne {t : ℕ} {B T₁ T₂ : Finset V} (hB : IsTSeparated G t B)
    (hT₁B : T₁ ⊆ B) (hT₂B : T₂ ⊆ B) (hT₂ : #T₂ = t) (hne : T₁ ≠ T₂) (g : G) :
    g • T₁ ≠ T₂ := fun heq ↦ by
  obtain rfl : g = 1 :=
    hB.eq_one_of_subset_smul hT₂B hT₂ (heq ▸ smul_finset_subset_smul_finset_iff.mpr hT₁B)
  exact hne (by simpa using heq)

end TSepBasic

/-- For `1 ≤ t`, the empty set is `t`-separated. -/
lemma isTSeparated_empty (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {t : ℕ} (ht : 1 ≤ t) : IsTSeparated G t (∅ : Finset V) :=
  fun _ _ ↦ by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one ht

/-- The family of all `t`-separated `k`-subsets of `V` is `G`-invariant. -/
theorem isInvariant_filter_isTSeparated (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) [DecidablePred (fun B : Finset V ↦ IsTSeparated G t B)] :
    (((univ : Finset V).powersetCard k).filter (fun B ↦ IsTSeparated G t B)).IsInvariant G :=
  fun g B hB ↦ by
    rw [mem_filter] at hB ⊢
    exact ⟨(isInvariant_powersetCard_univ G k).smul_mem g hB.1, hB.2.smul g⟩

/-- The `G`-orbit of a `t`-separated `k`-subset `B` (`t ≤ k`) is a free `G`-invariant
`t`-`(v, k, 1)`-packing. -/
theorem IsTSeparated.isFreeInvariantTPacking_orbit {G V : Type*} [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] [MulAction G V] {t v k : ℕ} {B : Finset V}
    (hB : IsTSeparated G t B) (hBk : #B = k) (htk : t ≤ k) (hv : Fintype.card V = v) :
    ((univ : Finset G).image (· • B)).IsFreeInvariantTPacking G t v k := by
  rw [isFreeInvariantTPacking_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [isTPacking_iff_pairwise_inter_card_lt]
    refine ⟨hv, fun β hβ ↦ ?_, fun β₁ h₁ β₂ h₂ hne ↦ ?_⟩
    · rcases mem_image.mp hβ with ⟨_, -, rfl⟩; rw [card_smul_finset, hBk]
    · rcases mem_image.mp h₁ with ⟨g₁, -, rfl⟩; rcases mem_image.mp h₂ with ⟨g₂, -, rfl⟩
      have hinter : g₁ • B ∩ g₂ • B = g₁ • (B ∩ (g₁⁻¹ * g₂) • B) := by
        rw [smul_finset_inter, ← mul_smul, mul_inv_cancel_left]
      rw [hinter, card_smul_finset]
      exact hB (g₁⁻¹ * g₂) fun heq ↦ hne (by rw [inv_mul_eq_one.mp heq])
  · intro _ β hβ; rcases mem_image.mp hβ with ⟨_, -, rfl⟩
    rw [← mul_smul]; exact mem_image_of_mem _ (mem_univ _)
  · intro β hβ; rcases mem_image.mp hβ with ⟨g, -, rfl⟩
    exact (hB.smul g).stabilizer_eq_bot (by rw [card_smul_finset, hBk]; exact htk)

/-- The `G`-orbit of a `t`-separated set `B` with `t ≤ #B` has cardinality `Fintype.card G`. -/
theorem IsTSeparated.card_orbit {G V : Type*} [Group G] [Fintype G] [DecidableEq V]
    [MulAction G V] {t : ℕ} {B : Finset V} (hB : IsTSeparated G t B) (htB : t ≤ #B) :
    #((univ : Finset G).image (· • B)) = Fintype.card G := by
  have hinj : Function.Injective (fun g : G ↦ g • B) := fun g₁ g₂ heq ↦ by
    dsimp only at heq
    have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G B := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
    rw [hB.stabilizer_eq_bot htB, Subgroup.mem_bot, inv_mul_eq_one] at hmem; exact hmem.symm
  rw [card_image_of_injective _ hinj, card_univ]

/-- The excess `t`-subset pair count `N(B) = ∑ g ∈ univ.erase 1, (#(B ∩ g • B)).choose t`. -/
noncomputable def sepExcessCount (G : Type*) [Group G] [Fintype G] {V : Type*}
    [DecidableEq V] [MulAction G V] (t : ℕ) (B : Finset V) : ℕ :=
  by classical exact ∑ g ∈ (univ : Finset G).erase 1, (#(B ∩ g • B)).choose t

/-- Definitional unfolding of `sepExcessCount`. -/
lemma sepExcessCount_def (G : Type*) [Group G] [Fintype G] {V : Type*} [DecidableEq V]
    [MulAction G V] (t : ℕ) (B : Finset V) :
    sepExcessCount G t B =
      by classical exact ∑ g ∈ (univ : Finset G).erase 1, (#(B ∩ g • B)).choose t := by rfl

/-- Explicit sum characterization of `sepExcessCount` using `[DecidableEq G]`. -/
lemma sepExcessCount_eq_sum (G : Type*) [Group G] [Fintype G] [DecidableEq G] {V : Type*}
    [DecidableEq V] [MulAction G V] (t : ℕ) (B : Finset V) :
    sepExcessCount G t B = ∑ g ∈ (univ : Finset G).erase 1, (#(B ∩ g • B)).choose t := by
  rw [sepExcessCount_def]; congr!

section SepExcessProps
variable (G : Type*) [Group G] [Fintype G] {V : Type*} [DecidableEq V] [MulAction G V]

/-- For a subsingleton group `G`, `sepExcessCount G t B = 0`. -/
@[simp]
lemma sepExcessCount_of_subsingleton [Subsingleton G] (t : ℕ) (B : Finset V) :
    sepExcessCount G t B = 0 := by
  classical
  have hemp : (univ : Finset G).erase 1 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun g hg ↦ (mem_erase.mp hg).1 (Subsingleton.elim g 1)
  rw [sepExcessCount_eq_sum, hemp, sum_empty]

/-- Group translation preserves `sepExcessCount`. -/
@[simp, grind =]
theorem sepExcessCount_smul (t : ℕ) (g : G) (B : Finset V) :
    sepExcessCount G t (g • B) = sepExcessCount G t B := by
  classical
  rw [sepExcessCount_eq_sum, sepExcessCount_eq_sum]
  refine sum_nbij' (fun h ↦ g⁻¹ * h * g) (fun h ↦ g * h * g⁻¹)
    (fun h hh ↦ by rw [mem_erase] at hh ⊢; exact ⟨conj_ne_one hh.1, mem_univ _⟩)
    (fun h hh ↦ by
      rw [mem_erase] at hh ⊢
      exact ⟨by simpa [mul_assoc] using conj_ne_one (g := g⁻¹) hh.1, mem_univ _⟩)
    (fun _ _ ↦ by simp [mul_assoc]) (fun _ _ ↦ by simp [mul_assoc])
    (fun h _ ↦ by rw [smul_inter_smul_conj, card_smul_finset])

/-- Pair-counting interpretation of `sepExcessCount`. -/
theorem sepExcessCount_eq_card_pairs [DecidableEq G] (t : ℕ) (B : Finset V) :
    sepExcessCount G t B =
      #(((univ : Finset G).erase 1 ×ˢ B.powersetCard t).filter (fun p ↦ p.2 ⊆ p.1 • B)) := by
  let S := ((univ : Finset G).erase 1 ×ˢ B.powersetCard t).filter (fun p ↦ p.2 ⊆ p.1 • B)
  have hfib : ∀ g ∈ (univ : Finset G).erase 1,
      #(S.filter (fun p ↦ p.1 = g)) = (#(B ∩ g • B)).choose t := fun g hg ↦ by
    rw [← card_powersetCard]; refine card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp; rw [mem_filter, mem_filter, mem_product, mem_powersetCard] at hp
      exact mem_powersetCard.mpr ⟨subset_inter hp.1.1.2.1 (hp.2 ▸ hp.1.2), hp.1.1.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq; rw [mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro T hT; rw [mem_powersetCard] at hT
      exact ⟨(g, T), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hg,
        mem_powersetCard.mpr ⟨hT.1.trans inter_subset_left, hT.2⟩⟩,
        hT.1.trans inter_subset_right⟩, rfl⟩, rfl⟩
  rw [sepExcessCount_eq_sum, ← sum_congr rfl hfib, ← card_eq_sum_card_fiberwise
    (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)]

/-- A subset `B` is `t`-separated under `G` if and only if `sepExcessCount G t B = 0`. -/
theorem isTSeparated_iff_sepExcessCount_eq_zero (t : ℕ) (B : Finset V) :
    IsTSeparated G t B ↔ sepExcessCount G t B = 0 := by
  classical
  rw [sepExcessCount_eq_sum, sum_eq_zero_iff, isTSeparated_iff]; simp [Nat.choose_eq_zero_iff]

/-- Every non-free `t`-subset of `B` contributes at least `1` to `sepExcessCount G t B`. -/
theorem card_filter_stabilizer_ne_bot_le_sepExcessCount (t : ℕ) (B : Finset V)
    [DecidablePred (fun T : Finset V ↦ MulAction.stabilizer G T ≠ ⊥)] :
    #((B.powersetCard t).filter (fun T ↦ MulAction.stabilizer G T ≠ ⊥)) ≤
      sepExcessCount G t B := by
  classical
  rw [sepExcessCount_eq_card_pairs]
  let P := ((univ : Finset G).erase 1 ×ˢ B.powersetCard t).filter (fun p ↦ p.2 ⊆ p.1 • B)
  refine (card_le_card (s := (B.powersetCard t).filter (fun T ↦ MulAction.stabilizer G T ≠ ⊥))
    (t := P.image Prod.snd) fun T hT ↦ ?_).trans card_image_le
  rw [mem_filter] at hT
  obtain ⟨g, hgmem, hg1⟩ : ∃ g ∈ MulAction.stabilizer G T, g ≠ 1 := by
    by_contra! hall; exact hT.2 ((Subgroup.eq_bot_iff_forall _).mpr hall)
  exact mem_image.mpr ⟨(g, T), mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr
    ⟨hg1, mem_univ _⟩, hT.1⟩, (MulAction.mem_stabilizer_iff.mp hgmem) ▸
      smul_finset_subset_smul_finset_iff.mpr (mem_powersetCard.mp hT.1).1⟩, rfl⟩

end SepExcessProps

section HypergeometricBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma choose_sub_mul_pow_le (t j k v : ℕ) (htj : t ≤ j) (hjk : j ≤ k) (hkv : k ≤ v) :
    (v - j).choose (k - j) * v ^ (j - t) ≤ (v - t).choose (k - t) * k ^ (j - t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htj; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have htdk : t + d ≤ k := Nat.le_of_succ_le hjk
    have hih := ih (Nat.le_add_right t d) htdk; set m := t + d
    have hstep : (v - (m + 1)).choose (k - (m + 1)) * v ≤ (v - m).choose (k - m) * k := by
      have hid : (v - m) * (v - (m + 1)).choose (k - (m + 1)) =
          (v - m).choose (k - m) * (k - m) := by
        rw [show v - m = (v - (m + 1)) + 1 by omega, show k - m = (k - (m + 1)) + 1 by omega,
          Nat.add_one_mul_choose_eq]
      have hratio : (k - m) * v ≤ (v - m) * k := by zify [htdk, hkv, htdk.trans hkv]; nlinarith
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < v - m)
      calc (v - (m + 1)).choose (k - (m + 1)) * v * (v - m)
          = (v - m).choose (k - m) * ((k - m) * v) := by
            rw [mul_right_comm, mul_comm _ (v - m), hid, mul_assoc]
        _ ≤ (v - m).choose (k - m) * k * (v - m) := by
            rw [mul_right_comm, mul_assoc]; exact Nat.mul_le_mul_left _ hratio
    rw [show t + (d + 1) = m + 1 by omega, pow_succ']
    calc (v - (m + 1)).choose (k - (m + 1)) * (v * v ^ d)
        ≤ (v - m).choose (k - m) * k * v ^ d := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hstep
      _ ≤ (v - t).choose (k - t) * k ^ (d + 1) := by
          rw [mul_right_comm, pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ hih

private lemma card_filter_powersetCard_subset_cond_mul_le {T J : Finset V} (hTJ : T ⊆ J) {k : ℕ}
    (hkv : k ≤ Fintype.card V) :
    #(((univ : Finset V).powersetCard k).filter (J ⊆ ·)) * (Fintype.card V) ^ (#J - #T) ≤
      (Fintype.card V - #T).choose (k - #T) * k ^ (#J - #T) := by
  by_cases hJk : #J ≤ k
  · rw [card_filter_powersetCard_subset J univ k (subset_univ J) hJk, card_univ]
    exact choose_sub_mul_pow_le (#T) (#J) k (Fintype.card V) (card_le_card hTJ) hJk hkv
  · have hemp : ((univ : Finset V).powersetCard k).filter (J ⊆ ·) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun B hB ↦ by
        rw [mem_filter, mem_powersetCard] at hB; exact hJk ((card_le_card hB.2).trans_eq hB.1.2)
    rw [hemp, card_empty, Nat.zero_mul]; exact Nat.zero_le _

private lemma card_filter_powersetCard_subset_mul_le (J : Finset V) {k : ℕ}
    (hkv : k ≤ Fintype.card V) :
    #(((univ : Finset V).powersetCard k).filter (J ⊆ ·)) * (Fintype.card V) ^ #J ≤
      (Fintype.card V).choose k * k ^ #J := by
  simpa using card_filter_powersetCard_subset_cond_mul_le (empty_subset J) hkv

/-- Real containment probability bound for a subset `J` in a uniform `k`-subset of `V`. -/
theorem card_filter_powersetCard_subset_div_le (J : Finset V) {k : ℕ}
    (hkv : k ≤ Fintype.card V) (hv : 0 < Fintype.card V) :
    ((((univ : Finset V).powersetCard k).filter (J ⊆ ·)).card : ℝ) /
        ((Fintype.card V).choose k : ℝ) ≤
      ((k : ℝ) / (Fintype.card V : ℝ)) ^ #J := by
  rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hkv))
    (pow_pos (Nat.cast_pos.mpr hv) #J)]
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_comm ((k : ℝ) ^ #J)] using
    (Nat.cast_le (α := ℝ)).mpr (card_filter_powersetCard_subset_mul_le J hkv)

/-- Real conditional containment probability bound for `J` given `T ⊆ J` with `#T = t`. -/
theorem card_filter_powersetCard_subset_cond_div_le {T J : Finset V} (hTJ : T ⊆ J) {t k : ℕ}
    (hT : #T = t) (hkv : k ≤ Fintype.card V) (hv : 0 < Fintype.card V) :
    ((((univ : Finset V).powersetCard k).filter (J ⊆ ·)).card : ℝ) /
        (((Fintype.card V - t).choose (k - t) : ℝ)) ≤
      ((k : ℝ) / (Fintype.card V : ℝ)) ^ (#J - t) := by
  rw [div_pow, div_le_div_iff₀
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkv t)))
    (pow_pos (Nat.cast_pos.mpr hv) (#J - t)), ← hT]
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_comm ((k : ℝ) ^ (#J - #T))] using
    (Nat.cast_le (α := ℝ)).mpr (card_filter_powersetCard_subset_cond_mul_le hTJ hkv)

end HypergeometricBounds

/-- The pair overlap count `M_{T,S}(B)`, counting `g : G` with `g • S ⊆ B` and `g • S ≠ T`. -/
noncomputable def pairOverlapCount (G : Type*) [Group G] [Fintype G] {V : Type*}
    [DecidableEq V] [MulAction G V] (T S B : Finset V) : ℕ :=
  by classical exact ((univ : Finset G).filter (fun g ↦ g • S ⊆ B ∧ g • S ≠ T)).card

/-- Definitional unfolding of `pairOverlapCount`. -/
lemma pairOverlapCount_def (G : Type*) [Group G] [Fintype G] {V : Type*} [DecidableEq V]
    [MulAction G V] (T S B : Finset V) :
    pairOverlapCount G T S B =
      by classical exact ((univ : Finset G).filter (fun g ↦ g • S ⊆ B ∧ g • S ≠ T)).card := by rfl

section PairOverlapProps
variable {G V : Type*} [Group G] [Fintype G] [DecidableEq V] [MulAction G V]

lemma pairOverlapCount_eq_card_filter (T S B : Finset V) :
    pairOverlapCount G T S B = ((univ : Finset G).filter (fun g ↦ g • S ⊆ B ∧ g • S ≠ T)).card :=
  by rw [pairOverlapCount_def]

lemma pairOverlapCount_le_card (T S B : Finset V) : pairOverlapCount G T S B ≤ Fintype.card G := by
  rw [pairOverlapCount_eq_card_filter]; exact (card_filter_le _ _).trans_eq card_univ

@[simp] lemma pairOverlapCount_self_of_subsingleton [Subsingleton G] (T B : Finset V) :
    pairOverlapCount G T T B = 0 := by
  rw [pairOverlapCount_eq_card_filter, card_eq_zero, eq_empty_iff_forall_notMem]
  intro g hg; exact (mem_filter.mp hg).2.2 (by rw [Subsingleton.elim g 1, one_smul])

/-- Equivariance of `pairOverlapCount` under simultaneous group translation. -/
@[simp, grind =]
theorem pairOverlapCount_smul (g : G) (T S B : Finset V) :
    pairOverlapCount G (g • T) (g • S) (g • B) = pairOverlapCount G T S B := by
  rw [pairOverlapCount_eq_card_filter, pairOverlapCount_eq_card_filter]
  refine card_nbij' (fun h ↦ g⁻¹ * h * g) (fun h ↦ g * h * g⁻¹) ?_ ?_
    (fun _ _ ↦ by simp [mul_assoc]) (fun _ _ ↦ by simp [mul_assoc])
  · intro h hh; rw [mem_coe, mem_filter] at hh ⊢
    refine ⟨mem_univ _, ?_, fun heq ↦ hh.2.2 ?_⟩
    · have hsub : (g * (g⁻¹ * h * g)) • S ⊆ g • B := by simpa [mul_assoc, mul_smul] using hh.2.1
      rwa [mul_smul, smul_finset_subset_smul_finset_iff] at hsub
    · calc h • (g • S) = g • ((g⁻¹ * h * g) • S) := by simp [mul_assoc, mul_smul]
        _ = g • T := by rw [heq]
  · intro h hh; rw [mem_coe, mem_filter] at hh ⊢
    refine ⟨mem_univ _, ?_, fun heq ↦ hh.2.2 ?_⟩
    · calc (g * h * g⁻¹) • (g • S) = g • (h • S) := by simp [mul_assoc, mul_smul]
        _ ⊆ g • B := smul_finset_subset_smul_finset_iff.mpr hh.2.1
    · simpa [mul_assoc, mul_smul] using congrArg (g⁻¹ • ·) heq

/-- If `S` and `T` lie in distinct `G`-orbits and `g • S ⊆ B`,
then `1 ≤ pairOverlapCount G T S B`. -/
lemma one_le_pairOverlapCount {T S B : Finset V} (horb : ∀ g : G, g • S ≠ T)
    (hex : ∃ g : G, g • S ⊆ B) : 1 ≤ pairOverlapCount G T S B := by
  rw [pairOverlapCount_eq_card_filter]; obtain ⟨g, hg⟩ := hex
  exact card_pos.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hg, horb g⟩⟩
end PairOverlapProps

/-- The separation parameter `α_{k,t}(G) = 𝔼[N(B)]`, the average of `sepExcessCount G t B`
over all `k`-element subsets `B` of `V`. -/
noncomputable def packingAlpha (G V : Type*) [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : ℝ :=
  (∑ B ∈ (univ : Finset V).powersetCard k, (sepExcessCount G t B : ℝ)) /
    ((Fintype.card V).choose k : ℝ)

section PackingAlphaMain
variable (G V : Type*) [Group G] [Fintype G] [Fintype V] [DecidableEq V] [MulAction G V]

/-- Definitional unfolding of `packingAlpha`. -/
lemma packingAlpha_def (k t : ℕ) :
    packingAlpha G V k t =
      (∑ B ∈ (univ : Finset V).powersetCard k, (sepExcessCount G t B : ℝ)) /
        ((Fintype.card V).choose k : ℝ) := by rfl

/-- `packingAlpha G V k t` is always nonnegative. -/
lemma packingAlpha_nonneg (k t : ℕ) : 0 ≤ packingAlpha G V k t := by
  rw [packingAlpha_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Clearing the denominator of `packingAlpha` when `k ≤ Fintype.card V`. -/
lemma packingAlpha_mul_choose_eq {k : ℕ} (t : ℕ) (hk : k ≤ Fintype.card V) :
    packingAlpha G V k t * ((Fintype.card V).choose k : ℝ) =
      ∑ B ∈ (univ : Finset V).powersetCard k, (sepExcessCount G t B : ℝ) := by
  rw [packingAlpha_def, div_mul_cancel₀]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'

/-- Markov upper bound on the number of `k`-subsets of `V` that fail to be `t`-separated. -/
theorem card_filter_not_isTSeparated_le {k : ℕ} (t : ℕ) (hk : k ≤ Fintype.card V)
    [DecidablePred (fun B : Finset V ↦ IsTSeparated G t B)] :
    ((((univ : Finset V).powersetCard k).filter (fun B ↦ ¬ IsTSeparated G t B)).card : ℝ) ≤
      packingAlpha G V k t * ((Fintype.card V).choose k : ℝ) := by
  rw [packingAlpha_mul_choose_eq G V t hk]
  have hle_nat :
      (((univ : Finset V).powersetCard k).filter (fun B ↦ ¬ IsTSeparated G t B)).card ≤
        ∑ B ∈ (univ : Finset V).powersetCard k, sepExcessCount G t B := by
    rw [card_eq_sum_ones]; refine (sum_le_sum fun B hB ↦ Nat.pos_of_ne_zero
      (mt (isTSeparated_iff_sepExcessCount_eq_zero G t B).mpr (mem_filter.mp hB).2)).trans
        (sum_le_sum_of_subset (filter_subset _ _))
  simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hle_nat

/-- Lower bound on the number of `t`-separated `k`-subsets of `V` via `packingAlpha`. -/
theorem one_sub_packingAlpha_mul_choose_le_card_filter_isTSeparated {k : ℕ} (t : ℕ)
    (hk : k ≤ Fintype.card V) [DecidablePred (fun B : Finset V ↦ IsTSeparated G t B)] :
    (1 - packingAlpha G V k t) * ((Fintype.card V).choose k : ℝ) ≤
      ((((univ : Finset V).powersetCard k).filter (fun B ↦ IsTSeparated G t B)).card : ℝ) := by
  have hnat := card_filter_add_card_filter_not (fun B : Finset V ↦ IsTSeparated G t B)
    (s := (univ : Finset V).powersetCard k)
  rw [card_powersetCard, card_univ] at hnat
  have hsplit : ((((univ : Finset V).powersetCard k).filter (fun B ↦ IsTSeparated G t B)).card :
      ℝ) + ((((univ : Finset V).powersetCard k).filter (fun B ↦ ¬ IsTSeparated G t B)).card : ℝ) =
      ((Fintype.card V).choose k : ℝ) := by
    simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → ℝ) hnat
  have hmarkov := card_filter_not_isTSeparated_le G V t hk; linarith

/-- Lower bound on `packingAlpha` in terms of `nonFreeSubsetCount`. -/
theorem choose_mul_nonFreeSubsetCount_div_le_packingAlpha {k t : ℕ} (htk : t ≤ k)
    (hkv : k ≤ Fintype.card V) :
    ((k.choose t : ℝ) * (nonFreeSubsetCount G V t : ℝ)) / ((Fintype.card V).choose t : ℝ) ≤
      packingAlpha G V k t := by
  classical
  let NF := ((univ : Finset V).powersetCard t).filter (fun T ↦ stabilizer G T ≠ ⊥)
  have hdbl : ∑ B ∈ (univ : Finset V).powersetCard k,
        #((B.powersetCard t).filter (fun T ↦ stabilizer G T ≠ ⊥)) =
          nonFreeSubsetCount G V t * (Fintype.card V - t).choose (k - t) := by
    calc ∑ B ∈ (univ : Finset V).powersetCard k,
          #((B.powersetCard t).filter (fun T ↦ stabilizer G T ≠ ⊥))
        = ∑ B ∈ (univ : Finset V).powersetCard k, ∑ T ∈ NF, if T ⊆ B then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ by
            rw [← card_filter]; congr 1; ext T
            simp only [NF, mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
      _ = ∑ T ∈ NF, #(((univ : Finset V).powersetCard k).filter (T ⊆ ·)) := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
      _ = ∑ _T ∈ NF, (Fintype.card V - t).choose (k - t) := sum_congr rfl fun T hT ↦ by
          have hTt : #T = t := (mem_powersetCard.mp (mem_filter.mp hT).1).2
          rw [card_filter_powersetCard_subset T univ k (subset_univ T) (hTt ▸ htk), card_univ, hTt]
      _ = nonFreeSubsetCount G V t * (Fintype.card V - t).choose (k - t) := by
          rw [sum_const, smul_eq_mul, nonFreeSubsetCount_def]
  have hsum_step : nonFreeSubsetCount G V t * (Fintype.card V - t).choose (k - t) ≤
      ∑ B ∈ (univ : Finset V).powersetCard k, sepExcessCount G t B :=
    hdbl ▸ sum_le_sum fun B _ ↦ card_filter_stabilizer_ne_bot_le_sepExcessCount G t B
  have hsumR : (nonFreeSubsetCount G V t : ℝ) * ((Fintype.card V - t).choose (k - t) : ℝ) ≤
      ∑ B ∈ (univ : Finset V).powersetCard k, (sepExcessCount G t B : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hsum_step
  have hchooseR : ((Fintype.card V).choose k : ℝ) * (k.choose t : ℝ) =
      ((Fintype.card V).choose t : ℝ) * ((Fintype.card V - t).choose (k - t) : ℝ) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul htk)
  have hvt_pos : (0 : ℝ) < ((Fintype.card V).choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (htk.trans hkv))
  rw [packingAlpha_def, div_le_div_iff₀ hvt_pos (Nat.cast_pos.mpr (Nat.choose_pos hkv))]
  calc (k.choose t : ℝ) * (nonFreeSubsetCount G V t : ℝ) * ((Fintype.card V).choose k : ℝ)
      = (nonFreeSubsetCount G V t : ℝ) * (((Fintype.card V).choose k : ℝ) * (k.choose t : ℝ)) :=
        by ring
    _ = ((Fintype.card V).choose t : ℝ) *
          ((nonFreeSubsetCount G V t : ℝ) * ((Fintype.card V - t).choose (k - t) : ℝ)) := by
        rw [hchooseR]; ring
    _ ≤ (∑ B ∈ (univ : Finset V).powersetCard k, (sepExcessCount G t B : ℝ)) *
          ((Fintype.card V).choose t : ℝ) := by
        rw [mul_comm _ ((Fintype.card V).choose t : ℝ)]
        exact mul_le_mul_of_nonneg_left hsumR hvt_pos.le

end PackingAlphaMain

@[simp] lemma packingAlpha_of_subsingleton (G V : Type*) [Group G] [Fintype G] [Subsingleton G]
    [Fintype V] [DecidableEq V] [MulAction G V] (k t : ℕ) : packingAlpha G V k t = 0 := by
  simp [packingAlpha_def]

lemma packingAlpha_bot {G : Type*} [Group G] (V : Type*) [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : packingAlpha (⊥ : Subgroup G) V k t = 0 :=
  packingAlpha_of_subsingleton (⊥ : Subgroup G) V k t

/-- Double-counting formula expressing `packingAlpha` as a sum over `g ≠ 1` and
`t`-subsets `T ⊆ V` of `k`-subsets containing `T ∪ g • T`. -/
theorem packingAlpha_eq_sum (G V : Type*) [Group G] [Fintype G] [DecidableEq G] [Fintype V]
    [DecidableEq V] [MulAction G V] (k t : ℕ) :
    packingAlpha G V k t =
      (∑ g ∈ (univ : Finset G).erase 1, ∑ T ∈ (univ : Finset V).powersetCard t,
        ((((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • T ⊆ B)).card : ℝ)) /
        ((Fintype.card V).choose k : ℝ) := by
  rw [packingAlpha_def]; congr 1
  have hnum : ∑ B ∈ (univ : Finset V).powersetCard k, sepExcessCount G t B =
      ∑ g ∈ (univ : Finset G).erase 1, ∑ T ∈ (univ : Finset V).powersetCard t,
        (((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • T ⊆ B)).card := by
    calc ∑ B ∈ (univ : Finset V).powersetCard k, sepExcessCount G t B
        = ∑ B ∈ (univ : Finset V).powersetCard k,
            ∑ g ∈ (univ : Finset G).erase 1, #((B ∩ g • B).powersetCard t) :=
          sum_congr rfl fun _ _ ↦ by rw [sepExcessCount_eq_sum]; simp [card_powersetCard]
      _ = ∑ g ∈ (univ : Finset G).erase 1, ∑ B ∈ (univ : Finset V).powersetCard k,
            #(((univ : Finset V).powersetCard t).filter (fun T ↦ T ∪ g • T ⊆ B)) := by
          rw [sum_comm]; refine sum_congr rfl fun g _ ↦ sum_congr rfl fun B _ ↦
            card_nbij' (fun T' ↦ g⁻¹ • T') (fun T ↦ g • T) (fun T' hT' ↦ ?_) (fun T hT ↦ ?_)
              (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
          · rw [mem_coe, mem_powersetCard] at hT'; rw [mem_coe, mem_filter, mem_powersetCard]
            have hsub := smul_finset_subset_smul_finset_iff (a := g⁻¹).mpr
              (hT'.1.trans inter_subset_right)
            rw [inv_smul_smul] at hsub
            exact ⟨⟨subset_univ _, by rw [card_smul_finset, hT'.2]⟩,
              union_subset hsub (by simpa using hT'.1.trans inter_subset_left)⟩
          · rw [mem_coe, mem_filter, mem_powersetCard] at hT; rw [mem_coe, mem_powersetCard]
            have hsub := union_subset_iff.mp hT.2
            exact ⟨subset_inter hsub.2 (smul_finset_subset_smul_finset_iff.mpr hsub.1),
              by rw [card_smul_finset, hT.1.2]⟩
      _ = ∑ g ∈ (univ : Finset G).erase 1, ∑ T ∈ (univ : Finset V).powersetCard t,
            (((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • T ⊆ B)).card :=
          sum_congr rfl fun _ _ ↦ by simp_rw [card_filter]; rw [sum_comm]
  simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hnum

/-- Conditional expectation `𝔼[M_{T,S}(B) | T ⊆ B]` over `k`-subsets `B ⊆ V` containing `T`. -/
noncomputable def condPairOverlapExp (G V : Type*) [Group G] [Fintype G] [Fintype V]
    [DecidableEq V] [MulAction G V] (k : ℕ) (T S : Finset V) : ℝ :=
  (∑ B ∈ ((univ : Finset V).powersetCard k).filter (T ⊆ ·),
    (pairOverlapCount G T S B : ℝ)) / (((Fintype.card V - #T).choose (k - #T) : ℝ))

/-- The codegree/overlap parameter `β_{k,t}(G) = sup_{#T = #S = t} 𝔼[M_{T,S}(B) | T ⊆ B]`. -/
noncomputable def packingBeta (G V : Type*) [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ T ∈ (univ : Finset V).powersetCard t,
    ∃ S ∈ (univ : Finset V).powersetCard t, r = condPairOverlapExp G V k T S }

section PackingBetaMain
variable (G V : Type*) [Group G] [Fintype G] [Fintype V] [DecidableEq V] [MulAction G V]

/-- Definitional unfolding of `condPairOverlapExp`. -/
lemma condPairOverlapExp_def (k : ℕ) (T S : Finset V) :
    condPairOverlapExp G V k T S =
      (∑ B ∈ ((univ : Finset V).powersetCard k).filter (T ⊆ ·),
        (pairOverlapCount G T S B : ℝ)) /
        (((Fintype.card V - #T).choose (k - #T) : ℝ)) := by rfl

lemma condPairOverlapExp_nonneg (k : ℕ) (T S : Finset V) : 0 ≤ condPairOverlapExp G V k T S := by
  rw [condPairOverlapExp_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Sum-over-group formula for `condPairOverlapExp`. -/
theorem condPairOverlapExp_eq_sum (k : ℕ) (T S : Finset V) :
    condPairOverlapExp G V k T S =
      (∑ g ∈ (univ : Finset G).filter (fun g ↦ g • S ≠ T),
        ((((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • S ⊆ B)).card : ℝ)) /
        (((Fintype.card V - #T).choose (k - #T) : ℝ)) := by
  rw [condPairOverlapExp_def]; congr 1
  have hnum : ∑ B ∈ ((univ : Finset V).powersetCard k).filter (T ⊆ ·),
        pairOverlapCount G T S B = ∑ g ∈ (univ : Finset G).filter (fun g ↦ g • S ≠ T),
        (((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • S ⊆ B)).card := by
    calc ∑ B ∈ ((univ : Finset V).powersetCard k).filter (T ⊆ ·),
            pairOverlapCount G T S B
        = ∑ B ∈ ((univ : Finset V).powersetCard k).filter (T ⊆ ·),
            ∑ g ∈ (univ : Finset G).filter (fun g ↦ g • S ≠ T), if g • S ⊆ B then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ by
            rw [pairOverlapCount_eq_card_filter, ← card_filter]; congr 1; ext g
            simp only [mem_filter, mem_univ, true_and]; tauto
      _ = ∑ g ∈ (univ : Finset G).filter (fun g ↦ g • S ≠ T),
            (((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ g • S ⊆ B)).card := by
          rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
          rw [← card_filter]; congr 1; ext B; simp only [mem_filter, union_subset_iff]; tauto
  simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hnum

/-- Definitional unfolding of `packingBeta`. -/
lemma packingBeta_def (k t : ℕ) :
    packingBeta G V k t =
      sSup { r : ℝ | ∃ T ∈ (univ : Finset V).powersetCard t,
        ∃ S ∈ (univ : Finset V).powersetCard t, r = condPairOverlapExp G V k T S } := by rfl

private lemma bddAbove_packingBeta_set (k t : ℕ) :
    BddAbove { r : ℝ | ∃ T ∈ (univ : Finset V).powersetCard t,
      ∃ S ∈ (univ : Finset V).powersetCard t, r = condPairOverlapExp G V k T S } := by
  have heq : { r : ℝ | ∃ T ∈ (univ : Finset V).powersetCard t,
      ∃ S ∈ (univ : Finset V).powersetCard t, r = condPairOverlapExp G V k T S } =
      (((univ : Finset V).powersetCard t ×ˢ (univ : Finset V).powersetCard t).image
        (fun p ↦ condPairOverlapExp G V k p.1 p.2) : Set ℝ) := by ext r; simp [eq_comm]
  rw [heq]; exact Set.Finite.bddAbove (finite_toSet _)

/-- `packingBeta G V k t` is nonnegative (including when `Fintype.card V < t`). -/
lemma packingBeta_nonneg (k t : ℕ) : 0 ≤ packingBeta G V k t := by
  rw [packingBeta_def]; refine Real.sSup_nonneg ?_
  rintro r ⟨T, -, S, -, rfl⟩; exact condPairOverlapExp_nonneg G V k T S

/-- Upper bound `condPairOverlapExp G V k T S ≤ packingBeta G V k t` for `#T = t` and `#S = t`. -/
theorem condPairOverlapExp_le_packingBeta (k : ℕ) {t : ℕ} {T S : Finset V}
    (hT : #T = t) (hS : #S = t) : condPairOverlapExp G V k T S ≤ packingBeta G V k t := by
  rw [packingBeta_def]
  exact le_csSup (bddAbove_packingBeta_set G V k t)
    ⟨T, mem_powersetCard.mpr ⟨subset_univ T, hT⟩,
      S, mem_powersetCard.mpr ⟨subset_univ S, hS⟩, rfl⟩

/-- Codegree upper bound: if `#T = #S = t`, `k ≤ Fintype.card V`, and `∀ g : G, g • S ≠ T`, then
`#((univ.powersetCard k).filter (T ⊆ · ∧ ∃ g, g • S ⊆ ·)) ≤
packingBeta G V k t * (v - t).choose (k - t)`. -/
theorem card_filter_subset_and_exists_smul_subset_le {t k : ℕ} {T S : Finset V}
    (hT : #T = t) (hS : #S = t) (hkv : k ≤ Fintype.card V) (horb : ∀ g : G, g • S ≠ T) :
    ((((univ : Finset V).powersetCard k).filter
        (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)).card : ℝ) ≤
      packingBeta G V k t * (((Fintype.card V - t).choose (k - t) : ℝ)) := by
  have hle_sum : (((univ : Finset V).powersetCard k).filter
        (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)).card ≤
      ∑ B ∈ ((univ : Finset V).powersetCard k).filter (T ⊆ ·),
        pairOverlapCount G T S B := by
    rw [card_eq_sum_ones]; exact (sum_le_sum fun B hB ↦
      one_le_pairOverlapCount horb (mem_filter.mp hB).2.2).trans
      (sum_le_sum_of_subset fun B hB ↦ by rw [mem_filter] at hB ⊢; exact ⟨hB.1, hB.2.1⟩)
  have hpos : (0 : ℝ) < ((Fintype.card V - t).choose (k - t) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkv t))
  calc ((((univ : Finset V).powersetCard k).filter
          (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)).card : ℝ)
      ≤ condPairOverlapExp G V k T S * (((Fintype.card V - t).choose (k - t) : ℝ)) := by
        rw [condPairOverlapExp_def, hT, div_mul_cancel₀ _ hpos.ne']
        simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hle_sum
    _ ≤ packingBeta G V k t * (((Fintype.card V - t).choose (k - t) : ℝ)) :=
        mul_le_mul_of_nonneg_right (condPairOverlapExp_le_packingBeta G V k hT hS) hpos.le

end PackingBetaMain

/-- For a subsingleton group `G` on a nonempty finite set `V`,
`packingBeta G V k t ≤ k / Fintype.card V`. -/
theorem packingBeta_of_subsingleton (G V : Type*) [Group G] [Fintype G] [Subsingleton G]
    [Fintype V] [DecidableEq V] [MulAction G V] (k t : ℕ) (hv : 0 < Fintype.card V) :
    packingBeta G V k t ≤ (k : ℝ) / (Fintype.card V : ℝ) := by
  rw [packingBeta_def]; refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨T, hT, S, hS, rfl⟩
  rw [mem_powersetCard] at hT hS; rw [condPairOverlapExp_eq_sum]
  rcases eq_or_ne S T with rfl | hne
  · rw [show (univ : Finset G).filter (fun g ↦ g • S ≠ S) = ∅ from
      eq_empty_iff_forall_notMem.mpr fun g hg ↦
        (mem_filter.mp hg).2 (by rw [Subsingleton.elim g 1, one_smul]), sum_empty, zero_div]
    positivity
  · have hfilt : (univ : Finset G).filter (fun g ↦ g • S ≠ T) = {1} := by
      ext g; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim g 1, fun h1 ↦ by simpa [h1] using hne⟩
    rw [hfilt, sum_singleton, one_smul]
    by_cases hkv : k ≤ Fintype.card V
    · by_cases hjk : #(T ∪ S) ≤ k
      · have hlt : t < #(T ∪ S) := by
          by_contra! hle
          exact hne ((eq_of_subset_of_card_le subset_union_right (by omega)).trans
            (eq_of_subset_of_card_le subset_union_left (by omega)).symm)
        have hratio : (k : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hv)]; exact_mod_cast hkv
        have hcond := card_filter_powersetCard_subset_cond_div_le (V := V)
          (T := T) (J := T ∪ S) subset_union_left hT.2 hkv hv
        exact hT.2 ▸ hcond.trans (pow_le_of_le_one (by positivity) hratio (by omega))
      · rw [show ((univ : Finset V).powersetCard k).filter (fun B ↦ T ∪ S ⊆ B) = ∅ from
          eq_empty_iff_forall_notMem.mpr fun B hB ↦ by
            rw [mem_filter, mem_powersetCard] at hB
            exact hjk ((card_le_card hB.2).trans_eq hB.1.2), card_empty, Nat.cast_zero, zero_div]
        positivity
    · rw [powersetCard_eq_empty.mpr (by rw [card_univ]; omega), filter_empty, card_empty,
        Nat.cast_zero, zero_div]; positivity

section ConcreteWitnesses

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

private lemma smul_ofAdd_zmod5 (x : ZMod 5) (B : Finset (ZMod 5)) :
    (Multiplicative.ofAdd x) • B = B.image (fun y ↦ x + y) := by
  ext z; simp only [mem_smul_finset, mem_image]; rfl

/-- On `ZMod 5` under translation by `Multiplicative (ZMod 5)`, `{0, 1}` is `2`-separated
with `sepExcessCount = 0`. -/
theorem isTSeparated_zmod_five_pair :
    IsTSeparated (Multiplicative (ZMod 5)) 2 ({0, 1} : Finset (ZMod 5)) ∧
      sepExcessCount (Multiplicative (ZMod 5)) 2 ({0, 1} : Finset (ZMod 5)) = 0 := by
  have hsep : IsTSeparated (Multiplicative (ZMod 5)) 2 ({0, 1} : Finset (ZMod 5)) := by
    intro g hg; obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hx0 : x ≠ 0 := fun hx ↦ hg (by rw [hx]; rfl)
    rw [smul_ofAdd_zmod5]; rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hx0 rfl)
    all_goals decide
  exact ⟨hsep, (isTSeparated_iff_sepExcessCount_eq_zero _ _ _).mp hsep⟩

/-- On `ZMod 5` under translation by `Multiplicative (ZMod 5)`, `{0, 1, 2}` fails to be
`2`-separated and has `0 < sepExcessCount`. -/
theorem not_isTSeparated_zmod_five_triple :
    ¬ IsTSeparated (Multiplicative (ZMod 5)) 2 ({0, 1, 2} : Finset (ZMod 5)) ∧
      0 < sepExcessCount (Multiplicative (ZMod 5)) 2 ({0, 1, 2} : Finset (ZMod 5)) := by
  have hnot : ¬ IsTSeparated (Multiplicative (ZMod 5)) 2 ({0, 1, 2} : Finset (ZMod 5)) := by
    intro h; have hlt := h (Multiplicative.ofAdd (1 : ZMod 5)) (by decide)
    rw [smul_ofAdd_zmod5] at hlt; revert hlt; decide
  exact ⟨hnot, Nat.pos_of_ne_zero fun h0 ↦ hnot
    ((isTSeparated_iff_sepExcessCount_eq_zero _ _ _).mpr h0)⟩

/-- The `Multiplicative (ZMod 5)`-orbit of `{0, 1}` is a free invariant `2`-`(5, 2, 1)`-packing
of cardinality `5`. -/
theorem isFreeInvariantTPacking_orbit_zmod_five :
    let B := (univ : Finset (Multiplicative (ZMod 5))).image (· • ({0, 1} : Finset (ZMod 5)))
    B.IsFreeInvariantTPacking (Multiplicative (ZMod 5)) 2 5 2 ∧ #B = 5 := by
  have hsep := isTSeparated_zmod_five_pair.1
  have hcard : #({0, 1} : Finset (ZMod 5)) = 2 := by decide
  refine ⟨hsep.isFreeInvariantTPacking_orbit hcard (by decide) (ZMod.card 5), ?_⟩
  rw [hsep.card_orbit (by rw [hcard]), Fintype.card_multiplicative, ZMod.card]

/-- On `ZMod 5` under cyclic translation (`k = 3`, `t = 2`), `0 < packingAlpha`. -/
theorem packingAlpha_zmod_five_pos :
    0 < packingAlpha (Multiplicative (ZMod 5)) (ZMod 5) 3 2 := by
  rw [packingAlpha_def]; exact div_pos (lt_of_lt_of_le
    (Nat.cast_pos.mpr not_isTSeparated_zmod_five_triple.2) (single_le_sum (fun _ _ ↦
      Nat.cast_nonneg _) (mem_powersetCard.mpr ⟨subset_univ _, by decide⟩)))
    (by rw [ZMod.card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by decide)))

/-- On `ZMod 5` under cyclic translation (`k = 3`, `t = 2`), `0 < packingBeta`. -/
theorem packingBeta_zmod_five_pos :
    0 < packingBeta (Multiplicative (ZMod 5)) (ZMod 5) 3 2 := by
  let T : Finset (ZMod 5) := {0, 1}; let S : Finset (ZMod 5) := {0, 2}
  let B : Finset (ZMod 5) := {0, 1, 2}
  have hT : #T = 2 := by decide
  have hS : #S = 2 := by decide
  have hMpos : 1 ≤ pairOverlapCount (Multiplicative (ZMod 5)) T S B := by
    rw [pairOverlapCount_eq_card_filter]
    refine card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩ <;> · rw [one_smul]; decide
  have hsum : (0 : ℝ) < ∑ β ∈ ((univ : Finset (ZMod 5)).powersetCard 3).filter (T ⊆ ·),
      (pairOverlapCount (Multiplicative (ZMod 5)) T S β : ℝ) := lt_of_lt_of_le
    (Nat.cast_pos.mpr hMpos) (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
      (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, by decide⟩))
  have hden : (0 : ℝ) < ((Fintype.card (ZMod 5) - #T).choose (3 - #T) : ℝ) := by
    rw [ZMod.card, hT]; exact Nat.cast_pos.mpr (Nat.choose_pos (by decide))
  exact lt_of_lt_of_le (by rw [condPairOverlapExp_def]; exact div_pos hsum hden)
    (condPairOverlapExp_le_packingBeta _ _ 3 hT hS)

end ConcreteWitnesses

end Papers.arxiv_2610_10973
