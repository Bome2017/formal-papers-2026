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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2610_10973.MainTheorems

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Dihedral Group Action on `ZMod v` and Non-Semiregular `G`-Invariant Packings

Formalizes the non-semiregular dihedral group application of `arXiv:2610.10973`: the natural action
of `DihedralGroup v` on `ZMod v` by rotations and reflections, the exact pair-transporter count
`card_filter_dihedralGroup_smul_eq`, the `O(1 / v)` codegree bound
`packingBeta_dihedralGroup_zmod_le` (`2 ≤ t < k`), the `O(1 / v)` separation bound
`packingAlpha_dihedralGroup_zmod_le` (`3 ≤ t < k`), the resulting asymptotic optimality of free
`DihedralGroup v`-invariant `t`-`(v, k, 1)`-packings for `k > t ≥ 3`
(`freeInvariantPackingNum_dihedralGroup_zmod_bounds`,
`tendsto_freeInvariantPackingNum_dihedralGroup_zmod_div_choose`), the `t = 2` reflection
obstruction (`nonFreeSubsetCount_dihedralGroup_zmod_two`,
`freeInvariantPackingNum_dihedralGroup_zmod_two_eq_zero`), and concrete non-semiregular
realizations (`dihedral_five_witness`, `dihedral_packing_bounds_witness`).

The asymptotic lower bounds for `t ≥ 3` invoke `le_freeInvariantPackingNum_of_packingBeta_le`
(which depends on Kahn's asymptotic chromatic index pillar `MultiHypergraph.kahn_chromaticIndex`);
all action identities, separation and codegree upper bounds, and `t = 2` vanishing theorems are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_10973.instMulActionDihedralGroupZMod`,
  `Papers.arxiv_2610_10973.dihedralGroup_smul_def`,
  `Papers.arxiv_2610_10973.dihedralGroup_r_smul`,
  `Papers.arxiv_2610_10973.dihedralGroup_sr_smul`: scoped action of `DihedralGroup v` on
  `ZMod v` by rotations `r i • x = x - i` and reflections `sr i • x = i - x`.
- `Papers.arxiv_2610_10973.card_filter_dihedralGroup_smul_eq`: for `[NeZero v]`, exactly two
  elements of `DihedralGroup v` map `x` to `y`.
- `Papers.arxiv_2610_10973.packingBeta_dihedralGroup_zmod_le`: explicit `O(1 / v)` upper bound
  on `packingBeta (DihedralGroup v) (ZMod v) k t` for `2 ≤ t < k`.
- `Papers.arxiv_2610_10973.packingAlpha_dihedralGroup_zmod_le`: `O(1 / v)` upper bound on
  `packingAlpha (DihedralGroup v) (ZMod v) k t` for `3 ≤ t < k`.
- `Papers.arxiv_2610_10973.freeInvariantPackingNum_dihedralGroup_zmod_bounds`,
  `Papers.arxiv_2610_10973.tendsto_freeInvariantPackingNum_dihedralGroup_zmod_div_choose`:
  threshold and limit forms of asymptotic optimality for `DihedralGroup v`-invariant packings when
  `3 ≤ t < k`.
- `Papers.arxiv_2610_10973.nonFreeSubsetCount_dihedralGroup_zmod_two`,
  `Papers.arxiv_2610_10973.freeInvariantPackingNum_dihedralGroup_zmod_two_eq_zero`: every
  `2`-subset of `ZMod v` is fixed by a reflection, forcing `freeInvariantPackingNum = 0` for
  `t = 2`.
- `Papers.arxiv_2610_10973.dihedral_five_witness`,
  `Papers.arxiv_2610_10973.dihedral_packing_bounds_witness`: concrete non-semiregular
  realizations on `DihedralGroup 5` and `DihedralGroup v`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Section 6, lines
  1207–1227 (dihedral group application for `t ≥ 3` and `t = 2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction DihedralGroup
open scoped Finset Pointwise Multiplicative

section DihedralAction

/-- Scoped action of `DihedralGroup v` on `ZMod v` by rotations `r i • x = x - i` and reflections
`sr i • x = i - x`. -/
scoped instance instMulActionDihedralGroupZMod (v : ℕ) : MulAction (DihedralGroup v) (ZMod v) where
  smul
    | r i, x => x - i
    | sr i, x => i - x
  one_smul x := by change x - 0 = x; ring
  mul_smul g h x := by
    cases g with
    | r i =>
      cases h with
      | r j => change x - (i + j) = (x - j) - i; ring
      | sr j => change (j - i) - x = (j - x) - i; ring
    | sr i =>
      cases h with
      | r j => change (i + j) - x = i - (x - j); ring
      | sr j => change x - (j - i) = i - (j - x); ring

/-- Definitional evaluation of the action of `DihedralGroup v` on `ZMod v`. -/
lemma dihedralGroup_smul_def {v : ℕ} (g : DihedralGroup v) (x : ZMod v) :
    g • x = match g with | r i => x - i | sr i => i - x := by
  cases g <;> rfl

/-- Rotation action of `DihedralGroup v` on `ZMod v`: `r i • x = x - i`. -/
@[simp, grind =]
lemma dihedralGroup_r_smul {v : ℕ} (i x : ZMod v) : r i • x = x - i := rfl

/-- Reflection action of `DihedralGroup v` on `ZMod v`: `sr i • x = i - x`. -/
@[simp, grind =]
lemma dihedralGroup_sr_smul {v : ℕ} (i x : ZMod v) : sr i • x = i - x := rfl

/-- For `[NeZero v]` and any `x, y : ZMod v`, exactly two elements of `DihedralGroup v` map `x` to
`y` (namely `r (x - y)` and `sr (x + y)`). -/
theorem card_filter_dihedralGroup_smul_eq (v : ℕ) [NeZero v] (x y : ZMod v) :
    #((univ : Finset (DihedralGroup v)).filter (fun g ↦ g • x = y)) = 2 := by
  have hfilt : (univ : Finset (DihedralGroup v)).filter (fun g ↦ g • x = y) =
      {r (x - y), sr (x + y)} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases g with
    | r i =>
      simp only [dihedralGroup_r_smul, r.injEq, reduceCtorEq, or_false]
      exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩
    | sr i =>
      simp only [dihedralGroup_sr_smul, reduceCtorEq, sr.injEq, false_or]
      exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩
  rw [hfilt, card_pair (by intro h; cases h)]

end DihedralAction

section DihedralBounds

private lemma sr_sr_smul {v : ℕ} (i x : ZMod v) : sr i • (sr i • x) = x := by
  rw [dihedralGroup_sr_smul, dihedralGroup_sr_smul]; ring

private lemma mem_smul_finset_sr {v : ℕ} (i : ZMod v) (T : Finset (ZMod v)) (x : ZMod v) :
    x ∈ sr i • T ↔ sr i • x ∈ T := by
  rw [mem_smul_finset]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ by rwa [show sr i • x = y by rw [← heq]; exact sr_sr_smul i y],
    fun hx ↦ ⟨sr i • x, hx, sr_sr_smul i x⟩⟩

/-- Codegree bound for `DihedralGroup v` acting on `ZMod v` when `2 ≤ t < k`:
`packingBeta (DihedralGroup v) (ZMod v) k t ≤ (2 * t ^ 2 * k + 2 * k ^ t) / v`. -/
theorem packingBeta_dihedralGroup_zmod_le (v : ℕ) [NeZero v] {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    packingBeta (DihedralGroup v) (ZMod v) k t ≤
      ((2 : ℝ) * (t : ℝ) ^ 2 * (k : ℝ) + 2 * (k : ℝ) ^ t) / (v : ℝ) := by
  classical
  rw [packingBeta_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro val ⟨T, hT, S, hS, rfl⟩
  rw [mem_powersetCard] at hT hS
  rw [condPairOverlapExp_eq_sum]
  by_cases hkv : k ≤ Fintype.card (ZMod v)
  · have hv_pos : 0 < Fintype.card (ZMod v) := by omega
    have hv_real_pos : (0 : ℝ) < Fintype.card (ZMod v) := Nat.cast_pos.mpr hv_pos
    have hv1 : (1 : ℝ) ≤ Fintype.card (ZMod v) := by exact_mod_cast hv_pos
    have hkr_le_one : (k : ℝ) / (Fintype.card (ZMod v) : ℝ) ≤ 1 := by
      rw [div_le_one hv_real_pos]; exact_mod_cast hkv
    let A := (univ : Finset (DihedralGroup v)).filter (fun g ↦ g • S ≠ T)
    let A₁ := A.filter (fun g ↦ ¬ Disjoint (g • S) T)
    let A₂ := A.filter (fun g ↦ Disjoint (g • S) T)
    let term := fun g : DihedralGroup v ↦
      ((((univ : Finset (ZMod v)).powersetCard k).filter (fun B ↦ T ∪ g • S ⊆ B)).card : ℝ) /
        (((Fintype.card (ZMod v) - #T).choose (k - #T) : ℝ))
    have hcard_A₁ : #A₁ ≤ 2 * t ^ 2 := by
      let U := (T ×ˢ S).biUnion
        (fun p ↦ (univ : Finset (DihedralGroup v)).filter (fun g ↦ g • p.2 = p.1))
      have hsub : A₁ ⊆ U := fun g hg ↦ by
        obtain ⟨x, hxgS, hxT⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hg).2
        obtain ⟨y, hyS, rfl⟩ := mem_smul_finset.mp hxgS
        exact mem_biUnion.mpr ⟨(g • y, y), mem_product.mpr ⟨hxT, hyS⟩,
          mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      calc #A₁ ≤ #U := card_le_card hsub
        _ ≤ ∑ p ∈ T ×ˢ S,
              #((univ : Finset (DihedralGroup v)).filter (fun g ↦ g • p.2 = p.1)) :=
            card_biUnion_le
        _ = 2 * t ^ 2 := by
            rw [sum_congr rfl fun p _ ↦ card_filter_dihedralGroup_smul_eq v p.2 p.1,
              sum_const, smul_eq_mul, card_product, hT.2, hS.2, pow_two]; ring
    have hcard_A₂ : #A₂ ≤ 2 * Fintype.card (ZMod v) :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans
        (by rw [card_univ, DihedralGroup.card, ZMod.card]))
    have hterm_le : ∀ g ∈ A,
        term g ≤ ((k : ℝ) / (Fintype.card (ZMod v) : ℝ)) ^ (#(T ∪ g • S) - t) := fun g _ ↦ by
      dsimp only [term]; rw [hT.2]
      exact card_filter_powersetCard_subset_cond_div_le (V := ZMod v)
        subset_union_left hT.2 hkv hv_pos
    have hsum_A₁ : ∑ g ∈ A₁, term g ≤
        (2 : ℝ) * (t : ℝ) ^ 2 * (k : ℝ) / (Fintype.card (ZMod v) : ℝ) := by
      have hterm₁ : ∀ g ∈ A₁, term g ≤ (k : ℝ) / (Fintype.card (ZMod v) : ℝ) := fun g hg ↦ by
        have hgA := (mem_filter.mp hg).1
        have hge : t + 1 ≤ #(T ∪ g • S) := by
          by_contra! hle
          have hTsub := eq_of_subset_of_card_le (subset_union_left (s₁ := T) (s₂ := g • S))
            (by rw [hT.2]; omega)
          exact (mem_filter.mp hgA).2 (eq_of_subset_of_card_le (hTsub ▸ subset_union_right)
            (by rw [card_smul_finset, hT.2, hS.2]))
        exact (hterm_le g hgA).trans (pow_le_of_le_one (by positivity) hkr_le_one (by omega))
      calc ∑ g ∈ A₁, term g ≤ (#A₁ : ℝ) * ((k : ℝ) / (Fintype.card (ZMod v) : ℝ)) := by
            simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm₁
        _ ≤ ((2 * t ^ 2 : ℕ) : ℝ) * ((k : ℝ) / (Fintype.card (ZMod v) : ℝ)) := by gcongr
        _ = (2 : ℝ) * (t : ℝ) ^ 2 * (k : ℝ) / (Fintype.card (ZMod v) : ℝ) := by push_cast; ring
    have hsum_A₂ : ∑ g ∈ A₂, term g ≤ 2 * (k : ℝ) ^ t / (Fintype.card (ZMod v) : ℝ) := by
      have hterm₂ : ∀ g ∈ A₂, term g ≤ ((k : ℝ) / (Fintype.card (ZMod v) : ℝ)) ^ t := fun g hg ↦ by
        have hcard : #(T ∪ g • S) = t + t := by
          rw [card_union_of_disjoint (mem_filter.mp hg).2.symm, card_smul_finset, hT.2, hS.2]
        have h := hterm_le g (mem_filter.mp hg).1
        rwa [hcard, Nat.add_sub_cancel] at h
      have hv_pow : (Fintype.card (ZMod v) : ℝ) ≤ (Fintype.card (ZMod v) : ℝ) ^ (t - 1) :=
        le_self_pow₀ hv1 (by omega)
      calc ∑ g ∈ A₂, term g ≤ (#A₂ : ℝ) * ((k : ℝ) / (Fintype.card (ZMod v) : ℝ)) ^ t := by
            simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm₂
        _ ≤ (2 * (Fintype.card (ZMod v) : ℝ)) * ((k : ℝ) / (Fintype.card (ZMod v) : ℝ)) ^ t := by
            gcongr; exact_mod_cast hcard_A₂
        _ = 2 * (k : ℝ) ^ t / (Fintype.card (ZMod v) : ℝ) ^ (t - 1) := by
            rw [div_pow, show (Fintype.card (ZMod v) : ℝ) ^ t =
                (Fintype.card (ZMod v) : ℝ) ^ (t - 1) * (Fintype.card (ZMod v) : ℝ) by
              conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]]
            field_simp
        _ ≤ 2 * (k : ℝ) ^ t / (Fintype.card (ZMod v) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hv_real_pos hv_pow
    rw [sum_div, ← sum_filter_add_sum_filter_not A (fun g ↦ Disjoint (g • S) T), add_comm]
    calc (∑ g ∈ A₁, term g) + (∑ g ∈ A₂, term g)
        ≤ (2 : ℝ) * (t : ℝ) ^ 2 * (k : ℝ) / (Fintype.card (ZMod v) : ℝ) +
            2 * (k : ℝ) ^ t / (Fintype.card (ZMod v) : ℝ) := add_le_add hsum_A₁ hsum_A₂
      _ = ((2 : ℝ) * (t : ℝ) ^ 2 * (k : ℝ) + 2 * (k : ℝ) ^ t) / (v : ℝ) := by
          rw [ZMod.card]; ring
  · rw [powersetCard_eq_empty.mpr (by rw [card_univ]; omega)]
    simp only [filter_empty, card_empty, Nat.cast_zero, sum_const_zero, zero_div]; positivity

private lemma card_filter_sr_fix_le_two (v : ℕ) [NeZero v] (i : ZMod v) :
    #((univ : Finset (ZMod v)).filter (fun x ↦ sr i • x = x)) ≤ 2 := by
  let F := (univ : Finset (ZMod v)).filter (fun x ↦ sr i • x = x)
  change #F ≤ 2
  rcases F.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, card_empty]; omega
  · have hx₀_add : x₀ + x₀ = i := by
      have h : i - x₀ = x₀ := (mem_filter.mp hx₀).2
      calc x₀ + x₀ = (i - x₀) + x₀ := by nth_rw 1 [← h]
        _ = i := by ring
    let y₀ : ZMod v := x₀ + ((v / 2 : ℕ) : ZMod v)
    have hsub : F ⊆ {x₀, y₀} := fun x hx ↦ by
      have hx_add : x + x = i := by
        have h : i - x = x := (mem_filter.mp hx).2
        calc x + x = (i - x) + x := by nth_rw 1 [← h]
          _ = i := by ring
      let z : ZMod v := x - x₀
      have hz2 : z + z = 0 := by
        dsimp only [z]; calc (x - x₀) + (x - x₀) = (x + x) - (x₀ + x₀) := by ring
          _ = 0 := by rw [hx_add, hx₀_add, sub_self]
      have hval_add : (z.val + z.val) % v = 0 := by
        have h0 : (z + z).val = 0 := by rw [hz2]; exact ZMod.val_zero
        rwa [ZMod.val_add] at h0
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval_add
      have hq_lt : q < 2 := by have := ZMod.val_lt z; nlinarith
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact (sub_eq_zero.mp ((ZMod.val_eq_zero z).mp (by omega))) ▸ mem_insert_self _ _
      · have hzy : z = ((v / 2 : ℕ) : ZMod v) := by
          rw [← show z.val = v / 2 by omega, ZMod.natCast_zmod_val]
        have hxy : x = y₀ := by dsimp only [y₀]; rw [← hzy]; dsimp only [z]; ring
        exact mem_insert_of_mem (mem_singleton.mpr hxy)
    exact (card_le_card hsub).trans card_le_two

private def srFixSet {v : ℕ} (i : ZMod v) (T : Finset (ZMod v)) : Finset (ZMod v) :=
  T.filter (fun x ↦ sr i • x = x)

private def srCycSet {v : ℕ} (i : ZMod v) (T : Finset (ZMod v)) : Finset (ZMod v) :=
  T.filter (fun x ↦ sr i • x ∈ T ∧ sr i • x ≠ x)

private def srHalfSet {v : ℕ} (i : ZMod v) (T : Finset (ZMod v)) : Finset (ZMod v) :=
  (srCycSet i T).filter (fun x ↦ x.val < (sr i • x).val)

private def srRemSet {v : ℕ} (i : ZMod v) (T : Finset (ZMod v)) : Finset (ZMod v) :=
  T.filter (fun x ↦ sr i • x ∉ T)

private lemma sr_cyc_card_eq_two_mul_half (v : ℕ) [NeZero v] (i : ZMod v) (T : Finset (ZMod v)) :
    #(srCycSet i T) = 2 * #(srHalfSet i T) := by
  let H := srHalfSet i T
  let H' := (srCycSet i T).filter (fun x ↦ (sr i • x).val < x.val)
  have hdisj : Disjoint H H' := disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2; omega
  have hunion : H ∪ H' = srCycSet i T := by
    ext x; simp only [mem_union, H, H', srHalfSet, mem_filter]
    refine ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
    have hval_ne : x.val ≠ (sr i • x).val := fun hv ↦
      (mem_filter.mp hx).2.2.symm (ZMod.val_injective v hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hgt⟩
  have hflip : ∀ x ∈ srCycSet i T, sr i • x ∈ srCycSet i T := fun x hx ↦ by
    have h := mem_filter.mp hx
    exact mem_filter.mpr ⟨h.2.1, by rw [sr_sr_smul]; exact h.1,
      fun heq ↦ h.2.2 (by rw [sr_sr_smul] at heq; exact heq.symm)⟩
  have hbij : #H' = #H := by
    refine card_nbij' (fun x ↦ sr i • x) (fun x ↦ sr i • x) ?_ ?_
      (fun x _ ↦ sr_sr_smul i x) (fun x _ ↦ sr_sr_smul i x)
    · intro x hx; rw [mem_coe] at hx ⊢
      dsimp only [H'] at hx; dsimp only [H, srHalfSet]; rw [mem_filter] at hx ⊢
      exact ⟨hflip x hx.1, by rw [sr_sr_smul]; exact hx.2⟩
    · intro x hx; rw [mem_coe] at hx ⊢
      dsimp only [H, srHalfSet] at hx; dsimp only [H']; rw [mem_filter] at hx ⊢
      exact ⟨hflip x hx.1, by rw [sr_sr_smul]; exact hx.2⟩
  rw [← hunion, card_union_of_disjoint hdisj, hbij, two_mul]

private lemma sr_split_cards (v : ℕ) [NeZero v] (i : ZMod v) {t : ℕ} {T : Finset (ZMod v)}
    (hT : #T = t) :
    #(srFixSet i T) + 2 * #(srHalfSet i T) + #(srRemSet i T) = t ∧
      #(srFixSet i T) ≤ 2 ∧
      #(T ∪ sr i • T) = #(srFixSet i T) + 2 * #(srHalfSet i T) + 2 * #(srRemSet i T) := by
  have hfix_le : #(srFixSet i T) ≤ 2 :=
    (card_le_card fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans
      (card_filter_sr_fix_le_two v i)
  have hpart1 : srFixSet i T ∪ srCycSet i T = T.filter (fun x ↦ sr i • x ∈ T) := by
    ext x; simp only [mem_union, srFixSet, srCycSet, mem_filter]
    constructor
    · rintro (⟨hxT, hfix⟩ | ⟨hxT, hin, _⟩)
      · exact ⟨hxT, by rwa [hfix]⟩
      · exact ⟨hxT, hin⟩
    · rintro ⟨hxT, hin⟩
      by_cases heq : sr i • x = x
      · exact Or.inl ⟨hxT, heq⟩
      · exact Or.inr ⟨hxT, hin, heq⟩
  have hdisj1 : Disjoint (srFixSet i T) (srCycSet i T) := disjoint_left.mpr fun x hx₁ hx₂ ↦
    (mem_filter.mp hx₂).2.2 (mem_filter.mp hx₁).2
  have hpart2 : T.filter (fun x ↦ sr i • x ∈ T) ∪ srRemSet i T = T := by
    ext x; simp only [mem_union, srRemSet, mem_filter]; tauto
  have hdisj2 : Disjoint (T.filter (fun x ↦ sr i • x ∈ T)) (srRemSet i T) :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦ (mem_filter.mp hx₂).2 (mem_filter.mp hx₁).2
  have hinter : T ∩ sr i • T = T.filter (fun x ↦ sr i • x ∈ T) := by
    ext x; simp only [mem_inter, mem_smul_finset_sr, mem_filter]
  have hcyc := sr_cyc_card_eq_two_mul_half v i T
  have hsum_card : #(srFixSet i T) + 2 * #(srHalfSet i T) + #(srRemSet i T) = t := by
    rw [← hcyc, ← card_union_of_disjoint hdisj1, hpart1, ← card_union_of_disjoint hdisj2,
      hpart2, hT]
  refine ⟨hsum_card, hfix_le, ?_⟩
  have hadd := card_union_add_card_inter T (sr i • T)
  rw [card_smul_finset, hT, hinter, ← hpart1, card_union_of_disjoint hdisj1, hcyc] at hadd
  omega

private lemma sr_slice_card_le (v : ℕ) [NeZero v] (i : ZMod v) (t a b c : ℕ) :
    #(((univ : Finset (ZMod v)).powersetCard t).filter
        (fun T ↦ (#(srFixSet i T), #(srHalfSet i T), #(srRemSet i T)) = (a, b, c))) ≤
      4 * v ^ (b + c) := by
  classical
  let Fix := (univ : Finset (ZMod v)).filter (fun x ↦ sr i • x = x)
  let decode : Finset (ZMod v) × Finset (ZMod v) × Finset (ZMod v) → Finset (ZMod v) :=
    fun q ↦ q.1 ∪ q.2.1 ∪ q.2.1.image (fun x ↦ sr i • x) ∪ q.2.2
  let D := Fix.powersetCard a ×ˢ
    (univ : Finset (ZMod v)).powersetCard b ×ˢ (univ : Finset (ZMod v)).powersetCard c
  have hsub : ((univ : Finset (ZMod v)).powersetCard t).filter
        (fun T ↦ (#(srFixSet i T), #(srHalfSet i T), #(srRemSet i T)) = (a, b, c)) ⊆
      D.image decode := fun T hT ↦ by
    have hfT := (mem_filter.mp hT).2
    refine mem_image.mpr ⟨(srFixSet i T, srHalfSet i T, srRemSet i T), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun x hx ↦
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, congrArg Prod.fst hfT⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, congrArg (Prod.fst ∘ Prod.snd) hfT⟩,
          mem_powersetCard.mpr ⟨subset_univ _, congrArg (Prod.snd ∘ Prod.snd) hfT⟩⟩⟩
    · dsimp only [decode]; ext x
      simp only [mem_union, mem_image, srFixSet, srHalfSet, srCycSet, srRemSet, mem_filter]
      refine ⟨by rintro (((⟨hxT, _⟩ | ⟨⟨hxT, _⟩, _⟩) | ⟨y, ⟨⟨_, hy_in, _⟩, _⟩, rfl⟩) |
          ⟨hxT, _⟩) <;> assumption, fun hxT ↦ ?_⟩
      by_cases hxin : sr i • x ∈ T
      · by_cases hxeq : sr i • x = x
        · exact Or.inl (Or.inl (Or.inl ⟨hxT, hxeq⟩))
        · have hval_ne : x.val ≠ (sr i • x).val :=
            fun hv ↦ hxeq (ZMod.val_injective v hv).symm
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hxT, hxin, hxeq⟩, hlt⟩))
          · exact Or.inl (Or.inr ⟨sr i • x, ⟨⟨hxin, by rwa [sr_sr_smul],
              fun h ↦ hxeq (by rw [sr_sr_smul] at h; exact h.symm)⟩,
              by rwa [sr_sr_smul]⟩, sr_sr_smul i x⟩)
      · exact Or.inr ⟨hxT, hxin⟩
  have hFix_pow : (Fix.powersetCard a).card ≤ 4 := by
    rw [card_powersetCard]
    calc (#Fix).choose a ≤ 2 ^ #Fix := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (card_filter_sr_fix_le_two v i)
      _ = 4 := by decide
  have hch_b : ((univ : Finset (ZMod v)).powersetCard b).card ≤ v ^ b := by
    rw [card_powersetCard, card_univ, ZMod.card]; exact Nat.choose_le_pow v b
  have hch_c : ((univ : Finset (ZMod v)).powersetCard c).card ≤ v ^ c := by
    rw [card_powersetCard, card_univ, ZMod.card]; exact Nat.choose_le_pow v c
  calc #(((univ : Finset (ZMod v)).powersetCard t).filter
          (fun T ↦ (#(srFixSet i T), #(srHalfSet i T), #(srRemSet i T)) = (a, b, c)))
      ≤ #(D.image decode) := card_le_card hsub
    _ ≤ #D := card_image_le
    _ = (Fix.powersetCard a).card * (((univ : Finset (ZMod v)).powersetCard b).card *
          ((univ : Finset (ZMod v)).powersetCard c).card) := by simp [D, card_product]
    _ ≤ 4 * (v ^ b * v ^ c) := Nat.mul_le_mul hFix_pow (Nat.mul_le_mul hch_b hch_c)
    _ = 4 * v ^ (b + c) := by rw [pow_add]

private lemma dihedral_reflection_sum_le (v : ℕ) [NeZero v] {k t : ℕ} (ht : 3 ≤ t) (htk : t < k)
    (hkv : k ≤ v) :
    (∑ i : ZMod v, ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t,
        ((((univ : Finset (ZMod v)).powersetCard k).filter
          (fun B ↦ T ∪ sr i • T ⊆ B)).card : ℝ)) / (v.choose k : ℝ) ≤
      12 * ((t : ℝ) + 1) ^ 2 * (k : ℝ) ^ (2 * t) / (v : ℝ) := by
  classical
  have hcardV : Fintype.card (ZMod v) = v := ZMod.card v
  have hv_pos : 0 < v := NeZero.pos v
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  let P := Finset.range 3 ×ˢ Finset.range (t + 1) ×ˢ Finset.range (t + 1)
  have hP_card : (#P : ℝ) = 3 * ((t : ℝ) + 1) ^ 2 := by simp [P, card_product, card_range]; ring
  have hprob_step :
      (∑ i : ZMod v, ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t,
          ((((univ : Finset (ZMod v)).powersetCard k).filter
            (fun B ↦ T ∪ sr i • T ⊆ B)).card : ℝ)) / (v.choose k : ℝ) ≤
        ∑ i : ZMod v, ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t,
          ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T) := by
    rw [sum_div]; refine sum_le_sum fun i _ ↦ ?_; rw [sum_div]; refine sum_le_sum fun T _ ↦ ?_
    have h1 := card_filter_powersetCard_subset_div_le (V := ZMod v) (k := k)
      (T ∪ sr i • T) (by rw [hcardV]; exact hkv) (by rw [hcardV]; exact hv_pos)
    rwa [hcardV] at h1
  have hper_i : ∀ i : ZMod v,
      ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t, ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T) ≤
        12 * ((t : ℝ) + 1) ^ 2 * (k : ℝ) ^ (2 * t) / (v : ℝ) ^ 2 := fun i ↦ by
    let f : Finset (ZMod v) → ℕ × ℕ × ℕ := fun T ↦
      (#(srFixSet i T), #(srHalfSet i T), #(srRemSet i T))
    have hmaps : ∀ T ∈ (univ : Finset (ZMod v)).powersetCard t, f T ∈ P := fun T hT ↦ by
      obtain ⟨hsum, hfix, _⟩ := sr_split_cards v i (mem_powersetCard.mp hT).2
      simp only [P, f, mem_product, mem_range]; exact ⟨by omega, by omega, by omega⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hslice : ∀ p ∈ P,
        ∑ T ∈ ((univ : Finset (ZMod v)).powersetCard t).filter (fun T ↦ f T = p),
          ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T) ≤
          4 * (k : ℝ) ^ (2 * t) / (v : ℝ) ^ 2 := fun p _ ↦ by
      let S := ((univ : Finset (ZMod v)).powersetCard t).filter (fun T ↦ f T = p)
      rcases S.eq_empty_or_nonempty with hemp | ⟨T₀, hT₀⟩
      · change ∑ T ∈ S, ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T) ≤ _; rw [hemp, sum_empty]; positivity
      · obtain ⟨hsum₀, hfix₀, _⟩ :=
          sr_split_cards v i (mem_powersetCard.mp (mem_filter.mp hT₀).1).2
        have hfp := (mem_filter.mp hT₀).2
        have ha : p.1 ≤ 2 := by rw [← hfp]; exact hfix₀
        have habc : p.1 + 2 * p.2.1 + p.2.2 = t := by rw [← hfp]; exact hsum₀
        have habc_ge : 2 ≤ p.1 + p.2.1 + p.2.2 := by omega
        have hunion_le : p.1 + 2 * p.2.1 + 2 * p.2.2 ≤ 2 * t := by omega
        have hterm_eq : ∀ T ∈ S, ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T) =
            ((k : ℝ) / (v : ℝ)) ^ (p.1 + 2 * p.2.1 + 2 * p.2.2) := fun T hT ↦ by
          obtain ⟨_, _, hunion⟩ := sr_split_cards v i (mem_powersetCard.mp (mem_filter.mp hT).1).2
          rw [hunion, ← (mem_filter.mp hT).2]
        calc ∑ T ∈ S, ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T)
            = (#S : ℝ) * ((k : ℝ) / (v : ℝ)) ^ (p.1 + 2 * p.2.1 + 2 * p.2.2) := by
              rw [sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul]
          _ ≤ (4 * (v : ℝ) ^ (p.2.1 + p.2.2)) *
                ((k : ℝ) / (v : ℝ)) ^ (p.1 + 2 * p.2.1 + 2 * p.2.2) := by
              gcongr; exact_mod_cast sr_slice_card_le v i t p.1 p.2.1 p.2.2
          _ = 4 * (k : ℝ) ^ (p.1 + 2 * p.2.1 + 2 * p.2.2) / (v : ℝ) ^ (p.1 + p.2.1 + p.2.2) := by
              rw [div_pow, show p.1 + 2 * p.2.1 + 2 * p.2.2 =
                  (p.2.1 + p.2.2) + (p.1 + p.2.1 + p.2.2) by omega,
                pow_add (v : ℝ) (p.2.1 + p.2.2) (p.1 + p.2.1 + p.2.2)]; field_simp
          _ ≤ 4 * (k : ℝ) ^ (2 * t) / (v : ℝ) ^ 2 := by gcongr
    calc ∑ p ∈ P, ∑ T ∈ ((univ : Finset (ZMod v)).powersetCard t).filter (fun T ↦ f T = p),
            ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T)
        ≤ ∑ _p ∈ P, 4 * (k : ℝ) ^ (2 * t) / (v : ℝ) ^ 2 := sum_le_sum hslice
      _ = 12 * ((t : ℝ) + 1) ^ 2 * (k : ℝ) ^ (2 * t) / (v : ℝ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, hP_card]; ring
  calc (∑ i : ZMod v, ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t,
          ((((univ : Finset (ZMod v)).powersetCard k).filter
            (fun B ↦ T ∪ sr i • T ⊆ B)).card : ℝ)) / (v.choose k : ℝ)
      ≤ ∑ i : ZMod v, ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t,
          ((k : ℝ) / (v : ℝ)) ^ #(T ∪ sr i • T) := hprob_step
    _ ≤ (v : ℝ) * (12 * ((t : ℝ) + 1) ^ 2 * (k : ℝ) ^ (2 * t) / (v : ℝ) ^ 2) := by
        simpa [sum_const, card_univ, hcardV, nsmul_eq_mul] using
          sum_le_sum (s := (univ : Finset (ZMod v))) fun i _ ↦ hper_i i
    _ = 12 * ((t : ℝ) + 1) ^ 2 * (k : ℝ) ^ (2 * t) / (v : ℝ) := by field_simp

/-- Separation bound for `DihedralGroup v` acting on `ZMod v` when `3 ≤ t < k`:
`packingAlpha (DihedralGroup v) (ZMod v) k t ≤ C(k, t) / v`. -/
theorem packingAlpha_dihedralGroup_zmod_le (k t : ℕ) (ht : 3 ≤ t) (htk : t < k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : ℕ) [NeZero v],
        packingAlpha (DihedralGroup v) (ZMod v) k t ≤ C / (v : ℝ) := by
  let cRot : ℝ := (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) * (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
    (1 + (t : ℝ) ^ t)
  let cRefl : ℝ := 12 * ((t : ℝ) + 1) ^ 2 * (k : ℝ) ^ (2 * t)
  have hc_pos : 0 < cRot + cRefl := by
    dsimp only [cRot, cRefl]
    have ht_pos : 0 < t := by omega
    have hk_pos : 0 < k := by omega
    positivity
  refine ⟨cRot + cRefl, hc_pos, fun v _ ↦ ?_⟩
  classical
  have hcardV : Fintype.card (ZMod v) = v := ZMod.card v
  have hv_real_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (NeZero.pos v)
  by_cases hkv : k ≤ v
  · let R : Finset (DihedralGroup v) := ((univ : Finset (ZMod v)).erase 0).image r
    let S : Finset (DihedralGroup v) := (univ : Finset (ZMod v)).image sr
    have hdisj : Disjoint R S := disjoint_left.mpr fun g hgR hgS ↦ by
      rcases mem_image.mp hgR with ⟨i, -, rfl⟩; rcases mem_image.mp hgS with ⟨j, -, h⟩; cases h
    have hunion : R ∪ S = (univ : Finset (DihedralGroup v)).erase 1 := by
      ext g; simp only [mem_union, mem_image, mem_erase, mem_univ, and_true, true_and, R, S]
      cases g with
      | r i =>
        refine ⟨?_, fun hg1 ↦ Or.inl ⟨i, fun hi0 ↦ hg1 (by rw [hi0, r_zero]), rfl⟩⟩
        rintro (⟨j, hj0, hj⟩ | ⟨j, hj⟩)
        · rw [← r.inj hj]; exact fun h1 ↦ hj0 (r.inj (h1.trans r_zero.symm))
        · cases hj
      | sr i =>
        refine ⟨?_, fun _ ↦ Or.inr ⟨i, rfl⟩⟩
        rintro (⟨j, _, hj⟩ | ⟨j, _⟩)
        · cases hj
        · exact fun h1 ↦ by cases (h1.trans r_zero.symm)
    let term := fun g : DihedralGroup v ↦
      ∑ T ∈ (univ : Finset (ZMod v)).powersetCard t,
        ((((univ : Finset (ZMod v)).powersetCard k).filter (fun B ↦ T ∪ g • T ⊆ B)).card : ℝ)
    have hsum_split : ∑ g ∈ (univ : Finset (DihedralGroup v)).erase 1, term g =
        (∑ i ∈ (univ : Finset (ZMod v)).erase 0, term (r i)) + ∑ i : ZMod v, term (sr i) := by
      rw [← hunion, sum_union hdisj, sum_image (fun a _ b _ h ↦ r.inj h),
        sum_image (fun a _ b _ h ↦ sr.inj h)]
    have hrot_eq :
        (∑ i ∈ (univ : Finset (ZMod v)).erase 0, term (r i)) / (v.choose k : ℝ) =
          packingAlpha (Multiplicative (ZMod v)) (ZMod v) k t := by
      rw [packingAlpha_eq_sum, hcardV]; congr 1
      refine sum_nbij' (fun i ↦ Multiplicative.ofAdd (-i)) (fun m ↦ -Multiplicative.toAdd m)
        (fun i hi ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun i _ ↦ ?_)
      · rw [mem_erase] at hi ⊢
        exact ⟨fun h1 ↦ hi.1 (neg_eq_zero.mp (Multiplicative.ofAdd.injective h1)), mem_univ _⟩
      · rw [mem_erase] at hm ⊢
        exact ⟨fun h0 ↦ hm.1 (Multiplicative.toAdd.injective (neg_eq_zero.mp h0)), mem_univ _⟩
      · refine sum_congr rfl fun T _ ↦ ?_
        have hsmul : r i • T = (Multiplicative.ofAdd (-i)) • T := by
          ext y; simp only [mem_smul_finset]
          exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, by
              change -i + x = y; rw [← heq, dihedralGroup_r_smul]; ring⟩,
            fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, by
              change -i + x = y at heq; rw [dihedralGroup_r_smul, ← heq]; ring⟩⟩
        rw [hsmul]
    have hrot_le :
        (∑ i ∈ (univ : Finset (ZMod v)).erase 0, term (r i)) / (v.choose k : ℝ) ≤
          cRot / (v : ℝ) := by
      rw [hrot_eq]
      have halpha := packingAlpha_le_of_isCancelSMul
        (Multiplicative (ZMod v)) (ZMod v) (by omega : 2 ≤ t) htk
      rw [hcardV] at halpha
      have hnonfree : (nonFreeSubsetCount (Multiplicative (ZMod v)) (ZMod v) t : ℝ) ≤
          (v : ℝ) ^ (t - 1) := by
        simpa only [hcardV, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr
          (nonFreeSubsetCount_le_pow (Multiplicative (ZMod v)) (ZMod v) ht)
      have hch_ge : (v : ℝ) ^ t / (t : ℝ) ^ t ≤ (v.choose t : ℝ) :=
        (div_pow (v : ℝ) (t : ℝ) t) ▸ rdiv_pow_le_choose (htk.le.trans hkv) (by omega)
      have hch_pos : (0 : ℝ) < (v.choose t : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hkv))
      have ht_pos : 0 < t := by omega
      have hdiv_le : (nonFreeSubsetCount (Multiplicative (ZMod v)) (ZMod v) t : ℝ) /
          (v.choose t : ℝ) ≤ (t : ℝ) ^ t / (v : ℝ) := by
        calc (nonFreeSubsetCount (Multiplicative (ZMod v)) (ZMod v) t : ℝ) / (v.choose t : ℝ)
            ≤ (v : ℝ) ^ (t - 1) / (v.choose t : ℝ) := div_le_div_of_nonneg_right hnonfree hch_pos.le
          _ ≤ (v : ℝ) ^ (t - 1) / ((v : ℝ) ^ t / (t : ℝ) ^ t) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hch_ge
          _ = (t : ℝ) ^ t / (v : ℝ) := by
              rw [show (v : ℝ) ^ t = (v : ℝ) ^ (t - 1) * (v : ℝ) by
                conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]]; field_simp
      calc packingAlpha (Multiplicative (ZMod v)) (ZMod v) k t
          ≤ (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) * (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
              (1 / (v : ℝ) + (nonFreeSubsetCount (Multiplicative (ZMod v))
                (ZMod v) t : ℝ) / (v.choose t : ℝ)) := halpha
        _ ≤ (((t / 2 + 1) * (t + 1) : ℕ) : ℝ) * (t : ℝ) ^ t * (k : ℝ) ^ (2 * t) *
              (1 / (v : ℝ) + (t : ℝ) ^ t / (v : ℝ)) := by gcongr
        _ = cRot / (v : ℝ) := by dsimp only [cRot]; ring
    rw [packingAlpha_eq_sum, hcardV]
    change (∑ g ∈ (univ : Finset (DihedralGroup v)).erase 1, term g) / (v.choose k : ℝ) ≤ _
    rw [hsum_split, add_div, add_div]
    exact add_le_add hrot_le (dihedral_reflection_sum_le v ht htk hkv)
  · rw [packingAlpha_def, powersetCard_eq_empty.mpr (by rw [card_univ, hcardV]; omega),
      sum_empty, zero_div]
    exact div_nonneg hc_pos.le (Nat.cast_nonneg _)

/-- Threshold asymptotic optimality for `DihedralGroup v`-invariant packings: for fixed
`k > t ≥ 3` and `ε > 0`, there exists `v₀` such that for all `v ≥ v₀`,
`(1 - ε) * v.choose t / k.choose t ≤ freeInvariantPackingNum (DihedralGroup v) (ZMod v) k t` and
`freeInvariantPackingNum (DihedralGroup v) (ZMod v) k t ≤ v.choose t / k.choose t`. -/
theorem freeInvariantPackingNum_dihedralGroup_zmod_bounds (k t : ℕ) (ht : 3 ≤ t) (htk : t < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v₀ : ℕ,
      ∀ (v : ℕ) [NeZero v],
        v₀ ≤ v →
        (1 - ε) * (v.choose t : ℝ) / (k.choose t : ℝ) ≤
            (freeInvariantPackingNum (DihedralGroup v) (ZMod v) k t : ℝ) ∧
          (freeInvariantPackingNum (DihedralGroup v) (ZMod v) k t : ℝ) ≤
            (v.choose t : ℝ) / (k.choose t : ℝ) := by
  obtain ⟨δ, hδ, hgen⟩ := le_freeInvariantPackingNum_of_packingBeta_le.{0, 0} k t
    (by omega) htk (ε / 2) (by linarith)
  obtain ⟨C, hC, halpha⟩ := packingAlpha_dihedralGroup_zmod_le k t ht htk
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (((2 : ℝ) * (t : ℝ) ^ 2 * (k : ℝ) + 2 * (k : ℝ) ^ t) / δ)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max k (max n₁ n₂), fun v _ hv ↦ ?_⟩
  have hkv : k ≤ v := (le_max_left k _).trans hv
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (NeZero.pos v)
  have hcardV : Fintype.card (ZMod v) = v := ZMod.card v
  have hbeta : packingBeta (DihedralGroup v) (ZMod v) k t ≤ δ := by
    have hkn := hn₁.trans_le (Nat.cast_le.mpr (((le_max_left n₁ n₂).trans
      (le_max_right k _)).trans hv))
    rw [div_lt_iff₀ hδ] at hkn
    exact (packingBeta_dihedralGroup_zmod_le v (by omega : 2 ≤ t) htk).trans
      ((div_le_iff₀ hv_pos).mpr (by linarith))
  have halpha_eps : packingAlpha (DihedralGroup v) (ZMod v) k t ≤ ε / 2 := by
    have hkn := hn₂.trans_le (Nat.cast_le.mpr (((le_max_right n₁ n₂).trans
      (le_max_right k _)).trans hv))
    rw [div_lt_iff₀ hε] at hkn
    exact (halpha v).trans ((div_le_iff₀ hv_pos).mpr (by linarith))
  have hgen_v := hgen (G := DihedralGroup v) (V := ZMod v) (by rw [hcardV]; exact hkv) hbeta
  rw [hcardV] at hgen_v
  have hkt_pos : (0 : ℝ) < (k.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htk.le)
  refine ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (Nat.cast_nonneg _)) hkt_pos.le).trans hgen_v, ?_⟩
  have hle := packingNum_le_choose_div (ZMod v) htk.le
  rw [hcardV] at hle
  exact (Nat.cast_le.mpr (freeInvariantPackingNum_le_packingNum
    (DihedralGroup v) (ZMod v) k t)).trans hle

/-- Limit asymptotic optimality for `DihedralGroup v`-invariant packings: for fixed `k > t ≥ 3`,
`freeInvariantPackingNum (DihedralGroup (v + 1)) (ZMod (v + 1)) k t` divided by
`((v + 1).choose t / k.choose t)` tends to `1` as `v → ∞`. -/
theorem tendsto_freeInvariantPackingNum_dihedralGroup_zmod_div_choose (k t : ℕ) (ht : 3 ≤ t)
    (htk : t < k) :
    Filter.Tendsto
      (fun v : ℕ ↦ (freeInvariantPackingNum (DihedralGroup (v + 1)) (ZMod (v + 1)) k t : ℝ) /
        (((v + 1).choose t : ℝ) / (k.choose t : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v₀, hv₀⟩ := freeInvariantPackingNum_dihedralGroup_zmod_bounds k t ht htk (ε / 2)
    (by linarith)
  refine ⟨max v₀ k, fun v hv ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hv₀ (v + 1) (((le_max_left v₀ k).trans hv).trans (Nat.le_succ v))
  have hk1 : k ≤ v + 1 := ((le_max_right v₀ k).trans hv).trans (Nat.le_succ v)
  have hd : (0 : ℝ) < ((v + 1).choose t : ℝ) / (k.choose t : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hk1)))
      (Nat.cast_pos.mpr (Nat.choose_pos htk.le))
  have hlow' : (1 - ε / 2) * (((v + 1).choose t : ℝ) / (k.choose t : ℝ)) ≤
      (freeInvariantPackingNum (DihedralGroup (v + 1)) (ZMod (v + 1)) k t : ℝ) := by
    rw [mul_div_assoc']; exact hlow
  have h1 := (le_div_iff₀ hd).mpr hlow'
  have h2 := (div_le_one hd).mpr hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Reflection obstruction for `t = 2`: for `[NeZero v]`, every `2`-subset `{x, y}` of `ZMod v` is
fixed setwise by the reflection `sr (x + y) ≠ 1`, so
`nonFreeSubsetCount (DihedralGroup v) (ZMod v) 2 = v.choose 2`. -/
theorem nonFreeSubsetCount_dihedralGroup_zmod_two (v : ℕ) [NeZero v] :
    nonFreeSubsetCount (DihedralGroup v) (ZMod v) 2 = v.choose 2 := by
  classical
  have hall : ∀ T ∈ (univ : Finset (ZMod v)).powersetCard 2,
      stabilizer (DihedralGroup v) T ≠ ⊥ := by
    intro T hT
    obtain ⟨x, y, -, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
    let g : DihedralGroup v := sr (x + y)
    have hg1 : g ≠ 1 := fun h1 ↦ by
      have h1' : sr (x + y) = r 0 := h1.trans r_zero.symm; cases h1'
    have hgT : g • ({x, y} : Finset (ZMod v)) = {x, y} := by
      have hgx : g • x = y := by dsimp only [g]; rw [dihedralGroup_sr_smul]; ring
      have hgy : g • y = x := by dsimp only [g]; rw [dihedralGroup_sr_smul]; ring
      rw [smul_finset_insert, smul_finset_singleton, hgx, hgy, pair_comm]
    exact fun hbot ↦ hg1 (Subgroup.mem_bot.mp (hbot ▸ (mem_stabilizer_iff.mpr hgT)))
  rw [nonFreeSubsetCount_def, filter_true_of_mem hall, card_powersetCard, card_univ, ZMod.card]

/-- Vanishing of free `DihedralGroup v`-invariant `2`-packings: for `[NeZero v]` and `2 ≤ k`,
`freeInvariantPackingNum (DihedralGroup v) (ZMod v) k 2 = 0`. -/
theorem freeInvariantPackingNum_dihedralGroup_zmod_two_eq_zero (v : ℕ) [NeZero v] {k : ℕ}
    (hk : 2 ≤ k) :
    freeInvariantPackingNum (DihedralGroup v) (ZMod v) k 2 = 0 := by
  have h := freeInvariantPackingNum_mul_choose_le_sub_nonFree (DihedralGroup v) (ZMod v) k 2
  rw [ZMod.card, nonFreeSubsetCount_dihedralGroup_zmod_two v, Nat.sub_self, Nat.le_zero,
    mul_eq_zero] at h
  exact h.resolve_right (Nat.choose_pos hk).ne'

end DihedralBounds

section ConcreteWitnesses

private lemma not_isCancelSMul_dihedralGroup_zmod (v : ℕ) :
    ¬ IsCancelSMul (DihedralGroup v) (ZMod v) := fun h ↦ by
  have hfix : (sr 0 : DihedralGroup v) • (0 : ZMod v) = 0 := by
    rw [dihedralGroup_sr_smul]; ring
  have h1 : (sr 0 : DihedralGroup v) = 1 :=
    @IsCancelSMul.eq_one_of_smul _ _ _ _ h _ _ hfix
  have h1' : (sr (0 : ZMod v) : DihedralGroup v) = r 0 := h1.trans r_zero.symm
  cases h1'

/-- Concrete `[Nontrivial]` non-semiregular realization on `DihedralGroup 5` acting on `ZMod 5`:
the action is not semiregular (`¬ IsCancelSMul`), `2` elements map `0` to `1`,
`nonFreeSubsetCount = 10`, `freeInvariantPackingNum = 0` (`t = 2, k = 3`), and the `packingBeta`
bound holds for `k = 4, t = 3`. -/
theorem dihedral_five_witness :
    Nontrivial (DihedralGroup 5) ∧ Nontrivial (ZMod 5) ∧
      ¬ IsCancelSMul (DihedralGroup 5) (ZMod 5) ∧
      #((univ : Finset (DihedralGroup 5)).filter (fun g ↦ g • (0 : ZMod 5) = 1)) = 2 ∧
      nonFreeSubsetCount (DihedralGroup 5) (ZMod 5) 2 = 10 ∧
      freeInvariantPackingNum (DihedralGroup 5) (ZMod 5) 3 2 = 0 ∧
      packingBeta (DihedralGroup 5) (ZMod 5) 4 3 ≤
        ((2 : ℝ) * 3 ^ 2 * 4 + 2 * 4 ^ 3) / 5 := by
  have _ : Fact (1 < 5) := ⟨by decide⟩
  have hnu : nonFreeSubsetCount (DihedralGroup 5) (ZMod 5) 2 = 10 := by
    rw [nonFreeSubsetCount_dihedralGroup_zmod_two 5]; decide
  exact ⟨inferInstance, inferInstance, not_isCancelSMul_dihedralGroup_zmod 5,
    card_filter_dihedralGroup_smul_eq 5 0 1, hnu,
    freeInvariantPackingNum_dihedralGroup_zmod_two_eq_zero 5 (by decide),
    packingBeta_dihedralGroup_zmod_le 5 (by decide) (by decide)⟩

/-- Concrete `[Nontrivial]` non-semiregular realization of
`freeInvariantPackingNum_dihedralGroup_zmod_bounds` at `k = 4`, `t = 3`, `ε = 1 / 2`. -/
theorem dihedral_packing_bounds_witness :
    ∃ (v₀ v : ℕ) (_ : NeZero v),
      Nontrivial (DihedralGroup v) ∧ Nontrivial (ZMod v) ∧
        ¬ IsCancelSMul (DihedralGroup v) (ZMod v) ∧ v₀ ≤ v ∧
        (1 - (1 / 2 : ℝ)) * (v.choose 3 : ℝ) / ((4 : ℕ).choose 3 : ℝ) ≤
            (freeInvariantPackingNum (DihedralGroup v) (ZMod v) 4 3 : ℝ) ∧
          (freeInvariantPackingNum (DihedralGroup v) (ZMod v) 4 3 : ℝ) ≤
            (v.choose 3 : ℝ) / ((4 : ℕ).choose 3 : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := freeInvariantPackingNum_dihedralGroup_zmod_bounds 4 3 (le_refl 3)
    (by decide) (1 / 2 : ℝ) (by norm_num)
  let v : ℕ := max 4 v₀
  have hne : NeZero v := ⟨by omega⟩
  have _ : Fact (1 < v) := ⟨by omega⟩
  exact ⟨v₀, v, hne, inferInstance, inferInstance, not_isCancelSMul_dihedralGroup_zmod v,
    le_max_right 4 v₀, hv₀ v (le_max_right 4 v₀)⟩

end ConcreteWitnesses

end Papers.arxiv_2610_10973
