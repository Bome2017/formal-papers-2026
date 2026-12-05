module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Genericity
public import Papers.arxiv_2608_04924.Balancing
public import Papers.arxiv_2608_04924.SliceRank

import PaperLib.Optimization.GameTheory.GenericFiniteness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.Interval.Set.Infinite

/-!
# Generic Non-Singleton Correlated Equilibrium Polytopes Contain Non-Nash Points

Formalizes `prop:NotAllNash` from Section 3 of Jan Draisma, Linda Hoyer, and Irem Portakal,
*"On the dimensions of correlated equilibrium polytopes of generic games"* (`arXiv:2608.04924`,
CC BY 4.0), together with shared slice-averaging and nonemptiness helpers used in the main
dimension reduction theorems.

## Main declarations

- `Papers.arxiv_2608_04924.subsingleton_correlatedPolytope_of_subsingleton`,
  `Papers.arxiv_2608_04924.nonempty_of_not_subsingleton_correlatedPolytope`:
  elementary subsingleton and nonemptiness facts for `correlatedPolytope`.
- `Papers.arxiv_2608_04924.exists_nonzero_slice_of_mem_simplexWeights`,
  `Papers.arxiv_2608_04924.tensorSlice_convex_ne_zero`,
  `Papers.arxiv_2608_04924.tensorSlice_productTensor_ne_zero`,
  `Papers.arxiv_2608_04924.exists_multi_slice_of_card_lt_sliceRank`,
  `Papers.arxiv_2608_04924.exists_avg_correlatedPolytope_slices`:
  nonzero slice survival, multi-slice witnesses, and convex averaging of nonzero-slice points.
- `Papers.arxiv_2608_04924.prop_NotAllNash`:
  every non-singleton correlated equilibrium polytope of a generic game contains non-Nash points.

## Source correspondence

In `arXiv_version.tex`:
- Section 3 (`\label{prop:NotAllNash}`, lines 549–565): `prop_NotAllNash`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section NotAllNash

/-- If the joint pure-strategy space `∀ j, S j` is a subsingleton, then `correlatedPolytope X` is
a subsingleton. -/
theorem subsingleton_correlatedPolytope_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ)
    (hsub : Subsingleton (∀ j, S j)) : (correlatedPolytope X).Subsingleton := by
  intro p hp q hq
  ext a
  have hp1 := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).2
  have hq1 := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq).1).2
  rw [← Fintype.sum_subsingleton p a, hp1, ← Fintype.sum_subsingleton q a, hq1]

/-- If `correlatedPolytope X` is not a subsingleton, then both the player set `ι` and every
player's strategy set `S i` are nonempty. -/
theorem nonempty_of_not_subsingleton_correlatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ}
    (hnot : ¬ (correlatedPolytope X).Subsingleton) : Nonempty ι ∧ ∀ i, Nonempty (S i) := by
  have hS : ∀ i, Nonempty (S i) := fun i ↦ by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hE : IsEmpty (∀ j, S j) := ⟨fun a ↦ hempty.false (a i)⟩
    have h0 : correlatedPolytope X = ∅ := by
      ext p
      simp only [mem_correlatedPolytope_iff, mem_simplexWeights_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hp _
      have h1 := hp.2
      simp at h1
    exact hnot (h0 ▸ Set.subsingleton_empty)
  have hι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hnot (subsingleton_correlatedPolytope_of_subsingleton X
      ⟨fun a b ↦ funext fun j ↦ (hempty.false j).elim⟩)
  exact ⟨hι, hS⟩

/-- Every distribution `p ∈ simplexWeights (∀ j, S j)` has a nonzero slice in each direction. -/
theorem exists_nonzero_slice_of_mem_simplexWeights {ι : Type*} [Finite ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Finite (S i)] {p : (∀ j, S j) → ℝ}
    (hp : p ∈ simplexWeights (∀ j, S j)) (i : ι) : ∃ k : S i, tensorSlice p i k ≠ 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ j, Fintype (S j) := fun j ↦ Fintype.ofFinite (S j)
  have hsum : ∑ k : S i, ∑ a : OtherStrategies S i, tensorSlice p i k a = 1 :=
    (sum_univ_sum_tensorSlice p i).trans (mem_simplexWeights_iff.mp hp).2
  by_contra hno
  push Not at hno
  have h0 : ∀ k a, tensorSlice p i k a = 0 := fun k a ↦ congr_fun (hno k) a
  simp_rw [h0, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

/-- Convex combinations `(1 - δ) • p + δ • q` with `0 < δ < 1` preserve nonzero slices of `q`. -/
theorem tensorSlice_convex_ne_zero {ι : Type*} [Finite ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Finite (S i)] {p q : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {i : ι} {k : S i} (hk : tensorSlice q i k ≠ 0) :
    tensorSlice ((1 - δ) • p + δ • q) i k ≠ 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ j, Fintype (S j) := fun j ↦ Fintype.ofFinite (S j)
  have hnn : ∀ a, 0 ≤ ((1 - δ) • p + δ • q) a := fun a ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1.le) (hp a)) (mul_nonneg hδ0.le (hq a))
  have hsq : 0 < ∑ a : OtherStrategies S i, tensorSlice q i k a :=
    (sum_tensorSlice_pos_iff hq i k).mpr hk
  have hsp : 0 ≤ ∑ a : OtherStrategies S i, tensorSlice p i k a :=
    Finset.sum_nonneg fun a _ ↦ tensorSlice_nonneg hp i k a
  have hsum : 0 < ∑ a : OtherStrategies S i, tensorSlice ((1 - δ) • p + δ • q) i k a := by
    simp only [tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [sub_nonneg.mpr hδ1.le]
  exact (sum_tensorSlice_pos_iff hnn i k).mp hsum

/-- A product tensor `productTensor x` of probability vectors has nonzero `k`-th slice in
direction `i` whenever `0 < x i k`. -/
theorem tensorSlice_productTensor_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {x : ∀ i, S i → ℝ}
    (hx : ∀ i, ∑ k : S i, x i k = 1) {i : ι} {k : S i} (hk : 0 < x i k) :
    tensorSlice (productTensor x) i k ≠ 0 := fun h0 ↦ by
  have hs := sum_tensorSlice_productTensor hx i k
  rw [h0] at hs
  simp at hs
  linarith

/-- If `Fintype.card ι < sliceRank p`, some player has at least two distinct conditional slices. -/
theorem exists_multi_slice_of_card_lt_sliceRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ}
    (hrk : Fintype.card ι < sliceRank p) :
    ∃ i : ι, 1 < (nonzeroSliceRange p i).card := by
  by_contra hall
  push Not at hall
  have hle : sliceRank p ≤ Fintype.card ι := calc
    sliceRank p = ∑ i : ι, (nonzeroSliceRange p i).card := sliceRank_def p
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ hall i
    _ = Fintype.card ι := by simp
  omega

/-- Averaging points of `correlatedPolytope Y` witnessing nonzero slices on `T i` yields a single
`q ∈ correlatedPolytope Y` having all slices in `T i` simultaneously nonzero. -/
theorem exists_avg_correlatedPolytope_slices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [Nonempty ι] {Y : ι → (∀ j, S j) → ℝ}
    (T : ∀ i, Finset (S i)) (hT_ne : ∀ i, (T i).Nonempty)
    (hex : ∀ i, ∀ k ∈ T i, ∃ q ∈ correlatedPolytope Y, tensorSlice q i k ≠ 0) :
    ∃ q ∈ correlatedPolytope Y, ∀ i, ∀ k ∈ T i, tensorSlice q i k ≠ 0 := by
  classical
  let κ := Σ i : ι, ↥(T i)
  have hκ_ne : Nonempty κ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨k₀, hk₀⟩ := hT_ne i₀
    exact ⟨⟨i₀, ⟨k₀, hk₀⟩⟩⟩
  choose q_pt hq_mem hq_nz using fun c : κ ↦ hex c.1 c.2.1 c.2.2
  let N : ℝ := (Fintype.card κ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_w : ∑ _ : κ, N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
  let q : (∀ j, S j) → ℝ := Finset.univ.centerMass (fun _ : κ ↦ N⁻¹) q_pt
  have hq_Y : q ∈ correlatedPolytope Y :=
    (convex_correlatedPolytope Y).centerMass_mem (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
      (hsum_w.symm ▸ zero_lt_one) (fun c _ ↦ hq_mem c)
  refine ⟨q, hq_Y, fun i k hk ↦ ?_⟩
  have hq_eq : q = ∑ c : κ, N⁻¹ • q_pt c := Finset.centerMass_eq_of_sum_1 _ _ hsum_w
  let c₀ : κ := ⟨i, ⟨k, hk⟩⟩
  have hc₀_pos : 0 < ∑ a : OtherStrategies S i, tensorSlice (q_pt c₀) i k a :=
    (sum_tensorSlice_pos_iff
      (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp (hq_mem c₀)).1).1 i k).mpr
      (hq_nz c₀)
  have hsum_nn : ∀ c ∈ (Finset.univ : Finset κ),
      0 ≤ ∑ a : OtherStrategies S i, tensorSlice (q_pt c) i k a := fun c _ ↦
    Finset.sum_nonneg fun a _ ↦ tensorSlice_nonneg
      (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp (hq_mem c)).1).1 i k a
  have hsum_pos : 0 < ∑ c : κ, ∑ a : OtherStrategies S i, tensorSlice (q_pt c) i k a :=
    Finset.sum_pos' hsum_nn ⟨c₀, Finset.mem_univ c₀, hc₀_pos⟩
  have hq_slice_sum : ∑ a : OtherStrategies S i, tensorSlice q i k a =
      N⁻¹ * ∑ c : κ, ∑ a : OtherStrategies S i, tensorSlice (q_pt c) i k a := by
    have hts : ∀ a : OtherStrategies S i,
        tensorSlice q i k a = N⁻¹ * ∑ c : κ, tensorSlice (q_pt c) i k a := fun a ↦ by
      rw [hq_eq, tensorSlice_apply, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [tensorSlice_apply]
    simp_rw [hts, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  exact (sum_tensorSlice_pos_iff (mem_simplexWeights_iff.mp
    (mem_correlatedPolytope_iff.mp hq_Y).1).1 i k).mp
    (hq_slice_sum ▸ mul_pos (inv_pos.mpr hN_pos) hsum_pos)

private lemma twoCoord_sum_productTensor {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {i₁ i₂ : ι} (hi : i₁ ≠ i₂) {w : ∀ i, S i → ℝ}
    (hw : ∀ i, ∑ k : S i, w i k = 1) (k₁ : S i₁) (k₂ : S i₂) :
    (∑ b : (∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, S j.1),
      productTensor w (fun j ↦
        if h1 : j = i₁ then h1 ▸ k₁ else if h2 : j = i₂ then h2 ▸ k₂ else b ⟨j, h1, h2⟩)) =
      w i₁ k₁ * w i₂ k₂ := by
  let restIdx := {j : ι // j ≠ i₁ ∧ j ≠ i₂}
  let combine₂ (b : ∀ j : restIdx, S j.1) : ∀ j, S j := fun j ↦
    if h1 : j = i₁ then h1 ▸ k₁ else if h2 : j = i₂ then h2 ▸ k₂ else b ⟨j, h1, h2⟩
  have hterm (b : ∀ j : restIdx, S j.1) :
      productTensor w (combine₂ b) = w i₁ k₁ * w i₂ k₂ * ∏ j : restIdx, w j.1 (b j) := by
    rw [productTensor_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₂⟩)]
    have h1 : w i₁ (combine₂ b i₁) = w i₁ k₁ := by simp [combine₂]
    have h2 : w i₂ (combine₂ b i₂) = w i₂ k₂ := by simp [combine₂, hi.symm]
    rw [h1, h2, ← mul_assoc]
    congr 1
    refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
        (Finset.mem_erase.mp hj).1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, Finset.mem_erase.mpr ⟨j.2.1,
        Finset.mem_univ _⟩⟩, rfl⟩)
      (fun j hj ↦ by
        dsimp only [combine₂]
        rw [dite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
          dite_eq_right (Finset.mem_erase.mp hj).1])
  change (∑ b : (∀ j : restIdx, S j.1), productTensor w (combine₂ b)) = w i₁ k₁ * w i₂ k₂
  simp_rw [hterm, ← Finset.mul_sum]
  have hprod : (∑ b : (∀ j : restIdx, S j.1), ∏ j : restIdx, w j.1 (b j)) = 1 := by
    rw [← Fintype.prod_sum (fun (j : restIdx) (s : S j.1) ↦ w j.1 s)]
    exact Finset.prod_eq_one fun j _ ↦ hw j.1
  rw [hprod, mul_one]

private lemma midpoint_productTensor_eq {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Finite (S i)] [Nonempty ι] {x y z : ∀ i, S i → ℝ}
    (hx : ∀ i, x i ∈ simplexWeights (S i)) (hy : ∀ i, y i ∈ simplexWeights (S i))
    (hz : ∀ i, z i ∈ simplexWeights (S i))
    (hmid : (1 / 2 : ℝ) • productTensor x + (1 / 2 : ℝ) • productTensor y = productTensor z) :
    ∃ i₀ : ι, ∀ i ≠ i₀, x i = y i := by
  classical
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  by_contra hno
  push Not at hno
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨i₁, _, hne₁⟩ := hno i₀
  obtain ⟨i₂, hi₂₁, hne₂⟩ := hno i₁
  have hx1 : ∀ i, ∑ k : S i, x i k = 1 := fun i ↦ (mem_simplexWeights_iff.mp (hx i)).2
  have hy1 : ∀ i, ∑ k : S i, y i k = 1 := fun i ↦ (mem_simplexWeights_iff.mp (hy i)).2
  have hz1 : ∀ i, ∑ k : S i, z i k = 1 := fun i ↦ (mem_simplexWeights_iff.mp (hz i)).2
  have hmarg (i : ι) (k : S i) : (1 / 2 : ℝ) * x i k + (1 / 2 : ℝ) * y i k = z i k := by
    have hs : ∑ a : OtherStrategies S i,
        tensorSlice ((1 / 2 : ℝ) • productTensor x + (1 / 2 : ℝ) • productTensor y) i k a =
        ∑ a : OtherStrategies S i, tensorSlice (productTensor z) i k a := by rw [hmid]
    simp only [tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rwa [sum_tensorSlice_productTensor hx1, sum_tensorSlice_productTensor hy1,
      sum_tensorSlice_productTensor hz1] at hs
  have hpair (k₁ : S i₁) (k₂ : S i₂) : (x i₁ k₁ - y i₁ k₁) * (x i₂ k₂ - y i₂ k₂) = 0 := by
    let restIdx := {j : ι // j ≠ i₁ ∧ j ≠ i₂}
    let combine₂ (b : ∀ j : restIdx, S j.1) : ∀ j, S j := fun j ↦
      if h1 : j = i₁ then h1 ▸ k₁ else if h2 : j = i₂ then h2 ▸ k₂ else b ⟨j, h1, h2⟩
    have hsum : (∑ b : (∀ j : restIdx, S j.1),
          ((1 / 2 : ℝ) • productTensor x + (1 / 2 : ℝ) • productTensor y) (combine₂ b)) =
        ∑ b : (∀ j : restIdx, S j.1), productTensor z (combine₂ b) :=
      Finset.sum_congr rfl fun b _ ↦ by rw [hmid]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum
    rw [twoCoord_sum_productTensor hi₂₁.symm hx1 k₁ k₂,
      twoCoord_sum_productTensor hi₂₁.symm hy1 k₁ k₂,
      twoCoord_sum_productTensor hi₂₁.symm hz1 k₁ k₂] at hsum
    have hid : (x i₁ k₁ - y i₁ k₁) * (x i₂ k₂ - y i₂ k₂) =
        4 * ((1 / 2 : ℝ) * (x i₁ k₁ * x i₂ k₂) + (1 / 2 : ℝ) * (y i₁ k₁ * y i₂ k₂)) -
          4 * (z i₁ k₁ * z i₂ k₂) := by
      rw [← hmarg i₁ k₁, ← hmarg i₂ k₂]
      ring
    rw [hsum, sub_self] at hid
    exact hid
  have hex1 : ∃ k₁ : S i₁, x i₁ k₁ - y i₁ k₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne₁ (funext fun k ↦ sub_eq_zero.mp (hall k))
  have hex2 : ∃ k₂ : S i₂, x i₂ k₂ - y i₂ k₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne₂ (funext fun k ↦ sub_eq_zero.mp (hall k))
  obtain ⟨k₁, hk₁⟩ := hex1
  obtain ⟨k₂, hk₂⟩ := hex2
  exact mul_ne_zero hk₁ hk₂ (hpair k₁ k₂)

/-- **Proposition (`prop:NotAllNash`)**: if `X` is generic and `correlatedPolytope X` is not a
singleton, then `correlatedPolytope X` contains a correlated equilibrium that is not a product
tensor of a mixed Nash equilibrium. -/
theorem prop_NotAllNash {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {X : ι → (∀ j, S j) → ℝ}
    (hX : IsGeneric X) (hnot : ¬ (correlatedPolytope X).Subsingleton) :
    ∃ p ∈ correlatedPolytope X,
      ¬ ∃ σ : ∀ i, Convexity.StdSimplex ℝ (S i),
        GameTheory.IsMixedNashEquilibrium X σ ∧
          p = productTensor fun i ↦ (⇑(σ i).weights : S i → ℝ) := by
  classical
  obtain ⟨hι_ne, hS_ne⟩ := nonempty_of_not_subsingleton_correlatedPolytope hnot
  by_contra hno
  push Not at hno
  have hall_nash : ∀ p ∈ correlatedPolytope X,
      ∃ x : ∀ i, S i → ℝ, (∀ i, x i ∈ simplexWeights (S i)) ∧ p = productTensor x := by
    intro p hp
    obtain ⟨σ, _, hp_eq⟩ := hno p hp
    exact ⟨fun i ↦ (⇑(σ i).weights : S i → ℝ),
      fun i ↦ simplexWeights_def (S i) ▸ ⟨σ i, rfl⟩, hp_eq⟩
  have htwo : ∃ p ∈ correlatedPolytope X, ∃ q ∈ correlatedPolytope X, p ≠ q := by
    by_contra hsub
    push Not at hsub
    exact hnot fun p hp q hq ↦ hsub p hp q hq
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq_ne⟩ := htwo
  obtain ⟨x₀, hx₀, rfl⟩ := hall_nash p₀ hp₀
  obtain ⟨y₀, hy₀, rfl⟩ := hall_nash q₀ hq₀
  have hxy_ne : x₀ ≠ y₀ := fun heq ↦ hpq_ne (by rw [heq])
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : ι, x₀ i₀ ≠ y₀ i₀ := by
    by_contra hall
    push Not at hall
    exact hxy_ne (funext hall)
  have hmid₀ : (1 / 2 : ℝ) • productTensor x₀ + (1 / 2 : ℝ) • productTensor y₀ ∈
      correlatedPolytope X :=
    (convex_correlatedPolytope X) hp₀ hq₀ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := hall_nash _ hmid₀
  obtain ⟨i₀', hi₀'⟩ := midpoint_productTensor_eq hx₀ hy₀ hz₀ hz₀_eq
  have hi₀_eq : ∀ i ≠ i₀, x₀ i = y₀ i := by
    have hii : i₀' = i₀ := by
      by_contra hne
      exact hi₀_ne (hi₀' i₀ (Ne.symm hne))
    rwa [← hii]
  have hall_agree : ∀ r ∈ correlatedPolytope X,
      ∃ z : ∀ i, S i → ℝ, (∀ i, z i ∈ simplexWeights (S i)) ∧
        r = productTensor z ∧ ∀ i ≠ i₀, z i = x₀ i := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := hall_nash r hr
    refine ⟨z, hz, rfl, fun i hi ↦ ?_⟩
    by_contra hne
    have hm1 : (1 / 2 : ℝ) • productTensor z + (1 / 2 : ℝ) • productTensor x₀ ∈
        correlatedPolytope X :=
      (convex_correlatedPolytope X) hr hp₀ (by norm_num) (by norm_num) (by norm_num)
    have hm2 : (1 / 2 : ℝ) • productTensor z + (1 / 2 : ℝ) • productTensor y₀ ∈
        correlatedPolytope X :=
      (convex_correlatedPolytope X) hr hq₀ (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := hall_nash _ hm1
    obtain ⟨w₂, hw₂, hw₂_eq⟩ := hall_nash _ hm2
    obtain ⟨j₁, hj₁⟩ := midpoint_productTensor_eq hz hx₀ hw₁ hw₁_eq
    obtain ⟨j₂, hj₂⟩ := midpoint_productTensor_eq hz hy₀ hw₂ hw₂_eq
    have hj₁_eq : j₁ = i := by by_contra h1; exact hne (hj₁ i (Ne.symm h1))
    have hj₂_eq : j₂ = i := by
      by_contra h2
      exact hne ((hj₂ i (Ne.symm h2)).trans (hi₀_eq i hi).symm)
    exact hi₀_ne ((hj₁ i₀ (hj₁_eq.symm ▸ hi.symm)).symm.trans (hj₂ i₀ (hj₂_eq.symm ▸ hi.symm)))
  let T : ∀ i, Finset (S i) := fun i ↦
    Finset.univ.filter fun k : S i ↦ ∃ r ∈ correlatedPolytope X, tensorSlice r i k ≠ 0
  have hT_iff (i : ι) (k : S i) :
      k ∈ T i ↔ ∃ r ∈ correlatedPolytope X, tensorSlice r i k ≠ 0 := by simp [T]
  have hT_ne : ∀ i, (T i).Nonempty := fun i ↦ by
    obtain ⟨k, hk⟩ := exists_nonzero_slice_of_mem_simplexWeights
      (mem_correlatedPolytope_iff.mp hp₀).1 i
    exact ⟨k, (hT_iff i k).mpr ⟨productTensor x₀, hp₀, hk⟩⟩
  have hinc_zero : ∀ r ∈ correlatedPolytope X, ∀ i (k l : S i), k ∈ T i → l ∈ T i →
      incentiveForm X i k l (tensorSlice r i k) = 0 := by
    intro r hr i k l _ hl_mem
    by_cases hzero : tensorSlice r i k = 0
    · rw [hzero, map_zero]
    · obtain ⟨z, hz, rfl, hz_agree⟩ := hall_agree r hr
      have hz1 : ∀ j, ∑ s : S j, z j s = 1 := fun j ↦ (mem_simplexWeights_iff.mp (hz j)).2
      obtain ⟨r', hr', hr'l⟩ := (hT_iff i l).mp hl_mem
      obtain ⟨z', hz', rfl, hz'_agree⟩ := hall_agree r' hr'
      have hpos_z (w : ∀ j, S j → ℝ) (hw : ∀ j, w j ∈ simplexWeights (S j)) (s : S i)
          (hs : tensorSlice (productTensor w) i s ≠ 0) : 0 < w i s := by
        have hs' := sum_tensorSlice_pos_iff
          (mem_simplexWeights_iff.mp (productTensor_mem_simplexWeights hw)).1 i s
        rw [sum_tensorSlice_productTensor
          (fun j ↦ (mem_simplexWeights_iff.mp (hw j)).2) i s] at hs'
        exact hs'.mpr hs
      have hzk_pos := hpos_z z hz k hzero
      have hz'l_pos := hpos_z z' hz' l hr'l
      by_cases hii₀ : i = i₀
      · subst hii₀
        let w : OtherStrategies S i → ℝ := fun a ↦ ∏ j : {j : ι // j ≠ i}, x₀ j.1 (a j)
        have hfact (u : ∀ j, S j → ℝ) (hu : ∀ j ≠ i, u j = x₀ j) (s : S i) :
            tensorSlice (productTensor u) i s = u i s • w := by
          rw [tensorSlice_productTensor]
          congr 1
          ext a
          exact Finset.prod_congr rfl fun j _ ↦ by rw [hu j.1 j.2]
        have hge1 := (mem_correlatedPolytope_iff.mp hr).2 i k l
        have hge2 := (mem_correlatedPolytope_iff.mp hr').2 i l k
        rw [hfact z hz_agree k, map_smul, smul_eq_mul] at hge1
        rw [hfact z' hz'_agree l, map_smul, smul_eq_mul, incentiveForm_neg] at hge2
        have hw0 : incentiveForm X i k l w = 0 := by nlinarith
        rw [hfact z hz_agree k, map_smul, smul_eq_mul, hw0, mul_zero]
      · have hzl_pos : 0 < z i l := by rwa [hz_agree i hii₀, ← hz'_agree i hii₀]
        have hrl_nz := tensorSlice_productTensor_ne_zero hz1 hzl_pos
        have hcol : ∃ c : ℝ,
            tensorSlice (productTensor z) i k = c • tensorSlice (productTensor z) i l :=
          ⟨z i k / z i l, by
            ext a
            simp only [tensorSlice_productTensor, Pi.smul_apply, smul_eq_mul]
            field_simp [hzl_pos.ne']⟩
        exact (remark_incConsEq hr hzero hrl_nz hcol).1
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_sameSignPattern_of_isGeneric hX)
  have hall_nash_ball : ∀ Y ∈ Metric.ball X (ε / 2),
      ∀ p ∈ correlatedPolytope Y, sliceRank p = Fintype.card ι := by
    intro Y hY p₀ hp₀_Y
    by_contra hrk_ne
    have hrk_lt : Fintype.card ι < sliceRank p₀ := lt_of_le_of_ne
      (remarkR_two_bounds (mem_correlatedPolytope_iff.mp hp₀_Y).1).1 (Ne.symm hrk_ne)
    have hXY : SameSignPattern X Y := (hε (by linarith [Metric.mem_ball.mp hY])).2
    obtain ⟨q_avg, hq_avg_Y, hq_avg_nz⟩ := exists_avg_correlatedPolytope_slices T hT_ne
      fun i k hk ↦ (remarkGenericness_two hXY i k).mp ((hT_iff i k).mp hk)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀⟩ := remarkR_three
      (mem_correlatedPolytope_iff.mp hp₀_Y).1 (mem_correlatedPolytope_iff.mp hq_avg_Y).1
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := lt_of_lt_of_le (by dsimp [δ]; linarith) hδ₀_le
    let p₁ : (∀ j, S j) → ℝ := (1 - δ) • p₀ + δ • q_avg
    have hp₁_Y : p₁ ∈ correlatedPolytope Y :=
      (convex_correlatedPolytope Y) hp₀_Y hq_avg_Y (sub_nonneg.mpr hδ_lt1.le) hδ_pos.le (by ring)
    have hrk_p₁ : Fintype.card ι < sliceRank p₁ :=
      lt_of_lt_of_le hrk_lt (hδ₀ δ ⟨hδ_pos, by dsimp [δ]; linarith⟩).2
    have hp₁_supp (i : ι) (k : S i) : tensorSlice p₁ i k ≠ 0 ↔ k ∈ T i :=
      ⟨fun hnz ↦ (hT_iff i k).mpr ((remarkGenericness_two hXY i k).mpr ⟨p₁, hp₁_Y, hnz⟩),
       fun hk ↦ tensorSlice_convex_ne_zero
         (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp₀_Y).1).1
         (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq_avg_Y).1).1
         hδ_pos hδ_lt1 (hq_avg_nz i k hk)⟩
    obtain ⟨i, hi_card⟩ := exists_multi_slice_of_card_lt_sliceRank hrk_p₁
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp hi_card
    obtain ⟨k, hk_nz, rfl⟩ := mem_nonzeroSliceRange_iff.mp hw₁
    obtain ⟨l, hl_nz, rfl⟩ := mem_nonzeroSliceRange_iff.mp hw₂
    have hkl : k ≠ l := fun h ↦ hw_ne (by rw [h])
    obtain ⟨X'', _, hp₁_X'', hp₁_bal⟩ :=
      propositionBalancing Y hp₁_Y (by positivity : 0 < ε / 2)
    have hXX'' : SameSignPattern X X'' := (hε (lt_of_le_of_lt (dist_triangle X'' Y X)
      (by linarith [Metric.mem_ball.mp hY]))).2
    let s : ConstraintRow S := Sum.inl ⟨i, ⟨(k, l), hkl⟩⟩
    have hpos_X'' : 0 < (constraintMatrix X'' *ᵥ p₁) s := by
      rw [mulVec_constraintMatrix_inl]
      exact (isBalanced_iff_incentive_pos hp₁_X'').mp hp₁_bal i k l hk_nz hw_ne
    obtain ⟨r, hr, hpos_r⟩ := (OrientedMatroid.slicedPolyhedron_positivity_iff_of_sign_det_eq
      (constraintMatrix_fullColRank X) (sameSignPattern_def X X'' ▸ hXX'')
      (sumWeightsLinear_cone_pos X) (sumWeightsLinear_cone_pos X'') s).mpr
      ⟨p₁, correlatedPolytope_eq_slicedPolyhedron X'' ▸ hp₁_X'', hpos_X''⟩
    rw [← correlatedPolytope_eq_slicedPolyhedron X] at hr
    rw [mulVec_constraintMatrix_inl] at hpos_r
    linarith [hinc_zero r hr i k l ((hp₁_supp i k).mp hk_nz) ((hp₁_supp i l).mp hl_nz)]
  have hno_fin : ∀ Y ∈ Metric.ball X (ε / 2), ¬ {σ : ∀ i, Convexity.StdSimplex ℝ (S i) |
      GameTheory.IsMixedNashEquilibrium Y σ}.Finite := by
    intro Y hY hfin
    have hXY : SameSignPattern X Y := (hε (by linarith [Metric.mem_ball.mp hY])).2
    have hnot_Y : ¬ (correlatedPolytope Y).Subsingleton := fun hsub_Y ↦
      hnot ((subsingleton_iff_affineDim_eq_zero _).mpr
        ((remarkGenericness_one hXY).2.trans ((subsingleton_iff_affineDim_eq_zero _).mp hsub_Y)))
    have htwo_Y : ∃ p₁ ∈ correlatedPolytope Y, ∃ p₂ ∈ correlatedPolytope Y, p₁ ≠ p₂ := by
      by_contra hall
      push Not at hall
      exact hnot_Y fun a ha b hb ↦ hall a ha b hb
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := htwo_Y
    let seg : ℝ → ((∀ j, S j) → ℝ) := fun t ↦ (1 - t) • p₁ + t • p₂
    have hseg_inj : Set.InjOn seg (Set.Icc (0 : ℝ) 1) := fun t₁ _ t₂ _ heq ↦ by
      have hsub : (t₁ - t₂) • (p₂ - p₁) = 0 := by
        have hcalc : seg t₁ - seg t₂ = (t₁ - t₂) • (p₂ - p₁) := by
          ext a; simp only [seg, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [← hcalc, sub_eq_zero.mpr heq]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hp₁₂.symm))
    have hinf_Y : (correlatedPolytope Y).Infinite :=
      ((Set.Icc_infinite zero_lt_one).image hseg_inj).mono (by
        rintro _ ⟨t, ht, rfl⟩
        exact (convex_correlatedPolytope Y) hp₁ hp₂ (sub_nonneg.mpr ht.2) ht.1 (by ring))
    let toTensor : (∀ i, Convexity.StdSimplex ℝ (S i)) → ((∀ j, S j) → ℝ) :=
      fun σ ↦ productTensor fun i ↦ (⇑(σ i).weights : S i → ℝ)
    exact hinf_Y ((hfin.image toTensor).subset fun p hp ↦
      let ⟨σ, hσ, hp_eq⟩ := (remarkR_two_nash_iff hp).mp (hall_nash_ball Y hY p hp)
      ⟨σ, hσ, hp_eq.symm⟩)
  obtain ⟨Y, hY_ball, hY_fin⟩ :=
    Metric.dense_iff.mp (GameTheory.dense_setOf_finite_isMixedNashEquilibrium (ι := ι) (A := S))
      X (ε / 2) (by positivity)
  exact hno_fin Y hY_ball hY_fin

end NotAllNash

end Papers.arxiv_2608_04924

end
