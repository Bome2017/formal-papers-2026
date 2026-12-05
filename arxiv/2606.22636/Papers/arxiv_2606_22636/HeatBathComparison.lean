module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import Papers.arxiv_2606_22636.PathCoupling
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.GibbsAveraging

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of the Binary Swap Chain with the Two-Row Heat-Bath Chain

This module formalizes Section 3 (Lemma 3.1, `lem:two-column`) of Weibo Fu, Qian Qin, and
Guanyang Wang, *Spectral Gap for the Binary Fixed-Margin Swap Chain* (`arXiv:2606.22636`),
establishing the spectral gap comparison
`((n.choose 2 : ℝ)⁻¹) * (heatBathMatrix r c).spectralGap ≤ (lazySwapMatrix r c).spectralGap`.

## Main Results

- `SubSlice`, `subSliceSwapStep`, `condNonLazySwapMatrix`, `condSwapMatrix`: the conditional
  lazy swap chain `P_csw` on `k`-subsets of a fixed column subset `T ⊆ Fin n`.
- `subSliceDist`, `condSwapMatrix_dirichletEnergy_ge`: geodesic path coupling on `SubSlice n T k`
  via an involution coupling, giving the Poincaré inequality
  `((n.choose 2 : ℝ)⁻¹) * l2Var ν g ≤ (condSwapMatrix n T k).dirichletEnergy ν g`.
- `RowPairFibre`, `fibreEquivSubSlice`: explicit bijection between each two-row fibre of
  `FixedMarginSpace r c` and `SubSlice n T k` intertwining `swapMove` and `subSliceSwapStep`.
- `dirichletEnergy_lazySwapMatrix_ge_heatBath` and `spectralGap_lazySwapMatrix_ge_heatBath`:
  Dirichlet-form and spectral gap comparisons (Lemma 3.1).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

/-! ## Part 1: Conditional Swap Chain on `k`-Subsets of `T ⊆ Fin n` -/

/-- The finite state space of `k`-element subsets of a fixed column subset `T ⊆ Fin n`. -/
abbrev SubSlice (n : ℕ) (T : Finset (Fin n)) (k : ℕ) : Type :=
  {S : Finset (Fin n) // S ⊆ T ∧ S.card = k}

private theorem card_inter_pair_eq_one_iff {α : Type*} [DecidableEq α]
    (A : Finset α) {u v : α} (huv : u ≠ v) :
    (A ∩ ({u, v} : Finset α)).card = 1 ↔ (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A) := by
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · have h : A ∩ {u, v} = {u, v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl) <;> simp [hu, hv]
    simp [h, Finset.card_pair huv, hu, hv]
  · have h : A ∩ {u, v} = {u} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx hv
      · rintro rfl; exact ⟨hu, Or.inl rfl⟩
    simp [h, hu, hv]
  · have h : A ∩ {u, v} = {v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx hu
        · rfl
      · rintro rfl; exact ⟨hv, Or.inr rfl⟩
    simp [h, hu, hv]
  · have h : A ∩ {u, v} = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hx (rfl | rfl) <;> [exact hu hx; exact hv hx]
    simp [h, hu, hv]

/-- Local swap step on `SubSlice n T k` for a column pair `φ`: if `φ ⊆ T` and `|S ∩ φ| = 1`,
replace `S` by `symmDiff S φ` (swapping the element in `S ∩ φ` with the element in `φ \ S`),
and otherwise leave `S` unchanged. -/
def subSliceSwapStep {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (φ : IndexPair n) (S : SubSlice n T k) : SubSlice n T k :=
  if h : φ.1 ⊆ T ∧ (S.1 ∩ φ.1).card = 1 then
    ⟨symmDiff S.1 φ.1,
      fun x hx ↦ by
        rcases Finset.mem_symmDiff.mp hx with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact S.2.1 hx
        · exact h.1 hx,
      by
        have hdisj : Disjoint (S.1 \ φ.1) (φ.1 \ S.1) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have h1 := Finset.card_sdiff_add_card_inter S.1 φ.1
        have h2 := Finset.card_sdiff_add_card_inter φ.1 S.1
        rw [Finset.inter_comm] at h2
        change ((S.1 \ φ.1) ∪ (φ.1 \ S.1)).card = k
        rw [Finset.card_union_of_disjoint hdisj]
        have := S.2.2; have := φ.2; have := h.2
        omega⟩
  else S

/-- Underlying finset of `subSliceSwapStep φ S`. -/
@[simp]
theorem subSliceSwapStep_val {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (φ : IndexPair n) (S : SubSlice n T k) :
    (subSliceSwapStep φ S).1 =
      if φ.1 ⊆ T ∧ (S.1 ∩ φ.1).card = 1 then symmDiff S.1 φ.1 else S.1 := by
  dsimp only [subSliceSwapStep]
  split_ifs <;> rfl

/-- `subSliceSwapStep φ` is an involution on `SubSlice n T k`. -/
@[simp]
theorem subSliceSwapStep_involutive {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (φ : IndexPair n) (S : SubSlice n T k) :
    subSliceSwapStep φ (subSliceSwapStep φ S) = S := by
  apply Subtype.ext
  by_cases h : φ.1 ⊆ T ∧ (S.1 ∩ φ.1).card = 1
  · have hval : (subSliceSwapStep φ S).1 = symmDiff S.1 φ.1 := by simp [h]
    have hinter_eq : symmDiff S.1 φ.1 ∩ φ.1 = φ.1 \ S.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
    have hinter' : ((subSliceSwapStep φ S).1 ∩ φ.1).card = 1 := by
      rw [hval, hinter_eq]
      have hcard := Finset.card_sdiff_add_card_inter φ.1 S.1
      rw [Finset.inter_comm, φ.2, h.2] at hcard
      omega
    have h' : φ.1 ⊆ T ∧ ((subSliceSwapStep φ S).1 ∩ φ.1).card = 1 := ⟨h.1, hinter'⟩
    rw [subSliceSwapStep_val, ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), hval,
      symmDiff_symmDiff_cancel_right]
  · have hval : subSliceSwapStep φ S = S := Subtype.ext (by simp [h])
    rw [hval, hval]

/-- Because `subSliceSwapStep φ` is involutive, `subSliceSwapStep φ S = S'` iff
`subSliceSwapStep φ S' = S`. -/
theorem subSliceSwapStep_eq_iff {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (φ : IndexPair n) (S S' : SubSlice n T k) :
    subSliceSwapStep φ S = S' ↔ subSliceSwapStep φ S' = S := by
  constructor <;> rintro rfl <;> exact subSliceSwapStep_involutive φ _

/-- Non-lazy conditional swap transition matrix on `SubSlice n T k`. -/
noncomputable def condNonLazySwapMatrix (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    Matrix (SubSlice n T k) (SubSlice n T k) ℝ :=
  Matrix.of fun S S' ↦
    (n.choose 2 : ℝ)⁻¹ *
      ∑ φ : IndexPair n, if subSliceSwapStep φ S = S' then (1 : ℝ) else 0

/-- Definitional equation for `condNonLazySwapMatrix`. -/
theorem condNonLazySwapMatrix_def (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    condNonLazySwapMatrix n T k =
      Matrix.of fun S S' ↦
        (n.choose 2 : ℝ)⁻¹ *
          ∑ φ : IndexPair n, if subSliceSwapStep φ S = S' then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `condNonLazySwapMatrix`. -/
@[simp]
theorem condNonLazySwapMatrix_apply (n : ℕ) (T : Finset (Fin n)) (k : ℕ)
    (S S' : SubSlice n T k) :
    condNonLazySwapMatrix n T k S S' =
      (n.choose 2 : ℝ)⁻¹ *
        ∑ φ : IndexPair n, if subSliceSwapStep φ S = S' then (1 : ℝ) else 0 := by
  rfl

/-- Lazy conditional swap transition matrix `P_csw` on `SubSlice n T k`. -/
noncomputable def condSwapMatrix (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    Matrix (SubSlice n T k) (SubSlice n T k) ℝ :=
  (condNonLazySwapMatrix n T k).lazyChain

/-- Definitional equation for `condSwapMatrix`. -/
theorem condSwapMatrix_def (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    condSwapMatrix n T k = (condNonLazySwapMatrix n T k).lazyChain := by
  rfl

/-- Entrywise evaluation of `condSwapMatrix`. -/
theorem condSwapMatrix_apply (n : ℕ) (T : Finset (Fin n)) (k : ℕ)
    (S S' : SubSlice n T k) :
    condSwapMatrix n T k S S' =
      (1 / 2 : ℝ) * ((if S = S' then 1 else 0) + condNonLazySwapMatrix n T k S S') :=
  Matrix.lazyChain_apply (condNonLazySwapMatrix n T k) S S'

/-- `condNonLazySwapMatrix` is a stochastic matrix whenever `2 ≤ n`. -/
theorem isStochasticMatrix_condNonLazySwapMatrix (n : ℕ) (T : Finset (Fin n)) (k : ℕ)
    (hn : 2 ≤ n) : IsStochasticMatrix (condNonLazySwapMatrix n T k) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun S S' ↦ ?_, fun S ↦ ?_⟩
  · rw [condNonLazySwapMatrix_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · simp only [condNonLazySwapMatrix_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, card_indexPair, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'

/-- `condSwapMatrix` is a stochastic matrix whenever `2 ≤ n`. -/
theorem isStochasticMatrix_condSwapMatrix (n : ℕ) (T : Finset (Fin n)) (k : ℕ)
    (hn : 2 ≤ n) : IsStochasticMatrix (condSwapMatrix n T k) :=
  Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_condNonLazySwapMatrix n T k hn)

/-- `condNonLazySwapMatrix` is reversible with respect to the uniform distribution. -/
theorem isReversibleMeasure_condNonLazySwapMatrix (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    IsReversibleMeasure (condNonLazySwapMatrix n T k) (uniformDist (SubSlice n T k)) := by
  rw [isReversibleMeasure_iff]
  intro S S'
  simp only [uniformDist_apply, condNonLazySwapMatrix_apply, subSliceSwapStep_eq_iff]

/-- `condSwapMatrix` is reversible with respect to the uniform distribution. -/
theorem isReversibleMeasure_condSwapMatrix (n : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    IsReversibleMeasure (condSwapMatrix n T k) (uniformDist (SubSlice n T k)) :=
  Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_condNonLazySwapMatrix n T k)

/-! ## Geodesic Distance and Involution Path Coupling on `SubSlice n T k` -/

/-- Graphical (Johnson) distance on `SubSlice n T k`: `d(S, S') = |S \ S'|`. -/
def subSliceDist {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (S S' : SubSlice n T k) : ℕ :=
  (S.1 \ S'.1).card

/-- Definitional equation for `subSliceDist`. -/
theorem subSliceDist_def {n : ℕ} {T : Finset (Fin n)} {k : ℕ} :
    (subSliceDist (n := n) (T := T) (k := k)) = fun S S' ↦ (S.1 \ S'.1).card := by
  rfl

/-- Evaluation of `subSliceDist`. -/
@[simp]
theorem subSliceDist_apply {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (S S' : SubSlice n T k) : subSliceDist S S' = (S.1 \ S'.1).card := by
  rfl

/-- `subSliceDist S S = 0`. -/
theorem subSliceDist_self {n : ℕ} {T : Finset (Fin n)} {k : ℕ} (S : SubSlice n T k) :
    subSliceDist S S = 0 := by
  simp

/-- `subSliceDist` is symmetric because all elements of `SubSlice n T k` have cardinality `k`. -/
theorem subSliceDist_symm {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (S S' : SubSlice n T k) : subSliceDist S S' = subSliceDist S' S := by
  simp only [subSliceDist_apply]
  have h1 := Finset.card_sdiff_add_card_inter S.1 S'.1
  have h2 := Finset.card_sdiff_add_card_inter S'.1 S.1
  rw [Finset.inter_comm, S'.2.2] at h2
  rw [S.2.2] at h1
  omega

/-- Distinct elements of `SubSlice n T k` have strictly positive distance. -/
theorem subSliceDist_pos_of_ne {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    {S S' : SubSlice n T k} (hne : S ≠ S') : 0 < subSliceDist S S' := by
  rw [subSliceDist_apply, Finset.card_pos]
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [S.2.2, S'.2.2])))

/-- Geodesic single-step property of `subSliceDist`: any distinct `S, S'` admit an intermediate
`Z` with `d(S, Z) = 1` and `d(Z, S') + 1 = d(S, S')`. -/
theorem subSliceDist_step {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    {S S' : SubSlice n T k} (hne : S ≠ S') :
    ∃ Z : SubSlice n T k, subSliceDist S Z = 1 ∧ subSliceDist Z S' + 1 = subSliceDist S S' := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (subSliceDist_pos_of_ne hne)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (subSliceDist_pos_of_ne hne.symm)
  obtain ⟨huS, huS'⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvS', hvS⟩ := Finset.mem_sdiff.mp hv
  have huv : u ≠ v := fun h ↦ hvS (h ▸ huS)
  let Zset : Finset (Fin n) := insert v (S.1.erase u)
  have hZsub : Zset ⊆ T := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact S'.2.1 hvS'
    · exact S.2.1 (Finset.mem_of_mem_erase hx)
  have hZcard : Zset.card = k := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hvS (Finset.mem_of_mem_erase h))]
    have her := Finset.card_erase_add_one huS
    rw [S.2.2] at her; omega
  refine ⟨⟨Zset, hZsub, hZcard⟩, ?_, ?_⟩
  · have hsdiff : S.1 \ Zset = {u} := by
      ext x; simp only [Zset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      exact ⟨fun ⟨hxS, hnot⟩ ↦ by_contra fun hxu ↦ hnot (Or.inr ⟨hxu, hxS⟩),
        fun h ↦ by
          rcases h with rfl
          exact ⟨huS, fun h' ↦ by rcases h' with h' | ⟨h', _⟩ <;> simp_all⟩⟩
    rw [subSliceDist_apply, hsdiff, Finset.card_singleton]
  · have hsdiff : Zset \ S'.1 = (S.1 \ S'.1).erase u := by
      ext x; simp only [Zset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨h, hxS'⟩ ↦ ?_, fun ⟨hxu, hxS, hxS'⟩ ↦ ⟨Or.inr ⟨hxu, hxS⟩, hxS'⟩⟩
      rcases h with rfl | ⟨hxu, hxS⟩
      · exact absurd hvS' hxS'
      · exact ⟨hxu, hxS, hxS'⟩
    rw [subSliceDist_apply, subSliceDist_apply, hsdiff]
    exact Finset.card_erase_add_one hu

private theorem exists_swap_of_subSliceDist_eq_one {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    {S S' : SubSlice n T k} (h : subSliceDist S S' = 1) :
    ∃ (u u' : Fin n), u ≠ u' ∧ u ∈ S.1 ∧ u ∉ S'.1 ∧ u' ∈ S'.1 ∧ u' ∉ S.1 ∧
      S'.1 = insert u' (S.1.erase u) := by
  have h2 : (S'.1 \ S.1).card = 1 := by rw [← subSliceDist_apply, ← subSliceDist_symm, h]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
  obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp h2
  obtain ⟨huS, huS'⟩ := Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)
  obtain ⟨hu'S', hu'S⟩ := Finset.mem_sdiff.mp (hu' ▸ Finset.mem_singleton_self u')
  refine ⟨u, u', fun heq ↦ hu'S (heq ▸ huS), huS, huS', hu'S', hu'S, ?_⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hxS'
    by_cases hxS : x ∈ S.1
    · exact Or.inr ⟨fun h ↦ huS' (h ▸ hxS'), hxS⟩
    · exact Or.inl (Finset.mem_singleton.mp (hu' ▸ Finset.mem_sdiff.mpr ⟨hxS', hxS⟩))
  · rintro (rfl | ⟨hxu, hxS⟩)
    · exact hu'S'
    · exact by_contra fun hxS' ↦
        hxu (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hxS, hxS'⟩))

private def mapIndexPair {n : ℕ} (τ : Equiv.Perm (Fin n)) : IndexPair n ≃ IndexPair n where
  toFun φ := ⟨φ.1.map τ.toEmbedding, by rw [Finset.card_map, φ.2]⟩
  invFun φ := ⟨φ.1.map τ.symm.toEmbedding, by rw [Finset.card_map, φ.2]⟩
  left_inv φ := Subtype.ext (by ext x; simp)
  right_inv φ := Subtype.ext (by ext x; simp)

private theorem card_sdiff_map_swap_le_one {n : ℕ} (A : Finset (Fin n)) (u u' : Fin n) :
    (A \ A.map (Equiv.swap u u').toEmbedding).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and] at hx hy
  have hτ : ∀ z, z ∈ A → (∀ a ∈ A, Equiv.swap u u' a ≠ z) →
      Equiv.swap u u' z ∉ A ∧ (z = u ∨ z = u') := fun z hz hnot ↦ by
    have h1 : Equiv.swap u u' z ∉ A := fun hA ↦ hnot _ hA (Equiv.swap_apply_self u u' z)
    refine ⟨h1, by_contra fun h ↦ ?_⟩
    push Not at h
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2] at h1
    exact h1 hz
  obtain ⟨hτx, hxeq⟩ := hτ x hx.1 hx.2
  obtain ⟨_, hyeq⟩ := hτ y hy.1 hy.2
  rcases hxeq with rfl | rfl <;> rcases hyeq with rfl | rfl
  · rfl
  · rw [Equiv.swap_apply_left] at hτx; exact absurd hy.1 hτx
  · rw [Equiv.swap_apply_right] at hτx; exact absurd hy.1 hτx
  · rfl

private theorem subSliceSwapStep_map_swap {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    {S S' : SubSlice n T k} {u u' : Fin n} (huT : u ∈ T) (hu'T : u' ∈ T)
    (hS'map : S'.1 = S.1.map (Equiv.swap u u').toEmbedding) (φ : IndexPair n) :
    (subSliceSwapStep (mapIndexPair (Equiv.swap u u') φ) S').1 =
      (subSliceSwapStep φ S).1.map (Equiv.swap u u').toEmbedding := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap u u'
  have hT_mem : ∀ x, τ x ∈ T ↔ x ∈ T := fun x ↦ by
    by_cases hxu : x = u
    · subst hxu; simp [τ, huT, hu'T]
    · by_cases hxu' : x = u'
      · subst hxu'; simp [τ, huT, hu'T]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hxu hxu']
  have hTmap : T.map τ.toEmbedding = T := by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (hT_mem y).mpr hy,
      fun hx ↦ ⟨τ x, (hT_mem x).mpr hx, Equiv.swap_apply_self u u' x⟩⟩
  have hsub_iff : (mapIndexPair τ φ).1 ⊆ T ↔ φ.1 ⊆ T := by
    change φ.1.map τ.toEmbedding ⊆ T ↔ φ.1 ⊆ T
    conv_lhs => rw [← hTmap]
    exact Finset.map_subset_map
  have hinter_card : (S'.1 ∩ (mapIndexPair τ φ).1).card = (S.1 ∩ φ.1).card := by
    have hS'map' : S'.1 = S.1.map τ.toEmbedding := hS'map
    change (S'.1 ∩ φ.1.map τ.toEmbedding).card = (S.1 ∩ φ.1).card
    rw [hS'map', ← Finset.map_inter, Finset.card_map]
  have hsymm_map : symmDiff S'.1 (mapIndexPair τ φ).1 =
      (symmDiff S.1 φ.1).map τ.toEmbedding := by
    rw [hS'map]
    change symmDiff (S.1.map τ.toEmbedding) (φ.1.map τ.toEmbedding) =
      (symmDiff S.1 φ.1).map τ.toEmbedding
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro (⟨⟨y, hy, rfl⟩, hnot⟩ | ⟨⟨y, hy, rfl⟩, hnot⟩)
      · exact ⟨y, Or.inl ⟨hy, fun h ↦ hnot ⟨y, h, rfl⟩⟩, rfl⟩
      · exact ⟨y, Or.inr ⟨hy, fun h ↦ hnot ⟨y, h, rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hyS, hyφ⟩ | ⟨hyφ, hyS⟩, rfl⟩
      · exact Or.inl ⟨⟨y, hyS, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ hyφ (τ.injective hzy ▸ hz)⟩
      · exact Or.inr ⟨⟨y, hyφ, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ hyS (τ.injective hzy ▸ hz)⟩
  have hcond_iff :
      ((mapIndexPair τ φ).1 ⊆ T ∧ (S'.1 ∩ (mapIndexPair τ φ).1).card = 1) ↔
        (φ.1 ⊆ T ∧ (S.1 ∩ φ.1).card = 1) := by
    rw [hsub_iff, hinter_card]
  change (subSliceSwapStep (mapIndexPair τ φ) S').1 =
    (subSliceSwapStep φ S).1.map τ.toEmbedding
  rw [subSliceSwapStep_val, subSliceSwapStep_val]
  by_cases hcond : φ.1 ⊆ T ∧ (S.1 ∩ φ.1).card = 1
  · have hcond' := hcond_iff.mpr hcond
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    exact hsymm_map
  · have hcond' : ¬((mapIndexPair τ φ).1 ⊆ T ∧ (S'.1 ∩ (mapIndexPair τ φ).1).card = 1) :=
      fun h ↦ hcond (hcond_iff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    exact hS'map

private theorem exists_coupling_condSwapMatrix {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (hn : 2 ≤ n) (S S' : SubSlice n T k) (hadj : subSliceDist S S' = 1) :
    ∃ μ : SubSlice n T k → SubSlice n T k → ℝ,
      IsStepCoupling (condSwapMatrix n T k) S S' μ ∧
        ∑ a, ∑ b, μ a b * (subSliceDist a b : ℝ) ≤ 1 - (n.choose 2 : ℝ)⁻¹ := by
  obtain ⟨u, u', huu', huS, _, hu'S', hu'S, hS'eq⟩ :=
    exists_swap_of_subSliceDist_eq_one hadj
  let τ : Equiv.Perm (Fin n) := Equiv.swap u u'
  let φ₀ : IndexPair n := mkIndexPair huu'
  have hS'map : S'.1 = S.1.map τ.toEmbedding := by
    ext x; rw [hS'eq]
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro (rfl | ⟨hxu, hxS⟩)
      · exact ⟨u, huS, by simp [τ]⟩
      · have hxu' : x ≠ u' := fun h ↦ hu'S (h ▸ hxS)
        exact ⟨x, hxS, by simp [τ, Equiv.swap_apply_of_ne_of_ne hxu hxu']⟩
    · rintro ⟨y, hyS, rfl⟩
      by_cases hyu : y = u
      · subst hyu; exact Or.inl (by simp [τ])
      · have hyu' : y ≠ u' := fun h ↦ hu'S (h ▸ hyS)
        rw [Equiv.swap_apply_of_ne_of_ne hyu hyu']
        exact Or.inr ⟨hyu, hyS⟩
  have hstepφ₀ : subSliceSwapStep φ₀ S = S' := by
    apply Subtype.ext
    have hsub : φ₀.1 ⊆ T := by
      simp [φ₀, Finset.insert_subset_iff, S.2.1 huS, S'.2.1 hu'S']
    have hcard : (S.1 ∩ φ₀.1).card = 1 := by
      rw [show φ₀.1 = {u, u'} from mkIndexPair_val huu']
      exact (card_inter_pair_eq_one_iff S.1 huu').mpr (Or.inl ⟨huS, hu'S⟩)
    rw [subSliceSwapStep_val, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hsub, hcard⟩ h), hS'eq]
    ext x; simp only [φ₀, mkIndexPair_val, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (⟨hxS, hnot⟩ | ⟨rfl | rfl, hxnot⟩)
      · exact Or.inr ⟨fun h ↦ hnot (Or.inl h), hxS⟩
      · exact absurd huS hxnot
      · exact Or.inl rfl
    · rintro (rfl | ⟨hxu, hxS⟩)
      · exact Or.inr ⟨Or.inr rfl, hu'S⟩
      · refine Or.inl ⟨hxS, fun h ↦ ?_⟩
        rcases h with rfl | rfl
        · exact hxu rfl
        · exact hu'S hxS
  have hstepφ₀' : subSliceSwapStep φ₀ S' = S := (subSliceSwapStep_eq_iff φ₀ S S').mp hstepφ₀
  have hmapφ₀ : mapIndexPair τ φ₀ = φ₀ := by
    apply Subtype.ext; ext x
    simp only [mapIndexPair, Equiv.coe_fn_mk, φ₀, mkIndexPair_val, Finset.mem_map,
      Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hy, h⟩ ↦ by rcases hy with rfl | rfl <;> simp [τ, ← h],
      fun hx ↦ by
        rcases hx with rfl | rfl
        · exact ⟨u', Or.inr rfl, by simp [τ]⟩
        · exact ⟨u, Or.inl rfl, by simp [τ]⟩⟩
  have hchoose_ge : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le zero_lt_one hchoose_ge
  let p : ℝ := (2 * (n.choose 2 : ℝ))⁻¹
  have hp_nonneg : 0 ≤ p := by positivity
  have hhalf_sub_p : 0 ≤ 1 / 2 - p := by
    have : p ≤ 1 / 2 := by
      dsimp only [p]; rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hmarg_eq : ∀ (S₀ c : SubSlice n T k),
      ((if c = S₀ then (1 / 2 : ℝ) - p else 0) + (if c = S₀ then p else 0)) +
        ∑ φ : IndexPair n, (if c = subSliceSwapStep φ S₀ then p else 0) =
        condSwapMatrix n T k S₀ c := by
    intro S₀ c
    have h1 : (if c = S₀ then (1 / 2 : ℝ) - p else 0) + (if c = S₀ then p else 0) =
        (1 / 2 : ℝ) * (if S₀ = c then 1 else 0) := by
      by_cases h : c = S₀
      · subst h; simp
      · simp [h, Ne.symm h]
    have h2 : (∑ φ : IndexPair n, if c = subSliceSwapStep φ S₀ then p else 0) =
        (1 / 2 : ℝ) * ((n.choose 2 : ℝ)⁻¹ *
          ∑ φ : IndexPair n, if subSliceSwapStep φ S₀ = c then (1 : ℝ) else 0) := by
      have hp_eq : p = (1 / 2 : ℝ) * (n.choose 2 : ℝ)⁻¹ := by
        dsimp only [p]; rw [mul_inv, one_div]
      rw [← mul_assoc, ← hp_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases h : c = subSliceSwapStep φ S₀
      · simp [h]
      · simp [h, Ne.symm h]
    rw [condSwapMatrix_apply, condNonLazySwapMatrix_apply, mul_add, h1, h2]
  let μ : SubSlice n T k → SubSlice n T k → ℝ := fun a b ↦
    (if a = S ∧ b = S' then (1 / 2 : ℝ) - p else 0) +
    (if a = S' ∧ b = S' then p else 0) +
    (if a = S ∧ b = S then p else 0) +
    ∑ φ ∈ Finset.univ.erase φ₀,
      if a = subSliceSwapStep φ S ∧ b = subSliceSwapStep (mapIndexPair τ φ) S' then p else 0
  refine ⟨μ, ?_, ?_⟩
  · rw [isStepCoupling_iff]
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
    · dsimp only [μ]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · split_ifs <;> [exact hhalf_sub_p; exact le_rfl]
      · split_ifs <;> [exact hp_nonneg; exact le_rfl]
      · split_ifs <;> [exact hp_nonneg; exact le_rfl]
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hp_nonneg; exact le_rfl]
    · have hsp : ∀ x y (w : ℝ), (∑ b : SubSlice n T k, if a = x ∧ b = y then w else 0) =
          if a = x then w else 0 := fun x y w ↦ by by_cases h : a = x <;> simp [h]
      dsimp only [μ]
      simp only [Finset.sum_add_distrib]
      rw [hsp, hsp, hsp, Finset.sum_comm]
      simp only [hsp]
      have hsum : (if a = S' then p else 0) +
          ∑ φ ∈ Finset.univ.erase φ₀, (if a = subSliceSwapStep φ S then p else 0) =
          ∑ φ : IndexPair n, if a = subSliceSwapStep φ S then p else 0 := by
        rw [← hstepφ₀]
        exact Finset.add_sum_erase _ (fun φ ↦ if a = subSliceSwapStep φ S then p else 0)
          (Finset.mem_univ φ₀)
      rw [← hmarg_eq S a, ← hsum]; ring
    · have hsp : ∀ x y (w : ℝ), (∑ a : SubSlice n T k, if a = x ∧ b = y then w else 0) =
          if b = y then w else 0 := fun x y w ↦ by by_cases h : b = y <;> simp [h]
      dsimp only [μ]
      simp only [Finset.sum_add_distrib]
      rw [hsp, hsp, hsp, Finset.sum_comm]
      simp only [hsp]
      have hsum : (if b = S then p else 0) +
          ∑ φ ∈ Finset.univ.erase φ₀,
            (if b = subSliceSwapStep (mapIndexPair τ φ) S' then p else 0) =
          ∑ φ : IndexPair n, if b = subSliceSwapStep φ S' then p else 0 := by
        have h0 : subSliceSwapStep (mapIndexPair τ φ₀) S' = S := by rw [hmapφ₀, hstepφ₀']
        rw [← h0,
          Finset.add_sum_erase _
            (fun φ ↦ if b = subSliceSwapStep (mapIndexPair τ φ) S' then p else 0)
            (Finset.mem_univ φ₀)]
        exact Equiv.sum_comp (mapIndexPair τ) (fun φ ↦ if b = subSliceSwapStep φ S' then p else 0)
      rw [← hmarg_eq S' b, ← hsum]; ring
  · have hsum_pt : ∀ (x y : SubSlice n T k) (w : ℝ),
        (∑ a, ∑ b, (if a = x ∧ b = y then w else 0) * (subSliceDist a b : ℝ)) =
          w * (subSliceDist x y : ℝ) := fun x y w ↦ by
      have hi : ∀ a, (∑ b, (if a = x ∧ b = y then w else 0) * (subSliceDist a b : ℝ)) =
          if a = x then w * (subSliceDist x y : ℝ) else 0 := fun a ↦ by
        by_cases h : a = x <;> simp [h]
      simp_rw [hi]
      simp
    have hexpand :
        (∑ a, ∑ b, μ a b * (subSliceDist a b : ℝ)) =
          ((1 / 2 : ℝ) - p) * (subSliceDist S S' : ℝ) +
          p * (subSliceDist S' S' : ℝ) + p * (subSliceDist S S : ℝ) +
          ∑ φ ∈ Finset.univ.erase φ₀,
            p * (subSliceDist (subSliceSwapStep φ S)
              (subSliceSwapStep (mapIndexPair τ φ) S') : ℝ) := by
      dsimp only [μ]
      simp only [add_mul, Finset.sum_add_distrib, hsum_pt]
      congr 1
      calc
        _ = ∑ a, ∑ b, ∑ φ ∈ Finset.univ.erase φ₀,
              (if a = subSliceSwapStep φ S ∧ b = subSliceSwapStep (mapIndexPair τ φ) S'
              then p else 0) * (subSliceDist a b : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
        _ = ∑ a, ∑ φ ∈ Finset.univ.erase φ₀, ∑ b, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ φ ∈ Finset.univ.erase φ₀, ∑ a, ∑ b, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun φ _ ↦ hsum_pt _ _ p
    rw [hexpand, hadj, subSliceDist_self, subSliceDist_self]
    simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
    have hsum_le :
        (∑ φ ∈ Finset.univ.erase φ₀,
            p * (subSliceDist (subSliceSwapStep φ S)
              (subSliceSwapStep (mapIndexPair τ φ) S') : ℝ)) ≤
          ((n.choose 2 : ℝ) - 1) * p := by
      calc
        _ ≤ ∑ _φ ∈ Finset.univ.erase φ₀, p := Finset.sum_le_sum fun φ _ ↦ by
            have h1 : subSliceDist (subSliceSwapStep φ S)
                (subSliceSwapStep (mapIndexPair τ φ) S') ≤ 1 := by
              rw [subSliceDist_apply,
                subSliceSwapStep_map_swap (S.2.1 huS) (S'.2.1 hu'S') hS'map φ]
              exact card_sdiff_map_swap_le_one (subSliceSwapStep φ S).1 u u'
            have h1r : (subSliceDist (subSliceSwapStep φ S)
                (subSliceSwapStep (mapIndexPair τ φ) S') : ℝ) ≤ 1 := by exact_mod_cast h1
            exact (mul_le_mul_of_nonneg_left h1r hp_nonneg).trans_eq (mul_one p)
        _ = ((Finset.univ.erase φ₀).card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n.choose 2 : ℝ) - 1) * p := by
            have hc : ((Finset.univ.erase φ₀).card : ℝ) + 1 = (n.choose 2 : ℝ) := by
              exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ φ₀)).trans
                (by rw [Finset.card_univ, card_indexPair])
            rw [show ((Finset.univ.erase φ₀).card : ℝ) = (n.choose 2 : ℝ) - 1 by linarith]
    have hnp : (n.choose 2 : ℝ) * p = 1 / 2 := by dsimp only [p]; field_simp [hchoose_pos.ne']
    have h2p : 2 * p = (n.choose 2 : ℝ)⁻¹ := by dsimp only [p]; field_simp [hchoose_pos.ne']
    linarith

/-- Poincaré inequality for the conditional lazy swap chain `condSwapMatrix n T k` on
`SubSlice n T k`, proved by Bubley–Dyer path coupling. -/
theorem condSwapMatrix_dirichletEnergy_ge {n : ℕ} {T : Finset (Fin n)} {k : ℕ}
    (hn : 2 ≤ n) [Nonempty (SubSlice n T k)] (g : SubSlice n T k → ℝ) :
    (n.choose 2 : ℝ)⁻¹ * l2Var (uniformDist (SubSlice n T k)) g ≤
      (condSwapMatrix n T k).dirichletEnergy (uniformDist (SubSlice n T k)) g := by
  have hκ0 : 0 ≤ 1 - (n.choose 2 : ℝ)⁻¹ := by
    have h1 : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    linarith [inv_le_one_of_one_le₀ h1]
  have hpoinc :=
    one_sub_mul_l2Var_le_dirichletEnergy_of_natPathCoupling
      (isStochasticMatrix_condSwapMatrix n T k hn)
      (isReversibleMeasure_condSwapMatrix n T k)
      (isProbDist_uniformDist (SubSlice n T k))
      (uniformDist_pos (SubSlice n T k))
      subSliceDist_self subSliceDist_pos_of_ne subSliceDist_step hκ0
      (exists_coupling_condSwapMatrix hn) g
  simpa only [sub_sub_cancel] using hpoinc

/-! ## Part 2: Fibre Bijection and Dirichlet Form Comparison (Lemma 3.1) -/

/-- The fibre of `FixedMarginSpace r c` consisting of matrices agreeing with `X₀` on all rows
outside the row pair `θ`. -/
abbrev RowPairFibre {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (X₀ : FixedMarginSpace r c) : Type :=
  {X : FixedMarginSpace r c // outsideRows θ.1 X = outsideRows θ.1 X₀}

/-- Columns where rows `a` and `b` of `X₀` differ (i.e. `X₀ a j + X₀ b j = 1`). -/
def diffCols {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (a b : Fin m) (X₀ : FixedMarginSpace r c) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ X₀.1 a j ≠ X₀.1 b j

/-- Definitional equation for `diffCols`. -/
theorem diffCols_def {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (a b : Fin m) (X₀ : FixedMarginSpace r c) :
    diffCols a b X₀ = Finset.univ.filter (fun j : Fin n ↦ X₀.1 a j ≠ X₀.1 b j) := by
  rfl

/-- Membership characterization for `diffCols`. -/
@[simp]
theorem mem_diffCols {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (a b : Fin m) (X₀ : FixedMarginSpace r c) (j : Fin n) :
    j ∈ diffCols a b X₀ ↔ X₀.1 a j ≠ X₀.1 b j := by
  simp [diffCols_def]

/-- Number of columns in `diffCols a b X₀` where row `a` of `X₀` has entry `true`. -/
def topCount {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (a b : Fin m) (X₀ : FixedMarginSpace r c) : ℕ :=
  ((diffCols a b X₀).filter fun j : Fin n ↦ X₀.1 a j = true).card

/-- Definitional equation for `topCount`. -/
theorem topCount_def {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (a b : Fin m) (X₀ : FixedMarginSpace r c) :
    topCount a b X₀ = ((diffCols a b X₀).filter fun j : Fin n ↦ X₀.1 a j = true).card := by
  rfl

private theorem colSum_split_two_rows {m n : ℕ} (Y : Matrix (Fin m) (Fin n) Bool)
    {a b : Fin m} (hab : a ≠ b) (j : Fin n) :
    colSum Y j = (if Y a j then 1 else 0) + (if Y b j then 1 else 0) +
      ∑ i ∈ (Finset.univ.erase a).erase b, if Y i j then 1 else 0 := by
  rw [colSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  omega

private theorem fibre_pair_sum_eq {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) {X₀ : FixedMarginSpace r c}
    (X : RowPairFibre (mkIndexPair hab) X₀) (j : Fin n) :
    (if X.1.1 a j then 1 else 0) + (if X.1.1 b j then 1 else 0) =
      (if X₀.1 a j then 1 else 0) + (if X₀.1 b j then 1 else 0) := by
  have hcol : colSum X.1.1 j = colSum X₀.1 j := by rw [X.1.2.2 j, X₀.2.2 j]
  rw [colSum_split_two_rows X.1.1 hab j, colSum_split_two_rows X₀.1 hab j] at hcol
  have hrest :
      (∑ i ∈ (Finset.univ.erase a).erase b, if X.1.1 i j then 1 else 0) =
        ∑ i ∈ (Finset.univ.erase a).erase b, if X₀.1 i j then 1 else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hval := congrFun (congrFun X.2 ⟨i, by simp [hia, hib]⟩) j
      simp only [outsideRows_apply] at hval; rw [hval]
  omega

private theorem fibre_eq_of_not_mem_diffCols {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) {X₀ : FixedMarginSpace r c}
    (X : RowPairFibre (mkIndexPair hab) X₀) {j : Fin n} (hj : j ∉ diffCols a b X₀) :
    X.1.1 a j = X₀.1 a j ∧ X.1.1 b j = X₀.1 b j := by
  rw [mem_diffCols, not_not] at hj
  have hsum := fibre_pair_sum_eq hab X j
  cases h1 : X₀.1 a j <;> cases h2 : X₀.1 b j <;>
    cases h3 : X.1.1 a j <;> cases h4 : X.1.1 b j <;> simp_all

private theorem fibre_ne_of_mem_diffCols {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) {X₀ : FixedMarginSpace r c}
    (X : RowPairFibre (mkIndexPair hab) X₀) {j : Fin n} (hj : j ∈ diffCols a b X₀) :
    X.1.1 a j ≠ X.1.1 b j := by
  rw [mem_diffCols] at hj
  have hsum := fibre_pair_sum_eq hab X j
  cases h1 : X₀.1 a j <;> cases h2 : X₀.1 b j <;>
    cases h3 : X.1.1 a j <;> cases h4 : X.1.1 b j <;> simp_all

private theorem fibre_topCount_eq {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) {X₀ : FixedMarginSpace r c}
    (X : RowPairFibre (mkIndexPair hab) X₀) :
    ((diffCols a b X₀).filter fun j : Fin n ↦ X.1.1 a j = true).card = topCount a b X₀ := by
  rw [topCount_def, Finset.card_filter, Finset.card_filter]
  have hrow : rowSum X.1.1 a = rowSum X₀.1 a := by rw [X.1.2.1 a, X₀.2.1 a]
  rw [rowSum_apply, rowSum_apply, ← Finset.sum_add_sum_compl (diffCols a b X₀),
    ← Finset.sum_add_sum_compl (diffCols a b X₀)] at hrow
  have hcompl :
      (∑ j ∈ (diffCols a b X₀)ᶜ, if X.1.1 a j then 1 else 0) =
        ∑ j ∈ (diffCols a b X₀)ᶜ, if X₀.1 a j then 1 else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [(fibre_eq_of_not_mem_diffCols hab X (Finset.mem_compl.mp hj)).1]
  have hbool : ∀ (Y : Matrix (Fin m) (Fin n) Bool),
      (∑ j ∈ diffCols a b X₀, if Y a j = true then 1 else 0) =
        ∑ j ∈ diffCols a b X₀, if Y a j then 1 else 0 := fun Y ↦
    Finset.sum_congr rfl fun j _ ↦ by cases Y a j <;> rfl
  rw [hbool X.1.1, hbool X₀.1]
  omega

/-- Explicit bijection between a two-row fibre `RowPairFibre (mkIndexPair hab) X₀` and
`SubSlice n (diffCols a b X₀) (topCount a b X₀)`, mapping `X` to `{j ∈ T | X a j = true}`. -/
def fibreEquivSubSlice {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) (X₀ : FixedMarginSpace r c) :
    RowPairFibre (mkIndexPair hab) X₀ ≃
      SubSlice n (diffCols a b X₀) (topCount a b X₀) where
  toFun X :=
    ⟨(diffCols a b X₀).filter fun j : Fin n ↦ X.1.1 a j = true,
      Finset.filter_subset _ _, fibre_topCount_eq hab X⟩
  invFun S :=
    let T := diffCols a b X₀
    let M : Matrix (Fin m) (Fin n) Bool := Matrix.of fun i j ↦
      if i = a then (if j ∈ T then decide (j ∈ S.1) else X₀.1 a j)
      else if i = b then (if j ∈ T then decide (j ∉ S.1) else X₀.1 b j)
      else X₀.1 i j
    have hrow : ∀ i : Fin m, rowSum M i = r i := fun i ↦ by
      rw [← X₀.2.1 i, rowSum_apply, rowSum_apply]
      by_cases hia : i = a
      · subst hia
        rw [← Finset.sum_add_sum_compl T, ← Finset.sum_add_sum_compl T]
        have hT : (∑ j ∈ T, if M i j then 1 else 0) = ∑ j ∈ T, if X₀.1 i j then 1 else 0 := by
          have h1 : (∑ j ∈ T, if M i j then 1 else 0) = (T.filter (· ∈ S.1)).card := by
            rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j hj ↦ by simp [M, hj]
          have h2 : T.filter (· ∈ S.1) = S.1 :=
            Finset.ext fun j ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,
              fun h ↦ Finset.mem_filter.mpr ⟨S.2.1 h, h⟩⟩
          rw [h1, h2, S.2.2, topCount_def, Finset.card_filter]
        have hTc : (∑ j ∈ Tᶜ, if M i j then 1 else 0) = ∑ j ∈ Tᶜ, if X₀.1 i j then 1 else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by simp [M, Finset.mem_compl.mp hj]
        rw [hT, hTc]
      · by_cases hib : i = b
        · subst hib
          rw [← Finset.sum_add_sum_compl T, ← Finset.sum_add_sum_compl T]
          have hT : (∑ j ∈ T, if M i j then 1 else 0) = ∑ j ∈ T, if X₀.1 i j then 1 else 0 := by
            have h1 : (∑ j ∈ T, if M i j then 1 else 0) = (T \ S.1).card := by
              rw [← Finset.filter_notMem_eq_sdiff, Finset.card_filter]
              exact Finset.sum_congr rfl fun j hj ↦ by simp [M, hia, hj]
            have h2 : (∑ j ∈ T, if X₀.1 i j then 1 else 0) =
                (T \ (T.filter fun j ↦ X₀.1 a j = true)).card := by
              have hbool : (∑ j ∈ T, if X₀.1 i j then 1 else 0) =
                  (T.filter fun j ↦ X₀.1 i j = true).card := by
                rw [Finset.card_filter]
              rw [hbool]; congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_sdiff, T, mem_diffCols]
              cases X₀.1 a j <;> cases X₀.1 i j <;> simp
            rw [h1, h2, Finset.card_sdiff_of_subset S.2.1,
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), S.2.2, topCount_def]
          have hTc : (∑ j ∈ Tᶜ, if M i j then 1 else 0) = ∑ j ∈ Tᶜ, if X₀.1 i j then 1 else 0 :=
            Finset.sum_congr rfl fun j hj ↦ by simp [M, hia, Finset.mem_compl.mp hj]
          rw [hT, hTc]
        · exact Finset.sum_congr rfl fun j _ ↦ by simp [M, hia, hib]
    have hcol : ∀ j : Fin n, colSum M j = c j := fun j ↦ by
      rw [← X₀.2.2 j, colSum_split_two_rows M hab j, colSum_split_two_rows X₀.1 hab j]
      have hrest :
          (∑ i ∈ (Finset.univ.erase a).erase b, if M i j then 1 else 0) =
            ∑ i ∈ (Finset.univ.erase a).erase b, if X₀.1 i j then 1 else 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [M, hia, hib]
      rw [hrest]
      by_cases hj : j ∈ T
      · have hne : X₀.1 a j ≠ X₀.1 b j := (mem_diffCols a b X₀ j).mp hj
        have hMab : (if M a j then 1 else 0) + (if M b j then 1 else 0) = 1 := by
          by_cases hjS : j ∈ S.1 <;> simp [M, hab.symm, hj, hjS]
        have hXab : (if X₀.1 a j then 1 else 0) + (if X₀.1 b j then 1 else 0) = 1 := by
          cases ha : X₀.1 a j <;> cases hb : X₀.1 b j <;> simp_all
        omega
      · simp [M, hab.symm, hj]
    have hout : outsideRows (mkIndexPair hab).1 ⟨M, hrow, hcol⟩ =
        outsideRows (mkIndexPair hab).1 X₀ := by
      funext i j
      have hi : i.1 ≠ a ∧ i.1 ≠ b := by
        simpa [mkIndexPair_val, not_or] using i.2
      simp [outsideRows_apply, M, hi.1, hi.2]
    ⟨⟨M, hrow, hcol⟩, hout⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    dsimp only [Matrix.of_apply]
    by_cases hia : i = a
    · subst hia
      by_cases hj : j ∈ diffCols i b X₀
      · simp [hj]
      · simp [hj, (fibre_eq_of_not_mem_diffCols hab X hj).1]
    · by_cases hib : i = b
      · subst hib
        by_cases hj : j ∈ diffCols a i X₀
        · have hne := fibre_ne_of_mem_diffCols hab X hj
          cases ha : X.1.1 a j <;> cases hb : X.1.1 i j <;> simp_all
        · simp [hia, hj, (fibre_eq_of_not_mem_diffCols hab X hj).2]
      · have hval := congrFun (congrFun X.2 ⟨i, by simp [hia, hib]⟩) j
        simp only [outsideRows_apply] at hval; simp [hia, hib, hval]
  right_inv S := by
    apply Subtype.ext; ext j
    simp only [Finset.mem_filter, Matrix.of_apply, ↓reduceIte]
    exact ⟨fun ⟨hj, hd⟩ ↦ by simpa [hj] using hd, fun hjS ↦ by simp [S.2.1 hjS, hjS]⟩

/-- Underlying finset of `fibreEquivSubSlice hab X₀ X`. -/
@[simp]
theorem fibreEquivSubSlice_apply_val {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) (X₀ : FixedMarginSpace r c)
    (X : RowPairFibre (mkIndexPair hab) X₀) :
    (fibreEquivSubSlice hab X₀ X).1 =
      (diffCols a b X₀).filter fun j : Fin n ↦ X.1.1 a j = true := by
  rfl

/-- `fibreEquivSubSlice` intertwines `swapMove (mkIndexPair hab) φ` with `subSliceSwapStep φ`. -/
theorem fibreEquivSubSlice_swapMove {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {a b : Fin m} (hab : a ≠ b) (X₀ : FixedMarginSpace r c)
    (X : RowPairFibre (mkIndexPair hab) X₀) (φ : IndexPair n) :
    fibreEquivSubSlice hab X₀
      ⟨swapMove (mkIndexPair hab) φ X.1, by rw [outsideRows_swapMove, X.2]⟩ =
      subSliceSwapStep φ (fibreEquivSubSlice hab X₀ X) := by
  obtain ⟨u, v, huv, rfl⟩ := exists_eq_mkIndexPair φ
  have hmemT : ∀ j : Fin n, j ∈ diffCols a b X₀ ↔ X.1.1 a j ≠ X.1.1 b j := fun j ↦
    ⟨fun h ↦ fibre_ne_of_mem_diffCols hab X h, fun hne ↦ by_contra fun hnot ↦
      have h1 := fibre_eq_of_not_mem_diffCols hab X hnot
      have h2 : X₀.1 a j = X₀.1 b j := by simpa [mem_diffCols] using hnot
      hne (by rw [h1.1, h1.2, h2])⟩
  have hsub_iff : (mkIndexPair huv).1 ⊆ diffCols a b X₀ ↔
      u ∈ diffCols a b X₀ ∧ v ∈ diffCols a b X₀ := by
    simp [Finset.insert_subset_iff]
  have hcard_iff : ((fibreEquivSubSlice hab X₀ X).1 ∩ (mkIndexPair huv).1).card = 1 ↔
      (u ∈ (fibreEquivSubSlice hab X₀ X).1 ∧ v ∉ (fibreEquivSubSlice hab X₀ X).1) ∨
        (u ∉ (fibreEquivSubSlice hab X₀ X).1 ∧ v ∈ (fibreEquivSubSlice hab X₀ X).1) := by
    rw [mkIndexPair_val]
    exact card_inter_pair_eq_one_iff (fibreEquivSubSlice hab X₀ X).1 huv
  have hsw_iff :
      IsSwitchableOnPairs X.1.1 (mkIndexPair hab) (mkIndexPair huv) ↔
        (mkIndexPair huv).1 ⊆ diffCols a b X₀ ∧
          ((fibreEquivSubSlice hab X₀ X).1 ∩ (mkIndexPair huv).1).card = 1 := by
    rw [isSwitchableOnPairs_mkIndexPair_iff X.1.1 hab huv, isSwitchable_iff, hsub_iff, hcard_iff]
    simp only [fibreEquivSubSlice_apply_val, Finset.mem_filter, hmemT, hab, huv,
      ne_eq, not_false_eq_true, true_and]
    cases X.1.1 a u <;> cases X.1.1 a v <;> cases X.1.1 b u <;> cases X.1.1 b v <;> decide
  apply Subtype.ext
  rw [fibreEquivSubSlice_apply_val, subSliceSwapStep_val]
  by_cases hcond :
      (mkIndexPair huv).1 ⊆ diffCols a b X₀ ∧
        ((fibreEquivSubSlice hab X₀ X).1 ∩ (mkIndexPair huv).1).card = 1
  · have hsw := hsw_iff.mpr hcond
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    ext j
    simp only [Finset.mem_filter, swapMove_val, swapOnPairs_apply, Finset.mem_symmDiff,
      fibreEquivSubSlice_apply_val]
    have ha_mem : a ∈ (mkIndexPair hab).1 := by simp
    by_cases hjφ : j ∈ (mkIndexPair huv).1
    · have hjT : j ∈ diffCols a b X₀ := hcond.1 hjφ
      simp only [hsw, ha_mem, hjφ, hjT, true_and, ↓reduceIte, not_true_eq_false, and_false,
        false_or, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true]
    · simp only [hsw, ha_mem, hjφ, and_false, ↓reduceIte, not_false_eq_true, and_true,
        false_and, or_false]
  · have hnsw : ¬IsSwitchableOnPairs X.1.1 (mkIndexPair hab) (mkIndexPair huv) :=
      fun h ↦ hcond (hsw_iff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    ext j
    simp [swapMove_val, swapOnPairs_apply, hnsw]

private theorem l2Var_eq_half_sum_sq_sub {S : Type*} [Fintype S] {ν : S → ℝ}
    (hν : IsProbDist ν) (g : S → ℝ) :
    l2Var ν g = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, ν x * ν y * (g x - g y) ^ 2 := by
  have hsum1 : ∑ x : S, ν x = 1 := (isProbDist_iff.mp hν).2
  have hexpand :
      (∑ x : S, ∑ y : S, ν x * ν y * (g x - g y) ^ 2) =
        (∑ x : S, ν x * g x ^ 2) * (∑ y : S, ν y) -
          2 * (∑ x : S, ν x * g x) * (∑ y : S, ν y * g y) +
          (∑ x : S, ν x) * (∑ y : S, ν y * g y ^ 2) := by
    have hstep : ∀ x y : S, ν x * ν y * (g x - g y) ^ 2 =
        (ν x * g x ^ 2) * ν y - 2 * (ν x * g x) * (ν y * g y) + ν x * (ν y * g y ^ 2) :=
      fun _ _ ↦ by ring
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hexpand, hsum1, mul_one, one_mul, l2Var_def, l2Inner_def, l2Inner_def]
  simp only [mul_one]
  have hsq : ∑ x : S, ν x * (g x * g x) = ∑ x : S, ν x * g x ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq]; ring

private noncomputable def rowPairSwapKernel {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (θ : IndexPair m) (X Y : FixedMarginSpace r c) : ℝ :=
  (1 / 2 : ℝ) * ((if X = Y then 1 else 0) +
    (n.choose 2 : ℝ)⁻¹ * ∑ φ : IndexPair n, if swapMove θ φ X = Y then (1 : ℝ) else 0)

private theorem rowPairProj_apply_fibre {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) (X₀ : FixedMarginSpace r c)
    (X Y : RowPairFibre θ X₀) :
    rowPairProj r c θ X.1 Y.1 = (Fintype.card (RowPairFibre θ X₀) : ℝ)⁻¹ := by
  have hbm :
      blockMass (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1) (outsideRows θ.1 X₀) =
        (Fintype.card (RowPairFibre θ X₀) : ℝ) * (Fintype.card (FixedMarginSpace r c) : ℝ)⁻¹ := by
    rw [blockMass_def]
    simp only [uniformDist_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    rw [← Fintype.card_subtype]
  rw [rowPairProj_apply, X.2, Y.2]
  simp only [↓reduceIte, uniformDist_apply, hbm]
  have hN : (Fintype.card (FixedMarginSpace r c) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hN]

private theorem scale_double_sum_equiv {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (N : ℝ) (K₁ : B → B → ℝ) (K₂ : A → A → ℝ) (f : A → ℝ)
    (hK : ∀ x y, K₁ (e x) (e y) = K₂ x y) :
    (Fintype.card B : ℝ) * N * ((1 / 2 : ℝ) *
        ∑ u : B, ∑ v : B, uniformDist B u * K₁ u v * (f (e.symm u) - f (e.symm v)) ^ 2) =
      (1 / 2 : ℝ) * ∑ x : A, ∑ y : A, N * K₂ x y * (f x - f y) ^ 2 := by
  have hM : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Equiv.sum_comp e]
  have hinner :
      (∑ x : A, ∑ v : B,
          uniformDist B (e x) * K₁ (e x) v * (f (e.symm (e x)) - f (e.symm v)) ^ 2) =
        ∑ x : A, ∑ y : A, (Fintype.card B : ℝ)⁻¹ * K₂ x y * (f x - f y) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [uniformDist_apply, hK]
  rw [hinner]
  have hpull :
      (∑ x : A, ∑ y : A, N * K₂ x y * (f x - f y) ^ 2) =
        (Fintype.card B : ℝ) * N *
          ∑ x : A, ∑ y : A, (Fintype.card B : ℝ)⁻¹ * K₂ x y * (f x - f y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp [hM]
  rw [hpull]; ring

private theorem fibre_dirichlet_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)]
    (θ : IndexPair m) (X₀ : FixedMarginSpace r c) (f : FixedMarginSpace r c → ℝ) :
    (n.choose 2 : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * ∑ X : RowPairFibre θ X₀, ∑ Y : RowPairFibre θ X₀,
          uniformDist (FixedMarginSpace r c) X.1 * rowPairProj r c θ X.1 Y.1 *
            (f X.1 - f Y.1) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ X : RowPairFibre θ X₀, ∑ Y : RowPairFibre θ X₀,
        uniformDist (FixedMarginSpace r c) X.1 * rowPairSwapKernel r c θ X.1 Y.1 *
          (f X.1 - f Y.1) ^ 2 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkIndexPair θ
  let e := fibreEquivSubSlice hab X₀
  have : Nonempty (RowPairFibre (mkIndexPair hab) X₀) := ⟨⟨X₀, rfl⟩⟩
  have : Nonempty (SubSlice n (diffCols a b X₀) (topCount a b X₀)) := ⟨e ⟨X₀, rfl⟩⟩
  let g : SubSlice n (diffCols a b X₀) (topCount a b X₀) → ℝ := fun S ↦ f (e.symm S).1
  have hpoinc := condSwapMatrix_dirichletEnergy_ge
    (T := diffCols a b X₀) (k := topCount a b X₀) hn g
  rw [l2Var_eq_half_sum_sq_sub (isProbDist_uniformDist _) g,
    Matrix.dirichletEnergy_eq_half_sum_sq_sub
      (isStochasticMatrix_condSwapMatrix n (diffCols a b X₀) (topCount a b X₀) hn)
      ((isReversibleMeasure_condSwapMatrix n (diffCols a b X₀)
          (topCount a b X₀)).isStationaryMeasure
        (isStochasticMatrix_condSwapMatrix n (diffCols a b X₀) (topCount a b X₀) hn)) g] at hpoinc
  have hscale := mul_le_mul_of_nonneg_left hpoinc
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (SubSlice n (diffCols a b X₀) (topCount a b X₀))))
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (FixedMarginSpace r c)))))
  have hproj_eq : ∀ X Y : RowPairFibre (mkIndexPair hab) X₀,
      uniformDist (SubSlice n (diffCols a b X₀) (topCount a b X₀)) (e Y) =
        rowPairProj r c (mkIndexPair hab) X.1 Y.1 := by
    intro X Y
    rw [uniformDist_apply, rowPairProj_apply_fibre, Fintype.card_congr e]
  have hker_eq : ∀ X Y : RowPairFibre (mkIndexPair hab) X₀,
      condSwapMatrix n (diffCols a b X₀) (topCount a b X₀) (e X) (e Y) =
        rowPairSwapKernel r c (mkIndexPair hab) X.1 Y.1 := by
    intro X Y
    rw [rowPairSwapKernel, condSwapMatrix_apply, condNonLazySwapMatrix_apply]
    have heq1 : (e X = e Y) ↔ (X.1 = Y.1) :=
      ⟨fun h ↦ congrArg Subtype.val (e.injective h), fun h ↦ congrArg e (Subtype.ext h)⟩
    have hsum_eq :
        (∑ φ : IndexPair n, if subSliceSwapStep φ (e X) = e Y then (1 : ℝ) else 0) =
          ∑ φ : IndexPair n, if swapMove (mkIndexPair hab) φ X.1 = Y.1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun φ _ ↦ by
        have hiff : subSliceSwapStep φ (e X) = e Y ↔ swapMove (mkIndexPair hab) φ X.1 = Y.1 := by
          rw [← fibreEquivSubSlice_swapMove hab X₀ X φ]
          exact ⟨fun h ↦ congrArg Subtype.val (e.injective h),
            fun h ↦ congrArg e (Subtype.ext h)⟩
        simp only [hiff]
    simp only [heq1, hsum_eq]
  have hlhs := scale_double_sum_equiv e (Fintype.card (FixedMarginSpace r c) : ℝ)⁻¹
    (fun _ S' ↦ uniformDist (SubSlice n (diffCols a b X₀) (topCount a b X₀)) S')
    (fun X Y ↦ rowPairProj r c (mkIndexPair hab) X.1 Y.1) (fun X ↦ f X.1) hproj_eq
  have hrhs := scale_double_sum_equiv e (Fintype.card (FixedMarginSpace r c) : ℝ)⁻¹
    (condSwapMatrix n (diffCols a b X₀) (topCount a b X₀))
    (fun X Y ↦ rowPairSwapKernel r c (mkIndexPair hab) X.1 Y.1) (fun X ↦ f X.1) hker_eq
  simp only [uniformDist_apply]
  rw [← hrhs, ← hlhs]
  have hcomm :
      (n.choose 2 : ℝ)⁻¹ *
        ((Fintype.card (SubSlice n (diffCols a b X₀) (topCount a b X₀)) : ℝ) *
          (Fintype.card (FixedMarginSpace r c) : ℝ)⁻¹ *
          ((1 / 2 : ℝ) * ∑ u : SubSlice n (diffCols a b X₀) (topCount a b X₀),
            ∑ v : SubSlice n (diffCols a b X₀) (topCount a b X₀),
              uniformDist (SubSlice n (diffCols a b X₀) (topCount a b X₀)) u *
                uniformDist (SubSlice n (diffCols a b X₀) (topCount a b X₀)) v *
                (g u - g v) ^ 2)) =
      (Fintype.card (SubSlice n (diffCols a b X₀) (topCount a b X₀)) : ℝ) *
        (Fintype.card (FixedMarginSpace r c) : ℝ)⁻¹ *
        ((n.choose 2 : ℝ)⁻¹ * ((1 / 2 : ℝ) *
          ∑ u : SubSlice n (diffCols a b X₀) (topCount a b X₀),
            ∑ v : SubSlice n (diffCols a b X₀) (topCount a b X₀),
              uniformDist (SubSlice n (diffCols a b X₀) (topCount a b X₀)) u *
                uniformDist (SubSlice n (diffCols a b X₀) (topCount a b X₀)) v *
                (g u - g v) ^ 2)) := by ring
  simpa only [g, hcomm] using hscale

private theorem sum_double_eq_sum_fibres {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (K : FixedMarginSpace r c → FixedMarginSpace r c → ℝ)
    (hzero : ∀ X Y, outsideRows θ.1 X ≠ outsideRows θ.1 Y → K X Y = 0) :
    (∑ X : FixedMarginSpace r c, ∑ Y : FixedMarginSpace r c, K X Y) =
      ∑ z : ({i : Fin m // i ∉ θ.1} → Fin n → Bool),
        ∑ X : {X : FixedMarginSpace r c // outsideRows θ.1 X = z},
          ∑ Y : {Y : FixedMarginSpace r c // outsideRows θ.1 Y = z}, K X.1 Y.1 := by
  rw [← (Equiv.sigmaFiberEquiv (outsideRows θ.1)).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun X _ ↦ ?_
  change (∑ Y : FixedMarginSpace r c, K X.1 Y) =
    ∑ Y : {Y : FixedMarginSpace r c // outsideRows θ.1 Y = z}, K X.1 Y.1
  have h1 : (∑ Y : FixedMarginSpace r c, K X.1 Y) =
      ∑ Y : FixedMarginSpace r c, if outsideRows θ.1 Y = z then K X.1 Y else 0 :=
    Finset.sum_congr rfl fun Y _ ↦ by
      by_cases hY : outsideRows θ.1 Y = z
      · simp [hY]
      · simp only [hY, ↓reduceIte]
        exact hzero X.1 Y (by rw [X.2]; exact Ne.symm hY)
  rw [h1, ← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun Y ↦ outsideRows θ.1 Y = z)
    (p := fun Y ↦ outsideRows θ.1 Y = z) (by simp) (fun Y ↦ K X.1 Y)

private theorem rowPair_dirichlet_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)]
    (θ : IndexPair m) (f : FixedMarginSpace r c → ℝ) :
    (n.choose 2 : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * ∑ X : FixedMarginSpace r c, ∑ Y : FixedMarginSpace r c,
          uniformDist (FixedMarginSpace r c) X * rowPairProj r c θ X Y * (f X - f Y) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ X : FixedMarginSpace r c, ∑ Y : FixedMarginSpace r c,
        uniformDist (FixedMarginSpace r c) X * rowPairSwapKernel r c θ X Y * (f X - f Y) ^ 2 := by
  have hzeroH : ∀ X Y : FixedMarginSpace r c, outsideRows θ.1 X ≠ outsideRows θ.1 Y →
      uniformDist (FixedMarginSpace r c) X * rowPairProj r c θ X Y * (f X - f Y) ^ 2 = 0 :=
    fun X Y hne ↦ by simp [rowPairProj_apply, Ne.symm hne]
  have hzeroS : ∀ X Y : FixedMarginSpace r c, outsideRows θ.1 X ≠ outsideRows θ.1 Y →
      uniformDist (FixedMarginSpace r c) X * rowPairSwapKernel r c θ X Y * (f X - f Y) ^ 2 = 0 :=
    fun X Y hne ↦ by
      have hXY : X ≠ Y := fun h ↦ hne (congrArg (outsideRows θ.1) h)
      have hsw : ∀ φ : IndexPair n, swapMove θ φ X ≠ Y := fun φ h ↦
        hne (by rw [← h, outsideRows_swapMove])
      simp [rowPairSwapKernel, hXY, hsw]
  rw [sum_double_eq_sum_fibres θ _ hzeroH, sum_double_eq_sum_fibres θ _ hzeroS,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hne : Nonempty {X : FixedMarginSpace r c // outsideRows θ.1 X = z}
  · obtain ⟨⟨X₀, hX₀⟩⟩ := hne
    subst hX₀
    exact fibre_dirichlet_le r c hn θ X₀ f
  · have : IsEmpty {X : FixedMarginSpace r c // outsideRows θ.1 X = z} := not_nonempty_iff.mp hne
    simp

private theorem lazySwapMatrix_eq_avg_rowPairSwapKernel {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (X Y : FixedMarginSpace r c) :
    lazySwapMatrix r c X Y =
      (m.choose 2 : ℝ)⁻¹ * ∑ θ : IndexPair m, rowPairSwapKernel r c θ X Y := by
  have hmpos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [lazySwapMatrix_apply, nonLazySwapMatrix_apply]
  simp only [rowPairSwapKernel, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, card_indexPair, nsmul_eq_mul]
  rw [mul_inv]; field_simp [hmpos.ne']

private theorem half_sum_avg_kernel {S ι : Type*} [Fintype S] [Fintype ι]
    (w : ℝ) (π f : S → ℝ) (P : S → S → ℝ) (K : ι → S → S → ℝ)
    (hP : ∀ x y, P x y = w * ∑ i : ι, K i x y) :
    (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2 =
      w * ∑ i : ι, (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * K i x y * (f x - f y) ^ 2 := by
  have hswap :
      (∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2) =
        w * ∑ i : ι, ∑ x : S, ∑ y : S, π x * K i x y * (f x - f y) ^ 2 := by
    calc
      _ = ∑ x : S, ∑ y : S, ∑ i : ι, w * (π x * K i x y * (f x - f y) ^ 2) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            rw [hP x y, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ x : S, ∑ i : ι, ∑ y : S, w * (π x * K i x y * (f x - f y) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ x : S, ∑ y : S, w * (π x * K i x y * (f x - f y) ^ 2) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [hswap, ← Finset.mul_sum]; ring

/-- Dirichlet-form comparison between the lazy swap chain and the two-row heat-bath chain:
`(n.choose 2 : ℝ)⁻¹ * E_H(f, f) ≤ E_sw(f, f)`. -/
theorem dirichletEnergy_lazySwapMatrix_ge_heatBath {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)]
    (f : FixedMarginSpace r c → ℝ) :
    (n.choose 2 : ℝ)⁻¹ *
        (heatBathMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f ≤
      (lazySwapMatrix r c).dirichletEnergy (uniformDist (FixedMarginSpace r c)) f := by
  rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub
      (isStochasticMatrix_heatBathMatrix r c hm)
      ((isReversibleMeasure_heatBathMatrix r c).isStationaryMeasure
        (isStochasticMatrix_heatBathMatrix r c hm)) f,
    Matrix.dirichletEnergy_eq_half_sum_sq_sub
      (isStochasticMatrix_lazySwapMatrix r c hm hn)
      ((isReversibleMeasure_lazySwapMatrix r c).isStationaryMeasure
        (isStochasticMatrix_lazySwapMatrix r c hm hn)) f,
    half_sum_avg_kernel (m.choose 2 : ℝ)⁻¹ _ f (heatBathMatrix r c) (rowPairProj r c)
      (heatBathMatrix_apply r c),
    half_sum_avg_kernel (m.choose 2 : ℝ)⁻¹ _ f (lazySwapMatrix r c) (rowPairSwapKernel r c)
      (lazySwapMatrix_eq_avg_rowPairSwapKernel r c hm),
    ← mul_assoc, mul_comm ((n.choose 2 : ℝ)⁻¹) ((m.choose 2 : ℝ)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun θ _ ↦ rowPair_dirichlet_le r c hn θ f

/-- **Comparison with two-row heat bath**: the spectral gap of the lazy swap chain satisfies
`((n.choose 2 : ℝ)⁻¹) * (heatBathMatrix r c).spectralGap ≤ (lazySwapMatrix r c).spectralGap`. -/
theorem spectralGap_lazySwapMatrix_ge_heatBath {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)] :
    (n.choose 2 : ℝ)⁻¹ * (heatBathMatrix r c).spectralGap ≤
      (lazySwapMatrix r c).spectralGap := by
  rcases subsingleton_or_nontrivial (FixedMarginSpace r c) with _ | _
  · rw [Matrix.spectralGap_of_subsingleton (isStochasticMatrix_heatBathMatrix r c hm),
      Matrix.spectralGap_of_subsingleton (isStochasticMatrix_lazySwapMatrix r c hm hn),
      mul_one]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.choose_pos hn)
  · exact Matrix.mul_spectralGap_le_of_dirichletEnergy_le
      (by positivity)
      (isStochasticMatrix_lazySwapMatrix r c hm hn)
      (isReversibleMeasure_lazySwapMatrix r c)
      (isStochasticMatrix_heatBathMatrix r c hm)
      (isReversibleMeasure_heatBathMatrix r c)
      (isProbDist_uniformDist (FixedMarginSpace r c))
      (uniformDist_pos (FixedMarginSpace r c))
      (dirichletEnergy_lazySwapMatrix_ge_heatBath r c hm hn)

end Papers.arxiv_2606_22636
