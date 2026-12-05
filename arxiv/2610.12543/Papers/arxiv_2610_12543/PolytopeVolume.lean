module

/-
Source paper attribution (adapted work):
  Title: "On m-fullness in number fields"
  Authors: Michiel Horikx, Marta Pieropan
  Source: arXiv:2610.12543v1, https://arxiv.org/abs/2610.12543v1
  Copyright © 2026 Michiel Horikx, Marta Pieropan.
  License: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
    no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.RingTheory.Frobenius.HilbertKunz.LatticeCount
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount

/-!
# Subset-Sum Polytopes: Volume Polynomial, Orthogonal Projections, and Lattice-Point Counting

For `n : ℕ` and real parameters `b, c : ℝ`, `subsetSumPolytope n b c` is the region of `Fin n → ℝ`
where every nonempty subset sum `∑ i ∈ S, a i` lies in `[c - b, b]`. When `0 ≤ c ≤ b`, decomposing
`Fin n → ℝ` into the `2 ^ n` closed orthants `quadrantSet n T` identifies each slice up to sign and
coordinate permutation with `orthantSimplex T.card b ×ˢ orthantSimplex (n - T.card) (b - c)`,
expressing the Lebesgue volume as the evaluation of an explicit homogeneous degree-`n` polynomial
`subsetSumPoly n ∈ ℚ[u, v]`. We establish under standard Lean axioms its polynomial properties,
exact coordinate-subspace orthogonal projections on `EuclideanSpace ℝ (Fin n)`, and coset-uniform
lattice-point asymptotics for arbitrary full `ℤ`-lattices in `Fin d → ℝ` and `ι → ℝ`.

## Main declarations

- `MeasureTheory.subsetSumPolytope`, `MeasureTheory.indexedSubsetSumPolytope`: subset-sum polytopes.
- `MeasureTheory.subsetSumPoly`, `MeasureTheory.subsetSumPolyEval`: homogeneous degree-`n` volume
  polynomial over `ℚ` and its real evaluation, with `isHomogeneous_subsetSumPoly`,
  `totalDegree_subsetSumPoly`, `subsetSumPolyEval_one_one`, `subsetSumPolyEval_le_mul_pow`,
  `exists_subsetSumPolyEval_le_pow`, and `exists_abs_subsetSumPolyEval_sub_le`.
- `MeasureTheory.quadrantSet`, `MeasureTheory.volume_subsetSumPolytope_inter_quadrantSet`,
  `MeasureTheory.volume_subsetSumPolytope`, `MeasureTheory.volume_real_subsetSumPolytope`,
  `MeasureTheory.exists_homogeneous_mvPolynomial_volume_subsetSumPolytope`.
- `MeasureTheory.image_comp_embedding_subsetSumPolytope`, `MeasureTheory.coordSubspace`,
  `MeasureTheory.finrank_coordSubspace`, `MeasureTheory.coordSubspaceEquiv`,
  `MeasureTheory.coordSubspaceEquivFinrank`, `MeasureTheory.image_starProjection_subsetSumPolytope`.
- `MeasureTheory.exists_abs_ncard_subsetSumPolytope_inter_vadd_sub_le`,
  `MeasureTheory.exists_abs_ncard_indexedSubsetSumPolytope_inter_vadd_sub_le`.

## Source correspondence

Formalizes Section 4 of Michiel Horikx and Marta Pieropan, *On `m`-fullness in number fields*,
`arXiv:2610.12543v1`:
- `\label{lemma:volume polytope}`: `subsetSumPolytope`, `subsetSumPoly`, `subsetSumPolyEval`,
  `isHomogeneous_subsetSumPoly`, `totalDegree_subsetSumPoly`, `volume_subsetSumPolytope`,
  `volume_real_subsetSumPolytope`, `exists_homogeneous_mvPolynomial_volume_subsetSumPolytope`,
  `eval_one_one_subsetSumPoly`, `subsetSumPolyEval_one_one`, `subsetSumPolyEval_le_mul_pow`,
  `exists_subsetSumPolyEval_le_pow`, `image_comp_embedding_subsetSumPolytope`, `coordSubspace`,
  `finrank_coordSubspace`, `coordSubspaceEquiv`, `image_starProjection_subsetSumPolytope`.
- `\label{prop:integers of given norm}` (lattice-point count on `P_{r-1, \log x, \log N(I)}`) and
  Section 5 (Taylor remainder of `Q` at `(1, 1)`):
  `exists_abs_ncard_subsetSumPolytope_inter_vadd_sub_le`,
  `exists_abs_ncard_indexedSubsetSumPolytope_inter_vadd_sub_le`,
  `exists_abs_subsetSumPolyEval_sub_le`.
-/

@[expose] public section

open Bornology Finset Function MeasureTheory Module Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2610_12543

/-! ### 1. Subset-Sum Polytopes and Basic Geometry -/

section Polytope

/-- The subset-sum polytope `P_{n,b,c}` in `Fin n → ℝ`, where every nonempty subset sum lies in
`[c - b, b]`. -/
def subsetSumPolytope (n : ℕ) (b c : ℝ) : Set (Fin n → ℝ) :=
  {a | ∀ S : Finset (Fin n), S.Nonempty → c - b ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ b}
theorem subsetSumPolytope_def (n : ℕ) (b c : ℝ) :
    subsetSumPolytope n b c =
      {a | ∀ S : Finset (Fin n), S.Nonempty → c - b ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ b} := rfl
@[simp, grind =] theorem mem_subsetSumPolytope_iff {n : ℕ} {b c : ℝ} {a : Fin n → ℝ} :
    a ∈ subsetSumPolytope n b c ↔
      ∀ S : Finset (Fin n), S.Nonempty → c - b ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ b := Iff.rfl

/-- Characterization of `subsetSumPolytope` via nonempty subsets `S : Set (Fin n)`. -/
theorem mem_subsetSumPolytope_iff_set {n : ℕ} {b c : ℝ} {a : Fin n → ℝ} :
    a ∈ subsetSumPolytope n b c ↔
      ∀ S : Set (Fin n), S.Nonempty → c - b ≤ ∑' i : S, a i ∧ ∑' i : S, a i ≤ b := by
  classical
  rw [mem_subsetSumPolytope_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · have hsum : (∑' i : S, a i) = ∑ i ∈ S.toFinset, a i := by
      rw [tsum_fintype, ← Finset.sum_coe_sort S.toFinset]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm) _ _
        fun _ ↦ rfl
    rw [hsum]; exact h S.toFinset (Set.toFinset_nonempty.mpr hS)
  · have hsum : (∑' i : (S : Set (Fin n)), a i) = ∑ i ∈ S, a i :=
      (tsum_fintype _).trans (Finset.sum_coe_sort S a)
    simpa only [hsum] using h (S : Set (Fin n)) (Finset.coe_nonempty.mpr hS)

/-- In dimension `0`, `subsetSumPolytope 0 b c` is the entire space `Fin 0 → ℝ`. -/
@[simp]
theorem subsetSumPolytope_zero_dim (b c : ℝ) : subsetSumPolytope 0 b c = Set.univ := by
  ext a; simp only [mem_subsetSumPolytope_iff, Set.mem_univ, iff_true]
  exact fun _ ⟨i, _⟩ ↦ Fin.elim0 i

/-- The origin belongs to `subsetSumPolytope n b c` whenever `0 ≤ c` and `c ≤ b`. -/
theorem zero_mem_subsetSumPolytope {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    (0 : Fin n → ℝ) ∈ subsetSumPolytope n b c := fun _ _ ↦ by
  simp only [Pi.zero_apply, sum_const_zero]; exact ⟨sub_nonpos.mpr hcb, hc.trans hcb⟩

/-- In positive dimension, `subsetSumPolytope n b c` is empty whenever `2 * b < c`. -/
theorem subsetSumPolytope_eq_empty_of_lt {n : ℕ} (hn : 1 ≤ n) {b c : ℝ} (h : 2 * b < c) :
    subsetSumPolytope n b c = ∅ := by
  ext a; simp only [mem_subsetSumPolytope_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨{⟨0, hn⟩}, singleton_nonempty _, fun h' ↦ by simp only [sum_singleton] at h'; linarith⟩

/-- Every coordinate of a point in `subsetSumPolytope n b c` lies in `[c - b, b]`. -/
theorem mem_Icc_of_mem_subsetSumPolytope {n : ℕ} {b c : ℝ} {a : Fin n → ℝ}
    (ha : a ∈ subsetSumPolytope n b c) (i : Fin n) : a i ∈ Set.Icc (c - b) b :=
  Set.mem_Icc.mpr (by simpa only [sum_singleton] using ha {i} (singleton_nonempty i))

/-- `subsetSumPolytope n b c` is contained in the coordinate box `[c - b, b] ^ n`. -/
theorem subsetSumPolytope_subset_Icc (n : ℕ) (b c : ℝ) :
    subsetSumPolytope n b c ⊆ Set.Icc (fun _ ↦ c - b) (fun _ ↦ b) := fun _ ha ↦
  ⟨fun i ↦ (mem_Icc_of_mem_subsetSumPolytope ha i).1,
    fun i ↦ (mem_Icc_of_mem_subsetSumPolytope ha i).2⟩

/-- When `0 ≤ c`, every coordinate of `a ∈ subsetSumPolytope n b c` satisfies `|a i| ≤ b`. -/
theorem abs_apply_le_of_mem_subsetSumPolytope {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) {a : Fin n → ℝ}
    (ha : a ∈ subsetSumPolytope n b c) (i : Fin n) : |a i| ≤ b := by
  obtain ⟨h1, h2⟩ := mem_Icc_of_mem_subsetSumPolytope ha i
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- Positive scalar dilation scales the parameters `(b, c)` of `subsetSumPolytope n b c`. -/
theorem smul_subsetSumPolytope {n : ℕ} {t : ℝ} (ht : 0 < t) (b c : ℝ) :
    t • subsetSumPolytope n b c = subsetSumPolytope n (t * b) (t * c) := by
  ext a
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_subsetSumPolytope_iff, Pi.smul_apply,
    smul_eq_mul, ← mul_sum]
  exact forall₂_congr fun _ _ ↦ by rw [le_inv_mul_iff₀ ht, inv_mul_le_iff₀ ht, mul_sub]

/-- Every `subsetSumPolytope n b c` is closed in `Fin n → ℝ`. -/
theorem isClosed_subsetSumPolytope (n : ℕ) (b c : ℝ) : IsClosed (subsetSumPolytope n b c) := by
  have heq : subsetSumPolytope n b c =
      ⋂ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        ({a : Fin n → ℝ | c - b ≤ ∑ i ∈ S, a i} ∩ {a : Fin n → ℝ | ∑ i ∈ S, a i ≤ b}) := by
    ext a; simp [mem_subsetSumPolytope_iff]
  rw [heq]
  exact isClosed_biInter fun S _ ↦
    (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)

/-- Every `subsetSumPolytope n b c` is compact in `Fin n → ℝ`. -/
theorem isCompact_subsetSumPolytope (n : ℕ) (b c : ℝ) : IsCompact (subsetSumPolytope n b c) :=
  isCompact_Icc.of_isClosed_subset (isClosed_subsetSumPolytope n b c)
    (subsetSumPolytope_subset_Icc n b c)
/-- Every `subsetSumPolytope n b c` is bounded in `Fin n → ℝ`. -/
theorem isBounded_subsetSumPolytope (n : ℕ) (b c : ℝ) : IsBounded (subsetSumPolytope n b c) :=
  (isCompact_subsetSumPolytope n b c).isBounded
/-- Every `subsetSumPolytope n b c` is Borel measurable. -/
theorem measurableSet_subsetSumPolytope (n : ℕ) (b c : ℝ) :
    MeasurableSet (subsetSumPolytope n b c) := (isClosed_subsetSumPolytope n b c).measurableSet

/-- Every `subsetSumPolytope n b c` is convex over `ℝ`. -/
theorem convex_subsetSumPolytope (n : ℕ) (b c : ℝ) : Convex ℝ (subsetSumPolytope n b c) := by
  intro x hx y hy u v hu hv huv S hS
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  obtain ⟨hx1, hx2⟩ := hx S hS; obtain ⟨hy1, hy2⟩ := hy S hS
  refine ⟨?_, ?_⟩
  · calc c - b = u * (c - b) + v * (c - b) := by rw [← add_mul, huv, one_mul]
      _ ≤ u * ∑ i ∈ S, x i + v * ∑ i ∈ S, y i :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 hu) (mul_le_mul_of_nonneg_left hy1 hv)
  · calc u * ∑ i ∈ S, x i + v * ∑ i ∈ S, y i
        ≤ u * b + v * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 hu) (mul_le_mul_of_nonneg_left hy2 hv)
      _ = b := by rw [← add_mul, huv, one_mul]

/-- Every `subsetSumPolytope n b c` has finite Lebesgue measure. -/
theorem volume_subsetSumPolytope_lt_top (n : ℕ) (b c : ℝ) :
    volume (subsetSumPolytope n b c) < ⊤ := (isBounded_subsetSumPolytope n b c).measure_lt_top
/-- The Lebesgue measure of `subsetSumPolytope n b c` is never `⊤`. -/
theorem volume_subsetSumPolytope_ne_top (n : ℕ) (b c : ℝ) :
    volume (subsetSumPolytope n b c) ≠ ⊤ := (volume_subsetSumPolytope_lt_top n b c).ne

/-- The subset-sum polytope on an arbitrary index type `ι`, where every nonempty finite subset sum
lies in `[c - b, b]`. -/
def indexedSubsetSumPolytope (ι : Type*) (b c : ℝ) : Set (ι → ℝ) :=
  {a | ∀ S : Finset ι, S.Nonempty → c - b ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ b}
theorem indexedSubsetSumPolytope_def (ι : Type*) (b c : ℝ) :
    indexedSubsetSumPolytope ι b c =
      {a | ∀ S : Finset ι, S.Nonempty → c - b ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ b} := rfl
@[simp, grind =] theorem mem_indexedSubsetSumPolytope_iff {ι : Type*} {b c : ℝ} {a : ι → ℝ} :
    a ∈ indexedSubsetSumPolytope ι b c ↔
      ∀ S : Finset ι, S.Nonempty → c - b ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ b := Iff.rfl
/-- On `Fin n`, `indexedSubsetSumPolytope (Fin n) b c` coincides with `subsetSumPolytope n b c`. -/
@[simp] theorem indexedSubsetSumPolytope_fin_eq (n : ℕ) (b c : ℝ) :
    indexedSubsetSumPolytope (Fin n) b c = subsetSumPolytope n b c := rfl

/-- Reindexing coordinates along a bijection `e : ι₁ ≃ ι₂` transports `indexedSubsetSumPolytope`. -/
theorem preimage_piCongrLeft_indexedSubsetSumPolytope {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (b c : ℝ) :
    Equiv.piCongrLeft (fun _ : ι₂ ↦ ℝ) e ⁻¹' indexedSubsetSumPolytope ι₂ b c =
      indexedSubsetSumPolytope ι₁ b c := by
  ext a; simp only [Set.mem_preimage, mem_indexedSubsetSumPolytope_iff]
  refine ⟨fun h S hS ↦ ?_, fun h T hT ↦ ?_⟩
  · have hsum : (∑ j ∈ S.map e.toEmbedding, Equiv.piCongrLeft (fun _ ↦ ℝ) e a j) =
        ∑ i ∈ S, a i := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.piCongrLeft_apply]
    simpa only [hsum] using h (S.map e.toEmbedding) (Finset.map_nonempty.mpr hS)
  · have hsum : (∑ j ∈ T, Equiv.piCongrLeft (fun _ ↦ ℝ) e a j) =
        ∑ i ∈ T.map e.symm.toEmbedding, a i := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Equiv.piCongrLeft_apply_eq_cast]
    simpa only [hsum] using h (T.map e.symm.toEmbedding) (Finset.map_nonempty.mpr hT)
end Polytope

/-! ### 2. Homogeneous Volume Polynomial `subsetSumPoly` -/
section Polynomial
/-- The homogeneous degree-`n` bivariate rational polynomial
`Q_n(u, v) = ∑_{k=0}^n (n.choose k / (k! (n - k)!)) u^k (u - v)^{n - k} ∈ ℚ[u, v]`. -/
noncomputable def subsetSumPoly (n : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C ((n.choose k : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ))) *
      MvPolynomial.X 0 ^ k * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (n - k)
theorem subsetSumPoly_def (n : ℕ) :
    subsetSumPoly n =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C ((n.choose k : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ))) *
          MvPolynomial.X 0 ^ k * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (n - k) := rfl

/-- Real evaluation `Q_n(u, v)` of `subsetSumPoly n` at `(u, v) ∈ ℝ²`. -/
noncomputable def subsetSumPolyEval (n : ℕ) (u v : ℝ) : ℝ :=
  MvPolynomial.eval ![u, v] (MvPolynomial.map (algebraMap ℚ ℝ) (subsetSumPoly n))
theorem subsetSumPolyEval_def (n : ℕ) (u v : ℝ) :
    subsetSumPolyEval n u v =
      MvPolynomial.eval ![u, v] (MvPolynomial.map (algebraMap ℚ ℝ) (subsetSumPoly n)) := rfl
@[simp] theorem subsetSumPolyEval_eq_sum (n : ℕ) (u v : ℝ) :
    subsetSumPolyEval n u v =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          (u ^ k * (u - v) ^ (n - k) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) := by
  have h0 : (![u, v] : Fin 2 → ℝ) 0 = u := rfl
  have h1 : (![u, v] : Fin 2 → ℝ) 1 = v := rfl
  rw [subsetSumPolyEval_def, subsetSumPoly_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, h0, h1, eq_ratCast, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_mul]
  ring

/-- `subsetSumPoly n` is homogeneous of degree `n`. -/
theorem isHomogeneous_subsetSumPoly (n : ℕ) : (subsetSumPoly n).IsHomogeneous n := by
  rw [subsetSumPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ n fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) k).C_mul
    ((n.choose k : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)))
  have h2 : ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ) ^ (n - k)).IsHomogeneous (n - k) := by
    simpa only [one_mul] using ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))).pow (n - k)
  simpa only [Nat.add_sub_of_le hkn] using h1.mul h2

/-- Over `ℚ`, `subsetSumPoly n` evaluates at `(1, 1)` to `(n!)⁻¹`. -/
theorem eval_one_one_subsetSumPoly (n : ℕ) :
    MvPolynomial.eval ![1, 1] (subsetSumPoly n) = (n.factorial : ℚ)⁻¹ := by
  have h0 : (![1, 1] : Fin 2 → ℚ) 0 = 1 := rfl
  have h1 : (![1, 1] : Fin 2 → ℚ) 1 = 1 := rfl
  rw [subsetSumPoly_def, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp only [zero_add, Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.factorial_zero, mul_one,
      one_div, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, h0, one_pow, pow_zero]
  · intro k hk
    have hnk : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
    simp only [map_mul, MvPolynomial.eval_C, map_pow, map_sub, MvPolynomial.eval_X, h0, h1,
      sub_self, zero_pow hnk, mul_zero]

/-- Over `ℝ`, `subsetSumPolyEval n 1 1 = (n!)⁻¹`. -/
theorem subsetSumPolyEval_one_one (n : ℕ) : subsetSumPolyEval n 1 1 = (n.factorial : ℝ)⁻¹ := by
  rw [subsetSumPolyEval_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro k hk
    simp [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk))]

/-- `subsetSumPoly n` is nonzero for every `n : ℕ`. -/
theorem subsetSumPoly_ne_zero (n : ℕ) : subsetSumPoly n ≠ 0 := fun h ↦ by
  have hval := eval_one_one_subsetSumPoly n
  rw [h, map_zero] at hval
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hval.symm

/-- `subsetSumPoly n` has total degree `n`. -/
theorem totalDegree_subsetSumPoly (n : ℕ) : (subsetSumPoly n).totalDegree = n :=
  (isHomogeneous_subsetSumPoly n).totalDegree (subsetSumPoly_ne_zero n)

/-- Scaling `(u, v)` by `t` multiplies `subsetSumPolyEval n` by `t ^ n`. -/
theorem subsetSumPolyEval_smul (n : ℕ) (t u v : ℝ) :
    subsetSumPolyEval n (t * u) (t * v) = t ^ n * subsetSumPolyEval n u v := by
  rw [subsetSumPolyEval_eq_sum, subsetSumPolyEval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← mul_sub, mul_pow, mul_pow, show t ^ k * u ^ k * (t ^ (n - k) * (u - v) ^ (n - k)) =
      (t ^ k * t ^ (n - k)) * (u ^ k * (u - v) ^ (n - k)) by ring,
    ← pow_add, Nat.add_sub_of_le hkn]
  ring

/-- For `0 ≤ c ≤ b`, `subsetSumPolyEval n b c` is nonnegative. -/
theorem subsetSumPolyEval_nonneg {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    0 ≤ subsetSumPolyEval n b c := by
  have hb : 0 ≤ b := hc.trans hcb; have hbc : 0 ≤ b - c := sub_nonneg.mpr hcb
  rw [subsetSumPolyEval_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `subsetSumPolyEval n 1 0` is strictly positive for every `n : ℕ`. -/
theorem subsetSumPolyEval_one_zero_pos (n : ℕ) : 0 < subsetSumPolyEval n 1 0 := by
  rw [subsetSumPolyEval_eq_sum]
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp [hpos]

/-- Uniform `O(b ^ n)` upper bound on `subsetSumPolyEval n b c` independent of `c` (`0 ≤ c ≤ b`). -/
theorem subsetSumPolyEval_le_mul_pow {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    subsetSumPolyEval n b c ≤ subsetSumPolyEval n 1 0 * b ^ n := by
  have hb : 0 ≤ b := hc.trans hcb; have hbc : 0 ≤ b - c := sub_nonneg.mpr hcb
  have hle : subsetSumPolyEval n b c ≤ subsetSumPolyEval n b 0 := by
    rw [subsetSumPolyEval_eq_sum, subsetSumPolyEval_eq_sum]
    refine Finset.sum_le_sum fun _ _ ↦ ?_
    rw [sub_zero]; gcongr; exact sub_le_self b hc
  calc subsetSumPolyEval n b c
      ≤ subsetSumPolyEval n (b * 1) (b * 0) := by simpa using hle
    _ = subsetSumPolyEval n 1 0 * b ^ n := by rw [subsetSumPolyEval_smul, mul_comm]

/-- Existential `O(b ^ n)` bound on `subsetSumPolyEval n b c` uniform across `0 ≤ c ≤ b`. -/
theorem exists_subsetSumPolyEval_le_pow (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ {b c : ℝ}, 0 ≤ c → c ≤ b → |subsetSumPolyEval n b c| ≤ C * b ^ n :=
  ⟨subsetSumPolyEval n 1 0, subsetSumPolyEval_one_zero_pos n, fun hc hcb ↦ by
    rw [abs_of_nonneg (subsetSumPolyEval_nonneg hc hcb)]; exact subsetSumPolyEval_le_mul_pow hc hcb⟩

/-- First-order Taylor remainder estimate for `subsetSumPolyEval n b c` around `c = b` (`1 ≤ n`). -/
theorem exists_abs_subsetSumPolyEval_sub_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > (0 : ℝ), ∀ {b c : ℝ}, 0 ≤ c → c ≤ b →
      |subsetSumPolyEval n b c - (n.factorial : ℝ)⁻¹ * b ^ n| ≤ C * b ^ (n - 1) * (b - c) := by
  let C : ℝ := ∑ k ∈ Finset.range n,
    (n.choose k : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))
  have hCpos : 0 < C := by
    refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hn, ?_⟩
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    simp [hfac]
  refine ⟨C, hCpos, fun {b c} hc hcb ↦ ?_⟩
  have hb : 0 ≤ b := hc.trans hcb; have hbc : 0 ≤ b - c := sub_nonneg.mpr hcb
  have hdiff : subsetSumPolyEval n b c - (n.factorial : ℝ)⁻¹ * b ^ n =
      ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) *
          (b ^ k * (b - c) ^ (n - k) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) := by
    rw [subsetSumPolyEval_eq_sum, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      Nat.factorial_zero, one_mul]; ring
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    show C * b ^ (n - 1) * (b - c) = ∑ k ∈ Finset.range n,
      ((n.choose k : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (b ^ (n - 1) * (b - c)) by rw [← Finset.sum_mul, mul_assoc]]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkle : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
  have hpow : b ^ k * (b - c) ^ (n - k) ≤ b ^ (n - 1) * (b - c) := by
    rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
    calc b ^ k * ((b - c) ^ (n - 1 - k) * (b - c))
        ≤ b ^ k * (b ^ (n - 1 - k) * (b - c)) := by gcongr; exact sub_le_self b hc
      _ = (b ^ k * b ^ (n - 1 - k)) * (b - c) := by ring
      _ = b ^ (n - 1) * (b - c) := by rw [← pow_add, Nat.add_sub_of_le hkle]
  rw [show (n.choose k : ℝ) *
        (b ^ k * (b - c) ^ (n - k) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) =
      ((n.choose k : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (b ^ k * (b - c) ^ (n - k)) by ring]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)
end Polynomial

/-! ### 3. Quadrant Decomposition and Exact Lebesgue Measure -/
section Volume
/-- The closed orthant `R_T = {a : Fin n → ℝ | (∀ i ∈ T, 0 ≤ a i) ∧ ∀ j ∉ T, a j ≤ 0}`. -/
def quadrantSet (n : ℕ) (T : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {a | (∀ i ∈ T, 0 ≤ a i) ∧ ∀ j, j ∉ T → a j ≤ 0}
theorem quadrantSet_def (n : ℕ) (T : Finset (Fin n)) :
    quadrantSet n T = {a | (∀ i ∈ T, 0 ≤ a i) ∧ ∀ j, j ∉ T → a j ≤ 0} := rfl
@[simp, grind =] theorem mem_quadrantSet_iff {n : ℕ} {T : Finset (Fin n)} {a : Fin n → ℝ} :
    a ∈ quadrantSet n T ↔ (∀ i ∈ T, 0 ≤ a i) ∧ ∀ j, j ∉ T → a j ≤ 0 := Iff.rfl

/-- Every closed orthant `quadrantSet n T` is closed. -/
theorem isClosed_quadrantSet (n : ℕ) (T : Finset (Fin n)) : IsClosed (quadrantSet n T) := by
  have heq : quadrantSet n T =
      (⋂ i ∈ T, {a : Fin n → ℝ | 0 ≤ a i}) ∩ ⋂ j ∈ Tᶜ, {a : Fin n → ℝ | a j ≤ 0} := by
    ext a; simp [mem_quadrantSet_iff]
  rw [heq]
  exact (isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_biInter fun j _ ↦ isClosed_le (continuous_apply j) continuous_const)
/-- Every closed orthant `quadrantSet n T` is Borel measurable. -/
theorem measurableSet_quadrantSet (n : ℕ) (T : Finset (Fin n)) :
    MeasurableSet (quadrantSet n T) := (isClosed_quadrantSet n T).measurableSet

/-- The `2 ^ n` closed orthants `quadrantSet n T` cover `Fin n → ℝ`. -/
theorem iUnion_quadrantSet (n : ℕ) : (⋃ T : Finset (Fin n), quadrantSet n T) = Set.univ := by
  classical
  ext a; simp only [Set.mem_iUnion, mem_quadrantSet_iff, Set.mem_univ, iff_true]
  refine ⟨Finset.univ.filter fun i ↦ 0 ≤ a i, fun _ hi ↦ (Finset.mem_filter.mp hi).2, fun _ hj ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj; exact hj.le

/-- Distinct orthants `quadrantSet n T₁` and `quadrantSet n T₂` have measure-zero intersection. -/
theorem aedisjoint_quadrantSet {n : ℕ} {T₁ T₂ : Finset (Fin n)} (hne : T₁ ≠ T₂) :
    AEDisjoint volume (quadrantSet n T₁) (quadrantSet n T₂) := by
  have hex : ∃ i : Fin n, ¬ (i ∈ T₁ ↔ i ∈ T₂) := by contrapose! hne; ext i; exact hne i
  obtain ⟨i, hi⟩ := hex
  let s : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i)
  have hs : s ≠ ⊤ := fun htop ↦ by
    have h1 : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ s := htop ▸ Submodule.mem_top
    simp [s] at h1
  refine measure_mono_null (fun a ⟨ha1, ha2⟩ ↦ ?_) (Measure.addHaar_submodule volume s hs)
  change a i = 0
  by_cases hi1 : i ∈ T₁
  · exact le_antisymm (ha2.2 i fun h2 ↦ hi ⟨fun _ ↦ h2, fun _ ↦ hi1⟩) (ha1.1 i hi1)
  · have hi2 : i ∈ T₂ := by
      by_contra h2; exact hi ⟨fun h1 ↦ absurd h1 hi1, fun h2' ↦ absurd h2' h2⟩
    exact le_antisymm (ha1.2 i hi1) (ha2.1 i hi2)

/-- Inside `quadrantSet n T` (`0 ≤ c ≤ b`), `subsetSumPolytope n b c` is cut out by the two
extremal subset sums `c - b ≤ ∑ j ∈ Tᶜ, a j` and `∑ i ∈ T, a i ≤ b`. -/
theorem mem_subsetSumPolytope_inter_quadrantSet_iff {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    {T : Finset (Fin n)} {a : Fin n → ℝ} :
    a ∈ subsetSumPolytope n b c ∩ quadrantSet n T ↔
      a ∈ quadrantSet n T ∧ c - b ≤ ∑ j ∈ Tᶜ, a j ∧ ∑ i ∈ T, a i ≤ b := by
  have hb : 0 ≤ b := hc.trans hcb
  refine ⟨fun ⟨haP, haQ⟩ ↦ ⟨haQ, ?_, ?_⟩, fun ⟨haQ, hlow, hup⟩ ↦ ⟨fun S _ ↦ ?_, haQ⟩⟩
  · by_cases hTc : Tᶜ.Nonempty
    · exact (haP Tᶜ hTc).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTc, sum_empty]; exact sub_nonpos.mpr hcb
  · by_cases hT : T.Nonempty
    · exact (haP T hT).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, sum_empty]; exact hb
  · rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ T) a]
    have hpos : 0 ≤ ∑ i ∈ S.filter (· ∈ T), a i :=
      Finset.sum_nonneg fun i hi ↦ haQ.1 i (Finset.mem_filter.mp hi).2
    have hpos_le : ∑ i ∈ S.filter (· ∈ T), a i ≤ ∑ i ∈ T, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        fun i hi _ ↦ haQ.1 i hi
    have hneg : ∑ j ∈ S.filter (· ∉ T), a j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ haQ.2 j (Finset.mem_filter.mp hj).2
    have hneg_ge : ∑ j ∈ Tᶜ, a j ≤ ∑ j ∈ S.filter (· ∉ T), a j := by
      have hsub : S.filter (· ∉ T) ⊆ Tᶜ :=
        fun _ hj ↦ Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun j ↦ -a j) (fun j hj _ ↦ neg_nonneg.mpr (haQ.2 j (Finset.mem_compl.mp hj)))
      rwa [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_le_neg_iff] at hle
    exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ c ≤ b`, the Lebesgue volume of `subsetSumPolytope n b c ∩ quadrantSet n T` equals the
product of the volumes of `orthantSimplex T.card b` and `orthantSimplex (n - T.card) (b - c)`. -/
theorem volume_subsetSumPolytope_inter_quadrantSet {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    (T : Finset (Fin n)) :
    volume (subsetSumPolytope n b c ∩ quadrantSet n T) =
      volume (orthantSimplex T.card b) * volume (orthantSimplex (n - T.card) (b - c)) := by
  let ec : {j : Fin n // j ∉ T} ≃ Fin (n - T.card) :=
    (Equiv.subtypeEquivRight fun j ↦ (Finset.mem_compl (s := T) (a := j)).symm).trans
      (Tᶜ.equivFin.trans (finCongr (by simp [Finset.card_compl])))
  let f₁ : (Fin n → ℝ) → (T → ℝ) × ({j : Fin n // j ∉ T} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (· ∈ T)
  let fPos : (T → ℝ) → (Fin T.card → ℝ) :=
    Equiv.piCongrLeft (fun _ : Fin T.card ↦ ℝ) T.equivFin
  let fNeg : ({j : Fin n // j ∉ T} → ℝ) → (Fin (n - T.card) → ℝ) :=
    Neg.neg ∘ Equiv.piCongrLeft (fun _ : Fin (n - T.card) ↦ ℝ) ec
  let e : (Fin n → ℝ) → (Fin T.card → ℝ) × (Fin (n - T.card) → ℝ) := Prod.map fPos fNeg ∘ f₁
  have hmp1 : MeasurePreserving f₁ volume (volume.prod volume) := by
    have hv := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (· ∈ T)
    let g (ft : Fintype ↥T) : Measure (↥T → ℝ) :=
      @volume (↥T → ℝ) (@MeasureSpace.pi ↥T ft (fun _ ↦ ℝ) fun _ ↦ Real.measureSpace)
    have hvol_eq :=
      congrArg g (Subsingleton.elim (Subtype.fintype (· ∈ T)) (Finset.Subtype.fintype T))
    dsimp only [g] at hvol_eq
    rw [@Measure.volume_eq_prod _ _ (@MeasureSpace.pi ↥T (Subtype.fintype (· ∈ T)) (fun _ ↦ ℝ) _) _,
      hvol_eq] at hv; exact hv
  have hmpPos : MeasurePreserving fPos volume volume := by
    dsimp only [fPos]; rw [← MeasurableEquiv.coe_piCongrLeft]
    exact volume_measurePreserving_piCongrLeft (fun _ : Fin T.card ↦ ℝ) T.equivFin
  have hmpNeg : MeasurePreserving fNeg volume volume := by
    refine (Measure.measurePreserving_neg (volume : Measure (Fin (n - T.card) → ℝ))).comp ?_
    rw [← MeasurableEquiv.coe_piCongrLeft]
    exact volume_measurePreserving_piCongrLeft (fun _ : Fin (n - T.card) ↦ ℝ) ec
  have hmp : MeasurePreserving e volume (volume.prod volume) := (hmpPos.prod hmpNeg).comp hmp1
  have hpre : subsetSumPolytope n b c ∩ quadrantSet n T =
      e ⁻¹' (orthantSimplex T.card b ×ˢ orthantSimplex (n - T.card) (b - c)) := by
    ext a
    rw [mem_subsetSumPolytope_inter_quadrantSet_iff hc hcb, Set.mem_preimage, Set.mem_prod,
      mem_orthantSimplex_iff, mem_orthantSimplex_iff, mem_quadrantSet_iff]
    have hu_val : ∀ k : Fin T.card, (e a).1 k = a (T.equivFin.symm k) := fun k ↦ by
      simp only [e, f₁, Function.comp_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply,
        Prod.map_fst]
      simpa [fPos] using
        Equiv.piCongrLeft_apply (fun _ : Fin T.card ↦ ℝ) T.equivFin (fun x : T ↦ a x) k
    have hw_val : ∀ l : Fin (n - T.card), (e a).2 l = -a (ec.symm l) := fun l ↦ by
      simp only [e, f₁, fNeg, Function.comp_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply,
        Prod.map_snd, Pi.neg_apply]
      exact congrArg Neg.neg (by
        simpa using Equiv.piCongrLeft_apply (fun _ : Fin (n - T.card) ↦ ℝ) ec
          (fun x : {j : Fin n // j ∉ T} ↦ a x) l)
    have hu_nonneg : (∀ k, 0 ≤ (e a).1 k) ↔ ∀ i ∈ T, 0 ≤ a i := by
      simp_rw [hu_val]
      exact ⟨fun h i hi ↦ by simpa using h (T.equivFin ⟨i, hi⟩),
        fun h k ↦ h (T.equivFin.symm k).1 (T.equivFin.symm k).2⟩
    have hw_nonneg : (∀ l, 0 ≤ (e a).2 l) ↔ ∀ j, j ∉ T → a j ≤ 0 := by
      simp_rw [hw_val, neg_nonneg]
      exact ⟨fun h j hj ↦ by simpa using h (ec ⟨j, hj⟩),
        fun h l ↦ h (ec.symm l).1 (ec.symm l).2⟩
    have hu_sum : (∑ k : Fin T.card, (e a).1 k) = ∑ i ∈ T, a i := by
      simp_rw [hu_val]; rw [← Finset.sum_coe_sort T]
      exact Equiv.sum_comp T.equivFin.symm fun i : T ↦ a i
    have hw_sum : (∑ l : Fin (n - T.card), (e a).2 l) = -∑ j ∈ Tᶜ, a j := by
      simp_rw [hw_val, Finset.sum_neg_distrib, neg_inj]; rw [← Finset.sum_coe_sort Tᶜ]
      refine (Equiv.sum_comp ec.symm fun j : {j : Fin n // j ∉ T} ↦ a j).trans ?_
      exact Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun j ↦ (Finset.mem_compl (s := T) (a := j)).symm) _ _ fun _ ↦ rfl
    rw [hu_nonneg, hw_nonneg, hu_sum, hw_sum]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h4⟩, h2, by linarith⟩,
      fun ⟨⟨h1, h4⟩, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by linarith, h4⟩⟩
  rw [hpre, hmp.measure_preimage ((measurableSet_orthantSimplex _ _).prod
    (measurableSet_orthantSimplex _ _)).nullMeasurableSet, Measure.prod_prod]

/-- Exact `ℝ≥0∞`-valued Lebesgue measure of `subsetSumPolytope n b c` for `0 ≤ c ≤ b`. -/
theorem volume_subsetSumPolytope {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    volume (subsetSumPolytope n b c) = ENNReal.ofReal (subsetSumPolyEval n b c) := by
  classical
  have hb : 0 ≤ b := hc.trans hcb; have hbc : 0 ≤ b - c := sub_nonneg.mpr hcb
  let f : Finset (Fin n) → Set (Fin n → ℝ) := fun T ↦ subsetSumPolytope n b c ∩ quadrantSet n T
  have hcov : subsetSumPolytope n b c = ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))), f T := by
    ext a; refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · obtain ⟨T₀, hT₀⟩ := Set.mem_iUnion.mp (iUnion_quadrantSet n ▸ Set.mem_univ a)
      exact Set.mem_biUnion (Finset.mem_univ T₀) ⟨ha, hT₀⟩
    · obtain ⟨_, _, haP, _⟩ := Set.mem_iUnion₂.mp ha; exact haP
  have hae : Set.Pairwise (↑(Finset.univ : Finset (Finset (Fin n)))) (AEDisjoint volume on f) :=
    fun _ _ _ _ hne ↦ measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
      (aedisjoint_quadrantSet hne)
  have hm : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))), NullMeasurableSet (f T) volume :=
    fun T _ ↦ ((measurableSet_subsetSumPolytope n b c).inter
      (measurableSet_quadrantSet n T)).nullMeasurableSet
  rw [hcov, measure_biUnion_finset₀ hae hm]
  have hterm : ∀ T : Finset (Fin n), volume (f T) =
      ENNReal.ofReal ((b ^ T.card / (T.card.factorial : ℝ)) *
        ((b - c) ^ (n - T.card) / ((n - T.card).factorial : ℝ))) := fun T ↦ by
    rw [volume_subsetSumPolytope_inter_quadrantSet hc hcb T, volume_orthantSimplex T.card hb,
      volume_orthantSimplex (n - T.card) hbc, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
      ext T; simp,
    Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ENNReal.ofReal ((b ^ T.card / (T.card.factorial : ℝ)) *
          ((b - c) ^ (n - T.card) / ((n - T.card).factorial : ℝ)))) =
      ENNReal.ofReal ((n.choose k : ℝ) *
        (b ^ k * (b - c) ^ (n - k) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)))) := by
    intro k _
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [Finset.sum_congr rfl hinner,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, subsetSumPolyEval_eq_sum]

/-- Real-valued Lebesgue volume of `subsetSumPolytope n b c` for `0 ≤ c ≤ b`. -/
theorem volume_real_subsetSumPolytope {n : ℕ} {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    volume.real (subsetSumPolytope n b c) = subsetSumPolyEval n b c := by
  rw [Measure.real, volume_subsetSumPolytope hc hcb,
    ENNReal.toReal_ofReal (subsetSumPolyEval_nonneg hc hcb)]
/-- Existence of a homogeneous degree-`n` polynomial `Q ∈ ℚ[u, v]` computing the Lebesgue volume of
`subsetSumPolytope n b c` for all `0 ≤ c ≤ b`. -/
theorem exists_homogeneous_mvPolynomial_volume_subsetSumPolytope (n : ℕ) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.IsHomogeneous n ∧ Q.totalDegree = n ∧
      ∀ {b c : ℝ}, 0 ≤ c → c ≤ b → volume.real (subsetSumPolytope n b c) =
        MvPolynomial.eval ![b, c] (MvPolynomial.map (algebraMap ℚ ℝ) Q) :=
  ⟨subsetSumPoly n, isHomogeneous_subsetSumPoly n, totalDegree_subsetSumPoly n,
    fun hc hcb ↦ volume_real_subsetSumPolytope hc hcb⟩
/-- Exact `ℝ≥0∞`-valued Lebesgue measure of `indexedSubsetSumPolytope ι b c` for `0 ≤ c ≤ b`. -/
theorem volume_indexedSubsetSumPolytope {ι : Type*} [Fintype ι] {b c : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) : volume (indexedSubsetSumPolytope ι b c) =
      ENNReal.ofReal (subsetSumPolyEval (Fintype.card ι) b c) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e
  rw [← preimage_piCongrLeft_indexedSubsetSumPolytope e b c, indexedSubsetSumPolytope_fin_eq,
    ← MeasurableEquiv.coe_piCongrLeft,
    hmp.measure_preimage (measurableSet_subsetSumPolytope _ _ _).nullMeasurableSet,
    volume_subsetSumPolytope hc hcb]
/-- Real-valued Lebesgue volume of `indexedSubsetSumPolytope ι b c` for `0 ≤ c ≤ b`. -/
theorem volume_real_indexedSubsetSumPolytope {ι : Type*} [Fintype ι] {b c : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) :
    volume.real (indexedSubsetSumPolytope ι b c) = subsetSumPolyEval (Fintype.card ι) b c := by
  rw [Measure.real, volume_indexedSubsetSumPolytope hc hcb,
    ENNReal.toReal_ofReal (subsetSumPolyEval_nonneg hc hcb)]
end Volume

/-! ### 4. Coordinate Embeddings and Orthogonal Projections -/

section Projection

/-- Restricting `Fin n → ℝ` along any coordinate embedding `e : Fin m ↪ Fin n` maps
`subsetSumPolytope n b c` onto `subsetSumPolytope m b c` for `0 ≤ c ≤ b`. -/
theorem image_comp_embedding_subsetSumPolytope {m n : ℕ} (e : Fin m ↪ Fin n) {b c : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) :
    (fun (a : Fin n → ℝ) (j : Fin m) ↦ a (e j)) '' subsetSumPolytope n b c =
      subsetSumPolytope m b c := by
  classical
  have hb : 0 ≤ b := hc.trans hcb
  ext x; simp only [Set.mem_image, mem_subsetSumPolytope_iff]
  refine ⟨fun ⟨a, ha, hax⟩ S hS ↦ ?_, fun hx ↦ ?_⟩
  · subst hax; simpa only [Finset.sum_map] using ha (S.map e) (Finset.map_nonempty.mpr hS)
  · refine ⟨Function.extend (⇑e) x 0, fun S _ ↦ ?_, funext fun j ↦ e.injective.extend_apply x 0 j⟩
    let S' : Finset (Fin m) := Finset.univ.filter fun j ↦ e j ∈ S
    have hsum : (∑ i ∈ S, Function.extend (⇑e) x 0 i) = ∑ j ∈ S', x j := by
      have hmap : S'.map e = S.filter (· ∈ Set.range e) := by
        ext i; simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_range]
        exact ⟨fun ⟨j, hjS, hje⟩ ↦ ⟨hje ▸ hjS, j, hje⟩,
          fun ⟨hiS, j, hje⟩ ↦ ⟨j, hje.symm ▸ hiS, hje⟩⟩
      rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ Set.range e)]
      have hzero : (∑ i ∈ S.filter (fun i ↦ i ∉ Set.range e), Function.extend (⇑e) x 0 i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Function.extend_apply' _ _ _ (Finset.mem_filter.mp hi).2
      rw [hzero, add_zero, ← hmap, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ e.injective.extend_apply x 0 j
    rw [hsum]
    by_cases hS' : S'.Nonempty
    · exact hx S' hS'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS', sum_empty]; exact ⟨sub_nonpos.mpr hcb, hb⟩

/-- The coordinate subspace `V_U ⊆ EuclideanSpace ℝ (Fin n)` of vectors vanishing outside `U`. -/
def coordSubspace (n : ℕ) (U : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i, i ∉ U → x.ofLp i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' _ _ hx i hi := by simp [hx i hi]
theorem coordSubspace_def (n : ℕ) (U : Finset (Fin n)) :
    (coordSubspace n U : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, i ∉ U → x.ofLp i = 0} := rfl
@[simp, grind =] theorem mem_coordSubspace_iff {n : ℕ} {U : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ coordSubspace n U ↔ ∀ i, i ∉ U → x.ofLp i = 0 := Iff.rfl

/-- Canonical linear isometry equivalence identifying `coordSubspace n U` with
`EuclideanSpace ℝ (Fin U.card)`. -/
noncomputable def coordSubspaceEquiv (n : ℕ) (U : Finset (Fin n)) :
    coordSubspace n U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin U.card) where
  toFun x := WithLp.toLp 2 fun j : Fin U.card ↦ x.1.ofLp (U.orderEmbOfFin rfl j)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun y :=
    ⟨WithLp.toLp 2 fun i : Fin n ↦
        if hi : i ∈ U then y.ofLp ((U.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0,
      mem_coordSubspace_iff.mpr fun _ hi ↦ by simp [hi]⟩
  left_inv x := by
    ext i
    change (if hi : i ∈ U then x.1.ofLp (U.orderEmbOfFin rfl ((U.orderIsoOfFin rfl).symm ⟨i, hi⟩))
      else 0) = x.1.ofLp i
    split_ifs with hi
    · exact congrArg x.1.ofLp
        (congrArg Subtype.val ((U.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩))
    · exact (x.2 i hi).symm
  right_inv y := by
    ext j
    have hmem : U.orderEmbOfFin rfl j ∈ U := U.orderEmbOfFin_mem rfl j
    have hsymm : (U.orderIsoOfFin rfl).symm ⟨U.orderEmbOfFin rfl j, hmem⟩ = j :=
      (U.orderIsoOfFin rfl).symm_apply_apply j
    change (if hi : U.orderEmbOfFin rfl j ∈ U then
        y.ofLp ((U.orderIsoOfFin rfl).symm ⟨U.orderEmbOfFin rfl j, hi⟩) else 0) = y.ofLp j
    split_ifs; exact congrArg y.ofLp hsymm
  norm_map' x := by
    dsimp only
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsumU : (∑ j : Fin U.card, (x.1.ofLp (U.orderEmbOfFin rfl j)) ^ 2) =
        ∑ i ∈ U, (x.1.ofLp i) ^ 2 := by
      rw [← Finset.sum_coe_sort U]
      exact Equiv.sum_comp (U.orderIsoOfFin rfl).toEquiv fun u : U ↦ (x.1.ofLp u) ^ 2
    have hcompl : (∑ i ∈ Uᶜ, (x.1.ofLp i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [x.2 i (Finset.mem_compl.mp hi)]
    change (∑ j : Fin U.card, (x.1.ofLp (U.orderEmbOfFin rfl j)) ^ 2) =
      ∑ i : Fin n, (x.1.ofLp i) ^ 2
    rw [hsumU, ← Finset.sum_add_sum_compl U, hcompl, add_zero]
@[simp] theorem coordSubspaceEquiv_apply {n : ℕ} {U : Finset (Fin n)}
    (x : coordSubspace n U) (j : Fin U.card) :
    (coordSubspaceEquiv n U x).ofLp j = x.1.ofLp (U.orderEmbOfFin rfl j) := rfl
@[simp] theorem coordSubspaceEquiv_symm_apply {n : ℕ} {U : Finset (Fin n)}
    (y : EuclideanSpace ℝ (Fin U.card)) (i : Fin n) :
    ((coordSubspaceEquiv n U).symm y : EuclideanSpace ℝ (Fin n)).ofLp i =
      if hi : i ∈ U then y.ofLp ((U.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0 := rfl

/-- The dimension of `coordSubspace n U` over `ℝ` equals `U.card`. -/
theorem finrank_coordSubspace (n : ℕ) (U : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace n U) = U.card := by
  rw [(coordSubspaceEquiv n U).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
/-- Canonical linear isometry equivalence identifying `coordSubspace n U` with
`EuclideanSpace ℝ (Fin (Module.finrank ℝ (coordSubspace n U)))`. -/
noncomputable def coordSubspaceEquivFinrank (n : ℕ) (U : Finset (Fin n)) :
    coordSubspace n U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (coordSubspace n U))) :=
  (coordSubspaceEquiv n U).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_coordSubspace n U).symm))
@[simp] theorem coordSubspaceEquivFinrank_apply {n : ℕ} {U : Finset (Fin n)}
    (x : coordSubspace n U) (j : Fin (Module.finrank ℝ (coordSubspace n U))) :
    (coordSubspaceEquivFinrank n U x).ofLp j =
      x.1.ofLp (U.orderEmbOfFin rfl (finCongr (finrank_coordSubspace n U) j)) := rfl

/-- Coordinate formula for `Submodule.starProjection` onto `coordSubspace n U`. -/
theorem starProjection_coordSubspace_apply (n : ℕ) (U : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (coordSubspace n U).starProjection x =
      WithLp.toLp 2 fun i : Fin n ↦ if i ∈ U then x.ofLp i else 0 := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ if i ∈ U then x.ofLp i else 0
  have hv : v ∈ coordSubspace n U := fun _ hi ↦ by simp [v, hi]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w hw ↦ ?_
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ U
  · simp [hi]
  · simp [hi, hw i hi]

/-- Applying `Submodule.starProjection (coordSubspace n U)` to `subsetSumPolytope n b c` inside
`EuclideanSpace ℝ (Fin n)` and transporting along `coordSubspaceEquivFinrank n U` yields
`subsetSumPolytope (Module.finrank ℝ (coordSubspace n U)) b c` for `0 ≤ c ≤ b`. -/
theorem image_starProjection_subsetSumPolytope {n : ℕ} (U : Finset (Fin n)) {b c : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦
        WithLp.equiv 2 (Fin (Module.finrank ℝ (coordSubspace n U)) → ℝ)
          (coordSubspaceEquivFinrank n U
            ⟨(coordSubspace n U).starProjection x,
              (coordSubspace n U).starProjection_apply_mem x⟩)) ''
      ((WithLp.equiv 2 (Fin n → ℝ)).symm '' subsetSumPolytope n b c) =
      subsetSumPolytope (Module.finrank ℝ (coordSubspace n U)) b c := by
  let emb : Fin (Module.finrank ℝ (coordSubspace n U)) ↪ Fin n :=
    (finCongr (finrank_coordSubspace n U)).toEmbedding.trans (U.orderEmbOfFin rfl).toEmbedding
  rw [← Set.image_comp]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin n) ↦
        WithLp.equiv 2 (Fin (Module.finrank ℝ (coordSubspace n U)) → ℝ)
          (coordSubspaceEquivFinrank n U
            ⟨(coordSubspace n U).starProjection x,
              (coordSubspace n U).starProjection_apply_mem x⟩)) ∘
      (WithLp.equiv 2 (Fin n → ℝ)).symm) =
      fun (a : Fin n → ℝ) (j : Fin (Module.finrank ℝ (coordSubspace n U))) ↦ a (emb j) := by
    ext a j
    change (coordSubspaceEquivFinrank n U
      ⟨(coordSubspace n U).starProjection ((WithLp.equiv 2 (Fin n → ℝ)).symm a),
        (coordSubspace n U).starProjection_apply_mem _⟩).ofLp j = a (emb j)
    rw [coordSubspaceEquivFinrank_apply]; dsimp only; rw [starProjection_coordSubspace_apply]
    have hmem : U.orderEmbOfFin rfl (finCongr (finrank_coordSubspace n U) j) ∈ U :=
      U.orderEmbOfFin_mem rfl _
    change (if U.orderEmbOfFin rfl (finCongr (finrank_coordSubspace n U) j) ∈ U then
        a (U.orderEmbOfFin rfl (finCongr (finrank_coordSubspace n U) j)) else 0) = a (emb j)
    split_ifs; rfl
  rw [hcomp]; exact image_comp_embedding_subsetSumPolytope emb hc hcb

end Projection

/-! ### 5. Coset-Uniform Lattice-Point Counting in `subsetSumPolytope` -/

section LatticeCounting

private theorem mem_frontier_subsetSumPolytope {d : ℕ} {b c : ℝ} {a : Fin d → ℝ}
    (ha : a ∈ frontier (subsetSumPolytope d b c)) :
    a ∈ subsetSumPolytope d b c ∧
      ∃ S : Finset (Fin d), S.Nonempty ∧ (∑ i ∈ S, a i = b ∨ ∑ i ∈ S, a i = c - b) := by
  rw [(isClosed_subsetSumPolytope d b c).frontier_eq] at ha
  obtain ⟨haP, hnint⟩ := ha
  refine ⟨haP, ?_⟩
  by_contra hno; push Not at hno
  let U : Set (Fin d → ℝ) :=
    ⋂ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
      ({x : Fin d → ℝ | c - b < ∑ i ∈ S, x i} ∩ {x : Fin d → ℝ | ∑ i ∈ S, x i < b})
  have hUopen : IsOpen U := isOpen_biInter_finset fun S _ ↦
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hUsub : U ⊆ subsetSumPolytope d b c := fun x hx S hS ↦ by
    have hxS := Set.mem_iInter₂.mp hx S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
    exact ⟨hxS.1.le, hxS.2.le⟩
  have haU : a ∈ U := Set.mem_iInter₂.mpr fun S hS ↦ by
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
    exact ⟨lt_of_le_of_ne (haP S hSne).1 (Ne.symm (hno S hSne).2),
      lt_of_le_of_ne (haP S hSne).2 (hno S hSne).1⟩
  exact hnint (mem_interior.mpr ⟨U, hUsub, hUopen, haU⟩)

private def facetSlab {d : ℕ} (S : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {x | (∀ j, |x j| ≤ 2) ∧ ∑ i ∈ S, x i = 0}
private theorem isBounded_facetSlab {d : ℕ} (S : Finset (Fin d)) : IsBounded (facetSlab S) :=
  isCompact_Icc (a := fun _ : Fin d ↦ (-2 : ℝ)) (b := fun _ : Fin d ↦ 2) |>.isBounded.subset
    fun _ hx ↦ ⟨fun j ↦ (abs_le.mp (hx.1 j)).1, fun j ↦ (abs_le.mp (hx.1 j)).2⟩
private theorem isLipschitzParametrizable_facetSlab {d : ℕ} {S : Finset (Fin d)}
    (hS : S.Nonempty) : TauCeti.IsLipschitzParametrizable (d - 1) (facetSlab S) := by
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ S, LinearMap.proj i
  have hℓ : ℓ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hS; intro h0
    have hv := DFunLike.congr_fun h0 (Pi.single i₀ (1 : ℝ)); simp [ℓ, hi₀] at hv
  have hker : facetSlab S ⊆ LinearMap.ker ℓ := fun _ hx ↦ by simp [LinearMap.mem_ker, ℓ, hx.2]
  simpa [Module.finrank_fin_fun] using
    TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker hℓ (isBounded_facetSlab S) hker

private theorem sub_single_mem_smul_facetSlab {d : ℕ} {b c : ℝ} (hc : 0 ≤ c)
    {a : Fin d → ℝ} (ha : a ∈ subsetSumPolytope d b c) {S : Finset (Fin d)} {i₀ : Fin d}
    (hi₀ : i₀ ∈ S) {β : ℝ} (hβ_abs : |β| ≤ b) (hsum : ∑ i ∈ S, a i = β) :
    a - (Pi.single i₀ β : Fin d → ℝ) ∈ (max 1 b) • facetSlab S := by
  let M : ℝ := max 1 b
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 b)
  let v₀ : Fin d → ℝ := Pi.single i₀ β
  refine ⟨M⁻¹ • (a - v₀), ⟨fun j ↦ ?_, ?_⟩, smul_inv_smul₀ hMpos.ne' _⟩
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hMpos]
    rw [inv_mul_le_iff₀ hMpos]
    have haj : |a j| ≤ M := (abs_apply_le_of_mem_subsetSumPolytope hc ha j).trans (le_max_right 1 b)
    have hsing : |v₀ j| ≤ M := by
      by_cases hj : j = i₀
      · subst hj; rw [show v₀ j = β from Pi.single_eq_same (M := fun _ : Fin d ↦ ℝ) j β]
        exact hβ_abs.trans (le_max_right 1 b)
      · rw [show v₀ j = 0 from Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hj β, abs_zero]
        exact hMpos.le
    linarith [abs_sub (a j) (v₀ j)]
  · have hsum_v₀ : ∑ i ∈ S, v₀ i = β := by
      rw [Finset.sum_eq_single i₀
        (fun _ _ hj ↦ Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hj β) (fun h ↦ absurd hi₀ h)]
      exact Pi.single_eq_same (M := fun _ : Fin d ↦ ℝ) i₀ β
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum, sum_sub_distrib, hsum,
      hsum_v₀, sub_self, mul_zero]

private theorem exists_ncard_frontier_subsetSumPolytope_add_inter_le {d : ℕ}
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L] {F : Set (Fin d → ℝ)}
    (hFb : IsBounded F) (hFe : ∀ x : Fin d → ℝ, ∃ w ∈ (L : Set (Fin d → ℝ)), x - w ∈ F) :
    ∃ A₀ ≥ (0 : ℝ), ∀ {b c : ℝ}, 0 ≤ c → c ≤ b →
      (((frontier (subsetSumPolytope d b c) + (F + -F)) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ) ≤
        A₀ * (max 1 b) ^ (d - 1) := by
  classical
  let PIdx := {S : Finset (Fin d) // S.Nonempty} × Bool
  let B₂ : Set (Fin d → ℝ) := (F + -F) + F
  have hB₂ : IsBounded B₂ := (isBounded_add hFb hFb.neg).add hFb
  choose AS hAS0 hAS using fun p : PIdx ↦
    (isLipschitzParametrizable_facetSlab p.1.2).exists_ncard_smul_add_inter_le L.toAddSubgroup hB₂
  refine ⟨∑ p : PIdx, AS p, Finset.sum_nonneg fun p _ ↦ hAS0 p, fun {b c} hc hcb ↦ ?_⟩
  let M : ℝ := max 1 b
  have hM1 : 1 ≤ M := le_max_left 1 b
  let sh : PIdx → (Fin d → ℝ) := fun p ↦ Pi.single p.1.2.choose (if p.2 then b else c - b)
  let Z : PIdx → Set (Fin d → ℝ) := fun p ↦
    ((sh p +ᵥ (M • facetSlab p.1.1 + (F + -F))) ∩ (L : Set (Fin d → ℝ)))
  have hZfin : ∀ p : PIdx, (Z p).Finite := fun p ↦
    L.toAddSubgroup.finite_inter
      ((isBounded_add ((isBounded_facetSlab p.1.1).smul₀ M) (isBounded_add hFb hFb.neg)).vadd _)
  have hsub : (frontier (subsetSumPolytope d b c) + (F + -F)) ∩ (L : Set (Fin d → ℝ)) ⊆
      ⋃ p : PIdx, Z p := by
    rintro z ⟨⟨a, hafr, u, hu, rfl⟩, hzL⟩
    obtain ⟨haP, S, hS, hsum⟩ := mem_frontier_subsetSumPolytope hafr
    rcases hsum with hsum | hsum
    · refine Set.mem_iUnion.mpr ⟨(⟨S, hS⟩, true), ⟨?_, hzL⟩⟩
      have hmem := sub_single_mem_smul_facetSlab hc haP hS.choose_spec
        (abs_of_nonneg (hc.trans hcb)).le hsum
      exact ⟨(a - (Pi.single hS.choose b : Fin d → ℝ)) + u,
        ⟨a - (Pi.single hS.choose b : Fin d → ℝ), hmem, u, hu, rfl⟩,
        by simp only [sh, ite_true, vadd_eq_add]; abel⟩
    · refine Set.mem_iUnion.mpr ⟨(⟨S, hS⟩, false), ⟨?_, hzL⟩⟩
      have hmem := sub_single_mem_smul_facetSlab hc haP hS.choose_spec
        (abs_le.mpr ⟨by linarith, by linarith⟩) hsum
      exact ⟨(a - (Pi.single hS.choose (c - b) : Fin d → ℝ)) + u,
        ⟨a - (Pi.single hS.choose (c - b) : Fin d → ℝ), hmem, u, hu, rfl⟩,
        by simp only [sh, Bool.false_eq_true, ite_false, vadd_eq_add]; abel⟩
  have hZle : ∀ p : PIdx, ((Z p).ncard : ℝ) ≤ AS p * M ^ (d - 1) := fun p ↦ by
    obtain ⟨w, hwL, hfw⟩ := hFe (sh p)
    have hinc : (-w) +ᵥ Z p ⊆ (M • facetSlab p.1.1 + B₂) ∩ (L : Set (Fin d → ℝ)) := by
      rintro _ ⟨z, ⟨⟨_, ⟨y, hy, u, hu, rfl⟩, rfl⟩, hzL⟩, rfl⟩
      refine ⟨⟨y, hy, u + (sh p - w), ⟨u, hu, _, hfw, rfl⟩, by simp [vadd_eq_add]; abel⟩, ?_⟩
      simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using L.sub_mem hzL hwL
    have hfinB₂ := (isLipschitzParametrizable_facetSlab p.1.2).finite_smul_add_inter
      L.toAddSubgroup hB₂ M
    have hncard : (Z p).ncard ≤ ((M • facetSlab p.1.1 + B₂) ∩ (L : Set (Fin d → ℝ))).ncard := by
      rw [← Set.ncard_vadd_set (-w) (Z p)]; exact Set.ncard_le_ncard hinc hfinB₂
    exact (Nat.cast_le.mpr hncard).trans (hAS p M hM1)
  have hcount : ((frontier (subsetSumPolytope d b c) + (F + -F)) ∩
      (L : Set (Fin d → ℝ))).ncard ≤ ∑ p : PIdx, (Z p).ncard :=
    (Set.ncard_le_ncard hsub (Set.finite_iUnion hZfin)).trans (Set.ncard_iUnion_le_of_fintype Z)
  calc (((frontier (subsetSumPolytope d b c) + (F + -F)) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ)
      ≤ ((∑ p : PIdx, (Z p).ncard : ℕ) : ℝ) := Nat.cast_le.mpr hcount
    _ = ∑ p : PIdx, ((Z p).ncard : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ p : PIdx, AS p * M ^ (d - 1) := Finset.sum_le_sum fun p _ ↦ hZle p
    _ = (∑ p : PIdx, AS p) * M ^ (d - 1) := (Finset.sum_mul _ _ _).symm

/-- Coset-uniform lattice-point count in `subsetSumPolytope d b c`: for any full `ℤ`-lattice `L` in
`Fin d → ℝ`, there exists `A > 0` independent of `ξ` and `0 ≤ c ≤ b` such that the cardinality of
`subsetSumPolytope d b c ∩ (ξ +ᵥ L)` differs from
`subsetSumPolyEval d b c / ZLattice.covolume L volume` by at most `A * (max 1 b) ^ (d - 1)`. -/
theorem exists_abs_ncard_subsetSumPolytope_inter_vadd_sub_le {d : ℕ}
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A > (0 : ℝ), ∀ (ξ : Fin d → ℝ) {b c : ℝ}, 0 ≤ c → c ≤ b →
      |(((subsetSumPolytope d b c) ∩ (ξ +ᵥ (L : Set (Fin d → ℝ)))).ncard : ℝ) -
          subsetSumPolyEval d b c / ZLattice.covolume L volume| ≤
        A * (max 1 b) ^ (d - 1) := by
  classical
  let bL := Module.Free.chooseBasis ℤ L
  let β := bL.ofZLatticeBasis ℝ L
  let F := ZSpan.fundamentalDomain β
  have hmem : ∀ w : Fin d → ℝ, w ∈ (L : Set (Fin d → ℝ)) ↔
      w ∈ Submodule.span ℤ (Set.range β) := fun _ ↦ by rw [bL.ofZLatticeBasis_span ℝ]; exact Iff.rfl
  have hF₀ : (0 : Fin d → ℝ) ∈ F := by simp [F, ZSpan.mem_fundamentalDomain]
  have hFpc : IsPreconnected F := (ZSpan.convex_fundamentalDomain β).isPreconnected
  have hFb : IsBounded F := ZSpan.fundamentalDomain_isBounded β
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet β
  have hFu : ∀ x : Fin d → ℝ, ∀ w₁ ∈ (L : Set (Fin d → ℝ)), ∀ w₂ ∈ (L : Set (Fin d → ℝ)),
      x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂ := fun _ w₁ h₁ w₂ h₂ k₁ k₂ ↦
    ZSpan.eq_of_sub_mem_fundamentalDomain β ((hmem w₁).mp h₁) ((hmem w₂).mp h₂) k₁ k₂
  have hFe : ∀ x : Fin d → ℝ, ∃ w ∈ (L : Set (Fin d → ℝ)), x - w ∈ F := fun x ↦
    ⟨(ZSpan.floor β x : Fin d → ℝ), (hmem _).mpr (ZSpan.floor β x).2,
      ZSpan.fract_mem_fundamentalDomain β x⟩
  have hcov : ZLattice.covolume L volume = volume.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZLattice.isAddFundamentalDomain bL volume)
  have hκ : 0 < volume.real F := hcov ▸ ZLattice.covolume_pos L volume
  obtain ⟨A₀, hA₀, hfr_bound⟩ := exists_ncard_frontier_subsetSumPolytope_add_inter_le L hFb hFe
  refine ⟨A₀ + 1, by linarith, fun ξ {b c} hc hcb ↦ ?_⟩
  obtain ⟨w, hwL, hvF⟩ := hFe (-ξ)
  have hvξ : -ξ - w + ξ = -w := by abel
  set v : Fin d → ℝ := -ξ - w
  rw [hcov, ← Set.ncard_vadd_set v ((subsetSumPolytope d b c) ∩ (ξ +ᵥ (L : Set (Fin d → ℝ)))),
    vadd_set_inter, vadd_vadd, hvξ, vadd_coe_set (L.neg_mem hwL)]
  have hvol : volume.real (v +ᵥ subsetSumPolytope d b c) = subsetSumPolyEval d b c := by
    rw [measureReal_def, measure_vadd, ← measureReal_def, volume_real_subsetSumPolytope hc hcb]
  have hkey := TauCeti.abs_ncard_inter_mul_sub_measureReal_le (μ := volume) (L := L)
    hF₀ hFpc hFb hFm hFu hFe ((isBounded_subsetSumPolytope d b c).vadd v)
  rw [hvol] at hkey
  have hfrv : frontier (v +ᵥ subsetSumPolytope d b c) = v +ᵥ frontier (subsetSumPolytope d b c) :=
    (IsHomeomorph.image_frontier (Homeomorph.addLeft v).isHomeomorph _).symm
  have hsub : frontier (v +ᵥ subsetSumPolytope d b c) + -F ⊆
      frontier (subsetSumPolytope d b c) + (F + -F) := by
    rw [hfrv]; rintro _ ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨y, hy, v + z, ⟨v, hvF, z, hz, rfl⟩, by simp [vadd_eq_add, add_comm, add_left_comm]⟩
  have hbadfin : ((frontier (subsetSumPolytope d b c) + (F + -F)) ∩
      (L : Set (Fin d → ℝ))).Finite :=
    L.toAddSubgroup.finite_inter (isBounded_add
      ((isBounded_subsetSumPolytope d b c).closure.subset frontier_subset_closure)
      (isBounded_add hFb hFb.neg))
  have hrw : (((v +ᵥ subsetSumPolytope d b c) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ) -
      subsetSumPolyEval d b c / volume.real F =
      ((((v +ᵥ subsetSumPolytope d b c) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ) * volume.real F -
        subsetSumPolyEval d b c) / volume.real F := by field_simp
  have hstep1 : |(((v +ᵥ subsetSumPolytope d b c) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ) -
      subsetSumPolyEval d b c / volume.real F| ≤
      (((frontier (subsetSumPolytope d b c) + (F + -F)) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hκ
    rw [hrw, abs_div, abs_of_pos hκ, div_mul_cancel₀ _ hκ.ne']
    exact hkey.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub) hbadfin)) hκ.le)
  calc |(((v +ᵥ subsetSumPolytope d b c) ∩ (L : Set (Fin d → ℝ))).ncard : ℝ) -
        subsetSumPolyEval d b c / volume.real F|
      ≤ (((frontier (subsetSumPolytope d b c) + (F + -F)) ∩
          (L : Set (Fin d → ℝ))).ncard : ℝ) := hstep1
    _ ≤ A₀ * (max 1 b) ^ (d - 1) := hfr_bound hc hcb
    _ ≤ (A₀ + 1) * (max 1 b) ^ (d - 1) := mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (zero_le_one.trans (le_max_left 1 b)) (d - 1))

/-- Indexed-space coset-uniform lattice-point count in `indexedSubsetSumPolytope ι b c` for any
finite index type `ι` and full `ℤ`-lattice `L : Submodule ℤ (ι → ℝ)`. -/
theorem exists_abs_ncard_indexedSubsetSumPolytope_inter_vadd_sub_le {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A > (0 : ℝ), ∀ (ξ : ι → ℝ) {b c : ℝ}, 0 ≤ c → c ≤ b →
      |(((indexedSubsetSumPolytope ι b c) ∩ (ξ +ᵥ (L : Set (ι → ℝ)))).ncard : ℝ) -
          subsetSumPolyEval (Fintype.card ι) b c / ZLattice.covolume L volume| ≤
        A * (max 1 b) ^ (Fintype.card ι - 1) := by
  let d := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let f : (Fin d → ℝ) ≃L[ℝ] (ι → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι ↦ ℝ) e.symm
  have hf_mp : MeasurePreserving f volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  let L' : Submodule ℤ (Fin d → ℝ) := ZLattice.comap ℝ L f.toLinearMap
  have hcov : ZLattice.covolume L' volume = ZLattice.covolume L volume :=
    ZLattice.covolume_comap L volume volume hf_mp
  obtain ⟨A, hApos, hA⟩ := exists_abs_ncard_subsetSumPolytope_inter_vadd_sub_le L'
  refine ⟨A, hApos, fun ξ {b c} hc hcb ↦ ?_⟩
  have himg : f.symm '' ((indexedSubsetSumPolytope ι b c) ∩ (ξ +ᵥ (L : Set (ι → ℝ)))) =
      subsetSumPolytope d b c ∩ (f.symm ξ +ᵥ (L' : Set (Fin d → ℝ))) := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff]
    refine ⟨fun ⟨y, ⟨hyP, hyL⟩, hyx⟩ ↦ ?_, fun ⟨hxP, hxL⟩ ↦ ⟨f x, ⟨?_, ?_⟩, f.symm_apply_apply x⟩⟩
    · subst hyx; refine ⟨?_, ?_⟩
      · have hpre := preimage_piCongrLeft_indexedSubsetSumPolytope e.symm b c
        have hfx : Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm (f.symm y) = y := f.apply_symm_apply y
        exact Set.ext_iff.mp hpre (f.symm y) |>.mp (by simpa [hfx] using hyP)
      · obtain ⟨w, hwL, rfl⟩ := hyL
        exact ⟨f.symm w, by simpa [L', ZLattice.mem_comap] using hwL,
          by simp [vadd_eq_add, map_add]⟩
    · exact (Set.ext_iff.mp (preimage_piCongrLeft_indexedSubsetSumPolytope e.symm b c) x).mpr hxP
    · obtain ⟨w, hwL', rfl⟩ := hxL; exact ⟨f w, hwL', by simp [vadd_eq_add, map_add]⟩
  rw [← Set.ncard_image_of_injective _ f.symm.injective, himg, ← hcov]
  exact hA (f.symm ξ) hc hcb

end LatticeCounting

end Papers.arxiv_2610_12543
