module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex

import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Regular Unit Simplices and $A_d$ Lattice Geometry (`arXiv:2601.18789v1`)

This module formalizes regular unit simplices in `EuclideanSpace ℝ (Fin d)` and the $A_d$-type root
lattice norm and Gram determinant lower bounds from Section 2 and
Section 4 of Agnijo Banerjee and Lawrence Hollom,
*Uniformly balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`).
All theorems are proved under standard Lean axioms.

## Main declarations

* `IsRegularUnitSimplex`, `isRegularUnitSimplex_of_regular_mem_sphere`,
  `mem_sphere_of_isRegularUnitSimplex`, `range_subset_sphere_of_isRegularUnitSimplex`:
  regular unit simplices in `EuclideanSpace ℝ (Fin d)` and `Metric.sphere 0 1` bridges.
* `isRegularUnitSimplex_iff_equilateral_unit`, `IsRegularUnitSimplex.inner_eq_neg_inv`,
  `IsRegularUnitSimplex.sum_points_eq_zero`, `IsRegularUnitSimplex.zero_mem_convexHull`,
  `IsRegularUnitSimplex.span_points_eq_top`: characterization via equidistance, pairwise inner
  products `-(d : ℝ)⁻¹`, zero vertex sum, origin in convex hull, and spanning.
* `standardRegularUnitSimplex`, `isRegularUnitSimplex_standardRegularUnitSimplex`,
  `norm_standardRegularUnitSimplex`, `inner_standardRegularUnitSimplex`,
  `sum_standardRegularUnitSimplex_eq_zero`: canonical regular unit `(d + 1)`-simplex in `ℝ^d`.
* `simplexLatticeVec`, `inner_sum_smul_regularUnitSimplex`, `norm_sq_simplexLatticeVec`,
  `two_le_sum_sq_of_sum_eq_zero`, `two_add_two_div_le_norm_sq_simplexLatticeVec`,
  `one_lt_norm_simplexLatticeVec`, `gram_simplexLatticeVec_eq`,
  `pow_le_det_gram_simplexLatticeVec`, `one_lt_det_gram_simplexLatticeVec`,
  `one_lt_norm_det_simplexLatticeVec`, `one_lt_prod_norm_simplexLatticeVec`:
  $A_d$ lattice norm identity, minimal squared norm `2 + 2 / d`, and Gram/Hadamard lower bounds.

## Source correspondence

`main.tex` (`arXiv:2601.18789v1`):
* : `IsRegularUnitSimplex.inner_eq_neg_inv`,
  `IsRegularUnitSimplex.sum_points_eq_zero`, `standardRegularUnitSimplex`.
* : `norm_sq_simplexLatticeVec`,
  `two_add_two_div_le_norm_sq_simplexLatticeVec`, `gram_simplexLatticeVec_eq`,
  `one_lt_det_gram_simplexLatticeVec`, `one_lt_norm_det_simplexLatticeVec`,
  `one_lt_prod_norm_simplexLatticeVec`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2601_18789

section RegularUnitSimplex

/-- An affine `d`-simplex `s` in `EuclideanSpace ℝ (Fin d)` is a **regular unit simplex** if it
is regular and every vertex lies on the unit sphere. -/
def IsRegularUnitSimplex {d : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Prop :=
  s.Regular ∧ ∀ i, ‖s.points i‖ = 1

/-- Definitional expansion of `IsRegularUnitSimplex`. -/
theorem isRegularUnitSimplex_def {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsRegularUnitSimplex s = (s.Regular ∧ ∀ i, ‖s.points i‖ = 1) := by
  rfl

/-- Logical characterization of `IsRegularUnitSimplex`. -/
@[simp, grind =]
theorem isRegularUnitSimplex_iff {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsRegularUnitSimplex s ↔ s.Regular ∧ ∀ i, ‖s.points i‖ = 1 := by
  rfl

/-- Every regular unit simplex is regular. -/
theorem IsRegularUnitSimplex.regular {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s) :
    s.Regular := by
  exact hs.1

/-- Every vertex of a regular unit simplex has unit norm. -/
theorem IsRegularUnitSimplex.norm_points {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (i : Fin (d + 1)) : ‖s.points i‖ = 1 := by
  exact hs.2 i

/-- Every regular unit simplex is equilateral. -/
theorem IsRegularUnitSimplex.equilateral {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s) :
    s.Equilateral := by
  exact hs.1.equilateral

/-- An affine `d`-simplex that is regular and has its vertex range contained in
`Metric.sphere 0 1` is a regular unit simplex. -/
theorem isRegularUnitSimplex_of_regular_mem_sphere {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hreg : s.Regular) (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) :
    IsRegularUnitSimplex s := by
  exact ⟨hreg, fun i ↦ by simpa [mem_sphere_zero_iff_norm] using hsphere (Set.mem_range_self i)⟩

/-- Every vertex of a regular unit simplex lies on `Metric.sphere 0 1`. -/
theorem mem_sphere_of_isRegularUnitSimplex {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hs : IsRegularUnitSimplex s) (i : Fin (d + 1)) :
    s.points i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact hs.2 i

/-- The vertex range of a regular unit simplex is contained in `Metric.sphere 0 1`. -/
theorem range_subset_sphere_of_isRegularUnitSimplex {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hs : IsRegularUnitSimplex s) :
    Set.range s.points ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rintro _ ⟨i, rfl⟩
  exact mem_sphere_of_isRegularUnitSimplex hs i

/-- Helper: bilinear expansion of `(∑ i ∈ t, u i) * (∑ j ∈ t, v j)` into diagonal and
off-diagonal terms. -/
private theorem sum_mul_sum_split {ι : Type*} [DecidableEq ι] (t : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ t, u i) * (∑ j ∈ t, v j) =
      ∑ i ∈ t, u i * v i + ∑ i ∈ t, ∑ j ∈ t.erase i, u i * v j := by
  rw [Finset.sum_mul]
  calc ∑ x ∈ t, u x * ∑ j ∈ t, v j
      = ∑ i ∈ t, (u i * v i + ∑ j ∈ t.erase i, u i * v j) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mul_sum, ← Finset.add_sum_erase t (fun j ↦ u i * v j) hi]
    _ = ∑ i ∈ t, u i * v i + ∑ i ∈ t, ∑ j ∈ t.erase i, u i * v j :=
          Finset.sum_add_distrib

/-- Helper: inner product of linear combinations over a finset of unit vectors with constant
off-diagonal inner product `c`. -/
private theorem inner_sum_smul_const_gram {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : Finset ι) (p : ι → E) (c : ℝ)
    (hunit : ∀ i ∈ t, ‖p i‖ = 1)
    (hinner : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪p i, p j⟫_ℝ = c)
    (u v : ι → ℝ) :
    ⟪∑ i ∈ t, u i • p i, ∑ j ∈ t, v j • p j⟫_ℝ =
      (1 - c) * ∑ i ∈ t, u i * v i + c * (∑ i ∈ t, u i) * (∑ j ∈ t, v j) := by
  classical
  rw [sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hsplit (i : ι) (hi : i ∈ t) :
      ∑ j ∈ t, u i * (v j * ⟪p i, p j⟫_ℝ) =
        u i * v i + c * ∑ j ∈ t.erase i, u i * v j := by
    rw [← Finset.add_sum_erase t _ hi]
    have hdiag : u i * (v i * ⟪p i, p i⟫_ℝ) = u i * v i := by
      rw [real_inner_self_eq_norm_sq, hunit i hi, one_pow, mul_one]
    rw [hdiag, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hinner i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
    sum_mul_sum_split t u v]
  ring

/-- Helper: in dimension `d ≥ 1`, an equilateral simplex with unit-norm vertices has all distinct
pairwise inner products equal to `-(d : ℝ)⁻¹` and vertex sum `0`. -/
private theorem inner_eq_neg_inv_and_sum_eq_zero_of_equilateral_unit {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (he : s.Equilateral) (hunit : ∀ i, ‖s.points i‖ = 1) :
    (∀ {i j : Fin (d + 1)}, i ≠ j → ⟪s.points i, s.points j⟫_ℝ = -(d : ℝ)⁻¹) ∧
      ∑ i, s.points i = 0 := by
  obtain ⟨r, hr⟩ := he
  let c : ℝ := 1 - r ^ 2 / 2
  have hinner_const {i j : Fin (d + 1)} (hij : i ≠ j) : ⟪s.points i, s.points j⟫_ℝ = c := by
    have hdist : ‖s.points i - s.points j‖ ^ 2 = r ^ 2 := by
      rw [← dist_eq_norm, hr i j hij]
    rw [norm_sub_sq_real, hunit i, hunit j] at hdist
    dsimp [c]
    linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h01 : (0 : Fin (d + 1)) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  have hr_pos : 0 < r := by
    rw [← hr 0 ⟨1, by omega⟩ h01]
    exact dist_pos.mpr (s.independent.injective.ne h01)
  have hc_lt_one : c < 1 := by
    dsimp [c]
    nlinarith
  have hnot_li : ¬ LinearIndependent ℝ s.points := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨a, ha_sum, i₀, hi₀⟩ := hnot_li
  have ha_sq_pos : 0 < ∑ i : Fin (d + 1), a i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (a i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr hi₀⟩
  have hquad (w : Fin (d + 1) → ℝ) :
      ‖∑ i : Fin (d + 1), w i • s.points i‖ ^ 2 =
        (1 - c) * ∑ i : Fin (d + 1), w i ^ 2 + c * (∑ i : Fin (d + 1), w i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_sum_smul_const_gram Finset.univ s.points c (fun i _ ↦ hunit i)
        (fun _ _ _ _ hij ↦ hinner_const hij)]
    simp_rw [← sq]
    ring
  have ha_zero : (1 - c) * ∑ i : Fin (d + 1), a i ^ 2 + c * (∑ i : Fin (d + 1), a i) ^ 2 = 0 := by
    rw [← hquad a, ha_sum, norm_zero, zero_pow two_ne_zero]
  have hcs : (∑ i : Fin (d + 1), a i) ^ 2 ≤ ((d : ℝ) + 1) * ∑ i : Fin (d + 1), a i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    linarith
  have hc_neg : c < 0 := by
    by_contra hnonneg
    push Not at hnonneg
    have hpos1 : 0 < (1 - c) * ∑ i : Fin (d + 1), a i ^ 2 := mul_pos (by linarith) ha_sq_pos
    have hpos2 : 0 ≤ c * (∑ i : Fin (d + 1), a i) ^ 2 := mul_nonneg hnonneg (sq_nonneg _)
    linarith
  have hle0 : (1 + (d : ℝ) * c) * ∑ i : Fin (d + 1), a i ^ 2 ≤ 0 := by
    have hmul : c * ((d : ℝ) + 1) * ∑ i : Fin (d + 1), a i ^ 2 ≤ c * (∑ i : Fin (d + 1), a i) ^ 2 :=
      by nlinarith
    linarith
  have h1dc_le : 1 + (d : ℝ) * c ≤ 0 := nonpos_of_mul_nonpos_left hle0 ha_sq_pos
  have hones_sq : ‖∑ i : Fin (d + 1), s.points i‖ ^ 2 = ((d : ℝ) + 1) * (1 + (d : ℝ) * c) := by
    have hq := hquad (fun _ ↦ (1 : ℝ))
    simp only [one_smul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hq
    linarith
  have h1dc_ge : 0 ≤ 1 + (d : ℝ) * c := by
    have hnn : 0 ≤ ‖∑ i : Fin (d + 1), s.points i‖ ^ 2 := sq_nonneg _
    rw [hones_sq] at hnn
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  have h1dc : 1 + (d : ℝ) * c = 0 := le_antisymm h1dc_le h1dc_ge
  have hc_eq : c = -(d : ℝ)⁻¹ := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    field_simp
    linarith
  refine ⟨fun {i j} hij ↦ (hinner_const hij).trans hc_eq, ?_⟩
  have hzero : ‖∑ i : Fin (d + 1), s.points i‖ ^ 2 = 0 := by
    rw [hones_sq, h1dc, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Helper: any family `p : Fin (d + 1) → E` (`[NeZero d]`) with unit norm and off-diagonal inner
products `-(d : ℝ)⁻¹` has `p ∘ Fin.castSucc` linearly independent over `ℝ`. -/
private theorem linearIndependent_castSucc_of_unit_inner_neg_inv {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin (d + 1) → E) (hunit : ∀ i, ‖p i‖ = 1)
    (hinner : ∀ {i j : Fin (d + 1)}, i ≠ j → ⟪p i, p j⟫_ℝ = -(d : ℝ)⁻¹) :
    LinearIndependent ℝ (fun i : Fin d ↦ p i.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsq : 0 = (1 + (d : ℝ)⁻¹) * ∑ i : Fin d, c i ^ 2 - (d : ℝ)⁻¹ * (∑ i : Fin d, c i) ^ 2 := by
    have hn : ‖∑ i : Fin d, c i • p i.castSucc‖ ^ 2 = 0 := by
      rw [hc, norm_zero, zero_pow two_ne_zero]
    rw [← real_inner_self_eq_norm_sq,
      inner_sum_smul_const_gram Finset.univ (fun i : Fin d ↦ p i.castSucc) (-(d : ℝ)⁻¹)
        (fun i _ ↦ hunit i.castSucc)
        (fun i _ j _ hij ↦ hinner ((Fin.castSucc_injective d).ne hij))] at hn
    simp_rw [← sq] at hn
    linarith
  have hcs : (∑ i : Fin d, c i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, c i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsum_le : (d : ℝ)⁻¹ * ∑ i : Fin d, c i ^ 2 ≤ 0 := by
    have h1 : (d : ℝ)⁻¹ * (∑ i : Fin d, c i) ^ 2 ≤ (d : ℝ)⁻¹ * ((d : ℝ) * ∑ i : Fin d, c i ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : (d : ℝ)⁻¹ * ((d : ℝ) * ∑ i : Fin d, c i ^ 2) = ∑ i : Fin d, c i ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    linarith
  have hsum_zero : ∑ i : Fin d, c i ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsum_le (by positivity))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i))
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)).mp hsum_zero i
    (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- Helper: two `ℝ`-bases with identical Gram matrices induce a `LinearIsometryEquiv`. -/
private noncomputable def linearIsometryEquivOfGram {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b₁ : Module.Basis ι ℝ E) (b₂ : Module.Basis ι ℝ F)
    (hgram : ∀ i j : ι, ⟪b₁ i, b₁ j⟫_ℝ = ⟪b₂ i, b₂ j⟫_ℝ) :
    E ≃ₗᵢ[ℝ] F := by
  let ψ : E ≃ₗ[ℝ] F := b₁.equiv b₂ (Equiv.refl ι)
  have hinner (x y : E) : ⟪ψ x, ψ y⟫_ℝ = ⟪x, y⟫_ℝ := by
    conv_lhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
    conv_rhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
    simp only [map_sum, map_smul, ψ, Module.Basis.equiv_apply, Equiv.refl_apply,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgram j i]
  exact
    { toLinearEquiv := ψ
      norm_map' := fun x ↦ by
        have hsq : ‖ψ x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
        nlinarith [norm_nonneg (ψ x), norm_nonneg x] }

/-- A `d`-simplex in `EuclideanSpace ℝ (Fin d)` is a regular unit simplex if and only if it is
equilateral and all its vertices have unit norm. -/
theorem isRegularUnitSimplex_iff_equilateral_unit {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (s.Equilateral ∧ ∀ i, ‖s.points i‖ = 1) ↔ IsRegularUnitSimplex s := by
  refine ⟨fun ⟨he, hunit⟩ ↦ ⟨?_, hunit⟩, fun hs ↦ ⟨hs.equilateral, hs.2⟩⟩
  cases d with
  | zero =>
    exfalso
    have h0 := hunit 0
    have hz : s.points 0 = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero] at h0
    norm_num at h0
  | succ d' =>
    let d := d' + 1
    have : NeZero d := ⟨Nat.succ_ne_zero d'⟩
    obtain ⟨hinner, hsum⟩ := inner_eq_neg_inv_and_sum_eq_zero_of_equilateral_unit he hunit
    intro σ
    have hli₀ : LinearIndependent ℝ (fun i : Fin d ↦ s.points i.castSucc) :=
      linearIndependent_castSucc_of_unit_inner_neg_inv s.points hunit hinner
    have hli₁ : LinearIndependent ℝ (fun i : Fin d ↦ s.points (σ i.castSucc)) :=
      linearIndependent_castSucc_of_unit_inner_neg_inv (s.points ∘ σ) (fun i ↦ hunit (σ i))
        (fun {i j} hij ↦ hinner (σ.injective.ne hij))
    let b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank hli₀ (by simp)
    let b₁ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank hli₁ (by simp)
    have hgram (i j : Fin d) : ⟪b₀ i, b₀ j⟫_ℝ = ⟪b₁ i, b₁ j⟫_ℝ := by
      simp only [b₀, b₁, coe_basisOfLinearIndependentOfCardEqFinrank]
      rcases eq_or_ne i j with rfl | hij
      · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hunit _, hunit _]
      · rw [hinner (Fin.castSucc_injective d |>.ne hij),
          hinner (σ.injective.ne (Fin.castSucc_injective d |>.ne hij))]
    let φ := linearIsometryEquivOfGram b₀ b₁ hgram
    refine ⟨φ.toIsometryEquiv, ?_⟩
    funext i
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_toIsometryEquiv]
    have hbase (j : Fin d) : φ (s.points j.castSucc) = s.points (σ j.castSucc) := by
      have hb : φ (b₀ j) = b₁ j := by simp [φ, linearIsometryEquivOfGram]
      simp only [b₀, b₁, coe_basisOfLinearIndependentOfCardEqFinrank] at hb
      exact hb
    by_cases hi : i = Fin.last d
    · subst hi
      have hlast₀ : s.points (Fin.last d) = -∑ j : Fin d, s.points j.castSucc := by
        rw [Fin.sum_univ_castSucc] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      have hsumσ : ∑ j : Fin (d + 1), s.points (σ j) = 0 := by
        rw [Equiv.sum_comp σ s.points, hsum]
      have hlast₁ : s.points (σ (Fin.last d)) = -∑ j : Fin d, s.points (σ j.castSucc) := by
        rw [Fin.sum_univ_castSucc] at hsumσ
        exact eq_neg_of_add_eq_zero_right hsumσ
      rw [hlast₀, hlast₁, map_neg, map_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ (hbase j).symm)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      exact (hbase j).symm

section RegularUnitSimplexProps

variable {d : ℕ} [NeZero d] {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}

/-- In a regular unit `d`-simplex (`d ≥ 1`), distinct vertices have inner product `-(d : ℝ)⁻¹`. -/
theorem IsRegularUnitSimplex.inner_eq_neg_inv (hs : IsRegularUnitSimplex s)
    {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪s.points i, s.points j⟫_ℝ = -(d : ℝ)⁻¹ := by
  exact (inner_eq_neg_inv_and_sum_eq_zero_of_equilateral_unit hs.equilateral hs.2).1 hij

/-- The vertices of a regular unit `d`-simplex (`d ≥ 1`) sum to `0`. -/
theorem IsRegularUnitSimplex.sum_points_eq_zero (hs : IsRegularUnitSimplex s) :
    ∑ i, s.points i = 0 := by
  exact (inner_eq_neg_inv_and_sum_eq_zero_of_equilateral_unit hs.equilateral hs.2).2

/-- The origin lies in the convex hull of the vertices of a regular unit `d`-simplex (`d ≥ 1`). -/
theorem IsRegularUnitSimplex.zero_mem_convexHull (hs : IsRegularUnitSimplex s) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range s.points) := by
  have hmem : Finset.univ.centerMass (fun _ : Fin (d + 1) ↦ (1 : ℝ)) s.points ∈
      convexHull ℝ (Set.range s.points) := by
    refine Finset.centerMass_mem_convexHull Finset.univ (fun _ _ ↦ zero_le_one) ?_
      (fun i _ ↦ Set.mem_range_self i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    positivity
  have hzero : Finset.univ.centerMass (fun _ : Fin (d + 1) ↦ (1 : ℝ)) s.points = 0 := by
    simp [Finset.centerMass, hs.sum_points_eq_zero]
  rwa [hzero] at hmem

/-- The vertices of a regular unit `d`-simplex (`d ≥ 1`) span `EuclideanSpace ℝ (Fin d)`
over `ℝ`. -/
theorem IsRegularUnitSimplex.span_points_eq_top (hs : IsRegularUnitSimplex s) :
    Submodule.span ℝ (Set.range s.points) = ⊤ := by
  have hli : LinearIndependent ℝ (fun i : Fin d ↦ s.points i.castSucc) :=
    linearIndependent_castSucc_of_unit_inner_neg_inv s.points hs.2
      (fun {i j} hij ↦ hs.inner_eq_neg_inv hij)
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine eq_top_iff.mpr ?_
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact Set.mem_range_self i.castSucc

end RegularUnitSimplexProps

section StandardSimplex

/-- Helper: `EuclideanSpace.zeroSumHyperplane (d + 1)` equals the orthogonal complement of the
all-ones vector in `EuclideanSpace ℝ (Fin (d + 1))`. -/
private theorem zeroSumHyperplane_eq_orthogonal_ones (d : ℕ) :
    EuclideanSpace.zeroSumHyperplane (d + 1) =
      (ℝ ∙ (WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))))ᗮ := by
  ext z
  rw [EuclideanSpace.mem_zeroSumHyperplane_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [PiLp.inner_apply]

/-- Helper: `Module.finrank ℝ (EuclideanSpace.zeroSumHyperplane (d + 1)) = d`. -/
private theorem finrank_zeroSumHyperplane (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace.zeroSumHyperplane (d + 1)) = d := by
  let ones : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))
  have hne : ones ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) h0
    simp [ones] at h0'
  rw [zeroSumHyperplane_eq_orthogonal_ones]
  have hadd := (ℝ ∙ ones).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hadd
  change Module.finrank ℝ (ℝ ∙ ones)ᗮ = d
  omega

/-- Canonical linear isometry equivalence between `EuclideanSpace.zeroSumHyperplane (d + 1)` and
`EuclideanSpace ℝ (Fin d)` via `stdOrthonormalBasis`. -/
private noncomputable def zeroSumHyperplaneEquiv (d : ℕ) :
    EuclideanSpace.zeroSumHyperplane (d + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ (EuclideanSpace.zeroSumHyperplane (d + 1))).reindex
    (finCongr (finrank_zeroSumHyperplane d))).repr

/-- Helper: any family `p : Fin (d + 1) → E` with unit norm and off-diagonal inner
products `-(d : ℝ)⁻¹` is affinely independent over `ℝ`. -/
private theorem affineIndependent_of_unit_inner_neg_inv {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin (d + 1) → E) (hunit : ∀ i, ‖p i‖ = 1)
    (hinner : ∀ {i j : Fin (d + 1)}, i ≠ j → ⟪p i, p j⟫_ℝ = -(d : ℝ)⁻¹) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff]
  intro t w hw_sum hw_vsub
  have hw_lin : ∑ i ∈ t, w i • p i = 0 := by
    simpa [t.weightedVSub_eq_linear_combination hw_sum] using hw_vsub
  have hsq : 0 = (1 + (d : ℝ)⁻¹) * ∑ i ∈ t, w i ^ 2 - (d : ℝ)⁻¹ * (∑ i ∈ t, w i) ^ 2 := by
    have hn : ‖∑ i ∈ t, w i • p i‖ ^ 2 = 0 := by rw [hw_lin, norm_zero, zero_pow two_ne_zero]
    rw [← real_inner_self_eq_norm_sq,
      inner_sum_smul_const_gram t p (-(d : ℝ)⁻¹) (fun i _ ↦ hunit i)
        (fun _ _ _ _ hij ↦ hinner hij)] at hn
    simp_rw [← sq] at hn
    linarith
  rw [hw_sum, zero_pow two_ne_zero, mul_zero, sub_zero] at hsq
  have hpos : (0 : ℝ) < 1 + (d : ℝ)⁻¹ := by positivity
  have hsum_zero : ∑ i ∈ t, w i ^ 2 = 0 :=
    (mul_eq_zero.mp hsq.symm).resolve_left hpos.ne'
  intro i hi
  have hwi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j)).mp hsum_zero i hi
  exact sq_eq_zero_iff.mp hwi

/-- Helper: scaled centered standard basis vector in `EuclideanSpace.zeroSumHyperplane (d + 1)`. -/
private noncomputable def stdSimplexVecH (d : ℕ) (i : Fin (d + 1)) :
    EuclideanSpace.zeroSumHyperplane (d + 1) :=
  ⟨Real.sqrt (((d : ℝ) + 1) / d) •
    (EuclideanSpace.single i (1 : ℝ) -
      ((d : ℝ) + 1)⁻¹ • WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))), by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    simp only [PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    change Real.sqrt (((d : ℝ) + 1) / d) * (1 - ((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹) = 0
    rw [mul_inv_cancel₀ hd1, sub_self, mul_zero]⟩

private theorem inner_stdSimplexVecH (d : ℕ) [NeZero d] (i j : Fin (d + 1)) :
    ⟪stdSimplexVecH d i, stdSimplexVecH d j⟫_ℝ = if i = j then 1 else -(d : ℝ)⁻¹ := by
  let ones : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc_sq : Real.sqrt (((d : ℝ) + 1) / d) ^ 2 = ((d : ℝ) + 1) / d :=
    Real.sq_sqrt (by positivity)
  have hones_sq : ⟪ones, ones⟫_ℝ = (d : ℝ) + 1 := by
    rw [PiLp.inner_apply]; simp [ones]
  have hones_s (k : Fin (d + 1)) : ⟪ones, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = 1 := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp [ones]
  have hs_ones (k : Fin (d + 1)) : ⟪EuclideanSpace.single k (1 : ℝ), ones⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp [ones]
  change ⟪(stdSimplexVecH d i : EuclideanSpace ℝ (Fin (d + 1))),
    (stdSimplexVecH d j : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = _
  dsimp [stdSimplexVecH]
  change ⟪Real.sqrt (((d : ℝ) + 1) / d) •
      (EuclideanSpace.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • ones),
    Real.sqrt (((d : ℝ) + 1) / d) •
      (EuclideanSpace.single j (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • ones)⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, hc_sq,
    inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hones_sq, hones_s, hs_ones, EuclideanSpace.inner_single_left]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  by_cases hij : i = j
  · subst hij
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial, mul_one]
    field_simp; ring
  · simp only [EuclideanSpace.single, PiLp.single_apply, conj_trivial, mul_one,
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    field_simp; ring

/-- Constructive canonical regular unit `(d + 1)`-simplex in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
obtained by projecting the scaled centered standard basis vectors of `ℝ^{d+1}` along the
isometry from `EuclideanSpace.zeroSumHyperplane (d + 1)` to `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def standardRegularUnitSimplex (d : ℕ) [NeZero d] :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  let pts : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ zeroSumHyperplaneEquiv d (stdSimplexVecH d i)
  have hinner_pts (i j : Fin (d + 1)) :
      ⟪pts i, pts j⟫_ℝ = if i = j then 1 else -(d : ℝ)⁻¹ := by
    dsimp [pts]; rw [(zeroSumHyperplaneEquiv d).inner_map_map, inner_stdSimplexVecH]
  have hunit (i : Fin (d + 1)) : ‖pts i‖ = 1 := by
    have hsq : ‖pts i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner_pts i i]; simp
    nlinarith [norm_nonneg (pts i)]
  ⟨pts, affineIndependent_of_unit_inner_neg_inv pts hunit (fun {i j} hij ↦ by
    rw [hinner_pts i j, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)])⟩

/-- `standardRegularUnitSimplex` is a regular unit simplex. -/
theorem isRegularUnitSimplex_standardRegularUnitSimplex (d : ℕ) [NeZero d] :
    IsRegularUnitSimplex (standardRegularUnitSimplex d) := by
  rw [← isRegularUnitSimplex_iff_equilateral_unit]
  have hinner (i j : Fin (d + 1)) :
      ⟪(standardRegularUnitSimplex d).points i, (standardRegularUnitSimplex d).points j⟫_ℝ =
        if i = j then 1 else -(d : ℝ)⁻¹ := by
    dsimp [standardRegularUnitSimplex]
    rw [(zeroSumHyperplaneEquiv d).inner_map_map, inner_stdSimplexVecH]
  have hpts_norm (i : Fin (d + 1)) : ‖(standardRegularUnitSimplex d).points i‖ = 1 := by
    have hsq : ‖(standardRegularUnitSimplex d).points i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner i i]; simp
    nlinarith [norm_nonneg ((standardRegularUnitSimplex d).points i)]
  refine ⟨⟨Real.sqrt (2 + 2 / (d : ℝ)), fun i j hij ↦ ?_⟩, hpts_norm⟩
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hpts_norm i, hpts_norm j,
    hinner i j, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
  congr 1; ring

/-- Every vertex of `standardRegularUnitSimplex d` has unit norm. -/
theorem norm_standardRegularUnitSimplex (d : ℕ) [NeZero d] (i : Fin (d + 1)) :
    ‖(standardRegularUnitSimplex d).points i‖ = 1 :=
  (isRegularUnitSimplex_standardRegularUnitSimplex d).norm_points i

/-- Distinct vertices of `standardRegularUnitSimplex d` have inner product `-(d : ℝ)⁻¹`. -/
theorem inner_standardRegularUnitSimplex (d : ℕ) [NeZero d] {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪(standardRegularUnitSimplex d).points i, (standardRegularUnitSimplex d).points j⟫_ℝ =
      -(d : ℝ)⁻¹ :=
  (isRegularUnitSimplex_standardRegularUnitSimplex d).inner_eq_neg_inv hij

/-- The vertices of `standardRegularUnitSimplex d` sum to `0`. -/
theorem sum_standardRegularUnitSimplex_eq_zero (d : ℕ) [NeZero d] :
    ∑ i, (standardRegularUnitSimplex d).points i = 0 :=
  (isRegularUnitSimplex_standardRegularUnitSimplex d).sum_points_eq_zero

end StandardSimplex

end RegularUnitSimplex

section LatticeAndGram

/-- Integer linear combination `∑ i, (z i : ℝ) • p i` of points `p : Fin (d + 1) → ℝ^d`. -/
def simplexLatticeVec {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (z : Fin (d + 1) → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, (z i : ℝ) • p i

/-- Definitional expansion of `simplexLatticeVec`. -/
theorem simplexLatticeVec_def {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (z : Fin (d + 1) → ℤ) :
    simplexLatticeVec p z = ∑ i, (z i : ℝ) • p i := by
  rfl

/-- Inner product of two real linear combinations of the vertices of a regular unit `d`-simplex
(`d ≥ 1`) when the first coefficient vector sums to `0`. -/
theorem inner_sum_smul_regularUnitSimplex {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {u v : Fin (d + 1) → ℝ} (hu : ∑ i, u i = 0) :
    ⟪∑ i, u i • s.points i, ∑ j, v j • s.points j⟫_ℝ =
      ((d + 1 : ℝ) / d) * ∑ i, u i * v i := by
  rw [inner_sum_smul_const_gram Finset.univ s.points (-(d : ℝ)⁻¹) (fun i _ ↦ hs.2 i)
    (fun _ _ _ _ hij ↦ hs.inner_eq_neg_inv hij), hu, mul_zero, zero_mul, add_zero]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcoef : 1 - -(d : ℝ)⁻¹ = (d + 1 : ℝ) / d := by
    field_simp
    ring
  rw [hcoef]

/-- Squared Euclidean norm of a zero-sum `A_d` lattice vector in a regular unit `d`-simplex
(`d ≥ 1`). -/
theorem norm_sq_simplexLatticeVec {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {z : Fin (d + 1) → ℤ} (hz : ∑ i, z i = 0) :
    ‖simplexLatticeVec s.points z‖ ^ 2 = (1 + (d : ℝ)⁻¹) * ∑ i, (z i : ℝ) ^ 2 := by
  have hzR : ∑ i, (z i : ℝ) = 0 := by exact_mod_cast hz
  rw [simplexLatticeVec_def, ← real_inner_self_eq_norm_sq,
    inner_sum_smul_regularUnitSimplex hs hzR]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcoef : ((d : ℝ) + 1) / d = 1 + (d : ℝ)⁻¹ := by field_simp
  rw [hcoef]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (sq (z i : ℝ)).symm

/-- Any nonzero integer tuple `z : Fin n → ℤ` summing to `0` satisfies `∑ i, z i ^ 2 ≥ 2`. -/
theorem two_le_sum_sq_of_sum_eq_zero {n : ℕ} {z : Fin n → ℤ} (hz : ∑ i, z i = 0)
    (hz0 : z ≠ 0) : (2 : ℤ) ≤ ∑ i, z i ^ 2 := by
  have hpos : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz0
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (z i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr hi₀⟩
  have heven : 2 ∣ ∑ i, z i ^ 2 := by
    have hdiff : ∑ i, (z i ^ 2 - z i) = ∑ i, z i ^ 2 := by
      rw [Finset.sum_sub_distrib, hz, sub_zero]
    rw [← hdiff]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2 * k ^ 2 - k, ?_⟩; rw [hk]; ring
    · refine ⟨2 * k ^ 2 + k, ?_⟩; rw [hk]; ring
  obtain ⟨m, hm⟩ := heven
  omega

/-- Every nonzero zero-sum `A_d` lattice vector has squared norm at least `2 + 2 / d`. -/
theorem two_add_two_div_le_norm_sq_simplexLatticeVec {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {z : Fin (d + 1) → ℤ} (hz : ∑ i, z i = 0) (hz0 : z ≠ 0) :
    2 + 2 / (d : ℝ) ≤ ‖simplexLatticeVec s.points z‖ ^ 2 := by
  rw [norm_sq_simplexLatticeVec hs hz]
  have h2 : (2 : ℝ) ≤ ∑ i, (z i : ℝ) ^ 2 := by
    exact_mod_cast two_le_sum_sq_of_sum_eq_zero hz hz0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  calc 2 + 2 / (d : ℝ) = (1 + (d : ℝ)⁻¹) * 2 := by ring
    _ ≤ (1 + (d : ℝ)⁻¹) * ∑ i, (z i : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Every nonzero zero-sum `A_d` lattice vector has norm strictly greater than `1`. -/
theorem one_lt_norm_simplexLatticeVec {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {z : Fin (d + 1) → ℤ} (hz : ∑ i, z i = 0) (hz0 : z ≠ 0) :
    1 < ‖simplexLatticeVec s.points z‖ := by
  have hge := two_add_two_div_le_norm_sq_simplexLatticeVec hs hz hz0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsq : 1 < ‖simplexLatticeVec s.points z‖ ^ 2 := by linarith [div_pos zero_lt_two hd_pos]
  nlinarith [norm_nonneg (simplexLatticeVec s.points z)]

/-- Gram matrix of a family of zero-sum `A_d` lattice vectors factors as `(d + 1) / d` times an
integer dot-product matrix. -/
theorem gram_simplexLatticeVec_eq {d m : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (z : Fin m → Fin (d + 1) → ℤ) (hz : ∀ a, ∑ i, z a i = 0) :
    Matrix.gram ℝ (fun a ↦ simplexLatticeVec s.points (z a)) =
      ((d + 1 : ℝ) / d) • (Matrix.of (fun a b ↦ ∑ i, (z a i : ℤ) * z b i)).map ((↑) : ℤ → ℝ) := by
  ext a b
  simp only [Matrix.gram_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, simplexLatticeVec_def]
  have hza : ∑ i, (z a i : ℝ) = 0 := by exact_mod_cast hz a
  exact inner_sum_smul_regularUnitSimplex hs hza

/-- The Gram determinant of a linearly independent family of `m` zero-sum `A_d` lattice vectors is
at least `((d + 1 : ℝ) / d) ^ m`. -/
theorem pow_le_det_gram_simplexLatticeVec {d m : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (z : Fin m → Fin (d + 1) → ℤ) (hz : ∀ a, ∑ i, z a i = 0)
    (hli : LinearIndependent ℝ (fun a ↦ simplexLatticeVec s.points (z a))) :
    ((d + 1 : ℝ) / d) ^ m ≤ (Matrix.gram ℝ (fun a ↦ simplexLatticeVec s.points (z a))).det := by
  let v := fun a ↦ simplexLatticeVec s.points (z a)
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun a b ↦ ∑ i, (z a i : ℤ) * z b i)
  have hgram : Matrix.gram ℝ v = ((d + 1 : ℝ) / d) • M.map ((↑) : ℤ → ℝ) :=
    gram_simplexLatticeVec_eq hs z hz
  have hdet_eq : (Matrix.gram ℝ v).det = ((d + 1 : ℝ) / d) ^ m * (M.det : ℝ) := by
    rw [hgram, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact ((Int.castRingHom ℝ).map_det M).symm
  have hdet_pos : 0 < (Matrix.gram ℝ v).det :=
    lt_of_le_of_ne (Matrix.posSemidef_gram ℝ v).det_nonneg
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli).symm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hpow_pos : 0 < ((d + 1 : ℝ) / d) ^ m := by positivity
  rw [hdet_eq] at hdet_pos
  have hM_real : (0 : ℝ) < (M.det : ℝ) := pos_of_mul_pos_right hdet_pos hpow_pos.le
  have hM_int : (0 : ℤ) < M.det := by exact_mod_cast hM_real
  have hM_ge : (1 : ℝ) ≤ (M.det : ℝ) := by exact_mod_cast hM_int
  rw [hdet_eq]
  exact le_mul_of_one_le_right hpow_pos.le hM_ge

/-- The Gram determinant of a nonempty (`1 ≤ m`) linearly independent family of zero-sum `A_d`
lattice vectors is strictly greater than `1`. -/
theorem one_lt_det_gram_simplexLatticeVec {d m : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (z : Fin m → Fin (d + 1) → ℤ) (hz : ∀ a, ∑ i, z a i = 0)
    (hli : LinearIndependent ℝ (fun a ↦ simplexLatticeVec s.points (z a))) (hm : 1 ≤ m) :
    1 < (Matrix.gram ℝ (fun a ↦ simplexLatticeVec s.points (z a))).det := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hbase : 1 < (d + 1 : ℝ) / d := by
    rw [one_lt_div hd_pos]
    linarith
  have hpow : 1 < ((d + 1 : ℝ) / d) ^ m := one_lt_pow₀ hbase (by omega)
  exact hpow.trans_le (pow_le_det_gram_simplexLatticeVec hs z hz hli)

/-- For `d` linearly independent zero-sum `A_d` lattice vectors in `EuclideanSpace ℝ (Fin d)`,
their determinant in the standard orthonormal basis has norm strictly greater than `1`. -/
theorem one_lt_norm_det_simplexLatticeVec {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (z : Fin d → Fin (d + 1) → ℤ) (hz : ∀ a, ∑ i, z a i = 0)
    (hli : LinearIndependent ℝ (fun a ↦ simplexLatticeVec s.points (z a))) :
    1 < ‖(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det
      (fun a ↦ simplexLatticeVec s.points (z a))‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let v := fun a ↦ simplexLatticeVec s.points (z a)
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hdet : 1 < (Matrix.gram ℝ v).det := one_lt_det_gram_simplexLatticeVec hs z hz hli hd
  rw [b.det_gram_eq_norm_det_sq v] at hdet
  exact (one_lt_sq_iff₀ (norm_nonneg (b.toBasis.det v))).mp hdet

/-- By Hadamard's inequality, any `d` linearly independent zero-sum `A_d` lattice vectors satisfy
`1 < ∏ a, ‖v a‖`. -/
theorem one_lt_prod_norm_simplexLatticeVec {d : ℕ} [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (z : Fin d → Fin (d + 1) → ℤ) (hz : ∀ a, ∑ i, z a i = 0)
    (hli : LinearIndependent ℝ (fun a ↦ simplexLatticeVec s.points (z a))) :
    1 < ∏ a, ‖simplexLatticeVec s.points (z a)‖ := by
  have hdet := one_lt_norm_det_simplexLatticeVec hs z hz hli
  have hhad := (EuclideanSpace.basisFun (Fin d) ℝ).norm_det_le_prod_norm
    (fun a ↦ simplexLatticeVec s.points (z a))
  exact hdet.trans_le hhad

end LatticeAndGram

end Papers.arxiv_2601_18789
