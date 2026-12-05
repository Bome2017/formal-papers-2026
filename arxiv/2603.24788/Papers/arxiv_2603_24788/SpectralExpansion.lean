module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.CosetStructure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.Card

/-!
# Spectral Expansion of the Coset Bipartite Graph and Expander Distance Bound

This module formalizes Section 3 (Equations (11), (12), and (13), and Proposition 3.3) together
with the bipartite Tanner expander-code minimum distance bound of Swastik Kopparty and Itzhak Tamo,
*Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Normalized bi-adjacency operator and $\sigma_2(T)$** (Sections 3 & 3.1): `biAdjMatrix`,
  `normBiAdjOp`, `secondSingularValue`, and the random-walk averaging identity
  `adjoint_normBiAdjOp_mul_apply` (Equation (11)).
- **Convolution operator and eigenvalue characterization** (Section 3.2):
  `walkOp_apply_coset` (Equation (12)) and
  `secondSingularValue_normBiAdjOp_eq` (Equation (13)).
- **Character-sum expansion bound** (Section 3.3, Proposition 3.3):
  `maxCharSumUnits` and `secondSingularValue_le_general_bound`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### Sections 3 & 3.1: Bi-Adjacency Operator, $\sigma_2(T)$, and Averaging Walk -/

section BiAdjacencyOperator

/-- Rectangular bi-adjacency matrix of the coset bipartite graph `B(G, H)` on left cosets
`RightCosetSpace G` and right cosets `RightCosetSpace H`, with `(u, z)`-entry `|u ∩ z|`. -/
noncomputable def biAdjMatrix {A : Type*} [Group A] [Fintype A] (G H : Subgroup A) :
    Matrix (RightCosetSpace G) (RightCosetSpace H) ℝ := by
  classical
  exact Matrix.of fun u z ↦
    ((Finset.univ.filter fun φ : A ↦
      Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
      Quotient.mk (QuotientGroup.rightRel H) φ = z).card : ℝ)

/-- Entrywise defining formula for `biAdjMatrix`. -/
theorem biAdjMatrix_def {A : Type*} [Group A] [Fintype A] (G H : Subgroup A) :
    biAdjMatrix G H = by
      classical
      exact Matrix.of fun u z ↦
        ((Finset.univ.filter fun φ : A ↦
          Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
          Quotient.mk (QuotientGroup.rightRel H) φ = z).card : ℝ) := (rfl)

/-- Pointwise evaluation of `biAdjMatrix G H u z`. -/
theorem biAdjMatrix_apply {A : Type*} [Group A] [Fintype A] (G H : Subgroup A)
    (u : RightCosetSpace G) (z : RightCosetSpace H) :
    biAdjMatrix G H u z = by
      classical
      exact ((Finset.univ.filter fun φ : A ↦
        Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) φ = z).card : ℝ) := (rfl)

/-- When `Disjoint G H`, `biAdjMatrix G H` is the 0/1 bi-adjacency matrix of `cosetGraph G H`. -/
theorem biAdjMatrix_eq_ite_adj_of_disjoint {A : Type*} [Group A] [Fintype A]
    {G H : Subgroup A} (hGH : Disjoint G H) [DecidableRel (cosetGraph G H).Adj]
    (u : RightCosetSpace G) (z : RightCosetSpace H) :
    biAdjMatrix G H u z =
      if (cosetGraph G H).Adj (Sum.inl u) (Sum.inr z) then 1 else 0 := by
  classical
  rw [biAdjMatrix_apply]
  by_cases hadj : (cosetGraph G H).Adj (Sum.inl u) (Sum.inr z)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    obtain ⟨φ, hu, hz⟩ := (cosetGraph_adj_inl_inr G H u z).mp hadj
    have hcard1 : (Finset.univ.filter fun ψ : A ↦
        Quotient.mk (QuotientGroup.rightRel G) ψ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) ψ = z).card = 1 := by
      rw [← hu, ← hz, Finset.card_eq_one]
      refine ⟨φ, ?_⟩; ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hG, hH⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
      have hG' : φ * ψ⁻¹ ∈ G := (QuotientGroup.rightRel_apply).mp (Quotient.exact hG)
      have hH' : φ * ψ⁻¹ ∈ H := (QuotientGroup.rightRel_apply).mp (Quotient.exact hH)
      exact (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hGH hG' hH')).symm
    simp [hcard1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
    have hemp : (Finset.univ.filter fun ψ : A ↦
        Quotient.mk (QuotientGroup.rightRel G) ψ = u ∧
        Quotient.mk (QuotientGroup.rightRel H) ψ = z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ψ _ hψ
      exact hadj ((cosetGraph_adj_inl_inr G H u z).mpr ⟨ψ, hψ⟩)
    simp [hemp]

/-- Normalized bi-adjacency operator `T = (|G| * |H|)^(-1/2) * B : ℓ₂(A/H) → ℓ₂(A/G)`
(Section 3). -/
noncomputable def normBiAdjOp {A : Type*} [Group A] [Fintype A] (G H : Subgroup A)
    [Fintype (RightCosetSpace H)] [Fintype G] [Fintype H] :
    EuclideanSpace ℝ (RightCosetSpace H) →ₗ[ℝ] EuclideanSpace ℝ (RightCosetSpace G) := by
  classical
  exact ((Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)))⁻¹) •
    (biAdjMatrix G H).toEuclideanLin

/-- Defining formula for `normBiAdjOp`. -/
theorem normBiAdjOp_def {A : Type*} [Group A] [Fintype A] (G H : Subgroup A)
    [Fintype (RightCosetSpace H)] [Fintype G] [Fintype H] :
    normBiAdjOp G H = by
      classical
      exact ((Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)))⁻¹) •
        (biAdjMatrix G H).toEuclideanLin := (rfl)

/-- Pointwise evaluation of `normBiAdjOp G H`. -/
@[simp]
theorem normBiAdjOp_apply {A : Type*} [Group A] [Fintype A] (G H : Subgroup A)
    [Fintype (RightCosetSpace H)] [Fintype G] [Fintype H]
    (f : EuclideanSpace ℝ (RightCosetSpace H)) (u : RightCosetSpace G) :
    normBiAdjOp G H f u =
      (Real.sqrt ((Fintype.card G : ℝ) * (Fintype.card H : ℝ)))⁻¹ *
        ∑ z : RightCosetSpace H, biAdjMatrix G H u z * f z := by
  classical
  rw [normBiAdjOp_def, LinearMap.smul_apply, Matrix.toLpLin_apply,
    PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, Matrix.mulVec, dotProduct]

/-- Second largest singular value `σ₂(T) = sup_{f ⊥ 1, ‖f‖ = 1} ‖T f‖` of a linear operator
`T : ℓ₂(κ) → ℓ₂(ι)` (Equation (5) of Section 3). -/
noncomputable def secondSingularValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  if 2 ≤ Fintype.card κ then
    sSup { r : ℝ | ∃ f : EuclideanSpace ℝ κ, (∑ k, f k = 0) ∧ ‖f‖ = 1 ∧ r = ‖T f‖ }
  else 0

/-- Defining formula for `secondSingularValue`. -/
theorem secondSingularValue_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) :
    secondSingularValue T =
      if 2 ≤ Fintype.card κ then
        sSup { r : ℝ | ∃ f : EuclideanSpace ℝ κ, (∑ k, f k = 0) ∧ ‖f‖ = 1 ∧ r = ‖T f‖ }
      else 0 := (rfl)

private lemma exists_orth_unit_vec {κ : Type*} [Fintype κ] (hκ : 2 ≤ Fintype.card κ) :
    ∃ f : EuclideanSpace ℝ κ, (∑ k, f k = 0) ∧ ‖f‖ = 1 := by
  classical
  have hnt : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k₁, k₂, hne⟩ := exists_pair_ne κ
  let v : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun k ↦ if k = k₁ then (1 : ℝ) else if k = k₂ then -1 else 0
  have hv_sum : ∑ k : κ, v k = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset κ))]
    · simp [v, hne, hne.symm]
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [v, hk.1, hk.2]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hk1 : v k₁ = 0 := congrFun (congrArg WithLp.ofLp h0) k₁; simp [v] at hk1
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp_rw [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

private lemma singularSet_bddAbove {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) :
    BddAbove { r : ℝ | ∃ f : EuclideanSpace ℝ κ, (∑ k, f k = 0) ∧ ‖f‖ = 1 ∧ r = ‖T f‖ } := by
  refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨f, _, hf1, rfl⟩
  calc ‖T f‖ = ‖T.toContinuousLinearMap f‖ := rfl
    _ ≤ ‖T.toContinuousLinearMap‖ * ‖f‖ := T.toContinuousLinearMap.le_opNorm f
    _ = ‖T.toContinuousLinearMap‖ := by rw [hf1, mul_one]

/-- `secondSingularValue T` is always nonnegative. -/
theorem secondSingularValue_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) :
    0 ≤ secondSingularValue T := by
  rw [secondSingularValue_def]
  split_ifs with hκ
  · obtain ⟨f, hf0, hf1⟩ := exists_orth_unit_vec hκ
    exact le_trans (norm_nonneg (T f)) (le_csSup (singularSet_bddAbove T) ⟨f, hf0, hf1, rfl⟩)
  · exact le_refl 0

/-- For any `f` orthogonal to `1` (`∑ k, f k = 0`), `‖T f‖ ≤ secondSingularValue T * ‖f‖`. -/
theorem norm_apply_le_secondSingularValue_mul_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ κ}
    (hf : ∑ k, f k = 0) :
    ‖T f‖ ≤ secondSingularValue T * ‖f‖ := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hκ : 2 ≤ Fintype.card κ := by
      by_contra hlt
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      by_cases hemp : IsEmpty κ
      · exact hf0 (by ext k; exact hemp.elim k)
      · obtain ⟨k₀⟩ := not_isEmpty_iff.mp hemp
        have hsum : ∑ k, f k = f k₀ := Finset.sum_eq_single k₀
          (fun k _ hk ↦ absurd (Subsingleton.elim k k₀) hk)
          (fun h ↦ absurd (Finset.mem_univ k₀) h)
        rw [hsum] at hf; exact hf0 (by ext k; rw [Subsingleton.elim k k₀]; exact hf)
    let g : EuclideanSpace ℝ κ := ‖f‖⁻¹ • f
    have hg0 : ∑ k, g k = 0 := by
      simp_rw [g, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf, mul_zero]
    have hg1 : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfn.ne']
    have hle : ‖T g‖ ≤ secondSingularValue T := by
      rw [secondSingularValue_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]
      exact le_csSup (singularSet_bddAbove T) ⟨g, hg0, hg1, rfl⟩
    have hTf : ‖T f‖ = ‖f‖ * ‖T g‖ := by
      have hfg : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne']
      conv_lhs => rw [hfg, map_smul, norm_smul, Real.norm_eq_abs, abs_norm]
    rw [hTf, mul_comm]; exact mul_le_mul_of_nonneg_right hle hfn.le

/-- Quadratic form bound on `1^⊥`: `@inner ℝ _ _ f (T.adjoint (T f)) ≤ σ₂(T)^2 * ‖f‖^2`. -/
theorem inner_adjoint_self_le_secondSingularValue_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ κ}
    (hf : ∑ k, f k = 0) :
    @inner ℝ _ _ f (T.adjoint (T f)) ≤ secondSingularValue T ^ 2 * ‖f‖ ^ 2 := by
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  calc ‖T f‖ ^ 2 ≤ (secondSingularValue T * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_secondSingularValue_mul_norm T hf) 2
    _ = secondSingularValue T ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2

/-- Row sum of `biAdjMatrix G H` weighted by `f` over `RightCosetSpace H`. -/
theorem sum_biAdjMatrix_right {A : Type*} [Group A] [Fintype A]
    (G H : Subgroup A) [Fintype (RightCosetSpace H)]
    (f : RightCosetSpace H → ℝ) (u : RightCosetSpace G) :
    ∑ z : RightCosetSpace H, biAdjMatrix G H u z * f z = by
      classical
      exact ∑ φ ∈ Finset.univ.filter (fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel G) φ = u),
        f (Quotient.mk (QuotientGroup.rightRel H) φ) := by
  classical
  have hfiber :
      (Finset.univ.filter fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel G) φ = u).sum
        (fun φ ↦ f (Quotient.mk (QuotientGroup.rightRel H) φ)) =
      ∑ z : RightCosetSpace H,
        ((Finset.univ.filter fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel G) φ = u).filter
          (fun φ ↦ Quotient.mk (QuotientGroup.rightRel H) φ = z)).sum
          (fun φ ↦ f (Quotient.mk (QuotientGroup.rightRel H) φ)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext φ; simp
    · intro z₁ _ z₂ _ hne
      exact Finset.disjoint_filter.mpr fun φ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hfiber]; refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [biAdjMatrix_apply]
  have hcongr :
      ((Finset.univ.filter fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel G) φ = u).filter
        (fun φ ↦ Quotient.mk (QuotientGroup.rightRel H) φ = z)).sum
        (fun φ ↦ f (Quotient.mk (QuotientGroup.rightRel H) φ)) =
      ((Finset.univ.filter fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel G) φ = u).filter
        (fun φ ↦ Quotient.mk (QuotientGroup.rightRel H) φ = z)).sum (fun _ ↦ f z) :=
    Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  have hset : (Finset.univ.filter fun φ : A ↦
      Quotient.mk (QuotientGroup.rightRel G) φ = u ∧
      Quotient.mk (QuotientGroup.rightRel H) φ = z) =
    (Finset.univ.filter fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel G) φ = u).filter
      (fun φ ↦ Quotient.mk (QuotientGroup.rightRel H) φ = z) := by ext φ; simp
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hset]

/-- Column sum of `biAdjMatrix G H` weighted by `y` over `RightCosetSpace G`. -/
theorem sum_biAdjMatrix_left {A : Type*} [Group A] [Fintype A]
    (G H : Subgroup A) [Fintype (RightCosetSpace G)]
    (y : RightCosetSpace G → ℝ) (z : RightCosetSpace H) :
    ∑ u : RightCosetSpace G, biAdjMatrix G H u z * y u = by
      classical
      exact ∑ φ ∈ Finset.univ.filter (fun φ : A ↦ Quotient.mk (QuotientGroup.rightRel H) φ = z),
        y (Quotient.mk (QuotientGroup.rightRel G) φ) := by
  classical
  have hswap : ∀ u, biAdjMatrix G H u z = biAdjMatrix H G z u := fun u ↦ by
    rw [biAdjMatrix_apply, biAdjMatrix_apply]; congr 2; ext φ; simp [and_comm]
  simp_rw [hswap]; exact sum_biAdjMatrix_right H G y z

/-- Fiber sum over elements in the right coset `K j`. -/
theorem sum_rightCoset_fiber {A : Type*} [Group A] [Fintype A]
    (K : Subgroup A) [Fintype K] [DecidableEq (RightCosetSpace K)]
    (j : A) (Φ : A → ℝ) :
    ∑ φ ∈ Finset.univ.filter (fun φ : A ↦
      Quotient.mk (QuotientGroup.rightRel K) φ = Quotient.mk (QuotientGroup.rightRel K) j),
      Φ φ = ∑ k : K, Φ (k.1 * j) := by
  classical
  refine (Finset.sum_bij (fun (k : K) _ ↦ k.1 * j) (fun k _ ↦ ?_)
    (fun k₁ _ k₂ _ h ↦ Subtype.ext (mul_right_cancel h))
    (fun φ hφ ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine Quotient.sound ?_; change QuotientGroup.rightRel K (k.1 * j) j
    rw [QuotientGroup.rightRel_apply, show j * (k.1 * j)⁻¹ = k.1⁻¹ by group]
    exact K.inv_mem k.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    have hrel : QuotientGroup.rightRel K φ j := Quotient.exact hφ
    rw [QuotientGroup.rightRel_apply] at hrel
    refine ⟨⟨φ * j⁻¹, by rw [show φ * j⁻¹ = (j * φ⁻¹)⁻¹ by group]; exact K.inv_mem hrel⟩,
      Finset.mem_univ _, inv_mul_cancel_right φ j⟩

/-- Equation (11) (Section 3.1): the two-step walk operator `T^* T`
acts on `f : ℓ₂(A/H)` by averaging over `g ∈ G` and `h ∈ H`:
`((T^* T) f)(H j) = (|G| * |H|)⁻¹ * ∑ g : G, ∑ h : H, f (H (g * h * j))`. -/
theorem adjoint_normBiAdjOp_mul_apply {A : Type*} [Group A] [Fintype A]
    (G H : Subgroup A) [Fintype (RightCosetSpace G)] [Fintype (RightCosetSpace H)]
    [Fintype G] [Fintype H]
    (f : EuclideanSpace ℝ (RightCosetSpace H)) (j : A) :
    ((normBiAdjOp G H).adjoint (normBiAdjOp G H f))
        (Quotient.mk (QuotientGroup.rightRel H) j) =
      ((Fintype.card G : ℝ) * (Fintype.card H : ℝ))⁻¹ *
        ∑ g : G, ∑ h : H,
          f (Quotient.mk (QuotientGroup.rightRel H) (g.1 * h.1 * j)) := by
  classical
  have hadj_mat : (biAdjMatrix G H).toEuclideanLin.adjoint =
      (biAdjMatrix G H).transpose.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcard_pos : 0 ≤ (Fintype.card G : ℝ) * (Fintype.card H : ℝ) := by positivity
  rw [normBiAdjOp_def, map_smulₛₗ, RCLike.conj_to_real,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt hcard_pos, hadj_mat,
    PiLp.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct]
  rw [sum_biAdjMatrix_left, sum_rightCoset_fiber]
  simp_rw [sum_biAdjMatrix_right, sum_rightCoset_fiber, mul_assoc]
  rw [Finset.sum_comm]

end BiAdjacencyOperator

/-! ### Sections 3.2 & 3.3: Convolution Operator, Eigenvalues, and Proposition 3.3 -/

section ConvolutionAndGeneralBound

variable {F : Type*} [Field F]

/-- Equation (12): under `cosetRightEquivAdditiveClosure`, `T^* T` acts
on `f : S → ℝ` by `(T^* T f)(s) = (|U| * |V|)⁻¹ * ∑ u : U, ∑ v : V, f (s + v⁻¹ * u)`. -/
theorem walkOp_apply_coset (U : AddSubgroup F) (V : Subgroup Fˣ)
    [Fintype (generatedAffineSubgroup U V)]
    [Fintype (RightCosetSpace (translationSubgroupIn U V))]
    [Fintype (RightCosetSpace (scalingSubgroupIn U V))]
    [Fintype (translationSubgroupIn U V)] [Fintype (scalingSubgroupIn U V)]
    [Fintype U] [Fintype V]
    (f : additiveClosure U V → ℝ) (s : additiveClosure U V) :
    let e := cosetRightEquivAdditiveClosure U V
    let f_vec : EuclideanSpace ℝ (RightCosetSpace (scalingSubgroupIn U V)) :=
      WithLp.toLp 2 (fun z ↦ f (e z))
    let T := normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)
    ((T.adjoint (T f_vec)) (e.symm s)) =
      ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ *
        ∑ u : U, ∑ v : V,
          f ⟨s.1 + ((v.1⁻¹ : Fˣ) : F) * u.1,
            (additiveClosure U V).add_mem s.2
              (mul_mem_additiveClosure_of_mem (V.inv_mem v.2) u.2)⟩ := by
  intro e f_vec T
  rw [cosetRightEquivAdditiveClosure_symm_apply, adjoint_normBiAdjOp_mul_apply]
  have hcardG : Fintype.card (translationSubgroupIn U V) = Fintype.card U :=
    (Fintype.card_congr (translationSubgroupInEquiv U V)).symm
  have hcardH : Fintype.card (scalingSubgroupIn U V) = Fintype.card V :=
    (Fintype.card_congr (scalingSubgroupInEquiv U V)).symm
  rw [hcardG, hcardH]
  congr 1
  rw [← Fintype.sum_equiv (translationSubgroupInEquiv U V) _
    (fun g ↦ ∑ h : scalingSubgroupIn U V,
      f_vec (Quotient.mk (QuotientGroup.rightRel (scalingSubgroupIn U V))
        (g.1 * h.1 * ⟨affineMap s.1 1, translation_mem_generatedAffineSubgroup s.2⟩)))
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Fintype.sum_equiv (scalingSubgroupInEquiv U V) _
    (fun h ↦ f_vec (Quotient.mk (QuotientGroup.rightRel (scalingSubgroupIn U V))
      ((translationSubgroupInEquiv U V u).1 * h.1 *
        ⟨affineMap s.1 1, translation_mem_generatedAffineSubgroup s.2⟩)))
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [f_vec, WithLp.ofLp_toLp, e]
  rw [cosetRightEquivAdditiveClosure_walk_step]

private lemma sum_fieldAddChar_eq_ite_zero [Fintype F] [Algebra (ZMod (ringChar F)) F]
    [DecidableEq F] (x : F) :
    ∑ a : F, fieldAddChar a x = if x = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp
  · have hp : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F hx
    let ψ : AddChar F ℂ :=
      (AddChar.FiniteField.stdAddChar F).compAddMonoidHom (AddMonoidHom.mulRight x)
    have hψ_ne : ψ ≠ 1 := by
      intro h1
      have hb1 : ψ b = 1 := DFunLike.congr_fun h1 b
      dsimp only [ψ, AddChar.compAddMonoidHom_apply, AddMonoidHom.mulRight_apply] at hb1
      rw [AddChar.FiniteField.stdAddChar_apply, mul_comm b x] at hb1
      exact hb (ZMod.injective_stdAddChar (hb1.trans (AddChar.map_zero_eq_one _).symm))
    simpa [ψ] using AddChar.sum_eq_zero_of_ne_one hψ_ne

private lemma fourier_inversion_on_subgroup [Fintype F] [Algebra (ZMod (ringChar F)) F]
    (S : AddSubgroup F) [Fintype S] (f : S → ℂ) (s₀ : S) :
    (Fintype.card F : ℂ) * f s₀ =
      ∑ a : F, (∑ s : S, f s * star (fieldAddChar a s.1)) * fieldAddChar a s₀.1 := by
  classical
  symm
  calc ∑ a : F, (∑ s : S, f s * star (fieldAddChar a s.1)) * fieldAddChar a s₀.1
      = ∑ a : F, ∑ s : S, f s * (star (fieldAddChar a s.1) * fieldAddChar a s₀.1) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s : S, f s * ∑ a : F, fieldAddChar a (s₀.1 - s.1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, fieldAddChar_neg_eq_star]
        ring
    _ = ∑ s : S, f s * if s = s₀ then (Fintype.card F : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sum_fieldAddChar_eq_ite_zero]
        by_cases hss : s = s₀
        · subst hss; simp
        · have hne : s₀.1 - s.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hss (Subtype.ext h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hss]
    _ = (Fintype.card F : ℂ) * f s₀ := by
        rw [Finset.sum_eq_single s₀]
        · simp [mul_comm]
        · intro s _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ s₀) h

private lemma walkEigenvalue_eq_of_sub_mem_traceDual [Algebra (ZMod (ringChar F)) F]
    (U : AddSubgroup F) (V : Subgroup Fˣ) [Fintype V] {a b : F}
    (hsub : b - a ∈ traceDual (additiveClosure U V : Set F)) :
    walkEigenvalue U V b = walkEigenvalue U V a := by
  classical
  rw [walkEigenvalue_def, walkEigenvalue_def]
  congr 3; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_traceDual_iff]
  refine ⟨fun hb u hu ↦ ?_, fun ha u hu ↦ ?_⟩
  · have hmem : ((v.1⁻¹ : Fˣ) : F) * u ∈ (additiveClosure U V : Set F) :=
      mul_mem_additiveClosure_of_mem (V.inv_mem v.2) hu
    have htr0 := mem_traceDual_iff.mp hsub _ hmem
    have hid : (((v.1⁻¹ : Fˣ) : F) * a) * u =
        (((v.1⁻¹ : Fˣ) : F) * b) * u - (b - a) * (((v.1⁻¹ : Fˣ) : F) * u) := by ring
    rw [hid, map_sub, hb u hu, htr0, sub_zero]
  · have hmem : ((v.1⁻¹ : Fˣ) : F) * u ∈ (additiveClosure U V : Set F) :=
      mul_mem_additiveClosure_of_mem (V.inv_mem v.2) hu
    have htr0 := mem_traceDual_iff.mp hsub _ hmem
    have hid : (((v.1⁻¹ : Fˣ) : F) * b) * u =
        (((v.1⁻¹ : Fˣ) : F) * a) * u + (b - a) * (((v.1⁻¹ : Fˣ) : F) * u) := by ring
    rw [hid, map_add, ha u hu, htr0, add_zero]

private lemma re_natCast_mul_complex (n : ℕ) (z : ℂ) :
    ((n : ℂ) * z).re = (n : ℝ) * z.re := by
  have hn : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  rw [hn, Complex.re_ofReal_mul]

private lemma walkOpC_quad_le_sSup [Finite F] [Algebra (ZMod (ringChar F)) F]
    (U : AddSubgroup F) (V : Subgroup Fˣ) [Fintype U] [Fintype V]
    [Fintype (additiveClosure U V)]
    {f : additiveClosure U V → ℂ} (hf0 : ∑ s : additiveClosure U V, f s = 0) :
    (∑ s : additiveClosure U V, star (f s) * walkOpC U V f s).re ≤
      sSup { r : ℝ | ∃ a ∉ traceDual (additiveClosure U V : Set F), r = walkEigenvalue U V a } *
        ∑ s : additiveClosure U V, ‖f s‖ ^ 2 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  let S := additiveClosure U V
  let cosetA : F → Finset F := fun a ↦ Finset.univ.filter fun b : F ↦ b - a ∈ traceDual (S : Set F)
  let c : F → ℂ := fun a ↦ ∑ s : S, f s * star (fieldAddChar a s.1)
  have hc_zero : ∀ a ∈ traceDual (S : Set F), c a = 0 := by
    intro a ha
    have hall := (fieldAddChar_eq_one_on_iff_mem_traceDual S a).mpr ha
    dsimp only [c]; simp_rw [hall _ (Subtype.prop _), star_one, mul_one]; exact hf0
  have hbdd : BddAbove { r : ℝ | ∃ a ∉ traceDual (S : Set F), r = walkEigenvalue U V a } :=
    ⟨1, by rintro _ ⟨a, _, rfl⟩; exact walkEigenvalue_le_one U V a⟩
  let lamMax := sSup { r : ℝ | ∃ a ∉ traceDual (S : Set F), r = walkEigenvalue U V a }
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hf_exp : ∀ s : S, (Fintype.card F : ℂ) * f s = ∑ a : F, c a * fieldAddChar a s.1 :=
    fourier_inversion_on_subgroup S f
  have hWf_exp : ∀ s : S,
      (Fintype.card F : ℂ) * walkOpC U V f s =
        ∑ b : F, c b * (walkEigenvalue U V b : ℂ) * fieldAddChar b s.1 := by
    intro s
    have hlin : walkOpC U V (fun t ↦ ∑ b : F, c b * fieldAddChar b t.1) s =
        ∑ b : F, c b * walkOpC U V (fun t ↦ fieldAddChar b t.1) s := by
      simp only [walkOpC_def]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset F))]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [← Finset.mul_sum]; ring
    have hscale : walkOpC U V (fun t ↦ (Fintype.card F : ℂ) * f t) s =
        (Fintype.card F : ℂ) * walkOpC U V f s := by
      simp only [walkOpC_def]; simp_rw [← Finset.mul_sum]; ring
    rw [← hscale, funext hf_exp, hlin]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [walkOpC_character_eigenvalue]; ring
  have hpair_sum : ∀ (w : F → ℂ),
      ∑ s : S, (∑ a : F, star (c a) * star (fieldAddChar a s.1)) *
        (∑ b : F, w b * fieldAddChar b s.1) =
      ∑ a : F, ∑ b : F, star (c a) * w b *
        (if b - a ∈ traceDual (S : Set F) then (Fintype.card S : ℂ) else 0) := by
    intro w
    calc ∑ s : S, (∑ a : F, star (c a) * star (fieldAddChar a s.1)) *
            (∑ b : F, w b * fieldAddChar b s.1)
        = ∑ s : S, ∑ a : F, ∑ b : F,
            (star (c a) * w b) * (star (fieldAddChar a s.1) * fieldAddChar b s.1) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : F, ∑ b : F, (star (c a) * w b) * ∑ s : S, fieldAddChar (b - a) s.1 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [sub_eq_add_neg, fieldAddChar_add_left,
            show fieldAddChar (-a) s.1 = fieldAddChar a (-s.1) by simp [fieldAddChar_apply],
            fieldAddChar_neg_eq_star]; ring
      _ = ∑ a : F, ∑ b : F, star (c a) * w b *
            (if b - a ∈ traceDual (S : Set F) then (Fintype.card S : ℂ) else 0) := by
          simp_rw [sum_fieldAddChar_addSubgroup_eq_ite S]
  have hnorm_id :
      (Fintype.card F : ℝ) ^ 2 * ∑ s : S, ‖f s‖ ^ 2 =
        (Fintype.card S : ℝ) * ∑ a : F, (star (c a) * ∑ b ∈ cosetA a, c b).re := by
    have hc_id :
        ((Fintype.card F : ℂ) ^ 2) * ∑ s : S, star (f s) * f s =
          ∑ a : F, ∑ b : F, star (c a) * c b *
            (if b - a ∈ traceDual (S : Set F) then (Fintype.card S : ℂ) else 0) := by
      rw [← hpair_sum c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : ((Fintype.card F : ℂ) ^ 2) * (star (f s) * f s) =
          star ((Fintype.card F : ℂ) * f s) * ((Fintype.card F : ℂ) * f s) := by simp [sq]; ring
      rw [h1, hf_exp s, star_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul, mul_comm]
    have hre := congrArg Complex.re hc_id
    have hlhs : (((Fintype.card F : ℂ) ^ 2) * ∑ s : S, star (f s) * f s).re =
        (Fintype.card F : ℝ) ^ 2 * ∑ s : S, ‖f s‖ ^ 2 := by
      have hsq : ((Fintype.card F : ℂ) ^ 2) = (((Fintype.card F : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
      rw [hsq, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hlhs] at hre
    rw [hre, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.re_sum]
    have hfilt :
        ∑ b : F, (star (c a) * c b *
          if b - a ∈ traceDual (S : Set F) then (Fintype.card S : ℂ) else 0).re =
        ∑ b ∈ cosetA a, (star (c a) * c b * (Fintype.card S : ℂ)).re := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    rw [hfilt, ← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      mul_comm _ (Fintype.card S : ℂ), re_natCast_mul_complex]
  have hquad_id :
      (Fintype.card F : ℝ) ^ 2 * (∑ s : S, star (f s) * walkOpC U V f s).re =
        (Fintype.card S : ℝ) * ∑ a : F,
          walkEigenvalue U V a * (star (c a) * ∑ b ∈ cosetA a, c b).re := by
    have hc_id :
        ((Fintype.card F : ℂ) ^ 2) * ∑ s : S, star (f s) * walkOpC U V f s =
          ∑ a : F, ∑ b : F, star (c a) * (c b * (walkEigenvalue U V b : ℂ)) *
            (if b - a ∈ traceDual (S : Set F) then (Fintype.card S : ℂ) else 0) := by
      rw [← hpair_sum (fun b ↦ c b * (walkEigenvalue U V b : ℂ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : ((Fintype.card F : ℂ) ^ 2) * (star (f s) * walkOpC U V f s) =
          star ((Fintype.card F : ℂ) * f s) * ((Fintype.card F : ℂ) * walkOpC U V f s) := by
        simp [sq]; ring
      rw [h1, hf_exp s, hWf_exp s, star_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul, mul_comm]
    have hre := congrArg Complex.re hc_id
    have hsq : ((Fintype.card F : ℂ) ^ 2) = (((Fintype.card F : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [hsq, Complex.re_ofReal_mul] at hre
    rw [hre, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.re_sum]
    have hfilt :
        ∑ b : F, (star (c a) * (c b * (walkEigenvalue U V b : ℂ)) *
          if b - a ∈ traceDual (S : Set F) then (Fintype.card S : ℂ) else 0).re =
        ∑ b ∈ cosetA a,
          ((Fintype.card S : ℂ) * ((walkEigenvalue U V a : ℂ) * (star (c a) * c b))).re := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hsub
      · rw [walkEigenvalue_eq_of_sub_mem_traceDual U V hsub]; congr 1; ring
      · simp
    rw [hfilt, ← Complex.re_sum, ← Finset.mul_sum, re_natCast_mul_complex]
    congr 1; rw [← Finset.mul_sum, Complex.re_ofReal_mul]
    congr 1; rw [← Finset.mul_sum]
  have hterm_le : ∀ a : F,
      walkEigenvalue U V a * (star (c a) * ∑ b ∈ cosetA a, c b).re ≤
      lamMax * (star (c a) * ∑ b ∈ cosetA a, c b).re := by
    intro a
    by_cases ha : a ∈ traceDual (S : Set F)
    · simp [hc_zero a ha]
    · have hcoeff_nonneg : 0 ≤ (star (c a) * ∑ b ∈ cosetA a, c b).re := by
        have hceq : ∑ b ∈ cosetA a, c b = ((cosetA a).card : ℂ) * c a := by
          calc ∑ b ∈ cosetA a, c b
              = ∑ _ ∈ cosetA a, c a := by
                refine Finset.sum_congr rfl fun b hb ↦ ?_
                simp only [cosetA, Finset.mem_filter, Finset.mem_univ, true_and] at hb
                dsimp only [c]; refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [fieldAddChar_eq_on_of_sub_mem_traceDual hb s.2]
            _ = ((cosetA a).card : ℂ) * c a := by simp
        rw [hceq, ← mul_assoc, mul_comm (star (c a)), mul_assoc,
          re_natCast_mul_complex, Complex.star_def, mul_comm (starRingEnd ℂ _),
          Complex.mul_conj, Complex.ofReal_re]
        exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨a, ha, rfl⟩) hcoeff_nonneg
  have hsum_le :
      (Fintype.card F : ℝ) ^ 2 * (∑ s : S, star (f s) * walkOpC U V f s).re ≤
        (Fintype.card F : ℝ) ^ 2 * (lamMax * ∑ s : S, ‖f s‖ ^ 2) := by
    have h1 : (Fintype.card S : ℝ) * ∑ a : F,
        walkEigenvalue U V a * (star (c a) * ∑ b ∈ cosetA a, c b).re ≤
        (Fintype.card S : ℝ) * ∑ a : F,
        lamMax * (star (c a) * ∑ b ∈ cosetA a, c b).re :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm_le a) (Nat.cast_nonneg _)
    rw [hquad_id, ← mul_assoc, mul_comm ((Fintype.card F : ℝ) ^ 2) lamMax, mul_assoc,
      hnorm_id, ← mul_assoc, mul_comm lamMax, mul_assoc]
    rw [← Finset.mul_sum] at h1
    exact h1
  exact le_of_mul_le_mul_left hsum_le (pow_pos hF_pos 2)

private lemma real_inner_walk_eq_re
    (U : AddSubgroup F) (V : Subgroup Fˣ)
    [Fintype (generatedAffineSubgroup U V)]
    [Fintype (RightCosetSpace (translationSubgroupIn U V))]
    [Fintype (RightCosetSpace (scalingSubgroupIn U V))]
    [Fintype (translationSubgroupIn U V)] [Fintype (scalingSubgroupIn U V)]
    [Fintype U] [Fintype V] [Fintype (additiveClosure U V)]
    (g : additiveClosure U V → ℝ) :
    let e := cosetRightEquivAdditiveClosure U V
    let T := normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)
    @inner ℝ _ _ (WithLp.toLp 2 (fun z ↦ g (e z)))
      (T.adjoint (T (WithLp.toLp 2 (fun z ↦ g (e z))))) =
    ∑ s : additiveClosure U V, g s * (walkOpC U V (fun t ↦ (g t : ℂ)) s).re := by
  intro e T
  let gv : EuclideanSpace ℝ (RightCosetSpace (scalingSubgroupIn U V)) :=
    WithLp.toLp 2 (fun z ↦ g (e z))
  change @inner ℝ _ _ gv (T.adjoint (T gv)) = _
  rw [PiLp.inner_apply]
  exact Fintype.sum_equiv e (fun z ↦ @inner ℝ _ _ (gv z) ((T.adjoint (T gv)) z))
    (fun s ↦ g s * (walkOpC U V (fun t ↦ (g t : ℂ)) s).re)
    (fun z ↦ by
      simp only [gv, RCLike.inner_apply, conj_trivial]
      have hz : z = e.symm (e z) := (e.symm_apply_apply z).symm
      conv_lhs => rw [hz]
      have hwalk := walkOp_apply_coset U V g (e z)
      dsimp only at hwalk
      change ((T.adjoint (T gv)) (e.symm (e z))) * g (e (e.symm (e z))) = _
      rw [e.apply_symm_apply (e z), hwalk, walkOpC_def]
      have hcast : ((Fintype.card U : ℂ) * (Fintype.card V : ℂ))⁻¹ =
          ((((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [hcast, Complex.re_ofReal_mul, mul_comm]
      congr 2; simp [Complex.re_sum])

/-- Equation (13) (Section 3.2): when `1 < |S|`,
`σ₂(T) = √(max_{a ∈ F \ S^⊥} Pr_{v ∈ V}(v⁻¹ * a ∈ U^⊥))`. -/
theorem secondSingularValue_normBiAdjOp_eq [Finite F] [Algebra (ZMod (ringChar F)) F]
    (U : AddSubgroup F) (V : Subgroup Fˣ)
    [Fintype (generatedAffineSubgroup U V)]
    [Fintype (RightCosetSpace (translationSubgroupIn U V))]
    [Fintype (RightCosetSpace (scalingSubgroupIn U V))]
    [Fintype (translationSubgroupIn U V)] [Fintype (scalingSubgroupIn U V)]
    [Fintype V] [Fintype (additiveClosure U V)]
    (hS : 1 < Fintype.card (additiveClosure U V)) :
    secondSingularValue (normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)) =
      Real.sqrt
        (sSup { r : ℝ | ∃ a ∉ traceDual (additiveClosure U V : Set F),
          r = walkEigenvalue U V a }) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype U := Fintype.ofFinite U
  let S := additiveClosure U V
  let e := cosetRightEquivAdditiveClosure U V
  let T := normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)
  let lamMax := sSup { r : ℝ | ∃ a ∉ traceDual (S : Set F), r = walkEigenvalue U V a }
  have hbdd : BddAbove { r : ℝ | ∃ a ∉ traceDual (S : Set F), r = walkEigenvalue U V a } :=
    ⟨1, by rintro _ ⟨a, _, rfl⟩; exact walkEigenvalue_le_one U V a⟩
  have hnonempty : { r : ℝ | ∃ a ∉ traceDual (S : Set F), r = walkEigenvalue U V a }.Nonempty := by
    have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS
    obtain ⟨s₀, hs0⟩ := exists_ne (0 : S)
    have hp : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F (fun h ↦ hs0 (Subtype.ext h))
    refine ⟨walkEigenvalue U V a, a, fun ha_mem ↦ ha ?_, rfl⟩
    rw [mul_comm]; exact mem_traceDual_iff.mp ha_mem s₀.1 s₀.2
  have hlam_nonneg : 0 ≤ lamMax := by
    obtain ⟨_, a, ha, rfl⟩ := hnonempty
    exact le_trans (walkEigenvalue_nonneg U V a) (le_csSup hbdd ⟨a, ha, rfl⟩)
  have hcard_H : 2 ≤ Fintype.card (RightCosetSpace (scalingSubgroupIn U V)) := by
    rw [Fintype.card_congr e]; exact hS
  have hbridge : ∀ (g : S → ℝ),
      (∑ z : RightCosetSpace (scalingSubgroupIn U V), g (e z) = 0) →
      ‖T (WithLp.toLp 2 (fun z ↦ g (e z)))‖ ^ 2 ≤ lamMax * ∑ s : S, g s ^ 2 := by
    intro g hg
    have hgS : ∑ s : S, g s = 0 := by
      rw [← Fintype.sum_equiv e (fun z ↦ g (e z)) g (fun _ ↦ rfl)]; exact hg
    let fC : S → ℂ := fun s ↦ (g s : ℂ)
    have hfC0 : ∑ s : S, fC s = 0 := by
      dsimp only [fC]; rw [← Complex.ofReal_sum, hgS, Complex.ofReal_zero]
    have hquad_eq :
        @inner ℝ _ _ (WithLp.toLp 2 (fun z ↦ g (e z)))
          (T.adjoint (T (WithLp.toLp 2 (fun z ↦ g (e z))))) =
        (∑ s : S, star (fC s) * walkOpC U V fC s).re := by
      rw [real_inner_walk_eq_re U V g, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hfC_star : star (fC s) = (g s : ℂ) := by simp [fC]
      rw [hfC_star, Complex.re_ofReal_mul]
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, hquad_eq]
    have hq := walkOpC_quad_le_sSup U V hfC0
    have hnormC : ∑ s : S, ‖fC s‖ ^ 2 = ∑ s : S, g s ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by simp [fC, sq_abs]
    rwa [hnormC] at hq
  apply le_antisymm
  · rw [secondSingularValue_def, ite_eq_left_iff.mpr fun h ↦ absurd hcard_H h]
    refine csSup_le ?_ ?_
    · obtain ⟨f, hf0, hf1⟩ := exists_orth_unit_vec hcard_H
      exact ⟨‖T f‖, f, hf0, hf1, rfl⟩
    · rintro _ ⟨f, hf0, hf1, rfl⟩
      rw [Real.le_sqrt (norm_nonneg _) hlam_nonneg]
      let g : S → ℝ := fun s ↦ f (e.symm s)
      have hf_eq : f = WithLp.toLp 2 (fun z ↦ g (e z)) := by ext z; simp [g]
      have hg_sum : ∑ z, g (e z) = 0 := by simpa [g] using hf0
      have hsq := hbridge g hg_sum
      rw [← hf_eq] at hsq
      have hnorm_g : ∑ s : S, g s ^ 2 = 1 := by
        have h1 : ‖f‖ ^ 2 = 1 := by rw [hf1, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        rw [← Fintype.sum_equiv e (fun z ↦ ‖f z‖ ^ 2) (fun s ↦ g s ^ 2)]
        · simpa [Real.norm_eq_abs, sq_abs] using h1
        · intro z; simp [g, Real.norm_eq_abs, sq_abs]
      rwa [hnorm_g, mul_one] at hsq
  · rw [Real.sqrt_le_iff]
    refine ⟨secondSingularValue_nonneg T, csSup_le hnonempty ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    let χ : S → ℂ := fun s ↦ fieldAddChar a s.1
    let g_re : S → ℝ := fun s ↦ (χ s).re
    let g_im : S → ℝ := fun s ↦ (χ s).im
    have hχ_sum : ∑ s : S, χ s = 0 := by
      rw [sum_fieldAddChar_addSubgroup_eq_ite S a, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    let v_re : EuclideanSpace ℝ (RightCosetSpace (scalingSubgroupIn U V)) :=
      WithLp.toLp 2 (fun z ↦ g_re (e z))
    let v_im : EuclideanSpace ℝ (RightCosetSpace (scalingSubgroupIn U V)) :=
      WithLp.toLp 2 (fun z ↦ g_im (e z))
    have hre_sum : ∑ z, v_re z = 0 := by
      change ∑ z, g_re (e z) = 0
      rw [Fintype.sum_equiv e (fun z ↦ g_re (e z)) g_re (fun _ ↦ rfl)]
      simpa [g_re] using congrArg Complex.re hχ_sum
    have him_sum : ∑ z, v_im z = 0 := by
      change ∑ z, g_im (e z) = 0
      rw [Fintype.sum_equiv e (fun z ↦ g_im (e z)) g_im (fun _ ↦ rfl)]
      simpa [g_im] using congrArg Complex.im hχ_sum
    have hχ_norm : ∀ s : S, ‖χ s‖ ^ 2 = 1 := by
      intro s
      have hp : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
      let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
      have h1 : ‖χ s‖ = 1 := by
        simp [χ, fieldAddChar_apply, AddChar.FiniteField.stdAddChar_apply, ZMod.stdAddChar_apply]
      rw [h1, one_pow]
    have hquad_χ :
        (∑ s : S, star (χ s) * walkOpC U V χ s).re =
          walkEigenvalue U V a * (Fintype.card S : ℝ) := by
      have hsum : ∑ s : S, star (χ s) * walkOpC U V χ s =
          (walkEigenvalue U V a : ℂ) * (Fintype.card S : ℂ) := by
        calc ∑ s : S, star (χ s) * walkOpC U V χ s
            = ∑ s : S, (walkEigenvalue U V a : ℂ) * (star (χ s) * χ s) :=
              Finset.sum_congr rfl fun s _ ↦ by rw [walkOpC_character_eigenvalue]; ring
          _ = ∑ s : S, (walkEigenvalue U V a : ℂ) * 1 :=
              Finset.sum_congr rfl fun s _ ↦ by
                rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
                  Complex.normSq_eq_norm_sq, hχ_norm s]
                norm_num
          _ = (walkEigenvalue U V a : ℂ) * (Fintype.card S : ℂ) := by simp [mul_comm]
      rw [hsum]; norm_cast
    have hsplit_quad :
        (∑ s : S, star (χ s) * walkOpC U V χ s).re =
          @inner ℝ _ _ v_re (T.adjoint (T v_re)) +
          @inner ℝ _ _ v_im (T.adjoint (T v_im)) := by
      rw [real_inner_walk_eq_re U V g_re, real_inner_walk_eq_re U V g_im,
        ← Finset.sum_add_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hχ_decomp : χ = fun t : S ↦ (g_re t : ℂ) + Complex.I * (g_im t : ℂ) := by
        ext t; dsimp only [g_re, g_im]; rw [mul_comm Complex.I, Complex.re_add_im]
      have hW_decomp : walkOpC U V χ s =
          walkOpC U V (fun t ↦ (g_re t : ℂ)) s +
            Complex.I * walkOpC U V (fun t ↦ (g_im t : ℂ)) s := by
        rw [hχ_decomp]; simp only [walkOpC_def]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hW_im_zero : ∀ (q : S → ℝ), (walkOpC U V (fun t ↦ (q t : ℂ)) s).im = 0 := by
        intro q; simp only [walkOpC_def]
        have hcast : ((Fintype.card U : ℂ) * (Fintype.card V : ℂ))⁻¹ =
            ((((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ : ℝ) : ℂ) := by
          rw [Complex.ofReal_inv, Complex.ofReal_mul,
            Complex.ofReal_natCast, Complex.ofReal_natCast]
        rw [hcast, Complex.im_ofReal_mul]; simp [Complex.im_sum]
      rw [hW_decomp, Complex.star_def, Complex.mul_re]
      simp [g_re, g_im, hW_im_zero]
    have hle_re := inner_adjoint_self_le_secondSingularValue_sq T hre_sum
    have hle_im := inner_adjoint_self_le_secondSingularValue_sq T him_sum
    have hnorm_re : ‖v_re‖ ^ 2 = ∑ s : S, g_re s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e (fun z ↦ ‖v_re z‖ ^ 2) (fun s ↦ g_re s ^ 2)
        (fun z ↦ by simp [v_re, Real.norm_eq_abs, sq_abs])
    have hnorm_im : ‖v_im‖ ^ 2 = ∑ s : S, g_im s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e (fun z ↦ ‖v_im z‖ ^ 2) (fun s ↦ g_im s ^ 2)
        (fun z ↦ by simp [v_im, Real.norm_eq_abs, sq_abs])
    rw [hnorm_re] at hle_re; rw [hnorm_im] at hle_im
    have hnorm_sum : ∑ s : S, g_re s ^ 2 + ∑ s : S, g_im s ^ 2 = (Fintype.card S : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s : S, (g_re s ^ 2 + g_im s ^ 2)
          = ∑ s : S, ‖χ s‖ ^ 2 := Finset.sum_congr rfl fun s _ ↦ by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        _ = ∑ _ : S, (1 : ℝ) := Finset.sum_congr rfl fun s _ ↦ hχ_norm s
        _ = (Fintype.card S : ℝ) := by simp
    have hcomb : walkEigenvalue U V a * (Fintype.card S : ℝ) ≤
        secondSingularValue T ^ 2 * (Fintype.card S : ℝ) := by
      calc walkEigenvalue U V a * (Fintype.card S : ℝ)
          = (∑ s : S, star (χ s) * walkOpC U V χ s).re := hquad_χ.symm
        _ ≤ secondSingularValue T ^ 2 * ∑ s : S, g_re s ^ 2 +
              secondSingularValue T ^ 2 * ∑ s : S, g_im s ^ 2 := by
            rw [hsplit_quad]; exact add_le_add hle_re hle_im
        _ = secondSingularValue T ^ 2 * (Fintype.card S : ℝ) := by rw [← mul_add, hnorm_sum]
    exact le_of_mul_le_mul_right hcomb (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hS))

/-- Maximum nontrivial additive character sum `M = max_{a ∈ F \ V^⊥} |∑_{v ∈ V} χ_a(v)|`
over `V : Subgroup Fˣ` (Proposition 3.3). -/
noncomputable def maxCharSumUnits [Finite F] [Algebra (ZMod (ringChar F)) F]
    (V : Subgroup Fˣ) [Fintype V] : ℝ :=
  sSup { r : ℝ | ∃ a ∉ traceDual (Set.image Units.val (V : Set Fˣ)),
    r = ‖∑ v : V, fieldAddChar a (v.1 : F)‖ }

/-- Defining formula for `maxCharSumUnits`. -/
theorem maxCharSumUnits_def [Finite F] [Algebra (ZMod (ringChar F)) F]
    (V : Subgroup Fˣ) [Fintype V] :
    maxCharSumUnits V =
      sSup { r : ℝ | ∃ a ∉ traceDual (Set.image Units.val (V : Set Fˣ)),
        r = ‖∑ v : V, fieldAddChar a (v.1 : F)‖ } := (rfl)

private lemma maxCharSumUnits_bddAbove [Finite F] [Algebra (ZMod (ringChar F)) F]
    (V : Subgroup Fˣ) [Fintype V] :
    BddAbove { r : ℝ | ∃ a ∉ traceDual (Set.image Units.val (V : Set Fˣ)),
      r = ‖∑ v : V, fieldAddChar a (v.1 : F)‖ } := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨a, _, rfl⟩
  have hp : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  calc ‖∑ v : V, fieldAddChar a (v.1 : F)‖
      ≤ ∑ v : V, ‖fieldAddChar a (v.1 : F)‖ := norm_sum_le _ _
    _ = ∑ _ : V, (1 : ℝ) := Finset.sum_congr rfl fun v _ ↦ by
        simp [fieldAddChar_apply, AddChar.FiniteField.stdAddChar_apply, ZMod.stdAddChar_apply]
    _ = (Fintype.card V : ℝ) := by simp

private lemma not_forall_mul_mem_traceDual [Algebra (ZMod (ringChar F)) F]
    (U : AddSubgroup F) (V : Subgroup Fˣ)
    {a : F} (ha : a ∉ traceDual (additiveClosure U V : Set F)) :
    ∃ u : U, u.1 * a ∉ traceDual (Set.image Units.val (V : Set Fˣ)) := by
  by_contra hall; push Not at hall
  apply ha
  have hle : ∀ s ∈ additiveClosure U V, s ∈ traceDualSubmodule {a} := by
    intro s hs
    rw [← SetLike.mem_coe, additiveClosure_def, SetLike.mem_coe] at hs
    refine AddSubgroup.closure_induction (p := fun x _ ↦ x ∈ traceDualSubmodule {a})
      (fun _ hx ↦ ?_) (by simp)
      (fun x y _ _ ihx ihy ↦ (traceDualSubmodule {a}).add_mem ihx ihy)
      (fun x _ ihx ↦ (traceDualSubmodule {a}).neg_mem ihx) hs
    obtain ⟨v, hv, u, hu, hvu⟩ := hx
    rw [mem_traceDualSubmodule, mem_traceDual_iff]; intro m hm
    rw [Set.mem_singleton_iff] at hm; subst hm
    have htr := mem_traceDual_iff.mp (hall ⟨u, hu⟩) (v : F) ⟨v, hv, rfl⟩
    rw [← hvu, show (v : F) * u * m = u * m * (v : F) by ring]; exact htr
  rw [mem_traceDual_iff]; intro s hs
  rw [mul_comm]; exact mem_traceDual_iff.mp (mem_traceDualSubmodule.mp (hle s hs)) a rfl

private lemma card_ker_mul_le_of_notMem_traceDual [Finite F] [Algebra (ZMod (ringChar F)) F]
    (U : AddSubgroup F) (V : Subgroup Fˣ) [Fintype U]
    {a : F} (ha : a ∉ traceDual (additiveClosure U V : Set F))
    [DecidablePred fun u : U ↦ u.1 * a ∈ traceDual (Set.image Units.val (V : Set Fˣ))] :
    (ringChar F) *
      (Finset.univ.filter fun u : U ↦
        u.1 * a ∈ traceDual (Set.image Units.val (V : Set Fˣ))).card ≤ Fintype.card U := by
  have hp_prime : Nat.Prime (ringChar F) := CharP.prime_ringChar F
  have _ : Fact (Nat.Prime (ringChar F)) := ⟨hp_prime⟩
  let U_mod : Submodule (ZMod (ringChar F)) F :=
    { carrier := (U : Set F), add_mem' := U.add_mem, zero_mem' := U.zero_mem
      smul_mem' := fun c {x} hx ↦ by
        rw [← ZMod.natCast_zmod_val c, Algebra.smul_def, map_natCast, ← nsmul_eq_mul]
        exact U.nsmul_mem hx c.val }
  let L_map : U_mod →ₗ[ZMod (ringChar F)] F :=
    { toFun := fun u ↦ u.1 * a, map_add' := fun _ _ ↦ by simp [add_mul]
      map_smul' := fun c u ↦ smul_mul_assoc c u.1 a }
  let K : Submodule (ZMod (ringChar F)) U_mod :=
    (traceDualSubmodule (Set.image Units.val (V : Set Fˣ))).comap L_map
  obtain ⟨u₀_sub, hu₀_not⟩ := not_forall_mul_mem_traceDual U V ha
  let u₀ : U_mod := ⟨u₀_sub.1, u₀_sub.2⟩
  have hu₀ : u₀ ∉ K := fun h ↦ hu₀_not (mem_traceDualSubmodule.mp h)
  let φ : ZMod (ringChar F) × K → U := fun p ↦ ⟨(p.1 • u₀ + p.2.1).1, (p.1 • u₀ + p.2.1).2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
    have h_eq : c₁ • u₀ + k₁.1 = c₂ • u₀ + k₂.1 := Subtype.ext (congrArg Subtype.val h)
    by_cases hc : c₁ = c₂
    · subst hc; have hk : k₁ = k₂ := Subtype.ext (add_left_cancel h_eq); subst hk; rfl
    · exfalso
      have hd_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
      have hsub : (c₁ - c₂) • u₀ = k₂.1 - k₁.1 := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using h_eq
      have hmem : (c₁ - c₂) • u₀ ∈ K := by rw [hsub]; exact K.sub_mem k₂.2 k₁.2
      have hu₀_mem : u₀ ∈ K := by
        have h1 : (c₁ - c₂)⁻¹ • ((c₁ - c₂) • u₀) ∈ K := K.smul_mem (c₁ - c₂)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hd_ne, one_smul] at h1
      exact hu₀ hu₀_mem
  have _ : Fintype K := Fintype.ofFinite K
  have hcard := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_prod, ZMod.card] at hcard
  let eK : K ≃ { u : U // u ∈ Finset.univ.filter fun u : U ↦
      u.1 * a ∈ traceDual (Set.image Units.val (V : Set Fˣ)) } :=
    { toFun := fun k ↦ ⟨⟨k.1.1, k.1.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_traceDualSubmodule.mp k.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.1.2⟩,
        mem_traceDualSubmodule.mpr (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }
  have hKcard : Fintype.card K =
      (Finset.univ.filter fun u : U ↦
        u.1 * a ∈ traceDual (Set.image Units.val (V : Set Fˣ))).card := by
    rw [Fintype.card_congr eK, Fintype.card_coe]
  rwa [hKcard] at hcard

/-- Proposition 3.3 (Section 3.3):
`σ₂(T) ≤ √(1 / p + max_{a ∈ F \ V^⊥} |∑_{v ∈ V} χ_a(v)| / |V|)`. -/
theorem secondSingularValue_le_general_bound [Finite F] [Algebra (ZMod (ringChar F)) F]
    (U : AddSubgroup F) (V : Subgroup Fˣ)
    [Fintype (generatedAffineSubgroup U V)]
    [Fintype (RightCosetSpace (translationSubgroupIn U V))]
    [Fintype (RightCosetSpace (scalingSubgroupIn U V))]
    [Fintype (translationSubgroupIn U V)] [Fintype (scalingSubgroupIn U V)]
    [Fintype V] [Fintype (additiveClosure U V)]
    (hS : 1 < Fintype.card (additiveClosure U V)) :
    secondSingularValue (normBiAdjOp (translationSubgroupIn U V) (scalingSubgroupIn U V)) ≤
      Real.sqrt (1 / (ringChar F : ℝ) + maxCharSumUnits V / (Fintype.card V : ℝ)) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype U := Fintype.ofFinite U
  let S := additiveClosure U V
  let M := maxCharSumUnits V
  have hp_prime : Nat.Prime (ringChar F) := CharP.prime_ringChar F
  have hp_pos : (0 : ℝ) < ringChar F := Nat.cast_pos.mpr hp_prime.pos
  have hU_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hS_nonempty :
      { r : ℝ | ∃ a ∉ traceDual (S : Set F), r = walkEigenvalue U V a }.Nonempty := by
    have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS
    obtain ⟨s₀, hs0⟩ := exists_ne (0 : S)
    have hp : NeZero (ringChar F) := ⟨hp_prime.ne_zero⟩
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F (fun h ↦ hs0 (Subtype.ext h))
    refine ⟨walkEigenvalue U V a, a, fun ha_mem ↦ ha ?_, rfl⟩
    rw [mul_comm]; exact mem_traceDual_iff.mp ha_mem s₀.1 s₀.2
  have hV_nonempty :
      { r : ℝ | ∃ a ∉ traceDual (Set.image Units.val (V : Set Fˣ)),
        r = ‖∑ v : V, fieldAddChar a (v.1 : F)‖ }.Nonempty := by
    obtain ⟨_, a, ha, _⟩ := hS_nonempty
    obtain ⟨u, hu⟩ := not_forall_mul_mem_traceDual U V ha
    exact ⟨_, u.1 * a, hu, rfl⟩
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨_, a, ha, rfl⟩ := hV_nonempty
    exact le_trans (norm_nonneg _) (le_csSup (maxCharSumUnits_bddAbove V) ⟨a, ha, rfl⟩)
  rw [secondSingularValue_normBiAdjOp_eq U V hS]
  refine Real.sqrt_le_sqrt (csSup_le hS_nonempty ?_)
  rintro _ ⟨a, ha, rfl⟩
  let K_fin := Finset.univ.filter fun u : U ↦
    u.1 * a ∈ traceDual (Set.image Units.val (V : Set Fˣ))
  have hK_le : (K_fin.card : ℝ) ≤ (Fintype.card U : ℝ) / (ringChar F : ℝ) := by
    rw [le_div_iff₀ hp_pos, mul_comm]
    exact_mod_cast card_ker_mul_le_of_notMem_traceDual U V ha
  have hwalk_eq :
      walkEigenvalue U V a =
        ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ *
          (∑ u : U, ∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re := by
    rw [walkEigenvalue_def]
    have h_ind :
        ((Finset.univ.filter fun v : V ↦
          a * ((v.1⁻¹ : Fˣ) : F) ∈ traceDual (U : Set F)).card : ℝ) * (Fintype.card U : ℝ) =
        (∑ u : U, ∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re := by
      have h1 :
          ∑ v : V, ∑ u : U, fieldAddChar (a * ((v.1⁻¹ : Fˣ) : F)) u.1 =
            ∑ u : U, ∑ v : V, fieldAddChar (u.1 * a) (v.1 : F) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Fintype.sum_equiv (Equiv.inv V)
          (fun v : V ↦ fieldAddChar (u.1 * a) ((v⁻¹).1 : F))
          (fun v : V ↦ fieldAddChar (u.1 * a) (v.1 : F)) (fun _ ↦ rfl)]
        exact Finset.sum_congr rfl fun v _ ↦ by
          simp only [fieldAddChar_apply, Subgroup.coe_inv]; congr 1; ring
      rw [← h1]; simp_rw [sum_fieldAddChar_addSubgroup_eq_ite U]
      have h2 :
          (∑ v : V, if a * ((v.1⁻¹ : Fˣ) : F) ∈ traceDual (U : Set F)
            then (Fintype.card U : ℂ) else 0) =
          (((Finset.univ.filter fun v : V ↦
            a * ((v.1⁻¹ : Fˣ) : F) ∈ traceDual (U : Set F)).card : ℝ) *
              (Fintype.card U : ℝ) : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [h2, Complex.ofReal_re]
    rw [← h_ind]; field_simp [hU_pos.ne', hV_pos.ne']; congr 3; ext v; simp [mul_comm]
  rw [hwalk_eq, Complex.re_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U)
    (fun u : U ↦ u.1 * a ∈ traceDual (Set.image Units.val (V : Set Fˣ)))
    (fun u : U ↦ (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re)
  rw [← hsplit]
  have h1_bound :
      (∑ u ∈ K_fin, (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re) ≤
        (K_fin.card : ℝ) * (Fintype.card V : ℝ) := by
    calc ∑ u ∈ K_fin, (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re
        ≤ ∑ _ ∈ K_fin, (Fintype.card V : ℝ) := Finset.sum_le_sum fun u hu ↦ ?_
      _ = (K_fin.card : ℝ) * (Fintype.card V : ℝ) := by simp
    simp only [K_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have htriv : ∑ v : V, fieldAddChar (u.1 * a) (v.1 : F) = (Fintype.card V : ℂ) := by
      have : ∀ v : V, fieldAddChar (u.1 * a) (v.1 : F) = 1 := fun v ↦ by
        have hp : NeZero (ringChar F) := ⟨hp_prime.ne_zero⟩
        rw [fieldAddChar_apply, AddChar.FiniteField.stdAddChar_apply,
          mem_traceDual_iff.mp hu (v.1 : F) ⟨v.1, v.2, rfl⟩, AddChar.map_zero_eq_one]
      simp [this]
    rw [htriv]; norm_cast
  have h2_bound :
      (∑ u ∈ Finset.univ.filter (fun u : U ↦
          u.1 * a ∉ traceDual (Set.image Units.val (V : Set Fˣ))),
        (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re) ≤ (Fintype.card U : ℝ) * M := by
    calc ∑ u ∈ Finset.univ.filter (fun u : U ↦
            u.1 * a ∉ traceDual (Set.image Units.val (V : Set Fˣ))),
          (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re
        ≤ ∑ _ ∈ Finset.univ.filter (fun u : U ↦
            u.1 * a ∉ traceDual (Set.image Units.val (V : Set Fˣ))), M :=
          Finset.sum_le_sum fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact le_trans (Complex.re_le_norm _)
              (le_csSup (maxCharSumUnits_bddAbove V) ⟨u.1 * a, hu, rfl⟩)
      _ ≤ (Fintype.card U : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_filter_le _ _) hM_nonneg
  calc ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ *
        ((∑ u ∈ K_fin, (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re) +
          ∑ u ∈ Finset.univ.filter (fun u : U ↦
            u.1 * a ∉ traceDual (Set.image Units.val (V : Set Fˣ))),
            (∑ v : V, fieldAddChar (u.1 * a) (v.1 : F)).re)
      ≤ ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ *
          ((K_fin.card : ℝ) * (Fintype.card V : ℝ) + (Fintype.card U : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_bound h2_bound) (by positivity)
    _ ≤ ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))⁻¹ *
          (((Fintype.card U : ℝ) / (ringChar F : ℝ)) * (Fintype.card V : ℝ) +
            (Fintype.card U : ℝ) * M) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hK_le hV_pos.le) (le_refl _)) (by positivity)
    _ = 1 / (ringChar F : ℝ) + M / (Fintype.card V : ℝ) := by
        field_simp [hU_pos.ne', hV_pos.ne', hp_pos.ne']

end ConvolutionAndGeneralBound


end Papers.arxiv_2603_24788

end
