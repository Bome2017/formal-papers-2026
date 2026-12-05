module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_11273.ResistanceFramework

/-!
# General Mobility Framework for One-Body and Two-Body Stokes Basis Representations

This module formalizes Section 2.2 of the general two-body basis preconditioning framework for
planar multi-particle Stokes mobility boundary value problems (`arXiv:2606.11273v1`). Concrete
piecewise-nodal bridges and two-disk Stokeslet witnesses are placed in
`Papers.arxiv_2606_11273.BasisWitnesses`.

In the mobility setting, the plain reproducing property is perturbed on each body by a rank-$3$
rigid-body velocity matrix $\mathcal{R}^{(i)}$, completion flows $C^{(i)}[f^{(i)}, t^{(i)}]$
carry prescribed net forces and torques, and both the uncoupled pair basis identity and the
coupled rigid-body pair ansatz yield exact $4M \times 4M$ identity pair blocks.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `IsMobilityOneBody`, `rank_le_three_of_eq_mul`, `rank_eq_three_and_range_eq_of_mul_eq_one`,
  `mobilityOneBodyFlow`, `mobilityOneBodyCollocMatrix`,
  `mobilityOneBodyCollocMatrix_mulVec_eq_iff`,
  `submatrix_mobilityOneBodyCollocMatrix_diag_eq_one`: rank-$3$ perturbed reproducing property,
  range characterization, completion-flow superposition, and mobility one-body collocation matrix
  with identity diagonal blocks.
* `mobilityTwoBodyFlow`, `isHomogeneousStokesOn_mobilityTwoBodyFlow`,
  `mobilityTwoBodyFlow_extractFT`, `isolatedPair_mobility_twoBodyBasis`,
  `submatrix_mobilityTwoBodyCollocMatrix_pair_eq_one`: mobility two-body flow superposition,
  force/torque preservation, and isolated-pair $4M \times 4M$ identity blocks.
* `coupledMobilityPairOp`, `coupledMobilityPairMatrix`, `coupledMobilityPairOp_eq_id`,
  `coupledMobilityPairMatrix_eq_one`, `coupledMobilityPairMatrix_mulVec_eq_iff`: coupled rigid-body
  pair system with exact identity pair matrix $T^{(i\text{-}k)} = I$.

## Source correspondence

* `\label{s:mob_gen}`,
  `\label{corr_syst_mob}` (Section 2.2) — mobility one-body and two-body basis representations,
  rank-$3$ rigid-body velocity perturbation, completion-flow superposition, identity diagonal and
  pair blocks, and Table 1 summary (`IsMobilityOneBody`, `rank_le_three_of_eq_mul`,
  `rank_eq_three_and_range_eq_of_mul_eq_one`, `mobilityOneBodyFlow`,
  `isHomogeneousStokesOn_mobilityOneBodyFlow`, `mobilityOneBodyFlow_extractFT`,
  `mobilityOneBodyCollocMatrix`, `mobilityOneBodyCollocMatrix_mulVec_eq_iff`,
  `submatrix_mobilityOneBodyCollocMatrix_diag_eq_one`, `mobilityTwoBodyFlow`,
  `isHomogeneousStokesOn_mobilityTwoBodyFlow`, `mobilityTwoBodyFlow_extractFT`,
  `isolatedPair_mobility_twoBodyBasis`,
  `submatrix_mobilityTwoBodyCollocMatrix_pair_eq_one`).
* `\label{2body_re}` (Section 4.3) — coupled rigid-body pair system with exact identity pair
  matrix (`coupledMobilityPairOp`, `coupledMobilityPairMatrix`, `coupledMobilityPairOp_eq_id`,
  `coupledMobilityPairMatrix_eq_one`, `coupledMobilityPairMatrix_mulVec_eq_iff`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE

/-! ### Private Stokes PDE and matrix helpers -/

section Helpers

private lemma isHomogeneousStokesOn_sum_mob {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {ν : ℝ} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ∀ i ∈ s, IsHomogeneousStokesOn Ω ν (u i) (p i)) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousStokesOn_const Ω ν (0 : EuclideanSpace ℝ (Fin 2)) 0
  | @insert a s ha ih =>
    have ha_sol : IsClassicalStokesSolutionOn Ω ν 0 (u a) (p a) :=
      isHomogeneousStokesOn_iff.mp (hs a (Finset.mem_insert_self a s))
    have hs_sol : IsClassicalStokesSolutionOn Ω ν 0
        (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) :=
      isHomogeneousStokesOn_iff.mp (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    have hsum := ha_sol.add hΩ hs_sol
    rw [add_zero] at hsum
    rw [isHomogeneousStokesOn_iff]
    convert hsum using 1 <;> ext x <;> simp [Finset.sum_insert ha]


private lemma matrix_eq_of_mulVec_eq_mob {m n : Type*} [Fintype n]
    {A B : Matrix m n ℝ} (h : ∀ v : n → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  have hij := congrFun (h (Pi.single j (1 : ℝ))) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hij
  exact hij

end Helpers

/-! ### Mobility one-body and two-body basis representations -/

section MobilityFramework

/-- Rank-$3$ perturbed reproducing property for mobility one-body velocity basis operators:
$\phi^{(i)}[\mu](X^{(i)}_j) = \mu_j + (\mathcal{R}^{(i)} \mu)_j$ for every body $i$ and surface
vector $\mu$. -/
def IsMobilityOneBody {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) : Prop :=
  ∀ (i : Fin P) (μ : Fin M × Fin 2 → ℝ), sampleNodalVel (X i) (φ i μ) = μ + R_mat i *ᵥ μ

/-- Definitional unfolding of `IsMobilityOneBody`. -/
theorem isMobilityOneBody_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    IsMobilityOneBody X R_mat φ =
      ∀ (i : Fin P) (μ : Fin M × Fin 2 → ℝ),
        sampleNodalVel (X i) (φ i μ) = μ + R_mat i *ᵥ μ := rfl

@[simp, grind =]
theorem isMobilityOneBody_iff {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))} :
    IsMobilityOneBody X R_mat φ ↔
      ∀ (i : Fin P) (μ : Fin M × Fin 2 → ℝ),
        sampleNodalVel (X i) (φ i μ) = μ + R_mat i *ᵥ μ := Iff.rfl

/-- When the perturbation matrices `R_mat` vanish, `IsMobilityOneBody` reduces to the resistance
reproducing property `IsReproducingOneBody`. -/
@[grind =]
theorem isMobilityOneBody_zero_iff {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))} :
    IsMobilityOneBody X 0 φ ↔ IsReproducingOneBody X φ := by
  simp [isMobilityOneBody_iff, isReproducingOneBody_iff]

/-- Any matrix $R = B W$ factored through a $2M \times 3$ rigid-body velocity matrix $B$ and a
$3 \times 2M$ matrix $W$ has rank at most $3$ and maps every nodal vector into the column space
of $B$. -/
theorem rank_le_three_of_eq_mul {M : ℕ}
    {R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {B : Matrix (Fin M × Fin 2) (Fin 3) ℝ}
    {W : Matrix (Fin 3) (Fin M × Fin 2) ℝ}
    (hR : R = B * W) :
    R.rank ≤ 3 ∧
      ∀ μ : Fin M × Fin 2 → ℝ, R *ᵥ μ ∈ LinearMap.range B.mulVecLin := by
  refine ⟨?_, ?_⟩
  · rw [hR]
    exact (Matrix.rank_mul_le_left B W).trans
      ((Matrix.rank_le_card_width B).trans_eq (Fintype.card_fin 3))
  · intro μ
    rw [hR, ← Matrix.mulVec_mulVec]
    exact ⟨W *ᵥ μ, rfl⟩

/-- When $W$ has a right inverse against $B$ (`W * B = 1`), the factored matrix $R = B W$ has
exact rank $3$ and its range equals the full column space `LinearMap.range B.mulVecLin`. -/
theorem rank_eq_three_and_range_eq_of_mul_eq_one {M : ℕ}
    {R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {B : Matrix (Fin M × Fin 2) (Fin 3) ℝ}
    {W : Matrix (Fin 3) (Fin M × Fin 2) ℝ}
    (hR : R = B * W) (hWB : W * B = 1) :
    R.rank = 3 ∧ LinearMap.range R.mulVecLin = LinearMap.range B.mulVecLin := by
  refine ⟨le_antisymm (rank_le_three_of_eq_mul hR).1 ?_, ?_⟩
  · have hW_mul : (W * R) * B = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      calc (W * R) * B = W * (B * W) * B := by rw [hR]
        _ = (W * B) * (W * B) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWB, Matrix.one_mul]
    have h3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank ≤ (W * R).rank := by
      rw [← hW_mul]; exact Matrix.rank_mul_le_left (W * R) B
    rw [Matrix.rank_one, Fintype.card_fin] at h3
    exact h3.trans (Matrix.rank_mul_le_right W R)
  · apply le_antisymm
    · rintro _ ⟨μ, rfl⟩; exact (rank_le_three_of_eq_mul hR).2 μ
    · rintro _ ⟨q, rfl⟩
      refine ⟨B *ᵥ q, ?_⟩
      change R *ᵥ (B *ᵥ q) = B *ᵥ q
      calc R *ᵥ (B *ᵥ q) = (B * W) *ᵥ (B *ᵥ q) := by rw [hR]
        _ = B *ᵥ (W *ᵥ (B *ᵥ q)) := by rw [← Matrix.mulVec_mulVec]
        _ = B *ᵥ ((W * B) *ᵥ q) := by rw [← Matrix.mulVec_mulVec]
        _ = B *ᵥ q := by rw [hWB, Matrix.one_mulVec]

/-- Global $P$-body mobility one-body flow representation
$u(x) = \sum_{i = 1}^P \phi^{(i)}[\mu^{(i)}](x) + \sum_{i = 1}^P C^{(i)}[f^{(i)}, t^{(i)}](x)$. -/
def mobilityOneBodyFlow {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  oneBodyFlow φ μ x + ∑ i : Fin P, C_flow i (ft i) x

/-- Definitional unfolding of `mobilityOneBodyFlow`. -/
theorem mobilityOneBodyFlow_def {P M : ℕ}
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mobilityOneBodyFlow φ C_flow μ ft x =
      oneBodyFlow φ μ x + ∑ i : Fin P, C_flow i (ft i) x := rfl

/-- Homogeneous classical Stokes PDE preservation for `mobilityOneBodyFlow` on an open fluid
domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem isHomogeneousStokesOn_mobilityOneBodyFlow {P M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {ν : ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pφ : Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {pC : Fin P → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {μ : Fin P → Fin M × Fin 2 → ℝ} {ft : Fin P → Fin 3 → ℝ}
    (hφ : ∀ i : Fin P, IsHomogeneousStokesOn Ω ν (φ i (μ i)) (pφ i (μ i)))
    (hC : ∀ i : Fin P, IsHomogeneousStokesOn Ω ν (C_flow i (ft i)) (pC i (ft i))) :
    IsHomogeneousStokesOn Ω ν (mobilityOneBodyFlow φ C_flow μ ft)
      (fun x ↦ ∑ i : Fin P, pφ i (μ i) x + ∑ i : Fin P, pC i (ft i) x) := by
  have h1 := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_oneBodyFlow hΩ hφ)
  have h2 := isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_sum_mob hΩ Finset.univ fun i _ ↦ hC i)
  have hadd := h1.add hΩ h2
  rw [add_zero] at hadd
  exact isHomogeneousStokesOn_iff.mpr hadd

/-- Force-and-torque additivity for `mobilityOneBodyFlow`: under any linear force-torque
extraction functional `extractFT k` on velocity fields for which every $\phi^{(i)}[\mu^{(i)}]$ is
force- and torque-free and each completion flow $C^{(i)}[\mathrm{ft}_i]$ carries force/torque
$\mathrm{ft}_i$ on body $i$ and $0$ on $k \ne i$, `mobilityOneBodyFlow` recovers the prescribed
force and torque `ft k` on every body $k$ and total force/torque $\sum_i \mathrm{ft}_i$. -/
theorem mobilityOneBodyFlow_extractFT {P M : ℕ}
    (extractFT : Fin P →
      ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (Fin 3 → ℝ)))
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {μ : Fin P → Fin M × Fin 2 → ℝ} {ft : Fin P → Fin 3 → ℝ}
    (hφ_zero : ∀ k i : Fin P, extractFT k (φ i (μ i)) = 0)
    (hC_ft : ∀ k i : Fin P, extractFT k (C_flow i (ft i)) = if k = i then ft i else 0) :
    (∀ k : Fin P, extractFT k (mobilityOneBodyFlow φ C_flow μ ft) = ft k) ∧
      (∑ k : Fin P, extractFT k (mobilityOneBodyFlow φ C_flow μ ft) = ∑ i : Fin P, ft i) := by
  have hfun : mobilityOneBodyFlow φ C_flow μ ft =
      (∑ i : Fin P, φ i (μ i)) + ∑ i : Fin P, C_flow i (ft i) := by
    ext x a; rw [mobilityOneBodyFlow_def, oneBodyFlow_def]; simp [Finset.sum_apply]
  have hper : ∀ k : Fin P, extractFT k (mobilityOneBodyFlow φ C_flow μ ft) = ft k := by
    intro k; rw [hfun, map_add, map_sum, map_sum]; simp [hφ_zero k, hC_ft k]
  exact ⟨hper, Finset.sum_congr rfl fun k _ ↦ hper k⟩

/-- Global $2PM \times 2PM$ mobility one-body collocation matrix obtained by subtracting the
block-diagonal rigid-body perturbation `R_mat k` from `oneBodyCollocMatrix X φ`. -/
def mobilityOneBodyCollocMatrix {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  fun kja iqb ↦
    oneBodyCollocMatrix X φ kja iqb - if kja.1 = iqb.1 then R_mat kja.1 kja.2 iqb.2 else 0

/-- Definitional unfolding of `mobilityOneBodyCollocMatrix`. -/
theorem mobilityOneBodyCollocMatrix_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))) :
    mobilityOneBodyCollocMatrix X R_mat φ = fun kja iqb ↦
      oneBodyCollocMatrix X φ kja iqb - if kja.1 = iqb.1 then R_mat kja.1 kja.2 iqb.2 else 0 := rfl

@[simp, grind =]
theorem mobilityOneBodyCollocMatrix_apply {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (k : Fin P) (ja : Fin M × Fin 2) (i : Fin P) (qb : Fin M × Fin 2) :
    mobilityOneBodyCollocMatrix X R_mat φ (k, ja) (i, qb) =
      oneBodyCollocMatrix X φ (k, ja) (i, qb) - if k = i then R_mat k ja qb else 0 := rfl

/-- Action of `mobilityOneBodyCollocMatrix` on `stackBodyVecs μ`. -/
@[simp, grind =]
theorem mobilityOneBodyCollocMatrix_mulVec_stackBodyVecs {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (μ : Fin P → Fin M × Fin 2 → ℝ) :
    mobilityOneBodyCollocMatrix X R_mat φ *ᵥ stackBodyVecs μ =
      stackBodyVecs (fun k ↦ sampleNodalVel (X k) (oneBodyFlow φ μ) - R_mat k *ᵥ μ k) := by
  ext ⟨k, ja⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsub :
      (∑ i : Fin P, ∑ qb : Fin M × Fin 2,
          mobilityOneBodyCollocMatrix X R_mat φ (k, ja) (i, qb) * stackBodyVecs μ (i, qb)) =
        (∑ i : Fin P, ∑ qb : Fin M × Fin 2,
          oneBodyCollocMatrix X φ (k, ja) (i, qb) * stackBodyVecs μ (i, qb)) -
        (∑ i : Fin P, ∑ qb : Fin M × Fin 2,
          (if k = i then R_mat k ja qb else 0) * stackBodyVecs μ (i, qb)) := by
    simp only [mobilityOneBodyCollocMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  have h1 :
      (∑ i : Fin P, ∑ qb : Fin M × Fin 2,
          oneBodyCollocMatrix X φ (k, ja) (i, qb) * stackBodyVecs μ (i, qb)) =
        sampleNodalVel (X k) (oneBodyFlow φ μ) ja := by
    have hmv := oneBodyCollocMatrix_mulVec_apply X φ μ k ja
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hmv
    exact hmv.trans (sampleNodalVel_apply (X k) (oneBodyFlow φ μ) ja).symm
  have h2 :
      (∑ i : Fin P, ∑ qb : Fin M × Fin 2,
          (if k = i then R_mat k ja qb else 0) * stackBodyVecs μ (i, qb)) =
        (R_mat k *ᵥ μ k) ja := by
    have hinner : ∀ i : Fin P,
        (∑ qb : Fin M × Fin 2,
          (if k = i then R_mat k ja qb else 0) * stackBodyVecs μ (i, qb)) =
        if k = i then ∑ qb : Fin M × Fin 2, R_mat k ja qb * μ i qb else 0 := by
      intro i; by_cases hki : k = i <;> simp [hki]
    have hsum_ite :
        (∑ i : Fin P, if k = i then ∑ qb : Fin M × Fin 2, R_mat k ja qb * μ i qb else 0) =
          ∑ qb : Fin M × Fin 2, R_mat k ja qb * μ k qb := by
      simp [Finset.sum_ite_eq]
    simp_rw [hinner]
    exact hsum_ite
  rw [h1, h2, stackBodyVecs_apply, Pi.sub_apply]

/-- Enforcing the mobility rigid-body boundary condition
`sampleNodalVel (X k) (mobilityOneBodyFlow φ C_flow μ ft) = R_mat k *ᵥ (μ k)` at all coarse
nodes is equivalent to the linear system `mobilityOneBodyCollocMatrix X R_mat φ *ᵥ
stackBodyVecs μ = - stackBodyVecs (fun k ↦ sampleNodalVel (X k) (fun x ↦ ∑ i, C_flow i (ft i) x))`.
-/
theorem mobilityOneBodyCollocMatrix_mulVec_eq_iff {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ) :
    (∀ k : Fin P,
        sampleNodalVel (X k) (mobilityOneBodyFlow φ C_flow μ ft) = R_mat k *ᵥ μ k) ↔
      mobilityOneBodyCollocMatrix X R_mat φ *ᵥ stackBodyVecs μ =
        -stackBodyVecs (fun k ↦
          sampleNodalVel (X k) (fun x ↦ ∑ i : Fin P, C_flow i (ft i) x)) := by
  have hflow : ∀ k : Fin P,
      sampleNodalVel (X k) (mobilityOneBodyFlow φ C_flow μ ft) =
        sampleNodalVel (X k) (oneBodyFlow φ μ) +
          sampleNodalVel (X k) (fun x ↦ ∑ i : Fin P, C_flow i (ft i) x) := by
    intro k
    have hsplit : mobilityOneBodyFlow φ C_flow μ ft =
        oneBodyFlow φ μ + fun x ↦ ∑ i : Fin P, C_flow i (ft i) x := by ext x a; rfl
    rw [hsplit, sampleNodalVel_add]
  rw [mobilityOneBodyCollocMatrix_mulVec_stackBodyVecs, ← map_neg stackBodyVecs,
    stackBodyVecs.injective.eq_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [hflow k, Pi.neg_apply]
  constructor
  · intro hk; rw [← hk]; abel
  · intro hk; ext ja
    have hja := congrFun hk ja
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hja ⊢
    linarith

/-- Block decomposition of `mobilityOneBodyCollocMatrix` for any block pair $(k, i)$. -/
theorem submatrix_mobilityOneBodyCollocMatrix_eq {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (k i : Fin P) :
    (mobilityOneBodyCollocMatrix X R_mat φ).submatrix (Prod.mk k) (Prod.mk i) =
      (oneBodyCollocMatrix X φ).submatrix (Prod.mk k) (Prod.mk i) -
        if k = i then R_mat k else 0 := by
  ext ja qb; by_cases hki : k = i <;> simp [hki]

/-- **Identity diagonal blocks of the mobility one-body collocation matrix.** When `φ` satisfies
`IsMobilityOneBody X R_mat φ`, every $2M \times 2M$ diagonal block of
`mobilityOneBodyCollocMatrix X R_mat φ` equals the identity matrix. -/
theorem submatrix_mobilityOneBodyCollocMatrix_diag_eq_one {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    (hφ : IsMobilityOneBody X R_mat φ) (i : Fin P) :
    (mobilityOneBodyCollocMatrix X R_mat φ).submatrix (Prod.mk i) (Prod.mk i) = 1 := by
  apply matrix_eq_of_mulVec_eq_mob; intro v
  rw [submatrix_mobilityOneBodyCollocMatrix_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Matrix.sub_mulVec, submatrix_oneBodyCollocMatrix_mulVec, hφ i v, add_sub_cancel_right,
    Matrix.one_mulVec]

/-- Off-diagonal blocks ($k \ne i$) of `mobilityOneBodyCollocMatrix` coincide with those of
`oneBodyCollocMatrix`. -/
theorem submatrix_mobilityOneBodyCollocMatrix_offDiag_eq {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    {k i : Fin P} (hki : k ≠ i) :
    (mobilityOneBodyCollocMatrix X R_mat φ).submatrix (Prod.mk k) (Prod.mk i) =
      (oneBodyCollocMatrix X φ).submatrix (Prod.mk k) (Prod.mk i) := by
  rw [submatrix_mobilityOneBodyCollocMatrix_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
    sub_zero]

/-- Global $P$-body mobility two-body flow representation
$u(x) = \sum_{i = 1}^P \psi^{(i)}[\mu^{(i)}](x) + \sum_{i = 1}^P C^{(i)}[f^{(i)}, t^{(i)}](x)$. -/
def mobilityTwoBodyFlow {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  twoBodyFlow contacts φ η μ x + ∑ i : Fin P, C_flow i (ft i) x

/-- Definitional unfolding of `mobilityTwoBodyFlow`. -/
theorem mobilityTwoBodyFlow_def {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mobilityTwoBodyFlow contacts φ η C_flow μ ft x =
      twoBodyFlow contacts φ η μ x + ∑ i : Fin P, C_flow i (ft i) x := rfl

/-- `mobilityTwoBodyFlow` is `mobilityOneBodyFlow` instantiated with `twoBodyBasis`. -/
theorem mobilityTwoBodyFlow_eq_mobilityOneBodyFlow {P M : ℕ}
    (contacts : Fin P → Finset (Fin P))
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ) :
    mobilityTwoBodyFlow contacts φ η C_flow μ ft =
      mobilityOneBodyFlow (twoBodyBasis contacts φ η) C_flow μ ft := rfl

/-- Homogeneous classical Stokes PDE preservation for `mobilityTwoBodyFlow` on an open fluid
domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem isHomogeneousStokesOn_mobilityTwoBodyFlow {P M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {ν : ℝ}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pφ : Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {pη : Fin P → Fin P → (Fin M × Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {pC : Fin P → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {μ : Fin P → Fin M × Fin 2 → ℝ} {ft : Fin P → Fin 3 → ℝ}
    (hφ : ∀ i : Fin P, IsHomogeneousStokesOn Ω ν (φ i (μ i)) (pφ i (μ i)))
    (hη : ∀ (i k : Fin P), k ∈ contacts i →
      IsHomogeneousStokesOn Ω ν (η i k (μ i)) (pη i k (μ i)))
    (hC : ∀ i : Fin P, IsHomogeneousStokesOn Ω ν (C_flow i (ft i)) (pC i (ft i))) :
    IsHomogeneousStokesOn Ω ν (mobilityTwoBodyFlow contacts φ η C_flow μ ft)
      (fun x ↦ ∑ i : Fin P, (pφ i (μ i) x + ∑ k ∈ contacts i, pη i k (μ i) x) +
        ∑ i : Fin P, pC i (ft i) x) := by
  have h1 := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_twoBodyFlow hΩ hφ hη)
  have h2 := isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_sum_mob hΩ Finset.univ fun i _ ↦ hC i)
  have hadd := h1.add hΩ h2
  rw [add_zero] at hadd
  exact isHomogeneousStokesOn_iff.mpr hadd

/-- Force-and-torque additivity for `mobilityTwoBodyFlow`: when every one-body operator and pair
correction is force- and torque-free and each completion flow carries force/torque `ft i` on body
$i$, `mobilityTwoBodyFlow` preserves every body's prescribed force and torque. -/
theorem mobilityTwoBodyFlow_extractFT {P M : ℕ}
    (extractFT : Fin P →
      ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (Fin 3 → ℝ)))
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {C_flow : Fin P → (Fin 3 → ℝ) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {μ : Fin P → Fin M × Fin 2 → ℝ} {ft : Fin P → Fin 3 → ℝ}
    (hφ_zero : ∀ k i : Fin P, extractFT k (φ i (μ i)) = 0)
    (hη_zero : ∀ (k i j : Fin P), j ∈ contacts i → extractFT k (η i j (μ i)) = 0)
    (hC_ft : ∀ k i : Fin P, extractFT k (C_flow i (ft i)) = if k = i then ft i else 0) :
    (∀ k : Fin P, extractFT k (mobilityTwoBodyFlow contacts φ η C_flow μ ft) = ft k) ∧
      (∑ k : Fin P, extractFT k (mobilityTwoBodyFlow contacts φ η C_flow μ ft) =
        ∑ i : Fin P, ft i) := by
  rw [mobilityTwoBodyFlow_eq_mobilityOneBodyFlow]
  refine mobilityOneBodyFlow_extractFT extractFT (fun k i ↦ ?_) hC_ft
  rw [twoBodyBasis_def, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum,
    hφ_zero k i, zero_add]
  exact Finset.sum_eq_zero fun j hj ↦ hη_zero k i j hj

/-- **Isolated-pair reproducing theorem for uncoupled two-body mobility bases.** Under mutual
singleton contacts `contacts i = {k}` and `contacts k = {i}` with `IsMobilityOneBody X R_mat φ` and
bidirectional `IsNodalPairCorrection`, the mobility two-body bases $\psi^{(i)}, \psi^{(k)}$
satisfy all four branches of the pair reproducing relation. -/
theorem isolatedPair_mobility_twoBodyBasis {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P} (hci : contacts i = {k}) (hck : contacts k = {i})
    (hφ : IsMobilityOneBody X R_mat φ)
    (hη_ik : IsNodalPairCorrection X φ η i k) (hη_ki : IsNodalPairCorrection X φ η k i)
    (μ₁ μ₂ : Fin M × Fin 2 → ℝ) :
    sampleNodalVel (X i) (twoBodyBasis contacts φ η i μ₁) = μ₁ + R_mat i *ᵥ μ₁ ∧
      sampleNodalVel (X k) (twoBodyBasis contacts φ η i μ₁) = 0 ∧
      sampleNodalVel (X i) (twoBodyBasis contacts φ η k μ₂) = 0 ∧
      sampleNodalVel (X k) (twoBodyBasis contacts φ η k μ₂) = μ₂ + R_mat k *ᵥ μ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hci, LinearMap.add_apply, sampleNodalVel_add,
      hφ i μ₁, hη_ik.1 μ₁, add_zero]
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hci, LinearMap.add_apply, sampleNodalVel_add,
      hη_ik.2 μ₁, add_neg_cancel]
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hck, LinearMap.add_apply, sampleNodalVel_add,
      hη_ki.2 μ₂, add_neg_cancel]
  · rw [twoBodyBasis_of_contacts_eq_singleton φ η hck, LinearMap.add_apply, sampleNodalVel_add,
      hφ k μ₂, hη_ki.1 μ₂, add_zero]

/-- **Isolated-pair $4M \times 4M$ identity block of the uncoupled mobility two-body
collocation matrix.** Under `i ≠ k`, mutual singleton contacts `contacts i = {k}` and
`contacts k = {i}`, `IsMobilityOneBody X R_mat φ`, and bidirectional `IsNodalPairCorrection`, the
$(i, k)$ $4M \times 4M$ principal submatrix of `mobilityOneBodyCollocMatrix X R_mat (twoBodyBasis
contacts φ η)` equals the identity matrix. -/
theorem submatrix_mobilityTwoBodyCollocMatrix_pair_eq_one {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {contacts : Fin P → Finset (Fin P)}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η : Fin P → Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {i k : Fin P} (hik : i ≠ k) (hci : contacts i = {k}) (hck : contacts k = {i})
    (hφ : IsMobilityOneBody X R_mat φ)
    (hη_ik : IsNodalPairCorrection X φ η i k) (hη_ki : IsNodalPairCorrection X φ η k i) :
    (mobilityOneBodyCollocMatrix X R_mat (twoBodyBasis contacts φ η)).submatrix
      (Sum.elim (Prod.mk i) (Prod.mk k)) (Sum.elim (Prod.mk i) (Prod.mk k)) = 1 := by
  have hii :
      (mobilityOneBodyCollocMatrix X R_mat (twoBodyBasis contacts φ η)).submatrix
        (Prod.mk i) (Prod.mk i) = 1 := by
    apply matrix_eq_of_mulVec_eq_mob; intro v
    rw [submatrix_mobilityOneBodyCollocMatrix_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Matrix.sub_mulVec, submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_mobility_twoBodyBasis hci hck hφ hη_ik hη_ki v 0).1, add_sub_cancel_right,
      Matrix.one_mulVec]
  have hki :
      (mobilityOneBodyCollocMatrix X R_mat (twoBodyBasis contacts φ η)).submatrix
        (Prod.mk k) (Prod.mk i) = 0 := by
    apply matrix_eq_of_mulVec_eq_mob; intro v
    rw [submatrix_mobilityOneBodyCollocMatrix_offDiag_eq _ _ _ hik.symm,
      submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_mobility_twoBodyBasis hci hck hφ hη_ik hη_ki v 0).2.1, Matrix.zero_mulVec]
  have hik_zero :
      (mobilityOneBodyCollocMatrix X R_mat (twoBodyBasis contacts φ η)).submatrix
        (Prod.mk i) (Prod.mk k) = 0 := by
    apply matrix_eq_of_mulVec_eq_mob; intro v
    rw [submatrix_mobilityOneBodyCollocMatrix_offDiag_eq _ _ _ hik,
      submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_mobility_twoBodyBasis hci hck hφ hη_ik hη_ki 0 v).2.2.1, Matrix.zero_mulVec]
  have hkk :
      (mobilityOneBodyCollocMatrix X R_mat (twoBodyBasis contacts φ η)).submatrix
        (Prod.mk k) (Prod.mk k) = 1 := by
    apply matrix_eq_of_mulVec_eq_mob; intro v
    rw [submatrix_mobilityOneBodyCollocMatrix_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Matrix.sub_mulVec, submatrix_oneBodyCollocMatrix_mulVec,
      (isolatedPair_mobility_twoBodyBasis hci hck hφ hη_ik hη_ki 0 v).2.2.2, add_sub_cancel_right,
      Matrix.one_mulVec]
  ext (ja | ja) (qb | qb)
  · simpa [Matrix.one_apply] using congrFun (congrFun hii ja) qb
  · simpa [Matrix.one_apply] using congrFun (congrFun hik_zero ja) qb
  · simpa [Matrix.one_apply] using congrFun (congrFun hki ja) qb
  · simpa [Matrix.one_apply] using congrFun (congrFun hkk ja) qb

/-- Generalized coupled rigid-body pair collocation residual operator on an isolated pair $(i, k)$:
evaluates $\phi^{(i)}[\mu_i] + \phi^{(k)}[\mu_k] + \eta_{\mathrm{pair}}[\mu_i, \mu_k]$ at the
coarse nodes $X^{(i)}$ and $X^{(k)}$, subtracting the coupled rigid-body boundary ansatz
$(R_{\mathrm{mat}}^{(i)} \mu_i - R_{\mathrm{pair}}^{(i)}(\mu_i, \mu_k),
  R_{\mathrm{mat}}^{(k)} \mu_k - R_{\mathrm{pair}}^{(k)}(\mu_i, \mu_k))$. -/
def coupledMobilityPairOp {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ))
    (i k : Fin P) :
    ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) where
  toFun μpair :=
    (sampleNodalVel (X i)
        (φ i μpair.1 + φ k μpair.2 + η_pair μpair) -
        (R_mat i *ᵥ μpair.1 - R_pair_i μpair),
      sampleNodalVel (X k)
        (φ i μpair.1 + φ k μpair.2 + η_pair μpair) -
        (R_mat k *ᵥ μpair.2 - R_pair_k μpair))
  map_add' μ₁ μ₂ := by
    ext ja
    · simp only [Prod.fst_add, Prod.snd_add, map_add, sampleNodalVel_add, Matrix.mulVec_add,
        Pi.sub_apply, Pi.add_apply]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add, sampleNodalVel_add, Matrix.mulVec_add,
        Pi.sub_apply, Pi.add_apply]
      abel
  map_smul' c μ := by
    ext ja
    · have h1 : sampleNodalVel (X i) (c • φ i μ.1 + c • φ k μ.2 + c • η_pair μ) ja =
          c * sampleNodalVel (X i) (φ i μ.1 + φ k μ.2 + η_pair μ) ja := by
        simp only [sampleNodalVel_add, sampleNodalVel_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mulVec_smul, RingHom.id_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1]
      ring
    · have h2 : sampleNodalVel (X k) (c • φ i μ.1 + c • φ k μ.2 + c • η_pair μ) ja =
          c * sampleNodalVel (X k) (φ i μ.1 + φ k μ.2 + η_pair μ) ja := by
        simp only [sampleNodalVel_add, sampleNodalVel_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mulVec_smul, RingHom.id_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2]
      ring

/-- Definitional unfolding of `coupledMobilityPairOp`. -/
theorem coupledMobilityPairOp_def {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ))
    (i k : Fin P) (μ_i μ_k : Fin M × Fin 2 → ℝ) :
    coupledMobilityPairOp X R_mat φ η_pair R_pair_i R_pair_k i k (μ_i, μ_k) =
      (sampleNodalVel (X i) (φ i μ_i + φ k μ_k + η_pair (μ_i, μ_k)) -
          (R_mat i *ᵥ μ_i - R_pair_i (μ_i, μ_k)),
        sampleNodalVel (X k) (φ i μ_i + φ k μ_k + η_pair (μ_i, μ_k)) -
          (R_mat k *ᵥ μ_k - R_pair_k (μ_i, μ_k))) := rfl

/-- The $4M \times 4M$ matrix $T^{(i\text{-}k)}$ representing `coupledMobilityPairOp` on
$(Fin\,M \times Fin\,2) \oplus (Fin\,M \times Fin\,2)$. -/
def coupledMobilityPairMatrix {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ))
    (i k : Fin P) :
    Matrix ((Fin M × Fin 2) ⊕ (Fin M × Fin 2)) ((Fin M × Fin 2) ⊕ (Fin M × Fin 2)) ℝ :=
  LinearMap.toMatrix'
    ((LinearEquiv.sumArrowLequivProdArrow (Fin M × Fin 2) (Fin M × Fin 2) ℝ ℝ).symm.toLinearMap.comp
      ((coupledMobilityPairOp X R_mat φ η_pair R_pair_i R_pair_k i k).comp
        (LinearEquiv.sumArrowLequivProdArrow (Fin M × Fin 2) (Fin M × Fin 2) ℝ ℝ).toLinearMap))

/-- Applying `coupledMobilityPairMatrix` to `Sum.elim μ_i μ_k` agrees with
`coupledMobilityPairOp`. -/
theorem coupledMobilityPairMatrix_mulVec {P M : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))))
    (η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ))
    (i k : Fin P) (μ_i μ_k : Fin M × Fin 2 → ℝ) :
    coupledMobilityPairMatrix X R_mat φ η_pair R_pair_i R_pair_k i k *ᵥ Sum.elim μ_i μ_k =
      Sum.elim
        (coupledMobilityPairOp X R_mat φ η_pair R_pair_i R_pair_k i k (μ_i, μ_k)).1
        (coupledMobilityPairOp X R_mat φ η_pair R_pair_i R_pair_k i k (μ_i, μ_k)).2 := by
  rw [coupledMobilityPairMatrix, LinearMap.toMatrix'_mulVec]
  ext (ja | ja) <;> rfl

/-- **Coupled rigid-body pair identity theorem.** When $\phi$ satisfies
`IsMobilityOneBody X R_mat φ` and $\eta_{\mathrm{pair}}$ plus
$(R_{\mathrm{pair}}^{(i)}, R_{\mathrm{pair}}^{(k)})$ cancels the cross-body terms
$\phi^{(k)}[\mu_k]$ on $X^{(i)}$ and $\phi^{(i)}[\mu_i]$ on $X^{(k)}$, enforcing the coupled
no-slip ansatz yields `coupledMobilityPairOp ... (μ_i, μ_k) = (μ_i, μ_k)`. -/
theorem coupledMobilityPairOp_eq_id {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ)}
    {i k : Fin P} (hφ : IsMobilityOneBody X R_mat φ)
    (h_i : ∀ μ_i μ_k : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X i) (η_pair (μ_i, μ_k)) + R_pair_i (μ_i, μ_k) =
        -sampleNodalVel (X i) (φ k μ_k))
    (h_k : ∀ μ_i μ_k : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X k) (η_pair (μ_i, μ_k)) + R_pair_k (μ_i, μ_k) =
        -sampleNodalVel (X k) (φ i μ_i))
    (μ_i μ_k : Fin M × Fin 2 → ℝ) :
    coupledMobilityPairOp X R_mat φ η_pair R_pair_i R_pair_k i k (μ_i, μ_k) = (μ_i, μ_k) := by
  rw [coupledMobilityPairOp_def]
  ext ja
  · simp only [sampleNodalVel_add, hφ i μ_i, Pi.add_apply, Pi.sub_apply]
    have hi := congrFun (h_i μ_i μ_k) ja
    simp only [Pi.add_apply, Pi.neg_apply] at hi
    linarith
  · simp only [sampleNodalVel_add, hφ k μ_k, Pi.add_apply, Pi.sub_apply]
    have hk := congrFun (h_k μ_i μ_k) ja
    simp only [Pi.add_apply, Pi.neg_apply] at hk
    linarith

/-- Under the hypotheses of `coupledMobilityPairOp_eq_id`, the $4M \times 4M$ coupled mobility
pair system matrix $T^{(i\text{-}k)}$ equals the exact identity matrix $1$. -/
theorem coupledMobilityPairMatrix_eq_one {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ)}
    {i k : Fin P} (hφ : IsMobilityOneBody X R_mat φ)
    (h_i : ∀ μ_i μ_k : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X i) (η_pair (μ_i, μ_k)) + R_pair_i (μ_i, μ_k) =
        -sampleNodalVel (X i) (φ k μ_k))
    (h_k : ∀ μ_i μ_k : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X k) (η_pair (μ_i, μ_k)) + R_pair_k (μ_i, μ_k) =
        -sampleNodalVel (X k) (φ i μ_i)) :
    coupledMobilityPairMatrix X R_mat φ η_pair R_pair_i R_pair_k i k = 1 := by
  apply matrix_eq_of_mulVec_eq_mob; intro v
  let μ_i : Fin M × Fin 2 → ℝ := fun ja ↦ v (Sum.inl ja)
  let μ_k : Fin M × Fin 2 → ℝ := fun ja ↦ v (Sum.inr ja)
  have hv : v = Sum.elim μ_i μ_k := by ext (ja | ja) <;> rfl
  rw [hv, coupledMobilityPairMatrix_mulVec,
    coupledMobilityPairOp_eq_id hφ h_i h_k μ_i μ_k, Matrix.one_mulVec]

/-- Solving the coupled pair mobility system with completion velocity data
$(-u_0^{(i)}, -u_0^{(k)})$ reduces identically to $\mu_i = -u_0^{(i)}$ and $\mu_k = -u_0^{(k)}$. -/
theorem coupledMobilityPairMatrix_mulVec_eq_iff {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    {R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ}
    {φ : Fin P → ((Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))}
    {η_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ)}
    {i k : Fin P} (hφ : IsMobilityOneBody X R_mat φ)
    (h_i : ∀ μ_i μ_k : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X i) (η_pair (μ_i, μ_k)) + R_pair_i (μ_i, μ_k) =
        -sampleNodalVel (X i) (φ k μ_k))
    (h_k : ∀ μ_i μ_k : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X k) (η_pair (μ_i, μ_k)) + R_pair_k (μ_i, μ_k) =
        -sampleNodalVel (X k) (φ i μ_i))
    (μ_i μ_k u0_i u0_k : Fin M × Fin 2 → ℝ) :
    (sampleNodalVel (X i) (φ i μ_i + φ k μ_k + η_pair (μ_i, μ_k)) =
        R_mat i *ᵥ μ_i - R_pair_i (μ_i, μ_k) - u0_i ∧
      sampleNodalVel (X k) (φ i μ_i + φ k μ_k + η_pair (μ_i, μ_k)) =
        R_mat k *ᵥ μ_k - R_pair_k (μ_i, μ_k) - u0_k) ↔
      (μ_i = -u0_i ∧ μ_k = -u0_k) := by
  have hop := coupledMobilityPairOp_eq_id hφ h_i h_k μ_i μ_k
  rw [coupledMobilityPairOp_def, Prod.mk.injEq] at hop
  constructor
  · rintro ⟨hi, hk⟩
    have hi' : sampleNodalVel (X i) (φ i μ_i + φ k μ_k + η_pair (μ_i, μ_k)) -
        (R_mat i *ᵥ μ_i - R_pair_i (μ_i, μ_k)) = -u0_i := by rw [hi]; abel
    have hk' : sampleNodalVel (X k) (φ i μ_i + φ k μ_k + η_pair (μ_i, μ_k)) -
        (R_mat k *ᵥ μ_k - R_pair_k (μ_i, μ_k)) = -u0_k := by rw [hk]; abel
    exact ⟨hop.1.symm.trans hi', hop.2.symm.trans hk'⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 := eq_add_of_sub_eq hop.1
      rw [h1]; abel
    · have h2 := eq_add_of_sub_eq hop.2
      rw [h2]; abel

end MobilityFramework

end Papers.arxiv_2606_11273
