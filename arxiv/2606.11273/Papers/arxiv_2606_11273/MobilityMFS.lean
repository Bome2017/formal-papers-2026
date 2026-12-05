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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2606_11273.BasisWitnesses
public import Papers.arxiv_2606_11273.StokesGauss

/-!
# Mobility MFS Representation, Completion Flow, and One-Body Preconditioning

This module formalizes Sections 4.1 and 4.2 of `arXiv:2606.11273v1` (under standard Lean axioms):
the recompleted one-body MFS mobility representation via the orthogonal rigid-body projector
$L = K K^+$, rank-at-most-$3$ rigid-body velocity perturbation matrix $\mathcal{R} = -B K^T S_L^+$,
the MFS completion flow $\lambda_0 = K (K^T K)^{-1} \mathrm{ft}$ verified via exact 2D Stokes
Gauss's law, and the equivalence between the recompleted MFS representation, the global block
system, and the one-body right-preconditioned mobility collocation system.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `rigidBodyProj`, `rigidBodyProj_eq_mul_inv`,
  `rigidBodyMatrix_transpose_mul_one_sub_rigidBodyProj`,
  `diskHydrodynamicForce_stokesletSum_one_sub_rigidBodyProj_eq_zero`,
  `diskHydrodynamicTorque_stokesletSum_one_sub_rigidBodyProj_eq_zero`: orthogonal projector
  $L = K K^+ = K (K^T K)^{-1} K^T$ (when `pts` has $\ge 2$ distinct points), transpose
  annihilation $K^T (I - L) = 0$, and vanishing net hydrodynamic force and torque on both the
  enclosing disk and disjoint exterior disks.
* `recompletedMfsMatrix`, `recompletedMfsMatrix_mulVec_mobCompletionStrengths`, `mfsMobRbmMat`,
  `mfsMobRbmMat_rank_le_three`, `mfsMobRbmMat_rank_eq_three_and_range_eq`, `mfsOneBodyExtOp`,
  `mfsOneBodyMobOp`, `isMobilityOneBody_mfsOneBodyMobOp`, `isHomogeneousStokesOn_mfsOneBodyMobOp`:
  recompleted matrix $S_L = P (I - L) + B K^T$, rank-$3$ full-RBM-range matrix $\mathcal{R}$,
  and piecewise-nodal one-body mobility operator $\phi^{(i)}[\mu]$.
* `mobCompletionStrengths`, `mfsMobCompletionFlow`, `mfsMobCompletionPress`,
  `rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths`,
  `diskHydrodynamicForce_mfsMobCompletionFlow`, `diskHydrodynamicTorque_mfsMobCompletionFlow`,
  `one_sub_rigidBodyProj_mulVec_dotProduct_mobCompletionStrengths`: MFS completion flow
  delivering exact prescribed force/torque on disk $i$ and zero on disjoint disks, orthogonal to
  $(I - L)\bar{\lambda}$, and solving the homogeneous Stokes equations on `fluidDomain`.
* `mfsMobRepVel`, `mobCompletionData`, `mobGlobalSystemMatrix`, `mobOneBodyPrecMatrix`,
  `mfsMobRepVel_colloc_eq_iff_mobGlobalSystemMatrix`,
  `mobilityOneBodyCollocMatrix_mfsOneBodyMobOp_eq`, `mobOneBodyPrecMatrix_mulVec_eq_iff`,
  `mobGlobalSystemMatrix_rightPrecond_eq_iff`: equivalence between the MFS velocity representation,
  the global block system, and the one-body preconditioned mobility system.

## Source correspondence

* `\label{s:mob_1b}`, `\label{mob_compflow}` (Section 4.1): `rigidBodyProj`,
  `recompletedMfsMatrix`, `mfsMobRbmMat`, `mfsOneBodyExtOp`, `mfsOneBodyMobOp`,
  `mobCompletionStrengths`, `mfsMobCompletionFlow`, `mfsMobCompletionPress`.
* `\label{sec:one_mob}`, `\label{2esysprec}`
  (Section 4.2): `mfsMobRepVel`, `mobCompletionData`, `mobGlobalSystemMatrix`,
  `mobOneBodyPrecMatrix`, `mfsMobRepVel_colloc_eq_iff_mobGlobalSystemMatrix`,
  `mobilityOneBodyCollocMatrix_mfsOneBodyMobOp_eq`, `mobOneBodyPrecMatrix_mulVec_eq_iff`,
  `mobGlobalSystemMatrix_rightPrecond_eq_iff`.

## Formalization Notes

None (recall the outward-normal traction sign convention documented in
`Papers.arxiv_2606_11273.StokesGauss`: `diskHydrodynamicForce` and `diskHydrodynamicTorque`
measure force and torque exerted by the fluid on the particle, equal to $-\mathrm{ft}$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE

/-! ### Private superposition and matrix helpers -/

section Helpers

private lemma stokesletSumVel_add_lam {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam₁ lam₂ : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ y (lam₁ + lam₂) x =
      stokesletSumVel μ y lam₁ x + stokesletSumVel μ y lam₂ x := by
  simp only [stokesletSumVel_def, Pi.add_apply, planarStokesletVel_add_force,
    Finset.sum_add_distrib]

private lemma stokesletSumVel_smul_lam {ι : Type*} [Fintype ι] (μ c : ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ y (c • lam) x = c • stokesletSumVel μ y lam x := by
  simp only [stokesletSumVel_def, Pi.smul_apply, planarStokesletVel_smul_force, Finset.smul_sum]

private lemma stokesletSumPress_add_lam {ι : Type*} [Fintype ι]
    (y lam₁ lam₂ : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumPress y (lam₁ + lam₂) x =
      stokesletSumPress y lam₁ x + stokesletSumPress y lam₂ x := by
  simp only [stokesletSumPress_def, Pi.add_apply, stokesletPress_add_force, Finset.sum_add_distrib]

private lemma stokesletSumPress_smul_lam {ι : Type*} [Fintype ι] (c : ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumPress y (c • lam) x = c * stokesletSumPress y lam x := by
  simp only [stokesletSumPress_def, Pi.smul_apply, stokesletPress_smul_force, Finset.mul_sum]

private lemma nodalVecEquiv_symm_eq {N : ℕ} (v : Fin N × Fin 2 → ℝ) :
    nodalVecEquiv.symm v = fun n ↦ WithLp.toLp 2 fun b ↦ v (n, b) := by
  ext n b
  rw [nodalVecEquiv_symm_apply]

private lemma isHomogeneousStokesOn_sum_mfs {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {ν : ℝ} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ∀ i ∈ s, IsHomogeneousStokesOn Ω ν (u i) (p i)) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousStokesOn_const Ω ν (0 : EuclideanSpace ℝ (Fin 2)) 0
  | @insert a s hj ih =>
    have ha_sol := isHomogeneousStokesOn_iff.mp (hs a (Finset.mem_insert_self a s))
    have hs_sol := isHomogeneousStokesOn_iff.mp
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    have hsum := ha_sol.add hΩ hs_sol
    rw [add_zero] at hsum
    rw [isHomogeneousStokesOn_iff]
    convert hsum using 1 <;> ext x <;> simp [Finset.sum_insert hj]

private lemma matrix_eq_of_mulVec_eq_mfs {m n : Type*} [Fintype n]
    {A B : Matrix m n ℝ} (h : ∀ v : n → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  have hij := congrFun (h (Pi.single j (1 : ℝ))) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hij
  exact hij

end Helpers

/-! ### Section 4.1: Orthogonal rigid-body projection and recompleted one-body MFS -/

section RecompletedOneBody

/-- Orthogonal projection matrix $L = K K^+ \in \mathbb{R}^{2N \times 2N}$ onto the column space
of the stacked rigid-body matrix $K = \mathrm{rigidBodyMatrix}(\mathrm{pts}, c)$. When
$\mathrm{pts}$ contains at least two distinct points, $L = K (K^T K)^{-1} K^T$. -/
def rigidBodyProj {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  rigidBodyMatrix pts c * (rigidBodyMatrix pts c).pinv

/-- Definitional unfolding of `rigidBodyProj`. -/
theorem rigidBodyProj_def {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyProj pts c = rigidBodyMatrix pts c * (rigidBodyMatrix pts c).pinv := rfl

/-- Explicit normal-equation formula $L = K (K^T K)^{-1} K^T$ whenever `pts` contains at least two
distinct points. -/
theorem rigidBodyProj_eq_mul_inv {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) :
    rigidBodyProj pts c =
      rigidBodyMatrix pts c *
        ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c)⁻¹ *
        (rigidBodyMatrix pts c)ᵀ := by
  rw [rigidBodyProj_def,
    Matrix.pinv_eq_of_mulVec_injective (mulVec_rigidBodyMatrix_injective c hpts),
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Symmetry of the orthogonal rigid-body projector: `Lᵀ = L`. -/
@[simp, grind =]
theorem rigidBodyProj_transpose {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    (rigidBodyProj pts c)ᵀ = rigidBodyProj pts c := by
  rw [rigidBodyProj_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_mul_pinv (rigidBodyMatrix pts c)).eq

/-- Idempotence of the orthogonal rigid-body projector: `L * L = L`. -/
@[simp, grind =]
theorem rigidBodyProj_mul_self {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    rigidBodyProj pts c * rigidBodyProj pts c = rigidBodyProj pts c := by
  rw [rigidBodyProj_def, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self (rigidBodyMatrix pts c)]

/-- Symmetry of the complementary projector `(1 - L)ᵀ = 1 - L`. -/
theorem one_sub_rigidBodyProj_transpose {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    (1 - rigidBodyProj pts c)ᵀ = 1 - rigidBodyProj pts c := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, rigidBodyProj_transpose]

/-- Idempotence of the complementary projector `(1 - L) * (1 - L) = 1 - L`. -/
@[simp, grind =]
theorem one_sub_rigidBodyProj_mul_self {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    (1 - rigidBodyProj pts c) * (1 - rigidBodyProj pts c) = 1 - rigidBodyProj pts c := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, rigidBodyProj_mul_self,
    sub_self, sub_zero]

/-- Annihilation identity $K^T (I - L) = 0$ for the rigid-body constraint matrix $K^T$. -/
@[simp, grind =]
theorem rigidBodyMatrix_transpose_mul_one_sub_rigidBodyProj {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    (rigidBodyMatrix pts c)ᵀ * (1 - rigidBodyProj pts c) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, rigidBodyProj_def, ← Matrix.mul_assoc,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_mul_self_mul_pinv (rigidBodyMatrix pts c), sub_self]

/-- Every projected strength vector `(1 - L) *ᵥ lamBar` lies in $\ker K^T$. -/
theorem rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin N × Fin 2 → ℝ) :
    (rigidBodyMatrix pts c)ᵀ *ᵥ ((1 - rigidBodyProj pts c) *ᵥ lamBar) = 0 := by
  rw [Matrix.mulVec_mulVec, rigidBodyMatrix_transpose_mul_one_sub_rigidBodyProj,
    Matrix.zero_mulVec]

/-- **Zero hydrodynamic force via Stokes Gauss's law.** For $\mu > 0$ and $R^{(i)} > 0$, any
Stokeslet superposition whose source points lie strictly inside disk $i$ and whose strength vector
is projected by $I - L$ exerts zero net hydrodynamic force on disk $i$. -/
theorem diskHydrodynamicForce_stokesletSum_one_sub_rigidBodyProj_eq_zero {P N : ℕ}
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (hpts : ∀ j, ‖pts j - c i‖ < R i) (lamBar : Fin N × Fin 2 → ℝ) :
    let lamHat := nodalVecEquiv.symm ((1 - rigidBodyProj pts (c i)) *ᵥ lamBar)
    diskHydrodynamicForce μ (stokesletSumVel μ pts lamHat) (stokesletSumPress pts lamHat) c R i =
      0 := by
  intro lamHat
  have hneg := rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic hμ c R i hR pts lamHat hpts
  have hlam : (fun ja : Fin N × Fin 2 ↦ lamHat ja.1 ja.2) =
      (1 - rigidBodyProj pts (c i)) *ᵥ lamBar := by
    ext ⟨j, a⟩
    exact nodalVecEquiv_symm_apply _ j a
  rw [hlam, rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj] at hneg
  ext a
  fin_cases a
  · have h0 := congrFun hneg 0
    simp only [Pi.zero_apply, Pi.neg_apply, Matrix.cons_val_zero] at h0
    change (diskHydrodynamicForce μ (stokesletSumVel μ pts lamHat)
      (stokesletSumPress pts lamHat) c R i).ofLp 0 = 0
    linarith
  · have h1 := congrFun hneg 1
    simp only [Pi.zero_apply, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    change (diskHydrodynamicForce μ (stokesletSumVel μ pts lamHat)
      (stokesletSumPress pts lamHat) c R i).ofLp 1 = 0
    linarith

/-- **Zero hydrodynamic torque via Stokes Gauss's law.** Under the hypotheses of
`diskHydrodynamicForce_stokesletSum_one_sub_rigidBodyProj_eq_zero`, the projected Stokeslet
superposition exerts zero net hydrodynamic torque on disk $i$. -/
theorem diskHydrodynamicTorque_stokesletSum_one_sub_rigidBodyProj_eq_zero {P N : ℕ}
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (hpts : ∀ j, ‖pts j - c i‖ < R i) (lamBar : Fin N × Fin 2 → ℝ) :
    let lamHat := nodalVecEquiv.symm ((1 - rigidBodyProj pts (c i)) *ᵥ lamBar)
    diskHydrodynamicTorque μ (stokesletSumVel μ pts lamHat) (stokesletSumPress pts lamHat) c R i =
      0 := by
  intro lamHat
  have hneg := rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic hμ c R i hR pts lamHat hpts
  have hlam : (fun ja : Fin N × Fin 2 ↦ lamHat ja.1 ja.2) =
      (1 - rigidBodyProj pts (c i)) *ᵥ lamBar := by
    ext ⟨j, a⟩
    exact nodalVecEquiv_symm_apply _ j a
  rw [hlam, rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj] at hneg
  have h2 := congrFun hneg 2
  simp only [Pi.zero_apply, Pi.neg_apply, Matrix.cons_val] at h2
  linarith

/-- **Zero hydrodynamic force and torque on disjoint exterior disks.** When all sources `pts`
lie strictly outside closed disk $k$ ($R^{(k)} < \|\mathrm{pts}_j - c^{(k)}\|$), the projected
Stokeslet superposition exerts zero force and zero torque on disk $k$. -/
theorem diskHydrodynamicForce_torque_stokesletSum_one_sub_rigidBodyProj_exterior_eq_zero
    {P N : ℕ} {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i k : Fin P) (hRk : 0 < R k) (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (hpts : ∀ j, R k < ‖pts j - c k‖) (lamBar : Fin N × Fin 2 → ℝ) :
    let lamHat := nodalVecEquiv.symm ((1 - rigidBodyProj pts (c i)) *ᵥ lamBar)
    diskHydrodynamicForce μ (stokesletSumVel μ pts lamHat)
        (stokesletSumPress pts lamHat) c R k = 0 ∧
      diskHydrodynamicTorque μ (stokesletSumVel μ pts lamHat)
        (stokesletSumPress pts lamHat) c R k = 0 :=
  ⟨diskHydrodynamicForce_stokesletSum_of_lt_norm hμ c R k hRk pts _ hpts,
    diskHydrodynamicTorque_stokesletSum_of_lt_norm hμ c R k hRk pts _ hpts⟩

/-- Recompleted one-body MFS matrix $S_L = S(X, Y)(I - L) + B K^T \in \mathbb{R}^{2M \times 2N}$
matching `\eqref{SL}`. -/
def recompletedMfsMatrix {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M × Fin 2) (Fin N × Fin 2) ℝ :=
  mfsBlockMatrix μ X Y * (1 - rigidBodyProj Y c) +
    rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ

/-- Definitional unfolding of `recompletedMfsMatrix`. -/
theorem recompletedMfsMatrix_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    recompletedMfsMatrix μ X Y c =
      mfsBlockMatrix μ X Y * (1 - rigidBodyProj Y c) +
        rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ := rfl

/-- Action of `recompletedMfsMatrix` on a strength vector `lamBar`. -/
theorem recompletedMfsMatrix_mulVec {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin N × Fin 2 → ℝ) :
    recompletedMfsMatrix μ X Y c *ᵥ lamBar =
      mfsBlockMatrix μ X Y *ᵥ ((1 - rigidBodyProj Y c) *ᵥ lamBar) +
        rigidBodyMatrix X c *ᵥ ((rigidBodyMatrix Y c)ᵀ *ᵥ lamBar) := by
  rw [recompletedMfsMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Rank-at-most-$3$ rigid-body velocity perturbation matrix
$\mathcal{R} = -B K^T S_L^+ \in \mathbb{R}^{2M \times 2M}$ formed using the TSVD pseudoinverse
`truncSvdPinv tol` of `recompletedMfsMatrix`. -/
def mfsMobRbmMat {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
  -(rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ * (recompletedMfsMatrix μ X Y c).truncSvdPinv tol)

/-- Definitional unfolding of `mfsMobRbmMat`. -/
theorem mfsMobRbmMat_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    mfsMobRbmMat μ X Y c tol =
      -(rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ *
        (recompletedMfsMatrix μ X Y c).truncSvdPinv tol) := rfl

/-- For nonpositive tolerance `tol ≤ 0`, `mfsMobRbmMat` uses the exact Moore–Penrose pseudoinverse
`S_L.pinv`. -/
theorem mfsMobRbmMat_eq_pinv_of_nonpos {M N : ℕ} (μ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) {tol : ℝ} (htol : tol ≤ 0) :
    mfsMobRbmMat μ X Y c tol =
      -(rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ * (recompletedMfsMatrix μ X Y c).pinv) := by
  rw [mfsMobRbmMat_def, Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol]

/-- **Rank and column-space bound for `mfsMobRbmMat`.** For every tolerance `tol`,
`mfsMobRbmMat` has rank at most $3$ and maps every boundary density $\mu$ into the column space of
$B = \mathrm{rigidBodyMatrix}(X, c)$. -/
theorem mfsMobRbmMat_rank_le_three {M N : ℕ} (μ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    (mfsMobRbmMat μ X Y c tol).rank ≤ 3 ∧
      ∀ v : Fin M × Fin 2 → ℝ,
        mfsMobRbmMat μ X Y c tol *ᵥ v ∈ LinearMap.range (rigidBodyMatrix X c).mulVecLin := by
  refine rank_le_three_of_eq_mul
    (W := -((rigidBodyMatrix Y c)ᵀ * (recompletedMfsMatrix μ X Y c).truncSvdPinv tol)) ?_
  rw [mfsMobRbmMat_def, Matrix.mul_neg, Matrix.mul_assoc]

/-- Exterior one-body MFS Stokeslet velocity operator
$u_{\mathrm{ext}}[\mu](x) = \mathbb{S}(x, Y) (I - L) S_L^+ \mu$ from `\eqref{1body_mob}`. -/
def mfsOneBodyExtOp {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun v x :=
    stokesletSumVel μ Y
      (nodalVecEquiv.symm
        ((1 - rigidBodyProj Y c) *ᵥ ((recompletedMfsMatrix μ X Y c).truncSvdPinv tol *ᵥ v)))
      x
  map_add' v₁ v₂ := by
    ext x a
    simp only [Matrix.mulVec_add, map_add, stokesletSumVel_add_lam, Pi.add_apply, PiLp.add_apply]
  map_smul' r v := by
    ext x a
    simp only [Matrix.mulVec_smul, map_smul, stokesletSumVel_smul_lam, Pi.smul_apply,
      PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]

/-- Pointwise evaluation formula for `mfsOneBodyExtOp`. -/
theorem mfsOneBodyExtOp_apply {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (v : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfsOneBodyExtOp μ X Y c tol v x =
      stokesletSumVel μ Y
        (nodalVecEquiv.symm
          ((1 - rigidBodyProj Y c) *ᵥ ((recompletedMfsMatrix μ X Y c).truncSvdPinv tol *ᵥ v)))
        x := rfl

/-- Associated pressure field of `mfsOneBodyExtOp` and `mfsOneBodyMobOp`. -/
def mfsOneBodyExtPress {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (v : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stokesletSumPress Y
    (nodalVecEquiv.symm
      ((1 - rigidBodyProj Y c) *ᵥ ((recompletedMfsMatrix μ X Y c).truncSvdPinv tol *ᵥ v)))
    x

/-- Definitional unfolding of `mfsOneBodyExtPress`. -/
theorem mfsOneBodyExtPress_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (v : Fin M × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfsOneBodyExtPress μ X Y c tol v x =
      stokesletSumPress Y
        (nodalVecEquiv.symm
          ((1 - rigidBodyProj Y c) *ᵥ ((recompletedMfsMatrix μ X Y c).truncSvdPinv tol *ᵥ v)))
        x := rfl

/-- Vanishing net hydrodynamic force and torque of `mfsOneBodyExtOp` on its enclosing disk $i$. -/
theorem mfsOneBodyExtOp_hydrodynamic_zero {P M N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) (hR : 0 < R i)
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (hY : ∀ j, ‖Y j - c i‖ < R i) (tol : ℝ) (v : Fin M × Fin 2 → ℝ) :
    diskHydrodynamicForce μ (mfsOneBodyExtOp μ X Y (c i) tol v)
        (mfsOneBodyExtPress μ X Y (c i) tol v) c R i = 0 ∧
      diskHydrodynamicTorque μ (mfsOneBodyExtOp μ X Y (c i) tol v)
        (mfsOneBodyExtPress μ X Y (c i) tol v) c R i = 0 :=
  ⟨diskHydrodynamicForce_stokesletSum_one_sub_rigidBodyProj_eq_zero hμ c R i hR Y hY _,
    diskHydrodynamicTorque_stokesletSum_one_sub_rigidBodyProj_eq_zero hμ c R i hR Y hY _⟩

/-- Vanishing net hydrodynamic force and torque of `mfsOneBodyExtOp` on any exterior disk $k$. -/
theorem mfsOneBodyExtOp_hydrodynamic_exterior_zero {P M N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i k : Fin P) (hRk : 0 < R k)
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (hY : ∀ j, R k < ‖Y j - c k‖) (tol : ℝ) (v : Fin M × Fin 2 → ℝ) :
    diskHydrodynamicForce μ (mfsOneBodyExtOp μ X Y (c i) tol v)
        (mfsOneBodyExtPress μ X Y (c i) tol v) c R k = 0 ∧
      diskHydrodynamicTorque μ (mfsOneBodyExtOp μ X Y (c i) tol v)
        (mfsOneBodyExtPress μ X Y (c i) tol v) c R k = 0 :=
  diskHydrodynamicForce_torque_stokesletSum_one_sub_rigidBodyProj_exterior_eq_zero
    hμ c R i k hRk Y hY _

/-- Piecewise-nodal MFS one-body mobility operator $\phi^{(i)}[\mu]$ (`\eqref{1body_mob}`), equal
to $\mu_m + (\mathcal{R} \mu)_m$ at each collocation node $X_m$ and equal to `mfsOneBodyExtOp` off
`Set.range X`. -/
def mfsOneBodyMobOp {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  piecewiseNodalBasisOp X (mfsMobRbmMat μ X Y c tol) (mfsOneBodyExtOp μ X Y c tol)

/-- Definitional unfolding of `mfsOneBodyMobOp`. -/
theorem mfsOneBodyMobOp_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    mfsOneBodyMobOp μ X Y c tol =
      piecewiseNodalBasisOp X (mfsMobRbmMat μ X Y c tol) (mfsOneBodyExtOp μ X Y c tol) := rfl

/-- Off the coarse collocation nodes (`x ∉ Set.range X`), `mfsOneBodyMobOp` evaluates the
projected interior Stokeslet expansion `mfsOneBodyExtOp`. -/
theorem mfsOneBodyMobOp_apply_of_notMem {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (v : Fin M × Fin 2 → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Set.range X) :
    mfsOneBodyMobOp μ X Y c tol v x = mfsOneBodyExtOp μ X Y c tol v x :=
  piecewiseNodalBasisOp_apply_of_notMem X (mfsMobRbmMat μ X Y c tol)
    (mfsOneBodyExtOp μ X Y c tol) v hx

/-- At each coarse collocation node `X j` of an injective node family, `mfsOneBodyMobOp`
evaluates to $\mu_j + (\mathcal{R}\mu)_j$. -/
theorem mfsOneBodyMobOp_apply_node {M N : ℕ} (μ : ℝ) {X : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX : Function.Injective X) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (v : Fin M × Fin 2 → ℝ) (j : Fin M) :
    mfsOneBodyMobOp μ X Y c tol v (X j) =
      WithLp.toLp 2 fun a ↦ v (j, a) + (mfsMobRbmMat μ X Y c tol *ᵥ v) (j, a) :=
  piecewiseNodalBasisOp_apply_node hX (mfsMobRbmMat μ X Y c tol) (mfsOneBodyExtOp μ X Y c tol) v j

/-- When every body's coarse node map `X i` is injective, the family of operators `mfsOneBodyMobOp`
satisfies `IsMobilityOneBody` with perturbation matrices `mfsMobRbmMat`. -/
theorem isMobilityOneBody_mfsOneBodyMobOp {P M N : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i : Fin P, Function.Injective (X i))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) :
    IsMobilityOneBody X (fun i ↦ mfsMobRbmMat μ (X i) (Y i) (c i) tol)
      (fun i ↦ mfsOneBodyMobOp μ (X i) (Y i) (c i) tol) :=
  isMobilityOneBody_piecewiseNodalBasisOp hX _ _

/-- On any open set $\Omega$ disjoint from both `Set.range X` and `Set.range Y`,
`(mfsOneBodyMobOp ..., mfsOneBodyExtPress ...)` solves the homogeneous classical Stokes system
for $\mu > 0$. -/
theorem isHomogeneousStokesOn_mfsOneBodyMobOp_of_isOpen {M N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {X : Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ x ∈ Ω, x ∉ Set.range X)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j ∉ Ω)
    (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (v : Fin M × Fin 2 → ℝ) :
    IsHomogeneousStokesOn Ω μ (mfsOneBodyMobOp μ X Y c tol v)
      (mfsOneBodyExtPress μ X Y c tol v) :=
  isHomogeneousStokesOn_piecewiseNodalBasisOp hΩ hX _
    (isHomogeneousStokesOn_stokesletSum_of_isOpen hμ Y _ hΩ hY)

/-- **Exterior Stokes PDE satisfaction of `mfsOneBodyMobOp` on `fluidDomain c R`.** When $\mu > 0$,
all source points `Y` lie in `particleClosureUnion c R`, and all collocation nodes `X` lie outside
`fluidDomain c R`, `(mfsOneBodyMobOp ..., mfsOneBodyExtPress ...)` solves the homogeneous classical
Stokes system on `fluidDomain c R`. -/
theorem isHomogeneousStokesOn_mfsOneBodyMobOp {P M N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {X : Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ m, X m ∈ particleClosureUnion c R)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j ∈ particleClosureUnion c R)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (v : Fin M × Fin 2 → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsOneBodyMobOp μ X Y c₀ tol v)
      (mfsOneBodyExtPress μ X Y c₀ tol v) :=
  isHomogeneousStokesOn_piecewiseNodalBasisOp (isOpen_fluidDomain c R)
    (fun _ hx ⟨m, hm⟩ ↦ (fluidDomain_def c R ▸ hx) (hm ▸ hX m)) _
    (isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R Y _ hY)

/-! ### Completion flow and exact Stokes Gauss's law -/

/-- Completion flow source strengths $\lambda_0 = K (K^T K)^{-1} \mathrm{ft}$ solving
$K^T \lambda_0 = \mathrm{ft}$ for prescribed force and torque coordinates $\mathrm{ft} = (f_0, f_1,
t)$. -/
def mobCompletionStrengths {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) : Fin N × Fin 2 → ℝ :=
  rigidBodyMatrix pts c *ᵥ (((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c)⁻¹ *ᵥ ft)

/-- Definitional unfolding of `mobCompletionStrengths`. -/
theorem mobCompletionStrengths_def {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) :
    mobCompletionStrengths pts c ft =
      rigidBodyMatrix pts c *ᵥ (((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c)⁻¹ *ᵥ ft) := rfl

/-- Exact force-and-torque summation $K^T \lambda_0 = \mathrm{ft}$ whenever `pts` contains at least
two distinct source points. -/
@[simp, grind =]
theorem rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths {N : ℕ}
    {pts : Fin N → EuclideanSpace ℝ (Fin 2)} (c : EuclideanSpace ℝ (Fin 2))
    (hpts : ∃ j₁ j₂, pts j₁ ≠ pts j₂) (ft : Fin 3 → ℝ) :
    (rigidBodyMatrix pts c)ᵀ *ᵥ mobCompletionStrengths pts c ft = ft := by
  have hdet : IsUnit ((rigidBodyMatrix pts c)ᵀ * rigidBodyMatrix pts c).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rigidBodyMatrix_gram c hpts)
  rw [mobCompletionStrengths_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Complementary projector `(1 - L)` annihilates every completion strength vector `K a`. -/
@[simp, grind =]
theorem one_sub_rigidBodyProj_mulVec_mobCompletionStrengths {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) :
    (1 - rigidBodyProj pts c) *ᵥ mobCompletionStrengths pts c ft = 0 := by
  have hL (z : Fin 3 → ℝ) :
      (rigidBodyMatrix pts c * (rigidBodyMatrix pts c).pinv) *ᵥ
        (rigidBodyMatrix pts c *ᵥ z) = rigidBodyMatrix pts c *ᵥ z :=
    (Matrix.mulVec_mulVec z _ _).trans (by rw [Matrix.mul_pinv_mul_self])
  rw [mobCompletionStrengths_def, Matrix.sub_mulVec, Matrix.one_mulVec, rigidBodyProj_def, hL,
    sub_self]

/-- **Exact action of `recompletedMfsMatrix` on completion strengths.** When `pts` has at least
two distinct source points, applying $S_L = P(I - L) + B K^T$ to `mobCompletionStrengths pts c ft`
recovers $B \, \mathrm{ft}$ identically. -/
theorem recompletedMfsMatrix_mulVec_mobCompletionStrengths {M N : ℕ} (μ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) {Y : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (hY : ∃ j₁ j₂, Y j₁ ≠ Y j₂) (ft : Fin 3 → ℝ) :
    recompletedMfsMatrix μ X Y c *ᵥ mobCompletionStrengths Y c ft = rigidBodyMatrix X c *ᵥ ft := by
  rw [recompletedMfsMatrix_mulVec, one_sub_rigidBodyProj_mulVec_mobCompletionStrengths,
    Matrix.mulVec_zero, zero_add, rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths c hY ft]

/-- **Exact rank 3 and RBM range identity for `mfsMobRbmMat` (`main.tex:1077`,
`\eqref{1body_mob}`).** Whenever `tol ≤ 0`, `Y` contains at least two distinct source points, and
`recompletedMfsMatrix` has injective `mulVec`, the perturbation matrix `mfsMobRbmMat` satisfies
`rank = 3`, its column space coincides with the full rigid-body velocity space
`LinearMap.range (rigidBodyMatrix X c).mulVecLin`, and `mfsMobRbmMat ≠ 0`. -/
theorem mfsMobRbmMat_rank_eq_three_and_range_eq {M N : ℕ} (μ : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) {Y : Fin N → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) {tol : ℝ} (htol : tol ≤ 0)
    (hY : ∃ j₁ j₂, Y j₁ ≠ Y j₂)
    (hSL : Function.Injective (recompletedMfsMatrix μ X Y c).mulVec) :
    (mfsMobRbmMat μ X Y c tol).rank = 3 ∧
      LinearMap.range (mfsMobRbmMat μ X Y c tol).mulVecLin =
        LinearMap.range (rigidBodyMatrix X c).mulVecLin ∧
      mfsMobRbmMat μ X Y c tol ≠ 0 := by
  set SL := recompletedMfsMatrix μ X Y c
  set B := rigidBodyMatrix X c
  set W : Matrix (Fin 3) (Fin M × Fin 2) ℝ := (rigidBodyMatrix Y c)ᵀ * SL.truncSvdPinv tol
  have hnegR : -mfsMobRbmMat μ X Y c tol = B * W := by
    rw [mfsMobRbmMat_def, neg_neg, Matrix.mul_assoc]
  have hpinv_left : ∀ lam : Fin N × Fin 2 → ℝ, SL.truncSvdPinv tol *ᵥ (SL *ᵥ lam) = lam := by
    intro lam
    have hunit : IsUnit (SLᴴ * SL) :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective SL).mpr hSL
    have hdet : IsUnit (SLᴴ * SL).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol, Matrix.pinv_eq_of_mulVec_injective hSL,
      Matrix.mulVec_mulVec, Matrix.mul_assoc ((SLᴴ * SL)⁻¹) SLᴴ SL,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hWB : W * B = 1 := by
    refine matrix_eq_of_mulVec_eq_mfs fun q ↦ ?_
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    dsimp [W]
    rw [← Matrix.mulVec_mulVec, ← recompletedMfsMatrix_mulVec_mobCompletionStrengths μ X c hY q,
      hpinv_left, rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths c hY q]
  obtain ⟨hrank_neg, hrange_neg⟩ := rank_eq_three_and_range_eq_of_mul_eq_one hnegR hWB
  have hrange_neg_eq :
      LinearMap.range (-mfsMobRbmMat μ X Y c tol).mulVecLin =
        LinearMap.range (mfsMobRbmMat μ X Y c tol).mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      change mfsMobRbmMat μ X Y c tol *ᵥ (-x) = -mfsMobRbmMat μ X Y c tol *ᵥ x
      rw [Matrix.mulVec_neg, Matrix.neg_mulVec]
    · rintro ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      change -mfsMobRbmMat μ X Y c tol *ᵥ (-x) = mfsMobRbmMat μ X Y c tol *ᵥ x
      rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  have hrank : (mfsMobRbmMat μ X Y c tol).rank = 3 := by
    change Module.finrank ℝ (LinearMap.range (mfsMobRbmMat μ X Y c tol).mulVecLin) = 3
    rw [← hrange_neg_eq]
    exact hrank_neg
  have hrange : LinearMap.range (mfsMobRbmMat μ X Y c tol).mulVecLin =
      LinearMap.range B.mulVecLin := by
    rw [← hrange_neg_eq]
    exact hrange_neg
  have hnz : mfsMobRbmMat μ X Y c tol ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    norm_num at hrank
  exact ⟨hrank, hrange, hnz⟩

/-- MFS completion velocity field $C^{(i)}[f, t](x) = \mathbb{S}(x, Y^{(i)}) \lambda_0^{(i)}$. -/
def mfsMobCompletionFlow {N : ℕ} (μ : ℝ) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  stokesletSumVel μ Y (nodalVecEquiv.symm (mobCompletionStrengths Y c ft)) x

/-- Definitional unfolding of `mfsMobCompletionFlow`. -/
theorem mfsMobCompletionFlow_def {N : ℕ} (μ : ℝ) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfsMobCompletionFlow μ Y c ft x =
      stokesletSumVel μ Y (nodalVecEquiv.symm (mobCompletionStrengths Y c ft)) x := rfl

/-- MFS completion pressure field associated with `mfsMobCompletionFlow`. -/
def mfsMobCompletionPress {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stokesletSumPress Y (nodalVecEquiv.symm (mobCompletionStrengths Y c ft)) x

/-- Definitional unfolding of `mfsMobCompletionPress`. -/
theorem mfsMobCompletionPress_def {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfsMobCompletionPress Y c ft x =
      stokesletSumPress Y (nodalVecEquiv.symm (mobCompletionStrengths Y c ft)) x := rfl

/-- **Exact hydrodynamic force of the MFS completion flow.** For $\mu > 0$, $R^{(i)} > 0$, and at
least two distinct sources strictly inside disk $i$, `mfsMobCompletionFlow` delivers outward-normal
traction force `-(WithLp.toLp 2 ![ft 0, ft 1])` on disk $i$ (corresponding to force
`(ft 0, ft 1)` exerted by particle $i$ on the fluid). -/
theorem diskHydrodynamicForce_mfsMobCompletionFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) (hR : 0 < R i)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY_in : ∀ j, ‖Y j - c i‖ < R i)
    (hY_ne : ∃ j₁ j₂, Y j₁ ≠ Y j₂) (ft : Fin 3 → ℝ) :
    diskHydrodynamicForce μ (mfsMobCompletionFlow μ Y (c i) ft)
        (mfsMobCompletionPress Y (c i) ft) c R i =
      -(WithLp.toLp 2 ![ft 0, ft 1]) := by
  have hneg := rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic hμ c R i hR Y
    (nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft)) hY_in
  have hlam : (fun ja : Fin N × Fin 2 ↦
        nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft) ja.1 ja.2) =
      mobCompletionStrengths Y (c i) ft := by
    ext ⟨j, a⟩
    exact nodalVecEquiv_symm_apply _ j a
  rw [hlam, rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths (c i) hY_ne ft] at hneg
  rw [funext (mfsMobCompletionFlow_def μ Y (c i) ft),
    funext (mfsMobCompletionPress_def Y (c i) ft)]
  ext a
  fin_cases a
  · have h0 := congrFun hneg 0
    simp only [Pi.neg_apply, Matrix.cons_val_zero] at h0
    change (diskHydrodynamicForce μ (stokesletSumVel μ Y
        (nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft)))
        (stokesletSumPress Y
          (nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft))) c R i).ofLp 0 =
      (-(WithLp.toLp 2 ![ft 0, ft 1])).ofLp 0
    simp only [PiLp.neg_apply, Matrix.cons_val_zero]
    linarith
  · have h1 := congrFun hneg 1
    simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    change (diskHydrodynamicForce μ (stokesletSumVel μ Y
        (nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft)))
        (stokesletSumPress Y
          (nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft))) c R i).ofLp 1 =
      (-(WithLp.toLp 2 ![ft 0, ft 1])).ofLp 1
    simp only [PiLp.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

/-- **Exact hydrodynamic torque of the MFS completion flow.** Under the hypotheses of
`diskHydrodynamicForce_mfsMobCompletionFlow`, `mfsMobCompletionFlow` delivers outward-normal
torque `-(ft 2)` on disk $i$. -/
theorem diskHydrodynamicTorque_mfsMobCompletionFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (i : Fin P) (hR : 0 < R i)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY_in : ∀ j, ‖Y j - c i‖ < R i)
    (hY_ne : ∃ j₁ j₂, Y j₁ ≠ Y j₂) (ft : Fin 3 → ℝ) :
    diskHydrodynamicTorque μ (mfsMobCompletionFlow μ Y (c i) ft)
        (mfsMobCompletionPress Y (c i) ft) c R i =
      -(ft 2) := by
  have hneg := rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic hμ c R i hR Y
    (nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft)) hY_in
  have hlam : (fun ja : Fin N × Fin 2 ↦
        nodalVecEquiv.symm (mobCompletionStrengths Y (c i) ft) ja.1 ja.2) =
      mobCompletionStrengths Y (c i) ft := by
    ext ⟨j, a⟩
    exact nodalVecEquiv_symm_apply _ j a
  rw [hlam, rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths (c i) hY_ne ft] at hneg
  have h2 := congrFun hneg 2
  simp only [Pi.neg_apply, Matrix.cons_val] at h2
  rw [funext (mfsMobCompletionFlow_def μ Y (c i) ft),
    funext (mfsMobCompletionPress_def Y (c i) ft)]
  linarith

/-- Vanishing hydrodynamic force and torque of `mfsMobCompletionFlow` on any exterior disk $k$
whose closed ball avoids all sources `Y`. -/
theorem diskHydrodynamicForce_torque_mfsMobCompletionFlow_exterior {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (k : Fin P) (hRk : 0 < R k)
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (hY_out : ∀ j, R k < ‖Y j - c k‖)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) :
    diskHydrodynamicForce μ (mfsMobCompletionFlow μ Y c₀ ft)
        (mfsMobCompletionPress Y c₀ ft) c R k = 0 ∧
      diskHydrodynamicTorque μ (mfsMobCompletionFlow μ Y c₀ ft)
        (mfsMobCompletionPress Y c₀ ft) c R k = 0 :=
  ⟨diskHydrodynamicForce_stokesletSum_of_lt_norm hμ c R k hRk Y _ hY_out,
    diskHydrodynamicTorque_stokesletSum_of_lt_norm hμ c R k hRk Y _ hY_out⟩

/-- **Exact orthogonality of projected and completion strengths:**
$((I - L)\bar{\lambda}) \cdot \lambda_0 = 0$. -/
theorem one_sub_rigidBodyProj_mulVec_dotProduct_mobCompletionStrengths {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin N × Fin 2 → ℝ) (ft : Fin 3 → ℝ) :
    ((1 - rigidBodyProj Y c) *ᵥ lamBar) ⬝ᵥ mobCompletionStrengths Y c ft = 0 := by
  rw [mobCompletionStrengths_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj, zero_dotProduct]

/-- **Exterior Stokes PDE satisfaction of the MFS completion flow on `fluidDomain c R`.** -/
theorem isHomogeneousStokesOn_mfsMobCompletionFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {Y : Fin N → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j ∈ particleClosureUnion c R)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (ft : Fin 3 → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsMobCompletionFlow μ Y c₀ ft)
      (mfsMobCompletionPress Y c₀ ft) :=
  isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R Y _ hY

end RecompletedOneBody

/-! ### Section 4.2: Equivalence with one-body preconditioning -/

section OneBodyPreconditioning

/-- Global $P$-body MFS mobility velocity representation (`\eqref{mob}`):
$u(x) = \sum_{i = 1}^P \mathbb{S}(x, Y^{(i)}) \big((I - L^{(i)})\bar{\lambda}^{(i)} +
\lambda_0^{(i)}\big)$. -/
def mfsMobRepVel {P N : ℕ} (μ : ℝ)
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (lamBar lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin P,
    stokesletSumVel μ (Y i)
      (nodalVecEquiv.symm ((1 - rigidBodyProj (Y i) (c i)) *ᵥ lamBar i + lam0 i)) x

/-- Definitional unfolding of `mfsMobRepVel`. -/
theorem mfsMobRepVel_def {P N : ℕ} (μ : ℝ)
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (lamBar lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfsMobRepVel μ Y c lamBar lam0 x =
      ∑ i : Fin P, stokesletSumVel μ (Y i)
        (nodalVecEquiv.symm ((1 - rigidBodyProj (Y i) (c i)) *ᵥ lamBar i + lam0 i)) x := rfl

/-- Associated pressure field of `mfsMobRepVel`. -/
def mfsMobRepPress {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (lamBar lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin P,
    stokesletSumPress (Y i)
      (nodalVecEquiv.symm ((1 - rigidBodyProj (Y i) (c i)) *ᵥ lamBar i + lam0 i)) x

/-- Definitional unfolding of `mfsMobRepPress`. -/
theorem mfsMobRepPress_def {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (lamBar lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mfsMobRepPress Y c lamBar lam0 x =
      ∑ i : Fin P, stokesletSumPress (Y i)
        (nodalVecEquiv.symm ((1 - rigidBodyProj (Y i) (c i)) *ᵥ lamBar i + lam0 i)) x := rfl

/-- On `fluidDomain c R`, `(mfsMobRepVel ..., mfsMobRepPress ...)` solves the homogeneous classical
Stokes equations whenever $\mu > 0$ and all sources lie in `particleClosureUnion c R`. -/
theorem isHomogeneousStokesOn_mfsMobRepVel {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (hY : ∀ i j, Y i j ∈ particleClosureUnion c R)
    (lamBar lam0 : Fin P → Fin N × Fin 2 → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsMobRepVel μ Y c lamBar lam0)
      (mfsMobRepPress Y c lamBar lam0) :=
  isHomogeneousStokesOn_sum_mfs (isOpen_fluidDomain c R) Finset.univ fun i _ ↦
    isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R (Y i) _ (hY i)

/-- Away from every coarse collocation node (`∀ i, x ∉ Set.range (X i)`), `mfsMobRepVel` with
$\bar{\lambda}^{(i)} = (S_L^{(i)})^+ \mu^{(i)}$ and
$\lambda_0^{(i)} = \mathrm{mobCompletionStrengths}$ agrees pointwise with `mobilityOneBodyFlow`.
-/
theorem mfsMobRepVel_eq_mobilityOneBodyFlow_of_notMem {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (v : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ i : Fin P, x ∉ Set.range (X i)) :
    mfsMobRepVel μ Y c
        (fun i ↦ (recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol *ᵥ v i)
        (fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i)) x =
      mobilityOneBodyFlow (fun i ↦ mfsOneBodyMobOp μ (X i) (Y i) (c i) tol)
        (fun i ↦ mfsMobCompletionFlow μ (Y i) (c i)) v ft x := by
  rw [mfsMobRepVel_def, mobilityOneBodyFlow_def, oneBodyFlow_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, stokesletSumVel_add_lam, mfsOneBodyMobOp_apply_of_notMem _ _ _ _ _ _ (hx i)]
  rfl

/-- Completion-flow surface velocity vector $u_0^{(k)} = \sum_{i = 1}^P \mathbb{S}(X^{(k)}, Y^{(i)})
\lambda_0^{(i)}$ (`\eqref{u0_def}`). -/
def mobCompletionData {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) (k : Fin P) : Fin M × Fin 2 → ℝ :=
  ∑ i : Fin P, mfsBlockMatrix μ (X k) (Y i) *ᵥ lam0 i

/-- Definitional unfolding of `mobCompletionData`. -/
theorem mobCompletionData_def {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) (k : Fin P) :
    mobCompletionData μ X Y lam0 k = ∑ i : Fin P, mfsBlockMatrix μ (X k) (Y i) *ᵥ lam0 i := rfl

/-- When $\lambda_0^{(i)} = \mathrm{mobCompletionStrengths}(Y^{(i)}, c^{(i)}, \mathrm{ft}_i)$,
`mobCompletionData` equals `sampleNodalVel (X k)` of the summed completion flows
$\sum_i C^{(i)}[\mathrm{ft}_i]$. -/
theorem mobCompletionData_eq_sampleNodalVel {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (ft : Fin P → Fin 3 → ℝ) (k : Fin P) :
    mobCompletionData μ X Y (fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i)) k =
      sampleNodalVel (X k) (fun x ↦ ∑ i : Fin P, mfsMobCompletionFlow μ (Y i) (c i) (ft i) x) := by
  ext ⟨m, a⟩
  rw [mobCompletionData_def, sampleNodalVel_apply, Finset.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mfsBlockMatrix_mulVec, mfsMobCompletionFlow_def, nodalVecEquiv_symm_eq]

/-- Global $2PM \times 2PN$ MFS mobility system matrix (`\eqref{tosolve}`), with diagonal blocks
`recompletedMfsMatrix` ($S^{(kk)} (I - L_k) + B_k K_k^T$) and off-diagonal blocks
$S^{(ki)} (I - L_i)$. -/
def mobGlobalSystemMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
  Matrix.of fun kja inb ↦
    if kja.1 = inb.1 then
      recompletedMfsMatrix μ (X kja.1) (Y inb.1) (c inb.1) kja.2 inb.2
    else
      ((mfsBlockMatrix μ (X kja.1) (Y inb.1) * (1 - rigidBodyProj (Y inb.1) (c inb.1)) :
        Matrix (Fin M × Fin 2) (Fin N × Fin 2) ℝ)) kja.2 inb.2

/-- Definitional unfolding of `mobGlobalSystemMatrix`. -/
theorem mobGlobalSystemMatrix_def {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) :
    mobGlobalSystemMatrix μ X Y c = Matrix.of fun kja inb ↦
      if kja.1 = inb.1 then
        recompletedMfsMatrix μ (X kja.1) (Y inb.1) (c inb.1) kja.2 inb.2
      else
        ((mfsBlockMatrix μ (X kja.1) (Y inb.1) * (1 - rigidBodyProj (Y inb.1) (c inb.1)) :
          Matrix (Fin M × Fin 2) (Fin N × Fin 2) ℝ)) kja.2 inb.2 := rfl

@[simp, grind =]
theorem mobGlobalSystemMatrix_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (k : Fin P) (ja : Fin M × Fin 2) (i : Fin P) (nb : Fin N × Fin 2) :
    mobGlobalSystemMatrix μ X Y c (k, ja) (i, nb) =
      if k = i then recompletedMfsMatrix μ (X k) (Y i) (c i) ja nb
      else ((mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i)) :
        Matrix (Fin M × Fin 2) (Fin N × Fin 2) ℝ)) ja nb := rfl

/-- Diagonal block $(i, i)$ of `mobGlobalSystemMatrix` equals `recompletedMfsMatrix`. -/
theorem submatrix_mobGlobalSystemMatrix_diag {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (i : Fin P) :
    (mobGlobalSystemMatrix μ X Y c).submatrix (Prod.mk i) (Prod.mk i) =
      recompletedMfsMatrix μ (X i) (Y i) (c i) := by
  ext ja nb
  simp

/-- Off-diagonal block $(k, i)$ ($k \ne i$) of `mobGlobalSystemMatrix` equals
`mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i))`. -/
theorem submatrix_mobGlobalSystemMatrix_offDiag {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    {k i : Fin P} (hki : k ≠ i) :
    (mobGlobalSystemMatrix μ X Y c).submatrix (Prod.mk k) (Prod.mk i) =
      mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i)) := by
  ext ja nb
  simp [hki]

/-- Action of `mobGlobalSystemMatrix` on stacked source strengths `stackBodyVecs lamBar`. -/
@[simp, grind =]
theorem mobGlobalSystemMatrix_mulVec_stackBodyVecs {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ) :
    mobGlobalSystemMatrix μ X Y c *ᵥ stackBodyVecs lamBar =
      stackBodyVecs fun k ↦
        (∑ i : Fin P, mfsBlockMatrix μ (X k) (Y i) *ᵥ ((1 - rigidBodyProj (Y i) (c i)) *ᵥ
            lamBar i)) +
          rigidBodyMatrix (X k) (c k) *ᵥ ((rigidBodyMatrix (Y k) (c k))ᵀ *ᵥ lamBar k) := by
  ext ⟨k, ja⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stackBodyVecs_apply, Pi.add_apply,
    Finset.sum_apply]
  have hrow : ∀ i : Fin P,
      (∑ nb : Fin N × Fin 2,
          mobGlobalSystemMatrix μ X Y c (k, ja) (i, nb) * stackBodyVecs lamBar (i, nb)) =
        (mfsBlockMatrix μ (X k) (Y i) *ᵥ ((1 - rigidBodyProj (Y i) (c i)) *ᵥ lamBar i)) ja +
          if k = i then
            (rigidBodyMatrix (X k) (c k) *ᵥ ((rigidBodyMatrix (Y k) (c k))ᵀ *ᵥ lamBar k)) ja
          else 0 := fun i ↦ by
    by_cases hki : k = i
    · subst hki
      simp only [mobGlobalSystemMatrix_apply, ↓reduceIte, stackBodyVecs_apply]
      have hmv := congrFun (recompletedMfsMatrix_mulVec μ (X k) (Y k) (c k) (lamBar k)) ja
      rw [Matrix.mulVec, dotProduct] at hmv
      simpa only [Pi.add_apply] using hmv
    · simp only [mobGlobalSystemMatrix_apply, hki, ↓reduceIte, stackBodyVecs_apply, add_zero]
      change ((mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i))) *ᵥ lamBar i) ja =
        (mfsBlockMatrix μ (X k) (Y i) *ᵥ ((1 - rigidBodyProj (Y i) (c i)) *ᵥ lamBar i)) ja
      rw [Matrix.mulVec_mulVec]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Equivalence between `\eqref{mob}` and `\eqref{tosolve}`.** Enforcing the MFS velocity
representation `mfsMobRepVel` at all coarse collocation nodes with rigid-body boundary velocity data
$g^{(k)} = -B_k K_k^T \bar{\lambda}^{(k)}$ is equivalent to solving the global linear system
`mobGlobalSystemMatrix μ X Y c *ᵥ stackBodyVecs lamBar = -stackBodyVecs (mobCompletionData ...)`.
-/
theorem mfsMobRepVel_colloc_eq_iff_mobGlobalSystemMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (lamBar lam0 : Fin P → Fin N × Fin 2 → ℝ) :
    (∀ k : Fin P,
        sampleNodalVel (X k) (mfsMobRepVel μ Y c lamBar lam0) =
          -(rigidBodyMatrix (X k) (c k) *ᵥ ((rigidBodyMatrix (Y k) (c k))ᵀ *ᵥ lamBar k))) ↔
      mobGlobalSystemMatrix μ X Y c *ᵥ stackBodyVecs lamBar =
        -stackBodyVecs (mobCompletionData μ X Y lam0) := by
  have hsample : ∀ k : Fin P,
      sampleNodalVel (X k) (mfsMobRepVel μ Y c lamBar lam0) =
        (∑ i : Fin P, mfsBlockMatrix μ (X k) (Y i) *ᵥ ((1 - rigidBodyProj (Y i) (c i)) *ᵥ
            lamBar i)) +
          mobCompletionData μ X Y lam0 k := by
    intro k
    ext ⟨m, a⟩
    rw [sampleNodalVel_apply, mfsMobRepVel_def, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply,
      Finset.sum_apply, mobCompletionData_def, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, stokesletSumVel_add_lam, PiLp.add_apply, mfsBlockMatrix_mulVec,
      mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq, nodalVecEquiv_symm_eq]
  rw [mobGlobalSystemMatrix_mulVec_stackBodyVecs, ← map_neg stackBodyVecs,
    stackBodyVecs.injective.eq_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [hsample k, Pi.neg_apply]
  constructor
  · intro hk
    ext ja
    have hja := congrFun hk ja
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply] at hja ⊢
    linarith
  · intro hk
    ext ja
    have hja := congrFun hk ja
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply] at hja ⊢
    linarith

/-- One-body preconditioned $2PM \times 2PM$ MFS mobility system matrix (`\eqref{2esysprec}`), with
identity diagonal blocks $I$ and off-diagonal blocks $S^{(ki)} (I - L_i) (S_L^{(i)})^+$. -/
def mobOneBodyPrecMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  Matrix.of fun kja iqb ↦
    if kja.1 = iqb.1 then
      (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) kja.2 iqb.2
    else
      ((mfsBlockMatrix μ (X kja.1) (Y iqb.1) * (1 - rigidBodyProj (Y iqb.1) (c iqb.1)) *
        (recompletedMfsMatrix μ (X iqb.1) (Y iqb.1) (c iqb.1)).truncSvdPinv tol :
          Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ))
        kja.2 iqb.2

/-- Definitional unfolding of `mobOneBodyPrecMatrix`. -/
theorem mobOneBodyPrecMatrix_def {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    mobOneBodyPrecMatrix μ X Y c tol = Matrix.of fun kja iqb ↦
      if kja.1 = iqb.1 then
        (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) kja.2 iqb.2
      else
        ((mfsBlockMatrix μ (X kja.1) (Y iqb.1) * (1 - rigidBodyProj (Y iqb.1) (c iqb.1)) *
          (recompletedMfsMatrix μ (X iqb.1) (Y iqb.1) (c iqb.1)).truncSvdPinv tol :
            Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ))
          kja.2 iqb.2 := rfl

@[simp, grind =]
theorem mobOneBodyPrecMatrix_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (tol : ℝ)
    (k : Fin P) (ja : Fin M × Fin 2) (i : Fin P) (qb : Fin M × Fin 2) :
    mobOneBodyPrecMatrix μ X Y c tol (k, ja) (i, qb) =
      if k = i then (1 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ) ja qb
      else
        ((mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i)) *
          (recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol :
            Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)) ja qb := rfl

/-- Diagonal block $(i, i)$ of `mobOneBodyPrecMatrix` equals `1`. -/
theorem submatrix_mobOneBodyPrecMatrix_diag {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (i : Fin P) :
    (mobOneBodyPrecMatrix μ X Y c tol).submatrix (Prod.mk i) (Prod.mk i) = 1 := by
  ext ja qb
  simp

/-- Off-diagonal block $(k, i)$ ($k \ne i$) of `mobOneBodyPrecMatrix`. -/
theorem submatrix_mobOneBodyPrecMatrix_offDiag {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) {k i : Fin P} (hki : k ≠ i) :
    (mobOneBodyPrecMatrix μ X Y c tol).submatrix (Prod.mk k) (Prod.mk i) =
      mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i)) *
        (recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol := by
  ext ja qb
  simp [hki]

/-- **Exact equivalence between `MobilityFramework.mobilityOneBodyCollocMatrix` and
`\eqref{2esysprec}`.** Whenever every body's coarse node set `X i` is injective and distinct
bodies have disjoint coarse node ranges (`k ≠ i → X k m ∉ Set.range (X i)`), assembling
`mobilityOneBodyCollocMatrix` with `mfsMobRbmMat` and `mfsOneBodyMobOp` yields
`mobOneBodyPrecMatrix` identically. -/
theorem mobilityOneBodyCollocMatrix_mfsOneBodyMobOp_eq {P M N : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX_inj : ∀ i : Fin P, Function.Injective (X i))
    (hX_disj : ∀ {k i : Fin P}, k ≠ i → ∀ m : Fin M, X k m ∉ Set.range (X i))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) :
    mobilityOneBodyCollocMatrix X
        (fun i ↦ mfsMobRbmMat μ (X i) (Y i) (c i) tol)
        (fun i ↦ mfsOneBodyMobOp μ (X i) (Y i) (c i) tol) =
      mobOneBodyPrecMatrix μ X Y c tol := by
  have hmob := isMobilityOneBody_mfsOneBodyMobOp μ hX_inj Y c tol
  ext ⟨k, ja⟩ ⟨i, qb⟩
  by_cases hki : k = i
  · subst hki
    have hdiag := congrFun₂ (submatrix_mobilityOneBodyCollocMatrix_diag_eq_one hmob k) ja qb
    simpa [Matrix.submatrix_apply, mobOneBodyPrecMatrix_apply] using hdiag
  · rw [mobilityOneBodyCollocMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki), sub_zero,
      oneBodyCollocMatrix_apply,
      mfsOneBodyMobOp_apply_of_notMem _ _ _ _ _ _ (hX_disj hki ja.1),
      mfsOneBodyExtOp_apply, mobOneBodyPrecMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
    have hmul : (mfsBlockMatrix μ (X k) (Y i) *ᵥ ((1 - rigidBodyProj (Y i) (c i)) *ᵥ
          ((recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol *ᵥ
            Pi.single qb (1 : ℝ)))) ja =
        ((mfsBlockMatrix μ (X k) (Y i) * (1 - rigidBodyProj (Y i) (c i)) *
          (recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol :
            Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)) ja qb := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [← hmul, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq]

/-- **Linear-system characterization of `\eqref{2esysprec}` via `MobilityFramework`.** Under the
hypotheses of `mobilityOneBodyCollocMatrix_mfsOneBodyMobOp_eq`, solving
`mobOneBodyPrecMatrix μ X Y c tol *ᵥ stackBodyVecs v = -stackBodyVecs (mobCompletionData ...)`
is equivalent to enforcing the mobility rigid-body boundary condition at all coarse collocation
nodes for `mobilityOneBodyFlow`. -/
theorem mobOneBodyPrecMatrix_mulVec_eq_iff {P M N : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hX_inj : ∀ i : Fin P, Function.Injective (X i))
    (hX_disj : ∀ {k i : Fin P}, k ≠ i → ∀ m : Fin M, X k m ∉ Set.range (X i))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (v : Fin P → Fin M × Fin 2 → ℝ) (ft : Fin P → Fin 3 → ℝ) :
    (∀ k : Fin P,
        sampleNodalVel (X k)
          (mobilityOneBodyFlow (fun i ↦ mfsOneBodyMobOp μ (X i) (Y i) (c i) tol)
            (fun i ↦ mfsMobCompletionFlow μ (Y i) (c i)) v ft) =
          mfsMobRbmMat μ (X k) (Y k) (c k) tol *ᵥ v k) ↔
      mobOneBodyPrecMatrix μ X Y c tol *ᵥ stackBodyVecs v =
        -stackBodyVecs (mobCompletionData μ X Y
          (fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i))) := by
  have heq_u0 :
      (fun k ↦ sampleNodalVel (X k)
          (fun x ↦ ∑ i : Fin P, mfsMobCompletionFlow μ (Y i) (c i) (ft i) x)) =
        mobCompletionData μ X Y (fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i)) :=
    funext fun k ↦ (mobCompletionData_eq_sampleNodalVel μ X Y c ft k).symm
  rw [mobilityOneBodyCollocMatrix_mulVec_eq_iff,
    mobilityOneBodyCollocMatrix_mfsOneBodyMobOp_eq μ hX_inj hX_disj Y c tol, heq_u0]

/-- Block-diagonal right preconditioner matrix assembling `recompletedMfsMatrix` along the diagonal
in the square $M = N$ setting. -/
def mobBlockDiagPrecMatrix {P N : ℕ} (μ : ℝ)
    (X Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
  Matrix.of fun kja inb ↦
    if kja.1 = inb.1 then recompletedMfsMatrix μ (X kja.1) (Y kja.1) (c kja.1) kja.2 inb.2 else 0

/-- Block-diagonal TSVD pseudoinverse right-preconditioner matrix assembling
`(recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol` along the diagonal. -/
def mobBlockDiagPinvMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) :
    Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin M × Fin 2)) ℝ :=
  Matrix.of fun kja iqb ↦
    if kja.1 = iqb.1 then
      (recompletedMfsMatrix μ (X kja.1) (Y kja.1) (c kja.1)).truncSvdPinv tol kja.2 iqb.2
    else 0

/-- Off-diagonal blocks of `mobGlobalSystemMatrix * mobBlockDiagPinvMatrix` coincide with those of
`mobOneBodyPrecMatrix` for any rectangular dimensions $M, N$ and TSVD tolerance `tol`, while
diagonal blocks equal $S_L^{(k)} (S_L^{(k)})^+$ (regularized to $I$ in `\eqref{2esysprec}`). -/
theorem mobGlobalSystemMatrix_mul_blockDiagPinv_submatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (k i : Fin P) :
    ((mobGlobalSystemMatrix μ X Y c * mobBlockDiagPinvMatrix μ X Y c tol).submatrix
        (Prod.mk k) (Prod.mk i)) =
      if k = i then
        recompletedMfsMatrix μ (X k) (Y k) (c k) *
          (recompletedMfsMatrix μ (X k) (Y k) (c k)).truncSvdPinv tol
      else
        (mobOneBodyPrecMatrix μ X Y c tol).submatrix (Prod.mk k) (Prod.mk i) := by
  ext ja qb
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ r : Fin P,
      (∑ nc : Fin N × Fin 2,
          mobGlobalSystemMatrix μ X Y c (k, ja) (r, nc) *
            mobBlockDiagPinvMatrix μ X Y c tol (r, nc) (i, qb)) =
        if r = i then
          ∑ nc : Fin N × Fin 2,
            mobGlobalSystemMatrix μ X Y c (k, ja) (i, nc) *
              (recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol nc qb
        else 0 := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp [mobBlockDiagPinvMatrix]
    · simp [mobBlockDiagPinvMatrix, hri]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hki : k = i
  · subst hki
    simp [Matrix.mul_apply, mobGlobalSystemMatrix_apply]
  · simp [Matrix.mul_apply, mobGlobalSystemMatrix_apply, mobOneBodyPrecMatrix_apply, hki]

/-- **Square right-preconditioning equivalence via `Matrix.rightPrecond_mulVec_mul_eq_iff`.** When
$M = N$, `tol ≤ 0`, and each diagonal block `recompletedMfsMatrix` is a unit, the block-diagonal
preconditioner `mobBlockDiagPrecMatrix` is invertible, satisfies
`mobGlobalSystemMatrix * mobBlockDiagPrecMatrix⁻¹ = mobOneBodyPrecMatrix`, and transforms the
global system `\eqref{tosolve}` into `\eqref{2esysprec}` under
`lamBar = mobBlockDiagPrecMatrix⁻¹ *ᵥ v`. -/
theorem mobGlobalSystemMatrix_rightPrecond_eq_iff {P N : ℕ} (μ : ℝ)
    (X Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (hunit : ∀ i : Fin P, IsUnit (recompletedMfsMatrix μ (X i) (Y i) (c i)))
    {tol : ℝ} (htol : tol ≤ 0) (b x : Fin P × (Fin N × Fin 2) → ℝ) :
    let P_prec := mobBlockDiagPrecMatrix μ X Y c
    IsUnit P_prec ∧
      mobGlobalSystemMatrix μ X Y c * P_prec⁻¹ = mobOneBodyPrecMatrix μ X Y c tol ∧
      ((mobGlobalSystemMatrix μ X Y c * P_prec⁻¹) *ᵥ (P_prec *ᵥ x) = b ↔
        mobGlobalSystemMatrix μ X Y c *ᵥ x = b) := by
  intro P_prec
  let invBlocks : Fin P → Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
    fun i ↦ (recompletedMfsMatrix μ (X i) (Y i) (c i))⁻¹
  let P_inv : Matrix (Fin P × (Fin N × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
    Matrix.of fun kja iqb ↦ if kja.1 = iqb.1 then invBlocks kja.1 kja.2 iqb.2 else 0
  have hmul_inv : P_prec * P_inv = 1 := by
    ext ⟨k, ja⟩ ⟨i, qb⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hunit i)
    have hterm : ∀ r : Fin P,
        (∑ nc : Fin N × Fin 2, P_prec (k, ja) (r, nc) * P_inv (r, nc) (i, qb)) =
          if k = r ∧ r = i then
            (recompletedMfsMatrix μ (X i) (Y i) (c i) * invBlocks i) ja qb
          else 0 := fun r ↦ by
      by_cases hri : r = i
      · subst hri
        by_cases hkr : k = r
        · subst hkr; simp [P_prec, P_inv, mobBlockDiagPrecMatrix, Matrix.mul_apply]
        · simp [P_prec, P_inv, mobBlockDiagPrecMatrix, hkr]
      · simp [P_prec, P_inv, mobBlockDiagPrecMatrix, hri]
    simp_rw [hterm]
    by_cases hki : k = i
    · subst hki
      rw [Finset.sum_eq_single k (fun r _ hr ↦ by simp [hr])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [invBlocks, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
    · have hzero : ∑ r : Fin P,
          (if k = r ∧ r = i then
            (recompletedMfsMatrix μ (X i) (Y i) (c i) * invBlocks i) ja qb else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) hki
      rw [hzero, Matrix.one_apply]
      simp [hki]
  have hP_unit : IsUnit P_prec := isUnit_iff_exists_inv.mpr ⟨P_inv, hmul_inv⟩
  have hP_inv_eq : P_prec⁻¹ = P_inv := Matrix.inv_eq_right_inv hmul_inv
  have hpinv_eq : ∀ i : Fin P,
      (recompletedMfsMatrix μ (X i) (Y i) (c i)).truncSvdPinv tol = invBlocks i := fun i ↦ by
    rw [Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol, (hunit i).pinv_eq_inv]
  have hPinv_eq_blockDiag : P_inv = mobBlockDiagPinvMatrix μ X Y c tol := by
    ext ⟨k, ja⟩ ⟨i, qb⟩
    by_cases hki : k = i
    · subst hki; simp [P_inv, mobBlockDiagPinvMatrix, hpinv_eq k]
    · simp [P_inv, mobBlockDiagPinvMatrix, hki]
  refine ⟨hP_unit, ?_, Matrix.rightPrecond_mulVec_mul_eq_iff hP_unit b x⟩
  rw [hP_inv_eq, hPinv_eq_blockDiag]
  ext ⟨k, ja⟩ ⟨i, qb⟩
  have hblk := congrFun₂ (mobGlobalSystemMatrix_mul_blockDiagPinv_submatrix μ X Y c tol k i) ja qb
  rw [Matrix.submatrix_apply] at hblk
  rw [hblk]
  by_cases hki : k = i
  · subst hki
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hunit k)
    simp only [↓reduceIte, hpinv_eq k, invBlocks, Matrix.mul_nonsing_inv _ hdet,
      mobOneBodyPrecMatrix_apply]
  · simp [hki]

end OneBodyPreconditioning

end Papers.arxiv_2606_11273

end
