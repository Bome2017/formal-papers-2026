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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2606_11273.MobilityMFS
public import Papers.arxiv_2606_11273.MobiusAndPeanut
public import Papers.arxiv_2606_11273.ResistancePeanut

/-!
# Two-Body Mobility Preconditioning and Peanut Compression

This module formalizes Sections 4.3 and 4.4 of `arXiv:2606.11273v1` (under standard Lean axioms):
two-body mobility preconditioning, coupled rigid-body ansatz, peanut compression operators,
least-squares characterization of projected peanut compression, global compressed flow evaluation,
and the mobility adaptations of Algorithms 2 and 3 (`mobPeanutMatvec`, `mobPeanutPostprocess`, and
velocity extraction `mobEvwMatrix`). Section 6 error metrics and a concrete two-disk MFS witness
reside in `Papers.arxiv_2606_11273.MetricsAndWitnesses`.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `pairFineRigidBodyProj`, `rigidBodyMatrix_transpose_mulVec_one_sub_pairFineRigidBodyProj`,
  `mfsPairCorrVel`, `mfsPairCorrPress`, `mfsPairCorrMobOp`,
  `mfsPairCorrVel_hydrodynamic_zero_pair`, `isHomogeneousStokesOn_mfsPairCorrVel`: block-diagonal
  pair projector $\mathcal{L}^{(1\text{-}2)}$ and pair correction field $\eta^{(1,2)}$ exerting
  zero net hydrodynamic force and torque on both disks in the pair (as well as disjoint exterior
  disks) and solving the homogeneous Stokes equations on `fluidDomain`.
* `pairRigidBodyVelAnsatz`, `pairMobNoSlipData`, `mobFMatrix`, `pairMobFineRhs`,
  `coupledMobilityPairOp_mfs_diagonal_cancel`, `coupledMobilityPairMatrix_mfs_eq_one_of_fineSolve`:
  coupled rigid-body velocity ansatz, no-slip boundary cancellation of the one-body diagonal
  $\mathcal{R}^{(i)} = -B K^T S_L^+$, fine pair BVP operator $F^{(1\text{-}2)}$, and exact
  reduction to `T^{(1-2)} = 1` in `MobilityFramework.coupledMobilityPairMatrix`.
* `mobQMatrix`, `mobHMatrix`, `mobCMatrix`, `mobDMatrix`, `mobAMatrix`,
  `peanut_mob_leastSquares`, `peanut_mob_compressed_hydrodynamic_zero`: all six projected mobility
  peanut compression matrices, least-squares characterization of `\eqref{peanut_mob}` via
  `Matrix.isLeastSquaresSol_truncSvdPinv`, and vanishing force/torque of the compressed coarse flow
  on both bodies in the pair.
* `mobPeanutCoarseVel`, `mobPeanutCoarsePress`, `isHomogeneousStokesOn_mobPeanutCoarseFlow`,
  `diskHydrodynamicForce_mobPeanutCoarseFlow`, `diskHydrodynamicTorque_mobPeanutCoarseFlow`,
  `mobEvwMatrix`, `mobPeanutMatvec`, `mobPeanutMatvec_empty_eq_mobOneBodyPrecMatrix`,
  `mobPeanutMatvec_fin_two_eq_id`, `MobPeanutOutput`, `mobPeanutPostprocess`,
  `mobPeanutPostprocess_fin_two_velocities_eq`, `mobPeanutPostprocess_fin_two_noSlip_eq`: Section
  4.4 compressed global flow, pairwise velocity extraction, matrix-vector apply, and postprocessing.

## Source correspondence

* `\label{sec:mob_two}`, `\label{2body_re}`
  (Section 4.3): `pairFineRigidBodyProj`, `mfsPairCorrVel`, `mfsPairCorrMobOp`,
  `pairRigidBodyVelAnsatz`, `pairMobNoSlipData`, `mobFMatrix`, `pairMobFineRhs`,
  `coupledMobilityPairOp_mfs_diagonal_cancel`, `coupledMobilityPairMatrix_mfs_eq_one_of_fineSolve`.
* `\label{peanut_mob}` and Section 4.4 (`main.tex:2391--2393, 2395--2421`): `mobQMatrix`,
  `mobHMatrix`, `mobFMatrix`, `mobCMatrix`, `mobDMatrix`, `mobAMatrix`,
  `peanut_mob_leastSquares`, `peanut_mob_compressed_hydrodynamic_zero`, `mobPeanutCoarseVel`,
  `mobEvwMatrix`, `mobPeanutMatvec`, `MobPeanutOutput`, `mobPeanutPostprocess`.

## Formalization Notes

* In Section 4.4 (`main.tex:2416`, `arXiv:2606.11273v1`), the display for $F^{(1\text{-}2)} \in
  \mathbb{R}^{4M_f \times 4N_f}$ writes the coarse matrix $B$ (`2M_c \times 3`) in the block
  $\mathrm{diag}(B (\mathcal{K}^{(1,2)})^T, B (\mathcal{K}^{(2,1)})^T)$ instead of the fine
  counterpart $\mathcal{B}$ (`2M_f \times 3`) used in the matching fine BVP at `main.tex:2379`.
  When $M_c \ne M_f$, only $\mathcal{B}$ has compatible row count $2M_f$; `mobFMatrix` uses the
  fine matrix $\mathcal{B} = \mathrm{rigidBodyMatrix}(\mathcal{X}_f, c)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE
open scoped RealInnerProductSpace

private lemma nodalVecEquiv_symm_eq {N : ℕ} (v : Fin N × Fin 2 → ℝ) :
    nodalVecEquiv.symm v = fun n ↦ WithLp.toLp 2 fun b ↦ v (n, b) := by
  ext n b; rw [nodalVecEquiv_symm_apply]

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

/-! ### Section 4.3: Two-body mobility preconditioning -/

section TwoBodyMobility

/-- Block-diagonal pair rigid-body projection matrix
$\mathcal{L}^{(1\text{-}2)} = \mathrm{diag}(\mathcal{L}^{(1,2)}, \mathcal{L}^{(2,1)})$ on
$(Fin\,N_1 \times Fin\,2) \oplus (Fin\,N_2 \times Fin\,2)$. -/
def pairFineRigidBodyProj {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    Matrix ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2))
      ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  Matrix.fromBlocks (rigidBodyProj Yf₁ c₁) 0 0 (rigidBodyProj Yf₂ c₂)

/-- Definitional unfolding of `pairFineRigidBodyProj`. -/
theorem pairFineRigidBodyProj_def {N₁ N₂ : ℕ} (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) :
    pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂ =
      Matrix.fromBlocks (rigidBodyProj Yf₁ c₁) 0 0 (rigidBodyProj Yf₂ c₂) := rfl

/-- Transpose symmetry `(L^{(1-2)})ᵀ = L^{(1-2)}`. -/
@[simp, grind =]
theorem pairFineRigidBodyProj_transpose {N₁ N₂ : ℕ} (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) :
    (pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂)ᵀ = pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂ := by
  rw [pairFineRigidBodyProj_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_zero, rigidBodyProj_transpose, rigidBodyProj_transpose]

/-- Idempotence `L^{(1-2)} * L^{(1-2)} = L^{(1-2)}`. -/
@[simp, grind =]
theorem pairFineRigidBodyProj_mul_self {N₁ N₂ : ℕ} (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) :
    pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂ * pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂ =
      pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂ := by
  rw [pairFineRigidBodyProj_def, Matrix.fromBlocks_multiply]; simp

/-- Block form `1 - L^{(1-2)} = fromBlocks (1 - L₁) 0 0 (1 - L₂)`. -/
theorem one_sub_pairFineRigidBodyProj_eq_fromBlocks {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂ =
      Matrix.fromBlocks (1 - rigidBodyProj Yf₁ c₁) 0 0 (1 - rigidBodyProj Yf₂ c₂) := by
  rw [pairFineRigidBodyProj_def]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Action of `1 - L^{(1-2)}` on a split pair strength vector `Sum.elim beta₁ beta₂`. -/
@[simp, grind =]
theorem one_sub_pairFineRigidBodyProj_mulVec_elim {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta₁ : Fin N₁ × Fin 2 → ℝ) (beta₂ : Fin N₂ × Fin 2 → ℝ) :
    (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ Sum.elim beta₁ beta₂ =
      Sum.elim ((1 - rigidBodyProj Yf₁ c₁) *ᵥ beta₁) ((1 - rigidBodyProj Yf₂ c₂) *ᵥ beta₂) := by
  rw [one_sub_pairFineRigidBodyProj_eq_fromBlocks, Matrix.fromBlocks_mulVec]; simp

/-- **Pair constraint annihilation.** Both blocks of `(1 - L^{(1-2)}) *ᵥ beta` are annihilated by
their respective fine rigid-body transpose matrices $\mathcal{K}^{(1,2) T}$ and
$\mathcal{K}^{(2,1) T}$. -/
theorem rigidBodyMatrix_transpose_mulVec_one_sub_pairFineRigidBodyProj {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    let bHat := (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta
    (rigidBodyMatrix Yf₁ c₁)ᵀ *ᵥ (bHat ∘ Sum.inl) = 0 ∧
      (rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ (bHat ∘ Sum.inr) = 0 := by
  intro bHat
  have hb : bHat = Sum.elim ((1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl))
      ((1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr)) := by
    have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by ext (i | i) <;> rfl
    calc bHat = (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ
          Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by rw [← hsplit]
      _ = Sum.elim ((1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl))
            ((1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr)) :=
          one_sub_pairFineRigidBodyProj_mulVec_elim Yf₁ c₁ Yf₂ c₂ _ _
  have h1 : bHat ∘ Sum.inl = (1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl) := by rw [hb]; rfl
  have h2 : bHat ∘ Sum.inr = (1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr) := by rw [hb]; rfl
  rw [h1, h2]
  exact ⟨rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj Yf₁ c₁ _,
    rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj Yf₂ c₂ _⟩

/-- Projected pair Stokeslet correction velocity field `\eqref{chi_mob}` evaluated from fine
sources `Yf₁ ⊕ Yf₂` with projected strength vector `(1 - L^{(1-2)}) *ᵥ beta`. -/
def mfsPairCorrVel {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let bHat := (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta
  stokesletSumVel μ (Sum.elim Yf₁ Yf₂)
    (Sum.elim (nodalVecEquiv.symm (bHat ∘ Sum.inl)) (nodalVecEquiv.symm (bHat ∘ Sum.inr))) x

/-- Definitional unfolding of `mfsPairCorrVel`. -/
theorem mfsPairCorrVel_def {N₁ N₂ : ℕ} (μ : ℝ) (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta x =
      stokesletSumVel μ (Sum.elim Yf₁ Yf₂)
        (Sum.elim
          (nodalVecEquiv.symm (((1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta) ∘ Sum.inl))
          (nodalVecEquiv.symm (((1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta) ∘ Sum.inr)))
        x := rfl

/-- Splitting `mfsPairCorrVel` as the sum of body-1 and body-2 projected Stokeslet sums. -/
theorem mfsPairCorrVel_eq_add {N₁ N₂ : ℕ} (μ : ℝ) (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta x =
      stokesletSumVel μ Yf₁
        (nodalVecEquiv.symm ((1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl))) x +
      stokesletSumVel μ Yf₂
        (nodalVecEquiv.symm ((1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr))) x := by
  have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [mfsPairCorrVel_def]
  conv_lhs => rw [hsplit, one_sub_pairFineRigidBodyProj_mulVec_elim]
  rw [stokesletSumVel_sum_elim]; rfl

private lemma mfsPairCorrVel_add_beta {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta₁ beta₂ : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ (beta₁ + beta₂) x =
      mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta₁ x + mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta₂ x := by
  rw [mfsPairCorrVel_eq_add, mfsPairCorrVel_eq_add, mfsPairCorrVel_eq_add]
  have hl : (beta₁ + beta₂) ∘ Sum.inl = beta₁ ∘ Sum.inl + beta₂ ∘ Sum.inl := rfl
  have hr : (beta₁ + beta₂) ∘ Sum.inr = beta₁ ∘ Sum.inr + beta₂ ∘ Sum.inr := rfl
  rw [hl, hr, Matrix.mulVec_add, Matrix.mulVec_add, map_add, map_add, stokesletSumVel_add_lam,
    stokesletSumVel_add_lam]; abel

private lemma mfsPairCorrVel_smul_beta {N₁ N₂ : ℕ} (μ : ℝ)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ (r • beta) x =
      r • mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta x := by
  rw [mfsPairCorrVel_eq_add, mfsPairCorrVel_eq_add]
  have hl : (r • beta) ∘ Sum.inl = r • (beta ∘ Sum.inl) := rfl
  have hr : (r • beta) ∘ Sum.inr = r • (beta ∘ Sum.inr) := rfl
  rw [hl, hr, Matrix.mulVec_smul, Matrix.mulVec_smul, map_smul, map_smul,
    stokesletSumVel_smul_lam, stokesletSumVel_smul_lam, smul_add]

/-- Associated pressure field of `mfsPairCorrVel`. -/
def mfsPairCorrPress {N₁ N₂ : ℕ}
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let bHat := (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta
  stokesletSumPress (Sum.elim Yf₁ Yf₂)
    (Sum.elim (nodalVecEquiv.symm (bHat ∘ Sum.inl)) (nodalVecEquiv.symm (bHat ∘ Sum.inr))) x

/-- Definitional unfolding of `mfsPairCorrPress`. -/
theorem mfsPairCorrPress_def {N₁ N₂ : ℕ} (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPairCorrPress Yf₁ c₁ Yf₂ c₂ beta x =
      stokesletSumPress (Sum.elim Yf₁ Yf₂)
        (Sum.elim
          (nodalVecEquiv.symm (((1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta) ∘ Sum.inl))
          (nodalVecEquiv.symm (((1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) *ᵥ beta) ∘ Sum.inr)))
        x := rfl

/-- Splitting `mfsPairCorrPress` as the sum of body-1 and body-2 projected Stokeslet pressures. -/
theorem mfsPairCorrPress_eq_add {N₁ N₂ : ℕ} (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    mfsPairCorrPress Yf₁ c₁ Yf₂ c₂ beta x =
      stokesletSumPress Yf₁
        (nodalVecEquiv.symm ((1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl))) x +
      stokesletSumPress Yf₂
        (nodalVecEquiv.symm ((1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr))) x := by
  have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [mfsPairCorrPress_def]
  conv_lhs => rw [hsplit, one_sub_pairFineRigidBodyProj_mulVec_elim]
  rw [stokesletSumPress_sum_elim]; rfl

/-- Pairwise MFS mobility correction operator `\eqref{chi_mob}` induced by any linear coefficient
map `betaMap`. -/
def mfsPairCorrMobOp {M N₁ N₂ : ℕ} (μ : ℝ) (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2))
    (betaMap : (Fin M × Fin 2 → ℝ) →ₗ[ℝ] ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ)) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun v x := mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ (betaMap v) x
  map_add' v₁ v₂ := by
    ext x a; rw [Pi.add_apply, PiLp.add_apply, map_add, mfsPairCorrVel_add_beta]; rfl
  map_smul' r v := by
    ext x a; rw [Pi.smul_apply, PiLp.smul_apply, map_smul, mfsPairCorrVel_smul_beta]; rfl

private lemma pairCorr_disk_zero {P N₁ N₂ : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) {r : Fin P} (hR : 0 < R r)
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (h1 : ∀ j, ‖Y₁ j - c r‖ < R r) (h2 : ∀ j, R r < ‖Y₂ j - c r‖)
    (l1 : Fin N₁ × Fin 2 → ℝ) (l2 : Fin N₂ × Fin 2 → ℝ)
    (hKT : (rigidBodyMatrix Y₁ (c r))ᵀ *ᵥ l1 = 0) :
    let lam := Sum.elim (nodalVecEquiv.symm l1) (nodalVecEquiv.symm l2)
    diskHydrodynamicForce μ (stokesletSumVel μ (Sum.elim Y₁ Y₂) lam)
        (stokesletSumPress (Sum.elim Y₁ Y₂) lam) c R r = 0 ∧
      diskHydrodynamicTorque μ (stokesletSumVel μ (Sum.elim Y₁ Y₂) lam)
        (stokesletSumPress (Sum.elim Y₁ Y₂) lam) c R r = 0 := by
  intro lam
  have hne : ∀ q : Fin N₁ ⊕ Fin N₂, ‖Sum.elim Y₁ Y₂ q - c r‖ ≠ R r := fun q ↦ by
    cases q with
    | inl j => exact (h1 j).ne
    | inr j => exact (h2 j).ne'
  have hfilt : Finset.univ.filter (fun q : Fin N₁ ⊕ Fin N₂ ↦ ‖Sum.elim Y₁ Y₂ q - c r‖ < R r) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (j | j)
    · simp [h1 j]
    · simp [not_lt.mpr (h2 j).le]
  have hsum := hKT
  rw [rigidBodyMatrix_transpose_mulVec] at hsum
  constructor
  · rw [diskHydrodynamicForce_stokesletSum hμ c R r hR _ _ hne, hfilt, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    ext a; fin_cases a
    · have h0 := congrFun hsum 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
      dsimp only [lam]
      simp only [Sum.elim_inl, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply,
        nodalVecEquiv_symm_apply]
      change -(∑ j : Fin N₁, l1 (j, 0)) = 0
      rw [h0, neg_zero]
    · have h1' := congrFun hsum 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1'
      dsimp only [lam]
      simp only [Sum.elim_inl, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply,
        nodalVecEquiv_symm_apply]
      change -(∑ j : Fin N₁, l1 (j, 1)) = 0
      rw [h1', neg_zero]
  · rw [diskHydrodynamicTorque_stokesletSum hμ c R r hR _ _ hne, hfilt, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h2' := congrFun hsum 2
    simp only [Matrix.cons_val, Pi.zero_apply] at h2'
    have htorq : ∑ j : Fin N₁,
        inner ℝ (nodalVecEquiv.symm l1 j) (planarPerp (Y₁ j - c r)) = 0 := by
      refine Eq.trans ?_ h2'
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext a; fin_cases a <;> simp [nodalVecEquiv_symm_apply]
    dsimp only [lam]; simp only [Sum.elim_inl, neg_eq_zero]; exact htorq

/-- **Zero hydrodynamic force and torque on BOTH bodies in the pair via Stokes Gauss's law.** When
$\mu > 0$, fine sources `Yf₁` lie strictly inside disk $i$ and strictly outside disk $k$, and fine
sources `Yf₂` lie strictly inside disk $k$ and strictly outside disk $i$, `mfsPairCorrVel` exerts
zero net force and zero net torque on both disk $i$ and disk $k$. -/
theorem mfsPairCorrVel_hydrodynamic_zero_pair {P N₁ N₂ : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) {i k : Fin P}
    (hRi : 0 < R i) (hRk : 0 < R k)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (hYf₁_in : ∀ j, ‖Yf₁ j - c i‖ < R i) (hYf₁_out : ∀ j, R k < ‖Yf₁ j - c k‖)
    (hYf₂_in : ∀ j, ‖Yf₂ j - c k‖ < R k) (hYf₂_out : ∀ j, R i < ‖Yf₂ j - c i‖)
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    (diskHydrodynamicForce μ (mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) beta)
        (mfsPairCorrPress Yf₁ (c i) Yf₂ (c k) beta) c R i = 0 ∧
      diskHydrodynamicTorque μ (mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) beta)
        (mfsPairCorrPress Yf₁ (c i) Yf₂ (c k) beta) c R i = 0) ∧
    (diskHydrodynamicForce μ (mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) beta)
        (mfsPairCorrPress Yf₁ (c i) Yf₂ (c k) beta) c R k = 0 ∧
      diskHydrodynamicTorque μ (mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) beta)
        (mfsPairCorrPress Yf₁ (c i) Yf₂ (c k) beta) c R k = 0) := by
  let bHat := (1 - pairFineRigidBodyProj Yf₁ (c i) Yf₂ (c k)) *ᵥ beta
  have hKT := rigidBodyMatrix_transpose_mulVec_one_sub_pairFineRigidBodyProj
    Yf₁ (c i) Yf₂ (c k) beta
  refine ⟨?_, ?_⟩
  · rw [funext (mfsPairCorrVel_def μ Yf₁ (c i) Yf₂ (c k) beta),
      funext (mfsPairCorrPress_def Yf₁ (c i) Yf₂ (c k) beta)]
    exact pairCorr_disk_zero hμ c R hRi Yf₁ Yf₂ hYf₁_in hYf₂_out _ _ hKT.1
  · have hv : mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) beta =
        stokesletSumVel μ (Sum.elim Yf₂ Yf₁)
          (Sum.elim (nodalVecEquiv.symm (bHat ∘ Sum.inr))
            (nodalVecEquiv.symm (bHat ∘ Sum.inl))) := by
      ext x a
      rw [mfsPairCorrVel_def, stokesletSumVel_sum_elim, stokesletSumVel_sum_elim, add_comm]
    have hp : mfsPairCorrPress Yf₁ (c i) Yf₂ (c k) beta =
        stokesletSumPress (Sum.elim Yf₂ Yf₁)
          (Sum.elim (nodalVecEquiv.symm (bHat ∘ Sum.inr))
            (nodalVecEquiv.symm (bHat ∘ Sum.inl))) := by
      ext x
      rw [mfsPairCorrPress_def, stokesletSumPress_sum_elim, stokesletSumPress_sum_elim, add_comm]
    rw [hv, hp]
    exact pairCorr_disk_zero hμ c R hRk Yf₂ Yf₁ hYf₂_in hYf₁_out _ _ hKT.2

/-- Vanishing hydrodynamic force and torque of `mfsPairCorrVel` on any third disjoint disk $m$
whose closed ball avoids all fine sources `Yf₁` and `Yf₂`. -/
theorem mfsPairCorrVel_hydrodynamic_zero_exterior {P N₁ N₂ : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (m : Fin P) (hRm : 0 < R m)
    (Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (hYf₁_out : ∀ j, R m < ‖Yf₁ j - c m‖) (hYf₂_out : ∀ j, R m < ‖Yf₂ j - c m‖)
    (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    diskHydrodynamicForce μ (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta)
        (mfsPairCorrPress Yf₁ c₁ Yf₂ c₂ beta) c R m = 0 ∧
      diskHydrodynamicTorque μ (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta)
        (mfsPairCorrPress Yf₁ c₁ Yf₂ c₂ beta) c R m = 0 := by
  have hout : ∀ q : Fin N₁ ⊕ Fin N₂, R m < ‖Sum.elim Yf₁ Yf₂ q - c m‖ := fun q ↦ by
    cases q with
    | inl j => exact hYf₁_out j
    | inr j => exact hYf₂_out j
  exact ⟨diskHydrodynamicForce_stokesletSum_of_lt_norm hμ c R m hRm _ _ hout,
    diskHydrodynamicTorque_stokesletSum_of_lt_norm hμ c R m hRm _ _ hout⟩

/-- **Exterior Stokes PDE satisfaction of `mfsPairCorrVel` on `fluidDomain c R`.** -/
theorem isHomogeneousStokesOn_mfsPairCorrVel {P N₁ N₂ : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {Yf₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)} (hYf₁ : ∀ j, Yf₁ j ∈ particleClosureUnion c R)
    {Yf₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)} (hYf₂ : ∀ j, Yf₂ j ∈ particleClosureUnion c R)
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (beta : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta)
      (mfsPairCorrPress Yf₁ c₁ Yf₂ c₂ beta) := by
  refine isHomogeneousStokesOn_stokesletSum_fluidDomain hμ c R (Sum.elim Yf₁ Yf₂) _ fun q ↦ ?_
  cases q with
  | inl j => exact hYf₁ j
  | inr j => exact hYf₂ j

/-- Coupled pair rigid-body velocity ansatz (`\eqref{rbm2}`):
$\begin{bmatrix} v^{(1)} \\ \omega^{(1)} \\ v^{(2)} \\ \omega^{(2)} \end{bmatrix} =
-\begin{bmatrix} \mathcal{K}^{(1,2) T} & 0 \\ 0 & \mathcal{K}^{(2,1) T} \end{bmatrix}
(\beta^{(1,2)} + \beta^{(2,1)}) -
\begin{bmatrix} K_1^T & 0 \\ 0 & K_2^T \end{bmatrix}
\begin{bmatrix} \bar{\lambda}^{(1)} \\ \bar{\lambda}^{(2)} \end{bmatrix}$. -/
def pairRigidBodyVelAnsatz {N₁ N₂ Nf₁ Nf₂ : ℕ}
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ)
    (beta₁₂ beta₂₁ : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  -(Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ
      (beta₁₂ + beta₂₁)) -
    Matrix.fromBlocks (rigidBodyMatrix Y₁ c₁)ᵀ 0 0 (rigidBodyMatrix Y₂ c₂)ᵀ *ᵥ
      Sum.elim lamBar₁ lamBar₂

/-- Pairwise no-slip boundary velocity data at coarse collocation nodes (`\eqref{fine_bc}`). -/
def pairMobNoSlipData {M₁ M₂ N₁ N₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2))
    (X₂ : Fin M₂ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (mu₁ : Fin M₁ × Fin 2 → ℝ) (mu₂ : Fin M₂ × Fin 2 → ℝ)
    (beta₁₂ beta₂₁ : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) :
    (Fin M₁ × Fin 2) ⊕ (Fin M₂ × Fin 2) → ℝ :=
  Matrix.fromBlocks (rigidBodyMatrix X₁ c₁) 0 0 (rigidBodyMatrix X₂ c₂) *ᵥ
    pairRigidBodyVelAnsatz Y₁ c₁ Y₂ c₂ Yf₁ Yf₂
      ((recompletedMfsMatrix μ X₁ Y₁ c₁).truncSvdPinv tol *ᵥ mu₁)
      ((recompletedMfsMatrix μ X₂ Y₂ c₂).truncSvdPinv tol *ᵥ mu₂)
      beta₁₂ beta₂₁

/-- **Explicit decomposition of `\eqref{fine_bc}`:** expanding `pairMobNoSlipData` yields the
fine-source rigid-body correction plus `mfsMobRbmMat *ᵥ mu_i` on each disk. -/
theorem pairMobNoSlipData_eq {M₁ M₂ N₁ N₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2))
    (X₂ : Fin M₂ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (mu₁ : Fin M₁ × Fin 2 → ℝ) (mu₂ : Fin M₂ × Fin 2 → ℝ)
    (beta₁₂ beta₂₁ : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) :
    pairMobNoSlipData μ X₁ Y₁ c₁ X₂ Y₂ c₂ Yf₁ Yf₂ tol mu₁ mu₂ beta₁₂ beta₂₁ =
      -(Matrix.fromBlocks
          (rigidBodyMatrix X₁ c₁ * (rigidBodyMatrix Yf₁ c₁)ᵀ) 0
          0 (rigidBodyMatrix X₂ c₂ * (rigidBodyMatrix Yf₂ c₂)ᵀ) *ᵥ (beta₁₂ + beta₂₁)) +
        Sum.elim (mfsMobRbmMat μ X₁ Y₁ c₁ tol *ᵥ mu₁) (mfsMobRbmMat μ X₂ Y₂ c₂ tol *ᵥ mu₂) := by
  rw [pairMobNoSlipData, pairRigidBodyVelAnsatz, Matrix.mulVec_sub, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_eq_add_neg]
  congr 1
  ext (ja | ja)
  · simp [mfsMobRbmMat_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  · simp [mfsMobRbmMat_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- Fine pair mobility system matrix $F^{(1\text{-}2)}$ (`main.tex:2378--2380` and
`main.tex:2415--2416`), built using the fine rigid-body matrices
$\mathcal{B}_i = \mathrm{rigidBodyMatrix}(\mathcal{X}_{f,i}, c_i)$ of size $2M_f \times 3$. -/
def mobFMatrix {Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    Matrix ((Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2))
      ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2)) ℝ :=
  mfsPairBlockMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ * (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) +
    Matrix.fromBlocks
      (rigidBodyMatrix Xf₁ c₁ * (rigidBodyMatrix Yf₁ c₁)ᵀ) 0
      0 (rigidBodyMatrix Xf₂ c₂ * (rigidBodyMatrix Yf₂ c₂)ᵀ)

/-- Definitional unfolding of `mobFMatrix`. -/
theorem mobFMatrix_def {Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ =
      mfsPairBlockMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ * (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) +
        Matrix.fromBlocks
          (rigidBodyMatrix Xf₁ c₁ * (rigidBodyMatrix Yf₁ c₁)ᵀ) 0
          0 (rigidBodyMatrix Xf₂ c₂ * (rigidBodyMatrix Yf₂ c₂)ᵀ) := rfl

/-- Action of `mobFMatrix` on a fine strength vector `beta`: evaluates `mfsPairCorrVel` plus the
fine rigid-body correction at both `Xf₁` and `Xf₂`. -/
theorem mobFMatrix_mulVec {Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) :
    mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ *ᵥ beta =
      Sum.elim
        (sampleNodalVel Xf₁ (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta) +
          rigidBodyMatrix Xf₁ c₁ *ᵥ ((rigidBodyMatrix Yf₁ c₁)ᵀ *ᵥ (beta ∘ Sum.inl)))
        (sampleNodalVel Xf₂ (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta) +
          rigidBodyMatrix Xf₂ c₂ *ᵥ ((rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ (beta ∘ Sum.inr))) := by
  have hsplit : beta = Sum.elim (beta ∘ Sum.inl) (beta ∘ Sum.inr) := by
    ext (i | i) <;> rfl
  have hpart : (mfsPairBlockMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *
        (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂)) *ᵥ beta =
      mfsPairBlockMatrix μ Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ
        Sum.elim ((1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl))
          ((1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr)) := by
    rw [← Matrix.mulVec_mulVec]
    conv_lhs => rw [hsplit, one_sub_pairFineRigidBodyProj_mulVec_elim]
  rw [mobFMatrix_def, Matrix.add_mulVec, hpart, mfsPairBlockMatrix_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, ← Matrix.mulVec_mulVec]
  have hsample : ∀ {Mf : ℕ} (Xf : Fin Mf → EuclideanSpace ℝ (Fin 2)),
      sampleNodalVel Xf (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta) =
        mfsBlockMatrix μ Xf Yf₁ *ᵥ ((1 - rigidBodyProj Yf₁ c₁) *ᵥ (beta ∘ Sum.inl)) +
          mfsBlockMatrix μ Xf Yf₂ *ᵥ ((1 - rigidBodyProj Yf₂ c₂) *ᵥ (beta ∘ Sum.inr)) := by
    intro Mf Xf
    ext ⟨m, a⟩
    rw [sampleNodalVel_apply, mfsPairCorrVel_eq_add, PiLp.add_apply, Pi.add_apply,
      mfsBlockMatrix_mulVec, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq, nodalVecEquiv_symm_eq]
  rw [hsample Xf₁, hsample Xf₂]
  ext (i | i) <;> simp [Sum.elim]

/-- Right-hand side of the fine mobility pair BVP (`main.tex:2382--2385`), canceling the cross-body
one-body basis flows on `Xf₁` and `Xf₂`. -/
def pairMobFineRhs {M₁ M₂ Mf₁ Mf₂ : ℕ}
    (phi₁ : (Fin M₁ × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (phi₂ : (Fin M₂ × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (mu₁ : Fin M₁ × Fin 2 → ℝ) (mu₂ : Fin M₂ × Fin 2 → ℝ) :
    (Fin Mf₁ × Fin 2) ⊕ (Fin Mf₂ × Fin 2) → ℝ :=
  Sum.elim (-sampleNodalVel Xf₁ (phi₂ mu₂)) (-sampleNodalVel Xf₂ (phi₁ mu₁))

/-- **Exact diagonal cancellation in `\eqref{2body_re}`.** On any isolated pair $(i, k)$ with
injective coarse nodes `X i`, `X k`, the diagonal term `mfsMobRbmMat ... *ᵥ mu` cancels
identically between `mfsOneBodyMobOp` and the subtracted rigid-body term in
`MobilityFramework.coupledMobilityPairOp`. -/
theorem coupledMobilityPairOp_mfs_diagonal_cancel {P M N Nf₁ Nf₂ : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ r : Fin P, Function.Injective (X r))
    (Y_c : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (betaMap : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ))
    (R_pair_i R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      (Fin M × Fin 2 → ℝ))
    (i k : Fin P) (mu₁ mu₂ : Fin M × Fin 2 → ℝ) :
    let phi : Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun r ↦ mfsOneBodyMobOp μ (X r) (Y_c r) (c r) tol
    let R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
      fun r ↦ mfsMobRbmMat μ (X r) (Y_c r) (c r) tol
    let eta_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun p ↦ mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) (betaMap p)
        map_add' := fun p₁ p₂ ↦ by
          ext x a; rw [Pi.add_apply, PiLp.add_apply, map_add, mfsPairCorrVel_add_beta]; rfl
        map_smul' := fun r p ↦ by
          ext x a; rw [Pi.smul_apply, PiLp.smul_apply, map_smul, mfsPairCorrVel_smul_beta]; rfl }
    coupledMobilityPairOp X R_mat phi eta_pair R_pair_i R_pair_k i k (mu₁, mu₂) =
      (mu₁ + sampleNodalVel (X i) (phi k mu₂) +
          sampleNodalVel (X i) (eta_pair (mu₁, mu₂)) + R_pair_i (mu₁, mu₂),
        mu₂ + sampleNodalVel (X k) (phi i mu₁) +
          sampleNodalVel (X k) (eta_pair (mu₁, mu₂)) + R_pair_k (mu₁, mu₂)) := by
  intro phi R_mat eta_pair
  have hmob := isMobilityOneBody_mfsOneBodyMobOp μ hX Y_c c tol
  rw [coupledMobilityPairOp_def, Prod.mk.injEq]
  refine ⟨funext fun ja ↦ ?_, funext fun ja ↦ ?_⟩
  · have hi := congrFun (hmob i mu₁) ja; dsimp [phi, R_mat] at hi ⊢; rw [hi]; ring
  · have hk := congrFun (hmob k mu₂) ja; dsimp [phi, R_mat] at hk ⊢; rw [hk]; ring

private lemma rigidBodyMatrix_mulVec_of_eq {M Mf : ℕ}
    {X : Fin M → EuclideanSpace ℝ (Fin 2)} {Xf : Fin Mf → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2)) (emb : Fin M → Fin Mf) (hemb : ∀ m, X m = Xf (emb m))
    (xi : Fin 3 → ℝ) (m : Fin M) (a : Fin 2) :
    (rigidBodyMatrix Xf c *ᵥ xi) (emb m, a) = (rigidBodyMatrix X c *ᵥ xi) (m, a) := by
  have hvec : xi = ![(WithLp.toLp 2 ![xi 0, xi 1]) 0, (WithLp.toLp 2 ![xi 0, xi 1]) 1, xi 2] := by
    ext r; fin_cases r <;> rfl
  rw [hvec, rigidBodyMatrix_mulVec, rigidBodyMatrix_mulVec, ← hemb m]

/-- **Coupled two-body mobility identity $T^{(1\text{-}2)} = I$.** When the fine BVP solver
`betaMap` solves `mobFMatrix *ᵥ betaMap (mu₁, mu₂) = pairMobFineRhs` and the coarse nodes `X i`,
`X k` lie among the fine nodes `Xf₁`, `Xf₂`, instantiating `MobilityFramework.coupledMobilityPairOp`
and `coupledMobilityPairMatrix` yields $T^{(i\text{-}k)} = 1$ and exact system reduction. -/
theorem coupledMobilityPairMatrix_mfs_eq_one_of_fineSolve {P M N Mf₁ Mf₂ Nf₁ Nf₂ : ℕ} (μ : ℝ)
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ r : Fin P, Function.Injective (X r))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2)) (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (betaMap : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
      ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ))
    {i k : Fin P} (h_emb₁ : ∃ emb₁ : Fin M → Fin Mf₁, ∀ m : Fin M, X i m = Xf₁ (emb₁ m))
    (h_emb₂ : ∃ emb₂ : Fin M → Fin Mf₂, ∀ m : Fin M, X k m = Xf₂ (emb₂ m))
    (h_solve : ∀ mu₁ mu₂ : Fin M × Fin 2 → ℝ,
      mobFMatrix μ Xf₁ Xf₂ Yf₁ (c i) Yf₂ (c k) *ᵥ betaMap (mu₁, mu₂) =
        pairMobFineRhs (mfsOneBodyMobOp μ (X i) (Y i) (c i) tol)
          (mfsOneBodyMobOp μ (X k) (Y k) (c k) tol) Xf₁ Xf₂ mu₁ mu₂) :
    let phi : Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun r ↦ mfsOneBodyMobOp μ (X r) (Y r) (c r) tol
    let R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ :=
      fun r ↦ mfsMobRbmMat μ (X r) (Y r) (c r) tol
    let eta_pair : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun p ↦ mfsPairCorrVel μ Yf₁ (c i) Yf₂ (c k) (betaMap p)
        map_add' := fun p₁ p₂ ↦ by
          ext x a; rw [Pi.add_apply, PiLp.add_apply, map_add, mfsPairCorrVel_add_beta]; rfl
        map_smul' := fun r p ↦ by
          ext x a; rw [Pi.smul_apply, PiLp.smul_apply, map_smul, mfsPairCorrVel_smul_beta]; rfl }
    let R_pair_i : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ] (Fin M × Fin 2 → ℝ) :=
      { toFun := fun p ↦
          rigidBodyMatrix (X i) (c i) *ᵥ ((rigidBodyMatrix Yf₁ (c i))ᵀ *ᵥ (betaMap p ∘ Sum.inl))
        map_add' := fun p₁ p₂ ↦ by
          have hl : betaMap (p₁ + p₂) ∘ Sum.inl = betaMap p₁ ∘ Sum.inl + betaMap p₂ ∘ Sum.inl := by
            rw [map_add]; rfl
          rw [hl, Matrix.mulVec_add, Matrix.mulVec_add]
        map_smul' := fun r p ↦ by
          have hl : betaMap (r • p) ∘ Sum.inl = r • (betaMap p ∘ Sum.inl) := by
            rw [map_smul]; rfl
          rw [hl, Matrix.mulVec_smul, Matrix.mulVec_smul, RingHom.id_apply] }
    let R_pair_k : ((Fin M × Fin 2 → ℝ) × (Fin M × Fin 2 → ℝ)) →ₗ[ℝ] (Fin M × Fin 2 → ℝ) :=
      { toFun := fun p ↦
          rigidBodyMatrix (X k) (c k) *ᵥ ((rigidBodyMatrix Yf₂ (c k))ᵀ *ᵥ (betaMap p ∘ Sum.inr))
        map_add' := fun p₁ p₂ ↦ by
          have hr : betaMap (p₁ + p₂) ∘ Sum.inr = betaMap p₁ ∘ Sum.inr + betaMap p₂ ∘ Sum.inr := by
            rw [map_add]; rfl
          rw [hr, Matrix.mulVec_add, Matrix.mulVec_add]
        map_smul' := fun r p ↦ by
          have hr : betaMap (r • p) ∘ Sum.inr = r • (betaMap p ∘ Sum.inr) := by
            rw [map_smul]; rfl
          rw [hr, Matrix.mulVec_smul, Matrix.mulVec_smul, RingHom.id_apply] }
    coupledMobilityPairMatrix X R_mat phi eta_pair R_pair_i R_pair_k i k = 1 := by
  intro phi R_mat eta_pair R_pair_i R_pair_k
  obtain ⟨emb₁, hemb₁⟩ := h_emb₁
  obtain ⟨emb₂, hemb₂⟩ := h_emb₂
  have hmob := isMobilityOneBody_mfsOneBodyMobOp μ hX Y c tol
  have h_i : ∀ mu₁ mu₂ : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X i) (eta_pair (mu₁, mu₂)) + R_pair_i (mu₁, mu₂) =
        -sampleNodalVel (X i) (phi k mu₂) := by
    intro mu₁ mu₂
    have hs := h_solve mu₁ mu₂
    rw [mobFMatrix_mulVec, pairMobFineRhs] at hs
    ext ⟨m, a⟩
    have hpt := congrFun hs (Sum.inl (emb₁ m, a))
    simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, sampleNodalVel_apply] at hpt ⊢
    rw [← hemb₁ m, rigidBodyMatrix_mulVec_of_eq (c i) emb₁ hemb₁] at hpt
    simpa [eta_pair, R_pair_i] using hpt
  have h_k : ∀ mu₁ mu₂ : Fin M × Fin 2 → ℝ,
      sampleNodalVel (X k) (eta_pair (mu₁, mu₂)) + R_pair_k (mu₁, mu₂) =
        -sampleNodalVel (X k) (phi i mu₁) := by
    intro mu₁ mu₂
    have hs := h_solve mu₁ mu₂
    rw [mobFMatrix_mulVec, pairMobFineRhs] at hs
    ext ⟨m, a⟩
    have hpt := congrFun hs (Sum.inr (emb₂ m, a))
    simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, sampleNodalVel_apply] at hpt ⊢
    rw [← hemb₂ m, rigidBodyMatrix_mulVec_of_eq (c k) emb₂ hemb₂] at hpt
    simpa [eta_pair, R_pair_k] using hpt
  exact coupledMobilityPairMatrix_eq_one hmob h_i h_k

end TwoBodyMobility

/-! ### Section 4.4: Mobility peanut compression matrices and least-squares match -/

section MobilityPeanut

/-- Projected one-body cross-evaluation matrix $Q^{(1,2)} = \mathbb{S}(\mathcal{X}_f^{(2)},
Y_1) (I - L_1) \in \mathbb{R}^{2M_f \times 2N_c}$ (`main.tex:2414`). -/
def mobQMatrix {Mf N : ℕ} (μ : ℝ) (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Mf × Fin 2) (Fin N × Fin 2) ℝ :=
  mfsBlockMatrix μ Xf_other Y * (1 - rigidBodyProj Y c)

/-- Definitional unfolding of `mobQMatrix`. -/
theorem mobQMatrix_def {Mf N : ℕ} (μ : ℝ) (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    mobQMatrix μ Xf_other Y c = mfsBlockMatrix μ Xf_other Y * (1 - rigidBodyProj Y c) := rfl

/-- Projected one-body cross-evaluation matrix $H^{(1,2)} = Q^{(1,2)} S_L^+ \in
\mathbb{R}^{2M_f \times 2M_c}$ (`main.tex:2415`). -/
def mobHMatrix {Mf M N : ℕ} (μ : ℝ) (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2))
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) : Matrix (Fin Mf × Fin 2) (Fin M × Fin 2) ℝ :=
  mobQMatrix μ Xf_other Y c * (recompletedMfsMatrix μ X Y c).truncSvdPinv tol

/-- Definitional unfolding of `mobHMatrix`. -/
theorem mobHMatrix_def {Mf M N : ℕ} (μ : ℝ) (Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2))
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) :
    mobHMatrix μ Xf_other X Y c tol =
      mobQMatrix μ Xf_other Y c * (recompletedMfsMatrix μ X Y c).truncSvdPinv tol := rfl

/-- When `Xf_other` avoids `Set.range X`, applying `mobHMatrix` to `v` evaluates `mfsOneBodyMobOp`
at the cross-body fine nodes `Xf_other`. -/
theorem mobHMatrix_mulVec {Mf M N : ℕ} (μ : ℝ)
    {Xf_other : Fin Mf → EuclideanSpace ℝ (Fin 2)} {X : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hdisj : ∀ m : Fin Mf, Xf_other m ∉ Set.range X) (Y : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (v : Fin M × Fin 2 → ℝ) :
    mobHMatrix μ Xf_other X Y c tol *ᵥ v =
      sampleNodalVel Xf_other (mfsOneBodyMobOp μ X Y c tol v) := by
  ext ⟨m, a⟩
  rw [mobHMatrix_def, mobQMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    mfsBlockMatrix_mulVec, sampleNodalVel_apply,
    mfsOneBodyMobOp_apply_of_notMem _ _ _ _ _ _ (hdisj m), mfsOneBodyExtOp_apply,
    nodalVecEquiv_symm_eq]

/-- Coarse peanut compression matrix $C^{(1\text{-}2)} = S(z, \tilde{Y}^{(1\text{-}2)})
(I - L^{\mathrm{pair}}) \in \mathbb{R}^{2M_p \times 4N_c}$ (`main.tex:2417`). -/
def mobCMatrix {Mp N₁ N₂ : ℕ} (μ : ℝ) (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Mp × Fin 2) ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  Matrix.fromCols (mfsBlockMatrix μ z Y₁) (mfsBlockMatrix μ z Y₂) *
    (1 - pairFineRigidBodyProj Y₁ c₁ Y₂ c₂)

/-- Definitional unfolding of `mobCMatrix`. -/
theorem mobCMatrix_def {Mp N₁ N₂ : ℕ} (μ : ℝ) (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    mobCMatrix μ z Y₁ c₁ Y₂ c₂ = Matrix.fromCols (mfsBlockMatrix μ z Y₁)
      (mfsBlockMatrix μ z Y₂) * (1 - pairFineRigidBodyProj Y₁ c₁ Y₂ c₂) := rfl

/-- Applying `mobCMatrix` to coarse strengths `lamTilde` evaluates `mfsPairCorrVel` at the peanut
separation surface nodes `z`. -/
@[simp, grind =]
theorem mobCMatrix_mulVec {Mp N₁ N₂ : ℕ} (μ : ℝ) (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (lamTilde : (Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2) → ℝ) :
    mobCMatrix μ z Y₁ c₁ Y₂ c₂ *ᵥ lamTilde =
      sampleNodalVel z (mfsPairCorrVel μ Y₁ c₁ Y₂ c₂ lamTilde) := by
  have hsplit : lamTilde = Sum.elim (lamTilde ∘ Sum.inl) (lamTilde ∘ Sum.inr) := by
    ext (i | i) <;> rfl
  rw [mobCMatrix_def, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [hsplit, one_sub_pairFineRigidBodyProj_mulVec_elim, Matrix.fromCols_mulVec_sumElim]
  ext ⟨p, a⟩
  rw [Pi.add_apply, sampleNodalVel_apply, mfsPairCorrVel_eq_add, PiLp.add_apply,
    mfsBlockMatrix_mulVec, mfsBlockMatrix_mulVec, nodalVecEquiv_symm_eq, nodalVecEquiv_symm_eq]

/-- Fine peanut evaluation matrix $D^{(1\text{-}2)} = S(z, \mathcal{Y}^{(1\text{-}2)})
(I - \mathcal{L}^{(1\text{-}2)}) \in \mathbb{R}^{2M_p \times 4N_f}$ (`main.tex:2418`). -/
def mobDMatrix {Mp Nf₁ Nf₂ : ℕ} (μ : ℝ) (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin Mp × Fin 2) ((Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2)) ℝ :=
  Matrix.fromCols (mfsBlockMatrix μ z Yf₁) (mfsBlockMatrix μ z Yf₂) *
    (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂)

/-- Definitional unfolding of `mobDMatrix`. -/
theorem mobDMatrix_def {Mp Nf₁ Nf₂ : ℕ} (μ : ℝ) (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    mobDMatrix μ z Yf₁ c₁ Yf₂ c₂ = Matrix.fromCols (mfsBlockMatrix μ z Yf₁)
      (mfsBlockMatrix μ z Yf₂) * (1 - pairFineRigidBodyProj Yf₁ c₁ Yf₂ c₂) := rfl

/-- Applying `mobDMatrix` to fine strengths `beta` evaluates `mfsPairCorrVel` at the peanut
separation surface nodes `z`. -/
@[simp, grind =]
theorem mobDMatrix_mulVec {Mp Nf₁ Nf₂ : ℕ} (μ : ℝ) (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (beta : (Fin Nf₁ × Fin 2) ⊕ (Fin Nf₂ × Fin 2) → ℝ) :
    mobDMatrix μ z Yf₁ c₁ Yf₂ c₂ *ᵥ beta =
      sampleNodalVel z (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta) :=
  mobCMatrix_mulVec μ z Yf₁ c₁ Yf₂ c₂ beta

/-- End-to-end mobility peanut compression matrix
$A^{(1\text{-}2)} = -(C^{(1\text{-}2)})^+ D^{(1\text{-}2)} (F^{(1\text{-}2)})^+
\begin{bmatrix} 0 & Q^{(2,1)} \\ Q^{(1,2)} & 0 \end{bmatrix} \in \mathbb{R}^{4N_c \times 4N_c}$
(`main.tex:2419`). -/
def mobAMatrix {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2)) (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2)) (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ) :
    Matrix ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  -((mobCMatrix μ z Y₁ c₁ Y₂ c₂).truncSvdPinv tol_c * mobDMatrix μ z Yf₁ c₁ Yf₂ c₂ *
    (mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *
    Matrix.fromBlocks 0 (mobQMatrix μ Xf₁ Y₂ c₂) (mobQMatrix μ Xf₂ Y₁ c₁) 0)

/-- Definitional unfolding of `mobAMatrix`. -/
theorem mobAMatrix_def {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2)) (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2))
    (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2)) (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (c₁ : EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (c₂ : EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ) :
    mobAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ c₁ Y₂ c₂ tol_c tol_f =
      -((mobCMatrix μ z Y₁ c₁ Y₂ c₂).truncSvdPinv tol_c * mobDMatrix μ z Yf₁ c₁ Yf₂ c₂ *
        (mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *
        Matrix.fromBlocks 0 (mobQMatrix μ Xf₁ Y₂ c₂) (mobQMatrix μ Xf₂ Y₁ c₁) 0) := rfl

/-- **Least-squares peanut compression theorem (`\eqref{peanut_mob}`).** Applying `mobAMatrix` to
coarse pair strengths `(lamBar₁, lamBar₂)` yields the TSVD least-squares minimizer `lamTilde`
matching the coarse projected flow `mobCMatrix *ᵥ lamTilde` against the fine projected flow
`mobDMatrix *ᵥ beta` at the peanut separation nodes `z` (and for `tol_c ≤ 0`, the exact
Moore–Penrose least-squares minimizer of `mobCMatrix`). -/
theorem peanut_mob_leastSquares {Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ} (μ : ℝ)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (tol_c tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let C := mobCMatrix μ z Y₁ c₁ Y₂ c₂
    let beta := -((mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *ᵥ
      Sum.elim (mobQMatrix μ Xf₁ Y₂ c₂ *ᵥ lamBar₂) (mobQMatrix μ Xf₂ Y₁ c₁ *ᵥ lamBar₁))
    let b := WithLp.toLp 2 (sampleNodalVel z (mfsPairCorrVel μ Yf₁ c₁ Yf₂ c₂ beta))
    let lamTilde := mobAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ c₁ Y₂ c₂ tol_c tol_f *ᵥ
      Sum.elim lamBar₁ lamBar₂
    (C.truncSvdTol tol_c).IsLeastSquaresSol b (WithLp.toLp 2 lamTilde) ∧
      (tol_c ≤ 0 → C.IsLeastSquaresSol b (WithLp.toLp 2 lamTilde)) := by
  intro C beta b lamTilde
  have hblk : Matrix.fromBlocks 0 (mobQMatrix μ Xf₁ Y₂ c₂) (mobQMatrix μ Xf₂ Y₁ c₁) 0 *ᵥ
      Sum.elim lamBar₁ lamBar₂ =
      Sum.elim (mobQMatrix μ Xf₁ Y₂ c₂ *ᵥ lamBar₂) (mobQMatrix μ Xf₂ Y₁ c₁ *ᵥ lamBar₁) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  have hlam : lamTilde = C.truncSvdPinv tol_c *ᵥ b.ofLp := by
    have hb_eq : b.ofLp = mobDMatrix μ z Yf₁ c₁ Yf₂ c₂ *ᵥ beta :=
      (mobDMatrix_mulVec μ z Yf₁ c₁ Yf₂ c₂ beta).symm
    dsimp [lamTilde]
    rw [mobAMatrix_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hblk, ← Matrix.mulVec_neg, ← Matrix.mulVec_neg]
    exact congrArg (C.truncSvdPinv tol_c *ᵥ ·) hb_eq.symm
  have hlin : (C.truncSvdPinv tol_c).toEuclideanLin b = WithLp.toLp 2 lamTilde := by
    ext i; rw [hlam]; rfl
  have htsvd := hlin ▸ Matrix.isLeastSquaresSol_truncSvdPinv C tol_c b
  exact ⟨htsvd, fun htol ↦ by rwa [Matrix.truncSvdTol_eq_self_of_nonpos C htol] at htsvd⟩

/-- **Zero coarse force and torque of the peanut-compressed flow.** Every coarse compressed
correction field `mfsPairCorrVel μ Y₁ (c i) Y₂ (c k) lamTilde` (in particular for `lamTilde`
returned by `mobAMatrix`) exerts zero net hydrodynamic force and zero net hydrodynamic torque on
both bodies $i$ and $k$ in the pair, and solves the homogeneous Stokes system on `fluidDomain`. -/
theorem peanut_mob_compressed_hydrodynamic_zero {P Mf₁ Mf₂ Nf₁ Nf₂ Mp N₁ N₂ : ℕ}
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {i k : Fin P} (hRi : 0 < R i) (hRk : 0 < R k)
    (z : Fin Mp → EuclideanSpace ℝ (Fin 2))
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (hY₁_in : ∀ j, ‖Y₁ j - c i‖ < R i) (hY₁_out : ∀ j, R k < ‖Y₁ j - c k‖)
    (hY₂_in : ∀ j, ‖Y₂ j - c k‖ < R k) (hY₂_out : ∀ j, R i < ‖Y₂ j - c i‖)
    (tol_c tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let lamTilde := mobAMatrix μ z Xf₁ Xf₂ Yf₁ Yf₂ Y₁ (c i) Y₂ (c k) tol_c tol_f *ᵥ
      Sum.elim lamBar₁ lamBar₂
    (diskHydrodynamicForce μ (mfsPairCorrVel μ Y₁ (c i) Y₂ (c k) lamTilde)
        (mfsPairCorrPress Y₁ (c i) Y₂ (c k) lamTilde) c R i = 0 ∧
      diskHydrodynamicTorque μ (mfsPairCorrVel μ Y₁ (c i) Y₂ (c k) lamTilde)
        (mfsPairCorrPress Y₁ (c i) Y₂ (c k) lamTilde) c R i = 0) ∧
    (diskHydrodynamicForce μ (mfsPairCorrVel μ Y₁ (c i) Y₂ (c k) lamTilde)
        (mfsPairCorrPress Y₁ (c i) Y₂ (c k) lamTilde) c R k = 0 ∧
      diskHydrodynamicTorque μ (mfsPairCorrVel μ Y₁ (c i) Y₂ (c k) lamTilde)
        (mfsPairCorrPress Y₁ (c i) Y₂ (c k) lamTilde) c R k = 0) ∧
    IsHomogeneousStokesOn (fluidDomain c R) μ (mfsPairCorrVel μ Y₁ (c i) Y₂ (c k) lamTilde)
      (mfsPairCorrPress Y₁ (c i) Y₂ (c k) lamTilde) := by
  intro lamTilde
  have hz := mfsPairCorrVel_hydrodynamic_zero_pair hμ c R hRi hRk Y₁ Y₂
    hY₁_in hY₁_out hY₂_in hY₂_out lamTilde
  refine ⟨hz.1, hz.2, isHomogeneousStokesOn_mfsPairCorrVel hμ c R
    (fun j ↦ (mem_particleClosureUnion.mpr
      ⟨i, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hY₁_in j).le)⟩))
    (fun j ↦ (mem_particleClosureUnion.mpr
      ⟨k, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hY₂_in j).le)⟩))
    (c i) (c k) lamTilde⟩

/-- Global compressed mobility velocity field (`main.tex:2404`):
$u(x) = \sum_{i = 1}^P \mathbb{S}(x, Y^{(i)}) [(I - L_i) \lambda^{(i)} + \lambda_0^{(i)}]$,
where $\lambda = \mathrm{resTotalCoarseStrengths}\;\mathrm{pairs}\;\bar{\lambda}\;
\tilde{\lambda}$. -/
def mobPeanutCoarseVel {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mfsMobRepVel μ Y c (resTotalCoarseStrengths pairs lamBar lamTilde) lam0 x

/-- Definitional unfolding of `mobPeanutCoarseVel`. -/
theorem mobPeanutCoarseVel_def {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mobPeanutCoarseVel μ Y c pairs lamBar lamTilde lam0 x =
      mfsMobRepVel μ Y c (resTotalCoarseStrengths pairs lamBar lamTilde) lam0 x := rfl

/-- Associated pressure field of `mobPeanutCoarseVel`. -/
def mobPeanutCoarsePress {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mfsMobRepPress Y c (resTotalCoarseStrengths pairs lamBar lamTilde) lam0 x

/-- Definitional unfolding of `mobPeanutCoarsePress`. -/
theorem mobPeanutCoarsePress_def {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (pairs : Finset (Fin P × Fin P))
    (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mobPeanutCoarsePress Y c pairs lamBar lamTilde lam0 x =
      mfsMobRepPress Y c (resTotalCoarseStrengths pairs lamBar lamTilde) lam0 x := rfl

/-- **Exterior Stokes PDE satisfaction of `mobPeanutCoarseVel` (`main.tex:2404`).** -/
theorem isHomogeneousStokesOn_mobPeanutCoarseFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)} (hY : ∀ i j, Y i j ∈ particleClosureUnion c R)
    (pairs : Finset (Fin P × Fin P)) (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) :
    IsHomogeneousStokesOn (fluidDomain c R) μ
      (mobPeanutCoarseVel μ Y c pairs lamBar lamTilde lam0)
      (mobPeanutCoarsePress Y c pairs lamBar lamTilde lam0) :=
  isHomogeneousStokesOn_mfsMobRepVel hμ c R Y hY _ lam0

private lemma mobPeanutCoarse_prep {P N : ℕ} (μ : ℝ) (c : Fin P → EuclideanSpace ℝ (Fin 2))
    (R : Fin P → ℝ) (r : Fin P) {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)}
    (hY_in : ∀ j, ‖Y r j - c r‖ < R r) (hY_out : ∀ {i : Fin P}, i ≠ r → ∀ j, R r < ‖Y i j - c r‖)
    (pairs : Finset (Fin P × Fin P)) (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ)
    (lam0 : Fin P → Fin N × Fin 2 → ℝ) :
    let lam := resTotalCoarseStrengths pairs lamBar lamTilde
    let g : Fin P × Fin N → EuclideanSpace ℝ (Fin 2) := fun ij ↦
      nodalVecEquiv.symm ((1 - rigidBodyProj (Y ij.1) (c ij.1)) *ᵥ lam ij.1 + lam0 ij.1) ij.2
    (mobPeanutCoarseVel μ Y c pairs lamBar lamTilde lam0 =
        stokesletSumVel μ (fun ij : Fin P × Fin N ↦ Y ij.1 ij.2) g ∧
      mobPeanutCoarsePress Y c pairs lamBar lamTilde lam0 =
        stokesletSumPress (fun ij : Fin P × Fin N ↦ Y ij.1 ij.2) g) ∧
    (∀ ij : Fin P × Fin N, ‖Y ij.1 ij.2 - c r‖ ≠ R r) ∧
    (Finset.univ.filter fun ij : Fin P × Fin N ↦ ‖Y ij.1 ij.2 - c r‖ < R r) =
      Finset.univ.map ⟨Prod.mk r, Prod.mk_right_injective r⟩ := by
  intro lam g
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext x a
    rw [mobPeanutCoarseVel_def, mfsMobRepVel_def, stokesletSumVel_def, Fintype.sum_prod_type]
    simp [stokesletSumVel_def, g, lam]
  · ext x
    rw [mobPeanutCoarsePress_def, mfsMobRepPress_def, stokesletSumPress_def, Fintype.sum_prod_type]
    simp [stokesletSumPress_def, g, lam]
  · intro ij; by_cases h : ij.1 = r
    · rw [h]; exact (hY_in ij.2).ne
    · exact (hY_out h ij.2).ne'
  · ext ⟨i, j⟩; by_cases hi : i = r
    · subst hi; simp [hY_in j]
    · simp [Ne.symm hi, not_lt.mpr (hY_out hi j).le]

/-- **Exact hydrodynamic force of the compressed coarse mobility flow (`main.tex:2404`).** For
any completion strengths `lam0 r = mobCompletionStrengths (Y r) (c r) (ft r)`, adding arbitrary
peanut-compressed strengths `(1 - L) lam` leaves the net outward-normal hydrodynamic force on disk
`r` equal to `-(WithLp.toLp 2 ![ft r 0, ft r 1])`. -/
theorem diskHydrodynamicForce_mobPeanutCoarseFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (r : Fin P) (hR : 0 < R r)
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)} (hY_in : ∀ j, ‖Y r j - c r‖ < R r)
    (hY_out : ∀ {i : Fin P}, i ≠ r → ∀ j, R r < ‖Y i j - c r‖) (hY_ne : ∃ j₁ j₂, Y r j₁ ≠ Y r j₂)
    (pairs : Finset (Fin P × Fin P)) (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ) (ft : Fin P → Fin 3 → ℝ) :
    let lam0 := fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i)
    diskHydrodynamicForce μ (mobPeanutCoarseVel μ Y c pairs lamBar lamTilde lam0)
        (mobPeanutCoarsePress Y c pairs lamBar lamTilde lam0) c R r =
      -(WithLp.toLp 2 ![ft r 0, ft r 1]) := by
  intro lam0
  obtain ⟨⟨hv, hp⟩, hne, hfilt⟩ :=
    mobPeanutCoarse_prep μ c R r hY_in hY_out pairs lamBar lamTilde lam0
  rw [hv, hp, diskHydrodynamicForce_stokesletSum hμ c R r hR _ _ hne, hfilt, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hKT := rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj (Y r) (c r)
    (resTotalCoarseStrengths pairs lamBar lamTilde r)
  have hKT0 := rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths (c r) hY_ne (ft r)
  rw [rigidBodyMatrix_transpose_mulVec] at hKT hKT0
  ext a; fin_cases a
  · have h0 := congrFun hKT 0; have h0' := congrFun hKT0 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0 h0'
    simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, nodalVecEquiv_symm_apply,
      Pi.add_apply]
    change -(∑ j : Fin N, (((1 - rigidBodyProj (Y r) (c r)) *ᵥ
        resTotalCoarseStrengths pairs lamBar lamTilde r) (j, 0) + lam0 r (j, 0))) = -(ft r 0)
    rw [Finset.sum_add_distrib, h0, zero_add]; exact congrArg Neg.neg h0'
  · have h1 := congrFun hKT 1; have h1' := congrFun hKT0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1 h1'
    simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, nodalVecEquiv_symm_apply,
      Pi.add_apply]
    change -(∑ j : Fin N, (((1 - rigidBodyProj (Y r) (c r)) *ᵥ
        resTotalCoarseStrengths pairs lamBar lamTilde r) (j, 1) + lam0 r (j, 1))) = -(ft r 1)
    rw [Finset.sum_add_distrib, h1, zero_add]; exact congrArg Neg.neg h1'

/-- **Exact hydrodynamic torque of the compressed coarse mobility flow (`main.tex:2404`).** -/
theorem diskHydrodynamicTorque_mobPeanutCoarseFlow {P N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ) (r : Fin P) (hR : 0 < R r)
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)} (hY_in : ∀ j, ‖Y r j - c r‖ < R r)
    (hY_out : ∀ {i : Fin P}, i ≠ r → ∀ j, R r < ‖Y i j - c r‖) (hY_ne : ∃ j₁ j₂, Y r j₁ ≠ Y r j₂)
    (pairs : Finset (Fin P × Fin P)) (lamBar : Fin P → Fin N × Fin 2 → ℝ)
    (lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ) (ft : Fin P → Fin 3 → ℝ) :
    let lam0 := fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i)
    diskHydrodynamicTorque μ (mobPeanutCoarseVel μ Y c pairs lamBar lamTilde lam0)
        (mobPeanutCoarsePress Y c pairs lamBar lamTilde lam0) c R r =
      -(ft r 2) := by
  intro lam0
  obtain ⟨⟨hv, hp⟩, hne, hfilt⟩ :=
    mobPeanutCoarse_prep μ c R r hY_in hY_out pairs lamBar lamTilde lam0
  rw [hv, hp, diskHydrodynamicTorque_stokesletSum hμ c R r hR _ _ hne, hfilt, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hKT := congrFun (rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj (Y r) (c r)
    (resTotalCoarseStrengths pairs lamBar lamTilde r)) 2
  have hKT0 := congrFun
    (rigidBodyMatrix_transpose_mulVec_mobCompletionStrengths (c r) hY_ne (ft r)) 2
  rw [rigidBodyMatrix_transpose_mulVec] at hKT hKT0
  simp only [Matrix.cons_val, Pi.zero_apply] at hKT hKT0
  have hsplit : (∑ j : Fin N, inner ℝ (nodalVecEquiv.symm ((1 - rigidBodyProj (Y r) (c r)) *ᵥ
        resTotalCoarseStrengths pairs lamBar lamTilde r + lam0 r) j)
        (planarPerp (Y r j - c r))) =
      (∑ j : Fin N, inner ℝ (nodalVecEquiv.symm ((1 - rigidBodyProj (Y r) (c r)) *ᵥ
        resTotalCoarseStrengths pairs lamBar lamTilde r) j) (planarPerp (Y r j - c r))) +
      (∑ j : Fin N, inner ℝ (nodalVecEquiv.symm (lam0 r) j) (planarPerp (Y r j - c r))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← inner_add_left]; rfl
  have h1 : (∑ j : Fin N, inner ℝ (nodalVecEquiv.symm ((1 - rigidBodyProj (Y r) (c r)) *ᵥ
      resTotalCoarseStrengths pairs lamBar lamTilde r) j) (planarPerp (Y r j - c r))) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hKT
    congr 1; ext a; fin_cases a <;> simp [nodalVecEquiv_symm_apply]
  have h2 : (∑ j : Fin N, inner ℝ (nodalVecEquiv.symm (lam0 r) j)
      (planarPerp (Y r j - c r))) = ft r 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hKT0
    congr 1; ext a; fin_cases a <;> simp [lam0, nodalVecEquiv_symm_apply]
  rw [hsplit, h1, zero_add, h2]

/-- Precomputed $6 \times 4N_c$ rigid-body velocity extraction matrix
`E_{vw}^{(1-2)} = diag(Kf₁ᵀ, Kf₂ᵀ) * (F^{(1-2)})⁺ * [0, Q^{(2,1)}; Q^{(1,2)}, 0]` for Section
4.4 (`main.tex:2410`, matching `\eqref{rbm2}`). Note that both minus signs from `\eqref{rbm2}` and
the fine pair BVP solve cancel to `+`. -/
def mobEvwMatrix {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_f : ℝ) : Matrix (Fin 3 ⊕ Fin 3) ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *
    (mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *
    Matrix.fromBlocks 0 (mobQMatrix μ Xf₁ Y₂ c₂) (mobQMatrix μ Xf₂ Y₁ c₁) 0

/-- Definitional unfolding of `mobEvwMatrix`. -/
theorem mobEvwMatrix_def {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_f : ℝ) :
    mobEvwMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f =
      Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *
        (mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *
        Matrix.fromBlocks 0 (mobQMatrix μ Xf₁ Y₂ c₂) (mobQMatrix μ Xf₂ Y₁ c₁) 0 := rfl

/-- Action of `mobEvwMatrix` on coarse one-body strengths matches `-(diag(Kf₁ᵀ, Kf₂ᵀ) *ᵥ beta)`
for the fine pair mobility strengths `beta`. -/
theorem mobEvwMatrix_mulVec_eq {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let beta := -((mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *ᵥ
      Sum.elim (mobQMatrix μ Xf₁ Y₂ c₂ *ᵥ lamBar₂) (mobQMatrix μ Xf₂ Y₁ c₁ *ᵥ lamBar₁))
    mobEvwMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ Sum.elim lamBar₁ lamBar₂ =
      -(Matrix.fromBlocks (rigidBodyMatrix Yf₁ c₁)ᵀ 0 0 (rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ beta) := by
  intro beta
  have hblk : Matrix.fromBlocks 0 (mobQMatrix μ Xf₁ Y₂ c₂) (mobQMatrix μ Xf₂ Y₁ c₁) 0 *ᵥ
      Sum.elim lamBar₁ lamBar₂ =
      Sum.elim (mobQMatrix μ Xf₁ Y₂ c₂ *ᵥ lamBar₂) (mobQMatrix μ Xf₂ Y₁ c₁ *ᵥ lamBar₁) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  dsimp [beta]
  rw [mobEvwMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hblk,
    Matrix.mulVec_neg, neg_neg]

/-- Pairwise rigid-body velocity extraction identity matching `\eqref{rbm2}` and Section 4.4
(`main.tex:2410`). -/
theorem mobTwoBodyVelocity_eq_add_mobEvwMatrix {Mf₁ Mf₂ Nf₁ Nf₂ N₁ N₂ : ℕ} (μ : ℝ)
    (Xf₁ : Fin Mf₁ → EuclideanSpace ℝ (Fin 2)) (Xf₂ : Fin Mf₂ → EuclideanSpace ℝ (Fin 2))
    (Yf₁ : Fin Nf₁ → EuclideanSpace ℝ (Fin 2)) (c₁ : EuclideanSpace ℝ (Fin 2))
    (Yf₂ : Fin Nf₂ → EuclideanSpace ℝ (Fin 2)) (c₂ : EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (tol_f : ℝ) (lamBar₁ : Fin N₁ × Fin 2 → ℝ) (lamBar₂ : Fin N₂ × Fin 2 → ℝ) :
    let beta := -((mobFMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂).truncSvdPinv tol_f *ᵥ
      Sum.elim (mobQMatrix μ Xf₁ Y₂ c₂ *ᵥ lamBar₂) (mobQMatrix μ Xf₂ Y₁ c₁ *ᵥ lamBar₁));
    (-(Matrix.fromBlocks (rigidBodyMatrix Y₁ c₁)ᵀ 0 0 (rigidBodyMatrix Y₂ c₂)ᵀ *ᵥ
        Sum.elim lamBar₁ lamBar₂)) +
      mobEvwMatrix μ Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ Sum.elim lamBar₁ lamBar₂ =
      pairRigidBodyVelAnsatz Y₁ c₁ Y₂ c₂ Yf₁ Yf₂ lamBar₁ lamBar₂ beta 0 := by
  intro beta; rw [mobEvwMatrix_mulVec_eq, pairRigidBodyVelAnsatz, add_zero]; abel

/-- **Mobility peanut matrix-vector apply (`main.tex:2407--2415`, Section 4.4 adaptation of
Algorithm 3).** Computes one-body coarse strengths `lamBar i = (S_L^{(i)})⁺ mu i`, updates `lam`
using `resTotalCoarseStrengths pairs lamBar lamTilde`, evaluates global projected MFS interactions
on `(1 - L) lam`, subtracts each close pair's local coarse correction and cross-body evaluation
`mobHMatrix`, and subtracts the diagonal projected block `S^{(rr)}(1 - L_r) lamBar r` while adding
back `mu r`. -/
def mobPeanutMatvec {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (c_pos : Fin P → EuclideanSpace ℝ (Fin 2))
    (tol : ℝ) (pairs : Finset (Fin P × Fin P))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (r : Fin P) : Fin M × Fin 2 → ℝ :=
  let lamBar : Fin P → Fin N × Fin 2 → ℝ :=
    fun i ↦ (recompletedMfsMatrix μ (X i) (Y i) (c_pos i)).truncSvdPinv tol *ᵥ mu i
  let lamTilde : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ :=
    fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k)
  let lam := resTotalCoarseStrengths pairs lamBar lamTilde
  let uAll : Fin M × Fin 2 → ℝ := ∑ j : Fin P,
    mfsBlockMatrix μ (X r) (Y j) *ᵥ ((1 - rigidBodyProj (Y j) (c_pos j)) *ᵥ lam j)
  let pairCorr : Fin M × Fin 2 → ℝ := ∑ c ∈ pairs,
    ((if r = c.1 then
        mfsBlockMatrix μ (X c.1) (Y c.1) *ᵥ
            ((1 - rigidBodyProj (Y c.1) (c_pos c.1)) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl)) +
          mfsBlockMatrix μ (X c.1) (Y c.2) *ᵥ
            ((1 - rigidBodyProj (Y c.2) (c_pos c.2)) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr)) +
          mobHMatrix μ (X c.1) (X c.2) (Y c.2) (c_pos c.2) tol *ᵥ mu c.2
      else 0) +
     (if r = c.2 then
        mfsBlockMatrix μ (X c.2) (Y c.1) *ᵥ
            ((1 - rigidBodyProj (Y c.1) (c_pos c.1)) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inl)) +
          mfsBlockMatrix μ (X c.2) (Y c.2) *ᵥ
            ((1 - rigidBodyProj (Y c.2) (c_pos c.2)) *ᵥ ((lamTilde c.1 c.2) ∘ Sum.inr)) +
          mobHMatrix μ (X c.2) (X c.1) (Y c.1) (c_pos c.1) tol *ᵥ mu c.1
      else 0))
  uAll - pairCorr -
    mfsBlockMatrix μ (X r) (Y r) *ᵥ ((1 - rigidBodyProj (Y r) (c_pos r)) *ᵥ lamBar r) + mu r

/-- When `pairs = ∅`, `mobPeanutMatvec` reduces identically to multiplying stacked `mu` by the
one-body mobility preconditioned matrix `mobOneBodyPrecMatrix`. -/
theorem mobPeanutMatvec_empty_eq_mobOneBodyPrecMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin P → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (A_pair : Fin P → Fin P →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) :
    stackBodyVecs (mobPeanutMatvec μ X Y c_pos tol ∅ A_pair mu) =
      mobOneBodyPrecMatrix μ X Y c_pos tol *ᵥ stackBodyVecs mu := by
  ext ⟨r, ma⟩
  rw [stackBodyVecs_apply, mobPeanutMatvec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  set g : Fin P → Fin M × Fin 2 → ℝ := fun j ↦ mfsBlockMatrix μ (X r) (Y j) *ᵥ
    ((1 - rigidBodyProj (Y j) (c_pos j)) *ᵥ
      ((recompletedMfsMatrix μ (X j) (Y j) (c_pos j)).truncSvdPinv tol *ᵥ mu j))
  have hsum_j : ∀ j : Fin P, (∑ qb : Fin M × Fin 2,
      mobOneBodyPrecMatrix μ X Y c_pos tol (r, ma) (j, qb) * stackBodyVecs mu (j, qb)) =
      if r = j then mu r ma else g j ma := by
    intro j; by_cases hrj : r = j
    · subst hrj; simp [mobOneBodyPrecMatrix_apply, Matrix.one_apply, stackBodyVecs_apply]
    · simp only [mobOneBodyPrecMatrix_apply, hrj, ↓reduceIte, stackBodyVecs_apply]
      change ((mfsBlockMatrix μ (X r) (Y j) * (1 - rigidBodyProj (Y j) (c_pos j)) *
        (recompletedMfsMatrix μ (X j) (Y j) (c_pos j)).truncSvdPinv tol) *ᵥ mu j) ma = g j ma
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [hsum_j]
  have hsum_off : (∑ j : Fin P, g j) ma - g r ma = ∑ j ∈ Finset.univ.erase r, g j ma := by
    rw [Finset.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]; ring
  have hrhs_off : (∑ x : Fin P, if r = x then mu r ma else g x ma) =
      mu r ma + ∑ j ∈ Finset.univ.erase r, g j ma := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [↓reduceIte, add_right_inj]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  have htot (lb : Fin P → Fin N × Fin 2 → ℝ)
      (lt : Fin P → Fin P → (Fin N × Fin 2) ⊕ (Fin N × Fin 2) → ℝ) :
      resTotalCoarseStrengths (∅ : Finset (Fin P × Fin P)) lb lt = lb := by
    ext r' na
    change (lb r' + ∑ c ∈ (∅ : Finset (Fin P × Fin P)),
      ((if r' = c.1 then (lt c.1 c.2) ∘ Sum.inl else 0) +
        (if r' = c.2 then (lt c.1 c.2) ∘ Sum.inr else 0))) na = lb r' na
    rw [Finset.sum_empty, add_zero]
  simp only [htot, Finset.sum_empty, Pi.add_apply, Pi.sub_apply, sub_zero]
  change (∑ j : Fin P, g j) ma - g r ma + mu r ma = _
  rw [hsum_off, hrhs_off]; ring

/-- **Exact isolated-pair identity theorem for `mobPeanutMatvec` (`main.tex:2407`).**
For an isolated contact pair `P = 2` with `pairs = {(0, 1)}`, regardless of `tol` and `A_pair`,
all off-diagonal, compressed pair, and diagonal MFS contributions cancel identically, yielding
`mobPeanutMatvec μ X Y c_pos tol {(0, 1)} A_pair mu = mu`. -/
theorem mobPeanutMatvec_fin_two_eq_id {M N : ℕ} (μ : ℝ)
    (X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin 2 → Fin N → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin 2 → EuclideanSpace ℝ (Fin 2)) (tol : ℝ) (A_pair : Fin 2 → Fin 2 →
      Matrix ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) ℝ)
    (mu : Fin 2 → Fin M × Fin 2 → ℝ) :
    mobPeanutMatvec μ X Y c_pos tol {(0, 1)} A_pair mu = mu := by
  ext r ma; dsimp only [mobPeanutMatvec]
  have hH0 : mobHMatrix μ (X 0) (X 1) (Y 1) (c_pos 1) tol *ᵥ mu 1 =
      mfsBlockMatrix μ (X 0) (Y 1) *ᵥ ((1 - rigidBodyProj (Y 1) (c_pos 1)) *ᵥ
        ((recompletedMfsMatrix μ (X 1) (Y 1) (c_pos 1)).truncSvdPinv tol *ᵥ mu 1)) := by
    rw [mobHMatrix_def, mobQMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hH1 : mobHMatrix μ (X 1) (X 0) (Y 0) (c_pos 0) tol *ᵥ mu 0 =
      mfsBlockMatrix μ (X 1) (Y 0) *ᵥ ((1 - rigidBodyProj (Y 0) (c_pos 0)) *ᵥ
        ((recompletedMfsMatrix μ (X 0) (Y 0) (c_pos 0)).truncSvdPinv tol *ᵥ mu 0)) := by
    rw [mobHMatrix_def, mobQMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  fin_cases r
  · simp only [Fin.zero_eta, Finset.sum_singleton, ↓reduceIte, Fin.isValue, zero_ne_one,
      Fin.sum_univ_two, resTotalCoarseStrengths_pair_fin_two_zero,
      resTotalCoarseStrengths_pair_fin_two_one, hH0, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]; ring
  · simp only [Fin.mk_one, Finset.sum_singleton, Fin.isValue, one_ne_zero, ↓reduceIte,
      Fin.sum_univ_two, resTotalCoarseStrengths_pair_fin_two_zero,
      resTotalCoarseStrengths_pair_fin_two_one, hH1, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]; ring

/-- Output record of the Section 4.4 mobility peanut post-processing procedure
(`main.tex:2408--2410`): recovered translational and angular rigid-body velocities
`{v^{(i)}, ω^{(i)}}_{i=1}^P`, together with coarse and fine strength vectors `lam`, `lamBar`, and
`betaPairs`. -/
structure MobPeanutOutput (P Nc Nf : ℕ) where
  /-- Recovered per-body translational velocities `{v^{(i)}}_{i=1}^P`. -/
  velocities : Fin P → EuclideanSpace ℝ (Fin 2)
  /-- Recovered per-body angular velocities `{ω^{(i)}}_{i=1}^P`. -/
  angularVels : Fin P → ℝ
  /-- Total peanut-compressed coarse Stokeslet strengths `lam` on each body. -/
  lam : Fin P → Fin Nc × Fin 2 → ℝ
  /-- One-body coarse Stokeslet strengths `lamBar` on each body. -/
  lamBar : Fin P → Fin Nc × Fin 2 → ℝ
  /-- Pairwise fine Stokeslet correction strengths `betaPairs` for each pair `(i, k)`. -/
  betaPairs : Fin P → Fin P → (Fin Nf × Fin 2) ⊕ (Fin Nf × Fin 2) → ℝ

/-- **Section 4.4 mobility peanut post-processing (`main.tex:2408--2410`).** Given a solved
coarse boundary vector `mu : Fin P → Fin M × Fin 2 → ℝ`, recovers `lamBar`, accumulates the coarse
`-Kᵀ lamBar` and fine `E_{vw} [lamBar_i; lamBar_k]` rigid-body velocities across all close pairs
(`\eqref{rbm2}`), and reconstructs `lam` and `betaPairs`. -/
def mobPeanutPostprocess {P M Nc Mf Nf : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin P → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin P → EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ) (pairs : Finset (Fin P × Fin P))
    (Xf_pair : Fin P → Fin P →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin P → Fin P →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) : MobPeanutOutput P Nc Nf :=
  let lamBar : Fin P → Fin Nc × Fin 2 → ℝ :=
    fun i ↦ (recompletedMfsMatrix μ (X i) (Y i) (c_pos i)).truncSvdPinv tol_c *ᵥ mu i
  let vw_raw : Fin P → Fin 3 → ℝ := fun r ↦
    -((rigidBodyMatrix (Y r) (c_pos r))ᵀ *ᵥ lamBar r) +
      ∑ c ∈ pairs,
        let evw := mobEvwMatrix μ (Xf_pair c.1 c.2).1 (Xf_pair c.1 c.2).2
          (Yf_pair c.1 c.2).1 (c_pos c.1) (Yf_pair c.1 c.2).2 (c_pos c.2)
          (Y c.1) (Y c.2) tol_f *ᵥ Sum.elim (lamBar c.1) (lamBar c.2)
        ((if r = c.1 then evw ∘ Sum.inl else 0) + (if r = c.2 then evw ∘ Sum.inr else 0))
  let betaPairs : Fin P → Fin P → (Fin Nf × Fin 2) ⊕ (Fin Nf × Fin 2) → ℝ := fun i k ↦
    -((mobFMatrix μ (Xf_pair i k).1 (Xf_pair i k).2 (Yf_pair i k).1 (c_pos i)
          (Yf_pair i k).2 (c_pos k)).truncSvdPinv tol_f *ᵥ
      Sum.elim (mobQMatrix μ (Xf_pair i k).1 (Y k) (c_pos k) *ᵥ lamBar k)
        (mobQMatrix μ (Xf_pair i k).2 (Y i) (c_pos i) *ᵥ lamBar i))
  let lam := resTotalCoarseStrengths pairs lamBar
    (fun i k ↦ A_pair i k *ᵥ Sum.elim (lamBar i) (lamBar k))
  { velocities := fun r ↦ WithLp.toLp 2 ![vw_raw r 0, vw_raw r 1], angularVels := fun r ↦ vw_raw r 2
    lam := lam, lamBar := lamBar, betaPairs := betaPairs }

/-- Backward-stable SVD apply form of recovered fine pair strengths `betaPairs` in Section 4.4. -/
theorem mobPeanutPostprocess_betaPairs_eq_of_svd {P M Nc Mf Nf : ℕ}
    {rf : Type*} [Fintype rf] [DecidableEq rf] (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin P → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin P → EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ) (pairs : Finset (Fin P × Fin P))
    (Xf_pair : Fin P → Fin P →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin P → Fin P →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin P → Fin P →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (mu : Fin P → Fin M × Fin 2 → ℝ) (i k : Fin P)
    {U : Matrix ((Fin Mf × Fin 2) ⊕ (Fin Mf × Fin 2)) rf ℝ}
    {V : Matrix ((Fin Nf × Fin 2) ⊕ (Fin Nf × Fin 2)) rf ℝ} {σ : rf → ℝ}
    (hF : mobFMatrix μ (Xf_pair i k).1 (Xf_pair i k).2
        (Yf_pair i k).1 (c_pos i) (Yf_pair i k).2 (c_pos k) = U * Matrix.diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ q, 0 ≤ σ q) :
    let out := mobPeanutPostprocess μ X Y c_pos tol_c tol_f pairs Xf_pair Yf_pair A_pair mu
    out.betaPairs i k =
      -((V * Matrix.diagonal (fun q ↦ if 0 < σ q ∧ tol_f ≤ σ q then (σ q)⁻¹ else 0)) *ᵥ
        (Uᵀ *ᵥ (Matrix.fromBlocks 0 (mobQMatrix μ (Xf_pair i k).1 (Y k) (c_pos k))
          (mobQMatrix μ (Xf_pair i k).2 (Y i) (c_pos i)) 0 *ᵥ
            Sum.elim (out.lamBar i) (out.lamBar k)))) := by
  intro out
  have hblk : Matrix.fromBlocks 0 (mobQMatrix μ (Xf_pair i k).1 (Y k) (c_pos k))
      (mobQMatrix μ (Xf_pair i k).2 (Y i) (c_pos i)) 0 *ᵥ Sum.elim (out.lamBar i) (out.lamBar k) =
      Sum.elim (mobQMatrix μ (Xf_pair i k).1 (Y k) (c_pos k) *ᵥ out.lamBar k)
        (mobQMatrix μ (Xf_pair i k).2 (Y i) (c_pos i) *ᵥ out.lamBar i) := by
    rw [Matrix.fromBlocks_mulVec]; simp
  rw [hblk]; dsimp [out, mobPeanutPostprocess]
  rw [truncSvdPinv_mulVec_of_svd hF hU hV hσ tol_f]; conv_rhs => rw [← Matrix.mulVec_mulVec]

/-- **Exact isolated-pair Section 4.4 velocity recovery (`main.tex:2410`, `\eqref{rbm2}`).**
For `P = 2` and `pairs = {(0, 1)}`, `(out.velocities, out.angularVels)` recovered by
`mobPeanutPostprocess` equals `pairRigidBodyVelAnsatz` with `out.lamBar` and `out.betaPairs 0 1`. -/
theorem mobPeanutPostprocess_fin_two_velocities_eq {M Nc Mf Nf : ℕ} (μ : ℝ)
    (X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin 2 → Fin Nc → EuclideanSpace ℝ (Fin 2))
    (c_pos : Fin 2 → EuclideanSpace ℝ (Fin 2)) (tol_c tol_f : ℝ)
    (Xf_pair : Fin 2 → Fin 2 →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin 2 → Fin 2 →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin 2 → Fin 2 →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (mu : Fin 2 → Fin M × Fin 2 → ℝ) :
    let out := mobPeanutPostprocess μ X Y c_pos tol_c tol_f {(0, 1)} Xf_pair Yf_pair A_pair mu
    let vw := pairRigidBodyVelAnsatz (Y 0) (c_pos 0) (Y 1) (c_pos 1)
      (Yf_pair 0 1).1 (Yf_pair 0 1).2 (out.lamBar 0) (out.lamBar 1) (out.betaPairs 0 1) 0
    out.velocities 0 = WithLp.toLp 2 ![vw (Sum.inl 0), vw (Sum.inl 1)] ∧
      out.angularVels 0 = vw (Sum.inl 2) ∧
      out.velocities 1 = WithLp.toLp 2 ![vw (Sum.inr 0), vw (Sum.inr 1)] ∧
      out.angularVels 1 = vw (Sum.inr 2) := by
  intro out vw
  have htwo := mobTwoBodyVelocity_eq_add_mobEvwMatrix μ (Xf_pair 0 1).1 (Xf_pair 0 1).2
    (Yf_pair 0 1).1 (c_pos 0) (Yf_pair 0 1).2 (c_pos 1) (Y 0) (Y 1) tol_f
    (out.lamBar 0) (out.lamBar 1)
  have h0_eq := congrArg (· ∘ Sum.inl) htwo; have h1_eq := congrArg (· ∘ Sum.inr) htwo
  rw [Matrix.fromBlocks_mulVec] at h0_eq h1_eq
  simp only [Matrix.zero_mulVec, add_zero, zero_add] at h0_eq h1_eq
  let vw_raw : Fin 2 → Fin 3 → ℝ := fun r ↦
    -((rigidBodyMatrix (Y r) (c_pos r))ᵀ *ᵥ out.lamBar r) +
      ∑ c ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)),
        let evw := mobEvwMatrix μ (Xf_pair c.1 c.2).1 (Xf_pair c.1 c.2).2
          (Yf_pair c.1 c.2).1 (c_pos c.1) (Yf_pair c.1 c.2).2 (c_pos c.2)
          (Y c.1) (Y c.2) tol_f *ᵥ Sum.elim (out.lamBar c.1) (out.lamBar c.2)
        ((if r = c.1 then evw ∘ Sum.inl else 0) + (if r = c.2 then evw ∘ Sum.inr else 0))
  have hraw0 : vw_raw 0 = vw ∘ Sum.inl := by
    ext j; simpa [vw_raw, vw, out, mobPeanutPostprocess] using congrFun h0_eq j
  have hraw1 : vw_raw 1 = vw ∘ Sum.inr := by
    ext j; simpa [vw_raw, vw, out, mobPeanutPostprocess] using congrFun h1_eq j
  refine ⟨?_, ?_, ?_, ?_⟩
  · change WithLp.toLp 2 ![vw_raw 0 0, vw_raw 0 1] = _; rw [hraw0]; rfl
  · change vw_raw 0 2 = _; rw [hraw0]; rfl
  · change WithLp.toLp 2 ![vw_raw 1 0, vw_raw 1 1] = _; rw [hraw1]; rfl
  · change vw_raw 1 2 = _; rw [hraw1]; rfl

private lemma mobPeanut_node_noSlip_aux {M Nc Mf Nf : ℕ} (μ : ℝ)
    {X : Fin M → EuclideanSpace ℝ (Fin 2)} (hX : Function.Injective X)
    {Xf : Fin Mf → EuclideanSpace ℝ (Fin 2)} (emb : Fin M → Fin Mf) (hemb : ∀ m, X m = Xf (emb m))
    (Y : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Yf : Fin Nf → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (tol_c : ℝ) (mu : Fin M × Fin 2 → ℝ)
    (betaSide : Fin Nf × Fin 2 → ℝ)
    (u_other u_corr u_comp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (v_rb : EuclideanSpace ℝ (Fin 2)) (w_rb : ℝ) (vw_side : Fin 3 → ℝ)
    (hv : v_rb = WithLp.toLp 2 ![vw_side 0, vw_side 1]) (hw : w_rb = vw_side 2)
    (hvw : vw_side = -((rigidBodyMatrix Yf c)ᵀ *ᵥ betaSide) -
      ((rigidBodyMatrix Y c)ᵀ *ᵥ ((recompletedMfsMatrix μ X Y c).truncSvdPinv tol_c *ᵥ mu)))
    (hmu : ∀ m a, mu (m, a) + u_comp (X m) a = 0)
    (hpt : ∀ m a, u_corr (Xf (emb m)) a +
      (rigidBodyMatrix Xf c *ᵥ ((rigidBodyMatrix Yf c)ᵀ *ᵥ betaSide)) (emb m, a) =
      -(u_other (Xf (emb m)) a)) (m : Fin M) (a : Fin 2) :
    (mfsOneBodyMobOp μ X Y c tol_c mu (X m) a + u_other (X m) a + u_corr (X m) a) +
      u_comp (X m) a = rigidBodyBoundaryVel v_rb c w_rb (X m) a := by
  have hself := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a)
    (mfsOneBodyMobOp_apply_node μ hX Y c tol_c mu m)
  simp only [mfsMobRbmMat_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.neg_apply] at hself
  have hrbm := rigidBodyMatrix_mulVec X c (WithLp.toLp 2 ![vw_side 0, vw_side 1]) (vw_side 2) m a
  have hvec : ![(!₂[vw_side 0, vw_side 1] : EuclideanSpace ℝ (Fin 2)) 0,
      (!₂[vw_side 0, vw_side 1] : EuclideanSpace ℝ (Fin 2)) 1, vw_side 2] = vw_side := by
    ext j; fin_cases j <;> rfl
  rw [hvec] at hrbm
  rw [hv, hw, ← hrbm, hvw, Matrix.mulVec_sub, Matrix.mulVec_neg]
  have hptm := hpt m a
  rw [← hemb m, rigidBodyMatrix_mulVec_of_eq c emb hemb] at hptm
  have hmum := hmu m a
  simp only [Pi.sub_apply, Pi.neg_apply]; linarith

/-- **Exact two-body rigid-body no-slip boundary satisfaction for Section 4.4
(`main.tex:2408--2410`, `\eqref{rbm2}`, `\eqref{2body_re}`).** For an isolated pair `P = 2` with
`tol_f ≤ 0`, coarse nodes `X i` embedded in `(Xf_pair 0 1).i` avoiding opposite-body fine nodes,
exact fine-pair BVP solvability `hrangeF`, and solved density `mu = -u₀`, the uncompressed
two-body mobility flow matches `rigidBodyBoundaryVel` identically at every `X r m`. -/
theorem mobPeanutPostprocess_fin_two_noSlip_eq {M Nc Mf Nf : ℕ} (μ : ℝ)
    {X : Fin 2 → Fin M → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i : Fin 2, Function.Injective (X i))
    (Y : Fin 2 → Fin Nc → EuclideanSpace ℝ (Fin 2)) (c_pos : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (tol_c : ℝ) {tol_f : ℝ} (htol_f : tol_f ≤ 0)
    (Xf_pair : Fin 2 → Fin 2 →
      (Fin Mf → EuclideanSpace ℝ (Fin 2)) × (Fin Mf → EuclideanSpace ℝ (Fin 2)))
    (Yf_pair : Fin 2 → Fin 2 →
      (Fin Nf → EuclideanSpace ℝ (Fin 2)) × (Fin Nf → EuclideanSpace ℝ (Fin 2)))
    (A_pair : Fin 2 → Fin 2 →
      Matrix ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ((Fin Nc × Fin 2) ⊕ (Fin Nc × Fin 2)) ℝ)
    (h_emb₀ : ∃ emb₀ : Fin M → Fin Mf, ∀ m : Fin M, X 0 m = (Xf_pair 0 1).1 (emb₀ m))
    (h_emb₁ : ∃ emb₁ : Fin M → Fin Mf, ∀ m : Fin M, X 1 m = (Xf_pair 0 1).2 (emb₁ m))
    (h_disj₀ : ∀ m : Fin Mf, (Xf_pair 0 1).1 m ∉ Set.range (X 1))
    (h_disj₁ : ∀ m : Fin Mf, (Xf_pair 0 1).2 m ∉ Set.range (X 0)) (ft : Fin 2 → Fin 3 → ℝ)
    (hrangeF : ∃ beta₀, mobFMatrix μ (Xf_pair 0 1).1 (Xf_pair 0 1).2 (Yf_pair 0 1).1 (c_pos 0)
          (Yf_pair 0 1).2 (c_pos 1) *ᵥ beta₀ =
        pairMobFineRhs (mfsOneBodyMobOp μ (X 0) (Y 0) (c_pos 0) tol_c)
          (mfsOneBodyMobOp μ (X 1) (Y 1) (c_pos 1) tol_c) (Xf_pair 0 1).1 (Xf_pair 0 1).2
          (-sampleNodalVel (X 0) fun x ↦ ∑ i, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) x)
          (-sampleNodalVel (X 1) fun x ↦ ∑ i, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) x)) :
    let u₀ : Fin 2 → Fin M × Fin 2 → ℝ := fun r ↦
      sampleNodalVel (X r) (fun x ↦ ∑ i : Fin 2, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) x)
    let mu := fun r ↦ -u₀ r
    let out := mobPeanutPostprocess μ X Y c_pos tol_c tol_f {(0, 1)} Xf_pair Yf_pair A_pair mu
    let u_total : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      mfsOneBodyMobOp μ (X 0) (Y 0) (c_pos 0) tol_c (mu 0) x +
        mfsOneBodyMobOp μ (X 1) (Y 1) (c_pos 1) tol_c (mu 1) x +
        mfsPairCorrVel μ (Yf_pair 0 1).1 (c_pos 0) (Yf_pair 0 1).2 (c_pos 1)
          (out.betaPairs 0 1) x + ∑ i : Fin 2, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) x
    mobPeanutMatvec μ X Y c_pos tol_c {(0, 1)} A_pair mu = -u₀ ∧
      ∀ (r : Fin 2) (m : Fin M), u_total (X r m) =
        rigidBodyBoundaryVel (out.velocities r) (c_pos r) (out.angularVels r) (X r m) := by
  intro u₀ mu out u_total
  refine ⟨mobPeanutMatvec_fin_two_eq_id μ X Y c_pos tol_c A_pair mu, ?_⟩
  obtain ⟨emb₀, hemb₀⟩ := h_emb₀; obtain ⟨emb₁, hemb₁⟩ := h_emb₁; obtain ⟨beta₀, hbeta₀⟩ := hrangeF
  set Xf₁ := (Xf_pair 0 1).1; set Xf₂ := (Xf_pair 0 1).2
  set Yf₁ := (Yf_pair 0 1).1; set Yf₂ := (Yf_pair 0 1).2
  set Fm := mobFMatrix μ Xf₁ Xf₂ Yf₁ (c_pos 0) Yf₂ (c_pos 1)
  have hQ1 : mobQMatrix μ Xf₁ (Y 1) (c_pos 1) *ᵥ out.lamBar 1 =
      sampleNodalVel Xf₁ (mfsOneBodyMobOp μ (X 1) (Y 1) (c_pos 1) tol_c (mu 1)) := by
    have hH := mobHMatrix_mulVec μ h_disj₀ (Y 1) (c_pos 1) tol_c (mu 1)
    rwa [mobHMatrix_def, ← Matrix.mulVec_mulVec] at hH
  have hQ2 : mobQMatrix μ Xf₂ (Y 0) (c_pos 0) *ᵥ out.lamBar 0 =
      sampleNodalVel Xf₂ (mfsOneBodyMobOp μ (X 0) (Y 0) (c_pos 0) tol_c (mu 0)) := by
    have hH := mobHMatrix_mulVec μ h_disj₁ (Y 0) (c_pos 0) tol_c (mu 0)
    rwa [mobHMatrix_def, ← Matrix.mulVec_mulVec] at hH
  have hrhs_eq : Sum.elim (mobQMatrix μ Xf₁ (Y 1) (c_pos 1) *ᵥ out.lamBar 1)
      (mobQMatrix μ Xf₂ (Y 0) (c_pos 0) *ᵥ out.lamBar 0) = Fm *ᵥ (-beta₀) := by
    rw [Matrix.mulVec_neg, hbeta₀, hQ1, hQ2, pairMobFineRhs]; ext (q | q) <;> simp [mu, u₀]
  have hF_solve : Fm *ᵥ out.betaPairs 0 1 = pairMobFineRhs (mfsOneBodyMobOp μ (X 0) (Y 0)
        (c_pos 0) tol_c) (mfsOneBodyMobOp μ (X 1) (Y 1) (c_pos 1) tol_c) Xf₁ Xf₂ (mu 0) (mu 1) := by
    have hbeta : out.betaPairs 0 1 = -(Fm.truncSvdPinv tol_f *ᵥ Sum.elim (mobQMatrix μ Xf₁ (Y 1)
        (c_pos 1) *ᵥ out.lamBar 1) (mobQMatrix μ Xf₂ (Y 0) (c_pos 0) *ᵥ out.lamBar 0)) := rfl
    rw [hbeta, Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol_f, hrhs_eq, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, ← Matrix.mulVec_neg,
      neg_neg, hbeta₀]
  have hvel := mobPeanutPostprocess_fin_two_velocities_eq μ X Y c_pos tol_c tol_f Xf_pair Yf_pair
    A_pair mu
  dsimp only at hvel
  set vw := pairRigidBodyVelAnsatz (Y 0) (c_pos 0) (Y 1) (c_pos 1) Yf₁ Yf₂
    (out.lamBar 0) (out.lamBar 1) (out.betaPairs 0 1) 0
  have hpair_eq := mobFMatrix_mulVec μ Xf₁ Xf₂ Yf₁ (c_pos 0) Yf₂ (c_pos 1) (out.betaPairs 0 1)
  rw [hF_solve, pairMobFineRhs] at hpair_eq
  intro r m; ext a
  have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  rcases hr with rfl | rfl
  · have hvw0 : vw ∘ Sum.inl =
        -((rigidBodyMatrix Yf₁ (c_pos 0))ᵀ *ᵥ (out.betaPairs 0 1 ∘ Sum.inl)) -
          ((rigidBodyMatrix (Y 0) (c_pos 0))ᵀ *ᵥ
            ((recompletedMfsMatrix μ (X 0) (Y 0) (c_pos 0)).truncSvdPinv tol_c *ᵥ mu 0)) := by
      ext j; simp only [vw, pairRigidBodyVelAnsatz, Function.comp_apply, Pi.sub_apply, Pi.neg_apply,
        add_zero, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_inl]; rfl
    exact mobPeanut_node_noSlip_aux μ (hX 0) emb₀ hemb₀ (Y 0) Yf₁ (c_pos 0) tol_c (mu 0)
      (out.betaPairs 0 1 ∘ Sum.inl) (mfsOneBodyMobOp μ (X 1) (Y 1) (c_pos 1) tol_c (mu 1))
      (mfsPairCorrVel μ Yf₁ (c_pos 0) Yf₂ (c_pos 1) (out.betaPairs 0 1))
      (fun x ↦ ∑ i : Fin 2, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) x)
      (out.velocities 0) (out.angularVels 0) (vw ∘ Sum.inl) hvel.1 hvel.2.1 hvw0
      (fun m' a' ↦ by simp [mu, u₀]) (fun m' a' ↦ by
        simpa [Sum.elim_inl, ← Matrix.mulVec_mulVec] using
          (congrFun hpair_eq (Sum.inl (emb₀ m', a'))).symm) m a
  · have hvw1 : vw ∘ Sum.inr =
        -((rigidBodyMatrix Yf₂ (c_pos 1))ᵀ *ᵥ (out.betaPairs 0 1 ∘ Sum.inr)) -
          ((rigidBodyMatrix (Y 1) (c_pos 1))ᵀ *ᵥ
            ((recompletedMfsMatrix μ (X 1) (Y 1) (c_pos 1)).truncSvdPinv tol_c *ᵥ mu 1)) := by
      ext j; simp only [vw, pairRigidBodyVelAnsatz, Function.comp_apply, Pi.sub_apply, Pi.neg_apply,
        add_zero, zero_add, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Sum.elim_inr]; rfl
    have hcomm : u_total (X 1 m) a =
        (mfsOneBodyMobOp μ (X 1) (Y 1) (c_pos 1) tol_c (mu 1) (X 1 m) a +
          mfsOneBodyMobOp μ (X 0) (Y 0) (c_pos 0) tol_c (mu 0) (X 1 m) a +
          mfsPairCorrVel μ Yf₁ (c_pos 0) Yf₂ (c_pos 1) (out.betaPairs 0 1) (X 1 m) a) +
        (∑ i : Fin 2, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) (X 1 m)) a := by
      simp only [u_total, PiLp.add_apply]; ring
    rw [hcomm]
    exact mobPeanut_node_noSlip_aux μ (hX 1) emb₁ hemb₁ (Y 1) Yf₂ (c_pos 1) tol_c (mu 1)
      (out.betaPairs 0 1 ∘ Sum.inr) (mfsOneBodyMobOp μ (X 0) (Y 0) (c_pos 0) tol_c (mu 0))
      (mfsPairCorrVel μ Yf₁ (c_pos 0) Yf₂ (c_pos 1) (out.betaPairs 0 1))
      (fun x ↦ ∑ i : Fin 2, mfsMobCompletionFlow μ (Y i) (c_pos i) (ft i) x)
      (out.velocities 1) (out.angularVels 1) (vw ∘ Sum.inr) hvel.2.2.1 hvel.2.2.2 hvw1
      (fun m' a' ↦ by simp [mu, u₀]) (fun m' a' ↦ by
        simpa [Sum.elim_inr, ← Matrix.mulVec_mulVec] using
          (congrFun hpair_eq (Sum.inr (emb₁ m', a'))).symm) m a

end MobilityPeanut

end Papers.arxiv_2606_11273

end
