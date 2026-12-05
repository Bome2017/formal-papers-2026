module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26613.FixedSector
public import Papers.arxiv_2610_26613.FourSectorStudyDet

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Sector Equivariant Coordinates, Block Form, Determinant, and Positivity

This module formalizes Subsection 4.3 (`subsec:four-block`) on the $W_{\mathbf{4}}$ sector:

1. **Equivariant coordinates $\Psi_\gamma$ and $\mathcal{J}$ (`eq:four-sector-coordinates`)**:
   basis-independent tensors $\Psi_\gamma(\hat{\xi}) = \tfrac{1}{2} \sum_{i=0}^{3} \hat{\rho}_i
   \otimes \iota^{-1}((\overline{\hat{\rho}_i}\gamma)\hat{\xi})$, isometric $K$-equivariant
   isomorphism $\mathcal{J} : \hat{B}^7 \simeq_{\mathbb{R}} W_{\mathbf{4}}$, and quaternionic row
   coordinates linked to the temporary coordinates by the unitary matrix
   $\mathcal{T} = \mathrm{diag}(T, z I_3)$.
2. **Block form (`prop:four-block-form`)**: right row-action commutant
   $\mathrm{End}_K(W_{\mathbf{4}}) \cong M_7(\mathbb{H})$, matrix representation of
   $R_u, R_v, R_v R_u$ as $\mathbf{i} I_7, \mathbf{j} I_7, \mathbf{k} I_7$ and of
   $h|_{W_{\mathbf{4}}}$ as $M_h$, representation of $P_{\mathbf{a}}|_{W_{\mathbf{4}}}$ as
   $M_h - \hat{q}(\mathbf{a}) I_7$, and $D_{\mathbf{4}}(\mathbf{a}) =
   \mathrm{Sdet}(M_h - \hat{q}(\mathbf{a}) I_7)^2$.
3. **Determinant factorization and strict positivity (`thm:four-block-determinant`,
   `thm:four-block-positivity`)**: $p_{\mathbf{4}}(\mathbf{a}) =
   N(\mathbf{a})\,Q_{12}(a_0, x(\mathbf{a}), y(\mathbf{a}))$, exact polynomial link to
   `p4MvPoly_eq_N_mul_Q12` and `natDegree_Q12PolyInT`, strict positivity
   $D_{\mathbf{4}}(\mathbf{a}) > 0$, and invertibility of $P_{\mathbf{a}}|_{W_{\mathbf{4}}}$
   whenever $a_3 \ne 0$.

All theorems in this module are proved under standard Lean axioms.

## Source correspondence

* `sections/04-determinant-and-locus.tex` (`arXiv:2610.26613v1`,
  Subsection 4.3 `subsec:four-block`):
  - `eq:four-sector-coordinates`: `fourSectorTBlock`, `fourSectorT`, `psiFourSector`,
    `psiFourSector_eq_sum_orthonormalBasis`, `psiFourSector_eq_sum_orthogonal`, `fourSectorCoordJ`,
    `fourSectorCoordJ_g2Act`, `fourSectorQuatCoord`, `fourSectorQuatEquiv`.
  - `prop:four-block-form`: `commutant_sectorW4_fourSectorQuatEquiv_iff`,
    `fourSectorQuatEquiv_comp_of_rep`, `octRightMul_u_fourSectorQuatEquiv`,
    `octRightMul_v_fourSectorQuatEquiv`, `octRightMul_v_comp_u_fourSectorQuatEquiv`,
    `structureOp_fourSectorQuatEquiv`, `pencilW4_fourSectorQuatEquiv`,
    `detW4_eq_sq_studyDet_MhPencil`.
  - `thm:four-block-determinant`: `p4Val`, `detW4_eq_sq_p4Val`, `p4Val_eq_invN_mul_Q12`,
    `detW4_eq_sq_invN_mul_Q12`, `eval_p4MvPoly_eq_p4Val`.
  - `thm:four-block-positivity`: `p4Val_pos`, `detW4_pos`, `isUnit_pencilW4`,
    `ker_pencilW4_eq_bot`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion TensorProduct
open DivisionOctonionReal
open TauCeti
open TauCeti.DivisionOctonionReal hiding stabPair mem_stabPair_iff

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Unitary change-of-coordinates matrix $\mathcal{T} = \mathrm{diag}(T, z I_3)$ -/

section UnitaryChange

private lemma inner_qBasis_four (i j : Fin 4) :
    ⟪qBasis i, qBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qBasis_def, qi_def, qj_def, qk_def]

private lemma qBasis_succ_eq_qImagBasis (j : Fin 3) : qBasis j.succ = qImagBasis j := by
  fin_cases j <;> simp [qBasis_def, qImagBasis_def]

private lemma star_smul_q (c : ℝ) (q : ℍ[ℝ]) : star (c • q) = c • star q := by
  ext <;> simp

private lemma qBasis_unitary_mul (c : Fin 4) :
    qBasis c * star (qBasis c) = 1 ∧ star (qBasis c) * qBasis c = 1 := by
  fin_cases c <;> exact ⟨by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def],
    by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]⟩

private lemma reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℍ[ℝ]) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, ← e.sum_comp]
  simp [Matrix.reindex_apply, Matrix.mul_apply]

/-- The $4 \times 4$ unitary block $T_{ik} = \tfrac{1}{2} \overline{\hat{\rho}_k} \hat{\rho}_i$. -/
noncomputable def fourSectorTBlock : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of fun i k ↦ (1 / 2 : ℝ) • (star (qBasis k) * qBasis i)

/-- Defining formula for `fourSectorTBlock`. -/
theorem fourSectorTBlock_def :
    fourSectorTBlock = Matrix.of fun i k ↦ (1 / 2 : ℝ) • (star (qBasis k) * qBasis i) := (rfl)

/-- Entrywise evaluation of `fourSectorTBlock`. -/
@[simp, grind =] theorem fourSectorTBlock_apply (i k : Fin 4) :
    fourSectorTBlock i k = (1 / 2 : ℝ) • (star (qBasis k) * qBasis i) := (rfl)

private lemma sum_star_qBasis_mul_pair (a b : Fin 4) :
    ((1 / 2 : ℝ) * (1 / 2 : ℝ)) •
      ∑ i : Fin 4, (star (qBasis i) * qBasis a) * (star (qBasis b) * qBasis i) =
      if a = b then (1 : ℍ[ℝ]) else 0 := by
  have hrew (i : Fin 4) : (star (qBasis i) * qBasis a) * (star (qBasis b) * qBasis i) =
      star (qBasis i) * (qBasis a * star (qBasis b)) * qBasis i := by simp only [mul_assoc]
  simp_rw [hrew, sum_star_qBasis_mul_mul]
  have hre : (qBasis a * star (qBasis b)).re = if a = b then 1 else 0 := by
    simpa [Quaternion.inner_def] using inner_qBasis_four a b
  rw [hre]; split_ifs
  · ext <;> simp; norm_num
  · ext <;> simp

/-- Left unitarity $T^* T = I_4$ of `fourSectorTBlock`. -/
theorem fourSectorTBlock_conjTranspose_mul_self : fourSectorTBlockᴴ * fourSectorTBlock = 1 := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourSectorTBlock_apply, star_smul_q,
    star_mul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.smul_sum,
    Matrix.one_apply]
  exact sum_star_qBasis_mul_pair a b

/-- Right unitarity $T T^* = I_4$ of `fourSectorTBlock`. -/
theorem fourSectorTBlock_mul_conjTranspose : fourSectorTBlock * fourSectorTBlockᴴ = 1 := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourSectorTBlock_apply, star_smul_q,
    star_mul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.smul_sum,
    Matrix.one_apply]
  exact sum_star_qBasis_mul_pair a b

/-- The $7 \times 7$ unitary change-of-coordinates matrix
$\mathcal{T} = \mathrm{diag}(T, \mathbf{k} I_3)$. -/
noncomputable def fourSectorT : Matrix (Fin 7) (Fin 7) ℍ[ℝ] :=
  Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
    (Matrix.fromBlocks fourSectorTBlock 0 0 (Matrix.diagonal (fun _ ↦ qk)))

/-- Defining formula for `fourSectorT`. -/
theorem fourSectorT_def :
    fourSectorT =
      Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
        (Matrix.fromBlocks fourSectorTBlock 0 0 (Matrix.diagonal (fun _ ↦ qk))) := (rfl)

private lemma diag_qk_conjTranspose :
    (Matrix.diagonal (fun _ : Fin 3 ↦ qk))ᴴ = Matrix.diagonal (fun _ : Fin 3 ↦ star qk) := by
  refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma star_qk_mul_qk : star qk * qk = 1 := by ext <;> simp [qk_def]
private lemma qk_mul_star_qk : qk * star qk = 1 := by ext <;> simp [qk_def]

private lemma reindex_one_eq {m n : Type*} [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Left unitarity $\mathcal{T}^* \mathcal{T} = I_7$ of `fourSectorT`. -/
theorem fourSectorT_conjTranspose_mul_self : fourSectorTᴴ * fourSectorT = 1 := by
  simp only [fourSectorT_def, Matrix.conjTranspose_reindex, reindex_mul_eq,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fourSectorTBlock_conjTranspose_mul_self,
    diag_qk_conjTranspose, Matrix.diagonal_mul_diagonal, star_qk_mul_qk, Matrix.diagonal_one,
    Matrix.fromBlocks_one, reindex_one_eq]

/-- Right unitarity $\mathcal{T} \mathcal{T}^* = I_7$ of `fourSectorT`. -/
theorem fourSectorT_mul_conjTranspose : fourSectorT * fourSectorTᴴ = 1 := by
  simp only [fourSectorT_def, Matrix.conjTranspose_reindex, reindex_mul_eq,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fourSectorTBlock_mul_conjTranspose,
    diag_qk_conjTranspose, Matrix.diagonal_mul_diagonal, qk_mul_star_qk, Matrix.diagonal_one,
    Matrix.fromBlocks_one, reindex_one_eq]

private lemma re_finset_sum_q {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_inner_quatRowRightMul_of_unitary {U : Matrix (Fin 7) (Fin 7) ℍ[ℝ]}
    (hU : U * Uᴴ = 1) (s t : Fin 7 → ℍ[ℝ]) :
    ∑ b : Fin 7, ⟪Matrix.quatRowRightMulLinearMap U s b,
        Matrix.quatRowRightMulLinearMap U t b⟫_ℝ = ∑ a : Fin 7, ⟪s a, t a⟫_ℝ := by
  have hre (x y : ℍ[ℝ]) : ⟪x, y⟫_ℝ = (x * star y).re := Quaternion.inner_def x y
  simp_rw [hre, Matrix.quatRowRightMulLinearMap_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum, ← re_finset_sum_q]
  congr 1
  calc ∑ b : Fin 7, ∑ a : Fin 7, ∑ c : Fin 7, s a * U a b * (star (U c b) * star (t c))
      = ∑ a : Fin 7, ∑ c : Fin 7, s a * ((∑ b : Fin 7, U a b * star (U c b)) * star (t c)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ a : Fin 7, s a * star (t a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hent (c : Fin 7) :
              ∑ b : Fin 7, U a b * star (U c b) = if a = c then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
              congr_fun₂ hU a c
          simp only [hent, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]

end UnitaryChange

/-! ### Basis-independent tensors $\Psi_\gamma$ and equivariant coordinates $\mathcal{J}$ -/

section EquivariantCoordinates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private noncomputable def qOrthonormalBasis : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
  qRealBasis.toOrthonormalBasis <| orthonormal_iff_ite.mpr fun i j ↦ by
    rw [qRealBasis_apply, qRealBasis_apply, inner_qBasis_four]

private lemma sum_bilin_quat {κ κ' E : Type*} [Fintype κ] [Fintype κ'] [AddCommGroup E]
    [Module ℝ E] (e : OrthonormalBasis κ ℝ ℍ[ℝ]) (f : OrthonormalBasis κ' ℝ ℍ[ℝ])
    (Φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] E) :
    ∑ i : κ, Φ (e i) (e i) = ∑ k : κ', Φ (f k) (f k) := by
  classical
  have hexp (i : κ) : Φ (e i) (e i) =
      ∑ k : κ', ∑ l : κ', (⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
    conv_lhs => rw [← f.sum_repr' (e i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, real_inner_comm (e i)]
    rw [Finset.sum_comm]; simp only [mul_comm]
  calc ∑ i : κ, Φ (e i) (e i)
    _ = ∑ k, ∑ l, (∑ i, ⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
      simp_rw [hexp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    _ = ∑ k, Φ (f k) (f k) := by
      simp_rw [e.sum_inner_mul_inner, orthonormal_iff_ite.mp f.orthonormal]; simp

/-- Equivariant coordinate tensor
$\Psi_\gamma(\hat{\xi}) = \tfrac{1}{2} \sum_{i=0}^{3} \hat{\rho}_i \otimes
\iota^{-1}((\overline{\hat{\rho}_i}\gamma)\hat{\xi})$ (`eq:four-sector-coordinates`). -/
noncomputable def psiFourSector (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) (ξ : hatB u v) : W :=
  (1 / 2 : ℝ) • ∑ i : Fin 4,
    quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
      ι.symm ⟨quatEmbed huv (star (qBasis i) * γ) * ξ.1,
        hatB_le_imaginary u v (quatEmbed_mul_mem_hatB huv ξ.2 _)⟩

/-- Defining formula for `psiFourSector`. -/
theorem psiFourSector_def (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) (ξ : hatB u v) :
    psiFourSector ι huv γ ξ =
      (1 / 2 : ℝ) • ∑ i : Fin 4,
        quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
          ι.symm ⟨quatEmbed huv (star (qBasis i) * γ) * ξ.1,
            hatB_le_imaginary u v (quatEmbed_mul_mem_hatB huv ξ.2 _)⟩ := (rfl)

/-- Every $\Psi_\gamma(\hat{\xi})$ lies in $\mathbb{H} \otimes B$. -/
theorem psiFourSector_mem_subHB (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) (ξ : hatB u v) : psiFourSector ι huv γ ξ ∈ subHB ι u v := by
  rw [psiFourSector_def]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ ↦
    tmul_mem_subHB ι (quatEmbed_mem_quatH huv _) (by
      rw [mem_subB_iff, LinearIsometryEquiv.apply_symm_apply]
      exact quatEmbed_mul_mem_hatB huv ξ.2 _)

/-- Every $\Psi_\gamma(\hat{\xi})$ lies in $W_{\mathbf{4}}$. -/
theorem psiFourSector_mem_sectorW4 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) (ξ : hatB u v) : psiFourSector ι huv γ ξ ∈ sectorW4 ι u v :=
  (sectorW4_def ι u v).symm ▸ Submodule.mem_sup_left (psiFourSector_mem_subHB ι huv γ ξ)

/-- Additivity of `psiFourSector` in $\hat{\xi}$. -/
theorem psiFourSector_add (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) (ξ η : hatB u v) :
    psiFourSector ι huv γ (ξ + η) = psiFourSector ι huv γ ξ + psiFourSector ι huv γ η := by
  simp only [psiFourSector_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.tmul_add, ← map_add]; congr 2; exact Subtype.ext (by simp [mul_add])

/-- Scalar homogeneity of `psiFourSector` in $\hat{\xi}$. -/
theorem psiFourSector_smul (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) (c : ℝ) (ξ : hatB u v) :
    psiFourSector ι huv γ (c • ξ) = c • psiFourSector ι huv γ ξ := by
  rw [psiFourSector_def, psiFourSector_def, smul_comm c (1 / 2 : ℝ)]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.tmul_smul, ← map_smul]; congr 2
  exact Subtype.ext (by simp [mul_smul_comm])

/-- $K$-equivariance of $\Psi_\gamma$: $k \cdot \Psi_\gamma(\hat{\xi}) =
\Psi_\gamma(k \hat{\xi})$ for $k \in \mathrm{Stab}_{G_2}(u, v)$. -/
theorem g2Act_psiFourSector (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (k : stabPair u v) (γ : ℍ[ℝ]) (ξ : hatB u v) :
    g2Act ι k.1 (psiFourSector ι huv γ ξ) = psiFourSector ι huv γ (hatBAct k ξ) := by
  simp only [psiFourSector_def, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [g2Act_tmul, stabPair_fix_quatH k.2 (quatEmbed_mem_quatH huv _)]
  congr 1; apply ι.injective; apply Subtype.ext
  rw [coe_apply_g2ActV, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  dsimp only
  rw [map_mul, stabPair_fix_quatH k.2 (quatEmbed_mem_quatH huv _), hatBAct_apply_coe]

/-- Basis independence of $\Psi_\gamma$: for any orthonormal basis $r$ of $\mathbb{H}$,
$\Psi_\gamma(\hat{\xi}) = \tfrac{1}{2} \sum_i \hat{r}_i \otimes
\iota^{-1}((\overline{\hat{r}_i}\gamma)\hat{\xi})$. -/
theorem psiFourSector_eq_sum_orthonormalBasis (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) {κ : Type*} [Fintype κ]
    (r : OrthonormalBasis κ ℝ ℍ[ℝ]) (γ : ℍ[ℝ]) (ξ : hatB u v) :
    psiFourSector ι huv γ ξ =
      (1 / 2 : ℝ) • ∑ i : κ,
        quatEmbed huv (r i) ⊗ₜ[ℝ]
          ι.symm ⟨quatEmbed huv (star (r i) * γ) * ξ.1,
            hatB_le_imaginary u v (quatEmbed_mul_mem_hatB huv ξ.2 _)⟩ := by
  rw [psiFourSector_def]; congr 1
  let Φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] W :=
    LinearMap.mk₂ ℝ
      (fun p q ↦ quatEmbed huv p ⊗ₜ[ℝ]
        ι.symm ⟨quatEmbed huv (star q * γ) * ξ.1,
          hatB_le_imaginary u v (quatEmbed_mul_mem_hatB huv ξ.2 _)⟩)
      (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by rw [quatEmbed_map_smul, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by
        rw [← TensorProduct.tmul_add, ← map_add]
        congr 2; exact Subtype.ext (by simp [star_add, add_mul, map_add]))
      (fun _ _ _ ↦ by
        rw [← TensorProduct.tmul_smul, ← map_smul]
        congr 2; exact Subtype.ext (by simp [smul_mul_assoc, quatEmbed_map_smul]))
  simpa [Φ, qOrthonormalBasis] using sum_bilin_quat qOrthonormalBasis r Φ

/-- Orthogonal-change basis independence of $\Psi_\gamma$: for any $O \in O(4)$ with
$r'_i = \sum_j O_{ij} \hat{\rho}_j$, the defining sum of $\Psi_\gamma$ is unchanged. -/
theorem psiFourSector_eq_sum_orthogonal (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (O : Matrix.orthogonalGroup (Fin 4) ℝ)
    (γ : ℍ[ℝ]) (ξ : hatB u v) :
    let r' : Fin 4 → ℍ[ℝ] := fun i ↦ ∑ j : Fin 4, O.1 i j • qBasis j
    psiFourSector ι huv γ ξ =
      (1 / 2 : ℝ) • ∑ i : Fin 4,
        quatEmbed huv (r' i) ⊗ₜ[ℝ]
          ι.symm ⟨quatEmbed huv (star (r' i) * γ) * ξ.1,
            hatB_le_imaginary u v (quatEmbed_mul_mem_hatB huv ξ.2 _)⟩ := by
  intro r'
  have horth : Orthonormal ℝ r' := orthonormal_iff_ite.mpr fun i j ↦ by
    simp only [r', sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_qBasis_four, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have hO := congr_fun₂ ((Matrix.mem_orthogonalGroup_iff (A := O.1)).mp O.2) i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hO
    simpa only [mul_comm] using hO
  let b : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
    (basisOfOrthonormalOfCardEqFinrank horth (by rw [Module.finrank_eq_card_basis qRealBasis]))
      |>.toOrthonormalBasis (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)
  have hb (i : Fin 4) : b i = r' i := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  simpa [hb] using psiFourSector_eq_sum_orthonormalBasis ι huv b γ ξ

/-- Right multiplication on $\Psi_\gamma$: for every $p, \gamma \in \mathbb{H}$ and
$\hat{\xi} \in \hat{B}$, $R_p \Psi_\gamma(\hat{\xi}) = \Psi_\gamma(p \hat{\xi})$. -/
theorem octRightMul_psiFourSector (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (p γ : ℍ[ℝ]) (ξ : hatB u v) :
    octRightMul V (quatEmbed huv p) (psiFourSector ι huv γ ξ) =
      psiFourSector ι huv γ ⟨quatEmbed huv p * ξ.1, quatEmbed_mul_mem_hatB huv ξ.2 p⟩ := by
  have hunit (q : ℍ[ℝ]) (hq : q * star q = 1) :
      octRightMul V (quatEmbed huv q) (psiFourSector ι huv γ ξ) =
        psiFourSector ι huv γ ⟨quatEmbed huv q * ξ.1, quatEmbed_mul_mem_hatB huv ξ.2 q⟩ := by
    let r : Fin 4 → ℍ[ℝ] := fun i ↦ qBasis i * q
    have horth : Orthonormal ℝ r := orthonormal_iff_ite.mpr fun i j ↦ by
      simp only [r, Quaternion.inner_def, star_mul]
      rw [show qBasis i * q * (star q * star (qBasis j)) =
          qBasis i * (q * star q) * star (qBasis j) by simp only [mul_assoc], hq, mul_one]
      simpa [Quaternion.inner_def] using inner_qBasis_four i j
    let b : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
      (basisOfOrthonormalOfCardEqFinrank horth (by rw [Module.finrank_eq_card_basis qRealBasis]))
        |>.toOrthonormalBasis (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)
    have hb (i : Fin 4) : b i = qBasis i * q := by
      simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank, r]
    rw [psiFourSector_def, map_smul, map_sum,
      psiFourSector_eq_sum_orthonormalBasis ι huv b γ
        ⟨quatEmbed huv q * ξ.1, quatEmbed_mul_mem_hatB huv ξ.2 q⟩]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [octRightMul_tmul, ← map_mul, hb i]
    congr 2; apply Subtype.ext; dsimp only
    have hξ : ξ.1 ∈ (quatSubspace u v)ᗮ := by rw [← quatH_def, ← hatB_def]; exact ξ.2
    rw [quatEmbed_mul_quatEmbed_mul_perp huv hξ, star_mul, ← mul_assoc, ← mul_assoc, hq, one_mul]
  have hp : p = p.re • qBasis 0 + p.imI • qBasis 1 + p.imJ • qBasis 2 + p.imK • qBasis 3 := by
    ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]
  conv_lhs => rw [hp]
  conv_rhs => rw [hp]
  simp only [map_add, quatEmbed_map_smul, octRightMul_add, octRightMul_smul, LinearMap.add_apply,
    LinearMap.smul_apply, add_mul, smul_mul_assoc]
  rw [hunit (qBasis 0) (qBasis_unitary_mul 0).1, hunit (qBasis 1) (qBasis_unitary_mul 1).1,
    hunit (qBasis 2) (qBasis_unitary_mul 2).1, hunit (qBasis 3) (qBasis_unitary_mul 3).1,
    ← psiFourSector_smul, ← psiFourSector_smul, ← psiFourSector_smul, ← psiFourSector_smul,
    ← psiFourSector_add, ← psiFourSector_add, ← psiFourSector_add]
  congr 1

private noncomputable def tempW4QuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) : sectorW4 ι u v ≃ₗ[ℝ] (Fin 7 → ℍ[ℝ]) :=
  (sectorW4Equiv ι ht.isOrthonormalImagPair).trans
    (LinearEquiv.piCongrRight fun _ ↦ hatBEquivQuat ht)

private lemma tempW4QuatEquiv_symm_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (s : Fin 7 → ℍ[ℝ]) :
    ((tempW4QuatEquiv ι ht).symm s : W) =
      ((sectorW4Equiv ι ht.isOrthonormalImagPair).symm
        (fun a ↦ (hatBEquivQuat ht).symm (s a)) : W) := (rfl)

private noncomputable def fourSectorCoordJMap (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) : (Fin 7 → hatB u v) →ₗ[ℝ] sectorW4 ι u v where
  toFun f :=
    ⟨(∑ k : Fin 4, psiFourSector ι huv (qBasis k) (f (Fin.castAdd 3 k))) +
      (∑ j : Fin 3, ((f (Fin.natAdd 4 j)).1 * (u * v)) ⊗ₜ[ℝ] rhoVec ι huv j),
      (sectorW4_def ι u v).symm ▸ Submodule.add_mem_sup
        (Submodule.sum_mem _ fun k _ ↦ psiFourSector_mem_subHB ι huv (qBasis k) _)
        (Submodule.sum_mem _ fun j _ ↦ tmul_mem_subBA ι
          (by
            have hqk : quatEmbed huv qk = u * v := by simp [quatEmbed_apply, qk_def]
            rw [← hqk]; exact mul_quatEmbed_mem_hatB huv (f (Fin.natAdd 4 j)).2 qk)
          (rhoVec_mem_subA ι huv j))⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Submodule.coe_add, Pi.add_apply, psiFourSector_add, add_mul, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
    abel
  map_smul' _ _ := Subtype.ext <| by
    simp only [Pi.smul_apply, psiFourSector_smul, SetLike.val_smul, smul_mul_assoc,
      TensorProduct.smul_tmul', RingHom.id_apply, smul_add, Finset.smul_sum]

private lemma fourSectorT_conjTranspose_mul_row (s : Fin 7 → ℍ[ℝ]) :
    (∀ i : Fin 4, Matrix.quatRowRightMulLinearMap fourSectorTᴴ s (Fin.castAdd 3 i) =
      ∑ k : Fin 4, s (Fin.castAdd 3 k) * ((1 / 2 : ℝ) • (star (qBasis i) * qBasis k))) ∧
    (∀ j : Fin 3, Matrix.quatRowRightMulLinearMap fourSectorTᴴ s (Fin.natAdd 4 j) =
      s (Fin.natAdd 4 j) * star qk) := by
  let e := finSumFinEquiv (m := 4) (n := 3)
  have he1 (i : Fin 4) : e.symm (Fin.castAdd 3 i) = Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
  have he2 (j : Fin 3) : e.symm (Fin.natAdd 4 j) = Sum.inr j := finSumFinEquiv_symm_apply_natAdd j
  constructor
  · intro i
    rw [Matrix.quatRowRightMulLinearMap_apply, ← e.sum_comp, Fintype.sum_sum_type]
    have h0 : ∑ j : Fin 3, s (e (Sum.inr j)) * fourSectorTᴴ (e (Sum.inr j)) (Fin.castAdd 3 i) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [fourSectorT_def, Matrix.conjTranspose_apply, Matrix.reindex_apply, e, he1]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hent : fourSectorTᴴ (e (Sum.inl k)) (Fin.castAdd 3 i) =
        (1 / 2 : ℝ) • (star (qBasis i) * qBasis k) := by
      rw [Matrix.conjTranspose_apply, fourSectorT_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change star (Matrix.fromBlocks fourSectorTBlock 0 0 (Matrix.diagonal fun _ ↦ qk)
        (e.symm (Fin.castAdd 3 i)) (e.symm (e (Sum.inl k)))) = _
      rw [he1, Equiv.symm_apply_apply]
      simp [fourSectorTBlock_apply, star_mul]
    rw [hent]; rfl
  · intro j
    rw [Matrix.quatRowRightMulLinearMap_apply, ← e.sum_comp, Fintype.sum_sum_type]
    have h0 : ∑ k : Fin 4, s (e (Sum.inl k)) * fourSectorTᴴ (e (Sum.inl k)) (Fin.natAdd 4 j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [fourSectorT_def, Matrix.conjTranspose_apply, Matrix.reindex_apply, e, he2]
    rw [h0, zero_add]
    have hterm (m : Fin 3) :
        fourSectorTᴴ (e (Sum.inr m)) (Fin.natAdd 4 j) = if m = j then star qk else 0 := by
      rw [Matrix.conjTranspose_apply, fourSectorT_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change star (Matrix.fromBlocks fourSectorTBlock 0 0 (Matrix.diagonal fun _ ↦ qk)
        (e.symm (Fin.natAdd 4 j)) (e.symm (e (Sum.inr m)))) = _
      rw [he2, Equiv.symm_apply_apply]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm]
    simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private lemma fourSectorCoordJMap_eq_tempW4QuatEquiv_symm (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (s : Fin 7 → ℍ[ℝ]) :
    fourSectorCoordJMap ι ht.isOrthonormalImagPair (fun k ↦ (hatBEquivQuat ht).symm (s k)) =
      (tempW4QuatEquiv ι ht).symm (Matrix.quatRowRightMulLinearMap fourSectorTᴴ s) := by
  have huv := ht.isOrthonormalImagPair
  obtain ⟨hc1, hc2⟩ := fourSectorT_conjTranspose_mul_row s
  apply Subtype.ext
  rw [tempW4QuatEquiv_symm_apply, sectorW4Equiv_symm_apply]
  change (∑ k : Fin 4,
      psiFourSector ι huv (qBasis k) ((hatBEquivQuat ht).symm (s (Fin.castAdd 3 k)))) +
      (∑ j : Fin 3, (((hatBEquivQuat ht).symm (s (Fin.natAdd 4 j))).1 * (u * v)) ⊗ₜ[ℝ]
        rhoVec ι huv j) = _
  congr 1
  · simp_rw [psiFourSector_def, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
    congr 1; simp_rw [← map_smul]; rw [← map_sum]; apply congrArg ι.symm; apply Subtype.ext
    rw [Submodule.coe_sum, hc1 i, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := hatBEquivQuat_leftMul ht (star (qBasis i) * qBasis k)
      ((hatBEquivQuat ht).symm (s (Fin.castAdd 3 k)))
    rw [(hatBEquivQuat ht).apply_symm_apply] at h
    have h' := congrArg (fun x ↦ ((hatBEquivQuat ht).symm x : 𝕆)) h
    simp only [LinearEquiv.symm_apply_apply] at h'
    rw [mul_smul_comm, map_smul, SetLike.val_smul, SetLike.val_smul]
    exact congrArg ((1 / 2 : ℝ) • ·) h'
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc2 j, rhoVec_def]; congr 1
    have hqk : quatEmbed huv qk = u * v := by simp [quatEmbed_apply, qk_def]
    have h := hatBEquivQuat_rightMul ht qk ((hatBEquivQuat ht).symm (s (Fin.natAdd 4 j)))
    rw [(hatBEquivQuat ht).apply_symm_apply] at h
    have h' := congrArg (fun x ↦ ((hatBEquivQuat ht).symm x : 𝕆)) h
    simpa [hqk] using h'

private lemma inner_sum_qBasis_tmul {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (x y : Fin 4 → V) :
    ⟪∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ] x i,
      ∑ j : Fin 4, quatEmbed huv (qBasis j) ⊗ₜ[ℝ] y j⟫_ℝ = ∑ i : Fin 4, ⟪x i, y i⟫_ℝ := by
  simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, quatEmbed_inner, inner_qBasis_four,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma inner_sum_tmul_rhoVec (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (p q : Fin 3 → 𝕆) :
    ⟪∑ i : Fin 3, p i ⊗ₜ[ℝ] rhoVec ι huv i, ∑ j : Fin 3, q j ⊗ₜ[ℝ] rhoVec ι huv j⟫_ℝ =
      ∑ i : Fin 3, ⟪p i, q i⟫_ℝ := by
  simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, inner_rhoVec, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma inner_tempW4QuatEquiv_symm (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (s t : Fin 7 → ℍ[ℝ]) :
    ⟪((tempW4QuatEquiv ι ht).symm s : W), ((tempW4QuatEquiv ι ht).symm t : W)⟫_ℝ =
      ∑ a : Fin 7, ⟪s a, t a⟫_ℝ := by
  have huv := ht.isOrthonormalImagPair
  let fs : Fin 7 → hatB u v := fun a ↦ (hatBEquivQuat ht).symm (s a)
  let ft : Fin 7 → hatB u v := fun a ↦ (hatBEquivQuat ht).symm (t a)
  rw [tempW4QuatEquiv_symm_apply, tempW4QuatEquiv_symm_apply, sectorW4Equiv_symm_apply,
    sectorW4Equiv_symm_apply]
  have hrho (j : Fin 3) :
      ι.symm ⟨quatEmbed huv (qImagBasis j),
        (hatA_eq_quatH_inf_imaginary huv ▸ quatEmbed_qImagBasis_mem_hatA huv j).2⟩ =
      rhoVec ι huv j := (rhoVec_def ι huv j).symm
  simp_rw [hrho]
  set sHB : W := ∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
    ι.symm ⟨(fs (Fin.castAdd 3 i)).1, hatB_le_imaginary u v (fs _).2⟩
  set sBA : W := ∑ j : Fin 3, (fs (Fin.natAdd 4 j)).1 ⊗ₜ[ℝ] rhoVec ι huv j
  set tHB : W := ∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
    ι.symm ⟨(ft (Fin.castAdd 3 i)).1, hatB_le_imaginary u v (ft _).2⟩
  set tBA : W := ∑ j : Fin 3, (ft (Fin.natAdd 4 j)).1 ⊗ₜ[ℝ] rhoVec ι huv j
  have horth1 : ⟪sHB, tBA⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ sHB).mp (subHB_le_orthogonal_subBA ι u v <|
      Submodule.sum_mem _ fun i _ ↦
        tmul_mem_subHB ι (quatEmbed_mem_quatH huv _) (by simp [(fs _).2]))
      tBA (Submodule.sum_mem _ fun j _ ↦ tmul_mem_subBA ι (ft _).2 (rhoVec_mem_subA ι huv j))
  have horth2 : ⟪sBA, tHB⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ tHB).mp (subHB_le_orthogonal_subBA ι u v <|
      Submodule.sum_mem _ fun i _ ↦
        tmul_mem_subHB ι (quatEmbed_mem_quatH huv _) (by simp [(ft _).2]))
      sBA (Submodule.sum_mem _ fun j _ ↦ tmul_mem_subBA ι (fs _).2 (rhoVec_mem_subA ι huv j))
  change ⟪sHB + sBA, tHB + tBA⟫_ℝ = _
  rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, add_zero, zero_add,
    inner_sum_qBasis_tmul huv, inner_sum_tmul_rhoVec ι huv]
  have h1 : ∑ i : Fin 4,
      ⟪ι.symm ⟨(fs (Fin.castAdd 3 i)).1, hatB_le_imaginary u v (fs _).2⟩,
        ι.symm ⟨(ft (Fin.castAdd 3 i)).1, hatB_le_imaginary u v (ft _).2⟩⟫_ℝ =
      ∑ i : Fin 4, ⟪s (Fin.castAdd 3 i), t (Fin.castAdd 3 i)⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ι.symm.inner_map_map]
    change ⟪(fs (Fin.castAdd 3 i) : 𝕆), (ft (Fin.castAdd 3 i) : 𝕆)⟫_ℝ = _
    rw [hatBEquivQuat_inner ht]; simp [fs, ft]
  have h2 : ∑ j : Fin 3, ⟪(fs (Fin.natAdd 4 j) : 𝕆), (ft (Fin.natAdd 4 j) : 𝕆)⟫_ℝ =
      ∑ j : Fin 3, ⟪s (Fin.natAdd 4 j), t (Fin.natAdd 4 j)⟫_ℝ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hatBEquivQuat_inner ht]; simp [fs, ft]
  rw [h1, h2, ← (finSumFinEquiv (m := 4) (n := 3)).sum_comp, Fintype.sum_sum_type]; rfl

private lemma inner_fourSectorCoordJMap (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (f g : Fin 7 → hatB u v) :
    ⟪(fourSectorCoordJMap ι huv f : W), (fourSectorCoordJMap ι huv g : W)⟫_ℝ =
      ∑ k : Fin 7, ⟪(f k : 𝕆), (g k : 𝕆)⟫_ℝ := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  have hf : f = fun k ↦ (hatBEquivQuat ht).symm (hatBEquivQuat ht (f k)) :=
    funext fun k ↦ ((hatBEquivQuat ht).symm_apply_apply (f k)).symm
  have hg : g = fun k ↦ (hatBEquivQuat ht).symm (hatBEquivQuat ht (g k)) :=
    funext fun k ↦ ((hatBEquivQuat ht).symm_apply_apply (g k)).symm
  rw [hf, hg, fourSectorCoordJMap_eq_tempW4QuatEquiv_symm ι ht,
    fourSectorCoordJMap_eq_tempW4QuatEquiv_symm ι ht, inner_tempW4QuatEquiv_symm ι ht,
    sum_inner_quatRowRightMul_of_unitary (by
      rw [Matrix.conjTranspose_conjTranspose]; exact fourSectorT_conjTranspose_mul_self)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hatBEquivQuat_inner ht, (hatBEquivQuat ht).apply_symm_apply,
    (hatBEquivQuat ht).apply_symm_apply]

private lemma fourSectorCoordJMap_bijective (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) : Function.Bijective (fourSectorCoordJMap ι huv) := by
  have := finiteDimensional_of_iso ι
  have hinj : Function.Injective (fourSectorCoordJMap ι huv) := by
    rw [injective_iff_map_eq_zero]; intro f hf
    have hsq := inner_fourSectorCoordJMap ι huv f f
    rw [hf, ZeroMemClass.coe_zero, inner_zero_left] at hsq
    funext k; apply Subtype.ext
    exact inner_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ real_inner_self_nonneg).mp hsq.symm k
        (Finset.mem_univ k)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_pi_fintype, finrank_sectorW4 ι huv]; simp [finrank_hatB huv])).mp hinj⟩

/-- Equivariant isometric coordinate isomorphism
$\mathcal{J} : \hat{B}^7 \simeq_{\mathbb{R}} W_{\mathbf{4}}$ (`eq:four-sector-coordinates`),
equipped with the $\ell^2$ inner product on `PiLp 2 (fun _ : Fin 7 ↦ hatB u v)`. -/
noncomputable def fourSectorCoordJ (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    PiLp 2 (fun _ : Fin 7 ↦ hatB u v) ≃ₗᵢ[ℝ] sectorW4 ι u v where
  toFun f := fourSectorCoordJMap ι huv (WithLp.ofLp f)
  invFun w := WithLp.toLp 2 (Function.surjInv (fourSectorCoordJMap_bijective ι huv).2 w)
  left_inv f := WithLp.ofLp_injective _ <|
    (fourSectorCoordJMap_bijective ι huv).1 <|
      Function.surjInv_eq (fourSectorCoordJMap_bijective ι huv).2 _
  right_inv w := Function.surjInv_eq (fourSectorCoordJMap_bijective ι huv).2 w
  map_add' f g := Subtype.ext <| by
    rw [WithLp.ofLp_add]
    exact congrArg Subtype.val ((fourSectorCoordJMap ι huv).map_add (WithLp.ofLp f) (WithLp.ofLp g))
  map_smul' c f := Subtype.ext <| by
    rw [WithLp.ofLp_smul]
    exact congrArg Subtype.val ((fourSectorCoordJMap ι huv).map_smul c (WithLp.ofLp f))
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← Submodule.norm_coe, ← real_inner_self_eq_norm_sq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_fourSectorCoordJMap, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_self_eq_norm_sq, Submodule.norm_coe]

/-- Explicit evaluation formula for `fourSectorCoordJ` (`eq:four-sector-coordinates`). -/
@[simp, grind =] theorem fourSectorCoordJ_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (f : PiLp 2 (fun _ : Fin 7 ↦ hatB u v)) :
    (fourSectorCoordJ ι huv f : W) =
      (∑ k : Fin 4, psiFourSector ι huv (qBasis k) (f (Fin.castAdd 3 k))) +
        (∑ j : Fin 3, ((f (Fin.natAdd 4 j)).1 * (u * v)) ⊗ₜ[ℝ] rhoVec ι huv j) := (rfl)

/-- $K$-equivariance of $\mathcal{J}$: $k \cdot \mathcal{J}(f) = \mathcal{J}(k \cdot f)$ for all
$k \in \mathrm{Stab}_{G_2}(u, v)$. -/
theorem fourSectorCoordJ_g2Act (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (k : stabPair u v) (f : PiLp 2 (fun _ : Fin 7 ↦ hatB u v)) :
    g2Act ι k.1 (fourSectorCoordJ ι huv f : W) =
      (fourSectorCoordJ ι huv (WithLp.toLp 2 fun a ↦ hatBAct k (f a)) : W) := by
  simp only [fourSectorCoordJ_apply, map_add, map_sum, g2Act_psiFourSector]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [g2Act_tmul, map_mul, hatBAct_apply_coe]
  obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp k.2
  rw [map_mul, hku, hkv]; congr 1
  apply ι.injective; apply Subtype.ext
  rw [coe_apply_g2ActV, apply_rhoVec]
  exact stabPair_fix_quatH k.2 (quatEmbed_mem_quatH huv _)

/-- Isometric quaternionic coordinate map $\mathbb{H}^7 \simeq_{\mathbb{R}} W_{\mathbf{4}}$
induced by $\mathcal{J}$ and a Cayley--Dickson triple $(u, v, \ell)$. -/
noncomputable def fourSectorQuatCoord (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) :
    PiLp 2 (fun _ : Fin 7 ↦ ℍ[ℝ]) ≃ₗᵢ[ℝ] sectorW4 ι u v :=
  let hatBToQuatIso : PiLp 2 (fun _ : Fin 7 ↦ ℍ[ℝ]) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin 7 ↦ hatB u v) :=
    { toLinearEquiv :=
        (WithLp.linearEquiv 2 ℝ (Fin 7 → ℍ[ℝ])).trans
          ((LinearEquiv.piCongrRight fun _ ↦ (hatBEquivQuat ht).symm).trans
            (WithLp.linearEquiv 2 ℝ (Fin 7 → hatB u v)).symm)
      norm_map' := fun s ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h : ‖((hatBEquivQuat ht).symm (WithLp.ofLp s k) : 𝕆)‖ ^ 2 = ‖WithLp.ofLp s k‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hatBEquivQuat_inner ht,
            (hatBEquivQuat ht).apply_symm_apply]
        exact h }
  hatBToQuatIso.trans (fourSectorCoordJ ι ht.isOrthonormalImagPair)

/-- Evaluation of `fourSectorQuatCoord` in terms of `fourSectorCoordJ`. -/
theorem fourSectorQuatCoord_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (s : PiLp 2 (fun _ : Fin 7 ↦ ℍ[ℝ])) :
    fourSectorQuatCoord ι ht s =
      fourSectorCoordJ ι ht.isOrthonormalImagPair
        (WithLp.toLp 2 fun k ↦ (hatBEquivQuat ht).symm (s k)) := (rfl)

/-- Quaternionic row-vector equivalence $W_{\mathbf{4}} \simeq_{\mathbb{R}} \mathbb{H}^7$
inverse to `fourSectorQuatCoord`. -/
noncomputable def fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) : sectorW4 ι u v ≃ₗ[ℝ] (Fin 7 → ℍ[ℝ]) :=
  (fourSectorQuatCoord ι ht).symm.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin 7 → ℍ[ℝ]))

/-- Inverse evaluation of `fourSectorQuatEquiv`. -/
@[simp, grind =] theorem fourSectorQuatEquiv_symm_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (s : Fin 7 → ℍ[ℝ]) :
    (fourSectorQuatEquiv ι ht).symm s = fourSectorQuatCoord ι ht (WithLp.toLp 2 s) := (rfl)

/-- Forward evaluation of `fourSectorQuatEquiv` on `fourSectorQuatCoord`. -/
@[simp, grind =] theorem fourSectorQuatEquiv_apply_fourSectorQuatCoord (ι : V ≃ₗᵢ[ℝ] Im𝕆)
    {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (s : PiLp 2 (fun _ : Fin 7 ↦ ℍ[ℝ])) :
    fourSectorQuatEquiv ι ht (fourSectorQuatCoord ι ht s) = WithLp.ofLp s := by
  simp [fourSectorQuatEquiv]

private lemma tempW4QuatEquiv_fourSectorQuatCoord (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (s : PiLp 2 (fun _ : Fin 7 ↦ ℍ[ℝ])) :
    tempW4QuatEquiv ι ht (fourSectorQuatCoord ι ht s) =
      Matrix.quatRowRightMulLinearMap fourSectorTᴴ (WithLp.ofLp s) := by
  have h : fourSectorQuatCoord ι ht s =
      (tempW4QuatEquiv ι ht).symm
        (Matrix.quatRowRightMulLinearMap fourSectorTᴴ (WithLp.ofLp s)) := by
    rw [← fourSectorCoordJMap_eq_tempW4QuatEquiv_symm ι ht (WithLp.ofLp s)]
    apply Subtype.ext; rw [fourSectorQuatCoord_apply, fourSectorCoordJ_apply]; rfl
  rw [h, (tempW4QuatEquiv ι ht).apply_symm_apply]

/-- Unitary coordinate change $\boldsymbol{\eta} = \boldsymbol{\omega} \mathcal{T}$ linking
`fourSectorQuatEquiv` to the temporary coordinates `sectorW4Equiv` + `hatBEquivQuat`. -/
theorem fourSectorQuatEquiv_eq_mul_fourSectorT (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht w =
      Matrix.quatRowRightMulLinearMap fourSectorT
        (fun k ↦ hatBEquivQuat ht (sectorW4Equiv ι ht.isOrthonormalImagPair w k)) := by
  set s := fourSectorQuatEquiv ι ht w
  have hw : w = fourSectorQuatCoord ι ht (WithLp.toLp 2 s) := by
    rw [← fourSectorQuatEquiv_symm_apply, (fourSectorQuatEquiv ι ht).symm_apply_apply]
  change s = Matrix.quatRowRightMulLinearMap fourSectorT (tempW4QuatEquiv ι ht w)
  conv_rhs => rw [hw, tempW4QuatEquiv_fourSectorQuatCoord ι ht]
  rw [WithLp.ofLp_toLp, ← LinearMap.comp_apply, ← Matrix.quatRowRightMulLinearMap_mul,
    fourSectorT_conjTranspose_mul_self, Matrix.quatRowRightMulLinearMap_one, LinearMap.id_apply]

end EquivariantCoordinates

/-! ### Commutant, scalar part, and block matrix $M_h$ (`prop:four-block-form`) -/

section FourBlockForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma fourSectorQuatEquiv_tripleSp1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (q : unitary ℍ[ℝ]) (w : sectorW4 ι u v)
    (hw : g2Act ι (tripleSp1 ht q).1 w.1 ∈ sectorW4 ι u v) (i : Fin 7) :
    fourSectorQuatEquiv ι ht ⟨g2Act ι (tripleSp1 ht q).1 w.1, hw⟩ i =
      q.1 * fourSectorQuatEquiv ι ht w i := by
  set s := fourSectorQuatEquiv ι ht w
  have hw_eq : w = fourSectorQuatCoord ι ht (WithLp.toLp 2 s) := by
    rw [← fourSectorQuatEquiv_symm_apply, (fourSectorQuatEquiv ι ht).symm_apply_apply]
  have hg : (⟨g2Act ι (tripleSp1 ht q).1 w.1, hw⟩ : sectorW4 ι u v) =
      fourSectorQuatCoord ι ht (WithLp.toLp 2 fun k ↦ q.1 * s k) := by
    apply Subtype.ext; dsimp only
    rw [hw_eq, fourSectorQuatCoord_apply, fourSectorCoordJ_g2Act, fourSectorQuatCoord_apply]
    congr 2; apply WithLp.ofLp_injective; funext k
    apply (hatBEquivQuat ht).injective
    rw [hatBEquivQuat_tripleSp1, (hatBEquivQuat ht).apply_symm_apply]; simp
  rw [hg, fourSectorQuatEquiv_apply_fourSectorQuatCoord]

private def qBasisUnitary_four (c : Fin 4) : unitary ℍ[ℝ] :=
  ⟨qBasis c, by rw [Unitary.mem_iff]; exact ⟨(qBasis_unitary_mul c).2, (qBasis_unitary_mul c).1⟩⟩

/-- Commutant theorem in $\mathcal{J}$-coordinates (`prop:four-block-form` (i)):
an $\mathbb{R}$-linear endomorphism of $W_{\mathbf{4}}$ commutes with $K$ iff it acts on row
vectors in $\mathbb{H}^7$ from the right by a unique matrix $M \in M_7(\mathbb{H})$. -/
theorem commutant_sectorW4_fourSectorQuatEquiv_iff (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (T : Module.End ℝ (sectorW4 ι u v)) :
    (∀ (k : stabPair u v) (w : sectorW4 ι u v),
      g2Act ι k.1 (T w).1 = (T ⟨g2Act ι k.1 w.1,
        g2Act_mapsTo_sectorW4 ι ht.isOrthonormalImagPair (stabPair_le_planeStab k.2)
          w.1 w.2⟩).1) ↔
    ∃! M : Matrix (Fin 7) (Fin 7) ℍ[ℝ],
      ∀ w : sectorW4 ι u v,
        fourSectorQuatEquiv ι ht (T w) =
          Matrix.quatRowRightMulLinearMap M (fourSectorQuatEquiv ι ht w) := by
  have huv := ht.isOrthonormalImagPair; let e := fourSectorQuatEquiv ι ht
  let T' : Module.End ℝ (Fin 7 → ℍ[ℝ]) := e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  have hT' (w : sectorW4 ι u v) : e (T w) = T' (e w) := by simp [T']
  have hmem (k : stabPair u v) (w : sectorW4 ι u v) : g2Act ι k.1 w.1 ∈ sectorW4 ι u v :=
    g2Act_mapsTo_sectorW4 ι huv (stabPair_le_planeStab k.2) w.1 w.2
  constructor
  · intro hcomm
    have hunit (q : unitary ℍ[ℝ]) (s : Fin 7 → ℍ[ℝ]) (j : Fin 7) :
        T' (fun i ↦ q.1 * s i) j = q.1 * T' s j := by
      let k := tripleSp1 ht q; set w := e.symm s
      have hs : (fun i ↦ q.1 * s i) = e ⟨g2Act ι k.1 w.1, hmem k w⟩ := funext fun i ↦ by
        rw [fourSectorQuatEquiv_tripleSp1 ι ht q w (hmem k w) i]; simp [w, e]
      rw [hs, show T' (e ⟨g2Act ι k.1 w.1, hmem k w⟩) = e (T ⟨g2Act ι k.1 w.1, hmem k w⟩) from
          (hT' _).symm, show T' s = e (T w) by simp [T', w],
        show T ⟨g2Act ι k.1 w.1, hmem k w⟩ = ⟨g2Act ι k.1 (T w).1, hmem k (T w)⟩ from
          Subtype.ext (hcomm k w).symm, fourSectorQuatEquiv_tripleSp1 ι ht q (T w) (hmem k (T w)) j]
    have hleft (r : ℍ[ℝ]) (s : Fin 7 → ℍ[ℝ]) (j : Fin 7) :
        T' (fun i ↦ r * s i) j = r * T' s j := by
      have hr : r = r.re • qBasis 0 + r.imI • qBasis 1 + r.imJ • qBasis 2 + r.imK • qBasis 3 := by
        ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]
      have hfun : (fun i ↦ r * s i) =
          r.re • (fun i ↦ (qBasisUnitary_four 0).1 * s i) +
          r.imI • (fun i ↦ (qBasisUnitary_four 1).1 * s i) +
          r.imJ • (fun i ↦ (qBasisUnitary_four 2).1 * s i) +
          r.imK • (fun i ↦ (qBasisUnitary_four 3).1 * s i) := funext fun i ↦ by
        conv_lhs => rw [hr]
        simp [qBasisUnitary_four, add_mul]
      rw [hfun, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, hunit (qBasisUnitary_four 0) s j,
        hunit (qBasisUnitary_four 1) s j, hunit (qBasisUnitary_four 2) s j,
        hunit (qBasisUnitary_four 3) s j]
      conv_rhs => rw [hr]
      simp [qBasisUnitary_four, add_mul]
    let M : Matrix (Fin 7) (Fin 7) ℍ[ℝ] := Matrix.of fun i j ↦ T' (Pi.single i (1 : ℍ[ℝ])) j
    refine ⟨M, fun w ↦ funext fun j ↦ ?_, fun N hN ↦ Matrix.ext fun i j ↦ ?_⟩
    · rw [hT', Matrix.quatRowRightMulLinearMap_apply]; set s := e w
      have hdec : s = ∑ i : Fin 7, (fun k ↦ s i * (Pi.single i (1 : ℍ[ℝ]) : Fin 7 → ℍ[ℝ]) k) :=
        funext fun k ↦ by rw [Finset.sum_apply]; simp [Pi.single_apply]
      conv_lhs => rw [hdec]
      simp only [map_sum, Finset.sum_apply, hleft, M, Matrix.of_apply]
    · have h := congrFun (hN (e.symm (Pi.single i (1 : ℍ[ℝ])))) j
      rw [hT', e.apply_symm_apply, Matrix.quatRowRightMulLinearMap_apply] at h
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h
      exact h.symm
  · rintro ⟨M, hM, _⟩ k w
    obtain ⟨q, rfl⟩ := (tripleSp1 ht).surjective k
    exact congrArg Subtype.val <| e.injective <| funext fun j ↦ by
      change e ⟨g2Act ι (tripleSp1 ht q).1 (T w).1, hmem _ (T w)⟩ j =
        e (T ⟨g2Act ι (tripleSp1 ht q).1 w.1, hmem _ w⟩) j
      rw [fourSectorQuatEquiv_tripleSp1 ι ht q (T w) (hmem _ (T w)) j, hM, hM,
        Matrix.quatRowRightMulLinearMap_apply, Matrix.quatRowRightMulLinearMap_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [fourSectorQuatEquiv_tripleSp1 ι ht q w (hmem _ w) i, mul_assoc]

/-- Right row-multiplication composition order: if $T_1$ is represented by $\mathcal{M}$ and $T_2$
by $\mathcal{N}$, then $T_2 \circ T_1$ is represented by $\mathcal{M}\mathcal{N}$. -/
theorem fourSectorQuatEquiv_comp_of_rep (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) {T₁ T₂ : Module.End ℝ (sectorW4 ι u v)}
    {M N : Matrix (Fin 7) (Fin 7) ℍ[ℝ]}
    (h₁ : ∀ w, fourSectorQuatEquiv ι ht (T₁ w) =
      Matrix.quatRowRightMulLinearMap M (fourSectorQuatEquiv ι ht w))
    (h₂ : ∀ w, fourSectorQuatEquiv ι ht (T₂ w) =
      Matrix.quatRowRightMulLinearMap N (fourSectorQuatEquiv ι ht w))
    (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht ((T₂ ∘ₗ T₁) w) =
      Matrix.quatRowRightMulLinearMap (M * N) (fourSectorQuatEquiv ι ht w) := by
  rw [LinearMap.comp_apply, h₂ (T₁ w), h₁ w, ← LinearMap.comp_apply,
    ← Matrix.quatRowRightMulLinearMap_mul]

/-- Determinant formula in $\mathcal{J}$-coordinates: if $T \in \mathrm{End}_{\mathbb{R}}
(W_{\mathbf{4}})$ is represented by $M \in M_7(\mathbb{H})$, then
$\det_{\mathbb{R}} T = \mathrm{Sdet}(M)^2$. -/
theorem det_sectorW4_eq_sq_studyDet_fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (T : Module.End ℝ (sectorW4 ι u v))
    (M : Matrix (Fin 7) (Fin 7) ℍ[ℝ])
    (hM : ∀ w : sectorW4 ι u v,
      fourSectorQuatEquiv ι ht (T w) =
        Matrix.quatRowRightMulLinearMap M (fourSectorQuatEquiv ι ht w)) :
    LinearMap.det T = M.studyDet ^ 2 := by
  let e := fourSectorQuatEquiv ι ht
  have hconj : Matrix.quatRowRightMulLinearMap M = e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun s ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change Matrix.quatRowRightMulLinearMap M s = fourSectorQuatEquiv ι ht (T (e.symm s))
      rw [hM (e.symm s)]
      exact congrArg (Matrix.quatRowRightMulLinearMap M) (e.apply_symm_apply s).symm
  rw [← Matrix.det_quatRowRightMulLinearMap M, hconj, LinearMap.det_conj]

private lemma octRightMul_imag_fourSectorCoordJ (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) {q : ℍ[ℝ]} (hq : q * qk = qk * star q)
    (f : PiLp 2 (fun _ : Fin 7 ↦ hatB u v)) :
    octRightMul V (quatEmbed huv q) (fourSectorCoordJ ι huv f : W) =
      (fourSectorCoordJ ι huv (WithLp.toLp 2 fun k ↦
        ⟨quatEmbed huv q * (f k).1, quatEmbed_mul_mem_hatB huv (f k).2 q⟩) : W) := by
  have hqk : quatEmbed huv qk = u * v := by simp [quatEmbed_apply, qk_def]
  simp only [fourSectorCoordJ_apply, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ octRightMul_psiFourSector ι huv q (qBasis k) _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [octRightMul_tmul]; congr 1
    have hmem : (f (Fin.natAdd 4 j)).1 ∈ (quatSubspace u v)ᗮ := by
      rw [← quatH_def, ← hatB_def]; exact (f (Fin.natAdd 4 j)).2
    rw [← hqk, perp_mul_quatEmbed_mul_quatEmbed huv hmem qk q, quatEmbed_mul_perp huv hmem q,
      perp_mul_quatEmbed_mul_quatEmbed huv hmem (star q) qk, hq]

/-- Action of $R_u$ in $\mathcal{J}$-coordinates: $R_u(\mathcal{J}(f)) =
\mathcal{J}(u f_0, \dots, u f_6)$. -/
theorem octRightMul_u_fourSectorCoordJ (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (f : PiLp 2 (fun _ : Fin 7 ↦ hatB u v)) :
    octRightMul V u (fourSectorCoordJ ι huv f : W) =
      (fourSectorCoordJ ι huv (WithLp.toLp 2 fun k ↦
        ⟨u * (f k).1, by
          have hu : quatEmbed huv qi = u := by simp [quatEmbed_apply, qi_def]
          simpa [hu] using quatEmbed_mul_mem_hatB huv (f k).2 qi⟩) : W) := by
  have hu : quatEmbed huv qi = u := by simp [quatEmbed_apply, qi_def]
  have h := octRightMul_imag_fourSectorCoordJ ι huv (q := qi) (by ext <;> simp [qi_def, qk_def]) f
  rw [show octRightMul V u = octRightMul V (quatEmbed huv qi) by rw [hu], h]
  congr 1; apply congrArg (fourSectorCoordJ ι huv)
  apply WithLp.ofLp_injective; funext k; exact Subtype.ext (by simp [hu])

/-- Action of $R_v$ in $\mathcal{J}$-coordinates: $R_v(\mathcal{J}(f)) =
\mathcal{J}(v f_0, \dots, v f_6)$. -/
theorem octRightMul_v_fourSectorCoordJ (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (f : PiLp 2 (fun _ : Fin 7 ↦ hatB u v)) :
    octRightMul V v (fourSectorCoordJ ι huv f : W) =
      (fourSectorCoordJ ι huv (WithLp.toLp 2 fun k ↦
        ⟨v * (f k).1, by
          have hv : quatEmbed huv qj = v := by simp [quatEmbed_apply, qj_def]
          simpa [hv] using quatEmbed_mul_mem_hatB huv (f k).2 qj⟩) : W) := by
  have hv : quatEmbed huv qj = v := by simp [quatEmbed_apply, qj_def]
  have h := octRightMul_imag_fourSectorCoordJ ι huv (q := qj) (by ext <;> simp [qj_def, qk_def]) f
  rw [show octRightMul V v = octRightMul V (quatEmbed huv qj) by rw [hv], h]
  congr 1; apply congrArg (fourSectorCoordJ ι huv)
  apply WithLp.ofLp_injective; funext k; exact Subtype.ext (by simp [hv])

/-- Action of $R_v R_u$ in $\mathcal{J}$-coordinates: $(R_v R_u)(\mathcal{J}(f)) =
\mathcal{J}((uv) f_0, \dots, (uv) f_6)$. -/
theorem octRightMul_v_comp_u_fourSectorCoordJ (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (f : PiLp 2 (fun _ : Fin 7 ↦ hatB u v)) :
    (octRightMul V v ∘ₗ octRightMul V u) (fourSectorCoordJ ι huv f : W) =
      (fourSectorCoordJ ι huv (WithLp.toLp 2 fun k ↦
        ⟨(u * v) * (f k).1, by
          have hqk : quatEmbed huv qk = u * v := by simp [quatEmbed_apply, qk_def]
          simpa [hqk] using quatEmbed_mul_mem_hatB huv (f k).2 qk⟩) : W) := by
  rw [LinearMap.comp_apply, octRightMul_u_fourSectorCoordJ, octRightMul_v_fourSectorCoordJ]
  congr 1; apply congrArg (fourSectorCoordJ ι huv)
  apply WithLp.ofLp_injective; funext k; apply Subtype.ext
  have hu : quatEmbed huv qi = u := by simp [quatEmbed_apply, qi_def]
  have hv : quatEmbed huv qj = v := by simp [quatEmbed_apply, qj_def]
  have hqk : quatEmbed huv qk = u * v := by simp [quatEmbed_apply, qk_def]
  have hmem : (f k).1 ∈ (quatSubspace u v)ᗮ := by rw [← quatH_def, ← hatB_def]; exact (f k).2
  have hmul := quatEmbed_mul_quatEmbed_mul_perp huv hmem qj qi
  have hq : qi * qj = qk := by ext <;> simp [qi_def, qj_def, qk_def]
  simpa [hu, hv, hqk, hq] using hmul

private lemma fourSectorQuatEquiv_of_leftMul_coordJ (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (q : ℍ[ℝ]) (w : sectorW4 ι u v) (w' : sectorW4 ι u v)
    (hw' : w'.1 = (fourSectorCoordJ ι ht.isOrthonormalImagPair (WithLp.toLp 2 fun k ↦
      ⟨quatEmbed ht.isOrthonormalImagPair q *
          ((hatBEquivQuat ht).symm (fourSectorQuatEquiv ι ht w k)).1,
        quatEmbed_mul_mem_hatB ht.isOrthonormalImagPair
          ((hatBEquivQuat ht).symm (fourSectorQuatEquiv ι ht w k)).2 q⟩) : W)) :
    fourSectorQuatEquiv ι ht w' =
      Matrix.quatRowRightMulLinearMap (Matrix.diagonal (fun _ ↦ q))
        (fourSectorQuatEquiv ι ht w) := by
  set s := fourSectorQuatEquiv ι ht w
  have hw'_eq : w' = fourSectorQuatCoord ι ht (WithLp.toLp 2 fun k ↦ s k * q) := by
    apply Subtype.ext
    rw [hw', fourSectorQuatCoord_apply]
    congr 1; apply congrArg (fourSectorCoordJ ι ht.isOrthonormalImagPair)
    apply WithLp.ofLp_injective; funext k; apply Subtype.ext
    have h := hatBEquivQuat_leftMul ht q ((hatBEquivQuat ht).symm (s k))
    rw [(hatBEquivQuat ht).apply_symm_apply] at h
    have h' := congrArg (fun x ↦ ((hatBEquivQuat ht).symm x : 𝕆)) h
    simpa using h'
  rw [hw'_eq, fourSectorQuatEquiv_apply_fourSectorQuatCoord]
  funext k; simp [Matrix.quatRowRightMulLinearMap_apply, Matrix.diagonal_apply]

/-- Under `fourSectorQuatEquiv`, $R_u|_{W_{\mathbf{4}}}$ is represented by $\mathbf{i} I_7$
(`prop:four-block-form` (ii)). -/
theorem octRightMul_u_fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht ⟨octRightMul V u w.1,
        octRightMul_mapsTo_sectorW4 ι ht.isOrthonormalImagPair
          (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) w.1 w.2⟩ =
      Matrix.quatRowRightMulLinearMap (Matrix.diagonal (fun _ ↦ qi))
        (fourSectorQuatEquiv ι ht w) := by
  refine fourSectorQuatEquiv_of_leftMul_coordJ ι ht qi w _ ?_
  have hu : quatEmbed ht.isOrthonormalImagPair qi = u := by simp [quatEmbed_apply, qi_def]
  have hw : w = fourSectorQuatCoord ι ht (WithLp.toLp 2 (fourSectorQuatEquiv ι ht w)) := by
    rw [← fourSectorQuatEquiv_symm_apply, (fourSectorQuatEquiv ι ht).symm_apply_apply]
  change octRightMul V u w.1 = _
  conv_lhs => rw [hw, fourSectorQuatCoord_apply]
  rw [octRightMul_u_fourSectorCoordJ]; simp only [hu]

/-- Under `fourSectorQuatEquiv`, $R_v|_{W_{\mathbf{4}}}$ is represented by $\mathbf{j} I_7$
(`prop:four-block-form` (ii)). -/
theorem octRightMul_v_fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht ⟨octRightMul V v w.1,
        octRightMul_mapsTo_sectorW4 ι ht.isOrthonormalImagPair
          (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) w.1 w.2⟩ =
      Matrix.quatRowRightMulLinearMap (Matrix.diagonal (fun _ ↦ qj))
        (fourSectorQuatEquiv ι ht w) := by
  refine fourSectorQuatEquiv_of_leftMul_coordJ ι ht qj w _ ?_
  have hv : quatEmbed ht.isOrthonormalImagPair qj = v := by simp [quatEmbed_apply, qj_def]
  have hw : w = fourSectorQuatCoord ι ht (WithLp.toLp 2 (fourSectorQuatEquiv ι ht w)) := by
    rw [← fourSectorQuatEquiv_symm_apply, (fourSectorQuatEquiv ι ht).symm_apply_apply]
  change octRightMul V v w.1 = _
  conv_lhs => rw [hw, fourSectorQuatCoord_apply]
  rw [octRightMul_v_fourSectorCoordJ]; simp only [hv]

/-- Under `fourSectorQuatEquiv`, $(R_v R_u)|_{W_{\mathbf{4}}}$ is represented by $\mathbf{k} I_7$
(`prop:four-block-form` (ii)). -/
theorem octRightMul_v_comp_u_fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht ⟨(octRightMul V v ∘ₗ octRightMul V u) w.1,
        octRightMul_mapsTo_sectorW4 ι ht.isOrthonormalImagPair
          (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) _
          (octRightMul_mapsTo_sectorW4 ι ht.isOrthonormalImagPair
            (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) w.1 w.2)⟩ =
      Matrix.quatRowRightMulLinearMap (Matrix.diagonal (fun _ ↦ qk))
        (fourSectorQuatEquiv ι ht w) := by
  refine fourSectorQuatEquiv_of_leftMul_coordJ ι ht qk w _ ?_
  have hqk : quatEmbed ht.isOrthonormalImagPair qk = u * v := by simp [quatEmbed_apply, qk_def]
  have hw : w = fourSectorQuatCoord ι ht (WithLp.toLp 2 (fourSectorQuatEquiv ι ht w)) := by
    rw [← fourSectorQuatEquiv_symm_apply, (fourSectorQuatEquiv ι ht).symm_apply_apply]
  change (octRightMul V v ∘ₗ octRightMul V u) w.1 = _
  conv_lhs => rw [hw, fourSectorQuatCoord_apply]
  rw [octRightMul_v_comp_u_fourSectorCoordJ]; simp only [hqk]

/-! #### Matrix of $h$ in temporary and equivariant coordinates -/

private def MhTempPP : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of fun i k ↦ -(qBasis k * star (qBasis i))
private def MhTempPM : Matrix (Fin 4) (Fin 3) ℍ[ℝ] :=
  Matrix.of fun i j ↦ qImagBasis j * star (qBasis i)
private def MhTempMP : Matrix (Fin 3) (Fin 4) ℍ[ℝ] :=
  Matrix.of fun j k ↦ -(qBasis k * qImagBasis j)
private def MhTempMM : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of fun j m ↦ qImagBasis m * qImagBasis j
private def MhTempMatrix : Matrix (Fin 7) (Fin 7) ℍ[ℝ] :=
  Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
    (Matrix.fromBlocks MhTempPP MhTempPM MhTempMP MhTempMM)

private lemma MhTempMP_eq_conjTranspose : MhTempMP = MhTempPMᴴ := by
  refine Matrix.ext fun j k ↦ ?_; simp [MhTempMP, MhTempPM, Matrix.conjTranspose_apply, star_mul]

private lemma fourSectorT_conj_MhTempMatrix :
    fourSectorTᴴ * MhTempMatrix * fourSectorT = MhMatrix := by
  rw [fourSectorT_def, MhTempMatrix, MhMatrix_def, Matrix.conjTranspose_reindex, reindex_mul_eq,
    reindex_mul_eq]
  congr 1
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h2 : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
    rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]; ext <;> simp; norm_num
  have hPP : fourSectorTBlockᴴ * MhTempPP * fourSectorTBlock = MhPP := by
    refine Matrix.ext fun a b ↦ ?_
    have hstep1 (k : Fin 4) :
        (fourSectorTBlockᴴ * MhTempPP) a k = star (qBasis k) * star (qBasis a) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourSectorTBlock_apply, MhTempPP,
        Matrix.of_apply, star_smul_q, star_mul, star_star, mul_neg, smul_mul_assoc,
        Finset.sum_neg_distrib, ← Finset.smul_sum]
      have hrew (i : Fin 4) : (star (qBasis i) * qBasis a) * (qBasis k * star (qBasis i)) =
          star (qBasis i) * (qBasis a * qBasis k) * star (qBasis i) := by simp only [mul_assoc]
      simp_rw [hrew, sum_star_qBasis_mul_mul_star, smul_smul]
      rw [show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, neg_one_smul, neg_neg, star_mul]
    rw [Matrix.mul_apply]
    simp_rw [hstep1, fourSectorTBlock_apply, mul_smul_comm, ← Finset.smul_sum]
    have hrew (k : Fin 4) : (star (qBasis k) * star (qBasis a)) * (star (qBasis b) * qBasis k) =
        star (qBasis k) * (star (qBasis a) * star (qBasis b)) * qBasis k := by simp only [mul_assoc]
    simp_rw [hrew, sum_star_qBasis_mul_mul]
    fin_cases a <;> fin_cases b <;> ext <;>
      simp [MhPP_def, qBasis_def, qi_def, qj_def, qk_def, h2] <;> norm_num
  have hPM : fourSectorTBlockᴴ * MhTempPM * Matrix.diagonal (fun _ ↦ qk) = MhPM := by
    refine Matrix.ext fun a j ↦ ?_
    have hstep : (fourSectorTBlockᴴ * MhTempPM) a j = qImagBasis j * star (qBasis a) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, fourSectorTBlock_apply, MhTempPM, Matrix.of_apply,
        star_smul_q, star_mul, star_star, smul_mul_assoc, ← Finset.smul_sum]
      have hrew (i : Fin 4) : (star (qBasis i) * qBasis a) * (qImagBasis j * star (qBasis i)) =
          star (qBasis i) * (qBasis a * qImagBasis j) * star (qBasis i) := by simp only [mul_assoc]
      simp_rw [hrew, sum_star_qBasis_mul_mul_star, smul_smul]
      rw [show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, neg_one_smul, star_mul, star_qImagBasis,
        neg_mul, neg_neg]
    rw [Matrix.mul_diagonal, hstep, MhPM_apply, qBasis_succ_eq_qImagBasis]
  have hMP : (Matrix.diagonal (fun _ ↦ qk))ᴴ * MhTempMP * fourSectorTBlock = MhMP := by
    have h := congrArg Matrix.conjTranspose hPM
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← MhMP_def, ← MhTempMP_eq_conjTranspose, ← Matrix.mul_assoc] at h
    exact h
  have hMM : (Matrix.diagonal (fun _ ↦ qk))ᴴ * MhTempMM * Matrix.diagonal (fun _ ↦ qk) = MhMM := by
    rw [diag_qk_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, MhTempMM, Matrix.of_apply, MhMM_apply,
      qBasis_succ_eq_qImagBasis, qBasis_succ_eq_qImagBasis]
    simp only [mul_assoc]
  rw [hPP, hPM, hMP, hMM]

private lemma triple_quatEmbed_eq_four {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (q : ℍ[ℝ]) :
    ht.quatEmbed q = quatEmbed ht.isOrthonormalImagPair q := by
  rw [← frameEquiv_inl ht q, inl_eq_sum, quatEmbed_apply]
  simp only [map_add, map_smul_real, map_one, frameEquiv_stdI, frameEquiv_stdJ, frameEquiv_stdK]

private lemma tempW4QuatEquiv_symm_single_castAdd (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (i : Fin 4) (r : ℍ[ℝ]) :
    ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.castAdd 3 i) r) : W) =
      quatEmbed ht.isOrthonormalImagPair (qBasis i) ⊗ₜ[ℝ]
        ι.symm ⟨((hatBEquivQuat ht).symm r).1,
          hatB_le_imaginary u v ((hatBEquivQuat ht).symm r).2⟩ := by
  have huv := ht.isOrthonormalImagPair
  rw [tempW4QuatEquiv_symm_apply, sectorW4Equiv_symm_apply]
  have h2 : ∑ j : Fin 3,
      ((hatBEquivQuat ht).symm
        ((Pi.single (Fin.castAdd 3 i) r : Fin 7 → ℍ[ℝ]) (Fin.natAdd 4 j))).1 ⊗ₜ[ℝ]
        ι.symm ⟨quatEmbed huv (qImagBasis j),
          (hatA_eq_quatH_inf_imaginary huv ▸ quatEmbed_qImagBasis_mem_hatA huv j).2⟩ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hne : Fin.natAdd 4 j ≠ Fin.castAdd 3 i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [Pi.single_eq_of_ne hne]
  rw [h2, add_zero]
  have h1 (a : Fin 4) :
      quatEmbed huv (qBasis a) ⊗ₜ[ℝ]
          ι.symm ⟨((hatBEquivQuat ht).symm
            ((Pi.single (Fin.castAdd 3 i) r : Fin 7 → ℍ[ℝ]) (Fin.castAdd 3 a))).1,
            hatB_le_imaginary u v ((hatBEquivQuat ht).symm _).2⟩ =
        if a = i then quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
          ι.symm ⟨((hatBEquivQuat ht).symm r).1,
            hatB_le_imaginary u v ((hatBEquivQuat ht).symm r).2⟩
        else 0 := by
    by_cases hai : a = i
    · subst hai; simp
    · have hne : Fin.castAdd 3 a ≠ Fin.castAdd 3 i :=
        fun h ↦ hai (Fin.castAdd_injective 4 3 h)
      have h0 : (⟨((hatBEquivQuat ht).symm
          ((Pi.single (Fin.castAdd 3 i) r : Fin 7 → ℍ[ℝ]) (Fin.castAdd 3 a))).1,
          hatB_le_imaginary u v ((hatBEquivQuat ht).symm _).2⟩ : Im𝕆) = 0 :=
        Subtype.ext (by simp [Pi.single_eq_of_ne hne])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, h0, map_zero, TensorProduct.tmul_zero]
  simp_rw [h1]; simp

private lemma tempW4QuatEquiv_symm_single_natAdd (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (j : Fin 3) (r : ℍ[ℝ]) :
    ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.natAdd 4 j) r) : W) =
      ((hatBEquivQuat ht).symm r).1 ⊗ₜ[ℝ] rhoVec ι ht.isOrthonormalImagPair j := by
  have huv := ht.isOrthonormalImagPair
  rw [tempW4QuatEquiv_symm_apply, sectorW4Equiv_symm_apply]
  have h1 : ∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
      ι.symm ⟨((hatBEquivQuat ht).symm
        ((Pi.single (Fin.natAdd 4 j) r : Fin 7 → ℍ[ℝ]) (Fin.castAdd 3 i))).1,
        hatB_le_imaginary u v ((hatBEquivQuat ht).symm _).2⟩ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hne : Fin.castAdd 3 i ≠ Fin.natAdd 4 j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h0 : (⟨((hatBEquivQuat ht).symm
          ((Pi.single (Fin.natAdd 4 j) r : Fin 7 → ℍ[ℝ]) (Fin.castAdd 3 i))).1,
          hatB_le_imaginary u v ((hatBEquivQuat ht).symm _).2⟩ : Im𝕆) = 0 :=
        Subtype.ext (by simp [Pi.single_eq_of_ne hne])
      rw [h0, map_zero, TensorProduct.tmul_zero]
  rw [h1, zero_add]
  have h2 (b : Fin 3) :
      ((hatBEquivQuat ht).symm
          ((Pi.single (Fin.natAdd 4 j) r : Fin 7 → ℍ[ℝ]) (Fin.natAdd 4 b))).1 ⊗ₜ[ℝ]
          ι.symm ⟨quatEmbed huv (qImagBasis b),
            (hatA_eq_quatH_inf_imaginary huv ▸ quatEmbed_qImagBasis_mem_hatA huv b).2⟩ =
        if b = j then ((hatBEquivQuat ht).symm r).1 ⊗ₜ[ℝ] rhoVec ι huv j else 0 := by
    by_cases hbj : b = j
    · subst hbj; simp [rhoVec_def]
    · have hne : Fin.natAdd 4 b ≠ Fin.natAdd 4 j :=
        fun h ↦ hbj (Fin.natAdd_injective 3 4 h)
      simp [hbj, Pi.single_eq_of_ne hne]
  simp_rw [h2]; simp

private lemma structureOp_tempW4QuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (w : sectorW4 ι u v) :
    tempW4QuatEquiv ι ht ⟨structureOp ι w.1,
        structureOp_mapsTo_sectorW4 ι ht.isOrthonormalImagPair w.1 w.2⟩ =
      Matrix.quatRowRightMulLinearMap MhTempMatrix (tempW4QuatEquiv ι ht w) := by
  have huv := ht.isOrthonormalImagPair
  have hinner_entry (a b : Fin 7) (r s : ℍ[ℝ]) :
      ⟪structureOp ι ((tempW4QuatEquiv ι ht).symm (Pi.single a r) : W),
        ((tempW4QuatEquiv ι ht).symm (Pi.single b s) : W)⟫_ℝ =
      ⟪r * MhTempMatrix a b, s⟫_ℝ := by
    have hre_cyclic (x y : ℍ[ℝ]) : (x * y).re = (y * x).re := by simp; ring
    have ha_sum := (finSumFinEquiv (m := 4) (n := 3)).apply_symm_apply a
    have hb_sum := (finSumFinEquiv (m := 4) (n := 3)).apply_symm_apply b
    generalize (finSumFinEquiv (m := 4) (n := 3)).symm a = a' at ha_sum
    generalize (finSumFinEquiv (m := 4) (n := 3)).symm b = b' at hb_sum
    subst ha_sum; subst hb_sum
    have hent : MhTempMatrix (finSumFinEquiv a') (finSumFinEquiv b') =
        Matrix.fromBlocks MhTempPP MhTempPM MhTempMP MhTempMM a' b' := by
      simp [MhTempMatrix, Matrix.reindex_apply]
    rw [hent]
    rcases a' with i | j <;> rcases b' with k | m
    · change ⟪structureOp ι ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.castAdd 3 i) r) : W),
        ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.castAdd 3 k) s) : W)⟫_ℝ =
        ⟪r * MhTempPP i k, s⟫_ℝ
      rw [tempW4QuatEquiv_symm_single_castAdd, tempW4QuatEquiv_symm_single_castAdd,
        inner_structureOp_tmul, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
      dsimp only
      rw [hatBEquivQuat_symm_apply, hatBEquivQuat_symm_apply,
        ht.quatEmbed_mul_l_mul_quatEmbed_mul_l, triple_quatEmbed_eq_four, neg_mul, ← map_mul,
        inner_neg_left, quatEmbed_inner, Quaternion.inner_def, Quaternion.inner_def, MhTempPP,
        Matrix.of_apply, mul_neg, neg_mul, Quaternion.re_neg]
      congr 1
      calc (star r * s * qBasis i * star (qBasis k)).re
          = (star r * (s * (qBasis i * star (qBasis k)))).re := by simp only [mul_assoc]
        _ = (s * (qBasis i * star (qBasis k)) * star r).re := hre_cyclic _ _
        _ = (s * star (r * (qBasis k * star (qBasis i)))).re := by
              simp only [star_mul, star_star, mul_assoc]
        _ = (r * (qBasis k * star (qBasis i)) * star s).re := by
              rw [← Quaternion.inner_def, real_inner_comm, Quaternion.inner_def]
    · change ⟪structureOp ι ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.castAdd 3 i) r) : W),
        ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.natAdd 4 m) s) : W)⟫_ℝ =
        ⟪r * MhTempPM i m, s⟫_ℝ
      rw [tempW4QuatEquiv_symm_single_castAdd, tempW4QuatEquiv_symm_single_natAdd,
        inner_structureOp_tmul, apply_rhoVec, LinearIsometryEquiv.apply_symm_apply]
      dsimp only
      rw [hatBEquivQuat_symm_apply, hatBEquivQuat_symm_apply, ← triple_quatEmbed_eq_four ht,
        ← triple_quatEmbed_eq_four ht, ht.quatEmbed_mul_quatEmbed_mul_l,
        ht.quatEmbed_mul_l_mul_quatEmbed]
      have h := hatBEquivQuat_inner ht
        ((hatBEquivQuat ht).symm (r * qImagBasis m * star (qBasis i)))
        ((hatBEquivQuat ht).symm s)
      simpa [MhTempPM, mul_assoc] using h
    · change ⟪structureOp ι ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.natAdd 4 j) r) : W),
        ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.castAdd 3 k) s) : W)⟫_ℝ =
        ⟪r * MhTempMP j k, s⟫_ℝ
      rw [tempW4QuatEquiv_symm_single_natAdd, tempW4QuatEquiv_symm_single_castAdd,
        inner_structureOp_tmul, apply_rhoVec, LinearIsometryEquiv.apply_symm_apply]
      dsimp only
      rw [hatBEquivQuat_symm_apply, hatBEquivQuat_symm_apply,
        ← triple_quatEmbed_eq_four ht (qImagBasis j), ht.quatEmbed_mul_l_mul_quatEmbed,
        ht.quatEmbed_mul_l_mul_quatEmbed_mul_l, triple_quatEmbed_eq_four, inner_neg_left,
        quatEmbed_inner, Quaternion.inner_def, Quaternion.inner_def, MhTempMP, Matrix.of_apply,
        mul_neg, neg_mul, Quaternion.re_neg, star_qImagBasis, mul_neg, mul_neg, neg_mul,
        Quaternion.re_neg, neg_neg]
      calc (star r * (s * qImagBasis j) * star (qBasis k)).re
          = (star r * (s * (qImagBasis j * star (qBasis k)))).re := by simp only [mul_assoc]
        _ = (s * (qImagBasis j * star (qBasis k)) * star r).re := hre_cyclic _ _
        _ = -(s * star (r * (qBasis k * qImagBasis j))).re := by
              simp only [star_mul, star_qImagBasis, neg_mul, mul_neg, Quaternion.re_neg,
                neg_neg, mul_assoc]
        _ = -(r * (qBasis k * qImagBasis j) * star s).re := by
              rw [← Quaternion.inner_def, real_inner_comm, Quaternion.inner_def]
    · change ⟪structureOp ι ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.natAdd 4 j) r) : W),
        ((tempW4QuatEquiv ι ht).symm (Pi.single (Fin.natAdd 4 m) s) : W)⟫_ℝ =
        ⟪r * MhTempMM j m, s⟫_ℝ
      rw [tempW4QuatEquiv_symm_single_natAdd, tempW4QuatEquiv_symm_single_natAdd,
        inner_structureOp_tmul, apply_rhoVec, apply_rhoVec, hatBEquivQuat_symm_apply,
        hatBEquivQuat_symm_apply, ← map_mul, ← triple_quatEmbed_eq_four ht,
        ht.quatEmbed_mul_quatEmbed_mul_l]
      have h := hatBEquivQuat_inner ht ((hatBEquivQuat ht).symm (r * (qImagBasis m * qImagBasis j)))
        ((hatBEquivQuat ht).symm s)
      simpa [MhTempMM] using h
  funext b
  refine ext_inner_right ℝ fun s ↦ ?_
  have h1 : ⟪tempW4QuatEquiv ι ht ⟨structureOp ι w.1,
        structureOp_mapsTo_sectorW4 ι huv w.1 w.2⟩ b, s⟫_ℝ =
      ⟪structureOp ι w.1, ((tempW4QuatEquiv ι ht).symm (Pi.single b s) : W)⟫_ℝ := by
    have h := inner_tempW4QuatEquiv_symm ι ht
      (tempW4QuatEquiv ι ht ⟨structureOp ι w.1, structureOp_mapsTo_sectorW4 ι huv w.1 w.2⟩)
      (Pi.single b s)
    rw [(tempW4QuatEquiv ι ht).symm_apply_apply] at h
    have hsum : ∑ a : Fin 7, ⟪tempW4QuatEquiv ι ht ⟨structureOp ι w.1,
        structureOp_mapsTo_sectorW4 ι huv w.1 w.2⟩ a, (Pi.single b s : Fin 7 → ℍ[ℝ]) a⟫_ℝ =
        ⟪tempW4QuatEquiv ι ht ⟨structureOp ι w.1,
          structureOp_mapsTo_sectorW4 ι huv w.1 w.2⟩ b, s⟫_ℝ := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [Pi.single_eq_of_ne hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsum] at h; exact h.symm
  rw [h1]
  set ω := tempW4QuatEquiv ι ht w
  have hw_dec : w.1 = ∑ a : Fin 7, ((tempW4QuatEquiv ι ht).symm (Pi.single a (ω a)) : W) := by
    have hω : ω = ∑ a : Fin 7, Pi.single a (ω a) := funext fun c ↦ by
      rw [Finset.sum_apply]; simp [Pi.single_apply]
    have h := congrArg (fun x ↦ ((tempW4QuatEquiv ι ht).symm x : W)) hω
    simpa [ω, map_sum, Submodule.coe_sum] using h
  rw [hw_dec, map_sum, sum_inner, Matrix.quatRowRightMulLinearMap_apply, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ hinner_entry a b (ω a) s

/-- Under `fourSectorQuatEquiv`, $h|_{W_{\mathbf{4}}}$ is represented by the quaternion-Hermitian
matrix $M_h$ (`prop:four-block-form` (ii), `eq:four-sector-matrix`). -/
theorem structureOp_fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht ⟨structureOp ι w.1,
        structureOp_mapsTo_sectorW4 ι ht.isOrthonormalImagPair w.1 w.2⟩ =
      Matrix.quatRowRightMulLinearMap MhMatrix (fourSectorQuatEquiv ι ht w) := by
  have h1 := fourSectorQuatEquiv_eq_mul_fourSectorT ι ht
    ⟨structureOp ι w.1, structureOp_mapsTo_sectorW4 ι ht.isOrthonormalImagPair w.1 w.2⟩
  have h2 := fourSectorQuatEquiv_eq_mul_fourSectorT ι ht w
  change _ = Matrix.quatRowRightMulLinearMap fourSectorT (tempW4QuatEquiv ι ht _) at h1
  change _ = Matrix.quatRowRightMulLinearMap fourSectorT (tempW4QuatEquiv ι ht w) at h2
  rw [h1, structureOp_tempW4QuatEquiv ι ht w, h2, ← LinearMap.comp_apply,
    ← Matrix.quatRowRightMulLinearMap_mul, ← LinearMap.comp_apply,
    ← Matrix.quatRowRightMulLinearMap_mul, ← fourSectorT_conj_MhTempMatrix, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, fourSectorT_mul_conjTranspose, Matrix.one_mul]

/-- Under `fourSectorQuatEquiv`, the restricted pencil $P_{\mathbf{a}}|_{W_{\mathbf{4}}}$ is
represented by $M_h - \hat{q}(\mathbf{a}) I_7$ (`prop:four-block-form` (ii)). -/
theorem pencilW4_fourSectorQuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (a : Fin 4 → ℝ) (w : sectorW4 ι u v) :
    fourSectorQuatEquiv ι ht (pencilW4 ι ht.isOrthonormalImagPair a w) =
      Matrix.quatRowRightMulLinearMap (MhPencil (qHatQuat a)) (fourSectorQuatEquiv ι ht w) := by
  have huv := ht.isOrthonormalImagPair
  let hwH : structureOp ι w.1 ∈ sectorW4 ι u v := structureOp_mapsTo_sectorW4 ι huv w.1 w.2
  let hwU : octRightMul V u w.1 ∈ sectorW4 ι u v :=
    octRightMul_mapsTo_sectorW4 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) w.1 w.2
  let hwV : octRightMul V v w.1 ∈ sectorW4 ι u v :=
    octRightMul_mapsTo_sectorW4 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) w.1 w.2
  let hwVU : (octRightMul V v ∘ₗ octRightMul V u) w.1 ∈ sectorW4 ι u v :=
    octRightMul_mapsTo_sectorW4 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) _ hwU
  have hp_eq : pencilW4 ι huv a w =
      ⟨structureOp ι w.1, hwH⟩ - a 0 • w - a 1 • ⟨octRightMul V u w.1, hwU⟩ -
        a 2 • ⟨octRightMul V v w.1, hwV⟩ -
        a 3 • ⟨(octRightMul V v ∘ₗ octRightMul V u) w.1, hwVU⟩ :=
    Subtype.ext (by simp [twoStepPencil_apply])
  rw [hp_eq, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    structureOp_fourSectorQuatEquiv ι ht w, octRightMul_u_fourSectorQuatEquiv ι ht w,
    octRightMul_v_fourSectorQuatEquiv ι ht w, octRightMul_v_comp_u_fourSectorQuatEquiv ι ht w]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.quatRowRightMulLinearMap_apply, MhPencil_def,
    Matrix.sub_apply, Matrix.diagonal_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hq : qHatQuat a = a 0 • (1 : ℍ[ℝ]) + a 1 • qi + a 2 • qj + a 3 • qk := by
    ext <;> simp [qHatQuat_def, qi_def, qj_def, qk_def]
  rw [hq]; simp only [mul_add, mul_smul_comm, mul_one]; abel

/-- Study determinant identity for the $W_{\mathbf{4}}$ sector (`prop:four-block-form` (ii)):
$D_{\mathbf{4}}(\mathbf{a}) = \mathrm{Sdet}(M_h - \hat{q}(\mathbf{a}) I_7)^2$. -/
theorem detW4_eq_sq_studyDet_MhPencil (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    detW4 ι huv a = (MhPencil (qHatQuat a)).studyDet ^ 2 := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  rw [detW4_def]
  exact det_sectorW4_eq_sq_studyDet_fourSectorQuatEquiv ι ht (pencilW4 ι huv a)
    (MhPencil (qHatQuat a)) (pencilW4_fourSectorQuatEquiv ι ht a)

end FourBlockForm

/-! ### Four-sector determinant factorization and strict positivity -/

section FourBlockDeterminantAndPositivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Reduced norm $p_{\mathbf{4}}(\mathbf{a}) = \mathrm{Sdet}(M_h - \hat{q}(\mathbf{a}) I_7)$. -/
noncomputable def p4Val (a : Fin 4 → ℝ) : ℝ :=
  (MhPencil (qHatQuat a)).studyDet

/-- Defining formula for `p4Val`. -/
theorem p4Val_def (a : Fin 4 → ℝ) : p4Val a = (MhPencil (qHatQuat a)).studyDet := (rfl)

/-- Nonnegativity $p_{\mathbf{4}}(\mathbf{a}) \ge 0$ for all $\mathbf{a} \in \mathbb{R}^4$. -/
theorem p4Val_nonneg (a : Fin 4 → ℝ) : 0 ≤ p4Val a :=
  Matrix.studyDet_nonneg (MhPencil (qHatQuat a))

/-- Four-sector determinant as the square of $p_{\mathbf{4}}$ (`prop:four-block-form`). -/
theorem detW4_eq_sq_p4Val (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) : detW4 ι huv a = (p4Val a) ^ 2 :=
  detW4_eq_sq_studyDet_MhPencil ι huv a

/-- Exact evaluation of `p4MvPoly` over $\mathbb{R}$ recovers `p4Val`. -/
theorem eval_p4MvPoly_eq_p4Val (a : Fin 4 → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) a p4MvPoly = p4Val a :=
  eval_p4MvPoly a

/-- Four-sector reduced-norm factorization (`thm:four-block-determinant`):
$p_{\mathbf{4}}(\mathbf{a}) = N(\mathbf{a})\,Q_{12}(a_0, x(\mathbf{a}), y(\mathbf{a}))$. -/
theorem p4Val_eq_invN_mul_Q12 (a : Fin 4 → ℝ) :
    p4Val a = invN a * Q12Poly (a 0) (invX a) (invY a) :=
  studyDet_MhPencil_qHatQuat a

/-- Four-sector determinant factorization (`thm:four-block-determinant`):
$D_{\mathbf{4}}(\mathbf{a}) = (N(\mathbf{a})\,Q_{12}(a_0, x(\mathbf{a}), y(\mathbf{a})))^2$. -/
theorem detW4_eq_sq_invN_mul_Q12 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    detW4 ι huv a = (invN a * Q12Poly (a 0) (invX a) (invY a)) ^ 2 := by
  rw [detW4_eq_sq_p4Val, p4Val_eq_invN_mul_Q12]

/-- Strict positivity $p_{\mathbf{4}}(\mathbf{a}) > 0$ whenever $a_3 \ne 0$
(`thm:four-block-positivity`). -/
theorem p4Val_pos {a : Fin 4 → ℝ} (ha₃ : a 3 ≠ 0) : 0 < p4Val a :=
  studyDet_MhPencil_pos (q := qHatQuat a) (by simpa [qHatQuat_def] using ha₃)

/-- Strict positivity $D_{\mathbf{4}}(\mathbf{a}) > 0$ whenever $a_3 \ne 0$
(`thm:four-block-positivity`). -/
theorem detW4_pos (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha₃ : a 3 ≠ 0) : 0 < detW4 ι huv a := by
  rw [detW4_eq_sq_p4Val]
  exact sq_pos_of_pos (p4Val_pos ha₃)

/-- Invertibility of $P_{\mathbf{a}}|_{W_{\mathbf{4}}}$ whenever $a_3 \ne 0$
(`thm:four-block-positivity`). -/
theorem isUnit_pencilW4 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha₃ : a 3 ≠ 0) : IsUnit (pencilW4 ι huv a) := by
  have := finiteDimensional_of_iso ι
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← detW4_def]
  exact (detW4_pos ι huv ha₃).ne'

/-- Triviality of the $W_{\mathbf{4}}$ kernel $\ker(P_{\mathbf{a}}|_{W_{\mathbf{4}}}) = 0$
whenever $a_3 \ne 0$ (`thm:four-block-positivity`). -/
theorem ker_pencilW4_eq_bot (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha₃ : a 3 ≠ 0) : LinearMap.ker (pencilW4 ι huv a) = ⊥ := by
  obtain ⟨S, hS⟩ := (isUnit_pencilW4 ι huv ha₃).exists_left_inv
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  have h := congrArg (fun f : Module.End ℝ (sectorW4 ι u v) ↦ f x) hS
  simpa [LinearMap.mem_ker.mp hx] using h.symm

end FourBlockDeterminantAndPositivity

end Papers.arxiv_2610_26613
