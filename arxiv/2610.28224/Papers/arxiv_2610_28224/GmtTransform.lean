module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.GmtOrthonormal
public import Papers.arxiv_2610_28224.GmtProjectionError
public import Papers.arxiv_2610_28224.GmtSystems
public import Papers.arxiv_2610_28224.GmtTransformCore
public import Papers.arxiv_2610_28224.HardySpecializations
public import Papers.arxiv_2610_28224.ModelSpace
public import Papers.arxiv_2610_28224.NecessaryConditionsCore
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Basis-Free Cholesky GMT Transform and §6 MOR Methods

Formalization of the basis-free Cholesky GMT transformation (`thm:BGMTtransfrom`,
`eq:BGMTtransform`) from Section 5.3 and Section 6 (`ass:IRKAass`, `ass:CDCRKHS`, unitary error
equality, and Remark (d) tail Parseval identity) of *Norm-optimal model order reduction in
reproducing kernel Hilbert spaces* (`arXiv:2610.28224`), publicly re-exporting `GmtTransformCore`
and `GmtProjectionError`.

## Main declarations

- **Basis-free Cholesky GMT transformation (`§5.3`)**: `kerGramMatrix`, `kerGramMatrix_posDef`,
  `exists_choleskyFactor_kerGramMatrix`, `inner_lagrangeGmt_eq_coeff`,
  `bgmtTransform_coeff_eq`.
- **MOR methods & §6 Remark (d) (`§6`)**: `IsC2KernelAssumptions`, `HasDiskBijectionAssumptions`,
  `weakRom_morError_eq`, `morError_eq_sqrt_tail_parseval_romFirst`,
  `diskHardy_morError_tail_parseval_fomFirst_counterexample`.

## Formalization Notes

In Section 6, Remark (d) (`mor_methods.tex:83-91`), the tail Parseval identity is stated for the
FOM-first sequence `\mu = (\lambda_0, ..., \lambda_{n-1}, \tilde\lambda_0, ...)`. That ordering
fails in general because `\hat{G}_r` belongs to the span of the trailing `r` poles rather than
the first `r` GMT basis vectors (`diskHardy_morError_tail_parseval_fomFirst_counterexample`).
Using the ROM-first ordering `\nu = (\tilde\lambda_0, ..., \tilde\lambda_{r-1}, \lambda_0, ...)`
yields the exact tail Parseval identity (`morError_eq_sqrt_tail_parseval_romFirst`).
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Matrix Metric Set Submodule Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section CholeskyBasisFree

/-- Kernel Gram matrix
`\Xi_{k,j} = \xi(\lambda_k, \lambda_j) = \langle \xi_{\lambda_j}, \xi_{\lambda_k} \rangle`
(`thm:BGMTtransfrom`). -/
def kerGramMatrix (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {n : ℕ} (lam : Fin n → ↥Ω) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦ RKHS.scalarKer H (lam k) (lam j)

variable {Ω Ωhat : Set ℂ}
variable {H Hhat : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
variable [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
variable [RKHS ℂ Hhat ↥Ωhat ℂ]

theorem kerGramMatrix_apply {n : ℕ} (lam : Fin n → ↥Ω) (k j : Fin n) :
    kerGramMatrix H Ω lam k j = RKHS.scalarKer H (lam k) (lam j) := rfl

/-- The kernel Gram matrix is positive definite whenever `{ξ_{λ_k}}` is linearly independent
(`thm:BGMTtransfrom`). -/
theorem kerGramMatrix_posDef {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))) :
    (kerGramMatrix H Ω lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, kerGramMatrix_apply, RCLike.star_def]
    exact (scalarKer_conj_symm (H := H) (lam j) (lam i)).symm
  · let v : H := ∑ j : Fin n, star (x j) • RKHS.scalarKer H (lam j)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hx
      ext j
      have hc := Fintype.linearIndependent_iff.mp hli (fun j ↦ star (x j)) hv0 j
      exact star_eq_zero.mp hc
    have hquad : star x ⬝ᵥ (kerGramMatrix H Ω lam *ᵥ x) = ⟪v, v⟫_ℂ := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, kerGramMatrix_apply, v,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg ((starRingEnd ℂ (x i)) * ·)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [RKHS.inner_scalarKer_left, Complex.conj_conj, mul_comm]
    rw [hquad, inner_self_eq_norm_sq_to_K]
    exact pow_pos (Complex.zero_lt_real.mpr (norm_pos_iff.mpr hv_ne)) 2

/-- Existence of a lower-triangular Cholesky factor `L` with positive diagonal satisfying
`L * Lᴴ = \Xi` (`thm:BGMTtransfrom`). -/
theorem exists_choleskyFactor_kerGramMatrix {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ,
      L.IsLowerTriangular ∧ (∀ i : Fin n, (0 : ℂ) < L i i) ∧ L * Lᴴ = kerGramMatrix H Ω lam := by
  obtain ⟨B, hB_tri, hB_pos, hB_eq⟩ :=
    (kerGramMatrix_posDef hli).exists_isUpperTriangular_conjTranspose_mul_self_eq
  refine ⟨Bᴴ, fun i j hij ↦ ?_, fun i ↦ ?_, by simpa using hB_eq⟩
  · have hlt : i < j := hij
    rw [Matrix.conjTranspose_apply, hB_tri hlt, star_zero]
  · obtain ⟨r, hr_pos, hr_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hB_pos i)
    rw [Matrix.conjTranspose_apply, ← hr_eq, RCLike.star_def, RCLike.conj_ofReal]
    exact Complex.zero_lt_real.mpr hr_pos

private lemma isLowerTriangular_eq_one_of_mul_conjTranspose_eq_one {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsLowerTriangular)
    (hQpos : ∀ i : Fin n, (0 : ℂ) < Q i i) (hQorth : Q * Qᴴ = 1) : Q = 1 := by
  let _ : Invertible Q := invertibleOfRightInverse Q Qᴴ hQorth
  have hQinv_tri : Qᴴ.IsLowerTriangular := by
    rw [← Matrix.inv_eq_right_inv hQorth]
    exact Matrix.blockTriangular_inv_of_blockTriangular hQ
  have hQ_upper : Q.IsUpperTriangular := fun i j hji ↦ by
    have h0 : Qᴴ j i = 0 := hQinv_tri hji
    rw [Matrix.conjTranspose_apply, star_eq_zero] at h0
    exact h0
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hQ hij, Matrix.one_apply_ne hij.ne]
  · have hii : Q i i * star (Q i i) = 1 := by
      have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hQorth
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hdiag
      · simpa [Matrix.conjTranspose_apply] using hdiag
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hQ_upper (show k < i from hlt), zero_mul]
        · rw [hQ (show i < k from hgt), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    obtain ⟨r, hr_pos, hr_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hQpos i)
    rw [← hr_eq, RCLike.star_def, RCLike.conj_ofReal] at hii
    have hii_re := congrArg Complex.re hii
    simp at hii_re
    have hr1 : r = 1 := by nlinarith [hr_pos]
    simp [← hr_eq, hr1]
  · rw [hQ_upper (show j < i from hij), Matrix.one_apply_ne hij.ne']

/-- Coefficient extraction formula `c_k = \langle \psi_k, G \rangle_H` in Lean's conjugate-first
inner product convention (`thm:BGMTtransfrom`). -/
theorem inner_lagrangeGmt_eq_coeff {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k)))
    (c : Fin n → ℂ) :
    ∀ k : Fin n, ⟪lagrangeGmt H Ω lam k, ∑ j : Fin n, c j • RKHS.scalarKer H (lam j)⟫_ℂ = c k := by
  intro k
  rw [inner_sum, Finset.sum_eq_single k]
  · simp [inner_smul_right, inner_lagrangeGmt_scalarKer_eq_ite hli k k]
  · intro j _ hjk
    simp [inner_smul_right, inner_lagrangeGmt_scalarKer_eq_ite hli k j, hjk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma gmtFun_lowerTriangular_matrix {n : ℕ} {lam : Fin n → ↥Ω} {fb : ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ,
      R.IsLowerTriangular ∧ (∀ k : Fin n, (0 : ℂ) < R k k) ∧
        (∀ k : Fin n, gmtFun H Ω (extendTuple lam fb) k.1 =
          ∑ j : Fin n, R k j • RKHS.scalarKer H (lam j)) ∧
        R * kerGramMatrix H Ω lam * Rᴴ = 1 := by
  have hlam : Function.Injective lam := fun _ _ h ↦ hli.injective (congrArg _ h)
  let seq := extendTuple lam fb
  have hinp : ∀ k : Fin n, gmtInputVec H Ω seq k.1 = RKHS.scalarKer H (lam k) := fun k ↦ by
    have hocc : gmtOccCount seq k.1 = 0 := by
      refine gmtOccCount_eq_zero_of_lt fun i hik heq ↦ ?_
      dsimp only [seq] at heq
      rw [extendTuple_of_lt _ _ (hik.trans k.2), extendTuple_of_lt _ _ k.2] at heq
      exact hik.ne (Fin.val_eq_of_eq (hlam heq))
    rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc]
    dsimp only [seq]
    rw [extendTuple_of_lt _ _ k.2]
  have hli_seq : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω seq k.1) := by
    simpa [hinp] using hli
  have hrow : ∀ k : Fin n, ∃ row : Fin n → ℂ,
      (∀ j : Fin n, k < j → row j = 0) ∧ (0 : ℂ) < row k ∧
      gmtFun H Ω seq k.1 = ∑ j : Fin n, row j • RKHS.scalarKer H (lam j) := by
    intro k
    have hps_mem : gmtPartialSum H Ω seq k.1 (gmtInputVec H Ω seq k.1) ∈
        Submodule.span ℂ (Set.range fun j : Fin k.1 ↦
          RKHS.scalarKer H (lam ⟨j.1, j.2.trans k.2⟩)) := by
      rw [gmtPartialSum_def]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hj : gmtFun H Ω seq j.1 ∈ (gmtSubspace H Ω seq k.1 : Submodule ℂ H) := by
        rw [← span_gmtFun_eq_gmtSubspace]
        exact Submodule.subset_span ⟨j, rfl⟩
      rw [gmtSubspace_coe] at hj
      have heq : (fun i : Fin k.1 ↦ gmtInputVec H Ω seq i.1) =
          fun i : Fin k.1 ↦ RKHS.scalarKer H (lam ⟨i.1, i.2.trans k.2⟩) :=
        funext fun i ↦ hinp ⟨i.1, i.2.trans k.2⟩
      rwa [heq] at hj
    rw [Submodule.mem_span_range_iff_exists_fun] at hps_mem
    obtain ⟨α, hα⟩ := hps_mem
    let res := gmtInputVec H Ω seq k.1 - gmtPartialSum H Ω seq k.1 (gmtInputVec H Ω seq k.1)
    have hgs_eq : res = gramSchmidt ℂ (gmtInputVec H Ω seq) k.1 :=
      gmtInputVec_sub_gmtPartialSum_eq_gramSchmidt seq k.1
    have hres_ne : res ≠ 0 := by
      rw [hgs_eq]
      exact gramSchmidt_ne_zero_coe k.1
        (hli_seq.comp (fun i : Set.Iic k.1 ↦ ⟨i.1, lt_of_le_of_lt i.2 k.2⟩)
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    let c_k : ℝ := ‖res‖⁻¹
    have hc_pos : 0 < c_k := inv_pos.mpr (norm_pos_iff.mpr hres_ne)
    let row : Fin n → ℂ := fun j ↦
      if hjk : j = k then (c_k : ℂ)
      else if hlt : j.1 < k.1 then -((c_k : ℂ) * α ⟨j.1, hlt⟩)
      else 0
    refine ⟨row, fun j hkj ↦ ?_, ?_, ?_⟩
    · have hne : j ≠ k := ne_of_gt hkj
      have hnlt : ¬ j.1 < k.1 := not_lt.mpr (le_of_lt hkj)
      simp only [row, hne, hnlt, ↓reduceDIte]
    · simp only [row, ↓reduceDIte]
      exact Complex.zero_lt_real.mpr hc_pos
    · rw [gmtFun_eq_recursive]
      have hsub : res = RKHS.scalarKer H (lam k) -
          ∑ i : Fin k.1, α i • RKHS.scalarKer H (lam ⟨i.1, i.2.trans k.2⟩) := by
        dsimp only [res]
        rw [← hα, hinp k]
      have hck_eq : ((‖gmtInputVec H Ω seq k.1 -
          gmtPartialSum H Ω seq k.1 (gmtInputVec H Ω seq k.1)‖ : ℂ)⁻¹) •
          (gmtInputVec H Ω seq k.1 -
            gmtPartialSum H Ω seq k.1 (gmtInputVec H Ω seq k.1)) = (c_k : ℂ) • res := by
        rw [← Complex.ofReal_inv]
      rw [hck_eq, hsub, smul_sub, Finset.smul_sum]
      simp_rw [smul_smul]
      have hsum_split : ∑ j : Fin n, row j • RKHS.scalarKer H (lam j) =
          (c_k : ℂ) • RKHS.scalarKer H (lam k) -
            ∑ i : Fin k.1, ((c_k : ℂ) * α i) • RKHS.scalarKer H (lam ⟨i.1, i.2.trans k.2⟩) := by
        have hrow_eq : ∀ j : Fin n,
            row j • RKHS.scalarKer H (lam j) =
              (if j = k then (c_k : ℂ) • RKHS.scalarKer H (lam j) else 0) -
              (if hlt : j.1 < k.1 then ((c_k : ℂ) * α ⟨j.1, hlt⟩) • RKHS.scalarKer H (lam j)
                else 0) := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk
            simp [row]
          · by_cases hlt : j.1 < k.1
            · have hlt' : j < k := hlt
              simp [row, hjk, hlt, hlt']
            · have hnlt' : ¬ j < k := hlt
              simp [row, hjk, hlt, hnlt']
        simp_rw [hrow_eq, Finset.sum_sub_distrib]
        congr 1
        · simp
        · have hsub_s : (Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)) ⊆ Finset.univ :=
            Finset.filter_subset _ _
          rw [← Finset.sum_subset hsub_s fun j _ hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [hj]]
          symm
          refine Finset.sum_bij (fun (i : Fin k.1) _ ↦ (⟨i.1, i.2.trans k.2⟩ : Fin n))
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
            (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun i _ ↦ ?_
          simp only [i.2, ↓reduceDIte]
      rw [hsum_split]
  choose R hR_upper hR_pos hR_eq using hrow
  let Rmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of R
  have hR_tri : Rmat.IsLowerTriangular := fun i j hij ↦ hR_upper i j hij
  refine ⟨Rmat, hR_tri, hR_pos, hR_eq, ?_⟩
  ext i j
  have hinner : ⟪gmtFun H Ω seq j.1, gmtFun H Ω seq i.1⟫_ℂ =
      (Rmat * kerGramMatrix H Ω lam * Rmatᴴ) i j := by
    rw [hR_eq j, hR_eq i, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RKHS.inner_scalarKer_left]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change starRingEnd ℂ (R j a) * (R i b * kerGramMatrix H Ω lam b a) =
      Rmat i b * kerGramMatrix H Ω lam b a * star (Rmat j a)
    rw [RCLike.star_def]
    dsimp only [Rmat, Matrix.of_apply]
    ring
  rw [← hinner, gmtFun_inner_eq_ite hli_seq j.2 i.2, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
    simp [hij, hij']

private lemma matrix_mul_pos {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA_tri : A.IsLowerTriangular) (hB_tri : B.IsLowerTriangular)
    (hA_pos : ∀ i : Fin n, (0 : ℂ) < A i i) (hB_pos : ∀ i : Fin n, (0 : ℂ) < B i i)
    (i : Fin n) : (0 : ℂ) < (A * B) i i := by
  rw [Matrix.mul_apply_diag_of_isLowerTriangular hA_tri hB_tri i]
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hA_pos i)
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hB_pos i)
  rw [← hr₁_eq, ← hr₂_eq]
  exact mul_pos (Complex.zero_lt_real.mpr hr₁) (Complex.zero_lt_real.mpr hr₂)

/-- Basis-free Cholesky GMT transformation (`thm:BGMTtransfrom`, `eq:BGMTtransform`):
if `\Xi = L Lᴴ` and `\hat{\Xi} = \hat{L} \hat{L}ᴴ` are lower-triangular Cholesky factorizations
of the Gram matrices with positive diagonals and `G = \sum_k c_k \xi_{\lambda_k}`, then
`F_{V_n}[G] = \sum_k \hat{c}_k \hat{\xi}_{\hat\lambda_k}` with
`\hat{c} = \hat{L}^{-\top} L^\top c`. -/
theorem bgmtTransform_coeff_eq {n : ℕ} {lam : Fin n → ↥Ω} {lamHat : Fin n → ↥Ωhat}
    {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k)))
    (hliHat : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer Hhat (lamHat k)))
    {L Lhat : Matrix (Fin n) (Fin n) ℂ}
    (hL_tri : L.IsLowerTriangular) (hL_pos : ∀ i : Fin n, (0 : ℂ) < L i i)
    (hL_eq : L * Lᴴ = kerGramMatrix H Ω lam)
    (hLhat_tri : Lhat.IsLowerTriangular) (hLhat_pos : ∀ i : Fin n, (0 : ℂ) < Lhat i i)
    (hLhat_eq : Lhat * Lhatᴴ = kerGramMatrix Hhat Ωhat lamHat)
    (c : Fin n → ℂ) :
    let G : H := ∑ k : Fin n, c k • RKHS.scalarKer H (lam k)
    let hlam : Function.Injective lam := fun _ _ h ↦ hli.injective (congrArg _ h)
    let hlamHat : Function.Injective lamHat := fun _ _ h ↦ hliHat.injective (congrArg _ h)
    let hli_seq : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω (extendTuple lam fb) k) := by
      have heq : (fun k : Fin n ↦ gmtInputVec H Ω (extendTuple lam fb) k) =
          fun k : Fin n ↦ RKHS.scalarKer H (lam k) := funext fun k ↦ by
        have hocc : gmtOccCount (extendTuple lam fb) k.1 = 0 :=
          gmtOccCount_eq_zero_of_lt fun i hik heq ↦ by
            rw [extendTuple_of_lt _ _ (hik.trans k.2), extendTuple_of_lt _ _ k.2] at heq
            exact hik.ne (Fin.val_eq_of_eq (hlam heq))
        rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc, extendTuple_of_lt _ _ k.2]
      rwa [heq]
    let hliHat_seq : LinearIndependent ℂ (fun k : Fin n ↦
        gmtInputVec Hhat Ωhat (extendTuple lamHat fbHat) k) := by
      have heq : (fun k : Fin n ↦ gmtInputVec Hhat Ωhat (extendTuple lamHat fbHat) k) =
          fun k : Fin n ↦ RKHS.scalarKer Hhat (lamHat k) := funext fun k ↦ by
        have hocc : gmtOccCount (extendTuple lamHat fbHat) k.1 = 0 :=
          gmtOccCount_eq_zero_of_lt fun i hik heq ↦ by
            rw [extendTuple_of_lt _ _ (hik.trans k.2), extendTuple_of_lt _ _ k.2] at heq
            exact hik.ne (Fin.val_eq_of_eq (hlamHat heq))
        rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc, extendTuple_of_lt _ _ k.2]
      rwa [heq]
    let hG_mem : G ∈ (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) := by
      rw [gmtSubspace_coe]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (by
        have hocc : gmtOccCount (extendTuple lam fb) k.1 = 0 :=
          gmtOccCount_eq_zero_of_lt fun i hik heq ↦ by
            rw [extendTuple_of_lt _ _ (hik.trans k.2), extendTuple_of_lt _ _ k.2] at heq
            exact hik.ne (Fin.val_eq_of_eq (hlam heq))
        have hkv : RKHS.scalarKer H (lam k) = gmtInputVec H Ω (extendTuple lam fb) k.1 := by
          rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc, extendTuple_of_lt _ _ k.2]
        rw [hkv]
        exact Submodule.subset_span ⟨k, rfl⟩)
    let chat := (Lhat⁻¹)ᵀ *ᵥ (Lᵀ *ᵥ c)
    (∀ k : Fin n, c k = ⟪lagrangeGmt H Ω lam k, G⟫_ℂ) ∧
      ((gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
          hli_seq hliHat_seq ⟨G, hG_mem⟩ :
          (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat)) : Hhat) =
        ∑ k : Fin n, chat k • RKHS.scalarKer Hhat (lamHat k) := by
  intro G hlam hlamHat hli_seq hliHat_seq hG_mem chat
  refine ⟨fun k ↦ (inner_lagrangeGmt_eq_coeff hli c k).symm, ?_⟩
  obtain ⟨R, hR_tri, hR_pos, hR_eq, hR_orth⟩ :=
    gmtFun_lowerTriangular_matrix (fb := fb) hli
  obtain ⟨Rhat, hRhat_tri, hRhat_pos, hRhat_eq, hRhat_orth⟩ :=
    gmtFun_lowerTriangular_matrix (fb := fbHat) hliHat
  have hRL_orth : (R * L) * (R * L)ᴴ = 1 := by
    calc (R * L) * (R * L)ᴴ = R * (L * Lᴴ) * Rᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = R * kerGramMatrix H Ω lam * Rᴴ := by rw [hL_eq]
      _ = 1 := hR_orth
  have hRL : R * L = 1 := isLowerTriangular_eq_one_of_mul_conjTranspose_eq_one
    (hR_tri.mul hL_tri) (matrix_mul_pos hR_tri hL_tri hR_pos hL_pos) hRL_orth
  have hRLhat_orth : (Rhat * Lhat) * (Rhat * Lhat)ᴴ = 1 := by
    calc (Rhat * Lhat) * (Rhat * Lhat)ᴴ = Rhat * (Lhat * Lhatᴴ) * Rhatᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Rhat * kerGramMatrix Hhat Ωhat lamHat * Rhatᴴ := by rw [hLhat_eq]
      _ = 1 := hRhat_orth
  have hRLhat : Rhat * Lhat = 1 := isLowerTriangular_eq_one_of_mul_conjTranspose_eq_one
    (hRhat_tri.mul hLhat_tri) (matrix_mul_pos hRhat_tri hLhat_tri hRhat_pos hLhat_pos) hRLhat_orth
  let _ : Invertible Lhat := invertibleOfLeftInverse Lhat Rhat hRLhat
  have hLhat_inv : Lhat⁻¹ = Rhat := Matrix.inv_eq_left_inv hRLhat
  have hRL_conj : R.map star * L.map star = 1 := by
    have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.map (starRingEnd ℂ)) hRL
    rw [Matrix.map_mul, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)] at hmap
    simpa [RCLike.star_def] using hmap
  have hXi_T : (kerGramMatrix H Ω lam)ᵀ = L.map star * Lᵀ := by
    rw [← hL_eq, Matrix.transpose_mul]
    congr 1
  have hcoeff : ∀ k : Fin n,
      ⟪gmtFun H Ω (extendTuple lam fb) k, G⟫_ℂ = (Lᵀ *ᵥ c) k := fun k ↦ by
    have hLmul : R.map star * (kerGramMatrix H Ω lam)ᵀ = Lᵀ := by
      rw [hXi_T, ← Matrix.mul_assoc, hRL_conj, Matrix.one_mul]
    rw [hR_eq k, sum_inner]
    simp_rw [G, inner_sum, inner_smul_left, inner_smul_right, RKHS.inner_scalarKer_left]
    have hmat : ((R.map star * (kerGramMatrix H Ω lam)ᵀ) *ᵥ c) k = (Lᵀ *ᵥ c) k := by
      rw [hLmul]
    rw [← hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
      Matrix.transpose_apply, kerGramMatrix_apply, RCLike.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [gmtTransform_apply_eq_sum hli_seq hliHat_seq ⟨G, hG_mem⟩]
  simp_rw [hcoeff, hRhat_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [chat, hLhat_inv, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end CholeskyBasisFree

section MorMethodsSec6

/-- `C^2` antiholomorphic kernel regularity assumption (`ass:IRKAass`, `mor_methods.tex:8-10`). -/
structure IsC2KernelAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] : Prop where
  /-- Domain `Ω ⊆ ℂ` is open. -/
  isOpen : IsOpen Ω
  /-- Kernel slice map `λ ↦ ξ_λ` is `C^2` on `Ω`. -/
  contDiff : ContDiffOn ℝ 2 (kernelSliceExt H Ω) Ω
  /-- Kernel slice map `λ ↦ ξ_λ` is antiholomorphic on `Ω`. -/
  antiholomorphic : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0

/-- Joint `C^2` regularity of the reproducing kernel `(z, w) ↦ ξ(w, z) = ⟪ξ_z, ξ_w⟫` on `Ω × Ω`
implied by `IsC2KernelAssumptions`. -/
theorem IsC2KernelAssumptions.contDiffOn_kernelProd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set ℂ} [RKHS ℂ H ↥Ω ℂ]
    (h : IsC2KernelAssumptions H Ω) :
    ContDiffOn ℝ 2 (fun p : ℂ × ℂ ↦ ⟪kernelSliceExt H Ω p.1, kernelSliceExt H Ω p.2⟫_ℂ)
      (Ω ×ˢ Ω) :=
  (h.contDiff.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).contDiffOn
      (fun p (hp : p ∈ Ω ×ˢ Ω) ↦ hp.1)).inner ℂ
    (h.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ)).contDiffOn
      (fun p (hp : p ∈ Ω ×ˢ Ω) ↦ hp.2))

/-- Existence of a bijection between `Ω` and the open unit disk `𝔻` (`ass:CDCRKHS`,
`mor_methods.tex:41-44`). -/
structure HasDiskBijectionAssumptions (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] : Prop where
  /-- A bijection `γ : Ω ≃ 𝔻`. -/
  exists_bijection : Nonempty (↥Ω ≃ ↥(Metric.ball (0 : ℂ) 1))

variable {Ω Ωhat : Set ℂ}
variable {H Hhat : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
variable [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
variable [RKHS ℂ Hhat ↥Ωhat ℂ]

theorem diskHardy_isC2KernelAssumptions :
    IsC2KernelAssumptions DiskHardy (Metric.ball (0 : ℂ) 1) :=
  ⟨isOpen_ball, DiskHardy.contDiffOn_kernelSliceExt.of_le le_top,
    DiskHardy.wirtingerDeriv_kernelSliceExt_eq_zero⟩

theorem diskHardy_hasDiskBijectionAssumptions :
    HasDiskBijectionAssumptions DiskHardy (Metric.ball (0 : ℂ) 1) :=
  ⟨⟨Equiv.refl _⟩⟩

/-- Unitary error equality for the GMT-based MOR method (`mor_methods.tex:64`):
`morError G weakRom = morError Ghat Ghat_r` whenever `G ∈ V_n^λ`, `Ghat = F_{V_n}[G]`, and
`Ghat_r ∈ V̂_r^{lamtildeHat}`. -/
theorem weakRom_morError_eq {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    {G : H} (hG_n : G ∈ (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H))
    {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ∨
      Ghat_r ∈ (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let hli_n := linearIndependent_extendTuple_of_concat hli_nr
    let hliHat_n := linearIndependent_extendTuple_of_concat hliHat_nr
    let Ghat : Hhat :=
      (gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
        hli_n hliHat_n ⟨G, hG_n⟩ : Hhat)
    let hGhat_r_nr : Ghat_r ∈ (gmtSubspace Hhat Ωhat
        (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat) :=
      hGhat_r.elim
        (fun h ↦ gmtSubspace_extendTuple_le_concatTuple_left lamHat lamtildeHat fbHat fbHat h)
        (fun h ↦ gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat h)
    morError G (weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hGhat_r_nr) =
      morError Ghat Ghat_r := by
  intro hli_n hliHat_n Ghat hGhat_r_nr
  let Tnr := gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
    (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr
  let hG_nr := gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb hG_n
  have hTG : (Tnr ⟨G, hG_nr⟩ : Hhat) = Ghat :=
    gmtTransform_concat_eq (fb := fb) (fb' := fb) (fbH := fbHat) (fbH' := fbHat)
      hli_nr hliHat_nr hG_n
  have hTr : (Tnr (Tnr.symm ⟨Ghat_r, hGhat_r_nr⟩) : Hhat) = Ghat_r :=
    congrArg Subtype.val (Tnr.apply_symm_apply ⟨Ghat_r, hGhat_r_nr⟩)
  rw [morError_def, morError_def]
  change ‖(⟨G, hG_nr⟩ - Tnr.symm ⟨Ghat_r, hGhat_r_nr⟩ :
    (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H))‖ = _
  rw [← Tnr.norm_map, map_sub]
  change ‖(Tnr ⟨G, hG_nr⟩ : Hhat) - (Tnr (Tnr.symm ⟨Ghat_r, hGhat_r_nr⟩) : Hhat)‖ = _
  rw [hTG, hTr]

/-- Valid ROM-first tail Parseval identity for §6 Remark (d) (`mor_methods.tex:83-91`):
under the ROM-first ordering `ν = concatTuple lamtilde lam` (placing the `r` ROM centers before
the `n` FOM centers), the projection error `‖Ghat - P_{V̂_r}[Ghat]‖` (and hence `morError G Gweak`)
equals `√(∑_{k=r}^{r+n-1} ‖⟪φ̂_k^{νHat}, Ghat⟫‖^2)`. -/
theorem morError_eq_sqrt_tail_parseval_romFirst {n r : ℕ}
    {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hliHat_rn : LinearIndependent ℂ (fun k : Fin (r + n) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamtildeHat lamHat fbHat) k))
    {G : H} (hG_n : G ∈ (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)) :
    let hli_n := linearIndependent_extendTuple_of_concat hli_nr
    let hliHat_n := linearIndependent_extendTuple_of_concat hliHat_nr
    let Ghat : Hhat :=
      (gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
        hli_n hliHat_n ⟨G, hG_n⟩ : Hhat)
    let VrHat := (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)
    let _ : CompleteSpace VrHat :=
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r).isClosed.completeSpace_coe
    let Ghat_r : Hhat := (VrHat.starProjection Ghat : Hhat)
    let hGhat_r_nr : Ghat_r ∈ (gmtSubspace Hhat Ωhat
        (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat) :=
      gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat
        (Submodule.starProjection_apply_mem VrHat Ghat)
    let Gweak := weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hGhat_r_nr
    let νHat := concatTuple lamtildeHat lamHat fbHat
    morError G Gweak =
      Real.sqrt (∑ k ∈ Finset.Ico r (r + n), ‖⟪gmtFun Hhat Ωhat νHat k, Ghat⟫_ℂ‖ ^ 2) := by
  intro hli_n hliHat_n Ghat VrHat _ Ghat_r hGhat_r_nr Gweak νHat
  have hGhat_n : Ghat ∈ (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) :=
    (gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
      hli_n hliHat_n ⟨G, hG_n⟩).2
  have hGhat_rn : Ghat ∈ (gmtSubspace Hhat Ωhat νHat (r + n) : Submodule ℂ Hhat) :=
    gmtSubspace_extendTuple_le_concatTuple_right lamtildeHat lamHat fbHat fbHat hGhat_n
  have hGhat_full : Ghat = ∑ k : Fin (r + n),
      ⟪gmtFun Hhat Ωhat νHat k, Ghat⟫_ℂ • gmtFun Hhat Ωhat νHat k := by
    have hproj := gmtPartialSum_eq_starProjection hliHat_rn le_rfl Ghat
    rw [Submodule.starProjection_eq_self_iff.mpr hGhat_rn, gmtPartialSum_def] at hproj
    exact hproj.symm
  have hGhat_r_eq : Ghat_r = ∑ j : Fin r,
      ⟪gmtFun Hhat Ωhat νHat j, Ghat⟫_ℂ • gmtFun Hhat Ωhat νHat j := by
    let S : Hhat := ∑ j : Fin r, ⟪gmtFun Hhat Ωhat νHat j, Ghat⟫_ℂ • gmtFun Hhat Ωhat νHat j
    have hVr_eq : VrHat = (gmtSubspace Hhat Ωhat νHat r : Submodule ℂ Hhat) :=
      congrArg ClosedSubmodule.toSubmodule
        (gmtSubspace_congr_le (n := r) (m := r) le_rfl
          (fun j hj ↦ extendTuple_eq_concatTuple_of_lt lamtildeHat lamHat fbHat fbHat hj))
    have hS_mem : S ∈ VrHat := by
      rw [hVr_eq, ← span_gmtFun_eq_gmtSubspace]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hS_orth : Ghat - S ∈ VrHatᗮ := by
      rw [hVr_eq, ← span_gmtFun_eq_gmtSubspace, Submodule.mem_orthogonal]
      intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_left, inner_sub_right]
      have hS_inner : ⟪gmtFun Hhat Ωhat νHat j, S⟫_ℂ = ⟪gmtFun Hhat Ωhat νHat j, Ghat⟫_ℂ := by
        dsimp only [S]
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [inner_smul_right, gmtFun_inner_eq_ite hliHat_rn (by omega) (by omega)]
          simp
        · intro k _ hkj
          have hjk : j.1 ≠ k.1 := fun h ↦ hkj (Fin.ext h.symm)
          rw [inner_smul_right, gmtFun_inner_eq_ite hliHat_rn (by omega) (by omega)]
          simp [hjk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hS_inner, sub_self, mul_zero]
    exact Submodule.eq_starProjection_of_mem_orthogonal hS_mem hS_orth
  have hdiff : Ghat - Ghat_r = ∑ k : Fin n,
      ⟪gmtFun Hhat Ωhat νHat (r + k.1), Ghat⟫_ℂ • gmtFun Hhat Ωhat νHat (r + k.1) := by
    conv_lhs => rw [hGhat_full, hGhat_r_eq, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, add_sub_cancel_left]
  have hnorm_sq : ‖Ghat - Ghat_r‖ ^ 2 =
      ∑ k ∈ Finset.Ico r (r + n), ‖⟪gmtFun Hhat Ωhat νHat k, Ghat⟫_ℂ‖ ^ 2 := by
    have hon : Orthonormal ℂ (fun k : Fin n ↦ gmtFun Hhat Ωhat νHat (r + k.1)) :=
      (gmtFun_orthonormal hliHat_rn).comp (fun k : Fin n ↦ ⟨r + k.1, by omega⟩)
        fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)
    rw [hdiff]
    have hre : ‖∑ k : Fin n,
        ⟪gmtFun Hhat Ωhat νHat (r + k.1), Ghat⟫_ℂ • gmtFun Hhat Ωhat νHat (r + k.1)‖ ^ 2 =
        (⟪∑ k : Fin n, ⟪gmtFun Hhat Ωhat νHat (r + k.1), Ghat⟫_ℂ •
            gmtFun Hhat Ωhat νHat (r + k.1),
          ∑ k : Fin n, ⟪gmtFun Hhat Ωhat νHat (r + k.1), Ghat⟫_ℂ •
            gmtFun Hhat Ωhat νHat (r + k.1)⟫_ℂ).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
    rw [hre, sum_inner]
    have hdiag : ∀ k : Fin n,
        ⟪⟪gmtFun Hhat Ωhat νHat (r + k.1), Ghat⟫_ℂ • gmtFun Hhat Ωhat νHat (r + k.1),
          ∑ j : Fin n, ⟪gmtFun Hhat Ωhat νHat (r + j.1), Ghat⟫_ℂ •
            gmtFun Hhat Ωhat νHat (r + j.1)⟫_ℂ =
          ((‖⟪gmtFun Hhat Ωhat νHat (r + k.1), Ghat⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hon.1 k]
        push_cast
        rw [one_pow, mul_one, mul_comm, Complex.mul_conj']
      · intro j _ hjk
        rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hon k j).trans
          (ite_eq_right hjk.symm), mul_zero, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hdiag, Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_bij (fun (k : Fin n) _ ↦ r + k.1)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right r k.1, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel h))
      (fun m hm ↦ ⟨⟨m - r, by rw [Finset.mem_Ico] at hm; omega⟩, Finset.mem_univ _,
        by dsimp only; rw [Finset.mem_Ico] at hm; omega⟩)
      fun k _ ↦ rfl
  rw [weakRom_morError_eq hli_nr hliHat_nr hG_n (Or.inr (Submodule.starProjection_apply_mem _ _)),
    morError_def, ← Real.sqrt_sq (norm_nonneg (Ghat - Ghat_r)), hnorm_sq]

/-- Counterexample refuting the FOM-first tail Parseval identity in §6 Remark (d)
(`mor_methods.tex:83-91`): in `H = Hhat = DiskHardy` (`γ = id`) with `n = 2`, `r = 1`,
`lam = ![0, 1/2]`, `lamtilde = ![1/4]`, and `G = Ghat = szegoKer 0` (`= φ̂_0^μ`), the FOM-first tail
sum `∑_{k=1}^2 |⟪φ̂_k^μ, Ĝ⟫|^2` vanishes identically whereas `morError G Gweak = 1/4 > 0`. -/
theorem diskHardy_morError_tail_parseval_fomFirst_counterexample :
    ∃ (lam : Fin 2 → ↥(Metric.ball (0 : ℂ) 1))
      (lamtilde : Fin 1 → ↥(Metric.ball (0 : ℂ) 1))
      (fb : ↥(Metric.ball (0 : ℂ) 1))
      (hli_nr : LinearIndependent ℂ (fun k : Fin 3 ↦
        gmtInputVec DiskHardy (Metric.ball 0 1) (concatTuple lam lamtilde fb) k))
      (G : DiskHardy)
      (hG_n : G ∈ (gmtSubspace DiskHardy (Metric.ball 0 1) (extendTuple lam fb) 2 :
        Submodule ℂ DiskHardy))
      (Ghat_r : DiskHardy)
      (hGhat_r_nr : Ghat_r ∈ (gmtSubspace DiskHardy (Metric.ball 0 1)
        (concatTuple lam lamtilde fb) 3 : Submodule ℂ DiskHardy)),
      let hli_n := linearIndependent_extendTuple_of_concat (r := 1) hli_nr
      let Ghat : DiskHardy :=
        (gmtTransform DiskHardy DiskHardy (Metric.ball 0 1) (Metric.ball 0 1)
          (extendTuple lam fb) (extendTuple lam fb) 2 hli_n hli_n ⟨G, hG_n⟩ : DiskHardy)
      let Vr := (gmtSubspace DiskHardy (Metric.ball 0 1) (extendTuple lamtilde fb) 1 :
        Submodule ℂ DiskHardy)
      let _ : CompleteSpace Vr := (gmtSubspace DiskHardy (Metric.ball 0 1)
        (extendTuple lamtilde fb) 1).isClosed.completeSpace_coe
      Ghat_r = (Vr.starProjection Ghat : DiskHardy) ∧
      morError G (weakRom lam lamtilde lam lamtilde fb fb hli_nr hli_nr hGhat_r_nr) ≠
        Real.sqrt (∑ k ∈ Finset.Ico 1 3,
          ‖⟪gmtFun DiskHardy (Metric.ball 0 1) (concatTuple lam lamtilde fb) k,
            Ghat⟫_ℂ‖ ^ 2) := by
  let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
  let lam : Fin 2 → ↥Ω :=
    ![⟨(0 : ℂ), by simp [Ω]⟩, ⟨(1 / 2 : ℂ), by dsimp [Ω]; rw [mem_ball_zero_iff]; norm_num⟩]
  let lamtilde : Fin 1 → ↥Ω :=
    ![⟨(1 / 4 : ℂ), by dsimp [Ω]; rw [mem_ball_zero_iff]; norm_num⟩]
  let fb : ↥Ω := ⟨(0 : ℂ), by simp [Ω]⟩
  let μ := concatTuple lam lamtilde fb
  have hμ0 : (μ 0 : ℂ) = 0 := by
    dsimp only [μ]
    rw [concatTuple_of_lt _ _ _ (by omega)]
    rfl
  have hμ1 : (μ 1 : ℂ) = 1 / 2 := by
    dsimp only [μ]
    rw [concatTuple_of_lt _ _ _ (by omega)]
    rfl
  have hμ2 : (μ 2 : ℂ) = 1 / 4 := by
    dsimp only [μ]
    rw [concatTuple_of_ge_lt _ _ _ (by omega) (by omega)]
    rfl
  have hμ_inj : Function.Injective fun k : Fin 3 ↦ μ k := by
    intro i j hij
    have hval : (μ i.1 : ℂ) = (μ j.1 : ℂ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [hμ0, hμ1, hμ2] at hval <;>
      first | rfl | (exfalso; norm_num at hval)
  have hli_nr : LinearIndependent ℂ (fun k : Fin 3 ↦ gmtInputVec DiskHardy Ω μ k) := by
    have heq : (fun k : Fin 3 ↦ gmtInputVec DiskHardy Ω μ k) =
        fun k : Fin 3 ↦ szegoKer (μ k) := funext fun k ↦ by
      have hocc : gmtOccCount μ k.1 = 0 := gmtOccCount_eq_zero_of_lt fun i hik heq ↦
        hik.ne (Fin.val_eq_of_eq (hμ_inj (show μ (⟨i, hik.trans k.2⟩ : Fin 3).1 = μ k.1 from heq)))
      rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc, scalarKer_diskHardy_eq]
    rw [heq]
    exact szegoKer_linearIndependent hμ_inj
  let hli_n := linearIndependent_extendTuple_of_concat (r := 1) (fb := fb) hli_nr
  let G : DiskHardy := szegoKer (lam 0)
  have hphi0_lam : gmtFun DiskHardy Ω (extendTuple lam fb) 0 = G := by
    have hocc : gmtOccCount (extendTuple lam fb) 0 = 0 := gmtOccCount_zero _
    have hinp0 : gmtInputVec DiskHardy Ω (extendTuple lam fb) 0 = G := by
      rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc, extendTuple_of_lt _ _ (by omega),
        scalarKer_diskHardy_eq]
      rfl
    have hgs0 : gramSchmidt ℂ (gmtInputVec DiskHardy Ω (extendTuple lam fb)) 0 = G := by
      rw [gramSchmidt_def]
      simp [hinp0]
    rw [gmtFun_def, gramSchmidtNormed, hgs0]
    have hnorm : ‖G‖ = 1 := by simpa [G, lam] using norm_szegoKer_zero
    simp [hnorm]
  have hphi0_mu : gmtFun DiskHardy Ω μ 0 = G := by
    rw [← gmtFun_congr_le (fun j hj ↦ extendTuple_eq_concatTuple_of_lt lam lamtilde fb fb hj)
      (by omega : 0 < 2)]
    exact hphi0_lam
  have hG_n : G ∈ (gmtSubspace DiskHardy Ω (extendTuple lam fb) 2 : Submodule ℂ DiskHardy) := by
    rw [← span_gmtFun_eq_gmtSubspace, ← hphi0_lam]
    exact Submodule.subset_span ⟨0, rfl⟩
  let Ghat : DiskHardy :=
    (gmtTransform DiskHardy DiskHardy Ω Ω (extendTuple lam fb) (extendTuple lam fb) 2
      hli_n hli_n ⟨G, hG_n⟩ : DiskHardy)
  have hGhat_eq : Ghat = G := by
    dsimp only [Ghat]
    have hsub : (⟨G, hG_n⟩ :
        (gmtSubspace DiskHardy Ω (extendTuple lam fb) 2 : Submodule ℂ DiskHardy)) =
        ⟨gmtFun DiskHardy Ω (extendTuple lam fb) (0 : Fin 2).1, by
          rw [Fin.val_zero, hphi0_lam]; exact hG_n⟩ := by
      ext1; exact hphi0_lam.symm
    rw [hsub, gmtTransform_apply_gmtFun, Fin.val_zero, hphi0_lam]
  let Vr := (gmtSubspace DiskHardy Ω (extendTuple lamtilde fb) 1 : Submodule ℂ DiskHardy)
  let _ : CompleteSpace Vr :=
    (gmtSubspace DiskHardy Ω (extendTuple lamtilde fb) 1).isClosed.completeSpace_coe
  let Ghat_r : DiskHardy := (Vr.starProjection Ghat : DiskHardy)
  have hGhat_r_nr : Ghat_r ∈ (gmtSubspace DiskHardy Ω μ 3 : Submodule ℂ DiskHardy) :=
    gmtSubspace_extendTuple_le_concatTuple_right lam lamtilde fb fb
      (Submodule.starProjection_apply_mem Vr Ghat)
  refine ⟨lam, lamtilde, fb, hli_nr, G, hG_n, Ghat_r, hGhat_r_nr, rfl, fun heq ↦ ?_⟩
  have htail : ∑ k ∈ Finset.Ico 1 3, ‖⟪gmtFun DiskHardy Ω μ k, Ghat⟫_ℂ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hkne : k ≠ 0 := by omega
    rw [hGhat_eq, ← hphi0_mu, gmtFun_inner_eq_ite hli_nr (by omega) (by omega)]
    simp [hkne]
  rw [htail, Real.sqrt_zero,
    weakRom_morError_eq hli_nr hli_nr hG_n (Or.inr (Submodule.starProjection_apply_mem Vr Ghat)),
    morError_def, norm_eq_zero, sub_eq_zero] at heq
  have hGeq : G = (Vr.starProjection Ghat : DiskHardy) := by
    change Ghat = (Vr.starProjection Ghat : DiskHardy) at heq
    conv at heq => lhs; rw [hGhat_eq]
    exact heq
  have hmem_Vr : G ∈ Vr := hGeq ▸ Submodule.starProjection_apply_mem Vr Ghat
  have hVr_eq : Vr = Submodule.span ℂ {szegoKer (lamtilde 0)} := by
    dsimp only [Vr]
    rw [gmtSubspace_coe]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      change gmtInputVec DiskHardy Ω (extendTuple lamtilde fb) 0 = szegoKer (lamtilde 0)
      rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero (gmtOccCount_zero _),
        extendTuple_of_lt _ _ zero_lt_one, scalarKer_diskHardy_eq]
      rfl
    · rintro rfl
      refine ⟨0, ?_⟩
      rw [Fin.val_zero, gmtInputVec_eq_scalarKer_of_occCount_eq_zero (gmtOccCount_zero _),
        extendTuple_of_lt _ _ zero_lt_one, scalarKer_diskHardy_eq]
      rfl
  rw [hVr_eq, Submodule.mem_span_singleton] at hmem_Vr
  obtain ⟨c, hc⟩ := hmem_Vr
  have hzero : szegoKer (lamtilde 0) = gmtInputVec DiskHardy Ω μ 2 := by
    have hocc2 : gmtOccCount μ 2 = 0 := gmtOccCount_eq_zero_of_lt fun i hik h2 ↦
      hik.ne (Fin.val_eq_of_eq (hμ_inj (show μ (⟨i, by omega⟩ : Fin 3).1 =
        μ (⟨2, by omega⟩ : Fin 3).1 from h2)))
    rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc2]
    dsimp only [μ]
    rw [concatTuple_of_ge_lt _ _ _ (by omega) (by omega), scalarKer_diskHardy_eq]
    rfl
  have hzero0 : G = gmtInputVec DiskHardy Ω μ 0 := by
    rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero (gmtOccCount_zero _)]
    dsimp only [μ]
    rw [concatTuple_of_lt _ _ _ (by omega), scalarKer_diskHardy_eq]
    rfl
  have hdep : ∑ k : Fin 3, ![(-1 : ℂ), 0, c] k • gmtInputVec DiskHardy Ω μ k = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      Fin.val_zero, Fin.val_two, zero_smul, add_zero, ← hzero0, ← hzero]
    rw [hc]
    module
  simpa using Fintype.linearIndependent_iff.mp hli_nr ![(-1 : ℂ), 0, c] hdep 0

end MorMethodsSec6

end Papers.arxiv_2610_28224
