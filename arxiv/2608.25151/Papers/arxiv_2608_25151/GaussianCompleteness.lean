module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2608_25151.MajoranaSystem
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Fermionic Covariance Body, Gaussian Completeness, and Quadratic Hamiltonians

This module formalizes the covariance matrix `Γ(ρ)` (Eq. (1), Eq. (S1)), **Proposition 1
(Gaussian completeness)** (`\label{thm:gaussian}`, Supplemental Material §SI), and the exact
spectrum and operator norm of quadratic Majorana Hamiltonians (Eq. (S16)–(S18) and Eq. (S34)) from
Stuart Hadfield, *"No Free Compression in Quantum Relaxations for Optimization"*
(`arXiv:2608.25151`).

## Main definitions

* `covarianceMatrix`: real antisymmetric covariance matrix `Γ_{ab}(ρ) = i Tr(ρ γ_a γ_b)`.
* `canonicalGaussianState`, `IsFermionicGaussian`: mixed fermionic Gaussian states (Eq. (S4)).
* `quadObservable`, `quadHamiltonian`: Hermitian quadratic Majorana observables and Hamiltonians.

## Main results

* `covarianceMatrix_mem_covarianceBody`: `Γ(ρ) ∈ K_n` for every density matrix.
* `exists_fermionicGaussian_covarianceMatrix_eq`: every `Γ ∈ K_n` is achieved by a Gaussian state.
* `gaussian_completeness`, `gaussian_quadExpectation_image_eq`: Proposition 1.
* `quadHamiltonian_spectrum_eq`, `l2_opNorm_quadHamiltonian_eq_sum`: Eq. (S18) & Eq. (S34).
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Fermionic covariance matrix and Gaussian completeness (Proposition 1) -/

/-- For a density matrix $\rho$ and a Hermitian matrix $A$, $\mathrm{Tr}(\rho A)$ is real. -/
theorem trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {ρ A : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    (ρ * A).trace.im = 0 := by
  have hstar : star (ρ * A).trace = (ρ * A).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hρ.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hstar

/-- For a density matrix $\rho$ and a Hermitian binary observable $A$ ($A^2 = I$),
$|\mathrm{Tr}(\rho A)| \le 1$. -/
theorem abs_re_trace_mul_le_one_of_binary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    |(ρ * A).trace.re| ≤ 1 := by
  have hpos_add : (1 + A).PosSemidef := by
    have h2 : ((2 : ℝ) • (1 + A)).PosSemidef := by
      have heq : (2 : ℝ) • (1 + A) = (1 + A)ᴴ * (1 + A) := by
        rw [conjTranspose_add, conjTranspose_one, hA.eq, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
        ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 + A)
    have hinv : (2⁻¹ : ℝ) • ((2 : ℝ) • (1 + A)) = 1 + A := by rw [smul_smul]; norm_num
    rw [← hinv]
    exact h2.smul (by norm_num)
  have hpos_sub : (1 - A).PosSemidef := by
    have h2 : ((2 : ℝ) • (1 - A)).PosSemidef := by
      have heq : (2 : ℝ) • (1 - A) = (1 - A)ᴴ * (1 - A) := by
        rw [conjTranspose_sub, conjTranspose_one, hA.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
        ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - A)
    have hinv : (2⁻¹ : ℝ) • ((2 : ℝ) • (1 - A)) = 1 - A := by rw [smul_smul]; norm_num
    rw [← hinv]
    exact h2.smul (by norm_num)
  have h1 := (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hpos_add)).1
  have h2 := (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hpos_sub)).1
  rw [Matrix.mul_add, Matrix.mul_one, trace_add, hρ.trace_eq_one, Complex.add_re,
    Complex.one_re] at h1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, hρ.trace_eq_one, Complex.sub_re,
    Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The real antisymmetric covariance matrix $\Gamma_{ab}(\rho) = i\mathrm{Tr}(\rho \gamma_a
\gamma_b)$ ($a \ne b$), $\Gamma_{aa}(\rho) = 0$ (Main text Eq. (1), Supplemental Material
Eq. (S1)). -/
@[expose] def covarianceMatrix {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ρ : Matrix ι ι ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b => if a = b then 0 else (ρ * γ.quadOp a b).trace.re

theorem covarianceMatrix_apply_of_ne {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ρ : Matrix ι ι ℂ) {a b : Fin (2 * n)} (hab : a ≠ b) :
    covarianceMatrix γ ρ a b = (ρ * γ.quadOp a b).trace.re := by
  simp only [covarianceMatrix, of_apply, hab, ↓reduceIte]

theorem covarianceMatrix_diag {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ρ : Matrix ι ι ℂ) (a : Fin (2 * n)) :
    covarianceMatrix γ ρ a a = 0 := by
  simp only [covarianceMatrix, of_apply, ↓reduceIte]

/-- For $a \ne b$, the complex expectation $\mathrm{Tr}(\rho A_{ab})$ equals
$(\Gamma_{ab}(\rho) : \mathbb{C})$. -/
theorem trace_mul_quadOp_eq_ofReal_covarianceMatrix {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {a b : Fin (2 * n)} (hab : a ≠ b) :
    (ρ * γ.quadOp a b).trace = (covarianceMatrix γ ρ a b : ℂ) := by
  apply Complex.ext
  · simp [covarianceMatrix, hab]
  · simp only [Complex.ofReal_im]
    exact trace_mul_im_eq_zero_of_isHermitian hρ (γ.quadOp_isHermitian hab)

/-- `covarianceMatrix γ ρ` is real antisymmetric. -/
theorem covarianceMatrix_transpose {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ρ : Matrix ι ι ℂ) :
    (covarianceMatrix γ ρ)ᵀ = -covarianceMatrix γ ρ := by
  ext a b
  rw [transpose_apply, Matrix.neg_apply]
  by_cases hab : a = b
  · subst hab; simp [covarianceMatrix]
  · have hba : b ≠ a := Ne.symm hab
    simp only [covarianceMatrix, of_apply, hab, hba, ↓reduceIte, γ.quadOp_swap hab,
      Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

/-- Covariance matrix under orthogonal rotation of the Majorana basis:
$\Gamma(\tilde\gamma, \rho) = O \Gamma(\gamma, \rho) O^T$. -/
theorem covarianceMatrix_transform {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (ρ : Matrix ι ι ℂ) :
    covarianceMatrix (γ.transform hO) ρ = O * covarianceMatrix γ ρ * Oᵀ := by
  ext a b
  have hOOt : O * Oᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hO
  by_cases hab : a = b
  · subst hab
    -- Diagonal of a real skew-symmetric matrix is 0
    have hsk : (O * covarianceMatrix γ ρ * Oᵀ)ᵀ = -(O * covarianceMatrix γ ρ * Oᵀ) := by
      simp only [transpose_mul, transpose_transpose, covarianceMatrix_transpose, mul_neg, neg_mul,
        Matrix.mul_assoc]
    have hdiag := congrFun (congrFun hsk a) a
    simp only [transpose_apply, Matrix.neg_apply] at hdiag
    have hlhs : covarianceMatrix (γ.transform hO) ρ a a = 0 := by simp [covarianceMatrix]
    linarith
  · simp only [covarianceMatrix, of_apply, hab, ↓reduceIte]
    have hquad := γ.quadOp_transform hO a b
    rw [hquad, Matrix.mul_sum]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    -- Split `c = d` (sum vanishes by orthogonality of rows `a ≠ b`) vs `c ≠ d`
    have hdiag_sum :
        ∑ c : Fin (2 * n), (O a c * O b c) * (ρ * γ.quadOp c c).trace.re = 0 := by
      have hconst : ∀ c : Fin (2 * n), (ρ * γ.quadOp c c).trace.re = (Complex.I * ρ.trace).re := by
        intro c
        rw [γ.quadOp_eq c c, γ.mul_self c, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]
      simp_rw [hconst, ← Finset.sum_mul]
      have hdot : ∑ c, O a c * O b c = 0 := by
        have h := congrFun (congrFun hOOt a) b
        simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply, hab] using h
      rw [hdot, zero_mul]
    have hsplit :
        ∑ c : Fin (2 * n), ∑ d : Fin (2 * n),
            O a c * O b d * (ρ * γ.quadOp c d).trace.re =
          (∑ c : Fin (2 * n), ∑ d : Fin (2 * n),
            O a c * O b d * (if c = d then 0 else (ρ * γ.quadOp c d).trace.re)) +
          ∑ c : Fin (2 * n), O a c * O b c * (ρ * γ.quadOp c c).trace.re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc :
          ∑ d : Fin (2 * n), O a c * O b d * (ρ * γ.quadOp c d).trace.re =
            (∑ d : Fin (2 * n),
              O a c * O b d * (if c = d then 0 else (ρ * γ.quadOp c d).trace.re)) +
            O a c * O b c * (ρ * γ.quadOp c c).trace.re := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
          ← Finset.add_sum_erase (f := fun d =>
            O a c * O b d * (if c = d then 0 else (ρ * γ.quadOp c d).trace.re)) _
            (Finset.mem_univ c)]
        simp only [↓reduceIte, mul_zero, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        have hcd : c ≠ d := (Finset.ne_of_mem_erase hd).symm
        simp [hcd]
      exact hc
    rw [hsplit, hdiag_sum, add_zero]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

/-- **Forward covariance inclusion** (Supplemental Material §SI): for every density matrix $\rho$,
its covariance matrix $\Gamma(\rho)$ lies in the covariance spectrahedron $\mathcal{K}_n$. -/
theorem covarianceMatrix_mem_covarianceBody {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    covarianceMatrix γ ρ ∈ covarianceBody n := by
  rw [mem_covarianceBody_iff]
  have hsk := covarianceMatrix_transpose γ ρ
  refine ⟨hsk, ?_⟩
  obtain ⟨O, hO, lam, _, hform⟩ := exists_orthogonal_skewBlock2x2 (covarianceMatrix γ ρ) hsk
  rw [← l2_opNorm_orthogonal_conj hO, hform]
  refine (l2_opNorm_skewBlock2x2_le_iff lam zero_le_one).mpr fun j => ?_
  have hlamj : lam j = covarianceMatrix (γ.transform hO) ρ
      ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
    rw [covarianceMatrix_transform γ hO ρ, hform, skewBlock2x2_even_odd]
  rw [hlamj]
  have hne : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [covarianceMatrix, of_apply, hne, ↓reduceIte]
  exact abs_re_trace_mul_le_one_of_binary hρ
    ((γ.transform hO).quadOp_isHermitian hne)
    ((γ.transform hO).quadOp_mul_self hne)

/-! ### Canonical product Gaussian states and trace orthogonality -/

/-- Mode operator $K_j = i \gamma_{2j} \gamma_{2j+1}$ for $j \in \mathrm{Fin}\, n$. -/
def MajoranaSystem.modeOp {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (j : Fin n) : Matrix ι ι ℂ :=
  γ.quadOp ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩

private theorem modeOp_isHermitian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (j : Fin n) : (γ.modeOp j).IsHermitian :=
  γ.quadOp_isHermitian (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

private theorem modeOp_mul_self {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (j : Fin n) : γ.modeOp j * γ.modeOp j = 1 :=
  γ.quadOp_mul_self (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

private theorem modeOp_comm {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (j k : Fin n) : γ.modeOp j * γ.modeOp k = γ.modeOp k * γ.modeOp j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    exact γ.quadOp_comm_of_disjoint
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

/-- Product of the single-mode operators $\prod_{j=0}^{n-1} (I + \lambda_j K_j)$. -/
def modeFactorProd {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (lam : Fin n → ℝ) : Matrix ι ι ℂ :=
  (List.ofFn fun j : Fin n => (1 : Matrix ι ι ℂ) + (lam j : ℂ) • γ.modeOp j).prod

/-- Product of mode operators indexed by a subset $S \subseteq \mathrm{Fin}\, n$. -/
private def modeSubsetProd {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (S : Finset (Fin n)) : Matrix ι ι ℂ :=
  (List.ofFn fun j : Fin n => if j ∈ S then γ.modeOp j else 1).prod

/-- Generalized product over `List.ofFn` commuting with a matrix `M`. -/
private theorem list_prod_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) (M : Matrix ι ι ℂ) (hM : ∀ A ∈ L, A * M = M * A) :
    L.prod * M = M * L.prod := by
  induction L with
  | nil => simp
  | cons A rest ih =>
    simp only [List.prod_cons, Matrix.mul_assoc]
    rw [ih (fun B hB => hM B (List.mem_cons_of_mem A hB)), ← Matrix.mul_assoc,
      hM A (List.mem_cons_self ..), Matrix.mul_assoc]

private theorem modeSubsetProd_comm_op_of_not_mem {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (S : Finset (Fin n)) {a : Fin (2 * n)}
    (ha : (⟨a.val / 2, by omega⟩ : Fin n) ∉ S) :
    modeSubsetProd γ S * γ.op a = γ.op a * modeSubsetProd γ S := by
  refine list_prod_comm _ _ fun A hA => ?_
  rw [List.mem_ofFn] at hA
  rcases hA with ⟨j, rfl⟩
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    have hjne : j.val ≠ a.val / 2 := fun h => by
      have heq : (⟨a.val / 2, by omega⟩ : Fin n) = j := Fin.ext h.symm
      exact ha (heq ▸ hj)
    exact (γ.op_mul_quadOp_comm (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).symm
  · simp [hj]

private theorem modeSubsetProd_anticomm_op_of_mem {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (S : Finset (Fin n)) {a : Fin (2 * n)}
    (ha : (⟨a.val / 2, by omega⟩ : Fin n) ∈ S) :
    modeSubsetProd γ S * γ.op a = -(γ.op a * modeSubsetProd γ S) := by
  -- Use induction over `List.finRange n` tracking membership count
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      let P := (L.map fun j => if j ∈ S then γ.modeOp j else 1).prod
      if (⟨a.val / 2, by omega⟩ : Fin n) ∈ L then P * γ.op a = -(γ.op a * P)
      else P * γ.op a = γ.op a * P := by
    intro L hnd
    induction L with
    | nil => simp
    | cons j rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hj_not_mem, hrest_nd⟩
      have ih' := ih hrest_nd
      simp only [List.map_cons, List.prod_cons]
      by_cases hja : j = ⟨a.val / 2, by omega⟩
      · have hnot : (⟨a.val / 2, by omega⟩ : Fin n) ∉ rest := by rwa [← hja]
        simp only [hnot, ↓reduceIte] at ih'
        have hmem_cons : (⟨a.val / 2, by omega⟩ : Fin n) ∈ j :: rest := by simp [hja]
        simp only [hmem_cons, ↓reduceIte]
        have hjS : j ∈ S := by rwa [hja]
        simp only [hjS, ↓reduceIte]
        have hanti_j : γ.modeOp j * γ.op a = -(γ.op a * γ.modeOp j) := by
          have hjval : j.val = a.val / 2 := congrArg Fin.val hja
          by_cases hev : a.val % 2 = 0
          · have haeq : a = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [haeq]
            have hne : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h1 := γ.op_mul_quadOp_anticomm_left hne
            exact neg_eq_iff_eq_neg.mp h1.symm
          · have haeq : a = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [haeq]
            have hne : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h1 := γ.op_mul_quadOp_anticomm_right hne
            exact neg_eq_iff_eq_neg.mp h1.symm
        rw [Matrix.mul_assoc, ih', ← Matrix.mul_assoc, hanti_j, neg_mul, Matrix.mul_assoc]
      · have hcomm_j : (if j ∈ S then γ.modeOp j else 1) * γ.op a =
            γ.op a * (if j ∈ S then γ.modeOp j else 1) := by
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte]
            have hjval : j.val ≠ a.val / 2 := fun h => hja (Fin.ext h)
            exact (γ.op_mul_quadOp_comm
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).symm
          · simp [hjS]
        have hmem_iff : (⟨a.val / 2, by omega⟩ : Fin n) ∈ j :: rest ↔
            (⟨a.val / 2, by omega⟩ : Fin n) ∈ rest := by simp [Ne.symm hja]
        by_cases hmem : (⟨a.val / 2, by omega⟩ : Fin n) ∈ rest
        · simp only [hmem_iff, hmem, ↓reduceIte] at ih' ⊢
          rw [Matrix.mul_assoc, ih', mul_neg, ← Matrix.mul_assoc, hcomm_j, Matrix.mul_assoc]
        · simp only [hmem_iff, hmem, ↓reduceIte] at ih' ⊢
          rw [Matrix.mul_assoc, ih', ← Matrix.mul_assoc, hcomm_j, Matrix.mul_assoc]
  have hfin := haux (List.finRange n) (List.nodup_finRange n)
  have hmem : (⟨a.val / 2, by omega⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
  simp only [hmem, ↓reduceIte] at hfin
  simpa [modeSubsetProd, List.ofFn_eq_map] using hfin

private theorem trace_modeSubsetProd_eq_zero {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {S : Finset (Fin n)} (hS : S.Nonempty) :
    (modeSubsetProd γ S).trace = 0 := by
  rcases hS with ⟨j, hj⟩
  let a : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  have ha : (⟨a.val / 2, by omega⟩ : Fin n) ∈ S := by
    have heq : (⟨a.val / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [a]; omega)
    rw [heq]; exact hj
  have hanti := modeSubsetProd_anticomm_op_of_mem γ S ha
  have htr : (modeSubsetProd γ S).trace = -(modeSubsetProd γ S).trace := by
    calc
      (modeSubsetProd γ S).trace
        = (modeSubsetProd γ S * (γ.op a * γ.op a)).trace := by rw [γ.mul_self a, Matrix.mul_one]
      _ = (γ.op a * (modeSubsetProd γ S * γ.op a)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (γ.op a * -(γ.op a * modeSubsetProd γ S)).trace := by rw [hanti]
      _ = -(modeSubsetProd γ S).trace := by
            rw [mul_neg, ← Matrix.mul_assoc, γ.mul_self a, Matrix.one_mul, Matrix.trace_neg]
  have h2 : (2 : ℂ) * (modeSubsetProd γ S).trace = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem modeSubsetProd_mul_modeOp {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (S : Finset (Fin n)) (k : Fin n) :
    modeSubsetProd γ S * γ.modeOp k = modeSubsetProd γ (symmDiff S {k}) := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      (L.map fun j => if j ∈ S then γ.modeOp j else 1).prod * (if k ∈ L then γ.modeOp k else 1) =
        (L.map fun j => if j ∈ symmDiff S {k} then γ.modeOp j else 1).prod := by
    intro L hnd
    induction L with
    | nil => simp
    | cons j rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hj_not_mem, hrest_nd⟩
      have ih' := ih hrest_nd
      simp only [List.map_cons, List.prod_cons]
      by_cases hjk : j = k
      · subst hjk
        simp only [List.mem_cons_self, ↓reduceIte, hj_not_mem, Matrix.mul_one] at ih' ⊢
        have hcomm : (rest.map fun r => if r ∈ S then γ.modeOp r else 1).prod * γ.modeOp j =
            γ.modeOp j * (rest.map fun r => if r ∈ S then γ.modeOp r else 1).prod := by
          refine list_prod_comm _ _ fun A hA => ?_
          rcases List.mem_map.mp hA with ⟨r, _, rfl⟩
          by_cases hr : r ∈ S
          · simp [hr, modeOp_comm]
          · simp [hr]
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ih']
        congr 1
        by_cases hjS : j ∈ S
        · have hjSD : j ∉ symmDiff S {j} := by simp [Finset.mem_symmDiff, hjS]
          simp [hjS, hjSD, modeOp_mul_self]
        · have hjSD : j ∈ symmDiff S {j} := by simp [Finset.mem_symmDiff, hjS]
          simp [hjS, hjSD]
      · have hmem_iff : k ∈ j :: rest ↔ k ∈ rest := by simp [Ne.symm hjk]
        have hj_iff : j ∈ symmDiff S {k} ↔ j ∈ S := by simp [Finset.mem_symmDiff, hjk]
        rw [Matrix.mul_assoc]
        simp only [hmem_iff, hj_iff, ih']
  have hfin := haux (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ↓reduceIte] at hfin
  simpa [modeSubsetProd, List.ofFn_eq_map] using hfin

private theorem trace_modeSubsetProd_mul_quadOp_offBlock
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (S : Finset (Fin n)) {a b : Fin (2 * n)}
    (hdiff : a.val / 2 ≠ b.val / 2) :
    (modeSubsetProd γ S * γ.quadOp a b).trace = 0 := by
  have hab : a ≠ b := fun h => hdiff (by rw [h])
  let j : Fin n := ⟨a.val / 2, by omega⟩
  by_cases hj : j ∈ S
  · -- Partner `a'` of `a` in block `j`: anticommutes with `modeSubsetProd`, commutes with `A_{ab}`
    let a' : Fin (2 * n) :=
      if h : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
    have ha'_val : a'.val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := by
      dsimp only [a']; split_ifs <;> rfl
    have ha'_block : (⟨a'.val / 2, by omega⟩ : Fin n) = j := by
      ext; dsimp [j]; rw [ha'_val]; split_ifs <;> omega
    have ha'_ne_a : a' ≠ a := by
      intro h; have h1 := congrArg Fin.val h; rw [ha'_val] at h1; split_ifs at h1 <;> omega
    have ha'_ne_b : a' ≠ b := by
      intro h; apply hdiff; have h1 := congrArg Fin.val h; rw [ha'_val] at h1
      split_ifs at h1 <;> omega
    have hanti := modeSubsetProd_anticomm_op_of_mem γ S (by rwa [ha'_block])
    have hcomm := γ.op_mul_quadOp_comm ha'_ne_a ha'_ne_b
    have htr : (modeSubsetProd γ S * γ.quadOp a b).trace =
        -(modeSubsetProd γ S * γ.quadOp a b).trace := by
      calc
        (modeSubsetProd γ S * γ.quadOp a b).trace
          = (modeSubsetProd γ S * γ.quadOp a b * (γ.op a' * γ.op a')).trace := by
              rw [γ.mul_self a', Matrix.mul_one]
        _ = (γ.op a' * (modeSubsetProd γ S * (γ.quadOp a b * γ.op a'))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (γ.op a' * (modeSubsetProd γ S * (γ.op a' * γ.quadOp a b))).trace := by rw [← hcomm]
        _ = (γ.op a' * ((modeSubsetProd γ S * γ.op a') * γ.quadOp a b)).trace := by
              rw [Matrix.mul_assoc (modeSubsetProd γ S)]
        _ = (γ.op a' * (-(γ.op a' * modeSubsetProd γ S) * γ.quadOp a b)).trace := by rw [hanti]
        _ = -(modeSubsetProd γ S * γ.quadOp a b).trace := by
              simp only [neg_mul, mul_neg, ← Matrix.mul_assoc, γ.mul_self a', Matrix.one_mul,
                Matrix.trace_neg]
    have h2 : (2 : ℂ) * (modeSubsetProd γ S * γ.quadOp a b).trace = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · -- Use `a` itself: commutes with `modeSubsetProd`, anticommutes with `A_{ab}`
    have hcomm := modeSubsetProd_comm_op_of_not_mem γ S hj
    have hanti := γ.op_mul_quadOp_anticomm_left hab
    have htr : (modeSubsetProd γ S * γ.quadOp a b).trace =
        -(modeSubsetProd γ S * γ.quadOp a b).trace := by
      calc
        (modeSubsetProd γ S * γ.quadOp a b).trace
          = (modeSubsetProd γ S * γ.quadOp a b * (γ.op a * γ.op a)).trace := by
              rw [γ.mul_self a, Matrix.mul_one]
        _ = (γ.op a * (modeSubsetProd γ S * (γ.quadOp a b * γ.op a))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (γ.op a * (modeSubsetProd γ S * -(γ.op a * γ.quadOp a b))).trace := by
              rw [neg_eq_iff_eq_neg.mp hanti.symm]
        _ = -(γ.op a * ((modeSubsetProd γ S * γ.op a) * γ.quadOp a b)).trace := by
              simp only [mul_neg, Matrix.mul_assoc, Matrix.trace_neg]
        _ = -(modeSubsetProd γ S * γ.quadOp a b).trace := by
              rw [hcomm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, γ.mul_self a, Matrix.one_mul]
    have h2 : (2 : ℂ) * (modeSubsetProd γ S * γ.quadOp a b).trace = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem modeFactorProd_eq_sum {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (lam : Fin n → ℝ) :
    modeFactorProd γ lam =
      ∑ S : Finset (Fin n), (∏ j ∈ S, (lam j : ℂ)) • modeSubsetProd γ S := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      (L.map fun j => (1 : Matrix ι ι ℂ) + (lam j : ℂ) • γ.modeOp j).prod =
        ∑ S ∈ L.toFinset.powerset,
          (∏ j ∈ S, (lam j : ℂ)) • (L.map fun j => if j ∈ S then γ.modeOp j else 1).prod := by
    intro L hnd
    induction L with
    | nil => simp
    | cons j rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hj_not_mem, hrest_nd⟩
      have ih' := ih hrest_nd
      simp only [List.map_cons, List.prod_cons, ih', List.toFinset_cons]
      have hj_fin : j ∉ rest.toFinset := by simpa using hj_not_mem
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hjS : j ∉ S := fun h => hj_fin (Finset.mem_powerset.mp hS h)
          simp only [hjS, ↓reduceIte, Matrix.one_mul]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun S hS => ?_
            have hjS : j ∉ S := fun h => hj_fin (Finset.mem_powerset.mp hS h)
            simp only [Finset.mem_insert_self, ↓reduceIte, Finset.prod_insert hjS,
              Matrix.mul_smul, smul_smul]
            congr 1
            congr 1
            refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
            have hrj : r ≠ j := fun h => hj_not_mem (h ▸ hr)
            simp [Finset.mem_insert, hrj]
          · intro S₁ hS₁ S₂ hS₂ heq
            have hj1 : j ∉ S₁ := fun h => hj_fin (Finset.mem_powerset.mp hS₁ h)
            have hj2 : j ∉ S₂ := fun h => hj_fin (Finset.mem_powerset.mp hS₂ h)
            have := congrArg (fun T => T.erase j) heq
            simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_image] at hS2
        rcases hS2 with ⟨T, _, rfl⟩
        exact hj_fin (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))
  have hfin := haux (List.finRange n) (List.nodup_finRange n)
  have htoFin : (List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  rw [htoFin, Finset.powerset_univ] at hfin
  simpa [modeFactorProd, modeSubsetProd, List.ofFn_eq_map] using hfin

private theorem modeFactorProd_posSemidef {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {lam : Fin n → ℝ} (hlam : ∀ j, |lam j| ≤ 1) :
    (modeFactorProd γ lam).PosSemidef := by
  have haux : ∀ (L : List (Fin n)),
      (L.map fun j => (1 : Matrix ι ι ℂ) + (lam j : ℂ) • γ.modeOp j).prod.PosSemidef := by
    intro L
    induction L with
    | nil => simpa using Matrix.PosSemidef.one
    | cons j rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hj1 : 0 ≤ 1 + lam j := by linarith [(abs_le.mp (hlam j)).1]
      have hj2 : 0 ≤ 1 - lam j := by linarith [(abs_le.mp (hlam j)).2]
      let a : ℝ := (Real.sqrt (1 + lam j) + Real.sqrt (1 - lam j)) / 2
      let b : ℝ := (Real.sqrt (1 + lam j) - Real.sqrt (1 - lam j)) / 2
      let R : Matrix ι ι ℂ := (a : ℂ) • (1 : Matrix ι ι ℂ) + (b : ℂ) • γ.modeOp j
      have hR_herm : R.IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [R, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
          (modeOp_isHermitian γ j).eq, Complex.star_def, Complex.conj_ofReal]
      have hR_sq : R * R = (1 : Matrix ι ι ℂ) + (lam j : ℂ) • γ.modeOp j := by
        simp only [R, Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm, Matrix.one_mul,
          Matrix.mul_one, modeOp_mul_self]
        have ha2b2 : (a : ℂ) * a + (b : ℂ) * b = 1 := by
          have hr : a * a + b * b = 1 := by
            simp only [a, b]
            have h1 := Real.sq_sqrt hj1
            have h2 := Real.sq_sqrt hj2
            nlinarith
          exact_mod_cast hr
        have h2ab : (a : ℂ) * b + (b : ℂ) * a = (lam j : ℂ) := by
          have hr : a * b + b * a = lam j := by
            simp only [a, b]
            have h1 := Real.sq_sqrt hj1
            have h2 := Real.sq_sqrt hj2
            nlinarith
          exact_mod_cast hr
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (1 : Matrix ι ι ℂ) x y * ha2b2 + γ.modeOp j x y * h2ab
      have hR_comm : (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod * R =
          R * (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod := by
        refine list_prod_comm _ _ fun A hA => ?_
        rcases List.mem_map.mp hA with ⟨k, _, rfl⟩
        simp only [R, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, modeOp_comm γ k j]
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have heq : ((1 : Matrix ι ι ℂ) + (lam j : ℂ) • γ.modeOp j) *
          (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod =
          R * (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod * Rᴴ := by
        calc
          ((1 : Matrix ι ι ℂ) + (lam j : ℂ) • γ.modeOp j) *
              (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod
            = (R * R) * (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod := by
                rw [hR_sq]
          _ = R * (R * (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod) := by
                rw [Matrix.mul_assoc]
          _ = R * ((rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod * R) := by
                rw [hR_comm]
          _ = R * (rest.map fun k => (1 : Matrix ι ι ℂ) + (lam k : ℂ) • γ.modeOp k).prod * Rᴴ := by
                rw [← Matrix.mul_assoc, hR_herm.eq]
      rw [heq]
      exact ih.mul_mul_conjTranspose_same R
  simpa [modeFactorProd, List.ofFn_eq_map] using haux (List.finRange n)

/-- Canonical product thermal fermionic Gaussian state
$\frac{1}{|\iota|} \prod_{j=0}^{n-1} (I + \lambda_j i \gamma_{2j} \gamma_{2j+1})$ (Eq. (S4)). -/
noncomputable def canonicalGaussianState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (lam : Fin n → ℝ) : Matrix ι ι ℂ :=
  (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • modeFactorProd γ lam

/-- `canonicalGaussianState γ lam` is a valid density matrix whenever `[Nonempty ι]` and
`∀ j, |lam j| ≤ 1`. -/
theorem isDensityMatrix_canonicalGaussianState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (γ : MajoranaSystem n ι) {lam : Fin n → ℝ} (hlam : ∀ j, |lam j| ≤ 1) :
    IsDensityMatrix (canonicalGaussianState γ lam) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ((Fintype.card ι : ℝ)⁻¹ : ℝ) := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsm : canonicalGaussianState γ lam =
        ((Fintype.card ι : ℝ)⁻¹ : ℝ) • modeFactorProd γ lam := rfl
    rw [hsm]
    exact (modeFactorProd_posSemidef γ hlam).smul hnn
  · rw [canonicalGaussianState, Matrix.trace_smul, smul_eq_mul, modeFactorProd_eq_sum,
      Matrix.trace_sum, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · have h1 : modeSubsetProd γ ∅ = 1 := by
        simp [modeSubsetProd, List.ofFn_eq_map]
      rw [Finset.prod_empty, one_smul, h1, Matrix.trace_one]
      have hcard_c : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hcard
      push_cast
      exact inv_mul_cancel₀ hcard_c
    · intro S _ hSne
      rw [Matrix.trace_smul, smul_eq_mul,
        trace_modeSubsetProd_eq_zero γ (Finset.nonempty_iff_ne_empty.mpr hSne), mul_zero]
    · intro h; exact absurd (mem_univ _) h

/-- Covariance matrix of `canonicalGaussianState γ lam` equals `skewBlock2x2 n lam`. -/
theorem covarianceMatrix_canonicalGaussianState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (γ : MajoranaSystem n ι) (lam : Fin n → ℝ) :
    covarianceMatrix γ (canonicalGaussianState γ lam) = skewBlock2x2 n lam := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [covarianceMatrix, of_apply, ↓reduceIte]
    exact (skewBlock2x2_apply_eq_zero lam (by omega) (by omega)).symm
  · simp only [covarianceMatrix, of_apply, hab, ↓reduceIte, canonicalGaussianState,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, modeFactorProd_eq_sum, Finset.sum_mul,
      Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hblock : a.val / 2 = b.val / 2
    · let j : Fin n := ⟨a.val / 2, by omega⟩
      by_cases ha_even : a.val % 2 = 0
      · have ha_eq : a = ⟨2 * j.val, by omega⟩ := by ext; dsimp [j]; omega
        have hb_eq : b = ⟨2 * j.val + 1, by omega⟩ := by
          ext; have : a.val ≠ b.val := fun h => hab (Fin.ext h); dsimp [j]; omega
        have hq : γ.quadOp a b = γ.modeOp j := by
          change γ.quadOp a b = γ.quadOp ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
          congr 1
        have hsk : skewBlock2x2 n lam a b = lam j := by
          have : skewBlock2x2 n lam a b =
              skewBlock2x2 n lam ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
            congr 1
          rw [this, skewBlock2x2_even_odd]
        rw [hq, hsk, Finset.sum_eq_single ({j} : Finset (Fin n))]
        · rw [Finset.prod_singleton, modeSubsetProd_mul_modeOp, symmDiff_self]
          have h1 : modeSubsetProd γ ⊥ = 1 := by simp [modeSubsetProd, List.ofFn_eq_map]
          rw [h1, Matrix.trace_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.natCast_re, Complex.natCast_im]
          field_simp [hcard]; ring
        · intro S _ hSne
          rw [modeSubsetProd_mul_modeOp]
          have hsd : (symmDiff S {j}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            exact hSne (symmDiff_eq_bot.mp h)
          rw [trace_modeSubsetProd_eq_zero γ hsd, mul_zero]
        · intro h; exact absurd (mem_univ _) h
      · have ha_eq : a = ⟨2 * j.val + 1, by omega⟩ := by ext; dsimp [j]; omega
        have hb_eq : b = ⟨2 * j.val, by omega⟩ := by
          ext; have : a.val ≠ b.val := fun h => hab (Fin.ext h); dsimp [j]; omega
        have hq : γ.quadOp a b = -γ.modeOp j := by
          have h1 : γ.quadOp a b = γ.quadOp ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ := by
            congr 1
          rw [h1]
          exact γ.quadOp_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hsk : skewBlock2x2 n lam a b = -lam j := by
          have : skewBlock2x2 n lam a b =
              skewBlock2x2 n lam ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ := by
            congr 1
          rw [this, skewBlock2x2_odd_even]
        rw [hq, hsk, Finset.sum_eq_single ({j} : Finset (Fin n))]
        · rw [Finset.prod_singleton, Matrix.mul_neg, Matrix.trace_neg,
            modeSubsetProd_mul_modeOp, symmDiff_self]
          have h1 : modeSubsetProd γ ⊥ = 1 := by simp [modeSubsetProd, List.ofFn_eq_map]
          rw [h1, Matrix.trace_one, mul_neg, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
          field_simp [hcard]; ring
        · intro S _ hSne
          rw [Matrix.mul_neg, Matrix.trace_neg, modeSubsetProd_mul_modeOp]
          have hsd : (symmDiff S {j}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            exact hSne (symmDiff_eq_bot.mp h)
          rw [trace_modeSubsetProd_eq_zero γ hsd, neg_zero, mul_zero]
        · intro h; exact absurd (mem_univ _) h
    · have hzero :
          ∑ S : Finset (Fin n),
              (∏ j ∈ S, (lam j : ℂ)) * (modeSubsetProd γ S * γ.quadOp a b).trace = 0 := by
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [trace_modeSubsetProd_mul_quadOp_offBlock γ S hblock, mul_zero]
      rw [hzero, Complex.zero_re, mul_zero]
      exact (skewBlock2x2_apply_eq_zero lam (by omega) (by omega)).symm

/-- A (possibly mixed) **fermionic Gaussian state** with respect to $\gamma$ (Supplemental
Material §SI, Eq. (S4)): a state obtained from a product of single-mode thermal Gaussian states
$\frac{1}{|\iota|} \prod_{j=0}^{n-1} (I + \lambda_j i \gamma_{2j} \gamma_{2j+1})$ ($|\lambda_j|
\le 1$) by a fermionic Gaussian unitary implementing an $SO(2n)$ basis change. -/
def IsFermionicGaussian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (σ : Matrix ι ι ℂ) : Prop :=
  ∃ U, γ.IsGaussianUnitary U ∧ ∃ lam : Fin n → ℝ,
    (∀ j, |lam j| ≤ 1) ∧ σ = U * canonicalGaussianState γ lam * Uᴴ

/-- Every fermionic Gaussian state is a valid density matrix. -/
theorem IsFermionicGaussian.isDensityMatrix {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {γ : MajoranaSystem n ι} {σ : Matrix ι ι ℂ} (hσ : IsFermionicGaussian γ σ) :
    IsDensityMatrix σ := by
  rcases hσ with ⟨U, hU_g, lam, hlam, rfl⟩
  have hU := (MajoranaSystem.isGaussianUnitary_iff γ U).mp hU_g |>.1
  exact (isDensityMatrix_canonicalGaussianState γ hlam).conj_unitary hU

/-- **Surjectivity of fermionic Gaussian states onto $\mathcal{K}_n$** (Supplemental Material §SI):
for every $\Gamma \in \mathcal{K}_n$ (on any nonempty finite-dimensional Majorana representation),
there exists a fermionic Gaussian state $\sigma$ with $\Gamma(\sigma) = \Gamma$. -/
theorem exists_fermionicGaussian_covarianceMatrix_eq
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι) {Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΓ : Γ ∈ covarianceBody n) :
    ∃ σ : Matrix ι ι ℂ, IsFermionicGaussian γ σ ∧ covarianceMatrix γ σ = Γ := by
  rw [mem_covarianceBody_iff] at hΓ
  by_cases hn : n = 0
  · subst hn
    refine ⟨canonicalGaussianState γ Fin.elim0, ?_, ?_⟩
    · refine ⟨1, (MajoranaSystem.isGaussianUnitary_iff γ 1).mpr
        ⟨Submonoid.one_mem _, 1, Submonoid.one_mem _, fun a => Fin.elim0 a⟩,
        Fin.elim0, fun j => Fin.elim0 j, by simp⟩
    · ext a; exact Fin.elim0 a
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨O, hO_so, lam, hform⟩ := exists_specialOrthogonal_skewBlock2x2 hn1 Γ hΓ.1
    have hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp hO_so).1
    have hnorm_block : ‖skewBlock2x2 n lam‖ ≤ 1 := by
      rw [← hform, l2_opNorm_orthogonal_conj hO]; exact hΓ.2
    have hlam : ∀ j, |lam j| ≤ 1 :=
      (l2_opNorm_skewBlock2x2_le_iff lam zero_le_one).mp hnorm_block
    have hOt_so : Oᵀ ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
        simpa [Matrix.mem_orthogonalGroup_iff'] using hO
      · rw [Matrix.det_transpose]
        exact (Matrix.mem_specialOrthogonalGroup_iff.mp hO_so).2
    obtain ⟨U, hU_mem, hU_act⟩ :=
      exists_gaussianUnitary_of_mem_specialOrthogonalGroup γ hO_so
    let σ := U * canonicalGaussianState γ lam * Uᴴ
    have hσ_gauss : IsFermionicGaussian γ σ :=
      ⟨U, (MajoranaSystem.isGaussianUnitary_iff γ U).mpr ⟨hU_mem, O, hO_so, hU_act⟩,
        lam, hlam, rfl⟩
    refine ⟨σ, hσ_gauss, ?_⟩
    -- Compute `covarianceMatrix γ σ` via unitary invariance of trace
    have hU_mul : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
    have hU_mul' : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
    have hU_inv_act : ∀ a, Uᴴ * γ.op a * U = ∑ b, (O b a : ℂ) • γ.op b := by
      intro a
      have hsum : U * (∑ b, (O b a : ℂ) • γ.op b) * Uᴴ = γ.op a := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hU_act,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hOtO : Oᵀ * O = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hO
        have hcoeff : ∀ c, ∑ b, (O b a : ℂ) * (O b c : ℂ) =
            if c = a then 1 else 0 := by
          intro c
          have h := congrFun (congrFun hOtO a) c
          simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
          have h' : ((∑ b, O b a * O b c : ℝ) : ℂ) = if a = c then 1 else 0 := by
            rw [h]; by_cases hac : a = c <;> simp [hac]
          simpa [eq_comm] using h'
        have hstep : ∑ c, ∑ b, ((O b a : ℂ) * (O b c : ℂ)) • γ.op c =
            ∑ c, (if c = a then (1 : ℂ) else 0) • γ.op c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_smul, hcoeff c]
        rw [hstep, Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro h; exact absurd (mem_univ _) h
      calc
        Uᴴ * γ.op a * U = Uᴴ * (U * (∑ b, (O b a : ℂ) • γ.op b) * Uᴴ) * U := by rw [hsum]
        _ = (Uᴴ * U) * (∑ b, (O b a : ℂ) • γ.op b) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = ∑ b, (O b a : ℂ) • γ.op b := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    have hcov_eq : covarianceMatrix γ σ =
        covarianceMatrix (γ.transform (Matrix.mem_specialOrthogonalGroup_iff.mp hOt_so).1)
          (canonicalGaussianState γ lam) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [covarianceMatrix]
      · simp only [covarianceMatrix, of_apply, hab, ↓reduceIte, σ, γ.quadOp_eq,
          MajoranaSystem.quadOp_eq, MajoranaSystem.transform_op, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul]
        congr 1; congr 1
        calc
          (U * canonicalGaussianState γ lam * Uᴴ * (γ.op a * γ.op b)).trace
            = (U * (canonicalGaussianState γ lam * (Uᴴ * γ.op a * γ.op b))).trace := by
                simp only [Matrix.mul_assoc]
          _ = (canonicalGaussianState γ lam * (Uᴴ * γ.op a * γ.op b) * U).trace :=
                Matrix.trace_mul_comm U _
          _ = (canonicalGaussianState γ lam * (Uᴴ * γ.op a * (U * Uᴴ) * γ.op b * U)).trace := by
                rw [hU_mul', Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (canonicalGaussianState γ lam * (Uᴴ * γ.op a * U * (Uᴴ * γ.op b * U))).trace := by
                simp only [Matrix.mul_assoc]
          _ = (canonicalGaussianState γ lam *
                ((∑ c, (O c a : ℂ) • γ.op c) * ∑ d, (O d b : ℂ) • γ.op d)).trace := by
                rw [hU_inv_act a, hU_inv_act b]
          _ = _ := by simp [transpose_apply]
    rw [hcov_eq,
      covarianceMatrix_transform γ (Matrix.mem_specialOrthogonalGroup_iff.mp hOt_so).1
        (canonicalGaussianState γ lam),
      covarianceMatrix_canonicalGaussianState γ lam, ← hform, transpose_transpose]
    have hOtO : Oᵀ * O = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hO
    calc
      Oᵀ * (O * Γ * Oᵀ) * O = (Oᵀ * O) * Γ * (Oᵀ * O) := by simp only [Matrix.mul_assoc]
      _ = Γ := by rw [hOtO, Matrix.one_mul, Matrix.mul_one]

/-- A Hermitian quadratic Majorana observable $B = b I + \sum_{a < b} c_{ab} i \gamma_a \gamma_b$
with real coefficients $b, c_{ab}$ (Main text Eq. (3), Supplemental Material Eq. (S5)). -/
def quadObservable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (b0 : ℝ) (c : Fin (2 * n) → Fin (2 * n) → ℝ) : Matrix ι ι ℂ :=
  (b0 : ℂ) • (1 : Matrix ι ι ℂ) +
    ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => a < b),
      (c a b : ℂ) • γ.quadOp a b

/-- Expectation value of `quadObservable` depends only on the covariance matrix $\Gamma(\rho)$
(Supplemental Material Eq. (S5)). -/
theorem trace_mul_quadObservable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (b0 : ℝ) (c : Fin (2 * n) → Fin (2 * n) → ℝ) :
    (ρ * quadObservable γ b0 c).trace =
      ((b0 + ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => a < b),
        c a b * covarianceMatrix γ ρ a b : ℝ) : ℂ) := by
  rw [quadObservable, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, hρ.trace_eq_one, mul_one]
  push_cast
  congr 1
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := ne_of_lt (Finset.mem_filter.mp hb).2
  rw [trace_mul_quadOp_eq_ofReal_covarianceMatrix γ hρ.posSemidef.isHermitian hab]

/-- **Proposition 1 (Gaussian completeness)** (`\label{thm:gaussian}`, Main text & Supplemental
Material §SI): for every density operator $\rho$ and every finite family of Hermitian quadratic
Majorana observables $B_\ell = b_\ell I + \sum_{a < b} c_{\ell, ab} i \gamma_a \gamma_b$, there
exists a possibly mixed fermionic Gaussian state $\sigma$ satisfying
$\mathrm{Tr}(\rho B_\ell) = \mathrm{Tr}(\sigma B_\ell)$ for all $\ell$. -/
theorem gaussian_completeness {n r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι)
    (b0 : Fin r → ℝ) (c : Fin r → Fin (2 * n) → Fin (2 * n) → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix ι ι ℂ, IsFermionicGaussian γ σ ∧ IsDensityMatrix σ ∧
      ∀ ℓ : Fin r,
        (ρ * quadObservable γ (b0 ℓ) (c ℓ)).trace =
          (σ * quadObservable γ (b0 ℓ) (c ℓ)).trace := by
  obtain ⟨σ, hσ_gauss, hσ_cov⟩ :=
    exists_fermionicGaussian_covarianceMatrix_eq γ (covarianceMatrix_mem_covarianceBody γ hρ)
  have hσ_dens := hσ_gauss.isDensityMatrix
  refine ⟨σ, hσ_gauss, hσ_dens, fun ℓ => ?_⟩
  rw [trace_mul_quadObservable γ hρ, trace_mul_quadObservable γ hσ_dens, hσ_cov]

/-- **Equivalence of attainable expectation-value images** (Proposition 1, second sentence):
arbitrary density operators and fermionic Gaussian states generate the exact same affine image
of $\mathcal{K}_n$ under any finite quadratic-observable map. -/
theorem gaussian_quadExpectation_image_eq {n r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (γ : MajoranaSystem n ι)
    (b0 : Fin r → ℝ) (c : Fin r → Fin (2 * n) → Fin (2 * n) → ℝ) :
    { v : Fin r → ℝ | ∃ ρ, IsDensityMatrix ρ ∧
        ∀ ℓ, v ℓ = (ρ * quadObservable γ (b0 ℓ) (c ℓ)).trace.re } =
      { v : Fin r → ℝ | ∃ σ, IsFermionicGaussian γ σ ∧
        ∀ ℓ, v ℓ = (σ * quadObservable γ (b0 ℓ) (c ℓ)).trace.re } ∧
    { v : Fin r → ℝ | ∃ σ, IsFermionicGaussian γ σ ∧
        ∀ ℓ, v ℓ = (σ * quadObservable γ (b0 ℓ) (c ℓ)).trace.re } =
      { v : Fin r → ℝ | ∃ Γ ∈ covarianceBody n,
        ∀ ℓ, v ℓ = b0 ℓ + ∑ a : Fin (2 * n),
          ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => a < b), c ℓ a b * Γ a b } := by
  constructor
  · ext v
    constructor
    · rintro ⟨ρ, hρ, hv⟩
      obtain ⟨σ, hσ_g, _, heq⟩ := gaussian_completeness γ b0 c hρ
      exact ⟨σ, hσ_g, fun ℓ => by rw [hv ℓ, heq ℓ]⟩
    · rintro ⟨σ, hσ_g, hv⟩
      exact ⟨σ, hσ_g.isDensityMatrix, hv⟩
  · ext v
    constructor
    · rintro ⟨σ, hσ_g, hv⟩
      refine ⟨covarianceMatrix γ σ, covarianceMatrix_mem_covarianceBody γ hσ_g.isDensityMatrix,
        fun ℓ => ?_⟩
      rw [hv ℓ, trace_mul_quadObservable γ hσ_g.isDensityMatrix, Complex.ofReal_re]
    · rintro ⟨Γ, hΓ, hv⟩
      obtain ⟨σ, hσ_g, hcov⟩ := exists_fermionicGaussian_covarianceMatrix_eq γ hΓ
      refine ⟨σ, hσ_g, fun ℓ => ?_⟩
      rw [trace_mul_quadObservable γ hσ_g.isDensityMatrix, Complex.ofReal_re, hcov, hv ℓ]

/-! ### Quadratic Majorana Hamiltonians and their spectrum (Eq. (S16)–(S18), Eq. (S34)) -/

/-- The Hermitian quadratic Majorana Hamiltonian $H_W = \sum_{a < b} W_{ab}\, i \gamma_a \gamma_b$
associated with a real skew-symmetric coefficient matrix $W$ (Eq. (S16)). -/
@[expose] def quadHamiltonian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Matrix ι ι ℂ :=
  ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => a < b),
    (W a b : ℂ) • γ.quadOp a b

/-- `quadHamiltonian γ W` is Hermitian. -/
theorem quadHamiltonian_isHermitian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (quadHamiltonian γ W).IsHermitian := by
  rw [Matrix.IsHermitian, quadHamiltonian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := ne_of_lt (Finset.mem_filter.mp hb).2
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (γ.quadOp_isHermitian hab).eq]

/-- Antisymmetric double-sum form $H_W = \frac{i}{2} \sum_{a, b} W_{ab} \gamma_a \gamma_b$
(Eq. (S16)) for any real skew-symmetric $W$. -/
theorem quadHamiltonian_eq_half_sum {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hW : Wᵀ = -W) :
    quadHamiltonian γ W =
      (2⁻¹ : ℂ) • ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (W a b : ℂ) • γ.quadOp a b := by
  have hdiag : ∀ a, W a a = 0 := fun a => by
    have h := congrFun (congrFun hW a) a; simp only [transpose_apply, Matrix.neg_apply] at h
    linarith
  have hskew : ∀ a b, W b a = -W a b := fun a b => by
    have h := congrFun (congrFun hW a) b; simpa using h
  have hsplit : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (W a b : ℂ) • γ.quadOp a b =
      (2 : ℂ) • quadHamiltonian γ W := by
    rw [two_smul, quadHamiltonian]
    have h1 : ∀ a : Fin (2 * n),
        ∑ b : Fin (2 * n), (W a b : ℂ) • γ.quadOp a b =
          (∑ b ∈ Finset.univ.filter (fun b => a < b), (W a b : ℂ) • γ.quadOp a b) +
          (∑ b ∈ Finset.univ.filter (fun b => b < a), (W a b : ℂ) • γ.quadOp a b) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, Complex.ofReal_zero, zero_smul,
        zero_add]
      have hunion : Finset.univ.erase a =
          Finset.univ.filter (fun b => a < b) ∪ Finset.univ.filter (fun b => b < a) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_gt_or_lt
      have hdisj : Disjoint (Finset.univ.filter (fun b => a < b))
          (Finset.univ.filter (fun b => b < a)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        exact lt_asymm (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
      rw [hunion, Finset.sum_union hdisj]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    -- Swap sums in the `b < a` piece using `W a b = -W b a` and `A_{ab} = -A_{ba}`
    have hswap :
        ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b => b < a),
            (W a b : ℂ) • γ.quadOp a b =
          ∑ b : Fin (2 * n), ∑ a ∈ Finset.univ.filter (fun a => b < a),
            (W b a : ℂ) • γ.quadOp b a := by
      have hrewrite :
          ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b => b < a),
              (W a b : ℂ) • γ.quadOp a b =
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              if b < a then (W a b : ℂ) • γ.quadOp a b else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_filter _ _
      have hrewrite2 :
          ∑ b : Fin (2 * n), ∑ a ∈ Finset.univ.filter (fun a => b < a),
              (W b a : ℂ) • γ.quadOp b a =
            ∑ b : Fin (2 * n), ∑ a : Fin (2 * n),
              if b < a then (W b a : ℂ) • γ.quadOp b a else 0 := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_filter _ _
      rw [hrewrite, hrewrite2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases hba : b < a
      · simp only [hba, ↓reduceIte, hskew b a, γ.quadOp_swap (ne_of_lt hba), Complex.ofReal_neg,
          neg_smul, smul_neg, neg_neg]
      · simp [hba]
    exact hswap
  rw [hsplit, smul_smul]
  norm_num

theorem re_trace_mul_quadHamiltonian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (ρ : Matrix ι ι ℂ) :
    (ρ * quadHamiltonian γ W).trace.re =
      ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => a < b),
        W a b * (ρ * γ.quadOp a b).trace.re := by
  rw [quadHamiltonian, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.trace_smul]

/-- Orthogonal diagonalization of a quadratic Majorana Hamiltonian (Eq. (S17)):
if $O W O^T = \bigoplus_{j=0}^{n-1} \begin{pmatrix} 0 & s_j \\ -s_j & 0 \end{pmatrix}$, then
$H_W = \sum_{j=0}^{n-1} s_j \, i \tilde\gamma_{2j} \tilde\gamma_{2j+1}$. -/
theorem quadHamiltonian_eq_sum_modeOp {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hW : Wᵀ = -W)
    {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    {s : Fin n → ℝ} (hform : O * W * Oᵀ = skewBlock2x2 n s) :
    quadHamiltonian γ W = ∑ j : Fin n, (s j : ℂ) • (γ.transform hO).modeOp j := by
  have hOtO : Oᵀ * O = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hO
  have hW_rec : W = Oᵀ * skewBlock2x2 n s * O := by
    calc
      W = (Oᵀ * O) * W * (Oᵀ * O) := by rw [hOtO, Matrix.one_mul, Matrix.mul_one]
      _ = Oᵀ * (O * W * Oᵀ) * O := by simp only [Matrix.mul_assoc]
      _ = Oᵀ * skewBlock2x2 n s * O := by rw [hform]
  have htilde : quadHamiltonian (γ.transform hO) (skewBlock2x2 n s) =
      ∑ j : Fin n, (s j : ℂ) • (γ.transform hO).modeOp j := by
    rw [quadHamiltonian, sum_fin_two_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => ⟨2 * j.val, by omega⟩ < b),
        (skewBlock2x2 n s ⟨2 * j.val, by omega⟩ b : ℂ) •
          (γ.transform hO).quadOp ⟨2 * j.val, by omega⟩ b =
        (s j : ℂ) • (γ.transform hO).modeOp j := by
      rw [Finset.sum_eq_single ⟨2 * j.val + 1, by omega⟩]
      · rw [skewBlock2x2_even_odd]; rfl
      · intro b _ hb
        have hb' : b.val ≠ 2 * j.val + 1 := fun h => hb (Fin.ext h)
        rw [skewBlock2x2_apply_eq_zero s (by dsimp; omega) (by dsimp; omega),
          Complex.ofReal_zero, zero_smul]
      · intro h
        exfalso; apply h
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by change 2 * j.val < 2 * j.val + 1; omega⟩
    have hodd : ∑ b ∈ Finset.univ.filter (fun b : Fin (2 * n) => ⟨2 * j.val + 1, by omega⟩ < b),
        (skewBlock2x2 n s ⟨2 * j.val + 1, by omega⟩ b : ℂ) •
          (γ.transform hO).quadOp ⟨2 * j.val + 1, by omega⟩ b = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hlt : 2 * j.val + 1 < b.val := (Finset.mem_filter.mp hb).2
      rw [skewBlock2x2_apply_eq_zero s (by dsimp; omega) (by dsimp; omega),
        Complex.ofReal_zero, zero_smul]
    rw [hev, hodd, add_zero]
  rw [← htilde, quadHamiltonian_eq_half_sum γ hW,
    quadHamiltonian_eq_half_sum (γ.transform hO) (skewBlock2x2_transpose s)]
  congr 1
  -- Expand `(γ.transform hO).quadOp p q` and match with `W = Oᵀ * skewBlock2x2 n s * O`
  have hexp :
      ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
          (skewBlock2x2 n s p q : ℂ) • (γ.transform hO).quadOp p q =
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ((Oᵀ * skewBlock2x2 n s * O) a b : ℂ) • γ.quadOp a b := by
    have hq : ∀ p q : Fin (2 * n), (γ.transform hO).quadOp p q =
        ∑ a, ∑ b, ((O p a * O q b : ℝ) : ℂ) • γ.quadOp a b :=
      fun p q => γ.quadOp_transform hO p q
    simp_rw [hq, Finset.smul_sum, smul_smul]
    have h4swap :
        ∑ p : Fin (2 * n), ∑ q : Fin (2 * n), ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            ((skewBlock2x2 n s p q : ℂ) * ((O p a * O q b : ℝ) : ℂ)) • γ.quadOp a b =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
            ((skewBlock2x2 n s p q : ℂ) * ((O p a * O q b : ℝ) : ℂ)) • γ.quadOp a b := by
      have hL :
          ∑ p : Fin (2 * n), ∑ q : Fin (2 * n), ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
              ((skewBlock2x2 n s p q : ℂ) * ((O p a * O q b : ℝ) : ℂ)) • γ.quadOp a b =
            ∑ pq : Fin (2 * n) × Fin (2 * n), ∑ ab : Fin (2 * n) × Fin (2 * n),
              ((skewBlock2x2 n s pq.1 pq.2 : ℂ) * ((O pq.1 ab.1 * O pq.2 ab.2 : ℝ) : ℂ)) •
                γ.quadOp ab.1 ab.2 := by
        simp only [Fintype.sum_prod_type]
      have hR :
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
              ((skewBlock2x2 n s p q : ℂ) * ((O p a * O q b : ℝ) : ℂ)) • γ.quadOp a b =
            ∑ ab : Fin (2 * n) × Fin (2 * n), ∑ pq : Fin (2 * n) × Fin (2 * n),
              ((skewBlock2x2 n s pq.1 pq.2 : ℂ) * ((O pq.1 ab.1 * O pq.2 ab.2 : ℝ) : ℂ)) •
                γ.quadOp ab.1 ab.2 := by
        simp only [Fintype.sum_prod_type]
      rw [hL, hR, Finset.sum_comm]
    rw [h4swap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hinner :
        ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
            ((skewBlock2x2 n s p q : ℂ) * ((O p a * O q b : ℝ) : ℂ)) • γ.quadOp a b =
          (∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
            ((skewBlock2x2 n s p q : ℂ) * ((O p a * O q b : ℝ) : ℂ))) • γ.quadOp a b := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => (Finset.sum_smul ..).symm
    rw [hinner]
    congr 1
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [← hW_rec] at hexp
  exact hexp.symm

/-- Spectral projection $P_\varepsilon = \frac{1}{2^n} \prod_{j=0}^{n-1} (I + \varepsilon_j K_j)$
onto the joint eigenspace of the canonical mode operators $K_j$ with signs $\varepsilon_j \in
\{\pm 1\}$. -/
private noncomputable def modeEigenProj {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ε : Fin n → Bool) : Matrix ι ι ℂ :=
  (((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) • modeFactorProd γ (fun j => if ε j then -1 else 1)

private theorem modeOp_mul_modeFactorProd_sign {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ε : Fin n → Bool) (k : Fin n) :
    γ.modeOp k * modeFactorProd γ (fun j => if ε j then -1 else 1) =
      ((if ε k then (-1 : ℝ) else 1 : ℝ) : ℂ) •
        modeFactorProd γ (fun j => if ε j then -1 else 1) := by
  let s : Fin n → ℝ := fun j => if ε j then -1 else 1
  have hs2 : ∀ j, s j * s j = 1 := fun j => by by_cases h : ε j <;> simp [s, h]
  have haux : ∀ (L : List (Fin n)), k ∈ L →
      γ.modeOp k * (L.map fun j => (1 : Matrix ι ι ℂ) + (s j : ℂ) • γ.modeOp j).prod =
        (s k : ℂ) • (L.map fun j => (1 : Matrix ι ι ℂ) + (s j : ℂ) • γ.modeOp j).prod := by
    intro L hk
    induction L with
    | nil => cases hk
    | cons j rest ih =>
      simp only [List.map_cons, List.prod_cons]
      by_cases hjk : j = k
      · subst hjk
        rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
          modeOp_mul_self γ j]
        have hstep : γ.modeOp j + (s j : ℂ) • (1 : Matrix ι ι ℂ) =
            (s j : ℂ) • ((1 : Matrix ι ι ℂ) + (s j : ℂ) • γ.modeOp j) := by
          rw [smul_add, smul_smul]
          have h1 : (s j : ℂ) * (s j : ℂ) = 1 := by exact_mod_cast hs2 j
          rw [h1, one_smul, add_comm]
        rw [hstep, Matrix.smul_mul]
      · have hkr : k ∈ rest := (List.mem_cons.mp hk).resolve_left (Ne.symm hjk)
        have hcomm : γ.modeOp k * ((1 : Matrix ι ι ℂ) + (s j : ℂ) • γ.modeOp j) =
            ((1 : Matrix ι ι ℂ) + (s j : ℂ) • γ.modeOp j) * γ.modeOp k := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul, modeOp_comm γ k j]
        rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ih hkr, Matrix.mul_smul]
  simpa [modeFactorProd, List.ofFn_eq_map, s] using haux (List.finRange n) (List.mem_finRange k)

private theorem sum_modeEigenProj_eq_one {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) :
    ∑ ε : Fin n → Bool, modeEigenProj γ ε = 1 := by
  simp only [modeEigenProj, ← Finset.smul_sum, modeFactorProd_eq_sum]
  rw [Finset.sum_comm]
  have hsum_sign : ∀ S : Finset (Fin n),
      ∑ ε : Fin n → Bool, ∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) =
        if S = ∅ then ((2 : ℝ) ^ n : ℂ) else 0 := by
    intro S
    by_cases hS : S = ∅
    · subst hS
      simp [Fintype.card_bool]
    · simp only [hS, ↓reduceIte]
      obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun ε => Function.update ε j0 (!ε j0)
          invFun := fun ε => Function.update ε j0 (!ε j0)
          left_inv := fun ε => by
            ext j; by_cases hj : j = j0 <;> simp [hj]
          right_inv := fun ε => by
            ext j; by_cases hj : j = j0 <;> simp [hj] }
      have hneg : ∀ ε : Fin n → Bool,
          ∏ j ∈ S, ((if flip ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) =
            -(∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ)) := by
        intro ε
        rw [← Finset.mul_prod_erase _ _ hj0, ← Finset.mul_prod_erase _ _ hj0, ← neg_mul]
        congr 1
        · by_cases h : ε j0 <;> simp [flip, h]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
          simp [flip, hne]
      have htot :
          ∑ ε : Fin n → Bool, ∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) =
            -(∑ ε : Fin n → Bool, ∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ)) := by
        calc
          ∑ ε : Fin n → Bool, ∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ)
            = ∑ ε : Fin n → Bool, ∏ j ∈ S, ((if flip ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) :=
                (Equiv.sum_comp flip _).symm
          _ = -(∑ ε : Fin n → Bool, ∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ)) := by
                simp_rw [hneg, Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * ∑ ε : Fin n → Bool,
          ∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) = 0 := by linear_combination htot
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcollapse :
      ∑ S : Finset (Fin n), ∑ ε : Fin n → Bool,
          (∏ j ∈ S, ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ)) • modeSubsetProd γ S =
        ((2 : ℝ) ^ n : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · rw [← Finset.sum_smul, hsum_sign ∅]
      have h1 : modeSubsetProd γ ∅ = 1 := by simp [modeSubsetProd, List.ofFn_eq_map]
      simp [h1]
    · intro S _ hSne
      rw [← Finset.sum_smul, hsum_sign S]
      simp [hSne]
    · intro h; exact absurd (mem_univ _) h
  rw [hcollapse, smul_smul]
  have h2ne : ((2 : ℝ) ^ n : ℂ) ≠ 0 := by positivity
  have hinv : (((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) * ((2 : ℝ) ^ n : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  rw [hinv, one_smul]

/-- **Spectrum of a quadratic Majorana Hamiltonian** (Supplemental Material Eq. (S18)):
if $O W O^T = \bigoplus_{j=0}^{n-1} \begin{pmatrix} 0 & s_j \\ -s_j & 0 \end{pmatrix}$ with
$s_j \ge 0$, then every eigenvalue of $H_W$ has the form $\sum_{j=0}^{n-1} \epsilon_j s_j$
($\epsilon_j \in \{\pm 1\}$), and conversely every such sign sum is an eigenvalue of $H_W$
(for any nonempty representation). -/
theorem quadHamiltonian_spectrum_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι) {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hW : Wᵀ = -W)
    {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    {s : Fin n → ℝ} (hform : O * W * Oᵀ = skewBlock2x2 n s) :
    Set.range (quadHamiltonian_isHermitian γ W).eigenvalues =
      { μ : ℝ | ∃ ε : Fin n → Bool, μ = ∑ j : Fin n, (if ε j then -1 else 1) * s j } := by
  let γ' := γ.transform hO
  have hH : quadHamiltonian γ W = ∑ j : Fin n, (s j : ℂ) • γ'.modeOp j :=
    quadHamiltonian_eq_sum_modeOp γ hW hO hform
  have hH_mul_P : ∀ ε : Fin n → Bool,
      quadHamiltonian γ W * modeEigenProj γ' ε =
        ((∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j : ℝ) : ℂ) • modeEigenProj γ' ε := by
    intro ε
    rw [hH, Finset.sum_mul]
    simp only [modeEigenProj, Matrix.smul_mul, Matrix.mul_smul, modeOp_mul_modeFactorProd_sign γ' ε,
      smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  ext μ
  constructor
  · rintro ⟨i, rfl⟩
    let v : ι → ℂ := ⇑((quadHamiltonian_isHermitian γ W).eigenvectorBasis i)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn : ‖(quadHamiltonian_isHermitian γ W).eigenvectorBasis i‖ = 1 :=
        (quadHamiltonian_isHermitian γ W).eigenvectorBasis.orthonormal.1 i
      have hv0 : (quadHamiltonian_isHermitian γ W).eigenvectorBasis i = 0 := by
        ext k; exact congrFun h0 k
      rw [hv0, norm_zero] at hn
      norm_num at hn
    have hv_sum : ∑ ε : Fin n → Bool, modeEigenProj γ' ε *ᵥ v = v := by
      rw [← Matrix.sum_mulVec, sum_modeEigenProj_eq_one γ', Matrix.one_mulVec]
    have hex_ε : ∃ ε : Fin n → Bool, modeEigenProj γ' ε *ᵥ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne
      rw [← hv_sum]
      exact Finset.sum_eq_zero fun ε _ => hall ε
    rcases hex_ε with ⟨ε, hPv_ne⟩
    refine ⟨ε, ?_⟩
    have heig1 : quadHamiltonian γ W *ᵥ (modeEigenProj γ' ε *ᵥ v) =
        ((∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j : ℝ) : ℂ) •
          (modeEigenProj γ' ε *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hH_mul_P ε, Matrix.smul_mulVec]
    have hcomm_HP : quadHamiltonian γ W * modeEigenProj γ' ε =
        modeEigenProj γ' ε * quadHamiltonian γ W := by
      have hP_herm : (modeEigenProj γ' ε).IsHermitian := by
        have hlam : ∀ j : Fin n, |(if ε j then (-1 : ℝ) else 1)| ≤ 1 := fun j => by
          by_cases h : ε j <;> simp [h]
        have hpsd := modeFactorProd_posSemidef γ' hlam
        rw [Matrix.IsHermitian, modeEigenProj, conjTranspose_smul, hpsd.isHermitian.eq]
        congr 1
        simp
      calc
        quadHamiltonian γ W * modeEigenProj γ' ε
          = (quadHamiltonian γ W * modeEigenProj γ' ε)ᴴ := by
              rw [hH_mul_P ε, conjTranspose_smul, hP_herm.eq, Complex.star_def, Complex.conj_ofReal]
        _ = modeEigenProj γ' ε * quadHamiltonian γ W := by
              rw [conjTranspose_mul, hP_herm.eq, (quadHamiltonian_isHermitian γ W).eq]
    have heig2 : quadHamiltonian γ W *ᵥ (modeEigenProj γ' ε *ᵥ v) =
        (((quadHamiltonian_isHermitian γ W).eigenvalues i : ℝ) : ℂ) •
          (modeEigenProj γ' ε *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hcomm_HP, ← Matrix.mulVec_mulVec,
        (quadHamiltonian_isHermitian γ W).mulVec_eigenvectorBasis i, Matrix.mulVec_smul]
      rfl
    have hdiff :
        ((((quadHamiltonian_isHermitian γ W).eigenvalues i : ℝ) : ℂ) -
          ((∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j : ℝ) : ℂ)) •
          (modeEigenProj γ' ε *ᵥ v) = 0 := by
      rw [sub_smul, ← heig2, ← heig1, sub_self]
    have hsc := (smul_eq_zero.mp hdiff).resolve_right hPv_ne
    exact_mod_cast sub_eq_zero.mp hsc
  · rintro ⟨ε, rfl⟩
    -- `modeEigenProj γ' ε` has nonzero trace `|ι| / 2^n`, hence has a nonzero column
    have hP_ne : modeEigenProj γ' ε ≠ 0 := by
      intro h0
      have htr : (modeEigenProj γ' ε).trace = 0 := by rw [h0, Matrix.trace_zero]
      have htr_pos : (modeEigenProj γ' ε).trace =
          (((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) * (Fintype.card ι : ℂ) := by
        rw [modeEigenProj, Matrix.trace_smul, smul_eq_mul, modeFactorProd_eq_sum, Matrix.trace_sum,
          Finset.sum_eq_single (∅ : Finset (Fin n))]
        · have h1 : modeSubsetProd γ' ∅ = 1 := by simp [modeSubsetProd, List.ofFn_eq_map]
          simp [h1]
        · intro S _ hSne
          rw [Matrix.trace_smul, smul_eq_mul,
            trace_modeSubsetProd_eq_zero γ' (Finset.nonempty_iff_ne_empty.mpr hSne), mul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [htr_pos] at htr
      have h1 : (((2 : ℝ) ^ n : ℝ)⁻¹ : ℂ) ≠ 0 := by positivity
      have h2 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact absurd htr (mul_ne_zero h1 h2)
    have hex_col : ∃ k : ι, modeEigenProj γ' ε *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hP_ne
      ext r k
      have := congrFun (hall k) r
      simpa [Matrix.mulVec_single] using this
    rcases hex_col with ⟨k, hv_ne⟩
    set w := modeEigenProj γ' ε *ᵥ Pi.single k 1
    have hw_eig : quadHamiltonian γ W *ᵥ w =
        ((∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j : ℝ) : ℂ) • w := by
      rw [Matrix.mulVec_mulVec, hH_mul_P ε, Matrix.smul_mulVec]
    -- Show `μ ∈ spectrum ℂ (quadHamiltonian γ W)`, then use `IsHermitian.spectrum_eq_image_range`.
    have hmem_spec : ((∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j : ℝ) : ℂ) ∈
        spectrum ℂ (quadHamiltonian γ W) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
      intro hunit
      have hker : (algebraMap ℂ (Matrix ι ι ℂ)
          ((∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j : ℝ) : ℂ) -
          quadHamiltonian γ W) *ᵥ w = 0 := by
        rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, hw_eig, sub_self]
      have hinv := Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hker
      exact hv_ne hinv
    rw [(quadHamiltonian_isHermitian γ W).spectrum_eq_image_range] at hmem_spec
    rcases hmem_spec with ⟨x, ⟨i, rfl⟩, hx⟩
    have hx' : (quadHamiltonian_isHermitian γ W).eigenvalues i =
        ∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j :=
      Complex.ofReal_injective hx
    exact ⟨i, hx'⟩

/-- **Largest eigenvalue and expectation bound for quadratic Majorana Hamiltonians**
(Supplemental Material Eq. (S18)): if $O W O^T = \bigoplus_j \begin{pmatrix} 0 & s_j \\
-s_j & 0 \end{pmatrix}$ with $s_j \ge 0$, then $\mathrm{Tr}(\rho H_W) \le \sum_j s_j$
for every density matrix $\rho$, with equality attained by a fermionic Gaussian state. -/
theorem re_trace_mul_quadHamiltonian_le {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hW : Wᵀ = -W)
    {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hform : O * W * Oᵀ = skewBlock2x2 n s)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (ρ * quadHamiltonian γ W).trace.re ≤ ∑ j : Fin n, s j := by
  rw [quadHamiltonian_eq_sum_modeOp γ hW hO hform, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 := abs_re_trace_mul_le_one_of_binary hρ
    (modeOp_isHermitian (γ.transform hO) j) (modeOp_mul_self (γ.transform hO) j)
  have h2 : (ρ * (γ.transform hO).modeOp j).trace.re ≤ 1 := (abs_le.mp h1).2
  nlinarith [hs j]

/-- **Operator norm of a quadratic Majorana Hamiltonian** (Supplemental Material Eq. (S18) &
Eq. (S34)): $\|H_W\|_{\mathrm{op}} = \sum_{j=0}^{n-1} s_j$ for any real skew-symmetric $W$ with
nonnegative canonical block magnitudes $s_j \ge 0$. -/
theorem l2_opNorm_quadHamiltonian_eq_sum {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (γ : MajoranaSystem n ι) {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hW : Wᵀ = -W)
    {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (hform : O * W * Oᵀ = skewBlock2x2 n s) :
    ‖quadHamiltonian γ W‖ = ∑ j : Fin n, s j := by
  have hH := quadHamiltonian_isHermitian γ W
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  have hspec := quadHamiltonian_spectrum_eq γ hW hO hform
  have hsum_nn : 0 ≤ ∑ j : Fin n, s j := Finset.sum_nonneg fun j _ => hs j
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hsum_nn]
    intro i
    have hi : hH.eigenvalues i ∈ Set.range hH.eigenvalues := ⟨i, rfl⟩
    rw [hspec] at hi
    rcases hi with ⟨ε, hε⟩
    rw [Real.norm_eq_abs, hε]
    calc
      |∑ j : Fin n, (if ε j then (-1 : ℝ) else 1) * s j|
        ≤ ∑ j : Fin n, |(if ε j then (-1 : ℝ) else 1) * s j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, s j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : ε j <;> simp [h, abs_of_nonneg (hs j)]
  · have hmem : (∑ j : Fin n, s j) ∈ Set.range hH.eigenvalues := by
      rw [hspec]
      refine ⟨fun _ => false, by simp⟩
    rcases hmem with ⟨i, hi⟩
    calc
      ∑ j : Fin n, s j = |hH.eigenvalues i| := by rw [hi, abs_of_nonneg hsum_nn]
      _ = ‖hH.eigenvalues i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖hH.eigenvalues‖ := norm_le_pi_norm hH.eigenvalues i

end Papers.arxiv_2608_25151
