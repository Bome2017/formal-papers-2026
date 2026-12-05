module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_03061.Comparison
public import Papers.arxiv_2609_03061.ConleyZehnderNormalForm

import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Matrix.PosDef

/-!
# Conley–Zehnder Block Evaluation and Reindex/Block-Sum Commutation

This module proves the structural commutation and block-evaluation lemmas used in the
Conley–Zehnder normal-form comparison theorems (`Theorem \ref{thmlast}` and `Theorem \ref{thmgen2}`)
of Section 6 in Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms:

* `loxodromicBlockCount`: counts complex loxodromic quadruples `(λ, λ⁻¹, star λ, (star λ)⁻¹)` via
  the characteristic polynomial roots with `‖z‖ < 1` and `0 < z.im`.
* Unitary retraction, Iwasawa deformation, and spectral endpoint corrections commute with
  `symplecticReindex` and `symplecticDiamond` / `symplecticBlockSum`.
* Block-by-block evaluation on `IsCZStandardBlockSum`: `hzMaslovIndex 0 1 (iwasawaDeform B) = 0`
  and `hzEndpointCorrection (K(G[B])) - clmEndpointCorrection G[B] = -(loxodromicBlockCount B)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set Topology
open Matrix.UnitaryGroup (coe_detCircle coe_souriau detCircle detCircle_souriau souriau)
open TauCeti (coe_unitaryTorusHom exists_isConj_unitaryTorusHom unitaryTorusHom)
open scoped _root_.ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real unitInterval

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealCZBE {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Loxodromic Block Count and Elementary Block Spectra -/

section LoxodromicCount

lemma map_ofReal_mul_czc {m l p : Type*} [Fintype l] (A : Matrix m l ℝ)
    (B : Matrix l p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

lemma roots_four_linear_factors (a b c d : ℂ) :
    ((X - C a) * (X - C b) * ((X - C c) * (X - C d))).roots = ({a, b, c, d} : Multiset ℂ) := by
  rw [Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add]

/-- Number of loxodromic Type 3 quadruples `(λ, λ⁻¹, star λ, (star λ)⁻¹)` of `M ∈ Sp(2n, ℝ)`,
counted as the number of complex eigenvalues `z` of `M` satisfying `‖z‖ < 1` and `0 < z.im`. -/
def loxodromicBlockCount {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : ℕ := by
  classical
  exact ((M.1.map Complex.ofReal).charpoly.roots.filter
    (fun z : ℂ ↦ ‖z‖ < 1 ∧ 0 < z.im)).card

theorem loxodromicBlockCount_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    loxodromicBlockCount M = by
      classical
      exact ((M.1.map Complex.ofReal).charpoly.roots.filter
        (fun z : ℂ ↦ ‖z‖ < 1 ∧ 0 < z.im)).card := by
  classical rfl

@[simp]
theorem loxodromicBlockCount_conj {n : Type*} [Fintype n] [DecidableEq n]
    (N M : Matrix.symplecticGroup n ℝ) :
    loxodromicBlockCount (N * M * N⁻¹) = loxodromicBlockCount M := by
  have hcp : ((N * M * N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal).charpoly =
      (M.1.map Complex.ofReal).charpoly := by
    have hmul : ((N * M * N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal) =
        (N.1.map Complex.ofReal) * (M.1.map Complex.ofReal) *
          ((N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal) := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_ofReal_mul_czc, map_ofReal_mul_czc]
    have hinv : ((N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal) *
        (N.1.map Complex.ofReal) = 1 := by
      rw [← map_ofReal_mul_czc]
      have h1 : (N⁻¹ : Matrix.symplecticGroup n ℝ).1 * N.1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel N)
      rw [h1]
      exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
    rw [hmul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [loxodromicBlockCount_def, loxodromicBlockCount_def, hcp]

theorem loxodromicBlockCount_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    loxodromicBlockCount (symplecticReindex e M) = loxodromicBlockCount M := by
  have hmat : ((symplecticReindex e M).1.map Complex.ofReal) =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) (M.1.map Complex.ofReal) := by
    ext i j; simp [coe_symplecticReindex, Matrix.reindex_apply]
  rw [loxodromicBlockCount_def, loxodromicBlockCount_def, hmat, Matrix.charpoly_reindex]

theorem charpoly_symplecticDiamond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix.symplecticGroup n ℝ) (B : Matrix.symplecticGroup m ℝ) :
    ((symplecticDiamond A B).1.map Complex.ofReal).charpoly =
      (A.1.map Complex.ofReal).charpoly * (B.1.map Complex.ofReal).charpoly := by
  have hmat : ((symplecticDiamond A B).1.map Complex.ofReal) =
      Matrix.reindex (Equiv.sumSumSumComm n m n m).symm (Equiv.sumSumSumComm n m n m).symm
        (Matrix.fromBlocks (A.1.map Complex.ofReal) 0 0 (B.1.map Complex.ofReal)) := by
    ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
      simp [coe_symplecticDiamond, Matrix.symplecticSum_def, Matrix.reindex_apply,
        Equiv.sumSumSumComm]
  rw [hmat, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]

theorem loxodromicBlockCount_symplecticDiamond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix.symplecticGroup n ℝ) (B : Matrix.symplecticGroup m ℝ) :
    loxodromicBlockCount (symplecticDiamond A B) =
      loxodromicBlockCount A + loxodromicBlockCount B := by
  classical
  have hne : (A.1.map Complex.ofReal).charpoly * (B.1.map Complex.ofReal).charpoly ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [loxodromicBlockCount_def, loxodromicBlockCount_def, loxodromicBlockCount_def,
    charpoly_symplecticDiamond, Polynomial.roots_mul hne, Multiset.filter_add, Multiset.card_add]

theorem loxodromicBlockCount_symplecticBlockSum {k m : ℕ}
    (A : Matrix.symplecticGroup (Fin k) ℝ) (B : Matrix.symplecticGroup (Fin m) ℝ) :
    loxodromicBlockCount (symplecticBlockSum A B) =
      loxodromicBlockCount A + loxodromicBlockCount B := by
  rw [show symplecticBlockSum A B =
      symplecticReindex finSumFinEquiv (symplecticDiamond A B) from rfl,
    loxodromicBlockCount_symplecticReindex, loxodromicBlockCount_symplecticDiamond]

theorem loxodromicBlockCount_fin_zero (M : Matrix.symplecticGroup (Fin 0) ℝ) :
    loxodromicBlockCount M = 0 := by
  classical
  rw [loxodromicBlockCount_def, Matrix.charpoly_isEmpty]
  simp

theorem loxodromicBlockCount_fin_one (M : Matrix.symplecticGroup (Fin 1) ℝ) :
    loxodromicBlockCount M = 0 := by
  classical
  rw [loxodromicBlockCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz hcond
  have hsc : star z ∈ (M.1.map Complex.ofReal).charpoly.roots := star_mem_roots_symplectic M hz
  have hinv : z⁻¹ ∈ (M.1.map Complex.ofReal).charpoly.roots := inv_mem_roots_symplectic M hz
  have hs_inv : (star z)⁻¹ ∈ (M.1.map Complex.ofReal).charpoly.roots :=
    star_inv_mem_roots_symplectic M hz
  have hz0 : z ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M (h ▸ hz)
  have hne1 : z ≠ star z := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith [hcond.2]
  have hnorm_lt (u v : ℂ) (hu : ‖u‖ = ‖z‖) (hv : ‖v‖ = ‖z‖⁻¹) : u ≠ v := fun h ↦ by
    have hn : ‖z‖ = ‖z‖⁻¹ := hu.symm.trans ((congrArg norm h).trans hv)
    have hsq : ‖z‖ * ‖z‖ = 1 := by nth_rw 2 [hn]; exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0)
    nlinarith [hcond.1, norm_nonneg z]
  have hne2 : z ≠ z⁻¹ := hnorm_lt z z⁻¹ rfl (norm_inv z)
  have hne3 : z ≠ (star z)⁻¹ := hnorm_lt z (star z)⁻¹ rfl (by rw [norm_inv, norm_star])
  have hne4 : star z ≠ z⁻¹ := hnorm_lt (star z) z⁻¹ (norm_star z) (norm_inv z)
  have hne5 : star z ≠ (star z)⁻¹ :=
    hnorm_lt (star z) (star z)⁻¹ (norm_star z) (by rw [norm_inv, norm_star])
  have hne6 : z⁻¹ ≠ (star z)⁻¹ := fun h ↦ hne1 (inv_injective h)
  have hsub : ({z, star z, z⁻¹, (star z)⁻¹} : Finset ℂ) ⊆
      (M.1.map Complex.ofReal).charpoly.roots.toFinset := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Multiset.mem_toFinset]
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({z, star z, z⁻¹, (star z)⁻¹} : Finset ℂ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne1, hne2, hne3⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne4, hne5⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne6),
      Finset.card_singleton]
  have hle : (M.1.map Complex.ofReal).charpoly.roots.toFinset.card ≤ 2 := by
    refine le_trans (Multiset.toFinset_card_le _) ?_
    refine le_trans (Polynomial.card_roots' _) ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]
  have h4le2 := hcard4 ▸ (Finset.card_le_card hsub).trans hle
  omega

theorem loxodromicBlockCount_czHyperbolicBlock (β : ℝ) (hβ : β ≠ 0) :
    loxodromicBlockCount (czHyperbolicBlock β hβ) = 0 :=
  loxodromicBlockCount_fin_one _

theorem loxodromicBlockCount_czEllipticBlock (α : ℝ) :
    loxodromicBlockCount (czEllipticBlock α) = 0 :=
  loxodromicBlockCount_fin_one _

lemma trace_rotMat2_ofReal (θ : ℝ) :
    ((rotMat2 θ).map Complex.ofReal).trace =
      (Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp [trace, diag, Fin.sum_univ_two, rotMat2_def]
  · simp [trace, diag, Fin.sum_univ_two, rotMat2_def]

lemma det_rotMat2_ofReal (θ : ℝ) :
    ((rotMat2 θ).map Complex.ofReal).det =
      (Circle.exp θ : ℂ) * (Circle.exp (-θ) : ℂ) := by
  rw [det_fin_two, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
    Circle.coe_one]
  simp only [Matrix.map_apply, rotMat2_def, of_apply, cons_val_zero, cons_val_one]
  norm_cast
  linarith [Real.cos_sq_add_sin_sq θ]

lemma charpoly_rotMat2_ofReal (θ : ℝ) :
    ((rotMat2 θ).map Complex.ofReal).charpoly =
      (X - C (Circle.exp θ : ℂ)) * (X - C (Circle.exp (-θ) : ℂ)) := by
  rw [charpoly_fin_two, trace_rotMat2_ofReal, det_rotMat2_ofReal, map_add, map_mul]
  ring

lemma charpoly_czLoxodromicBlock (r θ : ℝ) (hr : r ≠ 0) :
    ((czLoxodromicBlock r θ hr).1.map Complex.ofReal).charpoly =
      (X - C ((r : ℂ) * Circle.exp θ)) * (X - C ((r : ℂ) * Circle.exp (-θ))) *
        ((X - C (((r⁻¹ : ℝ) : ℂ) * Circle.exp θ)) *
          (X - C (((r⁻¹ : ℝ) : ℂ) * Circle.exp (-θ)))) := by
  have hmap : (czLoxodromicBlock r θ hr).1.map Complex.ofReal =
      Matrix.fromBlocks ((r : ℂ) • (rotMat2 θ).map Complex.ofReal) 0 0
        (((r⁻¹ : ℝ) : ℂ) • (rotMat2 θ).map Complex.ofReal) := by
    ext (i | i) (j | j) <;> simp [coe_czLoxodromicBlock, Complex.real_smul]
  have hsmul (c : ℝ) : ((c : ℂ) • (rotMat2 θ).map Complex.ofReal).charpoly =
      (X - C ((c : ℂ) * Circle.exp θ)) * (X - C ((c : ℂ) * Circle.exp (-θ))) := by
    rw [charpoly_fin_two]
    have htr : ((c : ℂ) • (rotMat2 θ).map Complex.ofReal).trace =
        (c : ℂ) * Circle.exp θ + (c : ℂ) * Circle.exp (-θ) := by
      rw [Matrix.trace_smul, smul_eq_mul, trace_rotMat2_ofReal, mul_add]
    have hdet : ((c : ℂ) • (rotMat2 θ).map Complex.ofReal).det =
        ((c : ℂ) * Circle.exp θ) * ((c : ℂ) * Circle.exp (-θ)) := by
      rw [Matrix.det_smul, Fintype.card_fin, det_rotMat2_ofReal]
      ring
    rw [htr, hdet]
    simp only [map_add, map_mul]
    ring
  rw [hmap, Matrix.charpoly_fromBlocks_zero₂₁, hsmul r, hsmul r⁻¹]

theorem loxodromicBlockCount_czLoxodromicBlock {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : Real.sin θ ≠ 0) :
    loxodromicBlockCount (czLoxodromicBlock r θ hr0.ne') = 1 := by
  classical
  let z₁ : ℂ := (r : ℂ) * Circle.exp θ
  let z₂ : ℂ := (r : ℂ) * Circle.exp (-θ)
  let z₃ : ℂ := ((r⁻¹ : ℝ) : ℂ) * Circle.exp θ
  let z₄ : ℂ := ((r⁻¹ : ℝ) : ℂ) * Circle.exp (-θ)
  have hroots : ((czLoxodromicBlock r θ hr0.ne').1.map Complex.ofReal).charpoly.roots =
      ({z₁, z₂, z₃, z₄} : Multiset ℂ) := by
    rw [charpoly_czLoxodromicBlock r θ hr0.ne']
    exact roots_four_linear_factors z₁ z₂ z₃ z₄
  have hz1_norm : ‖z₁‖ < 1 := by
    simp [z₁, Real.norm_of_nonneg hr0.le, hr1]
  have hz2_norm : ‖z₂‖ < 1 := by
    simp [z₂, Real.norm_of_nonneg hr0.le, hr1]
  have hz3_norm : ¬‖z₃‖ < 1 := by
    have hinv : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
    simp [z₃, abs_of_pos hr0]
    linarith
  have hz4_norm : ¬‖z₄‖ < 1 := by
    have hinv : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
    simp [z₄, abs_of_pos hr0]
    linarith
  have hz1_im : z₁.im = r * Real.sin θ := by
    simp [z₁, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  have hz2_im : z₂.im = -(r * Real.sin θ) := by
    rw [show z₂ = (r : ℂ) * (Circle.exp (-θ) : ℂ) from rfl, Circle.coe_exp, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  rw [loxodromicBlockCount_def, hroots]
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  rcases lt_or_gt_of_ne hsin with hneg | hpos
  · have h1 : ¬(‖z₁‖ < 1 ∧ 0 < z₁.im) := fun h ↦ by linarith [mul_neg_of_pos_of_neg hr0 hneg, h.2]
    have h2 : ‖z₂‖ < 1 ∧ 0 < z₂.im := ⟨hz2_norm, by rw [hz2_im]; nlinarith⟩
    simp [h1, h2, hz3_norm, hz4_norm]
  · have h1 : ‖z₁‖ < 1 ∧ 0 < z₁.im := ⟨hz1_norm, by rw [hz1_im]; positivity⟩
    have h2 : ¬(‖z₂‖ < 1 ∧ 0 < z₂.im) := fun h ↦ by linarith [mul_pos hr0 hpos, h.2]
    simp [h1, h2, hz3_norm, hz4_norm]

end LoxodromicCount

/-! ### 2. Uniqueness of Iwasawa Factors and Block-Sum / Reindex Commutation -/

section BlockCommutation

private lemma unitary_realify_mul_iwasawa_blocks {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (R R' α : Matrix n n ℝ) :
    ((unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R' *
        Matrix.fromBlocks 1 α 0 1).toBlocks₁₁ = (U : Matrix n n ℂ).map Complex.re * R ∧
      ((unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R' *
        Matrix.fromBlocks 1 α 0 1).toBlocks₂₁ = (U : Matrix n n ℂ).map Complex.im * R := by
  have hU : (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.fromBlocks ((U : Matrix n n ℂ).map Complex.re) (-((U : Matrix n n ℂ).map Complex.im))
        ((U : Matrix n n ℂ).map Complex.im) ((U : Matrix n n ℂ).map Complex.re) := by
    ext (i | i) (j | j) <;> simp [coe_unitaryInclusion, realify_apply_inl_inl,
      realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
  rw [hU, fromBlocks_multiply, fromBlocks_multiply]
  simp

private lemma ofReal_toBlocks_of_iwasawa {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ} {U : Matrix.unitaryGroup n ℂ} {R R' α : Matrix n n ℝ}
    (hM : M.1 = (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R' *
      Matrix.fromBlocks 1 α 0 1) :
    M.1.toBlocks₁₁.map Complex.ofReal + Complex.I • M.1.toBlocks₂₁.map Complex.ofReal =
      (U : Matrix n n ℂ) * R.map Complex.ofReal := by
  have hb := unitary_realify_mul_iwasawa_blocks U R R' α
  rw [← hM] at hb
  rw [hb.1, hb.2, map_ofReal_mul_czc, map_ofReal_mul_czc, ← smul_mul_assoc, ← add_mul]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm Complex.I]
  exact Complex.re_add_im _

lemma eq_iwasawa_factors_of_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ} {U : Matrix.unitaryGroup n ℂ} {R α : Matrix n n ℝ}
    (hR : R.PosDef)
    (hM : M.1 = (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R⁻¹ *
      Matrix.fromBlocks 1 α 0 1) :
    unitaryRetract M = U ∧ gramBlock M.1 = R * R ∧ gramBlock M.1 ^ (1 / 2 : ℝ) = R ∧
      symmShearBlock M.1 = α := by
  set U₀ := unitaryRetract M
  set R₀ := gramBlock M.1 ^ (1 / 2 : ℝ)
  set R₀' := gramBlock M.1 ^ (-(1 / 2 : ℝ))
  set α₀ := symmShearBlock M.1
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  have hR₀_pos : R₀.PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ (1 / 2 : ℝ) hH)
  have hR₀_sq : R₀ * R₀ = gramBlock M.1 := by
    rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hH.isUnit]
    norm_num [CFC.rpow_one _ hH.nonneg]
  have hR₀_inv : R₀' * R₀ = 1 := by
    rw [← CFC.rpow_add (x := -(1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hH.isUnit]
    norm_num [CFC.rpow_zero _ hH.nonneg]
  have hiw0 : M.1 = (unitaryInclusion U₀ : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
      Matrix.fromBlocks R₀ 0 0 R₀' * Matrix.fromBlocks 1 α₀ 0 1 := by
    have hiw := congrArg Subtype.val (iwasawa_decomposition M)
    simpa only [Submonoid.coe_mul, coe_iwasawaDiag, coe_iwasawaUnipotent] using hiw
  have hZ0 := ofReal_toBlocks_of_iwasawa hiw0
  have hZ1 := ofReal_toBlocks_of_iwasawa hM
  have hZeq : (U₀ : Matrix n n ℂ) * R₀.map Complex.ofReal =
      (U : Matrix n n ℂ) * R.map Complex.ofReal :=
    hZ0.symm.trans hZ1
  have hHerm_ofReal {A : Matrix n n ℝ} (hA : A.PosDef) :
      (A.map Complex.ofReal)ᴴ = A.map Complex.ofReal := by
    have hT : Aᵀ = A := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.1.eq
    ext i j; simpa using congrFun (congrFun hT i) j
  have hU₀u : (U₀ : Matrix n n ℂ)ᴴ * (U₀ : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U₀.2
  have hUu : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 U.2
  have hsqC : ((R₀ * R₀).map Complex.ofReal) = ((R * R).map Complex.ofReal) := by
    calc (R₀ * R₀).map Complex.ofReal
        = (R₀.map Complex.ofReal)ᴴ * ((U₀ : Matrix n n ℂ)ᴴ * (U₀ : Matrix n n ℂ)) *
            R₀.map Complex.ofReal := by
          rw [hU₀u, Matrix.mul_one, hHerm_ofReal hR₀_pos, map_ofReal_mul_czc]
      _ = ((U₀ : Matrix n n ℂ) * R₀.map Complex.ofReal)ᴴ *
            ((U₀ : Matrix n n ℂ) * R₀.map Complex.ofReal) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((U : Matrix n n ℂ) * R.map Complex.ofReal)ᴴ *
            ((U : Matrix n n ℂ) * R.map Complex.ofReal) := by rw [hZeq]
      _ = (R.map Complex.ofReal)ᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            R.map Complex.ofReal := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (R * R).map Complex.ofReal := by
          rw [hUu, Matrix.mul_one, hHerm_ofReal hR, map_ofReal_mul_czc]
  have hsqR : R₀ * R₀ = R * R :=
    Matrix.ext fun i j ↦ Complex.ofReal_injective (congrFun (congrFun hsqC i) j)
  have hR_eq : R₀ = R := by
    have hs1 : CFC.sqrt (R * R) = R₀ :=
      CFC.sqrt_unique hsqR (nonneg_iff_posSemidef.2 hR₀_pos.posSemidef)
    have hs2 : CFC.sqrt (R * R) = R :=
      CFC.sqrt_unique rfl (nonneg_iff_posSemidef.2 hR.posSemidef)
    exact hs1.symm.trans hs2
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR.isUnit
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR'_eq : R₀' = R⁻¹ := by
    calc R₀' = R₀' * (R₀ * R⁻¹) := by rw [hR_eq, hR_mul_inv, Matrix.mul_one]
      _ = (R₀' * R₀) * R⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = R⁻¹ := by rw [hR₀_inv, Matrix.one_mul]
  have hRC_unit : IsUnit (R.map Complex.ofReal) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdm : (R.map Complex.ofReal).det = (R.det : ℂ) := by
      simpa [Complex.ofRealHom] using (RingHom.map_det Complex.ofRealHom R).symm
    rw [hdm, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
    exact hR.det_pos.ne'
  have hU_eq : U₀ = U := by
    refine Subtype.ext ?_
    rw [hR_eq] at hZeq
    exact hRC_unit.mul_right_cancel hZeq
  have hUnip_eq : Matrix.fromBlocks (1 : Matrix n n ℝ) α₀ 0 (1 : Matrix n n ℝ) =
      Matrix.fromBlocks (1 : Matrix n n ℝ) α 0 (1 : Matrix n n ℝ) := by
    have hK_unit : IsUnit (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det (unitaryInclusion U).2)
    have hD_unit : IsUnit (Matrix.fromBlocks R 0 0 R⁻¹) :=
      ⟨⟨Matrix.fromBlocks R 0 0 R⁻¹, Matrix.fromBlocks R⁻¹ 0 0 R,
        by simp [fromBlocks_multiply, hR_mul_inv, hR_inv_mul, fromBlocks_one],
        by simp [fromBlocks_multiply, hR_mul_inv, hR_inv_mul, fromBlocks_one]⟩, rfl⟩
    have hfb : (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R⁻¹ *
          Matrix.fromBlocks 1 α₀ 0 1 =
        (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R⁻¹ *
          Matrix.fromBlocks 1 α 0 1 := by
      conv_lhs => rw [← hU_eq, ← hR'_eq, ← hR_eq, ← hiw0, hM]
    exact (hK_unit.mul hD_unit).mul_left_cancel hfb
  have hα_eq : α₀ = α := by
    have := congrArg Matrix.toBlocks₁₂ hUnip_eq
    simpa [toBlocks_fromBlocks₁₂] using this
  exact ⟨hU_eq, hR₀_sq.symm.trans hsqR, hR_eq, hα_eq⟩

private lemma reindex_rpow {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {P : Matrix m m ℝ} (hP : P.PosDef) (s : ℝ) :
    (Matrix.reindex e e P) ^ s = Matrix.reindex e e (P ^ s) := by
  let +nondep : NormedAlgebra ℚ (Matrix m m ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let φ : Matrix m m ℝ →⋆ₐ[ℝ] Matrix n n ℝ :=
    { toAlgHom := Matrix.reindexAlgEquiv ℝ ℝ e
      map_star' := fun A ↦ by
        change (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ
        exact (Matrix.conjTranspose_reindex e e A).symm }
  have hφ_cont : Continuous φ := by
    refine continuous_matrix fun i j ↦ ?_
    change Continuous fun A : Matrix m m ℝ ↦ A (e.symm i) (e.symm j)
    fun_prop
  have hPe_pos : (Matrix.reindex e e P).PosDef := hP.submatrix e.symm.injective
  have hlog : cfc Real.log (Matrix.reindex e e P) = Matrix.reindex e e (cfc Real.log P) := by
    change cfc Real.log (φ P) = φ (cfc Real.log P)
    refine (φ.map_cfc Real.log P (fun x hx ↦ ?_) hφ_cont hP.isHermitian hPe_pos.isHermitian).symm
    have hpos : 0 < x := (Matrix.isStrictlyPositive_iff_posDef.2 hP).spectrum_pos hx
    exact Real.continuousAt_log hpos.ne' |>.continuousWithinAt
  rw [hPe_pos.rpow_eq_exp_smul_cfc_log s, hP.rpow_eq_exp_smul_cfc_log s, hlog]
  change NormedSpace.exp (φ (s • cfc Real.log P)) = φ (NormedSpace.exp (s • cfc Real.log P))
  exact (NormedSpace.map_exp φ hφ_cont _).symm

private lemma fromBlocks_posDef {k m : Type*}
    {A : Matrix k k ℝ} {B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  have hAT : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.1.eq
  have hBT : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB.1.eq
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;>
      simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact congrFun (congrFun hAT i) j
    · exact congrFun (congrFun hBT i) j
  · let x₁ : k →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
    let x₂ : m →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
    have hsplit : x = x₁.mapDomain Sum.inl + x₂.mapDomain Sum.inr := by
      ext (i | j)
      · simp [x₁, x₂, Finsupp.mapDomain_apply, Sum.inl_injective]
      · simp [x₁, x₂, Finsupp.mapDomain_apply, Sum.inr_injective]
    have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * Matrix.fromBlocks A 0 0 B i j * xj) =
        (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) +
          (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * B i j * xj) := by
      nth_rw 1 2 [hsplit]
      have haddL (f : k ⊕ m → ℝ → ℝ) (hf0 : ∀ p, f p 0 = 0)
          (hfa : ∀ p a b, f p (a + b) = f p a + f p b) :
          (x₁.mapDomain Sum.inl + x₂.mapDomain Sum.inr).sum f =
            x₁.sum (fun i a ↦ f (.inl i) a) + x₂.sum (fun i a ↦ f (.inr i) a) := by
        rw [Finsupp.sum_add_index' hf0 hfa, Finsupp.sum_mapDomain_index hf0 hfa,
          Finsupp.sum_mapDomain_index hf0 hfa]
      rw [haddL _ (fun _ ↦ by simp) (fun p a b ↦ by
        change ∑ j ∈ _, star (a + b) * _ * _ = (∑ j ∈ _, _) + (∑ j ∈ _, _)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_trivial]; ring)]
      have hL1 : (x₁.sum fun i a ↦ (x₁.mapDomain Sum.inl + x₂.mapDomain Sum.inr).sum fun j xj ↦
            star a * Matrix.fromBlocks A 0 0 B (.inl i) j * xj) =
          x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj := by
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [haddL _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp
      have hL2 : (x₂.sum fun i a ↦ (x₁.mapDomain Sum.inl + x₂.mapDomain Sum.inr).sum fun j xj ↦
            star a * Matrix.fromBlocks A 0 0 B (.inr i) j * xj) =
          x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * B i j * xj := by
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [haddL _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp
      rw [hL1, hL2]
    rw [hsum_eq]
    by_cases h1 : x₁ = 0
    · have h2 : x₂ ≠ 0 := fun h ↦ hx (by simp [hsplit, h1, h])
      simpa [h1] using hB.2 h2
    · exact add_pos_of_pos_of_nonneg (hA.2 h1) (hB.posSemidef.2 x₂)

private lemma fromBlocks_rpow {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {A : Matrix k k ℝ} {B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (s : ℝ) :
    (Matrix.fromBlocks A 0 0 B) ^ s = Matrix.fromBlocks (A ^ s) 0 0 (B ^ s) := by
  let +nondep : NormedAlgebra ℚ (Matrix k k ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix m m ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (k ⊕ m) (k ⊕ m) ℝ) := .restrictScalars ℚ ℝ _
  let φ : (Matrix k k ℝ × Matrix m m ℝ) →ₐ[ℝ] Matrix (k ⊕ m) (k ⊕ m) ℝ :=
    { toFun := fun p ↦ Matrix.fromBlocks p.1 0 0 p.2
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun p q ↦ by simp [fromBlocks_multiply]
      map_zero' := by simp [fromBlocks_zero]
      map_add' := fun p q ↦ by simp [fromBlocks_add]
      commutes' := fun r ↦ by
        ext (i | i) (j | j) <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }
  have hφ_cont : Continuous φ := by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · change Continuous fun p : Matrix k k ℝ × Matrix m m ℝ ↦ p.1 i j; fun_prop
    · exact continuous_const
    · exact continuous_const
    · change Continuous fun p : Matrix k k ℝ × Matrix m m ℝ ↦ p.2 i j; fun_prop
  let LA := cfc Real.log A
  let LB := cfc Real.log B
  have hLA_herm : LA.IsHermitian := cfc_predicate Real.log A
  have hLB_herm : LB.IsHermitian := cfc_predicate Real.log B
  have hLAB_herm : (Matrix.fromBlocks LA 0 0 LB).IsHermitian := by
    have hAT : LAᵀ = LA := by simpa [Matrix.IsHermitian] using hLA_herm.eq
    have hBT : LBᵀ = LB := by simpa [Matrix.IsHermitian] using hLB_herm.eq
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j) <;>
      simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact congrFun (congrFun hAT i) j
    · exact congrFun (congrFun hBT i) j
  have hexp_L : NormedSpace.exp (Matrix.fromBlocks LA 0 0 LB) = Matrix.fromBlocks A 0 0 B := by
    have hexp_p : NormedSpace.exp (LA, LB) = (NormedSpace.exp LA, NormedSpace.exp LB) :=
      Prod.ext (Prod.fst_exp (LA, LB)) (Prod.snd_exp (LA, LB))
    have hmap := NormedSpace.map_exp φ hφ_cont (LA, LB)
    rw [hexp_p] at hmap
    dsimp [φ] at hmap
    rw [← hmap, hA.exp_cfc_log, hB.exp_cfc_log]
  have hlog_fb : cfc Real.log (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks LA 0 0 LB := by
    rw [← hexp_L]
    exact hLAB_herm.cfc_log_exp
  have hfb_pos := fromBlocks_posDef hA hB
  rw [hfb_pos.rpow_eq_exp_smul_cfc_log s, hA.rpow_eq_exp_smul_cfc_log s,
    hB.rpow_eq_exp_smul_cfc_log s, hlog_fb]
  have hs_eq : s • Matrix.fromBlocks LA 0 0 LB = φ (s • LA, s • LB) := by
    simp [φ, fromBlocks_smul]
  have hexp_s : NormedSpace.exp (s • LA, s • LB) =
      (NormedSpace.exp (s • LA), NormedSpace.exp (s • LB)) :=
    Prod.ext (Prod.fst_exp (s • LA, s • LB)) (Prod.snd_exp (s • LA, s • LB))
  have hmap_s := NormedSpace.map_exp φ hφ_cont (s • LA, s • LB)
  rw [hexp_s] at hmap_s
  rw [hs_eq, ← hmap_s]
  rfl

lemma iwasawa_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    (unitaryRetract (symplecticReindex e M) : Matrix n n ℂ) =
        Matrix.reindex e e (unitaryRetract M : Matrix m m ℂ) ∧
      gramBlock (symplecticReindex e M).1 = Matrix.reindex e e (gramBlock M.1) ∧
      symmShearBlock (symplecticReindex e M).1 = Matrix.reindex e e (symmShearBlock M.1) := by
  let U : Matrix.unitaryGroup n ℂ := ⟨Matrix.reindex e e (unitaryRetract M : Matrix m m ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
    change (Matrix.reindexAlgEquiv ℂ ℂ e (unitaryRetract M : Matrix m m ℂ)ᴴ) *
      Matrix.reindexAlgEquiv ℂ ℂ e (unitaryRetract M : Matrix m m ℂ) = 1
    rw [← map_mul]
    simpa [Matrix.star_eq_conjTranspose] using congrArg (Matrix.reindexAlgEquiv ℂ ℂ e)
      (Matrix.mem_unitaryGroup_iff'.1 (unitaryRetract M).2)⟩
  let R : Matrix n n ℝ := Matrix.reindex e e (gramBlock M.1 ^ (1 / 2 : ℝ))
  let α : Matrix n n ℝ := Matrix.reindex e e (symmShearBlock M.1)
  have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock M.2)
  have hR_m : (gramBlock M.1 ^ (1 / 2 : ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ (1 / 2 : ℝ) hH)
  have hR_pos : R.PosDef := hR_m.submatrix e.symm.injective
  have hR_inv : R⁻¹ = Matrix.reindex e e (gramBlock M.1 ^ (-(1 / 2 : ℝ))) := by
    refine Matrix.inv_eq_right_inv ?_
    change Matrix.reindexAlgEquiv ℝ ℝ e (gramBlock M.1 ^ (1 / 2 : ℝ)) *
      Matrix.reindexAlgEquiv ℝ ℝ e (gramBlock M.1 ^ (-(1 / 2 : ℝ))) = 1
    rw [← map_mul]
    have h1 : gramBlock M.1 ^ (1 / 2 : ℝ) * gramBlock M.1 ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := -(1 / 2 : ℝ)) hH.isUnit]
      norm_num [CFC.rpow_zero _ hH.nonneg]
    rw [h1, map_one]
  have hM_fac : (symplecticReindex e M).1 =
      (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R⁻¹ *
        Matrix.fromBlocks 1 α 0 1 := by
    have hiw := congrArg Subtype.val (iwasawa_decomposition M)
    simp only [Submonoid.coe_mul, coe_iwasawaDiag, coe_iwasawaUnipotent] at hiw
    have hK_reidx : (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
          (unitaryInclusion (unitaryRetract M) : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
      ext (i | i) (j | j) <;>
        simp [U, coe_unitaryInclusion, Matrix.reindex_apply, realify_apply_inl_inl,
          realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
    have hD_reidx : Matrix.fromBlocks R 0 0 R⁻¹ =
        Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
          (Matrix.fromBlocks (gramBlock M.1 ^ (1 / 2 : ℝ)) 0 0
            (gramBlock M.1 ^ (-(1 / 2 : ℝ)))) := by
      rw [hR_inv]; ext (i | i) (j | j) <;> simp [R, Matrix.reindex_apply]
    have hS_reidx : Matrix.fromBlocks (1 : Matrix n n ℝ) α 0 1 =
        Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
          (Matrix.fromBlocks 1 (symmShearBlock M.1) 0 1) := by
      ext (i | i) (j | j) <;> simp [α, Matrix.reindex_apply, Matrix.one_apply,
        e.symm.apply_eq_iff_eq]
    rw [hK_reidx, hD_reidx, hS_reidx, coe_symplecticReindex]
    conv_lhs => rw [hiw]
    simp only [← Matrix.coe_reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e), map_mul]
  obtain ⟨hU_eq, hG_eq, -, hα_eq⟩ := eq_iwasawa_factors_of_eq_mul hR_pos hM_fac
  have hG_m : gramBlock M.1 = (gramBlock M.1 ^ (1 / 2 : ℝ)) * (gramBlock M.1 ^ (1 / 2 : ℝ)) := by
    rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hH.isUnit]
    norm_num [CFC.rpow_one _ hH.nonneg]
  have hG_reidx : R * R = Matrix.reindex e e (gramBlock M.1) := by
    change Matrix.reindexAlgEquiv ℝ ℝ e (gramBlock M.1 ^ (1 / 2 : ℝ)) *
      Matrix.reindexAlgEquiv ℝ ℝ e (gramBlock M.1 ^ (1 / 2 : ℝ)) = _
    rw [← map_mul, ← hG_m]; rfl
  exact ⟨congrArg Subtype.val hU_eq, hG_eq.trans hG_reidx, hα_eq⟩

theorem iwasawaDeform_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) (u : ℝ) :
    iwasawaDeform (symplecticReindex e M) u = symplecticReindex e (iwasawaDeform M u) := by
  obtain ⟨hU, hG, hα⟩ := iwasawa_symplecticReindex e M
  have hK : (unitaryInclusion (unitaryRetract (symplecticReindex e M)) :
      Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
        (unitaryInclusion (unitaryRetract M) : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
    rw [coe_unitaryInclusion, hU, coe_unitaryInclusion]
    ext (i | i) (j | j) <;>
      simp [Matrix.reindex_apply, realify_apply_inl_inl, realify_apply_inl_inr,
        realify_apply_inr_inl, realify_apply_inr_inr]
  have hRp : gramBlock (symplecticReindex e M).1 ^ ((1 - u) / 2) =
      Matrix.reindex e e (gramBlock M.1 ^ ((1 - u) / 2)) := by
    rw [hG]; exact reindex_rpow e (posDef_gramBlock M.2) _
  have hRm : gramBlock (symplecticReindex e M).1 ^ (-((1 - u) / 2)) =
      Matrix.reindex e e (gramBlock M.1 ^ (-((1 - u) / 2))) := by
    rw [hG]; exact reindex_rpow e (posDef_gramBlock M.2) _
  have hD : Matrix.fromBlocks (gramBlock (symplecticReindex e M).1 ^ ((1 - u) / 2)) 0 0
        (gramBlock (symplecticReindex e M).1 ^ (-((1 - u) / 2))) =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
        (Matrix.fromBlocks (gramBlock M.1 ^ ((1 - u) / 2)) 0 0
          (gramBlock M.1 ^ (-((1 - u) / 2)))) := by
    rw [hRp, hRm]; ext (i | i) (j | j) <;> simp [Matrix.reindex_apply]
  have hS : Matrix.fromBlocks (1 : Matrix n n ℝ)
        ((1 - u) • symmShearBlock (symplecticReindex e M).1) 0 1 =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)
        (Matrix.fromBlocks 1 ((1 - u) • symmShearBlock M.1) 0 1) := by
    rw [hα]
    ext (i | i) (j | j) <;> simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]
  refine Subtype.ext ?_
  rw [coe_iwasawaDeform, hK, hD, hS, coe_symplecticReindex, coe_iwasawaDeform]
  simp only [← Matrix.coe_reindexAlgEquiv ℝ ℝ (Equiv.sumCongr e e), map_mul]

lemma iwasawa_symplecticDiamond {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    [DecidableEq m] (A : Matrix.symplecticGroup k ℝ) (B : Matrix.symplecticGroup m ℝ) :
    (unitaryRetract (symplecticDiamond A B) : Matrix (k ⊕ m) (k ⊕ m) ℂ) =
        Matrix.fromBlocks (unitaryRetract A : Matrix k k ℂ) 0 0
          (unitaryRetract B : Matrix m m ℂ) ∧
      gramBlock (symplecticDiamond A B).1 = Matrix.fromBlocks (gramBlock A.1) 0 0 (gramBlock B.1) ∧
      symmShearBlock (symplecticDiamond A B).1 =
        Matrix.fromBlocks (symmShearBlock A.1) 0 0 (symmShearBlock B.1) := by
  let U : Matrix.unitaryGroup (k ⊕ m) ℂ :=
    ⟨Matrix.fromBlocks (unitaryRetract A : Matrix k k ℂ) 0 0 (unitaryRetract B : Matrix m m ℂ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
        show (unitaryRetract A : Matrix k k ℂ)ᴴ * (unitaryRetract A : Matrix k k ℂ) = 1 from
          Matrix.mem_unitaryGroup_iff'.1 (unitaryRetract A).2,
        show (unitaryRetract B : Matrix m m ℂ)ᴴ * (unitaryRetract B : Matrix m m ℂ) = 1 from
          Matrix.mem_unitaryGroup_iff'.1 (unitaryRetract B).2,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]⟩
  let RA := gramBlock A.1 ^ (1 / 2 : ℝ)
  let RB := gramBlock B.1 ^ (1 / 2 : ℝ)
  let RA' := gramBlock A.1 ^ (-(1 / 2 : ℝ))
  let RB' := gramBlock B.1 ^ (-(1 / 2 : ℝ))
  let R : Matrix (k ⊕ m) (k ⊕ m) ℝ := Matrix.fromBlocks RA 0 0 RB
  let α : Matrix (k ⊕ m) (k ⊕ m) ℝ :=
    Matrix.fromBlocks (symmShearBlock A.1) 0 0 (symmShearBlock B.1)
  have hHA := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock A.2)
  have hHB := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock B.2)
  have hRA_pos : RA.PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ (1 / 2 : ℝ) hHA)
  have hRB_pos : RB.PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ (1 / 2 : ℝ) hHB)
  have hR_pos : R.PosDef := fromBlocks_posDef hRA_pos hRB_pos
  have hRA1 : RA * RA' = 1 := by
    rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := -(1 / 2 : ℝ)) hHA.isUnit]
    norm_num [CFC.rpow_zero _ hHA.nonneg]
  have hRB1 : RB * RB' = 1 := by
    rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := -(1 / 2 : ℝ)) hHB.isUnit]
    norm_num [CFC.rpow_zero _ hHB.nonneg]
  have hR_inv : R⁻¹ = Matrix.fromBlocks RA' 0 0 RB' := by
    refine Matrix.inv_eq_right_inv ?_
    simp [R, fromBlocks_multiply, hRA1, hRB1, fromBlocks_one]
  have hM_fac : (symplecticDiamond A B).1 =
      (unitaryInclusion U : Matrix ((k ⊕ m) ⊕ (k ⊕ m)) ((k ⊕ m) ⊕ (k ⊕ m)) ℝ) *
        Matrix.fromBlocks R 0 0 R⁻¹ * Matrix.fromBlocks 1 α 0 1 := by
    have hiwA := congrArg Subtype.val (iwasawa_decomposition A)
    have hiwB := congrArg Subtype.val (iwasawa_decomposition B)
    simp only [Submonoid.coe_mul, coe_iwasawaDiag, coe_iwasawaUnipotent] at hiwA hiwB
    have hK_sum : (unitaryInclusion U : Matrix ((k ⊕ m) ⊕ (k ⊕ m)) ((k ⊕ m) ⊕ (k ⊕ m)) ℝ) =
        Matrix.symplecticSum (unitaryInclusion (unitaryRetract A) : Matrix (k ⊕ k) (k ⊕ k) ℝ)
          (unitaryInclusion (unitaryRetract B) : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
      rw [coe_unitaryInclusion]
      dsimp [U]
      rw [Matrix.realify_fromBlocks_zero, coe_unitaryInclusion, coe_unitaryInclusion]
    have hD_sum : Matrix.fromBlocks R 0 0 R⁻¹ =
        Matrix.symplecticSum (Matrix.fromBlocks RA 0 0 RA') (Matrix.fromBlocks RB 0 0 RB') := by
      rw [hR_inv]
      ext ((i | i) | (j | j)) ((p | p) | (q | q)) <;>
        simp [R, Matrix.symplecticSum_def, Equiv.sumSumSumComm]
    have hS_sum : Matrix.fromBlocks (1 : Matrix (k ⊕ m) (k ⊕ m) ℝ) α 0 1 =
        Matrix.symplecticSum (Matrix.fromBlocks 1 (symmShearBlock A.1) 0 1)
          (Matrix.fromBlocks 1 (symmShearBlock B.1) 0 1) := by
      ext ((i | i) | (j | j)) ((p | p) | (q | q)) <;>
        simp [α, Matrix.symplecticSum_def, Equiv.sumSumSumComm, Matrix.one_apply]
    rw [hK_sum, hD_sum, hS_sum, ← Matrix.symplecticSum_mul, ← Matrix.symplecticSum_mul,
      ← hiwA, ← hiwB, coe_symplecticDiamond]
  obtain ⟨hU_eq, hG_eq, -, hα_eq⟩ := eq_iwasawa_factors_of_eq_mul hR_pos hM_fac
  have hRA_sq : RA * RA = gramBlock A.1 := by
    rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hHA.isUnit]
    norm_num [CFC.rpow_one _ hHA.nonneg]
  have hRB_sq : RB * RB = gramBlock B.1 := by
    rw [← CFC.rpow_add (x := (1 / 2 : ℝ)) (y := (1 / 2 : ℝ)) hHB.isUnit]
    norm_num [CFC.rpow_one _ hHB.nonneg]
  have hG_sum : R * R = Matrix.fromBlocks (gramBlock A.1) 0 0 (gramBlock B.1) := by
    dsimp [R]
    simp [fromBlocks_multiply, hRA_sq, hRB_sq]
  exact ⟨congrArg Subtype.val hU_eq, hG_eq.trans hG_sum, hα_eq⟩

theorem iwasawaDeform_symplecticDiamond {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    [DecidableEq m] (A : Matrix.symplecticGroup k ℝ) (B : Matrix.symplecticGroup m ℝ) (u : ℝ) :
    iwasawaDeform (symplecticDiamond A B) u =
      symplecticDiamond (iwasawaDeform A u) (iwasawaDeform B u) := by
  obtain ⟨hU, hG, hα⟩ := iwasawa_symplecticDiamond A B
  have hK : (unitaryInclusion (unitaryRetract (symplecticDiamond A B)) :
      Matrix ((k ⊕ m) ⊕ (k ⊕ m)) ((k ⊕ m) ⊕ (k ⊕ m)) ℝ) =
      Matrix.symplecticSum (unitaryInclusion (unitaryRetract A) : Matrix (k ⊕ k) (k ⊕ k) ℝ)
        (unitaryInclusion (unitaryRetract B) : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
    have hU' : (unitaryRetract (symplecticDiamond A B) : Matrix (k ⊕ m) (k ⊕ m) ℂ) =
        Matrix.fromBlocks (unitaryRetract A : Matrix k k ℂ) 0 0
          (unitaryRetract B : Matrix m m ℂ) := hU
    rw [coe_unitaryInclusion, hU', Matrix.realify_fromBlocks_zero, coe_unitaryInclusion,
      coe_unitaryInclusion]
  have hRp : gramBlock (symplecticDiamond A B).1 ^ ((1 - u) / 2) =
      Matrix.fromBlocks (gramBlock A.1 ^ ((1 - u) / 2)) 0 0 (gramBlock B.1 ^ ((1 - u) / 2)) := by
    rw [hG]; exact fromBlocks_rpow (posDef_gramBlock A.2) (posDef_gramBlock B.2) _
  have hRm : gramBlock (symplecticDiamond A B).1 ^ (-((1 - u) / 2)) =
      Matrix.fromBlocks (gramBlock A.1 ^ (-((1 - u) / 2))) 0 0
        (gramBlock B.1 ^ (-((1 - u) / 2))) := by
    rw [hG]; exact fromBlocks_rpow (posDef_gramBlock A.2) (posDef_gramBlock B.2) _
  have hD : Matrix.fromBlocks (gramBlock (symplecticDiamond A B).1 ^ ((1 - u) / 2)) 0 0
        (gramBlock (symplecticDiamond A B).1 ^ (-((1 - u) / 2))) =
      Matrix.symplecticSum
        (Matrix.fromBlocks (gramBlock A.1 ^ ((1 - u) / 2)) 0 0
          (gramBlock A.1 ^ (-((1 - u) / 2))))
        (Matrix.fromBlocks (gramBlock B.1 ^ ((1 - u) / 2)) 0 0
          (gramBlock B.1 ^ (-((1 - u) / 2)))) := by
    rw [hRp, hRm]
    ext ((i | i) | (j | j)) ((p | p) | (q | q)) <;>
      simp [Matrix.symplecticSum_def, Equiv.sumSumSumComm]
  have hS : Matrix.fromBlocks (1 : Matrix (k ⊕ m) (k ⊕ m) ℝ)
        ((1 - u) • symmShearBlock (symplecticDiamond A B).1) 0 1 =
      Matrix.symplecticSum (Matrix.fromBlocks 1 ((1 - u) • symmShearBlock A.1) 0 1)
        (Matrix.fromBlocks 1 ((1 - u) • symmShearBlock B.1) 0 1) := by
    rw [hα]
    ext ((i | i) | (j | j)) ((p | p) | (q | q)) <;>
      simp [Matrix.symplecticSum_def, Equiv.sumSumSumComm, Matrix.one_apply]
  refine Subtype.ext ?_
  rw [coe_iwasawaDeform, hK, hD, hS, coe_symplecticDiamond, coe_iwasawaDeform, coe_iwasawaDeform,
    ← Matrix.symplecticSum_mul, ← Matrix.symplecticSum_mul]

theorem iwasawaDeform_symplecticBlockSum {k m : ℕ}
    (A : Matrix.symplecticGroup (Fin k) ℝ) (B : Matrix.symplecticGroup (Fin m) ℝ) (u : ℝ) :
    iwasawaDeform (symplecticBlockSum A B) u =
      symplecticBlockSum (iwasawaDeform A u) (iwasawaDeform B u) := by
  change iwasawaDeform (symplecticReindex finSumFinEquiv (symplecticDiamond A B)) u =
    symplecticReindex finSumFinEquiv (symplecticDiamond (iwasawaDeform A u) (iwasawaDeform B u))
  rw [iwasawaDeform_symplecticReindex, iwasawaDeform_symplecticDiamond]

private lemma kreinPosDim_equiv_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : (m ⊕ m → ℂ) ≃ₗ[ℂ] (n ⊕ n → ℂ))
    (hform : ∀ v : m ⊕ m → ℂ, gelfandLidskiiForm (e v) (e v) = gelfandLidskiiForm v v)
    (W : Submodule ℂ (m ⊕ m → ℂ)) :
    kreinPosDim (W.map e.toLinearMap) = kreinPosDim W := by
  let eℝ : (m ⊕ m → ℂ) ≃ₗ[ℝ] (n ⊕ n → ℂ) := e.restrictScalars ℝ
  have h2 : 2 * kreinPosDim (W.map e.toLinearMap) = 2 * kreinPosDim W := by
    rw [two_mul_kreinPosDim_eq_sSup_real, two_mul_kreinPosDim_eq_sSup_real]
    congr 1; ext k; constructor
    · rintro ⟨V, hVW, rfl, hpos⟩
      let V' : Submodule ℝ (m ⊕ m → ℂ) := V.map eℝ.symm.toLinearMap
      refine ⟨V', ?_, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hxW, hxe⟩ := hVW y hy
        exact (e.symm_apply_eq.mpr hxe.symm) ▸ hxW
      · exact eℝ.symm.finrank_map_eq V
      · rintro _ ⟨y, hy, rfl⟩ hy0
        have hy' : y ≠ 0 := fun h ↦ hy0 (by simp [h])
        change 0 < gelfandLidskiiForm (e.symm y) (e.symm y)
        rw [← hform (e.symm y), e.apply_symm_apply]
        exact hpos y hy hy'
    · rintro ⟨V, hVW, rfl, hpos⟩
      let V' : Submodule ℝ (n ⊕ n → ℂ) := V.map eℝ.toLinearMap
      refine ⟨V', ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hVW x hx, rfl⟩
      · exact eℝ.finrank_map_eq V
      · rintro _ ⟨x, hx, rfl⟩ hx0
        have hx' : x ≠ 0 := fun h ↦ hx0 (by simp [h])
        change 0 < gelfandLidskiiForm (e x) (e x)
        rw [hform x]
        exact hpos x hx hx'
  omega

theorem firstKindMult_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) (μ : ℂ) :
    firstKindMult (symplecticReindex e M) μ = firstKindMult M μ := by
  let ee := Equiv.sumCongr e e
  let φ : (m ⊕ m → ℂ) ≃ₗ[ℂ] (n ⊕ n → ℂ) :=
    { toFun := fun v i ↦ v (ee.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w i ↦ w (ee i)
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun w ↦ funext fun i ↦ by simp }
  have hinter : Matrix.toLin' ((symplecticReindex e M).1.map Complex.ofReal) =
      φ.conj (Matrix.toLin' (M.1.map Complex.ofReal)) := by
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    change ((Matrix.reindex ee ee M.1).map Complex.ofReal *ᵥ w) i =
      (M.1.map Complex.ofReal *ᵥ (fun k ↦ w (ee k))) (ee.symm i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply]
    exact (Fintype.sum_equiv ee _ _ fun j ↦ by simp).symm
  have hgen : symplecticGenEigenspace (symplecticReindex e M).1 μ =
      (symplecticGenEigenspace M.1 μ).map φ.toLinearMap := by
    rw [symplecticGenEigenspace_def, hinter, Module.End.maxGenEigenspace_conj,
      symplecticGenEigenspace_def]
  have hgl (v : m ⊕ m → ℂ) : gelfandLidskiiForm (φ v) (φ v) = gelfandLidskiiForm v v := by
    rw [gelfandLidskiiForm_apply, gelfandLidskiiForm_apply]
    congr 1; congr 1
    rw [symplecticSesquilinear_eq_sum, symplecticSesquilinear_eq_sum]
    change (∑ i : n, (star (v (ee.symm (.inl i))) * v (ee.symm (.inr i)) -
        star (v (ee.symm (.inr i))) * v (ee.symm (.inl i)))) =
      ∑ j : m, (star (v (.inl j)) * v (.inr j) - star (v (.inr j)) * v (.inl j))
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp [ee]
  rw [firstKindMult_def, firstKindMult_def, hgen]
  split_ifs
  · exact φ.finrank_map_eq _
  · exact kreinPosDim_equiv_eq φ hgl _
  · rfl

theorem firstKindEigenvalues_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    firstKindEigenvalues (symplecticReindex e M) = firstKindEigenvalues M := by
  ext μ
  rw [count_firstKindEigenvalues, count_firstKindEigenvalues, firstKindMult_symplecticReindex]

theorem normFirstKindEigenvalues_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    normFirstKindEigenvalues (symplecticReindex e M) = normFirstKindEigenvalues M := by
  have h1 : normFirstKindEigenvalues (symplecticReindex e M) =
      (firstKindEigenvalues (symplecticReindex e M)).map complexNormalizeToCircle := rfl
  have h2 : normFirstKindEigenvalues M =
      (firstKindEigenvalues M).map complexNormalizeToCircle := rfl
  rw [h1, h2, firstKindEigenvalues_symplecticReindex]

theorem salamonZehnderRho_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    salamonZehnderRho (symplecticReindex e M) = salamonZehnderRho M := by
  rw [salamonZehnderRho_def, salamonZehnderRho_def, normFirstKindEigenvalues_symplecticReindex]

theorem hzEndpointCorrection_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix.symplecticGroup m ℝ) :
    hzEndpointCorrection (symplecticReindex e M) = hzEndpointCorrection M := by
  simp only [hzEndpointCorrection_def, hzCanonicalAngleSum_def, hzNormSqOneCount_def,
    normFirstKindEigenvalues_symplecticReindex]

theorem hzMaslovIndex_symplecticReindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {a b : ℝ} (hab : a ≤ b) (e : m ≃ n) {M : ℝ → Matrix.symplecticGroup m ℝ}
    (hM : ContinuousOn M (Icc a b)) :
    hzMaslovIndex a b (fun t ↦ symplecticReindex e (M t)) = hzMaslovIndex a b M := by
  have hRe : ContinuousOn (fun t ↦ symplecticReindex e (M t)) (Icc a b) := by
    refine ContinuousOn.comp ?_ hM (Set.mapsTo_univ _ _)
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine continuous_matrix fun i j ↦ ?_
    change Continuous fun A : Matrix.symplecticGroup m ℝ ↦
      (A : Matrix (m ⊕ m) (m ⊕ m) ℝ) ((Equiv.sumCongr e e).symm i) ((Equiv.sumCongr e e).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  apply Int.cast_injective (α := ℝ)
  rw [hzMaslovIndex_eq_integral_add_endpointCorrection hab hRe,
    hzMaslovIndex_eq_integral_add_endpointCorrection hab hM,
    circlePullbackIntegral_congr hab (fun t _ ↦ by rw [salamonZehnderRho_symplecticReindex]),
    hzEndpointCorrection_symplecticReindex, hzEndpointCorrection_symplecticReindex]

lemma clmEndpointCorrection_unitaryReindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (U : Matrix.unitaryGroup m ℂ)
    (W : Matrix.unitaryGroup n ℂ)
    (hW : (W : Matrix n n ℂ) = Matrix.reindex e e (U : Matrix m m ℂ)) :
    clmEndpointCorrection W = clmEndpointCorrection U := by
  obtain ⟨z, hconj⟩ := exists_isConj_unitaryTorusHom (souriau U)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  let mkU (v : Matrix.unitaryGroup m ℂ) : Matrix.unitaryGroup n ℂ :=
    ⟨Matrix.reindex e e (v : Matrix m m ℂ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
      change Matrix.reindexAlgEquiv ℂ ℂ e (v : Matrix m m ℂ)ᴴ *
        Matrix.reindexAlgEquiv ℂ ℂ e (v : Matrix m m ℂ) = 1
      rw [← map_mul]
      simpa [Matrix.star_eq_conjTranspose] using
        congrArg (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.mem_unitaryGroup_iff'.1 v.2)⟩
  let u' := mkU u
  let ui' := mkU u⁻¹
  have hui' : ui' = u'⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Subtype.ext ?_)
    change Matrix.reindexAlgEquiv ℂ ℂ e ((u⁻¹ : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) *
      Matrix.reindexAlgEquiv ℂ ℂ e (u : Matrix m m ℂ) = 1
    rw [← map_mul, show ((u⁻¹ : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) * (u : Matrix m m ℂ) = 1
      from congrArg Subtype.val (inv_mul_cancel u), map_one]
  have hsW : (souriau W : Matrix n n ℂ) = Matrix.reindex e e (souriau U : Matrix m m ℂ) := by
    rw [coe_souriau, coe_souriau, hW, Matrix.transpose_reindex]
    change Matrix.reindexAlgEquiv ℂ ℂ e (U : Matrix m m ℂ) *
      Matrix.reindexAlgEquiv ℂ ℂ e (U : Matrix m m ℂ)ᵀ = _
    rw [← map_mul]; rfl
  have hconj' : IsConj (souriau W) (unitaryTorusHom n (z ∘ e.symm)) := by
    refine isConj_iff.mpr ⟨u', Subtype.ext ?_⟩
    have hu_coe : (u : Matrix m m ℂ) * (souriau U : Matrix m m ℂ) *
        ((u⁻¹ : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) =
        (unitaryTorusHom m z : Matrix m m ℂ) := congrArg Subtype.val hu
    have hu'_inv : ((u'⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        Matrix.reindex e e ((u⁻¹ : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) := by
      rw [← hui']
    have hdiag : (unitaryTorusHom n (z ∘ e.symm) : Matrix n n ℂ) =
        Matrix.reindex e e (unitaryTorusHom m z : Matrix m m ℂ) := by
      rw [coe_unitaryTorusHom, coe_unitaryTorusHom]
      ext i j; simp [Matrix.reindex_apply, Matrix.diagonal_apply, e.symm.apply_eq_iff_eq]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, show (u' : Matrix n n ℂ) =
        Matrix.reindex e e (u : Matrix m m ℂ) from rfl, hsW, hu'_inv, hdiag]
    change Matrix.reindexAlgEquiv ℂ ℂ e (u : Matrix m m ℂ) *
      Matrix.reindexAlgEquiv ℂ ℂ e (souriau U : Matrix m m ℂ) *
      Matrix.reindexAlgEquiv ℂ ℂ e ((u⁻¹ : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ e (unitaryTorusHom m z : Matrix m m ℂ)
    rw [← map_mul, ← map_mul, hu_coe]
  have hspW : Matrix.spectralAngleSum (souriau W : Matrix n n ℂ) =
      Matrix.spectralAngleSum (souriau U : Matrix m m ℂ) := by
    obtain ⟨v, hv⟩ := isConj_iff.mp hconj'
    have h1 : Matrix.spectralAngleSum (souriau W : Matrix n n ℂ) =
        Matrix.spectralAngleSum (unitaryTorusHom n (z ∘ e.symm) : Matrix n n ℂ) := by
      rw [← hv]
      exact (Matrix.spectralAngleSum_conj (congrArg Subtype.val (mul_inv_cancel v))
        (congrArg Subtype.val (inv_mul_cancel v)) _).symm
    have h2 : Matrix.spectralAngleSum (souriau U : Matrix m m ℂ) =
        Matrix.spectralAngleSum (unitaryTorusHom m z : Matrix m m ℂ) := by
      rw [← hu]
      exact (Matrix.spectralAngleSum_conj (congrArg Subtype.val (mul_inv_cancel u))
        (congrArg Subtype.val (inv_mul_cancel u)) _).symm
    rw [h1, h2, coe_unitaryTorusHom, coe_unitaryTorusHom, Matrix.spectralAngleSum_diagonal,
      Matrix.spectralAngleSum_diagonal]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
  have hcnt : unitaryOneEigenCount (souriau W) = unitaryOneEigenCount (souriau U) := by
    rw [unitaryOneEigenCount_eq_finrank_ker, unitaryOneEigenCount_eq_finrank_ker]
    let L : LinearMap.ker (((souriau U : Matrix m m ℂ) - 1).mulVecLin) ≃ₗ[ℂ]
        LinearMap.ker (((souriau W : Matrix n n ℂ) - 1).mulVecLin) :=
      { toFun := fun v ↦ ⟨fun i ↦ v.1 (e.symm i), by
          have hv := v.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
            sub_eq_zero] at hv ⊢
          ext i
          rw [hsW]
          change ((Matrix.reindex e e (souriau U : Matrix m m ℂ)) *ᵥ fun k ↦ v.1 (e.symm k)) i =
            v.1 (e.symm i)
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply]
          rw [Fintype.sum_equiv e.symm _ (fun j : m ↦
            (souriau U : Matrix m m ℂ) (e.symm i) j * v.1 j) (fun j ↦ by simp)]
          exact congrFun hv (e.symm i)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun w ↦ ⟨fun i ↦ w.1 (e i), by
          have hw := w.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
            sub_eq_zero] at hw ⊢
          let wvec : n → ℂ := w.1
          have hw' : (souriau W : Matrix n n ℂ) *ᵥ wvec = wvec := hw
          ext i
          have hwi : ((souriau W : Matrix n n ℂ) *ᵥ wvec) (e i) = wvec (e i) :=
            congrFun hw' (e i)
          rw [hsW] at hwi
          change ((souriau U : Matrix m m ℂ) *ᵥ fun k ↦ wvec (e k)) i = wvec (e i)
          simp only [Matrix.mulVec, dotProduct]
          rw [Fintype.sum_equiv e _ (fun j : n ↦
            Matrix.reindex e e (souriau U : Matrix m m ℂ) (e i) j * wvec j)
            (fun j ↦ by simp [Matrix.reindex_apply])]
          exact hwi⟩
        left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by simp) }
    exact L.finrank_eq.symm
  rw [spectralAngleSum_unitary_eq, spectralAngleSum_unitary_eq, hcnt, Fintype.card_congr e] at hspW
  have hang : unitaryCanonicalAngleSum (souriau W) = unitaryCanonicalAngleSum (souriau U) :=
    (div_left_inj₀ (by positivity : (2 * Real.pi) ≠ 0)).mp (by linarith)
  rw [clmEndpointCorrection_def, clmEndpointCorrection_def, hang, hcnt]

lemma clmEndpointCorrection_unitaryFromBlocks {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix.unitaryGroup k ℂ) (B : Matrix.unitaryGroup m ℂ)
    (W : Matrix.unitaryGroup (k ⊕ m) ℂ)
    (hW : (W : Matrix (k ⊕ m) (k ⊕ m) ℂ) = Matrix.fromBlocks (A : Matrix k k ℂ) 0 0 B) :
    clmEndpointCorrection W = clmEndpointCorrection A + clmEndpointCorrection B := by
  have hsW : (souriau W : Matrix (k ⊕ m) (k ⊕ m) ℂ) =
      Matrix.fromBlocks (souriau A : Matrix k k ℂ) 0 0 (souriau B : Matrix m m ℂ) := by
    rw [coe_souriau, coe_souriau, coe_souriau, hW]
    simp only [fromBlocks_transpose, Matrix.transpose_zero, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
  have hsp : Matrix.spectralAngleSum (souriau W : Matrix (k ⊕ m) (k ⊕ m) ℂ) =
      Matrix.spectralAngleSum (souriau A : Matrix k k ℂ) +
        Matrix.spectralAngleSum (souriau B : Matrix m m ℂ) := by
    rw [hsW]; exact Matrix.spectralAngleSum_fromBlocks_zero₂₁ _ _ _
  have hcnt : unitaryOneEigenCount (souriau W) =
      unitaryOneEigenCount (souriau A) + unitaryOneEigenCount (souriau B) := by
    rw [unitaryOneEigenCount_eq_finrank_ker, unitaryOneEigenCount_eq_finrank_ker,
      unitaryOneEigenCount_eq_finrank_ker]
    let e : (LinearMap.ker (((souriau A : Matrix k k ℂ) - 1).mulVecLin) ×
          LinearMap.ker (((souriau B : Matrix m m ℂ) - 1).mulVecLin)) ≃ₗ[ℂ]
        LinearMap.ker (((souriau W : Matrix (k ⊕ m) (k ⊕ m) ℂ) - 1).mulVecLin) :=
      { toFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, by
          have h1 := p.1.2; have h2 := p.2.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
            sub_eq_zero] at h1 h2 ⊢
          rw [hsW, fromBlocks_mulVec]
          simp only [Matrix.zero_mulVec, add_zero, zero_add]
          ext (i | i)
          · exact congrFun h1 i
          · exact congrFun h2 i⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> rfl)
        invFun := fun w ↦
          have hw' : Matrix.fromBlocks (souriau A : Matrix k k ℂ) 0 0
              (souriau B : Matrix m m ℂ) *ᵥ Sum.elim (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inr) =
              Sum.elim (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inr) := by
            have hw : (souriau W : Matrix (k ⊕ m) (k ⊕ m) ℂ) *ᵥ w.1 = w.1 := by
              have h := w.2
              rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
                sub_eq_zero] at h
            have hvw : w.1 = Sum.elim (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inr) := by ext (_ | _) <;> rfl
            rw [← hsW, ← hvw, hw]
          (⟨w.1 ∘ Sum.inl, by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
                sub_eq_zero]
              simpa [fromBlocks_mulVec] using congrArg (· ∘ Sum.inl) hw'⟩,
           ⟨w.1 ∘ Sum.inr, by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
                sub_eq_zero]
              simpa [fromBlocks_mulVec] using congrArg (· ∘ Sum.inr) hw'⟩)
        left_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        right_inv := fun w ↦ Subtype.ext (by ext (_ | _) <;> rfl) }
    rw [← e.finrank_eq, Module.finrank_prod]
  rw [spectralAngleSum_unitary_eq, spectralAngleSum_unitary_eq, spectralAngleSum_unitary_eq,
    hcnt, Fintype.card_sum] at hsp
  have hang : unitaryCanonicalAngleSum (souriau W) =
      unitaryCanonicalAngleSum (souriau A) + unitaryCanonicalAngleSum (souriau B) := by
    push_cast at hsp
    exact (div_left_inj₀ (by positivity : (2 * Real.pi) ≠ 0)).mp (by rw [add_div]; linarith)
  rw [clmEndpointCorrection_def, clmEndpointCorrection_def, clmEndpointCorrection_def,
    hang, hcnt]
  push_cast; ring

end BlockCommutation

/-! ### 3. Block-by-Block Calculation on `IsCZStandardBlockSum` -/

section BlockEvaluation

private lemma continuousOn_iwasawaDeform_path {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : ContinuousOn (iwasawaDeform M) (Icc 0 1) :=
  (continuous_iwasawaDeform.comp (continuous_const.prodMk continuous_id)).continuousOn

private lemma continuousOn_iwasawaDeform_diamond {k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (A : Matrix.symplecticGroup k ℝ)
    (B : Matrix.symplecticGroup m ℝ) :
    ContinuousOn (fun u ↦ symplecticDiamond (iwasawaDeform A u) (iwasawaDeform B u)) (Icc 0 1) := by
  have hA : Continuous fun u : ℝ ↦
      ((iwasawaDeform A u : Matrix.symplecticGroup k ℝ) : Matrix (k ⊕ k) (k ⊕ k) ℝ) :=
    continuous_subtype_val.comp
      (continuous_iwasawaDeform.comp (continuous_const.prodMk continuous_id))
  have hB : Continuous fun u : ℝ ↦
      ((iwasawaDeform B u : Matrix.symplecticGroup m ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℝ) :=
    continuous_subtype_val.comp
      (continuous_iwasawaDeform.comp (continuous_const.prodMk continuous_id))
  refine Continuous.continuousOn (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _)
  simp_rw [Matrix.symplecticSum_def, Matrix.submatrix_apply]
  rcases (Equiv.sumSumSumComm k m k m) i with i' | i' <;>
    rcases (Equiv.sumSumSumComm k m k m) j with j' | j' <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact (continuous_apply j').comp ((continuous_apply i').comp hA)
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply j').comp ((continuous_apply i').comp hB)

private lemma sign_coe_mem_unitSphere {r : ℝ} (hr : r ≠ 0) :
    (Real.sign r : ℂ) ∈ Submonoid.unitSphere ℂ := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · simp [Submonoid.unitSphere, Real.sign_of_neg hlt]
  · simp [Submonoid.unitSphere, Real.sign_of_pos hgt]

private lemma normFirstKindEigenvalues_czHyperbolicBlock (c : ℝ) (hc : c ≠ 0) :
    normFirstKindEigenvalues (czHyperbolicBlock c hc) =
      {(⟨(Real.sign c : ℂ), sign_coe_mem_unitSphere hc⟩ : Circle)} := by
  let S : Circle := ⟨(Real.sign c : ℂ), sign_coe_mem_unitSphere hc⟩
  have hcp : ((czHyperbolicBlock c hc).1.map Complex.ofReal).charpoly =
      (X - C (c : ℂ)) * (X - C ((c⁻¹ : ℝ) : ℂ)) := by
    have hmat : (czHyperbolicBlock c hc).1.map Complex.ofReal =
        Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (c : ℂ))
          (fun _ : Fin 1 ↦ ((c⁻¹ : ℝ) : ℂ))) := by
      ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [coe_czHyperbolicBlock])
    rw [hmat, Matrix.charpoly_diagonal, Fintype.prod_sum_type, Finset.univ_unique,
      Finset.prod_singleton, Finset.prod_singleton]
    rfl
  have hroots : ((czHyperbolicBlock c hc).1.map Complex.ofReal).charpoly.roots =
      {(c : ℂ), ((c⁻¹ : ℝ) : ℂ)} := by
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hcard : (firstKindEigenvalues (czHyperbolicBlock c hc)).card = 1 := by
    simp [card_firstKindEigenvalues]
  have hnorm_of_mem {μ : ℂ} (hμ : μ ∈ firstKindEigenvalues (czHyperbolicBlock c hc)) :
      complexNormalizeToCircle μ = S := by
    have hr := mem_roots_of_mem_firstKindEigenvalues hμ
    rw [hroots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    have hsign_inv : Real.sign c⁻¹ = Real.sign c := by
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · rw [Real.sign_of_neg hlt, Real.sign_of_neg (inv_lt_zero.mpr hlt)]
      · rw [Real.sign_of_pos hgt, Real.sign_of_pos (inv_pos.mpr hgt)]
    have hnorm_r {r : ℝ} (hr0 : r ≠ 0) :
        complexNormalizeToCircle (r : ℂ) =
          ⟨(Real.sign r : ℂ), sign_coe_mem_unitSphere hr0⟩ := by
      apply Subtype.ext
      rw [coe_complexNormalizeToCircle_of_ne_zero (Complex.ofReal_ne_zero.mpr hr0),
        Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_div]
      congr 1
      rcases lt_or_gt_of_ne hr0 with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt, div_neg, div_self hlt.ne]
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, div_self hgt.ne']
    rcases hr with rfl | rfl
    · exact hnorm_r hc
    · rw [hnorm_r (inv_ne_zero hc)]
      exact Subtype.ext (by simp [S, hsign_inv])
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega :
    0 < (firstKindEigenvalues (czHyperbolicBlock c hc)).card)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hμ
  have hs0 : s = 0 := Multiset.card_eq_zero.mp (by
    have := congrArg Multiset.card hs
    rw [Multiset.card_cons, hcard] at this
    omega)
  have hnf_eq : normFirstKindEigenvalues (czHyperbolicBlock c hc) =
      (firstKindEigenvalues (czHyperbolicBlock c hc)).map complexNormalizeToCircle := rfl
  rw [hnf_eq, hs, hs0, show (μ ::ₘ (0 : Multiset ℂ)) = {μ} from rfl,
    Multiset.map_singleton, hnorm_of_mem hμ]
  rfl

private lemma hzMaslovIndex_iwasawaDeform_czHyperbolicBlock (β : ℝ) (hβ : β ≠ 0) :
    hzMaslovIndex 0 1 (iwasawaDeform (czHyperbolicBlock β hβ)) = 0 := by
  let S : Circle := ⟨(Real.sign β : ℂ), sign_coe_mem_unitSphere hβ⟩
  have hsign (u : ℝ) :
      Real.sign (Real.sign β * |β| ^ (1 - u)) = Real.sign β := by
    have hpow : 0 < |β| ^ (1 - u) := Real.rpow_pos_of_pos (abs_pos.mpr hβ) _
    rcases lt_or_gt_of_ne hβ with hlt | hgt
    · rw [Real.sign_of_neg hlt, Real.sign_of_neg (by nlinarith)]
    · rw [Real.sign_of_pos hgt, Real.sign_of_pos (by nlinarith)]
  have hnf (u : ℝ) : normFirstKindEigenvalues (iwasawaDeform (czHyperbolicBlock β hβ) u) = {S} := by
    rw [iwasawaDeform_czHyperbolicBlock β hβ u, normFirstKindEigenvalues_czHyperbolicBlock]
    congr 1; apply Subtype.ext; simp [S, hsign u]
  have hρ (u : ℝ) : salamonZehnderRho (iwasawaDeform (czHyperbolicBlock β hβ) u) = S := by
    rw [salamonZehnderRho_def, hnf u, Multiset.prod_singleton]
  have hang (u : ℝ) : hzCanonicalAngleSum (iwasawaDeform (czHyperbolicBlock β hβ) u) =
      circleCanonicalAngle (S ^ 2) := by
    rw [hzCanonicalAngleSum_def, hnf u, Multiset.map_singleton, Multiset.sum_singleton]
  have hcnt (u : ℝ) : hzNormSqOneCount (iwasawaDeform (czHyperbolicBlock β hβ) u) =
      circleOneIndicator (S ^ 2) := by
    rw [hzNormSqOneCount_def, hnf u, Multiset.map_singleton, Multiset.sum_singleton]
  apply Int.cast_injective (α := ℝ)
  rw [hzMaslovIndex_eq_integral_add_endpoint zero_le_one (continuousOn_iwasawaDeform_path _),
    circlePullbackIntegral_congr zero_le_one (fun u _ ↦ by rw [hρ u]),
    circlePullbackIntegral_const, hang 0, hang 1, hcnt 0, hcnt 1]
  simp

private lemma circle_exp_two_mul_ne_one_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Circle.exp θ ^ 2 ≠ 1 := by
  intro h
  rw [← Circle.exp_natCast_mul] at h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (h.trans Circle.exp_zero.symm)
  have hθ : θ = k * Real.pi := by push_cast at hk; linarith
  rw [hθ, Real.sin_int_mul_pi] at hsin
  exact hsin rfl

private lemma normFirstKindEigenvalues_czLoxodromicBlock {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : Real.sin θ ≠ 0) :
    normFirstKindEigenvalues (czLoxodromicBlock r θ hr0.ne') =
      {Circle.exp θ, Circle.exp (-θ)} := by
  let z₁ : ℂ := (r : ℂ) * Circle.exp θ
  let z₂ : ℂ := (r : ℂ) * Circle.exp (-θ)
  let z₃ : ℂ := ((r⁻¹ : ℝ) : ℂ) * Circle.exp θ
  let z₄ : ℂ := ((r⁻¹ : ℝ) : ℂ) * Circle.exp (-θ)
  have hroots : ((czLoxodromicBlock r θ hr0.ne').1.map Complex.ofReal).charpoly.roots =
      ({z₁, z₂, z₃, z₄} : Multiset ℂ) := by
    rw [charpoly_czLoxodromicBlock r θ hr0.ne']
    exact roots_four_linear_factors z₁ z₂ z₃ z₄
  have hexp_ne : (Circle.exp θ : ℂ) ≠ (Circle.exp (-θ) : ℂ) := by
    intro h
    have hsq : Circle.exp θ ^ 2 = 1 := by
      have hc : Circle.exp θ = Circle.exp (-θ) := Circle.ext h
      calc Circle.exp θ ^ 2 = Circle.exp θ * Circle.exp θ := sq _
        _ = Circle.exp θ * Circle.exp (-θ) := by rw [← hc]
        _ = Circle.exp (θ + -θ) := (Circle.exp_add _ _).symm
        _ = 1 := by simp
    exact circle_exp_two_mul_ne_one_of_sin_ne_zero hsin hsq
  have hz12 : z₁ ≠ z₂ := fun h ↦ hexp_ne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') h)
  have hz1_norm : ‖z₁‖ < 1 := by
    simp [z₁, Real.norm_of_nonneg hr0.le, hr1]
  have hz2_norm : ‖z₂‖ < 1 := by
    simp [z₂, Real.norm_of_nonneg hr0.le, hr1]
  have hne_mul (a b : Circle) : (r : ℂ) * a ≠ ((r⁻¹ : ℝ) : ℂ) * b := fun h ↦ by
    have hn := congrArg norm h
    simp [abs_of_pos hr0] at hn
    nlinarith [mul_inv_cancel₀ hr0.ne']
  have hz13 : z₁ ≠ z₃ := hne_mul (Circle.exp θ) (Circle.exp θ)
  have hz14 : z₁ ≠ z₄ := hne_mul (Circle.exp θ) (Circle.exp (-θ))
  have hz23 : z₂ ≠ z₃ := hne_mul (Circle.exp (-θ)) (Circle.exp θ)
  have hz24 : z₂ ≠ z₄ := hne_mul (Circle.exp (-θ)) (Circle.exp (-θ))
  have h1 : firstKindMult (czLoxodromicBlock r θ hr0.ne') z₁ = 1 := by
    rw [firstKindMult_of_norm_lt_one _ hz1_norm, finrank_symplecticGenEigenspace,
      ← Polynomial.count_roots, hroots]
    simp [Multiset.insert_eq_cons, hz12, hz13, hz14]
  have h2 : firstKindMult (czLoxodromicBlock r θ hr0.ne') z₂ = 1 := by
    rw [firstKindMult_of_norm_lt_one _ hz2_norm, finrank_symplecticGenEigenspace,
      ← Polynomial.count_roots, hroots]
    simp [Multiset.insert_eq_cons, hz12.symm, hz23, hz24]
  have hfk : firstKindEigenvalues (czLoxodromicBlock r θ hr0.ne') = {z₁, z₂} := by
    have hcard : (firstKindEigenvalues (czLoxodromicBlock r θ hr0.ne')).card = 2 := by
      simp [card_firstKindEigenvalues]
    have hcnt1 : 1 ≤ (firstKindEigenvalues (czLoxodromicBlock r θ hr0.ne')).count z₁ := by
      rw [count_firstKindEigenvalues, h1]
    have hcnt2 : 1 ≤ (firstKindEigenvalues (czLoxodromicBlock r θ hr0.ne')).count z₂ := by
      rw [count_firstKindEigenvalues, h2]
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hcnt1)
    have hz2_s : z₂ ∈ s := (Multiset.mem_cons.mp (hs ▸ Multiset.count_pos.mp hcnt2)).resolve_left
      hz12.symm
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hz2_s
    have ht0 : t = 0 := Multiset.card_eq_zero.mp (by
      have hc := congrArg Multiset.card hs
      rw [ht, Multiset.card_cons, Multiset.card_cons, hcard] at hc
      omega)
    rw [hs, ht, ht0]; rfl
  have hnorm_mul (a : Circle) : complexNormalizeToCircle ((r : ℂ) * (a : ℂ)) = a := by
    apply Subtype.ext
    have hz0 : (r : ℂ) * (a : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Circle.coe_ne_zero a)
    rw [coe_complexNormalizeToCircle_of_ne_zero hz0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
    field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
  have hnf_eq : normFirstKindEigenvalues (czLoxodromicBlock r θ hr0.ne') =
      (firstKindEigenvalues (czLoxodromicBlock r θ hr0.ne')).map complexNormalizeToCircle := rfl
  rw [hnf_eq, hfk, Multiset.insert_eq_cons, Multiset.map_cons,
    show (({z₂} : Multiset ℂ)) = z₂ ::ₘ 0 from rfl, Multiset.map_cons, Multiset.map_zero]
  simp only [z₁, z₂, hnorm_mul]
  rfl

private def unitaryRot2 (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(rotMat2 θ).map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hT : ((rotMat2 θ).map Complex.ofReal)ᴴ = (rotMat2 θ)ᵀ.map Complex.ofReal := by
      ext a b
      rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply,
        Matrix.transpose_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [hT, ← map_ofReal_mul_czc, rotMat2_transpose_mul]
    exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one⟩

private lemma normFirstKindEigenvalues_unitaryRot2 (θ : ℝ) :
    normFirstKindEigenvalues (unitaryInclusion (unitaryRot2 θ)) =
      {Circle.exp θ, Circle.exp (-θ)} := by
  have hmap : Multiset.map (fun z : Circle ↦ (z : ℂ))
      (normFirstKindEigenvalues (unitaryInclusion (unitaryRot2 θ))) =
      Multiset.map (fun z : Circle ↦ (z : ℂ)) (Circle.exp θ ::ₘ {Circle.exp (-θ)}) := by
    rw [show Multiset.map (fun z : Circle ↦ (z : ℂ)) (normFirstKindEigenvalues _) =
        (normFirstKindEigenvalues _).map (Subtype.val : Circle → ℂ) from rfl,
      normFirstKindEigenvalues_unitaryInclusion,
      show (unitaryRot2 θ : Matrix (Fin 2) (Fin 2) ℂ) = (rotMat2 θ).map Complex.ofReal from rfl,
      charpoly_rotMat2_ofReal θ,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.singleton_add]
  exact Multiset.map_injective Circle.coe_injective hmap

private lemma hzMaslovIndex_iwasawaDeform_czLoxodromicBlock {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : Real.sin θ ≠ 0) :
    hzMaslovIndex 0 1 (iwasawaDeform (czLoxodromicBlock r θ hr0.ne')) = 0 := by
  have hnf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      normFirstKindEigenvalues (iwasawaDeform (czLoxodromicBlock r θ hr0.ne') u) =
        {Circle.exp θ, Circle.exp (-θ)} := by
    rw [iwasawaDeform_czLoxodromicBlock r θ hr0]
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have h1 : czLoxodromicBlock (r ^ (1 - (1 : ℝ))) θ (Real.rpow_pos_of_pos hr0 _).ne' =
          unitaryInclusion (unitaryRot2 θ) := by
        refine Subtype.ext ?_
        rw [coe_czLoxodromicBlock, coe_unitaryInclusion]
        simp only [sub_self, Real.rpow_zero, inv_one, one_smul]
        ext (i | i) (j | j) <;>
          simp [unitaryRot2, realify_apply_inl_inl, realify_apply_inl_inr,
            realify_apply_inr_inl, realify_apply_inr_inr]
      rw [h1]
      exact normFirstKindEigenvalues_unitaryRot2 θ
    · have hr_u : r ^ (1 - u) < 1 := Real.rpow_lt_one hr0.le hr1 (by linarith)
      exact normFirstKindEigenvalues_czLoxodromicBlock (Real.rpow_pos_of_pos hr0 _) hr_u hsin
  have hρ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      salamonZehnderRho (iwasawaDeform (czLoxodromicBlock r θ hr0.ne') u) =
        Circle.exp θ * Circle.exp (-θ) := by
    rw [salamonZehnderRho_def, hnf u hu]; simp
  have ha : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hb : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  apply Int.cast_injective (α := ℝ)
  rw [hzMaslovIndex_eq_integral_add_endpoint zero_le_one (continuousOn_iwasawaDeform_path _),
    circlePullbackIntegral_congr zero_le_one (fun u hu ↦ by rw [hρ u hu]),
    circlePullbackIntegral_const, hzCanonicalAngleSum_def, hzCanonicalAngleSum_def,
    hzNormSqOneCount_def, hzNormSqOneCount_def, hnf 0 ha, hnf 1 hb]
  simp

private lemma hzMaslovIndex_iwasawaDeform_blockSum_zero {k m : ℕ}
    {A : Matrix.symplecticGroup (Fin k) ℝ} {B : Matrix.symplecticGroup (Fin m) ℝ}
    (hA : hzMaslovIndex 0 1 (iwasawaDeform A) = 0)
    (hB : hzMaslovIndex 0 1 (iwasawaDeform B) = 0) :
    hzMaslovIndex 0 1 (iwasawaDeform (symplecticBlockSum A B)) = 0 := by
  rw [show iwasawaDeform (symplecticBlockSum A B) =
      fun u ↦ symplecticBlockSum (iwasawaDeform A u) (iwasawaDeform B u) from
    funext fun u ↦ iwasawaDeform_symplecticBlockSum A B u]
  change hzMaslovIndex 0 1 (fun u ↦ symplecticReindex finSumFinEquiv
    (symplecticDiamond (iwasawaDeform A u) (iwasawaDeform B u))) = 0
  rw [hzMaslovIndex_symplecticReindex zero_le_one _ (continuousOn_iwasawaDeform_diamond _ _),
    hzMaslovIndex_symplecticDiamond zero_le_one (continuousOn_iwasawaDeform_path _)
      (continuousOn_iwasawaDeform_path _), hA, hB, zero_add]

theorem hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum :
    ∀ {m : ℕ} {B : Matrix.symplecticGroup (Fin m) ℝ}, IsCZStandardBlockSum B →
      hzMaslovIndex 0 1 (iwasawaDeform B) = 0
  | _, B₀, .zero _ => by
    apply Int.cast_injective (α := ℝ)
    rw [hzMaslovIndex_eq_integral_add_endpoint zero_le_one (continuousOn_iwasawaDeform_path B₀)]
    have hρ0 (u : ℝ) : salamonZehnderRho (iwasawaDeform B₀ u) = 1 := by
      rw [salamonZehnderRho_def]
      have hcard : (normFirstKindEigenvalues (iwasawaDeform B₀ u)).card = 0 := by simp
      rw [Multiset.card_eq_zero.mp hcard]; rfl
    have hnf0 (u : ℝ) : normFirstKindEigenvalues (iwasawaDeform B₀ u) = 0 := by
      rw [← Multiset.card_eq_zero, card_normFirstKindEigenvalues, Fintype.card_fin]
    rw [circlePullbackIntegral_congr zero_le_one (fun u _ ↦ by rw [hρ0 u]),
      circlePullbackIntegral_const, hzCanonicalAngleSum_def, hzCanonicalAngleSum_def,
      hzNormSqOneCount_def, hzNormSqOneCount_def, hnf0 0, hnf0 1]
    simp
  | _, _, .hyperbolic β hβ _ hM' => hzMaslovIndex_iwasawaDeform_blockSum_zero
    (hzMaslovIndex_iwasawaDeform_czHyperbolicBlock β hβ)
    (hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum hM')
  | _, _, .elliptic α _ hM' => hzMaslovIndex_iwasawaDeform_blockSum_zero
    (by rw [show iwasawaDeform (czEllipticBlock α) = fun _ ↦ czEllipticBlock α from
      funext (iwasawaDeform_czEllipticBlock α), hzMaslovIndex_const zero_le_one])
    (hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum hM')
  | _, _, .loxodromic r θ hr0 hr1 hsin hM' => hzMaslovIndex_iwasawaDeform_blockSum_zero
    (hzMaslovIndex_iwasawaDeform_czLoxodromicBlock hr0 hr1 hsin)
    (hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum hM')

private lemma circleCanonicalAngle_add_inv {z : Circle} (hz : z ≠ 1) :
    circleCanonicalAngle z + circleCanonicalAngle z⁻¹ = 2 * Real.pi := by
  have hmem := circleCanonicalAngle_mem_Ico z
  have hpos : 0 < circleCanonicalAngle z :=
    lt_of_le_of_ne hmem.1 (Ne.symm (by rwa [ne_eq, circleCanonicalAngle_eq_zero_iff]))
  have hinv_mem : 2 * Real.pi - circleCanonicalAngle z ∈ Ico 0 (2 * Real.pi) :=
    ⟨by linarith [hmem.2], by linarith⟩
  have hexp : Circle.exp (2 * Real.pi - circleCanonicalAngle z) = z⁻¹ := by
    rw [Circle.exp_sub, Circle.exp_two_pi, one_div, exp_circleCanonicalAngle]
  rw [circleCanonicalAngle_eq_of_mem_Ico hinv_mem hexp]
  ring

private lemma endpointCorrection_diff_czLoxodromicBlock {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : Real.sin θ ≠ 0) :
    hzEndpointCorrection (unitaryInclusion (unitaryRetract (czLoxodromicBlock r θ hr0.ne'))) -
        clmEndpointCorrection (unitaryRetract (czLoxodromicBlock r θ hr0.ne')) =
      -(loxodromicBlockCount (czLoxodromicBlock r θ hr0.ne') : ℝ) := by
  have hret : unitaryRetract (czLoxodromicBlock r θ hr0.ne') = unitaryRot2 θ :=
    Subtype.ext (unitaryRetract_czLoxodromicBlock r θ hr0)
  have hnf : normFirstKindEigenvalues
      (unitaryInclusion (unitaryRetract (czLoxodromicBlock r θ hr0.ne'))) =
      {Circle.exp θ, Circle.exp (-θ)} := by
    rw [hret]; exact normFirstKindEigenvalues_unitaryRot2 θ
  have hsq1 : Circle.exp θ ^ 2 ≠ 1 := circle_exp_two_mul_ne_one_of_sin_ne_zero hsin
  have hsq2 : Circle.exp (-θ) ^ 2 ≠ 1 := by
    rw [Circle.exp_neg, inv_pow, ne_eq, inv_eq_one]
    exact hsq1
  have hinv : Circle.exp (-θ) ^ 2 = (Circle.exp θ ^ 2)⁻¹ := by
    rw [Circle.exp_neg, inv_pow]
  have hhz : hzEndpointCorrection
      (unitaryInclusion (unitaryRetract (czLoxodromicBlock r θ hr0.ne'))) = 1 := by
    rw [hzEndpointCorrection_def, hzCanonicalAngleSum_def, hzNormSqOneCount_def, hnf]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    rw [hinv, circleCanonicalAngle_add_inv hsq1, circleOneIndicator_of_ne_one hsq1,
      circleOneIndicator_of_ne_one (hinv ▸ hsq2)]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [div_self hpi]
    norm_num
  have hsour1 : souriau (unitaryRetract (czLoxodromicBlock r θ hr0.ne')) = 1 := by
    refine Subtype.ext ?_
    rw [coe_souriau, unitaryRetract_czLoxodromicBlock r θ hr0, ← Matrix.transpose_map,
      ← map_ofReal_mul_czc, rotMat2_mul_transpose]
    exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
  have hclm : clmEndpointCorrection (unitaryRetract (czLoxodromicBlock r θ hr0.ne')) = 2 := by
    rw [clmEndpointCorrection_def, hsour1, unitaryCanonicalAngleSum_one, unitaryOneEigenCount_one,
      Fintype.card_fin]
    norm_num
  rw [hhz, hclm, loxodromicBlockCount_czLoxodromicBlock hr0 hr1 hsin]
  norm_num

private lemma endpointCorrection_diff_symplecticBlockSum {k m : ℕ}
    (A : Matrix.symplecticGroup (Fin k) ℝ) (B : Matrix.symplecticGroup (Fin m) ℝ) :
    hzEndpointCorrection (unitaryInclusion (unitaryRetract (symplecticBlockSum A B))) -
        clmEndpointCorrection (unitaryRetract (symplecticBlockSum A B)) =
      (hzEndpointCorrection (unitaryInclusion (unitaryRetract A)) -
        clmEndpointCorrection (unitaryRetract A)) +
      (hzEndpointCorrection (unitaryInclusion (unitaryRetract B)) -
        clmEndpointCorrection (unitaryRetract B)) := by
  have hReU : (unitaryRetract (symplecticBlockSum A B) : Matrix (Fin (k + m)) (Fin (k + m)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (unitaryRetract (symplecticDiamond A B) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ) :=
    (iwasawa_symplecticReindex finSumFinEquiv (symplecticDiamond A B)).1
  have hReK : unitaryInclusion (unitaryRetract (symplecticBlockSum A B)) =
      symplecticReindex finSumFinEquiv
        (unitaryInclusion (unitaryRetract (symplecticDiamond A B))) := by
    refine Subtype.ext ?_
    rw [coe_unitaryInclusion, hReU, coe_symplecticReindex, coe_unitaryInclusion]
    ext (i | i) (j | j) <;>
      simp [Matrix.reindex_apply, realify_apply_inl_inl, realify_apply_inl_inr,
        realify_apply_inr_inl, realify_apply_inr_inr]
  have hDiU : (unitaryRetract (symplecticDiamond A B) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ) =
      Matrix.fromBlocks (unitaryRetract A : Matrix (Fin k) (Fin k) ℂ) 0 0
        (unitaryRetract B : Matrix (Fin m) (Fin m) ℂ) :=
    (iwasawa_symplecticDiamond A B).1
  have hDiK : unitaryInclusion (unitaryRetract (symplecticDiamond A B)) =
      symplecticDiamond (unitaryInclusion (unitaryRetract A))
        (unitaryInclusion (unitaryRetract B)) := by
    refine Subtype.ext ?_
    rw [coe_unitaryInclusion, hDiU, Matrix.realify_fromBlocks_zero, coe_symplecticDiamond,
      coe_unitaryInclusion, coe_unitaryInclusion]
  rw [hReK, hzEndpointCorrection_symplecticReindex, hDiK, hzEndpointCorrection_symplecticDiamond,
    clmEndpointCorrection_unitaryReindex finSumFinEquiv _ _ hReU,
    clmEndpointCorrection_unitaryFromBlocks _ _ _ hDiU]
  ring

theorem endpointCorrection_diff_of_isCZStandardBlockSum :
    ∀ {m : ℕ} {B : Matrix.symplecticGroup (Fin m) ℝ}, IsCZStandardBlockSum B →
      hzEndpointCorrection (unitaryInclusion (unitaryRetract B)) -
          clmEndpointCorrection (unitaryRetract B) =
        -(loxodromicBlockCount B : ℝ)
  | _, _, .zero _ => by
    rw [hzEndpointCorrection_unitaryInclusion_of_subsingleton, sub_self,
      loxodromicBlockCount_fin_zero]
    simp
  | _, _, .hyperbolic β hβ _ hM' => by
    rw [endpointCorrection_diff_symplecticBlockSum,
      hzEndpointCorrection_unitaryInclusion_of_subsingleton, sub_self, zero_add,
      endpointCorrection_diff_of_isCZStandardBlockSum hM',
      loxodromicBlockCount_symplecticBlockSum, loxodromicBlockCount_czHyperbolicBlock]
    simp
  | _, _, .elliptic α _ hM' => by
    rw [endpointCorrection_diff_symplecticBlockSum,
      hzEndpointCorrection_unitaryInclusion_of_subsingleton, sub_self, zero_add,
      endpointCorrection_diff_of_isCZStandardBlockSum hM',
      loxodromicBlockCount_symplecticBlockSum, loxodromicBlockCount_czEllipticBlock]
    simp
  | _, _, .loxodromic r θ hr0 hr1 hsin hM' => by
    rw [endpointCorrection_diff_symplecticBlockSum,
      endpointCorrection_diff_czLoxodromicBlock hr0 hr1 hsin,
      endpointCorrection_diff_of_isCZStandardBlockSum hM',
      loxodromicBlockCount_symplecticBlockSum]
    push_cast; ring

end BlockEvaluation

end Papers.arxiv_2609_03061
