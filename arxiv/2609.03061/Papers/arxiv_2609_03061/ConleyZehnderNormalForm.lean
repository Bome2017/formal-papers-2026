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

public import Papers.arxiv_2609_03061.ConleyZehnderBlocks
public import Papers.arxiv_2609_03061.FirstKindEigenvalues

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Symplectic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Conley–Zehnder Distinct-Eigenvalue Normal Form and Smooth Symplectic Paths

This module formalizes the Conley–Zehnder distinct-eigenvalue normal form in
$\mathrm{Sp}(2n, \mathbb{R})$ (`exists_symplectic_conj_isCZStandardBlockSum`) and explicit
$C^\infty$ paths from the identity to conjugating symplectic matrices
(`exists_smooth_path_symplecticGroup`, `exists_smooth_path_conj_isCZStandardBlockSum`),
supporting Section 6 of Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms.

## Main declarations

* `one_notMem_roots_of_nodup`, `neg_one_notMem_roots_of_nodup`: a symplectic matrix with
  distinct complex eigenvalues has neither `+1` nor `-1` as an eigenvalue.
* `exists_symplectic_conj_isCZStandardBlockSum`: every `M ∈ Sp(2m, ℝ)` with distinct complex
  eigenvalues is symplectically conjugate to a standard Conley–Zehnder block sum.
* `exists_smooth_path_symplecticGroup`, `exists_smooth_path_conj_isCZStandardBlockSum`: every
  `X ∈ Sp(2n, ℝ)` connects smoothly to the identity, giving a $C^\infty$ path conjugating a
  distinct-eigenvalue matrix `M` into Conley–Zehnder normal form.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set
open TauCeti (coe_unitaryTorusHom exists_isConj_unitaryTorusHom unitaryTorusHom)
open scoped ComplexOrder _root_.ContDiff MatrixOrder Matrix.Norms.L2Operator

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealCZ {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Conley–Zehnder Distinct-Eigenvalue Normal Form -/

private lemma map_ofReal_mul' {m l p : Type*} [Fintype l] (A : Matrix m l ℝ) (B : Matrix l p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma charpoly_map_ofReal' {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    (A.map Complex.ofReal).charpoly = Polynomial.map Complex.ofRealHom A.charpoly := by
  simpa [Complex.ofRealHom] using (A.charpoly_map Complex.ofRealHom)

private lemma not_nodup_of_isRoot_derivative {p : ℂ[X]} (hp0 : p ≠ 0) {z : ℂ}
    (hz : p.IsRoot z) (hd : p.derivative.IsRoot z) : ¬ p.roots.Nodup := by
  intro hnodup
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hq1 : q.eval z = 0 := by
    have hder := congrArg (Polynomial.eval z) (congrArg Polynomial.derivative hq)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      at hder
    rw [← hd.eq_zero]; exact hder.symm
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq1
  have hmult : 2 ≤ p.roots.count z := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hp0]
    exact ⟨r, by rw [hq, hr, sq]; ring⟩
  have hle : p.roots.count z ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup z
  omega

/-- A symplectic matrix with distinct complex eigenvalues does not have `1` as an eigenvalue. -/
theorem one_notMem_roots_of_nodup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ}
    (hnodup : (M.1.map Complex.ofReal).charpoly.roots.Nodup) :
    (1 : ℂ) ∉ (M.1.map Complex.ofReal).charpoly.roots := by
  intro h1
  have hrootℂ : (M.1.map Complex.ofReal).charpoly.IsRoot 1 := Polynomial.isRoot_of_mem_roots h1
  have hrootℝ : M.1.charpoly.IsRoot 1 := by
    have h0 := hrootℂ.eq_zero
    rw [charpoly_map_ofReal', show (1 : ℂ) = Complex.ofRealHom (1 : ℝ) from rfl,
      Polynomial.eval_map_apply] at h0
    simpa [Polynomial.IsRoot] using h0
  have hdet0 : (1 - M.1).det = 0 := by
    rw [← Matrix.eval_one_charpolyRev, SymplecticGroup.charpolyRev_eq_charpoly M.2]
    exact hrootℝ
  have hderivℝ : M.1.charpoly.derivative.eval 1 = 0 := by
    rw [← SymplecticGroup.charpolyRev_eq_charpoly M.2,
      SymplecticGroup.derivative_eval_one_charpolyRev M.2, hdet0, mul_zero]
  have hderivℂ : (M.1.map Complex.ofReal).charpoly.derivative.IsRoot 1 := by
    rw [charpoly_map_ofReal', Polynomial.derivative_map, Polynomial.IsRoot,
      show (1 : ℂ) = Complex.ofRealHom (1 : ℝ) from rfl, Polynomial.eval_map_apply,
      hderivℝ, map_zero]
  exact not_nodup_of_isRoot_derivative (Matrix.charpoly_monic _).ne_zero hrootℂ hderivℂ hnodup

/-- A symplectic matrix with distinct complex eigenvalues does not have `-1` as an eigenvalue. -/
theorem neg_one_notMem_roots_of_nodup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ}
    (hnodup : (M.1.map Complex.ofReal).charpoly.roots.Nodup) :
    (-1 : ℂ) ∉ (M.1.map Complex.ofReal).charpoly.roots := by
  intro hm1
  have hrootℂ : (M.1.map Complex.ofReal).charpoly.IsRoot (-1) :=
    Polynomial.isRoot_of_mem_roots hm1
  let N : Matrix.symplecticGroup n ℝ := ⟨-M.1, SymplecticGroup.neg_mem M.2⟩
  have hcard_even : Even (Fintype.card (n ⊕ n)) := ⟨Fintype.card n, by rw [Fintype.card_sum]⟩
  have hN_cp : N.1.charpoly = M.1.charpoly.comp (-X) := by
    change (-M.1).charpoly = _
    rw [Matrix.charpoly_neg, hcard_even.neg_one_pow, one_mul]
  have hN_root1 : N.1.charpoly.eval 1 = 0 := by
    rw [hN_cp, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    have h0 := hrootℂ.eq_zero
    rw [charpoly_map_ofReal', show (-1 : ℂ) = Complex.ofRealHom (-1 : ℝ) from by simp,
      Polynomial.eval_map_apply] at h0
    simpa using h0
  have hdet0 : (1 - N.1).det = 0 := by
    rw [← Matrix.eval_one_charpolyRev, SymplecticGroup.charpolyRev_eq_charpoly N.2]
    exact hN_root1
  have hN_deriv1 : N.1.charpoly.derivative.eval 1 = 0 := by
    rw [← SymplecticGroup.charpolyRev_eq_charpoly N.2,
      SymplecticGroup.derivative_eval_one_charpolyRev N.2, hdet0, mul_zero]
  have hM_derivℝ : M.1.charpoly.derivative.eval (-1) = 0 := by
    have hd := congrArg (Polynomial.eval (1 : ℝ)) (congrArg Polynomial.derivative hN_cp)
    simp only [Polynomial.derivative_comp, Polynomial.derivative_neg, Polynomial.derivative_X,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_one, hN_deriv1] at hd
    linarith
  have hderivℂ : (M.1.map Complex.ofReal).charpoly.derivative.IsRoot (-1) := by
    rw [charpoly_map_ofReal', Polynomial.derivative_map, Polynomial.IsRoot,
      show (-1 : ℂ) = Complex.ofRealHom (-1 : ℝ) from by simp, Polynomial.eval_map_apply,
      hM_derivℝ, map_zero]
  exact not_nodup_of_isRoot_derivative (Matrix.charpoly_monic _).ne_zero hrootℂ hderivℂ hnodup

private lemma sympBilin_nondegenerate (m : ℕ) :
    (Matrix.toBilin' (Matrix.J (Fin m) ℝ)).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
  exact (Matrix.isUnit_det_J (Fin m) ℝ).ne_zero

private lemma sympBilinℂ_nondegenerate (m : ℕ) :
    (Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal)).Nondegenerate := by
  rw [show (Matrix.J (Fin m) ℝ).map Complex.ofReal = Matrix.J (Fin m) ℂ from by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp]
  rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
  exact (Matrix.isUnit_det_J (Fin m) ℂ).ne_zero

private lemma sympBilin_isAlt (m : ℕ) :
    (Matrix.toBilin' (Matrix.J (Fin m) ℝ)).IsAlt := by
  intro v
  rw [Matrix.toBilin'_apply']
  have h1 : v ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ v) = -(v ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ v)) := by
    calc v ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ v) = ((Matrix.J (Fin m) ℝ)ᵀ *ᵥ v) ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = -(v ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ v)) := by
          rw [Matrix.J_transpose (Fin m) ℝ, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private lemma sympBilinℂ_mulVec {m : ℕ} (M : Matrix.symplecticGroup (Fin m) ℝ)
    (v w : Fin m ⊕ Fin m → ℂ) :
    Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal)
        (M.1.map Complex.ofReal *ᵥ v) (M.1.map Complex.ofReal *ᵥ w) =
      Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal) v w := by
  simp only [Matrix.toBilin'_apply']
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  have hsp : (M.1.map Complex.ofReal)ᵀ * (Matrix.J (Fin m) ℝ).map Complex.ofReal *
      M.1.map Complex.ofReal = (Matrix.J (Fin m) ℝ).map Complex.ofReal := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul', ← map_ofReal_mul',
      SymplecticGroup.mem_iff'.mp M.2]
  rw [hsp]

private lemma map_ofReal_mulVec_add_I_smul {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (u v : m → ℝ) :
    A.map Complex.ofReal *ᵥ (fun i ↦ (u i : ℂ) + Complex.I * (v i : ℂ)) =
      fun i ↦ ((A *ᵥ u) i : ℂ) + Complex.I * ((A *ᵥ v) i : ℂ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_add, ← mul_assoc,
    Finset.sum_add_distrib, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toBilinℂ_ofReal_add_I {m : ℕ} (u₁ v₁ u₂ v₂ : Fin m ⊕ Fin m → ℝ) :
    let B := Matrix.toBilin' (Matrix.J (Fin m) ℝ)
    let Bℂ := Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal)
    Bℂ (fun i ↦ (u₁ i : ℂ) + Complex.I * (v₁ i : ℂ))
        (fun i ↦ (u₂ i : ℂ) + Complex.I * (v₂ i : ℂ)) =
      ((B u₁ u₂ - B v₁ v₂ : ℝ) : ℂ) + Complex.I * ((B u₁ v₂ + B v₁ u₂ : ℝ) : ℂ) := by
  intro B Bℂ
  have hvec (x y : Fin m ⊕ Fin m → ℝ) :
      Bℂ (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) = (B x y : ℂ) := by
    simp only [B, Bℂ, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  have hl1 : (fun i ↦ (u₁ i : ℂ) + Complex.I * (v₁ i : ℂ)) =
      (fun i ↦ (u₁ i : ℂ)) + Complex.I • (fun i ↦ (v₁ i : ℂ)) := rfl
  have hl2 : (fun i ↦ (u₂ i : ℂ) + Complex.I * (v₂ i : ℂ)) =
      (fun i ↦ (u₂ i : ℂ)) + Complex.I • (fun i ↦ (v₂ i : ℂ)) := rfl
  simp only [hl1, hl2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hvec]
  push_cast
  linear_combination (B v₁ v₂ : ℂ) * Complex.I_sq

private lemma exists_eigenvectorℂ {m : ℕ} (M : Matrix.symplecticGroup (Fin m) ℝ) {μ : ℂ}
    (hμ : μ ∈ (M.1.map Complex.ofReal).charpoly.roots) :
    ∃ z : Fin m ⊕ Fin m → ℂ, z ≠ 0 ∧ M.1.map Complex.ofReal *ᵥ z = μ • z := by
  have hspec : μ ∈ spectrum ℂ (M.1.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspec
  refine ⟨z, hz0, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hz
  exact hz.symm

private lemma exists_ker_pairing_ne_zero {m : ℕ} (M : Matrix.symplecticGroup (Fin m) ℝ)
    (hnodup : (M.1.map Complex.ofReal).charpoly.roots.Nodup)
    {μ : ℂ} (hμ : μ ∈ (M.1.map Complex.ofReal).charpoly.roots)
    {z : Fin m ⊕ Fin m → ℂ} (hz0 : z ≠ 0) (hz : M.1.map Complex.ofReal *ᵥ z = μ • z) :
    ∃ w : Fin m ⊕ Fin m → ℂ, w ≠ 0 ∧ M.1.map Complex.ofReal *ᵥ w = μ⁻¹ • w ∧
      Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal) w z ≠ 0 := by
  let Tℂ : Module.End ℂ (Fin m ⊕ Fin m → ℂ) := Matrix.toLin' (M.1.map Complex.ofReal)
  let Bℂ := Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal)
  have hμ0 : μ ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M (h ▸ hμ)
  have hinv_root : μ⁻¹ ∈ (M.1.map Complex.ofReal).charpoly.roots :=
    inv_mem_roots_symplectic M hμ
  have hrm : (M.1.map Complex.ofReal).charpoly.rootMultiplicity μ⁻¹ = 1 := by
    have hc : (M.1.map Complex.ofReal).charpoly.roots.count μ⁻¹ = 1 :=
      Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup μ⁻¹)
        (Multiset.count_pos.mpr hinv_root)
    rwa [Polynomial.count_roots] at hc
  let f : Module.End ℂ (Fin m ⊕ Fin m → ℂ) := Tℂ - μ⁻¹ • LinearMap.id
  have hgen_dim : Module.finrank ℂ (Tℂ.maxGenEigenspace μ⁻¹) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hrm]
  have hker_le : LinearMap.ker f ≤ Tℂ.maxGenEigenspace μ⁻¹ := fun x hx ↦
    (Module.End.mem_maxGenEigenspace Tℂ μ⁻¹ x).mpr ⟨1, by simpa [f] using hx⟩
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker f) := by
    obtain ⟨v, hv0, hv⟩ := exists_eigenvectorℂ M hinv_root
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, by simp [LinearMap.mem_ker, f, Tℂ, hv]⟩, by simp [hv0]⟩
  have hker_eq : LinearMap.ker f = Tℂ.maxGenEigenspace μ⁻¹ :=
    Submodule.eq_of_le_of_finrank_eq hker_le (by have := Submodule.finrank_mono hker_le; omega)
  have hdisj : Disjoint (LinearMap.ker f) (LinearMap.range f) := by
    rw [Submodule.disjoint_def]
    rintro y hyk ⟨x, rfl⟩
    have hsq : ((Tℂ - μ⁻¹ • (1 : Module.End ℂ (Fin m ⊕ Fin m → ℂ))) ^ 2) x = f (f x) := rfl
    have hx_gen : x ∈ Tℂ.maxGenEigenspace μ⁻¹ := (Module.End.mem_maxGenEigenspace Tℂ μ⁻¹ x).mpr
      ⟨2, by rw [hsq]; simp only [LinearMap.mem_ker] at hyk ⊢; exact hyk⟩
    rwa [← hker_eq, LinearMap.mem_ker] at hx_gen
  have hsup : LinearMap.ker f ⊔ LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.range f)
    rw [hdisj.eq_bot, finrank_bot, add_zero, add_comm, f.finrank_range_add_finrank_ker] at h1
    exact h1
  by_contra! hall
  have hrange : ∀ y ∈ LinearMap.range f, Bℂ y z = 0 := by
    rintro _ ⟨x, rfl⟩
    have hstep : Bℂ (Tℂ x) z = μ⁻¹ * Bℂ x z := by
      have hinv := sympBilinℂ_mulVec M x z
      change Bℂ (M.1.map Complex.ofReal *ᵥ x) (M.1.map Complex.ofReal *ᵥ z) = Bℂ x z at hinv
      have hTx : Tℂ x = M.1.map Complex.ofReal *ᵥ x := rfl
      rw [hz, map_smul, smul_eq_mul] at hinv
      calc Bℂ (Tℂ x) z = μ⁻¹ * (μ * Bℂ (Tℂ x) z) := (inv_mul_cancel_left₀ hμ0 _).symm
        _ = μ⁻¹ * Bℂ x z := by rw [hTx, hinv]
    change Bℂ (Tℂ x - μ⁻¹ • x) z = 0
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hstep, sub_self]
  have hzero : ∀ u, Bℂ u z = 0 := fun u ↦ by
    obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : u ∈ _)
    have hk0 : Bℂ k z = 0 := if hk_eq : k = 0 then hk_eq ▸ by simp
      else hall k hk_eq (sub_eq_zero.mp (by simpa [f, Tℂ] using hk))
    rw [map_add, LinearMap.add_apply, hk0, hrange r hr, add_zero]
  exact hz0 ((sympBilinℂ_nondegenerate m).2 z hzero)

private lemma symplectic_split_subspace {m k : ℕ} (_hm0 : 0 < m)
    (M : Matrix.symplecticGroup (Fin m) ℝ)
    (d : Fin k ⊕ Fin k → (Fin m ⊕ Fin m → ℝ))
    (hd : ∀ x y, Matrix.toBilin' (Matrix.J (Fin m) ℝ) (d x) (d y) = Matrix.J (Fin k) ℝ x y)
    (A₀ : Matrix.symplecticGroup (Fin k) ℝ)
    (hTd : ∀ j, M.1 *ᵥ d j = ∑ i, A₀.1 i j • d i) :
    ∃ (hm : k + (m - k) = m) (X : Matrix.symplecticGroup (Fin m) ℝ)
      (M' : Matrix.symplecticGroup (Fin (m - k)) ℝ),
      X * M * X⁻¹ = symplecticReindex (finCongr hm) (symplecticBlockSum A₀ M') ∧
        (M'.1.map Complex.ofReal).charpoly ∣ (M.1.map Complex.ofReal).charpoly := by
  let B := Matrix.toBilin' (Matrix.J (Fin m) ℝ)
  let T := Matrix.toLin' M.1
  have hB : B.IsAlt := sympBilin_isAlt m
  have hndB : B.Nondegenerate := sympBilin_nondegenerate m
  let W : Submodule ℝ (Fin m ⊕ Fin m → ℝ) := Submodule.span ℝ (Set.range d)
  have hli : LinearIndependent ℝ d := by
    refine B.linearIndependent_of_det_ne_zero ?_
    rw [show (Matrix.of fun x y ↦ B (d x) (d y)) = Matrix.J (Fin k) ℝ from Matrix.ext hd]
    exact (Matrix.isUnit_det_J (Fin k) ℝ).ne_zero
  let bW : Module.Basis (Fin k ⊕ Fin k) ℝ W := Module.Basis.span hli
  have hbW_apply (x : Fin k ⊕ Fin k) : (bW x : Fin m ⊕ Fin m → ℝ) = d x :=
    congrArg Subtype.val (Module.Basis.span_apply hli x)
  have hW_finrank : Module.finrank ℝ W = 2 * k := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hV_finrank : Module.finrank ℝ (Fin m ⊕ Fin m → ℝ) = 2 * m := by
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hk_le : k ≤ m := by
    have := Submodule.finrank_le W; rw [hW_finrank, hV_finrank] at this; omega
  have hm : k + (m - k) = m := Nat.add_sub_of_le hk_le
  have hndW : (B.restrict W).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (fun x y h ↦ hB.isRefl x.1 y.1 h)).2 fun x hx ↦ ?_
    have hmul : bW.repr x ᵥ* Matrix.J (Fin k) ℝ = 0 := by
      ext j
      have hbx : B x.1 (d j) = 0 := by simpa [hbW_apply] using hx (bW j)
      have hxsum : x = ∑ i, bW.repr x i • bW i := (bW.sum_repr x).symm
      have h1 : B x.1 (d j) = ∑ i, bW.repr x i * B (d i) (d j) := by
        conv_lhs => rw [hxsum, Submodule.coe_sum]
        simp only [map_sum, LinearMap.sum_apply, Submodule.coe_smul, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hbW_apply]
      rw [h1] at hbx; simpa [Matrix.vecMul, dotProduct, B, hd] using hbx
    have hJ : (Matrix.J (Fin k) ℝ) * (-Matrix.J (Fin k) ℝ) = 1 := by
      rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
    have hcoeff := congrArg (fun v ↦ v ᵥ* (-Matrix.J (Fin k) ℝ)) hmul
    rw [Matrix.vecMul_vecMul, hJ, Matrix.vecMul_one, Matrix.zero_vecMul] at hcoeff
    exact bW.repr.injective (by ext i; simpa using congrFun hcoeff i)
  let Z : Submodule ℝ (Fin m ⊕ Fin m → ℝ) := B.orthogonal W
  have hdisj : Disjoint W Z :=
    LinearMap.BilinForm.disjoint_orthogonal_of_restrict_nondegenerate hndW
  have hW_inv : ∀ w ∈ W, T w ∈ W := fun w hw ↦ Submodule.span_induction
    (fun _ ⟨j, hj⟩ ↦ hj ▸ (show M.1 *ᵥ d j ∈ W by
      rw [hTd j]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩))) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hw
  have hW_surj : Function.Surjective (T.restrict fun _ hx ↦ hW_inv _ hx) :=
    LinearMap.injective_iff_surjective.mp fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <|
      Matrix.eq_zero_of_mulVec_eq_zero
        (by rw [SymplecticGroup.det_eq_one M.2]; exact one_ne_zero)
        (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact congrArg Subtype.val hxy)
  have hZ_inv : ∀ z ∈ Z, T z ∈ Z := fun z hz w hw ↦ by
    obtain ⟨⟨w', hw'⟩, hww'⟩ := hW_surj ⟨w, hw⟩
    have hw'w : T w' = w := congrArg Subtype.val hww'
    rw [← hw'w]
    have hBT : B (T w') (T z) = B w' z := by
      change B (M.1 *ᵥ w') (M.1 *ᵥ z) = B w' z
      simp only [B, Matrix.toBilin'_apply']
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, SymplecticGroup.mem_iff'.mp M.2]
    exact hBT.trans (hz w' hw')
  have hsup : W ⊔ Z = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal hB.isRefl W
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hndB, inf_bot_eq, finrank_bot, add_zero] at hsum
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq W Z
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup_dim
    exact hsup_dim.trans hsum
  have hndZ : (B.restrict Z).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (fun x y h ↦ hB.isRefl x.1 y.1 h)).2 fun z hz ↦ Subtype.ext (hndB.1 z.1 fun u ↦ ?_)
    obtain ⟨w, hw, z', hz', rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : u ∈ _)
    have hwz : B z.1 w = 0 := by rw [← hB.neg_eq]; simp [z.2 w hw]
    have hzz' : B z.1 z' = 0 := hz ⟨z', hz'⟩
    rw [map_add, hwz, hzz', add_zero]
  have hZ_alt : (B.restrict Z).IsAlt := fun z ↦ hB.self_eq_zero z.1
  obtain ⟨m', c, hc⟩ := hZ_alt.exists_basis_toMatrix_eq_J hndZ
  have hm' : m' = m - k := by
    have hZ_dim : Module.finrank ℝ Z = 2 * m' := by
      rw [Module.finrank_eq_card_basis c, Fintype.card_sum, Fintype.card_fin, two_mul]
    have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal hB.isRefl W
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hndB, inf_bot_eq, finrank_bot, add_zero,
      hW_finrank, hV_finrank, hZ_dim] at hsum; omega
  let c' : Module.Basis (Fin (m - k) ⊕ Fin (m - k)) ℝ Z :=
    c.reindex (Equiv.sumCongr (finCongr hm') (finCongr hm'))
  let d₂ : Fin (m - k) ⊕ Fin (m - k) → (Fin m ⊕ Fin m → ℝ) := fun x ↦ (c' x).1
  have hd₂ : ∀ x y, B (d₂ x) (d₂ y) = Matrix.J (Fin (m - k)) ℝ x y := fun x y ↦ by
    have hcx : B (c' x).1 (c' y).1 = Matrix.J (Fin m') ℝ
        (Equiv.sumCongr (finCongr hm'.symm) (finCongr hm'.symm) x)
        (Equiv.sumCongr (finCongr hm'.symm) (finCongr hm'.symm) y) := by
      simpa [c', LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hc
        (Equiv.sumCongr (finCongr hm'.symm) (finCongr hm'.symm) x))
        (Equiv.sumCongr (finCongr hm'.symm) (finCongr hm'.symm) y)
    rw [show d₂ x = (c' x).1 from rfl, show d₂ y = (c' y).1 from rfl, hcx,
      ← reindex_J (finCongr hm')]
    simp [Matrix.reindex_apply]
  have hd₁₂ : ∀ x y, B (d x) (d₂ y) = 0 := fun x y ↦
    (c' y).2 (d x) (Submodule.subset_span ⟨x, rfl⟩)
  let A₂ : Matrix (Fin (m - k) ⊕ Fin (m - k)) (Fin (m - k) ⊕ Fin (m - k)) ℝ :=
    LinearMap.toMatrix c' c' (T.restrict hZ_inv)
  have hTd₂ : ∀ j, M.1 *ᵥ d₂ j = ∑ i, A₂ i j • d₂ i := fun j ↦ by
    have h3 := congrArg Subtype.val (c'.sum_repr (T.restrict hZ_inv (c' j)))
    rw [Submodule.coe_sum] at h3
    exact h3.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      dsimp [A₂]
      rw [LinearMap.toMatrix_apply])
  have hA₂ : A₂ ∈ Matrix.symplecticGroup (Fin (m - k)) ℝ := by
    rw [SymplecticGroup.mem_iff']; ext x y
    have hBT : B (T (d₂ x)) (T (d₂ y)) = B (d₂ x) (d₂ y) := by
      change B (M.1 *ᵥ d₂ x) (M.1 *ᵥ d₂ y) = B (d₂ x) (d₂ y)
      simp only [B, Matrix.toBilin'_apply']
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, SymplecticGroup.mem_iff'.mp M.2]
    have h1 : B (M.1 *ᵥ d₂ x) (M.1 *ᵥ d₂ y) = (A₂ᵀ * Matrix.J (Fin (m - k)) ℝ * A₂) x y := by
      rw [hTd₂ x, hTd₂ y]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hd₂,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change B (M.1 *ᵥ d₂ x) (M.1 *ᵥ d₂ y) = B (d₂ x) (d₂ y) at hBT
    rwa [h1, hd₂ x y] at hBT
  let M' : Matrix.symplecticGroup (Fin (m - k)) ℝ := ⟨A₂, hA₂⟩
  let eSum : Fin m ⊕ Fin m ≃ (Fin k ⊕ Fin k) ⊕ (Fin (m - k) ⊕ Fin (m - k)) :=
    (Equiv.sumCongr (finCongr hm).symm (finCongr hm).symm).trans
      ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
        (Equiv.sumSumSumComm (Fin k) (Fin (m - k)) (Fin k) (Fin (m - k))))
  let dFull : Fin m ⊕ Fin m → (Fin m ⊕ Fin m → ℝ) := (Sum.elim d d₂) ∘ eSum
  have hdFull : ∀ x y, B (dFull x) (dFull y) = Matrix.J (Fin m) ℝ x y := fun x y ↦ by
    have hd₀ : ∀ u v, B (Sum.elim d d₂ u) (Sum.elim d d₂ v) =
        Matrix.fromBlocks (Matrix.J (Fin k) ℝ) 0 0 (Matrix.J (Fin (m - k)) ℝ) u v := by
      rintro (u | u) (v | v)
      exacts [hd u v, hd₁₂ u v, by rw [← hB.neg_eq]; simp [hd₁₂ v u], hd₂ u v]
    have hJ : (Matrix.fromBlocks (Matrix.J (Fin k) ℝ) 0 0 (Matrix.J (Fin (m - k)) ℝ)).submatrix
        eSum eSum = Matrix.J (Fin m) ℝ := by
      change ((Matrix.fromBlocks (Matrix.J (Fin k) ℝ) 0 0 (Matrix.J (Fin (m - k)) ℝ)).submatrix
          (Equiv.sumSumSumComm _ _ _ _) (Equiv.sumSumSumComm _ _ _ _)).submatrix
          ((Equiv.sumCongr (finCongr hm).symm (finCongr hm).symm).trans
            (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm))
          ((Equiv.sumCongr (finCongr hm).symm (finCongr hm).symm).trans
            (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)) = Matrix.J (Fin m) ℝ
      rw [← Matrix.symplecticSum_def, Matrix.symplecticSum_J]
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    change B (Sum.elim d d₂ (eSum x)) (Sum.elim d d₂ (eSum y)) = _
    rw [hd₀ (eSum x) (eSum y), ← Matrix.submatrix_apply
      (Matrix.fromBlocks (Matrix.J (Fin k) ℝ) 0 0 (Matrix.J (Fin (m - k)) ℝ)) eSum eSum x y, hJ]
  have hliFull : LinearIndependent ℝ dFull := by
    refine B.linearIndependent_of_det_ne_zero ?_
    rw [show (Matrix.of fun x y ↦ B (dFull x) (dFull y)) = Matrix.J (Fin m) ℝ from
      Matrix.ext hdFull]
    exact (Matrix.isUnit_det_J (Fin m) ℝ).ne_zero
  let bFull : Module.Basis (Fin m ⊕ Fin m) ℝ (Fin m ⊕ Fin m → ℝ) :=
    Module.Basis.mk hliFull (le_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hliFull, Module.finrank_pi])).symm)
  have hbFull_apply (x : Fin m ⊕ Fin m) : bFull x = dFull x := by
    simp [bFull, Module.Basis.coe_mk]
  let Pmat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    (Pi.basisFun ℝ (Fin m ⊕ Fin m)).toMatrix bFull
  have hPmat_col (j : Fin m ⊕ Fin m) : (fun i ↦ Pmat i j) = dFull j := by
    ext i; simp [Pmat, Module.Basis.toMatrix_apply, hbFull_apply]
  have hPsp : Pmat ∈ Matrix.symplecticGroup (Fin m) ℝ := by
    rw [SymplecticGroup.mem_iff']; ext x y
    have h1 : (Pmatᵀ * Matrix.J (Fin m) ℝ * Pmat) x y = B (dFull x) (dFull y) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B,
        Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun (hPmat_col x) i]
      congr 1; ext j
      rw [congrFun (hPmat_col y) j]
    exact h1.trans (hdFull x y)
  let P : Matrix.symplecticGroup (Fin m) ℝ := ⟨Pmat, hPsp⟩
  let N : Matrix.symplecticGroup (Fin m) ℝ :=
    symplecticReindex (finCongr hm) (symplecticBlockSum A₀ M')
  have hN_eq : N.1 = (Matrix.fromBlocks A₀.1 0 0 M'.1).submatrix eSum eSum := by
    ext x y
    simp only [N, coe_symplecticReindex, coe_symplecticBlockSum, Matrix.symplecticSum_def,
      Matrix.reindex_apply, Matrix.submatrix_apply, eSum, Equiv.trans_apply,
      Equiv.sumCongr_apply, Equiv.sumCongr_symm, finCongr_symm]
  have hTdFull : ∀ j : Fin m ⊕ Fin m, M.1 *ᵥ dFull j = ∑ i, N.1 i j • dFull i := fun j ↦ by
    have hraw : ∀ u, M.1 *ᵥ Sum.elim d d₂ u =
        ∑ v, (Matrix.fromBlocks A₀.1 0 0 M'.1) v u • Sum.elim d d₂ v := by
      rintro (u | u)
      · simp [hTd u]
      · simp [M', hTd₂ u]
    change M.1 *ᵥ Sum.elim d d₂ (eSum j) = _
    rw [hraw (eSum j), ← Equiv.sum_comp eSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hN_eq, Matrix.submatrix_apply]; rfl
  have hMP : M.1 * P.1 = P.1 * N.1 := by
    ext i j
    have hL : (M.1 * P.1) i j = (M.1 *ᵥ dFull j) i := by
      change ∑ r, M.1 i r * Pmat r j = ∑ r, M.1 i r * dFull j r
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← hPmat_col j]
    have hR : (P.1 * N.1) i j = (∑ r, N.1 r j • dFull r) i := by
      rw [Matrix.mul_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change Pmat i r * N.1 r j = N.1 r j * dFull r i
      rw [← congrFun (hPmat_col r) i, mul_comm]
    rw [hL, hR, hTdFull j]
  have hconj : P⁻¹ * M * P = N := Subtype.ext <| by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_assoc, hMP, ← Matrix.mul_assoc,
      show (P⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1 * P.1 = 1 from
        congrArg Subtype.val (inv_mul_cancel P), Matrix.one_mul]
  have hcp_eq : M.1.charpoly = A₀.1.charpoly * M'.1.charpoly := by
    have hPunit : IsUnit P.1 := (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [SymplecticGroup.det_eq_one P.2]; exact isUnit_one)
    have hN_cp : N.1.charpoly = M.1.charpoly := by
      have hp : N.1 = P.1⁻¹ * M.1 * P.1 := by
        rw [← hconj, Submonoid.coe_mul, Submonoid.coe_mul,
          show (P⁻¹ : Matrix.symplecticGroup (Fin m) ℝ).1 = P.1⁻¹ from
            (Matrix.inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel P))).symm]
      rw [hp, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPunit), Matrix.mul_one]
    rw [← hN_cp, hN_eq, show (Matrix.fromBlocks A₀.1 0 0 M'.1).submatrix eSum eSum =
        Matrix.reindex eSum.symm eSum.symm (Matrix.fromBlocks A₀.1 0 0 M'.1) from rfl,
      Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
  refine ⟨hm, P⁻¹, M', by simpa [inv_inv] using hconj, ?_⟩
  rw [charpoly_map_ofReal', charpoly_map_ofReal', hcp_eq, Polynomial.map_mul]
  exact dvd_mul_left _ _

private lemma nodup_roots_of_dvd {p q : ℂ[X]} (hp0 : p ≠ 0) (hdvd : q ∣ p)
    (hnodup : p.roots.Nodup) : q.roots.Nodup := by
  obtain ⟨r, rfl⟩ := hdvd
  have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hr0 : r ≠ 0 := fun h ↦ hp0 (by simp [h])
  rw [Polynomial.roots_mul (mul_ne_zero hq0 hr0)] at hnodup
  exact Multiset.nodup_add.mp hnodup |>.1

private lemma symplectic_split_step {m : ℕ} (hm0 : 0 < m)
    (M : Matrix.symplecticGroup (Fin m) ℝ)
    (hnodup : (M.1.map Complex.ofReal).charpoly.roots.Nodup) :
    (∃ (β : ℝ) (hβ : β ≠ 0) (_ : |β| ≠ 1) (hm : 1 + (m - 1) = m)
        (X : Matrix.symplecticGroup (Fin m) ℝ) (M' : Matrix.symplecticGroup (Fin (m - 1)) ℝ),
      X * M * X⁻¹ = symplecticReindex (finCongr hm)
        (symplecticBlockSum (czHyperbolicBlock β hβ) M') ∧
        (M'.1.map Complex.ofReal).charpoly.roots.Nodup) ∨
    (∃ (α : ℝ) (_ : Real.sin α ≠ 0) (hm : 1 + (m - 1) = m)
        (X : Matrix.symplecticGroup (Fin m) ℝ) (M' : Matrix.symplecticGroup (Fin (m - 1)) ℝ),
      X * M * X⁻¹ = symplecticReindex (finCongr hm)
        (symplecticBlockSum (czEllipticBlock α) M') ∧
        (M'.1.map Complex.ofReal).charpoly.roots.Nodup) ∨
    (∃ (r θ : ℝ) (hr0 : 0 < r) (_ : r < 1) (_ : Real.sin θ ≠ 0) (hm : 2 + (m - 2) = m)
        (X : Matrix.symplecticGroup (Fin m) ℝ) (M' : Matrix.symplecticGroup (Fin (m - 2)) ℝ),
      X * M * X⁻¹ = symplecticReindex (finCongr hm)
        (symplecticBlockSum (czLoxodromicBlock r θ hr0.ne') M') ∧
        (M'.1.map Complex.ofReal).charpoly.roots.Nodup) := by
  have hne : (M.1.map Complex.ofReal).charpoly.roots ≠ 0 := by
    have hdeg : (M.1.map Complex.ofReal).charpoly.roots.card =
        (M.1.map Complex.ofReal).charpoly.natDegree := IsAlgClosed.card_roots_eq_natDegree
    rw [Matrix.charpoly_natDegree_eq_dim] at hdeg
    intro h0; rw [h0, Multiset.card_zero, Fintype.card_sum, Fintype.card_fin] at hdeg; omega
  obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero hne
  let B := Matrix.toBilin' (Matrix.J (Fin m) ℝ)
  let Bℂ := Matrix.toBilin' ((Matrix.J (Fin m) ℝ).map Complex.ofReal)
  have hB : B.IsAlt := sympBilin_isAlt m
  have hcp_ne0 : (M.1.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  by_cases him0 : μ₀.im = 0
  · -- Case 1: Real eigenvalue `β` -> hyperbolic Type 1 block
    left
    let β : ℝ := μ₀.re
    have hμ_eq : μ₀ = (β : ℂ) := Complex.ext rfl him0
    have hβ0 : β ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M
      (by rwa [hμ_eq, h, Complex.ofReal_zero] at hμ₀)
    have hβabs : |β| ≠ 1 := by
      intro habs
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
      · exact one_notMem_roots_of_nodup hnodup (by simpa [hμ_eq, h1] using hμ₀)
      · exact neg_one_notMem_roots_of_nodup hnodup (by simpa [hμ_eq, hm1] using hμ₀)
    have hroot_re : M.1.charpoly.IsRoot β := by
      have h0 := (Polynomial.isRoot_of_mem_roots hμ₀).eq_zero
      rw [hμ_eq, charpoly_map_ofReal', show (β : ℂ) = Complex.ofRealHom β from rfl,
        Polynomial.eval_map_apply] at h0
      simpa [Polynomial.IsRoot] using h0
    obtain ⟨e, he0, he⟩ : ∃ e : Fin m ⊕ Fin m → ℝ, e ≠ 0 ∧ M.1 *ᵥ e = β • e := by
      have hspec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot_re
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
      obtain ⟨e, he0, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspec
      refine ⟨e, he0, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at he
      exact he.symm
    have heℂ : M.1.map Complex.ofReal *ᵥ (fun i ↦ (e i : ℂ)) =
        (β : ℂ) • (fun i ↦ (e i : ℂ)) := by
      ext i; have := congrFun he i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum] at this ⊢
      exact_mod_cast this
    have heℂ0 : (fun i ↦ (e i : ℂ)) ≠ 0 := fun h ↦ he0 (funext fun i ↦ by
      simpa using congrArg Complex.re (congrFun h i))
    obtain ⟨wℂ, -, hwℂ, hBw⟩ := exists_ker_pairing_ne_zero M hnodup (hμ_eq ▸ hμ₀) heℂ0 heℂ
    let wRe : Fin m ⊕ Fin m → ℝ := fun i ↦ (wℂ i).re
    let wIm : Fin m ⊕ Fin m → ℝ := fun i ↦ (wℂ i).im
    have hw_parts : M.1 *ᵥ wRe = β⁻¹ • wRe ∧ M.1 *ᵥ wIm = β⁻¹ • wIm := by
      have hw_eq := hwℂ
      have hwℂ_eq : wℂ = fun i ↦ (wRe i : ℂ) + Complex.I * (wIm i : ℂ) := by
        ext i; apply Complex.ext <;> simp [wRe, wIm]
      rw [hwℂ_eq, map_ofReal_mulVec_add_I_smul, ← Complex.ofReal_inv] at hw_eq
      constructor <;> ext i
      · simpa [wRe, wIm] using congrArg Complex.re (congrFun hw_eq i)
      · simpa [wRe, wIm] using congrArg Complex.im (congrFun hw_eq i)
    have hB_or : B wRe e ≠ 0 ∨ B wIm e ≠ 0 := by
      by_contra! hboth; apply hBw
      have hwℂ_eq : wℂ = fun i ↦ (wRe i : ℂ) + Complex.I * (wIm i : ℂ) := by
        ext i; apply Complex.ext <;> simp [wRe, wIm]
      let zv : Fin m ⊕ Fin m → ℝ := 0
      have he_eq : (fun i ↦ (e i : ℂ)) = fun i ↦ (e i : ℂ) + Complex.I * (zv i : ℂ) := by
        simp [zv]
      change Bℂ wℂ (fun i ↦ (e i : ℂ)) = 0
      rw [hwℂ_eq, he_eq, toBilinℂ_ofReal_add_I]
      simp [B, zv, hboth.1, hboth.2]
    obtain ⟨w₀, hw₀_eig, hw₀_B⟩ : ∃ w₀ : Fin m ⊕ Fin m → ℝ,
        M.1 *ᵥ w₀ = β⁻¹ • w₀ ∧ B w₀ e ≠ 0 :=
      hB_or.elim (fun h ↦ ⟨wRe, hw_parts.1, h⟩) (fun h ↦ ⟨wIm, hw_parts.2, h⟩)
    let f : Fin m ⊕ Fin m → ℝ := (B w₀ e)⁻¹ • w₀
    have hfe : B f e = 1 := by
      change B ((B w₀ e)⁻¹ • w₀) e = 1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw₀_B]
    have hf_eig : M.1 *ᵥ f = β⁻¹ • f := by rw [Matrix.mulVec_smul, hw₀_eig, smul_comm]
    let d : Fin 1 ⊕ Fin 1 → (Fin m ⊕ Fin m → ℝ) := Sum.elim (fun _ ↦ e) (fun _ ↦ f)
    have hd : ∀ x y, B (d x) (d y) = Matrix.J (Fin 1) ℝ x y := by
      rintro (x | x) (y | y) <;> (fin_cases x; fin_cases y)
      · exact hB.self_eq_zero e
      · rw [← hB.neg_eq]; simp [d, Matrix.J, hfe]
      · simp [Matrix.J, d, hfe]
      · exact hB.self_eq_zero f
    have hTd : ∀ j, M.1 *ᵥ d j = ∑ i, (czHyperbolicBlock β hβ0).1 i j • d i := by
      rintro (j | j) <;> fin_cases j
      · simpa [d, coe_czHyperbolicBlock, Fintype.sum_sum_type, Fin.sum_univ_one] using he
      · simpa [d, coe_czHyperbolicBlock, Fintype.sum_sum_type, Fin.sum_univ_one] using hf_eig
    obtain ⟨hm, X, M', hconj, hdvd⟩ :=
      symplectic_split_subspace hm0 M d hd (czHyperbolicBlock β hβ0) hTd
    exact ⟨β, hβ0, hβabs, hm, X, M', hconj, nodup_roots_of_dvd hcp_ne0 hdvd hnodup⟩
  · right
    by_cases hnorm1 : ‖μ₀‖ = 1
    · -- Case 2: Non-real unit eigenvalue -> elliptic Type 2 block
      left
      let θ := Complex.arg μ₀
      have hμ_ne0 : μ₀ ≠ 0 := fun h ↦ him0 (by simp [h])
      have hμ_eq : μ₀ = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
        have h := Complex.norm_mul_exp_arg_mul_I μ₀
        rw [hnorm1, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin] at h
        exact h.symm.trans (by ring)
      have hsin : Real.sin θ ≠ 0 := fun hs ↦ him0 (by
        have := congrArg Complex.im hμ_eq
        simp only [hs, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, add_zero] at this
        exact this)
      obtain ⟨z, hz0, hz⟩ := exists_eigenvectorℂ M hμ₀
      let u : Fin m ⊕ Fin m → ℝ := fun i ↦ (z i).re
      let v : Fin m ⊕ Fin m → ℝ := fun i ↦ (z i).im
      have hz_eq : z = fun i ↦ (u i : ℂ) + Complex.I * (v i : ℂ) := by
        ext i; apply Complex.ext <;> simp [u, v]
      have hT_uv : M.1 *ᵥ u = Real.cos θ • u - Real.sin θ • v ∧
          M.1 *ᵥ v = Real.sin θ • u + Real.cos θ • v := by
        have h1 := hz
        rw [hz_eq, map_ofReal_mulVec_add_I_smul, hμ_eq] at h1
        constructor <;> ext i
        · have hre := congrArg Complex.re (congrFun h1 i)
          simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add, Pi.sub_apply] at hre ⊢
          linarith
        · have him := congrArg Complex.im (congrFun h1 i)
          simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add, Pi.add_apply] at him ⊢
          linarith
      obtain ⟨w, hw0, hw, hBw⟩ := exists_ker_pairing_ne_zero M hnodup hμ₀ hz0 hz
      let zConj : Fin m ⊕ Fin m → ℂ := fun i ↦ star (z i)
      have hzConj0 : zConj ≠ 0 := fun h ↦ hz0 (funext fun i ↦ by
        simpa [zConj] using congrArg star (congrFun h i))
      have hinv_star : μ₀⁻¹ = star μ₀ := inv_eq_of_mul_eq_one_right (by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
          Complex.ofReal_one])
      have hzConj_eig : M.1.map Complex.ofReal *ᵥ zConj = μ₀⁻¹ • zConj := by
        ext i
        have := congrArg star (congrFun hz i)
        simpa [zConj, hinv_star, Matrix.mulVec, dotProduct, Complex.star_def,
          map_sum, map_mul] using this
      have hrm : (M.1.map Complex.ofReal).charpoly.rootMultiplicity μ₀⁻¹ = 1 := by
        have hc : (M.1.map Complex.ofReal).charpoly.roots.count μ₀⁻¹ = 1 :=
          Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup μ₀⁻¹)
            (Multiset.count_pos.mpr (inv_mem_roots_symplectic M hμ₀))
        rwa [Polynomial.count_roots] at hc
      have hdim : Module.finrank ℂ (symplecticGenEigenspace M.1 μ₀⁻¹) = 1 := by
        rw [finrank_symplecticGenEigenspace, hrm]
      have hw_mem : w ∈ symplecticGenEigenspace M.1 μ₀⁻¹ :=
        (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [Matrix.toLin'_apply, hw]⟩
      have hzC_mem : zConj ∈ symplecticGenEigenspace M.1 μ₀⁻¹ :=
        (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [Matrix.toLin'_apply, hzConj_eig]⟩
      obtain ⟨c, hc⟩ : ∃ c : ℂ, w = c • zConj := by
        by_contra! hnot
        have hli2 : LinearIndependent ℂ ![zConj, w] := by
          rw [LinearIndependent.pair_iff]
          intro a b hab
          by_cases hb0 : b = 0
          · subst hb0; simp only [zero_smul, add_zero] at hab
            exact ⟨(smul_eq_zero.mp hab).resolve_right hzConj0, rfl⟩
          · exfalso; refine hnot (-b⁻¹ * a) ?_
            have h1 := congrArg (b⁻¹ • ·) hab
            simp only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h1
            exact (eq_neg_of_add_eq_zero_right h1).trans (by rw [neg_mul, neg_smul])
        have h2le : 2 ≤ Module.finrank ℂ (symplecticGenEigenspace M.1 μ₀⁻¹) := by
          have hsub : Submodule.span ℂ (Set.range ![zConj, w]) ≤
              symplecticGenEigenspace M.1 μ₀⁻¹ :=
            Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
          have hfin := Submodule.finrank_mono hsub
          rwa [finrank_span_eq_card hli2, Fintype.card_fin] at hfin
        omega
      have hBzC : Bℂ zConj z ≠ 0 := fun h0 ↦ hBw (by rw [hc, map_smul, LinearMap.smul_apply,
        smul_eq_mul, h0, mul_zero])
      have hBzC_eq : Bℂ zConj z = Complex.I * ((-2 * B v u : ℝ) : ℂ) := by
        let nv : Fin m ⊕ Fin m → ℝ := -v
        have hzC_eq : zConj = fun i ↦ (u i : ℂ) + Complex.I * (nv i : ℂ) := by
          ext i; apply Complex.ext <;> simp [zConj, u, v, nv]
        change Bℂ zConj z = _
        rw [hzC_eq, hz_eq, toBilinℂ_ofReal_add_I]
        have hBuv : B u v = -B v u := (hB.neg_eq v u).symm
        have hBv_neg : B nv u = -B v u := by dsimp [nv]; simp
        have hBself : B nv v = 0 := by dsimp [nv]; simp [hB.self_eq_zero]
        rw [hB.self_eq_zero u, hBself, sub_zero, hBuv, hBv_neg]
        push_cast; simp; ring
      have hBvu : B v u ≠ 0 := fun h ↦ hBzC (by rw [hBzC_eq, h]; simp)
      by_cases hpos : 0 < B v u
      · let s := (Real.sqrt (B v u))⁻¹
        have hs2 : s ^ 2 * B v u = 1 := by
          rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        let d : Fin 1 ⊕ Fin 1 → (Fin m ⊕ Fin m → ℝ) := Sum.elim (fun _ ↦ s • u) (fun _ ↦ s • v)
        have hd : ∀ x y, B (d x) (d y) = Matrix.J (Fin 1) ℝ x y := by
          rintro (x | x) (y | y) <;> (fin_cases x; fin_cases y)
          · exact hB.self_eq_zero _
          · simp only [d, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply, smul_eq_mul,
              Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply_eq]
            have hBuv : B u v = -B v u := (hB.neg_eq v u).symm
            rw [hBuv]
            linarith [hs2, show s * (s * -B v u) = -(s ^ 2 * B v u) by ring]
          · simp only [d, Sum.elim_inr, Sum.elim_inl, map_smul, LinearMap.smul_apply, smul_eq_mul,
              Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq]
            linarith [hs2, show s * (s * B v u) = s ^ 2 * B v u by ring]
          · exact hB.self_eq_zero _
        have hTd : ∀ j, M.1 *ᵥ d j = ∑ i, (czEllipticBlock (-θ)).1 i j • d i := by
          rintro (j | j) <;> fin_cases j
          · simp only [d, Sum.elim_inl, coe_czEllipticBlock, coe_planarRot, Fintype.sum_sum_type,
              Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
              Matrix.scalar_apply, Real.cos_neg, Real.sin_neg,
              Matrix.mulVec_smul, hT_uv.1]
            ext i; simp; ring
          · simp only [d, Sum.elim_inr, coe_czEllipticBlock, coe_planarRot, Fintype.sum_sum_type,
              Fin.sum_univ_one, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
              Matrix.scalar_apply, Real.cos_neg, Real.sin_neg, neg_neg,
              Matrix.mulVec_smul, hT_uv.2]
            ext i; simp; ring
        obtain ⟨hm, X, M', hconj, hdvd⟩ :=
          symplectic_split_subspace hm0 M d hd (czEllipticBlock (-θ)) hTd
        exact ⟨-θ, by simpa using neg_ne_zero.mpr hsin, hm, X, M', hconj,
          nodup_roots_of_dvd hcp_ne0 hdvd hnodup⟩
      · have hneg : 0 < -B v u := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hBvu)
        let s := (Real.sqrt (-B v u))⁻¹
        have hs2 : s ^ 2 * (-B v u) = 1 := by
          rw [inv_pow, Real.sq_sqrt hneg.le, inv_mul_cancel₀ hneg.ne']
        let d : Fin 1 ⊕ Fin 1 → (Fin m ⊕ Fin m → ℝ) := Sum.elim (fun _ ↦ s • v) (fun _ ↦ s • u)
        have hd : ∀ x y, B (d x) (d y) = Matrix.J (Fin 1) ℝ x y := by
          rintro (x | x) (y | y) <;> (fin_cases x; fin_cases y)
          · exact hB.self_eq_zero _
          · simp only [d, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply, smul_eq_mul,
              Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply_eq]
            linarith [hs2, show s * (s * B v u) = -(s ^ 2 * (-B v u)) by ring]
          · simp only [d, Sum.elim_inr, Sum.elim_inl, map_smul, LinearMap.smul_apply, smul_eq_mul,
              Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq]
            have hBuv : B u v = -B v u := (hB.neg_eq v u).symm
            rw [hBuv]
            linarith [hs2, show s * (s * -B v u) = s ^ 2 * (-B v u) by ring]
          · exact hB.self_eq_zero _
        have hTd : ∀ j, M.1 *ᵥ d j = ∑ i, (czEllipticBlock θ).1 i j • d i := by
          rintro (j | j) <;> fin_cases j
          · simp only [d, Sum.elim_inl, coe_czEllipticBlock, coe_planarRot, Fintype.sum_sum_type,
              Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
              Matrix.scalar_apply, Matrix.mulVec_smul, hT_uv.2]
            ext i; simp; ring
          · simp only [d, Sum.elim_inr, coe_czEllipticBlock, coe_planarRot, Fintype.sum_sum_type,
              Fin.sum_univ_one, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
              Matrix.scalar_apply, Matrix.mulVec_smul, hT_uv.1]
            ext i; simp; ring
        obtain ⟨hm, X, M', hconj, hdvd⟩ :=
          symplectic_split_subspace hm0 M d hd (czEllipticBlock θ) hTd
        exact ⟨θ, hsin, hm, X, M', hconj, nodup_roots_of_dvd hcp_ne0 hdvd hnodup⟩
    · -- Case 3: Non-real eigenvalue with `‖μ₀‖ ≠ 1` -> loxodromic Type 3 block
      right
      let μ := if ‖μ₀‖ < 1 then μ₀ else (star μ₀)⁻¹
      have hμ_mem : μ ∈ (M.1.map Complex.ofReal).charpoly.roots := by
        dsimp [μ]; split_ifs
        · exact hμ₀
        · exact star_inv_mem_roots_symplectic M hμ₀
      have hμ_ne0 : μ ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M (h ▸ hμ_mem)
      have hr0 : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne0
      have hr1 : ‖μ‖ < 1 := by
        dsimp [μ]; split_ifs with hlt
        · exact hlt
        · have hgt : 1 < ‖μ₀‖ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hnorm1)
          rw [norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ hgt
      have hμ_im : μ.im ≠ 0 := by
        dsimp [μ]; split_ifs
        · exact him0
        · rw [Complex.inv_im, Complex.conj_im, Complex.normSq_conj, neg_neg]
          have hns : Complex.normSq μ₀ ≠ 0 := fun h ↦
            him0 (by simp [Complex.normSq_eq_zero.mp h])
          exact div_ne_zero him0 hns
      let r := ‖μ‖
      let θ := Complex.arg μ
      have hμ_eq : μ = (r : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
        have h := Complex.norm_mul_exp_arg_mul_I μ
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
        exact h.symm.trans (by ring)
      have hsin_neg : Real.sin (-θ) ≠ 0 := by
        rw [Real.sin_neg, neg_ne_zero]
        intro hs; apply hμ_im
        have := congrArg Complex.im hμ_eq
        simp only [hs, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero] at this
        exact this
      have hμ_inv_eq :
          μ⁻¹ = ((r⁻¹ : ℝ) : ℂ) * ((Real.cos (-θ) : ℂ) + Complex.I * (Real.sin (-θ) : ℂ)) := by
        rw [Complex.ofReal_inv]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hμ_eq, ← Complex.ofReal_inv]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, one_mul, neg_zero, sub_zero, add_zero, zero_add,
            Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add, Complex.one_re]
          calc r * Real.cos θ * (r⁻¹ * Real.cos θ) + r * Real.sin θ * (r⁻¹ * Real.sin θ)
              = (r * r⁻¹) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hr0.ne', Real.cos_sq_add_sin_sq, mul_one]
        · simp only [Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add,
            Real.cos_neg, Real.sin_neg, Complex.one_im]
          ring
      obtain ⟨z, hz0, hz⟩ := exists_eigenvectorℂ M hμ_mem
      obtain ⟨w₀, -, hw₀, hBw₀⟩ := exists_ker_pairing_ne_zero M hnodup hμ_mem hz0 hz
      let w : Fin m ⊕ Fin m → ℂ := ((2 : ℂ) / Bℂ w₀ z) • w₀
      have hw : M.1.map Complex.ofReal *ᵥ w = μ⁻¹ • w := by
        rw [Matrix.mulVec_smul, hw₀, smul_comm]
      have hBwz : Bℂ w z = 2 := by
        change Bℂ (((2 : ℂ) / Bℂ w₀ z) • w₀) z = 2
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hBw₀]
      let u₁ : Fin m ⊕ Fin m → ℝ := fun i ↦ (z i).re
      let u₂ : Fin m ⊕ Fin m → ℝ := fun i ↦ (z i).im
      let v₁ : Fin m ⊕ Fin m → ℝ := fun i ↦ (w i).re
      let v₂ : Fin m ⊕ Fin m → ℝ := fun i ↦ (w i).im
      let nu₂ : Fin m ⊕ Fin m → ℝ := -u₂
      let nv₂ : Fin m ⊕ Fin m → ℝ := -v₂
      have hz_eq : z = fun i ↦ (u₁ i : ℂ) + Complex.I * (u₂ i : ℂ) := by
        ext i; apply Complex.ext <;> simp [u₁, u₂]
      have hw_eq : w = fun i ↦ (v₁ i : ℂ) + Complex.I * (v₂ i : ℂ) := by
        ext i; apply Complex.ext <;> simp [v₁, v₂]
      let zConj : Fin m ⊕ Fin m → ℂ := fun i ↦ star (z i)
      let wConj : Fin m ⊕ Fin m → ℂ := fun i ↦ star (w i)
      have hzC_eq : zConj = fun i ↦ (u₁ i : ℂ) + Complex.I * (nu₂ i : ℂ) := by
        ext i; apply Complex.ext <;> simp [zConj, u₁, u₂, nu₂]
      have hwC_eq : wConj = fun i ↦ (v₁ i : ℂ) + Complex.I * (nv₂ i : ℂ) := by
        ext i; apply Complex.ext <;> simp [wConj, v₁, v₂, nv₂]
      have hzC_eig : M.1.map Complex.ofReal *ᵥ zConj = star μ • zConj := by
        ext i; simpa [zConj, Matrix.mulVec, dotProduct, Complex.star_def, map_sum, map_mul] using
          congrArg star (congrFun hz i)
      have hwC_eig : M.1.map Complex.ofReal *ᵥ wConj = star (μ⁻¹) • wConj := by
        ext i; simpa [wConj, Matrix.mulVec, dotProduct, Complex.star_def, map_sum, map_mul] using
          congrArg star (congrFun hw i)
      have hBzC : Bℂ z zConj = 0 := by
        have hinv := sympBilinℂ_mulVec M z zConj
        change Bℂ (M.1.map Complex.ofReal *ᵥ z) (M.1.map Complex.ofReal *ᵥ zConj) =
          Bℂ z zConj at hinv
        simp only [hz, hzC_eig, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
        have hne1 : μ * star μ ≠ 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            show ‖μ‖ = r from rfl]
          intro h
          have h1 := congrArg Complex.re h; rw [Complex.ofReal_re, Complex.one_re] at h1
          nlinarith [hr0, hr1]
        by_contra h0
        exact hne1 (mul_right_cancel₀ h0 (by
          calc μ * star μ * Bℂ z zConj = star μ * (μ * Bℂ z zConj) := by ring
            _ = 1 * Bℂ z zConj := by rw [hinv, one_mul]))
      have hBwC : Bℂ w wConj = 0 := by
        have hinv := sympBilinℂ_mulVec M w wConj
        change Bℂ (M.1.map Complex.ofReal *ᵥ w) (M.1.map Complex.ofReal *ᵥ wConj) =
          Bℂ w wConj at hinv
        simp only [hw, hwC_eig, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
        have hne1 : μ⁻¹ * star μ⁻¹ ≠ 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv,
            inv_pow, show ‖μ‖ = r from rfl]
          intro h
          have h1 := congrArg Complex.re h; rw [Complex.ofReal_re, Complex.one_re] at h1
          have hsq : r ^ 2 = 1 := inv_eq_one.mp h1
          nlinarith [hr0, hr1]
        by_contra h0
        exact hne1 (mul_right_cancel₀ h0 (by
          calc μ⁻¹ * star μ⁻¹ * Bℂ w wConj = star μ⁻¹ * (μ⁻¹ * Bℂ w wConj) := by ring
            _ = 1 * Bℂ w wConj := by rw [hinv, one_mul]))
      have hBwzC : Bℂ w zConj = 0 := by
        have hinv := sympBilinℂ_mulVec M w zConj
        change Bℂ (M.1.map Complex.ofReal *ᵥ w) (M.1.map Complex.ofReal *ᵥ zConj) =
          Bℂ w zConj at hinv
        simp only [hw, hzC_eig, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
        have hne1 : μ⁻¹ * star μ ≠ 1 := by
          intro h
          have hst : star μ = μ := by
            calc star μ = μ * (μ⁻¹ * star μ) := by rw [← mul_assoc, mul_inv_cancel₀ hμ_ne0, one_mul]
              _ = μ := by rw [h, mul_one]
          have him := congrArg Complex.im hst
          rw [Complex.star_def, Complex.conj_im] at him
          exact hμ_im (by linarith)
        by_contra h0
        exact hne1 (mul_right_cancel₀ h0 (by
          calc μ⁻¹ * star μ * Bℂ w zConj = star μ * (μ⁻¹ * Bℂ w zConj) := by ring
            _ = 1 * Bℂ w zConj := by rw [hinv, one_mul]))
      have hBu12 : B u₁ u₂ = 0 := by
        have h := hBzC
        change Bℂ z zConj = 0 at h
        rw [hz_eq, hzC_eq, toBilinℂ_ofReal_add_I] at h
        have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re, mul_zero, zero_add, one_mul,
          Complex.zero_im, nu₂, map_neg] at him
        change -B u₁ u₂ + B u₂ u₁ = 0 at him
        linarith [hB.neg_eq u₁ u₂]
      have hBv12 : B v₁ v₂ = 0 := by
        have h := hBwC
        change Bℂ w wConj = 0 at h
        rw [hw_eq, hwC_eq, toBilinℂ_ofReal_add_I] at h
        have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re, mul_zero, zero_add, one_mul,
          Complex.zero_im, nv₂, map_neg] at him
        change -B v₁ v₂ + B v₂ v₁ = 0 at him
        linarith [hB.neg_eq v₁ v₂]
      have hB1 : B v₁ u₁ - B v₂ u₂ = 2 ∧ B v₁ u₂ + B v₂ u₁ = 0 := by
        have h := hBwz
        change Bℂ w z = 2 at h
        rw [hw_eq, hz_eq, toBilinℂ_ofReal_add_I] at h
        exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
      have hB2 : B v₁ u₁ + B v₂ u₂ = 0 ∧ -B v₁ u₂ + B v₂ u₁ = 0 := by
        have h := hBwzC
        change Bℂ w zConj = 0 at h
        rw [hw_eq, hzC_eq, toBilinℂ_ofReal_add_I] at h
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re,
          Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im, nu₂, map_neg] at hre him
        exact ⟨by linarith, by linarith⟩
      have hBv1u1 : B v₁ u₁ = 1 := by linarith [hB1.1, hB2.1]
      have hBnv2u2 : B nv₂ u₂ = 1 := by
        dsimp [nv₂]; rw [map_neg, LinearMap.neg_apply]; linarith [hB1.1, hB2.1]
      have hBv1u2 : B v₁ u₂ = 0 := by linarith [hB1.2, hB2.2]
      have hBnv2u1 : B nv₂ u₁ = 0 := by
        dsimp [nv₂]; rw [map_neg, LinearMap.neg_apply]; linarith [hB1.2, hB2.2]
      have hTu : M.1 *ᵥ u₁ = (r * Real.cos (-θ)) • u₁ + (r * Real.sin (-θ)) • u₂ ∧
          M.1 *ᵥ u₂ = -(r * Real.sin (-θ)) • u₁ + (r * Real.cos (-θ)) • u₂ := by
        have h1 := hz
        rw [hz_eq, map_ofReal_mulVec_add_I_smul, hμ_eq] at h1
        constructor <;> ext i
        · have hre := congrArg Complex.re (congrFun h1 i)
          simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add,
            Pi.add_apply, Real.cos_neg, Real.sin_neg] at hre ⊢
          linarith
        · have him := congrArg Complex.im (congrFun h1 i)
          simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add,
            Pi.add_apply, Pi.neg_apply, neg_smul, Real.cos_neg, Real.sin_neg] at him ⊢
          linarith
      have hTv : M.1 *ᵥ v₁ = (r⁻¹ * Real.cos (-θ)) • v₁ + (r⁻¹ * Real.sin (-θ)) • nv₂ ∧
          M.1 *ᵥ nv₂ = -(r⁻¹ * Real.sin (-θ)) • v₁ + (r⁻¹ * Real.cos (-θ)) • nv₂ := by
        have h1 := hw
        rw [hw_eq, map_ofReal_mulVec_add_I_smul, hμ_inv_eq] at h1
        constructor <;> ext i
        · have hre := congrArg Complex.re (congrFun h1 i)
          simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add,
            Pi.add_apply, Pi.neg_apply, nv₂] at hre ⊢
          linarith
        · have him := congrArg Complex.im (congrFun h1 i)
          simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero, zero_add,
            Pi.add_apply, Pi.neg_apply, Matrix.mulVec_neg, nv₂] at him ⊢
          linarith
      let d : Fin 2 ⊕ Fin 2 → (Fin m ⊕ Fin m → ℝ) := Sum.elim ![u₁, u₂] ![v₁, nv₂]
      have hd : ∀ x y, B (d x) (d y) = Matrix.J (Fin 2) ℝ x y := by
        rintro (x | x) (y | y) <;> fin_cases x <;> fin_cases y
        · exact hB.self_eq_zero _
        · simpa [d, Matrix.J] using hBu12
        · rw [← hB.neg_eq]; simp [d, Matrix.J, hBu12]
        · exact hB.self_eq_zero _
        · rw [← hB.neg_eq]; simp [d, Matrix.J, hBv1u1]
        · rw [← hB.neg_eq]; simp [d, Matrix.J, hBnv2u1]
        · rw [← hB.neg_eq]; simp [d, Matrix.J, hBv1u2]
        · rw [← hB.neg_eq]; simp [d, Matrix.J, hBnv2u2]
        · simpa [d, Matrix.J] using hBv1u1
        · simpa [d, Matrix.J] using hBv1u2
        · simpa [d, Matrix.J] using hBnv2u1
        · simpa [d, Matrix.J] using hBnv2u2
        · exact hB.self_eq_zero _
        · simp [d, nv₂, Matrix.J, hBv12]
        · rw [← hB.neg_eq]; simp [d, nv₂, Matrix.J, hBv12]
        · exact hB.self_eq_zero _
      have hTd : ∀ j, M.1 *ᵥ d j = ∑ i, (czLoxodromicBlock r (-θ) hr0.ne').1 i j • d i := by
        rintro (j | j) <;> fin_cases j
        · simpa [d, coe_czLoxodromicBlock, rotMat2_def, Fintype.sum_sum_type, Fin.sum_univ_two,
            add_smul, mul_smul] using hTu.1
        · simpa [d, coe_czLoxodromicBlock, rotMat2_def, Fintype.sum_sum_type, Fin.sum_univ_two,
            add_smul, mul_smul] using hTu.2
        · simpa [d, coe_czLoxodromicBlock, rotMat2_def, Fintype.sum_sum_type, Fin.sum_univ_two,
            add_smul, mul_smul] using hTv.1
        · simpa [d, coe_czLoxodromicBlock, rotMat2_def, Fintype.sum_sum_type, Fin.sum_univ_two,
            add_smul, mul_smul] using hTv.2
      obtain ⟨hm, X, M', hconj, hdvd⟩ :=
        symplectic_split_subspace hm0 M d hd (czLoxodromicBlock r (-θ) hr0.ne') hTd
      exact ⟨r, -θ, hr0, hr1, hsin_neg, hm, X, M', hconj, nodup_roots_of_dvd hcp_ne0 hdvd hnodup⟩

/-- **Conley–Zehnder distinct-eigenvalue normal form**: every symplectic matrix
`M ∈ Sp(2m, ℝ)` with distinct complex eigenvalues is symplectically conjugate to a
block-diagonal sum of the three standard Conley–Zehnder blocks (`IsCZStandardBlockSum`). -/
theorem exists_symplectic_conj_isCZStandardBlockSum : ∀ {m : ℕ}
    (M : Matrix.symplecticGroup (Fin m) ℝ),
    (M.1.map Complex.ofReal).charpoly.roots.Nodup →
    ∃ X : Matrix.symplecticGroup (Fin m) ℝ, IsCZStandardBlockSum (X * M * X⁻¹)
  | m, M, hnodup => by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨1, .zero _⟩
    · rcases symplectic_split_step hm0 M hnodup with
        ⟨β, hβ, habs, hm, X₁, M', hconj, hnodup'⟩ |
        ⟨α, hsin, hm, X₁, M', hconj, hnodup'⟩ |
        ⟨r, θ, hr0, hr1, hsin, hm, X₁, M', hconj, hnodup'⟩
      · have : m - 1 < m := by omega
        obtain ⟨X', hX'⟩ := exists_symplectic_conj_isCZStandardBlockSum M' hnodup'
        let Xb := symplecticReindex (finCongr hm) (symplecticBlockSum 1 X')
        refine ⟨Xb * X₁, ?_⟩
        rw [show (Xb * X₁) * M * (Xb * X₁)⁻¹ = Xb * (X₁ * M * X₁⁻¹) * Xb⁻¹ by group, hconj,
          show Xb * symplecticReindex (finCongr hm)
                (symplecticBlockSum (czHyperbolicBlock β hβ) M') * Xb⁻¹ =
              symplecticReindex (finCongr hm)
                (symplecticBlockSum (czHyperbolicBlock β hβ) (X' * M' * X'⁻¹)) by
            dsimp [Xb]; rw [← symplecticReindex_inv, ← symplecticReindex_mul,
              ← symplecticReindex_mul, ← symplecticBlockSum_inv, ← symplecticBlockSum_mul,
              ← symplecticBlockSum_mul]; simp [mul_assoc]]
        exact .reindex_finCongr hm (.hyperbolic β hβ habs hX')
      · have : m - 1 < m := by omega
        obtain ⟨X', hX'⟩ := exists_symplectic_conj_isCZStandardBlockSum M' hnodup'
        let Xb := symplecticReindex (finCongr hm) (symplecticBlockSum 1 X')
        refine ⟨Xb * X₁, ?_⟩
        rw [show (Xb * X₁) * M * (Xb * X₁)⁻¹ = Xb * (X₁ * M * X₁⁻¹) * Xb⁻¹ by group, hconj,
          show Xb * symplecticReindex (finCongr hm) (symplecticBlockSum (czEllipticBlock α) M') *
            Xb⁻¹ = symplecticReindex (finCongr hm)
              (symplecticBlockSum (czEllipticBlock α) (X' * M' * X'⁻¹)) by
            dsimp [Xb]; rw [← symplecticReindex_inv, ← symplecticReindex_mul,
              ← symplecticReindex_mul, ← symplecticBlockSum_inv, ← symplecticBlockSum_mul,
              ← symplecticBlockSum_mul]; simp [mul_assoc]]
        exact .reindex_finCongr hm (.elliptic α hsin hX')
      · have : m - 2 < m := by omega
        obtain ⟨X', hX'⟩ := exists_symplectic_conj_isCZStandardBlockSum M' hnodup'
        let Xb := symplecticReindex (finCongr hm) (symplecticBlockSum 1 X')
        refine ⟨Xb * X₁, ?_⟩
        rw [show (Xb * X₁) * M * (Xb * X₁)⁻¹ = Xb * (X₁ * M * X₁⁻¹) * Xb⁻¹ by group, hconj,
          show Xb * symplecticReindex (finCongr hm)
              (symplecticBlockSum (czLoxodromicBlock r θ hr0.ne') M') * Xb⁻¹ =
            symplecticReindex (finCongr hm)
              (symplecticBlockSum (czLoxodromicBlock r θ hr0.ne') (X' * M' * X'⁻¹)) by
            dsimp [Xb]; rw [← symplecticReindex_inv, ← symplecticReindex_mul,
              ← symplecticReindex_mul, ← symplecticBlockSum_inv, ← symplecticBlockSum_mul,
              ← symplecticBlockSum_mul]; simp [mul_assoc]]
        exact .reindex_finCongr hm (.loxodromic r θ hr0 hr1 hsin hX')
termination_by m => m

/-! ### 2. Smooth Path Connection in `Sp(2n, ℝ)` -/

/-- Explicit $C^\infty$ path in `Sp(2n, ℝ)` from `1` to any `X ∈ Sp(2n, ℝ)`, combining torus
conjugation in `U(n)` with Iwasawa exponential and shear paths. -/
theorem exists_smooth_path_symplecticGroup {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix.symplecticGroup n ℝ) :
    ∃ P : ℝ → Matrix.symplecticGroup n ℝ,
      ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (n ⊕ n) (n ⊕ n) ℝ)) ∧ P 0 = 1 ∧ P 1 = X := by
  let U := unitaryRetract X
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  obtain ⟨V, hV⟩ := isConj_iff.mp hz
  have hU_eq : U = V⁻¹ * unitaryTorusHom n z * V := by
    calc U = V⁻¹ * (V * U * V⁻¹) * V := by group
      _ = V⁻¹ * unitaryTorusHom n z * V := by rw [hV]
  let θ : n → ℝ := fun j ↦ Complex.arg (z j : ℂ)
  let A : ℝ → Matrix.unitaryGroup n ℂ :=
    fun t ↦ V⁻¹ * unitaryTorusHom n (fun j ↦ Circle.exp (t * θ j)) * V
  let G := gramBlock X.1
  let L : Matrix n n ℝ := cfc Real.log G
  have hG_pos : G.PosDef := posDef_gramBlock X.2
  have hL_herm : L.IsHermitian := cfc_predicate Real.log G
  have hL_symm : Lᵀ = L := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hL_herm.eq
  let Dmat : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fun t ↦ Matrix.fromBlocks (NormedSpace.exp ((t / 2) • L)) 0 0 (NormedSpace.exp ((-(t / 2)) • L))
  have hD_sp (t : ℝ) : Dmat t ∈ Matrix.symplecticGroup n ℝ := by
    refine SymplecticGroup.fromBlocks_diagonal_mem ?_
    have hT : (NormedSpace.exp ((t / 2) • L))ᵀ = NormedSpace.exp ((t / 2) • L) := by
      rw [← Matrix.exp_transpose, transpose_smul, hL_symm]
    have hcomm : Commute ((t / 2) • L) ((-(t / 2)) • L) :=
      (Commute.refl L).smul_left _ |>.smul_right _
    rw [hT, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  let D : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦ ⟨Dmat t, hD_sp t⟩
  let α := symmShearBlock X.1
  have hα_symm : αᵀ = α := (isSymm_symmShearBlock X.2).eq
  let Smat : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ Matrix.fromBlocks 1 (t • α) 0 1
  have hS_sp (t : ℝ) : Smat t ∈ Matrix.symplecticGroup n ℝ := by
    rw [SymplecticGroup.mem_iff']
    simp only [Smat, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_smul, hα_symm, Matrix.J, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_neg,
      add_neg_cancel]
  let S : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦ ⟨Smat t, hS_sp t⟩
  let P : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦ unitaryInclusion (A t) * D t * S t
  have hA_cd : ContDiff ℝ ⊤ (fun t ↦ (unitaryInclusion (A t) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
    let conjAndRealifyL : (n → ℂ) →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ :=
      { toLinearMap :=
          { toFun := fun v ↦
              (((V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * Matrix.diagonal v *
                (V : Matrix n n ℂ)).realify
            map_add' := fun u v ↦ by
              rw [show u + v = fun i ↦ u i + v i from rfl, ← Matrix.diagonal_add,
                Matrix.mul_add, Matrix.add_mul]
              ext (i | i) (j | j) <;>
                simp only [realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl,
                  realify_apply_inr_inr, RCLike.re_to_complex, RCLike.im_to_complex,
                  Matrix.add_apply, Complex.add_re, Complex.add_im, neg_add]
            map_smul' := fun c v ↦ by
              have hsm : ((V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
                    Matrix.diagonal (c • v) * (V : Matrix n n ℂ) =
                  (c : ℂ) • (((V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
                    Matrix.diagonal v * (V : Matrix n n ℂ)) := by
                ext i j
                simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum,
                  Algebra.smul_def, mul_assoc, mul_left_comm]
              change (((V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
                Matrix.diagonal (c • v) * (V : Matrix n n ℂ)).realify = c • _
              rw [hsm]
              ext (i | i) (j | j) <;>
                simp only [realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl,
                  realify_apply_inr_inr, RCLike.re_to_complex, RCLike.im_to_complex,
                  Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
                  Complex.im_ofReal_mul, mul_neg] }
        cont := by
          refine continuous_matrix fun i j ↦ ?_
          have hlin (k l : n) : Continuous fun v : n → ℂ ↦
              (((V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * Matrix.diagonal v *
                (V : Matrix n n ℂ)) k l := by
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            fun_prop
          rcases i with i | i <;> rcases j with j | j <;>
            simp only [realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl,
              realify_apply_inr_inr, RCLike.re_to_complex, RCLike.im_to_complex]
          all_goals have hcont := hlin i j
          all_goals fun_prop }
    have hdiag_cd : ContDiff ℝ ⊤ (fun t ↦ fun j : n ↦ (Circle.exp (t * θ j) : ℂ)) := by
      refine contDiff_pi.mpr fun j ↦ ?_
      have hex : (fun t : ℝ ↦ (Circle.exp (t * θ j) : ℂ)) = fun t : ℝ ↦
          Complex.ofRealCLM (Real.cos (t * θ j)) +
            Complex.ofRealCLM (Real.sin (t * θ j)) * Complex.I := by
        ext t; simp [Circle.coe_exp, Complex.exp_mul_I]
      rw [hex]
      exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.mul
        contDiff_const))).add ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
        (contDiff_id.mul contDiff_const))).mul contDiff_const)
    have heq : (fun t ↦ (unitaryInclusion (A t) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) =
        fun t ↦ conjAndRealifyL (fun j ↦ (Circle.exp (t * θ j) : ℂ)) := funext fun t ↦ by
      rw [coe_unitaryInclusion]
      dsimp [A, conjAndRealifyL]
      rw [coe_unitaryTorusHom]
      simp only [Circle.coe_exp, Matrix.mul_assoc]
    rw [heq]
    exact conjAndRealifyL.contDiff.comp hdiag_cd
  have hD_cd : ContDiff ℝ ⊤ Dmat := by
    let fbL : (Matrix n n ℝ × Matrix n n ℝ) →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ :=
      { toLinearMap :=
          { toFun := fun p ↦ Matrix.fromBlocks p.1 0 0 p.2
            map_add' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp
            map_smul' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp }
        cont := continuous_matrix fun i j ↦ by
          rcases i with i | i <;> rcases j with j | j <;>
            simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
              fromBlocks_apply₂₂, Matrix.zero_apply] <;> fun_prop }
    have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp ((t / 2) • L)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp ((contDiff_id.div_const 2).smul contDiff_const)
    have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp ((-(t / 2)) • L)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp ((contDiff_id.div_const 2).neg.smul contDiff_const)
    exact fbL.contDiff.comp (h1.prodMk h2)
  have hS_cd : ContDiff ℝ ⊤ Smat := by
    let fbS : Matrix n n ℝ →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ :=
      { toLinearMap :=
          { toFun := fun B ↦ Matrix.fromBlocks 0 B 0 0
            map_add' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp
            map_smul' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp }
        cont := continuous_matrix fun i j ↦ by
          rcases i with i | i <;> rcases j with j | j <;>
            simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
              fromBlocks_apply₂₂, Matrix.zero_apply] <;> fun_prop }
    have hS_eq : Smat = fun t : ℝ ↦ (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + fbS (t • α) :=
        funext fun t ↦ by
      ext (i | i) (j | j) <;> simp [Smat, fbS, Matrix.one_apply]
    rw [hS_eq]
    exact contDiff_const.add (fbS.contDiff.comp (contDiff_id.smul contDiff_const))
  refine ⟨P, (hA_cd.mul hD_cd).mul hS_cd, ?_, ?_⟩
  · apply Subtype.ext
    have hA0 : A 0 = 1 := by
      dsimp [A]
      rw [show (fun j : n ↦ Circle.exp ((0 : ℝ) * θ j)) = 1 from funext fun _ ↦ by simp,
        map_one, mul_one, inv_mul_cancel]
    have hD0 : D 0 = 1 := Subtype.ext (by simp [D, Dmat, Matrix.fromBlocks_one])
    have hS0 : S 0 = 1 := Subtype.ext (by simp [S, Smat, Matrix.fromBlocks_one])
    simp [P, hA0, hD0, hS0]
  · have hA1 : A 1 = U := by
      rw [hU_eq]; dsimp [A]; congr 2; ext j; simp [θ, Circle.exp_arg]
    have hD1 : D 1 = iwasawaDiag X := Subtype.ext <| by
      rw [coe_iwasawaDiag]
      change Dmat 1 = _
      simp only [Dmat, L, ← hG_pos.rpow_eq_exp_smul_cfc_log]
      rfl
    have hS1 : S 1 = iwasawaUnipotent X := Subtype.ext <| by
      rw [coe_iwasawaUnipotent]; simp [S, Smat, α]
    rw [show P 1 = unitaryInclusion (A 1) * D 1 * S 1 from rfl, hA1, hD1, hS1]
    exact (iwasawa_decomposition X).symm

/-- **Conley–Zehnder smooth path to standard block form**: every `M ∈ Sp(2m, ℝ)` with distinct
eigenvalues can be conjugated along a $C^\infty$ path `P : [0, 1] → Sp(2m, ℝ)` with `P(0) = 1`
into `IsCZStandardBlockSum (P(1) * M * P(1)⁻¹)`. -/
theorem exists_smooth_path_conj_isCZStandardBlockSum {m : ℕ}
    (M : Matrix.symplecticGroup (Fin m) ℝ)
    (hnodup : (M.1.map Complex.ofReal).charpoly.roots.Nodup) :
    ∃ P : ℝ → Matrix.symplecticGroup (Fin m) ℝ,
      ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
      P 0 = 1 ∧
      IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹) := by
  obtain ⟨X, hX⟩ := exists_symplectic_conj_isCZStandardBlockSum M hnodup
  obtain ⟨P, hPcd, hP0, hP1⟩ := exists_smooth_path_symplecticGroup X
  exact ⟨P, hPcd, hP0, hP1.symm ▸ hX⟩

end Papers.arxiv_2609_03061
