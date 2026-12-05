module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Functional Phase Retrieval and Power-Conjugate Directional Derivative

This module formalizes Lemma 2.9 (`lem:functional-phase-retrieval`), the power-conjugate map
$J_p$, the directional derivative of $\|A + tE\|_p^p$ at an invertible matrix
(`eq:directional-derivative`), and sign-uniqueness of $J_p$ (`eq:max-expansion`) of Zhang and Liu
in Lean with standard Lean axioms.

## Main declarations

* `eq_or_eq_neg_of_abs_re_trace_conjTranspose_mul_rankOne_eq` and
  `eq_or_eq_neg_of_abs_re_trace_adjoint_comp_eq`: functional phase retrieval on rank-one
  operators between equal-dimension finite-dimensional Hilbert spaces (Lemma 2.9).
* `matrixJp`, `matrixJp_def`, `hasDerivAt_schattenNorm_rpow_add_smul`, and
  `eq_or_eq_neg_of_abs_re_trace_matrixJp_eq`: the power-conjugate map
  $J_p(A) = A(A^*A)^{(p-2)/2}$, the directional derivative
  $\left.\frac{d}{dt}\right|_{t=0}\|A + tE\|_p^p = p\,\Re\mathrm{Tr}(J_p(A)^* E)$
  at an invertible matrix, and sign-uniqueness of $J_p$ for $p > 0$, $p \ne 1$.

## Source correspondence

* Lemma 2.9 (`lem:functional-phase-retrieval`):
  `eq_or_eq_neg_of_abs_re_trace_conjTranspose_mul_rankOne_eq`,
  `eq_or_eq_neg_of_abs_re_trace_adjoint_comp_eq`.
* Equations (`eq:directional-derivative`) and (`eq:max-expansion`):
  `matrixJp`, `matrixJp_def`, `hasDerivAt_schattenNorm_rpow_add_smul`,
  `eq_or_eq_neg_of_abs_re_trace_matrixJp_eq`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder Matrix MatrixOrder InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### 1. Functional Phase Retrieval on Rank-One Operators (Lemma 2.9) -/

section FunctionalPhaseRetrieval

private lemma eq_or_eq_neg_of_forall_abs_linearMap_real
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f g : V →ₗ[ℝ] ℝ)
    (h : ∀ x : V, |f x| = |g x|) : g = f ∨ g = -f := by
  by_cases hgf : g = f
  · exact Or.inl hgf
  by_cases hgnf : g = -f
  · exact Or.inr hgnf
  exfalso
  obtain ⟨x, hx⟩ : ∃ x : V, g x ≠ f x := by
    by_contra! hall; exact hgf (LinearMap.ext hall)
  obtain ⟨y, hy⟩ : ∃ y : V, g y ≠ -f y := by
    by_contra! hall; exact hgnf (LinearMap.ext hall)
  have hgx : g x = -f x :=
    (abs_eq_abs.mp (h x).symm).resolve_left hx
  have hgy : g y = f y :=
    (abs_eq_abs.mp (h y).symm).resolve_right hy
  have hfx0 : f x ≠ 0 := fun h0 ↦ hx (by rw [hgx, h0, neg_zero])
  have hfy0 : f y ≠ 0 := fun h0 ↦ hy (by rw [hgy, h0, neg_zero])
  have hxy := h (x + y)
  rw [map_add, map_add, hgx, hgy] at hxy
  have hsq : (f x + f y) ^ 2 = (-f x + f y) ^ 2 := by
    calc (f x + f y) ^ 2 = |f x + f y| ^ 2 := (sq_abs _).symm
      _ = |-f x + f y| ^ 2 := by rw [hxy]
      _ = (-f x + f y) ^ 2 := sq_abs _
  have hprod : f x * f y = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | h0
  · exact hfx0 h0
  · exact hfy0 h0

private lemma trace_conjTranspose_mul_vecMulVec {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) (ξ η : Fin r → ℂ) :
    (Mᴴ * Matrix.vecMulVec ξ (star η)).trace =
      ∑ j : Fin r, ξ j * star ((M *ᵥ η) j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_sum, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private def rankOneTraceRealFunctional {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) (η : Fin r → ℂ) : (Fin r → ℂ) →ₗ[ℝ] ℝ where
  toFun ξ := (Mᴴ * Matrix.vecMulVec ξ (star η)).trace.re
  map_add' ξ₁ ξ₂ := by
    have hadd : Matrix.vecMulVec (ξ₁ + ξ₂) (star η) =
        Matrix.vecMulVec ξ₁ (star η) + Matrix.vecMulVec ξ₂ (star η) := by
      ext i j
      simp [Matrix.vecMulVec_apply, add_mul]
    rw [hadd, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' a ξ := by
    have hsmul : Matrix.vecMulVec (a • ξ) (star η) =
        (a : ℂ) • Matrix.vecMulVec ξ (star η) := by
      ext i j; simp [Matrix.vecMulVec_apply, Complex.real_smul, mul_assoc]
    rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]

/-- **Lemma 2.9** (matrix form): if $C, D \in M_r(\mathbb{C})$ are invertible and
$|\Re\mathrm{Tr}(C^* e)| = |\Re\mathrm{Tr}(D^* e)|$ for every rank-one matrix $e$, then
$D = C$ or $D = -C$. -/
theorem eq_or_eq_neg_of_abs_re_trace_conjTranspose_mul_rankOne_eq {r : ℕ}
    {C D : Matrix (Fin r) (Fin r) ℂ} (_hC : IsUnit C) (_hD : IsUnit D)
    (h : ∀ ξ η : Fin r → ℂ,
      |(Cᴴ * Matrix.vecMulVec ξ (star η)).trace.re| =
        |(Dᴴ * Matrix.vecMulVec ξ (star η)).trace.re|) :
    D = C ∨ D = -C := by
  have hvec (η : Fin r → ℂ) : D *ᵥ η = C *ᵥ η ∨ D *ᵥ η = -(C *ᵥ η) := by
    have hlin := eq_or_eq_neg_of_forall_abs_linearMap_real
      (rankOneTraceRealFunctional C η) (rankOneTraceRealFunctional D η)
      (fun ξ ↦ h ξ η)
    have hkill (M : Matrix (Fin r) (Fin r) ℂ)
        (hM : ∀ ξ : Fin r → ℂ, (Mᴴ * Matrix.vecMulVec ξ (star η)).trace.re = 0) :
        M *ᵥ η = 0 := by
      ext k
      have h1 := hM (Pi.single k 1)
      have hI := hM (Pi.single k Complex.I)
      rw [trace_conjTranspose_mul_vecMulVec, Finset.sum_eq_single k] at h1 hI
      · simp only [Pi.single_eq_same, one_mul, Complex.star_def, Complex.conj_re] at h1
        simp only [Pi.single_eq_same, Complex.star_def, Complex.I_mul,
          Complex.conj_im, neg_neg] at hI
        exact Complex.ext h1 hI
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rcases hlin with hpos | hneg
    · left
      rw [← sub_eq_zero, ← Matrix.sub_mulVec]
      refine hkill (D - C) fun ξ ↦ ?_
      have hξ := LinearMap.congr_fun hpos ξ
      simp only [rankOneTraceRealFunctional, LinearMap.coe_mk, AddHom.coe_mk] at hξ
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
        sub_eq_zero]
      exact hξ
    · right
      rw [← sub_eq_zero, sub_neg_eq_add, ← Matrix.add_mulVec]
      refine hkill (D + C) fun ξ ↦ ?_
      have hξ := LinearMap.congr_fun hneg ξ
      simp only [rankOneTraceRealFunctional, LinearMap.neg_apply, LinearMap.coe_mk,
        AddHom.coe_mk] at hξ
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      linarith
  by_cases hDC : D = C
  · exact Or.inl hDC
  by_cases hDnC : D = -C
  · exact Or.inr hDnC
  exfalso
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : Fin r → ℂ, D *ᵥ η₁ ≠ C *ᵥ η₁ := by
    by_contra! hall
    exact hDC (Matrix.ext fun i j ↦ by
      simpa [Matrix.mulVec_single] using congr_fun (hall (Pi.single j 1)) i)
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : Fin r → ℂ, D *ᵥ η₂ ≠ -(C *ᵥ η₂) := by
    by_contra! hall
    exact hDnC (Matrix.ext fun i j ↦ by
      simpa [Matrix.mulVec_single] using congr_fun (hall (Pi.single j 1)) i)
  have h1 : D *ᵥ η₁ = -(C *ᵥ η₁) := (hvec η₁).resolve_left hη₁
  have h2 : D *ᵥ η₂ = C *ᵥ η₂ := (hvec η₂).resolve_right hη₂
  have hC1 : C *ᵥ η₁ ≠ 0 := fun h0 ↦ hη₁ (by rw [h1, h0, neg_zero])
  have hC2 : C *ᵥ η₂ ≠ 0 := fun h0 ↦ hη₂ (by rw [h2, h0, neg_zero])
  rcases hvec (η₁ + η₂) with hplus | hminus
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2] at hplus
    apply hC1
    ext i
    have hi := congr_fun hplus i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linear_combination -hi / 2
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2] at hminus
    apply hC2
    ext i
    have hi := congr_fun hminus i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi / 2

private def rankOneInnerRealFunctional
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (M : E →L[ℂ] F) (η : E) : F →ₗ[ℝ] ℝ where
  toFun ξ := (⟪M η, ξ⟫_ℂ).re
  map_add' ξ₁ ξ₂ := by rw [inner_add_right, Complex.add_re]
  map_smul' a ξ := by
    rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, RingHom.id_apply,
      smul_eq_mul]

/-- **Lemma 2.9** (Hilbert-space operator form): if $E, F$ are finite-dimensional complex
Hilbert spaces of the same dimension and $C, D : E \to F$ are bijective bounded linear maps with
$|\Re\mathrm{Tr}(C^* e)| = |\Re\mathrm{Tr}(D^* e)|$ for every rank-one operator $e : E \to F$,
then $D = C$ or $D = -C$. -/
theorem eq_or_eq_neg_of_abs_re_trace_adjoint_comp_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (_hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    {C D : E →L[ℂ] F} (_hC : Function.Bijective C) (_hD : Function.Bijective D)
    (h : ∀ (ξ : F) (η : E),
      |(LinearMap.trace ℂ E ((C† ∘L rankOne ℂ ξ η : E →L[ℂ] E) : E →ₗ[ℂ] E)).re| =
        |(LinearMap.trace ℂ E ((D† ∘L rankOne ℂ ξ η : E →L[ℂ] E) : E →ₗ[ℂ] E)).re|) :
    D = C ∨ D = -C := by
  have htr (M : E →L[ℂ] F) (ξ : F) (η : E) :
      LinearMap.trace ℂ E ((M† ∘L rankOne ℂ ξ η : E →L[ℂ] E) : E →ₗ[ℂ] E) = ⟪M η, ξ⟫_ℂ := by
    have hcomp :
        ((M† ∘L rankOne ℂ ξ η : E →L[ℂ] E) : E →ₗ[ℂ] E) =
          ((1 : E →L[ℂ] E) : E →ₗ[ℂ] E) * (rankOne ℂ ((M†) ξ) η : E →ₗ[ℂ] E) := by
      ext x
      simp [rankOne_apply]
    rw [hcomp, InnerProductSpace.trace_mul_rankOne, one_apply_eq_self,
      ContinuousLinearMap.adjoint_inner_right]
  have hvec (η : E) : D η = C η ∨ D η = -(C η) := by
    have hlin := eq_or_eq_neg_of_forall_abs_linearMap_real
      (rankOneInnerRealFunctional C η) (rankOneInnerRealFunctional D η) fun ξ ↦ by
        have hξ := h ξ η
        rw [htr C ξ η, htr D ξ η] at hξ
        exact hξ
    rcases hlin with hpos | hneg
    · left
      apply ext_inner_right ℂ fun ξ ↦ ?_
      have hre : (⟪D η, ξ⟫_ℂ).re = (⟪C η, ξ⟫_ℂ).re := LinearMap.congr_fun hpos ξ
      have him : (⟪D η, ((Complex.I : ℂ) • ξ)⟫_ℂ).re = (⟪C η, ((Complex.I : ℂ) • ξ)⟫_ℂ).re :=
        LinearMap.congr_fun hpos ((Complex.I : ℂ) • ξ)
      rw [inner_smul_right, inner_smul_right, Complex.I_mul, Complex.I_mul] at him
      exact Complex.ext hre (by linarith)
    · right
      apply ext_inner_right ℂ fun ξ ↦ ?_
      have hre : (⟪D η, ξ⟫_ℂ).re = -(⟪C η, ξ⟫_ℂ).re := LinearMap.congr_fun hneg ξ
      have him : (⟪D η, ((Complex.I : ℂ) • ξ)⟫_ℂ).re = -(⟪C η, ((Complex.I : ℂ) • ξ)⟫_ℂ).re :=
        LinearMap.congr_fun hneg ((Complex.I : ℂ) • ξ)
      rw [inner_smul_right, inner_smul_right, Complex.I_mul, Complex.I_mul] at him
      rw [inner_neg_left]
      exact Complex.ext hre (by rw [Complex.neg_im]; dsimp at him; linarith)
  by_cases hDC : D = C
  · exact Or.inl hDC
  by_cases hDnC : D = -C
  · exact Or.inr hDnC
  exfalso
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : E, D η₁ ≠ C η₁ := by
    by_contra! hall; exact hDC (ContinuousLinearMap.ext hall)
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : E, D η₂ ≠ -(C η₂) := by
    by_contra! hall
    exact hDnC (ContinuousLinearMap.ext fun η ↦ by rw [neg_apply]; exact hall η)
  have h1 : D η₁ = -(C η₁) := (hvec η₁).resolve_left hη₁
  have h2 : D η₂ = C η₂ := (hvec η₂).resolve_right hη₂
  have hC1 : C η₁ ≠ 0 := fun h0 ↦ hη₁ (by rw [h1, h0, neg_zero])
  have hC2 : C η₂ ≠ 0 := fun h0 ↦ hη₂ (by rw [h2, h0, neg_zero])
  rcases hvec (η₁ + η₂) with hplus | hminus
  · rw [map_add, map_add, h1, h2] at hplus
    apply hC1
    have hsub := congrArg (fun z ↦ z - C η₂) hplus
    have h_l : -(C η₁) + C η₂ - C η₂ = -(C η₁) := by abel
    have h_r : C η₁ + C η₂ - C η₂ = C η₁ := by abel
    rw [h_l, h_r] at hsub
    have hadd : (2 : ℂ) • C η₁ = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsub.symm
    exact (smul_eq_zero.mp hadd).resolve_left (by norm_num)
  · rw [map_add, map_add, h1, h2] at hminus
    apply hC2
    have hsub := congrArg (fun z ↦ z + C η₁) hminus
    have h_l : -(C η₁) + C η₂ + C η₁ = C η₂ := by abel
    have h_r : -(C η₁ + C η₂) + C η₁ = -(C η₂) := by abel
    rw [h_l, h_r] at hsub
    have hadd : (2 : ℂ) • C η₂ = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsub
    exact (smul_eq_zero.mp hadd).resolve_left (by norm_num)

end FunctionalPhaseRetrieval

/-! ### 2. The Power-Conjugate Map $J_p$ and Directional Derivative -/

section MatrixJpAndDerivative

/-- The power-conjugate duality map $J_p(A) = A(A^*A)^{(p-2)/2}$ on square complex matrices,
agreeing with $u_A |A|^{p-1}$ on invertible matrices where $A = u_A |A|$ is the polar
decomposition. -/
def matrixJp {r : ℕ} (p : ℝ) (A : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  A * (Aᴴ * A) ^ ((p - 2) / 2)

/-- Definitional expansion of `matrixJp`. -/
theorem matrixJp_def {r : ℕ} (p : ℝ) (A : Matrix (Fin r) (Fin r) ℂ) :
    matrixJp p A = A * (Aᴴ * A) ^ ((p - 2) / 2) := by
  rfl

private lemma isStrictlyPositive_conjTranspose_mul_self {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℂ} (hA : IsUnit A) :
    IsStrictlyPositive (Aᴴ * A) :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨A, hA, rfl⟩

private lemma posSemidef_conjTranspose_mul_self {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) : (Aᴴ * A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self A

private lemma isHermitian_rpow_of_posSemidef {r : ℕ}
    {H : Matrix (Fin r) (Fin r) ℂ} (_hH : H.PosSemidef) (s : ℝ) :
    (H ^ s).IsHermitian :=
  (Matrix.posSemidef_rpow H s).isHermitian

private lemma cfc_one_eq_one {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian) :
    cfc (fun _ : ℝ ↦ (1 : ℝ)) H = 1 :=
  cfc_const_one ℝ H hH.isSelfAdjoint

private lemma cfc_id_eq_self {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian) :
    cfc (id : ℝ → ℝ) H = H :=
  cfc_id' ℝ H

private lemma cfc_sq_eq_mul_self {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian) :
    cfc (fun x : ℝ ↦ x * x) H = H * H := by
  have hm := hH.mul_cfc id
  have hid : (fun x : ℝ ↦ x * x) = fun x : ℝ ↦ x * id x := rfl
  rw [hid, ← hm, cfc_id_eq_self hH]

private lemma conjTranspose_mul_self_rpow_mul_conjTranspose {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) (s : ℝ) :
    (Aᴴ * A) ^ s * Aᴴ = Aᴴ * (A * Aᴴ) ^ s := by
  have h1 := posSemidef_conjTranspose_mul_self A
  have h2 := posSemidef_conjTranspose_mul_self Aᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h2
  rw [CFC.rpow_eq_cfc_real h1.nonneg, CFC.rpow_eq_cfc_real h2.nonneg]
  exact h1.isHermitian.cfc_mul_eq_mul_cfc h2.isHermitian (Matrix.mul_assoc _ _ _) _

private lemma matrixJp_conjTranspose {r : ℕ} (p : ℝ) (A : Matrix (Fin r) (Fin r) ℂ) :
    matrixJp p Aᴴ = (matrixJp p A)ᴴ := by
  rw [matrixJp_def, matrixJp_def, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    (isHermitian_rpow_of_posSemidef (posSemidef_conjTranspose_mul_self A) _).eq,
    conjTranspose_mul_self_rpow_mul_conjTranspose]

private lemma isUnit_matrixJp {r : ℕ} {p : ℝ}
    {A : Matrix (Fin r) (Fin r) ℂ} (hA : IsUnit A) :
    IsUnit (matrixJp p A) := by
  rw [matrixJp_def]
  have hpos := isStrictlyPositive_conjTranspose_mul_self hA
  exact hA.mul (hpos.isUnit.cfcRpow _ hpos.nonneg)

private lemma schattenNorm_rpow_eq_re_trace_conjTranspose_mul_rpow {r : ℕ}
    {p : ℝ} (hp : 0 < p) (A : Matrix (Fin r) (Fin r) ℂ) :
    Matrix.schattenNorm p A ^ p = ((Aᴴ * A) ^ (p / 2)).trace.re := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow p A]
  have hpos : ((CFC.abs A) ^ p).PosSemidef := Matrix.posSemidef_rpow (CFC.abs A) p
  have htr_nonneg : 0 ≤ (((CFC.abs A) ^ p).trace).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpos.diag_nonneg).1
  rw [RCLike.re_to_complex, ← Real.rpow_mul htr_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  congr 2
  have habs_sq : (CFC.abs A) ^ (2 : ℝ) = Aᴴ * A := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      CFC.rpow_natCast (CFC.abs A) 2 (CFC.abs_nonneg A), sq, Matrix.abs_mul_self]
  rw [← habs_sq,
    CFC.rpow_rpow_of_exponent_nonneg (CFC.abs A) 2 (p / 2) zero_le_two (half_pos hp).le
      (CFC.abs_nonneg A),
    mul_div_cancel₀ p two_ne_zero]

private lemma scalar_rpow_taylor_bound {q c M : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ M → c ≤ y → y ≤ M →
      |x ^ q - y ^ q - q * y ^ (q - 1) * (x - y)| ≤ K * (x - y) ^ 2 := by
  have hc2 : 0 < c / 2 := half_pos hc
  let K₁ : ℝ := |q * (q - 1)| * max ((c / 2) ^ (q - 2)) (M ^ (q - 2))
  let B_val : ℝ := M ^ q + M ^ q + q * max (c ^ (q - 1)) (M ^ (q - 1)) * M
  let K₂ : ℝ := max 0 B_val * (2 / c) ^ 2
  refine ⟨max K₁ K₂, le_max_of_le_left (mul_nonneg (abs_nonneg _)
    (le_max_of_le_left (Real.rpow_nonneg hc2.le _))), fun x y hx0 hxM hyc hyM ↦ ?_⟩
  by_cases hxc2 : c / 2 ≤ x
  · have hderiv : ∀ z ∈ Set.Icc (c / 2) M,
        HasDerivWithinAt (fun t : ℝ ↦ q * t ^ (q - 1))
          (q * ((q - 1) * z ^ (q - 1 - 1))) (Set.Icc (c / 2) M) z := by
      intro z hz
      have hz0 : z ≠ 0 := (hc2.trans_le hz.1).ne'
      exact ((Real.hasDerivAt_rpow_const (x := z) (p := q - 1)
        (Or.inl hz0)).const_mul q).hasDerivWithinAt
    have hbound : ∀ z ∈ Set.Icc (c / 2) M,
        ‖q * ((q - 1) * z ^ (q - 1 - 1))‖ ≤ K₁ := by
      intro z hz
      have hz_pos : 0 < z := hc2.trans_le hz.1
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [show q - 1 - 1 = q - 2 by ring]
      rcases le_total (q - 2) 0 with hq2 | hq2
      · exact (Real.rpow_le_rpow_of_nonpos hc2 hz.1 hq2).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hz_pos.le hz.2 hq2).trans (le_max_right _ _)
    have hsub_seg : Set.uIcc y x ⊆ Set.Icc (c / 2) M :=
      Set.uIcc_subset_Icc ⟨hyc.trans' (by linarith), hyM⟩ ⟨hxc2, hxM⟩
    have hinner : ∀ z ∈ Set.uIcc y x,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ q - q * y ^ (q - 1) * t)
          (q * z ^ (q - 1) - q * y ^ (q - 1)) (Set.uIcc y x) z := by
      intro z hz
      have hz0 : z ≠ 0 := (hc2.trans_le (hsub_seg hz).1).ne'
      have h1 := Real.hasDerivAt_rpow_const (x := z) (p := q) (Or.inl hz0)
      have h2 : HasDerivAt (fun t : ℝ ↦ q * y ^ (q - 1) * t) (q * y ^ (q - 1)) z := by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul (q * y ^ (q - 1))
      exact (h1.fun_sub h2).hasDerivWithinAt (s := Set.uIcc y x)
    have hbound2 : ∀ z ∈ Set.uIcc y x,
        ‖q * z ^ (q - 1) - q * y ^ (q - 1)‖ ≤ K₁ * |x - y| := by
      intro z hz
      rw [Real.norm_eq_abs]
      have hmvt_z := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbound (convex_Icc (c / 2) M) ⟨hyc.trans' (by linarith), hyM⟩ (hsub_seg hz)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_z
      refine hmvt_z.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc2.le _))))
      rcases Set.mem_uIcc.mp hz with ⟨hyz, hzx⟩ | ⟨hxz, hzy⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hyz), abs_of_nonneg (sub_nonneg.mpr (hyz.trans hzx))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hzy), abs_of_nonpos (sub_nonpos.mpr (hxz.trans hzy))]
        linarith
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hinner hbound2 (convex_uIcc y x) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
    have hrew : (x ^ q - q * y ^ (q - 1) * x) - (y ^ q - q * y ^ (q - 1) * y) =
        x ^ q - y ^ q - q * y ^ (q - 1) * (x - y) := by ring
    rw [hrew] at hmvt2
    calc |x ^ q - y ^ q - q * y ^ (q - 1) * (x - y)|
        ≤ K₁ * |x - y| * |x - y| := hmvt2
      _ = K₁ * |x - y| ^ 2 := by ring
      _ = K₁ * (x - y) ^ 2 := by rw [sq_abs]
      _ ≤ max K₁ K₂ * (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hxc2
    have hyx : c / 2 ≤ y - x := by linarith
    have hsq : 1 ≤ (2 / c) ^ 2 * (x - y) ^ 2 := by
      have h1 : (c / 2) ^ 2 ≤ (y - x) ^ 2 := pow_le_pow_left₀ hc2.le hyx 2
      have h2 : (y - x) ^ 2 = (x - y) ^ 2 := by ring
      rw [h2] at h1
      have hcne : c ≠ 0 := hc.ne'
      calc (1 : ℝ) = (2 / c) ^ 2 * (c / 2) ^ 2 := by field_simp
        _ ≤ (2 / c) ^ 2 * (x - y) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hy_pos : 0 < y := hc.trans_le hyc
    have hxq : x ^ q ≤ M ^ q := Real.rpow_le_rpow hx0 hxM hq.le
    have hyq : y ^ q ≤ M ^ q := Real.rpow_le_rpow hy_pos.le hyM hq.le
    have hyq1 : y ^ (q - 1) ≤ max (c ^ (q - 1)) (M ^ (q - 1)) := by
      rcases le_total (q - 1) 0 with hq1 | hq1
      · exact (Real.rpow_le_rpow_of_nonpos hc hyc hq1).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hy_pos.le hyM hq1).trans (le_max_right _ _)
    have hxy_abs : |x - y| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    have hlin_abs : |q * y ^ (q - 1) * (x - y)| ≤ q * max (c ^ (q - 1)) (M ^ (q - 1)) * M := by
      rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hyq1 hq.le) hxy_abs (abs_nonneg _)
        (mul_nonneg hq.le (le_max_of_le_left (Real.rpow_nonneg hc.le _)))
    have htot : |x ^ q - y ^ q - q * y ^ (q - 1) * (x - y)| ≤ B_val := by
      calc |x ^ q - y ^ q - q * y ^ (q - 1) * (x - y)|
          ≤ |x ^ q - y ^ q| + |q * y ^ (q - 1) * (x - y)| := abs_sub _ _
        _ ≤ |x ^ q| + |y ^ q| + |q * y ^ (q - 1) * (x - y)| := by
            linarith [abs_sub (x ^ q) (y ^ q)]
        _ = x ^ q + y ^ q + |q * y ^ (q - 1) * (x - y)| := by
            rw [abs_of_nonneg (Real.rpow_nonneg hx0 _),
              abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
        _ ≤ B_val := by dsimp [B_val]; linarith
    calc |x ^ q - y ^ q - q * y ^ (q - 1) * (x - y)|
        ≤ max 0 B_val := htot.trans (le_max_right _ _)
      _ = max 0 B_val * 1 := (mul_one _).symm
      _ ≤ max 0 B_val * ((2 / c) ^ 2 * (x - y) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (le_max_left _ _)
      _ = K₂ * (x - y) ^ 2 := by dsimp [K₂]; ring
      _ ≤ max K₁ K₂ * (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Directional derivative of $\|A + tE\|_p^p$ at an invertible matrix** (equation
`eq:directional-derivative`): for $p > 0$, invertible $A \in M_r(\mathbb{C})$, and
$E \in M_r(\mathbb{C})$,
$$
  \left.\frac{d}{dt}\right|_{t=0} \|A + tE\|_p^p = p\,\Re\mathrm{Tr}(J_p(A)^* E).
$$ -/
theorem hasDerivAt_schattenNorm_rpow_add_smul {r : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin r) (Fin r) ℂ} (hA : IsUnit A) (E : Matrix (Fin r) (Fin r) ℂ) :
    HasDerivAt (fun t : ℝ ↦ Matrix.schattenNorm p (A + (t : ℂ) • E) ^ p)
      (p * (matrixJp p Aᴴ * E).trace.re) 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 (M : Matrix (Fin 0) (Fin 0) ℂ) : Matrix.schattenNorm p M = 0 := by
      rw [Matrix.schattenNorm_def]
      simp [Real.zero_rpow (inv_ne_zero hp.ne')]
    have htr0 (M : Matrix (Fin 0) (Fin 0) ℂ) : M.trace = 0 := by simp [Matrix.trace]
    simpa [h0, Real.zero_rpow hp.ne', htr0] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  let H₀ : Matrix (Fin r) (Fin r) ℂ := Aᴴ * A
  let H : ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun t ↦ (A + (t : ℂ) • E)ᴴ * (A + (t : ℂ) • E)
  let B₁ : Matrix (Fin r) (Fin r) ℂ := Aᴴ * E + Eᴴ * A
  let B₂ : Matrix (Fin r) (Fin r) ℂ := Eᴴ * E
  have hH_sub (t : ℝ) : H t - H₀ = (t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂ := by
    dsimp [H, H₀, B₁, B₂]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial t,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_add, sq]
    abel
  have hH₀_psd : H₀.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hH₀_herm : H₀.IsHermitian := hH₀_psd.isHermitian
  have hH₀_unit : IsUnit H₀ := (isStrictlyPositive_conjTranspose_mul_self hA).isUnit
  have h_eig_pos : ∀ j : Fin r, 0 < hH₀_herm.eigenvalues j := by
    intro j
    have hnonneg : 0 ≤ hH₀_herm.eigenvalues j := hH₀_psd.eigenvalues_nonneg j
    refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
    intro h0
    have heig := hH₀_herm.mulVec_eigenvectorBasis j
    rw [h0, zero_smul] at heig
    have hv0 : (hH₀_herm.eigenvectorBasis j : Fin r → ℂ) = 0 := by
      have hmul := congrArg (fun v ↦ (H₀⁻¹ : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) heig
      dsimp only at hmul
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (H₀.isUnit_iff_isUnit_det.mp hH₀_unit),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have hnorm := (hH₀_herm.eigenvectorBasis.orthonormal.1 j)
    have hzero_vec : hH₀_herm.eigenvectorBasis j = 0 := by
      ext i; exact congr_fun hv0 i
    rw [hzero_vec, norm_zero] at hnorm
    norm_num at hnorm
  have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let c : ℝ := Finset.univ.inf' huniv_ne hH₀_herm.eigenvalues
  have hc_pos : 0 < c := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ h_eig_pos j
  have hc_le : ∀ j : Fin r, c ≤ hH₀_herm.eigenvalues j :=
    fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  let M : ℝ :=
    c + Matrix.schattenNorm 2 H₀ + Matrix.schattenNorm 2 B₁ + Matrix.schattenNorm 2 B₂ + 1
  obtain ⟨K, hK0, hK⟩ := scalar_rpow_taylor_bound (half_pos hp) hc_pos
  have h_lin_id :
      (p / 2) * (H₀ ^ (p / 2 - 1) * B₁).trace.re = p * (matrixJp p Aᴴ * E).trace.re := by
    have hB1_mul : H₀ ^ (p / 2 - 1) * B₁ =
        H₀ ^ (p / 2 - 1) * Aᴴ * E + H₀ ^ (p / 2 - 1) * Eᴴ * A := by
      dsimp [B₁]
      rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    have htr_symm : (H₀ ^ (p / 2 - 1) * Eᴴ * A).trace.re =
        (H₀ ^ (p / 2 - 1) * Aᴴ * E).trace.re := by
      have hherm_pow : (H₀ ^ (p / 2 - 1)).IsHermitian :=
        isHermitian_rpow_of_posSemidef hH₀_psd _
      have hconj : (H₀ ^ (p / 2 - 1) * Eᴴ * A)ᴴ = Aᴴ * E * H₀ ^ (p / 2 - 1) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hherm_pow.eq, Matrix.mul_assoc]
      calc (H₀ ^ (p / 2 - 1) * Eᴴ * A).trace.re
          = (star (H₀ ^ (p / 2 - 1) * Eᴴ * A).trace).re := (Complex.conj_re _).symm
        _ = ((H₀ ^ (p / 2 - 1) * Eᴴ * A)ᴴ).trace.re := by rw [Matrix.trace_conjTranspose]
        _ = (Aᴴ * E * H₀ ^ (p / 2 - 1)).trace.re := by rw [hconj]
        _ = (H₀ ^ (p / 2 - 1) * (Aᴴ * E)).trace.re := by
            rw [Matrix.trace_mul_comm]
        _ = (H₀ ^ (p / 2 - 1) * Aᴴ * E).trace.re := by rw [Matrix.mul_assoc]
    have hJp_eq : H₀ ^ (p / 2 - 1) * Aᴴ = matrixJp p Aᴴ := by
      have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
      dsimp [H₀]
      rw [hexp, conjTranspose_mul_self_rpow_mul_conjTranspose, matrixJp_def,
        Matrix.conjTranspose_conjTranspose]
    rw [hB1_mul, Matrix.trace_add, Complex.add_re, htr_symm, hJp_eq]
    ring
  have h_rem_bound : ∀ t : ℝ, |t| ≤ 1 →
      |Matrix.schattenNorm p (A + (t : ℂ) • E) ^ p - Matrix.schattenNorm p A ^ p -
        (p / 2) * (H₀ ^ (p / 2 - 1) * (H t - H₀)).trace.re| ≤
        K * Matrix.schattenNorm 2 (H t - H₀) ^ 2 := by
    intro t ht1
    have hHt_psd : (H t).PosSemidef := posSemidef_conjTranspose_mul_self (A + (t : ℂ) • E)
    have hHt_herm : (H t).IsHermitian := hHt_psd.isHermitian
    rw [schattenNorm_rpow_eq_re_trace_conjTranspose_mul_rpow hp (A + (t : ℂ) • E),
      schattenNorm_rpow_eq_re_trace_conjTranspose_mul_rpow hp A]
    change |((H t) ^ (p / 2)).trace.re - (H₀ ^ (p / 2)).trace.re -
      (p / 2) * (H₀ ^ (p / 2 - 1) * (H t - H₀)).trace.re| ≤
      K * Matrix.schattenNorm 2 (H t - H₀) ^ 2
    let u := hHt_herm.eigenvectorBasis
    let v := hH₀_herm.eigenvectorBasis
    let μ := hHt_herm.eigenvalues
    let lam := hH₀_herm.eigenvalues
    let w : Fin r → Fin r → ℝ := fun i j ↦ ‖⟪u i, v j⟫_ℂ‖ ^ 2
    have hw_nonneg (i j : Fin r) : 0 ≤ w i j := sq_nonneg _
    have hHt_rpow_tr : ((H t) ^ (p / 2)).trace.re =
        ∑ i : Fin r, ∑ j : Fin r, μ i ^ (p / 2) * w i j := by
      have h1 := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm (fun x ↦ x ^ (p / 2)) (fun _ ↦ 1)
      rw [← CFC.rpow_eq_cfc_real hHt_psd.nonneg, cfc_one_eq_one hH₀_herm, mul_one] at h1
      simpa [w, μ, u, v, mul_one] using h1
    have hH₀_rpow_tr : (H₀ ^ (p / 2)).trace.re =
        ∑ i : Fin r, ∑ j : Fin r, lam j ^ (p / 2) * w i j := by
      have h1 := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm (fun _ ↦ 1) (fun y ↦ y ^ (p / 2))
      rw [cfc_one_eq_one hHt_herm, one_mul, ← CFC.rpow_eq_cfc_real hH₀_psd.nonneg] at h1
      simpa [w, lam, u, v, one_mul] using h1
    have hHt_lin_tr : (H₀ ^ (p / 2 - 1) * H t).trace.re =
        ∑ i : Fin r, ∑ j : Fin r, μ i * lam j ^ (p / 2 - 1) * w i j := by
      rw [Matrix.trace_mul_comm]
      have h1 := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm id (fun y ↦ y ^ (p / 2 - 1))
      rw [cfc_id_eq_self hHt_herm, ← CFC.rpow_eq_cfc_real hH₀_psd.nonneg] at h1
      simpa [w, μ, lam, u, v] using h1
    have hH₀_lin_tr : (H₀ ^ (p / 2 - 1) * H₀).trace.re =
        ∑ i : Fin r, ∑ j : Fin r, lam j * lam j ^ (p / 2 - 1) * w i j := by
      rw [Matrix.trace_mul_comm]
      have h1 := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm (fun _ ↦ 1)
        (fun y ↦ y * y ^ (p / 2 - 1))
      have hmul_cfc : cfc (fun y : ℝ ↦ y * y ^ (p / 2 - 1)) H₀ =
          H₀ * H₀ ^ (p / 2 - 1) := by
        rw [← hH₀_herm.mul_cfc (fun y ↦ y ^ (p / 2 - 1)), ← CFC.rpow_eq_cfc_real hH₀_psd.nonneg]
      rw [cfc_one_eq_one hHt_herm, one_mul, hmul_cfc] at h1
      simpa [w, lam, u, v, one_mul] using h1
    have hdiff_tr :
        ((H t) ^ (p / 2)).trace.re - (H₀ ^ (p / 2)).trace.re -
          (p / 2) * (H₀ ^ (p / 2 - 1) * (H t - H₀)).trace.re =
          ∑ i : Fin r, ∑ j : Fin r,
            (μ i ^ (p / 2) - lam j ^ (p / 2) -
              (p / 2) * lam j ^ (p / 2 - 1) * (μ i - lam j)) * w i j := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hHt_rpow_tr, hH₀_rpow_tr,
        hHt_lin_tr, hH₀_lin_tr]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsq_tr :
        Matrix.schattenNorm 2 (H t - H₀) ^ 2 =
          ∑ i : Fin r, ∑ j : Fin r, (μ i - lam j) ^ 2 * w i j := by
      rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
      have hherm_diff : (H t - H₀).IsHermitian := hHt_herm.sub hH₀_herm
      rw [hherm_diff.eq]
      have hsq_expand : (H t - H₀) * (H t - H₀) =
          H t * H t - H t * H₀ - H₀ * H t + H₀ * H₀ := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
      have htr_cross : (H₀ * H t).trace = (H t * H₀).trace := Matrix.trace_mul_comm _ _
      rw [hsq_expand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr_cross]
      simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re]
      have h1 : (H t * H t).trace.re = ∑ i : Fin r, ∑ j : Fin r, (μ i * μ i) * w i j := by
        have h := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm (fun x ↦ x * x) (fun _ ↦ 1)
        rw [cfc_sq_eq_mul_self hHt_herm, cfc_one_eq_one hH₀_herm, mul_one] at h
        simpa [w, μ, u, v, mul_one] using h
      have h2 : (H t * H₀).trace.re = ∑ i : Fin r, ∑ j : Fin r, (μ i * lam j) * w i j := by
        have h := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm id id
        rw [cfc_id_eq_self hHt_herm, cfc_id_eq_self hH₀_herm] at h
        simpa [w, μ, lam, u, v] using h
      have h3 : (H₀ * H₀).trace.re = ∑ i : Fin r, ∑ j : Fin r, (lam j * lam j) * w i j := by
        have h := hHt_herm.re_trace_cfc_mul_cfc hH₀_herm (fun _ ↦ 1) (fun y ↦ y * y)
        rw [cfc_one_eq_one hHt_herm, one_mul, cfc_sq_eq_mul_self hH₀_herm] at h
        simpa [w, lam, u, v, one_mul] using h
      rw [h1, h2, h3]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h_eig_le_norm2 {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) (k : Fin r) :
        |hX.eigenvalues k| ≤ Matrix.schattenNorm 2 X := by
      have hsq : |hX.eigenvalues k| ^ 2 ≤ Matrix.schattenNorm 2 X ^ 2 := by
        rw [Matrix.schattenNorm_two_sq, sq_abs]
        have hterm : hX.eigenvalues k ^ 2 ≤ ∑ i : Fin r, hX.eigenvalues i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (hX.eigenvalues i)) (Finset.mem_univ k)
        have hsum_eq : ∑ i : Fin r, hX.eigenvalues i ^ 2 =
            ∑ i : Fin (Fintype.card (Fin r)), (X.toEuclideanLin.singularValues i) ^ 2 := by
          have htr := hX.trace_cfc (fun x ↦ x * x)
          have hcfc : cfc (fun x : ℝ ↦ x * x) X = Xᴴ * X := by
            rw [cfc_sq_eq_mul_self hX, hX.eq]
          rw [hcfc] at htr
          have hre := congrArg Complex.re htr
          simp only [← RCLike.re_to_complex,
            ← Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
            Matrix.schattenNorm_two_sq, map_sum, RCLike.ofReal_re] at hre
          simpa [sq] using hre.symm
        linarith
      nlinarith [abs_nonneg (hX.eigenvalues k), Matrix.schattenNorm_nonneg 2 X]
    have hμ_le (i : Fin r) : μ i ≤ M := by
      have hμ0 : 0 ≤ μ i := hHt_psd.eigenvalues_nonneg i
      have hle1 : μ i ≤ Matrix.schattenNorm 2 (H t) := by
        have habs := h_eig_le_norm2 hHt_herm i
        rw [abs_of_nonneg hμ0] at habs
        exact habs
      have hHt_eq : H t = H₀ + ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂) := by
        rw [← hH_sub t, add_sub_cancel]
      have hnorm_le : Matrix.schattenNorm 2 (H t) ≤ M := by
        have htri1 := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) H₀
          ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂)
        have htri2 := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2)
          ((t : ℂ) • B₁) (((t ^ 2 : ℝ) : ℂ) • B₂)
        rw [Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 2),
          Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 2),
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg t)] at htri2
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht1]
        have ht_abs : |t| ≤ 1 := ht1
        have hB1_mul : |t| * Matrix.schattenNorm 2 B₁ ≤ Matrix.schattenNorm 2 B₁ :=
          mul_le_of_le_one_left (Matrix.schattenNorm_nonneg 2 B₁) ht_abs
        have hB2_mul : t ^ 2 * Matrix.schattenNorm 2 B₂ ≤ Matrix.schattenNorm 2 B₂ :=
          mul_le_of_le_one_left (Matrix.schattenNorm_nonneg 2 B₂) ht_sq
        have htri_tot :
            Matrix.schattenNorm 2 (H₀ + ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂)) ≤ M := by
          calc Matrix.schattenNorm 2 (H₀ + ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂))
              ≤ Matrix.schattenNorm 2 H₀ +
                  Matrix.schattenNorm 2 ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂) := htri1
            _ ≤ Matrix.schattenNorm 2 H₀ +
                  (|t| * Matrix.schattenNorm 2 B₁ + t ^ 2 * Matrix.schattenNorm 2 B₂) :=
                add_le_add_right htri2 _
            _ ≤ Matrix.schattenNorm 2 H₀ +
                  (Matrix.schattenNorm 2 B₁ + Matrix.schattenNorm 2 B₂) :=
                add_le_add_right (add_le_add hB1_mul hB2_mul) _
            _ ≤ M := by dsimp [M]; linarith [hc_pos]
        exact hHt_eq ▸ htri_tot
      exact hle1.trans hnorm_le
    have hlam_le (j : Fin r) : lam j ≤ M := by
      have hlam0 : 0 ≤ lam j := hH₀_psd.eigenvalues_nonneg j
      have hle1 : lam j ≤ Matrix.schattenNorm 2 H₀ := by
        have habs := h_eig_le_norm2 hH₀_herm j
        rw [abs_of_nonneg hlam0] at habs
        exact habs
      dsimp [M]
      linarith [Matrix.schattenNorm_nonneg 2 B₁, Matrix.schattenNorm_nonneg 2 B₂, hc_pos]
    rw [hdiff_tr, hsq_tr, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw_nonneg i j), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hK (μ i) (lam j) (hHt_psd.eigenvalues_nonneg i) (hμ_le i) (hc_le j) (hlam_le j))
      (hw_nonneg i j)
  let c₂ : ℝ := (p / 2) * (H₀ ^ (p / 2 - 1) * B₂).trace.re
  let C_diff : ℝ := Matrix.schattenNorm 2 B₁ + Matrix.schattenNorm 2 B₂
  have h_diff_norm2 (t : ℝ) (ht1 : |t| ≤ 1) :
      Matrix.schattenNorm 2 (H t - H₀) ≤ C_diff * |t| := by
    have htri := Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 2)
      ((t : ℂ) • B₁) (((t ^ 2 : ℝ) : ℂ) • B₂)
    rw [Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 2),
      Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 2),
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg t)] at htri
    have ht_sq : t ^ 2 ≤ |t| := by
      nlinarith [abs_nonneg t, sq_abs t, ht1]
    have hB2_mul : t ^ 2 * Matrix.schattenNorm 2 B₂ ≤ |t| * Matrix.schattenNorm 2 B₂ :=
      mul_le_mul_of_nonneg_right ht_sq (Matrix.schattenNorm_nonneg 2 B₂)
    have htri_tot :
        Matrix.schattenNorm 2 ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂) ≤ C_diff * |t| := by
      calc Matrix.schattenNorm 2 ((t : ℂ) • B₁ + ((t ^ 2 : ℝ) : ℂ) • B₂)
          ≤ |t| * Matrix.schattenNorm 2 B₁ + t ^ 2 * Matrix.schattenNorm 2 B₂ := htri
        _ ≤ |t| * Matrix.schattenNorm 2 B₁ + |t| * Matrix.schattenNorm 2 B₂ :=
            add_le_add_right hB2_mul _
        _ = C_diff * |t| := by dsimp [C_diff]; ring
    exact (hH_sub t).symm ▸ htri_tot
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let M_tot : ℝ := |c₂| + K * C_diff ^ 2
  have hM_tot : 0 ≤ M_tot := by positivity
  let δ : ℝ := min 1 (ε / (M_tot + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have ht1 : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
  have h_lin_split :
      (p / 2) * (H₀ ^ (p / 2 - 1) * (H t - H₀)).trace.re =
        t * (p * (matrixJp p Aᴴ * E).trace.re) + t ^ 2 * c₂ := by
    rw [hH_sub t, Matrix.mul_add, mul_smul_comm, mul_smul_comm,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← h_lin_id]
    dsimp [c₂]
    ring
  have hrem := h_rem_bound t ht1
  have hdn := h_diff_norm2 t ht1
  have hdn_sq : Matrix.schattenNorm 2 (H t - H₀) ^ 2 ≤ (C_diff * |t|) ^ 2 :=
    pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) hdn 2
  simp only [Real.norm_eq_abs, zero_add, Complex.ofReal_zero, zero_smul, add_zero, smul_eq_mul]
  calc |Matrix.schattenNorm p (A + (t : ℂ) • E) ^ p - Matrix.schattenNorm p A ^ p -
          t * (p * (matrixJp p Aᴴ * E).trace.re)|
      = |(Matrix.schattenNorm p (A + (t : ℂ) • E) ^ p - Matrix.schattenNorm p A ^ p -
          (p / 2) * (H₀ ^ (p / 2 - 1) * (H t - H₀)).trace.re) + t ^ 2 * c₂| := by
        congr 1; linarith [h_lin_split]
    _ ≤ |Matrix.schattenNorm p (A + (t : ℂ) • E) ^ p - Matrix.schattenNorm p A ^ p -
          (p / 2) * (H₀ ^ (p / 2 - 1) * (H t - H₀)).trace.re| + |t ^ 2 * c₂| :=
        abs_add_le _ _
    _ ≤ K * (C_diff * |t|) ^ 2 + |t| ^ 2 * |c₂| := by
        rw [abs_mul, abs_pow]
        linarith [mul_le_mul_of_nonneg_left hdn_sq hK0]
    _ = M_tot * |t| * |t| := by dsimp [M_tot]; ring
    _ ≤ (M_tot + 1) * (ε / (M_tot + 1)) * |t| := by
        have h1 : M_tot * |t| ≤ (M_tot + 1) * (ε / (M_tot + 1)) := by
          have ht_le : |t| ≤ ε / (M_tot + 1) := ht.le.trans (min_le_right _ _)
          nlinarith [abs_nonneg t]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
    _ = ε * |t| := by
        have hne : M_tot + 1 ≠ 0 := by linarith
        field_simp

/-- Sign-uniqueness of $J_p$ on invertible matrices for $p > 0$, $p \ne 1$: if $A, B$ are
invertible and $|\Re\mathrm{Tr}(J_p(A)^* e)| = |\Re\mathrm{Tr}(J_p(B)^* e)|$ for every
rank-one matrix $e$, then $B = A$ or $B = -A$. -/
theorem eq_or_eq_neg_of_abs_re_trace_matrixJp_eq {r : ℕ} {p : ℝ} (_hp : 0 < p) (hp1 : p ≠ 1)
    {A B : Matrix (Fin r) (Fin r) ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (h : ∀ ξ η : Fin r → ℂ,
      |(matrixJp p Aᴴ * Matrix.vecMulVec ξ (star η)).trace.re| =
        |(matrixJp p Bᴴ * Matrix.vecMulVec ξ (star η)).trace.re|) :
    B = A ∨ B = -A := by
  have hJp_eq := eq_or_eq_neg_of_abs_re_trace_conjTranspose_mul_rankOne_eq
    (isUnit_matrixJp (p := p) hA) (isUnit_matrixJp (p := p) hB) fun ξ η ↦ by
      rw [← matrixJp_conjTranspose, ← matrixJp_conjTranspose]
      exact h ξ η
  have hJp_neg (M : Matrix (Fin r) (Fin r) ℂ) : matrixJp p (-M) = -matrixJp p M := by
    simp [matrixJp_def]
  suffices hpos_case : ∀ {X Y : Matrix (Fin r) (Fin r) ℂ}, IsUnit X → IsUnit Y →
      matrixJp p Y = matrixJp p X → Y = X by
    rcases hJp_eq with hplus | hminus
    · exact Or.inl (hpos_case hA hB hplus)
    · right
      rw [← hJp_neg A] at hminus
      exact hpos_case hA.neg hB hminus
  intro X Y hX hY hXY
  have hXpos := isStrictlyPositive_conjTranspose_mul_self hX
  have hYpos := isStrictlyPositive_conjTranspose_mul_self hY
  have h_gram_rpow (M : Matrix (Fin r) (Fin r) ℂ) (hM : IsUnit M) :
      (matrixJp p M)ᴴ * matrixJp p M = (Mᴴ * M) ^ (p - 1) := by
    have hMpos := isStrictlyPositive_conjTranspose_mul_self hM
    have hMpsd := posSemidef_conjTranspose_mul_self M
    rw [matrixJp_def, Matrix.conjTranspose_mul,
      (isHermitian_rpow_of_posSemidef hMpsd _).eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ]
    nth_rw 2 [← CFC.rpow_one (Mᴴ * M) hMpsd.nonneg]
    rw [← CFC.rpow_add hMpos.isUnit, ← CFC.rpow_add hMpos.isUnit]
    congr 1
    ring
  have h_gram_eq : (Yᴴ * Y) ^ (p - 1) = (Xᴴ * X) ^ (p - 1) := by
    rw [← h_gram_rpow Y hY, ← h_gram_rpow X hX, hXY]
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h_gram : Yᴴ * Y = Xᴴ * X := by
    rw [← CFC.rpow_rpow_inv (Yᴴ * Y) (p - 1) hp1_ne hYpos,
      ← CFC.rpow_rpow_inv (Xᴴ * X) (p - 1) hp1_ne hXpos, h_gram_eq]
  have h_rpow_eq : (Yᴴ * Y) ^ ((p - 2) / 2) = (Xᴴ * X) ^ ((p - 2) / 2) := by
    rw [h_gram]
  rw [matrixJp_def, matrixJp_def, h_rpow_eq] at hXY
  have hunit_rpow : IsUnit ((Xᴴ * X) ^ ((p - 2) / 2)) :=
    hXpos.isUnit.cfcRpow _ hXpos.nonneg
  exact hunit_rpow.mul_right_cancel hXY

end MatrixJpAndDerivative

end Papers.arxiv_2610_13271
