module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.SuzukiFisher

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Papers.arxiv_2607_10765.OperatorNorms
import Papers.arxiv_2607_10765.PauliAlgebra
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lee-Yang Zero-Freeness of the Trotterized Partition Function

This module formalizes Lemma 1 (`lem:zero_free`, `main.tex:50-64`) of Chaithanya Rayudu and Jun
Takahashi, *"Spectral gap of Lee-Yang Hamiltonians"* (`arXiv:2607.10765v1`), proving that the
Trotterized partition function `trotterPartFn sys ε M y` has no zeros on the open unit polydisc
`∀ i m, ‖y i m‖ < 1` whenever `sys.IsLeeYang` and `0 ≤ ε`.

## Main declarations

* `Papers.arxiv_2607_10765.twoQubitBondMat`, `twoQubitHalfStep`: 2-qubit local bond Hamiltonian
  and half-step matrix exponential.
* `Papers.arxiv_2607_10765.isZeroFreeOnPolydisc_genPoly_twoQubitHalfStep`: Lee-Yang
  zero-freeness of a single 2-qubit bond exponential via explicit block exponentiation, three-fold
  maximum modulus principle, and Hurwitz approximation.
* `Papers.arxiv_2607_10765.embedTwoQubit`,
  `isZeroFreeOnPolydisc_genPoly_bondHalfStep`, `isZeroFreeOnPolydisc_genPoly_trotterHalfStep`:
  lifting 2-qubit zero-freeness to `n`-qubit bonds and the Trotter half-step `L`.
* `Papers.arxiv_2607_10765.trotterLayerIdx`, `trotterContractionList`,
  `trotterContractedPoly`, `trotterPartFn_eq_eval_contracted`, `trotterPartFn_ne_zero`:
  `M`-layer Asano contraction representation and zero-freeness (`lem:zero_free`).

## Source correspondence

* `lem:zero_free` (`main.tex:50-64`, `suzuki1971zeros` / `asano1970theorems`):
  `isZeroFreeOnPolydisc_genPoly_twoQubitHalfStep`, `isZeroFreeOnPolydisc_genPoly_bondHalfStep`,
  `isZeroFreeOnPolydisc_genPoly_trotterHalfStep`, `trotterPartFn_ne_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2607_10765

section TwoQubitExponential

/-- Local 2-qubit bond Hamiltonian
`-w^z Z_0 Z_1 + w^x X_0 X_1 + w^y Y_0 Y_1 + w^{xy} X_0 Y_1 + w^{yx} Y_0 X_1`. -/
noncomputable def twoQubitBondMat (c : TwoQubitCoupling) : QubitMat 2 :=
  -(c.wz : ℂ) • (siteZ 0 * siteZ 1) +
    (c.wx : ℂ) • (siteX 0 * siteX 1) +
    (c.wy : ℂ) • (siteY 0 * siteY 1) +
    (c.wxy : ℂ) • (siteX 0 * siteY 1) +
    (c.wyx : ℂ) • (siteY 0 * siteX 1)

/-- Definitional unfolding of `twoQubitBondMat`. -/
theorem twoQubitBondMat_def (c : TwoQubitCoupling) :
    twoQubitBondMat c =
      -(c.wz : ℂ) • (siteZ 0 * siteZ 1) +
        (c.wx : ℂ) • (siteX 0 * siteX 1) +
        (c.wy : ℂ) • (siteY 0 * siteY 1) +
        (c.wxy : ℂ) • (siteX 0 * siteY 1) +
        (c.wyx : ℂ) • (siteY 0 * siteX 1) := by
  rw [twoQubitBondMat]

/-- Local 2-qubit bond Trotter half-step `exp (-(ε / 2) * twoQubitBondMat c)`. -/
noncomputable def twoQubitHalfStep (c : TwoQubitCoupling) (ε : ℝ) : QubitMat 2 :=
  NormedSpace.exp (-(ε / 2 : ℂ) • twoQubitBondMat c)

/-- Definitional unfolding of `twoQubitHalfStep`. -/
theorem twoQubitHalfStep_def (c : TwoQubitCoupling) (ε : ℝ) :
    twoQubitHalfStep c ε = NormedSpace.exp (-(ε / 2 : ℂ) • twoQubitBondMat c) := by
  rw [twoQubitHalfStep]

private noncomputable def z₁ (c : TwoQubitCoupling) : ℂ :=
  ((c.wx - c.wy : ℝ) : ℂ) - Complex.I * ((c.wxy + c.wyx : ℝ) : ℂ)

private noncomputable def z₂ (c : TwoQubitCoupling) : ℂ :=
  ((c.wx + c.wy : ℝ) : ℂ) + Complex.I * ((c.wxy - c.wyx : ℝ) : ℂ)

private noncomputable def r₁ (c : TwoQubitCoupling) : ℝ :=
  Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2)

private noncomputable def r₂ (c : TwoQubitCoupling) : ℝ :=
  Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2)

private lemma z₁_mul_star (c : TwoQubitCoupling) : z₁ c * star (z₁ c) = ((r₁ c ^ 2 : ℝ) : ℂ) := by
  dsimp [r₁]; rw [Real.sq_sqrt (by positivity)]
  simp only [z₁, map_sub, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
  ring_nf; simp [Complex.I_sq]

private lemma z₂_mul_star (c : TwoQubitCoupling) : z₂ c * star (z₂ c) = ((r₂ c ^ 2 : ℝ) : ℂ) := by
  dsimp [r₂]; rw [Real.sq_sqrt (by positivity)]
  simp only [z₂, map_sub, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
  ring_nf; simp [Complex.I_sq]; ring

private lemma norm_of_mul_star {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : z * star z = ((r ^ 2 : ℝ) : ℂ)) : ‖z‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp <| Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, h]

private lemma norm_z₁ (c : TwoQubitCoupling) : ‖z₁ c‖ = r₁ c :=
  norm_of_mul_star (Real.sqrt_nonneg _) (z₁_mul_star c)

private lemma norm_z₂ (c : TwoQubitCoupling) : ‖z₂ c‖ = r₂ c :=
  norm_of_mul_star (Real.sqrt_nonneg _) (z₂_mul_star c)

private noncomputable def coshR (r t : ℝ) : ℝ := Real.cosh (t * r)
private noncomputable def sinhcR (r t : ℝ) : ℝ := if r = 0 then t else Real.sinh (t * r) / r

private lemma hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (u * a)) (Real.exp (s * a) * a) s := by
  simpa using ((hasDerivAt_id s).mul_const a).exp

private lemma hasDerivAt_coshR (r t : ℝ) : HasDerivAt (coshR r) (r ^ 2 * sinhcR r t) t := by
  have hfun : coshR r = fun s ↦ (Real.exp (s * r) + Real.exp (s * (-r))) / 2 := by
    ext s; simp [coshR, Real.cosh_eq, mul_neg]
  rw [hfun]
  convert ((hasDerivAt_exp_mul r t).add (hasDerivAt_exp_mul (-r) t)).div_const 2 using 1
  by_cases hr : r = 0
  · simp [hr]
  · simp only [sinhcR, hr, ↓reduceIte, Real.sinh_eq, mul_neg]; field_simp [hr]; ring

private lemma hasDerivAt_sinhcR (r t : ℝ) : HasDerivAt (sinhcR r) (coshR r t) t := by
  by_cases hr : r = 0
  · subst hr; rw [show sinhcR 0 = id from funext fun s ↦ by simp [sinhcR]]
    simpa [coshR] using hasDerivAt_id t
  · have hfun : sinhcR r = fun s ↦ (Real.exp (s * r) - Real.exp (s * (-r))) / (2 * r) := by
      ext s; simp [sinhcR, hr, Real.sinh_eq, mul_neg]; ring
    rw [hfun]
    convert ((hasDerivAt_exp_mul r t).sub (hasDerivAt_exp_mul (-r) t)).div_const (2 * r) using 1
    simp only [coshR, Real.cosh_eq, mul_neg]; field_simp [hr]; ring

private lemma mulVec_ket_ofLp_entry {n : ℕ} (A : QubitMat n) (a b : Fin n → Bool) :
    (A.toEuclideanLin (QuantumInformation.ket b)).ofLp a = A a b := by
  change (A *ᵥ (QuantumInformation.ket b).ofLp) a = A a b
  rw [Matrix.mulVec]
  refine (Finset.sum_eq_single b (fun y _ hy ↦ ?_)
    (fun hb ↦ absurd (Finset.mem_univ b) hb)).trans ?_
  · rw [QuantumInformation.ket_apply]; simp [hy]
  · rw [QuantumInformation.ket_apply]; simp

private lemma siteX_apply {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    siteX i a b = if QuantumInformation.bitFlip i a = b then 1 else 0 := by
  rw [← mulVec_ket_ofLp_entry (siteX i) a b, toEuclideanLin_siteX,
    QuantumInformation.pauliXOp_apply, QuantumInformation.ket_apply]

private lemma siteY_apply {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    siteY i a b =
      if QuantumInformation.bitFlip i a = b then
        -Complex.I * (QuantumInformation.bitSpin (a i) : ℂ)
      else 0 := by
  rw [← mulVec_ket_ofLp_entry (siteY i) a b, toEuclideanLin_siteY,
    QuantumInformation.pauliYOp_apply, QuantumInformation.ket_apply]
  by_cases h : QuantumInformation.bitFlip i a = b <;> simp [h]

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℂ) :
    (∑ x : Fin 2 → Bool, f x) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ f ![p.1, p.2])
    (fun x ↦ by dsimp [e]; congr 1; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

private lemma forall_fin2_bool {P : (Fin 2 → Bool) → Prop} :
    (∀ x, P x) ↔ (P ![false, false] ∧ P ![false, true] ∧ P ![true, false] ∧ P ![true, true]) :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h00, h01, h10, h11⟩ x ↦ by
    rw [show x = ![x 0, x 1] from by ext i; fin_cases i <;> rfl]
    cases x 0 <;> cases x 1 <;> assumption⟩

private lemma bitFlip_vec2_zero (a b : Bool) : QuantumInformation.bitFlip 0 ![a, b] = ![!a, b] := by
  ext i; fin_cases i <;> simp [QuantumInformation.bitFlip_apply]

private lemma bitFlip_vec2_one (a b : Bool) : QuantumInformation.bitFlip 1 ![a, b] = ![a, !b] := by
  ext i; fin_cases i <;> simp [QuantumInformation.bitFlip_apply]

private def blockEvenDiag : QubitMat 2 :=
  Matrix.of fun x z ↦ if x 0 = x 1 ∧ x 0 = z 0 ∧ x 1 = z 1 then 1 else 0

private def blockOddDiag : QubitMat 2 :=
  Matrix.of fun x z ↦ if x 0 ≠ x 1 ∧ x 0 = z 0 ∧ x 1 = z 1 then 1 else 0

private def blockEvenOff (w : ℂ) : QubitMat 2 :=
  Matrix.of fun x z ↦
    if x 0 = false ∧ x 1 = false ∧ z 0 = true ∧ z 1 = true then w
    else if x 0 = true ∧ x 1 = true ∧ z 0 = false ∧ z 1 = false then star w else 0

private def blockOddOff (w : ℂ) : QubitMat 2 :=
  Matrix.of fun x z ↦
    if x 0 = false ∧ x 1 = true ∧ z 0 = true ∧ z 1 = false then w
    else if x 0 = true ∧ x 1 = false ∧ z 0 = false ∧ z 1 = true then star w else 0

private lemma twoQubitBondMat_eq_blocks (c : TwoQubitCoupling) :
    twoQubitBondMat c =
      (-c.wz : ℝ) • blockEvenDiag + blockEvenOff (z₁ c) +
        (c.wz : ℝ) • blockOddDiag + blockOddOff (z₂ c) := by
  ext x z; revert x z
  rw [forall_fin2_bool]; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [forall_fin2_bool] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [twoQubitBondMat_def, blockEvenDiag, blockOddDiag, blockEvenOff, blockOddOff, z₁, z₂,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, sum_fin2_bool,
      siteZ_apply, siteX_apply, siteY_apply, bitFlip_vec2_zero, bitFlip_vec2_one,
      QuantumInformation.bitSpin_def, Complex.real_smul, funext_iff, Fin.forall_fin_two] <;>
    ring_nf

private noncomputable def twoQubitExpMat (c : TwoQubitCoupling) (t : ℝ) : QubitMat 2 :=
  (Real.exp (t * c.wz) * coshR (r₁ c) t) • blockEvenDiag -
    (Real.exp (t * c.wz) * sinhcR (r₁ c) t) • blockEvenOff (z₁ c) +
    (Real.exp (-t * c.wz) * coshR (r₂ c) t) • blockOddDiag -
    (Real.exp (-t * c.wz) * sinhcR (r₂ c) t) • blockOddOff (z₂ c)

private lemma twoQubitExpMat_zero (c : TwoQubitCoupling) : twoQubitExpMat c 0 = 1 := by
  ext x z; revert x z
  rw [forall_fin2_bool]; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [forall_fin2_bool] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [twoQubitExpMat, blockEvenDiag, blockOddDiag, blockEvenOff, blockOddOff,
      coshR, sinhcR, funext_iff, Fin.forall_fin_two]

private lemma twoQubitBondMat_mul_twoQubitExpMat (c : TwoQubitCoupling) (s : ℝ) :
    -(twoQubitBondMat c * twoQubitExpMat c s) =
      (Real.exp (s * c.wz) * (c.wz * coshR (r₁ c) s + r₁ c ^ 2 * sinhcR (r₁ c) s)) •
          blockEvenDiag -
        (Real.exp (s * c.wz) * (c.wz * sinhcR (r₁ c) s + coshR (r₁ c) s)) •
          blockEvenOff (z₁ c) +
        (Real.exp (-s * c.wz) * (-c.wz * coshR (r₂ c) s + r₂ c ^ 2 * sinhcR (r₂ c) s)) •
          blockOddDiag -
        (Real.exp (-s * c.wz) * (-c.wz * sinhcR (r₂ c) s + coshR (r₂ c) s)) •
          blockOddOff (z₂ c) := by
  have h1 (a : ℂ) : z₁ c * (a * (starRingEnd ℂ) (z₁ c)) = a * ((r₁ c ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, ← Complex.star_def, z₁_mul_star]
  have h1' (a : ℂ) : (starRingEnd ℂ) (z₁ c) * (a * z₁ c) = a * ((r₁ c ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_comm ((starRingEnd ℂ) (z₁ c)), ← Complex.star_def, z₁_mul_star]
  have h2 (a : ℂ) : z₂ c * (a * (starRingEnd ℂ) (z₂ c)) = a * ((r₂ c ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, ← Complex.star_def, z₂_mul_star]
  have h2' (a : ℂ) : (starRingEnd ℂ) (z₂ c) * (a * z₂ c) = a * ((r₂ c ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, mul_comm ((starRingEnd ℂ) (z₂ c)), ← Complex.star_def, z₂_mul_star]
  ext x z; revert x z
  rw [forall_fin2_bool]; refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [forall_fin2_bool] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [twoQubitBondMat_eq_blocks, blockEvenDiag, Fin.isValue, neg_smul, Matrix.smul_of,
      Matrix.neg_of, blockEvenOff, RCLike.star_def, Matrix.of_add_of, blockOddDiag, ne_eq,
      blockOddOff, twoQubitExpMat, Matrix.of_sub_of, neg_mul, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.of_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq, true_and,
      false_and, and_self, ↓reduceIte, not_true_eq_false, and_false, smul_ite, Complex.real_smul,
      mul_one, smul_zero, add_zero, Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_exp, and_true,
      Complex.ofReal_neg, sub_zero, sum_fin2_bool, Bool.true_eq_false, neg_zero, sub_self,
      not_false_eq_true, mul_zero, zero_add, zero_sub, mul_neg, neg_add_rev, neg_neg,
      Matrix.sub_apply, Complex.ofReal_add, Complex.ofReal_pow] <;>
    ((try simp only [h1, h1', h2, h2', Complex.ofReal_pow]); ring)

private lemma exp_neg_smul_twoQubitBondMat (c : TwoQubitCoupling) (t : ℝ) :
    NormedSpace.exp (-(t : ℂ) • twoQubitBondMat c) = twoQubitExpMat c t := by
  let : NormedAlgebra ℝ (QubitMat 2) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (QubitMat 2) := TauCeti.normedAlgebraRatOfReal
  let H := twoQubitBondMat c
  have hF_deriv (s : ℝ) : HasDerivAt (twoQubitExpMat c) (-(H * twoQubitExpMat c s)) s := by
    have he1 := hasDerivAt_exp_mul c.wz s
    have he2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * c.wz))
        (Real.exp (-s * c.wz) * (-c.wz)) s := by
      simpa [neg_mul] using hasDerivAt_exp_mul (-c.wz) s
    have hsum := (((he1.mul (hasDerivAt_coshR (r₁ c) s)).smul_const blockEvenDiag).sub
      ((he1.mul (hasDerivAt_sinhcR (r₁ c) s)).smul_const (blockEvenOff (z₁ c)))).add
      (((he2.mul (hasDerivAt_coshR (r₂ c) s)).smul_const blockOddDiag).sub
      ((he2.mul (hasDerivAt_sinhcR (r₂ c) s)).smul_const (blockOddOff (z₂ c))))
    have hfun : twoQubitExpMat c = fun u ↦
        (((fun y ↦ Real.exp (y * c.wz)) * coshR (r₁ c)) u • blockEvenDiag -
          ((fun y ↦ Real.exp (y * c.wz)) * sinhcR (r₁ c)) u • blockEvenOff (z₁ c)) +
          (((fun y ↦ Real.exp (-y * c.wz)) * coshR (r₂ c)) u • blockOddDiag -
            ((fun y ↦ Real.exp (-y * c.wz)) * sinhcR (r₂ c)) u • blockOddOff (z₂ c)) :=
      funext fun u ↦ by simp only [twoQubitExpMat, Pi.mul_apply, neg_mul, sub_eq_add_neg, add_assoc]
    nth_rw 1 [hfun]; convert hsum using 1
    rw [show -(H * twoQubitExpMat c s) = -(twoQubitBondMat c * twoQubitExpMat c s) from rfl,
      twoQubitBondMat_mul_twoQubitExpMat]
    simp only [add_smul, mul_add, mul_assoc, sub_eq_add_neg]; abel
  let Φ : ℝ → QubitMat 2 := fun s ↦ NormedSpace.exp (s • H) * twoQubitExpMat c s
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ 0 s := by
    have hprod := (hasDerivAt_exp_smul_const H s).mul (hF_deriv s)
    rwa [show (NormedSpace.exp (s • H) * H) * twoQubitExpMat c s +
      NormedSpace.exp (s • H) * -(H * twoQubitExpMat c s) = 0 by
      simp only [mul_neg, mul_assoc, add_neg_cancel]] at hprod
  have hconst : Φ t = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
      (fun s ↦ (hΦ_deriv s).deriv) t 0).trans (by simp [Φ, twoQubitExpMat_zero])
  have hleft := congrArg (fun M : QubitMat 2 ↦ NormedSpace.exp (-(t • H)) * M) hconst
  dsimp only [Φ] at hleft
  rw [Matrix.exp_neg_mul_exp_mul, mul_one] at hleft
  rw [hleft]; congr 1; simp [H, neg_smul]

end TwoQubitExponential

section TwoQubitZeroFree

private noncomputable def polyA (c : TwoQubitCoupling) (t : ℝ) (u₁ v₀ v₁ : ℂ) : ℂ :=
  ((Real.exp (t * c.wz) * coshR (r₁ c) t : ℝ) : ℂ) -
    ((Real.exp (t * c.wz) * sinhcR (r₁ c) t : ℝ) : ℂ) * z₁ c * (v₀ * v₁) +
    ((Real.exp (-t * c.wz) * coshR (r₂ c) t : ℝ) : ℂ) * (u₁ * v₁) -
    ((Real.exp (-t * c.wz) * sinhcR (r₂ c) t : ℝ) : ℂ) * z₂ c * (u₁ * v₀)

private noncomputable def polyB (c : TwoQubitCoupling) (t : ℝ) (u₁ v₀ v₁ : ℂ) : ℂ :=
  ((Real.exp (t * c.wz) * coshR (r₁ c) t : ℝ) : ℂ) * (u₁ * v₀ * v₁) -
    ((Real.exp (t * c.wz) * sinhcR (r₁ c) t : ℝ) : ℂ) * star (z₁ c) * u₁ +
    ((Real.exp (-t * c.wz) * coshR (r₂ c) t : ℝ) : ℂ) * v₀ -
    ((Real.exp (-t * c.wz) * sinhcR (r₂ c) t : ℝ) : ℂ) * star (z₂ c) * v₁

private lemma eval_genPoly_twoQubitExpMat (c : TwoQubitCoupling) (t : ℝ) (u₀ u₁ v₀ v₁ : ℂ) :
    MvPolynomial.eval (pairVar ![u₀, u₁] ![v₀, v₁]) (genPoly (twoQubitExpMat c t)) =
      polyA c t u₁ v₀ v₁ + polyB c t u₁ v₀ v₁ * u₀ := by
  rw [eval_genPoly_pair, sum_fin2_bool]
  simp_rw [sum_fin2_bool, Fin.prod_univ_two]
  simp [twoQubitExpMat, blockEvenDiag, blockOddDiag, blockEvenOff, blockOddOff,
    Complex.real_smul, polyA, polyB]
  ring

private lemma polyB_eq_mul_star_polyA (c : TwoQubitCoupling) (t : ℝ) {u₁ v₀ v₁ : ℂ}
    (hu₁ : u₁ ∈ Metric.sphere (0 : ℂ) 1) (hv₀ : v₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hv₁ : v₁ ∈ Metric.sphere (0 : ℂ) 1) :
    polyB c t u₁ v₀ v₁ = u₁ * v₀ * v₁ * star (polyA c t u₁ v₀ v₁) := by
  have hsq : ∀ w : ℂ, w ∈ Metric.sphere (0 : ℂ) 1 → w * star w = 1 := fun w hw ↦ by
    have hnorm : ‖w‖ = 1 := by simpa using hw
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  have h1 := hsq u₁ hu₁
  have h2 := hsq v₀ hv₀
  have h3 := hsq v₁ hv₁
  simp only [polyA, polyB, map_sub, map_add, map_mul, Complex.star_def, Complex.conj_ofReal]
  simp_rw [← Complex.star_def]
  calc
    _ = ((Real.exp (t * c.wz) * coshR (r₁ c) t : ℝ) : ℂ) * (u₁ * v₀ * v₁) -
          ((Real.exp (t * c.wz) * sinhcR (r₁ c) t : ℝ) : ℂ) * star (z₁ c) *
            u₁ * (v₀ * star v₀) * (v₁ * star v₁) +
          ((Real.exp (-t * c.wz) * coshR (r₂ c) t : ℝ) : ℂ) *
            (u₁ * star u₁) * v₀ * (v₁ * star v₁) -
          ((Real.exp (-t * c.wz) * sinhcR (r₂ c) t : ℝ) : ℂ) * star (z₂ c) *
            (u₁ * star u₁) * (v₀ * star v₀) * v₁ := by rw [h1, h2, h3]; ring
    _ = _ := by ring

private lemma sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma abs_sinhcR_mul_eq_sinh {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |sinhcR r t| * r = Real.sinh (t * r) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [sinhcR]
  · rw [sinhcR, ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
      abs_of_nonneg (div_nonneg (sinh_nonneg (mul_nonneg ht hr)) hr), div_mul_cancel₀ _ hr0]

private lemma norm_sinhc_mul_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (s : ℝ) {z u v : ℂ}
    (hz : ‖z‖ = r) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖((Real.exp s * sinhcR r t : ℝ) : ℂ) * z * (u * v)‖ ≤ Real.exp s * Real.sinh (t * r) := by
  have hs : 0 ≤ Real.exp s * Real.sinh (t * r) :=
    mul_nonneg (Real.exp_pos _).le (sinh_nonneg (mul_nonneg ht hr))
  have huv : ‖u‖ * ‖v‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hu (norm_nonneg v)).trans (by simpa using hv)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), hz, mul_assoc (Real.exp s), abs_sinhcR_mul_eq_sinh hr ht]
  exact (mul_le_mul_of_nonneg_left huv hs).trans_eq (mul_one _)

private lemma norm_polyA_ge (c : TwoQubitCoupling) {t : ℝ} (ht : 0 < t)
    {u₁ v₀ v₁ : ℂ} (hu₁ : ‖u₁‖ ≤ 1) (hv₀ : ‖v₀‖ ≤ 1) (hv₁ : ‖v₁‖ ≤ 1) :
    Real.exp (t * (c.wz - r₁ c)) - Real.exp (t * (r₂ c - c.wz)) ≤ ‖polyA c t u₁ v₀ v₁‖ := by
  set a := ((Real.exp (t * c.wz) * coshR (r₁ c) t : ℝ) : ℂ)
  set b := ((Real.exp (t * c.wz) * sinhcR (r₁ c) t : ℝ) : ℂ) * z₁ c * (v₀ * v₁)
  set d := ((Real.exp (-t * c.wz) * coshR (r₂ c) t : ℝ) : ℂ) * (u₁ * v₁)
  set e := ((Real.exp (-t * c.wz) * sinhcR (r₂ c) t : ℝ) : ℂ) * z₂ c * (u₁ * v₀)
  have ha : ‖a‖ = Real.exp (t * c.wz) * Real.cosh (t * r₁ c) := by
    dsimp [a, coshR]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _))]
  have hb : ‖b‖ ≤ Real.exp (t * c.wz) * Real.sinh (t * r₁ c) :=
    norm_sinhc_mul_le (Real.sqrt_nonneg _) ht.le (t * c.wz) (norm_z₁ c) hv₀ hv₁
  have hd : ‖d‖ ≤ Real.exp (-t * c.wz) * Real.cosh (t * r₂ c) := by
    have hp := mul_pos (Real.exp_pos (-t * c.wz)) (Real.cosh_pos (t * r₂ c))
    dsimp [d, coshR]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu₁ (norm_nonneg v₁)).trans
      (by simpa using hv₁)) hp.le).trans_eq (mul_one _)
  have he : ‖e‖ ≤ Real.exp (-t * c.wz) * Real.sinh (t * r₂ c) :=
    norm_sinhc_mul_le (Real.sqrt_nonneg _) ht.le (-t * c.wz) (norm_z₂ c) hu₁ hv₀
  have hrev : ‖a‖ - (‖b‖ + ‖d‖ + ‖e‖) ≤ ‖a - b + d - e‖ := by
    have h1 : ‖a‖ ≤ ‖a - b + d - e‖ + ‖b - d + e‖ :=
      calc ‖a‖ = ‖(a - b + d - e) + (b - d + e)‖ := by ring_nf
        _ ≤ ‖a - b + d - e‖ + ‖b - d + e‖ := norm_add_le _ _
    linarith [norm_add_le (b - d) e, norm_sub_le b d]
  have hcs : ∀ x : ℝ, Real.cosh x - Real.sinh x = Real.exp (-x) := fun x ↦ by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hca : ∀ x : ℝ, Real.cosh x + Real.sinh x = Real.exp x := fun x ↦ by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  calc
    Real.exp (t * (c.wz - r₁ c)) - Real.exp (t * (r₂ c - c.wz))
        = Real.exp (t * c.wz) * Real.exp (-(t * r₁ c)) -
            Real.exp (-t * c.wz) * Real.exp (t * r₂ c) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
    _ = Real.exp (t * c.wz) * (Real.cosh (t * r₁ c) - Real.sinh (t * r₁ c)) -
          Real.exp (-t * c.wz) * (Real.cosh (t * r₂ c) + Real.sinh (t * r₂ c)) := by rw [hcs, hca]
    _ ≤ ‖a‖ - (‖b‖ + ‖d‖ + ‖e‖) := by rw [ha]; linarith
    _ ≤ ‖polyA c t u₁ v₀ v₁‖ := hrev

private lemma polyA_ne_zero (c : TwoQubitCoupling) {t : ℝ} (ht : 0 < t)
    (hc : (r₁ c + r₂ c) / 2 < c.wz) {u₁ v₀ v₁ : ℂ}
    (hu₁ : u₁ ∈ Metric.closedBall (0 : ℂ) 1) (hv₀ : v₀ ∈ Metric.closedBall (0 : ℂ) 1)
    (hv₁ : v₁ ∈ Metric.closedBall (0 : ℂ) 1) : polyA c t u₁ v₀ v₁ ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
    (norm_polyA_ge c ht (by simpa using hu₁) (by simpa using hv₀) (by simpa using hv₁)))

private lemma ratio_norm_le_one_of_sphere {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z / g z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : ‖f z / g z‖ ≤ 1 := by
  have hd : DiffContOnCl ℂ (fun w ↦ f w / g w) (Metric.ball (0 : ℂ) 1) :=
    ⟨hf.differentiableOn.div hg.differentiableOn fun w hw ↦
        hg_ne w (Metric.ball_subset_closedBall hw),
      hf.continuous.continuousOn.div hg.continuous.continuousOn fun w hw ↦
        hg_ne w (Metric.closure_ball_subset_closedBall hw)⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (fun w hw ↦ ?_) ?_
  · rw [frontier_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)] at hw; exact hsph w hw
  · rwa [closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma isZeroFreeOnPolydisc_genPoly_twoQubit_strict {c : TwoQubitCoupling} {t : ℝ}
    (ht : 0 < t) (hc : (r₁ c + r₂ c) / 2 < c.wz) :
    IsZeroFreeOnPolydisc (genPoly (NormedSpace.exp (-(t : ℂ) • twoQubitBondMat c))) := by
  rw [exp_neg_smul_twoQubitBondMat, isZeroFreeOnPolydisc_iff]
  have hdiffA {c₁ c₂ c₃ : ℂ → ℂ} (h₁ : Differentiable ℂ c₁) (h₂ : Differentiable ℂ c₂)
      (h₃ : Differentiable ℂ c₃) : Differentiable ℂ (fun w ↦ polyA c t (c₁ w) (c₂ w) (c₃ w)) := by
    simp only [polyA]
    exact (((differentiable_const _).sub ((h₂.mul h₃).const_mul _)).add
      ((h₁.mul h₃).const_mul _)).sub ((h₁.mul h₂).const_mul _)
  have hdiffB {c₁ c₂ c₃ : ℂ → ℂ} (h₁ : Differentiable ℂ c₁) (h₂ : Differentiable ℂ c₂)
      (h₃ : Differentiable ℂ c₃) : Differentiable ℂ (fun w ↦ polyB c t (c₁ w) (c₂ w) (c₃ w)) := by
    simp only [polyB]
    exact (((((h₁.mul h₂).mul h₃).const_mul _).sub (h₁.const_mul _)).add
      (h₂.const_mul _)).sub (h₃.const_mul _)
  have h1 : ∀ {u₁ v₀ v₁ : ℂ}, u₁ ∈ Metric.closedBall (0 : ℂ) 1 →
      v₀ ∈ Metric.sphere (0 : ℂ) 1 → v₁ ∈ Metric.sphere (0 : ℂ) 1 →
      ‖polyB c t u₁ v₀ v₁ / polyA c t u₁ v₀ v₁‖ ≤ 1 := fun {u₁ v₀ v₁} hu₁ hv₀ hv₁ ↦ by
    refine ratio_norm_le_one_of_sphere (f := fun w ↦ polyB c t w v₀ v₁)
      (g := fun w ↦ polyA c t w v₀ v₁)
      (hdiffB differentiable_id (differentiable_const _) (differentiable_const _))
      (hdiffA differentiable_id (differentiable_const _) (differentiable_const _))
      (fun w hw ↦ polyA_ne_zero c ht hc hw (Metric.sphere_subset_closedBall hv₀)
        (Metric.sphere_subset_closedBall hv₁))
      (fun w hw ↦ ?_) hu₁
    rw [polyB_eq_mul_star_polyA c t hw hv₀ hv₁, norm_div, norm_mul, norm_mul, norm_mul, norm_star,
      show ‖w‖ = 1 by simpa using hw, show ‖v₀‖ = 1 by simpa using hv₀,
      show ‖v₁‖ = 1 by simpa using hv₁, mul_one, mul_one, one_mul,
      div_self (norm_ne_zero_iff.mpr (polyA_ne_zero c ht hc (Metric.sphere_subset_closedBall hw)
        (Metric.sphere_subset_closedBall hv₀) (Metric.sphere_subset_closedBall hv₁)))]
  have h2 : ∀ {u₁ v₀ v₁ : ℂ}, u₁ ∈ Metric.closedBall (0 : ℂ) 1 →
      v₀ ∈ Metric.closedBall (0 : ℂ) 1 → v₁ ∈ Metric.sphere (0 : ℂ) 1 →
      ‖polyB c t u₁ v₀ v₁ / polyA c t u₁ v₀ v₁‖ ≤ 1 := fun {u₁ v₀ v₁} hu₁ hv₀ hv₁ ↦
    ratio_norm_le_one_of_sphere (f := fun w ↦ polyB c t u₁ w v₁) (g := fun w ↦ polyA c t u₁ w v₁)
      (hdiffB (differentiable_const _) differentiable_id (differentiable_const _))
      (hdiffA (differentiable_const _) differentiable_id (differentiable_const _))
      (fun w hw ↦ polyA_ne_zero c ht hc hu₁ hw (Metric.sphere_subset_closedBall hv₁))
      (fun w hw ↦ h1 hu₁ hw hv₁) hv₀
  have h3 : ∀ {u₁ v₀ v₁ : ℂ}, u₁ ∈ Metric.closedBall (0 : ℂ) 1 →
      v₀ ∈ Metric.closedBall (0 : ℂ) 1 → v₁ ∈ Metric.closedBall (0 : ℂ) 1 →
      ‖polyB c t u₁ v₀ v₁ / polyA c t u₁ v₀ v₁‖ ≤ 1 := fun {u₁ v₀ v₁} hu₁ hv₀ hv₁ ↦
    ratio_norm_le_one_of_sphere (f := fun w ↦ polyB c t u₁ v₀ w) (g := fun w ↦ polyA c t u₁ v₀ w)
      (hdiffB (differentiable_const _) (differentiable_const _) differentiable_id)
      (hdiffA (differentiable_const _) (differentiable_const _) differentiable_id)
      (fun w hw ↦ polyA_ne_zero c ht hc hu₁ hv₀ hw) (fun w hw ↦ h2 hu₁ hv₀ hw) hv₁
  intro y hy; rw [mem_openPolydisc] at hy
  have hy_eq : y = pairVar ![y (false, 0), y (false, 1)] ![y (true, 0), y (true, 1)] := by
    ext ⟨b, i⟩; cases b <;> fin_cases i <;> simp [pairVar_apply]
  rw [hy_eq, eval_genPoly_twoQubitExpMat]
  have hu₁ : y (false, 1) ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using (hy (false, 1)).le
  have hv₀ : y (true, 0) ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using (hy (true, 0)).le
  have hv₁ : y (true, 1) ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using (hy (true, 1)).le
  have hA_ne := polyA_ne_zero c ht hc hu₁ hv₀ hv₁
  have hratio := h3 hu₁ hv₀ hv₁
  rw [norm_div, div_le_one (norm_pos_iff.mpr hA_ne)] at hratio
  have hlt : ‖polyB c t (y (false, 1)) (y (true, 0)) (y (true, 1)) * y (false, 0)‖ <
      ‖polyA c t (y (false, 1)) (y (true, 0)) (y (true, 1))‖ := by
    rw [norm_mul]
    calc _ ≤ ‖polyA c t (y (false, 1)) (y (true, 0)) (y (true, 1))‖ * ‖y (false, 0)‖ :=
          mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _ < ‖polyA c t (y (false, 1)) (y (true, 0)) (y (true, 1))‖ * 1 :=
          mul_lt_mul_of_pos_left (hy (false, 0)) (norm_pos_iff.mpr hA_ne)
      _ = _ := mul_one _
  intro hsum; rw [eq_neg_of_add_eq_zero_right hsum, norm_neg] at hlt; exact lt_irrefl _ hlt

private lemma isZeroFreeOnPolydisc_genPoly_exp_twoQubitBondMat {c : TwoQubitCoupling}
    (hc : Papers.arxiv_2607_10765.IsLeeYang c) {t : ℝ} (ht : 0 ≤ t) :
    IsZeroFreeOnPolydisc (genPoly (NormedSpace.exp (-(t : ℂ) • twoQubitBondMat c))) := by
  let : NormedAlgebra ℚ (QubitMat 2) := TauCeti.normedAlgebraRatOfReal
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using isZeroFreeOnPolydisc_genPoly_one 2
  · let cN : ℕ → TwoQubitCoupling := fun N ↦ { c with wz := c.wz + 1 / ((N : ℝ) + 1) }
    let KN : ℕ → QubitMat 2 := fun N ↦ NormedSpace.exp (-(t : ℂ) • twoQubitBondMat (cN N))
    let K : QubitMat 2 := NormedSpace.exp (-(t : ℂ) • twoQubitBondMat c)
    have hstrict : ∀ N : ℕ, (r₁ (cN N) + r₂ (cN N)) / 2 < (cN N).wz := fun N ↦ by
      have h := (isLeeYang_iff c).mp hc
      have hr : (r₁ c + r₂ c) / 2 ≤ c.wz := by dsimp [r₁, r₂]; linarith
      have hr1 : r₁ (cN N) = r₁ c := rfl
      have hr2 : r₂ (cN N) = r₂ c := rfl
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      rw [hr1, hr2]; dsimp [cN]; linarith
    have hKN_nz : ∀ N : ℕ, ∀ z ∈ openPolydisc (Bool × Fin 2),
        MvPolynomial.eval z (genPoly (KN N)) ≠ 0 := fun N ↦
      isZeroFreeOnPolydisc_iff.mp (isZeroFreeOnPolydisc_genPoly_twoQubit_strict ht_pos (hstrict N))
    have htend_mat : Filter.Tendsto (fun N : ℕ ↦ -(t : ℂ) • twoQubitBondMat (cN N))
        Filter.atTop (𝓝 (-(t : ℂ) • twoQubitBondMat c)) := by
      have heq : ∀ N : ℕ, -(t : ℂ) • twoQubitBondMat (cN N) =
          -(t : ℂ) • twoQubitBondMat c +
            (((t : ℂ) * ((N : ℂ) + 1)⁻¹) • (siteZ 0 * siteZ 1)) := fun N ↦ by
        simp only [twoQubitBondMat_def, cN, Complex.ofReal_add, one_div]
        simp only [smul_add, add_smul, smul_neg, neg_smul, neg_add, smul_smul]
        module
      simp_rw [heq]
      have h0 : Filter.Tendsto (fun N : ℕ ↦ (t : ℂ) * ((N : ℂ) + 1)⁻¹)
          Filter.atTop (𝓝 (0 : ℂ)) := by
        have ht0 : Filter.Tendsto (fun N : ℕ ↦ t * (1 / ((N : ℝ) + 1))) Filter.atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := t)).mul tendsto_one_div_add_atTop_nhds_zero_nat
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht0).congr fun N ↦ by
          simp [one_div]
      simpa using (tendsto_const_nhds (x := -(t : ℂ) • twoQubitBondMat c)).add
        (h0.smul_const (siteZ 0 * siteZ 1))
    have htend_exp : Filter.Tendsto KN Filter.atTop (𝓝 K) :=
      (NormedSpace.exp_continuous.tendsto _).comp htend_mat
    have hcoeff : ∀ m ∈ multilinearSupport 2,
        Filter.Tendsto (fun N ↦ (genPoly (KN N)).coeff m) Filter.atTop
          (𝓝 ((genPoly K).coeff m)) := fun m hm ↦ by
      rw [multilinearSupport_def] at hm
      rcases Finset.mem_image.mp hm with ⟨⟨x, z⟩, _, rfl⟩
      simp_rw [genPoly_coeff]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa using Matrix.norm_apply_le_l2_opNorm (KN N - K) x z)
        (tendsto_iff_norm_sub_tendsto_zero.mp htend_exp)
    have hK_ne : genPoly K ≠ 0 := by
      intro h0
      rw [genPoly_eq_zero_iff] at h0
      rcases Matrix.isUnit_exp (-(t : ℂ) • twoQubitBondMat c) with ⟨u, hu_eq⟩
      have h1 : (1 : QubitMat 2) = 0 := by
        rw [show (1 : QubitMat 2) = K * ↑u⁻¹ by
          change (u : QubitMat 2) = K at hu_eq; rw [← hu_eq, Units.mul_inv], h0, zero_mul]
      simpa using congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
    rw [isZeroFreeOnPolydisc_iff]
    exact (MvPolynomial.eq_zero_or_forall_eval_ne_zero_of_support_subset
      (isOpen_openPolydisc (Bool × Fin 2)) (isPreconnected_openPolydisc (Bool × Fin 2))
      (Filter.Eventually.of_forall fun N ↦ genPoly_support_subset (KN N))
      (genPoly_support_subset K) hcoeff
      (Filter.Eventually.of_forall hKN_nz).frequently).resolve_left hK_ne

/-- Lee-Yang zero-freeness of the 2-qubit bond Trotter half-step generating polynomial. -/
theorem isZeroFreeOnPolydisc_genPoly_twoQubitHalfStep {c : TwoQubitCoupling}
    (hc : Papers.arxiv_2607_10765.IsLeeYang c) {ε : ℝ} (hε : 0 ≤ ε) :
    IsZeroFreeOnPolydisc (genPoly (twoQubitHalfStep c ε)) := by
  rw [twoQubitHalfStep_def,
    show (-(ε / 2 : ℂ)) = -((ε / 2 : ℝ) : ℂ) from by push_cast; rfl]
  exact isZeroFreeOnPolydisc_genPoly_exp_twoQubitBondMat hc (by linarith)

end TwoQubitZeroFree

section EmbeddingAndHalfStep

variable {n : ℕ}

/-- Canonical embedding of a 2-qubit matrix into an `n`-qubit system along `b : TwoQubitBond n`. -/
def embedTwoQubit (b : TwoQubitBond n) (M : QubitMat 2) : QubitMat n :=
  Matrix.of fun x z ↦
    if ∀ k : Fin n, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k
    then M ![x b.site₁, x b.site₂] ![z b.site₁, z b.site₂]
    else 0

/-- Definitional unfolding of `embedTwoQubit`. -/
theorem embedTwoQubit_def (b : TwoQubitBond n) (M : QubitMat 2) :
    embedTwoQubit b M =
      Matrix.of fun x z ↦
        if ∀ k : Fin n, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k
        then M ![x b.site₁, x b.site₂] ![z b.site₁, z b.site₂]
        else 0 := by
  rw [embedTwoQubit]

/-- Entry evaluation of `embedTwoQubit`. -/
@[simp]
theorem embedTwoQubit_apply (b : TwoQubitBond n) (M : QubitMat 2) (x z : Fin n → Bool) :
    embedTwoQubit b M x z =
      if ∀ k : Fin n, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k
      then M ![x b.site₁, x b.site₂] ![z b.site₁, z b.site₂]
      else 0 := by
  rw [embedTwoQubit_def, Matrix.of_apply]

private lemma eq_of_bond_agree (b : TwoQubitBond n) {x z : Fin n → Bool}
    (h1 : ∀ k : Fin n, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k)
    (h2 : ![x b.site₁, x b.site₂] = ![z b.site₁, z b.site₂]) : x = z :=
  funext fun k ↦ if hk1 : k = b.site₁ then hk1 ▸ congrArg (· 0) h2
    else if hk2 : k = b.site₂ then hk2 ▸ congrArg (· 1) h2 else h1 k hk1 hk2

private lemma embedTwoQubit_one (b : TwoQubitBond n) :
    embedTwoQubit b (1 : QubitMat 2) = 1 := by
  ext x z; rw [embedTwoQubit_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [Matrix.one_apply_ne hxz]; split_ifs with h
    · exact Matrix.one_apply_ne fun heq ↦ hxz (eq_of_bond_agree b h heq)
    · rfl

private lemma embedTwoQubit_add (b : TwoQubitBond n) (A B : QubitMat 2) :
    embedTwoQubit b (A + B) = embedTwoQubit b A + embedTwoQubit b B := by
  ext x z; simp only [embedTwoQubit_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma embedTwoQubit_smul (b : TwoQubitBond n) (c : ℂ) (A : QubitMat 2) :
    embedTwoQubit b (c • A) = c • embedTwoQubit b A := by
  ext x z; simp only [embedTwoQubit_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma embedTwoQubit_mul (b : TwoQubitBond n) (A B : QubitMat 2) :
    embedTwoQubit b (A * B) = embedTwoQubit b A * embedTwoQubit b B := by
  ext x z
  rw [embedTwoQubit_apply]; nth_rw 2 [Matrix.mul_apply]
  by_cases hsame : ∀ k : Fin n, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsame h]
    let f : (Fin 2 → Bool) → (Fin n → Bool) := fun p k ↦
      if k = b.site₁ then p 0 else if k = b.site₂ then p 1 else x k
    have hf_inj : Function.Injective f := fun p₁ p₂ hp ↦ by
      ext i; fin_cases i
      · simpa [f] using congrFun hp b.site₁
      · simpa [f, b.ne.symm] using congrFun hp b.site₂
    have hsum_range : (∑ y : Fin n → Bool, embedTwoQubit b A x y * embedTwoQubit b B y z) =
        ∑ y ∈ Finset.univ.image f, embedTwoQubit b A x y * embedTwoQubit b B y z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      have hnot : ¬ (∀ k : Fin n, k ≠ b.site₁ → k ≠ b.site₂ → x k = y k) := fun hxy ↦
        hy (Finset.mem_image.mpr ⟨![y b.site₁, y b.site₂], Finset.mem_univ _, funext fun k ↦ by
          by_cases hk1 : k = b.site₁
          · subst hk1; simp [f]
          · by_cases hk2 : k = b.site₂
            · subst hk2; simp [f, hk1]
            · simp [f, hk1, hk2, hxy k hk1 hk2]⟩)
      simp [embedTwoQubit_apply, hnot]
    rw [hsum_range, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hxf : ∀ k, k ≠ b.site₁ → k ≠ b.site₂ → x k = f p k := fun k h1 h2 ↦ by simp [f, h1, h2]
    have hfz : ∀ k, k ≠ b.site₁ → k ≠ b.site₂ → f p k = z k := fun k h1 h2 ↦
      (hxf k h1 h2).symm.trans (hsame k h1 h2)
    have hproj : ![f p b.site₁, f p b.site₂] = p := by
      ext i; fin_cases i <;> simp [f, b.ne.symm]
    rw [embedTwoQubit_apply, embedTwoQubit_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hxf h,
      ite_eq_left_iff.mpr fun h ↦ absurd hfz h, hproj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsame]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    push Not at hsame; rcases hsame with ⟨k, hk1, hk2, hxk⟩
    by_cases hxy : x k = y k
    · have hnot : ¬ (∀ k', k' ≠ b.site₁ → k' ≠ b.site₂ → y k' = z k') :=
        fun h ↦ hxk (hxy.trans (h k hk1 hk2))
      simp [embedTwoQubit_apply, hnot]
    · have hnot : ¬ (∀ k', k' ≠ b.site₁ → k' ≠ b.site₂ → x k' = y k') :=
        fun h ↦ hxy (h k hk1 hk2)
      simp [embedTwoQubit_apply, hnot]

private noncomputable def embedTwoQubitRingHom (b : TwoQubitBond n) :
    QubitMat 2 →+* QubitMat n where
  toFun := embedTwoQubit b
  map_one' := embedTwoQubit_one b
  map_mul' := embedTwoQubit_mul b
  map_zero' := by ext x z; simp
  map_add' := embedTwoQubit_add b

private lemma continuous_embedTwoQubit (b : TwoQubitBond n) :
    Continuous (embedTwoQubitRingHom b) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := embedTwoQubit b, map_add' := embedTwoQubit_add b, map_smul' := embedTwoQubit_smul b }

private def bondSite (b : TwoQubitBond n) : Fin 2 → Fin n := ![b.site₁, b.site₂]

private lemma embedTwoQubit_siteZ (b : TwoQubitBond n) (p : Fin 2) :
    embedTwoQubit b (siteZ p) = siteZ (bondSite b p) := by
  ext x z; rw [embedTwoQubit_apply, siteZ_apply, siteZ_apply]
  by_cases hxz : x = z
  · subst hxz; fin_cases p <;> simp [bondSite]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxz]; split_ifs with h1 h2
    · exact absurd (eq_of_bond_agree b h1 h2) hxz
    · rfl
    · rfl

private lemma embedTwoQubit_flip_iff (b : TwoQubitBond n) (p : Fin 2) (x z : Fin n → Bool) :
    ((∀ k, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k) ∧
      QuantumInformation.bitFlip p ![x b.site₁, x b.site₂] = ![z b.site₁, z b.site₂]) ↔
      QuantumInformation.bitFlip (bondSite b p) x = z := by
  constructor
  · rintro ⟨hsame, hflip⟩; ext k
    by_cases hk1 : k = b.site₁
    · subst hk1; have h0 := congrArg (fun f : Fin 2 → Bool ↦ f 0) hflip
      fin_cases p <;> simpa [bondSite, QuantumInformation.bitFlip_apply, b.ne] using h0
    · by_cases hk2 : k = b.site₂
      · subst hk2; have h1 := congrArg (fun f : Fin 2 → Bool ↦ f 1) hflip
        fin_cases p <;> simpa [bondSite, QuantumInformation.bitFlip_apply, b.ne.symm] using h1
      · fin_cases p <;> simp [bondSite, QuantumInformation.bitFlip_apply, hk1, hk2, hsame k hk1 hk2]
  · rintro rfl
    refine ⟨fun k hk1 hk2 ↦ ?_, ?_⟩
    · fin_cases p <;> simp [bondSite, QuantumInformation.bitFlip_ne _ hk1,
        QuantumInformation.bitFlip_ne _ hk2]
    · ext i; fin_cases p <;> fin_cases i <;>
        simp [bondSite, QuantumInformation.bitFlip_apply, b.ne, b.ne.symm]

private lemma embedTwoQubit_siteX (b : TwoQubitBond n) (p : Fin 2) :
    embedTwoQubit b (siteX p) = siteX (bondSite b p) := by
  ext x z; rw [embedTwoQubit_apply, siteX_apply, siteX_apply]
  have hiff := embedTwoQubit_flip_iff b p x z
  by_cases h1 : ∀ k, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k <;>
    by_cases h2 : QuantumInformation.bitFlip p ![x b.site₁, x b.site₂] =
      ![z b.site₁, z b.site₂] <;>
    by_cases h3 : QuantumInformation.bitFlip (bondSite b p) x = z <;> simp_all

private lemma embedTwoQubit_siteY (b : TwoQubitBond n) (p : Fin 2) :
    embedTwoQubit b (siteY p) = siteY (bondSite b p) := by
  ext x z; rw [embedTwoQubit_apply, siteY_apply, siteY_apply]
  have hiff := embedTwoQubit_flip_iff b p x z
  have hx : ![x b.site₁, x b.site₂] p = x (bondSite b p) := by fin_cases p <;> rfl
  by_cases h1 : ∀ k, k ≠ b.site₁ → k ≠ b.site₂ → x k = z k <;>
    by_cases h2 : QuantumInformation.bitFlip p ![x b.site₁, x b.site₂] =
      ![z b.site₁, z b.site₂] <;>
    by_cases h3 : QuantumInformation.bitFlip (bondSite b p) x = z <;> simp_all

private lemma embedTwoQubit_twoQubitHalfStep (b : TwoQubitBond n) (ε : ℝ) :
    embedTwoQubit b (twoQubitHalfStep b.coupling ε) = bondHalfStep b ε := by
  let : NormedAlgebra ℚ (QubitMat 2) := TauCeti.normedAlgebraRatOfReal
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  rw [twoQubitHalfStep_def, bondHalfStep_def]
  change (embedTwoQubitRingHom b) (NormedSpace.exp (-(ε / 2 : ℂ) • twoQubitBondMat b.coupling)) = _
  rw [NormedSpace.map_exp (embedTwoQubitRingHom b) (continuous_embedTwoQubit b)]
  dsimp [embedTwoQubitRingHom]
  rw [embedTwoQubit_smul, twoQubitBondMat_def, bondHamiltonian_def]
  simp only [embedTwoQubit_add, embedTwoQubit_smul, embedTwoQubit_mul,
    embedTwoQubit_siteZ, embedTwoQubit_siteX, embedTwoQubit_siteY]
  rfl

private lemma prod_one_add_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    (∏ i : ι, (1 + f i)) = ∑ r : ι → Bool, ∏ i : ι, if r i then f i else 1 := by
  have hterm : ∀ i : ι, 1 + f i = ∑ b : Bool, if b then f i else 1 := fun i ↦ by
    rw [Fintype.sum_bool]; simp [add_comm]
  simp_rw [hterm, Fintype.prod_sum]

private lemma isZeroFreeOnPolydisc_genPoly_embedTwoQubit (b : TwoQubitBond n) {K : QubitMat 2}
    (hK : IsZeroFreeOnPolydisc (genPoly K)) :
    IsZeroFreeOnPolydisc (genPoly (embedTwoQubit b K)) := by
  rw [isZeroFreeOnPolydisc_iff] at hK ⊢
  intro y hy
  rw [mem_openPolydisc] at hy
  let u : Fin n → ℂ := fun i ↦ y (false, i)
  let v : Fin n → ℂ := fun i ↦ y (true, i)
  have hy_pair : y = pairVar u v := by ext ⟨c, i⟩; cases c <;> simp [pairVar_apply, u, v]
  rw [hy_pair, eval_genPoly_pair]
  let Rest := {k : Fin n // k ≠ b.site₁ ∧ k ≠ b.site₂}
  let e : (Fin n → Bool) ≃ (Fin 2 → Bool) × (Rest → Bool) :=
    { toFun := fun x ↦ (![x b.site₁, x b.site₂], fun k ↦ x k.1)
      invFun := fun p k ↦ if h1 : k = b.site₁ then p.1 0
        else if h2 : k = b.site₂ then p.1 1 else p.2 ⟨k, h1, h2⟩
      left_inv := fun x ↦ funext fun k ↦ by
        by_cases h1 : k = b.site₁
        · subst h1; simp
        · by_cases h2 : k = b.site₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨p, r⟩ ↦ Prod.ext
        (by ext i; fin_cases i <;> simp [b.ne.symm])
        (funext fun ⟨k, hk1, hk2⟩ ↦ by simp [hk1, hk2]) }
  have hf_split : ∀ (p : Fin 2 → Bool) (r : Rest → Bool) (w : Fin n → ℂ),
      (∏ i : Fin n, if e.symm (p, r) i then w i else 1) =
        (if p 0 then w b.site₁ else 1) * (if p 1 then w b.site₂ else 1) *
          ∏ k : Rest, if r k then w k.1 else 1 := fun p r w ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b.site₁),
      ← Finset.mul_prod_erase (Finset.univ.erase b.site₁) _
        (Finset.mem_erase.mpr ⟨b.ne.symm, Finset.mem_univ b.site₂⟩), ← mul_assoc]
    congr 1
    · congr 1 <;> simp [e, b.ne.symm]
    · let e' : Rest ≃ ↥((Finset.univ.erase b.site₁).erase b.site₂) :=
        { toFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2.2,
            Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩⟩
          invFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1,
            (Finset.mem_erase.mp k.2).1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_coe_sort]
      exact (Fintype.prod_equiv e'
        (fun k : Rest ↦ if r k then w k.1 else 1)
        (fun k ↦ if e.symm (p, r) k.1 then w k.1 else 1)
        fun k ↦ by dsimp [e', e]; simp [k.2.1, k.2.2]).symm
  have hsame_iff : ∀ (p₁ p₂ : Fin 2 → Bool) (r₁ r₂ : Rest → Bool),
      (∀ k, k ≠ b.site₁ → k ≠ b.site₂ → e.symm (p₁, r₁) k = e.symm (p₂, r₂) k) ↔ r₁ = r₂ :=
    fun p₁ p₂ r₁ r₂ ↦ ⟨fun h ↦ funext fun ⟨k, h1, h2⟩ ↦ by simpa [e, h1, h2] using h k h1 h2,
      fun h k h1 h2 ↦ by subst h; simp [e, h1, h2]⟩
  have hfactor :
      (∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
        embedTwoQubit b K x z * (∏ i : Fin n, if x i then u i else 1) *
          (∏ i : Fin n, if z i then v i else 1)) =
      (∏ k : Rest, (1 + u k.1 * v k.1)) *
        MvPolynomial.eval (pairVar ![u b.site₁, u b.site₂] ![v b.site₁, v b.site₂])
          (genPoly K) := by
    let F (x z : Fin n → Bool) : ℂ :=
      embedTwoQubit b K x z * (∏ i : Fin n, if x i then u i else 1) *
        (∏ i : Fin n, if z i then v i else 1)
    let g (p₁ p₂ : Fin 2 → Bool) : ℂ :=
      K p₁ p₂ * (if p₁ 0 then u b.site₁ else 1) * (if p₁ 1 then u b.site₂ else 1) *
        ((if p₂ 0 then v b.site₁ else 1) * (if p₂ 1 then v b.site₂ else 1))
    have hsum₁ : (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, F x z) =
        ∑ q₁ : (Fin 2 → Bool) × (Rest → Bool), ∑ q₂ : (Fin 2 → Bool) × (Rest → Bool),
          F (e.symm q₁) (e.symm q₂) :=
      (Fintype.sum_equiv e (fun x ↦ ∑ z, F x z) (fun q₁ ↦ ∑ z, F (e.symm q₁) z)
        fun _ ↦ by simp).trans (Finset.sum_congr rfl fun q₁ _ ↦
          Fintype.sum_equiv e (F (e.symm q₁)) (fun q₂ ↦ F (e.symm q₁) (e.symm q₂))
            fun _ ↦ by simp)
    rw [hsum₁, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (p₁ : Fin 2 → Bool) (r₁ : Rest → Bool),
        (∑ p₂ : Fin 2 → Bool, ∑ r₂ : Rest → Bool, F (e.symm (p₁, r₁)) (e.symm (p₂, r₂))) =
        (∏ k : Rest, if r₁ k then u k.1 * v k.1 else 1) * ∑ p₂ : Fin 2 → Bool, g p₁ p₂ :=
      fun p₁ r₁ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Finset.sum_eq_single r₁ _ (fun hr₁ ↦ absurd (Finset.mem_univ r₁) hr₁)]
      · have hp1 : ![e.symm (p₁, r₁) b.site₁, e.symm (p₁, r₁) b.site₂] = p₁ := by
          ext i; fin_cases i <;> simp [e, b.ne.symm]
        have hp2 : ![e.symm (p₂, r₁) b.site₁, e.symm (p₂, r₁) b.site₂] = p₂ := by
          ext i; fin_cases i <;> simp [e, b.ne.symm]
        dsimp only [F, g]
        rw [embedTwoQubit_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd ((hsame_iff _ _ _ _).mpr rfl) h,
          hp1, hp2, hf_split, hf_split]
        have hmul_uv : (∏ k : Rest, if r₁ k then u k.1 else 1) *
            (∏ k : Rest, if r₁ k then v k.1 else 1) =
            ∏ k : Rest, if r₁ k then u k.1 * v k.1 else 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦ by cases r₁ k <;> simp
        calc _ = ((∏ k : Rest, if r₁ k then u k.1 else 1) *
              (∏ k : Rest, if r₁ k then v k.1 else 1)) * g p₁ p₂ := by dsimp [g]; ring
          _ = _ := by rw [hmul_uv]
      · intro r₂ _ hr₂; dsimp only [F]
        rw [embedTwoQubit_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd ((hsame_iff _ _ _ _).mp h) hr₂.symm]; simp
    simp_rw [hinner]; rw [Finset.sum_comm]
    have hsep : (∑ r₁ : Rest → Bool, ∑ p₁ : Fin 2 → Bool,
          (∏ k : Rest, if r₁ k then u k.1 * v k.1 else 1) * ∑ p₂ : Fin 2 → Bool, g p₁ p₂) =
        (∑ r₁ : Rest → Bool, ∏ k : Rest, if r₁ k then u k.1 * v k.1 else 1) *
          ∑ p₁ : Fin 2 → Bool, ∑ p₂ : Fin 2 → Bool, g p₁ p₂ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsep, prod_one_add_fintype, eval_genPoly_pair]
    congr 1; refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    simp [g, Fin.prod_univ_two]; ring
  rw [hfactor]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ hk ↦ ?_) ?_
  · have hnorm : ‖u k.1 * v k.1‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hy (false, k.1)).le (norm_nonneg _)).trans_lt
        (by simpa using hy (true, k.1))
    rw [eq_neg_of_add_eq_zero_right hk, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  · refine hK _ (pairVar_mem_openPolydisc (fun i ↦ ?_) (fun i ↦ ?_))
    · fin_cases i <;> [exact hy (false, b.site₁); exact hy (false, b.site₂)]
    · fin_cases i <;> [exact hy (true, b.site₁); exact hy (true, b.site₂)]

/-- Lee-Yang zero-freeness of a single `n`-qubit bond half-step `bondHalfStep b ε`. -/
theorem isZeroFreeOnPolydisc_genPoly_bondHalfStep (b : TwoQubitBond n)
    (hb : Papers.arxiv_2607_10765.IsLeeYang b.coupling) {ε : ℝ} (hε : 0 ≤ ε) :
    IsZeroFreeOnPolydisc (genPoly (bondHalfStep b ε)) := by
  rw [← embedTwoQubit_twoQubitHalfStep b ε]
  exact isZeroFreeOnPolydisc_genPoly_embedTwoQubit b
    (isZeroFreeOnPolydisc_genPoly_twoQubitHalfStep hb hε)

/-- Lee-Yang zero-freeness of the Trotter half-step `trotterHalfStep sys ε`. -/
theorem isZeroFreeOnPolydisc_genPoly_trotterHalfStep {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {ε : ℝ} (hε : 0 ≤ ε) :
    IsZeroFreeOnPolydisc (genPoly (trotterHalfStep sys ε)) := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  rw [trotterHalfStep_def]
  suffices h : ∀ bs : List (TwoQubitBond n),
      (∀ b ∈ bs, Papers.arxiv_2607_10765.IsLeeYang b.coupling) →
      IsUnit (bs.map fun b ↦ bondHalfStep b ε).prod ∧
        IsZeroFreeOnPolydisc (genPoly (bs.map fun b ↦ bondHalfStep b ε).prod) from
    (h sys.bonds (sys.isLeeYang_iff.mp hsys)).2
  intro bs hbs
  induction bs with
  | nil => exact ⟨isUnit_one, by simpa using isZeroFreeOnPolydisc_genPoly_one n⟩
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hb_unit : IsUnit (bondHalfStep b ε) := by rw [bondHalfStep_def]; exact Matrix.isUnit_exp _
    have ih' := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    exact ⟨hb_unit.mul ih'.1, isZeroFreeOnPolydisc_genPoly_mul hb_unit ih'.1
      (isZeroFreeOnPolydisc_genPoly_bondHalfStep b (hbs b List.mem_cons_self) hε) ih'.2⟩

end EmbeddingAndHalfStep

section AsanoMorphismAndZeroFree

variable {n : ℕ}

private def nextLayer (M : ℕ) (hM : 0 < M) (m : Fin M) : Fin M :=
  ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩

private def prevLayer (M : ℕ) (hM : 0 < M) (m : Fin M) : Fin M :=
  ⟨(m.val + M - 1) % M, Nat.mod_lt _ hM⟩

private lemma nextLayer_prevLayer {M : ℕ} (hM : 0 < M) (m : Fin M) :
    nextLayer M hM (prevLayer M hM m) = m := by
  ext; simp only [nextLayer, prevLayer]
  rw [Nat.mod_add_mod, show m.val + M - 1 + 1 = m.val + M by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]

private lemma prevLayer_nextLayer {M : ℕ} (hM : 0 < M) (m : Fin M) :
    prevLayer M hM (nextLayer M hM m) = m := by
  ext; simp only [nextLayer, prevLayer]
  rw [show (m.val + 1) % M + M - 1 = (m.val + 1) % M + (M - 1) by omega, Nat.mod_add_mod,
    show m.val + 1 + (M - 1) = m.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]

private lemma prevLayer_injective {M : ℕ} (hM : 0 < M) : Function.Injective (prevLayer M hM) :=
  fun _ _ h ↦ by
    have h' := congrArg (nextLayer M hM) h
    rwa [nextLayer_prevLayer, nextLayer_prevLayer] at h'

/-- Variable embedding sending layer-`m` bra/ket variables of `genPoly (Lᴴ * L)` into
`Fin 3 × Fin M × Fin n`. -/
def trotterLayerIdx (M n : ℕ) (m : Fin M) (p : Bool × Fin n) : Fin 3 × Fin M × Fin n :=
  if p.1 then (1, m, p.2) else (0, m, p.2)

/-- Definitional unfolding of `trotterLayerIdx`. -/
theorem trotterLayerIdx_def (M n : ℕ) (m : Fin M) (p : Bool × Fin n) :
    trotterLayerIdx M n m p = if p.1 then (1, m, p.2) else (0, m, p.2) := by
  rw [trotterLayerIdx]

private lemma trotterLayerIdx_injective (M n : ℕ) (m : Fin M) :
    Function.Injective (trotterLayerIdx M n m) := by
  intro ⟨b₁, _⟩ ⟨b₂, _⟩ h
  cases b₁ <;> cases b₂ <;> simp only [trotterLayerIdx_def, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq] at h
  · exact Prod.ext rfl h.2.2
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact Prod.ext rfl h.2.2

/-- List of contraction triples `((0, m, j), (1, prev m, j), (2, m, j))` over `Fin M × Fin n`. -/
def trotterContractionList (M n : ℕ) (hM : 0 < M) :
    List ((Fin 3 × Fin M × Fin n) × (Fin 3 × Fin M × Fin n) × (Fin 3 × Fin M × Fin n)) :=
  ((List.finRange M).flatMap fun m ↦ (List.finRange n).map fun j ↦ (m, j)).map fun p ↦
    ((0, p.1, p.2), (1, ⟨(p.1.val + M - 1) % M, Nat.mod_lt _ hM⟩, p.2), (2, p.1, p.2))

/-- Definitional unfolding of `trotterContractionList`. -/
theorem trotterContractionList_def (M n : ℕ) (hM : 0 < M) :
    trotterContractionList M n hM =
      ((List.finRange M).flatMap fun m ↦ (List.finRange n).map fun j ↦ (m, j)).map fun p ↦
        ((0, p.1, p.2), (1, ⟨(p.1.val + M - 1) % M, Nat.mod_lt _ hM⟩, p.2), (2, p.1, p.2)) := by
  rw [trotterContractionList]

/-- Contracted `M`-layer Suzuki-Fisher generating polynomial representing `trotterPartFn`. -/
noncomputable def trotterContractedPoly (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (hM : 0 < M) : MvPolynomial (Fin 3 × Fin M × Fin n) ℂ :=
  contractList (trotterContractionList M n hM)
    (∏ m : Fin M, MvPolynomial.rename (trotterLayerIdx M n m)
      (genPoly ((trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε)))

/-- Definitional unfolding of `trotterContractedPoly`. -/
theorem trotterContractedPoly_def (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) (hM : 0 < M) :
    trotterContractedPoly sys ε M hM =
      contractList (trotterContractionList M n hM)
        (∏ m : Fin M, MvPolynomial.rename (trotterLayerIdx M n m)
          (genPoly ((trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε))) := by
  rw [trotterContractedPoly]

private lemma mem_trotterContractionList {M n : ℕ} (hM : 0 < M) (m : Fin M) (j : Fin n) :
    (((0 : Fin 3), m, j), ((1 : Fin 3), prevLayer M hM m, j), ((2 : Fin 3), m, j)) ∈
      trotterContractionList M n hM := by
  rw [trotterContractionList_def]
  exact List.mem_map.mpr ⟨(m, j), List.mem_flatMap.mpr ⟨m, List.mem_finRange m,
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩, rfl⟩

private lemma trotterContractionList_nodup (M n : ℕ) (hM : 0 < M) :
    ((trotterContractionList M n hM).flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup := by
  have hnodup :
      ((List.finRange M).flatMap fun m ↦ (List.finRange n).map fun j ↦ (m, j)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ ↦ (List.nodup_finRange n).map fun _ _ h ↦ (Prod.ext_iff.mp h).2, ?_⟩
    refine (List.nodup_finRange M).pairwise_of_forall_ne fun m₁ _ m₂ _ hne p hp₁ hp₂ ↦ ?_
    rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨j₂, _, h⟩
    exact hne (Prod.ext_iff.mp h).1.symm
  rw [trotterContractionList_def]
  exact nodup_flatMap_triple_map hnodup
    (fun p ↦ (0, p.1, p.2)) (fun p ↦ (1, prevLayer M hM p.1, p.2)) (fun p ↦ (2, p.1, p.2))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (prevLayer_injective hM h.2.1) h.2.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2)
    (by simp) (by simp) (by simp)

private noncomputable def jointLayerMono (M n : ℕ)
    (x z : Fin M → (Fin n → Bool)) : (Fin 3 × Fin M × Fin n) →₀ ℕ :=
  ∑ m : Fin M, Finsupp.mapDomain (trotterLayerIdx M n m) (basisMonomial (x m) (z m))

private lemma jointLayerMono_apply_layer (M n : ℕ) (x z : Fin M → (Fin n → Bool))
    (c : Bool) (m : Fin M) (j : Fin n) :
    jointLayerMono M n x z (trotterLayerIdx M n m (c, j)) =
      if (if c then z m j else x m j) then 1 else 0 := by
  rw [jointLayerMono, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single m]
  · rw [Finsupp.mapDomain_apply_of_injective (trotterLayerIdx_injective M n m)]
    cases c <;> simp [basisMonomial_apply_false, basisMonomial_apply_true]
  · intro m' _ hm'
    refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨c', _⟩, h⟩ ↦ ?_
    cases c <;> cases c' <;> simp only [trotterLayerIdx_def, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at h
    · exact hm' h.2.1
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact hm' h.2.1
  · exact fun hm ↦ absurd (Finset.mem_univ m) hm

private lemma jointLayerMono_apply_zero (M n : ℕ) (x z : Fin M → (Fin n → Bool))
    (m : Fin M) (j : Fin n) : jointLayerMono M n x z (0, m, j) = if x m j then 1 else 0 := by
  simpa [trotterLayerIdx_def] using jointLayerMono_apply_layer M n x z false m j

private lemma jointLayerMono_apply_one (M n : ℕ) (x z : Fin M → (Fin n → Bool))
    (m : Fin M) (j : Fin n) : jointLayerMono M n x z (1, m, j) = if z m j then 1 else 0 := by
  simpa [trotterLayerIdx_def] using jointLayerMono_apply_layer M n x z true m j

private lemma jointLayerMono_apply_two (M n : ℕ) (x z : Fin M → (Fin n → Bool))
    (m : Fin M) (j : Fin n) : jointLayerMono M n x z (2, m, j) = 0 := by
  rw [jointLayerMono, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun _ _ ↦ Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨c, _⟩, h⟩ ↦ by
    cases c <;> simp [trotterLayerIdx_def] at h

private lemma jointLayerMono_le_one (M n : ℕ) (x z : Fin M → (Fin n → Bool))
    (a : Fin 3 × Fin M × Fin n) : jointLayerMono M n x z a ≤ 1 := by
  rcases a with ⟨s, m, j⟩; fin_cases s
  · change jointLayerMono M n x z (0, m, j) ≤ 1; rw [jointLayerMono_apply_zero]; split_ifs <;> simp
  · change jointLayerMono M n x z (1, m, j) ≤ 1; rw [jointLayerMono_apply_one]; split_ifs <;> simp
  · change jointLayerMono M n x z (2, m, j) ≤ 1; rw [jointLayerMono_apply_two]; simp

private lemma prod_rename_genPoly_eq (M : ℕ) (Q : QubitMat n) :
    (∏ m : Fin M, MvPolynomial.rename (trotterLayerIdx M n m) (genPoly Q)) =
      ∑ x : Fin M → (Fin n → Bool), ∑ z : Fin M → (Fin n → Bool),
        MvPolynomial.monomial (jointLayerMono M n x z) (∏ m : Fin M, Q (x m) (z m)) := by
  have hterm : ∀ m : Fin M,
      MvPolynomial.rename (trotterLayerIdx M n m) (genPoly Q) =
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          MvPolynomial.monomial
            (Finsupp.mapDomain (trotterLayerIdx M n m) (basisMonomial p.1 p.2)) (Q p.1 p.2) := by
    intro m; rw [genPoly_def, map_sum]
    simp_rw [map_sum, MvPolynomial.rename_monomial]; exact (Fintype.sum_prod_type' _).symm
  simp_rw [hterm, Fintype.prod_sum]
  let e : (Fin M → (Fin n → Bool) × (Fin n → Bool)) ≃
      (Fin M → (Fin n → Bool)) × (Fin M → (Fin n → Bool)) :=
    { toFun := fun f ↦ (fun m ↦ (f m).1, fun m ↦ (f m).2), invFun := fun p m ↦ (p.1 m, p.2 m)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ MvPolynomial.monomial (jointLayerMono M n p.1 p.2)
      (∏ m : Fin M, Q (p.1 m) (p.2 m))) fun f ↦ ?_]
  · exact Fintype.sum_prod_type _
  · have hprod : ∀ s : Finset (Fin M),
        (∏ m ∈ s, MvPolynomial.monomial
          (Finsupp.mapDomain (trotterLayerIdx M n m) (basisMonomial (f m).1 (f m).2))
          (Q (f m).1 (f m).2)) =
        MvPolynomial.monomial
          (∑ m ∈ s, Finsupp.mapDomain (trotterLayerIdx M n m) (basisMonomial (f m).1 (f m).2))
          (∏ m ∈ s, Q (f m).1 (f m).2) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert m s hm ih =>
        rw [Finset.prod_insert hm, ih, MvPolynomial.monomial_mul_monomial,
          Finset.sum_insert hm, Finset.prod_insert hm]
    exact hprod Finset.univ

/-- Representation of `trotterPartFn sys ε M y` (`0 < M`) as an evaluation of the contracted
`M`-layer Suzuki-Fisher generating polynomial `trotterContractedPoly`. -/
theorem trotterPartFn_eq_eval_contracted (sys : TwoQubitSystem n) (ε : ℝ) {M : ℕ} (hM : 0 < M)
    (y : Fin n → Fin M → ℂ) :
    trotterPartFn sys ε M y =
      MvPolynomial.eval (fun p : Fin 3 × Fin M × Fin n ↦ if p.1 = 2 then y p.2.2 p.2.1 else 0)
        (trotterContractedPoly sys ε M hM) := by
  let Q := (trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε
  let L := trotterContractionList M n hM
  let w : Fin 3 × Fin M × Fin n → ℂ := fun p ↦ if p.1 = 2 then y p.2.2 p.2.1 else 0
  have hL_nodup := trotterContractionList_nodup M n hM
  have hmem : ∀ m j, (((0 : Fin 3), m, j), ((1 : Fin 3), prevLayer M hM m, j),
      ((2 : Fin 3), m, j)) ∈ L := fun m j ↦ mem_trotterContractionList hM m j
  rw [trotterPartFn_eq_sum_prod hM y (trotterHalfStep_mul_inv sys ε)
    (trotterHalfStepInv_mul sys ε), trotterContractedPoly_def, prod_rename_genPoly_eq M Q,
    contractList_sum]
  simp_rw [contractList_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let zx : Fin M → (Fin n → Bool) := fun m ↦ x (nextLayer M hM m)
  have hw0 : ∀ z t, t ∈ L → jointLayerMono M n x z t.2.2 = 0 := fun z t ht ↦ by
    dsimp [L] at ht; rw [trotterContractionList_def] at ht
    rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
    exact jointLayerMono_apply_two M n x z p.1 p.2
  rw [Finset.sum_eq_single zx]
  · have hcond : ∀ t ∈ L, jointLayerMono M n x zx t.1 = jointLayerMono M n x zx t.2.1 := by
      intro t ht; dsimp [L] at ht; rw [trotterContractionList_def] at ht
      rcases List.mem_map.mp ht with ⟨⟨m, j⟩, _, rfl⟩
      change jointLayerMono M n x zx (0, m, j) = jointLayerMono M n x zx (1, prevLayer M hM m, j)
      rw [jointLayerMono_apply_zero, jointLayerMono_apply_one]; simp [zx, nextLayer_prevLayer]
    rw [contractList_monomial_eq L (jointLayerMono M n x zx) _ hL_nodup
      (jointLayerMono_le_one M n x zx) (hw0 zx), ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hdeg := contractDeg_spec L (jointLayerMono M n x zx) hL_nodup
      (jointLayerMono_le_one M n x zx) (hw0 zx) hcond
    rw [MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp),
      Fintype.prod_prod_type, Fin.prod_univ_three]
    have h0 : (∏ p : Fin M × Fin n, w (0, p) ^ contractDeg L (jointLayerMono M n x zx) (0, p)) =
        1 := Finset.prod_eq_one fun ⟨m, j⟩ _ ↦ by rw [(hdeg.1 _ (hmem m j)).1, pow_zero]
    have h1 : (∏ p : Fin M × Fin n, w (1, p) ^ contractDeg L (jointLayerMono M n x zx) (1, p)) =
        1 := Finset.prod_eq_one fun ⟨m, j⟩ _ ↦ by
      have hpr := (hdeg.1 _ (hmem (nextLayer M hM m) j)).2.1
      dsimp at hpr; rw [prevLayer_nextLayer] at hpr; rw [hpr, pow_zero]
    have h2 : (∏ p : Fin M × Fin n, w (2, p) ^ contractDeg L (jointLayerMono M n x zx) (2, p)) =
        ∏ m : Fin M, ∏ j : Fin n, if x m j then y j m else 1 := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      have hwdeg := (hdeg.1 _ (hmem m j)).2.2
      dsimp at hwdeg; rw [hwdeg, jointLayerMono_apply_zero]
      cases x m j <;> simp [w]
    rw [h0, h1, h2, one_mul, one_mul]
    change (∏ m : Fin M, Q (x m) (zx m) * ∏ j : Fin n, if x m j = true then y j m else 1) = _
    rw [Finset.prod_mul_distrib]
  · intro z _ hzx
    rw [contractList_monomial_eq L (jointLayerMono M n x z) _ hL_nodup
      (jointLayerMono_le_one M n x z) (hw0 z)]
    have hnot : ¬ ∀ t ∈ L, jointLayerMono M n x z t.1 = jointLayerMono M n x z t.2.1 := by
      intro h; refine hzx (funext fun m ↦ funext fun j ↦ ?_)
      have hi := h _ (hmem (nextLayer M hM m) j)
      dsimp at hi; rw [prevLayer_nextLayer, jointLayerMono_apply_zero,
        jointLayerMono_apply_one] at hi
      cases hz : z m j <;> cases hx : x (nextLayer M hM m) j <;> simp_all [zx]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, map_zero]
  · exact fun hzx ↦ absurd (Finset.mem_univ zx) hzx

/-- The contracted `M`-layer polynomial `trotterContractedPoly` is zero-free on the open unit
polydisc when `sys.IsLeeYang` and `0 ≤ ε`. -/
theorem isZeroFreeOnPolydisc_trotterContractedPoly {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 0 < M) :
    IsZeroFreeOnPolydisc (trotterContractedPoly sys ε M hM) := by
  let L := trotterHalfStep sys ε
  let Q := Lᴴ * L
  have hL_unit : IsUnit L := isUnit_trotterHalfStep sys ε
  have hLh_unit : IsUnit Lᴴ := ⟨⟨Lᴴ, (trotterHalfStepInv sys ε)ᴴ,
    by rw [← Matrix.conjTranspose_mul, trotterHalfStepInv_mul, Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul, trotterHalfStep_mul_inv, Matrix.conjTranspose_one]⟩, rfl⟩
  have hL_nz := isZeroFreeOnPolydisc_genPoly_trotterHalfStep hsys hε
  have hQ_nz := isZeroFreeOnPolydisc_genPoly_mul hLh_unit hL_unit
    (isZeroFreeOnPolydisc_genPoly_conjTranspose hL_nz) hL_nz
  let P_M := ∏ m : Fin M, MvPolynomial.rename (trotterLayerIdx M n m) (genPoly Q)
  have hPM_supp : ∀ a ∈ P_M.support, ∃ x z, a = jointLayerMono M n x z := by
    intro a ha; dsimp [P_M] at ha; rw [prod_rename_genPoly_eq M Q] at ha
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum ha) with ⟨x, _, ha⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum ha) with ⟨z, _, ha⟩
    exact ⟨x, z, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)⟩
  have hPM_mult : IsMultilinear P_M := by
    rw [isMultilinear_iff]; intro a ha p
    rcases hPM_supp a ha with ⟨x, z, rfl⟩; exact jointLayerMono_le_one M n x z p
  have hPM_w0 : ∀ t ∈ trotterContractionList M n hM, ∀ a ∈ P_M.support, a t.2.2 = 0 := by
    intro t ht a ha; rw [trotterContractionList_def] at ht
    rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
    rcases hPM_supp a ha with ⟨x, z, rfl⟩; exact jointLayerMono_apply_two M n x z p.1 p.2
  have hPM_nz : IsZeroFreeOnPolydisc P_M := by
    rw [isZeroFreeOnPolydisc_iff]; intro w hw; rw [mem_openPolydisc] at hw
    dsimp [P_M]; rw [map_prod]; refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_
    rw [MvPolynomial.eval_rename]
    exact isZeroFreeOnPolydisc_iff.mp hQ_nz _
      (mem_openPolydisc.mpr fun p ↦ hw (trotterLayerIdx M n m p))
  rw [trotterContractedPoly_def]
  exact isZeroFreeOnPolydisc_contractList (trotterContractionList M n hM) P_M
    (trotterContractionList_nodup M n hM) hPM_mult hPM_w0 hPM_nz

/-- **Lemma 1 (`lem:zero_free`)**: For any Lee-Yang 2-qubit system `sys` and `0 ≤ ε`, the
Trotterized partition function `trotterPartFn sys ε M y` never vanishes when `‖y i m‖ < 1` for
all `i` and `m`. -/
theorem trotterPartFn_ne_zero {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) (M : ℕ) {y : Fin n → Fin M → ℂ} (hy : ∀ i m, ‖y i m‖ < 1) :
    trotterPartFn sys ε M y ≠ 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [trotterPartFn_def, List.finRange_zero, List.map_nil, List.prod_nil, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  · rw [trotterPartFn_eq_eval_contracted sys ε hM y]
    refine (isZeroFreeOnPolydisc_iff.mp
      (isZeroFreeOnPolydisc_trotterContractedPoly hsys hε hM)) _ (mem_openPolydisc.mpr ?_)
    rintro ⟨s, m, j⟩
    fin_cases s <;> simp [hy j m]

end AsanoMorphismAndZeroFree

end Papers.arxiv_2607_10765
