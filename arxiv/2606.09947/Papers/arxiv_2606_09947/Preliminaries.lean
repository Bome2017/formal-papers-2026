module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Disjoint Bell
   measurements enable near-projective GHZ certification", arXiv:2606.09947,
   https://arxiv.org/abs/2606.09947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Quantum State Verification

This module formalizes Section 2 of Hyunho Cha and Jungwoo Lee,
*Disjoint Bell measurements enable near-projective GHZ certification* (`arXiv:2606.09947`),
on canonical `Cslib.Quantum` and `Mathlib` carriers.

## Main definitions

* `Papers.arxiv_2606_09947.pureFidelity`: fidelity `F_ψ(ρ) = ⟨ψ|ρ|ψ⟩ = Tr(|ψ⟩⟨ψ| ρ)` with a
  pure target state (Section 2.1, Definition 1).
* `Papers.arxiv_2606_09947.pureInfidelity`: infidelity `1 - F_ψ(ρ)` (Section 2.1).
* `Papers.arxiv_2606_09947.IsTestEffect`: a two-outcome test effect `0 ≤ E ≤ I` (Section 2.4).
* `Papers.arxiv_2606_09947.passProb`: pass probability `Re Tr(E ρ)` (Section 2.4).
* `Papers.arxiv_2606_09947.HasPerfectCompleteness`: `E |ψ⟩ = |ψ⟩` (Section 2.4, Definition 3).
* `Papers.arxiv_2606_09947.verificationMixture`: randomized verification operator
  `Ω = ∑_s p_s E_s` (Section 2.4).
* `Papers.arxiv_2606_09947.secondEigenvalue`, `Papers.arxiv_2606_09947.spectralGap`:
  `β(Ω) = ‖(I - |ψ⟩⟨ψ|) Ω (I - |ψ⟩⟨ψ|)‖` and `ν(Ω) = 1 - β(Ω)` (Section 2.4, Definition 4).
* `Papers.arxiv_2606_09947.sampleComplexityBound`:
  `⌈ln(1 / δ) / (-ln(1 - ν ε))⌉` (Section 2.4, Lemma `lem:many-copy`).

## Main results

* `Papers.arxiv_2606_09947.soundness_one_copy`,
  `Papers.arxiv_2606_09947.soundness_one_copy_of_fidelity_le`: Lemma `lem:soundness-one`.
* `Papers.arxiv_2606_09947.many_copy_pass_prob_le`,
  `Papers.arxiv_2606_09947.many_copy_certification_bound`: Lemma `lem:many-copy`.
* `Papers.arxiv_2606_09947.secondEigenvalue_eq_of_orthonormalBasis`,
  `Papers.arxiv_2606_09947.re_inner_le_secondEigenvalue`: spectral characterization lemmas used
  for both the BM-Cert spectral gap and family optimality.
-/

public section

namespace Papers.arxiv_2606_09947

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

section Helpers

variable {ι : Type*}

private theorem posSemidef_finset_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem pmf_sum_toReal {S : Type*} [Fintype S] (p : PMF S) :
    ∑ s : S, (p s).toReal = 1 := by
  have hts := p.tsum_coe
  rw [tsum_fintype] at hts
  have hto := ENNReal.toReal_sum (s := Finset.univ) (f := fun s ↦ p s) (fun s _ ↦ p.apply_ne_top s)
  rw [hts, ENNReal.toReal_one] at hto
  exact hto.symm

private theorem prod_rpow_eq {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a)
    (r : ℝ) : ∏ a ∈ s, f a ^ r = (∏ a ∈ s, f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

private theorem finset_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

variable [Fintype ι]

private theorem isHermitian_star_dotProduct_mulVec_im {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hconj : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    calc star (star x ⬝ᵥ (A *ᵥ x))
        = star (A *ᵥ x) ⬝ᵥ x := (star_dotProduct (A *ᵥ x) x).symm
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = (star x ᵥ* A) ⬝ᵥ x := by rw [hA.eq]
      _ = star x ⬝ᵥ (A *ᵥ x) := (dotProduct_mulVec _ _ _).symm
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

private theorem star_dotProduct_self_eq_norm_sq (x : ι → ℂ) :
    star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

private theorem posSemidef_one_sub_pureState [DecidableEq ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : (1 - pureState ψ).PosSemidef := by
  have hP := posSemidef_pureState ψ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one.sub hP.isHermitian, fun x ↦ ?_⟩
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ (pureState ψ *ᵥ x) = star (⟪ψ, v⟫_ℂ) * ⟪ψ, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, pureState_apply, Pi.star_apply, v,
      star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsub : star x ⬝ᵥ ((1 - pureState ψ) *ᵥ x) =
      ((‖v‖ ^ 2 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_dotProduct_self_eq_norm_sq, hdot,
      Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [hsub, Complex.le_def]
  refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  simp only [Complex.zero_re, Complex.ofReal_re]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ v
  rw [hψ, one_mul] at hcs
  nlinarith [norm_nonneg (⟪ψ, v⟫_ℂ), norm_nonneg v]

private theorem pureState_mulVec (ψ : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ ι) :
    pureState ψ *ᵥ v.ofLp = ⟪ψ, v⟫_ℂ • ψ.ofLp := by
  ext i
  simp only [Matrix.mulVec, pureState_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply]
  ring

end Helpers

section Fidelity

variable {ι : Type*} [Fintype ι]

/-- Fidelity `F_ψ(ρ) = Tr(|ψ⟩⟨ψ| ρ) = ⟨ψ|ρ|ψ⟩` of a matrix `ρ` with a pure target state `ψ`
(Section 2.1, Definition 1). -/
noncomputable def pureFidelity (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  ((pureState ψ * ρ).trace).re

/-- Infidelity `1 - F_ψ(ρ)` with respect to a pure target state `ψ` (Section 2.1). -/
noncomputable def pureInfidelity (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  1 - pureFidelity ψ ρ

/-- For any vector `ψ` and matrix `ρ`, `Tr(|ψ⟩⟨ψ| ρ) = ⟨ψ, ρ ψ⟩`. -/
theorem trace_pureState_mul (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    (pureState ψ * ρ).trace = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Inner-product representation `Tr(|ψ⟩⟨ψ| ρ) = ⟪ψ, ρ ψ⟫_ℂ`. -/
theorem trace_pureState_mul_eq_inner (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    (pureState ψ * ρ).trace = ⟪ψ, WithLp.toLp 2 (ρ *ᵥ ψ.ofLp)⟫_ℂ := by
  rw [trace_pureState_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Fidelity equals `Re ⟨ψ|ρ|ψ⟩`. -/
theorem pureFidelity_eq_re_inner (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    pureFidelity ψ ρ = (⟪ψ, WithLp.toLp 2 (ρ *ᵥ ψ.ofLp)⟫_ℂ).re := by
  rw [pureFidelity, trace_pureState_mul_eq_inner]

/-- For a Hermitian matrix `ρ`, `Tr(|ψ⟩⟨ψ| ρ)` is real and equals `F_ψ(ρ)`. -/
theorem ofReal_pureFidelity_of_isHermitian (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) :
    (pureFidelity ψ ρ : ℂ) = (pureState ψ * ρ).trace := by
  rw [pureFidelity, trace_pureState_mul]
  exact Complex.ext (by simp) (by simp [isHermitian_star_dotProduct_mulVec_im hρ ψ.ofLp])

/-- Fidelity is nonnegative for positive semidefinite `ρ`. -/
theorem pureFidelity_nonneg (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ pureFidelity ψ ρ := by
  rw [pureFidelity]
  exact (Complex.le_def.mp ((posSemidef_pureState ψ).trace_mul_nonneg hρ)).1

/-- Fidelity of a density matrix with a unit vector is at most `1`. -/
theorem pureFidelity_le_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    pureFidelity ψ ρ ≤ 1 := by
  classical
  have htr := (posSemidef_one_sub_pureState hψ).trace_mul_nonneg hρ.posSemidef
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one] at htr
  have hre := (Complex.le_def.mp htr).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at hre
  linarith [show pureFidelity ψ ρ = ((pureState ψ * ρ).trace).re from rfl]

/-- Fidelity equals `1` for `ρ = |ψ⟩⟨ψ|` when `‖ψ‖ = 1`. -/
theorem pureFidelity_pureState {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    pureFidelity ψ (pureState ψ) = 1 := by
  rw [pureFidelity, pureState_mul_self_of_norm_eq_one ψ hψ, trace_pureState, hψ]
  norm_num

/-- Fidelity equals `0` iff `|ψ⟩⟨ψ| ρ = 0` for positive semidefinite `ρ` (Section 2.1). -/
theorem pureFidelity_eq_zero_iff (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) :
    pureFidelity ψ ρ = 0 ↔ pureState ψ * ρ = 0 := by
  rw [← (posSemidef_pureState ψ).trace_mul_eq_zero_iff hρ]
  constructor
  · intro h
    rw [← ofReal_pureFidelity_of_isHermitian ψ hρ.isHermitian, h]
    simp
  · intro h
    simp [pureFidelity, h]

/-- For a unit vector `ψ` and density matrix `ρ`, `F_ψ(ρ) = 1` iff `ρ = |ψ⟩⟨ψ|` (Section 2.1). -/
theorem pureFidelity_eq_one_iff {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    pureFidelity ψ ρ = 1 ↔ ρ = pureState ψ := by
  classical
  constructor
  · intro hF
    have hP_psd : (pureState ψ).PosSemidef := posSemidef_pureState ψ
    have hQ_psd : (1 - pureState ψ).PosSemidef := posSemidef_one_sub_pureState hψ
    have htr0 : ((1 - pureState ψ) * ρ).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one,
        ← ofReal_pureFidelity_of_isHermitian ψ hρ.posSemidef.isHermitian, hF]
      simp
    have hQρ : (1 - pureState ψ) * ρ = 0 :=
      (hQ_psd.trace_mul_eq_zero_iff hρ.posSemidef).mp htr0
    have hPρ : pureState ψ * ρ = ρ := by
      have hsub : ρ - pureState ψ * ρ = 0 := by
        simpa [Matrix.sub_mul, Matrix.one_mul] using hQρ
      exact (sub_eq_zero.mp hsub).symm
    have hρP : ρ * pureState ψ = ρ := by
      calc ρ * pureState ψ = ρᴴ * (pureState ψ)ᴴ := by
            rw [hρ.posSemidef.isHermitian.eq, hP_psd.isHermitian.eq]
        _ = (pureState ψ * ρ)ᴴ := (Matrix.conjTranspose_mul _ _).symm
        _ = ρᴴ := by rw [hPρ]
        _ = ρ := hρ.posSemidef.isHermitian.eq
    have hPρP : pureState ψ * ρ * pureState ψ = pureState ψ := by
      ext i j
      have htr : (pureState ψ * ρ).trace = 1 := by
        rw [← ofReal_pureFidelity_of_isHermitian ψ hρ.posSemidef.isHermitian, hF]; simp
      calc (pureState ψ * ρ * pureState ψ) i j
          = ψ.ofLp i * (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) * star (ψ.ofLp j) := by
            simp only [Matrix.mul_apply, pureState_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            ring
        _ = ψ.ofLp i * 1 * star (ψ.ofLp j) := by rw [← trace_pureState_mul, htr]
        _ = pureState ψ i j := by simp [pureState_apply]
    calc ρ = pureState ψ * ρ := hPρ.symm
      _ = pureState ψ * (ρ * pureState ψ) := by rw [hρP]
      _ = pureState ψ * ρ * pureState ψ := (Matrix.mul_assoc _ _ _).symm
      _ = pureState ψ := hPρP
  · rintro rfl
    exact pureFidelity_pureState hψ

/-- Infidelity lies in `[0, 1]` for a density matrix and unit vector. -/
theorem pureInfidelity_nonneg {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ pureInfidelity ψ ρ := by
  unfold pureInfidelity
  linarith [pureFidelity_le_one hψ hρ]

/-- Infidelity is at most `1` for positive semidefinite `ρ`. -/
theorem pureInfidelity_le_one (ψ : EuclideanSpace ℂ ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    pureInfidelity ψ ρ ≤ 1 := by
  unfold pureInfidelity
  linarith [pureFidelity_nonneg ψ hρ]

/-- Complementary relation `(1 - F_ψ(ρ)) + F_ψ(ρ) = 1`. -/
theorem pureInfidelity_add_pureFidelity (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) :
    pureInfidelity ψ ρ + pureFidelity ψ ρ = 1 := by
  unfold pureInfidelity
  ring

end Fidelity

section VerificationOperators

variable {ι : Type*}

/-- A two-outcome quantum test effect: a matrix `E` satisfying `0 ≤ E ≤ I` in the Loewner order
(Section 2.4). -/
def IsTestEffect [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- Characterization of `IsTestEffect` in terms of Loewner inequalities `0 ≤ E` and `E ≤ 1`. -/
theorem isTestEffect_iff [DecidableEq ι] (E : Matrix ι ι ℂ) :
    IsTestEffect E ↔ 0 ≤ E ∧ E ≤ 1 := by
  simp only [IsTestEffect, Matrix.le_iff, sub_zero]

/-- A test effect is positive semidefinite. -/
theorem IsTestEffect.posSemidef [DecidableEq ι] {E : Matrix ι ι ℂ} (hE : IsTestEffect E) :
    E.PosSemidef :=
  hE.1

/-- A test effect satisfies `E ≤ 1` in the Loewner order. -/
theorem IsTestEffect.le_one [DecidableEq ι] {E : Matrix ι ι ℂ} (hE : IsTestEffect E) :
    E ≤ 1 :=
  Matrix.le_iff.mpr hE.2

/-- Randomized verification operator `Ω = ∑_s p_s E_s` associated with a finite probability
distribution `p` and family of test effects `E` (Section 2.4). -/
noncomputable def verificationMixture {S : Type*} [Fintype S] (p : PMF S)
    (E : S → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ s, ((p s).toReal : ℂ) • E s

/-- A convex mixture of test effects is a test effect. -/
theorem isTestEffect_verificationMixture [DecidableEq ι] {S : Type*} [Fintype S] (p : PMF S)
    (E : S → Matrix ι ι ℂ) (hE : ∀ s, IsTestEffect (E s)) :
    IsTestEffect (verificationMixture p E) := by
  have hsum_c : ∑ s : S, ((p s).toReal : ℂ) = 1 := by exact_mod_cast pmf_sum_toReal p
  have hnn : ∀ s : S, (0 : ℂ) ≤ ((p s).toReal : ℂ) := fun s ↦ by
    rw [Complex.le_def]
    exact ⟨ENNReal.toReal_nonneg, rfl⟩
  refine ⟨?_, ?_⟩
  · exact posSemidef_finset_sum Finset.univ _ fun s _ ↦ (hE s).1.smul (hnn s)
  · have hsub : 1 - verificationMixture p E =
        ∑ s : S, ((p s).toReal : ℂ) • (1 - E s) := by
      simp only [verificationMixture, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hsum_c, one_smul]
    rw [hsub]
    exact posSemidef_finset_sum Finset.univ _ fun s _ ↦ (hE s).2.smul (hnn s)

/-- Uniform verification mixture equals the arithmetic average `|S|⁻¹ • ∑_s E_s`. -/
theorem verificationMixture_uniformOfFintype {S : Type*} [Fintype S] [Nonempty S]
    (E : S → Matrix ι ι ℂ) :
    verificationMixture (Cslib.Probability.PMF.uniformOfFintype S) E =
      ((Fintype.card S : ℂ)⁻¹) • ∑ s : S, E s := by
  unfold verificationMixture
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Loewner monotonicity of `verificationMixture` on the support of `p`. -/
theorem verificationMixture_mono {S : Type*} [Fintype S] (p : PMF S)
    {E F : S → Matrix ι ι ℂ} (hEF : ∀ s, p s ≠ 0 → E s ≤ F s) :
    verificationMixture p E ≤ verificationMixture p F := by
  rw [Matrix.le_iff]
  have hdiff : verificationMixture p F - verificationMixture p E =
      ∑ s : S, ((p s).toReal : ℂ) • (F s - E s) := by
    simp only [verificationMixture, smul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine posSemidef_finset_sum Finset.univ _ fun s _ ↦ ?_
  by_cases hp : p s = 0
  · simp [hp, Matrix.PosSemidef.zero]
  · have hnn : (0 : ℂ) ≤ ((p s).toReal : ℂ) := by
      rw [Complex.le_def]
      exact ⟨ENNReal.toReal_nonneg, rfl⟩
    exact (Matrix.le_iff.mp (hEF s hp)).smul hnn

variable [Fintype ι]

/-- The pass probability `Re Tr(E ρ)` of a state `ρ` on a test effect `E` (Section 2.4). -/
noncomputable def passProb (E ρ : Matrix ι ι ℂ) : ℝ :=
  ((E * ρ).trace).re

/-- Pass probability of a verification mixture is the expected pass probability. -/
theorem passProb_verificationMixture {S : Type*} [Fintype S] (p : PMF S)
    (E : S → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    passProb (verificationMixture p E) ρ = ∑ s, (p s).toReal * passProb (E s) ρ := by
  simp only [passProb, verificationMixture, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Pass probability of a finite weighted sum of effects is the weighted sum of pass
probabilities. -/
theorem passProb_sum_smul {S : Type*} (t : Finset S) (w : S → ℝ) (E : S → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    passProb (∑ s ∈ t, (w s : ℂ) • E s) ρ = ∑ s ∈ t, w s * passProb (E s) ρ := by
  simp only [passProb, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Pass probability of `|ψ⟩⟨ψ|` equals `Re ⟨ψ|E|ψ⟩`. -/
theorem passProb_pureState (E : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    passProb E (pureState ψ) = (⟪ψ, WithLp.toLp 2 (E *ᵥ ψ.ofLp)⟫_ℂ).re := by
  rw [passProb, Matrix.trace_mul_comm, trace_pureState_mul_eq_inner]

/-- For positive semidefinite `E` and `ρ`, the pass probability is nonnegative. -/
theorem passProb_nonneg {E ρ : Matrix ι ι ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ passProb E ρ :=
  (Complex.le_def.mp (hE.trace_mul_nonneg hρ)).1

/-- Loewner monotonicity of `passProb` against a positive semidefinite state `ρ`. -/
theorem passProb_mono_left {E F ρ : Matrix ι ι ℂ} (hEF : E ≤ F) (hρ : ρ.PosSemidef) :
    passProb E ρ ≤ passProb F ρ := by
  have h := (Complex.le_def.mp ((Matrix.le_iff.mp hEF).trace_mul_nonneg hρ)).1
  rw [Matrix.sub_mul, Matrix.trace_sub] at h
  simp only [Complex.zero_re, Complex.sub_re] at h
  linarith [show passProb E ρ = ((E * ρ).trace).re from rfl,
    show passProb F ρ = ((F * ρ).trace).re from rfl]

/-- A test effect `E` has perfect completeness for `|ψ⟩` if `E |ψ⟩ = |ψ⟩`
(Section 2.4, Definition 3). -/
def HasPerfectCompleteness (E : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : Prop :=
  E *ᵥ ψ.ofLp = ψ.ofLp

/-- Construct `HasPerfectCompleteness` from the eigenvector equation `E |ψ⟩ = |ψ⟩`. -/
theorem hasPerfectCompleteness_of_mulVec {E : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι}
    (h : E *ᵥ ψ.ofLp = ψ.ofLp) : HasPerfectCompleteness E ψ :=
  h

/-- Extract the eigenvector equation `E |ψ⟩ = |ψ⟩` from `HasPerfectCompleteness`. -/
theorem HasPerfectCompleteness.mulVec_eq {E : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι}
    (h : HasPerfectCompleteness E ψ) : E *ᵥ ψ.ofLp = ψ.ofLp :=
  h

/-- A convex mixture of perfectly complete test effects has perfect completeness (Section 2.4). -/
theorem hasPerfectCompleteness_verificationMixture {S : Type*} [Fintype S] (p : PMF S)
    (E : S → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hE : ∀ s, HasPerfectCompleteness (E s) ψ) :
    HasPerfectCompleteness (verificationMixture p E) ψ := by
  have hsum_c : ∑ s : S, ((p s).toReal : ℂ) = 1 := by exact_mod_cast pmf_sum_toReal p
  have hE' : ∀ s, E s *ᵥ ψ.ofLp = ψ.ofLp := hE
  unfold HasPerfectCompleteness verificationMixture
  rw [Matrix.sum_mulVec]
  have hterm : ∑ s : S, (((p s).toReal : ℂ) • E s) *ᵥ ψ.ofLp =
      ∑ s : S, ((p s).toReal : ℂ) • ψ.ofLp := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.smul_mulVec, hE' s]
  rw [hterm, ← Finset.sum_smul, hsum_c, one_smul]

end VerificationOperators

section SpectralGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a test effect `E` and density matrix `ρ`, the pass probability is at most `1`. -/
theorem passProb_le_one {E ρ : Matrix ι ι ℂ} (hE : IsTestEffect E) (hρ : IsDensityMatrix ρ) :
    passProb E ρ ≤ 1 := by
  have h := (Complex.le_def.mp (hE.2.trace_mul_nonneg hρ.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one] at h
  simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at h
  linarith [show passProb E ρ = ((E * ρ).trace).re from rfl]

/-- For a test effect `0 ≤ E ≤ I` and unit vector `ψ`, perfect completeness `E |ψ⟩ = |ψ⟩` is
equivalent to `passProb E |ψ⟩⟨ψ| = 1` (Section 2.4, Definition 3). -/
theorem hasPerfectCompleteness_iff_passProb_pureState_eq_one {E : Matrix ι ι ℂ}
    (hE : IsTestEffect E) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    HasPerfectCompleteness E ψ ↔ passProb E (pureState ψ) = 1 := by
  have hP := posSemidef_pureState ψ
  have htr1 : ((1 - E) * pureState ψ).trace = 1 - (E * pureState ψ).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_pureState, hψ]
    norm_num
  have hreal : (passProb E (pureState ψ) : ℂ) = (E * pureState ψ).trace := by
    rw [passProb, Matrix.trace_mul_comm]
    exact ofReal_pureFidelity_of_isHermitian ψ hE.1.isHermitian
  constructor
  · intro h
    rw [passProb_pureState, h]
    have hEq : WithLp.toLp 2 ψ.ofLp = ψ := rfl
    rw [hEq, inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  · intro hpass
    have htr0 : ((1 - E) * pureState ψ).trace = 0 := by
      rw [htr1, ← hreal, hpass]; simp
    have hmul0 : (1 - E) * pureState ψ = 0 :=
      (hE.2.trace_mul_eq_zero_iff hP).mp htr0
    have hv0 : ((1 - E) * pureState ψ) *ᵥ ψ.ofLp = 0 := by rw [hmul0, Matrix.zero_mulVec]
    have hPψ : pureState ψ *ᵥ ψ.ofLp = ψ.ofLp := by
      rw [pureState_mulVec, inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [← Matrix.mulVec_mulVec, hPψ, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact hv0.symm

/-- Second eigenvalue `β(Ω) = ‖(I - |ψ⟩⟨ψ|) Ω (I - |ψ⟩⟨ψ|)‖` relative to `|ψ⟩`, where `‖·‖` is
the Euclidean operator norm (largest singular value, equal to the largest eigenvalue for positive
semidefinite matrices) (Section 2.4, Definition 4). -/
noncomputable def secondEigenvalue (ψ : EuclideanSpace ℂ ι) (Ω : Matrix ι ι ℂ) : ℝ :=
  ‖(1 - pureState ψ) * Ω * (1 - pureState ψ)‖

/-- Spectral gap `ν(Ω) = 1 - β(Ω)` of a verification operator `Ω` relative to `|ψ⟩`
(Section 2.4, Definition 4). -/
noncomputable def spectralGap (ψ : EuclideanSpace ℂ ι) (Ω : Matrix ι ι ℂ) : ℝ :=
  1 - secondEigenvalue ψ Ω

/-- The second eigenvalue is nonnegative. -/
theorem secondEigenvalue_nonneg (ψ : EuclideanSpace ℂ ι) (Ω : Matrix ι ι ℂ) :
    0 ≤ secondEigenvalue ψ Ω :=
  norm_nonneg _

private theorem posSemidef_le_l2_opNorm_smul_one {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    B ≤ ((‖B‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff]
  have hH : (((‖B‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - B).IsHermitian := by
    have h1 : (((‖B‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    exact h1.sub hB.isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hinnerB : star x ⬝ᵥ (B *ᵥ x) = ⟪v, WithLp.toLp 2 (B *ᵥ x)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, v]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have himB : (⟪v, WithLp.toLp 2 (B *ᵥ x)⟫_ℂ).im = 0 := by
    rw [← hinnerB]
    exact isHermitian_star_dotProduct_mulVec_im hB.isHermitian x
  have hmul_le : ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ ‖B‖ * ‖v‖ := by
    simpa [v] using Matrix.l2_opNorm_mulVec B v
  have hre_le : (⟪v, WithLp.toLp 2 (B *ᵥ x)⟫_ℂ).re ≤ ‖B‖ * ‖v‖ ^ 2 := by
    calc (⟪v, WithLp.toLp 2 (B *ᵥ x)⟫_ℂ).re
        ≤ ‖⟪v, WithLp.toLp 2 (B *ᵥ x)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖WithLp.toLp 2 (B *ᵥ x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left hmul_le (norm_nonneg v)
      _ = ‖B‖ * ‖v‖ ^ 2 := by ring
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_dotProduct_self_eq_norm_sq, hinnerB, Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith
  · simp only [Complex.zero_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, himB, sub_self]

/-- For a test effect `0 ≤ Ω ≤ I` and unit vector `ψ`, `β(Ω) ≤ 1`. -/
theorem secondEigenvalue_le_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) :
    secondEigenvalue ψ Ω ≤ 1 := by
  set P : Matrix ι ι ℂ := pureState ψ
  set Q : Matrix ι ι ℂ := 1 - P
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub (posSemidef_pureState ψ).isHermitian
  have hQ_sq : Q * Q = Q := by
    simp only [Q, P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      pureState_mul_self_of_norm_eq_one ψ hψ]
    abel
  have hB_psd : (Q * Ω * Q).PosSemidef := by
    have h := hΩ.1.mul_mul_conjTranspose_same Q
    rwa [hQ_herm.eq] at h
  have hB_le : Q * Ω * Q ≤ 1 := by
    have hQ_le_one : Q ≤ 1 := by
      rw [Matrix.le_iff]
      simpa [Q, P] using posSemidef_pureState ψ
    have h1 : Q * Ω * Q ≤ Q := by
      rw [Matrix.le_iff]
      have heq : Q - Q * Ω * Q = Q * (1 - Ω) * Qᴴ := by
        calc Q - Q * Ω * Q = Q * Q - Q * Ω * Q := by rw [hQ_sq]
          _ = Q * (1 * Q) - Q * (Ω * Q) := by rw [Matrix.one_mul, Matrix.mul_assoc]
          _ = Q * (1 * Q - Ω * Q) := (Matrix.mul_sub Q (1 * Q) (Ω * Q)).symm
          _ = Q * ((1 - Ω) * Q) := by rw [Matrix.sub_mul (1 : Matrix ι ι ℂ) Ω Q]
          _ = Q * (1 - Ω) * Q := (Matrix.mul_assoc Q (1 - Ω) Q).symm
          _ = Q * (1 - Ω) * Qᴴ := by rw [hQ_herm.eq]
      rw [heq]
      exact hΩ.2.mul_mul_conjTranspose_same Q
    exact h1.trans hQ_le_one
  have hclm : secondEigenvalue ψ Ω = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Q * Ω * Q)‖ :=
    Matrix.cstar_norm_def (Q * Ω * Q)
  rw [hclm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  set B : Matrix ι ι ℂ := Q * Ω * Q
  have hB_sq : Bᴴ * B ≤ 1 := by
    rw [hB_psd.isHermitian.eq]
    have h0 : B * (1 - B) * Bᴴ = B * B - B * B * B := by
      rw [hB_psd.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    have h1 : (1 - B) * B * (1 - B)ᴴ = B - 2 • (B * B) + B * B * B := by
      have hH1 : (1 - B).IsHermitian := isHermitian_one.sub hB_psd.isHermitian
      rw [hH1.eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    have h2 : (1 - B).PosSemidef := Matrix.le_iff.mp hB_le
    have h3 : (1 - B * B).PosSemidef := by
      have hsum : 1 - B * B = (1 - B) + (1 - B) * B * (1 - B)ᴴ + B * (1 - B) * Bᴴ := by
        rw [h0, h1, two_smul]
        abel
      rw [hsum]
      exact (h2.add (hB_psd.mul_mul_conjTranspose_same (1 - B))).add
        (h2.mul_mul_conjTranspose_same B)
    exact Matrix.le_iff.mpr h3
  have hnorm_sq : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hclm_eq : ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v).ofLp = B *ᵥ v.ofLp := rfl
    have hlhs : ((‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v‖ ^ 2 : ℝ) : ℂ) =
        star v.ofLp ⬝ᵥ ((Bᴴ * B) *ᵥ v.ofLp) := by
      have h1 : ((‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v‖ ^ 2 : ℝ) : ℂ) =
          ⟪(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v,
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h1, EuclideanSpace.inner_eq_star_dotProduct, hclm_eq]
      calc (B *ᵥ v.ofLp) ⬝ᵥ star (B *ᵥ v.ofLp)
          = star (B *ᵥ v.ofLp) ⬝ᵥ (B *ᵥ v.ofLp) := dotProduct_comm _ _
        _ = (star v.ofLp ᵥ* Bᴴ) ⬝ᵥ (B *ᵥ v.ofLp) := by rw [star_mulVec]
        _ = star v.ofLp ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ v.ofLp)) := (dotProduct_mulVec _ _ _).symm
        _ = star v.ofLp ⬝ᵥ ((Bᴴ * B) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
    have hrhs : ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v.ofLp) := by
      rw [Matrix.one_mulVec, star_dotProduct_self_eq_norm_sq]
    have hnonneg : 0 ≤ star v.ofLp ⬝ᵥ ((1 - Bᴴ * B) *ᵥ v.ofLp) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hB_sq)).2 v.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, ← hrhs, ← hlhs, Complex.le_def] at hnonneg
    have hre := hnonneg.1
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B) v), norm_nonneg v]

/-- For a test effect `0 ≤ Ω ≤ I` and unit vector `ψ`, the spectral gap lies in `[0, 1]`. -/
theorem spectralGap_nonneg {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) :
    0 ≤ spectralGap ψ Ω := by
  unfold spectralGap
  linarith [secondEigenvalue_le_one hψ hΩ]

/-- The spectral gap is always at most `1`. -/
theorem spectralGap_le_one (ψ : EuclideanSpace ℂ ι) (Ω : Matrix ι ι ℂ) :
    spectralGap ψ Ω ≤ 1 := by
  unfold spectralGap
  linarith [secondEigenvalue_nonneg ψ Ω]

/-- Complementary relation `ν(Ω) + β(Ω) = 1`. -/
theorem spectralGap_add_secondEigenvalue (ψ : EuclideanSpace ℂ ι) (Ω : Matrix ι ι ℂ) :
    spectralGap ψ Ω + secondEigenvalue ψ Ω = 1 := by
  unfold spectralGap
  ring

/-- Operator inequality `Ω ≤ |ψ⟩⟨ψ| + β(Ω)(I - |ψ⟩⟨ψ|)` for a perfectly complete test effect
(proof step of Lemma `lem:soundness-one`). -/
theorem le_pureState_add_secondEigenvalue_smul {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) (hcomp : HasPerfectCompleteness Ω ψ) :
    Ω ≤ pureState ψ + ((secondEigenvalue ψ Ω : ℝ) : ℂ) • (1 - pureState ψ) := by
  set P : Matrix ι ι ℂ := pureState ψ
  set Q : Matrix ι ι ℂ := 1 - P
  have hP_herm : P.IsHermitian := (posSemidef_pureState ψ).isHermitian
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub hP_herm
  have hP_sq : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
  have hQ_sq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_sq]
    abel
  have hΩP : Ω * P = P := by
    ext i j
    have hmul : (Ω * P) i j = (Ω *ᵥ ψ.ofLp) i * star (ψ.ofLp j) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, pureState_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, hcomp]
    exact (pureState_apply ψ i j).symm
  have hPΩ : P * Ω = P := by
    calc P * Ω = Pᴴ * Ωᴴ := by rw [hP_herm.eq, hΩ.1.isHermitian.eq]
      _ = (Ω * P)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = Pᴴ := by rw [hΩP]
      _ = P := hP_herm.eq
  have hdecomp : Ω = P + Q * Ω * Q := by
    calc Ω = (P + Q) * Ω * (P + Q) := by simp [Q]
      _ = P * Ω * P + P * Ω * Q + Q * Ω * P + Q * Ω * Q := by
            simp only [Matrix.add_mul, Matrix.mul_add]
            abel
      _ = P + Q * Ω * Q := by
            have h1 : P * Ω * P = P := by rw [hPΩ, hP_sq]
            have h2 : P * Ω * Q = 0 := by
              rw [hPΩ]; simp [Q, Matrix.mul_sub, hP_sq]
            have h3 : Q * Ω * P = 0 := by
              rw [Matrix.mul_assoc, hΩP]; simp [Q, Matrix.sub_mul, hP_sq]
            rw [h1, h2, h3]
            simp
  have hB_psd : (Q * Ω * Q).PosSemidef := by
    have h := hΩ.1.mul_mul_conjTranspose_same Q
    rwa [hQ_herm.eq] at h
  have hB_le_beta : Q * Ω * Q ≤ ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q := by
    have h1 := posSemidef_le_l2_opNorm_smul_one hB_psd
    rw [Matrix.le_iff] at h1 ⊢
    have h2 := h1.mul_mul_conjTranspose_same Q
    rw [hQ_herm.eq] at h2
    have hbeta : ‖Q * Ω * Q‖ = secondEigenvalue ψ Ω := rfl
    have heq : Q * (((‖Q * Ω * Q‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Q * Ω * Q) * Q =
        ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q - Q * Ω * Q := by
      have hmul_sub : ∀ A B C : Matrix ι ι ℂ, A * (B - C) * A = A * B * A - A * C * A := by
        intro A B C; rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hmul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hbeta, hQ_sq]
      congr 1
      calc Q * (Q * Ω * Q) * Q = (Q * Q) * Ω * (Q * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * Ω * Q := by rw [hQ_sq]
    rwa [heq] at h2
  rw [Matrix.le_iff] at hB_le_beta ⊢
  have heq : P + ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q - Ω =
      ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q - Q * Ω * Q := by
    calc P + ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q - Ω
        = P + ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q - (P + Q * Ω * Q) := by rw [← hdecomp]
      _ = ((secondEigenvalue ψ Ω : ℝ) : ℂ) • Q - Q * Ω * Q := by abel
  rwa [heq]

/-- **Lemma 1 (`lem:soundness-one`, One-copy soundness from the spectral gap)**:
For a verification operator `Ω` (`0 ≤ Ω ≤ I`) with perfect completeness for `|ψ⟩`, second
eigenvalue `β`, and spectral gap `ν = 1 - β`, every density matrix `ρ` satisfies
`Tr(Ω ρ) ≤ 1 - ν (1 - F_ψ(ρ))`. -/
theorem soundness_one_copy {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) (hcomp : HasPerfectCompleteness Ω ψ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    passProb Ω ρ ≤ 1 - spectralGap ψ Ω * pureInfidelity ψ ρ := by
  have hop := le_pureState_add_secondEigenvalue_smul hψ hΩ hcomp
  have hmono := passProb_mono_left hop hρ.posSemidef
  have hrhs : passProb (pureState ψ + ((secondEigenvalue ψ Ω : ℝ) : ℂ) • (1 - pureState ψ)) ρ =
      1 - spectralGap ψ Ω * pureInfidelity ψ ρ := by
    have htr : ((pureState ψ + ((secondEigenvalue ψ Ω : ℝ) : ℂ) • (1 - pureState ψ)) * ρ).trace =
        (pureState ψ * ρ).trace +
          ((secondEigenvalue ψ Ω : ℝ) : ℂ) * (1 - (pureState ψ * ρ).trace) := by
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one]
    rw [passProb, htr]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
    unfold spectralGap pureInfidelity pureFidelity
    ring
  linarith

/-- Second part of **Lemma 1 (`lem:soundness-one`)**: if `F_ψ(ρ) ≤ 1 - ε`, then
`Tr(Ω ρ) ≤ 1 - ν ε`. -/
theorem soundness_one_copy_of_fidelity_le {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) (hcomp : HasPerfectCompleteness Ω ψ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {ε : ℝ} (hF : pureFidelity ψ ρ ≤ 1 - ε) :
    passProb Ω ρ ≤ 1 - spectralGap ψ Ω * ε := by
  have h1 := soundness_one_copy hψ hΩ hcomp hρ
  have hν : 0 ≤ spectralGap ψ Ω := spectralGap_nonneg hψ hΩ
  have hinf : ε ≤ pureInfidelity ψ ρ := by unfold pureInfidelity; linarith
  have hmul : spectralGap ψ Ω * ε ≤ spectralGap ψ Ω * pureInfidelity ψ ρ :=
    mul_le_mul_of_nonneg_left hinf hν
  linarith

/-- The certified copy-complexity bound `⌈ln(1 / δ) / (-ln(1 - ν ε))⌉`
(Lemma `lem:many-copy` and Algorithm 1). -/
noncomputable def sampleComplexityBound (ν ε δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / δ) / (-Real.log (1 - ν * ε)))

/-- Lower bound `ln(1 / δ) / (-ln(1 - ν ε)) ≤ N(ν, ε, δ)`. -/
theorem le_sampleComplexityBound_cast (ν ε δ : ℝ) :
    Real.log (1 / δ) / (-Real.log (1 - ν * ε)) ≤ (sampleComplexityBound ν ε δ : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `N(ν, ε, δ) < ln(1 / δ) / (-ln(1 - ν ε)) + 1` whenever the ratio is nonnegative. -/
theorem sampleComplexityBound_cast_lt {ν ε δ : ℝ}
    (hnn : 0 ≤ Real.log (1 / δ) / (-Real.log (1 - ν * ε))) :
    (sampleComplexityBound ν ε δ : ℝ) < Real.log (1 / δ) / (-Real.log (1 - ν * ε)) + 1 :=
  Nat.ceil_lt_add_one hnn

/-- **Lemma 2 (`lem:many-copy`, part 1 — Many-copy pass probability bound)**:
If `N > 0` independent copies `ρ_j` have average infidelity `ε̄ = (1/N) ∑_j (1 - F_ψ(ρ_j)) ≥ ε`,
then the probability `∏_j Tr(Ω ρ_j)` that all `N` copies pass is at most `(1 - ν ε)^N`. -/
theorem many_copy_pass_prob_le {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) (hcomp : HasPerfectCompleteness Ω ψ)
    {N : ℕ} (hN : 0 < N) (ρ : Fin N → Matrix ι ι ℂ) (hρ : ∀ j, IsDensityMatrix (ρ j))
    {ε : ℝ} (havg : ε ≤ (∑ j : Fin N, pureInfidelity ψ (ρ j)) / (N : ℝ)) :
    ∏ j : Fin N, passProb Ω (ρ j) ≤ (1 - spectralGap ψ Ω * ε) ^ N := by
  set ν := spectralGap ψ Ω
  have hν_nn : 0 ≤ ν := spectralGap_nonneg hψ hΩ
  have hν_le : ν ≤ 1 := spectralGap_le_one ψ Ω
  have hpass_le : ∀ j : Fin N, passProb Ω (ρ j) ≤ 1 - ν * pureInfidelity ψ (ρ j) := fun j ↦
    soundness_one_copy hψ hΩ hcomp (hρ j)
  have hterm_nn : ∀ j : Fin N, 0 ≤ 1 - ν * pureInfidelity ψ (ρ j) := fun j ↦ by
    have hinf_le := pureInfidelity_le_one ψ (hρ j).posSemidef
    nlinarith [pureInfidelity_nonneg hψ (hρ j)]
  have hpass_nn : ∀ j : Fin N, 0 ≤ passProb Ω (ρ j) := fun j ↦
    passProb_nonneg hΩ.1 (hρ j).posSemidef
  have hprod_le : ∏ j : Fin N, passProb Ω (ρ j) ≤
      ∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j)) :=
    finset_prod_le_prod Finset.univ _ _ (fun j _ ↦ hpass_nn j) (fun j _ ↦ hpass_le j)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_w : ∑ _j : Fin N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hN_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun j : Fin N ↦ 1 - ν * pureInfidelity ψ (ρ j))
    (fun _ _ ↦ by positivity) hsum_w (fun j _ ↦ hterm_nn j)
  have harith : ∑ j : Fin N, (N : ℝ)⁻¹ * (1 - ν * pureInfidelity ψ (ρ j)) =
      1 - ν * ((∑ j : Fin N, pureInfidelity ψ (ρ j)) / (N : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    field_simp [hN_pos.ne']
  have hgm : ∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j)) ^ ((N : ℝ)⁻¹) =
      (∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j))) ^ ((N : ℝ)⁻¹) :=
    prod_rpow_eq Finset.univ _ (fun j _ ↦ hterm_nn j) _
  rw [hgm, harith] at hamgm
  have hmean_le : 1 - ν * ((∑ j : Fin N, pureInfidelity ψ (ρ j)) / (N : ℝ)) ≤ 1 - ν * ε := by
    nlinarith
  have hpow_le : (∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j))) ^ ((N : ℝ)⁻¹) ≤ 1 - ν * ε :=
    hamgm.trans hmean_le
  have hprod_nn : 0 ≤ ∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j)) :=
    Finset.prod_nonneg fun j _ ↦ hterm_nn j
  have hrpow_N : ((∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j))) ^ ((N : ℝ)⁻¹)) ^ N =
      ∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ hN_pos.ne', Real.rpow_one]
  calc ∏ j : Fin N, passProb Ω (ρ j)
      ≤ ∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j)) := hprod_le
    _ = ((∏ j : Fin N, (1 - ν * pureInfidelity ψ (ρ j))) ^ ((N : ℝ)⁻¹)) ^ N := hrpow_N.symm
    _ ≤ (1 - ν * ε) ^ N := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hpow_le N

/-- Pure numerical step of **Lemma 2 (`lem:many-copy`)**: when `0 < ν ≤ 1`, `ε ∈ (0, 1)`, and
`δ > 0`, any `N ≥ sampleComplexityBound ν ε δ` satisfies `(1 - ν ε)^N ≤ δ`. -/
theorem pow_one_sub_mul_le_of_sampleComplexityBound {ν ε δ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) {N : ℕ} (hN : sampleComplexityBound ν ε δ ≤ N) :
    (1 - ν * ε) ^ N ≤ δ := by
  have hνε_pos : 0 < ν * ε := mul_pos hν0 hε0
  have hνε_lt : ν * ε < 1 := by nlinarith
  have h1_pos : 0 < 1 - ν * ε := by linarith
  have h1_lt : 1 - ν * ε < 1 := by linarith
  have hlog_neg : Real.log (1 - ν * ε) < 0 := Real.log_neg h1_pos h1_lt
  have hneglog_pos : 0 < -Real.log (1 - ν * ε) := by linarith
  have hceil : Real.log (1 / δ) / (-Real.log (1 - ν * ε)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hmul : Real.log (1 / δ) ≤ (N : ℝ) * (-Real.log (1 - ν * ε)) :=
    (div_le_iff₀ hneglog_pos).mp hceil
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hlog_pow : Real.log ((1 - ν * ε) ^ N) ≤ Real.log δ := by
    rw [Real.log_pow]
    linarith
  exact (Real.log_le_log_iff (pow_pos h1_pos N) hδ0).mp hlog_pow

/-- The sample complexity bound is always at least `1` when `0 < ν ≤ 1` and `ε, δ ∈ (0, 1)`. -/
theorem sampleComplexityBound_pos {ν ε δ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < sampleComplexityBound ν ε δ := by
  have h1_pos : 0 < 1 - ν * ε := by nlinarith
  have h1_lt : 1 - ν * ε < 1 := by nlinarith
  have hneglog_pos : 0 < -Real.log (1 - ν * ε) := by linarith [Real.log_neg h1_pos h1_lt]
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  exact Nat.ceil_pos.mpr (div_pos hlog_pos hneglog_pos)

/-- **Lemma 2 (`lem:many-copy`, part 2 — Significance level bound)**:
For `ε, δ ∈ (0, 1)`, a verification operator `Ω` with positive spectral gap `ν > 0` and perfect
completeness for `|ψ⟩`, and `N ≥ ⌈ln(1/δ) / (-ln(1 - ν ε))⌉`, if the average infidelity of `N`
independent copies is at least `ε`, then all `N` tests pass with probability at most `δ`. -/
theorem many_copy_certification_bound {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {Ω : Matrix ι ι ℂ} (hΩ : IsTestEffect Ω) (hcomp : HasPerfectCompleteness Ω ψ)
    (hν0 : 0 < spectralGap ψ Ω) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sampleComplexityBound (spectralGap ψ Ω) ε δ ≤ N)
    (ρ : Fin N → Matrix ι ι ℂ) (hρ : ∀ j, IsDensityMatrix (ρ j))
    (havg : ε ≤ (∑ j : Fin N, pureInfidelity ψ (ρ j)) / (N : ℝ)) :
    ∏ j : Fin N, passProb Ω (ρ j) ≤ δ := by
  have hν1 : spectralGap ψ Ω ≤ 1 := spectralGap_le_one ψ Ω
  have hNpos : 0 < N := lt_of_lt_of_le (sampleComplexityBound_pos hν0 hν1 hε0 hε1 hδ0 hδ1) hN
  exact (many_copy_pass_prob_le hψ hΩ hcomp hNpos ρ hρ havg).trans
    (pow_one_sub_mul_le_of_sampleComplexityBound hν0 hν1 hε0 hε1 hδ0 hN)

/-- Lower bound on `secondEigenvalue ψ Ω` from any unit vector `v` orthogonal to `ψ`. -/
theorem re_inner_le_secondEigenvalue {ψ v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) (horth : ⟪ψ, v⟫_ℂ = 0) (Ω : Matrix ι ι ℂ) :
    (⟪v, WithLp.toLp 2 (Ω *ᵥ v.ofLp)⟫_ℂ).re ≤ secondEigenvalue ψ Ω := by
  let Q : Matrix ι ι ℂ := 1 - pureState ψ
  have hQv : Q *ᵥ v.ofLp = v.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, pureState_mulVec, horth, zero_smul, sub_zero]
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub (posSemidef_pureState ψ).isHermitian
  have hinner : ⟪v, WithLp.toLp 2 ((Q * Ω * Q) *ᵥ v.ofLp)⟫_ℂ =
      ⟪v, WithLp.toLp 2 (Ω *ᵥ v.ofLp)⟫_ℂ := by
    rw [← Matrix.mulVec_mulVec, hQv, ← Matrix.mulVec_mulVec]
    have h1 : ⟪v, WithLp.toLp 2 (Q *ᵥ (Ω *ᵥ v.ofLp))⟫_ℂ =
        ⟪WithLp.toLp 2 (Qᴴ *ᵥ v.ofLp), WithLp.toLp 2 (Ω *ᵥ v.ofLp)⟫_ℂ := by
      have hadj := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin Q)
        (WithLp.toLp 2 (Ω *ᵥ v.ofLp)) v
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hadj
      exact hadj.symm
    rw [h1, hQ_herm.eq, hQv]
  calc (⟪v, WithLp.toLp 2 (Ω *ᵥ v.ofLp)⟫_ℂ).re
      = (⟪v, WithLp.toLp 2 ((Q * Ω * Q) *ᵥ v.ofLp)⟫_ℂ).re := by rw [hinner]
    _ ≤ ‖⟪v, WithLp.toLp 2 ((Q * Ω * Q) *ᵥ v.ofLp)⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖WithLp.toLp 2 ((Q * Ω * Q) *ᵥ v.ofLp)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Q * Ω * Q‖ * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
          simpa using Matrix.l2_opNorm_mulVec (Q * Ω * Q) v
    _ = secondEigenvalue ψ Ω := by rw [hv]; simp [secondEigenvalue, Q]

/-- Exact computation of `secondEigenvalue ψ Ω` when `Ω` is diagonalized by an orthonormal basis
containing `ψ` at index `k₀`, with nonnegative real eigenvalues `μ` bounded above by `β` and
attaining `β` at some `k₁ ≠ k₀`. -/
theorem secondEigenvalue_eq_of_orthonormalBasis {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι)) (k₀ : κ) {ψ : EuclideanSpace ℂ ι}
    (hψ0 : b k₀ = ψ) {Ω : Matrix ι ι ℂ} (μ : κ → ℝ)
    (heig : ∀ k, Ω *ᵥ (b k).ofLp = (μ k : ℂ) • (b k).ofLp)
    (hμ_nn : ∀ k, k ≠ k₀ → 0 ≤ μ k) {β : ℝ} (hβ_nn : 0 ≤ β)
    (hμ_le : ∀ k, k ≠ k₀ → μ k ≤ β) (hattain : ∃ k₁, k₁ ≠ k₀ ∧ μ k₁ = β) :
    secondEigenvalue ψ Ω = β := by
  classical
  let Q : Matrix ι ι ℂ := 1 - pureState ψ
  have horth_ite : ∀ j k, ⟪b j, b k⟫_ℂ = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hQb : ∀ k, Q *ᵥ (b k).ofLp = if k = k₀ then 0 else (b k).ofLp := by
    intro k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, pureState_mulVec, ← hψ0, horth_ite]
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  have hBb : ∀ k, (Q * Ω * Q) *ᵥ (b k).ofLp =
      ((if k = k₀ then (0 : ℝ) else μ k : ℝ) : ℂ) • (b k).ofLp := by
    intro k
    rw [← Matrix.mulVec_mulVec, hQb k]
    split_ifs with hk
    · simp
    · rw [← Matrix.mulVec_mulVec, heig k, Matrix.mulVec_smul, hQb k, ite_eq_right (fun h ↦ hk h)]
  apply le_antisymm
  · rw [secondEigenvalue, Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hβ_nn fun v ↦ ?_
    let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Q * Ω * Q)
    have hTb : ∀ k, T (b k) = ((if k = k₀ then (0 : ℝ) else μ k : ℝ) : ℂ) • b k := by
      intro k
      apply WithLp.ofLp_injective 2
      exact hBb k
    have hv_rep : v = ∑ k, ⟪b k, v⟫_ℂ • b k := (b.sum_repr' v).symm
    have hTv : T v = ∑ k, (⟪b k, v⟫_ℂ * ((if k = k₀ then (0 : ℝ) else μ k : ℝ) : ℂ)) • b k := by
      conv_lhs => rw [hv_rep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hTb k, smul_smul]
    have hTv_sq : ‖T v‖ ^ 2 =
        ∑ k, ‖⟪b k, v⟫_ℂ‖ ^ 2 * (if k = k₀ then (0 : ℝ) else μ k) ^ 2 := by
      have h1 : ‖T v‖ ^ 2 = ∑ k, ‖⟪b k, T v⟫_ℂ‖ ^ 2 := by
        rw [← b.repr.norm_map (T v), EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [b.repr_apply_apply]
      rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoeff : ⟪b k, T v⟫_ℂ =
          ⟪b k, v⟫_ℂ * ((if k = k₀ then (0 : ℝ) else μ k : ℝ) : ℂ) := by
        rw [hTv, inner_sum]
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_right, horth_ite k k]
          simp only [↓reduceIte, mul_one]
        · intro j _ hjk
          rw [inner_smul_right, horth_ite k j,
            ite_eq_right (fun h : k = j ↦ absurd h.symm hjk), mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hcoeff, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have hv_sq : ‖v‖ ^ 2 = ∑ k, ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [b.repr_apply_apply]
    have hsq_le : ‖T v‖ ^ 2 ≤ (β * ‖v‖) ^ 2 := by
      rw [hTv_sq, mul_pow, hv_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmk : (if k = k₀ then (0 : ℝ) else μ k) ^ 2 ≤ β ^ 2 := by
        split_ifs with hk
        · simpa using sq_nonneg β
        · exact pow_le_pow_left₀ (hμ_nn k hk) (hμ_le k hk) 2
      have hmul := mul_le_mul_of_nonneg_left hmk (sq_nonneg ‖⟪b k, v⟫_ℂ‖)
      linarith
    nlinarith [norm_nonneg (T v), mul_nonneg hβ_nn (norm_nonneg v)]
  · rcases hattain with ⟨k₁, hk₁, hμ₁⟩
    have hv : ‖b k₁‖ = 1 := b.orthonormal.1 k₁
    have horth : ⟪ψ, b k₁⟫_ℂ = 0 := by
      rw [← hψ0, horth_ite]
      exact ite_eq_right (fun h ↦ hk₁ h.symm)
    have hre := re_inner_le_secondEigenvalue hv horth Ω
    have hin : (⟪b k₁, WithLp.toLp 2 (Ω *ᵥ (b k₁).ofLp)⟫_ℂ).re = β := by
      rw [heig k₁]
      have hEq : WithLp.toLp 2 ((μ k₁ : ℂ) • (b k₁).ofLp) = (μ k₁ : ℂ) • b k₁ := rfl
      rw [hEq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv, hμ₁]
      norm_num
    linarith

end SpectralGap

end Papers.arxiv_2606_09947
