module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2609_07388.WeakRowDiv

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Off-Diagonal Coupling Adjointness and Continuity

Quasi-static skew-adjointness, dynamic $B$-coupling Hermiticity adjointness, lack of global
symmetry for the combined off-diagonal coupling blocks, and $H^1 \to L^2$ continuity bounds for
`arXiv:2609.07388` (`v2`), proved under standard Lean axioms.

## Main declarations
* `couplingA12Alpha`, `couplingA21Alpha`, `couplingA12B`, `couplingA21B`, `couplingA12`,
  `couplingA21`, `couplingA21Div`, `couplingA21Div_eq_couplingA21_of_const_symm`.
* `sesqInner_couplingA12Alpha_eq_neg`, `sesqInner_couplingA12B_eq_of_isHermitian`,
  `couplingB_adjoint_iff_isHermitian`, `sesqInner_couplingA12_decomp`,
  `not_adjoint_and_not_skewAdjoint_couplingA12`.
* `couplingBoundL12`, `couplingBoundL21`, `norm_couplingA12_apply_le`, `opNorm_couplingA12_le`,
  `norm_couplingA21Div_apply_le`, `opNorm_couplingA21Div_le`, `norm_couplingA21_apply_le`,
  `opNorm_couplingA21_le`, `norm_couplingA21_apply_le_couplingBoundL21`.

## Source correspondence
* Section 3.2 (`eq:block-operators-vpr`): `couplingA12`, `couplingA21`, `couplingA12Alpha`,
  `couplingA21Alpha`, `couplingA12B`, `couplingA21B`.
* Appendix D.1, Lemma 6 (`lem: adjoint skew`): `sesqInner_couplingA12Alpha_eq_neg`.
* Appendix D.1, Lemma 7: `sesqInner_couplingA12B_eq_of_isHermitian`,
  `couplingB_adjoint_iff_isHermitian`.
* Appendix D.1, Corollary 2: `sesqInner_couplingA12_decomp`,
  `not_adjoint_and_not_skewAdjoint_couplingA12`.
* Appendix D.2, Lemma 8 (`lem:A12-continuity`): `couplingBoundL12`, `norm_couplingA12_apply_le`,
  `opNorm_couplingA12_le`.
* Appendix D.2, Lemma 9 (`lem:A21-continuity`): `couplingBoundL21`, `couplingA21Div`,
  `norm_couplingA21Div_apply_le`, `opNorm_couplingA21Div_le`, `norm_couplingA21_apply_le`,
  `opNorm_couplingA21_le`, `norm_couplingA21_apply_le_couplingBoundL21`.

## Formalization Notes
None. -/

public section
noncomputable section
namespace Papers.arxiv_2609_07388
open Filter MagneticSchrodinger MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

/-! ### 1. Coupling Operators, Quasi Skew-Adjointness, and Dynamic `B`-Adjointness -/
section CouplingDefs
variable {d : ℕ} {Ω : Opens (Euclid d)} {α B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {divα divαT colDivB : Euclid d → Fin d → ℂ} (ω ρ_f : ℝ)
  (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivαT : ∀ j, MemLp (fun x ↦ divαT x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Quasi-static pressure-to-momentum coupling operator `A₁₂^α p = (∇ · α) p + α ∇p`. -/
def couplingA12Alpha : ComplexH1 Ω →L[ℂ] ComplexL2Vec d Ω :=
  (vecScalarMulL hdivα).comp complexH1ToL2L + (matVecMulCouplingL hα).comp complexGradL
theorem couplingA12Alpha_def : couplingA12Alpha hα hdivα =
    (vecScalarMulL hdivα).comp complexH1ToL2L + (matVecMulCouplingL hα).comp complexGradL := by rfl
@[simp] theorem couplingA12Alpha_apply (p : ComplexH1 Ω) : couplingA12Alpha hα hdivα p =
    vecScalarMulL hdivα (complexH1ToL2L p) + matVecMulCouplingL hα (complexGradL p) := by rfl
/-- Quasi-static velocity-to-mass coupling operator `A₂₁^α v = α : ε(v)`. -/
def couplingA21Alpha : ComplexH1Vec d Ω →L[ℂ] ComplexL2 Ω :=
  (matDoubleContractL hα).comp complexSymmStrainL
theorem couplingA21Alpha_def :
    couplingA21Alpha hα = (matDoubleContractL hα).comp complexSymmStrainL := by rfl
@[simp] theorem couplingA21Alpha_apply (v : ComplexH1Vec d Ω) :
    couplingA21Alpha hα v = matDoubleContractL hα (complexSymmStrainL v) := by rfl
/-- Dynamic Darcy-mobility pressure-to-momentum coupling operator `A₁₂^B p = -i ω ρ_f B ∇p`. -/
def couplingA12B : ComplexH1 Ω →L[ℂ] ComplexL2Vec d Ω :=
  (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • ((matVecMulCouplingL hB).comp complexGradL)
theorem couplingA12B_def : couplingA12B ω ρ_f hB =
    (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • ((matVecMulCouplingL hB).comp complexGradL) := by rfl
@[simp] theorem couplingA12B_apply (p : ComplexH1 Ω) : couplingA12B ω ρ_f hB p =
    (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • matVecMulCouplingL hB (complexGradL p) := by rfl
/-- Dynamic Darcy-mobility coupling `A₂₁^B v = -i ω ρ_f ((∇ · Bᵀ) · v + Bᵀ : ∇v)`. -/
def couplingA21B : ComplexH1Vec d Ω →L[ℂ] ComplexL2 Ω :=
  (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • ((vecDotL hdivBT).comp complexH1VecToL2L +
    (matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)).comp complexVecGradL)
theorem couplingA21B_def : couplingA21B ω ρ_f hB hdivBT = (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) •
    ((vecDotL hdivBT).comp complexH1VecToL2L +
      (matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)).comp
        complexVecGradL) := by rfl
@[simp] theorem couplingA21B_apply (v : ComplexH1Vec d Ω) : couplingA21B ω ρ_f hB hdivBT v =
    (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • (vecDotL hdivBT (complexH1VecToL2L v) +
      matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
        (complexVecGradL v)) := by rfl
/-- Full pressure-to-momentum coupling operator `A₁₂ = A₁₂^α + A₁₂^B`. -/
def couplingA12 : ComplexH1 Ω →L[ℂ] ComplexL2Vec d Ω :=
  couplingA12Alpha hα hdivα + couplingA12B ω ρ_f hB
theorem couplingA12_def :
    couplingA12 ω ρ_f hα hdivα hB = couplingA12Alpha hα hdivα + couplingA12B ω ρ_f hB := by rfl
@[simp] theorem couplingA12_apply (p : ComplexH1 Ω) :
    couplingA12 ω ρ_f hα hdivα hB p = couplingA12Alpha hα hdivα p + couplingA12B ω ρ_f hB p := by
  rfl
/-- Full strain-form velocity-to-mass coupling operator `A₂₁ = A₂₁^α + A₂₁^B`. -/
def couplingA21 : ComplexH1Vec d Ω →L[ℂ] ComplexL2 Ω :=
  couplingA21Alpha hα + couplingA21B ω ρ_f hB hdivBT
theorem couplingA21_def :
    couplingA21 ω ρ_f hα hB hdivBT = couplingA21Alpha hα + couplingA21B ω ρ_f hB hdivBT := by rfl
@[simp] theorem couplingA21_apply (v : ComplexH1Vec d Ω) : couplingA21 ω ρ_f hα hB hdivBT v =
    couplingA21Alpha hα v + couplingA21B ω ρ_f hB hdivBT v := by rfl
/-- Divergence-form coupling operator `A₂₁^{div} v = ∇ · (α v) - i ω ρ_f ∇ · (B v)`. -/
def couplingA21Div : ComplexH1Vec d Ω →L[ℂ] ComplexL2 Ω :=
  (vecDotL hdivαT).comp complexH1VecToL2L +
    (matDoubleContractL (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j)).comp complexVecGradL +
    couplingA21B ω ρ_f hB hdivBT
theorem couplingA21Div_def : couplingA21Div ω ρ_f hα hdivαT hB hdivBT =
    (vecDotL hdivαT).comp complexH1VecToL2L +
      (matDoubleContractL (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j)).comp complexVecGradL +
      couplingA21B ω ρ_f hB hdivBT := by rfl
@[simp] theorem couplingA21Div_apply (v : ComplexH1Vec d Ω) :
    couplingA21Div ω ρ_f hα hdivαT hB hdivBT v = vecDotL hdivαT (complexH1VecToL2L v) +
      matDoubleContractL (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j) (complexVecGradL v) +
      couplingA21B ω ρ_f hB hdivBT v := by rfl
end CouplingDefs

section CouplingAdjoint
variable {d : ℕ} {Ω : Opens (Euclid d)} {α B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {divα divαT colDivB : Euclid d → Fin d → ℂ}
private theorem complexH1VecToL2L_incl (w : ComplexH10Vec d Ω) :
    complexH1VecToL2L (complexH10VecInclL w) = complexH10VecToL2L w :=
  PiLp.ext fun i ↦ by simp [complexH10ToL2L_apply]
private theorem sum_symm_mul_avg {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsSymm)
    (G : Fin d → Fin d → ℂ) : (∑ i : Fin d, ∑ j : Fin d, A i j * ((2 : ℂ)⁻¹ * (G i j + G j i))) =
      ∑ i : Fin d, ∑ j : Fin d, A i j * G i j := by
  have hswap : (∑ i : Fin d, ∑ j : Fin d, A i j * G j i) =
      ∑ i : Fin d, ∑ j : Fin d, A i j * G i j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A j i = A i j from congrFun (congrFun hA i) j]
  calc (∑ i : Fin d, ∑ j : Fin d, A i j * ((2 : ℂ)⁻¹ * (G i j + G j i)))
      = (2 : ℂ)⁻¹ * ((∑ i : Fin d, ∑ j : Fin d, A i j * G i j) +
          (∑ i : Fin d, ∑ j : Fin d, A i j * G j i)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, ∑ j : Fin d, A i j * G i j := by
        rw [hswap, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
private theorem complexSymmStrainL_apply_ae (v : ComplexH1Vec d Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ i j : Fin d, complexSymmStrainL v i j x =
      (2 : ℂ)⁻¹ * (complexVecGradL v i j x + complexVecGradL v j i x) :=
  eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
    filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (complexPartialDerivL j (v i) +
      complexPartialDerivL i (v j)), Lp.coeFn_add (complexPartialDerivL j (v i))
      (complexPartialDerivL i (v j))] with x hs ha
    rw [complexSymmStrainL_apply, hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply,
      complexVecGradL_apply, complexVecGradL_apply]
private theorem ae_eq_zero_of_test_integral_eq_zero {f : Euclid d → ℂ}
    (hf : MemLp f ∞ (volume.restrict (Ω : Set (Euclid d))))
    (h0 : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (Euclid d)), f x * (φ x : ℂ) = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), f x = 0 := by
  have hloc : LocallyIntegrableOn f (Ω : Set (Euclid d)) volume := fun x _ ↦
    ⟨(Ω : Set (Euclid d)) ∩ Metric.closedBall x 1,
      inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x zero_lt_one),
      hf.integrableOn_of_subset (by simp) inter_subset_left
        (((measure_mono inter_subset_right).trans_lt
          (isCompact_closedBall x 1).measure_lt_top).ne)⟩
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hcpt hts ↦ ?_)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hcpt, hts⟩; change ∫ x, (φ : Euclid d → ℝ) x • f x ∂volume = 0
  rw [← setIntegral_smul_eq_integral_smul φ, ← h0 φ]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by simp [Complex.real_smul, mul_comm]

/-- For a spatially constant symmetric Biot tensor `α₀`, `couplingA21Div = couplingA21`. -/
theorem couplingA21Div_eq_couplingA21_of_const_symm (ω ρ_f : ℝ)
    {α₀ : Matrix (Fin d) (Fin d) ℂ} (hα₀ : α₀.IsSymm)
    (hα : ∀ i j, MemLp (fun _ : Euclid d ↦ α₀ i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivαT : ∀ j, MemLp (fun x ↦ divαT x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowαT : HasWeakRowDivOn Ω (fun _ ↦ α₀.transpose) divαT)
    (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    couplingA21Div ω ρ_f hα hdivαT hB hdivBT = couplingA21 ω ρ_f hα hB hdivBT := by
  have hdiv0 (j : Fin d) : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), divαT x j = 0 :=
    ae_eq_zero_of_test_integral_eq_zero (hdivαT j) fun φ ↦ by
      have h1 := hasWeakRowDivOn_iff.mp hrowαT j φ
      rw [hasWeakRowDivOn_iff.mp (hasWeakRowDivOn_const Ω α₀.transpose) j φ] at h1
      simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h1
      exact neg_eq_zero.mp h1.symm
  refine ContinuousLinearMap.ext fun v ↦ ?_; rw [couplingA21Div_apply, couplingA21_apply]; congr 1
  refine Lp.ext ?_; filter_upwards [Lp.coeFn_add (vecDotL hdivαT (complexH1VecToL2L v))
      (matDoubleContractL (M := fun _ ↦ α₀.transpose) (fun j k ↦ hα k j) (complexVecGradL v)),
    vecDotL_apply_ae hdivαT (complexH1VecToL2L v),
    matDoubleContractL_apply_ae (M := fun _ ↦ α₀.transpose) (fun j k ↦ hα k j) (complexVecGradL v),
    matDoubleContractL_apply_ae hα (complexSymmStrainL v), eventually_all.mpr hdiv0,
    complexSymmStrainL_apply_ae v] with x ha hv hm1 hm2 hz hst
  rw [ha, Pi.add_apply, hv, hm1, couplingA21Alpha_apply, hm2,
    Finset.sum_eq_zero fun j _ ↦ by rw [hz j, zero_mul], zero_add]
  have hst' : (∑ i : Fin d, ∑ j : Fin d, α₀ i j * complexSymmStrainL v i j x) =
      ∑ i : Fin d, ∑ j : Fin d, α₀ i j *
        ((2 : ℂ)⁻¹ * (complexVecGradL v i j x + complexVecGradL v j i x)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hst i j]
  rw [hst', sum_symm_mul_avg hα₀ (fun i j ↦ complexVecGradL v i j x)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [show α₀ j i = α₀ i j from congrFun (congrFun hα₀ i) j]

/-- Skew-adjointness of `A₁₂^α` and `A₂₁^α` on `H¹₀` for a.e. real-valued symmetric `α`. -/
theorem sesqInner_couplingA12Alpha_eq_neg
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowα : HasWeakRowDivOn Ω α divα)
    (hα_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
    (p : ComplexH10 Ω) (v : ComplexH10Vec d Ω) :
    sesqInner (couplingA12Alpha hα hdivα (complexH10InclL p)) (complexH10VecToL2L v) =
      -sesqInner (complexH10ToL2L p) (couplingA21Alpha hα (complexH10VecInclL v)) := by
  rw [couplingA12Alpha_apply, ← complexH10ToL2L_apply, sesqInner_weakRowDiv_h10 hα hdivα hrowα p v,
    couplingA21Alpha_apply]; congr 2; refine Lp.ext ?_; let w := complexH10VecInclL v
  filter_upwards [matDoubleContractL_apply_ae (M := fun x ↦ (α x).map star)
      (fun i j ↦ memLp_star_top (hα i j)) (complexVecGradL w),
    matDoubleContractL_apply_ae hα (complexSymmStrainL w), hα_symm,
    complexSymmStrainL_apply_ae w] with x h1 h2 ⟨hreal, hsym⟩ hst
  rw [h1, h2]
  have hst' : (∑ i : Fin d, ∑ j : Fin d, α x i j * complexSymmStrainL w i j x) =
      ∑ i : Fin d, ∑ j : Fin d, α x i j *
        ((2 : ℂ)⁻¹ * (complexVecGradL w i j x + complexVecGradL w j i x)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hst i j]
  rw [hst', sum_symm_mul_avg hsym (fun i j ↦ complexVecGradL w i j x)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Complex.conj_eq_iff_im.mpr (hreal i j)]

/-- Adjointness of `A₁₂^B` and `A₂₁^B` on `H¹₀` when `B` is a.e. Hermitian. -/
theorem sesqInner_couplingA12B_eq_of_isHermitian (ω ρ_f : ℝ)
    (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (hHerm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), (B x).IsHermitian)
    (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    sesqInner (couplingA12B ω ρ_f hB (complexH10InclL p)) (complexH10VecToL2L w) =
      sesqInner (complexH10ToL2L p) (couplingA21B ω ρ_f hB hdivBT (complexH10VecInclL w)) := by
  rw [couplingA12B_apply, couplingA21B_apply, complexH1VecToL2L_incl, sesqInner_smul_left,
    sesqInner_smul_right, sesqInner_weakColDiv_h10 hB hdivBT hrowBT p w]
  have hc : star (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) = Complex.I * (ω : ℂ) * (ρ_f : ℂ) := by simp
  have heq : matVecMulCouplingL hB (complexGradL (complexH10InclL p)) =
      matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose) (fun j k ↦ memLp_star_top (hB k j))
        (complexGradL (complexH10InclL p)) := PiLp.ext fun j ↦ Lp.ext <| by
    filter_upwards [matVecMulCouplingL_apply_ae hB (complexGradL (complexH10InclL p)) j,
      matVecMulCouplingL_apply_ae (M := fun x ↦ (B x).conjTranspose)
        (fun j k ↦ memLp_star_top (hB k j)) (complexGradL (complexH10InclL p)) j, hHerm]
      with x h1 h2 hh
    rw [h1, h2]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp [show star (B x k j) = B x j k from congrFun (congrFun hh j) k]
  rw [hc, heq]; ring

/-- Characterization of dynamic `B`-coupling adjointness on `H¹₀` for continuous `B`:
`⟨A₁₂^B p, w⟩ = ⟨p, A₂₁^B w⟩` on `H¹₀ × H¹₀^d` iff `B_{kj}(x) = star (B_{jk}(x))` on `Ω`. -/
theorem couplingB_adjoint_iff_isHermitian {ω ρ_f : ℝ} (hω : ω ≠ 0) (hρ : ρ_f ≠ 0)
    (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (hB_cont : ∀ j k, ContinuousOn (fun x ↦ B x j k) (Ω : Set (Euclid d))) :
    (∀ (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω),
        sesqInner (couplingA12B ω ρ_f hB (complexH10InclL p)) (complexH10VecToL2L w) =
          sesqInner (complexH10ToL2L p) (couplingA21B ω ρ_f hB hdivBT (complexH10VecInclL w))) ↔
      ∀ x ∈ (Ω : Set (Euclid d)), ∀ j k : Fin d, B x k j = star (B x j k) := by
  refine ⟨fun hadj x₀ hx₀ j₀ k₀ ↦ ?_, fun hpt p w ↦ ?_⟩
  · let D : Euclid d → ℂ := fun x ↦ B x j₀ k₀ - star (B x k₀ j₀)
    suffices hD0 : D x₀ = 0 by simpa using congrArg star (sub_eq_zero.mp hD0).symm
    have hD_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), D x = 0 :=
      ae_eq_zero_of_test_integral_eq_zero ((hB j₀ k₀).sub (memLp_star_top (hB k₀ j₀))) fun ψ ↦ by
        obtain ⟨χ, _, hχ, _, hKχ, hχ_cpt, hχ_ts, _, _, _⟩ :=
          ψ.hasCompactSupport.exists_contDiff_cutoff_with_bounds Ω.isOpen ψ.tsupport_subset
        let χ_tf : 𝓓(Ω, ℝ) := ⟨χ, hχ, hχ_cpt, hχ_ts⟩
        let coord : Euclid d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single k₀ (1 : ℝ))
        obtain ⟨φ, hφ_coe⟩ :=
          TestFunction.exists_coe_eq_smul_of_contDiffOn coord.contDiff.contDiffOn χ_tf
        have hφ_fderiv : ∀ x ∈ tsupport (ψ : Euclid d → ℝ), ∀ k : Fin d,
            fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) =
              if k = k₀ then 1 else 0 := fun x hx k ↦ by
          have hnhds : (φ : Euclid d → ℝ) =ᶠ[𝓝 x] coord := by
            filter_upwards [isOpen_interior.mem_nhds (hKχ hx)] with y hy
            simpa [χ_tf, show χ y = 1 from interior_subset hy] using congrFun hφ_coe y
          rw [hnhds.fderiv_eq, coord.fderiv]
          simp [coord, EuclideanSpace.inner_single_left, eq_comm]
        have heq := hadj (ofRealTestFunctionH10 φ)
          (WithLp.toLp 2 (fun j ↦ if j = j₀ then ofRealTestFunctionH10 ψ else 0))
        rw [couplingA12B_apply, couplingA21B_apply, complexH1VecToL2L_incl, sesqInner_smul_left,
          sesqInner_smul_right, sesqInner_weakColDiv_h10 hB hdivBT hrowBT] at heq
        have hc : star (-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) =
            Complex.I * (ω : ℂ) * (ρ_f : ℂ) := by simp
        rw [hc] at heq
        let gφ := complexGradL (complexH10InclL (ofRealTestFunctionH10 φ))
        let diffVec : ComplexL2Vec d Ω := matVecMulCouplingL hB gφ -
          matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose)
            (fun j k ↦ memLp_star_top (hB k j)) gφ
        let wψ : ComplexH10Vec d Ω :=
          WithLp.toLp 2 (fun j ↦ if j = j₀ then ofRealTestFunctionH10 ψ else 0)
        have hprod : (Complex.I * (ω : ℂ) * (ρ_f : ℂ)) *
            sesqInner diffVec (complexH10VecToL2L wψ) = 0 := by
          rw [sesqInner_sub_left]; linear_combination -heq
        have hc_ne : Complex.I * (ω : ℂ) * (ρ_f : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
            (Complex.ofReal_ne_zero.mpr hρ)
        have hsub := (mul_eq_zero.mp hprod).resolve_left hc_ne
        rw [sesqInner_piLp, Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [wψ, hj])
          (fun h ↦ absurd (Finset.mem_univ j₀) h),
          show complexH10VecToL2L wψ j₀ = complexH10ToL2L (ofRealTestFunctionH10 ψ) by simp [wψ],
          sesqInner_lp2_eq_integral] at hsub
        rw [← hsub]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (matVecMulCouplingL hB gφ j₀)
            (matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose)
              (fun j k ↦ memLp_star_top (hB k j)) gφ j₀),
          matVecMulCouplingL_apply_ae hB gφ j₀,
          matVecMulCouplingL_apply_ae (M := fun x ↦ (B x).conjTranspose)
            (fun j k ↦ memLp_star_top (hB k j)) gφ j₀,
          eventually_all.mpr fun k ↦ complexPartialDerivL_ofTestFunction_ae k φ,
          complexH10ToL2L_ofRealTestFunctionH10_ae ψ] with x hdiff hm1 hm2 hdφx hψx
        have hd : diffVec j₀ x = (matVecMulCouplingL hB gφ j₀ -
            matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose)
              (fun j k ↦ memLp_star_top (hB k j)) gφ j₀) x := rfl
        rw [hd, hdiff, Pi.sub_apply, hm1, hm2, hψx, Complex.star_def, Complex.conj_ofReal,
          ← Finset.sum_sub_distrib]
        by_cases hxK : x ∈ tsupport (ψ : Euclid d → ℝ)
        · congr 1; rw [Finset.sum_eq_single k₀]
          · have hg0 : gφ k₀ x =
                (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k₀ 1) : ℂ) := by
              simpa only [gφ, complexH10InclL_ofRealTestFunctionH10, complexGradL_apply] using
                hdφx k₀
            rw [hg0, hφ_fderiv x hxK k₀]; simp [D]
          · intro k _ hk
            have hgk : gφ k x =
                (fderiv ℝ (φ : Euclid d → ℝ) x (EuclideanSpace.single k 1) : ℂ) := by
              simpa only [gφ, complexH10InclL_ofRealTestFunctionH10, complexGradL_apply] using
                hdφx k
            rw [hgk, hφ_fderiv x hxK k]; simp [hk]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · simp [image_eq_zero_of_notMem_tsupport hxK]
    exact Measure.eqOn_open_of_ae_eq hD_ae Ω.isOpen
      ((hB_cont j₀ k₀).sub (continuous_star.comp_continuousOn (hB_cont k₀ j₀)))
      continuousOn_const hx₀
  · refine sesqInner_couplingA12B_eq_of_isHermitian ω ρ_f hB hdivBT hrowBT ?_ p w
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    ext j k; change star (B x k j) = B x j k; exact (hpt x hx k j).symm

section CombinedDecomp
variable (ω ρ_f : ℝ)
  (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hrowα : HasWeakRowDivOn Ω α divα)
  (hα_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
  (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
  (hHerm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), (B x).IsHermitian)
include hrowα hα_symm hrowBT hHerm in
/-- Mixed adjoint decomposition `⟨A₁₂ p, v⟩ = -⟨p, A₂₁^α v⟩ + ⟨p, A₂₁^B v⟩` on `H¹₀`. -/
theorem sesqInner_couplingA12_decomp (p : ComplexH10 Ω) (v : ComplexH10Vec d Ω) :
    sesqInner (couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p)) (complexH10VecToL2L v) =
      -sesqInner (complexH10ToL2L p) (couplingA21Alpha hα (complexH10VecInclL v)) +
        sesqInner (complexH10ToL2L p) (couplingA21B ω ρ_f hB hdivBT (complexH10VecInclL v)) := by
  rw [couplingA12_apply, sesqInner_add_left,
    sesqInner_couplingA12Alpha_eq_neg hα hdivα hrowα hα_symm p v,
    sesqInner_couplingA12B_eq_of_isHermitian ω ρ_f hB hdivBT hrowBT hHerm p v]
include hrowα hα_symm hrowBT hHerm in
/-- Whenever both `A₂₁^α` and `A₂₁^B` pair nontrivially on `H¹₀ × H¹₀^d`, `A₁₂` and `A₂₁` are
neither globally adjoint nor globally skew-adjoint on `H¹₀`. -/
theorem not_adjoint_and_not_skewAdjoint_couplingA12
    (hα_ne : ∃ (p₁ : ComplexH10 Ω) (v₁ : ComplexH10Vec d Ω),
      sesqInner (complexH10ToL2L p₁) (couplingA21Alpha hα (complexH10VecInclL v₁)) ≠ 0)
    (hB_ne : ∃ (p₂ : ComplexH10 Ω) (v₂ : ComplexH10Vec d Ω),
      sesqInner (complexH10ToL2L p₂) (couplingA21B ω ρ_f hB hdivBT (complexH10VecInclL v₂)) ≠ 0) :
    (¬ ∀ (p : ComplexH10 Ω) (v : ComplexH10Vec d Ω),
        sesqInner (couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p)) (complexH10VecToL2L v) =
          sesqInner (complexH10ToL2L p) (couplingA21 ω ρ_f hα hB hdivBT (complexH10VecInclL v))) ∧
      (¬ ∀ (p : ComplexH10 Ω) (v : ComplexH10Vec d Ω),
        sesqInner (couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p)) (complexH10VecToL2L v) =
          -sesqInner (complexH10ToL2L p)
            (couplingA21 ω ρ_f hα hB hdivBT (complexH10VecInclL v))) := by
  refine ⟨fun hadj ↦ ?_, fun hskew ↦ ?_⟩
  · obtain ⟨p₁, v₁, hne⟩ := hα_ne; have h1 := hadj p₁ v₁
    rw [sesqInner_couplingA12_decomp ω ρ_f hα hdivα hrowα hα_symm hB hdivBT hrowBT hHerm p₁ v₁,
      couplingA21_apply, sesqInner_add_right] at h1
    have h0 : (2 : ℂ) * sesqInner (complexH10ToL2L p₁)
        (couplingA21Alpha hα (complexH10VecInclL v₁)) = 0 := by linear_combination -h1
    exact hne ((mul_eq_zero.mp h0).resolve_left two_ne_zero)
  · obtain ⟨p₂, v₂, hne⟩ := hB_ne; have h2 := hskew p₂ v₂
    rw [sesqInner_couplingA12_decomp ω ρ_f hα hdivα hrowα hα_symm hB hdivBT hrowBT hHerm p₂ v₂,
      couplingA21_apply, sesqInner_add_right] at h2
    have h0 : (2 : ℂ) * sesqInner (complexH10ToL2L p₂)
        (couplingA21B ω ρ_f hB hdivBT (complexH10VecInclL v₂)) = 0 := by linear_combination h2
    exact hne ((mul_eq_zero.mp h0).resolve_left two_ne_zero)
end CombinedDecomp
end CouplingAdjoint

/-! ### 2. Continuity and Operator-Norm Bounds for `A₁₂` and `A₂₁` -/
section ContinuityBounds
variable {d : ℕ} {Ω : Opens (Euclid d)} {α B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {divα divαT colDivB : Euclid d → Fin d → ℂ}
/-- Continuity constant `L₁₂(ω) = ‖∇ · α‖_{L^∞} + ‖α‖_{L^∞} + |ω| ρ_f ‖B‖_{L^∞}` for `A₁₂`. -/
def couplingBoundL12 (Ω : Opens (Euclid d)) (α : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (divα : Euclid d → Fin d → ℂ) (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) (ω ρ_f : ℝ) : ℝ :=
  vecEuclidEssSup Ω divα + matrixFrobEssSup Ω α + |ω| * ρ_f * matrixFrobEssSup Ω B
theorem couplingBoundL12_def (Ω : Opens (Euclid d)) (α : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (divα : Euclid d → Fin d → ℂ) (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) (ω ρ_f : ℝ) :
    couplingBoundL12 Ω α divα B ω ρ_f =
      vecEuclidEssSup Ω divα + matrixFrobEssSup Ω α + |ω| * ρ_f * matrixFrobEssSup Ω B := by rfl
/-- Nonnegativity of `couplingBoundL12` when `0 ≤ ρ_f`. -/
theorem couplingBoundL12_nonneg (Ω : Opens (Euclid d)) (α : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (divα : Euclid d → Fin d → ℂ) (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) (ω : ℝ)
    {ρ_f : ℝ} (hρ : 0 ≤ ρ_f) : 0 ≤ couplingBoundL12 Ω α divα B ω ρ_f := by
  rw [couplingBoundL12_def]; have h1 := vecEuclidEssSup_nonneg Ω divα
  have h2 := matrixFrobEssSup_nonneg Ω α; have h3 := matrixFrobEssSup_nonneg Ω B; positivity
/-- Continuity constant `L₂₁(ω)` for `A₂₁`. -/
def couplingBoundL21 (Ω : Opens (Euclid d)) (α : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (divαT : Euclid d → Fin d → ℂ) (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (colDivB : Euclid d → Fin d → ℂ) (ω ρ_f : ℝ) : ℝ :=
  vecEuclidEssSup Ω divαT + matrixFrobEssSup Ω α +
    |ω| * ρ_f * (vecEuclidEssSup Ω colDivB + matrixFrobEssSup Ω B)
theorem couplingBoundL21_def (Ω : Opens (Euclid d)) (α : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (divαT : Euclid d → Fin d → ℂ) (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (colDivB : Euclid d → Fin d → ℂ) (ω ρ_f : ℝ) :
    couplingBoundL21 Ω α divαT B colDivB ω ρ_f = vecEuclidEssSup Ω divαT + matrixFrobEssSup Ω α +
      |ω| * ρ_f * (vecEuclidEssSup Ω colDivB + matrixFrobEssSup Ω B) := by rfl
/-- Nonnegativity of `couplingBoundL21` when `0 ≤ ρ_f`. -/
theorem couplingBoundL21_nonneg (Ω : Opens (Euclid d)) (α : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (divαT : Euclid d → Fin d → ℂ) (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (colDivB : Euclid d → Fin d → ℂ) (ω : ℝ) {ρ_f : ℝ} (hρ : 0 ≤ ρ_f) :
    0 ≤ couplingBoundL21 Ω α divαT B colDivB ω ρ_f := by
  rw [couplingBoundL21_def]; have h1 := vecEuclidEssSup_nonneg Ω divαT
  have h2 := matrixFrobEssSup_nonneg Ω α; have h3 := vecEuclidEssSup_nonneg Ω colDivB
  have h4 := matrixFrobEssSup_nonneg Ω B; positivity
private theorem norm_neg_I_mul_real_mul_real (ω : ℝ) {ρ_f : ℝ} (hρ : 0 ≤ ρ_f) :
    ‖-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))‖ = |ω| * ρ_f := by
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hρ]

section ContinuityEst
variable {ω ρ_f : ℝ} (hρ : 0 ≤ ρ_f)
  (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivαT : ∀ j, MemLp (fun x ↦ divαT x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
include hρ in
private theorem norm_couplingA21B_apply_le (v : ComplexH1Vec d Ω) :
    ‖couplingA21B ω ρ_f hB hdivBT v‖ ≤
      |ω| * ρ_f * (vecEuclidEssSup Ω colDivB + matrixFrobEssSup Ω B) * ‖v‖ := by
  rw [couplingA21B_apply, norm_smul, norm_neg_I_mul_real_mul_real ω hρ, mul_assoc (|ω| * ρ_f)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg ω) hρ)
  have h1 := (norm_vecDotL_le hdivBT _).trans
    (mul_le_mul_of_nonneg_left (norm_complexH1VecToL2L_le v) (vecEuclidEssSup_nonneg Ω colDivB))
  have h2 : ‖matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
      (complexVecGradL v)‖ ≤ matrixFrobEssSup Ω B * ‖v‖ := by
    have hle := (norm_matDoubleContractL_le (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
      (complexVecGradL v)).trans (mul_le_mul_of_nonneg_left (norm_complexVecGradL_le v)
        (matrixFrobEssSup_nonneg Ω _))
    rwa [matrixFrobEssSup_transpose Ω B] at hle
  linarith [norm_add_le (vecDotL hdivBT (complexH1VecToL2L v))
    (matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j) (complexVecGradL v))]
include hρ in
/-- Continuity estimate `‖A₁₂ p‖_{L²} ≤ L₁₂(ω) ‖p‖_{H¹}` for `p ∈ H¹(Ω; ℂ)`. -/
theorem norm_couplingA12_apply_le (p : ComplexH1 Ω) :
    ‖couplingA12 ω ρ_f hα hdivα hB p‖ ≤ couplingBoundL12 Ω α divα B ω ρ_f * ‖p‖ := by
  rw [couplingA12_apply, couplingA12Alpha_apply, couplingA12B_apply, couplingBoundL12_def]
  have h1 := (norm_vecScalarMulL_le hdivα _).trans
    (mul_le_mul_of_nonneg_left (norm_complexH1ToL2L_le p) (vecEuclidEssSup_nonneg Ω divα))
  have h2 := (norm_matVecMulCouplingL_le hα _).trans
    (mul_le_mul_of_nonneg_left (norm_complexGradL_le p) (matrixFrobEssSup_nonneg Ω α))
  have hB0 := (norm_matVecMulCouplingL_le hB _).trans
    (mul_le_mul_of_nonneg_left (norm_complexGradL_le p) (matrixFrobEssSup_nonneg Ω B))
  have h3 : ‖(-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • matVecMulCouplingL hB (complexGradL p)‖ ≤
      |ω| * ρ_f * matrixFrobEssSup Ω B * ‖p‖ := by
    rw [norm_smul, norm_neg_I_mul_real_mul_real ω hρ, mul_assoc (|ω| * ρ_f)]
    exact mul_le_mul_of_nonneg_left hB0 (mul_nonneg (abs_nonneg ω) hρ)
  linarith [norm_add_le (vecScalarMulL hdivα (complexH1ToL2L p) +
    matVecMulCouplingL hα (complexGradL p))
    ((-(Complex.I * (ω : ℂ) * (ρ_f : ℂ))) • matVecMulCouplingL hB (complexGradL p)),
    norm_add_le (vecScalarMulL hdivα (complexH1ToL2L p)) (matVecMulCouplingL hα (complexGradL p))]
include hρ in
/-- Operator-norm bound `‖A₁₂‖ ≤ L₁₂(ω)` on `H¹(Ω; ℂ) →L[ℂ] L²(Ω; ℂ^d)`. -/
theorem opNorm_couplingA12_le :
    ‖couplingA12 ω ρ_f hα hdivα hB‖ ≤ couplingBoundL12 Ω α divα B ω ρ_f :=
  ContinuousLinearMap.opNorm_le_bound _ (couplingBoundL12_nonneg Ω α divα B ω hρ)
    (norm_couplingA12_apply_le hρ hα hdivα hB)
include hρ in
/-- Continuity estimate `‖A₂₁^{div} v‖_{L²} ≤ L₂₁(ω) ‖v‖_{H¹}` on `H¹(Ω; ℂ^d)`. -/
theorem norm_couplingA21Div_apply_le (v : ComplexH1Vec d Ω) :
    ‖couplingA21Div ω ρ_f hα hdivαT hB hdivBT v‖ ≤
      couplingBoundL21 Ω α divαT B colDivB ω ρ_f * ‖v‖ := by
  rw [couplingA21Div_apply, couplingBoundL21_def]
  have h1 := (norm_vecDotL_le hdivαT _).trans
    (mul_le_mul_of_nonneg_left (norm_complexH1VecToL2L_le v) (vecEuclidEssSup_nonneg Ω divαT))
  have h2 : ‖matDoubleContractL (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j)
      (complexVecGradL v)‖ ≤ matrixFrobEssSup Ω α * ‖v‖ := by
    have hle := (norm_matDoubleContractL_le (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j)
      (complexVecGradL v)).trans (mul_le_mul_of_nonneg_left (norm_complexVecGradL_le v)
        (matrixFrobEssSup_nonneg Ω _))
    rwa [matrixFrobEssSup_transpose Ω α] at hle
  linarith [norm_couplingA21B_apply_le (ω := ω) hρ hB hdivBT v,
    norm_add_le (vecDotL hdivαT (complexH1VecToL2L v) +
      matDoubleContractL (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j) (complexVecGradL v))
      (couplingA21B ω ρ_f hB hdivBT v),
    norm_add_le (vecDotL hdivαT (complexH1VecToL2L v))
      (matDoubleContractL (M := fun x ↦ (α x).transpose) (fun j k ↦ hα k j) (complexVecGradL v))]
include hρ in
/-- Operator-norm bound `‖A₂₁^{div}‖ ≤ L₂₁(ω)` on `H¹(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ)`. -/
theorem opNorm_couplingA21Div_le :
    ‖couplingA21Div ω ρ_f hα hdivαT hB hdivBT‖ ≤ couplingBoundL21 Ω α divαT B colDivB ω ρ_f :=
  ContinuousLinearMap.opNorm_le_bound _ (couplingBoundL21_nonneg Ω α divαT B colDivB ω hρ)
    (norm_couplingA21Div_apply_le hρ hα hdivαT hB hdivBT)
include hρ in
/-- Continuity estimate for the strain-form coupling operator `A₂₁` on `H¹(Ω; ℂ^d)`. -/
theorem norm_couplingA21_apply_le (v : ComplexH1Vec d Ω) : ‖couplingA21 ω ρ_f hα hB hdivBT v‖ ≤
    (matrixFrobEssSup Ω α + |ω| * ρ_f * (vecEuclidEssSup Ω colDivB + matrixFrobEssSup Ω B)) *
      ‖v‖ := by
  rw [couplingA21_apply, couplingA21Alpha_apply]
  have h1 := (norm_matDoubleContractL_le hα _).trans (mul_le_mul_of_nonneg_left
    ((norm_complexSymmStrainL_le v).trans (norm_complexVecGradL_le v))
    (matrixFrobEssSup_nonneg Ω α))
  linarith [norm_couplingA21B_apply_le (ω := ω) hρ hB hdivBT v,
    norm_add_le (matDoubleContractL hα (complexSymmStrainL v)) (couplingA21B ω ρ_f hB hdivBT v)]
include hρ in
/-- Operator-norm bound for the strain-form coupling operator `A₂₁`. -/
theorem opNorm_couplingA21_le : ‖couplingA21 ω ρ_f hα hB hdivBT‖ ≤
    matrixFrobEssSup Ω α + |ω| * ρ_f * (vecEuclidEssSup Ω colDivB + matrixFrobEssSup Ω B) :=
  ContinuousLinearMap.opNorm_le_bound _ (by
    have h1 := matrixFrobEssSup_nonneg Ω α; have h2 := vecEuclidEssSup_nonneg Ω colDivB
    have h3 := matrixFrobEssSup_nonneg Ω B; positivity) (norm_couplingA21_apply_le hρ hα hB hdivBT)
end ContinuityEst

/-- Continuity bound `‖A₂₁ v‖_{L²} ≤ L₂₁(ω) ‖v‖_{H¹}` for the strain-form operator `A₂₁`. -/
theorem norm_couplingA21_apply_le_couplingBoundL21 {ω ρ_f : ℝ} (hρ : 0 ≤ ρ_f)
    (divαT : Euclid d → Fin d → ℂ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ j k, MemLp (fun x ↦ B x j k) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : ComplexH1Vec d Ω) :
    ‖couplingA21 ω ρ_f hα hB hdivBT v‖ ≤ couplingBoundL21 Ω α divαT B colDivB ω ρ_f * ‖v‖ :=
  (norm_couplingA21_apply_le hρ hα hB hdivBT v).trans (mul_le_mul_of_nonneg_right (by
    rw [couplingBoundL21_def]; linarith [vecEuclidEssSup_nonneg Ω divαT]) (norm_nonneg v))
end ContinuityBounds

end Papers.arxiv_2609_07388
end
