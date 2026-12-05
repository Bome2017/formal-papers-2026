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

public import PaperLib.NumericalAnalysis.FiniteElement.ComplexBabuska
public import Papers.arxiv_2609_07388.GalerkinDiscretization
public import Papers.arxiv_2609_07388.SplittingScheme

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Step 3 Instantaneous Coupling and End-to-End Biot--Allard Splitting Synthesis

Section 4 Step 3 PDE instantaneous coupling (`Θ = Θ_R + Θ_I`, Hermitian kernel `H`, real-part
annihilation for skew-Hermitian `B = i B_I`, Cauchy--Schwarz bound on `B_R`), `H¹` coercivity of
`A₁₁`, Riesz operator synthesis via `ComplexBabuska`, and assembled splitting-step equivalence in
`arXiv:2609.07388` (`v2`), proved under standard Lean axioms.

## Source correspondence
- Step 3 (`SplittingarXivV2.tex` L879–1020): `couplingAlpha_instSum_eq`,
  `re_couplingAlpha_instSum_eq_zero`, `instCouplingTheta`, `instCouplingH`,
  `isHermitian_instCouplingH`, `instCouplingTheta_eq_integral_doubleContract`,
  `mobilityRealHermitian`, `re_instCouplingTheta_eq_zero_of_skewHermitian`,
  `instCouplingTheta_eq_two_re_of_isHermitian`, `re_instCouplingTheta_split`,
  `abs_re_instCouplingTheta_le`.
- Continuous/Galerkin synthesis: `poroelasticAlpha11H1`, `re_poroelasticA11Sesq_ge_h1`,
  `sesqSubspaceRestrict`, `sesqToRieszOp`, `biotRieszA11`–`biotRieszA22`,
  `existsUnique_biotGalerkin_*`, `tendsto_biotGalerkin_splittingIterSeq_*`,
  `isSplittingStep_biotRiesz_iff_galerkinMatrix`.

## Formalization Notes
- Step 3 (L893–895): over `ℂ`, `⟨∇·(α e₂), e₁⟩ + ⟨α : ε(e₁), e₂⟩ = 2i Im⟨α : ε(e₁), e₂⟩` has zero
  real part (`re_couplingAlpha_instSum_eq_zero`) rather than vanishing identically.
- Step 3 (L946–958, L1018): for Hermitian `B_R`, `Expression_Theta` equals
  `2 Re(iωρ_f ∫ (B_R e₁)·conj(∇e₂)) = ∫ H : B_R` (purely real rather than purely imaginary),
  invalidating `Re(Θ_R) = 0`; see `BiotAllardWitnesses.lean` for counterexamples. -/

public section
noncomputable section
namespace Papers.arxiv_2609_07388

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Step 3 PDE Instantaneous Coupling Decomposition (`Θ = Θ_R + Θ_I`) -/

section Step3InstantaneousCoupling
variable {d : ℕ} {Ω : Opens (Euclid d)} {α B B₁ B₂ : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {divα colDivB : Euclid d → Fin d → ℂ}

private theorem integrable_matrixVecMul_conj
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (u w : ComplexL2Vec d Ω) :
    Integrable (fun x ↦ ∑ i, ∑ j, B x i j * u j x * star (w i x)) (volume.restrict ↑Ω) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (L2.integrable_inner (w i) (scalarMulL (hB i j) (u j))).congr <| by
      filter_upwards [scalarMulL_apply_ae (hB i j) (u j)] with x hx
      simp [RCLike.inner_apply, hx, mul_assoc]

/-- Complex skew-adjoint identity: `⟨A₁₂^α q, v⟩ + ⟨A₂₁^α v, q⟩ = 2i Im⟨A₂₁^α v, q⟩`. -/
theorem couplingAlpha_instSum_eq (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hrowα : HasWeakRowDivOn Ω α divα)
    (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) :
    sesqInner (couplingA12Alpha hα hdivα (complexH10InclL q)) (complexH10VecToL2L v) +
        sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L q) =
      2 * Complex.I * ((sesqInner (couplingA21Alpha hα (complexH10VecInclL v))
        (complexH10ToL2L q)).im : ℂ) := by
  rw [sesqInner_couplingA12Alpha_eq_neg hα hdivα hrowα hα_symm q v,
    ← conj_sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L q)]
  apply Complex.ext <;> [simp; (simp; ring)]

/-- Real-part annihilation of the effective-stress instantaneous coupling on `H¹₀`. -/
theorem re_couplingAlpha_instSum_eq_zero
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hrowα : HasWeakRowDivOn Ω α divα)
    (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) :
    (sesqInner (couplingA12Alpha hα hdivα (complexH10InclL q)) (complexH10VecToL2L v) +
      sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L q)).re = 0 := by
  rw [couplingAlpha_instSum_eq hα hdivα hrowα hα_symm v q]; simp

/-- Step 3 mobility instantaneous coupling functional `Θ(B, v, q)` (`Expression_Theta`). -/
def instCouplingTheta (ω ρ_f : ℝ) (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) : ℂ := -(Complex.I * (ω : ℂ) * (ρ_f : ℂ)) *
  (sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL q))) (complexH10VecToL2L v) -
    sesqInner (matrixVecMulL hB (complexH10VecToL2L v)) (complexGradL (complexH10InclL q)))
theorem instCouplingTheta_def (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) :
    instCouplingTheta ω ρ_f hB = fun v q ↦ -(Complex.I * (ω : ℂ) * (ρ_f : ℂ)) *
      (sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL q))) (complexH10VecToL2L v) -
        sesqInner (matrixVecMulL hB (complexH10VecToL2L v)) (complexGradL (complexH10InclL q))) :=
  by rfl
@[simp] theorem instCouplingTheta_apply (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (v : ComplexH10Vec d Ω)
    (q : ComplexH10 Ω) : instCouplingTheta ω ρ_f hB v q = -(Complex.I * (ω : ℂ) * (ρ_f : ℂ)) *
      (sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL q))) (complexH10VecToL2L v) -
        sesqInner (matrixVecMulL hB (complexH10VecToL2L v)) (complexGradL (complexH10InclL q))) :=
  by rfl

/-- Step 3 equivalence linking `instCouplingTheta` with `⟨A₁₂^B q, v⟩ + ⟨A₂₁^B v, q⟩`. -/
theorem instCouplingTheta_eq_couplingB_sum (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict ↑Ω))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) : instCouplingTheta ω ρ_f hB v q =
      sesqInner (couplingA12B ω ρ_f hB (complexH10InclL q)) (complexH10VecToL2L v) +
        sesqInner (couplingA21B ω ρ_f hB hdivBT (complexH10VecInclL v)) (complexH10ToL2L q) := by
  have hincl : complexH1VecToL2L (complexH10VecInclL v) = complexH10VecToL2L v :=
    PiLp.ext fun i ↦ by simp [complexH10ToL2L_apply]
  rw [couplingA12B_apply, couplingA21B_apply, sesqInner_smul_left, sesqInner_smul_left,
    matVecMulCouplingL_eq_matrixVecMulL, hincl,
    sesqInner_weakColDiv_grad_h10 hB hdivBT hrowBT v q, instCouplingTheta_apply]; ring

/-- Weak-form instantaneous coupling decomposition into effective-stress and `Θ(B, v, q)`. -/
theorem weakFormCoupling_sum_eq (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (v : ComplexH10Vec d Ω)
    (q : ComplexH10 Ω) : weakFormA12Sesq ω ρ_f hα hdivα hB q v +
      weakFormA21Sesq ω ρ_f hα hB v q = (sesqInner (couplingA12Alpha hα hdivα
        (complexH10InclL q)) (complexH10VecToL2L v) + sesqInner (couplingA21Alpha hα
        (complexH10VecInclL v)) (complexH10ToL2L q)) + instCouplingTheta ω ρ_f hB v q := by
  rw [weakFormA12Sesq_eq_alpha_sub_B, weakFormA21Sesq_apply, matVecMulCouplingL_eq_matrixVecMulL,
    sesqInner_smul_left, instCouplingTheta_apply]; ring

/-- Step 3 Hermitian contraction kernel `H(v, q)` (`Theta_representation`, L966–972). -/
def instCouplingH (ω ρ_f : ℝ) (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) (x : Euclid d) :
    Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ -(Complex.I * (ω : ℂ) * (ρ_f : ℂ)) *
  (complexGradL (complexH10InclL q) j x * star (complexH10VecToL2L v i x) -
    complexH10VecToL2L v j x * star (complexGradL (complexH10InclL q) i x))
@[simp] theorem instCouplingH_apply (ω ρ_f : ℝ) (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω)
    (x : Euclid d) (i j : Fin d) : instCouplingH ω ρ_f v q x i j =
      -(Complex.I * (ω : ℂ) * (ρ_f : ℂ)) * (complexGradL (complexH10InclL q) j x *
        star (complexH10VecToL2L v i x) - complexH10VecToL2L v j x *
          star (complexGradL (complexH10InclL q) i x)) := by rfl
/-- Pointwise Hermiticity `H† = H` of `instCouplingH` (Step 3, L979). -/
theorem isHermitian_instCouplingH (ω ρ_f : ℝ) (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω)
    (x : Euclid d) : (instCouplingH ω ρ_f v q x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, instCouplingH_apply, Complex.star_def, map_mul,
    map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]; ring
/-- Exact integral double-contraction `Θ = ∫_Ω H(v, q) : B` (`Theta_representation`, L975). -/
theorem instCouplingTheta_eq_integral_doubleContract (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) : instCouplingTheta ω ρ_f hB v q =
      ∫ x in (Ω : Set (Euclid d)), matrixDoubleContract (instCouplingH ω ρ_f v q x) (B x) := by
  rw [instCouplingTheta_apply, sesqInner_matrixVecMulL hB, sesqInner_matrixVecMulL hB,
    ← integral_sub (integrable_matrixVecMul_conj hB _ _) (integrable_matrixVecMul_conj hB _ _),
    ← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [matrixDoubleContract_apply, instCouplingH_apply, mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Real-Hermitian part `B_R(x) = 2⁻¹ (B(x) + B(x)†)` of `B` (equal to `Re B` when symmetric). -/
def mobilityRealHermitian (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) (x : Euclid d) :
    Matrix (Fin d) (Fin d) ℂ := (2 : ℂ)⁻¹ • (B x + (B x).conjTranspose)
@[simp] theorem mobilityRealHermitian_apply (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (x : Euclid d) (i j : Fin d) : mobilityRealHermitian B x i j =
      (2 : ℂ)⁻¹ * (B x i j + star (B x j i)) := by simp [mobilityRealHermitian]
theorem isHermitian_mobilityRealHermitian (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (x : Euclid d) : (mobilityRealHermitian B x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, mobilityRealHermitian_apply, star_mul',
    star_add, star_star, show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num]; ring
theorem memLp_mobilityRealHermitian (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) :
    ∀ i j, MemLp (fun x ↦ mobilityRealHermitian B x i j) ∞ (volume.restrict ↑Ω) := fun i j ↦ by
  convert ((hB i j).add (memLp_star_top (hB j i))).const_mul (2 : ℂ)⁻¹ using 1
  ext x; simp [mobilityRealHermitian_apply]
theorem mobilityRealHermitian_eq_self_of_isHermitian {x : Euclid d} (hh : (B x).IsHermitian) :
    mobilityRealHermitian B x = B x := by
  ext i j; rw [mobilityRealHermitian_apply, show star (B x j i) = B x i j from
    congrFun (congrFun hh i) j, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

/-- Pointwise Hermitian/skew-Hermitian decomposition `B = B_R + i B_H`. -/
theorem mobility_decomp (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) (x : Euclid d) :
    B x = mobilityRealHermitian B x + Complex.I • mobilityImagHermitian B x := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mobilityRealHermitian_apply,
    mobilityImagHermitian_apply]
  rw [← mul_assoc, show Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ by
    field_simp [Complex.I_ne_zero]]; ring

/-- Additivity `Θ(B₁ + B₂) = Θ(B₁) + Θ(B₂)`. -/
theorem instCouplingTheta_add (ω ρ_f : ℝ)
    (hB₁ : ∀ i j, MemLp (fun x ↦ B₁ x i j) ∞ (volume.restrict ↑Ω))
    (hB₂ : ∀ i j, MemLp (fun x ↦ B₂ x i j) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B₁ x i j + B₂ x i j) ∞ (volume.restrict ↑Ω))
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) : instCouplingTheta ω ρ_f hB v q =
      instCouplingTheta ω ρ_f hB₁ v q + instCouplingTheta ω ρ_f hB₂ v q := by
  have hsplit (u w : ComplexL2Vec d Ω) : sesqInner (matrixVecMulL hB u) w =
      sesqInner (matrixVecMulL hB₁ u) w + sesqInner (matrixVecMulL hB₂ u) w := by
    rw [sesqInner_matrixVecMulL hB, sesqInner_matrixVecMulL hB₁, sesqInner_matrixVecMulL hB₂, ←
      integral_add (integrable_matrixVecMul_conj hB₁ u w) (integrable_matrixVecMul_conj hB₂ u w)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp_rw [add_mul, Finset.sum_add_distrib])
  rw [instCouplingTheta_apply ω ρ_f hB, instCouplingTheta_apply ω ρ_f hB₁,
    instCouplingTheta_apply ω ρ_f hB₂, hsplit, hsplit]; ring

private theorem star_sesqInner_matrixVecMulL_of_conjTranspose
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (σ : ℂ)
    (hσ : ∀ᵐ x ∂volume.restrict ↑Ω, (B x).conjTranspose = σ • B x) (u w : ComplexL2Vec d Ω) :
    star (sesqInner (matrixVecMulL hB w) u) = σ * sesqInner (matrixVecMulL hB u) w := by
  rw [sesqInner_matrixVecMulL hB, sesqInner_matrixVecMulL hB, Complex.star_def, ← integral_conj,
    ← integral_const_mul]; refine integral_congr_ae ?_; filter_upwards [hσ] with x hx
  simp only [map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (B x j i) = σ * B x i j := by
    simpa [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun hx i) j
  rw [← Complex.star_def, hij]; ring

/-- Step 3, Case 2 (`Θ_I`): for skew-Hermitian `B` (`B† = -B`), `Re(Θ(B, v, q)) = 0`. -/
theorem re_instCouplingTheta_eq_zero_of_skewHermitian (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hskew : ∀ᵐ x ∂volume.restrict ↑Ω, (B x).conjTranspose = -(B x))
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) : (instCouplingTheta ω ρ_f hB v q).re = 0 := by
  have h1 := congrArg star (star_sesqInner_matrixVecMulL_of_conjTranspose hB (-1)
    (hskew.mono fun _ hx ↦ by simp [hx]) (complexH10VecToL2L v)
    (complexGradL (complexH10InclL q)))
  rw [star_star, star_mul', show star (-1 : ℂ) = -1 by norm_num, neg_one_mul] at h1
  rw [instCouplingTheta_apply, h1]
  set z := sesqInner (matrixVecMulL hB (complexH10VecToL2L v)) (complexGradL (complexH10InclL q))
  rw [show -(Complex.I * (ω : ℂ) * (ρ_f : ℂ)) * (-star z - z) = Complex.I *
    ((ω * ρ_f * (2 * z.re) : ℝ) : ℂ) by apply Complex.ext <;> [simp; (simp; ring)]]; simp

/-- Step 3, Case 1 corrected (`Θ_R`): for Hermitian `B`, `Θ(B, v, q) = 2 Re(iωρ_f ⟨B v, ∇q⟩)`,
which is purely REAL rather than purely imaginary. -/
theorem instCouplingTheta_eq_two_re_of_isHermitian (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hHerm : ∀ᵐ x ∂volume.restrict ↑Ω, (B x).IsHermitian)
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) :
    instCouplingTheta ω ρ_f hB v q = ((2 * (Complex.I * (ω : ℂ) * (ρ_f : ℂ) *
      sesqInner (matrixVecMulL hB (complexH10VecToL2L v))
        (complexGradL (complexH10InclL q))).re : ℝ) : ℂ) := by
  have h1 := congrArg star (star_sesqInner_matrixVecMulL_of_conjTranspose hB 1
    (hHerm.mono fun _ hx ↦ by simpa using hx.eq) (complexH10VecToL2L v)
    (complexGradL (complexH10InclL q)))
  rw [star_star, one_mul] at h1; rw [instCouplingTheta_apply, h1]
  apply Complex.ext <;> [(simp; ring); simp]

/-- Exact Step 3 real-part identity for arbitrary `B ∈ L^∞`: only `B_R` contributes to `Re(Θ)`. -/
theorem re_instCouplingTheta_split (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) :
    (instCouplingTheta ω ρ_f hB v q).re = 2 * (Complex.I * (ω : ℂ) * (ρ_f : ℂ) *
      sesqInner (matrixVecMulL (memLp_mobilityRealHermitian hB) (complexH10VecToL2L v))
        (complexGradL (complexH10InclL q))).re := by
  let BI : Euclid d → Matrix (Fin d) (Fin d) ℂ := fun x ↦ Complex.I • mobilityImagHermitian B x
  have hBI : ∀ i j, MemLp (fun x ↦ BI x i j) ∞ (volume.restrict ↑Ω) :=
    fun i j ↦ (memLp_mobilityImagHermitian hB i j).const_mul Complex.I
  have hsum : ∀ i j, MemLp (fun x ↦ mobilityRealHermitian B x i j + BI x i j) ∞
      (volume.restrict ↑Ω) := fun i j ↦ (hB i j).ae_eq (Filter.Eventually.of_forall fun x ↦
    congrFun (congrFun (mobility_decomp B x) i) j)
  have hM (u : ComplexL2Vec d Ω) : matrixVecMulL hB u = matrixVecMulL hsum u := PiLp.ext fun i ↦
    Lp.ext <| by
      filter_upwards [matrixVecMulL_apply_ae hB u, matrixVecMulL_apply_ae hsum u] with x h1 h2
      rw [h1 i, h2 i]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Matrix.add_apply, ← mobility_decomp B x]
  have hskew : ∀ᵐ x ∂volume.restrict ↑Ω, (BI x).conjTranspose = -(BI x) :=
    Filter.Eventually.of_forall fun x ↦ by
      ext i j
      have hij : star (mobilityImagHermitian B x j i) = mobilityImagHermitian B x i j :=
        congrFun (congrFun (isHermitian_mobilityImagHermitian B x) i) j
      simp only [BI, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul', show star Complex.I = -Complex.I by simp, hij]; ring
  rw [show instCouplingTheta ω ρ_f hB v q = instCouplingTheta ω ρ_f hsum v q by
      rw [instCouplingTheta_apply ω ρ_f hB, instCouplingTheta_apply ω ρ_f hsum, hM, hM],
    instCouplingTheta_add ω ρ_f (memLp_mobilityRealHermitian hB) hBI hsum v q, Complex.add_re,
    re_instCouplingTheta_eq_zero_of_skewHermitian ω ρ_f hBI hskew v q, add_zero,
    instCouplingTheta_eq_two_re_of_isHermitian ω ρ_f (memLp_mobilityRealHermitian hB)
      (Filter.Eventually.of_forall (isHermitian_mobilityRealHermitian B)) v q, Complex.ofReal_re]

/-- Sharp Cauchy--Schwarz bound `|Re(Θ)| ≤ 2 |ω| |ρ_f| ‖B_R‖_{L^∞} ‖v‖_{L²} ‖∇q‖_{L²}`. -/
theorem abs_re_instCouplingTheta_le (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (v : ComplexH10Vec d Ω) (q : ComplexH10 Ω) : |(instCouplingTheta ω ρ_f hB v q).re| ≤
      2 * |ω| * |ρ_f| * matrixFrobEssSup Ω (mobilityRealHermitian B) *
        ‖complexH10VecToL2L v‖ * ‖complexGradL (complexH10InclL q)‖ := by
  rw [re_instCouplingTheta_split]
  have hmv : ‖matrixVecMulL (memLp_mobilityRealHermitian hB) (complexH10VecToL2L v)‖ ≤
      matrixFrobEssSup Ω (mobilityRealHermitian B) * ‖complexH10VecToL2L v‖ := by
    rw [← matVecMulCouplingL_eq_matrixVecMulL]; exact norm_matVecMulCouplingL_le _ _
  have hcs : |(Complex.I * (ω : ℂ) * (ρ_f : ℂ) * sesqInner (matrixVecMulL
      (memLp_mobilityRealHermitian hB) (complexH10VecToL2L v))
      (complexGradL (complexH10InclL q))).re| ≤ |ω| * |ρ_f| * (matrixFrobEssSup Ω
      (mobilityRealHermitian B) * ‖complexH10VecToL2L v‖ *
        ‖complexGradL (complexH10InclL q)‖) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, show ‖Complex.I * (ω : ℂ) * (ρ_f : ℂ)‖ = |ω| * |ρ_f| by
      simp [Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_left ((norm_sesqInner_le _ _).trans <|
      mul_le_mul_of_nonneg_right hmv (norm_nonneg _)) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)

end Step3InstantaneousCoupling

/-! ### 2. `H¹`-Coercivity of `A₁₁` and `ComplexBabuska` Riesz Operator Bridge -/

section H1CoercivityAndRiesz
variable {d : ℕ} {Ω : Opens (Euclid d)} {C B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {C_Ω c_min ρ ω ρ_f b_min : ℝ}

/-- Positive `H¹`-norm coercivity constant `min c_min (α₁₁(ω) C_Ω²) / (C_Ω² + 1)` for `A₁₁`. -/
def poroelasticAlpha11H1 (c_min C_Ω ρ ω ρ_f b_min : ℝ) : ℝ :=
  min c_min (poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * C_Ω ^ 2) / (C_Ω ^ 2 + 1)
theorem poroelasticAlpha11H1_def (c_min C_Ω ρ ω ρ_f b_min : ℝ) :
    poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min =
      min c_min (poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * C_Ω ^ 2) / (C_Ω ^ 2 + 1) := by rfl
theorem poroelasticAlpha11H1_pos {c_min C_Ω ρ ω ρ_f b_min : ℝ} (hc : 0 < c_min) (hC : 0 < C_Ω)
    (hα : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min) :
    0 < poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min :=
  div_pos (lt_min hc (mul_pos hα (sq_pos_of_pos hC))) (by positivity)

private theorem re_sesqInner_matrixVecMulL_neg_ge
    (hM : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (γ : ℝ)
    (hpos : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ,
      γ * (∑ i, ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, B x i j * q j * star (q i)).re)
    (u : ComplexL2Vec d Ω) : γ * ‖u‖ ^ 2 ≤ -(sesqInner (matrixVecMulL hM u) u).re := by
  let μ := volume.restrict (Ω : Set (Euclid d)); have hint := integrable_matrixVecMul_conj hM u u
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ (Lp.memLp (u i)).norm.integrable_sq),
    sesqInner_matrixVecMulL hM, ← integral_const_mul,
    show (∫ x, ∑ i, ∑ j, B x i j * u j x * star (u i x) ∂μ).re =
      ∫ x, (∑ i, ∑ j, B x i j * u j x * star (u i x)).re ∂μ from
      (Complex.reCLM.integral_comp_comm hint).symm, ← integral_neg]
  exact integral_mono_ae ((integrable_finsetSum Finset.univ fun i _ ↦
    (Lp.memLp (u i)).norm.integrable_sq).const_mul γ) (Complex.reCLM.integrable_comp hint).neg
    (hpos.mono fun x hx ↦ hx fun i ↦ u i x)

/-- `H¹`-norm coercivity `poroelasticAlpha11H1 * ‖v‖_{H¹}² ≤ Re a₁₁(v, v)` on `H¹₀(Ω; ℂ^d)`. -/
theorem re_poroelasticA11Sesq_ge_h1 (ρ ω ρ_f : ℝ)
    {C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ} {B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hP : IsPoincareConstant Ω C_Ω) (hc : 0 ≤ c_min) (hω : 0 ≤ ω)
    (hα11 : 0 ≤ poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    (hell : IsUniformlyEllipticStiffness Ω C c_min)
    (hdiss : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤
      -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
    (v : ComplexH10Vec d Ω) : poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min * ‖v‖ ^ 2 ≤
      (poroelasticA11Sesq ρ ω ρ_f hC hB v v).re := by
  have hstiff :=
    re_sesqInner_stiffnessContractL_ge hC hell (complexVecGradL (complexH10VecInclL v))
  have hmob := re_sesqInner_matrixVecMulL_neg_ge
    (memLp_mobilityImagHermitian hB) b_min hdiss (complexH10VecToL2L v)
  have hraw : c_min * ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2 - (ρ * ω ^ 2 -
      ω ^ 3 * ρ_f ^ 2 * b_min) * ‖complexH10VecToL2L v‖ ^ 2 ≤
      (poroelasticA11Sesq ρ ω ρ_f hC hB v v).re := by
    rw [poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply, Complex.add_re, Complex.add_re,
      sesqInner_self, ← Complex.ofReal_pow, show (-((ρ * ω ^ 2 : ℝ) : ℂ) *
        ((‖complexH10VecToL2L v‖ ^ 2 : ℝ) : ℂ)).re = -(ρ * ω ^ 2) * ‖complexH10VecToL2L v‖ ^ 2
        by norm_cast, re_sesqInner_mobilityA11_eq ω ρ_f hB (complexH10VecToL2L v)]
    linarith [mul_le_mul_of_nonneg_left hmob (by positivity : 0 ≤ ω ^ 3 * ρ_f ^ 2)]
  have hv_sq : ‖v‖ ^ 2 =
      ‖complexH10VecToL2L v‖ ^ 2 + ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2 := by
    rw [← norm_complexH10VecInclL v, norm_complexH1Vec_sq_eq,
      show complexH1VecToL2L (complexH10VecInclL v) = complexH10VecToL2L v from
        PiLp.ext fun i ↦ by simp [complexH10ToL2L_apply]]
  have hpoinc : ‖complexH10VecToL2L v‖ ^ 2 ≤
      C_Ω ^ 2 * ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hP.norm_vec_le v) 2
  have hmin : min c_min (poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * C_Ω ^ 2) *
      ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2 ≤ c_min *
      ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2 -
      (ρ * ω ^ 2 - ω ^ 3 * ρ_f ^ 2 * b_min) * ‖complexH10VecToL2L v‖ ^ 2 := by
    by_cases hs : 0 ≤ ρ * ω ^ 2 - ω ^ 3 * ρ_f ^ 2 * b_min
    · have hle : min c_min (poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * C_Ω ^ 2) ≤ c_min -
          (ρ * ω ^ 2 - ω ^ 3 * ρ_f ^ 2 * b_min) * C_Ω ^ 2 := (min_le_right _ _).trans_eq <| by
        rw [poroelasticAlpha11_apply]; field_simp [hP.pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_right hle
        (sq_nonneg ‖complexVecGradL (complexH10VecInclL v)‖), mul_le_mul_of_nonneg_left hpoinc hs]
    · push Not at hs
      nlinarith [mul_nonneg (by linarith : 0 ≤ -(ρ * ω ^ 2 - ω ^ 3 * ρ_f ^ 2 * b_min))
        (sq_nonneg ‖complexH10VecToL2L v‖), mul_le_mul_of_nonneg_right (min_le_left c_min
        (poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * C_Ω ^ 2))
        (sq_nonneg ‖complexVecGradL (complexH10VecInclL v)‖)]
  refine (le_trans ?_ hmin).trans hraw
  rw [poroelasticAlpha11H1_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ^ 2 ≤ (C_Ω ^ 2 + 1) *
    ‖complexVecGradL (complexH10VecInclL v)‖ ^ 2)
    (le_min hc (mul_nonneg hα11 (sq_nonneg _)))).trans_eq (by ring)

section RieszBridge
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]

/-- Restriction of a bounded sesquilinear form `X →L[ℂ] Y →L⋆[ℂ] ℂ` to submodules `(W₁, W₂)`. -/
def sesqSubspaceRestrict [NormedSpace ℂ Y] (W₁ : Submodule ℂ X) (W₂ : Submodule ℂ Y)
    (B : X →L[ℂ] Y →L⋆[ℂ] ℂ) : W₁ →L[ℂ] W₂ →L⋆[ℂ] ℂ :=
  (ContinuousLinearMap.conjDualRestrict W₂).comp (B.comp W₁.subtypeL)
@[simp] theorem sesqSubspaceRestrict_apply [NormedSpace ℂ Y] (W₁ : Submodule ℂ X)
    (W₂ : Submodule ℂ Y) (B : X →L[ℂ] Y →L⋆[ℂ] ℂ) (u : W₁) (v : W₂) :
    sesqSubspaceRestrict W₁ W₂ B u v = B (u : X) (v : Y) := by rfl
/-- Riesz operator `X →L[ℂ] Y` representing `B : X →L[ℂ] Y →L⋆[ℂ] ℂ` via
`ContinuousLinearMap.conjDualRepEquiv ℂ Y` (`ComplexBabuska`). -/
def sesqToRieszOp [InnerProductSpace ℂ Y] [CompleteSpace Y] (B : X →L[ℂ] Y →L⋆[ℂ] ℂ) :
    X →L[ℂ] Y :=
  (ContinuousLinearMap.conjDualRepEquiv ℂ Y).toContinuousLinearEquiv.toContinuousLinearMap.comp B
@[simp] theorem sesqInner_sesqToRieszOp [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : X →L[ℂ] Y →L⋆[ℂ] ℂ) (x : X) (y : Y) : sesqInner (sesqToRieszOp B x) y = B x y := by
  rw [sesqToRieszOp, sesqInner_def, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.inner_conjDualRep (B x) y
@[simp] theorem norm_sesqToRieszOp_apply [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : X →L[ℂ] Y →L⋆[ℂ] ℂ) (x : X) : ‖sesqToRieszOp B x‖ = ‖B x‖ := by
  rw [sesqToRieszOp, ContinuousLinearMap.comp_apply]; exact ContinuousLinearMap.norm_conjDualRep _
/-- Operator-norm bound for `sesqToRieszOp B` from a bilinear continuity estimate. -/
theorem opNorm_sesqToRieszOp_le_of_bound [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : X →L[ℂ] Y →L⋆[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x y, ‖B x y‖ ≤ M * ‖x‖ * ‖y‖) :
    ‖sesqToRieszOp B‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ by
  rw [norm_sesqToRieszOp_apply]
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg x)) fun y ↦ hB x y
/-- Transfer of coercivity `α ‖w‖² ≤ Re (B w w)` to `sesqToRieszOp B`. -/
theorem isCoerciveOperator_sesqToRieszOp {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {B : W →L[ℂ] W →L⋆[ℂ] ℂ} {α : ℝ} (hα : 0 < α)
    (hB : ∀ w : W, α * ‖w‖ ^ 2 ≤ (B w w).re) : IsCoerciveOperator (sesqToRieszOp B) α := by
  rw [isCoerciveOperator_iff]; refine ⟨hα, fun w ↦ ?_⟩; rw [sesqInner_sesqToRieszOp]; exact hB w

end RieszBridge
end H1CoercivityAndRiesz

/-! ### 3. Biot--Allard Continuous & Conforming Galerkin Synthesis -/

private theorem sesqInner_ext_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {x y : X} : x = y ↔ ∀ w : X, sesqInner x w = sesqInner y w := ⟨fun h w ↦ h ▸ rfl,
  fun h ↦ ext_inner_left ℂ fun w ↦ by rw [← sesqInner_def, ← sesqInner_def]; exact h w⟩

section BiotSynthesis
variable {d : ℕ} {Ω : Opens (Euclid d)} {ρ_eff B α : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ} {invM : Euclid d → ℂ}
  {divα divαT colDivB : Euclid d → Fin d → ℂ}
  (V_h : Submodule ℂ (ComplexH10Vec d Ω)) (Q_h : Submodule ℂ (ComplexH10 Ω))

/-- Riesz representative `A₁₁^h : V_h →L[ℂ] V_h` of `poroelasticA11Sesq`. -/
def biotRieszA11 [CompleteSpace V_h] (ρ ω ρ_f : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) : V_h →L[ℂ] V_h :=
  sesqToRieszOp (sesqSubspaceRestrict V_h V_h (poroelasticA11CLM ρ ω ρ_f hC hB))
/-- Riesz representative `A₁₂^h : Q_h →L[ℂ] V_h` of `weakFormA12Sesq`. -/
def biotRieszA12 [CompleteSpace V_h] (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) : Q_h →L[ℂ] V_h :=
  sesqToRieszOp (sesqSubspaceRestrict Q_h V_h (weakFormA12CLM ω ρ_f hα hdivα hB))
/-- Riesz representative `A₂₁^h : V_h →L[ℂ] Q_h` of `weakFormA21Sesq`. -/
def biotRieszA21 [CompleteSpace Q_h] (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) : V_h →L[ℂ] Q_h :=
  sesqToRieszOp (sesqSubspaceRestrict V_h Q_h (weakFormA21CLM ω ρ_f hα hB))
/-- Riesz representative `A₂₂^h : Q_h →L[ℂ] Q_h` of `poroelasticA22Sesq`. -/
def biotRieszA22 [CompleteSpace Q_h] (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) : Q_h →L[ℂ] Q_h :=
  sesqToRieszOp (sesqSubspaceRestrict Q_h Q_h (poroelasticA22CLM ω hM hB))
/-- Subspace Riesz representative of a continuous conjugate-linear source functional. -/
def rhsConjDualRep {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (W : Submodule ℂ X) [CompleteSpace W] (F : X →L⋆[ℂ] ℂ) : W :=
  ContinuousLinearMap.conjDualRep (ContinuousLinearMap.conjDualRestrict W F)
@[simp] theorem sesqInner_rhsConjDualRep {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (W : Submodule ℂ X) [CompleteSpace W] (F : X →L⋆[ℂ] ℂ) (w : W) :
    sesqInner (rhsConjDualRep W F) w = F (w : X) := by
  rw [rhsConjDualRep, sesqInner_def, ContinuousLinearMap.inner_conjDualRep,
    ContinuousLinearMap.conjDualRestrict_apply]

/-- Sesquilinear pairing identity for `biotRieszA11`. -/
theorem sesqInner_biotRieszA11 [CompleteSpace V_h] (ρ ω ρ_f : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (v w : V_h) :
    sesqInner (biotRieszA11 V_h ρ ω ρ_f hC hB v) w =
      poroelasticA11Sesq ρ ω ρ_f hC hB v.1 w.1 := by
  rw [biotRieszA11, sesqInner_sesqToRieszOp, sesqSubspaceRestrict_apply, poroelasticA11CLM_apply]
/-- Sesquilinear pairing identity for `biotRieszA12`. -/
theorem sesqInner_biotRieszA12 [CompleteSpace V_h] (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (p : Q_h) (w : V_h) :
    sesqInner (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB p) w =
      weakFormA12Sesq ω ρ_f hα hdivα hB p.1 w.1 := by
  rw [biotRieszA12, sesqInner_sesqToRieszOp, sesqSubspaceRestrict_apply, weakFormA12CLM_apply]
/-- Sesquilinear pairing identity for `biotRieszA21`. -/
theorem sesqInner_biotRieszA21 [CompleteSpace Q_h] (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (v : V_h) (r : Q_h) :
    sesqInner (biotRieszA21 V_h Q_h ω ρ_f hα hB v) r = weakFormA21Sesq ω ρ_f hα hB v.1 r.1 := by
  rw [biotRieszA21, sesqInner_sesqToRieszOp, sesqSubspaceRestrict_apply, weakFormA21CLM_apply]
/-- Sesquilinear pairing identity for `biotRieszA22`. -/
theorem sesqInner_biotRieszA22 [CompleteSpace Q_h] (ω : ℝ)
    (hM : MemLp invM ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (p r : Q_h) :
    sesqInner (biotRieszA22 Q_h ω hM hB p) r = poroelasticA22Sesq ω hM hB p.1 r.1 := by
  rw [biotRieszA22, sesqInner_sesqToRieszOp, sesqSubspaceRestrict_apply, poroelasticA22CLM_apply]

/-- `H¹`-coercivity of the Galerkin solid block Riesz operator `biotRieszA11`. -/
theorem isCoerciveOperator_biotRieszA11 [CompleteSpace V_h] (ρ ω ρ_f c_min C_Ω b_min : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (hP : IsPoincareConstant Ω C_Ω)
    (hc : 0 < c_min) (hω : 0 ≤ ω) (hα11 : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    (hell : IsUniformlyEllipticStiffness Ω C c_min)
    (hdiss : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤
      -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re) :
    IsCoerciveOperator (biotRieszA11 V_h ρ ω ρ_f hC hB)
      (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min) :=
  isCoerciveOperator_sesqToRieszOp (poroelasticAlpha11H1_pos hc hP.pos hα11) fun v ↦ by
    rw [sesqSubspaceRestrict_apply, poroelasticA11CLM_apply]
    exact re_poroelasticA11Sesq_ge_h1 ρ ω ρ_f hC hB hP hc.le hω hα11.le hell hdiss v.1
/-- `H¹`-coercivity of the Galerkin fluid block Riesz operator `biotRieszA22`. -/
theorem isCoerciveOperator_biotRieszA22 [CompleteSpace Q_h] (ω β_star γ_star : ℝ) (hω : 0 < ω)
    (hβ : 0 < β_star) (hγ : 0 < γ_star) (hM : MemLp invM ∞ (volume.restrict ↑Ω))
    (hM_re : ∀ᵐ x ∂volume.restrict ↑Ω, β_star ≤ (invM x).re)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hB_pos : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ, γ_star * (∑ i, ‖q i‖ ^ 2) ≤
      (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re) :
    IsCoerciveOperator (biotRieszA22 Q_h ω hM hB) (min β_star (γ_star / ω)) :=
  isCoerciveOperator_sesqToRieszOp (lt_min hβ (div_pos hγ hω)) fun p ↦ by
    rw [sesqSubspaceRestrict_apply, poroelasticA22CLM_apply]
    exact re_poroelasticA22Sesq_ge_min_norm_sq hω hM hM_re hB hB_pos p.1

/-- Operator-norm bound `‖biotRieszA12‖ ≤ couplingBoundL12`. -/
theorem opNorm_biotRieszA12_le [CompleteSpace V_h] {ω ρ_f : ℝ} (hρ : 0 ≤ ρ_f)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) :
    ‖biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB‖ ≤ couplingBoundL12 Ω α divα B ω ρ_f :=
  opNorm_sesqToRieszOp_le_of_bound _ (couplingBoundL12_nonneg Ω α divα B ω hρ) fun p w ↦ by
    rw [sesqSubspaceRestrict_apply, weakFormA12CLM_apply, weakFormA12Sesq_apply]
    have h1 := (norm_sesqInner_le _ _).trans <| mul_le_mul
      (norm_couplingA12_apply_le hρ hα hdivα hB (complexH10InclL p.1))
      (norm_complexH10VecToL2L_le w.1) (norm_nonneg _)
      (mul_nonneg (couplingBoundL12_nonneg Ω α divα B ω hρ) (norm_nonneg _))
    rw [norm_complexH10InclL] at h1; exact h1.trans_eq (by change _ * ‖p‖ * ‖w‖ = _; ring)

/-- Direct Frobenius-`L^∞` operator-norm bound for `biotRieszA21`. -/
theorem opNorm_biotRieszA21_le [CompleteSpace Q_h] {ω ρ_f : ℝ} (hρ : 0 ≤ ρ_f)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) :
    ‖biotRieszA21 V_h Q_h ω ρ_f hα hB‖ ≤
      matrixFrobEssSup Ω α + |ω| * ρ_f * matrixFrobEssSup Ω B := by
  have hαn := matrixFrobEssSup_nonneg Ω α; have hBn := matrixFrobEssSup_nonneg Ω B
  refine opNorm_sesqToRieszOp_le_of_bound _ (by positivity) fun v r ↦ ?_
  rw [sesqSubspaceRestrict_apply, weakFormA21CLM_apply, weakFormA21Sesq_apply]
  have ha : ‖sesqInner (couplingA21Alpha hα (complexH10VecInclL v.1)) (complexH10ToL2L r.1)‖ ≤
      matrixFrobEssSup Ω α * ‖v‖ * ‖r‖ := by
    have h1 := (norm_matDoubleContractL_le hα (complexSymmStrainL (complexH10VecInclL v.1))).trans
      (mul_le_mul_of_nonneg_left
        ((norm_complexSymmStrainL_le _).trans (norm_complexVecGradL_le _)) hαn)
    rw [norm_complexH10VecInclL] at h1; rw [couplingA21Alpha_apply]
    exact (norm_sesqInner_le _ _).trans <| (mul_le_mul h1 (norm_complexH10ToL2L_le r.1)
      (norm_nonneg _) (by positivity)).trans_eq (by change _ = _ * ‖v.1‖ * ‖r.1‖; ring)
  have hb : ‖(Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB
      (complexH10VecToL2L v.1)) (complexGradL (complexH10InclL r.1))‖ ≤
      |ω| * ρ_f * matrixFrobEssSup Ω B * ‖v‖ * ‖r‖ := by
    rw [sesqInner_smul_left, ← mul_assoc, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hρ]
    have hmv : ‖matrixVecMulL hB (complexH10VecToL2L v.1)‖ ≤ matrixFrobEssSup Ω B * ‖v.1‖ := by
      rw [← matVecMulCouplingL_eq_matrixVecMulL]; exact (norm_matVecMulCouplingL_le hB _).trans
        (mul_le_mul_of_nonneg_left (norm_complexH10VecToL2L_le v.1) hBn)
    exact (mul_le_mul_of_nonneg_left ((norm_sesqInner_le _ _).trans <| mul_le_mul hmv
      ((norm_complexGradL_le _).trans (norm_complexH10InclL r.1).le) (norm_nonneg _)
      (by positivity)) (by positivity)).trans_eq
      (by change _ = |ω| * ρ_f * matrixFrobEssSup Ω B * ‖v.1‖ * ‖r.1‖; ring)
  exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- Operator-norm bound `‖biotRieszA21‖ ≤ couplingBoundL21`. -/
theorem opNorm_biotRieszA21_le_couplingBoundL21 [CompleteSpace Q_h] {ω ρ_f : ℝ} (hρ : 0 ≤ ρ_f)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) :
    ‖biotRieszA21 V_h Q_h ω ρ_f hα hB‖ ≤ couplingBoundL21 Ω α divαT B colDivB ω ρ_f :=
  (opNorm_biotRieszA21_le V_h Q_h hρ hα hB).trans <| by
    rw [couplingBoundL21_def]; have h1 := vecEuclidEssSup_nonneg Ω divαT
    have h2 := vecEuclidEssSup_nonneg Ω colDivB
    linarith [mul_nonneg (mul_nonneg (abs_nonneg ω) hρ) h2]

private theorem biotRiesz_eq1_iff [CompleteSpace V_h] (ω ρ_f ρ : ℝ) (hρ_eff : ∀ i j, MemLp
    (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞ (volume.restrict ↑Ω))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x i j l k)
    (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (F : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (v : V_h) (p : Q_h) :
    (biotRieszA11 V_h ρ ω ρ_f hC hB v + biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB p =
      rhsConjDualRep V_h F) ↔ (∀ w ∈ V_h, weakFormA11Sesq ω hρ_eff hC v.1 w +
        weakFormA12Sesq ω ρ_f hα hdivα hB p.1 w = F w) := by
  rw [sesqInner_ext_iff]; simp only [sesqInner_add_left, sesqInner_biotRieszA11,
    sesqInner_biotRieszA12, sesqInner_rhsConjDualRep,
    ← weakFormA11Sesq_eq_poroelasticA11Sesq ω ρ_f hC hB ρ hρ_eff hC_r hC_l]; exact Subtype.forall

private theorem biotRiesz_eq2_iff [CompleteSpace Q_h] (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hM : MemLp invM ∞ (volume.restrict ↑Ω)) (S : ComplexH10 Ω →L⋆[ℂ] ℂ) (v : V_h) (p : Q_h) :
    (biotRieszA22 Q_h ω hM hB p + biotRieszA21 V_h Q_h ω ρ_f hα hB v = rhsConjDualRep Q_h S) ↔
      (∀ r ∈ Q_h, weakFormA21Sesq ω ρ_f hα hB v.1 r + weakFormA22Sesq ω hM hB p.1 r = S r) := by
  rw [sesqInner_ext_iff]; simp only [sesqInner_add_left, sesqInner_biotRieszA22,
    sesqInner_biotRieszA21, sesqInner_rhsConjDualRep, ← weakFormA22Sesq_apply ω hM hB, add_comm]
  exact Subtype.forall

/-- Equivalence between `IsBlockSolution` of the Riesz operators on `(V_h, Q_h)` and
`IsGalerkinVPRSolution` under minor symmetries of `C` and `ρ_eff`. -/
theorem isBlockSolution_biotRiesz_iff_isGalerkinVPRSolution [CompleteSpace V_h]
    [CompleteSpace Q_h] (ω ρ_f ρ : ℝ) (hρ_eff : ∀ i j, MemLp (fun x ↦
      effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞ (volume.restrict ↑Ω))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x i j l k)
    (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hM : MemLp invM ∞ (volume.restrict ↑Ω)) (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ)
    (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ) (v : V_h) (p : Q_h) :
    IsBlockSolution (biotRieszA11 V_h ρ ω ρ_f hC hB) (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
      (biotRieszA21 V_h Q_h ω ρ_f hα hB) (biotRieszA22 Q_h ω hM hB) (rhsConjDualRep V_h F_form)
      (rhsConjDualRep Q_h S_form) v p ↔
      IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h F_form S_form v.1 p.1 := by
  rw [isBlockSolution_iff, isGalerkinVPRSolution_iff,
    biotRiesz_eq1_iff V_h Q_h ω ρ_f ρ hρ_eff hC hC_r hC_l hα hdivα hB F_form v p,
    biotRiesz_eq2_iff V_h Q_h ω ρ_f hα hB hM S_form v p]
  exact ⟨fun h ↦ ⟨v.2, p.2, h.1, h.2⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

private theorem biotCoup_skewHermitian_nonneg [CompleteSpace V_h] [CompleteSpace Q_h] (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω)) (hrowα : HasWeakRowDivOn Ω α
      divα) (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω))
    (hB_skew : ∀ᵐ x ∂volume.restrict ↑Ω, (B x).conjTranspose = -(B x)) (v : V_h) (q : Q_h) :
    0 ≤ (sesqInner (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB q) v +
      sesqInner (biotRieszA21 V_h Q_h ω ρ_f hα hB v) q).re := by
  rw [sesqInner_biotRieszA12, sesqInner_biotRieszA21, weakFormCoupling_sum_eq ω ρ_f hα hdivα hB,
    Complex.add_re, re_couplingAlpha_instSum_eq_zero hα hdivα hrowα hα_symm v.1 q.1,
    re_instCouplingTheta_eq_zero_of_skewHermitian ω ρ_f hB hB_skew v.1 q.1, add_zero]

private theorem biotCoup_general_abs_le [CompleteSpace V_h] [CompleteSpace Q_h] (ω ρ_f η_c : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω)) (hdivα : ∀ i, MemLp
      (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω)) (hrowα : HasWeakRowDivOn Ω α divα)
    (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm) (hB : ∀ i j,
      MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (hρf : 0 ≤ ρ_f) (hη_ge : 2 * |ω| * ρ_f *
      matrixFrobEssSup Ω (mobilityRealHermitian B) ≤ η_c) (v : V_h) (q : Q_h) :
    |(sesqInner (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB q) v +
      sesqInner (biotRieszA21 V_h Q_h ω ρ_f hα hB v) q).re| ≤ η_c * ‖v‖ * ‖q‖ := by
  rw [sesqInner_biotRieszA12, sesqInner_biotRieszA21, weakFormCoupling_sum_eq ω ρ_f hα hdivα hB,
    Complex.add_re, re_couplingAlpha_instSum_eq_zero hα hdivα hrowα hα_symm v.1 q.1, zero_add]
  have hnn : 0 ≤ 2 * |ω| * |ρ_f| * matrixFrobEssSup Ω (mobilityRealHermitian B) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg ω)) (abs_nonneg ρ_f))
      (matrixFrobEssSup_nonneg Ω _)
  have h1 := (abs_re_instCouplingTheta_le ω ρ_f hB v.1 q.1).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_complexH10VecToL2L_le v.1) hnn) ((norm_complexGradL_le
      (complexH10InclL q.1)).trans (norm_complexH10InclL q.1).le) (norm_nonneg _)
    (mul_nonneg hnn (norm_nonneg _))
  rw [abs_of_nonneg hρf] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_ge (norm_nonneg _))
    (norm_nonneg _))

/-- Monolithic existence and uniqueness of `IsGalerkinVPRSolution` on any complete conforming
subspaces `(V_h, Q_h)` for skew-Hermitian mobility `B = i B_I` (`B_R = 0`). -/
theorem existsUnique_biotGalerkin_of_skewHermitian [CompleteSpace V_h] [CompleteSpace Q_h]
    (ω ρ_f ρ c_min C_Ω b_min β_star γ_star : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict ↑Ω)) (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x i j l k)
    (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hrowα : HasWeakRowDivOn Ω α divα) (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j,
      (α x i j).im = 0) ∧ (α x).IsSymm) (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞
      (volume.restrict ↑Ω)) (hB_skew : ∀ᵐ x ∂volume.restrict ↑Ω, (B x).conjTranspose = -(B x))
    (hM : MemLp invM ∞ (volume.restrict ↑Ω)) (hM_re : ∀ᵐ x ∂volume.restrict ↑Ω, β_star ≤
      (invM x).re) (hP : IsPoincareConstant Ω C_Ω) (hc : 0 < c_min) (hω : 0 < ω) (hβ : 0 < β_star)
    (hγ : 0 < γ_star) (hα11 : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    (hell : IsUniformlyEllipticStiffness Ω C c_min) (hdiss : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q :
      Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j *
        star (q i)).re) (hB_pos : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ,
      γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ) :
    ∃! vp_star : V_h × Q_h, IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h
      F_form S_form vp_star.1.1 vp_star.2.1 := by
  obtain ⟨vp_star, hsol, huniq⟩ := existsUnique_isBlockSolution
    (isCoerciveOperator_biotRieszA11 V_h ρ ω ρ_f c_min C_Ω b_min hC hB hP hc hω.le hα11 hell
      hdiss) (isCoerciveOperator_biotRieszA22 Q_h ω β_star γ_star hω hβ hγ hM hM_re hB hB_pos)
    (biotCoup_skewHermitian_nonneg V_h Q_h ω ρ_f hα hdivα hrowα hα_symm hB hB_skew)
    (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form)
  have heqv := isBlockSolution_biotRiesz_iff_isGalerkinVPRSolution V_h Q_h ω ρ_f ρ hρ_eff hC hC_r
    hC_l hα hdivα hB hM F_form S_form
  exact ⟨vp_star, (heqv vp_star.1 vp_star.2).mp hsol, fun y hy ↦ huniq y ((heqv y.1 y.2).mpr hy)⟩

/-- Linear convergence of `splittingIterSeq` for the Biot--Allard Galerkin Riesz operators under
skew-Hermitian mobility `B = i B_I` (`B_R = 0`). -/
theorem tendsto_biotGalerkin_splittingIterSeq_of_skewHermitian [CompleteSpace V_h]
    [CompleteSpace Q_h] (ω ρ_f ρ c_min C_Ω b_min β_star γ_star : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict ↑Ω)) (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x i j l k)
    (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω)) (hrowα : HasWeakRowDivOn Ω α
      divα) (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (hB_skew : ∀ᵐ x
      ∂volume.restrict ↑Ω, (B x).conjTranspose = -(B x)) (hM : MemLp invM ∞ (volume.restrict ↑Ω))
    (hM_re : ∀ᵐ x ∂volume.restrict ↑Ω, β_star ≤ (invM x).re) (hP : IsPoincareConstant Ω C_Ω)
    (hc : 0 < c_min) (hω : 0 < ω) (hβ : 0 < β_star) (hγ : 0 < γ_star)
    (hα11 : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    (hell : IsUniformlyEllipticStiffness Ω C c_min) (hdiss : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q :
      Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j *
        star (q i)).re) (hB_pos : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ,
      γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ) {L : ℝ}
    (hL : splittingLMin (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
      (biotRieszA21 V_h Q_h ω ρ_f hα hB) (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min)
      (min β_star (γ_star / ω)) < L)
    {vp_star : V_h × Q_h} (hgal : IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h
      F_form S_form vp_star.1.1 vp_star.2.1) (vp₀ : V_h × Q_h) :
    let hA₁₁ := isCoerciveOperator_biotRieszA11 V_h ρ ω ρ_f c_min C_Ω b_min hC hB hP hc hω.le hα11
      hell hdiss
    let hA₂₂ := isCoerciveOperator_biotRieszA22 Q_h ω β_star γ_star hω hβ hγ hM hM_re hB hB_pos
    let hL0 : 0 ≤ L := (splittingLMin_nonneg _ _ hA₁₁.pos.le).trans hL.le
    let seq := splittingIterSeq (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB) (biotRieszA21 V_h Q_h ω
      ρ_f hα hB) hA₁₁ hA₂₂ hL0 (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form) vp₀
    let ρ_c := splittingContractionFactor L (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min)
    (∀ k : ℕ, 1 ≤ k → ‖(seq (k + 1)).1 - vp_star.1‖ ≤ ρ_c * ‖(seq k).1 - vp_star.1‖) ∧
      Tendsto (fun k ↦ (seq k).1) atTop (𝓝 vp_star.1) ∧
      Tendsto (fun k ↦ (seq k).2) atTop (𝓝 vp_star.2) := by
  intro hA₁₁ hA₂₂ _ _ _
  obtain ⟨hstep, _, _, ht1, ht2⟩ := tendsto_splittingIterSeq hA₁₁ hA₂₂
    (biotCoup_skewHermitian_nonneg V_h Q_h ω ρ_f hα hdivα hrowα hα_symm hB hB_skew) hL
    ((isBlockSolution_biotRiesz_iff_isGalerkinVPRSolution V_h Q_h ω ρ_f ρ hρ_eff hC hC_r hC_l
      hα hdivα hB hM F_form S_form vp_star.1 vp_star.2).mpr hgal) vp₀
  exact ⟨hstep, ht1, ht2⟩

/-- Monolithic existence and uniqueness of `IsGalerkinVPRSolution` for a general complex mobility
tensor `B = B_R + i B_I` when `(2 |ω| ρ_f ‖B_R‖_{L^∞})² ≤ η_c² < 4 α₁₁^H1 α₂₂^H1`. -/
theorem existsUnique_biotGalerkin_general [CompleteSpace V_h] [CompleteSpace Q_h]
    (ω ρ_f ρ c_min C_Ω b_min β_star γ_star η_c : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict ↑Ω)) (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x i j l k)
    (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω))
    (hrowα : HasWeakRowDivOn Ω α divα) (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j,
      (α x i j).im = 0) ∧ (α x).IsSymm) (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞
      (volume.restrict ↑Ω)) (hM : MemLp invM ∞ (volume.restrict ↑Ω))
    (hM_re : ∀ᵐ x ∂volume.restrict ↑Ω, β_star ≤ (invM x).re) (hP : IsPoincareConstant Ω C_Ω)
    (hc : 0 < c_min) (hω : 0 < ω) (hρf : 0 ≤ ρ_f) (hβ : 0 < β_star) (hγ : 0 < γ_star)
    (hα11 : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    (hell : IsUniformlyEllipticStiffness Ω C c_min) (hdiss : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q :
      Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j *
        star (q i)).re) (hB_pos : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ,
      γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
    (hη_ge : 2 * |ω| * ρ_f * matrixFrobEssSup Ω (mobilityRealHermitian B) ≤ η_c)
    (hη : η_c ^ 2 < 4 * poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min * min β_star (γ_star / ω))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ) :
    ∃! vp_star : V_h × Q_h, IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h
      F_form S_form vp_star.1.1 vp_star.2.1 := by
  obtain ⟨vp_star, hsol, huniq⟩ := existsUnique_isBlockSolution_general
    (isCoerciveOperator_biotRieszA11 V_h ρ ω ρ_f c_min C_Ω b_min hC hB hP hc hω.le hα11 hell
      hdiss) (isCoerciveOperator_biotRieszA22 Q_h ω β_star γ_star hω hβ hγ hM hM_re hB hB_pos)
    hη (biotCoup_general_abs_le V_h Q_h ω ρ_f η_c hα hdivα hrowα hα_symm hB hρf hη_ge)
    (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form)
  have heqv := isBlockSolution_biotRiesz_iff_isGalerkinVPRSolution V_h Q_h ω ρ_f ρ hρ_eff hC hC_r
    hC_l hα hdivα hB hM F_form S_form
  exact ⟨vp_star, (heqv vp_star.1 vp_star.2).mp hsol, fun y hy ↦ huniq y ((heqv y.1 y.2).mpr hy)⟩

/-- Linear convergence of `splittingIterSeq` for general complex mobility `B = B_R + i B_I` when
`η_c² < 4 α₁₁^H1 α₂₂^H1`. -/
theorem tendsto_biotGalerkin_splittingIterSeq_general [CompleteSpace V_h] [CompleteSpace Q_h]
    (ω ρ_f ρ c_min C_Ω b_min β_star γ_star η_c : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict ↑Ω)) (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω))
    (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x i j l k)
    (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω)) (hrowα : HasWeakRowDivOn Ω α
      divα) (hα_symm : ∀ᵐ x ∂volume.restrict ↑Ω, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict ↑Ω)) (hM : MemLp invM ∞
      (volume.restrict ↑Ω)) (hM_re : ∀ᵐ x ∂volume.restrict ↑Ω, β_star ≤ (invM x).re)
    (hP : IsPoincareConstant Ω C_Ω) (hc : 0 < c_min) (hω : 0 < ω) (hρf : 0 ≤ ρ_f)
    (hβ : 0 < β_star) (hγ : 0 < γ_star) (hα11 : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    (hell : IsUniformlyEllipticStiffness Ω C c_min) (hdiss : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q :
      Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤ -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j *
        star (q i)).re) (hB_pos : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ q : Fin d → ℂ,
      γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
    (hη_ge : 2 * |ω| * ρ_f * matrixFrobEssSup Ω (mobilityRealHermitian B) ≤ η_c)
    (hη : η_c ^ 2 < 4 * poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min * min β_star (γ_star / ω))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ) {L : ℝ}
    (hL : splittingLMin (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
      (biotRieszA21 V_h Q_h ω ρ_f hα hB) (poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min -
        η_c ^ 2 / (4 * min β_star (γ_star / ω))) (min β_star (γ_star / ω)) < L)
    {vp_star : V_h × Q_h} (hgal : IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h
      F_form S_form vp_star.1.1 vp_star.2.1) (vp₀ : V_h × Q_h) :
    let hA₁₁ := isCoerciveOperator_biotRieszA11 V_h ρ ω ρ_f c_min C_Ω b_min hC hB hP hc hω.le hα11
      hell hdiss
    let hA₂₂ := isCoerciveOperator_biotRieszA22 Q_h ω β_star γ_star hω hβ hγ hM hM_re hB hB_pos
    let α₁₁_eff := poroelasticAlpha11H1 c_min C_Ω ρ ω ρ_f b_min -
      η_c ^ 2 / (4 * min β_star (γ_star / ω))
    let hL0 : 0 ≤ L :=
      (splittingLMin_nonneg _ _ (effectiveAlpha11_pos hA₂₂.pos hη).le).trans hL.le
    let seq := splittingIterSeq (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB) (biotRieszA21 V_h Q_h ω
      ρ_f hα hB) hA₁₁ hA₂₂ hL0 (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form) vp₀
    let ρ_c := splittingContractionFactor L α₁₁_eff
    (∀ k : ℕ, 1 ≤ k → ‖(seq (k + 1)).1 - vp_star.1‖ ≤ ρ_c * ‖(seq k).1 - vp_star.1‖) ∧
      Tendsto (fun k ↦ (seq k).1) atTop (𝓝 vp_star.1) ∧
      Tendsto (fun k ↦ (seq k).2) atTop (𝓝 vp_star.2) := by
  intro hA₁₁ hA₂₂ _ _ _ _
  obtain ⟨hstep, _, _, ht1, ht2⟩ := tendsto_splittingIterSeq_general hA₁₁ hA₂₂ hη
    (biotCoup_general_abs_le V_h Q_h ω ρ_f η_c hα hdivα hrowα hα_symm hB hρf hη_ge) hL
    ((isBlockSolution_biotRiesz_iff_isGalerkinVPRSolution V_h Q_h ω ρ_f ρ hρ_eff hC hC_r hC_l
      hα hdivα hB hM F_form S_form vp_star.1 vp_star.2).mpr hgal) vp₀
  exact ⟨hstep, ht1, ht2⟩

private theorem sesqInner_submodule {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {W : Submodule ℂ X} (u v : W) : sesqInner u v = sesqInner (u : X) (v : X) := by
  rw [sesqInner_def, sesqInner_def, Submodule.coe_inner]

private theorem sesqInner_sum_coeff_eq_gram {d : ℕ} {Ω : Opens (Euclid d)} {I : Type*} [Fintype I]
    (V_h : Submodule ℂ (ComplexH10Vec d Ω)) (bV : Module.Basis I ℂ V_h) (c : I → ℂ) (j : I) :
    (Matrix.of (fun k i ↦ sesqInner (bV i : ComplexH10Vec d Ω) (bV k : ComplexH10Vec d Ω)) *ᵥ
      c) j = sesqInner (∑ i : I, c i • bV i : V_h) (bV j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [sesqInner_submodule, Submodule.coe_sum, sesqInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [SetLike.val_smul, sesqInner_smul_left, mul_comm]

/-- Basis-expansion equivalence between `IsSplittingStep` for the Galerkin Riesz operators and the
assembled finite-dimensional block matrix splitting step with `H¹` stabilization Gram matrix. -/
theorem isSplittingStep_biotRiesz_iff_galerkinMatrix [CompleteSpace V_h] [CompleteSpace Q_h]
    {I J : Type*} [Fintype I] [Fintype J] (ω ρ_f ρ : ℝ) (hρ_eff : ∀ i j, MemLp (fun x ↦
      effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞ (volume.restrict ↑Ω)) (hC : ∀ i j k l,
      MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict ↑Ω)) (hC_r : ∀ᵐ x ∂volume.restrict ↑Ω,
      ∀ i j k l, C x i j k l = C x i j l k) (hC_l : ∀ᵐ x ∂volume.restrict ↑Ω, ∀ i j k l,
      C x i j k l = C x j i k l) (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict ↑Ω))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict ↑Ω)) (hB : ∀ i j, MemLp (fun x ↦
      B x i j) ∞ (volume.restrict ↑Ω)) (hM : MemLp invM ∞ (volume.restrict ↑Ω))
    (bV : Module.Basis I ℂ V_h) (bQ : Module.Basis J ℂ Q_h)
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ) (L : ℝ)
    (V_curr V_next : I → ℂ) (P_curr P_next : J → ℂ) :
    let φV : I → ComplexH10Vec d Ω := fun i ↦ (bV i : ComplexH10Vec d Ω)
    let φQ : J → ComplexH10 Ω := fun j ↦ (bQ j : ComplexH10 Ω)
    let gramV : Matrix I I ℂ := Matrix.of fun j i ↦ sesqInner (φV i) (φV j)
    let F_vec : I → ℂ := fun j ↦ F_form (φV j); let S_vec : J → ℂ := fun j ↦ S_form (φQ j)
    IsSplittingStep (biotRieszA11 V_h ρ ω ρ_f hC hB) (biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB)
        (biotRieszA21 V_h Q_h ω ρ_f hα hB) (biotRieszA22 Q_h ω hM hB) L
        (rhsConjDualRep V_h F_form) (rhsConjDualRep Q_h S_form)
        (∑ i : I, V_curr i • bV i) (∑ i : J, P_curr i • bQ i)
        (∑ i : I, V_next i • bV i) (∑ i : J, P_next i • bQ i) ↔
      (galerkinBlockA11 φV ω hρ_eff hC *ᵥ V_next +
          galerkinBlockA12 φV φQ ω ρ_f hα hdivα hB *ᵥ P_curr +
          (L : ℂ) • (gramV *ᵥ (V_next - V_curr)) = F_vec ∧
        galerkinBlockA21 φV φQ ω ρ_f hα hB *ᵥ V_next +
          galerkinBlockA22 φQ ω hM hB *ᵥ P_next = S_vec) := by
  classical
  intro φV φQ gramV F_vec S_vec
  set v_c := ∑ i : I, V_curr i • bV i; set v_n := ∑ i : I, V_next i • bV i
  set p_c := ∑ i : J, P_curr i • bQ i; set p_n := ∑ i : J, P_next i • bQ i
  let F_adj : ComplexH10Vec d Ω →L⋆[ℂ] ℂ := F_form - (L : ℂ) • sesqOfOps
    (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (v_n - v_c : ComplexH10Vec d Ω)
  have hF_adj_apply (w : V_h) : F_adj w.1 = F_form w.1 - (L : ℂ) * sesqInner (v_n - v_c) w := by
    dsimp [F_adj]; rw [sub_apply, smul_apply, sesqOfOps_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, ← Submodule.coe_sub, ← sesqInner_submodule]
  have hgal (F₀ : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S₀ : ComplexH10 Ω →L⋆[ℂ] ℂ) (p : Q_h) (P : J → ℂ)
      (hp : p = ∑ i : J, P i • bQ i) := by
    have h := galerkinMatrixSystem_iff_isGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM
      V_h Q_h bV bQ F₀ S₀ V_next P
    dsimp only at h; rwa [isGalerkinVPRSolution_iff, show ∑ i : I, V_next i • φV i =
      (v_n : ComplexH10Vec d Ω) by simp [v_n, φV], show ∑ i : J, P i • φQ i = (p : ComplexH10 Ω)
      by simp [hp, φQ]] at h
  have h1 := hgal F_adj (weakFormA21CLM ω ρ_f hα hB v_n.1 + poroelasticA22CLM ω hM hB p_c.1)
    p_c P_curr rfl
  have h2 := hgal (weakFormA11CLM ω hρ_eff hC v_n.1 + weakFormA12CLM ω ρ_f hα hdivα hB p_n.1)
    S_form p_n P_next rfl
  have hdum (p : Q_h) (P : J → ℂ) (hp : p = ∑ i : J, P i • bQ i) :=
    (hgal (weakFormA11CLM ω hρ_eff hC v_n.1 + weakFormA12CLM ω ρ_f hα hdivα hB p.1)
      (weakFormA21CLM ω ρ_f hα hB v_n.1 + poroelasticA22CLM ω hM hB p.1) p P hp).mpr
      ⟨v_n.2, p.2, fun w _ ↦ by simp, fun r _ ↦ by simp⟩
  have hG (j : I) : (gramV *ᵥ (V_next - V_curr)) j = sesqInner (v_n - v_c) (bV j) := by
    rw [show v_n - v_c = ∑ i : I, (V_next - V_curr) i • bV i by
      simp [v_n, v_c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]]
    exact sesqInner_sum_coeff_eq_gram V_h bV (V_next - V_curr) j
  have hF_adj_eq : (galerkinBlockA11 φV ω hρ_eff hC *ᵥ V_next + galerkinBlockA12 φV φQ ω ρ_f hα
      hdivα hB *ᵥ P_curr + (L : ℂ) • (gramV *ᵥ (V_next - V_curr)) = F_vec) ↔
      (galerkinBlockA11 φV ω hρ_eff hC *ᵥ V_next + galerkinBlockA12 φV φQ ω ρ_f hα hdivα hB *ᵥ
        P_curr = fun j ↦ F_adj (φV j)) := by
    simp only [funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hG]
    refine forall_congr' fun j ↦ ?_; rw [hF_adj_apply (bV j)]
    change _ ↔ _ = F_vec j - _; exact eq_sub_iff_add_eq.symm
  have hsplit_lhs : (biotRieszA11 V_h ρ ω ρ_f hC hB v_n + biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB
      p_c + (L : ℂ) • (v_n - v_c) = rhsConjDualRep V_h F_form) ↔ (biotRieszA11 V_h ρ ω ρ_f hC hB
      v_n + biotRieszA12 V_h Q_h ω ρ_f hα hdivα hB p_c = rhsConjDualRep V_h F_adj) := by
    rw [sesqInner_ext_iff, sesqInner_ext_iff]; refine forall_congr' fun w ↦ ?_
    simp only [sesqInner_add_left, sesqInner_smul_left, sesqInner_rhsConjDualRep, hF_adj_apply w]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [isSplittingStep_iff, hsplit_lhs,
    biotRiesz_eq1_iff V_h Q_h ω ρ_f ρ hρ_eff hC hC_r hC_l hα hdivα hB F_adj v_n p_c,
    biotRiesz_eq2_iff V_h Q_h ω ρ_f hα hB hM S_form v_n p_n, hF_adj_eq]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨(h1.mpr ⟨v_n.2, p_c.2, hL, fun r _ ↦ by simp⟩).1,
    (h2.mpr ⟨v_n.2, p_n.2, fun w _ ↦ by simp, hR⟩).2⟩,
    fun ⟨hL, hR⟩ ↦ ⟨(h1.mp ⟨hL, (hdum p_c P_curr rfl).2⟩).2.2.1,
      (h2.mp ⟨(hdum p_n P_next rfl).1, hR⟩).2.2.2⟩⟩

end BiotSynthesis

end Papers.arxiv_2609_07388
end
