module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2609_10072.SymmetricPower

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# POVM Compression, Trace Measure, and Radon–Nikodym Effect Density

Formalizes the compressed POVM `M_n(B) = Π_sym^{(n)} M(B) Π_sym^{(n)}`, the finite dominating
scalar trace measure `λ_M(B) = Tr[M_n(B)]`, the exact relation `p_M = D_n⁻¹ • λ_M`, and the
Radon–Nikodym effect density `E_x` with unit trace and symmetric-subspace support almost everywhere
for `arXiv:2609.10072v1` (Subsection `subsec:global_symmetric_power_notation`), under standard
Lean axioms.

## Main declarations

- `compressedEffectMeasure`: compressed POVM `M_n(B) = Π_sym^{(n)} M(B) Π_sym^{(n)}`.
- `povmTraceMeasure`, `priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure`: scalar dominating
  trace measure `λ_M` and `p_M = D_n⁻¹ • λ_M`.
- `povmDensity`, `setIntegral_povmDensity_entry`, `integral_povmDensity_eq_symProjector`:
  Radon–Nikodym operator density `E_x` (`eq:global_povm_radon_nikodym_density`) and weak
  normalization `∫ E_x λ_M(dx) = Π_sym^{(n)}` (`eq:global_povm_density_weak_normalization`).
- `povmDensity_isDensityMatrix_ae`, `povmDensity_symSupport_ae`,
  `outcomeKernel_eq_withDensity_povmDensity`: unit-trace PSD and `Sym^n`-support a.e., plus the
  Born-rule likelihood factorization `p_M(dx | φ) = Tr[ρ_φ^{⊗ n} E_x] λ_M(dx)`.

## Source correspondence

- `main.tex`: Subsection `subsec:global_symmetric_power_notation`
  (L1261-1290).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

section POVMRadonNikodym

variable {𝓧 ι : Type*} [MeasurableSpace 𝓧] [Fintype ι] [DecidableEq ι]

private lemma hermitian_trace_re_eq {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : (RCLike.re A.trace : ℂ) = A.trace :=
  Complex.conj_eq_iff_re.mp (by
    simpa [RCLike.star_def, Matrix.trace_conjTranspose] using congrArg Matrix.trace hA.eq)

/-- Compressed POVM `M_n(B) = Π_sym^{(n)} M(B) Π_sym^{(n)}` as a vector measure. -/
def compressedEffectMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    VectorMeasure 𝓧 (Matrix (Fin n → ι) (Fin n → ι) ℂ) where
  measureOf' B := symProjector n ι * M B * symProjector n ι
  empty' := by simp
  not_measurable' B hB := by simp [povm_not_measurableSet M hB]
  m_iUnion' f hf hd := by
    let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →+ Matrix (Fin n → ι) (Fin n → ι) ℂ :=
      { toFun := fun A ↦ symProjector n ι * A * symProjector n ι
        map_zero' := by simp, map_add' := fun A B ↦ by simp [mul_add, add_mul] }
    exact (povm_m_iUnion M hf hd).map L ((continuous_const.mul continuous_id).mul continuous_const)

theorem compressedEffectMeasure_apply (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (B : Set 𝓧) :
    compressedEffectMeasure n M B = symProjector n ι * M B * symProjector n ι := by rfl

theorem compressedEffectMeasure_univ (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    compressedEffectMeasure n M Set.univ = symProjector n ι := by
  rw [compressedEffectMeasure_apply, povm_univ, Matrix.mul_one, symProjector_mul_self]

theorem compressedEffectMeasure_posSemidef (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) {B : Set 𝓧}
    (hB : MeasurableSet B) : (compressedEffectMeasure n M B).PosSemidef := by
  rw [compressedEffectMeasure_apply]
  have h := (povm_posSemidef M hB).mul_mul_conjTranspose_same (symProjector n ι)
  rwa [(symProjector_isHermitian n ι).eq] at h

theorem compressedEffectMeasure_isHermitian (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) {B : Set 𝓧}
    (hB : MeasurableSet B) : (compressedEffectMeasure n M B).IsHermitian :=
  (compressedEffectMeasure_posSemidef n M hB).isHermitian

theorem compressedEffectMeasure_symSupport (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (B : Set 𝓧) :
    symProjector n ι * compressedEffectMeasure n M B = compressedEffectMeasure n M B ∧
      compressedEffectMeasure n M B * symProjector n ι = compressedEffectMeasure n M B :=
  ⟨by rw [compressedEffectMeasure_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        symProjector_mul_self],
   by rw [compressedEffectMeasure_apply, Matrix.mul_assoc, symProjector_mul_self]⟩

/-- Scalar dominating measure `λ_M(B) = Tr[M_n(B)]`. -/
def povmTraceMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : Measure 𝓧 :=
  outcomeMeasure M (symProjector n ι) (symProjector_posSemidef n ι)

theorem povmTraceMeasure_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    povmTraceMeasure n M =
      outcomeMeasure M (symProjector n ι) (symProjector_posSemidef n ι) := by rfl

@[simp]
theorem povmTraceMeasure_apply (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) {B : Set 𝓧}
    (hB : MeasurableSet B) :
    povmTraceMeasure n M B = ENNReal.ofReal (RCLike.re (compressedEffectMeasure n M B).trace) := by
  rw [povmTraceMeasure_def, outcomeMeasure_apply M _ _ hB, compressedEffectMeasure_apply,
    Matrix.trace_mul_cycle, symProjector_mul_self]

theorem povmTraceMeasure_univ (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    povmTraceMeasure n M Set.univ = (symSubspaceDim n (Fintype.card ι) : ℝ≥0∞) := by
  rw [povmTraceMeasure_apply n M MeasurableSet.univ, compressedEffectMeasure_univ,
    trace_symProjector]; simp [ENNReal.ofReal_natCast]

scoped instance isFiniteMeasure_povmTraceMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    IsFiniteMeasure (povmTraceMeasure n M) where
  measure_univ_lt_top := by rw [povmTraceMeasure_univ]; exact ENNReal.natCast_lt_top _

/-- Exact relation `p_M = D_n⁻¹ • λ_M` between the prior predictive marginal `p_M` and `λ_M`. -/
theorem priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure [Nonempty ι] (n : ℕ)
    (M : POVM 𝓧 (Fin n → ι)) :
    priorOutcomeMeasure n M =
      ((symSubspaceDim n (Fintype.card ι) : ℝ≥0∞)⁻¹) • povmTraceMeasure n M := by
  ext B hB
  rw [priorOutcomeMeasure_apply n M hB, smul_apply, smul_eq_mul, povmTraceMeasure_apply n M hB]
  simp_rw [outcomeKernel_apply_set n M _ hB]
  have hf_int : Integrable (fun φ : ℙ ℂ (ι → ℂ) ↦
      RCLike.re (nCopyPureState n φ * M B).trace) (haarPureStateMeasure (ι := ι)) :=
    (Complex.continuous_re.comp (Continuous.matrix_trace
      ((continuous_nCopyPureState n).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_nn : 0 ≤ᵐ[haarPureStateMeasure (ι := ι)]
      fun φ ↦ RCLike.re (nCopyPureState n φ * M B).trace :=
    Filter.Eventually.of_forall fun φ ↦
      re_trace_mul_posSemidef_nonneg (nCopyPureState_posSemidef n φ) (povm_posSemidef M hB)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  have hint_c (a b : Fin n → ι) : Integrable (fun φ : ℙ ℂ (ι → ℂ) ↦ nCopyPureState n φ a b)
      (haarPureStateMeasure (ι := ι)) :=
    (((continuous_apply b).comp (continuous_apply a)).comp
      (continuous_nCopyPureState n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htr_int : Integrable (fun φ : ℙ ℂ (ι → ℂ) ↦ (nCopyPureState n φ * M B).trace)
      (haarPureStateMeasure (ι := ι)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hint_c a b).mul_const _
  have hint_eq : ∫ φ : ℙ ℂ (ι → ℂ), RCLike.re (nCopyPureState n φ * M B).trace
        ∂haarPureStateMeasure (ι := ι) =
      ((symSubspaceDim n (Fintype.card ι) : ℝ)⁻¹) *
        RCLike.re (compressedEffectMeasure n M B).trace := by
    change ∫ φ, Complex.reCLM (nCopyPureState n φ * M B).trace
      ∂haarPureStateMeasure (ι := ι) = _
    rw [Complex.reCLM.integral_comp_comm htr_int]
    change (∫ φ, (nCopyPureState n φ * M B).trace ∂haarPureStateMeasure (ι := ι)).re = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ (hint_c a b).mul_const _]
    have hrow (a : Fin n → ι) :
        (∫ φ, ∑ b, nCopyPureState n φ a b * M B b a ∂haarPureStateMeasure (ι := ι)) =
          (symSubspaceDim n (Fintype.card ι) : ℂ)⁻¹ * ∑ b, symProjector n ι a b * M B b a := by
      rw [integral_finsetSum Finset.univ fun b _ ↦ (hint_c a b).mul_const _]
      simp_rw [integral_mul_const, integral_nCopyPureState_apply n, Finset.mul_sum, mul_assoc]
    simp_rw [hrow, ← Finset.mul_sum]
    have htr_eq : (∑ a, ∑ b, symProjector n ι a b * M B b a) =
        (compressedEffectMeasure n M B).trace := by
      rw [compressedEffectMeasure_apply, Matrix.trace_mul_cycle, symProjector_mul_self]; rfl
    rw [htr_eq, show (symSubspaceDim n (Fintype.card ι) : ℂ)⁻¹ =
      (((symSubspaceDim n (Fintype.card ι) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RCLike.re_to_complex]; rfl
  rw [hint_eq, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast symSubspaceDim_pos Fintype.card_pos n),
    ENNReal.ofReal_natCast]

private def ketBra {m : Type*} (v : m → ℂ) : Matrix m m ℂ := Matrix.of fun i j ↦ v i * star (v j)

private lemma ketBra_posSemidef {m : Type*} [Finite m] (v : m → ℂ) : (ketBra v).PosSemidef := by
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [ketBra, mul_comm])
    fun x ↦ ?_
  have hsum : star x ⬝ᵥ (ketBra v *ᵥ x) =
      (∑ i, star (x i) * v i) * star (∑ j, star (x j) * v j) := by
    simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply, star_sum,
      star_mul, star_star]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, RCLike.star_def, Complex.mul_conj]
  exact Complex.le_def.mpr ⟨Complex.normSq_nonneg _, rfl⟩

private lemma trace_ketBra_mul {m : Type*} [Fintype m] (v : m → ℂ) (A : Matrix m m ℂ) :
    (ketBra v * A).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_ketBra_mul_le_normSq_mul_trace {m : Type*} [Fintype m] (v : m → ℂ)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    RCLike.re (ketBra v * A).trace ≤ (star v ⬝ᵥ v).re * RCLike.re A.trace := by
  classical
  let N : ℝ := (star v ⬝ᵥ v).re
  let C : Matrix m m ℂ := (N : ℂ) • (1 : Matrix m m ℂ) - ketBra v
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        (ketBra_posSemidef v).isHermitian.eq]; simp [C]
    · have hx1 : star x ⬝ᵥ (((N : ℂ) • (1 : Matrix m m ℂ)) *ᵥ x) = (N : ℂ) * (star x ⬝ᵥ x) := by
        simp [dotProduct, Matrix.mulVec, Matrix.one_apply, Finset.mul_sum, mul_left_comm]
      have hx2 : star x ⬝ᵥ (ketBra v *ᵥ x) = (Complex.normSq (star x ⬝ᵥ v) : ℂ) := by
        have hprod : star x ⬝ᵥ (ketBra v *ᵥ x) = (star x ⬝ᵥ v) * star (star x ⬝ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, Pi.star_apply, star_sum,
            star_mul, star_star]
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hprod, RCLike.star_def, Complex.mul_conj]
      have hx_re : star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (by simp [dotProduct, mul_comm])).symm
      have hsum_norm (z : m → ℂ) : ∑ i : m, ‖z i‖ ^ 2 = (star z ⬝ᵥ z).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
      have hcs : Complex.normSq (star x ⬝ᵥ v) ≤ N * (star x ⬝ᵥ x).re := by
        have h1 : ‖star x ⬝ᵥ v‖ ≤ ∑ i : m, ‖x i‖ * ‖v i‖ := by
          simpa [dotProduct, norm_mul, norm_star] using norm_sum_le Finset.univ
            fun i : m ↦ star (x i) * v i
        have h2 := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ by positivity)).mpr h1
        have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖v i‖)
        rw [← Complex.normSq_eq_norm_sq] at h2
        rw [hsum_norm x, hsum_norm v, mul_comm] at h3; exact h2.trans h3
      rw [Matrix.sub_mulVec, dotProduct_sub, hx1, hx2, hx_re]
      exact Complex.le_def.mpr ⟨by simp [hcs], by simp⟩
  have hnn := re_trace_mul_posSemidef_nonneg hC hA
  have htr : RCLike.re (C * A).trace = N * RCLike.re A.trace - RCLike.re (ketBra v * A).trace := by
    simp [C, sub_mul, trace_sub, trace_smul]
  linarith

private def symKetBra {n : ℕ} (v : (Fin n → ι) → ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ := symProjector n ι * ketBra v * symProjector n ι

private lemma symKetBra_posSemidef {n : ℕ} (v : (Fin n → ι) → ℂ) :
    (symKetBra (ι := ι) v).PosSemidef := by
  have h := (ketBra_posSemidef v).mul_mul_conjTranspose_same (symProjector n ι)
  rwa [(symProjector_isHermitian n ι).eq] at h

private def projOutcomeMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ) :
    Measure 𝓧 := outcomeMeasure M (symKetBra v) (symKetBra_posSemidef v)

private lemma projOutcomeMeasure_apply (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ)
    {B : Set 𝓧} (hB : MeasurableSet B) : projOutcomeMeasure n M v B =
      ENNReal.ofReal (RCLike.re (ketBra v * compressedEffectMeasure n M B).trace) := by
  dsimp only [projOutcomeMeasure]
  rw [outcomeMeasure_apply M _ _ hB, symKetBra, compressedEffectMeasure_apply]
  congr 2
  rw [Matrix.mul_assoc (symProjector n ι), Matrix.mul_assoc (symProjector n ι),
    Matrix.trace_mul_comm (symProjector n ι), Matrix.mul_assoc (ketBra v),
    Matrix.mul_assoc (ketBra v)]

private lemma projOutcomeMeasure_le_smul (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (v : (Fin n → ι) → ℂ) :
    projOutcomeMeasure n M v ≤ ENNReal.ofReal (star v ⬝ᵥ v).re • povmTraceMeasure n M := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [projOutcomeMeasure_apply n M v hB, smul_apply, smul_eq_mul, povmTraceMeasure_apply n M hB]
  have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
    simpa [dotProduct, Complex.normSq_apply] using
      Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)
  exact (ENNReal.ofReal_le_ofReal
    (trace_ketBra_mul_le_normSq_mul_trace v (compressedEffectMeasure_posSemidef n M hB))).trans_eq
    (ENNReal.ofReal_mul hnn)

private lemma projOutcomeMeasure_ac (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ) :
    projOutcomeMeasure n M v ≪ povmTraceMeasure n M :=
  Measure.AbsolutelyContinuous.mk fun B _ hB0 ↦ by
    have hle := projOutcomeMeasure_le_smul n M v B
    rw [smul_apply, smul_eq_mul, hB0, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle

private lemma isFiniteMeasure_projOutcomeMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (v : (Fin n → ι) → ℂ) : IsFiniteMeasure (projOutcomeMeasure n M v) where
  measure_univ_lt_top := by
    have hle := projOutcomeMeasure_le_smul n M v Set.univ; rw [smul_apply, smul_eq_mul] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

private lemma projOutcomeMeasure_unit_smul (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (c : ℂ)
    (hc : c * star c = 1) (v : (Fin n → ι) → ℂ) :
    projOutcomeMeasure n M (c • v) = projOutcomeMeasure n M v := by
  have hkb : ketBra (c • v) = ketBra v := by
    ext i j; simp only [ketBra, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    calc (c * v i) * (star (v j) * star c) = (c * star c) * (v i * star (v j)) := by ring
      _ = v i * star (v j) := by rw [hc, one_mul]
  simp [projOutcomeMeasure, symKetBra, hkb]

private def rnQuad (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ) (x : 𝓧) : ℝ :=
  ((projOutcomeMeasure n M v).rnDeriv (povmTraceMeasure n M) x).toReal

private lemma measurable_rnQuad (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ) :
    Measurable (rnQuad n M v) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

private lemma integrable_rnQuad (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ) :
    Integrable (rnQuad n M v) (povmTraceMeasure n M) :=
  have := isFiniteMeasure_projOutcomeMeasure n M v
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ Set.univ))

private lemma setIntegral_rnQuad (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (v : (Fin n → ι) → ℂ)
    {B : Set 𝓧} (hB : MeasurableSet B) :
    ∫ x in B, rnQuad n M v x ∂povmTraceMeasure n M =
      RCLike.re (star v ⬝ᵥ (compressedEffectMeasure n M B *ᵥ v)) := by
  have := isFiniteMeasure_projOutcomeMeasure n M v; dsimp only [rnQuad]
  rw [Measure.setIntegral_toReal_rnDeriv' (projOutcomeMeasure_ac n M v) hB, Measure.real,
    projOutcomeMeasure_apply n M v hB, ENNReal.toReal_ofReal
      (re_trace_mul_posSemidef_nonneg (ketBra_posSemidef v)
        (compressedEffectMeasure_posSemidef n M hB)), trace_ketBra_mul]

/-- Radon–Nikodym operator density `E_x` of the compressed POVM `M_n` wrt `λ_M`. -/
def povmDensity (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun a b ↦
    (((rnQuad n M (Pi.single a 1 + Pi.single b 1) x -
        rnQuad n M (Pi.single a 1 - Pi.single b 1) x) / 4 : ℝ) : ℂ) +
    (((rnQuad n M (Pi.single a 1 - Complex.I • Pi.single b 1) x -
        rnQuad n M (Pi.single a 1 + Complex.I • Pi.single b 1) x) / 4 : ℝ) : ℂ) * Complex.I

theorem measurable_povmDensity (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : Measurable (povmDensity n M) :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_rnQuad n M _).sub (measurable_rnQuad n M _)).div_const 4)).add
      ((Complex.continuous_ofReal.measurable.comp
        (((measurable_rnQuad n M _).sub (measurable_rnQuad n M _)).div_const 4)).mul_const
          Complex.I)

theorem povmDensity_isHermitian (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) :
    (povmDensity n M x).IsHermitian := by
  ext a b
  have hpos : projOutcomeMeasure n M (Pi.single b (1 : ℂ) + Pi.single a (1 : ℂ)) =
      projOutcomeMeasure n M (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ)) := by rw [add_comm]
  have hneg : projOutcomeMeasure n M (Pi.single b (1 : ℂ) - Pi.single a (1 : ℂ)) =
      projOutcomeMeasure n M (Pi.single a (1 : ℂ) - Pi.single b (1 : ℂ)) := by
    rw [show (Pi.single b (1 : ℂ) - Pi.single a (1 : ℂ) : (Fin n → ι) → ℂ) =
        (-1 : ℂ) • (Pi.single a (1 : ℂ) - Pi.single b (1 : ℂ)) by ext k; simp]
    exact projOutcomeMeasure_unit_smul n M (-1) (by simp) _
  have him1 : projOutcomeMeasure n M (Pi.single b (1 : ℂ) - Complex.I • Pi.single a (1 : ℂ)) =
      projOutcomeMeasure n M (Pi.single a (1 : ℂ) + Complex.I • Pi.single b (1 : ℂ)) := by
    rw [show (Pi.single b (1 : ℂ) - Complex.I • Pi.single a (1 : ℂ) : (Fin n → ι) → ℂ) =
        (-Complex.I : ℂ) • (Pi.single a (1 : ℂ) + Complex.I • Pi.single b (1 : ℂ)) by
      ext k; simp [mul_add, ← mul_assoc, Complex.I_mul_I]; ring]
    exact projOutcomeMeasure_unit_smul n M (-Complex.I) (by simp [Complex.I_mul_I]) _
  have him2 : projOutcomeMeasure n M (Pi.single b (1 : ℂ) + Complex.I • Pi.single a (1 : ℂ)) =
      projOutcomeMeasure n M (Pi.single a (1 : ℂ) - Complex.I • Pi.single b (1 : ℂ)) := by
    rw [show (Pi.single b (1 : ℂ) + Complex.I • Pi.single a (1 : ℂ) : (Fin n → ι) → ℂ) =
        (Complex.I : ℂ) • (Pi.single a (1 : ℂ) - Complex.I • Pi.single b (1 : ℂ)) by
      ext k; simp [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring]
    exact projOutcomeMeasure_unit_smul n M Complex.I (by simp [Complex.I_mul_I]) _
  simp only [conjTranspose_apply, povmDensity, Matrix.of_apply, RCLike.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [rnQuad, hpos, hneg, him1, him2]
  push_cast; ring

theorem integrable_povmDensity_entry (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (a b : Fin n → ι) :
    Integrable (fun x ↦ povmDensity n M x a b) (povmTraceMeasure n M) :=
  (Complex.ofRealCLM.integrable_comp
    (((integrable_rnQuad n M _).sub (integrable_rnQuad n M _)).div_const 4)).add
    ((Complex.ofRealCLM.integrable_comp
      (((integrable_rnQuad n M _).sub (integrable_rnQuad n M _)).div_const 4)).mul_const
      Complex.I)

private lemma quad_single_pair {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (a b : m) (z : ℂ) : star (Pi.single a (1 : ℂ) + z • Pi.single b (1 : ℂ)) ⬝ᵥ
      (A *ᵥ (Pi.single a (1 : ℂ) + z • Pi.single b (1 : ℂ))) =
      A a a + z * A a b + star z * A b a + (star z * z) * A b b := by
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    Pi.single_apply, star_add, apply_ite star, star_one, star_zero, mul_add, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma hermitian_polarization_re_im {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (a b : m) :
    (A a b).re = (RCLike.re (star (Pi.single a 1 + Pi.single b 1) ⬝ᵥ
        (A *ᵥ (Pi.single a 1 + Pi.single b 1))) -
      RCLike.re (star (Pi.single a 1 - Pi.single b 1) ⬝ᵥ
        (A *ᵥ (Pi.single a 1 - Pi.single b 1)))) / 4 ∧
    (A a b).im = (RCLike.re (star (Pi.single a 1 - Complex.I • Pi.single b 1) ⬝ᵥ
        (A *ᵥ (Pi.single a 1 - Complex.I • Pi.single b 1))) -
      RCLike.re (star (Pi.single a 1 + Complex.I • Pi.single b 1) ⬝ᵥ
        (A *ᵥ (Pi.single a 1 + Complex.I • Pi.single b 1)))) / 4 := by
  have h1 := quad_single_pair A a b 1; have h2 := quad_single_pair A a b (-1)
  have h3 := quad_single_pair A a b (-Complex.I); have h4 := quad_single_pair A a b Complex.I
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, one_mul, star_one, neg_mul, mul_neg, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, Complex.I_mul_I] at h1 h2 h3 h4
  simp only [RCLike.re_to_complex, h1, h2, h3, h4, (hA.apply b a).symm, Complex.star_def,
    Complex.add_re, Complex.sub_re, Complex.I_mul_re, Complex.conj_re, Complex.conj_im]
  exact ⟨by ring, by ring⟩

theorem setIntegral_povmDensity_entry (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (a b : Fin n → ι)
    {B : Set 𝓧} (hB : MeasurableSet B) :
    ∫ x in B, povmDensity n M x a b ∂povmTraceMeasure n M = compressedEffectMeasure n M B a b := by
  let f1 (x : 𝓧) : ℝ := (rnQuad n M (Pi.single a 1 + Pi.single b 1) x -
    rnQuad n M (Pi.single a 1 - Pi.single b 1) x) / 4
  let f2 (x : 𝓧) : ℝ := (rnQuad n M (Pi.single a 1 - Complex.I • Pi.single b 1) x -
    rnQuad n M (Pi.single a 1 + Complex.I • Pi.single b 1) x) / 4
  have hf1_int : IntegrableOn f1 B (povmTraceMeasure n M) :=
    (((integrable_rnQuad n M _).sub (integrable_rnQuad n M _)).div_const 4).integrableOn
  have hf2_int : IntegrableOn f2 B (povmTraceMeasure n M) :=
    (((integrable_rnQuad n M _).sub (integrable_rnQuad n M _)).div_const 4).integrableOn
  have hpol := hermitian_polarization_re_im (compressedEffectMeasure_isHermitian n M hB) a b
  have hre : ∫ x in B, f1 x ∂povmTraceMeasure n M = (compressedEffectMeasure n M B a b).re := by
    dsimp only [f1]; rw [integral_div, integral_sub (integrable_rnQuad n M _).integrableOn
      (integrable_rnQuad n M _).integrableOn, setIntegral_rnQuad n M _ hB,
      setIntegral_rnQuad n M _ hB, ← hpol.1]
  have him : ∫ x in B, f2 x ∂povmTraceMeasure n M = (compressedEffectMeasure n M B a b).im := by
    dsimp only [f2]; rw [integral_div, integral_sub (integrable_rnQuad n M _).integrableOn
      (integrable_rnQuad n M _).integrableOn, setIntegral_rnQuad n M _ hB,
      setIntegral_rnQuad n M _ hB, ← hpol.2]
  simp only [povmDensity, Matrix.of_apply]
  change ∫ x in B, (Complex.ofRealCLM (f1 x) + Complex.ofRealCLM (f2 x) * Complex.I)
    ∂povmTraceMeasure n M = _
  rw [integral_add (Complex.ofRealCLM.integrable_comp hf1_int)
      ((Complex.ofRealCLM.integrable_comp hf2_int).mul_const Complex.I),
    integral_mul_const Complex.I, Complex.ofRealCLM.integral_comp_comm hf1_int,
    Complex.ofRealCLM.integral_comp_comm hf2_int]
  change ((∫ x in B, f1 x ∂povmTraceMeasure n M : ℝ) : ℂ) +
      ((∫ x in B, f2 x ∂povmTraceMeasure n M : ℝ) : ℂ) * Complex.I = _
  rw [hre, him, Complex.re_add_im]

theorem integral_povmDensity_eq_symProjector (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    (Matrix.of fun a b ↦ ∫ x, povmDensity n M x a b ∂povmTraceMeasure n M) = symProjector n ι := by
  ext a b; rw [Matrix.of_apply, ← setIntegral_univ,
    setIntegral_povmDensity_entry n M a b MeasurableSet.univ, compressedEffectMeasure_univ]

theorem integrable_povmDensity_trace_mul (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Integrable (fun x ↦ (A * povmDensity n M x).trace) (povmTraceMeasure n M) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_povmDensity_entry n M b a).const_mul (A a b)

theorem setIntegral_povmDensity_trace_mul (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) {B : Set 𝓧} (hB : MeasurableSet B) :
    ∫ x in B, (A * povmDensity n M x).trace ∂povmTraceMeasure n M =
      (A * compressedEffectMeasure n M B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum Finset.univ fun a _ ↦ (integrable_finsetSum Finset.univ fun b _ ↦
    (integrable_povmDensity_entry n M b a).const_mul (A a b)).integrableOn]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦
    ((integrable_povmDensity_entry n M b a).const_mul (A a b)).integrableOn]
  simp_rw [integral_const_mul, setIntegral_povmDensity_entry n M _ a hB]

theorem povmDensity_isDensityMatrix_ae (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂povmTraceMeasure n M, (povmDensity n M x).IsDensityMatrix := by
  let mu := povmTraceMeasure n M
  let ratC (p : ℚ × ℚ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let ratVec : ((Fin n → ι) → ℚ × ℚ) → ((Fin n → ι) → ℂ) := Pi.map fun _ ↦ ratC
  have hrat_nn (r : (Fin n → ι) → ℚ × ℚ) :
      0 ≤ᵐ[mu] fun x ↦ (star (ratVec r) ⬝ᵥ (povmDensity n M x *ᵥ ratVec r)).re := by
    let v := ratVec r
    have hq_c : Integrable (fun x ↦ star v ⬝ᵥ (povmDensity n M x *ᵥ v)) mu := by
      simpa only [← trace_ketBra_mul] using integrable_povmDensity_trace_mul n M (ketBra v)
    refine ae_nonneg_of_forall_setIntegral_nonneg (Complex.reCLM.integrable_comp hq_c)
      fun B hB _ ↦ ?_
    have hset : ∫ x in B, (star v ⬝ᵥ (povmDensity n M x *ᵥ v)).re ∂mu =
        (star v ⬝ᵥ (compressedEffectMeasure n M B *ᵥ v)).re := by
      change ∫ x in B, Complex.reCLM (star v ⬝ᵥ (povmDensity n M x *ᵥ v)) ∂mu = _
      rw [Complex.reCLM.integral_comp_comm hq_c.integrableOn]
      simp_rw [← trace_ketBra_mul]; rw [setIntegral_povmDensity_trace_mul n M (ketBra v) hB]; rfl
    rw [hset]; simpa [RCLike.re_to_complex] using
      (Complex.le_def.mp ((compressedEffectMeasure_posSemidef n M hB).dotProduct_mulVec_nonneg v)).1
  have hdense : DenseRange ratVec := by
    have hd1 : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
    have hC : DenseRange ratC := by
      rw [show ratC = Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) from
        funext fun ⟨_, _⟩ ↦ by simp [ratC, Complex.equivRealProdCLM_symm_apply]]
      exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hd1.prodMap hd1)
        Complex.equivRealProdCLM.symm.continuous
    exact DenseRange.piMap fun _ ↦ hC
  have htr : (fun x ↦ (povmDensity n M x).trace) =ᵐ[mu] fun _ ↦ (1 : ℂ) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (by simpa only [Matrix.one_mul] using integrable_povmDensity_trace_mul n M 1)
      (integrable_const 1) fun B hB _ ↦ ?_
    have htrB : ∫ x in B, (povmDensity n M x).trace ∂mu =
        (compressedEffectMeasure n M B).trace := by
      simpa only [Matrix.one_mul] using setIntegral_povmDensity_trace_mul n M 1 hB
    have hlam : ((mu B).toReal : ℂ) = (compressedEffectMeasure n M B).trace := by
      rw [povmTraceMeasure_apply n M hB, ENNReal.toReal_ofReal
        (RCLike.nonneg_iff.mp (compressedEffectMeasure_posSemidef n M hB).trace_nonneg).1]
      exact hermitian_trace_re_eq (compressedEffectMeasure_isHermitian n M hB)
    rw [htrB, ← hlam, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Complex.real_smul, mul_one]
  filter_upwards [ae_all_iff.mpr hrat_nn, htr] with x hxr hxtr
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (povmDensity_isHermitian n M x) fun w ↦ ?_, hxtr⟩
  have hcont : Continuous (fun z : (Fin n → ι) → ℂ ↦ (star z ⬝ᵥ (povmDensity n M x *ᵥ z)).re) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; fun_prop
  have hstar : star (star w ⬝ᵥ (povmDensity n M x *ᵥ w)) = star w ⬝ᵥ (povmDensity n M x *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_sum, star_mul,
      star_star]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← (povmDensity_isHermitian n M x).apply b a, star_star]; ring
  exact Complex.le_def.mpr ⟨hdense.induction_on w (isClosed_le continuous_const hcont) hxr,
    (Complex.conj_eq_iff_im.mp hstar).symm⟩

theorem povmDensity_symSupport_ae (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂povmTraceMeasure n M,
      symProjector n ι * povmDensity n M x = povmDensity n M x ∧
        povmDensity n M x * symProjector n ι = povmDensity n M x := by
  let mu := povmTraceMeasure n M
  have hleft (a b : Fin n → ι) :
      (fun x ↦ (symProjector n ι * povmDensity n M x) a b) =ᵐ[mu]
        fun x ↦ povmDensity n M x a b := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (integrable_finsetSum _ fun k _ ↦ (integrable_povmDensity_entry n M k b).const_mul _)
      (integrable_povmDensity_entry n M a b) fun B hB _ ↦ ?_
    simp only [Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((integrable_povmDensity_entry n M k b).const_mul (symProjector n ι a k)).integrableOn]
    simp_rw [integral_const_mul, setIntegral_povmDensity_entry n M _ b hB]
    exact (congr_fun₂ (compressedEffectMeasure_symSupport n M B).1 a b).trans
      (setIntegral_povmDensity_entry n M a b hB).symm
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hleft a b] with x hx
  have h1 : symProjector n ι * povmDensity n M x = povmDensity n M x := by ext a b; exact hx a b
  have h2 : povmDensity n M x * symProjector n ι = povmDensity n M x := by
    have h := congrArg conjTranspose h1
    rwa [conjTranspose_mul, (symProjector_isHermitian n ι).eq,
      (povmDensity_isHermitian n M x).eq] at h
  exact ⟨h1, h2⟩

theorem outcomeKernel_apply_eq_lintegral_povmDensity (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (φ : ℙ ℂ (ι → ℂ)) {B : Set 𝓧} (hB : MeasurableSet B) :
    (outcomeKernel n M φ B).toReal =
      ∫ x in B, RCLike.re (nCopyPureState n φ * povmDensity n M x).trace
        ∂povmTraceMeasure n M := by
  let ρ := nCopyPureState n φ
  have hcomp_tr : (ρ * M B).trace = (ρ * compressedEffectMeasure n M B).trace := by
    rw [compressedEffectMeasure_apply]
    exact (by
      rw [← Matrix.mul_assoc ρ, Matrix.trace_mul_cycle, symProjector_mul_nCopyPureState,
        ← Matrix.mul_assoc ρ, nCopyPureState_mul_symProjector] :
        (ρ * (symProjector n ι * M B * symProjector n ι)).trace = (ρ * M B).trace).symm
  have hker_tr : (outcomeKernel n M φ B).toReal =
      RCLike.re (ρ * compressedEffectMeasure n M B).trace := by
    rw [outcomeKernel_apply_set n M φ hB, ENNReal.toReal_ofReal
      (re_trace_mul_posSemidef_nonneg (nCopyPureState_posSemidef n φ) (povm_posSemidef M hB)),
      hcomp_tr]
  have hint := (integrable_povmDensity_trace_mul n M ρ).integrableOn (s := B)
  change _ = ∫ x in B, Complex.reCLM (ρ * povmDensity n M x).trace ∂povmTraceMeasure n M
  rw [hker_tr, Complex.reCLM.integral_comp_comm hint, setIntegral_povmDensity_trace_mul n M ρ hB]
  rfl

theorem outcomeKernel_eq_withDensity_povmDensity (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (φ : ℙ ℂ (ι → ℂ)) :
    outcomeKernel n M φ =
      (povmTraceMeasure n M).withDensity
        (fun x ↦ ENNReal.ofReal (RCLike.re (nCopyPureState n φ * povmDensity n M x).trace)) := by
  ext B hB; rw [withDensity_apply _ hB]
  let f : 𝓧 → ℝ := fun x ↦ RCLike.re (nCopyPureState n φ * povmDensity n M x).trace
  have hf_int : IntegrableOn f B (povmTraceMeasure n M) :=
    (Complex.reCLM.integrable_comp (integrable_povmDensity_trace_mul n M _)).integrableOn
  have hf_nn : 0 ≤ᵐ[(povmTraceMeasure n M).restrict B] f :=
    ae_restrict_of_ae (by
      filter_upwards [povmDensity_isDensityMatrix_ae n M] with x hx
      exact re_trace_mul_posSemidef_nonneg (nCopyPureState_posSemidef n φ) hx.posSemidef)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ← outcomeKernel_apply_eq_lintegral_povmDensity n M φ hB,
    ENNReal.ofReal_toReal (measure_ne_top (outcomeKernel n M φ) B)]

end POVMRadonNikodym

end Papers.arxiv_2609_10072
