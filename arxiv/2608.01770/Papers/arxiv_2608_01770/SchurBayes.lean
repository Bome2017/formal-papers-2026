module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.SchurTwirl
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Doubly Correlated Wishart Prior and Schur--Bayes Decomposition (Proposition 3.2)

This module formalizes the doubly correlated Wishart prior `Π_a^{(m)}` (`eq:G-def`,
`eq:tilted-prior`), its phase invariance and a.s. nonvanishing, and Proposition 3.2
(`prop:schur-bayes`) of *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the
Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `wishartMatrix`, `wishartBaseLaw`, `sizeBiasedPrior`, `sizeBiasedAvgPureState`, `schurLaw`:
  the doubly correlated Wishart model, its `m`-th radial size-biased prior, the `m`-copy
  prior-averaged pure state `Ψ̄_a^{(m)}`, and the induced Schur-label probability law `P_a^{(m)}`.

## Main results

* `isProbabilityMeasure_sizeBiasedPrior`, `sizeBiasedPrior_map_phase`,
  `ae_ne_zero_sizeBiasedPrior`: probability, phase invariance, and a.s. nonvanishing of `Π_a^{(m)}`.
* `schur_bayes_decomposition`: `Ψ̄_a^{(m)} = ∑_μ P_a^{(m)}(μ) Ω_μ` (`eq:schur-bayes-decomp`).
* `traceDistance_sizeBiasedAvgPureState_eq_tv`:
  `d_tr(Ψ̄_0^{(m)}, Ψ̄_1^{(m)}) = TV(P_0^{(m)}, P_1^{(m)})` (`eq:trace-TV`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Doubly correlated Wishart prior and Proposition 3.2 (`prop:schur-bayes`) -/

section SchurBayes

/-- The doubly correlated Wishart matrix `G = U D_a^{1/2} Z D_a^{1/2} V^*` (`eq:G-def`). -/
noncomputable def wishartMatrix {r : ℕ} (a : Fin r → ℝ)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (U : Matrix (Fin r) (Fin r) ℂ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
    Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) *
    (V : Matrix (Fin r) (Fin r) ℂ)ᴴ

/-- The base law `G ~ wishartBaseLaw r a` where `(U, V, Z)` are independent with `U, V ~ Haar(U(r))`
and `Z ~ complexGinibre r r` (`eq:G-def`). -/
noncomputable def wishartBaseLaw (r : ℕ) (a : Fin r → ℝ) :
    Measure (Matrix (Fin r) (Fin r) ℂ) :=
  ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
    ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
      (complexGinibre r r))).map
    (fun t ↦ wishartMatrix a t.1 t.2.1 t.2.2)

/-- The `m`-th radial size-biased prior `dΠ_a^{(m)}(G) ∝ ‖G‖_F^{2m} dG` (`eq:tilted-prior`). -/
noncomputable def sizeBiasedPrior (r m : ℕ) (a : Fin r → ℝ) :
    Measure (Matrix (Fin r) (Fin r) ℂ) :=
  (wishartBaseLaw r a).withDensity fun G ↦
    ENNReal.ofReal
      (((‖matrixVec G‖ ^ 2) ^ m) /
        ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂wishartBaseLaw r a)

/-- The `m`-copy prior-averaged pure state `Ψ̄_a^{(m)} = 𝔼_{G ~ Π_a^{(m)}} |ψ_G⟩⟨ψ_G|^{⊗m}`
(`eq:Bayes-pure`). -/
noncomputable def sizeBiasedAvgPureState (r m : ℕ) (a : Fin r → ℝ) :
    Matrix (Fin m → Fin r × Fin r) (Fin m → Fin r × Fin r) ℂ :=
  matrixIntegral (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) m)
    (sizeBiasedPrior r m a)

/-- The induced Schur-label probability law `P_a^{(m)}(μ) = s_μ(a)^2 / ∑_ν s_ν(a)^2`
(`eq:schur-bayes-law`). -/
noncomputable def schurLaw (r m : ℕ) (a : Fin r → ℝ) (μ : m.Partition) : ℝ :=
  (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 /
    ∑ ν : m.Partition, (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ ν)) ^ 2

theorem schurLaw_eq (r m : ℕ) (a : Fin r → ℝ) (μ : m.Partition) :
    schurLaw r m a μ =
      (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 /
        ∑ ν : m.Partition, (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ ν)) ^ 2 := by
  unfold schurLaw; rfl

theorem wishartMatrix_eq {r : ℕ} (a : Fin r → ℝ)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    wishartMatrix a U V Z =
      (U : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
        Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
  unfold wishartMatrix; rfl

theorem sizeBiasedPrior_eq (r m : ℕ) (a : Fin r → ℝ) :
    sizeBiasedPrior r m a =
      (wishartBaseLaw r a).withDensity fun G ↦
        ENNReal.ofReal
          (((‖matrixVec G‖ ^ 2) ^ m) /
            ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂wishartBaseLaw r a) := by
  unfold sizeBiasedPrior; rfl

/-- Definitional unfolding of `wishartBaseLaw`. -/
theorem wishartBaseLaw_eq (r : ℕ) (a : Fin r → ℝ) :
    wishartBaseLaw r a =
      ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
        ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          (complexGinibre r r))).map
        (fun t ↦ wishartMatrix a t.1 t.2.1 t.2.2) := by
  unfold wishartBaseLaw; rfl

/-- Definitional unfolding of `sizeBiasedAvgPureState`. -/
theorem sizeBiasedAvgPureState_eq (r m : ℕ) (a : Fin r → ℝ) :
    sizeBiasedAvgPureState r m a =
      matrixIntegral (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) m)
        (sizeBiasedPrior r m a) := by
  unfold sizeBiasedAvgPureState; rfl

theorem continuous_wishartMatrix {r : ℕ} (a : Fin r → ℝ) :
    Continuous (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
      wishartMatrix a t.1 t.2.1 t.2.2) := by
  have hU : Continuous (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
      (t.1 : Matrix (Fin r) (Fin r) ℂ)) := continuous_subtype_val.comp continuous_fst
  have hV : Continuous (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
      (t.2.1 : Matrix (Fin r) (Fin r) ℂ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hZ : Continuous (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦ t.2.2) :=
    continuous_snd.comp continuous_snd
  have hmul {X : Type} [TopologicalSpace X] {f g : X → Matrix (Fin r) (Fin r) ℂ}
      (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp hg))
  have hconj {X : Type} [TopologicalSpace X] {f : X → Matrix (Fin r) (Fin r) ℂ}
      (hf : Continuous f) : Continuous (fun x ↦ (f x)ᴴ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))
  exact hmul (hmul (hmul (hmul hU continuous_const) hZ) continuous_const) (hconj hV)

theorem measurable_wishartMatrix {r : ℕ} (a : Fin r → ℝ) :
    Measurable (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
      wishartMatrix a t.1 t.2.1 t.2.2) := by
  have hU : Measurable (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
      (t.1 : Matrix (Fin r) (Fin r) ℂ)) := measurable_subtype_coe.comp measurable_fst
  have hV : Measurable (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
      (t.2.1 : Matrix (Fin r) (Fin r) ℂ)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hZ : Measurable (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦ t.2.2) :=
    measurable_snd.comp measurable_snd
  have hmul {X : Type} [MeasurableSpace X] {f g : X → Matrix (Fin r) (Fin r) ℂ}
      (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x * g x) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))
  have hconj {X : Type} [MeasurableSpace X] {f : X → Matrix (Fin r) (Fin r) ℂ}
      (hf : Measurable f) : Measurable (fun x ↦ (f x)ᴴ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf))
  exact hmul (hmul (hmul (hmul hU measurable_const) hZ) measurable_const) (hconj hV)

private lemma schurPoly_aeval_cast {r m : ℕ} (a : Fin r → ℝ) (μ : m.Partition) :
    MvPolynomial.aeval (fun i ↦ (a i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) =
      ((MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) : ℝ) : ℂ) := by
  have hm :=
    TauCeti.map_schurPoly (σ := Fin r) (R := ℝ) (S := ℂ) (μ := μ) (algebraMap ℝ ℂ)
  rw [← hm, MvPolynomial.aeval_map_algebraMap]
  symm
  induction (TauCeti.schurPoly (Fin r) ℝ μ) using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]; rfl
  | add p q hp hq => simp only [map_add, Complex.ofReal_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Complex.ofReal_mul, MvPolynomial.aeval_X, hp]

private lemma trace_schurProj_ahalf {r m : ℕ} {Ahalf A W : Matrix (Fin r) (Fin r) ℂ}
    (hAsq : Ahalf * Ahalf = A) (μ : m.Partition) :
    (spechtDim μ : ℂ) * schurPolyEval (Ahalf * W * Ahalf) μ =
      (schurProj r m μ * tensorPowMatrix A m * tensorPowMatrix W m).trace := by
  rw [← trace_schurProj_mul_tensorPowMatrix, tensorPowMatrix_mul, tensorPowMatrix_mul]
  calc
    (schurProj r m μ *
        (tensorPowMatrix Ahalf m * tensorPowMatrix W m * tensorPowMatrix Ahalf m)).trace
      = (schurProj r m μ * tensorPowMatrix Ahalf m * tensorPowMatrix W m *
          tensorPowMatrix Ahalf m).trace := by simp only [Matrix.mul_assoc]
    _ = (tensorPowMatrix Ahalf m *
          (schurProj r m μ * tensorPowMatrix Ahalf m * tensorPowMatrix W m)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (tensorPowMatrix Ahalf m * schurProj r m μ * tensorPowMatrix Ahalf m *
          tensorPowMatrix W m).trace := by simp only [Matrix.mul_assoc]
    _ = (schurProj r m μ * tensorPowMatrix Ahalf m * tensorPowMatrix Ahalf m *
          tensorPowMatrix W m).trace := by rw [← schurProj_commute_tensorPowMatrix]
    _ = (schurProj r m μ * (tensorPowMatrix Ahalf m * tensorPowMatrix Ahalf m) *
          tensorPowMatrix W m).trace := by simp only [Matrix.mul_assoc]
    _ = (schurProj r m μ * tensorPowMatrix A m * tensorPowMatrix W m).trace := by
        rw [← tensorPowMatrix_mul, hAsq]

private lemma diagSqrt_mul_diagSqrt {r : ℕ} {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) =
    Matrix.diagonal (fun i ↦ (a i : ℂ)) := by
  ext i j
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i)]
  · rfl

private lemma diagSqrt_conjTranspose {r : ℕ} (a : Fin r → ℝ) :
    (Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)))ᴴ =
    Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma integrable_norm_sq_pow_ginibre {r m : ℕ} {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Integrable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
      (‖matrixVec (Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
        Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)))‖ ^ 2) ^ m)
      (complexGinibre r r) := by
  let Ahalf : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  let A : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (a i : ℂ))
  have hAsq : Ahalf * Ahalf = A := diagSqrt_mul_diagSqrt ha
  have hAherm : Ahalfᴴ = Ahalf := diagSqrt_conjTranspose a
  have hre_eq (Z : Matrix (Fin r) (Fin r) ℂ) :
      (‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m =
      (tensorPowMatrix A m * tensorPowMatrix (Z * A * Zᴴ) m).trace.re := by
    have hW_psd : (Ahalf * Z * Ahalf * (Ahalf * Z * Ahalf)ᴴ).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose _
    have hW_eq : Ahalf * Z * Ahalf * (Ahalf * Z * Ahalf)ᴴ = Ahalf * (Z * A * Zᴴ) * Ahalf := by
      simp only [Matrix.conjTranspose_mul, hAherm, Matrix.mul_assoc]
      have h1 : Ahalf * (Ahalf * (Zᴴ * Ahalf)) = A * (Zᴴ * Ahalf) := by
        rw [← Matrix.mul_assoc, hAsq]
      rw [h1]
    have htr_re : ((‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2 : ℝ) : ℂ) =
        (Ahalf * (Z * A * Zᴴ) * Ahalf).trace := by
      rw [norm_matrixVec_sq_eq_trace, hW_eq]
      have htr_nonneg := hW_psd.trace_nonneg
      rw [hW_eq] at htr_nonneg
      exact Complex.ext rfl (Complex.nonneg_iff.mp htr_nonneg).2
    have htr_pow : (tensorPowMatrix (Ahalf * (Z * A * Zᴴ) * Ahalf) m).trace =
        (tensorPowMatrix A m * tensorPowMatrix (Z * A * Zᴴ) m).trace := by
      rw [tensorPowMatrix_mul, tensorPowMatrix_mul, Matrix.trace_mul_cycle,
        ← tensorPowMatrix_mul, hAsq]
    rw [← htr_pow, tensorPowMatrix_trace, ← htr_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  change Integrable (fun Z ↦ (‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m) _
  simp_rw [hre_eq]
  refine Complex.reCLM.integrable_comp ?_
  simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
    (integrable_tensorPowMatrix_ginibre (m := m) (fun i ↦ (a i : ℂ)) g f).const_mul _

instance isProbabilityMeasure_wishartBaseLaw (r : ℕ) (a : Fin r → ℝ) :
    IsProbabilityMeasure (wishartBaseLaw r a) := by
  unfold wishartBaseLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_wishartMatrix a).aemeasurable).mpr
    inferInstance

theorem norm_matrixVec_sq_wishartMatrix {r : ℕ} (a : Fin r → ℝ)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    ‖matrixVec (wishartMatrix a U V Z)‖ ^ 2 =
      ‖matrixVec (Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
        Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)))‖ ^ 2 := by
  let X := Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
    Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  have hG : wishartMatrix a U V Z = (U : Matrix (Fin r) (Fin r) ℂ) * X * (V : Matrix _ _ ℂ)ᴴ := by
    simp [wishartMatrix, X, Matrix.mul_assoc]
  rw [norm_matrixVec_sq_eq_trace, norm_matrixVec_sq_eq_trace, hG]
  have hU' : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hV' : (V : Matrix (Fin r) (Fin r) ℂ)ᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have htr :
      ((U : Matrix (Fin r) (Fin r) ℂ) * X * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        ((U : Matrix (Fin r) (Fin r) ℂ) * X * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ)ᴴ).trace =
      (X * Xᴴ).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      ((U : Matrix (Fin r) (Fin r) ℂ) * X * (V : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          ((V : Matrix (Fin r) (Fin r) ℂ) * (Xᴴ * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ))).trace
        = ((U : Matrix (Fin r) (Fin r) ℂ) * X *
            ((V : Matrix (Fin r) (Fin r) ℂ)ᴴ * (V : Matrix (Fin r) (Fin r) ℂ)) *
            Xᴴ * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U : Matrix (Fin r) (Fin r) ℂ) * (X * Xᴴ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ).trace := by
          rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) * (X * Xᴴ)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (X * Xᴴ).trace := by rw [hU', Matrix.one_mul]
  rw [htr]

/-- Entrywise Frobenius norm square to the `m`-th power integrates under `wishartBaseLaw` to
`m! ∑_{μ ⊢ m} s_μ(a)^2`. -/
theorem integral_norm_sq_pow_wishartBaseLaw {r m : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∫ G, (‖matrixVec G‖ ^ 2) ^ m ∂wishartBaseLaw r a =
      (m.factorial : ℝ) * ∑ μ : m.Partition,
        (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 := by
  let Ahalf : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  let A : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (a i : ℂ))
  have hAsq : Ahalf * Ahalf = A := diagSqrt_mul_diagSqrt ha
  have hAherm : Ahalfᴴ = Ahalf := diagSqrt_conjTranspose a
  have hW_tr (Z : Matrix (Fin r) (Fin r) ℂ) :
      (((‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m : ℝ) : ℂ) =
      ∑ μ : m.Partition, (spechtDim μ : ℂ) *
        schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ := by
    have htr_re : ((‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2 : ℝ) : ℂ) =
        (Ahalf * Z * A * Zᴴ * Ahalf).trace := by
      have hW_psd : (Ahalf * Z * Ahalf * (Ahalf * Z * Ahalf)ᴴ).PosSemidef :=
        Matrix.posSemidef_self_mul_conjTranspose _
      have hW_eq : Ahalf * Z * Ahalf * (Ahalf * Z * Ahalf)ᴴ = Ahalf * Z * A * Zᴴ * Ahalf := by
        simp only [Matrix.conjTranspose_mul, hAherm, Matrix.mul_assoc]
        have h1 : Ahalf * (Ahalf * (Zᴴ * Ahalf)) = A * (Zᴴ * Ahalf) := by
          rw [← Matrix.mul_assoc, hAsq]
        rw [h1]
      rw [norm_matrixVec_sq_eq_trace, hW_eq]
      have htr_nonneg := hW_psd.trace_nonneg
      rw [hW_eq] at htr_nonneg
      exact Complex.ext rfl (Complex.nonneg_iff.mp htr_nonneg).2
    rw [Complex.ofReal_pow, htr_re]
    have hsum : ∑ μ : m.Partition, (spechtDim μ : ℂ) *
        schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ =
        (tensorPowMatrix (Ahalf * Z * A * Zᴴ * Ahalf) m).trace := by
      have hterm (μ : m.Partition) :
          (spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ =
          (schurProj r m μ * tensorPowMatrix (Ahalf * Z * A * Zᴴ * Ahalf) m).trace :=
        (trace_schurProj_mul_tensorPowMatrix _ μ).symm
      simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, sum_schurProj, Matrix.one_mul]
    rw [hsum, tensorPowMatrix_trace]
  -- Reduce the integral over `wishartBaseLaw r a` to `ginibreComplex r r`.
  have hcont_norm : Continuous (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m) :=
    ((continuous_norm.comp continuous_matrixVec).pow 2).pow m
  rw [wishartBaseLaw, integral_map (measurable_wishartMatrix a).aemeasurable
    hcont_norm.aestronglyMeasurable]
  simp_rw [norm_matrixVec_sq_wishartMatrix]
  have hconst_prod :
      ∫ t : Matrix.unitaryGroup (Fin r) ℂ ×
          (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ),
        (‖matrixVec (Ahalf * t.2.2 * Ahalf)‖ ^ 2) ^ m
      ∂((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
        ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          (complexGinibre r r))) =
      ∫ Z, (‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m ∂complexGinibre r r := by
    have hint_Z : Integrable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
        (‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m)
        (complexGinibre r r) :=
      integrable_norm_sq_pow_ginibre ha
    have hint2 : Integrable (fun p : Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ ↦
        (‖matrixVec (Ahalf * p.2 * Ahalf)‖ ^ 2) ^ m)
        ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          (complexGinibre r r)) :=
      hint_Z.comp_snd (μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ))
    have hint3 : Integrable (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
          (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
        (‖matrixVec (Ahalf * t.2.2 * Ahalf)‖ ^ 2) ^ m)
        ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
            (complexGinibre r r))) :=
      hint2.comp_snd (μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ))
    rw [MeasureTheory.integral_prod _ hint3]
    dsimp only
    rw [MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_prod _ hint2]
    dsimp only
    rw [MeasureTheory.integral_const, probReal_univ, one_smul]
  rw [hconst_prod]
  -- Cast to `ℂ`, expand via `hW_tr`, and apply `wishart_schur_moment`!
  have hcast_eq :
      ((∫ Z, (‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m
          ∂complexGinibre r r : ℝ) : ℂ) =
      ((m.factorial : ℝ) * ∑ μ : m.Partition,
        (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 : ℝ) := by
    have hre_int :
        ((∫ Z, (‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m
            ∂complexGinibre r r : ℝ) : ℂ) =
        ∫ Z, (((‖matrixVec (Ahalf * Z * Ahalf)‖ ^ 2) ^ m : ℝ) : ℂ)
          ∂complexGinibre r r :=
      (Complex.ofRealCLM.integral_comp_comm (integrable_norm_sq_pow_ginibre ha)).symm
    rw [hre_int]
    simp_rw [hW_tr]
    have hint_term (μ : m.Partition) :
        Integrable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
          (spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ)
          (complexGinibre r r) := by
      have hrew (Z : Matrix (Fin r) (Fin r) ℂ) :
          (spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ =
          (schurProj r m μ * tensorPowMatrix A m * tensorPowMatrix (Z * A * Zᴴ) m).trace := by
        have hassoc : Ahalf * Z * A * Zᴴ * Ahalf = Ahalf * (Z * A * Zᴴ) * Ahalf := by
          simp [Matrix.mul_assoc]
        rw [hassoc]
        exact trace_schurProj_ahalf hAsq μ
      simp_rw [hrew, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
        (integrable_tensorPowMatrix_ginibre (m := m) (fun i ↦ (a i : ℂ)) g f).const_mul _
    rw [integral_finsetSum _ fun μ _ ↦ hint_term μ]
    have heval_term (μ : m.Partition) :
        ∫ Z, (spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ
          ∂complexGinibre r r =
        (m.factorial : ℂ) *
          ((MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) : ℝ) : ℂ) ^ 2 := by
      rw [integral_const_mul, wishart_schur_moment a a ha μ, schurPoly_aeval_cast a μ]
      have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
      field_simp [hf]
    simp_rw [heval_term, ← Finset.mul_sum]
    push_cast; rfl
  exact_mod_cast hcast_eq

theorem sum_schurPoly_sq_pos {r m : ℕ} {a : Fin r → ℝ} (hsum : ∑ i, a i = 1) :
    0 < ∑ μ : m.Partition, (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 := by
  have hnonneg : ∀ μ : m.Partition,
      0 ≤ (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ)) ^ 2 :=
    fun μ ↦ sq_nonneg _
  have hex : ∃ μ : m.Partition, MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := sum_spechtDim_mul_schurPoly r m (fun i ↦ (a i : ℂ))
    have hsumC : (∑ i : Fin r, (a i : ℂ)) = 1 := by exact_mod_cast hsum
    rw [hsumC, one_pow] at h1
    have h0 : ∑ μ : m.Partition, (spechtDim μ : ℂ) *
        MvPolynomial.aeval (fun i ↦ (a i : ℂ)) (TauCeti.schurPoly (Fin r) ℂ μ) = 0 := by
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [schurPoly_aeval_cast a μ, hall μ, Complex.ofReal_zero, mul_zero]
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨μ, hμ⟩ := hex
  exact Finset.sum_pos' (fun ν _ ↦ hnonneg ν) ⟨μ, Finset.mem_univ μ, sq_pos_of_ne_zero hμ⟩

theorem integrable_norm_sq_pow_wishartBaseLaw {r m : ℕ} {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Integrable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m)
      (wishartBaseLaw r a) := by
  have hcont_norm : Continuous (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (‖matrixVec G‖ ^ 2) ^ m) :=
    ((continuous_norm.comp continuous_matrixVec).pow 2).pow m
  rw [wishartBaseLaw, integrable_map_measure hcont_norm.aestronglyMeasurable
    (measurable_wishartMatrix a).aemeasurable]
  have hint_Z := integrable_norm_sq_pow_ginibre (m := m) ha
  have hint2 := hint_Z.comp_snd (μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ))
  have hint3 := hint2.comp_snd (μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ))
  refine hint3.congr (.of_forall fun t ↦ ?_)
  exact (congrArg (· ^ m) (norm_matrixVec_sq_wishartMatrix a t.1 t.2.1 t.2.2)).symm

/-- The `m`-th radial size-biased prior `Π_a^{(m)}` is a probability measure whenever `a ≥ 0`
sums to `1`. -/
theorem isProbabilityMeasure_sizeBiasedPrior {r m : ℕ} {a : Fin r → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    IsProbabilityMeasure (sizeBiasedPrior r m a) := by
  constructor
  unfold sizeBiasedPrior
  set c := ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂wishartBaseLaw r a
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [integral_norm_sq_pow_wishartBaseLaw a ha]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (sum_schurPoly_sq_pos hsum)
  have hmeas : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦
      ENNReal.ofReal (((‖matrixVec G‖ ^ 2) ^ m) / c)) :=
    ((((continuous_norm.comp continuous_matrixVec).pow 2).pow m).div_const c
      |>.measurable).ennreal_ofReal
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := (integrable_norm_sq_pow_wishartBaseLaw (m := m) ha).div_const c
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun G ↦ by positivity),
    integral_div, div_self (ne_of_gt hc_pos), ENNReal.ofReal_one]

/-- Under `wishartBaseLaw r a` (and hence `sizeBiasedPrior r m a`), `G ≠ 0` almost surely. -/
theorem ae_ne_zero_wishartBaseLaw {r : ℕ} {a : Fin r → ℝ}
    (hsum : ∑ i, a i = 1) :
    ∀ᵐ G ∂wishartBaseLaw r a, G ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, 0 < a i₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin r, a i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  -- Show `{G | G = 0}` has measure 0 because `(D^{1/2} Z D^{1/2})_{i₀, i₀} = a i₀ * Z_{i₀, i₀}`
  -- has atomless real part under `ginibreComplex r r`.
  rw [ae_iff]
  simp only [not_not]
  change (wishartBaseLaw r a) {0} = 0
  rw [wishartBaseLaw,
    Measure.map_apply (measurable_wishartMatrix a) (measurableSet_singleton 0)]
  have hsub :
      (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
          (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
        wishartMatrix a t.1 t.2.1 t.2.2) ⁻¹' {0} ⊆
      Set.univ ×ˢ (Set.univ ×ˢ {Z : Matrix (Fin r) (Fin r) ℂ | (Z i₀ i₀).re = 0}) := by
    intro t ht
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht
    refine ⟨trivial, trivial, ?_⟩
    have hnorm := norm_matrixVec_sq_wishartMatrix a t.1 t.2.1 t.2.2
    rw [ht, matrixVec_zero, norm_zero, zero_pow two_ne_zero] at hnorm
    have hmat0 : Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * t.2.2 *
        Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) = 0 := by
      have : ‖matrixVec (Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * t.2.2 *
          Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)))‖ = 0 := by
        nlinarith [norm_nonneg (matrixVec (Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) *
          t.2.2 * Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))))]
      exact (matrixVec_eq_zero_iff _).mp (norm_eq_zero.mp this)
    have hent := congrFun (congrFun hmat0 i₀) i₀
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply] at hent
    have hmul : (a i₀ : ℂ) * t.2.2 i₀ i₀ = 0 := by
      have hsq : (Real.sqrt (a i₀) : ℂ) * (Real.sqrt (a i₀) : ℂ) = (a i₀ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hi₀.le]
      calc (a i₀ : ℂ) * t.2.2 i₀ i₀
          = (Real.sqrt (a i₀) : ℂ) * t.2.2 i₀ i₀ * (Real.sqrt (a i₀) : ℂ) := by
              rw [mul_right_comm, hsq]
        _ = 0 := hent
    have hZ0 : t.2.2 i₀ i₀ = 0 := (mul_eq_zero.mp hmul).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hi₀))
    simp [hZ0]
  have hzero_Z : complexGinibre r r
      {Z : Matrix (Fin r) (Fin r) ℂ | (Z i₀ i₀).re = 0} = 0 := by
    have hgauss :
        (complexGinibre r r).map (fun Z ↦ (Z i₀ i₀).re) =
          gaussianReal 0 (1 / 2 : ℝ≥0) :=
      map_re_apply_complexGinibre r r i₀ i₀
    have hne0 : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
    have hsingle : (gaussianReal 0 (1 / 2 : ℝ≥0)) {0} = 0 := by
      have : NullSingletonClass (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal hne0
      exact measure_singleton 0
    have hmeas0 : Measurable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦ (Z i₀ i₀).re) :=
      (Complex.continuous_re.comp ((continuous_apply i₀).comp (continuous_apply i₀))).measurable
    have hpre : {Z : Matrix (Fin r) (Fin r) ℂ | (Z i₀ i₀).re = 0} =
        (fun Z : Matrix (Fin r) (Fin r) ℂ ↦ (Z i₀ i₀).re) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply hmeas0 (measurableSet_singleton 0), hgauss, hsingle]
  refine le_antisymm ?_ bot_le
  calc
    ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
      ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
        (complexGinibre r r)))
      ((fun t ↦ wishartMatrix a t.1 t.2.1 t.2.2) ⁻¹' {0})
      ≤ ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
            (complexGinibre r r)))
          (Set.univ ×ˢ (Set.univ ×ˢ {Z : Matrix (Fin r) (Fin r) ℂ | (Z i₀ i₀).re = 0})) :=
        measure_mono hsub
    _ = 0 := by simp [Measure.prod_prod, hzero_Z]

theorem ae_ne_zero_sizeBiasedPrior {r m : ℕ} {a : Fin r → ℝ}
    (hsum : ∑ i, a i = 1) :
    ∀ᵐ G ∂sizeBiasedPrior r m a, G ≠ 0 :=
  withDensity_absolutelyContinuous _ _ (ae_ne_zero_wishartBaseLaw hsum)

/-- Phase invariance of `wishartBaseLaw r a` and `sizeBiasedPrior r m a` under `G ↦ c • G` for
unit-modulus `c ∈ ℂ` (`‖c‖ = 1`). -/
theorem wishartBaseLaw_map_phase {r : ℕ} (a : Fin r → ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    (wishartBaseLaw r a).map (fun G ↦ c • G) = wishartBaseLaw r a := by
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
  let cU : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨c • (1 : Matrix (Fin r) (Fin r) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_mul,
        Matrix.one_mul, one_smul]⟩
  have hsmul_cont : Continuous (fun G : Matrix (Fin r) (Fin r) ℂ ↦ c • G) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  unfold wishartBaseLaw
  rw [Measure.map_map hsmul_cont.measurable (measurable_wishartMatrix a)]
  have hcomp :
      ((fun G ↦ c • G) ∘ fun t : Matrix.unitaryGroup (Fin r) ℂ ×
          (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
        wishartMatrix a t.1 t.2.1 t.2.2) =
      (fun t ↦ wishartMatrix a t.1 t.2.1 t.2.2) ∘ (fun t ↦ (cU * t.1, t.2)) := by
    ext t i j
    simp [wishartMatrix, cU, Matrix.mul_assoc]
  have hshift_meas : Measurable (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦ (cU * t.1, t.2)) :=
    ((measurable_const_mul cU).comp measurable_fst).prodMk measurable_snd
  rw [hcomp, ← Measure.map_map (measurable_wishartMatrix a) hshift_meas]
  congr 1
  have hprod :
      ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
        ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          (complexGinibre r r))).map (fun t ↦ (cU * t.1, t.2)) =
      ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).map (cU * ·)).prod
        (((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          (complexGinibre r r)).map id) :=
    (Measure.map_prod_map _ _ (measurable_const_mul cU) measurable_id).symm
  rw [hprod, Measure.map_id, (measurePreserving_mul_left _ cU).map_eq]

theorem sizeBiasedPrior_map_phase {r m : ℕ} (a : Fin r → ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    (sizeBiasedPrior r m a).map (fun G ↦ c • G) = sizeBiasedPrior r m a := by
  let f : Matrix (Fin r) (Fin r) ℂ ≃ᵐ Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun G ↦ c • G
      invFun := fun G ↦ c⁻¹ • G
      left_inv := fun G ↦ by
        have hc0 : c ≠ 0 := by intro h; simp [h] at hc
        dsimp only
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      right_inv := fun G ↦ by
        have hc0 : c ≠ 0 := by intro h; simp [h] at hc
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
      measurable_toFun := by
        change Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ c • G)
        exact (continuous_const_smul c).measurable
      measurable_invFun := by
        change Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ c⁻¹ • G)
        exact (continuous_const_smul c⁻¹).measurable }
  have hpres : (wishartBaseLaw r a).map f = wishartBaseLaw r a := wishartBaseLaw_map_phase a hc
  ext s hs
  unfold sizeBiasedPrior
  change (Measure.map f _) s = _
  rw [Measure.map_apply f.measurable hs, withDensity_apply _ (f.measurable hs),
    withDensity_apply _ hs]
  have hnorm_inv (G : Matrix (Fin r) (Fin r) ℂ) : ‖matrixVec (f G)‖ = ‖matrixVec G‖ := by
    simp [f, matrixVec_smul, norm_smul, hc]
  have hrhs := setLIntegral_map (μ := wishartBaseLaw r a) (g := f)
    (f := fun G ↦ ENNReal.ofReal
      (((‖matrixVec G‖ ^ 2) ^ m) / ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂wishartBaseLaw r a))
    hs (by
      exact ((((continuous_norm.comp continuous_matrixVec).pow 2).pow m).div_const _
        |>.measurable).ennreal_ofReal)
    f.measurable
  rw [hpres] at hrhs
  rw [hrhs]
  refine setLIntegral_congr_fun (f.measurable hs) fun G _ ↦ ?_
  simp [hnorm_inv G]

/-- Entrywise conjugation `V ↦ V.map star` preserves the Haar probability measure on `U(r)`. -/
private theorem haarProb_unitaryGroup_map_conj (r : ℕ) :
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).map
      (fun V : Matrix.unitaryGroup (Fin r) ℂ ↦
        (⟨(V : Matrix (Fin r) (Fin r) ℂ).map star, by
          have hV := Matrix.mem_unitaryGroup_iff'.mp V.2
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
          ext i j
          have h := congrFun (congrFun hV i) j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
            Matrix.star_eq_conjTranspose, Matrix.one_apply] at h ⊢
          have hc := congrArg star h
          simpa [map_sum, map_mul, star_star] using hc⟩ : Matrix.unitaryGroup (Fin r) ℂ)) =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ) := by
  let φ : Matrix.unitaryGroup (Fin r) ℂ → Matrix.unitaryGroup (Fin r) ℂ :=
    fun V ↦ ⟨(V : Matrix (Fin r) (Fin r) ℂ).map star, by
      have hV := Matrix.mem_unitaryGroup_iff'.mp V.2
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext i j
      have h := congrFun (congrFun hV i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.star_eq_conjTranspose, Matrix.one_apply] at h ⊢
      have hc := congrArg star h
      simpa [map_sum, map_mul, star_star] using hc⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_conj.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have hφ_mul (U V : Matrix.unitaryGroup (Fin r) ℂ) : φ (U * V) = φ U * φ V := by
    ext i j
    simp [φ, Matrix.mul_apply, map_sum, map_mul]
  have hφ_inv (U : Matrix.unitaryGroup (Fin r) ℂ) : φ (φ U) = U := by
    ext i j; simp [φ]
  have hleft : Measure.IsMulLeftInvariant
      ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).map φ) := by
    constructor
    intro g
    rw [Measure.map_map (measurable_const_mul g) hφ_cont.measurable]
    have hcomp : (fun x ↦ g * x) ∘ φ = φ ∘ (fun x ↦ φ g * x) := by
      ext x i j
      simp [hφ_mul, hφ_inv]
    rw [hcomp, ← Measure.map_map hφ_cont.measurable (measurable_const_mul (φ g)),
      (measurePreserving_mul_left _ (φ g)).map_eq]
  have hprob : IsProbabilityMeasure
      ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_cont.measurable.aemeasurable).mpr inferInstance
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq
    ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).map φ)
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ))
    (by simp)

/-- **Proposition 3.7, Part 1 (`prop:schur-bayes`, `eq:schur-bayes-decomp`)**:
in `(Fin m → Fin r) × (Fin m → Fin r)` coordinates, the `m`-copy prior-averaged state
`Ψ̄_a^{(m)}` decomposes over common Schur blocks `Ω_μ` with weights `P_a^{(m)}(μ)`. -/
theorem schur_bayes_decomposition {r m : ℕ} {a : Fin r → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    (sizeBiasedAvgPureState r m a).submatrix
      (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm =
    ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.card ≤ r),
      (schurLaw r m a μ : ℂ) • omegaBlock r m μ := by
  classical
  let Ahalf : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  let A : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (a i : ℂ))
  have hAsq : Ahalf * Ahalf = A := diagSqrt_mul_diagSqrt ha
  have hAherm : Ahalfᴴ = Ahalf := diagSqrt_conjTranspose a
  set Znorm : ℝ := ∫ H, (‖matrixVec H‖ ^ 2) ^ m ∂wishartBaseLaw r a
  have hZnorm_eq : Znorm = (m.factorial : ℝ) * ∑ ν : m.Partition,
      (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ ν)) ^ 2 :=
    integral_norm_sq_pow_wishartBaseLaw a ha
  have hZnorm_pos : 0 < Znorm := by
    rw [hZnorm_eq]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (sum_schurPoly_sq_pos hsum)
  -- For any `G`, `(‖matrixVec G‖^2)^m • (pureState (normalizedVec G))^{⊗m} = (pureState (matrixVec
  -- G))^{⊗m}`
  -- whenever `G ≠ 0`!
  have hcancel (G : Matrix (Fin r) (Fin r) ℂ) (hG : G ≠ 0) :
      ((((‖matrixVec G‖ ^ 2) ^ m : ℝ) : ℂ)) • tensorPowMatrix (pureState (normalizedVec G)) m =
      tensorPowMatrix (pureState (matrixVec G)) m := by
    have hne : (‖matrixVec G‖ ^ 2 : ℂ) ≠ 0 := by
      have : 0 < ‖matrixVec G‖ := norm_pos_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG)
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt this))
    rw [pureState_normalizedVec_eq_smul, tensorPowMatrix_smul, smul_smul]
    have hpow : (((‖matrixVec G‖ ^ 2) ^ m : ℝ) : ℂ) *
        ((((‖matrixVec G‖ ^ 2)⁻¹ : ℝ) : ℂ) ^ m) = 1 := by
      push_cast
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    rw [hpow, one_smul]
  -- Evaluate entry `(p, q)` using `integral_withDensity_eq_integral_toReal_smul` + Fubini +
  -- `lem:twirl` + `lem:wishart-schur`!
  ext p q
  simp only [Matrix.submatrix_apply, sizeBiasedAvgPureState, matrixIntegral_apply]
  let f_idx := (piProdEquiv m (Fin r) (Fin r)).symm p
  let g_idx := (piProdEquiv m (Fin r) (Fin r)).symm q
  have hmeas_dens : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦
      ENNReal.ofReal (((‖matrixVec G‖ ^ 2) ^ m) / Znorm)) :=
    ((((continuous_norm.comp continuous_matrixVec).pow 2).pow m).div_const Znorm
      |>.measurable).ennreal_ofReal
  rw [sizeBiasedPrior, integral_withDensity_eq_integral_toReal_smul hmeas_dens
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr_ae :
      (fun G : Matrix (Fin r) (Fin r) ℂ ↦
        (ENNReal.ofReal (((‖matrixVec G‖ ^ 2) ^ m) / Znorm)).toReal •
          tensorPowMatrix (pureState (normalizedVec G)) m f_idx g_idx) =ᵐ[wishartBaseLaw r a]
      fun G ↦ (Znorm⁻¹ : ℂ) * tensorPowMatrix (pureState (matrixVec G)) m f_idx g_idx := by
    filter_upwards [ae_ne_zero_wishartBaseLaw hsum] with G hG
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have hc := congrFun (congrFun (hcancel G hG) f_idx) g_idx
    simp only [Matrix.smul_apply, smul_eq_mul] at hc
    push_cast at hc ⊢
    rw [div_eq_inv_mul, mul_assoc, hc]
  rw [integral_congr_ae hcongr_ae, integral_const_mul]
  -- Pull back along `wishartBaseLaw r a` to `(U, V, Z)`.
  have hcont_pure : Continuous (fun G : Matrix (Fin r) (Fin r) ℂ ↦
      tensorPowMatrix (pureState (matrixVec G)) m f_idx g_idx) := by
    simp only [tensorPowMatrix_apply, pureState_apply]
    refine continuous_finsetProd _ fun t _ ↦ Continuous.mul ?_ ?_
    · exact (PiLp.continuous_apply 2 (fun _ : Fin r × Fin r ↦ ℂ) (f_idx t)).comp
        continuous_matrixVec
    · exact Complex.continuous_conj.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin r × Fin r ↦ ℂ) (g_idx t)).comp
          continuous_matrixVec)
  rw [wishartBaseLaw, integral_map (measurable_wishartMatrix a).aemeasurable
    hcont_pure.aestronglyMeasurable]
  -- Equivariance: `vec(U X Vᴴ) = (U ⊗ₖ V.map star) vec(X)` turns the `(U, V)` integral into
  -- `lem:twirl`!
  let ν := TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)
  let γ := complexGinibre r r
  let Xmat : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ := fun Z ↦ Ahalf * Z * Ahalf
  let φV : Matrix.unitaryGroup (Fin r) ℂ → Matrix.unitaryGroup (Fin r) ℂ :=
    fun V ↦ ⟨(V : Matrix (Fin r) (Fin r) ℂ).map star, by
      have hV := Matrix.mem_unitaryGroup_iff'.mp V.2
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext i j
      have h := congrFun (congrFun hV i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.star_eq_conjTranspose, Matrix.one_apply] at h ⊢
      have hc := congrArg star h
      simpa [map_sum, map_mul, star_star] using hc⟩
  let twirlIntegrand :
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) →
      Matrix (Fin r) (Fin r) ℂ → ℂ :=
    fun pUV Z ↦
      ((tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
          tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m) *
        ((tensorPowMatrix (pureState (matrixVec (Xmat Z))) m).submatrix
          (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm) *
        (tensorPowMatrix (pUV.1 : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ
          tensorPowMatrix (pUV.2 : Matrix (Fin r) (Fin r) ℂ) m)ᴴ) p q
  have hconj_val (U V : Matrix.unitaryGroup (Fin r) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
      tensorPowMatrix (pureState (matrixVec (wishartMatrix a U V Z))) m f_idx g_idx =
      twirlIntegrand (U, φV V) Z := by
    have hG : wishartMatrix a U V Z = (U : Matrix (Fin r) (Fin r) ℂ) * Xmat Z *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      simp [wishartMatrix, Xmat, Ahalf, Matrix.mul_assoc]
    rw [hG]
    let Vbar : Matrix (Fin r) (Fin r) ℂ := (V : Matrix (Fin r) (Fin r) ℂ).map star
    have hvec : matrixVec ((U : Matrix (Fin r) (Fin r) ℂ) * Xmat Z *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ) =
        WithLp.toLp 2 (((U : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Vbar) *ᵥ (matrixVec (Xmat Z)).ofLp) :=
      matrixVec_mul_conjTranspose _ _ _
    have hps :
        pureState (matrixVec ((U : Matrix (Fin r) (Fin r) ℂ) * Xmat Z *
          (V : Matrix (Fin r) (Fin r) ℂ)ᴴ)) =
        ((U : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Vbar) * pureState (matrixVec (Xmat Z)) *
          ((U : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Vbar)ᴴ := by
      ext x y
      simp only [hvec, pureState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ ↦ Finset.sum_congr rfl fun a2 _ ↦ by ring
    rw [hps, tensorPowMatrix_mul, tensorPowMatrix_mul]
    -- Reindex `(Fin m → Fin r × Fin r)` to `(Fin m → Fin r) × (Fin m → Fin r)`!
    have hsub_mul (A₁ A₂ A₃ : Matrix (Fin m → Fin r × Fin r) (Fin m → Fin r × Fin r) ℂ) :
        (A₁ * A₂ * A₃) f_idx g_idx =
        (A₁.submatrix (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm *
          A₂.submatrix (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm *
          A₃.submatrix (piProdEquiv m (Fin r) (Fin r)).symm
            (piProdEquiv m (Fin r) (Fin r)).symm) p q := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, f_idx, g_idx]
      rw [← Equiv.sum_comp (piProdEquiv m (Fin r) (Fin r)).symm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Equiv.sum_comp (piProdEquiv m (Fin r) (Fin r)).symm]
    rw [hsub_mul]
    have hsub_kron :
        (tensorPowMatrix ((U : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Vbar) m).submatrix
          (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm =
        tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ tensorPowMatrix Vbar m := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.submatrix_apply, tensorPowMatrix_apply, Matrix.kroneckerMap_apply,
        piProdEquiv_symm_apply, Finset.prod_mul_distrib]
    have hsub_kron_conj :
        (tensorPowMatrix ((U : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Vbar)ᴴ m).submatrix
          (piProdEquiv m (Fin r) (Fin r)).symm (piProdEquiv m (Fin r) (Fin r)).symm =
        (tensorPowMatrix (U : Matrix (Fin r) (Fin r) ℂ) m ⊗ₖ tensorPowMatrix Vbar m)ᴴ := by
      rw [← tensorPowMatrix_conjTranspose, ← hsub_kron]
      ext x y; rfl
    rw [hsub_kron, hsub_kron_conj]
  -- Change of variables `(U, (V, Z)) ↦ ((U, V.map star), Z)` has law `(ν.prod ν).prod γ`!
  let reorg : Matrix.unitaryGroup (Fin r) ℂ ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) →
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) ×
        Matrix (Fin r) (Fin r) ℂ :=
    fun t ↦ ((t.1, φV t.2.1), t.2.2)
  have hφV_meas : Measurable φV := by
    refine Continuous.measurable (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_conj.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have hreorg_meas : Measurable reorg :=
    (measurable_fst.prodMk (hφV_meas.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hreorg_law : (ν.prod (ν.prod γ)).map reorg = (ν.prod ν).prod γ := by
    have hmap_φV : (ν.prod γ).map (Prod.map φV id) = ν.prod γ := by
      rw [← Measure.map_prod_map _ _ hφV_meas measurable_id,
        haarProb_unitaryGroup_map_conj r, Measure.map_id]
    have hstep_meas : Measurable (Prod.map (id : Matrix.unitaryGroup (Fin r) ℂ → _)
        (Prod.map φV (id : Matrix (Fin r) (Fin r) ℂ → _))) :=
      measurable_id.prodMap (hφV_meas.prodMap measurable_id)
    have hreorg_comp :
        reorg = (MeasurableEquiv.prodAssoc.symm : _ → _) ∘
          Prod.map id (Prod.map φV id) := rfl
    rw [hreorg_comp, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hstep_meas]
    have h1 : (ν.prod (ν.prod γ)).map (Prod.map id (Prod.map φV id)) = ν.prod (ν.prod γ) := by
      rw [← Measure.map_prod_map _ _ measurable_id (hφV_meas.prodMap measurable_id),
        Measure.map_id, hmap_φV]
    rw [h1]
    exact (measurePreserving_prodAssoc ν ν γ).symm.map_eq
  have htwirl_meas : Measurable (fun s : (Matrix.unitaryGroup (Fin r) ℂ ×
      Matrix.unitaryGroup (Fin r) ℂ) × Matrix (Fin r) (Fin r) ℂ ↦
      twirlIntegrand s.1 s.2) := by
    have hφV_inv (V : Matrix.unitaryGroup (Fin r) ℂ) : φV (φV V) = V := by
      ext i j; simp [φV]
    let invReorg : (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) ×
        Matrix (Fin r) (Fin r) ℂ →
        Matrix.unitaryGroup (Fin r) ℂ ×
          (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :=
      fun s ↦ (s.1.1, (φV s.1.2, s.2))
    have hinv_meas : Measurable invReorg :=
      (measurable_fst.comp measurable_fst).prodMk
        ((hφV_meas.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hfun_eq :
        (fun s ↦ twirlIntegrand s.1 s.2) =
        (fun G ↦ tensorPowMatrix (pureState (matrixVec G)) m f_idx g_idx) ∘
          (fun t ↦ wishartMatrix a t.1 t.2.1 t.2.2) ∘ invReorg := by
      ext s
      simp only [Function.comp_apply, invReorg, hconj_val, hφV_inv]
    rw [hfun_eq]
    exact hcont_pure.measurable.comp ((measurable_wishartMatrix a).comp hinv_meas)
  have hint_prod : Integrable (fun s : (Matrix.unitaryGroup (Fin r) ℂ ×
      Matrix.unitaryGroup (Fin r) ℂ) × Matrix (Fin r) (Fin r) ℂ ↦
      twirlIntegrand s.1 s.2) ((ν.prod ν).prod γ) := by
    -- Bounded by `(‖matrixVec (Xmat s.2)‖^2)^m`, which is integrable under `γ`!
    have hbd (s : (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin r) ℂ) ×
        Matrix (Fin r) (Fin r) ℂ) :
        ‖twirlIntegrand s.1 s.2‖ ≤ (‖matrixVec (Xmat s.2)‖ ^ 2) ^ m := by
      have hφV_inv (V : Matrix.unitaryGroup (Fin r) ℂ) : φV (φV V) = V := by ext i j; simp [φV]
      have heq : twirlIntegrand s.1 s.2 =
          tensorPowMatrix (pureState (matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2))) m
            f_idx g_idx := by
        rw [hconj_val, hφV_inv]
      rw [heq, tensorPowMatrix_apply, norm_prod]
      have hterm (t : Fin m) :
          ‖pureState (matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)) (f_idx t) (g_idx t)‖ ≤
          ‖matrixVec (Xmat s.2)‖ ^ 2 := by
        rw [pureState_apply, norm_mul, norm_star]
        have h1 : ‖(matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)).ofLp (f_idx t)‖ ≤
            ‖matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)‖ :=
          PiLp.norm_apply_le _ (f_idx t)
        have h2 : ‖(matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)).ofLp (g_idx t)‖ ≤
            ‖matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)‖ :=
          PiLp.norm_apply_le _ (g_idx t)
        have hsq := norm_matrixVec_sq_wishartMatrix a s.1.1 (φV s.1.2) s.2
        calc
          ‖(matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)).ofLp (f_idx t)‖ *
              ‖(matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)).ofLp (g_idx t)‖
            ≤ ‖matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)‖ *
              ‖matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)‖ :=
              mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
          _ = ‖matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)‖ ^ 2 := (sq _).symm
          _ = ‖matrixVec (Xmat s.2)‖ ^ 2 := hsq
      calc
        ∏ t : Fin m,
            ‖pureState (matrixVec (wishartMatrix a s.1.1 (φV s.1.2) s.2)) (f_idx t) (g_idx t)‖
          ≤ ∏ _t : Fin m, ‖matrixVec (Xmat s.2)‖ ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun t _ ↦ hterm t)
        _ = (‖matrixVec (Xmat s.2)‖ ^ 2) ^ m := by simp
    have hint_dom : Integrable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
        (‖matrixVec (Xmat Z)‖ ^ 2) ^ m) γ :=
      integrable_norm_sq_pow_ginibre ha
    exact (hint_dom.comp_snd (μ :=
      ν.prod ν)).mono' htwirl_meas.aestronglyMeasurable (.of_forall hbd)
  have hrewrite :
      (∫ t, tensorPowMatrix (pureState (matrixVec (wishartMatrix a t.1 t.2.1 t.2.2))) m f_idx g_idx
        ∂(ν.prod (ν.prod γ))) =
      ∫ Z, (∫ pUV, twirlIntegrand pUV Z ∂(ν.prod ν)) ∂γ := by
    have h1 :
        (∫ t, tensorPowMatrix (pureState (matrixVec (wishartMatrix a t.1 t.2.1 t.2.2))) m
          f_idx g_idx ∂(ν.prod (ν.prod γ))) =
        ∫ s, twirlIntegrand s.1 s.2 ∂((ν.prod ν).prod γ) := by
      rw [← hreorg_law, integral_map hreorg_meas.aemeasurable
        htwirl_meas.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      exact hconj_val t.1 t.2.1 t.2.2
    rw [h1, integral_prod_symm _ hint_prod]
  rw [hrewrite]
  -- Evaluate inner integral via `explicit_local_unitary_twirl`!
  have hinner (Z : Matrix (Fin r) (Fin r) ℂ) :
      ∫ pUV, twirlIntegrand pUV Z ∂(ν.prod ν) =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.card ≤ r),
        ((spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ) *
          omegaBlock r m μ p q := by
    have htw := congrFun (congrFun (explicit_local_unitary_twirl (m := m) (matrixVec (Xmat Z))) p) q
    simp only [matrixIntegral_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at htw
    change ∫ pUV, twirlIntegrand pUV Z ∂(ν.prod ν) = _
    rw [htw]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 2
    have hred : partialTraceRight (pureState (matrixVec (Xmat Z))) =
      Ahalf * Z * A * Zᴴ * Ahalf := by
      rw [partialTraceRight_pureState_matrixVec]
      simp only [Xmat, Matrix.conjTranspose_mul, hAherm, Matrix.mul_assoc]
      have h1 : Ahalf * (Ahalf * (Zᴴ * Ahalf)) = A * (Zᴴ * Ahalf) := by
        rw [← Matrix.mul_assoc, hAsq]
      rw [h1]
    have hW_herm : (partialTraceRight (pureState (matrixVec (Xmat Z)))).IsHermitian :=
      (posSemidef_partialTraceRight (posSemidef_pureState _)).isHermitian
    have hpe := schurPolyEval_of_isHermitian (m := m) hW_herm μ
    rw [← hpe, hred]
  simp_rw [hinner]
  have hint_Zterm (μ : m.Partition) :
      Integrable (fun Z : Matrix (Fin r) (Fin r) ℂ ↦
        ((spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ) *
          omegaBlock r m μ p q) γ := by
    refine Integrable.mul_const ?_ _
    have hrew (Z : Matrix (Fin r) (Fin r) ℂ) :
        (spechtDim μ : ℂ) * schurPolyEval (Ahalf * Z * A * Zᴴ * Ahalf) μ =
        (schurProj r m μ * tensorPowMatrix A m * tensorPowMatrix (Z * A * Zᴴ) m).trace := by
      have hassoc : Ahalf * Z * A * Zᴴ * Ahalf = Ahalf * (Z * A * Zᴴ) * Ahalf := by
        simp [Matrix.mul_assoc]
      rw [hassoc]
      exact trace_schurProj_ahalf hAsq μ
    simp_rw [hrew, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
      (integrable_tensorPowMatrix_ginibre (m := m) (fun i ↦ (a i : ℂ)) g f).const_mul _
  rw [integral_finsetSum _ fun μ _ ↦ hint_Zterm μ, Finset.mul_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, wishart_schur_moment a a ha μ,
    schurPoly_aeval_cast a μ]
  unfold schurLaw
  rw [hZnorm_eq]
  have hf : (spechtDim μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (spechtDim_pos μ))
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsum_ne : (∑ ν : m.Partition,
      (MvPolynomial.aeval a (TauCeti.schurPoly (Fin r) ℝ ν)) ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (sum_schurPoly_sq_pos (m := m) hsum)
  push_cast
  field_simp [hf, hm, hsum_ne]

/-- **Proposition 3.7, Part 2 (`prop:schur-bayes`, `eq:trace-TV`)**:
the trace distance between the `m`-copy prior-averaged states under two spectra `a₀, a₁` equals
the total variation distance between their induced Schur-label laws `P_{a₀}^{(m)}, P_{a₁}^{(m)}`. -/
theorem traceDistance_sizeBiasedAvgPureState_eq_tv {r m : ℕ} {a₀ a₁ : Fin r → ℝ}
    (ha₀ : ∀ i, 0 ≤ a₀ i) (ha₁ : ∀ i, 0 ≤ a₁ i)
    (hsum₀ : ∑ i, a₀ i = 1) (hsum₁ : ∑ i, a₁ i = 1) :
    traceDistance (sizeBiasedAvgPureState r m a₀) (sizeBiasedAvgPureState r m a₁) =
      tvDist (schurLaw r m a₀) (schurLaw r m a₁) := by
  classical
  rw [← traceDistance_submatrix_equiv (piProdEquiv m (Fin r) (Fin r)).symm,
    schur_bayes_decomposition ha₀ hsum₀, schur_bayes_decomposition ha₁ hsum₁]
  rw [traceDistance, ← Finset.sum_sub_distrib]
  have hsub_term (μ : m.Partition) :
      (schurLaw r m a₀ μ : ℂ) • omegaBlock r m μ - (schurLaw r m a₁ μ : ℂ) • omegaBlock r m μ =
      (((schurLaw r m a₀ μ - schurLaw r m a₁ μ : ℝ) : ℂ)) • omegaBlock r m μ := by
    rw [← sub_smul]; push_cast; rfl
  simp_rw [hsub_term]
  let F := Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.card ≤ r)
  have hsum_sub :
      (∑ μ ∈ F,
        (((schurLaw r m a₀ μ - schurLaw r m a₁ μ : ℝ) : ℂ)) • omegaBlock r m μ) =
      ∑ μ : F, (((schurLaw r m a₀ μ.1 - schurLaw r m a₁ μ.1 : ℝ) : ℂ)) • omegaBlock r m μ.1 :=
    (Finset.sum_coe_sort F
      (fun μ ↦ (((schurLaw r m a₀ μ - schurLaw r m a₁ μ : ℝ) : ℂ)) • omegaBlock r m μ)).symm
  rw [hsum_sub]
  have htn := traceNorm_sum_orthogonal_proj
    (P := fun μ : F ↦ schurProj r m μ.1 ⊗ₖ schurProj r m μ.1)
    (hP_herm := fun μ ↦ by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      have h1 := congrFun (congrFun (schurProj_isHermitian r m μ.1).eq i₁) i₂
      have h2 := congrFun (congrFun (schurProj_isHermitian r m μ.1).eq j₁) j₂
      simp only [Matrix.conjTranspose_apply] at h1 h2
      rw [h1, h2])
    (hP_idem := fun μ ↦ by
      rw [← Matrix.mul_kronecker_mul, schurProj_mul]; simp)
    (hP_orth := fun μ ν hne ↦ by
      have hne1 : μ.1 ≠ ν.1 := fun h ↦ hne (Subtype.ext h)
      rw [← Matrix.mul_kronecker_mul, schurProj_mul]
      simp [hne1])
    (Ω := fun μ : F ↦ omegaBlock r m μ.1)
    (hΩ_psd := fun μ ↦ (isDensityMatrix_omegaBlock (Finset.mem_filter.mp μ.2).2).posSemidef)
    (hΩ_tr := fun μ ↦ (isDensityMatrix_omegaBlock (Finset.mem_filter.mp μ.2).2).trace_eq_one)
    (hPΩ := fun μ ↦ schurProj_kronecker_mul_omegaBlock r m μ.1)
    (c := fun μ : F ↦ schurLaw r m a₀ μ.1 - schurLaw r m a₁ μ.1)
  rw [htn, tvDist_eq_half_sum_abs]
  rw [div_eq_inv_mul, one_div]
  congr 1
  rw [Finset.sum_coe_sort F (fun μ ↦ |schurLaw r m a₀ μ - schurLaw r m a₁ μ|)]
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun μ _ hμ ↦ ?_
  have hgt : r < μ.parts.card :=
    Nat.lt_of_not_ge (fun h ↦ hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hzero (a : Fin r → ℝ) : schurLaw r m a μ = 0 := by
    unfold schurLaw
    have h0 :=
      TauCeti.schurPoly_eq_zero_of_card_lt (σ := Fin r) (R := ℝ) (μ := μ) (by simpa using hgt)
    rw [h0, map_zero]
    simp
  rw [hzero a₀, hzero a₁, sub_self, abs_zero]

end SchurBayes

end Papers.arxiv_2608_01770
