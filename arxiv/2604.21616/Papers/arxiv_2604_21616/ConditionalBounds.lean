module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_21616.Defs
public import Papers.arxiv_2604_21616.MatrixNorms
public import Papers.arxiv_2604_21616.TrajectoryProperties

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Conditional Second-Moment Bounds for Generalized SOAP

Conditional expectation pull-out identity for orthogonal matrix conjugations and entrywise and
Frobenius-norm conditional second-moment bounds via conditional Jensen's inequality.

## Main declarations

- **Entrywise helpers & measurability**: `Papers.arxiv_2604_21616.gsoapGProj_apply`,
  `Papers.arxiv_2604_21616.gsoapTildeV_apply`, `Papers.arxiv_2604_21616.gsoapV_step_apply`,
  `Papers.arxiv_2604_21616.stronglyMeasurable_orthogonalGroup_of_val`,
  `Papers.arxiv_2604_21616.integrable_opNorm_sq_of_frobeniusNorm_sq`.
- **Conditional expectation pull-out**:
  `Papers.arxiv_2604_21616.condExp_orthogonal_conj_eq`.
- **Conditional projected second-moment bounds**:
  `Papers.arxiv_2604_21616.condExp_gsoapGProj_apply_sq_le`,
  `Papers.arxiv_2604_21616.condExp_gsoapV_apply_le_tildeV`,
  `Papers.arxiv_2604_21616.condExp_neg_div_sqrt_gsoapV_le`,
  `Papers.arxiv_2604_21616.condExp_neg_frobeniusNorm_sq_div_fourthRoot_gsoapV_le`.

## Source correspondence

- `SOAP.tex`: Section 1 orthogonal pull-out identity,
  inequality `\label{equ2}`, and the conditional-expectation step of Theorem
  `\label{main-theorem}` (`\label{equ3}`–`\label{equ4}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory
open scoped Matrix

/-! ### 1. Matrix Entry Helpers and Integrability Utilities -/

section Helpers

open scoped Matrix.Norms.L2Operator

private lemma continuous_orthogonal_val {d : ℕ} :
    Continuous (fun U : Matrix.orthogonalGroup (Fin d) ℝ ↦ (U : Matrix (Fin d) (Fin d) ℝ)) :=
  continuous_subtype_val

private lemma orthogonal_conj_opNorm_eq {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) = opNorm A := by
  have hUstar : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      ((star U : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) := rfl
  simp only [opNorm_eq_norm, hUstar, Matrix.l2_opNorm_mul_unitary, Matrix.l2_opNorm_unitary_mul]

private lemma orthogonal_conj_apply_sq_le_frobeniusNorm_sq {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 ≤
      (frobeniusNorm A) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm : frobeniusNorm
      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) =
      frobeniusNorm A := frobeniusNorm_orthogonal_conj U V A
  open scoped Matrix.Norms.Frobenius in
  have habs : |((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
      (V : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ frobeniusNorm A := by
    rw [← hnorm, frobeniusNorm_eq_norm, ← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_frobenius_norm _ i j
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma orthogonal_conj_apply_sq_le_opNorm_sq {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 ≤
      (opNorm A) ^ 2 := by
  simpa only [sq_abs] using abs_orthogonal_mul_apply_sq_le_opNorm_sq U V A i j

private lemma continuous_matrix_transpose {d : ℕ} :
    Continuous (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma continuous_matrix_mul {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- Lift strong measurability of a coerced orthogonal-matrix process to `Matrix.orthogonalGroup`.
-/
theorem stronglyMeasurable_orthogonalGroup_of_val {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {d : ℕ} {U : Ω → Matrix.orthogonalGroup (Fin d) ℝ}
    (hU : StronglyMeasurable[m₀] (fun ω ↦ (U ω : Matrix (Fin d) (Fin d) ℝ))) :
    StronglyMeasurable[m₀] U := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs <| TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ)
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs <| SecondCountableTopology (Fin d → Fin d → ℝ)
  let _ : MeasurableSpace (Matrix.orthogonalGroup (Fin d) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin d) ℝ)
  have _ : BorelSpace (Matrix.orthogonalGroup (Fin d) ℝ) := ⟨rfl⟩
  have hmeas : Measurable[m₀] U := by
    refine measurable_generateFrom fun s hs ↦ ?_
    rw [Set.mem_ofPred_eq, isOpen_induced_iff] at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact ht.measurableSet.preimage hU.measurable
  exact hmeas.stronglyMeasurable

/-- Derive `Integrable (fun ω ↦ opNorm (E ω) ^ 2) μ` from
`Integrable (fun ω ↦ frobeniusNorm (E ω) ^ 2) μ` and `AEStronglyMeasurable E μ`. -/
theorem integrable_opNorm_sq_of_frobeniusNorm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE : AEStronglyMeasurable E μ)
    (hF : Integrable (fun ω ↦ frobeniusNorm (E ω) ^ 2) μ) :
    Integrable (fun ω ↦ opNorm (E ω) ^ 2) μ := by
  have hop_cont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ opNorm A) := by
    rw [continuous_iff_continuousAt]
    intro X
    change Tendsto (fun A ↦ opNorm A)
      (@nhds (Matrix (Fin m) (Fin n) ℝ) instTopologicalSpaceMatrix X) (nhds (opNorm X))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let N : ℝ := (m : ℝ) * (n : ℝ) + 1
    have hN : 0 < N := by positivity
    let X₀ : Fin m → Fin n → ℝ := X
    let B : Set (Fin m → Fin n → ℝ) :=
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Metric.ball (X₀ i j) (ε / N)
    have hB : B ∈ @nhds (Fin m → Fin n → ℝ) Pi.topologicalSpace X₀ :=
      set_pi_mem_nhds Set.finite_univ fun i _ ↦
        set_pi_mem_nhds Set.finite_univ fun j _ ↦ Metric.ball_mem_nhds (X₀ i j) (div_pos hε hN)
    refine Filter.mem_of_superset
      (hB : (B : Set (Matrix (Fin m) (Fin n) ℝ)) ∈
        @nhds (Matrix (Fin m) (Fin n) ℝ) instTopologicalSpaceMatrix X) fun A hA ↦ ?_
    change dist (opNorm A) (opNorm X) < ε
    rw [Real.dist_eq]
    have hdiff : |opNorm A - opNorm X| ≤ opNorm (A - X) := by
      rw [opNorm_eq_norm, opNorm_eq_norm, opNorm_eq_norm]
      exact abs_norm_sub_norm_le A X
    have hle : |opNorm A - opNorm X| ≤ frobeniusNorm (A - X) :=
      hdiff.trans (opNorm_le_frobeniusNorm (A - X))
    have hfrob_nonneg : 0 ≤ frobeniusNorm (A - X) := by
      open scoped Matrix.Norms.Frobenius in
      rw [frobeniusNorm_eq_norm]; exact norm_nonneg _
    have hentry : ∀ i j, |A i j - X i j| < ε / N := fun i j ↦ by
      simpa [Real.dist_eq, X₀] using hA i trivial j trivial
    have hsum : frobeniusNorm (A - X) ^ 2 ≤ ((m : ℝ) * (n : ℝ)) * (ε / N) ^ 2 := by
      rw [frobeniusNorm_sq_eq_sum_sq]
      calc
        ∑ i : Fin m, ∑ j : Fin n, (A i j - X i j) ^ 2
            ≤ ∑ _i : Fin m, ∑ _j : Fin n, (ε / N) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j).le 2
        _ = ((m : ℝ) * (n : ℝ)) * (ε / N) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hlt : ((m : ℝ) * (n : ℝ)) * (ε / N) ^ 2 < ε ^ 2 := by
      have hmn_lt : (m : ℝ) * (n : ℝ) < N ^ 2 := by
        have h1 : (m : ℝ) * (n : ℝ) < N := lt_add_one _
        have h2 : (1 : ℝ) ≤ N := le_add_of_nonneg_left (by positivity)
        nlinarith
      calc
        ((m : ℝ) * (n : ℝ)) * (ε / N) ^ 2
            = ε ^ 2 * (((m : ℝ) * (n : ℝ)) / N ^ 2) := by
              rw [div_pow, mul_div_assoc', mul_comm ((m : ℝ) * (n : ℝ)) (ε ^ 2), mul_div_assoc]
        _ < ε ^ 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one (sq_pos_of_pos hN)).mpr hmn_lt)
            (sq_pos_of_pos hε)
        _ = ε ^ 2 := mul_one _
    have hfrob_lt : frobeniusNorm (A - X) < ε :=
      (sq_lt_sq₀ hfrob_nonneg hε.le).mp (hsum.trans_lt hlt)
    exact hle.trans_lt hfrob_lt
  have haes : AEStronglyMeasurable (fun ω ↦ opNorm (E ω) ^ 2) μ :=
    (hop_cont.pow 2).comp_aestronglyMeasurable hE
  refine hF.mono' haes (ae_of_all μ fun ω ↦ ?_)
  have hop_nn : 0 ≤ opNorm (E ω) := by rw [opNorm_eq_norm]; exact norm_nonneg _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hop_nn (opNorm_le_frobeniusNorm (E ω)) 2

/-- For nonnegative `num` and `denom` with `0 < ε`, `num / √(denom + ε)` is integrable whenever
`num` is integrable and `denom` is `aestronglyMeasurable`. -/
theorem integrable_div_sqrt_add_eps {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {num denom : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hnum_int : Integrable num μ) (hnum_nn : ∀ ω, 0 ≤ num ω)
    (hdenom_meas : AEStronglyMeasurable denom μ) (hdenom_nn : ∀ ω, 0 ≤ denom ω) :
    Integrable (fun ω ↦ num ω / Real.sqrt (denom ω + ε)) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ num ω * (Real.sqrt (denom ω + ε))⁻¹) μ :=
    hnum_int.aestronglyMeasurable.mul
      (hdenom_meas.aemeasurable.add_const ε).sqrt.inv.aestronglyMeasurable
  simp_rw [div_eq_mul_inv]
  refine (hnum_int.const_mul ((Real.sqrt ε)⁻¹)).mono' haes (ae_of_all μ fun ω ↦ ?_)
  have hs_le : Real.sqrt ε ≤ Real.sqrt (denom ω + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (hdenom_nn ω))
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hnum_nn ω) (inv_nonneg.mpr (Real.sqrt_nonneg _))), mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hε) hs_le) (hnum_nn ω)

/-- On a finite measure space, a nonnegative integrable function has integrable square root. -/
theorem integrable_sqrt_of_nonneg {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω) : Integrable (fun ω ↦ Real.sqrt (f ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hf_int).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (f ω) * Real.sqrt (f ω) = f ω := Real.mul_self_sqrt (hf_nn ω)
  nlinarith [sq_nonneg (Real.sqrt (f ω) - 1)]

/-- On a finite measure space, a matrix process bounded in `L^2` operator norm by an `L^2` scalar
function is integrable. -/
theorem integrable_matrix_of_norm_sq_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {d₁ d₂ : ℕ}
    {F : Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {g : Ω → ℝ} (hF_meas : AEStronglyMeasurable F μ)
    (hF_le : ∀ ω, ‖F ω‖ ≤ g ω) (hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ) : Integrable F μ := by
  refine ((integrable_const (1 : ℝ)).add hg_int).mono' hF_meas (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; have h1 := hF_le ω; have h2 := norm_nonneg (F ω)
  nlinarith [sq_nonneg (g ω - 1)]

end Helpers

section BasicLemmas

variable {m n : ℕ} {Ω : Type*} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
  (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
  (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
  (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)

@[simp]
theorem gsoapGProj_apply (k : ℕ) (ω : Ω) (i : Fin m) (j : Fin n) :
    gsoapGProj cfg X₁ gradOracle P Q k ω i j =
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * gsoapG cfg X₁ gradOracle P Q k ω *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j := by rw [gsoapGProj_def]

@[simp]
theorem gsoapTildeV_apply (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) (k : ℕ) (ω : Ω) (i : Fin m) (j : Fin n) :
    gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j =
      cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
        (1 - cfg.beta) * (((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 + σ_op ^ 2) := by
  rw [gsoapTildeV_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, entryAddConst_apply, entrySq_apply]

/-- Entrywise step recurrence for `gsoapV` at `k ≥ 1`. -/
theorem gsoapV_step_apply {k : ℕ} (hk : 1 ≤ k) (ω : Ω) (i : Fin m) (j : Fin n) :
    gsoapV cfg X₁ gradOracle P Q k ω i j =
      cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
        (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2 := by
  rw [gsoapV_step cfg X₁ gradOracle P Q hk ω]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, entrySq_apply]

/-- Squared Frobenius norm of `entryDiv A (entryFourthRoot (entryAddConst V eps))` as an
entrywise sum `∑ i, ∑ j, (A i j) ^ 2 / Real.sqrt (V i j + eps)`. -/
theorem frobeniusNorm_sq_entryDiv_fourthRoot_addConst (A V : Matrix (Fin m) (Fin n) ℝ)
    (eps : ℝ) :
    (frobeniusNorm (entryDiv A (entryFourthRoot (entryAddConst V eps)))) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 / Real.sqrt (V i j + eps) := by
  rw [frobeniusNorm_sq_entryDiv_entryFourthRoot]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [entryAddConst_apply]

end BasicLemmas

section PullOutIdentity

open scoped Matrix.Norms.L2Operator

/-- Pull-out identity for conditional expectation under left and right orthogonal matrix
conjugation: if `P` and `Q` are `m`-strongly measurable orthogonal-matrix processes and `G` is
integrable, then
`μ[fun ω ↦ (P ω)ᵀ * G ω * (Q ω) | m] =ᵐ[μ] fun ω ↦ (P ω)ᵀ * μ[G | m] ω * (Q ω)`. -/
theorem condExp_orthogonal_conj_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {d₁ d₂ : ℕ}
    {P : Ω → Matrix.orthogonalGroup (Fin d₁) ℝ} {Q : Ω → Matrix.orthogonalGroup (Fin d₂) ℝ}
    {G : Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hP : StronglyMeasurable[m] P) (hQ : StronglyMeasurable[m] Q) (hG : Integrable G μ) :
    μ[fun ω ↦ (P ω : Matrix (Fin d₁) (Fin d₁) ℝ)ᵀ * G ω *
        (Q ω : Matrix (Fin d₂) (Fin d₂) ℝ) | m] =ᵐ[μ]
      fun ω ↦ (P ω : Matrix (Fin d₁) (Fin d₁) ℝ)ᵀ * μ[G | m] ω *
        (Q ω : Matrix (Fin d₂) (Fin d₂) ℝ) := by
  by_cases hm : m ≤ m₀; swap
  · rw [condExp_of_not_le hm, condExp_of_not_le hm]; exact ae_of_all μ fun ω ↦ by simp
  let Pt : Ω → Matrix (Fin d₁) (Fin d₁) ℝ := fun ω ↦ (P ω : Matrix (Fin d₁) (Fin d₁) ℝ)ᵀ
  let Qt : Ω → Matrix (Fin d₂) (Fin d₂) ℝ := fun ω ↦ (Q ω : Matrix (Fin d₂) (Fin d₂) ℝ)
  have hPt : StronglyMeasurable[m] Pt :=
    (continuous_matrix_transpose.comp continuous_orthogonal_val).comp_stronglyMeasurable hP
  have hQt : StronglyMeasurable[m] Qt := continuous_orthogonal_val.comp_stronglyMeasurable hQ
  let mulLeft : Matrix (Fin d₁) (Fin d₁) ℝ →L[ℝ]
      Matrix (Fin d₁) (Fin d₂) ℝ →L[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ A * X, map_add' := Matrix.mul_add A, map_smul' := Matrix.mul_smul A }
        map_add' := fun A B ↦ ContinuousLinearMap.ext (Matrix.add_mul A B)
        map_smul' := fun r A ↦ ContinuousLinearMap.ext (Matrix.smul_mul r A) }
  let mulRight : Matrix (Fin d₁) (Fin d₂) ℝ →L[ℝ]
      Matrix (Fin d₂) (Fin d₂) ℝ →L[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ X * B, map_add' := Matrix.mul_add X, map_smul' := Matrix.mul_smul X }
        map_add' := fun X Y ↦ ContinuousLinearMap.ext (Matrix.add_mul X Y)
        map_smul' := fun r X ↦ ContinuousLinearMap.ext (Matrix.smul_mul r X) }
  have hPG_int : Integrable (fun ω ↦ Pt ω * G ω) μ := by
    refine hG.mono (continuous_matrix_mul.comp_aestronglyMeasurable
      ((hPt.mono hm).aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
      (ae_of_all μ fun ω ↦ ?_)
    have hUstar : Pt ω =
        ((star (P ω) : Matrix.orthogonalGroup (Fin d₁) ℝ) : Matrix (Fin d₁) (Fin d₁) ℝ) := rfl
    rw [hUstar, Matrix.l2_opNorm_unitary_mul]
  have hPGQ_int : Integrable (fun ω ↦ (Pt ω * G ω) * Qt ω) μ :=
    hPG_int.mono (continuous_matrix_mul.comp_aestronglyMeasurable
      (hPG_int.aestronglyMeasurable.prodMk (hQt.mono hm).aestronglyMeasurable))
      (ae_of_all μ fun ω ↦ by rw [Matrix.l2_opNorm_mul_unitary])
  have h1 := condExp_bilin_of_stronglyMeasurable_left mulLeft hPt hPG_int hG
  have h2 := condExp_bilin_of_stronglyMeasurable_right mulRight hQt hPGQ_int hPG_int
  filter_upwards [h1, h2] with ω hω1 hω2
  have h1' : μ[fun ω' ↦ Pt ω' * G ω' | m] ω = Pt ω * μ[G | m] ω := hω1
  have h2' : μ[fun ω' ↦ (Pt ω' * G ω') * Qt ω' | m] ω =
      μ[fun ω' ↦ Pt ω' * G ω' | m] ω * Qt ω := hω2
  change μ[fun ω' ↦ (Pt ω' * G ω') * Qt ω' | m] ω = (Pt ω * μ[G | m] ω) * Qt ω
  rw [h2', h1']

end PullOutIdentity

/-! ### 2. Conditional Projected Second-Moment Bounds -/

section ConditionalSecondMoment

open scoped Matrix.Norms.L2Operator

variable {m n : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m₀} (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
  (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
  (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
  (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)

/-- Entrywise strong measurability of `ω ↦ ((P' ω)ᵀ * M ω * Q' ω) i j`. -/
theorem stronglyMeasurable_orthogonal_conj_apply {m₁ : MeasurableSpace Ω}
    {P' : Ω → Matrix.orthogonalGroup (Fin m) ℝ} {Q' : Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hP : StronglyMeasurable[m₁] P')
    (hQ : StronglyMeasurable[m₁] Q') (hM : StronglyMeasurable[m₁] M) (i : Fin m) (j : Fin n) :
    StronglyMeasurable[m₁] (fun ω ↦ ((P' ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      M ω * (Q' ω : Matrix (Fin n) (Fin n) ℝ)) i j) := by
  have hPt : StronglyMeasurable[m₁] (fun ω ↦ (P' ω : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_matrix_transpose.comp continuous_orthogonal_val).comp_stronglyMeasurable hP
  have hQt : StronglyMeasurable[m₁] (fun ω ↦ (Q' ω : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_orthogonal_val.comp_stronglyMeasurable hQ
  exact ((continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable
    (continuous_matrix_mul.comp_stronglyMeasurable
      ((continuous_matrix_mul.comp_stronglyMeasurable (hPt.prodMk hM)).prodMk hQt))

private lemma aestronglyMeasurable_orthogonal_conj_apply
    {P' : Ω → Matrix.orthogonalGroup (Fin m) ℝ} {Q' : Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hP : StronglyMeasurable[m₀] P')
    (hQ : StronglyMeasurable[m₀] Q') (hM : AEStronglyMeasurable M μ) (i : Fin m) (j : Fin n) :
    AEStronglyMeasurable (fun ω ↦ ((P' ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      M ω * (Q' ω : Matrix (Fin n) (Fin n) ℝ)) i j) μ := by
  have hPt : AEStronglyMeasurable (fun ω ↦ (P' ω : Matrix (Fin m) (Fin m) ℝ)ᵀ) μ :=
    ((continuous_matrix_transpose.comp continuous_orthogonal_val).comp_stronglyMeasurable
      hP).aestronglyMeasurable
  have hQt : AEStronglyMeasurable (fun ω ↦ (Q' ω : Matrix (Fin n) (Fin n) ℝ)) μ :=
    (continuous_orthogonal_val.comp_stronglyMeasurable hQ).aestronglyMeasurable
  exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
    (continuous_matrix_mul.comp_aestronglyMeasurable
      ((continuous_matrix_mul.comp_aestronglyMeasurable (hPt.prodMk hM)).prodMk hQt))

/-- Integrability of the squared `(i, j)`-entry of the projected true gradient
`((P (k - 1) ω)ᵀ * gradF (gsoapX ... k ω) * Q (k - 1) ω) i j ^ 2`. -/
theorem integrable_projGrad_apply_sq
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2) μ := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  have hD_meas := stronglyMeasurable_orthogonal_conj_apply
    (hP.mono hm) (hQ.mono hm) (hGradX.mono hm) i j
  refine hGradX_sq.mono' (hD_meas.pow 2).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact orthogonal_conj_apply_sq_le_frobeniusNorm_sq (P (k - 1) ω) (Q (k - 1) ω) _ i j

/-- Integrability of the squared `(i, j)`-entry of `gsoapGProj ... k`. -/
theorem integrable_gsoapGProj_apply_sq
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2) μ := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  let D : Ω → ℝ := fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gradF (gsoapX cfg X₁ gradOracle P Q k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j
  let Δ : Ω → ℝ := fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    (gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)) *
    (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j
  have hD_meas := stronglyMeasurable_orthogonal_conj_apply
    (hP.mono hm) (hQ.mono hm) (hGradX.mono hm) i j
  have hΔ_meas := aestronglyMeasurable_orthogonal_conj_apply (hP.mono hm) (hQ.mono hm)
    (hG_int.aestronglyMeasurable.sub (hGradX.mono hm).aestronglyMeasurable) i j
  have hD_sq_int := integrable_projGrad_apply_sq cfg X₁ gradOracle P Q gradF k
    hP hQ hGradX hGradX_sq i j
  have hΔ_sq_int : Integrable (fun ω ↦ (Δ ω) ^ 2) μ := by
    refine hNoise_sq.mono' ((continuous_pow 2).comp_aestronglyMeasurable hΔ_meas)
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact orthogonal_conj_apply_sq_le_opNorm_sq (P (k - 1) ω) (Q (k - 1) ω) _ i j
  have hGproj_sq_eq : (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2) =
      fun ω ↦ (D ω) ^ 2 + 2 * D ω * Δ ω + (Δ ω) ^ 2 := by
    ext ω
    have hsplit : gsoapGProj cfg X₁ gradOracle P Q k ω i j = D ω + Δ ω := by
      rw [gsoapGProj_apply]
      simp only [D, Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      ring
    rw [hsplit]; ring
  have hcross_int : Integrable (fun ω ↦ 2 * D ω * Δ ω) μ := by
    refine (hD_sq_int.add hΔ_sq_int).mono'
      ((hD_meas.aestronglyMeasurable.const_mul 2).mul hΔ_meas) (ae_of_all μ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
    nlinarith [sq_nonneg (|D ω| - |Δ ω|), sq_abs (D ω), sq_abs (Δ ω)]
  rw [hGproj_sq_eq]; exact (hD_sq_int.add hcross_int).add hΔ_sq_int

/-- One-step integrability propagation for entry `(i, j)` of `gsoapV`. -/
theorem integrable_gsoapV_succ_step
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin m) (j : Fin n)
    (hV_int : Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ) :
    Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) μ := by
  have hGproj_sq_int := integrable_gsoapGProj_apply_sq cfg X₁ gradOracle P Q gradF k
    hP hQ hGradX hG_int hGradX_sq hNoise_sq i j
  have h_eq : (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) =
      fun ω ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
        (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2 := by
    ext ω; exact gsoapV_step_apply cfg X₁ gradOracle P Q hk ω i j
  rw [h_eq]; exact (hV_int.const_mul cfg.beta).add (hGproj_sq_int.const_mul (1 - cfg.beta))

/-- Entrywise `ℱ k`-strong measurability of `gsoapV ... k ω i j`. -/
theorem stronglyMeasurable_gsoapV_apply (k : ℕ)
    (hP : ∀ s < k, StronglyMeasurable[ℱ s] (P s)) (hQ : ∀ s < k, StronglyMeasurable[ℱ s] (Q s))
    (hG : ∀ s, 1 ≤ s → s ≤ k → StronglyMeasurable[ℱ s] (gsoapG cfg X₁ gradOracle P Q s))
    (i : Fin m) (j : Fin n) :
    StronglyMeasurable[ℱ k] (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) := by
  induction k with
  | zero => simp only [gsoapV_zero, Matrix.zero_apply]; exact stronglyMeasurable_const
  | succ s ih =>
    have ih' := (ih (fun r hr ↦ hP r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hQ r (Nat.lt_succ_of_lt hr))
      (fun r hr1 hr2 ↦ hG r hr1 (Nat.le_succ_of_le hr2))).mono (ℱ.mono (Nat.le_succ s))
    have hGproj : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω i j) := by
      simp_rw [gsoapGProj_apply, Nat.succ_sub_one]
      exact stronglyMeasurable_orthogonal_conj_apply
        ((hP s (Nat.lt_succ_self s)).mono (ℱ.mono (Nat.le_succ s)))
        ((hQ s (Nat.lt_succ_self s)).mono (ℱ.mono (Nat.le_succ s)))
        (hG (s + 1) (Nat.succ_pos s) le_rfl) i j
    have h_eq : (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (s + 1) ω i j) =
        fun ω ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q s ω i j +
          (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω i j) ^ 2 := by
      ext ω; rw [gsoapV_step_apply cfg X₁ gradOracle P Q (Nat.succ_pos s) ω i j, Nat.succ_sub_one]
    rw [h_eq]
    exact (stronglyMeasurable_const.mul ih').add (stronglyMeasurable_const.mul (hGproj.pow 2))

/-- Inductive entrywise integrability of `gsoapV ... k ω i j`. -/
theorem integrable_gsoapV_apply
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hP : ∀ s < k, StronglyMeasurable[ℱ s] (P s)) (hQ : ∀ s < k, StronglyMeasurable[ℱ s] (Q s))
    (hGradX : ∀ s, 1 ≤ s → s ≤ k →
      StronglyMeasurable[ℱ (s - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)))
    (hG_int : ∀ s, 1 ≤ s → s ≤ k → Integrable (gsoapG cfg X₁ gradOracle P Q s) μ)
    (hGradX_sq : ∀ s, 1 ≤ s → s ≤ k →
      Integrable (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ)
    (hNoise_sq : ∀ s, 1 ≤ s → s ≤ k →
      Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
        gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2) μ) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) μ := by
  induction k with
  | zero => simp only [gsoapV_zero, Matrix.zero_apply]; exact integrable_zero _ _ _
  | succ s ih =>
    have ih' := ih (fun r hr ↦ hP r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hQ r (Nat.lt_succ_of_lt hr))
      (fun r hr1 hr2 ↦ hGradX r hr1 (Nat.le_succ_of_le hr2))
      (fun r hr1 hr2 ↦ hG_int r hr1 (Nat.le_succ_of_le hr2))
      (fun r hr1 hr2 ↦ hGradX_sq r hr1 (Nat.le_succ_of_le hr2))
      (fun r hr1 hr2 ↦ hNoise_sq r hr1 (Nat.le_succ_of_le hr2))
    refine integrable_gsoapV_succ_step cfg X₁ gradOracle P Q gradF (Nat.succ_pos s) i j ?_
      ?_ ?_ (hGradX (s + 1) (Nat.succ_pos s) le_rfl) (hG_int (s + 1) (Nat.succ_pos s) le_rfl)
      (hGradX_sq (s + 1) (Nat.succ_pos s) le_rfl) (hNoise_sq (s + 1) (Nat.succ_pos s) le_rfl)
    · simpa [Nat.succ_sub_one] using ih'
    · simpa [Nat.succ_sub_one] using hP s (Nat.lt_succ_self s)
    · simpa [Nat.succ_sub_one] using hQ s (Nat.lt_succ_self s)

/-- Conditional projected second-moment bound:
`μ[fun ω ↦ (gsoapGProj ... k ω i j) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ]`
`fun ω ↦ ((P (k - 1) ω)ᵀ * gradF (gsoapX ... k ω) * Q (k - 1) ω) i j ^ 2 + σ_op ^ 2`. -/
theorem condExp_gsoapGProj_apply_sq_le [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (σ_op : ℝ) (k : ℕ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))
    (hVar : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2)
    (i : Fin m) (j : Fin n) :
    μ[fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 + σ_op ^ 2 := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  let D : Ω → ℝ := fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gradF (gsoapX cfg X₁ gradOracle P Q k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j
  let E_mat : Ω → Matrix (Fin m) (Fin n) ℝ :=
    fun ω ↦ gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)
  let Δ : Ω → ℝ := fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    E_mat ω * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) i j
  have hGradX_int : Integrable (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) μ :=
    integrable_matrix_of_norm_sq_le (hGradX.mono hm).aestronglyMeasurable
      (fun ω ↦ (opNorm_eq_norm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))).symm ▸
        opNorm_le_frobeniusNorm _) hGradX_sq
  have hE_int : Integrable E_mat μ := hG_int.sub hGradX_int
  have hD_meas := stronglyMeasurable_orthogonal_conj_apply hP hQ hGradX i j
  have hΔ_meas := aestronglyMeasurable_orthogonal_conj_apply
    (hP.mono hm) (hQ.mono hm) hE_int.aestronglyMeasurable i j
  have hD_sq_int := integrable_projGrad_apply_sq cfg X₁ gradOracle P Q gradF k
    hP hQ hGradX hGradX_sq i j
  have hΔ_sq_int : Integrable (fun ω ↦ (Δ ω) ^ 2) μ := by
    refine hNoise_sq.mono' ((continuous_pow 2).comp_aestronglyMeasurable hΔ_meas)
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact orthogonal_conj_apply_sq_le_opNorm_sq (P (k - 1) ω) (Q (k - 1) ω) _ i j
  have hΔ_int : Integrable Δ μ := by
    refine ((integrable_const (1 : ℝ)).add hΔ_sq_int).mono' hΔ_meas (ae_of_all μ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|Δ ω| - 1), sq_abs (Δ ω)]
  have hcross_int : Integrable (fun ω ↦ (2 * D ω) * Δ ω) μ := by
    refine (hD_sq_int.add hΔ_sq_int).mono'
      (((hD_meas.mono hm).aestronglyMeasurable.const_mul 2).mul hΔ_meas)
      (ae_of_all μ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
    nlinarith [sq_nonneg (|D ω| - |Δ ω|), sq_abs (D ω), sq_abs (Δ ω)]
  have hE_condExp : μ[E_mat | ℱ (k - 1)] =ᵐ[μ] 0 := by
    have hsub : μ[E_mat | ℱ (k - 1)] =ᵐ[μ] μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] -
        μ[fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω) | ℱ (k - 1)] :=
      condExp_sub hG_int hGradX_int (ℱ (k - 1))
    have hsm : μ[fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω) | ℱ (k - 1)] =
        fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω) :=
      condExp_of_stronglyMeasurable hm hGradX hGradX_int
    filter_upwards [hsub, hUnbiased] with ω hω1 hω2
    change μ[E_mat | ℱ (k - 1)] ω = 0; rw [hω1, Pi.sub_apply, hω2, hsm, sub_self]
  have hΔ_condExp : μ[Δ | ℱ (k - 1)] =ᵐ[μ] 0 := by
    let entryCLM : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let conjE : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
      (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * E_mat ω *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)
    have hconjE_int : Integrable conjE μ := by
      have hPt : AEStronglyMeasurable (fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ) μ :=
        ((continuous_matrix_transpose.comp continuous_orthogonal_val).comp_stronglyMeasurable
          (hP.mono hm)).aestronglyMeasurable
      have hQt : AEStronglyMeasurable (fun ω ↦ (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)) μ :=
        (continuous_orthogonal_val.comp_stronglyMeasurable (hQ.mono hm)).aestronglyMeasurable
      have hconj_meas : AEStronglyMeasurable conjE μ :=
        continuous_matrix_mul.comp_aestronglyMeasurable
          ((continuous_matrix_mul.comp_aestronglyMeasurable
            (hPt.prodMk hE_int.aestronglyMeasurable)).prodMk hQt)
      refine integrable_matrix_of_norm_sq_le hconj_meas (fun ω ↦ ?_) hNoise_sq
      rw [← opNorm_eq_norm, orthogonal_conj_opNorm_eq]
    have hcomm := entryCLM.comp_condExp_comm hconjE_int (m := ℱ (k - 1))
    have hpull := condExp_orthogonal_conj_eq hP hQ hE_int
    filter_upwards [hcomm, hpull, hE_condExp] with ω h1 h2 h3
    have h1' : (μ[conjE | ℱ (k - 1)] ω) i j = μ[Δ | ℱ (k - 1)] ω := h1
    have h3' : μ[E_mat | ℱ (k - 1)] ω = 0 := h3
    change μ[Δ | ℱ (k - 1)] ω = 0
    rw [← h1', h2, h3', Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  have hcross_condExp : μ[fun ω ↦ (2 * D ω) * Δ ω | ℱ (k - 1)] =ᵐ[μ] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hD_meas.const_mul 2) hcross_int hΔ_int
    filter_upwards [hpull, hΔ_condExp] with ω h1 h2
    have h1' : μ[fun ω' ↦ (2 * D ω') * Δ ω' | ℱ (k - 1)] ω =
        (2 * D ω) * μ[Δ | ℱ (k - 1)] ω := h1
    change μ[fun ω' ↦ (2 * D ω') * Δ ω' | ℱ (k - 1)] ω = 0; rw [h1', h2, Pi.zero_apply, mul_zero]
  have hD_sq_condExp : μ[fun ω ↦ (D ω) ^ 2 | ℱ (k - 1)] = fun ω ↦ (D ω) ^ 2 :=
    condExp_of_stronglyMeasurable hm (hD_meas.pow 2) hD_sq_int
  have hΔ_sq_condExp : μ[fun ω ↦ (Δ ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2 :=
    (condExp_mono (m := ℱ (k - 1)) hΔ_sq_int hNoise_sq (ae_of_all μ fun ω ↦
      orthogonal_conj_apply_sq_le_opNorm_sq (P (k - 1) ω) (Q (k - 1) ω) (E_mat ω) i j)).trans hVar
  have hGproj_sq_eq : (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2) =
      fun ω ↦ ((D ω) ^ 2 + (2 * D ω) * Δ ω) + (Δ ω) ^ 2 := by
    ext ω
    have hsplit : gsoapGProj cfg X₁ gradOracle P Q k ω i j = D ω + Δ ω := by
      rw [gsoapGProj_apply]
      simp only [D, Δ, E_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      ring
    rw [hsplit]; ring
  rw [hGproj_sq_eq]
  have hadd1 := condExp_add (hD_sq_int.add hcross_int) hΔ_sq_int (ℱ (k - 1))
  have hadd2 := condExp_add hD_sq_int hcross_int (ℱ (k - 1))
  filter_upwards [hadd1, hadd2, hcross_condExp, hΔ_sq_condExp] with ω h1 h2 h3 h4
  have h1' : μ[fun ω' ↦ ((D ω') ^ 2 + (2 * D ω') * Δ ω') + (Δ ω') ^ 2 | ℱ (k - 1)] ω =
      μ[fun ω' ↦ (D ω') ^ 2 + (2 * D ω') * Δ ω' | ℱ (k - 1)] ω +
        μ[fun ω' ↦ (Δ ω') ^ 2 | ℱ (k - 1)] ω := h1
  have h2' : μ[fun ω' ↦ (D ω') ^ 2 + (2 * D ω') * Δ ω' | ℱ (k - 1)] ω =
      μ[fun ω' ↦ (D ω') ^ 2 | ℱ (k - 1)] ω +
        μ[fun ω' ↦ (2 * D ω') * Δ ω' | ℱ (k - 1)] ω := h2
  change μ[fun ω' ↦ ((D ω') ^ 2 + (2 * D ω') * Δ ω') + (Δ ω') ^ 2 | ℱ (k - 1)] ω ≤
    (D ω) ^ 2 + σ_op ^ 2
  rw [h1', h2', hD_sq_condExp, h3, Pi.zero_apply, add_zero]; linarith

/-- Conditional expectation upper bound for `gsoapV` by `gsoapTildeV`:
`μ[fun ω ↦ gsoapV ... k ω i j | ℱ (k - 1)] ≤ᵐ[μ] fun ω ↦ gsoapTildeV ... k ω i j`. -/
theorem condExp_gsoapV_apply_le_tildeV [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) {k : ℕ} (hk : 1 ≤ k) (i : Fin m) (j : Fin n) (hbeta1 : cfg.beta ≤ 1)
    (hV_meas : StronglyMeasurable[ℱ (k - 1)]
      (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j))
    (hV_int : Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))
    (hVar : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    μ[fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j | ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  have hGproj_sq_int := integrable_gsoapGProj_apply_sq cfg X₁ gradOracle P Q gradF k
    hP hQ hGradX hG_int hGradX_sq hNoise_sq i j
  have hGproj_sq_le := condExp_gsoapGProj_apply_sq_le cfg X₁ gradOracle P Q gradF σ_op k
    hP hQ hGradX hG_int hGradX_sq hNoise_sq hUnbiased hVar i j
  have hVk_eq : (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) =
      fun ω ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
        (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2 := by
    ext ω; exact gsoapV_step_apply cfg X₁ gradOracle P Q hk ω i j
  have hV_sm := condExp_of_stronglyMeasurable hm (hV_meas.const_mul cfg.beta)
    (hV_int.const_mul cfg.beta)
  have h_smul : μ[fun ω ↦ (1 - cfg.beta) *
      (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2 | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ (1 - cfg.beta) *
        μ[fun ω' ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω' i j) ^ 2 | ℱ (k - 1)] ω := by
    change μ[(1 - cfg.beta) • fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2 |
        ℱ (k - 1)] =ᵐ[μ]
      (1 - cfg.beta) • μ[fun ω' ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω' i j) ^ 2 | ℱ (k - 1)]
    exact condExp_smul (1 - cfg.beta)
      (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q k ω i j) ^ 2) (ℱ (k - 1))
  have h_add := condExp_add (hV_int.const_mul cfg.beta)
    (hGproj_sq_int.const_mul (1 - cfg.beta)) (ℱ (k - 1))
  rw [hVk_eq]; filter_upwards [h_add, h_smul, hGproj_sq_le] with ω h1 h2 h3
  have h1' : μ[fun ω' ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω' i j +
      (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q k ω' i j) ^ 2 | ℱ (k - 1)] ω =
      μ[fun ω' ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω' i j | ℱ (k - 1)] ω +
        μ[fun ω' ↦ (1 - cfg.beta) *
          (gsoapGProj cfg X₁ gradOracle P Q k ω' i j) ^ 2 | ℱ (k - 1)] ω := h1
  change μ[fun ω' ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω' i j +
      (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q k ω' i j) ^ 2 | ℱ (k - 1)] ω ≤
    gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j
  rw [h1', hV_sm, h2, gsoapTildeV_apply]
  have hmul := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hbeta1); linarith

/-- Conditional Jensen bound for `-(Real.sqrt ·)⁻¹` on `Set.Ici cfg.eps` bounded by
`-(Real.sqrt (gsoapTildeV ... + cfg.eps))⁻¹`. -/
theorem condExp_neg_div_sqrt_gsoapV_le [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ_op : ℝ) {k : ℕ} (hk : 1 ≤ k) (i : Fin m) (j : Fin n)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (hV_meas : StronglyMeasurable[ℱ (k - 1)]
      (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j))
    (hV_int : Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))
    (hVar : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    μ[fun ω ↦ -(Real.sqrt (gsoapV cfg X₁ gradOracle P Q k ω i j + cfg.eps))⁻¹ |
        ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ -(Real.sqrt
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps))⁻¹ := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  have hVk_int := integrable_gsoapV_succ_step cfg X₁ gradOracle P Q gradF hk i j
    hV_int hP hQ hGradX hG_int hGradX_sq hNoise_sq
  let f : Ω → ℝ := fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j + cfg.eps
  have hf_ge : ∀ᵐ ω ∂μ, cfg.eps ≤ f ω := ae_of_all μ fun ω ↦ by
    simp only [f, le_add_iff_nonneg_left]
    exact gsoapV_nonneg hbeta0 hbeta1 k ω i j
  have hf_int : Integrable f μ := hVk_int.add (integrable_const cfg.eps)
  have hinv_int : Integrable (fun ω ↦ (Real.sqrt (f ω))⁻¹) μ := by
    simpa only [f, one_div] using
      integrable_div_sqrt_add_eps heps (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
        hVk_int.aestronglyMeasurable (gsoapV_nonneg hbeta0 hbeta1 k · i j)
  have hj := inv_sqrt_le_condExp hm heps hf_ge hf_int hinv_int
  have hf_ce : μ[f | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j | ℱ (k - 1)] ω + cfg.eps := by
    filter_upwards [condExp_add hVk_int (integrable_const cfg.eps) (ℱ (k - 1))] with ω hω
    have hω' : μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j + cfg.eps | ℱ (k - 1)] ω =
        μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j | ℱ (k - 1)] ω +
          μ[fun _ ↦ cfg.eps | ℱ (k - 1)] ω := hω
    change μ[f | ℱ (k - 1)] ω = _; rw [hω', condExp_const hm cfg.eps]
  have hneg : μ[fun ω ↦ -(Real.sqrt (f ω))⁻¹ | ℱ (k - 1)] =ᵐ[μ]
      -μ[fun ω ↦ (Real.sqrt (f ω))⁻¹ | ℱ (k - 1)] :=
    condExp_neg (fun ω ↦ (Real.sqrt (f ω))⁻¹) (ℱ (k - 1))
  have htilde := condExp_gsoapV_apply_le_tildeV cfg X₁ gradOracle P Q gradF σ_op hk i j
    hbeta1 hV_meas hV_int hP hQ hGradX hG_int hGradX_sq hNoise_sq hUnbiased hVar
  have hce_nonneg : 0 ≤ᵐ[μ] μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j | ℱ (k - 1)] :=
    condExp_nonneg (ae_of_all μ fun ω ↦ gsoapV_nonneg hbeta0 hbeta1 k ω i j)
  filter_upwards [hj, hf_ce, hneg, htilde, hce_nonneg] with ω h1 h2 h3 h4 h5
  have h1' : (Real.sqrt (μ[f | ℱ (k - 1)] ω))⁻¹ ≤
      μ[fun ω' ↦ (Real.sqrt (f ω'))⁻¹ | ℱ (k - 1)] ω := h1
  have h3' : μ[fun ω' ↦ -(Real.sqrt (f ω'))⁻¹ | ℱ (k - 1)] ω =
      -μ[fun ω' ↦ (Real.sqrt (f ω'))⁻¹ | ℱ (k - 1)] ω := h3
  have h5' : 0 ≤ μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j | ℱ (k - 1)] ω := h5
  have hpos : 0 < Real.sqrt
      (μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j | ℱ (k - 1)] ω + cfg.eps) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos h5' heps)
  have hsqrt_le : Real.sqrt
      (μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j | ℱ (k - 1)] ω + cfg.eps) ≤
      Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps) :=
    Real.sqrt_le_sqrt (by linarith [h4])
  have h1'' : (Real.sqrt (μ[fun ω' ↦ gsoapV cfg X₁ gradOracle P Q k ω' i j |
      ℱ (k - 1)] ω + cfg.eps))⁻¹ ≤ μ[fun ω' ↦ (Real.sqrt (f ω'))⁻¹ | ℱ (k - 1)] ω := h2 ▸ h1'
  change μ[fun ω' ↦ -(Real.sqrt (f ω'))⁻¹ | ℱ (k - 1)] ω ≤ _
  rw [h3']; exact (neg_le_neg h1'').trans (neg_le_neg (inv_anti₀ hpos hsqrt_le))

/-- Conditional Frobenius-norm ratio bound for `gsoapV` and `gsoapTildeV`:
`μ[fun ω ↦ -(frobeniusNorm (entryDiv (P_{k-1}ᵀ ∇f(X_k) Q_{k-1})`
`(entryFourthRoot (entryAddConst V_k ε)))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ]`
`fun ω ↦ -(frobeniusNorm (entryDiv (P_{k-1}ᵀ ∇f(X_k) Q_{k-1})`
`(entryFourthRoot (entryAddConst Ṽ_k ε)))) ^ 2`. -/
theorem condExp_neg_frobeniusNorm_sq_div_fourthRoot_gsoapV_le [IsFiniteMeasure μ]
    (gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (σ_op : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1) (heps : 0 < cfg.eps)
    (hV_meas : ∀ i j, StronglyMeasurable[ℱ (k - 1)]
      (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j))
    (hV_int : ∀ i j, Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j) μ)
    (hP : StronglyMeasurable[ℱ (k - 1)] (P (k - 1)))
    (hQ : StronglyMeasurable[ℱ (k - 1)] (Q (k - 1)))
    (hGradX : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)))
    (hG_int : Integrable (gsoapG cfg X₁ gradOracle P Q k) μ)
    (hGradX_sq : Integrable
      (fun ω ↦ (frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hNoise_sq : Integrable (fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2) μ)
    (hUnbiased : μ[gsoapG cfg X₁ gradOracle P Q k | ℱ (k - 1)] =ᵐ[μ]
      fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω))
    (hVar : μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q k ω -
      gradF (gsoapX cfg X₁ gradOracle P Q k ω))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ σ_op ^ 2) :
    μ[fun ω ↦ -(frobeniusNorm (entryDiv
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps)))) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ -(frobeniusNorm (entryDiv
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
        (entryFourthRoot (entryAddConst
          (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps)))) ^ 2 := by
  let Nmat : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)
  let termV : Fin m → Fin n → Ω → ℝ := fun i j ω ↦
    -((Nmat ω i j) ^ 2 / Real.sqrt (gsoapV cfg X₁ gradOracle P Q k ω i j + cfg.eps))
  let termTilde : Fin m → Fin n → Ω → ℝ := fun i j ω ↦
    -((Nmat ω i j) ^ 2 /
      Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps))
  have hVk_int : ∀ i j, Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) μ :=
    fun i j ↦ integrable_gsoapV_succ_step cfg X₁ gradOracle P Q gradF hk i j
      (hV_int i j) hP hQ hGradX hG_int hGradX_sq hNoise_sq
  have hD_sq_int : ∀ i j, Integrable (fun ω ↦ (Nmat ω i j) ^ 2) μ := fun i j ↦
    integrable_projGrad_apply_sq cfg X₁ gradOracle P Q gradF k hP hQ hGradX hGradX_sq i j
  have htermV_int : ∀ i j, Integrable (termV i j) μ := fun i j ↦ by
    simpa only [termV, Pi.neg_def] using (integrable_div_sqrt_add_eps heps (hD_sq_int i j)
      (fun ω ↦ sq_nonneg (Nmat ω i j)) (hVk_int i j).aestronglyMeasurable
      (gsoapV_nonneg hbeta0 hbeta1 k · i j)).neg
  have h_entry_le : ∀ i j, μ[termV i j | ℱ (k - 1)] ≤ᵐ[μ] termTilde i j := by
    intro i j
    let W : Ω → ℝ := fun ω ↦ -(Real.sqrt (gsoapV cfg X₁ gradOracle P Q k ω i j + cfg.eps))⁻¹
    have hD_meas := stronglyMeasurable_orthogonal_conj_apply hP hQ hGradX i j
    have hW_int : Integrable W μ := by
      simpa only [W, Pi.neg_def, one_div] using
        (integrable_div_sqrt_add_eps heps (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
          (hVk_int i j).aestronglyMeasurable
          (gsoapV_nonneg hbeta0 hbeta1 k · i j)).neg
    have hDW_int : Integrable (fun ω ↦ (Nmat ω i j) ^ 2 * W ω) μ := by
      simpa only [W, Pi.neg_def, div_eq_mul_inv, mul_neg] using
        (integrable_div_sqrt_add_eps heps (hD_sq_int i j) (fun ω ↦ sq_nonneg (Nmat ω i j))
          (hVk_int i j).aestronglyMeasurable
          (gsoapV_nonneg hbeta0 hbeta1 k · i j)).neg
    have hpull := condExp_mul_of_stronglyMeasurable_left (hD_meas.pow 2) hDW_int hW_int
    have hj := condExp_neg_div_sqrt_gsoapV_le cfg X₁ gradOracle P Q gradF σ_op hk i j
      hbeta0 hbeta1 heps (hV_meas i j) (hV_int i j) hP hQ hGradX hG_int hGradX_sq hNoise_sq
      hUnbiased hVar
    have h_eq : termV i j = fun ω ↦ (Nmat ω i j) ^ 2 * W ω := by
      ext ω; simp only [termV, W, div_eq_mul_inv, mul_neg]
    rw [h_eq]; filter_upwards [hpull, hj] with ω h1 h2
    have h1' : μ[fun ω' ↦ (Nmat ω' i j) ^ 2 * W ω' | ℱ (k - 1)] ω =
        (Nmat ω i j) ^ 2 * μ[W | ℱ (k - 1)] ω := h1
    simp only [termTilde, h1', div_eq_mul_inv, ← mul_neg]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg (Nmat ω i j))
  have hsum_all : μ[∑ i : Fin m, ∑ j : Fin n, termV i j | ℱ (k - 1)] =ᵐ[μ]
      ∑ i : Fin m, μ[∑ j : Fin n, termV i j | ℱ (k - 1)] :=
    condExp_finsetSum (fun i _ ↦ integrable_finsetSum' _ fun j _ ↦ htermV_int i j) (ℱ (k - 1))
  have h_all_le : ∀ᵐ ω ∂μ, ∀ i j, μ[termV i j | ℱ (k - 1)] ω ≤ termTilde i j ω :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h_entry_le i j
  have h_all_row : ∀ᵐ ω ∂μ, ∀ i : Fin m,
      μ[∑ j : Fin n, termV i j | ℱ (k - 1)] ω = (∑ j : Fin n, μ[termV i j | ℱ (k - 1)]) ω :=
    ae_all_iff.2 fun i ↦ condExp_finsetSum (fun j _ ↦ htermV_int i j) (ℱ (k - 1))
  have h_lhs_eq : (fun ω ↦ -(frobeniusNorm (entryDiv (Nmat ω)
      (entryFourthRoot (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps)))) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin n, termV i j := by
    ext ω; simp only [Finset.sum_apply, termV, Finset.sum_neg_distrib]
    rw [frobeniusNorm_sq_entryDiv_fourthRoot_addConst]
  have h_rhs_eq : (fun ω ↦ -(frobeniusNorm (entryDiv (Nmat ω)
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps)))) ^ 2) =
      fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, termTilde i j ω := by
    ext ω; simp only [termTilde, Finset.sum_neg_distrib]
    rw [frobeniusNorm_sq_entryDiv_fourthRoot_addConst]
  change μ[fun ω ↦ -(frobeniusNorm (entryDiv (Nmat ω)
      (entryFourthRoot (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps)))) ^ 2 |
      ℱ (k - 1)] ≤ᵐ[μ]
    fun ω ↦ -(frobeniusNorm (entryDiv (Nmat ω)
      (entryFourthRoot (entryAddConst
        (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω) cfg.eps)))) ^ 2
  rw [h_lhs_eq, h_rhs_eq]; filter_upwards [hsum_all, h_all_row, h_all_le] with ω h1 h2 h3
  have h1' : μ[∑ i : Fin m, ∑ j : Fin n, termV i j | ℱ (k - 1)] ω =
      ∑ i : Fin m, μ[∑ j : Fin n, termV i j | ℱ (k - 1)] ω := by
    simpa [Finset.sum_apply] using h1
  rw [h1']; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h2' : μ[∑ j : Fin n, termV i j | ℱ (k - 1)] ω =
      ∑ j : Fin n, μ[termV i j | ℱ (k - 1)] ω := by simpa [Finset.sum_apply] using h2 i
  rw [h2']; exact Finset.sum_le_sum fun j _ ↦ h3 i j

end ConditionalSecondMoment

end Papers.arxiv_2604_21616

end
