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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_21616.Defs

import PaperLib.Analysis.Matrix.NuclearNorm
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Trajectory Properties for Generalized SOAP

Entrywise nonnegativity of the second-moment accumulators, filtration adaptedness, and automatic
`L^2` and `L^1` integrability propagation along the Generalized SOAP trajectory (Algorithm 2).

## Main declarations

- **Entrywise nonnegativity**: `Papers.arxiv_2604_21616.gsoapV_nonneg`,
  `Papers.arxiv_2604_21616.gsoapTildeV_nonneg`.
- **Filtration adaptedness**: `Papers.arxiv_2604_21616.gsoapX_succ_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapX_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapM_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapV_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapG_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapGProj_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapMProj_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoapTildeV_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.gsoap_stronglyMeasurable`.
- **Automatic integrability propagation**: `Papers.arxiv_2604_21616.gsoapG_memLp_two`,
  `Papers.arxiv_2604_21616.gsoapM_memLp_two`,
  `Papers.arxiv_2604_21616.gsoapX_succ_memLp_two`,
  `Papers.arxiv_2604_21616.gradF_gsoapX_memLp_two`,
  `Papers.arxiv_2604_21616.f_gsoapX_integrable`,
  `Papers.arxiv_2604_21616.gsoapV_apply_integrable`,
  `Papers.arxiv_2604_21616.gsoapTildeV_apply_integrable`,
  `Papers.arxiv_2604_21616.sqrt_gsoapTildeV_add_eps_integrable`,
  `Papers.arxiv_2604_21616.gsoapGradProj_entryL1Norm_integrable`,
  `Papers.arxiv_2604_21616.nuclearNorm_gradF_gsoapX_integrable`,
  `Papers.arxiv_2604_21616.gsoap_integrable`.

## Source correspondence

- `SOAP.tex`: Algorithm `\label{gsoap}`, Section
  `\label{sec:assumption}`, equation `\label{wide-v-def}`, and Theorem `\label{main-theorem}`
  (measurability, nonnegativity, and integrability along Generalized SOAP).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory

private instance instPseudoMetrizableMatrix {p q : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstanceAs <| TopologicalSpace.PseudoMetrizableSpace (Fin p → Fin q → ℝ)

private instance instSecondCountableMatrix {p q : ℕ} :
    SecondCountableTopology (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstanceAs <| SecondCountableTopology (Fin p → Fin q → ℝ)

/-! ### 1. Entrywise Nonnegativity of Second-Moment Accumulators -/

section Nonnegativity

open scoped Matrix

/-- Every entry of `gsoapV` is nonnegative whenever `0 ≤ cfg.beta ≤ 1`. -/
theorem gsoapV_nonneg {m n : ℕ} {Ω : Type*} {cfg : GSOAP}
    {X₁ : Matrix (Fin m) (Fin n) ℝ}
    {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (k : ℕ) (ω : Ω) (i : Fin m) (j : Fin n) :
    0 ≤ gsoapV cfg X₁ gradOracle P Q k ω i j := by
  induction k with
  | zero => rw [gsoapV_zero]; simp
  | succ s ih =>
    rw [gsoapV_step cfg X₁ gradOracle P Q (Nat.succ_pos s) ω]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, entrySq_apply]
    exact add_nonneg (mul_nonneg hbeta0 ih) (mul_nonneg (sub_nonneg.mpr hbeta1) (sq_nonneg _))

/-- Every entry of `gsoapTildeV` is nonnegative whenever `0 ≤ cfg.beta ≤ 1`. -/
theorem gsoapTildeV_nonneg {m n : ℕ} {Ω : Type*} {cfg : GSOAP}
    {X₁ : Matrix (Fin m) (Fin n) ℝ}
    {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
    {Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {σ_op : ℝ}
    (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    (k : ℕ) (ω : Ω) (i : Fin m) (j : Fin n) :
    0 ≤ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j := by
  rw [gsoapTildeV_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, entryAddConst_apply, entrySq_apply]
  exact add_nonneg
    (mul_nonneg hbeta0 (gsoapV_nonneg hbeta0 hbeta1 (k - 1) ω i j))
    (mul_nonneg (sub_nonneg.mpr hbeta1) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end Nonnegativity

/-! ### 2. Measurability and Filtration Adaptedness -/

section MeasurabilityHelpers

open scoped Matrix

private lemma measurable_matrix_transpose {p q : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin p) (Fin q) ℝ → Matrix (Fin q) (Fin p) ℝ) :=
  Measurable.of_eval_matrix _ fun i j ↦ Matrix.measurable_apply (i := j) (j := i)

private lemma stronglyMeasurable_matrix_mul {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q r : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} {B : Ω → Matrix (Fin q) (Fin r) ℝ}
    (hA : StronglyMeasurable[m₀] A) (hB : StronglyMeasurable[m₀] B) :
    StronglyMeasurable[m₀] (fun ω ↦ A ω * B ω) :=
  (TauCeti.measurable_matrix_mul.comp (hA.measurable.prodMk hB.measurable)).stronglyMeasurable

private lemma stronglyMeasurable_matrix_transpose {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) :
    StronglyMeasurable[m₀] (fun ω ↦ (A ω)ᵀ) :=
  (measurable_matrix_transpose.comp hA.measurable).stronglyMeasurable

private lemma stronglyMeasurable_entrySq {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) :
    StronglyMeasurable[m₀] (fun ω ↦ entrySq (A ω)) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entrySq_apply]
  exact hA.measurable.eval_matrix.pow_const 2

private lemma stronglyMeasurable_entryAddConst {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) (c : ℝ) :
    StronglyMeasurable[m₀] (fun ω ↦ entryAddConst (A ω) c) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entryAddConst_apply]
  exact hA.measurable.eval_matrix.add_const c

private lemma stronglyMeasurable_entrySqrt {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) :
    StronglyMeasurable[m₀] (fun ω ↦ entrySqrt (A ω)) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entrySqrt_apply]
  exact hA.measurable.eval_matrix.sqrt

private lemma stronglyMeasurable_entryDiv {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A B : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hA : StronglyMeasurable[m₀] A) (hB : StronglyMeasurable[m₀] B) :
    StronglyMeasurable[m₀] (fun ω ↦ entryDiv (A ω) (B ω)) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entryDiv_apply]
  exact hA.measurable.eval_matrix.div hB.measurable.eval_matrix

private lemma stronglyMeasurable_eval_matrix {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) (i : Fin p) (j : Fin q) :
    StronglyMeasurable[m₀] (fun ω ↦ A ω i j) :=
  hA.measurable.eval_matrix.stronglyMeasurable

end MeasurabilityHelpers

section Measurability

open scoped Matrix

variable {m n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ} {cfg : GSOAP} {X₁ : Matrix (Fin m) (Fin n) ℝ}
  {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
  {P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
  {Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
  (hP : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ (P k ω : Matrix (Fin m) (Fin m) ℝ)))
  (hQ : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ (Q k ω : Matrix (Fin n) (Fin n) ℝ)))
  (hGrad : ∀ k, @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
    (@Prod.instMeasurableSpace _ _ inferInstance (ℱ k)) inferInstance
    (Function.uncurry (gradOracle k)))

include hP hQ hGrad

private lemma stronglyMeasurable_gsoapTriple (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapX cfg X₁ gradOracle P Q (k + 1)) ∧
    StronglyMeasurable[ℱ k] (gsoapM cfg X₁ gradOracle P Q k) ∧
    StronglyMeasurable[ℱ k] (gsoapV cfg X₁ gradOracle P Q k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [show gsoapX cfg X₁ gradOracle P Q 1 = fun _ ↦ X₁ from
        funext (gsoapX_one cfg X₁ gradOracle P Q)]; exact stronglyMeasurable_const
    · rw [show gsoapM cfg X₁ gradOracle P Q 0 = fun _ ↦ 0 from
        funext (gsoapM_zero cfg X₁ gradOracle P Q)]; exact stronglyMeasurable_const
    · rw [show gsoapV cfg X₁ gradOracle P Q 0 = fun _ ↦ 0 from
        funext (gsoapV_zero cfg X₁ gradOracle P Q)]; exact stronglyMeasurable_const
  | succ s ih =>
    rcases ih with ⟨hXs1, hMs, hVs⟩
    have hle : ℱ s ≤ ℱ (s + 1) := ℱ.mono (Nat.le_succ s)
    have hXs1' := hXs1.mono hle; have hMs' := hMs.mono hle; have hVs' := hVs.mono hle
    have hPs' := (hP s).mono hle; have hQs' := (hQ s).mono hle
    have hGs1 : StronglyMeasurable[ℱ (s + 1)] (gsoapG cfg X₁ gradOracle P Q (s + 1)) := by
      rw [show gsoapG cfg X₁ gradOracle P Q (s + 1) = fun ω ↦ Function.uncurry (gradOracle (s + 1))
        (gsoapX cfg X₁ gradOracle P Q (s + 1) ω, ω) from
        funext (gsoapG_def cfg X₁ gradOracle P Q (s + 1))]
      exact ((hGrad (s + 1)).comp
        (hXs1'.measurable.prodMk (@measurable_id Ω (ℱ (s + 1))))).stronglyMeasurable
    have hMs1 : StronglyMeasurable[ℱ (s + 1)] (gsoapM cfg X₁ gradOracle P Q (s + 1)) := by
      rw [show gsoapM cfg X₁ gradOracle P Q (s + 1) = fun ω ↦ cfg.theta • gsoapM cfg X₁ gradOracle
        P Q s ω + (1 - cfg.theta) • gsoapG cfg X₁ gradOracle P Q (s + 1) ω from
        funext (gsoapM_step cfg X₁ gradOracle P Q (Nat.succ_pos s))]
      exact (hMs'.const_smul cfg.theta).add (hGs1.const_smul (1 - cfg.theta))
    have hGProj : StronglyMeasurable[ℱ (s + 1)] (gsoapGProj cfg X₁ gradOracle P Q (s + 1)) := by
      rw [show gsoapGProj cfg X₁ gradOracle P Q (s + 1) = fun ω ↦ (P s ω : Matrix (Fin m)
        (Fin m) ℝ)ᵀ * gsoapG cfg X₁ gradOracle P Q (s + 1) ω * (Q s ω : Matrix (Fin n) (Fin n) ℝ)
        from funext (gsoapGProj_def cfg X₁ gradOracle P Q (s + 1))]
      exact stronglyMeasurable_matrix_mul
        (stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_transpose hPs') hGs1) hQs'
    have hVs1 : StronglyMeasurable[ℱ (s + 1)] (gsoapV cfg X₁ gradOracle P Q (s + 1)) := by
      rw [show gsoapV cfg X₁ gradOracle P Q (s + 1) = fun ω ↦ cfg.beta • gsoapV cfg X₁ gradOracle
        P Q s ω + (1 - cfg.beta) • entrySq (gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω) from
        funext (gsoapV_step cfg X₁ gradOracle P Q (Nat.succ_pos s))]
      exact (hVs'.const_smul cfg.beta).add
        ((stronglyMeasurable_entrySq hGProj).const_smul (1 - cfg.beta))
    have hMProj : StronglyMeasurable[ℱ (s + 1)] (gsoapMProj cfg X₁ gradOracle P Q (s + 1)) := by
      rw [show gsoapMProj cfg X₁ gradOracle P Q (s + 1) = fun ω ↦ (P s ω : Matrix (Fin m)
        (Fin m) ℝ)ᵀ * gsoapM cfg X₁ gradOracle P Q (s + 1) ω * (Q s ω : Matrix (Fin n) (Fin n) ℝ)
        from funext (gsoapMProj_def cfg X₁ gradOracle P Q (s + 1))]
      exact stronglyMeasurable_matrix_mul
        (stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_transpose hPs') hMs1) hQs'
    have hXs2 : StronglyMeasurable[ℱ (s + 1)] (gsoapX cfg X₁ gradOracle P Q (s + 2)) := by
      rw [show gsoapX cfg X₁ gradOracle P Q (s + 2) = fun ω ↦ gsoapX cfg X₁ gradOracle P Q (s + 1)
        ω - cfg.eta • ((P s ω : Matrix (Fin m) (Fin m) ℝ) *
          entryDiv (gsoapMProj cfg X₁ gradOracle P Q (s + 1) ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (s + 1) ω) cfg.eps)) *
          (Q s ω : Matrix (Fin n) (Fin n) ℝ)ᵀ) from
        funext (gsoapX_step cfg X₁ gradOracle P Q (Nat.succ_pos s))]
      have hden := stronglyMeasurable_entrySqrt (stronglyMeasurable_entryAddConst hVs1 cfg.eps)
      have hdiv := stronglyMeasurable_entryDiv hMProj hden
      exact hXs1'.sub ((stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_mul hPs' hdiv)
        (stronglyMeasurable_matrix_transpose hQs')).const_smul cfg.eta)
    exact ⟨hXs2, hMs1, hVs1⟩

/-- For every `k`, `gsoapX ... (k + 1)` is `ℱ k`-strongly measurable. -/
theorem gsoapX_succ_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapX cfg X₁ gradOracle P Q (k + 1)) :=
  (stronglyMeasurable_gsoapTriple hP hQ hGrad k).1

/-- For `1 ≤ k`, `gsoapX ... k` is `ℱ (k - 1)`-strongly measurable. -/
theorem gsoapX_stronglyMeasurable {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (gsoapX cfg X₁ gradOracle P Q k) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using gsoapX_succ_stronglyMeasurable hP hQ hGrad s

/-- For every `k`, `gsoapM ... k` is `ℱ k`-strongly measurable. -/
theorem gsoapM_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapM cfg X₁ gradOracle P Q k) :=
  (stronglyMeasurable_gsoapTriple hP hQ hGrad k).2.1

/-- For every `k`, `gsoapV ... k` is `ℱ k`-strongly measurable. -/
theorem gsoapV_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapV cfg X₁ gradOracle P Q k) :=
  (stronglyMeasurable_gsoapTriple hP hQ hGrad k).2.2

/-- For `1 ≤ k`, `gsoapG ... k` is `ℱ k`-strongly measurable. -/
theorem gsoapG_stronglyMeasurable {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ k] (gsoapG cfg X₁ gradOracle P Q k) := by
  have hXk : StronglyMeasurable[ℱ k] (gsoapX cfg X₁ gradOracle P Q k) :=
    (gsoapX_stronglyMeasurable hP hQ hGrad hk).mono (ℱ.mono (Nat.sub_le k 1))
  rw [show gsoapG cfg X₁ gradOracle P Q k = fun ω ↦ Function.uncurry (gradOracle k)
    (gsoapX cfg X₁ gradOracle P Q k ω, ω) from funext (gsoapG_def cfg X₁ gradOracle P Q k)]
  exact ((hGrad k).comp (hXk.measurable.prodMk (@measurable_id Ω (ℱ k)))).stronglyMeasurable

private lemma gsoapG_stronglyMeasurable_all (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapG cfg X₁ gradOracle P Q k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show gsoapG cfg X₁ gradOracle P Q 0 = fun ω ↦ Function.uncurry (gradOracle 0) (X₁, ω)
      from by ext ω; rw [gsoapG_def, gsoapX_zero]; rfl]
    exact ((hGrad 0).comp (measurable_const.prodMk (@measurable_id Ω (ℱ 0)))).stronglyMeasurable
  · exact gsoapG_stronglyMeasurable hP hQ hGrad hk

/-- For every `k`, `gsoapGProj ... k` is `ℱ k`-strongly measurable. -/
theorem gsoapGProj_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapGProj cfg X₁ gradOracle P Q k) := by
  rw [show gsoapGProj cfg X₁ gradOracle P Q k = fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gsoapG cfg X₁ gradOracle P Q k ω * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ) from
    funext (gsoapGProj_def cfg X₁ gradOracle P Q k)]
  exact stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_mul
    (stronglyMeasurable_matrix_transpose ((hP (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))))
    (gsoapG_stronglyMeasurable_all hP hQ hGrad k))
    ((hQ (k - 1)).mono (ℱ.mono (Nat.sub_le k 1)))

/-- For every `k`, `gsoapMProj ... k` is `ℱ k`-strongly measurable. -/
theorem gsoapMProj_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[ℱ k] (gsoapMProj cfg X₁ gradOracle P Q k) := by
  rw [show gsoapMProj cfg X₁ gradOracle P Q k = fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gsoapM cfg X₁ gradOracle P Q k ω * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ) from
    funext (gsoapMProj_def cfg X₁ gradOracle P Q k)]
  exact stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_mul
    (stronglyMeasurable_matrix_transpose ((hP (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))))
    (gsoapM_stronglyMeasurable hP hQ hGrad k))
    ((hQ (k - 1)).mono (ℱ.mono (Nat.sub_le k 1)))

/-- When `gradF` is continuous and `1 ≤ k`, `gsoapTildeV ... k` is `ℱ (k - 1)`-strongly
measurable. -/
theorem gsoapTildeV_stronglyMeasurable
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {σ_op : ℝ}
    (hcont : Continuous gradF) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k) := by
  rw [show gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k =
    fun ω ↦ cfg.beta • gsoapV cfg X₁ gradOracle P Q (k - 1) ω +
      (1 - cfg.beta) • entryAddConst (entrySq
        ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
          (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))) (σ_op ^ 2) from
    funext (gsoapTildeV_def cfg X₁ gradOracle P Q gradF σ_op k)]
  have hV : StronglyMeasurable[ℱ (k - 1)] (gsoapV cfg X₁ gradOracle P Q (k - 1)) :=
    gsoapV_stronglyMeasurable hP hQ hGrad (k - 1)
  have hX := hcont.comp_stronglyMeasurable
    (gsoapX_stronglyMeasurable (cfg := cfg) (X₁ := X₁) hP hQ hGrad hk)
  have hconj := stronglyMeasurable_matrix_mul
    (stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_transpose (hP (k - 1))) hX)
    (hQ (k - 1))
  exact (hV.const_smul cfg.beta).add
    ((stronglyMeasurable_entryAddConst (stronglyMeasurable_entrySq hconj) (σ_op ^ 2)).const_smul
      (1 - cfg.beta))

/-- Bundled filtration adaptedness of all Generalized SOAP trajectory processes. -/
theorem gsoap_stronglyMeasurable :
    (∀ k, StronglyMeasurable[ℱ k] (gsoapX cfg X₁ gradOracle P Q (k + 1))) ∧
    (∀ k, 1 ≤ k → StronglyMeasurable[ℱ (k - 1)] (gsoapX cfg X₁ gradOracle P Q k)) ∧
    (∀ k, StronglyMeasurable[ℱ k] (gsoapM cfg X₁ gradOracle P Q k)) ∧
    (∀ k, StronglyMeasurable[ℱ k] (gsoapV cfg X₁ gradOracle P Q k)) ∧
    (∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (gsoapG cfg X₁ gradOracle P Q k)) ∧
    (∀ k, StronglyMeasurable[ℱ k] (gsoapGProj cfg X₁ gradOracle P Q k)) ∧
    (∀ k, StronglyMeasurable[ℱ k] (gsoapMProj cfg X₁ gradOracle P Q k)) :=
  ⟨gsoapX_succ_stronglyMeasurable hP hQ hGrad,
   fun _ hk ↦ gsoapX_stronglyMeasurable hP hQ hGrad hk,
   gsoapM_stronglyMeasurable hP hQ hGrad,
   gsoapV_stronglyMeasurable hP hQ hGrad,
   fun _ hk ↦ gsoapG_stronglyMeasurable hP hQ hGrad hk,
   gsoapGProj_stronglyMeasurable hP hQ hGrad,
   gsoapMProj_stronglyMeasurable hP hQ hGrad⟩

end Measurability

/-! ### 3. Automatic `L^2` and `L^1` Integrability Propagation -/

section IntegrabilityHelpers

open scoped Matrix

@[reducible] private def frobeniusTopologicalSpace (m n : ℕ) :
    TopologicalSpace (Matrix (Fin m) (Fin n) ℝ) :=
  open scoped Matrix.Norms.Frobenius in
  Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

open scoped Matrix.Norms.Frobenius in
private lemma continuous_frobenius_to_pi {m n : ℕ} :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      (frobeniusTopologicalSpace m n) instTopologicalSpaceMatrix id := by
  change @Continuous (Matrix (Fin m) (Fin n) ℝ) (Fin m → Fin n → ℝ)
    Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Pi.topologicalSpace id
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [Metric.continuous_iff]
  intro X ε hε
  refine ⟨ε, hε, fun Y hYX ↦ ?_⟩
  have h1 : |Y i j - X i j| ≤ ‖Y - X‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (Y - X) i j
  exact h1.trans_lt hYX

open scoped Matrix.Norms.Frobenius in
private lemma continuous_pi_to_frobenius {m n : ℕ} :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix (frobeniusTopologicalSpace m n) id := by
  rw [continuous_iff_continuousAt]
  intro X
  change Tendsto id (@nhds (Matrix (Fin m) (Fin n) ℝ) instTopologicalSpaceMatrix X)
    (@nhds (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      X)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := (m * n : ℕ)
  let N : ℝ := M + 1
  have hN : 0 < N := by positivity
  let X₀ : Fin m → Fin n → ℝ := X
  let B : Set (Fin m → Fin n → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Metric.ball (X₀ i j) (ε / N)
  have hB : B ∈ @nhds (Fin m → Fin n → ℝ) Pi.topologicalSpace X₀ :=
    set_pi_mem_nhds Set.finite_univ fun i _ ↦
      set_pi_mem_nhds Set.finite_univ fun j _ ↦ Metric.ball_mem_nhds (X₀ i j) (div_pos hε hN)
  refine Filter.mem_of_superset
    (hB : (B : Set (Matrix (Fin m) (Fin n) ℝ)) ∈
      @nhds (Matrix (Fin m) (Fin n) ℝ) instTopologicalSpaceMatrix X) fun Y hY ↦ ?_
  change dist Y X < ε
  rw [dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  have hsum : (∑ i : Fin m, ∑ j : Fin n, (Y - X) i j * (Y - X) i j) ≤ M * (ε / N) ^ 2 := by
    have hrow : ∀ i : Fin m,
        (∑ j : Fin n, (Y - X) i j * (Y - X) i j) ≤ (n : ℝ) * (ε / N) ^ 2 := fun i ↦ by
      have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
        (fun j ↦ (Y - X) i j * (Y - X) i j) ((ε / N) ^ 2) fun j _ ↦ by
          have hj : |Y i j - X i j| < ε / N := by
            simpa [Real.dist_eq, X₀] using hY i trivial j trivial
          rw [← sq, ← sq_abs]
          exact ((sq_lt_sq₀ (abs_nonneg _) (div_pos hε hN).le).mpr hj).le
      simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
    simpa [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using h1
  have hlt : M * (ε / N) ^ 2 < ε ^ 2 := by
    have hmn : M < N ^ 2 := by
      have h1 : M < N := lt_add_one _
      have h2 : (1 : ℝ) ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
      nlinarith
    have hdiv : M / N ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hN)).mpr hmn
    calc M * (ε / N) ^ 2
        = ε ^ 2 * (M / N ^ 2) := by
            rw [div_pow, mul_div_assoc', mul_comm M (ε ^ 2), mul_div_assoc]
      _ < ε ^ 2 * 1 := mul_lt_mul_of_pos_left hdiv (sq_pos_of_pos hε)
      _ = ε ^ 2 := mul_one _
  exact lt_of_le_of_lt hsum hlt

open scoped Matrix.Norms.Frobenius in
@[reducible] private def frobeniusENorm (m n : ℕ) : ENorm (Matrix (Fin m) (Fin n) ℝ) :=
  (@ESeminormedAddMonoid.toContinuousENorm (Matrix (Fin m) (Fin n) ℝ)
    (frobeniusTopologicalSpace m n) SeminormedAddGroup.toESeminormedAddMonoid).toENorm

@[reducible] private def MemLpFrob {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (f : Ω → Matrix (Fin m) (Fin n) ℝ) (p : ENNReal) (μ : Measure Ω) : Prop :=
  @MemLp Ω (Matrix (Fin m) (Fin n) ℝ) _ (frobeniusENorm m n)
    (frobeniusTopologicalSpace m n) f p μ

private lemma memLp_pi_iff_memLpFrob {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m n : ℕ} {f : Ω → Matrix (Fin m) (Fin n) ℝ} :
    @MemLp Ω (Matrix (Fin m) (Fin n) ℝ) mΩ (frobeniusENorm m n)
      instTopologicalSpaceMatrix f 2 μ ↔ MemLpFrob f 2 μ := by
  have hae : @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix mΩ mΩ f μ ↔
      @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
        (frobeniusTopologicalSpace m n) mΩ mΩ f μ :=
    ⟨fun h ↦ continuous_pi_to_frobenius.comp_aestronglyMeasurable h,
     fun h ↦ continuous_frobenius_to_pi.comp_aestronglyMeasurable h⟩
  by_cases h1 : @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix mΩ mΩ f μ
  · have h2 := hae.mp h1
    simp only [MemLpFrob, MemLp, eLpNorm, h1, h2, ↓reduceIte,
      show (2 : ENNReal) ≠ 0 by norm_num, show (2 : ENNReal) ≠ ⊤ by simp]
  · have h2 : ¬ @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
        (frobeniusTopologicalSpace m n) mΩ mΩ f μ := fun h ↦ h1 (hae.mpr h)
    simp only [MemLpFrob, MemLp, eLpNorm, h1, h2, ↓reduceIte]

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) : MemLpFrob (fun _ ↦ c) 2 μ :=
  memLp_pi_iff_memLpFrob.mp (memLp_const c)

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {f : Ω → Matrix (Fin m) (Fin n) ℝ} (hf : MemLpFrob f 2 μ) : MemLp (fun ω ↦ ‖f ω‖) 2 μ :=
  hf.norm

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_integrable_sq_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {f : Ω → Matrix (Fin m) (Fin n) ℝ} (hf : MemLpFrob f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_of_integrable_sq_norm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m n : ℕ} {f : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hsm : @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix mΩ mΩ f μ)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) : MemLpFrob f 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_pi_to_frobenius.comp_aestronglyMeasurable hsm)).mpr hint

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m n : ℕ}
    {f g : Ω → Matrix (Fin m) (Fin n) ℝ} (hf : MemLpFrob f 2 μ) (hg : MemLpFrob g 2 μ) :
    MemLpFrob (f + g) 2 μ := by
  have hsm : @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix mΩ mΩ (f + g) μ :=
    (continuous_frobenius_to_pi.comp_aestronglyMeasurable hf.aestronglyMeasurable).add
      (continuous_frobenius_to_pi.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  have hsm_sq : AEStronglyMeasurable (fun ω ↦ ‖(f + g) ω‖ ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable (continuous_norm.comp_aestronglyMeasurable
      (continuous_pi_to_frobenius.comp_aestronglyMeasurable hsm))
  have hdom : Integrable (fun ω ↦ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) μ :=
    ((memLpFrob_integrable_sq_norm hf).const_mul 2).add
      ((memLpFrob_integrable_sq_norm hg).const_mul 2)
  refine memLpFrob_of_integrable_sq_norm hsm
    (hdom.mono' hsm_sq (Filter.Eventually.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖(f + g) ω‖ ^ 2
      ≤ (‖f ω‖ + ‖g ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2 := by nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_const_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m n : ℕ}
    (c : ℝ) {f : Ω → Matrix (Fin m) (Fin n) ℝ} (hf : MemLpFrob f 2 μ) :
    MemLpFrob (c • f) 2 μ := by
  have heq : (fun ω ↦ ‖(c • f) ω‖ ^ 2) = fun ω ↦ c ^ 2 * ‖f ω‖ ^ 2 := by
    ext ω; simp [norm_smul, mul_pow]
  exact memLpFrob_of_integrable_sq_norm
    ((continuous_frobenius_to_pi.comp_aestronglyMeasurable hf.aestronglyMeasurable).const_smul c)
    (heq ▸ (memLpFrob_integrable_sq_norm hf).const_mul (c ^ 2))

private lemma memLpFrob_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m n : ℕ}
    {f g : Ω → Matrix (Fin m) (Fin n) ℝ} (hf : MemLpFrob f 2 μ) (hg : MemLpFrob g 2 μ) :
    MemLpFrob (f - g) 2 μ := by
  have hneg : MemLpFrob (-g) 2 μ := by simpa using memLpFrob_const_smul (-1 : ℝ) hg
  simpa [sub_eq_add_neg] using memLpFrob_add hf hneg

open scoped Matrix.Norms.Frobenius in
private lemma memLpFrob_mono' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m n : ℕ}
    {f : Ω → Matrix (Fin m) (Fin n) ℝ} {g : Ω → ℝ} (hg : MemLp g 2 μ)
    (hsm : @AEStronglyMeasurable Ω (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix mΩ mΩ f μ)
    (hle : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ g ω) : MemLpFrob f 2 μ :=
  MemLp.mono' (E := Matrix (Fin m) (Fin n) ℝ) hg
    (continuous_pi_to_frobenius.comp_aestronglyMeasurable hsm) hle

open scoped Matrix.Norms.Frobenius in
private lemma isFrobeniusSmooth_continuous {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) ℝ instTopologicalSpaceMatrix inferInstance f :=
  (isFrobeniusSmooth_iff.mp hf).continuous.comp continuous_pi_to_frobenius

open scoped Matrix.Norms.Frobenius in
private lemma isFrobeniusSmooth_continuous_grad {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix instTopologicalSpaceMatrix gradF :=
  continuous_frobenius_to_pi.comp
    ((isFrobeniusSmooth_iff.mp hf).continuous_grad.comp continuous_pi_to_frobenius)

private lemma continuous_nuclearNorm_pi {m n : ℕ} :
    @Continuous (Matrix (Fin m) (Fin n) ℝ) ℝ instTopologicalSpaceMatrix inferInstance
      Matrix.nuclearNorm :=
  Matrix.continuous_nuclearNorm.comp continuous_pi_to_frobenius

open scoped Matrix.Norms.Frobenius

private lemma isFrobeniusSmooth_norm_grad_le {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖gradF X‖ ≤ ‖gradF 0‖ + L * ‖X‖ := by
  have hlip := (isFrobeniusSmooth_iff.mp hf).lipschitz X 0
  rw [_root_.sub_zero X] at hlip
  have heq : gradF X = gradF 0 + (gradF X - gradF 0) := by ext i j; simp
  conv_lhs => rw [heq]
  exact (norm_add_le _ _).trans (add_le_add_right hlip ‖gradF 0‖)

private lemma isFrobeniusSmooth_abs_apply_le {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (X : Matrix (Fin m) (Fin n) ℝ) :
    |f X| ≤ |f 0| + ‖gradF 0‖ * ‖X‖ + L / 2 * ‖X‖ ^ 2 := by
  have hsand := (isFrobeniusSmooth_iff.mp hf).abs_sub_sub_inner_le 0 X
  have hsub0 : X - 0 = X := _root_.sub_zero X
  rw [hsub0] at hsand
  have hinner : |inner ℝ (gradF 0) X| ≤ ‖gradF 0‖ * ‖X‖ :=
    abs_real_inner_le_norm (gradF 0) X
  have htri : |f X| ≤ |f X - f 0 - inner ℝ (gradF 0) X| + |f 0| + |inner ℝ (gradF 0) X| := by
    calc |f X|
        = |(f X - f 0 - inner ℝ (gradF 0) X + f 0) + inner ℝ (gradF 0) X| := by
            congr 1; ring
      _ ≤ |f X - f 0 - inner ℝ (gradF 0) X + f 0| + |inner ℝ (gradF 0) X| := abs_add_le _ _
      _ ≤ (|f X - f 0 - inner ℝ (gradF 0) X| + |f 0|) + |inner ℝ (gradF 0) X| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ = |f X - f 0 - inner ℝ (gradF 0) X| + |f 0| + |inner ℝ (gradF 0) X| := by ring
  linarith

private lemma frobenius_norm_orthogonal_conj {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖(U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_mul_unitary _ V]
  simpa using Matrix.frobenius_norm_unitary_mul (Matrix.UnitaryGroup.transpose U) A

private lemma frobenius_norm_orthogonal_conj' {m n : ℕ}
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖(U : Matrix (Fin m) (Fin m) ℝ) * A * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ‖ = ‖A‖ := by
  have h1 : ‖((U : Matrix (Fin m) (Fin m) ℝ) * A) *
      ((Matrix.UnitaryGroup.transpose V : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)‖ = ‖(U : Matrix (Fin m) (Fin m) ℝ) * A‖ :=
    Matrix.frobenius_norm_mul_unitary ((U : Matrix (Fin m) (Fin m) ℝ) * A)
      (Matrix.UnitaryGroup.transpose V)
  simpa [Matrix.frobenius_norm_unitary_mul] using h1

private lemma frobenius_norm_entryDiv_le {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) (hB : ∀ i j, c ≤ B i j) :
    ‖entryDiv A B‖ ≤ c⁻¹ * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
  simp only [Matrix.frobeniusBilin_apply, entryDiv_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hB2 : c ^ 2 ≤ B i j ^ 2 := (sq_le_sq₀ hc.le (hc.le.trans (hB i j))).mpr (hB i j)
  have hdiv : A i j ^ 2 / B i j ^ 2 ≤ A i j ^ 2 / c ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg (A i j)) hc2 hB2
  calc (A i j / B i j) * (A i j / B i j)
      = A i j ^ 2 / B i j ^ 2 := by ring
    _ ≤ A i j ^ 2 / c ^ 2 := hdiv
    _ = c⁻¹ ^ 2 * (A i j * A i j) := by ring

private lemma entryL1Norm_le_sqrt_mul_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.entryL1Norm ≤ Real.sqrt n * Real.sqrt m * ‖A‖ := by
  have h1 : A.entryL1Norm ≤ Real.sqrt (Fintype.card (Fin n)) * A.rowL2L1Norm :=
    A.entryL1Norm_le_sqrt_card_mul_rowL2L1Norm
  have hrow_sq : A.rowL2L1Norm ^ 2 ≤ (m : ℝ) * ‖A‖ ^ 2 := by
    rw [Matrix.rowL2L1Norm_def, ← Matrix.frobeniusBilin_self_eq_norm_sq,
      Matrix.frobeniusBilin_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ A.rowL2Norm i)
    have hsum : (∑ i : Fin m, A.rowL2Norm i ^ 2) = ∑ i : Fin m, ∑ j : Fin n, A i j * A i j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [A.rowL2Norm_sq]
        exact Finset.sum_congr rfl fun j _ ↦ sq (A i j)
    simpa [hsum] using hcs
  have hrow : A.rowL2L1Norm ≤ Real.sqrt m * ‖A‖ := by
    refine (sq_le_sq₀ A.rowL2L1Norm_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hrow_sq
  simp only [Fintype.card_fin] at h1
  calc A.entryL1Norm
      ≤ Real.sqrt n * A.rowL2L1Norm := h1
    _ ≤ Real.sqrt n * (Real.sqrt m * ‖A‖) :=
        mul_le_mul_of_nonneg_left hrow (Real.sqrt_nonneg _)
    _ = Real.sqrt n * Real.sqrt m * ‖A‖ := by ring

end IntegrabilityHelpers

section Integrability

open scoped Matrix Matrix.Norms.Frobenius

variable {m n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {cfg : GSOAP} {X₁ : Matrix (Fin m) (Fin n) ℝ}
  {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
  {P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ}
  {Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ}
  {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
  {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
  (hf : IsFrobeniusSmooth L f gradF)
  (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
  (hP : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ (P k ω : Matrix (Fin m) (Fin m) ℝ)))
  (hQ : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ (Q k ω : Matrix (Fin n) (Fin n) ℝ)))
  (hGrad : ∀ k, @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
    (@Prod.instMeasurableSpace _ _ inferInstance (ℱ k)) inferInstance
    (Function.uncurry (gradOracle k)))
  {K : ℕ}
  (hG_sq : ∀ k, 1 ≤ k → k ≤ K →
    Integrable (fun ω ↦ frobeniusNorm
      (gsoapG cfg X₁ gradOracle P Q k ω - gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ^ 2) μ)

include hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq

private lemma memLp_two_propagator_frob (k : ℕ) (hk : k ≤ K) :
    MemLpFrob (gsoapM cfg X₁ gradOracle P Q k) 2 μ ∧
    MemLpFrob (gsoapX cfg X₁ gradOracle P Q (k + 1)) 2 μ ∧
    MemLpFrob (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (k + 1) ω)) 2 μ := by
  have hcont_grad := isFrobeniusSmooth_continuous_grad hf
  have hGrad_memLp : ∀ s : ℕ, MemLpFrob (gsoapX cfg X₁ gradOracle P Q (s + 1)) 2 μ →
      MemLpFrob (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) 2 μ := by
    intro s hXs
    have hsm : AEStronglyMeasurable
        (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) μ :=
      ((hcont_grad.comp_stronglyMeasurable
        (gsoapX_succ_stronglyMeasurable hP hQ hGrad s)).mono (ℱ.le s)).aestronglyMeasurable
    have hdom : MemLp (fun ω ↦ ‖gradF 0‖ + L * ‖gsoapX cfg X₁ gradOracle P Q (s + 1) ω‖) 2 μ :=
      (memLp_const ‖gradF 0‖).add ((memLpFrob_norm hXs).const_smul L)
    exact memLpFrob_mono' hdom hsm (Filter.Eventually.of_forall fun ω ↦
      isFrobeniusSmooth_norm_grad_le hf (gsoapX cfg X₁ gradOracle P Q (s + 1) ω))
  induction k with
  | zero =>
    have hM0 : MemLpFrob (gsoapM cfg X₁ gradOracle P Q 0) 2 μ := by
      rw [show gsoapM cfg X₁ gradOracle P Q 0 = fun _ ↦ 0 from
        funext (gsoapM_zero cfg X₁ gradOracle P Q)]
      exact memLpFrob_const 0
    have hX1 : MemLpFrob (gsoapX cfg X₁ gradOracle P Q 1) 2 μ := by
      rw [show gsoapX cfg X₁ gradOracle P Q 1 = fun _ ↦ X₁ from
        funext (gsoapX_one cfg X₁ gradOracle P Q)]
      exact memLpFrob_const X₁
    exact ⟨hM0, hX1, hGrad_memLp 0 hX1⟩
  | succ s ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hMs, hXs1, hGradXs1⟩
    have hGs1_sm : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q (s + 1)) μ :=
      ((gsoapG_stronglyMeasurable hP hQ hGrad (Nat.succ_pos s)).mono
        (ℱ.le (s + 1))).aestronglyMeasurable
    have hdiff_memLp : MemLpFrob
        (fun ω ↦ gsoapG cfg X₁ gradOracle P Q (s + 1) ω -
          gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) 2 μ := by
      refine memLpFrob_of_integrable_sq_norm
        (hGs1_sm.sub ((hcont_grad.comp_stronglyMeasurable
          (gsoapX_succ_stronglyMeasurable hP hQ hGrad s)).mono (ℱ.le s)).aestronglyMeasurable) ?_
      simpa only [frobeniusNorm_eq_norm] using hG_sq (s + 1) (Nat.succ_pos s) hk
    have hGs1 : MemLpFrob (gsoapG cfg X₁ gradOracle P Q (s + 1)) 2 μ := by
      rw [show gsoapG cfg X₁ gradOracle P Q (s + 1) =
        (fun ω ↦ gsoapG cfg X₁ gradOracle P Q (s + 1) ω -
          gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) +
        (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) from by
        ext ω; exact (sub_add_cancel _ _).symm]
      exact memLpFrob_add hdiff_memLp hGradXs1
    have hMs1 : MemLpFrob (gsoapM cfg X₁ gradOracle P Q (s + 1)) 2 μ := by
      rw [show gsoapM cfg X₁ gradOracle P Q (s + 1) =
        cfg.theta • gsoapM cfg X₁ gradOracle P Q s +
          (1 - cfg.theta) • gsoapG cfg X₁ gradOracle P Q (s + 1) from
        funext (gsoapM_step cfg X₁ gradOracle P Q (Nat.succ_pos s))]
      exact memLpFrob_add (memLpFrob_const_smul cfg.theta hMs)
        (memLpFrob_const_smul (1 - cfg.theta) hGs1)
    have hXs2 : MemLpFrob (gsoapX cfg X₁ gradOracle P Q (s + 2)) 2 μ := by
      let U : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
        (P s ω : Matrix (Fin m) (Fin m) ℝ) *
          entryDiv (gsoapMProj cfg X₁ gradOracle P Q (s + 1) ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (s + 1) ω) cfg.eps)) *
          (Q s ω : Matrix (Fin n) (Fin n) ℝ)ᵀ
      rw [show gsoapX cfg X₁ gradOracle P Q (s + 2) =
        gsoapX cfg X₁ gradOracle P Q (s + 1) - cfg.eta • U from
        funext (gsoapX_step cfg X₁ gradOracle P Q (Nat.succ_pos s))]
      have hU_sm : StronglyMeasurable[ℱ (s + 1)] U := by
        have hden : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦
            entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (s + 1) ω) cfg.eps)) :=
          stronglyMeasurable_entrySqrt (stronglyMeasurable_entryAddConst
            (gsoapV_stronglyMeasurable hP hQ hGrad (s + 1)) cfg.eps)
        have hdiv : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦
            entryDiv (gsoapMProj cfg X₁ gradOracle P Q (s + 1) ω)
              (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (s + 1) ω) cfg.eps))) :=
          stronglyMeasurable_entryDiv (gsoapMProj_stronglyMeasurable hP hQ hGrad (s + 1)) hden
        exact stronglyMeasurable_matrix_mul
          (stronglyMeasurable_matrix_mul ((hP s).mono (ℱ.mono (Nat.le_succ s))) hdiv)
          (stronglyMeasurable_matrix_transpose ((hQ s).mono (ℱ.mono (Nat.le_succ s))))
      have hU_memLp : MemLpFrob U 2 μ := by
        have hdom : MemLp (fun ω ↦ (Real.sqrt cfg.eps)⁻¹ *
            ‖gsoapM cfg X₁ gradOracle P Q (s + 1) ω‖) 2 μ :=
          (memLpFrob_norm hMs1).const_smul (Real.sqrt cfg.eps)⁻¹
        refine memLpFrob_mono' hdom (hU_sm.mono (ℱ.le (s + 1))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hnorm_U : ‖U ω‖ = ‖entryDiv (gsoapMProj cfg X₁ gradOracle P Q (s + 1) ω)
            (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (s + 1) ω) cfg.eps))‖ :=
          frobenius_norm_orthogonal_conj' (P s ω) _ (Q s ω)
        have hdiv_le := frobenius_norm_entryDiv_le
          (gsoapMProj cfg X₁ gradOracle P Q (s + 1) ω)
          (entrySqrt (entryAddConst (gsoapV cfg X₁ gradOracle P Q (s + 1) ω) cfg.eps))
          (Real.sqrt_pos.mpr heps) fun i j ↦ by
            simp only [entrySqrt_apply, entryAddConst_apply]
            exact Real.sqrt_le_sqrt
              (le_add_of_nonneg_left (gsoapV_nonneg hbeta0 hbeta1 (s + 1) ω i j))
        have hmproj : ‖gsoapMProj cfg X₁ gradOracle P Q (s + 1) ω‖ =
            ‖gsoapM cfg X₁ gradOracle P Q (s + 1) ω‖ := by
          rw [gsoapMProj_def]; exact frobenius_norm_orthogonal_conj (P s ω) _ (Q s ω)
        rw [hmproj] at hdiv_le
        exact hnorm_U.trans_le hdiv_le
      exact memLpFrob_sub hXs1 (memLpFrob_const_smul cfg.eta hU_memLp)
    exact ⟨hMs1, hXs2, hGrad_memLp (s + 1) hXs2⟩

/-- For `1 ≤ k ≤ K`, the stochastic gradient `gsoapG ... k` is in `L^2(μ)` under the Frobenius
norm. -/
theorem gsoapG_memLp_two {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    MemLp (gsoapG cfg X₁ gradOracle P Q k) 2 μ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hGradXs1 := (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq s
    (Nat.le_of_succ_le hkK)).2.2
  refine memLp_pi_iff_memLpFrob.mpr ?_
  have hGs1_sm : AEStronglyMeasurable (gsoapG cfg X₁ gradOracle P Q (s + 1)) μ :=
    ((gsoapG_stronglyMeasurable hP hQ hGrad hk1).mono (ℱ.le (s + 1))).aestronglyMeasurable
  have hdiff_memLp : MemLpFrob (fun ω ↦ gsoapG cfg X₁ gradOracle P Q (s + 1) ω -
      gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) 2 μ := by
    refine memLpFrob_of_integrable_sq_norm
      (hGs1_sm.sub (((isFrobeniusSmooth_continuous_grad hf).comp_stronglyMeasurable
        (gsoapX_succ_stronglyMeasurable hP hQ hGrad s)).mono (ℱ.le s)).aestronglyMeasurable) ?_
    simpa only [frobeniusNorm_eq_norm] using hG_sq (s + 1) hk1 hkK
  rw [show gsoapG cfg X₁ gradOracle P Q (s + 1) = (fun ω ↦ gsoapG cfg X₁ gradOracle P Q (s + 1) ω -
    gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) +
    (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q (s + 1) ω)) from by
    ext ω; exact (sub_add_cancel _ _).symm]
  exact memLpFrob_add hdiff_memLp hGradXs1

/-- For `k ≤ K`, the first-moment accumulator `gsoapM ... k` is in `L^2(μ)` under the Frobenius
norm. -/
theorem gsoapM_memLp_two {k : ℕ} (hk : k ≤ K) : MemLp (gsoapM cfg X₁ gradOracle P Q k) 2 μ :=
  memLp_pi_iff_memLpFrob.mpr
    (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq k hk).1

/-- For `k ≤ K`, the primal iterate `gsoapX ... (k + 1)` is in `L^2(μ)` under the Frobenius norm.
-/
theorem gsoapX_succ_memLp_two {k : ℕ} (hk : k ≤ K) :
    MemLp (gsoapX cfg X₁ gradOracle P Q (k + 1)) 2 μ :=
  memLp_pi_iff_memLpFrob.mpr
    (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq k hk).2.1

/-- For `1 ≤ k ≤ K + 1`, the true gradient `gradF (gsoapX ... k ω)` is in `L^2(μ)` under the
Frobenius norm. -/
theorem gradF_gsoapX_memLp_two {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    MemLp (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  exact memLp_pi_iff_memLpFrob.mpr
    (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq s
      (Nat.succ_le_succ_iff.mp hkK)).2.2

/-- For `1 ≤ k ≤ K + 1`, the objective value `f (gsoapX ... k ω)` is `μ`-integrable. -/
theorem f_gsoapX_integrable {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    Integrable (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω)) μ := by
  have hX2 : MemLpFrob (gsoapX cfg X₁ gradOracle P Q k) 2 μ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq s
      (Nat.succ_le_succ_iff.mp hkK)).2.1
  have hsm : AEStronglyMeasurable (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω)) μ :=
    (((isFrobeniusSmooth_continuous hf).comp_stronglyMeasurable
      (gsoapX_stronglyMeasurable hP hQ hGrad hk1)).mono (ℱ.le (k - 1))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradF 0‖ * ‖gsoapX cfg X₁ gradOracle P Q k ω‖ +
      L / 2 * ‖gsoapX cfg X₁ gradOracle P Q k ω‖ ^ 2) μ :=
    ((integrable_const |f 0|).add
      (((memLpFrob_norm hX2).integrable one_le_two).const_mul ‖gradF 0‖)).add
      ((memLpFrob_integrable_sq_norm hX2).const_mul (L / 2))
  refine hdom.mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    isFrobeniusSmooth_abs_apply_le hf (gsoapX cfg X₁ gradOracle P Q k ω)

/-- For `k ≤ K`, every entry `(i, j)` of `gsoapV ... k` is `μ`-integrable. -/
theorem gsoapV_apply_integrable {k : ℕ} (hk : k ≤ K) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) μ := by
  induction k with
  | zero =>
    rw [show (fun ω ↦ gsoapV cfg X₁ gradOracle P Q 0 ω i j) = 0 from by
      ext ω; rw [gsoapV_zero]; simp]; exact integrable_zero Ω ℝ μ
  | succ s ih =>
    rw [show (fun ω ↦ gsoapV cfg X₁ gradOracle P Q (s + 1) ω i j) =
      (fun ω ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q s ω i j +
        (1 - cfg.beta) * (gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω i j) ^ 2) from by
      ext ω; rw [gsoapV_step cfg X₁ gradOracle P Q (Nat.succ_pos s) ω]; simp [entrySq_apply]]
    have hGs1 := memLp_pi_iff_memLpFrob.mp
      (gsoapG_memLp_two hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq (Nat.succ_pos s) hk)
    have hgp_sm : AEStronglyMeasurable
        (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω i j) ^ 2) μ :=
      (((continuous_pow 2).comp_stronglyMeasurable (stronglyMeasurable_eval_matrix
        (gsoapGProj_stronglyMeasurable hP hQ hGrad (s + 1)) i j)).mono
        (ℱ.le (s + 1))).aestronglyMeasurable
    have hgp_sq : Integrable (fun ω ↦ (gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω i j) ^ 2) μ := by
      refine (memLpFrob_integrable_sq_norm hGs1).mono' hgp_sm
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hentry : |gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω i j| ≤
          ‖gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω‖ := by
        simpa only [Real.norm_eq_abs] using
          Matrix.norm_apply_le_frobenius_norm (gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω) i j
      have hunit : ‖gsoapGProj cfg X₁ gradOracle P Q (s + 1) ω‖ =
          ‖gsoapG cfg X₁ gradOracle P Q (s + 1) ω‖ := by
        rw [gsoapGProj_def]; exact frobenius_norm_orthogonal_conj (P s ω) _ (Q s ω)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry.trans_eq hunit) 2
    exact (ih (Nat.le_of_succ_le hk)).const_mul cfg.beta |>.add (hgp_sq.const_mul (1 - cfg.beta))

/-- For `1 ≤ k ≤ K`, every entry `(i, j)` of `gsoapTildeV ... k` is `μ`-integrable. -/
theorem gsoapTildeV_apply_integrable {σ_op : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j) μ := by
  let H : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gradF (gsoapX cfg X₁ gradOracle P Q k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)
  rw [show (fun ω ↦ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j) =
    (fun ω ↦ cfg.beta * gsoapV cfg X₁ gradOracle P Q (k - 1) ω i j +
      (1 - cfg.beta) * (H ω i j ^ 2 + σ_op ^ 2)) from by
    ext ω; rw [gsoapTildeV_def]; simp [H, entryAddConst_apply, entrySq_apply]]
  have hV := gsoapV_apply_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq
    ((Nat.sub_le k 1).trans hkK) i j
  have hGradXk : MemLpFrob (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq s
      (Nat.succ_le_succ_iff.mp (hkK.trans (Nat.le_succ K)))).2.2
  have hH_sm : StronglyMeasurable[ℱ (k - 1)] H :=
    stronglyMeasurable_matrix_mul
      (stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_transpose (hP (k - 1)))
        ((isFrobeniusSmooth_continuous_grad hf).comp_stronglyMeasurable
          (gsoapX_stronglyMeasurable hP hQ hGrad hk1)))
      (hQ (k - 1))
  have hH_sq : Integrable (fun ω ↦ H ω i j ^ 2) μ := by
    refine (memLpFrob_integrable_sq_norm hGradXk).mono' (((continuous_pow 2).comp_stronglyMeasurable
      (stronglyMeasurable_eval_matrix hH_sm i j)).mono (ℱ.le (k - 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hentry : |H ω i j| ≤ ‖H ω‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (H ω) i j
    have hunit : ‖H ω‖ = ‖gradF (gsoapX cfg X₁ gradOracle P Q k ω)‖ :=
      frobenius_norm_orthogonal_conj (P (k - 1) ω) _ (Q (k - 1) ω)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hentry.trans_eq hunit) 2
  exact (hV.const_mul cfg.beta).add
    ((hH_sq.add (integrable_const (σ_op ^ 2))).const_mul (1 - cfg.beta))

/-- For `1 ≤ k ≤ K`, `Real.sqrt (gsoapTildeV ... k ω i j + cfg.eps)` is `μ`-integrable. -/
theorem sqrt_gsoapTildeV_add_eps_integrable {σ_op : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps))
      μ := by
  have htv := gsoapTildeV_apply_integrable (σ_op := σ_op) hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq
    hk1 hkK i j
  have hdom : Integrable
      (fun ω ↦ 1 + (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) μ :=
    (integrable_const 1).add (htv.add (integrable_const cfg.eps))
  have hsm : AEStronglyMeasurable
      (fun ω ↦ Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) μ :=
    ((Real.continuous_sqrt.comp_stronglyMeasurable ((continuous_id.add
      continuous_const).comp_stronglyMeasurable (stronglyMeasurable_eval_matrix
        (gsoapTildeV_stronglyMeasurable hP hQ hGrad (isFrobeniusSmooth_continuous_grad hf) hk1)
        i j))).mono (ℱ.le (k - 1))).aestronglyMeasurable
  refine hdom.mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
  set x := gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps
  have hx : 0 ≤ x := add_nonneg (gsoapTildeV_nonneg hbeta0 hbeta1 k ω i j) heps.le
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  nlinarith [Real.sq_sqrt hx, sq_nonneg x, Real.sqrt_nonneg x]

/-- For `1 ≤ k ≤ K`, the entrywise `ℓ_1` norm of the projected true gradient
`((P (k - 1) ω)ᵀ * gradF (gsoapX ... k ω) * Q (k - 1) ω).entryL1Norm` is `μ`-integrable. -/
theorem gsoapGradProj_entryL1Norm_integrable {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Integrable (fun ω ↦ ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
      (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm) μ := by
  let H : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
    gradF (gsoapX cfg X₁ gradOracle P Q k ω) * (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)
  have hGradXk : MemLpFrob (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq s
      (Nat.succ_le_succ_iff.mp (hkK.trans (Nat.le_succ K)))).2.2
  have hdom : Integrable
      (fun ω ↦ Real.sqrt n * Real.sqrt m * ‖gradF (gsoapX cfg X₁ gradOracle P Q k ω)‖) μ :=
    ((memLpFrob_norm hGradXk).integrable one_le_two).const_mul (Real.sqrt n * Real.sqrt m)
  have hH_sm : StronglyMeasurable[ℱ (k - 1)] H :=
    stronglyMeasurable_matrix_mul
      (stronglyMeasurable_matrix_mul (stronglyMeasurable_matrix_transpose (hP (k - 1)))
        ((isFrobeniusSmooth_continuous_grad hf).comp_stronglyMeasurable
          (gsoapX_stronglyMeasurable hP hQ hGrad hk1)))
      (hQ (k - 1))
  have hsm : AEStronglyMeasurable (fun ω ↦ (H ω).entryL1Norm) μ :=
    ((Matrix.continuous_entryL1Norm.comp_stronglyMeasurable hH_sm).mono
      (ℱ.le (k - 1))).aestronglyMeasurable
  refine hdom.mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Matrix.entryL1Norm_nonneg (H ω))]
  calc (H ω).entryL1Norm
      ≤ Real.sqrt n * Real.sqrt m * ‖H ω‖ := entryL1Norm_le_sqrt_mul_frobenius (H ω)
    _ = Real.sqrt n * Real.sqrt m * ‖gradF (gsoapX cfg X₁ gradOracle P Q k ω)‖ := by
        rw [frobenius_norm_orthogonal_conj (P (k - 1) ω) _ (Q (k - 1) ω)]

/-- For `1 ≤ k ≤ K`, the nuclear norm `Matrix.nuclearNorm (gradF (gsoapX ... k ω))` is
`μ`-integrable. -/
theorem nuclearNorm_gradF_gsoapX_integrable {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Integrable (fun ω ↦ Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) μ := by
  have hGradXk : MemLpFrob (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    exact (memLp_two_propagator_frob hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq s
      (Nat.succ_le_succ_iff.mp (hkK.trans (Nat.le_succ K)))).2.2
  have hdom : Integrable (fun ω ↦ Real.sqrt n * ‖gradF (gsoapX cfg X₁ gradOracle P Q k ω)‖) μ :=
    ((memLpFrob_norm hGradXk).integrable one_le_two).const_mul (Real.sqrt n)
  have hsm : AEStronglyMeasurable
      (fun ω ↦ Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) μ :=
    ((continuous_nuclearNorm_pi.comp_stronglyMeasurable ((isFrobeniusSmooth_continuous_grad
      hf).comp_stronglyMeasurable (gsoapX_stronglyMeasurable hP hQ hGrad hk1))).mono
      (ℱ.le (k - 1))).aestronglyMeasurable
  refine hdom.mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
  set A := gradF (gsoapX cfg X₁ gradOracle P Q k ω)
  rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg A)]
  exact (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius A).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (by simpa using
      A.rank_le_card_width))) (norm_nonneg A))

/-- Bundled automatic `L^2` and `L^1` integrability propagation along the Generalized SOAP
trajectory. -/
theorem gsoap_integrable :
    (∀ k, 1 ≤ k → k ≤ K → MemLp (gsoapG cfg X₁ gradOracle P Q k) 2 μ) ∧
    (∀ k, k ≤ K → MemLp (gsoapM cfg X₁ gradOracle P Q k) 2 μ) ∧
    (∀ k, k ≤ K → MemLp (gsoapX cfg X₁ gradOracle P Q (k + 1)) 2 μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 → MemLp (fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q k ω)) 2 μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 → Integrable (fun ω ↦ f (gsoapX cfg X₁ gradOracle P Q k ω)) μ) ∧
    (∀ k, k ≤ K → ∀ i j, Integrable (fun ω ↦ gsoapV cfg X₁ gradOracle P Q k ω i j) μ) ∧
    (∀ (σ_op : ℝ) k, 1 ≤ k → k ≤ K → ∀ i j,
      Integrable (fun ω ↦ gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j) μ) ∧
    (∀ (σ_op : ℝ) k, 1 ≤ k → k ≤ K → ∀ i j,
      Integrable (fun ω ↦
        Real.sqrt (gsoapTildeV cfg X₁ gradOracle P Q gradF σ_op k ω i j + cfg.eps)) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K → Integrable (fun ω ↦
      ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
        (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω))) μ) :=
  ⟨fun _ hk1 hkK ↦ gsoapG_memLp_two hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK,
   fun _ hk ↦ gsoapM_memLp_two hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk,
   fun _ hk ↦ gsoapX_succ_memLp_two hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk,
   fun _ hk1 hkK ↦ gradF_gsoapX_memLp_two hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK,
   fun _ hk1 hkK ↦ f_gsoapX_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK,
   fun _ hk ↦ gsoapV_apply_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk,
   fun _ _ hk1 hkK ↦ gsoapTildeV_apply_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK,
   fun _ _ hk1 hkK ↦
     sqrt_gsoapTildeV_add_eps_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK,
   fun _ hk1 hkK ↦
     gsoapGradProj_entryL1Norm_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK,
   fun _ hk1 hkK ↦
     nuclearNorm_gradF_gsoapX_integrable hf heps hbeta0 hbeta1 hP hQ hGrad hG_sq hk1 hkK⟩

end Integrability

end Papers.arxiv_2604_21616

end
