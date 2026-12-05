module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.LiftedMulOperators
public import Papers.arxiv_2609_23098.ScalarFeynmanKac

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Noncommutative Feynman–Kac Representation and Matrix Operator-Product Bound

Formalization of the noncommutative moment generating function `ℳ_φ(θ)` (`\label{eq:matrix-mgf}`)
and the operator-product bound (`\label{lem:matrix-op-bound}`) from Section 3 of Oleksii
Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov chains"*
(`arXiv:2609.23098v1`), proved under standard Lean axioms.

## Main declarations

* `noncommMGF` and `noncommMGF_def`: the noncommutative moment generating function
  `ℳ_φ(θ) = 𝔼_π[‖∏_{t=1}^n A_{t,φ}(X_t)‖_{HS}^2]` where
  `A_{t,φ}(x) = exp((θ e^{iφ} / 2) F_t(x))` (`\label{eq:matrix-mgf}`).
* `matrix_operator_product_bound`: the operator-product bound (`\label{lem:matrix-op-bound}`),
  bounding `ℳ_φ(θ)` for any stationary Markov chain `(X_t)` with invariant probability measure `π`,
  any `lam ≥ ‖P̃ - Π‖` with `0 ≤ lam`, and any Hermitian matrix-valued observables `F_t` by
  `d ∏_{t=1}^n ‖M_{t,φ}(θ)^{1/2} Q_λ M_{t,φ}(θ)^{1/2}‖`.

## Source correspondence

* Section 3, Equation `eq:matrix-mgf` & operator-product bound (`\label{lem:matrix-op-bound}`)
  (`main.tex`, lines 669–677 and 729–794, including
  `\label{eq:matrix-op-product}`, `\label{eq:op-norm-eqs}`, `\label{eq:matrix-mgf-product}`, and
  `\label{eq:matrix-cross}`): `noncommMGF`, `noncommMGF_def`, `matrix_operator_product_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct Matrix.Norms.Elementwise

section MatrixFeynmanKac

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma integrable_comp_of_inv {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {E : Type*} [NormedAddCommGroup E] {g : 𝒳 → E}
    (hg : Integrable g π) : Integrable g (P ∘ₘ π) := by
  have hdef : P ∘ₘ π = π := hπ.def
  rwa [hdef]

/-- Noncommutative moment generating function `ℳ_φ(θ) = 𝔼_π[‖∏_{t=1}^n A_{t,φ}(X_t)‖_{HS}^2]`
where `A_{t,φ}(x) = exp((θ e^{iφ} / 2) F_t(x))` (`eq:matrix-mgf`, `main.tex`, line 672). -/
def noncommMGF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Type*) [Fintype d] [DecidableEq d]
    (X : ℕ → Ω → 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ)
    (φ θ : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, ‖(List.ofFn fun t : Fin n ↦
    NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
      (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂μ

omit [MeasurableSpace 𝒳] in
/-- Definition lemma for `noncommMGF`. -/
theorem noncommMGF_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Type*) [Fintype d] [DecidableEq d]
    (X : ℕ → Ω → 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ)
    (φ θ : ℝ) (n : ℕ) :
    noncommMGF μ d X F φ θ n =
      ∫ ω, ‖(List.ofFn fun t : Fin n ↦
        NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
          (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂μ :=
  (rfl)

private def stepExpProd {Ω : Type*} (X : ℕ → Ω → 𝒳)
    {d : Type*} [Fintype d] [DecidableEq d]
    (F : ℕ → 𝒳 → Matrix d d ℂ) (φ θ : ℝ) (t₀ m : ℕ) (ω : Ω) : HSMatrix d :=
  (List.ofFn fun s : Fin m ↦
    NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
      (⟨F (t₀ + s) (X (t₀ + s) ω)⟩ : HSMatrix d))).prod

private def stepQuadOp {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ θ : ℝ) : HSMatrix d →L[ℂ] HSMatrix d :=
  twoSidedMulCLM (halfStepMat F φ θ * halfStepMat F φ θ)
    (star (halfStepMat F φ θ) * star (halfStepMat F φ θ))

private lemma stepQuadOp_apply {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ θ : ℝ) (Z : HSMatrix d) :
    stepQuadOp F φ θ Z =
      halfStepMat F φ θ * (halfStepMat F φ θ * Z * star (halfStepMat F φ θ)) *
        star (halfStepMat F φ θ) := by
  simp only [stepQuadOp, twoSidedMulCLM_apply, mul_assoc]

private lemma norm_stepQuadOp_le {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} {φ θ M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hB : ‖halfStepMat F φ θ‖ ≤ M₀) :
    ‖stepQuadOp F φ θ‖ ≤ M₀ ^ 4 := by
  have hBs : ‖star (halfStepMat F φ θ)‖ ≤ M₀ := by rw [HSMatrix.norm_star]; exact hB
  refine (norm_twoSidedMulCLM_le _ _).trans ?_
  calc
    ‖halfStepMat F φ θ * halfStepMat F φ θ‖ *
        ‖star (halfStepMat F φ θ) * star (halfStepMat F φ θ)‖ ≤
        (‖halfStepMat F φ θ‖ * ‖halfStepMat F φ θ‖) *
          (‖star (halfStepMat F φ θ)‖ * ‖star (halfStepMat F φ θ)‖) :=
      mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (M₀ * M₀) * (M₀ * M₀) := by gcongr
    _ = M₀ ^ 4 := by ring

private def matrixFkStep {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (φ θ : ℝ) : ℕ → ℕ → 𝒳 → HSMatrix d
  | t, 0, x => stepQuadOp (F t x) φ θ 1
  | t, k + 1, x => stepQuadOp (F t x) φ θ (∫ x', matrixFkStep P F φ θ (t + 1) k x' ∂P x)

private lemma matrixFkStep_measurable_and_bounded {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {F : ℕ → 𝒳 → Matrix d d ℂ} (hF : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hb : ∀ t, ∃ C : ℝ, ∀ x, ‖F t x‖ ≤ C) (φ θ : ℝ) (t k : ℕ) :
    Measurable (matrixFkStep P F φ θ t k) ∧
      ∃ B : ℝ, ∀ x, ‖matrixFkStep P F φ θ t k x‖ ≤ B := by
  induction k generalizing t with
  | zero =>
    obtain ⟨M, hM⟩ := bounded_halfStepMat (hb t) φ θ
    have hBm := measurable_halfStepMat (hF t) φ θ
    refine ⟨?_, (max M 0) ^ 4 * ‖(1 : HSMatrix d)‖, fun x ↦ ?_⟩
    · simp only [matrixFkStep, stepQuadOp_apply]
      exact (hBm.mul ((hBm.mul measurable_const).mul (continuous_star.measurable.comp hBm))).mul
        (continuous_star.measurable.comp hBm)
    · rw [matrixFkStep]
      exact ((stepQuadOp (F t x) φ θ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          (norm_stepQuadOp_le (le_max_right M 0) ((hM x).trans (le_max_left M 0)))
          (norm_nonneg _))
  | succ k ih =>
    obtain ⟨hm_next, B_next, hB_next⟩ := ih (t + 1)
    obtain ⟨M, hM⟩ := bounded_halfStepMat (hb t) φ θ
    have hBm := measurable_halfStepMat (hF t) φ θ
    refine ⟨?_, (max M 0) ^ 4 * max B_next 0, fun x ↦ ?_⟩
    · simp only [matrixFkStep, stepQuadOp_apply]
      exact (hBm.mul ((hBm.mul hm_next.stronglyMeasurable.integral_kernel.measurable).mul
        (continuous_star.measurable.comp hBm))).mul (continuous_star.measurable.comp hBm)
    · rw [matrixFkStep]
      exact ((stepQuadOp (F t x) φ θ).le_opNorm _).trans
        (mul_le_mul
          (norm_stepQuadOp_le (le_max_right M 0) ((hM x).trans (le_max_left M 0)))
          ((norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦
            (hB_next y).trans (le_max_left B_next 0))).trans_eq (by simp [probReal_univ]))
          (norm_nonneg _) (by positivity))

private lemma stepMat_eq_halfStepMat_sq {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ θ : ℝ) :
    NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
        (⟨F⟩ : HSMatrix d)) = halfStepMat F φ θ * halfStepMat F φ θ := by
  set α : ℂ := (θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (4 : ℂ)
  have h2 : (θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ) = α + α := by
    dsimp [α]; ring
  rw [h2, add_smul, NormedSpace.exp_add_of_commute (Commute.refl _), halfStepMat_def]

omit [MeasurableSpace 𝒳] in
private lemma stepExpProd_succ {Ω : Type*} (X : ℕ → Ω → 𝒳)
    {d : Type*} [Fintype d] [DecidableEq d]
    (F : ℕ → 𝒳 → Matrix d d ℂ) (φ θ : ℝ) (t₀ m : ℕ) (ω : Ω) :
    stepExpProd X F φ θ t₀ (m + 1) ω =
      (halfStepMat (F t₀ (X t₀ ω)) φ θ * halfStepMat (F t₀ (X t₀ ω)) φ θ) *
        stepExpProd X F φ θ (t₀ + 1) m ω := by
  have hfn : (fun s : Fin m ↦
      NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
        (⟨F (t₀ + ((s : ℕ) + 1)) (X (t₀ + ((s : ℕ) + 1)) ω)⟩ : HSMatrix d))) =
      fun s : Fin m ↦
        NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
          (⟨F ((t₀ + 1) + s) (X ((t₀ + 1) + s) ω)⟩ : HSMatrix d)) := by
    funext s
    have hid : t₀ + ((s : ℕ) + 1) = (t₀ + 1) + s := by omega
    simp only [hid]
  simp only [stepExpProd, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, List.prod_cons]
  rw [hfn, stepMat_eq_halfStepMat_sq]

private lemma stepProd_measurable_and_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → 𝒳} (hX : ∀ m, Measurable (X m))
    {d : Type*} [Fintype d] [DecidableEq d]
    {F : ℕ → 𝒳 → Matrix d d ℂ} (hF : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hb : ∀ t, ∃ C : ℝ, ∀ x, ‖F t x‖ ≤ C) (φ θ : ℝ) (t₀ m : ℕ) :
    Measurable (stepExpProd X F φ θ t₀ m) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, ‖stepExpProd X F φ θ t₀ m ω‖ ≤ B := by
  induction m generalizing t₀ with
  | zero =>
    refine ⟨measurable_const, ‖(1 : HSMatrix d)‖, norm_nonneg _,
      fun _ ↦ by simp [stepExpProd]⟩
  | succ m ih =>
    obtain ⟨hm_tail, B_tail, hB0, hB_tail⟩ := ih (t₀ + 1)
    have hBm : Measurable (fun ω ↦ halfStepMat (F t₀ (X t₀ ω)) φ θ) :=
      (measurable_halfStepMat (hF t₀) φ θ).comp (hX t₀)
    obtain ⟨M₀, hM₀⟩ := bounded_halfStepMat (hb t₀) φ θ
    set M := max M₀ 0
    have hm_eq : stepExpProd X F φ θ t₀ (m + 1) =
        fun ω ↦ (halfStepMat (F t₀ (X t₀ ω)) φ θ * halfStepMat (F t₀ (X t₀ ω)) φ θ) *
          stepExpProd X F φ θ (t₀ + 1) m ω := funext (stepExpProd_succ X F φ θ t₀ m)
    rw [hm_eq]
    refine ⟨(hBm.mul hBm).mul hm_tail, M ^ 2 * B_tail, mul_nonneg (sq_nonneg _) hB0, fun ω ↦ ?_⟩
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hB_tail ω) (norm_nonneg _) (sq_nonneg _))
    have h1 : ‖halfStepMat (F t₀ (X t₀ ω)) φ θ‖ ≤ M := (hM₀ _).trans (le_max_left _ 0)
    exact (norm_mul_le _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) (le_max_right _ 0)).trans_eq
      (by ring))

private lemma condExp_comp_clm {Ω E F : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (hm : m ≤ ‹MeasurableSpace Ω›) {μ : Measure Ω} [SigmaFinite (μ.trim hm)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : Ω → E} (hg : Integrable g μ) :
    μ[fun ω ↦ L (g ω) | m] =ᵐ[μ] fun ω ↦ L (μ[g | m] ω) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hg)
    (fun s _ _ ↦ (L.integrable_comp integrable_condExp).integrableOn) ?_
    (L.continuous.comp_stronglyMeasurable
      stronglyMeasurable_condExp).aestronglyMeasurable).symm
  intro s hs _
  have hce_int : Integrable (μ[g | m]) μ := integrable_condExp
  rw [L.integral_comp_comm hce_int.integrableOn, L.integral_comp_comm hg.integrableOn,
    setIntegral_condExp hm hg hs]

private lemma condExp_finset_sum_ae {Ω E ι : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (hm : m ≤ ‹MeasurableSpace Ω›) {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_zero _ _ _, (condExp_const hm (0 : E)).eventuallyEq⟩
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_ae⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hinsert_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    have hadd := condExp_add ha_int hs_int m
    refine ⟨?_, ?_⟩
    · rw [hinsert_eq]; exact ha_int.add hs_int
    · filter_upwards [hadd, hs_ae] with ω h1 h2
      simp only [Finset.sum_insert ha]
      change μ[(f a) + (fun ω' ↦ ∑ i ∈ s, f i ω') | m] ω = _
      rw [h1, Pi.add_apply, h2]

private lemma integral_finset_sum_vec {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma condExp_add_hsMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {d : Type*} [Fintype d] [DecidableEq d]
    {f : 𝒳 → HSMatrix d} (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) (t : ℕ) :
    μ[fun ω ↦ f (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂(P ^ 1) (X t ω) := by
  classical
  have hX_meas : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  obtain ⟨B, hB⟩ := hb
  set B₀ := max B 0
  have hB0 : 0 ≤ B₀ := le_max_right B 0
  let Eij (i j : d) : HSMatrix d := ⟨Matrix.single i j 1⟩
  have hdecomp (M : HSMatrix d) :
      M = ∑ i : d, ∑ j : d,
        ((M.toMatrix i j).re • Eij i j +
          (M.toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) := by
    refine HSMatrix.ext (Matrix.ext fun i' j' ↦ ?_)
    simp [Eij, HSMatrix.toMatrix_sum, HSMatrix.toMatrix_add, HSMatrix.toMatrix_smul,
      Matrix.single, ite_and, Matrix.sum_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Complex.re_add_im]
  have hentry_le (i j : d) (x : 𝒳) : ‖(f x).toMatrix i j‖ ≤ B₀ := by
    have hc1 : ‖entryCLM d i j‖ ≤ 1 := norm_entryCLM_le d i j
    calc
      ‖(f x).toMatrix i j‖ = ‖entryCLM d i j (f x)‖ := by rw [entryCLM_apply]
      _ ≤ ‖entryCLM d i j‖ * ‖f x‖ := (entryCLM d i j).le_opNorm _
      _ ≤ 1 * B₀ := mul_le_mul hc1 ((hB x).trans (le_max_left B 0)) (norm_nonneg _) zero_le_one
      _ = B₀ := one_mul _
  have hre_int (i j : d) :
      Integrable (fun ω ↦ ((f (X (t + 1) ω)).toMatrix i j).re • Eij i j) μ := by
    simp_rw [← entryCLM_apply]
    exact ⟨(((Complex.measurable_re.comp ((entryCLM d i j).continuous.measurable.comp hf)).comp
      (hX_meas (t + 1))).smul measurable_const).aestronglyMeasurable,
      .of_bounded (C := B₀ * ‖Eij i j‖) (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, entryCLM_apply]
        exact mul_le_mul_of_nonneg_right
          ((Complex.abs_re_le_norm _).trans (hentry_le i j _)) (norm_nonneg (Eij i j)))⟩
  have him_int (i j : d) :
      Integrable (fun ω ↦ ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) μ := by
    simp_rw [← entryCLM_apply]
    exact ⟨(((Complex.measurable_im.comp ((entryCLM d i j).continuous.measurable.comp hf)).comp
      (hX_meas (t + 1))).smul measurable_const).aestronglyMeasurable,
      .of_bounded (C := B₀ * ‖(Complex.I : ℂ) • Eij i j‖) (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, entryCLM_apply]
        exact mul_le_mul_of_nonneg_right
          ((Complex.abs_im_le_norm _).trans (hentry_le i j _))
          (norm_nonneg ((Complex.I : ℂ) • Eij i j)))⟩
  have hre_term (i j : d) :
      μ[fun ω ↦ ((f (X (t + 1) ω)).toMatrix i j).re • Eij i j | ℱ t] =ᵐ[μ]
        fun ω ↦ (∫ y, ((f y).toMatrix i j).re ∂(P ^ 1) (X t ω)) • Eij i j := by
    let fre : 𝒳 → ℝ := fun x ↦ ((f x).toMatrix i j).re
    have hm_re : Measurable fre := by
      simp_rw [fre, ← entryCLM_apply]
      exact Complex.measurable_re.comp ((entryCLM d i j).continuous.measurable.comp hf)
    have hb_re : ∀ x, ‖fre x‖ ≤ B₀ := fun x ↦
      (Complex.abs_re_le_norm _).trans (hentry_le i j x)
    have hint_re : Integrable (fun ω ↦ fre (X (t + 1) ω)) μ :=
      ⟨(hm_re.comp (hX_meas (t + 1))).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ hb_re _)⟩
    have h1 := condExp_comp_clm (ℱ t) (ℱ.le t)
      (ContinuousLinearMap.toSpanSingleton ℝ (Eij i j)) hint_re
    have h2 := hMC.condExp_add (f := fre) t 1 hm_re ⟨B₀, hb_re⟩
    filter_upwards [h1, h2] with ω hω1 hω2
    dsimp only [ContinuousLinearMap.toSpanSingleton_apply] at hω1 ⊢
    rw [hω1, hω2]
  have him_term (i j : d) :
      μ[fun ω ↦ ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j) | ℱ t] =ᵐ[μ]
        fun ω ↦ (∫ y, ((f y).toMatrix i j).im ∂(P ^ 1) (X t ω)) • ((Complex.I : ℂ) • Eij i j) := by
    let fim : 𝒳 → ℝ := fun x ↦ ((f x).toMatrix i j).im
    have hm_im : Measurable fim := by
      simp_rw [fim, ← entryCLM_apply]
      exact Complex.measurable_im.comp ((entryCLM d i j).continuous.measurable.comp hf)
    have hb_im : ∀ x, ‖fim x‖ ≤ B₀ := fun x ↦
      (Complex.abs_im_le_norm _).trans (hentry_le i j x)
    have hint_im : Integrable (fun ω ↦ fim (X (t + 1) ω)) μ :=
      ⟨(hm_im.comp (hX_meas (t + 1))).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ hb_im _)⟩
    have h1 := condExp_comp_clm (ℱ t) (ℱ.le t)
      (ContinuousLinearMap.toSpanSingleton ℝ ((Complex.I : ℂ) • Eij i j)) hint_im
    have h2 := hMC.condExp_add (f := fim) t 1 hm_im ⟨B₀, hb_im⟩
    filter_upwards [h1, h2] with ω hω1 hω2
    dsimp only [ContinuousLinearMap.toSpanSingleton_apply] at hω1 ⊢
    rw [hω1, hω2]
  have hsum_out := (condExp_finset_sum_ae (ℱ t) (ℱ.le t) Finset.univ
    (fun (i : d) (ω : Ω) ↦ ∑ j : d,
      (((f (X (t + 1) ω)).toMatrix i j).re • Eij i j +
        ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)))
    (fun i _ ↦ (condExp_finset_sum_ae (ℱ t) (ℱ.le t) Finset.univ
      (fun (j : d) (ω : Ω) ↦
        (((f (X (t + 1) ω)).toMatrix i j).re • Eij i j +
          ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)))
      (fun j _ ↦ (hre_int i j).add (him_int i j))).1)).2
  have hsum_in (i : d) := (condExp_finset_sum_ae (ℱ t) (ℱ.le t) Finset.univ
    (fun (j : d) (ω : Ω) ↦
      (((f (X (t + 1) ω)).toMatrix i j).re • Eij i j +
        ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)))
    (fun j _ ↦ (hre_int i j).add (him_int i j))).2
  have hpair (i j : d) :
      μ[fun ω ↦ ((f (X (t + 1) ω)).toMatrix i j).re • Eij i j +
          ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j) | ℱ t] =ᵐ[μ]
        fun ω ↦ ∫ y, (((f y).toMatrix i j).re • Eij i j +
          ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ∂(P ^ 1) (X t ω) := by
    have hadd := condExp_add (hre_int i j) (him_int i j) (ℱ t)
    filter_upwards [hadd, hre_term i j, him_term i j] with ω ha hr hi
    have hre_y : Integrable (fun y ↦ ((f y).toMatrix i j).re • Eij i j) ((P ^ 1) (X t ω)) := by
      simp_rw [← entryCLM_apply]
      exact ⟨(((Complex.measurable_re.comp ((entryCLM d i j).continuous.measurable.comp hf)).smul
        measurable_const)).aestronglyMeasurable,
        .of_bounded (C := B₀ * ‖Eij i j‖) (Eventually.of_forall fun y ↦ by
          rw [norm_smul, Real.norm_eq_abs, entryCLM_apply]
          exact mul_le_mul_of_nonneg_right
            ((Complex.abs_re_le_norm _).trans (hentry_le i j y)) (norm_nonneg (Eij i j)))⟩
    have him_y :
        Integrable (fun y ↦ ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j))
          ((P ^ 1) (X t ω)) := by
      simp_rw [← entryCLM_apply]
      exact ⟨(((Complex.measurable_im.comp ((entryCLM d i j).continuous.measurable.comp hf)).smul
        measurable_const)).aestronglyMeasurable,
        .of_bounded (C := B₀ * ‖(Complex.I : ℂ) • Eij i j‖) (Eventually.of_forall fun y ↦ by
          rw [norm_smul, Real.norm_eq_abs, entryCLM_apply]
          exact mul_le_mul_of_nonneg_right
            ((Complex.abs_im_le_norm _).trans (hentry_le i j y))
            (norm_nonneg ((Complex.I : ℂ) • Eij i j)))⟩
    change μ[(fun ω' ↦ ((f (X (t + 1) ω')).toMatrix i j).re • Eij i j) +
        (fun ω' ↦ ((f (X (t + 1) ω')).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) | ℱ t] ω = _
    rw [ha, Pi.add_apply, hr, hi, integral_add hre_y him_y, integral_smul_const,
      integral_smul_const]
  have hfun_eq : (fun ω ↦ f (X (t + 1) ω)) = fun ω ↦ ∑ i : d, ∑ j : d,
      (((f (X (t + 1) ω)).toMatrix i j).re • Eij i j +
        ((f (X (t + 1) ω)).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) :=
    funext fun ω ↦ hdecomp (f (X (t + 1) ω))
  rw [hfun_eq]
  have hall_in : ∀ᵐ ω ∂μ, ∀ i : d,
      μ[fun ω' ↦ ∑ j : d,
        (((f (X (t + 1) ω')).toMatrix i j).re • Eij i j +
          ((f (X (t + 1) ω')).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) | ℱ t] ω =
        ∑ j : d, μ[fun ω' ↦
          (((f (X (t + 1) ω')).toMatrix i j).re • Eij i j +
            ((f (X (t + 1) ω')).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) | ℱ t] ω :=
    ae_all_iff.mpr fun i ↦ hsum_in i
  have hall_pair : ∀ᵐ ω ∂μ, ∀ i j : d,
      μ[fun ω' ↦
        (((f (X (t + 1) ω')).toMatrix i j).re • Eij i j +
          ((f (X (t + 1) ω')).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) | ℱ t] ω =
        ∫ y, (((f y).toMatrix i j).re • Eij i j +
          ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ∂(P ^ 1) (X t ω) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair i j
  filter_upwards [hsum_out, hall_in, hall_pair] with ω ho hin hp
  rw [ho]
  have hsum_y_out : (∑ i : d, ∑ j : d,
      ∫ y, (((f y).toMatrix i j).re • Eij i j +
        ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ∂(P ^ 1) (X t ω)) =
      ∫ y, ∑ i : d, ∑ j : d,
        (((f y).toMatrix i j).re • Eij i j +
          ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ∂(P ^ 1) (X t ω) := by
    have hint_j (i j : d) :
        Integrable (fun y ↦ ((f y).toMatrix i j).re • Eij i j +
          ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ((P ^ 1) (X t ω)) := by
      have hpt (y : 𝒳) :
          ‖((f y).toMatrix i j).re • Eij i j +
            ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)‖ ≤
            B₀ * ‖Eij i j‖ + B₀ * ‖(Complex.I : ℂ) • Eij i j‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            ((Complex.abs_re_le_norm _).trans (hentry_le i j y)) (norm_nonneg (Eij i j))
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            ((Complex.abs_im_le_norm _).trans (hentry_le i j y))
            (norm_nonneg ((Complex.I : ℂ) • Eij i j))
      simp_rw [← entryCLM_apply] at hpt ⊢
      exact ⟨((((Complex.measurable_re.comp ((entryCLM d i j).continuous.measurable.comp hf)).smul
        measurable_const).add
        ((Complex.measurable_im.comp ((entryCLM d i j).continuous.measurable.comp hf)).smul
        measurable_const))).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall hpt)⟩
    exact ((integral_finset_sum_vec Finset.univ _ fun i _ ↦
      (integral_finset_sum_vec Finset.univ _ fun j _ ↦ hint_j i j).1).2.trans
      (Finset.sum_congr rfl fun i _ ↦
        (integral_finset_sum_vec Finset.univ _ fun j _ ↦ hint_j i j).2)).symm
  calc
    (∑ i : d, μ[fun ω' ↦ ∑ j : d,
        (((f (X (t + 1) ω')).toMatrix i j).re • Eij i j +
          ((f (X (t + 1) ω')).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) | ℱ t] ω) =
        ∑ i : d, ∑ j : d, ∫ y, (((f y).toMatrix i j).re • Eij i j +
          ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ∂(P ^ 1) (X t ω) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hin i]
      exact Finset.sum_congr rfl fun j _ ↦ hp i j
    _ = ∫ y, ∑ i : d, ∑ j : d,
          (((f y).toMatrix i j).re • Eij i j +
            ((f y).toMatrix i j).im • ((Complex.I : ℂ) • Eij i j)) ∂(P ^ 1) (X t ω) :=
      hsum_y_out
    _ = ∫ y, f y ∂(P ^ 1) (X t ω) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ (hdecomp (f y)).symm)

private lemma condExp_matrixFkStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {d : Type*} [Fintype d] [DecidableEq d]
    {F : ℕ → 𝒳 → Matrix d d ℂ} (hF : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hb : ∀ t, ∃ C : ℝ, ∀ x, ‖F t x‖ ≤ C) (φ θ : ℝ) (t k : ℕ) :
    μ[fun ω ↦ stepExpProd X F φ θ t (k + 1) ω * star (stepExpProd X F φ θ t (k + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ matrixFkStep P F φ θ t k (X t ω) := by
  have hX_meas : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  let evalBilin : (HSMatrix d →L[ℂ] HSMatrix d) →L[ℝ] HSMatrix d →L[ℝ] HSMatrix d :=
    LinearMap.mkContinuous₂
      { toFun := fun A ↦ A.restrictScalars ℝ, map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun A Z ↦ by rw [one_mul]; exact A.le_opNorm Z
  induction k generalizing t with
  | zero =>
    obtain ⟨hm, B, hB⟩ := matrixFkStep_measurable_and_bounded P hF hb φ θ t 0
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ matrixFkStep P F φ θ t 0 (X t ω)) :=
      (hm.comp (hMC.adapted t)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ matrixFkStep P F φ θ t 0 (X t ω)) μ :=
      ⟨(hsm.mono (ℱ.le t)).aestronglyMeasurable, .of_bounded (Eventually.of_forall fun ω ↦ hB _)⟩
    have heq : (fun ω ↦ stepExpProd X F φ θ t 1 ω * star (stepExpProd X F φ θ t 1 ω)) =
        fun ω ↦ matrixFkStep P F φ θ t 0 (X t ω) := by
      funext ω; rw [stepExpProd_succ]
      simp [stepExpProd, stepQuadOp, star_mul, matrixFkStep, mul_assoc]
    rw [heq]; exact (condExp_of_stronglyMeasurable (ℱ.le t) hsm hint).eventuallyEq
  | succ k ih =>
    obtain ⟨hm_next, B_next, hB_next⟩ :=
      matrixFkStep_measurable_and_bounded P hF hb φ θ (t + 1) k
    obtain ⟨M_cur, hM_cur⟩ := bounded_halfStepMat (hb t) φ θ
    set M₀ := max M_cur 0
    have hBm0 : Measurable (fun x ↦ halfStepMat (F t x) φ θ) :=
      measurable_halfStepMat (hF t) φ θ
    have hL1_sm : StronglyMeasurable[ℱ t] (fun ω ↦
        (twoSidedMulBilin d) (halfStepMat (F t (X t ω)) φ θ * halfStepMat (F t (X t ω)) φ θ)) :=
      (twoSidedMulBilin d).continuous.comp_stronglyMeasurable
        (((hBm0.mul hBm0).comp (hMC.adapted t)).stronglyMeasurable)
    have hL2_sm : StronglyMeasurable[ℱ t] (fun ω ↦
        star (halfStepMat (F t (X t ω)) φ θ) * star (halfStepMat (F t (X t ω)) φ θ)) :=
      (((continuous_star.measurable.comp hBm0).mul
        (continuous_star.measurable.comp hBm0)).comp (hMC.adapted t)).stronglyMeasurable
    have hL_sm : StronglyMeasurable[ℱ t] (fun ω ↦ stepQuadOp (F t (X t ω)) φ θ) := by
      simp_rw [stepQuadOp, ← twoSidedMulBilin_apply]
      exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hL1_sm.prodMk hL2_sm)
    have hL_bound : ∀ ω, ‖stepQuadOp (F t (X t ω)) φ θ‖ ≤ M₀ ^ 4 := fun ω ↦
      norm_stepQuadOp_le (le_max_right M_cur 0) ((hM_cur (X t ω)).trans (le_max_left M_cur 0))
    let Tail (ω : Ω) : HSMatrix d :=
      stepExpProd X F φ θ (t + 1) (k + 1) ω * star (stepExpProd X F φ θ (t + 1) (k + 1) ω)
    have hsplit : (fun ω ↦ stepExpProd X F φ θ t (k + 2) ω *
        star (stepExpProd X F φ θ t (k + 2) ω)) =
        fun ω ↦ evalBilin (stepQuadOp (F t (X t ω)) φ θ) (Tail ω) := by
      funext ω; rw [stepExpProd_succ X F φ θ t (k + 1)]
      change _ = stepQuadOp (F t (X t ω)) φ θ (Tail ω)
      simp only [star_mul, Tail, stepQuadOp, twoSidedMulCLM_apply, mul_assoc]
    obtain ⟨hW_meas, BW, hBW0, hBW⟩ :=
      stepProd_measurable_and_bounded hX_meas hF hb φ θ (t + 1) (k + 1)
    have hTail_int : Integrable Tail μ :=
      ⟨(hW_meas.mul (continuous_star.measurable.comp hW_meas)).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ (norm_mul_le _ _).trans (by
          rw [HSMatrix.norm_star]; exact mul_le_mul (hBW ω) (hBW ω) (norm_nonneg _) hBW0))⟩
    have hpull1 := condExp_stronglyMeasurable_bilin_of_bound evalBilin (ℱ.le (t + 1))
      (hL_sm.mono (ℱ.mono (Nat.le_succ t))) hTail_int (M₀ ^ 4) (Eventually.of_forall hL_bound)
    have htower := condExp_condExp_of_le (μ := μ) (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1))
      (f := fun ω ↦ evalBilin (stepQuadOp (F t (X t ω)) φ θ) (Tail ω))
    have hfk_int : Integrable (fun ω ↦ matrixFkStep P F φ θ (t + 1) k (X (t + 1) ω)) μ :=
      ⟨(hm_next.comp (hX_meas (t + 1))).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ hB_next _)⟩
    have hpull2 := condExp_stronglyMeasurable_bilin_of_bound evalBilin (ℱ.le t)
      hL_sm hfk_int (M₀ ^ 4) (Eventually.of_forall hL_bound)
    have hmarkov := condExp_add_hsMatrix hMC hm_next ⟨B_next, hB_next⟩ t
    rw [hsplit]
    refine htower.symm.trans ((condExp_congr_ae ?_).trans (hpull2.trans ?_))
    · filter_upwards [hpull1, ih (t + 1)] with ω h1 h2; rw [h1, h2]
    · filter_upwards [hmarkov] with ω hmω
      change stepQuadOp (F t (X t ω)) φ θ
        (μ[fun ω' ↦ matrixFkStep P F φ θ (t + 1) k (X (t + 1) ω') | ℱ t] ω) = _
      simp only [hmω, pow_one, matrixFkStep]

private def matrixFkOpFrom {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (φ θ : ℝ) : ℕ → ℕ → LiftedL2 d π →L[ℂ] LiftedL2 d π
  | _, 0 => 1
  | t₀, 1 =>
    halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
      halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
  | t₀, n + 2 =>
    halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
      halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
      liftedMarkovOp d P π hπ *
      matrixFkOpFrom P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound) φ θ (t₀ + 1) (n + 1)

private lemma matrixFkOpFrom_liftedConstId_ae_eq {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (φ θ : ℝ) (t₀ k : ℕ) :
    (matrixFkOpFrom P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound) φ θ t₀ (k + 1)
      (liftedConstId d π) : 𝒳 → HSMatrix d) =ᵐ[π]
      fun x ↦ matrixFkStep P F φ θ t₀ k x := by
  induction k generalizing t₀ with
  | zero =>
    rw [matrixFkOpFrom]
    set E := halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    change (E (E (liftedConstId d π)) : 𝒳 → HSMatrix d) =ᵐ[π] _
    filter_upwards [halfStepOp_ae_eq d π F t₀ φ θ (E (liftedConstId d π)),
      halfStepOp_ae_eq d π F t₀ φ θ (liftedConstId d π),
      liftedConstId_ae_eq d π] with x hx1 hx2 hxid
    dsimp only [E] at hx1 hx2 ⊢; rw [hx1, hx2, hxid]
    simp only [matrixFkStep, stepQuadOp_apply]
  | succ k ih =>
    rw [matrixFkOpFrom]
    set E := halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    set v := matrixFkOpFrom P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
      φ θ (t₀ + 1) (k + 1) (liftedConstId d π)
    obtain ⟨hm_next, B_next, hB_next⟩ := matrixFkStep_measurable_and_bounded P hF_meas hF_bound
      φ θ (t₀ + 1) k
    have hae_comp : (v : 𝒳 → HSMatrix d) =ᵐ[P ∘ₘ π]
        fun x' ↦ matrixFkStep P F φ θ (t₀ + 1) k x' := by
      have hdef : P ∘ₘ π = π := hπ.def; rw [hdef]; exact ih (t₀ + 1)
    have hint_fk : Integrable (matrixFkStep P F φ θ (t₀ + 1) k) (P ∘ₘ π) :=
      integrable_comp_of_inv hπ
        ⟨hm_next.aestronglyMeasurable, .of_bounded (Eventually.of_forall hB_next)⟩
    change (E (E (liftedMarkovOp d P π hπ v)) : 𝒳 → HSMatrix d) =ᵐ[π] _
    filter_upwards [halfStepOp_ae_eq d π F t₀ φ θ (E (liftedMarkovOp d P π hπ v)),
      halfStepOp_ae_eq d π F t₀ φ θ (liftedMarkovOp d P π hπ v),
      liftedMarkovOp_ae_eq d P π hπ v, Measure.ae_ae_of_ae_comp hae_comp,
      Measure.ae_integrable_of_integrable_comp hint_fk] with x hx1 hx2 hPx hvx _
    dsimp only [E] at hx1 hx2 ⊢; rw [hx1, hx2, hPx, integral_congr_ae hvx]
    simp only [matrixFkStep, stepQuadOp_apply]

private def matrixContractedTailOp {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (φ θ lam : ℝ) : ℕ → ℕ → LiftedL2 d π →L[ℂ] LiftedL2 d π
  | _, 0 => 1
  | t₀, k + 1 =>
    (halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
      liftedLeonPerronSqrt d π lam *
      liftedContractionFactorOp d P π hπ lam *
      liftedLeonPerronSqrt d π lam *
      halfStepOp d π F (t₀ + 1) φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)) *
      matrixContractedTailOp P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
        φ θ lam (t₀ + 1) k

private lemma matrixFkOpFrom_eq_split {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (φ θ lam : ℝ) (h0 : 0 ≤ lam)
    (hlam : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam) (t₀ k : ℕ) :
    matrixFkOpFrom P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound) φ θ t₀ (k + 1) =
      halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
        matrixContractedTailOp P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
          φ θ lam t₀ k *
        halfStepOp d π F (t₀ + k) φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) := by
  have hP := liftedMarkovOp_eq_leonPerronSqrt_mul_contractionFactorOp d P π hπ h0 hlam
  induction k generalizing t₀ with
  | zero => simp [matrixFkOpFrom, matrixContractedTailOp]
  | succ k ih =>
    rw [matrixFkOpFrom, matrixContractedTailOp, ih (t₀ + 1), hP]
    have hid : t₀ + (k + 1) = (t₀ + 1) + k := by omega
    simp only [mul_assoc, hid]

private lemma norm_halfStep_leonPerronSqrt_sq {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ lam : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (hF_herm : ∀ x, (F t x).IsHermitian) (h0 : 0 ≤ lam) :
    let E := halfStepOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    let Q_half := liftedLeonPerronSqrt d π lam
    let M_half := stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound)
    ‖E * Q_half‖ ^ 2 = ‖M_half * liftedLeonPerronOp d π lam * M_half‖ ∧
      ‖Q_half * E‖ ^ 2 = ‖M_half * liftedLeonPerronOp d π lam * M_half‖ := by
  intro E Q_half M_half
  have hQ_sa : ContinuousLinearMap.adjoint Q_half = Q_half :=
    (isSelfAdjoint_liftedLeonPerronSqrt d π lam).adjoint_eq
  have hM_sa : ContinuousLinearMap.adjoint M_half = M_half :=
    (isSelfAdjoint_stepExpMulOp d π F t φ (θ / 2) hF_herm).adjoint_eq
  have hnorm_sq_adj (A : LiftedL2 d π →L[ℂ] LiftedL2 d π) :
      ‖A‖ ^ 2 = ‖ContinuousLinearMap.adjoint A * A‖ ∧
        ‖A‖ ^ 2 = ‖A * ContinuousLinearMap.adjoint A‖ := by
    refine ⟨?_, ?_⟩
    · rw [sq]; exact (ContinuousLinearMap.norm_adjoint_comp_self A).symm
    · have h3 := ContinuousLinearMap.norm_adjoint_comp_self (ContinuousLinearMap.adjoint A)
      rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at h3
      rw [sq]; exact h3.symm
  have hC_eq : ‖Q_half * stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
      Q_half‖ = ‖M_half * liftedLeonPerronOp d π lam * M_half‖ := by
    have h1 : Q_half * stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
        Q_half = ContinuousLinearMap.adjoint (M_half * Q_half) * (M_half * Q_half) := by
      change _ = ContinuousLinearMap.adjoint (M_half ∘L Q_half) * (M_half * Q_half)
      rw [ContinuousLinearMap.adjoint_comp, hQ_sa, hM_sa, ← stepExpMulOp_half_mul_self d π F t φ θ]
      change Q_half * ((M_half * M_half) * Q_half) = (Q_half * M_half) * (M_half * Q_half)
      simp only [mul_assoc]
    have h2 : M_half * liftedLeonPerronOp d π lam * M_half =
        (M_half * Q_half) * ContinuousLinearMap.adjoint (M_half * Q_half) := by
      change _ = (M_half * Q_half) * ContinuousLinearMap.adjoint (M_half ∘L Q_half)
      rw [ContinuousLinearMap.adjoint_comp, hQ_sa, hM_sa,
        ← liftedLeonPerronSqrt_mul_liftedLeonPerronSqrt d π h0]
      change M_half * ((Q_half * Q_half) * M_half) = (M_half * Q_half) * (Q_half * M_half)
      simp only [mul_assoc]
    rw [h1, h2, ← (hnorm_sq_adj (M_half * Q_half)).1, ← (hnorm_sq_adj (M_half * Q_half)).2]
  refine ⟨?_, ?_⟩
  · have hadj : ContinuousLinearMap.adjoint (E * Q_half) * (E * Q_half) =
        Q_half * stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) * Q_half := by
      change ContinuousLinearMap.adjoint (E ∘L Q_half) * (E * Q_half) = _
      rw [ContinuousLinearMap.adjoint_comp, hQ_sa]
      calc
        Q_half * ContinuousLinearMap.adjoint E * (E * Q_half) =
            Q_half * (ContinuousLinearMap.adjoint E * E) * Q_half := by simp only [mul_assoc]
        _ = Q_half * stepExpMulOp d π F t φ θ
              (hF_meas := hF_meas) (hF_bound := hF_bound) * Q_half := by
          rw [halfStepOp_adjoint_mul_self d π F t φ θ hF_herm]
    rw [(hnorm_sq_adj (E * Q_half)).1, hadj, hC_eq]
  · have hadj : (Q_half * E) * ContinuousLinearMap.adjoint (Q_half * E) =
        Q_half * stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) * Q_half := by
      change (Q_half * E) * ContinuousLinearMap.adjoint (Q_half ∘L E) = _
      rw [ContinuousLinearMap.adjoint_comp, hQ_sa]
      calc
        (Q_half * E) * (ContinuousLinearMap.adjoint E * Q_half) =
            Q_half * (E * ContinuousLinearMap.adjoint E) * Q_half := by simp only [mul_assoc]
        _ = Q_half * stepExpMulOp d π F t φ θ
              (hF_meas := hF_meas) (hF_bound := hF_bound) * Q_half := by
          rw [halfStepOp_mul_adjoint d π F t φ θ hF_herm]
    rw [(hnorm_sq_adj (Q_half * E)).2, hadj, hC_eq]

private lemma norm_matrixContractedTailOp_sq_le {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (hF_herm : ∀ s x, (F s x).IsHermitian)
    (φ θ lam : ℝ) (h0 : 0 ≤ lam)
    (hlam : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam) (t₀ k : ℕ) :
    let C (s : ℕ) :=
      ‖stepExpMulOp d π F s φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) *
        liftedLeonPerronOp d π lam *
        stepExpMulOp d π F s φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound)‖
    ‖matrixContractedTailOp P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
        φ θ lam t₀ k‖ ^ 2 ≤
      ∏ s ∈ Finset.range k, (C (t₀ + s) * C (t₀ + s + 1)) := by
  intro C
  have hK : ‖liftedContractionFactorOp d P π hπ lam‖ ≤ 1 :=
    norm_liftedContractionFactorOp_le_one d P π hπ h0 hlam
  induction k generalizing t₀ with
  | zero =>
    simp only [matrixContractedTailOp, Finset.range_zero, Finset.prod_empty]
    have h1 : ‖(1 : LiftedL2 d π →L[ℂ] LiftedL2 d π)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    nlinarith [norm_nonneg (1 : LiftedL2 d π →L[ℂ] LiftedL2 d π)]
  | succ k ih =>
    rw [matrixContractedTailOp, Finset.prod_range_succ', Nat.add_zero]
    set E₀ := halfStepOp d π F t₀ φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    set E₁ := halfStepOp d π F (t₀ + 1) φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    set Q_half := liftedLeonPerronSqrt d π lam
    set K := liftedContractionFactorOp d P π hπ lam
    set T := matrixContractedTailOp P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
      φ θ lam (t₀ + 1) k
    have hstep_norm : ‖E₀ * Q_half * K * Q_half * E₁‖ ≤ ‖E₀ * Q_half‖ * ‖Q_half * E₁‖ := by
      calc
        ‖E₀ * Q_half * K * Q_half * E₁‖ = ‖(E₀ * Q_half) * K * (Q_half * E₁)‖ := by
          simp only [mul_assoc]
        _ ≤ (‖E₀ * Q_half‖ * ‖K‖) * ‖Q_half * E₁‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (‖E₀ * Q_half‖ * 1) * ‖Q_half * E₁‖ := by gcongr
        _ = ‖E₀ * Q_half‖ * ‖Q_half * E₁‖ := by rw [mul_one]
    have hprod_idx : ∏ s ∈ Finset.range k, (C (t₀ + (s + 1)) * C (t₀ + (s + 1) + 1)) =
        ∏ s ∈ Finset.range k, (C ((t₀ + 1) + s) * C ((t₀ + 1) + s + 1)) :=
      Finset.prod_congr rfl fun s _ ↦ by
        have hid : t₀ + (s + 1) = (t₀ + 1) + s := by omega
        simp only [hid]
    rw [hprod_idx, mul_comm]
    calc
      ‖E₀ * Q_half * K * Q_half * E₁ * T‖ ^ 2 ≤
          ((‖E₀ * Q_half‖ * ‖Q_half * E₁‖) * ‖T‖) ^ 2 := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hstep_norm (norm_nonneg _))
      _ = ‖E₀ * Q_half‖ ^ 2 * ‖Q_half * E₁‖ ^ 2 * ‖T‖ ^ 2 := by ring
      _ ≤ C t₀ * C (t₀ + 1) * ∏ s ∈ Finset.range k, (C ((t₀ + 1) + s) * C ((t₀ + 1) + s + 1)) := by
        rw [(norm_halfStep_leonPerronSqrt_sq π F t₀ φ θ lam (hF_herm t₀) h0).1,
          (norm_halfStep_leonPerronSqrt_sq π F (t₀ + 1) φ θ lam (hF_herm (t₀ + 1)) h0).2]
        exact mul_le_mul_of_nonneg_left (ih (t₀ + 1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma telescoping_sq_prod (d : ℝ) (c : ℕ → ℝ) (k : ℕ) :
    (d * c 1) * (∏ s ∈ Finset.range k, (c (1 + s) * c (1 + s + 1))) * (d * c (1 + k)) =
      (d * ∏ t ∈ Finset.range (k + 1), c (t + 1)) ^ 2 := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ (n := k + 1)]
    have hid1 : 1 + (k + 1) = (k + 1) + 1 := by omega
    have hid2 : 1 + k = k + 1 := by omega
    calc
      (d * c 1) * ((∏ s ∈ Finset.range k, (c (1 + s) * c (1 + s + 1))) *
          (c (1 + k) * c (1 + k + 1))) * (d * c (1 + (k + 1))) =
          ((d * c 1) * (∏ s ∈ Finset.range k, (c (1 + s) * c (1 + s + 1))) * (d * c (1 + k))) *
            (c ((k + 1) + 1) * c ((k + 1) + 1)) := by rw [hid1, hid2]; ring
      _ = (d * ((∏ t ∈ Finset.range (k + 1), c (t + 1)) * c ((k + 1) + 1))) ^ 2 := by
        rw [ih]; ring

/-- Operator-product bound (`\label{lem:matrix-op-bound}`): for any stationary Markov chain
`(X_t)` with invariant probability measure `π`, any `lam ≥ ‖P̃ - Π‖` with `0 ≤ lam`, and any
Hermitian matrix-valued observables `F_t`, the noncommutative moment generating function
`ℳ_φ(θ)` is bounded by `d ∏_{t=1}^n ‖M_{t,φ}(θ)^{1/2} Q_λ M_{t,φ}(θ)^{1/2}‖`
(`main.tex`, lines 729–736). -/
theorem matrix_operator_product_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam)
    (hlam : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam)
    (hp0 : μ.map (X 0) = π)
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F t x).IsHermitian)
    (hF_bound : ∀ t, ∃ C : ℝ, ∀ x, ‖F t x‖ ≤ C)
    (φ θ : ℝ) (n : ℕ) :
    noncommMGF μ d X F φ θ n ≤
      (Fintype.card d : ℝ) * ∏ t ∈ Finset.range n,
        ‖stepExpMulOp d π F (t + 1) φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) *
          liftedLeonPerronOp d π lam *
          stepExpMulOp d π F (t + 1) φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound)‖ := by
  have hX_meas : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  rw [noncommMGF_def]
  cases n with
  | zero => simp [probReal_univ]
  | succ k =>
    have hnorm_inner : (fun ω ↦ ‖(List.ofFn fun t : Fin (k + 1) ↦
        NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
          (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2) =
        fun ω ↦ (inner ℂ (1 : HSMatrix d)
          (stepExpProd X F φ θ 1 (k + 1) ω * star (stepExpProd X F φ θ 1 (k + 1) ω))).re := by
      ext ω
      have hlist : (List.ofFn fun t : Fin (k + 1) ↦
          NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
            (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod =
          stepExpProd X F φ θ 1 (k + 1) ω := by
        have hfn : (fun t : Fin (k + 1) ↦
            NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
              (⟨F ((t : ℕ) + 1) (X ((t : ℕ) + 1) ω)⟩ : HSMatrix d))) =
            fun t : Fin (k + 1) ↦
              NormedSpace.exp (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
                (⟨F (1 + t) (X (1 + t) ω)⟩ : HSMatrix d)) := by
          funext s
          have hid : (s : ℕ) + 1 = 1 + s := Nat.add_comm _ 1
          simp only [hid]
        simp only [stepExpProd, hfn]
      rw [hlist, ← HSMatrix.inner_mul_right, one_mul, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    obtain ⟨hm_fk, B_fk, hB_fk⟩ := matrixFkStep_measurable_and_bounded P hF_meas hF_bound φ θ 1 k
    obtain ⟨hW_meas, BW, hBW0, hBW⟩ := stepProd_measurable_and_bounded hX_meas hF_meas hF_bound
      φ θ 1 (k + 1)
    have hint_w : Integrable (fun ω ↦
        stepExpProd X F φ θ 1 (k + 1) ω * star (stepExpProd X F φ θ 1 (k + 1) ω)) μ :=
      ⟨(hW_meas.mul (continuous_star.measurable.comp hW_meas)).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ (norm_mul_le _ _).trans (by
          rw [HSMatrix.norm_star]; exact mul_le_mul (hBW ω) (hBW ω) (norm_nonneg _) hBW0))⟩
    let innerOneCLM : HSMatrix d →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun Z ↦ inner ℂ (1 : HSMatrix d) Z
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun r Z ↦ by
            change inner ℂ (1 : HSMatrix d) ((r : ℂ) • Z) = r • inner ℂ (1 : HSMatrix d) Z
            rw [inner_smul_right, Algebra.smul_def]; rfl }
        ‖(1 : HSMatrix d)‖ fun Z ↦ norm_inner_le_norm (1 : HSMatrix d) Z
    have hint_inner : Integrable (fun ω ↦ inner ℂ (1 : HSMatrix d)
        (stepExpProd X F φ θ 1 (k + 1) ω * star (stepExpProd X F φ θ 1 (k + 1) ω))) μ :=
      innerOneCLM.integrable_comp hint_w
    have hcond_re : (∫ ω, (inner ℂ (1 : HSMatrix d)
        (stepExpProd X F φ θ 1 (k + 1) ω * star (stepExpProd X F φ θ 1 (k + 1) ω))).re ∂μ) =
        (inner ℂ (liftedConstId d π)
          (matrixFkOpFrom P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
            φ θ 1 (k + 1) (liftedConstId d π))).re := by
      have hint_ce : ∫ ω, inner ℂ (1 : HSMatrix d)
          (stepExpProd X F φ θ 1 (k + 1) ω * star (stepExpProd X F φ θ 1 (k + 1) ω)) ∂μ =
          ∫ x, inner ℂ (1 : HSMatrix d) (matrixFkStep P F φ θ 1 k x) ∂π := by
        rw [integral_inner hint_w (1 : HSMatrix d), ← integral_condExp (ℱ.le 1),
          integral_congr_ae (condExp_matrixFkStep hMC hF_meas hF_bound φ θ 1 k),
          ← integral_map (hX_meas 1).aemeasurable hm_fk.aestronglyMeasurable,
          map_X_eq_invariant hMC hπ hp0 1,
          integral_inner ⟨hm_fk.aestronglyMeasurable, .of_bounded (Eventually.of_forall hB_fk)⟩
            (1 : HSMatrix d)]
      simp_rw [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm hint_inner, Complex.reCLM_apply, hint_ce,
        inner_liftedConstId_eq_integral,
        integral_congr_ae (matrixFkOpFrom_liftedConstId_ae_eq P π hπ F φ θ 1 k),
        integral_inner ⟨hm_fk.aestronglyMeasurable, .of_bounded (Eventually.of_forall hB_fk)⟩
          (1 : HSMatrix d)]
      rfl
    have hL_nonneg :
        0 ≤ (inner ℂ (liftedConstId d π)
          (matrixFkOpFrom P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
            φ θ 1 (k + 1) (liftedConstId d π))).re := by
      rw [← hcond_re, ← hnorm_inner]; exact integral_nonneg fun _ ↦ sq_nonneg _
    rw [matrixFkOpFrom_eq_split P π hπ F φ θ lam h0 hlam 1 k] at hL_nonneg
    rw [hnorm_inner, hcond_re, matrixFkOpFrom_eq_split P π hπ F φ θ lam h0 hlam 1 k]
    set E₁ := halfStepOp d π F 1 φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    set Eₙ := halfStepOp d π F (1 + k) φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
    set Tail := matrixContractedTailOp P π hπ F (hF_meas := hF_meas) (hF_bound := hF_bound)
      φ θ lam 1 k
    set Q_half := liftedLeonPerronSqrt d π lam
    let C (s : ℕ) : ℝ :=
      ‖stepExpMulOp d π F s φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) *
        liftedLeonPerronOp d π lam *
        stepExpMulOp d π F s φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound)‖
    have hR_nonneg : 0 ≤ (Fintype.card d : ℝ) * ∏ t ∈ Finset.range (k + 1), C (t + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hEnd1 : ‖ContinuousLinearMap.adjoint E₁ (liftedConstId d π)‖ ^ 2 ≤
        (Fintype.card d : ℝ) * C 1 := by
      rw [(liftedLeonPerronSqrt_liftedConstId d π lam).symm]
      change ‖(ContinuousLinearMap.adjoint E₁ * Q_half) (liftedConstId d π)‖ ^ 2 ≤ _
      have hadj_norm : ‖ContinuousLinearMap.adjoint E₁ * Q_half‖ ^ 2 = C 1 := by
        have h1 : ‖ContinuousLinearMap.adjoint E₁ * Q_half‖ ^ 2 =
            ‖ContinuousLinearMap.adjoint (Q_half * E₁)‖ ^ 2 := by
          change ‖ContinuousLinearMap.adjoint E₁ * Q_half‖ ^ 2 =
            ‖ContinuousLinearMap.adjoint (Q_half ∘L E₁)‖ ^ 2
          rw [ContinuousLinearMap.adjoint_comp,
            (isSelfAdjoint_liftedLeonPerronSqrt d π lam).adjoint_eq]; rfl
        rw [h1, LinearIsometryEquiv.norm_map]
        exact (norm_halfStep_leonPerronSqrt_sq π F 1 φ θ lam (hF_herm 1) h0).2
      calc
        ‖(ContinuousLinearMap.adjoint E₁ * Q_half) (liftedConstId d π)‖ ^ 2 ≤
            (‖ContinuousLinearMap.adjoint E₁ * Q_half‖ * ‖liftedConstId d π‖) ^ 2 := by
          gcongr; exact (ContinuousLinearMap.adjoint E₁ * Q_half).le_opNorm _
        _ = (Fintype.card d : ℝ) * C 1 := by rw [← hadj_norm, ← norm_liftedConstId_sq d π]; ring
    have hEnd2 : ‖Eₙ (liftedConstId d π)‖ ^ 2 ≤ (Fintype.card d : ℝ) * C (1 + k) := by
      rw [(liftedLeonPerronSqrt_liftedConstId d π lam).symm]
      change ‖(Eₙ * Q_half) (liftedConstId d π)‖ ^ 2 ≤ _
      have hadj_norm : ‖Eₙ * Q_half‖ ^ 2 = C (1 + k) :=
        (norm_halfStep_leonPerronSqrt_sq π F (1 + k) φ θ lam (hF_herm (1 + k)) h0).1
      calc
        ‖(Eₙ * Q_half) (liftedConstId d π)‖ ^ 2 ≤
            (‖Eₙ * Q_half‖ * ‖liftedConstId d π‖) ^ 2 := by gcongr; exact (Eₙ * Q_half).le_opNorm _
        _ = (Fintype.card d : ℝ) * C (1 + k) := by
          rw [← hadj_norm, ← norm_liftedConstId_sq d π]; ring
    have hTail_sq := norm_matrixContractedTailOp_sq_le P π hπ F
      (hF_meas := hF_meas) (hF_bound := hF_bound) hF_herm φ θ lam h0 hlam 1 k
    have hcs : (inner ℂ (liftedConstId d π) ((E₁ * Tail * Eₙ) (liftedConstId d π))).re ≤
        ‖ContinuousLinearMap.adjoint E₁ (liftedConstId d π)‖ * ‖Tail‖ *
          ‖Eₙ (liftedConstId d π)‖ := by
      change (inner ℂ (liftedConstId d π) (E₁ (Tail (Eₙ (liftedConstId d π))))).re ≤ _
      rw [← ContinuousLinearMap.adjoint_inner_left]
      calc
        (inner ℂ (ContinuousLinearMap.adjoint E₁ (liftedConstId d π))
            (Tail (Eₙ (liftedConstId d π)))).re ≤
            ‖inner ℂ (ContinuousLinearMap.adjoint E₁ (liftedConstId d π))
              (Tail (Eₙ (liftedConstId d π)))‖ := Complex.re_le_norm _
        _ ≤ ‖ContinuousLinearMap.adjoint E₁ (liftedConstId d π)‖ *
              (‖Tail‖ * ‖Eₙ (liftedConstId d π)‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (Tail.le_opNorm _) (norm_nonneg _))
        _ = ‖ContinuousLinearMap.adjoint E₁ (liftedConstId d π)‖ * ‖Tail‖ *
              ‖Eₙ (liftedConstId d π)‖ := by ring
    have hsq_le :
        (inner ℂ (liftedConstId d π) ((E₁ * Tail * Eₙ) (liftedConstId d π))).re ^ 2 ≤
          ((Fintype.card d : ℝ) * ∏ t ∈ Finset.range (k + 1), C (t + 1)) ^ 2 := by
      calc
        (inner ℂ (liftedConstId d π) ((E₁ * Tail * Eₙ) (liftedConstId d π))).re ^ 2 ≤
            (‖ContinuousLinearMap.adjoint E₁ (liftedConstId d π)‖ * ‖Tail‖ *
              ‖Eₙ (liftedConstId d π)‖) ^ 2 := by gcongr
        _ = ‖ContinuousLinearMap.adjoint E₁ (liftedConstId d π)‖ ^ 2 * ‖Tail‖ ^ 2 *
              ‖Eₙ (liftedConstId d π)‖ ^ 2 := by ring
        _ ≤ ((Fintype.card d : ℝ) * C 1) *
              (∏ s ∈ Finset.range k, (C (1 + s) * C (1 + s + 1))) *
              ((Fintype.card d : ℝ) * C (1 + k)) :=
          mul_le_mul (mul_le_mul hEnd1 hTail_sq (sq_nonneg _) (by positivity)) hEnd2
            (sq_nonneg _) (by positivity)
        _ = ((Fintype.card d : ℝ) * ∏ t ∈ Finset.range (k + 1), C (t + 1)) ^ 2 :=
          telescoping_sq_prod (Fintype.card d : ℝ) C k
    nlinarith

end MatrixFeynmanKac

end

end Papers.arxiv_2609_23098
