module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.LocalizedScoreAndDuhamel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second-Moment Duhamel Bridge and Product-Space Energy Bounds

Second-moment Duhamel bridge `duhamelSqVal` ($U_t^{(2)}$), bridge energy decomposition
`bridgeEnergy = psiAComponent + psiBComponent`, level-1 variance control `bridgeEnergy_b_part_le`,
factored continuity and product-space integrability bounds on $[\theta, b] \times \Omega$, and the
product-measure identity `scoreEnergyOn_eq_prod_integral` (`arXiv:2608.15515`, Sections 3 and 4.1),
formalized in Lean with standard Lean axioms.

## Main declarations

- `duhamelSqVal`, `duhamelSqVal_mem_Icc`, `hasDerivAt_duhamelSqVal`: second-moment Duhamel bridge
  $U_t^{(2)}$ and its carr\'e-du-champ energy derivative.
- `abs_perturbGen_duhamelSqVal_le`: pointwise Cauchy–Schwarz bound on
  $\|\mathcal{B}_t U_t^{(2)}(x, y)\|$.
- `psiAComponent`, `psiBComponent`, `bridgeEnergy_eq_psiA_add_psiB`, `bridgeEnergy_b_part_le`:
  splitting of $\Gamma_t$ into $a_t^2$ and $b_t^2$ terms and uniform $\kappa_a / 4$ control on
  the $b_t^2$ term via the biased level-1 inequality.
- `measurable_powerCoupledProcessPre`, `integrable_bridgeEnergy_prod`,
  `integrable_psiAComponent_prod`, `integrable_scoreTerm_prod`,
  `integrable_perturbGen_duhamelSqVal_prod`, `integrable_perturbGen_duhamelVal_prod`,
  `scoreEnergyOn_eq_prod_integral`: measurability and product-measure integrability API.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 3 and 4.1, Proof of Lemma `lem:discrepancy-summary`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set
open CommunicationComplexity (boolSign)

local notation "σ" => CommunicationComplexity.boolSign

section BridgeEnergyBounds

private lemma revFiltration_le_eb (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma continuous_sum_univ_eb {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

lemma exists_bound_clamp_Icc_eb {α : Type*} [Finite α] (a b : ℝ) (f : ℝ → α → ℝ)
    (hf : ∀ y : α, ContinuousOn (fun t ↦ f t y) (Set.Icc a b)) :
    ∃ C, ∀ t y, |if t ∈ Set.Icc a b then f t y else 0| ≤ C := by
  classical
  have := Fintype.ofFinite α
  choose g hg using fun y ↦ isCompact_Icc.exists_bound_of_continuousOn (hf y)
  have hle_fold : ∀ (s : Finset α) (y : α), y ∈ s → g y ≤ s.fold max (0 : ℝ) g := by
    intro s y hy
    induction s using Finset.induction_on with
    | empty => exact absurd hy (Finset.notMem_empty y)
    | @insert z s hz ih =>
      rw [Finset.fold_insert hz]
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact le_max_left _ _
      · exact (ih hys).trans (le_max_right _ _)
  refine ⟨Finset.univ.fold max (0 : ℝ) g, fun t y ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc a b
  · simp only [ht, ↓reduceIte]
    exact (hg y t ht).trans (hle_fold Finset.univ y (Finset.mem_univ y))
  · simp only [ht, ↓reduceIte, abs_zero]
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih => rw [Finset.fold_insert hz]; exact le_max_of_le_right ih

lemma measurable_clamp_Icc_eb {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : ℝ) (f : ℝ → α → ℝ)
    (hf : ∀ y : α, ContinuousOn (fun t ↦ f t y) (Set.Icc a b)) :
    Measurable (fun p : ℝ × α ↦ if p.1 ∈ Set.Icc a b then f p.1 p.2 else 0) := by
  classical
  have := Fintype.ofFinite α
  have hext : ∀ y : α, (fun t : ℝ ↦ if t ∈ Set.Icc a b then f t y else 0) =
      Function.extend Subtype.val ((Set.Icc a b).domRestrict (fun t ↦ f t y))
        (fun _ ↦ 0) := by
    intro y; ext t; by_cases ht : t ∈ Set.Icc a b
    · simp only [ht, ↓reduceIte]
      exact (Subtype.val_injective.extend_apply
        ((Set.Icc a b).domRestrict (fun t ↦ f t y)) (fun _ ↦ 0) ⟨t, ht⟩).symm
    · simp only [ht, ↓reduceIte]
      exact (Function.extend_apply' ((Set.Icc a b).domRestrict (fun t ↦ f t y))
        (fun _ ↦ 0) t fun ⟨x, hxt⟩ ↦ ht (hxt ▸ x.2)).symm
  rw [show (fun p : ℝ × α ↦ if p.1 ∈ Set.Icc a b then f p.1 p.2 else 0) =
      fun p ↦ ∑ y : α, if p.2 = y then (if p.1 ∈ Set.Icc a b then f p.1 y else 0) else 0
      from funext fun ⟨t, y⟩ ↦ by by_cases ht : t ∈ Set.Icc a b <;> simp [ht]]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_const) ?_ measurable_const
  have hext_y := hext y
  change Measurable ((fun t : ℝ ↦ if t ∈ Set.Icc a b then f t y else 0) ∘ Prod.fst)
  rw [hext_y]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp (hf y)).measurable measurable_const).comp
    measurable_fst

private lemma abs_sum_mul_le_sqrt_mul_sqrt_eb {α : Type*} [Fintype α] (w u v : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    |∑ i : α, w i * u i * v i| ≤
      Real.sqrt (∑ i : α, w i * u i ^ 2) * Real.sqrt (∑ i : α, w i * v i ^ 2) := by
  have habs : |∑ i : α, w i * u i * v i| ≤
      ∑ i : α, (Real.sqrt (w i) * |u i|) * (Real.sqrt (w i) * |v i|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hw i),
        show w i * |u i| * |v i| = (Real.sqrt (w i) * Real.sqrt (w i)) * |u i| * |v i| by
          rw [Real.mul_self_sqrt (hw i)]]; ring)
  have hcs := Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ Real.sqrt (w i) * |u i|) (fun i ↦ Real.sqrt (w i) * |v i|))
  have h1 : ∑ i : α, (Real.sqrt (w i) * |u i|) ^ 2 = ∑ i : α, w i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have h2 : ∑ i : α, (Real.sqrt (w i) * |v i|) ^ 2 = ∑ i : α, w i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), h1, h2] at hcs
  exact habs.trans hcs

/-- Second-moment localized Duhamel bridge $U_t^{(2)}(x, y) :=
\sum_{\zeta} H_t^\zeta(x)\,q_t^\zeta(x, y)^2$. -/
@[expose] def duhamelSqVal {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) : ℝ :=
  ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta ^ 2

/-- Definitional unfolding of `duhamelSqVal`. -/
lemma duhamelSqVal_def {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    duhamelSqVal a To T t f φ x y =
      ∑ zeta : Fin n → Bool,
        terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta ^ 2 := rfl

lemma duhamelSqVal_mem_Icc {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    {φ : (Fin n → Bool) → ℝ} (hφ : ∀ z, φ z = 0 ∨ φ z = 1) (x y : Fin n → Bool) :
    duhamelSqVal a To T t f φ x y ∈ Set.Icc (0 : ℝ) 1 := by
  have htT : t ≤ T := by linarith [Real.log_neg ha0 ha1]
  have hH_nn : ∀ zeta, 0 ≤ terminalLikelihood T t f zeta x := fun zeta ↦
    terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT (heatFlow_pos hf (sub_nonneg.mpr htT) x) zeta
  have hq_icc := fun zeta ↦ bridgeVal_mem_Icc hφ ha0 ha1 ht x y zeta
  refine ⟨Finset.sum_nonneg fun zeta _ ↦ mul_nonneg (hH_nn zeta) (sq_nonneg _), ?_⟩
  have hle : (∑ zeta : Fin n → Bool,
      terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta ^ 2) ≤
      ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * 1 := by
    refine Finset.sum_le_sum fun zeta _ ↦ mul_le_mul_of_nonneg_left ?_ (hH_nn zeta)
    have hq0 := (hq_icc zeta).1
    have hq1 := (hq_icc zeta).2
    nlinarith
  simpa [duhamelSqVal_def, sum_terminalLikelihood_eq_one hf htT x] using hle

lemma hasDerivAt_duhamelSqVal {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    HasDerivAt (fun s ↦ duhamelSqVal a To T s f φ x y)
      (-(syncJointGen T t f (duhamelSqVal a To T t f φ) x y) +
        2 * bridgeCoeffA a To t ^ 2 * ∑ zeta : Fin n → Bool,
          terminalLikelihood T t f zeta x * ∑ i : Fin n,
            condEdgeRatio T t zeta i x *
              multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2) t := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  refine (HasDerivAt.fun_sum fun zeta (_ : zeta ∈ Finset.univ) ↦
    (hasDerivAt_terminalLikelihood_add_revGen hf htT.le zeta x).mul
      (hasDerivAt_bridgeVal_sq ha0 ha1 hT ht φ x y zeta)).congr_deriv ?_
  rw [show duhamelSqVal a To T t f φ = fun u v ↦ ∑ zeta : Fin n → Bool,
      terminalLikelihood T t f zeta u * bridgeVal a To t φ u v zeta ^ 2 from
    funext fun u ↦ funext fun v ↦ duhamelSqVal_def a To T t f φ u v,
    syncJointGen_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun zeta _ ↦ ?_
  rw [revGen_def, condSyncGen_def, syncJointGen_def]
  have hsum : (∑ i : Fin n, edgeRatio T t f i x *
      (terminalLikelihood T t f zeta (flipCoord x i) - terminalLikelihood T t f zeta x)) *
      bridgeVal a To t φ x y zeta ^ 2 + terminalLikelihood T t f zeta x * ∑ i : Fin n,
        condEdgeRatio T t zeta i x *
          (bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta ^ 2 -
            bridgeVal a To t φ x y zeta ^ 2) =
      ∑ i : Fin n, edgeRatio T t f i x *
        (terminalLikelihood T t f zeta (flipCoord x i) *
           bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta ^ 2 -
         terminalLikelihood T t f zeta x * bridgeVal a To t φ x y zeta ^ 2) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← likelihoodEdgeRatio_mul_edgeRatio hf htT zeta i x, likelihoodEdgeRatio_def]
    field_simp [(terminalLikelihood_pos hf htT zeta x).ne']; ring
  simp only [diffXY_def]
  linear_combination -(1 / 2 : ℝ) * hsum

private lemma abs_condPerturbGen_bridgeVal_sq_le {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1)
    {φ : (Fin n → Bool) → ℝ} (hφ : ∀ z, φ z = 0 ∨ φ z = 1) (x y zeta : Fin n → Bool) :
    ‖condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta ^ 2) x y‖ ≤
      4 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2) *
        Real.sqrt (∑ i : Fin n, condEdgeRatio T t zeta i x *
          (bridgeCoeffA a To t ^ 2 + bridgeCoeffB a To t ^ 2) *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2) := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  have hL0 : 0 ≤ lambdaConst a := by linarith [one_le_lambdaConst ha0 ha1]
  have hk0 : 0 ≤ kappa a := by linarith [one_lt_kappa ha0 ha1]
  have hq_mem : ∀ u v, bridgeVal a To t φ u v zeta ∈ Set.Icc (0 : ℝ) 1 :=
    fun u v ↦ bridgeVal_mem_Icc hφ ha0 ha1 ht u v zeta
  have hexp_cond : condPerturbGen T t f δbar zeta
      (fun u v ↦ bridgeVal a To t φ u v zeta ^ 2) x y =
      ∑ i : Fin n, scoreCoord T t f i x * condPowerWeight T t f δbar zeta i x *
        (if 0 < scoreCoord T t f i x then
          (bridgeVal a To t φ x (flipCoord y i) zeta + bridgeVal a To t φ x y zeta) *
            diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) x y
        else
          (bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta +
            bridgeVal a To t φ (flipCoord x i) y zeta) *
            diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) (flipCoord x i) y) := by
    rw [condPerturbGen_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condPowerWeight_def]
    by_cases hS : 0 < scoreCoord T t f i x
    · simp only [hS, ↓reduceIte, mul_one, diffY_def]; ring
    · simp only [hS, ↓reduceIte, diffY_def]; ring
  have hterm_le : ∀ i : Fin n,
      |(if 0 < scoreCoord T t f i x then
          (bridgeVal a To t φ x (flipCoord y i) zeta + bridgeVal a To t φ x y zeta) *
            diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) x y
        else
          (bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta +
            bridgeVal a To t φ (flipCoord x i) y zeta) *
            diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) (flipCoord x i) y)| ≤
        4 * |bridgePerturbCoord a To T t f x y zeta i| *
          |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| := fun i ↦ by
    by_cases hS : 0 < scoreCoord T t f i x
    · simp only [hS, ↓reduceIte]
      rw [abs_mul, bridge_diff_plus, bridgePerturbCoord_def]
      simp only [hS, ↓reduceIte, ← bridgeMeanCoord_def]
      have hsum_abs : |bridgeVal a To t φ x (flipCoord y i) zeta +
          bridgeVal a To t φ x y zeta| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith [(hq_mem x (flipCoord y i)).1, (hq_mem x y).1],
          by linarith [(hq_mem x (flipCoord y i)).2, (hq_mem x y).2]⟩
      have hdiff_abs : |-2 * bridgeMeanCoord a To t x y zeta i *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| =
          2 * |bridgeMeanCoord a To t x y zeta i| *
            |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| := by
        rw [abs_mul, abs_mul, abs_neg, abs_two]
      rw [hdiff_abs]
      calc |bridgeVal a To t φ x (flipCoord y i) zeta + bridgeVal a To t φ x y zeta| *
            (2 * |bridgeMeanCoord a To t x y zeta i| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|)
          ≤ 2 * (2 * |bridgeMeanCoord a To t x y zeta i| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) :=
            mul_le_mul_of_nonneg_right hsum_abs (by positivity)
        _ = 4 * |bridgeMeanCoord a To t x y zeta i| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| := by ring
    · simp only [hS, ↓reduceIte]
      rw [abs_mul, bridge_diff_minus, bridgePerturbCoord_def]
      simp only [hS, ↓reduceIte]
      have hsum_abs : |bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta +
          bridgeVal a To t φ (flipCoord x i) y zeta| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith [(hq_mem (flipCoord x i) (flipCoord y i)).1,
            (hq_mem (flipCoord x i) y).1],
          by linarith [(hq_mem (flipCoord x i) (flipCoord y i)).2,
            (hq_mem (flipCoord x i) y).2]⟩
      have hdiff_abs : |-2 * (bridgeCoeffA a To t * σ (y i) -
            bridgeCoeffB a To t * σ (x i) * σ (y i) * σ (zeta i)) *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| =
          2 * |bridgeCoeffA a To t * σ (y i) -
              bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))| *
            |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| := by
        rw [abs_mul, abs_mul, abs_neg, abs_two,
          show bridgeCoeffB a To t * σ (x i) * σ (y i) * σ (zeta i) =
            bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i)) by ring]
      rw [hdiff_abs]
      calc |bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta +
              bridgeVal a To t φ (flipCoord x i) y zeta| *
            (2 * |bridgeCoeffA a To t * σ (y i) -
                bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|)
          ≤ 2 * (2 * |bridgeCoeffA a To t * σ (y i) -
                bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) :=
            mul_le_mul_of_nonneg_right hsum_abs (by positivity)
        _ = 4 * |bridgeCoeffA a To t * σ (y i) -
              bridgeCoeffB a To t * (σ (x i) * σ (y i) * σ (zeta i))| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)| := by ring
  rw [Real.norm_eq_abs, hexp_cond]
  have habs_sum : |∑ i : Fin n, scoreCoord T t f i x * condPowerWeight T t f δbar zeta i x *
      (if 0 < scoreCoord T t f i x then
        (bridgeVal a To t φ x (flipCoord y i) zeta + bridgeVal a To t φ x y zeta) *
          diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) x y
      else
        (bridgeVal a To t φ (flipCoord x i) (flipCoord y i) zeta +
          bridgeVal a To t φ (flipCoord x i) y zeta) *
          diffY i (fun u v ↦ bridgeVal a To t φ u v zeta) (flipCoord x i) y)| ≤
      4 * ∑ i : Fin n, |scoreCoord T t f i x| *
        (|condPowerWeight T t f δbar zeta i x| * |bridgePerturbCoord a To T t f x y zeta i| *
          |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) := by
    calc |∑ i : Fin n, _|
        ≤ ∑ i : Fin n, |scoreCoord T t f i x * condPowerWeight T t f δbar zeta i x *
            (if 0 < scoreCoord T t f i x then _ else _)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (|scoreCoord T t f i x| * |condPowerWeight T t f δbar zeta i x| *
            (4 * |bridgePerturbCoord a To T t f x y zeta i| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm_le i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = 4 * ∑ i : Fin n, |scoreCoord T t f i x| *
            (|condPowerWeight T t f δbar zeta i x| * |bridgePerturbCoord a To T t f x y zeta i| *
              |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  set E := ∑ i : Fin n, condEdgeRatio T t zeta i x *
    (bridgeCoeffA a To t ^ 2 + bridgeCoeffB a To t ^ 2) *
    multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2
  have hcs := abs_sum_mul_le_sqrt_mul_sqrt_eb (fun _ : Fin n ↦ (1 : ℝ))
    (fun i ↦ |scoreCoord T t f i x|)
    (fun i ↦ |condPowerWeight T t f δbar zeta i x| * |bridgePerturbCoord a To T t f x y zeta i| *
      |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) (fun _ ↦ zero_le_one)
  have hpos_sum : ∑ i : Fin n, |scoreCoord T t f i x| *
      (|condPowerWeight T t f δbar zeta i x| * |bridgePerturbCoord a To T t f x y zeta i| *
        |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) =
      |∑ i : Fin n, 1 * |scoreCoord T t f i x| *
        (|condPowerWeight T t f δbar zeta i x| * |bridgePerturbCoord a To T t f x y zeta i| *
          |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|)| := by
    simp only [one_mul]
    exact (abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)))).symm
  rw [← hpos_sum] at hcs
  simp only [one_mul, sq_abs] at hcs
  have hv_le : ∑ i : Fin n, (|condPowerWeight T t f δbar zeta i x| *
      |bridgePerturbCoord a To T t f x y zeta i| *
      |multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)|) ^ 2 ≤
      (2 * kappa a * lambdaConst a ^ 2 * δbar ^ 2) * E := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [mul_pow, sq_abs]
    have hmul := mul_le_mul (condPowerWeight_sq_le ha0 ha1 hT ht hf hδ0 hδ1 zeta i x)
      (bridgePerturbCoord_sq_le a To T t f x y zeta i) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hk0 (sq_nonneg _)) (sq_nonneg _))
        (condEdgeRatio_pos htT zeta i x).le)
    linarith [mul_le_mul_of_nonneg_right hmul
      (sq_nonneg (multilinearDeriv i φ (bridgeMeanVec a To t x y zeta)))]
  have hsqrt_le := Real.sqrt_le_sqrt hv_le
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)),
    show 2 * kappa a * lambdaConst a ^ 2 * δbar ^ 2 = (2 * kappa a) * (lambdaConst a * δbar) ^ 2 by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hL0 hδ0)] at hsqrt_le
  have hmul_le := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)))
    (by norm_num : (0 : ℝ) ≤ 4)
  have hrhs_eq : 4 * (Real.sqrt (∑ i : Fin n, scoreCoord T t f i x ^ 2) *
      (Real.sqrt (2 * kappa a) * (lambdaConst a * δbar) * Real.sqrt E)) =
      4 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2) * Real.sqrt E := by
    rw [Real.sqrt_mul (sq_nonneg δbar), Real.sqrt_sq hδ0]; ring
  exact habs_sum.trans (hmul_le.trans_eq hrhs_eq)

theorem abs_perturbGen_duhamelSqVal_le {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1)
    {φ : (Fin n → Bool) → ℝ} (hφ : ∀ z, φ z = 0 ∨ φ z = 1) (x y : Fin n → Bool) :
    ‖perturbGen T t f δbar (duhamelSqVal a To T t f φ) x y‖ ≤
      4 * Real.sqrt (2 * kappa a) * lambdaConst a *
        Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2) *
        Real.sqrt (bridgeEnergy a To T t f φ x y) := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  have hL0 : 0 ≤ lambdaConst a := by linarith [one_le_lambdaConst ha0 ha1]
  have hH_nn : ∀ zeta, 0 ≤ terminalLikelihood T t f zeta x := fun zeta ↦
    terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT.le
      (heatFlow_pos hf (sub_nonneg.mpr htT.le) x) zeta
  have hexp : perturbGen T t f δbar (duhamelSqVal a To T t f φ) x y =
      ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x *
        condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta ^ 2) x y := by
    rw [perturbGen_def]; simp_rw [condPerturbGen_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hS : 0 < scoreCoord T t f i x
    · simp only [hS, ↓reduceIte, diffY_def, duhamelSqVal_def, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun zeta _ ↦ by ring
    · simp only [hS, ↓reduceIte, diffY_def, duhamelSqVal_def, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun zeta _ ↦ ?_
      rw [likelihoodEdgeRatio_def]; field_simp [(terminalLikelihood_pos hf htT zeta x).ne']
  rw [hexp, Real.norm_eq_abs]
  have hcs := abs_sum_mul_le_sqrt_mul_sqrt_eb (fun zeta ↦ terminalLikelihood T t f zeta x)
    (fun _ ↦ (1 : ℝ))
    (fun zeta ↦ condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta ^ 2) x y)
    hH_nn
  simp only [mul_one, one_pow] at hcs
  rw [sum_terminalLikelihood_eq_one hf htT.le x, Real.sqrt_one, one_mul] at hcs
  set C := 4 * Real.sqrt (2 * kappa a) * lambdaConst a *
    Real.sqrt (δbar ^ 2 * ∑ i : Fin n, scoreCoord T t f i x ^ 2)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hL0)
    (Real.sqrt_nonneg _)
  have hsq_le : ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x *
      condPerturbGen T t f δbar zeta (fun u v ↦ bridgeVal a To t φ u v zeta ^ 2) x y ^ 2 ≤
      C ^ 2 * bridgeEnergy a To T t f φ x y := by
    rw [bridgeEnergy_def, Finset.mul_sum]; refine Finset.sum_le_sum fun zeta _ ↦ ?_
    have hb := abs_condPerturbGen_bridgeVal_sq_le ha0 ha1 hT ht hf hδ0 hδ1 hφ x y zeta
    rw [Real.norm_eq_abs] at hb; have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (condEdgeRatio_pos htT zeta i x).le
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))] at hsq
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hsq (hH_nn zeta)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0] at hsqrt; exact hcs.trans hsqrt

lemma bridgeEnergy_nonneg {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    0 ≤ bridgeEnergy a To T t f φ x y := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  rw [bridgeEnergy_def]
  refine Finset.sum_nonneg fun zeta _ ↦ mul_nonneg
    (terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT.le
      (heatFlow_pos hf (sub_nonneg.mpr htT.le) x) zeta)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (condEdgeRatio_pos htT zeta i x).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (sq_nonneg _))

/-- The $a_t^2$-component of the bridge energy $\Gamma_t(x, y)$. -/
@[expose] def psiAComponent {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) : ℝ :=
  bridgeCoeffA a To t ^ 2 * ∑ zeta : Fin n → Bool,
    terminalLikelihood T t f zeta x * ∑ i : Fin n, condEdgeRatio T t zeta i x *
      multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2

/-- Definitional unfolding of `psiAComponent`. -/
lemma psiAComponent_def {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) :
    psiAComponent a To T t f φ x y =
      bridgeCoeffA a To t ^ 2 * ∑ zeta : Fin n → Bool,
        terminalLikelihood T t f zeta x * ∑ i : Fin n, condEdgeRatio T t zeta i x *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := rfl

/-- The $b_t^2$-component of the bridge energy $\Gamma_t(x, y)$. -/
@[expose] def psiBComponent {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) : ℝ :=
  bridgeCoeffB a To t ^ 2 * ∑ zeta : Fin n → Bool,
    terminalLikelihood T t f zeta x * ∑ i : Fin n, condEdgeRatio T t zeta i x *
      multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2

/-- Definitional unfolding of `psiBComponent`. -/
lemma psiBComponent_def {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) :
    psiBComponent a To T t f φ x y =
      bridgeCoeffB a To t ^ 2 * ∑ zeta : Fin n → Bool,
        terminalLikelihood T t f zeta x * ∑ i : Fin n, condEdgeRatio T t zeta i x *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := rfl

lemma bridgeEnergy_eq_psiA_add_psiB {n : ℕ} (a To T t : ℝ) (f φ : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) :
    bridgeEnergy a To T t f φ x y =
      psiAComponent a To T t f φ x y + psiBComponent a To T t f φ x y := by
  rw [bridgeEnergy_def, psiAComponent_def, psiBComponent_def, ← add_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun zeta _ ↦ ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma psiAComponent_nonneg {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    0 ≤ psiAComponent a To T t f φ x y := by
  have htT : t < T := by linarith [Real.log_neg ha0 ha1]
  rw [psiAComponent_def]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun zeta _ ↦ mul_nonneg
    (terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT.le
      (heatFlow_pos hf (sub_nonneg.mpr htT.le) x) zeta)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (condEdgeRatio_pos htT zeta i x).le (sq_nonneg _)))

lemma bridgeEnergy_b_part_le {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    {φ : (Fin n → Bool) → ℝ} (hφ : ∀ z, φ z = 0 ∨ φ z = 1) (x y : Fin n → Bool) :
    psiBComponent a To T t f φ x y ≤ kappa a / 4 := by
  have htT : t ≤ T := by linarith [Real.log_neg ha0 ha1]
  have ha_sq : 0 < 1 - a ^ 2 := by nlinarith
  have hH_nn : ∀ zeta, 0 ≤ terminalLikelihood T t f zeta x := fun zeta ↦
    terminalLikelihood_nonneg (fun z ↦ (hf z).le) htT (heatFlow_pos hf (sub_nonneg.mpr htT) x) zeta
  have h_each : ∀ zeta : Fin n → Bool,
      ∑ i : Fin n, condEdgeRatio T t zeta i x * bridgeCoeffB a To t ^ 2 *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 ≤
        a ^ 2 / (1 - a ^ 2) * (1 / 4 : ℝ) := fun zeta ↦ by
    have hsum_le : ∑ i : Fin n, condEdgeRatio T t zeta i x * bridgeCoeffB a To t ^ 2 *
        multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 ≤
        a ^ 2 / (1 - a ^ 2) * ∑ i : Fin n,
          (1 - bridgeMeanCoord a To t x y zeta i ^ 2) *
            multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc (a ^ 2 / (1 - a ^ 2))]
      exact mul_le_mul_of_nonneg_right (bridge_b_control ha0 ha1 hT ht x y zeta i) (sq_nonneg _)
    have hq := biased_level_one_ineq_le_quarter hφ
      (fun i ↦ bridge_mean_mem_Icc ha0 ha1 ht x y zeta i)
    have hr := hsum_le.trans (mul_le_mul_of_nonneg_left hq (div_nonneg (sq_nonneg a) ha_sq.le))
    simpa [bridgeMeanVec_def] using hr
  have hk_bd : a ^ 2 / (1 - a ^ 2) ≤ kappa a := by
    rw [kappa_def, div_le_div_iff₀ ha_sq (sub_pos.mpr ha1)]
    nlinarith [sq_nonneg (1 - a)]
  have hzeta_le : ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * ∑ i : Fin n,
      condEdgeRatio T t zeta i x * bridgeCoeffB a To t ^ 2 *
        multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 ≤
      ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * (kappa a / 4) := by
    refine Finset.sum_le_sum fun zeta _ ↦ mul_le_mul_of_nonneg_left
      ((h_each zeta).trans (by linarith)) (hH_nn zeta)
  have heq : psiBComponent a To T t f φ x y =
      ∑ zeta : Fin n → Bool, terminalLikelihood T t f zeta x * ∑ i : Fin n,
        condEdgeRatio T t zeta i x * bridgeCoeffB a To t ^ 2 *
          multilinearDeriv i φ (bridgeMeanVec a To t x y zeta) ^ 2 := by
    rw [psiBComponent_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun zeta _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  simpa [← Finset.sum_mul, sum_terminalLikelihood_eq_one hf htT x] using hzeta_le

private lemma bridgeCoeffA_den_pos {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) :
    0 < 1 - a ^ 2 * bridgeGamma To t ^ 2 := by
  have hγ_pos : 0 < bridgeGamma To t := bridgeGamma_pos To t
  have hγ_le : bridgeGamma To t ≤ 1 := by
    rw [bridgeGamma_def, Real.exp_le_one_iff]; linarith
  have ha_sq : a ^ 2 < 1 := by nlinarith
  have hγ_sq : bridgeGamma To t ^ 2 ≤ 1 := by nlinarith
  nlinarith

private lemma continuous_bridgeGamma_subtype (To θ b : ℝ) :
    Continuous (fun s : Set.Icc θ b ↦ bridgeGamma To s.1) :=
  (continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_bridgeGamma To t).continuousAt).comp continuous_subtype_val

private lemma continuous_bridgeCoeffA_subtype {a To θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbTo : b ≤ To) :
    Continuous (fun s : Set.Icc θ b ↦ bridgeCoeffA a To s.1) := by
  have hγ := continuous_bridgeGamma_subtype To θ b
  simp only [bridgeCoeffA_def]
  exact (hγ.mul continuous_const).div (continuous_const.sub (continuous_const.mul (hγ.pow 2)))
    fun ⟨s, hs⟩ ↦ (bridgeCoeffA_den_pos ha0 ha1 (hs.2.trans hbTo)).ne'

private lemma continuous_bridgeCoeffB_subtype {a To θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbTo : b ≤ To) :
    Continuous (fun s : Set.Icc θ b ↦ bridgeCoeffB a To s.1) := by
  have hγ := continuous_bridgeGamma_subtype To θ b
  simp only [bridgeCoeffB_def]
  exact (continuous_const.mul (continuous_const.sub (hγ.pow 2))).div
    (continuous_const.sub (continuous_const.mul (hγ.pow 2)))
    fun ⟨s, hs⟩ ↦ (bridgeCoeffA_den_pos ha0 ha1 (hs.2.trans hbTo)).ne'

private lemma continuous_bridgeMeanVec_subtype {n : ℕ} {a To θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbTo : b ≤ To) (x y zeta : Fin n → Bool) (i : Fin n) :
    Continuous (fun s : Set.Icc θ b ↦ bridgeMeanVec a To s.1 x y zeta i) := by
  have hA := continuous_bridgeCoeffA_subtype ha0 ha1 hbTo (θ := θ) (b := b)
  have hB := continuous_bridgeCoeffB_subtype ha0 ha1 hbTo (θ := θ) (b := b)
  simp only [bridgeMeanVec_apply, bridgeMeanCoord_def]
  exact (hA.mul continuous_const).add (hB.mul continuous_const)

private lemma continuous_multilinearDeriv_bridge {n : ℕ} {a To θ b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hbTo : b ≤ To) (φ : (Fin n → Bool) → ℝ) (x y zeta : Fin n → Bool)
    (i : Fin n) :
    Continuous (fun s : Set.Icc θ b ↦
      multilinearDeriv i φ (bridgeMeanVec a To s.1 x y zeta)) := by
  simp only [multilinearDeriv_def]
  refine continuous_sum_univ_eb _ _ fun S _ ↦ continuous_const.mul ?_
  induction (S.erase i) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert j t hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (continuous_bridgeMeanVec_subtype ha0 ha1 hbTo x y zeta j).mul ih

private lemma continuous_terminalLikelihood_subtype {n : ℕ} {T θ b : ℝ} (hbT : b < T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (zeta x : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ b ↦ terminalLikelihood T s.1 f zeta x) :=
  continuous_iff_continuousAt.mpr fun ⟨_, hs⟩ ↦
    (hasDerivAt_terminalLikelihood_add_revGen hf (hs.2.trans hbT.le) zeta
      x).continuousAt.comp_of_eq continuousAt_subtype_val rfl

private lemma continuous_condEdgeRatio_subtype {n : ℕ} {T θ b : ℝ} (hbT : b < T)
    (zeta : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ b ↦ condEdgeRatio T s.1 zeta i x) := by
  have hρ : Continuous (fun s : Set.Icc θ b ↦ Real.exp (-(T - s.1))) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_subtype_val).neg
  simp only [condEdgeRatio_def]
  refine ((continuous_const.sub ((hρ.mul continuous_const).mul continuous_const)).div
    (continuous_const.add ((hρ.mul continuous_const).mul continuous_const)) fun ⟨s, hs⟩ ↦ ?_)
  have hρ_le : Real.exp (-(T - s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hs.2, hbT])
  have hρ_pos : 0 < Real.exp (-(T - s)) := Real.exp_pos _
  rcases CommunicationComplexity.boolSign_eq_one_or_neg_one (x i) with hx | hx <;>
    rcases CommunicationComplexity.boolSign_eq_one_or_neg_one (zeta i) with hz | hz <;>
    rw [hx, hz] <;> nlinarith

lemma continuous_duhamelSqVal_subtype {n : ℕ} {a To T θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hbTo : b ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ b ↦ duhamelSqVal a To T s.1 f φ x y) :=
  continuous_iff_continuousAt.mpr fun ⟨_, hs⟩ ↦
    (hasDerivAt_duhamelSqVal ha0 ha1 hT (hs.2.trans hbTo) hf φ x y).continuousAt.comp_of_eq
      continuousAt_subtype_val rfl

lemma continuous_duhamelVal_subtype {n : ℕ} {a To T θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hbTo : b ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ b ↦ duhamelVal a To T s.1 f φ x y) :=
  continuous_iff_continuousAt.mpr fun ⟨_, hs⟩ ↦
    (hasDerivAt_duhamelVal ha0 ha1 hT (hs.2.trans hbTo) hf φ x y).continuousAt.comp_of_eq
      continuousAt_subtype_val rfl

private lemma continuousOn_powerSplitRatio {δ : ℝ} (hδ₀ : 0 ≤ δ) :
    ContinuousOn (powerSplitRatio δ) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hδ₀ with h0 | hpos
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun y _ ↦ ?_
    simp only [← h0, powerSplitRatio_def, Real.rpow_zero, sub_self, zero_div, sub_zero,
      Real.rpow_one]
    split_ifs <;> rfl
  · have hd_rpow : ∀ p : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ p) p (1 : ℝ) := fun p ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log x * p)) p (1 : ℝ) := by
        have hl : HasDerivAt (fun x : ℝ ↦ Real.log x * p) (1⁻¹ * p) (1 : ℝ) :=
          (Real.hasDerivAt_log one_ne_zero).mul_const p
        simpa using hl.exp
      exact h1.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds zero_lt_one)
        fun x (hx : 0 < x) ↦ Real.rpow_def_of_pos hx p)
    intro y hy
    rcases lt_trichotomy y 1 with hlt | rfl | hgt
    · refine ContinuousAt.continuousWithinAt ?_
      have hcat : ContinuousAt (fun z : ℝ ↦ ((1 : ℝ) - z ^ δ) / ((1 : ℝ) - z)) y :=
        ((continuousAt_const.sub (Real.continuousAt_rpow_const y δ (Or.inl hy.ne'))).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hlt.ne'))
      exact hcat.congr (eventually_of_mem (Iio_mem_nhds hlt) fun z (hz : z < 1) ↦ by
        simp only [powerSplitRatio_def, hz, ↓reduceIte])
    · refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
      have hL : Tendsto (powerSplitRatio δ) (nhdsWithin 1 (Set.Iio 1)) (nhds δ) :=
        ((hasDerivAt_iff_tendsto_slope.mp (hd_rpow δ)).mono_left
          (nhdsWithin_mono 1 (s := Set.Iio 1) (t := {1}ᶜ) fun _ hz ↦ hz.ne)).congr'
          (eventually_nhdsWithin_of_forall fun z (hz : z < 1) ↦ by
            simp only [slope_def_field, Real.one_rpow, powerSplitRatio_def, hz, ↓reduceIte]
            rw [← neg_div_neg_eq (1 - z ^ δ) (1 - z)]; ring_nf)
      have hdR : HasDerivAt (fun x : ℝ ↦ x - x ^ (1 - δ)) δ 1 := by
        have hsub := (hasDerivAt_id (1 : ℝ)).sub (hd_rpow (1 - δ))
        refine hsub.congr_deriv ?_; ring
      have hR : Tendsto (powerSplitRatio δ) (nhdsWithin 1 (Set.Ioi 1)) (nhds δ) :=
        ((hasDerivAt_iff_tendsto_slope.mp hdR).mono_left
          (nhdsWithin_mono 1 (s := Set.Ioi 1) (t := {1}ᶜ) fun _ hz ↦ hz.ne')).congr'
          (eventually_nhdsWithin_of_forall fun z (hz : 1 < z) ↦ by
            simp only [slope_def_field, sub_self, sub_zero, Real.one_rpow,
              powerSplitRatio_def, lt_asymm hz, ne_of_gt hz, ↓reduceIte])
      obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL ε hε
      obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR ε hε
      refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
      simp only [powerSplitRatio_def, lt_irrefl, ↓reduceIte]
      rcases lt_trichotomy z 1 with hlt | rfl | hgt
      · exact hB₁ hlt (lt_of_lt_of_le hz (min_le_left _ _))
      · simpa using hε
      · exact hB₂ hgt (lt_of_lt_of_le hz (min_le_right _ _))
    · refine ContinuousAt.continuousWithinAt ?_
      have hcat : ContinuousAt (fun z : ℝ ↦ (z - z ^ (1 - δ)) / (z - (1 : ℝ))) y :=
        ((continuousAt_id.sub (Real.continuousAt_rpow_const y (1 - δ) (Or.inl hy.ne'))).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hgt.ne'))
      exact hcat.congr (eventually_of_mem (Ioi_mem_nhds hgt) fun z (hz : 1 < z) ↦ by
        simp only [powerSplitRatio_def, lt_asymm hz, ne_of_gt hz, ↓reduceIte])

private lemma continuous_scoreCoord_subtype {n : ℕ} {T θ b : ℝ} (hbT : b ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (i : Fin n) (x : Fin n → Bool) :
    Continuous (fun s : Set.Icc θ b ↦ scoreCoord T s.1 f i x) := by
  simp only [scoreCoord_def]
  exact (continuous_const.sub (continuous_edgeRatio_subtype hbT hf i x)).div_const 2

private lemma continuousOn_perturbGen_comp {n : ℕ} {T θ b : ℝ} (hbT : b ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    (G : ℝ → (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hG : ∀ a' b', Continuous (fun s : Set.Icc θ b ↦ G s.1 a' b')) :
    ∀ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ perturbGen T t f (deltaOfState T θ f ℓ q.1) (G t) q.2.1 q.2.2)
        (Set.Icc θ b) := fun ⟨x₀, u, v⟩ ↦ by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  dsimp only [perturbGen_def, diffY_def]
  refine continuous_sum_univ_eb Finset.univ _ fun i _ ↦ ?_
  have hsc := continuous_scoreCoord_subtype (θ := θ) hbT hf i u
  have hbr : Continuous (fun s : Set.Icc θ b ↦ scoreCoord T s.1 f i u *
      if 0 < scoreCoord T s.1 f i u then
        G s.1 u (flipCoord v i) - G s.1 u v
      else
        G s.1 (flipCoord u i) (flipCoord v i) - G s.1 (flipCoord u i) v) := by
    simp_rw [mul_ite]
    refine Continuous.if (fun s hs ↦ ?_)
      (hsc.mul ((hG u (flipCoord v i)).sub (hG u v)))
      (hsc.mul ((hG (flipCoord u i) (flipCoord v i)).sub (hG (flipCoord u i) v)))
    simp [(frontier_lt_subset_eq continuous_const hsc hs).symm]
  have hpr : Continuous (fun s : Set.Icc θ b ↦
      powerSplitCoeff T s.1 f (deltaOfState T θ f ℓ x₀) i u) := by
    have her := continuous_edgeRatio_subtype (a := θ) hbT hf i u
    have hY : ∀ s : Set.Icc θ b, 0 < edgeRatio T s.1 f i u :=
      fun s ↦ edgeRatio_pos hf (s.2.2.trans hbT) i u
    exact ((continuousOn_powerSplitRatio (deltaOfState_nonneg T θ f ℓ x₀)).comp_continuous
      her hY).congr fun s ↦ by simp [powerSplitCoeff_def]
  exact (hpr.mul hbr).congr fun s ↦ by dsimp only [Pi.mul_apply]; ring

lemma bridgeEnergy_cont_Icc {n : ℕ} {a To T θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hbTo : b ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) :
    ∀ q : (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ bridgeEnergy a To T t f φ q.1 q.2) (Set.Icc θ b) := fun ⟨x, y⟩ ↦ by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hbT : b < T := hbTo.trans_lt hToT
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  simp only [bridgeEnergy_def]
  have htl := fun zeta ↦ continuous_terminalLikelihood_subtype (θ := θ) hbT hf zeta x
  have hA := continuous_bridgeCoeffA_subtype ha0 ha1 hbTo (θ := θ) (b := b)
  have hB := continuous_bridgeCoeffB_subtype ha0 ha1 hbTo (θ := θ) (b := b)
  have hlam := fun zeta i ↦ continuous_condEdgeRatio_subtype (θ := θ) hbT zeta i x
  exact continuous_sum_univ_eb Finset.univ _ fun zeta _ ↦ (htl zeta).mul
    (continuous_sum_univ_eb Finset.univ _ fun i _ ↦
      ((hlam zeta i).mul ((hA.pow 2).add (hB.pow 2))).mul
        ((continuous_multilinearDeriv_bridge ha0 ha1 hbTo φ x y zeta i).pow 2))

lemma psiAComponent_cont_Icc {n : ℕ} {a To T θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hbTo : b ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) :
    ∀ q : (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ psiAComponent a To T t f φ q.1 q.2) (Set.Icc θ b) :=
  fun ⟨x, y⟩ ↦ by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hbT : b < T := hbTo.trans_lt hToT
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  simp only [psiAComponent_def]
  have htl := fun zeta ↦ continuous_terminalLikelihood_subtype (θ := θ) hbT hf zeta x
  have hA := continuous_bridgeCoeffA_subtype ha0 ha1 hbTo (θ := θ) (b := b)
  have hlam := fun zeta i ↦ continuous_condEdgeRatio_subtype (θ := θ) hbT zeta i x
  exact (hA.pow 2).mul (continuous_sum_univ_eb Finset.univ _ fun zeta _ ↦ (htl zeta).mul
    (continuous_sum_univ_eb Finset.univ _ fun i _ ↦
      (hlam zeta i).mul ((continuous_multilinearDeriv_bridge ha0 ha1 hbTo φ x y zeta i).pow 2)))

lemma perturbGen_duhamelSqVal_cont_Icc {n : ℕ} {a To T θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hbTo : b ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (ℓ : ℝ) :
    ∀ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ perturbGen T t f (deltaOfState T θ f ℓ q.1)
        (duhamelSqVal a To T t f φ) q.2.1 q.2.2) (Set.Icc θ b) :=
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  continuousOn_perturbGen_comp (hbTo.trans hToT.le) hf ℓ (fun t ↦ duhamelSqVal a To T t f φ)
    (continuous_duhamelSqVal_subtype ha0 ha1 hT hbTo hf φ)

lemma perturbGen_duhamelVal_cont_Icc {n : ℕ} {a To T θ b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (hbTo : b ≤ To) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (φ : (Fin n → Bool) → ℝ) (ℓ : ℝ) :
    ∀ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ perturbGen T t f (deltaOfState T θ f ℓ q.1)
        (duhamelVal a To T t f φ) q.2.1 q.2.2) (Set.Icc θ b) :=
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  continuousOn_perturbGen_comp (hbTo.trans hToT.le) hf ℓ (fun t ↦ duhamelVal a To T t f φ)
    (continuous_duhamelVal_subtype ha0 ha1 hT hbTo hf φ)

lemma measurable_powerCoupledProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦
      powerCoupledProcessPre T M f θ To ℓ p.1 p.2) := by
  classical
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le_eb n M θ) le_rfl
  let Q := CubePoissonSpace n × Fin n × ℝ × ℝ × ((Fin n → Bool) × (Fin n → Bool))
  have hτ_meas := measurable_revStoppingTime T M f hθTo ℓ
  intro S _
  have hpre : (fun p : ℝ × CubePoissonSpace n ↦
      powerCoupledProcessPre T M f θ To ℓ p.1 p.2) ⁻¹' S =
      ⋃ x₀ : Fin n → Bool, {p : ℝ × CubePoissonSpace n | reverseProcess T M f θ p.2 = x₀} ∩
        ((fun p : ℝ × CubePoissonSpace n ↦ coupledProcessPre T M f θ To ℓ
          (deltaOfState T θ f ℓ x₀) (reverseProcess T M f θ) p.1 p.2) ⁻¹' S) := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨reverseProcess T M f θ p.2, rfl, h⟩, fun ⟨x₀, hx₀, h⟩ ↦ by
      simpa [powerCoupledProcessPre_def, powerCoupledPairProcessPre_def, hx₀] using h⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun x₀ ↦
    (measurableSet_eq_fun (hVθ_meas.comp measurable_snd) measurable_const).inter ?_
  let δ := deltaOfState T θ f ℓ x₀
  have hstep_m : Measurable
      (fun q : Q ↦ coupledPairStep T M f θ To ℓ δ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    have hm_ω : Measurable (fun q : Q ↦ q.1) := measurable_fst
    have hm_i : Measurable (fun q : Q ↦ q.2.1) := measurable_fst.comp measurable_snd
    have hm_s : Measurable (fun q : Q ↦ q.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hm_z : Measurable (fun q : Q ↦ q.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hm_u : Measurable (fun q : Q ↦ q.2.2.2.2.1) := measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hm_v : Measurable (fun q : Q ↦ q.2.2.2.2.2) := measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have h1 := (measurable_revStep T f).comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk
      (hm_z.prodMk hm_u))))
    have hbr_m : ∀ active : Bool, Measurable (fun q : Q ↦
        coupledStep T f δ active q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) :=
      fun active ↦ by
        have hrate := measurable_coordRate (fun i s x ↦ coupledJumpRate T s f δ active i x)
          fun i x ↦ by
            simp only [coupledJumpRate_def, edgeRatio_def, powerSplitCoeff_def, scoreCoord_def]
            have her : Measurable (fun s : ℝ ↦
                heatFlow (T - s) f (flipCoord x i) / heatFlow (T - s) f x) :=
              (continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
                (continuous_heatFlow_sub T f x).measurable
            refine (her.div_const 2).add ?_
            cases active
            · simp [measurable_const]
            · have hpr_m : Measurable (powerSplitRatio δ) := by
                rw [show powerSplitRatio δ = fun y ↦ if y < 1 then (1 - y ^ δ) / (1 - y)
                    else if y = 1 then δ else (y - y ^ (1 - δ)) / (y - 1) from
                  funext fun y ↦ powerSplitRatio_def δ y]
                exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
                  ((measurable_const.sub (measurable_id.pow_const δ)).div
                    (measurable_const.sub measurable_id))
                  (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
                    measurable_const
                    ((measurable_id.sub (measurable_id.pow_const (1 - δ))).div
                      (measurable_id.sub measurable_const)))
              exact (hpr_m.comp her).mul ((measurable_const.sub her).div_const 2)
        have hm_rate : Measurable (fun q : Q ↦
            coupledJumpRate T q.2.2.1 f δ active q.2.1 q.2.2.2.2.1) := by
          change Measurable (fun q : Q ↦ (fun q' : CubePoissonSpace n × Fin n × ℝ × ℝ ×
              (Fin n → Bool) ↦ coupledJumpRate T q'.2.2.1 f δ active q'.2.1 q'.2.2.2.2)
            (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1))
          exact hrate.comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk (hm_z.prodMk hm_u))))
        exact Measurable.ite (measurableSet_le hm_z hm_rate)
          ((Measurable.of_discrete (f := Function.uncurry (flipCoord (n := n)))).comp
            (hm_v.prodMk hm_i)) hm_v
    have heq : (fun q : Q ↦ coupledPairStep T M f θ To ℓ δ q.1 q.2.1 q.2.2.1 q.2.2.2.1
        q.2.2.2.2) = fun q ↦ if q.2.2.1 ≤ θ then (q.2.2.2.2.1, q.2.2.2.2.2) else
          (revStep T f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
            if q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1 then
              coupledStep T f δ true q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
            else
              coupledStep T f δ false q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
      ext q : 1; rw [coupledPairStep_def]
      by_cases hθ : q.2.2.1 ≤ θ <;> by_cases hτs : q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1 <;>
        simp [hθ, hτs]
    rw [heq]
    exact Measurable.ite (measurableSet_le hm_s measurable_const) (hm_u.prodMk hm_v)
      (h1.prodMk (Measurable.ite (measurableSet_le hm_s (hτ_meas.comp hm_ω))
        (hbr_m true) (hbr_m false)))
  have hlt_m := measurable_snd.comp (measurable_jumpFoldLt T M
    (fun ω ↦ (reverseProcess T M f θ ω, reverseProcess T M f θ ω))
    (coupledPairStep T M f θ To ℓ δ) (hVθ_meas.prodMk hVθ_meas) hstep_m)
  exact hlt_m (Set.toFinite S).measurableSet

lemma measurable_prod_clamp_eval {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ b To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) (g : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hg_cont : ∀ q : (Fin n → Bool) × (Fin n → Bool), ContinuousOn (fun t ↦ g t q) (Set.Icc θ b)) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ b then
        g p.1 (reverseProcessPre T M f p.1 p.2, powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) := by
  have hV_lt := measurable_reverseProcessPre T M f
  have hW_lt := measurable_powerCoupledProcessPre T M f hθTo ℓ
  rw [show (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ b then
        g p.1 (reverseProcessPre T M f p.1 p.2, powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) = fun p ↦ ∑ q : (Fin n → Bool) × (Fin n → Bool),
        if (reverseProcessPre T M f p.1 p.2, powerCoupledProcessPre T M f θ To ℓ p.1 p.2) = q
        then (if p.1 ∈ Set.Icc θ b then g p.1 q else 0) else 0 from
    funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ b <;> simp [hp]]
  exact Finset.measurable_sum Finset.univ fun q _ ↦ Measurable.ite
    (measurableSet_eq_fun (hV_lt.prodMk hW_lt) measurable_const)
    ((measurable_clamp_Icc_eb θ b g hg_cont).comp (measurable_fst.prodMk measurable_const))
    measurable_const

private lemma ae_mem_Ioc_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (θ b : ℝ) :
    ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Set.Ioc θ b)).prod μ), p.1 ∈ Set.Ioc θ b := by
  have hmem : Set.Ioc θ b ∈ ae (volume.restrict (Set.Ioc θ b)) :=
    ae_restrict_mem measurableSet_Ioc
  have hprod := Measure.ae_prod_iff_ae_ae
    (p := fun p : ℝ × Ω ↦ p.1 ∈ Set.Ioc θ b)
    (measurable_fst measurableSet_Ioc) (μ := volume.restrict (Set.Ioc θ b)) (ν := μ)
  rw [hprod]
  filter_upwards [hmem] with t ht
  exact ae_of_all _ fun _ ↦ ht

private lemma integrable_prod_Ioc_of_cont {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {T M θ b To : ℝ} (hθb : θ ≤ b) (hbTo : b ≤ To)
    (f : (Fin n → Bool) → ℝ) (ℓ : ℝ) (g : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hg_cont : ∀ q : (Fin n → Bool) × (Fin n → Bool), ContinuousOn (fun t ↦ g t q) (Set.Icc θ b)) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ b)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      g p.1 (reverseProcessPre T M f p.1 p.2, powerCoupledProcessPre T M f θ To ℓ p.1 p.2))
      (ν.prod μ) := by
  intro μ ν
  obtain ⟨Cg, hCg⟩ := exists_bound_clamp_Icc_eb θ b g hg_cont
  have hm_clamp := measurable_prod_clamp_eval T M f (hθb.trans hbTo) ℓ g hg_cont
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint_clamp : Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ b then
        g p.1 (reverseProcessPre T M f p.1 p.2, powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) (ν.prod μ) :=
    Integrable.of_bound hm_clamp.aestronglyMeasurable Cg (ae_of_all _ fun p ↦ by
      simpa [Real.norm_eq_abs] using hCg p.1
        (reverseProcessPre T M f p.1 p.2, powerCoupledProcessPre T M f θ To ℓ p.1 p.2))
  refine hint_clamp.congr ?_
  filter_upwards [ae_mem_Ioc_prod μ θ b] with p hp
  have hp_Icc : p.1 ∈ Set.Icc θ b := Set.Ioc_subset_Icc_self hp
  simp only [hp_Icc, ↓reduceIte]

lemma integrable_stopped_prod_Ioc_of_cont {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {T M θ b To : ℝ} (hθb : θ ≤ b) (hbTo : b ≤ To)
    (f : (Fin n → Bool) → ℝ) (ℓ : ℝ)
    (B_fn : ℝ → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hB_cont : ∀ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ B_fn t q) (Set.Icc θ b)) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ b)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        B_fn p.1 (reverseProcess T M f θ p.2, reverseProcessPre T M f p.1 p.2,
          powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) (ν.prod μ) := by
  intro μ ν
  have hθTo : θ ≤ To := hθb.trans hbTo
  obtain ⟨CB, hCB⟩ := exists_bound_clamp_Icc_eb θ b B_fn hB_cont
  have hCB0 : 0 ≤ CB := (abs_nonneg _).trans (hCB θ default)
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono (revFiltration_le_eb n M θ) le_rfl
  let Yp : ℝ × CubePoissonSpace n → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (reverseProcess T M f θ p.2, reverseProcessPre T M f p.1 p.2,
      powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
  have hYp : Measurable Yp :=
    (hVθ_meas.comp measurable_snd).prodMk
      ((measurable_reverseProcessPre T M f).prodMk (measurable_powerCoupledProcessPre T M f hθTo ℓ))
  have hm_clamp : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        if p.1 ∈ Set.Icc θ b then B_fn p.1 (Yp p) else 0
      else 0) := by
    have hm1 : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ b then B_fn p.1 (Yp p) else 0) := by
      rw [show (fun p : ℝ × CubePoissonSpace n ↦ if p.1 ∈ Set.Icc θ b then B_fn p.1 (Yp p) else 0) =
          fun p ↦ ∑ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
            if Yp p = q then (if p.1 ∈ Set.Icc θ b then B_fn p.1 q else 0) else 0 from
        funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ b <;> simp [hp]]
      exact Finset.measurable_sum Finset.univ fun q _ ↦ Measurable.ite
        (measurableSet_eq_fun hYp measurable_const)
        ((measurable_clamp_Icc_eb θ b B_fn hB_cont).comp (measurable_fst.prodMk measurable_const))
        measurable_const
    exact Measurable.ite (measurableSet_le measurable_fst
      ((measurable_revStoppingTime T M f hθTo ℓ).comp measurable_snd)) hm1 measurable_const
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint_c : Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        if p.1 ∈ Set.Icc θ b then B_fn p.1 (Yp p) else 0
      else 0) (ν.prod μ) :=
    Integrable.of_bound hm_clamp.aestronglyMeasurable CB (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; split_ifs with h1 h2
      · simpa [h2] using hCB p.1 (Yp p)
      · simpa using hCB0
      · simpa using hCB0)
  refine hint_c.congr ?_
  filter_upwards [ae_mem_Ioc_prod μ θ b] with p hp
  have hp_Icc : p.1 ∈ Set.Icc θ b := Set.Ioc_subset_Icc_self hp
  simp only [hp_Icc, ↓reduceIte, Yp]

lemma integrable_bridgeEnergy_prod {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ b : ℝ} (hθb : θ ≤ b) (hbTo : b ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ) (ℓ : ℝ) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ b)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      bridgeEnergy a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)) (ν.prod μ) :=
  integrable_prod_Ioc_of_cont μ₀ hθb hbTo f ℓ
    (fun t q ↦ bridgeEnergy a To T t f φ q.1 q.2)
    (bridgeEnergy_cont_Icc ha0 ha1 hT hbTo hf φ)

lemma integrable_psiAComponent_prod {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ b : ℝ} (hθb : θ ≤ b) (hbTo : b ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ) (ℓ : ℝ) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ b)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      psiAComponent a To T p.1 f φ (reverseProcessPre T M f p.1 p.2)
        (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)) (ν.prod μ) :=
  integrable_prod_Ioc_of_cont μ₀ hθb hbTo f ℓ
    (fun t q ↦ psiAComponent a To T t f φ q.1 q.2)
    (psiAComponent_cont_Icc ha0 ha1 hT hbTo hf φ)

lemma integrable_scoreTerm_prod {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθTo : θ ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ To)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        deltaOfState T θ f ℓ (reverseProcess T M f θ p.2) ^ 2 *
          ∑ i : Fin n, scoreCoord T p.1 f i (reverseProcessPre T M f p.1 p.2) ^ 2
      else 0) (ν.prod μ) := by
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hcont : ∀ q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
      ContinuousOn (fun t ↦ deltaOfState T θ f ℓ q.1 ^ 2 *
        ∑ i : Fin n, scoreCoord T t f i q.2.1 ^ 2) (Set.Icc θ To) := fun ⟨x₀, x, _⟩ ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_const.mul
      (continuous_sum_univ_eb Finset.univ _ fun i _ ↦
        (continuous_scoreCoord_subtype hToT.le hf i x).pow 2))
  exact integrable_stopped_prod_Ioc_of_cont μ₀ hθTo le_rfl f ℓ
    (fun t q ↦ deltaOfState T θ f ℓ q.1 ^ 2 * ∑ i : Fin n, scoreCoord T t f i q.2.1 ^ 2)
    hcont

lemma integrable_perturbGen_duhamelSqVal_prod {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ b : ℝ} (hθb : θ ≤ b) (hbTo : b ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ) (ℓ : ℝ) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ b)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
          (duhamelSqVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) (ν.prod μ) :=
  integrable_stopped_prod_Ioc_of_cont μ₀ hθb hbTo f ℓ
    (fun t q ↦ perturbGen T t f (deltaOfState T θ f ℓ q.1)
      (duhamelSqVal a To T t f φ) q.2.1 q.2.2)
    (perturbGen_duhamelSqVal_cont_Icc ha0 ha1 hT hbTo hf φ ℓ)

lemma integrable_perturbGen_duhamelVal_prod {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ b : ℝ} (hθb : θ ≤ b) (hbTo : b ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ) (ℓ : ℝ) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ b)
    Integrable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
        perturbGen T p.1 f (deltaOfState T θ f ℓ (reverseProcess T M f θ p.2))
          (duhamelVal a To T p.1 f φ) (reverseProcessPre T M f p.1 p.2)
          (powerCoupledProcessPre T M f θ To ℓ p.1 p.2)
      else 0) (ν.prod μ) :=
  integrable_stopped_prod_Ioc_of_cont μ₀ hθb hbTo f ℓ
    (fun t q ↦ perturbGen T t f (deltaOfState T θ f ℓ q.1)
      (duhamelVal a To T t f φ) q.2.1 q.2.2)
    (perturbGen_duhamelVal_cont_Icc ha0 ha1 hT hbTo hf φ ℓ)

lemma scoreEnergyOn_eq_prod_integral {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθTo : θ ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {A : Set (CubePoissonSpace n)} (hAm : MeasurableSet A) :
    let μ := cubePoissonMeasure μ₀ T M
    let ν := volume.restrict (Set.Ioc θ To)
    scoreEnergyOn μ₀ T M f θ To ℓ A =
      ∫ p in Set.univ ×ˢ A,
        (if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
          deltaOfState T θ f ℓ (reverseProcess T M f θ p.2) ^ 2 *
            ∑ i : Fin n, scoreCoord T p.1 f i (reverseProcessPre T M f p.1 p.2) ^ 2
        else 0) ∂(ν.prod μ) := by
  intro μ ν
  let F : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then
      deltaOfState T θ f ℓ (reverseProcess T M f θ p.2) ^ 2 *
        ∑ i : Fin n, scoreCoord T p.1 f i (reverseProcessPre T M f p.1 p.2) ^ 2
    else 0
  have hF_int := integrable_scoreTerm_prod μ₀ ha0 ha1 hT hθTo hf ℓ (M := M)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF_restr : Integrable F (ν.prod (μ.restrict A)) := by
    simpa only [← Measure.prod_restrict Set.univ A, Measure.restrict_univ] using
      (hF_int.restrict (s := Set.univ ×ˢ A))
  rw [← Measure.prod_restrict Set.univ A, Measure.restrict_univ,
    integral_prod_symm F hF_restr]
  change scoreEnergyOn μ₀ T M f θ To ℓ A =
    ∫ (ω : CubePoissonSpace n) in A, ∫ (t : ℝ), F (t, ω) ∂ν ∂μ
  rw [scoreEnergyOn_def]
  refine setIntegral_congr_fun hAm fun ω _ ↦ ?_
  let τ := revStoppingTime T M f θ To ℓ ω
  have hτ_bds := revStoppingTime_bounds T M f hθTo ℓ ω
  have h_ae : ∀ᵐ t ∂ν, F (t, ω) =
      deltaOfState T θ f ℓ (reverseProcess T M f θ ω) ^ 2 *
        ((Set.Ioc θ τ).indicator (fun t ↦
          ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [F]
    by_cases ht_le : t ≤ τ
    · have ht_ioc : t ∈ Set.Ioc θ τ := ⟨ht.1, ht_le⟩
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ht_le hc), Set.indicator_of_mem ht_ioc]
    · have ht_nioc : t ∉ Set.Ioc θ τ := fun hc ↦ ht_le hc.2
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc ht_le), Set.indicator_of_notMem ht_nioc,
        mul_zero]
  rw [integral_congr_ae h_ae, integral_const_mul, integral_indicator measurableSet_Ioc]
  dsimp only [ν]
  rw [Measure.restrict_restrict measurableSet_Ioc,
    show Set.Ioc θ τ ∩ Set.Ioc θ To = Set.Ioc θ τ from by
      ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨h.1, h.2.trans hτ_bds.2⟩⟩⟩]

end BridgeEnergyBounds

end Papers.arxiv_2608_15515
