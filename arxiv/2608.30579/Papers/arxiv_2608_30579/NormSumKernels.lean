module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.ConditionalSmoothing
public import Papers.arxiv_2608_30579.ERealExpectFekete
public import Papers.arxiv_2608_30579.EntropyInequalities

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Normalized-Sum Kernels and Conditional Inequalities

Conditional distribution factorization for i.i.d. normalized sums `normSum ξ n` given covariate
vectors `covarVec η n`, positivity of conditional variance under almost-sure absolute continuity,
conditional variance invariance, dyadic conditional Fisher-information subadditivity, and
conditional entropy jump superadditivity and lower bounds (`arXiv:2608.30579v1`, Section 4).

## Main declarations

- `Papers.«arxiv-2608.30579».normSum`, `covarVec`, `piFinKernel`, `piNormSumKernel`:
  normalized sums, covariate prefix tuples, and product conditional kernels.
- `Papers.«arxiv-2608.30579».sigma_sq_pos_of_ae_ac`, `map_covarVec_eq_pi`,
  `condDistrib_normSum_ae`, `condVarianceRV_normSum_eq`: positivity, conditional distribution
  factorization, and variance invariance `𝔼[Var(W_n | η_n)] = 𝔼[Var(ξ_0 | η_0)]`.
- `Papers.«arxiv-2608.30579».integral_gaussianSmoothedFisherInfo_piNormSumKernel_dyadic_le`,
  `Papers.«arxiv-2608.30579».condLocationFisherInfoRV_dyadic_add_gaussianReal_le`,
  `condDiffEntropyRV_add_superadditive`, `condDiffEntropyRV_normSum_ge`: dyadic conditional Fisher
  bounds, entropy jump superadditivity, and normalized-sum entropy lower bound.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 4 (`\label{sec:proof}`), Eqs. (4.4)–(4.14), (4.22)–(4.36).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Normalized sums, covariate tuples, and product normalized-sum kernels -/

section Definitions

/-- Normalized sum $W_n = n^{-1/2} \sum_{i = 0}^{n - 1} \xi_i$ of a sequence of real random
variables. -/
@[expose] noncomputable def normSum {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».normSum`. -/
lemma normSum_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    normSum ξ n ω = (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ξ i ω := rfl

/-- Measurability of `normSum ξ n` when every `ξ i` is measurable. -/
lemma measurable_normSum {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) : Measurable (normSum ξ n) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hξ i)

/-- Covariate prefix tuple $\boldsymbol{\eta}_n = (\eta_0, \ldots, \eta_{n - 1})$. -/
@[expose] def covarVec {Ω 𝓨 : Type*} (η : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) (i : Fin n) : 𝓨 :=
  η i.1 ω

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».covarVec`. -/
lemma covarVec_def {Ω 𝓨 : Type*} (η : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) (i : Fin n) :
    covarVec η n ω i = η i.1 ω := rfl

/-- Measurability of `covarVec η n` when every `η i` is measurable. -/
lemma measurable_covarVec {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {η : ℕ → Ω → 𝓨} (hη : ∀ i, Measurable (η i)) (n : ℕ) : Measurable (covarVec η n) :=
  measurable_pi_iff.mpr fun i ↦ hη i.1

/-- Product kernel on `Fin n`: maps `y : Fin n → 𝓨` to `Measure.pi fun i ↦ κ (y i)` when `κ` is
a finite kernel. -/
@[expose] noncomputable def piFinKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) :
    ∀ n : ℕ, Kernel (Fin n → 𝓨) (Fin n → ℝ)
  | 0 => Kernel.const (Fin 0 → 𝓨) (Measure.dirac (isEmptyElim : Fin 0 → ℝ))
  | n + 1 =>
    let κ₀ : Kernel (Fin (n + 1) → 𝓨) ℝ :=
      κ.comap (fun y : Fin (n + 1) → 𝓨 ↦ y 0) (measurable_pi_apply 0)
    let κ_tail : Kernel (Fin (n + 1) → 𝓨) (Fin n → ℝ) :=
      (piFinKernel κ n).comap (fun y i ↦ y i.succ)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ)
    (κ₀ ×ₖ κ_tail).map (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm

/-- `piFinKernel κ n` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance isMarkovKernel_piFinKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] : ∀ n : ℕ, IsMarkovKernel (piFinKernel κ n)
  | 0 => by rw [piFinKernel]; infer_instance
  | n + 1 => by
    rw [piFinKernel]
    have _ : IsMarkovKernel (piFinKernel κ n) := isMarkovKernel_piFinKernel κ n
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm.measurable

/-- `piFinKernel κ n` is a finite kernel whenever `κ` is a finite kernel. -/
instance isFiniteKernel_piFinKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsFiniteKernel κ] : ∀ n : ℕ, IsFiniteKernel (piFinKernel κ n)
  | 0 => by rw [piFinKernel]; infer_instance
  | n + 1 => by
    rw [piFinKernel]
    have _ : IsFiniteKernel (piFinKernel κ n) := isFiniteKernel_piFinKernel κ n
    infer_instance

/-- Evaluation of `piFinKernel κ n` at `y : Fin n → 𝓨` equals `Measure.pi fun i ↦ κ (y i)`. -/
lemma piFinKernel_apply {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsFiniteKernel κ] :
    ∀ (n : ℕ) (y : Fin n → 𝓨), piFinKernel κ n y = Measure.pi fun i : Fin n ↦ κ (y i)
  | 0, y => by
    rw [piFinKernel, Kernel.const_apply]
    exact (Measure.pi_of_empty (fun i : Fin 0 ↦ κ (y i)) isEmptyElim).symm
  | n + 1, y => by
    rw [piFinKernel]
    have _ : IsFiniteKernel (piFinKernel κ n) := isFiniteKernel_piFinKernel κ n
    have hmp := (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ (y i)) 0).symm
    rw [Kernel.map_apply _ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm.measurable,
      Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, piFinKernel_apply κ n]
    simpa [Fin.succAbove_zero] using hmp.map_eq

/-- Normalized-sum product kernel sending `y : Fin n → 𝓨` to the law of
`x ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i` under `Measure.pi fun i : Fin n ↦ κ (y i)`. -/
@[expose] noncomputable def piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (n : ℕ) : Kernel (Fin n → 𝓨) ℝ :=
  (piFinKernel κ n).map (fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».piNormSumKernel`. -/
lemma piNormSumKernel_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) (n : ℕ) :
    piNormSumKernel κ n = (piFinKernel κ n).map
      (fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i) := rfl

/-- `piNormSumKernel κ n` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance isMarkovKernel_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (piNormSumKernel κ n) := by
  rw [piNormSumKernel_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Pointwise evaluation of `piNormSumKernel κ n` at `y : Fin n → 𝓨`. -/
lemma piNormSumKernel_apply {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsFiniteKernel κ] (n : ℕ) (y : Fin n → 𝓨) :
    piNormSumKernel κ n y = (Measure.pi fun i : Fin n ↦ κ (y i)).map
      (fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i) := by
  rw [piNormSumKernel_def, Kernel.map_apply _ (by fun_prop), piFinKernel_apply]

end Definitions

/-! ### Positivity of conditional variance under a.e. absolute continuity -/

section PositiveCondVariance

/-- Section 4, Eq. (4.4): if `κ y = condDistrib ξ η P y ≪ volume` for `P.map η`-a.e. `y`,
with `MemLp id 2 (κ y)` a.e. and integrable conditional variance, then `0 < condVarianceRV ξ η P`.
Requires `AEMeasurable η P` so that `P.map η` is a probability measure rather than `0`. -/
theorem sigma_sq_pos_of_ae_ac {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} {η : Ω → 𝓨} (hη : AEMeasurable η P)
    (h2 : ∀ᵐ y ∂(P.map η), MemLp id 2 (condDistrib ξ η P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib ξ η P y]) (P.map η))
    (hac : ∀ᵐ y ∂(P.map η), condDistrib ξ η P y ≪ volume) :
    0 < condVarianceRV ξ η P := by
  have _ : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη).mpr inferInstance
  have hnn : 0 ≤ condVarianceRV ξ η P := integral_nonneg fun _ ↦ variance_nonneg _ _
  refine hnn.lt_of_ne' fun h0 ↦ ?_
  have hvar_zero : ∀ᵐ y ∂(P.map η), Var[id; condDistrib ξ η P y] = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ variance_nonneg _ _)
      hvar_int).mp h0
  obtain ⟨y, hy_var, hy2, hy_ac⟩ := (hvar_zero.and (h2.and hac)).exists
  have hdirac : condDistrib ξ η P y = Measure.dirac (∫ x, x ∂(condDistrib ξ η P y)) :=
    eq_dirac_of_variance_id_eq_zero hy2 hy_var
  set c : ℝ := ∫ x, x ∂(condDistrib ξ η P y)
  have hκ0 : condDistrib ξ η P y {c} = 0 := hy_ac Real.volume_singleton
  rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_mem rfl] at hκ0
  exact one_ne_zero hκ0

end PositiveCondVariance

/-! ### Covariate product law, conditional distribution factorization, and variance invariance -/

section CondDistribFactorization

private lemma lintegral_pi_prod_eq_prod_lintegral {𝓨 : Type*} [MeasurableSpace 𝓨] {n : ℕ}
    (μ : Fin n → Measure 𝓨) [∀ i, IsProbabilityMeasure (μ i)] (f : Fin n → 𝓨 → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y : Fin n → 𝓨, (∏ i : Fin n, f i (y i)) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ z, f i z ∂(μ i) := by
  have hind : iIndepFun (fun (i : Fin n) (y : Fin n → 𝓨) ↦ f i (y i)) (Measure.pi μ) :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp f hf
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
      fun i ↦ (hf i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← (measurePreserving_eval μ i).map_eq, lintegral_map (hf i) (measurable_pi_apply i)]

/-- Extensionality for probability measures on product spaces `(ι → α) × (ι → β)`. -/
lemma ext_prod_pi {ι α β : Type*} [Finite ι] [MeasurableSpace α] [MeasurableSpace β]
    {M₁ M₂ : Measure ((ι → α) × (ι → β))} [IsProbabilityMeasure M₁]
    (huniv : M₁ Set.univ = M₂ Set.univ)
    (h : ∀ (A : ι → Set α) (B : ι → Set β), (∀ i, MeasurableSet (A i)) →
      (∀ i, MeasurableSet (B i)) →
      M₁ ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) = M₂ ((Set.univ.pi A) ×ˢ (Set.univ.pi B))) :
    M₁ = M₂ := by
  let C₁ : Set (Set (ι → α)) :=
    Set.univ.pi '' Set.univ.pi fun _ : ι ↦ {s : Set α | MeasurableSet s}
  let C₂ : Set (Set (ι → β)) :=
    Set.univ.pi '' Set.univ.pi fun _ : ι ↦ {t : Set β | MeasurableSet t}
  refine ext_of_generate_finite (Set.image2 (· ×ˢ ·) C₁ C₂)
    (generateFrom_eq_prod (C := C₁) (D := C₂) generateFrom_pi generateFrom_pi
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)).symm
    (isPiSystem_pi.prod isPiSystem_pi) ?_ huniv
  rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hA hB; exact h A B hA hB

/-- Pushforward of `Measure.pi (fun _ : Fin n ↦ ν₀ ⊗ₘ κ)` under coordinatewise grouping equals
`(Measure.pi fun _ : Fin n ↦ ν₀) ⊗ₘ piFinKernel κ n`. -/
lemma pi_compProd_map_arrowProd {𝓨 : Type*} [MeasurableSpace 𝓨]
    (ν₀ : Measure 𝓨) [IsProbabilityMeasure ν₀] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ]
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ν₀ ⊗ₘ κ).map
        (MeasurableEquiv.arrowProdEquivProdArrow 𝓨 ℝ (Fin n)) =
      (Measure.pi fun _ : Fin n ↦ ν₀) ⊗ₘ (piFinKernel κ n) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow 𝓨 ℝ (Fin n)
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ ν₀ ⊗ₘ κ).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine ext_prod_pi (by simp) fun A B hA hB ↦ ?_
  have hS_m := MeasurableSet.univ_pi hA; have hT_m := MeasurableSet.univ_pi hB
  rw [e.map_apply, show e ⁻¹' ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
      Set.univ.pi fun i : Fin n ↦ A i ×ˢ B i by
      ext q; simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        Set.mem_pi, forall_and], Measure.pi_pi, Measure.compProd_apply_prod hS_m hT_m]
  have hrhs1 : ∫⁻ y in Set.univ.pi A, piFinKernel κ n y (Set.univ.pi B)
        ∂(Measure.pi fun _ : Fin n ↦ ν₀) =
      ∫⁻ y : Fin n → 𝓨, ∏ i : Fin n, (A i).indicator (fun z ↦ κ z (B i)) (y i)
        ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
    rw [← lintegral_indicator hS_m]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Set.univ.pi A
    · rw [Set.indicator_of_mem hy, piFinKernel_apply κ n y, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Set.indicator_of_mem (hy i trivial)]
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨i, hi⟩ := by simpa only [Set.mem_univ_pi, not_forall] using hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi fun w ↦ κ w (B i))).symm
  rw [hrhs1, lintegral_pi_prod_eq_prod_lintegral (fun _ : Fin n ↦ ν₀)
      (fun i z ↦ (A i).indicator (fun w ↦ κ w (B i)) z)
      (fun i ↦ (κ.measurable_coe (hB i)).indicator (hA i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Measure.compProd_apply_prod (hA i) (hB i), ← lintegral_indicator (hA i)]

/-- Pushforward law of the covariate tuple `covarVec η n` for i.i.d. covariates. -/
theorem map_covarVec_eq_pi {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} {η : ℕ → Ω → 𝓨}
    (hη : ∀ i, Measurable (η i)) (hind : iIndepFun η P)
    (hident : ∀ i, P.map (η i) = P.map (η 0)) (n : ℕ) :
    P.map (covarVec η n) = Measure.pi fun _ : Fin n ↦ P.map (η 0) := by
  have hpi := (hind.precomp Fin.val_injective).map_fun_eq_pi_map
    (fun i : Fin n ↦ (hη i.1).aemeasurable)
  change P.map (covarVec η n) = Measure.pi fun i : Fin n ↦ P.map (η i.1) at hpi
  simpa only [hident] using hpi

/-- Pushforward law of `covarVec η n` from an i.i.d. pair sequence `(η_i, ξ_i)`. -/
theorem map_covarVec_eq_pi_of_pairs {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (n : ℕ) :
    P.map (covarVec η n) = Measure.pi fun _ : Fin n ↦ P.map (η 0) := by
  refine map_covarVec_eq_pi hη (hind.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst))
    (fun i ↦ ?_) n
  have hm (j : ℕ) : P.map (η j) = (P.map (fun ω ↦ (η j ω, ξ j ω))).map Prod.fst := by
    rw [Measure.map_map measurable_fst ((hη j).prodMk (hξ j))]; rfl
  rw [hm i, hident i, ← hm 0]

/-- Regular conditional distribution of `normSum ξ n` given `covarVec η n` for i.i.d. pairs
`(η_i, ξ_i)`. -/
theorem condDistrib_normSum_ae {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (n : ℕ) :
    condDistrib (normSum ξ n) (covarVec η n) P =ᵐ[P.map (covarVec η n)]
      piNormSumKernel (condDistrib (ξ 0) (η 0) P) n := by
  set κ : Kernel 𝓨 ℝ := condDistrib (ξ 0) (η 0) P; set ν₀ : Measure 𝓨 := P.map (η 0)
  have hpair_eq (i : ℕ) : P.map (fun ω ↦ (η i ω, ξ i ω)) = ν₀ ⊗ₘ κ := by
    rw [hident i, compProd_map_condDistrib (hη 0).aemeasurable (hξ 0).aemeasurable]
  have hmap_fin : P.map (fun ω (i : Fin n) ↦ (η i.1 ω, ξ i.1 ω)) =
      Measure.pi fun _ : Fin n ↦ ν₀ ⊗ₘ κ :=
    ((hind.precomp Fin.val_injective).map_fun_eq_pi_map
      (fun i : Fin n ↦ ((hη i.1).prodMk (hξ i.1)).aemeasurable)).trans (by simp_rw [hpair_eq])
  let e := MeasurableEquiv.arrowProdEquivProdArrow 𝓨 ℝ (Fin n)
  have hmap_tuple : P.map (fun ω ↦ (covarVec η n ω, fun i : Fin n ↦ ξ i.1 ω)) =
      (Measure.pi fun _ : Fin n ↦ ν₀) ⊗ₘ (piFinKernel κ n) := by
    rw [show (fun ω ↦ (covarVec η n ω, fun i : Fin n ↦ ξ i.1 ω)) =
        e ∘ fun ω (i : Fin n) ↦ (η i.1 ω, ξ i.1 ω) from rfl,
      ← Measure.map_map e.measurable (measurable_pi_iff.mpr fun i ↦ (hη i.1).prodMk (hξ i.1)),
      hmap_fin, pi_compProd_map_arrowProd ν₀ κ n]
  let g : (Fin n → ℝ) → ℝ := fun x ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i
  have hg : Measurable g := by fun_prop
  have hmap_joint : P.map (fun ω ↦ (covarVec η n ω, normSum ξ n ω)) =
      P.map (covarVec η n) ⊗ₘ piNormSumKernel κ n := by
    calc P.map (fun ω ↦ (covarVec η n ω, normSum ξ n ω))
      _ = (P.map (fun ω ↦ (covarVec η n ω, fun i : Fin n ↦ ξ i.1 ω))).map (Prod.map id g) := by
          rw [Measure.map_map (measurable_id.prodMap hg)
            ((measurable_covarVec hη n).prodMk (measurable_pi_iff.mpr fun i ↦ hξ i.1))]
          congr 1; ext ω; · rfl
          change normSum ξ n ω = g (fun i : Fin n ↦ ξ i.1 ω)
          dsimp only [normSum, g]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω)]
      _ = ((Measure.pi fun _ : Fin n ↦ ν₀) ⊗ₘ (piFinKernel κ n)).map (Prod.map id g) :=
          congrArg (Measure.map (Prod.map id g)) hmap_tuple
      _ = P.map (covarVec η n) ⊗ₘ piNormSumKernel κ n := by
          rw [← Measure.compProd_map hg, map_covarVec_eq_pi_of_pairs hξ hη hind hident n,
            piNormSumKernel_def]
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_covarVec hη n) (measurable_normSum hξ n) hmap_joint

/-- Almost-everywhere square-integrability of `piNormSumKernel κ n y`. -/
lemma ae_memLp_id_two_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (n : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ ν₀), MemLp id 2 (piNormSumKernel κ n y) := by
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ ν₀), ∀ i : Fin n, MemLp id 2 (κ (y i)) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).quasiMeasurePreserving.ae h2
  filter_upwards [hae] with y hy
  rw [piNormSumKernel_apply, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  refine MemLp.const_mul ?_ (Real.sqrt n)⁻¹
  simpa [Finset.sum_fn] using memLp_finsetSum' Finset.univ fun i _ ↦
    (hy i).comp_measurePreserving (measurePreserving_eval (fun j : Fin n ↦ κ (y j)) i)

private lemma variance_id_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (n : ℕ) {y : Fin n → 𝓨}
    (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) :
    Var[id; piNormSumKernel κ n y] = (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; κ (y i)] := by
  rw [piNormSumKernel_apply, variance_id_map (by fun_prop)]
  change Var[fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i;
      Measure.pi fun i : Fin n ↦ κ (y i)] = _
  rw [variance_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  congr 1
  simpa [Finset.sum_fn] using variance_sum_pi (μ := fun i : Fin n ↦ κ (y i))
    (X := fun _ : Fin n ↦ id) hy

/-- A.e. square-integrability of `condDistrib (normSum ξ n) (covarVec η n) P`. -/
lemma ae_memLp_id_two_condDistrib_normSum {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y)) (n : ℕ) :
    ∀ᵐ y ∂(P.map (covarVec η n)),
      MemLp id 2 (condDistrib (normSum ξ n) (covarVec η n) P y) := by
  have hpi := ae_memLp_id_two_piNormSumKernel (condDistrib (ξ 0) (η 0) P) h2 n
  rw [← map_covarVec_eq_pi_of_pairs hξ hη hind hident n] at hpi
  filter_upwards [condDistrib_normSum_ae hξ hη hind hident n, hpi] with y hcd hm; rwa [hcd]

private lemma ae_variance_condDistrib_normSum {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y)) (n : ℕ) :
    (fun y ↦ Var[id; condDistrib (normSum ξ n) (covarVec η n) P y]) =ᵐ[
        Measure.pi fun _ : Fin n ↦ P.map (η 0)]
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; condDistrib (ξ 0) (η 0) P (y i)] := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  have hae_coord : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ P.map (η 0)),
      ∀ i : Fin n, MemLp id 2 (condDistrib (ξ 0) (η 0) P (y i)) := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P.map (η 0)) i).quasiMeasurePreserving.ae h2
  have hae_cd := condDistrib_normSum_ae hξ hη hind hident n
  rw [map_covarVec_eq_pi_of_pairs hξ hη hind hident n] at hae_cd
  filter_upwards [hae_cd, hae_coord] with y hcd hy
  rw [hcd, variance_id_piNormSumKernel (condDistrib (ξ 0) (η 0) P) n hy]

/-- Integrability of conditional variance for `normSum ξ n` given `covarVec η n`. -/
lemma integrable_condVariance_normSum {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (n : ℕ) :
    Integrable (fun y ↦ Var[id; condDistrib (normSum ξ n) (covarVec η n) P y])
      (P.map (covarVec η n)) := by
  set ν₀ := P.map (η 0)
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  have hint_sum : Integrable (fun y : Fin n → 𝓨 ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; condDistrib (ξ 0) (η 0) P (y i)])
      (Measure.pi fun _ : Fin n ↦ ν₀) := Integrable.const_mul (by
    simpa [Finset.sum_fn] using integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).integrable_comp_of_integrable hvar_int) _
  rw [map_covarVec_eq_pi_of_pairs hξ hη hind hident n]
  exact hint_sum.congr (ae_variance_condDistrib_normSum hξ hη hind hident h2 n).symm

/-- Conditional variance invariance for i.i.d. normalized sums:
for `n ≥ 1`, `condVarianceRV (normSum ξ n) (covarVec η n) P = condVarianceRV (ξ 0) (η 0) P`. -/
theorem condVarianceRV_normSum_eq {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    {n : ℕ} (hn : 1 ≤ n) :
    condVarianceRV (normSum ξ n) (covarVec η n) P = condVarianceRV (ξ 0) (η 0) P := by
  set κ := condDistrib (ξ 0) (η 0) P; set ν₀ := P.map (η 0)
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  rw [condVarianceRV_def, condVariance_def, map_covarVec_eq_pi_of_pairs hξ hη hind hident n,
    integral_congr_ae (ae_variance_condDistrib_normSum hξ hη hind hident h2 n), integral_const_mul]
  have hint_i (i : Fin n) : Integrable (fun y : Fin n → 𝓨 ↦ Var[id; κ (y i)])
      (Measure.pi fun _ : Fin n ↦ ν₀) :=
    (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).integrable_comp_of_integrable hvar_int
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm (i : Fin n) : ∫ y : Fin n → 𝓨, Var[id; κ (y i)] ∂(Measure.pi fun _ : Fin n ↦ ν₀) =
      condVarianceRV (ξ 0) (η 0) P := by
    have hmap_i := (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).map_eq
    change _ = ∫ z, Var[id; κ z] ∂ν₀
    conv_rhs => rw [← hmap_i, integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmap_i]; exact hvar_int.aestronglyMeasurable)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

end CondDistribFactorization

/-! ### Shared product-measure, characteristic-function, and entropy integrability helpers -/

section ProductAndCharFunHelpers

private lemma charFun_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] (n : ℕ) (y : Fin n → 𝓨) (u : ℝ) :
    charFun (piNormSumKernel κ n y) u =
      ∏ i : Fin n, charFun (κ (y i)) ((Real.sqrt n)⁻¹ * u) := by
  rw [piNormSumKernel_apply, charFun_map_mul_comp (by fun_prop),
    iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [(measurePreserving_eval (fun j : Fin n ↦ κ (y j)) i).map_eq]

/-- Finite positive-part `lintegral` of conditional differential entropy for any Markov kernel with
square-integrable a.e. conditionals and integrable conditional variance. -/
lemma lintegral_diffEntropy_toENNReal_lt_top {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν) :
    ∫⁻ y, (diffEntropy (κ y)).toENNReal ∂ν < ∞ := by
  have hae_le : (fun y ↦ diffEntropy (κ y)) ≤ᵐ[ν]
      fun y ↦ ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1)) : ℝ) : EReal) :=
    h2.mono fun y hy ↦ diffEntropy_le_of_variance_le hy
      (by linarith [variance_nonneg id (κ y)]) (by linarith)
  have hint_ub : Integrable (fun y ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1))) ν := by
    refine ((hvar_int.add (integrable_const (1 : ℝ))).add
      (integrable_const |Real.log (2 * Real.pi * Real.exp 1)|)).const_mul 2⁻¹ |>.mono'
      ((Real.measurable_log.comp (measurable_const.mul
        ((measurable_condVariance κ).add measurable_const))).const_mul 2⁻¹).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hv_nn := variance_nonneg id (κ y)
    have hlog_nn := Real.log_nonneg (by linarith : 1 ≤ Var[id; κ y] + 1)
    have hlog_le := Real.log_le_sub_one_of_pos (by positivity : 0 < Var[id; κ y] + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      Real.log_mul (by positivity) (by positivity)]
    have habs := abs_add_le (Real.log (2 * Real.pi * Real.exp 1)) (Real.log (Var[id; κ y] + 1))
    rw [abs_of_nonneg hlog_nn] at habs; dsimp only [Pi.add_apply]; nlinarith
  have hle_enn : (fun y ↦ (diffEntropy (κ y)).toENNReal) ≤ᵐ[ν]
      fun y ↦ ‖2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1))‖ₑ := by
    filter_upwards [hae_le] with y hy
    rw [Real.eNorm_eq_ofReal_abs]
    set r := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1))
    refine (EReal.toENNReal_le_toENNReal hy).trans ?_
    rcases le_total 0 r with hr | hr
    · rw [← Real.coe_toNNReal r hr, ← EReal.coe_nnreal_eq_coe_real, EReal.toENNReal_coe,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr]
      exact ENNReal.ofReal_le_ofReal (le_abs_self r)
    · rw [EReal.toENNReal_eq_zero_iff.mpr (EReal.coe_nonpos.mpr hr)]; exact zero_le
  exact (lintegral_mono_ae hle_enn).trans_lt hint_ub.hasFiniteIntegral

/-- Rewrite `condDiffEntropyRV (normSum ξ n) (covarVec η n) P` in terms of `piNormSumKernel`. -/
lemma condDiffEntropyRV_normSum_eq {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (n : ℕ) :
    condDiffEntropyRV (normSum ξ n) (covarVec η n) P =
      condDiffEntropy (piNormSumKernel (condDistrib (ξ 0) (η 0) P) n)
        (Measure.pi fun _ : Fin n ↦ P.map (η 0)) := by
  conv_lhs => rw [condDiffEntropyRV_def, condDiffEntropy_def]
  refine (erealExpect_congr_ae ((condDistrib_normSum_ae hξ hη hind hident n).mono
    fun _ hy ↦ congrArg diffEntropy hy)).trans ?_
  rw [map_covarVec_eq_pi_of_pairs hξ hη hind hident n, ← condDiffEntropy_def]

end ProductAndCharFunHelpers

/-! ### Dyadic conditional Fisher-information subadditivity -/

section DyadicConditionalFisher

/-- An independent random variable `G` remains independent of `(normSum ξ N, covarVec η N)`. -/
lemma indepFun_gaussian_normSum_covarVec {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨} {G : Ω → ℝ}
    (hG_indep : IndepFun G (fun ω ↦ (fun i ↦ ξ i ω, fun i ↦ η i ω)) P) (N : ℕ) :
    IndepFun G (fun ω ↦ (normSum ξ N ω, covarVec η N ω)) P :=
  hG_indep.comp measurable_id
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd) :
      Measurable fun p : (ℕ → ℝ) × (ℕ → 𝓨) ↦
        ((Real.sqrt N)⁻¹ * ∑ i ∈ Finset.range N, p.1 i, fun i : Fin N ↦ p.2 i.1))

private lemma condLocationFisherInfoRV_normSum_add_gaussianReal_eq
    {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨} {G : Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i)) (hG : Measurable G)
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (hG_indep : IndepFun G (fun ω ↦ (fun i ↦ ξ i ω, fun i ↦ η i ω)) P)
    {t : ℝ} (ht : 0 < t) (hG_law : P.map G = gaussianReal 0 t.toNNReal) (N : ℕ) :
    condLocationFisherInfoRV (fun ω ↦ normSum ξ N ω + G ω) (covarVec η N) P =
      ∫ y : Fin N → 𝓨,
        gaussianSmoothedFisherInfo (piNormSumKernel (condDistrib (ξ 0) (η 0) P) N y) t
        ∂(Measure.pi fun _ : Fin N ↦ P.map (η 0)) := by
  have hae_add := condDistrib_add_gaussianReal_ae (measurable_normSum hξ N)
    (measurable_covarVec hη N) hG (indepFun_gaussian_normSum_covarVec hG_indep N) hG_law
  have hae_ns := condDistrib_normSum_ae hξ hη hind hident N
  rw [condLocationFisherInfoRV_def, condLocationFisherInfo_def, integral_congr_ae (by
    filter_upwards [hae_add, hae_ns] with y hy_add hy_ns
    rw [hy_add, hy_ns, locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht,
      ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_nonneg _ ht)]),
    map_covarVec_eq_pi_of_pairs hξ hη hind hident N]

private lemma piNormSumKernel_dyadic_factor {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] (m n₀ : ℕ) (y : Fin (2 ^ m * n₀) → 𝓨) :
    piNormSumKernel κ (2 ^ m * n₀) y =
      (Measure.pi fun j : Fin (2 ^ m) ↦
        piNormSumKernel κ n₀ (fun k : Fin n₀ ↦ y (finProdFinEquiv (j, k)))).map
        (fun z : Fin (2 ^ m) → ℝ ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ j : Fin (2 ^ m), z j) := by
  let block : Fin (2 ^ m) → Fin n₀ → 𝓨 := fun j k ↦ y (finProdFinEquiv (j, k))
  have _ : IsProbabilityMeasure
      ((Measure.pi fun j : Fin (2 ^ m) ↦ piNormSumKernel κ n₀ (block j)).map
        (fun z : Fin (2 ^ m) → ℝ ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ j : Fin (2 ^ m), z j)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_piNormSumKernel κ (2 ^ m * n₀) y u, charFun_map_mul_comp (by fun_prop),
    iIndepFun.charFun_map_fun_sum_eq_prod (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
  have hscalar : (Real.sqrt n₀)⁻¹ * ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) =
      (Real.sqrt ((2 ^ m * n₀ : ℕ) : ℝ))⁻¹ * u := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, mul_comm (Real.sqrt n₀)⁻¹ (Real.sqrt ((2 : ℝ) ^ m))⁻¹]
  have hrhs : (∏ j : Fin (2 ^ m), charFun
      ((Measure.pi fun i : Fin (2 ^ m) ↦ piNormSumKernel κ n₀ (block i)).map (fun f ↦ f j))
      ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u)) =
      ∏ j : Fin (2 ^ m), ∏ k : Fin n₀,
        charFun (κ (y (finProdFinEquiv (j, k)))) ((Real.sqrt ((2 ^ m * n₀ : ℕ) : ℝ))⁻¹ * u) :=
    Finset.prod_congr rfl fun j _ ↦ by
      have hmp := (measurePreserving_eval
        (fun i : Fin (2 ^ m) ↦ piNormSumKernel κ n₀ (block i)) j).map_eq
      rw [hmp, charFun_piNormSumKernel, hscalar]
  have hrhs2 : (∏ j : Fin (2 ^ m), ∏ k : Fin n₀,
      charFun (κ (y (finProdFinEquiv (j, k)))) ((Real.sqrt ((2 ^ m * n₀ : ℕ) : ℝ))⁻¹ * u)) =
      ∏ jk : Fin (2 ^ m) × Fin n₀,
        charFun (κ (y (finProdFinEquiv jk))) ((Real.sqrt ((2 ^ m * n₀ : ℕ) : ℝ))⁻¹ * u) :=
    (Fintype.prod_prod_type fun jk : Fin (2 ^ m) × Fin n₀ ↦
      charFun (κ (y (finProdFinEquiv jk))) ((Real.sqrt ((2 ^ m * n₀ : ℕ) : ℝ))⁻¹ * u)).symm
  rw [hrhs, hrhs2]
  exact Fintype.prod_equiv finProdFinEquiv.symm _ _ fun i ↦ by rw [finProdFinEquiv.apply_symm_apply]

private lemma integrable_gaussianSmoothedFisherInfo_comp {𝓨 α : Type*} [MeasurableSpace 𝓨]
    [MeasurableSpace α] (κ : Kernel α ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨}
    [IsProbabilityMeasure ν] {f : 𝓨 → α} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ gaussianSmoothedFisherInfo (κ (f y)) t) ν :=
  Integrable.of_bound ((measurable_gaussianSmoothedFisherInfo κ ht).comp hf).aestronglyMeasurable
    t⁻¹ (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (gaussianSmoothedFisherInfo_nonneg _ ht)]
      exact gaussianSmoothedFisherInfo_le_inv _ ht)

/-- Kernel-level dyadic monotonicity of Gaussian-smoothed conditional location Fisher information
along `n = 2 ^ m * n₀` (without requiring `StandardBorelSpace` or `Nonempty` on `𝓨`). -/
theorem integral_gaussianSmoothedFisherInfo_piNormSumKernel_dyadic_le
    {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ]
    (ν₀ : Measure 𝓨) [IsProbabilityMeasure ν₀] {t : ℝ} (ht : 0 < t) (m n₀ : ℕ) :
    ∫ y : Fin (2 ^ m * n₀) → 𝓨,
        gaussianSmoothedFisherInfo (piNormSumKernel κ (2 ^ m * n₀) y) t
        ∂(Measure.pi fun _ : Fin (2 ^ m * n₀) ↦ ν₀) ≤
      ∫ y₀ : Fin n₀ → 𝓨,
        gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ y₀) t
        ∂(Measure.pi fun _ : Fin n₀ ↦ ν₀) := by
  set N := 2 ^ m * n₀
  let block : Fin (2 ^ m) → (Fin N → 𝓨) → (Fin n₀ → 𝓨) :=
    fun j y k ↦ y (finProdFinEquiv (j, k))
  have hpoint (y : Fin N → 𝓨) :
      ((2 ^ m : ℕ) : ℝ) * gaussianSmoothedFisherInfo (piNormSumKernel κ N y) t ≤
        ∑ j : Fin (2 ^ m), gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ (block j y)) t := by
    let μ_y : ℕ → Measure ℝ := fun j ↦
      if h : j < 2 ^ m then piNormSumKernel κ n₀ (block ⟨j, h⟩ y) else Measure.dirac 0
    have _ (j : ℕ) : IsProbabilityMeasure (μ_y j) := by
      dsimp only [μ_y]; split_ifs <;> infer_instance
    have hμ_eq : (Measure.pi fun i : Fin (2 ^ m) ↦ μ_y i.1) =
        Measure.pi fun j : Fin (2 ^ m) ↦ piNormSumKernel κ n₀ (block j y) := by
      congr 1; ext j; simp [μ_y, j.isLt]
    have hpi := locationFisherInfo_pi_dyadic_sum_conv_gaussianReal_le μ_y m t.toNNReal
    rw [show ((Measure.pi fun i : Fin (2 ^ m) ↦ μ_y i.1).map
          (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) = piNormSumKernel κ N y from
        by rw [hμ_eq, ← piNormSumKernel_dyadic_factor κ m n₀ y],
      locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht,
      show (∑ i : Fin (2 ^ m), locationFisherInfo (μ_y i.1 ∗ gaussianReal 0 t.toNNReal)) =
        ∑ j : Fin (2 ^ m),
          ENNReal.ofReal (gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ (block j y)) t) from
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [μ_y, j.isLt, ↓reduceDIte]
          exact locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht] at hpi
    have htoReal := ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne hpi
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_nonneg _ ht)] using htoReal
  set ν_N := Measure.pi fun _ : Fin N ↦ ν₀; set ν_0 := Measure.pi fun _ : Fin n₀ ↦ ν₀
  have hm_block (j : Fin (2 ^ m)) : Measurable (block j) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hint_j (j : Fin (2 ^ m)) : Integrable (fun y : Fin N → 𝓨 ↦
      gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ (block j y)) t) ν_N :=
    integrable_gaussianSmoothedFisherInfo_comp (piNormSumKernel κ n₀) (hm_block j) ht
  have hint_le := integral_mono
    ((integrable_gaussianSmoothedFisherInfo_comp (piNormSumKernel κ N) measurable_id ht).const_mul
      _) (by simpa [Finset.sum_fn] using integrable_finsetSum Finset.univ fun j _ ↦ hint_j j)
    hpoint
  have hterm_j (j : Fin (2 ^ m)) :
      ∫ y : Fin N → 𝓨, gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ (block j y)) t ∂ν_N =
        ∫ y₀ : Fin n₀ → 𝓨, gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ y₀) t ∂ν_0 := by
    have hmap_j : ν_N.map (block j) = ν_0 := by
      dsimp only [ν_N, ν_0, block]; rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj
        (finProdFinEquiv.injective.comp fun _ _ h ↦ (Prod.mk.inj h).2)
    rw [← hmap_j, integral_map (hm_block j).aemeasurable
      (measurable_gaussianSmoothedFisherInfo (piNormSumKernel κ n₀) ht).aestronglyMeasurable]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j] at hint_le
  simp_rw [hterm_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint_le
  exact le_of_mul_le_mul_left hint_le (by positivity)

/-- Section 4, Eqs. (4.30)–(4.36): dyadic monotonicity of Gaussian-smoothed conditional location
Fisher information along `n = 2 ^ m * n₀`. -/
theorem condLocationFisherInfoRV_dyadic_add_gaussianReal_le
    {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨} {G : Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i)) (hG : Measurable G)
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (hG_indep : IndepFun G (fun ω ↦ (fun i ↦ ξ i ω, fun i ↦ η i ω)) P)
    {t : ℝ} (ht : 0 < t) (hG_law : P.map G = gaussianReal 0 t.toNNReal)
    (m : ℕ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    condLocationFisherInfoRV (fun ω ↦ normSum ξ (2 ^ m * n₀) ω + G ω)
        (covarVec η (2 ^ m * n₀)) P ≤
      condLocationFisherInfoRV (fun ω ↦ normSum ξ n₀ ω + G ω) (covarVec η n₀) P := by
  have _ := hn₀
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  rw [condLocationFisherInfoRV_normSum_add_gaussianReal_eq hξ hη hG hind hident hG_indep ht hG_law
      (2 ^ m * n₀),
    condLocationFisherInfoRV_normSum_add_gaussianReal_eq hξ hη hG hind hident hG_indep ht hG_law
      n₀]
  exact integral_gaussianSmoothedFisherInfo_piNormSumKernel_dyadic_le
    (condDistrib (ξ 0) (η 0) P) (P.map (η 0)) ht m n₀

end DyadicConditionalFisher

/-! ### Conditional differential entropy jump superadditivity and lower bound -/

section ConditionalEntropySuperadditive

private def piSplitEquiv (𝓨 : Type*) [MeasurableSpace 𝓨] {a b n : ℕ} (hab : a + b = n) :
    (Fin n → 𝓨) ≃ᵐ (Fin a → 𝓨) × (Fin b → 𝓨) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ 𝓨) (finSumFinEquiv.trans (finCongr hab))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ 𝓨))

private lemma measurePreserving_piSplitEquiv {𝓨 : Type*} [MeasurableSpace 𝓨] (ν₀ : Measure 𝓨)
    [IsProbabilityMeasure ν₀] {a b n : ℕ} (hab : a + b = n) :
    MeasurePreserving (piSplitEquiv 𝓨 hab) (Measure.pi fun _ : Fin n ↦ ν₀)
      ((Measure.pi fun _ : Fin a ↦ ν₀).prod (Measure.pi fun _ : Fin b ↦ ν₀)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ ν₀)).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν₀)
      (finSumFinEquiv.trans (finCongr hab))).symm)

private lemma piNormSumKernel_split_eq_conv {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n)
    (y : Fin n → 𝓨) :
    piNormSumKernel κ n y =
      ((piNormSumKernel κ a (piSplitEquiv 𝓨 hab y).1).map (Real.sqrt ((a : ℝ) / n) * ·)) ∗
        ((piNormSumKernel κ b (piSplitEquiv 𝓨 hab y).2).map (Real.sqrt ((b : ℝ) / n) * ·)) := by
  let f : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab)
  have _ : IsProbabilityMeasure
      ((piNormSumKernel κ a (piSplitEquiv 𝓨 hab y).1).map (Real.sqrt ((a : ℝ) / n) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure
      ((piNormSumKernel κ b (piSplitEquiv 𝓨 hab y).2).map (Real.sqrt ((b : ℝ) / n) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_piNormSumKernel, charFun_conv, charFun_map_mul, charFun_map_mul,
    charFun_piNormSumKernel, charFun_piNormSumKernel]
  have hc1 : (Real.sqrt a)⁻¹ * (Real.sqrt ((a : ℝ) / n) * u) = (Real.sqrt n)⁻¹ * u := by
    rw [Real.sqrt_div (Nat.cast_nonneg a)]
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)).ne']
  have hc2 : (Real.sqrt b)⁻¹ * (Real.sqrt ((b : ℝ) / n) * u) = (Real.sqrt n)⁻¹ * u := by
    rw [Real.sqrt_div (Nat.cast_nonneg b)]
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)).ne']
  have h1 (i : Fin a) : (piSplitEquiv 𝓨 hab y).1 i = y (f (Sum.inl i)) :=
    Equiv.piCongrLeft_symm_apply (fun _ ↦ 𝓨) f y (Sum.inl i)
  have h2 (j : Fin b) : (piSplitEquiv 𝓨 hab y).2 j = y (f (Sum.inr j)) :=
    Equiv.piCongrLeft_symm_apply (fun _ ↦ 𝓨) f y (Sum.inr j)
  simp_rw [hc1, hc2, h1, h2]
  rw [Fintype.prod_equiv f.symm (fun i ↦ charFun (κ (y i)) ((Real.sqrt n)⁻¹ * u))
    (fun s ↦ charFun (κ (y (f s))) ((Real.sqrt n)⁻¹ * u)) (fun i ↦ by rw [f.apply_symm_apply])]
  exact Fintype.prod_sum_type _

/-- Integrability of conditional variance for `piNormSumKernel κ n` under the product base
measure `Measure.pi (fun _ : Fin n ↦ P.map (η 0))`. -/
lemma integrable_condVariance_piNormSumKernel {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    (n : ℕ) :
    Integrable (fun y ↦ Var[id; piNormSumKernel (condDistrib (ξ 0) (η 0) P) n y])
      (Measure.pi fun _ : Fin n ↦ P.map (η 0)) := by
  have hi := integrable_condVariance_normSum hξ hη hind hident h2 hvar_int n
  have hae := condDistrib_normSum_ae hξ hη hind hident n
  rw [map_covarVec_eq_pi_of_pairs hξ hη hind hident n] at hi hae
  exact hi.congr (hae.mono fun _ hy ↦ by dsimp only; rw [hy])

/-- Integration of a first-coordinate function against a product measure whose second marginal
is a probability measure. -/
lemma integral_prod_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Integrable f μ) : ∫ p : α × β, f p.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  rw [integral_prod _ (hf.comp_fst ν)]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Integration of a second-coordinate function against a product measure whose first marginal
is a probability measure. -/
lemma integral_prod_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν] {f : β → ℝ}
    (hf : Integrable f ν) : ∫ p : α × β, f p.2 ∂(μ.prod ν) = ∫ y, f y ∂ν := by
  rw [integral_prod _ (hf.comp_snd μ)]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma erealExpect_piSplitEquiv_symm {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) {a b n : ℕ} (hab : a + b = n) :
    erealExpect (fun p ↦ diffEntropy (piNormSumKernel κ n ((piSplitEquiv 𝓨 hab).symm p)))
        ((Measure.pi fun _ : Fin a ↦ ν₀).prod (Measure.pi fun _ : Fin b ↦ ν₀)) =
      erealExpect (fun y ↦ diffEntropy (piNormSumKernel κ n y))
        (Measure.pi fun _ : Fin n ↦ ν₀) := by
  let e := piSplitEquiv 𝓨 hab
  have hmap : ((Measure.pi fun _ : Fin a ↦ ν₀).prod (Measure.pi fun _ : Fin b ↦ ν₀)).map e.symm =
      Measure.pi fun _ : Fin n ↦ ν₀ := by
    rw [← (measurePreserving_piSplitEquiv ν₀ hab).map_eq,
      Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
      Measure.map_id]
  have hae_meas : AEMeasurable (fun y ↦ diffEntropy (piNormSumKernel κ n y))
      (((Measure.pi fun _ : Fin a ↦ ν₀).prod (Measure.pi fun _ : Fin b ↦ ν₀)).map e.symm) := by
    rw [hmap]; exact aemeasurable_diffEntropy_kernel _ (ae_memLp_id_two_piNormSumKernel κ h2 n)
  rw [← erealExpect_map e.symm.measurable.aemeasurable hae_meas, hmap]

private lemma piNormSumKernel_diffEntropy_toReal_spec {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    {k : ℕ} (hk_bot : condDiffEntropyRV (normSum ξ k) (covarVec η k) P ≠ ⊥) :
    let κ := condDistrib (ξ 0) (η 0) P; let ν_k := Measure.pi fun _ : Fin k ↦ P.map (η 0)
    (∀ᵐ y ∂ν_k, ⊥ < diffEntropy (piNormSumKernel κ k y) ∧
      diffEntropy (piNormSumKernel κ k y) < ⊤) ∧
    Integrable (fun y ↦ (diffEntropy (piNormSumKernel κ k y)).toReal) ν_k ∧
    condDiffEntropyRV (normSum ξ k) (covarVec η k) P =
      ((∫ y, (diffEntropy (piNormSumKernel κ k y)).toReal ∂ν_k : ℝ) : EReal) := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  have h2k := ae_memLp_id_two_piNormSumKernel (condDistrib (ξ 0) (η 0) P) h2 k
  have hvark := integrable_condVariance_piNormSumKernel hξ hη hind hident h2 hvar_int k
  have hk_eq := condDiffEntropyRV_normSum_eq hξ hη hind hident k
  obtain ⟨hae, hint, heq⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt
    (aemeasurable_diffEntropy_kernel _ h2k) (lintegral_diffEntropy_toENNReal_lt_top _ h2k hvark)
    (by rw [← condDiffEntropy_def, ← hk_eq]; exact bot_lt_iff_ne_bot.mpr hk_bot)
  exact ⟨hae, hint, by rw [hk_eq, condDiffEntropy_def, heq]⟩

/-- Section 4, Eq. (4.24): superadditivity of conditional differential entropy for normalized sums
`m * condDiffEntropyRV (normSum ξ m) + n * condDiffEntropyRV (normSum ξ n) ≤
(m + n) * condDiffEntropyRV (normSum ξ (m + n))`. -/
theorem condDiffEntropyRV_add_superadditive {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) : EReal) * condDiffEntropyRV (normSum ξ m) (covarVec η m) P +
        ((n : ℝ) : EReal) * condDiffEntropyRV (normSum ξ n) (covarVec η n) P ≤
      (((m + n : ℕ) : ℝ) : EReal) *
        condDiffEntropyRV (normSum ξ (m + n)) (covarVec η (m + n)) P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hm_bot : condDiffEntropyRV (normSum ξ m) (covarVec η m) P = ⊥
  · rw [hm_bot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hm_pos), EReal.bot_add]; exact bot_le
  by_cases hn_bot : condDiffEntropyRV (normSum ξ n) (covarVec η n) P = ⊥
  · rw [hn_bot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hn_pos), EReal.add_bot]; exact bot_le
  set κ := condDistrib (ξ 0) (η 0) P; set ν₀ := P.map (η 0)
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  set ν_m := Measure.pi fun _ : Fin m ↦ ν₀; set ν_n := Measure.pi fun _ : Fin n ↦ ν₀
  set κ_m := piNormSumKernel κ m; set κ_n := piNormSumKernel κ n
  have h2m := ae_memLp_id_two_piNormSumKernel κ h2 m
  have h2n := ae_memLp_id_two_piNormSumKernel κ h2 n
  obtain ⟨hae_m_fin, hint_m, heq_m⟩ :=
    piNormSumKernel_diffEntropy_toReal_spec hξ hη hind hident h2 hvar_int hm_bot
  obtain ⟨hae_n_fin, hint_n, heq_n⟩ :=
    piNormSumKernel_diffEntropy_toReal_spec hξ hη hind hident h2 hvar_int hn_bot
  let e := piSplitEquiv 𝓨 (rfl : m + n = m + n)
  let lam : ℝ := Real.sqrt ((m : ℝ) / ((m + n : ℕ) : ℝ))
  have hlam_sq : lam ^ 2 = (m : ℝ) / ((m + n : ℕ) : ℝ) :=
    Real.sq_sqrt (div_nonneg hm_pos.le hmn_pos.le)
  have h1m_lam_sq : 1 - lam ^ 2 = (n : ℝ) / ((m + n : ℕ) : ℝ) := by
    rw [hlam_sq]; push_cast; field_simp [hmn_pos.ne']; ring
  have hlam_icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hmn_pos).mpr (by push_cast; linarith))⟩
  have hae_jump : (fun p : (Fin m → 𝓨) × (Fin n → 𝓨) ↦
        ((lam ^ 2 * (diffEntropy (κ_m p.1)).toReal +
          (1 - lam ^ 2) * (diffEntropy (κ_n p.2)).toReal : ℝ) : EReal)) ≤ᵐ[ν_m.prod ν_n]
      fun p ↦ diffEntropy (piNormSumKernel κ (m + n) (e.symm p)) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (h2m.and hae_m_fin),
      measurePreserving_snd.quasiMeasurePreserving.ae (h2n.and hae_n_fin)]
      with p ⟨h2₁, hb₁, ht₁⟩ ⟨h2₂, hb₂, ht₂⟩
    have hsp := piNormSumKernel_split_eq_conv κ hm hn rfl (e.symm p)
    rw [e.apply_symm_apply] at hsp
    have hsplit_p : piNormSumKernel κ (m + n) (e.symm p) =
        scaledConv (κ_m p.1) (κ_n p.2) lam := by rw [hsp, scaledConv_def, h1m_lam_sq]
    rw [hsplit_p, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
      EReal.coe_toReal ht₁.ne hb₁.ne', EReal.coe_toReal ht₂.ne hb₂.ne']
    exact entropy_jump_inequality h2₁ h2₂ hb₁ hb₂ hlam_icc
  have hint_m' : Integrable (fun y ↦ (diffEntropy (κ_m y)).toReal) ν_m := hint_m
  have hint_n' : Integrable (fun y ↦ (diffEntropy (κ_n y)).toReal) ν_n := hint_n
  have hint_1 := (hint_m'.comp_fst ν_n).const_mul (lam ^ 2)
  have hint_2 := (hint_n'.comp_snd ν_m).const_mul (1 - lam ^ 2)
  have hint_lhs : Integrable (fun p : (Fin m → 𝓨) × (Fin n → 𝓨) ↦
      lam ^ 2 * (diffEntropy (κ_m p.1)).toReal +
        (1 - lam ^ 2) * (diffEntropy (κ_n p.2)).toReal) (ν_m.prod ν_n) := hint_1.add hint_2
  have h_expect_le := erealExpect_mono_ae hae_jump
  rw [erealExpect_coe_of_integrable hint_lhs, erealExpect_piSplitEquiv_symm κ h2 rfl,
    ← condDiffEntropy_def, ← condDiffEntropyRV_normSum_eq hξ hη hind hident (m + n),
    integral_add hint_1 hint_2, integral_const_mul, integral_const_mul,
    integral_prod_fst_prob hint_m', integral_prod_snd_prob hint_n'] at h_expect_le
  have hmul := mul_le_mul_of_nonneg_left h_expect_le (EReal.coe_nonneg.mpr hmn_pos.le)
  rw [heq_m, heq_n, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  refine le_trans (le_of_eq ?_) hmul
  rw [← EReal.coe_mul, EReal.coe_eq_coe_iff, h1m_lam_sq, hlam_sq]
  dsimp only [κ_m, κ_n, ν_m, ν_n, κ, ν₀]; push_cast; field_simp [hmn_pos.ne']

/-- Section 4, Eq. (4.26): conditional differential entropy lower bound
`condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P + 2⁻¹ * log (n₀ / n) ≤
condDiffEntropyRV (normSum ξ n) (covarVec η n) P` for `1 ≤ n₀ < n`. -/
theorem condDiffEntropyRV_normSum_ge {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i))
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn₀n : n₀ < n) :
    condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P +
        ((2⁻¹ * Real.log ((n₀ : ℝ) / n) : ℝ) : EReal) ≤
      condDiffEntropyRV (normSum ξ n) (covarVec η n) P := by
  by_cases hn₀_bot : condDiffEntropyRV (normSum ξ n₀) (covarVec η n₀) P = ⊥
  · rw [hn₀_bot, EReal.bot_add]; exact bot_le
  set κ := condDistrib (ξ 0) (η 0) P; set ν₀ := P.map (η 0)
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  set k := n - n₀; have hk : 1 ≤ k := by omega
  have hsum_k : n₀ + k = n := Nat.add_sub_of_le hn₀n.le
  set ν_0 := Measure.pi fun _ : Fin n₀ ↦ ν₀; set ν_k := Measure.pi fun _ : Fin k ↦ ν₀
  set κ_0 := piNormSumKernel κ n₀; set κ_k := piNormSumKernel κ k
  have h2_0 := ae_memLp_id_two_piNormSumKernel κ h2 n₀
  have h2_k := ae_memLp_id_two_piNormSumKernel κ h2 k
  obtain ⟨hae_0_fin, hint_0, heq_0⟩ :=
    piNormSumKernel_diffEntropy_toReal_spec hξ hη hind hident h2 hvar_int hn₀_bot
  let e := piSplitEquiv 𝓨 hsum_k
  let c₁ : ℝ := Real.sqrt ((n₀ : ℝ) / n); let c₂ : ℝ := Real.sqrt ((k : ℝ) / n)
  have hc₁_pos : 0 < c₁ :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hn₀) (Nat.cast_pos.mpr (by omega)))
  have hlog_eq : Real.log c₁ = 2⁻¹ * Real.log ((n₀ : ℝ) / n) := by
    dsimp only [c₁]; rw [Real.log_sqrt (div_nonneg (Nat.cast_nonneg n₀) (Nat.cast_nonneg n))]; ring
  have hscale (c : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : MemLp id 2 μ) :
      IsProbabilityMeasure (μ.map (c * ·)) ∧ MemLp id 2 (μ.map (c * ·)) :=
    ⟨(Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr
        inferInstance,
      (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul c).aemeasurable).mpr
        (hm.const_mul c)⟩
  have hae_le : (fun p : (Fin n₀ → 𝓨) × (Fin k → 𝓨) ↦
        (((diffEntropy (κ_0 p.1)).toReal + 2⁻¹ * Real.log ((n₀ : ℝ) / n) : ℝ) : EReal)) ≤ᵐ[
          ν_0.prod ν_k]
      fun p ↦ diffEntropy (piNormSumKernel κ n (e.symm p)) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (h2_0.and hae_0_fin),
      measurePreserving_snd.quasiMeasurePreserving.ae h2_k] with p ⟨h2₁, hb₁, ht₁⟩ h2₂
    obtain ⟨_, hm₁⟩ := hscale c₁ h2₁; obtain ⟨_, hm₂⟩ := hscale c₂ h2₂
    have hsp := piNormSumKernel_split_eq_conv κ hn₀ hk hsum_k (e.symm p)
    rw [e.apply_symm_apply] at hsp
    have haff : diffEntropy ((κ_0 p.1).map (c₁ * ·)) =
        diffEntropy (κ_0 p.1) + ((Real.log c₁ : ℝ) : EReal) := by
      simpa [add_zero, abs_of_pos hc₁_pos] using
        InformationTheory.diffEntropy_map_affine (μ := κ_0 p.1) hc₁_pos.ne' 0
    rw [EReal.coe_add, EReal.coe_toReal ht₁.ne hb₁.ne', ← hlog_eq, ← haff, hsp]
    exact diffEntropy_le_conv_left hm₁ hm₂
  have hint_0' : Integrable (fun y ↦ (diffEntropy (κ_0 y)).toReal) ν_0 := hint_0
  have hint_lhs : Integrable (fun p : (Fin n₀ → 𝓨) × (Fin k → 𝓨) ↦
      (diffEntropy (κ_0 p.1)).toReal + 2⁻¹ * Real.log ((n₀ : ℝ) / n)) (ν_0.prod ν_k) :=
    (hint_0'.comp_fst ν_k).add (integrable_const _)
  have h_expect_le := erealExpect_mono_ae hae_le
  rw [erealExpect_coe_of_integrable hint_lhs, erealExpect_piSplitEquiv_symm κ h2 hsum_k,
    ← condDiffEntropy_def, ← condDiffEntropyRV_normSum_eq hξ hη hind hident n,
    integral_add (hint_0'.comp_fst ν_k) (integrable_const _), integral_prod_fst_prob hint_0',
    integral_const, probReal_univ, one_smul, EReal.coe_add, ← heq_0] at h_expect_le
  exact h_expect_le

end ConditionalEntropySuperadditive

end Papers.arxiv_2608_30579
