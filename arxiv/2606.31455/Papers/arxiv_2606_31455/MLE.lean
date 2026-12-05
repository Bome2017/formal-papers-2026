module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2606_31455.Convolution
public import Papers.arxiv_2606_31455.LimitTheorems
public import Papers.arxiv_2606_31455.Renewal

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Empirical Likelihood and Complete-Data CLT for Renewal Chains (`arXiv:2606.31455`)

Formalizes the first half of Section 5 (`\label{sec:mle}`, lines 1667--1860) of Leonidas
Kordalis and Samis Trevezas, *"Discrete time-multidimensional renewal theory and applications"*
(`arXiv:2606.31455`, `main.tex`). The exact nonparametric MLE
and its asymptotic normality (lines 1862--1993) are formalized in `ExactMLE.lean`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `ageVec`, `censoring_event_iff`, `not_le_iff_exists_lt`, `censorSet`, `censorWitness`,
  `upperTailProb`: age vector $U_m = m - S_{N(m)}$, censoring event, upper set $A(u)$, and
  tail probability $\overline{F}_g(u)$.
- `empCount`, `censorCount`, `npLikelihood`, `npLogLik`, `empEstimator`:
  empirical counts $N_x(m)$, upper-set count $N_{A(U_m)}(m)$, nonparametric likelihood $L_m(g)$
  and log-likelihood $\ell_m(g)$, and complete-data estimator $\widetilde{f}(x; m)$.
- `empCovMatrix`, `tendstoInDistribution_empEstimator`:
  asymptotic covariance $\Sigma_{f,r}$ and complete-data CLT (`\label{lem:clt-ftilde}`).

## Source correspondence

- `\eqref{eq:U-def-mle}`, `\eqref{eq:censoring-event}`, `\label{rem:tail-meaning}`,
  `\eqref{eq:notle-meaning}`, `\eqref{eq:Fbar-def-mle}`: `ageVec`, `censoring_event_iff`,
  `not_le_iff_exists_lt`, `censorSet`, `censorSet_fin2_example`,
  `orthant_ssubset_censorSet_fin2_example`, `upperTailProb`, `hasSum_upperTailProb`,
  `upperTailProb_eq_measureReal`.
- `\eqref{eq:likelihood-mle}`, `\eqref{eq:counts-mle}`, `\eqref{eq:likelihood-counts}`,
  `\eqref{eq:M-est}`, `\eqref{eq:A-u-def}`, `\eqref{eq:loglik-np}`: `empCount`, `censorCount`,
  `npLikelihood_eq_prod_pow`, `npLikelihood_eq_tprod_pow`, `npLogLik_eq_sum_empCount`,
  `npLogLik_eq_tsum_empCount`, `empEstimator`.
- `\label{lem:clt-ftilde}`, `\eqref{eq:clt-ftilde}`, `\eqref{eq:Sigma-f}`:
  `empCovMatrix`, `tendstoInDistribution_empEstimator`.
-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Private Helpers -/

private lemma measurable_eval_countable {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    {Y : ι → Ω → E} {σ : Ω → ι} (hY : ∀ i, Measurable (Y i)) (hσ : Measurable σ) :
    Measurable (fun ω ↦ Y (σ ω) ω) := fun U hU ↦ by
  rw [show (fun ω ↦ Y (σ ω) ω) ⁻¹' U = ⋃ i : ι, σ ⁻¹' {i} ∩ Y i ⁻¹' U by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨σ ω, rfl, h⟩, fun ⟨i, hi, hY'⟩ ↦ hi.symm ▸ hY'⟩]
  exact MeasurableSet.iUnion fun i ↦ (hσ (measurableSet_singleton i)).inter (hY i hU)

private lemma aemeasurable_eval_countable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    {Y : ι → Ω → E} {σ : Ω → ι} (hY : ∀ i, AEMeasurable (Y i) P) (hσ : AEMeasurable σ P) :
    AEMeasurable (fun ω ↦ Y (σ ω) ω) P :=
  (measurable_eval_countable (fun i ↦ (hY i).measurable_mk) hσ.measurable_mk).aemeasurable.congr
    <| by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hY i).ae_eq_mk.symm, hσ.ae_eq_mk.symm] with
        ω hYω hσω
      rw [hσω, hYω]

private lemma tendstoInDistribution_congr_target_law {ι E Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ι → Ω → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter ι}
    (hX : TendstoInDistribution X l Z₁ (fun _ ↦ P) P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) : TendstoInDistribution X l Z₂ (fun _ ↦ P) P₂ :=
  ⟨hX.forall_aemeasurable, hZ₂, (ProbabilityMeasure.toMeasure_injective hmap :
    (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩) ▸ hX.tendsto⟩

private lemma hasSum_ite_finset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    HasSum (fun a ↦ if a ∈ s then f a else 0) (∑ a ∈ s, f a) := by
  simpa [Finset.sum_ite_eq'] using hasSum_sum (s := s) fun b _ ↦ hasSum_ite_eq b (f b)

private lemma hasSum_of_support_subset_finset {α : Type*} {f : α → ℝ} {s : Finset α}
    (hf : ∀ a ∉ s, f a = 0) : HasSum f (∑ a ∈ s, f a) := by
  classical
  exact (hasSum_ite_finset s f).congr_fun fun a ↦ by split_ifs with ha <;> [rfl; exact hf a ha]

/-! ### Age Vector, Censoring Event, and Upper-Set Tail (Section 5) -/

section AgeAndCensoring

variable {Ω : Type*} {d : ℕ}

/-- Age vector $U_m = m - S_{N(m)} \in \mathbb{N}^d$ (`\eqref{eq:U-def-mle}`). -/
noncomputable def ageVec (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) : Fin d → ℕ :=
  m - renewalEpoch X (multiCount X m ω) ω

theorem ageVec_def (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    ageVec X m ω = m - renewalEpoch X (multiCount X m ω) ω := (rfl)

/-- On non-explosive paths, the last renewal epoch satisfies $S_{N(m)} \le_d m$. -/
theorem renewalEpoch_multiCount_le {X : ℕ → Ω → Fin d → ℕ} {m : Fin d → ℕ} {ω : Ω}
    (h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ m) : renewalEpoch X (multiCount X m ω) ω ≤ m :=
  (le_multiCount_iff h).mp le_rfl

/-- On non-explosive paths, $S_{N(m)} + U_m = m$ (`\eqref{eq:U-def-mle}`). -/
theorem renewalEpoch_multiCount_add_ageVec {X : ℕ → Ω → Fin d → ℕ} {m : Fin d → ℕ} {ω : Ω}
    (h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ m) :
    renewalEpoch X (multiCount X m ω) ω + ageVec X m ω = m := by
  ext u; exact Nat.add_sub_of_le (renewalEpoch_multiCount_le h u)

@[fun_prop] theorem measurable_ageVec [MeasurableSpace Ω] {X : ℕ → Ω → Fin d → ℕ}
    (hX : ∀ n, Measurable (X n)) (m : Fin d → ℕ) : Measurable (ageVec X m) :=
  (measurable_of_countable (fun v : Fin d → ℕ ↦ m - v)).comp <|
    measurable_eval_countable (ι := ℕ) (measurable_renewalEpoch hX) (measurable_multiCount hX m)

@[fun_prop] theorem aemeasurable_ageVec [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (m : Fin d → ℕ) :
    AEMeasurable (ageVec X m) P :=
  (measurable_of_countable (fun v : Fin d → ℕ ↦ m - v)).comp_aemeasurable <|
    aemeasurable_eval_countable (ι := ℕ) (aemeasurable_renewalEpoch hX)
      (aemeasurable_multiCount hX m)

/-- Equation `\eqref{eq:censoring-event}`: on non-explosive paths,
$S_{N(m)+1} \not\le_d m \iff X_{N(m)+1} \not\le_d U_m$. -/
theorem censoring_event_iff {X : ℕ → Ω → Fin d → ℕ} {m : Fin d → ℕ} {ω : Ω}
    (h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ m) :
    ¬ renewalEpoch X (multiCount X m ω + 1) ω ≤ m ↔
      ¬ X (multiCount X m ω) ω ≤ ageVec X m ω := by
  have hle := renewalEpoch_multiCount_le h
  refine not_congr ⟨fun h1 u ↦ Nat.le_sub_of_add_le' (by simpa [renewalEpoch_succ] using h1 u),
    fun h1 u ↦ ?_⟩
  rw [renewalEpoch_succ, Pi.add_apply, add_comm]
  exact Nat.add_le_of_le_sub (hle u) (by simpa [ageVec_def] using h1 u)

/-- On non-explosive paths, $X_{N(m)+1} \not\le_d U_m$ (`\eqref{eq:censoring-event}`). -/
theorem not_le_ageVec_next {X : ℕ → Ω → Fin d → ℕ} {m : Fin d → ℕ} {ω : Ω}
    (h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ m) : ¬ X (multiCount X m ω) ω ≤ ageVec X m ω :=
  (censoring_event_iff h).mp ((multiCount_eq_iff h).mp rfl).2

/-- Equation `\eqref{eq:notle-meaning}` (`\label{rem:tail-meaning}`):
$k \not\le_d u \iff \exists j, u_j < k_j$. -/
theorem not_le_iff_exists_lt {k u : Fin d → ℕ} : ¬ k ≤ u ↔ ∃ j : Fin d, u j < k j := by
  simp [Pi.le_def]

/-- Upper censoring set $A(u) = \{k \in \mathbb{N}^d : k \not\le_d u\}$ (`\eqref{eq:A-u-def}`). -/
def censorSet (u : Fin d → ℕ) : Set (Fin d → ℕ) := {k | ¬ k ≤ u}

theorem censorSet_def (u : Fin d → ℕ) : censorSet u = {k | ¬ k ≤ u} := (rfl)
@[simp] theorem mem_censorSet {u k : Fin d → ℕ} : k ∈ censorSet u ↔ ¬ k ≤ u := Iff.rfl

instance instDecidableMemCensorSet (k u : Fin d → ℕ) : Decidable (k ∈ censorSet u) :=
  inferInstanceAs (Decidable (¬ k ≤ u))

theorem mem_censorSet_iff_exists_lt {u k : Fin d → ℕ} :
    k ∈ censorSet u ↔ ∃ j : Fin d, u j < k j := not_le_iff_exists_lt

theorem censorSet_eq_compl_boxIic (u : Fin d → ℕ) :
    censorSet u = (boxIic u : Set (Fin d → ℕ))ᶜ := by ext k; simp [mem_censorSet, mem_boxIic]

/-- Canonical point $u + (1, \dots, 1)$ lying in $A(u)$ whenever $d \ge 1$. -/
def censorWitness (u : Fin d → ℕ) : Fin d → ℕ := fun j ↦ u j + 1

theorem censorWitness_def (u : Fin d → ℕ) : censorWitness u = fun j ↦ u j + 1 := (rfl)
@[simp] theorem censorWitness_apply (u : Fin d → ℕ) (j : Fin d) :
    censorWitness u j = u j + 1 := (rfl)

theorem censorWitness_mem_censorSet [NeZero d] (u : Fin d → ℕ) :
    censorWitness u ∈ censorSet u := mem_censorSet_iff_exists_lt.mpr ⟨0, Nat.lt_succ_self (u 0)⟩

theorem censorSet_nonempty [NeZero d] (u : Fin d → ℕ) : (censorSet u).Nonempty :=
  ⟨censorWitness u, censorWitness_mem_censorSet u⟩

/-- Remark `\label{rem:tail-meaning}` explicit $d = 2$ example (L1716--1722):
$\{(x_1, x_2) \not\le_2 (2, 3)\} = \{x_1 \ge 3\} \cup \{x_2 \ge 4\}$. -/
theorem censorSet_fin2_example :
    censorSet (![2, 3] : Fin 2 → ℕ) = {x : Fin 2 → ℕ | 3 ≤ x 0} ∪ {x : Fin 2 → ℕ | 4 ≤ x 1} := by
  ext x; rw [mem_censorSet_iff_exists_lt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega

/-- Remark `\label{rem:tail-meaning}` strict inclusion (L1724--1725):
$\{x_1 \ge 3, x_2 \ge 4\} \subsetneq A(2, 3)$. -/
theorem orthant_ssubset_censorSet_fin2_example :
    {x : Fin 2 → ℕ | 3 ≤ x 0 ∧ 4 ≤ x 1} ⊂ censorSet (![2, 3] : Fin 2 → ℕ) := by
  rw [censorSet_fin2_example, Set.ssubset_iff_subset_ne]
  refine ⟨fun _ hx ↦ Or.inl hx.1, fun heq ↦ ?_⟩
  have hmem : (![3, 0] : Fin 2 → ℕ) ∈
      {x : Fin 2 → ℕ | 3 ≤ x 0} ∪ {x : Fin 2 → ℕ | 4 ≤ x 1} := Or.inl (by decide)
  rw [← heq] at hmem; exact absurd hmem.2 (by decide)

/-- Upper-set tail probability $\overline{F}_g(u) = 1 - \sum_{k \le_d u} g(k)$
(`\eqref{eq:Fbar-def-mle}`). -/
noncomputable def upperTailProb (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) : ℝ :=
  1 - ∑ k ∈ boxIic u, (g k).toReal

theorem upperTailProb_def (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) :
    upperTailProb g u = 1 - ∑ k ∈ boxIic u, (g k).toReal := (rfl)

theorem upperTailProb_eq_one_sub_pmfCDF (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) :
    upperTailProb g u = 1 - pmfCDF g u := by rw [upperTailProb_def, pmfCDF_apply]

/-- Series identity $\overline{F}_g(u) = \sum_{k \not\le_d u} g(k)$ (`\eqref{eq:Fbar-def-mle}`). -/
theorem hasSum_upperTailProb (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) :
    HasSum (fun k : Fin d → ℕ ↦ if k ∈ censorSet u then (g k).toReal else 0)
      (upperTailProb g u) := by
  classical
  have h1 : HasSum (fun k : Fin d → ℕ ↦ (g k).toReal) 1 := by
    simpa [pmfToMultiSeq_apply] using hasSum_pmfToMultiSeq g
  rw [upperTailProb_def]
  refine (h1.sub (hasSum_ite_finset (boxIic u) fun k ↦ (g k).toReal)).congr_fun fun k ↦ ?_
  by_cases hk : k ≤ u <;> simp [mem_censorSet, mem_boxIic, hk]

theorem upperTailProb_eq_tsum (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) :
    upperTailProb g u = ∑' k : Fin d → ℕ, if k ∈ censorSet u then (g k).toReal else 0 :=
  (hasSum_upperTailProb g u).tsum_eq.symm

theorem upperTailProb_nonneg (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) : 0 ≤ upperTailProb g u :=
  (hasSum_upperTailProb g u).nonneg fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]

theorem upperTailProb_le_one (g : PMF (Fin d → ℕ)) (u : Fin d → ℕ) : upperTailProb g u ≤ 1 := by
  have hnn : 0 ≤ ∑ k ∈ boxIic u, (g k).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rw [upperTailProb_def]; linarith

theorem le_upperTailProb_of_mem_censorSet (g : PMF (Fin d → ℕ)) {u k : Fin d → ℕ}
    (hk : k ∈ censorSet u) : (g k).toReal ≤ upperTailProb g u := by
  simpa [hk] using le_hasSum (hasSum_upperTailProb g u) k fun _ _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]

theorem sum_le_upperTailProb (g : PMF (Fin d → ℕ)) {u : Fin d → ℕ} {s : Finset (Fin d → ℕ)}
    (hs : ∀ k ∈ s, k ∈ censorSet u) : ∑ k ∈ s, (g k).toReal ≤ upperTailProb g u := by
  have hle := sum_le_hasSum s (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])
    (hasSum_upperTailProb g u)
  rwa [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (hs k hk)] at hle

/-- Probabilistic interpretation $\overline{F}_g(u) = \mathbb{P}(X_0 \not\le_d u)$
(`\eqref{eq:Fbar-def-mle}`). -/
theorem upperTailProb_eq_measureReal [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → Fin d → ℕ}
    {g : PMF (Fin d → ℕ)} (hX₀ : AEMeasurable X₀ P) (hlaw : P.map X₀ = g.toMeasure)
    (u : Fin d → ℕ) : P.real {ω | ¬ X₀ ω ≤ u} = upperTailProb g u := by
  have hmeas : MeasurableSet (censorSet u) := by
    rw [censorSet_eq_compl_boxIic]; exact (Finset.measurableSet _).compl
  change P.real (X₀ ⁻¹' censorSet u) = upperTailProb g u
  rw [← map_measureReal_apply_of_aemeasurable hX₀ hmeas, hlaw, censorSet_eq_compl_boxIic,
    probReal_compl_eq_one_sub (Finset.measurableSet _), upperTailProb_def]
  congr 1; rw [← sum_measureReal_singleton (boxIic u)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton g k (measurableSet_singleton k)]

end AgeAndCensoring

/-! ### Empirical Counts, Likelihood, Log-Likelihood, and Complete-Data Estimator (Section 5) -/

section CountsAndLikelihood

variable {Ω : Type*} {d : ℕ}

/-- Empirical count $N_x(m) = \sum_{n=1}^{N(m)} \mathbb{1}_{\{X_n = x\}}$
(`\eqref{eq:counts-mle}`). -/
noncomputable def empCount (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range (multiCount X m ω), if X i ω = x then 1 else 0

theorem empCount_def (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) :
    empCount X x m ω = ∑ i ∈ Finset.range (multiCount X m ω), if X i ω = x then 1 else 0 := (rfl)

theorem empCount_le_multiCount (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) :
    empCount X x m ω ≤ multiCount X m ω := by
  rw [empCount_def]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)

theorem empCount_pos_iff {X : ℕ → Ω → Fin d → ℕ} {x m : Fin d → ℕ} {ω : Ω} :
    0 < empCount X x m ω ↔ ∃ i < multiCount X m ω, X i ω = x := by
  rw [empCount_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [Finset.mem_range]
  refine ⟨fun ⟨i, hi, hp⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, by simp [heq]⟩⟩
  split_ifs at hp with h <;> [exact h; omega]

theorem empCount_eq_zero_of_forall_ne {X : ℕ → Ω → Fin d → ℕ} {x m : Fin d → ℕ} {ω : Ω}
    (h : ∀ i < multiCount X m ω, X i ω ≠ x) : empCount X x m ω = 0 :=
  Nat.eq_zero_of_not_pos fun hp ↦ by obtain ⟨i, hi, heq⟩ := empCount_pos_iff.mp hp; exact h i hi heq

/-- Finite-support count conservation $\sum_{x \in s} N_x(m) = N(m)$ (`\eqref{eq:counts-mle}`). -/
theorem sum_empCount_eq_multiCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    {s : Finset (Fin d → ℕ)} (hs : ∀ i < multiCount X m ω, X i ω ∈ s) :
    ∑ x ∈ s, empCount X x m ω = multiCount X m ω := by
  simp_rw [empCount_def]; rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl (g := fun _ ↦ 1) fun i hi ↦ by
    simp [hs i (Finset.mem_range.mp hi)]).trans (by simp)

/-- Global count conservation $\sum_{x \in \mathbb{N}^d} N_x(m) = N(m)$
(`\eqref{eq:counts-mle}`). -/
theorem hasSum_empCount_eq_multiCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    HasSum (fun x : Fin d → ℕ ↦ (empCount X x m ω : ℝ)) (multiCount X m ω : ℝ) := by
  classical
  let s : Finset (Fin d → ℕ) := (Finset.range (multiCount X m ω)).image (fun i ↦ X i ω)
  have hs : ∀ i < multiCount X m ω, X i ω ∈ s := fun i hi ↦
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hsum : ∑ x ∈ s, (empCount X x m ω : ℝ) = (multiCount X m ω : ℝ) := by
    exact_mod_cast sum_empCount_eq_multiCount X m ω hs
  exact hsum ▸ hasSum_of_support_subset_finset fun x hx ↦ by
    have hz : empCount X x m ω = 0 := empCount_eq_zero_of_forall_ne fun i hi heq ↦ by
      rw [← heq] at hx; exact hx (hs i hi)
    simp [hz]

theorem tsum_empCount_eq_multiCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    ∑' x : Fin d → ℕ, (empCount X x m ω : ℝ) = (multiCount X m ω : ℝ) :=
  (hasSum_empCount_eq_multiCount X m ω).tsum_eq

@[fun_prop] theorem measurable_empCount [MeasurableSpace Ω] {X : ℕ → Ω → Fin d → ℕ}
    (hX : ∀ n, Measurable (X n)) (x m : Fin d → ℕ) : Measurable (empCount X x m) :=
  measurable_eval_countable (ι := ℕ)
    (fun n ↦ Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
      (measurable_of_countable (fun y : Fin d → ℕ ↦ if y = x then (1 : ℕ) else 0)).comp (hX i))
    (measurable_multiCount hX m)

@[fun_prop] theorem aemeasurable_empCount [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (x m : Fin d → ℕ) :
    AEMeasurable (empCount X x m) P :=
  aemeasurable_eval_countable (ι := ℕ)
    (fun n ↦ Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
      (measurable_of_countable (fun y : Fin d → ℕ ↦ if y = x then (1 : ℕ) else 0))
        |>.comp_aemeasurable (hX i))
    (aemeasurable_multiCount hX m)

/-- Count of completed increments in $A(U_m)$ (`\eqref{eq:A-u-def}`). -/
noncomputable def censorCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range (multiCount X m ω), if ¬ X i ω ≤ ageVec X m ω then 1 else 0

theorem censorCount_def (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    censorCount X m ω =
      ∑ i ∈ Finset.range (multiCount X m ω), if ¬ X i ω ≤ ageVec X m ω then 1 else 0 := (rfl)

theorem censorCount_le_multiCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    censorCount X m ω ≤ multiCount X m ω := by
  rw [censorCount_def]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)

/-- Partition identity $\sum_{k \le_d U_m} N_k(m) + N_{A(U_m)}(m) = N(m)$. -/
theorem sum_empCount_boxIic_add_censorCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    (∑ k ∈ boxIic (ageVec X m ω), empCount X k m ω) + censorCount X m ω = multiCount X m ω := by
  simp_rw [empCount_def, censorCount_def]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ ↦ 1) fun i _ ↦ ?_).trans (by simp)
  by_cases h : X i ω ≤ ageVec X m ω <;> simp [mem_boxIic, h]

theorem empCount_le_censorCount_of_not_le (X : ℕ → Ω → Fin d → ℕ) {k m : Fin d → ℕ} {ω : Ω}
    (hk : ¬ k ≤ ageVec X m ω) : empCount X k m ω ≤ censorCount X m ω := by
  rw [empCount_def, censorCount_def]
  exact Finset.sum_le_sum fun i _ ↦ by by_cases heq : X i ω = k <;> simp [heq, hk]

theorem empCount_eq_zero_of_censorCount_eq_zero {X : ℕ → Ω → Fin d → ℕ} {k m : Fin d → ℕ} {ω : Ω}
    (hc : censorCount X m ω = 0) (hk : ¬ k ≤ ageVec X m ω) : empCount X k m ω = 0 :=
  Nat.eq_zero_of_le_zero (hc ▸ empCount_le_censorCount_of_not_le X hk)

/-- Equation `\eqref{eq:A-u-def}`: $N_{A(U_m)}(m) = \sum_{k \in A(U_m)} N_k(m)$. -/
theorem hasSum_censorCount_eq (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    HasSum (fun k : Fin d → ℕ ↦ if k ∈ censorSet (ageVec X m ω) then (empCount X k m ω : ℝ) else 0)
      (censorCount X m ω : ℝ) := by
  classical
  have hsub := (hasSum_empCount_eq_multiCount X m ω).sub
    (hasSum_ite_finset (boxIic (ageVec X m ω)) fun k ↦ (empCount X k m ω : ℝ))
  have hnat : ((∑ k ∈ boxIic (ageVec X m ω), empCount X k m ω : ℕ) : ℝ) +
      (censorCount X m ω : ℝ) = (multiCount X m ω : ℝ) := by
    exact_mod_cast sum_empCount_boxIic_add_censorCount X m ω
  rw [show (multiCount X m ω : ℝ) - ∑ k ∈ boxIic (ageVec X m ω), (empCount X k m ω : ℝ) =
      (censorCount X m ω : ℝ) by push_cast at hnat; linarith] at hsub
  exact hsub.congr_fun fun k ↦ by by_cases hk : k ≤ ageVec X m ω <;> simp [mem_censorSet, hk]

theorem censorCount_eq_tsum (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    (censorCount X m ω : ℝ) =
      ∑' k : Fin d → ℕ, if k ∈ censorSet (ageVec X m ω) then (empCount X k m ω : ℝ) else 0 :=
  (hasSum_censorCount_eq X m ω).tsum_eq.symm

@[fun_prop] theorem measurable_censorCount [MeasurableSpace Ω] {X : ℕ → Ω → Fin d → ℕ}
    (hX : ∀ n, Measurable (X n)) (m : Fin d → ℕ) : Measurable (censorCount X m) :=
  measurable_eval_countable (ι := ℕ × (Fin d → ℕ))
    (fun p ↦ Finset.measurable_fun_sum (Finset.range p.1) fun i _ ↦
      (measurable_of_countable (fun y : Fin d → ℕ ↦ if ¬ y ≤ p.2 then (1 : ℕ) else 0)).comp (hX i))
    ((measurable_multiCount hX m).prodMk (measurable_ageVec hX m))

@[fun_prop] theorem aemeasurable_censorCount [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (m : Fin d → ℕ) :
    AEMeasurable (censorCount X m) P :=
  aemeasurable_eval_countable (ι := ℕ × (Fin d → ℕ))
    (fun p ↦ Finset.aemeasurable_fun_sum (Finset.range p.1) fun i _ ↦
      (measurable_of_countable (fun y : Fin d → ℕ ↦ if ¬ y ≤ p.2 then (1 : ℕ) else 0))
        |>.comp_aemeasurable (hX i))
    ((aemeasurable_multiCount hX m).prodMk (aemeasurable_ageVec hX m))

/-- Nonparametric fixed-horizon likelihood
$L_m(g) = \bigl(\prod_{n=1}^{N(m)} g(X_n)\bigr)\, \overline{F}_g(U_m)$
(`\eqref{eq:likelihood-mle}`). -/
noncomputable def npLikelihood (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) : ℝ :=
  (∏ i ∈ Finset.range (multiCount X m ω), (g (X i ω)).toReal) * upperTailProb g (ageVec X m ω)

theorem npLikelihood_def (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) (g : PMF (Fin d → ℕ)) :
    npLikelihood X m ω g =
      (∏ i ∈ Finset.range (multiCount X m ω), (g (X i ω)).toReal) *
        upperTailProb g (ageVec X m ω) := (rfl)

theorem npLikelihood_nonneg (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) : 0 ≤ npLikelihood X m ω g :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (upperTailProb_nonneg g _)

/-- Count-based likelihood factorization `\eqref{eq:likelihood-counts}` on a finite support `s`. -/
theorem npLikelihood_eq_prod_pow (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) {s : Finset (Fin d → ℕ)}
    (hs : ∀ i < multiCount X m ω, X i ω ∈ s) :
    npLikelihood X m ω g =
      (∏ x ∈ s, (g x).toReal ^ empCount X x m ω) * upperTailProb g (ageVec X m ω) := by
  classical
  rw [npLikelihood_def]; congr 1
  have hfib : ∏ x ∈ s, (g x).toReal ^ empCount X x m ω =
      ∏ x ∈ s, ∏ i ∈ (Finset.range (multiCount X m ω)).filter (fun i ↦ X i ω = x),
        (g (X i ω)).toReal :=
    Finset.prod_congr rfl fun x _ ↦ by
      rw [show empCount X x m ω = ((Finset.range (multiCount X m ω)).filter (X · ω = x)).card by
        simp [empCount_def], ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hfib, Finset.prod_fiberwise_of_maps_to fun i hi ↦ hs i (Finset.mem_range.mp hi)]

/-- Equation `\eqref{eq:likelihood-counts}`: infinite-product count form
$L_m(g) = \bigl(\prod_{x \in \mathbb{N}^d} g(x)^{N_x(m)}\bigr)\, \overline{F}_g(U_m)$. -/
theorem npLikelihood_eq_tprod_pow (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) :
    npLikelihood X m ω g =
      (∏' x : Fin d → ℕ, (g x).toReal ^ empCount X x m ω) * upperTailProb g (ageVec X m ω) := by
  classical
  let s : Finset (Fin d → ℕ) := (Finset.range (multiCount X m ω)).image (fun i ↦ X i ω)
  have hs : ∀ i < multiCount X m ω, X i ω ∈ s := fun i hi ↦
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  rw [npLikelihood_eq_prod_pow X m ω g hs, tprod_eq_prod (s := s)]
  intro x hx; rw [empCount_eq_zero_of_forall_ne fun i hi heq ↦ hx (by rw [← heq]; exact hs i hi),
    pow_zero]

theorem npLikelihood_pos_iff {X : ℕ → Ω → Fin d → ℕ} {m : Fin d → ℕ} {ω : Ω}
    {g : PMF (Fin d → ℕ)} :
    0 < npLikelihood X m ω g ↔
      (∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal) ∧
        0 < upperTailProb g (ageVec X m ω) := by
  rw [npLikelihood_def]
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (multiCount X m ω), (g (X i ω)).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨fun hpos ↦ ?_, fun ⟨h1, h2⟩ ↦
    mul_pos (Finset.prod_pos fun i hi ↦ h1 i (Finset.mem_range.mp hi)) h2⟩
  have hprod_pos : 0 < ∏ i ∈ Finset.range (multiCount X m ω), (g (X i ω)).toReal :=
    hprod_nn.lt_of_ne' fun h0 ↦ hpos.ne' (by rw [h0, zero_mul])
  exact ⟨fun i hi ↦ ENNReal.toReal_nonneg.lt_of_ne' fun h0 ↦
      hprod_pos.ne' (Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0),
    (upperTailProb_nonneg g _).lt_of_ne' fun h0 ↦ hpos.ne' (by rw [h0, mul_zero])⟩

/-- Nonparametric log-likelihood
$\ell_m(g) = \sum_{n=1}^{N(m)} \log g(X_n) + \log \overline{F}_g(U_m)$
(`\eqref{eq:loglik-np}`). -/
noncomputable def npLogLik (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) : ℝ :=
  (∑ i ∈ Finset.range (multiCount X m ω), Real.log (g (X i ω)).toReal) +
    Real.log (upperTailProb g (ageVec X m ω))

theorem npLogLik_def (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) (g : PMF (Fin d → ℕ)) :
    npLogLik X m ω g =
      (∑ i ∈ Finset.range (multiCount X m ω), Real.log (g (X i ω)).toReal) +
        Real.log (upperTailProb g (ageVec X m ω)) := (rfl)

/-- Count-based log-likelihood form `\eqref{eq:loglik-np}` on a finite support `s`. -/
theorem npLogLik_eq_sum_empCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) {s : Finset (Fin d → ℕ)}
    (hs : ∀ i < multiCount X m ω, X i ω ∈ s) :
    npLogLik X m ω g =
      (∑ k ∈ s, (empCount X k m ω : ℝ) * Real.log (g k).toReal) +
        Real.log (upperTailProb g (ageVec X m ω)) := by
  classical
  rw [npLogLik_def]; congr 1
  have hfib : ∑ k ∈ s, (empCount X k m ω : ℝ) * Real.log (g k).toReal =
      ∑ k ∈ s, ∑ i ∈ (Finset.range (multiCount X m ω)).filter (fun i ↦ X i ω = k),
        Real.log (g (X i ω)).toReal :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show empCount X k m ω = ((Finset.range (multiCount X m ω)).filter (X · ω = k)).card by
        simp [empCount_def], ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hfib, Finset.sum_fiberwise_of_maps_to fun i hi ↦ hs i (Finset.mem_range.mp hi)]

/-- Equation `\eqref{eq:loglik-np}`: series count form
$\ell_m(g) = \sum_{k \in \mathbb{N}^d} N_k(m) \log g(k) + \log \overline{F}_g(U_m)$. -/
theorem npLogLik_eq_tsum_empCount (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) :
    npLogLik X m ω g =
      (∑' k : Fin d → ℕ, (empCount X k m ω : ℝ) * Real.log (g k).toReal) +
        Real.log (upperTailProb g (ageVec X m ω)) := by
  classical
  let s : Finset (Fin d → ℕ) := (Finset.range (multiCount X m ω)).image (fun i ↦ X i ω)
  have hs : ∀ i < multiCount X m ω, X i ω ∈ s := fun i hi ↦
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  rw [npLogLik_eq_sum_empCount X m ω g hs, tsum_eq_sum (s := s)]
  intro k hk; rw [empCount_eq_zero_of_forall_ne fun i hi heq ↦ hk (by rw [← heq]; exact hs i hi),
    Nat.cast_zero, zero_mul]

/-- On the positive-likelihood domain, $\ell_m(g) = \log L_m(g)$. -/
theorem npLogLik_eq_log_npLikelihood {X : ℕ → Ω → Fin d → ℕ} {m : Fin d → ℕ} {ω : Ω}
    {g : PMF (Fin d → ℕ)} (hobs : ∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal)
    (htail : 0 < upperTailProb g (ageVec X m ω)) :
    npLogLik X m ω g = Real.log (npLikelihood X m ω g) := by
  have hprod_ne : ∏ i ∈ Finset.range (multiCount X m ω), (g (X i ω)).toReal ≠ 0 :=
    (Finset.prod_pos fun i hi ↦ hobs i (Finset.mem_range.mp hi)).ne'
  rw [npLikelihood_def, Real.log_mul hprod_ne htail.ne',
    Real.log_prod fun i hi ↦ (hobs i (Finset.mem_range.mp hi)).ne', npLogLik_def]

/-- Complete-data empirical pmf estimator $\widetilde{f}(x; m) = N_x(m) / N(m)$, equal to `0`
when $N(m) = 0$ (`\eqref{eq:M-est}`). -/
noncomputable def empEstimator (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) : ℝ :=
  (empCount X x m ω : ℝ) / (multiCount X m ω : ℝ)

theorem empEstimator_def (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) :
    empEstimator X x m ω = (empCount X x m ω : ℝ) / (multiCount X m ω : ℝ) := (rfl)

@[simp] theorem empEstimator_eq_zero_of_multiCount_zero {X : ℕ → Ω → Fin d → ℕ}
    {x m : Fin d → ℕ} {ω : Ω} (h0 : multiCount X m ω = 0) : empEstimator X x m ω = 0 := by
  simp [empEstimator_def, h0]

theorem empEstimator_nonneg (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) :
    0 ≤ empEstimator X x m ω := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem empEstimator_le_one (X : ℕ → Ω → Fin d → ℕ) (x m : Fin d → ℕ) (ω : Ω) :
    empEstimator X x m ω ≤ 1 := by
  rcases eq_or_ne (multiCount X m ω) 0 with h0 | hne
  · simp [h0]
  · rw [empEstimator_def]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))).mpr
      (Nat.cast_le.mpr (empCount_le_multiCount X x m ω))

@[fun_prop] theorem measurable_empEstimator [MeasurableSpace Ω] {X : ℕ → Ω → Fin d → ℕ}
    (hX : ∀ n, Measurable (X n)) (x m : Fin d → ℕ) : Measurable (empEstimator X x m) :=
  ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_empCount hX x m)).div
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_multiCount hX m))

@[fun_prop] theorem aemeasurable_empEstimator [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (x m : Fin d → ℕ) :
    AEMeasurable (empEstimator X x m) P :=
  ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    (aemeasurable_empCount hX x m)).div
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
        (aemeasurable_multiCount hX m))

end CountsAndLikelihood

/-! ### Complete-Data CLT (Section 5, `\label{lem:clt-ftilde}`) -/

section EmpiricalCLT

/-- Asymptotic covariance matrix
$\Sigma_{f,r}(i, j) = f(x^i)(\mathbb{1}_{\{x^i = x^j\}} - f(x^j)) / \mu_\lambda$
(`\eqref{eq:Sigma-f}`). -/
noncomputable def empCovMatrix {d r : ℕ} (f : MultiSeq d) (muLam : ℝ)
    (pts : Fin r → Fin d → ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ f (pts i) * ((if pts i = pts j then (1 : ℝ) else 0) - f (pts j)) / muLam

/-- Definitional formula for `empCovMatrix`. -/
theorem empCovMatrix_def {d r : ℕ} (f : MultiSeq d) (muLam : ℝ) (pts : Fin r → Fin d → ℕ) :
    empCovMatrix f muLam pts =
      Matrix.of fun i j ↦
        f (pts i) * ((if pts i = pts j then (1 : ℝ) else 0) - f (pts j)) / muLam := (rfl)

@[simp] theorem empCovMatrix_apply {d r : ℕ} (f : MultiSeq d) (muLam : ℝ)
    (pts : Fin r → Fin d → ℕ) (i j : Fin r) :
    empCovMatrix f muLam pts i j =
      f (pts i) * ((if pts i = pts j then (1 : ℝ) else 0) - f (pts j)) / muLam := (rfl)

theorem isSymm_empCovMatrix {d r : ℕ} (f : MultiSeq d) (muLam : ℝ) (pts : Fin r → Fin d → ℕ) :
    (empCovMatrix f muLam pts).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, empCovMatrix_apply, empCovMatrix_apply]
  by_cases h : pts i = pts j
  · simp [h]
  · have h' : pts j ≠ pts i := Ne.symm h; simp only [h, h', ↓reduceIte]; ring

private lemma integral_indicator_eq_pmfSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X₀ : Ω → Fin d → ℕ} (hX₀ : AEMeasurable X₀ P) (x : Fin d → ℕ) :
    ∫ ω, (if X₀ ω = x then (1 : ℝ) else 0) ∂P = pmfSeq P X₀ x := by
  have hY_meas : MeasurableSet {ω | hX₀.mk X₀ ω = x} :=
    hX₀.measurable_mk (measurableSet_singleton x)
  have hae : (fun ω ↦ if X₀ ω = x then (1 : ℝ) else 0) =ᵐ[P]
      ({ω | hX₀.mk X₀ ω = x}).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hX₀.ae_eq_mk] with ω hω; by_cases h : hX₀.mk X₀ ω = x <;> simp [hω, h]
  have hset_ae : ({ω | hX₀.mk X₀ ω = x} : Set Ω) =ᵐ[P] {ω | X₀ ω = x} := by
    filter_upwards [hX₀.ae_eq_mk] with ω hω; simp [hω]
  rw [integral_congr_ae hae, MeasureTheory.integral_indicator_const (1 : ℝ) hY_meas, smul_eq_mul,
    mul_one, measureReal_congr hset_ae, pmfSeq_apply]

/-- Lemma `\label{lem:clt-ftilde}` (`\eqref{eq:clt-ftilde}`, `\eqref{eq:Sigma-f}`):
finite-dimensional central limit theorem for the complete-data empirical estimator
$\sqrt{|m|_1}(\widetilde{f}_r(m) - f_r) \xrightarrow{d} \mathcal{N}_r(0, \Sigma_{f,r})$ along
$m \stackrel{\lambda}{\to} \infty$. -/
theorem tendstoInDistribution_empEstimator
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d r : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {m : ℕ → Fin d → ℕ} (hm : TendstoAlongDir m lam)
    (pts : Fin r → Fin d → ℕ) {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (empCovMatrix (pmfSeq P (X 0)) (dirRenewalRate lam (coordMean P (X 0))) pts)) P') :
    TendstoInDistribution
      (fun t ω ↦ (√(l1Norm (m t) : ℝ)) •
        (WithLp.toLp 2 fun i : Fin r ↦ empEstimator X (pts i) (m t) ω - pmfSeq P (X 0) (pts i)))
      atTop Z (fun _ ↦ P) P' := by
  let f := pmfSeq P (X 0); let μ_lam := dirRenewalRate lam (coordMean P (X 0))
  have hμ_pos : 0 < μ_lam := dirRenewalRate_pos hlam hpos
  have hXmeas : ∀ n, AEMeasurable (X n) P := fun n ↦ (hid n).aemeasurable_fst
  let h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin r) := fun x ↦
    WithLp.toLp 2 fun i : Fin r ↦ (if x = pts i then (1 : ℝ) else 0) - f (pts i)
  have h_int_ind : ∀ k : Fin d → ℕ, Integrable (fun ω ↦ if X 0 ω = k then (1 : ℝ) else 0) P :=
    fun k ↦ Integrable.of_bound ((measurable_of_countable fun x : Fin d → ℕ ↦
      if x = k then (1 : ℝ) else 0).comp_aemeasurable (hXmeas 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by split_ifs <;> simp)
  have hLp : MemLp (fun ω ↦ h (X 0 ω)) 2 P :=
    MemLp.of_bound ((measurable_of_countable h).comp_aemeasurable (hXmeas 0)).aestronglyMeasurable
      (√(r : ℝ)) (Eventually.of_forall fun ω ↦ by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt <|
          (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
        dsimp only [h]; rw [Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs, abs_le]
        have h0 := pmfSeq_nonneg P (X 0) (pts i); have h1 := pmfSeq_le_one P (X 0) (pts i)
        split_ifs <;> constructor <;> linarith)
  have hmean : additiveMean P (X 0) h = 0 := by
    ext i; rw [additiveMean_apply (hLp.integrable one_le_two) i]
    change ∫ ω, ((if X 0 ω = pts i then (1 : ℝ) else 0) - f (pts i)) ∂P = 0
    rw [integral_sub (h_int_ind (pts i)) (integrable_const _),
      integral_indicator_eq_pmfSeq (hXmeas 0), integral_const, probReal_univ, one_smul, sub_self]
  have hcov : additiveCovMatrix P (X 0) h = μ_lam • empCovMatrix f μ_lam pts := by
    ext i j
    rw [additiveCovMatrix_apply hLp i j, hmean, PiLp.zero_apply, PiLp.zero_apply, mul_zero,
      sub_zero, Matrix.smul_apply, empCovMatrix_apply, smul_eq_mul, mul_div_cancel₀ _ hμ_pos.ne']
    let c := if pts i = pts j then (1 : ℝ) else 0
    have hprod_eq : (fun ω ↦ h (X 0 ω) i * h (X 0 ω) j) = fun ω ↦
        (c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
          f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) -
          f (pts i) * (if X 0 ω = pts j then (1 : ℝ) else 0) + f (pts i) * f (pts j) := by
      ext ω
      have hmul : (if X 0 ω = pts i then (1 : ℝ) else 0) * (if X 0 ω = pts j then 1 else 0) =
          c * (if X 0 ω = pts i then (1 : ℝ) else 0) := by dsimp [c]; split_ifs <;> simp_all
      change ((if X 0 ω = pts i then (1 : ℝ) else 0) - f (pts i)) *
        ((if X 0 ω = pts j then (1 : ℝ) else 0) - f (pts j)) = _
      linear_combination hmul
    have ha := (h_int_ind (pts i)).const_mul c
    have hb := (h_int_ind (pts i)).const_mul (f (pts j))
    have hc := (h_int_ind (pts j)).const_mul (f (pts i))
    have h1 : Integrable (fun ω ↦ c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
        f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) P := ha.sub hb
    have h2 : Integrable (fun ω ↦ (c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
        f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) -
        f (pts i) * (if X 0 ω = pts j then (1 : ℝ) else 0)) P := h1.sub hc
    have hI0 : ∫ ω, (((c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
          f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) -
          f (pts i) * (if X 0 ω = pts j then (1 : ℝ) else 0)) + f (pts i) * f (pts j)) ∂P =
        (∫ ω, ((c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
          f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) -
          f (pts i) * (if X 0 ω = pts j then (1 : ℝ) else 0)) ∂P) +
        ∫ ω, f (pts i) * f (pts j) ∂P := integral_add h2 (integrable_const _)
    have hI1 : ∫ ω, ((c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
          f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) -
          f (pts i) * (if X 0 ω = pts j then (1 : ℝ) else 0)) ∂P =
        (∫ ω, (c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
          f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) ∂P) -
        ∫ ω, f (pts i) * (if X 0 ω = pts j then (1 : ℝ) else 0) ∂P := integral_sub h1 hc
    have hI2 : ∫ ω, (c * (if X 0 ω = pts i then (1 : ℝ) else 0) -
          f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0)) ∂P =
        (∫ ω, c * (if X 0 ω = pts i then (1 : ℝ) else 0) ∂P) -
        ∫ ω, f (pts j) * (if X 0 ω = pts i then (1 : ℝ) else 0) ∂P := integral_sub ha hb
    rw [hprod_eq, hI0, hI1, hI2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_eq_pmfSeq (hXmeas 0), integral_indicator_eq_pmfSeq (hXmeas 0),
      integral_const, probReal_univ, one_smul]
    change c * f (pts i) - f (pts j) * f (pts i) - f (pts i) * f (pts j) + f (pts i) * f (pts j) = _
    dsimp only [c]; ring
  let G₀ := multivariateGaussian 0 (μ_lam • additiveCovMatrix P (X 0) h)
  have hclt := tendstoInDistribution_additiveFunc_of_mean_zero hindep hid hint hpos hlam hm hLp
    hmean (HasLaw.id (μ := G₀))
  let s : ℕ → Ω → ℝ := fun t ω ↦ (multiCount X (m t) ω : ℝ) / (l1Norm (m t) : ℝ)
  have hs_aem : ∀ t, AEMeasurable (s t) P := fun t ↦
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_multiCount hXmeas (m t))).div_const _
  have hs_inm := MeasureTheory.tendstoInMeasure_of_tendsto_ae_filter
    (fun t ↦ (hs_aem t).aestronglyMeasurable)
    (ae_tendsto_multiCount_div_l1Norm hindep hid hint hpos hlam hm)
  have hslut := hclt.inv_smul_of_tendsto_measure_abs_sub_ge hμ_pos.ne' hs_aem fun ε hε ↦ by
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hs_inm) ε hε
  have hmap_eq : G₀.map (fun z : EuclideanSpace ℝ (Fin r) ↦ μ_lam⁻¹ • z) = P'.map Z := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin r)) ((posSemidef_additiveCovMatrix hLp).smul hμ_pos.le) 0 μ_lam⁻¹
    simp only [zero_add, smul_zero] at haff
    rw [haff, hcov, smul_smul, smul_smul,
      show μ_lam⁻¹ ^ 2 * μ_lam * μ_lam = 1 by field_simp [hμ_pos.ne'], one_smul, hZ.map_eq]
  have hY_aem : ∀ t, AEMeasurable
      (fun ω ↦ (√(l1Norm (m t) : ℝ)) •
        (WithLp.toLp 2 fun i : Fin r ↦ empEstimator X (pts i) (m t) ω - f (pts i))) P :=
    fun t ↦ (measurable_const_smul _).comp_aemeasurable <|
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp_aemeasurable <|
        AEMeasurable.of_eval fun i ↦ (aemeasurable_empEstimator hXmeas (pts i) (m t)).sub_const _
  refine (tendstoInDistribution_congr_target_law hslut hZ.aemeasurable hmap_eq)
    |>.congr_ae_eventually_eq hY_aem ?_
  filter_upwards [ae_tendsto_multiCount_atTop hindep hid hint hpos
    (fun u ↦ hm.tendsto_coord_atTop hlam u)] with ω hN_top
  filter_upwards [hN_top.eventually_gt_atTop 0,
    hm.tendsto_l1Norm_real_atTop.eventually_gt_atTop 0] with t hNt hLt
  ext i
  have hNt_ne : (multiCount X (m t) ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  have hsqrt_ne : √(l1Norm (m t) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hLt).ne'
  have hcoord : additiveFunc X h (m t) ω i =
      (empCount X (pts i) (m t) ω : ℝ) - (multiCount X (m t) ω : ℝ) * f (pts i) := by
    rw [additiveFunc_apply]
    change (∑ j ∈ Finset.range (multiCount X (m t) ω),
      WithLp.toLp 2 fun k : Fin r ↦ (if X j ω = pts k then (1 : ℝ) else 0) - f (pts k)) i = _
    rw [← WithLp.toLp_sum]
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, empCount_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [PiLp.smul_apply, smul_eq_mul, empEstimator_def, s]
  rw [hcoord, inv_div]
  change √(l1Norm (m t) : ℝ) *
      ((empCount X (pts i) (m t) ω : ℝ) / (multiCount X (m t) ω : ℝ) - f (pts i)) =
    (l1Norm (m t) : ℝ) / (multiCount X (m t) ω : ℝ) * ((√(l1Norm (m t) : ℝ))⁻¹ *
      ((empCount X (pts i) (m t) ω : ℝ) - (multiCount X (m t) ω : ℝ) * f (pts i)))
  have hsq : √(l1Norm (m t) : ℝ) ^ 2 = (l1Norm (m t) : ℝ) := Real.sq_sqrt hLt.le
  field_simp [hNt_ne, hsqrt_ne]; rw [hsq]; ring

end EmpiricalCLT

end Papers.arxiv_2606_31455
