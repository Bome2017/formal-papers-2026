module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-per-Intelligence Part
   II: Algorithmic Catalysis", arXiv:2604.20897 (v2), https://arxiv.org/abs/2604.20897v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20897.Catalyst
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Structural Selectivity and Thermodynamic–Informational Coupling (`arXiv:2604.20897v2`)

This module formalizes Sections 4 and 5 of Elija Perrier, *"Watts-per-Intelligence Part II:
Algorithmic Catalysis"* (`arXiv:2604.20897v2`):

- **Theorem 1 (`\label{thm:selectivity}`, Structural selectivity)**: in any
  `UniversalSearchCostModel`, the barrier reduction
  $\Barrier(\Sys_0, \Task) - \Barrier(\Sys_{\mathrm{cat}}, \Task) = \log_2 \Gamma(\Task)$ of
  optimal universal-search costs is bounded above by
  $\MutInfo(\descop(\Hw_{\mathrm{exec,cat}}) : \sigma(\Class)) + c_U$ (Equation (8)), and is
  exact on `univSearchCostModel`.
- **Corollary 1 (`\label{cor:cache}`, Cache non-example)**: a finite lookup table over a bounded
  set $\Task_{\mathrm{stored}}$ has $\Gamma(\Task') \to 1$ along `unboundedTasksFilter C`,
  hence $\liminf \Gamma(\Task') = 1$, and cannot satisfy `IsAlgorithmicCatalyst`.
- **Lemma 2 (`\label{lem:zurek-bennett}`, Physical erasures lower-bound installed information)**:
  proved for any primitive-recursive reversible adaptation simulator `ReversibleAdaptationSim`
  with a universal simulator constant independent of $(S_0, \mathcal{D}, S, \sigma, \Herase)$,
  under conditional uninformativeness $\MutInfo(S_0 : \sigma \mid \mathcal{D}) \le c_0$ and
  as an automatic corollary for low-complexity initial states $K_U(S_0) \le c_0$.
- **Theorem 2 (`\label{thm:adaptation-cost}`, Thermodynamic cost of structural information)**:
  Equation (14), wired directly from Lemma 2 and Equation (1).
- **Theorem 3 (`\label{thm:coupling}`, Thermodynamic–informational coupling)**:
  Equations (15)–(16) and
  non-existence of a break-even horizon under non-positive net per-query savings, wired directly
  from Theorem 1 and Theorem 2.

## Main declarations

- `Papers.arxiv_2604_20897.structural_selectivity_minSearchCost`,
  `Papers.arxiv_2604_20897.structural_selectivity_tight_on_univSearchCostModel`,
  `Papers.arxiv_2604_20897.structural_selectivity_catalyst`: Theorem 1.
- `Papers.arxiv_2604_20897.baselineWork`, `Papers.arxiv_2604_20897.cacheWork`,
  `Papers.arxiv_2604_20897.cache_speedup_tendsto_one`,
  `Papers.arxiv_2604_20897.cache_liminf_eq_one`,
  `Papers.arxiv_2604_20897.cache_not_algorithmicCatalyst`,
  `Papers.arxiv_2604_20897.cache_selectivity_bounded`: Corollary 1.
- `Papers.arxiv_2604_20897.erasure_ge_of_reversibleSim`,
  `Papers.arxiv_2604_20897.erasure_add_two_log_ge_of_reversibleSim`,
  `Papers.arxiv_2604_20897.erasure_ge_of_boundedInit`: Lemma 2.
- `Papers.arxiv_2604_20897.adaptationEnergy_ge_of_reversibleSim`,
  `Papers.arxiv_2604_20897.adaptationEnergy_ge_of_boundedInit`: Theorem 2.
- `Papers.arxiv_2604_20897.coupling_adaptationEnergy_ge`,
  `Papers.arxiv_2604_20897.coupling_breakEvenHorizon_ge`,
  `Papers.arxiv_2604_20897.coupling_no_breakEven_of_nonpos_savings`,
  `Papers.arxiv_2604_20897.coupling_no_breakEven_of_neg_savings`: Theorem 3.
-/

public section

namespace Papers.arxiv_2604_20897

open Computability Filter Topology
open scoped KolmogorovComplexity

/-! ### Section 1: Theorem 1 — Structural Selectivity -/

section StructuralSelectivity

/-- **Theorem 1 (`\label{thm:selectivity}`, Equation (8) `\label{eq:selectivity-bound}`)**:
in any `UniversalSearchCostModel` on task class $\Class$ with substrate description $S$, the
optimal universal-search costs `N₀ := model.minSearchCost C [] T` and
`Ncat := model.minSearchCost C S T` satisfy
$$\Barrier(\Sys_0, \Task) - \Barrier(\Sys_{\mathrm{cat}}, \Task) = \log_2 \Gamma(\Task)
  \le \MutInfo(S : \sigma(\Class)) + c_U,$$
where $c_U = \mathrm{model.univConst}$ depends solely on the universal-search cost model. -/
theorem structural_selectivity_minSearchCost {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α) :
    operationBarrier (model.minSearchCost C [] T) -
        operationBarrier (model.minSearchCost C S T) =
      Real.logb 2 (speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T)) ∧
    Real.logb 2 (speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T)) ≤
      prefixMutualInfoReal S C.descriptor + model.univConst := by
  have hN₀Pos : 0 < model.minSearchCost C [] T := model.minSearchCost_pos C [] T
  have hNcatPos : 0 < model.minSearchCost C S T := model.minSearchCost_pos C S T
  refine ⟨operationBarrier_sub_eq_logb_speedup hN₀Pos hNcatPos, ?_⟩
  have hUp : model.minSearchCost C [] T ≤
      model.cHigh *
        (2 : ℝ) ^ ((prefixComplexity C.descriptor : ℝ) + (model.baseOverhead : ℝ)) *
        model.polyCost T := by
    have h := model.minSearchCost_le_cHigh_mul_rpow C [] T
    rwa [← prefixComplexity_def] at h
  have hLow : model.cLow *
      (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) *
      model.polyCost T ≤ model.minSearchCost C S T :=
    model.cLow_mul_rpow_le_minSearchCost C S T
  have hLowPos : 0 < model.cLow *
      (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) *
      model.polyCost T :=
    mul_pos (mul_pos model.cLow_pos (Real.rpow_pos_of_pos (by norm_num) _)) (model.polyCost_pos T)
  have hRatio : speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T) ≤
      (model.cHigh / model.cLow) *
        (2 : ℝ) ^ (prefixMutualInfoReal S C.descriptor +
          (model.baseOverhead : ℝ) + (model.machineConst : ℝ)) := by
    rw [speedupFactor_def]
    calc model.minSearchCost C [] T / model.minSearchCost C S T
        ≤ (model.cHigh *
            (2 : ℝ) ^ ((prefixComplexity C.descriptor : ℝ) + (model.baseOverhead : ℝ)) *
            model.polyCost T) /
          (model.cLow *
            (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) *
            model.polyCost T) :=
          div_le_div₀ (le_of_lt (lt_of_lt_of_le hN₀Pos hUp)) hUp hLowPos hLow
      _ = (model.cHigh / model.cLow) *
          ((2 : ℝ) ^ ((prefixComplexity C.descriptor : ℝ) + (model.baseOverhead : ℝ)) /
           (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ))) := by
          have hPolyNe : model.polyCost T ≠ 0 := ne_of_gt (model.polyCost_pos T)
          field_simp [hPolyNe]
      _ = (model.cHigh / model.cLow) *
          (2 : ℝ) ^ (prefixMutualInfoReal S C.descriptor +
            (model.baseOverhead : ℝ) + (model.machineConst : ℝ)) := by
          rw [← Real.rpow_sub (by norm_num), prefixMutualInfoReal_def]
          congr 2
          ring
  have hGammaPos : 0 < speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T) :=
    speedupFactor_pos hN₀Pos hNcatPos
  have hHighPos : 0 < model.cHigh := lt_of_lt_of_le model.cLow_pos model.cLow_le_cHigh
  have hLogMono := Real.logb_le_logb_of_le (b := 2) (by norm_num) hGammaPos hRatio
  have hLogRhs : Real.logb 2 ((model.cHigh / model.cLow) *
      (2 : ℝ) ^ (prefixMutualInfoReal S C.descriptor +
        (model.baseOverhead : ℝ) + (model.machineConst : ℝ))) =
      prefixMutualInfoReal S C.descriptor + model.univConst := by
    rw [Real.logb_mul (ne_of_gt (div_pos hHighPos model.cLow_pos))
        (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
      Real.logb_rpow (by norm_num) (by norm_num),
      UniversalSearchCostModel.univConst_def]
    ring
  linarith

/-- Tightness of Theorem 1 (`samplepaper.tex` lines 406–408): on the canonical universal-search
model `univSearchCostModel`, the logarithmic speed-up equals the algorithmic mutual information
$\MutInfo(S : \sigma(\Class))$ exactly. -/
theorem structural_selectivity_tight_on_univSearchCostModel {α : Type*}
    (polyCost : Finset α → ℝ) (hPoly : ∀ T : Finset α, 0 < polyCost T)
    (C : TaskClass α) (S : List Bool) (T : Finset α) :
    Real.logb 2 (speedupFactor
        ((univSearchCostModel polyCost hPoly).minSearchCost C [] T)
        ((univSearchCostModel polyCost hPoly).minSearchCost C S T)) =
      prefixMutualInfoReal S C.descriptor := by
  rw [speedupFactor_def, univSearchCostModel_minSearchCost_eq,
    univSearchCostModel_minSearchCost_eq]
  have hPolyNe : polyCost T ≠ 0 := ne_of_gt (hPoly T)
  have hDiv : ((2 : ℝ) ^ prefixComplexityCond C.descriptor [] * polyCost T) /
      ((2 : ℝ) ^ prefixComplexityCond C.descriptor S * polyCost T) =
      (2 : ℝ) ^ (prefixMutualInfoReal S C.descriptor) := by
    rw [mul_div_mul_right _ _ hPolyNe, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num), prefixMutualInfoReal_def, prefixComplexity_def]
  rw [hDiv, Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Theorem 1 instantiated on an `IsAlgorithmicCatalyst`**:
when an algorithmic catalyst's deployment costs on class tasks match `model.minSearchCost`, every
class task $\Task \subseteq \Class$ satisfies both Equation (8)
and $\eta \le \MutInfo(\descop(\Hw_{\mathrm{exec,cat}}) : \sigma(\Class))$. -/
theorem structural_selectivity_catalyst {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α)
    {Sys₀ SysCat : CompSystem} {I N : CompSystem → Finset α → ℝ}
    {Spost : List Bool} {deltaKCycle : ℕ} {Erestore c δ η : ℝ}
    (hCat : IsAlgorithmicCatalyst C Sys₀ SysCat I N Spost deltaKCycle Erestore c δ η)
    (hModel : ∀ T, IsClassTask C T →
      N Sys₀ T = model.minSearchCost C [] T ∧
      N SysCat T = model.minSearchCost C SysCat.execSubstrate.desc T)
    {T : Finset α} (hT : IsClassTask C T) :
    operationBarrier (N Sys₀ T) - operationBarrier (N SysCat T) =
      Real.logb 2 (speedupFactor (N Sys₀ T) (N SysCat T)) ∧
    Real.logb 2 (speedupFactor (N Sys₀ T) (N SysCat T)) ≤
      prefixMutualInfoReal SysCat.execSubstrate.desc C.descriptor + model.univConst ∧
    η ≤ prefixMutualInfoReal SysCat.execSubstrate.desc C.descriptor := by
  obtain ⟨hN₀, hNcat⟩ := hModel T hT
  rw [hN₀, hNcat]
  obtain ⟨hEq, hBound⟩ := structural_selectivity_minSearchCost model C SysCat.execSubstrate.desc T
  exact ⟨hEq, hBound, hCat.structuralSelectivity.eta_le_prefixMutualInfoReal⟩

end StructuralSelectivity

/-! ### Section 2: Corollary 1 — Cache Non-Example -/

section CacheNonExample

/-- Total baseline work $\Nop(\Sys_0, \Task) = \sum_{x \in \Task} w(x)$ on a finite benchmark
task $\Task$, where $w(x) > 0$ is the baseline irreversible operation count per instance. -/
def baselineWork {α : Type*} (w : α → ℝ) (T : Finset α) : ℝ :=
  ∑ x ∈ T, w x

/-- Definitional expansion of `baselineWork`. -/
lemma baselineWork_def {α : Type*} (w : α → ℝ) (T : Finset α) :
    baselineWork w T = ∑ x ∈ T, w x := by
  rfl

/-- Total work $\Nop(\Sys_{\mathrm{cache}}, \Task)$ of a finite lookup table storing answers on
a bounded finite set $\Task_{\mathrm{stored}}$: each cached instance $x \in \Task_{\mathrm{stored}}$
incurs reduced hit cost `wHit x`, while every uncached instance $x \notin \Task_{\mathrm{stored}}$
incurs the full baseline cost `w x` (`\label{cor:cache}`, `samplepaper.tex` lines 422–435). -/
def cacheWork {α : Type*} [DecidableEq α] (Tstored : Finset α) (w wHit : α → ℝ)
    (T : Finset α) : ℝ :=
  ∑ x ∈ T, if x ∈ Tstored then wHit x else w x

/-- Definitional expansion of `cacheWork`. -/
lemma cacheWork_def {α : Type*} [DecidableEq α] (Tstored : Finset α) (w wHit : α → ℝ)
    (T : Finset α) :
    cacheWork Tstored w wHit T = ∑ x ∈ T, if x ∈ Tstored then wHit x else w x := by
  rfl

/-- **Corollary 1 (`\label{cor:cache}`, convergence step)**: on an infinite task class $\Class$
with bounded positive per-instance baseline costs $0 < w_{\min} \le w(x) \le w_{\max}$ and a
finite cache $\Task_{\mathrm{stored}}$ reducing cost on cached instances ($0 < w_{\mathrm{hit}}(x)
\le w(x)$), the speed-up converges to $1$ as $|\Task'| \to \infty$, $\Task' \subseteq \Class$:
$$\Gamma(\Task') \to 1 \quad \text{along } \mathrm{unboundedTasksFilter}\ \Class.$$ -/
theorem cache_speedup_tendsto_one {α : Type*} [DecidableEq α] {C : TaskClass α}
    (Tstored : Finset α) {w wHit : α → ℝ} {wMin wMax : ℝ}
    (hwMin : 0 < wMin)
    (hwBounds : ∀ x ∈ C.instances, wMin ≤ w x ∧ w x ≤ wMax)
    (hHit : ∀ x ∈ Tstored, 0 ≤ wHit x ∧ wHit x ≤ w x) :
    Tendsto
      (fun T' : Finset α ↦ speedupFactor (baselineWork w T') (cacheWork Tstored w wHit T'))
      (unboundedTasksFilter C) (nhds 1) := by
  let M : ℝ := max wMax 0
  have hM : 0 ≤ M := le_max_right _ _
  have hwLeM : ∀ x ∈ C.instances, w x ≤ M := fun x hx ↦
    le_trans (hwBounds x hx).2 (le_max_left _ _)
  let upper : Finset α → ℝ := fun T' ↦
    1 + ((Tstored.card : ℝ) * M) / (((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin)
  have hUpperTendsto : Tendsto upper (unboundedTasksFilter C) (nhds 1) := by
    have hCard : Tendsto (fun T' : Finset α ↦ (T'.card : ℝ)) (unboundedTasksFilter C) atTop := by
      have h1 : Tendsto (Finset.card : Finset α → ℕ) (unboundedTasksFilter C) atTop := by
        rw [unboundedTasksFilter_def]
        exact tendsto_comap.mono_left inf_le_left
      exact tendsto_natCast_atTop_atTop.comp h1
    have hDenom : Tendsto
        (fun T' : Finset α ↦ (((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin))
        (unboundedTasksFilter C) atTop :=
      (hCard.atTop_add tendsto_const_nhds).atTop_mul_const hwMin
    have hDivZero : Tendsto
        (fun T' : Finset α ↦ ((Tstored.card : ℝ) * M) /
          (((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin))
        (unboundedTasksFilter C) (nhds 0) :=
      tendsto_const_nhds.div_atTop hDenom
    simpa [upper] using tendsto_const_nhds.add hDivZero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTendsto ?_ ?_
  · refine eventually_unboundedTasksFilter_of_card_ge (Tstored.card + 1) fun T' hSub hCard ↦ ?_
    have hUncachedCard : T'.card - Tstored.card ≤ (T' \ Tstored).card := by
      have h1 := Finset.card_sdiff_add_card_inter T' Tstored
      have h2 : (T' ∩ Tstored).card ≤ Tstored.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hCachePos : 0 < cacheWork Tstored w wHit T' := by
      rw [cacheWork_def]
      have hSplit :
          (∑ x ∈ T', if x ∈ Tstored then wHit x else w x) =
          (∑ x ∈ T' ∩ Tstored, wHit x) + (∑ x ∈ T' \ Tstored, w x) := by
        rw [← Finset.sum_filter_add_sum_filter_not T' (· ∈ Tstored)]
        congr 1
        · rw [Finset.filter_mem_eq_inter]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp [(Finset.mem_inter.mp hx).2]
        · rw [← Finset.sdiff_eq_filter]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp [(Finset.mem_sdiff.mp hx).2]
      rw [hSplit]
      have hHitNonneg : 0 ≤ ∑ x ∈ T' ∩ Tstored, wHit x :=
        Finset.sum_nonneg fun x hx ↦ (hHit x (Finset.mem_inter.mp hx).2).1
      have hSdiffPos : 0 < ∑ x ∈ T' \ Tstored, w x := by
        have hne : (T' \ Tstored).Nonempty := Finset.card_pos.mp (by omega)
        exact Finset.sum_pos (fun x hx ↦
          lt_of_lt_of_le hwMin (hwBounds x (hSub (Finset.mem_sdiff.mp hx).1)).1) hne
      linarith
    have hLe : cacheWork Tstored w wHit T' ≤ baselineWork w T' := by
      rw [cacheWork_def, baselineWork_def]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hx
      · exact (hHit x hx).2
      · exact le_rfl
    rw [speedupFactor_def, one_le_div hCachePos]
    exact hLe
  · refine eventually_unboundedTasksFilter_of_card_ge (Tstored.card + 1) fun T' hSub hCard ↦ ?_
    have hDiffEq : baselineWork w T' - cacheWork Tstored w wHit T' =
        ∑ x ∈ T' ∩ Tstored, (w x - wHit x) := by
      rw [baselineWork_def, cacheWork_def, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not T' (· ∈ Tstored)]
      have h1 : (∑ x ∈ T'.filter (· ∈ Tstored),
          (w x - if x ∈ Tstored then wHit x else w x)) =
          ∑ x ∈ T' ∩ Tstored, (w x - wHit x) := by
        rw [Finset.filter_mem_eq_inter]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [(Finset.mem_inter.mp hx).2]
      have h2 : (∑ x ∈ T'.filter (fun x ↦ x ∉ Tstored),
          (w x - if x ∈ Tstored then wHit x else w x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp [(Finset.mem_filter.mp hx).2]
      rw [h1, h2, add_zero]
    have hDiffLe : baselineWork w T' - cacheWork Tstored w wHit T' ≤ (Tstored.card : ℝ) * M := by
      rw [hDiffEq]
      calc ∑ x ∈ T' ∩ Tstored, (w x - wHit x)
          ≤ ∑ x ∈ T' ∩ Tstored, M := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have h1 := hwLeM x (hSub (Finset.mem_inter.mp hx).1)
            have h2 := (hHit x (Finset.mem_inter.mp hx).2).1
            linarith
        _ = ((T' ∩ Tstored).card : ℝ) * M := by simp
        _ ≤ (Tstored.card : ℝ) * M := by
            have hcardLe : ((T' ∩ Tstored).card : ℝ) ≤ (Tstored.card : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_right
            exact mul_le_mul_of_nonneg_right hcardLe hM
    have hCacheGe : ((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin ≤
        cacheWork Tstored w wHit T' := by
      rw [cacheWork_def, ← Finset.sum_filter_add_sum_filter_not T' (· ∈ Tstored)]
      have hHitNonneg : 0 ≤ ∑ x ∈ T'.filter (· ∈ Tstored),
          if x ∈ Tstored then wHit x else w x := by
        refine Finset.sum_nonneg fun x hx ↦ ?_
        have hx' : x ∈ Tstored := (Finset.mem_filter.mp hx).2
        simp only [hx', ↓reduceIte]
        exact (hHit x hx').1
      have hSdiffGe : ((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin ≤
          ∑ x ∈ T'.filter (fun x ↦ x ∉ Tstored),
            if x ∈ Tstored then wHit x else w x := by
        rw [← Finset.sdiff_eq_filter]
        have hSumGe : ((T' \ Tstored).card : ℝ) * wMin ≤
            ∑ x ∈ T' \ Tstored, if x ∈ Tstored then wHit x else w x := by
          calc ((T' \ Tstored).card : ℝ) * wMin
              = ∑ _ ∈ T' \ Tstored, wMin := by simp
            _ ≤ ∑ x ∈ T' \ Tstored, if x ∈ Tstored then wHit x else w x := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hxNot : x ∉ Tstored := (Finset.mem_sdiff.mp hx).2
                simp only [hxNot, ↓reduceIte]
                exact (hwBounds x (hSub (Finset.mem_sdiff.mp hx).1)).1
        have hCardNat : T'.card - Tstored.card ≤ (T' \ Tstored).card := by
          have h1 := Finset.card_sdiff_add_card_inter T' Tstored
          have h2 : (T' ∩ Tstored).card ≤ Tstored.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        have hCardReal : (T'.card : ℝ) - (Tstored.card : ℝ) ≤ ((T' \ Tstored).card : ℝ) := by
          have hCast : ((T'.card - Tstored.card : ℕ) : ℝ) ≤ ((T' \ Tstored).card : ℝ) := by
            exact_mod_cast hCardNat
          have hSubCast : ((T'.card - Tstored.card : ℕ) : ℝ) =
              (T'.card : ℝ) - (Tstored.card : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hCardReal (le_of_lt hwMin)) hSumGe
      linarith
    have hDenPos : 0 < ((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin := by
      have hPos : (0 : ℝ) < (T'.card : ℝ) - (Tstored.card : ℝ) := by
        have hlt : (Tstored.card : ℝ) < (T'.card : ℝ) := by
          exact_mod_cast (by omega : Tstored.card < T'.card)
        linarith
      exact mul_pos hPos hwMin
    have hCachePos : 0 < cacheWork Tstored w wHit T' := lt_of_lt_of_le hDenPos hCacheGe
    rw [speedupFactor_def]
    dsimp [upper]
    have hRewrite : baselineWork w T' / cacheWork Tstored w wHit T' =
        1 + (baselineWork w T' - cacheWork Tstored w wHit T') / cacheWork Tstored w wHit T' := by
      field_simp [ne_of_gt hCachePos]
      ring
    rw [hRewrite]
    have hQuot : (baselineWork w T' - cacheWork Tstored w wHit T') / cacheWork Tstored w wHit T' ≤
        ((Tstored.card : ℝ) * M) / (((T'.card : ℝ) - (Tstored.card : ℝ)) * wMin) := by
      exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hM) hDiffLe hDenPos hCacheGe
    linarith

/-- **Corollary 1 (`\label{cor:cache}`, liminf identity)**: on an infinite task class $\Class$,
the finite lookup table satisfies
$$\liminf_{|\Task'| \to \infty,\, \Task' \subseteq \Class} \Gamma(\Task') = 1.$$ -/
theorem cache_liminf_eq_one {α : Type*} [DecidableEq α] {C : TaskClass α}
    (hInf : C.instances.Infinite) (Tstored : Finset α) {w wHit : α → ℝ} {wMin wMax : ℝ}
    (hwMin : 0 < wMin)
    (hwBounds : ∀ x ∈ C.instances, wMin ≤ w x ∧ w x ≤ wMax)
    (hHit : ∀ x ∈ Tstored, 0 ≤ wHit x ∧ wHit x ≤ w x) :
    Filter.liminf
        (fun T' : Finset α ↦
          (speedupFactor (baselineWork w T') (cacheWork Tstored w wHit T') : EReal))
        (unboundedTasksFilter C) = 1 := by
  have : (unboundedTasksFilter C).NeBot := unboundedTasksFilter_neBot hInf
  have hT := cache_speedup_tendsto_one (C := C) Tstored hwMin hwBounds hHit
  have hE : Tendsto
      (fun T' : Finset α ↦
        (speedupFactor (baselineWork w T') (cacheWork Tstored w wHit T') : EReal))
      (unboundedTasksFilter C) (nhds ((1 : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hT
  simpa using hE.liminf_eq

/-- **Corollary 1 (`\label{cor:cache}`, disqualification as an algorithmic catalyst)**: a finite
lookup table $\Hw_{\mathrm{cache}}$ over $\Task_{\mathrm{stored}}$ cannot satisfy
`IsAlgorithmicCatalyst` for any $\delta > 0, \eta > 0$. -/
theorem cache_not_algorithmicCatalyst {α : Type*} [DecidableEq α] {C : TaskClass α}
    {Sys₀ SysCat : CompSystem} {I N : CompSystem → Finset α → ℝ}
    {Spost : List Bool} {deltaKCycle : ℕ} {Erestore c δ η : ℝ}
    (Tstored : Finset α) {w wHit : α → ℝ} {wMin wMax : ℝ}
    (hwMin : 0 < wMin)
    (hwBounds : ∀ x ∈ C.instances, wMin ≤ w x ∧ w x ≤ wMax)
    (hHit : ∀ x ∈ Tstored, 0 ≤ wHit x ∧ wHit x ≤ w x)
    (hN₀ : ∀ T' : Finset α, (T' : Set α) ⊆ C.instances → N Sys₀ T' = baselineWork w T')
    (hNcat : ∀ T' : Finset α, (T' : Set α) ⊆ C.instances →
      N SysCat T' = cacheWork Tstored w wHit T') :
    ¬ IsAlgorithmicCatalyst C Sys₀ SysCat I N Spost deltaKCycle Erestore c δ η := by
  intro hCat
  have hInf := hCat.structuralSelectivity.infinite_class
  have hLimEq : Filter.liminf
      (fun T' : Finset α ↦ (speedupFactor (N Sys₀ T') (N SysCat T') : EReal))
      (unboundedTasksFilter C) = 1 := by
    have hEq : (fun T' : Finset α ↦ (speedupFactor (N Sys₀ T') (N SysCat T') : EReal)) =ᶠ[
        unboundedTasksFilter C]
        (fun T' : Finset α ↦
          (speedupFactor (baselineWork w T') (cacheWork Tstored w wHit T') : EReal)) := by
      refine eventually_unboundedTasksFilter_of_card_ge 0 fun T' hSub _ ↦ ?_
      dsimp only
      rw [hN₀ T' hSub, hNcat T' hSub]
    rw [Filter.liminf_congr hEq]
    exact cache_liminf_eq_one hInf Tstored hwMin hwBounds hHit
  have hGe := hCat.structuralSelectivity.transfer_liminf
  rw [hLimEq] at hGe
  have hLe : (1 + δ : ℝ) ≤ 1 := by
    have hCoe : ((1 + δ : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by simpa using hGe
    exact EReal.coe_le_coe_iff.mp hCoe
  linarith [hCat.structuralSelectivity.delta_pos]

/-- Information-theoretic half of Corollary 1 (`samplepaper.tex` lines 435–446): if a cache
substrate $\Hw_{\mathrm{cache}}$ shortens $\sigma(\Class)$ by at most $c_{\mathrm{cache}}$ bits,
then its mutual information with $\sigma(\Class)$ is at most $c_{\mathrm{cache}}$ and Theorem 1
bounds its universal-search logarithmic speed-up by $c_{\mathrm{cache}} + c_U$. -/
theorem cache_selectivity_bounded {α : Type*} (model : UniversalSearchCostModel α)
    (C : TaskClass α) (Hcache : Substrate) (T : Finset α) {cCache : ℝ}
    (hNoComp : (prefixComplexity C.descriptor : ℝ) - cCache ≤
      (prefixComplexityCond C.descriptor Hcache.desc : ℝ)) :
    prefixMutualInfoReal Hcache.desc C.descriptor ≤ cCache ∧
    Real.logb 2 (speedupFactor (model.minSearchCost C [] T)
        (model.minSearchCost C Hcache.desc T)) ≤ cCache + model.univConst := by
  have hMu : prefixMutualInfoReal Hcache.desc C.descriptor ≤ cCache := by
    rw [prefixMutualInfoReal_def]
    linarith
  have hSel := (structural_selectivity_minSearchCost model C Hcache.desc T).2
  exact ⟨hMu, by linarith⟩

end CacheNonExample

/-! ### Section 3: Lemma 2 — Physical Erasure Lower Bound -/

section ZurekBennett

/-- **Lemma 2 (`\label{lem:zurek-bennett}`, Equation (10) `\label{eq:zurek-bennett}`, sharp
conditional-uninformativeness form)**: for any `ReversibleAdaptationSim` producing
$S = \mathrm{simFn}(S_0, \mathcal{D}, \mathrm{adv})$ with advice prefix-complexity
$K_U(\mathrm{adv} \mid \langle S_0, \mathcal{D} \rangle) \le \Herase$ and initial state $S_0$
conditionally uninformative about $\sigma(\Class)$ given $\mathcal{D}$
($K_U(\sigma \mid \mathcal{D}) \le K_U(\sigma \mid \langle S_0, \mathcal{D} \rangle) + c_0$),
$$\Herase \ge \MutInfo(S : \sigma(\Class)) - \MutInfo(\mathcal{D} : \sigma(\Class)) -
  (c_U(\tilde{\mathcal{A}}) + c_0),$$
where the additive constant $c_U(\tilde{\mathcal{A}}) + c_0$ is independent of
$(S_0, \mathcal{D}, S, \sigma, \mathrm{adv}, \Herase)$. -/
theorem erasure_ge_of_reversibleSim {α : Type*} (C : TaskClass α)
    (sim : ReversibleAdaptationSim) {S₀ D adv S : List Bool} {c₀ : ℕ} {Herase : ℝ}
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase) :
    prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
      ((sim.univConst + c₀ : ℕ) : ℝ) ≤ Herase := by
  have hDP := sim.prefixComplexityCond_le_add_adv S₀ D adv C.descriptor
  rw [hS] at hDP
  have hNat : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor S +
        prefixComplexityCond adv (pairStrings S₀ D) + (sim.univConst + c₀) := by
    omega
  have hReal : (prefixComplexityCond C.descriptor D : ℝ) ≤
      (prefixComplexityCond C.descriptor S : ℝ) +
        (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) + ((sim.univConst + c₀ : ℕ) : ℝ) := by
    exact_mod_cast hNat
  rw [prefixMutualInfoReal_def, prefixMutualInfoReal_def]
  linarith

/-- **Lemma 2 (`\label{lem:zurek-bennett}`, raw advice-length variant)**: when the erasure advice
is given by an arbitrary raw binary string `adv` of length `adv.length ≤ Herase`
(`samplepaper.tex` lines 498, 532), bounding
$K_U(\mathrm{adv} \mid \langle S_0, \mathcal{D} \rangle)
\le |\mathrm{adv}| + 2\lfloor \log_2 |\mathrm{adv}| \rfloor + c_{\mathrm{drop}} + c_{\mathrm{log}}$
yields the explicit logarithmic correction:
$$\Herase + 2 \lfloor \log_2 |\mathrm{adv}| \rfloor \ge
  \MutInfo(S : \sigma(\Class)) - \MutInfo(\mathcal{D} : \sigma(\Class)) -
  (c_U(\tilde{\mathcal{A}}) + c_{\mathrm{drop}} + c_{\mathrm{log}} + c_0).$$ -/
theorem erasure_add_two_log_ge_of_reversibleSim {α : Type*} (C : TaskClass α)
    (sim : ReversibleAdaptationSim) {S₀ D adv S : List Bool} {c₀ : ℕ} {Herase : ℝ}
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdvLen : (adv.length : ℝ) ≤ Herase) :
    prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
      ((sim.univConst + prefixDropCondConst + prefixLogConst + c₀ : ℕ) : ℝ) ≤
      Herase + 2 * (Nat.log2 adv.length : ℝ) := by
  have hAdvBound : prefixComplexityCond adv (pairStrings S₀ D) ≤
      adv.length + 2 * Nat.log2 adv.length + (prefixDropCondConst + prefixLogConst) := by
    have h1 := prefixComplexityCond_le_prefixComplexity_add adv (pairStrings S₀ D)
    have h2 := prefixComplexity_le_length_add_two_log_const adv
    omega
  have hAdvReal : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤
      Herase + 2 * (Nat.log2 adv.length : ℝ) +
        ((prefixDropCondConst + prefixLogConst : ℕ) : ℝ) := by
    have hCast : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤
        (adv.length : ℝ) + 2 * (Nat.log2 adv.length : ℝ) +
          ((prefixDropCondConst + prefixLogConst : ℕ) : ℝ) := by
      exact_mod_cast hAdvBound
    linarith
  have hBase := erasure_ge_of_reversibleSim C sim hS hCondUninf hAdvReal
  push_cast at hBase ⊢
  linarith

/-- Blank / bounded-complexity initial state automatically implies conditional uninformativeness:
if $K_U(S_0) \le c_0$, then for every $\sigma$ and $\mathcal{D}$,
$$K_U(\sigma \mid \mathcal{D}) \le K_U(\sigma \mid \langle S_0, \mathcal{D} \rangle) +
  (c_0 + c_{\mathrm{drop}} + c_{\mathrm{self}} + c_{\mathrm{pair}} + c_{\mathrm{trans}}).$$ -/
theorem prefixComplexityCond_le_pair_of_boundedInit {S₀ : List Bool} {c₀ : ℕ}
    (hInit : prefixComplexity S₀ ≤ c₀) (σ D : List Bool) :
    prefixComplexityCond σ D ≤
      prefixComplexityCond σ (pairStrings S₀ D) +
        (c₀ + prefixDropCondConst + prefixSelfConst + prefixPairCondConst + prefixTransConst) := by
  have h1 := prefixComplexityCond_le_add_trans σ (pairStrings S₀ D) D
  have h2 := prefixComplexityCond_pairStrings_le S₀ D D
  have h3 := prefixComplexityCond_le_prefixComplexity_add S₀ D
  have h4 := prefixComplexityCond_self_le D
  omega

/-- **Lemma 2 (`\label{lem:zurek-bennett}`, blank / low-complexity initial state corollary)**:
for any standard initial state $S_0$ with $K_U(S_0) \le c_0$ (e.g. $S_0 = []$), Lemma 2 holds
with zero additional correlation assumptions on $(S_0, \mathcal{D}, \sigma(\Class))$. -/
theorem erasure_ge_of_boundedInit {α : Type*} (C : TaskClass α)
    (sim : ReversibleAdaptationSim) {S₀ D adv S : List Bool} {c₀ : ℕ} {Herase : ℝ}
    (hS : sim.simFn S₀ D adv = S)
    (hInit : prefixComplexity S₀ ≤ c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase) :
    prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
      ((sim.univConst +
        (c₀ + prefixDropCondConst + prefixSelfConst + prefixPairCondConst +
          prefixTransConst) : ℕ) : ℝ) ≤ Herase :=
  erasure_ge_of_reversibleSim C sim hS
    (prefixComplexityCond_le_pair_of_boundedInit hInit C.descriptor D) hAdv

end ZurekBennett

/-! ### Section 4: Theorem 2 — Adaptation Cost -/

section AdaptationCost

/-- **Theorem 2 (`\label{thm:adaptation-cost}`, Equation (14) `\label{eq:adaptation-floor}`)**:
wired directly from Lemma 2 (`erasure_ge_of_reversibleSim`) and the substrate energy floor
(Equation (1)):
$$\Eadapt \ge \Fover(\Hw_{\mathrm{adapt,cat}}) \, \Erasure \,
  \bigl[\MutInfo(S : \sigma(\Class)) - \MutInfo(\mathcal{D} : \sigma(\Class)) - c_U\bigr]_+,$$
where $c_U = c_U(\tilde{\mathcal{A}}) + c_0$. -/
theorem adaptationEnergy_ge_of_reversibleSim {α : Type*} (C : TaskClass α) (Hadapt : Substrate)
    (sim : ReversibleAdaptationSim) {S₀ D adv S : List Bool} {c₀ : ℕ}
    {Eadapt Herase c : ℝ}
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase)
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase)
    (hFloor : energyFloor Hadapt Herase c ≤ Eadapt) :
    Hadapt.overhead * c *
      posPart (prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) ≤ Eadapt := by
  have hZB := erasure_ge_of_reversibleSim C sim hS hCondUninf hAdv
  have hPosPart :
      posPart (prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) ≤ Herase := by
    rw [posPart_def]
    exact max_le hZB hHerase
  rw [energyFloor_def] at hFloor
  have hFc : 0 ≤ Hadapt.overhead * c := mul_nonneg Hadapt.overhead_nonneg hc
  calc Hadapt.overhead * c *
        posPart (prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
          ((sim.univConst + c₀ : ℕ) : ℝ))
      ≤ Hadapt.overhead * c * Herase := mul_le_mul_of_nonneg_left hPosPart hFc
    _ = Hadapt.overhead * Herase * c := by ring
    _ ≤ Eadapt := hFloor

/-- **Theorem 2 (`\label{thm:adaptation-cost}`, blank / bounded-complexity initial state
corollary)**: when $K_U(S_0) \le c_0$, Equation (14) holds directly from `sim` and Equation (1)
without separate conditional-uninformativeness assumptions. -/
theorem adaptationEnergy_ge_of_boundedInit {α : Type*} (C : TaskClass α) (Hadapt : Substrate)
    (sim : ReversibleAdaptationSim) {S₀ D adv S : List Bool} {c₀ : ℕ}
    {Eadapt Herase c : ℝ}
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase)
    (hS : sim.simFn S₀ D adv = S)
    (hInit : prefixComplexity S₀ ≤ c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase)
    (hFloor : energyFloor Hadapt Herase c ≤ Eadapt) :
    Hadapt.overhead * c *
      posPart (prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
        ((sim.univConst +
          (c₀ + prefixDropCondConst + prefixSelfConst + prefixPairCondConst +
            prefixTransConst) : ℕ) : ℝ)) ≤ Eadapt :=
  adaptationEnergy_ge_of_reversibleSim C Hadapt sim hc hHerase hS
    (prefixComplexityCond_le_pair_of_boundedInit hInit C.descriptor D) hAdv hFloor

end AdaptationCost

/-! ### Section 5: Theorem 3 — Thermodynamic–Informational Coupling -/

section ThermodynamicCoupling

/-- **Theorem 3 (`\label{thm:coupling}`, Part 1 — Equation (15) `\label{eq:coupling-adapt}`)**:
combining Theorem 1 (`structural_selectivity_minSearchCost`) and Theorem 2
(`adaptationEnergy_ge_of_reversibleSim`) end-to-end yields
$$\Eadapt \ge \Fover(\Hw_{\mathrm{adapt,cat}}) \, \Erasure \,
  \bigl[\log_2 \Gamma(\Task) - \MutInfo(\mathcal{D} : \sigma(\Class)) -
    (c_{\mathrm{model}} + c_{\mathrm{sim}} + c_0)\bigr]_+,$$
where $\Gamma(\Task) = \mathrm{minSearchCost}(C, [], T) / \mathrm{minSearchCost}(C, S, T)$. -/
theorem coupling_adaptationEnergy_ge {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (Hadapt : Substrate)
    (sim : ReversibleAdaptationSim) (T : Finset α) {S₀ D adv S : List Bool} {c₀ : ℕ}
    {Eadapt Herase c : ℝ}
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase)
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase)
    (hFloor : energyFloor Hadapt Herase c ≤ Eadapt) :
    Hadapt.overhead * c *
      posPart (Real.logb 2 (speedupFactor (model.minSearchCost C [] T)
          (model.minSearchCost C S T)) -
        prefixMutualInfoReal D C.descriptor -
        (model.univConst + ((sim.univConst + c₀ : ℕ) : ℝ))) ≤ Eadapt := by
  have hSel := (structural_selectivity_minSearchCost model C S T).2
  have hThm2 :=
    adaptationEnergy_ge_of_reversibleSim C Hadapt sim hc hHerase hS hCondUninf hAdv hFloor
  have hMono :
      posPart (Real.logb 2 (speedupFactor (model.minSearchCost C [] T)
          (model.minSearchCost C S T)) -
        prefixMutualInfoReal D C.descriptor -
        (model.univConst + ((sim.univConst + c₀ : ℕ) : ℝ))) ≤
      posPart (prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
        ((sim.univConst + c₀ : ℕ) : ℝ)) :=
    posPart_mono (by linarith)
  have hFc : 0 ≤ Hadapt.overhead * c := mul_nonneg Hadapt.overhead_nonneg hc
  exact le_trans (mul_le_mul_of_nonneg_left hMono hFc) hThm2

/-- Break-even identity (`samplepaper.tex` lines 623–628): when the amortised catalytic per-query
energy equals the baseline per-query energy $E_{0\to 1}$ at positive break-even horizon
$N_{\mathrm{inf}}^* > 0$ and the net per-query savings $E_{0\to 1}(1 - 1/\Gamma) - \Erestore > 0$,
$$N_{\mathrm{inf}}^* = \frac{\Eadapt}{E_{0\to 1}(1 - 1/\Gamma) - \Erestore}.$$ -/
theorem breakEvenHorizon_eq_div {E01 Γ Erestore Eadapt NinfStar : ℝ}
    (hNinf : 0 < NinfStar)
    (hSave : 0 < netPerQuerySavings E01 Γ Erestore)
    (hEq : amortisedPerQueryEnergy E01 Γ Erestore Eadapt NinfStar = E01) :
    NinfStar = Eadapt / netPerQuerySavings E01 Γ Erestore := by
  rw [amortisedPerQueryEnergy_def] at hEq
  rw [netPerQuerySavings_def] at hSave ⊢
  have hEadapt : Eadapt / NinfStar = E01 * (1 - 1 / Γ) - Erestore := by
    have h1 : E01 / Γ = E01 * (1 / Γ) := by ring
    linarith
  have hMul : Eadapt = NinfStar * (E01 * (1 - 1 / Γ) - Erestore) := by
    have hNe : NinfStar ≠ 0 := ne_of_gt hNinf
    have h2 := (div_eq_iff hNe).mp hEadapt
    linarith
  have hSaveNe : E01 * (1 - 1 / Γ) - Erestore ≠ 0 := ne_of_gt hSave
  rw [eq_div_iff hSaveNe]
  linarith

/-- **Theorem 3 (`\label{thm:coupling}`, Part 2 — Equation (16) `\label{eq:coupling-breakeven}`)**:
when the net per-query deployment savings $E_{0\to 1}(1 - 1/\Gamma) - \Erestore > 0$ and
$N_{\mathrm{inf}}^* > 0$ solves the amortised energy break-even equation,
$$N_{\mathrm{inf}}^* \ge
  \frac{\Fover(\Hw_{\mathrm{adapt,cat}}) \, \Erasure \,
    \bigl[\log_2 \Gamma(\Task) - \MutInfo(\mathcal{D} : \sigma(\Class)) -
      (c_{\mathrm{model}} + c_{\mathrm{sim}} + c_0)\bigr]_+}
  {E_{0\to 1}(1 - 1/\Gamma(\Task)) - \Erestore}.$$ -/
theorem coupling_breakEvenHorizon_ge {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (Hadapt : Substrate)
    (sim : ReversibleAdaptationSim) (T : Finset α) {S₀ D adv S : List Bool} {c₀ : ℕ}
    {E01 Erestore Eadapt Herase c NinfStar : ℝ}
    (hc : 0 ≤ c) (hHerase : 0 ≤ Herase)
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase)
    (hFloor : energyFloor Hadapt Herase c ≤ Eadapt)
    (hNinf : 0 < NinfStar)
    (hSave : 0 < netPerQuerySavings E01
      (speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T)) Erestore)
    (hBreakEven : amortisedPerQueryEnergy E01
      (speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T))
      Erestore Eadapt NinfStar = E01) :
    (Hadapt.overhead * c *
      posPart (Real.logb 2 (speedupFactor (model.minSearchCost C [] T)
          (model.minSearchCost C S T)) -
        prefixMutualInfoReal D C.descriptor -
        (model.univConst + ((sim.univConst + c₀ : ℕ) : ℝ)))) /
      netPerQuerySavings E01
        (speedupFactor (model.minSearchCost C [] T) (model.minSearchCost C S T)) Erestore ≤
      NinfStar := by
  have hAdapt := coupling_adaptationEnergy_ge model C Hadapt sim T hc hHerase hS hCondUninf hAdv
    hFloor
  have hEq := breakEvenHorizon_eq_div hNinf hSave hBreakEven
  rw [hEq]
  exact div_le_div_of_nonneg_right hAdapt (le_of_lt hSave)

/-- **Theorem 3 (`\label{thm:coupling}`, Part 3 — Non-existence of break-even horizon)**:
when net per-query deployment savings are non-positive
($E_{0\to 1}(1 - 1/\Gamma) - \Erestore \le 0$) and $\Eadapt > 0$, no positive deployment count
$N_{\mathrm{inf}} > 0$ can amortise the upfront adaptation energy
(`samplepaper.tex` lines 615–616, 628–630). -/
theorem coupling_no_breakEven_of_nonpos_savings {E01 Γ Erestore Eadapt : ℝ}
    (hSave : netPerQuerySavings E01 Γ Erestore ≤ 0) (hEadapt : 0 < Eadapt) :
    ∀ Ninf : ℝ, 0 < Ninf → E01 < amortisedPerQueryEnergy E01 Γ Erestore Eadapt Ninf := by
  intro Ninf hNinf
  rw [amortisedPerQueryEnergy_def]
  rw [netPerQuerySavings_def] at hSave
  have hDivPos : 0 < Eadapt / Ninf := div_pos hEadapt hNinf
  have hEq : E01 / Γ = E01 * (1 / Γ) := by ring
  linarith

/-- **Theorem 3 (`\label{thm:coupling}`, Part 3 — Non-existence of break-even horizon, strict
negative savings variant)**: when net per-query deployment savings are strictly negative
($E_{0\to 1}(1 - 1/\Gamma) - \Erestore < 0$) and $\Eadapt \ge 0$, no positive deployment count
$N_{\mathrm{inf}} > 0$ can amortise the upfront adaptation energy
(`samplepaper.tex` lines 615–616, 628–630). -/
theorem coupling_no_breakEven_of_neg_savings {E01 Γ Erestore Eadapt : ℝ}
    (hSave : netPerQuerySavings E01 Γ Erestore < 0) (hEadapt : 0 ≤ Eadapt) :
    ∀ Ninf : ℝ, 0 < Ninf → E01 < amortisedPerQueryEnergy E01 Γ Erestore Eadapt Ninf := by
  intro Ninf hNinf
  rw [amortisedPerQueryEnergy_def]
  rw [netPerQuerySavings_def] at hSave
  have hDivNonneg : 0 ≤ Eadapt / Ninf := div_nonneg hEadapt (le_of_lt hNinf)
  have hEq : E01 / Γ = E01 * (1 / Γ) := by ring
  linarith

end ThermodynamicCoupling

end Papers.arxiv_2604_20897

end
