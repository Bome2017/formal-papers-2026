module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.PDSKKT
public import Papers.arxiv_2602_24225.PDSMixedRoots

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global and Local Optimization Algorithms for PDS

Global candidate reduction (Algorithm 2), strict local optimality via the Strong Second-Order
Sufficient Condition (Algorithm 3), `ComputeRootsForIndex` and `bisectionSearch` equivalence, the
$\theta > 2$ empty-index-set counterexample and sharp local-maximizer theorem, the v2 Algorithm 3
suboptimality counterexample on the secondary branch $W_{-1}$, and SLSQP heuristic initializations
for Power Division Superposition (PDS) from Sections III and VI of Adeel Mahmood, *"Weighted
Unequal Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.pdsXMinus`, `pdsXPlus`, `pdsCandMinus`, `pdsCandPlus`,
  `pdsSumMinus`, `pdsSumPlus`: Lambert-$W$ coordinate branches, candidate vectors, and
  weighted prefix sums $H_\ell^-(\lambda)$ and $H_\ell^+(\lambda)$.
* `Papers.arxiv_2602_24225.pdsGlobalCandSet`, `pdsGlobalLayerBest`, `pdsGlobalAlgOutput`,
  `isOptPDSTransformed_pdsGlobalAlgOutput`: global candidate sets and global optimality of
  Algorithm 2.
* `Papers.arxiv_2602_24225.pdsLocalIndexSet`, `pdsLocalCand`, `pdsLocalAlgOutput`,
  `pdsLocalIndexSet_eq_empty_of_two_lt`, `pdsLocalIndexSet_counterexample_fin2`,
  `pdsLocalAlgOutput_theorem_of_le_two`, `pdsLocalAlgOutput_theorem`: admissible local index set
  $\mathcal{L}_p(\theta, R, \vec{d})$, $\theta > 2$ counterexample, SSOSC strict/isolated local
  optimality for $0 < \theta \le 2$, and sharp local/global characterization for all $\theta > 0$.
* `Papers.arxiv_2602_24225.pdsHeuristicInit`, `pdsHeuristicInit_mem_pdsTransformedSimplex`:
  feasible SLSQP heuristic initializations in $\mathcal{S}_K$.
* `Papers.arxiv_2602_24225.pdsLocalMinusRoot_eq_bisectionSearch`,
  `pdsGlobalCandSet_eq_bisection_union`, `finite_pdsGlobalCandSet_of_le`: bisection identification
  for $\lambda^-(\ell)$, equivalence of $\mathcal{C}_\ell$ with `bisectionSearch` and
  `pdsComputeRootsForIndex`, and finiteness of $\mathcal{C}_\ell$.
* `Papers.arxiv_2602_24225.isNormalizedImportanceVec_fin2_v2`,
  `one_forty_le_pdsSingleLayerThreshold_fin2_v2`, `one_not_mem_pdsLocalIndexSet_fin2_v2`,
  `pdsTransformedObj_single_lt_witness_fin2_v2`, `pdsLocalAlgOutput_suboptimal_fin2_v2`: v2
  Algorithm 3 suboptimality counterexample ($K = 2$, $R = 6$, $\theta = 0.025$,
  $\vec{d} = (0.51, 0.49)$) with global optimum on the secondary branch $W_{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`): Theorems 6--7,
  Algorithms 1 (`\label{mixed_branch_roots}`, `ComputeRootsForIndex`), 2, and 3,
  Section III discussion (`main.tex:1034, 1051--1211, 1216`), and Section VI proofs of
  Theorems 6--7.

## Formalization Notes

* Theorem 7 (`\label{local_maximizer_thm}`, `main.tex:987--1008`): the assertion that the
  active-layer count of Algorithm 3 belongs to $\mathcal{L}_p(\theta, R, \vec{d})$ holds for
  $0 < \theta \le 2$ (`pdsLocalAlgOutput_theorem_of_le_two`) but fails whenever $\theta > 2$: in
  that regime $\ell_{\mathrm{PDS}} = 1$ and $H_1^-(\lambda_{\max}(1)) = \theta / 2 > 1$, so
  $\mathcal{L}_p(\theta, R, \vec{d}) = \emptyset$ while Algorithm 3 returns $(1, 0, \dots, 0)$
  with $1$ active layer (`pdsLocalIndexSet_eq_empty_of_two_lt`,
  `pdsLocalIndexSet_counterexample_fin2`, `pdsLocalAlgOutput_theorem`).
* `arXiv:2602.24225v2` (`main.tex:466, 1034, 1216`): as revised in v2, Algorithm 3 is strictly
  suboptimal on $K = 2$, $R = 6$, $\theta = 0.025$, $\vec{d} = (0.51, 0.49)$: here
  $2 \notin \mathcal{L}_p$ (`one_not_mem_pdsLocalIndexSet_fin2_v2`) so Algorithm 3 returns
  $(1, 0)$, whereas the global optimum achieved by Algorithm 2 lies on the secondary Lambert
  branch $W_{-1}$ (`pdsLocalAlgOutput_suboptimal_fin2_v2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Real Set Matrix Optimization
open scoped BigOperators Topology ContDiff

/-! ### 1. Lambert-$W$ candidate branches, Algorithm 2, and global optimality -/

section AlgorithmsAndHeuristics

private lemma continuous_sum_finset {ι X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by fun_prop

private lemma continuousOn_sum_finset {ι X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {t : Set X} (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_toLp {K : ℕ} :
    Continuous (fun x : Fin K → ℝ ↦ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin K))) := by
  rw [show (fun x : Fin K → ℝ ↦ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin K))) =
    fun x ↦ ∑ i : Fin K, x i • EuclideanSpace.single i (1 : ℝ) by ext x j; simp [Pi.single_apply]]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    (continuous_apply i).smul (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))

/-- Principal-branch coordinate $x_i^-(\lambda) = \theta / (-2 W_0(-\sqrt{c_i(\lambda)}/2))$. -/
def pdsXMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) (lam : ℝ) : ℝ :=
  θ / psiLowerRoot (pdsC R θ d i lam)

theorem pdsXMinus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) (lam : ℝ) :
    pdsXMinus R θ d i lam = θ / psiLowerRoot (pdsC R θ d i lam) := rfl

/-- Secondary-branch coordinate
$x_\ell^+(\lambda) = \theta / (-2 W_{-1}(-\sqrt{c_\ell(\lambda)}/2))$. -/
def pdsXPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : ℝ :=
  θ / psiUpperRoot (pdsC R θ d ℓ lam)

theorem pdsXPlus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    pdsXPlus R θ d ℓ lam = θ / psiUpperRoot (pdsC R θ d ℓ lam) := rfl

/-- Principal-branch candidate vector $\vec{x}^-(\lambda)$ supported on $i \le \ell$. -/
def pdsCandMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : Fin K → ℝ :=
  fun i ↦ if i ≤ ℓ then pdsXMinus R θ d i lam else 0

theorem pdsCandMinus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) (i : Fin K) :
    pdsCandMinus R θ d ℓ lam i = if i ≤ ℓ then pdsXMinus R θ d i lam else 0 := rfl

/-- Mixed-branch candidate vector $\vec{x}^+(\lambda)$ using $x_i^-$ for $i < \ell$ and
$x_\ell^+$ at $i = \ell$. -/
def pdsCandPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : Fin K → ℝ :=
  fun i ↦ if i < ℓ then pdsXMinus R θ d i lam
    else if i = ℓ then pdsXPlus R θ d ℓ lam else 0

theorem pdsCandPlus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) (i : Fin K) :
    pdsCandPlus R θ d ℓ lam i =
      if i < ℓ then pdsXMinus R θ d i lam
      else if i = ℓ then pdsXPlus R θ d ℓ lam else 0 := rfl

/-- Weighted prefix sum $H_\ell^-(\lambda) = \sum_{i \le \ell} (2^R)^i x_i^-(\lambda)$. -/
def pdsSumMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ ℓ), ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsXMinus R θ d i lam

theorem pdsSumMinus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    pdsSumMinus R θ d ℓ lam =
      ∑ i ∈ Finset.univ.filter (· ≤ ℓ), ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsXMinus R θ d i lam := rfl

/-- Weighted prefix sum
$H_\ell^+(\lambda) = (2^R)^\ell x_\ell^+(\lambda) + \sum_{i < \ell} (2^R)^i x_i^-(\lambda)$. -/
def pdsSumPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : ℝ :=
  ((2 : ℝ) ^ R) ^ (ℓ : ℕ) * pdsXPlus R θ d ℓ lam +
    ∑ i ∈ Finset.univ.filter (· < ℓ), ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsXMinus R θ d i lam

theorem pdsSumPlus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    pdsSumPlus R θ d ℓ lam = ((2 : ℝ) ^ R) ^ (ℓ : ℕ) * pdsXPlus R θ d ℓ lam +
      ∑ i ∈ Finset.univ.filter (· < ℓ), ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsXMinus R θ d i lam := rfl

theorem weightedSum_pdsCandMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsCandMinus R θ d ℓ lam i =
      pdsSumMinus R θ d ℓ lam := by
  simp [pdsCandMinus_def, pdsSumMinus_def, Finset.sum_filter]

theorem weightedSum_pdsCandPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsCandPlus R θ d ℓ lam i =
      pdsSumPlus R θ d ℓ lam := by
  have hmem : ℓ ∉ Finset.univ.filter (· < ℓ) := by simp
  have hset : insert ℓ (Finset.univ.filter (· < ℓ)) = Finset.univ.filter (· ≤ ℓ) := by
    ext i; simp [le_iff_eq_or_lt, eq_comm]
  calc ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsCandPlus R θ d ℓ lam i
      = ∑ i ∈ Finset.univ.filter (· ≤ ℓ), ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsCandPlus R θ d ℓ lam i := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hle : i ≤ ℓ
        · simp [hle]
        · simp [pdsCandPlus_def, hle, show ¬ i < ℓ from fun h ↦ hle h.le,
            show i ≠ ℓ from fun h ↦ hle h.le]
    _ = ∑ i ∈ insert ℓ (Finset.univ.filter (· < ℓ)),
          ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsCandPlus R θ d ℓ lam i := by rw [hset]
    _ = pdsSumPlus R θ d ℓ lam := by
        rw [Finset.sum_insert hmem, pdsSumPlus_def]; congr 1
        · simp [pdsCandPlus_def]
        · exact Finset.sum_congr rfl fun i hi ↦ by
            simp [pdsCandPlus_def, (Finset.mem_filter.mp hi).2]

private lemma continuousOn_pdsXMinus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i ≤ ℓ) :
    ContinuousOn (pdsXMinus R θ d i) (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := by
  rw [funext (pdsXMinus_def R θ d i)]
  have hc_cont : ContinuousOn (fun lam ↦ psiLowerRoot (pdsC R θ d i lam))
      (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) :=
    continuousOn_psiLowerRoot.comp
      ((((continuous_id.mul continuous_const).mul continuous_const).div_const _).continuousOn)
      fun lam hlam ↦ let hc := pdsC_mem_Icc hK hR hθ hd hi hlam
        ⟨(mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)).le.trans hc.1, hc.2⟩
  refine continuousOn_const.div hc_cont fun lam hlam ↦ ?_
  have hc := pdsC_mem_Icc hK hR hθ hd hi hlam
  exact (psiLowerRoot_pos (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1)
    hc.2).ne'

private lemma continuousOn_pdsXPlus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsXPlus R θ d ℓ) (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := by
  rw [funext (pdsXPlus_def R θ d ℓ)]
  have hc_cont : ContinuousOn (fun lam ↦ psiUpperRoot (pdsC R θ d ℓ lam))
      (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) :=
    continuousOn_psiUpperRoot.comp
      ((((continuous_id.mul continuous_const).mul continuous_const).div_const _).continuousOn)
      fun lam hlam ↦ let hc := pdsC_mem_Icc hK hR hθ hd le_rfl hlam
        ⟨lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1, hc.2⟩
  refine continuousOn_const.div hc_cont fun lam hlam ↦ ?_
  have hc := pdsC_mem_Icc hK hR hθ hd le_rfl hlam
  have h2 := two_le_psiUpperRoot
    (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1) hc.2
  linarith

/-- Continuity of $H_\ell^-$ on $[\lambda_{\min}, \lambda_{\max}(\ell)]$. -/
theorem continuousOn_pdsSumMinus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsSumMinus R θ d ℓ) (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := by
  rw [funext (pdsSumMinus_def R θ d ℓ)]
  exact continuousOn_sum_finset _ fun i hi ↦
    continuousOn_const.mul (continuousOn_pdsXMinus hK hR hθ hd (Finset.mem_filter.mp hi).2)

/-- Continuity of $H_\ell^+$ on $[\lambda_{\min}, \lambda_{\max}(\ell)]$. -/
theorem continuousOn_pdsSumPlus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (pdsSumPlus R θ d ℓ) (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := by
  rw [funext (pdsSumPlus_def R θ d ℓ)]
  exact (continuousOn_const.mul (continuousOn_pdsXPlus hK hR hθ hd ℓ)).add <|
    continuousOn_sum_finset _ fun i hi ↦
      continuousOn_const.mul (continuousOn_pdsXMinus hK hR hθ hd (Finset.mem_filter.mp hi).2.le)

/-- Strict antitonicity of $x_i^-$ on $[\lambda_{\min}, \lambda_{\max}(\ell)]$ for $i \le \ell$. -/
theorem strictAntiOn_pdsXMinus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i ≤ ℓ) :
    StrictAntiOn (pdsXMinus R θ d i) (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := by
  intro a ha b hb hab
  have hca := pdsC_mem_Icc hK hR hθ hd hi ha
  have hcb := pdsC_mem_Icc hK hR hθ hd hi hb
  have hpos_a := psiLowerRoot_pos
    (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hca.1) hca.2
  have hlt := strictMonoOn_psiLowerRoot
    ⟨(mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)).le.trans hca.1, hca.2⟩
    ⟨(mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)).le.trans hcb.1, hcb.2⟩
    (pdsC_strictMono_lam hθ hd i hab)
  rw [pdsXMinus_def, pdsXMinus_def]; exact div_lt_div_of_pos_left hθ hpos_a hlt

/-- Strict antitonicity of $H_\ell^-$ on $[\lambda_{\min}, \lambda_{\max}(\ell)]$. -/
theorem strictAntiOn_pdsSumMinus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    StrictAntiOn (pdsSumMinus R θ d ℓ) (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := by
  intro a ha b hb hab; rw [pdsSumMinus_def, pdsSumMinus_def]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_)
    ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, le_rfl⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (strictAntiOn_pdsXMinus hK hR hθ hd (Finset.mem_filter.mp hi).2 ha hb hab).le
      (pow_nonneg (Real.rpow_nonneg zero_le_two R) _)
  · exact mul_lt_mul_of_pos_left (strictAntiOn_pdsXMinus hK hR hθ hd le_rfl ha hb hab)
      (pow_pos (Real.rpow_pos_of_pos two_pos R) _)

/-- Pointwise domination $H_\ell^+(\lambda) \le H_\ell^-(\lambda)$ on
$[\lambda_{\min}, \lambda_{\max}(\ell)]$. -/
theorem pdsSumPlus_le_pdsSumMinus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) {lam : ℝ}
    (hlam : lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) :
    pdsSumPlus R θ d ℓ lam ≤ pdsSumMinus R θ d ℓ lam := by
  have hmem : ℓ ∉ Finset.univ.filter (· < ℓ) := by simp
  have hset : insert ℓ (Finset.univ.filter (· < ℓ)) = Finset.univ.filter (· ≤ ℓ) := by
    ext i; simp [le_iff_eq_or_lt, eq_comm]
  rw [pdsSumMinus_def, ← hset, Finset.sum_insert hmem, pdsSumPlus_def]
  have hc := pdsC_mem_Icc hK hR hθ hd le_rfl hlam
  have hc0 : 0 < pdsC R θ d ℓ lam :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1
  have hdiv : pdsXPlus R θ d ℓ lam ≤ pdsXMinus R θ d ℓ lam := by
    rw [pdsXPlus_def, pdsXMinus_def]
    exact div_le_div_of_nonneg_left hθ.le (psiLowerRoot_pos hc0 hc.2)
      ((psiLowerRoot_le_two hc.2).trans (two_le_psiUpperRoot hc0 hc.2))
  have hmul :=
    mul_le_mul_of_nonneg_left hdiv (pow_nonneg (Real.rpow_nonneg zero_le_two R) (ℓ : ℕ))
  linarith

/-- Per-$\ell$ candidate set $\mathcal{C}_\ell$ in Algorithm 2. -/
def pdsGlobalCandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Set (Fin K → ℝ) :=
  if ℓ.1 = 0 then {Pi.single ℓ 1}
  else
    (pdsCandMinus R θ d ℓ '' {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
      pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
        1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumMinus R θ d ℓ lam = 1}) ∪
    (pdsCandPlus R θ d ℓ '' {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
      1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumPlus R θ d ℓ lam = 1})

theorem pdsGlobalCandSet_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    pdsGlobalCandSet R θ d ℓ = if ℓ.1 = 0 then {Pi.single ℓ 1} else
      (pdsCandMinus R θ d ℓ '' {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
        pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
          1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumMinus R θ d ℓ lam = 1}) ∪
      (pdsCandPlus R θ d ℓ '' {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
        1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumPlus R θ d ℓ lam = 1}) := rfl

private lemma isCompact_Icc_sep_eq {a b c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsCompact {x ∈ Icc a b | f x = c} := by
  obtain ⟨u, hu, heq⟩ := continuousOn_iff_isClosed.mp hf {c} isClosed_singleton
  have hset : {x ∈ Icc a b | f x = c} = u ∩ Icc a b := by
    ext x
    exact ⟨fun hx ↦ (Set.ext_iff.mp heq x).mp ⟨hx.2, hx.1⟩,
      fun hx ↦ let h := (Set.ext_iff.mp heq x).mpr hx; ⟨h.2, h.1⟩⟩
  rw [hset]
  exact isCompact_Icc.of_isClosed_subset (hu.inter isClosed_Icc) inter_subset_right

/-- Compactness of each per-$\ell$ candidate set $\mathcal{C}_\ell$. -/
theorem isCompact_pdsGlobalCandSet {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    IsCompact (pdsGlobalCandSet R θ d ℓ) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  rw [pdsGlobalCandSet_def]; split_ifs with h0
  · exact isCompact_singleton
  · have hc_minus : ContinuousOn (pdsCandMinus R θ d ℓ)
        (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := continuousOn_pi.mpr fun i ↦ by
      rw [funext fun lam ↦ pdsCandMinus_def R θ d ℓ lam i]; split_ifs with hi
      · exact continuousOn_pdsXMinus hK hR hθ hd hi
      · exact continuousOn_const
    have hc_plus : ContinuousOn (pdsCandPlus R θ d ℓ)
        (Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) := continuousOn_pi.mpr fun i ↦ by
      rw [funext fun lam ↦ pdsCandPlus_def R θ d ℓ lam i]; split_ifs with hlt heq
      · exact continuousOn_pdsXMinus hK hR hθ hd hlt.le
      · subst heq; exact continuousOn_pdsXPlus hK hR hθ hd i
      · exact continuousOn_const
    have hK1 : IsCompact {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
        pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
          1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumMinus R θ d ℓ lam = 1} := by
      by_cases hg : pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
          1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d)
      · convert isCompact_Icc_sep_eq (continuousOn_pdsSumMinus hK hR hθ hd ℓ) (c := 1) using 1
        ext x; simp [hg]
      · convert isCompact_empty using 1
        ext x; simp only [mem_sep_iff, mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2, _⟩; exact hg ⟨h1, h2⟩
    have hK2 : IsCompact {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
        1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumPlus R θ d ℓ lam = 1} := by
      by_cases hg : 1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d)
      · convert isCompact_Icc_sep_eq (continuousOn_pdsSumPlus hK hR hθ hd ℓ) (c := 1) using 1
        ext x; simp [hg]
      · convert isCompact_empty using 1; ext x; simp [hg]
    exact (hK1.image_of_continuousOn (hc_minus.mono fun _ h ↦ h.1)).union
      (hK2.image_of_continuousOn (hc_plus.mono fun _ h ↦ h.1))

/-- Every candidate in $\mathcal{C}_\ell$ belongs to the transformed simplex $\mathcal{S}_K$. -/
theorem pdsGlobalCandSet_subset_pdsTransformedSimplex {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    pdsGlobalCandSet R θ d ℓ ⊆ pdsTransformedSimplex R K := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  intro x hx; rw [pdsGlobalCandSet_def] at hx; split_ifs at hx with h0
  · rw [mem_singleton_iff.mp hx, mem_pdsTransformedSimplex_iff]
    refine ⟨?_, fun j ↦ by by_cases hj : j = ℓ <;> simp [hj]⟩
    rw [Finset.sum_eq_single ℓ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [h0]
  · rcases hx with ⟨lam, ⟨hlam, _, _, hsum⟩, rfl⟩ | ⟨lam, ⟨hlam, _, hsum⟩, rfl⟩
    · refine mem_pdsTransformedSimplex_iff.mpr
        ⟨(weightedSum_pdsCandMinus R θ d ℓ lam).trans hsum, fun i ↦ ?_⟩
      rw [pdsCandMinus_def]; split_ifs with hi
      · have hc := pdsC_mem_Icc hK hR hθ hd hi hlam
        exact (div_pos hθ (psiLowerRoot_pos
          (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1) hc.2)).le
      · exact le_rfl
    · refine mem_pdsTransformedSimplex_iff.mpr
        ⟨(weightedSum_pdsCandPlus R θ d ℓ lam).trans hsum, fun i ↦ ?_⟩
      rw [pdsCandPlus_def]; split_ifs with hlt heq
      · have hc := pdsC_mem_Icc hK hR hθ hd hlt.le hlam
        exact (div_pos hθ (psiLowerRoot_pos
          (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1) hc.2)).le
      · have hc := pdsC_mem_Icc hK hR hθ hd le_rfl hlam
        have h2 := two_le_psiUpperRoot
          (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1) hc.2
        exact (div_pos hθ (by linarith)).le
      · exact le_rfl

/-- Every maximizer of the transformed PDS problem lies in $\mathcal{C}_\ell$ at its active cutoff
$\ell$ with $\ell + 1 \le \ell_{\mathrm{PDS}}$. -/
theorem IsOptPDSTransformed.mem_pdsGlobalCandSet {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    (pdsActiveCutoff hK x).1 + 1 ≤ pdsMaxActiveLayers R θ d ∧
      x ∈ pdsGlobalCandSet R θ d (pdsActiveCutoff hK x) := by
  set ℓ := pdsActiveCutoff hK x
  obtain ⟨hpos_iff, hzero_ge, hcnt_le⟩ := hopt.active_layer_bound hK hR hθ hd
  have hcnt_pos : 1 ≤ pdsActiveCount x := by
    have := (hpos_iff ⟨0, hK⟩).mp (hopt.pos_zero hK hR hθ hd); omega
  have hℓ_succ : ℓ.1 + 1 = pdsActiveCount x := by rw [pdsActiveCutoff_val]; omega
  refine ⟨hℓ_succ ▸ hcnt_le, ?_⟩
  rcases le_or_gt 2 θ with hθ2 | hθ2
  · obtain ⟨hcnt1, _, hx_eq⟩ := hopt.eq_single_of_two_le hK hR hθ2 hd
    have hℓ0 : ℓ = ⟨0, hK⟩ := Fin.ext (by simp [ℓ, pdsActiveCutoff_val, hcnt1])
    rw [pdsGlobalCandSet_def]; simp [hℓ0, hx_eq]
  · rw [pdsGlobalCandSet_def]; split_ifs with h0
    · have hcnt1 : pdsActiveCount x = 1 := by omega
      have hℓ0 : ℓ = ⟨0, hK⟩ := Fin.ext (by simpa using h0)
      exact mem_singleton_iff.mpr
        (hℓ0 ▸ eq_single_zero_of_pdsActiveCount_eq_one hK hopt.1 hpos_iff hcnt1)
    · obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hopt.existsUnique_isKKTPoint hθ
      obtain ⟨_, hstrictC, _, hlam⟩ := hopt.pdsC_bounds_and_lam_mem_Icc hK hR hθ hθ2 hd hkkt
      obtain ⟨hsum, _⟩ := mem_pdsTransformedSimplex_iff.mp hopt.1
      have hact_iff : ∀ i : Fin K, 0 < x i ↔ i ≤ ℓ := fun i ↦ by
        rw [hpos_iff i, ← hℓ_succ]; exact Nat.lt_succ_iff
      have hlt_minus : ∀ i : Fin K, i < ℓ → x i = pdsXMinus R θ d i lam := fun i hi ↦ by
        have hxi := (hact_iff i).mpr hi.le
        have hxℓ := (hact_iff ℓ).mpr le_rfl
        have hci := pdsC_mem_Icc hK hR.le hθ hd hi.le hlam
        have hci_pos : 0 < pdsC R θ d i lam :=
          lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hci.1
        have hci_lt : pdsC R θ d i lam < 4 * Real.exp (-2) :=
          lt_of_lt_of_le (hstrictC i ℓ hi le_rfl) (pdsC_mem_Icc hK hR.le hθ hd le_rfl hlam).2
        have hxℓ_lt : x ℓ < x i := hopt.strictAntiOn_active hR hθ hd
          ((hpos_iff i).mp hxi) ((hpos_iff ℓ).mp hxℓ) hi
        have hy_lt : θ / x i < θ / x ℓ := div_lt_div_of_pos_left hθ hxℓ hxℓ_lt
        have hyi_lt2 : θ / x i < 2 := by
          by_contra hge; push Not at hge
          have hψ := strictAntiOn_psi_Ici hge (hge.trans hy_lt.le) hy_lt
          rw [psi_eq_pdsC_of_kkt hθ hd hkkt hxi, psi_eq_pdsC_of_kkt hθ hd hkkt hxℓ] at hψ
          linarith [hstrictC i ℓ hi le_rfl]
        rcases (psi_eq_iff_of_mem_Ioo hci_pos hci_lt (div_pos hθ hxi)).mp
            (psi_eq_pdsC_of_kkt hθ hd hkkt hxi) with hlo | hup
        · rw [pdsXMinus_def, ← hlo]; field_simp [hθ.ne', hxi.ne']
        · linarith [two_lt_psiUpperRoot hci_pos hci_lt]
      have hxℓ_cases : x ℓ = pdsXMinus R θ d ℓ lam ∨ x ℓ = pdsXPlus R θ d ℓ lam := by
        have hxℓ := (hact_iff ℓ).mpr le_rfl
        have hcℓ := pdsC_mem_Icc hK hR.le hθ hd le_rfl hlam
        have hcℓ_pos : 0 < pdsC R θ d ℓ lam :=
          lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hcℓ.1
        rcases eq_or_lt_of_le hcℓ.2 with heq | hlt
        · left
          have hy2 : θ / x ℓ = 2 := by
            by_contra hne
            have := psi_lt_four_mul_exp_neg_two (div_pos hθ hxℓ).le hne
            rw [psi_eq_pdsC_of_kkt hθ hd hkkt hxℓ, heq] at this; exact lt_irrefl _ this
          rw [pdsXMinus_def, heq, psiLowerRoot_four_mul_exp_neg_two, ← hy2]
          field_simp [hθ.ne', hxℓ.ne']
        · rcases (psi_eq_iff_of_mem_Ioo hcℓ_pos hlt (div_pos hθ hxℓ)).mp
              (psi_eq_pdsC_of_kkt hθ hd hkkt hxℓ) with hlo | hup
          · left; rw [pdsXMinus_def, ← hlo]; field_simp [hθ.ne', hxℓ.ne']
          · right; rw [pdsXPlus_def, ← hup]; field_simp [hθ.ne', hxℓ.ne']
      have hzero_gt : ∀ i : Fin K, ¬ i ≤ ℓ → x i = 0 := fun i hi ↦
        hzero_ge i (by rw [← hℓ_succ]; exact Nat.succ_le_of_lt (not_le.mp hi))
      rcases hxℓ_cases with hxℓ_lo | hxℓ_up
      · have hx_eq : x = pdsCandMinus R θ d ℓ lam := funext fun i ↦ by
          rw [pdsCandMinus_def]; split_ifs with hi
          · rcases eq_or_lt_of_le hi with rfl | hlt <;> [exact hxℓ_lo; exact hlt_minus i hlt]
          · exact hzero_gt i hi
        have hsm1 : pdsSumMinus R θ d ℓ lam = 1 := by
          rw [← weightedSum_pdsCandMinus, ← hx_eq, hsum]
        have hlow : 1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) := hsm1 ▸
          (strictAntiOn_pdsSumMinus hK hR.le hθ hd ℓ).antitoneOn
            ⟨le_rfl, hlam.1.trans hlam.2⟩ hlam hlam.1
        have hupp : pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 := hsm1 ▸
          (strictAntiOn_pdsSumMinus hK hR.le hθ hd ℓ).antitoneOn
            hlam ⟨hlam.1.trans hlam.2, le_rfl⟩ hlam.2
        exact Or.inl ⟨lam, ⟨hlam, hupp, hlow, hsm1⟩, hx_eq.symm⟩
      · have hx_eq : x = pdsCandPlus R θ d ℓ lam := funext fun i ↦ by
          rw [pdsCandPlus_def]; split_ifs with hlt heq
          · exact hlt_minus i hlt
          · subst heq; exact hxℓ_up
          · exact hzero_gt i (not_le_of_gt (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)))
        have hsp1 : pdsSumPlus R θ d ℓ lam = 1 := by
          rw [← weightedSum_pdsCandPlus, ← hx_eq, hsum]
        have hlow : 1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) := by
          have h1 := pdsSumPlus_le_pdsSumMinus hK hR.le hθ hd ℓ hlam
          have h2 := (strictAntiOn_pdsSumMinus hK hR.le hθ hd ℓ).antitoneOn
            ⟨le_rfl, hlam.1.trans hlam.2⟩ hlam hlam.1
          linarith
        exact Or.inr ⟨lam, ⟨hlam, hlow, hsp1⟩, hx_eq.symm⟩

/-- Per-$\ell$ best candidate $\vec{x}^{(\ell)}$ in Algorithm 2 ($0$ if $\mathcal{C}_\ell =
\emptyset$). -/
def pdsGlobalLayerBest {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Fin K → ℝ :=
  @dite _ (∃ x ∈ pdsGlobalCandSet R θ d ℓ,
      IsMaxOn (pdsTransformedObj θ d) (pdsGlobalCandSet R θ d ℓ) x)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Output of Algorithm 2: early return $(1, 0, \dots, 0)$ when $\theta$ exceeds
`pdsSingleLayerThreshold`, otherwise maximizing $G(\vec{x}^{(\ell)})$ across
$1 \le \ell + 1 \le \ell_{\mathrm{PDS}}$. -/
def pdsGlobalAlgOutput {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Fin K → ℝ :=
  if hK : 0 < K then
    if hK2 : 1 < K then
      if pdsSingleLayerThreshold hK2 R d < θ then Pi.single ⟨0, hK⟩ 1
      else
        let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d
        if hS : S.Nonempty then
          pdsGlobalLayerBest R θ d
            (S.exists_max_image
              (fun ℓ ↦ pdsTransformedObj θ d (pdsGlobalLayerBest R θ d ℓ)) hS).choose
        else Pi.single ⟨0, hK⟩ 1
    else Pi.single ⟨0, hK⟩ 1
  else 0

private lemma pdsTransformedObj_zero {K : ℕ} (θ : ℝ) (d : Fin K → ℝ) :
    pdsTransformedObj θ d 0 = 0 := by simp [pdsTransformedObj_def, pdsLayerGain_of_nonpos]

private lemma pdsTransformedObj_single_pos {K : ℕ} (hK : 0 < K) (θ : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) : 0 < pdsTransformedObj θ d (Pi.single ⟨0, hK⟩ 1) := by
  rw [pdsTransformedObj_def, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)
    (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj, pdsLayerGain_of_nonpos])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, pdsLayerGain_of_pos zero_lt_one]
  exact mul_pos (Real.exp_pos _) (hd.pos ⟨0, hK⟩)

/-- Algorithm 2 always returns a global maximizer of the transformed PDS problem. -/
theorem isOptPDSTransformed_pdsGlobalAlgOutput {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    IsOptPDSTransformed R θ d (pdsGlobalAlgOutput R θ d) := by
  obtain ⟨xStar, hxStar⟩ := exists_isOptPDSTransformed hK hR.le hθ d
  rw [pdsGlobalAlgOutput, dite_eq_left_of_eq_true (eq_true hK)]
  split_ifs with hK2 hgt
  · exact (hxStar.eq_single_of_singleLayerThreshold_lt hK2 hR hθ hd hgt).2 ▸ hxStar
  · let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d
    have h0S : ⟨0, hK⟩ ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (pdsMaxActiveLayers_pos hK hR.le hθ hd).1⟩
    have hS : S.Nonempty := ⟨⟨0, hK⟩, h0S⟩
    rw [dite_eq_left_of_eq_true (eq_true hS)]
    set ℓMax :=
      (S.exists_max_image (fun ℓ ↦ pdsTransformedObj θ d (pdsGlobalLayerBest R θ d ℓ)) hS).choose
    have hℓMax_spec :=
      (S.exists_max_image
        (fun ℓ ↦ pdsTransformedObj θ d (pdsGlobalLayerBest R θ d ℓ)) hS).choose_spec
    have hBest0 : pdsGlobalLayerBest R θ d ⟨0, hK⟩ = Pi.single ⟨0, hK⟩ 1 := by
      have hex0 : ∃ x ∈ pdsGlobalCandSet R θ d ⟨0, hK⟩,
          IsMaxOn (pdsTransformedObj θ d) (pdsGlobalCandSet R θ d ⟨0, hK⟩) x := by
        refine ⟨Pi.single ⟨0, hK⟩ 1, by simp [pdsGlobalCandSet_def], fun y hy ↦ ?_⟩
        have hy_eq : y = Pi.single ⟨0, hK⟩ 1 := by simpa [pdsGlobalCandSet_def] using hy
        change pdsTransformedObj θ d y ≤ pdsTransformedObj θ d (Pi.single ⟨0, hK⟩ 1)
        rw [hy_eq]
      rw [pdsGlobalLayerBest, dite_eq_left_of_eq_true (eq_true hex0)]
      simpa [pdsGlobalCandSet_def] using hex0.choose_spec.1
    have hpos_max : 0 < pdsTransformedObj θ d (pdsGlobalLayerBest R θ d ℓMax) :=
      lt_of_lt_of_le (hBest0 ▸ pdsTransformedObj_single_pos hK θ hd) (hℓMax_spec.2 ⟨0, hK⟩ h0S)
    have hex_ℓMax : ∃ x ∈ pdsGlobalCandSet R θ d ℓMax,
        IsMaxOn (pdsTransformedObj θ d) (pdsGlobalCandSet R θ d ℓMax) x := by
      by_contra hnot
      have hz : pdsGlobalLayerBest R θ d ℓMax = 0 := by
        classical
        rw [pdsGlobalLayerBest, dite_eq_right_iff]; exact fun h ↦ absurd h hnot
      rw [hz, pdsTransformedObj_zero] at hpos_max; exact lt_irrefl 0 hpos_max
    have hmem_simp : pdsGlobalLayerBest R θ d ℓMax ∈ pdsTransformedSimplex R K := by
      rw [pdsGlobalLayerBest, dite_eq_left_of_eq_true (eq_true hex_ℓMax)]
      exact pdsGlobalCandSet_subset_pdsTransformedSimplex hR.le hθ hd ℓMax hex_ℓMax.choose_spec.1
    obtain ⟨hℓStar_le, hxStar_cand⟩ := hxStar.mem_pdsGlobalCandSet hK hR hθ hd
    set ℓStar := pdsActiveCutoff hK xStar
    have hex_ℓStar : ∃ x ∈ pdsGlobalCandSet R θ d ℓStar,
        IsMaxOn (pdsTransformedObj θ d) (pdsGlobalCandSet R θ d ℓStar) x :=
      (isCompact_pdsGlobalCandSet hR.le hθ hd ℓStar).exists_isMaxOn ⟨xStar, hxStar_cand⟩
        (continuous_pdsTransformedObj hθ d).continuousOn
    have hxStar_le : pdsTransformedObj θ d xStar ≤
        pdsTransformedObj θ d (pdsGlobalLayerBest R θ d ℓStar) := by
      rw [pdsGlobalLayerBest, dite_eq_left_of_eq_true (eq_true hex_ℓStar)]
      exact hex_ℓStar.choose_spec.2 hxStar_cand
    have hge : pdsTransformedObj θ d xStar ≤
        pdsTransformedObj θ d (pdsGlobalLayerBest R θ d ℓMax) :=
      hxStar_le.trans (hℓMax_spec.2 ℓStar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓStar_le⟩))
    exact ⟨hmem_simp, fun w hw ↦ (hxStar.2 hw).trans hge⟩
  · have hK1 : K = 1 := by omega
    have hpos_iff := hxStar.pos_iff_lt_pdsActiveCount hR hθ hd
    have hcnt_pos : 1 ≤ pdsActiveCount xStar := by
      have := (hpos_iff ⟨0, hK⟩).mp (hxStar.pos_zero hK hR hθ hd); omega
    have hcnt1 : pdsActiveCount xStar = 1 := le_antisymm
      ((pdsActiveCount_le K xStar).trans_eq hK1) hcnt_pos
    exact (eq_single_zero_of_pdsActiveCount_eq_one hK hxStar.1 hpos_iff hcnt1) ▸ hxStar

/-! ### 2. Algorithm 3, $\theta > 2$ counterexample, SSOSC local optimality, and heuristics -/

/-- Admissible active-layer index set $\mathcal{L}_p(\theta, R, \vec{d})$ for Algorithm 3. -/
def pdsLocalIndexSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun j : Fin K ↦
    j.1 + 1 ≤ pdsMaxActiveLayers R θ d ∧
      pdsSumMinus R θ d j (pdsLambdaMax R θ d j) ≤ 1 ∧
      1 ≤ pdsSumMinus R θ d j (pdsLambdaMin θ d)

@[simp]
theorem mem_pdsLocalIndexSet_iff {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) :
    j ∈ pdsLocalIndexSet R θ d ↔
      j.1 + 1 ≤ pdsMaxActiveLayers R θ d ∧
        pdsSumMinus R θ d j (pdsLambdaMax R θ d j) ≤ 1 ∧
        1 ≤ pdsSumMinus R θ d j (pdsLambdaMin θ d) := by
  simp [pdsLocalIndexSet]

theorem pdsSumMinus_zero_pdsLambdaMax {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsSumMinus R θ d ⟨0, hK⟩ (pdsLambdaMax R θ d ⟨0, hK⟩) = θ / 2 := by
  have hfilt : Finset.univ.filter (· ≤ (⟨0, hK⟩ : Fin K)) = {⟨0, hK⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp h)), fun h ↦ h ▸ le_rfl⟩
  rw [pdsSumMinus_def, hfilt, Finset.sum_singleton, pdsXMinus_def, pdsC_pdsLambdaMax hθ hd]
  simp

theorem pdsSumMinus_zero_pdsLambdaMin_of_le_two {K : ℕ} (hK : 0 < K) (R : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hθ2 : θ ≤ 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsSumMinus R θ d ⟨0, hK⟩ (pdsLambdaMin θ d) = 1 := by
  have hfilt : Finset.univ.filter (· ≤ (⟨0, hK⟩ : Fin K)) = {⟨0, hK⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp h)), fun h ↦ h ▸ le_rfl⟩
  rw [pdsSumMinus_def, hfilt, Finset.sum_singleton, pdsXMinus_def,
    pdsC_first_pdsLambdaMin hK R θ hd, psiLowerRoot_psi_of_le_two hθ.le hθ2]
  simp [div_self hθ.ne']

theorem zero_mem_pdsLocalIndexSet_of_le_two {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 < θ) (hθ2 : θ ≤ 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    ⟨0, hK⟩ ∈ pdsLocalIndexSet R θ d := by
  rw [mem_pdsLocalIndexSet_iff]
  refine ⟨(pdsMaxActiveLayers_pos hK hR hθ hd).1, ?_, ?_⟩
  · rw [pdsSumMinus_zero_pdsLambdaMax hK hθ hd]; linarith
  · rw [pdsSumMinus_zero_pdsLambdaMin_of_le_two hK R hθ hθ2 hd]

theorem pdsLocalIndexSet_nonempty_of_le_two {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 < θ) (hθ2 : θ ≤ 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    (pdsLocalIndexSet R θ d).Nonempty :=
  ⟨⟨0, hK⟩, zero_mem_pdsLocalIndexSet_of_le_two hK hR hθ hθ2 hd⟩

/-- Existence and uniqueness of $\lambda^- \in [\lambda_{\min}, \lambda_{\max}(\ell)]$ solving
$H_\ell^-(\lambda^-) = 1$ for every $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$. -/
theorem existsUnique_pdsSumMinus_eq_one_of_mem_pdsLocalIndexSet {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ ∈ pdsLocalIndexSet R θ d) :
    ∃! lam : ℝ, lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) ∧
      pdsSumMinus R θ d ℓ lam = 1 := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  obtain ⟨hℓ_le, hupp, hlow⟩ := (mem_pdsLocalIndexSet_iff R θ d ℓ).mp hℓ
  have hmin_le_max : pdsLambdaMin θ d ≤ pdsLambdaMax R θ d ℓ := by
    rcases le_or_gt 2 θ with hθ2 | hθ2
    · rw [pdsMaxActiveLayers_eq_one_of_two_le hK hθ2] at hℓ_le
      have hℓ0 : ℓ = ⟨0, hK⟩ := Fin.ext (by simp; omega)
      rw [hℓ0, pdsLambdaMin_of_pos hK, pdsLambdaMax_def, pow_zero, mul_one, le_div_iff₀ hθ]
      have hψ := psi_le_four_mul_exp_neg_two hθ.le; rw [psi_def] at hψ
      nlinarith [hd.pos ⟨0, hK⟩]
    · exact (le_pdsMaxActiveLayers_iff_of_lt_two hR hθ hθ2 hd ℓ).mp hℓ_le
  obtain ⟨lam, hmem, heq⟩ := intermediate_value_Icc' hmin_le_max
    (continuousOn_pdsSumMinus hK hR hθ hd ℓ) ⟨hupp, hlow⟩
  exact ⟨lam, ⟨hmem, heq⟩, fun lam' ⟨hmem', heq'⟩ ↦
    (strictAntiOn_pdsSumMinus hK hR hθ hd ℓ).injOn hmem' hmem (heq'.trans heq.symm)⟩

/-- Selected root $\lambda^-(\ell)$ solving $H_\ell^-(\lambda^-) = 1$ on
$[\lambda_{\min}, \lambda_{\max}(\ell)]$. -/
def pdsLocalMinusRoot {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : ℝ :=
  @dite _ (∃ lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ), pdsSumMinus R θ d ℓ lam = 1)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ pdsLambdaMin θ d)

/-- Per-$\ell$ candidate $\vec{x}^{(\ell)}$ in Algorithm 3. -/
def pdsLocalCand {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Fin K → ℝ :=
  if ℓ.1 = 0 then Pi.single ℓ 1 else pdsCandMinus R θ d ℓ (pdsLocalMinusRoot R θ d ℓ)

/-- Output $\vec{x}_{\mathrm{loc}}^\star$ of Algorithm 3: early return $(1, 0, \dots, 0)$ when
$\theta$ exceeds `pdsSingleLayerThreshold`, otherwise maximizing $G(\vec{x}^{(\ell)})$ across
$\ell \in \mathcal{L}_p(\theta, R, \vec{d})$. -/
def pdsLocalAlgOutput {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Fin K → ℝ :=
  if hK : 0 < K then
    if hK2 : 1 < K then
      if pdsSingleLayerThreshold hK2 R d < θ then Pi.single ⟨0, hK⟩ 1
      else
        let L := pdsLocalIndexSet R θ d
        if hL : L.Nonempty then
          pdsLocalCand R θ d
            (L.exists_max_image (fun ℓ ↦ pdsTransformedObj θ d (pdsLocalCand R θ d ℓ)) hL).choose
        else Pi.single ⟨0, hK⟩ 1
    else Pi.single ⟨0, hK⟩ 1
  else 0

/-- Whenever $\theta > 2$, $\mathcal{L}_p(\theta, R, \vec{d}) = \emptyset$ because
$\ell_{\mathrm{PDS}} = 1$ and $H_1^-(\lambda_{\max}(1)) = \theta / 2 > 1$, whereas Algorithm 3
returns $(1, 0, \dots, 0)$ with $1$ active layer. -/
theorem pdsLocalIndexSet_eq_empty_of_two_lt {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R)
    (hθ2 : 2 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsLocalIndexSet R θ d = ∅ ∧
      pdsLocalAlgOutput R θ d = Pi.single ⟨0, hK⟩ 1 ∧
      pdsActiveCount (pdsLocalAlgOutput R θ d) = 1 := by
  have hθ : 0 < θ := by linarith
  have hempty : pdsLocalIndexSet R θ d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    obtain ⟨hj_le, hupp, _⟩ := (mem_pdsLocalIndexSet_iff R θ d j).mp hj
    rw [pdsMaxActiveLayers_eq_one_of_two_le hK hθ2.le] at hj_le
    have hj0 : j = ⟨0, hK⟩ := Fin.ext (by simp; omega)
    rw [hj0, pdsSumMinus_zero_pdsLambdaMax hK hθ hd] at hupp; linarith
  have hout : pdsLocalAlgOutput R θ d = Pi.single ⟨0, hK⟩ 1 := by
    rw [pdsLocalAlgOutput, dite_eq_left_of_eq_true (eq_true hK)]
    split_ifs with hK2 hgt
    · rfl
    · exact absurd ((pdsSingleLayerThreshold_lt_two hK2 hR hd).trans hθ2) hgt
    · rfl
  have hcnt : pdsActiveCount (Pi.single (⟨0, hK⟩ : Fin K) (1 : ℝ)) = 1 := by
    rw [pdsActiveCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin K ↦
        0 < (Pi.single (⟨0, hK⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) i) = {⟨0, hK⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hi : i = ⟨0, hK⟩ <;> simp [hi]
    rw [hfilt, Finset.card_singleton]
  exact ⟨hempty, hout, hout ▸ hcnt⟩

/-- Concrete instance on $\mathrm{Fin}\,2$ ($R = 1$, $\theta = 3$, $\vec{d} = (3/5, 2/5)$)
showing $\mathcal{L}_p(\theta, R, \vec{d}) = \emptyset$ while `pdsLocalAlgOutput` equals
$(1, 0)$ with active count $1$. -/
theorem pdsLocalIndexSet_counterexample_fin2 :
    let d : Fin 2 → ℝ := ![(3 / 5 : ℝ), 2 / 5]
    IsNormalizedImportanceVec d ∧
      pdsLocalIndexSet (1 : ℝ) 3 d = ∅ ∧
      pdsLocalAlgOutput (1 : ℝ) 3 d = Pi.single 0 1 ∧
      pdsActiveCount (pdsLocalAlgOutput (1 : ℝ) 3 d) = 1 ∧
      ¬ ∃ ℓ ∈ pdsLocalIndexSet (1 : ℝ) 3 d,
          ∀ i : Fin 2, 0 < pdsLocalAlgOutput (1 : ℝ) 3 d i ↔ i ≤ ℓ := by
  intro d
  have hd : IsImportanceVec d := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [d]⟩
    fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hnorm : IsNormalizedImportanceVec d :=
    ⟨hd, by simp [d, Fin.sum_univ_two]; norm_num⟩
  obtain ⟨hempty, hout, hcnt⟩ :=
    pdsLocalIndexSet_eq_empty_of_two_lt (K := 2) Nat.zero_lt_two (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (2 : ℝ) < 3) hd
  exact ⟨hnorm, hempty, hout, hcnt, fun ⟨ℓ, hℓ, _⟩ ↦ by simp [hempty] at hℓ⟩

/-- KKT, LICQ, strict complementarity, SSOSC, and strict/isolated local optimality package for the
single-layer vertex $e_1 = (1, 0, \dots, 0)$ for all $\theta > 0$. -/
theorem pdsSingleZero_properties {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    let x : Fin K → ℝ := Pi.single ⟨0, hK⟩ 1
    x ∈ pdsTransformedSimplex R K ∧
      pdsActiveCount x = 1 ∧
      (∀ i : Fin K, 0 < x i ↔ i = ⟨0, hK⟩) ∧
      HasPDSOptStructure hK x ∧
      (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 x) ∧
      (∃ lam : ℝ, ∃ μ : Fin K → ℝ,
        0 < lam ∧
          (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ ∧
          (pdsNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 x) μ ∧
          (pdsNLP R θ d).HasSSOSC (WithLp.toLp 2 x) (fun _ ↦ -lam) μ) ∧
      IsStrictLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 x) ∧
      IsIsolatedLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 x) := by
  intro x
  have hx_mem : x ∈ pdsTransformedSimplex R K := mem_pdsTransformedSimplex_iff.mpr
    ⟨by rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K) (fun j _ hj ↦ by simp [x, hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [x],
      fun j ↦ by by_cases hj : j = ⟨0, hK⟩ <;> simp [x, hj]⟩
  have hx_pos : ∀ i : Fin K, 0 < x i ↔ i = ⟨0, hK⟩ := fun i ↦ by
    by_cases hi : i = ⟨0, hK⟩ <;> simp [x, hi]
  have hcnt : pdsActiveCount x = 1 := by
    rw [pdsActiveCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin K ↦ 0 < x i) = {⟨0, hK⟩} := by
      ext i; simp [hx_pos i]
    rw [hfilt, Finset.card_singleton]
  have hant : Antitone x := fun a b hab ↦ by
    by_cases hb : b = ⟨0, hK⟩
    · have ha : a = ⟨0, hK⟩ := le_antisymm (hab.trans_eq hb) (Fin.le_def.mpr (Nat.zero_le a.1))
      rw [ha, hb]
    · simp only [x, Pi.single_eq_of_ne hb]; exact hx_mem.2 a
  have hstruct : HasPDSOptStructure hK x := ⟨hant, by simp [x], fun i ↦
    ⟨fun hi j hij ↦ le_antisymm ((hant hij).trans_eq hi) (hx_mem.2 j), fun h ↦ h i le_rfl⟩,
    fun a ha b hb hab ↦ by
      have ha' : a.1 < 1 := by simpa [hcnt] using ha
      have hb' : b.1 < 1 := by simpa [hcnt] using hb
      have : a.1 < b.1 := hab; omega⟩
  let lam := pdsLambdaMin θ d
  let μ : Fin K → ℝ := fun i ↦ if i = ⟨0, hK⟩ then 0 else lam * ((2 : ℝ) ^ R) ^ (i : ℕ)
  have hlam_pos : 0 < lam := pdsLambdaMin_pos hK hθ hd
  have hkkt : (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ := by
    rw [pdsNLP_isKKTPoint_iff hθ R d x lam μ]
    refine ⟨hx_mem, fun i ↦ by
      dsimp [μ]; split_ifs
      · exact le_rfl
      · exact (mul_pos hlam_pos (pow_pos (Real.rpow_pos_of_pos two_pos R) _)).le,
      fun i ↦ by dsimp [μ, x]; by_cases hi : i = ⟨0, hK⟩ <;> simp [hi], fun i ↦ ?_⟩
    dsimp [μ, x]; by_cases hi : i = ⟨0, hK⟩
    · subst hi
      simp [pdsLayerGainDeriv_of_pos zero_lt_one, lam, pdsLambdaMin_of_pos hK]; ring
    · simp [hi]
  have hsc := pdsKKT_hasStrictComplementarity hθ hd hkkt
  have hssosc : (pdsNLP R θ d).HasSSOSC (WithLp.toLp 2 x) (fun _ ↦ -lam) μ := by
    rw [(pdsNLP R θ d).hasSSOSC_iff_matrix]; intro p hp hne
    obtain ⟨hsum_p, hzero_p⟩ := (pdsNLP_mem_activeKernel_toLp_iff R θ d x p).mp hp
    have hp_other : ∀ i : Fin K, i ≠ ⟨0, hK⟩ → p i = 0 := fun i hi ↦
      hzero_p i (by simp [x, hi])
    have hp0 : p ⟨0, hK⟩ = 0 := by
      rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)
        (fun i _ hi ↦ by rw [hp_other i hi, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum_p
      simpa using hsum_p
    exact absurd (funext fun i ↦ if hi : i = ⟨0, hK⟩ then hi ▸ hp0 else hp_other i hi) hne
  have hlicq := pdsNLP_hasLICQ_of_mem_pdsTransformedSimplex R θ d hx_mem
  have hstrict_min := (pdsNLP R θ d).isStrictLocalMinOn_of_ssosc
    (contDiff_pdsNLP_obj hθ R d).contDiffAt (fun a ↦ (contDiff_pdsNLP_eqCon R θ d a).contDiffAt)
    (fun j ↦ (contDiff_pdsNLP_ineqCon R θ d j).contDiffAt) hkkt hsc hssosc
  have hisol_min := (pdsNLP R θ d).isIsolatedLocalMinOn_of_ssosc
    (contDiff_pdsNLP_obj hθ R d).contDiffAt (fun a ↦ (contDiff_pdsNLP_eqCon R θ d a).contDiffAt)
    (fun j ↦ (contDiff_pdsNLP_ineqCon R θ d j).contDiffAt) hlicq hkkt hsc hssosc
  exact ⟨hx_mem, hcnt, hx_pos, hstruct, hlicq, ⟨lam, μ, hlam_pos, hkkt, hsc, hssosc⟩,
    hstrict_min, hisol_min⟩

/-- Every per-$\ell$ Algorithm 3 candidate $\vec{x}^{(\ell)}$ ($\ell \in \mathcal{L}_p$) satisfies
KKT, LICQ, strict complementarity, SSOSC, strict and isolated local optimality,
`HasPDSOptStructure`, and exact active support $i \le \ell$. -/
theorem pdsLocalCand_properties {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : ℓ ∈ pdsLocalIndexSet R θ d) :
    let x := pdsLocalCand R θ d ℓ
    x ∈ pdsTransformedSimplex R K ∧
      pdsActiveCount x = ℓ.1 + 1 ∧
      (∀ i : Fin K, 0 < x i ↔ i ≤ ℓ) ∧
      HasPDSOptStructure hK x ∧
      (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 x) ∧
      (∃ lam : ℝ, ∃ μ : Fin K → ℝ,
        0 < lam ∧
          (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ ∧
          (pdsNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 x) μ ∧
          (pdsNLP R θ d).HasSSOSC (WithLp.toLp 2 x) (fun _ ↦ -lam) μ) ∧
      IsStrictLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 x) ∧
      IsIsolatedLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 x) := by
  intro x
  by_cases h0 : ℓ.1 = 0
  · have hℓ0 : ℓ = ⟨0, hK⟩ := Fin.ext (by simpa using h0)
    have hx_eq : x = Pi.single ⟨0, hK⟩ 1 := by simp [x, pdsLocalCand, hℓ0]
    obtain ⟨hmem, hcnt, hpos, hstruct, hlicq, hkkt, hsm, him⟩ :=
      pdsSingleZero_properties (R := R) hK hθ hd
    refine ⟨hx_eq ▸ hmem, by rw [hx_eq, hcnt, h0], fun i ↦ ?_, hx_eq ▸ hstruct, hx_eq ▸ hlicq,
      hx_eq ▸ hkkt, hx_eq ▸ hsm, hx_eq ▸ him⟩
    rw [hx_eq, hpos i, hℓ0]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Fin.le_def.mpr (Nat.zero_le i.1))⟩
  · have hex := existsUnique_pdsSumMinus_eq_one_of_mem_pdsLocalIndexSet hR hθ hd hℓ
    set lam := pdsLocalMinusRoot R θ d ℓ
    have hlam_spec : lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) ∧
        pdsSumMinus R θ d ℓ lam = 1 := by
      rw [show lam = pdsLocalMinusRoot R θ d ℓ from rfl, pdsLocalMinusRoot,
        dite_eq_left_of_eq_true (eq_true hex.exists)]
      exact hex.exists.choose_spec
    have hx_eq : x = pdsCandMinus R θ d ℓ lam := by simp [x, pdsLocalCand, h0, lam]
    have hlam_pos : 0 < lam := lt_of_lt_of_le (pdsLambdaMin_pos hK hθ hd) hlam_spec.1.1
    have hx_ge_half : ∀ i : Fin K, i ≤ ℓ → θ / 2 ≤ x i := fun i hi ↦ by
      rw [hx_eq, pdsCandMinus_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h, pdsXMinus_def]
      have hc := pdsC_mem_Icc hK hR hθ hd hi hlam_spec.1
      have hc0 := lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1
      exact div_le_div_of_nonneg_left hθ.le (psiLowerRoot_pos hc0 hc.2) (psiLowerRoot_le_two hc.2)
    have hx_pos : ∀ i : Fin K, 0 < x i ↔ i ≤ ℓ := fun i ↦ by
      refine ⟨fun hp ↦ ?_, fun hi ↦ lt_of_lt_of_le (half_pos hθ) (hx_ge_half i hi)⟩
      by_contra hgt; rw [hx_eq, pdsCandMinus_def] at hp; simp [hgt] at hp
    have hx_mem : x ∈ pdsTransformedSimplex R K := mem_pdsTransformedSimplex_iff.mpr
      ⟨by rw [hx_eq, weightedSum_pdsCandMinus, hlam_spec.2], fun i ↦
        if hi : i ≤ ℓ then ((hx_pos i).mpr hi).le else by rw [hx_eq, pdsCandMinus_def]; simp [hi]⟩
    have hcnt : pdsActiveCount x = ℓ.1 + 1 := by
      rw [pdsActiveCount_def]
      have hfilt : (Finset.univ.filter fun i : Fin K ↦ 0 < x i) = Finset.Iic ℓ := by
        ext i; simp [hx_pos i]
      rw [hfilt, Fin.card_Iic]
    have hstrict_prefix : StrictAntiOn x {i : Fin K | i ≤ ℓ} := fun a ha b hb hab ↦ by
      simp only [hx_eq, pdsCandMinus_def, show a ≤ ℓ from ha, show b ≤ ℓ from hb, ↓reduceIte,
        pdsXMinus_def]
      have hca := pdsC_mem_Icc hK hR hθ hd ha hlam_spec.1
      have hcb := pdsC_mem_Icc hK hR hθ hd hb hlam_spec.1
      have hpos_a := psiLowerRoot_pos
        (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hca.1) hca.2
      exact div_lt_div_of_pos_left hθ hpos_a <| strictMonoOn_psiLowerRoot
        ⟨(mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)).le.trans hca.1, hca.2⟩
        ⟨(mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)).le.trans hcb.1, hcb.2⟩
        (pdsC_strictMono_index hR hθ hlam_pos hd hab)
    have hant : Antitone x := fun a b hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
      by_cases hb : b ≤ ℓ
      · exact (hstrict_prefix (hlt.le.trans hb) hb hlt).le
      · rw [show x b = 0 by rw [hx_eq, pdsCandMinus_def]; simp [hb]]; exact hx_mem.2 a
    have hstruct : HasPDSOptStructure hK x := ⟨hant,
      (hx_pos _).mpr (Fin.le_def.mpr (Nat.zero_le ℓ.1)),
      fun i ↦ ⟨fun hi j hij ↦ le_antisymm ((hant hij).trans_eq hi) (hx_mem.2 j),
        fun h ↦ h i le_rfl⟩,
      fun a ha b hb hab ↦ hstrict_prefix
        (Nat.lt_succ_iff.mp (by simpa [hcnt] using ha))
        (Nat.lt_succ_iff.mp (by simpa [hcnt] using hb)) hab⟩
    let μ : Fin K → ℝ := fun i ↦ if i ≤ ℓ then 0 else lam * ((2 : ℝ) ^ R) ^ (i : ℕ)
    have hkkt : (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ := by
      rw [pdsNLP_isKKTPoint_iff hθ R d x lam μ]
      refine ⟨hx_mem, fun i ↦ by
        dsimp [μ]; split_ifs
        · exact le_rfl
        · exact (mul_pos hlam_pos (pow_pos (Real.rpow_pos_of_pos two_pos R) _)).le,
        fun i ↦ by dsimp [μ]; rw [hx_eq, pdsCandMinus_def]; split_ifs <;> simp, fun i ↦ ?_⟩
      dsimp [μ]; rw [hx_eq, pdsCandMinus_def]; split_ifs with hi
      · have hc := pdsC_mem_Icc hK hR hθ hd hi hlam_spec.1
        have hc0 := lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1
        have hr_pos := psiLowerRoot_pos hc0 hc.2
        have hxi_pos : 0 < pdsXMinus R θ d i lam := div_pos hθ hr_pos
        have hdiv_θ : θ / (θ / psiLowerRoot (pdsC R θ d i lam)) =
            psiLowerRoot (pdsC R θ d i lam) := by field_simp [hθ.ne']
        rw [pdsLayerGainDeriv_eq_psi_div hθ.ne' hxi_pos, pdsXMinus_def,
          hdiv_θ, psi_psiLowerRoot hc0.le hc.2, pdsC_def]
        field_simp [hθ.ne', (hd.pos i).ne']; ring
      · simp
    have hsc := pdsKKT_hasStrictComplementarity hθ hd hkkt
    have hssosc : (pdsNLP R θ d).HasSSOSC (WithLp.toLp 2 x) (fun _ ↦ -lam) μ := by
      rw [(pdsNLP R θ d).hasSSOSC_iff_matrix]; intro p hp hne
      obtain ⟨hsum_p, hzero_p⟩ := (pdsNLP_mem_activeKernel_toLp_iff R θ d x p).mp hp
      have hp_gt : ∀ i : Fin K, ¬ i ≤ ℓ → p i = 0 := fun i hi ↦
        hzero_p i (by rw [hx_eq, pdsCandMinus_def]; simp [hi])
      have hex_lt : ∃ i₀ : Fin K, i₀ < ℓ ∧ p i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hp_other : ∀ i : Fin K, i ≠ ℓ → p i = 0 := fun i hi ↦
          if hle : i ≤ ℓ then hall i (lt_of_le_of_ne hle hi) else hp_gt i hle
        have hsum_single : ((2 : ℝ) ^ R) ^ (ℓ : ℕ) * p ℓ = 0 := by
          rw [← hsum_p]; symm
          exact Finset.sum_eq_single ℓ (fun i _ hi ↦ by rw [hp_other i hi, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)
        have hpℓ : p ℓ = 0 := (mul_eq_zero.mp hsum_single).resolve_left
          (pow_pos (Real.rpow_pos_of_pos two_pos R) _).ne'
        exact hne (funext fun i ↦ if hi : i = ℓ then hi ▸ hpℓ else hp_other i hi)
      obtain ⟨i₀, hi₀_lt, hpi₀_ne⟩ := hex_lt
      have hx_gt : θ / 2 < x i₀ := by
        rw [hx_eq, pdsCandMinus_def, ite_eq_left_iff.mpr fun h ↦ absurd hi₀_lt.le h, pdsXMinus_def]
        have hc := pdsC_mem_Icc hK hR hθ hd hi₀_lt.le hlam_spec.1
        have hc0 := lt_of_lt_of_le (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)) hc.1
        have hc_lt : pdsC R θ d i₀ lam < 4 * Real.exp (-2) := lt_of_lt_of_le
          (pdsC_strictMono_index hR hθ hlam_pos hd hi₀_lt)
          (pdsC_mem_Icc hK hR hθ hd le_rfl hlam_spec.1).2
        exact div_lt_div_of_pos_left hθ (psiLowerRoot_pos hc0 hc.2) (psiLowerRoot_lt_two hc_lt)
      rw [pdsNLP_dotProduct_lagrangianHessianMatrix_mulVec hθ R d]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · by_cases hi : i ≤ ℓ
        · exact mul_nonneg (mul_nonneg (neg_nonneg.mpr
            (pdsLayerGainSecondDeriv_nonpos_of_half_le hθ (hx_ge_half i hi)))
            (hd.nonneg i)) (sq_nonneg _)
        · rw [hp_gt i hi]; simp
      · exact mul_pos (mul_pos (neg_pos.mpr
          (pdsLayerGainSecondDeriv_neg_of_half_lt hθ hx_gt)) (hd.pos i₀))
          (sq_pos_of_ne_zero hpi₀_ne)
    have hlicq := pdsNLP_hasLICQ_of_mem_pdsTransformedSimplex R θ d hx_mem
    have hstrict_min := (pdsNLP R θ d).isStrictLocalMinOn_of_ssosc
      (contDiff_pdsNLP_obj hθ R d).contDiffAt (fun a ↦ (contDiff_pdsNLP_eqCon R θ d a).contDiffAt)
      (fun j ↦ (contDiff_pdsNLP_ineqCon R θ d j).contDiffAt) hkkt hsc hssosc
    have hisol_min := (pdsNLP R θ d).isIsolatedLocalMinOn_of_ssosc
      (contDiff_pdsNLP_obj hθ R d).contDiffAt (fun a ↦ (contDiff_pdsNLP_eqCon R θ d a).contDiffAt)
      (fun j ↦ (contDiff_pdsNLP_ineqCon R θ d j).contDiffAt) hlicq hkkt hsc hssosc
    exact ⟨hx_mem, hcnt, hx_pos, hstruct, hlicq, ⟨lam, μ, hlam_pos, hkkt, hsc, hssosc⟩,
      hstrict_min, hisol_min⟩

private lemma isStrictLocalMax_pdsTransformedObj_of_min {K : ℕ} {R θ : ℝ} {d x : Fin K → ℝ}
    (hmin : IsStrictLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 x)) :
    ∀ᶠ y in 𝓝 x, y ∈ pdsTransformedSimplex R K → y ≠ x →
      pdsTransformedObj θ d y < pdsTransformedObj θ d x := by
  have hev := (continuous_toLp.tendsto x).eventually ((isStrictLocalMinOn_iff _ _ _).mp hmin).2
  filter_upwards [hev] with y hy hw hne
  have hlt := hy ((pdsNLP_mem_feasibleSet_toLp_iff R θ d y).mpr hw) fun heq ↦
    hne (funext fun i ↦ congr_arg (fun z : EuclideanSpace ℝ (Fin K) ↦ z i) heq)
  simp only [pdsNLP_obj] at hlt; linarith

/-- For $0 < \theta \le 2$, Algorithm 3 returns a strict and isolated local maximizer with active
cutoff $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ satisfying KKT, LICQ, strict complementarity,
SSOSC, and `HasPDSOptStructure`. -/
theorem pdsLocalAlgOutput_theorem_of_le_two {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 < θ) (hθ2 : θ ≤ 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    let xLoc := pdsLocalAlgOutput R θ d
    xLoc ∈ pdsTransformedSimplex R K ∧
      HasPDSOptStructure hK xLoc ∧
      (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 xLoc) ∧
      (∃ lam : ℝ, ∃ μ : Fin K → ℝ,
        0 < lam ∧
          (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 xLoc) (fun _ ↦ -lam) μ ∧
          (pdsNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 xLoc) μ ∧
          (pdsNLP R θ d).HasSSOSC (WithLp.toLp 2 xLoc) (fun _ ↦ -lam) μ) ∧
      IsStrictLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 xLoc) ∧
      IsIsolatedLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 xLoc) ∧
      (∀ᶠ x in 𝓝 xLoc, x ∈ pdsTransformedSimplex R K → x ≠ xLoc →
        pdsTransformedObj θ d x < pdsTransformedObj θ d xLoc) ∧
      ∃ ℓ ∈ pdsLocalIndexSet R θ d, ∀ i : Fin K, 0 < xLoc i ↔ i ≤ ℓ := by
  intro xLoc
  have hmem_cand : ∃ ℓ ∈ pdsLocalIndexSet R θ d, xLoc = pdsLocalCand R θ d ℓ := by
    dsimp only [xLoc]; rw [pdsLocalAlgOutput, dite_eq_left_of_eq_true (eq_true hK)]
    split_ifs with hK2 hgt
    · exact ⟨⟨0, hK⟩, zero_mem_pdsLocalIndexSet_of_le_two hK hR hθ hθ2 hd,
        by simp [pdsLocalCand]⟩
    · have hL := pdsLocalIndexSet_nonempty_of_le_two hK hR hθ hθ2 hd
      rw [dite_eq_left_of_eq_true (eq_true hL)]
      let c := (pdsLocalIndexSet R θ d).exists_max_image
        (fun ℓ ↦ pdsTransformedObj θ d (pdsLocalCand R θ d ℓ)) hL
      exact ⟨c.choose, c.choose_spec.1, rfl⟩
    · exact ⟨⟨0, hK⟩, zero_mem_pdsLocalIndexSet_of_le_two hK hR hθ hθ2 hd,
        by simp [pdsLocalCand]⟩
  obtain ⟨ℓ, hℓ, hx_eq⟩ := hmem_cand
  have hcand := pdsLocalCand_properties hK hR hθ hd hℓ
  dsimp only at hcand; rw [← hx_eq] at hcand
  obtain ⟨hmem, _, hpos, hstruct, hlicq, hkkt, hsm, him⟩ := hcand
  exact ⟨hmem, hstruct, hlicq, hkkt, hsm, him,
    isStrictLocalMax_pdsTransformedObj_of_min hsm, ⟨ℓ, hℓ, hpos⟩⟩

/-- For all $\theta > 0$, Algorithm 3 returns a strict and isolated local maximizer satisfying
KKT, LICQ, strict complementarity, SSOSC, and `HasPDSOptStructure`, with active cutoff in
$\mathcal{L}_p(\theta, R, \vec{d})$ when $\theta \le 2$ and globally optimal single-layer output
$(1, 0, \dots, 0)$ when $\theta > 2$. -/
theorem pdsLocalAlgOutput_theorem {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    let xLoc := pdsLocalAlgOutput R θ d
    xLoc ∈ pdsTransformedSimplex R K ∧
      HasPDSOptStructure hK xLoc ∧
      (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 xLoc) ∧
      (∃ lam : ℝ, ∃ μ : Fin K → ℝ,
        0 < lam ∧
          (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 xLoc) (fun _ ↦ -lam) μ ∧
          (pdsNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 xLoc) μ ∧
          (pdsNLP R θ d).HasSSOSC (WithLp.toLp 2 xLoc) (fun _ ↦ -lam) μ) ∧
      IsStrictLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 xLoc) ∧
      IsIsolatedLocalMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 xLoc) ∧
      (∀ᶠ x in 𝓝 xLoc, x ∈ pdsTransformedSimplex R K → x ≠ xLoc →
        pdsTransformedObj θ d x < pdsTransformedObj θ d xLoc) ∧
      (θ ≤ 2 → ∃ ℓ ∈ pdsLocalIndexSet R θ d, ∀ i : Fin K, 0 < xLoc i ↔ i ≤ ℓ) ∧
      (2 < θ → IsOptPDSTransformed R θ d xLoc ∧ pdsActiveCount xLoc = 1 ∧
        xLoc = Pi.single ⟨0, hK⟩ 1) := by
  intro xLoc
  rcases le_or_gt θ 2 with hθ2 | hθ2
  · obtain ⟨hmem, hstruct, hlicq, hkkt, hsm, him, hmax, hloc⟩ :=
      pdsLocalAlgOutput_theorem_of_le_two hK hR.le hθ hθ2 hd
    exact ⟨hmem, hstruct, hlicq, hkkt, hsm, him, hmax, fun _ ↦ hloc,
      fun hgt ↦ absurd hgt (not_lt.mpr hθ2)⟩
  · obtain ⟨_, hout, hcnt⟩ := pdsLocalIndexSet_eq_empty_of_two_lt hK hR.le hθ2 hd
    have hsingle := pdsSingleZero_properties (R := R) hK hθ hd
    dsimp only at hsingle; rw [← hout] at hsingle
    obtain ⟨hmem, _, _, hstruct, hlicq, hkkt, hsm, him⟩ := hsingle
    exact ⟨hmem, hstruct, hlicq, hkkt, hsm, him,
      isStrictLocalMax_pdsTransformedObj_of_min hsm,
      fun hle ↦ absurd hle (not_le.mpr hθ2),
      fun _ ↦ ⟨by
        dsimp [xLoc]; rw [hout]
        exact isOptPDSTransformed_single_of_two_le hK hR hθ2.le hd, hcnt, hout⟩⟩

/-- SLSQP heuristic initialization $\vec{x}_i \in \mathcal{S}_K$ supported on $\{1, \dots, i\}$. -/
def pdsHeuristicInit {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i : Fin K) : Fin K → ℝ :=
  fun j ↦ if j ≤ i then
    (1 / ∑ n ∈ Finset.univ.filter (· ≤ i), d n) * (d j / ((2 : ℝ) ^ R) ^ (j : ℕ)) else 0

theorem pdsHeuristicInit_def {K : ℕ} (R : ℝ) (d : Fin K → ℝ) (i j : Fin K) :
    pdsHeuristicInit R d i j = if j ≤ i then
      (1 / ∑ n ∈ Finset.univ.filter (· ≤ i), d n) * (d j / ((2 : ℝ) ^ R) ^ (j : ℕ)) else 0 := rfl

theorem pdsHeuristicInit_pos_iff {K : ℕ} (R : ℝ) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i j : Fin K) : 0 < pdsHeuristicInit R d i j ↔ j ≤ i := by
  set S : ℝ := ∑ n ∈ Finset.univ.filter (· ≤ i), d n
  have hS : 0 < S := Finset.sum_pos (fun n _ ↦ hd.pos n)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  rw [pdsHeuristicInit_def]; split_ifs with hj
  · exact iff_of_true (mul_pos (one_div_pos.mpr hS)
      (div_pos (hd.pos j) (pow_pos (Real.rpow_pos_of_pos two_pos R) _))) hj
  · exact iff_of_false (lt_irrefl 0) hj

theorem pdsActiveCount_pdsHeuristicInit {K : ℕ} (R : ℝ) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i : Fin K) : pdsActiveCount (pdsHeuristicInit R d i) = i.1 + 1 := by
  rw [pdsActiveCount_def]
  have hfilt :
      (Finset.univ.filter fun j : Fin K ↦ 0 < pdsHeuristicInit R d i j) = Finset.Iic i := by
    ext j; simp [pdsHeuristicInit_pos_iff R hd i j]
  rw [hfilt, Fin.card_Iic]

/-- Membership $\vec{x}_i \in \mathcal{S}_K$ of each heuristic initialization vector. -/
theorem pdsHeuristicInit_mem_pdsTransformedSimplex {K : ℕ} (R : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (i : Fin K) : pdsHeuristicInit R d i ∈ pdsTransformedSimplex R K := by
  set S : ℝ := ∑ n ∈ Finset.univ.filter (· ≤ i), d n
  have hS : 0 < S := Finset.sum_pos (fun n _ ↦ hd.pos n)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  refine mem_pdsTransformedSimplex_iff.mpr ⟨?_, fun j ↦ ?_⟩
  · calc ∑ j : Fin K, ((2 : ℝ) ^ R) ^ (j : ℕ) * pdsHeuristicInit R d i j
        = ∑ j ∈ Finset.univ.filter (· ≤ i),
            ((2 : ℝ) ^ R) ^ (j : ℕ) * ((1 / S) * (d j / ((2 : ℝ) ^ R) ^ (j : ℕ))) := by
          simp [pdsHeuristicInit_def, S, Finset.sum_filter]
      _ = ∑ j ∈ Finset.univ.filter (· ≤ i), d j / S := Finset.sum_congr rfl fun j _ ↦ by
          have hpow : ((2 : ℝ) ^ R) ^ (j : ℕ) ≠ 0 :=
            (pow_pos (Real.rpow_pos_of_pos two_pos R) _).ne'
          field_simp [hpow, hS.ne']
      _ = S / S := by rw [← Finset.sum_div]
      _ = 1 := div_self hS.ne'
  · by_cases hj : j ≤ i
    · exact ((pdsHeuristicInit_pos_iff R hd i j).mpr hj).le
    · rw [pdsHeuristicInit_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

end AlgorithmsAndHeuristics

/-! ### 3. Bisection and `ComputeRootsForIndex` equivalence (`main.tex:1051--1211`) -/

section BisectionAndMixedRoots

/-- Identification of Algorithm 3's principal-branch root $\lambda^-(\ell)$ with `bisectionSearch`
(`main.tex:1125, 1194`). -/
theorem pdsLocalMinusRoot_eq_bisectionSearch {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : ℓ ∈ pdsLocalIndexSet R θ d) :
    pdsLocalMinusRoot R θ d ℓ =
      bisectionSearch (fun lam ↦ pdsSumMinus R θ d ℓ lam - 1) (pdsLambdaMin θ d)
        (pdsLambdaMax R θ d ℓ) := by
  have hex := existsUnique_pdsSumMinus_eq_one_of_mem_pdsLocalIndexSet hR hθ hd hℓ
  have huniq : ∃! lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ),
      pdsSumMinus R θ d ℓ lam - 1 = 0 := by
    obtain ⟨lam, ⟨hmem, heq⟩, huni⟩ := hex
    exact ⟨lam, ⟨hmem, sub_eq_zero.mpr heq⟩,
      fun lam' ⟨hmem', heq'⟩ ↦ huni lam' ⟨hmem', sub_eq_zero.mp heq'⟩⟩
  have hchoose : pdsLocalMinusRoot R θ d ℓ = hex.exists.choose := by
    rw [pdsLocalMinusRoot, dite_eq_left_of_eq_true (eq_true hex.exists)]
  have hspec := hex.exists.choose_spec
  rw [hchoose]
  exact (bisectionSearch_eq_of_mem_Icc_eq_zero huniq hspec.1 (sub_eq_zero.mpr hspec.2)).symm

private lemma pdsSumPlus_eq_branchSum {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    pdsSumPlus R θ d ℓ lam =
      θ * ((∑ i ∈ Finset.univ.filter (· < ℓ),
          pdsWeightCoeff R i / psiLowerRoot (pdsC R θ d i lam)) +
        pdsWeightCoeff R ℓ / psiUpperRoot (pdsC R θ d ℓ lam)) := by
  rw [pdsSumPlus_def, pdsXPlus_def]
  have hsum : ∑ i ∈ Finset.univ.filter (· < ℓ),
      ((2 : ℝ) ^ R) ^ (i : ℕ) * pdsXMinus R θ d i lam =
      θ * ∑ i ∈ Finset.univ.filter (· < ℓ),
        pdsWeightCoeff R i / psiLowerRoot (pdsC R θ d i lam) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pdsXMinus_def, pdsWeightCoeff_def]
    ring
  rw [hsum, pdsWeightCoeff_def]
  ring

/-- Equivalence between Algorithm 2's per-$\ell$ candidate set $\mathcal{C}_\ell$ and its
constructive implementation via `bisectionSearch` and `pdsComputeRootsForIndex`
(`ComputeRootsForIndex`, `main.tex:1051--1167`). -/
theorem pdsGlobalCandSet_eq_bisection_union {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : 0 < ℓ.1)
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d) :
    pdsGlobalCandSet R θ d ℓ =
      (if ℓ ∈ pdsLocalIndexSet R θ d then
        {pdsCandMinus R θ d ℓ
          (bisectionSearch (fun lam ↦ pdsSumMinus R θ d ℓ lam - 1) (pdsLambdaMin θ d)
            (pdsLambdaMax R θ d ℓ))}
       else ∅) ∪
        (pdsCandPlus R θ d ℓ '' (pdsComputeRootsForIndex R θ d ℓ : Set ℝ)) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  rw [pdsGlobalCandSet_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hℓ.ne')]
  congr 1
  · by_cases hmem : ℓ ∈ pdsLocalIndexSet R θ d
    · simp only [hmem, ↓reduceIte]
      obtain ⟨_, hupp, hlow⟩ := (mem_pdsLocalIndexSet_iff R θ d ℓ).mp hmem
      have hex := existsUnique_pdsSumMinus_eq_one_of_mem_pdsLocalIndexSet hR.le hθ hd hmem
      set lam0 := bisectionSearch (fun lam ↦ pdsSumMinus R θ d ℓ lam - 1)
        (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)
      have hlam0_eq : pdsLocalMinusRoot R θ d ℓ = lam0 :=
        pdsLocalMinusRoot_eq_bisectionSearch hR.le hθ hd hmem
      have hchoose : pdsLocalMinusRoot R θ d ℓ = hex.exists.choose := by
        rw [pdsLocalMinusRoot, dite_eq_left_of_eq_true (eq_true hex.exists)]
      have hspec := hex.exists.choose_spec
      rw [← hchoose, hlam0_eq] at hspec
      have hset : {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
          pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
            1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumMinus R θ d ℓ lam = 1} =
          {lam0} := by
        ext lam
        simp only [mem_sep_iff, mem_singleton_iff]
        refine ⟨fun ⟨hlam, _, _, heq⟩ ↦ hex.unique ⟨hlam, heq⟩ hspec, ?_⟩
        rintro rfl
        exact ⟨hspec.1, hupp, hlow, hspec.2⟩
      rw [hset, image_singleton]
    · simp only [hmem, ↓reduceIte]
      have hnot : ¬ (pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
          1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d)) := fun h ↦
        hmem ((mem_pdsLocalIndexSet_iff R θ d ℓ).mpr ⟨hℓ_le, h.1, h.2⟩)
      have hset : {lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) |
          pdsSumMinus R θ d ℓ (pdsLambdaMax R θ d ℓ) ≤ 1 ∧
            1 ≤ pdsSumMinus R θ d ℓ (pdsLambdaMin θ d) ∧ pdsSumMinus R θ d ℓ lam = 1} = ∅ := by
        ext lam
        simp only [mem_sep_iff, mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2, _⟩
        exact hnot ⟨h1, h2⟩
      rw [hset, image_empty]
  · congr 1
    ext lam
    simp only [mem_sep_iff, Finset.mem_coe,
      mem_pdsComputeRootsForIndex_iff hR hθ hθ2 hd hℓ hℓ_le, ← pdsSumPlus_eq_branchSum]
    refine ⟨fun ⟨hlam, _, hsp⟩ ↦ ⟨hlam, hsp⟩, fun ⟨hlam, hsp⟩ ↦ ⟨hlam, ?_, hsp⟩⟩
    have h1 := pdsSumPlus_le_pdsSumMinus hK hR.le hθ hd ℓ hlam
    have h2 := (strictAntiOn_pdsSumMinus hK hR.le hθ hd ℓ).antitoneOn
      ⟨le_rfl, hlam.1.trans hlam.2⟩ hlam hlam.1
    linarith

/-- Finiteness of each per-$\ell$ global candidate set $\mathcal{C}_\ell$ for
$\ell + 1 \le \ell_{\mathrm{PDS}}$. -/
theorem finite_pdsGlobalCandSet_of_le {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ_le : ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d) : (pdsGlobalCandSet R θ d ℓ).Finite := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  rcases Nat.eq_zero_or_pos ℓ.1 with h0 | hℓ
  · rw [pdsGlobalCandSet_def]
    simp only [h0, ↓reduceIte]
    exact Set.finite_singleton _
  · rcases lt_or_ge θ 2 with hθ2 | hθ2
    · rw [pdsGlobalCandSet_eq_bisection_union hR hθ hθ2 hd hℓ hℓ_le]
      refine Set.Finite.union ?_ ((pdsComputeRootsForIndex R θ d ℓ).finite_toSet.image _)
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
    · rw [pdsMaxActiveLayers_eq_one_of_two_le hK hθ2 d] at hℓ_le
      omega

end BisectionAndMixedRoots

/-! ### 4. v2 Algorithm 3 suboptimality counterexample (`main.tex:466, 1034, 1216`) -/

section Algorithm2Suboptimality

private lemma two_rpow_six : (2 : ℝ) ^ (6 : ℝ) = 64 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

private lemma isImportanceVec_fin2_v2 : IsImportanceVec ![(51 / 100 : ℝ), 49 / 100] := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> norm_num⟩
  fin_cases i <;> fin_cases j <;> simp_all; norm_num

/-- The v2 counterexample vector $\vec{d} = (51/100, 49/100)$ is a normalized importance vector
(`main.tex:1034`). -/
theorem isNormalizedImportanceVec_fin2_v2 :
    IsNormalizedImportanceVec ![(51 / 100 : ℝ), 49 / 100] :=
  ⟨isImportanceVec_fin2_v2, by simp [Fin.sum_univ_two]; norm_num⟩

/-- On $K = 2$, $R = 6$, $\vec{d} = (51/100, 49/100)$, the SNR ratio $\theta = 1/40$ does not
exceed the single-layer threshold (`main.tex:1034`). -/
theorem one_forty_le_pdsSingleLayerThreshold_fin2_v2 :
    (1 / 40 : ℝ) ≤
      pdsSingleLayerThreshold (K := 2) Nat.one_lt_two 6 ![(51 / 100 : ℝ), 49 / 100] := by
  let d : Fin 2 → ℝ := ![(51 / 100 : ℝ), 49 / 100]
  change (1 / 40 : ℝ) ≤ pdsSingleLayerThreshold (K := 2) Nat.one_lt_two 6 d
  rw [pdsSingleLayerThreshold_eq_psiLowerRoot]
  set c : ℝ := 4 * Real.exp (-2) * (d ⟨1, Nat.one_lt_two⟩ / ((2 : ℝ) ^ (6 : ℝ) * d ⟨0, by omega⟩))
  have hc_eq : c = (49 / 816 : ℝ) * Real.exp (-2) := by
    dsimp [c, d]; rw [two_rpow_six]; norm_num; ring
  have hexp_le : Real.exp (-(1 / 40 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpsi_le : psi (1 / 40 : ℝ) ≤ 1 / 1600 := by
    rw [psi_def]; nlinarith [Real.exp_pos (-(1 / 40 : ℝ))]
  have hexp2_lt : Real.exp 2 < 9 := by
    have h1 := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 : ℝ)]
  have hexp_neg2_gt : (1 / 9 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]; exact hexp2_lt
  have hpsi_le_c : psi (1 / 40 : ℝ) ≤ c := by
    rw [hc_eq]
    have hc_gt : (49 / 816 : ℝ) * (1 / 9) < (49 / 816 : ℝ) * Real.exp (-2) :=
      mul_lt_mul_of_pos_left hexp_neg2_gt (by norm_num)
    linarith
  have hpsi_mem : psi (1 / 40 : ℝ) ∈ Icc 0 (4 * Real.exp (-2)) :=
    ⟨psi_nonneg _, psi_le_four_mul_exp_neg_two (by norm_num)⟩
  have hc_mem : c ∈ Icc 0 (4 * Real.exp (-2)) := by
    rw [hc_eq]
    exact ⟨mul_nonneg (by norm_num) (Real.exp_pos (-2)).le, by nlinarith [Real.exp_pos (-2)]⟩
  have hmono := strictMonoOn_psiLowerRoot.monotoneOn hpsi_mem hc_mem hpsi_le_c
  rw [psi_def] at hmono; rwa [psiLowerRoot_psi_of_le_two (by norm_num) (by norm_num)] at hmono

/-- On $K = 2$, $R = 6$, $\theta = 1/40$, $\vec{d} = (51/100, 49/100)$, the two-layer index
$2$ is excluded from $\mathcal{L}_p(\theta, R, \vec{d})$ (`main.tex:1034`). -/
theorem one_not_mem_pdsLocalIndexSet_fin2_v2 :
    (⟨1, Nat.one_lt_two⟩ : Fin 2) ∉
      pdsLocalIndexSet (6 : ℝ) (1 / 40) ![(51 / 100 : ℝ), 49 / 100] := by
  let d : Fin 2 → ℝ := ![(51 / 100 : ℝ), 49 / 100]
  intro hmem
  have hupp := ((mem_pdsLocalIndexSet_iff (6 : ℝ) (1 / 40) d ⟨1, Nat.one_lt_two⟩).mp hmem).2.1
  set lam := pdsLambdaMax (6 : ℝ) (1 / 40) d ⟨1, Nat.one_lt_two⟩
  have hfilt : Finset.univ.filter (· ≤ (⟨1, Nat.one_lt_two⟩ : Fin 2)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)
  have hsum_eq : pdsSumMinus (6 : ℝ) (1 / 40) d ⟨1, Nat.one_lt_two⟩ lam =
      pdsXMinus (6 : ℝ) (1 / 40) d 0 lam + 64 * pdsXMinus (6 : ℝ) (1 / 40) d 1 lam := by
    rw [pdsSumMinus_def, hfilt, Fin.sum_univ_two]; simp; norm_num
  have hc1 : pdsC (6 : ℝ) (1 / 40) d 1 lam = 4 * Real.exp (-2) :=
    pdsC_pdsLambdaMax (by norm_num : (0 : ℝ) < 1 / 40) isImportanceVec_fin2_v2
      ⟨1, Nat.one_lt_two⟩
  have hx1 : pdsXMinus (6 : ℝ) (1 / 40) d 1 lam = 1 / 80 := by
    rw [pdsXMinus_def, hc1, psiLowerRoot_four_mul_exp_neg_two]; norm_num
  have hc0_eq : pdsC (6 : ℝ) (1 / 40) d 0 lam = (49 / 816 : ℝ) * Real.exp (-2) := by
    dsimp [lam]; rw [pdsC_def, pdsLambdaMax_def]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, two_rpow_six]
    dsimp [d]; norm_num; ring
  have hexp15_8 : (196 / 51 : ℝ) < Real.exp (15 / 8) := by
    have hadd : (13 / 8 : ℝ) ≤ Real.exp (5 / 8) := by linarith [Real.add_one_le_exp (5 / 8 : ℝ)]
    have hpow : (13 / 8 : ℝ) ^ 3 ≤ Real.exp (15 / 8) := by
      calc (13 / 8 : ℝ) ^ 3
          ≤ (Real.exp (5 / 8)) ^ 3 := pow_le_pow_left₀ (by norm_num) hadd 3
        _ = Real.exp (((3 : ℕ) : ℝ) * (5 / 8)) := (Real.exp_nat_mul (5 / 8) 3).symm
        _ = Real.exp (15 / 8) := by norm_num
    linarith [show (196 / 51 : ℝ) < (13 / 8 : ℝ) ^ 3 by norm_num]
  have hc0_lt : pdsC (6 : ℝ) (1 / 40) d 0 lam < psi (1 / 8 : ℝ) := by
    rw [hc0_eq, psi_def]
    have hmul : (196 / 51 : ℝ) * ((1 / 64 : ℝ) * Real.exp (-2)) <
        Real.exp (15 / 8) * ((1 / 64 : ℝ) * Real.exp (-2)) :=
      mul_lt_mul_of_pos_right hexp15_8 (mul_pos (by norm_num) (Real.exp_pos (-2)))
    have hL : (196 / 51 : ℝ) * ((1 / 64 : ℝ) * Real.exp (-2)) =
        (49 / 816 : ℝ) * Real.exp (-2) := by ring
    have hR : Real.exp (15 / 8) * ((1 / 64 : ℝ) * Real.exp (-2)) =
        (1 / 8 : ℝ) ^ 2 * Real.exp (-(1 / 8)) := by
      calc Real.exp (15 / 8) * ((1 / 64 : ℝ) * Real.exp (-2))
          = (1 / 64 : ℝ) * (Real.exp (15 / 8) * Real.exp (-2)) := by ring
        _ = (1 / 64 : ℝ) * Real.exp (15 / 8 + -2) := by rw [Real.exp_add]
        _ = (1 / 8 : ℝ) ^ 2 * Real.exp (-(1 / 8)) := by norm_num
    linarith
  have hc0_pos : 0 < pdsC (6 : ℝ) (1 / 40) d 0 lam := by rw [hc0_eq]; positivity
  have hc0_le : pdsC (6 : ℝ) (1 / 40) d 0 lam ≤ 4 * Real.exp (-2) := by
    rw [hc0_eq]; nlinarith [Real.exp_pos (-2)]
  have hr0_lt : psiLowerRoot (pdsC (6 : ℝ) (1 / 40) d 0 lam) < 1 / 8 := by
    have hlt := strictMonoOn_psiLowerRoot
      ⟨hc0_pos.le, hc0_le⟩ ⟨psi_nonneg _, psi_le_four_mul_exp_neg_two (by norm_num)⟩ hc0_lt
    rwa [psi_def, psiLowerRoot_psi_of_le_two (by norm_num) (by norm_num)] at hlt
  have hx0_gt : (1 / 5 : ℝ) < pdsXMinus (6 : ℝ) (1 / 40) d 0 lam := by
    rw [pdsXMinus_def]
    have hdiv : (1 / 40 : ℝ) / (1 / 8 : ℝ) <
        (1 / 40 : ℝ) / psiLowerRoot (pdsC (6 : ℝ) (1 / 40) d 0 lam) :=
      div_lt_div_of_pos_left (by norm_num) (psiLowerRoot_pos hc0_pos hc0_le) hr0_lt
    linarith
  rw [hsum_eq, hx1] at hupp; linarith

/-- Explicit feasible witness $\vec{w} = (37/125, 11/1000) \in \mathcal{S}_2$ strictly beating
$(1, 0)$ at $R = 6$, $\theta = 1/40$, $\vec{d} = (51/100, 49/100)$ (`main.tex:1034`). -/
theorem pdsTransformedObj_single_lt_witness_fin2_v2 :
    let d : Fin 2 → ℝ := ![(51 / 100 : ℝ), 49 / 100]
    let w : Fin 2 → ℝ := ![(37 / 125 : ℝ), 11 / 1000]
    w ∈ pdsTransformedSimplex 6 2 ∧
      pdsTransformedObj (1 / 40) d (Pi.single 0 1) < pdsTransformedObj (1 / 40) d w := by
  intro d w
  have hw_mem : w ∈ pdsTransformedSimplex 6 2 := by
    rw [mem_pdsTransformedSimplex_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [w]⟩
    rw [Fin.sum_univ_two]; simp [w]; norm_num
  have hsingle_eq : pdsTransformedObj (1 / 40) d (Pi.single 0 1) =
      (51 / 100 : ℝ) * Real.exp (-(1 / 40)) := by
    rw [pdsTransformedObj_def, Fin.sum_univ_two]; simp [d, pdsLayerGain_of_pos zero_lt_one]; ring
  have hw_eq : pdsTransformedObj (1 / 40) d w =
      (51 / 100 : ℝ) * Real.exp (-25 / 296) + (49 / 100 : ℝ) * Real.exp (-25 / 11) := by
    rw [pdsTransformedObj_def, Fin.sum_univ_two]
    simp only [d, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pdsLayerGain_of_pos (by norm_num), pdsLayerGain_of_pos (by norm_num)]; norm_num; ring
  have h1 : Real.exp (-(1 / 40 : ℝ)) ≤ 40 / 41 := by
    have hadd : (40 / 41 : ℝ)⁻¹ ≤ Real.exp (1 / 40) := by
      linarith [Real.add_one_le_exp (1 / 40 : ℝ)]
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) hadd
  have h2 : (271 / 296 : ℝ) ≤ Real.exp (-25 / 296) := by
    linarith [Real.add_one_le_exp (-25 / 296 : ℝ)]
  have h3 : (1 / 15 : ℝ) < Real.exp (-25 / 11) := by
    have hhalf_neg : (2 : ℝ)⁻¹ ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hhalf : Real.exp (1 / 2) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-1 / 2) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) hhalf_neg
    have h5_2 : Real.exp (5 / 2) < 15 := by
      have h1_lt := Real.exp_one_lt_d9
      rw [show (5 / 2 : ℝ) = (1 + 1) + 1 / 2 by norm_num, Real.exp_add, Real.exp_add]
      have hsq : Real.exp 1 * Real.exp 1 < (2.7182818286 : ℝ) * 2.7182818286 :=
        mul_self_lt_mul_self (Real.exp_pos 1).le h1_lt
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h25_11 : Real.exp (25 / 11) < 15 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) h5_2
    rw [show (-25 / 11 : ℝ) = -(25 / 11) by norm_num, Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr h25_11
  refine ⟨hw_mem, ?_⟩; rw [hsingle_eq, hw_eq]; linarith

/-- Complete v2 Algorithm 3 suboptimality counterexample (`main.tex:466, 1034, 1216`): on
$K = 2$, $R = 6$, $\theta = 1/40$, $\vec{d} = (51/100, 49/100)$, $2 \notin \mathcal{L}_p$ and
Algorithm 3 returns $(1, 0)$, which is strictly suboptimal compared to Algorithm 2 whose global
optimum lies on the secondary Lambert branch $W_{-1}$. -/
theorem pdsLocalAlgOutput_suboptimal_fin2_v2 :
    let d : Fin 2 → ℝ := ![(51 / 100 : ℝ), 49 / 100]
    IsNormalizedImportanceVec d ∧
      (⟨1, Nat.one_lt_two⟩ : Fin 2) ∉ pdsLocalIndexSet (6 : ℝ) (1 / 40) d ∧
      pdsLocalAlgOutput (6 : ℝ) (1 / 40) d = Pi.single 0 1 ∧
      pdsTransformedObj (1 / 40) d (pdsLocalAlgOutput (6 : ℝ) (1 / 40) d) <
        pdsTransformedObj (1 / 40) d (pdsGlobalAlgOutput (6 : ℝ) (1 / 40) d) ∧
      ∃ lam ∈ Icc (pdsLambdaMin (1 / 40) d) (pdsLambdaMax 6 (1 / 40) d ⟨1, Nat.one_lt_two⟩),
        pdsGlobalAlgOutput (6 : ℝ) (1 / 40) d =
          pdsCandPlus (6 : ℝ) (1 / 40) d ⟨1, Nat.one_lt_two⟩ lam := by
  intro d
  have hloc_eq : pdsLocalAlgOutput (6 : ℝ) (1 / 40) d = Pi.single 0 1 := by
    rw [pdsLocalAlgOutput, dite_eq_left_of_eq_true (eq_true Nat.zero_lt_two),
      dite_eq_left_of_eq_true (eq_true Nat.one_lt_two), ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr one_forty_le_pdsSingleLayerThreshold_fin2_v2)]
    dsimp only
    split_ifs with hL
    · set c := (pdsLocalIndexSet (6 : ℝ) (1 / 40) d).exists_max_image
        (fun ℓ ↦ pdsTransformedObj (1 / 40) d (pdsLocalCand (6 : ℝ) (1 / 40) d ℓ)) hL
      have hc_mem : c.choose ∈ pdsLocalIndexSet (6 : ℝ) (1 / 40) d := c.choose_spec.1
      have hc0 : c.choose = 0 := by
        by_contra hne
        have hc1 : c.choose = ⟨1, Nat.one_lt_two⟩ := Fin.ext
          (Nat.le_antisymm (Nat.le_of_lt_succ c.choose.isLt)
            (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)))
        exact one_not_mem_pdsLocalIndexSet_fin2_v2 (hc1 ▸ hc_mem)
      rw [hc0]; simp [pdsLocalCand]
    · rfl
  obtain ⟨hw_mem, hw_gt⟩ := pdsTransformedObj_single_lt_witness_fin2_v2
  have hxOpt := isOptPDSTransformed_pdsGlobalAlgOutput Nat.zero_lt_two
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1 / 40) isImportanceVec_fin2_v2
  have hobj_lt : pdsTransformedObj (1 / 40) d (pdsLocalAlgOutput (6 : ℝ) (1 / 40) d) <
      pdsTransformedObj (1 / 40) d (pdsGlobalAlgOutput (6 : ℝ) (1 / 40) d) := by
    rw [hloc_eq]; exact lt_of_lt_of_le hw_gt (hxOpt.2 hw_mem)
  refine ⟨isNormalizedImportanceVec_fin2_v2, one_not_mem_pdsLocalIndexSet_fin2_v2, hloc_eq,
    hobj_lt, ?_⟩
  set xStar := pdsGlobalAlgOutput (6 : ℝ) (1 / 40) d
  obtain ⟨hcut_le, hxStar_cand⟩ := hxOpt.mem_pdsGlobalCandSet Nat.zero_lt_two
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1 / 40) isImportanceVec_fin2_v2
  have hcut_eq : pdsActiveCutoff Nat.zero_lt_two xStar = ⟨1, Nat.one_lt_two⟩ := by
    by_contra hne
    have hlt := (pdsActiveCutoff Nat.zero_lt_two xStar).isLt
    have hne1 : (pdsActiveCutoff Nat.zero_lt_two xStar).1 ≠ 1 := fun h ↦ hne (Fin.ext h)
    have hcut0 : pdsActiveCutoff Nat.zero_lt_two xStar = 0 := Fin.ext (by omega)
    have hx_single : xStar = Pi.single 0 1 := by
      rw [hcut0, pdsGlobalCandSet_def] at hxStar_cand; simpa using hxStar_cand
    rw [hloc_eq, hx_single] at hobj_lt; exact absurd hobj_lt (lt_irrefl _)
  rw [hcut_eq] at hcut_le hxStar_cand; rw [pdsGlobalCandSet_def] at hxStar_cand
  simp only [show (⟨1, Nat.one_lt_two⟩ : Fin 2).1 ≠ 0 by decide, ↓reduceIte] at hxStar_cand
  rcases hxStar_cand with ⟨lam, ⟨_, hupp, hlow, _⟩, hx_eq⟩ | ⟨lam, ⟨hlam, _, _⟩, hx_eq⟩
  · exact absurd ((mem_pdsLocalIndexSet_iff (6 : ℝ) (1 / 40) d ⟨1, Nat.one_lt_two⟩).mpr
      ⟨hcut_le, hupp, hlow⟩) one_not_mem_pdsLocalIndexSet_fin2_v2
  · exact ⟨lam, hlam, hx_eq.symm⟩

end Algorithm2Suboptimality

end Papers.arxiv_2602_24225
