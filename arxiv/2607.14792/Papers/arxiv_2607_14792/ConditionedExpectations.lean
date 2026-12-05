module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.Decomposition

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Leaf-Size Probabilities and Conditioned Tree Expectation Bridges

Formalizes Corollary 2.8 and the exact conditional expectation and degree-event
identities used in Sections 3 and 4 of `arXiv:2607.14792v1`.

## Main declarations

- `Papers.arxiv_2607_14792.bgwSizeLeavesEvent_prob_eq_pi`,
  `Papers.arxiv_2607_14792.bgwSizeLeavesEvent_prob_eq`,
  `Papers.arxiv_2607_14792.bgwSizeLeavesEvent_pos_of_pos_binary`,
  `Papers.arxiv_2607_14792.eventually_bgwSizeLeavesEvent_pos`,
  `Papers.arxiv_2607_14792.eventually_condBGWMeasure_isProbabilityMeasure`: exact leaf-size
  probability and eventual non-degeneracy.
- `Papers.arxiv_2607_14792.condBGWMeasure_integral_descFactorial_treePhi`,
  `Papers.arxiv_2607_14792.condBGWMeasure_integral_treePhi`,
  `Papers.arxiv_2607_14792.condBGWMeasure_integral_treePhi_sq`,
  `Papers.arxiv_2607_14792.condBGWMeasure_treePhi_eq_and_treeDegMax_le_eq`,
  `Papers.arxiv_2607_14792.condBGWMeasure_treeDegMax_le_eq`: exact conditional formulas for
  Sections 3 and 4.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Corollary 2.8 and Sections 3–4 (`\eqref{espcond}`,
  `\eqref{eqdegmaxR}`, `\eqref{eqdegRm}`,
  `\eqref{espcarré}`, `\eqref{eqesp_r}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Leaf-size probability (Corollary 2.8) and eventual positivity -/

section LeafSizeProbability

private lemma measureReal_bgwSizeLeavesEvent_eq_pi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (bgwMeasure μ).real (bgwSizeLeavesEvent n k) =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
          {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1} := by
  have : IsFiniteMeasure (nonnegStepLaw μ) := isFiniteMeasure_nonnegStepLaw μ
  have h1 := integral_indicator_bgwSizeLeavesEvent_eq_pi μ n k (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun _ _ _ _ _ _ ↦ rfl)
  rw [integral_indicator_const (1 : ℝ) (measurableSet_bgwSizeLeavesEvent n k),
    smul_eq_mul, mul_one] at h1
  have h2 := classiquedecomposition_pi μ hn k (fun _ : Fin (n - k) → ℕ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [integral_indicator_const (1 : ℝ) (finite_nat_sum_eq _ _).countable.measurableSet,
    smul_eq_mul, mul_one] at h2
  exact h1.trans h2

/-- **Corollary 2.8 on canonical product walks**:
$\mathbb{P}(T \in \mathbb{T}_n^k) = \frac{1}{n} \mathbb{P}(B_n = k) \mathbb{P}(W'_{n - k} = k - 1)$
with $B_n \sim \mathrm{Bin}(n, \mu(\{0\}))$ and $W'$ driven by i.i.d. `nonnegStepLaw μ` steps. -/
theorem bgwSizeLeavesEvent_prob_eq_pi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (bgwMeasure μ).real (bgwSizeLeavesEvent n k) =
      (1 / (n : ℝ)) *
        (ProbabilityTheory.binomial n ⟨μ.real {0}, measureReal_nonneg, by simp⟩).real {k} *
        (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
          {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1} := by
  rw [measureReal_bgwSizeLeavesEvent_eq_pi μ hn k, binomial_real_singleton]; ring

/-- **Corollary 2.8** for arbitrary `Bin(n, μ({0}))` and i.i.d.
`nonnegStepLaw μ` increment realizations `(Y_j)_{j < n - k}`. -/
theorem bgwSizeLeavesEvent_prob_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {ΩB Ω' : Type*} [MeasurableSpace ΩB] [MeasurableSpace Ω']
    {PB : Measure ΩB} {P' : Measure Ω'}
    {B : ΩB → ℕ} {Y : Fin (n - k) → Ω' → ℕ}
    (hB_law : HasLaw B
      (ProbabilityTheory.binomial n ⟨μ.real {0}, measureReal_nonneg, by simp⟩) PB)
    (hY_indep : iIndepFun Y P') (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, HasLaw (Y j) (nonnegStepLaw μ) P') :
    (bgwMeasure μ).real (bgwSizeLeavesEvent n k) =
      (1 / (n : ℝ)) * PB.real {ωB | B ωB = k} *
        P'.real {ω' | ∑ j : Fin (n - k), (Y j ω' : ℤ) = (k : ℤ) - 1} := by
  have : IsProbabilityMeasure (nonnegStepLaw μ) := isProbabilityMeasure_nonnegStepLaw μ h0
  rw [bgwSizeLeavesEvent_prob_eq_pi μ hn k]
  have hB : PB.real {ωB | B ωB = k} =
      (ProbabilityTheory.binomial n ⟨μ.real {0}, measureReal_nonneg, by simp⟩).real {k} := by
    change PB.real (B ⁻¹' {k}) = _
    rw [← hB_law.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hB_law.aemeasurable (measurableSet_singleton k)]
  have hpi : P'.map (fun ω' j ↦ Y j ω') = Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ := by
    rw [hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_meas j).aemeasurable)]
    congr 1; funext j; exact (hY_law j).map_eq
  have hY_ev : P'.real {ω' | ∑ j : Fin (n - k), (Y j ω' : ℤ) = (k : ℤ) - 1} =
      (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
        {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1} := by
    rw [← hpi, Measure.real, Measure.real,
      Measure.map_apply (measurable_pi_iff.mpr hY_meas)
        (finite_nat_sum_eq _ _).countable.measurableSet]; rfl
  rw [hB, hY_ev]

/-- Explicit binary-and-unary Łukasiewicz witness showing $\mathbb{P}(T \in \mathbb{T}_n^k) > 0$
whenever $1 \le k$, $2 k \le n$, and $\mu(\{0\}), \mu(\{1\}), \mu(\{2\}) > 0$. -/
theorem bgwSizeLeavesEvent_pos_of_pos_binary (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h0 : 0 < μ.real {0}) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) :
    0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k) := by
  classical
  let x₀ : Fin n → ℤ := fun i ↦ if i.1 < k - 1 then 1 else if i.1 < n - k then 0 else -1
  have hx₀_ge : ∀ i : Fin n, -1 ≤ x₀ i := fun i ↦ by dsimp [x₀]; split_ifs <;> omega
  have hx₀_prefix : ∀ j : Fin (n + 1),
      partialSumWalk x₀ j =
        if j.1 ≤ k - 1 then (j.1 : ℤ)
        else if j.1 ≤ n - k then ((k - 1 : ℕ) : ℤ)
        else ((n - j.1 : ℕ) : ℤ) - 1 := by
    intro j; induction j using Fin.inductionOn with
    | zero => rw [partialSumWalk_zero]; simp
    | succ i ih =>
      have hi : i.1 < n := i.isLt
      simp only [Fin.val_castSucc] at ih; rw [partialSumWalk_succ, ih]; simp only [x₀, Fin.val_succ]
      split_ifs <;> omega
  have hx₀_walk : IsLukasiewiczWalkPath (partialSumWalk x₀) := by
    rw [isLukasiewiczWalkPath_iff]
    refine ⟨partialSumWalk_zero x₀, ?_, ?_, fun i ↦ by rw [partialSumWalk_sub]; exact hx₀_ge i⟩
    · rw [hx₀_prefix (Fin.last n)]; simp only [Fin.val_last]; split_ifs <;> omega
    · intro i; rw [hx₀_prefix i.castSucc]; simp only [Fin.val_castSucc]; split_ifs <;> omega
  have hx₀_leaf : #{i : Fin n | x₀ i = -1} = k := by
    rw [(Finset.card_fin k).symm]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ (⟨i.1 - (n - k), by omega⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j _ ↦ ⟨⟨n - k + j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at hi₁ hi₂
      split_ifs at hi₁ hi₂; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀]
      have hj := j.isLt; split_ifs <;> omega
  let V := (treeStepsEquiv n).symm ⟨x₀, hx₀_walk⟩
  have hVx : (treeStepsEquiv n V).1 = x₀ :=
    congrArg Subtype.val ((treeStepsEquiv n).apply_symm_apply ⟨x₀, hx₀_walk⟩)
  have hV_mem : V.1 ∈ treesOfSizeLeaves n k := by
    rw [mem_treesOfSizeLeaves_iff]
    refine ⟨V.2.1, V.2.2, ?_⟩
    rw [← treeDegreeCount_apply 0 V.1, treeDegreeCount_zero_eq_card_neg_one_steps n V,
      hVx, hx₀_leaf]
  have hpos_V : 0 < (bgwMeasure μ).real {ω : BGWSpace | bgwTree ω = (V.1 : Set (List ℕ))} := by
    rw [bgwMeasure_real_aliveSet_eq_gwTreeWeight μ V.2.1, gwTreeWeight_eq_prod_stepLaw μ V, hVx]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [stepLaw_real_singleton, ite_eq_left (hx₀_ge i)]; dsimp [x₀]; split_ifs <;> simp [h0, h1, h2]
  exact lt_of_lt_of_le hpos_V (measureReal_mono
    (fun _ hω ↦ mem_bgwSizeLeavesEvent_iff.mpr ⟨V.1, hV_mem, hω⟩)
    (measure_ne_top (bgwMeasure μ) _))

/-- Under `SublinearLeafRegime μ k` and `HasPosBinaryOffspring μ`,
`0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n (k n))` holds for all sufficiently large $n$. -/
theorem eventually_bgwSizeLeavesEvent_pos {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (hbin : HasPosBinaryOffspring μ) :
    ∀ᶠ n in atTop, 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n (k n)) := by
  have := hreg.isProb
  filter_upwards [hreg.eventually_one_le_k, hreg.eventually_two_mul_k_le_n] with n hk1 hk2
  exact bgwSizeLeavesEvent_pos_of_pos_binary μ hk1 hk2 hreg.zero_pos hreg.one_pos
    (hasPosBinaryOffspring_iff μ |>.mp hbin)

/-- Under `SublinearLeafRegime μ k` and `HasPosBinaryOffspring μ`, `condBGWMeasure μ n (k n)` is
eventually a probability measure. -/
theorem eventually_condBGWMeasure_isProbabilityMeasure {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (hbin : HasPosBinaryOffspring μ) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (condBGWMeasure μ n (k n)) := by
  have := hreg.isProb
  filter_upwards [eventually_bgwSizeLeavesEvent_pos hreg hbin] with n hpos
  rw [condBGWMeasure_def]
  exact cond_isProbabilityMeasure fun h0 ↦ by simp [Measure.real, h0] at hpos

end LeafSizeProbability

/-! ### 2. Conditional expectation and degree-event bridges -/

section ConditionalExpectationBridges

/-- Conditioning identity for `condBGWMeasure μ n k` on measurable events. -/
theorem condBGWMeasure_real_eq (μ : Measure ℕ) (n k : ℕ) (A : Set BGWSpace) :
    (condBGWMeasure μ n k).real A =
      (bgwMeasure μ).real (bgwSizeLeavesEvent n k ∩ A) /
        (bgwMeasure μ).real (bgwSizeLeavesEvent n k) := by
  rw [condBGWMeasure_def, Measure.real, cond_apply (measurableSet_bgwSizeLeavesEvent n k),
    ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real, inv_mul_eq_div]

/-- Conditioning identity for Bochner integrals under `condBGWMeasure μ n k`. -/
theorem condBGWMeasure_integral_eq (μ : Measure ℕ) (n k : ℕ) (g : BGWSpace → ℝ) :
    ∫ ω, g ω ∂(condBGWMeasure μ n k) =
      (∫ ω, (bgwSizeLeavesEvent n k).indicator g ω ∂(bgwMeasure μ)) /
        (bgwMeasure μ).real (bgwSizeLeavesEvent n k) := by
  rw [condBGWMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator (measurableSet_bgwSizeLeavesEvent n k),
    ENNReal.toReal_inv, Measure.real, smul_eq_mul, inv_mul_eq_div]

private lemma descFactorial_card_filter_eq_sum_emb {m r : ℕ} (y : Fin m → ℕ) (d : ℕ) :
    ((#{j : Fin m | y j = d}).descFactorial r : ℝ) =
      ∑ φ : Fin r ↪ Fin m, ∏ t : Fin r, if y (φ t) = d then (1 : ℝ) else 0 := by
  classical
  let s : Finset (Fin m) := {j : Fin m | y j = d}
  have hterm : ∀ φ : Fin r ↪ Fin m,
      (∏ t : Fin r, if y (φ t) = d then (1 : ℝ) else 0) =
        if ∀ t : Fin r, φ t ∈ s then (1 : ℝ) else 0 := fun φ ↦ by
    by_cases h : ∀ t : Fin r, φ t ∈ s
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun t _ ↦ ite_eq_left (Finset.mem_filter.mp (h t)).2
    · rw [ite_eq_right h]; push Not at h; obtain ⟨t₀, ht₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ t₀)
        (ite_eq_right fun heq ↦ ht₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
  have hcard : (#{φ : Fin r ↪ Fin m | ∀ t : Fin r, φ t ∈ s} : ℕ) =
      (Finset.univ : Finset (Fin r ↪ s)).card := by
    refine Finset.card_bij
      (fun (φ : Fin r ↪ Fin m) (hφ : φ ∈ Finset.filter _ Finset.univ) ↦
        (⟨fun t ↦ ⟨φ t, (Finset.mem_filter.mp hφ).2 t⟩,
          fun a b h ↦ φ.injective (congrArg Subtype.val h)⟩ : Fin r ↪ s))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Function.Embedding.ext fun t ↦
        congrArg Subtype.val (Function.Embedding.ext_iff.mp h t))
      (fun ψ _ ↦ ⟨⟨fun t ↦ (ψ t).1, fun a b h ↦ ψ.injective (Subtype.ext h)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (ψ t).2⟩,
        Function.Embedding.ext fun _ ↦ Subtype.ext rfl⟩)
  rw [hcard, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

private lemma card_step_eq_card_nonLeafTuple {n k : ℕ} (x : Fin n → ℤ)
    (hx_ge : ∀ i : Fin n, -1 ≤ x i) (hx_card : #{i : Fin n | x i = -1} = k) (d : ℕ) :
    #{i : Fin n | x i = (d : ℤ)} = #{j : Fin (n - k) | nonLeafTuple k x j = d} := by
  let I : Finset (Fin n) := {i : Fin n | x i = -1}
  have hc : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hx_card]
  let e := Iᶜ.orderIsoOfFin hc
  have hins := insertAtSubset_nonLeafTuple x hx_ge hx_card
  symm; refine Finset.card_bij (fun j _ ↦ (e j).1)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hins, insertAtSubset_apply_orderIsoOfFin I hx_card (-1) _ j, hj]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hnot : i ∉ I := by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    let j := e.symm ⟨i, Finset.mem_compl.mpr hnot⟩
    refine ⟨j, ?_, congrArg Subtype.val (e.apply_symm_apply _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hval : x (e j).1 = (d : ℤ) := by
      rw [congrArg Subtype.val (e.apply_symm_apply _)]; exact hi
    rw [← hins, insertAtSubset_apply_orderIsoOfFin I hx_card (-1) _ j] at hval; omega

private lemma treeSteps_nonLeafTuple_props {n k : ℕ} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hnV : V.card = n)
    (hleaf : #{u ∈ V | treeOffspringCount V u = 0} = k)
    {ω : BGWSpace} (htree : bgwTree ω = (V : Set (List ℕ))) (d : ℕ) :
    treePhi (d + 1) ω =
      #{j : Fin (n - k) | nonLeafTuple k (treeStepsEquiv n ⟨V, hV, hnV⟩).1 j = d} ∧
    (treeDegMax ω ≤ d + 1 ↔
      ∀ j : Fin (n - k), nonLeafTuple k (treeStepsEquiv n ⟨V, hV, hnV⟩).1 j ≤ d) := by
  have hx_ge : ∀ i : Fin n, -1 ≤ (treeStepsEquiv n ⟨V, hV, hnV⟩).1 i := fun i ↦ by
    have h := (treeStepsEquiv n ⟨V, hV, hnV⟩).2.2.2.2 i; rwa [partialSumWalk_sub] at h
  have hx_card : #{i : Fin n | (treeStepsEquiv n ⟨V, hV, hnV⟩).1 i = -1} = k := by
    rw [← treeDegreeCount_zero_eq_card_neg_one_steps n ⟨V, hV, hnV⟩,
      treeDegreeCount_apply 0 V, hleaf]
  refine ⟨?_, ?_⟩
  · rw [treePhi_eq_of_aliveSet (d + 1) hV htree, ← treeDegreeCount_apply (d + 1) V,
      treeDegreeCount_succ_eq_card_steps n d ⟨V, hV, hnV⟩]
    exact card_step_eq_card_nonLeafTuple _ hx_ge hx_card d
  · rw [treeDegMax_eq_of_aliveSet hV htree, ← treeMaxOutdegree_apply V,
      treeMaxOutdegree_le_iff_steps_le n (d + 1) ⟨V, hV, hnV⟩]
    set x := (treeStepsEquiv n ⟨V, hV, hnV⟩).1
    let I : Finset (Fin n) := {i : Fin n | x i = -1}
    have hc : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hx_card]
    let e := Iᶜ.orderIsoOfFin hc
    have hins := insertAtSubset_nonLeafTuple x hx_ge hx_card
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h (e j).1
      rw [← hins, insertAtSubset_apply_orderIsoOfFin I hx_card (-1) _ j] at hi; omega
    · by_cases hiI : i ∈ I
      · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI; omega
      · rw [← hins, insertAtSubset_apply_notMem I hx_card (-1) _ hiI hc]
        have hj := h ((Iᶜ.orderIsoOfFin hc).symm ⟨i, Finset.mem_compl.mpr hiI⟩)
        omega

/-- **Falling-factorial degree expectation on `{T ∈ 𝕋_n^k}`**: exact binomial and random-walk
formula for $\mathbb{E}[\phi_{d+1}(T)^{\underline{r}} \mathbf{1}_{T \in \mathbb{T}_n^k}]$. -/
theorem integral_descFactorial_treePhi_indicator_bgwSizeLeavesEvent
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (k d r : ℕ) :
    ∫ ω, (bgwSizeLeavesEvent n k).indicator
        (fun ω' ↦ ((treePhi (d + 1) ω').descFactorial r : ℝ)) ω ∂(bgwMeasure μ) =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ((n - k).descFactorial r : ℝ) * ((nonnegStepLaw μ).real {d}) ^ r *
        (Measure.pi fun _ : Fin (n - k - r) ↦ nonnegStepLaw μ).real
          {z : Fin (n - k - r) → ℕ |
            ∑ j : Fin (n - k - r), (z j : ℤ) = (k : ℤ) - (r : ℤ) * (d : ℤ) - 1} := by
  classical
  have : IsFiniteMeasure (nonnegStepLaw μ) := isFiniteMeasure_nonnegStepLaw μ
  let f : (Fin (n - k) → ℕ) → ℝ := fun y ↦ ((#{j : Fin (n - k) | y j = d}).descFactorial r : ℝ)
  have h1 := integral_indicator_bgwSizeLeavesEvent_eq_pi μ n k
    (fun ω' ↦ ((treePhi (d + 1) ω').descFactorial r : ℝ)) (fun x ↦ f (nonLeafTuple k x))
    (fun V hV hnV hleaf ω htree ↦ by
      dsimp only [f]; rw [(treeSteps_nonLeafTuple_props hV hnV hleaf htree d).1])
  rw [h1, classiquedecomposition_pi μ hn k f
    (fun s y ↦ by dsimp only [f]; rw [card_cyclicShiftNat s y d])]
  let SY : Set (Fin (n - k) → ℕ) := {y | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}
  have hSY_fin : SY.Finite := finite_nat_sum_eq (n - k) ((k : ℤ) - 1)
  let SZ : Set (Fin (n - k - r) → ℕ) :=
    {z | ∑ j : Fin (n - k - r), (z j : ℤ) = (k : ℤ) - (r : ℤ) * (d : ℤ) - 1}
  have hSZ_fin : SZ.Finite := finite_nat_sum_eq (n - k - r) ((k : ℤ) - (r : ℤ) * (d : ℤ) - 1)
  rw [integral_indicator_pi_of_finite (fun _ : Fin (n - k) ↦ nonnegStepLaw μ) hSY_fin f,
    measureReal_pi_of_finite (fun _ : Fin (n - k - r) ↦ nonnegStepLaw μ) hSZ_fin]
  have hsum_y :
      ∑ y ∈ hSY_fin.toFinset, (∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}) * f y =
        ((n - k).descFactorial r : ℝ) * ((nonnegStepLaw μ).real {d}) ^ r *
          ∑ z ∈ hSZ_fin.toFinset, ∏ j : Fin (n - k - r), (nonnegStepLaw μ).real {z j} := by
    have hexp :
        ∑ y ∈ hSY_fin.toFinset, (∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}) * f y =
          ∑ φ : Fin r ↪ Fin (n - k), ∑ y ∈ hSY_fin.toFinset,
            if ∀ t : Fin r, y (φ t) = d then
              ∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}
            else 0 := by
      simp_rw [f, descFactorial_card_filter_eq_sum_emb _ d, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hφ : ∀ t : Fin r, y (φ t) = d
      · rw [Finset.prod_eq_one (fun t _ ↦ ite_eq_left (hφ t)), mul_one, ite_eq_left hφ]
      · push Not at hφ; obtain ⟨t₀, ht₀⟩ := hφ
        rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀), mul_zero,
          ite_eq_right (fun h ↦ ht₀ (h t₀))]
    rw [hexp]
    have hinner : ∀ φ : Fin r ↪ Fin (n - k),
        (∑ y ∈ hSY_fin.toFinset,
          if ∀ t : Fin r, y (φ t) = d then ∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j} else 0) =
          ((nonnegStepLaw μ).real {d}) ^ r *
            ∑ z ∈ hSZ_fin.toFinset, ∏ j : Fin (n - k - r), (nonnegStepLaw μ).real {z j} := by
      intro φ; let I : Finset (Fin (n - k)) := Finset.univ.image φ
      have hI : I.card = r :=
        (Finset.card_image_of_injective _ φ.injective).trans (Finset.card_fin r)
      have hc : Iᶜ.card = n - k - r := by rw [Finset.card_compl, Fintype.card_fin, hI]
      rw [← Finset.sum_filter, Finset.mul_sum]; symm
      refine Finset.sum_bij (fun z _ ↦ insertAtSubset I hI d z) ?_ ?_ ?_ ?_
      · intro z hz; rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        have hz_sum : ∑ j : Fin (n - k - r), (z j : ℤ) = (k : ℤ) - (r : ℤ) * (d : ℤ) - 1 :=
          hSZ_fin.mem_toFinset.mp hz
        refine ⟨?_, fun t ↦ ?_⟩
        · change ∑ i : Fin (n - k), (↑(insertAtSubset (α := ℕ) I hI d z i) : ℤ) = (k : ℤ) - 1
          rw [sum_nat_insertAtSubset, hz_sum]; ring
        · exact insertAtSubset_apply_mem I hI d z (Finset.mem_image_of_mem φ (Finset.mem_univ t))
      · intro z₁ _ z₂ _ heq; ext j
        have h1 := congrFun heq ((Iᶜ.orderIsoOfFin hc j).1)
        rwa [insertAtSubset_apply_orderIsoOfFin, insertAtSubset_apply_orderIsoOfFin] at h1
      · intro y hy; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
        obtain ⟨hy_sum, hyφ⟩ := hy
        have hyI : ∀ i ∈ I, y i = d := fun i hi ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi; exact hyφ t
        let z : Fin (n - k - r) → ℕ :=
          fun j ↦ y ((Iᶜ.orderIsoOfFin hc j).1)
        have hz_eq : insertAtSubset I hI d z = y := insertAtSubset_eq_of_forall_mem I hI d y hyI
        have hz_mem : z ∈ hSZ_fin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          have hsum_z := sum_nat_insertAtSubset I hI d z; rw [hz_eq] at hsum_z
          change ∑ j : Fin (n - k - r), (z j : ℤ) = (k : ℤ) - (r : ℤ) * (d : ℤ) - 1
          have hy_sum' : ∑ i : Fin (n - k), (y i : ℤ) = (k : ℤ) - 1 := hy_sum; linarith
        exact ⟨z, hz_mem, hz_eq⟩
      · intro z _
        exact (prod_insertAtSubset I hI (fun a : ℕ ↦ (nonnegStepLaw μ).real {a}) d z).symm
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hsum_y]; ring

private lemma condBGWMeasure_div_prob (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k))
    {num a b : ℝ}
    (hnum : num =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        (a * b)) :
    num / (bgwMeasure μ).real (bgwSizeLeavesEvent n k) =
      a * (b / (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
        {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}) := by
  rw [hnum, measureReal_bgwSizeLeavesEvent_eq_pi μ hn k]
  have hpre_ne :
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) ≠ 0 := by
    intro h0; rw [measureReal_bgwSizeLeavesEvent_eq_pi μ hn k, h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  rw [mul_div_mul_left _ _ hpre_ne, mul_div_assoc]

/-- **Equation `\eqref{eqesp_r}`**: exact conditional $r$-th falling-factorial moment of
$\phi_{d+1}$ under `condBGWMeasure μ n k`. -/
theorem condBGWMeasure_integral_descFactorial_treePhi
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k)) (d r : ℕ) :
    ∫ ω, ((treePhi (d + 1) ω).descFactorial r : ℝ) ∂(condBGWMeasure μ n k) =
      ((n - k).descFactorial r : ℝ) * ((nonnegStepLaw μ).real {d}) ^ r *
        ((Measure.pi fun _ : Fin (n - k - r) ↦ nonnegStepLaw μ).real
          {z : Fin (n - k - r) → ℕ |
            ∑ j : Fin (n - k - r), (z j : ℤ) = (k : ℤ) - (r : ℤ) * (d : ℤ) - 1} /
         (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
          {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}) := by
  rw [condBGWMeasure_integral_eq]
  exact condBGWMeasure_div_prob μ hn hpos
    ((integral_descFactorial_treePhi_indicator_bgwSizeLeavesEvent μ hn k d r).trans (by ring))

/-- **Equation `\eqref{espcond}` (unconditioned)**: exact formula for
$\mathbb{E}[\phi_{d+1}(T) \mathbf{1}_{T \in \mathbb{T}_n^k}]$. -/
theorem integral_treePhi_indicator_bgwSizeLeavesEvent
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) :
    ∫ ω, (bgwSizeLeavesEvent n k).indicator (fun ω' ↦ (treePhi (d + 1) ω' : ℝ)) ω
        ∂(bgwMeasure μ) =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ((n - k : ℕ) : ℝ) * (nonnegStepLaw μ).real {d} *
        (Measure.pi fun _ : Fin (n - k - 1) ↦ nonnegStepLaw μ).real
          {z : Fin (n - k - 1) → ℕ |
            ∑ j : Fin (n - k - 1), (z j : ℤ) = (k : ℤ) - (d : ℤ) - 1} := by
  simpa only [Nat.descFactorial_one, pow_one, Nat.cast_one, one_mul] using
    integral_descFactorial_treePhi_indicator_bgwSizeLeavesEvent μ hn k d 1

/-- **Equation `\eqref{espcond}`**: exact conditional expectation
$\mathbb{E}[\phi_{d+1}(T_n^k)]$ under `condBGWMeasure μ n k`. -/
theorem condBGWMeasure_integral_treePhi
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k)) (d : ℕ) :
    ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n k) =
      ((n - k : ℕ) : ℝ) * (nonnegStepLaw μ).real {d} *
        ((Measure.pi fun _ : Fin (n - k - 1) ↦ nonnegStepLaw μ).real
          {z : Fin (n - k - 1) → ℕ |
            ∑ j : Fin (n - k - 1), (z j : ℤ) = (k : ℤ) - (d : ℤ) - 1} /
         (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
          {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}) := by
  simpa only [Nat.descFactorial_one, pow_one, Nat.cast_one, one_mul] using
    condBGWMeasure_integral_descFactorial_treePhi μ hn hpos d 1

private lemma integrable_indicator_nat_comp_treePhi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k d C : ℕ) (g : ℕ → ℕ) (hg : ∀ ω ∈ bgwSizeLeavesEvent n k, g (treePhi (d + 1) ω) ≤ C) :
    Integrable ((bgwSizeLeavesEvent n k).indicator (fun ω ↦ (g (treePhi (d + 1) ω) : ℝ)))
      (bgwMeasure μ) := by
  refine Integrable.mono'
    ((integrable_const (C : ℝ)).indicator (measurableSet_bgwSizeLeavesEvent n k))
    (((measurable_from_top (f := fun m : ℕ ↦ (g m : ℝ))).comp
      (measurable_treePhi (d + 1))).aestronglyMeasurable.indicator
      (measurableSet_bgwSizeLeavesEvent n k)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ bgwSizeLeavesEvent n k
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hg ω hω)
  · simp [hω]

/-- **Equation `\eqref{espcarré}`**: exact conditional second moment
$\mathbb{E}[\phi_{d+1}(T_n^k)^2]$ under `condBGWMeasure μ n k`. -/
theorem condBGWMeasure_integral_treePhi_sq
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k)) (d : ℕ) :
    ∫ ω, ((treePhi (d + 1) ω : ℝ) ^ 2) ∂(condBGWMeasure μ n k) =
      ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n k) +
        ((n - k).descFactorial 2 : ℝ) * ((nonnegStepLaw μ).real {d}) ^ 2 *
          ((Measure.pi fun _ : Fin (n - k - 2) ↦ nonnegStepLaw μ).real
            {z : Fin (n - k - 2) → ℕ |
              ∑ j : Fin (n - k - 2), (z j : ℤ) = (k : ℤ) - 2 * (d : ℤ) - 1} /
           (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
            {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}) := by
  have hdesc2 : ∀ m : ℕ, m.descFactorial 2 = m * (m - 1) := fun m ↦ by
    cases m with
    | zero => rfl
    | succ m => simp [Nat.descFactorial_succ, Nat.mul_comm]
  have hsq : ∀ m : ℕ, (m : ℝ) ^ 2 = (m : ℝ) + (m.descFactorial 2 : ℝ) := fun m ↦ by
    rw [hdesc2]; cases m with
    | zero => simp
    | succ m => push_cast; ring
  have hbound : ∀ ω ∈ bgwSizeLeavesEvent n k, treePhi (d + 1) ω ≤ n := by
    intro ω hω; obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
    obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
    rw [treePhi_eq_of_aliveSet (d + 1) hV htree, ← hnV]; exact Finset.card_filter_le _ _
  have hind : (bgwSizeLeavesEvent n k).indicator (fun ω' ↦ (treePhi (d + 1) ω' : ℝ) ^ 2) =
      (bgwSizeLeavesEvent n k).indicator (fun ω' ↦ (treePhi (d + 1) ω' : ℝ)) +
        (bgwSizeLeavesEvent n k).indicator
          (fun ω' ↦ ((treePhi (d + 1) ω').descFactorial 2 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ bgwSizeLeavesEvent n k <;> simp [hω, hsq]
  rw [condBGWMeasure_integral_eq, hind]
  simp_rw [Pi.add_apply]
  rw [integral_add
      (integrable_indicator_nat_comp_treePhi μ n k d n (fun m ↦ m) hbound)
      (integrable_indicator_nat_comp_treePhi μ n k d (n.descFactorial 2) (·.descFactorial 2)
        fun ω hω ↦ by
          rw [hdesc2, hdesc2]
          exact Nat.mul_le_mul (hbound ω hω) (Nat.sub_le_sub_right (hbound ω hω) 1)),
    add_div, ← condBGWMeasure_integral_eq, ← condBGWMeasure_integral_eq,
    condBGWMeasure_integral_descFactorial_treePhi μ hn hpos d 2]
  norm_num

/-- Total mass of `nonnegStepLaw μ` on `{0, ..., d - 1}`. -/
theorem nonnegStepLaw_real_Iio (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ) :
    (nonnegStepLaw μ).real (Set.Iio d) =
      (∑ j ∈ Finset.range d, μ.real {j + 1}) / (1 - μ.real {0}) := by
  have : IsFiniteMeasure (nonnegStepLaw μ) := isFiniteMeasure_nonnegStepLaw μ
  have hIio : Set.Iio d = ⋃ i ∈ Finset.range d, ({i} : Set ℕ) := by ext i; simp
  rw [hIio, Measure.real,
    measure_biUnion_finset (fun i _ j _ hij ↦ by simp [hij]) (fun _ _ ↦ measurableSet_singleton _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [← Measure.real_def, nonnegStepLaw_real_singleton]
  rw [Finset.sum_div]

private lemma nonnegStepLaw_real_singleton_eq_mul_truncStepLaw
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (d i : ℕ) :
    (if i < d then (nonnegStepLaw μ).real {i} else 0) =
      (nonnegStepLaw μ).real (Set.Iio d) * (truncStepLaw μ d).real {i} := by
  simp only [nonnegStepLaw_real_singleton, truncStepLaw_real_singleton, nonnegStepLaw_real_Iio]
  split_ifs with hi
  · by_cases hS : ∑ j ∈ Finset.range d, μ.real {j + 1} = 0
    · have hi0 : μ.real {i + 1} = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ measureReal_nonneg)).mp hS i
          (Finset.mem_range.mpr hi)
      simp [hS, hi0]
    · rw [div_mul_div_comm, mul_comm _ (∑ j ∈ Finset.range d, μ.real {j + 1}),
        mul_div_mul_left _ _ hS]
  · simp

/-- **Equation `\eqref{eqdegRm}` (unconditioned)**: exact probability of
$\{T \in \mathbb{T}_n^k, \phi_{d+1}(T) = m, \Delta^+(T) \le d + 1\}$. -/
theorem bgwSizeLeavesEvent_inter_treePhi_eq_and_treeDegMax_le_prob_eq
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (k d m : ℕ) :
    (bgwMeasure μ).real
        (bgwSizeLeavesEvent n k ∩ {ω | treePhi (d + 1) ω = m ∧ treeDegMax ω ≤ d + 1}) =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ((n - k).choose m : ℝ) * ((nonnegStepLaw μ).real {d}) ^ m *
        ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k - m) *
        (Measure.pi fun _ : Fin (n - k - m) ↦ truncStepLaw μ d).real
          {z : Fin (n - k - m) → ℕ |
            ∑ j : Fin (n - k - m), (z j : ℤ) = (k : ℤ) - (m : ℤ) * (d : ℤ) - 1} := by
  classical
  have : IsFiniteMeasure (nonnegStepLaw μ) := isFiniteMeasure_nonnegStepLaw μ
  have : IsFiniteMeasure (truncStepLaw μ d) := isFiniteMeasure_truncStepLaw μ d
  let A : Set BGWSpace := {ω | treePhi (d + 1) ω = m ∧ treeDegMax ω ≤ d + 1}
  have hmeasA : MeasurableSet A :=
    ((measurable_treePhi (d + 1)) (measurableSet_singleton m)).inter
      (measurable_treeDegMax measurableSet_Iic)
  let f : (Fin (n - k) → ℕ) → ℝ :=
    fun y ↦ if #{j : Fin (n - k) | y j = d} = m ∧ ∀ j : Fin (n - k), y j ≤ d then 1 else 0
  have hf_cyc : ∀ (s : Fin (n - k)) (y : Fin (n - k) → ℕ), f (cyclicShiftNat s y) = f y :=
    fun s y ↦ by
      dsimp only [f]; simp only [card_cyclicShiftNat s y d, forall_le_cyclicShiftNat s y d]
  have hinter_ind : (bgwMeasure μ).real (bgwSizeLeavesEvent n k ∩ A) =
      ∫ ω, (bgwSizeLeavesEvent n k).indicator (fun ω' ↦ if ω' ∈ A then (1 : ℝ) else 0) ω
        ∂(bgwMeasure μ) := by
    have heq : (bgwSizeLeavesEvent n k ∩ A).indicator (fun _ ↦ (1 : ℝ)) =
        (bgwSizeLeavesEvent n k).indicator (fun ω' ↦ if ω' ∈ A then (1 : ℝ) else 0) := by
      ext ω; by_cases h1 : ω ∈ bgwSizeLeavesEvent n k <;> by_cases h2 : ω ∈ A <;> simp [h1, h2]
    rw [← heq, integral_indicator_const (1 : ℝ)
      ((measurableSet_bgwSizeLeavesEvent n k).inter hmeasA), smul_eq_mul, mul_one]
  rw [hinter_ind, integral_indicator_bgwSizeLeavesEvent_eq_pi μ n k
    (fun ω' ↦ if ω' ∈ A then (1 : ℝ) else 0) (fun x ↦ f (nonLeafTuple k x))
    (fun V hV hnV hleaf ω htree ↦ by
      obtain ⟨hphi, hmax⟩ := treeSteps_nonLeafTuple_props hV hnV hleaf htree d
      simp only [A, Set.mem_ofPred_eq, f, hphi, hmax]),
    classiquedecomposition_pi μ hn k f hf_cyc]
  let SY : Set (Fin (n - k) → ℕ) := {y | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}
  have hSY_fin : SY.Finite := finite_nat_sum_eq (n - k) ((k : ℤ) - 1)
  let SZ : Set (Fin (n - k - m) → ℕ) :=
    {z | ∑ j : Fin (n - k - m), (z j : ℤ) = (k : ℤ) - (m : ℤ) * (d : ℤ) - 1}
  have hSZ_fin : SZ.Finite := finite_nat_sum_eq (n - k - m) ((k : ℤ) - (m : ℤ) * (d : ℤ) - 1)
  rw [integral_indicator_pi_of_finite (fun _ : Fin (n - k) ↦ nonnegStepLaw μ) hSY_fin f,
    measureReal_pi_of_finite (fun _ : Fin (n - k - m) ↦ truncStepLaw μ d) hSZ_fin]
  have hsum_y :
      ∑ y ∈ hSY_fin.toFinset, (∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}) * f y =
        ((n - k).choose m : ℝ) * ((nonnegStepLaw μ).real {d}) ^ m *
          ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k - m) *
          ∑ j ∈ hSZ_fin.toFinset, ∏ r : Fin (n - k - m), (truncStepLaw μ d).real {j r} := by
    let SubIdx := {I : Finset (Fin (n - k)) // I.card = m}
    let P := (Finset.univ : Finset SubIdx) ×ˢ
      {z ∈ hSZ_fin.toFinset | ∀ r : Fin (n - k - m), z r < d}
    have hsum_P :
        ∑ p ∈ P, ∏ j : Fin (n - k), (nonnegStepLaw μ).real {insertAtSubset p.1.1 p.1.2 d p.2 j} =
        ∑ y ∈ hSY_fin.toFinset.filter
            (fun y ↦ #{j : Fin (n - k) | y j = d} = m ∧ ∀ j : Fin (n - k), y j ≤ d),
          ∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j} := by
      refine Finset.sum_bij (fun p _ ↦ insertAtSubset p.1.1 p.1.2 d p.2) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        obtain ⟨_, hz⟩ := Finset.mem_product.mp hp
        have hlt := (Finset.mem_filter.mp hz).2
        have hz_sum : ∑ j : Fin (n - k - m), (p.2 j : ℤ) = (k : ℤ) - (m : ℤ) * (d : ℤ) - 1 :=
          hSZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hz).1
        refine ⟨?_, ?_, ?_⟩
        · change ∑ i : Fin (n - k), (↑(insertAtSubset (α := ℕ) p.1.1 p.1.2 d p.2 i) : ℤ) =
            (k : ℤ) - 1
          rw [sum_nat_insertAtSubset, hz_sum]; ring
        · rw [filter_eq_insertAtSubset p.1.1 p.1.2 d p.2 (fun j ↦ (hlt j).ne), p.1.2]
        · intro j
          by_cases hj : j ∈ p.1.1
          · rw [insertAtSubset_apply_mem _ _ _ _ hj]
          · obtain ⟨_, r, hr⟩ :=
              (insertAtSubset_mem_or_exists p.1.1 p.1.2 d p.2 j).resolve_left (fun h ↦ hj h.1)
            rw [hr]; exact (hlt r).le
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
        have hlt₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
        rcases p₁ with ⟨⟨I₁, hI₁⟩, z₁⟩; rcases p₂ with ⟨⟨I₂, hI₂⟩, z₂⟩
        have hIeq : I₁ = I₂ := by
          rw [← filter_eq_insertAtSubset I₁ hI₁ d z₁ (fun j ↦ (hlt₁ j).ne), heq,
            filter_eq_insertAtSubset I₂ hI₂ d z₂ (fun j ↦ (hlt₂ j).ne)]
        subst hIeq
        have hc1 : I₁ᶜ.card = n - k - m := by rw [Finset.card_compl, Fintype.card_fin, hI₁]
        refine Prod.ext rfl ?_; ext j
        have h1 := congrFun heq ((I₁ᶜ.orderIsoOfFin hc1 j).1)
        rwa [insertAtSubset_apply_orderIsoOfFin, insertAtSubset_apply_orderIsoOfFin] at h1
      · intro y hy; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
        obtain ⟨hy_sum, hcard, hle⟩ := hy
        let I : Finset (Fin (n - k)) := {j : Fin (n - k) | y j = d}
        have hcc : Iᶜ.card = n - k - m := by rw [Finset.card_compl, Fintype.card_fin, hcard]
        let z : Fin (n - k - m) → ℕ :=
          fun r ↦ y ((Iᶜ.orderIsoOfFin hcc r).1)
        have hz_lt : ∀ r : Fin (n - k - m), z r < d := fun r ↦ by
          have hnot : (Iᶜ.orderIsoOfFin hcc r).1 ∉ I :=
            Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hcc r).2
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact lt_of_le_of_ne (hle _) hnot
        have hz_eq : insertAtSubset I hcard d z = y :=
          insertAtSubset_eq_of_forall_mem I hcard d y (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        have hz_mem : z ∈ {z ∈ hSZ_fin.toFinset | ∀ r : Fin (n - k - m), z r < d} := by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]; refine ⟨?_, hz_lt⟩
          have hsum_z := sum_nat_insertAtSubset I hcard d z; rw [hz_eq] at hsum_z
          change ∑ r : Fin (n - k - m), (z r : ℤ) = (k : ℤ) - (m : ℤ) * (d : ℤ) - 1
          have hy_sum' : ∑ i : Fin (n - k), (y i : ℤ) = (k : ℤ) - 1 := hy_sum; linarith
        exact ⟨(⟨I, hcard⟩, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, hz_mem⟩, hz_eq⟩
      · intro _ _; rfl
    have hfilt_y :
        ∑ y ∈ hSY_fin.toFinset, (∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}) * f y =
          ∑ y ∈ hSY_fin.toFinset.filter
              (fun y ↦ #{j : Fin (n - k) | y j = d} = m ∧ ∀ j : Fin (n - k), y j ≤ d),
            ∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j} := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [f]; split_ifs <;> ring
    have hfilt_z :
        ∑ z ∈ hSZ_fin.toFinset.filter (fun z ↦ ∀ r : Fin (n - k - m), z r < d),
            ∏ r : Fin (n - k - m), (truncStepLaw μ d).real {z r} =
          ∑ z ∈ hSZ_fin.toFinset, ∏ r : Fin (n - k - m), (truncStepLaw μ d).real {z r} := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hz
      · rfl
      · push Not at hz; obtain ⟨r₀, hr₀⟩ := hz
        refine (Finset.prod_eq_zero (Finset.mem_univ r₀) ?_).symm
        simp [truncStepLaw_real_singleton, Nat.not_lt.mpr hr₀]
    rw [hfilt_y, ← hsum_P, Finset.sum_product]
    have hinner : ∀ I : SubIdx,
        (∑ z ∈ hSZ_fin.toFinset.filter (fun z ↦ ∀ r : Fin (n - k - m), z r < d),
          ∏ j : Fin (n - k), (nonnegStepLaw μ).real {insertAtSubset I.1 I.2 d z j}) =
        ((nonnegStepLaw μ).real {d}) ^ m *
          ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k - m) *
          ∑ z ∈ hSZ_fin.toFinset, ∏ r : Fin (n - k - m), (truncStepLaw μ d).real {z r} := by
      intro I; rw [← hfilt_z, Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hlt := (Finset.mem_filter.mp hz).2
      rw [prod_insertAtSubset I.1 I.2 (fun a : ℕ ↦ (nonnegStepLaw μ).real {a}) d z]
      have hprod : ∏ r : Fin (n - k - m), (nonnegStepLaw μ).real {z r} =
          ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k - m) *
            ∏ r : Fin (n - k - m), (truncStepLaw μ d).real {z r} := by
        have hterm : ∀ r ∈ (Finset.univ : Finset (Fin (n - k - m))),
            (nonnegStepLaw μ).real {z r} =
              (nonnegStepLaw μ).real (Set.Iio d) * (truncStepLaw μ d).real {z r} := fun r _ ↦ by
          have h := nonnegStepLaw_real_singleton_eq_mul_truncStepLaw μ d (z r)
          rwa [ite_eq_left (hlt r)] at h
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      rw [hprod]; ring
    have hcard_sub : (Finset.univ : Finset SubIdx).card = (n - k).choose m := by
      rw [Finset.card_univ, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun I : Finset (Fin (n - k)) ↦ I.card = m) =
          (Finset.univ : Finset (Fin (n - k))).powersetCard m := by
        ext I; simp [Finset.mem_powersetCard]
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun I _ ↦ hinner I), Finset.sum_const, hcard_sub, nsmul_eq_mul]
    simp only [mul_assoc]
  rw [hsum_y]; ring

/-- **Equation `\eqref{eqdegRm}`**: exact conditional probability
$\mathbb{P}(\phi_{d+1}(T_n^k) = m, \Delta^+(T_n^k) \le d + 1)$ under `condBGWMeasure μ n k`. -/
theorem condBGWMeasure_treePhi_eq_and_treeDegMax_le_eq
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k)) (d m : ℕ) :
    (condBGWMeasure μ n k).real {ω | treePhi (d + 1) ω = m ∧ treeDegMax ω ≤ d + 1} =
      ((n - k).choose m : ℝ) * ((nonnegStepLaw μ).real {d}) ^ m *
        ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k - m) *
        ((Measure.pi fun _ : Fin (n - k - m) ↦ truncStepLaw μ d).real
          {z : Fin (n - k - m) → ℕ |
            ∑ j : Fin (n - k - m), (z j : ℤ) = (k : ℤ) - (m : ℤ) * (d : ℤ) - 1} /
         (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
          {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}) := by
  rw [condBGWMeasure_real_eq]
  exact condBGWMeasure_div_prob μ hn hpos
    ((bgwSizeLeavesEvent_inter_treePhi_eq_and_treeDegMax_le_prob_eq μ hn k d m).trans (by ring))

/-- **Equation `\eqref{eqdegmaxR}` (unconditioned)**: exact probability of
$\{T \in \mathbb{T}_n^k, \Delta^+(T) \le d\}$. -/
theorem bgwSizeLeavesEvent_inter_treeDegMax_le_prob_eq
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) :
    (bgwMeasure μ).real (bgwSizeLeavesEvent n k ∩ {ω | treeDegMax ω ≤ d}) =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k) *
        (Measure.pi fun _ : Fin (n - k) ↦ truncStepLaw μ d).real
          {z : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (z j : ℤ) = (k : ℤ) - 1} := by
  have hevent : bgwSizeLeavesEvent n k ∩ {ω | treeDegMax ω ≤ d} =
      bgwSizeLeavesEvent n k ∩ {ω | treePhi (d + 1) ω = 0 ∧ treeDegMax ω ≤ d + 1} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_bgwSizeLeavesEvent_iff]
    refine ⟨fun ⟨⟨V, hVmem, htree⟩, hmax⟩ ↦ ?_, fun ⟨⟨V, hVmem, htree⟩, hphi, hmax⟩ ↦ ?_⟩
    · obtain ⟨hV, _, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
      rw [treeDegMax_eq_of_aliveSet hV htree, ← treeMaxOutdegree_apply V,
        hV.treeMaxOutdegree_le_iff d] at hmax
      refine ⟨⟨V, hVmem, htree⟩, ?_, ?_⟩
      · rw [treePhi_eq_of_aliveSet (d + 1) hV htree, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro u hu; have := hmax u hu; omega
      · rw [treeDegMax_eq_of_aliveSet hV htree, ← treeMaxOutdegree_apply V,
          hV.treeMaxOutdegree_le_iff (d + 1)]
        intro u hu; have := hmax u hu; omega
    · obtain ⟨hV, _, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
      rw [treePhi_eq_of_aliveSet (d + 1) hV htree, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hphi
      rw [treeDegMax_eq_of_aliveSet hV htree, ← treeMaxOutdegree_apply V,
        hV.treeMaxOutdegree_le_iff (d + 1)] at hmax
      rw [treeDegMax_eq_of_aliveSet hV htree, ← treeMaxOutdegree_apply V,
        hV.treeMaxOutdegree_le_iff d]
      refine ⟨⟨V, hVmem, htree⟩, fun u hu ↦ ?_⟩
      have h1 := hphi hu
      have h2 := hmax u hu; omega
  rw [hevent]
  simpa only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero,
    Nat.cast_zero, zero_mul, sub_zero] using
    bgwSizeLeavesEvent_inter_treePhi_eq_and_treeDegMax_le_prob_eq μ hn k d 0

/-- **Equation `\eqref{eqdegmaxR}`**: exact conditional probability
$\mathbb{P}(\Delta^+(T_n^k) \le d)$ under `condBGWMeasure μ n k`. -/
theorem condBGWMeasure_treeDegMax_le_eq
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k)) (d : ℕ) :
    (condBGWMeasure μ n k).real {ω | treeDegMax ω ≤ d} =
      ((nonnegStepLaw μ).real (Set.Iio d)) ^ (n - k) *
        ((Measure.pi fun _ : Fin (n - k) ↦ truncStepLaw μ d).real
          {z : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (z j : ℤ) = (k : ℤ) - 1} /
         (Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ).real
          {y : Fin (n - k) → ℕ | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}) := by
  rw [condBGWMeasure_real_eq]
  exact condBGWMeasure_div_prob μ hn hpos
    ((bgwSizeLeavesEvent_inter_treeDegMax_le_prob_eq μ hn k d).trans (by ring))

end ConditionalExpectationBridges

end Papers.arxiv_2607_14792
