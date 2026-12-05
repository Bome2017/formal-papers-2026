module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abd AlRahman R. AlMomani,
"Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale
Structure", arXiv:2608.17391 (v1), https://arxiv.org/abs/2608.17391.
Original paper copyright (c) 2026 Abd AlRahman R. AlMomani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_17391.Partition
public import Papers.arxiv_2608_17391.Transition

/-!
# Candidate Order Margin and Exact Aligned Boundary-Stability Radius

At any entropy-supported candidate scale boundary $b \in \mathcal{C}$ of a nonnegative measure
$\mu : \mathrm{Fin}\,N \to \mathbb{R}$, the entropy-effective state
$(x_b, a_b) = (2^{E_b}, S_b / 2^{E_b})$ satisfies both supercriticality of the incoming upper
measure ($\rho_b = m_{(b+1)} / a_b > \rho^{\star}(x_b)$) and subcriticality of the terminal lower
measure ($m_{(b)} / a_b < \rho^{\star}(x_b)$). Consequently, the formal critical value
$c^{\star}_b = \rho^{\star}(x_b) a_b$ lies strictly inside the raw sorted-measure gap
$(m_{(b)}, m_{(b+1)})$, and under adversarial aligned relative erosion multiplying the lower object
set by $1 + \eta$ and the upper object set by $1 - \eta$ ($0 \le \eta < 1$), the strict right-hand
entropy decrease fails at $\eta_b^{\star} = (\rho_b - \rho^{\star}(x_b)) / (\rho_b +
\rho^{\star}(x_b))$ strictly before the adjacent measure gap closes. Thus $0 \le \eta <
\eta_b^{\star}$ is the exact necessary and sufficient condition for the same object split to remain
a candidate scale boundary.

## Main declarations

- **Boundary incoming ratio and supercriticality**:
  `InformationTheory.boundaryIncomingRatio`,
  `InformationTheory.criticalRatio_lt_boundaryIncomingRatio`.
- **Candidate order margin, gap nesting, and radius ordering**:
  `InformationTheory.sortedMeasure_pred_div_effectiveScale_lt_criticalRatio`,
  `InformationTheory.sortedMeasure_pred_lt_formalCriticalValue_of_mem_candidateSet`,
  `InformationTheory.formalCriticalValue_lt_sortedMeasure_of_mem_candidateSet`,
  `InformationTheory.stabilityRadius`, `InformationTheory.orderCollisionRadius`,
  `InformationTheory.stabilityRadius_lt_orderCollisionRadius`.
- **Aligned relative perturbation and exact boundary-stability theorem**:
  `InformationTheory.alignedPerturb`, `InformationTheory.IsPreservedCandidateSplit`,
  `InformationTheory.tuple_sort_alignedPerturb_eq`,
  `InformationTheory.mem_candidateSet_alignedPerturb_and_same_split_iff`,
  `InformationTheory.isPreservedCandidateSplit_iff_lt_stabilityRadius`,
  `InformationTheory.alignedPerturb_at_stabilityRadius`,
  `InformationTheory.stabilityRadius_of_uniform_lowerPrefix`.
- **Concrete two-scale benchmark**:
  `InformationTheory.twoScaleBenchmark`, `InformationTheory.candidateSet_twoScaleBenchmark`,
  `InformationTheory.stabilityRadius_twoScaleBenchmark`,
  `InformationTheory.orderCollisionRadius_twoScaleBenchmark`.

## Source correspondence

In `main.tex`:
-  (boundary effective state and supercritical incoming ratio
  $\rho_b > \rho^{\star}(x_b)$):
  `boundaryIncomingRatio`, `boundaryIncomingRatio_of_lt`, `boundaryIncomingRatio_smul_pos`,
  `criticalRatio_lt_boundaryIncomingRatio`.
-  and  (terminal lower-prefix bound
  $m_{(b)} / a_b < \rho^{\star}(x_b)$, strict nesting $m_{(b)} < \rho^{\star}(x_b) a_b < m_{(b+1)}$,
  and strict separation $0 < \eta_b^{\star} < \eta_{\mathrm{ord}} < 1$ between entropy-neutrality
  and gap closure):
  `sortedMeasure_pred_div_effectiveScale_lt_criticalRatio`,
  `sortedMeasure_pred_lt_formalCriticalValue_of_mem_candidateSet`,
  `formalCriticalValue_lt_sortedMeasure_of_mem_candidateSet`,
  `stabilityRadius`, `orderCollisionRadius`, `stabilityRadius_lt_orderCollisionRadius`.
-  and  (aligned perturbation, sorting
  preservation below order collision, exact preservation radius $0 \le \eta < \eta_b^{\star}$,
  entropy-neutrality with open measure gap at $\eta = \eta_b^{\star}$, homogeneous lower-prefix
  specialization, and concrete two-scale verification):
  `alignedPerturb`, `alignedPerturb_nonneg`, `IsPreservedCandidateSplit`,
  `tuple_sort_alignedPerturb_eq`, `mem_candidateSet_alignedPerturb_and_same_split_iff`,
  `isPreservedCandidateSplit_iff_lt_stabilityRadius`, `alignedPerturb_at_stabilityRadius`,
  `stabilityRadius_of_uniform_lowerPrefix`, `twoScaleBenchmark`,
  `candidateSet_twoScaleBenchmark`, `stabilityRadius_twoScaleBenchmark`,
  `orderCollisionRadius_twoScaleBenchmark`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace InformationTheory

/-! ### Boundary state and supercriticality -/

/-- Dimensionless entropy-effective ratio $\rho_b = m_{(b)} / a_{\mathrm{eff}}(b)$ of the first
sorted measure value above rank $b$ (at $0$-based index $b$) when $b < N$, and $0$ otherwise. -/
def boundaryIncomingRatio {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) : ℝ :=
  if hb : b < N then sortedMeasure μ ⟨b, hb⟩ / entropyEffectiveScale μ b else 0

/-- Definitional unfolding of `boundaryIncomingRatio`. -/
lemma boundaryIncomingRatio_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    boundaryIncomingRatio μ b =
      if hb : b < N then sortedMeasure μ ⟨b, hb⟩ / entropyEffectiveScale μ b else 0 := rfl

/-- When $b < N$, `boundaryIncomingRatio μ b` equals
`sortedMeasure μ ⟨b, hb⟩ / entropyEffectiveScale μ b`. -/
theorem boundaryIncomingRatio_of_lt {N : ℕ} (μ : Fin N → ℝ) {b : ℕ} (hb : b < N) :
    boundaryIncomingRatio μ b = sortedMeasure μ ⟨b, hb⟩ / entropyEffectiveScale μ b := by
  rw [boundaryIncomingRatio_def, dite_eq_left hb]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves `boundaryIncomingRatio`
invariant. -/
@[simp]
theorem boundaryIncomingRatio_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (b : ℕ) :
    boundaryIncomingRatio (α • μ) b = boundaryIncomingRatio μ b := by
  rw [boundaryIncomingRatio_def, boundaryIncomingRatio_def]
  split_ifs with hb
  · rw [sortedMeasure_smul_pos hα, entropyEffectiveScale_smul_pos hα,
      mul_div_mul_left _ _ hα.ne']
  · rfl

/-- At any candidate scale boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
incoming upper ratio $\rho_b$ strictly exceeds $\rho^{\star}(x_b)$. -/
theorem criticalRatio_lt_boundaryIncomingRatio {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    criticalRatio (entropyEffectiveSize μ b) < boundaryIncomingRatio μ b := by
  obtain ⟨_, hbN, _, hE_drop, hgap⟩ := mem_candidateSet.mp hb
  have hx : 1 < entropyEffectiveSize μ b :=
    one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
  have hm_pos : 0 < sortedMeasure μ ⟨b, hbN⟩ :=
    (sortedMeasure_pred_pos_of_mem_candidateSet hμ hb).trans hgap
  rw [boundaryIncomingRatio_of_lt μ hbN]
  exact (nestedEntropy_succ_lt_iff hμ hbN hx hm_pos).mp hE_drop

/-! ### Candidate order margin, gap nesting, and stability versus collision radii -/

/-- **Candidate order margin**: at any candidate scale boundary $b \in \mathcal{C}$ of a
nonnegative measure $\mu \ge 0$, the ratio of the terminal lower-prefix value $m_{(b-1)}$ to the
entropy-effective scale $a_{\mathrm{eff}}(b)$ is strictly less than $\rho^{\star}(x_b)$. -/
theorem sortedMeasure_pred_div_effectiveScale_lt_criticalRatio {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    sortedMeasure μ ⟨b - 1, by have := lt_card_of_mem_candidateSet hb; omega⟩ /
      entropyEffectiveScale μ b <
    criticalRatio (entropyEffectiveSize μ b) := by
  obtain ⟨hb2, hbN, hE_left, _, _⟩ := mem_candidateSet.mp hb
  have hb1 : 1 ≤ b := by omega
  have hx : 1 < entropyEffectiveSize μ b :=
    one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
  have hx_pos : 0 < entropyEffectiveSize μ b := zero_lt_one.trans hx
  have hSb : 0 < prefixSum μ b := prefixSum_pos_of_mem_candidateSet hμ hb
  set x := entropyEffectiveSize μ b
  set a := entropyEffectiveScale μ b
  set E := nestedEntropy μ b
  set q := incomingMassFrac μ b
  have hq_mem : q ∈ Set.Ioo 0 1 := incomingMassFrac_mem_Ioo_of_mem_candidateSet hμ hb
  have hq_pos : 0 < q := hq_mem.1
  have hq_lt1 : q < 1 := hq_mem.2
  have hrec : E = (1 - q) * nestedEntropy μ (b - 1) + binEntropyBits q :=
    nestedEntropy_eq_recurrence hμ hb2 hbN.le hSb
  have hslope_ge : E ≤ binEntropySlope q := by
    have hmul_le : q * E ≤ binEntropyBits q := by
      have hid : binEntropyBits q - q * E = (1 - q) * (E - nestedEntropy μ (b - 1)) := by
        linear_combination -hrec
      have hnn : 0 ≤ (1 - q) * (E - nestedEntropy μ (b - 1)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    rw [binEntropySlope_def, ← binEntropyBits_def, le_div_iff₀ hq_pos, mul_comm]
    exact hmul_le
  set ρstar := criticalRatio x
  have hρstar_pos : 0 < ρstar := criticalRatio_pos hx
  set qstar := ρstar / (x + ρstar)
  have hqstar_mem : qstar ∈ Set.Ioo 0 1 := by
    refine ⟨div_pos hρstar_pos (add_pos hx_pos hρstar_pos), ?_⟩
    rw [div_lt_one (add_pos hx_pos hρstar_pos)]
    linarith
  have hslope_qstar : binEntropySlope qstar = E := by
    dsimp only [qstar, ρstar, E]
    rw [binEntropySlope_criticalMassFrac hx]
    dsimp only [x]
    rw [entropyEffectiveSize_def, Real.logb_rpow (by norm_num) (by norm_num)]
  have hq_le_qstar : q ≤ qstar := by
    by_contra hgt
    push Not at hgt
    have hlt := strictAntiOn_binEntropySlope hqstar_mem hq_mem hgt
    linarith [hslope_qstar]
  have hm_div_a :
      sortedMeasure μ ⟨b - 1, by omega⟩ / a = q * x := by
    dsimp only [q, a, x]
    rw [incomingMassFrac_of_pos hb1 hbN.le hSb, entropyEffectiveScale_def, div_div_eq_mul_div]
    ring
  have hqstar_x_lt : qstar * x < ρstar := by
    dsimp only [qstar]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos hx_pos hρstar_pos)]
    nlinarith
  calc sortedMeasure μ ⟨b - 1, by omega⟩ / a
      = q * x := hm_div_a
    _ ≤ qstar * x := mul_le_mul_of_nonneg_right hq_le_qstar hx_pos.le
    _ < ρstar := hqstar_x_lt

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
terminal lower-prefix sorted value lies strictly below the formal critical incoming value
$c^{\star}_b = \rho^{\star}(x_b) a_{\mathrm{eff}}(b)$. -/
theorem sortedMeasure_pred_lt_formalCriticalValue_of_mem_candidateSet
    {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    sortedMeasure μ ⟨b - 1, by have := lt_card_of_mem_candidateSet hb; omega⟩ <
      formalCriticalValue μ b := by
  have ha : 0 < entropyEffectiveScale μ b := entropyEffectiveScale_pos_of_mem_candidateSet hμ hb
  rw [formalCriticalValue_def, ← div_lt_iff₀ ha]
  exact sortedMeasure_pred_div_effectiveScale_lt_criticalRatio hμ hb

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the formal
critical incoming value $c^{\star}_b = \rho^{\star}(x_b) a_{\mathrm{eff}}(b)$ lies strictly below
the first upper sorted value $m_{(b)}$ (at $0$-based index $b$). -/
theorem formalCriticalValue_lt_sortedMeasure_of_mem_candidateSet
    {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    formalCriticalValue μ b < sortedMeasure μ ⟨b, lt_card_of_mem_candidateSet hb⟩ := by
  have hbN := lt_card_of_mem_candidateSet hb
  have ha : 0 < entropyEffectiveScale μ b := entropyEffectiveScale_pos_of_mem_candidateSet hμ hb
  have hlt := criticalRatio_lt_boundaryIncomingRatio hμ hb
  rwa [boundaryIncomingRatio_of_lt μ hbN, lt_div_iff₀ ha, ← formalCriticalValue_def] at hlt

/-- Exact aligned boundary-stability radius
$\eta_b^{\star} = (\rho_b - \rho^{\star}(x_b)) / (\rho_b + \rho^{\star}(x_b))$. -/
def stabilityRadius {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) : ℝ :=
  (boundaryIncomingRatio μ b - criticalRatio (entropyEffectiveSize μ b)) /
    (boundaryIncomingRatio μ b + criticalRatio (entropyEffectiveSize μ b))

/-- Definitional unfolding of `stabilityRadius`. -/
lemma stabilityRadius_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    stabilityRadius μ b =
      (boundaryIncomingRatio μ b - criticalRatio (entropyEffectiveSize μ b)) /
        (boundaryIncomingRatio μ b + criticalRatio (entropyEffectiveSize μ b)) := rfl

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves `stabilityRadius`
invariant. -/
@[simp]
theorem stabilityRadius_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (b : ℕ) :
    stabilityRadius (α • μ) b = stabilityRadius μ b := by
  rw [stabilityRadius_def, stabilityRadius_def, boundaryIncomingRatio_smul_pos hα,
    entropyEffectiveSize_smul_pos hα]

/-- Relative perturbation radius
$\eta_{\mathrm{ord}}(b) = (m_{(b)} - m_{(b-1)}) / (m_{(b)} + m_{(b-1)})$ at which the adjacent
sorted measure gap across rank $b$ closes under aligned erosion. -/
def orderCollisionRadius {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) : ℝ :=
  if hb : 1 ≤ b ∧ b < N then
    (sortedMeasure μ ⟨b, hb.2⟩ - sortedMeasure μ ⟨b - 1, by omega⟩) /
      (sortedMeasure μ ⟨b, hb.2⟩ + sortedMeasure μ ⟨b - 1, by omega⟩)
  else 0

/-- Definitional unfolding of `orderCollisionRadius`. -/
lemma orderCollisionRadius_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    orderCollisionRadius μ b =
      if hb : 1 ≤ b ∧ b < N then
        (sortedMeasure μ ⟨b, hb.2⟩ - sortedMeasure μ ⟨b - 1, by omega⟩) /
          (sortedMeasure μ ⟨b, hb.2⟩ + sortedMeasure μ ⟨b - 1, by omega⟩)
      else 0 := rfl

/-- Evaluation of `orderCollisionRadius μ b` when $1 \le b < N$. -/
theorem orderCollisionRadius_of_bounds {N : ℕ} (μ : Fin N → ℝ) {b : ℕ}
    (hb1 : 1 ≤ b) (hbN : b < N) :
    orderCollisionRadius μ b =
      (sortedMeasure μ ⟨b, hbN⟩ - sortedMeasure μ ⟨b - 1, by omega⟩) /
        (sortedMeasure μ ⟨b, hbN⟩ + sortedMeasure μ ⟨b - 1, by omega⟩) := by
  rw [orderCollisionRadius_def, dite_eq_left ⟨hb1, hbN⟩]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves `orderCollisionRadius`
invariant. -/
@[simp]
theorem orderCollisionRadius_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (b : ℕ) :
    orderCollisionRadius (α • μ) b = orderCollisionRadius μ b := by
  rw [orderCollisionRadius_def, orderCollisionRadius_def]
  split_ifs with hb
  · simp only [sortedMeasure_smul_pos hα]
    rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ hα.ne']
  · rfl

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$,
$0 < \eta_b^{\star} < \eta_{\mathrm{ord}}(b) < 1$: under aligned erosion, the strict right-hand
entropy decrease fails strictly before the adjacent measure gap closes. -/
theorem stabilityRadius_lt_orderCollisionRadius {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    0 < stabilityRadius μ b ∧
      stabilityRadius μ b < orderCollisionRadius μ b ∧
      orderCollisionRadius μ b < 1 := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  have hb1 : 1 ≤ b := by omega
  have ha : 0 < entropyEffectiveScale μ b := entropyEffectiveScale_pos_of_mem_candidateSet hμ hb
  set mL := sortedMeasure μ ⟨b - 1, by omega⟩
  set cstar := formalCriticalValue μ b
  set mU := sortedMeasure μ ⟨b, hbN⟩
  have hmL_pos : 0 < mL := sortedMeasure_pred_pos_of_mem_candidateSet hμ hb
  have hmL_lt : mL < cstar := sortedMeasure_pred_lt_formalCriticalValue_of_mem_candidateSet hμ hb
  have hcstar_lt : cstar < mU := formalCriticalValue_lt_sortedMeasure_of_mem_candidateSet hμ hb
  have hcstar_pos : 0 < cstar := hmL_pos.trans hmL_lt
  have hmU_pos : 0 < mU := hcstar_pos.trans hcstar_lt
  have hstab_eq : stabilityRadius μ b = (mU - cstar) / (mU + cstar) := by
    rw [stabilityRadius_def, boundaryIncomingRatio_of_lt μ hbN]
    dsimp only [cstar, mU]
    rw [formalCriticalValue_def]
    have hnum : sortedMeasure μ ⟨b, hbN⟩ / entropyEffectiveScale μ b -
        criticalRatio (entropyEffectiveSize μ b) =
        (sortedMeasure μ ⟨b, hbN⟩ -
          criticalRatio (entropyEffectiveSize μ b) * entropyEffectiveScale μ b) /
          entropyEffectiveScale μ b := by
      field_simp [ha.ne']
    have hden : sortedMeasure μ ⟨b, hbN⟩ / entropyEffectiveScale μ b +
        criticalRatio (entropyEffectiveSize μ b) =
        (sortedMeasure μ ⟨b, hbN⟩ +
          criticalRatio (entropyEffectiveSize μ b) * entropyEffectiveScale μ b) /
          entropyEffectiveScale μ b := by
      field_simp [ha.ne']
    rw [hnum, hden, div_div_div_cancel_right₀ ha.ne']
  have hord_eq : orderCollisionRadius μ b = (mU - mL) / (mU + mL) :=
    orderCollisionRadius_of_bounds μ hb1 hbN
  rw [hstab_eq, hord_eq]
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [div_lt_one (by linarith)]
    linarith

/-! ### Aligned relative perturbation and exact boundary-stability radius -/

/-- Adversarial aligned relative perturbation multiplying objects in `lowerObjectSet μ b` by
$1 + \eta$ and objects in `upperObjectSet μ b` by $1 - \eta$. -/
def alignedPerturb {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) (η : ℝ) (i : Fin N) : ℝ :=
  if i ∈ lowerObjectSet μ b then (1 + η) * μ i else (1 - η) * μ i

/-- Definitional unfolding of `alignedPerturb`. -/
lemma alignedPerturb_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) (η : ℝ) (i : Fin N) :
    alignedPerturb μ b η i =
      if i ∈ lowerObjectSet μ b then (1 + η) * μ i else (1 - η) * μ i := rfl

/-- For $\mu \ge 0$ and $0 \le \eta \le 1$, every entry of `alignedPerturb μ b η` is
nonnegative. -/
theorem alignedPerturb_nonneg {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i) (b : ℕ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (i : Fin N) :
    0 ≤ alignedPerturb μ b η i := by
  rw [alignedPerturb_def]
  split_ifs <;> exact mul_nonneg (by linarith) (hμ i)

private lemma alignedPerturb_sort_apply {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) (η : ℝ) (j : Fin N) :
    alignedPerturb μ b η (Tuple.sort μ j) =
      if j.val < b then (1 + η) * sortedMeasure μ j else (1 - η) * sortedMeasure μ j := by
  simp only [alignedPerturb_def, mem_lowerObjectSet_iff, Equiv.symm_apply_apply, sortedMeasure_def]

/-- Predicate asserting that the object split `(lowerObjectSet μ b, upperObjectSet μ b)` remains
realized by a candidate scale boundary of `alignedPerturb μ b η`. -/
def IsPreservedCandidateSplit {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) (η : ℝ) : Prop :=
  ∃ b' ∈ candidateSet (alignedPerturb μ b η),
    lowerObjectSet (alignedPerturb μ b η) b' = lowerObjectSet μ b ∧
      upperObjectSet (alignedPerturb μ b η) b' = upperObjectSet μ b

/-- Definitional unfolding of `IsPreservedCandidateSplit`. -/
lemma isPreservedCandidateSplit_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) (η : ℝ) :
    IsPreservedCandidateSplit μ b η =
      ∃ b' ∈ candidateSet (alignedPerturb μ b η),
        lowerObjectSet (alignedPerturb μ b η) b' = lowerObjectSet μ b ∧
          upperObjectSet (alignedPerturb μ b η) b' = upperObjectSet μ b := rfl

/-- Characterization of `IsPreservedCandidateSplit μ b η`. -/
@[simp, grind =]
lemma isPreservedCandidateSplit_iff {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ} :
    IsPreservedCandidateSplit μ b η ↔
      ∃ b' ∈ candidateSet (alignedPerturb μ b η),
        lowerObjectSet (alignedPerturb μ b η) b' = lowerObjectSet μ b ∧
          upperObjectSet (alignedPerturb μ b η) b' = upperObjectSet μ b := Iff.rfl

private lemma lt_orderCollisionRadius_iff {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) {η : ℝ} :
    η < orderCollisionRadius μ b ↔
      (1 + η) * sortedMeasure μ ⟨b - 1, by have := lt_card_of_mem_candidateSet hb; omega⟩ <
        (1 - η) * sortedMeasure μ ⟨b, lt_card_of_mem_candidateSet hb⟩ := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  have hb1 : 1 ≤ b := by omega
  obtain ⟨_, _, _, _, hgap⟩ := mem_candidateSet.mp hb
  have hmL_pos := sortedMeasure_pred_pos_of_mem_candidateSet hμ hb
  have hmU_pos : 0 < sortedMeasure μ ⟨b, hbN⟩ := hmL_pos.trans hgap
  rw [orderCollisionRadius_of_bounds μ hb1 hbN, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- For any candidate boundary $b \in \mathcal{C}$ of $\mu \ge 0$ and any aligned perturbation
$0 \le \eta < \eta_{\mathrm{ord}}(b)$ strictly below the order-collision radius, the stable
sorting permutation `Tuple.sort` is unchanged. -/
theorem tuple_sort_alignedPerturb_eq {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) {η : ℝ}
    (hη0 : 0 ≤ η) (hηc : η < orderCollisionRadius μ b) :
    Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  have hη1 : η < 1 := hηc.trans (stabilityRadius_lt_orderCollisionRadius hμ hb).2.2
  have hgap_η :
      (1 + η) * sortedMeasure μ ⟨b - 1, by omega⟩ < (1 - η) * sortedMeasure μ ⟨b, hbN⟩ :=
    (lt_orderCollisionRadius_iff hμ hb).mp hηc
  symm
  refine Tuple.eq_sort_iff.mpr ⟨fun j₁ j₂ hj12 ↦ ?_, fun j₁ j₂ hj12 heq ↦ ?_⟩
  · simp only [Function.comp_apply, alignedPerturb_sort_apply]
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left (monotone_sortedMeasure μ hj12) (by linarith)
    · have hj1_le : j₁ ≤ ⟨b - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hj2_ge : ⟨b, hbN⟩ ≤ j₂ := Fin.mk_le_mk.mpr (by omega)
      have hL : (1 + η) * sortedMeasure μ j₁ ≤ (1 + η) * sortedMeasure μ ⟨b - 1, by omega⟩ :=
        mul_le_mul_of_nonneg_left (monotone_sortedMeasure μ hj1_le) (by linarith)
      have hR : (1 - η) * sortedMeasure μ ⟨b, hbN⟩ ≤ (1 - η) * sortedMeasure μ j₂ :=
        mul_le_mul_of_nonneg_left (monotone_sortedMeasure μ hj2_ge) (by linarith)
      linarith
    · omega
    · exact mul_le_mul_of_nonneg_left (monotone_sortedMeasure μ hj12) (by linarith)
  · simp only [alignedPerturb_sort_apply] at heq
    split_ifs at heq with h1 h2 h2
    · have h_eq : μ (Tuple.sort μ j₁) = μ (Tuple.sort μ j₂) := by
        simpa only [sortedMeasure_def] using mul_left_cancel₀ (by linarith : 1 + η ≠ 0) heq
      exact Tuple.isStable_sort μ hj12 h_eq
    · exfalso
      have hj1_le : j₁ ≤ ⟨b - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hj2_ge : ⟨b, hbN⟩ ≤ j₂ := Fin.mk_le_mk.mpr (by omega)
      have hL : (1 + η) * sortedMeasure μ j₁ ≤ (1 + η) * sortedMeasure μ ⟨b - 1, by omega⟩ :=
        mul_le_mul_of_nonneg_left (monotone_sortedMeasure μ hj1_le) (by linarith)
      have hR : (1 - η) * sortedMeasure μ ⟨b, hbN⟩ ≤ (1 - η) * sortedMeasure μ j₂ :=
        mul_le_mul_of_nonneg_left (monotone_sortedMeasure μ hj2_ge) (by linarith)
      linarith
    · omega
    · have h_eq : μ (Tuple.sort μ j₁) = μ (Tuple.sort μ j₂) := by
        simpa only [sortedMeasure_def] using mul_left_cancel₀ (by linarith : 1 - η ≠ 0) heq
      exact Tuple.isStable_sort μ hj12 h_eq

private lemma sortedMeasure_alignedPerturb_of_sort_eq {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ}
    (hsort : Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ) (j : Fin N) :
    sortedMeasure (alignedPerturb μ b η) j =
      if j.val < b then (1 + η) * sortedMeasure μ j else (1 - η) * sortedMeasure μ j := by
  rw [sortedMeasure_def, hsort, alignedPerturb_sort_apply]

private lemma prefixSum_alignedPerturb_of_le {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ}
    (hsort : Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ) {n : ℕ} (hn : n ≤ b) :
    prefixSum (alignedPerturb μ b η) n = (1 + η) * prefixSum μ n := by
  rw [prefixSum_def, prefixSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j.val < b := (mem_prefixIndices.mp hj).trans_le hn
  rw [sortedMeasure_alignedPerturb_of_sort_eq hsort j, ite_eq_left hj_lt]

private lemma prefixWeight_alignedPerturb_of_le {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ}
    (hη : 0 < 1 + η) (hsort : Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ)
    {n : ℕ} (hn : n ≤ b) (j : Fin N) :
    prefixWeight (alignedPerturb μ b η) n j = prefixWeight μ n j := by
  rw [prefixWeight_def, prefixWeight_def, prefixSum_alignedPerturb_of_le hsort hn]
  by_cases hj : j ∈ prefixIndices N n
  · have hj_lt : j.val < b := (mem_prefixIndices.mp hj).trans_le hn
    rw [sortedMeasure_alignedPerturb_of_sort_eq hsort j, ite_eq_left hj_lt]
    simp only [hj, true_and, mul_pos_iff_of_pos_left hη]
    split_ifs with hS
    · exact mul_div_mul_left _ _ hη.ne'
    · rfl
  · simp [hj]

private lemma nestedEntropy_alignedPerturb_of_le {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ}
    (hη : 0 < 1 + η) (hsort : Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ)
    {n : ℕ} (hn : n ≤ b) :
    nestedEntropy (alignedPerturb μ b η) n = nestedEntropy μ n := by
  simp only [nestedEntropy_def, prefixSum_alignedPerturb_of_le hsort hn, mul_eq_zero, hη.ne',
    false_or, prefixWeight_alignedPerturb_of_le hη hsort hn]

private lemma entropyEffectiveSize_alignedPerturb_eq {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ}
    (hη : 0 < 1 + η) (hsort : Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ) :
    entropyEffectiveSize (alignedPerturb μ b η) b = entropyEffectiveSize μ b := by
  rw [entropyEffectiveSize_def, entropyEffectiveSize_def,
    nestedEntropy_alignedPerturb_of_le hη hsort le_rfl]

private lemma entropyEffectiveScale_alignedPerturb_eq {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {η : ℝ}
    (hη : 0 < 1 + η) (hsort : Tuple.sort (alignedPerturb μ b η) = Tuple.sort μ) :
    entropyEffectiveScale (alignedPerturb μ b η) b = (1 + η) * entropyEffectiveScale μ b := by
  rw [entropyEffectiveScale_def, entropyEffectiveScale_def,
    prefixSum_alignedPerturb_of_le hsort le_rfl,
    entropyEffectiveSize_alignedPerturb_eq hη hsort, mul_div_assoc]

private lemma incomingRatio_alignedPerturb_gt_iff {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) {η : ℝ} (hη : 0 < 1 + η) :
    criticalRatio (entropyEffectiveSize μ b) <
        ((1 - η) / (1 + η)) * boundaryIncomingRatio μ b ↔
      η < stabilityRadius μ b := by
  have hx : 1 < entropyEffectiveSize μ b :=
    one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
  have hcrit_pos : 0 < criticalRatio (entropyEffectiveSize μ b) := criticalRatio_pos hx
  have hρ_gt : criticalRatio (entropyEffectiveSize μ b) < boundaryIncomingRatio μ b :=
    criticalRatio_lt_boundaryIncomingRatio hμ hb
  have hsum_pos : 0 < boundaryIncomingRatio μ b + criticalRatio (entropyEffectiveSize μ b) := by
    linarith
  rw [stabilityRadius_def, lt_div_iff₀ hsum_pos, div_mul_eq_mul_div, lt_div_iff₀ hη]
  constructor <;> intro h <;> nlinarith

/-- **Exact aligned boundary-stability characterization at rank $b$**: for a candidate scale
boundary $b \in \mathcal{C}$ of $\mu \ge 0$ and $0 \le \eta < 1$, rank $b$ remains a candidate
boundary of `alignedPerturb μ b η` inducing the same lower object set if and only if
$\eta < \eta_b^{\star}$. -/
theorem mem_candidateSet_alignedPerturb_and_same_split_iff {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (b ∈ candidateSet (alignedPerturb μ b η) ∧
      lowerObjectSet (alignedPerturb μ b η) b = lowerObjectSet μ b) ↔
    η < stabilityRadius μ b := by
  set μ_η := alignedPerturb μ b η
  have hμ_η : ∀ i, 0 ≤ μ_η i := alignedPerturb_nonneg hμ b hη0 hη1.le
  have h1η : 0 < 1 + η := by linarith
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  obtain ⟨_, _, hE_left, _, hgap⟩ := mem_candidateSet.mp hb
  refine ⟨fun ⟨hb_η, hlow⟩ ↦ ?_, fun hlt_stab ↦ ?_⟩
  · obtain ⟨_, _, _, hE_drop_η, hgap_η⟩ := mem_candidateSet.mp hb_η
    have hηc : η < orderCollisionRadius μ b := by
      let o_max := Tuple.sort μ ⟨b - 1, by omega⟩
      let o_min := Tuple.sort μ ⟨b, hbN⟩
      have homax_mem : o_max ∈ lowerObjectSet μ_η b := by
        rw [hlow, mem_lowerObjectSet_iff, Equiv.symm_apply_apply]
        dsimp
        omega
      have homin_notMem : o_min ∉ lowerObjectSet μ_η b := by
        rw [hlow, mem_lowerObjectSet_iff, Equiv.symm_apply_apply]
        dsimp
        omega
      let j_max := (Tuple.sort μ_η).symm o_max
      let j_min := (Tuple.sort μ_η).symm o_min
      have hjmax_lt : j_max.val < b := mem_lowerObjectSet_iff.mp homax_mem
      have hjmin_ge : b ≤ j_min.val := by
        rw [mem_lowerObjectSet_iff] at homin_notMem
        omega
      have hL_le : (1 + η) * sortedMeasure μ ⟨b - 1, by omega⟩ ≤
          sortedMeasure μ_η ⟨b - 1, by omega⟩ := by
        have hval : μ_η o_max = (1 + η) * sortedMeasure μ ⟨b - 1, by omega⟩ := by
          dsimp only [μ_η, o_max]
          rw [alignedPerturb_sort_apply, ite_eq_left (by dsimp; omega)]
        have hsort_j : sortedMeasure μ_η j_max = μ_η o_max := by
          rw [sortedMeasure_def]
          simp [j_max]
        rw [← hval, ← hsort_j]
        exact monotone_sortedMeasure μ_η (Fin.le_def.mpr (by dsimp; omega))
      have hR_ge : sortedMeasure μ_η ⟨b, hbN⟩ ≤ (1 - η) * sortedMeasure μ ⟨b, hbN⟩ := by
        have hval : μ_η o_min = (1 - η) * sortedMeasure μ ⟨b, hbN⟩ := by
          dsimp only [μ_η, o_min]
          rw [alignedPerturb_sort_apply, ite_eq_right (by dsimp; omega)]
        have hsort_j : sortedMeasure μ_η j_min = μ_η o_min := by
          rw [sortedMeasure_def]
          simp [j_min]
        rw [← hval, ← hsort_j]
        exact monotone_sortedMeasure μ_η (Fin.le_def.mpr hjmin_ge)
      exact (lt_orderCollisionRadius_iff hμ hb).mpr (by linarith)
    have hsort : Tuple.sort μ_η = Tuple.sort μ := tuple_sort_alignedPerturb_eq hμ hb hη0 hηc
    have hx_η : 1 < entropyEffectiveSize μ_η b := by
      rw [entropyEffectiveSize_alignedPerturb_eq h1η hsort]
      exact one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
    have hm_pos_η : 0 < sortedMeasure μ_η ⟨b, hbN⟩ := by
      rw [sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩, ite_eq_right (by dsimp; omega)]
      exact mul_pos (by linarith) ((sortedMeasure_pred_pos_of_mem_candidateSet hμ hb).trans hgap)
    have hcrit_lt := (nestedEntropy_succ_lt_iff hμ_η hbN hx_η hm_pos_η).mp hE_drop_η
    rw [entropyEffectiveSize_alignedPerturb_eq h1η hsort,
      entropyEffectiveScale_alignedPerturb_eq h1η hsort,
      sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩, ite_eq_right (by dsimp; omega)]
      at hcrit_lt
    have hrat_eq : ((1 - η) * sortedMeasure μ ⟨b, hbN⟩) / ((1 + η) * entropyEffectiveScale μ b) =
        ((1 - η) / (1 + η)) * boundaryIncomingRatio μ b := by
      rw [boundaryIncomingRatio_of_lt μ hbN, div_mul_div_comm]
    rw [hrat_eq] at hcrit_lt
    exact (incomingRatio_alignedPerturb_gt_iff hμ hb h1η).mp hcrit_lt
  · have hηc : η < orderCollisionRadius μ b :=
      hlt_stab.trans (stabilityRadius_lt_orderCollisionRadius hμ hb).2.1
    have hsort : Tuple.sort μ_η = Tuple.sort μ := tuple_sort_alignedPerturb_eq hμ hb hη0 hηc
    have hlow : lowerObjectSet μ_η b = lowerObjectSet μ b := by
      rw [lowerObjectSet_def, lowerObjectSet_def, hsort]
    refine ⟨mem_candidateSet.mpr ⟨hb2, hbN, ?_, ?_, ?_⟩, hlow⟩
    · rw [nestedEntropy_alignedPerturb_of_le h1η hsort (by omega),
        nestedEntropy_alignedPerturb_of_le h1η hsort le_rfl]
      exact hE_left
    · have hx_η : 1 < entropyEffectiveSize μ_η b := by
        rw [entropyEffectiveSize_alignedPerturb_eq h1η hsort]
        exact one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
      have hm_pos_η : 0 < sortedMeasure μ_η ⟨b, hbN⟩ := by
        rw [sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩,
          ite_eq_right (by dsimp; omega)]
        exact mul_pos (by linarith) ((sortedMeasure_pred_pos_of_mem_candidateSet hμ hb).trans hgap)
      refine (nestedEntropy_succ_lt_iff hμ_η hbN hx_η hm_pos_η).mpr ?_
      rw [entropyEffectiveSize_alignedPerturb_eq h1η hsort,
        entropyEffectiveScale_alignedPerturb_eq h1η hsort,
        sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩, ite_eq_right (by dsimp; omega),
        show ((1 - η) * sortedMeasure μ ⟨b, hbN⟩) / ((1 + η) * entropyEffectiveScale μ b) =
          ((1 - η) / (1 + η)) * boundaryIncomingRatio μ b by
          rw [boundaryIncomingRatio_of_lt μ hbN, div_mul_div_comm]]
      exact (incomingRatio_alignedPerturb_gt_iff hμ hb h1η).mpr hlt_stab
    · rw [sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b - 1, by omega⟩,
        ite_eq_left (by dsimp; omega),
        sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩,
        ite_eq_right (by dsimp; omega)]
      exact (lt_orderCollisionRadius_iff hμ hb).mp hηc

/-- **Exact aligned boundary-stability radius**: for any candidate boundary $b \in \mathcal{C}$ of
$\mu \ge 0$ and $0 \le \eta < 1$, the object split `(lowerObjectSet μ b, upperObjectSet μ b)`
remains a candidate scale boundary under `alignedPerturb μ b η` if and only if
$\eta < \eta_b^{\star}$. -/
theorem isPreservedCandidateSplit_iff_lt_stabilityRadius {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    IsPreservedCandidateSplit μ b η ↔ η < stabilityRadius μ b := by
  rw [isPreservedCandidateSplit_iff,
    ← mem_candidateSet_alignedPerturb_and_same_split_iff hμ hb hη0 hη1]
  refine ⟨fun ⟨b', hb', hlow, _⟩ ↦ ?_, fun ⟨hb_η, hlow⟩ ↦ ?_⟩
  · have hb'_lt : b' < N := lt_card_of_mem_candidateSet hb'
    have hb_lt : b < N := lt_card_of_mem_candidateSet hb
    have hcard_eq : b' = b := by
      have h := congrArg Finset.card hlow
      rwa [card_lowerObjectSet_of_le _ hb'_lt.le, card_lowerObjectSet_of_le _ hb_lt.le] at h
    subst hcard_eq
    exact ⟨hb', hlow⟩
  · exact ⟨b, hb_η, hlow, by rw [upperObjectSet_def, upperObjectSet_def, hlow]⟩

/-- **Critical-radius behavior at $\eta = \eta_b^{\star}$**: at the exact stability radius, the
stable sorting permutation is unchanged and the adjacent sorted-measure gap across rank $b$ remains
strictly open, while the right-hand entropy transition becomes exactly entropy-neutral
($E_{b+1} = E_b$). -/
theorem alignedPerturb_at_stabilityRadius {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    Tuple.sort (alignedPerturb μ b (stabilityRadius μ b)) = Tuple.sort μ ∧
      nestedEntropy (alignedPerturb μ b (stabilityRadius μ b)) (b + 1) =
        nestedEntropy (alignedPerturb μ b (stabilityRadius μ b)) b ∧
      sortedMeasure (alignedPerturb μ b (stabilityRadius μ b))
          ⟨b - 1, by have := lt_card_of_mem_candidateSet hb; omega⟩ <
        sortedMeasure (alignedPerturb μ b (stabilityRadius μ b))
          ⟨b, lt_card_of_mem_candidateSet hb⟩ := by
  obtain ⟨hη_pos, hη_lt_ord, hord_lt1⟩ := stabilityRadius_lt_orderCollisionRadius hμ hb
  set η := stabilityRadius μ b
  set μ_η := alignedPerturb μ b η
  have hη1 : η < 1 := hη_lt_ord.trans hord_lt1
  have h1η : 0 < 1 + η := by linarith
  have hμ_η : ∀ i, 0 ≤ μ_η i := alignedPerturb_nonneg hμ b hη_pos.le hη1.le
  have hsort : Tuple.sort μ_η = Tuple.sort μ :=
    tuple_sort_alignedPerturb_eq hμ hb hη_pos.le hη_lt_ord
  have hbN := lt_card_of_mem_candidateSet hb
  obtain ⟨_, _, _, _, hgap⟩ := mem_candidateSet.mp hb
  refine ⟨hsort, ?_, ?_⟩
  · have hx_η : 1 < entropyEffectiveSize μ_η b := by
      rw [entropyEffectiveSize_alignedPerturb_eq h1η hsort]
      exact one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
    have hm_pos_η : 0 < sortedMeasure μ_η ⟨b, hbN⟩ := by
      rw [sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩, ite_eq_right (by dsimp; omega)]
      exact mul_pos (by linarith) ((sortedMeasure_pred_pos_of_mem_candidateSet hμ hb).trans hgap)
    refine (nestedEntropy_succ_eq_iff hμ_η hbN hx_η hm_pos_η).mpr ?_
    rw [entropyEffectiveSize_alignedPerturb_eq h1η hsort,
      entropyEffectiveScale_alignedPerturb_eq h1η hsort,
      sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩, ite_eq_right (by dsimp; omega)]
    have hrat_eq : ((1 - η) * sortedMeasure μ ⟨b, hbN⟩) / ((1 + η) * entropyEffectiveScale μ b) =
        ((1 - η) / (1 + η)) * boundaryIncomingRatio μ b := by
      rw [boundaryIncomingRatio_of_lt μ hbN, div_mul_div_comm]
    rw [hrat_eq]
    have hx : 1 < entropyEffectiveSize μ b :=
      one_lt_entropyEffectiveSize_of_mem_candidateSet hμ hb
    have hcrit_pos : 0 < criticalRatio (entropyEffectiveSize μ b) := criticalRatio_pos hx
    have hρ_gt : criticalRatio (entropyEffectiveSize μ b) < boundaryIncomingRatio μ b :=
      criticalRatio_lt_boundaryIncomingRatio hμ hb
    have hsum_pos : 0 < boundaryIncomingRatio μ b + criticalRatio (entropyEffectiveSize μ b) := by
      linarith
    dsimp only [η]
    rw [stabilityRadius_def]
    field_simp [h1η.ne', hsum_pos.ne']
    ring
  · rw [sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b - 1, by omega⟩,
      ite_eq_left (by dsimp; omega),
      sortedMeasure_alignedPerturb_of_sort_eq hsort ⟨b, hbN⟩,
      ite_eq_right (by dsimp; omega)]
    exact (lt_orderCollisionRadius_iff hμ hb).mp hη_lt_ord

/-- **Homogeneous lower-prefix specialization**: when the first $b$ sorted measure values at a
candidate boundary $b \in \mathcal{C}$ are all equal to $v > 0$, the stability radius reduces to
$(r - \rho^{\star}(b)) / (r + \rho^{\star}(b))$ in terms of the adjacent raw ratio
$r = m_{(b)} / v$. -/
theorem stabilityRadius_of_uniform_lowerPrefix {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {v : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) (hv : 0 < v)
    (hunif : ∀ j ∈ prefixIndices N b, sortedMeasure μ j = v) :
    stabilityRadius μ b =
      (sortedMeasure μ ⟨b, lt_card_of_mem_candidateSet hb⟩ / v - criticalRatio b) /
        (sortedMeasure μ ⟨b, lt_card_of_mem_candidateSet hb⟩ / v + criticalRatio b) := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  have hS_eq : prefixSum μ b = b * v := by
    rw [prefixSum_def, Finset.sum_congr rfl fun j hj ↦ hunif j hj, Finset.sum_const,
      card_prefixIndices_of_le hbN.le, nsmul_eq_mul]
  have hS_pos : 0 < prefixSum μ b := by
    rw [hS_eq]
    exact mul_pos hb_pos hv
  have hx_eq : entropyEffectiveSize μ b = b := by
    refine (entropyEffectiveSize_eq_natCast_iff hμ hb1 hbN.le hS_pos).mpr fun j hj ↦ ?_
    rw [hunif j hj, hS_eq, mul_div_cancel_left₀ v hb_pos.ne']
  have ha_eq : entropyEffectiveScale μ b = v := by
    rw [entropyEffectiveScale_def, hS_eq, hx_eq, mul_div_cancel_left₀ v hb_pos.ne']
  rw [stabilityRadius_def, boundaryIncomingRatio_of_lt μ hbN, hx_eq, ha_eq]

/-! ### Concrete two-scale benchmark -/

/-- Five-object two-scale benchmark measure $(1, 1, 1, 1, 5)$ with homogeneous lower stratum of
size $4$ (anchoring at $\rho^{\star}(4) = 4$) and upper stratum value $5$. -/
def twoScaleBenchmark : Fin 5 → ℝ :=
  fun i ↦ if i.val < 4 then 1 else 5

/-- Definitional unfolding of `twoScaleBenchmark`. -/
lemma twoScaleBenchmark_def :
    twoScaleBenchmark = fun i ↦ if i.val < 4 then 1 else 5 := rfl

private lemma twoScaleBenchmark_nonneg (i : Fin 5) : 0 ≤ twoScaleBenchmark i := by
  rw [twoScaleBenchmark_def]
  dsimp only
  split_ifs <;> norm_num

private lemma sortedMeasure_twoScaleBenchmark :
    sortedMeasure twoScaleBenchmark = twoScaleBenchmark := by
  refine sortedMeasure_eq_self_of_monotone fun i j hij ↦ ?_
  rw [twoScaleBenchmark_def]
  dsimp only
  split_ifs with hi hj hj
  · exact le_rfl
  · norm_num
  · exfalso
    exact hi (lt_of_le_of_lt hij hj)
  · exact le_rfl

private lemma nestedEntropy_twoScaleBenchmark_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    nestedEntropy twoScaleBenchmark n = Real.logb 2 n := by
  have hunif : ∀ j ∈ prefixIndices 5 n, sortedMeasure twoScaleBenchmark j = 1 := fun j hj ↦ by
    have hj4 : j.val < 4 := (mem_prefixIndices.mp hj).trans_le hn4
    rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
    simp [hj4]
  have hS_eq : prefixSum twoScaleBenchmark n = n := by
    rw [prefixSum_def, Finset.sum_congr rfl fun j hj ↦ hunif j hj, Finset.sum_const,
      card_prefixIndices_of_le (by omega), nsmul_eq_mul, mul_one]
  have hS_pos : 0 < prefixSum twoScaleBenchmark n := by
    rw [hS_eq]
    exact Nat.cast_pos.mpr hn1
  refine (nestedEntropy_eq_logb_two_iff twoScaleBenchmark_nonneg hn1 (by omega) hS_pos).mpr
    fun j hj ↦ ?_
  rw [hunif j hj, hS_eq, div_self (Nat.cast_pos.mpr hn1).ne']

/-- For `twoScaleBenchmark = (1, 1, 1, 1, 5)`, the unique SPINE-C candidate scale boundary is rank
$4$. -/
theorem candidateSet_twoScaleBenchmark : candidateSet twoScaleBenchmark = {4} := by
  have h4_mem : 4 ∈ candidateSet twoScaleBenchmark := by
    rw [mem_candidateSet, isCandidateBoundary_iff]
    refine ⟨by decide, by decide, ?_, ?_, ?_⟩
    · rw [nestedEntropy_twoScaleBenchmark_le_four (by decide) (by decide),
        nestedEntropy_twoScaleBenchmark_le_four (by decide) (by decide)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    · have hE4 : nestedEntropy twoScaleBenchmark 4 = Real.logb 2 4 :=
        nestedEntropy_twoScaleBenchmark_le_four (by decide) (by decide)
      have hx4 : entropyEffectiveSize twoScaleBenchmark 4 = 4 := by
        rw [entropyEffectiveSize_def, hE4, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
      have hS4 : prefixSum twoScaleBenchmark 4 = 4 := by
        rw [prefixSum_def]
        have hunif : ∀ j ∈ prefixIndices 5 4, sortedMeasure twoScaleBenchmark j = 1 :=
          fun j hj ↦ by
            have hj4 : j.val < 4 := mem_prefixIndices.mp hj
            rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
            simp [hj4]
        rw [Finset.sum_congr rfl hunif, Finset.sum_const, card_prefixIndices_of_le (by decide)]
        norm_num
      have ha4 : entropyEffectiveScale twoScaleBenchmark 4 = 1 := by
        rw [entropyEffectiveScale_def, hS4, hx4]
        norm_num
      have hm4 : sortedMeasure twoScaleBenchmark ⟨4, by decide⟩ = 5 := by
        rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
        norm_num
      refine (nestedEntropy_succ_lt_iff twoScaleBenchmark_nonneg (by decide : 4 < 5)
        (by rw [hx4]; norm_num) (by rw [hm4]; norm_num)).mpr ?_
      rw [hx4, ha4, hm4, criticalRatio_four]
      norm_num
    · rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
      norm_num
  ext b
  simp only [Finset.mem_singleton]
  refine ⟨fun hb ↦ ?_, fun h ↦ h ▸ h4_mem⟩
  have hb_Ico := Finset.mem_Ico.mp (candidateSet_subset_Ico twoScaleBenchmark hb)
  obtain ⟨_, _, _, _, hgap⟩ := mem_candidateSet.mp hb
  rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def] at hgap
  have hb_vals : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hb_vals with rfl | rfl | rfl
  · norm_num at hgap
  · norm_num at hgap
  · rfl

/-- On `twoScaleBenchmark = (1, 1, 1, 1, 5)`, the exact aligned stability radius at rank $4$ is
$(5 - 4) / (5 + 4) = 1 / 9$. -/
theorem stabilityRadius_twoScaleBenchmark :
    stabilityRadius twoScaleBenchmark 4 = 1 / 9 := by
  have hb : 4 ∈ candidateSet twoScaleBenchmark := by
    rw [candidateSet_twoScaleBenchmark]
    simp
  have hunif : ∀ j ∈ prefixIndices 5 4, sortedMeasure twoScaleBenchmark j = 1 := fun j hj ↦ by
    have hj4 : j.val < 4 := mem_prefixIndices.mp hj
    rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
    simp [hj4]
  rw [stabilityRadius_of_uniform_lowerPrefix twoScaleBenchmark_nonneg hb zero_lt_one hunif]
  have hm4 : sortedMeasure twoScaleBenchmark ⟨4, by decide⟩ = 5 := by
    rw [sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
    norm_num
  have hm4' : sortedMeasure twoScaleBenchmark ⟨4, lt_card_of_mem_candidateSet hb⟩ = 5 := hm4
  rw [hm4']
  norm_num [criticalRatio_four]

/-- On `twoScaleBenchmark = (1, 1, 1, 1, 5)`, the adjacent order-collision radius at rank $4$ is
$(5 - 1) / (5 + 1) = 2 / 3$, strictly exceeding the entropy-stability radius $1 / 9$. -/
theorem orderCollisionRadius_twoScaleBenchmark :
    orderCollisionRadius twoScaleBenchmark 4 = 2 / 3 := by
  rw [orderCollisionRadius_of_bounds twoScaleBenchmark (by decide) (by decide),
    sortedMeasure_twoScaleBenchmark, twoScaleBenchmark_def]
  norm_num

end InformationTheory

end
