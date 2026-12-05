module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beibei Li, Wenge Guo, "Weighted Holm
   Procedures: Theory, Properties, and Recommendations", arXiv:2604.20016 (v1),
   https://arxiv.org/abs/2604.20016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20016.ClosedTesting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3.2: Monotonicity Properties and Consonance

Formalizes the monotonicity and consonance results of Section 3.2 (`\label{ctps}`) and
Section 10.2 (`\label{append}`) of Li and Guo, *Weighted Holm Procedures: Theory, Properties,
and Recommendations* (`arXiv:2604.20016v1`):

## Main declarations

- $p$-value monotonicity (`IsPValueMonotoneSet`, `IsPValueMonotoneCard`,
  `IsPValueMonotoneSetOnIcc`, `IsPValueMonotoneCardOnIcc`), positive WHP monotonicity
  (`whpLocalTest_antitone`, `isPValueMonotoneSet_whpRejectSet`, `isPValueMonotoneCard_whpRejectSet`,
  `isPValueMonotoneSetOnIcc_whpRejectSet`, `isPValueMonotoneCardOnIcc_whpRejectSet`), and
  three-hypothesis WAP monotonicity counterexamples (`wapNonMonotonePValue`,
  `not_antitone_wapLocalTest`, `not_isPValueMonotoneCardOnIcc_wapRejectSet`,
  `not_isPValueMonotoneSetOnIcc_wapRejectSet`, `not_isPValueMonotoneCard_wapRejectSet`,
  `not_isPValueMonotoneSet_wapRejectSet`).
- Closed testing monotonicity condition (`SatisfiesMonotonicityCondition`,
  `IsMonotoneIntersectionCritical`, `isMonotoneIntersectionCritical_iff`,
  `whpIntersectionCritical`, `whpIntersectionCritical_of_mem`, `whpIntersectionCritical_of_notMem`,
  `whpLocalTest_eq_one_iff_whpIntersectionCritical`, `sum_whpIntersectionCritical_le`,
  `satisfiesMonotonicityCondition_whpIntersectionCritical`,
  `isMonotoneIntersectionCritical_whpIntersectionCritical`) and failure of intersection-critical
  monotonicity for WAP (`wapLocalTest_not_representable_by_intersectionCritical`,
  `wapLocalTest_superset_eq_one_and_subset_eq_zero`).
- Consonance (`IsConsonant`, `wapLocalTestWithPerm_eq_one_of_ctpRejectsIntersection`,
  `isConsonant_wapLocalTestWithPerm`, `isConsonant_wapLocalTest`, `isConsonant_whpLocalTest`).

## Source correspondence

From `WHP_R1.tex`:
- Section 3.2 (`\label{ctps}`, lines 257–286):
  - Definition 3.1 (`\label{m1}`, lines 259–261): `IsPValueMonotoneSet`, `IsPValueMonotoneCard`,
    `IsPValueMonotoneSetOnIcc`, `IsPValueMonotoneCardOnIcc`.
  - Line 282 (WHP $p$-value monotonicity): `whpLocalTest_antitone`,
    `isPValueMonotoneSet_whpRejectSet`, `isPValueMonotoneCard_whpRejectSet`,
    `isPValueMonotoneSetOnIcc_whpRejectSet`, `isPValueMonotoneCardOnIcc_whpRejectSet`.
  - Line 282 (WAP failure of $p$-value monotonicity): `wapNonMonotonePValue`,
    `ex2PValue_mem_Icc`, `wapNonMonotonePValue_mem_Icc`, `not_antitone_wapLocalTest`,
    `not_isPValueMonotoneCardOnIcc_wapRejectSet`, `not_isPValueMonotoneSetOnIcc_wapRejectSet`,
    `not_isPValueMonotoneCard_wapRejectSet`, `not_isPValueMonotoneSet_wapRejectSet`.
  - Definition 3.2 (`\label{m2}`, lines 263–272): `SatisfiesMonotonicityCondition`,
    `IsMonotoneIntersectionCritical`, `isMonotoneIntersectionCritical_iff`,
    `whpIntersectionCritical`, `whpLocalTest_eq_one_iff_whpIntersectionCritical`,
    `sum_whpIntersectionCritical_le`, `satisfiesMonotonicityCondition_whpIntersectionCritical`,
    `isMonotoneIntersectionCritical_whpIntersectionCritical`.
  - Remark 3.1 & line 282 (WAP failure of Definition 3.2):
    `wapLocalTest_not_representable_by_intersectionCritical`,
    `wapLocalTest_superset_eq_one_and_subset_eq_zero`.
  - Proposition 3.3 (`\label{wapconsonant}`, lines 284–286) & Section 10.2 (`\label{append}`,
    lines 753–805): `IsConsonant`, `wapLocalTestWithPerm_eq_one_of_ctpRejectsIntersection`,
    `isConsonant_wapLocalTestWithPerm`, `isConsonant_wapLocalTest`, `isConsonant_whpLocalTest`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### $p$-Value Monotonicity -/

/-- Set-level $p$-value monotone property: a procedure
$R : (\mathrm{Fin}\,m \to \mathbb{R}) \to \mathrm{Finset}\,(\mathrm{Fin}\,m)$ is set-monotone in
the $p$-values if lowering one or more $p$-values ($p_i \le q_i$ for all $i$) never loses any
rejected hypothesis ($R(q) \subseteq R(p)$). -/
def IsPValueMonotoneSet (R : (Fin m → ℝ) → Finset (Fin m)) : Prop :=
  ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ≤ q i) → R q ⊆ R p

theorem isPValueMonotoneSet_iff (R : (Fin m → ℝ) → Finset (Fin m)) :
    IsPValueMonotoneSet R ↔ ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ≤ q i) → R q ⊆ R p := by
  unfold IsPValueMonotoneSet; rfl

/-- Cardinality $p$-value monotone property (Dmitrienko et al. 2009): a multiple testing
procedure $R$ is $p$-value monotone if lowering one or more $p$-values never decreases the number
of rejections ($\#R(q) \le \#R(p)$). -/
def IsPValueMonotoneCard (R : (Fin m → ℝ) → Finset (Fin m)) : Prop :=
  ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ≤ q i) → #(R q) ≤ #(R p)

theorem isPValueMonotoneCard_iff (R : (Fin m → ℝ) → Finset (Fin m)) :
    IsPValueMonotoneCard R ↔ ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ≤ q i) → #(R q) ≤ #(R p) := by
  unfold IsPValueMonotoneCard; rfl

/-- Set-level $p$-value monotone property restricted to valid $p$-value vectors in $[0, 1]^m$. -/
def IsPValueMonotoneSetOnIcc (R : (Fin m → ℝ) → Finset (Fin m)) : Prop :=
  ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, p i ≤ q i) → R q ⊆ R p

theorem isPValueMonotoneSetOnIcc_iff (R : (Fin m → ℝ) → Finset (Fin m)) :
    IsPValueMonotoneSetOnIcc R ↔
      ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, p i ≤ q i) → R q ⊆ R p := by
  unfold IsPValueMonotoneSetOnIcc; rfl

/-- Cardinality $p$-value monotone property restricted to valid $p$-value vectors in $[0, 1]^m$. -/
def IsPValueMonotoneCardOnIcc (R : (Fin m → ℝ) → Finset (Fin m)) : Prop :=
  ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, p i ≤ q i) → #(R q) ≤ #(R p)

theorem isPValueMonotoneCardOnIcc_iff (R : (Fin m → ℝ) → Finset (Fin m)) :
    IsPValueMonotoneCardOnIcc R ↔
      ∀ ⦃p q : Fin m → ℝ⦄, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, p i ≤ q i) → #(R q) ≤ #(R p) := by
  unfold IsPValueMonotoneCardOnIcc; rfl

theorem IsPValueMonotoneSet.isPValueMonotoneCard {R : (Fin m → ℝ) → Finset (Fin m)}
    (hR : IsPValueMonotoneSet R) : IsPValueMonotoneCard R := by
  rw [isPValueMonotoneSet_iff] at hR
  rw [isPValueMonotoneCard_iff]
  exact fun _ _ hpq ↦ Finset.card_le_card (hR hpq)

theorem IsPValueMonotoneSetOnIcc.isPValueMonotoneCardOnIcc {R : (Fin m → ℝ) → Finset (Fin m)}
    (hR : IsPValueMonotoneSetOnIcc R) : IsPValueMonotoneCardOnIcc R := by
  rw [isPValueMonotoneSetOnIcc_iff] at hR
  rw [isPValueMonotoneCardOnIcc_iff]
  exact fun _ _ hp hq hpq ↦ Finset.card_le_card (hR hp hq hpq)

theorem IsPValueMonotoneSet.isPValueMonotoneSetOnIcc {R : (Fin m → ℝ) → Finset (Fin m)}
    (hR : IsPValueMonotoneSet R) : IsPValueMonotoneSetOnIcc R := by
  rw [isPValueMonotoneSet_iff] at hR
  rw [isPValueMonotoneSetOnIcc_iff]
  exact fun _ _ _ _ hpq ↦ hR hpq

theorem IsPValueMonotoneCard.isPValueMonotoneCardOnIcc {R : (Fin m → ℝ) → Finset (Fin m)}
    (hR : IsPValueMonotoneCard R) : IsPValueMonotoneCardOnIcc R := by
  rw [isPValueMonotoneCard_iff] at hR
  rw [isPValueMonotoneCardOnIcc_iff]
  exact fun _ _ _ _ hpq ↦ hR hpq

/-- Lowering $p$-values never decreases the WHP local test indicator $\phi_I^{\mathrm{WHP}}$. -/
theorem whpLocalTest_antitone (w : Fin m → ℝ) (α : ℝ) {p q : Fin m → ℝ}
    (hpq : ∀ i, p i ≤ q i) (I : Finset (Fin m)) :
    whpLocalTest w α q I ≤ whpLocalTest w α p I := by
  rcases (Statistics.isLocalTestFamily_iff_eq_zero_or_one _).mp
      (isLocalTestFamily_whpLocalTest w α q) I with h0 | h1
  · omega
  · rcases (whpLocalTest_eq_one_iff w α q I).mp h1 with ⟨i, hi, hle⟩
    have hp : whpLocalTest w α p I = 1 :=
      (whpLocalTest_eq_one_iff w α p I).mpr ⟨i, hi, (hpq i).trans hle⟩
    omega

/-- WHP is set-monotone in the $p$-values (`IsPValueMonotoneSet`). -/
theorem isPValueMonotoneSet_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) :
    IsPValueMonotoneSet (whpRejectSet w α) := by
  rw [isPValueMonotoneSet_iff]
  intro p q hpq
  rw [← ctpRejectSet_whpLocalTest_eq_whpRejectSet hw hα q,
    ← ctpRejectSet_whpLocalTest_eq_whpRejectSet hw hα p]
  exact ctpRejectSet_mono (isLocalTestFamily_whpLocalTest w α p)
    (whpLocalTest_antitone w α hpq)

/-- WHP is cardinality $p$-value monotone (`IsPValueMonotoneCard`). -/
theorem isPValueMonotoneCard_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) :
    IsPValueMonotoneCard (whpRejectSet w α) :=
  (isPValueMonotoneSet_whpRejectSet hw hα).isPValueMonotoneCard

/-- WHP is set-monotone on valid $[0, 1]^m$ $p$-value vectors (`IsPValueMonotoneSetOnIcc`). -/
theorem isPValueMonotoneSetOnIcc_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) :
    IsPValueMonotoneSetOnIcc (whpRejectSet w α) :=
  (isPValueMonotoneSet_whpRejectSet hw hα).isPValueMonotoneSetOnIcc

/-- WHP is cardinality $p$-value monotone on valid $[0, 1]^m$ $p$-value vectors
(`IsPValueMonotoneCardOnIcc`). -/
theorem isPValueMonotoneCardOnIcc_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) :
    IsPValueMonotoneCardOnIcc (whpRejectSet w α) :=
  (isPValueMonotoneCard_whpRejectSet hw hα).isPValueMonotoneCardOnIcc

/-- The $p$-value vector $q = (0.015, 0.014, 0.3)$ obtained from `ex2PValue` by raising $p_0$ from
$0.01$ to $0.015$. Under $q$, hypothesis 1 has the smallest raw $p$-value
$0.014 \le \frac{2}{6} \cdot 0.05$ and is rejected by WAP, whereas lowering $q_0$ to
$p_0 = 0.01$ yields `ex2PValue` where WAP rejects nothing. -/
noncomputable def wapNonMonotonePValue : Fin 3 → ℝ := ![15 / 1000, 14 / 1000, 3 / 10]

theorem wapNonMonotonePValue_def :
    wapNonMonotonePValue = ![15 / 1000, 14 / 1000, 3 / 10] := by
  unfold wapNonMonotonePValue; rfl

theorem ex2PValue_mem_Icc (i : Fin 3) : ex2PValue i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp only [ex2PValue_def, Set.mem_Icc] <;> norm_num

theorem wapNonMonotonePValue_mem_Icc (i : Fin 3) :
    wapNonMonotonePValue i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp only [wapNonMonotonePValue_def, Set.mem_Icc] <;> norm_num

theorem ex2PValue_le_wapNonMonotonePValue (i : Fin 3) :
    ex2PValue i ≤ wapNonMonotonePValue i := by
  fin_cases i <;> norm_num [ex2PValue_def, wapNonMonotonePValue_def]

theorem rawSort_wapNonMonotonePValue :
    rawSort wapNonMonotonePValue = Equiv.swap (0 : Fin 3) (1 : Fin 3) := by
  symm
  refine eq_rawSort_of_monotone_of_injective ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [wapNonMonotonePValue_def, Equiv.swap_apply_def]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [wapNonMonotonePValue_def]

theorem one_mem_wapRejectSet_wapNonMonotonePValue :
    (1 : Fin 3) ∈ wapRejectSet ex1Weight ex2Alpha wapNonMonotonePValue := by
  rw [mem_wapRejectSet_iff, rawSort_wapNonMonotonePValue]
  intro j hj
  fin_cases j <;> try (simp at hj; done)
  rw [wapCriticalValue_apply, tailWeightSum_ex1Weight_swap01]
  norm_num [ex1Weight_def, ex2Alpha_def, wapNonMonotonePValue_def, Equiv.swap_apply_def]

/-- The WAP local test at $I = \{0, 1, 2\}$ is not antitone in the $p$-values: lowering
`wapNonMonotonePValue` to `ex2PValue` flips `wapLocalTest` on `Finset.univ` from $1$ to $0$. -/
theorem not_antitone_wapLocalTest :
    (∀ i : Fin 3, ex2PValue i ≤ wapNonMonotonePValue i) ∧
      wapLocalTest ex1Weight ex2Alpha wapNonMonotonePValue Finset.univ = 1 ∧
      wapLocalTest ex1Weight ex2Alpha ex2PValue Finset.univ = 0 := by
  refine ⟨ex2PValue_le_wapNonMonotonePValue, ?_, ?_⟩
  · have h1 := one_mem_wapRejectSet_wapNonMonotonePValue
    rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet ex1Weight_pos ex2Alpha_pos.le,
      mem_ctpRejectSet_iff] at h1
    exact h1 Finset.univ (Finset.mem_univ _)
  · have h0 : (0 : Fin 3) ∉ wapRejectSet ex1Weight ex2Alpha ex2PValue := by
      rw [wapRejectSet_ex2]
      exact Finset.notMem_empty 0
    rw [mem_wapRejectSet_iff, rawSort_ex2PValue] at h0
    push Not at h0
    rcases h0 with ⟨j, hj, hgt⟩
    have hj0 : j = 0 := Fin.le_zero_iff.mp hj
    subst hj0
    rw [wapCriticalValue_apply, tailWeightSum_ex1Weight_refl] at hgt
    have huniv : (Finset.univ : Finset (Fin 3)) =
        upperRankSet (rawSort ex2PValue) 0 := by
      ext x
      simp [rawSort_ex2PValue]
    have hnot1 : wapLocalTest ex1Weight ex2Alpha ex2PValue Finset.univ ≠ 1 := by
      rw [Ne, wapLocalTest_apply, huniv, wapLocalTestWithPerm_upperRankSet_eq_one_iff,
        rawSort_ex2PValue, wapCriticalValue_apply, tailWeightSum_ex1Weight_refl]
      exact not_le_of_gt hgt
    have h01 := (Statistics.isLocalTestFamily_iff_eq_zero_or_one _).mp
      (isLocalTestFamily_wapLocalTest ex1Weight ex2Alpha ex2PValue) Finset.univ
    omega

/-- WAP violates cardinality $p$-value monotonicity even on $[0, 1]$-valued $p$-value vectors
(`IsPValueMonotoneCardOnIcc`). -/
theorem not_isPValueMonotoneCardOnIcc_wapRejectSet :
    ¬ IsPValueMonotoneCardOnIcc (wapRejectSet ex1Weight ex2Alpha) := by
  intro hmono
  rw [isPValueMonotoneCardOnIcc_iff] at hmono
  have hle := hmono ex2PValue_mem_Icc wapNonMonotonePValue_mem_Icc
    ex2PValue_le_wapNonMonotonePValue
  rw [wapRejectSet_ex2, Finset.card_empty] at hle
  have hpos : 0 < #(wapRejectSet ex1Weight ex2Alpha wapNonMonotonePValue) :=
    Finset.card_pos.mpr ⟨1, one_mem_wapRejectSet_wapNonMonotonePValue⟩
  omega

/-- WAP violates set-level $p$-value monotonicity even on $[0, 1]$-valued $p$-value vectors
(`IsPValueMonotoneSetOnIcc`). -/
theorem not_isPValueMonotoneSetOnIcc_wapRejectSet :
    ¬ IsPValueMonotoneSetOnIcc (wapRejectSet ex1Weight ex2Alpha) :=
  fun h ↦ not_isPValueMonotoneCardOnIcc_wapRejectSet h.isPValueMonotoneCardOnIcc

/-- WAP violates cardinality $p$-value monotonicity (`IsPValueMonotoneCard`). -/
theorem not_isPValueMonotoneCard_wapRejectSet :
    ¬ IsPValueMonotoneCard (wapRejectSet ex1Weight ex2Alpha) :=
  fun h ↦ not_isPValueMonotoneCardOnIcc_wapRejectSet h.isPValueMonotoneCardOnIcc

/-- WAP violates set-level $p$-value monotonicity (`IsPValueMonotoneSet`). -/
theorem not_isPValueMonotoneSet_wapRejectSet :
    ¬ IsPValueMonotoneSet (wapRejectSet ex1Weight ex2Alpha) :=
  fun h ↦ not_isPValueMonotoneSetOnIcc_wapRejectSet h.isPValueMonotoneSetOnIcc

/-! ### Closed Testing Monotonicity Condition -/

/-- A family of intersection-specific critical values $\alpha_i(I)$ ($I \subseteq M, i \in I$)
satisfies the Hommel et al. (2007) monotonicity inequality if $\alpha_i(I) \le \alpha_i(J)$
whenever $i \in J \subseteq I$. -/
def SatisfiesMonotonicityCondition (αCrit : Finset (Fin m) → Fin m → ℝ) : Prop :=
  ∀ ⦃I J : Finset (Fin m)⦄, J ⊆ I → ∀ i ∈ J, αCrit I i ≤ αCrit J i

theorem satisfiesMonotonicityCondition_iff (αCrit : Finset (Fin m) → Fin m → ℝ) :
    SatisfiesMonotonicityCondition αCrit ↔
      ∀ ⦃I J : Finset (Fin m)⦄, J ⊆ I → ∀ i ∈ J, αCrit I i ≤ αCrit J i := by
  unfold SatisfiesMonotonicityCondition; rfl

/-- Full closed testing monotonicity condition (Hommel et al. 2007): intersection-specific
critical values $\alpha_i(I)$ ($i \in I \subseteq M$) satisfy the budget constraint
$\sum_{i \in I} \alpha_i(I) \le \alpha$ for all $I \subseteq M$ and the monotonicity inequality
$\alpha_i(I) \le \alpha_i(J)$ for all $i \in J \subset I \subseteq M$. -/
def IsMonotoneIntersectionCritical (α : ℝ) (αCrit : Finset (Fin m) → Fin m → ℝ) : Prop :=
  (∀ I : Finset (Fin m), ∑ i ∈ I, αCrit I i ≤ α) ∧
    (∀ ⦃I J : Finset (Fin m)⦄, J ⊂ I → ∀ i ∈ J, αCrit I i ≤ αCrit J i)

theorem isMonotoneIntersectionCritical_iff (α : ℝ)
    (αCrit : Finset (Fin m) → Fin m → ℝ) :
    IsMonotoneIntersectionCritical α αCrit ↔
      (∀ I : Finset (Fin m), ∑ i ∈ I, αCrit I i ≤ α) ∧
        (∀ ⦃I J : Finset (Fin m)⦄, J ⊆ I → ∀ i ∈ J, αCrit I i ≤ αCrit J i) := by
  unfold IsMonotoneIntersectionCritical
  refine and_congr_right fun _ ↦ ⟨fun h I J hJI i hiJ ↦ ?_, fun h I J hJI i hiJ ↦ ?_⟩
  · rcases eq_or_ssubset_of_subset hJI with rfl | hss
    · exact le_rfl
    · exact h hss i hiJ
  · exact h hJI.subset i hiJ

theorem isMonotoneIntersectionCritical_iff_satisfiesMonotonicityCondition (α : ℝ)
    (αCrit : Finset (Fin m) → Fin m → ℝ) :
    IsMonotoneIntersectionCritical α αCrit ↔
      (∀ I : Finset (Fin m), ∑ i ∈ I, αCrit I i ≤ α) ∧
        SatisfiesMonotonicityCondition αCrit := by
  rw [isMonotoneIntersectionCritical_iff, satisfiesMonotonicityCondition_iff]

/-- The intersection-specific critical values
$\alpha_i^{\mathrm{WHP}}(I) = \frac{w_i}{\sum_{l \in I} w_l} \alpha$ ($i \in I$) of WHP's closed
testing representation (and $0$ outside $I$). -/
noncomputable def whpIntersectionCritical (w : Fin m → ℝ) (α : ℝ)
    (I : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ I then (w i / ∑ l ∈ I, w l) * α else 0

theorem whpIntersectionCritical_def (w : Fin m → ℝ) (α : ℝ)
    (I : Finset (Fin m)) (i : Fin m) :
    whpIntersectionCritical w α I i =
      if i ∈ I then (w i / ∑ l ∈ I, w l) * α else 0 := by
  unfold whpIntersectionCritical; rfl

@[simp]
theorem whpIntersectionCritical_of_mem (w : Fin m → ℝ) (α : ℝ)
    {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) :
    whpIntersectionCritical w α I i = (w i / ∑ l ∈ I, w l) * α := by
  unfold whpIntersectionCritical
  exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim

@[simp]
theorem whpIntersectionCritical_of_notMem (w : Fin m → ℝ) (α : ℝ)
    {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I) :
    whpIntersectionCritical w α I i = 0 := by
  unfold whpIntersectionCritical
  exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim

theorem whpLocalTest_eq_one_iff_whpIntersectionCritical (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) :
    whpLocalTest w α p I = 1 ↔ ∃ i ∈ I, p i ≤ whpIntersectionCritical w α I i := by
  rw [whpLocalTest_eq_one_iff]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  rw [whpIntersectionCritical_of_mem w α hi]

/-- Budget condition for WHP's intersection-specific critical values:
$\sum_{i \in I} \alpha_i^{\mathrm{WHP}}(I) \le \alpha$. -/
theorem sum_whpIntersectionCritical_le {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (I : Finset (Fin m)) :
    ∑ i ∈ I, whpIntersectionCritical w α I i ≤ α := by
  have heq : ∑ i ∈ I, whpIntersectionCritical w α I i =
      ∑ i ∈ I, (w i / ∑ l ∈ I, w l) * α :=
    Finset.sum_congr rfl fun i hi ↦ whpIntersectionCritical_of_mem w α hi
  rw [heq]
  by_cases hI : I.Nonempty
  · exact (sum_weight_div_sum_mul_alpha hw α hI).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.sum_empty]
    exact hα

/-- WHP's intersection-specific critical values satisfy `SatisfiesMonotonicityCondition`. -/
theorem satisfiesMonotonicityCondition_whpIntersectionCritical
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) :
    SatisfiesMonotonicityCondition (whpIntersectionCritical w α) := by
  rw [satisfiesMonotonicityCondition_iff]
  intro I J hJI i hiJ
  have hiI : i ∈ I := hJI hiJ
  rw [whpIntersectionCritical_of_mem w α hiI, whpIntersectionCritical_of_mem w α hiJ]
  have hsumJ_pos : 0 < ∑ l ∈ J, w l := Finset.sum_pos (fun l _ ↦ hw l) ⟨i, hiJ⟩
  have hsum_le : ∑ l ∈ J, w l ≤ ∑ l ∈ I, w l :=
    Finset.sum_le_sum_of_subset_of_nonneg hJI (fun l _ _ ↦ (hw l).le)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (hw i).le hsumJ_pos hsum_le) hα

/-- WHP's intersection-specific critical values satisfy the full closed testing monotonicity
condition (`IsMonotoneIntersectionCritical`, including both the $\alpha$-budget constraint and
subset monotonicity). -/
theorem isMonotoneIntersectionCritical_whpIntersectionCritical
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) :
    IsMonotoneIntersectionCritical α (whpIntersectionCritical w α) :=
  (isMonotoneIntersectionCritical_iff_satisfiesMonotonicityCondition α
    (whpIntersectionCritical w α)).mpr
    ⟨sum_whpIntersectionCritical_le hw hα,
      satisfiesMonotonicityCondition_whpIntersectionCritical hw hα⟩

/-- Unlike WHP, the WAP local test cannot be represented by any data-independent intersection
critical values $\alpha_i(I)$ even when restricting to $[0, 1]$-valued $p$-value vectors (since its
rejection decision is non-monotone in $p$). -/
theorem wapLocalTest_not_representable_by_intersectionCritical :
    ¬ ∃ αCrit : Finset (Fin 3) → Fin 3 → ℝ,
      ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Set.Icc 0 1) → ∀ I,
        wapLocalTest ex1Weight ex2Alpha p I = 1 ↔ ∃ i ∈ I, p i ≤ αCrit I i := by
  rintro ⟨αCrit, hrep⟩
  obtain ⟨hle, hq1, hp0⟩ := not_antitone_wapLocalTest
  rcases (hrep wapNonMonotonePValue wapNonMonotonePValue_mem_Icc Finset.univ).mp hq1 with
    ⟨i, hi, hiq⟩
  have hip : wapLocalTest ex1Weight ex2Alpha ex2PValue Finset.univ = 1 :=
    (hrep ex2PValue ex2PValue_mem_Icc Finset.univ).mpr ⟨i, hi, (hle i).trans hiq⟩
  omega

/-- Passing from $I = \{0, 1, 2\}$ to the subset $J = \{0, 2\} \subset I$ under
`wapNonMonotonePValue` causes the WAP local test threshold $\frac{w_{(1)}^I}{\sum_{l \in I} w_l}
\alpha$ to drop from $\frac{2}{6}\alpha$ to $\frac{1}{4}\alpha$, so that $\phi_I = 1$ while
$\phi_J = 0$. -/
theorem wapLocalTest_superset_eq_one_and_subset_eq_zero :
    ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ ∧
      wapLocalTest ex1Weight ex2Alpha wapNonMonotonePValue Finset.univ = 1 ∧
      wapLocalTest ex1Weight ex2Alpha wapNonMonotonePValue {0, 2} = 0 := by
  refine ⟨Finset.subset_univ _, not_antitone_wapLocalTest.2.1, ?_⟩
  have hne : ({0, 2} : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hmin : minElemIn (rawSort wapNonMonotonePValue) {0, 2} hne = 0 := by
    have hmem := minElemIn_mem (rawSort wapNonMonotonePValue) {0, 2} hne
    have hle0 := minRankIn_le_symm (rawSort wapNonMonotonePValue) {0, 2} hne
      (Finset.mem_insert_self _ _)
    rw [← symm_minElemIn] at hle0
    rcases Finset.mem_insert.mp hmem with h0 | h2
    · exact h0
    · exfalso
      have h2' := Finset.mem_singleton.mp h2
      rw [h2', rawSort_wapNonMonotonePValue] at hle0
      simp [Equiv.swap_apply_def] at hle0
  have hnot1 : wapLocalTest ex1Weight ex2Alpha wapNonMonotonePValue {0, 2} ≠ 1 := by
    rw [Ne, wapLocalTest_eq_one_iff]
    rintro ⟨hI, hle⟩
    rw [hmin] at hle
    have hsum : ∑ l ∈ ({0, 2} : Finset (Fin 3)), ex1Weight l = 4 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [ex1Weight_def]
    rw [hsum] at hle
    norm_num [ex1Weight_def, ex2Alpha_def, wapNonMonotonePValue_def] at hle
  have h01 := (Statistics.isLocalTestFamily_iff_eq_zero_or_one _).mp
    (isLocalTestFamily_wapLocalTest ex1Weight ex2Alpha wapNonMonotonePValue) {0, 2}
  omega

/-! ### Consonance -/

/-- A closed testing procedure with local test family $\phi$ is *consonant* (Gabriel 1969) if
whenever a nonempty intersection hypothesis $H_I$ is rejected by the CTP ($\phi_S = 1$ for all
$S \supseteq I$), at least one of its elementary component hypotheses $H_i$ ($i \in I$) is rejected
by the CTP ($i \in \mathrm{ctpRejectSet}\,\phi$). -/
def IsConsonant (φ : Finset (Fin m) → ℕ) : Prop :=
  ∀ I : Finset (Fin m), I.Nonempty → ctpRejectsIntersection φ I →
    ∃ i ∈ I, i ∈ ctpRejectSet φ

theorem isConsonant_iff (φ : Finset (Fin m) → ℕ) :
    IsConsonant φ ↔
      ∀ I : Finset (Fin m), I.Nonempty → ctpRejectsIntersection φ I →
        ∃ i ∈ I, i ∈ ctpRejectSet φ := by
  unfold IsConsonant; rfl

/-- Core lemma for consonance: if $H_I$ is rejected by the CTP with local tests
`wapLocalTestWithPerm w α p σ`, then the minimum-rank element
$i_0 = \mathrm{minElemIn}\,\sigma\,I\,hI \in I$ satisfies $\phi_J = 1$ for every subset
$J \ni i_0$ (both when $J \subseteq I$ and when $J \not\subseteq I$ via $S = I \cup J$). -/
theorem wapLocalTestWithPerm_eq_one_of_ctpRejectsIntersection
    {w : Fin m → ℝ} (hw : ∀ l, 0 < w l) {α : ℝ} (hα : 0 ≤ α)
    (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    {I : Finset (Fin m)} (hI : I.Nonempty)
    (hrej : ctpRejectsIntersection (wapLocalTestWithPerm w α p σ) I)
    {J : Finset (Fin m)} (hi₀J : minElemIn σ I hI ∈ J) :
    wapLocalTestWithPerm w α p σ J = 1 := by
  classical
  set i₀ := minElemIn σ I hI
  set S := I ∪ J
  have hJ : J.Nonempty := ⟨i₀, hi₀J⟩
  have hS : S.Nonempty := hI.mono Finset.subset_union_left
  have hIS : I ⊆ S := Finset.subset_union_left
  have hJS : J ⊆ S := Finset.subset_union_right
  have hφS : wapLocalTestWithPerm w α p σ S = 1 :=
    (ctpRejectsIntersection_iff _ _).mp hrej S hIS
  rcases (wapLocalTestWithPerm_eq_one_iff w α p σ S).mp hφS with ⟨_, hleS⟩
  have hrankSJ : minRankIn σ S hS = minRankIn σ J hJ := by
    apply le_antisymm (minRankIn_anti hJ hS hJS)
    have hmemS : minElemIn σ S hS ∈ S := minElemIn_mem σ S hS
    rcases Finset.mem_union.mp hmemS with hmemI | hmemJ
    · have h1 := (symm_minElemIn σ I hI) ▸ minRankIn_le_symm σ J hJ hi₀J
      have h2 := (symm_minElemIn σ S hS) ▸ minRankIn_le_symm σ I hI hmemI
      exact h1.trans h2
    · exact (symm_minElemIn σ S hS) ▸ minRankIn_le_symm σ J hJ hmemJ
  have helemSJ : minElemIn σ S hS = minElemIn σ J hJ := by
    rw [minElemIn_def, minElemIn_def, hrankSJ]
  have hsumJ_pos : 0 < ∑ l ∈ J, w l := Finset.sum_pos (fun l _ ↦ hw l) hJ
  have hsum_le : ∑ l ∈ J, w l ≤ ∑ l ∈ S, w l :=
    Finset.sum_le_sum_of_subset_of_nonneg hJS (fun l _ _ ↦ (hw l).le)
  have hdiv :
      (w (minElemIn σ J hJ) / ∑ l ∈ S, w l) * α ≤
        (w (minElemIn σ J hJ) / ∑ l ∈ J, w l) * α :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (hw (minElemIn σ J hJ)).le hsumJ_pos hsum_le) hα
  rw [helemSJ] at hleS
  exact (wapLocalTestWithPerm_eq_one_iff w α p σ J).mpr ⟨hJ, hleS.trans hdiv⟩

/-- Consonance of `wapLocalTestWithPerm` along any ordering permutation $\sigma$. -/
theorem isConsonant_wapLocalTestWithPerm {w : Fin m → ℝ} (hw : ∀ l, 0 < w l)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    IsConsonant (wapLocalTestWithPerm w α p σ) := by
  rw [isConsonant_iff]
  intro I hI hrej
  refine ⟨minElemIn σ I hI, minElemIn_mem σ I hI, ?_⟩
  rw [mem_ctpRejectSet_iff]
  intro J hi₀J
  exact wapLocalTestWithPerm_eq_one_of_ctpRejectsIntersection hw hα p σ hI hrej hi₀J

/-- The closed testing procedure corresponding to WAP (`wapLocalTest`) is consonant. -/
theorem isConsonant_wapLocalTest {w : Fin m → ℝ} (hw : ∀ l, 0 < w l)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    IsConsonant (wapLocalTest w α p) := by
  rw [wapLocalTest_def]
  exact isConsonant_wapLocalTestWithPerm hw hα p (rawSort p)

/-- The closed testing procedure corresponding to WHP (`whpLocalTest`) is consonant. -/
theorem isConsonant_whpLocalTest {w : Fin m → ℝ} (hw : ∀ l, 0 < w l)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    IsConsonant (whpLocalTest w α p) := by
  have hfun : whpLocalTest w α p = wapLocalTestWithPerm w α p (weightedSort w p) :=
    funext (whpLocalTest_eq_wapLocalTestWithPerm_weightedSort hw α p)
  rw [hfun]
  exact isConsonant_wapLocalTestWithPerm hw hα p (weightedSort w p)

end Papers.arxiv_2604_20016
