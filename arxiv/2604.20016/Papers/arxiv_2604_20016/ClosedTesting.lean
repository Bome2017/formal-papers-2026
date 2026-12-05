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

public import PaperLib.Statistics.MultipleTesting.ClosedTesting
public import Papers.arxiv_2604_20016.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Underlying Closed Testing Procedures, Dominance, and Examples

Formalizes Section 3 (`\label{ctps}`) and Section 10.1 (`\label{append}`) of Li and Guo,
*Weighted Holm Procedures: Theory, Properties, and Recommendations* (`arXiv:2604.20016v1`):

## Main declarations

- Closed testing predicates and `Statistics.closedTestingBound` bridges: `ctpRejectsIntersection`,
  `ctpRejectSet`, `ctpRejectSet_mono`, `localTest_eq_one_of_ctpRejectSet_inter_nonempty`,
  `fwerOnNulls_ctpRejectSet_le`, `fwerOnNulls_ctpRejectSet_le_of_nonempty`.
- WAP and WHP local tests and closed testing equivalences: `wapLocalTestWithPerm`,
  `wapLocalTest`, `wapLocalTestWithPerm_eq_one_of_upperRankSet`,
  `ctpRejectSet_wapLocalTestWithPerm_eq`, `ctpRejectSet_wapLocalTest_eq_wapRejectSet`,
  `whpLocalTest`, `whpLocalTest_eq_wapLocalTestWithPerm_of_monotone`,
  `whpLocalTest_eq_wapLocalTestWithPerm_weightedSort`, `ctpRejectSet_whpLocalTest_eq_whpRejectSet`.
- Dominance, Type I error validity, and FWER control: `wapLocalTestWithPerm_le_whpLocalTest`,
  `wapLocalTest_le_whpLocalTest`, `whpLocalTest_prob_le_sum`, `wapLocalTest_prob_le_sum`,
  `whpLocalTest_prob_le_alpha`, `wapLocalTest_prob_le_alpha`, `fwerOnNulls_whpRejectSet_le`,
  `fwer_whpRejectSet_le`, `fwerOnNulls_wapRejectSet_le`, `fwer_wapRejectSet_le`,
  `wapRejectSet_subset_whpRejectSet`, `card_wapRejectSet_le_card_whpRejectSet`,
  `whpRejectSet_eq_wapRejectSet_of_monotone_rawSort`.
- Illustrative examples: `ex1Weight`, `ex1PValue`, `whpRejectSet_ex1_eq_wapRejectSet`,
  `ex2Alpha`, `ex2PValue`, `wapRejectSet_ex2`, `whpRejectSet_ex2`,
  `wapRejectSet_ssubset_whpRejectSet_ex2`, `card_wapRejectSet_lt_card_whpRejectSet_ex2`.

## Source correspondence

From `WHP_R1.tex`:
- Section 3.1 (`\label{ctps}`, lines 185–225) & Section 10.1 (`\label{append}`, lines 710–749):
  WAP local test `\eqref{waplocal}`, Step 1 (`wapLocalTestWithPerm_eq_one_of_upperRankSet`),
  Step 2 (`ctpRejectSet_wapLocalTestWithPerm_eq`), Proposition 3.1 (`\label{eqwap}`,
  `ctpRejectSet_wapLocalTest_eq_wapRejectSet`), Equations (201–204)
  (`wapLocalTest_prob_le_sum`, `wapLocalTest_prob_le_alpha`), FWER control
  (`fwerOnNulls_wapRejectSet_le`, `fwer_wapRejectSet_le`); WHP local test `\eqref{whplocal}`,
  Proposition 3.2 (`\label{eqwhp}`, line 749, `ctpRejectSet_whpLocalTest_eq_whpRejectSet`),
  Equations (218–220) (`whpLocalTest_prob_le_sum`, `whpLocalTest_prob_le_alpha`), and FWER control
  (`fwerOnNulls_whpRejectSet_le`, `fwer_whpRejectSet_le`).
- Section 3.2 (`\label{thm1}`, lines 227–255): Theorem 3.1 (`wapLocalTest_le_whpLocalTest`,
  `wapRejectSet_subset_whpRejectSet`, `card_wapRejectSet_le_card_whpRejectSet`) and Remark 3.1
  (`whpRejectSet_eq_wapRejectSet_of_monotone_rawSort`).
- Section 3.3 (`\label{ex1}`, `\label{ex2}`, lines 247, 289–302): Example 3.1 (`ex1Weight`,
  `ex1PValue`, `weightedPValue_ex1`, `whpRejectSet_ex1_eq_wapRejectSet`) and Example 3.2
  (`ex2Alpha`, `ex2PValue`, `weightedPValue_ex2`, `wapRejectSet_ex2`, `whpRejectSet_ex2`,
  `wapRejectSet_ssubset_whpRejectSet_ex2`, `card_wapRejectSet_lt_card_whpRejectSet_ex2`).
-/

public section

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### Closed Testing Framework and Bridge to `Statistics.closedTestingBound` -/

/-- A closed testing procedure with binary local test family
$\phi : \mathrm{Finset}\,(\mathrm{Fin}\,m) \to \mathbb{N}$ rejects the intersection hypothesis
$H_I$ if and only if $\phi_S = 1$ for every superset $S \supseteq I$. -/
def ctpRejectsIntersection (φ : Finset (Fin m) → ℕ) (I : Finset (Fin m)) : Prop :=
  ∀ S : Finset (Fin m), I ⊆ S → φ S = 1

theorem ctpRejectsIntersection_def (φ : Finset (Fin m) → ℕ) (I : Finset (Fin m)) :
    ctpRejectsIntersection φ I ↔ ∀ S : Finset (Fin m), I ⊆ S → φ S = 1 := by
  unfold ctpRejectsIntersection; rfl

@[simp]
theorem ctpRejectsIntersection_iff (φ : Finset (Fin m) → ℕ) (I : Finset (Fin m)) :
    ctpRejectsIntersection φ I ↔ ∀ S : Finset (Fin m), I ⊆ S → φ S = 1 := by
  unfold ctpRejectsIntersection; rfl

/-- The elementary-hypothesis rejection set of the closed testing procedure with local test family
$\phi$: rejects $H_i$ if and only if $\phi_I = 1$ for all $I \ni i$. -/
noncomputable def ctpRejectSet (φ : Finset (Fin m) → ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ I : Finset (Fin m), i ∈ I → φ I = 1

@[simp]
theorem mem_ctpRejectSet_iff (φ : Finset (Fin m) → ℕ) (i : Fin m) :
    i ∈ ctpRejectSet φ ↔ ∀ I : Finset (Fin m), i ∈ I → φ I = 1 := by
  classical
  unfold ctpRejectSet
  simp [Finset.mem_filter]

theorem mem_ctpRejectSet_iff_ctpRejectsIntersection (φ : Finset (Fin m) → ℕ) (i : Fin m) :
    i ∈ ctpRejectSet φ ↔ ctpRejectsIntersection φ {i} := by
  simp [ctpRejectsIntersection_iff]

theorem mem_ctpRejectSet_iff_supersetFinset (φ : Finset (Fin m) → ℕ) (i : Fin m) :
    i ∈ ctpRejectSet φ ↔ ∀ U ∈ Statistics.supersetFinset ({i} : Finset (Fin m)), φ U = 1 := by
  simp [Statistics.mem_supersetFinset_iff]

theorem IsLocalTestFamily.mem_ctpRejectSet_iff_inf'_eq_one {φ : Finset (Fin m) → ℕ}
    (hφ : Statistics.IsLocalTestFamily φ) (i : Fin m) :
    i ∈ ctpRejectSet φ ↔
      (Statistics.supersetFinset ({i} : Finset (Fin m))).inf'
        (Statistics.supersetFinset_nonempty ({i} : Finset (Fin m))) φ = 1 := by
  rw [hφ.inf'_supersetFinset_eq_one_iff]
  simp

theorem closedTestingBound_singleton_eq_zero_iff (φ : Finset (Fin m) → ℕ) (i : Fin m) :
    Statistics.closedTestingBound φ {i} = 0 ↔ ∀ U : Finset (Fin m), i ∈ U → φ U ≠ 0 := by
  rw [← Nat.le_zero, Statistics.closedTestingBound_le_iff]
  refine ⟨fun h U hiU hφU ↦ ?_, fun h A hAi ⟨U, hAU, hφU⟩ ↦ ?_⟩
  · simpa using h {i} Finset.Subset.rfl ⟨U, Finset.singleton_subset_iff.mpr hiU, hφU⟩
  · rcases Finset.subset_singleton_iff.mp hAi with rfl | rfl
    · simp
    · exact absurd hφU (h U (Finset.singleton_subset_iff.mp hAU))

theorem IsLocalTestFamily.mem_ctpRejectSet_iff_closedTestingBound_singleton_eq_zero
    {φ : Finset (Fin m) → ℕ} (hφ : Statistics.IsLocalTestFamily φ) (i : Fin m) :
    i ∈ ctpRejectSet φ ↔ Statistics.closedTestingBound φ {i} = 0 := by
  rw [mem_ctpRejectSet_iff, closedTestingBound_singleton_eq_zero_iff]
  refine forall₂_congr fun U _ ↦ ?_
  have h01 := (Statistics.isLocalTestFamily_iff_eq_zero_or_one φ).mp hφ U
  omega

theorem mem_ctpRejectSet_iff_closedTestingBound_singleton_eq_zero
    {φ : Finset (Fin m) → ℕ} (hφ : Statistics.IsLocalTestFamily φ) (i : Fin m) :
    i ∈ ctpRejectSet φ ↔ Statistics.closedTestingBound φ {i} = 0 :=
  IsLocalTestFamily.mem_ctpRejectSet_iff_closedTestingBound_singleton_eq_zero hφ i

/-- Pointwise dominance of local tests $\phi_1 \le \phi_2$ implies inclusion of the resulting closed
testing rejection sets. -/
theorem ctpRejectSet_mono {φ₁ φ₂ : Finset (Fin m) → ℕ}
    (hφ₂ : Statistics.IsLocalTestFamily φ₂) (hle : ∀ I, φ₁ I ≤ φ₂ I) :
    ctpRejectSet φ₁ ⊆ ctpRejectSet φ₂ := by
  intro i hi
  rw [mem_ctpRejectSet_iff] at hi ⊢
  intro I hiI
  exact le_antisymm (hφ₂ I) ((hi I hiI) ▸ hle I)

/-- Deterministic closure principle: if the closed testing procedure makes at least one false
rejection in $I_0$, then the local test at $I_0$ itself must reject ($\phi_{I_0} = 1$). -/
theorem localTest_eq_one_of_ctpRejectSet_inter_nonempty {φ : Finset (Fin m) → ℕ}
    {I₀ : Finset (Fin m)} (h : (ctpRejectSet φ ∩ I₀).Nonempty) :
    φ I₀ = 1 := by
  rcases h with ⟨i, hi⟩
  rw [Finset.mem_inter, mem_ctpRejectSet_iff] at hi
  exact hi.1 I₀ hi.2

/-- Closure principle for FWER control: for any finite measure $\mu$ and true-null index set $I_0$,
the FWER of `ctpRejectSet (φ ω)` is at most the rejection probability
$\mu.\mathrm{real}\{\omega \mid \phi(\omega)_{I_0} = 1\}$ of the local test at $I_0$. -/
theorem fwerOnNulls_ctpRejectSet_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] (I₀ : Finset (Fin m))
    (φ : 𝒳 → Finset (Fin m) → ℕ) :
    fwerOnNulls I₀ μ (fun ω ↦ ctpRejectSet (φ ω)) ≤ μ.real {ω | φ ω I₀ = 1} := by
  rw [fwerOnNulls_def]
  exact measureReal_mono fun _ hω ↦ localTest_eq_one_of_ctpRejectSet_inter_nonempty hω

/-- Closure principle at level $\alpha$: if the local test at $I_0$ has Type I error rate at most
$\alpha$ whenever $I_0$ is nonempty (and $\alpha \ge 0$), then the closed testing procedure controls
$\mathrm{FWER}$ at level $\alpha$. -/
theorem fwerOnNulls_ctpRejectSet_le_of_nonempty {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] (I₀ : Finset (Fin m))
    (φ : 𝒳 → Finset (Fin m) → ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (hlocal : I₀.Nonempty → μ.real {ω | φ ω I₀ = 1} ≤ α) :
    fwerOnNulls I₀ μ (fun ω ↦ ctpRejectSet (φ ω)) ≤ α := by
  by_cases hI₀ : I₀.Nonempty
  · exact (fwerOnNulls_ctpRejectSet_le I₀ φ).trans (hlocal hI₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI₀, fwerOnNulls_empty]
    exact hα0

/-! ### WAP Local Tests and Closed Testing Equivalence -/

/-- The WAP local test parameterized by an ordering permutation $\sigma$: rejects
$H_I$ ($\phi_I = 1$) if $I$ is nonempty and $P_{(1)}^I \le \frac{w_{(1)}^I}{\sum_{l \in I} w_l}
\alpha$ where $(1)^I = \mathrm{minElemIn}\,\sigma\,I\,hI$. -/
noncomputable def wapLocalTestWithPerm (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) : ℕ := by
  classical
  exact if hI : I.Nonempty then
    if p (minElemIn σ I hI) ≤ (w (minElemIn σ I hI) / ∑ l ∈ I, w l) * α then 1 else 0
  else 0

/-- The canonical WAP local test using raw $p$-value ordering $\sigma = \mathrm{rawSort}\,p$. -/
noncomputable def wapLocalTest (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) : ℕ :=
  wapLocalTestWithPerm w α p (rawSort p) I

theorem wapLocalTest_def (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    wapLocalTest w α p = wapLocalTestWithPerm w α p (rawSort p) := by
  unfold wapLocalTest; rfl

@[simp]
theorem wapLocalTest_apply (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) (I : Finset (Fin m)) :
    wapLocalTest w α p I = wapLocalTestWithPerm w α p (rawSort p) I := by
  unfold wapLocalTest; rfl

@[simp]
theorem wapLocalTestWithPerm_empty (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    wapLocalTestWithPerm w α p σ ∅ = 0 := by
  classical unfold wapLocalTestWithPerm; simp

theorem wapLocalTest_empty (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    wapLocalTest w α p ∅ = 0 := by
  simp [wapLocalTest_apply]

theorem isLocalTestFamily_wapLocalTestWithPerm (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    Statistics.IsLocalTestFamily (wapLocalTestWithPerm w α p σ) := by
  intro I; classical unfold wapLocalTestWithPerm; split_ifs <;> omega

theorem isLocalTestFamily_wapLocalTest (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    Statistics.IsLocalTestFamily (wapLocalTest w α p) :=
  isLocalTestFamily_wapLocalTestWithPerm w α p (rawSort p)

theorem wapLocalTestWithPerm_eq_one_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) :
    wapLocalTestWithPerm w α p σ I = 1 ↔
      ∃ hI : I.Nonempty,
        p (minElemIn σ I hI) ≤ (w (minElemIn σ I hI) / ∑ l ∈ I, w l) * α := by
  classical unfold wapLocalTestWithPerm
  by_cases hI : I.Nonempty <;> simp [hI]

theorem wapLocalTest_eq_one_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) :
    wapLocalTest w α p I = 1 ↔
      ∃ hI : I.Nonempty,
        p (minElemIn (rawSort p) I hI) ≤
          (w (minElemIn (rawSort p) I hI) / ∑ l ∈ I, w l) * α :=
  wapLocalTestWithPerm_eq_one_iff w α p (rawSort p) I

theorem wapLocalTestWithPerm_upperRankSet_eq_one_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    wapLocalTestWithPerm w α p σ (upperRankSet σ i) = 1 ↔
      p (σ i) ≤ wapCriticalValue w α σ i := by
  rw [wapLocalTestWithPerm_eq_one_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hle ↦ ⟨upperRankSet_nonempty σ i, ?_⟩⟩
  · simpa [minElemIn_upperRankSet, sum_upperRankSet_eq_tailWeightSum, wapCriticalValue_apply]
      using hle
  · simpa [minElemIn_upperRankSet, sum_upperRankSet_eq_tailWeightSum, wapCriticalValue_apply]
      using hle

/-- For any nonempty intersection $I$ with minimum rank $i = \mathrm{minRankIn}\,\sigma\,I\,hI$,
rejection of $H_{I_{(i)}^+}$ by the WAP local test implies rejection of $H_I$ by the WAP local
test. -/
theorem wapLocalTestWithPerm_eq_one_of_upperRankSet {w : Fin m → ℝ} (hw : ∀ l, 0 < w l)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    {I : Finset (Fin m)} (hI : I.Nonempty)
    (hup : wapLocalTestWithPerm w α p σ (upperRankSet σ (minRankIn σ I hI)) = 1) :
    wapLocalTestWithPerm w α p σ I = 1 := by
  set i := minRankIn σ I hI
  rw [wapLocalTestWithPerm_upperRankSet_eq_one_iff, wapCriticalValue_apply] at hup
  rw [wapLocalTestWithPerm_eq_one_iff]
  refine ⟨hI, ?_⟩
  have hsum_pos : 0 < ∑ l ∈ I, w l := Finset.sum_pos (fun l _ ↦ hw l) hI
  have hsum_le : ∑ l ∈ I, w l ≤ tailWeightSum w σ i :=
    sum_le_tailWeightSum_minRankIn (fun l ↦ (hw l).le) σ I hI
  have hdiv : w (σ i) / tailWeightSum w σ i ≤ w (σ i) / ∑ l ∈ I, w l :=
    div_le_div_of_nonneg_left (hw (σ i)).le hsum_pos hsum_le
  have hmul : (w (σ i) / tailWeightSum w σ i) * α ≤ (w (σ i) / ∑ l ∈ I, w l) * α :=
    mul_le_mul_of_nonneg_right hdiv hα
  simpa [minElemIn_def, i] using hup.trans hmul

/-- Equivalence of the closed testing procedure generated by `wapLocalTestWithPerm` and the
step-down procedure `wapRejectSetWithPerm` along any ordering permutation $\sigma$. -/
theorem ctpRejectSet_wapLocalTestWithPerm_eq {w : Fin m → ℝ} (hw : ∀ l, 0 < w l)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    ctpRejectSet (wapLocalTestWithPerm w α p σ) = wapRejectSetWithPerm w α p σ := by
  ext h
  rw [mem_ctpRejectSet_iff, mem_wapRejectSetWithPerm_iff]
  constructor
  · intro hctp j hj
    exact (wapLocalTestWithPerm_upperRankSet_eq_one_iff w α p σ j).mp
      (hctp (upperRankSet σ j) ((mem_upperRankSet_iff σ j h).mpr hj))
  · intro hstep I hhI
    have hI : I.Nonempty := ⟨h, hhI⟩
    have hup : wapLocalTestWithPerm w α p σ (upperRankSet σ (minRankIn σ I hI)) = 1 :=
      (wapLocalTestWithPerm_upperRankSet_eq_one_iff w α p σ (minRankIn σ I hI)).mpr
        (hstep (minRankIn σ I hI) (minRankIn_le_symm σ I hI hhI))
    exact wapLocalTestWithPerm_eq_one_of_upperRankSet hw hα p σ hI hup

/-- The closed testing procedure with local tests `wapLocalTest` is equivalent to the Weighted
Alternative Holm Procedure (`wapRejectSet`) of Benjamini and Hochberg (1997). -/
theorem ctpRejectSet_wapLocalTest_eq_wapRejectSet {w : Fin m → ℝ} (hw : ∀ l, 0 < w l)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    ctpRejectSet (wapLocalTest w α p) = wapRejectSet w α p := by
  rw [wapLocalTest_def, wapRejectSet_def]
  exact ctpRejectSet_wapLocalTestWithPerm_eq hw hα p (rawSort p)

/-! ### WHP Local Tests and Closed Testing Equivalence -/

/-- The WHP weighted Bonferroni local test: rejects $H_I$ ($\phi_I = 1$) if there exists $i \in I$
such that $P_i \le \frac{w_i}{\sum_{l \in I} w_l} \alpha$. -/
noncomputable def whpLocalTest (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) : ℕ := by
  classical
  exact if ∃ i ∈ I, p i ≤ (w i / ∑ l ∈ I, w l) * α then 1 else 0

@[simp]
theorem whpLocalTest_empty (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    whpLocalTest w α p ∅ = 0 := by
  classical unfold whpLocalTest; simp

theorem isLocalTestFamily_whpLocalTest (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    Statistics.IsLocalTestFamily (whpLocalTest w α p) := by
  intro I; classical unfold whpLocalTest; split_ifs <;> omega

theorem whpLocalTest_eq_one_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) :
    whpLocalTest w α p I = 1 ↔ ∃ i ∈ I, p i ≤ (w i / ∑ l ∈ I, w l) * α := by
  classical unfold whpLocalTest
  split_ifs with h <;> simp [h]

theorem whpLocalTest_eq_one_iff_weightedPValue {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) (p : Fin m → ℝ) (I : Finset (Fin m)) :
    whpLocalTest w α p I = 1 ↔ ∃ i ∈ I, weightedPValue w p i ≤ α / ∑ l ∈ I, w l := by
  rw [whpLocalTest_eq_one_iff]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [weightedPValue_apply, div_le_iff₀ (hw i),
    show (α / ∑ l ∈ I, w l) * w i = (w i / ∑ l ∈ I, w l) * α by ring]

/-- Along any permutation $\sigma$ that sorts the weighted $p$-values $\tilde{P}_i = P_i / w_i$ in
nondecreasing order, the WHP weighted Bonferroni local test coincides with
`wapLocalTestWithPerm w α p σ`. -/
theorem whpLocalTest_eq_wapLocalTestWithPerm_of_monotone {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) (p : Fin m → ℝ) {σ : Equiv.Perm (Fin m)}
    (hσ : Monotone (weightedPValue w p ∘ σ)) (I : Finset (Fin m)) :
    whpLocalTest w α p I = wapLocalTestWithPerm w α p σ I := by
  have h1 := (Statistics.isLocalTestFamily_iff_eq_zero_or_one _).mp
    (isLocalTestFamily_whpLocalTest w α p) I
  have h2 := (Statistics.isLocalTestFamily_iff_eq_zero_or_one _).mp
    (isLocalTestFamily_wapLocalTestWithPerm w α p σ) I
  suffices hiff : whpLocalTest w α p I = 1 ↔ wapLocalTestWithPerm w α p σ I = 1 by omega
  rw [whpLocalTest_eq_one_iff_weightedPValue hw, wapLocalTestWithPerm_eq_one_iff]
  refine ⟨fun ⟨i, hi, hle⟩ ↦ ⟨⟨i, hi⟩, ?_⟩, fun ⟨hI, hle⟩ ↦
    ⟨minElemIn σ I hI, minElemIn_mem σ I hI, ?_⟩⟩
  · have hbound : weightedPValue w p (minElemIn σ I ⟨i, hi⟩) ≤ α / ∑ l ∈ I, w l :=
      (p_minElemIn_le hσ I ⟨i, hi⟩ hi).trans hle
    rw [weightedPValue_apply, div_le_iff₀ (hw _)] at hbound
    exact hbound.trans_eq (by ring)
  · rw [weightedPValue_apply, div_le_iff₀ (hw _)]
    exact hle.trans_eq (by ring)

theorem whpLocalTest_eq_wapLocalTestWithPerm_weightedSort {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) (p : Fin m → ℝ) (I : Finset (Fin m)) :
    whpLocalTest w α p I = wapLocalTestWithPerm w α p (weightedSort w p) I :=
  whpLocalTest_eq_wapLocalTestWithPerm_of_monotone hw α p (monotone_weightedSort w p) I

/-- The closed testing procedure with weighted Bonferroni local tests (`whpLocalTest`) is
equivalent to Holm's (1979) Weighted Holm Procedure (`whpRejectSet`). -/
theorem ctpRejectSet_whpLocalTest_eq_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    ctpRejectSet (whpLocalTest w α p) = whpRejectSet w α p := by
  have hfun : whpLocalTest w α p = wapLocalTestWithPerm w α p (weightedSort w p) :=
    funext (whpLocalTest_eq_wapLocalTestWithPerm_weightedSort hw α p)
  rw [hfun, ctpRejectSet_wapLocalTestWithPerm_eq hw hα p (weightedSort w p),
    whpRejectSet_def, whpRejectSetWithPerm_eq_wapRejectSetWithPerm hw α p (weightedSort w p)]

/-! ### Local Test Dominance, Type I Error Validity, and FWER Control -/

/-- For every ordering permutation $\sigma$ and intersection hypothesis $I$, rejection by
`wapLocalTestWithPerm` implies rejection by `whpLocalTest`. -/
theorem wapLocalTestWithPerm_le_whpLocalTest (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) :
    wapLocalTestWithPerm w α p σ I ≤ whpLocalTest w α p I := by
  rcases (Statistics.isLocalTestFamily_iff_eq_zero_or_one _).mp
      (isLocalTestFamily_wapLocalTestWithPerm w α p σ) I with h0 | h1
  · omega
  · rcases (wapLocalTestWithPerm_eq_one_iff w α p σ I).mp h1 with ⟨hI, hle⟩
    have hwhp := (whpLocalTest_eq_one_iff w α p I).mpr ⟨minElemIn σ I hI, minElemIn_mem σ I hI, hle⟩
    omega

/-- Pointwise dominance of WHP's local test over WAP's local test. -/
theorem wapLocalTest_le_whpLocalTest (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) :
    wapLocalTest w α p I ≤ whpLocalTest w α p I :=
  wapLocalTestWithPerm_le_whpLocalTest w α p (rawSort p) I

private lemma wapLocalTest_eq_one_imp_whp (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (I : Finset (Fin m)) (hω : wapLocalTest w α p I = 1) :
    whpLocalTest w α p I = 1 := by
  have hle := wapLocalTest_le_whpLocalTest w α p I
  have h1 := isLocalTestFamily_whpLocalTest w α p I
  omega

private lemma measureReal_biUnion_finset_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (I : Finset (Fin m)) (E : Fin m → Set 𝒳) :
    μ.real (⋃ i ∈ I, E i) ≤ ∑ i ∈ I, μ.real (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (E a) (⋃ i ∈ s, E i)).trans (add_le_add le_rfl ih)

/-- Union bound for the WHP local test rejection probability
$\Pr(\bigcup_{i \in I} \{P_i \le \frac{w_i}{\sum_{l \in I} w_l}\alpha\}) \le \sum_{i \in I}
\Pr(P_i \le \frac{w_i}{\sum_{l \in I} w_l}\alpha)$. -/
theorem whpLocalTest_prob_le_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (w : Fin m → ℝ) (α : ℝ)
    (P : Fin m → 𝒳 → ℝ) (I : Finset (Fin m)) :
    μ.real {ω | whpLocalTest w α (fun i ↦ P i ω) I = 1} ≤
      ∑ i ∈ I, μ.real {ω | P i ω ≤ (w i / ∑ l ∈ I, w l) * α} := by
  have heq : {ω | whpLocalTest w α (fun i ↦ P i ω) I = 1} =
      ⋃ i ∈ I, {ω | P i ω ≤ (w i / ∑ l ∈ I, w l) * α} := by
    ext ω; simp [whpLocalTest_eq_one_iff]
  rw [heq]
  exact measureReal_biUnion_finset_le μ I (fun i ↦ {ω | P i ω ≤ (w i / ∑ l ∈ I, w l) * α})

/-- Union bound for the WAP local test rejection probability
$\Pr(P_{(1)}^I \le \frac{w_{(1)}^I}{\sum_{l \in I} w_l}\alpha) \le \sum_{i \in I}
\Pr(P_i \le \frac{w_i}{\sum_{l \in I} w_l}\alpha)$. -/
theorem wapLocalTest_prob_le_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsFiniteMeasure μ] (w : Fin m → ℝ) (α : ℝ)
    (P : Fin m → 𝒳 → ℝ) (I : Finset (Fin m)) :
    μ.real {ω | wapLocalTest w α (fun i ↦ P i ω) I = 1} ≤
      ∑ i ∈ I, μ.real {ω | P i ω ≤ (w i / ∑ l ∈ I, w l) * α} :=
  (measureReal_mono fun ω hω ↦ wapLocalTest_eq_one_imp_whp w α (fun i ↦ P i ω) I hω).trans
    (whpLocalTest_prob_le_sum μ w α P I)

/-- Weighted sum identity $\sum_{i \in I} \frac{w_i}{\sum_{l \in I} w_l} \alpha = \alpha$ for any
nonempty $I$ and positive weights. -/
theorem sum_weight_div_sum_mul_alpha {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (α : ℝ)
    {I : Finset (Fin m)} (hI : I.Nonempty) :
    ∑ i ∈ I, (w i / ∑ l ∈ I, w l) * α = α := by
  have hsum_pos : 0 < ∑ l ∈ I, w l := Finset.sum_pos (fun l _ ↦ hw l) hI
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hsum_pos.ne', one_mul]

/-- Under super-uniformity `IsSuperUniform I₀ μ P`, positive weights, and $\alpha \ge 0$, the WHP
local test at any $I \subseteq I_0$ has Type I error rate at most $\alpha$. -/
theorem whpLocalTest_prob_le_alpha {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α)
    {I : Finset (Fin m)} (hII₀ : I ⊆ I₀) :
    μ.real {ω | whpLocalTest w α (fun i ↦ P i ω) I = 1} ≤ α := by
  by_cases hI : I.Nonempty
  · have hsum_pos : 0 < ∑ l ∈ I, w l := Finset.sum_pos (fun l _ ↦ hw l) hI
    refine (whpLocalTest_prob_le_sum μ w α P I).trans ?_
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (sum_weight_div_sum_mul_alpha hw α hI)
    exact hP.prob_le_of_nonneg (hII₀ hi) (mul_nonneg (div_pos (hw i) hsum_pos).le hα)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp [hα]

/-- Under super-uniformity `IsSuperUniform I₀ μ P`, positive weights, and $\alpha \ge 0$, the WAP
local test at any $I \subseteq I_0$ has Type I error rate at most $\alpha$. -/
theorem wapLocalTest_prob_le_alpha {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α)
    {I : Finset (Fin m)} (hII₀ : I ⊆ I₀) :
    μ.real {ω | wapLocalTest w α (fun i ↦ P i ω) I = 1} ≤ α :=
  (measureReal_mono fun ω hω ↦ wapLocalTest_eq_one_imp_whp w α (fun i ↦ P i ω) I hω).trans
    (whpLocalTest_prob_le_alpha hP hw hα hII₀)

/-- FWER control of WHP on `I₀` via the closure principle. -/
theorem fwerOnNulls_whpRejectSet_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) :
    fwerOnNulls I₀ μ (fun ω ↦ whpRejectSet w α (fun i ↦ P i ω)) ≤ α := by
  rw [show (fun ω ↦ whpRejectSet w α (fun i ↦ P i ω)) =
      (fun ω ↦ ctpRejectSet (whpLocalTest w α (fun i ↦ P i ω))) from
    funext fun ω ↦ (ctpRejectSet_whpLocalTest_eq_whpRejectSet hw hα _).symm]
  exact fwerOnNulls_ctpRejectSet_le_of_nonempty I₀
    (fun ω ↦ whpLocalTest w α (fun i ↦ P i ω)) hα
    (fun _ ↦ whpLocalTest_prob_le_alpha hP hw hα Finset.Subset.rfl)

/-- FWER control of WHP with respect to a null hypothesis family `H`. -/
theorem fwer_whpRejectSet_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (H : Fin m → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform (Statistics.trueNulls H μ) μ P)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) :
    Statistics.fwer H μ (fun ω ↦ whpRejectSet w α (fun i ↦ P i ω)) ≤ α := by
  rw [fwer_eq_fwerOnNulls_trueNulls]
  exact fwerOnNulls_whpRejectSet_le hP hw hα

/-- FWER control of WAP on `I₀` via the closure principle. -/
theorem fwerOnNulls_wapRejectSet_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) :
    fwerOnNulls I₀ μ (fun ω ↦ wapRejectSet w α (fun i ↦ P i ω)) ≤ α := by
  rw [show (fun ω ↦ wapRejectSet w α (fun i ↦ P i ω)) =
      (fun ω ↦ ctpRejectSet (wapLocalTest w α (fun i ↦ P i ω))) from
    funext fun ω ↦ (ctpRejectSet_wapLocalTest_eq_wapRejectSet hw hα _).symm]
  exact fwerOnNulls_ctpRejectSet_le_of_nonempty I₀
    (fun ω ↦ wapLocalTest w α (fun i ↦ P i ω)) hα
    (fun _ ↦ wapLocalTest_prob_le_alpha hP hw hα Finset.Subset.rfl)

/-- FWER control of WAP with respect to a null hypothesis family `H`. -/
theorem fwer_wapRejectSet_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (H : Fin m → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform (Statistics.trueNulls H μ) μ P)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α) :
    Statistics.fwer H μ (fun ω ↦ wapRejectSet w α (fun i ↦ P i ω)) ≤ α := by
  rw [fwer_eq_fwerOnNulls_trueNulls]
  exact fwerOnNulls_wapRejectSet_le hP hw hα

/-! ### Uniform Power Dominance of WHP over WAP -/

/-- Any hypothesis rejected by WAP is also rejected by WHP under arbitrary dependence
(`wapRejectSet w α p ⊆ whpRejectSet w α p`). -/
theorem wapRejectSet_subset_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    wapRejectSet w α p ⊆ whpRejectSet w α p := by
  rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet hw hα p,
    ← ctpRejectSet_whpLocalTest_eq_whpRejectSet hw hα p]
  exact ctpRejectSet_mono (isLocalTestFamily_whpLocalTest w α p)
    (wapLocalTest_le_whpLocalTest w α p)

/-- WHP always rejects at least as many hypotheses as WAP. -/
theorem card_wapRejectSet_le_card_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    #(wapRejectSet w α p) ≤ #(whpRejectSet w α p) :=
  Finset.card_le_card (wapRejectSet_subset_whpRejectSet hw hα p)

/-- If the weights do not alter the ordering of the $p$-values (so that
`weightedPValue w p ∘ rawSort p` is nondecreasing), then WHP and WAP coincide. -/
theorem whpRejectSet_eq_wapRejectSet_of_monotone_rawSort {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ)
    (hmono : Monotone (weightedPValue w p ∘ rawSort p)) :
    whpRejectSet w α p = wapRejectSet w α p := by
  rw [← whpRejectSetWithPerm_eq_whpRejectSet hw hα p hmono, wapRejectSet_def,
    whpRejectSetWithPerm_eq_wapRejectSetWithPerm hw α p (rawSort p)]

/-! ### Three-Hypothesis Examples -/

/-- The positive hypothesis weight vector $w = (1, 2, 3)$. -/
def ex1Weight : Fin 3 → ℝ := ![1, 2, 3]

theorem ex1Weight_def : ex1Weight = ![1, 2, 3] := by unfold ex1Weight; rfl

theorem ex1Weight_pos : ∀ i : Fin 3, 0 < ex1Weight i := fun i ↦ by
  fin_cases i <;> norm_num [ex1Weight_def]

/-- The raw $p$-value vector $p = (0.01, 0.03, 0.09)$ preserving the weighted ordering. -/
noncomputable def ex1PValue : Fin 3 → ℝ := ![1 / 100, 3 / 100, 9 / 100]

theorem ex1PValue_def : ex1PValue = ![1 / 100, 3 / 100, 9 / 100] := by unfold ex1PValue; rfl

/-- With weights $w = (1, 2, 3)$ and $p = (0.01, 0.03, 0.09)$, the weighted $p$-values are
$\tilde{p} = (0.01, 0.015, 0.03)$. -/
theorem weightedPValue_ex1 :
    weightedPValue ex1Weight ex1PValue = ![1 / 100, 15 / 1000, 3 / 100] := by
  ext i; fin_cases i <;> norm_num [weightedPValue_apply, ex1Weight_def, ex1PValue_def]

theorem monotone_ex1PValue : Monotone ex1PValue := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [ex1PValue_def]

theorem monotone_weightedPValue_ex1 : Monotone (weightedPValue ex1Weight ex1PValue) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [weightedPValue_apply, ex1Weight_def, ex1PValue_def]

theorem rawSort_ex1PValue : rawSort ex1PValue = Equiv.refl (Fin 3) :=
  (eq_rawSort_of_monotone_of_injective (σ := Equiv.refl (Fin 3)) monotone_ex1PValue
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex1PValue_def]).symm

theorem weightedSort_ex1 : weightedSort ex1Weight ex1PValue = Equiv.refl (Fin 3) :=
  (eq_weightedSort_of_monotone_of_injective (σ := Equiv.refl (Fin 3)) monotone_weightedPValue_ex1
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        norm_num [weightedPValue_apply, ex1Weight_def, ex1PValue_def]).symm

/-- Because the raw and weighted $p$-value orderings for `(ex1Weight, ex1PValue)` coincide, WHP
and WAP yield identical rejection sets for every significance level $\alpha \ge 0$. -/
theorem whpRejectSet_ex1_eq_wapRejectSet {α : ℝ} (hα : 0 ≤ α) :
    whpRejectSet ex1Weight α ex1PValue = wapRejectSet ex1Weight α ex1PValue := by
  refine whpRejectSet_eq_wapRejectSet_of_monotone_rawSort ex1Weight_pos hα ex1PValue ?_
  rw [rawSort_ex1PValue]
  exact monotone_weightedPValue_ex1

/-- The significance level $\alpha = 0.05$ for the strict-dominance example. -/
noncomputable def ex2Alpha : ℝ := 5 / 100

theorem ex2Alpha_def : ex2Alpha = 5 / 100 := by unfold ex2Alpha; rfl

theorem ex2Alpha_pos : 0 < ex2Alpha := by norm_num [ex2Alpha_def]

/-- The raw $p$-value vector $p = (0.01, 0.014, 0.3)$ exhibiting inverted weighted ordering. -/
noncomputable def ex2PValue : Fin 3 → ℝ := ![1 / 100, 14 / 1000, 3 / 10]

theorem ex2PValue_def : ex2PValue = ![1 / 100, 14 / 1000, 3 / 10] := by unfold ex2PValue; rfl

/-- With weights $w = (1, 2, 3)$ and $p = (0.01, 0.014, 0.3)$, the weighted $p$-values are
$\tilde{p} = (0.01, 0.007, 0.1)$. -/
theorem weightedPValue_ex2 :
    weightedPValue ex1Weight ex2PValue = ![1 / 100, 7 / 1000, 1 / 10] := by
  ext i; fin_cases i <;> norm_num [weightedPValue_apply, ex1Weight_def, ex2PValue_def]

theorem monotone_ex2PValue : Monotone ex2PValue := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [ex2PValue_def]

theorem rawSort_ex2PValue : rawSort ex2PValue = Equiv.refl (Fin 3) :=
  (eq_rawSort_of_monotone_of_injective (σ := Equiv.refl (Fin 3)) monotone_ex2PValue
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex2PValue_def]).symm

theorem weightedSort_ex2 :
    weightedSort ex1Weight ex2PValue = Equiv.swap (0 : Fin 3) (1 : Fin 3) := by
  symm
  refine eq_weightedSort_of_monotone_of_injective (fun i j ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;>
      norm_num [weightedPValue_apply, ex1Weight_def, ex2PValue_def, Equiv.swap_apply_def]
  · fin_cases i <;> fin_cases j <;>
      norm_num [weightedPValue_apply, ex1Weight_def, ex2PValue_def]

theorem tailWeightSum_ex1Weight_refl :
    tailWeightSum ex1Weight (Equiv.refl (Fin 3)) = ![6, 5, 3] := by
  ext j; fin_cases j
  · simp [tailWeightSum_apply, show Finset.Ici (0 : Fin 3) = {0, 1, 2} by decide, ex1Weight_def]
    norm_num
  · simp [tailWeightSum_apply, show Finset.Ici (1 : Fin 3) = {1, 2} by decide, ex1Weight_def]
    norm_num
  · simp [tailWeightSum_apply, show Finset.Ici (2 : Fin 3) = {2} by decide, ex1Weight_def]

theorem tailWeightSum_ex1Weight_swap01 :
    tailWeightSum ex1Weight (Equiv.swap (0 : Fin 3) (1 : Fin 3)) = ![6, 4, 3] := by
  ext j; fin_cases j
  · simp [tailWeightSum_apply, show Finset.Ici (0 : Fin 3) = {0, 1, 2} by decide, ex1Weight_def,
      Equiv.swap_apply_def]; norm_num
  · simp [tailWeightSum_apply, show Finset.Ici (1 : Fin 3) = {1, 2} by decide, ex1Weight_def,
      Equiv.swap_apply_def]; norm_num
  · simp [tailWeightSum_apply, show Finset.Ici (2 : Fin 3) = {2} by decide, ex1Weight_def,
      Equiv.swap_apply_def]

/-- For `(ex1Weight, ex2Alpha, ex2PValue)`, WAP compares $p_0 = 0.01$ against
$\alpha / 6 = 0.05 / 6$ at the first step and rejects no hypotheses. -/
theorem wapRejectSet_ex2 : wapRejectSet ex1Weight ex2Alpha ex2PValue = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro h hh
  rw [mem_wapRejectSet_iff, rawSort_ex2PValue] at hh
  have h0 := hh 0 (Fin.zero_le _)
  rw [wapCriticalValue_apply, tailWeightSum_ex1Weight_refl] at h0
  norm_num [ex1Weight_def, ex2Alpha_def, ex2PValue_def] at h0

/-- For `(ex1Weight, ex2Alpha, ex2PValue)`, WHP orders the hypotheses as $H_1, H_0, H_2$ with
weighted $p$-values $(0.007, 0.01, 0.1)$ and thresholds $(\alpha / 6, \alpha / 4, \alpha / 3)$,
rejecting `{0, 1}`. -/
theorem whpRejectSet_ex2 : whpRejectSet ex1Weight ex2Alpha ex2PValue = {0, 1} := by
  ext h
  rw [mem_whpRejectSet_iff, weightedSort_ex2]
  fin_cases h
  · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    intro j hj
    fin_cases j <;> try (simp at hj; done)
    all_goals
      rw [whpCriticalValue_apply, tailWeightSum_ex1Weight_swap01]
      norm_num [weightedPValue_apply, ex1Weight_def, ex2Alpha_def, ex2PValue_def,
        Equiv.swap_apply_def]
  · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
    intro j hj
    fin_cases j <;> try (simp at hj; done)
    rw [whpCriticalValue_apply, tailWeightSum_ex1Weight_swap01]
    norm_num [weightedPValue_apply, ex1Weight_def, ex2Alpha_def, ex2PValue_def,
      Equiv.swap_apply_def]
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton,
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), or_self, iff_false]
    intro h2
    have hstep := h2 2 le_rfl
    rw [whpCriticalValue_apply, tailWeightSum_ex1Weight_swap01] at hstep
    norm_num [weightedPValue_apply, ex1Weight_def, ex2Alpha_def, ex2PValue_def,
      Equiv.swap_apply_def] at hstep

/-- WHP strictly dominates WAP on `(ex1Weight, ex2Alpha, ex2PValue)`:
`wapRejectSet ⊂ whpRejectSet`. -/
theorem wapRejectSet_ssubset_whpRejectSet_ex2 :
    wapRejectSet ex1Weight ex2Alpha ex2PValue ⊂ whpRejectSet ex1Weight ex2Alpha ex2PValue := by
  rw [wapRejectSet_ex2, whpRejectSet_ex2]
  decide

theorem card_wapRejectSet_lt_card_whpRejectSet_ex2 :
    #(wapRejectSet ex1Weight ex2Alpha ex2PValue) <
      #(whpRejectSet ex1Weight ex2Alpha ex2PValue) :=
  Finset.card_lt_card wapRejectSet_ssubset_whpRejectSet_ex2

end Papers.arxiv_2604_20016
