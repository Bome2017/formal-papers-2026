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

public import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
public import Papers.arxiv_2604_20016.ClosedTesting
public import Papers.arxiv_2604_20016.Monotonicity
public import Papers.arxiv_2604_20016.LeastFavorable

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 6.1: Optimality and Uniform Dominance of WHP

Formalizes Section 6.1 (`\label{optimality}`) and the proofs in Sections 10.5–10.6 of Li and Guo,
*Weighted Holm Procedures: Theory, Properties, and Recommendations* (`arXiv:2604.20016v1`).
(Section 6.2 and Section 10.7 on conditional optimality of WAP are formalized in
`Papers.arxiv_2604_20016.WapOptimality`.)

1. **Exact LFC Sharpness of WHP (Section 6.1 & Section 10.5)**:
   - Theorem 6.1 (`\label{optwhp}`): WHP attains exact $\mathrm{FWER} = \alpha$ under both the
     clamped 1D LFC coupling `whpLfcPValue` (`fwerOnNulls_whpRejectSet_whpLfcPValue_eq`) and the
     paper's independent-$U_2^j$ mixture LFC measure `indepLfcMeasure`
     (`fwerOnNulls_whpRejectSet_indepLfcMeasure_eq`).
   - Critical-value unimprovability: no rank-indexed
     (`exists_fwerOnNulls_gt_of_whpCriticalValue_lt`) or subset-indexed
     (`exists_fwerOnNulls_gt_of_whpSubsetCritical_lt`) critical value of WHP can be increased
     without violating `ControlsFWER`.
2. **Uniform Dominance of WHP Among Weighted Step-Down Procedures (Section 6.1 & Section 10.6)**:
   - Weighted $p$-value step-down procedures (`weightedStepDownRejectSetWithPerm`,
     `weightedStepDownRejectSet`), subset-critical step-down procedures (`subsetStepDownRejectSet`),
     Definition 6.1 (`Dominates`), and general measure-theoretic FWER control (`ControlsFWER`).
   - Proposition 6.1 (`\label{dominate}`): any weighted $p$-value step-down procedure controlling
     the FWER at level $\alpha \in [0, 1)$ satisfies $\alpha_r \le \alpha / \sum_{k=r}^m w^*_{(k)}$
     (`crit_le_whpCriticalValue_of_controlsFWER`) and is dominated by WHP
     (`weightedStepDownRejectSet_subset_whpRejectSet_of_controlsFWER`,
     `dominates_whpRejectSet_of_controlsFWER`).

## Main declarations

- `whpRejectSet_inter_nonempty_iff_exists_le`, `fwerOnNulls_whpRejectSet_whpLfcPValue_eq`,
  `fwerOnNulls_whpRejectSet_indepLfcMeasure_eq`.
- `weightedStepDownRejectSetWithPerm`, `weightedStepDownRejectSet`, `subsetStepDownRejectSet`,
  `subsetStepDownRejectSet_weightedSort_whpIntersectionCritical_eq`,
  `subsetStepDownRejectSet_rawSort_whpIntersectionCritical_eq`.
- `Dominates`, `ControlsFWER`, `ControlsFWER.fwerOnNulls_le`, `controlsFWER_whpRejectSet`,
  `controlsFWER_wapRejectSet`.
- `mul_tau_le_fwerOnNulls_weightedStepDownRejectSet`,
  `exists_fwerOnNulls_gt_of_whpCriticalValue_lt`,
  `not_controlsFWER_weightedStepDown_of_whpCriticalValue_lt`,
  `crit_le_whpCriticalValue_of_controlsFWER`,
  `weightedStepDownRejectSet_subset_whpRejectSet_of_controlsFWER`,
  `dominates_whpRejectSet_of_controlsFWER`.
- `mem_subsetStepDownRejectSet_of_minElemIn_eq`, `fwerOnNulls_subsetStepDown_whpLfcPValue_gt`,
  `exists_fwerOnNulls_gt_of_whpSubsetCritical_lt`, `not_controlsFWER_whpSubsetCritical_of_lt`.

## Source correspondence

From `WHP_R1.tex`:
- Section 6.1 & Section 10.5 (`\label{optwhp}`, lines 477–479, 957–1025):
  `fwerOnNulls_whpRejectSet_whpLfcPValue_eq`, `fwerOnNulls_whpRejectSet_indepLfcMeasure_eq`,
  `exists_fwerOnNulls_gt_of_whpCriticalValue_lt`, `exists_fwerOnNulls_gt_of_whpSubsetCritical_lt`.
- Definition 6.1, Proposition 6.1 & Section 10.6 (`\label{dominate}`, lines 483–503, 1029–1085):
  `weightedStepDownRejectSet`, `Dominates`, `ControlsFWER`,
  `mul_tau_le_fwerOnNulls_weightedStepDownRejectSet`, `crit_le_whpCriticalValue_of_controlsFWER`,
  `weightedStepDownRejectSet_subset_whpRejectSet_of_controlsFWER`,
  `dominates_whpRejectSet_of_controlsFWER`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### Optimality of WHP: Exact LFC Sharpness -/

/-- Under the LFC where all false nulls $j \notin I_0$ have $p_j = 0$, WHP rejects at least one
true null in $I_0$ if and only if
$\exists i \in I_0, p_i \le \frac{w_i}{\sum_{k \in I_0} w_k}\alpha$. -/
theorem whpRejectSet_inter_nonempty_iff_exists_le {I₀ : Finset (Fin m)} {w p : Fin m → ℝ}
    {α : ℝ} (hw : ∀ k, 0 < w k) (hα : 0 ≤ α) (hp0 : ∀ j ∉ I₀, p j = 0) :
    (whpRejectSet w α p ∩ I₀).Nonempty ↔
      ∃ i ∈ I₀, p i ≤ (w i / ∑ k ∈ I₀, w k) * α := by
  rw [← ctpRejectSet_whpLocalTest_eq_whpRejectSet hw hα p]
  constructor
  · intro hne
    have hloc := localTest_eq_one_of_ctpRejectSet_inter_nonempty hne
    exact (whpLocalTest_eq_one_iff w α p I₀).mp hloc
  · rintro ⟨i, hi, hpi⟩
    refine ⟨i, Finset.mem_inter.mpr ⟨?_, hi⟩⟩
    rw [mem_ctpRejectSet_iff]
    intro S hiS
    rw [whpLocalTest_eq_one_iff]
    by_cases hsub : S ⊆ I₀
    · refine ⟨i, hiS, hpi.trans ?_⟩
      have hS_pos : 0 < ∑ l ∈ S, w l := Finset.sum_pos (fun l _ ↦ hw l) ⟨i, hiS⟩
      have hS_le : ∑ l ∈ S, w l ≤ ∑ k ∈ I₀, w k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hw k).le
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (hw i).le hS_pos hS_le) hα
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨j, hjS, hjnot⟩
      refine ⟨j, hjS, ?_⟩
      rw [hp0 j hjnot]
      have hS_pos : 0 < ∑ l ∈ S, w l := Finset.sum_pos (fun l _ ↦ hw l) ⟨j, hjS⟩
      exact mul_nonneg (div_nonneg (hw j).le hS_pos.le) hα

/-- Sharpness of WHP's FWER bound under the 1D LFC coupling `whpLfcPValue I₀ w`: for any nonempty
true-null set $I_0$, positive weights $w_k > 0$, and significance level $\alpha \in [0, 1]$,
$\mathrm{FWER}(\mathrm{WHP}) = \alpha$ exactly. -/
theorem fwerOnNulls_whpRejectSet_whpLfcPValue_eq {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fwerOnNulls I₀ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ whpRejectSet w α (fun i ↦ whpLfcPValue I₀ w i ω)) = α := by
  rcases hα with ⟨hα0, hα1⟩
  set W₀ := ∑ k ∈ I₀, w k
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
  set τ := 1 / W₀
  have hτ0 : 0 ≤ τ := div_nonneg zero_le_one hW₀.le
  have hτ1 : W₀ * τ ≤ 1 := sum_mul_one_div_le_one I₀ hw
  set c := α / W₀
  have hc0 : 0 ≤ c := div_nonneg hα0 hW₀.le
  have hcτ : c ≤ τ := div_le_div_of_nonneg_right hα1 hW₀.le
  rw [fwerOnNulls_def]
  have hEq : Set.Ioc (0 : ℝ) 1 ∩
      {ω : ℝ | (whpRejectSet w α (fun i ↦ whpLfcPValue I₀ w i ω) ∩ I₀).Nonempty} =
      Set.Ioc (0 : ℝ) 1 ∩ (⋃ i ∈ I₀, lfcWindow I₀ w τ i c) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine and_congr_right fun hω ↦ ?_
    rw [whpRejectSet_inter_nonempty_iff_exists_le hw hα0
      (fun j hj ↦ whpLfcPValue_of_not_mem w hj ω)]
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    have hmul : (w i / W₀) * α = w i * c := by
      dsimp [c]
      ring
    rw [hmul, whpLfcPValue_apply]
    exact lfcPValue_le_iff_mem_lfcWindow hw hc0 hcτ hi hω
  rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq,
    uniformUnitIntervalMeasure_real_biUnion_lfcWindow hw hτ0 hτ1 hc0 hcτ]
  dsimp [c]
  exact mul_div_cancel₀ α hW₀.ne'

/-- Sharpness of WHP's FWER bound under the independent-$U_2^j$ mixture LFC probability measure
`indepLfcMeasure I₀ w`: $\mathrm{FWER}(\mathrm{WHP}) = \alpha$ for all $\alpha \in [0, 1]$. -/
theorem fwerOnNulls_whpRejectSet_indepLfcMeasure_eq {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fwerOnNulls I₀ (indepLfcMeasure I₀ w) (whpRejectSet w α) = α := by
  rcases hα with ⟨hα0, hα1⟩
  set W₀ := ∑ k ∈ I₀, w k
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
  rw [fwerOnNulls_def, indepLfcMeasure_real_apply hw]
  have hbranch : ∀ i ∈ I₀,
      (branchMeasure I₀ w i).real {p : Fin m → ℝ | (whpRejectSet w α p ∩ I₀).Nonempty} = α := by
    intro i hi
    have hae : {p : Fin m → ℝ | (whpRejectSet w α p ∩ I₀).Nonempty} =ᵐ[branchMeasure I₀ w i]
        {p : Fin m → ℝ | p i ≤ (w i / W₀) * α} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_branchMeasure hw hi] with p ⟨_, hp0, _, hpo⟩
      change (whpRejectSet w α p ∩ I₀).Nonempty ↔ p i ≤ (w i / W₀) * α
      rw [whpRejectSet_inter_nonempty_iff_exists_le hw hα0 hp0]
      constructor
      · rintro ⟨k, hk, hpk⟩
        by_cases hki : k = i
        · exact hki ▸ hpk
        · exfalso
          have hmem : k ∈ I₀.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
          have hgt : w k / W₀ < p k := (hpo k hmem).1
          have hle : (w k / W₀) * α ≤ w k / W₀ :=
            mul_le_of_le_one_right (div_nonneg (hw k).le hW₀.le) hα1
          linarith
      · intro hpi
        exact ⟨i, hi, hpi⟩
    rw [measureReal_congr hae, branchMeasure_real_eval_le, branchCoordMeasure_self w hi]
    have hpos_i : 0 < w i / W₀ := div_pos (hw i) hW₀
    have hupper : (w i / W₀) * α ≤ w i / W₀ :=
      mul_le_of_le_one_right hpos_i.le hα1
    rw [unifIccMeasure_real_Iic_of_mem_Icc hpos_i (mul_nonneg hpos_i.le hα0) hupper,
      sub_zero, sub_zero, mul_div_cancel_left₀ _ hpos_i.ne']
  calc
    ∑ i ∈ I₀, (w i / W₀) * (branchMeasure I₀ w i).real {p | (whpRejectSet w α p ∩ I₀).Nonempty}
      = ∑ i ∈ I₀, (w i / W₀) * α :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hbranch i hi]
    _ = (∑ i ∈ I₀, w i / W₀) * α := by rw [← Finset.sum_mul]
    _ = α := by rw [← Finset.sum_div, div_self hW₀.ne', one_mul]

/-! ### Step-Down Procedures, Dominance, and Measure-Theoretic FWER Control -/

/-- A weighted $p$-value step-down procedure with critical value sequence `crit` along ordering
permutation `σ`: rejects $H_{\sigma(i)}$ iff $\tilde{P}_{\sigma(j)} \le \mathrm{crit}\,j$ for all
$j \le i$. -/
noncomputable def weightedStepDownRejectSetWithPerm (w : Fin m → ℝ) (crit : Fin m → ℝ)
    (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun h ↦
    ∀ j ≤ σ.symm h, weightedPValue w p (σ j) ≤ crit j

@[simp]
theorem mem_weightedStepDownRejectSetWithPerm_iff (w : Fin m → ℝ) (crit : Fin m → ℝ)
    (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    h ∈ weightedStepDownRejectSetWithPerm w crit p σ ↔
      ∀ j ≤ σ.symm h, weightedPValue w p (σ j) ≤ crit j := by
  classical
  rw [weightedStepDownRejectSetWithPerm, Finset.mem_filter]
  simp

/-- A weighted $p$-value step-down procedure ordering hypotheses by their weighted $p$-values
$\tilde{P}_{(1)} \le \cdots \le \tilde{P}_{(m)}$. -/
noncomputable def weightedStepDownRejectSet (w : Fin m → ℝ) (crit : Fin m → ℝ)
    (p : Fin m → ℝ) : Finset (Fin m) :=
  weightedStepDownRejectSetWithPerm w crit p (weightedSort w p)

theorem weightedStepDownRejectSet_def (w : Fin m → ℝ) (crit : Fin m → ℝ) (p : Fin m → ℝ) :
    weightedStepDownRejectSet w crit p =
      weightedStepDownRejectSetWithPerm w crit p (weightedSort w p) := by
  unfold weightedStepDownRejectSet; rfl

@[simp]
theorem mem_weightedStepDownRejectSet_iff (w : Fin m → ℝ) (crit : Fin m → ℝ)
    (p : Fin m → ℝ) (h : Fin m) :
    h ∈ weightedStepDownRejectSet w crit p ↔
      ∀ j ≤ (weightedSort w p).symm h,
        weightedPValue w p (weightedSort w p j) ≤ crit j :=
  mem_weightedStepDownRejectSetWithPerm_iff w crit p (weightedSort w p) h

/-- A general subset-indexed step-down procedure along permutation family `σ` using raw-$p$-value
critical thresholds `crit I i` evaluated on each upper tail set `upperRankSet (σ p) j`:
rejects $H_{\sigma(i)}$ iff $P_{\sigma(j)} \le \mathrm{crit}\, I_{(j)}^+\, \sigma(j)$ for all
$j \le i$. -/
noncomputable def subsetStepDownRejectSet (σ : (Fin m → ℝ) → Equiv.Perm (Fin m))
    (crit : Finset (Fin m) → Fin m → ℝ) (p : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun h ↦
    ∀ j ≤ (σ p).symm h, p (σ p j) ≤ crit (upperRankSet (σ p) j) (σ p j)

theorem subsetStepDownRejectSet_def (σ : (Fin m → ℝ) → Equiv.Perm (Fin m))
    (crit : Finset (Fin m) → Fin m → ℝ) (p : Fin m → ℝ) :
    subsetStepDownRejectSet σ crit p =
      @Finset.filter (Fin m)
        (fun h ↦ ∀ j ≤ (σ p).symm h, p (σ p j) ≤ crit (upperRankSet (σ p) j) (σ p j))
        (Classical.decPred _) Finset.univ := by
  classical
  unfold subsetStepDownRejectSet
  ext h
  simp

@[simp]
theorem mem_subsetStepDownRejectSet_iff (σ : (Fin m → ℝ) → Equiv.Perm (Fin m))
    (crit : Finset (Fin m) → Fin m → ℝ) (p : Fin m → ℝ) (h : Fin m) :
    h ∈ subsetStepDownRejectSet σ crit p ↔
      ∀ j ≤ (σ p).symm h, p (σ p j) ≤ crit (upperRankSet (σ p) j) (σ p j) := by
  classical
  rw [subsetStepDownRejectSet, Finset.mem_filter]
  simp

/-- Along `weightedSort w`, `subsetStepDownRejectSet` with `whpIntersectionCritical w α`
coincides with `whpRejectSet w α`. -/
theorem subsetStepDownRejectSet_weightedSort_whpIntersectionCritical_eq
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (α : ℝ) (p : Fin m → ℝ) :
    subsetStepDownRejectSet (weightedSort w) (whpIntersectionCritical w α) p =
      whpRejectSet w α p := by
  ext h
  rw [mem_subsetStepDownRejectSet_iff, mem_whpRejectSet_iff]
  refine forall₂_congr fun j _ ↦ ?_
  have hmem : weightedSort w p j ∈ upperRankSet (weightedSort w p) j :=
    self_mem_upperRankSet (weightedSort w p) j
  rw [whpIntersectionCritical_of_mem w α hmem, sum_upperRankSet_eq_tailWeightSum,
    ← wapCriticalValue_apply, ← weightedPValue_le_whpCriticalValue_iff hw]

/-- Along `rawSort`, `subsetStepDownRejectSet` with `whpIntersectionCritical w α` coincides with
`wapRejectSet w α`. -/
theorem subsetStepDownRejectSet_rawSort_whpIntersectionCritical_eq
    (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    subsetStepDownRejectSet rawSort (whpIntersectionCritical w α) p = wapRejectSet w α p := by
  ext h
  rw [mem_subsetStepDownRejectSet_iff, mem_wapRejectSet_iff]
  refine forall₂_congr fun j _ ↦ ?_
  have hmem : rawSort p j ∈ upperRankSet (rawSort p) j := self_mem_upperRankSet (rawSort p) j
  rw [whpIntersectionCritical_of_mem w α hmem, sum_upperRankSet_eq_tailWeightSum,
    wapCriticalValue_apply]

/-- Procedure `M'` dominates `M` if `M p ⊆ M' p` for all $p$-value vectors `p`. -/
def Dominates (M' M : (Fin m → ℝ) → Finset (Fin m)) : Prop :=
  ∀ p : Fin m → ℝ, M p ⊆ M' p

theorem Dominates.refl (M : (Fin m → ℝ) → Finset (Fin m)) : Dominates M M :=
  fun _ ↦ Finset.Subset.rfl

theorem Dominates.trans {M₁ M₂ M₃ : (Fin m → ℝ) → Finset (Fin m)}
    (h₁₂ : Dominates M₂ M₁) (h₂₃ : Dominates M₃ M₂) : Dominates M₃ M₁ :=
  fun p ↦ (h₁₂ p).trans (h₂₃ p)

/-- A procedure `M` controls the FWER at level `α` under arbitrary dependence if for every
true-null subset `I₀` and every joint probability measure `μ` supported on $[0, 1]^m$ with
super-uniform true-null marginals, `fwerOnNulls I₀ μ M ≤ α`. -/
def ControlsFWER (α : ℝ) (M : (Fin m → ℝ) → Finset (Fin m)) : Prop :=
  ∀ (I₀ : Finset (Fin m)) (μ : Measure (Fin m → ℝ)),
    IsProbabilityMeasure μ →
    (∀ᵐ p ∂μ, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    IsSuperUniform I₀ μ (fun i p ↦ p i) →
      fwerOnNulls I₀ μ M ≤ α

theorem controlsFWER_iff (α : ℝ) (M : (Fin m → ℝ) → Finset (Fin m)) :
    ControlsFWER α M ↔
      ∀ (I₀ : Finset (Fin m)) (μ : Measure (Fin m → ℝ)),
        IsProbabilityMeasure μ →
        (∀ᵐ p ∂μ, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
        IsSuperUniform I₀ μ (fun i p ↦ p i) →
          fwerOnNulls I₀ μ M ≤ α := by
  unfold ControlsFWER; rfl

/-- Any procedure satisfying `ControlsFWER α M` controls FWER at level `α` for every measurable
$[0, 1]^m$-valued coupling `P` on an arbitrary probability space `𝒳`. -/
theorem ControlsFWER.fwerOnNulls_le {𝒳 : Type*} [MeasurableSpace 𝒳] {α : ℝ}
    {M : (Fin m → ℝ) → Finset (Fin m)} (hctrl : ControlsFWER α M)
    {I₀ : Finset (Fin m)} {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {P : Fin m → 𝒳 → ℝ} (hmeas : Measurable (fun x i ↦ P i x))
    (hIcc : ∀ᵐ x ∂μ, ∀ i, P i x ∈ Set.Icc (0 : ℝ) 1)
    (hP : IsSuperUniform I₀ μ P) :
    fwerOnNulls I₀ μ (fun x ↦ M (fun i ↦ P i x)) ≤ α := by
  let f : 𝒳 → (Fin m → ℝ) := fun x i ↦ P i x
  let ν : Measure (Fin m → ℝ) := μ.map f
  have hν_prob : IsProbabilityMeasure ν := MeasureTheory.instIsProbabilityMeasureMap
  have hIcc_ν : ∀ᵐ p ∂ν, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
    have hset_meas : MeasurableSet {p : Fin m → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1} := by
      have hEq : {p : Fin m → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1} =
          Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      rw [hEq]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [ae_iff]
    have hcompl_eq : {p : Fin m → ℝ | ¬ ∀ i, p i ∈ Set.Icc (0 : ℝ) 1} =
        ({p : Fin m → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1})ᶜ := by
      ext p; simp
    rw [hcompl_eq, Measure.map_apply hmeas hset_meas.compl]
    have hpre : f ⁻¹' ({p : Fin m → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1})ᶜ =
        {x : 𝒳 | ¬ ∀ i, P i x ∈ Set.Icc (0 : ℝ) 1} := by
      ext x; simp [f]
    rw [hpre]
    rwa [ae_iff] at hIcc
  have hP_ν : IsSuperUniform I₀ ν (fun i p ↦ p i) := by
    rw [isSuperUniform_iff]
    intro i hi x hx
    have hmeas_le : MeasurableSet {p : Fin m → ℝ | p i ≤ x} :=
      measurableSet_le (measurable_pi_apply i) measurable_const
    rw [Measure.real, Measure.map_apply hmeas hmeas_le]
    have hpre : f ⁻¹' {p : Fin m → ℝ | p i ≤ x} = {ω : 𝒳 | P i ω ≤ x} := by
      ext ω; simp [f]
    rw [hpre, ← Measure.real]
    exact (isSuperUniform_iff _ _ _).mp hP i hi x hx
  have hbound : fwerOnNulls I₀ ν M ≤ α :=
    (controlsFWER_iff α M).mp hctrl I₀ ν hν_prob hIcc_ν hP_ν
  have hle_map : fwerOnNulls I₀ μ (fun x ↦ M (fun i ↦ P i x)) ≤ fwerOnNulls I₀ ν M := by
    rw [fwerOnNulls_def, fwerOnNulls_def, Measure.real, Measure.real]
    have hpre_eq : {x : 𝒳 | (M (fun i ↦ P i x) ∩ I₀).Nonempty} =
        f ⁻¹' {p : Fin m → ℝ | (M p ∩ I₀).Nonempty} := by
      ext x; simp [f]
    rw [hpre_eq]
    exact ENNReal.toReal_mono (measure_ne_top ν _) (Measure.le_map_apply hmeas.aemeasurable _)
  exact hle_map.trans hbound

theorem controlsFWER_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) :
    ControlsFWER α (whpRejectSet w α) := by
  rw [controlsFWER_iff]
  intro I₀ μ _ _ hP
  exact fwerOnNulls_whpRejectSet_le hP hw hα

theorem controlsFWER_wapRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) :
    ControlsFWER α (wapRejectSet w α) := by
  rw [controlsFWER_iff]
  intro I₀ μ _ _ hP
  exact fwerOnNulls_wapRejectSet_le hP hw hα

/-! ### Rank-Tail Helpers for LFC Unimprovability and Uniform Dominance -/

/-- If `f k = 0` for all `k ∉ I₀` and `0 < f i` for all `i ∈ I₀`, then for any permutation
`π` sorting `f` in nondecreasing order (`Monotone (f ∘ π)`), the minimum rank in `I₀` equals
`#(I₀ᶜ)`. -/
theorem minRankIn_val_eq_card_compl_of_monotone {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {f : Fin m → ℝ} {π : Equiv.Perm (Fin m)} (hmono : Monotone (f ∘ π))
    (hf0 : ∀ k ∉ I₀, f k = 0) (hf_pos : ∀ i ∈ I₀, 0 < f i) :
    (minRankIn π I₀ hI₀ : ℕ) = #(I₀ᶜ) := by
  set r₀ := minRankIn π I₀ hI₀
  have hi₀_mem : π r₀ ∈ I₀ := by
    rw [← minElemIn_def]
    exact minElemIn_mem π I₀ hI₀
  have hi₀_pos : 0 < f (π r₀) := hf_pos (π r₀) hi₀_mem
  have himg : (Finset.Iio r₀).image π = I₀ᶜ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_compl]
    constructor
    · rintro ⟨j, hj, rfl⟩ hkI
      exact not_lt_of_ge (minRankIn_le_symm π I₀ hI₀ hkI) (by simpa using hj)
    · intro hknot
      refine ⟨π.symm k, ?_, π.apply_symm_apply k⟩
      by_contra hge
      push Not at hge
      have hle : f (π r₀) ≤ f (π (π.symm k)) := hmono hge
      rw [π.apply_symm_apply, hf0 k hknot] at hle
      exact not_lt_of_ge hle hi₀_pos
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ π.injective, Fin.card_Iio] at hcard
  exact hcard

/-- If `f k = 0` for `k ∉ I₀` and `0 < f i` for `i ∈ I₀`, then under any sorting permutation `π`
with `Monotone (f ∘ π)`, the upper rank tail starting at `minRankIn π I₀ hI₀` equals `I₀`. -/
theorem upperRankSet_minRankIn_eq_of_monotone {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {f : Fin m → ℝ} {π : Equiv.Perm (Fin m)} (hmono : Monotone (f ∘ π))
    (hf0 : ∀ k ∉ I₀, f k = 0) (hf_pos : ∀ i ∈ I₀, 0 < f i) :
    upperRankSet π (minRankIn π I₀ hI₀) = I₀ := by
  set r₀ := minRankIn π I₀ hI₀
  refine (Finset.eq_of_subset_of_card_le (subset_upperRankSet_minRankIn π I₀ hI₀) ?_).symm
  rw [upperRankSet_def, Finset.card_image_of_injective _ π.injective, Fin.card_Ici]
  have hr₀ : (r₀ : ℕ) = #(I₀ᶜ) :=
    minRankIn_val_eq_card_compl_of_monotone hI₀ hmono hf0 hf_pos
  have hcard_compl : #(I₀ᶜ) = m - #I₀ := by
    simpa [Fintype.card_fin] using Finset.card_compl I₀
  have hle_m : #I₀ ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I₀
  omega

/-- When all false nulls $j \notin I_0$ have $p_j = 0$ and all true nulls $i \in I_0$ have
$p_i > 0$, the minimum weighted-rank element in `I₀` has weighted rank `#(I₀ᶜ)`. -/
theorem minRankIn_weightedSort_val_eq_card_compl {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {w p : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (hp0 : ∀ j ∉ I₀, p j = 0) (hp_pos : ∀ i ∈ I₀, 0 < p i) :
    (minRankIn (weightedSort w p) I₀ hI₀ : ℕ) = #(I₀ᶜ) :=
  minRankIn_val_eq_card_compl_of_monotone hI₀ (monotone_weightedSort w p)
    (fun k hk ↦ by rw [weightedPValue_apply, hp0 k hk, zero_div])
    (fun i hi ↦ by rw [weightedPValue_apply]; exact div_pos (hp_pos i hi) (hw i))

/-- For any permutation $\sigma$ and rank $r$, `#((upperRankSet σ r)ᶜ) = (r : ℕ)`. -/
theorem card_compl_upperRankSet (σ : Equiv.Perm (Fin m)) (r : Fin m) :
    #((upperRankSet σ r)ᶜ) = (r : ℕ) := by
  have himg : (Finset.Iio r).image σ = (upperRankSet σ r)ᶜ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_compl, mem_upperRankSet_iff, not_le]
    exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using hj,
      fun hlt ↦ ⟨σ.symm k, hlt, σ.apply_symm_apply k⟩⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iio] at hcard
  exact hcard.symm

/-- Lower bound for weighted step-down procedures under `lfcPValue`: for $I_0 =
\mathrm{upperRankSet}\, \sigma\, r$ with tail weight sum $l = \sum_{k \in I_0} w_k$ and $\tau \in
[0, 1/l]$ satisfying $\tau \le \mathrm{crit}\, r$ and $0 \le \mathrm{crit}\, j$ ($j \le r$), the
FWER under `lfcPValue I₀ w τ` is at least $l \tau$. -/
theorem mul_tau_le_fwerOnNulls_weightedStepDownRejectSet {w : Fin m → ℝ} {crit : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) (σ : Equiv.Perm (Fin m)) (r : Fin m)
    (hcrit_nonneg : ∀ j ≤ r, 0 ≤ crit j)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ_crit : τ ≤ crit r)
    (hτ₁ : (∑ k ∈ upperRankSet σ r, w k) * τ ≤ 1) :
    (∑ k ∈ upperRankSet σ r, w k) * τ ≤
      fwerOnNulls (upperRankSet σ r) Statistics.uniformUnitIntervalMeasure
        (fun ω ↦ weightedStepDownRejectSet w crit
          (fun i ↦ lfcPValue (upperRankSet σ r) w τ i ω)) := by
  set I₀ := upperRankSet σ r
  have hI₀ : I₀.Nonempty := upperRankSet_nonempty σ r
  rw [fwerOnNulls_def, ← uniformUnitIntervalMeasure_real_biUnion_lfcWindow hw hτ₀ hτ₁ hτ₀ le_rfl]
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_iUnion] at hω
  rcases hω with ⟨i, hi, hωi⟩
  have hω_Ioc : ω ∈ Set.Ioc (0 : ℝ) 1 := lfcWindow_subset_Ioc hw hτ₀ hτ₁ hi le_rfl hωi
  set p : Fin m → ℝ := fun k ↦ lfcPValue I₀ w τ k ω
  have hp0 : ∀ j ∉ I₀, p j = 0 := fun j hj ↦ lfcPValue_of_not_mem w τ hj ω
  have hp_pos : ∀ k ∈ I₀, 0 < p k := fun k hk ↦ lfcPValue_pos_of_mem hw hτ₀ hk hω_Ioc
  set τ_w := weightedSort w p
  set i₀ := minElemIn τ_w I₀ hI₀
  have hi₀_mem : i₀ ∈ I₀ := minElemIn_mem τ_w I₀ hI₀
  have hr₀_val : (minRankIn τ_w I₀ hI₀ : ℕ) = (r : ℕ) := by
    rw [minRankIn_weightedSort_val_eq_card_compl hI₀ hw hp0 hp_pos,
      card_compl_upperRankSet σ r]
  have hr₀ : minRankIn τ_w I₀ hI₀ = r := Fin.ext hr₀_val
  have hsymm_i₀ : τ_w.symm i₀ = r := by
    rw [symm_minElemIn, hr₀]
  have hpi : p i ≤ w i * τ := (lfcPValue_le_iff_mem_lfcWindow hw hτ₀ le_rfl hi hω_Ioc).mpr hωi
  have htilde_i : weightedPValue w p i ≤ τ := (weightedPValue_le_iff hw i τ).mpr hpi
  have htilde_i₀ : weightedPValue w p i₀ ≤ τ :=
    (weightedPValue_minElemIn_weightedSort_le w p I₀ hI₀ hi).trans htilde_i
  refine ⟨i₀, Finset.mem_inter.mpr ⟨?_, hi₀_mem⟩⟩
  rw [mem_weightedStepDownRejectSet_iff]
  change ∀ j ≤ τ_w.symm i₀, weightedPValue w p (τ_w j) ≤ crit j
  rw [hsymm_i₀]
  intro j hj
  rcases lt_or_eq_of_le hj with hlt | rfl
  · have hj_not : τ_w j ∉ I₀ := by
      intro hjI
      have hle := minRankIn_le_symm τ_w I₀ hI₀ hjI
      rw [τ_w.symm_apply_apply, hr₀] at hle
      exact not_lt_of_ge hle hlt
    rw [weightedPValue_apply, hp0 (τ_w j) hj_not, zero_div]
    exact hcrit_nonneg j hj
  · have hτ_w_r : τ_w j = i₀ := by
      rw [← hsymm_i₀, τ_w.apply_symm_apply]
    rw [hτ_w_r]
    exact htilde_i₀.trans hτ_crit

/-- Unimprovability of WHP rank-indexed critical values: if `whpCriticalValue w α σ r < crit r`
for $\alpha \in [0, 1)$, then under `lfcPValue` the step-down procedure strictly violates FWER
control at `I₀ = upperRankSet σ r`. -/
theorem exists_fwerOnNulls_gt_of_whpCriticalValue_lt {w : Fin m → ℝ} {crit : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (σ : Equiv.Perm (Fin m)) (r : Fin m)
    (hcrit_nonneg : ∀ j ≤ r, 0 ≤ crit j)
    (hgt : whpCriticalValue w α σ r < crit r) :
    ∃ (I₀ : Finset (Fin m)) (P : Fin m → ℝ → ℝ),
      I₀.Nonempty ∧
      Measurable (fun ω i ↦ P i ω) ∧
      (∀ i ω, P i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      IsSuperUniform I₀ Statistics.uniformUnitIntervalMeasure P ∧
      α < fwerOnNulls I₀ Statistics.uniformUnitIntervalMeasure
        (fun ω ↦ weightedStepDownRejectSet w crit (fun i ↦ P i ω)) := by
  set I₀ := upperRankSet σ r
  have hI₀ : I₀.Nonempty := upperRankSet_nonempty σ r
  set l := ∑ k ∈ I₀, w k
  have hl_eq : l = tailWeightSum w σ r := sum_upperRankSet_eq_tailWeightSum w σ r
  have hl_pos : 0 < l := by
    rw [hl_eq]
    exact tailWeightSum_pos hw σ r
  set τ := min (crit r) (1 / l)
  have hcrit_r_pos : 0 < crit r :=
    lt_of_le_of_lt (by
      rw [whpCriticalValue_apply]
      exact div_nonneg hα₀ (tailWeightSum_pos hw σ r).le) hgt
  have hτ₀ : 0 ≤ τ := le_min hcrit_r_pos.le (div_nonneg zero_le_one hl_pos.le)
  have hτ_crit : τ ≤ crit r := min_le_left _ _
  have hτ_inv : τ ≤ 1 / l := min_le_right _ _
  have hτ₁ : l * τ ≤ 1 := by
    calc
      l * τ ≤ l * (1 / l) := mul_le_mul_of_nonneg_left hτ_inv hl_pos.le
      _ = 1 := mul_one_div_cancel hl_pos.ne'
  refine ⟨I₀, lfcPValue I₀ w τ, hI₀, measurable_lfcPValue I₀ w τ,
    fun i ω ↦ lfcPValue_mem_Icc hw hτ₀ hτ₁ i ω, isSuperUniform_lfcPValue hw hτ₀ hτ₁, ?_⟩
  have hfwer :=
    mul_tau_le_fwerOnNulls_weightedStepDownRejectSet hw σ r hcrit_nonneg hτ₀ hτ_crit hτ₁
  have hlt_beta : α < l * τ := by
    dsimp [τ]
    rcases le_total (crit r) (1 / l) with hle | hle
    · rw [min_eq_left hle]
      rw [whpCriticalValue_apply, ← hl_eq, div_lt_iff₀ hl_pos] at hgt
      linarith
    · rw [min_eq_right hle, mul_one_div_cancel hl_pos.ne']
      exact hα₁
  exact lt_of_lt_of_le hlt_beta hfwer

/-- Any weighted step-down procedure strictly exceeding a WHP critical value for $\alpha \in [0, 1)$
fails general `ControlsFWER α`. -/
theorem not_controlsFWER_weightedStepDown_of_whpCriticalValue_lt
    {w : Fin m → ℝ} {crit : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (σ : Equiv.Perm (Fin m)) (r : Fin m)
    (hcrit_nonneg : ∀ j ≤ r, 0 ≤ crit j)
    (hgt : whpCriticalValue w α σ r < crit r) :
    ¬ ControlsFWER α (weightedStepDownRejectSet w crit) := by
  intro hctrl
  rcases exists_fwerOnNulls_gt_of_whpCriticalValue_lt hw hα₀ hα₁ σ r hcrit_nonneg hgt with
    ⟨I₀, P, _, hmeas, hIcc, hP, hlt⟩
  exact not_le_of_gt hlt (hctrl.fwerOnNulls_le hmeas (ae_of_all _ fun _ _ ↦ hIcc _ _) hP)

/-- Core step-down critical-value bound: any weighted $p$-value step-down procedure controlling
FWER at level $\alpha \in [0, 1)$ has critical values bounded by WHP's critical values. -/
theorem crit_le_whpCriticalValue_of_controlsFWER {w : Fin m → ℝ} {crit : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hctrl : ControlsFWER α (weightedStepDownRejectSet w crit))
    (σ : Equiv.Perm (Fin m)) (r : Fin m)
    (hcrit_nonneg : ∀ j ≤ r, 0 ≤ crit j) :
    crit r ≤ whpCriticalValue w α σ r := by
  by_contra hnot
  push Not at hnot
  exact not_controlsFWER_weightedStepDown_of_whpCriticalValue_lt hw hα₀ hα₁ σ r hcrit_nonneg
    hnot hctrl

/-- Uniform dominance of WHP: any FWER-controlling weighted $p$-value step-down procedure with
nonnegative $p$-values is contained in `whpRejectSet w α p`. -/
theorem weightedStepDownRejectSet_subset_whpRejectSet_of_controlsFWER
    {w : Fin m → ℝ} {crit : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hctrl : ControlsFWER α (weightedStepDownRejectSet w crit))
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    weightedStepDownRejectSet w crit p ⊆ whpRejectSet w α p := by
  intro h hh
  rw [mem_weightedStepDownRejectSet_iff] at hh
  rw [mem_whpRejectSet_iff]
  set σ := weightedSort w p
  have hcrit_nonneg : ∀ j ≤ σ.symm h, 0 ≤ crit j := fun j hj ↦
    (weightedPValue_nonneg hw hp (σ j)).trans (hh j hj)
  intro r hr
  have hcrit_r : crit r ≤ whpCriticalValue w α σ r :=
    crit_le_whpCriticalValue_of_controlsFWER hw hα₀ hα₁ hctrl σ r
      (fun j hj ↦ hcrit_nonneg j (hj.trans hr))
  exact (hh r hr).trans hcrit_r

/-- Uniform dominance of WHP stated in terms of `Dominates` when `0 ≤ crit j` for all `j`. -/
theorem dominates_whpRejectSet_of_controlsFWER {w : Fin m → ℝ} {crit : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hcrit_nonneg : ∀ j, 0 ≤ crit j)
    (hctrl : ControlsFWER α (weightedStepDownRejectSet w crit)) :
    Dominates (whpRejectSet w α) (weightedStepDownRejectSet w crit) := by
  intro p h hh
  rw [mem_weightedStepDownRejectSet_iff] at hh
  rw [mem_whpRejectSet_iff]
  intro r hr
  have hcrit_r : crit r ≤ whpCriticalValue w α (weightedSort w p) r :=
    crit_le_whpCriticalValue_of_controlsFWER hw hα₀ hα₁ hctrl (weightedSort w p) r
      (fun j _ ↦ hcrit_nonneg j)
  exact (hh r hr).trans hcrit_r

/-! ### Subset-Indexed Step-Down Rejection Helper and WHP Unimprovability -/

/-- If `i ∈ I₀` strictly minimizes a sorting score `score p` on `I₀` along `σ p`, all false nulls
vanish (`p j = 0`), false-null critical values are nonnegative, and `p i ≤ crit I₀ i`, then
`i ∈ subsetStepDownRejectSet σ crit p`. -/
theorem mem_subsetStepDownRejectSet_of_minElemIn_eq {I₀ : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ I₀) {p : Fin m → ℝ} (σ : (Fin m → ℝ) → Equiv.Perm (Fin m))
    (score : (Fin m → ℝ) → Fin m → ℝ) (crit : Finset (Fin m) → Fin m → ℝ)
    (hp0 : ∀ j ∉ I₀, p j = 0)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hpi : p i ≤ crit I₀ i)
    (hscore0 : ∀ j ∉ I₀, score p j = 0)
    (hscore_pos : ∀ k ∈ I₀, 0 < score p k)
    (hscore_mono : Monotone (score p ∘ σ p))
    (hscore_lt : ∀ j ∈ I₀, j ≠ i → score p i < score p j) :
    i ∈ subsetStepDownRejectSet σ crit p := by
  have hI₀ : I₀.Nonempty := ⟨i, hi⟩
  set π := σ p
  have hu_eq : upperRankSet π (minRankIn π I₀ hI₀) = I₀ :=
    upperRankSet_minRankIn_eq_of_monotone hI₀ hscore_mono hscore0 hscore_pos
  have hm_eq : minElemIn π I₀ hI₀ = i := by
    by_contra hne
    have hmem : minElemIn π I₀ hI₀ ∈ I₀ := minElemIn_mem π I₀ hI₀
    have hlt := hscore_lt (minElemIn π I₀ hI₀) hmem hne
    have hle := p_minElemIn_le hscore_mono I₀ hI₀ hi
    exact not_lt_of_ge hle hlt
  rw [mem_subsetStepDownRejectSet_iff]
  intro j hj
  have hsymm_i : π.symm i = minRankIn π I₀ hI₀ := by
    rw [← hm_eq, symm_minElemIn]
  change j ≤ π.symm i at hj
  rw [hsymm_i] at hj
  rcases lt_or_eq_of_le hj with hlt | rfl
  · have hj_not : π j ∉ I₀ := by
      intro hjI
      have hle := minRankIn_le_symm π I₀ hI₀ hjI
      rw [π.symm_apply_apply] at hle
      exact not_lt_of_ge hle hlt
    change p (π j) ≤ crit (upperRankSet π j) (π j)
    rw [hp0 (π j) hj_not]
    exact hcrit_nonneg (upperRankSet π j) (π j) hj_not
  · have hπ_r : π (minRankIn π I₀ hI₀) = i := by
      rw [← minElemIn_def, hm_eq]
    change p (π (minRankIn π I₀ hI₀)) ≤ crit (upperRankSet π (minRankIn π I₀ hI₀))
      (π (minRankIn π I₀ hI₀))
    rw [hπ_r, hu_eq]
    exact hpi

/-- Unified LFC exceedance helper for `subsetStepDownRejectSet`: on `whpLfcPValue I₀ w`, increasing
`crit I₀ i₀` strictly above `whpIntersectionCritical w α I₀ i₀` pushes the FWER strictly above `α`
whenever all other true-null critical values on `I₀` are at least `whpIntersectionCritical w α`,
all false-null critical values are nonnegative, and `score` orders `whpLfcPValue` on windows. -/
theorem fwerOnNulls_subsetStepDown_whpLfcPValue_gt {I₀ : Finset (Fin m)} {i₀ : Fin m}
    (hi₀ : i₀ ∈ I₀) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (σ : (Fin m → ℝ) → Equiv.Perm (Fin m))
    (score : (Fin m → ℝ) → Fin m → ℝ)
    (crit : Finset (Fin m) → Fin m → ℝ)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hcrit_ge : ∀ i ∈ I₀, whpIntersectionCritical w α I₀ i ≤ crit I₀ i)
    (hcrit_lt : whpIntersectionCritical w α I₀ i₀ < crit I₀ i₀)
    (hscore0 : ∀ p : Fin m → ℝ, (∀ j ∉ I₀, p j = 0) → ∀ j ∉ I₀, score p j = 0)
    (hscore_pos : ∀ p : Fin m → ℝ, (∀ k ∈ I₀, 0 < p k) → ∀ k ∈ I₀, 0 < score p k)
    (hscore_mono : ∀ p : Fin m → ℝ, (∀ j ∉ I₀, p j = 0) → (∀ k ∈ I₀, 0 < p k) →
      Monotone (score p ∘ σ p))
    (hscore_lt : ∀ {i : Fin m} {c ω : ℝ}, i ∈ I₀ → c ≤ 1 / ∑ k ∈ I₀, w k →
      ω ∈ Set.Ioc (0 : ℝ) 1 → ω ∈ lfcWindow I₀ w (1 / ∑ k ∈ I₀, w k) i c →
      ∀ j ∈ I₀, j ≠ i →
        score (fun k ↦ whpLfcPValue I₀ w k ω) i < score (fun k ↦ whpLfcPValue I₀ w k ω) j) :
    α < fwerOnNulls I₀ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ subsetStepDownRejectSet σ crit (fun i ↦ whpLfcPValue I₀ w i ω)) := by
  classical
  set W₀ := ∑ k ∈ I₀, w k
  have hI₀ : I₀.Nonempty := ⟨i₀, hi₀⟩
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
  set τ := 1 / W₀
  have hτ₀ : 0 ≤ τ := div_nonneg zero_le_one hW₀.le
  have hτ₁ : W₀ * τ ≤ 1 := sum_mul_one_div_le_one I₀ hw
  set c₀ := min (crit I₀ i₀ / w i₀) τ
  let cFn : Fin m → ℝ := fun i ↦ if i = i₀ then c₀ else α / W₀
  have hc_lt : α / W₀ < c₀ := by
    have h1 : α / W₀ < crit I₀ i₀ / w i₀ := by
      rw [whpIntersectionCritical_of_mem w α hi₀] at hcrit_lt
      rw [lt_div_iff₀ (hw i₀)]
      linarith [show (w i₀ / W₀) * α = (α / W₀) * w i₀ by ring]
    have h2 : α / W₀ < τ := div_lt_div_of_pos_right hα₁ hW₀
    exact lt_min h1 h2
  have hc₀ : ∀ i ∈ I₀, 0 ≤ cFn i := by
    intro i _
    dsimp [cFn]
    split_ifs with hi
    · exact (div_nonneg hα₀ hW₀.le).trans hc_lt.le
    · exact div_nonneg hα₀ hW₀.le
  have hcτ : ∀ i ∈ I₀, cFn i ≤ τ := by
    intro i _
    dsimp [cFn]
    split_ifs with hi
    · exact min_le_right _ _
    · exact div_le_div_of_nonneg_right hα₁.le hW₀.le
  have hdisj : (I₀ : Set (Fin m)).PairwiseDisjoint (fun i ↦ lfcWindow I₀ w τ i (cFn i)) :=
    fun i hi j hj hij ↦ disjoint_lfcWindow hw hτ₀ (hcτ i hi) (hcτ j hj) hi hj hij
  have hmeas_union : Statistics.uniformUnitIntervalMeasure.real
      (⋃ i ∈ I₀, lfcWindow I₀ w τ i (cFn i)) = ∑ i ∈ I₀, w i * cFn i := by
    rw [measureReal_biUnion_finset hdisj
      (fun _ _ ↦ by rw [lfcWindow_def]; exact measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact uniformUnitIntervalMeasure_real_lfcWindow hw hτ₀ hτ₁ hi (hc₀ i hi) (hcτ i hi)
  have hsum_gt : α < ∑ i ∈ I₀, w i * cFn i := by
    rw [← Finset.add_sum_erase I₀ (fun i ↦ w i * cFn i) hi₀]
    have hi₀_eq : w i₀ * cFn i₀ = w i₀ * c₀ := by simp [cFn]
    have hother_eq : ∑ i ∈ I₀.erase i₀, w i * cFn i = ∑ i ∈ I₀.erase i₀, w i * (α / W₀) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [cFn, hne]
    rw [hi₀_eq, hother_eq]
    have hbase : w i₀ * (α / W₀) + ∑ i ∈ I₀.erase i₀, w i * (α / W₀) = α := by
      rw [Finset.add_sum_erase I₀ (fun i ↦ w i * (α / W₀)) hi₀, ← Finset.sum_mul]
      exact mul_div_cancel₀ α hW₀.ne'
    have hstrict : w i₀ * (α / W₀) < w i₀ * c₀ := mul_lt_mul_of_pos_left hc_lt (hw i₀)
    linarith
  have hsub : ⋃ i ∈ I₀, lfcWindow I₀ w τ i (cFn i) ⊆
      {ω : ℝ | (subsetStepDownRejectSet σ crit (fun i ↦ whpLfcPValue I₀ w i ω) ∩ I₀).Nonempty} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨i, hi, hωi⟩
    have hω_Ioc : ω ∈ Set.Ioc (0 : ℝ) 1 :=
      lfcWindow_subset_Ioc hw hτ₀ hτ₁ hi (hcτ i hi) hωi
    set p : Fin m → ℝ := fun k ↦ whpLfcPValue I₀ w k ω
    have hp0 : ∀ j ∉ I₀, p j = 0 := fun j hj ↦ whpLfcPValue_of_not_mem w hj ω
    have hp_pos : ∀ k ∈ I₀, 0 < p k := fun k hk ↦ by
      rw [show p k = lfcPValue I₀ w τ k ω from whpLfcPValue_apply I₀ w k ω]
      exact lfcPValue_pos_of_mem hw hτ₀ hk hω_Ioc
    have hpi_le_crit : p i ≤ crit I₀ i := by
      have hpi : p i ≤ w i * cFn i := by
        rw [show p i = lfcPValue I₀ w τ i ω from whpLfcPValue_apply I₀ w i ω]
        exact (lfcPValue_le_iff_mem_lfcWindow hw (hc₀ i hi) (hcτ i hi) hi hω_Ioc).mpr hωi
      dsimp [cFn] at hpi
      split_ifs at hpi with hieq
      · subst hieq
        have hc_le : w i * c₀ ≤ crit I₀ i := by
          have : c₀ ≤ crit I₀ i / w i := min_le_left _ _
          rw [mul_comm]
          exact (le_div_iff₀ (hw i)).mp this
        exact hpi.trans hc_le
      · have hle_whp : w i * (α / W₀) ≤ whpIntersectionCritical w α I₀ i := by
          rw [whpIntersectionCritical_of_mem w α hi]
          linarith [show w i * (α / W₀) = (w i / W₀) * α by ring]
        exact hpi.trans (hle_whp.trans (hcrit_ge i hi))
    refine ⟨i, Finset.mem_inter.mpr ⟨?_, hi⟩⟩
    exact mem_subsetStepDownRejectSet_of_minElemIn_eq hi σ score crit hp0 hcrit_nonneg hpi_le_crit
      (hscore0 p hp0) (hscore_pos p hp_pos) (hscore_mono p hp0 hp_pos)
      (fun j hj hne ↦ hscore_lt hi (hcτ i hi) hω_Ioc hωi j hj hne)
  rw [fwerOnNulls_def]
  exact lt_of_lt_of_le hsum_gt (hmeas_union ▸ measureReal_mono hsub)

/-- Subset-critical unimprovability for WHP: if `crit` agrees with or exceeds WHP's intersection
critical values on `I₀`, is nonnegative off `I₀`, and strictly exceeds `whpIntersectionCritical` at
some `(I₀, i₀)` ($i_0 \in I_0$, $\alpha \in [0, 1)$), then `whpLfcPValue I₀ w` pushes FWER above
$\alpha$. -/
theorem exists_fwerOnNulls_gt_of_whpSubsetCritical_lt {I₀ : Finset (Fin m)} {i₀ : Fin m}
    (hi₀ : i₀ ∈ I₀) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (crit : Finset (Fin m) → Fin m → ℝ)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hcrit_ge : ∀ i ∈ I₀, whpIntersectionCritical w α I₀ i ≤ crit I₀ i)
    (hcrit_lt : whpIntersectionCritical w α I₀ i₀ < crit I₀ i₀) :
    α < fwerOnNulls I₀ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ subsetStepDownRejectSet (weightedSort w) crit
        (fun i ↦ whpLfcPValue I₀ w i ω)) := by
  refine fwerOnNulls_subsetStepDown_whpLfcPValue_gt hi₀ hw hα₀ hα₁ (weightedSort w)
    (weightedPValue w) crit hcrit_nonneg hcrit_ge hcrit_lt
    (fun p hp0 j hj ↦ by rw [weightedPValue_apply, hp0 j hj, zero_div])
    (fun p hp_pos k hk ↦ by rw [weightedPValue_apply]; exact div_pos (hp_pos k hk) (hw k))
    (fun p _ _ ↦ monotone_weightedSort w p) ?_
  intro i c ω hi hc hω hωi j hj hji
  set W₀ := ∑ k ∈ I₀, w k
  have hI₀ : I₀.Nonempty := ⟨i, hi⟩
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
  have hτ₀ : 0 ≤ 1 / W₀ := div_nonneg zero_le_one hW₀.le
  have hlt_tau : lfcPValue I₀ w (1 / W₀) i ω ≤ w i * (1 / W₀) := by
    have hwin := hωi
    rw [lfcWindow_def] at hwin
    have hc_le : w i * c ≤ w i * (1 / W₀) := mul_le_mul_of_nonneg_left hc (hw i).le
    have hω_tau : ω ∈ lfcWindow I₀ w (1 / W₀) i (1 / W₀) := by
      rw [lfcWindow_def]
      exact ⟨hwin.1, hwin.2.trans (by linarith)⟩
    exact (lfcPValue_le_iff_mem_lfcWindow hw hτ₀ le_rfl hi hω).mpr hω_tau
  have hgt_j : w j * (1 / W₀) < lfcPValue I₀ w (1 / W₀) j ω :=
    mul_tau_lt_lfcPValue_of_mem_lfcWindow_ne hw hτ₀ hc hi hj hji.symm hω hωi
  rw [weightedPValue_apply, weightedPValue_apply, div_lt_div_iff₀ (hw i) (hw j)]
  have h1 : whpLfcPValue I₀ w i ω * w j ≤ (w i * (1 / W₀)) * w j := by
    rw [whpLfcPValue_apply]
    exact mul_le_mul_of_nonneg_right hlt_tau (hw j).le
  have h2 : (w j * (1 / W₀)) * w i < whpLfcPValue I₀ w j ω * w i := by
    rw [whpLfcPValue_apply]
    exact mul_lt_mul_of_pos_right hgt_j (hw i)
  linarith

theorem not_controlsFWER_whpSubsetCritical_of_lt {I₀ : Finset (Fin m)} {i₀ : Fin m}
    (hi₀ : i₀ ∈ I₀) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (crit : Finset (Fin m) → Fin m → ℝ)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hcrit_ge : ∀ i ∈ I₀, whpIntersectionCritical w α I₀ i ≤ crit I₀ i)
    (hcrit_lt : whpIntersectionCritical w α I₀ i₀ < crit I₀ i₀) :
    ¬ ControlsFWER α (subsetStepDownRejectSet (weightedSort w) crit) := by
  intro hctrl
  have hgt := exists_fwerOnNulls_gt_of_whpSubsetCritical_lt hi₀ hw hα₀ hα₁ crit hcrit_nonneg
    hcrit_ge hcrit_lt
  have hle := hctrl.fwerOnNulls_le (measurable_whpLfcPValue I₀ w)
    (ae_of_all _ fun ω i ↦ whpLfcPValue_mem_Icc I₀ hw i ω) (isSuperUniform_whpLfcPValue I₀ hw)
  exact not_le_of_gt hgt hle

end Papers.arxiv_2604_20016
