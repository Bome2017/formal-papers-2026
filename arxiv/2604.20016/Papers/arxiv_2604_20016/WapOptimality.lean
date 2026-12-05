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

public import Papers.arxiv_2604_20016.Optimality

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 6.2: Conditional Optimality of WAP and Unbalanced-Weight Counterexample

Formalizes Section 6.2 (`\label{optimality}`) and Section 10.7 of Li and Guo, *Weighted Holm
Procedures: Theory, Properties, and Recommendations* (`arXiv:2604.20016v1`):

1. **Weight-ratio condition**:
   - `WeightRatioCondition w α` and equivalence `weightRatioCondition_iff_div_ge` with
     $\min_i w_i / \max_i w_i \ge \alpha$.
2. **Sharpness and critical-value unimprovability of WAP (Proposition 6.2, `\label{optwap}`)**:
   - Under `WeightRatioCondition w α`, WAP attains exact $\mathrm{FWER} = \alpha$ on the paper's
     independent-$U_2^j$ mixture LFC measure `indepLfcMeasure`
     (`fwerOnNulls_wapRejectSet_indepLfcMeasure_eq`), and no subset-indexed critical value can be
     increased without violating `ControlsFWER` (`exists_fwerOnNulls_gt_of_wapSubsetCritical_lt`,
     `not_controlsFWER_wapSubsetCritical_of_lt`).
   - Under the 1D LFC coupling `whpLfcPValue`, WAP attains $\mathrm{FWER} = \alpha$ and subset
     unimprovability unconditionally across all positive weights
     (`fwerOnNulls_wapRejectSet_whpLfcPValue_eq`,
     `exists_fwerOnNulls_gt_of_wapSubsetCritical_lt_of_whpLfcPValue`).
3. **Failure outside the weight-ratio region (Remark 6.1, `WHP_R1.tex:518-523, 1142-1146`)**:
   - Whenever `WeightRatioCondition w α` fails for $\alpha \in (0, 1)$, the paper's
     `indepLfcMeasure` yields strict inequality $\mathrm{FWER}(\mathrm{WAP}) < \alpha$
     (`fwerOnNulls_wapRejectSet_lt_alpha_of_not_weightRatioCondition`).
   - Concrete two-hypothesis witness $w = (1, 10)$, $\alpha = 1/2$
     (`not_weightRatioCondition_remark6_1`,
     `remark6_1_wapRejectSet_empty_and_whpRejectSet_nonempty`,
     `fwerOnNulls_wapRejectSet_remark6_1PValue_eq`, `fwerOnNulls_whpRejectSet_remark6_1PValue_eq`).

## Main declarations

- `WeightRatioCondition`, `weightRatioCondition_iff`, `weightRatioCondition_iff_div_ge`.
- `wapRejectSet_whpLfcPValue_inter_nonempty_iff`, `fwerOnNulls_wapRejectSet_whpLfcPValue_eq`,
  `fwerOnNulls_wapRejectSet_indepLfcMeasure_eq`.
- `exists_fwerOnNulls_gt_of_wapSubsetCritical_lt_of_whpLfcPValue`,
  `exists_fwerOnNulls_gt_of_wapSubsetCritical_lt`, `not_controlsFWER_wapSubsetCritical_of_lt`.
- `fwerOnNulls_wapRejectSet_lt_alpha_of_not_weightRatioCondition`,
  `not_weightRatioCondition_remark6_1`, `remark6_1_wapRejectSet_empty_and_whpRejectSet_nonempty`,
  `fwerOnNulls_wapRejectSet_remark6_1PValue_eq`, `fwerOnNulls_whpRejectSet_remark6_1PValue_eq`.

## Source correspondence

From `WHP_R1.tex`:
- Section 6.2 & Section 10.7 (`\label{optwap}`, lines 505–528, 1110–1163):
  `WeightRatioCondition`, `weightRatioCondition_iff_div_ge`,
  `fwerOnNulls_wapRejectSet_whpLfcPValue_eq`, `fwerOnNulls_wapRejectSet_indepLfcMeasure_eq`,
  `exists_fwerOnNulls_gt_of_wapSubsetCritical_lt`, `not_controlsFWER_wapSubsetCritical_of_lt`,
  `fwerOnNulls_wapRejectSet_lt_alpha_of_not_weightRatioCondition`.
- Remark 6.1 (lines 518–523): `not_weightRatioCondition_remark6_1`,
  `remark6_1_wapRejectSet_empty_and_whpRejectSet_nonempty`,
  `fwerOnNulls_wapRejectSet_remark6_1PValue_eq`, `fwerOnNulls_whpRejectSet_remark6_1PValue_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### Weight-Ratio Condition and LFC Sharpness of WAP -/

/-- The weight-ratio condition $\frac{\min_i w_i}{\max_i w_i} \ge \alpha$ (equivalently
$\alpha w_i \le w_j$ for all $i, j$). -/
def WeightRatioCondition (w : Fin m → ℝ) (α : ℝ) : Prop :=
  ∀ i j : Fin m, α * w i ≤ w j

theorem weightRatioCondition_iff (w : Fin m → ℝ) (α : ℝ) :
    WeightRatioCondition w α ↔ ∀ i j : Fin m, α * w i ≤ w j := by
  unfold WeightRatioCondition; rfl

/-- On a nonempty hypothesis index set with positive weights $w_i > 0$, `WeightRatioCondition w α`
is equivalent to $\frac{\min_i w_i}{\max_i w_i} \ge \alpha$. -/
theorem weightRatioCondition_iff_div_ge [Nonempty (Fin m)] {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) :
    WeightRatioCondition w α ↔
      α ≤ (Finset.univ.inf' Finset.univ_nonempty w) /
        (Finset.univ.sup' Finset.univ_nonempty w) := by
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty w := by
    rcases Finset.univ_nonempty (α := Fin m) with ⟨i₀, hi₀⟩
    exact lt_of_lt_of_le (hw i₀) (Finset.le_sup' w hi₀)
  rw [weightRatioCondition_iff, le_div_iff₀ hsup_pos]
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    rw [hj, hi]
    exact h i j
  · intro h i j
    have hi : w i ≤ Finset.univ.sup' Finset.univ_nonempty w :=
      Finset.le_sup' w (Finset.mem_univ i)
    have hj : Finset.univ.inf' Finset.univ_nonempty w ≤ w j :=
      Finset.inf'_le w (Finset.mem_univ j)
    by_cases hα : 0 ≤ α
    · exact (mul_le_mul_of_nonneg_left hi hα).trans (h.trans hj)
    · push Not at hα
      exact (mul_neg_of_neg_of_pos hα (hw i)).le.trans (hw j).le

/-- On $(0, 1]$, the WAP rejection event under the 1D LFC coupling `whpLfcPValue I₀ w` coincides
with the union of the disjoint selection windows
$\bigcup_{i \in I_0} \mathrm{lfcWindow}\, I_0\, w\, (1 / W_0)\, i\, (\alpha / W_0)$. -/
theorem wapRejectSet_whpLfcPValue_inter_nonempty_iff (I₀ : Finset (Fin m))
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    (wapRejectSet w α (fun i ↦ whpLfcPValue I₀ w i ω) ∩ I₀).Nonempty ↔
      ∃ i ∈ I₀, ω ∈ lfcWindow I₀ w (1 / ∑ k ∈ I₀, w k) i (α / ∑ k ∈ I₀, w k) := by
  rcases hα with ⟨hα0, hα1⟩
  set p : Fin m → ℝ := fun i ↦ whpLfcPValue I₀ w i ω
  set W₀ := ∑ k ∈ I₀, w k
  constructor
  · intro hne
    have hsub := wapRejectSet_subset_whpRejectSet hw hα0 p
    have hne_whp : (whpRejectSet w α p ∩ I₀).Nonempty :=
      hne.mono (Finset.inter_subset_inter_right hsub)
    have hI₀ : I₀.Nonempty := hne.mono Finset.inter_subset_right
    have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
    rcases (whpRejectSet_inter_nonempty_iff_exists_le hw hα0
      (fun j hj ↦ whpLfcPValue_of_not_mem w hj ω)).mp hne_whp with ⟨i, hi, hpi⟩
    refine ⟨i, hi, ?_⟩
    have hmul : (w i / W₀) * α = w i * (α / W₀) := by ring
    rw [hmul] at hpi
    refine (lfcPValue_le_iff_mem_lfcWindow hw (div_nonneg hα0 hW₀.le)
      (div_le_div_of_nonneg_right hα1 hW₀.le) hi hω).mp ?_
    rwa [← whpLfcPValue_apply I₀ w i ω]
  · rintro ⟨i, hi, hωi⟩
    have hI₀ : I₀.Nonempty := ⟨i, hi⟩
    have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
    set τ := 1 / W₀
    set c := α / W₀
    have hc0 : 0 ≤ c := div_nonneg hα0 hW₀.le
    have hcτ : c ≤ τ := div_le_div_of_nonneg_right hα1 hW₀.le
    have hτ0 : 0 ≤ τ := div_nonneg zero_le_one hW₀.le
    have hpi : p i ≤ w i * c := by
      change whpLfcPValue I₀ w i ω ≤ w i * c
      rw [whpLfcPValue_apply]
      exact (lfcPValue_le_iff_mem_lfcWindow hw hc0 hcτ hi hω).mpr hωi
    refine ⟨i, Finset.mem_inter.mpr ⟨?_, hi⟩⟩
    rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet hw hα0 p, mem_ctpRejectSet_iff]
    intro S hiS
    have hS : S.Nonempty := ⟨i, hiS⟩
    rw [wapLocalTest_eq_one_iff]
    refine ⟨hS, ?_⟩
    set mS := minElemIn (rawSort p) S hS
    have hS_pos : 0 < ∑ l ∈ S, w l := Finset.sum_pos (fun l _ ↦ hw l) hS
    by_cases hmS_I₀ : mS ∈ I₀
    · have hmS_eq : mS = i := by
        by_contra hne
        have hlt : p i < p mS := by
          change whpLfcPValue I₀ w i ω < whpLfcPValue I₀ w mS ω
          rw [whpLfcPValue_apply, whpLfcPValue_apply]
          exact lfcPValue_lt_of_mem_lfcWindow_ne hw hτ0 hcτ hi hmS_I₀ (Ne.symm hne) hω hωi
        exact not_le_of_gt hlt (p_minElemIn_rawSort_le p S hS hiS)
      have hsub_I₀ : S ⊆ I₀ := by
        intro j hjS
        by_contra hjnot
        have hpj : p j = 0 := whpLfcPValue_of_not_mem w hjnot ω
        have hpi_pos : 0 < p i := by
          change 0 < whpLfcPValue I₀ w i ω
          rw [whpLfcPValue_apply]
          exact lfcPValue_pos_of_mem hw hτ0 hi hω
        have hle : p mS ≤ p j := p_minElemIn_rawSort_le p S hS hjS
        rw [hmS_eq, hpj] at hle
        exact not_lt_of_ge hle hpi_pos
      have hsum_le : ∑ l ∈ S, w l ≤ W₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_I₀ fun k _ _ ↦ (hw k).le
      change p mS ≤ (w mS / ∑ l ∈ S, w l) * α
      rw [hmS_eq]
      have hpi' : p i ≤ (w i / W₀) * α := by
        calc
          p i ≤ w i * c := hpi
          _ = (w i / W₀) * α := by dsimp [c]; ring
      exact hpi'.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (hw i).le hS_pos hsum_le) hα0)
    · have hpmS : p mS = 0 := whpLfcPValue_of_not_mem w hmS_I₀ ω
      change p mS ≤ (w mS / ∑ l ∈ S, w l) * α
      rw [hpmS]
      exact mul_nonneg (div_nonneg (hw mS).le hS_pos.le) hα0

/-- Under the coupled 1D LFC distribution `whpLfcPValue I₀ w`, WAP attains equality
$\mathrm{FWER} = \alpha$ for all positive weights and $\alpha \in [0, 1]$. -/
theorem fwerOnNulls_wapRejectSet_whpLfcPValue_eq {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fwerOnNulls I₀ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ wapRejectSet w α (fun i ↦ whpLfcPValue I₀ w i ω)) = α := by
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
      {ω : ℝ | (wapRejectSet w α (fun i ↦ whpLfcPValue I₀ w i ω) ∩ I₀).Nonempty} =
      Set.Ioc (0 : ℝ) 1 ∩ (⋃ i ∈ I₀, lfcWindow I₀ w τ i c) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact and_congr_right fun hω ↦
      wapRejectSet_whpLfcPValue_inter_nonempty_iff I₀ hw ⟨hα0, hα1⟩ hω
  rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq,
    uniformUnitIntervalMeasure_real_biUnion_lfcWindow hw hτ0 hτ1 hc0 hcτ]
  dsimp [c]
  exact mul_div_cancel₀ α hW₀.ne'

/-- Under `WeightRatioCondition w α`, WAP attains equality $\mathrm{FWER} = \alpha$ under the
independent-$U_2^j$ mixture LFC measure `indepLfcMeasure I₀ w`. -/
theorem fwerOnNulls_wapRejectSet_indepLfcMeasure_eq {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hratio : WeightRatioCondition w α) :
    fwerOnNulls I₀ (indepLfcMeasure I₀ w) (wapRejectSet w α) = α := by
  rcases hα with ⟨hα0, hα1⟩
  set W₀ := ∑ k ∈ I₀, w k
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
  rw [fwerOnNulls_def, indepLfcMeasure_real_apply hw]
  have hbranch : ∀ i ∈ I₀,
      (branchMeasure I₀ w i).real {p : Fin m → ℝ | (wapRejectSet w α p ∩ I₀).Nonempty} = α := by
    intro i hi
    have hae : {p : Fin m → ℝ | (wapRejectSet w α p ∩ I₀).Nonempty} =ᵐ[branchMeasure I₀ w i]
        {p : Fin m → ℝ | p i ≤ (w i / W₀) * α} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_branchMeasure hw hi] with p ⟨_, hp0, hpi_pos, hpo⟩
      change (wapRejectSet w α p ∩ I₀).Nonempty ↔ p i ≤ (w i / W₀) * α
      constructor
      · intro hne
        have hwhp : (whpRejectSet w α p ∩ I₀).Nonempty :=
          hne.mono (Finset.inter_subset_inter_right (wapRejectSet_subset_whpRejectSet hw hα0 p))
        rcases (whpRejectSet_inter_nonempty_iff_exists_le hw hα0 hp0).mp hwhp with ⟨k, hk, hpk⟩
        by_cases hki : k = i
        · exact hki ▸ hpk
        · exfalso
          have hgt : w k / W₀ < p k := (hpo k (Finset.mem_erase.mpr ⟨hki, hk⟩)).1
          have hle : (w k / W₀) * α ≤ w k / W₀ :=
            mul_le_of_le_one_right (div_nonneg (hw k).le hW₀.le) hα1
          linarith
      · intro hpi
        refine ⟨i, Finset.mem_inter.mpr ⟨?_, hi⟩⟩
        rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet hw hα0 p, mem_ctpRejectSet_iff]
        intro S hiS
        have hS : S.Nonempty := ⟨i, hiS⟩
        rw [wapLocalTest_eq_one_iff]
        refine ⟨hS, ?_⟩
        set mS := minElemIn (rawSort p) S hS
        have hS_pos : 0 < ∑ l ∈ S, w l := Finset.sum_pos (fun l _ ↦ hw l) hS
        by_cases hmS_I₀ : mS ∈ I₀
        · have hmS_eq : mS = i := by
            by_contra hne
            have hgt : w mS / W₀ < p mS := (hpo mS (Finset.mem_erase.mpr ⟨hne, hmS_I₀⟩)).1
            have hrat : (w i / W₀) * α ≤ w mS / W₀ := by
              rw [div_mul_eq_mul_div, mul_comm (w i) α]
              exact div_le_div_of_nonneg_right
                ((weightRatioCondition_iff w α).mp hratio i mS) hW₀.le
            have hlt : p i < p mS := (hpi.trans hrat).trans_lt hgt
            exact not_le_of_gt hlt (p_minElemIn_rawSort_le p S hS hiS)
          have hsub_I₀ : S ⊆ I₀ := by
            intro j hjS
            by_contra hjnot
            have hpj : p j = 0 := hp0 j hjnot
            have hle : p mS ≤ p j := p_minElemIn_rawSort_le p S hS hjS
            rw [hmS_eq, hpj] at hle
            exact not_lt_of_ge hle hpi_pos.1
          have hsum_le : ∑ l ∈ S, w l ≤ W₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_I₀ fun k _ _ ↦ (hw k).le
          change p mS ≤ (w mS / ∑ l ∈ S, w l) * α
          rw [hmS_eq]
          exact hpi.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (hw i).le hS_pos hsum_le) hα0)
        · have hpmS : p mS = 0 := hp0 mS hmS_I₀
          change p mS ≤ (w mS / ∑ l ∈ S, w l) * α
          rw [hpmS]
          exact mul_nonneg (div_nonneg (hw mS).le hS_pos.le) hα0
    rw [measureReal_congr hae, branchMeasure_real_eval_le, branchCoordMeasure_self w hi]
    have hpos_i : 0 < w i / W₀ := div_pos (hw i) hW₀
    have hupper : (w i / W₀) * α ≤ w i / W₀ :=
      mul_le_of_le_one_right hpos_i.le hα1
    rw [unifIccMeasure_real_Iic_of_mem_Icc hpos_i (mul_nonneg hpos_i.le hα0) hupper,
      sub_zero, sub_zero, mul_div_cancel_left₀ _ hpos_i.ne']
  calc
    ∑ i ∈ I₀, (w i / W₀) * (branchMeasure I₀ w i).real {p | (wapRejectSet w α p ∩ I₀).Nonempty}
      = ∑ i ∈ I₀, (w i / W₀) * α :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hbranch i hi]
    _ = (∑ i ∈ I₀, w i / W₀) * α := by rw [← Finset.sum_mul]
    _ = α := by rw [← Finset.sum_div, div_self hW₀.ne', one_mul]

/-! ### Subset-Critical Unimprovability of WAP -/

/-- Subset-critical unimprovability for WAP under `whpLfcPValue` (holding for all positive
weights and $\alpha \in [0, 1)$). -/
theorem exists_fwerOnNulls_gt_of_wapSubsetCritical_lt_of_whpLfcPValue
    {I₀ : Finset (Fin m)} {i₀ : Fin m}
    (hi₀ : i₀ ∈ I₀) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (crit : Finset (Fin m) → Fin m → ℝ)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hcrit_ge : ∀ i ∈ I₀, whpIntersectionCritical w α I₀ i ≤ crit I₀ i)
    (hcrit_lt : whpIntersectionCritical w α I₀ i₀ < crit I₀ i₀) :
    α < fwerOnNulls I₀ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ subsetStepDownRejectSet rawSort crit (fun i ↦ whpLfcPValue I₀ w i ω)) := by
  refine fwerOnNulls_subsetStepDown_whpLfcPValue_gt hi₀ hw hα₀ hα₁ rawSort (fun p ↦ p) crit
    hcrit_nonneg hcrit_ge hcrit_lt (fun _ hp0 ↦ hp0) (fun _ hp_pos ↦ hp_pos)
    (fun p _ _ ↦ monotone_rawSort p) ?_
  intro i c ω hi hc hω hωi j hj hji
  set W₀ := ∑ k ∈ I₀, w k
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) ⟨i, hi⟩
  have hτ₀ : 0 ≤ 1 / W₀ := div_nonneg zero_le_one hW₀.le
  dsimp only
  rw [whpLfcPValue_apply, whpLfcPValue_apply]
  exact lfcPValue_lt_of_mem_lfcWindow_ne hw hτ₀ hc hi hj hji.symm hω hωi

/-- Conditional critical-value unimprovability of WAP under the independent-$U_2^j$ LFC measure:
provided `WeightRatioCondition w α`, increasing `crit I₀ i₀` strictly above
`whpIntersectionCritical w α I₀ i₀` pushes the FWER under `indepLfcMeasure I₀ w` strictly above
$\alpha$. -/
theorem exists_fwerOnNulls_gt_of_wapSubsetCritical_lt
    {I₀ : Finset (Fin m)} {i₀ : Fin m}
    (hi₀ : i₀ ∈ I₀) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hratio : WeightRatioCondition w α)
    (crit : Finset (Fin m) → Fin m → ℝ)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hcrit_ge : ∀ i ∈ I₀, whpIntersectionCritical w α I₀ i ≤ crit I₀ i)
    (hcrit_lt : whpIntersectionCritical w α I₀ i₀ < crit I₀ i₀) :
    α < fwerOnNulls I₀ (indepLfcMeasure I₀ w) (subsetStepDownRejectSet rawSort crit) := by
  set W₀ := ∑ k ∈ I₀, w k
  have hI₀ : I₀.Nonempty := ⟨i₀, hi₀⟩
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun k _ ↦ hw k) hI₀
  set E : Set (Fin m → ℝ) :=
    {p : Fin m → ℝ | (subsetStepDownRejectSet rawSort crit p ∩ I₀).Nonempty}
  let rectBase : Fin m → Set (Fin m → ℝ) := fun i ↦ Set.univ.pi fun k ↦
    if k ∈ I₀ then (if k = i then Set.Ioc 0 ((w i / W₀) * α) else Set.Ioc (w k / W₀) 1)
    else {0}
  have hbase_sub : ∀ i ∈ I₀, rectBase i ⊆ E := by
    intro i hi p hp
    simp only [rectBase, Set.mem_pi, Set.mem_univ, forall_true_left] at hp
    have hp0 : ∀ j ∉ I₀, p j = 0 := by
      intro j hj
      have hj' := hp j
      rw [ite_eq_right hj] at hj'
      exact Set.mem_singleton_iff.mp hj'
    have hpi_mem : p i ∈ Set.Ioc 0 ((w i / W₀) * α) := by
      have hi' := hp i
      rw [ite_eq_left hi, ite_eq_left rfl] at hi'
      exact hi'
    have hpk_pos : ∀ k ∈ I₀, 0 < p k := by
      intro k hk
      by_cases hki : k = i
      · subst hki; exact hpi_mem.1
      · have hk' := hp k
        rw [ite_eq_left hk, ite_eq_right hki] at hk'
        exact lt_trans (div_pos (hw k) hW₀) hk'.1
    have hpi_le : p i ≤ crit I₀ i := by
      have hwhp : (w i / W₀) * α ≤ whpIntersectionCritical w α I₀ i := by
        rw [whpIntersectionCritical_of_mem w α hi]
      exact hpi_mem.2.trans (hwhp.trans (hcrit_ge i hi))
    have hlt_other : ∀ j ∈ I₀, j ≠ i → p i < p j := by
      intro j hj hji
      have hj' := hp j
      rw [ite_eq_left hj, ite_eq_right hji] at hj'
      have hrat : (w i / W₀) * α ≤ w j / W₀ := by
        rw [div_mul_eq_mul_div, mul_comm (w i) α]
        exact div_le_div_of_nonneg_right ((weightRatioCondition_iff w α).mp hratio i j) hW₀.le
      exact (hpi_mem.2.trans hrat).trans_lt hj'.1
    refine ⟨i, Finset.mem_inter.mpr ⟨?_, hi⟩⟩
    exact mem_subsetStepDownRejectSet_of_minElemIn_eq hi rawSort (fun q ↦ q) crit hp0
      hcrit_nonneg hpi_le hp0 hpk_pos (monotone_rawSort p) hlt_other
  have hbase_meas_eq : ∀ i ∈ I₀, (branchMeasure I₀ w i).real (rectBase i) = α := by
    intro i hi
    rw [branchMeasure_real_pi]
    have hprod : ∏ k : Fin m, (branchCoordMeasure I₀ w i k).real
        (if k ∈ I₀ then (if k = i then Set.Ioc 0 ((w i / W₀) * α) else Set.Ioc (w k / W₀) 1)
          else {0}) =
        (branchCoordMeasure I₀ w i i).real (Set.Ioc 0 ((w i / W₀) * α)) := by
      rw [Finset.prod_eq_single i]
      · rw [ite_eq_left hi, ite_eq_left rfl]
      · intro k _ hki
        by_cases hkI : k ∈ I₀
        · rw [ite_eq_left hkI, ite_eq_right hki, branchCoordMeasure_of_mem_ne w i hkI hki]
          have hwk_lt_one : w k / W₀ < 1 := by
            rw [div_lt_one hW₀]
            have hsub : ({i, k} : Finset (Fin m)) ⊆ I₀ := by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact hi
              · rcases Finset.mem_singleton.mp hr' with rfl; exact hkI
            have hsum : w i + w k ≤ W₀ := by
              rw [← Finset.sum_pair hki.symm]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ (hw r).le
            linarith [hw i]
          rw [unifIccMeasure_real_Ioc_of_subset hwk_lt_one le_rfl hwk_lt_one.le le_rfl,
            div_self (sub_pos.mpr hwk_lt_one).ne']
        · rw [ite_eq_right hkI, branchCoordMeasure_of_notMem w i hkI, Measure.real,
            Measure.dirac_apply_of_mem (Set.mem_singleton 0), ENNReal.toReal_one]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    rw [hprod, branchCoordMeasure_self w hi]
    have hpos_i : 0 < w i / W₀ := div_pos (hw i) hW₀
    have hupper : (w i / W₀) * α ≤ w i / W₀ := mul_le_of_le_one_right hpos_i.le hα₁.le
    rw [unifIccMeasure_real_Ioc_of_subset hpos_i le_rfl (mul_nonneg hpos_i.le hα₀) hupper,
      sub_zero, sub_zero, mul_div_cancel_left₀ _ hpos_i.ne']
  have hbranch_ge : ∀ i ∈ I₀, α ≤ (branchMeasure I₀ w i).real E := by
    intro i hi
    rw [← hbase_meas_eq i hi]
    exact measureReal_mono (μ := branchMeasure I₀ w i) (hbase_sub i hi)
  set t : ℝ := min (crit I₀ i₀) (w i₀ / W₀)
  have ht_gt : (w i₀ / W₀) * α < t := by
    have h1 : (w i₀ / W₀) * α < crit I₀ i₀ := by
      rwa [← whpIntersectionCritical_of_mem w α hi₀]
    have h2 : (w i₀ / W₀) * α < w i₀ / W₀ := mul_lt_of_lt_one_right (div_pos (hw i₀) hW₀) hα₁
    exact lt_min h1 h2
  have ht_le_w : t ≤ w i₀ / W₀ := min_le_right _ _
  have ht_le_crit : t ≤ crit I₀ i₀ := min_le_left _ _
  let rectExtra : Set (Fin m → ℝ) := Set.univ.pi fun k ↦
    if k ∈ I₀ then (if k = i₀ then Set.Ioc ((w i₀ / W₀) * α) t else Set.Ioc (max t (w k / W₀)) 1)
    else {0}
  have hextra_sub : rectExtra ⊆ E := by
    intro p hp
    simp only [rectExtra, Set.mem_pi, Set.mem_univ, forall_true_left] at hp
    have hp0 : ∀ j ∉ I₀, p j = 0 := by
      intro j hj
      have hj' := hp j
      rw [ite_eq_right hj] at hj'
      exact Set.mem_singleton_iff.mp hj'
    have hpi₀_mem : p i₀ ∈ Set.Ioc ((w i₀ / W₀) * α) t := by
      have hi' := hp i₀
      rw [ite_eq_left hi₀, ite_eq_left rfl] at hi'
      exact hi'
    have hpi₀_pos : 0 < p i₀ :=
      lt_of_le_of_lt (mul_nonneg (div_nonneg (hw i₀).le hW₀.le) hα₀) hpi₀_mem.1
    have hpk_pos : ∀ k ∈ I₀, 0 < p k := by
      intro k hk
      by_cases hki : k = i₀
      · subst hki; exact hpi₀_pos
      · have hk' := hp k
        rw [ite_eq_left hk, ite_eq_right hki] at hk'
        exact hpi₀_pos.trans_le (hpi₀_mem.2.trans ((le_max_left t _).trans hk'.1.le))
    have hpi₀_le : p i₀ ≤ crit I₀ i₀ := hpi₀_mem.2.trans ht_le_crit
    have hlt_other : ∀ j ∈ I₀, j ≠ i₀ → p i₀ < p j := by
      intro j hj hji
      have hj' := hp j
      rw [ite_eq_left hj, ite_eq_right hji] at hj'
      exact (hpi₀_mem.2.trans (le_max_left t _)).trans_lt hj'.1
    refine ⟨i₀, Finset.mem_inter.mpr ⟨?_, hi₀⟩⟩
    exact mem_subsetStepDownRejectSet_of_minElemIn_eq hi₀ rawSort (fun q ↦ q) crit hp0
      hcrit_nonneg hpi₀_le hp0 hpk_pos (monotone_rawSort p) hlt_other
  have hextra_disj : Disjoint (rectBase i₀) rectExtra := by
    rw [Set.disjoint_left]
    intro p hpb hpe
    have h1 : p i₀ ∈ Set.Ioc 0 ((w i₀ / W₀) * α) := by
      have := hpb i₀ (Set.mem_univ i₀)
      dsimp only at this
      rwa [ite_eq_left hi₀, ite_eq_left rfl] at this
    have h2 : p i₀ ∈ Set.Ioc ((w i₀ / W₀) * α) t := by
      have := hpe i₀ (Set.mem_univ i₀)
      dsimp only at this
      rwa [ite_eq_left hi₀, ite_eq_left rfl] at this
    exact not_le_of_gt h2.1 h1.2
  have hextra_meas : MeasurableSet rectExtra := by
    refine MeasurableSet.univ_pi fun k ↦ ?_
    split_ifs
    · exact measurableSet_Ioc
    · exact measurableSet_Ioc
    · exact measurableSet_singleton 0
  have hextra_pos : 0 < (branchMeasure I₀ w i₀).real rectExtra := by
    rw [branchMeasure_real_pi]
    refine Finset.prod_pos fun k _ ↦ ?_
    split_ifs with hkI hki
    · subst hki
      rw [branchCoordMeasure_self w hi₀]
      have hpos_i₀ : 0 < w k / W₀ := div_pos (hw k) hW₀
      rw [unifIccMeasure_real_Ioc_of_subset hpos_i₀ (mul_nonneg hpos_i₀.le hα₀) ht_gt.le ht_le_w,
        sub_zero]
      exact div_pos (sub_pos.mpr ht_gt) hpos_i₀
    · rw [branchCoordMeasure_of_mem_ne w i₀ hkI hki]
      have hsub : ({i₀, k} : Finset (Fin m)) ⊆ I₀ := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hi₀
        · rcases Finset.mem_singleton.mp hr' with rfl; exact hkI
      have hsum : w i₀ + w k ≤ W₀ := by
        rw [← Finset.sum_pair (Ne.symm hki)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ (hw r).le
      have hwi₀_lt_one : w i₀ / W₀ < 1 := by
        rw [div_lt_one hW₀]
        linarith [hw k]
      have hwk_lt_one : w k / W₀ < 1 := by
        rw [div_lt_one hW₀]
        linarith [hw i₀]
      have ht_lt_one : t < 1 := ht_le_w.trans_lt hwi₀_lt_one
      have hmax_lt_one : max t (w k / W₀) < 1 := max_lt ht_lt_one hwk_lt_one
      rw [unifIccMeasure_real_Ioc_of_subset hwk_lt_one (le_max_right t _) hmax_lt_one.le le_rfl]
      exact div_pos (sub_pos.mpr hmax_lt_one) (sub_pos.mpr hwk_lt_one)
    · rw [branchCoordMeasure_of_notMem w i₀ hkI, Measure.real,
        Measure.dirac_apply_of_mem (Set.mem_singleton 0), ENNReal.toReal_one]
      exact zero_lt_one
  have hbranch_gt : α < (branchMeasure I₀ w i₀).real E := by
    have hunion_eq :
        (branchMeasure I₀ w i₀).real (rectBase i₀ ∪ rectExtra) =
          (branchMeasure I₀ w i₀).real (rectBase i₀) + (branchMeasure I₀ w i₀).real rectExtra :=
      measureReal_union hextra_disj hextra_meas
    have hunion_le :
        (branchMeasure I₀ w i₀).real (rectBase i₀ ∪ rectExtra) ≤ (branchMeasure I₀ w i₀).real E :=
      measureReal_mono (μ := branchMeasure I₀ w i₀) (Set.union_subset (hbase_sub i₀ hi₀) hextra_sub)
    rw [hunion_eq, hbase_meas_eq i₀ hi₀] at hunion_le
    linarith
  rw [fwerOnNulls_def, indepLfcMeasure_real_apply hw]
  have hsum_gt :
      ∑ i ∈ I₀, (w i / W₀) * α <
        ∑ i ∈ I₀, (w i / W₀) * (branchMeasure I₀ w i).real E := by
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hbranch_ge i hi) (div_nonneg (hw i).le hW₀.le)
    · exact mul_lt_mul_of_pos_left hbranch_gt (div_pos (hw i₀) hW₀)
  have halpha_eq : ∑ i ∈ I₀, (w i / W₀) * α = α := by
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hW₀.ne', one_mul]
  exact halpha_eq ▸ hsum_gt

theorem not_controlsFWER_wapSubsetCritical_of_lt {I₀ : Finset (Fin m)} {i₀ : Fin m}
    (hi₀ : i₀ ∈ I₀) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hratio : WeightRatioCondition w α)
    (crit : Finset (Fin m) → Fin m → ℝ)
    (hcrit_nonneg : ∀ I, ∀ j ∉ I₀, 0 ≤ crit I j)
    (hcrit_ge : ∀ i ∈ I₀, whpIntersectionCritical w α I₀ i ≤ crit I₀ i)
    (hcrit_lt : whpIntersectionCritical w α I₀ i₀ < crit I₀ i₀) :
    ¬ ControlsFWER α (subsetStepDownRejectSet rawSort crit) := by
  intro hctrl
  have hgt := exists_fwerOnNulls_gt_of_wapSubsetCritical_lt hi₀ hw hα₀ hα₁ hratio crit hcrit_nonneg
    hcrit_ge hcrit_lt
  have hI₀ : I₀.Nonempty := ⟨i₀, hi₀⟩
  have hprob : IsProbabilityMeasure (indepLfcMeasure I₀ w) :=
    isProbabilityMeasure_indepLfcMeasure hI₀ hw
  have hle : fwerOnNulls I₀ (indepLfcMeasure I₀ w) (subsetStepDownRejectSet rawSort crit) ≤ α :=
    (controlsFWER_iff α _).mp hctrl I₀ (indepLfcMeasure I₀ w) hprob
      (ae_mem_Icc_indepLfcMeasure hw) (isSuperUniform_indepLfcMeasure hw)
  exact not_le_of_gt hgt hle

/-! ### Failure Outside the Weight-Ratio Region and Unbalanced Counterexample -/

/-- Failure of WAP sharpness under the paper's independent-$U_2^j$ LFC measure whenever
`WeightRatioCondition w α` is violated and $\alpha \in (0, 1)$:
$\mathrm{FWER}(\mathrm{WAP}) < \alpha$ strictly. -/
theorem fwerOnNulls_wapRejectSet_lt_alpha_of_not_weightRatioCondition
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hnratio : ¬ WeightRatioCondition w α) :
    fwerOnNulls (Finset.univ : Finset (Fin m)) (indepLfcMeasure Finset.univ w)
      (wapRejectSet w α) < α := by
  have hnot_all : ∃ i₀ j₀ : Fin m, w j₀ < α * w i₀ := by
    rw [weightRatioCondition_iff] at hnratio
    push Not at hnratio
    exact hnratio
  rcases hnot_all with ⟨i₀, j₀, hratio_lt⟩
  have hij : i₀ ≠ j₀ := by
    rintro rfl
    nlinarith [hw i₀]
  set W : ℝ := ∑ k : Fin m, w k
  have hW : 0 < W := Finset.sum_pos (fun k _ ↦ hw k) ⟨i₀, Finset.mem_univ i₀⟩
  set mid : ℝ := (w j₀ / W + (w i₀ / W) * α) / 2
  have hlt_wj_wiα : w j₀ / W < (w i₀ / W) * α := by
    rw [div_mul_eq_mul_div, mul_comm (w i₀) α]
    exact div_lt_div_of_pos_right hratio_lt hW
  have hwiα_lt : (w i₀ / W) * α < w i₀ / W :=
    mul_lt_of_lt_one_right (div_pos (hw i₀) hW) hα₁
  have hwi_le_one : w i₀ / W ≤ 1 :=
    (div_le_one hW).mpr (Finset.single_le_sum (fun k _ ↦ (hw k).le) (Finset.mem_univ i₀))
  have hwj_lt_one : w j₀ / W < 1 := by
    rw [div_lt_one hW]
    have hsum : w i₀ + w j₀ ≤ W := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (hw k).le
    linarith [hw i₀]
  have hmid1 : w j₀ / W < mid := by dsimp [mid]; linarith
  have hmid2 : mid < (w i₀ / W) * α := by dsimp [mid]; linarith
  have hmid_lt_one : mid < 1 := hmid2.trans (hwiα_lt.trans_le hwi_le_one)
  let s : Fin m → Set ℝ := fun k ↦
    if k = i₀ then Set.Ioc mid ((w i₀ / W) * α)
    else if k = j₀ then Set.Ioc (w j₀ / W) mid
    else Set.Ioc (w k / W) 1
  let R : Set (Fin m → ℝ) := Set.univ.pi s
  have hR_meas : MeasurableSet R := by
    refine MeasurableSet.univ_pi fun k ↦ ?_
    dsimp [s]
    split_ifs <;> exact measurableSet_Ioc
  have hR_pos : 0 < (branchMeasure Finset.univ w i₀).real R := by
    rw [branchMeasure_real_pi]
    refine Finset.prod_pos fun k _ ↦ ?_
    dsimp [s]
    split_ifs with hki hkj
    · subst hki
      rw [branchCoordMeasure_self w (Finset.mem_univ k)]
      have hsub := unifIccMeasure_real_Ioc_of_subset (div_pos (hw k) hW)
        ((div_pos (hw j₀) hW).le.trans hmid1.le) hmid2.le hwiα_lt.le
      rw [hsub]
      exact div_pos (sub_pos.mpr hmid2) (sub_pos.mpr (div_pos (hw k) hW))
    · subst hkj
      rw [branchCoordMeasure_of_mem_ne w i₀ (Finset.mem_univ k) hij.symm]
      have hsub := unifIccMeasure_real_Ioc_of_subset hwj_lt_one le_rfl hmid1.le hmid_lt_one.le
      rw [hsub]
      exact div_pos (sub_pos.mpr hmid1) (sub_pos.mpr hwj_lt_one)
    · rw [branchCoordMeasure_of_mem_ne w i₀ (Finset.mem_univ k) hki]
      have hwk_lt_one : w k / W < 1 := by
        rw [div_lt_one hW]
        have hsum : w i₀ + w k ≤ W := by
          rw [← Finset.sum_pair (Ne.symm hki)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ (hw r).le
        linarith [hw i₀]
      rw [unifIccMeasure_real_Ioc_of_subset hwk_lt_one le_rfl hwk_lt_one.le le_rfl,
        div_self (sub_pos.mpr hwk_lt_one).ne']
      exact zero_lt_one
  have hR_sub_whp : R ⊆ {p : Fin m → ℝ | (whpRejectSet w α p ∩ Finset.univ).Nonempty} := by
    intro p hp
    have hpi₀ : p i₀ ∈ Set.Ioc mid ((w i₀ / W) * α) := by
      have := hp i₀ (Set.mem_univ i₀)
      simpa [s] using this
    change (whpRejectSet w α p ∩ Finset.univ).Nonempty
    rw [whpRejectSet_inter_nonempty_iff_exists_le hw hα₀.le
      (fun j hj ↦ (hj (Finset.mem_univ j)).elim)]
    exact ⟨i₀, Finset.mem_univ i₀, hpi₀.2⟩
  have hR_disj_wap : Disjoint R {p : Fin m → ℝ | (wapRejectSet w α p ∩ Finset.univ).Nonempty} := by
    rw [Set.disjoint_left]
    rintro p hp ⟨r, hr⟩
    have hri : r ∈ wapRejectSet w α p := (Finset.mem_inter.mp hr).1
    rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet hw hα₀.le p, mem_ctpRejectSet_iff] at hri
    have hloc := (wapLocalTest_eq_one_iff w α p Finset.univ).mp
      (hri Finset.univ (Finset.mem_univ r))
    rcases hloc with ⟨hU, hle⟩
    set mU := minElemIn (rawSort p) Finset.univ hU
    have hpi₀ : p i₀ ∈ Set.Ioc mid ((w i₀ / W) * α) := by
      have := hp i₀ (Set.mem_univ i₀)
      simpa [s] using this
    have hpj₀ : p j₀ ∈ Set.Ioc (w j₀ / W) mid := by
      have := hp j₀ (Set.mem_univ j₀)
      simpa [s, hij.symm] using this
    have hmU_ne : mU ≠ i₀ := by
      intro heq
      have hle_j₀ : p mU ≤ p j₀ := p_minElemIn_rawSort_le p Finset.univ hU (Finset.mem_univ j₀)
      rw [heq] at hle_j₀
      linarith [hpi₀.1, hpj₀.2]
    have hmU_gt : (w mU / W) * α < p mU := by
      have hmU_lt : (w mU / W) * α < w mU / W :=
        mul_lt_of_lt_one_right (div_pos (hw mU) hW) hα₁
      have hp_mU := hp mU (Set.mem_univ mU)
      dsimp [s] at hp_mU
      split_ifs at hp_mU with h1 h2
      · exact absurd h1 hmU_ne
      · exact lt_of_lt_of_le (h2 ▸ hmU_lt) hp_mU.1.le
      · exact hmU_lt.trans hp_mU.1
    exact not_lt_of_ge hle hmU_gt
  have hbranch_whp : ∀ i : Fin m,
      (branchMeasure Finset.univ w i).real
        {p : Fin m → ℝ | (whpRejectSet w α p ∩ Finset.univ).Nonempty} = α := by
    intro i
    have hae : {p : Fin m → ℝ | (whpRejectSet w α p ∩ Finset.univ).Nonempty} =ᵐ[
        branchMeasure Finset.univ w i] {p : Fin m → ℝ | p i ≤ (w i / W) * α} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_branchMeasure hw (Finset.mem_univ i)] with p ⟨_, hp0, _, hpo⟩
      change (whpRejectSet w α p ∩ Finset.univ).Nonempty ↔ p i ≤ (w i / W) * α
      rw [whpRejectSet_inter_nonempty_iff_exists_le hw hα₀.le hp0]
      constructor
      · rintro ⟨k, hk, hpk⟩
        by_cases hki : k = i
        · exact hki ▸ hpk
        · exfalso
          have hgt : w k / W < p k := (hpo k (Finset.mem_erase.mpr ⟨hki, hk⟩)).1
          have hle : (w k / W) * α ≤ w k / W :=
            mul_le_of_le_one_right (div_nonneg (hw k).le hW.le) hα₁.le
          linarith
      · intro hpi
        exact ⟨i, Finset.mem_univ i, hpi⟩
    rw [measureReal_congr hae, branchMeasure_real_eval_le,
      branchCoordMeasure_self w (Finset.mem_univ i)]
    have hpos_i : 0 < w i / W := div_pos (hw i) hW
    rw [unifIccMeasure_real_Iic_of_mem_Icc hpos_i (mul_nonneg hpos_i.le hα₀.le)
      (mul_le_of_le_one_right hpos_i.le hα₁.le),
      sub_zero, sub_zero, mul_div_cancel_left₀ _ hpos_i.ne']
  have hbranch_le : ∀ i : Fin m,
      (branchMeasure Finset.univ w i).real
        {p : Fin m → ℝ | (wapRejectSet w α p ∩ Finset.univ).Nonempty} ≤ α := by
    intro i
    refine (measureReal_mono fun p hp ↦ ?_).trans (hbranch_whp i).le
    exact hp.mono (Finset.inter_subset_inter_right (wapRejectSet_subset_whpRejectSet hw hα₀.le p))
  have hbranch_lt :
      (branchMeasure Finset.univ w i₀).real
        {p : Fin m → ℝ | (wapRejectSet w α p ∩ Finset.univ).Nonempty} < α := by
    have hsub_sdiff : {p : Fin m → ℝ | (wapRejectSet w α p ∩ Finset.univ).Nonempty} ⊆
        {p : Fin m → ℝ | (whpRejectSet w α p ∩ Finset.univ).Nonempty} \ R := by
      intro p hp
      exact ⟨hp.mono
        (Finset.inter_subset_inter_right (wapRejectSet_subset_whpRejectSet hw hα₀.le p)),
        Set.disjoint_right.mp hR_disj_wap hp⟩
    have hsdiff := measureReal_sdiff (μ := branchMeasure Finset.univ w i₀) hR_sub_whp hR_meas
    have hle := measureReal_mono (μ := branchMeasure Finset.univ w i₀) hsub_sdiff
    linarith [hbranch_whp i₀]
  rw [fwerOnNulls_def, indepLfcMeasure_real_apply hw]
  have hsum_lt :
      ∑ i : Fin m, (w i / W) * (branchMeasure Finset.univ w i).real
          {p : Fin m → ℝ | (wapRejectSet w α p ∩ Finset.univ).Nonempty} <
        ∑ i : Fin m, (w i / W) * α := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hbranch_le i) (div_nonneg (hw i).le hW.le)
    · exact mul_lt_mul_of_pos_left hbranch_lt (div_pos (hw i₀) hW)
  have halpha_eq : ∑ i : Fin m, (w i / W) * α = α := by
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hW.ne', one_mul]
  exact hsum_lt.trans_eq halpha_eq

/-! ### Concrete Unbalanced-Weight Counterexample ($w = (1, 10)$, $\alpha = 1/2$) -/

theorem not_weightRatioCondition_remark6_1 :
    ¬ WeightRatioCondition remark6_1Weight (1 / 2 : ℝ) := by
  rw [weightRatioCondition_iff]
  intro h
  have h10 := h 1 0
  norm_num [remark6_1Weight_zero, remark6_1Weight_one] at h10

private lemma sum_remark6_1Weight : ∑ k : Fin 2, remark6_1Weight k = 11 := by
  rw [Fin.sum_univ_two, remark6_1Weight_zero, remark6_1Weight_one]
  norm_num

/-- On the interval $(3/11, 6/11]$, `remark6_1PValue` causes WAP to reject nothing while WHP
rejects $H_2$. -/
theorem remark6_1_wapRejectSet_empty_and_whpRejectSet_nonempty
    {ω : ℝ} (hω : ω ∈ Set.Ioc (3 / 11 : ℝ) (6 / 11 : ℝ)) :
    wapRejectSet remark6_1Weight (1 / 2 : ℝ) (fun i ↦ remark6_1PValue i ω) = ∅ ∧
      (1 : Fin 2) ∈ whpRejectSet remark6_1Weight (1 / 2 : ℝ) (fun i ↦ remark6_1PValue i ω) := by
  rcases hω with ⟨hω1, hω2⟩
  set p : Fin 2 → ℝ := fun i ↦ remark6_1PValue i ω
  have hp0 : p 0 = ω - 2 / 11 :=
    remark6_1PValue_zero_of_mem_Ioc_mid ⟨by linarith, by linarith⟩
  have hp1 : p 1 = ω - 1 / 11 :=
    remark6_1PValue_one_of_mem_Ioc_right ⟨by linarith, by linarith⟩
  constructor
  · rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet remark6_1Weight_pos (by norm_num) p,
      Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_ctpRejectSet_iff] at hi
    have hloc := (wapLocalTest_eq_one_iff remark6_1Weight (1 / 2) p Finset.univ).mp
      (hi Finset.univ (Finset.mem_univ i))
    rcases hloc with ⟨hU, hle⟩
    have hmS0 : p (minElemIn (rawSort p) Finset.univ hU) ≤ p 0 :=
      p_minElemIn_rawSort_le p Finset.univ hU (Finset.mem_univ 0)
    rcases Fin.exists_fin_two.mp ⟨minElemIn (rawSort p) Finset.univ hU, rfl⟩ with hmS | hmS
    · rw [hmS, sum_remark6_1Weight, hp0, remark6_1Weight_zero] at hle
      linarith
    · rw [hmS] at hmS0
      linarith
  · rw [← ctpRejectSet_whpLocalTest_eq_whpRejectSet remark6_1Weight_pos (by norm_num) p,
      mem_ctpRejectSet_iff]
    intro S h1S
    rw [whpLocalTest_eq_one_iff]
    refine ⟨1, h1S, ?_⟩
    have hS_pos : 0 < ∑ l ∈ S, remark6_1Weight l :=
      Finset.sum_pos (fun l _ ↦ remark6_1Weight_pos l) ⟨1, h1S⟩
    have hS_le : ∑ l ∈ S, remark6_1Weight l ≤ 11 := by
      rw [← sum_remark6_1Weight]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun l _ _ ↦ (remark6_1Weight_pos l).le
    have hp1_le : p 1 ≤ (remark6_1Weight 1 / 11) * (1 / 2) := by
      rw [hp1, remark6_1Weight_one]
      linarith
    exact hp1_le.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (remark6_1Weight_pos 1).le hS_pos hS_le) (by norm_num))

/-- Under `remark6_1PValue`, WAP achieves exact FWER equal to $3/22 < 1/2 = \alpha$. -/
theorem fwerOnNulls_wapRejectSet_remark6_1PValue_eq :
    fwerOnNulls Finset.univ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ wapRejectSet remark6_1Weight (1 / 2 : ℝ) (fun i ↦ remark6_1PValue i ω)) =
      3 / 22 := by
  have hEq : Set.Ioc (0 : ℝ) 1 ∩
      {ω : ℝ | (wapRejectSet remark6_1Weight (1 / 2 : ℝ)
        (fun i ↦ remark6_1PValue i ω) ∩ Finset.univ).Nonempty} =
      Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc (1 / 11 : ℝ) (5 / 22 : ℝ) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.inter_univ]
    refine and_congr_right fun hω ↦ ?_
    set p : Fin 2 → ℝ := fun i ↦ remark6_1PValue i ω
    by_cases h1 : ω ≤ 1 / 11
    · have hp0 : p 0 = ω + 8 / 11 :=
        remark6_1PValue_zero_of_mem_Ioc_left ⟨hω.1, by linarith⟩
      have hp1 : p 1 = ω + 10 / 11 :=
        remark6_1PValue_one_of_mem_Ioc_left ⟨hω.1, h1⟩
      constructor
      · intro hne
        exfalso
        have hwhp := hne.mono (wapRejectSet_subset_whpRejectSet remark6_1Weight_pos (by norm_num) p)
        have hwhp' : (whpRejectSet remark6_1Weight (1 / 2 : ℝ) p ∩ Finset.univ).Nonempty := by
          simpa using hwhp
        rcases (whpRejectSet_inter_nonempty_iff_exists_le remark6_1Weight_pos (by norm_num)
          (fun j hj ↦ (hj (Finset.mem_univ j)).elim)).mp hwhp' with ⟨k, _, hpk⟩
        fin_cases k
        · change p 0 ≤ (remark6_1Weight 0 / ∑ l : Fin 2, remark6_1Weight l) * (1 / 2) at hpk
          rw [hp0, remark6_1Weight_zero, sum_remark6_1Weight] at hpk
          linarith [hω.1]
        · change p 1 ≤ (remark6_1Weight 1 / ∑ l : Fin 2, remark6_1Weight l) * (1 / 2) at hpk
          rw [hp1, remark6_1Weight_one, sum_remark6_1Weight] at hpk
          linarith [hω.1]
      · intro hmem
        exfalso
        linarith [hmem.1]
    · push Not at h1
      by_cases h2 : ω ≤ 2 / 11
      · have hp0 : p 0 = ω + 8 / 11 :=
          remark6_1PValue_zero_of_mem_Ioc_left ⟨hω.1, h2⟩
        have hp1 : p 1 = ω - 1 / 11 :=
          remark6_1PValue_one_of_mem_Ioc_right ⟨h1, hω.2⟩
        have hmem_Ioc : ω ∈ Set.Ioc (1 / 11 : ℝ) (5 / 22 : ℝ) := ⟨h1, by linarith⟩
        refine ⟨fun _ ↦ hmem_Ioc, fun _ ↦ ⟨1, ?_⟩⟩
        rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet remark6_1Weight_pos (by norm_num) p,
          mem_ctpRejectSet_iff]
        intro S h1S
        have hS : S.Nonempty := ⟨1, h1S⟩
        rw [wapLocalTest_eq_one_iff]
        refine ⟨hS, ?_⟩
        have hmS_eq : minElemIn (rawSort p) S hS = 1 := by
          rcases Fin.exists_fin_two.mp ⟨minElemIn (rawSort p) S hS, rfl⟩ with hm | hm
          · exfalso
            have hm_mem : (0 : Fin 2) ∈ S := hm ▸ minElemIn_mem (rawSort p) S hS
            have hle := p_minElemIn_rawSort_le p S hS h1S
            rw [hm, hp0, hp1] at hle
            linarith
          · exact hm
        rw [hmS_eq, remark6_1Weight_one, hp1]
        have hS_pos : 0 < ∑ l ∈ S, remark6_1Weight l :=
          Finset.sum_pos (fun l _ ↦ remark6_1Weight_pos l) hS
        have hS_le : ∑ l ∈ S, remark6_1Weight l ≤ 11 := by
          rw [← sum_remark6_1Weight]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun l _ _ ↦ (remark6_1Weight_pos l).le
        have h11 : ω - 1 / 11 ≤ (10 / 11) * (1 / 2) := by linarith
        exact h11.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hS_pos hS_le) (by norm_num))
      · push Not at h2
        by_cases h3 : ω ≤ 5 / 22
        · have hp0 : p 0 = ω - 2 / 11 :=
            remark6_1PValue_zero_of_mem_Ioc_mid ⟨h2, by linarith⟩
          have hp1 : p 1 = ω - 1 / 11 :=
            remark6_1PValue_one_of_mem_Ioc_right ⟨by linarith, hω.2⟩
          have hmem_Ioc : ω ∈ Set.Ioc (1 / 11 : ℝ) (5 / 22 : ℝ) := ⟨by linarith, h3⟩
          refine ⟨fun _ ↦ hmem_Ioc, fun _ ↦ ⟨0, ?_⟩⟩
          rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet remark6_1Weight_pos (by norm_num) p,
            mem_ctpRejectSet_iff]
          intro S h0S
          have hS : S.Nonempty := ⟨0, h0S⟩
          rw [wapLocalTest_eq_one_iff]
          refine ⟨hS, ?_⟩
          have hmS_eq : minElemIn (rawSort p) S hS = 0 := by
            rcases Fin.exists_fin_two.mp ⟨minElemIn (rawSort p) S hS, rfl⟩ with hm | hm
            · exact hm
            · exfalso
              have hle := p_minElemIn_rawSort_le p S hS h0S
              rw [hm, hp0, hp1] at hle
              linarith
          rw [hmS_eq, remark6_1Weight_zero, hp0]
          have hS_pos : 0 < ∑ l ∈ S, remark6_1Weight l :=
            Finset.sum_pos (fun l _ ↦ remark6_1Weight_pos l) hS
          have hS_le : ∑ l ∈ S, remark6_1Weight l ≤ 11 := by
            rw [← sum_remark6_1Weight]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun l _ _ ↦ (remark6_1Weight_pos l).le
          have h11 : ω - 2 / 11 ≤ (1 / 11) * (1 / 2) := by linarith
          exact h11.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) hS_pos hS_le) (by norm_num))
        · push Not at h3
          constructor
          · intro hne
            exfalso
            rcases hne with ⟨i, hi⟩
            rw [← ctpRejectSet_wapLocalTest_eq_wapRejectSet remark6_1Weight_pos (by norm_num) p,
              mem_ctpRejectSet_iff] at hi
            have hloc := (wapLocalTest_eq_one_iff remark6_1Weight (1 / 2) p Finset.univ).mp
              (hi Finset.univ (Finset.mem_univ i))
            rcases hloc with ⟨hU, hle⟩
            by_cases h4 : ω ≤ 10 / 11
            · have hp0 : p 0 = ω - 2 / 11 := remark6_1PValue_zero_of_mem_Ioc_mid ⟨h2, h4⟩
              have hp1 : p 1 = ω - 1 / 11 :=
                remark6_1PValue_one_of_mem_Ioc_right ⟨by linarith, hω.2⟩
              have hmS0 := p_minElemIn_rawSort_le p Finset.univ hU (Finset.mem_univ 0)
              rcases Fin.exists_fin_two.mp ⟨minElemIn (rawSort p) Finset.univ hU, rfl⟩ with
                hm | hm
              · rw [hm, sum_remark6_1Weight, remark6_1Weight_zero, hp0] at hle
                linarith
              · rw [hm, hp0, hp1] at hmS0
                linarith
            · push Not at h4
              have hp0 : p 0 = ω := remark6_1PValue_zero_of_mem_Ioc_right ⟨h4, hω.2⟩
              have hp1 : p 1 = ω - 1 / 11 :=
                remark6_1PValue_one_of_mem_Ioc_right ⟨by linarith, hω.2⟩
              rcases Fin.exists_fin_two.mp ⟨minElemIn (rawSort p) Finset.univ hU, rfl⟩ with
                hm | hm
              · rw [hm, sum_remark6_1Weight, remark6_1Weight_zero, hp0] at hle
                linarith
              · rw [hm, sum_remark6_1Weight, remark6_1Weight_one, hp1] at hle
                linarith
          · intro hmem
            exfalso
            linarith [hmem.2]
  rw [fwerOnNulls_def, uniformUnitIntervalMeasure_real_congr_Ioc hEq,
    uniformUnitIntervalMeasure_real_Ioc (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Under `remark6_1PValue`, WHP achieves FWER equal to $5/11 > 3/22$. -/
theorem fwerOnNulls_whpRejectSet_remark6_1PValue_eq :
    fwerOnNulls Finset.univ Statistics.uniformUnitIntervalMeasure
      (fun ω ↦ whpRejectSet remark6_1Weight (1 / 2 : ℝ) (fun i ↦ remark6_1PValue i ω)) =
      5 / 11 := by
  have hEq : Set.Ioc (0 : ℝ) 1 ∩
      {ω : ℝ | (whpRejectSet remark6_1Weight (1 / 2 : ℝ)
        (fun i ↦ remark6_1PValue i ω) ∩ Finset.univ).Nonempty} =
      Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc (1 / 11 : ℝ) (6 / 11 : ℝ) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hω ↦ ?_
    set p : Fin 2 → ℝ := fun i ↦ remark6_1PValue i ω
    rw [whpRejectSet_inter_nonempty_iff_exists_le remark6_1Weight_pos (by norm_num)
      (fun j hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp only [Finset.mem_univ, true_and, sum_remark6_1Weight]
    by_cases h1 : ω ≤ 1 / 11
    · have hp0 : p 0 = ω + 8 / 11 := remark6_1PValue_zero_of_mem_Ioc_left ⟨hω.1, by linarith⟩
      have hp1 : p 1 = ω + 10 / 11 := remark6_1PValue_one_of_mem_Ioc_left ⟨hω.1, h1⟩
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · change p 0 ≤ (remark6_1Weight 0 / 11) * (1 / 2) at hk
          rw [hp0, remark6_1Weight_zero] at hk
          linarith [hω.1]
        · change p 1 ≤ (remark6_1Weight 1 / 11) * (1 / 2) at hk
          rw [hp1, remark6_1Weight_one] at hk
          linarith [hω.1]
      · intro hmem
        exfalso
        linarith [hmem.1]
    · push Not at h1
      have hp1 : p 1 = ω - 1 / 11 := remark6_1PValue_one_of_mem_Ioc_right ⟨h1, hω.2⟩
      by_cases h2 : ω ≤ 6 / 11
      · refine ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ ⟨1, ?_⟩⟩
        rw [remark6_1Weight_one, hp1]
        linarith
      · push Not at h2
        constructor
        · rintro ⟨k, hk⟩
          fin_cases k
          · change p 0 ≤ (remark6_1Weight 0 / 11) * (1 / 2) at hk
            rw [remark6_1Weight_zero] at hk
            by_cases h3 : ω ≤ 10 / 11
            · have hp0 : p 0 = ω - 2 / 11 :=
                remark6_1PValue_zero_of_mem_Ioc_mid ⟨by linarith, h3⟩
              linarith
            · push Not at h3
              have hp0 : p 0 = ω := remark6_1PValue_zero_of_mem_Ioc_right ⟨h3, hω.2⟩
              linarith
          · change p 1 ≤ (remark6_1Weight 1 / 11) * (1 / 2) at hk
            rw [hp1, remark6_1Weight_one] at hk
            linarith
        · intro hmem
          exfalso
          linarith [hmem.2]
  rw [fwerOnNulls_def, uniformUnitIntervalMeasure_real_congr_Ioc hEq,
    uniformUnitIntervalMeasure_real_Ioc (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2604_20016
