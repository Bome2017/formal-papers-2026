module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.SEDHitting
public import Papers.arxiv_2609_06881.SEDProcess
public import Papers.arxiv_2609_06881.SystemSpace
public import Papers.arxiv_2609_06881.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Emptying Probability Lower Bound and Busy-Period Overflow Tail

Establishes the compact-set emptying probability lower bound before reaching the boundary strip
and the busy-period maximum queue-length overflow tail bound under parameterized $\mathrm{SED}(r)$
routing for `arXiv:2609.06881v1`, verified under standard Lean axioms.

## Main declarations

`emptyProbP_le_hit_zero_before_boundary`, `lem_overflow_bp`.

## Source correspondence

* `\label{eq:bnd_empty_before_arr}`, `\label{lem:overflow_bp}` (`SEDPolicy.tex`, `Appendix.tex`):
  `emptyProbP_le_hit_zero_before_boundary`, `lem_overflow_bp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma hit_shift_prefix_sub {r : ℝ} {x y : ℕ × ℕ} {A B : Set (ℕ × ℕ)} (hxA : x ∉ A)
    {j : ℕ} {ω : SystemSample} (hstay : ∀ i ≤ j, sedEpochChain r x i ω = x)
    (hnext : sedEpochChain r x (j + 1) ω = y)
    (hsh : sedEpochEntrance r y A (shiftSample (j + 1) ω) ≠ ⊤ ∧
      sedEpochChain r y ((sedEpochEntrance r y A (shiftSample (j + 1) ω)).untopD 0)
        (shiftSample (j + 1) ω) ∈ B) :
    sedEpochEntrance r x A ω ≠ ⊤ ∧
      sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω ∈ B := by
  have hshift : ∀ k, sedEpochChain r x (j + 1 + k) ω =
      sedEpochChain r y k (shiftSample (j + 1) ω) := fun k ↦ by
    rw [sedEpochChain_shiftSample, hnext]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hsh.1
  have hk' : sedEpochEntrance r y A (shiftSample (j + 1) ω) = WithTop.some k := hk.symm
  have hk_mem : sedEpochChain r y k (shiftSample (j + 1) ω) ∈ A := by
    have hm := hittingAfter_mem_set_of_ne_top
      (show hittingAfter (sedEpochChain r y) A 0 (shiftSample (j + 1) ω) ≠ ⊤ by
        rw [← sedEpochEntrance_apply, hk']; exact WithTop.coe_ne_top)
    rwa [← sedEpochEntrance_apply,
      show (sedEpochEntrance r y A (shiftSample (j + 1) ω)).untopA = k by rw [hk']; rfl] at hm
  have hEnt : sedEpochEntrance r x A ω = WithTop.some (j + 1 + k) := by
    refine le_antisymm ?_ ?_
    · rw [sedEpochEntrance_apply]
      exact hittingAfter_le_of_mem (Nat.zero_le (j + 1 + k)) (by rw [hshift k]; exact hk_mem)
    · by_contra hlt; rw [not_le, sedEpochEntrance_apply, hittingAfter_lt_iff] at hlt
      obtain ⟨i, ⟨-, hi_lt⟩, hiA⟩ := hlt
      by_cases hij : i ≤ j
      · rw [hstay i hij] at hiA; exact hxA hiA
      · have hi1 : i = j + 1 + (i - (j + 1)) := by omega
        rw [hi1, hshift] at hiA
        have hle_i : WithTop.some k ≤ WithTop.some (i - (j + 1)) := by
          rw [← hk', sedEpochEntrance_apply]; exact hittingAfter_le_of_mem (Nat.zero_le _) hiA
        have hle_nat := WithTop.coe_le_coe.mp hle_i
        have hi_nat : i < j + 1 + k := hi_lt
        omega
  refine ⟨hEnt ▸ WithTop.coe_ne_top, ?_⟩
  rw [hEnt, WithTop.untopD_coe, hshift k]
  simpa only [hk', WithTop.untopD_coe] using hsh.2

private lemma geom_self_loop_step_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) {x : ℕ × ℕ} (hxC : x ∈ compactSetC lam μ₁ μ₂ r) (hx0 : x ≠ (0, 0))
    (good self : EventMark) (hgs : good ≠ self)
    (hself_srv : self = EventMark.serviceOne ∨ self = EventMark.serviceTwo)
    (hself : sedMarkStep r x self = x) :
    (eventMarkMeasure lam μ₁ μ₂).real {good} /
        (1 - (eventMarkMeasure lam μ₁ μ₂).real {self}) *
      (systemMeasure lam μ₁ μ₂).real
        {ω | sedEpochEntrance r (sedMarkStep r x good)
            ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ ∧
          sedEpochChain r (sedMarkStep r x good)
            ((sedEpochEntrance r (sedMarkStep r x good)
              ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0) ω = (0, 0)} ≤
      (systemMeasure lam μ₁ μ₂).real
        {ω | sedEpochEntrance r x ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ ∧
          sedEpochChain r x
            ((sedEpochEntrance r x ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0) ω =
              (0, 0)} := by
  let P := systemMeasure lam μ₁ μ₂
  let A := ({(0, 0)} : Set (ℕ × ℕ)) ∪ boundarySetB lam μ₁ μ₂ r
  let y := sedMarkStep r x good
  have hnotA : x ∉ A := fun hA ↦
    hA.elim hx0 fun hB ↦
      (disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_left hxC hB
  let Ey := {ω | sedEpochEntrance r y A ω ≠ ⊤ ∧
    sedEpochChain r y ((sedEpochEntrance r y A ω).untopD 0) ω ∈ ({(0, 0)} : Set (ℕ × ℕ))}
  have hE_y : MeasurableSet Ey := measurableSet_sedEpochEntrance_ne_top_and_mem r y A {(0, 0)}
  let B : ℕ → Set SystemSample := fun j ↦
    (⋂ i : Fin j, epochMark i.1 ⁻¹' {self}) ∩ epochMark j ⁻¹' {good} ∩
      shiftSample (j + 1) ⁻¹' Ey
  have hB_m : ∀ j, MeasurableSet (B j) := fun j ↦
    ((MeasurableSet.iInter fun i : Fin j ↦
        measurable_epochMark i.1 (measurableSet_singleton self)).inter
      (measurable_epochMark j (measurableSet_singleton good))).inter
      (measurable_shiftSample (j + 1) hE_y)
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (B i) (B j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun ω hi hj ↦
        hgs ((hi.1.2 : epochMark i ω = good).symm.trans
          (by simpa using mem_iInter.mp hj.1.1 ⟨i, hij⟩))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_disj h
    · exact (hlt_disj h).symm
  have hB_sub : ∀ j, B j ⊆ {ω | sedEpochEntrance r x A ω ≠ ⊤ ∧
      sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω = (0, 0)} := by
    intro j ω ⟨⟨hself_i, hgood_j⟩, hsh⟩
    have hstay : ∀ i ≤ j, sedEpochChain r x i ω = x := fun i hij ↦ by
      induction i with
      | zero => rw [sedEpochChain_zero]
      | succ i ih =>
        have hi : i < j := hij
        rw [sedEpochChain_succ, ih hi.le, show epochMark i ω = self by
          simpa using mem_iInter.mp hself_i ⟨i, hi⟩, hself]
    have hnext : sedEpochChain r x (j + 1) ω = y := by
      rw [sedEpochChain_succ, hstay j le_rfl, show epochMark j ω = good from hgood_j]
    exact hit_shift_prefix_sub hnotA hstay hnext hsh
  have hB_prob : ∀ j, P.real (B j) =
      ((eventMarkMeasure lam μ₁ μ₂).real {self}) ^ j *
        (eventMarkMeasure lam μ₁ μ₂).real {good} * P.real Ey := fun j ↦ by
    have hpre_f : MeasurableSet[epochFiltration (j + 1)]
        ((⋂ i : Fin j, epochMark i.1 ⁻¹' {self}) ∩ epochMark j ⁻¹' {good}) :=
      (MeasurableSet.iInter fun i : Fin j ↦
        measurable_epochMark_of_lt (Nat.lt_succ_of_lt i.2) .of_discrete).inter
        (measurable_epochMark_of_lt (Nat.lt_succ_self j) .of_discrete)
    have hind_sh := (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ (j + 1))
      _ (shiftSample (j + 1) ⁻¹' Ey) hpre_f ⟨Ey, hE_y, rfl⟩
    have hmp_sh : P (shiftSample (j + 1) ⁻¹' Ey) = P Ey := by
      rw [← Measure.map_apply (measurable_shiftSample (j + 1)) hE_y,
        (measurePreserving_shiftSample hlam hμ₁ hμ₂ (j + 1)).map_eq]
    have hind_marks : iIndepFun (fun i : Fin (j + 1) ↦ epochMark i.1) P :=
      (iIndepFun_epochMark hlam hμ₁ hμ₂).precomp Fin.val_injective
    have hprefix_eq : (⋂ i : Fin j, epochMark i.1 ⁻¹' {self}) ∩ epochMark j ⁻¹' {good} =
        ⋂ i : Fin (j + 1), epochMark i.1 ⁻¹' (if (i : ℕ) < j then {self} else {good}) := by
      ext ω; simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
      · by_cases hi : (i : ℕ) < j
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hi hn]; exact h1 ⟨i, hi⟩
        · have hij : (i : ℕ) = j := by omega
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hi, hij]; exact h2
      · simpa [i.2] using h i.castSucc
      · simpa using h (Fin.last j)
    have hpre_meas : P ((⋂ i : Fin j, epochMark i.1 ⁻¹' {self}) ∩ epochMark j ⁻¹' {good}) =
        (∏ i : Fin (j + 1), P (epochMark i.1 ⁻¹' (if (i : ℕ) < j then {self} else {good}))) := by
      rw [hprefix_eq]; exact hind_marks.meas_iInter fun i ↦ ⟨_, .of_discrete, rfl⟩
    have hprod_eval : (∏ i : Fin (j + 1),
        P.real (epochMark i.1 ⁻¹' (if (i : ℕ) < j then {self} else {good}))) =
        ((eventMarkMeasure lam μ₁ μ₂).real {self}) ^ j *
          (eventMarkMeasure lam μ₁ μ₂).real {good} := by
      rw [Fin.prod_univ_castSucc]
      have hlast : P.real (epochMark (Fin.last j).1 ⁻¹'
          (if ((Fin.last j : Fin (j + 1)) : ℕ) < j then {self} else {good})) =
          (eventMarkMeasure lam μ₁ μ₂).real {good} := by
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, measureReal_def]
        rw [← Measure.map_apply (measurable_epochMark j) .of_discrete,
          (hasLaw_epochMark hlam hμ₁ hμ₂ j).map_eq]
      have hprev : (∏ i : Fin j, P.real (epochMark i.castSucc.1 ⁻¹'
          (if (i.castSucc : ℕ) < j then {self} else {good}))) =
          ((eventMarkMeasure lam μ₁ μ₂).real {self}) ^ j := by
        have hterm : ∀ i : Fin j, P.real (epochMark i.castSucc.1 ⁻¹'
            (if (i.castSucc : ℕ) < j then {self} else {good})) =
            (eventMarkMeasure lam μ₁ μ₂).real {self} := fun i ↦ by
          simp only [Fin.val_castSucc, i.2, ↓reduceIte, measureReal_def]
          rw [← Measure.map_apply (measurable_epochMark i.1) .of_discrete,
            (hasLaw_epochMark hlam hμ₁ hμ₂ i.1).map_eq]
        simp_rw [hterm, Finset.prod_const, Finset.card_fin]
      rw [hprev, hlast]
    rw [show B j = ((⋂ i : Fin j, epochMark i.1 ⁻¹' {self}) ∩ epochMark j ⁻¹' {good}) ∩
        shiftSample (j + 1) ⁻¹' Ey from rfl, measureReal_def, hind_sh, hmp_sh,
      ENNReal.toReal_mul, hpre_meas, ENNReal.toReal_prod]
    simp_rw [← measureReal_def] at hprod_eval ⊢
    rw [hprod_eval]
  have hs_nonneg : 0 ≤ (eventMarkMeasure lam μ₁ μ₂).real {self} := measureReal_nonneg
  have hs_lt : (eventMarkMeasure lam μ₁ μ₂).real {self} < 1 := by
    rw [eventMarkMeasure_real_singleton hlam hμ₁ hμ₂]
    rcases hself_srv with rfl | rfl
    · simp only [eventMarkWeight_serviceOne]; exact (div_lt_one (by positivity)).mpr (by linarith)
    · simp only [eventMarkWeight_serviceTwo]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hgeom : HasSum (fun j : ℕ ↦ ((eventMarkMeasure lam μ₁ μ₂).real {self}) ^ j *
      (eventMarkMeasure lam μ₁ μ₂).real {good} * P.real Ey)
      ((eventMarkMeasure lam μ₁ μ₂).real {good} /
        (1 - (eventMarkMeasure lam μ₁ μ₂).real {self}) * P.real Ey) := by
    have hg := (hasSum_geometric_of_lt_one hs_nonneg hs_lt).mul_right
      ((eventMarkMeasure lam μ₁ μ₂).real {good} * P.real Ey)
    have hfun : (fun j : ℕ ↦ ((eventMarkMeasure lam μ₁ μ₂).real {self}) ^ j *
        ((eventMarkMeasure lam μ₁ μ₂).real {good} * P.real Ey)) =
        fun j : ℕ ↦ ((eventMarkMeasure lam μ₁ μ₂).real {self}) ^ j *
          (eventMarkMeasure lam μ₁ μ₂).real {good} * P.real Ey := funext fun j ↦ by ring
    have hlim : (1 - (eventMarkMeasure lam μ₁ μ₂).real {self})⁻¹ *
        ((eventMarkMeasure lam μ₁ μ₂).real {good} * P.real Ey) =
        (eventMarkMeasure lam μ₁ μ₂).real {good} /
          (1 - (eventMarkMeasure lam μ₁ μ₂).real {self}) * P.real Ey := by
      rw [div_eq_mul_inv]; ring
    rwa [hfun, hlim] at hg
  have hsum_P_B : HasSum (fun j : ℕ ↦ P.real (B j))
      ((eventMarkMeasure lam μ₁ μ₂).real {good} /
        (1 - (eventMarkMeasure lam μ₁ μ₂).real {self}) * P.real Ey) :=
    hgeom.congr_fun hB_prob
  have htsum_le : (∑' j : ℕ, P.real (B j)) ≤ P.real
      {ω | sedEpochEntrance r x A ω ≠ ⊤ ∧
        sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω = (0, 0)} := by
    refine hsum_P_B.summable.tsum_le_of_sum_le fun s ↦ ?_
    have hsum_s : (∑ j ∈ s, P.real (B j)) = P.real (⋃ j ∈ s, B j) := by
      rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij)
        (fun j _ ↦ hB_m j), ENNReal.toReal_sum fun j _ ↦ measure_ne_top P _]
      rfl
    rw [hsum_s]
    exact measureReal_mono (Set.iUnion₂_subset fun j _ ↦ hB_sub j) (measure_ne_top P _)
  exact hsum_P_B.tsum_eq.symm.le.trans htsum_le

private lemma two_step_service_le {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) {x : ℕ × ℕ} (hxC : x ∈ compactSetC lam μ₁ μ₂ r) (hx₁ : 0 < x.1)
    (_hx₂ : 0 < x.2) :
    (eventMarkMeasure lam μ₁ μ₂).real {EventMark.serviceOne} *
        (systemMeasure lam μ₁ μ₂).real
          {ω | sedEpochEntrance r (x.1 - 1, x.2)
              ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ ∧
            sedEpochChain r (x.1 - 1, x.2)
              ((sedEpochEntrance r (x.1 - 1, x.2)
                ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0) ω = (0, 0)} +
      (eventMarkMeasure lam μ₁ μ₂).real {EventMark.serviceTwo} *
        (systemMeasure lam μ₁ μ₂).real
          {ω | sedEpochEntrance r (x.1, x.2 - 1)
              ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ ∧
            sedEpochChain r (x.1, x.2 - 1)
              ((sedEpochEntrance r (x.1, x.2 - 1)
                ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0) ω = (0, 0)} ≤
      (systemMeasure lam μ₁ μ₂).real
        {ω | sedEpochEntrance r x ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ ∧
          sedEpochChain r x
            ((sedEpochEntrance r x ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0) ω =
              (0, 0)} := by
  let P := systemMeasure lam μ₁ μ₂
  let A := ({(0, 0)} : Set (ℕ × ℕ)) ∪ boundarySetB lam μ₁ μ₂ r
  have hx0 : x ≠ (0, 0) := by intro h; rw [h] at hx₁; omega
  have hnotA : x ∉ A := fun hA ↦
    hA.elim hx0 fun hB ↦
      (disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_left hxC hB
  let E1 : Set SystemSample := {ω | sedEpochEntrance r (x.1 - 1, x.2) A ω ≠ ⊤ ∧
    sedEpochChain r (x.1 - 1, x.2) ((sedEpochEntrance r (x.1 - 1, x.2) A ω).untopD 0) ω ∈
      ({(0, 0)} : Set (ℕ × ℕ))}
  let E2 : Set SystemSample := {ω | sedEpochEntrance r (x.1, x.2 - 1) A ω ≠ ⊤ ∧
    sedEpochChain r (x.1, x.2 - 1) ((sedEpochEntrance r (x.1, x.2 - 1) A ω).untopD 0) ω ∈
      ({(0, 0)} : Set (ℕ × ℕ))}
  have hE1 : MeasurableSet E1 := measurableSet_sedEpochEntrance_ne_top_and_mem r _ A {(0, 0)}
  have hE2 : MeasurableSet E2 := measurableSet_sedEpochEntrance_ne_top_and_mem r _ A {(0, 0)}
  let D1 := epochMark 0 ⁻¹' {EventMark.serviceOne} ∩ shiftSample 1 ⁻¹' E1
  let D2 := epochMark 0 ⁻¹' {EventMark.serviceTwo} ∩ shiftSample 1 ⁻¹' E2
  have hD2_m : MeasurableSet D2 :=
    (measurable_epochMark 0 .of_discrete).inter (measurable_shiftSample 1 hE2)
  have hdisj : Disjoint D1 D2 := Set.disjoint_left.mpr fun ω h1 h2 ↦
    absurd ((h1.1 : epochMark 0 ω = EventMark.serviceOne).symm.trans h2.1) (by decide)
  have hstep_sub : ∀ (mk : EventMark) (y : ℕ × ℕ) (hmk : sedMarkStep r x mk = y),
      epochMark 0 ⁻¹' {mk} ∩ shiftSample 1 ⁻¹'
        {ω | sedEpochEntrance r y A ω ≠ ⊤ ∧
          sedEpochChain r y ((sedEpochEntrance r y A ω).untopD 0) ω ∈ ({(0, 0)} : Set (ℕ × ℕ))} ⊆
      {ω | sedEpochEntrance r x A ω ≠ ⊤ ∧
        sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω = (0, 0)} :=
    fun mk y hmk ω ⟨hm0, hsh⟩ ↦ hit_shift_prefix_sub hnotA
      (fun i hi ↦ by rw [show i = 0 by omega, sedEpochChain_zero])
      (by rw [sedEpochChain_succ, sedEpochChain_zero, show epochMark 0 ω = mk from hm0, hmk]) hsh
  have hsub : D1 ∪ D2 ⊆ {ω | sedEpochEntrance r x A ω ≠ ⊤ ∧
      sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω = (0, 0)} :=
    Set.union_subset (hstep_sub EventMark.serviceOne _ (sedMarkStep_serviceOne r x))
      (hstep_sub EventMark.serviceTwo _ (sedMarkStep_serviceTwo r x))
  have hD_meas : ∀ (mk : EventMark) {E : Set SystemSample} (hE : MeasurableSet E),
      P.real (epochMark 0 ⁻¹' {mk} ∩ shiftSample 1 ⁻¹' E) =
        (eventMarkMeasure lam μ₁ μ₂).real {mk} * P.real E := fun mk {E} hE ↦ by
    have hmk_f : MeasurableSet[epochFiltration 1] (epochMark 0 ⁻¹' {mk}) :=
      measurable_epochMark_of_lt zero_lt_one .of_discrete
    have hind := (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ 1)
      _ (shiftSample 1 ⁻¹' E) hmk_f ⟨E, hE, rfl⟩
    have hmp_sh : P (shiftSample 1 ⁻¹' E) = P E := by
      rw [← Measure.map_apply (measurable_shiftSample 1) hE,
        (measurePreserving_shiftSample hlam hμ₁ hμ₂ 1).map_eq]
    have hm_mk : P (epochMark 0 ⁻¹' {mk}) = eventMarkMeasure lam μ₁ μ₂ {mk} := by
      rw [← Measure.map_apply (measurable_epochMark 0) .of_discrete,
        (hasLaw_epochMark hlam hμ₁ hμ₂ 0).map_eq]
    rw [measureReal_def, hind, hmp_sh, hm_mk, ENNReal.toReal_mul]
    rfl
  have hP_union : P.real (D1 ∪ D2) = P.real D1 + P.real D2 := by
    rw [measureReal_def, measure_union hdisj hD2_m,
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ← measureReal_def,
      ← measureReal_def]
  have hP_le := measureReal_mono (μ := P) hsub (measure_ne_top P _)
  rw [hP_union, hD_meas EventMark.serviceOne hE1, hD_meas EventMark.serviceTwo hE2] at hP_le
  exact hP_le

/-- **Emptying probability lower bound**: for any state
$x \in \mathcal{C}_r$, the probability that `sedEpochChain` starting from $x$ hits $(0, 0)$
before $\mathcal{B}_r$ is at least `emptyProbP lam μ₁ μ₂ r`. -/
theorem emptyProbP_le_hit_zero_before_boundary {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) {x : ℕ × ℕ}
    (hx : x ∈ compactSetC lam μ₁ μ₂ r) :
    emptyProbP lam μ₁ μ₂ r ≤
      (systemMeasure lam μ₁ μ₂).real
        {ω | sedEpochEntrance r x ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ ∧
          sedEpochChain r x
            ((sedEpochEntrance r x ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0) ω =
              (0, 0)} := by
  let P := systemMeasure lam μ₁ μ₂
  let A := ({(0, 0)} : Set (ℕ × ℕ)) ∪ boundarySetB lam μ₁ μ₂ r
  let H : (ℕ × ℕ) → ℝ := fun q ↦ P.real {ω | sedEpochEntrance r q A ω ≠ ⊤ ∧
    sedEpochChain r q ((sedEpochEntrance r q A ω).untopD 0) ω = (0, 0)}
  let b : ℝ := min μ₁ μ₂ / (lam + min μ₁ μ₂)
  have hm_pos : 0 < min μ₁ μ₂ := lt_min hμ₁ hμ₂
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hind : ∀ k : ℕ, ∀ q : ℕ × ℕ, q.1 + q.2 = k → q ∈ compactSetC lam μ₁ μ₂ r →
      b ^ k ≤ H q := fun k ↦ by
    induction k with
    | zero =>
      intro q hqk _
      have hq0 : q = (0, 0) := by rcases q with ⟨a, c⟩; simp only at hqk; ext <;> omega
      subst hq0
      have h_univ : {ω | sedEpochEntrance r (0, 0) A ω ≠ ⊤ ∧
          sedEpochChain r (0, 0) ((sedEpochEntrance r (0, 0) A ω).untopD 0) ω = (0, 0)} =
          univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        have hmem0 : sedEpochChain r (0, 0) 0 ω ∈ A := by
          rw [sedEpochChain_zero]; exact Or.inl rfl
        have hle0 : sedEpochEntrance r (0, 0) A ω ≤ WithTop.some 0 := by
          rw [sedEpochEntrance_apply]; exact hittingAfter_le_of_mem (Nat.zero_le 0) hmem0
        have heq0 : sedEpochEntrance r (0, 0) A ω = WithTop.some 0 := le_antisymm hle0 bot_le
        refine ⟨heq0 ▸ WithTop.coe_ne_top, ?_⟩
        rw [heq0, WithTop.untopD_coe, sedEpochChain_zero]
      rw [pow_zero]; change 1 ≤ P.real _
      rw [h_univ, measureReal_def, measure_univ, ENNReal.toReal_one]
    | succ k ih =>
      intro q hqk hqC
      have hq0 : q ≠ (0, 0) := by intro h; rw [h] at hqk; simp at hqk
      have hsub1 : (q.1 - 1, q.2) ∈ compactSetC lam μ₁ μ₂ r := by
        simp only [mem_compactSetC_iff] at hqC ⊢
        nlinarith [show ((q.1 - 1 : ℕ) : ℝ) ≤ q.1 by exact_mod_cast Nat.sub_le q.1 1]
      have hsub2 : (q.1, q.2 - 1) ∈ compactSetC lam μ₁ μ₂ r := by
        simp only [mem_compactSetC_iff] at hqC ⊢
        nlinarith [show ((q.2 - 1 : ℕ) : ℝ) ≤ q.2 by exact_mod_cast Nat.sub_le q.2 1]
      rw [pow_succ']
      rcases Nat.eq_zero_or_pos q.1 with hq1 | hq1 <;>
          rcases Nat.eq_zero_or_pos q.2 with hq2 | hq2
      · exact absurd (Prod.ext hq1 hq2) hq0
      · have ih2 := ih (q.1, q.2 - 1) (by dsimp only; omega) hsub2
        have hstep := geom_self_loop_step_le hlam hμ₁ hμ₂ hqC hq0 EventMark.serviceTwo
          EventMark.serviceOne (by decide) (Or.inl rfl)
          (by rw [sedMarkStep_serviceOne]; ext <;> simp [hq1])
        simp only [sedMarkStep_serviceTwo, eventMarkMeasure_real_singleton hlam hμ₁ hμ₂,
          eventMarkWeight_serviceTwo, eventMarkWeight_serviceOne] at hstep
        have hpos1 : 0 < (μ₂ / (lam + μ₁ + μ₂)) / (1 - μ₁ / (lam + μ₁ + μ₂)) := by
          have : μ₁ / (lam + μ₁ + μ₂) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          exact div_pos (by positivity) (sub_pos.mpr this)
        have hcoeff : b ≤ (μ₂ / (lam + μ₁ + μ₂)) / (1 - μ₁ / (lam + μ₁ + μ₂)) := by
          have hsimp : (μ₂ / (lam + μ₁ + μ₂)) / (1 - μ₁ / (lam + μ₁ + μ₂)) = μ₂ / (lam + μ₂) := by
            have h1 : lam + μ₁ + μ₂ ≠ 0 := by positivity
            have h2 : lam + μ₂ ≠ 0 := by positivity
            have h3 : 1 - μ₁ / (lam + μ₁ + μ₂) = (lam + μ₂) / (lam + μ₁ + μ₂) := by
              field_simp; ring
            rw [h3, div_div_div_cancel_right₀ h1]
          rw [hsimp]; change min μ₁ μ₂ / (lam + min μ₁ μ₂) ≤ μ₂ / (lam + μ₂)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [min_le_right μ₁ μ₂]
        exact (mul_le_mul hcoeff ih2 (by positivity) hpos1.le).trans hstep
      · have ih1 := ih (q.1 - 1, q.2) (by dsimp only; omega) hsub1
        have hstep := geom_self_loop_step_le hlam hμ₁ hμ₂ hqC hq0 EventMark.serviceOne
          EventMark.serviceTwo (by decide) (Or.inr rfl)
          (by rw [sedMarkStep_serviceTwo]; ext <;> simp [hq2])
        simp only [sedMarkStep_serviceOne, eventMarkMeasure_real_singleton hlam hμ₁ hμ₂,
          eventMarkWeight_serviceOne, eventMarkWeight_serviceTwo] at hstep
        have hpos1 : 0 < (μ₁ / (lam + μ₁ + μ₂)) / (1 - μ₂ / (lam + μ₁ + μ₂)) := by
          have : μ₂ / (lam + μ₁ + μ₂) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          exact div_pos (by positivity) (sub_pos.mpr this)
        have hcoeff : b ≤ (μ₁ / (lam + μ₁ + μ₂)) / (1 - μ₂ / (lam + μ₁ + μ₂)) := by
          have hsimp : (μ₁ / (lam + μ₁ + μ₂)) / (1 - μ₂ / (lam + μ₁ + μ₂)) = μ₁ / (lam + μ₁) := by
            have h1 : lam + μ₁ + μ₂ ≠ 0 := by positivity
            have h2 : lam + μ₁ ≠ 0 := by positivity
            have h3 : 1 - μ₂ / (lam + μ₁ + μ₂) = (lam + μ₁) / (lam + μ₁ + μ₂) := by
              field_simp; ring
            rw [h3, div_div_div_cancel_right₀ h1]
          rw [hsimp]; change min μ₁ μ₂ / (lam + min μ₁ μ₂) ≤ μ₁ / (lam + μ₁)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [min_le_left μ₁ μ₂]
        exact (mul_le_mul hcoeff ih1 (by positivity) hpos1.le).trans hstep
      · have ih1 := ih (q.1 - 1, q.2) (by dsimp only; omega) hsub1
        have ih2 := ih (q.1, q.2 - 1) (by dsimp only; omega) hsub2
        have hstep := two_step_service_le hlam hμ₁ hμ₂ hqC hq1 hq2
        simp only [eventMarkMeasure_real_singleton hlam hμ₁ hμ₂,
          eventMarkWeight_serviceOne, eventMarkWeight_serviceTwo] at hstep
        have hcoeff : b ≤ μ₁ / (lam + μ₁ + μ₂) + μ₂ / (lam + μ₁ + μ₂) := by
          rw [← add_div]
          change min μ₁ μ₂ / (lam + min μ₁ μ₂) ≤ (μ₁ + μ₂) / (lam + μ₁ + μ₂)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [min_le_left μ₁ μ₂]
        have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ b ^ k)
        have hcomb : (μ₁ / (lam + μ₁ + μ₂) + μ₂ / (lam + μ₁ + μ₂)) * b ^ k ≤
            μ₁ / (lam + μ₁ + μ₂) * H (q.1 - 1, q.2) +
              μ₂ / (lam + μ₁ + μ₂) * H (q.1, q.2 - 1) := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left ih1 (by positivity))
            (mul_le_mul_of_nonneg_left ih2 (by positivity))
        exact hmul.trans (hcomb.trans hstep)
  have hsum_le : ((x.1 + x.2 : ℕ) : ℝ) ≤ kappaBound lam μ₁ μ₂ r * max (1 / r) 1 := by
    have h1 : 1 / r ≤ max (1 / r) 1 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max (1 / r) 1 := le_max_right _ _
    have hxC' : r * (x.1 : ℝ) + (x.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r := hx
    have hr1 : (x.1 : ℝ) ≤ max (1 / r) 1 * (r * (x.1 : ℝ)) := by
      have hmul : (1 / r) * (r * (x.1 : ℝ)) = (x.1 : ℝ) := by field_simp
      calc (x.1 : ℝ) = (1 / r) * (r * (x.1 : ℝ)) := hmul.symm
        _ ≤ max (1 / r) 1 * (r * (x.1 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hr2 : (x.2 : ℝ) ≤ max (1 / r) 1 * (x.2 : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) h2
    calc ((x.1 + x.2 : ℕ) : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by push_cast; rfl
      _ ≤ max (1 / r) 1 * (r * (x.1 : ℝ) + (x.2 : ℝ)) := by linarith
      _ ≤ max (1 / r) 1 * kappaBound lam μ₁ μ₂ r := mul_le_mul_of_nonneg_left hxC' (by linarith)
      _ = kappaBound lam μ₁ μ₂ r * max (1 / r) 1 := mul_comm _ _
  have hrpow : emptyProbP lam μ₁ μ₂ r ≤ b ^ (x.1 + x.2) := by
    change (min μ₁ μ₂ / (lam + min μ₁ μ₂)) ^ (kappaBound lam μ₁ μ₂ r * max (1 / r) 1) ≤
      b ^ (x.1 + x.2)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hsum_le
  exact hrpow.trans (hind (x.1 + x.2) x rfl hx)

private noncomputable def epochOverflowSet (r : ℝ) (m N : ℕ) (x : ℕ × ℕ) : Set SystemSample :=
  {ω | ∃ n ≤ N, sedEpochChain r x n ω ∈ overflowSetM m ∧
    ∀ j < n, sedEpochChain r x j ω ≠ (0, 0)}

private lemma measurableSet_epochOverflowSet (r : ℝ) (m N : ℕ) (x : ℕ × ℕ) :
    MeasurableSet (epochOverflowSet r m N x) := by
  have heq : epochOverflowSet r m N x = ⋃ n ∈ Finset.range (N + 1),
      (sedEpochChain r x n ⁻¹' overflowSetM m) ∩
        ⋂ j ∈ Finset.range n, (sedEpochChain r x j ⁻¹' ({(0, 0)}ᶜ : Set (ℕ × ℕ))) := by
    ext ω
    simp only [epochOverflowSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
      mem_iInter, mem_compl_iff, mem_singleton_iff, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    ((measurable_sedEpochChain r x n) .of_discrete).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (measurable_sedEpochChain r x j) .of_discrete)

private lemma sedEpochChain_mem_set_of_sedEpochEntrance {r : ℝ} {x : ℕ × ℕ} {A : Set (ℕ × ℕ)}
    {ω : SystemSample} (hne : sedEpochEntrance r x A ω ≠ ⊤) :
    sedEpochChain r x ((sedEpochEntrance r x A ω).untopD 0) ω ∈ A := by
  have hm := hittingAfter_mem_set_of_ne_top (by
    rw [← sedEpochEntrance_apply]; exact hne : hittingAfter (sedEpochChain r x) A 0 ω ≠ ⊤)
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  have hu : (hittingAfter (sedEpochChain r x) A 0 ω).untopA =
      (sedEpochEntrance r x A ω).untopD 0 := by
    rw [← sedEpochEntrance_apply, ← hk]; rfl
  rwa [hu] at hm

private lemma hit_two_stage_decomp {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {m : ℕ}
    (hsep : Real.sqrt (boundaryXi lam μ₁ μ₂ r) < (m : ℝ) * Real.sqrt (min r 1 / 2))
    {x : ℕ × ℕ} (hxC : x ∈ compactSetC lam μ₁ μ₂ r) {N : ℕ} {ω : SystemSample}
    (hH : ω ∈ epochOverflowSet r m (N + 1) x) :
    let CB := ({(0, 0)} : Set (ℕ × ℕ)) ∪ boundarySetB lam μ₁ μ₂ r
    let CM := compactSetC lam μ₁ μ₂ r ∪ overflowSetM m
    let τ₁ := sedEpochEntrance r x CB
    let k₁ := (τ₁ ω).untopD 0
    let b := sedEpochChain r x k₁ ω
    let ω₁ := shiftSample k₁ ω
    let τ₂ := sedEpochEntrance r b CM
    let k₂ := (τ₂ ω₁).untopD 0
    τ₁ ω ≠ ⊤ ∧ b ∈ boundarySetB lam μ₁ μ₂ r ∧ τ₂ ω₁ ≠ ⊤ ∧
      ((sedEpochChain r b k₂ ω₁ ∈ overflowSetM m) ∨
        (sedEpochChain r b k₂ ω₁ ∈ compactSetC lam μ₁ μ₂ r ∧
          shiftSample k₂ ω₁ ∈ epochOverflowSet r m N (sedEpochChain r b k₂ ω₁))) := by
  intro CB CM τ₁ k₁ b ω₁ τ₂ k₂
  obtain ⟨n, hnN, hnM, hno0⟩ := hH
  have hdisj := disjoint_compactSetC_union_boundarySetB_overflowSetM (lam := lam) (μ₁ := μ₁)
    (μ₂ := μ₂) hr hsep
  have hexit : ∃ j ≤ n, sedEpochChain r x j ω ∉ compactSetC lam μ₁ μ₂ r :=
    ⟨n, le_rfl, fun hC ↦ hdisj.notMem_of_mem_left (Or.inl hC) hnM⟩
  let j₁ := Nat.find hexit
  have hj₁_le : j₁ ≤ n := (Nat.find_spec hexit).1
  have hj₁_notC : sedEpochChain r x j₁ ω ∉ compactSetC lam μ₁ μ₂ r := (Nat.find_spec hexit).2
  have hj₁_pos : 0 < j₁ := by
    rcases Nat.eq_zero_or_pos j₁ with h0 | hpos
    · have hc : sedEpochChain r x j₁ ω = x := by rw [h0, sedEpochChain_zero]
      rw [hc] at hj₁_notC; exact absurd hxC hj₁_notC
    · exact hpos
  have hj₁_prev : sedEpochChain r x (j₁ - 1) ω ∈ compactSetC lam μ₁ μ₂ r :=
    Classical.byContradiction fun hnot ↦
      Nat.find_min hexit (Nat.sub_lt hj₁_pos zero_lt_one) ⟨by omega, hnot⟩
  have hstep1 := stepDist_sedMarkStep_le_one r (sedEpochChain r x (j₁ - 1) ω)
    (epochMark (j₁ - 1) ω)
  have hj₁_B : sedEpochChain r x j₁ ω ∈ boundarySetB lam μ₁ μ₂ r := by
    rw [show j₁ = j₁ - 1 + 1 by omega, sedEpochChain_succ] at hj₁_notC ⊢
    exact (mem_compactSetC_union_boundarySetB_of_step hr.le hj₁_prev hstep1).elim
      (fun hC ↦ absurd hC hj₁_notC) id
  have hτ₁_le : τ₁ ω ≤ WithTop.some j₁ := by
    rw [show τ₁ ω = sedEpochEntrance r x CB ω from rfl, sedEpochEntrance_apply]
    exact hittingAfter_le_of_mem (Nat.zero_le j₁) (Or.inr hj₁_B)
  have hτ₁_ne : τ₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ₁_le
  have hk₁_le : k₁ ≤ j₁ := by
    obtain ⟨m₁, hm₁⟩ := WithTop.ne_top_iff_exists.mp hτ₁_ne
    have hm₁' : k₁ = m₁ := by dsimp only [k₁]; rw [← hm₁, WithTop.untopD_coe]
    rw [hm₁']; exact WithTop.coe_le_coe.mp (hm₁ ▸ hτ₁_le)
  have hk₁_mem : b ∈ CB := sedEpochChain_mem_set_of_sedEpochEntrance hτ₁_ne
  have hk₁_ne0 : b ≠ (0, 0) := by
    rcases eq_or_lt_of_le (hk₁_le.trans hj₁_le) with heq | hlt
    · intro h0
      have hm : (0, 0) ∈ overflowSetM m := by
        rw [← h0]; dsimp only [b]; rw [heq]; exact hnM
      exact hdisj.notMem_of_mem_left (Or.inl (zero_mem_compactSetC hlam hμ₁ hμ₂ hstab)) hm
    · exact hno0 k₁ hlt
  have hbB : b ∈ boundarySetB lam μ₁ μ₂ r := hk₁_mem.elim (fun h0 ↦ absurd h0 hk₁_ne0) id
  have hk₁_pos : 0 < k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with h0 | hpos
    · have : b = x := by dsimp only [b]; rw [h0, sedEpochChain_zero]
      rw [this] at hbB
      exact absurd hbB ((disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_left hxC)
    · exact hpos
  have hsh_n : sedEpochChain r b (n - k₁) ω₁ ∈ overflowSetM m := by
    have heq := sedEpochChain_shiftSample r x k₁ (n - k₁) ω
    rw [show k₁ + (n - k₁) = n by omega] at heq
    rwa [← heq]
  have hτ₂_le : τ₂ ω₁ ≤ WithTop.some (n - k₁) := by
    rw [show τ₂ ω₁ = sedEpochEntrance r b CM ω₁ from rfl, sedEpochEntrance_apply]
    exact hittingAfter_le_of_mem (Nat.zero_le (n - k₁)) (Or.inr hsh_n)
  have hτ₂_ne : τ₂ ω₁ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ₂_le
  have hk₂_le : k₂ ≤ n - k₁ := by
    obtain ⟨m₂, hm₂⟩ := WithTop.ne_top_iff_exists.mp hτ₂_ne
    have hm₂' : k₂ = m₂ := by dsimp only [k₂]; rw [← hm₂, WithTop.untopD_coe]
    rw [hm₂']; exact WithTop.coe_le_coe.mp (hm₂ ▸ hτ₂_le)
  have hk₂_mem : sedEpochChain r b k₂ ω₁ ∈ CM := sedEpochChain_mem_set_of_sedEpochEntrance hτ₂_ne
  refine ⟨hτ₁_ne, hbB, hτ₂_ne, ?_⟩
  rcases hk₂_mem with hC₂ | hM₂
  · refine Or.inr ⟨hC₂, n - (k₁ + k₂), by omega, ?_, fun j hj ↦ ?_⟩
    · have heq := sedEpochChain_shiftSample r b k₂ (n - (k₁ + k₂)) ω₁
      rw [← heq, show ω₁ = shiftSample k₁ ω from rfl, ← sedEpochChain_shiftSample,
        show k₁ + (k₂ + (n - (k₁ + k₂))) = n by omega]
      exact hnM
    · have heq := sedEpochChain_shiftSample r b k₂ j ω₁
      rw [← heq, show ω₁ = shiftSample k₁ ω from rfl, ← sedEpochChain_shiftSample]
      exact hno0 (k₁ + (k₂ + j)) (by omega)
  · exact Or.inl hM₂

private lemma sedEpoch_induction_bound {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {m : ℕ}
    (hsep : Real.sqrt (boundaryXi lam μ₁ μ₂ r) < (m : ℝ) * Real.sqrt (min r 1 / 2)) (N : ℕ) :
    ∀ x ∈ compactSetC lam μ₁ μ₂ r,
      (systemMeasure lam μ₁ μ₂).real (epochOverflowSet r m N x) ≤
        (emptyProbP lam μ₁ μ₂ r)⁻¹ * Real.exp (-thetaExp lam μ₁ μ₂ r *
          ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (boundaryXi lam μ₁ μ₂ r))) := by
  let P := systemMeasure lam μ₁ μ₂
  let p := emptyProbP lam μ₁ μ₂ r
  let ℓ := Real.exp (-thetaExp lam μ₁ μ₂ r *
    ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (boundaryXi lam μ₁ μ₂ r)))
  have hp : 0 < p ∧ p < 1 := emptyProbP_mem_Ioo hlam hμ₁ hμ₂ hstab
  have hθ : 0 < thetaExp lam μ₁ μ₂ r := thetaExp_pos hlam hμ₁ hμ₂ hstab hr
  have hℓ_pos : 0 < ℓ := Real.exp_pos _
  have hℓ_lt : ℓ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  by_cases hpℓ : 1 ≤ p⁻¹ * ℓ
  · intro x _; exact measureReal_le_one.trans hpℓ
  · have hpℓ_lt : p⁻¹ * ℓ < 1 := lt_of_not_ge hpℓ
    let C := compactSetC lam μ₁ μ₂ r
    let B := boundarySetB lam μ₁ μ₂ r
    let M := overflowSetM m
    let CB := ({(0, 0)} : Set (ℕ × ℕ)) ∪ B
    let CM := C ∪ M
    have hdisj := disjoint_compactSetC_union_boundarySetB_overflowSetM (lam := lam) (μ₁ := μ₁)
      (μ₂ := μ₂) hr hsep
    let Cfin := (finite_compactSetC (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
    let Bfin := (finite_boundarySetB (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
    induction N with
    | zero =>
      intro x hxC
      have hemp : epochOverflowSet r m 0 x = ∅ := by
        ext ω; simp only [epochOverflowSet, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_exists, not_and]
        intro n hn hnM _
        rw [Nat.le_zero.mp hn, sedEpochChain_zero] at hnM
        exact hdisj.notMem_of_mem_left (Or.inl hxC) hnM
      rw [hemp, measureReal_empty]
      exact mul_nonneg (inv_nonneg.mpr hp.1.le) hℓ_pos.le
    | succ N ih =>
      intro x hxC
      let τ₁ := sedEpochEntrance r x CB
      have hτ₁ := isStoppingTime_sedEpochEntrance r x CB
      let E_B : (ℕ × ℕ) → Set SystemSample := fun b ↦
        {ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤} ∩
          (fun ω ↦ shiftSample ((τ₁ ω).untopD 0) ω) ⁻¹'
            {ω₁ | (sedEpochEntrance r b CM ω₁ ≠ ⊤ ∧
              sedEpochChain r b ((sedEpochEntrance r b CM ω₁).untopD 0) ω₁ ∈ M) ∨
              (sedEpochEntrance r b CM ω₁ ≠ ⊤ ∧
                sedEpochChain r b ((sedEpochEntrance r b CM ω₁).untopD 0) ω₁ ∈ C ∧
                shiftSample ((sedEpochEntrance r b CM ω₁).untopD 0) ω₁ ∈
                  epochOverflowSet r m N
                    (sedEpochChain r b ((sedEpochEntrance r b CM ω₁).untopD 0) ω₁))}
      have hsub : epochOverflowSet r m (N + 1) x ⊆ ⋃ b ∈ Bfin, E_B b := by
        intro ω hω
        obtain ⟨hτ₁_ne, hbB, hτ₂_ne, hrest⟩ :=
          hit_two_stage_decomp hlam hμ₁ hμ₂ hstab hr hsep hxC hω
        refine mem_biUnion ((finite_boundarySetB hr).mem_toFinset.mpr hbB) ⟨⟨rfl, hτ₁_ne⟩, ?_⟩
        rcases hrest with hM | ⟨hC, hH⟩
        · exact Or.inl ⟨hτ₂_ne, hM⟩
        · exact Or.inr ⟨hτ₂_ne, hC, hH⟩
      have hE_B_le : ∀ b ∈ Bfin, P.real (E_B b) ≤
          P.real ({ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤}) *
            (ℓ + (1 - ℓ) * (p⁻¹ * ℓ)) := fun b hbB_fin ↦ by
        have hbB : b ∈ B := (finite_boundarySetB hr).mem_toFinset.mp hbB_fin
        have hb_notCM : b ∉ CM := fun hCM ↦ hCM.elim
          ((disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_right hbB)
          (hdisj.notMem_of_mem_left (Or.inr hbB))
        let τ₂ := sedEpochEntrance r b CM
        have hτ₂ := isStoppingTime_sedEpochEntrance r b CM
        have hτ₂_ne_m : MeasurableSet {ω₁ | τ₂ ω₁ ≠ ⊤} := by
          simpa only [mem_univ, and_true] using
            measurableSet_sedEpochEntrance_ne_top_and_mem r b CM univ
        let F_M : Set SystemSample := {ω₁ | τ₂ ω₁ ≠ ⊤ ∧
          sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ M}
        let F_C : (ℕ × ℕ) → Set SystemSample := fun y ↦
          {ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩ {ω₁ | τ₂ ω₁ ≠ ⊤} ∩
            (fun ω₁ ↦ shiftSample ((τ₂ ω₁).untopD 0) ω₁) ⁻¹' epochOverflowSet r m N y
        have hF_M_m : MeasurableSet F_M := measurableSet_sedEpochEntrance_ne_top_and_mem r b CM M
        have hF_C_m : ∀ y, MeasurableSet (F_C y) := fun y ↦
          ((hτ₂.measurableSpace_le _ (measurableSet_stoppedShiftSample_event (r := r) (x := b)
            (A := CM) (S := {y}))).inter hτ₂_ne_m).inter
            ((measurable_stoppedShiftSample hτ₂) (measurableSet_epochOverflowSet r m N y))
        have hF_sub : {ω₁ | (τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ M) ∨
              (τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C ∧
                shiftSample ((τ₂ ω₁).untopD 0) ω₁ ∈
                  epochOverflowSet r m N (sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁))} ⊆
            F_M ∪ ⋃ y ∈ Cfin, F_C y := by
          intro ω₁ hω₁
          rcases hω₁ with ⟨h2, hM⟩ | ⟨h2, hC, hH⟩
          · exact Or.inl ⟨h2, hM⟩
          · exact Or.inr (mem_biUnion ((finite_compactSetC hr).mem_toFinset.mpr hC)
              ⟨⟨rfl, h2⟩, hH⟩)
        have hF_C_prob : ∀ y ∈ Cfin, P.real (F_C y) ≤
            P.real ({ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩ {ω₁ | τ₂ ω₁ ≠ ⊤}) *
              (p⁻¹ * ℓ) := fun y hy_fin ↦ by
          have hyC : y ∈ C := (finite_compactSetC hr).mem_toFinset.mp hy_fin
          have hsh := measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ₂
            (measurableSet_stoppedShiftSample_event (r := r) (x := b) (A := CM) (S := {y}))
            (measurableSet_epochOverflowSet r m N y)
          have hsh' : P (F_C y) =
              P ({ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩ {ω₁ | τ₂ ω₁ ≠ ⊤}) *
                P (epochOverflowSet r m N y) := by
            simpa only [F_C, mem_singleton_iff] using hsh
          rw [measureReal_def, hsh', ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
          exact mul_le_mul_of_nonneg_left (ih y hyC) measureReal_nonneg
        have hdisj_y : PairwiseDisjoint (Cfin : Set (ℕ × ℕ)) fun y ↦
            {ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩ {ω₁ | τ₂ ω₁ ≠ ⊤} :=
          fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω₁ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
        have hsum_y_le : (∑ y ∈ Cfin,
            P.real ({ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩ {ω₁ | τ₂ ω₁ ≠ ⊤})) ≤
            P.real {ω₁ | τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C} := by
          have hm_y : ∀ y ∈ Cfin, MeasurableSet
              ({ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩ {ω₁ | τ₂ ω₁ ≠ ⊤}) :=
            fun y _ ↦ (hτ₂.measurableSpace_le _ (measurableSet_stoppedShiftSample_event (r := r)
              (x := b) (A := CM) (S := {y}))).inter hτ₂_ne_m
          rw [← measureReal_biUnion_finset hdisj_y hm_y]
          refine measureReal_mono (fun ω₁ hω₁ ↦ ?_) (measure_ne_top P _)
          simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hω₁
          obtain ⟨y, hy_fin, heq, hne⟩ := hω₁
          exact ⟨hne, heq ▸ (finite_compactSetC hr).mem_toFinset.mp hy_fin⟩
        have hFM_le : P.real F_M ≤ ℓ := by
          refine (lem_hitting_probability_epoch hlam hμ₁ hμ₂ hstab hr m b).trans ?_
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
          exact sub_le_sub_left (Real.sqrt_le_sqrt (lyapunovPhi_le_boundaryXi hr hbB)) _
        have hCM_disj : Disjoint F_M
            {ω₁ | τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C} :=
          Set.disjoint_left.mpr fun ω₁ hM hC ↦ hdisj.notMem_of_mem_left (Or.inl hC.2) hM.2
        have hsum_CM : P.real F_M +
            P.real {ω₁ | τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C} ≤ 1 := by
          have hu : P.real (F_M ∪
                {ω₁ | τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C}) =
              P.real F_M +
                P.real {ω₁ | τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C} := by
            rw [measureReal_def, measure_union hCM_disj
              (measurableSet_sedEpochEntrance_ne_top_and_mem r b CM C),
              ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ← measureReal_def,
              ← measureReal_def]
          rw [← hu]; exact measureReal_le_one
        have hunion_le : P.real (F_M ∪ ⋃ y ∈ Cfin, F_C y) ≤ ℓ + (1 - ℓ) * (p⁻¹ * ℓ) := by
          have hu : P.real (F_M ∪ ⋃ y ∈ Cfin, F_C y) ≤
              P.real F_M + P.real (⋃ y ∈ Cfin, F_C y) := by
            rw [measureReal_def, measureReal_def, measureReal_def,
              ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
            exact ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
              (measure_union_le _ _)
          have h2 : P.real (⋃ y ∈ Cfin, F_C y) ≤ ∑ y ∈ Cfin, P.real (F_C y) :=
            measureReal_biUnion_finset_le Cfin F_C
          have h3 : (∑ y ∈ Cfin, P.real (F_C y)) ≤
              (∑ y ∈ Cfin, P.real ({ω₁ | sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ = y} ∩
                {ω₁ | τ₂ ω₁ ≠ ⊤})) * (p⁻¹ * ℓ) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hF_C_prob
          have hpl_nn : 0 ≤ p⁻¹ * ℓ := mul_nonneg (inv_nonneg.mpr hp.1.le) hℓ_pos.le
          have hC_le : P.real {ω₁ | τ₂ ω₁ ≠ ⊤ ∧ sedEpochChain r b ((τ₂ ω₁).untopD 0) ω₁ ∈ C} ≤
              1 - P.real F_M := by linarith
          have h4 := mul_le_mul_of_nonneg_right (hsum_y_le.trans hC_le) hpl_nn
          have h5 := mul_le_mul_of_nonneg_left hFM_le (show 0 ≤ 1 - p⁻¹ * ℓ by linarith)
          linarith
        have hB_meas_sh := measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ₁
          (measurableSet_stoppedShiftSample_event (r := r) (x := x) (A := CB) (S := {b}))
          (hF_M_m.union
            (MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun (_ : y ∈ Cfin) ↦ hF_C_m y))
        have hB_meas_sh' :
            P ({ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤} ∩
                (fun ω ↦ shiftSample ((τ₁ ω).untopD 0) ω) ⁻¹' (F_M ∪ ⋃ y ∈ Cfin, F_C y)) =
              P ({ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤}) *
                P (F_M ∪ ⋃ y ∈ Cfin, F_C y) := by
          simpa only [mem_singleton_iff] using hB_meas_sh
        have hE_B_sub : E_B b ⊆ {ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤} ∩
            (fun ω ↦ shiftSample ((τ₁ ω).untopD 0) ω) ⁻¹' (F_M ∪ ⋃ y ∈ Cfin, F_C y) :=
          fun ω ⟨h1, h2⟩ ↦ ⟨h1, hF_sub h2⟩
        refine (measureReal_mono hE_B_sub (measure_ne_top P _)).trans ?_
        rw [measureReal_def, hB_meas_sh', ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
        exact mul_le_mul_of_nonneg_left hunion_le measureReal_nonneg
      have hτ₁_ne_m : MeasurableSet {ω | τ₁ ω ≠ ⊤} := by
        simpa only [mem_univ, and_true] using
          measurableSet_sedEpochEntrance_ne_top_and_mem r x CB univ
      have hdisj_b : PairwiseDisjoint (Bfin : Set (ℕ × ℕ)) fun b ↦
          {ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤} :=
        fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
      have hm_b : ∀ b ∈ Bfin, MeasurableSet
          ({ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤}) := fun b _ ↦
        (hτ₁.measurableSpace_le _ (measurableSet_stoppedShiftSample_event (r := r) (x := x)
          (A := CB) (S := {b}))).inter hτ₁_ne_m
      have hsum_B_le : (∑ b ∈ Bfin,
          P.real ({ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤})) ≤ 1 - p := by
        rw [← measureReal_biUnion_finset hdisj_b hm_b]
        have hp_le := emptyProbP_le_hit_zero_before_boundary hlam hμ₁ hμ₂ hr hxC
        have hdisj_0 : Disjoint
            (⋃ b ∈ Bfin, {ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩ {ω | τ₁ ω ≠ ⊤})
            {ω | sedEpochEntrance r x CB ω ≠ ⊤ ∧
              sedEpochChain r x ((sedEpochEntrance r x CB ω).untopD 0) ω = (0, 0)} :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦ by
            simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at h1
            obtain ⟨b, hb_fin, heq, _⟩ := h1
            have hbB := (finite_boundarySetB hr).mem_toFinset.mp hb_fin
            rw [← heq, h2.2] at hbB
            exact (disjoint_compactSetC_boundarySetB lam μ₁ μ₂ r).notMem_of_mem_left
              (zero_mem_compactSetC hlam hμ₁ hμ₂ hstab) hbB
        have hu_m : MeasurableSet {ω | sedEpochEntrance r x CB ω ≠ ⊤ ∧
            sedEpochChain r x ((sedEpochEntrance r x CB ω).untopD 0) ω = (0, 0)} :=
          measurableSet_sedEpochEntrance_ne_top_and_mem r x CB {(0, 0)}
        have hu : P.real ((⋃ b ∈ Bfin, {ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩
              {ω | τ₁ ω ≠ ⊤}) ∪ {ω | sedEpochEntrance r x CB ω ≠ ⊤ ∧
                sedEpochChain r x ((sedEpochEntrance r x CB ω).untopD 0) ω = (0, 0)}) ≤ 1 :=
          measureReal_le_one
        rw [measureReal_def, measure_union hdisj_0 hu_m,
          ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ← measureReal_def,
          ← measureReal_def] at hu
        linarith
      have htot := (measureReal_mono hsub (measure_ne_top P _)).trans
        (measureReal_biUnion_finset_le Bfin E_B)
      have hsum_step : (∑ b ∈ Bfin, P.real (E_B b)) ≤
          (∑ b ∈ Bfin, P.real ({ω | sedEpochChain r x ((τ₁ ω).untopD 0) ω = b} ∩
            {ω | τ₁ ω ≠ ⊤})) * (ℓ + (1 - ℓ) * (p⁻¹ * ℓ)) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hE_B_le
      have hpl_nn : 0 ≤ p⁻¹ * ℓ := mul_nonneg (inv_nonneg.mpr hp.1.le) hℓ_pos.le
      have hcoeff_nn : 0 ≤ ℓ + (1 - ℓ) * (p⁻¹ * ℓ) :=
        add_nonneg hℓ_pos.le (mul_nonneg (sub_nonneg.mpr hℓ_lt.le) hpl_nn)
      have hmul_step := mul_le_mul_of_nonneg_right hsum_B_le hcoeff_nn
      have halg : (1 - p) * (ℓ + (1 - ℓ) * (p⁻¹ * ℓ)) ≤ p⁻¹ * ℓ := by
        have hp_ne : p ≠ 0 := hp.1.ne'
        have hdiff : p⁻¹ * ℓ - (1 - p) * (ℓ + (1 - ℓ) * (p⁻¹ * ℓ)) =
            p * ℓ + (1 - p) * p⁻¹ * ℓ ^ 2 := by field_simp; ring
        have hnn : 0 ≤ p * ℓ + (1 - p) * p⁻¹ * ℓ ^ 2 :=
          add_nonneg (mul_nonneg hp.1.le hℓ_pos.le)
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) (inv_nonneg.mpr hp.1.le))
              (sq_nonneg ℓ))
        linarith
      exact htot.trans (hsum_step.trans (hmul_step.trans halg))

/-- **Lemma 6 (`lem:overflow_bp`, busy-period overflow tail)**: under positive rates,
$\lambda < \mu_1 + \mu_2$, $r > 0$, and $m \in \mathbb{N}$, the probability that the queue lengths
of $Q_r^{\mathrm{SED}}(t)$ exceed $m$ during the first busy period starting from $(0, 0)$ is at
most $p_r^{-1} \exp(-\theta_r (m \sqrt{(r \wedge 1)/2} - \sqrt{\xi_r}))$. -/
theorem lem_overflow_bp {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {m : ℕ} :
    (systemMeasure lam μ₁ μ₂).real
        {ω | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ sedBusyReturnTime r ω ∧
          m < max (sedQueueProcess r (0, 0) t ω).1 (sedQueueProcess r (0, 0) t ω).2} ≤
      (emptyProbP lam μ₁ μ₂ r)⁻¹ * Real.exp (-thetaExp lam μ₁ μ₂ r *
        ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (boundaryXi lam μ₁ μ₂ r))) := by
  let P := systemMeasure lam μ₁ μ₂
  by_cases hsep : Real.sqrt (boundaryXi lam μ₁ μ₂ r) < (m : ℝ) * Real.sqrt (min r 1 / 2)
  · let y := sedFirstArrivalState r
    have hyC : y ∈ compactSetC lam μ₁ μ₂ r := by
      rw [show y = sedFirstArrivalState r from rfl, sedFirstArrivalState_eq_ite]
      split_ifs
      · exact one_zero_mem_compactSetC hlam hμ₁ hμ₂ hstab
      · exact zero_one_mem_compactSetC hlam hμ₁ hμ₂ hstab
    let τ_arr : SystemSample → WithTop ℕ := fun ω ↦ sedFirstArrivalEpoch ω + 1
    have hτ_arr : IsStoppingTime epochFiltration τ_arr :=
      isStoppingTime_sedFirstArrivalEpoch_add_one
    have hae_arr : ∀ᵐ ω ∂P, τ_arr ω ≠ ⊤ := by
      filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω hne
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [show τ_arr ω = sedFirstArrivalEpoch ω + 1 from rfl, ← hk]
      exact WithTop.coe_ne_top
    let sh_arr : SystemSample → SystemSample := fun ω ↦ shiftSample ((τ_arr ω).untopD 0) ω
    have hmp_arr := measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂ hτ_arr hae_arr
    have hae_sub : {ω | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ sedBusyReturnTime r ω ∧
          m < max (sedQueueProcess r (0, 0) t ω).1 (sedQueueProcess r (0, 0) t ω).2} ≤ᵐ[P]
        sh_arr ⁻¹' (⋃ N : ℕ, epochOverflowSet r m N y) := by
      filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂,
        ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω ⟨hpos, hω⟩ hfin
      intro ⟨t, ht_le, ht_gt⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hk' : sedFirstArrivalEpoch ω = WithTop.some k := hk.symm
      have hsh_eq : sh_arr ω = shiftSample (k + 1) ω := by
        dsimp only [sh_arr, τ_arr]
        rw [hk']; rfl
      have hge_t1 : epochTime (k + 1) ω ≤ t := by
        by_contra hlt
        have h0 := sedQueueProcess_zero_of_lt_firstArrival r hω
          (Or.inr (by rw [hk', WithTop.untopD_coe]; exact not_le.mp hlt))
        rw [h0] at ht_gt; simp at ht_gt
      let u : ℝ≥0 := t - epochTime (k + 1) ω
      have htu : t = epochTime (k + 1) ω + u := (add_tsub_cancel_of_le hge_t1).symm
      have hω1 : Tendsto (fun n ↦ epochTime n (shiftSample (k + 1) ω)) atTop atTop :=
        tendsto_epochTime_shiftSample hω (k + 1)
      have hq_eq : sedQueueProcess r (0, 0) t ω =
          sedEpochChain r y (epochCount u (shiftSample (k + 1) ω)) (shiftSample (k + 1) ω) := by
        rw [htu, sedQueueProcess_add_firstArrival_eq_shiftSample r hω hk' u,
          sedQueueProcess_of_tendsto r y hω1 u]
      have hnM : sedEpochChain r y (epochCount u (shiftSample (k + 1) ω))
          (shiftSample (k + 1) ω) ∈ overflowSetM m := by
        rw [mem_overflowSetM_iff, ← hq_eq]; omega
      have hno0 : ∀ j < epochCount u (shiftSample (k + 1) ω),
          sedEpochChain r y j (shiftSample (k + 1) ω) ≠ (0, 0) := by
        intro j hj hj0
        have hpos1 : ∀ i, 0 < epochDelta i (shiftSample (k + 1) ω) := fun i ↦ by
          rw [epochDelta_shiftSample]; exact hpos (k + 1 + i)
        have ht_j : epochTime j (shiftSample (k + 1) ω) < u := by
          have hj1 : j + 1 ≤ epochCount u (shiftSample (k + 1) ω) := hj
          have h1 := (le_epochCount_iff hω1).mp hj1
          rw [epochTime_succ] at h1
          exact (lt_add_of_pos_right _ (hpos1 j)).trans_le h1
        have hEnt_le : sedEntranceTime r y {(0, 0)} (shiftSample (k + 1) ω) ≤
            (epochTime j (shiftSample (k + 1) ω) : WithTop ℝ≥0) := by
          rw [sedEntranceTime_apply]
          exact hittingAfter_le_of_mem zero_le (by
            rw [sedQueueProcess_epochTime r y hpos1 hω1 j]; exact hj0)
        rw [sedBusyReturnTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin,
          hk', WithTop.untopD_coe] at ht_le
        have hsum_lt : (epochTime (k + 1) ω : WithTop ℝ≥0) +
            sedEntranceTime r y {(0, 0)} (shiftSample (k + 1) ω) < (t : WithTop ℝ≥0) := by
          have hlt1 : (epochTime (k + 1) ω : WithTop ℝ≥0) +
              (epochTime j (shiftSample (k + 1) ω) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by
            rw [← WithTop.coe_add, WithTop.coe_lt_coe, htu]
            exact add_lt_add_of_le_of_lt le_rfl ht_j
          exact (add_le_add_right hEnt_le _).trans_lt hlt1
        exact not_le_of_gt hsum_lt ht_le
      rw [mem_preimage, mem_iUnion, hsh_eq]
      exact ⟨epochCount u (shiftSample (k + 1) ω), epochCount u (shiftSample (k + 1) ω), le_rfl,
        hnM, hno0⟩
    have hUnion_le : P.real (⋃ N : ℕ, epochOverflowSet r m N y) ≤
        (emptyProbP lam μ₁ μ₂ r)⁻¹ * Real.exp (-thetaExp lam μ₁ μ₂ r *
          ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (boundaryXi lam μ₁ μ₂ r))) := by
      have hmono : Monotone (epochOverflowSet r m · y) := fun N₁ N₂ hN ω ⟨n, hn, h1, h2⟩ ↦
        ⟨n, hn.trans hN, h1, h2⟩
      have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
      have htend_real : Tendsto (fun N ↦ P.real (epochOverflowSet r m N y)) atTop
          (𝓝 (P.real (⋃ N, epochOverflowSet r m N y))) := by
        have hfin : P (⋃ N, epochOverflowSet r m N y) ≠ ⊤ := measure_ne_top P _
        simpa only [measureReal_def, Function.comp_def] using
          ((ENNReal.continuousAt_toReal hfin).tendsto).comp htend
      exact le_of_tendsto htend_real (Filter.Eventually.of_forall fun N ↦
        sedEpoch_induction_bound hlam hμ₁ hμ₂ hstab hr hsep N y hyC)
    have hpre_eq : P.real (sh_arr ⁻¹' (⋃ N : ℕ, epochOverflowSet r m N y)) =
        P.real (⋃ N : ℕ, epochOverflowSet r m N y) := by
      have hm_u : MeasurableSet (⋃ N : ℕ, epochOverflowSet r m N y) :=
        MeasurableSet.iUnion fun N ↦ measurableSet_epochOverflowSet r m N y
      exact hmp_arr.measureReal_preimage hm_u.nullMeasurableSet
    have hmeas_le : P.real {ω | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ sedBusyReturnTime r ω ∧
          m < max (sedQueueProcess r (0, 0) t ω).1 (sedQueueProcess r (0, 0) t ω).2} ≤
        P.real (sh_arr ⁻¹' (⋃ N : ℕ, epochOverflowSet r m N y)) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    exact hmeas_le.trans (hpre_eq.symm ▸ hUnion_le)
  · have hle_sep : (m : ℝ) * Real.sqrt (min r 1 / 2) ≤ Real.sqrt (boundaryXi lam μ₁ μ₂ r) :=
      not_lt.mp hsep
    have hθ : 0 < thetaExp lam μ₁ μ₂ r := thetaExp_pos hlam hμ₁ hμ₂ hstab hr
    have hexp_ge : 1 ≤ Real.exp (-thetaExp lam μ₁ μ₂ r *
        ((m : ℝ) * Real.sqrt (min r 1 / 2) - Real.sqrt (boundaryXi lam μ₁ μ₂ r))) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    have hp := emptyProbP_mem_Ioo (r := r) hlam hμ₁ hμ₂ hstab
    have hpinv : 1 ≤ (emptyProbP lam μ₁ μ₂ r)⁻¹ := (one_le_inv₀ hp.1).mpr hp.2.le
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hpinv hexp_ge)

end Papers.arxiv_2609_06881

end
