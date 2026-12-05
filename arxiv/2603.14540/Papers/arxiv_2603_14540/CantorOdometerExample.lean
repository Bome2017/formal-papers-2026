module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2603_14540.EssentialMinimality
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Example 3: The Odometer Map on the Cantor Space

Formalization of Example 3 (`PiNat.odometer` on $X = \{0, 1\}^{\mathbb{N}_0}$ modeled as
`ℕ → Bool` under `PiNat.metricSpace`) from Sections 2.1, 3.3, and 4.2 of Joan Claramunt,
*Combinatorial approximations of dynamical systems: a separated graph approach*
(`arXiv:2603.14540v1`), lines 774–787, 1465–1544, and 1881–1890, using standard Lean axioms only.

## Formalization Notes

* In Section 3.3 (`sep_graphs_dynam_syst.tex:1472, 1474`), the even and odd red-edge routing
  formulas omit the upper bound $l \le n - 1$ (`l < n`) in Case 2 and write
  $i \in \{0, \dots, n\}$ instead of $i \in \{0, \dots, n - 1\}$ in Case 3. Counterexamples to
  both literal formulas are proved in `odometer_red_even_literal_counterexample` (`n = 2`,
  `[0, 0, 1]`) and `odometer_red_odd_literal_counterexample` (`n = 1`, `[1, 0]`); the repaired
  bounds are proved in `uniqueRedOutgoing_odometer_even_cases` and
  `uniqueRedOutgoing_odometer_odd_cases`.
* In `figure:odometer_Cantor` (`L1486–1510`), `C3` is labeled $[\underline{1}1]$ and `C4` is
  labeled $[\underline{1}0]$ (matching the red edges at `L1516–1521`), while the blue edges at
  `L1507–1510` connect `D5`/`D6` (`[100]`, `[101]`) to `C3` and `D7`/`D8` (`[110]`, `[111]`) to
  `C4` (`odometer_level2_figure_blue_mismatch`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_14540

open Filter Function Set TopologicalSpace
open scoped Clopens Finset Topology

/-! ### 1. Clopen cylinders, dyadic partition sequence, and diameters (Example 2.7) -/

section CylindersAndPartitions

/-- Clopen cylinder $[\underline{w_0} \cdots w_{r-1}]$ in `TopologicalSpace.Clopens (ℕ → Bool)`. -/
def odometerCylinder (w : List Bool) : TopologicalSpace.Clopens (ℕ → Bool) :=
  ⟨PiNat.wordCylinder w, PiNat.isClopen_wordCylinder w⟩

theorem odometerCylinder_def (w : List Bool) :
    odometerCylinder w = ⟨PiNat.wordCylinder w, PiNat.isClopen_wordCylinder w⟩ := by rfl

@[simp, norm_cast] theorem coe_odometerCylinder (w : List Bool) :
    ((odometerCylinder w : TopologicalSpace.Clopens (ℕ → Bool)) : Set (ℕ → Bool)) =
      PiNat.wordCylinder w := by rfl

@[simp, grind =] theorem mem_odometerCylinder_iff {x : ℕ → Bool} {w : List Bool} :
    x ∈ odometerCylinder w ↔ ∀ i (h : i < w.length), x i = w[i] := by
  change x ∈ PiNat.wordCylinder w ↔ _; exact PiNat.mem_wordCylinder_iff

@[simp] theorem odometerCylinder_nil : odometerCylinder [] = ⊤ :=
  TopologicalSpace.Clopens.ext <| by simp [coe_odometerCylinder, PiNat.wordCylinder_nil]

@[simp] theorem odometerCylinder_ne_bot (w : List Bool) : odometerCylinder w ≠ ⊥ := fun h ↦ by
  obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty w
  exact (h ▸ hx : x ∈ (⊥ : TopologicalSpace.Clopens (ℕ → Bool)))

@[simp] theorem odometerCylinder_le_iff {v w : List Bool} :
    odometerCylinder w ≤ odometerCylinder v ↔ v <+: w :=
  PiNat.wordCylinder_subset_wordCylinder_iff

@[simp] theorem odometerCylinder_inj {v w : List Bool} :
    odometerCylinder v = odometerCylinder w ↔ v = w :=
  ⟨fun h ↦ (odometerCylinder_le_iff.mp h.symm.le).eq_of_length_le
    (odometerCylinder_le_iff.mp h.le).length_le, fun h ↦ by subst h; rfl⟩

/-- Distinct words of the same length determine disjoint clopen cylinders. -/
theorem disjoint_odometerCylinder_of_length_eq {v w : List Bool} (hlen : v.length = w.length)
    (hne : v ≠ w) : Disjoint (odometerCylinder v) (odometerCylinder w) := by
  rw [disjoint_iff]
  exact TopologicalSpace.Clopens.ext (PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ h.elim
    (fun hvw ↦ hne (hvw.eq_of_length_le hlen.ge))
    (fun hwv ↦ hne (hwv.eq_of_length_le hlen.le).symm)).inter_eq

/-- Exact diameter `Metric.diam (odometerCylinder w : Set (ℕ → Bool)) = (1 / 2 : ℝ) ^ w.length`
under `PiNat.metricSpace`. -/
theorem diam_odometerCylinder (w : List Bool) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
    Metric.diam (odometerCylinder w : Set (ℕ → Bool)) = (1 / 2 : ℝ) ^ w.length := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦
    PiNat.mem_cylinder_iff_dist_le.mp fun i hi ↦
      (mem_odometerCylinder_iff.mp hx i hi).trans (mem_odometerCylinder_iff.mp hy i hi).symm) ?_
  let x : ℕ → Bool := PiNat.prependWord w (fun _ ↦ false)
  let y : ℕ → Bool := PiNat.prependWord w (fun _ ↦ true)
  have hxy_ne : x ≠ y := fun heq ↦ by have h := congrFun heq w.length; simp [x, y] at h
  have hfd : PiNat.firstDiff x y = w.length := le_antisymm
    (by by_contra! hlt
        exact (by simp [x, y] : x w.length ≠ y w.length) (PiNat.apply_eq_of_lt_firstDiff hlt))
    ((PiNat.mem_cylinder_iff_le_firstDiff hxy_ne w.length).mp fun i hi ↦ by
      simp [x, y, PiNat.prependWord_apply_of_lt hi])
  have hdist : dist x y = (1 / 2 : ℝ) ^ w.length := by
    change @dist (ℕ → Bool) (PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)).toDist x y = _
    rw [← hfd]; exact PiNat.dist_eq_of_ne hxy_ne
  exact hdist ▸ Metric.dist_le_diam_of_mem (odometerCylinder w).isClosed.isCompact.isBounded
    (PiNat.prependWord_mem_wordCylinder w _) (PiNat.prependWord_mem_wordCylinder w _)

private def odometerSuccFinpartition (k : ℕ) :
    Finpartition (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) where
  parts := Finset.univ.map ⟨fun α : Fin (k + 1) → Bool ↦ odometerCylinder (List.ofFn α),
    fun _ _ h ↦ List.ofFn_injective (odometerCylinder_inj.mp h)⟩
  supIndep := Set.PairwiseDisjoint.supIndep fun _ hA _ hB hAB ↦ by
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hA hB
    obtain ⟨α, rfl⟩ := hA; obtain ⟨β, rfl⟩ := hB
    exact disjoint_odometerCylinder_of_length_eq (by simp) fun h ↦ hAB (congrArg odometerCylinder h)
  sup_parts := TopologicalSpace.Clopens.ext <| by
    rw [TopologicalSpace.Clopens.coe_finset_sup, TopologicalSpace.Clopens.coe_top]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion₂.mpr
      ⟨odometerCylinder (List.ofFn fun i : Fin (k + 1) ↦ x i),
        Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        mem_odometerCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn]⟩
  bot_notMem := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun α hα ↦ odometerCylinder_ne_bot _ hα

/-- Dyadic clopen partition sequence on Cantor space `ℕ → Bool`: `odometerPartition 0 = {⊤}` and
`odometerPartition (k + 1) = {odometerCylinder (List.ofFn α) | α : Fin (k + 1) → Bool}`. -/
def odometerPartition : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens (ℕ → Bool))
  | 0 => Finpartition.indiscrete top_ne_bot
  | k + 1 => odometerSuccFinpartition k

theorem odometerPartition_zero :
    odometerPartition 0 = Finpartition.indiscrete top_ne_bot := by rfl
@[simp] theorem parts_odometerPartition_zero : (odometerPartition 0).parts = {⊤} := by rfl
theorem mem_parts_odometerPartition_zero {Z : TopologicalSpace.Clopens (ℕ → Bool)} :
    Z ∈ (odometerPartition 0).parts ↔ Z = ⊤ := Finset.mem_singleton

@[simp] theorem mem_parts_odometerPartition_iff {n : ℕ}
    {Z : TopologicalSpace.Clopens (ℕ → Bool)} :
    Z ∈ (odometerPartition n).parts ↔ ∃ w : List Bool, w.length = n ∧ Z = odometerCylinder w := by
  cases n with
  | zero =>
    rw [mem_parts_odometerPartition_zero]; constructor
    · intro h; exact ⟨[], rfl, by simpa using h⟩
    · rintro ⟨w, hw, h⟩; obtain rfl := List.length_eq_zero_iff.mp hw; simpa using h
  | succ k =>
    change Z ∈ (odometerSuccFinpartition k).parts ↔ _
    simp only [odometerSuccFinpartition, Finset.mem_map, Finset.mem_univ, true_and]; constructor
    · rintro ⟨α, hα⟩; exact ⟨List.ofFn α, List.length_ofFn, hα.symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun i ↦ w[i.1]'(by omega), congrArg odometerCylinder ?_⟩
      exact List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by rw [List.getElem_ofFn]

theorem odometerCylinder_mem_odometerPartition {n : ℕ} {w : List Bool} (hw : w.length = n) :
    odometerCylinder w ∈ (odometerPartition n).parts :=
  mem_parts_odometerPartition_iff.mpr ⟨w, hw, rfl⟩

theorem partOf_odometerPartition_zero (x : ℕ → Bool) :
    Clopens.partOf (odometerPartition 0) x = ⊤ :=
  (Clopens.partOf_eq_iff (by simp)).mpr (mem_univ x)

@[simp] theorem partOf_odometerPartition (n : ℕ) (x : ℕ → Bool) :
    Clopens.partOf (odometerPartition n) x = odometerCylinder (List.ofFn fun i : Fin n ↦ x i) :=
  (Clopens.partOf_eq_iff (odometerCylinder_mem_odometerPartition List.length_ofFn)).mpr
    (mem_odometerCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn])

@[simp] theorem card_parts_odometerPartition (n : ℕ) : #(odometerPartition n).parts = 2 ^ n := by
  cases n with | zero => simp | succ k =>
    change #(odometerSuccFinpartition k).parts = _; simp [odometerSuccFinpartition]

theorem card_parts_odometerPartition_zero : #(odometerPartition 0).parts = 1 := by simp
theorem card_parts_odometerPartition_pos {n : ℕ} (_ : 1 ≤ n) :
    #(odometerPartition n).parts = 2 ^ n := card_parts_odometerPartition n

/-- Exact diameter of every block in `odometerPartition n` for `n ≥ 1`. -/
theorem diam_mem_odometerPartition {n : ℕ} (_ : 1 ≤ n)
    {Z : TopologicalSpace.Clopens (ℕ → Bool)} (hZ : Z ∈ (odometerPartition n).parts) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
    Metric.diam (Z : Set (ℕ → Bool)) = (1 / 2 : ℝ) ^ n := by
  obtain ⟨w, hw, rfl⟩ := mem_parts_odometerPartition_iff.mp hZ
  simpa [hw] using diam_odometerCylinder w

/-- Maximum block diameter `Clopens.maxBlockDiam (odometerPartition n) = (1 / 2 : ℝ) ^ n`. -/
@[simp] theorem maxBlockDiam_odometerPartition (n : ℕ) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
    Clopens.maxBlockDiam (odometerPartition n) = (1 / 2 : ℝ) ^ n := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  obtain ⟨Z, hZ, hZdiam⟩ := Clopens.exists_mem_diam_eq_maxBlockDiam (odometerPartition n)
  obtain ⟨w, hw, rfl⟩ := mem_parts_odometerPartition_iff.mp hZ
  exact hZdiam.symm.trans ((diam_odometerCylinder w).trans (by rw [hw]))

/-- `odometerPartition` is stepwise refining: `odometerPartition (n + 1) ≤ odometerPartition n`. -/
theorem odometerPartition_step_le (n : ℕ) : odometerPartition (n + 1) ≤ odometerPartition n := by
  intro Z hZ; obtain ⟨w, hw, rfl⟩ := mem_parts_odometerPartition_iff.mp hZ
  exact ⟨odometerCylinder (w.take n), odometerCylinder_mem_odometerPartition (by simp [hw]),
    odometerCylinder_le_iff.mpr (List.take_prefix n w)⟩

/-- `odometerPartition` is a refined sequence of clopen partitions on Cantor space `ℕ → Bool`. -/
theorem isRefinedPartitionSeq_odometerPartition :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
    Clopens.IsRefinedPartitionSeq odometerPartition := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  rw [Clopens.isRefinedPartitionSeq_iff]
  refine ⟨odometerPartition_step_le, isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨_, ⟨_, rfl⟩, Z, _, hZ⟩ ↦ hZ ▸ Z.isOpen) fun x U hxU hU ↦ ?_, ?_⟩
  · obtain ⟨_, ⟨y, n, rfl⟩, hxv, hvU⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Bool)).exists_subset_of_mem_open hxU hU
    have hcyl : PiNat.cylinder y n =
        (odometerCylinder (PiNat.res x n).reverse : Set (ℕ → Bool)) := by
      rw [coe_odometerCylinder, PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff_eq.mp hxv]
    exact ⟨_, mem_iUnion.mpr ⟨n, odometerCylinder (PiNat.res x n).reverse,
      odometerCylinder_mem_odometerPartition (by simp), rfl⟩,
      by rw [← hcyl]; exact hxv, hcyl ▸ hvU⟩
  · simp_rw [maxBlockDiam_odometerPartition]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end CylindersAndPartitions

/-! ### 2. Odometer action on cylinders and `h`-refinement (Example 2.7) -/

section OdometerAction

/-- Successor operation on finite binary words `List Bool` with carry from left to right. -/
def odometerWord : List Bool → List Bool
  | [] => [] | false :: t => true :: t | true :: t => false :: odometerWord t

/-- Predecessor operation on finite binary words `List Bool` with borrow from left to right. -/
def odometerWordPred : List Bool → List Bool
  | [] => [] | true :: t => false :: t | false :: t => true :: odometerWordPred t

@[simp] theorem odometerWord_nil : odometerWord [] = [] := by rfl
@[simp] theorem odometerWord_cons_false (t : List Bool) :
    odometerWord (false :: t) = true :: t := by rfl
@[simp] theorem odometerWord_cons_true (t : List Bool) :
    odometerWord (true :: t) = false :: odometerWord t := by rfl
@[simp] theorem odometerWordPred_nil : odometerWordPred [] = [] := by rfl
@[simp] theorem odometerWordPred_cons_true (t : List Bool) :
    odometerWordPred (true :: t) = false :: t := by rfl
@[simp] theorem odometerWordPred_cons_false (t : List Bool) :
    odometerWordPred (false :: t) = true :: odometerWordPred t := by rfl

@[simp] theorem length_odometerWord (w : List Bool) : (odometerWord w).length = w.length := by
  induction w with | nil => rfl | cons b _ ih => cases b <;> simp [ih]
@[simp] theorem length_odometerWordPred (w : List Bool) :
    (odometerWordPred w).length = w.length := by
  induction w with | nil => rfl | cons b _ ih => cases b <;> simp [ih]
@[simp] theorem odometerWordPred_odometerWord (w : List Bool) :
    odometerWordPred (odometerWord w) = w := by
  induction w with | nil => rfl | cons b _ ih => cases b <;> simp [ih]
@[simp] theorem odometerWord_odometerWordPred (w : List Bool) :
    odometerWord (odometerWordPred w) = w := by
  induction w with | nil => rfl | cons b _ ih => cases b <;> simp [ih]
@[simp] theorem odometerWord_replicate_true_cons_false (k : ℕ) (t : List Bool) :
    odometerWord (List.replicate k true ++ false :: t) = List.replicate k false ++ true :: t := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
@[simp] theorem odometerWord_replicate_true (k : ℕ) :
    odometerWord (List.replicate k true) = List.replicate k false := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

private theorem odometer_mem_wordCylinder {x : ℕ → Bool} {w : List Bool}
    (hx : x ∈ PiNat.wordCylinder w) : PiNat.odometer x ∈ PiNat.wordCylinder (odometerWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons b t ih =>
    rw [PiNat.mem_wordCylinder_iff] at hx ⊢
    have h0 : x 0 = b := hx 0 (by simp)
    have ht : PiNat.shift x ∈ PiNat.wordCylinder t := PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      simpa [PiNat.shift_apply, add_comm] using hx (i + 1) (Nat.succ_lt_succ hi)
    cases b with
    | false =>
      intro i hi; cases i with
      | zero => simp [PiNat.odometer_def, h0]
      | succ k =>
        have hnot : ¬ ∀ j < k + 1, x j = true := fun h ↦ by
          have := h 0 (Nat.zero_lt_succ k); simp [h0] at this
        rw [PiNat.odometer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        simp only [odometerWord_cons_false, List.getElem_cons_succ]
        have hxk := hx (k + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at hxk
        exact hxk
    | true =>
      have ho := PiNat.mem_wordCylinder_iff.mp (ih ht)
      intro i hi; cases i with
      | zero => simp [PiNat.odometer_def, h0]
      | succ k =>
        have hiff : (∀ j < k + 1, x j = true) ↔ ∀ j < k, PiNat.shift x j = true := by
          refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
          · simpa [PiNat.shift_apply, add_comm] using h (j + 1) (Nat.succ_lt_succ hj)
          · cases j with
            | zero => exact h0
            | succ j =>
              simpa [PiNat.shift_apply, add_comm] using h j (Nat.lt_of_succ_lt_succ hj)
        have hok := ho k (Nat.lt_of_succ_lt_succ (by simpa using hi))
        simp only [odometerWord_cons_true, List.getElem_cons_succ]
        rw [PiNat.odometer_def] at hok ⊢
        by_cases hc : ∀ j < k + 1, x j = true
        · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true] at hok ⊢
          simpa [PiNat.shift_apply, add_comm] using hok
        · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false] at hok ⊢
          simpa [PiNat.shift_apply, add_comm] using hok

private theorem not_getElem_odometerWord_map_not {w : List Bool} {i : ℕ}
    (hi1 : i < (odometerWord (w.map not)).length) (hi2 : i < (odometerWordPred w).length) :
    (!(odometerWord (w.map not))[i]) = (odometerWordPred w)[i] := by
  induction w generalizing i with
  | nil => simp at hi2
  | cons b t ih => cases b with
    | false => cases i with
      | zero => simp | succ k => exact ih (by simpa using hi1) (by simpa using hi2)
    | true => cases i with | zero => simp | succ k => simp

private theorem odometer_symm_mem_wordCylinder {y : ℕ → Bool} {w : List Bool}
    (hy : y ∈ PiNat.wordCylinder w) :
    PiNat.odometer.symm y ∈ PiNat.wordCylinder (odometerWordPred w) := by
  have hny : (fun m ↦ !y m) ∈ PiNat.wordCylinder (w.map not) :=
    PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      simp [PiNat.mem_wordCylinder_iff.mp hy i (by simpa using hi)]
  have ho := PiNat.mem_wordCylinder_iff.mp (odometer_mem_wordCylinder hny)
  refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
  have hiw : i < (odometerWord (w.map not)).length := by simpa using hi
  rw [PiNat.odometer_symm_apply, ho i hiw, not_getElem_odometerWord_map_not hiw hi]

/-- `PiNat.odometer` maps `PiNat.wordCylinder w` onto `PiNat.wordCylinder (odometerWord w)`. -/
theorem odometer_image_wordCylinder (w : List Bool) :
    PiNat.odometer '' PiNat.wordCylinder w = PiNat.wordCylinder (odometerWord w) := by
  ext y; refine ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ odometer_mem_wordCylinder hx, fun hy ↦ ?_⟩
  refine ⟨PiNat.odometer.symm y, ?_, PiNat.odometer.apply_symm_apply y⟩
  have h1 := odometer_symm_mem_wordCylinder hy; rwa [odometerWordPred_odometerWord] at h1

@[simp] theorem clopensOrderIso_odometer_odometerCylinder (w : List Bool) :
    clopensOrderIso PiNat.odometer (odometerCylinder w) = odometerCylinder (odometerWord w) :=
  TopologicalSpace.Clopens.ext <| by
    rw [coe_clopensOrderIso, coe_odometerCylinder, coe_odometerCylinder]
    exact odometer_image_wordCylinder w

@[simp] theorem clopensOrderIso_odometer_symm_odometerCylinder (w : List Bool) :
    clopensOrderIso PiNat.odometer.symm (odometerCylinder w) =
      odometerCylinder (odometerWordPred w) := by
  nth_rw 1 [← odometerWord_odometerWordPred w]
  rw [← clopensOrderIso_odometer_odometerCylinder (odometerWordPred w), clopensOrderIso_symm_apply]

@[simp] theorem length_iterate_odometerWord (m : ℕ) (w : List Bool) :
    (odometerWord^[m] w).length = w.length := by
  induction m generalizing w with | zero => rfl | succ m ih =>
    rw [Function.iterate_succ_apply', length_odometerWord, ih]

theorem clopensOrderIso_odometer_zpow_nat (m : ℕ) (w : List Bool) :
    (clopensOrderIso PiNat.odometer ^ (m : ℤ)) (odometerCylinder w) =
      odometerCylinder (odometerWord^[m] w) := by
  induction m with | zero => simp | succ m ih =>
    rw [Nat.cast_succ, add_comm, zpow_add, zpow_one]
    change clopensOrderIso PiNat.odometer
      ((clopensOrderIso PiNat.odometer ^ (m : ℤ)) (odometerCylinder w)) = _
    rw [ih, clopensOrderIso_odometer_odometerCylinder, Function.iterate_succ_apply']

private noncomputable def binVal (w : List Bool) : ℕ :=
  PiNat.binaryPrefixVal w.length (PiNat.prependWord w fun _ ↦ false)

private theorem binVal_lt (w : List Bool) : binVal w < 2 ^ w.length :=
  PiNat.binaryPrefixVal_lt w.length _

private theorem eq_of_binVal_eq {v w : List Bool} (hlen : v.length = w.length)
    (h : binVal v = binVal w) : v = w :=
  List.ext_getElem hlen fun i hi _ ↦ by
    have h' : PiNat.binaryPrefixVal w.length (PiNat.prependWord v fun _ ↦ false) =
        PiNat.binaryPrefixVal w.length (PiNat.prependWord w fun _ ↦ false) := by
      rw [binVal, binVal, hlen] at h; exact h
    have hci := PiNat.binaryPrefixVal_eq_iff.mp h' i (by omega)
    rwa [PiNat.prependWord_apply_of_lt hi, PiNat.prependWord_apply_of_lt (by omega)] at hci

private theorem binVal_odometerWord_mod (w : List Bool) :
    binVal (odometerWord w) ≡ binVal w + 1 [MOD 2 ^ w.length] := by
  have ho := odometer_mem_wordCylinder (PiNat.prependWord_mem_wordCylinder w fun _ ↦ false)
  have hval : PiNat.binaryPrefixVal w.length (PiNat.odometer (PiNat.prependWord w fun _ ↦ false)) =
      binVal (odometerWord w) := by
    rw [binVal, length_odometerWord]
    exact PiNat.binaryPrefixVal_eq_iff.mpr fun i hi ↦ by
      rw [PiNat.mem_wordCylinder_iff.mp ho i (by simp [hi]),
        PiNat.prependWord_apply_of_lt (by simp [hi])]
  rw [← hval]; exact PiNat.binaryPrefixVal_odometer_mod w.length _

private theorem binVal_odometerWord_iterate_mod (m : ℕ) (w : List Bool) :
    binVal (odometerWord^[m] w) ≡ binVal w + m [MOD 2 ^ w.length] := by
  induction m with | zero => rfl | succ m ih =>
    rw [Function.iterate_succ_apply' odometerWord m w]
    have hstep := binVal_odometerWord_mod (odometerWord^[m] w)
    rw [length_iterate_odometerWord] at hstep
    exact hstep.trans (by simpa [add_assoc] using ih.add_right 1)

/-- Modular `PiNat.binaryPrefixVal` characterization of `(clopensOrderIso PiNat.odometer ^ (m : ℤ))`
acting on equal-length cylinder blocks. -/
theorem clopensOrderIso_odometer_zpow_odometerCylinder_eq_iff {m : ℕ} {v w : List Bool}
    (hlen : v.length = w.length) :
    (clopensOrderIso PiNat.odometer ^ (m : ℤ)) (odometerCylinder v) = odometerCylinder w ↔
      PiNat.binaryPrefixVal w.length (PiNat.prependWord w (fun _ ↦ false)) ≡
        PiNat.binaryPrefixVal v.length (PiNat.prependWord v (fun _ ↦ false)) + m
          [MOD 2 ^ v.length] := by
  rw [clopensOrderIso_odometer_zpow_nat, odometerCylinder_inj]
  change _ ↔ binVal w ≡ binVal v + m [MOD 2 ^ v.length]
  have hmod := binVal_odometerWord_iterate_mod m v
  refine ⟨fun h ↦ h ▸ hmod, fun h ↦ eq_of_binVal_eq (by simp [hlen]) ?_⟩
  have h' := hmod.trans h.symm; change _ % 2 ^ v.length = _ % 2 ^ v.length at h'
  rwa [Nat.mod_eq_of_lt (by simpa using binVal_lt (odometerWord^[m] v)),
    Nat.mod_eq_of_lt (hlen ▸ binVal_lt w)] at h'

/-- Concrete evaluations from Example 2.7 (L786): `ad([00]) = [10]`, `ad([10]) = [01]`,
`ad([01]) = [11]`, and `ad([11]) = [00]`. -/
theorem clopensOrderIso_odometer_length_two :
    clopensOrderIso PiNat.odometer (odometerCylinder [false, false]) =
      odometerCylinder [true, false] ∧
    clopensOrderIso PiNat.odometer (odometerCylinder [true, false]) =
      odometerCylinder [false, true] ∧
    clopensOrderIso PiNat.odometer (odometerCylinder [false, true]) =
      odometerCylinder [true, true] ∧
    clopensOrderIso PiNat.odometer (odometerCylinder [true, true]) =
      odometerCylinder [false, false] := by simp

/-- `PiNat.odometer` permutes the partition `odometerPartition n`. -/
@[simp] theorem mapClopenPartition_odometer (n : ℕ) :
    mapClopenPartition PiNat.odometer (odometerPartition n) = odometerPartition n := by
  ext Z; simp only [mem_parts_mapClopenPartition_iff, mem_parts_odometerPartition_iff]; constructor
  · rintro ⟨w, hw, hEq⟩
    have hZ := congrArg (clopensOrderIso PiNat.odometer) hEq.symm
    simp only [clopensOrderIso_apply_symm, clopensOrderIso_odometer_odometerCylinder] at hZ
    exact ⟨odometerWord w, by simp [hw], hZ.symm⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨odometerWordPred w, by simp [hw], by simp⟩

/-- `PiNat.odometer.symm` permutes the partition `odometerPartition n`. -/
@[simp] theorem mapClopenPartition_odometer_symm (n : ℕ) :
    mapClopenPartition PiNat.odometer.symm (odometerPartition n) = odometerPartition n := by
  nth_rw 1 [← mapClopenPartition_odometer n]; rw [mapClopenPartition_symm_apply]

/-- Dynamical wedge refinement for `PiNat.odometer` and `odometerPartition`. -/
theorem odometerPartition_le_wedge_map (n : ℕ) :
    odometerPartition (n + 1) ≤
      Clopens.wedge (mapClopenPartition PiNat.odometer (odometerPartition n))
        (mapClopenPartition PiNat.odometer.symm (odometerPartition n)) := by
  rw [mapClopenPartition_odometer, mapClopenPartition_odometer_symm, Clopens.wedge_idem]
  exact odometerPartition_step_le n

/-- `odometerPartition` is a `PiNat.odometer`-refined partition sequence on `ℕ → Bool`. -/
theorem isHRefinedPartitionSeq_odometer :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
    IsHRefinedPartitionSeq PiNat.odometer odometerPartition := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  rw [isHRefinedPartitionSeq_iff]
  exact ⟨isRefinedPartitionSeq_odometerPartition, odometerPartition_le_wedge_map⟩

end OdometerAction

/-! ### 3. Odometer `h`-diagram cardinalities and blue/red routing (Section 3.3) -/

section OdometerHDiagram

/-- Level-`0` vertex cardinality: $|F^{0, 0}| = 1$. -/
theorem card_hDiagramVertexLevel_odometer_zero :
    Nat.card (hDiagramVertexLevel PiNat.odometer odometerPartition 0) = 1 := by
  rw [card_hDiagramVertexLevel, card_parts_odometerPartition_zero]

/-- Level-`n` vertex cardinality for `n ≥ 1`: $|F^{0, n}| = 2^n$. -/
theorem card_hDiagramVertexLevel_odometer_pos {n : ℕ} (_ : 1 ≤ n) :
    Nat.card (hDiagramVertexLevel PiNat.odometer odometerPartition n) = 2 ^ n := by
  rw [card_hDiagramVertexLevel, card_parts_odometerPartition]

/-- Level-`n` blue edge cardinality: $|B^{(n)}| = 2^{n+1}$. -/
theorem card_blueLevelEdges_odometer (n : ℕ) :
    Nat.card (blueLevelEdges PiNat.odometer odometerPartition n) = 2 ^ (n + 1) := by
  rw [card_blueLevelEdges odometerPartition_step_le n, card_parts_odometerPartition]

/-- Level-`n` red edge cardinality: $|R^{(n)}| = 2^{n+1}$. -/
theorem card_redLevelEdges_odometer (n : ℕ) :
    Nat.card (redLevelEdges PiNat.odometer odometerPartition n) = 2 ^ (n + 1) := by
  rw [card_redLevelEdges odometerPartition_le_wedge_map n, card_parts_odometerPartition]

/-- Total level-`n` edge cardinality: $|F^{1, n}| = 2 \cdot 2^{n+1}$. -/
theorem card_hDiagramEdgeLevel_odometer (n : ℕ) :
    Nat.card (hDiagramEdgeLevel PiNat.odometer odometerPartition n) = 2 * 2 ^ (n + 1) := by
  rw [card_hDiagramEdgeLevel_eq_two_mul odometerPartition_step_le odometerPartition_le_wedge_map n,
    card_parts_odometerPartition]

/-- Blue edge routing for `n ≥ 1`: `uniqueBlueOutgoing` sends `odometerCylinder (List.ofFn ε)` at
level `n + 1` to `odometerCylinder ((List.ofFn ε).take n)`. -/
theorem uniqueBlueOutgoing_odometer_right {n : ℕ} (_ : 1 ≤ n) (ε : Fin (n + 1) → Bool)
    {v : HDiagramVertex PiNat.odometer odometerPartition} (hv : v.level = n + 1)
    (hpart : v.part = odometerCylinder (List.ofFn ε)) :
    (uniqueBlueOutgoing odometerPartition_step_le (by omega : 1 ≤ v.level)).right =
      ⟨n, odometerCylinder ((List.ofFn ε).take n),
        odometerCylinder_mem_odometerPartition (by simp)⟩ := by
  have h1 : 1 ≤ v.level := by omega
  have hr_lvl : (uniqueBlueOutgoing odometerPartition_step_le h1).right.level = n := by
    rw [uniqueBlueOutgoing_right_level, hv]; omega
  obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts v.part_mem
  exact HDiagramVertex.ext hr_lvl <| Clopens.eq_of_mem_parts
    (hr_lvl ▸ (uniqueBlueOutgoing odometerPartition_step_le h1).right.part_mem)
    (odometerCylinder_mem_odometerPartition (by simp))
    (le_uniqueBlueOutgoing_right_part odometerPartition_step_le h1 hx)
    (odometerCylinder_le_iff.mpr (List.take_prefix n _) (hpart ▸ hx))

private theorem uniqueRedOutgoing_odometer_right_eq {n : ℕ}
    (g : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (w : List Bool)
    {v : HDiagramVertex PiNat.odometer odometerPartition} (hv : v.level = n + 1)
    (hpart : v.part = odometerCylinder w) (hg : PiNat.odometer ^ ((-1 : ℤ) ^ n) = g.symm)
    (hmem : clopensOrderIso g (odometerCylinder (w.take n)) ∈ (odometerPartition n).parts) :
    (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right =
      ⟨n, clopensOrderIso g (odometerCylinder (w.take n)), hmem⟩ := by
  have h1 : 1 ≤ v.level := by omega
  have hr_lvl : (uniqueRedOutgoing odometerPartition_le_wedge_map h1).right.level = n := by
    rw [uniqueRedOutgoing_right_level, hv]; omega
  have hred := le_uniqueRedOutgoing_target odometerPartition_le_wedge_map h1
  rw [show v.level - 1 = n by omega, hg] at hred
  obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts v.part_mem
  exact HDiagramVertex.ext hr_lvl <| Clopens.eq_of_mem_parts
    (hr_lvl ▸ (uniqueRedOutgoing odometerPartition_le_wedge_map h1).right.part_mem) hmem
    (by simpa [mem_clopensOrderIso_iff] using hred hx)
    (by rw [mem_clopensOrderIso_iff, Homeomorph.symm_apply_apply]
        exact (odometerCylinder_le_iff.mpr (List.take_prefix n w)) (hpart ▸ hx))

/-- Red edge routing at even levels `n`. -/
theorem uniqueRedOutgoing_odometer_even_right {n : ℕ} (hn : Even n) (w : List Bool)
    (hw : w.length = n + 1) {v : HDiagramVertex PiNat.odometer odometerPartition}
    (hv : v.level = n + 1) (hpart : v.part = odometerCylinder w) :
    (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right =
      ⟨n, clopensOrderIso PiNat.odometer.symm (odometerCylinder (w.take n)), by
        rw [clopensOrderIso_odometer_symm_odometerCylinder]
        exact odometerCylinder_mem_odometerPartition (by simp [hw])⟩ :=
  uniqueRedOutgoing_odometer_right_eq PiNat.odometer.symm w hv hpart
    (by rw [hn.neg_one_pow, zpow_one, Homeomorph.symm_symm]) _

/-- Red edge routing at odd levels `n`. -/
theorem uniqueRedOutgoing_odometer_odd_right {n : ℕ} (hn : Odd n) (w : List Bool)
    (hw : w.length = n + 1) {v : HDiagramVertex PiNat.odometer odometerPartition}
    (hv : v.level = n + 1) (hpart : v.part = odometerCylinder w) :
    (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right =
      ⟨n, clopensOrderIso PiNat.odometer (odometerCylinder (w.take n)), by
        rw [clopensOrderIso_odometer_odometerCylinder]
        exact odometerCylinder_mem_odometerPartition (by simp [hw])⟩ :=
  uniqueRedOutgoing_odometer_right_eq PiNat.odometer w hv hpart
    (by rw [hn.neg_one_pow, zpow_neg_one]; rfl) _

private theorem ofFn_head_eq (m : ℕ) (a : Bool) (ε : Fin (m + 2) → Bool) :
    (List.ofFn fun i : Fin (m + 1) ↦ if (i : ℕ) = 0 then a else ε ⟨i, by omega⟩) =
      a :: List.ofFn fun j : Fin m ↦ ε ⟨j + 1, by omega⟩ := by rw [List.ofFn_succ]; simp

private theorem take_ofFn_eq_cons {m : ℕ} (a : Bool) (ε : Fin (m + 2) → Bool) (h0 : ε 0 = a) :
    (List.ofFn ε).take (m + 1) = a :: List.ofFn fun j : Fin m ↦ ε ⟨j + 1, by omega⟩ :=
  List.ext_getElem (by simp) fun i _ _ ↦ by
    cases i with
    | zero => simpa using h0
    | succ j =>
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_cons_succ, List.getElem_ofFn]

private theorem ofFn_carry_eq {n l : ℕ} (hln : l < n) (a : Bool) (ε : Fin (n + 1) → Bool) :
    (List.ofFn fun i : Fin n ↦
      if (i : ℕ) < l then a else if (i : ℕ) = l then !a else ε ⟨i, by omega⟩) =
      List.replicate l a ++ (!a) ::
        List.ofFn fun j : Fin (n - (l + 1)) ↦ ε ⟨l + 1 + j, by omega⟩ := by
  refine List.ext_getElem (by simp; omega) fun i _ _ ↦ ?_
  simp only [List.getElem_ofFn]; rcases lt_trichotomy i l with hil | rfl | hli
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hil h, List.getElem_append_left (by simp [hil]),
      List.getElem_replicate]
  · simp [List.getElem_append_right]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      List.getElem_append_right (by simp; omega)]
    simp [show i - l = (i - (l + 1)) + 1 by omega, show l + 1 + (i - (l + 1)) = i by omega]

private theorem take_ofFn_eq_carry {n l : ℕ} (hln : l < n) (a : Bool) (ε : Fin (n + 1) → Bool)
    (ha : ∀ i (hi : i < l), ε ⟨i, by omega⟩ = a) (hb : ε ⟨l, by omega⟩ = !a) :
    (List.ofFn ε).take n = List.replicate l a ++ (!a) ::
      List.ofFn fun j : Fin (n - (l + 1)) ↦ ε ⟨l + 1 + j, by omega⟩ := by
  rw [← ofFn_carry_eq hln a ε]
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  simp only [List.getElem_take, List.getElem_ofFn]
  split_ifs with h1 h2
  · exact ha i h1
  · exact (congrArg ε (Fin.ext h2)).trans hb
  · rfl

private theorem take_ofFn_eq_replicate {n : ℕ} (a : Bool) (ε : Fin (n + 1) → Bool)
    (h : ∀ i (hi : i < n), ε ⟨i, by omega⟩ = a) :
    (List.ofFn ε).take n = List.replicate n a :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [List.getElem_take, List.getElem_ofFn, h i (lt_of_lt_of_le hi (by simp)),
      List.getElem_replicate]

private theorem red_even_of_word {n : ℕ} {ε : Fin (n + 1) → Bool}
    {v : HDiagramVertex PiNat.odometer odometerPartition} (hv1 : 1 ≤ v.level)
    (hred : (uniqueRedOutgoing odometerPartition_le_wedge_map hv1).right.part =
      clopensOrderIso PiNat.odometer.symm (odometerCylinder ((List.ofFn ε).take n)))
    {zWord : List Bool} (hword : odometerWord zWord = (List.ofFn ε).take n) :
    (uniqueRedOutgoing odometerPartition_le_wedge_map hv1).right.part = odometerCylinder zWord ∧
      odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer (odometerCylinder zWord) :=
  ⟨hred.trans (by rw [← hword, ← clopensOrderIso_odometer_odometerCylinder,
      clopensOrderIso_symm_apply]),
   by rw [clopensOrderIso_odometer_odometerCylinder, hword]
      exact odometerCylinder_le_iff.mpr (List.take_prefix n _)⟩

private theorem red_odd_of_word {n : ℕ} {ε : Fin (n + 1) → Bool}
    {v : HDiagramVertex PiNat.odometer odometerPartition} (hv1 : 1 ≤ v.level)
    (hred : (uniqueRedOutgoing odometerPartition_le_wedge_map hv1).right.part =
      clopensOrderIso PiNat.odometer (odometerCylinder ((List.ofFn ε).take n)))
    {zWord : List Bool} (hword : odometerWord ((List.ofFn ε).take n) = zWord) :
    (uniqueRedOutgoing odometerPartition_le_wedge_map hv1).right.part = odometerCylinder zWord ∧
      odometerCylinder (List.ofFn ε) ≤
        clopensOrderIso PiNat.odometer.symm (odometerCylinder zWord) :=
  ⟨hred.trans (by rw [clopensOrderIso_odometer_odometerCylinder, hword]),
   by rw [clopensOrderIso_odometer_symm_odometerCylinder, ← hword, odometerWordPred_odometerWord]
      exact odometerCylinder_le_iff.mpr (List.take_prefix n _)⟩

/-- Explicit even-level red edge 3-case routing (L1472, with `1 ≤ l < n` in Case 2 and `∀ i < n`
in Case 3 matching L1475 and Figure `\ref{figure:odometer_Cantor}`). -/
theorem uniqueRedOutgoing_odometer_even_cases {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n)
    (ε : Fin (n + 1) → Bool) {v : HDiagramVertex PiNat.odometer odometerPartition}
    (hv : v.level = n + 1) (hpart : v.part = odometerCylinder (List.ofFn ε)) :
    (ε 0 = true →
      let Z := odometerCylinder (List.ofFn fun i : Fin n ↦
        if (i : ℕ) = 0 then false else ε ⟨i, by omega⟩)
      (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right.part = Z ∧
        odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer Z) ∧
    (∀ (l : ℕ) (_ : 1 ≤ l) (hln : l < n), (∀ i (hi : i < l), ε ⟨i, by omega⟩ = false) →
      ε ⟨l, by omega⟩ = true →
      let Z := odometerCylinder (List.ofFn fun i : Fin n ↦
        if (i : ℕ) < l then true else if (i : ℕ) = l then false else ε ⟨i, by omega⟩)
      (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right.part = Z ∧
        odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer Z) ∧
    ((∀ i (hi : i < n), ε ⟨i, by omega⟩ = false) →
      let Z := odometerCylinder (List.replicate n true)
      (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right.part = Z ∧
        odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer Z) := by
  have hred := congrArg HDiagramVertex.part
    (uniqueRedOutgoing_odometer_even_right hn (List.ofFn ε) List.length_ofFn hv hpart)
  dsimp only at hred
  refine ⟨fun h0 ↦ red_even_of_word (by omega) hred ?_,
    fun l _ hln h0 h1 ↦ red_even_of_word (by omega) hred ?_,
    fun h0 ↦ red_even_of_word (by omega) hred ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [ofFn_head_eq, odometerWord_cons_false, ← take_ofFn_eq_cons true ε h0]
  · have hz := ofFn_carry_eq hln true ε; simp only [Bool.not_true] at hz
    have ht := take_ofFn_eq_carry hln false ε h0 h1; simp only [Bool.not_false] at ht
    rw [hz, ht, odometerWord_replicate_true_cons_false]
  · rw [odometerWord_replicate_true, take_ofFn_eq_replicate false ε h0]

/-- Explicit odd-level red edge 3-case routing (L1474, with `1 ≤ l < n` in Case 2 and `∀ i < n`
in Case 3). -/
theorem uniqueRedOutgoing_odometer_odd_cases {n : ℕ} (hn : Odd n) (ε : Fin (n + 1) → Bool)
    {v : HDiagramVertex PiNat.odometer odometerPartition} (hv : v.level = n + 1)
    (hpart : v.part = odometerCylinder (List.ofFn ε)) :
    (ε 0 = false →
      let Z := odometerCylinder (List.ofFn fun i : Fin n ↦
        if (i : ℕ) = 0 then true else ε ⟨i, by omega⟩)
      (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right.part = Z ∧
        odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer.symm Z) ∧
    (∀ (l : ℕ) (_ : 1 ≤ l) (hln : l < n), (∀ i (hi : i < l), ε ⟨i, by omega⟩ = true) →
      ε ⟨l, by omega⟩ = false →
      let Z := odometerCylinder (List.ofFn fun i : Fin n ↦
        if (i : ℕ) < l then false else if (i : ℕ) = l then true else ε ⟨i, by omega⟩)
      (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right.part = Z ∧
        odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer.symm Z) ∧
    ((∀ i (hi : i < n), ε ⟨i, by omega⟩ = true) →
      let Z := odometerCylinder (List.replicate n false)
      (uniqueRedOutgoing odometerPartition_le_wedge_map (by omega : 1 ≤ v.level)).right.part = Z ∧
        odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer.symm Z) := by
  have hred := congrArg HDiagramVertex.part
    (uniqueRedOutgoing_odometer_odd_right hn (List.ofFn ε) List.length_ofFn hv hpart)
  dsimp only at hred
  refine ⟨fun h0 ↦ red_odd_of_word (by omega) hred ?_,
    fun l _ hln h1 h0 ↦ red_odd_of_word (by omega) hred ?_,
    fun h1 ↦ red_odd_of_word (by omega) hred ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn.pos).symm⟩
    rw [take_ofFn_eq_cons false ε h0, odometerWord_cons_false, ofFn_head_eq]
  · have hz := ofFn_carry_eq hln false ε; simp only [Bool.not_false] at hz
    have ht := take_ofFn_eq_carry hln true ε h1 h0; simp only [Bool.not_true] at ht
    rw [ht, hz, odometerWord_replicate_true_cons_false]
  · rw [take_ofFn_eq_replicate true ε h1, odometerWord_replicate_true]

/-- Explicit `n = 2` sample transitions from L1475: blue edges `[ε₀ ε₁ ε₂] → [ε₀ ε₁]` and red
edges `[1 ε₁ ε₂] ⊆ ad([0 ε₁])`, `[0 1 ε₂] ⊆ ad([1 0])`, `[0 0 ε₂] ⊆ ad([1 1])`. -/
theorem odometer_level2_transitions (ε₀ ε₁ ε₂ : Bool) :
    let v (a b c : Bool) : HDiagramVertex PiNat.odometer odometerPartition :=
      ⟨3, odometerCylinder [a, b, c], odometerCylinder_mem_odometerPartition rfl⟩
    (uniqueBlueOutgoing odometerPartition_step_le (by simp [v] : 1 ≤ (v ε₀ ε₁ ε₂).level)).right =
      ⟨2, odometerCylinder [ε₀, ε₁], odometerCylinder_mem_odometerPartition rfl⟩ ∧
    ((uniqueRedOutgoing odometerPartition_le_wedge_map
      (by simp [v] : 1 ≤ (v true ε₁ ε₂).level)).right =
      ⟨2, odometerCylinder [false, ε₁], odometerCylinder_mem_odometerPartition rfl⟩ ∧
      odometerCylinder [true, ε₁, ε₂] ≤
        clopensOrderIso PiNat.odometer (odometerCylinder [false, ε₁])) ∧
    ((uniqueRedOutgoing odometerPartition_le_wedge_map
      (by simp [v] : 1 ≤ (v false true ε₂).level)).right =
      ⟨2, odometerCylinder [true, false], odometerCylinder_mem_odometerPartition rfl⟩ ∧
      odometerCylinder [false, true, ε₂] ≤
        clopensOrderIso PiNat.odometer (odometerCylinder [true, false])) ∧
    ((uniqueRedOutgoing odometerPartition_le_wedge_map
      (by simp [v] : 1 ≤ (v false false ε₂).level)).right =
      ⟨2, odometerCylinder [true, true], odometerCylinder_mem_odometerPartition rfl⟩ ∧
      odometerCylinder [false, false, ε₂] ≤
        clopensOrderIso PiNat.odometer (odometerCylinder [true, true])) := by
  intro v; refine ⟨?_, ⟨?_, by simp⟩, ⟨?_, by simp⟩, ⟨?_, by simp⟩⟩
  · simpa [List.ofFn_succ] using uniqueBlueOutgoing_odometer_right (n := 2) (by decide)
      ![ε₀, ε₁, ε₂] rfl (by simp [v, List.ofFn_succ])
  · exact (uniqueRedOutgoing_odometer_even_right (n := 2) even_two
      [true, ε₁, ε₂] rfl rfl rfl).trans (HDiagramVertex.ext rfl (by simp))
  · exact (uniqueRedOutgoing_odometer_even_right (n := 2) even_two
      [false, true, ε₂] rfl rfl rfl).trans (HDiagramVertex.ext rfl (by simp))
  · exact (uniqueRedOutgoing_odometer_even_right (n := 2) even_two
      [false, false, ε₂] rfl rfl rfl).trans (HDiagramVertex.ext rfl (by simp))

/-- Counterexample to the literal index bounds in L1472 (`n = 2`, $[\underline{0}01]$): Case 1 fails
(`ε 0 = false`), literal Case 2 triggers at `l = 2` (yielding a word of length `≥ 3`, not in
`odometerPartition 2`), and literal Case 3 fails (`¬ ∀ i : Fin 3, ε i = false`), whereas the true
red outgoing edge goes to `[true, true]` (matching L1475: `[0, 0, 1] ⊆ ad([1, 1])`). -/
theorem odometer_red_even_literal_counterexample :
    let ε : Fin 3 → Bool := ![false, false, true]
    let v : HDiagramVertex PiNat.odometer odometerPartition :=
      ⟨3, odometerCylinder (List.ofFn ε), odometerCylinder_mem_odometerPartition List.length_ofFn⟩
    ε 0 ≠ true ∧
    ((∀ i (hi : i < 2), ε ⟨i, by omega⟩ = false) ∧ ε ⟨2, by omega⟩ = true) ∧
    (∀ tail : List Bool,
      odometerCylinder (List.replicate 2 true ++ false :: tail) ∉ (odometerPartition 2).parts) ∧
    (¬ ∀ i : Fin 3, ε i = false) ∧
    (uniqueRedOutgoing odometerPartition_le_wedge_map (by simp [v] : 1 ≤ v.level)).right.part =
      odometerCylinder [true, true] ∧
    odometerCylinder (List.ofFn ε) ≤ clopensOrderIso PiNat.odometer (odometerCylinder [true, true])
      := by
  intro ε v
  have hred := congrArg HDiagramVertex.part
    (uniqueRedOutgoing_odometer_even_right (n := 2) even_two [false, false, true] rfl (v := v) rfl
      (by simp [v, ε, List.ofFn_succ]))
  refine ⟨by decide, ⟨fun i hi ↦ ?_, by decide⟩, fun tail hmem ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · rcases i with _ | _ | i
    · simp [ε]
    · simp [ε]
    · omega
  · obtain ⟨w, hw, heq⟩ := mem_parts_odometerPartition_iff.mp hmem
    have hlen := congrArg List.length (odometerCylinder_inj.mp heq)
    simp at hlen; omega
  · have h2 := h 2; simp [ε] at h2
  · simpa [clopensOrderIso_odometer_symm_odometerCylinder] using hred
  · simp [ε, List.ofFn_succ]

/-- Counterexample to the literal index bounds in L1474 (`n = 1`, $[\underline{1}0]$): Case 1 fails
(`ε 0 = true`), literal Case 2 triggers at `l = 1` (yielding a word of length `≥ 2`, not in
`odometerPartition 1`), and literal Case 3 fails (`¬ ∀ i : Fin 2, ε i = true`), whereas the true
red outgoing edge goes to `[false]` (matching `figure:odometer_Cantor`: `[1, 0] ⊆ ad⁻¹([0])`). -/
theorem odometer_red_odd_literal_counterexample :
    let ε : Fin 2 → Bool := ![true, false]
    let v : HDiagramVertex PiNat.odometer odometerPartition :=
      ⟨2, odometerCylinder (List.ofFn ε), odometerCylinder_mem_odometerPartition List.length_ofFn⟩
    ε 0 ≠ false ∧
    ((∀ i (hi : i < 1), ε ⟨i, by omega⟩ = true) ∧ ε ⟨1, by omega⟩ = false) ∧
    (∀ tail : List Bool,
      odometerCylinder (List.replicate 1 false ++ true :: tail) ∉ (odometerPartition 1).parts) ∧
    (¬ ∀ i : Fin 2, ε i = true) ∧
    (uniqueRedOutgoing odometerPartition_le_wedge_map (by simp [v] : 1 ≤ v.level)).right.part =
      odometerCylinder [false] ∧
    odometerCylinder (List.ofFn ε) ≤
      clopensOrderIso PiNat.odometer.symm (odometerCylinder [false]) := by
  intro ε v
  have hred := congrArg HDiagramVertex.part
    (uniqueRedOutgoing_odometer_odd_right (n := 1) (Nat.odd_iff.mpr rfl) [true, false] rfl
      (v := v) rfl (by simp [v, ε, List.ofFn_succ]))
  refine ⟨by decide, ⟨fun i hi ↦ ?_, by decide⟩, fun tail hmem ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · rcases i with _ | i
    · simp [ε]
    · omega
  · obtain ⟨w, hw, heq⟩ := mem_parts_odometerPartition_iff.mp hmem
    have hlen := congrArg List.length (odometerCylinder_inj.mp heq)
    simp at hlen; omega
  · have h1 := h 1; simp [ε] at h1
  · simpa [clopensOrderIso_odometer_odometerCylinder] using hred
  · simp [ε, List.ofFn_succ]

/-- Verification of `figure:odometer_Cantor` (`L1486–1510`) blue-edge mismatch: `D5`/`D6`
(`[1, 0, b]`) target `[1, 0]` (`C4`), not `C3 = [1, 1]`; `D7`/`D8` (`[1, 1, b]`) target `[1, 1]`
(`C3`), not `C4 = [1, 0]`. -/
theorem odometer_level2_figure_blue_mismatch (b : Bool) :
    let vD56 : HDiagramVertex PiNat.odometer odometerPartition :=
      ⟨3, odometerCylinder [true, false, b], odometerCylinder_mem_odometerPartition rfl⟩
    let vD78 : HDiagramVertex PiNat.odometer odometerPartition :=
      ⟨3, odometerCylinder [true, true, b], odometerCylinder_mem_odometerPartition rfl⟩
    (uniqueBlueOutgoing odometerPartition_step_le (by simp [vD56] : 1 ≤ vD56.level)).right.part =
      odometerCylinder [true, false] ∧
    ¬ (odometerCylinder [true, false, b] ≤ odometerCylinder [true, true]) ∧
    (uniqueBlueOutgoing odometerPartition_step_le (by simp [vD78] : 1 ≤ vD78.level)).right.part =
      odometerCylinder [true, true] ∧
    ¬ (odometerCylinder [true, true, b] ≤ odometerCylinder [true, false]) := by
  intro vD56 vD78
  have hb56 := congrArg HDiagramVertex.part (odometer_level2_transitions true false b).1
  have hb78 := congrArg HDiagramVertex.part (odometer_level2_transitions true true b).1
  refine ⟨hb56, ?_, hb78, ?_⟩ <;> simp

end OdometerHDiagram

/-! ### 4. Minimality of the Cantor odometer via property (EM) (Section 4.2, Example 4.11) -/

section OdometerMinimality

/-- For every `n`, `PiNat.odometer` acts transitively on `(odometerPartition (n + 1)).parts`
(L1882–1883). -/
theorem odometer_transitive_on_partition {n : ℕ}
    {Z W : TopologicalSpace.Clopens (ℕ → Bool)}
    (hZ : Z ∈ (odometerPartition (n + 1)).parts)
    (hW : W ∈ (odometerPartition (n + 1)).parts) :
    ∃ m : ℕ, m < 2 ^ (n + 1) ∧ (clopensOrderIso PiNat.odometer ^ (m : ℤ)) Z = W := by
  obtain ⟨w₁, hw₁, rfl⟩ := mem_parts_odometerPartition_iff.mp hZ
  obtain ⟨w₂, hw₂, rfl⟩ := mem_parts_odometerPartition_iff.mp hW
  let p := 2 ^ (n + 1); let m := (p + binVal w₂ - binVal w₁) % p
  refine ⟨m, Nat.mod_lt _ (by positivity),
    (clopensOrderIso_odometer_zpow_odometerCylinder_eq_iff (hw₁.trans hw₂.symm)).mpr ?_⟩
  have h1 : binVal w₁ < p := by simpa [p, hw₁] using binVal_lt w₁
  have h2 : binVal w₂ < p := by simpa [p, hw₂] using binVal_lt w₂
  change binVal w₂ ≡ binVal w₁ + m [MOD 2 ^ w₁.length]
  rw [hw₁, Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show binVal w₁ + (p + binVal w₂ - binVal w₁) = p + binVal w₂ by omega,
    Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

private theorem binVal_replicate_false (k : ℕ) : binVal (List.replicate k false) = 0 := by
  rw [binVal, List.length_replicate, PiNat.binaryPrefixVal_def]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [PiNat.prependWord_apply_of_lt (by simp [Finset.mem_range.mp hi]), List.getElem_replicate]
    simp

private theorem odometerWord_append_of_ne_replicate_true {v u : List Bool}
    (hv : v ≠ List.replicate v.length true) : odometerWord (v ++ u) = odometerWord v ++ u := by
  induction v with
  | nil => exact absurd rfl hv
  | cons b t ih => cases b with
    | false => rfl
    | true =>
      exact congrArg (List.cons false)
        (ih fun h ↦ hv (by rw [List.length_cons, List.replicate_succ, ← h]))

private theorem odometerWord_iterate_replicate_false (k : ℕ) (u : List Bool) :
    ∀ m < 2 ^ k,
      odometerWord^[m] (List.replicate k false ++ u) =
        odometerWord^[m] (List.replicate k false) ++ u ∧
      binVal (odometerWord^[m] (List.replicate k false)) = m := by
  intro m hm; induction m with
  | zero => simp [binVal_replicate_false]
  | succ m ih =>
    obtain ⟨ih_app, ih_val⟩ := ih (Nat.lt_of_succ_lt hm)
    let v := odometerWord^[m] (List.replicate k false)
    have hvlen : v.length = k := by simp [v]
    have hv_ne : v ≠ List.replicate v.length true := fun heq ↦ by
      have hm_mod := binVal_odometerWord_mod v
      have h0 : odometerWord v = List.replicate k false := by
        rw [heq, hvlen, odometerWord_replicate_true]
      rw [h0, binVal_replicate_false, ih_val, hvlen] at hm_mod
      change 0 % 2 ^ k = (m + 1) % 2 ^ k at hm_mod
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hm] at hm_mod; omega
    have hmod := binVal_odometerWord_mod v
    rw [ih_val, hvlen] at hmod; change _ % 2 ^ k = _ % 2 ^ k at hmod
    rw [Nat.mod_eq_of_lt (by simpa [hvlen] using binVal_lt (odometerWord v)),
      Nat.mod_eq_of_lt hm] at hmod
    exact ⟨by rw [Function.iterate_succ_apply' odometerWord m, ih_app,
        odometerWord_append_of_ne_replicate_true hv_ne,
        ← Function.iterate_succ_apply' odometerWord m],
      by simpa [Function.iterate_succ_apply', v] using hmod⟩

private theorem clopensOrderIso_odometer_zpow_zeros_append (n : ℕ) (w u : List Bool)
    (hw : w.length = n + 1) :
    let m := binVal w
    (clopensOrderIso PiNat.odometer ^ (m : ℤ))
      (odometerCylinder (List.replicate (n + 1) false ++ u)) = odometerCylinder (w ++ u) := by
  intro m
  obtain ⟨happ, hval⟩ := odometerWord_iterate_replicate_false (n + 1) u m (hw ▸ binVal_lt w)
  rw [clopensOrderIso_odometer_zpow_nat, happ, eq_of_binVal_eq (by simp [hw]) hval]

/-- Prefix-window orbit formula (L1884–1885): given `w₁, u` with `w₁.length = n + 1`, there
exists `k < 2 ^ (n + 1)` such that for every `w₂` of length `n + 1`, some `j : ℤ` with
`-(k : ℤ) ≤ j ≤ -(k : ℤ) + 2 ^ (n + 1) - 1` (hence `|j| ≤ 2 ^ (n + 1) - 1`) maps
`odometerCylinder (w₁ ++ u)` to `odometerCylinder (w₂ ++ u)`. -/
theorem odometer_prefixWindow_orbit {n : ℕ} (w₁ u : List Bool) (hw₁ : w₁.length = n + 1) :
    ∃ k : ℕ, k < 2 ^ (n + 1) ∧
      ∀ w₂ : List Bool, w₂.length = n + 1 →
        ∃ j : ℤ, -(k : ℤ) ≤ j ∧ j ≤ -(k : ℤ) + (2 : ℤ) ^ (n + 1) - 1 ∧
          |j| ≤ (2 : ℤ) ^ (n + 1) - 1 ∧
          (clopensOrderIso PiNat.odometer ^ j) (odometerCylinder (w₁ ++ u)) =
            odometerCylinder (w₂ ++ u) := by
  let k := binVal w₁; have hk : k < 2 ^ (n + 1) := hw₁ ▸ binVal_lt w₁
  refine ⟨k, hk, fun w₂ hw₂ ↦ ?_⟩
  let m₂ := binVal w₂; have hm₂ : m₂ < 2 ^ (n + 1) := hw₂ ▸ binVal_lt w₂
  let j : ℤ := (m₂ : ℤ) - (k : ℤ)
  have hkZ : (k : ℤ) < (2 : ℤ) ^ (n + 1) := by exact_mod_cast hk
  have hm₂Z : (m₂ : ℤ) < (2 : ℤ) ^ (n + 1) := by exact_mod_cast hm₂
  have hinv : (clopensOrderIso PiNat.odometer ^ (-(k : ℤ))) (odometerCylinder (w₁ ++ u)) =
      odometerCylinder (List.replicate (n + 1) false ++ u) := by
    rw [← clopensOrderIso_odometer_zpow_zeros_append n w₁ u hw₁]
    change (clopensOrderIso PiNat.odometer ^ (-(k : ℤ)) *
      clopensOrderIso PiNat.odometer ^ (k : ℤ)) _ = _
    rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
  refine ⟨j, by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show j = (m₂ : ℤ) + -(k : ℤ) from sub_eq_add_neg _ _, zpow_add]
  change (clopensOrderIso PiNat.odometer ^ (m₂ : ℤ))
    ((clopensOrderIso PiNat.odometer ^ (-(k : ℤ))) (odometerCylinder (w₁ ++ u))) = _
  rw [hinv, clopensOrderIso_odometer_zpow_zeros_append n w₂ u hw₂]

/-- Every vertex at level `m + 1 + 2 * (2 ^ (m + 1) - 1)` is reachable to any vertex `Z` at level
`m + 1` in the odometer $h$-diagram (L1887–1889). -/
theorem reachable_odometer_level {m : ℕ}
    {Z : TopologicalSpace.Clopens (ℕ → Bool)} (hZ : Z ∈ (odometerPartition (m + 1)).parts)
    (v' : HDiagramVertex PiNat.odometer odometerPartition)
    (hv' : v'.level = m + 1 + 2 * (2 ^ (m + 1) - 1)) :
    Quiver.Reachable v' ⟨m + 1, Z, hZ⟩ := by
  let i : ℕ := 2 ^ (m + 1) - 1
  obtain ⟨δ, hδ, rfl⟩ := mem_parts_odometerPartition_iff.mp hZ
  have hv'_mem : v'.part ∈ (odometerPartition (m + 1 + 2 * i)).parts := hv' ▸ v'.part_mem
  obtain ⟨ε, hε, hv'part⟩ := mem_parts_odometerPartition_iff.mp hv'_mem
  obtain ⟨_, -, hwin⟩ := odometer_prefixWindow_orbit δ (ε.drop (m + 1)) hδ
  obtain ⟨j, -, -, hj_abs, hpow⟩ := hwin (ε.take (m + 1)) (by simp [hε])
  have hsub : (v'.part : Set (ℕ → Bool)) ⊆
      (PiNat.odometer ^ j) '' (odometerCylinder δ : Set _) := by
    have hpow_le : v'.part ≤ (clopensOrderIso PiNat.odometer ^ j) (odometerCylinder δ) := by
      rw [hv'part, ← List.take_append_drop (m + 1) ε, ← hpow]
      exact (clopensOrderIso PiNat.odometer ^ j).monotone (odometerCylinder_le_iff.mpr (by simp))
    have hcoe := SetLike.coe_subset_coe.mpr hpow_le
    rwa [← clopensOrderIso_zpow, coe_clopensOrderIso] at hcoe
  have hj_cast : |j| ≤ (i : ℤ) := by
    simpa [i, Int.natCast_sub (Nat.one_le_pow (m + 1) 2 (by omega))] using hj_abs
  have hv'_eq : v' = ⟨m + 1 + 2 * i, v'.part, hv'_mem⟩ := HDiagramVertex.ext hv' rfl
  rw [hv'_eq]
  exact (reachable_iff_exists_zpow_subset odometerPartition_step_le odometerPartition_le_wedge_map
    hv'_mem hZ).mpr ⟨j, hj_cast, hsub⟩

/-- Every infinite blue path in the odometer $h$-diagram satisfies property `(EM)` (L1889). -/
theorem hasPropertyEM_odometer
    (γ : InfPath (HDiagramVertex PiNat.odometer odometerPartition))
    (hγ : IsBlueInfPath γ) : HasPropertyEM γ := by
  rw [hasPropertyEM_iff]; refine ⟨hγ, fun s ↦ ?_⟩
  cases hl : (γ.edge s).right.level with
  | zero =>
    refine ⟨0, fun v' hv' ↦ ?_⟩
    have hv'eq : v' = (γ.edge s).right := HDiagramVertex.ext (hv'.trans hl.symm) <| by
      have h1 : v'.part ∈ (odometerPartition 0).parts := hv' ▸ v'.part_mem
      have h2 : (γ.edge s).right.part ∈ (odometerPartition 0).parts :=
        hl ▸ (γ.edge s).right.part_mem
      simp only [mem_parts_odometerPartition_zero] at h1 h2; exact h1.trans h2.symm
    exact hv'eq ▸ Quiver.Reachable.refl _
  | succ m =>
    refine ⟨m + 1 + 2 * (2 ^ (m + 1) - 1), fun v' hv' ↦ ?_⟩
    have hmem : (γ.edge s).right.part ∈ (odometerPartition (m + 1)).parts :=
      hl ▸ (γ.edge s).right.part_mem
    have hreq : (γ.edge s).right = ⟨m + 1, (γ.edge s).right.part, hmem⟩ :=
      HDiagramVertex.ext hl rfl
    rw [hreq]; exact reachable_odometer_level hmem v' hv'

/-- **Example 4.11 (L1881–1890)**: the odometer `(ℕ → Bool, PiNat.odometer)` on the Cantor space
is a minimal dynamical system, proved via `isMinimalSystem_iff_forall_hasPropertyEM`. -/
theorem isMinimalSystem_odometer : IsMinimalSystem PiNat.odometer := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  exact (isMinimalSystem_iff_forall_hasPropertyEM isHRefinedPartitionSeq_odometer).mpr
    hasPropertyEM_odometer

/-- As a minimal dynamical system, `(ℕ → Bool, PiNat.odometer)` is essentially minimal. -/
theorem isEssentiallyMinimal_odometer : IsEssentiallyMinimal PiNat.odometer :=
  isMinimalSystem_odometer.isEssentiallyMinimal

end OdometerMinimality

end Papers.arxiv_2603_14540
