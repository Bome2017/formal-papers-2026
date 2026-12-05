module

public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2607_23113.PeriodicExamples

import PaperLib.Topology.Baire.Pettis
import Papers.arxiv_2607_23113.BanachZeroOne
import Papers.arxiv_2607_23113.ShiftedIntersections

/-!
# Equal-Weight Linear Relations Modulo Meager Sets on the Real Line

Multi-set linear relations modulo meager sets with equal weights on $\mathbb{R}$, isolated-boundary
characterizations, topological boundary counterexamples, and local sharpness examples for Marek
Balcerzak and Paolo Leonetti, *Linear relations modulo meager sets* (`arXiv:2607.23113`,
`main8.tex`, Sections 2.2 and 4), formalized in Lean with standard
axioms.

Given $k \ge 2$ subsets $A_1, \dots, A_k \subseteq \mathbb{R}$ none of which is meager or comeager:
1. Assuming only the Baire property (`BaireMeasurableSet (A i)`), we prove the four-way equivalence
   among: (E1) existence of $h \in \{1, \dots, k - 1\}$ such that $\{\bigcap_{i \in I} A_i : |I| =
   h\}$ is a partition of $\mathbb{R}$ modulo meager sets; (E2) existence of $h \in \{1, \dots,
   k - 1\}$ with $\sum_{i=1}^k \mathbf{1}_{A_i} =_b h$; (E3) $\mathcal{D}(A_1,\dots,A_k) = \Delta_k
   + (\{0\} \times \mathcal{D}(A_2,\dots,A_k))$; and (E5) $\Delta_k \subseteq
   \mathcal{D}(A_1,\dots,A_k)$.
2. Whenever each $A_i$ agrees modulo meager sets with some $B_i \subseteq \mathbb{R}$ whose boundary
   points are isolated (`derivedSet (frontier B_i) = ∅`, which automatically implies
   `BaireMeasurableSet (A i)`), we extend this to a six-way equivalence with (E4) existence of
   arbitrarily small coordinatewise-nonzero shifts in $\mathcal{D}(A_1,\dots,A_k)$ and (E6)
   existence of an injective sequence $x_n \to 0$ in $\mathcal{D}(A_1,\dots,A_k)$ with $x_{n,i}
   \neq 0$, deduce the local vanishing-coordinate dichotomy and the $k = 3$ partition dichotomy, and
   instantiate them on `example3BFamily` and `example3AFamily`.
3. We verify that the complement $C^c$ of the ternary Cantor set satisfies $\partial(C^c) =
   (\partial(C^c))' = C \neq \emptyset$ while $C^c =_b \mathbb{R}$ has empty boundary, whereas the
   dyadic oscillating open set $A_\star$ satisfies $\{0, 1\} \subseteq (\partial B)'$ for *every*
   $B \subseteq \mathbb{R}$ with $A_\star =_b B$.
4. We formalize `zeroCoordAccumulationFamily` $((-\infty, 0), [0, \infty), (0, 1) + 2\mathbb{Z})$,
   where $(0, 0, 0) \in \mathcal{D}(A_1, A_2, A_3)'$ while $\sum_i \mathbf{1}_{A_i}$ is not constant
   modulo meager sets, and `fourHalfLinesFamily` $((-\infty, 0), [0, \infty), (-\infty, 1),
   [1, \infty))$, where $\mathcal{D}(A_1,\dots,A_4) \cap U \neq \Delta_4 \cap U$ for every
   neighborhood $U$ of $0$.

## Main declarations

- **General four-way equal-weight equivalence without boundary assumptions**:
  - `TopologicalSpace.meagreRelSet_general_four_tfae`: four-way equivalence `(E1) ↔ (E2) ↔ (E3) ↔
    (E5)` for $k \ge 2$ Baire-measurable sets $A_1, \dots, A_k \subseteq \mathbb{R}$ neither meager
    nor comeager.
- **Isolated-boundary six-way equivalences, local dichotomy, and $k = 3$ specialization**:
  - `TopologicalSpace.baireMeasurableSet_of_derivedSet_frontier_eq_empty`,
    `TopologicalSpace.meagreRelSet_exists_isolated_frontier_tfae`,
    `TopologicalSpace.meagreRelSet_isolated_frontier_tfae`,
    `TopologicalSpace.not_isModMeagrePartition_and_pairwiseInter`,
    `TopologicalSpace.meagreRelSet_three_sets_isolated_frontier_iff`,
    `TopologicalSpace.example3BFamily_three_sets_witness`,
    `TopologicalSpace.principalDiag_subset_meagreRelSet_or_exists_nhds_exists_coord_eq_zero`.
- **Cantor-complement representative and dyadic oscillating set $A_\star$**:
  - `TopologicalSpace.cantorSet_compl_isolated_frontier_rep`.
  - `TopologicalSpace.dyadicOscillatingSet`, `TopologicalSpace.dyadicOscillatingSet_def`,
    `TopologicalSpace.mem_dyadicOscillatingSet_iff`,
    `TopologicalSpace.isOpen_dyadicOscillatingSet`,
    `TopologicalSpace.baireMeasurableSet_dyadicOscillatingSet`,
    `TopologicalSpace.not_isMeagre_dyadicOscillatingSet`,
    `TopologicalSpace.dyadicOscillatingSet_notMem_residual`,
    `TopologicalSpace.zero_one_subset_derivedSet_frontier_of_residualEq_dyadicOscillatingSet`,
    `TopologicalSpace.not_exists_residualEq_dyadicOscillatingSet_and_derivedSet_frontier_eq_empty`.
- **Sharpness counterexamples for zero-coordinate accumulation and local diagonal equality**:
  - `TopologicalSpace.evenUnitIntervals`, `TopologicalSpace.evenUnitIntervals_def`,
    `TopologicalSpace.mem_evenUnitIntervals_iff`,
    `TopologicalSpace.zeroCoordAccumulationFamily`,
    `TopologicalSpace.zeroCoordAccumulationFamily_def`,
    `TopologicalSpace.zeroCoordAccumulationFamily_zero`,
    `TopologicalSpace.zeroCoordAccumulationFamily_one`,
    `TopologicalSpace.zeroCoordAccumulationFamily_two`,
    `TopologicalSpace.zeroCoordAccumulationFamily_sharpness`.
  - `TopologicalSpace.fourHalfLinesFamily`, `TopologicalSpace.fourHalfLinesFamily_def`,
    `TopologicalSpace.fourHalfLinesFamily_zero`, `TopologicalSpace.fourHalfLinesFamily_one`,
    `TopologicalSpace.fourHalfLinesFamily_two`, `TopologicalSpace.fourHalfLinesFamily_three`,
    `TopologicalSpace.fourHalfLinesFamily_sharpness`.

## Source correspondence

Coverage of `main8.tex`:
- Proposition 2.13 (`\label{prop:equivalentE1E5}`, `lines 482–484, 1445–1480, 1629–1682`):
  `TopologicalSpace.meagreRelSet_general_four_tfae`.
- Theorem 2.11 (`\label{thm:generalcase}`, `lines 399–442, 1547–1624`) and $k = 3$ discussion
  (`line 444`, referencing Example 2.10 `\label{example:3B}`):
  `TopologicalSpace.baireMeasurableSet_of_derivedSet_frontier_eq_empty`,
  `TopologicalSpace.meagreRelSet_isolated_frontier_tfae`,
  `TopologicalSpace.not_isModMeagrePartition_and_pairwiseInter`,
  `TopologicalSpace.meagreRelSet_three_sets_isolated_frontier_iff`,
  `TopologicalSpace.example3BFamily_three_sets_witness`,
  `TopologicalSpace.principalDiag_subset_meagreRelSet_or_exists_nhds_exists_coord_eq_zero`.
  (Because `derivedSet (frontier B) = ∅` automatically implies `BaireMeasurableSet B` on
  $\mathbb{R}$, the isolated-boundary theorems omit the redundant explicit `BaireMeasurableSet`
  binder.)
- Remark 2.12 (`\label{rmk:nonemptyaccboundary}`, `\eqref{eq:Astar}`, `lines 446–463`):
  `TopologicalSpace.meagreRelSet_exists_isolated_frontier_tfae`,
  `TopologicalSpace.cantorSet_compl_isolated_frontier_rep`,
  `TopologicalSpace.dyadicOscillatingSet`, `TopologicalSpace.dyadicOscillatingSet_def`,
  `TopologicalSpace.mem_dyadicOscillatingSet_iff`,
  `TopologicalSpace.isOpen_dyadicOscillatingSet`,
  `TopologicalSpace.baireMeasurableSet_dyadicOscillatingSet`,
  `TopologicalSpace.not_isMeagre_dyadicOscillatingSet`,
  `TopologicalSpace.dyadicOscillatingSet_notMem_residual`,
  `TopologicalSpace.zero_one_subset_derivedSet_frontier_of_residualEq_dyadicOscillatingSet`,
  `TopologicalSpace.not_exists_residualEq_dyadicOscillatingSet_and_derivedSet_frontier_eq_empty`.
- Sharpness of coordinatewise nonvanishing (`lines 466–479`):
  `TopologicalSpace.evenUnitIntervals`, `TopologicalSpace.evenUnitIntervals_def`,
  `TopologicalSpace.mem_evenUnitIntervals_iff`,
  `TopologicalSpace.zeroCoordAccumulationFamily`,
  `TopologicalSpace.zeroCoordAccumulationFamily_def`,
  `TopologicalSpace.zeroCoordAccumulationFamily_zero`,
  `TopologicalSpace.zeroCoordAccumulationFamily_one`,
  `TopologicalSpace.zeroCoordAccumulationFamily_two`,
  `TopologicalSpace.zeroCoordAccumulationFamily_sharpness`.
- Sharpness of $\mathcal{D}(A) = \Delta_k + (\{0\} \times \mathcal{D}(A_2,\dots,A_k))$ near the
  origin (`lines 486–501`):
  `TopologicalSpace.fourHalfLinesFamily`, `TopologicalSpace.fourHalfLinesFamily_def`,
  `TopologicalSpace.fourHalfLinesFamily_zero`, `TopologicalSpace.fourHalfLinesFamily_one`,
  `TopologicalSpace.fourHalfLinesFamily_two`, `TopologicalSpace.fourHalfLinesFamily_three`,
  `TopologicalSpace.fourHalfLinesFamily_sharpness`.
-/

public section

open Filter Function Set
open scoped Pointwise Topology symmDiff

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### 1. General four-way equal-weight equivalence without boundary assumptions -/

section IndicatorCardAndLevelHelpers

private lemma sum_indicator_one_eq_card_filter {X : Type*} {k : ℕ} (A : Fin k → Set X) (z : X)
    [DecidablePred fun i : Fin k ↦ z ∈ A i] :
    ∑ i : Fin k, (A i).indicator (1 : X → ℝ) z =
      ((Finset.univ.filter fun i : Fin k ↦ z ∈ A i).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hz : z ∈ A i <;> simp [hz]

private lemma not_isMeagre_univ_real : ¬ IsMeagre (Set.univ : Set ℝ) :=
  not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

private lemma isMeagre_congr_residualEq_real {s t : Set ℝ} (h : s =ᵇ t) :
    IsMeagre s ↔ IsMeagre t :=
  ⟨fun hs ↦ Filter.eventuallyEqSet_empty.mp (h.symm.trans (Filter.eventuallyEqSet_empty.mpr hs)),
    fun ht ↦ Filter.eventuallyEqSet_empty.mp (h.trans (Filter.eventuallyEqSet_empty.mpr ht))⟩

private lemma mem_residual_congr_residualEq_real {s t : Set ℝ} (h : s =ᵇ t) :
    s ∈ residual ℝ ↔ t ∈ residual ℝ :=
  ⟨fun hs ↦ Filter.eventuallyEqSet_univ.mp (h.symm.trans (Filter.eventuallyEqSet_univ.mpr hs)),
    fun ht ↦ Filter.eventuallyEqSet_univ.mp (h.trans (Filter.eventuallyEqSet_univ.mpr ht))⟩

private lemma exists_level_mem_residual_and_bounds {k : ℕ} (hk : 2 ≤ k) {A : Fin k → Set ℝ}
    (hnotM : ∀ i, ¬ IsMeagre (A i))
    (hnotR : ∀ i, A i ∉ residual ℝ)
    (h01 : ∀ m ∈ Finset.range (k + 1),
      IsMeagre {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (m : ℝ)} ∨
        {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (m : ℝ)} ∈ residual ℝ) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
      (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)) := by
  classical
  let E : ℕ → Set ℝ := fun m ↦ {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (m : ℝ)}
  have hcov : (⋃ m : Fin (k + 1), E m.1) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let m := (Finset.univ.filter fun i : Fin k ↦ z ∈ A i).card
    have hm : m < k + 1 := Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
    exact ⟨⟨m, hm⟩, sum_indicator_one_eq_card_filter A z⟩
  have hex_notM : ∃ h : Fin (k + 1), ¬ IsMeagre (E h.1) := by
    by_contra h_all
    push Not at h_all
    exact not_isMeagre_univ_real (hcov ▸ isMeagre_iUnion h_all)
  rcases hex_notM with ⟨⟨h, hh_lt⟩, hnot_meagre_Eh⟩
  have hEh_res : E h ∈ residual ℝ :=
    (h01 h (Finset.mem_range.mpr hh_lt)).resolve_left hnot_meagre_Eh
  let i₀ : Fin k := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hk⟩
  have hh_ne_zero : h ≠ 0 := by
    rintro rfl
    apply hnotM i₀
    have hE0_compl : IsMeagre (E 0)ᶜ := by rwa [IsMeagre, compl_compl]
    refine hE0_compl.mono fun z hz ↦ ?_
    change ¬ (∑ i, (A i).indicator (1 : ℝ → ℝ) z = ((0 : ℕ) : ℝ))
    rw [sum_indicator_one_eq_card_filter, Nat.cast_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun hall ↦ hall (Finset.mem_univ i₀) hz
  have hh_ne_k : h ≠ k := by
    intro hhk
    rw [hhk] at hEh_res
    apply hnotR i₀
    refine Filter.mem_of_superset hEh_res fun z hz ↦ ?_
    change ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (k : ℝ) at hz
    rw [sum_indicator_one_eq_card_filter] at hz
    have hcard : (Finset.univ.filter fun i : Fin k ↦ z ∈ A i).card = k := Nat.cast_injective hz
    have heq_univ : (Finset.univ.filter fun i : Fin k ↦ z ∈ A i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ z ∈ A i) := by
      rw [heq_univ]
      exact Finset.mem_univ i₀
    exact (Finset.mem_filter.mp hmem).2
  exact ⟨h, by omega, by omega, hEh_res⟩

private lemma sum_indicator_residualEq_of_isModMeagrePartition {k h : ℕ} (hh1 : 1 ≤ h)
    {A : Fin k → Set ℝ}
    (hpart : IsModMeagrePartition (fun I : {I : Finset (Fin k) // I.card = h} ↦ ⋂ i ∈ I.1, A i)) :
    (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)) := by
  classical
  rcases isModMeagrePartition_iff.mp hpart with ⟨hcov, hdisj⟩
  have hno_pair : ∀ᶠ z in residual ℝ,
      ∀ I J : {I : Finset (Fin k) // I.card = h}, I ≠ J →
        ¬ (z ∈ (⋂ i ∈ I.1, A i) ∧ z ∈ (⋂ j ∈ J.1, A j)) := by
    rw [eventually_all]
    intro I
    rw [eventually_all]
    intro J
    by_cases hIJ : I = J
    · exact Eventually.of_forall fun _ hne ↦ (hne hIJ).elim
    · filter_upwards [hdisj hIJ] with z hz _
      exact hz
  filter_upwards [hcov, hno_pair] with z hz_cov hz_disj
  rcases Set.mem_iUnion.mp hz_cov with ⟨I₀, hzI₀⟩
  have hI₀_mem : ∀ i ∈ I₀.1, z ∈ A i := fun i hi ↦ Set.mem_iInter₂.mp hzI₀ i hi
  have hI₀_only : ∀ m : Fin k, z ∈ A m → m ∈ I₀.1 := by
    intro m hzm
    by_contra hm_not
    rcases Finset.card_pos.mp (I₀.2.symm ▸ hh1) with ⟨i₀, hi₀⟩
    let J₁ : Finset (Fin k) := insert m (I₀.1.erase i₀)
    have hm_erase : m ∉ I₀.1.erase i₀ := fun hmem ↦ hm_not (Finset.mem_of_mem_erase hmem)
    have hJ₁_card : J₁.card = h := by
      rw [Finset.card_insert_of_notMem hm_erase, Finset.card_erase_of_mem hi₀, I₀.2]
      omega
    let J : {I : Finset (Fin k) // I.card = h} := ⟨J₁, hJ₁_card⟩
    have hIJ_ne : I₀ ≠ J := fun heq ↦
      hm_not (congrArg Subtype.val heq ▸ Finset.mem_insert_self m _)
    have hzJ : z ∈ ⋂ j ∈ J.1, A j := Set.mem_iInter₂.mpr fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj_er
      · exact hzm
      · exact hI₀_mem j (Finset.mem_of_mem_erase hj_er)
    exact hz_disj I₀ J hIJ_ne ⟨hzI₀, hzJ⟩
  have hfilter_eq : (Finset.univ.filter fun i : Fin k ↦ z ∈ A i) = I₀.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hI₀_only i, hI₀_mem i⟩
  rw [sum_indicator_one_eq_card_filter, hfilter_eq, I₀.2]

private lemma isModMeagrePartition_of_sum_indicator_residualEq {k h : ℕ} {A : Fin k → Set ℝ}
    (hsum : (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ))) :
    IsModMeagrePartition (fun I : {I : Finset (Fin k) // I.card = h} ↦ ⋂ i ∈ I.1, A i) := by
  classical
  let E : Set ℝ := {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (h : ℝ)}
  have hE_res : E ∈ residual ℝ := hsum
  have hE_compl : IsMeagre Eᶜ := by rwa [IsMeagre, compl_compl]
  rw [isModMeagrePartition_iff]
  refine ⟨?_, fun I J hIJ ↦ ?_⟩
  · refine Filter.mem_of_superset hE_res fun z hzE ↦ ?_
    change ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (h : ℝ) at hzE
    rw [sum_indicator_one_eq_card_filter] at hzE
    have hcard : (Finset.univ.filter fun i : Fin k ↦ z ∈ A i).card = h := Nat.cast_injective hzE
    exact Set.mem_iUnion.mpr ⟨⟨Finset.univ.filter fun i : Fin k ↦ z ∈ A i, hcard⟩,
      Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  · refine hE_compl.mono ?_
    rintro z ⟨hzI, hzJ⟩ hzE
    apply hIJ
    change ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (h : ℝ) at hzE
    rw [sum_indicator_one_eq_card_filter] at hzE
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ z ∈ A i
    have hS_card : S.card = h := Nat.cast_injective hzE
    have hIS : I.1 ⊆ S := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_iInter₂.mp hzI i hi⟩
    have hJS : J.1 ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, Set.mem_iInter₂.mp hzJ j hj⟩
    exact Subtype.ext ((Finset.eq_of_subset_of_card_le hIS (by rw [hS_card, I.2])).trans
      (Finset.eq_of_subset_of_card_le hJS (by rw [hS_card, J.2])).symm)

private lemma sum_fin_split_zero_tail {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, f i = f ⟨0, hk⟩ + ∑ j : Fin (k - 1), f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Fin.sum_univ_succ f

private lemma meagreRelSet_eq_principalDiag_add_tail_of_sum_residualEq {k h : ℕ} (hk : 1 ≤ k)
    {A : Fin k → Set ℝ}
    (hsum : (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ))) :
    meagreRelSet A = principalDiag ℝ k + prependZero k '' meagreRelSet (tailFamily A) := by
  ext x
  rw [mem_meagreRelSet_iff, mem_principalDiag_add_image_prependZero_iff hk, mem_meagreRelSet_iff]
  let x₀ : ℝ := x ⟨0, hk⟩
  have hshift_x₀ : (fun z ↦ ∑ i, (A i + {x₀}).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)) := by
    filter_upwards [residualEq_comp_sub_right hsum x₀] with z hz
    rw [show ∑ i, (A i + {x₀}).indicator (1 : ℝ → ℝ) z =
        ∑ i, (A i).indicator (1 : ℝ → ℝ) (z - x₀) from
      Finset.sum_congr rfl fun i _ ↦ add_singleton_indicator_one_apply (A i) x₀ z]
    exact hz
  have hbase_eq : (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ
      (fun z ↦ ∑ i, (A i + {x₀}).indicator (1 : ℝ → ℝ) z) :=
    hsum.trans hshift_x₀.symm
  have hstep1 :
      ((fun z ↦ ∑ i, (A i + {x i}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z)) ↔
      ((fun z ↦ ∑ i, (A i + {x i}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ ∑ i, (A i + {x₀}).indicator (1 : ℝ → ℝ) z)) :=
    ⟨fun h1 ↦ h1.trans hbase_eq, fun h2 ↦ h2.trans hbase_eq.symm⟩
  have hstep2 :
      ((fun z ↦ ∑ i, (A i + {x i}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ ∑ i, (A i + {x₀}).indicator (1 : ℝ → ℝ) z)) ↔
      ((fun z ↦ ∑ j : Fin (k - 1), (tailFamily A j + {tailFamily x j}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ ∑ j : Fin (k - 1), (tailFamily A j + {x₀}).indicator (1 : ℝ → ℝ) z)) := by
    rw [Filter.EventuallyEq, Filter.EventuallyEq]
    refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
    rw [sum_fin_split_zero_tail hk (fun i ↦ (A i + {x i}).indicator (1 : ℝ → ℝ) z),
      sum_fin_split_zero_tail hk (fun i ↦ (A i + {x₀}).indicator (1 : ℝ → ℝ) z)]
    dsimp only [x₀]
    simp only [tailFamily_apply, add_right_inj]
  have hstep3 :
      ((fun z ↦ ∑ j : Fin (k - 1), (tailFamily A j + {tailFamily x j}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ ∑ j : Fin (k - 1), (tailFamily A j + {x₀}).indicator (1 : ℝ → ℝ) z)) ↔
      ((fun z ↦ ∑ j : Fin (k - 1),
          (tailFamily A j + {tailFamily x j - x₀}).indicator (1 : ℝ → ℝ) z) =ᵇ
        (fun z ↦ ∑ j : Fin (k - 1), (tailFamily A j).indicator (1 : ℝ → ℝ) z)) := by
    rw [← residualEq_comp_sub_right_iff (-x₀), Filter.EventuallyEq, Filter.EventuallyEq]
    refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
    have hL : ∑ j : Fin (k - 1),
        (tailFamily A j + {tailFamily x j}).indicator (1 : ℝ → ℝ) (z - -x₀) =
        ∑ j : Fin (k - 1),
          (tailFamily A j + {tailFamily x j - x₀}).indicator (1 : ℝ → ℝ) z :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [add_singleton_indicator_one_apply, add_singleton_indicator_one_apply]
        ring_nf
    have hR : ∑ j : Fin (k - 1), (tailFamily A j + {x₀}).indicator (1 : ℝ → ℝ) (z - -x₀) =
        ∑ j : Fin (k - 1), (tailFamily A j).indicator (1 : ℝ → ℝ) z :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [add_singleton_indicator_one_apply]
        ring_nf
    rw [hL, hR]
  exact hstep1.trans (hstep2.trans hstep3)

private lemma baireMeasurableSet_levelSet {k : ℕ} {A : Fin k → Set ℝ}
    (hBaire : ∀ i, BaireMeasurableSet (A i)) (m : ℕ) :
    BaireMeasurableSet {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (m : ℝ)} := by
  classical
  let ℐ : Finset (Finset (Fin k)) := Finset.univ.filter fun S : Finset (Fin k) ↦ S.card = m
  have heq : {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (m : ℝ)} =
      ⋃ S ∈ ℐ, ((⋂ i ∈ S, A i) ∩ (⋂ i ∈ Sᶜ, (A i)ᶜ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, sum_indicator_one_eq_card_filter, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    refine ⟨fun hcard ↦ ?_, ?_⟩
    · let S := Finset.univ.filter fun i : Fin k ↦ z ∈ A i
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.cast_injective hcard⟩,
        fun i hi ↦ (Finset.mem_filter.mp hi).2,
        fun i hi hzA ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzA⟩)⟩
    · rintro ⟨S, hSℐ, hz_in, hz_out⟩
      have hfilter : (Finset.univ.filter fun i : Fin k ↦ z ∈ A i) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hzA ↦ by_contra fun hiS ↦ hz_out i hiS hzA, hz_in i⟩
      rw [hfilter, (Finset.mem_filter.mp hSℐ).2]
  rw [heq]
  refine BaireMeasurableSet.biUnion (Finset.countable_toSet _) fun S _ ↦ ?_
  exact (BaireMeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ hBaire i).inter
    (BaireMeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ (hBaire i).compl)

/-- Given $k \ge 2$ and Baire-measurable subsets $A_1, \dots, A_k \subseteq \mathbb{R}$ such that
each $A_i$ is neither meager nor comeager in $\mathbb{R}$, the following four statements are
equivalent:
1. There exists $h \in \{1, \dots, k - 1\}$ such that the family of $h$-fold intersections
   $\{\bigcap_{i \in I} A_i : I \subseteq \{1, \dots, k\},\, |I| = h\}$ is a partition of
   $\mathbb{R}$ modulo meager sets;
2. There exists $h \in \{1, \dots, k - 1\}$ such that
   $\sum_{i=1}^k \mathbf{1}_{A_i} =_b h$ modulo meager sets;
3. $\mathcal{D}(A_1, \dots, A_k) = \Delta_k + (\{0\} \times \mathcal{D}(A_2, \dots, A_k))$;
4. $\Delta_k \subseteq \mathcal{D}(A_1, \dots, A_k)$. -/
theorem meagreRelSet_general_four_tfae
    {k : ℕ} (hk : 2 ≤ k) {A : Fin k → Set ℝ}
    (hBaire : ∀ i, BaireMeasurableSet (A i))
    (hnotM : ∀ i, ¬ IsMeagre (A i))
    (hnotR : ∀ i, A i ∉ residual ℝ) :
    List.TFAE
      [ ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
          IsModMeagrePartition (fun I : {I : Finset (Fin k) // I.card = h} ↦ ⋂ i ∈ I.1, A i),
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
          (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)),
        meagreRelSet A = principalDiag ℝ k + prependZero k '' meagreRelSet (tailFamily A),
        principalDiag ℝ k ⊆ meagreRelSet A ] := by
  tfae_have 1 → 2 := by
    rintro ⟨h, hh1, hhk, hpart⟩
    exact ⟨h, hh1, hhk, sum_indicator_residualEq_of_isModMeagrePartition hh1 hpart⟩
  tfae_have 2 → 1 := by
    rintro ⟨h, hh1, hhk, hsum⟩
    exact ⟨h, hh1, hhk, isModMeagrePartition_of_sum_indicator_residualEq hsum⟩
  tfae_have 2 → 3 := by
    rintro ⟨h, -, -, hsum⟩
    exact meagreRelSet_eq_principalDiag_add_tail_of_sum_residualEq (by omega) hsum
  tfae_have 3 → 4 := by
    intro h3 v hv
    rw [h3]
    exact ⟨v, hv, 0, ⟨0, zero_mem_meagreRelSet (tailFamily A), prependZero_zero k⟩, add_zero v⟩
  tfae_have 4 → 2 := by
    intro h4
    refine exists_level_mem_residual_and_bounds hk hnotM hnotR fun m _ ↦ ?_
    let Em : Set ℝ := {z : ℝ | ∑ i, (A i).indicator (1 : ℝ → ℝ) z = (m : ℝ)}
    have hEm_baire : BaireMeasurableSet Em := baireMeasurableSet_levelSet hBaire m
    have hEm_stab : meagreStabilizer Em = Set.univ := by
      ext y
      simp only [mem_meagreStabilizer_iff, Set.mem_univ, iff_true]
      have hy_rel : (fun _ : Fin k ↦ y) ∈ meagreRelSet A := h4 (const_mem_principalDiag y)
      rw [mem_meagreRelSet_iff] at hy_rel
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hy_rel] with z hz
      have hrew : ∑ i, (A i).indicator (1 : ℝ → ℝ) (z - y) =
          ∑ i, (A i + {y}).indicator (1 : ℝ → ℝ) z :=
        Finset.sum_congr rfl fun i _ ↦ (add_singleton_indicator_one_apply (A i) y z).symm
      simp only [mem_add_singleton_iff, Em, Set.mem_ofPred_eq, hrew, hz]
    exact ((meagreStabilizer_real_tfae hEm_baire).out 2 1).mp hEm_stab
  tfae_finish

end IndicatorCardAndLevelHelpers

/-! ### 2. Isolated-boundary six-way equivalences, local dichotomy, and $k = 3$ specialization -/

section IsolatedFrontierEquivalences

private lemma isMeagre_frontier_of_derivedSet_eq_empty_real {B : Set ℝ}
    (hB : derivedSet (frontier B) = ∅) : IsMeagre (frontier B) := by
  refine IsNowhereDense.isMeagre ?_
  rw [isClosed_frontier.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hy_acc : y ∈ derivedSet (frontier B) := by
    rw [mem_derivedSet, accPt_iff_nhds]
    intro W hW
    obtain ⟨δ, hδ, hWball⟩ := Metric.mem_nhds_iff.mp hW
    let t := min (r / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ)
    refine ⟨y + t, ⟨hWball ?_, interior_subset (hball ?_)⟩, by linarith⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
  rw [hB] at hy_acc
  exact hy_acc

/-- Any subset $B \subseteq \mathbb{R}$ whose boundary has empty derived set
(`derivedSet (frontier B) = ∅`) automatically has the Baire property (`BaireMeasurableSet B`). -/
theorem baireMeasurableSet_of_derivedSet_frontier_eq_empty {B : Set ℝ}
    (hB : derivedSet (frontier B) = ∅) : BaireMeasurableSet B := by
  have hfr : IsMeagre (frontier B) := isMeagre_frontier_of_derivedSet_eq_empty_real hB
  have hsub : (interior B) ∆ B ⊆ frontier B := by
    rintro z (⟨hz_int, hz_notB⟩ | ⟨hzB, hz_not_int⟩)
    · exact (hz_notB (interior_subset hz_int)).elim
    · exact ⟨subset_closure hzB, hz_not_int⟩
  have heq : interior B =ᵇ B := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hfr.mono hsub] with z hz
    by_contra hiff
    apply hz
    rw [Set.mem_symmDiff]
    tauto
  exact isOpen_interior.baireMeasurableSet.congr heq

private lemma iUnion_biInter_polar_eq_levelSet {k q : ℕ} (S : Fin k → Set ℝ)
    {ℐ : Finset (Finset (Fin k))} (j : ℕ)
    (hℐ : ∀ T, T ∈ ℐ ↔ T.card = j)
    (eQ : Fin q ≃ {T : Finset (Fin k) // T ∈ ℐ})
    (eP : Fin q × Fin k ≃ Fin (q * k)) :
    (⋃ t : Fin q, ⋂ r ∈ Finset.univ.image (fun i : Fin k ↦ eP (t, i)),
        (if (eP.symm r).2 ∈ (eQ (eP.symm r).1).1 then S (eP.symm r).2
          else (S (eP.symm r).2)ᶜ)) =
      {z : ℝ | ∑ i, (S i).indicator (1 : ℝ → ℝ) z = (j : ℝ)} := by
  classical
  ext z
  simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq, sum_indicator_one_eq_card_filter]
  refine ⟨?_, fun hcard ↦ ?_⟩
  · rintro ⟨t, ht⟩
    have hfilter : (Finset.univ.filter fun i : Fin k ↦ z ∈ S i) = (eQ t).1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hti := ht (eP (t, i)) ⟨i, rfl⟩
      rw [Equiv.symm_apply_apply] at hti
      by_cases hi : i ∈ (eQ t).1
      · simp only [hi, ↓reduceIte] at hti
        exact ⟨fun _ ↦ hi, fun _ ↦ hti⟩
      · simp only [hi, ↓reduceIte, Set.mem_compl_iff] at hti
        exact ⟨fun hzS ↦ (hti hzS).elim, fun hi' ↦ (hi hi').elim⟩
    rw [hfilter, (hℐ (eQ t).1).mp (eQ t).2]
  · let F : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ z ∈ S i
    have hFℐ : F ∈ ℐ := (hℐ F).mpr (Nat.cast_injective hcard)
    refine ⟨eQ.symm ⟨F, hFℐ⟩, ?_⟩
    rintro r ⟨i, rfl⟩
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    by_cases hi : i ∈ F
    · simp only [show i ∈ (⟨F, hFℐ⟩ : {T // T ∈ ℐ}).1 from hi, ↓reduceIte]
      exact (Finset.mem_filter.mp hi).2
    · simp only [show i ∉ (⟨F, hFℐ⟩ : {T // T ∈ ℐ}).1 from hi, ↓reduceIte, Set.mem_compl_iff]
      exact fun hzS ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzS⟩)

private lemma isMeagre_or_mem_residual_levelSet_of_isolated_frontier
    {k : ℕ} {B : Fin k → Set ℝ}
    (hB_iso : ∀ i, derivedSet (frontier (B i)) = ∅)
    {x : ℕ → Fin k → ℝ}
    (hx_mem : ∀ n, x n ∈ meagreRelSet B)
    (hx_ne : ∀ n i, x n i ≠ 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0))
    (j : ℕ) :
    IsMeagre {z : ℝ | ∑ i, (B i).indicator (1 : ℝ → ℝ) z = (j : ℝ)} ∨
      {z : ℝ | ∑ i, (B i).indicator (1 : ℝ → ℝ) z = (j : ℝ)} ∈ residual ℝ := by
  classical
  let ℐ : Finset (Finset (Fin k)) := Finset.univ.filter fun S : Finset (Fin k) ↦ S.card = j
  have hℐ : ∀ T, T ∈ ℐ ↔ T.card = j := fun T ↦ by simp [ℐ]
  let q : ℕ := ℐ.card
  let eQ : Fin q ≃ {S : Finset (Fin k) // S ∈ ℐ} := ℐ.equivFin.symm
  let eP : Fin q × Fin k ≃ Fin (q * k) := finProdFinEquiv
  let C : Fin (q * k) → Set ℝ := fun r ↦
    if (eP.symm r).2 ∈ (eQ (eP.symm r).1).1 then B (eP.symm r).2 else (B (eP.symm r).2)ᶜ
  let P : Fin q → Finset (Fin (q * k)) := fun t ↦ Finset.univ.image fun i : Fin k ↦ eP (t, i)
  let y : ℕ → Fin (q * k) → ℝ := fun n r ↦ x n (eP.symm r).2
  have hC_iso : ∀ r, derivedSet (frontier (C r)) = ∅ := fun r ↦ by
    dsimp only [C]
    split_ifs <;> simp [frontier_compl, hB_iso (eP.symm r).2]
  have hy_ne : ∀ n r, y n r ≠ 0 := fun n r ↦ hx_ne n (eP.symm r).2
  have hy_lim : Filter.Tendsto y Filter.atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun r ↦ (tendsto_pi_nhds.mp hx_lim) (eP.symm r).2
  have hlevel_unshifted :
      (⋃ t : Fin q, ⋂ r ∈ P t, C r) =
        {z : ℝ | ∑ i, (B i).indicator (1 : ℝ → ℝ) z = (j : ℝ)} :=
    iUnion_biInter_polar_eq_levelSet B j hℐ eQ eP
  have hlevel_shifted : ∀ n : ℕ,
      (⋃ t : Fin q, ⋂ r ∈ P t, (C r + {y n r})) =
        {z : ℝ | ∑ i, (B i + {x n i}).indicator (1 : ℝ → ℝ) z = (j : ℝ)} := fun n ↦ by
    have hC_shift : ∀ r : Fin (q * k),
        C r + {y n r} =
          if (eP.symm r).2 ∈ (eQ (eP.symm r).1).1 then B (eP.symm r).2 + {x n (eP.symm r).2}
          else (B (eP.symm r).2 + {x n (eP.symm r).2})ᶜ := fun r ↦ by
      dsimp only [C, y]
      split_ifs
      · rfl
      · exact compl_add_singleton _ _
    simp_rw [hC_shift]
    exact iUnion_biInter_polar_eq_levelSet (fun i ↦ B i + {x n i}) j hℐ eQ eP
  have hsim : ∀ n : ℕ,
      (⋃ t : Fin q, ⋂ r ∈ P t, (C r + {y n r})) =ᵇ (⋃ t : Fin q, ⋂ r ∈ P t, C r) := fun n ↦ by
    rw [hlevel_shifted n, hlevel_unshifted, Filter.eventuallyEqSet_iff]
    filter_upwards [mem_meagreRelSet_iff.mp (hx_mem n)] with z hz
    simp only [hz]
  rw [← hlevel_unshifted]
  exact isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero hC_iso hy_ne hy_lim hsim

/-- Given $k \ge 2$ and subsets $A_1, \dots, A_k \subseteq \mathbb{R}$ none of which is meager or
comeager, suppose that for every $i$ there exists $B_i \subseteq \mathbb{R}$ with $A_i =_b B_i$ and
`derivedSet (frontier B_i) = ∅`. Then the following six statements are equivalent:
1. There exists $h \in \{1, \dots, k - 1\}$ such that
   $\{\bigcap_{i \in I} A_i : I \subseteq \{1, \dots, k\},\, |I| = h\}$ is a partition of
   $\mathbb{R}$ modulo meager sets;
2. There exists $h \in \{1, \dots, k - 1\}$ such that
   $\sum_{i=1}^k \mathbf{1}_{A_i} =_b h$ modulo meager sets;
3. $\mathcal{D}(A_1, \dots, A_k) = \Delta_k + (\{0\} \times \mathcal{D}(A_2, \dots, A_k))$;
4. Every neighborhood $U$ of $0 \in \mathbb{R}^k$ contains a shift tuple
   $x \in \mathcal{D}(A_1, \dots, A_k) \cap U$ with $x_i \neq 0$ for all $i$;
5. $\Delta_k \subseteq \mathcal{D}(A_1, \dots, A_k)$;
6. There exists an injective sequence $x : \mathbb{N} \to \mathbb{R}^k$ in
   $\mathcal{D}(A_1, \dots, A_k)$ converging to $0$ with $x_{n,i} \neq 0$ for all $n$ and $i$. -/
theorem meagreRelSet_exists_isolated_frontier_tfae
    {k : ℕ} (hk : 2 ≤ k) {A : Fin k → Set ℝ}
    (hnotM : ∀ i, ¬ IsMeagre (A i))
    (hnotR : ∀ i, A i ∉ residual ℝ)
    (hB : ∀ i, ∃ B : Set ℝ, A i =ᵇ B ∧ derivedSet (frontier B) = ∅) :
    List.TFAE
      [ ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
          IsModMeagrePartition (fun I : {I : Finset (Fin k) // I.card = h} ↦ ⋂ i ∈ I.1, A i),
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
          (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)),
        meagreRelSet A = principalDiag ℝ k + prependZero k '' meagreRelSet (tailFamily A),
        ∀ U ∈ 𝓝 (0 : Fin k → ℝ), ∃ x ∈ meagreRelSet A ∩ U, ∀ i, x i ≠ 0,
        principalDiag ℝ k ⊆ meagreRelSet A,
        ∃ x : ℕ → Fin k → ℝ,
          Function.Injective x ∧
          (∀ n, x n ∈ meagreRelSet A) ∧
          Filter.Tendsto x Filter.atTop (𝓝 0) ∧
          ∀ n i, x n i ≠ 0 ] := by
  choose B hAB hB_iso using hB
  have hA_baire : ∀ i, BaireMeasurableSet (A i) := fun i ↦
    (baireMeasurableSet_of_derivedSet_frontier_eq_empty (hB_iso i)).congr (hAB i).symm
  have hfour := meagreRelSet_general_four_tfae hk hA_baire hnotM hnotR
  tfae_have 1 ↔ 2 := hfour.out 1 2
  tfae_have 2 ↔ 3 := hfour.out 2 3
  tfae_have 3 ↔ 5 := hfour.out 3 4
  tfae_have 5 → 6 := by
    intro h5
    let seq : ℕ → Fin k → ℝ := fun n _ ↦ (1 : ℝ) / ((n : ℝ) + 1)
    refine ⟨seq, ?_, fun n ↦ h5 (const_mem_principalDiag _), ?_, fun n _ ↦ by positivity⟩
    · intro m n hmn
      have heval : (1 : ℝ) / ((m : ℝ) + 1) = (1 : ℝ) / ((n : ℝ) + 1) :=
        congrFun hmn ⟨0, by omega⟩
      have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
      have hcast : (n : ℝ) + 1 = (m : ℝ) + 1 := by
        rwa [div_eq_div_iff hm_pos hn_pos, one_mul, one_mul] at heval
      exact Nat.cast_injective (add_right_cancel hcast.symm)
    · exact tendsto_pi_nhds.mpr fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat
  tfae_have 6 → 4 := by
    rintro ⟨x, -, hx_mem, hx_lim, hx_ne⟩ U hU
    rcases (hx_lim.eventually hU).exists with ⟨n, hnU⟩
    exact ⟨x n, ⟨hx_mem n, hnU⟩, hx_ne n⟩
  tfae_have 4 → 2 := by
    intro h4
    have hrel_eq : meagreRelSet A = meagreRelSet B := meagreRelSet_congr hAB
    have hex_seq : ∀ n : ℕ, ∃ v : Fin k → ℝ,
        v ∈ meagreRelSet B ∧ dist v 0 < (1 : ℝ) / ((n : ℝ) + 1) ∧ ∀ i, v i ≠ 0 := by
      intro n
      rcases h4 (Metric.ball 0 ((1 : ℝ) / ((n : ℝ) + 1)))
          (Metric.ball_mem_nhds 0 (by positivity)) with ⟨v, ⟨hv_rel, hv_ball⟩, hv_ne⟩
      rw [hrel_eq] at hv_rel
      exact ⟨v, hv_rel, Metric.mem_ball.mp hv_ball, hv_ne⟩
    choose x hx_mem hx_dist hx_ne using hex_seq
    have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ dist_nonneg) fun n ↦ (hx_dist n).le
    have hB_notM : ∀ i, ¬ IsMeagre (B i) := fun i hm ↦
      hnotM i ((isMeagre_congr_residualEq_real (hAB i)).mpr hm)
    have hB_notR : ∀ i, B i ∉ residual ℝ := fun i hr ↦
      hnotR i ((mem_residual_congr_residualEq_real (hAB i)).mpr hr)
    rcases exists_level_mem_residual_and_bounds hk hB_notM hB_notR
        (fun m _ ↦ isMeagre_or_mem_residual_levelSet_of_isolated_frontier
          hB_iso hx_mem hx_ne hx_lim m) with ⟨h, hh1, hhk, hsumB⟩
    have hAB_sum :
        (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ
          (fun z ↦ ∑ i, (B i).indicator (1 : ℝ → ℝ) z) := by
      filter_upwards [eventually_all.mpr fun i ↦
        residualEq_iff_indicator_one_residualEq.mp (hAB i)] with z hz
      exact Finset.sum_congr rfl fun i _ ↦ hz i
    exact ⟨h, hh1, hhk, hAB_sum.trans hsumB⟩
  tfae_finish

/-- Given $k \ge 2$ and subsets $A_1, \dots, A_k \subseteq \mathbb{R}$ none of which is meager or
comeager, suppose that every boundary point of each $A_i$ is isolated
(`derivedSet (frontier (A i)) = ∅`). Then the six conditions `(E1)–(E6)` of
`meagreRelSet_exists_isolated_frontier_tfae` are equivalent. -/
theorem meagreRelSet_isolated_frontier_tfae
    {k : ℕ} (hk : 2 ≤ k) {A : Fin k → Set ℝ}
    (hnotM : ∀ i, ¬ IsMeagre (A i))
    (hnotR : ∀ i, A i ∉ residual ℝ)
    (hiso : ∀ i, derivedSet (frontier (A i)) = ∅) :
    List.TFAE
      [ ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
          IsModMeagrePartition (fun I : {I : Finset (Fin k) // I.card = h} ↦ ⋂ i ∈ I.1, A i),
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ k - 1 ∧
          (fun z ↦ ∑ i, (A i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)),
        meagreRelSet A = principalDiag ℝ k + prependZero k '' meagreRelSet (tailFamily A),
        ∀ U ∈ 𝓝 (0 : Fin k → ℝ), ∃ x ∈ meagreRelSet A ∩ U, ∀ i, x i ≠ 0,
        principalDiag ℝ k ⊆ meagreRelSet A,
        ∃ x : ℕ → Fin k → ℝ,
          Function.Injective x ∧
          (∀ n, x n ∈ meagreRelSet A) ∧
          Filter.Tendsto x Filter.atTop (𝓝 0) ∧
          ∀ n i, x n i ≠ 0 ] :=
  meagreRelSet_exists_isolated_frontier_tfae hk hnotM hnotR
    fun i ↦ ⟨A i, EventuallyEqSet.rfl, hiso i⟩

/-- Local vanishing-coordinate dichotomy: for $k \ge 2$ and subsets $A_1, \dots, A_k \subseteq
\mathbb{R}$ none of which is meager or comeager with `derivedSet (frontier (A i)) = ∅` for all $i$,
either $\Delta_k \subseteq \mathcal{D}(A_1, \dots, A_k)$ or there exists a neighborhood $U$ of
$0 \in \mathbb{R}^k$ such that every tuple in $\mathcal{D}(A_1, \dots, A_k) \cap U$ has at least one
vanishing coordinate. -/
theorem principalDiag_subset_meagreRelSet_or_exists_nhds_exists_coord_eq_zero
    {k : ℕ} (hk : 2 ≤ k) {A : Fin k → Set ℝ}
    (hnotM : ∀ i, ¬ IsMeagre (A i))
    (hnotR : ∀ i, A i ∉ residual ℝ)
    (hiso : ∀ i, derivedSet (frontier (A i)) = ∅) :
    principalDiag ℝ k ⊆ meagreRelSet A ∨
      ∃ U ∈ 𝓝 (0 : Fin k → ℝ), ∀ x ∈ meagreRelSet A ∩ U, ∃ i, x i = 0 := by
  by_cases h4 : ∀ U ∈ 𝓝 (0 : Fin k → ℝ), ∃ x ∈ meagreRelSet A ∩ U, ∀ i, x i ≠ 0
  · exact Or.inl (((meagreRelSet_isolated_frontier_tfae hk hnotM hnotR hiso).out 4 5).mp h4)
  · push Not at h4
    exact Or.inr h4

private lemma isModMeagrePartition_comp_equiv {X α β : Type*} [TopologicalSpace X]
    (e : α ≃ β) {F : β → Set X} :
    IsModMeagrePartition (F ∘ e) ↔ IsModMeagrePartition F := by
  rw [isModMeagrePartition_iff, isModMeagrePartition_iff]
  dsimp only [Function.comp_apply]
  have hunion : (⋃ a, F (e a)) = ⋃ b, F b := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩
  rw [hunion]
  refine and_congr_right fun _ ↦ ⟨fun hp b₁ b₂ hne ↦ ?_, fun hp a₁ a₂ hne ↦ hp (e.injective.ne hne)⟩
  simpa only [e.apply_symm_apply] using hp (e.symm.injective.ne hne)

/-- For any three subsets $A_0, A_1, A_2 \subseteq \mathbb{R}$, the families
$(A_0, A_1, A_2)$ and $(A_0 \cap A_1, A_1 \cap A_2, A_0 \cap A_2)$ cannot simultaneously be
partitions of $\mathbb{R}$ modulo meager sets. -/
theorem not_isModMeagrePartition_and_pairwiseInter {A : Fin 3 → Set ℝ} :
    ¬ (IsModMeagrePartition A ∧
        IsModMeagrePartition ![A 0 ∩ A 1, A 1 ∩ A 2, A 0 ∩ A 2]) := by
  rintro ⟨h1, h2⟩
  rcases isModMeagrePartition_iff.mp h1 with ⟨-, hdisj1⟩
  rcases isModMeagrePartition_iff.mp h2 with ⟨hcov2, -⟩
  have hm_union : IsMeagre (⋃ i : Fin 3, ![A 0 ∩ A 1, A 1 ∩ A 2, A 0 ∩ A 2] i) := by
    refine isMeagre_iUnion fun i ↦ ?_
    fin_cases i
    · exact hdisj1 (by decide : (0 : Fin 3) ≠ 1)
    · exact hdisj1 (by decide : (1 : Fin 3) ≠ 2)
    · exact hdisj1 (by decide : (0 : Fin 3) ≠ 2)
  have hemp : (∅ : Set ℝ) ∈ residual ℝ := by
    simpa only [Set.inter_compl_self] using Filter.inter_mem hcov2 hm_union
  exact not_isMeagre_univ_real (by rwa [IsMeagre, compl_univ])

/-- Three-set specialization of `meagreRelSet_isolated_frontier_tfae`: for $A_0, A_1, A_2 \subseteq
\mathbb{R}$ none of which is meager or comeager with `derivedSet (frontier (A i)) = ∅` for all $i$,
every neighborhood of $0 \in \mathbb{R}^3$ meets $\mathcal{D}(A_0, A_1, A_2)$ at a point with all
three coordinates nonzero if and only if either $(A_0, A_1, A_2)$ or
$(A_0 \cap A_1, A_1 \cap A_2, A_0 \cap A_2)$ is a partition of $\mathbb{R}$ modulo meager sets. -/
theorem meagreRelSet_three_sets_isolated_frontier_iff
    {A : Fin 3 → Set ℝ}
    (hnotM : ∀ i, ¬ IsMeagre (A i))
    (hnotR : ∀ i, A i ∉ residual ℝ)
    (hiso : ∀ i, derivedSet (frontier (A i)) = ∅) :
    (∀ U ∈ 𝓝 (0 : Fin 3 → ℝ), ∃ x ∈ meagreRelSet A ∩ U, ∀ i, x i ≠ 0) ↔
      (IsModMeagrePartition A ∨
        IsModMeagrePartition ![A 0 ∩ A 1, A 1 ∩ A 2, A 0 ∩ A 2]) := by
  have htfae :
      (∀ U ∈ 𝓝 (0 : Fin 3 → ℝ), ∃ x ∈ meagreRelSet A ∩ U, ∀ i, x i ≠ 0) ↔
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ 3 - 1 ∧
          IsModMeagrePartition (fun I : {I : Finset (Fin 3) // I.card = h} ↦ ⋂ i ∈ I.1, A i) :=
    (meagreRelSet_isolated_frontier_tfae (by decide : 2 ≤ 3) hnotM hnotR hiso).out 4 1
  rw [htfae]
  have hequiv1 :
      IsModMeagrePartition (fun I : {I : Finset (Fin 3) // I.card = 1} ↦ ⋂ i ∈ I.1, A i) ↔
        IsModMeagrePartition A := by
    let e₁ : Fin 3 ≃ {I : Finset (Fin 3) // I.card = 1} :=
      { toFun := fun i ↦ ⟨{i}, Finset.card_singleton i⟩
        invFun := fun I ↦
          if (0 : Fin 3) ∈ I.1 then 0 else if (1 : Fin 3) ∈ I.1 then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun ⟨I, hI⟩ ↦ by fin_cases I <;> revert hI <;> decide }
    rw [← isModMeagrePartition_comp_equiv e₁]
    have hfun : ((fun I : {I : Finset (Fin 3) // I.card = 1} ↦ ⋂ j ∈ I.1, A j) ∘ e₁) = A := by
      ext i z; simp [e₁]
    rw [hfun]
  have hequiv2 :
      IsModMeagrePartition (fun I : {I : Finset (Fin 3) // I.card = 2} ↦ ⋂ i ∈ I.1, A i) ↔
        IsModMeagrePartition ![A 0 ∩ A 1, A 1 ∩ A 2, A 0 ∩ A 2] := by
    let pairSet : Fin 3 → {I : Finset (Fin 3) // I.card = 2} :=
      ![⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{0, 2}, by decide⟩]
    let e₂ : Fin 3 ≃ {I : Finset (Fin 3) // I.card = 2} :=
      { toFun := pairSet
        invFun := fun I ↦
          if (2 : Fin 3) ∉ I.1 then 0 else if (0 : Fin 3) ∉ I.1 then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun ⟨I, hI⟩ ↦ by fin_cases I <;> revert hI <;> decide }
    rw [← isModMeagrePartition_comp_equiv e₂]
    have hfun : ((fun I : {I : Finset (Fin 3) // I.card = 2} ↦ ⋂ j ∈ I.1, A j) ∘ e₂) =
        ![A 0 ∩ A 1, A 1 ∩ A 2, A 0 ∩ A 2] := by
      ext i z; fin_cases i <;> simp [e₂, pairSet]
    rw [hfun]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh1, hh2, hpart⟩
    obtain rfl | rfl : h = 1 ∨ h = 2 := by omega
    · exact Or.inl (hequiv1.mp hpart)
    · exact Or.inr (hequiv2.mp hpart)
  · rintro (h1 | h2)
    · exact ⟨1, by decide, by decide, hequiv1.mpr h1⟩
    · exact ⟨2, by decide, by decide, hequiv2.mpr h2⟩

/-- Concrete intended-domain instantiation of `meagreRelSet_three_sets_isolated_frontier_iff` and
`principalDiag_subset_meagreRelSet_or_exists_nhds_exists_coord_eq_zero` on the genuine
3-periodic families `example3BFamily` and `example3AFamily`: `example3BFamily` satisfies the $h = 2$
pairwise-intersection partition branch (while failing $h = 1$) and therefore admits arbitrarily
small coordinatewise-nonzero shifts in $\mathcal{D}(A_1, A_2, A_3)$, whereas `example3AFamily`
exhibits the second branch of the local vanishing-coordinate dichotomy. -/
theorem example3BFamily_three_sets_witness :
    ¬ IsModMeagrePartition example3BFamily ∧
      IsModMeagrePartition
        ![example3BFamily 0 ∩ example3BFamily 1,
          example3BFamily 1 ∩ example3BFamily 2,
          example3BFamily 0 ∩ example3BFamily 2] ∧
      (∀ U ∈ 𝓝 (0 : Fin 3 → ℝ), ∃ x ∈ meagreRelSet example3BFamily ∩ U, ∀ i, x i ≠ 0) ∧
      meagreRelSet example3BFamily =
        principalDiag ℝ 3 + prependZero 3 '' meagreRelSet (tailFamily example3BFamily) ∧
      (∃ U ∈ 𝓝 (0 : Fin 3 → ℝ), ∀ x ∈ meagreRelSet example3AFamily ∩ U, ∃ i, x i = 0) := by
  have hB_iff := meagreRelSet_three_sets_isolated_frontier_iff
    not_isMeagre_example3BFamily example3BFamily_notMem_residual
    derivedSet_frontier_example3BFamily_eq_empty
  have hB_4 : ∀ U ∈ 𝓝 (0 : Fin 3 → ℝ), ∃ x ∈ meagreRelSet example3BFamily ∩ U, ∀ i, x i ≠ 0 :=
    hB_iff.mpr (Or.inr isModMeagrePartition_pairwiseInter_example3BFamily)
  have hB_3 : meagreRelSet example3BFamily =
      principalDiag ℝ 3 + prependZero 3 '' meagreRelSet (tailFamily example3BFamily) :=
    ((meagreRelSet_isolated_frontier_tfae (by decide : 2 ≤ 3)
      not_isMeagre_example3BFamily example3BFamily_notMem_residual
      derivedSet_frontier_example3BFamily_eq_empty).out 4 3).mp hB_4
  have hA_dich :=
    (principalDiag_subset_meagreRelSet_or_exists_nhds_exists_coord_eq_zero
      (by decide : 2 ≤ 3) not_isMeagre_example3AFamily example3AFamily_notMem_residual
      derivedSet_frontier_example3AFamily_eq_empty).resolve_left
      not_principalDiag_subset_meagreRelSet_example3AFamily
  exact ⟨not_isModMeagrePartition_example3BFamily,
    isModMeagrePartition_pairwiseInter_example3BFamily, hB_4, hB_3, hA_dich⟩

end IsolatedFrontierEquivalences

/-! ### 3. Cantor-complement representative and dyadic oscillating set $A_\star$ -/

section CantorAndDyadicExamples

private lemma interior_cantorSet_eq_empty : interior cantorSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rw [Real.ball_eq_Ioo] at hball
  have hsub : Set.Ioo (x - r) (x + r) ⊆ cantorSet := hball.trans interior_subset
  let g : Set.Ioo (x - r) (x + r) → cantorSet := fun z ↦ ⟨z.1, hsub z.2⟩
  have hg_cont : Continuous g := Continuous.subtype_mk continuous_subtype_val _
  let f : Set.Ioo (x - r) (x + r) → (ℕ → Bool) := cantorSetHomeomorphNatToBool ∘ g
  have hf_cont : Continuous f := cantorSetHomeomorphNatToBool.continuous.comp hg_cont
  have : PreconnectedSpace (Set.Ioo (x - r) (x + r)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  let z₀ : Set.Ioo (x - r) (x + r) := ⟨x, by linarith, by linarith⟩
  let z₁ : Set.Ioo (x - r) (x + r) := ⟨x + r / 2, by linarith, by linarith⟩
  have hconst : f z₁ = f z₀ := by
    ext m
    let S : Set (Set.Ioo (x - r) (x + r)) := {z | f z m = f z₀ m}
    have hS_open : IsOpen S :=
      (isOpen_discrete ({f z₀ m} : Set Bool)).preimage ((continuous_apply m).comp hf_cont)
    have hS_closed : IsClosed S := isClosed_eq ((continuous_apply m).comp hf_cont) continuous_const
    have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨z₀, rfl⟩
    exact (Set.ext_iff.mp hS_univ z₁).mpr (Set.mem_univ z₁)
  have hval : x + r / 2 = x := congrArg Subtype.val (cantorSetHomeomorphNatToBool.injective hconst)
  linarith

private lemma derivedSet_cantorSet_eq : derivedSet cantorSet = cantorSet := by
  refine Subset.antisymm
    ((derivedSet_subset_closure cantorSet).trans (subset_of_eq isClosed_cantorSet.closure_eq))
    fun x hx ↦ ?_
  classical
  let z₀ : cantorSet := ⟨x, hx⟩
  let y₀ : ℕ → Bool := cantorSetHomeomorphNatToBool z₀
  let y : ℕ → (ℕ → Bool) := fun n ↦ Function.update y₀ n (!y₀ n)
  have hy_lim : Filter.Tendsto y Filter.atTop (𝓝 y₀) := by
    rw [tendsto_pi_nhds]
    intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
    simp only [y, Function.update_of_ne (by omega : m ≠ n)]
  let φ : (ℕ → Bool) → ℝ := fun u ↦ (cantorSetHomeomorphNatToBool.symm u : ℝ)
  have hφ_cont : Continuous φ :=
    continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous
  have hφ_y₀ : φ y₀ = x := by simp [φ, y₀, z₀]
  have hw_lim : Filter.Tendsto (φ ∘ y) Filter.atTop (𝓝 x) :=
    hφ_y₀ ▸ hφ_cont.continuousAt.tendsto.comp hy_lim
  have hw_ne : ∀ n, (φ ∘ y) n ≠ x := by
    intro n heq
    have hsub_eq : cantorSetHomeomorphNatToBool.symm (y n) = z₀ := Subtype.ext heq
    have hy_eq : y n = y₀ := by
      have := congrArg cantorSetHomeomorphNatToBool hsub_eq
      rwa [Homeomorph.apply_symm_apply] at this
    have hnn : y n n = y₀ n := congrFun hy_eq n
    simp only [y, Function.update_self, Bool.not_eq_self] at hnn
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  rcases (hw_lim.eventually hU).exists with ⟨n, hnU⟩
  exact ⟨(φ ∘ y) n, ⟨hnU, (cantorSetHomeomorphNatToBool.symm (y n)).2⟩, hw_ne n⟩

/-- The complement $A = C^c \subseteq \mathbb{R}$ of the ternary Cantor set satisfies
$\mathrm{frontier}(C^c) = \mathrm{derivedSet}(\mathrm{frontier}(C^c)) = C \neq \emptyset$, so none
of its boundary points is isolated, yet $C^c =_b \mathbb{R}$ agrees modulo meager sets with
$\mathbb{R}$ whose boundary has empty derived set. -/
theorem cantorSet_compl_isolated_frontier_rep :
    frontier (cantorSetᶜ : Set ℝ) = cantorSet ∧
      derivedSet (frontier (cantorSetᶜ : Set ℝ)) = cantorSet ∧
      (derivedSet (frontier (cantorSetᶜ : Set ℝ))).Nonempty ∧
      ((cantorSetᶜ : Set ℝ) =ᵇ Set.univ) ∧
      derivedSet (frontier (Set.univ : Set ℝ)) = ∅ := by
  have hfr : frontier (cantorSetᶜ : Set ℝ) = cantorSet := by
    rw [frontier_compl, isClosed_cantorSet.frontier_eq, interior_cantorSet_eq_empty,
      Set.sdiff_empty]
  have hder : derivedSet (frontier (cantorSetᶜ : Set ℝ)) = cantorSet := by
    rw [hfr, derivedSet_cantorSet_eq]
  have hne : (derivedSet (frontier (cantorSetᶜ : Set ℝ))).Nonempty := by
    rw [hder]
    exact ⟨0, zero_mem_cantorSet⟩
  have hnd : IsNowhereDense cantorSet :=
    isClosed_cantorSet.isNowhereDense_iff.mpr interior_cantorSet_eq_empty
  have hres : (cantorSetᶜ : Set ℝ) =ᵇ Set.univ := by
    simpa only [compl_empty] using (Filter.eventuallyEqSet_empty.mpr hnd.isMeagre).compl
  have huniv_fr : derivedSet (frontier (Set.univ : Set ℝ)) = ∅ := by
    rw [frontier_univ]
    exact Set.eq_empty_of_subset_empty
      ((derivedSet_subset_closure ∅).trans (subset_of_eq closure_empty))
  exact ⟨hfr, hder, hne, hres, huniv_fr⟩

/-- The dyadic oscillating open subset
$$A_\star = \bigcup_{n \ge 1} \left(\left(\frac{1}{2^{2n+1}}, \frac{1}{2^{2n}}\right) \cup
\left(1 - \frac{1}{2^{2n}}, 1 - \frac{1}{2^{2n+1}}\right)\right) \subseteq \mathbb{R}$$
symmetric about $1 / 2$ and accumulating in oscillation at both $0$ and $1$. -/
noncomputable def dyadicOscillatingSet : Set ℝ :=
  ⋃ n : {n : ℕ // 1 ≤ n},
    (Set.Ioo (1 / (2 : ℝ) ^ (2 * n.1 + 1)) (1 / (2 : ℝ) ^ (2 * n.1)) ∪
      Set.Ioo (1 - 1 / (2 : ℝ) ^ (2 * n.1)) (1 - 1 / (2 : ℝ) ^ (2 * n.1 + 1)))

/-- Explicit equational unfolding of `dyadicOscillatingSet`. -/
lemma dyadicOscillatingSet_def :
    dyadicOscillatingSet =
      ⋃ n : {n : ℕ // 1 ≤ n},
        (Set.Ioo (1 / (2 : ℝ) ^ (2 * n.1 + 1)) (1 / (2 : ℝ) ^ (2 * n.1)) ∪
          Set.Ioo (1 - 1 / (2 : ℝ) ^ (2 * n.1)) (1 - 1 / (2 : ℝ) ^ (2 * n.1 + 1))) := by
  rfl

@[simp, grind =]
lemma mem_dyadicOscillatingSet_iff {x : ℝ} :
    x ∈ dyadicOscillatingSet ↔
      ∃ n : ℕ, 1 ≤ n ∧
        (x ∈ Set.Ioo (1 / (2 : ℝ) ^ (2 * n + 1)) (1 / (2 : ℝ) ^ (2 * n)) ∪
          Set.Ioo (1 - 1 / (2 : ℝ) ^ (2 * n)) (1 - 1 / (2 : ℝ) ^ (2 * n + 1))) := by
  rw [dyadicOscillatingSet_def, Set.mem_iUnion]
  exact ⟨fun ⟨⟨n, hn⟩, hx⟩ ↦ ⟨n, hn, hx⟩, fun ⟨n, hn, hx⟩ ↦ ⟨⟨n, hn⟩, hx⟩⟩

/-- The dyadic oscillating set `dyadicOscillatingSet` is open in $\mathbb{R}$. -/
theorem isOpen_dyadicOscillatingSet : IsOpen dyadicOscillatingSet := by
  rw [dyadicOscillatingSet_def]
  exact isOpen_iUnion fun _ ↦ isOpen_Ioo.union isOpen_Ioo

/-- The dyadic oscillating set `dyadicOscillatingSet` has the Baire property in $\mathbb{R}$. -/
theorem baireMeasurableSet_dyadicOscillatingSet : BaireMeasurableSet dyadicOscillatingSet :=
  isOpen_dyadicOscillatingSet.baireMeasurableSet

/-- The dyadic oscillating set `dyadicOscillatingSet` is not meager in $\mathbb{R}$. -/
theorem not_isMeagre_dyadicOscillatingSet : ¬ IsMeagre dyadicOscillatingSet := by
  have hsub : Set.Ioo (1 / (8 : ℝ)) (1 / 4) ⊆ dyadicOscillatingSet := fun x hx ↦
    mem_dyadicOscillatingSet_iff.mpr ⟨1, le_refl 1, Or.inl (by norm_num; exact hx)⟩
  exact fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num)) (hm.mono hsub)

private lemma dyadicOscillatingSet_pos {x : ℝ} (hx : x ∈ dyadicOscillatingSet) : 0 < x := by
  rcases mem_dyadicOscillatingSet_iff.mp hx with ⟨n, hn, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact lt_trans (by positivity) h1
  · have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hpow]

/-- The dyadic oscillating set `dyadicOscillatingSet` is not comeager in $\mathbb{R}$. -/
theorem dyadicOscillatingSet_notMem_residual : dyadicOscillatingSet ∉ residual ℝ := by
  intro hres
  have hm_compl : IsMeagre dyadicOscillatingSetᶜ := by rwa [IsMeagre, compl_compl]
  have hsub : Set.Ioo (-1 : ℝ) 0 ⊆ dyadicOscillatingSetᶜ := fun x hx hmem ↦
    not_lt_of_ge hx.2.le (dyadicOscillatingSet_pos hmem)
  exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num))
    (hm_compl.mono hsub)

private lemma Ioo_dyadic_gap_subset_compl {n : ℕ} (hn : 1 ≤ n) :
    Set.Ioo (1 / (2 : ℝ) ^ (2 * n + 2)) (1 / (2 : ℝ) ^ (2 * n + 1)) ⊆
      dyadicOscillatingSetᶜ := by
  rintro x ⟨hx_lo, hx_hi⟩ hmem
  rcases mem_dyadicOscillatingSet_iff.mp hmem with ⟨m, hm, ⟨hm_lo, hm_hi⟩ | ⟨hm_lo, -⟩⟩
  · rcases le_or_gt m n with hmn | hnm
    · have hpow : (2 : ℝ) ^ (2 * m + 1) ≤ (2 : ℝ) ^ (2 * n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [one_div_le_one_div_of_le (by positivity) hpow]
    · have hpow : (2 : ℝ) ^ (2 * n + 2) ≤ (2 : ℝ) ^ (2 * m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [one_div_le_one_div_of_le (by positivity) hpow]
  · have hpow_n : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_m : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) hpow_n,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hpow_m]

private lemma isPreconnected_inter_frontier_nonempty_real {C s : Set ℝ}
    (hC : IsPreconnected C) (h1 : (C ∩ s).Nonempty) (h2 : (C ∩ sᶜ).Nonempty) :
    (C ∩ frontier s).Nonempty := by
  by_contra h_emp
  rw [Set.not_nonempty_iff_eq_empty] at h_emp
  have hnot_fr : ∀ w ∈ C, w ∉ frontier s := fun w hwC hwF ↦
    Set.notMem_empty w (h_emp ▸ ⟨hwC, hwF⟩)
  have hcov : C ⊆ interior s ∪ interior sᶜ := fun w hwC ↦ by
    by_cases hws : w ∈ s
    · exact Or.inl (by_contra fun hw_int ↦ hnot_fr w hwC ⟨subset_closure hws, hw_int⟩)
    · exact Or.inr (by_contra fun hw_int ↦
        hnot_fr w hwC (frontier_compl s ▸ ⟨subset_closure hws, hw_int⟩))
  rcases h1 with ⟨x, hxC, hxs⟩
  rcases h2 with ⟨y, hyC, hys⟩
  have hx_int : x ∈ interior s :=
    by_contra fun hx_i ↦ hnot_fr x hxC ⟨subset_closure hxs, hx_i⟩
  have hy_int : y ∈ interior sᶜ :=
    by_contra fun hy_i ↦ hnot_fr y hyC (frontier_compl s ▸ ⟨subset_closure hys, hy_i⟩)
  rcases hC (interior s) (interior sᶜ) isOpen_interior isOpen_interior hcov
      ⟨x, hxC, hx_int⟩ ⟨y, hyC, hy_int⟩ with ⟨w, -, hw1, hw2⟩
  exact interior_subset hw2 (interior_subset hw1)

private lemma zero_mem_derivedSet_frontier_of_residualEq_dyadicOscillatingSet {B : Set ℝ}
    (hB : dyadicOscillatingSet =ᵇ B) :
    (0 : ℝ) ∈ derivedSet (frontier B) := by
  have hex_w : ∀ n : ℕ, 1 ≤ n →
      ∃ w ∈ frontier B, 0 < w ∧ w < 1 / (2 : ℝ) ^ (2 * n) := by
    intro n hn
    let Jpos : Set ℝ := Set.Ioo (1 / (2 : ℝ) ^ (2 * n + 1)) (1 / (2 : ℝ) ^ (2 * n))
    let Jneg : Set ℝ := Set.Ioo (1 / (2 : ℝ) ^ (2 * n + 2)) (1 / (2 : ℝ) ^ (2 * n + 1))
    have hpos_lt : 1 / (2 : ℝ) ^ (2 * n + 1) < 1 / (2 : ℝ) ^ (2 * n) :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hneg_lt : 1 / (2 : ℝ) ^ (2 * n + 2) < 1 / (2 : ℝ) ^ (2 * n + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hJpos_inter : (Jpos ∩ B).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hm_diff : IsMeagre (dyadicOscillatingSet \ B) := by
        rw [IsMeagre]
        filter_upwards [Filter.eventuallyEqSet_iff.mp hB] with z hz ⟨h1, h2⟩
        exact h2 (hz.mp h1)
      have hsub_pos : Jpos ⊆ dyadicOscillatingSet \ B := fun z hz ↦
        ⟨mem_dyadicOscillatingSet_iff.mpr ⟨n, hn, Or.inl hz⟩,
          fun hzB ↦ Set.notMem_empty z (hemp ▸ ⟨hz, hzB⟩)⟩
      exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hpos_lt)
        (hm_diff.mono hsub_pos)
    have hJneg_inter : (Jneg ∩ Bᶜ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hm_diff : IsMeagre (B \ dyadicOscillatingSet) := by
        rw [IsMeagre]
        filter_upwards [Filter.eventuallyEqSet_iff.mp hB] with z hz ⟨h1, h2⟩
        exact h2 (hz.mpr h1)
      have hsub_neg : Jneg ⊆ B \ dyadicOscillatingSet := fun z hz ↦
        ⟨by_contra fun hzBc ↦ Set.notMem_empty z (hemp ▸ ⟨hz, hzBc⟩),
          Ioo_dyadic_gap_subset_compl hn hz⟩
      exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hneg_lt)
        (hm_diff.mono hsub_neg)
    rcases hJpos_inter with ⟨u, huJ, huB⟩
    rcases hJneg_inter with ⟨v, hvJ, hvBc⟩
    have hvu : v < u := hvJ.2.trans huJ.1
    rcases isPreconnected_inter_frontier_nonempty_real isPreconnected_Icc
        ⟨u, ⟨hvu.le, le_refl u⟩, huB⟩ ⟨v, ⟨le_refl v, hvu.le⟩, hvBc⟩ with ⟨w, ⟨hvw, hwu⟩, hw_fr⟩
    exact ⟨w, hw_fr, lt_of_lt_of_le (lt_trans (by positivity) hvJ.1) hvw,
      lt_of_le_of_lt hwu huJ.2⟩
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (2 * (n + 1))) Filter.atTop (𝓝 0) := by
    have hhalf : Filter.Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m)) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsubseq : Filter.Tendsto (fun n : ℕ ↦ 2 * (n + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n : ℕ ↦ by dsimp; omega) Filter.tendsto_id
    simpa only [Function.comp_def, one_div_pow] using hhalf.comp hsubseq
  rcases (hlim.eventually (gt_mem_nhds hε)).exists with ⟨m, hm⟩
  rcases hex_w (m + 1) (by omega) with ⟨w, hw_fr, hw_pos, hw_lt⟩
  refine ⟨w, ⟨hball ?_, hw_fr⟩, hw_pos.ne'⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw_pos]
  exact hw_lt.trans hm

/-- For every subset $B \subseteq \mathbb{R}$ that agrees modulo meager sets with
`dyadicOscillatingSet` ($A_\star =_b B$), both $0$ and $1$ belong to the derived set
`derivedSet (frontier B)` of the boundary of $B$. -/
theorem zero_one_subset_derivedSet_frontier_of_residualEq_dyadicOscillatingSet {B : Set ℝ}
    (hB : dyadicOscillatingSet =ᵇ B) :
    ({0, 1} : Set ℝ) ⊆ derivedSet (frontier B) := by
  have h0 : (0 : ℝ) ∈ derivedSet (frontier B) :=
    zero_mem_derivedSet_frontier_of_residualEq_dyadicOscillatingSet hB
  let refl : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ 1 - t
      invFun := fun t ↦ 1 - t
      left_inv := fun t ↦ by ring
      right_inv := fun t ↦ by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hrefl_A : refl '' dyadicOscillatingSet = dyadicOscillatingSet := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨1 - x, ?_, by dsimp [refl]; ring⟩⟩
    · rintro ⟨t, ht, rfl⟩
      rcases mem_dyadicOscillatingSet_iff.mp ht with ⟨n, hn, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact mem_dyadicOscillatingSet_iff.mpr ⟨n, hn, Or.inr ⟨by dsimp [refl]; linarith,
          by dsimp [refl]; linarith⟩⟩
      · exact mem_dyadicOscillatingSet_iff.mpr ⟨n, hn, Or.inl ⟨by dsimp [refl]; linarith,
          by dsimp [refl]; linarith⟩⟩
    · rcases mem_dyadicOscillatingSet_iff.mp hx with ⟨n, hn, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact mem_dyadicOscillatingSet_iff.mpr ⟨n, hn, Or.inr ⟨by linarith, by linarith⟩⟩
      · exact mem_dyadicOscillatingSet_iff.mpr ⟨n, hn, Or.inl ⟨by linarith, by linarith⟩⟩
  have hrefl_B : dyadicOscillatingSet =ᵇ refl '' B := by
    have himg : refl '' dyadicOscillatingSet =ᵇ refl '' B := refl.residualEq_image.mpr hB
    rwa [hrefl_A] at himg
  have h0_refl : (0 : ℝ) ∈ derivedSet (frontier (refl '' B)) :=
    zero_mem_derivedSet_frontier_of_residualEq_dyadicOscillatingSet hrefl_B
  have h1 : (1 : ℝ) ∈ derivedSet (frontier B) := by
    rw [← refl.image_frontier B] at h0_refl
    have himg := refl.symm.continuous.image_derivedSet refl.symm.injective ⟨0, h0_refl, rfl⟩
    have hpre : refl.symm '' (refl '' frontier B) = frontier B := by ext z; simp
    rw [hpre] at himg
    have hsymm0 : refl.symm 0 = 1 := by dsimp [refl]; ring
    rwa [hsymm0] at himg
  rintro z (rfl | rfl)
  · exact h0
  · exact h1

/-- No subset $B \subseteq \mathbb{R}$ agreeing modulo meager sets with `dyadicOscillatingSet` can
have isolated boundary points (`derivedSet (frontier B) = ∅`). -/
theorem not_exists_residualEq_dyadicOscillatingSet_and_derivedSet_frontier_eq_empty :
    ¬ ∃ B : Set ℝ, dyadicOscillatingSet =ᵇ B ∧ derivedSet (frontier B) = ∅ := by
  rintro ⟨B, hB, hemp⟩
  have h0 : (0 : ℝ) ∈ derivedSet (frontier B) :=
    zero_one_subset_derivedSet_frontier_of_residualEq_dyadicOscillatingSet hB (by simp)
  rw [hemp] at h0
  exact h0

end CantorAndDyadicExamples

/-! ### 4. Sharpness counterexamples for zero-coordinate accumulation and local diagonal equality -/

section SharpnessCounterexamples

private lemma baire_and_nondeg_and_isolated_frontier_Iio (c : ℝ) :
    BaireMeasurableSet (Set.Iio c) ∧
      ¬ IsMeagre (Set.Iio c) ∧
      Set.Iio c ∉ residual ℝ ∧
      derivedSet (frontier (Set.Iio c)) = ∅ := by
  have hm_Iio : ¬ IsMeagre (Set.Iio c) := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by linarith : c - 1 < c))
      (hm.mono fun z hz ↦ hz.2)
  have hm_Ici : ¬ IsMeagre (Set.Ici c) := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by linarith : c < c + 1))
      (hm.mono fun z hz ↦ hz.1.le)
  have hnotR : Set.Iio c ∉ residual ℝ := fun hr ↦ hm_Ici (by rwa [IsMeagre, Set.compl_Ici])
  have hder : derivedSet (frontier (Set.Iio c)) = ∅ := by
    rw [frontier_Iio]
    ext z
    simp only [mem_derivedSet, Set.mem_empty_iff_false, iff_false, accPt_iff_nhds]
    push Not
    by_cases hzc : z = c
    · subst hzc
      exact ⟨Set.univ, Filter.univ_mem, fun _ ⟨_, hy⟩ ↦ Set.mem_singleton_iff.mp hy⟩
    · exact ⟨{c}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hzc, fun _ ⟨hyc, hy⟩ ↦ (hyc hy).elim⟩
  exact ⟨isOpen_Iio.baireMeasurableSet, hm_Iio, hnotR, hder⟩

private lemma baire_and_nondeg_and_isolated_frontier_Ici (c : ℝ) :
    BaireMeasurableSet (Set.Ici c) ∧
      ¬ IsMeagre (Set.Ici c) ∧
      Set.Ici c ∉ residual ℝ ∧
      derivedSet (frontier (Set.Ici c)) = ∅ := by
  obtain ⟨hbm, hm_Iio, -, hder_Iio⟩ := baire_and_nondeg_and_isolated_frontier_Iio c
  have hm_Ici : ¬ IsMeagre (Set.Ici c) := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by linarith : c < c + 1))
      (hm.mono fun z hz ↦ hz.1.le)
  have hnotR : Set.Ici c ∉ residual ℝ := fun hr ↦ hm_Iio (by rwa [IsMeagre, Set.compl_Iio])
  have hder : derivedSet (frontier (Set.Ici c)) = ∅ := by
    rw [← Set.compl_Iio, frontier_compl]
    exact hder_Iio
  exact ⟨(Set.compl_Iio (a := c)).symm ▸ hbm.compl, hm_Ici, hnotR, hder⟩

private lemma indicator_Iio_add_Ici (c t z : ℝ) :
    (Set.Iio c + {t}).indicator (1 : ℝ → ℝ) z + (Set.Ici c + {t}).indicator (1 : ℝ → ℝ) z = 1 := by
  rw [add_singleton_indicator_one_apply, add_singleton_indicator_one_apply, ← Set.compl_Iio,
    compl_indicator_one_apply]
  ring

private lemma indicator_Iio_add_Ici_zero (c z : ℝ) :
    (Set.Iio c).indicator (1 : ℝ → ℝ) z + (Set.Ici c).indicator (1 : ℝ → ℝ) z = 1 := by
  simpa only [add_singleton_zero] using indicator_Iio_add_Ici c 0 z

/-- The $2$-periodic open union $(0, 1) + 2\mathbb{Z} = \bigcup_{k \in \mathbb{Z}} (2k, 2k + 1)$ of
even-integer unit intervals on $\mathbb{R}$. -/
def evenUnitIntervals : Set ℝ :=
  ⋃ k : ℤ, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)

/-- Explicit equational unfolding of `evenUnitIntervals`. -/
lemma evenUnitIntervals_def :
    evenUnitIntervals = ⋃ k : ℤ, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by
  rfl

@[simp, grind =]
lemma mem_evenUnitIntervals_iff {x : ℝ} :
    x ∈ evenUnitIntervals ↔ ∃ k : ℤ, x ∈ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by
  rw [evenUnitIntervals_def, Set.mem_iUnion]

/-- The three-set family $((-\infty, 0), [0, \infty), (0, 1) + 2\mathbb{Z})$ on $\mathbb{R}$,
whose relation set accumulates at $(0, 0, 0)$ along $(\varepsilon, \varepsilon, 0)$ while failing
the constant-indicator-sum property modulo meager sets. -/
def zeroCoordAccumulationFamily : Fin 3 → Set ℝ :=
  ![Set.Iio (0 : ℝ), Set.Ici (0 : ℝ), evenUnitIntervals]

/-- Explicit equational unfolding of `zeroCoordAccumulationFamily`. -/
lemma zeroCoordAccumulationFamily_def :
    zeroCoordAccumulationFamily = ![Set.Iio (0 : ℝ), Set.Ici (0 : ℝ), evenUnitIntervals] := by
  rfl

@[simp]
lemma zeroCoordAccumulationFamily_zero : zeroCoordAccumulationFamily 0 = Set.Iio (0 : ℝ) := by
  rfl

@[simp]
lemma zeroCoordAccumulationFamily_one : zeroCoordAccumulationFamily 1 = Set.Ici (0 : ℝ) := by
  rfl

@[simp]
lemma zeroCoordAccumulationFamily_two : zeroCoordAccumulationFamily 2 = evenUnitIntervals := by
  rfl

private lemma oddUnitInterval_subset_compl_evenUnitIntervals (q : ℤ) :
    Set.Ioo (2 * (q : ℝ) + 1) (2 * (q : ℝ) + 2) ⊆ evenUnitIntervalsᶜ := by
  rintro x ⟨hx1, hx2⟩ hmem
  rcases mem_evenUnitIntervals_iff.mp hmem with ⟨k, hk1, hk2⟩
  have hq1 : q < k := by exact_mod_cast (by linarith : (q : ℝ) < (k : ℝ))
  have hq2 : k < q + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (q : ℝ) + 1)
  omega

private lemma derivedSet_frontier_evenUnitIntervals_eq_empty :
    derivedSet (frontier evenUnitIntervals) = ∅ := by
  have hfr_sub : frontier evenUnitIntervals ⊆ Set.range (Int.cast : ℤ → ℝ) := by
    intro x hx
    by_contra hnotInt
    have hlt : (⌊x⌋ : ℝ) < x :=
      lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hnotInt ⟨⌊x⌋, heq⟩
    have hx_Ioo : x ∈ Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := ⟨hlt, Int.lt_floor_add_one x⟩
    by_cases heven : ⌊x⌋ % 2 = 0
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊x⌋ = 2 * q := ⟨⌊x⌋ / 2, by omega⟩
      have hsub : Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ⊆ evenUnitIntervals := fun y hy ↦ by
        refine mem_evenUnitIntervals_iff.mpr ⟨q, ?_⟩
        rw [hq] at hy; push_cast at hy; exact hy
      exact hx.2 (mem_interior.mpr ⟨_, hsub, isOpen_Ioo, hx_Ioo⟩)
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, ⌊x⌋ = 2 * q + 1 := ⟨⌊x⌋ / 2, by omega⟩
      have hsub : Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ⊆ evenUnitIntervalsᶜ := fun y hy ↦ by
        rw [hq] at hy; push_cast at hy
        exact oddUnitInterval_subset_compl_evenUnitIntervals q
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hint : x ∈ interior evenUnitIntervalsᶜ :=
        mem_interior.mpr ⟨_, hsub, isOpen_Ioo, hx_Ioo⟩
      rw [interior_compl] at hint
      exact hint hx.1
  have hder_int : derivedSet (Set.range (Int.cast : ℤ → ℝ)) = ∅ := by
    ext z
    simp only [mem_derivedSet, Set.mem_empty_iff_false, iff_false, accPt_iff_nhds]
    push Not
    by_cases hz : z ∈ Set.range (Int.cast : ℤ → ℝ)
    · rcases hz with ⟨m, rfl⟩
      refine ⟨Metric.ball (m : ℝ) 1, Metric.ball_mem_nhds (m : ℝ) zero_lt_one, ?_⟩
      rintro _ ⟨hy_ball, ⟨k, rfl⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
      have hk1 : -1 < k - m := by exact_mod_cast hy_ball.1
      have hk2 : k - m < 1 := by exact_mod_cast hy_ball.2
      exact congrArg Int.cast (by omega : k = m)
    · have hlt : (⌊z⌋ : ℝ) < z :=
        lt_of_le_of_ne (Int.floor_le z) fun heq ↦ hz ⟨⌊z⌋, heq⟩
      refine ⟨Set.Ioo (⌊z⌋ : ℝ) ((⌊z⌋ : ℝ) + 1),
        isOpen_Ioo.mem_nhds ⟨hlt, Int.lt_floor_add_one z⟩, ?_⟩
      rintro _ ⟨⟨hy1, hy2⟩, ⟨k, rfl⟩⟩
      have hk1 : ⌊z⌋ < k := by exact_mod_cast hy1
      have hk2 : k < ⌊z⌋ + 1 := by exact_mod_cast hy2
      omega
  exact Set.subset_empty_iff.mp ((derivedSet_mono _ _ hfr_sub).trans_eq hder_int)

/-- Sharpness of coordinatewise nonvanishing for `zeroCoordAccumulationFamily`: every set in the
family has the Baire property, is neither meager nor comeager, and satisfies
`derivedSet (frontier _) = ∅`; every tuple $(\varepsilon, \varepsilon, 0)$ belongs to
$\mathcal{D}(A_1, A_2, A_3)$, so $(0, 0, 0) \in \mathcal{D}(A_1, A_2, A_3)'$; yet
$\sum_{i=1}^3 \mathbf{1}_{A_i}$ is not constant modulo meager sets. -/
theorem zeroCoordAccumulationFamily_sharpness :
    (∀ i, BaireMeasurableSet (zeroCoordAccumulationFamily i)) ∧
      (∀ i, ¬ IsMeagre (zeroCoordAccumulationFamily i)) ∧
      (∀ i, zeroCoordAccumulationFamily i ∉ residual ℝ) ∧
      (∀ i, derivedSet (frontier (zeroCoordAccumulationFamily i)) = ∅) ∧
      (∀ ε : ℝ, ![ε, ε, 0] ∈ meagreRelSet zeroCoordAccumulationFamily) ∧
      (0 : Fin 3 → ℝ) ∈ derivedSet (meagreRelSet zeroCoordAccumulationFamily) ∧
      ¬ ∃ h : ℕ, 1 ≤ h ∧ h ≤ 2 ∧
        (fun z ↦ ∑ i, (zeroCoordAccumulationFamily i).indicator (1 : ℝ → ℝ) z) =ᵇ
          (fun _ ↦ (h : ℝ)) := by
  obtain ⟨hb0, hm0, hr0, hd0⟩ := baire_and_nondeg_and_isolated_frontier_Iio 0
  obtain ⟨hb1, hm1, hr1, hd1⟩ := baire_and_nondeg_and_isolated_frontier_Ici 0
  have heven_open : IsOpen evenUnitIntervals := by
    rw [evenUnitIntervals_def]
    exact isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hIoo12_compl : Set.Ioo (1 : ℝ) 2 ⊆ evenUnitIntervalsᶜ := fun z hz ↦
    oddUnitInterval_subset_compl_evenUnitIntervals 0 (by norm_num; exact hz)
  have hm2 : ¬ IsMeagre evenUnitIntervals := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (0 : ℝ) < 1))
      (hm.mono fun z hz ↦ mem_evenUnitIntervals_iff.mpr ⟨0, by norm_num; exact hz⟩)
  have hr2 : evenUnitIntervals ∉ residual ℝ := by
    intro hr
    have hm_compl : IsMeagre evenUnitIntervalsᶜ := by rwa [IsMeagre, compl_compl]
    exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (1 : ℝ) < 2))
      (hm_compl.mono hIoo12_compl)
  have hmem_eps : ∀ ε : ℝ, ![ε, ε, 0] ∈ meagreRelSet zeroCoordAccumulationFamily := by
    intro ε
    rw [mem_meagreRelSet_iff]
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [zeroCoordAccumulationFamily_zero, zeroCoordAccumulationFamily_one,
      zeroCoordAccumulationFamily_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_singleton_zero,
      indicator_Iio_add_Ici 0 ε z, indicator_Iio_add_Ici_zero 0 z]
  have h0_der : (0 : Fin 3 → ℝ) ∈ derivedSet (meagreRelSet zeroCoordAccumulationFamily) := by
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    let φ : ℝ → Fin 3 → ℝ := fun t ↦ ![t, t, 0]
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_id
      · exact continuous_id
      · exact continuous_const
    have hφ0 : φ 0 = 0 := by ext i; fin_cases i <;> rfl
    rcases Metric.mem_nhds_iff.mp (hφ_cont.continuousAt.preimage_mem_nhds (hφ0 ▸ hU)) with
      ⟨δ, hδ, hball⟩
    have hmem_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    refine ⟨φ (δ / 2), ⟨hball hmem_ball, hmem_eps (δ / 2)⟩, fun heq ↦ ?_⟩
    have h0eq : φ (δ / 2) 0 = 0 := congrFun heq 0
    dsimp only [φ, Matrix.cons_val_zero] at h0eq
    linarith
  have hbm_z : ∀ i, BaireMeasurableSet (zeroCoordAccumulationFamily i) :=
    fun | 0 => hb0 | 1 => hb1 | 2 => heven_open.baireMeasurableSet
  have hm_z : ∀ i, ¬ IsMeagre (zeroCoordAccumulationFamily i) :=
    fun | 0 => hm0 | 1 => hm1 | 2 => hm2
  have hr_z : ∀ i, zeroCoordAccumulationFamily i ∉ residual ℝ :=
    fun | 0 => hr0 | 1 => hr1 | 2 => hr2
  have hd_z : ∀ i, derivedSet (frontier (zeroCoordAccumulationFamily i)) = ∅ :=
    fun | 0 => hd0 | 1 => hd1 | 2 => derivedSet_frontier_evenUnitIntervals_eq_empty
  refine ⟨hbm_z, hm_z, hr_z, hd_z, hmem_eps, h0_der, ?_⟩
  rintro ⟨h, hh1, hh2, hsum⟩
  have hm_compl : IsMeagre {z : ℝ |
      ∑ i, (zeroCoordAccumulationFamily i).indicator (1 : ℝ → ℝ) z ≠ (h : ℝ)} := by
    rw [IsMeagre]
    filter_upwards [hsum] with z hz hne
    exact hne hz
  have hval_form : ∀ z : ℝ,
      ∑ i, (zeroCoordAccumulationFamily i).indicator (1 : ℝ → ℝ) z =
        1 + evenUnitIntervals.indicator (1 : ℝ → ℝ) z := fun z ↦ by
    rw [Fin.sum_univ_three, zeroCoordAccumulationFamily_zero, zeroCoordAccumulationFamily_one,
      zeroCoordAccumulationFamily_two, indicator_Iio_add_Ici_zero 0 z]
  obtain rfl | rfl : h = 1 ∨ h = 2 := by omega
  · refine not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (0 : ℝ) < 1))
      (hm_compl.mono fun z hz ↦ ?_)
    have hz_in : z ∈ evenUnitIntervals :=
      mem_evenUnitIntervals_iff.mpr ⟨0, by norm_num; exact hz⟩
    rw [Set.mem_ofPred_eq, hval_form z, Set.indicator_of_mem hz_in, Pi.one_apply]
    norm_num
  · refine not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (1 : ℝ) < 2))
      (hm_compl.mono fun z hz ↦ ?_)
    have hz_out : z ∉ evenUnitIntervals := hIoo12_compl hz
    rw [Set.mem_ofPred_eq, hval_form z, Set.indicator_of_notMem hz_out]
    norm_num

/-- The four-set half-line family $((-\infty, 0), [0, \infty), (-\infty, 1), [1, \infty))$ on
$\mathbb{R}$, satisfying $\sum_{i=1}^4 \mathbf{1}_{A_i} = 2$ everywhere while admitting non-diagonal
shifts $(t, t, 0, 0) \in \mathcal{D}(A_1, A_2, A_3, A_4) \setminus \Delta_4$ arbitrarily close to
$0$. -/
def fourHalfLinesFamily : Fin 4 → Set ℝ :=
  ![Set.Iio (0 : ℝ), Set.Ici (0 : ℝ), Set.Iio (1 : ℝ), Set.Ici (1 : ℝ)]

/-- Explicit equational unfolding of `fourHalfLinesFamily`. -/
lemma fourHalfLinesFamily_def :
    fourHalfLinesFamily =
      ![Set.Iio (0 : ℝ), Set.Ici (0 : ℝ), Set.Iio (1 : ℝ), Set.Ici (1 : ℝ)] := by
  rfl

@[simp]
lemma fourHalfLinesFamily_zero : fourHalfLinesFamily 0 = Set.Iio (0 : ℝ) := by
  rfl

@[simp]
lemma fourHalfLinesFamily_one : fourHalfLinesFamily 1 = Set.Ici (0 : ℝ) := by
  rfl

@[simp]
lemma fourHalfLinesFamily_two : fourHalfLinesFamily 2 = Set.Iio (1 : ℝ) := by
  rfl

@[simp]
lemma fourHalfLinesFamily_three : fourHalfLinesFamily 3 = Set.Ici (1 : ℝ) := by
  rfl

/-- Sharpness of $\mathcal{D}(A_1,\dots,A_k) = \Delta_k + (\{0\} \times \mathcal{D}(A_2,\dots,A_k))$
near the origin for `fourHalfLinesFamily`: every set has the Baire property, is neither meager nor
comeager, and has isolated boundary points; $\sum_{i=1}^4 \mathbf{1}_{A_i} = 2$ pointwise so
$\Delta_4 \subseteq \mathcal{D}(A_1, A_2, A_3, A_4)$; yet $(t, t, 0, 0) \in
\mathcal{D}(A_1, A_2, A_3, A_4) \setminus \Delta_4$ for all $t \neq 0$, so no neighborhood $U$ of
$0 \in \mathbb{R}^4$ satisfies $\mathcal{D}(A_1, A_2, A_3, A_4) \cap U = \Delta_4 \cap U$. -/
theorem fourHalfLinesFamily_sharpness :
    (∀ i, BaireMeasurableSet (fourHalfLinesFamily i)) ∧
      (∀ i, ¬ IsMeagre (fourHalfLinesFamily i)) ∧
      (∀ i, fourHalfLinesFamily i ∉ residual ℝ) ∧
      (∀ i, derivedSet (frontier (fourHalfLinesFamily i)) = ∅) ∧
      ((fun z ↦ ∑ i, (fourHalfLinesFamily i).indicator (1 : ℝ → ℝ) z) = fun _ ↦ (2 : ℝ)) ∧
      principalDiag ℝ 4 ⊆ meagreRelSet fourHalfLinesFamily ∧
      (∀ t : ℝ, t ≠ 0 →
        ![t, t, 0, 0] ∈ meagreRelSet fourHalfLinesFamily \ principalDiag ℝ 4) ∧
      ¬ ∃ U ∈ 𝓝 (0 : Fin 4 → ℝ),
        meagreRelSet fourHalfLinesFamily ∩ U = principalDiag ℝ 4 ∩ U := by
  obtain ⟨hb0, hm0, hr0, hd0⟩ := baire_and_nondeg_and_isolated_frontier_Iio 0
  obtain ⟨hb1, hm1, hr1, hd1⟩ := baire_and_nondeg_and_isolated_frontier_Ici 0
  obtain ⟨hb2, hm2, hr2, hd2⟩ := baire_and_nondeg_and_isolated_frontier_Iio 1
  obtain ⟨hb3, hm3, hr3, hd3⟩ := baire_and_nondeg_and_isolated_frontier_Ici 1
  have hbm : ∀ i, BaireMeasurableSet (fourHalfLinesFamily i) :=
    fun | 0 => hb0 | 1 => hb1 | 2 => hb2 | 3 => hb3
  have hnotM : ∀ i, ¬ IsMeagre (fourHalfLinesFamily i) :=
    fun | 0 => hm0 | 1 => hm1 | 2 => hm2 | 3 => hm3
  have hnotR : ∀ i, fourHalfLinesFamily i ∉ residual ℝ :=
    fun | 0 => hr0 | 1 => hr1 | 2 => hr2 | 3 => hr3
  have hiso : ∀ i, derivedSet (frontier (fourHalfLinesFamily i)) = ∅ :=
    fun | 0 => hd0 | 1 => hd1 | 2 => hd2 | 3 => hd3
  have hsum : (fun z ↦ ∑ i, (fourHalfLinesFamily i).indicator (1 : ℝ → ℝ) z) =
      fun _ ↦ (2 : ℝ) := by
    ext z
    rw [Fin.sum_univ_four, fourHalfLinesFamily_zero, fourHalfLinesFamily_one,
      fourHalfLinesFamily_two, fourHalfLinesFamily_three]
    linarith [indicator_Iio_add_Ici_zero 0 z, indicator_Iio_add_Ici_zero 1 z]
  have hE2 : ∃ h : ℕ, 1 ≤ h ∧ h ≤ 4 - 1 ∧
      (fun z ↦ ∑ i, (fourHalfLinesFamily i).indicator (1 : ℝ → ℝ) z) =ᵇ (fun _ ↦ (h : ℝ)) :=
    ⟨2, by decide, by decide, Eventually.of_forall (congrFun hsum)⟩
  have hdiag : principalDiag ℝ 4 ⊆ meagreRelSet fourHalfLinesFamily :=
    ((meagreRelSet_isolated_frontier_tfae (by decide : 2 ≤ 4) hnotM hnotR hiso).out 2 5).mp hE2
  have hmem_diff : ∀ t : ℝ, t ≠ 0 →
      ![t, t, 0, 0] ∈ meagreRelSet fourHalfLinesFamily \ principalDiag ℝ 4 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [mem_meagreRelSet_iff]
      refine Eventually.of_forall fun z ↦ ?_
      dsimp only
      rw [Fin.sum_univ_four, congrFun hsum z]
      simp only [fourHalfLinesFamily_zero, fourHalfLinesFamily_one, fourHalfLinesFamily_two,
        fourHalfLinesFamily_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, add_singleton_zero]
      linarith [indicator_Iio_add_Ici 0 t z, indicator_Iio_add_Ici_zero 1 z]
    · rw [mem_principalDiag_iff]
      rintro ⟨c, hc⟩
      exact ht ((congrFun hc 0).symm.trans (congrFun hc 2))
  refine ⟨hbm, hnotM, hnotR, hiso, hsum, hdiag, hmem_diff, ?_⟩
  rintro ⟨U, hU, heqU⟩
  let ψ : ℝ → Fin 4 → ℝ := fun t ↦ ![t, t, 0, 0]
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hψ0 : ψ 0 = 0 := by ext i; fin_cases i <;> rfl
  rcases Metric.mem_nhds_iff.mp (hψ_cont.continuousAt.preimage_mem_nhds (hψ0 ▸ hU)) with
    ⟨δ, hδ, hball⟩
  have hmem_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have hht := hmem_diff (δ / 2) (half_pos hδ).ne'
  have hinL : ψ (δ / 2) ∈ meagreRelSet fourHalfLinesFamily ∩ U := ⟨hht.1, hball hmem_ball⟩
  rw [heqU] at hinL
  exact hht.2 hinL.1

end SharpnessCounterexamples

end Papers.arxiv_2607_23113

end
