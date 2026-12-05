module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Conductance
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic

import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-of-Graphs Conductance Transfer and Erratum E1

This module formalizes the sum-of-graphs conductance transfer lemma (`lem:sum_graph_conductance`),
including the fixed-set conductance lower bound (`sum_graph_conductance_set`), the sharp
common-root repair (`sum_graph_conductance_common_root`), and Erratum E1
(`sum_graph_conductance_erratum_E1_counterexample`, `not_sum_graph_conductance_bottleneckRatio`),
together with helper lemmas for stationary measures, edge flows, scalar rescaling, and sums of
conductance networks (`totalConductance_pos_of_sum_pos`, `vertexConductance_sum`,
`totalConductance_sum`).

## Source correspondence

From `appendix/aoar_vgb.tex` (`arXiv:2606.28301v1`):
- `\label{lem:sum_graph_conductance}` (Erratum E1 & common-root repair):
  `sum_graph_conductance_set`, `sum_graph_conductance_common_root`,
  `sum_graph_conductance_erratum_E1_counterexample`, `not_sum_graph_conductance_bottleneckRatio`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### 1. Conductance of a Sum of Weighted Graphs and Erratum E1 -/

section SumGraphConductance

theorem conductance_stationary_real_singleton {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {c : S → S → ℝ≥0}
    (htot : 0 < ProbabilityTheory.totalConductance c) (z : S) :
    ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real {z} =
      ProbabilityTheory.vertexConductance c z / ProbabilityTheory.totalConductance c := by
  rw [Measure.real_def, smul_apply, smul_eq_mul,
    ProbabilityTheory.conductanceMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal htot.le,
    ENNReal.toReal_ofReal (ProbabilityTheory.vertexConductance_nonneg c z), inv_mul_eq_div]

theorem conductance_stationary_real_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {c : S → S → ℝ≥0}
    (htot : 0 < ProbabilityTheory.totalConductance c)
    (A : Set S) [DecidablePred (· ∈ A)] :
    ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real A =
      (∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c z) /
        ProbabilityTheory.totalConductance c := by
  have _ : IsProbabilityMeasure
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c) :=
    ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have hA_eq : A = (Finset.univ.filter (· ∈ A) : Set S) := by ext z; simp
  conv_lhs => rw [hA_eq]
  rw [← MeasureTheory.sum_measureReal_singleton]
  simp_rw [conductance_stationary_real_singleton htot, ← Finset.sum_div]

theorem conductance_flow_pt {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {c : S → S → ℝ≥0}
    (htot : 0 < ProbabilityTheory.totalConductance c) (z u : S) :
    ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c).real {z} *
      (ProbabilityTheory.conductanceKernel c z).real {u} =
        (c z u : ℝ) / ProbabilityTheory.totalConductance c := by
  rw [conductance_stationary_real_singleton htot z]
  by_cases hdeg : ProbabilityTheory.vertexConductance c z = 0
  · have hc0 : c z u = 0 := (ProbabilityTheory.vertexConductance_eq_zero_iff c z).mp hdeg u
    rw [hdeg, zero_div, zero_mul, hc0, NNReal.coe_zero, zero_div]
  · have hpos := lt_of_le_of_ne (ProbabilityTheory.vertexConductance_nonneg c z) (Ne.symm hdeg)
    rw [ProbabilityTheory.conductanceKernel_real_singleton_of_pos hpos u]
    field_simp [hdeg, htot.ne']

theorem conductance_conductanceRatio_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {c : S → S → ℝ≥0}
    (htot : 0 < ProbabilityTheory.totalConductance c)
    (A : Set S) [DecidablePred (· ∈ A)] :
    (ProbabilityTheory.conductanceKernel c).conductanceRatio
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
          ProbabilityTheory.conductanceMeasure c) A =
      (∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ)) /
        (∑ z ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c z) := by
  rw [ProbabilityTheory.Kernel.conductanceRatio_def, ProbabilityTheory.Kernel.edgeFlow_def,
    conductance_stationary_real_eq htot A]
  have hflow : (∑ z : S, ∑ u : S, A.indicator (fun z ↦ Aᶜ.indicator (fun u ↦
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
          ProbabilityTheory.conductanceMeasure c).real {z} *
          (ProbabilityTheory.conductanceKernel c z).real {u}) u) z) =
      (∑ z ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ)) /
        ProbabilityTheory.totalConductance c := by
    have hterm : ∀ z : S, (∑ u : S, A.indicator (fun z ↦ Aᶜ.indicator (fun u ↦
          ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
            ProbabilityTheory.conductanceMeasure c).real {z} *
            (ProbabilityTheory.conductanceKernel c z).real {u}) u) z) =
        if z ∈ A then ∑ u ∈ Finset.univ.filter (· ∉ A),
          (c z u : ℝ) / ProbabilityTheory.totalConductance c else 0 := fun z ↦ by
      by_cases hz : z ∈ A
      · simp only [hz, Set.indicator_of_mem, ↓reduceIte, Set.indicator_apply, Set.mem_compl_iff]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ ↦ conductance_flow_pt htot z u
      · simp [hz]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_div]
  rw [hflow, div_div_div_cancel_right₀ htot.ne']

theorem totalConductance_pos_of_sum_pos {S : Type*} [Fintype S]
    {c : S → S → ℝ≥0} {F : Finset S}
    (hF : 0 < ∑ x ∈ F, ProbabilityTheory.vertexConductance c x) :
    0 < ProbabilityTheory.totalConductance c :=
  ProbabilityTheory.totalConductance_def c ▸ lt_of_lt_of_le hF
    (Finset.sum_le_univ_sum_of_nonneg (ProbabilityTheory.vertexConductance_nonneg c))

theorem vertexConductance_sum {ι S : Type*} [Fintype ι] [Fintype S]
    (c : ι → S → S → ℝ≥0) (x : S) :
    ProbabilityTheory.vertexConductance (fun u v ↦ ∑ i : ι, c i u v) x =
      ∑ i : ι, ProbabilityTheory.vertexConductance (c i) x := by
  simp only [ProbabilityTheory.vertexConductance_def, NNReal.coe_sum]; exact Finset.sum_comm

theorem totalConductance_sum {ι S : Type*} [Fintype ι] [Fintype S]
    (c : ι → S → S → ℝ≥0) :
    ProbabilityTheory.totalConductance (fun u v ↦ ∑ i : ι, c i u v) =
      ∑ i : ι, ProbabilityTheory.totalConductance (c i) := by
  simp only [ProbabilityTheory.totalConductance_def, vertexConductance_sum]; exact Finset.sum_comm

theorem isConductanceNetwork_sum {ι S : Type*} [Fintype ι] (c : ι → S → S → ℝ≥0)
    (hc : ∀ i, ProbabilityTheory.IsConductanceNetwork (c i)) :
    ProbabilityTheory.IsConductanceNetwork (fun u v ↦ ∑ i, c i u v) :=
  (ProbabilityTheory.isConductanceNetwork_iff).mpr
    fun u v ↦ Finset.sum_congr rfl fun i _ ↦ (hc i).symm u v

theorem conductanceKernel_smul_eq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (c : S → S → ℝ≥0) {a : ℝ≥0} (ha : 0 < a) :
    ProbabilityTheory.conductanceKernel (fun u v ↦ a * c u v) =
      ProbabilityTheory.conductanceKernel c := by
  ext1 x; apply Measure.ext_iff_singleton.mpr; intro y
  have hdeg : ProbabilityTheory.vertexConductance (fun u v ↦ a * c u v) x =
      (a : ℝ) * ProbabilityTheory.vertexConductance c x := by
    simp only [ProbabilityTheory.vertexConductance_def, NNReal.coe_mul, ← Finset.mul_sum]
  by_cases hx : ProbabilityTheory.vertexConductance c x = 0
  · rw [ProbabilityTheory.conductanceKernel_apply_of_eq_zero (by rw [hdeg, hx, mul_zero]),
      ProbabilityTheory.conductanceKernel_apply_of_eq_zero hx]
  · have hpos := lt_of_le_of_ne (ProbabilityTheory.vertexConductance_nonneg c x) (Ne.symm hx)
    have hpos' : 0 < ProbabilityTheory.vertexConductance (fun u v ↦ a * c u v) x := by
      rw [hdeg]; exact mul_pos (NNReal.coe_pos.mpr ha) hpos
    rw [ProbabilityTheory.conductanceKernel_apply_singleton_of_pos hpos' y,
      ProbabilityTheory.conductanceKernel_apply_singleton_of_pos hpos y,
      hdeg, NNReal.coe_mul, mul_div_mul_left _ _ (NNReal.coe_ne_zero.mpr ha.ne')]

theorem conductanceStationary_smul_eq {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (c : S → S → ℝ≥0) {a : ℝ≥0} (ha : 0 < a)
    (htot : 0 < ProbabilityTheory.totalConductance c) :
    ((ENNReal.ofReal (ProbabilityTheory.totalConductance (fun u v ↦ a * c u v)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (fun u v ↦ a * c u v)) =
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c) := by
  have hdeg : ∀ z, ProbabilityTheory.vertexConductance (fun u v ↦ a * c u v) z =
      (a : ℝ) * ProbabilityTheory.vertexConductance c z := fun z ↦ by
    simp only [ProbabilityTheory.vertexConductance_def, NNReal.coe_mul, ← Finset.mul_sum]
  have htot' : ProbabilityTheory.totalConductance (fun u v ↦ a * c u v) =
      (a : ℝ) * ProbabilityTheory.totalConductance c := by
    simp only [ProbabilityTheory.totalConductance_def, hdeg, ← Finset.mul_sum]
  have htot_pos' : 0 < ProbabilityTheory.totalConductance (fun u v ↦ a * c u v) := by
    rw [htot']; exact mul_pos (NNReal.coe_pos.mpr ha) htot
  have _ := ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure
    htot_pos'
  have _ := ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  apply Measure.ext_iff_singleton.mpr; intro z
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {z})]
  conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ {z})]
  simp_rw [← Measure.real_def]
  rw [conductance_stationary_real_singleton htot_pos' z,
    conductance_stationary_real_singleton htot z, hdeg z, htot',
    mul_div_mul_left _ _ (NNReal.coe_ne_zero.mpr ha.ne')]

/-- **Fixed-set conductance lower bound for sums of weighted graphs** (`lem:sum_graph_conductance`,
sound set-wise statement): if a cut `A` has positive total volume under `c_sum := ∑ i, c i` and
every summand `c i` with positive volume on `A` has conductance ratio at least `c_min` on `A`,
then the sum network has conductance ratio at least `c_min` on `A`. -/
theorem sum_graph_conductance_set {ι S : Type*} [Fintype ι] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (c : ι → S → S → ℝ≥0) (A : Set S) [DecidablePred (· ∈ A)] {c_min : ℝ}
    (hA_pos : 0 < ∑ x ∈ Finset.univ.filter (· ∈ A),
      ProbabilityTheory.vertexConductance (fun u v ↦ ∑ i, c i u v) x)
    (h_comp : ∀ i : ι,
      0 < ∑ x ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance (c i) x →
      c_min ≤ (ProbabilityTheory.conductanceKernel (c i)).conductanceRatio
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance (c i)))⁻¹ •
          ProbabilityTheory.conductanceMeasure (c i)) A) :
    c_min ≤ (ProbabilityTheory.conductanceKernel (fun u v ↦ ∑ i, c i u v)).conductanceRatio
      ((ENNReal.ofReal
        (ProbabilityTheory.totalConductance (fun u v ↦ ∑ i, c i u v)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (fun u v ↦ ∑ i, c i u v)) A := by
  let c_sum : S → S → ℝ≥0 := fun u v ↦ ∑ i, c i u v
  rw [conductance_conductanceRatio_eq (totalConductance_pos_of_sum_pos hA_pos) A,
    le_div_iff₀ hA_pos]
  have hi_le : ∀ i : ι,
      c_min * (∑ x ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance (c i) x) ≤
      ∑ x ∈ Finset.univ.filter (· ∈ A), ∑ u ∈ Finset.univ.filter (· ∉ A),
        (c i x u : ℝ) := fun i ↦ by
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance (c i) x :=
      Finset.sum_nonneg fun x _ ↦ ProbabilityTheory.vertexConductance_nonneg (c i) x
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
    · have hcr := h_comp i hpos
      rwa [conductance_conductanceRatio_eq (totalConductance_pos_of_sum_pos hpos) A,
        le_div_iff₀ hpos] at hcr
  calc c_min * (∑ x ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance c_sum x)
      = ∑ i : ι, c_min * ∑ x ∈ Finset.univ.filter (· ∈ A),
          ProbabilityTheory.vertexConductance (c i) x := by
        simp_rw [c_sum, vertexConductance_sum]; rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ i : ι, ∑ x ∈ Finset.univ.filter (· ∈ A),
          ∑ u ∈ Finset.univ.filter (· ∉ A), (c i x u : ℝ) := Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = ∑ x ∈ Finset.univ.filter (· ∈ A),
          ∑ u ∈ Finset.univ.filter (· ∉ A), (c_sum x u : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ by simp only [c_sum, NNReal.coe_sum]

/-- **Sharp common-root global repair of `lem:sum_graph_conductance`**: if `c i` are conductance
networks on finite `S` with `0 < totalConductance (∑ i, c i)` and there exists a common vertex
`x₀ : S` such that every subset `A` avoiding `x₀` satisfies `c_min ≤ Φ_{c i}(A)` for each
positive-volume component `c i` (and `c_min ≤ 1`), then `c_min ≤ Φ_*(∑ i, c i)`. -/
theorem sum_graph_conductance_common_root {ι S : Type*} [Fintype ι] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (c : ι → S → S → ℝ≥0) (hc : ∀ i, ProbabilityTheory.IsConductanceNetwork (c i))
    {c_min : ℝ} (hc_le : c_min ≤ 1)
    (htot : 0 < ProbabilityTheory.totalConductance (fun u v ↦ ∑ i, c i u v))
    (x₀ : S)
    (h_avoid : ∀ (A : Set S) [DecidablePred (· ∈ A)], x₀ ∉ A →
      0 < ∑ x ∈ Finset.univ.filter (· ∈ A),
        ProbabilityTheory.vertexConductance (fun u v ↦ ∑ i, c i u v) x →
      ∀ i : ι,
        0 < ∑ x ∈ Finset.univ.filter (· ∈ A), ProbabilityTheory.vertexConductance (c i) x →
        c_min ≤ (ProbabilityTheory.conductanceKernel (c i)).conductanceRatio
          ((ENNReal.ofReal (ProbabilityTheory.totalConductance (c i)))⁻¹ •
            ProbabilityTheory.conductanceMeasure (c i)) A) :
    c_min ≤ (ProbabilityTheory.conductanceKernel (fun u v ↦ ∑ i, c i u v)).bottleneckRatio
      ((ENNReal.ofReal
        (ProbabilityTheory.totalConductance (fun u v ↦ ∑ i, c i u v)))⁻¹ •
        ProbabilityTheory.conductanceMeasure (fun u v ↦ ∑ i, c i u v)) := by
  classical
  let c_sum : S → S → ℝ≥0 := fun u v ↦ ∑ i, c i u v
  let K := ProbabilityTheory.conductanceKernel c_sum
  let μ := (ENNReal.ofReal (ProbabilityTheory.totalConductance c_sum))⁻¹ •
    ProbabilityTheory.conductanceMeasure c_sum
  have _ := ProbabilityTheory.isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot
  have hinv := ProbabilityTheory.invariant_conductanceKernel_normalized
    (isConductanceNetwork_sum c hc)
  by_cases hne : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ :=
      ProbabilityTheory.Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio K μ hne
    rw [← hEq]
    have hvol : ∀ (B : Set S) [DecidablePred (· ∈ B)], 0 < μ.real B →
        0 < ∑ z ∈ Finset.univ.filter (· ∈ B), ProbabilityTheory.vertexConductance c_sum z :=
      fun B _ hB ↦ by
        rwa [conductance_stationary_real_eq htot B, div_pos_iff_of_pos_right htot] at hB
    by_cases hx₀ : x₀ ∈ A
    · have hcompl : μ.real Aᶜ = 1 - μ.real A := by
        rw [MeasureTheory.measureReal_compl (MeasurableSet.of_discrete (s := A)), probReal_univ]
      have hAc_ge : μ.real A ≤ μ.real Aᶜ := by linarith
      have hratio_le : K.conductanceRatio μ Aᶜ ≤ K.conductanceRatio μ A := by
        rw [ProbabilityTheory.Kernel.conductanceRatio_def,
          ProbabilityTheory.Kernel.conductanceRatio_def, compl_compl, ← hinv.edgeFlow_compl_eq A]
        exact div_le_div_of_nonneg_left (ProbabilityTheory.Kernel.edgeFlow_nonneg K μ A Aᶜ)
          hA₀ hAc_ge
      have hAc_pos := hvol Aᶜ (lt_of_lt_of_le hA₀ hAc_ge)
      exact (sum_graph_conductance_set c Aᶜ hAc_pos (h_avoid Aᶜ (by simp [hx₀]) hAc_pos)).trans
        hratio_le
    · exact sum_graph_conductance_set c A (hvol A hA₀) (h_avoid A hx₀ (hvol A hA₀))
  · rw [ProbabilityTheory.Kernel.bottleneckRatio_def K μ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact hc_le

/-- First `Fin 4` weighted graph for Erratum E1 (`(0,1)=100, (0,2)=1, (2,3)=1`). -/
noncomputable def erratumE1Graph1 (x y : Fin 4) : ℝ≥0 :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 100
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1
  else if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 1 else 0

theorem erratumE1Graph1_def (x y : Fin 4) :
    erratumE1Graph1 x y =
      if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 100
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1
      else if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 1 else 0 := by rfl

/-- Second `Fin 4` weighted graph for Erratum E1 (`(2,3)=100, (0,2)=1, (0,1)=1`). -/
noncomputable def erratumE1Graph2 (x y : Fin 4) : ℝ≥0 :=
  if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 100
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1
  else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0

theorem erratumE1Graph2_def (x y : Fin 4) :
    erratumE1Graph2 x y =
      if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 100
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1
      else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0 := by rfl

private def e1Nat1 (x y : Fin 4) : ℕ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 100
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1
  else if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 1 else 0

private def e1Nat2 (x y : Fin 4) : ℕ :=
  if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 100
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1
  else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0

private lemma erratumE1Graph1_coe (x y : Fin 4) :
    (erratumE1Graph1 x y : ℝ) = (e1Nat1 x y : ℝ) := by
  rw [erratumE1Graph1_def]; fin_cases x <;> fin_cases y <;> norm_num [e1Nat1]

private lemma erratumE1Graph2_coe (x y : Fin 4) :
    (erratumE1Graph2 x y : ℝ) = (e1Nat2 x y : ℝ) := by
  rw [erratumE1Graph2_def]; fin_cases x <;> fin_cases y <;> norm_num [e1Nat2]

private lemma bottleneckRatio_ge_of_nat_check {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : S → S → ℝ≥0) (w : S → S → ℕ)
    (hcw : ∀ x y, (c x y : ℝ) = (w x y : ℝ)) {a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (htot : 0 < ProbabilityTheory.totalConductance c)
    (hcut : ∀ F : Finset S,
      0 < (∑ x ∈ F, ∑ y : S, w x y) → 2 * (∑ x ∈ F, ∑ y : S, w x y) ≤ (∑ x : S, ∑ y : S, w x y) →
      a * (∑ x ∈ F, ∑ y : S, w x y) ≤ b * ∑ x ∈ F, ∑ y ∈ Finset.univ \ F, w x y) :
    (a : ℝ) / (b : ℝ) ≤ (ProbabilityTheory.conductanceKernel c).bottleneckRatio
      ((ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
        ProbabilityTheory.conductanceMeasure c) := by
  classical
  let K := ProbabilityTheory.conductanceKernel c
  let μ := (ENNReal.ofReal (ProbabilityTheory.totalConductance c))⁻¹ •
    ProbabilityTheory.conductanceMeasure c
  by_cases hne : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2}.Nonempty
  · obtain ⟨A, ⟨hA₀, hA₁⟩, hEq⟩ :=
      ProbabilityTheory.Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio K μ hne
    rw [← hEq, conductance_conductanceRatio_eq htot A]
    let F : Finset S := Finset.univ.filter (· ∈ A)
    have hvol_eq : ∑ z ∈ F, ProbabilityTheory.vertexConductance c z =
        ((∑ x ∈ F, ∑ y : S, w x y : ℕ) : ℝ) := by
      simp only [ProbabilityTheory.vertexConductance_def, hcw, Nat.cast_sum]
    have htot_eq : ProbabilityTheory.totalConductance c = ((∑ x : S, ∑ y : S, w x y : ℕ) : ℝ) := by
      simp only [ProbabilityTheory.totalConductance_eq_sum_sum, hcw, Nat.cast_sum]
    have hvol_posN : 0 < ∑ x ∈ F, ∑ y : S, w x y := by
      rw [conductance_stationary_real_eq htot A, div_pos_iff_of_pos_right htot] at hA₀
      exact Nat.cast_pos.mp (hvol_eq ▸ hA₀)
    have h2vol_le : 2 * ∑ x ∈ F, ∑ y : S, w x y ≤ ∑ x : S, ∑ y : S, w x y := by
      rw [conductance_stationary_real_eq htot A, div_le_iff₀ htot] at hA₁
      change ∑ z ∈ F, ProbabilityTheory.vertexConductance c z ≤
        1 / 2 * ProbabilityTheory.totalConductance c at hA₁
      rw [hvol_eq, htot_eq] at hA₁
      exact Nat.cast_le (α := ℝ).mp (by push_cast at hA₁ ⊢; linarith)
    have hcut_eq : ∑ z ∈ F, ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ) =
        ((∑ x ∈ F, ∑ y ∈ Finset.univ \ F, w x y : ℕ) : ℝ) := by
      rw [show Finset.univ.filter (· ∉ A) = Finset.univ \ F from by ext u; simp [F]]
      simp only [hcw, Nat.cast_sum]
    have hR : (a : ℝ) * (∑ z ∈ F, ProbabilityTheory.vertexConductance c z) ≤
        (b : ℝ) * (∑ z ∈ F, ∑ u ∈ Finset.univ.filter (· ∉ A), (c z u : ℝ)) := by
      rw [hvol_eq, hcut_eq]; exact_mod_cast hcut F hvol_posN h2vol_le
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (hvol_eq ▸ Nat.cast_pos.mpr hvol_posN)]
    exact hR.trans_eq (mul_comm _ _)
  · rw [ProbabilityTheory.Kernel.bottleneckRatio_def K μ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact (div_le_one (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast hab)

private lemma fin4_isIrreducible_of_path (c : Fin 4 → Fin 4 → ℝ≥0)
    (hdeg : ∀ x : Fin 4, 0 < ProbabilityTheory.vertexConductance c x)
    (h10 : 0 < c 1 0) (h01 : 0 < c 0 1) (h02 : 0 < c 0 2)
    (h20 : 0 < c 2 0) (h23 : 0 < c 2 3) (h32 : 0 < c 3 2) :
    (ProbabilityTheory.conductanceKernel c).IsIrreducible Measure.count := by
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  have reach : ∀ {x y : Fin 4}, 0 < c x y → (ProbabilityTheory.conductanceKernel c).Reaches x y :=
    fun {x y} hxy ↦ ProbabilityTheory.Kernel.reaches_of_pos (by
      rw [ProbabilityTheory.conductanceKernel_apply_singleton_of_pos (hdeg x) y, ENNReal.ofReal_pos]
      exact div_pos (NNReal.coe_pos.mpr hxy) (hdeg x))
  have r10 := reach h10; have r01 := reach h01; have r02 := reach h02
  have r20 := reach h20; have r23 := reach h23; have r32 := reach h32
  intro x y; fin_cases x <;> fin_cases y <;> first
    | exact .refl _ | exact r01 | exact r02 | exact r10 | exact r20 | exact r23 | exact r32
    | exact r02.trans r23 | exact r10.trans r02 | exact (r10.trans r02).trans r23
    | exact r20.trans r01 | exact r32.trans r20 | exact (r32.trans r20).trans r01

/-- **Erratum E1 (`lem:sum_graph_conductance`, `appendix/aoar_vgb.tex:757-795`)**:
`erratumE1Graph1` and `erratumE1Graph2` are connected (irreducible) conductance networks on
`Fin 4` each having bottleneck conductance at least `1 / 3`, yet their sum `erratumE1Graph1 +
erratumE1Graph2` has bottleneck conductance at most `1 / 102 < 1 / 3` (attained on `{0, 1}`,
which has stationary mass `1 / 2` in the sum while having mass `201 / 204 > 1 / 2` in
`erratumE1Graph1`). -/
theorem sum_graph_conductance_erratum_E1_counterexample :
    let G₁ := erratumE1Graph1
    let G₂ := erratumE1Graph2
    let G_sum : Fin 4 → Fin 4 → ℝ≥0 := fun u v ↦ G₁ u v + G₂ u v
    let μ₁ := (ENNReal.ofReal (ProbabilityTheory.totalConductance G₁))⁻¹ •
      ProbabilityTheory.conductanceMeasure G₁
    let μ₂ := (ENNReal.ofReal (ProbabilityTheory.totalConductance G₂))⁻¹ •
      ProbabilityTheory.conductanceMeasure G₂
    let μ_sum := (ENNReal.ofReal (ProbabilityTheory.totalConductance G_sum))⁻¹ •
      ProbabilityTheory.conductanceMeasure G_sum
    ProbabilityTheory.IsConductanceNetwork G₁ ∧
    ProbabilityTheory.IsConductanceNetwork G₂ ∧
    (ProbabilityTheory.conductanceKernel G₁).IsIrreducible Measure.count ∧
    (ProbabilityTheory.conductanceKernel G₂).IsIrreducible Measure.count ∧
    0 < ProbabilityTheory.totalConductance G₁ ∧
    0 < ProbabilityTheory.totalConductance G₂ ∧
    0 < ProbabilityTheory.totalConductance G_sum ∧
    (1 / 3 : ℝ) ≤ (ProbabilityTheory.conductanceKernel G₁).bottleneckRatio μ₁ ∧
    (1 / 3 : ℝ) ≤ (ProbabilityTheory.conductanceKernel G₂).bottleneckRatio μ₂ ∧
    (ProbabilityTheory.conductanceKernel G_sum).bottleneckRatio μ_sum ≤ (1 / 102 : ℝ) ∧
    (1 / 102 : ℝ) < (1 / 3 : ℝ) := by
  intro G₁ G₂ G_sum μ₁ μ₂ μ_sum
  have hc1 : ProbabilityTheory.IsConductanceNetwork G₁ :=
    (ProbabilityTheory.isConductanceNetwork_iff).mpr fun x y ↦ by
      fin_cases x <;> fin_cases y <;> simp [G₁, erratumE1Graph1_def]
  have hc2 : ProbabilityTheory.IsConductanceNetwork G₂ :=
    (ProbabilityTheory.isConductanceNetwork_iff).mpr fun x y ↦ by
      fin_cases x <;> fin_cases y <;> simp [G₂, erratumE1Graph2_def]
  have hdeg1 : ∀ x : Fin 4, 0 < ProbabilityTheory.vertexConductance G₁ x := fun x ↦ by
    simp only [G₁, ProbabilityTheory.vertexConductance_def, erratumE1Graph1_coe]
    exact_mod_cast (by revert x; decide : ∀ x : Fin 4, 0 < ∑ y : Fin 4, e1Nat1 x y) x
  have hdeg2 : ∀ x : Fin 4, 0 < ProbabilityTheory.vertexConductance G₂ x := fun x ↦ by
    simp only [G₂, ProbabilityTheory.vertexConductance_def, erratumE1Graph2_coe]
    exact_mod_cast (by revert x; decide : ∀ x : Fin 4, 0 < ∑ y : Fin 4, e1Nat2 x y) x
  have htot1 : 0 < ProbabilityTheory.totalConductance G₁ :=
    ProbabilityTheory.totalConductance_def G₁ ▸
      Finset.sum_pos (fun x _ ↦ hdeg1 x) Finset.univ_nonempty
  have htot2 : 0 < ProbabilityTheory.totalConductance G₂ :=
    ProbabilityTheory.totalConductance_def G₂ ▸
      Finset.sum_pos (fun x _ ↦ hdeg2 x) Finset.univ_nonempty
  have htot_sum : 0 < ProbabilityTheory.totalConductance G_sum := by
    have hsum : ProbabilityTheory.totalConductance G_sum =
        ProbabilityTheory.totalConductance G₁ + ProbabilityTheory.totalConductance G₂ := by
      simp only [ProbabilityTheory.totalConductance_eq_sum_sum, G_sum, NNReal.coe_add,
        Finset.sum_add_distrib]
    linarith
  have hirr1 : (ProbabilityTheory.conductanceKernel G₁).IsIrreducible Measure.count :=
    fin4_isIrreducible_of_path G₁ hdeg1
      (by norm_num [G₁, erratumE1Graph1_def]) (by norm_num [G₁, erratumE1Graph1_def])
      (by norm_num [G₁, erratumE1Graph1_def]) (by norm_num [G₁, erratumE1Graph1_def])
      (by norm_num [G₁, erratumE1Graph1_def]) (by norm_num [G₁, erratumE1Graph1_def])
  have hirr2 : (ProbabilityTheory.conductanceKernel G₂).IsIrreducible Measure.count :=
    fin4_isIrreducible_of_path G₂ hdeg2
      (by norm_num [G₂, erratumE1Graph2_def]) (by norm_num [G₂, erratumE1Graph2_def])
      (by norm_num [G₂, erratumE1Graph2_def]) (by norm_num [G₂, erratumE1Graph2_def])
      (by norm_num [G₂, erratumE1Graph2_def]) (by norm_num [G₂, erratumE1Graph2_def])
  have hbot1 : (1 / 3 : ℝ) ≤ (ProbabilityTheory.conductanceKernel G₁).bottleneckRatio μ₁ := by
    simpa using bottleneckRatio_ge_of_nat_check G₁ e1Nat1 erratumE1Graph1_coe
      (a := 1) (b := 3) (by omega) (by omega) htot1 (by decide)
  have hbot2 : (1 / 3 : ℝ) ≤ (ProbabilityTheory.conductanceKernel G₂).bottleneckRatio μ₂ := by
    simpa using bottleneckRatio_ge_of_nat_check G₂ e1Nat2 erratumE1Graph2_coe
      (a := 1) (b := 3) (by omega) (by omega) htot2 (by decide)
  have hbot_sum :
      (ProbabilityTheory.conductanceKernel G_sum).bottleneckRatio μ_sum ≤ (1 / 102 : ℝ) := by
    let A : Set (Fin 4) := {(0 : Fin 4), 1}
    have hA_coe : ∀ x y : Fin 4, (G_sum x y : ℝ) = ((e1Nat1 x y + e1Nat2 x y : ℕ) : ℝ) :=
      fun x y ↦ by dsimp only [G_sum, G₁, G₂]; rw [NNReal.coe_add, erratumE1Graph1_coe,
        erratumE1Graph2_coe, Nat.cast_add]
    have htot_val : ProbabilityTheory.totalConductance G_sum = 408 := by
      simp only [ProbabilityTheory.totalConductance_eq_sum_sum, hA_coe, ← Nat.cast_sum]
      exact_mod_cast (by decide : (∑ x : Fin 4, ∑ y : Fin 4, (e1Nat1 x y + e1Nat2 x y)) = 408)
    have hf : Finset.univ.filter (· ∈ A) = {(0 : Fin 4), 1} := by ext z; simp [A]
    have hvol_val : (∑ z ∈ Finset.univ.filter (· ∈ A),
        ProbabilityTheory.vertexConductance G_sum z) = 204 := by
      simp only [ProbabilityTheory.vertexConductance_def, hA_coe, ← Nat.cast_sum, hf]
      exact_mod_cast (by decide :
        (∑ z ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)), ∑ y : Fin 4, (e1Nat1 z y + e1Nat2 z y)) = 204)
    have hcut_val : (∑ z ∈ Finset.univ.filter (· ∈ A),
        ∑ u ∈ Finset.univ.filter (· ∉ A), (G_sum z u : ℝ)) = 2 := by
      have hc : Finset.univ.filter (· ∉ A) = {(2 : Fin 4), 3} := by ext u; fin_cases u <;> simp [A]
      simp only [hA_coe, ← Nat.cast_sum, hf, hc]
      exact_mod_cast (by decide : (∑ z ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)),
        ∑ u ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)), (e1Nat1 z u + e1Nat2 z u)) = 2)
    have hμA : μ_sum.real A = 1 / 2 := by
      rw [conductance_stationary_real_eq htot_sum A, hvol_val, htot_val]; norm_num
    have hle := ProbabilityTheory.Kernel.bottleneckRatio_le_conductanceRatio
      (ProbabilityTheory.conductanceKernel G_sum) μ_sum (by rw [hμA]; norm_num) (by rw [hμA])
    rw [conductance_conductanceRatio_eq htot_sum A, hcut_val, hvol_val] at hle; linarith
  exact ⟨hc1, hc2, hirr1, hirr2, htot1, htot2, htot_sum, hbot1, hbot2, hbot_sum, by norm_num⟩

/-- Universal negation of the unguarded statement of `lem:sum_graph_conductance`:
`Φ_G ≥ min_r Φ_{G_r}` fails even for `m = 2` irreducible conductance networks on a finite
state space. -/
theorem not_sum_graph_conductance_bottleneckRatio :
    ¬ ∀ (S : Type) [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (m : ℕ) (_hm : 0 < m) (c : Fin m → S → S → ℝ≥0),
      (∀ i, ProbabilityTheory.IsConductanceNetwork (c i)) →
      (∀ i, 0 < ProbabilityTheory.totalConductance (c i)) →
      (∀ i, (ProbabilityTheory.conductanceKernel (c i)).IsIrreducible Measure.count) →
      ∀ c_min : ℝ,
      (∀ i, c_min ≤ (ProbabilityTheory.conductanceKernel (c i)).bottleneckRatio
        ((ENNReal.ofReal (ProbabilityTheory.totalConductance (c i)))⁻¹ •
          ProbabilityTheory.conductanceMeasure (c i))) →
      c_min ≤ (ProbabilityTheory.conductanceKernel (fun u v ↦ ∑ i, c i u v)).bottleneckRatio
        ((ENNReal.ofReal
          (ProbabilityTheory.totalConductance (fun u v ↦ ∑ i, c i u v)))⁻¹ •
          ProbabilityTheory.conductanceMeasure (fun u v ↦ ∑ i, c i u v)) := by
  intro h
  obtain ⟨hc1, hc2, hirr1, hirr2, htot1, htot2, _, hbot1, hbot2, hbot_sum, hlt⟩ :=
    sum_graph_conductance_erratum_E1_counterexample
  let c : Fin 2 → Fin 4 → Fin 4 → ℝ≥0 := fun i ↦ if i = 0 then erratumE1Graph1 else erratumE1Graph2
  have hsum_eq : (fun u v ↦ ∑ i : Fin 2, c i u v) =
      (fun u v ↦ erratumE1Graph1 u v + erratumE1Graph2 u v) := by
    ext u v; simp [c, Fin.sum_univ_two]
  have hres := h (Fin 4) 2 (by omega) c
    (fun i ↦ by fin_cases i <;> [exact hc1; exact hc2])
    (fun i ↦ by fin_cases i <;> [exact htot1; exact htot2])
    (fun i ↦ by fin_cases i <;> [exact hirr1; exact hirr2])
    (1 / 3)
    (fun i ↦ by fin_cases i <;> [exact hbot1; exact hbot2])
  rw [hsum_eq] at hres; linarith

end SumGraphConductance

end Papers.arxiv_2606_28301

end
