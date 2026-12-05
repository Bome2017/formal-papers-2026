/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_24479.Defs

import Mathlib.Probability.Moments.SubGaussian

/-!
# High-Probability Resistance Discrepancy Under i.i.d. Bounded Conductances

Probabilistic concentration of cumulative cycle resistances, normalized resistance-arclength
coordinates, and the combined cycle discrepancy parameter under independent and identically
distributed bounded edge conductances on `[1, κ]`, formalizing Section 4.4 and Appendix A.4 of
Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord Augmentation of Weighted Cycles for
Algebraic Connectivity and Network Coherence* under standard Lean axioms.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Measurability of resistance & discrepancy functionals**: `measurable_edgeRes`,
  `measurable_totalRes`, `measurable_prefixRes`, `measurable_normPrefixRes`,
  `measurable_lStepRes`, `measurable_discrepancyD`, `measurable_relDiscrepancy`,
  `measurable_maxEdgeRes`, `measurable_maxEdgeRatio`, `measurable_discParam`,
  `measurableSet_isBoundedConductance`.
- **i.i.d. bounded-conductance model & product-measure realizability**:
  `IsIIDBoundedConductance`, `isIIDBoundedConductance_def`, `isIIDBoundedConductance_iff`,
  `isIIDBoundedConductance_pi`, `isIIDBoundedConductance_dirac`,
  `IsIIDBoundedConductance.ae_isBoundedConductance`, `IsIIDBoundedConductance.one_le_kappa`,
  `IsIIDBoundedConductance.ae_maxEdgeRatio_le`, `IsIIDBoundedConductance.ae_totalRes_ge`,
  `IsIIDBoundedConductance.measurable_edgeRes`, `IsIIDBoundedConductance.iIndepFun_edgeRes`,
  `IsIIDBoundedConductance.identDistrib_edgeRes`, `IsIIDBoundedConductance.ae_edgeRes_mem_Icc`,
  `expectedEdgeRes`, `expectedEdgeRes_def`, `IsIIDBoundedConductance.integral_edgeRes_eq`.
- **Hoeffding concentration for cumulative & total resistances**:
  `measureReal_abs_lStepRes_sub_gt_le`, `measureReal_abs_lStepRes_sub_gt_le_exp_div_nat`,
  `measureReal_abs_totalRes_sub_gt_le`, `measureReal_exists_abs_lStepRes_sub_gt_le`,
  `discrepancyD_le_of_lStepRes_and_totalRes_close`.
- **High-probability discrepancy, grid spacing & deterministic-regime transfer**:
  `iidDiscrepancyConst`, `iidDiscrepancyConst_def`, `iidDiscrepancyConst_apply`,
  `iidDiscrepancyConst_pos`, `iidDiscrepancyConst_of_one_le`, `measureReal_relDiscrepancy_gt_le`,
  `measureReal_discParam_gt_le`, `exists_discrepancy_iid_kappa`,
  `measureReal_sup_normPrefixRes_sub_gt_le`, `measureReal_exists_normPrefixRes_sub_gt_le`,
  `one_sub_le_measureReal_discParam_le`, `one_sub_le_measureReal_bounded_and_discParam_le`,
  `one_sub_le_measureReal_discParam_le_of_le`, `exists_random_to_det_transfer`.

## Source correspondence

Corresponds to `Manuscript_0521.tex`:
- Section 4.4 (`\label{subsec:probabilistic_discrepancy}`, `\eqref{eq:iid_kappa_assumption}`):
  `IsIIDBoundedConductance`, `isIIDBoundedConductance_pi`,
  `IsIIDBoundedConductance.iIndepFun_edgeRes`, `IsIIDBoundedConductance.identDistrib_edgeRes`,
  `IsIIDBoundedConductance.ae_edgeRes_mem_Icc`, `expectedEdgeRes`.
- Appendix A.4 (`\label{thm:discrepancy_iid_kappa}`, `\eqref{eq:Delta_prob_kappa}`,
  `\eqref{eq:delta_prob_kappa}`): `measureReal_abs_lStepRes_sub_gt_le`,
  `measureReal_abs_totalRes_sub_gt_le`, `iidDiscrepancyConst`, `measureReal_relDiscrepancy_gt_le`,
  `IsIIDBoundedConductance.ae_maxEdgeRatio_le`, `measureReal_discParam_gt_le`,
  `exists_discrepancy_iid_kappa`.
- Appendix A.4 (`\label{cor:grid_spacing_kappa}`): `measureReal_sup_normPrefixRes_sub_gt_le`,
  `measureReal_exists_normPrefixRes_sub_gt_le`.
- Appendix A.4 (`\label{thm:random_to_det_transfer}`, `\eqref{eq:delta_random_event}`):
  `one_sub_le_measureReal_discParam_le`, `one_sub_le_measureReal_bounded_and_discParam_le`,
  `one_sub_le_measureReal_discParam_le_of_le`, `exists_random_to_det_transfer`.

## Formalization notes

None (note that the standing weighted-cycle dimension hypothesis `3 ≤ n` ensures `Real.log n > 0`
so `κ / n ≤ C_κ * √((x + Real.log n) / n)` holds down to `x = 0`).
-/

public section

open ElectricalNetwork Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2605_24479

/-! ### 1. Measurability of Cycle Resistance and Discrepancy Functionals -/

section Measurability

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup' hs fun i ↦ f i ω := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Measurability of the `i`-th native edge resistance `ω ↦ edgeRes (c ω) i`. -/
theorem measurable_edgeRes {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) (i : Fin n) :
    Measurable fun ω ↦ edgeRes (c ω) i := by
  simp_rw [edgeRes_def]
  exact (hc i).inv

/-- Measurability of the total cycle resistance `ω ↦ totalRes (c ω)`. -/
theorem measurable_totalRes {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    Measurable fun ω ↦ totalRes (c ω) := by
  simp_rw [totalRes_def]
  exact Finset.measurable_sum Finset.univ fun s _ ↦ measurable_edgeRes hc s

/-- Measurability of the resistance arclength prefix sum `ω ↦ prefixRes (c ω) i`. -/
theorem measurable_prefixRes {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) (i : ℕ) :
    Measurable fun ω ↦ prefixRes (c ω) i := by
  simp_rw [prefixRes_def]
  split_ifs with hn
  · exact Finset.measurable_sum (Finset.range i) fun k _ ↦
      measurable_edgeRes hc ⟨k % n, Nat.mod_lt k hn⟩
  · exact measurable_const

/-- Measurability of the normalized resistance coordinate `ω ↦ normPrefixRes (c ω) i`. -/
theorem measurable_normPrefixRes {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i)
    (i : ℕ) : Measurable fun ω ↦ normPrefixRes (c ω) i := by
  simp_rw [normPrefixRes_def]
  exact (measurable_prefixRes hc i).div (measurable_totalRes hc)

/-- Measurability of the `ℓ`-step cumulative resistance `ω ↦ lStepRes (c ω) p ℓ`. -/
theorem measurable_lStepRes {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i)
    (p : Fin n) (ℓ : ℕ) : Measurable fun ω ↦ lStepRes (c ω) p ℓ := by
  simp_rw [lStepRes_def]
  exact Finset.measurable_sum (Finset.range ℓ) fun j _ ↦
    measurable_edgeRes hc ⟨(p.val + j) % n, Nat.mod_lt _ p.pos⟩

/-- Measurability of the unnormalized cumulative-resistance discrepancy
`ω ↦ discrepancyD (c ω)`. -/
theorem measurable_discrepancyD {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    Measurable fun ω ↦ discrepancyD (c ω) := by
  simp_rw [discrepancyD_def]
  split_ifs with hn
  · refine measurable_finset_sup' _ fun pl _ ↦ ?_
    exact ((measurable_lStepRes hc pl.1 pl.2).sub
      ((measurable_totalRes hc).const_mul ((pl.2 : ℝ) / (n : ℝ)))).norm
  · exact measurable_const

/-- Measurability of the relative resistance discrepancy `ω ↦ relDiscrepancy (c ω)`. -/
theorem measurable_relDiscrepancy {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    Measurable fun ω ↦ relDiscrepancy (c ω) := by
  simp_rw [relDiscrepancy_def]
  exact (measurable_discrepancyD hc).div (measurable_totalRes hc)

/-- Measurability of the maximum native edge resistance `ω ↦ maxEdgeRes (c ω)`. -/
theorem measurable_maxEdgeRes {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    Measurable fun ω ↦ maxEdgeRes (c ω) := by
  simp_rw [maxEdgeRes_def]
  split_ifs with hn
  · exact measurable_finset_sup' _ fun i _ ↦ measurable_edgeRes hc i
  · exact measurable_const

/-- Measurability of the maximum edge-to-total resistance ratio `ω ↦ maxEdgeRatio (c ω)`. -/
theorem measurable_maxEdgeRatio {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    Measurable fun ω ↦ maxEdgeRatio (c ω) := by
  simp_rw [maxEdgeRatio_def]
  exact (measurable_maxEdgeRes hc).div (measurable_totalRes hc)

/-- Measurability of the combined cycle discrepancy parameter `ω ↦ discParam (c ω)`. -/
theorem measurable_discParam {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    Measurable fun ω ↦ discParam (c ω) := by
  simp_rw [discParam_def]
  exact (measurable_relDiscrepancy hc).add (measurable_maxEdgeRatio hc)

/-- Measurability of the bounded-conductance event `{ω | IsBoundedConductance κ (c ω)}`. -/
theorem measurableSet_isBoundedConductance (κ : ℝ) {c : Ω → Fin n → ℝ}
    (hc : ∀ i, Measurable fun ω ↦ c ω i) :
    MeasurableSet {ω | IsBoundedConductance κ (c ω)} := by
  have heq : {ω | IsBoundedConductance κ (c ω)} = ⋂ i : Fin n, (fun ω ↦ c ω i) ⁻¹' Icc 1 κ := by
    ext ω; simp [isBoundedConductance_iff, mem_Icc]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (hc i) measurableSet_Icc

end Measurability

/-! ### 2. i.i.d. Bounded-Conductance Model and Product-Measure Realizability -/

section IIDModel

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Independent and identically distributed bounded cycle conductances on `[1, κ]`: `P` is a
probability measure under which the edge conductances `ω ↦ c ω i` (`i : Fin n`) are measurable,
mutually independent, identically distributed, and almost surely valued in `[1, κ]`. -/
def IsIIDBoundedConductance (P : Measure Ω) (κ : ℝ) (c : Ω → Fin n → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    iIndepFun (fun i ω ↦ c ω i) P ∧
    (∀ i : Fin n, Measurable fun ω ↦ c ω i) ∧
    (∀ i j : Fin n, IdentDistrib (fun ω ↦ c ω i) (fun ω ↦ c ω j) P P) ∧
    (∀ i : Fin n, ∀ᵐ ω ∂P, c ω i ∈ Icc (1 : ℝ) κ)

/-- Definitional characterization of `IsIIDBoundedConductance`. -/
theorem isIIDBoundedConductance_def (P : Measure Ω) (κ : ℝ) (c : Ω → Fin n → ℝ) :
    IsIIDBoundedConductance P κ c ↔
      IsProbabilityMeasure P ∧
        iIndepFun (fun i ω ↦ c ω i) P ∧
        (∀ i : Fin n, Measurable fun ω ↦ c ω i) ∧
        (∀ i j : Fin n, IdentDistrib (fun ω ↦ c ω i) (fun ω ↦ c ω j) P P) ∧
        (∀ i : Fin n, ∀ᵐ ω ∂P, c ω i ∈ Icc (1 : ℝ) κ) :=
  Iff.rfl

@[simp, grind =]
theorem isIIDBoundedConductance_iff (P : Measure Ω) (κ : ℝ) (c : Ω → Fin n → ℝ) :
    IsIIDBoundedConductance P κ c ↔
      IsProbabilityMeasure P ∧
        iIndepFun (fun i ω ↦ c ω i) P ∧
        (∀ i : Fin n, Measurable fun ω ↦ c ω i) ∧
        (∀ i j : Fin n, IdentDistrib (fun ω ↦ c ω i) (fun ω ↦ c ω j) P P) ∧
        (∀ i : Fin n, ∀ᵐ ω ∂P, c ω i ∈ Icc (1 : ℝ) κ) :=
  Iff.rfl

/-- `P` is a probability measure whenever `IsIIDBoundedConductance P κ c` holds. -/
theorem IsIIDBoundedConductance.isProbabilityMeasure {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) : IsProbabilityMeasure P :=
  (isIIDBoundedConductance_def P κ c |>.mp hc).1

/-- Mutual independence of the cycle edge conductances under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.iIndepFun {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) : iIndepFun (fun i ω ↦ c ω i) P :=
  (isIIDBoundedConductance_def P κ c |>.mp hc).2.1

/-- Coordinatewise measurability of `c` under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.measurable {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i : Fin n) : Measurable fun ω ↦ c ω i :=
  (isIIDBoundedConductance_def P κ c |>.mp hc).2.2.1 i

/-- Identical marginal distributions of `c · i` and `c · j` under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.identDistrib {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i j : Fin n) :
    IdentDistrib (fun ω ↦ c ω i) (fun ω ↦ c ω j) P P :=
  (isIIDBoundedConductance_def P κ c |>.mp hc).2.2.2.1 i j

/-- Almost-sure `[1, κ]` support of each edge conductance under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.ae_mem_Icc {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i : Fin n) : ∀ᵐ ω ∂P, c ω i ∈ Icc (1 : ℝ) κ :=
  (isIIDBoundedConductance_def P κ c |>.mp hc).2.2.2.2 i

/-- Canonical product-measure realization: for any probability law `ν` on `ℝ` almost surely
supported in `[1, κ]`, coordinate projections on `(Fin n → ℝ, Measure.pi (fun _ ↦ ν))` satisfy
`IsIIDBoundedConductance`. -/
theorem isIIDBoundedConductance_pi (n : ℕ) {κ : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (1 : ℝ) κ) :
    IsIIDBoundedConductance (Measure.pi fun _ : Fin n ↦ ν) κ (fun ω i ↦ ω i) := by
  rw [isIIDBoundedConductance_def]
  refine ⟨inferInstance, ?_, fun i ↦ measurable_pi_apply i, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simpa using iIndepFun_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ aemeasurable_id
  · have hi := measurePreserving_eval (fun _ : Fin n ↦ ν) i
    have hj := measurePreserving_eval (fun _ : Fin n ↦ ν) j
    exact ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable,
      hi.map_eq.trans hj.map_eq.symm⟩
  · exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hν

/-- Non-vacuity witness: for every `n : ℕ` and `1 ≤ κ`, the product Dirac measure at `κ`
inhabits `IsIIDBoundedConductance`. -/
theorem isIIDBoundedConductance_dirac (n : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    IsIIDBoundedConductance (Measure.pi fun _ : Fin n ↦ Measure.dirac κ) κ (fun ω i ↦ ω i) :=
  isIIDBoundedConductance_pi n (Measure.dirac κ)
    ((ae_dirac_iff measurableSet_Icc).mpr ⟨hκ, le_rfl⟩)

/-- Under `IsIIDBoundedConductance P κ c`, almost every realization satisfies the deterministic
uniform bound `IsBoundedConductance κ (c ω)`. -/
theorem IsIIDBoundedConductance.ae_isBoundedConductance {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) :
    ∀ᵐ ω ∂P, IsBoundedConductance κ (c ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, c ω i ∈ Icc (1 : ℝ) κ :=
    eventually_all.mpr fun i ↦ hc.ae_mem_Icc i
  filter_upwards [hall] with ω hω
  exact (isBoundedConductance_iff κ (c ω)).mpr fun i ↦ hω i

/-- On a nonempty cycle (`0 < n`), `IsIIDBoundedConductance P κ c` forces `1 ≤ κ`. -/
theorem IsIIDBoundedConductance.one_le_kappa (hn : 0 < n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) : 1 ≤ κ := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := hc.ae_isBoundedConductance.exists
  exact hω.one_le_kappa hn

/-- Almost-sure upper bound `η = maxEdgeRatio (c ω) ≤ κ / n` under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.ae_maxEdgeRatio_le {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) : ∀ᵐ ω ∂P, maxEdgeRatio (c ω) ≤ κ / (n : ℝ) := by
  filter_upwards [hc.ae_isBoundedConductance] with ω hω using hω.maxEdgeRatio_le

/-- Almost-sure lower bound `n / κ ≤ totalRes (c ω)` under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.ae_totalRes_ge {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) : ∀ᵐ ω ∂P, (n : ℝ) / κ ≤ totalRes (c ω) := by
  filter_upwards [hc.ae_isBoundedConductance] with ω hω using hω.totalRes_bounds.1

/-- Measurability of native edge resistances under `IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.measurable_edgeRes {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i : Fin n) : Measurable fun ω ↦ edgeRes (c ω) i :=
  Papers.arxiv_2605_24479.measurable_edgeRes hc.measurable i

/-- Mutual independence of the native edge resistances `r_i = 1 / c_i` under
`IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.iIndepFun_edgeRes {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ edgeRes (c ω) i) P := by
  simpa only [Function.comp_def, edgeRes_def] using
    hc.iIndepFun.comp (fun _ (x : ℝ) ↦ x⁻¹) fun _ ↦ measurable_inv

/-- Identical marginal distributions of the native edge resistances `r_i = 1 / c_i` under
`IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.identDistrib_edgeRes {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i j : Fin n) :
    IdentDistrib (fun ω ↦ edgeRes (c ω) i) (fun ω ↦ edgeRes (c ω) j) P P := by
  simpa only [Function.comp_def, edgeRes_def] using (hc.identDistrib i j).comp measurable_inv

/-- Almost-sure `[κ⁻¹, 1]` support of each native edge resistance under
`IsIIDBoundedConductance`. -/
theorem IsIIDBoundedConductance.ae_edgeRes_mem_Icc {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i : Fin n) :
    ∀ᵐ ω ∂P, edgeRes (c ω) i ∈ Icc κ⁻¹ (1 : ℝ) := by
  filter_upwards [hc.ae_isBoundedConductance] with ω hω using hω.edgeRes_bounds i

/-- Common expected native edge resistance `μ = 𝔼[r_0]` under `P` (guarded to `0` when `n = 0`). -/
noncomputable def expectedEdgeRes (P : Measure Ω) (c : Ω → Fin n → ℝ) : ℝ :=
  if hn : 0 < n then ∫ ω, edgeRes (c ω) ⟨0, hn⟩ ∂P else 0

/-- Definitional unfolding of `expectedEdgeRes`. -/
theorem expectedEdgeRes_def (P : Measure Ω) (c : Ω → Fin n → ℝ) :
    expectedEdgeRes P c = if hn : 0 < n then ∫ ω, edgeRes (c ω) ⟨0, hn⟩ ∂P else 0 := by
  rfl

@[simp, grind =]
theorem expectedEdgeRes_zero (P : Measure Ω) (c : Ω → Fin 0 → ℝ) : expectedEdgeRes P c = 0 := by
  simp [expectedEdgeRes_def]

/-- Evaluation of `expectedEdgeRes P c` when `0 < n`. -/
theorem expectedEdgeRes_of_pos (hn : 0 < n) (P : Measure Ω) (c : Ω → Fin n → ℝ) :
    expectedEdgeRes P c = ∫ ω, edgeRes (c ω) ⟨0, hn⟩ ∂P := by
  simp [expectedEdgeRes_def, hn]

/-- Under `IsIIDBoundedConductance`, every edge resistance has common expectation
`expectedEdgeRes P c`. -/
theorem IsIIDBoundedConductance.integral_edgeRes_eq {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (i : Fin n) :
    (∫ ω, edgeRes (c ω) i ∂P) = expectedEdgeRes P c := by
  rw [expectedEdgeRes_of_pos i.pos]
  exact (hc.identDistrib_edgeRes i ⟨0, i.pos⟩).integral_eq

end IIDModel

/-! ### 3. Sub-Gaussian Hoeffding Tail Bounds for Cumulative Arc and Total Resistances -/

section HoeffdingBounds

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma injOn_lStepIndex (p : Fin n) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    InjOn (fun j : ℕ ↦ (⟨(p.val + j) % n, Nat.mod_lt _ p.pos⟩ : Fin n)) (Finset.range ℓ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hj₁_lt : j₁ < n := lt_of_lt_of_le hj₁ hℓ
  have hj₂_lt : j₂ < n := lt_of_lt_of_le hj₂ hℓ
  have hp := p.isLt
  have hmod : (p.val + j₁) % n = (p.val + j₂) % n := congrArg Fin.val heq
  have hcase : ∀ j < n, (p.val + j < n ∧ (p.val + j) % n = p.val + j) ∨
      (n ≤ p.val + j ∧ (p.val + j) % n = p.val + j - n) := fun j hj ↦ by
    by_cases hlt : p.val + j < n
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · refine Or.inr ⟨Nat.le_of_not_lt hlt, ?_⟩
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]
  rcases hcase j₁ hj₁_lt with ⟨h1, hm1⟩ | ⟨h1, hm1⟩ <;>
    rcases hcase j₂ hj₂_lt with ⟨h2, hm2⟩ | ⟨h2, hm2⟩ <;> omega

private lemma neg_div_half_eq_neg_two_mul_div (a b : ℝ) : -a / (b / 2) = -2 * a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb]

/-- Two-sided Hoeffding inequality for the `ℓ`-step cumulative resistance `A_{p, ℓ}`: for every
`p : Fin n`, `1 ≤ ℓ ≤ n`, and `0 ≤ t`,
`P.real {ω | |A_{p, ℓ}(ω) - ℓ μ| > t} ≤ 2 * exp(-2 t² / (ℓ (1 - κ⁻¹)²))`. -/
theorem measureReal_abs_lStepRes_sub_gt_le {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) (p : Fin n) {ℓ : ℕ} (_hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| > t} ≤
      2 * Real.exp (-2 * t ^ 2 / ((ℓ : ℝ) * (1 - κ⁻¹) ^ 2)) := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  have hκ1 : 1 ≤ κ := hc.one_le_kappa p.pos
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hsub_nn : 0 ≤ 1 - κ⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hκ1)
  let φ : ℕ → Fin n := fun j ↦ ⟨(p.val + j) % n, Nat.mod_lt _ p.pos⟩
  let s : Finset (Fin n) := (Finset.range ℓ).image φ
  have hinj : InjOn φ (Finset.range ℓ) := injOn_lStepIndex p hℓ₂
  have hcard : s.card = ℓ := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let μ : ℝ := expectedEdgeRes P c
  let X : Fin n → Ω → ℝ := fun i ω ↦ edgeRes (c ω) i - μ
  let v : ℝ≥0 := (‖(1 : ℝ) - κ⁻¹‖₊ / 2) ^ 2
  have hsum_eq : ∀ ω, lStepRes (c ω) p ℓ - (ℓ : ℝ) * μ = ∑ i ∈ s, X i ω := fun ω ↦ by
    rw [lStepRes_def, ← Finset.sum_image hinj, Finset.sum_sub_distrib, Finset.sum_const, hcard,
      nsmul_eq_mul]
  have hX_indep : iIndepFun X P := by
    simpa only [Function.comp_def, X] using
      hc.iIndepFun_edgeRes.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ
  have hnegX_indep : iIndepFun (fun i ω ↦ -X i ω) P := by
    simpa only [Function.comp_def] using
      hX_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hX_subG : ∀ i : Fin n, HasSubgaussianMGF (X i) v P := fun i ↦ by
    have h := hasSubgaussianMGF_of_mem_Icc (hc.measurable_edgeRes i).aemeasurable
      (hc.ae_edgeRes_mem_Icc i)
    rwa [hc.integral_edgeRes_eq i] at h
  have hpos_tail : P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-t ^ 2 / (2 * ∑ _i ∈ s, v)) :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep (fun i _ ↦ hX_subG i) ht
  have hneg_tail : P.real {ω | t ≤ ∑ i ∈ s, -X i ω} ≤ Real.exp (-t ^ 2 / (2 * ∑ _i ∈ s, v)) :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnegX_indep (fun i _ ↦ (hX_subG i).neg) ht
  have hsub : {ω | |lStepRes (c ω) p ℓ - (ℓ : ℝ) * μ| > t} ⊆
      {ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | t ≤ ∑ i ∈ s, -X i ω} := fun ω hω ↦ by
    have hlt : t < |∑ i ∈ s, X i ω| := by
      simpa only [mem_ofPred_eq, gt_iff_lt, hsum_eq ω] using hω
    rcases lt_abs.mp hlt with h1 | h2
    · exact Or.inl h1.le
    · refine Or.inr (show t ≤ ∑ i ∈ s, -X i ω from ?_)
      rw [Finset.sum_neg_distrib]; exact h2.le
  have hv_real : (2 * (∑ _i ∈ s, v : ℝ≥0) : ℝ) = (ℓ : ℝ) * (1 - κ⁻¹) ^ 2 / 2 := by
    rw [Finset.sum_const, hcard]
    dsimp only [v]
    push_cast
    rw [nsmul_eq_mul, Real.norm_of_nonneg hsub_nn]
    ring
  calc P.real {ω | |lStepRes (c ω) p ℓ - (ℓ : ℝ) * μ| > t}
      ≤ P.real ({ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | t ≤ ∑ i ∈ s, -X i ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ i ∈ s, X i ω} + P.real {ω | t ≤ ∑ i ∈ s, -X i ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * ∑ _i ∈ s, v)) + Real.exp (-t ^ 2 / (2 * ∑ _i ∈ s, v)) :=
      add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-2 * t ^ 2 / ((ℓ : ℝ) * (1 - κ⁻¹) ^ 2)) := by
      rw [hv_real, neg_div_half_eq_neg_two_mul_div (t ^ 2)]; ring

/-- Uniform sub-Gaussian tail bound `P.real {ω | |A_{p, ℓ}(ω) - ℓ μ| > t} ≤ 2 * exp(-2 t² / n)`
valid for all `1 ≤ ℓ ≤ n` and all `1 ≤ κ` (including the deterministic degenerate case `κ = 1`). -/
theorem measureReal_abs_lStepRes_sub_gt_le_exp_div_nat {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) (p : Fin n) {ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| > t} ≤
      2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  have hκ1 : 1 ≤ κ := hc.one_le_kappa p.pos
  rcases eq_or_lt_of_le hκ1 with rfl | hκ_gt
  · have hae_one : ∀ᵐ ω ∂P, ∀ i : Fin n, edgeRes (c ω) i = 1 := by
      filter_upwards [hc.ae_isBoundedConductance] with ω hω i
      exact le_antisymm (hω.edgeRes_bounds i).2 (by simpa using (hω.edgeRes_bounds i).1)
    have hμ_one : expectedEdgeRes P c = 1 := by
      rw [← hc.integral_edgeRes_eq p]
      have hcongr : (fun ω ↦ edgeRes (c ω) p) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hae_one] with ω hω using hω p
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    have hae_zero : ∀ᵐ ω ∂P, lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c = 0 := by
      filter_upwards [hae_one] with ω hω
      rw [hμ_one, lStepRes_def, Finset.sum_congr rfl fun j _ ↦ hω _, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, sub_self]
    have hnull : P.real {ω | lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c ≠ 0} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp hae_zero
    have hsub : {ω | |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| > t} ⊆
        {ω | lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c ≠ 0} := fun ω hω h0 ↦ by
      simp only [mem_ofPred_eq, gt_iff_lt, h0, abs_zero] at hω; linarith
    rw [measureReal_mono_null hsub hnull]
    positivity
  · refine (measureReal_abs_lStepRes_sub_gt_le hc p hℓ₁ hℓ₂ ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ_gt
    have hsub_pos : 0 < 1 - κ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hκ_gt)
    have hsub_le : (1 - κ⁻¹) ^ 2 ≤ 1 := by
      have h1 : 1 - κ⁻¹ ≤ 1 := sub_le_self 1 (inv_nonneg.mpr hκ_pos.le)
      nlinarith
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hden_pos : 0 < (ℓ : ℝ) * (1 - κ⁻¹) ^ 2 := mul_pos hℓ_pos (sq_pos_of_pos hsub_pos)
    have hden_le : (ℓ : ℝ) * (1 - κ⁻¹) ^ 2 ≤ (n : ℝ) := by
      calc (ℓ : ℝ) * (1 - κ⁻¹) ^ 2 ≤ (ℓ : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub_le hℓ_pos.le
        _ = (ℓ : ℝ) := mul_one _
        _ ≤ (n : ℝ) := Nat.cast_le.mpr hℓ₂
    have hdiv : 2 * t ^ 2 / (n : ℝ) ≤ 2 * t ^ 2 / ((ℓ : ℝ) * (1 - κ⁻¹) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    linarith [show -2 * t ^ 2 / ((ℓ : ℝ) * (1 - κ⁻¹) ^ 2) =
        -(2 * t ^ 2 / ((ℓ : ℝ) * (1 - κ⁻¹) ^ 2)) by ring,
      show -2 * t ^ 2 / (n : ℝ) = -(2 * t ^ 2 / (n : ℝ)) by ring]

/-- Two-sided Hoeffding inequality for the total cycle resistance `S = totalRes (c ω)` when
`0 < n`. -/
theorem measureReal_abs_totalRes_sub_gt_le {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hn : 0 < n) (hc : IsIIDBoundedConductance P κ c) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |totalRes (c ω) - (n : ℝ) * expectedEdgeRes P c| > t} ≤
      2 * Real.exp (-2 * t ^ 2 / ((n : ℝ) * (1 - κ⁻¹) ^ 2)) := by
  simpa only [lStepRes_n_eq_totalRes] using
    measureReal_abs_lStepRes_sub_gt_le hc ⟨0, hn⟩ hn le_rfl ht

/-- Union bound over all `n²` cumulative-arc pairs `(p, ℓ)` (`p : Fin n`, `1 ≤ ℓ ≤ n`) at
deviation `t = √(n (x + log n))`: the probability that any `|A_{p, ℓ} - ℓ μ|` exceeds `t` is at
most `2 * exp(-x)`. -/
theorem measureReal_exists_abs_lStepRes_sub_gt_le {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hn : 0 < n) (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ p : Fin n, ∃ ℓ ∈ Finset.Icc 1 n,
        |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| >
          Real.sqrt ((n : ℝ) * (x + Real.log (n : ℝ)))} ≤
      2 * Real.exp (-x) := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set t : ℝ := Real.sqrt ((n : ℝ) * (x + Real.log (n : ℝ)))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (n : ℝ) * (x + Real.log (n : ℝ)) :=
    Real.sq_sqrt (mul_nonneg hn_pos.le (add_nonneg hx hlog_nn))
  have hexp_le : Real.exp (-2 * t ^ 2 / (n : ℝ)) ≤ Real.exp (-x) * ((n : ℝ) ^ 2)⁻¹ := by
    have hdiv : -2 * t ^ 2 / (n : ℝ) = -2 * (x + Real.log (n : ℝ)) := by
      rw [ht_sq]; field_simp [hn_pos.ne']
    have hle : -2 * (x + Real.log (n : ℝ)) ≤ -x - (Real.log (n : ℝ) + Real.log (n : ℝ)) := by
      linarith
    calc Real.exp (-2 * t ^ 2 / (n : ℝ))
        ≤ Real.exp (-x - (Real.log (n : ℝ) + Real.log (n : ℝ))) := by
          rw [hdiv]; exact Real.exp_le_exp.mpr hle
      _ = Real.exp (-x) * (Real.exp (Real.log (n : ℝ) + Real.log (n : ℝ)))⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log (n : ℝ) + Real.log (n : ℝ))]
      _ = Real.exp (-x) * ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_add, Real.exp_log hn_pos, sq]
  let idx : Finset (Fin n × ℕ) := Finset.univ ×ˢ Finset.Icc 1 n
  let E : Fin n × ℕ → Set Ω := fun pl ↦
    {ω | |lStepRes (c ω) pl.1 pl.2 - (pl.2 : ℝ) * expectedEdgeRes P c| > t}
  have heq : {ω | ∃ p : Fin n, ∃ ℓ ∈ Finset.Icc 1 n,
      |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| > t} = ⋃ pl ∈ idx, E pl := by
    ext ω; simp [idx, E]
  have hcard_idx : (idx.card : ℝ) = (n : ℝ) ^ 2 := by
    simp [idx, sq]
  rw [heq]
  calc P.real (⋃ pl ∈ idx, E pl)
      ≤ ∑ pl ∈ idx, P.real (E pl) := measureReal_biUnion_finset_le idx E
    _ ≤ ∑ _pl ∈ idx, 2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) :=
        Finset.sum_le_sum fun pl hpl ↦ by
          rcases Finset.mem_Icc.mp (Finset.mem_product.mp hpl).2 with ⟨h1, h2⟩
          exact measureReal_abs_lStepRes_sub_gt_le_exp_div_nat hc pl.1 h1 h2 ht_nn
    _ = (n : ℝ) ^ 2 * (2 * Real.exp (-2 * t ^ 2 / (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
    _ ≤ (n : ℝ) ^ 2 * (2 * (Real.exp (-x) * ((n : ℝ) ^ 2)⁻¹)) := by gcongr
    _ = 2 * Real.exp (-x) := by field_simp [hn_pos.ne']

/-- Deterministic triangle-inequality reduction on the good concentration event: if every
`|A_{p, ℓ} - ℓ μ| ≤ t` (`1 ≤ ℓ ≤ n`) and `|S - n μ| ≤ t`, then `discrepancyD c₀ ≤ 2 * t`. -/
theorem discrepancyD_le_of_lStepRes_and_totalRes_close (hn : 0 < n) {c₀ : Fin n → ℝ} {μ t : ℝ}
    (hA : ∀ p : Fin n, ∀ ℓ ∈ Finset.Icc 1 n, |lStepRes c₀ p ℓ - (ℓ : ℝ) * μ| ≤ t)
    (hS : |totalRes c₀ - (n : ℝ) * μ| ≤ t) :
    discrepancyD c₀ ≤ 2 * t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [discrepancyD_le_iff hn]
  intro p ℓ hℓ₁ hℓ₂
  have hfrac_nn : 0 ≤ (ℓ : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg ℓ) hn_pos.le
  have hfrac_le : (ℓ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hℓ₂)
  have hid : lStepRes c₀ p ℓ - (ℓ : ℝ) / (n : ℝ) * totalRes c₀ =
      (lStepRes c₀ p ℓ - (ℓ : ℝ) * μ) -
        ((ℓ : ℝ) / (n : ℝ)) * (totalRes c₀ - (n : ℝ) * μ) := by
    field_simp [hn_pos.ne']; ring
  rw [hid]
  calc |(lStepRes c₀ p ℓ - (ℓ : ℝ) * μ) -
          ((ℓ : ℝ) / (n : ℝ)) * (totalRes c₀ - (n : ℝ) * μ)|
      ≤ |lStepRes c₀ p ℓ - (ℓ : ℝ) * μ| +
          |((ℓ : ℝ) / (n : ℝ)) * (totalRes c₀ - (n : ℝ) * μ)| := abs_sub _ _
    _ = |lStepRes c₀ p ℓ - (ℓ : ℝ) * μ| +
          ((ℓ : ℝ) / (n : ℝ)) * |totalRes c₀ - (n : ℝ) * μ| := by
        rw [abs_mul, abs_of_nonneg hfrac_nn]
    _ ≤ t + 1 * t := add_le_add (hA p ℓ (Finset.mem_Icc.mpr ⟨hℓ₁, hℓ₂⟩))
        (mul_le_mul hfrac_le hS (abs_nonneg _) zero_le_one)
    _ = 2 * t := by ring

end HoeffdingBounds

/-! ### 4. High-Probability Discrepancy, Grid Spacing, and Deterministic-Regime Transfer -/

section DiscrepancyAndTransfer

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Explicit positive discrepancy constant `C_κ = 3 * max κ 1` governing the high-probability
bounds for `relDiscrepancy`, `discParam`, and `normPrefixRes` under i.i.d. conductances on
`[1, κ]`. -/
noncomputable def iidDiscrepancyConst (κ : ℝ) : ℝ := 3 * max κ 1

/-- Definitional unfolding of `iidDiscrepancyConst`. -/
theorem iidDiscrepancyConst_def : iidDiscrepancyConst = fun κ : ℝ ↦ 3 * max κ 1 := by rfl

@[simp, grind =]
theorem iidDiscrepancyConst_apply (κ : ℝ) : iidDiscrepancyConst κ = 3 * max κ 1 := by rfl

/-- `iidDiscrepancyConst κ` is strictly positive for every real `κ`. -/
theorem iidDiscrepancyConst_pos (κ : ℝ) : 0 < iidDiscrepancyConst κ := by
  rw [iidDiscrepancyConst_apply]
  linarith [le_max_right κ 1]

/-- For `1 ≤ κ`, `iidDiscrepancyConst κ = 3 * κ`. -/
theorem iidDiscrepancyConst_of_one_le {κ : ℝ} (hκ : 1 ≤ κ) : iidDiscrepancyConst κ = 3 * κ := by
  rw [iidDiscrepancyConst_apply, max_eq_left hκ]

private lemma sqrt_mul_div_self {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) / a = Real.sqrt (b / a) := by
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : Real.sqrt (a * b) / a = (Real.sqrt a * Real.sqrt b) / (Real.sqrt a * Real.sqrt a) := by
    rw [Real.sqrt_mul ha.le b, Real.mul_self_sqrt ha.le]
  rw [h1, Real.sqrt_div hb a]
  field_simp [hsqrt_pos.ne']

private lemma kappa_div_le_mul_sqrt (hn : 3 ≤ n) {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) :
    κ / (n : ℝ) ≤ κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog3 : 2 / 3 ≤ Real.log (3 : ℝ) := by
    have hexp := Real.add_one_le_exp (-Real.log (3 : ℝ))
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
    linarith
  have hlog_n : 2 / 3 ≤ Real.log (n : ℝ) :=
    hlog3.trans (Real.log_le_log (by norm_num) hn3)
  have hprod_ge_one : 1 ≤ (n : ℝ) * (x + Real.log (n : ℝ)) := by nlinarith
  have hdiv_le : 1 / (n : ℝ) ≤ Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) := by
    rw [← sqrt_mul_div_self hn_pos (by linarith)]
    exact div_le_div_of_nonneg_right
      (by simpa using Real.sqrt_le_sqrt hprod_ge_one) hn_pos.le
  simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hdiv_le hκ

private lemma relDiscrepancy_le_two_mul_kappa_sqrt (hn : 0 < n) {κ μ x : ℝ} {c₀ : Fin n → ℝ}
    (hbd : IsBoundedConductance κ c₀) (hx : 0 ≤ x)
    (hall : ∀ p : Fin n, ∀ ℓ ∈ Finset.Icc 1 n,
      |lStepRes c₀ p ℓ - (ℓ : ℝ) * μ| ≤ Real.sqrt ((n : ℝ) * (x + Real.log (n : ℝ)))) :
    relDiscrepancy c₀ ≤ 2 * κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hbd.one_le_kappa hn)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set t : ℝ := Real.sqrt ((n : ℝ) * (x + Real.log (n : ℝ)))
  have hS_close : |totalRes c₀ - (n : ℝ) * μ| ≤ t := by
    simpa only [lStepRes_n_eq_totalRes] using hall ⟨0, hn⟩ n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hD : discrepancyD c₀ ≤ 2 * t :=
    discrepancyD_le_of_lStepRes_and_totalRes_close hn hall hS_close
  have hS_pos : 0 < totalRes c₀ := totalRes_pos hn hbd.pos
  rw [relDiscrepancy_def]
  calc discrepancyD c₀ / totalRes c₀
      ≤ (2 * t) / totalRes c₀ := div_le_div_of_nonneg_right hD hS_pos.le
    _ ≤ (2 * t) / ((n : ℝ) / κ) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hn_pos hκ_pos) hbd.totalRes_bounds.1
    _ = 2 * κ * (t / (n : ℝ)) := by field_simp [hn_pos.ne', hκ_pos.ne']
    _ = 2 * κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) := by
        rw [sqrt_mul_div_self hn_pos (add_nonneg hx hlog_nn)]

/-- High-probability relative-discrepancy tail bound: under `IsIIDBoundedConductance P κ c` on a
nonempty cycle (`0 < n`), for every `x ≥ 0`,
`P.real {ω | relDiscrepancy (c ω) > C_κ * √((x + log n) / n)} ≤ 4 * exp(-x)`. -/
theorem measureReal_relDiscrepancy_gt_le (hn : 0 < n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | relDiscrepancy (c ω) >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ≤
      4 * Real.exp (-x) := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  have hκ1 : 1 ≤ κ := hc.one_le_kappa hn
  set t : ℝ := Real.sqrt ((n : ℝ) * (x + Real.log (n : ℝ)))
  let badA : Set Ω := {ω | ∃ p : Fin n, ∃ ℓ ∈ Finset.Icc 1 n,
    |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| > t}
  let badB : Set Ω := {ω | ¬ IsBoundedConductance κ (c ω)}
  have hnullB : P.real badB = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hc.ae_isBoundedConductance
  have hsub : {ω | relDiscrepancy (c ω) >
      iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ⊆ badA ∪ badB := by
    intro ω hω
    by_cases hA : ω ∈ badA
    · exact Or.inl hA
    · by_cases hB : ω ∈ badB
      · exact Or.inr hB
      · exfalso
        have hΔ := relDiscrepancy_le_two_mul_kappa_sqrt hn (not_not.mp hB) hx
          fun p ℓ hℓ ↦ le_of_not_gt fun hgt ↦ hA ⟨p, ℓ, hℓ, hgt⟩
        have hC : 2 * κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) ≤
            iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) := by
          rw [iidDiscrepancyConst_of_one_le hκ1]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        exact not_lt_of_ge (hΔ.trans hC) hω
  calc P.real {ω | relDiscrepancy (c ω) >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))}
      ≤ P.real (badA ∪ badB) := measureReal_mono hsub
    _ ≤ P.real badA + P.real badB := measureReal_union_le badA badB
    _ ≤ 2 * Real.exp (-x) + 0 :=
        add_le_add (measureReal_exists_abs_lStepRes_sub_gt_le hn hc hx) hnullB.le
    _ ≤ 4 * Real.exp (-x) := by linarith [Real.exp_pos (-x)]

/-- High-probability combined-discrepancy tail bound: on a weighted cycle (`3 ≤ n`) under
`IsIIDBoundedConductance P κ c`, for every `x ≥ 0`,
`P.real {ω | discParam (c ω) > C_κ * √((x + log n) / n)} ≤ 4 * exp(-x)`. -/
theorem measureReal_discParam_gt_le (hn : 3 ≤ n) {P : Measure Ω} {κ : ℝ} {c : Ω → Fin n → ℝ}
    (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | discParam (c ω) >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ≤
      4 * Real.exp (-x) := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  have hn0 : 0 < n := by omega
  have hκ1 : 1 ≤ κ := hc.one_le_kappa hn0
  set t : ℝ := Real.sqrt ((n : ℝ) * (x + Real.log (n : ℝ)))
  let badA : Set Ω := {ω | ∃ p : Fin n, ∃ ℓ ∈ Finset.Icc 1 n,
    |lStepRes (c ω) p ℓ - (ℓ : ℝ) * expectedEdgeRes P c| > t}
  let badB : Set Ω := {ω | ¬ IsBoundedConductance κ (c ω)}
  have hnullB : P.real badB = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hc.ae_isBoundedConductance
  have hsub : {ω | discParam (c ω) >
      iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ⊆ badA ∪ badB := by
    intro ω hω
    by_cases hA : ω ∈ badA
    · exact Or.inl hA
    · by_cases hB : ω ∈ badB
      · exact Or.inr hB
      · exfalso
        have hbd : IsBoundedConductance κ (c ω) := not_not.mp hB
        have hΔ := relDiscrepancy_le_two_mul_kappa_sqrt hn0 hbd hx
          fun p ℓ hℓ ↦ le_of_not_gt fun hgt ↦ hA ⟨p, ℓ, hℓ, hgt⟩
        have hη : maxEdgeRatio (c ω) ≤ κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) :=
          hbd.maxEdgeRatio_le.trans (kappa_div_le_mul_sqrt hn (by linarith) hx)
        have hδ : discParam (c ω) ≤
            iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) := by
          rw [discParam_def, iidDiscrepancyConst_of_one_le hκ1]; linarith
        exact not_lt_of_ge hδ hω
  calc P.real {ω | discParam (c ω) >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))}
      ≤ P.real (badA ∪ badB) := measureReal_mono hsub
    _ ≤ P.real badA + P.real badB := measureReal_union_le badA badB
    _ ≤ 2 * Real.exp (-x) + 0 :=
        add_le_add (measureReal_exists_abs_lStepRes_sub_gt_le hn0 hc hx) hnullB.le
    _ ≤ 4 * Real.exp (-x) := by linarith [Real.exp_pos (-x)]

/-- Existential packaging of the high-probability discrepancy theorem: for each `κ`, there exists
`C_κ > 0` such that under `IsIIDBoundedConductance P κ c` on any cycle (`3 ≤ n`), `η ≤ κ / n`
almost surely and both `relDiscrepancy` and `discParam` exceed `C_κ * √((x + log n) / n)` with
probability at most `4 * exp(-x)` for all `x ≥ 0`. -/
theorem exists_discrepancy_iid_kappa (κ : ℝ) :
    ∃ C_κ > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ {P : Measure Ω} {c : Ω → Fin n → ℝ},
      IsIIDBoundedConductance P κ c →
      (∀ᵐ ω ∂P, maxEdgeRatio (c ω) ≤ κ / (n : ℝ)) ∧
        ∀ {x : ℝ}, 0 ≤ x →
          P.real {ω | relDiscrepancy (c ω) > C_κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ≤
              4 * Real.exp (-x) ∧
            P.real {ω | discParam (c ω) > C_κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ≤
              4 * Real.exp (-x) := by
  refine ⟨iidDiscrepancyConst κ, iidDiscrepancyConst_pos κ, ?_⟩
  intro n hn P c hc
  exact ⟨hc.ae_maxEdgeRatio_le, fun hx ↦
    ⟨measureReal_relDiscrepancy_gt_le (by omega) hc hx, measureReal_discParam_gt_le hn hc hx⟩⟩

/-- Uniform spacing of random normalized resistance coordinates (`sup'` formulation over
`Fin (n + 1)`): under `IsIIDBoundedConductance P κ c` (`0 < n`), for every `x ≥ 0`,
`P.real {ω | max_{0 ≤ i ≤ n} |s_i / S - i / n| > C_κ * √((x + log n) / n)} ≤ 4 * exp(-x)`. -/
theorem measureReal_sup_normPrefixRes_sub_gt_le (hn : 0 < n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (n + 1) ↦ |normPrefixRes (c ω) i.val - (i.val : ℝ) / (n : ℝ)|) >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ≤
      4 * Real.exp (-x) := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  let B : ℝ := iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))
  let badB : Set Ω := {ω | ¬ IsBoundedConductance κ (c ω)}
  have hnullB : P.real badB = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hc.ae_isBoundedConductance
  have hsub : {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n + 1) ↦ |normPrefixRes (c ω) i.val - (i.val : ℝ) / (n : ℝ)|) > B} ⊆
      {ω | relDiscrepancy (c ω) > B} ∪ badB := by
    intro ω hω
    by_cases hB : ω ∈ badB
    · exact Or.inr hB
    · refine Or.inl (show B < relDiscrepancy (c ω) from lt_of_lt_of_le hω ?_)
      have hbd : IsBoundedConductance κ (c ω) := not_not.mp hB
      exact (Finset.sup'_le_iff _ _).mpr fun i _ ↦
        abs_normPrefixRes_sub_le_relDiscrepancy hbd.pos (Nat.le_of_lt_succ i.isLt)
  calc P.real {ω | Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (n + 1) ↦ |normPrefixRes (c ω) i.val - (i.val : ℝ) / (n : ℝ)|) > B}
      ≤ P.real ({ω | relDiscrepancy (c ω) > B} ∪ badB) := measureReal_mono hsub
    _ ≤ P.real {ω | relDiscrepancy (c ω) > B} + P.real badB := measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-x) + 0 :=
        add_le_add (measureReal_relDiscrepancy_gt_le hn hc hx) hnullB.le
    _ = 4 * Real.exp (-x) := add_zero _

/-- Uniform spacing of random normalized resistance coordinates (existential node formulation over
`Fin (n + 1)`): under `IsIIDBoundedConductance P κ c` (`0 < n`), for every `x ≥ 0`,
`P.real {ω | ∃ i : Fin (n + 1), |s_i / S - i / n| > C_κ * √((x + log n) / n)} ≤ 4 * exp(-x)`. -/
theorem measureReal_exists_normPrefixRes_sub_gt_le (hn : 0 < n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ i : Fin (n + 1),
        |normPrefixRes (c ω) i.val - (i.val : ℝ) / (n : ℝ)| >
          iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ≤
      4 * Real.exp (-x) := by
  have heq : {ω | ∃ i : Fin (n + 1),
      |normPrefixRes (c ω) i.val - (i.val : ℝ) / (n : ℝ)| >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} =
      {ω | Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (n + 1) ↦ |normPrefixRes (c ω) i.val - (i.val : ℝ) / (n : ℝ)|) >
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} := by
    ext ω; simp [Finset.lt_sup'_iff]
  rw [heq]
  exact measureReal_sup_normPrefixRes_sub_gt_le hn hc hx

/-- High-probability entry into the small-discrepancy regime: for `3 ≤ n` and `x ≥ 0`,
`discParam (c ω) ≤ C_κ * √((x + log n) / n)` holds with probability at least `1 - 4 * exp(-x)`. -/
theorem one_sub_le_measureReal_discParam_le (hn : 3 ≤ n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    1 - 4 * Real.exp (-x) ≤
      P.real {ω | discParam (c ω) ≤
        iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  let B : ℝ := iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))
  have hmeas_gt : MeasurableSet {ω | discParam (c ω) > B} :=
    measurableSet_lt measurable_const (measurable_discParam hc.measurable)
  have hcompl : {ω | discParam (c ω) ≤ B} = {ω | discParam (c ω) > B}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, measureReal_compl hmeas_gt, probReal_univ]
  linarith [measureReal_discParam_gt_le hn hc hx]

/-- Joint high-probability deterministic-regime event: for `3 ≤ n` and `x ≥ 0`, both
`IsBoundedConductance κ (c ω)` and `discParam (c ω) ≤ C_κ * √((x + log n) / n)` hold
simultaneously with probability at least `1 - 4 * exp(-x)`. -/
theorem one_sub_le_measureReal_bounded_and_discParam_le (hn : 3 ≤ n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) {x : ℝ} (hx : 0 ≤ x) :
    1 - 4 * Real.exp (-x) ≤
      P.real {ω | IsBoundedConductance κ (c ω) ∧
        discParam (c ω) ≤
          iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  let B : ℝ := iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))
  let bad : Set Ω := {ω | ¬ IsBoundedConductance κ (c ω)} ∪ {ω | discParam (c ω) > B}
  have hmeas_bad : MeasurableSet bad :=
    (measurableSet_isBoundedConductance κ hc.measurable).compl.union
      (measurableSet_lt measurable_const (measurable_discParam hc.measurable))
  have hnull : P.real {ω | ¬ IsBoundedConductance κ (c ω)} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hc.ae_isBoundedConductance
  have hbad_le : P.real bad ≤ 4 * Real.exp (-x) := by
    calc P.real bad
        ≤ P.real {ω | ¬ IsBoundedConductance κ (c ω)} + P.real {ω | discParam (c ω) > B} :=
          measureReal_union_le _ _
      _ ≤ 0 + 4 * Real.exp (-x) := add_le_add hnull.le (measureReal_discParam_gt_le hn hc hx)
      _ = 4 * Real.exp (-x) := zero_add _
  have hcompl : {ω | IsBoundedConductance κ (c ω) ∧ discParam (c ω) ≤ B} = badᶜ := by
    ext ω; simp [bad, not_lt]
  rw [hcompl, measureReal_compl hmeas_bad, probReal_univ]
  linarith

/-- Threshold substitution for entry into the deterministic small-discrepancy regime: whenever
`C_κ * √((x + log n) / n) ≤ δ₀`, the joint deterministic hypothesis
`IsBoundedConductance κ (c ω) ∧ discParam (c ω) ≤ δ₀` holds with probability at least
`1 - 4 * exp(-x)`. -/
theorem one_sub_le_measureReal_discParam_le_of_le (hn : 3 ≤ n) {P : Measure Ω} {κ : ℝ}
    {c : Ω → Fin n → ℝ} (hc : IsIIDBoundedConductance P κ c) {x δ₀ : ℝ} (hx : 0 ≤ x)
    (hδ₀ : iidDiscrepancyConst κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) ≤ δ₀) :
    1 - 4 * Real.exp (-x) ≤
      P.real {ω | IsBoundedConductance κ (c ω) ∧ discParam (c ω) ≤ δ₀} := by
  have _ : IsProbabilityMeasure P := hc.isProbabilityMeasure
  refine (one_sub_le_measureReal_bounded_and_discParam_le hn hc hx).trans (measureReal_mono ?_)
  exact fun ω ⟨hbd, hle⟩ ↦ ⟨hbd, hle.trans hδ₀⟩

/-- Existential packaging of high-probability entry into the deterministic discrepancy regime. -/
theorem exists_random_to_det_transfer (κ : ℝ) :
    ∃ C_κ > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ {P : Measure Ω} {c : Ω → Fin n → ℝ},
      IsIIDBoundedConductance P κ c → ∀ {x : ℝ}, 0 ≤ x →
      1 - 4 * Real.exp (-x) ≤
          P.real {ω | discParam (c ω) ≤ C_κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ))} ∧
        ∀ {δ₀ : ℝ}, C_κ * Real.sqrt ((x + Real.log (n : ℝ)) / (n : ℝ)) ≤ δ₀ →
          1 - 4 * Real.exp (-x) ≤
            P.real {ω | IsBoundedConductance κ (c ω) ∧ discParam (c ω) ≤ δ₀} := by
  refine ⟨iidDiscrepancyConst κ, iidDiscrepancyConst_pos κ, ?_⟩
  intro n hn P c hc x hx
  exact ⟨one_sub_le_measureReal_discParam_le hn hc hx,
    fun hδ₀ ↦ one_sub_le_measureReal_discParam_le_of_le hn hc hx hδ₀⟩

end DiscrepancyAndTransfer

end Papers.arxiv_2605_24479

end
