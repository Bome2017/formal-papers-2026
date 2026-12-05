module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import Mathlib.Data.NNRat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import Mathlib.Data.NNRat.Encodable
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.Sub

/-!
# Marked Arrival Configurations, Reich's Workload Formula, and Pathwise Balance

This module formalizes marked arrival configurations on `MeasureTheory.Measure (ℝ × ℝ)`
(first coordinate arrival time, second coordinate service requirement), Reich's stationary
workload formula, parallel-service shot noise and the excess functional, monotonicity under
point insertion and thinning domination, and pathwise quadratic workload balance.

## Main declarations

- `ennrealWorkIoc`, `ennrealWorkIoo`, `workIoc`, `truncateMarks`: extended and real incoming
  work on intervals, together with service-mark truncation `B ∧ n`.
- `reichWorkloadENN`, `reichWorkload`, `reichWorkloadAt`, `preArrivalWorkloadENN`,
  `preArrivalWorkload`: Reich's supremum workload, countable `NNRat` reduction, Giry
  measurability (marginal and cover-truncated joint), monotone truncation convergence,
  time-shifted workload via `Measure.markedShift`, and pre-arrival workload depending only on
  strictly past arrivals.
- `parallelWorkloadENN`, `parallelWorkload`, `workloadExcess`: immediate parallel-service
  residual workload and the excess functional `D(A) = V(A) - S(A)`.
- `reichWorkload_add_dirac_sub_ge`, `workloadExcess_nonneg_of_finset`,
  `workloadExcess_le_add_dirac`, `workloadExcess_nonneg_of_isIntegerValued`,
  `workloadExcess_thinning_bounds`: insertion lower bound, finite-configuration nonnegativity and
  monotonicity, and bounded-mark infinite-configuration thinning domination (`0 ≤ D(A) ≤ D(Â)`).
- `reichWorkloadAt_eq_of_Ioo_eq_zero`, `abs_reichWorkloadAt_sub_le`,
  `abs_preArrivalWorkload_sub_reichWorkloadAt_le_of_eq_dirac`,
  `exists_eq_dirac_of_isIntegerValued_apply_eq_one`, `pathwise_workload_balance`,
  `pathwise_workload_balance_finset`: drift evolution between arrivals, single-step interval
  bounds, isolated-atom extraction, and pathwise quadratic workload balance on `[0, T]`.

## Source correspondence

- `main.tex` (`arXiv:2609.25084v1`):
  - `\eqref{eq:reich}`: `ennrealWorkIoc`, `reichWorkloadENN`, `reichWorkload`,
    `reichWorkloadAt`, `preArrivalWorkloadENN`, `preArrivalWorkload`.
  - `\eqref{eq:shot}`, `\eqref{eq:D}`: `parallelWorkloadENN`, `parallelWorkload`,
    `workloadExcess`.
  - `\label{lem:excess}` (`\eqref{eq:insertion}`, `\eqref{eq:Ddom}`):
    `reichWorkload_add_dirac_sub_ge`, `workloadExcess_le_add_dirac`,
    `workloadExcess_nonneg_of_finset`, `workloadExcess_nonneg_of_isIntegerValued`,
    `workloadExcess_thinning_bounds`.
  - `\eqref{eq:pathbalance}`: `reichWorkloadAt_eq_of_Ioo_eq_zero`, `pathwise_workload_balance`,
    `pathwise_workload_balance_finset`, `abs_reichWorkloadAt_sub_le`,
    `abs_preArrivalWorkload_sub_reichWorkloadAt_le_of_eq_dirac`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_25084

/-! ### Helper lemmas -/

private lemma ennreal_tsub_add_le {x y c d : ℝ≥0∞} : (x + y) - (c + d) ≤ (x - c) + y := by
  rw [tsub_le_iff_right]
  calc x + y ≤ ((x - c) + c) + y := add_le_add_left le_tsub_add y
    _ = ((x - c) + y) + c := by ac_rfl
    _ ≤ ((x - c) + y) + (c + d) := add_le_add_right le_self_add _

private lemma ennreal_add_tsub_assoc {a b c : ℝ≥0∞} (hcb : c ≤ b) (hctop : c ≠ ⊤) :
    (a + b) - c = a + (b - c) := by
  induction a using ENNReal.recTopCoe with
  | top => simp [hctop]
  | coe a =>
    induction b using ENNReal.recTopCoe with
    | top => simp [hctop]
    | coe b =>
      lift c to ℝ≥0 using hctop
      exact_mod_cast add_tsub_assoc_of_le (ENNReal.coe_le_coe.mp hcb) a

private lemma ennreal_iSup_sub_const {ι : Sort*} (f : ι → ℝ≥0∞) (c : ℝ≥0∞) :
    (⨆ i, (f i - c)) = (⨆ i, f i) - c := by
  refine le_antisymm (iSup_le fun i ↦ tsub_le_tsub_right (le_iSup f i) c) ?_
  rw [tsub_le_iff_right]
  exact iSup_le fun i ↦ le_trans le_tsub_add (add_le_add_left (le_iSup (fun j ↦ f j - c) i) c)

private lemma ennreal_le_of_forall_nnreal_pos_le_add {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ b + (ε : ℝ≥0∞)) : a ≤ b := by
  by_cases hb : b = ⊤
  · simp [hb]
  · exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ h ε hε

private lemma toReal_sub_ofReal {a : ℝ≥0∞} (ha : a ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) :
    (a - ENNReal.ofReal c).toReal = max 0 (a.toReal - c) := by
  by_cases hle : ENNReal.ofReal c ≤ a
  · have hcle : c ≤ a.toReal := by
      simpa [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ha hle
    rw [ENNReal.toReal_sub_of_le hle ha, ENNReal.toReal_ofReal hc,
      max_eq_right (sub_nonneg.mpr hcle)]
  · have halt : a ≤ ENNReal.ofReal c := (lt_of_not_ge hle).le
    have hale : a.toReal ≤ c := by
      simpa [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top halt
    rw [tsub_eq_zero_of_le halt, ENNReal.toReal_zero, max_eq_left (sub_nonpos.mpr hale)]

private lemma abs_toReal_sub_le_of_bounds {x y d : ℝ≥0∞} {c c' : ℝ}
    (hx : x < ⊤) (hy : y < ⊤) (hc : 0 ≤ c) (hcc' : c ≤ c') (hd : d < ⊤)
    (h1 : x - ENNReal.ofReal c ≤ y) (h2 : y ≤ x + d) :
    |y.toReal - x.toReal| ≤ c' + d.toReal := by
  have h1r := ENNReal.toReal_mono hy.ne h1; rw [toReal_sub_ofReal hx.ne hc] at h1r
  have h2r := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hx, hd⟩).ne h2
  rw [ENNReal.toReal_add hx.ne hd.ne] at h2r
  have hd0 : 0 ≤ d.toReal := ENNReal.toReal_nonneg
  have hmax : x.toReal - c ≤ max 0 (x.toReal - c) := le_max_right _ _
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

private lemma iSup_ofReal_sub_pos {a : ℝ≥0∞} :
    (⨆ v : {v : ℝ≥0 // 0 < v}, (a - ENNReal.ofReal (v : ℝ))) = a := by
  refine le_antisymm (iSup_le fun _ ↦ tsub_le_self) ?_
  refine ennreal_le_of_forall_nnreal_pos_le_add fun ε hε ↦ ?_
  have h1 : a ≤ (a - ENNReal.ofReal (ε : ℝ)) + (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact le_tsub_add
  exact h1.trans (add_le_add_left (le_iSup (fun v : {v : ℝ≥0 // 0 < v} ↦
    a - ENNReal.ofReal (v : ℝ)) ⟨ε, hε⟩) _)

private lemma lintegral_snd_ofReal_dirac (p : ℝ × ℝ) :
    (∫⁻ q : ℝ × ℝ, ENNReal.ofReal q.2 ∂Measure.dirac p) = ENNReal.ofReal p.2 :=
  lintegral_dirac' p (ENNReal.measurable_ofReal.comp measurable_snd)

private lemma setLIntegral_markedShift_prod_univ (A : Measure (ℝ × ℝ)) (t : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ p in s ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A.markedShift t) =
      ∫⁻ p in ((fun x : ℝ ↦ x - t) ⁻¹' s) ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := by
  have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 - t, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hS : MeasurableSet (s ×ˢ (Set.univ : Set ℝ)) := hs.prod MeasurableSet.univ
  have hS' : MeasurableSet (((fun x : ℝ ↦ x - t) ⁻¹' s) ×ˢ (Set.univ : Set ℝ)) :=
    (hs.preimage (measurable_id.sub measurable_const)).prod MeasurableSet.univ
  have hf : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 :=
    ENNReal.measurable_ofReal.comp measurable_snd
  rw [← lintegral_indicator hS, Measure.markedShift_def,
    lintegral_map (hf.indicator hS) hm, ← lintegral_indicator hS']
  refine lintegral_congr fun p ↦ ?_; by_cases hp : p.1 - t ∈ s <;> simp [hp]

private lemma restrict_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure (ℝ × ℝ))
    {E : Set (ℝ × ℝ)} : (∑ i ∈ s, μ i).restrict E = ∑ i ∈ s, (μ i).restrict E := by
  ext B hB; simp [Measure.restrict_apply hB]

private lemma restrict_dirac_of_mem {p : ℝ × ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hp : p ∈ S) : (Measure.dirac p).restrict S = Measure.dirac p := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.dirac_apply' _ (hE.inter hS), Measure.dirac_apply' _ hE]
  by_cases h : p ∈ E <;> simp [h, hp]

private lemma exists_list_eq_sum_dirac_of_isIntegerValued
    {μ : Measure (ℝ × ℝ)} (hfin : μ Set.univ < ∞) (hμ : μ.IsIntegerValued) :
    ∃ l : List (ℝ × ℝ), μ = (l.map Measure.dirac).sum ∧ ∀ p ∈ l, 1 ≤ μ {p} := by
  classical
  have : IsFiniteMeasure μ := ⟨hfin⟩
  let ι := Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : ℝ × ℝ)}).toNNReal⌋₊
  have hsum_dirac : μ = Measure.sum fun i : ι ↦ Measure.dirac (i.1 : ℝ × ℝ) := hμ.eq_sum_dirac
  have huniv : μ Set.univ = ∑' _ : ι, (1 : ℝ≥0∞) := by
    have h := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν Set.univ) hsum_dirac
    simpa [Measure.sum_apply _ MeasurableSet.univ] using h
  have hfin_set : ({i : ι | (1 : ℝ≥0∞) ≤ 1}).Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (huniv ▸ hfin.ne) one_ne_zero
  have hfin_ι : Finite ι := Set.finite_univ_iff.mp (by simpa using hfin_set)
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let l : List (ℝ × ℝ) := (List.finRange (Nat.card ι)).map fun j ↦ (e j).1
  refine ⟨l, ?_, ?_⟩
  · have hμ_fin : μ = ∑ j : Fin (Nat.card ι), Measure.dirac ((e j).1 : ℝ × ℝ) := by
      ext E hE
      have h1 : μ E = ∑' i : ι, Measure.dirac (i.1 : ℝ × ℝ) E := by
        have h := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν E) hsum_dirac
        simpa [Measure.sum_apply _ hE] using h
      rw [h1, FunLike.coe_sum, Finset.sum_apply,
        ← e.tsum_eq (fun i : ι ↦ Measure.dirac (i.1 : ℝ × ℝ) E), tsum_fintype]
    rw [hμ_fin]; dsimp [l]; rw [List.map_map, ← Fin.sum_univ_def]; rfl
  · intro p hp; simp only [l, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    exact hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ ((e j).1 : ℝ × ℝ)).mp (e j).1.2)

private lemma list_map_dirac_sum_univ (l : List (ℝ × ℝ)) :
    (l.map Measure.dirac).sum Set.univ = (l.length : ℝ≥0∞) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_comm]

private lemma exists_eq_dirac_of_isIntegerValued_apply_eq_one_aux
    {μ : Measure (ℝ × ℝ)} (hInt : μ.IsIntegerValued) (h1 : μ Set.univ = 1) :
    ∃ p : ℝ × ℝ, μ = Measure.dirac p := by
  obtain ⟨l, hl, _⟩ := exists_list_eq_sum_dirac_of_isIntegerValued (by simp [h1]) hInt
  have hcoe : (l.length : ℝ≥0∞) = 1 := by rw [← list_map_dirac_sum_univ l, ← hl, h1]
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp (by simpa using hcoe : l.length = 1)
  exact ⟨p, by simp [hl, hp]⟩

private lemma exists_finset_mem_forall_of_ae {μ : Measure (ℝ × ℝ)} {P : ℝ × ℝ → Prop}
    (hae : ∀ᵐ q ∂μ, P q) {p : ℝ × ℝ} (hp : 1 ≤ μ {p}) : P p := by
  have hne0 : μ {p} ≠ 0 := fun h0 ↦ one_ne_zero (le_zero_iff.mp (h0 ▸ hp))
  by_contra hneg
  exact hne0 (measure_mono_null (fun q hq ↦ (mem_singleton_iff.mp hq) ▸ hneg) (ae_iff.mp hae))

/-! ### 1. Incoming work on intervals and mark truncation -/

section IntervalWork

/-- Extended-nonnegative total incoming service work of `A` arriving in `(a, b]`. -/
def ennrealWorkIoc (A : Measure (ℝ × ℝ)) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Set.Ioc a b ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A

/-- Definitional expansion of `ennrealWorkIoc`. -/
theorem ennrealWorkIoc_def : ennrealWorkIoc = fun (A : Measure (ℝ × ℝ)) (a b : ℝ) ↦
    ∫⁻ p in Set.Ioc a b ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := (rfl)
theorem ennrealWorkIoc_apply (A : Measure (ℝ × ℝ)) (a b : ℝ) :
    ennrealWorkIoc A a b = ∫⁻ p in Set.Ioc a b ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := (rfl)
@[simp, grind =] theorem ennrealWorkIoc_zero_measure (a b : ℝ) : ennrealWorkIoc 0 a b = 0 := by
  simp [ennrealWorkIoc_apply]
@[simp, grind =] theorem ennrealWorkIoc_of_le {a b : ℝ} (hab : b ≤ a) (A : Measure (ℝ × ℝ)) :
    ennrealWorkIoc A a b = 0 := by simp [ennrealWorkIoc_apply, Set.Ioc_eq_empty_of_le hab]
@[simp, grind =] theorem ennrealWorkIoc_add_measure (A₁ A₂ : Measure (ℝ × ℝ)) (a b : ℝ) :
    ennrealWorkIoc (A₁ + A₂) a b = ennrealWorkIoc A₁ a b + ennrealWorkIoc A₂ a b := by
  simp [ennrealWorkIoc_apply, lintegral_add_measure]
@[simp, grind =] theorem ennrealWorkIoc_dirac (t x a b : ℝ) :
    ennrealWorkIoc (Measure.dirac (t, x)) a b = if t ∈ Set.Ioc a b then ENNReal.ofReal x else 0 :=
      by
  classical
  have hm : MeasurableSet (Set.Ioc a b ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hf : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 :=
    ENNReal.measurable_ofReal.comp measurable_snd
  rw [ennrealWorkIoc_apply, ← lintegral_indicator hm, lintegral_dirac' _ (hf.indicator hm),
    Set.indicator_apply]
  by_cases ht : t ∈ Set.Ioc a b <;> simp [ht]

/-- Monotonicity of `ennrealWorkIoc` in the configuration measure `A`. -/
theorem ennrealWorkIoc_mono_measure {A₁ A₂ : Measure (ℝ × ℝ)} (hA : A₁ ≤ A₂) (a b : ℝ) :
    ennrealWorkIoc A₁ a b ≤ ennrealWorkIoc A₂ a b :=
  lintegral_mono' (Measure.restrict_mono Subset.rfl hA) le_rfl

/-- Monotonicity of `ennrealWorkIoc` under interval inclusion. -/
theorem ennrealWorkIoc_mono_interval (A : Measure (ℝ × ℝ)) {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : ennrealWorkIoc A a₁ b₁ ≤ ennrealWorkIoc A a₂ b₂ :=
  lintegral_mono' (Measure.restrict_mono (Set.prod_mono (Ioc_subset_Ioc ha hb) Subset.rfl) le_rfl)
    le_rfl

/-- Additivity of `ennrealWorkIoc` across adjacent half-open intervals `(a, b]` and `(b, c]`. -/
theorem ennrealWorkIoc_add_adjacent (A : Measure (ℝ × ℝ)) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ennrealWorkIoc A a b + ennrealWorkIoc A b c = ennrealWorkIoc A a c := by
  have hdisj : Disjoint (Set.Ioc a b ×ˢ (Set.univ : Set ℝ)) (Set.Ioc b c ×ˢ (Set.univ : Set ℝ)) :=
    by
    rw [Set.disjoint_iff]; rintro ⟨_, _⟩ ⟨⟨⟨_, hxb⟩, _⟩, ⟨⟨hbx, _⟩, _⟩⟩; exact hbx.not_ge hxb
  have hunion : (Set.Ioc a b ×ˢ (Set.univ : Set ℝ)) ∪ (Set.Ioc b c ×ˢ (Set.univ : Set ℝ)) =
      Set.Ioc a c ×ˢ Set.univ := by rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply, ennrealWorkIoc_apply, ← hunion,
    lintegral_union (measurableSet_Ioc.prod MeasurableSet.univ) hdisj]

/-- Spatial translation covariance of `ennrealWorkIoc` under `Measure.markedShift`. -/
theorem ennrealWorkIoc_markedShift (A : Measure (ℝ × ℝ)) (t a b : ℝ) :
    ennrealWorkIoc (A.markedShift t) a b = ennrealWorkIoc A (a + t) (b + t) := by
  have hset : ((fun x : ℝ ↦ x - t) ⁻¹' Set.Ioc a b) ×ˢ (Set.univ : Set ℝ) =
      Set.Ioc (a + t) (b + t) ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply,
    setLIntegral_markedShift_prod_univ A t measurableSet_Ioc, hset]

/-- Restricting `A` to a superset `S ×ˢ univ` of `(a, b] ×ˢ univ` preserves `ennrealWorkIoc`. -/
theorem ennrealWorkIoc_restrict_of_subset (A : Measure (ℝ × ℝ)) {S : Set ℝ} {a b : ℝ}
    (hS : Set.Ioc a b ⊆ S) : ennrealWorkIoc (A.restrict (S ×ˢ Set.univ)) a b =
      ennrealWorkIoc A a b := by
  rw [ennrealWorkIoc_apply, ennrealWorkIoc_apply,
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    Set.inter_eq_left.mpr (Set.prod_mono hS Subset.rfl)]

/-- If `A` assigns zero mass to `(a, b] ×ˢ univ`, then `ennrealWorkIoc A a b = 0`. -/
theorem ennrealWorkIoc_eq_zero_of_measure_eq_zero {A : Measure (ℝ × ℝ)} {a b : ℝ}
    (h : A (Set.Ioc a b ×ˢ Set.univ) = 0) : ennrealWorkIoc A a b = 0 := by
  rw [ennrealWorkIoc_apply, Measure.restrict_eq_zero.mpr h, lintegral_zero_measure]

/-- Giry measurability of `A ↦ ennrealWorkIoc A a b` for fixed `a, b : ℝ`. -/
@[fun_prop] theorem measurable_ennrealWorkIoc (a b : ℝ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ ennrealWorkIoc A a b := by
  have hm : MeasurableSet (Set.Ioc a b ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  simp_rw [ennrealWorkIoc_apply, ← lintegral_indicator hm]
  exact Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hm)

/-- Extended-nonnegative total incoming service work of `A` arriving in `(a, b)`. -/
def ennrealWorkIoo (A : Measure (ℝ × ℝ)) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Set.Ioo a b ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A

/-- Definitional expansion of `ennrealWorkIoo`. -/
theorem ennrealWorkIoo_def : ennrealWorkIoo = fun (A : Measure (ℝ × ℝ)) (a b : ℝ) ↦
    ∫⁻ p in Set.Ioo a b ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := (rfl)
theorem ennrealWorkIoo_apply (A : Measure (ℝ × ℝ)) (a b : ℝ) :
    ennrealWorkIoo A a b = ∫⁻ p in Set.Ioo a b ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := (rfl)
@[simp, grind =] theorem ennrealWorkIoo_zero_measure (a b : ℝ) : ennrealWorkIoo 0 a b = 0 := by
  simp [ennrealWorkIoo_apply]
@[simp, grind =] theorem ennrealWorkIoo_of_le {a b : ℝ} (hab : b ≤ a) (A : Measure (ℝ × ℝ)) :
    ennrealWorkIoo A a b = 0 := by simp [ennrealWorkIoo_apply, Set.Ioo_eq_empty (not_lt_of_ge hab)]
@[simp, grind =] theorem ennrealWorkIoo_add_measure (A₁ A₂ : Measure (ℝ × ℝ)) (a b : ℝ) :
    ennrealWorkIoo (A₁ + A₂) a b = ennrealWorkIoo A₁ a b + ennrealWorkIoo A₂ a b := by
  simp [ennrealWorkIoo_apply, lintegral_add_measure]
theorem ennrealWorkIoo_mono_measure {A₁ A₂ : Measure (ℝ × ℝ)} (hA : A₁ ≤ A₂) (a b : ℝ) :
    ennrealWorkIoo A₁ a b ≤ ennrealWorkIoo A₂ a b :=
  lintegral_mono' (Measure.restrict_mono Subset.rfl hA) le_rfl
theorem ennrealWorkIoo_le_ennrealWorkIoc (A : Measure (ℝ × ℝ)) (a b : ℝ) :
    ennrealWorkIoo A a b ≤ ennrealWorkIoc A a b :=
  lintegral_mono' (Measure.restrict_mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) le_rfl)
    le_rfl

/-- Translation formula for `ennrealWorkIoo` under `Measure.markedShift`. -/
theorem ennrealWorkIoo_markedShift (A : Measure (ℝ × ℝ)) (t a b : ℝ) :
    ennrealWorkIoo (A.markedShift t) a b = ennrealWorkIoo A (a + t) (b + t) := by
  have hset : ((fun x : ℝ ↦ x - t) ⁻¹' Set.Ioo a b) ×ˢ (Set.univ : Set ℝ) =
      Set.Ioo (a + t) (b + t) ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  rw [ennrealWorkIoo_apply, ennrealWorkIoo_apply,
    setLIntegral_markedShift_prod_univ A t measurableSet_Ioo, hset]
theorem ennrealWorkIoo_eq_zero_of_measure_eq_zero {A : Measure (ℝ × ℝ)} {a b : ℝ}
    (h : A (Set.Ioo a b ×ˢ Set.univ) = 0) : ennrealWorkIoo A a b = 0 := by
  rw [ennrealWorkIoo_apply, Measure.restrict_eq_zero.mpr h, lintegral_zero_measure]
@[fun_prop] theorem measurable_ennrealWorkIoo (a b : ℝ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ ennrealWorkIoo A a b := by
  have hm : MeasurableSet (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  simp_rw [ennrealWorkIoo_apply, ← lintegral_indicator hm]
  exact Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hm)

/-- Splitting `(a, b]` into `(a, b)` and the right endpoint `{b}` when `a < b`. -/
theorem ennrealWorkIoc_eq_ennrealWorkIoo_add_singleton (A : Measure (ℝ × ℝ)) {a b : ℝ} (hab : a <
  b) :
    ennrealWorkIoc A a b =
      ennrealWorkIoo A a b + ∫⁻ p in ({b} : Set ℝ) ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := by
  have hdisj : Disjoint (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) (({b} : Set ℝ) ×ˢ (Set.univ : Set ℝ))
    := by
    rw [Set.disjoint_iff]; rintro ⟨_, _⟩ ⟨⟨⟨_, hxb⟩, _⟩, ⟨hx, _⟩⟩; exact hxb.ne hx
  have hunion : (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) ∪ (({b} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) =
      Set.Ioc a b ×ˢ Set.univ := by rw [← Set.union_prod, Set.Ioo_union_right hab]
  rw [ennrealWorkIoc_apply, ennrealWorkIoo_apply, ← hunion,
    lintegral_union ((measurableSet_singleton b).prod MeasurableSet.univ) hdisj]

/-- Restricting `A` to `(-∞, t)` turns `(a, t]` work into `(a, t)` work. -/
theorem ennrealWorkIoc_restrict_Iio_eq_ennrealWorkIoo (A : Measure (ℝ × ℝ)) (a t : ℝ) :
    ennrealWorkIoc (A.restrict (Set.Iio t ×ˢ Set.univ)) a t = ennrealWorkIoo A a t := by
  have hset : (Set.Ioc a t ×ˢ (Set.univ : Set ℝ)) ∩ (Set.Iio t ×ˢ Set.univ) =
      Set.Ioo a t ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩
  rw [ennrealWorkIoc_apply, ennrealWorkIoo_apply,
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ), hset]

/-- Real-valued incoming service work of configuration `A` arriving in `(a, b]`. -/
def workIoc (A : Measure (ℝ × ℝ)) (a b : ℝ) : ℝ := (ennrealWorkIoc A a b).toReal

/-- Definitional expansion of `workIoc`. -/
theorem workIoc_def : workIoc =
  fun (A : Measure (ℝ × ℝ)) (a b : ℝ) ↦ (ennrealWorkIoc A a b).toReal :=
  (rfl)
theorem workIoc_apply (A : Measure (ℝ × ℝ)) (a b : ℝ) : workIoc A a b =
  (ennrealWorkIoc A a b).toReal :=
  (rfl)
@[simp, grind =] theorem workIoc_zero_measure (a b : ℝ) : workIoc 0 a b = 0 := by
  simp [workIoc_apply]
@[simp, grind =] theorem workIoc_of_le {a b : ℝ} (hab : b ≤ a) (A : Measure (ℝ × ℝ)) :
    workIoc A a b = 0 := by simp [workIoc_apply, hab]
theorem workIoc_nonneg (A : Measure (ℝ × ℝ)) (a b : ℝ) : 0 ≤ workIoc A a b := ENNReal.toReal_nonneg

/-- Service-mark truncation `B_i ∧ n` of a marked configuration `A : Measure (ℝ × ℝ)`. -/
def truncateMarks (A : Measure (ℝ × ℝ)) (n : ℕ) : Measure (ℝ × ℝ) :=
  A.map (fun p ↦ (p.1, min p.2 (n : ℝ)))

/-- Definitional expansion of `truncateMarks`. -/
theorem truncateMarks_def : truncateMarks = fun (A : Measure (ℝ × ℝ)) (n : ℕ) ↦
    A.map (fun p ↦ (p.1, min p.2 (n : ℝ))) := (rfl)
theorem truncateMarks_apply (A : Measure (ℝ × ℝ)) (n : ℕ) :
    truncateMarks A n = A.map (fun p ↦ (p.1, min p.2 (n : ℝ))) := (rfl)
@[fun_prop] theorem measurable_truncateMarks (n : ℕ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ truncateMarks A n :=
  Measure.measurable_map _ (measurable_fst.prodMk (measurable_snd.min measurable_const))

/-- `truncateMarks` commutes with spatial translation `Measure.markedShift`. -/
theorem truncateMarks_markedShift (A : Measure (ℝ × ℝ)) (n : ℕ) (t : ℝ) :
    (truncateMarks A n).markedShift t = truncateMarks (A.markedShift t) n := by
  have hm₁ : Measurable fun p : ℝ × ℝ ↦ (p.1, min p.2 (n : ℝ)) :=
    measurable_fst.prodMk (measurable_snd.min measurable_const)
  have hm₂ : Measurable fun p : ℝ × ℝ ↦ (p.1 - t, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  rw [truncateMarks_apply, Measure.markedShift_def, Measure.markedShift_def, truncateMarks_apply,
    Measure.map_map hm₂ hm₁, Measure.map_map hm₁ hm₂]; rfl

private lemma ennrealWorkIoc_truncateMarks_eq (A : Measure (ℝ × ℝ)) (n : ℕ) (a b : ℝ) :
    ennrealWorkIoc (truncateMarks A n) a b =
      ∫⁻ p in Set.Ioc a b ×ˢ Set.univ, ENNReal.ofReal (min p.2 (n : ℝ)) ∂A := by
  rw [ennrealWorkIoc_apply, truncateMarks_apply]
  have hS : MeasurableSet (Set.Ioc a b ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hm : Measurable fun p : ℝ × ℝ ↦ (p.1, min p.2 (n : ℝ)) :=
    measurable_fst.prodMk (measurable_snd.min measurable_const)
  have hf : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 :=
    ENNReal.measurable_ofReal.comp measurable_snd
  rw [← lintegral_indicator hS, lintegral_map (hf.indicator hS) hm, ← lintegral_indicator hS]
  refine lintegral_congr fun p ↦ ?_; by_cases hp : p.1 ∈ Set.Ioc a b <;> simp [hp]

/-- Truncated interval work is monotone in the truncation level `n`. -/
theorem monotone_ennrealWorkIoc_truncateMarks (A : Measure (ℝ × ℝ)) (a b : ℝ) :
    Monotone fun n : ℕ ↦ ennrealWorkIoc (truncateMarks A n) a b := by
  intro m n hmn; simp_rw [ennrealWorkIoc_truncateMarks_eq]
  refine setLIntegral_mono' (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal (min_le_min_left p.2 (by exact_mod_cast hmn))

/-- Monotone convergence of incoming interval work under mark truncation `B ∧ n ↑ B`. -/
theorem iSup_ennrealWorkIoc_truncateMarks (A : Measure (ℝ × ℝ)) (a b : ℝ) :
    (⨆ n : ℕ, ennrealWorkIoc (truncateMarks A n) a b) = ennrealWorkIoc A a b := by
  simp_rw [ennrealWorkIoc_truncateMarks_eq]
  have hm (n : ℕ) : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (min p.2 (n : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.min measurable_const)
  have hmono : Monotone (fun (n : ℕ) (p : ℝ × ℝ) ↦ ENNReal.ofReal (min p.2 (n : ℝ))) :=
    fun _ _ hmn p ↦ ENNReal.ofReal_le_ofReal (min_le_min_left p.2 (by exact_mod_cast hmn))
  rw [← lintegral_iSup hm hmono, ennrealWorkIoc_apply]
  refine setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ ↦ ?_
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge p.2; exact le_iSup_of_le N (by rw [min_eq_left hN])

end IntervalWork

/-! ### 2. Reich's workload, rational reduction, Giry measurability, and shifts -/

section ReichWorkload

/-- Extended-nonnegative Reich workload at time `0`:
`V_∞(A) = ⨆ u : ℝ≥0, (ennrealWorkIoc A (-u) 0 - u)`. -/
def reichWorkloadENN (A : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ u : ℝ≥0, (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ))

/-- Definitional expansion of `reichWorkloadENN`. -/
theorem reichWorkloadENN_def : reichWorkloadENN = fun A : Measure (ℝ × ℝ) ↦
    ⨆ u : ℝ≥0, (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ)) := (rfl)
theorem reichWorkloadENN_apply (A : Measure (ℝ × ℝ)) :
    reichWorkloadENN A = ⨆ u : ℝ≥0, (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ)) :=
      (rfl)
@[simp, grind =] theorem reichWorkloadENN_zero_measure : reichWorkloadENN 0 = 0 := by
  simp [reichWorkloadENN_apply]

/-- Countable rational reduction of `reichWorkloadENN` to `NNRat` (`ℚ≥0`). -/
theorem reichWorkloadENN_eq_iSup_nnrat (A : Measure (ℝ × ℝ)) :
    reichWorkloadENN A = ⨆ q : NNRat, (ennrealWorkIoc A (-(q : ℝ)) 0 - ENNReal.ofReal (q : ℝ)) := by
  rw [reichWorkloadENN_apply]
  refine le_antisymm (iSup_le fun u ↦ ?_) (iSup_le fun q ↦ le_iSup (fun v : ℝ≥0 ↦
    ennrealWorkIoc A (-(v : ℝ)) 0 - ENNReal.ofReal (v : ℝ)) (q : ℝ≥0))
  rw [tsub_le_iff_right]; refine ennreal_le_of_forall_nnreal_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, huq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right (u : ℝ) (NNReal.coe_pos.mpr hε))
  let qnn : NNRat := ⟨q, by exact_mod_cast (lt_of_le_of_lt u.2 huq).le⟩
  have hq_le : ENNReal.ofReal (qnn : ℝ) ≤ ENNReal.ofReal (u : ℝ) + (ε : ℝ≥0∞) := by
    refine (ENNReal.ofReal_le_ofReal hqε.le).trans_eq ?_
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg u) (NNReal.coe_nonneg ε),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  calc ennrealWorkIoc A (-(u : ℝ)) 0
      ≤ ennrealWorkIoc A (-(qnn : ℝ)) 0 := ennrealWorkIoc_mono_interval A (neg_le_neg huq.le) le_rfl
    _ ≤ (ennrealWorkIoc A (-(qnn : ℝ)) 0 - ENNReal.ofReal (qnn : ℝ)) + ENNReal.ofReal (qnn : ℝ) :=
        le_tsub_add
    _ ≤ ((⨆ r : NNRat, (ennrealWorkIoc A (-(r : ℝ)) 0 - ENNReal.ofReal (r : ℝ))) +
          ENNReal.ofReal (u : ℝ)) + (ε : ℝ≥0∞) := by
        rw [add_assoc]
        exact add_le_add (le_iSup (fun r : NNRat ↦
          ennrealWorkIoc A (-(r : ℝ)) 0 - ENNReal.ofReal (r : ℝ)) qnn) hq_le

/-- Giry measurability of `reichWorkloadENN`. -/
@[fun_prop] theorem measurable_reichWorkloadENN : Measurable reichWorkloadENN := by
  have heq : reichWorkloadENN = fun A : Measure (ℝ × ℝ) ↦
      ⨆ q : NNRat, (ennrealWorkIoc A (-(q : ℝ)) 0 - ENNReal.ofReal (q : ℝ)) :=
    funext reichWorkloadENN_eq_iSup_nnrat
  rw [heq]
  exact Measurable.iSup fun q ↦ (measurable_ennrealWorkIoc (-(q : ℝ)) 0).sub measurable_const

/-- Monotonicity of `reichWorkloadENN` in the configuration `A`. -/
theorem reichWorkloadENN_mono {A₁ A₂ : Measure (ℝ × ℝ)} (hA : A₁ ≤ A₂) :
    reichWorkloadENN A₁ ≤ reichWorkloadENN A₂ := by
  rw [reichWorkloadENN_apply, reichWorkloadENN_apply]
  exact iSup_mono fun u ↦ tsub_le_tsub_right (ennrealWorkIoc_mono_measure hA (-(u : ℝ)) 0) _

/-- Monotone convergence of `reichWorkloadENN` under service-mark truncation `B ∧ n ↑ B`. -/
theorem iSup_reichWorkloadENN_truncateMarks (A : Measure (ℝ × ℝ)) :
    (⨆ n : ℕ, reichWorkloadENN (truncateMarks A n)) = reichWorkloadENN A := by
  simp_rw [reichWorkloadENN_apply]; rw [iSup_comm]
  exact iSup_congr fun u ↦ by rw [ennreal_iSup_sub_const, iSup_ennrealWorkIoc_truncateMarks]

/-- `reichWorkloadENN` depends only on the restriction of `A` to `(-∞, 0] ×ˢ univ`. -/
theorem reichWorkloadENN_restrict_Iic_zero (A : Measure (ℝ × ℝ)) :
    reichWorkloadENN (A.restrict (Set.Iic 0 ×ˢ Set.univ)) = reichWorkloadENN A := by
  simp_rw [reichWorkloadENN_apply]
  exact iSup_congr fun u ↦ by rw [ennrealWorkIoc_restrict_of_subset A Set.Ioc_subset_Iic_self]

/-- Exhausting `(-∞, 0]` by `(-n, 0]` recovers `reichWorkloadENN` as a monotone supremum. -/
theorem iSup_reichWorkloadENN_restrict_Ioc (A : Measure (ℝ × ℝ)) :
    (⨆ n : ℕ, reichWorkloadENN (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ))) =
      reichWorkloadENN A := by
  refine le_antisymm (iSup_le fun _ ↦ reichWorkloadENN_mono Measure.restrict_le_self) ?_
  rw [reichWorkloadENN_apply]; refine iSup_le fun u ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (u : ℝ)
  rw [← ennrealWorkIoc_restrict_of_subset A (Set.Ioc_subset_Ioc_left (neg_le_neg hn))]
  exact le_trans (le_iSup (fun v : ℝ≥0 ↦ ennrealWorkIoc _ (-(v : ℝ)) 0 - ENNReal.ofReal (v : ℝ)) u)
    (le_iSup (fun m : ℕ ↦ reichWorkloadENN (A.restrict (Set.Ioc (-(m : ℝ)) 0 ×ˢ Set.univ))) n)

/-- Real-valued Reich workload at time `0`, `V(A) = (reichWorkloadENN A).toReal`. -/
def reichWorkload (A : Measure (ℝ × ℝ)) : ℝ := (reichWorkloadENN A).toReal

/-- Definitional expansion of `reichWorkload`. -/
theorem reichWorkload_def : reichWorkload = fun A : Measure (ℝ × ℝ) ↦ (reichWorkloadENN A).toReal :=
  (rfl)
theorem reichWorkload_apply (A : Measure (ℝ × ℝ)) : reichWorkload A = (reichWorkloadENN A).toReal :=
  (rfl)
@[simp, grind =] theorem reichWorkload_zero_measure : reichWorkload 0 = 0 := by
  simp [reichWorkload_apply]
theorem reichWorkload_nonneg (A : Measure (ℝ × ℝ)) : 0 ≤ reichWorkload A := ENNReal.toReal_nonneg
@[fun_prop] theorem measurable_reichWorkload : Measurable reichWorkload :=
  ENNReal.measurable_toReal.comp measurable_reichWorkloadENN

/-- Monotonicity of real Reich workload when the larger configuration has finite workload. -/
theorem reichWorkload_mono {A₁ A₂ : Measure (ℝ × ℝ)} (hA : A₁ ≤ A₂)
    (hfin : reichWorkloadENN A₂ < ⊤) : reichWorkload A₁ ≤ reichWorkload A₂ :=
  ENNReal.toReal_mono hfin.ne (reichWorkloadENN_mono hA)

/-- Convergence of real Reich workload under mark truncation `B ∧ n ↑ B` when `V_∞(A) < ∞`. -/
theorem tendsto_reichWorkload_truncateMarks {A : Measure (ℝ × ℝ)} (hfin : reichWorkloadENN A < ⊤) :
    Tendsto (fun n : ℕ ↦ reichWorkload (truncateMarks A n)) atTop (𝓝 (reichWorkload A)) := by
  have hmono : Monotone fun n : ℕ ↦ reichWorkloadENN (truncateMarks A n) := fun _ _ hmn ↦
    iSup_mono fun u ↦ tsub_le_tsub_right (monotone_ennrealWorkIoc_truncateMarks A _ _ hmn) _
  exact (ENNReal.tendsto_toReal hfin.ne).comp
    ((iSup_reichWorkloadENN_truncateMarks A) ▸ tendsto_atTop_iSup hmono)

/-- Convergence of real Reich workload along truncations `A|_{(-n, 0]}` when `V_∞(A) < ∞`. -/
theorem tendsto_reichWorkload_restrict_Ioc {A : Measure (ℝ × ℝ)} (hfin : reichWorkloadENN A < ⊤) :
    Tendsto (fun n : ℕ ↦ reichWorkload (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)))
      atTop (𝓝 (reichWorkload A)) := by
  have hmono : Monotone fun n : ℕ ↦
      reichWorkloadENN (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)) := fun _ _ hmn ↦
    reichWorkloadENN_mono (Measure.restrict_mono
      (Set.prod_mono (Set.Ioc_subset_Ioc_left (neg_le_neg (Nat.cast_le.mpr hmn))) Subset.rfl)
        le_rfl)
  exact (ENNReal.tendsto_toReal hfin.ne).comp
    ((iSup_reichWorkloadENN_restrict_Ioc A) ▸ tendsto_atTop_iSup hmono)

/-- Time-shifted Reich workload `V_t(A) = V(A.markedShift t)`. -/
def reichWorkloadAt (A : Measure (ℝ × ℝ)) (t : ℝ) : ℝ := reichWorkload (A.markedShift t)

/-- Definitional expansion of `reichWorkloadAt`. -/
theorem reichWorkloadAt_def :
    reichWorkloadAt = fun (A : Measure (ℝ × ℝ)) (t : ℝ) ↦ reichWorkload (A.markedShift t) := (rfl)
theorem reichWorkloadAt_apply (A : Measure (ℝ × ℝ)) (t : ℝ) :
    reichWorkloadAt A t = reichWorkload (A.markedShift t) := (rfl)
@[simp, grind =] theorem reichWorkloadAt_zero (A : Measure (ℝ × ℝ)) :
    reichWorkloadAt A 0 = reichWorkload A := by simp [reichWorkloadAt_apply]
@[simp, grind =] theorem reichWorkloadAt_zero_measure (t : ℝ) : reichWorkloadAt 0 t = 0 := by
  simp [reichWorkloadAt_apply]
theorem reichWorkloadAt_nonneg (A : Measure (ℝ × ℝ)) (t : ℝ) : 0 ≤ reichWorkloadAt A t :=
  reichWorkload_nonneg _
theorem reichWorkloadAt_markedShift (A : Measure (ℝ × ℝ)) (s t : ℝ) :
    reichWorkloadAt (A.markedShift s) t = reichWorkloadAt A (s + t) := by
  rw [reichWorkloadAt_apply, reichWorkloadAt_apply, Measure.markedShift_markedShift]
@[fun_prop] theorem measurable_reichWorkloadAt (t : ℝ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ reichWorkloadAt A t :=
  measurable_reichWorkload.comp (Measure.measurable_markedShift t)

/-- Joint Giry measurability of `(t, A) ↦ reichWorkloadAt A t` truncated to locally finite
configurations along a countable spatial cover. -/
theorem measurable_indicator_forall_lt_top_reichWorkloadAt {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = Set.univ) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      {q : ℝ × Measure (ℝ × ℝ) | ∀ n, q.2 (F n ×ˢ Set.univ) < ∞}.indicator
        (fun q ↦ reichWorkloadAt q.2 q.1) p := by
  let S : Set (ℝ × Measure (ℝ × ℝ)) := {q | ∀ n, q.2 (F n ×ˢ Set.univ) < ∞}
  have heq : (fun p : ℝ × Measure (ℝ × ℝ) ↦ S.indicator (fun q ↦ reichWorkloadAt q.2 q.1) p) =
      fun p ↦ reichWorkload (S.indicator (fun q ↦ q.2.markedShift q.1) p) := by
    ext p; by_cases hp : p ∈ S <;> simp [hp, reichWorkloadAt_apply]
  rw [heq]; exact measurable_reichWorkload.comp
    (Measure.measurable_indicator_forall_lt_top_markedShift hF hcover)

/-- Extended-nonnegative pre-arrival workload `V_{t-}(A)` strictly before time `t`. -/
def preArrivalWorkloadENN (A : Measure (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ u : ℝ≥0, if 0 < u then ennrealWorkIoo A (t - (u : ℝ)) t - ENNReal.ofReal (u : ℝ) else 0

/-- Definitional expansion of `preArrivalWorkloadENN`. -/
theorem preArrivalWorkloadENN_def : preArrivalWorkloadENN = fun (A : Measure (ℝ × ℝ)) (t : ℝ) ↦
    ⨆ u : ℝ≥0, if 0 < u then ennrealWorkIoo A (t - (u : ℝ)) t - ENNReal.ofReal (u : ℝ) else 0 :=
  (rfl)
theorem preArrivalWorkloadENN_apply (A : Measure (ℝ × ℝ)) (t : ℝ) : preArrivalWorkloadENN A t =
    ⨆ u : ℝ≥0, if 0 < u then ennrealWorkIoo A (t - (u : ℝ)) t - ENNReal.ofReal (u : ℝ) else 0 :=
  (rfl)
@[simp, grind =] theorem preArrivalWorkloadENN_zero_measure (t : ℝ) :
    preArrivalWorkloadENN 0 t = 0 := by simp [preArrivalWorkloadENN_apply]

/-- Pre-arrival workload equals the Reich workload of `(A|_{(-∞, t) ×ˢ univ}).markedShift t`. -/
theorem preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkloadENN A t =
      reichWorkloadENN ((A.restrict (Set.Iio t ×ˢ Set.univ)).markedShift t) := by
  rw [preArrivalWorkloadENN_apply, reichWorkloadENN_apply]; refine iSup_congr fun u ↦ ?_
  by_cases hu : 0 < u
  · simp [hu, ennrealWorkIoc_markedShift, neg_add_eq_sub,
    ennrealWorkIoc_restrict_Iio_eq_ennrealWorkIoo]
  · simp [le_antisymm (not_lt.mp hu) u.2]

/-- Countable rational reduction of `preArrivalWorkloadENN` to positive `NNRat`. -/
theorem preArrivalWorkloadENN_eq_iSup_nnrat (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkloadENN A t =
      ⨆ q : {q : NNRat // 0 < q}, (ennrealWorkIoo A (t - (q : ℝ)) t - ENNReal.ofReal (q : ℝ)) := by
  rw [preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio, reichWorkloadENN_eq_iSup_nnrat]
  refine le_antisymm (iSup_le fun q ↦ ?_) (iSup_le fun q ↦ ?_)
  · by_cases hq : 0 < q
    · refine le_iSup_of_le ⟨q, hq⟩ ?_
      rw [ennrealWorkIoc_markedShift, neg_add_eq_sub, zero_add,
        ennrealWorkIoc_restrict_Iio_eq_ennrealWorkIoo]
    · simp [le_antisymm (not_lt.mp hq) q.2]
  · refine le_iSup_of_le (q : NNRat) ?_
    rw [ennrealWorkIoc_markedShift, neg_add_eq_sub, zero_add,
      ennrealWorkIoc_restrict_Iio_eq_ennrealWorkIoo]

/-- Expressing `preArrivalWorkloadENN` in terms of `A.markedShift t`. -/
theorem preArrivalWorkloadENN_eq_markedShift (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkloadENN A t = ⨆ u : ℝ≥0,
      if 0 < u then ennrealWorkIoo (A.markedShift t) (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ) else 0
        := by
  rw [preArrivalWorkloadENN_apply]; refine iSup_congr fun u ↦ ?_
  by_cases hu : 0 < u <;> simp [hu, ennrealWorkIoo_markedShift, sub_eq_neg_add]

/-- Giry measurability of `A ↦ preArrivalWorkloadENN A t` for fixed `t : ℝ`. -/
@[fun_prop] theorem measurable_preArrivalWorkloadENN (t : ℝ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ preArrivalWorkloadENN A t := by
  have heq : (fun A : Measure (ℝ × ℝ) ↦ preArrivalWorkloadENN A t) =
      fun A ↦ ⨆ q : {q : NNRat // 0 < q},
        (ennrealWorkIoo A (t - (q : ℝ)) t - ENNReal.ofReal (q : ℝ)) :=
    funext fun A ↦ preArrivalWorkloadENN_eq_iSup_nnrat A t
  rw [heq]
  exact Measurable.iSup fun q ↦ (measurable_ennrealWorkIoo (t - (q : ℝ)) t).sub measurable_const

/-- Real-valued pre-arrival workload `V_{t-}(A)` strictly before time `t`. -/
def preArrivalWorkload (A : Measure (ℝ × ℝ)) (t : ℝ) : ℝ := (preArrivalWorkloadENN A t).toReal

/-- Definitional expansion of `preArrivalWorkload`. -/
theorem preArrivalWorkload_def : preArrivalWorkload = fun (A : Measure (ℝ × ℝ)) (t : ℝ) ↦
    (preArrivalWorkloadENN A t).toReal := (rfl)
theorem preArrivalWorkload_apply (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkload A t = (preArrivalWorkloadENN A t).toReal := (rfl)
@[simp, grind =] theorem preArrivalWorkload_zero_measure (t : ℝ) : preArrivalWorkload 0 t = 0 := by
  simp [preArrivalWorkload_apply]
theorem preArrivalWorkload_nonneg (A : Measure (ℝ × ℝ)) (t : ℝ) : 0 ≤ preArrivalWorkload A t :=
  ENNReal.toReal_nonneg

/-- `preArrivalWorkload A t` equals `reichWorkloadAt` of `A.restrict (Set.Iio t ×ˢ Set.univ)`. -/
theorem preArrivalWorkload_eq_reichWorkloadAt_restrict_Iio (A : Measure (ℝ × ℝ)) (t : ℝ) :
    preArrivalWorkload A t = reichWorkloadAt (A.restrict (Set.Iio t ×ˢ Set.univ)) t := by
  rw [preArrivalWorkload_apply, preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio,
    reichWorkloadAt_apply, reichWorkload_apply]

/-- `preArrivalWorkload A t` depends only on `A.restrict (Set.Iio t ×ˢ Set.univ)`. -/
theorem preArrivalWorkload_congr_restrict_Iio {A₁ A₂ : Measure (ℝ × ℝ)} {t : ℝ}
    (h : A₁.restrict (Set.Iio t ×ˢ Set.univ) = A₂.restrict (Set.Iio t ×ˢ Set.univ)) :
    preArrivalWorkload A₁ t = preArrivalWorkload A₂ t := by
  rw [preArrivalWorkload_eq_reichWorkloadAt_restrict_Iio, h,
    ← preArrivalWorkload_eq_reichWorkloadAt_restrict_Iio]

@[fun_prop] theorem measurable_preArrivalWorkload (t : ℝ) :
    Measurable fun A : Measure (ℝ × ℝ) ↦ preArrivalWorkload A t :=
  ENNReal.measurable_toReal.comp (measurable_preArrivalWorkloadENN t)

/-- Joint Giry measurability of `(t, A) ↦ preArrivalWorkload A t` truncated to locally finite
configurations along a countable spatial cover. -/
theorem measurable_indicator_forall_lt_top_preArrivalWorkload {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = Set.univ) :
    Measurable fun p : ℝ × Measure (ℝ × ℝ) ↦
      {q : ℝ × Measure (ℝ × ℝ) | ∀ n, q.2 (F n ×ˢ Set.univ) < ∞}.indicator
        (fun q ↦ preArrivalWorkload q.2 q.1) p := by
  let S : Set (ℝ × Measure (ℝ × ℝ)) := {q | ∀ n, q.2 (F n ×ˢ Set.univ) < ∞}
  have heq : (fun p : ℝ × Measure (ℝ × ℝ) ↦ S.indicator (fun q ↦ preArrivalWorkload q.2 q.1) p) =
      fun p ↦ preArrivalWorkload (S.indicator (fun q ↦ q.2.markedShift q.1) p) 0 := by
    ext p; by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem hp, preArrivalWorkload_apply,
        preArrivalWorkload_apply, preArrivalWorkloadENN_eq_markedShift,
        preArrivalWorkloadENN_eq_markedShift, Measure.markedShift_zero]
    · simp [hp]
  rw [heq]; exact (measurable_preArrivalWorkload 0).comp
    (Measure.measurable_indicator_forall_lt_top_markedShift hF hcover)

/-- Exact decomposition of shifted Reich workload into pre-arrival workload plus the mass at `t`. -/
theorem reichWorkloadENN_markedShift_eq_preArrivalWorkloadENN_add (A : Measure (ℝ × ℝ)) (t : ℝ) :
    reichWorkloadENN (A.markedShift t) =
      preArrivalWorkloadENN A t + ∫⁻ p in ({t} : Set ℝ) ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A := by
  let jump := ∫⁻ p in ({t} : Set ℝ) ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A
  have hle_rhs : reichWorkloadENN (A.markedShift t) ≤ preArrivalWorkloadENN A t + jump := by
    rw [reichWorkloadENN_apply]; refine iSup_le fun u ↦ ?_
    by_cases hu : 0 < u
    · have hlt : t - (u : ℝ) < t := sub_lt_self t (NNReal.coe_pos.mpr hu)
      rw [ennrealWorkIoc_markedShift, neg_add_eq_sub, zero_add,
        ennrealWorkIoc_eq_ennrealWorkIoo_add_singleton A hlt]
      have hts : (ennrealWorkIoo A (t - (u : ℝ)) t + jump) - ENNReal.ofReal (u : ℝ) ≤
          (ennrealWorkIoo A (t - (u : ℝ)) t - ENNReal.ofReal (u : ℝ)) + jump := by
        simpa [add_zero] using (ennreal_tsub_add_le (x := ennrealWorkIoo A (t - (u : ℝ)) t)
          (y := jump) (c := ENNReal.ofReal (u : ℝ)) (d := 0))
      refine hts.trans (add_le_add_left ?_ jump)
      rw [preArrivalWorkloadENN_apply]
      exact le_iSup_of_le u (by simp [hu])
    · simp [le_antisymm (not_lt.mp hu) u.2]
  have hjump_le (v : {v : ℝ≥0 // 0 < v}) :
      jump - ENNReal.ofReal (v : ℝ) ≤ reichWorkloadENN (A.markedShift t) := by
    have hstep : jump ≤ ennrealWorkIoc (A.markedShift t) (-(v : ℝ)) 0 := by
      rw [ennrealWorkIoc_markedShift, neg_add_eq_sub, zero_add,
        ennrealWorkIoc_eq_ennrealWorkIoo_add_singleton A (sub_lt_self t (NNReal.coe_pos.mpr v.2))]
      exact le_add_self
    exact (tsub_le_tsub_right hstep _).trans (le_iSup (fun w : ℝ≥0 ↦
      ennrealWorkIoc (A.markedShift t) (-(w : ℝ)) 0 - ENNReal.ofReal (w : ℝ)) (v : ℝ≥0))
  have hge_rhs : preArrivalWorkloadENN A t + jump ≤ reichWorkloadENN (A.markedShift t) := by
    rw [preArrivalWorkloadENN_apply, ENNReal.iSup_add _]; refine iSup_le fun u ↦ ?_
    by_cases hu : 0 < u
    · by_cases hle : ENNReal.ofReal (u : ℝ) ≤ ennrealWorkIoo A (t - (u : ℝ)) t
      · have hlt : t - (u : ℝ) < t := sub_lt_self t (NNReal.coe_pos.mpr hu)
        have hshift : ennrealWorkIoc A (t - (u : ℝ)) t =
            ennrealWorkIoc (A.markedShift t) (-(u : ℝ)) 0 := by
          rw [ennrealWorkIoc_markedShift, neg_add_eq_sub, zero_add]
        simp only [hu, ↓reduceIte]
        rw [add_comm _ jump, ← ennreal_add_tsub_assoc hle ENNReal.ofReal_ne_top, add_comm jump _,
          ← ennrealWorkIoc_eq_ennrealWorkIoo_add_singleton A hlt, hshift]
        exact le_iSup (fun v : ℝ≥0 ↦ ennrealWorkIoc (A.markedShift t) (-(v : ℝ)) 0 -
          ENNReal.ofReal (v : ℝ)) u
      · simp only [hu, ↓reduceIte, tsub_eq_zero_of_le (lt_of_not_ge hle).le, zero_add]
        rw [← iSup_ofReal_sub_pos (a := jump)]; exact iSup_le hjump_le
    · simp only [hu, ↓reduceIte, zero_add]; rw [← iSup_ofReal_sub_pos (a := jump)]
      exact iSup_le hjump_le
  exact le_antisymm hle_rhs hge_rhs

/-- Pre-arrival workload agrees with `reichWorkloadENN (A.markedShift t)` when `A` has no atom at
`t`. -/
theorem preArrivalWorkloadENN_eq_reichWorkloadENN_of_apply_singleton_eq_zero
    {A : Measure (ℝ × ℝ)} {t : ℝ} (ht : A ({t} ×ˢ Set.univ) = 0) :
    preArrivalWorkloadENN A t = reichWorkloadENN (A.markedShift t) := by
  rw [reichWorkloadENN_markedShift_eq_preArrivalWorkloadENN_add,
    Measure.restrict_eq_zero.mpr ht, lintegral_zero_measure, add_zero]

/-- Real pre-arrival workload agrees with `reichWorkloadAt` when `A` has no atom at `t`. -/
theorem preArrivalWorkload_eq_reichWorkloadAt_of_apply_singleton_eq_zero
    {A : Measure (ℝ × ℝ)} {t : ℝ} (ht : A ({t} ×ˢ Set.univ) = 0) :
    preArrivalWorkload A t = reichWorkloadAt A t := by
  rw [preArrivalWorkload_apply, reichWorkloadAt_apply, reichWorkload_apply,
    preArrivalWorkloadENN_eq_reichWorkloadENN_of_apply_singleton_eq_zero ht]

/-- Jump identity at an isolated arrival atom `(t, b)` with `b ≥ 0`. -/
theorem reichWorkloadAt_eq_preArrivalWorkload_add_of_restrict_singleton
    {A : Measure (ℝ × ℝ)} {t b : ℝ} (hb : 0 ≤ b)
    (hsingle : A.restrict (({t} : Set ℝ) ×ˢ Set.univ) = Measure.dirac (t, b))
    (hfin : reichWorkloadENN (A.markedShift t) < ⊤) :
    reichWorkloadAt A t = preArrivalWorkload A t + b := by
  have hjump : (∫⁻ p in ({t} : Set ℝ) ×ˢ Set.univ, ENNReal.ofReal p.2 ∂A) = ENNReal.ofReal b := by
    rw [hsingle]; exact lintegral_snd_ofReal_dirac (t, b)
  have heq : reichWorkloadENN (A.markedShift t) = preArrivalWorkloadENN A t + ENNReal.ofReal b := by
    rw [reichWorkloadENN_markedShift_eq_preArrivalWorkloadENN_add, hjump]
  have hpre_fin : preArrivalWorkloadENN A t ≠ ⊤ := fun htop ↦
    hfin.ne (by rw [htop, top_add] at heq; exact heq)
  rw [reichWorkloadAt_apply, reichWorkload_apply, heq,
    ENNReal.toReal_add hpre_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb,
    preArrivalWorkload_apply]

end ReichWorkload

end Papers.arxiv_2609_25084

end
