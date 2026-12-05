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


public import Papers.arxiv_2609_25084.ReichWorkload

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.Sub

/-!
# Parallel-Service Workload, Excess Functional, and Pathwise Balance

This module formalizes the immediate parallel-service residual workload `S(A)`, the excess
functional `D(A) = V(A) - S(A)`, monotonicity of `D(A)` under point insertion and thinning
domination `0 ≤ D(A) ≤ D(Â)`, and pathwise quadratic workload balance on `[0, T]`.

## Main declarations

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


/-! ### 3. Parallel-service workload, excess, and Lemma 2.3 -/

section ParallelExcess

/-- Extended-nonnegative parallel-service residual workload at time `0`. -/
def parallelWorkloadENN (A : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p in Set.Iic (0 : ℝ) ×ˢ Set.univ, ENNReal.ofReal (max 0 (p.2 + p.1)) ∂A

/-- Definitional expansion of `parallelWorkloadENN`. -/
theorem parallelWorkloadENN_def : parallelWorkloadENN = fun A : Measure (ℝ × ℝ) ↦
    ∫⁻ p in Set.Iic (0 : ℝ) ×ˢ Set.univ, ENNReal.ofReal (max 0 (p.2 + p.1)) ∂A := (rfl)
theorem parallelWorkloadENN_apply (A : Measure (ℝ × ℝ)) : parallelWorkloadENN A =
    ∫⁻ p in Set.Iic (0 : ℝ) ×ˢ Set.univ, ENNReal.ofReal (max 0 (p.2 + p.1)) ∂A := (rfl)
@[simp, grind =] theorem parallelWorkloadENN_zero_measure : parallelWorkloadENN 0 = 0 := by
  simp [parallelWorkloadENN_apply]
@[simp, grind =] theorem parallelWorkloadENN_add_measure (A₁ A₂ : Measure (ℝ × ℝ)) :
    parallelWorkloadENN (A₁ + A₂) = parallelWorkloadENN A₁ + parallelWorkloadENN A₂ := by
  simp [parallelWorkloadENN_apply, lintegral_add_measure]
@[simp, grind =] theorem parallelWorkloadENN_dirac (t b : ℝ) :
    parallelWorkloadENN (Measure.dirac (t, b)) = if t ≤ 0 then ENNReal.ofReal (max 0 (b +
      t)) else 0 := by
  classical
  have hm : MeasurableSet (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have hf : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_snd.add measurable_fst))
  rw [parallelWorkloadENN_apply, ← lintegral_indicator hm, lintegral_dirac' _ (hf.indicator hm),
    Set.indicator_apply]
  by_cases ht : t ≤ 0 <;> simp [ht]
theorem parallelWorkloadENN_mono {A₁ A₂ : Measure (ℝ × ℝ)} (hA : A₁ ≤ A₂) :
    parallelWorkloadENN A₁ ≤ parallelWorkloadENN A₂ :=
  lintegral_mono' (Measure.restrict_mono Subset.rfl hA) le_rfl
@[fun_prop] theorem measurable_parallelWorkloadENN : Measurable parallelWorkloadENN := by
  have hm : MeasurableSet (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  rw [parallelWorkloadENN_def]; simp_rw [← lintegral_indicator hm]
  exact Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
    (measurable_const.max (measurable_snd.add measurable_fst))).indicator hm)

/-- Real-valued parallel-service residual workload at time `0`. -/
def parallelWorkload (A : Measure (ℝ × ℝ)) : ℝ := (parallelWorkloadENN A).toReal

/-- Definitional expansion of `parallelWorkload`. -/
theorem parallelWorkload_def : parallelWorkload =
  fun A : Measure (ℝ × ℝ) ↦ (parallelWorkloadENN A).toReal :=
  (rfl)
theorem parallelWorkload_apply (A : Measure (ℝ × ℝ)) : parallelWorkload A =
  (parallelWorkloadENN A).toReal :=
  (rfl)
@[simp, grind =] theorem parallelWorkload_zero_measure : parallelWorkload 0 = 0 := by
  simp [parallelWorkload_apply]
theorem parallelWorkload_nonneg (A : Measure (ℝ × ℝ)) : 0 ≤ parallelWorkload A :=
  ENNReal.toReal_nonneg
@[fun_prop] theorem measurable_parallelWorkload : Measurable parallelWorkload :=
  ENNReal.measurable_toReal.comp measurable_parallelWorkloadENN

/-- Additivity of real parallel-service workload when both summands are finite. -/
theorem parallelWorkload_add_measure {A₁ A₂ : Measure (ℝ × ℝ)}
    (h₁ : parallelWorkloadENN A₁ < ⊤) (h₂ : parallelWorkloadENN A₂ < ⊤) :
    parallelWorkload (A₁ + A₂) = parallelWorkload A₁ + parallelWorkload A₂ := by
  rw [parallelWorkload_apply, parallelWorkloadENN_add_measure, ENNReal.toReal_add h₁.ne h₂.ne,
    parallelWorkload_apply, parallelWorkload_apply]
@[simp, grind =] theorem parallelWorkload_dirac (t b : ℝ) :
    parallelWorkload (Measure.dirac (t, b)) = if t ≤ 0 then max 0 (b + t) else 0 := by
  rw [parallelWorkload_apply, parallelWorkloadENN_dirac]; split_ifs
  · simp [ENNReal.toReal_ofReal', max_comm]
  · simp

/-- Excess workload over parallel service: `D(A) = V(A) - S(A)`. -/
def workloadExcess (A : Measure (ℝ × ℝ)) : ℝ := reichWorkload A - parallelWorkload A

/-- Definitional expansion of `workloadExcess`. -/
theorem workloadExcess_def :
    workloadExcess = fun A : Measure (ℝ × ℝ) ↦ reichWorkload A - parallelWorkload A := (rfl)
theorem workloadExcess_apply (A : Measure (ℝ × ℝ)) :
    workloadExcess A = reichWorkload A - parallelWorkload A := (rfl)
@[simp, grind =] theorem workloadExcess_zero_measure : workloadExcess 0 = 0 := by
  simp [workloadExcess_apply]
@[fun_prop] theorem measurable_workloadExcess : Measurable workloadExcess :=
  measurable_reichWorkload.sub measurable_parallelWorkload

/-- Inserting an arrival `(-v, b)` increases `reichWorkloadENN` by at most `ENNReal.ofReal b`. -/
theorem reichWorkloadENN_add_dirac_le (A : Measure (ℝ × ℝ)) (v b : ℝ) :
    reichWorkloadENN (A + Measure.dirac (-v, b)) ≤ reichWorkloadENN A + ENNReal.ofReal b := by
  rw [reichWorkloadENN_apply]; refine iSup_le fun u ↦ ?_
  rw [ennrealWorkIoc_add_measure, ennrealWorkIoc_dirac]
  have hdir : (if -v ∈ Set.Ioc (-(u : ℝ)) 0 then ENNReal.ofReal b else 0) ≤ ENNReal.ofReal b := by
    split_ifs <;> simp
  calc (ennrealWorkIoc A (-(u : ℝ)) 0 +
        if -v ∈ Set.Ioc (-(u : ℝ)) 0 then ENNReal.ofReal b else 0) - ENNReal.ofReal (u : ℝ)
      ≤ (ennrealWorkIoc A (-(u : ℝ)) 0 + ENNReal.ofReal b) - ENNReal.ofReal (u : ℝ) :=
        tsub_le_tsub_right (add_le_add_right hdir _) _
    _ ≤ (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ)) + ENNReal.ofReal b := by
        simpa [add_zero] using (ennreal_tsub_add_le (x := ennrealWorkIoc A (-(u : ℝ)) 0)
          (y := ENNReal.ofReal b) (c := ENNReal.ofReal (u : ℝ)) (d := 0))
    _ ≤ reichWorkloadENN A + ENNReal.ofReal b := by
      rw [reichWorkloadENN_apply]
      exact add_le_add_left
        (le_iSup (fun w : ℝ≥0 ↦ ennrealWorkIoc A (-(w : ℝ)) 0 - ENNReal.ofReal (w : ℝ)) u) _

/-- Inserting an arrival `(-v, b)` preserves finiteness of `reichWorkloadENN`. -/
theorem reichWorkloadENN_add_dirac_lt_top {A : Measure (ℝ × ℝ)}
    (hfin : reichWorkloadENN A < ⊤) (v b : ℝ) :
    reichWorkloadENN (A + Measure.dirac (-v, b)) < ⊤ :=
  (reichWorkloadENN_add_dirac_le A v b).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin,
    ENNReal.ofReal_lt_top⟩)

private lemma reichWorkloadENN_add_dirac_real_lt_top {A : Measure (ℝ × ℝ)}
    (hfin : reichWorkloadENN A < ⊤) (t b : ℝ) :
    reichWorkloadENN (A + Measure.dirac (t, b)) < ⊤ := by
  by_cases ht : t ≤ 0
  · rw [show (t, b) = (-(-t), b) from Prod.ext (neg_neg t).symm rfl]
    exact reichWorkloadENN_add_dirac_lt_top hfin (-t) b
  · have hVeq : reichWorkloadENN (A + Measure.dirac (t, b)) = reichWorkloadENN A := by
      rw [reichWorkloadENN_apply, reichWorkloadENN_apply]
      exact iSup_congr fun u ↦ by rw [ennrealWorkIoc_add_measure, ennrealWorkIoc_dirac]; simp [ht]
    rwa [hVeq]

private lemma parallelWorkloadENN_add_dirac_lt_top {A : Measure (ℝ × ℝ)}
    (hfin : parallelWorkloadENN A < ⊤) (t b : ℝ) :
    parallelWorkloadENN (A + Measure.dirac (t, b)) < ⊤ := by
  rw [parallelWorkloadENN_add_measure, parallelWorkloadENN_dirac]
  refine ENNReal.add_lt_top.mpr ⟨hfin, ?_⟩; split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

/-- Extended-nonnegative insertion lower bound:
`V_∞(A) + max 0 (b - v) ≤ V_∞(A + δ_{(-v, b)})` for `v ≥ 0` and any `b : ℝ`. -/
theorem reichWorkloadENN_add_dirac_ge (A : Measure (ℝ × ℝ)) {v b : ℝ} (hv : 0 ≤ v) :
    reichWorkloadENN A + ENNReal.ofReal (max 0 (b - v)) ≤
      reichWorkloadENN (A + Measure.dirac (-v, b)) := by
  by_cases hbv : b ≤ v
  · rw [max_eq_left (sub_nonpos.mpr hbv), ENNReal.ofReal_zero, add_zero]
    exact reichWorkloadENN_mono (Measure.le_add_right le_rfl)
  · have hvb : v < b := lt_of_not_ge hbv
    rw [max_eq_right (sub_nonneg.mpr hvb.le), reichWorkloadENN_apply, ENNReal.iSup_add _]
    refine iSup_le fun u ↦ ?_
    by_cases hfast : v < (u : ℝ) ∧ ENNReal.ofReal (u : ℝ) ≤ ennrealWorkIoc A (-(u : ℝ)) 0
    · have hmem : -v ∈ Set.Ioc (-(u : ℝ)) 0 := ⟨neg_lt_neg hfast.1, neg_nonpos.mpr hv⟩
      have hw : ennrealWorkIoc (A + Measure.dirac (-v, b)) (-(u : ℝ)) 0 =
          ennrealWorkIoc A (-(u : ℝ)) 0 + ENNReal.ofReal b := by
        rw [ennrealWorkIoc_add_measure, ennrealWorkIoc_dirac]; simp [hmem]
      calc (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ)) + ENNReal.ofReal (b - v)
          ≤ (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ)) + ENNReal.ofReal b :=
              add_le_add_right (ENNReal.ofReal_le_ofReal (sub_le_self b hv)) _
        _ = (ennrealWorkIoc A (-(u : ℝ)) 0 + ENNReal.ofReal b) - ENNReal.ofReal (u : ℝ) := by
              rw [add_comm _ (ENNReal.ofReal b), add_comm (ennrealWorkIoc A _ _) (ENNReal.ofReal b),
                ennreal_add_tsub_assoc hfast.2 ENNReal.ofReal_ne_top]
        _ = ennrealWorkIoc (A + Measure.dirac (-v, b)) (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ) := by
          rw [hw]
        _ ≤ reichWorkloadENN (A + Measure.dirac (-v, b)) := by
          rw [reichWorkloadENN_apply]
          exact le_iSup (fun z : ℝ≥0 ↦
              ennrealWorkIoc (A + Measure.dirac (-v, b)) (-(z : ℝ)) 0 - ENNReal.ofReal (z : ℝ)) u
    · refine ennreal_le_of_forall_nnreal_pos_le_add fun ε hε ↦ ?_
      let γ : ℝ := min (ε : ℝ) ((b - v) / 2)
      have hγpos : 0 < γ := lt_min hε.pos (half_pos (sub_pos.mpr hvb))
      have hγb : γ < b - v := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hvb))
      let w : ℝ≥0 := ⟨v + γ, add_nonneg hv hγpos.le⟩
      have hw_val : (w : ℝ) = v + γ := rfl
      have hmemw : -v ∈ Set.Ioc (-(w : ℝ)) 0 := ⟨neg_lt_neg (by linarith), neg_nonpos.mpr hv⟩
      have hle_b : ENNReal.ofReal (w : ℝ) ≤ ENNReal.ofReal b :=
        ENNReal.ofReal_le_ofReal (by linarith)
      have hsub_eq : ENNReal.ofReal b - ENNReal.ofReal (w : ℝ) = ENNReal.ofReal (b - v - γ) := by
        rw [show (w : ℝ) = v + γ from rfl, ← ENNReal.ofReal_sub b (add_nonneg hv hγpos.le)]
        congr 1; ring
      have hbase_le : ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ) ≤
          ennrealWorkIoc A (-(w : ℝ)) 0 := by
        by_cases huv : v < (u : ℝ)
        · rw [tsub_eq_zero_of_le (lt_of_not_ge fun h ↦ hfast ⟨huv, h⟩).le]; exact zero_le
        · exact tsub_le_self.trans (ennrealWorkIoc_mono_interval A
            (neg_le_neg (by linarith [not_lt.mp huv])) le_rfl)
      have hsub_add : ENNReal.ofReal (b - v) ≤ ENNReal.ofReal (b - v - γ) + ENNReal.ofReal γ := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hγb.le) hγpos.le];
          exact ENNReal.ofReal_le_ofReal (by linarith)
      have hwork_le : ennrealWorkIoc A (-(w : ℝ)) 0 + ENNReal.ofReal b =
          ennrealWorkIoc (A + Measure.dirac (-v, b)) (-(w : ℝ)) 0 := by
        rw [ennrealWorkIoc_add_measure, ennrealWorkIoc_dirac]; simp [hmemw]
      have hmain : ennrealWorkIoc A (-(w : ℝ)) 0 + ENNReal.ofReal (b - v - γ) ≤
          reichWorkloadENN (A + Measure.dirac (-v, b)) := by
        rw [← hsub_eq, ← ennreal_add_tsub_assoc hle_b ENNReal.ofReal_ne_top, hwork_le]
        rw [reichWorkloadENN_apply]
        exact le_iSup (fun z : ℝ≥0 ↦ ennrealWorkIoc (A + Measure.dirac (-v, b)) (-(z : ℝ)) 0 -
          ENNReal.ofReal (z : ℝ)) w
      have hγε : ENNReal.ofReal γ ≤ (ε : ℝ≥0∞) :=
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
      calc (ennrealWorkIoc A (-(u : ℝ)) 0 - ENNReal.ofReal (u : ℝ)) + ENNReal.ofReal (b - v)
          ≤ ennrealWorkIoc A (-(w : ℝ)) 0 + (ENNReal.ofReal (b - v - γ) + ENNReal.ofReal γ) :=
              add_le_add hbase_le hsub_add
        _ = (ennrealWorkIoc A (-(w : ℝ)) 0 + ENNReal.ofReal (b - v - γ)) + ENNReal.ofReal γ := by
          ring
        _ ≤ reichWorkloadENN (A + Measure.dirac (-v, b)) + (ε : ℝ≥0∞) := add_le_add hmain hγε

/-- Real insertion lower bound:
`max 0 (b - v) ≤ V(A + δ_{(-v, b)}) - V(A)` for `V_∞(A) < ∞`, `v ≥ 0`, and any `b : ℝ`. -/
theorem reichWorkload_add_dirac_sub_ge {A : Measure (ℝ × ℝ)} (hfin : reichWorkloadENN A < ⊤)
    {v : ℝ} (b : ℝ) (hv : 0 ≤ v) :
    max 0 (b - v) ≤ reichWorkload (A + Measure.dirac (-v, b)) - reichWorkload A := by
  have hfin' := reichWorkloadENN_add_dirac_lt_top hfin v b
  have hle := ENNReal.toReal_mono hfin'.ne (reichWorkloadENN_add_dirac_ge A hv)
  rw [ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (le_max_left 0 _)] at hle
  linarith [reichWorkload_apply A, reichWorkload_apply (A + Measure.dirac (-v, b))]

/-- Adding an arrival `(-v, b)` (`v ≥ 0`) cannot decrease the excess `D(A)`. -/
theorem workloadExcess_le_add_dirac {A : Measure (ℝ × ℝ)}
    (hV : reichWorkloadENN A < ⊤) (hS : parallelWorkloadENN A < ⊤)
    {v : ℝ} (b : ℝ) (hv : 0 ≤ v) :
    workloadExcess A ≤ workloadExcess (A + Measure.dirac (-v, b)) := by
  have hSdir : parallelWorkloadENN (Measure.dirac (-v, b)) < ⊤ := by
    rw [parallelWorkloadENN_dirac]; split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hSadd : parallelWorkload (A + Measure.dirac (-v, b)) = parallelWorkload A +
    max 0 (b - v) := by
    rw [parallelWorkload_add_measure hS hSdir, parallelWorkload_dirac]; simp [hv, sub_eq_add_neg]
  have hVadd := reichWorkload_add_dirac_sub_ge hV b hv
  rw [workloadExcess_apply, workloadExcess_apply, hSadd]; linarith

/-- Adding an arrival `(t, b)` at any `(t, b) ∈ ℝ × ℝ` cannot decrease `D(A)`. -/
theorem workloadExcess_le_add_dirac_real {A : Measure (ℝ × ℝ)}
    (hV : reichWorkloadENN A < ⊤) (hS : parallelWorkloadENN A < ⊤) (t b : ℝ) :
    workloadExcess A ≤ workloadExcess (A + Measure.dirac (t, b)) := by
  by_cases ht : t ≤ 0
  · rw [← neg_neg t]; exact workloadExcess_le_add_dirac hV hS b (neg_nonneg.mpr ht)
  · have hVeq : reichWorkloadENN (A + Measure.dirac (t, b)) = reichWorkloadENN A := by
      rw [reichWorkloadENN_apply, reichWorkloadENN_apply]
      exact iSup_congr fun u ↦ by rw [ennrealWorkIoc_add_measure, ennrealWorkIoc_dirac]; simp [ht]
    have hSeq : parallelWorkloadENN (A + Measure.dirac (t, b)) = parallelWorkloadENN A := by
      rw [parallelWorkloadENN_add_measure, parallelWorkloadENN_dirac]; simp [ht]
    rw [workloadExcess_apply, workloadExcess_apply, reichWorkload_apply, reichWorkload_apply,
      parallelWorkload_apply, parallelWorkload_apply, hVeq, hSeq]

private lemma reichWorkloadENN_sum_dirac_list_lt_top (l : List (ℝ × ℝ)) :
    reichWorkloadENN (l.map Measure.dirac).sum < ⊤ := by
  induction l with | nil => simp | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_comm (Measure.dirac p)]
    exact reichWorkloadENN_add_dirac_real_lt_top ih p.1 p.2

private lemma parallelWorkloadENN_sum_dirac_list_lt_top (l : List (ℝ × ℝ)) :
    parallelWorkloadENN (l.map Measure.dirac).sum < ⊤ := by
  induction l with | nil => simp | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_comm (Measure.dirac p)]
    exact parallelWorkloadENN_add_dirac_lt_top ih p.1 p.2

/-- Excess nonnegativity on finite lists of marked arrivals. -/
theorem workloadExcess_nonneg_of_list (l : List (ℝ × ℝ)) : 0 ≤
  workloadExcess (l.map Measure.dirac).sum := by
  induction l with | nil => simp | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_comm (Measure.dirac p)]
    exact ih.trans (workloadExcess_le_add_dirac_real
      (reichWorkloadENN_sum_dirac_list_lt_top l) (parallelWorkloadENN_sum_dirac_list_lt_top l) p.1
        p.2)

/-- Finite-configuration nonnegativity and insertion monotonicity over `Finset`. -/
theorem workloadExcess_nonneg_of_finset {ι : Type*} (s : Finset ι) (t b : ι → ℝ) :
    reichWorkloadENN (∑ i ∈ s, Measure.dirac (t i, b i)) < ⊤ ∧
      parallelWorkloadENN (∑ i ∈ s, Measure.dirac (t i, b i)) < ⊤ ∧
      0 ≤ workloadExcess (∑ i ∈ s, Measure.dirac (t i, b i)) ∧
      ∀ {v b₀ : ℝ}, 0 ≤ v →
        workloadExcess (∑ i ∈ s, Measure.dirac (t i, b i)) ≤
          workloadExcess ((∑ i ∈ s, Measure.dirac (t i, b i)) + Measure.dirac (-v, b₀)) := by
  classical
  have hcore : reichWorkloadENN (∑ i ∈ s, Measure.dirac (t i, b i)) < ⊤ ∧
      parallelWorkloadENN (∑ i ∈ s, Measure.dirac (t i, b i)) < ⊤ ∧
      0 ≤ workloadExcess (∑ i ∈ s, Measure.dirac (t i, b i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨hV, hS, hD⟩ := ih
      rw [Finset.sum_insert hi, add_comm (Measure.dirac _)]
      exact ⟨reichWorkloadENN_add_dirac_real_lt_top hV (t i) (b i),
        parallelWorkloadENN_add_dirac_lt_top hS (t i) (b i),
        hD.trans (workloadExcess_le_add_dirac_real hV hS (t i) (b i))⟩
  exact ⟨hcore.1, hcore.2.1, hcore.2.2, fun {v b₀} hv ↦
    workloadExcess_le_add_dirac hcore.1 hcore.2.1 b₀ hv⟩

private lemma parallelWorkloadENN_restrict_Ioc_eq_of_bounded {A : Measure (ℝ × ℝ)}
    {B_max L : ℝ} (hBL : B_max ≤ L) (hae : ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    parallelWorkloadENN (A.restrict (Set.Ioc (-L) 0 ×ˢ Set.univ)) = parallelWorkloadENN A := by
  have hsub : (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∩ (Set.Ioc (-L) 0 ×ˢ Set.univ) =
      Set.Ioc (-L) 0 ×ˢ Set.univ := by
    rw [Set.inter_comm, Set.inter_eq_left]; exact Set.prod_mono Set.Ioc_subset_Iic_self Subset.rfl
  rw [parallelWorkloadENN_apply, parallelWorkloadENN_apply,
    Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ), hsub,
    ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  refine lintegral_congr_ae (hae.mono fun p hp ↦ ?_)
  by_cases hp0 : p.1 ≤ 0
  · by_cases hpL : -L < p.1
    · simp [hp0, hpL]
    · have hle0 : p.2 + p.1 ≤ 0 := by linarith [hp.2, not_lt.mp hpL]
      simp [hp0, hpL, hle0]
  · simp [hp0]

/-- Bounded-mark configurations with locally finite past arrivals have finite parallel workload. -/
theorem parallelWorkloadENN_lt_top_of_bounded {A : Measure (ℝ × ℝ)}
    (hloc : ∀ L : ℝ, A (Set.Ioc (-L) 0 ×ˢ Set.univ) < ∞)
    (hB : ∃ B_max ≥ 0, ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    parallelWorkloadENN A < ⊤ := by
  obtain ⟨B_max, hB0, hae⟩ := hB
  have hsub : (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∩ (Set.Ioc (-B_max) 0 ×ˢ Set.univ) =
      Set.Ioc (-B_max) 0 ×ˢ Set.univ := by
    rw [Set.inter_comm, Set.inter_eq_left]; exact Set.prod_mono Set.Ioc_subset_Iic_self Subset.rfl
  rw [← parallelWorkloadENN_restrict_Ioc_eq_of_bounded le_rfl hae, parallelWorkloadENN_apply,
    Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ), hsub]
  have hae_res : ∀ᵐ p ∂(A.restrict (Set.Ioc (-B_max) 0 ×ˢ Set.univ)),
      ENNReal.ofReal (max 0 (p.2 + p.1)) ≤ ENNReal.ofReal B_max :=
    (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
      (hae.mono fun p hp ⟨hp1, _⟩ ↦ ENNReal.ofReal_le_ofReal (max_le hB0 (by linarith [hp.2,
        hp1.2])))
  calc (∫⁻ p in Set.Ioc (-B_max) 0 ×ˢ Set.univ, ENNReal.ofReal (max 0 (p.2 + p.1)) ∂A)
      ≤ ∫⁻ _ in Set.Ioc (-B_max) 0 ×ˢ Set.univ, ENNReal.ofReal B_max ∂A := lintegral_mono_ae hae_res
    _ = ENNReal.ofReal B_max * A (Set.Ioc (-B_max) 0 ×ˢ Set.univ) := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hloc B_max)

private lemma tendsto_workloadExcess_restrict_Ioc {A : Measure (ℝ × ℝ)} {B_max : ℝ}
    (hV : reichWorkloadENN A < ⊤) (hae : ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    Tendsto (fun n : ℕ ↦ workloadExcess (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)))
      atTop (𝓝 (workloadExcess A)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge B_max
  have hSA : ∀ᶠ n : ℕ in atTop,
      parallelWorkload (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)) = parallelWorkload A := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    rw [parallelWorkload_apply, parallelWorkload_apply,
      parallelWorkloadENN_restrict_Ioc_eq_of_bounded (hN₀.trans (Nat.cast_le.mpr hn)) hae]
  exact (tendsto_reichWorkload_restrict_Ioc hV).sub
    (tendsto_const_nhds.congr' (hSA.mono fun _ h ↦ h.symm))

private lemma workloadExcess_mono_add_bounded {A B : Measure (ℝ × ℝ)}
    (hB_int : B.IsIntegerValued) (hV : reichWorkloadENN (A + B) < ⊤)
    (hloc : ∀ L : ℝ, (A + B) (Set.Ioc (-L) 0 ×ˢ Set.univ) < ∞)
    (hbound : ∃ B_max ≥ 0, ∀ᵐ p ∂(A + B), 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    workloadExcess A ≤ workloadExcess (A + B) := by
  obtain ⟨B_max, hB0, hae⟩ := hbound
  have hSB_lt := parallelWorkloadENN_lt_top_of_bounded hloc ⟨B_max, hB0, hae⟩
  have haeA : ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max := ae_mono (Measure.le_add_right le_rfl) hae
  have hVA_lt : reichWorkloadENN A < ⊤ :=
    (reichWorkloadENN_mono (Measure.le_add_right le_rfl)).trans_lt hV
  have hstep (n : ℕ) :
      workloadExcess (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)) ≤
        workloadExcess ((A + B).restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)) := by
    let W : Set (ℝ × ℝ) := Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ
    let An := A.restrict W; let Bn := B.restrict W
    have hBn_fin : Bn Set.univ < ∞ := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact (Measure.le_add_left le_rfl W).trans_lt (hloc n)
    obtain ⟨l, hl_eq, _⟩ :=
      exists_list_eq_sum_dirac_of_isIntegerValued hBn_fin (hB_int.restrict (A := W))
    have hres_add : (A + B).restrict W = An + Bn := Measure.restrict_add A B W
    have h_ind (m : List (ℝ × ℝ)) (hle_m : (m.map Measure.dirac).sum ≤ Bn) :
        workloadExcess An ≤ workloadExcess (An + (m.map Measure.dirac).sum) := by
      induction m with | nil => simp | cons p m ihm =>
        simp only [List.map_cons, List.sum_cons]
        have hm_sub : (m.map Measure.dirac).sum ≤ Bn := le_trans (Measure.le_add_left le_rfl) hle_m
        have hAm_le : An + (m.map Measure.dirac).sum ≤ A + B := calc
          An + (m.map Measure.dirac).sum ≤ An + Bn := add_le_add_right hm_sub An
          _ = (A + B).restrict W := hres_add.symm
          _ ≤ A + B := Measure.restrict_le_self
        have heq : An + (Measure.dirac p + (m.map Measure.dirac).sum) =
            (An + (m.map Measure.dirac).sum) + Measure.dirac p := by ac_rfl
        rw [heq]; exact (ihm hm_sub).trans (workloadExcess_le_add_dirac_real
          ((reichWorkloadENN_mono hAm_le).trans_lt hV)
          ((parallelWorkloadENN_mono hAm_le).trans_lt hSB_lt) p.1 p.2)
    change workloadExcess An ≤ workloadExcess ((A + B).restrict W)
    rw [hres_add, hl_eq]; exact h_ind l hl_eq.ge
  exact le_of_tendsto_of_tendsto (tendsto_workloadExcess_restrict_Ioc hVA_lt haeA)
    (tendsto_workloadExcess_restrict_Ioc hV hae) (Eventually.of_forall hstep)

/-- Nonnegativity of excess `0 ≤ D(A)` for infinite bounded-mark integer-valued configurations
with finite workload. -/
theorem workloadExcess_nonneg_of_isIntegerValued {A : Measure (ℝ × ℝ)}
    (hInt : A.IsIntegerValued) (hV : reichWorkloadENN A < ⊤)
    (hloc : ∀ L : ℝ, A (Set.Ioc (-L) 0 ×ˢ Set.univ) < ∞)
    (hbound : ∃ B_max ≥ 0, ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    parallelWorkloadENN A < ⊤ ∧ 0 ≤ workloadExcess A := by
  have hS := parallelWorkloadENN_lt_top_of_bounded hloc hbound
  have hD := workloadExcess_mono_add_bounded (A := 0) hInt (by simpa using hV)
    (by simpa using hloc) (by simpa using hbound)
  simp only [zero_add, workloadExcess_zero_measure] at hD; exact ⟨hS, hD⟩

/-- Infinite bounded-mark extension and thinning domination:
for integer-valued configurations `A ≤ Â` with `V_∞(Â) < ∞`, locally finite past arrivals,
and bounded nonnegative marks, `S_∞(Â) < ∞` and `0 ≤ D(A) ≤ D(Â)`. -/
theorem workloadExcess_thinning_bounds {A A_hat : Measure (ℝ × ℝ)}
    (hle : A ≤ A_hat) (hIntA : A.IsIntegerValued) (hIntHat : A_hat.IsIntegerValued)
    (hV : reichWorkloadENN A_hat < ⊤) (hloc : ∀ L : ℝ, A_hat (Set.Ioc (-L) 0 ×ˢ Set.univ) < ∞)
    (hbound : ∃ B_max ≥ 0, ∀ᵐ p ∂A_hat, 0 ≤ p.2 ∧ p.2 ≤ B_max) :
    parallelWorkloadENN A_hat < ⊤ ∧ 0 ≤ workloadExcess A ∧ workloadExcess A ≤
      workloadExcess A_hat := by
  obtain ⟨B_max, hB0, hae⟩ := hbound
  have hSA_hat := parallelWorkloadENN_lt_top_of_bounded hloc ⟨B_max, hB0, hae⟩
  have hVA : reichWorkloadENN A < ⊤ := (reichWorkloadENN_mono hle).trans_lt hV
  have haeA : ∀ᵐ p ∂A, 0 ≤ p.2 ∧ p.2 ≤ B_max := ae_mono hle hae
  have hD0 := (workloadExcess_nonneg_of_isIntegerValued hIntA hVA
    (fun L ↦ (hle _).trans_lt (hloc L)) ⟨B_max, hB0, haeA⟩).2
  have hstep (n : ℕ) :
      workloadExcess (A.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)) ≤
        workloadExcess (A_hat.restrict (Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ)) := by
    let W : Set (ℝ × ℝ) := Set.Ioc (-(n : ℝ)) 0 ×ˢ Set.univ
    let An := A.restrict W; let Ahatn := A_hat.restrict W
    have hle_n : An ≤ Ahatn := Measure.restrict_mono Subset.rfl hle
    have : IsFiniteMeasure Ahatn := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hloc n
    have : IsFiniteMeasure An := isFiniteMeasure_of_le Ahatn hle_n
    let Bn := Ahatn - An
    have hBn_add : An + Bn = Ahatn := by rw [add_comm]; exact Measure.sub_add_cancel_of_le hle_n
    have hBn_int : Bn.IsIntegerValued := by
      rw [Measure.isIntegerValued_def]; intro E hE _; rw [Measure.sub_apply hE hle_n]
      obtain ⟨m, hm⟩ := (hIntHat.restrict (A := W)).exists_eq_natCast hE (measure_lt_top Ahatn E)
      obtain ⟨k, hk⟩ := (hIntA.restrict (A := W)).exists_eq_natCast hE (measure_lt_top An E)
      exact ⟨m - k, by rw [hm, hk, ENNReal.natCast_sub]⟩
    change workloadExcess An ≤ workloadExcess Ahatn; rw [← hBn_add]
    refine workloadExcess_mono_add_bounded hBn_int ?_ ?_ ?_
    · rw [hBn_add]; exact (reichWorkloadENN_mono Measure.restrict_le_self).trans_lt hV
    · intro L; rw [hBn_add]; exact (Measure.restrict_le_self _).trans_lt (hloc L)
    · rw [hBn_add]; exact ⟨B_max, hB0, ae_mono Measure.restrict_le_self hae⟩
  exact ⟨hSA_hat, hD0, le_of_tendsto_of_tendsto (tendsto_workloadExcess_restrict_Ioc hVA haeA)
    (tendsto_workloadExcess_restrict_Ioc hV hae) (Eventually.of_forall hstep)⟩

end ParallelExcess

/-! ### 4. Pathwise workload evolution, single-step bounds, and quadratic balance -/

section PathwiseBalance

/-- Lower bound across any time interval `[a, b]`: `V_∞(a) - (b - a) ≤ V_∞(b)`. -/
theorem reichWorkloadENN_markedShift_sub_le (A : Measure (ℝ × ℝ)) {a b : ℝ} (hab : a ≤ b) :
    reichWorkloadENN (A.markedShift a) - ENNReal.ofReal (b - a) ≤
      reichWorkloadENN (A.markedShift b) := by
  rw [reichWorkloadENN_apply, ← ennreal_iSup_sub_const]; refine iSup_le fun w ↦ ?_
  let u : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩ + w
  have hu_coe : (u : ℝ) = (b - a) + (w : ℝ) := rfl
  have hu_eq : ENNReal.ofReal (u : ℝ) = ENNReal.ofReal (w : ℝ) + ENNReal.ofReal (b - a) := by
    rw [hu_coe, add_comm, ENNReal.ofReal_add (NNReal.coe_nonneg w) (sub_nonneg.mpr hab)]
  have hwork : ennrealWorkIoc (A.markedShift a) (-(w : ℝ)) 0 ≤
      ennrealWorkIoc (A.markedShift b) (-(u : ℝ)) 0 := by
    rw [ennrealWorkIoc_markedShift, ennrealWorkIoc_markedShift, zero_add, zero_add]
    exact ennrealWorkIoc_mono_interval A (by linarith [hu_coe]) hab
  rw [reichWorkloadENN_apply]
  calc (ennrealWorkIoc (A.markedShift a) (-(w : ℝ)) 0 - ENNReal.ofReal (w : ℝ)) -
        ENNReal.ofReal (b - a)
      = ennrealWorkIoc (A.markedShift a) (-(w : ℝ)) 0 - (ENNReal.ofReal (w : ℝ) +
        ENNReal.ofReal (b - a)) := by rw [tsub_tsub]
    _ = ennrealWorkIoc (A.markedShift a) (-(w : ℝ)) 0 - ENNReal.ofReal (u : ℝ) := by rw [hu_eq]
    _ ≤ ⨆ z : ℝ≥0, ennrealWorkIoc (A.markedShift b) (-(z : ℝ)) 0 - ENNReal.ofReal (z : ℝ) :=
      (tsub_le_tsub_right hwork _).trans (le_iSup (fun z : ℝ≥0 ↦
          ennrealWorkIoc (A.markedShift b) (-(z : ℝ)) 0 - ENNReal.ofReal (z : ℝ)) u)

/-- Upper bound across any time interval `[a, b]`: `V_∞(b) ≤ V_∞(a) + work_∞(a, b]`. -/
theorem reichWorkloadENN_markedShift_le_add (A : Measure (ℝ × ℝ)) {a b : ℝ} (hab : a ≤ b) :
    reichWorkloadENN (A.markedShift b) ≤ reichWorkloadENN (A.markedShift a) +
      ennrealWorkIoc A a b := by
  rw [reichWorkloadENN_apply]; refine iSup_le fun u ↦ ?_
  by_cases hu : (u : ℝ) ≤ b - a
  · rw [ennrealWorkIoc_markedShift, zero_add]
    exact tsub_le_self.trans ((ennrealWorkIoc_mono_interval A (by linarith) le_rfl).trans
      le_add_self)
  · have hu' : b - a < (u : ℝ) := lt_of_not_ge hu
    let w : ℝ≥0 := ⟨(u : ℝ) - (b - a), sub_nonneg.mpr hu'.le⟩
    have hw_coe : (w : ℝ) = (u : ℝ) - (b - a) := rfl
    have hu_eq : ENNReal.ofReal (u : ℝ) = ENNReal.ofReal (w : ℝ) + ENNReal.ofReal (b - a) := by
      rw [show (u : ℝ) = (w : ℝ) + (b - a) by rw [hw_coe]; ring,
        ENNReal.ofReal_add (NNReal.coe_nonneg w) (sub_nonneg.mpr hab)]
    have hsplit : ennrealWorkIoc (A.markedShift b) (-(u : ℝ)) 0 =
        ennrealWorkIoc (A.markedShift a) (-(w : ℝ)) 0 + ennrealWorkIoc A a b := by
      rw [ennrealWorkIoc_markedShift, ennrealWorkIoc_markedShift, zero_add, zero_add,
        show -(u : ℝ) + b = -(w : ℝ) + a by linarith [hw_coe],
        ennrealWorkIoc_add_adjacent A (by linarith [w.2]) hab]
    rw [hsplit, hu_eq]; refine ennreal_tsub_add_le.trans ?_; gcongr
    rw [reichWorkloadENN_apply]
    exact le_iSup (fun z : ℝ≥0 ↦ ennrealWorkIoc (A.markedShift a) (-(z : ℝ)) 0 -
      ENNReal.ofReal (z : ℝ)) w

/-- Finiteness propagates forward along any interval with finite incoming work. -/
theorem reichWorkloadENN_markedShift_lt_top_of_le {A : Measure (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (ha : reichWorkloadENN (A.markedShift a) < ⊤) (hw : ennrealWorkIoc A a b < ⊤) :
    reichWorkloadENN (A.markedShift b) < ⊤ :=
  (reichWorkloadENN_markedShift_le_add A hab).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hw⟩)

/-- Single-step variation bound on `[a, b]`: `|V_b(A) - V_a(A)| ≤ (b - a) + workIoc A a b`. -/
theorem abs_reichWorkloadAt_sub_le {A : Measure (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (ha : reichWorkloadENN (A.markedShift a) < ⊤) (hw : ennrealWorkIoc A a b < ⊤) :
    |reichWorkloadAt A b - reichWorkloadAt A a| ≤ (b - a) + workIoc A a b := by
  rw [reichWorkloadAt_apply, reichWorkloadAt_apply, reichWorkload_apply, reichWorkload_apply,
    workIoc_apply]
  exact abs_toReal_sub_le_of_bounds ha (reichWorkloadENN_markedShift_lt_top_of_le hab ha hw)
    (sub_nonneg.mpr hab) le_rfl hw (reichWorkloadENN_markedShift_sub_le A hab)
    (reichWorkloadENN_markedShift_le_add A hab)

/-- Any finite integer-valued configuration on `(a, b] ×ˢ univ` has finite incoming work. -/
theorem ennrealWorkIoc_lt_top_of_isIntegerValued {A : Measure (ℝ × ℝ)}
    (hInt : A.IsIntegerValued) (a b : ℝ) (hfin : A (Set.Ioc a b ×ˢ Set.univ) < ∞) :
    ennrealWorkIoc A a b < ⊤ := by
  let W : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.univ
  have hWfin : (A.restrict W) Set.univ < ∞ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin
  have hsum_lt (m : List (ℝ × ℝ)) :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.2 ∂(m.map Measure.dirac).sum) < ⊤ := by
    induction m with | nil => simp | cons p m ih =>
      simp only [List.map_cons, List.sum_cons, lintegral_add_measure, lintegral_snd_ofReal_dirac]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ih⟩
  obtain ⟨l, hl, _⟩ := exists_list_eq_sum_dirac_of_isIntegerValued hWfin (hInt.restrict (A := W))
  rw [ennrealWorkIoc_apply]; change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.2 ∂A.restrict W) < ⊤
  rw [hl]; exact hsum_lt l

/-- Single-step variation bound when `A` is integer-valued and has `n : ℕ` arrivals in `(a, b]`. -/
theorem abs_reichWorkloadAt_sub_le_of_count {A : Measure (ℝ × ℝ)}
    (hInt : A.IsIntegerValued) {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (hcount : A (Set.Ioc a b ×ˢ Set.univ) = n) (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    reichWorkloadENN (A.markedShift b) < ⊤ ∧
      |reichWorkloadAt A b - reichWorkloadAt A a| ≤ (b - a) + workIoc A a b := by
  have hw : ennrealWorkIoc A a b < ⊤ := by
    refine ennrealWorkIoc_lt_top_of_isIntegerValued hInt a b ?_
    rw [hcount]; exact ENNReal.natCast_lt_top n
  exact ⟨reichWorkloadENN_markedShift_lt_top_of_le hab ha hw, abs_reichWorkloadAt_sub_le hab ha hw⟩

private lemma reichWorkloadENN_restrict_Iio_markedShift (A : Measure (ℝ × ℝ)) {a t : ℝ} (hat : a <
  t) :
    reichWorkloadENN ((A.restrict (Set.Iio t ×ˢ Set.univ)).markedShift a) =
      reichWorkloadENN (A.markedShift a) := by
  rw [reichWorkloadENN_apply, reichWorkloadENN_apply]
  exact iSup_congr fun u ↦ by
    rw [ennrealWorkIoc_markedShift, ennrealWorkIoc_markedShift, zero_add,
      ennrealWorkIoc_restrict_of_subset A fun _ hx ↦ hx.2.trans_lt hat]

/-- Lower bound for pre-arrival workload across `(a, t)`: `V_∞(a) - (t - a) ≤ V_{t-,∞}(A)`. -/
theorem reichWorkloadENN_markedShift_sub_le_preArrivalWorkloadENN (A : Measure (ℝ × ℝ))
    {a t : ℝ} (hat : a < t) :
    reichWorkloadENN (A.markedShift a) - ENNReal.ofReal (t - a) ≤ preArrivalWorkloadENN A t := by
  rw [preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio,
    ← reichWorkloadENN_restrict_Iio_markedShift A hat]
  exact reichWorkloadENN_markedShift_sub_le _ hat.le

/-- Upper bound for pre-arrival workload across `(a, t)`: `V_{t-,∞}(A) ≤ V_∞(a) + work_∞(a, t)`. -/
theorem preArrivalWorkloadENN_le_add_ennrealWorkIoo (A : Measure (ℝ × ℝ)) {a t : ℝ} (hat : a < t) :
    preArrivalWorkloadENN A t ≤ reichWorkloadENN (A.markedShift a) + ennrealWorkIoo A a t := by
  rw [preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio]
  calc reichWorkloadENN ((A.restrict (Set.Iio t ×ˢ Set.univ)).markedShift t)
      ≤ reichWorkloadENN ((A.restrict (Set.Iio t ×ˢ Set.univ)).markedShift a) +
          ennrealWorkIoc (A.restrict (Set.Iio t ×ˢ Set.univ)) a t :=
        reichWorkloadENN_markedShift_le_add _ hat.le
    _ = reichWorkloadENN (A.markedShift a) + ennrealWorkIoo A a t := by
        rw [reichWorkloadENN_restrict_Iio_markedShift A hat,
          ennrealWorkIoc_restrict_Iio_eq_ennrealWorkIoo]

/-- Pre-arrival deviation bound at any `t ∈ (a, b]` when incoming work on `(a, b]` is finite. -/
theorem abs_preArrivalWorkload_sub_reichWorkloadAt_le {A : Measure (ℝ × ℝ)} {a b t : ℝ}
    (hat : a < t) (htb : t ≤ b) (ha : reichWorkloadENN (A.markedShift a) < ⊤)
    (hw : ennrealWorkIoc A a b < ⊤) :
    |preArrivalWorkload A t - reichWorkloadAt A a| ≤ (b - a) + workIoc A a b := by
  have hwt_le_ioc : ennrealWorkIoo A a t ≤ ennrealWorkIoc A a b :=
    (ennrealWorkIoo_le_ennrealWorkIoc A a t).trans (ennrealWorkIoc_mono_interval A le_rfl htb)
  have hwt : ennrealWorkIoo A a t < ⊤ := hwt_le_ioc.trans_lt hw
  have hpre_fin : preArrivalWorkloadENN A t < ⊤ :=
    (preArrivalWorkloadENN_le_add_ennrealWorkIoo A hat).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hwt⟩)
  rw [preArrivalWorkload_apply, reichWorkloadAt_apply, reichWorkload_apply, workIoc_apply]
  have hbase := abs_toReal_sub_le_of_bounds ha hpre_fin (sub_nonneg.mpr hat.le)
    (sub_le_sub_right htb a) hwt (reichWorkloadENN_markedShift_sub_le_preArrivalWorkloadENN A hat)
    (preArrivalWorkloadENN_le_add_ennrealWorkIoo A hat)
  have hwt_r : (ennrealWorkIoo A a t).toReal ≤ (ennrealWorkIoc A a b).toReal :=
    ENNReal.toReal_mono hw.ne hwt_le_ioc
  exact hbase.trans (by gcongr)

/-- Sharp pre-arrival step bound when `(a, b]` contains a single atom `(t₁, b₁)`:
`|V_{t₁-}(A) - V_a(A)| ≤ b - a`. -/
theorem abs_preArrivalWorkload_sub_reichWorkloadAt_le_of_eq_dirac {A : Measure (ℝ × ℝ)}
    {a b t₁ b₁ : ℝ} (hat : a < t₁) (htb : t₁ ≤ b)
    (hA : A.restrict (Set.Ioc a b ×ˢ Set.univ) = Measure.dirac (t₁, b₁))
    (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    |preArrivalWorkload A t₁ - reichWorkloadAt A a| ≤ b - a := by
  have hzero : A (Set.Ioo a t₁ ×ˢ Set.univ) = 0 := by
    have hsub : Set.Ioo a t₁ ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioc a b ×ˢ Set.univ :=
      Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans htb⟩) Subset.rfl
    have hm : MeasurableSet (Set.Ioo a t₁ ×ˢ (Set.univ : Set ℝ)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    have h0 : (A.restrict (Set.Ioc a b ×ˢ Set.univ)) (Set.Ioo a t₁ ×ˢ Set.univ) = 0 := by
      rw [hA, Measure.dirac_apply' _ hm]; simp
    rwa [Measure.restrict_apply hm, Set.inter_eq_left.mpr hsub] at h0
  have hw0 : ennrealWorkIoo A a t₁ = 0 := ennrealWorkIoo_eq_zero_of_measure_eq_zero hzero
  have h2' : preArrivalWorkloadENN A t₁ ≤ reichWorkloadENN (A.markedShift a) + 0 := by
    simpa [hw0] using preArrivalWorkloadENN_le_add_ennrealWorkIoo A hat
  rw [preArrivalWorkload_apply, reichWorkloadAt_apply, reichWorkload_apply]
  simpa using abs_toReal_sub_le_of_bounds ha (h2'.trans_lt (by simpa using ha))
    (sub_nonneg.mpr hat.le) (sub_le_sub_right htb a) ENNReal.zero_lt_top
    (reichWorkloadENN_markedShift_sub_le_preArrivalWorkloadENN A hat) h2'

/-- Extracting the unique atom `(t₁, b₁)` when `A` is integer-valued and `A((a, b] × univ) = 1`. -/
theorem exists_eq_dirac_of_isIntegerValued_apply_eq_one {A : Measure (ℝ × ℝ)}
    (hInt : A.IsIntegerValued) {a b : ℝ} (h1 : A (Set.Ioc a b ×ˢ Set.univ) = 1) :
    ∃ t₁ ∈ Set.Ioc a b, ∃ b₁ : ℝ, A.restrict (Set.Ioc a b ×ˢ Set.univ) = Measure.dirac (t₁, b₁) :=
      by
  have hμ1 : (A.restrict (Set.Ioc a b ×ˢ Set.univ)) Set.univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, h1]
  obtain ⟨⟨t₁, b₁⟩, hdir⟩ := exists_eq_dirac_of_isIntegerValued_apply_eq_one_aux
    (hInt.restrict (A := Set.Ioc a b ×ˢ Set.univ)) hμ1
  have hmem : (t₁, b₁) ∈ Set.Ioc a b ×ˢ (Set.univ : Set ℝ) := by
    by_contra hnot
    have hzero : (A.restrict (Set.Ioc a b ×ˢ Set.univ)) (Set.Ioc a b ×ˢ Set.univ) = 0 := by
      rw [hdir, Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ),
        Set.indicator_of_notMem hnot]
    rw [Measure.restrict_apply_self, h1] at hzero; exact one_ne_zero hzero
  exact ⟨t₁, hmem.1, b₁, hdir⟩

/-- Exact workload evolution when `(a, t]` has no arrival mass. -/
theorem reichWorkloadENN_markedShift_eq_of_Ioc_eq_zero {A : Measure (ℝ × ℝ)} {a t : ℝ}
    (hat : a ≤ t) (hzero : A (Set.Ioc a t ×ˢ Set.univ) = 0) :
    reichWorkloadENN (A.markedShift t) =
      reichWorkloadENN (A.markedShift a) - ENNReal.ofReal (t - a) := by
  refine le_antisymm ?_ (reichWorkloadENN_markedShift_sub_le A hat)
  rw [reichWorkloadENN_apply]; refine iSup_le fun u ↦ ?_
  by_cases hu : (u : ℝ) ≤ t - a
  · have hsub : Set.Ioc (-(u : ℝ) + t) t ⊆ Set.Ioc a t := Set.Ioc_subset_Ioc_left (by linarith)
    have hw : ennrealWorkIoc (A.markedShift t) (-(u : ℝ)) 0 = 0 := by
      rw [ennrealWorkIoc_markedShift, zero_add]
      exact ennrealWorkIoc_eq_zero_of_measure_eq_zero (measure_mono_null (Set.prod_mono hsub
        Subset.rfl) hzero)
    simp [hw]
  · have hu' : t - a < (u : ℝ) := lt_of_not_ge hu
    let w : ℝ≥0 := ⟨(u : ℝ) - (t - a), sub_nonneg.mpr hu'.le⟩
    have hw_coe : (w : ℝ) = (u : ℝ) - (t - a) := rfl
    have hu_eq : ENNReal.ofReal (u : ℝ) = ENNReal.ofReal (w : ℝ) + ENNReal.ofReal (t - a) := by
      rw [show (u : ℝ) = (w : ℝ) + (t - a) by rw [hw_coe]; ring,
        ENNReal.ofReal_add (NNReal.coe_nonneg w) (sub_nonneg.mpr hat)]
    have hwork : ennrealWorkIoc (A.markedShift t) (-(u : ℝ)) 0 =
      ennrealWorkIoc (A.markedShift a) (-(w : ℝ)) 0 := by
      rw [ennrealWorkIoc_markedShift, ennrealWorkIoc_markedShift, zero_add, zero_add,
        show -(u : ℝ) + t = -(w : ℝ) + a by linarith [hw_coe],
        ← ennrealWorkIoc_add_adjacent A (by linarith [w.2]) hat,
        ennrealWorkIoc_eq_zero_of_measure_eq_zero hzero, add_zero]
    rw [hwork, hu_eq, ← tsub_tsub, reichWorkloadENN_apply]
    exact tsub_le_tsub_right (le_iSup (fun z : ℝ≥0 ↦
      ennrealWorkIoc (A.markedShift a) (-(z : ℝ)) 0 - ENNReal.ofReal (z : ℝ)) w) _

/-- Drift evolution between arrivals on `[a, b)`:
when `A` has no mass on `(a, b) ×ˢ univ`, `V_t(A) = max 0 (V_a(A) - (t - a))` for `t ∈ [a, b)`. -/
theorem reichWorkloadAt_eq_of_Ioo_eq_zero {A : Measure (ℝ × ℝ)} {a b : ℝ}
    (hzero : A (Set.Ioo a b ×ˢ Set.univ) = 0) (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    ∀ t ∈ Set.Ico a b, reichWorkloadAt A t = max 0 (reichWorkloadAt A a - (t - a)) := by
  intro t ⟨hat, htb⟩
  have hIoc_zero : A (Set.Ioc a t ×ˢ Set.univ) = 0 := by
    by_cases heq : a = t
    · subst heq; simp
    · exact measure_mono_null (Set.prod_mono
        (fun x (hx : x ∈ Set.Ioc a t) ↦ (⟨hx.1,
          hx.2.trans_lt htb⟩ : x ∈ Set.Ioo a b)) Subset.rfl) hzero
  rw [reichWorkloadAt_apply, reichWorkload_apply,
    reichWorkloadENN_markedShift_eq_of_Ioc_eq_zero hat hIoc_zero,
    toReal_sub_ofReal ha.ne (sub_nonneg.mpr hat), reichWorkloadAt_apply, reichWorkload_apply]

/-- Pre-arrival workload at `b` when `(a, b)` has no arrival mass. -/
theorem preArrivalWorkload_eq_of_Ioo_eq_zero {A : Measure (ℝ × ℝ)} {a b : ℝ}
    (hab : a < b) (hzero : A (Set.Ioo a b ×ˢ Set.univ) =
      0) (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    preArrivalWorkload A b = max 0 (reichWorkloadAt A a - (b - a)) := by
  have hIoc_res : (A.restrict (Set.Iio b ×ˢ Set.univ)) (Set.Ioc a b ×ˢ Set.univ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_Ioc.prod MeasurableSet.univ)]; convert hzero using 2
    ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩
  have heq : preArrivalWorkloadENN A b =
    reichWorkloadENN (A.markedShift a) - ENNReal.ofReal (b - a) := by
    rw [preArrivalWorkloadENN_eq_reichWorkloadENN_restrict_Iio,
      reichWorkloadENN_markedShift_eq_of_Ioc_eq_zero hab.le hIoc_res,
      reichWorkloadENN_restrict_Iio_markedShift A hab]
  rw [preArrivalWorkload_apply, heq, toReal_sub_ofReal ha.ne (sub_nonneg.mpr hab.le),
    reichWorkloadAt_apply, reichWorkload_apply]

private lemma two_mul_integral_max_zero_sub {a b v₀ : ℝ} (hab : a ≤ b) (hv₀ : 0 ≤ v₀) :
    -2 * (∫ t in a..b, max 0 (v₀ - (t - a))) = (max 0 (v₀ - (b - a))) ^ 2 - v₀ ^ 2 := by
  have h_lin {c : ℝ} (hac : a ≤ c) (hcv : c - a ≤ v₀) :
      -2 * (∫ t in a..c, max 0 (v₀ - (t - a))) = (v₀ - (c - a)) ^ 2 - v₀ ^ 2 := by
    let F : ℝ → ℝ := fun t ↦ (v₀ - (t - a)) * (v₀ - (t - a))
    have hderiv : ∀ t ∈ Set.uIcc a c, HasDerivAt F (-2 * (v₀ - (t - a))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ ↦ v₀ - (x - a)) (0 - (1 - 0)) t :=
        (hasDerivAt_const t v₀).sub ((hasDerivAt_id t).sub (hasDerivAt_const t a))
      convert hlin.mul hlin using 1; ring
    have hint : IntervalIntegrable (fun t ↦ -2 * (v₀ - (t - a))) volume a c :=
      (continuous_const.mul (continuous_const.sub (continuous_id.sub
        continuous_const))).intervalIntegrable a c
    have hcongr : ∫ t in a..c, max 0 (v₀ - (t - a)) = ∫ t in a..c, (v₀ - (t - a)) :=
      intervalIntegral.integral_congr fun t ht ↦
        max_eq_right (by rw [Set.uIcc_of_le hac] at ht; linarith [ht.1, ht.2])
    rw [hcongr, ← intervalIntegral.integral_const_mul (-2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]; ring
  by_cases hbv : b - a ≤ v₀
  · rw [max_eq_right (sub_nonneg.mpr hbv)]; exact h_lin hab hbv
  · have hvb : v₀ < b - a := lt_of_not_ge hbv
    let c : ℝ := a + v₀
    have hac : a ≤ c := by dsimp [c]; linarith
    have hcb : c ≤ b := by dsimp [c]; linarith
    have hcont : Continuous fun t : ℝ ↦ max 0 (v₀ - (t - a)) :=
      continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const))
    have hadd : (∫ t in a..c, max 0 (v₀ - (t - a))) + (∫ t in c..b, max 0 (v₀ - (t - a))) =
        ∫ t in a..b, max 0 (v₀ - (t - a)) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b)
    have hzero_int : ∫ t in c..b, max 0 (v₀ - (t - a)) = 0 := by
      have hcongr : ∫ t in c..b, max 0 (v₀ - (t - a)) = ∫ _ in c..b, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦
          max_eq_left (by rw [Set.uIcc_of_le hcb] at ht; dsimp [c] at ht; linarith [ht.1])
      rw [hcongr, intervalIntegral.integral_zero]
    rw [← hadd, hzero_int, add_zero, max_eq_left (sub_nonpos.mpr hvb.le), zero_pow (by norm_num),
      zero_sub]
    simpa [c, add_sub_cancel_left] using h_lin hac (by dsimp [c]; linarith)

private lemma integral_reichWorkloadAt_eq_of_Ioo_eq_zero {A : Measure (ℝ × ℝ)} {a b : ℝ}
    (hab : a ≤ b) (hIoo : A (Set.Ioo a b ×ˢ Set.univ) =
      0) (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    IntervalIntegrable (reichWorkloadAt A) volume a b ∧
      ∫ t in a..b, reichWorkloadAt A t = ∫ t in a..b, max 0 (reichWorkloadAt A a - (t - a)) := by
  let g : ℝ → ℝ := fun t ↦ max 0 (reichWorkloadAt A a - (t - a))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const))
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → reichWorkloadAt A t = g t := by
    refine (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume, t ≠ b).mono fun t htb ht ↦ ?_
    rw [Set.uIoc_of_le hab] at ht
    exact reichWorkloadAt_eq_of_Ioo_eq_zero hIoo ha t ⟨ht.1.le, lt_of_le_of_ne ht.2 htb⟩
  exact ⟨(hg_cont.intervalIntegrable a b).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ h hx ↦ (h hx).symm)),
    intervalIntegral.integral_congr_ae hae⟩

/-- Single-interval balance across `(a, b]` with no arrivals in `(a, b)` and no arrival at `b`. -/
theorem pathwise_workload_balance_single_no_atom {A : Measure (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hzero : A (Set.Ioc a b ×ˢ Set.univ) = 0) (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    reichWorkloadENN (A.markedShift b) < ⊤ ∧ IntervalIntegrable (reichWorkloadAt A) volume a b ∧
      reichWorkloadAt A b ^ 2 - reichWorkloadAt A a ^ 2 = -2 * (∫ t in a..b,
        reichWorkloadAt A t) := by
  have hfin_b := reichWorkloadENN_markedShift_lt_top_of_le hab ha
    (by rw [ennrealWorkIoc_eq_zero_of_measure_eq_zero hzero]; exact ENNReal.zero_lt_top)
  obtain ⟨hInt, hint_eq⟩ := integral_reichWorkloadAt_eq_of_Ioo_eq_zero hab
    (measure_mono_null (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) hzero) ha
  have hVb : reichWorkloadAt A b = max 0 (reichWorkloadAt A a - (b - a)) := by
    rw [reichWorkloadAt_apply, reichWorkload_apply,
      reichWorkloadENN_markedShift_eq_of_Ioc_eq_zero hab hzero,
      toReal_sub_ofReal ha.ne (sub_nonneg.mpr hab), ← reichWorkload_apply, ← reichWorkloadAt_apply]
  refine ⟨hfin_b, hInt, ?_⟩; rw [hVb, hint_eq]
  exact (two_mul_integral_max_zero_sub hab (reichWorkloadAt_nonneg A a)).symm

/-- Single-interval balance across `(a, b]` with no arrivals in `(a, b)` and one atom `(b,
  b_val)` at `b`. -/
theorem pathwise_workload_balance_single {A : Measure (ℝ × ℝ)} {a b b_val : ℝ} (hab : a < b)
    (hIoo : A (Set.Ioo a b ×ˢ Set.univ) = 0)
    (hsingle : A.restrict (({b} : Set ℝ) ×ˢ Set.univ) = Measure.dirac (b, b_val))
    (hb_nonneg : 0 ≤ b_val) (ha : reichWorkloadENN (A.markedShift a) < ⊤) :
    reichWorkloadENN (A.markedShift b) < ⊤ ∧ IntervalIntegrable (reichWorkloadAt A) volume a b ∧
      reichWorkloadAt A b ^ 2 - reichWorkloadAt A a ^ 2 =
        -2 * (∫ t in a..b, reichWorkloadAt A t) + (2 * preArrivalWorkload A b * b_val +
          b_val ^ 2) := by
  have hw_fin : ennrealWorkIoc A a b < ⊤ := by
    rw [ennrealWorkIoc_eq_ennrealWorkIoo_add_singleton A hab,
      ennrealWorkIoo_eq_zero_of_measure_eq_zero hIoo, zero_add, hsingle,
        lintegral_snd_ofReal_dirac (b, b_val)]
    exact ENNReal.ofReal_lt_top
  have hfin_b := reichWorkloadENN_markedShift_lt_top_of_le hab.le ha hw_fin
  obtain ⟨hInt, hint_eq⟩ := integral_reichWorkloadAt_eq_of_Ioo_eq_zero hab.le hIoo ha
  have hpre := preArrivalWorkload_eq_of_Ioo_eq_zero hab hIoo ha
  have hVb := reichWorkloadAt_eq_preArrivalWorkload_add_of_restrict_singleton hb_nonneg hsingle
    hfin_b
  have hcalc := two_mul_integral_max_zero_sub hab.le (reichWorkloadAt_nonneg A a)
  refine ⟨hfin_b, hInt, ?_⟩; rw [hint_eq, hVb, hpre]; linarith [hcalc]

/-- Pathwise quadratic workload balance on `(a, T]` for strictly ordered finite arrivals. -/
theorem pathwise_workload_balance_Ioc {A : Measure (ℝ × ℝ)} {a T : ℝ} (haT : a ≤ T)
    {k : ℕ} (t b : Fin k → ℝ) (ht_gt : ∀ r, a < t r) (ht_le : ∀ r, t r ≤ T)
    (ht_mono : StrictMono t) (hb : ∀ r, 0 ≤ b r) (ha : reichWorkloadENN (A.markedShift a) < ⊤)
    (hA : A.restrict (Set.Ioc a T ×ˢ Set.univ) = ∑ r, Measure.dirac (t r, b r)) :
    reichWorkloadENN (A.markedShift T) < ⊤ ∧ IntervalIntegrable (reichWorkloadAt A) volume a T ∧
      reichWorkloadAt A T ^ 2 - reichWorkloadAt A a ^ 2 =
        -2 * (∫ x in a..T, reichWorkloadAt A x) +
          ∑ r : Fin k, (2 * preArrivalWorkload A (t r) * b r + b r ^ 2) := by
  induction k generalizing a with
  | zero =>
    have hzero : A (Set.Ioc a T ×ˢ Set.univ) = 0 := by
      have hr : A.restrict (Set.Ioc a T ×ˢ Set.univ) = 0 := by simpa using hA
      rw [← Measure.restrict_apply_self, hr]; simp
    simpa using pathwise_workload_balance_single_no_atom haT hzero ha
  | succ m ih =>
    let t₀ := t 0; have hat₀ : a < t₀ := ht_gt 0; have ht₀T : t₀ ≤ T := ht_le 0
    have hIoo : A (Set.Ioo a t₀ ×ˢ Set.univ) = 0 := by
      have hsub : Set.Ioo a t₀ ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioc a T ×ˢ Set.univ :=
        Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans ht₀T⟩) Subset.rfl
      have hm : MeasurableSet (Set.Ioo a t₀ ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_Ioo.prod MeasurableSet.univ
      have h0 : (A.restrict (Set.Ioc a T ×ˢ Set.univ)) (Set.Ioo a t₀ ×ˢ Set.univ) = 0 := by
        rw [hA, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
        rintro ⟨⟨_, hxt⟩, _⟩; exact (ht_mono.monotone (Fin.zero_le r)).not_gt hxt
      rwa [Measure.restrict_apply hm, Set.inter_eq_left.mpr hsub] at h0
    have hsingle : A.restrict (({t₀} : Set ℝ) ×ˢ Set.univ) = Measure.dirac (t₀, b 0) := by
      have hm : MeasurableSet (({t₀} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
        (measurableSet_singleton t₀).prod MeasurableSet.univ
      have hsub : ({t₀} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioc a T ×ˢ Set.univ :=
        Set.prod_mono (fun _ hx ↦ hx ▸ ⟨hat₀, ht₀T⟩) Subset.rfl
      rw [← Measure.restrict_restrict_of_subset hsub, hA, restrict_finset_sum,
        Finset.sum_eq_single 0]
      · exact restrict_dirac_of_mem hm ⟨rfl, mem_univ _⟩
      · intro r _ hr0
        rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
        rintro ⟨hr_eq, _⟩; exact (ht_mono (Fin.pos_iff_ne_zero.mpr hr0)).ne' hr_eq
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    obtain ⟨ht₀_fin, hInt1, hbal1⟩ := pathwise_workload_balance_single hat₀ hIoo hsingle (hb 0) ha
    let t' : Fin m → ℝ := fun r ↦ t r.succ; let b' : Fin m → ℝ := fun r ↦ b r.succ
    have ht'_gt : ∀ r, t₀ < t' r := fun r ↦ ht_mono (Fin.succ_pos r)
    have ht'_le : ∀ r, t' r ≤ T := fun r ↦ ht_le r.succ
    have hA' : A.restrict (Set.Ioc t₀ T ×ˢ Set.univ) = ∑ r, Measure.dirac (t' r, b' r) := by
      have hm : MeasurableSet (Set.Ioc t₀ T ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have hsub : Set.Ioc t₀ T ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioc a T ×ˢ Set.univ :=
        Set.prod_mono (Set.Ioc_subset_Ioc_left hat₀.le) Subset.rfl
      rw [← Measure.restrict_restrict_of_subset hsub, hA, restrict_finset_sum, Fin.sum_univ_succ]
      have hz0 : (Measure.dirac (t 0, b 0)).restrict (Set.Ioc t₀ T ×ˢ Set.univ) = 0 := by
        rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
        rintro ⟨⟨hlt, _⟩, _⟩; exact lt_irrefl t₀ hlt
      rw [hz0, zero_add]
      exact Finset.sum_congr rfl fun r _ ↦ restrict_dirac_of_mem hm ⟨⟨ht'_gt r, ht'_le r⟩,
        mem_univ _⟩
    obtain ⟨hT_fin, hInt2, hbal2⟩ := ih ht₀T t' b' ht'_gt ht'_le
      (fun _ _ hij ↦ ht_mono (Fin.succ_lt_succ_iff.mpr hij)) (fun r ↦ hb r.succ) ht₀_fin hA'
    refine ⟨hT_fin, hInt1.trans hInt2, ?_⟩
    have hadd_int := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    rw [Fin.sum_univ_succ, ← hadd_int]; dsimp [t', b'] at hbal2; linarith [hbal1, hbal2]

/-- Pathwise quadratic workload balance on `[0, T]` across finite distinct arrivals
`0 < t_0 < ... < t_{k-1} ≤ T` with `b_r ≥ 0` and `V_∞(A) < ∞`. -/
theorem pathwise_workload_balance {A : Measure (ℝ × ℝ)} {T : ℝ} (hT : 0 ≤ T)
    {k : ℕ} (t b : Fin k → ℝ) (ht_pos : ∀ r, 0 < t r) (ht_le : ∀ r, t r ≤ T)
    (ht_mono : StrictMono t) (hb : ∀ r, 0 ≤ b r) (hfin : reichWorkloadENN A < ⊤)
    (hA : A.restrict (Set.Ioc 0 T ×ˢ Set.univ) = ∑ r, Measure.dirac (t r, b r)) :
    reichWorkloadENN (A.markedShift T) < ⊤ ∧ IntervalIntegrable (reichWorkloadAt A) volume 0 T ∧
      reichWorkloadAt A T ^ 2 - reichWorkloadAt A 0 ^ 2 =
        -2 * (∫ x in (0 : ℝ)..T, reichWorkloadAt A x) +
          ∑ r : Fin k, (2 * preArrivalWorkload A (t r) * b r + b r ^ 2) :=
  pathwise_workload_balance_Ioc hT t b ht_pos ht_le ht_mono hb (by simpa using hfin) hA

private lemma exists_order_finset_fst (s : Finset (ℝ × ℝ))
    (hs_inj : Set.InjOn Prod.fst (s : Set (ℝ × ℝ))) :
    ∃ (t b : Fin (s.image Prod.fst).card → ℝ), StrictMono t ∧
      Function.Injective (fun r ↦ (t r, b r)) ∧ (∀ r, (t r, b r) ∈ s) ∧
      Finset.image (fun r ↦ (t r, b r)) Finset.univ = s := by
  classical
  let ts : Finset ℝ := s.image Prod.fst; let emb : Fin ts.card ↪o ℝ := ts.orderEmbOfFin rfl
  have hex (r : Fin ts.card) : ∃ p ∈ s, p.1 = emb r :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem ts rfl r)
  let p_of : Fin ts.card → ℝ × ℝ := fun r ↦ Classical.choose (hex r)
  have hp_mem (r : Fin ts.card) : p_of r ∈ s := (Classical.choose_spec (hex r)).1
  have hp_fst (r : Fin ts.card) : (p_of r).1 = emb r := (Classical.choose_spec (hex r)).2
  have hpair (r : Fin ts.card) : (emb r, (p_of r).2) = p_of r := Prod.ext (hp_fst r).symm rfl
  refine ⟨emb, fun r ↦ (p_of r).2, emb.strictMono, ?_, ?_, ?_⟩
  · intro r₁ r₂ h; exact emb.injective (congrArg Prod.fst h)
  · intro r; rw [hpair]; exact hp_mem r
  · refine Finset.Subset.antisymm (Finset.image_subset_iff.mpr fun r _ ↦ ?_) ?_
    · rw [hpair]; exact hp_mem r
    · intro p hp
      obtain ⟨r, hr⟩ : p.1 ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem Prod.fst hp
      have hmemr : (emb r, (p_of r).2) ∈ s := by rw [hpair]; exact hp_mem r
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hs_inj hmemr hp (hr : emb r = p.1)⟩

/-- Pathwise quadratic workload balance over a `Finset` of arrivals with distinct arrival times
in `(0, T]`. -/
theorem pathwise_workload_balance_finset {A : Measure (ℝ × ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (s : Finset (ℝ × ℝ)) (hs_mem : ∀ p ∈ s, p.1 ∈ Set.Ioc 0 T ∧ 0 ≤ p.2)
    (hs_inj : Set.InjOn Prod.fst (s : Set (ℝ × ℝ))) (hfin : reichWorkloadENN A < ⊤)
    (hA : A.restrict (Set.Ioc 0 T ×ˢ Set.univ) = ∑ p ∈ s, Measure.dirac p) :
    reichWorkloadENN (A.markedShift T) < ⊤ ∧ IntervalIntegrable (reichWorkloadAt A) volume 0 T ∧
      reichWorkloadAt A T ^ 2 - reichWorkloadAt A 0 ^ 2 =
        -2 * (∫ x in (0 : ℝ)..T, reichWorkloadAt A x) +
          ∑ p ∈ s, (2 * preArrivalWorkload A p.1 * p.2 + p.2 ^ 2) := by
  classical
  obtain ⟨t, b, ht_mono, hinj, hmem, himg⟩ := exists_order_finset_fst s hs_inj
  have hinj' : ∀ r₁ ∈ Finset.univ, ∀ r₂ ∈ Finset.univ, (t r₁, b r₁) = (t r₂, b r₂) → r₁ = r₂ :=
    fun _ _ _ _ h ↦ hinj h
  have hsum_dir : (∑ p ∈ s, Measure.dirac p) = ∑ r, Measure.dirac (t r, b r) := by
    conv_lhs => rw [← himg]; exact Finset.sum_image hinj'
  have hsum_term : (∑ p ∈ s, (2 * preArrivalWorkload A p.1 * p.2 + p.2 ^ 2)) =
      ∑ r, (2 * preArrivalWorkload A (t r) * b r + b r ^ 2) := by
    conv_lhs => rw [← himg]; exact Finset.sum_image hinj'
  rw [hsum_term]
  exact pathwise_workload_balance hT t b
    (fun r ↦ (hs_mem _ (hmem r)).1.1) (fun r ↦ (hs_mem _ (hmem r)).1.2)
    ht_mono (fun r ↦ (hs_mem _ (hmem r)).2) hfin (hA.trans hsum_dir)

end PathwiseBalance

end Papers.arxiv_2609_25084
