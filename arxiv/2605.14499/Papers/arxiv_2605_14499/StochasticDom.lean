module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StochasticDomination.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_14499.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Product Uniform Measure, Stochastic Dominance, and Run-Mass Tail Bounds

Develops the probabilistic foundations used in Section 2, Section 4, and Appendix A of Rajiv
Raman, Siddhartha Sarkar, and Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted Points"
(`arXiv:2605.14499`).

## Main definitions

- `unitUniformMeasure`, `piUnitUniform`: uniform `[0, 1)` probability measure and its finite
  independent product across lines.
- `StochDom`: first-order stochastic dominance `X ⪯_st Y` via upper tails `ℙ[X ≥ s] ≤ ℙ[Y ≥ s]`.
- `downRunSet`, `upRunSet`, `blockSet`, `downRunMass`, `upRunMass`, `blockMass`: maximal
  consecutive unselected runs and their LP masses on a finite ordered line.

## Main results

- `stochastic_sum_dominance`: Lemma `lem:stochastic_sum_dominance` (Appendix A), proved via
  `Cslib.Probability.StochasticallyDominates.add_prod`.
- `exp_sum_tail_prob`: `ℙ[E₁ + E₂ ≥ 1] = (r + 1) e^{-r}` for i.i.d. `Exp(r)` variables.
- `sum_tail_le_of_indep_exp_bound`: exponential sum tail bound via stochastic dominance.
- `runMass_bounds_of_indep`: unified Lemma `lem:LpRp` (rate `1`) and Lemma `lem:Ap_d_orient`
  (rate `k`).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Product Uniform Probability Space -/

/-- The uniform probability measure on `[0, 1)` inside `ℝ`. -/
noncomputable def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    simp [unitUniformMeasure, Real.volume_Ico]

/-- Product uniform probability measure on `[0, 1)^ι` for a finite index type `ι`. -/
noncomputable def piUnitUniform (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => unitUniformMeasure

instance instIsProbabilityMeasurePiUnitUniform (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (piUnitUniform ι) := by
  unfold piUnitUniform
  infer_instance

/-- For any `a b : ℝ`, `{u : ℝ | inShiftedLattice a b u}` is measurable. -/
theorem measurableSet_inShiftedLattice_all (a b : ℝ) :
    MeasurableSet {u : ℝ | inShiftedLattice a b u} := by
  have heq : {u : ℝ | inShiftedLattice a b u} = ⋃ k : ℤ, Set.Ico (a - k) (b - k) := by
    ext u
    simp only [Set.mem_ofPred_eq, inShiftedLattice_iff, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨k, by linarith, by linarith⟩
    · rintro ⟨k, h1, h2⟩; exact ⟨k, by linarith, by linarith⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ => measurableSet_Ico

/-- Under `unitUniformMeasure`, `{u | inShiftedLattice a b u}` has measure `ENNReal.ofReal (b - a)`
whenever `b - a ≤ 1`. -/
theorem unitUniformMeasure_inShiftedLattice {a b : ℝ} (hlen : b - a ≤ 1) :
    unitUniformMeasure {u : ℝ | inShiftedLattice a b u} = ENNReal.ofReal (b - a) := by
  rw [unitUniformMeasure, Measure.restrict_apply' measurableSet_Ico]
  have heq : {u : ℝ | inShiftedLattice a b u} ∩ Set.Ico (0 : ℝ) 1 =
      {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ inShiftedLattice a b u} := by
    ext u; simp [and_comm]
  rw [heq]
  exact volume_inShiftedLattice hlen

/-- Under `unitUniformMeasure`, the real probability of `{u | inShiftedLattice a b u}` equals
`b - a` when `0 ≤ b - a ≤ 1`. -/
theorem unitUniformMeasure_real_inShiftedLattice {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    unitUniformMeasure.real {u : ℝ | inShiftedLattice a b u} = b - a := by
  rw [Measure.real, unitUniformMeasure_inShiftedLattice hlen,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Marginal measure of a single coordinate event under `piUnitUniform ι`. -/
theorem piUnitUniform_single_coord {ι : Type*} [Fintype ι]
    (i : ι) {E : Set ℝ} (hE : MeasurableSet E) :
    piUnitUniform ι {ω | ω i ∈ E} = unitUniformMeasure E := by
  classical
  have hpre : {ω : ι → ℝ | ω i ∈ E} = Function.eval i ⁻¹' E := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hE]
  unfold piUnitUniform
  rw [Measure.pi_map_eval]
  simp

/-- Finite intersection of coordinate events under `piUnitUniform ι` factors as a product. -/
theorem piUnitUniform_finset_inter {ι : Type*} [Fintype ι]
    (S : Finset ι) (E : ι → Set ℝ) :
    piUnitUniform ι {ω | ∀ i ∈ S, ω i ∈ E i} = ∏ i ∈ S, unitUniformMeasure (E i) := by
  classical
  have hpre : {ω : ι → ℝ | ∀ i ∈ S, ω i ∈ E i} =
      Set.univ.pi (fun i => if i ∈ S then E i else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i; split_ifs with hi
      · exact h i hi
      · exact Set.mem_univ _
    · intro h i hi; simpa [hi] using h i
  rw [hpre]
  unfold piUnitUniform
  rw [Measure.pi_pi]
  have hprod : ∏ i : ι, unitUniformMeasure (if i ∈ S then E i else Set.univ) =
      ∏ i : ι, if i ∈ S then unitUniformMeasure (E i) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hprod, Finset.prod_ite_mem, Finset.univ_inter]

/-- Coordinate projections on `piUnitUniform ι` are mutually independent. -/
theorem iIndepFun_eval_piUnitUniform (ι : Type*) [Fintype ι] :
    iIndepFun (fun i (ω : ι → ℝ) => ω i) (piUnitUniform ι) :=
  iIndepFun_pi (μ := fun _ : ι => unitUniformMeasure) (X := fun _ => id)
    (fun _ => aemeasurable_id)

/-! ### 2. First-Order Stochastic Dominance and Exponential Tail Sums -/

/-- First-order stochastic dominance `X ⪯_st Y` (`main.tex:1222-1226`):
`ℙ[X ≥ s] ≤ ℙ[Y ≥ s]` for all `s ∈ ℝ`. -/
def StochDom {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) : Prop :=
  ∀ s : ℝ, μ.real {ω | s ≤ X ω} ≤ ν.real {ω | s ≤ Y ω}

/-- Equivalence between `StochDom` on real-valued random variables and
`Cslib.Probability.StochasticallyDominates` on their pushforward distributions. -/
theorem stochDom_iff_cslib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    StochDom μ ν X Y ↔ Cslib.Probability.StochasticallyDominates (ν.map Y) (μ.map X) := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [Cslib.Probability.stochasticallyDominates_real_iff_Ici]
  constructor
  · intro h s
    have h1 : (μ.map X) (Set.Ici s) = μ {ω | s ≤ X ω} := Measure.map_apply hX measurableSet_Ici
    have h2 : (ν.map Y) (Set.Ici s) = ν {ω | s ≤ Y ω} := Measure.map_apply hY measurableSet_Ici
    rw [h1, h2]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp (h s)
  · intro h s
    have h1 : (μ.map X) (Set.Ici s) = μ {ω | s ≤ X ω} := Measure.map_apply hX measurableSet_Ici
    have h2 : (ν.map Y) (Set.Ici s) = ν {ω | s ≤ Y ω} := Measure.map_apply hY measurableSet_Ici
    have hle := h s
    rw [h1, h2] at hle
    exact ENNReal.toReal_mono (measure_ne_top ν _) hle

/-- **Lemma `lem:stochastic_sum_dominance` (`main.tex:462-467`, Appendix A `main.tex:1218-1253`)**:
if `X₁ ⊥ X₂`, `Y₁ ⊥ Y₂`, `X₁ ⪯_st Y₁`, and `X₂ ⪯_st Y₂`, then `X₁ + X₂ ⪯_st Y₁ + Y₂`. -/
theorem stochastic_sum_dominance {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X₁ X₂ : Ω₁ → ℝ} {Y₁ Y₂ : Ω₂ → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hIndX : IndepFun X₁ X₂ μ) (hIndY : IndepFun Y₁ Y₂ ν)
    (h1 : StochDom μ ν X₁ Y₁) (h2 : StochDom μ ν X₂ Y₂) :
    StochDom μ ν (fun ω => X₁ ω + X₂ ω) (fun ω => Y₁ ω + Y₂ ω) := by
  have hd1 := (stochDom_iff_cslib hX₁ hY₁).mp h1
  have hd2 := (stochDom_iff_cslib hX₂ hY₂).mp h2
  have hadd := Cslib.Probability.StochasticallyDominates.add_prod hd1 hd2
  have hmapX : μ.map (fun ω => X₁ ω + X₂ ω) =
      ((μ.map X₁).prod (μ.map X₂)).map (fun p : ℝ × ℝ => p.1 + p.2) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp hIndX,
      Measure.map_map measurable_add (hX₁.prodMk hX₂)]
    rfl
  have hmapY : ν.map (fun ω => Y₁ ω + Y₂ ω) =
      ((ν.map Y₁).prod (ν.map Y₂)).map (fun p : ℝ × ℝ => p.1 + p.2) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable).mp hIndY,
      Measure.map_map measurable_add (hY₁.prodMk hY₂)]
    rfl
  rw [stochDom_iff_cslib (X := fun ω => X₁ ω + X₂ ω) (Y := fun ω => Y₁ ω + Y₂ ω)
    (hX₁.add hX₂) (hY₁.add hY₂), hmapX, hmapY]
  exact hadd

/-- Tail probability of `expMeasure r` on `Set.Ici t`. -/
theorem expMeasure_Ici {r : ℝ} (hr : 0 < r) (t : ℝ) :
    expMeasure r (Set.Ici t) = ENNReal.ofReal (if 0 ≤ t then Real.exp (-(r * t)) else 1) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hexp_eq : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hsing : expMeasure r {t} = 0 := by
    rw [hexp_eq, withDensity_apply _ (measurableSet_singleton t),
      setLIntegral_measure_zero _ _ (by simp)]
  have hIic : expMeasure r (Set.Iic t) =
      ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(r * t)) else 0) := by
    rw [hexp_eq, withDensity_apply _ measurableSet_Iic,
      lintegral_exponentialPDF_eq_antiDeriv hr t]
  have hIoi : expMeasure r (Set.Ioi t) =
      ENNReal.ofReal (if 0 ≤ t then Real.exp (-(r * t)) else 1) := by
    have hc : Set.Ioi t = (Set.Iic t)ᶜ := Set.compl_Iic.symm
    rw [hc, prob_compl_eq_one_sub measurableSet_Iic, hIic]
    split_ifs with ht
    · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
        have : Real.exp (-(r * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith)]
      congr 1; ring
    · simp
  have hunion : Set.Ici t = {t} ∪ Set.Ioi t := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
      fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt⟩
  have hdisj : Disjoint ({t} : Set ℝ) (Set.Ioi t) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff] at hx1
    simp only [Set.mem_Ioi, hx1] at hx2; exact lt_irrefl _ hx2
  rw [hunion, measure_union hdisj measurableSet_Ioi, hsing, zero_add, hIoi]

/-- Real tail probability of `expMeasure r` on `Set.Ici t`. -/
theorem expMeasure_real_Ici {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Set.Ici t) = if 0 ≤ t then Real.exp (-(r * t)) else 1 := by
  rw [Measure.real, expMeasure_Ici hr t, ENNReal.toReal_ofReal]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact zero_le_one

/-- Exact Gamma(2, r) tail probability: for i.i.d. `E₁, E₂ ~ Exp(r)` with `r > 0`,
`ℙ[E₁ + E₂ ≥ 1] = (r + 1) e^{-r}` (`main.tex:480` for `r = 1` and `main.tex:805` for `r = k`). -/
theorem exp_sum_tail_prob {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).real {p : ℝ × ℝ | 1 ≤ p.1 + p.2} =
      (r + 1) * Real.exp (-r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hexp_eq : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hS : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 + p.2} :=
    measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  have hprod : ((expMeasure r).prod (expMeasure r)) {p : ℝ × ℝ | 1 ≤ p.1 + p.2} =
      ∫⁻ x, expMeasure r (Set.Ici (1 - x)) ∂(expMeasure r) := by
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun x => ?_
    congr 1; ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  have hdens : ∫⁻ x, expMeasure r (Set.Ici (1 - x)) ∂(expMeasure r) =
      ∫⁻ x, exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume := by
    have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
    have hfun : (fun x => expMeasure r (Set.Ici (1 - x))) =
        fun x => ENNReal.ofReal (if x ≤ 1 then Real.exp (-(r * (1 - x))) else 1) := by
      funext x
      rw [expMeasure_Ici hr (1 - x)]
      congr 1
      by_cases hx : x ≤ 1 <;> simp [hx, sub_nonneg]
    have hm_tail : Measurable (fun x => expMeasure r (Set.Ici (1 - x))) := by
      rw [hfun]
      refine ENNReal.measurable_ofReal.comp ?_
      exact Measurable.ite measurableSet_Iic
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.sub measurable_id)).neg)
        measurable_const
    exact lintegral_withDensity_eq_lintegral_mul volume hpdf hm_tail
  have hsplit : ∫⁻ x, exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume =
      (∫⁻ x in Set.Iio (0 : ℝ), exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume) +
      (∫⁻ x in Set.Icc (0 : ℝ) 1, exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume) +
      (∫⁻ x in Set.Ioi (1 : ℝ), exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume) := by
    have hunion1 : (Set.univ : Set ℝ) = Set.Iic (1 : ℝ) ∪ Set.Ioi 1 := (Set.Iic_union_Ioi).symm
    have hunion2 : Set.Iic (1 : ℝ) = Set.Iio (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      constructor
      · intro h; by_cases hx : x < 0
        · exact Or.inl hx
        · exact Or.inr ⟨not_lt.mp hx, h⟩
      · rintro (h | ⟨_, h⟩) <;> linarith
    have hdisj1 : Disjoint (Set.Iic (1 : ℝ)) (Set.Ioi 1) := Set.Iic_disjoint_Ioi le_rfl
    have hdisj2 : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_Iio] at hx1
      simp only [Set.mem_Icc] at hx2; linarith
    rw [← setLIntegral_univ, hunion1, lintegral_union measurableSet_Ioi hdisj1,
      hunion2, lintegral_union measurableSet_Icc hdisj2]
  have hpart1 : ∫⁻ x in Set.Iio (0 : ℝ),
      exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) (fun x hx => by
      rw [exponentialPDF_of_neg hx, zero_mul])]
    simp
  have hpart2 : ∫⁻ x in Set.Icc (0 : ℝ) 1,
      exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume =
      ENNReal.ofReal (r * Real.exp (-r)) := by
    have hcongr : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) =
          ENNReal.ofReal (r * Real.exp (-r)) := by
      intro x ⟨hx0, hx1⟩
      rw [exponentialPDF_of_nonneg hx0, expMeasure_Ici hr (1 - x),
        ite_eq_left (sub_nonneg.mpr hx1),
        ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_const, Real.volume_Icc]
    simp
  have hpart3 : ∫⁻ x in Set.Ioi (1 : ℝ),
      exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) ∂volume =
      ENNReal.ofReal (Real.exp (-r)) := by
    have hcongr : ∀ x ∈ Set.Ioi (1 : ℝ),
        exponentialPDF r x * expMeasure r (Set.Ici (1 - x)) = exponentialPDF r x := by
      intro x hx
      rw [expMeasure_Ici hr (1 - x), ite_eq_right (by linarith [Set.mem_Ioi.mp hx]),
        ENNReal.ofReal_one, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hEq : ∫⁻ x in Set.Ioi (1 : ℝ), exponentialPDF r x ∂volume = expMeasure r (Set.Ioi 1) := by
      rw [hexp_eq, withDensity_apply _ measurableSet_Ioi]
    rw [hEq]
    have hsing : expMeasure r {1} = 0 := by
      rw [hexp_eq, withDensity_apply _ (measurableSet_singleton 1),
        setLIntegral_measure_zero _ _ (by simp)]
    have hIci := expMeasure_Ici hr 1
    have hunion : Set.Ici (1 : ℝ) = {1} ∪ Set.Ioi 1 := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
        fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt⟩
    have hdisj : Disjoint ({1} : Set ℝ) (Set.Ioi 1) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff] at hx1
      simp only [Set.mem_Ioi, hx1] at hx2; exact lt_irrefl _ hx2
    rw [hunion, measure_union hdisj measurableSet_Ioi, hsing, zero_add] at hIci
    simpa using hIci
  rw [Measure.real, hprod, hdens, hsplit, hpart1, hpart2, hpart3, zero_add,
    ← ENNReal.ofReal_add (mul_nonneg hr.le (Real.exp_pos _).le) (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Combined exponential tail bound: if `X₁ ⊥ X₂` satisfy `ℙ[Xᵢ ≥ t] ≤ e^{-r t}` for all `t ≥ 0`
(with `r > 0`), then `ℙ[X₁ + X₂ ≥ 1] ≤ (r + 1) e^{-r}`. -/
theorem sum_tail_le_of_indep_exp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hInd : IndepFun X₁ X₂ μ) {r : ℝ} (hr : 0 < r)
    (ht1 : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ X₁ ω} ≤ Real.exp (-(r * t)))
    (ht2 : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ X₂ ω} ≤ Real.exp (-(r * t))) :
    μ.real {ω | 1 ≤ X₁ ω + X₂ ω} ≤ (r + 1) * Real.exp (-r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let ν : Measure (ℝ × ℝ) := (expMeasure r).prod (expMeasure r)
  have hYInd : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ν := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [ν, Measure.map_fst_prod, Measure.map_snd_prod]
  have hdom1 : StochDom μ ν X₁ Prod.fst := by
    intro s
    have hfst : ν.real {p : ℝ × ℝ | s ≤ p.1} = (expMeasure r).real (Set.Ici s) := by
      have hset : {p : ℝ × ℝ | s ≤ p.1} = Set.Ici s ×ˢ Set.univ := by ext ⟨a, b⟩; simp
      rw [Measure.real, hset, Measure.prod_prod, measure_univ, mul_one, Measure.real]
    rw [hfst, expMeasure_real_Ici hr s]
    split_ifs with hs
    · exact ht1 s hs
    · exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hdom2 : StochDom μ ν X₂ Prod.snd := by
    intro s
    have hsnd : ν.real {p : ℝ × ℝ | s ≤ p.2} = (expMeasure r).real (Set.Ici s) := by
      have hset : {p : ℝ × ℝ | s ≤ p.2} = Set.univ ×ˢ Set.Ici s := by ext ⟨a, b⟩; simp
      rw [Measure.real, hset, Measure.prod_prod, measure_univ, one_mul, Measure.real]
    rw [hsnd, expMeasure_real_Ici hr s]
    split_ifs with hs
    · exact ht2 s hs
    · exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hsum := stochastic_sum_dominance hX₁ hX₂ measurable_fst measurable_snd hInd hYInd hdom1 hdom2
  exact (hsum 1).trans_eq (exp_sum_tail_prob hr)

/-! ### 3. Abstract 1D Run-Mass Tail Bounds (Unified Lemma `lem:LpRp` & `lem:Ap_d_orient`) -/

/-- Indices in `Fin m` forming the maximal consecutive unselected run ending at `p`
(empty if `sel p = true`). -/
def downRunSet {m : ℕ} (sel : Fin m → Bool) (p : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => j ≤ p ∧ ∀ k : Fin m, j ≤ k → k ≤ p → sel k = false

/-- Indices in `Fin m` forming the maximal consecutive unselected run strictly above `p`. -/
def upRunSet {m : ℕ} (sel : Fin m → Bool) (p : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => p < j ∧ ∀ k : Fin m, p < k → k ≤ j → sel k = false

/-- Indices in `Fin m` forming the maximal consecutive unselected block containing `p`
(empty if `sel p = true`). -/
def blockSet {m : ℕ} (sel : Fin m → Bool) (p : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j =>
    (j ≤ p ∧ ∀ k : Fin m, j ≤ k → k ≤ p → sel k = false) ∨
    (p < j ∧ ∀ k : Fin m, p ≤ k → k ≤ j → sel k = false)

/-- LP mass `D_p` of the maximal consecutive unselected run ending at `p`. -/
def downRunMass {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) (p : Fin m) : ℝ :=
  ∑ j ∈ downRunSet sel p, x j

/-- LP mass `U_p` of the maximal consecutive unselected run immediately above `p`. -/
def upRunMass {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) (p : Fin m) : ℝ :=
  ∑ j ∈ upRunSet sel p, x j

/-- LP mass of the maximal unselected block containing `p` (zero if `sel p = true`). -/
def blockMass {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) (p : Fin m) : ℝ :=
  ∑ j ∈ blockSet sel p, x j

/-- Membership characterization of `downRunSet`. -/
theorem mem_downRunSet {m : ℕ} {sel : Fin m → Bool} {p j : Fin m} :
    j ∈ downRunSet sel p ↔ j ≤ p ∧ ∀ k : Fin m, j ≤ k → k ≤ p → sel k = false := by
  simp [downRunSet]

/-- Membership characterization of `upRunSet`. -/
theorem mem_upRunSet {m : ℕ} {sel : Fin m → Bool} {p j : Fin m} :
    j ∈ upRunSet sel p ↔ p < j ∧ ∀ k : Fin m, p < k → k ≤ j → sel k = false := by
  simp [upRunSet]

/-- Membership characterization of `blockSet`. -/
theorem mem_blockSet {m : ℕ} {sel : Fin m → Bool} {p j : Fin m} :
    j ∈ blockSet sel p ↔
      (j ≤ p ∧ ∀ k : Fin m, j ≤ k → k ≤ p → sel k = false) ∨
      (p < j ∧ ∀ k : Fin m, p ≤ k → k ≤ j → sel k = false) := by
  simp [blockSet]

/-- Expansion of `downRunMass` as a finite sum over `downRunSet`. -/
theorem downRunMass_eq {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) (p : Fin m) :
    downRunMass x sel p = ∑ j ∈ downRunSet sel p, x j := by
  rfl

/-- Expansion of `upRunMass` as a finite sum over `upRunSet`. -/
theorem upRunMass_eq {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) (p : Fin m) :
    upRunMass x sel p = ∑ j ∈ upRunSet sel p, x j := by
  rfl

/-- Expansion of `blockMass` as a finite sum over `blockSet`. -/
theorem blockMass_eq {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool) (p : Fin m) :
    blockMass x sel p = ∑ j ∈ blockSet sel p, x j := by
  rfl

/-- When `sel p = false`, the block containing `p` decomposes as the disjoint union of
`downRunSet` and `upRunSet`, so `blockMass = downRunMass + upRunMass`. -/
theorem blockMass_eq_downRunMass_add_upRunMass {m : ℕ} (x : Fin m → ℝ) (sel : Fin m → Bool)
    (p : Fin m) (hp : sel p = false) :
    blockMass x sel p = downRunMass x sel p + upRunMass x sel p := by
  unfold blockMass downRunMass upRunMass
  have hdisj : Disjoint (downRunSet sel p) (upRunSet sel p) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2.1
    have h2 := (Finset.mem_filter.mp hj2).2.1
    exact not_lt_of_ge h1 h2
  have hunion : blockSet sel p = downRunSet sel p ∪ upRunSet sel p := by
    ext j
    simp only [blockSet, downRunSet, upRunSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    refine or_congr_right (and_congr_right fun _ => ?_)
    constructor
    · intro h k hpk hkj; exact h k (le_of_lt hpk) hkj
    · intro h k hpk hkj
      rcases eq_or_lt_of_le hpk with rfl | hlt
      · exact hp
      · exact h k hlt hkj
  rw [hunion, Finset.sum_union hdisj]

/-- Every element `j` of `downRunSet sel p` satisfies `sel j = false`. -/
theorem mem_downRunSet_unselected {m : ℕ} {sel : Fin m → Bool} {p j : Fin m}
    (hj : j ∈ downRunSet sel p) : sel j = false :=
  (Finset.mem_filter.mp hj).2.2 j le_rfl (Finset.mem_filter.mp hj).2.1

/-- Every element `j` of `upRunSet sel p` satisfies `sel j = false`. -/
theorem mem_upRunSet_unselected {m : ℕ} {sel : Fin m → Bool} {p j : Fin m}
    (hj : j ∈ upRunSet sel p) : sel j = false :=
  (Finset.mem_filter.mp hj).2.2 j (Finset.mem_filter.mp hj).2.1 le_rfl

/-- `downRunMass` depends only on the coordinates `{j | j ≤ p}`. -/
theorem downRunMass_eq_of_eq_on_le {m : ℕ} (x : Fin m → ℝ) (sel₁ sel₂ : Fin m → Bool)
    (p : Fin m) (h : ∀ j : Fin m, j ≤ p → sel₁ j = sel₂ j) :
    downRunMass x sel₁ p = downRunMass x sel₂ p := by
  unfold downRunMass downRunSet
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => forall_congr' fun k =>
    imp_congr_right fun _ => imp_congr_right fun hkp => ?_
  rw [h k hkp]

/-- `upRunMass` depends only on the coordinates `{j | p < j}`. -/
theorem upRunMass_eq_of_eq_on_gt {m : ℕ} (x : Fin m → ℝ) (sel₁ sel₂ : Fin m → Bool)
    (p : Fin m) (h : ∀ j : Fin m, p < j → sel₁ j = sel₂ j) :
    upRunMass x sel₁ p = upRunMass x sel₂ p := by
  unfold upRunMass upRunSet
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => forall_congr' fun k =>
    imp_congr_right fun hpk => imp_congr_right fun _ => ?_
  rw [h k hpk]

/-- Deterministic suffix-witness implication for `downRunMass ≥ t`. -/
theorem exists_suffix_of_downRunMass_ge {m : ℕ} {x : Fin m → ℝ} {p : Fin m} {t : ℝ} (ht : 0 < t) :
    (∀ sel : Fin m → Bool, ¬ t ≤ downRunMass x sel p) ∨
      ∃ j₀ : Fin m, j₀ ≤ p ∧ t ≤ ∑ i ∈ Finset.Icc j₀ p, x i ∧
        ∀ sel : Fin m → Bool, t ≤ downRunMass x sel p →
          ∀ i ∈ Finset.Icc j₀ p, sel i = false := by
  let C : Finset (Fin m) :=
    Finset.univ.filter fun j => j ≤ p ∧ t ≤ ∑ i ∈ Finset.Icc j p, x i
  by_cases hC : C.Nonempty
  · right
    let j₀ := C.max' hC
    have hj₀C : j₀ ∈ C := Finset.max'_mem C hC
    obtain ⟨hj₀p, hj₀mass⟩ := (Finset.mem_filter.mp hj₀C).2
    refine ⟨j₀, hj₀p, hj₀mass, fun sel hmass i hi => ?_⟩
    have hne : (downRunSet sel p).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [downRunMass, hempty, Finset.sum_empty] at hmass
      linarith
    let jmin := (downRunSet sel p).min' hne
    have hjmin_mem : jmin ∈ downRunSet sel p := Finset.min'_mem _ hne
    have hdown_eq : downRunSet sel p = Finset.Icc jmin p := by
      ext k
      simp only [Finset.mem_Icc]
      constructor
      · intro hk
        exact ⟨Finset.min'_le _ k hk, (Finset.mem_filter.mp hk).2.1⟩
      · rintro ⟨hk1, hk2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2, fun u huk hup => ?_⟩
        exact (Finset.mem_filter.mp hjmin_mem).2.2 u (le_trans hk1 huk) hup
    have hjminC : jmin ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjmin_mem).2.1, ?_⟩
      rwa [downRunMass, hdown_eq] at hmass
    have hjmin_le : jmin ≤ j₀ := Finset.le_max' C jmin hjminC
    have hi_down : i ∈ downRunSet sel p := by
      rw [hdown_eq, Finset.mem_Icc]
      exact ⟨le_trans hjmin_le (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
    exact mem_downRunSet_unselected hi_down
  · left
    intro sel hmass
    have hne : (downRunSet sel p).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [downRunMass, hempty, Finset.sum_empty] at hmass
      linarith
    let jmin := (downRunSet sel p).min' hne
    have hjmin_mem : jmin ∈ downRunSet sel p := Finset.min'_mem _ hne
    have hdown_eq : downRunSet sel p = Finset.Icc jmin p := by
      ext k
      simp only [Finset.mem_Icc]
      constructor
      · intro hk
        exact ⟨Finset.min'_le _ k hk, (Finset.mem_filter.mp hk).2.1⟩
      · rintro ⟨hk1, hk2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2, fun u huk hup => ?_⟩
        exact (Finset.mem_filter.mp hjmin_mem).2.2 u (le_trans hk1 huk) hup
    have hjminC : jmin ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjmin_mem).2.1, ?_⟩
      rwa [downRunMass, hdown_eq] at hmass
    exact hC ⟨jmin, hjminC⟩

/-- Deterministic prefix-witness implication for `upRunMass ≥ t`. -/
theorem exists_prefix_of_upRunMass_ge {m : ℕ} {x : Fin m → ℝ} {p : Fin m} {t : ℝ} (ht : 0 < t) :
    (∀ sel : Fin m → Bool, ¬ t ≤ upRunMass x sel p) ∨
      ∃ r₀ : Fin m, p < r₀ ∧ t ≤ ∑ i ∈ Finset.Ioc p r₀, x i ∧
        ∀ sel : Fin m → Bool, t ≤ upRunMass x sel p →
          ∀ i ∈ Finset.Ioc p r₀, sel i = false := by
  let C : Finset (Fin m) :=
    Finset.univ.filter fun r => p < r ∧ t ≤ ∑ i ∈ Finset.Ioc p r, x i
  by_cases hC : C.Nonempty
  · right
    let r₀ := C.min' hC
    have hr₀C : r₀ ∈ C := Finset.min'_mem C hC
    obtain ⟨hpr₀, hr₀mass⟩ := (Finset.mem_filter.mp hr₀C).2
    refine ⟨r₀, hpr₀, hr₀mass, fun sel hmass i hi => ?_⟩
    have hne : (upRunSet sel p).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [upRunMass, hempty, Finset.sum_empty] at hmass
      linarith
    let rmax := (upRunSet sel p).max' hne
    have hrmax_mem : rmax ∈ upRunSet sel p := Finset.max'_mem _ hne
    have hup_eq : upRunSet sel p = Finset.Ioc p rmax := by
      ext k
      simp only [Finset.mem_Ioc]
      constructor
      · intro hk
        exact ⟨(Finset.mem_filter.mp hk).2.1, Finset.le_max' _ k hk⟩
      · rintro ⟨hk1, hk2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, fun u hpu huk => ?_⟩
        exact (Finset.mem_filter.mp hrmax_mem).2.2 u hpu (le_trans huk hk2)
    have hrmaxC : rmax ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrmax_mem).2.1, ?_⟩
      rwa [upRunMass, hup_eq] at hmass
    have hr₀_le : r₀ ≤ rmax := Finset.min'_le C rmax hrmaxC
    have hi_up : i ∈ upRunSet sel p := by
      rw [hup_eq, Finset.mem_Ioc]
      exact ⟨(Finset.mem_Ioc.mp hi).1, le_trans (Finset.mem_Ioc.mp hi).2 hr₀_le⟩
    exact mem_upRunSet_unselected hi_up
  · left
    intro sel hmass
    have hne : (upRunSet sel p).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [upRunMass, hempty, Finset.sum_empty] at hmass
      linarith
    let rmax := (upRunSet sel p).max' hne
    have hrmax_mem : rmax ∈ upRunSet sel p := Finset.max'_mem _ hne
    have hup_eq : upRunSet sel p = Finset.Ioc p rmax := by
      ext k
      simp only [Finset.mem_Ioc]
      constructor
      · intro hk
        exact ⟨(Finset.mem_filter.mp hk).2.1, Finset.le_max' _ k hk⟩
      · rintro ⟨hk1, hk2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, fun u hpu huk => ?_⟩
        exact (Finset.mem_filter.mp hrmax_mem).2.2 u hpu (le_trans huk hk2)
    have hrmaxC : rmax ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrmax_mem).2.1, ?_⟩
      rwa [upRunMass, hup_eq] at hmass
    exact hC ⟨rmax, hrmaxC⟩

/-- **Unified Lemma `lem:LpRp` / `lem:Ap_d_orient`**: given independent Boolean selection variables
`sel : Fin m → Ω → Bool` on a probability space `(Ω, μ)` with
`ℙ[sel i = false] ≤ exp (-r * x i)` (`r > 0`), we have:
1. `ℙ[D_p ≥ t] ≤ e^{-r t}` for all `t ≥ 0`,
2. `ℙ[U_p ≥ t] ≤ e^{-r t}` for all `t ≥ 0`,
3. `D_p` and `U_p` are independent,
4. `ℙ[sel p = false ∧ blockMass ≥ 1] ≤ (r + 1) e^{-r}`. -/
theorem runMass_bounds_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {x : Fin m → ℝ} {r : ℝ} (hr : 0 < r)
    {sel : Fin m → Ω → Bool} (hmeas : ∀ i, Measurable (sel i))
    (hind : iIndepFun sel μ)
    (hsurv : ∀ i, μ.real {ω | sel i ω = false} ≤ Real.exp (-(r * x i)))
    (p : Fin m) :
    (∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ downRunMass x (fun i => sel i ω) p} ≤
        Real.exp (-(r * t))) ∧
    (∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ upRunMass x (fun i => sel i ω) p} ≤
        Real.exp (-(r * t))) ∧
    IndepFun (fun ω => downRunMass x (fun i => sel i ω) p)
      (fun ω => upRunMass x (fun i => sel i ω) p) μ ∧
    μ.real {ω | sel p ω = false ∧ 1 ≤ blockMass x (fun i => sel i ω) p} ≤
      (r + 1) * Real.exp (-r) := by
  have hprod_unselected : ∀ J : Finset (Fin m),
      μ.real {ω | ∀ i ∈ J, sel i ω = false} ≤ Real.exp (-(r * ∑ i ∈ J, x i)) := by
    intro J
    have hset : {ω | ∀ i ∈ J, sel i ω = false} = ⋂ i ∈ J, (sel i ⁻¹' {false}) := by
      ext ω; simp
    have hfact := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) J
      (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)
    rw [Measure.real, hset, hfact, ENNReal.toReal_prod]
    calc ∏ i ∈ J, (μ (sel i ⁻¹' {false})).toReal
        ≤ ∏ i ∈ J, Real.exp (-(r * x i)) :=
          Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) (fun i _ => hsurv i)
      _ = Real.exp (∑ i ∈ J, -(r * x i)) := (Real.exp_sum J _).symm
      _ = Real.exp (-(r * ∑ i ∈ J, x i)) := by
          congr 1; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hD_tail : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ downRunMass x (fun i => sel i ω) p} ≤ Real.exp (-(r * t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [mul_zero, neg_zero, Real.exp_zero]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · rcases exists_suffix_of_downRunMass_ge (x := x) (p := p) htpos with
        hnone | ⟨j₀, -, hmass, hsub⟩
      · have hemp : {ω | t ≤ downRunMass x (fun i => sel i ω) p} = ∅ := by
          ext ω; simp [hnone]
        rw [hemp, measureReal_empty]
        exact (Real.exp_pos _).le
      · have hle : μ.real {ω | t ≤ downRunMass x (fun i => sel i ω) p} ≤
            μ.real {ω | ∀ i ∈ Finset.Icc j₀ p, sel i ω = false} :=
          measureReal_mono (fun ω hω => hsub _ hω)
        exact hle.trans ((hprod_unselected (Finset.Icc j₀ p)).trans
          (Real.exp_le_exp.mpr (by nlinarith)))
  have hU_tail : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t ≤ upRunMass x (fun i => sel i ω) p} ≤ Real.exp (-(r * t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [mul_zero, neg_zero, Real.exp_zero]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    · rcases exists_prefix_of_upRunMass_ge (x := x) (p := p) htpos with
        hnone | ⟨r₀, -, hmass, hsub⟩
      · have hemp : {ω | t ≤ upRunMass x (fun i => sel i ω) p} = ∅ := by
          ext ω; simp [hnone]
        rw [hemp, measureReal_empty]
        exact (Real.exp_pos _).le
      · have hle : μ.real {ω | t ≤ upRunMass x (fun i => sel i ω) p} ≤
            μ.real {ω | ∀ i ∈ Finset.Ioc p r₀, sel i ω = false} :=
          measureReal_mono (fun ω hω => hsub _ hω)
        exact hle.trans ((hprod_unselected (Finset.Ioc p r₀)).trans
          (Real.exp_le_exp.mpr (by nlinarith)))
  let S₁ : Finset (Fin m) := Finset.univ.filter fun j => j ≤ p
  let S₂ : Finset (Fin m) := Finset.univ.filter fun j => p < j
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    exact not_lt_of_ge (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  let φ₁ : (S₁ → Bool) → ℝ := fun f =>
    downRunMass x (fun j => if h : j ∈ S₁ then f ⟨j, h⟩ else false) p
  let φ₂ : (S₂ → Bool) → ℝ := fun f =>
    upRunMass x (fun j => if h : j ∈ S₂ then f ⟨j, h⟩ else false) p
  have hD_eq : (fun ω => downRunMass x (fun i => sel i ω) p) =
      φ₁ ∘ (fun ω (i : S₁) => sel i.1 ω) := by
    funext ω
    exact downRunMass_eq_of_eq_on_le x _ _ p fun j hjp => by
      have hj : j ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩
      simp [hj]
  have hU_eq : (fun ω => upRunMass x (fun i => sel i ω) p) =
      φ₂ ∘ (fun ω (i : S₂) => sel i.1 ω) := by
    funext ω
    exact upRunMass_eq_of_eq_on_gt x _ _ p fun j hjp => by
      have hj : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩
      simp [hj]
  have hInd_fin := hind.indepFun_finset S₁ S₂ hSdisj hmeas
  have hInd_DU : IndepFun (fun ω => downRunMass x (fun i => sel i ω) p)
      (fun ω => upRunMass x (fun i => sel i ω) p) μ := by
    rw [hD_eq, hU_eq]
    exact hInd_fin.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)
  have hmeas_D : Measurable (fun ω => downRunMass x (fun i => sel i ω) p) := by
    rw [hD_eq]
    exact (measurable_of_finite φ₁).comp (Measurable.of_eval fun i : S₁ => hmeas i.1)
  have hmeas_U : Measurable (fun ω => upRunMass x (fun i => sel i ω) p) := by
    rw [hU_eq]
    exact (measurable_of_finite φ₂).comp (Measurable.of_eval fun i : S₂ => hmeas i.1)
  have hA : μ.real {ω | sel p ω = false ∧ 1 ≤ blockMass x (fun i => sel i ω) p} ≤
      (r + 1) * Real.exp (-r) := by
    have hsub : {ω | sel p ω = false ∧ 1 ≤ blockMass x (fun i => sel i ω) p} ⊆
        {ω | 1 ≤ downRunMass x (fun i => sel i ω) p + upRunMass x (fun i => sel i ω) p} := by
      intro ω ⟨hp, hm⟩
      rwa [blockMass_eq_downRunMass_add_upRunMass x _ p hp] at hm
    exact (measureReal_mono hsub).trans
      (sum_tail_le_of_indep_exp_bound hmeas_D hmeas_U hInd_DU hr hD_tail hU_tail)
  exact ⟨hD_tail, hU_tail, hInd_DU, hA⟩

/-- Measurability of a `Bool`-valued indicator `fun ω => decide (P ω)` from measurability of
`{ω | P ω}`. -/
theorem measurable_decide_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) :
    Measurable (fun ω => decide (P ω)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · convert MeasurableSet.univ
    ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    cases h : decide (P ω) <;> [exact hf; exact ht]
  · convert hP
    ext ω; by_cases hp : P ω <;> simp [hp, ht, hf]
  · convert hP.compl
    ext ω; by_cases hp : P ω <;> simp [hp, ht, hf]
  · convert MeasurableSet.empty
    ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    cases h : decide (P ω) <;> [exact hf; exact ht]

/-- Subadditivity of a nonnegative sum over a finite `biUnion`. -/
theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi₀]
    have h1 : ∑ a ∈ t i₀ ∪ s.biUnion t, f a ≤
        (∑ a ∈ t i₀, f a) + ∑ a ∈ s.biUnion t, f a := by
      have hu := Finset.sum_union_inter (s₁ := t i₀) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i₀ ∩ s.biUnion t, f a :=
        Finset.sum_nonneg fun a ha =>
          hf i₀ (Finset.mem_insert_self _ _) a (Finset.mem_of_mem_inter_left ha)
      linarith
    have h2 : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a :=
      ih fun i hi a ha => hf i (Finset.mem_insert_of_mem hi) a ha
    linarith

/-- Helper: `if P ω then c else 0` is integrable on a finite measure space when `{ω | P ω}` is
measurable. -/
theorem integrable_ite_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) (c : ℝ) :
    Integrable (fun ω => if P ω then c else 0) μ := by
  have heq : (fun ω => if P ω then c else 0) = {ω | P ω}.indicator (fun _ => c) := by
    funext ω; simp [Set.indicator_apply]
  rw [heq]
  exact (integrable_const c).indicator hP

/-- Helper: integral of `if P ω then c else 0` equals `μ.real {ω | P ω} * c`. -/
theorem integral_ite_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) (c : ℝ) :
    ∫ ω, (if P ω then c else 0) ∂μ = μ.real {ω | P ω} * c := by
  have heq : (fun ω => if P ω then c else 0) = {ω | P ω}.indicator (fun _ => c) := by
    funext ω; simp [Set.indicator_apply]
  rw [heq, integral_indicator_const c hP, smul_eq_mul]

end Papers.arxiv_2605_14499
