module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Stochastic
   Indexing Primitives for Non-Deterministic Molecular Archives", arXiv:2601.20921,
   https://arxiv.org/abs/2601.20921. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20921.MomentsRefutation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic & Fourth-Moment Interference Tools for HBF Error-Bound Refutations

Develops elementary product-measure conditioning, symmetric Paley–Zygmund lower tails, Khintchine
fourth-moment bounds, and exact second/fourth-moment control for bilinear circular-convolution
interference sums `∑ i, ⟨k_i * v_i, g⟩` on i.i.d. Rademacher tables. Used in
`Papers.arxiv_2601_20921.ErrorBoundsRefutation` to formally refute Theorem 2, Theorem 3, and the
Noise-Tolerance Corollary of Faruk Alpay and Levent Sarioglu (*"Stochastic Indexing Primitives for
Non-Deterministic Molecular Archives"*, `arXiv:2601.20921`).

## Main results

- `probReal_ge_mul_of_split`: product-measure conditioning lower bound on `rademacherTableMeasure`.
- `paley_zygmund_symmetric_lower_bound`: fourth-moment Paley–Zygmund lower tail (`≥ 1 / 32`) for
  symmetric random variables with `𝔼[Y^4] ≤ 9 (𝔼[Y^2])^2`.
- `khintchine_fourth_moment_le`: `𝔼[(∑ a_i Z_i)^4] ≤ 3 (∑ a_i^2)^2` for independent Rademachers.
- `interfTerm_second_moment`, `interfTerm_fourth_moment_le`, `interfSum_lower_tail_ge`: exact
  `d ‖g‖₂^2` second moment, `9 (d ‖g‖₂^2)^2` fourth-moment bound, and `1 / 32` lower-tail bound for
  the `m`-term interference sum.
- `base_event_prob_ge`: `1 / 4` probability lower bound for the base signal-vector alignment event
  `|∑ t, (v_0[t] - v_1[t]) k_0[σ t]| ≥ 2`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Papers.arxiv_2601_20921

/-! ### Elementary Probabilistic Tools for Rademacher Tables -/

section ProbabilityTools

/-- Almost every configuration under `rademacherTableMeasure ι` has all entries in `{1, -1}`. -/
theorem ae_rademacherTableMeasure_sign (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂rademacherTableMeasure ι, ∀ i : ι, ω i = 1 ∨ ω i = -1 :=
  ae_all_iff.mpr fun i ↦ (isRademacher_eval_rademacherTableMeasure i).ae_eq_one_or_neg_one

private lemma measurableSet_rademacher_sign (κ : Type*) [Countable κ] :
    MeasurableSet {ω : κ → ℝ | ∀ x : κ, ω x = 1 ∨ ω x = -1} := by
  have hset : {ω : κ → ℝ | ∀ x : κ, ω x = 1 ∨ ω x = -1} =
      Set.pi Set.univ fun _ : κ ↦ ({1, -1} : Set ℝ) := by
    ext ω; simp [Set.mem_pi]
  rw [hset]
  exact MeasurableSet.univ_pi fun _ ↦
    (MeasurableSet.singleton 1).union (MeasurableSet.singleton (-1))

private lemma rademacherTableMeasure_sign_eq_one (κ : Type*) [Fintype κ] :
    rademacherTableMeasure κ {ω : κ → ℝ | ∀ x : κ, ω x = 1 ∨ ω x = -1} = 1 := by
  let S : Set (κ → ℝ) := {ω | ∀ x : κ, ω x = 1 ∨ ω x = -1}
  have hS : MeasurableSet S := measurableSet_rademacher_sign κ
  have hcompl : rademacherTableMeasure κ Sᶜ = 0 :=
    ae_iff.mp (ae_rademacherTableMeasure_sign κ)
  rw [measure_compl hS (measure_ne_top _ _), measure_univ, tsub_eq_zero_iff_le] at hcompl
  exact le_antisymm (prob_le_one) hcompl

/-- Product-measure conditioning lower bound on `rademacherTableMeasure ι`. -/
theorem probReal_ge_mul_of_split {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    {A : Set ({i // p i} → ℝ)} (hA : MeasurableSet A)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hPA : α ≤ (rademacherTableMeasure {i // p i}).real A)
    (hslice : ∀ ω₁ ∈ A,
      β ≤ (rademacherTableMeasure {i // ¬ p i}).real
        {ω₂ | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p).symm (ω₁, ω₂) ∈ E}) :
    α * β ≤ (rademacherTableMeasure ι).real E := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let P₁ := rademacherTableMeasure {i // p i}
  let P₂ := rademacherTableMeasure {i // ¬ p i}
  have hmp := measurePreserving_split_rademacherTableMeasure p
  have hE_eq : rademacherTableMeasure ι E = (P₁.prod P₂) (e.symm ⁻¹' E) := by
    have hpre : e ⁻¹' (e.symm ⁻¹' E) = E := by
      ext ω
      simp
    calc
      rademacherTableMeasure ι E = rademacherTableMeasure ι (e ⁻¹' (e.symm ⁻¹' E)) := by rw [hpre]
      _ = (P₁.prod P₂) (e.symm ⁻¹' E) :=
        hmp.measure_preimage (e.symm.measurable hE).nullMeasurableSet
  have hprod : (P₁.prod P₂) (e.symm ⁻¹' E) =
      ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ∂P₁ :=
    Measure.prod_apply (e.symm.measurable hE)
  have hlint : ENNReal.ofReal (α * β) ≤ ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ∂P₁ := by
    have h1 : ∫⁻ ω₁ in A, ENNReal.ofReal β ∂P₁ ≤
        ∫⁻ ω₁ in A, P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ∂P₁ := by
      refine setLIntegral_mono' hA fun ω₁ hω₁ ↦ ?_
      have hs := hslice ω₁ hω₁
      rw [measureReal_def] at hs
      have hfin : P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ≠ ⊤ := measure_ne_top P₂ _
      calc
        ENNReal.ofReal β ≤ ENNReal.ofReal (P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E))).toReal :=
          ENNReal.ofReal_le_ofReal hs
        _ = P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) := ENNReal.ofReal_toReal hfin
    have h2 : ∫⁻ ω₁ in A, P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ∂P₁ ≤
        ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ∂P₁ :=
      setLIntegral_le_lintegral A _
    have h3 : ENNReal.ofReal (α * β) ≤ ∫⁻ ω₁ in A, ENNReal.ofReal β ∂P₁ := by
      rw [setLIntegral_const, ENNReal.ofReal_mul hα, mul_comm]
      have hPA' : ENNReal.ofReal α ≤ P₁ A := by
        rw [measureReal_def] at hPA
        calc
          ENNReal.ofReal α ≤ ENNReal.ofReal (P₁ A).toReal := ENNReal.ofReal_le_ofReal hPA
          _ = P₁ A := ENNReal.ofReal_toReal (measure_ne_top P₁ A)
      gcongr
    exact h3.trans (h1.trans h2)
  rw [measureReal_def, hE_eq, hprod]
  have hfin : (∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' (e.symm ⁻¹' E)) ∂P₁) ≠ ⊤ := by
    rw [← hprod]
    exact measure_ne_top (P₁.prod P₂) _
  have htoReal := ENNReal.toReal_mono hfin hlint
  rwa [ENNReal.toReal_ofReal (mul_nonneg hα hβ)] at htoReal

/-- Any integrable function negated by a measure-preserving transformation has zero integral. -/
theorem integral_eq_zero_of_measurePreserving_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : Ω → Ω} (hφ : MeasurePreserving φ P P)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hneg : ∀ ω, f (φ ω) = -f ω) :
    ∫ ω, f ω ∂P = 0 := by
  have hcomp : ∫ ω, f (φ ω) ∂P = ∫ ω, f ω ∂P := by
    have h1 := integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)
    rw [hφ.map_eq] at h1
    exact h1.symm
  have h2 : ∫ ω, f (φ ω) ∂P = -(∫ ω, f ω ∂P) := by
    simp_rw [hneg]
    exact integral_neg f
  linarith

/-- Symmetric fourth-moment Paley–Zygmund lower bound: if `Y` is symmetric (`Y ∘ φ = -Y` for a
measure-preserving map `φ`) with `0 < μ₂ = 𝔼[Y^2]` and `𝔼[Y^4] ≤ 9 μ₂^2`, then
`Pr(Y ≤ -√μ₂ / 2) ≥ 1 / 32`. -/
theorem paley_zygmund_symmetric_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → Ω} (hφ : MeasurePreserving φ P P)
    {Y : Ω → ℝ} (hY : Measurable Y) (hsym : ∀ ω, Y (φ ω) = -Y ω)
    (hint2 : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    (hint4 : Integrable (fun ω ↦ (Y ω) ^ 4) P)
    {μ₂ : ℝ} (hμ₂_pos : 0 < μ₂) (hμ₂ : ∫ ω, (Y ω) ^ 2 ∂P = μ₂)
    (h4 : ∫ ω, (Y ω) ^ 4 ∂P ≤ 9 * μ₂ ^ 2) :
    (1 / 32 : ℝ) ≤ P.real {ω | Real.sqrt μ₂ / 2 ≤ -Y ω} := by
  let E : Set Ω := {ω | μ₂ / 4 ≤ (Y ω) ^ 2}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hY.pow_const 2)
  have hint2E : Integrable (E.indicator fun ω ↦ (Y ω) ^ 2) P := hint2.indicator hE_meas
  have hint2Ec : Integrable (Eᶜ.indicator fun ω ↦ (Y ω) ^ 2) P := hint2.indicator hE_meas.compl
  have hsplit : μ₂ = ∫ ω, E.indicator (fun ω ↦ (Y ω) ^ 2) ω ∂P +
      ∫ ω, Eᶜ.indicator (fun ω ↦ (Y ω) ^ 2) ω ∂P := by
    rw [← hμ₂, ← integral_add hint2E hint2Ec]
    congr 1
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hEc_le : ∫ ω, Eᶜ.indicator (fun ω ↦ (Y ω) ^ 2) ω ∂P ≤ μ₂ / 4 := by
    calc
      ∫ ω, Eᶜ.indicator (fun ω ↦ (Y ω) ^ 2) ω ∂P
        ≤ ∫ _ω, (μ₂ / 4 : ℝ) ∂P := by
          refine integral_mono hint2Ec (integrable_const _) fun ω ↦ ?_
          by_cases hω : ω ∈ Eᶜ
          · rw [Set.indicator_of_mem hω]
            exact le_of_not_ge hω
          · rw [Set.indicator_of_notMem hω]
            positivity
      _ = μ₂ / 4 := by rw [integral_const, probReal_univ, one_smul]
  have hE_lb : (3 / 4 : ℝ) * μ₂ ≤ ∫ ω, E.indicator (fun ω ↦ (Y ω) ^ 2) ω ∂P := by linarith
  let a : ℝ := ∫ ω, (Y ω) ^ 4 ∂P
  let b : ℝ := ∫ ω, E.indicator (fun ω ↦ (Y ω) ^ 2) ω ∂P
  let c : ℝ := P.real E
  have h1E_int : Integrable (E.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have h1E_eq : ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = c := by
    rw [integral_indicator_one hE_meas]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    intro t
    have hint_t1 : Integrable (fun ω ↦ t ^ 2 * (Y ω) ^ 4) P := hint4.const_mul (t ^ 2)
    have hint_t2 : Integrable (fun ω ↦ 2 * t * E.indicator (fun ω ↦ (Y ω) ^ 2) ω) P :=
      hint2E.const_mul (2 * t)
    have hint_12 : Integrable (fun ω ↦ t ^ 2 * (Y ω) ^ 4 -
        2 * t * E.indicator (fun ω ↦ (Y ω) ^ 2) ω) P := hint_t1.sub hint_t2
    have hnonneg : 0 ≤ ∫ ω, (t * (Y ω) ^ 2 - E.indicator (1 : Ω → ℝ) ω) ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : ∀ ω, (t * (Y ω) ^ 2 - E.indicator (1 : Ω → ℝ) ω) ^ 2 =
        (t ^ 2 * (Y ω) ^ 4 - 2 * t * E.indicator (fun ω ↦ (Y ω) ^ 2) ω) +
          E.indicator (1 : Ω → ℝ) ω := by
      intro ω
      by_cases hω : ω ∈ E <;> simp [hω] <;> ring
    simp_rw [hexp] at hnonneg
    rw [integral_add hint_12 h1E_int, integral_sub hint_t1 hint_t2,
      integral_const_mul, integral_const_mul, h1E_eq] at hnonneg
    exact hnonneg
  have hcs : b ^ 2 ≤ a * c := by
    by_cases ha0 : a ≤ 0
    · have ha_nn : 0 ≤ a := integral_nonneg fun ω ↦ by positivity
      have ha_eq : a = 0 := le_antisymm ha0 ha_nn
      have hquad_t := fun t : ℝ ↦ hquad t
      simp only [ha_eq, mul_zero, zero_sub] at hquad_t
      have hb0 : b = 0 := by
        by_contra hbne
        have hbad := hquad_t ((c + 1) / (2 * b))
        have hcalc : -(2 * ((c + 1) / (2 * b)) * b) + c = -1 := by
          field_simp [hbne]
          ring
        linarith
      rw [hb0, ha_eq]
      norm_num
    · have ha_pos : 0 < a := lt_of_not_ge ha0
      have h := hquad (b / a)
      have hcalc : (b / a) ^ 2 * a - 2 * (b / a) * b + c = (a * c - b ^ 2) / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hcalc, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hPE_ge : (1 / 16 : ℝ) ≤ c := by
    have hb_sq : ((3 / 4 : ℝ) * μ₂) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_lb 2
    have hprod_le : a * c ≤ (9 * μ₂ ^ 2) * c :=
      mul_le_mul_of_nonneg_right h4 measureReal_nonneg
    have hcomb : (9 / 16 : ℝ) * μ₂ ^ 2 ≤ 9 * μ₂ ^ 2 * c := by nlinarith
    nlinarith [sq_pos_of_pos hμ₂_pos]
  let Epos : Set Ω := {ω | Real.sqrt μ₂ / 2 ≤ Y ω}
  let Eneg : Set Ω := {ω | Real.sqrt μ₂ / 2 ≤ -Y ω}
  have hEneg_meas : MeasurableSet Eneg := measurableSet_le measurable_const hY.neg
  have hsub : E ⊆ Epos ∪ Eneg := by
    intro ω hω
    change μ₂ / 4 ≤ (Y ω) ^ 2 at hω
    have habs : Real.sqrt μ₂ / 2 ≤ |Y ω| := by
      have hsq : (Real.sqrt μ₂ / 2) ^ 2 ≤ |Y ω| ^ 2 := by
        rw [div_pow, Real.sq_sqrt hμ₂_pos.le, sq_abs]
        linarith
      nlinarith [abs_nonneg (Y ω), Real.sqrt_nonneg μ₂]
    rcases le_total 0 (Y ω) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at habs
    · right; rwa [abs_of_nonpos h0] at habs
  have hsym_eq : P Epos = P Eneg := by
    have hpre : Epos = φ ⁻¹' Eneg := by ext ω; simp [Epos, Eneg, hsym]
    rw [hpre]
    exact hφ.measure_preimage hEneg_meas.nullMeasurableSet
  have hunion : P.real E ≤ 2 * P.real Eneg := by
    have h1 : P E ≤ P Epos + P Eneg := (measure_mono hsub).trans (measure_union_le Epos Eneg)
    rw [hsym_eq, ← two_mul] at h1
    have hfin : (2 : ℝ≥0∞) * P Eneg ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top P Eneg)
    have h2 := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_mul] at h2
    simpa [measureReal_def] using h2
  linarith

private lemma sum_pow_four_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 4 =
      ∑ q : ι × ι × ι × ι, f q.1 * f q.2.1 * f q.2.2.1 * f q.2.2.2 := by
  have hsq : (∑ i : ι, f i) ^ 2 = ∑ i : ι, ∑ j : ι, f i * f j := by
    rw [sq, Finset.sum_mul_sum]
  rw [show (∑ i : ι, f i) ^ 4 = ((∑ i : ι, f i) ^ 2) * ((∑ i : ι, f i) ^ 2) by ring, hsq]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Khintchine fourth-moment bound for any finite linear combination of mutually independent
Rademacher variables: `𝔼[(∑ i, a i * Z i)^4] ≤ 3 (∑ i, (a i)^2)^2`. -/
theorem khintchine_fourth_moment_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ}
    (hR : ∀ i, IsRademacher (Z i) P) (hI : iIndepFun Z P) (a : ι → ℝ) :
    ∫ ω, (∑ i : ι, a i * Z i ω) ^ 4 ∂P ≤ 3 * (∑ i : ι, (a i) ^ 2) ^ 2 := by
  classical
  have hexp : ∀ ω : Ω, (∑ i : ι, a i * Z i ω) ^ 4 =
      ∑ q : ι × ι × ι × ι, (a q.1 * a q.2.1 * a q.2.2.1 * a q.2.2.2) *
        (Z q.1 ω * Z q.2.1 ω * Z q.2.2.1 ω * Z q.2.2.2 ω) := by
    intro ω
    rw [sum_pow_four_eq]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hint : ∀ q : ι × ι × ι × ι,
      Integrable (fun ω ↦ (a q.1 * a q.2.1 * a q.2.2.1 * a q.2.2.2) *
        (Z q.1 ω * Z q.2.1 ω * Z q.2.2.1 ω * Z q.2.2.2 ω)) P := by
    intro q
    have hfun : (fun ω ↦ Z q.1 ω * Z q.2.1 ω * Z q.2.2.1 ω * Z q.2.2.2 ω) =
        fun ω ↦ ∏ k : Fin 4, Z (![q.1, q.2.1, q.2.2.1, q.2.2.2] k) ω := by
      funext ω; simp [Fin.prod_univ_four, mul_assoc]
    exact (hfun ▸ integrable_prod_rademacher hR _).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun q _ ↦ hint q]
  have hterm : ∀ q : ι × ι × ι × ι,
      ∫ ω, (a q.1 * a q.2.1 * a q.2.2.1 * a q.2.2.2) *
        (Z q.1 ω * Z q.2.1 ω * Z q.2.2.1 ω * Z q.2.2.2 ω) ∂P ≤
      (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then (a q.1) ^ 2 * (a q.2.2.1) ^ 2 else 0) +
      (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then (a q.1) ^ 2 * (a q.2.1) ^ 2 else 0) +
      (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then (a q.1) ^ 2 * (a q.2.1) ^ 2 else 0) := by
    intro ⟨i, j, k, l⟩
    rw [integral_const_mul]
    have hint_le1 : ∫ ω, Z i ω * Z j ω * Z k ω * Z l ω ∂P ≤ 1 := by
      have h1 : ∀ᵐ ω ∂P, Z i ω * Z j ω * Z k ω * Z l ω ≤ 1 := by
        filter_upwards [(hR i).ae_eq_one_or_neg_one, (hR j).ae_eq_one_or_neg_one,
          (hR k).ae_eq_one_or_neg_one, (hR l).ae_eq_one_or_neg_one] with ω hi hj hk hl
        rcases hi with hi | hi <;> rcases hj with hj | hj <;>
          rcases hk with hk | hk <;> rcases hl with hl | hl <;>
          simp [hi, hj, hk, hl]
      have hint4' : Integrable (fun ω ↦ Z i ω * Z j ω * Z k ω * Z l ω) P := by
        have hfun : (fun ω ↦ Z i ω * Z j ω * Z k ω * Z l ω) =
            fun ω ↦ ∏ m : Fin 4, Z (![i, j, k, l] m) ω := by
          funext ω; simp [Fin.prod_univ_four, mul_assoc]
        exact hfun ▸ integrable_prod_rademacher hR _
      calc
        ∫ ω, Z i ω * Z j ω * Z k ω * Z l ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_ae hint4' (integrable_const 1) h1
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    by_cases h1 : i = j ∧ k = l
    · rcases h1 with ⟨rfl, rfl⟩
      have hprod : a i * a i * a k * a k = (a i) ^ 2 * (a k) ^ 2 := by ring
      rw [hprod]
      have hle : (a i) ^ 2 * (a k) ^ 2 * ∫ ω, Z i ω * Z i ω * Z k ω * Z k ω ∂P ≤
          (a i) ^ 2 * (a k) ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hint_le1 (by positivity)
      simp only [and_self, ↓reduceIte]
      have hnn2 : 0 ≤ (if i = k then (a i) ^ 2 * (a i) ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
    · by_cases h2 : i = k ∧ j = l
      · rcases h2 with ⟨rfl, rfl⟩
        have hprod : a i * a j * a i * a j = (a i) ^ 2 * (a j) ^ 2 := by ring
        rw [hprod]
        have hle : (a i) ^ 2 * (a j) ^ 2 * ∫ ω, Z i ω * Z j ω * Z i ω * Z j ω ∂P ≤
            (a i) ^ 2 * (a j) ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hint_le1 (by positivity)
        simp only [and_self, ↓reduceIte]
        have hnn1 : 0 ≤ (if i = j then (a i) ^ 2 * (a i) ^ 2 else 0) := by
          split_ifs <;> positivity
        have hnn3 : 0 ≤ (if i = j ∧ j = i then (a i) ^ 2 * (a j) ^ 2 else 0) := by
          split_ifs <;> positivity
        linarith
      · by_cases h3 : i = l ∧ j = k
        · rcases h3 with ⟨rfl, rfl⟩
          have hprod : a i * a j * a j * a i = (a i) ^ 2 * (a j) ^ 2 := by ring
          rw [hprod]
          have hle : (a i) ^ 2 * (a j) ^ 2 * ∫ ω, Z i ω * Z j ω * Z j ω * Z i ω ∂P ≤
              (a i) ^ 2 * (a j) ^ 2 := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hint_le1 (by positivity)
          simp only [and_self, ↓reduceIte]
          have hnn1 : 0 ≤ (if i = j ∧ j = i then (a i) ^ 2 * (a j) ^ 2 else 0) := by
            split_ifs; positivity
          have hnn2 : 0 ≤ (if i = j ∧ j = i then (a i) ^ 2 * (a j) ^ 2 else 0) := by
            split_ifs; positivity
          linarith
        · have hzero : ∫ ω, Z i ω * Z j ω * Z k ω * Z l ω ∂P = 0 := by
            by_cases hij : i = j
            · subst hij
              have hkl : k ≠ l := fun h ↦ h1 ⟨rfl, h⟩
              by_cases hik : i = k
              · subst hik
                have hreord : (fun ω ↦ Z i ω * Z i ω * Z i ω * Z l ω) =
                    fun ω ↦ Z l ω * Z i ω * Z i ω * Z i ω := by funext ω; ring
                rw [hreord]
                exact integral_mul4_rademacher_eq_zero_of_unique hR hI hkl.symm hkl.symm hkl.symm
              · have hreord : (fun ω ↦ Z i ω * Z i ω * Z k ω * Z l ω) =
                    fun ω ↦ Z k ω * Z i ω * Z i ω * Z l ω := by funext ω; ring
                rw [hreord]
                exact integral_mul4_rademacher_eq_zero_of_unique hR hI (Ne.symm hik)
                  (Ne.symm hik) hkl
            · by_cases hik : i = k
              · subst hik
                have hjl : j ≠ l := fun h ↦ h2 ⟨rfl, h⟩
                have hreord : (fun ω ↦ Z i ω * Z j ω * Z i ω * Z l ω) =
                    fun ω ↦ Z j ω * Z i ω * Z i ω * Z l ω := by funext ω; ring
                rw [hreord]
                exact integral_mul4_rademacher_eq_zero_of_unique hR hI (Ne.symm hij)
                  (Ne.symm hij) hjl
              · by_cases hil : i = l
                · subst hil
                  have hjk : j ≠ k := fun h ↦ h3 ⟨rfl, h⟩
                  have hreord : (fun ω ↦ Z i ω * Z j ω * Z k ω * Z i ω) =
                      fun ω ↦ Z j ω * Z i ω * Z k ω * Z i ω := by funext ω; ring
                  rw [hreord]
                  exact integral_mul4_rademacher_eq_zero_of_unique hR hI (Ne.symm hij)
                    hjk (Ne.symm hij)
                · exact integral_mul4_rademacher_eq_zero_of_unique hR hI hij hik hil
          rw [hzero, mul_zero]
          simp [h1, h2, h3]
  have hsum1 : ∑ q : ι × ι × ι × ι,
      (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then (a q.1) ^ 2 * (a q.2.2.1) ^ 2 else 0) =
      (∑ i : ι, (a i) ^ 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [true_and]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum2 : ∑ q : ι × ι × ι × ι,
      (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then (a q.1) ^ 2 * (a q.2.1) ^ 2 else 0) =
      (∑ i : ι, (a i) ^ 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [true_and]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum3 : ∑ q : ι × ι × ι × ι,
      (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then (a q.1) ^ 2 * (a q.2.1) ^ 2 else 0) =
      (∑ i : ι, (a i) ^ 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [and_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc
    ∑ q : ι × ι × ι × ι, ∫ ω, (a q.1 * a q.2.1 * a q.2.2.1 * a q.2.2.2) *
        (Z q.1 ω * Z q.2.1 ω * Z q.2.2.1 ω * Z q.2.2.2 ω) ∂P
      ≤ ∑ q : ι × ι × ι × ι,
          ((if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then (a q.1) ^ 2 * (a q.2.2.1) ^ 2 else 0) +
           (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then (a q.1) ^ 2 * (a q.2.1) ^ 2 else 0) +
           (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then (a q.1) ^ 2 * (a q.2.1) ^ 2 else 0)) :=
        Finset.sum_le_sum fun q _ ↦ hterm q
    _ = 3 * (∑ i : ι, (a i) ^ 2) ^ 2 := by
        simp only [Finset.sum_add_distrib, hsum1, hsum2, hsum3]
        ring

end ProbabilityTools

/-! ### Bilinear Interference Moments and Base Alignment Event -/

section InterferenceMoments

/-- Single-item interference bilinear form `⟨k * v, g⟩ = ∑ j, (k * v)[j] * g[j]`. -/
def interfTerm {d : ℕ} (g k v : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, circConv k v j * g j

/-- Exact rewrite of the literal-correlation score difference `S_{y₀} - S_{y₁}` for one binding
term as `interfTerm g k v` with `g[j] = ∑ t, (v₀[t] - v₁[t]) * k₀[t + j]`. -/
theorem score_circConv_sub_eq_interfTerm {d : ℕ} (k v k0 v0 v1 : Fin d → ℝ) :
    score (circConv k v) k0 v0 - score (circConv k v) k0 v1 =
      interfTerm (fun j ↦ ∑ t : Fin d, (v0 t - v1 t) * k0 (t + j)) k v := by
  simp only [score_apply, vecInner_apply, circCorr_apply, interfTerm]
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ t : Fin d,
      (∑ j : Fin d, circConv k v j * k0 (t + j)) * v0 t -
        (∑ j : Fin d, circConv k v j * k0 (t + j)) * v1 t =
      ∑ j : Fin d, circConv k v j * ((v0 t - v1 t) * k0 (t + j)) := by
    intro t
    rw [← mul_sub, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact rewrite of Plate's reversed-correlation score difference `S_{y₀}^rev - S_{y₁}^rev` for
one binding term as `interfTerm g_rev k v` with `g_rev[u] = ∑ t, (v₀[t] - v₁[t]) * k₀[u - t]`. -/
theorem scoreRev_circConv_sub_eq_interfTerm {d : ℕ} [NeZero d] (k v k0 v0 v1 : Fin d → ℝ) :
    scoreRev (circConv k v) k0 v0 - scoreRev (circConv k v) k0 v1 =
      interfTerm (fun u ↦ ∑ t : Fin d, (v0 t - v1 t) * k0 (u - t)) k v := by
  simp only [scoreRev_apply, vecInner_apply, circCorrRev_apply, interfTerm]
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ t : Fin d,
      (∑ j : Fin d, circConv k v (t + j) * k0 j) * v0 t -
        (∑ j : Fin d, circConv k v (t + j) * k0 j) * v1 t =
      ∑ u : Fin d, circConv k v u * ((v0 t - v1 t) * k0 (u - t)) := by
    intro t
    rw [← mul_sub, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun j ↦ ?_
    change circConv k v (t + j) * k0 j * (v0 t - v1 t) =
      circConv k v (t + j) * ((v0 t - v1 t) * k0 (t + j - t))
    rw [add_sub_cancel_left]
    ring
  simp_rw [h1, Finset.mul_sum]
  exact Finset.sum_comm

private lemma measurable_interfTerm {ι : Type*} {d : ℕ} (g : Fin d → ℝ)
    (kIdx vIdx : Fin d → ι) :
    Measurable (fun ω : ι → ℝ ↦
      interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) := by
  simp only [interfTerm, circConv_apply, Finset.sum_mul]
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
  exact (((measurable_pi_apply (kIdx r)).mul (measurable_pi_apply (vIdx (j - r)))).mul
    measurable_const)

private lemma integrable_pow_interfTerm {ι : Type*} [Fintype ι] {d : ℕ} (g : Fin d → ℝ)
    (kIdx vIdx : Fin d → ι) (p : ℕ) :
    Integrable (fun ω : ι → ℝ ↦
      (interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) ^ p)
      (rademacherTableMeasure ι) := by
  let B : ℝ := (d : ℝ) * ∑ j : Fin d, |g j|
  refine Integrable.mono' (integrable_const (B ^ p))
    ((measurable_interfTerm g kIdx vIdx).pow_const p).aestronglyMeasurable ?_
  filter_upwards [ae_rademacherTableMeasure_sign ι] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
  simp only [interfTerm, circConv_apply]
  calc
    |∑ j : Fin d, (∑ r : Fin d, ω (kIdx r) * ω (vIdx (j - r))) * g j|
      ≤ ∑ j : Fin d, |(∑ r : Fin d, ω (kIdx r) * ω (vIdx (j - r))) * g j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |∑ r : Fin d, ω (kIdx r) * ω (vIdx (j - r))| * |g j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin d, (d : ℝ) * |g j| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc
          |∑ r : Fin d, ω (kIdx r) * ω (vIdx (j - r))|
            ≤ ∑ r : Fin d, |ω (kIdx r) * ω (vIdx (j - r))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _r : Fin d, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rcases hω (kIdx r) with h1 | h1 <;> rcases hω (vIdx (j - r)) with h2 | h2 <;>
                simp [h1, h2]
          _ = (d : ℝ) := by simp
    _ = B := by rw [← Finset.mul_sum]

/-- Exact second moment of `interfTerm g` for disjoint injective Rademacher key and value vectors:
`𝔼[(⟨k * v, g⟩)^2] = d * ∑ j, (g j)^2`. -/
theorem interfTerm_second_moment {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] (g : Fin d → ℝ)
    {kIdx vIdx : Fin d → ι}
    (hk_inj : Function.Injective kIdx) (hv_inj : Function.Injective vIdx)
    (hdisj : ∀ r s : Fin d, kIdx r ≠ vIdx s) :
    ∫ ω : ι → ℝ, (interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) ^ 2
      ∂rademacherTableMeasure ι = (d : ℝ) * ∑ j : Fin d, (g j) ^ 2 := by
  classical
  let P := rademacherTableMeasure ι
  have hR : ∀ x : ι, IsRademacher (fun ω : ι → ℝ ↦ ω x) P :=
    isRademacher_eval_rademacherTableMeasure
  have hI : iIndepFun (fun x (ω : ι → ℝ) ↦ ω x) P := iIndepFun_eval_rademacherTableMeasure ι
  have hexp : ∀ ω : ι → ℝ,
      (interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) ^ 2 =
      ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        (g p.1 * g q.1) *
          (ω (kIdx p.2) * ω (kIdx q.2) * ω (vIdx (p.1 - p.2)) * ω (vIdx (q.1 - q.2))) := by
    intro ω
    have hlin : interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r)) =
        ∑ p : Fin d × Fin d, g p.1 * (ω (kIdx p.2) * ω (vIdx (p.1 - p.2))) := by
      simp only [interfTerm, circConv_apply, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hlin, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hint : ∀ p q : Fin d × Fin d,
      Integrable (fun ω : ι → ℝ ↦ (g p.1 * g q.1) *
        (ω (kIdx p.2) * ω (kIdx q.2) * ω (vIdx (p.1 - p.2)) * ω (vIdx (q.1 - q.2)))) P := by
    intro p q
    have hfun : (fun ω : ι → ℝ ↦
        ω (kIdx p.2) * ω (kIdx q.2) * ω (vIdx (p.1 - p.2)) * ω (vIdx (q.1 - q.2))) =
        fun ω ↦ ∏ m : Fin 4,
          (![kIdx p.2, kIdx q.2, vIdx (p.1 - p.2), vIdx (q.1 - q.2)] m |> ω) := by
      funext ω; simp [Fin.prod_univ_four, mul_assoc]
    exact (hfun ▸ integrable_prod_rademacher hR _).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  rw [Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hint p q]
  have hterm : ∀ p q : Fin d × Fin d,
      ∫ ω : ι → ℝ, (g p.1 * g q.1) *
        (ω (kIdx p.2) * ω (kIdx q.2) * ω (vIdx (p.1 - p.2)) * ω (vIdx (q.1 - q.2))) ∂P =
      if p = q then (g p.1) ^ 2 else 0 := by
    intro p q
    rw [integral_const_mul]
    have h4 := integral_mul4_rademacher_disjoint hR hI
      (a := kIdx p.2) (b := kIdx q.2) (c := vIdx (p.1 - p.2)) (e := vIdx (q.1 - q.2))
      (hdisj _ _) (hdisj _ _) (hdisj _ _) (hdisj _ _)
    rw [h4]
    have hiff : (kIdx p.2 = kIdx q.2 ∧ vIdx (p.1 - p.2) = vIdx (q.1 - q.2)) ↔ p = q := by
      constructor
      · rintro ⟨hk, hv⟩
        have hr : p.2 = q.2 := hk_inj hk
        have hsub : p.1 - p.2 = q.1 - q.2 := hv_inj hv
        rw [hr] at hsub
        have hj : p.1 = q.1 := sub_left_inj.mp hsub
        exact Prod.ext hj hr
      · rintro rfl
        exact ⟨rfl, rfl⟩
    by_cases hpq : p = q
    · subst hpq; simp [sq]
    · have hnot : ¬ (kIdx p.2 = kIdx q.2 ∧ vIdx (p.1 - p.2) = vIdx (q.1 - q.2)) :=
        fun h ↦ hpq (hiff.mp h)
      simp [hpq, hnot]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Fourth-moment bound for `interfTerm g`:
`𝔼[(⟨k * v, g⟩)^4] ≤ 9 * (d * ∑ j, (g j)^2)^2`. -/
theorem interfTerm_fourth_moment_le {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] (g : Fin d → ℝ)
    {kIdx vIdx : Fin d → ι}
    (hk_inj : Function.Injective kIdx) (hv_inj : Function.Injective vIdx)
    (hdisj : ∀ r s : Fin d, kIdx r ≠ vIdx s) :
    ∫ ω : ι → ℝ, (interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) ^ 4
      ∂rademacherTableMeasure ι ≤ 9 * ((d : ℝ) * ∑ j : Fin d, (g j) ^ 2) ^ 2 := by
  classical
  let pk : ι → Prop := fun x ↦ ∃ r : Fin d, x = kIdx r
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) pk
  let P₁ := rademacherTableMeasure {x // pk x}
  let P₂ := rademacherTableMeasure {x // ¬ pk x}
  have hmp := measurePreserving_split_rademacherTableMeasure pk
  let kSub : Fin d → {x // pk x} := fun r ↦ ⟨kIdx r, ⟨r, rfl⟩⟩
  let vSub : Fin d → {x // ¬ pk x} := fun s ↦ ⟨vIdx s, fun ⟨r, hr⟩ ↦ hdisj r s hr.symm⟩
  let cVec : ({x // ¬ pk x} → ℝ) → Fin d → ℝ := fun ω₂ r ↦
    ∑ j : Fin d, g j * ω₂ (vSub (j - r))
  have hrewrite : ∀ ω : ι → ℝ,
      interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r)) =
      ∑ r : Fin d, cVec (e ω).2 r * (e ω).1 (kSub r) := by
    intro ω
    simp only [interfTerm, circConv_apply, cVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ω (kIdx r) * ω (vIdx (j - r)) * g j = g j * ω (vIdx (j - r)) * ω (kIdx r)
    ring
  have hint_prod : Integrable (fun z : ({x // pk x} → ℝ) × ({x // ¬ pk x} → ℝ) ↦
      (∑ r : Fin d, cVec z.2 r * z.1 (kSub r)) ^ 4) (P₁.prod P₂) := by
    have hcomp := (integrable_map_measure (μ := rademacherTableMeasure ι) (f := e)
      (g := fun z : ({x // pk x} → ℝ) × ({x // ¬ pk x} → ℝ) ↦
        (∑ r : Fin d, cVec z.2 r * z.1 (kSub r)) ^ 4)
      (by
        refine (Finset.measurable_sum _ fun r _ ↦ ?_).pow_const 4 |>.aestronglyMeasurable
        have hc_m : Measurable (fun z : ({x // pk x} → ℝ) × ({x // ¬ pk x} → ℝ) ↦ cVec z.2 r) :=
          Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul ((measurable_pi_apply (vSub (j - r))).comp measurable_snd)
        exact hc_m.mul ((measurable_pi_apply (kSub r)).comp measurable_fst))
      hmp.measurable.aemeasurable).mpr (by
        have heq : (fun ω : ι → ℝ ↦ (∑ r : Fin d, cVec (e ω).2 r * (e ω).1 (kSub r)) ^ 4) =
            fun ω ↦ (interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) ^ 4 := by
          funext ω; rw [hrewrite]
        simpa only [Function.comp_def, heq] using integrable_pow_interfTerm g kIdx vIdx 4)
    rwa [hmp.map_eq] at hcomp
  have hpush : ∫ ω : ι → ℝ, (interfTerm g (fun r ↦ ω (kIdx r)) (fun r ↦ ω (vIdx r))) ^ 4
      ∂rademacherTableMeasure ι =
      ∫ ω₂, (∫ ω₁, (∑ r : Fin d, cVec ω₂ r * ω₁ (kSub r)) ^ 4 ∂P₁) ∂P₂ := by
    simp_rw [hrewrite]
    have h1 := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hint_prod.aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    rw [← h1, integral_prod_symm _ hint_prod]
  rw [hpush]
  have hinner : ∀ ω₂ : {x // ¬ pk x} → ℝ,
      ∫ ω₁, (∑ r : Fin d, cVec ω₂ r * ω₁ (kSub r)) ^ 4 ∂P₁ ≤
      3 * (d : ℝ) * ∑ r : Fin d, (cVec ω₂ r) ^ 4 := by
    intro ω₂
    have hkSub_inj : Function.Injective kSub := fun r s h ↦ hk_inj (congrArg Subtype.val h)
    have hkh := khintchine_fourth_moment_le (P := P₁)
      (Z := fun r ω₁ ↦ ω₁ (kSub r))
      (fun r ↦ isRademacher_eval_rademacherTableMeasure (kSub r))
      ((iIndepFun_eval_rademacherTableMeasure {x // pk x}).precomp hkSub_inj)
      (cVec ω₂)
    have hcs : (∑ r : Fin d, (cVec ω₂ r) ^ 2) ^ 2 ≤ (d : ℝ) * ∑ r : Fin d, (cVec ω₂ r) ^ 4 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun r ↦ (cVec ω₂ r) ^ 2)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have hpow : ∀ r : Fin d, ((cVec ω₂ r) ^ 2) ^ 2 = (cVec ω₂ r) ^ 4 := fun r ↦ by ring
      simpa only [hpow] using h
    nlinarith
  have hc4_int : ∀ r : Fin d, Integrable (fun ω₂ ↦ (cVec ω₂ r) ^ 4) P₂ := by
    intro r
    let M : ℝ := ∑ j : Fin d, |g j|
    refine Integrable.mono' (integrable_const (M ^ 4))
      ((Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (measurable_pi_apply (vSub (j - r)))).pow_const
          4).aestronglyMeasurable ?_
    filter_upwards [ae_rademacherTableMeasure_sign {x // ¬ pk x}] with ω₂ hω₂
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    calc
      |∑ j : Fin d, g j * ω₂ (vSub (j - r))|
        ≤ ∑ j : Fin d, |g j * ω₂ (vSub (j - r))| := Finset.abs_sum_le_sum_abs _ _
      _ = M := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul]
          rcases hω₂ (vSub (j - r)) with h1 | h1 <;> simp [h1]
  have houter_le : ∫ ω₂, (∫ ω₁, (∑ r : Fin d, cVec ω₂ r * ω₁ (kSub r)) ^ 4 ∂P₁) ∂P₂ ≤
      ∫ ω₂, 3 * (d : ℝ) * ∑ r : Fin d, (cVec ω₂ r) ^ 4 ∂P₂ :=
    integral_mono hint_prod.integral_prod_right
      ((integrable_finsetSum _ fun r _ ↦ hc4_int r).const_mul (3 * (d : ℝ))) hinner
  have hkh_v : ∀ r : Fin d,
      ∫ ω₂, (cVec ω₂ r) ^ 4 ∂P₂ ≤ 3 * (∑ j : Fin d, (g j) ^ 2) ^ 2 := by
    intro r
    have hvSub_inj : Function.Injective (fun j : Fin d ↦ vSub (j - r)) := fun j₁ j₂ h ↦ by
      have h1 : j₁ - r = j₂ - r := hv_inj (congrArg Subtype.val h)
      exact sub_left_inj.mp h1
    exact khintchine_fourth_moment_le (P := P₂)
      (Z := fun j ω₂ ↦ ω₂ (vSub (j - r)))
      (fun j ↦ isRademacher_eval_rademacherTableMeasure (vSub (j - r)))
      ((iIndepFun_eval_rademacherTableMeasure {x // ¬ pk x}).precomp hvSub_inj)
      g
  calc
    ∫ ω₂, (∫ ω₁, (∑ r : Fin d, cVec ω₂ r * ω₁ (kSub r)) ^ 4 ∂P₁) ∂P₂
      ≤ ∫ ω₂, 3 * (d : ℝ) * ∑ r : Fin d, (cVec ω₂ r) ^ 4 ∂P₂ := houter_le
    _ = 3 * (d : ℝ) * ∑ r : Fin d, ∫ ω₂, (cVec ω₂ r) ^ 4 ∂P₂ := by
        rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hc4_int r]
    _ ≤ 3 * (d : ℝ) * ∑ _r : Fin d, (3 * (∑ j : Fin d, (g j) ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hkh_v r) (by positivity)
    _ = 9 * ((d : ℝ) * ∑ j : Fin d, (g j) ^ 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- For `m` mutually disjoint Rademacher binding pairs `(k_i, v_i)` inside an arbitrary finite
Rademacher table `ι`, the interference sum `B = ∑ i, ⟨k_i * v_i, g⟩` has lower tail
`Pr(B ≤ -(1 / 2) √(m * d * ‖g‖₂^2)) ≥ 1 / 32` whenever `m > 0`, `d > 0`, and `‖g‖₂^2 > 0`. -/
theorem interfSum_lower_tail_ge {ι : Type*} [Fintype ι] {m d : ℕ}
    (hm : 0 < m) [NeZero d] (g : Fin d → ℝ) (hg : 0 < ∑ j : Fin d, (g j) ^ 2)
    {kIdx vIdx : Fin m → Fin d → ι}
    (hk_inj : ∀ i₁ i₂ r₁ r₂, kIdx i₁ r₁ = kIdx i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂)
    (hv_inj : ∀ i₁ i₂ r₁ r₂, vIdx i₁ r₁ = vIdx i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂)
    (hdisj : ∀ i₁ i₂ r₁ r₂, kIdx i₁ r₁ ≠ vIdx i₂ r₂) :
    (1 / 32 : ℝ) ≤ (rademacherTableMeasure ι).real
      {ω | Real.sqrt ((m : ℝ) * (d : ℝ) * ∑ j : Fin d, (g j) ^ 2) / 2 ≤
        -(∑ i : Fin m, interfTerm g (fun r ↦ ω (kIdx i r)) (fun r ↦ ω (vIdx i r)))} := by
  classical
  let P := rademacherTableMeasure ι
  let B : Fin m → (ι → ℝ) → ℝ := fun i ω ↦
    interfTerm g (fun r ↦ ω (kIdx i r)) (fun r ↦ ω (vIdx i r))
  let S : (ι → ℝ) → ℝ := fun ω ↦ ∑ i : Fin m, B i ω
  let V : ℝ := (d : ℝ) * ∑ j : Fin d, (g j) ^ 2
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hV_pos : 0 < V := mul_pos (Nat.cast_pos.mpr hd) hg
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB_meas : ∀ i : Fin m, Measurable (B i) := fun i ↦
    measurable_interfTerm g (kIdx i) (vIdx i)
  have hB_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P, ∀ i : Fin m, |B i ω| ≤ M := by
    refine ⟨(d : ℝ) * ∑ j : Fin d, |g j|, by positivity, ?_⟩
    filter_upwards [ae_rademacherTableMeasure_sign ι] with ω hω i
    simp only [B, interfTerm, circConv_apply]
    calc
      |∑ j : Fin d, (∑ r : Fin d, ω (kIdx i r) * ω (vIdx i (j - r))) * g j|
        ≤ ∑ j : Fin d, |(∑ r : Fin d, ω (kIdx i r) * ω (vIdx i (j - r))) * g j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |∑ r : Fin d, ω (kIdx i r) * ω (vIdx i (j - r))| * |g j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin d, (d : ℝ) * |g j| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc
            |∑ r : Fin d, ω (kIdx i r) * ω (vIdx i (j - r))|
              ≤ ∑ r : Fin d, |ω (kIdx i r) * ω (vIdx i (j - r))| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _r : Fin d, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rcases hω (kIdx i r) with h1 | h1 <;> rcases hω (vIdx i (j - r)) with h2 | h2 <;>
                  simp [h1, h2]
            _ = (d : ℝ) := by simp
      _ = (d : ℝ) * ∑ j : Fin d, |g j| := by rw [← Finset.mul_sum]
  obtain ⟨M, hM_nn, hB_ae⟩ := hB_bound
  have hprod2_int : ∀ i j : Fin m, Integrable (fun ω ↦ B i ω * B j ω) P := fun i j ↦ by
    refine Integrable.mono' (integrable_const (M ^ 2))
      ((hB_meas i).mul (hB_meas j)).aestronglyMeasurable ?_
    filter_upwards [hB_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hω i) (hω j) (abs_nonneg _) hM_nn
  have hprod4_int : ∀ i j k l : Fin m,
      Integrable (fun ω ↦ B i ω * B j ω * B k ω * B l ω) P := fun i j k l ↦ by
    refine Integrable.mono' (integrable_const (M ^ 4))
      ((((hB_meas i).mul (hB_meas j)).mul (hB_meas k)).mul (hB_meas l)).aestronglyMeasurable ?_
    filter_upwards [hB_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul (hω i) (hω j) (abs_nonneg _) hM_nn
    have h2 := mul_le_mul (hω k) (hω l) (abs_nonneg _) hM_nn
    have h3 := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hM_nn hM_nn)
    calc
      |B i ω| * |B j ω| * |B k ω| * |B l ω| = (|B i ω| * |B j ω|) * (|B k ω| * |B l ω|) := by ring
      _ ≤ (M * M) * (M * M) := h3
      _ = M ^ 4 := by ring
  have hflip_B : ∀ i : Fin m,
      let q : ι → Prop := fun x ↦ ∃ r : Fin d, x = kIdx i r
      let φ : (ι → ℝ) → (ι → ℝ) := fun ω x ↦ if q x then -ω x else ω x
      MeasurePreserving φ P P ∧ (∀ ω, B i (φ ω) = -B i ω) ∧
        (∀ j : Fin m, j ≠ i → ∀ ω, B j (φ ω) = B j ω) := by
    intro i
    refine ⟨measurePreserving_flip_rademacherTableMeasure _, ?_, ?_⟩
    · intro ω
      simp only [B, interfTerm, circConv_apply, Finset.sum_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hk_in : ∃ r' : Fin d, kIdx i r = kIdx i r' := ⟨r, rfl⟩
      have hv_out : ¬ ∃ r' : Fin d, vIdx i (j - r) = kIdx i r' :=
        fun ⟨r', hr'⟩ ↦ hdisj i i r' (j - r) hr'.symm
      simp only [hk_in, hv_out, ↓reduceIte]
      ring
    · intro j hji ω
      simp only [B, interfTerm, circConv_apply]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (· * g t) (Finset.sum_congr rfl fun r _ ↦ ?_)
      have hk_out : ¬ ∃ r' : Fin d, kIdx j r = kIdx i r' :=
        fun ⟨r', hr'⟩ ↦ hji (hk_inj j i r r' hr').1
      have hv_out : ¬ ∃ r' : Fin d, vIdx j (t - r) = kIdx i r' :=
        fun ⟨r', hr'⟩ ↦ hdisj i j r' (t - r) hr'.symm
      simp only [hk_out, hv_out, ↓reduceIte]
  have hcross2 : ∀ i j : Fin m, i ≠ j → ∫ ω, B i ω * B j ω ∂P = 0 := by
    intro i j hij
    obtain ⟨hmp, hneg, hfix⟩ := hflip_B i
    refine integral_eq_zero_of_measurePreserving_neg hmp
      ((hB_meas i).mul (hB_meas j)).aestronglyMeasurable fun ω ↦ ?_
    rw [hneg ω, hfix j hij.symm ω]
    ring
  have hmom2_i : ∀ i : Fin m, ∫ ω, (B i ω) ^ 2 ∂P = V := fun i ↦
    interfTerm_second_moment g
      (fun r₁ r₂ h ↦ (hk_inj i i r₁ r₂ h).2)
      (fun r₁ r₂ h ↦ (hv_inj i i r₁ r₂ h).2)
      (fun r₁ r₂ ↦ hdisj i i r₁ r₂)
  have hmom4_i : ∀ i : Fin m, ∫ ω, (B i ω) ^ 4 ∂P ≤ 9 * V ^ 2 := fun i ↦
    interfTerm_fourth_moment_le g
      (fun r₁ r₂ h ↦ (hk_inj i i r₁ r₂ h).2)
      (fun r₁ r₂ h ↦ (hv_inj i i r₁ r₂ h).2)
      (fun r₁ r₂ ↦ hdisj i i r₁ r₂)
  have hpair_sq : ∀ i j : Fin m, i ≠ j → ∫ ω, (B i ω) ^ 2 * (B j ω) ^ 2 ∂P = V ^ 2 := by
    intro i j hij
    let pi : ι → Prop := fun x ↦ (∃ r : Fin d, x = kIdx i r) ∨ (∃ r : Fin d, x = vIdx i r)
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) pi
    let P₁ := rademacherTableMeasure {x // pi x}
    let P₂ := rademacherTableMeasure {x // ¬ pi x}
    have hmp := measurePreserving_split_rademacherTableMeasure pi
    let kiSub : Fin d → {x // pi x} := fun r ↦ ⟨kIdx i r, Or.inl ⟨r, rfl⟩⟩
    let viSub : Fin d → {x // pi x} := fun r ↦ ⟨vIdx i r, Or.inr ⟨r, rfl⟩⟩
    let kjSub : Fin d → {x // ¬ pi x} := fun r ↦ ⟨kIdx j r, by
      rintro (⟨r', hr'⟩ | ⟨r', hr'⟩)
      · exact hij (hk_inj j i r r' hr').1.symm
      · exact hdisj j i r r' hr'⟩
    let vjSub : Fin d → {x // ¬ pi x} := fun r ↦ ⟨vIdx j r, by
      rintro (⟨r', hr'⟩ | ⟨r', hr'⟩)
      · exact hdisj i j r' r hr'.symm
      · exact hij (hv_inj j i r r' hr').1.symm⟩
    let f₁ : ({x // pi x} → ℝ) → ℝ := fun ω₁ ↦
      (interfTerm g (fun r ↦ ω₁ (kiSub r)) (fun r ↦ ω₁ (viSub r))) ^ 2
    let f₂ : ({x // ¬ pi x} → ℝ) → ℝ := fun ω₂ ↦
      (interfTerm g (fun r ↦ ω₂ (kjSub r)) (fun r ↦ ω₂ (vjSub r))) ^ 2
    have hcomp : ∀ ω : ι → ℝ, (B i ω) ^ 2 * (B j ω) ^ 2 = f₁ (e ω).1 * f₂ (e ω).2 := fun _ ↦ rfl
    simp_rw [hcomp]
    have hm12 : AEStronglyMeasurable (fun z : ({x // pi x} → ℝ) × ({x // ¬ pi x} → ℝ) ↦
        f₁ z.1 * f₂ z.2) (P₁.prod P₂) :=
      (((measurable_interfTerm g kiSub viSub).pow_const 2).comp measurable_fst |>.mul
        (((measurable_interfTerm g kjSub vjSub).pow_const 2).comp
          measurable_snd)).aestronglyMeasurable
    have h1 := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hm12)
    rw [hmp.map_eq] at h1
    rw [← h1, integral_prod_mul]
    have hf1 : ∫ ω₁, f₁ ω₁ ∂P₁ = V :=
      interfTerm_second_moment g
        (fun r₁ r₂ h ↦ (hk_inj i i r₁ r₂ (congrArg Subtype.val h)).2)
        (fun r₁ r₂ h ↦ (hv_inj i i r₁ r₂ (congrArg Subtype.val h)).2)
        (fun r₁ r₂ h ↦ hdisj i i r₁ r₂ (congrArg Subtype.val h))
    have hf2 : ∫ ω₂, f₂ ω₂ ∂P₂ = V :=
      interfTerm_second_moment g
        (fun r₁ r₂ h ↦ (hk_inj j j r₁ r₂ (congrArg Subtype.val h)).2)
        (fun r₁ r₂ h ↦ (hv_inj j j r₁ r₂ (congrArg Subtype.val h)).2)
        (fun r₁ r₂ h ↦ hdisj j j r₁ r₂ (congrArg Subtype.val h))
    rw [hf1, hf2, sq]
  have hS2_eq : ∫ ω, (S ω) ^ 2 ∂P = (m : ℝ) * V := by
    have hsq : ∀ ω, (S ω) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, B i ω * B j ω := fun ω ↦ by
      simp only [S, sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod2_int i j]
    rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hprod2_int i j]
    have hinner : ∀ i : Fin m, (∑ j : Fin m, ∫ ω, B i ω * B j ω ∂P) = V := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        exact hmom2_i i
      · intro j _ hji
        exact hcross2 i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hinner]
  have hS4_le : ∫ ω, (S ω) ^ 4 ∂P ≤ 9 * ((m : ℝ) * V) ^ 2 := by
    have hexp : ∀ ω, (S ω) ^ 4 =
        ∑ q : Fin m × Fin m × Fin m × Fin m, B q.1 ω * B q.2.1 ω * B q.2.2.1 ω * B q.2.2.2 ω :=
      fun ω ↦ sum_pow_four_eq (fun i ↦ B i ω)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun q _ ↦ hprod4_int q.1 q.2.1 q.2.2.1 q.2.2.2]
    have huniq : ∀ i j k l : Fin m, i ≠ j → i ≠ k → i ≠ l →
        ∫ ω, B i ω * B j ω * B k ω * B l ω ∂P = 0 := by
      intro i j k l hij hik hil
      obtain ⟨hmp, hneg, hfix⟩ := hflip_B i
      refine integral_eq_zero_of_measurePreserving_neg hmp
        ((((hB_meas i).mul (hB_meas j)).mul (hB_meas k)).mul (hB_meas l)).aestronglyMeasurable
        fun ω ↦ ?_
      rw [hneg ω, hfix j hij.symm ω, hfix k hik.symm ω, hfix l hil.symm ω]
      ring
    have hterm : ∀ q : Fin m × Fin m × Fin m × Fin m,
        ∫ ω, B q.1 ω * B q.2.1 ω * B q.2.2.1 ω * B q.2.2.2 ω ∂P ≤
        (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then 3 * V ^ 2 else 0) +
        (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then 3 * V ^ 2 else 0) +
        (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then 3 * V ^ 2 else 0) := by
      intro ⟨i, j, k, l⟩
      by_cases h1 : i = j ∧ k = l
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases hik : i = k
        · subst hik
          have hpow : (fun ω ↦ B i ω * B i ω * B i ω * B i ω) = fun ω ↦ (B i ω) ^ 4 := by
            funext ω; ring
          rw [hpow]
          simp only [and_self, ↓reduceIte]
          linarith [hmom4_i i]
        · have hsq2 : (fun ω ↦ B i ω * B i ω * B k ω * B k ω) =
              fun ω ↦ (B i ω) ^ 2 * (B k ω) ^ 2 := by funext ω; ring
          rw [hsq2, hpair_sq i k hik]
          simp only [and_self, hik, ↓reduceIte]
          nlinarith [sq_nonneg V]
      · by_cases h2 : i = k ∧ j = l
        · rcases h2 with ⟨rfl, rfl⟩
          have hij : i ≠ j := fun h ↦ h1 ⟨h, h⟩
          have hsq2 : (fun ω ↦ B i ω * B j ω * B i ω * B j ω) =
              fun ω ↦ (B i ω) ^ 2 * (B j ω) ^ 2 := by funext ω; ring
          rw [hsq2, hpair_sq i j hij]
          simp only [and_self, hij, hij.symm, ↓reduceIte]
          nlinarith [sq_nonneg V]
        · by_cases h3 : i = l ∧ j = k
          · rcases h3 with ⟨rfl, rfl⟩
            have hij : i ≠ j := fun h ↦ h1 ⟨h, h.symm⟩
            have hsq2 : (fun ω ↦ B i ω * B j ω * B j ω * B i ω) =
                fun ω ↦ (B i ω) ^ 2 * (B j ω) ^ 2 := by funext ω; ring
            rw [hsq2, hpair_sq i j hij]
            simp only [and_self, hij, hij.symm, ↓reduceIte]
            nlinarith [sq_nonneg V]
          · have hzero : ∫ ω, B i ω * B j ω * B k ω * B l ω ∂P = 0 := by
              by_cases hij : i = j
              · subst hij
                have hkl : k ≠ l := fun h ↦ h1 ⟨rfl, h⟩
                by_cases hik : i = k
                · subst hik
                  have hreord : (fun ω ↦ B i ω * B i ω * B i ω * B l ω) =
                      fun ω ↦ B l ω * B i ω * B i ω * B i ω := by funext ω; ring
                  rw [hreord]
                  exact huniq l i i i hkl.symm hkl.symm hkl.symm
                · have hreord : (fun ω ↦ B i ω * B i ω * B k ω * B l ω) =
                      fun ω ↦ B k ω * B i ω * B i ω * B l ω := by funext ω; ring
                  rw [hreord]
                  exact huniq k i i l (Ne.symm hik) (Ne.symm hik) hkl
              · by_cases hik : i = k
                · subst hik
                  have hjl : j ≠ l := fun h ↦ h2 ⟨rfl, h⟩
                  have hreord : (fun ω ↦ B i ω * B j ω * B i ω * B l ω) =
                      fun ω ↦ B j ω * B i ω * B i ω * B l ω := by funext ω; ring
                  rw [hreord]
                  exact huniq j i i l (Ne.symm hij) (Ne.symm hij) hjl
                · by_cases hil : i = l
                  · subst hil
                    have hjk : j ≠ k := fun h ↦ h3 ⟨rfl, h⟩
                    have hreord : (fun ω ↦ B i ω * B j ω * B k ω * B i ω) =
                        fun ω ↦ B j ω * B i ω * B k ω * B i ω := by funext ω; ring
                    rw [hreord]
                    exact huniq j i k i (Ne.symm hij) hjk (Ne.symm hij)
                  · exact huniq i j k l hij hik hil
            rw [hzero]
            simp [h1, h2, h3]
    have hs1 : ∑ q : Fin m × Fin m × Fin m × Fin m,
        (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then 3 * V ^ 2 else 0) =
        (m : ℝ) ^ 2 * (3 * V ^ 2) := by
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            if i = j ∧ k = l then 3 * V ^ 2 else 0) = (m : ℝ) * (3 * V ^ 2) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [true_and]
          have hk : ∀ k : Fin m, (∑ l : Fin m, if k = l then 3 * V ^ 2 else 0) = 3 * V ^ 2 := by
            intro k
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hlk; simp [Ne.symm hlk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          simp [hk]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      simp [sq, mul_assoc]
    have hs2 : ∑ q : Fin m × Fin m × Fin m × Fin m,
        (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then 3 * V ^ 2 else 0) =
        (m : ℝ) ^ 2 * (3 * V ^ 2) := by
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ i j : Fin m,
          (∑ k : Fin m, ∑ l : Fin m, if i = k ∧ j = l then 3 * V ^ 2 else 0) = 3 * V ^ 2 := by
        intro i j
        rw [Finset.sum_eq_single i]
        · simp only [true_and]
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      simp [sq, mul_assoc]
    have hs3 : ∑ q : Fin m × Fin m × Fin m × Fin m,
        (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then 3 * V ^ 2 else 0) =
        (m : ℝ) ^ 2 * (3 * V ^ 2) := by
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ i j : Fin m,
          (∑ k : Fin m, ∑ l : Fin m, if i = l ∧ j = k then 3 * V ^ 2 else 0) = 3 * V ^ 2 := by
        intro i j
        rw [Finset.sum_eq_single j]
        · simp only [and_true]
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [Ne.symm hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hinner]
      simp [sq, mul_assoc]
    calc
      ∑ q : Fin m × Fin m × Fin m × Fin m, ∫ ω, B q.1 ω * B q.2.1 ω * B q.2.2.1 ω * B q.2.2.2 ω ∂P
        ≤ ∑ q : Fin m × Fin m × Fin m × Fin m,
            ((if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 then 3 * V ^ 2 else 0) +
             (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 then 3 * V ^ 2 else 0) +
             (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 then 3 * V ^ 2 else 0)) :=
          Finset.sum_le_sum fun q _ ↦ hterm q
      _ = 9 * ((m : ℝ) * V) ^ 2 := by
          simp only [Finset.sum_add_distrib, hs1, hs2, hs3]
          ring
  let qAll : ι → Prop := fun x ↦ ∃ i : Fin m, ∃ r : Fin d, x = kIdx i r
  let φAll : (ι → ℝ) → (ι → ℝ) := fun ω x ↦ if qAll x then -ω x else ω x
  have hmpAll : MeasurePreserving φAll P P :=
    measurePreserving_flip_rademacherTableMeasure qAll
  have hsymAll : ∀ ω, S (φAll ω) = -S ω := by
    intro ω
    simp only [S, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [B, interfTerm, circConv_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hk_in : qAll (kIdx i r) := ⟨i, r, rfl⟩
    have hv_out : ¬ qAll (vIdx i (j - r)) := fun ⟨i', r', hr'⟩ ↦ hdisj i' i r' (j - r) hr'.symm
    simp only [φAll, hk_in, hv_out, ↓reduceIte]
    ring
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦ hB_meas i
  have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    have hsq : ∀ ω, (S ω) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, B i ω * B j ω := fun ω ↦ by
      simp only [S, sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod2_int i j
  have hS4_int : Integrable (fun ω ↦ (S ω) ^ 4) P := by
    have hexp : ∀ ω, (S ω) ^ 4 =
        ∑ q : Fin m × Fin m × Fin m × Fin m, B q.1 ω * B q.2.1 ω * B q.2.2.1 ω * B q.2.2.2 ω :=
      fun ω ↦ sum_pow_four_eq (fun i ↦ B i ω)
    simp_rw [hexp]
    exact integrable_finsetSum _ fun q _ ↦ hprod4_int q.1 q.2.1 q.2.2.1 q.2.2.2
  have hpz := paley_zygmund_symmetric_lower_bound hmpAll hS_meas hsymAll hS2_int hS4_int
    (mul_pos hm_pos hV_pos) hS2_eq hS4_le
  simpa only [S, B, V, mul_assoc] using hpz

/-- Base-event probability lower bound: for any disjoint injective Rademacher vectors
`k0, v0, v1 : Fin d → ι` and any bijection `σ : Fin d ≃ Fin d`, the event that all coordinates are
`±1` and `|∑ t, (v0[t] - v1[t]) * k0[σ t]| ≥ 2` has probability at least `1 / 4`. -/
theorem base_event_prob_ge {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
    (σ : Fin d ≃ Fin d) {k0 v0 v1 : Fin d → ι}
    (hk0_inj : Function.Injective k0)
    (hkv0 : ∀ r s, k0 r ≠ v0 s) (hkv1 : ∀ r s, k0 r ≠ v1 s)
    (hv01 : ∀ r s, v0 r ≠ v1 s) :
    (1 / 4 : ℝ) ≤ (rademacherTableMeasure ι).real
      {ω | (∀ x : ι, ω x = 1 ∨ ω x = -1) ∧
        (2 : ℝ) ≤ |∑ t : Fin d, (ω (v0 t) - ω (v1 t)) * ω (k0 (σ t))|} := by
  classical
  let pv : ι → Prop := fun x ↦ (∃ t : Fin d, x = v0 t) ∨ (∃ t : Fin d, x = v1 t)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) pv
  let P₁ := rademacherTableMeasure {x // pv x}
  let P₂ := rademacherTableMeasure {x // ¬ pv x}
  let E : Set (ι → ℝ) := {ω | (∀ x : ι, ω x = 1 ∨ ω x = -1) ∧
    (2 : ℝ) ≤ |∑ t : Fin d, (ω (v0 t) - ω (v1 t)) * ω (k0 (σ t))|}
  have hF_meas : Measurable (fun ω : ι → ℝ ↦
      |∑ t : Fin d, (ω (v0 t) - ω (v1 t)) * ω (k0 (σ t))|) := by fun_prop
  have hE_meas : MeasurableSet E :=
    (measurableSet_rademacher_sign ι).inter (measurableSet_le measurable_const hF_meas)
  let v0Sub : Fin d → {x // pv x} := fun t ↦ ⟨v0 t, Or.inl ⟨t, rfl⟩⟩
  let v1Sub : Fin d → {x // pv x} := fun t ↦ ⟨v1 t, Or.inr ⟨t, rfl⟩⟩
  let k0Sub : Fin d → {x // ¬ pv x} := fun t ↦ ⟨k0 t, by
    rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact hkv0 t s hs
    · exact hkv1 t s hs⟩
  let A : Set ({x // pv x} → ℝ) :=
    {ω₁ | (∀ x, ω₁ x = 1 ∨ ω₁ x = -1) ∧ ω₁ (v0Sub 0) ≠ ω₁ (v1Sub 0)}
  have hA_meas : MeasurableSet A :=
    (measurableSet_rademacher_sign {x // pv x}).inter
      (measurableSet_eq_fun (measurable_pi_apply (v0Sub 0)) (measurable_pi_apply (v1Sub 0))).compl
  have hPA : (1 / 2 : ℝ) ≤ P₁.real A := by
    let φv : ({x // pv x} → ℝ) → ({x // pv x} → ℝ) :=
      fun ω₁ x ↦ if x = v0Sub 0 then -ω₁ x else ω₁ x
    have hmpv : MeasurePreserving φv P₁ P₁ :=
      measurePreserving_flip_rademacherTableMeasure (fun x ↦ x = v0Sub 0)
    have hcov : {ω₁ : {x // pv x} → ℝ | ∀ x, ω₁ x = 1 ∨ ω₁ x = -1} ⊆ A ∪ φv ⁻¹' A := by
      intro ω₁ hω₁
      by_cases hne : ω₁ (v0Sub 0) ≠ ω₁ (v1Sub 0)
      · exact Or.inl ⟨hω₁, hne⟩
      · right
        push Not at hne
        refine ⟨fun x ↦ ?_, ?_⟩
        · by_cases hx : x = v0Sub 0
          · simp only [φv, hx, ↓reduceIte]
            rcases hω₁ (v0Sub 0) with h1 | h1 <;> simp [h1]
          · simpa only [φv, hx, ↓reduceIte] using hω₁ x
        · have hv01_sub : v1Sub 0 ≠ v0Sub 0 := fun h ↦ hv01 0 0 (congrArg Subtype.val h).symm
          simp only [φv, ↓reduceIte, hv01_sub, hne]
          rcases hω₁ (v1Sub 0) with h1 | h1
          · rw [h1]; norm_num
          · rw [h1]; norm_num
    have h2 : (1 : ℝ≥0∞) ≤ P₁ A + P₁ (φv ⁻¹' A) := by
      calc
        (1 : ℝ≥0∞) = P₁ {ω₁ | ∀ x, ω₁ x = 1 ∨ ω₁ x = -1} :=
          (rademacherTableMeasure_sign_eq_one _).symm
        _ ≤ P₁ (A ∪ φv ⁻¹' A) := measure_mono hcov
        _ ≤ P₁ A + P₁ (φv ⁻¹' A) := measure_union_le _ _
    rw [hmpv.measure_preimage hA_meas.nullMeasurableSet, ← two_mul] at h2
    have hfin : (2 : ℝ≥0∞) * P₁ A ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top P₁ A)
    have h3 := ENNReal.toReal_mono hfin h2
    rw [ENNReal.toReal_mul] at h3
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at h3
    rw [measureReal_def]
    linarith
  have hslice : ∀ ω₁ ∈ A, (1 / 2 : ℝ) ≤ P₂.real {ω₂ | e.symm (ω₁, ω₂) ∈ E} := by
    intro ω₁ ⟨hω₁_sign, hω₁_ne⟩
    let S₂ : Set ({x // ¬ pv x} → ℝ) := {ω₂ | e.symm (ω₁, ω₂) ∈ E}
    have hS₂_meas : MeasurableSet S₂ :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hE_meas
    let φk : ({x // ¬ pv x} → ℝ) → ({x // ¬ pv x} → ℝ) :=
      fun ω₂ x ↦ if x = k0Sub (σ 0) then -ω₂ x else ω₂ x
    have hmpk : MeasurePreserving φk P₂ P₂ :=
      measurePreserving_flip_rademacherTableMeasure (fun x ↦ x = k0Sub (σ 0))
    have hcov : {ω₂ : {x // ¬ pv x} → ℝ | ∀ x, ω₂ x = 1 ∨ ω₂ x = -1} ⊆ S₂ ∪ φk ⁻¹' S₂ := by
      intro ω₂ hω₂
      have hsign_of : ∀ ω₂' : {x // ¬ pv x} → ℝ, (∀ x, ω₂' x = 1 ∨ ω₂' x = -1) →
          ∀ x : ι, e.symm (ω₁, ω₂') x = 1 ∨ e.symm (ω₁, ω₂') x = -1 := by
        intro ω₂' hω₂' x
        by_cases hx : pv x
        · simpa [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hx] using
            hω₁_sign ⟨x, hx⟩
        · simpa [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hx] using
            hω₂' ⟨x, hx⟩
      have hφ_sign : ∀ x, φk ω₂ x = 1 ∨ φk ω₂ x = -1 := fun x ↦ by
        by_cases hx : x = k0Sub (σ 0)
        · simp only [φk, hx, ↓reduceIte]
          rcases hω₂ (k0Sub (σ 0)) with h1 | h1 <;> simp [h1]
        · simpa only [φk, hx, ↓reduceIte] using hω₂ x
      let F : ({x // ¬ pv x} → ℝ) → ℝ := fun ω₂' ↦
        ∑ t : Fin d, (ω₁ (v0Sub t) - ω₁ (v1Sub t)) * ω₂' (k0Sub (σ t))
      have hF_eq : ∀ ω₂' : {x // ¬ pv x} → ℝ,
          (∑ t : Fin d, (e.symm (ω₁, ω₂') (v0 t) - e.symm (ω₁, ω₂') (v1 t)) *
            e.symm (ω₁, ω₂') (k0 (σ t))) = F ω₂' := by
        intro ω₂'
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hv0_p : pv (v0 t) := Or.inl ⟨t, rfl⟩
        have hv1_p : pv (v1 t) := Or.inr ⟨t, rfl⟩
        have hk0_np : ¬ pv (k0 (σ t)) := (k0Sub (σ t)).2
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          hv0_p, hv1_p, hk0_np, v0Sub, v1Sub, k0Sub]
      have hdiff : F ω₂ - F (φk ω₂) = 2 * (ω₁ (v0Sub 0) - ω₁ (v1Sub 0)) * ω₂ (k0Sub (σ 0)) := by
        simp only [F, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single (0 : Fin d)]
        · simp only [φk, ↓reduceIte]
          ring
        · intro t _ ht0
          have hne_sub : k0Sub (σ t) ≠ k0Sub (σ 0) := fun h ↦
            ht0 (σ.injective (hk0_inj (congrArg Subtype.val h)))
          simp [φk, hne_sub]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hdiff_abs : |F ω₂ - F (φk ω₂)| = 4 := by
        rw [hdiff]
        rcases hω₁_sign (v0Sub 0) with h1 | h1 <;> rcases hω₁_sign (v1Sub 0) with h2 | h2 <;>
          rcases hω₂ (k0Sub (σ 0)) with h3 | h3
        · exact absurd (h1.trans h2.symm) hω₁_ne
        · exact absurd (h1.trans h2.symm) hω₁_ne
        · rw [h1, h2, h3]; norm_num
        · rw [h1, h2, h3]; norm_num
        · rw [h1, h2, h3]; norm_num
        · rw [h1, h2, h3]; norm_num
        · exact absurd (h1.trans h2.symm) hω₁_ne
        · exact absurd (h1.trans h2.symm) hω₁_ne
      have htri : (4 : ℝ) ≤ |F ω₂| + |F (φk ω₂)| := by
        rw [← hdiff_abs]
        exact abs_sub (F ω₂) (F (φk ω₂))
      by_cases hge : (2 : ℝ) ≤ |F ω₂|
      · left
        refine ⟨hsign_of ω₂ hω₂, ?_⟩
        rwa [hF_eq ω₂]
      · right
        refine ⟨hsign_of (φk ω₂) hφ_sign, ?_⟩
        rw [hF_eq (φk ω₂)]
        linarith
    have h2 : (1 : ℝ≥0∞) ≤ P₂ S₂ + P₂ (φk ⁻¹' S₂) := by
      calc
        (1 : ℝ≥0∞) = P₂ {ω₂ | ∀ x, ω₂ x = 1 ∨ ω₂ x = -1} :=
          (rademacherTableMeasure_sign_eq_one _).symm
        _ ≤ P₂ (S₂ ∪ φk ⁻¹' S₂) := measure_mono hcov
        _ ≤ P₂ S₂ + P₂ (φk ⁻¹' S₂) := measure_union_le _ _
    rw [hmpk.measure_preimage hS₂_meas.nullMeasurableSet, ← two_mul] at h2
    have hfin : (2 : ℝ≥0∞) * P₂ S₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top P₂ S₂)
    have h3 := ENNReal.toReal_mono hfin h2
    rw [ENNReal.toReal_mul] at h3
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at h3
    rw [measureReal_def]
    linarith
  have hcomb := probReal_ge_mul_of_split pv hE_meas hA_meas (by norm_num) (by norm_num) hPA hslice
  linarith

end InterferenceMoments

end Papers.arxiv_2601_20921
