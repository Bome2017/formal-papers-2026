module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Papers.arxiv_2610_21231.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Variational Mutual $f$-Information: Domain Bounds and Specializations

Foundational domain bounds and classical specializations of variational $(G, f)$-divergence and
variational $(G, f)$-information for *On the Subadditivity of Mutual $f$-Information*
(`arXiv:2610.21231v1`), proved completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.fDiv_measure_le_fDivMax`,
  `Papers.arxiv_2610_21231.fDiv_PMF_le_fDivMax`,
  `Papers.arxiv_2610_21231.fDivMax_eq_of_continuousWithinAt_zero`,
  `Papers.arxiv_2610_21231.fDiv_PMF_le_ofReal_add`:
  sharp domain upper bound
  $D_f(p \Vert q) \le \mathsf{D_m}(f) = f(0) + \lim_{t \to \infty} f(t)/t$
  connecting to `InformationTheory.fDivMax`.
* `Papers.arxiv_2610_21231.isAdmissiblePair_id_mul_log`,
  `Papers.arxiv_2610_21231.variationalGFInfo_id_mul_log`:
  recovery of Shannon mutual information `InformationTheory.mutualInfoRV` when $G(x) = x$ and
  $f(x) = x \log x$.
* `Papers.arxiv_2610_21231.renyiG`, `Papers.arxiv_2610_21231.renyiF`,
  `Papers.arxiv_2610_21231.isAdmissiblePair_renyi`,
  `Papers.arxiv_2610_21231.variationalGFDiv_renyi`,
  `Papers.arxiv_2610_21231.variationalGFInfo_renyi`:
  admissibility and Rényi divergence / variational Rényi information specialization for
  $\alpha \in (0, 1) \cup (1, \infty)$.
* `Papers.arxiv_2610_21231.exists_variationalGFInfo_ne_symm`:
  explicit Z-channel witness demonstrating $I_{G,f}(X; Y) \neq I_{G,f}(Y; X)$.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  Section III, Remark on Shannon / Rényi / asymmetry.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

section DomainBound

/-- Measure-level upper bound $D_f(\mu \Vert \nu) \le \mathsf{D_m}(f)$ for probability measures
with $\mu \ll \nu$ and $f$ convex on $[0, \infty)$ satisfying $f(1) = 0$. -/
theorem fDiv_measure_le_fDivMax {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    InformationTheory.fDiv f μ ν ≤ InformationTheory.fDivMax f :=
  InformationTheory.fDiv_le_fDivMax (hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0))
    hf1 hμν

/-- Finite-alphabet PMF upper bound $D_f(p \Vert q) \le \mathsf{D_m}(f)$ whenever $q(x) = 0$
implies $p(x) = 0$. -/
theorem fDiv_PMF_le_fDivMax {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {p q : PMF α} (hpq : ∀ x : α, q x = 0 → p x = 0) :
    InformationTheory.fDiv f p.toMeasure q.toMeasure ≤ InformationTheory.fDivMax f :=
  fDiv_measure_le_fDivMax hf hf1 (pmf_absolutelyContinuous_of_zero hpq)

/-- Identification $\mathsf{D_m}(f) = f(0) + \lim_{t \to \infty} f(t) / t$ for $f$ convex on
$[0, \infty)$ with $f(1) = 0$, right-continuous at $0$, and finite asymptotic slope $L$. -/
theorem fDivMax_eq_of_continuousWithinAt_zero {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0) {L : ℝ}
    (hL : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 L)) :
    InformationTheory.fDivMax f = ENNReal.ofReal (f 0 + L) :=
  InformationTheory.fDivMax_eq_of_tendsto
    (hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)) hf1
    (hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) hL

/-- Combined finite-alphabet bound $D_f(p \Vert q) \le f(0) + L$ when $f$ is right-continuous at
$0$ and $f(t) / t \to L$ as $t \to \infty$. -/
theorem fDiv_PMF_le_ofReal_add {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : ContinuousWithinAt f (Set.Ici 0) 0) {L : ℝ}
    (hL : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 L))
    {p q : PMF α} (hpq : ∀ x : α, q x = 0 → p x = 0) :
    InformationTheory.fDiv f p.toMeasure q.toMeasure ≤ ENNReal.ofReal (f 0 + L) := by
  rw [← fDivMax_eq_of_continuousWithinAt_zero hf hf1 hcont0 hL]
  exact fDiv_PMF_le_fDivMax hf hf1 hpq

end DomainBound

section SpecializationsAndAsymmetry

/-- The Shannon pair $(G(x) = x, f(x) = x \log x)$ is admissible. -/
theorem isAdmissiblePair_id_mul_log :
    IsAdmissiblePair (fun x : ℝ ↦ x) (fun x : ℝ ↦ x * Real.log x) := by
  rw [isAdmissiblePair_iff]
  refine ⟨Real.convexOn_mul_log, by simp, rfl, monotone_id.monotoneOn _, fun x hx ↦ ?_⟩
  exact (mem_fDivDomain_iff.mp hx).1

private lemma condLawPMF_ac_of_dom {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    {q : PMF β} (hq : ∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0)
    (x : α) (hx : P (X ⁻¹' {x}) ≠ 0) :
    ∀ y : β, q y = 0 → condLawPMF P X Y hX hY x hx y = 0 := by
  intro y hqy
  have hpy : P (Y ⁻¹' {y}) = 0 := by
    by_contra hne
    exact hq y hne hqy
  have hinter : P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
    measure_mono_null Set.inter_subset_right hpy
  simp [condLawPMF_apply, hinter]

/-- Conditional-average decomposition of $f$-divergence on finite alphabets:
$\sum_x P(X = x) D_f(p_{Y \mid X = x} \Vert q) = D_f(P_{(X, Y)} \Vert P_X \otimes q)$. -/
private lemma sum_toReal_fDiv_condLawPMF_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (q : PMF β) (hq : ∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) :
    (∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
      (P (X ⁻¹' {x})).toReal *
        (InformationTheory.fDiv f (condLawPMF P X Y hX hY x hx).toMeasure q.toMeasure).toReal) =
      (InformationTheory.fDiv f (P.map fun ω ↦ (X ω, Y ω))
        ((P.map X).prod q.toMeasure)).toReal := by
  classical
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let pXY : PMF (α × β) := (P.map fun ω ↦ (X ω, Y ω)).toPMF
  let pX : PMF α := (P.map X).toPMF
  have hpXY_meas : pXY.toMeasure = P.map fun ω ↦ (X ω, Y ω) := Measure.toPMF_toMeasure _
  have hpX_meas : pX.toMeasure = P.map X := Measure.toPMF_toMeasure _
  have hprod_meas : (pX.prod q).toMeasure = (P.map X).prod q.toMeasure := by
    rw [toMeasure_prod, hpX_meas]
  have hpXY_apply : ∀ x y, pXY (x, y) = P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
    intro x y
    rw [Measure.toPMF_apply, Measure.map_apply hXY (measurableSet_singleton (x, y))]
    congr 1
    ext ω
    simp [Prod.ext_iff]
  have hpX_apply : ∀ x, pX x = P (X ⁻¹' {x}) := by
    intro x
    rw [Measure.toPMF_apply, Measure.map_apply hX (measurableSet_singleton x)]
  have hac_prod : ∀ z : α × β, (pX.prod q) z = 0 → pXY z = 0 := by
    rintro ⟨x, y⟩ hz
    rw [PMF.prod_apply, mul_eq_zero, hpX_apply] at hz
    rw [hpXY_apply]
    rcases hz with hx0 | hqy0
    · exact measure_mono_null Set.inter_subset_left hx0
    · have hpy0 : P (Y ⁻¹' {y}) = 0 := by
        by_contra hne
        exact hq y hne hqy0
      exact measure_mono_null Set.inter_subset_right hpy0
  rw [← hpXY_meas, ← hprod_meas, fDiv_PMF_eq_ofReal_sum_atZero hf hf1 pXY (pX.prod q) hac_prod,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P (X ⁻¹' {x}) = 0
  · simp only [hx, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hprod0 : (pX.prod q) (x, y) = 0 := by simp [PMF.prod_apply, hpX_apply, hx]
    simp [hprod0]
  · simp only [hx, ↓reduceDIte]
    rw [fDiv_PMF_eq_ofReal_sum_atZero hf hf1 _ q (condLawPMF_ac_of_dom hX hY hq x hx),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hqy : q y = 0
    · have hprod0 : (pX.prod q) (x, y) = 0 := by simp [PMF.prod_apply, hqy]
      simp [hqy, hprod0]
    · by_cases hxy : P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0
      · have hcond0 : condLawPMF P X Y hX hY x hx y = 0 := by simp [condLawPMF_apply, hxy]
        have hpXY0 : pXY (x, y) = 0 := by rw [hpXY_apply, hxy]
        simp [hqy, hcond0, hpXY0, hpX_apply, hx, mul_assoc]
      · have hx_ne_top : P (X ⁻¹' {x}) ≠ ⊤ := measure_ne_top P _
        have hcond_ne : condLawPMF P X Y hX hY x hx y ≠ 0 := by
          rw [condLawPMF_apply]
          exact mul_ne_zero hxy (ENNReal.inv_ne_zero.mpr hx_ne_top)
        have hprod_ne : (pX.prod q) (x, y) ≠ 0 := by
          rw [PMF.prod_apply, hpX_apply]
          exact mul_ne_zero hx hqy
        have hpXY_ne : pXY (x, y) ≠ 0 := by rwa [hpXY_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqy,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcond_ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hprod_ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpXY_ne,
          condLawPMF_apply, PMF.prod_apply, hpX_apply, hpXY_apply,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ← div_eq_mul_inv, div_div, mul_assoc]

/-- Choosing $G(x) = x$ and $f(x) = x \log x$ recovers Shannon mutual information:
`variationalGFInfo (fun x ↦ x) (fun x ↦ x * Real.log x) P X Y hX hY =
  (InformationTheory.mutualInfoRV X Y P).toReal`. -/
theorem variationalGFInfo_id_mul_log {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y) :
    variationalGFInfo (fun x : ℝ ↦ x) (fun x : ℝ ↦ x * Real.log x) P X Y hX hY =
      (InformationTheory.mutualInfoRV X Y P).toReal := by
  classical
  set f : ℝ → ℝ := fun x ↦ x * Real.log x
  have hf : ConvexOn ℝ (Set.Ici 0) f := Real.convexOn_mul_log
  have hf1 : f 1 = 0 := by simp [f]
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  set ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk hX hY
  have hsnd : ρ.snd = P.map Y := Measure.snd_map_prodMk hX hY
  have hobj_eq : ∀ (q : PMF β), (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) →
      (∑ x : α, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal *
          variationalGFDiv (fun x : ℝ ↦ x) f (condLawPMF P X Y hX hY x hx) q) =
      (InformationTheory.mutualInfoRV X Y P).toReal +
        (InformationTheory.klDiv (P.map Y) q.toMeasure).toReal := by
    intro q hq
    have hsum := sum_toReal_fDiv_condLawPMF_eq hf hf1 P X Y hX hY q hq
    simp only [variationalGFDiv_def]
    rw [hsum, ← hfst, InformationTheory.fDiv_mul_log]
    have hpXY_lt : InformationTheory.klDiv ρ (ρ.fst.prod q.toMeasure) < ⊤ := by
      rw [← InformationTheory.fDiv_mul_log]
      let pXY : PMF (α × β) := ρ.toPMF
      let pX : PMF α := (P.map X).toPMF
      have hpXY_m : pXY.toMeasure = ρ := Measure.toPMF_toMeasure _
      have hprod_m : (pX.prod q).toMeasure = ρ.fst.prod q.toMeasure := by
        rw [toMeasure_prod, Measure.toPMF_toMeasure, hfst]
      rw [← hprod_m, ← hpXY_m]
      refine fDiv_PMF_lt_top_of_convexOn_Ici hf hf1 fun ⟨x, y⟩ hz ↦ ?_
      rw [PMF.prod_apply, mul_eq_zero, Measure.toPMF_apply,
        Measure.map_apply hX (measurableSet_singleton x)] at hz
      rw [Measure.toPMF_apply, Measure.map_apply hXY (measurableSet_singleton (x, y))]
      have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)} = X ⁻¹' {x} ∩ Y ⁻¹' {y} := by
        ext ω; simp [Prod.ext_iff]
      rw [hpre]
      rcases hz with hx0 | hqy0
      · exact measure_mono_null Set.inter_subset_left hx0
      · have hpy0 : P (Y ⁻¹' {y}) = 0 := by
          by_contra hne
          exact hq y hne hqy0
        exact measure_mono_null Set.inter_subset_right hpy0
    have hgold := InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρ q.toMeasure
    have hsum_ne_top :
        InformationTheory.mutualInfo ρ + InformationTheory.klDiv ρ.snd q.toMeasure ≠ ⊤ := by
      rw [← hgold]
      exact hpXY_lt.ne
    have hI_ne : InformationTheory.mutualInfo ρ ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_ne_top le_self_add
    have hkl_ne : InformationTheory.klDiv ρ.snd q.toMeasure ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_ne_top le_add_self
    rw [hgold, ENNReal.toReal_add hI_ne hkl_ne, ← InformationTheory.mutualInfoRV_def, hsnd]
  let q₀ : PMF β := (P.map Y).toPMF
  have hq₀ : ∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q₀ y ≠ 0 := by
    intro y hy
    rwa [Measure.toPMF_apply, Measure.map_apply hY (measurableSet_singleton y)]
  refine le_antisymm ?_ ?_
  · have hle := variationalGFInfo_le_sum isAdmissiblePair_id_mul_log hX hY q₀ hq₀
    rw [hobj_eq q₀ hq₀] at hle
    have hqm : q₀.toMeasure = P.map Y := Measure.toPMF_toMeasure _
    simpa [hqm, InformationTheory.klDiv_self] using hle
  · rw [variationalGFInfo_def]
    refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ ?_
    rintro v ⟨q, hq, rfl⟩
    rw [hobj_eq q hq]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Outer nonlinearity $G_\alpha(x) = \frac{1}{\alpha - 1} \log(1 + (\alpha - 1) x)$ generating
Rényi divergence from the power $f$-divergence. -/
noncomputable def renyiG (α x : ℝ) : ℝ :=
  Real.log (1 + (α - 1) * x) / (α - 1)

/-- Function-level unfolding of `renyiG`. -/
theorem renyiG_def (α : ℝ) :
    renyiG α = fun x ↦ Real.log (1 + (α - 1) * x) / (α - 1) := by rfl

/-- Pointwise evaluation of `renyiG`. -/
@[simp]
theorem renyiG_apply (α x : ℝ) :
    renyiG α x = Real.log (1 + (α - 1) * x) / (α - 1) := by rfl

/-- Power $f$-divergence generator $f_\alpha(x) = \frac{x^\alpha - 1}{\alpha - 1}$ of order
$\alpha$. -/
noncomputable def renyiF (α x : ℝ) : ℝ :=
  (x ^ α - 1) / (α - 1)

/-- Function-level unfolding of `renyiF`. -/
theorem renyiF_def (α : ℝ) :
    renyiF α = fun x ↦ (x ^ α - 1) / (α - 1) := by rfl

/-- Pointwise evaluation of `renyiF`. -/
@[simp]
theorem renyiF_apply (α x : ℝ) :
    renyiF α x = (x ^ α - 1) / (α - 1) := by rfl

private lemma convexOn_renyiF {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ConvexOn ℝ (Set.Ici 0) (renyiF α) := by
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · have hc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ α) := Real.concaveOn_rpow hα₀.le hlt.le
    have hcvx : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ 1 - x ^ α) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h := hc.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      linarith
    have hpos : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
    have hsmul := hcvx.smul hpos
    refine hsmul.congr fun x _ ↦ ?_
    simp only [renyiF_apply, smul_eq_mul]
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
    field_simp [hne, hne']
    ring
  · have hcvx : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ α - 1) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h := (convexOn_rpow hgt.le).2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢
      linarith
    have hpos : 0 ≤ (α - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgt.le)
    have hsmul := hcvx.smul hpos
    refine hsmul.congr fun x _ ↦ ?_
    simp only [renyiF_apply, smul_eq_mul, div_eq_inv_mul]

private lemma continuousOn_renyiF {α : ℝ} (hα₀ : 0 < α) :
    ContinuousOn (renyiF α) (Set.Ici 0) := by
  rw [renyiF_def]
  have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα₀.le
  exact (hrpow.sub continuousOn_const).div_const (α - 1)

/-- Maximum $f$-divergence $\mathsf{D_m}(f_\alpha)$ of `renyiF α`: equal to $(1 - \alpha)^{-1}$
for $0 < \alpha < 1$ and $\infty$ for $\alpha > 1$. -/
theorem fDivMax_renyiF {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    InformationTheory.fDivMax (renyiF α) =
      if α < 1 then ENNReal.ofReal (1 / (1 - α)) else ⊤ := by
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) (renyiF α) := convexOn_renyiF hα₀ hα₁
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) (renyiF α) :=
    hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf1 : renyiF α 1 = 0 := by simp [renyiF_apply]
  have hdiv_eq : ∀ᶠ t : ℝ in atTop,
      renyiF α t / t = (α - 1)⁻¹ * t ^ (α - 1) - (α - 1)⁻¹ * t ^ (-1 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [renyiF_apply, Real.rpow_sub ht α 1, Real.rpow_one, Real.rpow_neg_one]
    field_simp [ht.ne', sub_ne_zero.mpr hα₁]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have ht1 : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) atTop (𝓝 0) := by
      have hneg : α - 1 = -(1 - α) := by ring
      rw [hneg]
      exact tendsto_rpow_neg_atTop (sub_pos.mpr hlt)
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop zero_lt_one
    have hL : Tendsto (fun t : ℝ ↦ renyiF α t / t) atTop (𝓝 0) := by
      refine Tendsto.congr' (EventuallyEq.symm hdiv_eq) ?_
      simpa using (ht1.const_mul (α - 1)⁻¹).sub (ht2.const_mul (α - 1)⁻¹)
    have hcont0 : ContinuousWithinAt (renyiF α) (Set.Ici 0) 0 :=
      (continuousOn_renyiF hα₀) 0 le_rfl
    rw [fDivMax_eq_of_continuousWithinAt_zero hf_cvx hf1 hcont0 hL, add_zero, renyiF_apply,
      Real.zero_rpow hα₀.ne']
    congr 1
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
    field_simp [hne, hne']
    ring
  · simp only [not_lt_of_gt hgt, ↓reduceIte]
    have ht1 : Tendsto (fun t : ℝ ↦ (α - 1)⁻¹ * t ^ (α - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (inv_pos.mpr (sub_pos.mpr hgt))
        (tendsto_rpow_atTop (sub_pos.mpr hgt))
    have ht2 : Tendsto (fun t : ℝ ↦ -((α - 1)⁻¹ * t ^ (-1 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_rpow_neg_atTop zero_lt_one
      simpa using (h0.const_mul (α - 1)⁻¹).neg
    have htop : Tendsto (fun t : ℝ ↦ renyiF α t / t) atTop atTop := by
      refine Tendsto.congr' (EventuallyEq.symm ?_) (Tendsto.atTop_add ht1 ht2)
      filter_upwards [hdiv_eq] with t ht
      linarith
    exact InformationTheory.fDivMax_eq_top_of_tendsto hf_ioi hf1 htop

/-- For every $\alpha \in (0, 1) \cup (1, \infty)$, the Rényi pair `(renyiG α, renyiF α)` is
admissible. -/
theorem isAdmissiblePair_renyi {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    IsAdmissiblePair (renyiG α) (renyiF α) := by
  rw [isAdmissiblePair_iff]
  have hG0 : renyiG α 0 = 0 := by simp [renyiG_apply]
  have hpos_arg : ∀ x ∈ fDivDomain (renyiF α), 0 < 1 + (α - 1) * x := by
    intro x hx
    rw [mem_fDivDomain_iff, fDivMax_renyiF hα₀ hα₁] at hx
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · simp only [hlt, ↓reduceIte] at hx
      have hpos_inv : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.mpr hlt)
      have hx_lt : x < 1 / (1 - α) := (ENNReal.ofReal_lt_ofReal_iff hpos_inv).mp hx.2
      have hmul : (1 - α) * x < 1 := (lt_div_iff₀' (sub_pos.mpr hlt)).mp hx_lt
      linarith
    · nlinarith [hx.1]
  have hmono : MonotoneOn (renyiG α) (fDivDomain (renyiF α)) := by
    intro x hx y hy hxy
    simp only [renyiG_apply]
    have hx_pos := hpos_arg x hx
    have hy_pos := hpos_arg y hy
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have harg_le : 1 + (α - 1) * y ≤ 1 + (α - 1) * x := by nlinarith
      have hlog_le : Real.log (1 + (α - 1) * y) ≤ Real.log (1 + (α - 1) * x) :=
        Real.log_le_log hy_pos harg_le
      exact div_le_div_of_nonpos_of_le (by linarith) hlog_le
    · have harg_le : 1 + (α - 1) * x ≤ 1 + (α - 1) * y := by nlinarith
      have hlog_le : Real.log (1 + (α - 1) * x) ≤ Real.log (1 + (α - 1) * y) :=
        Real.log_le_log hx_pos harg_le
      exact div_le_div_of_nonneg_right hlog_le (by linarith)
  refine ⟨convexOn_renyiF hα₀ hα₁, by simp [renyiF_apply], hG0, hmono, fun x hx ↦ ?_⟩
  have h0_mem : 0 ∈ fDivDomain (renyiF α) := by
    rw [mem_fDivDomain_iff, fDivMax_renyiF hα₀ hα₁]
    refine ⟨le_rfl, ?_⟩
    rw [ENNReal.ofReal_zero]
    split_ifs with hlt
    · exact ENNReal.ofReal_pos.mpr (div_pos one_pos (sub_pos.mpr hlt))
    · exact ENNReal.zero_lt_top
  simpa [hG0] using hmono h0_mem hx (mem_fDivDomain_iff.mp hx).1

/-- For $\alpha \in (0, 1) \cup (1, \infty)$ and $p \ll q$ on a finite alphabet, the variational
$(G_\alpha, f_\alpha)$-divergence coincides with Rényi divergence `InformationTheory.renyiDiv`:
`variationalGFDiv (renyiG α) (renyiF α) p q =
  (InformationTheory.renyiDiv (ENNReal.ofReal α) p.toMeasure q.toMeasure).toReal`. -/
theorem variationalGFDiv_renyi {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {p q : PMF β} (hpq : ∀ y : β, q y = 0 → p y = 0) :
    variationalGFDiv (renyiG α) (renyiF α) p q =
      (InformationTheory.renyiDiv (ENNReal.ofReal α) p.toMeasure q.toMeasure).toReal := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) (renyiF α) := convexOn_renyiF hα₀ hα₁
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) (renyiF α) :=
    hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf1 : renyiF α 1 = 0 := by simp [renyiF_apply]
  have hcont0 : ContinuousWithinAt (renyiF α) (Set.Ici 0) 0 :=
    (continuousOn_renyiF hα₀) 0 le_rfl
  have hfDiv_sum := InformationTheory.fDiv_PMF_eq_ofReal_sum hf_ioi hf1 hcont0 p q hpq
  set S : ℝ :=
    ∑ y : β, if q y = 0 then 0 else (q y).toReal * renyiF α ((p y).toReal / (q y).toReal)
  have hS_nn : 0 ≤ S := by
    have hlt := fDiv_PMF_lt_top_of_convexOn_Ici hf_cvx hf1 hpq
    by_contra! hneg
    have h0 : InformationTheory.fDiv (renyiF α) p.toMeasure q.toMeasure = 0 := by
      rw [hfDiv_sum, ENNReal.ofReal_eq_zero]
      exact hneg.le
    have hfDiv_real := fDiv_PMF_eq_ofReal_sum_atZero hf_cvx hf1 p q hpq
    rw [h0, ENNReal.toReal_zero] at hfDiv_real
    have hf0_eq : (InformationTheory.fDivAtZero (renyiF α)).toReal = renyiF α 0 := by
      have ht1 := InformationTheory.tendsto_fDivAtZero hf_ioi
      have ht2 : Tendsto (fun t : ℝ ↦ (renyiF α t : EReal)) (𝓝[>] 0) (𝓝 (renyiF α 0 : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp
          (hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      rw [tendsto_nhds_unique ht1 ht2]
      rfl
    have hsame :
        (∑ y : β, if q y = 0 then 0 else
          if p y = 0 then (q y).toReal * (InformationTheory.fDivAtZero (renyiF α)).toReal
          else (q y).toReal * renyiF α ((p y).toReal / (q y).toReal)) = S := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hqy hpy
      · rfl
      · simp [hpy, hf0_eq]
      · rfl
    linarith
  have hfDiv_toReal :
      (InformationTheory.fDiv (renyiF α) p.toMeasure q.toMeasure).toReal = S := by
    rw [hfDiv_sum, ENNReal.toReal_ofReal hS_nn]
  let F : Finset β := Finset.univ.filter (fun y : β ↦ 0 < q.toMeasure {y})
  have hH_sum : 1 + (α - 1) * S =
      ∑ y ∈ F, (p y).toReal ^ α * (q y).toReal ^ (1 - α) := by
    have hq_sum : (∑ y : β, if q y = 0 then (0 : ℝ) else (q y).toReal) = 1 := by
      rw [← q.sum_toReal_eq_one]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hqy <;> simp [hqy]
    have hlin : 1 + (α - 1) * S =
        ∑ y : β, if q y = 0 then 0 else
          ((q y).toReal + (α - 1) * ((q y).toReal * renyiF α ((p y).toReal / (q y).toReal))) := by
      rw [← hq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hlin, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [PMF.toMeasure_apply_singleton q y (measurableSet_singleton y), pos_iff_ne_zero]
    by_cases hqy : q y = 0
    · simp [hqy]
    · simp only [hqy, eq_true hqy, ↓reduceIte]
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      rw [renyiF_apply, Real.div_rpow ENNReal.toReal_nonneg hq_pos.le]
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
      have hrpow_q : (q y).toReal / (q y).toReal ^ α = (q y).toReal ^ (1 - α) := by
        rw [Real.rpow_sub hq_pos 1 α, Real.rpow_one]
      calc
        (q y).toReal + (α - 1) * ((q y).toReal * (((p y).toReal ^ α / (q y).toReal ^ α - 1) /
            (α - 1)))
          = (q y).toReal * ((p y).toReal ^ α / (q y).toReal ^ α) := by
              field_simp [hne]; ring
        _ = (p y).toReal ^ α * ((q y).toReal / (q y).toReal ^ α) := by ring
        _ = (p y).toReal ^ α * (q y).toReal ^ (1 - α) := by rw [hrpow_q]
  set H : ℝ := ∑ y ∈ F, (p y).toReal ^ α * (q y).toReal ^ (1 - α)
  have hH_pos : 0 < H := by
    have hex : ∃ y₀ : β, 0 < (p y₀).toReal := by
      by_contra! hall
      have hsum0 : ∑ y : β, (p y).toReal ≤ 0 :=
        Finset.sum_nonpos fun y _ ↦ hall y
      linarith [p.sum_toReal_eq_one]
    obtain ⟨y₀, hy₀_pos⟩ := hex
    have hpy₀ : p y₀ ≠ 0 := fun h0 ↦ by simp [h0] at hy₀_pos
    have hqy₀ : q y₀ ≠ 0 := fun h0 ↦ hpy₀ (hpq y₀ h0)
    have hq_pos : 0 < (q y₀).toReal := ENNReal.toReal_pos hqy₀ (q.apply_ne_top y₀)
    have hy₀_mem : y₀ ∈ F := by
      simp [F, pos_iff_ne_zero.mpr hqy₀]
    refine lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos hy₀_pos α) (Real.rpow_pos_of_pos hq_pos (1 - α))) ?_
    exact Finset.single_le_sum
      (fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))) hy₀_mem
  have hhell : InformationTheory.hellingerIntegral α p.toMeasure q.toMeasure =
      ENNReal.ofReal H := by
    rw [InformationTheory.hellingerIntegral_fintype_of_ac hα₀
      (pmf_absolutelyContinuous_of_zero hpq)]
    change (∑ y ∈ F, p.toMeasure {y} ^ α * q.toMeasure {y} ^ (1 - α)) = ENNReal.ofReal H
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hqy_pos : 0 < q y := by
      have hm := (Finset.mem_filter.mp hy).2
      rwa [PMF.toMeasure_apply_singleton q y (measurableSet_singleton y)] at hm
    rw [PMF.toMeasure_apply_singleton p y (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton q y (measurableSet_singleton y),
      ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg α),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hqy_pos.ne' (q.apply_ne_top y)),
      ENNReal.ofReal_toReal (p.apply_ne_top y),
      ENNReal.ofReal_toReal (q.apply_ne_top y)]
  have hval_nn : 0 ≤ variationalGFDiv (renyiG α) (renyiF α) p q :=
    variationalGFDiv_nonneg (isAdmissiblePair_renyi hα₀ hα₁) hpq
  rw [variationalGFDiv_def, hfDiv_toReal, renyiG_apply, hH_sum] at hval_nn ⊢
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα₁, hhell, ENNReal.log_ofReal_of_pos hH_pos,
    ← EReal.coe_mul, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    inv_mul_eq_div, ENNReal.toReal_ofReal hval_nn]

/-- Variational Rényi mutual information representation: for $\alpha \in (0, 1) \cup (1, \infty)$,
`variationalGFInfo (renyiG α) (renyiF α)` equals the Csiszár variational Rényi information
$\inf_{q_Y} \sum_x P(X = x) D_\alpha(p_{Y \mid X = x} \Vert q_Y)$. -/
theorem variationalGFInfo_renyi {Ω α₀ β : Type*} [MeasurableSpace Ω]
    [Fintype α₀] [Fintype β] [MeasurableSpace α₀] [MeasurableSpace β]
    [MeasurableSingletonClass α₀] [MeasurableSingletonClass β]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → α₀) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y) :
    variationalGFInfo (renyiG α) (renyiF α) P X Y hX hY =
      sInf {v : ℝ | ∃ q : PMF β, (∀ y : β, P (Y ⁻¹' {y}) ≠ 0 → q y ≠ 0) ∧
        v = ∑ x : α₀, if hx : P (X ⁻¹' {x}) = 0 then 0 else
          (P (X ⁻¹' {x})).toReal *
            (InformationTheory.renyiDiv (ENNReal.ofReal α)
              (condLawPMF P X Y hX hY x hx).toMeasure q.toMeasure).toReal} := by
  rw [variationalGFInfo_def]
  congr 1
  ext v
  refine exists_congr fun q ↦ and_congr_right fun hq ↦ ?_
  have hsum :
      (∑ x : α₀, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal *
          variationalGFDiv (renyiG α) (renyiF α) (condLawPMF P X Y hX hY x hx) q) =
      ∑ x : α₀, if hx : P (X ⁻¹' {x}) = 0 then 0 else
        (P (X ⁻¹' {x})).toReal *
          (InformationTheory.renyiDiv (ENNReal.ofReal α)
            (condLawPMF P X Y hX hY x hx).toMeasure q.toMeasure).toReal := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [variationalGFDiv_renyi hα₀ hα₁ (condLawPMF_ac_of_dom hX hY hq x hx)]
  rw [hsum]

private noncomputable def zChannelWeight : Bool × Bool → ℝ≥0∞
  | (false, false) => 1 / 2
  | (false, true) => 1 / 4
  | (true, false) => 0
  | (true, true) => 1 / 4

private lemma zChannelWeight_sum : ∑ p : Bool × Bool, zChannelWeight p = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [zChannelWeight, add_zero]
  refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
  rw [ENNReal.toReal_add (by simp) (by simp [ENNReal.add_eq_top]),
    ENNReal.toReal_add (by simp) (by simp)]
  simp [div_eq_mul_inv]
  norm_num

private noncomputable def zChannelPMF : PMF (Bool × Bool) :=
  PMF.ofFintype zChannelWeight zChannelWeight_sum

private lemma isAdmissiblePair_id_chiSq :
    IsAdmissiblePair (fun x : ℝ ↦ x) (fun x : ℝ ↦ (x - 1) ^ 2) := by
  rw [isAdmissiblePair_iff]
  have hcvx : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (x - 1) ^ 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff :
        a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 = a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  refine ⟨hcvx, by norm_num, rfl, monotone_id.monotoneOn _, fun x hx ↦ ?_⟩
  exact (mem_fDivDomain_iff.mp hx).1

/-- Asymmetry of variational $(G, f)$-mutual information: there exist an admissible pair $(G, f)$,
a probability space $(\Omega, P)$, and binary random variables $X, Y$ such that
$I_{G,f}(X; Y) \neq I_{G,f}(Y; X)$. -/
theorem exists_variationalGFInfo_ne_symm :
    ∃ (G f : ℝ → ℝ) (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X Y : Bool × Bool → Bool) (hX : Measurable X) (hY : Measurable Y),
      IsAdmissiblePair G f ∧
        variationalGFInfo G f P X Y hX hY ≠ variationalGFInfo G f P Y X hY hX := by
  let G : ℝ → ℝ := fun x ↦ x
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let P : Measure (Bool × Bool) := zChannelPMF.toMeasure
  have hP_prob : IsProbabilityMeasure P := inferInstance
  refine ⟨G, f, P, hP_prob, Prod.fst, Prod.snd, measurable_fst, measurable_snd,
    isAdmissiblePair_id_chiSq, ?_⟩
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    isAdmissiblePair_id_chiSq.convexOn.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf1 : f 1 = 0 := by simp [f]
  have hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0 :=
    (continuous_id.sub continuous_const |>.pow 2).continuousWithinAt
  have hP_single : ∀ a b : Bool, P {(a, b)} = zChannelWeight (a, b) := fun a b ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  have hX_false : P (Prod.fst ⁻¹' {false}) = 3 / 4 := by
    have hset : (Prod.fst ⁻¹' ({false} : Set Bool) : Set (Bool × Bool)) =
        ({(false, false), (false, true)} : Finset (Bool × Bool)) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hset, ← sum_measure_singleton, Finset.sum_pair (by decide), hP_single, hP_single]
    simp only [zChannelWeight]
    refine (ENNReal.toReal_eq_toReal_iff'
      (by simp [ENNReal.add_eq_top]) (by simp [ENNReal.div_eq_top])).mp ?_
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp [div_eq_mul_inv]
    norm_num
  have hX_true : P (Prod.fst ⁻¹' {true}) = 1 / 4 := by
    have hset : (Prod.fst ⁻¹' ({true} : Set Bool) : Set (Bool × Bool)) =
        ({(true, false), (true, true)} : Finset (Bool × Bool)) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hset, ← sum_measure_singleton, Finset.sum_pair (by decide), hP_single, hP_single]
    simp [zChannelWeight]
  have hY_false : P (Prod.snd ⁻¹' {false}) = 1 / 2 := by
    have hset : (Prod.snd ⁻¹' ({false} : Set Bool) : Set (Bool × Bool)) =
        ({(false, false), (true, false)} : Finset (Bool × Bool)) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hset, ← sum_measure_singleton, Finset.sum_pair (by decide), hP_single, hP_single]
    simp [zChannelWeight]
  have hY_true : P (Prod.snd ⁻¹' {true}) = 1 / 2 := by
    have hset : (Prod.snd ⁻¹' ({true} : Set Bool) : Set (Bool × Bool)) =
        ({(false, true), (true, true)} : Finset (Bool × Bool)) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hset, ← sum_measure_singleton, Finset.sum_pair (by decide), hP_single, hP_single]
    simp only [zChannelWeight]
    refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp [div_eq_mul_inv]
    norm_num
  have h_inter : ∀ a b : Bool,
      P (Prod.fst ⁻¹' {a} ∩ Prod.snd ⁻¹' {b}) = zChannelWeight (a, b) := by
    intro a b
    have hset : (Prod.fst ⁻¹' {a} ∩ Prod.snd ⁻¹' {b} : Set (Bool × Bool)) = {(a, b)} := by
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [hset, hP_single]
  have h_inter_symm : ∀ b a : Bool,
      P (Prod.snd ⁻¹' {b} ∩ Prod.fst ⁻¹' {a}) = zChannelWeight (a, b) := by
    intro b a
    rw [Set.inter_comm, h_inter]
  have hfDiv_eval : ∀ (p q : PMF Bool) (hpq : ∀ z, q z = 0 → p z = 0)
      (hqf : q false ≠ 0) (hqt : q true ≠ 0),
      variationalGFDiv G f p q =
        (q true).toReal * ((p true).toReal / (q true).toReal - 1) ^ 2 +
          (q false).toReal * ((p false).toReal / (q false).toReal - 1) ^ 2 := by
    intro p q hpq hqf hqt
    have hsum := InformationTheory.fDiv_PMF_eq_ofReal_sum hf_ioi hf1 hf_cont0 p q hpq
    have hnn : 0 ≤ ∑ z : Bool, if q z = 0 then 0 else
        (q z).toReal * f ((p z).toReal / (q z).toReal) := by
      refine Finset.sum_nonneg fun z _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    rw [variationalGFDiv_def, hsum, ENNReal.toReal_ofReal hnn, Fintype.sum_bool]
    simp [G, f, hqf, hqt]
  have hXY_ge : (1 : ℝ) / 3 ≤
      variationalGFInfo G f P Prod.fst Prod.snd measurable_fst measurable_snd := by
    rw [variationalGFInfo_def]
    let q₀ : PMF Bool := (P.map Prod.snd).toPMF
    have hq₀ : ∀ y : Bool, P (Prod.snd ⁻¹' {y}) ≠ 0 → q₀ y ≠ 0 := by
      intro y hy
      rwa [Measure.toPMF_apply, Measure.map_apply measurable_snd (measurableSet_singleton y)]
    refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ ?_
    rintro v ⟨q, hq, rfl⟩
    have hqf : q false ≠ 0 := hq false (by rw [hY_false]; norm_num)
    have hqt : q true ≠ 0 := hq true (by rw [hY_true]; norm_num)
    have hXf_ne : P (Prod.fst ⁻¹' {false}) ≠ 0 := by rw [hX_false]; norm_num
    have hXt_ne : P (Prod.fst ⁻¹' {true}) ≠ 0 := by rw [hX_true]; norm_num
    rw [Fintype.sum_bool, dite_eq_right hXt_ne, dite_eq_right hXf_ne,
      hfDiv_eval _ q (condLawPMF_ac_of_dom measurable_fst measurable_snd hq true hXt_ne) hqf hqt,
      hfDiv_eval _ q (condLawPMF_ac_of_dom measurable_fst measurable_snd hq false hXf_ne) hqf hqt]
    have hct_t : (condLawPMF P Prod.fst Prod.snd measurable_fst measurable_snd
        true hXt_ne true).toReal = 1 := by
      rw [condLawPMF_apply, h_inter, hX_true]
      simp [zChannelWeight]
    have hct_f : (condLawPMF P Prod.fst Prod.snd measurable_fst measurable_snd
        true hXt_ne false).toReal = 0 := by
      rw [condLawPMF_apply, h_inter]
      simp [zChannelWeight]
    have hcf_t : (condLawPMF P Prod.fst Prod.snd measurable_fst measurable_snd
        false hXf_ne true).toReal = 1 / 3 := by
      rw [condLawPMF_apply, h_inter, hX_false, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [zChannelWeight]
      norm_num
    have hcf_f : (condLawPMF P Prod.fst Prod.snd measurable_fst measurable_snd
        false hXf_ne false).toReal = 2 / 3 := by
      rw [condLawPMF_apply, h_inter, hX_false, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [zChannelWeight]
      norm_num
    have hXt_real : (P (Prod.fst ⁻¹' {true})).toReal = 1 / 4 := by rw [hX_true]; norm_num
    have hXf_real : (P (Prod.fst ⁻¹' {false})).toReal = 3 / 4 := by rw [hX_false]; norm_num
    rw [hct_t, hct_f, hcf_t, hcf_f, hXt_real, hXf_real]
    set a : ℝ := (q true).toReal
    set b : ℝ := (q false).toReal
    have ha : 0 < a := ENNReal.toReal_pos hqt (q.apply_ne_top true)
    have hb : 0 < b := ENNReal.toReal_pos hqf (q.apply_ne_top false)
    have hab : a + b = 1 := by
      have h1 := q.sum_toReal_eq_one
      rwa [Fintype.sum_bool] at h1
    have hpos_ab : 0 < 3 * a * b := by positivity
    suffices hmul : 0 ≤
        (1 / 4 * (a * (1 / a - 1) ^ 2 + b * (0 / b - 1) ^ 2) +
          3 / 4 * (a * (1 / 3 / a - 1) ^ 2 + b * (2 / 3 / b - 1) ^ 2) - 1 / 3) * (3 * a * b) by
      have hnn := nonneg_of_mul_nonneg_left hmul hpos_ab
      linarith
    have hpoly :
        (1 / 4 * (a * (1 / a - 1) ^ 2 + b * (0 / b - 1) ^ 2) +
          3 / 4 * (a * (1 / 3 / a - 1) ^ 2 + b * (2 / 3 / b - 1) ^ 2) - 1 / 3) * (3 * a * b) =
        (a + b) + 3 * a * b * (a + b) - 7 * a * b := by
      field_simp [ha.ne', hb.ne']
      ring
    have hsq : (1 : ℝ) + 3 * a * b * 1 - 7 * a * b = (a - b) ^ 2 := by
      calc
        (1 : ℝ) + 3 * a * b * 1 - 7 * a * b = 1 ^ 2 - 4 * a * b := by ring
        _ = (a + b) ^ 2 - 4 * a * b := by rw [hab]
        _ = (a - b) ^ 2 := by ring
    rw [hpoly, hab, hsq]
    exact sq_nonneg (a - b)
  have hYX_le :
      variationalGFInfo G f P Prod.snd Prod.fst measurable_snd measurable_fst ≤ 5 / 16 := by
    let qXWeight : Bool → ℝ≥0∞ := fun b ↦ if b then 1 / 3 else 2 / 3
    have hqX_sum : ∑ b : Bool, qXWeight b = 1 := by
      rw [Fintype.sum_bool]
      simp only [qXWeight, ↓reduceIte, Bool.false_eq_true]
      refine (ENNReal.toReal_eq_toReal_iff'
        (by simp [ENNReal.add_eq_top, ENNReal.div_eq_top]) (by simp)).mp ?_
      rw [ENNReal.toReal_add (by simp) (by simp [ENNReal.div_eq_top])]
      simp [div_eq_mul_inv]
      norm_num
    let qX : PMF Bool := PMF.ofFintype qXWeight hqX_sum
    have hqX_t : qX true = 1 / 3 := by simp [qX, qXWeight]
    have hqX_f : qX false = 2 / 3 := by simp [qX, qXWeight]
    have hqX_dom : ∀ x : Bool, P (Prod.fst ⁻¹' {x}) ≠ 0 → qX x ≠ 0 := by
      intro x _
      cases x
      · rw [hqX_f]; norm_num
      · rw [hqX_t]; norm_num
    have hle := variationalGFInfo_le_sum isAdmissiblePair_id_chiSq
      measurable_snd measurable_fst qX hqX_dom
    have hYf_ne : P (Prod.snd ⁻¹' {false}) ≠ 0 := by rw [hY_false]; norm_num
    have hYt_ne : P (Prod.snd ⁻¹' {true}) ≠ 0 := by rw [hY_true]; norm_num
    have hqXf_ne : qX false ≠ 0 := by rw [hqX_f]; norm_num
    have hqXt_ne : qX true ≠ 0 := by rw [hqX_t]; norm_num
    rw [Fintype.sum_bool, dite_eq_right hYt_ne, dite_eq_right hYf_ne,
      hfDiv_eval _ qX (condLawPMF_ac_of_dom measurable_snd measurable_fst hqX_dom true hYt_ne)
        hqXf_ne hqXt_ne,
      hfDiv_eval _ qX (condLawPMF_ac_of_dom measurable_snd measurable_fst hqX_dom false hYf_ne)
        hqXf_ne hqXt_ne] at hle
    have hdt_t : (condLawPMF P Prod.snd Prod.fst measurable_snd measurable_fst
        true hYt_ne true).toReal = 1 / 2 := by
      rw [condLawPMF_apply, h_inter_symm, hY_true, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [zChannelWeight]
      norm_num
    have hdt_f : (condLawPMF P Prod.snd Prod.fst measurable_snd measurable_fst
        true hYt_ne false).toReal = 1 / 2 := by
      rw [condLawPMF_apply, h_inter_symm, hY_true, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [zChannelWeight]
      norm_num
    have hdf_t : (condLawPMF P Prod.snd Prod.fst measurable_snd measurable_fst
        false hYf_ne true).toReal = 0 := by
      rw [condLawPMF_apply, h_inter_symm]
      simp [zChannelWeight]
    have hdf_f : (condLawPMF P Prod.snd Prod.fst measurable_snd measurable_fst
        false hYf_ne false).toReal = 1 := by
      rw [condLawPMF_apply, h_inter_symm, hY_false, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [zChannelWeight]
      norm_num
    have hYt_real : (P (Prod.snd ⁻¹' {true})).toReal = 1 / 2 := by rw [hY_true]; norm_num
    have hYf_real : (P (Prod.snd ⁻¹' {false})).toReal = 1 / 2 := by rw [hY_false]; norm_num
    have hqXt_real : (qX true).toReal = 1 / 3 := by rw [hqX_t]; norm_num
    have hqXf_real : (qX false).toReal = 2 / 3 := by rw [hqX_f]; norm_num
    rw [hdt_t, hdt_f, hdf_t, hdf_f, hYt_real, hYf_real, hqXt_real, hqXf_real] at hle
    linarith
  linarith

end SpecializationsAndAsymmetry

end Papers.arxiv_2610_21231
