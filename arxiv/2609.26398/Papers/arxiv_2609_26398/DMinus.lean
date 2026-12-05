module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Müller, "Weighted universal
   Value-at-Risk Superadditivity for discrete distributions", arXiv:2609.26398,
   https://arxiv.org/abs/2609.26398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_26398.Defs

import PaperLib.Probability.Coupling.StochasticOrder
import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# The Negative-Diversification Class $\mathcal{D}^-$, Binary Reduction, and Cauchy Witness

This module formalizes the negative-diversification distribution class $\mathcal{D}^-$, its
canonical product-space and two-variable characterizations, the Value-at-Risk identity for
identically distributed portfolios, and sharpness and non-vacuity witnesses from Alfred Müller,
*"Weighted universal Value-at-Risk Superadditivity for discrete distributions"*
(`arXiv:2609.26398`), proved under standard Lean axioms:

1. **The negative-diversification class $\mathcal{D}^-$**:
   `dMinus` as a subset of cumulative distribution functions `F : ℝ → ℝ` (`ProbabilityTheory.IsCdf`)
   whose independent identically distributed copies satisfy
   $X_{i_0} \le_{\mathrm{st}} \sum_{i=1}^n \theta_i X_i$ for all $\theta \in \Delta_n$, together
   with random-variable membership `InDMinus`, almost-everywhere congruence, and law invariance
   under `ProbabilityTheory.IdentDistrib`.
2. **Product-space, universe-polymorphic, binary, and Value-at-Risk characterizations**:
   `mem_dMinus_iff_pi`, universe-polymorphic elimination `stochasticallyLe_sum_of_mem_dMinus` and
   `inDMinus_elim`, `mem_dMinus_iff_forall_iid`, the two-variable (`n = 2`) equivalence
   `mem_dMinus_iff_pair` proved by induction on `n` via convolution closure of first-order
   stochastic dominance, two-variable elimination `InDMinus.stochasticallyLe_pair`, the
   identically-distributed Value-at-Risk identity `sum_rvValueAtRisk_mul_eq_of_identDistrib`, and
   fixed-dimension (`2 ≤ n`) i.i.d. characterizations `inDMinus_iff_stochasticallyLe_sum_of_iid` and
   `inDMinus_iff_rvValueAtRisk_sum_le_of_iid`.
3. **Degenerate discrete and continuous infinite-mean Cauchy witnesses**:
   `mem_dMinus_cdf_dirac` and `inDMinus_const` (witnessing sharpness of non-degeneracy for discrete
   distributions), and `mem_dMinus_cdf_cauchyMeasure`, `inDMinus_of_hasLaw_cauchyMeasure`, and
   `exists_nondegenerate_not_integrable_inDMinus` showing that every Cauchy law belongs to
   $\mathcal{D}^-$ and furnishing a continuous, non-degenerate, non-integrable member of
   $\mathcal{D}^-$.

## Main declarations

* `Papers.«arxiv-2609.26398».dMinus`,
  `Papers.«arxiv-2609.26398».mem_dMinus_iff`,
  `Papers.«arxiv-2609.26398».isCdf_of_mem_dMinus`,
  `Papers.«arxiv-2609.26398».InDMinus`,
  `Papers.«arxiv-2609.26398».inDMinus_iff`.
* `Papers.«arxiv-2609.26398».mem_dMinus_iff_pi`,
  `Papers.«arxiv-2609.26398».stochasticallyLe_sum_of_mem_dMinus`,
  `Papers.«arxiv-2609.26398».mem_dMinus_iff_forall_iid`,
  `Papers.«arxiv-2609.26398».inDMinus_elim`.
* `Papers.«arxiv-2609.26398».mem_dMinus_iff_pair`,
  `Papers.«arxiv-2609.26398».cdf_mem_dMinus_iff_pair`,
  `Papers.«arxiv-2609.26398».InDMinus.stochasticallyLe_pair`,
  `Papers.«arxiv-2609.26398».sum_rvValueAtRisk_mul_eq_of_identDistrib`,
  `Papers.«arxiv-2609.26398».inDMinus_iff_rvValueAtRisk_sum_le_of_iid`.
* `Papers.«arxiv-2609.26398».mem_dMinus_cdf_dirac`,
  `Papers.«arxiv-2609.26398».inDMinus_const`,
  `Papers.«arxiv-2609.26398».mem_dMinus_cdf_cauchyMeasure`,
  `Papers.«arxiv-2609.26398».inDMinus_of_hasLaw_cauchyMeasure`,
  `Papers.«arxiv-2609.26398».exists_nondegenerate_not_integrable_inDMinus`.

## Source correspondence

* Section 1, introductory discussion of Cauchy distributions in $\mathcal{D}^-$
  (`inf-mean-discrete-arxiv.tex`, lines 137–148):
  `hasLaw_convex_comb_cauchyMeasure`, `mem_dMinus_cdf_cauchyMeasure`,
  `inDMinus_of_hasLaw_cauchyMeasure`, `not_isDiscreteRV_id_cauchyMeasure`,
  `exists_nondegenerate_not_integrable_inDMinus`.
* Section 2, Definition 2.2 (`\label{def-d}`, lines 209–215):
  `dMinus`, `InDMinus`, `mem_dMinus_iff_pi`, `stochasticallyLe_sum_of_mem_dMinus`,
  `mem_dMinus_iff_forall_iid`, `inDMinus_elim`, `mem_dMinus_iff_pair`,
  `InDMinus.stochasticallyLe_pair`, `mem_dMinus_cdf_dirac`, `inDMinus_const`.
* Section 2, identically distributed $\mathrm{VaR}$ identity and i.i.d. equivalence
  (`inf-mean-discrete-arxiv.tex`, lines 219–224):
  `sum_rvValueAtRisk_mul_eq_of_identDistrib`,
  `inDMinus_iff_stochasticallyLe_sum_of_iid`,
  `inDMinus_iff_rvValueAtRisk_sum_le_of_iid`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_26398

/-! ### 1. The Negative-Diversification Class $\mathcal{D}^-$ -/

section Definition

/-- The negative-diversification class $\mathcal{D}^-$ of cumulative distribution functions
`F : ℝ → ℝ`: `F` satisfies `ProbabilityTheory.IsCdf F` and for every `n : ℕ`, weight vector
`θ ∈ simplex n`, probability space `(Ω, P)`, mutually independent family `X : Fin n → Ω → ℝ` of
`P`-almost everywhere measurable random variables with common cumulative distribution function `F`,
and coordinate `i₀ : Fin n`, `X i₀` is dominated in the usual stochastic order by
`∑ i, θ i * X i`. -/
def dMinus : Set (ℝ → ℝ) :=
  {F | ProbabilityTheory.IsCdf F ∧
    ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → ℝ),
        (∀ i, AEMeasurable (X i) P) →
        ProbabilityTheory.iIndepFun X P →
        (∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) →
        ∀ i₀ : Fin n,
          StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω)}

/-- Definitional unfolding of `dMinus`. -/
theorem dMinus_def :
    dMinus =
      {F | ProbabilityTheory.IsCdf F ∧
        ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : Fin n → Ω → ℝ),
            (∀ i, AEMeasurable (X i) P) →
            ProbabilityTheory.iIndepFun X P →
            (∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) →
            ∀ i₀ : Fin n,
              StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω)} := by rfl

/-- Membership characterization of `dMinus`. -/
@[simp, grind =]
theorem mem_dMinus_iff {F : ℝ → ℝ} :
    F ∈ dMinus ↔
      ProbabilityTheory.IsCdf F ∧
        ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : Fin n → Ω → ℝ),
            (∀ i, AEMeasurable (X i) P) →
            ProbabilityTheory.iIndepFun X P →
            (∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) →
            ∀ i₀ : Fin n,
              StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) := by rfl

/-- Every member of `dMinus` is a cumulative distribution function (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_of_mem_dMinus {F : ℝ → ℝ} (hF : F ∈ dMinus) : ProbabilityTheory.IsCdf F :=
  (mem_dMinus_iff.mp hF).1

/-- Membership of a real-valued random variable `X : Ω → ℝ` under a measure `P` in the
negative-diversification class $\mathcal{D}^-$, defined by `F_X ∈ dMinus`. -/
def InDMinus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ProbabilityTheory.sublevelCdf P X ∈ dMinus

/-- Definitional unfolding of `InDMinus`. -/
theorem inDMinus_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    InDMinus P X = (ProbabilityTheory.sublevelCdf P X ∈ dMinus) := by rfl

/-- Logical characterization of `InDMinus`. -/
@[simp, grind =]
theorem inDMinus_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} :
    InDMinus P X ↔ ProbabilityTheory.sublevelCdf P X ∈ dMinus := by rfl

section RandomVariableAPI

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- If `InDMinus P X` holds, then `ProbabilityTheory.sublevelCdf P X` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem InDMinus.isCdf_sublevelCdf {P : Measure Ω} {X : Ω → ℝ} (h : InDMinus P X) :
    ProbabilityTheory.IsCdf (ProbabilityTheory.sublevelCdf P X) :=
  isCdf_of_mem_dMinus (inDMinus_iff.mp h)

private theorem sublevelCdf_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    ProbabilityTheory.sublevelCdf P X = ProbabilityTheory.sublevelCdf P Y := by
  ext z
  simp only [ProbabilityTheory.sublevelCdf_apply]
  exact measureReal_congr (hXY.mono fun _ hω ↦ by simp [hω])

/-- Almost-everywhere congruence of `InDMinus`. -/
theorem InDMinus.congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    InDMinus P X ↔ InDMinus P Y := by
  simp only [inDMinus_iff, sublevelCdf_congr_ae hXY]

/-- Alias for `InDMinus.congr_ae`. -/
theorem inDMinus_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    InDMinus P X ↔ InDMinus P Y :=
  InDMinus.congr_ae hXY

/-- Directional transfer of `InDMinus` across `P`-almost-everywhere equality. -/
theorem InDMinus.congr {P : Measure Ω} {X Y : Ω → ℝ} (h : InDMinus P X) (hXY : X =ᵐ[P] Y) :
    InDMinus P Y :=
  (InDMinus.congr_ae hXY).mp h

/-- Law invariance of `InDMinus` under `ProbabilityTheory.IdentDistrib`. -/
theorem InDMinus.of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) (h : InDMinus P X) : InDMinus Q Y := by
  simpa only [inDMinus_iff, sublevelCdf_eq_of_identDistrib hXY] using h

/-- Equivalence of `InDMinus` across identically distributed random variables. -/
theorem inDMinus_iff_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) : InDMinus P X ↔ InDMinus Q Y :=
  ⟨InDMinus.of_identDistrib hXY, InDMinus.of_identDistrib hXY.symm⟩

/-- On a probability space, an almost everywhere measurable random variable `X` satisfies
`InDMinus P X` if and only if `ProbabilityTheory.cdf (P.map X)` belongs to `dMinus`. -/
theorem inDMinus_iff_cdf_map_mem {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) :
    InDMinus P X ↔ (ProbabilityTheory.cdf (P.map X) : ℝ → ℝ) ∈ dMinus := by
  rw [inDMinus_iff, funext (ProbabilityTheory.sublevelCdf_eq_cdf_map hX)]

/-- For a Borel probability measure `μ` on `ℝ`, `InDMinus μ id` holds if and only if
`ProbabilityTheory.cdf μ` belongs to `dMinus`. -/
theorem inDMinus_id_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    InDMinus μ id ↔ (ProbabilityTheory.cdf μ : ℝ → ℝ) ∈ dMinus := by
  rw [inDMinus_iff, funext (ProbabilityTheory.sublevelCdf_id μ)]

end RandomVariableAPI

end Definition

/-! ### 2. Canonical Product-Space and Universe-Polymorphic Characterizations -/

section ProductSpaceCharacterization

private theorem stieltjes_measure_eq_of_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hF : ProbabilityTheory.IsCdf (ProbabilityTheory.cdf μ)) :
    hF.toStieltjesFunction.measure = μ := by
  let _ : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  apply Measure.eq_of_cdf
  ext x
  exact congrFun hF.cdf_measure x

private theorem map_eq_stieltjes_measure_of_sublevelCdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (hcdf : ProbabilityTheory.sublevelCdf P Y = F) :
    P.map Y = hF.toStieltjesFunction.measure := by
  let _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  let _ : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  apply Measure.eq_of_cdf
  ext x
  rw [← ProbabilityTheory.sublevelCdf_eq_cdf_map hY x, hcdf, congrFun hF.cdf_measure x]

private theorem map_fun_eq_pi_stieltjes_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (hind : ProbabilityTheory.iIndepFun X P) {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hcdf : ∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) :
    P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : Fin n ↦ hF.toStieltjesFunction.measure) := by
  rw [hind.map_fun_eq_pi_map hX]
  congr 1
  ext i : 1
  exact map_eq_stieltjes_measure_of_sublevelCdf_eq (hX i) hF (hcdf i)

private theorem map_weighted_sum_eq_pi_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hind : ProbabilityTheory.iIndepFun X P) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (hcdf : ∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) :
    P.map (fun ω ↦ ∑ i, θ i * X i ω) =
      (Measure.pi fun _ : Fin n ↦ hF.toStieltjesFunction.measure).map
        (fun x : Fin n → ℝ ↦ ∑ i, θ i * x i) := by
  let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i, θ i * x i
  have hS : Measurable S := by fun_prop
  have hcomp : (fun ω ↦ ∑ i, θ i * X i ω) = S ∘ fun ω i ↦ X i ω := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable (.of_eval hX),
    map_fun_eq_pi_stieltjes_measure hX hind hF hcdf]

private theorem sublevelCdf_pi_eval_eq {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) (n : ℕ)
    (i : Fin n) :
    ProbabilityTheory.sublevelCdf
      (Measure.pi fun _ : Fin n ↦ hF.toStieltjesFunction.measure) (fun x ↦ x i) = F := by
  let μ := hF.toStieltjesFunction.measure
  let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  ext z
  rw [ProbabilityTheory.sublevelCdf_eq_cdf_map (measurable_pi_apply i).aemeasurable z,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq,
    congrFun hF.cdf_measure z]

private theorem stochasticallyLe_weighted_sum_iff_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hind : ProbabilityTheory.iIndepFun X P) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (hcdf : ∀ i, ProbabilityTheory.sublevelCdf P (X i) = F)
    (i₀ : Fin n) :
    StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) ↔
      let P_pi := Measure.pi (fun _ : Fin n ↦ hF.toStieltjesFunction.measure)
      StochasticallyLe P_pi P_pi (fun x ↦ x i₀) (fun x ↦ ∑ i, θ i * x i) := by
  let μ := hF.toStieltjesFunction.measure
  let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  let P_pi := Measure.pi (fun _ : Fin n ↦ μ)
  have hid_coord : ProbabilityTheory.IdentDistrib (X i₀) (fun x : Fin n → ℝ ↦ x i₀) P P_pi :=
    ⟨hX i₀, (measurable_pi_apply i₀).aemeasurable,
      (map_eq_stieltjes_measure_of_sublevelCdf_eq (hX i₀) hF (hcdf i₀)).trans
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i₀).map_eq.symm⟩
  have hm_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, θ i * x i) := by fun_prop
  have hid_sum : ProbabilityTheory.IdentDistrib (fun ω ↦ ∑ i, θ i * X i ω)
      (fun x : Fin n → ℝ ↦ ∑ i, θ i * x i) P P_pi :=
    ⟨Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).const_mul (θ i),
      hm_sum.aemeasurable, map_weighted_sum_eq_pi_map θ hX hind hF hcdf⟩
  exact stochasticallyLe_congr_identDistrib hid_coord hid_sum

/-- Canonical product-space characterization of `dMinus`: `F ∈ dMinus` holds if and only if `F` is
a cumulative distribution function and on every finite product space
`Measure.pi (fun _ : Fin n ↦ hF.toStieltjesFunction.measure)`, each coordinate `x ↦ x i₀` is
stochastically dominated by `x ↦ ∑ i, θ i * x i` for all `θ ∈ simplex n`. -/
theorem mem_dMinus_iff_pi {F : ℝ → ℝ} :
    F ∈ dMinus ↔
      ∃ hF : ProbabilityTheory.IsCdf F,
        ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
          ∀ i₀ : Fin n,
            let P_pi := Measure.pi (fun _ : Fin n ↦ hF.toStieltjesFunction.measure)
            StochasticallyLe P_pi P_pi (fun x ↦ x i₀) (fun x ↦ ∑ i, θ i * x i) := by
  rw [mem_dMinus_iff]
  refine ⟨fun ⟨hF, hall⟩ ↦ ⟨hF, fun n θ hθ i₀ ↦ ?_⟩,
    fun ⟨hF, hpi⟩ ↦ ⟨hF, fun n θ hθ {Ω} _ P _ X hX hind hcdf i₀ ↦ ?_⟩⟩
  · let μ := hF.toStieltjesFunction.measure
    let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
    have hind_pi : ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
        (Measure.pi fun _ : Fin n ↦ μ) :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hall n θ hθ (Measure.pi fun _ : Fin n ↦ μ) (fun i x ↦ x i)
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hind_pi (sublevelCdf_pi_eval_eq hF n) i₀
  · exact (stochasticallyLe_weighted_sum_iff_pi θ hX hind hF hcdf i₀).mpr (hpi n θ hθ i₀)

/-- Product-space characterization of `(ProbabilityTheory.cdf μ : ℝ → ℝ) ∈ dMinus` directly in
terms of `Measure.pi (fun _ : Fin n ↦ μ)` for a Borel probability measure `μ` on `ℝ`. -/
theorem cdf_mem_dMinus_iff_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (ProbabilityTheory.cdf μ : ℝ → ℝ) ∈ dMinus ↔
      ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
        ∀ i₀ : Fin n,
          StochasticallyLe (Measure.pi fun _ : Fin n ↦ μ)
            (Measure.pi fun _ : Fin n ↦ μ)
            (fun x ↦ x i₀) (fun x ↦ ∑ i, θ i * x i) := by
  rw [mem_dMinus_iff_pi]
  refine ⟨fun ⟨hF, hpi⟩ n θ hθ i₀ ↦ ?_,
    fun hpi ↦ ⟨ProbabilityTheory.isCdf_cdf μ, fun n θ hθ i₀ ↦ ?_⟩⟩
  · simpa only [stieltjes_measure_eq_of_cdf μ hF] using hpi n θ hθ i₀
  · simpa only [stieltjes_measure_eq_of_cdf μ (ProbabilityTheory.isCdf_cdf μ)] using
      hpi n θ hθ i₀

/-- Universe-polymorphic elimination for `dMinus`: if `F ∈ dMinus`, then on any probability space
`(Ω, P)` in an arbitrary universe, every independent family `X : Fin n → Ω → ℝ` of `P`-almost
everywhere measurable random variables with common cumulative distribution function `F` satisfies
`StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω)` for all `θ ∈ simplex n`. -/
theorem stochasticallyLe_sum_of_mem_dMinus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hd : F ∈ dMinus) {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ simplex n) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    (hind : ProbabilityTheory.iIndepFun X P)
    (hcdf : ∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) (i₀ : Fin n) :
    StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) := by
  obtain ⟨hF, hpi⟩ := mem_dMinus_iff_pi.mp hd
  exact (stochasticallyLe_weighted_sum_iff_pi θ hX hind hF hcdf i₀).mpr (hpi n θ hθ i₀)

private structure LiftPi.{u} (n : ℕ) : Type u where
  pad : PUnit.{u + 1}
  coords : Fin n → ℝ

private instance instMeasurableSpaceLiftPi.{u} {n : ℕ} : MeasurableSpace (LiftPi.{u} n) :=
  MeasurableSpace.comap LiftPi.coords inferInstance

/-- Universe-polymorphic characterization of `dMinus` quantifying over probability spaces
`(Ω, P)` in an arbitrary fixed universe `u`. -/
theorem mem_dMinus_iff_forall_iid.{u} {F : ℝ → ℝ} :
    F ∈ dMinus ↔
      ProbabilityTheory.IsCdf F ∧
        ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : Fin n → Ω → ℝ),
            (∀ i, AEMeasurable (X i) P) →
            ProbabilityTheory.iIndepFun X P →
            (∀ i, ProbabilityTheory.sublevelCdf P (X i) = F) →
            ∀ i₀ : Fin n,
              StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) := by
  refine ⟨fun hd ↦ ⟨isCdf_of_mem_dMinus hd, fun n θ hθ {Ω} _ P _ X hX hind hcdf i₀ ↦
    stochasticallyLe_sum_of_mem_dMinus P hd hθ hX hind hcdf i₀⟩, fun ⟨hF, hall⟩ ↦ ?_⟩
  rw [mem_dMinus_iff_pi]
  refine ⟨hF, fun n θ hθ i₀ ↦ ?_⟩
  let μ := hF.toStieltjesFunction.measure
  let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  let up : (Fin n → ℝ) → LiftPi.{u} n := fun x ↦ ⟨PUnit.unit, x⟩
  have hdown : Measurable (LiftPi.coords : LiftPi.{u} n → Fin n → ℝ) :=
    comap_measurable LiftPi.coords
  have hup : Measurable up := fun _ ⟨_, ht, hpre⟩ ↦ hpre ▸ ht
  let P_u : Measure (LiftPi.{u} n) := (Measure.pi fun _ : Fin n ↦ μ).map up
  let _ : IsProbabilityMeasure P_u :=
    (Measure.isProbabilityMeasure_map_iff hup.aemeasurable).mpr inferInstance
  have hmap_down : P_u.map LiftPi.coords = Measure.pi (fun _ : Fin n ↦ μ) :=
    (Measure.map_map hdown hup).trans Measure.map_id
  let X_u : Fin n → LiftPi.{u} n → ℝ := fun i ω ↦ ω.coords i
  have hX_u : ∀ i, AEMeasurable (X_u i) P_u :=
    fun i ↦ ((measurable_pi_apply i).comp hdown).aemeasurable
  have hmap_coord : ∀ i, P_u.map (X_u i) = μ := fun i ↦ by
    have hcomp : X_u i = (fun x : Fin n → ℝ ↦ x i) ∘ LiftPi.coords := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hdown, hmap_down]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  have hind_u : ProbabilityTheory.iIndepFun X_u P_u := by
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hX_u).mpr ?_
    change P_u.map LiftPi.coords = _
    rw [hmap_down]
    congr 1
    ext i : 1
    exact (hmap_coord i).symm
  have hcdf_u : ∀ i, ProbabilityTheory.sublevelCdf P_u (X_u i) = F := fun i ↦ by
    ext z
    rw [ProbabilityTheory.sublevelCdf_eq_cdf_map (hX_u i) z, hmap_coord i,
      congrFun hF.cdf_measure z]
  exact (stochasticallyLe_weighted_sum_iff_pi θ hX_u hind_u hF hcdf_u i₀).mp
    (hall n θ hθ P_u X_u hX_u hind_u hcdf_u i₀)

/-- Universe-polymorphic elimination for `InDMinus`: if `InDMinus P (X i₀)` holds for an
independent identically distributed family `X : Fin n → Ω → ℝ` on `(Ω, P)`, then
`StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω)` holds for every `θ ∈ simplex n`. -/
theorem inDMinus_elim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) {X : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X P) {i₀ : Fin n} (hd : InDMinus P (X i₀))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) :=
  stochasticallyLe_sum_of_mem_dMinus P (inDMinus_iff.mp hd) hθ
    (fun i ↦ (hid i).aemeasurable_fst) hind (fun i ↦ sublevelCdf_eq_of_identDistrib (hid i)) i₀

/-- Dot-notation alias for `inDMinus_elim`. -/
theorem InDMinus.stochasticallyLe_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {i₀ : Fin n} (hd : InDMinus P (X i₀))
    {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) (hind : ProbabilityTheory.iIndepFun X P)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) :=
  inDMinus_elim hθ hind hd hid

/-- Equal-weight portfolio specialization: if `InDMinus P (X i₀)` holds for an i.i.d. family
`X : Fin n → Ω → ℝ` with `1 ≤ n`, then `X i₀` is stochastically dominated by the sample average
`∑ i, n⁻¹ * X i`. -/
theorem InDMinus.stochasticallyLe_uniform_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {i₀ : Fin n}
    (hd : InDMinus P (X i₀)) (hind : ProbabilityTheory.iIndepFun X P)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, (n : ℝ)⁻¹ * X i ω) := by
  simpa only [uniformWeight_apply] using
    hd.stochasticallyLe_sum (uniformWeight_mem_simplex hn) hind hid

end ProductSpaceCharacterization

/-! ### 3. Binary (`n = 2`) Equivalence and Value-at-Risk Characterizations -/

section BinaryReduction

private theorem prod_map_vec2_eq_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod μ).map (fun p : ℝ × ℝ ↦ ![p.1, p.2]) = Measure.pi (fun _ : Fin 2 ↦ μ) := by
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_fst, measurable_snd⟩)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hφ (.univ_pi hs)]
  have hpre : (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
    ext ⟨a, b⟩
    simp [Fin.forall_fin_two]
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private theorem conv_map_const_mul_eq_prod_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) :
    (μ.map (a * ·)) ∗ (μ.map (b * ·)) =
      (μ.prod μ).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) := by
  rw [Measure.conv, Measure.map_prod_map μ μ (measurable_const_mul a) (measurable_const_mul b),
    Measure.map_map measurable_add ((measurable_const_mul a).prodMap (measurable_const_mul b))]
  rfl

private theorem pi_map_weighted_sum_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (θ : Fin (n + 1) → ℝ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun x : Fin (n + 1) → ℝ ↦ ∑ i, θ i * x i) =
      (μ.map (θ 0 * ·)) ∗
        ((Measure.pi fun _ : Fin n ↦ μ).map fun y : Fin n → ℝ ↦ ∑ j : Fin n, θ j.succ * y j) := by
  have hm_head : Measurable (θ 0 * · : ℝ → ℝ) := measurable_const_mul (θ 0)
  have hm_tail : Measurable (fun y : Fin n → ℝ ↦ ∑ j : Fin n, θ j.succ * y j) := by fun_prop
  have hm_sum : Measurable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, θ i * x i) := by fun_prop
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
  have hcomp :
      (fun x : Fin (n + 1) → ℝ ↦ ∑ i, θ i * x i) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          Prod.map (θ 0 * ·) (fun y : Fin n → ℝ ↦ ∑ j : Fin n, θ j.succ * y j) := by
    ext ⟨a, y⟩
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
  rw [← hmp.map_eq, Measure.map_map hm_sum hmp.measurable, hcomp,
    ← Measure.map_map measurable_add (hm_head.prodMap hm_tail),
    ← Measure.map_prod_map _ _ hm_head hm_tail]
  rfl

private theorem isStochasticallyDominated_pi_weighted_sum_of_pair (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (hpair : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      StochasticallyLe (μ.prod μ) (μ.prod μ) Prod.fst
        (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2)) :
    ∀ (n : ℕ) (θ : Fin n → ℝ), θ ∈ simplex n →
      ProbabilityTheory.IsStochasticallyDominated μ
        ((Measure.pi fun _ : Fin n ↦ μ).map fun x : Fin n → ℝ ↦ ∑ i, θ i * x i) := by
  have hbase : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ProbabilityTheory.IsStochasticallyDominated μ
        ((μ.map (α * ·)) ∗ (μ.map ((1 - α) * ·))) := fun α hα ↦ by
    have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hst := (stochasticallyLe_iff_isStochasticallyDominated
      measurable_fst.aemeasurable (by fun_prop)).mp (hpair (1 - α) h1α)
    rw [(MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).map_eq,
      ← conv_map_const_mul_eq_prod_map μ (1 - (1 - α)) (1 - α), sub_sub_cancel] at hst
    exact hst
  intro n
  induction n with
  | zero =>
    intro θ hθ
    rw [simplex_zero_eq_empty] at hθ
    exact hθ.elim
  | succ n ih =>
    intro θ hθ
    have hnn : ∀ i, 0 ≤ θ i := coord_nonneg_of_mem_simplex hθ
    have hle1 : θ 0 ≤ 1 := coord_le_one_of_mem_simplex hθ 0
    have hsum : θ 0 + ∑ j : Fin n, θ j.succ = 1 := by
      rw [← Fin.sum_univ_succ, sum_eq_one_of_mem_simplex hθ]
    rcases eq_or_lt_of_le hle1 with hθ0_eq | hθ0_lt
    · have htail_sum : ∑ j : Fin n, θ j.succ = 0 := by linarith
      have htail_zero : ∀ j : Fin n, θ j.succ = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k.succ).mp htail_sum j (Finset.mem_univ j)
      have hfun : (fun x : Fin (n + 1) → ℝ ↦ ∑ i, θ i * x i) = fun x ↦ x 0 := by
        ext x
        simp [Fin.sum_univ_succ, hθ0_eq, htail_zero]
      rw [hfun, (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) 0).map_eq]
      exact ProbabilityTheory.IsStochasticallyDominated.refl μ
    · have h1θ_pos : 0 < 1 - θ 0 := sub_pos.mpr hθ0_lt
      let φ : Fin n → ℝ := fun j ↦ θ j.succ / (1 - θ 0)
      have hφ_mem : φ ∈ simplex n := by
        refine mem_simplex_iff_nonneg_and_sum.mpr
          ⟨fun j ↦ div_nonneg (hnn j.succ) h1θ_pos.le, ?_⟩
        dsimp only [φ]
        rw [← Finset.sum_div, show ∑ j : Fin n, θ j.succ = 1 - θ 0 by linarith,
          div_self h1θ_pos.ne']
      have hscaled := (ih φ hφ_mem).map_const_mul h1θ_pos.le
      have hm_φ : Measurable (fun y : Fin n → ℝ ↦ ∑ j : Fin n, φ j * y j) := by fun_prop
      have hmap_scale :
          ((Measure.pi fun _ : Fin n ↦ μ).map
              (fun y : Fin n → ℝ ↦ ∑ j : Fin n, φ j * y j)).map ((1 - θ 0) * ·) =
            (Measure.pi fun _ : Fin n ↦ μ).map
              (fun y : Fin n → ℝ ↦ ∑ j : Fin n, θ j.succ * y j) := by
        rw [Measure.map_map (measurable_const_mul (1 - θ 0)) hm_φ]
        congr 1
        ext y
        simp only [Function.comp_apply, Finset.mul_sum, φ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ h1θ_pos.ne']
      rw [hmap_scale] at hscaled
      let _ : IsProbabilityMeasure (μ.map (θ 0 * ·)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_const_mul (θ 0)).aemeasurable).mpr ‹_›
      let _ : IsProbabilityMeasure (μ.map ((1 - θ 0) * ·)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_const_mul (1 - θ 0)).aemeasurable).mpr ‹_›
      have hconv := (ProbabilityTheory.IsStochasticallyDominated.refl (μ.map (θ 0 * ·))).conv
        hscaled
      rw [pi_map_weighted_sum_succ μ θ]
      exact (hbase (θ 0) ⟨hnn 0, hle1⟩).trans hconv

/-- Binary (`n = 2`) characterization of `dMinus`: a function `F : ℝ → ℝ` belongs to `dMinus` if
and only if `F` is a cumulative distribution function whose Lebesgue–Stieltjes probability measure
`μ` satisfies `StochasticallyLe (μ.prod μ) (μ.prod μ) Prod.fst ((1 - ε) * p.1 + ε * p.2)` for all
`ε ∈ [0, 1]`. -/
theorem mem_dMinus_iff_pair {F : ℝ → ℝ} :
    F ∈ dMinus ↔
      ∃ hF : ProbabilityTheory.IsCdf F,
        let μ := hF.toStieltjesFunction.measure
        ∀ ε ∈ Set.Icc (0 : ℝ) 1,
          StochasticallyLe (μ.prod μ) (μ.prod μ) Prod.fst
            (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) := by
  rw [mem_dMinus_iff_pi]
  refine ⟨fun ⟨hF, hpi⟩ ↦ ⟨hF, fun ε hε ↦ ?_⟩, fun ⟨hF, hpair⟩ ↦ ⟨hF, fun n θ hθ i₀ ↦ ?_⟩⟩
  · let μ := hF.toStieltjesFunction.measure
    let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
    let P_pi := Measure.pi (fun _ : Fin 2 ↦ μ)
    let φ : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_fst, measurable_snd⟩)
    have hmap_φ : (μ.prod μ).map φ = P_pi := prod_map_vec2_eq_pi μ
    have hid_fst : ProbabilityTheory.IdentDistrib (fun x : Fin 2 → ℝ ↦ x 0) Prod.fst
        P_pi (μ.prod μ) := by
      refine ⟨(measurable_pi_apply 0).aemeasurable, measurable_fst.aemeasurable, ?_⟩
      rw [← hmap_φ, Measure.map_map (measurable_pi_apply 0) hφ]
      rfl
    have hid_sum : ProbabilityTheory.IdentDistrib (fun x : Fin 2 → ℝ ↦ ∑ i, pairWeight ε i * x i)
        (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) P_pi (μ.prod μ) := by
      have hm_sum : Measurable (fun x : Fin 2 → ℝ ↦ ∑ i, pairWeight ε i * x i) := by fun_prop
      refine ⟨hm_sum.aemeasurable, by fun_prop, ?_⟩
      rw [← hmap_φ, Measure.map_map hm_sum hφ]
      congr 1
      ext p
      exact sum_pairWeight_mul ε (φ p)
    exact (hpi 2 (pairWeight ε) (pairWeight_mem_simplex hε) 0).of_identDistrib hid_fst hid_sum
  · let μ := hF.toStieltjesFunction.measure
    let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
    have hdom := isStochasticallyDominated_pi_weighted_sum_of_pair μ hpair n θ hθ
    have hm_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, θ i * x i) := by fun_prop
    rw [stochasticallyLe_iff_isStochasticallyDominated (measurable_pi_apply i₀).aemeasurable
      hm_sum.aemeasurable, (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i₀).map_eq]
    exact hdom

/-- Binary (`n = 2`) characterization of `(ProbabilityTheory.cdf μ : ℝ → ℝ) ∈ dMinus` directly on
`μ.prod μ` for any Borel probability measure `μ` on `ℝ`. -/
theorem cdf_mem_dMinus_iff_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (ProbabilityTheory.cdf μ : ℝ → ℝ) ∈ dMinus ↔
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        StochasticallyLe (μ.prod μ) (μ.prod μ) Prod.fst
          (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) := by
  rw [mem_dMinus_iff_pair]
  refine ⟨fun ⟨hF, hpair⟩ ε hε ↦ ?_,
    fun hpair ↦ ⟨ProbabilityTheory.isCdf_cdf μ, fun ε hε ↦ ?_⟩⟩
  · simpa only [stieltjes_measure_eq_of_cdf μ hF] using hpair ε hε
  · simpa only [stieltjes_measure_eq_of_cdf μ (ProbabilityTheory.isCdf_cdf μ)] using hpair ε hε

/-- Binary pushforward characterization of `InDMinus P X` for an almost everywhere measurable
random variable `X` on a probability space `(Ω, P)`. -/
theorem inDMinus_iff_pair_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    InDMinus P X ↔
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        StochasticallyLe ((P.map X).prod (P.map X)) ((P.map X).prod (P.map X)) Prod.fst
          (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [inDMinus_iff_cdf_map_mem hX, cdf_mem_dMinus_iff_pair (P.map X)]

/-- Two-variable `IndepFun` elimination for `InDMinus`: if `InDMinus P X` holds and `X` and `Y` are
independent and identically distributed on `(Ω, P)`, then `X` is stochastically dominated by
`(1 - ε) * X + ε * Y` for every `ε ∈ [0, 1]`. -/
theorem InDMinus.stochasticallyLe_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hd : InDMinus P X)
    (hind : ProbabilityTheory.IndepFun X Y P)
    (hid : ProbabilityTheory.IdentDistrib X Y P P) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    StochasticallyLe P P X (fun ω ↦ (1 - ε) * X ω + ε * Y ω) := by
  have hX : AEMeasurable X P := hid.aemeasurable_fst
  have hY : AEMeasurable Y P := hid.aemeasurable_snd
  let μ := P.map X
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hpair := (inDMinus_iff_pair_map hX).mp hd ε hε
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod μ := by
    rw [hind.map_prod_eq_prod_map_map hX hY, ← hid.map_eq]
  have hid_fst : ProbabilityTheory.IdentDistrib Prod.fst X (μ.prod μ) P :=
    ⟨measurable_fst.aemeasurable, hX, MeasureTheory.measurePreserving_fst.map_eq⟩
  have hid_comb : ProbabilityTheory.IdentDistrib (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2)
      (fun ω ↦ (1 - ε) * X ω + ε * Y ω) (μ.prod μ) P := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) := by fun_prop
    refine ⟨hm.aemeasurable, (hX.const_mul (1 - ε)).add (hY.const_mul ε), ?_⟩
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hX.prodMk hY)]
    rfl
  exact hpair.of_identDistrib hid_fst hid_comb

/-- Alias for `InDMinus.stochasticallyLe_pair`. -/
theorem stochasticallyLe_pair_of_inDMinus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hd : InDMinus P X)
    (hind : ProbabilityTheory.IndepFun X Y P)
    (hid : ProbabilityTheory.IdentDistrib X Y P P) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    StochasticallyLe P P X (fun ω ↦ (1 - ε) * X ω + ε * Y ω) :=
  hd.stochasticallyLe_pair hind hid hε

/-- For identically distributed random variables `X : Fin n → Ω → ℝ` and simplex weights
`θ ∈ simplex n`, the sum of individual Value-at-Risks `∑ i, VaR_p(θ_i * X_i)` equals
`VaR_p(X_{i₀})` at every interior confidence level `p ∈ (0, 1)`. -/
theorem sum_rvValueAtRisk_mul_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Fin n → Ω → ℝ} {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    ∑ i : Fin n, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
      ProbabilityTheory.rvValueAtRisk P p (X i₀) := by
  calc
    ∑ i : Fin n, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
        ∑ i : Fin n, θ i * ProbabilityTheory.rvValueAtRisk P p (X i₀) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rvValueAtRisk_const_mul_of_nonneg hp (hid i).aemeasurable_fst
        (coord_nonneg_of_mem_simplex hθ i), rvValueAtRisk_of_identDistrib (hid i)]
    _ = (∑ i : Fin n, θ i) * ProbabilityTheory.rvValueAtRisk P p (X i₀) :=
      (Finset.sum_mul Finset.univ θ _).symm
    _ = ProbabilityTheory.rvValueAtRisk P p (X i₀) := by
      rw [sum_eq_one_of_mem_simplex hθ, one_mul]

/-- Fixed-dimension (`2 ≤ n`) stochastic-order characterization of `InDMinus` for an independent
identically distributed vector `X : Fin n → Ω → ℝ`: `InDMinus P (X i₀)` holds if and only if
`StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω)` holds for every `θ ∈ simplex n` at that
fixed dimension `n`. -/
theorem inDMinus_iff_stochasticallyLe_sum_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X P) {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    InDMinus P (X i₀) ↔
      ∀ θ ∈ simplex n, StochasticallyLe P P (X i₀) (fun ω ↦ ∑ i, θ i * X i ω) := by
  refine ⟨fun hd θ hθ ↦ hd.stochasticallyLe_sum hθ hind hid, fun hall ↦ ?_⟩
  have hXi₀ : AEMeasurable (X i₀) P := (hid i₀).aemeasurable_snd
  rw [inDMinus_iff_pair_map hXi₀]
  intro ε hε
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := Fin.ne_of_val_ne (by dsimp [j₀, j₁]; exact zero_ne_one)
  let θ : Fin n → ℝ := fun i ↦ if i = j₀ then 1 - ε else if i = j₁ then ε else 0
  have hθ_sum : ∑ i : Fin n, θ i = 1 := by
    rw [Finset.sum_eq_add j₀ j₁ hj₀₁]
    · simp only [θ, ↓reduceIte, hj₀₁.symm]
      ring
    · intro i _ ⟨hi₀, hi₁⟩
      simp [θ, hi₀, hi₁]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
    · intro h; exact (h (Finset.mem_univ j₁)).elim
  have hθ_mem : θ ∈ simplex n := by
    refine mem_simplex_iff_nonneg_and_sum.mpr ⟨fun i ↦ ?_, hθ_sum⟩
    dsimp only [θ]
    split_ifs <;> linarith [hε.1, hε.2]
  have hsum_eq : (fun ω ↦ ∑ i, θ i * X i ω) = fun ω ↦ (1 - ε) * X j₀ ω + ε * X j₁ ω := by
    ext ω
    rw [Finset.sum_eq_add (j₀) (j₁) hj₀₁]
    · simp [θ, hj₀₁.symm]
    · intro i _ ⟨hi₀, hi₁⟩
      simp [θ, hi₀, hi₁]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
    · intro h; exact (h (Finset.mem_univ j₁)).elim
  have hst := hall θ hθ_mem
  rw [hsum_eq] at hst
  let μ := P.map (X i₀)
  have hind₀₁ : ProbabilityTheory.IndepFun (X j₀) (X j₁) P := hind.indepFun hj₀₁
  have hX₀ : AEMeasurable (X j₀) P := (hid j₀).aemeasurable_fst
  have hX₁ : AEMeasurable (X j₁) P := (hid j₁).aemeasurable_fst
  have hprod : P.map (fun ω ↦ (X j₀ ω, X j₁ ω)) = μ.prod μ := by
    rw [hind₀₁.map_prod_eq_prod_map_map hX₀ hX₁, (hid j₀).map_eq, (hid j₁).map_eq]
  have hid_left : ProbabilityTheory.IdentDistrib (X i₀) Prod.fst P (μ.prod μ) := by
    let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hXi₀).mpr ‹_›
    exact ⟨hXi₀, measurable_fst.aemeasurable, MeasureTheory.measurePreserving_fst.map_eq.symm⟩
  have hid_right : ProbabilityTheory.IdentDistrib (fun ω ↦ (1 - ε) * X j₀ ω + ε * X j₁ ω)
      (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) P (μ.prod μ) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) := by fun_prop
    refine ⟨(hX₀.const_mul (1 - ε)).add (hX₁.const_mul ε), hm.aemeasurable, ?_⟩
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hX₀.prodMk hX₁)]
    rfl
  exact hst.of_identDistrib hid_left hid_right

/-- Fixed-dimension (`2 ≤ n`) Value-at-Risk superadditivity characterization of `InDMinus` for an
independent identically distributed vector `X : Fin n → Ω → ℝ`: `InDMinus P (X i₀)` holds if and
only if `∑ i, VaR_p(θ_i * X_i) ≤ VaR_p(∑ i, θ_i * X_i)` for all `θ ∈ simplex n` and `p ∈ (0, 1)`.
-/
theorem inDMinus_iff_rvValueAtRisk_sum_le_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun X P) {i₀ : Fin n}
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X i₀) P P) :
    InDMinus P (X i₀) ↔
      ∀ θ ∈ simplex n, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∑ i : Fin n, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) := by
  rw [inDMinus_iff_stochasticallyLe_sum_of_iid hn hind hid]
  refine forall₂_congr fun θ hθ ↦ ?_
  have hXi₀ : AEMeasurable (X i₀) P := (hid i₀).aemeasurable_snd
  have hsum : AEMeasurable (fun ω ↦ ∑ i, θ i * X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hid i).aemeasurable_fst).const_mul (θ i)
  rw [stochasticallyLe_iff_rvValueAtRisk_le hXi₀ hsum]
  exact forall₂_congr fun p hp ↦ by
    rw [sum_rvValueAtRisk_mul_eq_of_identDistrib hθ hp hid]

end BinaryReduction

/-! ### 4. Degenerate Discrete and Continuous Infinite-Mean Cauchy Witnesses -/

section Witnesses

/-- Every Dirac point-mass cumulative distribution function belongs to `dMinus`. -/
theorem mem_dMinus_cdf_dirac (c : ℝ) :
    (ProbabilityTheory.cdf (Measure.dirac c) : ℝ → ℝ) ∈ dMinus := by
  rw [cdf_mem_dMinus_iff_pair (Measure.dirac c)]
  intro ε _
  rw [Measure.dirac_prod_dirac]
  refine stochasticallyLe_of_ae_le ?_
  rw [ae_dirac_iff (measurableSet_le measurable_fst (by fun_prop))]
  dsimp only
  linarith

/-- Every deterministic constant random variable on a probability space belongs to
$\mathcal{D}^-$. -/
theorem inDMinus_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) : InDMinus P (fun _ ↦ c) := by
  rw [inDMinus_iff_cdf_map_mem aemeasurable_const, Measure.map_const, measure_univ, one_smul]
  exact mem_dMinus_cdf_dirac c

/-- Sharpness witness for non-degeneracy: on any probability space, a constant random variable is
simultaneously discrete (`IsDiscreteRV`) and in $\mathcal{D}^-$ (`InDMinus`). -/
theorem isDiscreteRV_and_inDMinus_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) :
    IsDiscreteRV P (fun _ ↦ c) ∧ InDMinus P (fun _ ↦ c) :=
  ⟨isDiscreteRV_const P c, inDMinus_const P c⟩

/-- Any convex combination `(1 - ε) * X + ε * Y` (`ε ∈ [0, 1]`) of independent Cauchy random
variables with common location `m` and scale `γ` has the exact same Cauchy law
`ProbabilityTheory.cauchyMeasure m γ`. -/
theorem hasLaw_convex_comb_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m : ℝ} {γ : ℝ≥0}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.cauchyMeasure m γ) P)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.cauchyMeasure m γ) P)
    (hind : ProbabilityTheory.IndepFun X Y P) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasLaw (fun ω ↦ (1 - ε) * X ω + ε * Y ω)
      (ProbabilityTheory.cauchyMeasure m γ) P := by
  have hX_scaled : ProbabilityTheory.HasLaw (fun ω ↦ (1 - ε) * X ω)
      (ProbabilityTheory.cauchyMeasure ((1 - ε) * m) (‖1 - ε‖₊ * γ)) P := by
    simpa only [zero_add] using
      TauCeti.Probability.hasLaw_affine_cauchyMeasure (a := 0) (b := 1 - ε) hX
  have hY_scaled : ProbabilityTheory.HasLaw (fun ω ↦ ε * Y ω)
      (ProbabilityTheory.cauchyMeasure (ε * m) (‖ε‖₊ * γ)) P := by
    simpa only [zero_add] using
      TauCeti.Probability.hasLaw_affine_cauchyMeasure (a := 0) (b := ε) hY
  have hind_scaled : (fun ω ↦ (1 - ε) * X ω) ⟂ᵢ[P] (fun ω ↦ ε * Y ω) :=
    hind.comp (measurable_const_mul (1 - ε)) (measurable_const_mul ε)
  have hsum := hind_scaled.hasLaw_add_cauchyMeasure hX_scaled hY_scaled
  have hloc : (1 - ε) * m + ε * m = m := by ring
  have hscale : ‖1 - ε‖₊ * γ + ‖ε‖₊ * γ = γ := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hε.2), abs_of_nonneg hε.1]
    ring
  rw [Pi.add_def, hloc, hscale] at hsum
  exact hsum

/-- Every Cauchy cumulative distribution function `cdf (cauchyMeasure m γ)` (including the
zero-scale Dirac boundary `γ = 0`) belongs to `dMinus`. -/
theorem mem_dMinus_cdf_cauchyMeasure (m : ℝ) (γ : ℝ≥0) :
    (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure m γ) : ℝ → ℝ) ∈ dMinus := by
  let μ := ProbabilityTheory.cauchyMeasure m γ
  rw [cdf_mem_dMinus_iff_pair μ]
  intro ε hε
  have hfst : ProbabilityTheory.HasLaw Prod.fst μ (μ.prod μ) :=
    (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  have hsnd : ProbabilityTheory.HasLaw Prod.snd μ (μ.prod μ) :=
    (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)).hasLaw
  have hind : Prod.fst ⟂ᵢ[μ.prod μ] Prod.snd :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hcomb : ProbabilityTheory.HasLaw (fun p : ℝ × ℝ ↦ (1 - ε) * p.1 + ε * p.2) μ (μ.prod μ) :=
    hasLaw_convex_comb_cauchyMeasure hfst hsnd hind hε
  exact (StochasticallyLe.refl (μ.prod μ) Prod.fst).of_identDistrib
    (ProbabilityTheory.IdentDistrib.refl hfst.aemeasurable) (hfst.identDistrib hcomb)

/-- On `(ℝ, cauchyMeasure m γ)`, the identity random variable belongs to $\mathcal{D}^-$. -/
theorem inDMinus_id_cauchyMeasure (m : ℝ) (γ : ℝ≥0) :
    InDMinus (ProbabilityTheory.cauchyMeasure m γ) id :=
  (inDMinus_id_iff (ProbabilityTheory.cauchyMeasure m γ)).mpr (mem_dMinus_cdf_cauchyMeasure m γ)

/-- Any random variable `X` with Cauchy law `cauchyMeasure m γ` belongs to $\mathcal{D}^-$. -/
theorem inDMinus_of_hasLaw_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {γ : ℝ≥0}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.cauchyMeasure m γ) P) :
    InDMinus P X := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [inDMinus_iff_cdf_map_mem hX.aemeasurable, hX.map_eq]
  exact mem_dMinus_cdf_cauchyMeasure m γ

private theorem measure_singleton_cauchyMeasure_eq_zero (m : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (c : ℝ) :
    (ProbabilityTheory.cauchyMeasure m γ) {c} = 0 := by
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero m hγ,
    withDensity_apply _ (measurableSet_singleton c),
    Measure.restrict_eq_zero.mpr (measure_singleton c), lintegral_zero_measure]

/-- For nonzero scale `γ ≠ 0`, `id : ℝ → ℝ` is non-degenerate under `cauchyMeasure m γ` because
every singleton has measure zero. -/
theorem isNonDegenerate_id_cauchyMeasure (m : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    IsNonDegenerate (ProbabilityTheory.cauchyMeasure m γ) id := by
  rw [isNonDegenerate_iff]
  intro c
  change (ProbabilityTheory.cauchyMeasure m γ).real {c} ≠ 1
  rw [measureReal_def, measure_singleton_cauchyMeasure_eq_zero m hγ c, ENNReal.toReal_zero]
  exact zero_ne_one

/-- For nonzero scale `γ ≠ 0`, `id : ℝ → ℝ` is not discrete (`¬ IsDiscreteRV`) under
`cauchyMeasure m γ` because every singleton has measure zero. -/
theorem not_isDiscreteRV_id_cauchyMeasure (m : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ IsDiscreteRV (ProbabilityTheory.cauchyMeasure m γ) id := by
  rw [isDiscreteRV_iff]
  rintro ⟨I, x, h⟩
  obtain ⟨i, hi⟩ := h.nonempty
  have hpos := h.atom_pos hi
  have hzero : (ProbabilityTheory.cauchyMeasure m γ).real {y : ℝ | id y = x i} = 0 := by
    change (ProbabilityTheory.cauchyMeasure m γ).real {x i} = 0
    rw [measureReal_def, measure_singleton_cauchyMeasure_eq_zero m hγ (x i), ENNReal.toReal_zero]
  linarith

/-- Every non-degenerate (`γ ≠ 0`) Cauchy law simultaneously satisfies `IsNonDegenerate`, lacks a
first absolute moment (`¬ Integrable id`), and belongs to $\mathcal{D}^-$ (`InDMinus`). -/
theorem isNonDegenerate_and_not_integrable_and_inDMinus_cauchyMeasure (m : ℝ) {γ : ℝ≥0}
    (hγ : γ ≠ 0) :
    IsNonDegenerate (ProbabilityTheory.cauchyMeasure m γ) id ∧
      ¬ Integrable id (ProbabilityTheory.cauchyMeasure m γ) ∧
      InDMinus (ProbabilityTheory.cauchyMeasure m γ) id :=
  ⟨isNonDegenerate_id_cauchyMeasure m hγ,
    TauCeti.Probability.not_integrable_id_cauchyMeasure m hγ,
    inDMinus_id_cauchyMeasure m γ⟩

/-- Non-vacuity and sharpness witness on `(ℝ, cauchyMeasure 0 1)`: there exists a Borel probability
measure `P` on `ℝ` and a random variable `X : ℝ → ℝ` that is non-degenerate, has no finite first
moment (`¬ Integrable X P`), and belongs to $\mathcal{D}^-$. -/
theorem exists_nondegenerate_not_integrable_inDMinus :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → ℝ),
      IsNonDegenerate P X ∧ ¬ Integrable X P ∧ InDMinus P X :=
  ⟨ProbabilityTheory.cauchyMeasure 0 1, inferInstance, id,
    isNonDegenerate_id_cauchyMeasure 0 one_ne_zero,
    TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero,
    inDMinus_id_cauchyMeasure 0 1⟩

end Witnesses

end Papers.arxiv_2609_26398
