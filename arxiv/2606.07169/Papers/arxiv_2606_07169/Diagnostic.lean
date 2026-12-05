module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Le, "When can a posterior
   predictive check identify the learning rate? Exact degeneracy in Gaussian models and
   implications for Generalised Bayesian Inerence", arXiv:2606.07169 (v1),
   https://arxiv.org/abs/2606.07169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Basic
public import Papers.arxiv_2606_07169.Calibration

/-!
# Pre-Screening Diagnostic and Convex-Order Extremality

Data-free pre-screening diagnostic and extremal convex-order properties for the posterior
predictive check (PPC) $p$-value in the unknown-variance reference-prior Gaussian linear model.

## Main declarations

- **Data-free pre-screening bounds and grid-floor collapse criteria**:
  `Papers.arxiv_2606_07169.pUnknownMin`, `Papers.arxiv_2606_07169.pUnknownMax`,
  `Papers.arxiv_2606_07169.pUnknownRange`,
  `Papers.arxiv_2606_07169.pUnknownMin_nonneg`,
  `Papers.arxiv_2606_07169.pUnknownMin_le_one`,
  `Papers.arxiv_2606_07169.pUnknownMax_nonneg`,
  `Papers.arxiv_2606_07169.pUnknownMax_le_one`,
  `Papers.arxiv_2606_07169.pUnknownMin_le_pUnknownMax`,
  `Papers.arxiv_2606_07169.pUnknownRange_nonneg`,
  `Papers.arxiv_2606_07169.pUnknownRange_le_one`,
  `Papers.arxiv_2606_07169.alpha_le_pUnknownMin_iff`,
  `Papers.arxiv_2606_07169.alpha_lt_pUnknownMin_iff`,
  `Papers.arxiv_2606_07169.ppcSelector_effectiveGrid_unknown_eq_min_of_le_pUnknownMin`,
  `Papers.arxiv_2606_07169.ppcSelector_effectiveGrid_unknown_eq_min_of_lt_pUnknownMin`.
- **Degenerate Dirac sampling law and minimal convex-order extremality**:
  `Papers.arxiv_2606_07169.hasLaw_ppcPValueUnknown_dirac`,
  `Papers.arxiv_2606_07169.map_ppcPValueUnknown_eq_dirac`,
  `Papers.arxiv_2606_07169.hasLaw_ppcPValueUnknown_dirac_gaussianDGP`,
  `Papers.arxiv_2606_07169.convexOrder_dirac_ppcPValueUnknown`,
  `Papers.arxiv_2606_07169.integral_convex_ppcPValueUnknown_le`.

## Source correspondence

From `main.tex` (`arXiv:2606.07169v1`):

- Section 6 (`Pre-screening diagnostic.`): data-free pre-screening bounds $\underline{p}$ and
  $\rho$ and the grid-floor collapse threshold $\underline{p} \ge \alpha$
  (`pUnknownMin`, `pUnknownMax`, `pUnknownRange`, `alpha_le_pUnknownMin_iff`,
  `ppcSelector_effectiveGrid_unknown_eq_min_of_le_pUnknownMin`).
- Section 6 (`Relation to classical results.`): degenerate Dirac sampling law of
  `ppcPValueUnknown` and its minimal extremality in `ConvexOrder` among distributions sharing its
  expectation (`hasLaw_ppcPValueUnknown_dirac`, `convexOrder_dirac_ppcPValueUnknown`,
  `integral_convex_ppcPValueUnknown_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open MeasureTheory ProbabilityTheory

/-! ### Section 6 Pre-Screening Diagnostic, Dirac Sampling Law, and Convex-Order Extremality -/

section DiagnosticAndConvexOrder

/-- Minimum of the exact data-free PPC $p$-value curve over `effectiveGrid n d G`. -/
def pUnknownMin (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) : ℝ :=
  (effectiveGrid n d G).inf' hne (ppcPValueUnknownExact n d)

/-- Unfolding equation for `pUnknownMin`. -/
lemma pUnknownMin_def (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownMin n d G hne = (effectiveGrid n d G).inf' hne (ppcPValueUnknownExact n d) := rfl

/-- Maximum of the exact data-free PPC $p$-value curve over `effectiveGrid n d G`. -/
def pUnknownMax (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) : ℝ :=
  (effectiveGrid n d G).sup' hne (ppcPValueUnknownExact n d)

/-- Unfolding equation for `pUnknownMax`. -/
lemma pUnknownMax_def (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownMax n d G hne = (effectiveGrid n d G).sup' hne (ppcPValueUnknownExact n d) := rfl

/-- Range $\rho = \max_{\eta \in \mathcal{G}_+} p_{n,d}(\eta) -
\min_{\eta \in \mathcal{G}_+} p_{n,d}(\eta)$ on the effective grid. -/
def pUnknownRange (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) : ℝ :=
  pUnknownMax n d G hne - pUnknownMin n d G hne

/-- Unfolding equation for `pUnknownRange`. -/
lemma pUnknownRange_def (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownRange n d G hne = pUnknownMax n d G hne - pUnknownMin n d G hne := rfl

/-- Lower bound `0 ≤ pUnknownMin n d G hne`. -/
theorem pUnknownMin_nonneg (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    0 ≤ pUnknownMin n d G hne := by
  rw [pUnknownMin_def, Finset.le_inf'_iff]
  intro η _
  exact ppcPValueUnknownExact_nonneg n d η

/-- Upper bound `pUnknownMin n d G hne ≤ 1`. -/
theorem pUnknownMin_le_one (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownMin n d G hne ≤ 1 := by
  obtain ⟨η, hη⟩ := hne
  have hle : (d : ℝ) ≤ η * (n : ℝ) := by linarith [(mem_effectiveGrid.mp hη).2]
  exact (Finset.inf'_le (ppcPValueUnknownExact n d) hη).trans (ppcPValueUnknownExact_le_one hle)

/-- Lower bound `0 ≤ pUnknownMax n d G hne`. -/
theorem pUnknownMax_nonneg (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    0 ≤ pUnknownMax n d G hne := by
  obtain ⟨η, hη⟩ := hne
  exact (ppcPValueUnknownExact_nonneg n d η).trans (Finset.le_sup' (ppcPValueUnknownExact n d) hη)

/-- Upper bound `pUnknownMax n d G hne ≤ 1`. -/
theorem pUnknownMax_le_one (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownMax n d G hne ≤ 1 := by
  rw [pUnknownMax_def, Finset.sup'_le_iff]
  intro η hη
  have hle : (d : ℝ) ≤ η * (n : ℝ) := by linarith [(mem_effectiveGrid.mp hη).2]
  exact ppcPValueUnknownExact_le_one hle

/-- Ordering `pUnknownMin n d G hne ≤ pUnknownMax n d G hne`. -/
theorem pUnknownMin_le_pUnknownMax (n d : ℕ) (G : Finset ℝ)
    (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownMin n d G hne ≤ pUnknownMax n d G hne := by
  obtain ⟨η, hη⟩ := hne
  exact (Finset.inf'_le (ppcPValueUnknownExact n d) hη).trans
    (Finset.le_sup' (ppcPValueUnknownExact n d) hη)

/-- Lower bound `0 ≤ pUnknownRange n d G hne`. -/
theorem pUnknownRange_nonneg (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    0 ≤ pUnknownRange n d G hne :=
  sub_nonneg.mpr (pUnknownMin_le_pUnknownMax n d G hne)

/-- Upper bound `pUnknownRange n d G hne ≤ 1`. -/
theorem pUnknownRange_le_one (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty) :
    pUnknownRange n d G hne ≤ 1 := by
  linarith [pUnknownMax_le_one n d G hne, pUnknownMin_nonneg n d G hne,
    pUnknownRange_def n d G hne]

/-- Diagnostic threshold equivalence: `α ≤ pUnknownMin n d G hne` if and only if
`α ≤ ppcPValueUnknownExact n d η` for every `η ∈ effectiveGrid n d G`. -/
theorem alpha_le_pUnknownMin_iff (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty)
    (α : ℝ) :
    α ≤ pUnknownMin n d G hne ↔ ∀ η ∈ effectiveGrid n d G, α ≤ ppcPValueUnknownExact n d η :=
  Finset.le_inf'_iff hne (ppcPValueUnknownExact n d)

/-- Strict diagnostic threshold equivalence: `α < pUnknownMin n d G hne` if and only if
`α < ppcPValueUnknownExact n d η` for every `η ∈ effectiveGrid n d G`. -/
theorem alpha_lt_pUnknownMin_iff (n d : ℕ) (G : Finset ℝ) (hne : (effectiveGrid n d G).Nonempty)
    (α : ℝ) :
    α < pUnknownMin n d G hne ↔ ∀ η ∈ effectiveGrid n d G, α < ppcPValueUnknownExact n d η := by
  rw [pUnknownMin_def, Finset.lt_inf'_iff]

/-- **Pre-screening grid-floor collapse**: if `α ≤ pUnknownMin n d G hne`, then `ppcSelector`
on `effectiveGrid n d G` collapses to the effective grid minimum. -/
theorem ppcSelector_effectiveGrid_unknown_eq_min_of_le_pUnknownMin {n d : ℕ} (G : Finset ℝ)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hX : Function.Injective X.mulVec) (hrss : 0 < rss X y)
    (hne : (effectiveGrid n d G).Nonempty) (hα : α ≤ pUnknownMin n d G hne) :
    ppcSelector (effectiveGrid n d G) (fun η ↦ ppcPValueUnknown η X y) α =
      ↑((effectiveGrid n d G).min' hne) :=
  ppcSelector_effectiveGrid_unknown_eq_min G α hX hrss hne
    ((alpha_le_pUnknownMin_iff n d G hne α).mp hα)

/-- Strict pre-screening corollary (`α < pUnknownMin n d G hne`). -/
theorem ppcSelector_effectiveGrid_unknown_eq_min_of_lt_pUnknownMin {n d : ℕ} (G : Finset ℝ)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hX : Function.Injective X.mulVec) (hrss : 0 < rss X y)
    (hne : (effectiveGrid n d G).Nonempty) (hα : α < pUnknownMin n d G hne) :
    ppcSelector (effectiveGrid n d G) (fun η ↦ ppcPValueUnknown η X y) α =
      ↑((effectiveGrid n d G).min' hne) :=
  ppcSelector_effectiveGrid_unknown_eq_min_of_le_pUnknownMin G hX hrss hne hα.le

/-- **Degenerate Dirac sampling law** of `ppcPValueUnknown`: whenever `0 < rss X (Y ω)` holds
almost surely under `P`, `ppcPValueUnknown η X (Y ω)` has point-mass law
`Measure.dirac (ppcPValueUnknownExact n d η)`. -/
theorem hasLaw_ppcPValueUnknown_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {η : ℝ} (hae : ∀ᵐ ω ∂P, 0 < rss X (Y ω))
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ)) :
    HasLaw (fun ω ↦ ppcPValueUnknown η X (Y ω))
      (Measure.dirac (ppcPValueUnknownExact n d η)) P := by
  refine hasLaw_dirac_of_ae_eq ?_
  filter_upwards [hae] with ω hω
  exact ppcPValueUnknown_eq_exact hX hη hnd hω

/-- Pushforward equality form of `hasLaw_ppcPValueUnknown_dirac`. -/
theorem map_ppcPValueUnknown_eq_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {η : ℝ} (hae : ∀ᵐ ω ∂P, 0 < rss X (Y ω))
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ)) :
    P.map (fun ω ↦ ppcPValueUnknown η X (Y ω)) = Measure.dirac (ppcPValueUnknownExact n d η) :=
  (hasLaw_ppcPValueUnknown_dirac hae hX hη hnd).map_eq

/-- Degenerate Dirac sampling law specialized to a well-specified Gaussian DGP `Y = X β₀ + σ U`. -/
theorem hasLaw_ppcPValueUnknown_dirac_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hdn : d < n)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    (β₀ : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X.toEuclideanLin β₀ + σ • U ω
    HasLaw (fun ω ↦ ppcPValueUnknown η X (Y ω))
      (Measure.dirac (ppcPValueUnknownExact n d η)) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  exact hasLaw_ppcPValueUnknown_dirac (ae_pos_rss_gaussianDGP hX hdn hσ β₀ hU) hX hη hnd

/-- **Convex-order extremality (Section 6)**: the degenerate sampling law
`P.map (fun ω ↦ ppcPValueUnknown η X (Y ω))` is minimal in `ProbabilityTheory.ConvexOrder`
among all probability laws `μ` on `ℝ` with `HasFiniteFirstMoment μ` and matching expectation
`∫ x, x ∂μ = ppcPValueUnknownExact n d η`. -/
theorem convexOrder_dirac_ppcPValueUnknown {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {η : ℝ} (hae : ∀ᵐ ω ∂P, 0 < rss X (Y ω))
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    (hmean : ∫ x, x ∂μ = ppcPValueUnknownExact n d η) :
    ConvexOrder (P.map (fun ω ↦ ppcPValueUnknown η X (Y ω))) μ := by
  rw [map_ppcPValueUnknown_eq_dirac hae hX hη hnd]
  exact convexOrder_dirac_of_integral_id_eq hμ hmean

/-- **Jensen expectation dominance**: for every continuous convex function `φ : ℝ → ℝ` integrable
under `μ`, `∫ ω, φ (ppcPValueUnknown η X (Y ω)) ∂P ≤ ∫ x, φ x ∂μ`. -/
theorem integral_convex_ppcPValueUnknown_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {η : ℝ} (hae : ∀ᵐ ω ∂P, 0 < rss X (Y ω))
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    (hmean : ∫ x, x ∂μ = ppcPValueUnknownExact n d η)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hφ_int : Integrable φ μ) :
    ∫ ω, φ (ppcPValueUnknown η X (Y ω)) ∂P ≤ ∫ x, φ x ∂μ := by
  have hlaw := hasLaw_ppcPValueUnknown_dirac hae hX hη hnd
  have hco := convexOrder_dirac_ppcPValueUnknown hae hX hη hnd hμ hmean
  have hφ_map : Integrable φ (P.map (fun ω ↦ ppcPValueUnknown η X (Y ω))) := by
    rw [hlaw.map_eq]
    exact integrable_dirac (by simp)
  have hle := hco.integral_le hφ_conv hφ_cont hφ_map hφ_int
  rwa [integral_map hlaw.aemeasurable hφ_cont.aestronglyMeasurable] at hle

end DiagnosticAndConvexOrder

end Papers.arxiv_2606_07169

end
