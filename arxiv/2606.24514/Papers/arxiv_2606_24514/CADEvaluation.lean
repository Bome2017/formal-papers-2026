module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2606_24514.Algorithms
public import Papers.arxiv_2606_24514.CADIntegration
public import Papers.arxiv_2606_24514.Preliminaries

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Algorithm 2: CAD-Based Output CDF Evaluation

This module formalizes Algorithm 2 (`\label{algo:CDF}` in `sections/algorithm.tex`, lines 112–135)
and the CAD-based output cumulative distribution function evaluation formula (`\label{eq:CAD_CDF}`
in `sections/cad.tex`) of *Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
Decomposition* (`arXiv:2606.24514v1`) in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), combining:

1. **Program output CDF (`progCdf`) and SAS reduction (`progCdf_eq_measureReal_sasSet`)**:
   Reducing the real-valued output cumulative distribution function
   `F_p(t) = (⟦p⟧(ℙ₁ ⊗ … ⊗ ℙₖ)).real (-∞, t)` to the product-measure probability of the
   semi-algebraic input set `sasSet p (supportBox a b) t` via `psem_pi_Iio_eq_sasSet`.
2. **Product-density measure identity (`measure_pi_withDensity_ofReal_eq`) and set-integral CDF
   (`progCdf_withDensity_eq_setIntegral`)**:
   Identifying the product of marginal density measures `volume.withDensity (ENNReal.ofReal ∘ fᵢ)`
   with `volume.withDensity (ENNReal.ofReal ∘ prodDensity f)` via `TauCeti.pi_withDensity`, and
   expressing `progCdf` as the Lebesgue set integral of `prodDensity f` over
   `sasSet p (supportBox a b) t`.
3. **Adapted CAD decomposition and open-cell slice summation (`exists_isCADAdapted_sasJointSet`,
   `sasSet_eq_biUnion_cad_slices`, `progCdf_eq_sum_open_cad_cells`,
   `exists_open_cad_cells_progCdf_eq_sum`)**:
   Constructing a `(k + 1)`-dimensional CAD `𝒞` adapted to the joint semi-algebraic set
   `sasJointSet p (supportBox a b)`, slicing a cell decomposition `sasJointSet p (supportBox a b) =
   ⋃₀ 𝒜` at threshold `t` via `jointEmbed t`, and reducing `progCdf` to the finite sum of Lebesgue
   integrals of `prodDensity f` over the full-dimensional open cell slices `(jointEmbed t) ⁻¹' c`.

## Main declarations

- `Papers.arxiv_2606_24514.progCdf`, `Papers.arxiv_2606_24514.progCdf_def`: real-valued output
  cumulative distribution function of a program `p : Prog k` under independent marginal input
  measures `ℙ : Fin k → Measure ℝ`.
- `Papers.arxiv_2606_24514.progCdf_eq_measureReal_sasSet`: equality between `progCdf p ℙ t` and
  `(Measure.pi ℙ).real (sasSet p (supportBox a b) t)`.
- `Papers.arxiv_2606_24514.measure_pi_withDensity_ofReal_eq`: product of marginal density
  measures equals `volume` weighted by `prodDensity f`.
- `Papers.arxiv_2606_24514.progCdf_withDensity_eq_setIntegral`: integral representation
  `progCdf p _ t = ∫ x in sasSet p (supportBox a b) t, prodDensity f x`.
- `Papers.arxiv_2606_24514.exists_isCADAdapted_sasJointSet`: existence of a `(k + 1)`-CAD adapted
  to `{sasJointSet p (supportBox a b)}`.
- `Papers.arxiv_2606_24514.sasSet_eq_biUnion_cad_slices`: threshold-slice identity relating
  `sasSet p (supportBox a b) t` to `jointEmbed t` preimages of cells in `𝒜`.
- `Papers.arxiv_2606_24514.progCdf_eq_sum_open_cad_cells`,
  `Papers.arxiv_2606_24514.exists_open_cad_cells_progCdf_eq_sum`: reduction of `progCdf` to the
  finite sum of integrals over open `jointEmbed t`-sliced CAD cells.

## Source correspondence

- Section 4 (`\label{sec:algorithms}` in `sections/algorithm.tex`, Algorithm 2 `\label{algo:CDF}`,
  lines 112–135) and Section 2 (`\label{eq:CAD_CDF}` in `sections/cad.tex`, lines 73–88).

## Formalization Notes

None (all results in Algorithm 2 hold cleanly once `sasJointSet` is constructed via the repaired
root-free semantics).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_24514

variable {k : ℕ}

/-! ### Output CDF and semi-algebraic input-set reduction -/

/-- Real-valued output cumulative distribution function `F_p(t) = (⟦p⟧(ℙ₁ ⊗ … ⊗ ℙₖ)).real (-∞, t)`
of a loop-free probabilistic program `p : Prog k` evaluated at threshold `t : ℝ` under independent
marginal input measures `ℙ : Fin k → Measure ℝ`. -/
noncomputable def progCdf {k : ℕ} (p : Prog k) (ℙ : Fin k → Measure ℝ) (t : ℝ) : ℝ :=
  (p.psem (Measure.pi ℙ)).real (Set.Iio t)

/-- Explicit definitional formula for `progCdf`. -/
theorem progCdf_def {k : ℕ} (p : Prog k) (ℙ : Fin k → Measure ℝ) (t : ℝ) :
    progCdf p ℙ t = (p.psem (Measure.pi ℙ)).real (Set.Iio t) := by
  unfold progCdf
  rfl

/-- When each marginal input measure `ℙ i` has zero mass outside `(a i, b i)`, the program output
CDF `progCdf p ℙ t` equals the real product-measure probability
`(Measure.pi ℙ).real (sasSet p (supportBox a b) t)`. -/
theorem progCdf_eq_measureReal_sasSet (p : Prog k) (ℙ : Fin k → Measure ℝ)
    [∀ i, SigmaFinite (ℙ i)] {a b : Fin k → EReal}
    (hsupp : ∀ i, ℙ i {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ = 0) (t : ℝ) :
    progCdf p ℙ t = (Measure.pi ℙ).real (sasSet p (supportBox a b) t) := by
  rw [progCdf_def, measureReal_def, measureReal_def, psem_pi_Iio_eq_sasSet p ℙ hsupp t]

/-! ### Product-density measure identity and Lebesgue set-integral CDF -/

/-- The finite product of one-dimensional Lebesgue measures weighted by non-negative measurable
marginal densities `f i` equals `k`-dimensional Lebesgue measure weighted by the product density
`prodDensity f`. -/
theorem measure_pi_withDensity_ofReal_eq (f : Fin k → ℝ → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nonneg : ∀ i u, 0 ≤ f i u)
    [∀ i, SigmaFinite (volume.withDensity (fun u ↦ ENNReal.ofReal (f i u)))] :
    Measure.pi (fun i ↦ volume.withDensity (fun u ↦ ENNReal.ofReal (f i u))) =
      (volume : Measure (Fin k → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (prodDensity f x)) := by
  rw [TauCeti.pi_withDensity (fun _ : Fin k ↦ (volume : Measure ℝ))
    (f := fun i u ↦ ENNReal.ofReal (f i u))
    (fun i ↦ ENNReal.measurable_ofReal.comp (hf_meas i)), ← volume_pi]
  congr 1
  ext x
  rw [prodDensity_def, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nonneg i (x i)]

private theorem integrable_prodDensity (f : Fin k → ℝ → ℝ)
    (hf_int : ∀ i, Integrable (f i) volume) :
    Integrable (prodDensity f) volume := by
  rw [volume_pi]
  have h : prodDensity f = fun x ↦ ∏ i, f i (x i) := funext (prodDensity_def f)
  rw [h]
  exact Integrable.fintype_prod hf_int

/-- When each input coordinate has integrable non-negative measurable density `f i` supported on
`(a i, b i)`, the program output CDF `progCdf` at threshold `t` equals the Lebesgue set integral
of `prodDensity f` over `sasSet p (supportBox a b) t`. -/
theorem progCdf_withDensity_eq_setIntegral (p : Prog k) (f : Fin k → ℝ → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nonneg : ∀ i u, 0 ≤ f i u)
    (hf_int : ∀ i, Integrable (f i) volume) {a b : Fin k → EReal}
    (hsupp : ∀ i,
      (volume.withDensity (fun u ↦ ENNReal.ofReal (f i u)))
        {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ = 0)
    (t : ℝ) :
    progCdf p (fun i ↦ volume.withDensity (fun u ↦ ENNReal.ofReal (f i u))) t =
      ∫ x in sasSet p (supportBox a b) t, prodDensity f x := by
  have (i : Fin k) : IsFiniteMeasure (volume.withDensity (fun u ↦ ENNReal.ofReal (f i u))) :=
    isFiniteMeasure_withDensity_ofReal (hf_int i).hasFiniteIntegral
  have hsas_meas : MeasurableSet (sasSet p (supportBox a b) t) :=
    measurableSet_sasSet p (measurableSet_supportBox a b) t
  have hf_prod : Integrable (prodDensity f) volume := integrable_prodDensity f hf_int
  have hprod_nonneg : ∀ x : Fin k → ℝ, 0 ≤ prodDensity f x := by
    intro x
    rw [prodDensity_def]
    exact Finset.prod_nonneg fun i _ ↦ hf_nonneg i (x i)
  rw [progCdf_eq_measureReal_sasSet p _ hsupp t,
    measure_pi_withDensity_ofReal_eq f hf_meas hf_nonneg,
    withDensity_real_apply _ hsas_meas,
    ← ofReal_integral_eq_lintegral_ofReal hf_prod.integrableOn
      (ae_of_all _ fun x ↦ hprod_nonneg x),
    ENNReal.toReal_ofReal (setIntegral_nonneg hsas_meas fun x _ ↦ hprod_nonneg x)]

/-! ### Adapted CAD decomposition and open-cell slice summation -/

/-- For every program `p : Prog k` and extended-real support bounds `a, b : Fin k → EReal`, there
exists a cylindrical algebraic decomposition `𝒞` of `ℝ^(k + 1)` adapted to the joint
semi-algebraic set `{sasJointSet p (supportBox a b)}`. -/
theorem exists_isCADAdapted_sasJointSet (p : Prog k) (a b : Fin k → EReal) :
    ∃ 𝒞, IsCADAdaptedToSets (k + 1) 𝒞 {sasJointSet p (supportBox a b)} :=
  exists_isCADAdaptedToSets_singleton
    (isSemialgebraic_sasJointSet p (isSemialgebraic_supportBox a b))

/-- Whenever `sasJointSet p (supportBox a b)` is decomposed as a union `⋃₀ 𝒜` of CAD cells, its
slice at threshold `t : ℝ` along `jointEmbed t` recovers `sasSet p (supportBox a b) t`. -/
theorem sasSet_eq_biUnion_cad_slices (p : Prog k) (a b : Fin k → EReal)
    {𝒜 : Set (Set (Fin (k + 1) → ℝ))}
    (hunion : sasJointSet p (supportBox a b) = ⋃₀ 𝒜) (t : ℝ) :
    sasSet p (supportBox a b) t = {x : Fin k → ℝ | jointEmbed t x ∈ ⋃₀ 𝒜} := by
  rw [sasSet_eq_preimage_jointEmbed_sasJointSet, hunion]
  rfl

/-- Given a `(k + 1)`-dimensional CAD `𝒞` and a finite subcollection `𝒜 ⊆ 𝒞` covering
`sasJointSet p (supportBox a b)`, the program output CDF `progCdf` at threshold `t` equals the
sum of the Lebesgue integrals of `prodDensity f` over the open slices `(jointEmbed t) ⁻¹' c`
for `c ∈ 𝒜`. -/
theorem progCdf_eq_sum_open_cad_cells (p : Prog k) (f : Fin k → ℝ → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nonneg : ∀ i u, 0 ≤ f i u)
    (hf_int : ∀ i, Integrable (f i) volume) {a b : Fin k → EReal}
    (hsupp : ∀ i,
      (volume.withDensity (fun u ↦ ENNReal.ofReal (f i u)))
        {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ = 0)
    {𝒞 : Set (Set (Fin (k + 1) → ℝ))} (h𝒞 : TauCeti.IsCAD (k + 1) 𝒞)
    {𝒜 : Set (Set (Fin (k + 1) → ℝ))} (h𝒜𝒞 : 𝒜 ⊆ 𝒞) (h𝒜fin : 𝒜.Finite)
    (hunion : sasJointSet p (supportBox a b) = ⋃₀ 𝒜) (t : ℝ) :
    progCdf p (fun i ↦ volume.withDensity (fun u ↦ ENNReal.ofReal (f i u))) t =
      ∑ c ∈ @Finset.filter _ (fun c ↦ IsOpen ((jointEmbed t) ⁻¹' c))
          (Classical.decPred _) h𝒜fin.toFinset,
        ∫ x in (jointEmbed t) ⁻¹' c, prodDensity f x := by
  rw [progCdf_withDensity_eq_setIntegral p f hf_meas hf_nonneg hf_int hsupp t,
    sasSet_eq_biUnion_cad_slices p a b hunion t]
  exact setIntegral_jointSlice_sUnion_eq_sum_open h𝒞 h𝒜𝒞 h𝒜fin t
    (integrable_prodDensity f hf_int)

/-- Existence form of Algorithm 2: for every program `p : Prog k`, integrable non-negative
measurable marginal densities `f i` supported on `(a i, b i)`, there exist an adapted CAD `𝒞` of
`ℝ^(k + 1)` and a finite subcollection `𝒜 ⊆ 𝒞` covering `sasJointSet p (supportBox a b)` such
that for every threshold `t : ℝ`, `progCdf` evaluates as the finite sum of integrals of
`prodDensity f` over the open `jointEmbed t`-slices of cells in `𝒜`. -/
theorem exists_open_cad_cells_progCdf_eq_sum (p : Prog k) (f : Fin k → ℝ → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nonneg : ∀ i u, 0 ≤ f i u)
    (hf_int : ∀ i, Integrable (f i) volume) {a b : Fin k → EReal}
    (hsupp : ∀ i,
      (volume.withDensity (fun u ↦ ENNReal.ofReal (f i u)))
        {u : ℝ | a i < (u : EReal) ∧ (u : EReal) < b i}ᶜ = 0) :
    ∃ (𝒞 : Set (Set (Fin (k + 1) → ℝ))) (𝒜 : Set (Set (Fin (k + 1) → ℝ)))
      (h𝒜fin : 𝒜.Finite),
      IsCADAdaptedToSets (k + 1) 𝒞 {sasJointSet p (supportBox a b)} ∧
        𝒜 ⊆ 𝒞 ∧
        sasJointSet p (supportBox a b) = ⋃₀ 𝒜 ∧
        ∀ t : ℝ,
          progCdf p (fun i ↦ volume.withDensity (fun u ↦ ENNReal.ofReal (f i u))) t =
            ∑ c ∈ @Finset.filter _ (fun c ↦ IsOpen ((jointEmbed t) ⁻¹' c))
                (Classical.decPred _) h𝒜fin.toFinset,
              ∫ x in (jointEmbed t) ⁻¹' c, prodDensity f x := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isCADAdapted_sasJointSet p a b
  obtain ⟨h𝒞_cad, h𝒞_sets⟩ := (isCADAdaptedToSets_def _ _ _).mp h𝒞
  obtain ⟨𝒜, h𝒜𝒞, hunion⟩ := h𝒞_sets (sasJointSet p (supportBox a b)) (mem_singleton _)
  have h𝒜fin : 𝒜.Finite := h𝒞_cad.finite.subset h𝒜𝒞
  exact ⟨𝒞, 𝒜, h𝒜fin, h𝒞, h𝒜𝒞, hunion, fun t ↦
    progCdf_eq_sum_open_cad_cells p f hf_meas hf_nonneg hf_int hsupp h𝒞_cad h𝒜𝒞 h𝒜fin hunion t⟩

end Papers.arxiv_2606_24514
