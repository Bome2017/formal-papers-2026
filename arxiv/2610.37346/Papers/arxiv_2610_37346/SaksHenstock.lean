module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.CylindricalDivisions

/-!
# Cylindrical Saks–Henstock Lemma, Finite Additivity, and Mode-Refinement Consistency

Formalization of Section 5 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman Premeasures:
The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"* (`arXiv:2610.37346v1`).

## Main declarations

- `Papers.arxiv_2610_37346.IsCylBoxPacking`: partial cylindrical box systems in `cylOfBox e I`
  with tags over closed subboxes and pairwise disjoint bases.
- `Papers.arxiv_2610_37346.saks_henstock`: cellwise cylindrical Saks–Henstock error inequality.
- `Papers.arxiv_2610_37346.hkIntegral_add_arbitrary`,
  `Papers.arxiv_2610_37346.hkIntegral_add_split`: finite additivity of the cylindrical
  Henstock–Kurzweil integral over box decompositions and coordinate-hyperplane cuts.
- `Papers.arxiv_2610_37346.coords_castLE`, `Papers.arxiv_2610_37346.spanOf_castLE_le`,
  `Papers.arxiv_2610_37346.coordGaussian_marginal`,
  `Papers.arxiv_2610_37346.hkIntegral_consistency_Vn_Vm`: Gaussian marginal consistency and
  invariance of cylindrical Henstock–Kurzweil integrals between `n` and `m ≥ n` modes.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Section 5):
- `\label{def:system}`: `IsCylBoxPacking`.
- `\label{thm:saks}`: `saks_henstock`.
- `\label{cor:add}`: `hkIntegral_add_arbitrary`, `hkIntegral_add_split`.
- `\label{thm:vnvm}`: `coordGaussian_marginal`, `hkIntegral_consistency_Vn_Vm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoxIntegral Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_37346

section SaksHenstockAndAdditivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A partial cylindrical box packing in `cylOfBox e I`: a finite collection of marked subboxes
`p = (t_p, J_p)` with `J_p ≤ I`, `coords e t_p ∈ Box.Icc J_p`, and pairwise disjoint bases `J_p`. -/
def IsCylBoxPacking {k : ℕ} (e : Fin k → H) (I : Box (Fin k))
    (S : Finset (H × Box (Fin k))) : Prop :=
  (∀ p ∈ S, p.2 ≤ I) ∧
    (∀ p ∈ S, HilbertCylinder.coords e p.1 ∈ Box.Icc p.2) ∧
    (S : Set (H × Box (Fin k))).PairwiseDisjoint (fun p ↦ (p.2 : Set (Fin k → ℝ)))

@[simp]
theorem isCylBoxPacking_iff {k : ℕ} (e : Fin k → H) (I : Box (Fin k))
    (S : Finset (H × Box (Fin k))) :
    IsCylBoxPacking e I S ↔
      (∀ p ∈ S, p.2 ≤ I) ∧
      (∀ p ∈ S, HilbertCylinder.coords e p.1 ∈ Box.Icc p.2) ∧
      (S : Set (H × Box (Fin k))).PairwiseDisjoint (fun p ↦ (p.2 : Set (Fin k → ℝ))) :=
  by rfl

/-- Subbox inclusion property of a partial cylindrical box packing. -/
theorem IsCylBoxPacking.le {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × Box (Fin k))} (hS : IsCylBoxPacking e I S) :
    ∀ p ∈ S, p.2 ≤ I :=
  hS.1

/-- Closed-subbox tag condition of a partial cylindrical box packing. -/
theorem IsCylBoxPacking.tag {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × Box (Fin k))} (hS : IsCylBoxPacking e I S) :
    ∀ p ∈ S, HilbertCylinder.coords e p.1 ∈ Box.Icc p.2 :=
  hS.2.1

/-- Pairwise disjointness of the subboxes in a partial cylindrical box packing. -/
theorem IsCylBoxPacking.disjoint {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × Box (Fin k))} (hS : IsCylBoxPacking e I S) :
    (S : Set (H × Box (Fin k))).PairwiseDisjoint fun p ↦ (p.2 : Set (Fin k → ℝ)) :=
  hS.2.2

variable [MeasurableSpace H] [BorelSpace H]

/-- Cylindrical Saks–Henstock lemma: for continuous `f` and `ε > 0`, there exists a calibration
`ρ > 0` such that for every `ρ`-fine partial box packing `S` in `cylOfBox e I`, the sum of norms
of the cellwise Riemann-sum errors is at most `ε`. -/
theorem saks_henstock {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (I : Box (Fin k))
    {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : Finset (H × Box (Fin k)), IsCylBoxPacking e I S →
      (∀ p ∈ S, ∀ x ∈ (HilbertCylinder.cylOfBox e p.2).set,
        ‖(HilbertCylinder.cylOfBox e p.2).proj x - (HilbertCylinder.cylOfBox e p.2).proj p.1‖ < ρ) →
      ∑ p ∈ S, ‖f (HilbertCylinder.coords e p.1) *
          ((gaussianCylindricalPremeasure H).cylMeasureReal (HilbertCylinder.cylOfBox e p.2) : ℂ) -
          ∫ y in (p.2 : Set (Fin k → ℝ)), f y ∂(coordGaussian e)‖ ≤ ε := by
  classical
  have huc : UniformContinuousOn f (Box.Icc I) :=
    I.isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨ρ, hρ, ?_⟩
  intro S hS hfine
  have hintIcc : IntegrableOn f (Box.Icc I) (coordGaussian e) :=
    ContinuousOn.integrableOn_compact I.isCompact_Icc hf.continuousOn
  have hint : ∀ p ∈ S, IntegrableOn f (p.2 : Set (Fin k → ℝ)) (coordGaussian e) := fun p hp ↦
    hintIcc.mono_set fun y hy ↦ Box.coe_subset_Icc ((hS.le p hp) hy)
  have hcell : ∀ p ∈ S,
      ‖f (HilbertCylinder.coords e p.1) *
          ((gaussianCylindricalPremeasure H).cylMeasureReal (HilbertCylinder.cylOfBox e p.2) : ℂ) -
          ∫ y in (p.2 : Set (Fin k → ℝ)), f y ∂(coordGaussian e)‖ ≤
        ε * (coordGaussian e).real (p.2 : Set (Fin k → ℝ)) := by
    intro p hp
    have hconst : f (HilbertCylinder.coords e p.1) *
        ((gaussianCylindricalPremeasure H).cylMeasureReal (HilbertCylinder.cylOfBox e p.2) : ℂ) =
        ∫ _y in (p.2 : Set (Fin k → ℝ)), f (HilbertCylinder.coords e p.1) ∂(coordGaussian e) := by
      rw [setIntegral_const, cylMeasureReal_gaussian_cylOfBox, Complex.real_smul, measureReal_def]
      ring
    have hsub : f (HilbertCylinder.coords e p.1) *
        ((gaussianCylindricalPremeasure H).cylMeasureReal (HilbertCylinder.cylOfBox e p.2) : ℂ) -
        ∫ y in (p.2 : Set (Fin k → ℝ)), f y ∂(coordGaussian e) =
        ∫ y in (p.2 : Set (Fin k → ℝ)),
          (f (HilbertCylinder.coords e p.1) - f y) ∂(coordGaussian e) := by
      rw [hconst]
      exact (integral_sub (integrable_const _) (hint p hp)).symm
    rw [hsub]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_
    intro y hy
    have hyI : y ∈ Box.Icc I := Box.coe_subset_Icc ((hS.le p hp) hy)
    have htagI : HilbertCylinder.coords e p.1 ∈ Box.Icc I :=
      Box.Icc.monotone (hS.le p hp) (hS.tag p hp)
    have hmemcell : HilbertCylinder.embed e y ∈ (HilbertCylinder.cylOfBox e p.2).set := by
      rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage, HilbertCylinder.coords_embed he]
      exact hy
    have hfine' := hfine p hp (HilbertCylinder.embed e y) hmemcell
    have hV : HilbertCylinder.spanOf e ≤ (HilbertCylinder.cylOfBox e p.2).V :=
      le_of_eq (HilbertCylinder.cylOfBox_V e p.2).symm
    have hclose :
        ‖HilbertCylinder.coords e (HilbertCylinder.embed e y) - HilbertCylinder.coords e p.1‖ < ρ :=
      lt_of_le_of_lt
        (norm_coords_sub_le_of_span_le he hV (HilbertCylinder.embed e y) p.1) hfine'
    rw [HilbertCylinder.coords_embed he] at hclose
    have hdist : dist (HilbertCylinder.coords e p.1) y < ρ := by
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      exact hclose
    have hbound := hρ' (HilbertCylinder.coords e p.1) htagI y hyI hdist
    rw [dist_eq_norm] at hbound
    exact hbound.le
  have hsum : ∑ p ∈ S, (coordGaussian e).real (p.2 : Set (Fin k → ℝ)) ≤ 1 := by
    have h1 : ∑ p ∈ S, coordGaussian e (p.2 : Set (Fin k → ℝ)) =
        coordGaussian e (⋃ p ∈ S, (p.2 : Set (Fin k → ℝ))) :=
      (measure_biUnion_finset hS.disjoint fun p _ ↦ p.2.measurableSet_coe).symm
    have h2 : ∑ p ∈ S, (coordGaussian e).real (p.2 : Set (Fin k → ℝ)) =
        (coordGaussian e).real (⋃ p ∈ S, (p.2 : Set (Fin k → ℝ))) := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _), h1]
    rw [h2]
    exact measureReal_le_one
  calc ∑ p ∈ S, ‖f (HilbertCylinder.coords e p.1) *
        ((gaussianCylindricalPremeasure H).cylMeasureReal (HilbertCylinder.cylOfBox e p.2) : ℂ) -
        ∫ y in (p.2 : Set (Fin k → ℝ)), f y ∂(coordGaussian e)‖
      ≤ ∑ p ∈ S, ε * (coordGaussian e).real (p.2 : Set (Fin k → ℝ)) := Finset.sum_le_sum hcell
    _ = ε * ∑ p ∈ S, (coordGaussian e).real (p.2 : Set (Fin k → ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hsum hε.le
    _ = ε := mul_one ε

/-- Finite additivity of the cylindrical Henstock–Kurzweil integral over an arbitrary finite
partition of `I` into pairwise disjoint subboxes. -/
theorem hkIntegral_add_arbitrary {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I : Box (Fin k)) {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) {T : Finset (Box (Fin k))}
    (hle : ∀ J ∈ T, J ≤ I)
    (hdisj : (T : Set (Box (Fin k))).PairwiseDisjoint fun J ↦ (J : Set (Fin k → ℝ)))
    (hcover : (⋃ J ∈ T, (J : Set (Fin k → ℝ))) = (I : Set (Fin k → ℝ))) :
    HKIntegrableArbWith e (gaussianCylindricalPremeasure H)
      (fun x ↦ f (HilbertCylinder.coords e x)) I
      (∑ J ∈ T, ∫ y in (J : Set (Fin k → ℝ)), f y ∂(coordGaussian e)) := by
  have hintIcc : IntegrableOn f (Box.Icc I) (coordGaussian e) :=
    ContinuousOn.integrableOn_compact I.isCompact_Icc hf.continuousOn
  have hint : ∀ J ∈ T, IntegrableOn f (J : Set (Fin k → ℝ)) (coordGaussian e) := fun J hJ ↦
    hintIcc.mono_set fun y hy ↦ Box.coe_subset_Icc ((hle J hJ) hy)
  have hsplit : ∫ y in (I : Set (Fin k → ℝ)), f y ∂(coordGaussian e) =
      ∑ J ∈ T, ∫ y in (J : Set (Fin k → ℝ)), f y ∂(coordGaussian e) := by
    rw [← hcover]
    exact integral_biUnion_finset T (fun J _ ↦ J.measurableSet_coe) hdisj hint
  rw [← hsplit]
  exact HKIntegrable_arbitrary_division he I hf

/-- Additivity of the cylindrical Henstock–Kurzweil integral under cutting a box by a coordinate
hyperplane `y i = c`. -/
theorem hkIntegral_add_split {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    {I : Box (Fin k)} {i : Fin k} {c : ℝ} {f : (Fin k → ℝ) → ℂ} (hf : Continuous f)
    (hc : I.lower i < c) (hc' : c < I.upper i) :
    HKIntegrableArbWith e (gaussianCylindricalPremeasure H)
      (fun x ↦ f (HilbertCylinder.coords e x)) I
      ((∫ y in (boxSplitLower I i c hc : Set (Fin k → ℝ)), f y ∂(coordGaussian e)) +
        ∫ y in (boxSplitUpper I i c hc' : Set (Fin k → ℝ)), f y ∂(coordGaussian e)) := by
  classical
  have hdisj := disjoint_boxSplit hc hc'
  have hunion := union_boxSplit hc hc'
  have hne : boxSplitLower I i c hc ≠ boxSplitUpper I i c hc' := by
    intro hEq
    have hdisj' := hdisj
    rw [hEq] at hdisj'
    obtain ⟨y, hy⟩ := (boxSplitUpper I i c hc').nonempty_coe
    exact (Set.disjoint_left.1 hdisj' hy) hy
  have h := hkIntegral_add_arbitrary he I hf
    (T := {boxSplitLower I i c hc, boxSplitUpper I i c hc'})
    (fun J hJ ↦ by
      rcases Finset.mem_insert.1 hJ with rfl | hJ
      · exact boxSplitLower_le hc hc'
      · rw [Finset.mem_singleton.1 hJ]
        exact boxSplitUpper_le hc hc')
    (fun J hJ K hK hJK ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hJ hK
      rcases hJ with rfl | rfl <;> rcases hK with rfl | rfl
      · exact absurd rfl hJK
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hJK)
    (by
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
      exact hunion)
  rwa [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at h

omit [MeasurableSpace H] [BorelSpace H] in
/-- Restriction of coordinates from `m` modes to the first `n ≤ m` modes. -/
theorem coords_castLE {n m : ℕ} (E : Fin m → H) (h : n ≤ m) (x : H) :
    HilbertCylinder.coords (fun i : Fin n ↦ E (Fin.castLE h i)) x =
      fun i ↦ HilbertCylinder.coords E x (Fin.castLE h i) := by
  ext i
  simp

omit [MeasurableSpace H] [BorelSpace H] in
/-- Inclusion of spans `spanOf (E ∘ castLE h) ≤ spanOf E` for `n ≤ m`. -/
theorem spanOf_castLE_le {n m : ℕ} (E : Fin m → H) (h : n ≤ m) :
    HilbertCylinder.spanOf (fun i : Fin n ↦ E (Fin.castLE h i)) ≤ HilbertCylinder.spanOf E := by
  rw [HilbertCylinder.spanOf_def, HilbertCylinder.spanOf_def, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  exact Submodule.subset_span (Set.mem_range_self (Fin.castLE h i))

/-- Marginal property of coordinate Gaussian measures under coordinate restriction from `m` modes
to the first `n ≤ m` modes. -/
theorem coordGaussian_marginal {n m : ℕ} (E : Fin m → H) (h : n ≤ m) :
    Measure.map (fun y : Fin m → ℝ ↦ fun i : Fin n ↦ y (Fin.castLE h i)) (coordGaussian E) =
      coordGaussian (fun i : Fin n ↦ E (Fin.castLE h i)) := by
  have hmeas : Measurable fun y : Fin m → ℝ ↦ fun i : Fin n ↦ y (Fin.castLE h i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE h i)
  rw [coordGaussian_def, Measure.map_map hmeas (HilbertCylinder.measurable_coords E)]
  have hcomp :
      ((fun y : Fin m → ℝ ↦ fun i : Fin n ↦ y (Fin.castLE h i)) ∘ HilbertCylinder.coords E) =
        HilbertCylinder.coords (fun i : Fin n ↦ E (Fin.castLE h i)) := by
    funext x
    exact (coords_castLE E h x).symm
  rw [hcomp]
  exact map_coords_gaussianOn (spanOf_castLE_le E h)

/-- Consistency between `n` and `m ≥ n` modes: the integral of `f ∘ coords` over a cylinder
described via the first `n` modes equals its integral over the same cylinder described via all
`m` modes. -/
theorem hkIntegral_consistency_Vn_Vm {n m : ℕ} {E : Fin m → H} (h : n ≤ m)
    (I₀ : Box (Fin n)) {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) :
    ∫ y in (I₀ : Set (Fin n → ℝ)), f y ∂(coordGaussian (fun i : Fin n ↦ E (Fin.castLE h i))) =
      ∫ z in {w : Fin m → ℝ | (fun i : Fin n ↦ w (Fin.castLE h i)) ∈ (I₀ : Set (Fin n → ℝ))},
        f (fun i : Fin n ↦ z (Fin.castLE h i)) ∂(coordGaussian E) := by
  have hmeas : Measurable fun y : Fin m → ℝ ↦ fun i : Fin n ↦ y (Fin.castLE h i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE h i)
  rw [← coordGaussian_marginal E h, Measure.restrict_map hmeas I₀.measurableSet_coe,
    integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  rfl

end SaksHenstockAndAdditivity

end Papers.arxiv_2610_37346
