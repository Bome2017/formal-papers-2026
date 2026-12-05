module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhou, "Spectrality of convolution and
   product measures: a block decomposition approach", arXiv:2610.33987,
   https://arxiv.org/abs/2610.33987. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_33987/README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import Papers.arxiv_2610_33987.FourierSum

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectrality of Unit-Cube Convolutions via Block Decomposition

Formalizes Subsection 2.3 (Theorem 2.8 / Theorem 1.2) of Ting Zhou, *Spectrality of convolution
and product measures: a block decomposition approach* (`arXiv:2610.33987`): for every dimension
$d \ge 0$ and every Borel probability measure $\nu$ on $\mathbb{R}^d$, if
$L_{[0,1]^d} * \nu$ is spectral, then $\nu$ is spectral (with no compact-support assumption on
$\nu$).

## Main declarations

* `Papers.arxiv_2610_33987.unitSegmentCoordMeasure`,
  `Papers.arxiv_2610_33987.fourierMeasure_unitSegmentCoordMeasure`,
  `Papers.arxiv_2610_33987.fourierMeasure_unitSegmentCoordMeasure_zero`,
  `Papers.arxiv_2610_33987.fourierMeasure_unitSegmentCoordMeasure_eq_zero_iff`:
  the uniform coordinate unit-segment measures
  $\sigma_j = \delta_{0^{j-1}} \times L_{[0,1]} \times \delta_{0^{d-j}}$ and their Fourier
  transforms.
* `Papers.arxiv_2610_33987.isSpectralMeasure_of_isSpectralMeasure_unitSegmentCoordMeasure_conv`:
  single-coordinate factor cancellation: if $\sigma_j * \eta$ is spectral, then $\eta$ is
  spectral.
* `Papers.arxiv_2610_33987.convUnitSegments`,
  `Papers.arxiv_2610_33987.convUnitSegments_eq_restrict_unitCube`:
  factorization $L_{[0,1]^d} = \sigma_0 * \cdots * \sigma_{d-1}$.
* `Papers.arxiv_2610_33987.thm2_8`, `Papers.arxiv_2610_33987.thm1_2`:
  spectrality of $L_{[0,1]^d} * \nu$ implies spectrality of $\nu$.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Theorem 2.8: `thm2_8`, proved via
    `isSpectralMeasure_of_isSpectralMeasure_unitSegmentCoordMeasure_conv` (Steps 1–3) and
    `convUnitSegments_eq_restrict_unitCube`.
  * Theorem 1.2: `thm1_2`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

namespace Papers.arxiv_2610_33987

/-! ### Coordinate unit-segment measures and their Fourier transforms -/

section UnitSegment

/-- The uniform probability measure on the $j$-th unit coordinate segment
$\sigma_j = \delta_{0^{j-1}} \times L_{[0,1]} \times \delta_{0^{d-j}}$ in $\mathbb{R}^d$,
realized uniformly across all dimensions as the pushforward of Lebesgue measure on $[0, 1]$ along
$t \mapsto t e_j$. -/
@[expose] def unitSegmentCoordMeasure (d : ℕ) (j : Fin d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).map (fun t ↦ EuclideanSpace.single j t)

lemma unitSegmentCoordMeasure_def (d : ℕ) (j : Fin d) :
    unitSegmentCoordMeasure d j =
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t ↦ EuclideanSpace.single j t) :=
  rfl

private def unitSegFourier (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I) * (u : ℂ) * (t : ℂ))

private lemma unitSegFourier_zero : unitSegFourier 0 = 1 := by
  simp [unitSegFourier]

private lemma unitSegFourier_eq_zero_iff (u : ℝ) :
    unitSegFourier u = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ u = (k : ℝ) := by
  by_cases hu : u = 0
  · subst hu
    rw [unitSegFourier_zero]
    simp [eq_comm]
  · let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I) * (u : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (neg_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr hu)
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hint : unitSegFourier u = (Complex.exp c - 1) / c := by
      rw [unitSegFourier]
      have hcongr : (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (u : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) := by
        ext t
        dsimp only [c]
      rw [hcongr, integral_exp_mul_complex hc, Complex.ofReal_one, mul_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hint, div_eq_zero_iff, or_iff_left hc, sub_eq_zero, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_, ?_⟩
      · intro h0
        have hn0 : n = 0 := neg_eq_zero.mp h0
        subst hn0
        simp only [Int.cast_zero, zero_mul] at hn
        exact hc hn
      · have him := congrArg Complex.im hn
        have hlhs : c.im = -(2 * Real.pi * u) := by
          have hc' : c = ((-(2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by
            dsimp only [c]; push_cast; ring
          rw [hc', Complex.mul_I_im, Complex.ofReal_re]
        have hrhs : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
          have hr' : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hr', Complex.mul_I_im, Complex.ofReal_re]
        rw [hlhs, hrhs] at him
        have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have hcancel : -u = (n : ℝ) := mul_left_cancel₀ hpi (by linarith)
        push_cast
        linarith
    · rintro ⟨k, _, rfl⟩
      refine ⟨-k, ?_⟩
      dsimp only [c]
      push_cast
      ring

private lemma unitSegFourier_ne_zero_of_not_int {u : ℝ} (hu : ∀ k : ℤ, k ≠ 0 → u ≠ (k : ℝ)) :
    unitSegFourier u ≠ 0 := by
  rw [ne_eq, unitSegFourier_eq_zero_iff]
  rintro ⟨k, hk0, hku⟩
  exact hu k hk0 hku

private lemma measurable_single_coord (d : ℕ) (j : Fin d) :
    Measurable (fun t : ℝ ↦ EuclideanSpace.single j t) := by
  classical
  have hpi : Continuous (fun t : ℝ ↦ (Pi.single j t : Fin d → ℝ)) :=
    continuous_pi fun i ↦ by
      by_cases h : i = j
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id'
      · simp [h, continuous_const]
  have hcont : Continuous (fun t : ℝ ↦ EuclideanSpace.single j t) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous.comp hpi
  exact hcont.measurable

/-- Each coordinate unit-segment measure is a Borel probability measure. -/
instance instIsProbabilityMeasureUnitSegmentCoordMeasure (d : ℕ) (j : Fin d) :
    IsProbabilityMeasure (unitSegmentCoordMeasure d j) := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have hmeas : AEMeasurable (fun t : ℝ ↦ EuclideanSpace.single j t)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    (measurable_single_coord d j).aemeasurable
  rw [unitSegmentCoordMeasure_def]
  infer_instance

/-- The Fourier transform of `unitSegmentCoordMeasure d j` evaluates to the one-dimensional
unit-cube Fourier transform along the $j$-th frequency coordinate. -/
theorem fourierMeasure_unitSegmentCoordMeasure (d : ℕ) (j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (unitSegmentCoordMeasure d j) ξ =
      fourierMeasure (volume.restrict (unitCubeIcc 1)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ j)) := by
  rw [unitSegmentCoordMeasure_def, fourierMeasure_def,
    integral_map (measurable_single_coord d j).aemeasurable
      (measurable_expChar ξ).aestronglyMeasurable,
    ← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def 1,
    fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one),
    Fin.prod_univ_one]
  change (∫ t in Set.Icc (0 : ℝ) 1, expChar ξ (EuclideanSpace.single j t)) =
    ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ j * t : ℝ) * Complex.I)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [expChar_def, EuclideanSpace.inner_single_right]
  simp only [conj_trivial]
  congr 1
  push_cast
  ring

private lemma fourierMeasure_unitSegmentCoordMeasure_eq_unitSegFourier (d : ℕ) (j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (unitSegmentCoordMeasure d j) ξ = unitSegFourier (ξ j) := by
  rw [fourierMeasure_unitSegmentCoordMeasure, ← volume_restrict_unitCubeIco_eq 1,
    unitCubeIco_def 1,
    fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one),
    Fin.prod_univ_one, unitSegFourier]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  push_cast
  ring

/-- The Fourier transform of `unitSegmentCoordMeasure d j` equals `1` whenever `ξ j = 0`. -/
theorem fourierMeasure_unitSegmentCoordMeasure_zero {d : ℕ} {j : Fin d}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ j = 0) :
    fourierMeasure (unitSegmentCoordMeasure d j) ξ = 1 := by
  rw [fourierMeasure_unitSegmentCoordMeasure_eq_unitSegFourier, hξ, unitSegFourier_zero]

/-- Characterization of the Fourier zero set of `unitSegmentCoordMeasure d j`:
$\widehat{\sigma_j}(\xi) = 0$ if and only if $\xi_j \in \mathbb{Z} \setminus \{0\}$. -/
theorem fourierMeasure_unitSegmentCoordMeasure_eq_zero_iff {d : ℕ} {j : Fin d}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    fourierMeasure (unitSegmentCoordMeasure d j) ξ = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ ξ j = (k : ℝ) := by
  rw [fourierMeasure_unitSegmentCoordMeasure_eq_unitSegFourier, unitSegFourier_eq_zero_iff]

/-- Bessel bound on a single integer coset for `unitSegFourier`. -/
private lemma summable_and_tsum_unitSegFourier_sq_le_one {A : Set ℝ} {c : ℝ}
    (hA : A ⊆ (· + c) '' Set.range (Int.cast : ℤ → ℝ)) (u : ℝ) :
    Summable (fun a : A ↦ ‖unitSegFourier (u + a.1)‖ ^ 2) ∧
      (∑' a : A, ‖unitSegFourier (u + a.1)‖ ^ 2) ≤ 1 := by
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitCubeIcc 1)
  let Λ₁ : Set (EuclideanSpace ℝ (Fin 1)) := Set.range (zLatticeVec (d := 1))
  have hspec₁ : IsSpectralPair μ₁ Λ₁ := isSpectralPair_restrict_unitCube 1
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ u + c)
  have hsum₁ : Summable (fun z : Λ₁ ↦ ‖fourierMeasure μ₁ (u₀ + z.1)‖ ^ 2) :=
    summable_norm_fourierMeasure_sq_of_orthonormal hspec₁.orthonormal u₀
  have htot₁ : (∑' z : Λ₁, ‖fourierMeasure μ₁ (u₀ + z.1)‖ ^ 2) = 1 := by
    rw [← spectralSum_def, (lem2_2_ii μ₁ Λ₁).mp hspec₁ u₀]
  have hex : ∀ a : A, ∃ k : ℤ, (k : ℝ) + c = a.1 := fun a ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hA a.2
    exact ⟨k, hk⟩
  choose k hk using hex
  let φ : A → Λ₁ := fun a ↦ ⟨zLatticeVec (fun _ : Fin 1 ↦ k a), ⟨_, rfl⟩⟩
  have hφ_inj : Function.Injective φ := fun a₁ a₂ h12 ↦ by
    have hz : zLatticeVec (fun _ : Fin 1 ↦ k a₁) = zLatticeVec (fun _ : Fin 1 ↦ k a₂) :=
      congrArg Subtype.val h12
    have h0 : k a₁ = k a₂ := congrFun (zLatticeVec_injective 1 hz) 0
    apply Subtype.ext
    rw [← hk a₁, ← hk a₂, h0]
  have hterm : ∀ a : A,
      ‖fourierMeasure μ₁ (u₀ + (φ a).1)‖ ^ 2 = ‖unitSegFourier (u + a.1)‖ ^ 2 := fun a ↦ by
    congr 2
    have hvec : u₀ + (φ a).1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ u + a.1) := by
      ext i
      fin_cases i
      change (u + c) + (k a : ℝ) = u + a.1
      linarith [hk a]
    rw [hvec]
    dsimp only [μ₁]
    rw [← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def 1,
      fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ zero_le_one),
      Fin.prod_univ_one, unitSegFourier]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    push_cast
    ring
  have hfun : ((fun z : Λ₁ ↦ ‖fourierMeasure μ₁ (u₀ + z.1)‖ ^ 2) ∘ φ) =
      fun a : A ↦ ‖unitSegFourier (u + a.1)‖ ^ 2 := funext hterm
  have hsumm_a : Summable (fun a : A ↦ ‖unitSegFourier (u + a.1)‖ ^ 2) := by
    have hcomp := hsum₁.comp_injective hφ_inj
    rwa [hfun] at hcomp
  refine ⟨hsumm_a, ?_⟩
  have hle := tsum_comp_le_tsum_of_inj hsum₁ (fun _ ↦ sq_nonneg _) hφ_inj
  rwa [hfun, htot₁] at hle

end UnitSegment

/-! ### Single-coordinate factor cancellation (Steps 1–3 of Theorem 2.8) -/

section SingleCoordinateCancellation

private abbrev unitModSubgroup : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)

private def unitModQuot : ℝ →+ ℝ ⧸ unitModSubgroup := QuotientAddGroup.mk' unitModSubgroup

private def coordCosetIndex {d : ℕ} (j : Fin d) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (ℝ ⧸ unitModSubgroup) :=
  {q | ∃ l ∈ Λ, unitModQuot (l j) = q}

private def coordCosetBlock {d : ℕ} (j : Fin d) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (i : coordCosetIndex j Λ) : Set ℝ :=
  {a : ℝ | (∃ l ∈ Λ, l j = a) ∧ unitModQuot a = i.1}

private def coordFiber {d : ℕ} (j : Fin d) (Λ : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {l ∈ Λ | l j = a}

private lemma coordCosetBlock_nonempty {d : ℕ} (j : Fin d)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (i : coordCosetIndex j Λ) :
    (coordCosetBlock j Λ i).Nonempty := by
  obtain ⟨l, hlΛ, hπ⟩ := i.2
  exact ⟨l j, ⟨⟨l, hlΛ, rfl⟩, hπ⟩⟩

private lemma coordCosetBlock_subset_coset {d : ℕ} (j : Fin d)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (i : coordCosetIndex j Λ) :
    ∃ c : ℝ, coordCosetBlock j Λ i ⊆ (· + c) '' Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨c, _, hπc⟩ := coordCosetBlock_nonempty j Λ i
  refine ⟨c, fun a ha ↦ ?_⟩
  have hdiff : a - c ∈ unitModSubgroup :=
    (QuotientAddGroup.eq_iff_sub_mem).mp (ha.2.trans hπc.symm)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hdiff
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨(k : ℝ), ⟨k, rfl⟩, by linarith⟩

private lemma coordFiber_isOrthogonalSet {d : ℕ} (j : Fin d)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horthΛ : IsOrthogonalSet (unitSegmentCoordMeasure d j ∗ η) Λ) (a : ℝ) :
    IsOrthogonalSet η (coordFiber j Λ a) := by
  rw [isOrthogonalSet_iff_fourierZeroSet]
  intro l₁ hl₁ l₂ hl₂ hne
  rw [mem_fourierZeroSet_iff]
  have h0 : fourierMeasure (unitSegmentCoordMeasure d j ∗ η) (l₂ - l₁) = 0 :=
    (isOrthogonalSet_iff_fourierZeroSet _ _).mp horthΛ l₁ hl₁.1 l₂ hl₂.1 hne
  rw [fourierMeasure_conv, fourierMeasure_unitSegmentCoordMeasure_zero
    (by simp [hl₁.2, hl₂.2]), one_mul] at h0
  exact h0

private lemma iUnion_coordFiber_isOrthogonalSet {d : ℕ} (j : Fin d)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horthΛ : IsOrthogonalSet (unitSegmentCoordMeasure d j ∗ η) Λ)
    (f : coordCosetIndex j Λ → ℝ) (hf : ∀ i, f i ∈ coordCosetBlock j Λ i) :
    IsOrthogonalSet η (⋃ i : coordCosetIndex j Λ, coordFiber j Λ (f i)) := by
  rw [isOrthogonalSet_iff_fourierZeroSet]
  intro l₁ hl₁ l₂ hl₂ hne
  rw [mem_fourierZeroSet_iff]
  obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp hl₁
  obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp hl₂
  by_cases hi : i₁ = i₂
  · subst hi
    exact (isOrthogonalSet_iff_fourierZeroSet _ _).mp
      (coordFiber_isOrthogonalSet j η horthΛ (f i₁)) l₁ hi₁ l₂ hi₂ hne
  · have h0 : fourierMeasure (unitSegmentCoordMeasure d j ∗ η) (l₂ - l₁) = 0 :=
      (isOrthogonalSet_iff_fourierZeroSet _ _).mp horthΛ l₁ hi₁.1 l₂ hi₂.1 hne
    rw [fourierMeasure_conv, fourierMeasure_unitSegmentCoordMeasure_eq_unitSegFourier,
      mul_eq_zero] at h0
    refine h0.resolve_left (unitSegFourier_ne_zero_of_not_int fun k _ hkj ↦ hi ?_)
    have hsub_mem : l₂ j - l₁ j ∈ unitModSubgroup := by
      rw [PiLp.sub_apply] at hkj
      rw [hkj]
      exact ⟨k, by simp⟩
    have hπ_eq : unitModQuot (l₂ j) = unitModQuot (l₁ j) :=
      (QuotientAddGroup.eq_iff_sub_mem).mpr hsub_mem
    apply Subtype.ext
    rw [← (hf i₂).2, ← (hf i₁).2, ← hi₂.2, ← hi₁.2, hπ_eq]

private def sigmaCoordFiberEquiv {d : ℕ} (j : Fin d) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    (Σ p : Σ i : coordCosetIndex j Λ, coordCosetBlock j Λ i, coordFiber j Λ p.2.1) ≃ Λ where
  toFun x := ⟨x.2.1, x.2.2.1⟩
  invFun l :=
    let i : coordCosetIndex j Λ := ⟨unitModQuot (l.1 j), ⟨l.1, l.2, rfl⟩⟩
    let a : coordCosetBlock j Λ i := ⟨l.1 j, ⟨⟨l.1, l.2, rfl⟩, rfl⟩⟩
    ⟨⟨i, a⟩, ⟨l.1, ⟨l.2, rfl⟩⟩⟩
  left_inv := fun ⟨⟨⟨i, hi⟩, ⟨a, ha⟩⟩, ⟨l, hlΛ, hla⟩⟩ ↦ by
    have ha_eq : a = l j := hla.symm
    have ha' : unitModQuot (l j) = i := by
      have h2 := ha.2
      rw [ha_eq] at h2
      exact h2
    have hi_eq : i = unitModQuot (l j) := ha'.symm
    subst ha_eq
    subst hi_eq
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private def coordBlockSum {d : ℕ} (j : Fin d) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) (a : ℝ) : ℝ :=
  spectralSum η (coordFiber j Λ a) ξ

private def coordBlockSup {d : ℕ} (j : Fin d) (η : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d))
    (i : coordCosetIndex j Λ) : ℝ :=
  ⨆ a : coordCosetBlock j Λ i, coordBlockSum j η Λ ξ a.1

private lemma summable_and_tsum_coordBlockSup_le_one {d : ℕ} (j : Fin d)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horthΛ : IsOrthogonalSet (unitSegmentCoordMeasure d j ∗ η) Λ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable (coordBlockSup j η Λ ξ) ∧
      (∑' i : coordCosetIndex j Λ, coordBlockSup j η Λ ξ i) ≤ 1 := by
  have hq_nn : ∀ a, 0 ≤ coordBlockSum j η Λ ξ a := fun a ↦
    spectralSum_nonneg η (coordFiber j Λ a) ξ
  have hq_le : ∀ a : ℝ, coordBlockSum j η Λ ξ a ≤ 1 := fun a ↦
    ((lem2_2_i η (coordFiber j Λ a)).mp (coordFiber_isOrthogonalSet j η horthΛ a) ξ).2
  have hq_bdd : ∀ i : coordCosetIndex j Λ,
      BddAbove (Set.range fun a : coordCosetBlock j Λ i ↦ coordBlockSum j η Λ ξ a.1) := fun i ↦
    ⟨1, by rintro _ ⟨a, rfl⟩; exact hq_le a.1⟩
  have hM_nn : ∀ i : coordCosetIndex j Λ, 0 ≤ coordBlockSup j η Λ ξ i := fun i ↦ by
    obtain ⟨a₀, ha₀⟩ := coordCosetBlock_nonempty j Λ i
    exact (hq_nn a₀).trans (le_ciSup (hq_bdd i) ⟨a₀, ha₀⟩)
  have hM_fin_le : ∀ F : Finset (coordCosetIndex j Λ),
      ∑ i ∈ F, coordBlockSup j η Λ ξ i ≤ 1 := fun F ↦ by
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
      have hex_a : ∀ i : coordCosetIndex j Λ,
          ∃ a : coordCosetBlock j Λ i,
            coordBlockSup j η Λ ξ i - ε / F.card < coordBlockSum j η Λ ξ a.1 := fun i ↦ by
        have : Nonempty (coordCosetBlock j Λ i) := (coordCosetBlock_nonempty j Λ i).to_subtype
        exact exists_lt_of_lt_ciSup
          (sub_lt_self (coordBlockSup j η Λ ξ i) (div_pos hε hFpos))
      choose a_ch ha_ch using hex_a
      let ΓF : Set (EuclideanSpace ℝ (Fin d)) :=
        ⋃ i : coordCosetIndex j Λ, coordFiber j Λ (a_ch i).1
      have hΓF_orth : IsOrthogonalSet η ΓF :=
        iUnion_coordFiber_isOrthogonalSet j η horthΛ (fun i ↦ (a_ch i).1) (fun i ↦ (a_ch i).2)
      let ψ : (Σ i : F, coordFiber j Λ (a_ch i.1).1) → ΓF :=
        fun p ↦ ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1.1, p.2.2⟩⟩
      have hψ_inj : Function.Injective ψ := fun ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ h12 ↦ by
        have hl : l₁.1 = l₂.1 := congrArg Subtype.val h12
        have hi : i₁.1 = i₂.1 := by
          apply Subtype.ext
          rw [← (a_ch i₁.1).2.2, ← (a_ch i₂.1).2.2, ← l₁.2.2, ← l₂.2.2, hl]
        have hiF : i₁ = i₂ := Subtype.ext hi
        subst hiF
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hl))
      have hsum_le_Γ :
          ∑ i ∈ F, coordBlockSum j η Λ ξ (a_ch i).1 ≤ spectralSum η ΓF ξ := by
        have hsumm_Γ : Summable (fun l : ΓF ↦ ‖fourierMeasure η (ξ + l.1)‖ ^ 2) :=
          ((lem2_2_i η ΓF).mp hΓF_orth ξ).1
        have hsumm_ψ : Summable (fun p : Σ i : F, coordFiber j Λ (a_ch i.1).1 ↦
            ‖fourierMeasure η (ξ + (ψ p).1)‖ ^ 2) :=
          hsumm_Γ.comp_injective hψ_inj
        have hcomp := tsum_comp_le_tsum_of_inj hsumm_Γ (fun _ ↦ sq_nonneg _) hψ_inj
        change (∑' p : Σ i : F, coordFiber j Λ (a_ch i.1).1,
          ‖fourierMeasure η (ξ + (ψ p).1)‖ ^ 2) ≤ _ at hcomp
        rw [hsumm_ψ.tsum_sigma' (fun i ↦ hsumm_ψ.comp_injective sigma_mk_injective),
          tsum_fintype, Finset.sum_coe_sort F (fun i ↦
            ∑' l : coordFiber j Λ (a_ch i).1, ‖fourierMeasure η (ξ + l.1)‖ ^ 2)] at hcomp
        simpa only [Function.comp_apply, spectralSum_def, coordBlockSum, ψ] using hcomp
      have hΓ_le_one : spectralSum η ΓF ξ ≤ 1 := ((lem2_2_i η ΓF).mp hΓF_orth ξ).2
      calc ∑ i ∈ F, coordBlockSup j η Λ ξ i
          ≤ ∑ i ∈ F, (coordBlockSum j η Λ ξ (a_ch i).1 + ε / F.card) :=
            Finset.sum_le_sum fun i _ ↦ by linarith [ha_ch i]
        _ = (∑ i ∈ F, coordBlockSum j η Λ ξ (a_ch i).1) + ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_div_cancel₀ _ hFpos.ne']
        _ ≤ 1 + ε := by linarith
  have hM_summ : Summable (coordBlockSup j η Λ ξ) := summable_of_sum_le hM_nn hM_fin_le
  exact ⟨hM_summ, hM_summ.tsum_le_of_sum_le hM_fin_le⟩

private lemma double_tsum_coordBlockSum_eq_one {d : ℕ} (j : Fin d)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsSpectralPair (unitSegmentCoordMeasure d j ∗ η) Λ)
    (horthΛ : IsOrthogonalSet (unitSegmentCoordMeasure d j ∗ η) Λ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑' i : coordCosetIndex j Λ, ∑' a : coordCosetBlock j Λ i,
      ‖unitSegFourier (ξ j + a.1)‖ ^ 2 * coordBlockSum j η Λ ξ a.1) = 1 := by
  let eΛ := sigmaCoordFiberEquiv j Λ
  have hsummΛ : Summable (fun l : Λ ↦
      ‖fourierMeasure (unitSegmentCoordMeasure d j ∗ η) (ξ + l.1)‖ ^ 2) :=
    ((lem2_2_i _ Λ).mp horthΛ ξ).1
  have htsΛ : (∑' l : Λ,
      ‖fourierMeasure (unitSegmentCoordMeasure d j ∗ η) (ξ + l.1)‖ ^ 2) = 1 := by
    rw [← spectralSum_def, (lem2_2_ii _ Λ).mp hΛ ξ]
  have henn : (∑' l : Λ,
      ENNReal.ofReal (‖fourierMeasure (unitSegmentCoordMeasure d j ∗ η) (ξ + l.1)‖ ^ 2)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsummΛ, htsΛ, ENNReal.ofReal_one]
  rw [← eΛ.tsum_eq, tsum_sigma', tsum_sigma'] at henn
  have hterm_enn : ∀ (i : coordCosetIndex j Λ) (a : coordCosetBlock j Λ i),
      (∑' l : coordFiber j Λ a.1,
        ENNReal.ofReal (‖fourierMeasure (unitSegmentCoordMeasure d j ∗ η)
          (ξ + (eΛ ⟨⟨i, a⟩, l⟩).1)‖ ^ 2)) =
      ENNReal.ofReal (‖unitSegFourier (ξ j + a.1)‖ ^ 2 * coordBlockSum j η Λ ξ a.1) := fun i a ↦ by
    have hsumm_l : Summable (fun l : coordFiber j Λ a.1 ↦ ‖fourierMeasure η (ξ + l.1)‖ ^ 2) :=
      ((lem2_2_i η (coordFiber j Λ a.1)).mp
        (coordFiber_isOrthogonalSet j η horthΛ a.1) ξ).1
    have hcongr_l : ∀ l : coordFiber j Λ a.1,
        ENNReal.ofReal (‖fourierMeasure (unitSegmentCoordMeasure d j ∗ η)
          (ξ + (eΛ ⟨⟨i, a⟩, l⟩).1)‖ ^ 2) =
        ENNReal.ofReal (‖unitSegFourier (ξ j + a.1)‖ ^ 2) *
          ENNReal.ofReal (‖fourierMeasure η (ξ + l.1)‖ ^ 2) := fun l ↦ by
      change ENNReal.ofReal (‖fourierMeasure (unitSegmentCoordMeasure d j ∗ η) (ξ + l.1)‖ ^ 2) = _
      rw [fourierMeasure_conv, fourierMeasure_unitSegmentCoordMeasure_eq_unitSegFourier,
        PiLp.add_apply, l.2.2, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hcongr_l]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_l,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← spectralSum_def, ← coordBlockSum]
  simp_rw [hterm_enn] at henn
  have hsumm_inner : ∀ i : coordCosetIndex j Λ,
      Summable (fun a : coordCosetBlock j Λ i ↦
        ‖unitSegFourier (ξ j + a.1)‖ ^ 2 * coordBlockSum j η Λ ξ a.1) := fun i ↦ by
    obtain ⟨c, hc⟩ := coordCosetBlock_subset_coset j Λ i
    have hseg := (summable_and_tsum_unitSegFourier_sq_le_one hc (ξ j)).1
    refine hseg.of_nonneg_of_le
      (fun a ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg η _ ξ))
      (fun a ↦ mul_le_of_le_one_right (sq_nonneg _)
        (((lem2_2_i η (coordFiber j Λ a.1)).mp
          (coordFiber_isOrthogonalSet j η horthΛ a.1) ξ).2))
  have henn2 : (∑' i : coordCosetIndex j Λ,
      ENNReal.ofReal (∑' a : coordCosetBlock j Λ i,
        ‖unitSegFourier (ξ j + a.1)‖ ^ 2 * coordBlockSum j η Λ ξ a.1)) = 1 := by
    refine (tsum_congr fun i ↦ ?_).trans henn
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg η _ ξ)) (hsumm_inner i)
  have hsumm_outer : Summable (fun i : coordCosetIndex j Λ ↦
      ∑' a : coordCosetBlock j Λ i,
        ‖unitSegFourier (ξ j + a.1)‖ ^ 2 * coordBlockSum j η Λ ξ a.1) := by
    refine summable_of_sum_le
      (fun i ↦ tsum_nonneg fun a ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg η _ ξ))
      (fun F ↦ ENNReal.ofReal_le_one.mp ?_)
    rw [ENNReal.ofReal_sum_of_nonneg, ← henn2]
    · exact sum_le_tsum F
    · intro i _
      exact tsum_nonneg fun a ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg η _ ξ)
  have htr := congrArg ENNReal.toReal
    (henn2 ▸ ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ tsum_nonneg fun a ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg η _ ξ))
      hsumm_outer)
  rwa [ENNReal.toReal_ofReal
    (tsum_nonneg fun i ↦ tsum_nonneg fun a ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg η _ ξ)),
    ENNReal.toReal_one] at htr

private lemma step2_bessel_equality {d : ℕ} (j : Fin d)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsSpectralPair (unitSegmentCoordMeasure d j ∗ η) Λ)
    (horthΛ : IsOrthogonalSet (unitSegmentCoordMeasure d j ∗ η) Λ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑' i : coordCosetIndex j Λ, coordBlockSup j η Λ ξ i) = 1 ∧
      ∀ i : coordCosetIndex j Λ, ∀ a ∈ coordCosetBlock j Λ i,
        ‖unitSegFourier (ξ j + a)‖ ^ 2 *
          (coordBlockSup j η Λ ξ i - coordBlockSum j η Λ ξ a) = 0 := by
  have hq_nn : ∀ a, 0 ≤ coordBlockSum j η Λ ξ a := fun a ↦
    spectralSum_nonneg η (coordFiber j Λ a) ξ
  have hq_bdd : ∀ i : coordCosetIndex j Λ,
      BddAbove (Set.range fun a : coordCosetBlock j Λ i ↦ coordBlockSum j η Λ ξ a.1) := fun i ↦
    ⟨1, by rintro _ ⟨a, rfl⟩; exact ((lem2_2_i η (coordFiber j Λ a.1)).mp
      (coordFiber_isOrthogonalSet j η horthΛ a.1) ξ).2⟩
  obtain ⟨hM_summ, hM_sum_le⟩ := summable_and_tsum_coordBlockSup_le_one j η horthΛ ξ
  have hseg_bessel : ∀ i : coordCosetIndex j Λ,
      Summable (fun a : coordCosetBlock j Λ i ↦ ‖unitSegFourier (ξ j + a.1)‖ ^ 2) ∧
        (∑' a : coordCosetBlock j Λ i, ‖unitSegFourier (ξ j + a.1)‖ ^ 2) ≤ 1 := fun i ↦ by
    obtain ⟨c, hc⟩ := coordCosetBlock_subset_coset j Λ i
    exact summable_and_tsum_unitSegFourier_sq_le_one hc (ξ j)
  have hab_sum := double_tsum_coordBlockSum_eq_one j η hΛ horthΛ ξ
  have hM_def : ∀ i : coordCosetIndex j Λ,
      coordBlockSup j η Λ ξ i =
        ⨆ a : coordCosetBlock j Λ i, coordBlockSum j η Λ ξ a.1 := fun _ ↦ rfl
  obtain ⟨hM1, hdiff0, _, _, _⟩ := @lem2_3 (coordCosetIndex j Λ) ℝ
    (coordCosetBlock j Λ) (coordCosetBlock_nonempty j Λ)
    (fun u ↦ ‖unitSegFourier (ξ j + u)‖ ^ 2) (coordBlockSum j η Λ ξ)
    (fun _ ↦ sq_nonneg _) hq_nn hq_bdd (fun i ↦ (hseg_bessel i).1)
    (coordBlockSup j η Λ ξ) hM_def hM_summ (fun i ↦ (hseg_bessel i).2) hM_sum_le hab_sum
  exact ⟨hM1, hdiff0⟩

/-- **Single-coordinate factor cancellation**: for any Borel probability measure $\eta$ on
$\mathbb{R}^d$ and any coordinate $j \in \{0, \dots, d-1\}$, if $\sigma_j * \eta$ is spectral,
then $\eta$ is spectral. -/
theorem isSpectralMeasure_of_isSpectralMeasure_unitSegmentCoordMeasure_conv {d : ℕ} (j : Fin d)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    (hspec : IsSpectralMeasure (unitSegmentCoordMeasure d j ∗ η)) :
    IsSpectralMeasure η := by
  obtain ⟨Λ, hΛ⟩ := (isSpectralMeasure_iff (μ := unitSegmentCoordMeasure d j ∗ η)).mp hspec
  have hprob : IsProbabilityMeasure (unitSegmentCoordMeasure d j ∗ η) := hΛ.isProbabilityMeasure
  have horthΛ : IsOrthogonalSet (unitSegmentCoordMeasure d j ∗ η) Λ :=
    IsSpectralPair.isOrthogonalSet hΛ
  have hcountΛ : Λ.Countable := hΛ.countable
  let I := coordCosetIndex j Λ
  let A := coordCosetBlock j Λ
  let S := coordFiber j Λ
  let a₀ : ∀ i : I, A i :=
    fun i ↦ ⟨(coordCosetBlock_nonempty j Λ i).some, (coordCosetBlock_nonempty j Λ i).some_mem⟩
  let Γ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : I, S (a₀ i).1
  have hΓ_orth : IsOrthogonalSet η Γ :=
    iUnion_coordFiber_isOrthogonalSet j η horthΛ (fun i ↦ (a₀ i).1) (fun i ↦ (a₀ i).2)
  let G : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | ∀ l ∈ Λ, ∀ k : ℤ, k ≠ 0 → ξ j + l j ≠ (k : ℝ)}
  have hG_dense : Dense G := by
    rw [Metric.dense_iff]
    intro ξ₀ ε hε
    let Bad : Set ℝ := ⋃ l ∈ Λ, Set.range (fun k : ℤ ↦ (k : ℝ) - l j)
    have hBad_count : Bad.Countable := hcountΛ.biUnion fun l _ ↦ Set.countable_range _
    have hBad_zero : (volume : Measure ℝ) Bad = 0 := hBad_count.measure_zero volume
    have hIoo_pos : 0 < (volume : Measure ℝ) (Set.Ioo (ξ₀ j - ε) (ξ₀ j + ε)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hex_t : ∃ t ∈ Set.Ioo (ξ₀ j - ε) (ξ₀ j + ε), t ∉ Bad := by
      by_contra hall
      push Not at hall
      have hle := measure_mono (μ := (volume : Measure ℝ)) hall
      rw [hBad_zero] at hle
      exact (not_le_of_gt hIoo_pos) hle
    obtain ⟨t, htIoo, htBad⟩ := hex_t
    let ξ : EuclideanSpace ℝ (Fin d) := ξ₀ + EuclideanSpace.single j (t - ξ₀ j)
    refine ⟨ξ, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : ξ - ξ₀ = EuclideanSpace.single j (t - ξ₀ j) := add_sub_cancel_left _ _
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
    · intro l hlΛ k _ hkl
      apply htBad
      refine Set.mem_iUnion₂.mpr ⟨l, hlΛ, ⟨k, ?_⟩⟩
      have hξj : ξ j = t := by simp [ξ]
      linarith
  let eΓ : (Σ i : I, S (a₀ i).1) ≃ Γ :=
    { toFun := fun p ↦ ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩
      invFun := fun x ↦
        let h := Set.mem_iUnion.mp x.2
        ⟨h.choose, ⟨x.1, h.choose_spec⟩⟩
      left_inv := fun ⟨i, ⟨l, hl⟩⟩ ↦ by
        dsimp only
        have hi_eq :
            (Set.mem_iUnion.mp
              (Set.mem_iUnion.mpr (⟨i, hl⟩ : ∃ k : I, l ∈ S (a₀ k).1))).choose = i := by
          apply Subtype.ext
          rw [← (a₀ _).2.2, ← (a₀ i).2.2,
            ← (Set.mem_iUnion.mp
              (Set.mem_iUnion.mpr (⟨i, hl⟩ : ∃ k : I, l ∈ S (a₀ k).1))).choose_spec.2,
            ← hl.2]
        refine Sigma.ext hi_eq ?_
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hi_eq])).mpr rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hΓ_G : ∀ ξ ∈ G, spectralSum η Γ ξ = 1 := fun ξ hξ ↦ by
    rw [spectralSum_def, ← eΓ.tsum_eq]
    have hsumm_Γ : Summable (fun x : Σ i : I, S (a₀ i).1 ↦
        ‖fourierMeasure η (ξ + x.2.1)‖ ^ 2) :=
      (eΓ.summable_iff).mpr ((lem2_2_i η Γ).mp hΓ_orth ξ).1
    change (∑' x : Σ i : I, S (a₀ i).1, ‖fourierMeasure η (ξ + x.2.1)‖ ^ 2) = 1
    rw [hsumm_Γ.tsum_sigma' (fun i ↦ hsumm_Γ.comp_injective sigma_mk_injective)]
    obtain ⟨hM1, hdiff0⟩ := step2_bessel_equality j η hΛ horthΛ ξ
    have hterm_i : ∀ i : I, (∑' l : S (a₀ i).1, ‖fourierMeasure η (ξ + l.1)‖ ^ 2) =
        coordBlockSup j η Λ ξ i := fun i ↦ by
      change coordBlockSum j η Λ ξ (a₀ i).1 = coordBlockSup j η Λ ξ i
      have ha_mem : (a₀ i).1 ∈ A i := (a₀ i).2
      obtain ⟨l, hlΛ, hla⟩ := ha_mem.1
      have hne0 : unitSegFourier (ξ j + (a₀ i).1) ≠ 0 :=
        unitSegFourier_ne_zero_of_not_int fun k hk0 hkeq ↦ hξ l hlΛ k hk0 (hla ▸ hkeq)
      have hsq_ne0 : ‖unitSegFourier (ξ j + (a₀ i).1)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (hdiff0 i (a₀ i).1 ha_mem)).resolve_left hsq_ne0)).symm
    simp_rw [hterm_i]
    exact hM1
  have hcont : Continuous (spectralSum η Γ) := lem2_2_iii_continuous η hΓ_orth
  have hΓ_all : ∀ ξ : EuclideanSpace ℝ (Fin d), spectralSum η Γ ξ = 1 := fun ξ ↦
    (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hΓ_G (hG_dense ξ)
  exact ⟨Γ, (lem2_2_ii η Γ).mpr hΓ_all⟩

end SingleCoordinateCancellation

/-! ### Iterative convolution of unit segments and Theorems 2.8 / 1.2 -/

section UnitCubeConvolution

/-- Iterative convolution $\sigma_0 * \sigma_1 * \cdots * \sigma_{k-1}$ of the first $k$ coordinate
unit-segment measures in $\mathbb{R}^d$, starting from $\delta_0$ at $k = 0$. -/
def convUnitSegments (d : ℕ) : ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => Measure.dirac 0
  | k + 1 =>
    if hk : k < d then
      unitSegmentCoordMeasure d ⟨k, hk⟩ ∗ convUnitSegments d k
    else
      convUnitSegments d k

/-- Each partial convolution of coordinate unit-segment measures is a probability measure. -/
instance instIsProbabilityMeasureConvUnitSegments (d k : ℕ) :
    IsProbabilityMeasure (convUnitSegments d k) := by
  induction k with
  | zero =>
    rw [convUnitSegments]
    infer_instance
  | succ k ih =>
    rw [convUnitSegments]
    split_ifs with hk
    · infer_instance
    · exact ih

private lemma fourierMeasure_convUnitSegments (d k : ℕ) (hkd : k ≤ d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (convUnitSegments d k) ξ =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k), unitSegFourier (ξ i) := by
  induction k with
  | zero =>
    rw [convUnitSegments, fourierMeasure_dirac, expChar_zero_right]
    simp
  | succ k ih =>
    have hk : k < d := Nat.lt_of_succ_le hkd
    rw [convUnitSegments]
    split_ifs
    rw [fourierMeasure_conv, fourierMeasure_unitSegmentCoordMeasure_eq_unitSegFourier, ih hk.le]
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin d) ∉
        Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k) := by
      simp
    rw [hfilt, Finset.prod_insert hnotmem]

/-- The $d$-fold convolution $\sigma_0 * \cdots * \sigma_{d-1}$ equals Lebesgue measure restricted
to the unit cube $[0, 1]^d$. -/
theorem convUnitSegments_eq_restrict_unitCube (d : ℕ) :
    convUnitSegments d d = volume.restrict (unitCubeIcc d) := by
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [fourierMeasure_convUnitSegments d d le_rfl ξ, ← volume_restrict_unitCubeIco_eq d,
    unitCubeIco_def d,
    fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one)]
  have hfilt : Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < d) = Finset.univ := by
    ext i
    simp
  rw [hfilt]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [unitSegFourier]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  push_cast
  ring

private lemma dirac_zero_conv_eq {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] :
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ∗ ν = ν := by
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [fourierMeasure_conv, fourierMeasure_dirac, expChar_zero_right, one_mul]

private lemma conv_assoc_three {d : ℕ}
    (μ₁ μ₂ μ₃ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    (μ₁ ∗ μ₂) ∗ μ₃ = μ₁ ∗ (μ₂ ∗ μ₃) := by
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  simp only [fourierMeasure_conv, mul_assoc]

private lemma isSpectralMeasure_of_isSpectralMeasure_convUnitSegments_conv (d k : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (h : IsSpectralMeasure (convUnitSegments d k ∗ ν)) :
    IsSpectralMeasure ν := by
  induction k with
  | zero =>
    rw [convUnitSegments, dirac_zero_conv_eq] at h
    exact h
  | succ k ih =>
    rw [convUnitSegments] at h
    split_ifs at h with hk
    · rw [conv_assoc_three] at h
      exact ih (isSpectralMeasure_of_isSpectralMeasure_unitSegmentCoordMeasure_conv ⟨k, hk⟩
        (convUnitSegments d k ∗ ν) h)
    · exact ih h

/-- **Theorem 2.8**: Let $\nu$ be a Borel probability measure on $\mathbb{R}^d$.
If $L_{[0,1]^d} * \nu$ is spectral, then $\nu$ is spectral. -/
theorem thm2_8 {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (h : IsSpectralMeasure (volume.restrict (unitCubeIcc d) ∗ ν)) :
    IsSpectralMeasure ν := by
  rw [← convUnitSegments_eq_restrict_unitCube d] at h
  exact isSpectralMeasure_of_isSpectralMeasure_convUnitSegments_conv d d ν h

/-- **Theorem 1.2**: Let $\nu$ be a Borel probability measure on $\mathbb{R}^d$.
If $L_{[0,1]^d} * \nu$ is spectral, then $\nu$ is spectral. -/
theorem thm1_2 {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (h : IsSpectralMeasure (volume.restrict (unitCubeIcc d) ∗ ν)) :
    IsSpectralMeasure ν :=
  thm2_8 ν h

end UnitCubeConvolution

end Papers.arxiv_2610_33987
