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

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Preliminary Fourier-Sum Lemmas and Spectral Support Criteria

Formalizes the foundational definitions of Section 1 and the preliminary lemmas of
Subsection 2.1 of Ting Zhou, *Spectrality of convolution and product measures: a block
decomposition approach* (`arXiv:2610.33987`), built on `PaperLib`'s canonical Fourier-measure
and spectral-pair carriers.

## Main declarations

* `Papers.arxiv_2610_33987.fourierZeroSet`, `Papers.arxiv_2610_33987.IsOrthogonalSet`,
  `Papers.arxiv_2610_33987.annihilatorSubgroup`.
* `Papers.arxiv_2610_33987.lem2_1`: lattice support characterization when $|\widehat{\mu}(k)| = 1$
  for all $k \in \mathbb{Z}^d$, plus the general subgroup version
  `support_subset_vadd_annihilatorSubgroup_of_norm_fourierMeasure_eq_one`.
* `Papers.arxiv_2610_33987.lem2_2_i`, `Papers.arxiv_2610_33987.lem2_2_ii`,
  `Papers.arxiv_2610_33987.lem2_2_iii_continuous`: the Jorgensen–Pedersen criterion and
  continuity of the Parseval sum $Q_{\mu,\Lambda}$ for orthogonal sets.
* `Papers.arxiv_2610_33987.lem2_3`: block-partition equality in Bessel's inequality.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Section 1 (`\label{sect.1}`, equation `\label{(1.1)}`): `fourierZeroSet`, `IsOrthogonalSet`,
    `isOrthogonalSet_iff_fourierZeroSet`, `annihilatorSubgroup`.
  * Lemma 2.1: `lem2_1`.
  * Lemma 2.2: `lem2_2_i`, `lem2_2_ii`, `lem2_2_iii_continuous`.
  * Lemma 2.3 (`\label{lem2.3}`, equation `\label{(2.1)}`): `lem2_3`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

namespace Papers.arxiv_2610_33987

/-! ### Section 1 definitions: Fourier zero set, orthogonal sets, and subgroup annihilator -/

section BasicDefinitions

variable {d : ℕ}

/-- The zero set $\mathcal{Z}(\widehat{\mu}) = \{\xi \in \mathbb{R}^d : \widehat{\mu}(\xi) = 0\}$
of the Fourier transform of a measure `μ`. -/
@[expose] def fourierZeroSet (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | fourierMeasure μ ξ = 0}

lemma fourierZeroSet_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    fourierZeroSet μ = {ξ | fourierMeasure μ ξ = 0} := rfl

@[simp, grind =] lemma mem_fourierZeroSet_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ fourierZeroSet μ ↔ fourierMeasure μ ξ = 0 := Iff.rfl

/-- Zero never belongs to the Fourier zero set of a probability measure. -/
lemma zero_not_mem_fourierZeroSet (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : (0 : EuclideanSpace ℝ (Fin d)) ∉ fourierZeroSet μ := by
  simp [fourierZeroSet_def]

/-- The Fourier zero set of any finite measure is symmetric about the origin. -/
lemma neg_mem_fourierZeroSet_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    -ξ ∈ fourierZeroSet μ ↔ ξ ∈ fourierZeroSet μ := by
  simp [fourierZeroSet_def]

/-- A set $\Lambda \subset \mathbb{R}^d$ is an orthogonal set for $\mu$ if $\mu$ is a probability
measure and the exponential characters $\{e_\lambda : \lambda \in \Lambda\}$ form an orthonormal
family in $L^2(\mu)$. -/
@[expose] def IsOrthogonalSet (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ _ : IsProbabilityMeasure μ, Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1)

lemma isOrthogonalSet_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalSet μ Λ = ∃ _ : IsProbabilityMeasure μ,
      Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) :=
  rfl

lemma isOrthogonalSet_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) [hμ : IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalSet μ Λ ↔ Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ, h⟩⟩

lemma IsOrthogonalSet.isProbabilityMeasure {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsOrthogonalSet μ Λ) :
    IsProbabilityMeasure μ := h.1

lemma IsOrthogonalSet.orthonormal {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsOrthogonalSet μ Λ) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.1) := h.2

/-- Equation (1.1): $\Lambda$ is orthogonal for $\mu$ if and only if
$(\Lambda - \Lambda) \setminus \{0\} \subset \mathcal{Z}(\widehat{\mu})$. -/
theorem isOrthogonalSet_iff_fourierZeroSet (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalSet μ Λ ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → l₂ - l₁ ∈ fourierZeroSet μ := by
  rw [isOrthogonalSet_iff, orthonormal_expCharLp_iff]; rfl

/-- Every orthogonal set for a Borel probability measure is countable. -/
theorem IsOrthogonalSet.countable {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsOrthogonalSet μ Λ) : Λ.Countable := by
  have := h.isProbabilityMeasure
  exact countable_of_orthonormal_expCharLp μ h.2

/-- Any subset of an orthogonal set is orthogonal. -/
theorem IsOrthogonalSet.mono {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (h : IsOrthogonalSet μ Λ₂) (hsub : Λ₁ ⊆ Λ₂) :
    IsOrthogonalSet μ Λ₁ := by
  have := h.isProbabilityMeasure
  rw [isOrthogonalSet_iff_fourierZeroSet] at h ⊢
  exact fun l₁ hl₁ l₂ hl₂ hne ↦ h l₁ (hsub hl₁) l₂ (hsub hl₂) hne

/-- Every spectrum of a measure is an orthogonal set. -/
theorem IsSpectralPair.isOrthogonalSet {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectralPair μ Λ) :
    IsOrthogonalSet μ Λ := by
  have := h.isProbabilityMeasure
  exact (isOrthogonalSet_iff μ Λ).mpr h.orthonormal

/-- The annihilator subgroup $T^\perp = \{x \in \mathbb{R}^d : \langle t, x \rangle \in \mathbb{Z}
\text{ for all } t \in T\}$ of an additive subgroup $T \subset \mathbb{R}^d$. -/
@[expose] def annihilatorSubgroup (T : AddSubgroup (EuclideanSpace ℝ (Fin d))) :
    AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ t ∈ T, ∃ k : ℤ, ⟪t, x⟫_ℝ = (k : ℝ)}
  zero_mem' t _ := ⟨0, by simp⟩
  add_mem' {x y} hx hy t ht := by
    obtain ⟨kx, hkx⟩ := hx t ht
    obtain ⟨ky, hky⟩ := hy t ht
    exact ⟨kx + ky, by rw [inner_add_right, hkx, hky, Int.cast_add]⟩
  neg_mem' {x} hx t ht := by
    obtain ⟨kx, hkx⟩ := hx t ht
    exact ⟨-kx, by rw [inner_neg_right, hkx, Int.cast_neg]⟩

lemma annihilatorSubgroup_def (T : AddSubgroup (EuclideanSpace ℝ (Fin d))) :
    (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ t ∈ T, ∃ k : ℤ, ⟪t, x⟫_ℝ = (k : ℝ)} := rfl

@[simp, grind =] lemma mem_annihilatorSubgroup_iff
    {T : AddSubgroup (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ annihilatorSubgroup T ↔ ∀ t ∈ T, ∃ k : ℤ, ⟪t, x⟫_ℝ = (k : ℝ) := Iff.rfl

/-- The annihilator of $\mathbb{Z}^d$ is $\mathbb{Z}^d$ itself. -/
@[simp] theorem annihilatorSubgroup_zLattice (d : ℕ) :
    annihilatorSubgroup (zLattice d) = zLattice d := by
  ext x
  simp only [mem_annihilatorSubgroup_iff, mem_zLattice_iff]
  constructor
  · intro hx
    choose k hk using fun j : Fin d ↦ hx (EuclideanSpace.single j 1)
      ⟨Pi.single j 1, by classical exact zLatticeVec_single_one j⟩
    refine ⟨k, ?_⟩
    ext j
    have hkj := hk j
    rw [EuclideanSpace.inner_single_left] at hkj
    simpa [zLatticeVec_apply] using hkj.symm
  · rintro ⟨k, rfl⟩ t ⟨m, rfl⟩
    refine ⟨∑ j : Fin d, m j * k j, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, zLatticeVec_apply, Int.cast_sum, Int.cast_mul, mul_comm]

end BasicDefinitions

/-! ### Lemma 2.1: Lattice support from unit-modulus Fourier modes -/

section Lemma21

private lemma norm_sq_ofReal_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]

private lemma expChar_eq_const_ae_of_norm_fourierMeasure_eq_one {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (t : EuclideanSpace ℝ (Fin d)) (ht : ‖fourierMeasure μ t‖ = 1) :
    (fun x ↦ expChar t x) =ᵐ[μ] fun _ ↦ fourierMeasure μ t := by
  set z := fourierMeasure μ t
  have hz_norm : ‖z‖ ^ 2 = 1 := by rw [ht]; norm_num
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ z) μ := integrable_const z
  have hint_sub : Integrable (fun x ↦ expChar t x - z) μ :=
    (integrable_expChar t).sub hint_const
  have hint_sq : Integrable (fun x ↦ ‖expChar t x - z‖ ^ 2) μ := by
    refine (integrable_const (4 : ℝ)).mono'
      (hint_sub.norm.aestronglyMeasurable.pow 2) (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖expChar t x - z‖ ≤ 2 := by
      calc ‖expChar t x - z‖ ≤ ‖expChar t x‖ + ‖z‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_expChar, ht]; norm_num
    nlinarith [norm_nonneg (expChar t x - z)]
  have hexpand : ∀ x, ((‖expChar t x - z‖ ^ 2 : ℝ) : ℂ) =
      (1 : ℂ) - star z * expChar t x - z * star (expChar t x) + ((‖z‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    have h1 := norm_sq_ofReal_eq_mul_star (expChar t x - z)
    have h2 := norm_sq_ofReal_eq_mul_star (expChar t x)
    have h3 := norm_sq_ofReal_eq_mul_star z
    rw [norm_expChar, one_pow, Complex.ofReal_one] at h2
    rw [h1, h3, star_sub]
    linear_combination -h2
  have hint_star : Integrable (fun x ↦ star (expChar t x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_expChar t)
  have h_int_star : ∫ x, star (expChar t x) ∂μ = star z := by
    have h := congrArg star (fourierMeasure_def μ t)
    simp only [Complex.star_def, ← integral_conj] at h
    exact h.symm
  have hint_zero : ∫ x, ‖expChar t x - z‖ ^ 2 ∂μ = 0 := by
    apply Complex.ofReal_injective
    have hofReal : ((∫ x, ‖expChar t x - z‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ x, ((‖expChar t x - z‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      integral_ofReal.symm
    rw [Complex.ofReal_zero, hofReal]
    have hcongr : (fun x ↦ ((‖expChar t x - z‖ ^ 2 : ℝ) : ℂ)) =
        fun x ↦ ((1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) -
          (star z * expChar t x + z * star (expChar t x)) := by
      ext x; rw [hexpand]; ring
    have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) μ :=
      integrable_const _
    have hint_m1 : Integrable (fun x ↦ star z * expChar t x) μ :=
      (integrable_expChar t).const_mul _
    have hint_m2 : Integrable (fun x ↦ z * star (expChar t x)) μ :=
      hint_star.const_mul _
    have hint_sum : Integrable (fun x ↦ star z * expChar t x + z * star (expChar t x)) μ :=
      hint_m1.add hint_m2
    rw [hcongr]
    change ∫ x, ((1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) -
      (star z * expChar t x + z * star (expChar t x)) ∂μ = 0
    rw [integral_sub hint_c hint_sum,
      integral_add hint_m1 hint_m2, integral_const, integral_const_mul, integral_const_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, ← fourierMeasure_def,
      h_int_star]
    change (1 + ((‖z‖ ^ 2 : ℝ) : ℂ)) - (star z * z + z * star z) = 0
    rw [mul_comm (star z) z, ← norm_sq_ofReal_eq_mul_star, hz_norm, Complex.ofReal_one]
    ring
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint_zero
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

private lemma inner_mem_int_of_expChar_eq {d : ℕ} {t x a : EuclideanSpace ℝ (Fin d)}
    (h : expChar t x = expChar t a) : ∃ k : ℤ, ⟪t, x - a⟫_ℝ = (k : ℝ) := by
  have h1 : expChar t (x - a) = 1 := by
    rw [sub_eq_add_neg, expChar_add_right, expChar_neg_right, h,
      ← norm_sq_ofReal_eq_mul_star, norm_expChar]
    norm_num
  rw [expChar_def, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  refine ⟨-m, ?_⟩
  have him := congrArg Complex.im hm
  have hlhs : (-(2 * (Real.pi : ℂ) * Complex.I) * (⟪t, x - a⟫_ℝ : ℂ)).im =
      -(2 * Real.pi * ⟪t, x - a⟫_ℝ) := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (⟪t, x - a⟫_ℝ : ℂ) =
      ((-(2 * Real.pi * ⟪t, x - a⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have hrhs : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    rw [show (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [hlhs, hrhs] at him
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcancel : -⟪t, x - a⟫_ℝ = (m : ℝ) := by
    apply mul_left_cancel₀ hpi
    linarith
  push_cast
  linarith

/-- General subgroup version of Lemma 2.1 (used in Step 5 of Theorem 2.4): if `μ` is a Borel
probability measure on $\mathbb{R}^d$ and $|\widehat{\mu}(t)| = 1$ for every $t \in T$, then
$\mathrm{supp} \mu \subset a + T^\perp$ for some $a \in \mathrm{supp} \mu$. -/
theorem support_subset_vadd_annihilatorSubgroup_of_norm_fourierMeasure_eq_one {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (h : ∀ t ∈ T, ‖fourierMeasure μ t‖ = 1) :
    ∃ a : EuclideanSpace ℝ (Fin d),
      μ.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d))) := by
  have hsupp_ne : μ.support.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have h0 := Measure.measure_compl_support (μ := μ)
    rw [hemp, compl_empty, measure_univ] at h0
    exact zero_ne_one h0.symm
  obtain ⟨a, ha⟩ := hsupp_ne
  refine ⟨a, fun x hx ↦ ?_⟩
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe,
    mem_annihilatorSubgroup_iff]
  intro t ht
  have hae := expChar_eq_const_ae_of_norm_fourierMeasure_eq_one μ t (h t ht)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | expChar t y = fourierMeasure μ t}
  have hS_closed : IsClosed S := isClosed_eq (continuous_expChar t) continuous_const
  have hS_ae : μ Sᶜ = 0 := ae_iff.mp hae
  have hsupp_sub : μ.support ⊆ S := fun y hy ↦ by
    by_contra hyS
    have hpos := (MeasureTheory.Measure.mem_support_iff_forall y).mp hy Sᶜ
      (hS_closed.isOpen_compl.mem_nhds hyS)
    exact hpos.ne' hS_ae
  have hxa : expChar t x = expChar t a := (hsupp_sub hx).trans (hsupp_sub ha).symm
  exact inner_mem_int_of_expChar_eq hxa

/-- **Lemma 2.1**: Let $\mu$ be a Borel probability measure on $\mathbb{R}^d$.
If $|\widehat{\mu}(k)| = 1$ for every $k \in \mathbb{Z}^d$, then
$\mathrm{supp} \mu \subset a + \mathbb{Z}^d$ for some $a \in [0, 1)^d$. -/
theorem lem2_1 {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h : ∀ k : Fin d → ℤ, ‖fourierMeasure μ (zLatticeVec k)‖ = 1) :
    ∃ a ∈ unitCubeIco d, μ.support ⊆ a +ᵥ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  have hT : ∀ t ∈ zLattice d, ‖fourierMeasure μ t‖ = 1 := by
    rintro t ⟨k, rfl⟩; exact h k
  obtain ⟨a₀, ha₀⟩ :=
    support_subset_vadd_annihilatorSubgroup_of_norm_fourierMeasure_eq_one μ (zLattice d) hT
  rw [annihilatorSubgroup_zLattice] at ha₀
  let k₀ : Fin d → ℤ := fun j ↦ ⌊a₀ j⌋
  let a : EuclideanSpace ℝ (Fin d) := a₀ - zLatticeVec k₀
  refine ⟨a, ?_, ?_⟩
  · intro j
    change a₀ j - (⌊a₀ j⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  · have hshift : a₀ +ᵥ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) =
        a +ᵥ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe, mem_zLattice_iff]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m + k₀, ?_⟩
        rw [zLatticeVec_add, hm]
        simp only [a]; abel
      · rintro ⟨m, hm⟩
        refine ⟨m - k₀, ?_⟩
        rw [zLatticeVec_sub, hm]
        simp only [a]; abel
    exact ha₀.trans_eq hshift

end Lemma21

/-! ### Lemma 2.2: Jorgensen–Pedersen criterion and continuity of Parseval sums -/

section Lemma22

/-- **Lemma 2.2(i)**: Let $\mu$ be a Borel probability measure on $\mathbb{R}^d$
and $\Lambda \subset \mathbb{R}^d$. Then $\Lambda$ is an orthogonal set for $\mu$ if and only if
$Q_{\mu,\Lambda}(\xi) \le 1$ (with summable series) for every $\xi \in \mathbb{R}^d$. -/
theorem lem2_2_i {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsOrthogonalSet μ Λ ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        Summable (fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.1)‖ ^ 2) ∧ spectralSum μ Λ ξ ≤ 1 := by
  constructor
  · intro h ξ
    exact ⟨summable_norm_fourierMeasure_sq_of_orthonormal h.orthonormal ξ,
      spectralSum_le_one_of_orthonormal h.orthonormal ξ⟩
  · intro h
    rw [isOrthogonalSet_iff_fourierZeroSet]
    intro l₁ hl₁ l₂ hl₂ hne
    rw [mem_fourierZeroSet_iff]
    obtain ⟨hsumm, hle⟩ := h (-l₁)
    let x₁ : Λ := ⟨l₁, hl₁⟩
    let x₂ : Λ := ⟨l₂, hl₂⟩
    have hxne : x₁ ≠ x₂ := fun h' ↦ hne (congrArg Subtype.val h')
    have h2 : ‖fourierMeasure μ (-l₁ + x₁.1)‖ ^ 2 + ‖fourierMeasure μ (-l₁ + x₂.1)‖ ^ 2 ≤
        spectralSum μ Λ (-l₁) := by
      rw [spectralSum_def]
      have hfin := hsumm.sum_le_tsum ({x₁, x₂} : Finset Λ) (fun _ _ ↦ sq_nonneg _)
      simpa [Finset.sum_pair hxne] using hfin
    have h0 : ‖fourierMeasure μ (-l₁ + x₁.1)‖ ^ 2 = 1 := by
      simp [x₁]
    have hsq : ‖fourierMeasure μ (l₂ - l₁)‖ ^ 2 ≤ 0 := by
      have heq : -l₁ + x₂.1 = l₂ - l₁ := by simp [x₂]; abel
      rw [← heq]
      linarith
    have hnorm0 : ‖fourierMeasure μ (l₂ - l₁)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact norm_eq_zero.mp hnorm0

/-- **Lemma 2.2(ii)**: $\Lambda$ is a spectrum of $\mu$ if and only if
$Q_{\mu,\Lambda}(\xi) = 1$ for every $\xi \in \mathbb{R}^d$. -/
theorem lem2_2_ii {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), spectralSum μ Λ ξ = 1 :=
  isSpectralPair_iff_spectralSum_eq_one μ Λ

private lemma continuous_expCharLp {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ expCharLp μ ξ) := by
  rw [continuous_iff_seqContinuous]
  intro u ξ hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖expCharLp μ (u n) - expCharLp μ ξ‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖expCharLp μ (u n) - expCharLp μ ξ‖ ^ 2) =
        fun n ↦ ∫ x, ‖expChar (u n) x - expChar ξ x‖ ^ 2 ∂μ := by
      ext n
      have h1 : ‖expCharLp μ (u n) - expCharLp μ ξ‖ ^ 2 =
          (⟪expCharLp μ (u n) - expCharLp μ ξ, expCharLp μ (u n) - expCharLp μ ξ⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖expCharLp μ (u n) - expCharLp μ ξ‖ ^ 2 =
          (((‖expCharLp μ (u n) - expCharLp μ ξ‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_expCharLp, inner_expCharLp, inner_expCharLp, inner_expCharLp,
        sub_self, fourierMeasure_zero_eq_one, fourierMeasure_def, fourierMeasure_def]
      have hint1 : Integrable (fun x ↦ expChar (ξ - u n) x) μ := integrable_expChar _
      have hint2 : Integrable (fun x ↦ expChar (u n - ξ) x) μ := integrable_expChar _
      have hint_diff : Integrable (fun x ↦
          ((1 : ℂ) - expChar (ξ - u n) x) - (expChar (u n - ξ) x - (1 : ℂ))) μ :=
        ((integrable_const _).sub hint1).sub (hint2.sub (integrable_const _))
      have hcongr : (fun x ↦ ‖expChar (u n) x - expChar ξ x‖ ^ 2) =
          fun x ↦ (((1 : ℂ) - expChar (ξ - u n) x) - (expChar (u n - ξ) x - (1 : ℂ))).re := by
        ext x
        apply Complex.ofReal_injective
        rw [norm_sq_ofReal_eq_mul_star, star_sub, ← star_mul_expChar, ← star_mul_expChar]
        have hu1 : expChar (u n) x * star (expChar (u n) x) = 1 := by
          rw [← norm_sq_ofReal_eq_mul_star, norm_expChar, one_pow, Complex.ofReal_one]
        have hx1 : expChar ξ x * star (expChar ξ x) = 1 := by
          rw [← norm_sq_ofReal_eq_mul_star, norm_expChar, one_pow, Complex.ofReal_one]
        have hself : star (((1 : ℂ) - star (expChar (u n) x) * expChar ξ x) -
            (star (expChar ξ x) * expChar (u n) x - (1 : ℂ))) =
            ((1 : ℂ) - star (expChar (u n) x) * expChar ξ x) -
              (star (expChar ξ x) * expChar (u n) x - (1 : ℂ)) := by
          simp only [star_sub, star_one, star_mul, star_star]
          ring
        have hre : ((((1 : ℂ) - star (expChar (u n) x) * expChar ξ x) -
            (star (expChar ξ x) * expChar (u n) x - (1 : ℂ))).re : ℂ) =
            ((1 : ℂ) - star (expChar (u n) x) * expChar ξ x) -
              (star (expChar ξ x) * expChar (u n) x - (1 : ℂ)) := by
          rw [← Complex.conj_eq_iff_re, ← Complex.star_def, hself]
        rw [hre]
        linear_combination hu1 + hx1
      rw [hcongr]
      have hre_int := Complex.reCLM.integral_comp_comm hint_diff
      simp only [Complex.reCLM_apply] at hre_int
      rw [hre_int]
      congr 1
      symm
      have hint_lhs : Integrable (fun x ↦ (1 : ℂ) - expChar (ξ - u n) x) μ :=
        (integrable_const _).sub hint1
      have hint_rhs : Integrable (fun x ↦ expChar (u n - ξ) x - (1 : ℂ)) μ :=
        hint2.sub (integrable_const _)
      rw [integral_sub hint_lhs hint_rhs,
        integral_sub (integrable_const _) hint1, integral_sub hint2 (integrable_const _),
        integral_const]
      simp [Measure.real]
    rw [heq, ← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
      (fun n ↦
        (((measurable_expChar (u n)).sub
          (measurable_expChar ξ)).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const (4 : ℝ))
      (fun n ↦ ae_of_all μ fun x ↦ ?_)
      (ae_of_all μ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : ‖expChar (u n) x - expChar ξ x‖ ≤ 2 := by
        calc ‖expChar (u n) x - expChar ξ x‖ ≤ ‖expChar (u n) x‖ + ‖expChar ξ x‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_expChar, norm_expChar]; norm_num
      nlinarith [norm_nonneg (expChar (u n) x - expChar ξ x)]
    · have hcont : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
          ‖expChar η x - expChar ξ x‖ ^ 2) := by
        simp_rw [expChar_comm _ x]
        exact (((continuous_expChar x).sub continuous_const).norm).pow 2
      have htend : Tendsto (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖expChar η x - expChar ξ x‖ ^ 2)
          (𝓝 ξ) (𝓝 0) := by
        simpa using hcont.tendsto ξ
      exact htend.comp hu
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Lemma 2.2(iii), continuity**: If $\Lambda$ is orthogonal for $\mu$, then
$Q_{\mu,\Lambda}$ is continuous on $\mathbb{R}^d$. -/
theorem lem2_2_iii_continuous {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsOrthogonalSet μ Λ) :
    Continuous (spectralSum μ Λ) := by
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun l : Λ ↦ expCharLp μ l.1)
  let V : Submodule ℂ (Lp ℂ 2 μ) := S.topologicalClosure
  have hv_mem : ∀ l : Λ, expCharLp μ l.1 ∈ V := fun l ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, rfl⟩)
  let v : Λ → V := fun l ↦ ⟨expCharLp μ l.1, hv_mem l⟩
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro l₁ l₂
    exact orthonormal_iff_ite.mp horth.orthonormal l₁ l₂
  have hv_top : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro y hy
    apply Subtype.ext
    have hsub_orth : (S : Set (Lp ℂ 2 μ)) ⊆ {w : Lp ℂ 2 μ | ⟪w, (y : Lp ℂ 2 μ)⟫_ℂ = 0} := by
      intro w hw
      change ⟪w, (y : Lp ℂ 2 μ)⟫_ℂ = 0
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨l, rfl⟩
        exact hy (v l) (Submodule.subset_span ⟨l, rfl⟩)
      | zero => simp
      | add x z _ _ ihx ihz => rw [inner_add_left, ihx, ihz, add_zero]
      | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
    have hclosed_orth : IsClosed {w : Lp ℂ 2 μ | ⟪w, (y : Lp ℂ 2 μ)⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hV_orth : (V : Set (Lp ℂ 2 μ)) ⊆ {w : Lp ℂ 2 μ | ⟪w, (y : Lp ℂ 2 μ)⟫_ℂ = 0} :=
      closure_minimal hsub_orth hclosed_orth
    exact inner_self_eq_zero.mp (hV_orth y.2)
  let b : HilbertBasis Λ ℂ V := HilbertBasis.mk hv_orth hv_top.ge
  have hb_apply : ∀ l : Λ, (b l : Lp ℂ 2 μ) = expCharLp μ l.1 := fun l ↦ by
    have h := congrFun (HilbertBasis.coe_mk hv_orth hv_top.ge) l
    exact congrArg Subtype.val h
  have hproj_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      spectralSum μ Λ ξ = ‖V.starProjection (expCharLp μ (-ξ))‖ ^ 2 := by
    intro ξ
    let p : V := ⟨V.starProjection (expCharLp μ (-ξ)), V.starProjection_apply_mem _⟩
    have hre := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner p p)
    have hterm : ∀ l : Λ, (⟪p, b l⟫_ℂ * ⟪b l, p⟫_ℂ).re =
        ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 := fun l ↦ by
      rw [← inner_conj_symm p (b l), mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
      congr 1
      change ‖⟪(b l : Lp ℂ 2 μ), V.starProjection (expCharLp μ (-ξ))⟫_ℂ‖ =
        ‖fourierMeasure μ (ξ + l.1)‖
      rw [hb_apply, norm_inner_symm, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hv_mem l), inner_expCharLp,
        show l.1 - -ξ = ξ + l.1 by abel]
    have hp_self : (⟪p, p⟫_ℂ).re = ‖p‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖p‖ : ℝ) : ℂ) ^ 2).re = ‖p‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Complex.reCLM_apply, hterm, hp_self] at hre
    rw [spectralSum_def, hre.tsum_eq]
    rfl
  have hexp_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ expCharLp μ (-ξ)) :=
    (continuous_expCharLp μ).comp continuous_neg
  have hnorm_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖V.starProjection (expCharLp μ (-ξ))‖ ^ 2) :=
    ((V.starProjection.continuous.comp hexp_cont).norm).pow 2
  simpa only [funext hproj_eq] using hnorm_cont

end Lemma22

/-! ### Lemma 2.3: Block-partition equality in Bessel's inequality -/

section Lemma23

/-- **Lemma 2.3 (`\label{lem2.3}`, equation `\label{(2.1)}`)**: Let $A = \bigcup_{i \in I} A_i$
be partitioned into nonempty blocks, let $a_\lambda, b_\lambda \ge 0$, and put
$M_i = \sup_{\lambda \in A_i} b_\lambda$. If $\sum_{\lambda \in A_i} a_\lambda \le 1$,
$\sum_{i \in I} M_i \le 1$, and $\sum_{i \in I} \sum_{\lambda \in A_i} a_\lambda b_\lambda = 1$,
then $\sum_{i \in I} M_i = 1$, $a_\lambda (M_i - b_\lambda) = 0$ for every $\lambda \in A_i$,
and $M_i (1 - \sum_{\lambda \in A_i} a_\lambda) = 0$ for every $i \in I$. -/
theorem lem2_3 {ι α : Type*}
    (A : ι → Set α) (hA_ne : ∀ i, (A i).Nonempty)
    (a b : α → ℝ)
    (ha_nonneg : ∀ l, 0 ≤ a l) (hb_nonneg : ∀ l, 0 ≤ b l)
    (hb_bdd : ∀ i, BddAbove (Set.range fun l : A i ↦ b l.1))
    (ha_summ : ∀ i, Summable fun l : A i ↦ a l.1)
    (M : ι → ℝ) (hM_def : ∀ i, M i = ⨆ l : A i, b l.1)
    (hM_summ : Summable M)
    (ha_sum : ∀ i, ∑' l : A i, a l.1 ≤ 1)
    (hM_sum : ∑' i : ι, M i ≤ 1)
    (hab_sum : ∑' i : ι, ∑' l : A i, a l.1 * b l.1 = 1) :
    (∑' i : ι, M i = 1) ∧
    (∀ i : ι, ∀ l ∈ A i, a l * (M i - b l) = 0) ∧
    (∀ i : ι, M i * (1 - ∑' l : A i, a l.1) = 0) ∧
    (∀ i : ι, ∀ l ∈ A i, 0 < a l → b l = M i) ∧
    (∀ i : ι, 0 < M i → ∑' l : A i, a l.1 = 1) := by
  have hb_le_M : ∀ i, ∀ l : A i, b l.1 ≤ M i := fun i l ↦ by
    rw [hM_def i]
    exact le_ciSup (hb_bdd i) l
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ by
    obtain ⟨l₀, hl₀⟩ := hA_ne i
    exact (hb_nonneg l₀).trans (hb_le_M i ⟨l₀, hl₀⟩)
  let s : ι → ℝ := fun i ↦ ∑' l : A i, a l.1
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ tsum_nonneg fun l ↦ ha_nonneg l.1
  have hab_summ : ∀ i, Summable fun l : A i ↦ a l.1 * b l.1 := fun i ↦ by
    refine ((ha_summ i).mul_left (M i)).of_nonneg_of_le
      (fun l ↦ mul_nonneg (ha_nonneg l.1) (hb_nonneg l.1))
      (fun l ↦ ?_)
    rw [mul_comm (M i)]
    exact mul_le_mul_of_nonneg_left (hb_le_M i l) (ha_nonneg l.1)
  have hdiff_summ : ∀ i, Summable fun l : A i ↦ a l.1 * (M i - b l.1) := fun i ↦ by
    have heq : (fun l : A i ↦ a l.1 * (M i - b l.1)) =
        fun l : A i ↦ a l.1 * M i - a l.1 * b l.1 := by
      ext l; ring
    rw [heq]
    exact ((ha_summ i).mul_right (M i)).sub (hab_summ i)
  have hblock_id : ∀ i, (∑' l : A i, a l.1 * (M i - b l.1)) +
      (∑' l : A i, a l.1 * b l.1) = M i * s i := fun i ↦ by
    rw [← Summable.tsum_add (hdiff_summ i) (hab_summ i)]
    have heq : (fun l : A i ↦ a l.1 * (M i - b l.1) + a l.1 * b l.1) =
        fun l : A i ↦ M i * a l.1 := by
      ext l; ring
    rw [heq, tsum_mul_left]
  let rem : ι → ℝ := fun i ↦ M i * (1 - s i) + ∑' l : A i, a l.1 * (M i - b l.1)
  have hrem_nonneg : ∀ i, 0 ≤ rem i := fun i ↦
    add_nonneg (mul_nonneg (hM_nonneg i) (sub_nonneg.mpr (ha_sum i)))
      (tsum_nonneg fun l ↦ mul_nonneg (ha_nonneg l.1) (sub_nonneg.mpr (hb_le_M i l)))
  have hrem_le_M : ∀ i, rem i ≤ M i := fun i ↦ by
    have h1 : rem i + ∑' l : A i, a l.1 * b l.1 = M i := by
      dsimp [rem]
      linarith [hblock_id i]
    have h2 : 0 ≤ ∑' l : A i, a l.1 * b l.1 :=
      tsum_nonneg fun l ↦ mul_nonneg (ha_nonneg l.1) (hb_nonneg l.1)
    linarith
  have hrem_summ : Summable rem :=
    hM_summ.of_nonneg_of_le hrem_nonneg hrem_le_M
  have hab_outer_summ : Summable fun i : ι ↦ ∑' l : A i, a l.1 * b l.1 := by
    refine hM_summ.of_nonneg_of_le
      (fun i ↦ tsum_nonneg fun l ↦ mul_nonneg (ha_nonneg l.1) (hb_nonneg l.1))
      (fun i ↦ ?_)
    have h1 : rem i + ∑' l : A i, a l.1 * b l.1 = M i := by
      dsimp [rem]; linarith [hblock_id i]
    linarith [hrem_nonneg i]
  have htotal : (1 - ∑' i : ι, M i) + ∑' i : ι, rem i = 0 := by
    have hsum_eq : (∑' i : ι, rem i) + (∑' i : ι, ∑' l : A i, a l.1 * b l.1) = ∑' i : ι, M i := by
      rw [← Summable.tsum_add hrem_summ hab_outer_summ]
      congr 1; ext i; dsimp [rem]; linarith [hblock_id i]
    linarith
  have hM_one : ∑' i : ι, M i = 1 := by
    have h1 : 0 ≤ 1 - ∑' i : ι, M i := sub_nonneg.mpr hM_sum
    have h2 : 0 ≤ ∑' i : ι, rem i := tsum_nonneg hrem_nonneg
    linarith
  have hrem_tsum_zero : ∑' i : ι, rem i = 0 := by linarith
  have hrem_zero : ∀ i, rem i = 0 := fun i ↦
    le_antisymm
      ((hrem_summ.le_tsum i (fun j _ ↦ hrem_nonneg j)).trans_eq hrem_tsum_zero)
      (hrem_nonneg i)
  have hMs_zero : ∀ i, M i * (1 - s i) = 0 := fun i ↦ by
    have h1 : 0 ≤ M i * (1 - s i) := mul_nonneg (hM_nonneg i) (sub_nonneg.mpr (ha_sum i))
    have h2 : 0 ≤ ∑' l : A i, a l.1 * (M i - b l.1) :=
      tsum_nonneg fun l ↦ mul_nonneg (ha_nonneg l.1) (sub_nonneg.mpr (hb_le_M i l))
    have h3 := hrem_zero i
    dsimp [rem] at h3
    linarith
  have hab_diff_zero : ∀ i, ∀ l ∈ A i, a l * (M i - b l) = 0 := fun i l hl ↦ by
    have h1 : 0 ≤ M i * (1 - s i) := mul_nonneg (hM_nonneg i) (sub_nonneg.mpr (ha_sum i))
    have h2 : 0 ≤ ∑' l' : A i, a l'.1 * (M i - b l'.1) :=
      tsum_nonneg fun l' ↦ mul_nonneg (ha_nonneg l'.1) (sub_nonneg.mpr (hb_le_M i l'))
    have h3 := hrem_zero i
    dsimp [rem] at h3
    have htsum0 : ∑' l' : A i, a l'.1 * (M i - b l'.1) = 0 := by linarith
    have hall0 : ∀ l' : A i, a l'.1 * (M i - b l'.1) = 0 := fun l' ↦
      le_antisymm
        (((hdiff_summ i).le_tsum l' (fun l'' _ ↦
          mul_nonneg (ha_nonneg l''.1) (sub_nonneg.mpr (hb_le_M i l'')))).trans_eq htsum0)
        (mul_nonneg (ha_nonneg l'.1) (sub_nonneg.mpr (hb_le_M i l')))
    exact hall0 ⟨l, hl⟩
  refine ⟨hM_one, hab_diff_zero, hMs_zero, ?_, ?_⟩
  · intro i l hl ha_pos
    have h0 := hab_diff_zero i l hl
    rcases mul_eq_zero.mp h0 with ha0 | hMb0
    · linarith
    · exact (sub_eq_zero.mp hMb0).symm
  · intro i hM_pos
    have h0 := hMs_zero i
    rcases mul_eq_zero.mp h0 with hM0 | hs0
    · linarith
    · exact (sub_eq_zero.mp hs0).symm

end Lemma23

end Papers.arxiv_2610_33987
