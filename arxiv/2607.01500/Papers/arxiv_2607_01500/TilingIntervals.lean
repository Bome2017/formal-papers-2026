module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Chun-Kit Lai,
   Kailing Lai, Jinjun Li, "Spectrality of factors of product spectral measures",
   arXiv:2607.01500v1, https://arxiv.org/abs/2607.01500v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01500.DiscreteSpectrum
public import Papers.arxiv_2607_01500.Factors

/-!
# Product Spectrality for Unions of Unit Intervals from Complementary Pairs

Formalization of Theorem 1.5 (`\label{product-tiling interval-intro}`) and Section 3 (lines
849–901) of `arXiv:2607.01500` (*"Spectrality of factors of product spectral measures"* by Mihail
N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li) under standard Lean axioms:

1. **Integer-shifted unit interval unions**: `intAddUnitCubeSet` ($A + [0, 1] \subseteq
   \mathbb{R}^1$), volume formula `volume_intAddUnitCubeSet`, convolution factorization
   `restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure`
   ($\mathrm{vol}|_{A+[0,1]} = \mathrm{vol}|_{[0,1]} \ast \delta_A$), and tiling identity
   `restrict_Icc_zero_eq_conv_intAddUnitCubeSet`
   ($\mathrm{vol}|_{[0,N]} = \mathrm{vol}|_{A+[0,1]} \ast \delta_B$) for complementary pairs
   $(A, B)$ of $N \ge 1$.
2. **Fourier zero set on $[0, N]$ and subgroup containment**: `oneDivNIntSubgroup`
   ($\frac{1}{N}\mathbb{Z} \le \mathbb{R}^1$), `fourierZeroSet_restrict_Icc_zero_union_zero`
   ($\mathcal{Z}(\widehat{\mathrm{vol}|_{[0,N]}}) \cup \{0\} = \frac{1}{N}\mathbb{Z}$), and
   `fourierZeroSet_restrict_intAddUnitCubeSet_subset`
   ($\mathcal{Z}(\widehat{\mathrm{vol}|_{A+[0,1]}}) \cup \{0\} \subseteq \frac{1}{N}\mathbb{Z}$).
3. **Claim (`factor.tex` line 854)**: `isFiniteSpectralMeasure_prodMeasure_restrict_Icc_zero`
   proving that if $(A, B)$ is a complementary pair for $N$ and $\mathrm{vol}|_{A+[0,1]} \times \nu$
   is a finite spectral measure, then $\eta = \mathrm{vol}|_{[0,N]} \times \nu$ is a finite
   spectral measure via Lemma 3.2 (`isSpectrumOf_convFinsetDirac_add`).
4. **Main theorem (Theorem 1.5, `\label{product-tiling interval-intro}`)**:
   `isFiniteSpectralMeasure_right_of_prodMeasure_restrict_intAddUnitCubeSet`, the equivalence
   `isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff`, the spectral-set
   corollary `isSpectralSet_prodSet_intAddUnitCubeSet_iff`, and the explicit example
   $A = \{0, 2\}, B = \{0, 1\}, N = 4$ (`isComplementaryPair_zero_two_zero_one`,
   `isFiniteSpectralMeasure_prodMeasure_twoIntervals_iff`,
   `isSpectralSet_prodSet_twoIntervals_iff`).

## Main declarations

* `Papers.«arxiv-2607.01500».intAddUnitCubeSet`,
  `Papers.«arxiv-2607.01500».volume_intAddUnitCubeSet`,
  `Papers.«arxiv-2607.01500».restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure`,
  `Papers.«arxiv-2607.01500».restrict_Icc_zero_eq_conv_intAddUnitCubeSet`
* `Papers.«arxiv-2607.01500».oneDivNIntSubgroup`,
  `Papers.«arxiv-2607.01500».fourierZeroSet_restrict_Icc_zero_union_zero`,
  `Papers.«arxiv-2607.01500».fourierZeroSet_restrict_intAddUnitCubeSet_subset`
* `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_prodMeasure_restrict_Icc_zero`
* `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff`,
  `Papers.«arxiv-2607.01500».isSpectralSet_prodSet_intAddUnitCubeSet_iff`
  (and `isFiniteSpectralMeasure_right_of_prodMeasure_restrict_intAddUnitCubeSet`)
* `Papers.«arxiv-2607.01500».isComplementaryPair_zero_two_zero_one`,
  `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_prodMeasure_twoIntervals_iff`,
  `Papers.«arxiv-2607.01500».isSpectralSet_prodSet_twoIntervals_iff`

## Source correspondence

* `factor.tex`:
  * §1.5, Theorem 1.5 (`\label{product-tiling interval-intro}`, lines 359–361):
    `isFiniteSpectralMeasure_right_of_prodMeasure_restrict_intAddUnitCubeSet`,
    `isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff`,
    `isSpectralSet_prodSet_intAddUnitCubeSet_iff`
  * §1.5 (line 363) and §3 (line 741): `isComplementaryPair_zero_two_zero_one`,
    `isFiniteSpectralMeasure_prodMeasure_twoIntervals_iff`,
    `isSpectralSet_prodSet_twoIntervals_iff`
  * §3 (lines 849–901, Claim at line 854):
    `restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure`,
    `restrict_Icc_zero_eq_conv_intAddUnitCubeSet`,
    `fourierZeroSet_restrict_Icc_zero_union_zero`,
    `isFiniteSpectralMeasure_prodMeasure_restrict_Icc_zero`
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Integer-shifted unit interval unions and convolution factorizations -/

section IntAddUnitCube

/-- The union of unit intervals $A + [0, 1] = \bigcup_{a \in A} [a, a + 1] \subseteq \mathbb{R}^1$
associated to a finite set of integers $A \subseteq \mathbb{Z}$. -/
@[expose] def intAddUnitCubeSet (A : Finset ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ a ∈ A, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)}

lemma intAddUnitCubeSet_def (A : Finset ℤ) :
    intAddUnitCubeSet A =
      ⋃ a ∈ A, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} := rfl

@[simp, grind =] lemma mem_intAddUnitCubeSet_iff {A : Finset ℤ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intAddUnitCubeSet A ↔ ∃ a ∈ A, (a : ℝ) ≤ x 0 ∧ x 0 ≤ (a : ℝ) + 1 := by
  simp only [intAddUnitCubeSet_def, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, Set.mem_Icc]

@[simp] lemma intAddUnitCubeSet_empty :
    intAddUnitCubeSet (∅ : Finset ℤ) = ∅ := by
  simp [intAddUnitCubeSet_def]

lemma measurableSet_intAddUnitCubeSet (A : Finset ℤ) :
    MeasurableSet (intAddUnitCubeSet A) := by
  rw [intAddUnitCubeSet_def]
  refine Finset.measurableSet_biUnion A fun a _ ↦ ?_
  exact measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

lemma isCompact_intAddUnitCubeSet (A : Finset ℤ) :
    IsCompact (intAddUnitCubeSet A) := by
  rw [intAddUnitCubeSet_def]
  refine A.isCompact_biUnion fun a _ ↦ ?_
  have hsub : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} ⊆
      Metric.closedBall (intVec a) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx
    rw [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  refine (isCompact_closedBall (intVec a) 1).of_isClosed_subset ?_ hsub
  exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

private lemma closedUnitInterval_eq_image_unitCube (a : ℤ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} =
      (fun x ↦ x + intVec a) '' MeasureTheory.unitCubeIcc 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image, MeasureTheory.mem_unitCubeIcc_iff,
    Fin.forall_fin_one]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - intVec a, ?_, sub_add_cancel x (intVec a)⟩, ?_⟩
  · simp only [PiLp.sub_apply, intVec_apply]
    constructor <;> linarith
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    simp only [PiLp.add_apply, intVec_apply]
    constructor <;> linarith

private lemma restrict_closedUnitInterval_eq_map (a : ℤ) :
    volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} =
      (volume.restrict (MeasureTheory.unitCubeIcc 1)).map (fun x ↦ x + intVec a) := by
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x + intVec a) :=
    (Homeomorph.addRight (intVec a)).measurableEmbedding
  rw [closedUnitInterval_eq_image_unitCube a]
  exact ((measurePreserving_add_right volume (intVec a)).restrict_image_emb hemb
    (MeasureTheory.unitCubeIcc 1)).map_eq.symm

private lemma restrict_intAddUnitCubeSet_eq_sum (A : Finset ℤ) :
    volume.restrict (intAddUnitCubeSet A) =
      ∑ a ∈ A,
        volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      let Ia : Set (EuclideanSpace ℝ (Fin 1)) :=
        {x | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)}
      have hunion : intAddUnitCubeSet (insert a s) =
          (Ia \ intAddUnitCubeSet s) ∪ intAddUnitCubeSet s := by
        ext x
        simp only [intAddUnitCubeSet_def, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Ia,
          Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
        tauto
      have hae_disj : AEDisjoint volume Ia (intAddUnitCubeSet s) := by
        rw [AEDisjoint, Set.inter_comm]
        have hsub : intAddUnitCubeSet s ∩ Ia ⊆
            (↑(s.biUnion fun b ↦ ({intVec b, intVec (b + 1)} :
              Finset (EuclideanSpace ℝ (Fin 1)))) : Set (EuclideanSpace ℝ (Fin 1))) := by
          intro x ⟨hxs, hxa⟩
          rw [mem_intAddUnitCubeSet_iff] at hxs
          rcases hxs with ⟨b, hb, hb0, hb1⟩
          simp only [Ia, Set.mem_ofPred_eq, Set.mem_Icc] at hxa
          have hne : b ≠ a := fun hba ↦ ha (hba ▸ hb)
          have hcase : b + 1 ≤ a ∨ a + 1 ≤ b := by omega
          simp only [Finset.coe_biUnion, Finset.coe_pair, Set.mem_iUnion, Finset.mem_coe,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨b, hb, ?_⟩
          rcases hcase with hle1 | hle2
          · have hle1' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hle1
            have hx_eq : x 0 = (b : ℝ) + 1 := by linarith
            right
            refine PiLp.ext fun i ↦ ?_
            fin_cases i
            simp [hx_eq, intVec_apply]
          · have hle2' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hle2
            have hx_eq : x 0 = (b : ℝ) := by linarith
            left
            refine PiLp.ext fun i ↦ ?_
            fin_cases i
            simp [hx_eq, intVec_apply]
        exact measure_mono_null hsub ((Finset.finite_toSet _).measure_zero volume)
      have hae_sdiff : (Ia \ intAddUnitCubeSet s : Set _) =ᵐ[volume] Ia := by
        rw [ae_eq_set]
        refine ⟨by simp, measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hae_disj⟩
        exact ⟨hx1, not_not.mp fun h ↦ hx2 ⟨hx1, h⟩⟩
      rw [hunion, Measure.restrict_union disjoint_sdiff_left (measurableSet_intAddUnitCubeSet s),
        Measure.restrict_congr_set hae_sdiff, Finset.sum_insert ha, ih]

/-- The Lebesgue measure of $A + [0, 1] \subseteq \mathbb{R}^1$ equals $|A|$. -/
theorem volume_intAddUnitCubeSet (A : Finset ℤ) :
    volume (intAddUnitCubeSet A) = (A.card : ℝ≥0∞) := by
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ Set.univ)
    (restrict_intAddUnitCubeSet_eq_sum A)
  rw [Measure.restrict_apply_univ] at h1
  have hsum_apply : (∑ a ∈ A,
      volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)})
      Set.univ =
      ∑ a ∈ A, (volume.restrict {x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)}) Set.univ := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum_apply] at h1
  have hterm : ∀ a ∈ A,
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)})
        Set.univ = 1 := fun a _ ↦ by
    rw [restrict_closedUnitInterval_eq_map a,
      Measure.map_apply (measurable_add_const _) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc 1]
  rw [h1, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

instance instIsFiniteMeasureRestrictIntAddUnitCubeSet (A : Finset ℤ) :
    IsFiniteMeasure (volume.restrict (intAddUnitCubeSet A)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_intAddUnitCubeSet]; exact ENNReal.natCast_lt_top _⟩

/-- Convolution factorization
$\mathrm{vol}|_{A + [0, 1]} = \mathrm{vol}|_{[0, 1]} \ast \delta_A$. -/
theorem restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure (A : Finset ℤ) :
    volume.restrict (intAddUnitCubeSet A) =
      (volume.restrict (MeasureTheory.unitCubeIcc 1)) ∗ intDiracMeasure A := by
  rw [intDiracMeasure_def, conv_diracFinsetMeasure_eq_sum_map, restrict_intAddUnitCubeSet_eq_sum,
    Finset.sum_image (fun _ _ _ _ h ↦ intVec_injective h)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [restrict_closedUnitInterval_eq_map a]

/-- Fourier transform factorization
$\widehat{\mathrm{vol}|_{A+[0,1]}}(\xi) =
\widehat{\mathrm{vol}|_{[0,1]}}(\xi)\,\widehat{\delta_A}(\xi)$. -/
theorem fourierMeasure_restrict_intAddUnitCubeSet (A : Finset ℤ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure (volume.restrict (intAddUnitCubeSet A)) ξ =
      MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1)) ξ *
        MeasureTheory.fourierMeasure (intDiracMeasure A) ξ := by
  have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
        exact ENNReal.one_lt_top⟩
  rw [restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure A, MeasureTheory.fourierMeasure_conv]

lemma intAddUnitCubeSet_natPrefixSet_eq_Icc {N : ℕ} (hN : 1 ≤ N) :
    intAddUnitCubeSet ((natPrefixSet N).image (Nat.cast : ℕ → ℤ)) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)} := by
  ext x
  simp only [mem_intAddUnitCubeSet_iff, Finset.mem_image, mem_natPrefixSet_iff,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hx0, hx1⟩
    push_cast at hx0 hx1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hxN⟩
    by_cases hx_top : x 0 = (N : ℝ)
    · refine ⟨(N - 1 : ℕ), ⟨N - 1, by omega, rfl⟩, ?_, ?_⟩
      · have hcast : (((N - 1 : ℕ) : ℤ) : ℝ) = (N : ℝ) - 1 := by
          rw [Int.cast_natCast, Nat.cast_sub hN, Nat.cast_one]
        linarith
      · have hcast : (((N - 1 : ℕ) : ℤ) : ℝ) = (N : ℝ) - 1 := by
          rw [Int.cast_natCast, Nat.cast_sub hN, Nat.cast_one]
        linarith
    · let k : ℕ := ⌊x 0⌋₊
      have hk_le : (k : ℝ) ≤ x 0 := Nat.floor_le hx0
      have hk_lt : x 0 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x 0)
      have hkN : k < N := by
        by_contra hge
        have hNle : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.not_lt.mp hge)
        exact hx_top (le_antisymm hxN (hNle.trans hk_le))
      exact ⟨(k : ℤ), ⟨k, hkN, rfl⟩, by exact_mod_cast hk_le, by exact_mod_cast hk_lt.le⟩

lemma intAddUnitCubeSet_image_sub (A : Finset ℤ) (c : ℤ) :
    intAddUnitCubeSet (A.image (· - c)) =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x - intVec c) '' intAddUnitCubeSet A := by
  ext x
  simp only [mem_intAddUnitCubeSet_iff, Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h1, h2⟩
    refine ⟨x + intVec c, ⟨a, ha, ?_, ?_⟩, add_sub_cancel_right x (intVec c)⟩
    · simp only [PiLp.add_apply, intVec_apply]; push_cast at h1; linarith
    · simp only [PiLp.add_apply, intVec_apply]; push_cast at h2; linarith
  · rintro ⟨y, ⟨a, ha, h1, h2⟩, rfl⟩
    refine ⟨a - c, ⟨a, ha, rfl⟩, ?_, ?_⟩
    · simp only [PiLp.sub_apply, intVec_apply]; push_cast; linarith
    · simp only [PiLp.sub_apply, intVec_apply]; push_cast; linarith

lemma restrict_intAddUnitCubeSet_image_sub (A : Finset ℤ) (c : ℤ) :
    volume.restrict (intAddUnitCubeSet (A.image (· - c))) =
      (volume.restrict (intAddUnitCubeSet A)).map (fun x ↦ x - intVec c) := by
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x - intVec c) :=
    (Homeomorph.subRight (intVec c)).measurableEmbedding
  rw [intAddUnitCubeSet_image_sub A c]
  exact ((measurePreserving_sub_right volume (intVec c)).restrict_image_emb hemb
    (intAddUnitCubeSet A)).map_eq.symm

private lemma intDiracMeasure_conv_of_isComplementaryPair {N : ℕ} {A B : Finset ℤ}
    (hAB : IsComplementaryPair N A B) :
    intDiracMeasure A ∗ intDiracMeasure B =
      intDiracMeasure ((natPrefixSet N).image (Nat.cast : ℕ → ℤ)) := by
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  rw [MeasureTheory.fourierMeasure_conv,
    fourierMeasure_intDiracMeasure_eq_sum_expChar A ξ,
    fourierMeasure_intDiracMeasure_eq_sum_expChar B ξ,
    fourierMeasure_intDiracMeasure_eq_sum_expChar _ ξ,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← MeasureTheory.expChar_add_right, ← intVec_add]
  rw [← Finset.sum_product']
  rw [isComplementaryPair_iff] at hAB
  have hmem_range : ∀ z ∈ (natPrefixSet N).image (Nat.cast : ℕ → ℤ), 0 ≤ z ∧ z < (N : ℤ) := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k, hk, rfl⟩
    rw [mem_natPrefixSet_iff] at hk
    exact ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩
  refine Finset.sum_nbij'
    (fun p : ℤ × ℤ ↦ p.1 + p.2)
    (fun z : ℤ ↦
      if hz : z ∈ (natPrefixSet N).image (Nat.cast : ℕ → ℤ) then
        let h := hAB.2 z (hmem_range z hz).1 (hmem_range z hz).2
        ((Classical.choose h).1.1, (Classical.choose h).2.1)
      else (0, 0))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨h0, hN⟩ := hAB.1 p.1 hp.1 p.2 hp.2
    rw [Finset.mem_image]
    refine ⟨(p.1 + p.2).toNat, mem_natPrefixSet_iff.mpr ?_, Int.toNat_of_nonneg h0⟩
    exact_mod_cast (Int.toNat_of_nonneg h0).symm ▸ hN
  · intro z hz
    simp only [hz, ↓reduceDIte]
    let h := hAB.2 z (hmem_range z hz).1 (hmem_range z hz).2
    rw [Finset.mem_product]
    exact ⟨(Classical.choose h).1.2, (Classical.choose h).2.2⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨h0, hN⟩ := hAB.1 p.1 hp.1 p.2 hp.2
    have hz : p.1 + p.2 ∈ (natPrefixSet N).image (Nat.cast : ℕ → ℤ) := by
      rw [Finset.mem_image]
      refine ⟨(p.1 + p.2).toNat, mem_natPrefixSet_iff.mpr ?_, Int.toNat_of_nonneg h0⟩
      exact_mod_cast (Int.toNat_of_nonneg h0).symm ▸ hN
    simp only [hz, ↓reduceDIte]
    let hex := hAB.2 (p.1 + p.2) (hmem_range _ hz).1 (hmem_range _ hz).2
    have heq_sub : Classical.choose hex = (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) :=
      ((Classical.choose_spec hex).2 (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) rfl).symm
    exact Prod.ext (congrArg (fun q : A × B ↦ q.1.1) heq_sub)
      (congrArg (fun q : A × B ↦ q.2.1) heq_sub)
  · intro z hz
    simp only [hz, ↓reduceDIte]
    let hex := hAB.2 z (hmem_range z hz).1 (hmem_range z hz).2
    exact (Classical.choose_spec hex).1
  · intro _ _; rfl

/-- Tiling convolution identity (`factor.tex` line 858): if $(A, B)$ is a complementary pair for
$N \ge 1$, then $\mathrm{vol}|_{[0, N]} = \mathrm{vol}|_{A+[0,1]} \ast \delta_B$. -/
theorem restrict_Icc_zero_eq_conv_intAddUnitCubeSet {N : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)} =
      (volume.restrict (intAddUnitCubeSet A)) ∗ intDiracMeasure B := by
  have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
        exact ENNReal.one_lt_top⟩
  rw [← intAddUnitCubeSet_natPrefixSet_eq_Icc hN,
    restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure,
    restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure,
    Measure.conv_assoc, intDiracMeasure_conv_of_isComplementaryPair hAB]

end IntAddUnitCube

/-! ### 2. Rescaled interval $[0, N]$ Fourier zeros and Claim (`factor.tex` line 854) -/

section RescaledInterval

/-- The rank-one additive subgroup $\frac{1}{N}\mathbb{Z} \le \mathbb{R}^1$. -/
def oneDivNIntSubgroup (N : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin 1)) where
  carrier := {ξ : EuclideanSpace ℝ (Fin 1) | ∃ z : ℤ, ξ 0 = (z : ℝ) / (N : ℝ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨za, ha⟩ ⟨zb, hb⟩
    refine ⟨za + zb, ?_⟩
    rw [PiLp.add_apply, ha, hb]
    push_cast
    ring
  neg_mem' := by
    rintro a ⟨za, ha⟩
    refine ⟨-za, ?_⟩
    rw [PiLp.neg_apply, ha]
    push_cast
    ring

lemma mem_oneDivNIntSubgroup_iff {N : ℕ} {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ oneDivNIntSubgroup N ↔ ∃ z : ℤ, ξ 0 = (z : ℝ) / (N : ℝ) := Iff.rfl

private lemma instIsFiniteMeasureRestrictIccZero {N : ℕ} (hN : 1 ≤ N) :
    IsFiniteMeasure
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) :=
  ⟨by
    rw [← intAddUnitCubeSet_natPrefixSet_eq_Icc hN, Measure.restrict_apply_univ,
      volume_intAddUnitCubeSet]
    exact ENNReal.natCast_lt_top _⟩

private lemma fourierMeasure_restrict_Icc_zero {N : ℕ} (hN : 1 ≤ N)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure
        (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) ξ =
      (N : ℂ) * MeasureTheory.fourierMeasure
        (volume.restrict (MeasureTheory.unitCubeIcc 1)) ((N : ℝ) • ξ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hIcc : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)} =ᵐ[volume]
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Ico (0 : ℝ) (N : ℝ)} := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)} \
          {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Ico (0 : ℝ) (N : ℝ)} ⊆
          {intVec (N : ℤ)} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Set.mem_Icc, Set.mem_Ico] at hx1 hx2
        have hxN : x 0 = (N : ℝ) := by
          by_contra hne
          exact hx2 ⟨hx1.1, lt_of_le_of_ne hx1.2 hne⟩
        refine PiLp.ext fun i ↦ ?_
        fin_cases i
        simp [hxN, intVec_apply]
      exact measure_mono_null hsub (measure_singleton _)
    · have hemp : {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Ico (0 : ℝ) (N : ℝ)} \
          {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)} = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Fin.forall_fin_one, Set.mem_Ico,
          Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨hx, hnot⟩ ↦ hnot ⟨hx.1, hx.2.le⟩
      rw [hemp, measure_empty]
  rw [Measure.restrict_congr_set hIcc,
    MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (N : ℝ))
      (fun _ ↦ hNpos.le), Fin.prod_univ_one,
    ← MeasureTheory.volume_restrict_unitCubeIco_eq, MeasureTheory.unitCubeIco_def,
    MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one), Fin.prod_univ_one]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (-(2 * Real.pi * ξ 0 * u : ℝ) * Complex.I)) hNne
    (a := 0) (b := 1)
  have hfun_eq : (fun u : ℝ ↦ Complex.exp (-(2 * Real.pi * ((N : ℝ) * ξ 0) * u : ℝ) * Complex.I)) =
      (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * ξ 0 * ((N : ℝ) * x) : ℝ) * Complex.I)) := by
    ext u; congr 1; push_cast; ring
  rw [hfun_eq, hsub, mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Fourier zero set of Lebesgue measure restricted to $[0, N] \subseteq \mathbb{R}^1$
(`factor.tex` line 860): $\mathcal{Z}(\widehat{\mathrm{vol}|_{[0,N]}}) \cup \{0\} =
\frac{1}{N}\mathbb{Z}$. -/
theorem fourierZeroSet_restrict_Icc_zero_union_zero {N : ℕ} (hN : 1 ≤ N) :
    fourierZeroSet
        (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) ∪
      {0} = (oneDivNIntSubgroup N : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNne_c : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNne
  ext ξ
  simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_singleton_iff, SetLike.mem_coe,
    mem_oneDivNIntSubgroup_iff, fourierMeasure_restrict_Icc_zero hN, mul_eq_zero,
    or_iff_right hNne_c]
  have hzero_cube :
      MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1))
        ((N : ℝ) • ξ) = 0 ↔
        (N : ℝ) • ξ ∈ fourierZeroSet (volume.restrict (MeasureTheory.unitCubeIcc 1)) := Iff.rfl
  rw [hzero_cube, fourierZeroSet_restrict_unitCube_one]
  simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro (⟨⟨f, hf⟩, _⟩ | rfl)
    · refine ⟨f 0, ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hf
      rw [MeasureTheory.zLatticeVec_apply, PiLp.smul_apply, smul_eq_mul] at h0
      exact eq_div_of_mul_eq hNne (mul_comm (N : ℝ) (ξ 0) ▸ h0.symm)
    · exact ⟨0, by simp⟩
  · rintro ⟨z, hz⟩
    by_cases hz0 : z = 0
    · right
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      simp [hz, hz0]
    · left
      refine ⟨⟨fun _ ↦ z, ?_⟩, fun hsmul ↦ hz0 ?_⟩
      · refine PiLp.ext fun i ↦ ?_
        fin_cases i
        simp [MeasureTheory.zLatticeVec_apply, hz, mul_div_cancel₀ _ hNne]
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsmul
        rw [PiLp.smul_apply, smul_eq_mul, hz, mul_div_cancel₀ _ hNne, PiLp.zero_apply] at h0
        exact Int.cast_eq_zero.mp h0

/-- Subgroup containment $\mathcal{Z}(\widehat{\mathrm{vol}|_{A+[0,1]}}) \cup \{0\} \subseteq
\frac{1}{N}\mathbb{Z}$ for any complementary pair $(A, B)$ of $N \ge 1$
(`factor.tex` line 870). -/
theorem fourierZeroSet_restrict_intAddUnitCubeSet_subset {N : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    fourierZeroSet (volume.restrict (intAddUnitCubeSet A)) ∪ {0} ⊆
      (oneDivNIntSubgroup N : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [← fourierZeroSet_restrict_Icc_zero_union_zero hN,
    restrict_Icc_zero_eq_conv_intAddUnitCubeSet hN hAB]
  intro ξ hξ
  rcases hξ with hξ | rfl
  · left
    rw [mem_fourierZeroSet_iff] at hξ
    rw [mem_fourierZeroSet_iff, MeasureTheory.fourierMeasure_conv, hξ, zero_mul]
  · exact Or.inr rfl

private lemma prodMeasure_conv_intDiracMeasure_left {m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (B : Finset ℤ) :
    prodMeasure (μ ∗ intDiracMeasure B) ν =
      (prodMeasure μ ν) ∗
        diracFinsetMeasure (B.image (fun b ↦ tauVec (m := m) (intVec b))) := by
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  rw [fourierMeasure_prodMeasure, MeasureTheory.fourierMeasure_conv,
    fourierMeasure_conv_diracFinsetMeasure, fourierMeasure_prodMeasure,
    fourierMeasure_intDiracMeasure_eq_sum_expChar, fourierMeasure_diracFinsetMeasure,
    Finset.sum_image (fun b₁ _ b₂ _ h ↦ by
      apply intVec_injective
      have h0 := congrArg (fstVec (n := 1) (m := m)) h
      simpa [fstVec_tauVec] using h0)]
  have hsum : ∑ b ∈ B, MeasureTheory.expChar ξ (tauVec (m := m) (intVec b)) =
      ∑ b ∈ B, MeasureTheory.expChar (fstVec ξ) (intVec b) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [tauVec_def, expChar_pairVec_right, MeasureTheory.expChar_zero_right, mul_one]
  rw [hsum]
  ring

private lemma disjoint_fourierZeroSet_intDiracMeasure_restrict_intAddUnitCubeSet
    {N : ℕ} {A B : Finset ℤ} (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    Disjoint
      (fourierZeroSet (volume.restrict (intAddUnitCubeSet A)) ∪ {0})
      (fourierZeroSet (intDiracMeasure B)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hpart_union, hpart_disj⟩ :=
    fourierZeroSet_intDiracMeasure_complementaryPair_partition hN hAB
  rw [Set.disjoint_left]
  intro ξ hξA hξB
  have hξB_on : ξ ∈ {ξ : EuclideanSpace ℝ (Fin 1) |
      ∃ z ∈ notMultipleSet N, ξ 0 = (z : ℝ) / (N : ℝ)} := by
    rw [← hpart_union]
    exact Or.inr hξB
  rcases hξB_on with ⟨z, hz_not_mul, hξ0⟩
  rcases hξA with hξA | rfl
  · rw [mem_fourierZeroSet_iff, fourierMeasure_restrict_intAddUnitCubeSet A ξ, mul_eq_zero] at hξA
    rcases hξA with hcube0 | hA0
    · have hcube_mem : ξ ∈ fourierZeroSet (volume.restrict (MeasureTheory.unitCubeIcc 1)) := hcube0
      rw [fourierZeroSet_restrict_unitCube_one] at hcube_mem
      rcases hcube_mem with ⟨⟨f, hf⟩, _⟩
      have hf0 : ξ 0 = (f 0 : ℝ) := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hf
        simpa [MeasureTheory.zLatticeVec_apply] using h0.symm
      have hz_eq : z = (N : ℤ) * f 0 := by
        have hreal : (z : ℝ) = ((N : ℤ) * f 0 : ℤ) := by
          push_cast
          have hmul := congrArg (· * (N : ℝ)) (hξ0.symm.trans hf0)
          simp only [div_mul_cancel₀ _ hNne] at hmul
          linarith
        exact Int.cast_injective hreal
      exact hz_not_mul ⟨f 0, hz_eq⟩
    · exact Set.disjoint_left.mp hpart_disj hA0 hξB
  · simp only [PiLp.zero_apply] at hξ0
    have hz0 : z = 0 := by
      have hmul := congrArg (· * (N : ℝ)) hξ0
      simp only [zero_mul, div_mul_cancel₀ _ hNne] at hmul
      exact Int.cast_eq_zero.mp hmul.symm
    exact hz_not_mul ⟨0, by simp [hz0]⟩

/-- **Claim (`factor.tex` line 854).** If $(A, B)$ is a complementary pair for $N \ge 1$ and
$\mathrm{vol}|_{A+[0,1]} \times \nu$ is a finite spectral measure on $\mathbb{R}^{1+m}$, then
$\eta = \mathrm{vol}|_{[0,N]} \times \nu$ is a finite spectral measure on $\mathbb{R}^{1+m}$. -/
theorem isFiniteSpectralMeasure_prodMeasure_restrict_Icc_zero {N m : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure ν]
    (hρ : IsFiniteSpectralMeasure (prodMeasure (volume.restrict (intAddUnitCubeSet A)) ν)) :
    IsFiniteSpectralMeasure
      (prodMeasure (volume.restrict {x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) ν) := by
  classical
  let μ := volume.restrict (intAddUnitCubeSet A)
  have hρ_ne : prodMeasure μ ν ≠ 0 := hρ.ne_zero
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hρ_ne (by
    rw [prodMeasure_def, h0, Measure.zero_prod, Measure.map_zero])
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hμ_ne (by simp [μ, hemp])
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard := hAB.card_mul
    rw [hemp, Finset.card_empty, mul_zero] at hcard
    omega
  obtain ⟨Λ, hΛ_spec, hΛ_sub⟩ :=
    exists_spectrum_subset_prodSet_addSubgroup (oneDivNIntSubgroup N)
      (fourierZeroSet_restrict_intAddUnitCubeSet_subset hN hAB) hρ
  obtain ⟨Λ_B, hΛB_card, hΛB_grid, hΛB_spec⟩ :=
    exists_finset_spectrum_intDiracMeasure_of_isComplementaryPair hN hAB.symm
  let D : Finset (EuclideanSpace ℝ (Fin (1 + m))) :=
    B.image (fun b ↦ tauVec (m := m) (intVec b))
  let T : Finset (EuclideanSpace ℝ (Fin (1 + m))) :=
    Λ_B.image (fun l ↦ tauVec (m := m) l)
  have hD_ne : D.Nonempty := hB_ne.image _
  have hT_card : T.card = D.card := by
    have hT_inj : T.card = Λ_B.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have h0 := congrArg (fstVec (n := 1) (m := m)) h
        simpa [fstVec_tauVec] using h0)
    have hD_inj : D.card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ by
        apply intVec_injective
        have h0 := congrArg (fstVec (n := 1) (m := m)) h
        simpa [fstVec_tauVec] using h0)
    rw [hT_inj, hD_inj, hΛB_card]
  have hη_eq : prodMeasure (volume.restrict {x : EuclideanSpace ℝ (Fin 1) |
      x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) ν = (prodMeasure μ ν) ∗ diracFinsetMeasure D := by
    rw [restrict_Icc_zero_eq_conv_intAddUnitCubeSet hN hAB,
      prodMeasure_conv_intDiracMeasure_left]
  let E_b : ℤ → Set (EuclideanSpace ℝ (Fin (1 + m))) := fun b ↦
    prodSet {x : EuclideanSpace ℝ (Fin 1) |
      ∃ a ∈ A, (a + b : ℝ) ≤ x 0 ∧ x 0 ≤ (a + b : ℝ) + 1} Set.univ
  have hEb_closed : ∀ b : ℤ, IsClosed (E_b b) := fun b ↦ by
    have heq : E_b b =
        ⋃ a ∈ A, {z : EuclideanSpace ℝ (Fin (1 + m)) |
          z 0 ∈ Set.Icc ((a + b : ℝ)) ((a + b : ℝ) + 1)} := by
      ext z
      simp only [E_b, mem_prodSet_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq,
        Set.mem_iUnion, exists_prop, Set.mem_Icc]
      rfl
    rw [heq]
    refine A.finite_toSet.isClosed_biUnion fun a _ ↦ ?_
    exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin (1 + m) ↦ ℝ) 0)
  have hnull_prod : ∀ S : Set (EuclideanSpace ℝ (Fin 1)),
      MeasurableSet S → μ S = 0 → prodMeasure μ ν (prodSet S Set.univ) = 0 := fun S hS hμS ↦ by
    rw [prodMeasure_def, Measure.map_apply measurable_pairVec
      (measurableSet_prodSet hS MeasurableSet.univ)]
    have hpre_pair : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) ↦
        pairVec p.1 p.2) ⁻¹' prodSet S Set.univ = S ×ˢ Set.univ := by
      ext p; simp [mem_prodSet_iff]
    rw [hpre_pair, Measure.prod_prod, hμS, zero_mul]
  have hsupp_sub : ∀ b : ℤ,
      Measure.support ((prodMeasure μ ν).map (· + tauVec (m := m) (intVec b))) ⊆ E_b b := by
    intro b z hz
    by_contra hzEb
    have hemb : MeasurableEmbedding
        (fun w : EuclideanSpace ℝ (Fin (1 + m)) ↦ w + tauVec (m := m) (intVec b)) :=
      (Homeomorph.addRight _).measurableEmbedding
    have hmeas0 : ((prodMeasure μ ν).map (· + tauVec (m := m) (intVec b))) (E_b b)ᶜ = 0 := by
      rw [Measure.map_apply hemb.measurable (hEb_closed b).isOpen_compl.measurableSet]
      have hpre : (fun w : EuclideanSpace ℝ (Fin (1 + m)) ↦ w + tauVec (m := m) (intVec b)) ⁻¹'
          (E_b b)ᶜ ⊆ prodSet (intAddUnitCubeSet A)ᶜ Set.univ := by
        intro w hw
        rw [Set.mem_preimage, Set.mem_compl_iff] at hw
        rw [mem_prodSet_iff]
        refine ⟨fun hwA ↦ hw ?_, Set.mem_univ _⟩
        rw [mem_intAddUnitCubeSet_iff] at hwA
        rcases hwA with ⟨a, ha, h1, h2⟩
        simp only [E_b, mem_prodSet_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq]
        have h0 : (w + tauVec (m := m) (intVec b)) 0 = w 0 + (b : ℝ) := by
          rw [PiLp.add_apply, tauVec_def,
            show (0 : Fin (1 + m)) = Fin.castAdd m 0 from rfl, pairVec_apply_castAdd,
            intVec_apply]
        change (a : ℝ) ≤ w 0 at h1
        change w 0 ≤ (a : ℝ) + 1 at h2
        change ∃ a' ∈ A, (a' : ℝ) + (b : ℝ) ≤ (w + tauVec (m := m) (intVec b)) 0 ∧
          (w + tauVec (m := m) (intVec b)) 0 ≤ (a' : ℝ) + (b : ℝ) + 1
        exact ⟨a, ha, by linarith, by linarith⟩
      refine measure_mono_null hpre (hnull_prod _ (measurableSet_intAddUnitCubeSet A).compl ?_)
      rw [Measure.restrict_apply (measurableSet_intAddUnitCubeSet A).compl, compl_inter_self,
        measure_empty]
    have hsmall : ∀ᶠ U in (𝓝 z).smallSets,
        ((prodMeasure μ ν).map (· + tauVec (m := m) (intVec b))) U = 0 :=
      Filter.eventually_smallSets.mpr
        ⟨(E_b b)ᶜ, (hEb_closed b).isOpen_compl.mem_nhds hzEb,
          fun _ hU ↦ measure_mono_null hU hmeas0⟩
    exact Measure.notMem_support_iff.mpr hsmall hz
  have hpack : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      ((prodMeasure μ ν).map (· + d₁))
        (Measure.support ((prodMeasure μ ν).map (· + d₂))) = 0 := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨b₁, hb₁, rfl⟩
    rcases hd₂ with ⟨b₂, hb₂, rfl⟩
    have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (by rw [h])
    refine measure_mono_null (hsupp_sub b₂) ?_
    have hemb : MeasurableEmbedding
        (fun z : EuclideanSpace ℝ (Fin (1 + m)) ↦ z + tauVec (m := m) (intVec b₁)) :=
      (Homeomorph.addRight _).measurableEmbedding
    rw [Measure.map_apply hemb.measurable (hEb_closed b₂).measurableSet]
    let F_fin : Finset (EuclideanSpace ℝ (Fin 1)) :=
      A.biUnion fun a ↦ {intVec (a + b₂ - b₁), intVec (a + b₂ - b₁ + 1)}
    have hpre_sub : (fun z : EuclideanSpace ℝ (Fin (1 + m)) ↦
        z + tauVec (m := m) (intVec b₁)) ⁻¹' (E_b b₂) ⊆
        prodSet (intAddUnitCubeSet A)ᶜ Set.univ ∪
          prodSet (F_fin : Set (EuclideanSpace ℝ (Fin 1))) Set.univ := by
      intro z hz
      by_cases hzA : fstVec z ∈ intAddUnitCubeSet A
      · right
        rw [Set.mem_preimage] at hz
        simp only [E_b, mem_prodSet_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq] at hz
        rcases hz with ⟨a₂, ha₂, h1, h2⟩
        have h0 : (z + tauVec (m := m) (intVec b₁)) 0 = z 0 + (b₁ : ℝ) := by
          rw [PiLp.add_apply, tauVec_def,
            show (0 : Fin (1 + m)) = Fin.castAdd m 0 from rfl, pairVec_apply_castAdd,
            intVec_apply]
        rw [mem_prodSet_iff]
        refine ⟨?_, Set.mem_univ _⟩
        rw [mem_intAddUnitCubeSet_iff] at hzA
        rcases hzA with ⟨a₁, ha₁, ha1_lo, ha1_hi⟩
        have hsum_ne : a₁ + b₁ ≠ a₂ + b₂ := by
          intro heq
          have hunique := ((isComplementaryPair_iff).mp hAB).2 (a₁ + b₁)
            (((isComplementaryPair_iff).mp hAB).1 a₁ ha₁ b₁ hb₁).1
            (((isComplementaryPair_iff).mp hAB).1 a₁ ha₁ b₁ hb₁).2
          have hp := hunique.unique (y₁ := (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))
            (y₂ := (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) rfl heq.symm
          exact hb_ne (congrArg (fun p : A × B ↦ (p.2 : ℤ)) hp)
        simp only [F_fin, Finset.coe_biUnion, Finset.coe_pair, Set.mem_iUnion, Finset.mem_coe,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨a₂, ha₂, ?_⟩
        have hfst0 : (fstVec z) 0 = z 0 := fstVec_apply z 0
        rw [hfst0] at ha1_lo ha1_hi
        change (a₂ : ℝ) + (b₂ : ℝ) ≤ (z + tauVec (m := m) (intVec b₁)) 0 at h1
        change (z + tauVec (m := m) (intVec b₁)) 0 ≤ (a₂ : ℝ) + (b₂ : ℝ) + 1 at h2
        have hz1 : (a₂ : ℝ) + (b₂ : ℝ) ≤ z 0 + (b₁ : ℝ) := by linarith [h1, h0]
        have hz2 : z 0 + (b₁ : ℝ) ≤ (a₂ : ℝ) + (b₂ : ℝ) + 1 := by linarith [h2, h0]
        have hcase : a₁ + b₁ + 1 ≤ a₂ + b₂ ∨ a₂ + b₂ + 1 ≤ a₁ + b₁ := by omega
        rcases hcase with hle1 | hle2
        · have hle1' : (a₁ : ℝ) + (b₁ : ℝ) + 1 ≤ (a₂ : ℝ) + (b₂ : ℝ) := by exact_mod_cast hle1
          have hz_eq : (fstVec z) 0 = ((a₂ + b₂ - b₁ : ℤ) : ℝ) := by
            rw [hfst0]; push_cast; linarith
          left
          refine PiLp.ext fun i ↦ ?_
          fin_cases i
          rw [intVec_apply]
          exact hz_eq
        · have hle2' : (a₂ : ℝ) + (b₂ : ℝ) + 1 ≤ (a₁ : ℝ) + (b₁ : ℝ) := by exact_mod_cast hle2
          have hz_eq : (fstVec z) 0 = ((a₂ + b₂ - b₁ + 1 : ℤ) : ℝ) := by
            rw [hfst0]; push_cast; linarith
          right
          refine PiLp.ext fun i ↦ ?_
          fin_cases i
          rw [intVec_apply]
          exact hz_eq
      · left
        rw [mem_prodSet_iff]
        exact ⟨hzA, Set.mem_univ _⟩
    refine measure_mono_null hpre_sub (measure_union_null ?_ ?_)
    · refine hnull_prod _ (measurableSet_intAddUnitCubeSet A).compl ?_
      rw [Measure.restrict_apply (measurableSet_intAddUnitCubeSet A).compl, compl_inter_self,
        measure_empty]
    · refine hnull_prod _ (Finset.measurableSet F_fin) ?_
      rw [Measure.restrict_apply (Finset.measurableSet F_fin)]
      exact measure_mono_null Set.inter_subset_left
        ((Finset.finite_toSet F_fin).measure_zero volume)
  have hdisj_Z := disjoint_fourierZeroSet_intDiracMeasure_restrict_intAddUnitCubeSet hN hAB
  have : NeZero μ := ⟨hμ_ne⟩
  have : NeZero ν := ⟨fun h0 ↦ hρ_ne (by
    rw [prodMeasure_def, h0, Measure.prod_zero, Measure.map_zero])⟩
  have hkey : ∀ l₁ ∈ Λ, ∀ u₁ ∈ Λ_B, ∀ l₂ ∈ Λ, ∀ u₂ ∈ Λ_B,
      sndVec l₁ - sndVec l₂ ∉ fourierZeroSet ν →
      fstVec l₁ - fstVec l₂ = u₂ - u₁ →
      l₁ = l₂ ∧ u₁ = u₂ := by
    intro l₁ hl₁ u₁ hu₁ l₂ hl₂ u₂ hu₂ hsnd hfst
    have hu_eq : u₁ = u₂ := by
      by_contra hune
      have hu_zero : u₂ - u₁ ∈ fourierZeroSet (intDiracMeasure B) :=
        isExpOrthogonalSet_iff.mp hΛB_spec.isExpOrthogonalSet u₂ hu₂ u₁ hu₁ (Ne.symm hune)
      have hl_ne : l₁ ≠ l₂ := fun hll ↦ hune (sub_eq_zero.mp (by rw [← hfst, hll, sub_self])).symm
      have hl_zero : l₁ - l₂ ∈ fourierZeroSet (prodMeasure μ ν) :=
        isExpOrthogonalSet_iff.mp hΛ_spec.isExpOrthogonalSet l₁ hl₁ l₂ hl₂ hl_ne
      rw [fourierZeroSet_prodMeasure] at hl_zero
      rcases hl_zero with hfst_zero | hsnd_zero
      · rw [fstVec_sub, hfst] at hfst_zero
        exact Set.disjoint_left.mp hdisj_Z (Or.inl hfst_zero) hu_zero
      · rw [sndVec_sub] at hsnd_zero
        exact hsnd hsnd_zero
    subst hu_eq
    rw [sub_self, sub_eq_zero] at hfst
    have hl_eq : l₁ = l₂ := by
      by_contra hlne
      have hl_zero : l₁ - l₂ ∈ fourierZeroSet (prodMeasure μ ν) :=
        isExpOrthogonalSet_iff.mp hΛ_spec.isExpOrthogonalSet l₁ hl₁ l₂ hl₂ hlne
      rw [fourierZeroSet_prodMeasure] at hl_zero
      rcases hl_zero with hfst_zero | hsnd_zero
      · rw [fstVec_sub, hfst, sub_self] at hfst_zero
        exact zero_notMem_fourierZeroSet μ hfst_zero
      · rw [sndVec_sub] at hsnd_zero
        exact hsnd hsnd_zero
    exact ⟨hl_eq, rfl⟩
  have hinj : ∀ l₁ ∈ Λ, ∀ t₁ ∈ T, ∀ l₂ ∈ Λ, ∀ t₂ ∈ T,
      l₁ + t₁ = l₂ + t₂ → l₁ = l₂ ∧ t₁ = t₂ := by
    intro l₁ hl₁ t₁ ht₁ l₂ hl₂ t₂ ht₂ heq
    rw [Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨u₁, hu₁, rfl⟩
    rcases ht₂ with ⟨u₂, hu₂, rfl⟩
    have hfst : fstVec l₁ - fstVec l₂ = u₂ - u₁ := by
      have h0 := congrArg (fstVec (n := 1) (m := m)) heq
      simp only [fstVec_add, fstVec_tauVec] at h0
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h0)
    have hsnd_eq : sndVec l₁ = sndVec l₂ := by
      have h0 := congrArg (sndVec (n := 1) (m := m)) heq
      simpa [sndVec_add, sndVec_tauVec] using h0
    have hsnd_not : sndVec l₁ - sndVec l₂ ∉ fourierZeroSet ν := by
      rw [hsnd_eq, sub_self]
      exact zero_notMem_fourierZeroSet ν
    obtain ⟨hl_eq, hu_eq⟩ := hkey l₁ hl₁ u₁ hu₁ l₂ hl₂ u₂ hu₂ hsnd_not hfst
    exact ⟨hl_eq, by rw [hu_eq]⟩
  have horth : IsExpOrthogonalSet ((prodMeasure μ ν) ∗ diracFinsetMeasure D)
      {γ | ∃ l ∈ Λ, ∃ t ∈ T, γ = l + t} := by
    rw [isExpOrthogonalSet_iff]
    rintro γ₁ ⟨l₁, hl₁, t₁, ht₁, rfl⟩ γ₂ ⟨l₂, hl₂, t₂, ht₂, rfl⟩ hne
    change (l₁ + t₁) - (l₂ + t₂) ∈ fourierZeroSet ((prodMeasure μ ν) ∗ diracFinsetMeasure D)
    rw [← hη_eq, fourierZeroSet_prodMeasure]
    rw [Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨u₁, hu₁, rfl⟩
    rcases ht₂ with ⟨u₂, hu₂, rfl⟩
    by_cases hsnd_zero : sndVec (l₁ + tauVec (m := m) u₁ - (l₂ + tauVec (m := m) u₂)) ∈
        fourierZeroSet ν
    · exact Or.inr hsnd_zero
    · left
      have hsnd_not : sndVec l₁ - sndVec l₂ ∉ fourierZeroSet ν := by
        simpa [sndVec_sub, sndVec_add, sndVec_tauVec] using hsnd_zero
      have hfst_ne_zero :
          fstVec (l₁ + tauVec (m := m) u₁ - (l₂ + tauVec (m := m) u₂)) ≠ 0 := by
        intro h0
        simp only [fstVec_sub, fstVec_add, fstVec_tauVec] at h0
        have hfst : fstVec l₁ - fstVec l₂ = u₂ - u₁ := by
          have hsub0 : (fstVec l₁ - fstVec l₂) - (u₂ - u₁) = 0 := by
            calc (fstVec l₁ - fstVec l₂) - (u₂ - u₁)
                = (fstVec l₁ + u₁) - (fstVec l₂ + u₂) := by abel
              _ = 0 := h0
          exact sub_eq_zero.mp hsub0
        obtain ⟨hl_eq, hu_eq⟩ := hkey l₁ hl₁ u₁ hu₁ l₂ hl₂ u₂ hu₂ hsnd_not hfst
        exact hne (by rw [hl_eq, hu_eq])
      have hl1_mem : fstVec l₁ ∈ oneDivNIntSubgroup N := (hΛ_sub hl₁).1
      have hl2_mem : fstVec l₂ ∈ oneDivNIntSubgroup N := (hΛ_sub hl₂).1
      have hu1_mem : u₁ ∈ oneDivNIntSubgroup N := hΛB_grid u₁ hu₁
      have hu2_mem : u₂ ∈ oneDivNIntSubgroup N := hΛB_grid u₂ hu₂
      have hfst_mem :
          fstVec (l₁ + tauVec (m := m) u₁ - (l₂ + tauVec (m := m) u₂)) ∈
            (oneDivNIntSubgroup N : Set (EuclideanSpace ℝ (Fin 1))) \ {0} := by
        refine ⟨?_, hfst_ne_zero⟩
        simp only [SetLike.mem_coe, fstVec_sub, fstVec_add, fstVec_tauVec]
        exact (oneDivNIntSubgroup N).sub_mem ((oneDivNIntSubgroup N).add_mem hl1_mem hu1_mem)
          ((oneDivNIntSubgroup N).add_mem hl2_mem hu2_mem)
      have hsub_eq : (oneDivNIntSubgroup N : Set (EuclideanSpace ℝ (Fin 1))) \ {0} =
          fourierZeroSet (volume.restrict {x : EuclideanSpace ℝ (Fin 1) |
            x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) := by
        rw [← fourierZeroSet_restrict_Icc_zero_union_zero hN, Set.union_sdiff_right]
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hx rfl
        rw [mem_fourierZeroSet_iff, MeasureTheory.fourierMeasure_zero, Complex.ofReal_eq_zero,
          Measure.real_def, Measure.restrict_apply_univ,
          ← intAddUnitCubeSet_natPrefixSet_eq_Icc hN, volume_intAddUnitCubeSet,
          Finset.card_image_of_injective _ Nat.cast_injective, card_natPrefixSet,
          ENNReal.toReal_natCast, Nat.cast_eq_zero] at hx
        omega
      rwa [← hsub_eq]
  rw [hη_eq]
  exact ⟨{γ | ∃ l ∈ Λ, ∃ t ∈ T, γ = l + t},
    isSpectrumOf_convFinsetDirac_add hΛ_spec hD_ne hpack hT_card hinj horth⟩

end RescaledInterval

/-! ### 3. Main theorem for complementary-pair interval unions (Theorem 1.5) -/

section ComplementaryIntervalTheorem

/-- **Theorem 1.5 (`\label{product-tiling interval-intro}`, `factor.tex` lines 359–361).**
Let $(A, B)$ be a complementary pair for $N \ge 1$ and let $\mu = \mathrm{vol}|_{A+[0,1]}$ be
Lebesgue measure restricted to $A + [0, 1] \subseteq \mathbb{R}^1$. For any finite Borel measure
$\nu$ on $\mathbb{R}^m$, if $\mu \times \nu$ is a finite spectral measure on $\mathbb{R}^{1+m}$,
then $\nu$ is a finite spectral measure on $\mathbb{R}^m$. -/
theorem isFiniteSpectralMeasure_right_of_prodMeasure_restrict_intAddUnitCubeSet
    {N m : ℕ} {A B : Finset ℤ} (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν]
    (hρ : IsFiniteSpectralMeasure (prodMeasure (volume.restrict (intAddUnitCubeSet A)) ν)) :
    IsFiniteSpectralMeasure ν := by
  have hη : IsFiniteSpectralMeasure
      (prodMeasure (volume.restrict {x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Icc (0 : ℝ) (N : ℝ)}) ν) :=
    isFiniteSpectralMeasure_prodMeasure_restrict_Icc_zero hN hAB ν hρ
  have := instIsFiniteMeasureRestrictIccZero hN
  exact (isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq
    (oneDivNIntSubgroup N) (fourierZeroSet_restrict_Icc_zero_union_zero hN) hη).1

/-- Spectrality of $A + [0, 1] \subseteq \mathbb{R}^1$ when $(A, B)$ is a complementary pair for
$N \ge 1$. -/
theorem isSpectralSet_intAddUnitCubeSet_of_isComplementaryPair {N : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    IsSpectralSet (intAddUnitCubeSet A) := by
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard := hAB.card_mul
    rw [hemp, Finset.card_empty, zero_mul] at hcard
    omega
  have hunit_spec : IsSpectrumOf (volume.restrict (MeasureTheory.unitCubeIcc 1))
      (Set.range (MeasureTheory.zLatticeVec (d := 1))) :=
    (isSpectrumOf_iff_isSpectralPair_normalized _ _).mpr (by
      have hsp := MeasureTheory.isSpectralPair_restrict_unitCube 1
      have hvol : (volume.restrict (MeasureTheory.unitCubeIcc 1)) Set.univ = 1 := by
        rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc 1]
      refine ⟨inferInstance, ?_, ?_⟩
      · intro h0
        rw [h0] at hvol
        simp at hvol
      · simpa [hvol] using hsp)
  have hunit_orth : IsExpOrthogonalSet (volume.restrict (MeasureTheory.unitCubeIcc 1))
      (Set.range (MeasureTheory.zLatticeVec (d := 1))) :=
    hunit_spec.isExpOrthogonalSet
  let D : Finset (EuclideanSpace ℝ (Fin 1)) := A.image intVec
  have hD_ne : D.Nonempty := hA_ne.image intVec
  have hpack : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      ((volume.restrict (MeasureTheory.unitCubeIcc 1)).map (· + d₁))
        (Measure.support ((volume.restrict (MeasureTheory.unitCubeIcc 1)).map (· + d₂))) = 0 := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨a₁, _, rfl⟩
    rcases hd₂ with ⟨a₂, _, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
    rw [← restrict_closedUnitInterval_eq_map a₁, ← restrict_closedUnitInterval_eq_map a₂]
    have hsub : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a₁ : ℝ) ((a₁ : ℝ) + 1)} ∩
        Measure.support (volume.restrict
          {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a₂ : ℝ) ((a₂ : ℝ) + 1)}) ⊆
        {intVec (max a₁ a₂)} := by
      intro x ⟨hx1, hx2⟩
      have hx2' : x 0 ∈ Set.Icc (a₂ : ℝ) ((a₂ : ℝ) + 1) := by
        have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) |
            x 0 ∈ Set.Icc (a₂ : ℝ) ((a₂ : ℝ) + 1)} :=
          isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
        have hmem : x ∈ closure {x : EuclideanSpace ℝ (Fin 1) |
            x 0 ∈ Set.Icc (a₂ : ℝ) ((a₂ : ℝ) + 1)} :=
          (Measure.support_restrict_subset hx2).1
        rw [hclosed.closure_eq] at hmem
        exact hmem
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff] at hx1 hx2' ⊢
      have hcase : a₁ + 1 ≤ a₂ ∨ a₂ + 1 ≤ a₁ := by omega
      rcases hcase with hle1 | hle2
      · have hle1' : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast hle1
        have hx0 : x 0 = (a₂ : ℝ) := by linarith
        have hmax : max a₁ a₂ = a₂ := max_eq_right (by omega)
        refine PiLp.ext fun i ↦ ?_
        fin_cases i
        simp [hx0, hmax, intVec_apply]
      · have hle2' : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast hle2
        have hx0 : x 0 = (a₁ : ℝ) := by linarith
        have hmax : max a₁ a₂ = a₁ := max_eq_left (by omega)
        refine PiLp.ext fun i ↦ ?_
        fin_cases i
        simp [hx0, hmax, intVec_apply]
    have hmeas1 : MeasurableSet
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a₁ : ℝ) ((a₁ : ℝ) + 1)} :=
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    rw [Measure.restrict_apply' hmeas1, Set.inter_comm]
    exact measure_mono_null hsub (measure_singleton _)
  obtain ⟨Λ_A_fin, hΛA_card, hΛA_grid, hΛA_fin_spec⟩ :=
    exists_finset_spectrum_intDiracMeasure_of_isComplementaryPair hN hAB
  have hD_card : D.card = A.card := Finset.card_image_of_injective _ intVec_injective
  have hinj : ∀ l₁ ∈ Set.range (MeasureTheory.zLatticeVec (d := 1)), ∀ t₁ ∈ Λ_A_fin,
      ∀ l₂ ∈ Set.range (MeasureTheory.zLatticeVec (d := 1)), ∀ t₂ ∈ Λ_A_fin,
      l₁ + t₁ = l₂ + t₂ → l₁ = l₂ ∧ t₁ = t₂ := by
    rintro _ ⟨f₁, rfl⟩ t₁ ht₁ _ ⟨f₂, rfl⟩ t₂ ht₂ heq
    obtain ⟨z₁, hz₁⟩ := hΛA_grid t₁ ht₁
    obtain ⟨z₂, hz₂⟩ := hΛA_grid t₂ ht₂
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [PiLp.add_apply, MeasureTheory.zLatticeVec_apply, hz₁, hz₂] at h0
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hint_eq : f₁ 0 * (N : ℤ) + z₁ = f₂ 0 * (N : ℤ) + z₂ := by
      have hreal : ((f₁ 0 * (N : ℤ) + z₁ : ℤ) : ℝ) = ((f₂ 0 * (N : ℤ) + z₂ : ℤ) : ℝ) := by
        push_cast
        have hmul := congrArg (· * (N : ℝ)) h0
        simp only [add_mul, div_mul_cancel₀ _ hNne] at hmul
        linarith
      exact Int.cast_injective hreal
    have hz_diff : z₂ - z₁ = (f₁ 0 - f₂ 0) * (N : ℤ) := by linarith
    have ht_eq : t₁ = t₂ := by
      by_contra htne
      have ht_zero : t₂ - t₁ ∈ fourierZeroSet (intDiracMeasure A) :=
        isExpOrthogonalSet_iff.mp hΛA_fin_spec.isExpOrthogonalSet t₂ ht₂
          t₁ ht₁ (Ne.symm htne)
      obtain ⟨hpart_u, _⟩ := fourierZeroSet_intDiracMeasure_complementaryPair_partition hN hAB
      have ht_on : t₂ - t₁ ∈ {ξ : EuclideanSpace ℝ (Fin 1) |
          ∃ z ∈ notMultipleSet N, ξ 0 = (z : ℝ) / (N : ℝ)} := by
        rw [← hpart_u]; exact Or.inl ht_zero
      rcases ht_on with ⟨w, hw_not_mul, hw0⟩
      rw [PiLp.sub_apply, hz₂, hz₁, ← sub_div] at hw0
      have hw_eq : w = z₂ - z₁ := by
        have hreal : (w : ℝ) = ((z₂ - z₁ : ℤ) : ℝ) := by
          push_cast
          have hmul := congrArg (· * (N : ℝ)) hw0
          simp only [div_mul_cancel₀ _ hNne] at hmul
          linarith
        exact Int.cast_injective hreal
      exact hw_not_mul ⟨f₁ 0 - f₂ 0, by rw [hw_eq, hz_diff, mul_comm]⟩
    subst ht_eq
    exact ⟨add_right_cancel heq, rfl⟩
  have horth : IsExpOrthogonalSet ((volume.restrict (MeasureTheory.unitCubeIcc 1)) ∗
      diracFinsetMeasure D)
      {γ | ∃ l ∈ Set.range (MeasureTheory.zLatticeVec (d := 1)), ∃ t ∈ Λ_A_fin, γ = l + t} := by
    rw [isExpOrthogonalSet_iff]
    rintro γ₁ ⟨l₁, ⟨f₁, rfl⟩, t₁, ht₁, rfl⟩ γ₂ ⟨l₂, ⟨f₂, rfl⟩, t₂, ht₂, rfl⟩ hne
    change (MeasureTheory.zLatticeVec f₁ + t₁) - (MeasureTheory.zLatticeVec f₂ + t₂) ∈
      fourierZeroSet ((volume.restrict (MeasureTheory.unitCubeIcc 1)) ∗ diracFinsetMeasure D)
    rw [mem_fourierZeroSet_iff, MeasureTheory.fourierMeasure_conv,
      show diracFinsetMeasure D = intDiracMeasure A from rfl,
      fourierMeasure_intDiracMeasure]
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (by rw [h])
      have hl_zero : MeasureTheory.zLatticeVec f₁ - MeasureTheory.zLatticeVec f₂ ∈
          fourierZeroSet (volume.restrict (MeasureTheory.unitCubeIcc 1)) :=
        isExpOrthogonalSet_iff.mp hunit_orth
          (MeasureTheory.zLatticeVec f₁) ⟨f₁, rfl⟩
          (MeasureTheory.zLatticeVec f₂) ⟨f₂, rfl⟩
          (fun h ↦ hf_ne (MeasureTheory.zLatticeVec_injective 1 h))
      have hdiff : MeasureTheory.zLatticeVec f₁ + t₁ - (MeasureTheory.zLatticeVec f₂ + t₁) =
          MeasureTheory.zLatticeVec f₁ - MeasureTheory.zLatticeVec f₂ := by abel
      rw [hdiff, mem_fourierZeroSet_iff.mp hl_zero, zero_mul]
    · rw [mul_eq_zero]
      right
      have ht_zero : t₂ - t₁ ∈ fourierZeroSet (intDiracMeasure A) :=
        isExpOrthogonalSet_iff.mp hΛA_fin_spec.isExpOrthogonalSet t₂ ht₂
          t₁ ht₁ (Ne.symm ht_eq)
      rw [mem_fourierZeroSet_iff, fourierMeasure_intDiracMeasure] at ht_zero
      have hperiod : ∑ a ∈ A,
          Complex.exp (-(2 * Real.pi *
            ((MeasureTheory.zLatticeVec f₁ + t₁ - (MeasureTheory.zLatticeVec f₂ + t₂)) 0 : ℂ) *
              ((a : ℝ) : ℂ)) * Complex.I) =
          ∑ a ∈ A,
            Complex.exp (-(2 * Real.pi * ((t₁ - t₂) 0 : ℂ) * ((a : ℝ) : ℂ)) * Complex.I) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-((f₁ 0 - f₂ 0) * a : ℤ), ?_⟩
        simp only [PiLp.sub_apply, PiLp.add_apply, MeasureTheory.zLatticeVec_apply]
        push_cast
        ring
      rw [hperiod]
      have hconj : ∑ a ∈ A,
          Complex.exp (-(2 * Real.pi * ((t₁ - t₂) 0 : ℂ) * ((a : ℝ) : ℂ)) * Complex.I) =
          star (∑ a ∈ A,
            Complex.exp (-(2 * Real.pi * ((t₂ - t₁) 0 : ℂ) * ((a : ℝ) : ℂ)) * Complex.I)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [PiLp.sub_apply, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I]
        push_cast
        ring
      rw [hconj, ht_zero, star_zero]
  have hconv_spec := isSpectrumOf_convFinsetDirac_add hunit_spec hD_ne hpack
    (hΛA_card.trans hD_card.symm) hinj horth
  rw [← intDiracMeasure_def, ← restrict_intAddUnitCubeSet_eq_conv_intDiracMeasure] at hconv_spec
  refine (isSpectralSet_iff_isFiniteSpectralMeasure_restrict (intAddUnitCubeSet A)).mpr
    ⟨measurableSet_intAddUnitCubeSet A, ⟨_, hconv_spec⟩⟩

/-- Equivalence version of Theorem 1.2: when $(A, B)$ is a complementary pair for $N \ge 1$,
$\mathrm{vol}|_{A+[0,1]} \times \nu$ is a finite spectral measure on $\mathbb{R}^{1+m}$ if and
only if $\nu$ is a finite spectral measure on $\mathbb{R}^m$. -/
theorem isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff
    {N m : ℕ} {A B : Finset ℤ} (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    IsFiniteSpectralMeasure (prodMeasure (volume.restrict (intAddUnitCubeSet A)) ν) ↔
      IsFiniteSpectralMeasure ν := by
  refine ⟨isFiniteSpectralMeasure_right_of_prodMeasure_restrict_intAddUnitCubeSet hN hAB ν,
    fun hν ↦ ?_⟩
  have hA_spec : IsFiniteSpectralMeasure (volume.restrict (intAddUnitCubeSet A)) :=
    ((isSpectralSet_iff_isFiniteSpectralMeasure_restrict (intAddUnitCubeSet A)).mp
      (isSpectralSet_intAddUnitCubeSet_of_isComplementaryPair hN hAB)).2
  exact hA_spec.prodMeasure hν

/-- Spectral-set version of Theorem 1.2 (`factor.tex` line 363): when $(A, B)$ is a complementary
pair for $N \ge 1$ and $\Omega \subseteq \mathbb{R}^m$ is measurable, $(A + [0, 1]) \times \Omega$
is a spectral set in $\mathbb{R}^{1+m}$ if and only if $\Omega$ is a spectral set in
$\mathbb{R}^m$. -/
theorem isSpectralSet_prodSet_intAddUnitCubeSet_iff {N m : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ_meas : MeasurableSet Ω) :
    IsSpectralSet (prodSet (intAddUnitCubeSet A) Ω) ↔ IsSpectralSet Ω := by
  have hA_meas : MeasurableSet (intAddUnitCubeSet A) := measurableSet_intAddUnitCubeSet A
  have hA_pos : 0 < volume (intAddUnitCubeSet A) :=
    (isSpectralSet_intAddUnitCubeSet_of_isComplementaryPair hN hAB).volume_pos
  have hprod_meas : MeasurableSet (prodSet (intAddUnitCubeSet A) Ω) :=
    measurableSet_prodSet hA_meas hΩ_meas
  rw [isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    ← prodMeasure_restrict_volume]
  refine ⟨fun ⟨_, hspec⟩ ↦ ?_, fun ⟨_, hspec⟩ ↦ ?_⟩
  · have hprod_ne : prodMeasure (volume.restrict (intAddUnitCubeSet A)) (volume.restrict Ω) ≠ 0 :=
      hspec.ne_zero
    have hΩ_fin : volume Ω < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hprod_top :
          (prodMeasure (volume.restrict (intAddUnitCubeSet A)) (volume.restrict Ω))
            Set.univ = ⊤ := by
        rw [prodMeasure_apply_univ, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ, htop, ENNReal.mul_top hA_pos.ne']
      exact hspec.isFiniteMeasure.measure_univ_lt_top.ne hprod_top
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
    exact ⟨hΩ_meas,
      (@isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff N m A B hN hAB
        (volume.restrict Ω) this).mp hspec⟩
  · have hprod_spec :=
      (@isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff N m A B hN hAB
        (volume.restrict Ω) hspec.isFiniteMeasure).mpr hspec
    exact ⟨hprod_meas, hprod_spec⟩

/-- **Concrete example (`factor.tex` lines 363 and 741).** The pair $A = \{0, 2\}$ and
$B = \{0, 1\}$ forms a complementary pair for $N = 4$. -/
theorem isComplementaryPair_zero_two_zero_one :
    IsComplementaryPair 4 ({0, 2} : Finset ℤ) ({0, 1} : Finset ℤ) := by
  rw [isComplementaryPair_iff]
  constructor
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  · intro x hx0 hx4
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · refine ⟨(⟨0, by simp⟩, ⟨0, by simp⟩), rfl, ?_⟩
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · refine ⟨(⟨0, by simp⟩, ⟨1, by simp⟩), rfl, ?_⟩
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · refine ⟨(⟨2, by simp⟩, ⟨0, by simp⟩), rfl, ?_⟩
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · refine ⟨(⟨2, by simp⟩, ⟨1, by simp⟩), rfl, ?_⟩
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- **Two-interval product spectrality (`factor.tex` line 363).** For any finite Borel measure
$\nu$ on $\mathbb{R}^m$, $\mathrm{vol}|_{[0,1] \cup [2,3]} \times \nu$ is a finite spectral measure
on $\mathbb{R}^{1+m}$ if and only if $\nu$ is a finite spectral measure on $\mathbb{R}^m$. -/
theorem isFiniteSpectralMeasure_prodMeasure_twoIntervals_iff {m : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    IsFiniteSpectralMeasure
        (prodMeasure (volume.restrict (intAddUnitCubeSet ({0, 2} : Finset ℤ))) ν) ↔
      IsFiniteSpectralMeasure ν :=
  isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff (by norm_num)
    isComplementaryPair_zero_two_zero_one ν

/-- **Two-interval product spectral-set theorem (`factor.tex` line 363).** For any measurable
set $\Omega \subseteq \mathbb{R}^m$, $([0, 1] \cup [2, 3]) \times \Omega$ is a spectral set in
$\mathbb{R}^{1+m}$ if and only if $\Omega$ is a spectral set in $\mathbb{R}^m$. -/
theorem isSpectralSet_prodSet_twoIntervals_iff {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ_meas : MeasurableSet Ω) :
    IsSpectralSet (prodSet (intAddUnitCubeSet ({0, 2} : Finset ℤ)) Ω) ↔ IsSpectralSet Ω :=
  isSpectralSet_prodSet_intAddUnitCubeSet_iff (by norm_num)
    isComplementaryPair_zero_two_zero_one hΩ_meas

end ComplementaryIntervalTheorem

end Papers.arxiv_2607_01500
