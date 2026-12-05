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
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Block Decomposition and Spectrality of Product Measures

Formalizes Subsection 2.3 and Theorem 1.3 of Ting Zhou, *Spectrality of convolution and product
measures: a block decomposition approach* (`arXiv:2610.33987`), establishing the block-partition
spectral characterization for product measures, the subgroup-factor theorem, and the unit-cube
product corollary.

## Main declarations

* `Papers.arxiv_2610_33987.prodEuclideanEquiv`: canonical continuous linear equivalence
  $\mathbb{R}^{d_1} \times \mathbb{R}^{d_2} \simeq_L \mathbb{R}^{d_1 + d_2}$ compatible with
  inner products, exponential characters, Fourier transforms, and spectral pairs.
* `Papers.arxiv_2610_33987.sectionSet`: vertical slice $B_\lambda = \{\eta : (\lambda,\eta) \in
  \Lambda\}$ of a frequency set $\Lambda \subset \mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$.
* `Papers.arxiv_2610_33987.thm2_9`: block-partition spectral characterization for product
  measures $\mu \times \nu$ and block-invariance of section Parseval sums.
* `Papers.arxiv_2610_33987.thm2_10`, `Papers.arxiv_2610_33987.thm1_3`: spectrality of
  $\mu \times \nu$ and full coset structure of spectra when $\mathcal{Z}(\widehat{\mu}) \cup \{0\}
  = T$ is an additive subgroup.
* `Papers.arxiv_2610_33987.cor2_11`: spectrality equivalence between $L_{[0,1]^d} \times \nu$
  and $\nu$.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Theorem 1.3: `thm1_3`.
  * Theorem 2.9: `thm2_9`.
  * Theorem 2.10: `thm2_10`.
  * Corollary 2.11: `cor2_11`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

namespace Papers.arxiv_2610_33987

/-! ### Canonical Euclidean product bridge -/

section EuclideanProduct

private def prodEuclideanLinearEquiv (d₁ d₂ : ℕ) :
    (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) where
  toFun p := WithLp.toLp 2 fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => p.1 i
    | Sum.inr j => p.2 j
  invFun x :=
    (WithLp.toLp 2 fun i ↦ x (finSumFinEquiv (Sum.inl i)),
     WithLp.toLp 2 fun j ↦ x (finSumFinEquiv (Sum.inr j)))
  left_inv p := by ext i <;> simp
  right_inv x := by
    ext k
    dsimp only
    rcases hk : finSumFinEquiv.symm k with i | j
    · have : finSumFinEquiv (Sum.inl i) = k := by rw [← hk, finSumFinEquiv.apply_symm_apply]
      simpa [finSumFinEquiv_apply_left] using congrArg x this
    · have : finSumFinEquiv (Sum.inr j) = k := by rw [← hk, finSumFinEquiv.apply_symm_apply]
      simpa [finSumFinEquiv_apply_right] using congrArg x this
  map_add' p q := by
    ext k
    simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add]
    rcases finSumFinEquiv.symm k with i | j <;> simp
  map_smul' r p := by
    ext k
    simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    rcases finSumFinEquiv.symm k with i | j <;> simp

/-- Canonical continuous linear equivalence
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ≃L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂))`
defined via `finSumFinEquiv`. -/
def prodEuclideanEquiv (d₁ d₂ : ℕ) :
    (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  (prodEuclideanLinearEquiv d₁ d₂).toContinuousLinearEquiv

@[simp] lemma prodEuclideanEquiv_apply_castAdd (d₁ d₂ : ℕ)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    prodEuclideanEquiv d₁ d₂ p (Fin.castAdd d₂ i) = p.1 i := by
  simp [prodEuclideanEquiv, prodEuclideanLinearEquiv, ← finSumFinEquiv_apply_left]

@[simp] lemma prodEuclideanEquiv_apply_natAdd (d₁ d₂ : ℕ)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    prodEuclideanEquiv d₁ d₂ p (Fin.natAdd d₁ j) = p.2 j := by
  simp [prodEuclideanEquiv, prodEuclideanLinearEquiv, ← finSumFinEquiv_apply_right]

@[simp] lemma prodEuclideanEquiv_symm_apply (d₁ d₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (prodEuclideanEquiv d₁ d₂).symm x =
      (WithLp.toLp 2 fun i ↦ x (Fin.castAdd d₂ i),
       WithLp.toLp 2 fun j ↦ x (Fin.natAdd d₁ j)) := by
  ext i <;> simp [prodEuclideanEquiv, prodEuclideanLinearEquiv]

@[simp] lemma inner_prodEuclideanEquiv (d₁ d₂ : ℕ)
    (x₁ y₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    ⟪prodEuclideanEquiv d₁ d₂ (x₁, x₂), prodEuclideanEquiv d₁ d₂ (y₁, y₂)⟫_ℝ =
      ⟪x₁, y₁⟫_ℝ + ⟪x₂, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

@[simp] lemma expChar_prodEuclideanEquiv (d₁ d₂ : ℕ)
    (ξ x : EuclideanSpace ℝ (Fin d₁)) (ζ y : EuclideanSpace ℝ (Fin d₂)) :
    expChar (prodEuclideanEquiv d₁ d₂ (ξ, ζ)) (prodEuclideanEquiv d₁ d₂ (x, y)) =
      expChar ξ x * expChar ζ y := by
  rw [expChar_def, expChar_def, expChar_def, inner_prodEuclideanEquiv,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem fourierMeasure_map_prodEuclideanEquiv_prod {d₁ d₂ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ξ : EuclideanSpace ℝ (Fin d₁)) (ζ : EuclideanSpace ℝ (Fin d₂)) :
    fourierMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
        (prodEuclideanEquiv d₁ d₂ (ξ, ζ)) =
      fourierMeasure μ ξ * fourierMeasure ν ζ := by
  rw [fourierMeasure_def,
    integral_map (prodEuclideanEquiv d₁ d₂).continuous.measurable.aemeasurable
      (measurable_expChar _).aestronglyMeasurable]
  simp_rw [fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
    expChar_prodEuclideanEquiv d₁ d₂ ξ z.1 ζ z.2]
  rw [integral_prod_mul, fourierMeasure_def, fourierMeasure_def]

private lemma real_tsum_eq_one_of_ennreal {ι : Type*} {f : ι → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (henn : (∑' i : ι, ENNReal.ofReal (f i)) = 1) :
    Summable f ∧ ∑' i : ι, f i = 1 := by
  have hsumm : Summable f :=
    summable_of_sum_le (c := 1) hf_nn fun u ↦ ENNReal.ofReal_le_one.mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hf_nn i), ← henn]
      exact sum_le_tsum u
  have htr := congrArg ENNReal.toReal
    (henn ▸ ENNReal.ofReal_tsum_of_nonneg hf_nn hsumm)
  rw [ENNReal.toReal_ofReal (tsum_nonneg hf_nn), ENNReal.toReal_one] at htr
  exact ⟨hsumm, htr⟩

theorem isSpectralPair_prod_of_isSpectralPair {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₁))} {ν : Measure (EuclideanSpace ℝ (Fin d₂))}
    {Λ₁ : Set (EuclideanSpace ℝ (Fin d₁))} {Λ₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₁ : IsSpectralPair μ Λ₁) (h₂ : IsSpectralPair ν Λ₂) :
    IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
      (prodEuclideanEquiv d₁ d₂ '' (Λ₁ ×ˢ Λ₂)) := by
  have := IsSpectralPair.isProbabilityMeasure h₁
  have := IsSpectralPair.isProbabilityMeasure h₂
  have : IsProbabilityMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂)) :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv d₁ d₂).continuous.measurable.aemeasurable).mpr inferInstance
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ_tot
  obtain ⟨⟨ξ, ζ⟩, rfl⟩ := (prodEuclideanEquiv d₁ d₂).surjective ξ_tot
  rw [spectralSum_def]
  let e := ((Equiv.Set.prod Λ₁ Λ₂).symm).trans
    (Equiv.Set.image (prodEuclideanEquiv d₁ d₂) (Λ₁ ×ˢ Λ₂) (prodEuclideanEquiv d₁ d₂).injective)
  rw [← e.tsum_eq]
  have hterm : ∀ p : Λ₁ × Λ₂,
      ‖fourierMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
          (prodEuclideanEquiv d₁ d₂ (ξ, ζ) + (e p).1)‖ ^ 2 =
        ‖fourierMeasure μ (ξ + p.1.1)‖ ^ 2 * ‖fourierMeasure ν (ζ + p.2.1)‖ ^ 2 := fun p ↦ by
    have hadd : prodEuclideanEquiv d₁ d₂ (ξ, ζ) + (e p).1 =
        prodEuclideanEquiv d₁ d₂ (ξ + p.1.1, ζ + p.2.1) := by
      change prodEuclideanEquiv d₁ d₂ (ξ, ζ) + prodEuclideanEquiv d₁ d₂ (p.1.1, p.2.1) = _
      rw [← map_add]; rfl
    rw [hadd, fourierMeasure_map_prodEuclideanEquiv_prod, norm_mul, mul_pow]
  simp_rw [hterm]
  have hs₁ := ((lem2_2_i μ Λ₁).mp (IsSpectralPair.isOrthogonalSet h₁) ξ).1
  have hs₂ := ((lem2_2_i ν Λ₂).mp (IsSpectralPair.isOrthogonalSet h₂) ζ).1
  refine (real_tsum_eq_one_of_ennreal (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_).2
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs₁,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs₂,
    ← spectralSum_def, ← spectralSum_def,
    (lem2_2_ii μ Λ₁).mp h₁ ξ, (lem2_2_ii ν Λ₂).mp h₂ ζ, ENNReal.ofReal_one, one_mul]

end EuclideanProduct

/-! ### Theorem 2.9: Block-partition characterization for product measures -/

section Theorem29

/-- Vertical slice $B_\lambda = \{\eta \in \mathbb{R}^{d_2} : (\lambda, \eta) \in \Lambda\}$ of a
frequency set $\Lambda \subset \mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$. -/
@[expose] def sectionSet {d₁ d₂ : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (l : EuclideanSpace ℝ (Fin d₁)) : Set (EuclideanSpace ℝ (Fin d₂)) :=
  {η | (l, η) ∈ Λ}

lemma sectionSet_def {d₁ d₂ : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (l : EuclideanSpace ℝ (Fin d₁)) :
    sectionSet Λ l = {η | (l, η) ∈ Λ} := rfl

@[simp, grind =] lemma mem_sectionSet_iff {d₁ d₂ : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))}
    {l : EuclideanSpace ℝ (Fin d₁)} {η : EuclideanSpace ℝ (Fin d₂)} :
    η ∈ sectionSet Λ l ↔ (l, η) ∈ Λ := Iff.rfl

private noncomputable def sigmaUnionEquiv {α ι : Type*} (B : ι → Set α)
    (hB : Pairwise (Function.onFun Disjoint B)) : (i : ι) × B i ≃ (⋃ i : ι, B i) :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩)
    ⟨by
      rintro ⟨i₁, x₁, hx₁⟩ ⟨i₂, x₂, hx₂⟩ h
      have hx : x₁ = x₂ := congrArg Subtype.val h
      subst hx
      have hi : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hB hne) hx₁ hx₂
      subst hi; rfl,
     by
      rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩⟩

private noncomputable def fiberBlockEquiv {d₁ d₂ : ℕ} {ι : Type*}
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (A : ι → Set (EuclideanSpace ℝ (Fin d₁)))
    (hpart : Prod.fst '' Λ = ⋃ i : ι, A i)
    (hA_disj : Pairwise (Function.onFun Disjoint A)) :
    (i : ι) × (l : A i) × sectionSet Λ l.1 ≃ Λ :=
  Equiv.ofBijective (fun t ↦ ⟨(t.2.1.1, t.2.2.1), t.2.2.2⟩)
    ⟨by
      rintro ⟨i₁, ⟨l₁, hl₁⟩, ⟨η₁, hη₁⟩⟩ ⟨i₂, ⟨l₂, hl₂⟩, ⟨η₂, hη₂⟩⟩ h
      obtain ⟨hl, hη⟩ := Prod.mk.inj (congrArg Subtype.val h)
      subst hl hη
      have hi : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) hl₁ hl₂
      subst hi; rfl,
     by
      rintro ⟨⟨l, η⟩, hmem⟩
      have hp : l ∈ ⋃ i : ι, A i := hpart ▸ ⟨(l, η), hmem, rfl⟩
      obtain ⟨i, hl⟩ := Set.mem_iUnion.mp hp
      exact ⟨⟨i, ⟨l, hl⟩, ⟨η, hmem⟩⟩, rfl⟩⟩

private lemma spectralSum_iUnion_of_pairwise_disjoint {d : ℕ} {ι : Type*}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (B : ι → Set (EuclideanSpace ℝ (Fin d))) (hB_disj : Pairwise (Function.onFun Disjoint B))
    (horth : IsOrthogonalSet ν (⋃ i : ι, B i)) (ζ : EuclideanSpace ℝ (Fin d)) :
    Summable (fun i : ι ↦ spectralSum ν (B i) ζ) ∧
      spectralSum ν (⋃ i : ι, B i) ζ = ∑' i : ι, spectralSum ν (B i) ζ := by
  have hB_summ : ∀ i : ι, Summable (fun η : B i ↦ ‖fourierMeasure ν (ζ + η.1)‖ ^ 2) := fun i ↦
    ((lem2_2_i ν (B i)).mp (IsOrthogonalSet.mono horth (Set.subset_iUnion B i)) ζ).1
  obtain ⟨hU_summ, hU_le⟩ := (lem2_2_i ν (⋃ i : ι, B i)).mp horth ζ
  have henn : ENNReal.ofReal (spectralSum ν (⋃ i : ι, B i) ζ) =
      ∑' i : ι, ENNReal.ofReal (spectralSum ν (B i) ζ) := by
    rw [spectralSum_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hU_summ,
      ← (sigmaUnionEquiv B hB_disj).tsum_eq, tsum_sigma']
    refine tsum_congr fun i ↦ ?_
    rw [spectralSum_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hB_summ i)]
    rfl
  have houter_summ : Summable (fun i : ι ↦ spectralSum ν (B i) ζ) :=
    summable_of_sum_le (c := 1) (fun i ↦ spectralSum_nonneg ν (B i) ζ) fun u ↦
      ENNReal.ofReal_le_one.mp <| by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ spectralSum_nonneg ν (B i) ζ)]
        exact (sum_le_tsum u).trans (henn ▸ ENNReal.ofReal_le_one.mpr hU_le)
  have htr := congrArg ENNReal.toReal
    (henn.trans
      (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ spectralSum_nonneg ν (B i) ζ) houter_summ).symm)
  rw [ENNReal.toReal_ofReal (spectralSum_nonneg ν _ ζ),
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ spectralSum_nonneg ν (B i) ζ)] at htr
  exact ⟨houter_summ, htr⟩

private lemma sectionSet_orthogonal_of_choice {d₁ d₂ : ℕ} {ι : Type*}
    (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (A : ι → Set (EuclideanSpace ℝ (Fin d₁))) (hA_ne : ∀ i : ι, (A i).Nonempty)
    (hB_orth : ∀ f : ∀ i : ι, A i, IsOrthogonalSet ν (⋃ i : ι, sectionSet Λ (f i).1))
    (i : ι) {l : EuclideanSpace ℝ (Fin d₁)} (hl : l ∈ A i) :
    IsOrthogonalSet ν (sectionSet Λ l) := by
  classical
  let f₀ : ∀ j : ι, A j := fun j ↦ ⟨(hA_ne j).choose, (hA_ne j).choose_spec⟩
  let f : ∀ j : ι, A j := Function.update f₀ i ⟨l, hl⟩
  have hfi : (f i).1 = l := by simp [f]
  rw [← hfi]
  exact IsOrthogonalSet.mono (hB_orth f) (Set.subset_iUnion (fun j : ι ↦ sectionSet Λ (f j).1) i)

private lemma ennreal_tsum_prod_spectralSum {d₁ d₂ : ℕ} {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (A : ι → Set (EuclideanSpace ℝ (Fin d₁)))
    (hpart : Prod.fst '' Λ = ⋃ i : ι, A i)
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hsec_orth : ∀ i : ι, ∀ l ∈ A i, IsOrthogonalSet ν (sectionSet Λ l))
    (ξ : EuclideanSpace ℝ (Fin d₁)) (ζ : EuclideanSpace ℝ (Fin d₂)) :
    (∑' y : (prodEuclideanEquiv d₁ d₂ '' Λ),
        ENNReal.ofReal (‖fourierMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
          (prodEuclideanEquiv d₁ d₂ (ξ, ζ) + y.1)‖ ^ 2)) =
      ∑' i : ι, ∑' l : A i,
        ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2 *
          spectralSum ν (sectionSet Λ l.1) ζ) := by
  let e := (fiberBlockEquiv Λ A hpart hA_disj).trans
    (Equiv.Set.image (prodEuclideanEquiv d₁ d₂) Λ (prodEuclideanEquiv d₁ d₂).injective)
  rw [← e.tsum_eq, tsum_sigma']
  refine tsum_congr fun i ↦ ?_
  rw [tsum_sigma']
  refine tsum_congr fun l ↦ ?_
  have hsec_summ := ((lem2_2_i ν (sectionSet Λ l.1)).mp (hsec_orth i l.1 l.2) ζ).1
  have hterm : ∀ η : sectionSet Λ l.1,
      ENNReal.ofReal (‖fourierMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
          (prodEuclideanEquiv d₁ d₂ (ξ, ζ) + (e ⟨i, l, η⟩).1)‖ ^ 2) =
        ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2) *
          ENNReal.ofReal (‖fourierMeasure ν (ζ + η.1)‖ ^ 2) := fun η ↦ by
    have hadd : prodEuclideanEquiv d₁ d₂ (ξ, ζ) + (e ⟨i, l, η⟩).1 =
        prodEuclideanEquiv d₁ d₂ (ξ + l.1, ζ + η.1) := by
      change prodEuclideanEquiv d₁ d₂ (ξ, ζ) + prodEuclideanEquiv d₁ d₂ (l.1, η.1) = _
      rw [← map_add]; rfl
    rw [hadd, fourierMeasure_map_prodEuclideanEquiv_prod, norm_mul, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsec_summ,
    ← spectralSum_def, ENNReal.ofReal_mul (sq_nonneg _)]

private lemma sup_sectionSum_summable_le_one {d₁ d₂ : ℕ} {ι : Type*}
    (ν : Measure (EuclideanSpace ℝ (Fin d₂))) [IsProbabilityMeasure ν]
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (A : ι → Set (EuclideanSpace ℝ (Fin d₁)))
    (hA_ne : ∀ i : ι, (A i).Nonempty)
    (hB_disj : ∀ f : ∀ i : ι, A i,
      Pairwise (Function.onFun Disjoint fun i : ι ↦ sectionSet Λ (f i).1))
    (hB_orth : ∀ f : ∀ i : ι, A i, IsOrthogonalSet ν (⋃ i : ι, sectionSet Λ (f i).1))
    (ζ : EuclideanSpace ℝ (Fin d₂)) :
    let M : ι → ℝ := fun i ↦ ⨆ l : A i, spectralSum ν (sectionSet Λ l.1) ζ
    (∀ i : ι, BddAbove (Set.range fun l : A i ↦ spectralSum ν (sectionSet Λ l.1) ζ)) ∧
    Summable M ∧ ∑' i : ι, M i ≤ 1 := by
  intro M
  have hsec_orth : ∀ i : ι, ∀ l ∈ A i, IsOrthogonalSet ν (sectionSet Λ l) :=
    sectionSet_orthogonal_of_choice ν Λ A hA_ne hB_orth
  have hbdd : ∀ i : ι, BddAbove (Set.range fun l : A i ↦ spectralSum ν (sectionSet Λ l.1) ζ) :=
    fun i ↦ ⟨1, by rintro _ ⟨l, rfl⟩; exact ((lem2_2_i ν _).mp (hsec_orth i l.1 l.2) ζ).2⟩
  have hM_nonneg : ∀ i : ι, 0 ≤ M i := fun i ↦ by
    obtain ⟨l₀, hl₀⟩ := hA_ne i
    exact (spectralSum_nonneg ν _ ζ).trans (le_ciSup (hbdd i) ⟨l₀, hl₀⟩)
  have hfin_le : ∀ F : Finset ι, ∑ i ∈ F, M i ≤ 1 := by
    intro F
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcard_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
    let δ : ℝ := ε / ((F.card : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hε hcard_pos
    have hex : ∀ i : ι, ∃ l : A i, M i - δ < spectralSum ν (sectionSet Λ l.1) ζ := fun i ↦ by
      have : Nonempty (A i) := ⟨⟨(hA_ne i).choose, (hA_ne i).choose_spec⟩⟩
      exact (lt_ciSup_iff (hbdd i)).mp (sub_lt_self (M i) hδ_pos)
    let f : ∀ i : ι, A i := fun i ↦ (hex i).choose
    obtain ⟨hsumm_f, heq_f⟩ := spectralSum_iUnion_of_pairwise_disjoint ν
      (fun i : ι ↦ sectionSet Λ (f i).1) (hB_disj f) (hB_orth f) ζ
    have hsum_f_le : ∑ i ∈ F, spectralSum ν (sectionSet Λ (f i).1) ζ ≤ 1 :=
      (hsumm_f.sum_le_tsum F (fun i _ ↦ spectralSum_nonneg ν _ ζ)).trans
        (heq_f.symm.trans_le ((lem2_2_i ν _).mp (hB_orth f) ζ).2)
    have hcard_lt : (F.card : ℝ) * δ ≤ ε := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ hcard_pos]; nlinarith
    calc ∑ i ∈ F, M i
        ≤ ∑ i ∈ F, (spectralSum ν (sectionSet Λ (f i).1) ζ + δ) :=
          Finset.sum_le_sum fun i _ ↦ le_of_lt (sub_lt_iff_lt_add.mp (hex i).choose_spec)
      _ = (∑ i ∈ F, spectralSum ν (sectionSet Λ (f i).1) ζ) + (F.card : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + ε := add_le_add hsum_f_le hcard_lt
  have hM_summ : Summable M := summable_of_sum_le (c := 1) hM_nonneg hfin_le
  exact ⟨hbdd, hM_summ, hM_summ.tsum_le_of_sum_le hfin_le⟩

/-- **Theorem 2.9**: Block-partition spectral characterization for product
measures $\mu \times \nu$ and constancy of vertical section Parseval sums within each block. -/
theorem thm2_9 {d₁ d₂ : ℕ} {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (_hΛ_ne : Λ.Nonempty) (_hΛ_count : Λ.Countable)
    (A : ι → Set (EuclideanSpace ℝ (Fin d₁)))
    (hpart : Prod.fst '' Λ = ⋃ i : ι, A i)
    (hA_ne : ∀ i : ι, (A i).Nonempty)
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_orth : ∀ i : ι, IsOrthogonalSet μ (A i))
    (hB_disj : ∀ f : ∀ i : ι, A i,
      Pairwise (Function.onFun Disjoint fun i : ι ↦ sectionSet Λ (f i).1))
    (hB_orth : ∀ f : ∀ i : ι, A i, IsOrthogonalSet ν (⋃ i : ι, sectionSet Λ (f i).1)) :
    (IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
        (prodEuclideanEquiv d₁ d₂ '' Λ) ↔
      (∀ i : ι, IsSpectralPair μ (A i)) ∧
      (∀ f : ∀ i : ι, A i, IsSpectralPair ν (⋃ i : ι, sectionSet Λ (f i).1))) ∧
    (IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
        (prodEuclideanEquiv d₁ d₂ '' Λ) →
      ∀ i : ι, ∀ l₁ ∈ A i, ∀ l₂ ∈ A i, ∀ ζ : EuclideanSpace ℝ (Fin d₂),
        spectralSum ν (sectionSet Λ l₁) ζ = spectralSum ν (sectionSet Λ l₂) ζ) := by
  let P := (μ.prod ν).map (prodEuclideanEquiv d₁ d₂)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv d₁ d₂).continuous.measurable.aemeasurable).mpr inferInstance
  have hsec_orth : ∀ i : ι, ∀ l ∈ A i, IsOrthogonalSet ν (sectionSet Λ l) :=
    sectionSet_orthogonal_of_choice ν Λ A hA_ne hB_orth
  have hnecessity : IsSpectralPair P (prodEuclideanEquiv d₁ d₂ '' Λ) →
      ((∀ i : ι, IsSpectralPair μ (A i)) ∧
        (∀ f : ∀ i : ι, A i, IsSpectralPair ν (⋃ i : ι, sectionSet Λ (f i).1))) ∧
      (∀ i : ι, ∀ l₁ ∈ A i, ∀ l₂ ∈ A i, ∀ ζ : EuclideanSpace ℝ (Fin d₂),
        spectralSum ν (sectionSet Λ l₁) ζ = spectralSum ν (sectionSet Λ l₂) ζ) := by
    intro hP_spec
    have hkey : ∀ ξ : EuclideanSpace ℝ (Fin d₁), ∀ ζ : EuclideanSpace ℝ (Fin d₂),
        let M : ι → ℝ := fun i ↦ ⨆ l : A i, spectralSum ν (sectionSet Λ l.1) ζ
        (∑' i : ι, M i = 1) ∧
        (∀ i : ι, ∀ l ∈ A i,
          ‖fourierMeasure μ (ξ + l)‖ ^ 2 * (M i - spectralSum ν (sectionSet Λ l) ζ) = 0) ∧
        (∀ i : ι, M i * (1 - spectralSum μ (A i) ξ) = 0) := by
      intro ξ ζ M
      obtain ⟨hbdd, hM_summ, hM_le⟩ :=
        sup_sectionSum_summable_le_one ν Λ A hA_ne hB_disj hB_orth ζ
      have hP_summ := ((lem2_2_i P _).mp (IsSpectralPair.isOrthogonalSet hP_spec)
        (prodEuclideanEquiv d₁ d₂ (ξ, ζ))).1
      have henn_one : (∑' i : ι, ∑' l : A i,
          ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2 *
            spectralSum ν (sectionSet Λ l.1) ζ)) = 1 := by
        rw [← ennreal_tsum_prod_spectralSum μ ν Λ A hpart hA_disj hsec_orth ξ ζ,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hP_summ,
          ← spectralSum_def, (lem2_2_ii P _).mp hP_spec _, ENNReal.ofReal_one]
      have hinner_summ : ∀ i : ι, Summable (fun l : A i ↦
          ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 * spectralSum ν (sectionSet Λ l.1) ζ) := fun i ↦
        (((lem2_2_i μ (A i)).mp (hA_orth i) ξ).1.mul_right 1).of_nonneg_of_le
          (fun l ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg ν _ ζ))
          (fun l ↦ mul_le_mul_of_nonneg_left
            (((lem2_2_i ν (sectionSet Λ l.1)).mp (hsec_orth i l.1 l.2) ζ).2) (sq_nonneg _))
      have henn_one' : (∑' i : ι, ENNReal.ofReal (∑' l : A i,
          ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 * spectralSum ν (sectionSet Λ l.1) ζ)) = 1 := by
        rw [← henn_one]
        exact tsum_congr fun i ↦ ENNReal.ofReal_tsum_of_nonneg
          (fun l ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg ν _ ζ)) (hinner_summ i)
      have hab_sum := (real_tsum_eq_one_of_ennreal
        (fun i ↦ tsum_nonneg fun l ↦ mul_nonneg (sq_nonneg _) (spectralSum_nonneg ν _ ζ))
        henn_one').2
      obtain ⟨hM_one, hab_diff, hMs, _, _⟩ := lem2_3 A hA_ne
        (fun l ↦ ‖fourierMeasure μ (ξ + l)‖ ^ 2)
        (fun l ↦ spectralSum ν (sectionSet Λ l) ζ)
        (fun _ ↦ sq_nonneg _) (fun _ ↦ spectralSum_nonneg ν _ ζ)
        hbdd (fun i ↦ ((lem2_2_i μ (A i)).mp (hA_orth i) ξ).1)
        M (fun _ ↦ rfl) hM_summ
        (fun i ↦ ((lem2_2_i μ (A i)).mp (hA_orth i) ξ).2)
        hM_le hab_sum
      exact ⟨hM_one, hab_diff, hMs⟩
    have hsec_eq_M : ∀ i : ι, ∀ l ∈ A i, ∀ ζ : EuclideanSpace ℝ (Fin d₂),
        spectralSum ν (sectionSet Λ l) ζ =
          ⨆ l' : A i, spectralSum ν (sectionSet Λ l'.1) ζ := by
      intro i l hl ζ
      have h0 := (hkey (-l) ζ).2.1 i l hl
      rw [neg_add_cancel, fourierMeasure_zero_eq_one, norm_one, one_pow, one_mul,
        sub_eq_zero] at h0
      exact h0.symm
    refine ⟨⟨fun i ↦ ?_, fun f ↦ ?_⟩, fun i l₁ hl₁ l₂ hl₂ ζ ↦
      (hsec_eq_M i l₁ hl₁ ζ).trans (hsec_eq_M i l₂ hl₂ ζ).symm⟩
    · rw [isSpectralPair_iff_spectralSum_eq_one]
      intro ξ
      obtain ⟨l₀, hl₀⟩ := hA_ne i
      obtain ⟨⟨l₀', η₀⟩, hmem₀, rfl⟩ := hpart ▸ Set.mem_iUnion.mpr ⟨i, hl₀⟩
      have hM_ge : 1 ≤ ⨆ l' : A i, spectralSum ν (sectionSet Λ l'.1) (-η₀) := by
        rw [← hsec_eq_M i l₀' hl₀ (-η₀), spectralSum_def]
        have hs := ((lem2_2_i ν (sectionSet Λ l₀')).mp (hsec_orth i l₀' hl₀) (-η₀)).1
        simpa using hs.le_tsum (⟨η₀, hmem₀⟩ : sectionSet Λ l₀') (fun _ _ ↦ sq_nonneg _)
      rcases mul_eq_zero.mp ((hkey ξ (-η₀)).2.2 i) with hM0 | hQ0
      · linarith
      · exact (sub_eq_zero.mp hQ0).symm
    · rw [isSpectralPair_iff_spectralSum_eq_one]
      intro ζ
      rw [(spectralSum_iUnion_of_pairwise_disjoint ν
        (fun i : ι ↦ sectionSet Λ (f i).1) (hB_disj f) (hB_orth f) ζ).2]
      have hcongr : (fun i : ι ↦ spectralSum ν (sectionSet Λ (f i).1) ζ) =
          fun i : ι ↦ ⨆ l' : A i, spectralSum ν (sectionSet Λ l'.1) ζ :=
        funext fun i ↦ hsec_eq_M i (f i).1 (f i).2 ζ
      rw [hcongr]
      exact (hkey 0 ζ).1
  refine ⟨⟨fun h ↦ (hnecessity h).1, ?_⟩, fun h ↦ (hnecessity h).2⟩
  rintro ⟨hμ_spec, hν_spec⟩
  classical
  let f₀ : ∀ i : ι, A i := fun i ↦ ⟨(hA_ne i).choose, (hA_ne i).choose_spec⟩
  have hsec_eq_f₀ : ∀ i : ι, ∀ l ∈ A i, ∀ ζ : EuclideanSpace ℝ (Fin d₂),
      spectralSum ν (sectionSet Λ l) ζ = spectralSum ν (sectionSet Λ (f₀ i).1) ζ := by
    intro i l hl ζ
    let f₁ : ∀ j : ι, A j := Function.update f₀ i ⟨l, hl⟩
    obtain ⟨hs₀, heq₀⟩ := spectralSum_iUnion_of_pairwise_disjoint ν
      (fun j : ι ↦ sectionSet Λ (f₀ j).1) (hB_disj f₀) (hB_orth f₀) ζ
    obtain ⟨hs₁, heq₁⟩ := spectralSum_iUnion_of_pairwise_disjoint ν
      (fun j : ι ↦ sectionSet Λ (f₁ j).1) (hB_disj f₁) (hB_orth f₁) ζ
    have hsum₀ := heq₀.symm.trans ((lem2_2_ii ν _).mp (hν_spec f₀) ζ)
    have hsum₁ := heq₁.symm.trans ((lem2_2_ii ν _).mp (hν_spec f₁) ζ)
    have hsplit₀ := hs₀.tsum_eq_add_tsum_ite i
    have hsplit₁ := hs₁.tsum_eq_add_tsum_ite i
    have htail : (∑' j : ι, if j = i then 0 else spectralSum ν (sectionSet Λ (f₁ j).1) ζ) =
        ∑' j : ι, if j = i then 0 else spectralSum ν (sectionSet Λ (f₀ j).1) ζ := by
      refine tsum_congr fun j ↦ ?_
      by_cases hji : j = i <;> simp [hji, f₁]
    have hfi : spectralSum ν (sectionSet Λ (f₁ i).1) ζ = spectralSum ν (sectionSet Λ l) ζ := by
      simp [f₁]
    linarith
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ_tot
  obtain ⟨⟨ξ, ζ⟩, rfl⟩ := (prodEuclideanEquiv d₁ d₂).surjective ξ_tot
  obtain ⟨hs_f₀, heq_f₀⟩ := spectralSum_iUnion_of_pairwise_disjoint ν
    (fun i : ι ↦ sectionSet Λ (f₀ i).1) (hB_disj f₀) (hB_orth f₀) ζ
  rw [spectralSum_def]
  refine (real_tsum_eq_one_of_ennreal (fun _ ↦ sq_nonneg _) ?_).2
  rw [ennreal_tsum_prod_spectralSum μ ν Λ A hpart hA_disj hsec_orth ξ ζ]
  have hterm_congr : ∀ i : ι, (∑' l : A i,
      ENNReal.ofReal (‖fourierMeasure μ (ξ + l.1)‖ ^ 2 *
        spectralSum ν (sectionSet Λ l.1) ζ)) =
      ENNReal.ofReal (spectralSum ν (sectionSet Λ (f₀ i).1) ζ) := fun i ↦ by
    have hsμ := ((lem2_2_i μ (A i)).mp (hA_orth i) ξ).1
    simp_rw [fun l : A i ↦ hsec_eq_f₀ i l.1 l.2 ζ, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsμ,
      ← spectralSum_def, (lem2_2_ii μ (A i)).mp (hμ_spec i) ξ, ENNReal.ofReal_one, one_mul]
  simp_rw [hterm_congr]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ spectralSum_nonneg ν _ ζ) hs_f₀,
    heq_f₀.symm.trans ((lem2_2_ii ν _).mp (hν_spec f₀) ζ), ENNReal.ofReal_one]

end Theorem29

/-! ### Theorems 2.10 and 1.3: Subgroup Fourier zero set and coset block structure -/

section Theorem210

private lemma union_singleton_spectralSum_eq_two {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsSpectralPair μ A)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∉ A)
    (horth : IsOrthogonalSet μ ({u} ∪ A)) :
    spectralSum μ ({u} ∪ A) (-u) = 2 := by
  let B : Bool → Set (EuclideanSpace ℝ (Fin d)) := fun b ↦ cond b {u} A
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · dsimp only [Function.onFun, B, cond]; exact Set.disjoint_singleton_right.mpr hu
    · dsimp only [Function.onFun, B, cond]; exact Set.disjoint_singleton_left.mpr hu
    · exact (hne rfl).elim
  have hB_union : (⋃ b : Bool, B b) = {u} ∪ A := by
    ext x; simp [B, Bool.exists_bool, or_comm]
  have hB_orth : IsOrthogonalSet μ (⋃ b : Bool, B b) := hB_union ▸ horth
  have hsum2 := (spectralSum_iUnion_of_pairwise_disjoint μ B hB_disj hB_orth (-u)).2
  rw [hB_union, tsum_fintype, Fintype.sum_bool] at hsum2
  simp only [B, Bool.cond_true, Bool.cond_false, spectralSum_singleton, neg_add_cancel,
    fourierMeasure_zero_eq_one, norm_one, one_pow, (lem2_2_ii μ A).mp hA (-u)] at hsum2
  linarith

private lemma thm2_10_necessity {d₁ d₂ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d₁)))
    (hT : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d₁))))
    (Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    (hΛ : IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
      (prodEuclideanEquiv d₁ d₂ '' Λ)) :
    IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d₁))) ∧
    IsSpectralMeasure ν ∧
    (let I : Set (EuclideanSpace ℝ (Fin d₁) ⧸ T) :=
      {q | ∃ l ∈ Prod.fst '' Λ, QuotientAddGroup.mk l = q}
    let A : I → Set (EuclideanSpace ℝ (Fin d₁)) :=
      fun q ↦ (Prod.fst '' Λ) ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
    (∀ q : I, A q = QuotientAddGroup.mk ⁻¹' {q.1}) ∧
    (∀ f : ∀ q : I, A q,
      Pairwise (Function.onFun Disjoint fun q : I ↦ sectionSet Λ (f q).1) ∧
      IsSpectralPair ν (⋃ q : I, sectionSet Λ (f q).1))) := by
  let P := (μ.prod ν).map (prodEuclideanEquiv d₁ d₂)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv d₁ d₂).continuous.measurable.aemeasurable).mpr inferInstance
  have hΛ_ne : Λ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have h1 := (lem2_2_ii P _).mp hΛ 0
    rw [hemp, Set.image_empty, spectralSum_empty] at h1
    exact zero_ne_one h1
  have hΛ_count : Λ.Countable :=
    ((Set.countable_coe_iff.mp (IsSpectralPair.countable hΛ)).preimage
      (prodEuclideanEquiv d₁ d₂).injective).mono
      (Set.subset_preimage_image (prodEuclideanEquiv d₁ d₂) Λ)
  let I : Set (EuclideanSpace ℝ (Fin d₁) ⧸ T) :=
    {q | ∃ l ∈ Prod.fst '' Λ, QuotientAddGroup.mk l = q}
  let A : I → Set (EuclideanSpace ℝ (Fin d₁)) :=
    fun q ↦ (Prod.fst '' Λ) ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
  have hpart : Prod.fst '' Λ = ⋃ q : I, A q := by
    ext l
    constructor
    · intro hl
      exact Set.mem_iUnion.mpr ⟨⟨QuotientAddGroup.mk l, ⟨l, hl, rfl⟩⟩, ⟨hl, rfl⟩⟩
    · intro h
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h
      exact hq.1
  have hA_ne : ∀ q : I, (A q).Nonempty := by
    rintro ⟨q, l, hl, hq⟩; exact ⟨l, hl, hq⟩
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro q₁ q₂ hne
    change Disjoint (A q₁) (A q₂)
    rw [Set.disjoint_left]
    intro l hl₁ hl₂
    exact hne (Subtype.ext (hl₁.2.symm.trans hl₂.2))
  have hA_orth : ∀ q : I, IsOrthogonalSet μ (A q) := by
    intro q
    rw [isOrthogonalSet_iff_fourierZeroSet]
    intro l₁ hl₁ l₂ hl₂ hne
    have hmemT : l₂ - l₁ ∈ (T : Set (EuclideanSpace ℝ (Fin d₁))) := by
      change l₂ - l₁ ∈ T
      rw [sub_eq_add_neg, add_comm, ← QuotientAddGroup.eq]
      exact hl₁.2.trans hl₂.2.symm
    rw [← hT] at hmemT
    exact hmemT.resolve_right (sub_ne_zero.mpr hne.symm)
  have hprod_zero : ∀ p₁ ∈ Λ, ∀ p₂ ∈ Λ, p₁ ≠ p₂ →
      fourierMeasure μ (p₂.1 - p₁.1) * fourierMeasure ν (p₂.2 - p₁.2) = 0 := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hne' : prodEuclideanEquiv d₁ d₂ p₁ ≠ prodEuclideanEquiv d₁ d₂ p₂ :=
      fun h ↦ hne ((prodEuclideanEquiv d₁ d₂).injective h)
    have horth := (isOrthogonalSet_iff_fourierZeroSet P _).mp
      (IsSpectralPair.isOrthogonalSet hΛ)
      (prodEuclideanEquiv d₁ d₂ p₁) ⟨p₁, hp₁, rfl⟩
      (prodEuclideanEquiv d₁ d₂ p₂) ⟨p₂, hp₂, rfl⟩ hne'
    rw [mem_fourierZeroSet_iff] at horth
    have hsub : prodEuclideanEquiv d₁ d₂ p₂ - prodEuclideanEquiv d₁ d₂ p₁ =
        prodEuclideanEquiv d₁ d₂ (p₂.1 - p₁.1, p₂.2 - p₁.2) := by
      rw [← map_sub]; rfl
    rw [hsub, fourierMeasure_map_prodEuclideanEquiv_prod] at horth
    exact horth
  have hB_disj : ∀ f : ∀ q : I, A q,
      Pairwise (Function.onFun Disjoint fun q : I ↦ sectionSet Λ (f q).1) := by
    intro f q₁ q₂ hne
    change Disjoint (sectionSet Λ (f q₁).1) (sectionSet Λ (f q₂).1)
    rw [Set.disjoint_left]
    intro η hη₁ hη₂
    have hl_ne : (f q₁).1 ≠ (f q₂).1 := fun h ↦
      hne (Subtype.ext ((f q₁).2.2.symm.trans ((congrArg QuotientAddGroup.mk h).trans (f q₂).2.2)))
    have hp_ne : ((f q₁).1, η) ≠ ((f q₂).1, η) := fun h ↦ hl_ne (congrArg Prod.fst h)
    have hz := hprod_zero _ hη₁ _ hη₂ hp_ne
    rw [sub_self, fourierMeasure_zero_eq_one, mul_one] at hz
    have hsubT : (f q₂).1 - (f q₁).1 ∈ T := by
      have hmem : (f q₂).1 - (f q₁).1 ∈ fourierZeroSet μ ∪ {0} := Or.inl hz
      rwa [hT] at hmem
    rw [sub_eq_add_neg, add_comm, ← QuotientAddGroup.eq] at hsubT
    exact hne (Subtype.ext ((f q₁).2.2.symm.trans (hsubT.trans (f q₂).2.2)))
  have hB_orth : ∀ f : ∀ q : I, A q, IsOrthogonalSet ν (⋃ q : I, sectionSet Λ (f q).1) := by
    intro f
    rw [isOrthogonalSet_iff_fourierZeroSet]
    intro η₁ hη₁ η₂ hη₂ hne
    obtain ⟨q₁, hq₁⟩ := Set.mem_iUnion.mp hη₁
    obtain ⟨q₂, hq₂⟩ := Set.mem_iUnion.mp hη₂
    have hp_ne : ((f q₁).1, η₁) ≠ ((f q₂).1, η₂) := fun h ↦ hne (congrArg Prod.snd h)
    have hz := hprod_zero _ hq₁ _ hq₂ hp_ne
    have hμ_ne : fourierMeasure μ ((f q₂).1 - (f q₁).1) ≠ 0 := by
      intro hzμ
      have hsubT : (f q₂).1 - (f q₁).1 ∈ T := by
        have hmem : (f q₂).1 - (f q₁).1 ∈ fourierZeroSet μ ∪ {0} := Or.inl hzμ
        rwa [hT] at hmem
      rw [sub_eq_add_neg, add_comm, ← QuotientAddGroup.eq] at hsubT
      have hq_eq : q₁ = q₂ := Subtype.ext ((f q₁).2.2.symm.trans (hsubT.trans (f q₂).2.2))
      subst hq_eq
      rw [sub_self, fourierMeasure_zero_eq_one] at hzμ
      exact one_ne_zero hzμ
    rw [mem_fourierZeroSet_iff]
    exact (mul_eq_zero.mp hz).resolve_left hμ_ne
  obtain ⟨hA_spec, hB_spec⟩ :=
    ((thm2_9 μ ν Λ hΛ_ne hΛ_count A hpart hA_ne hA_disj hA_orth hB_disj hB_orth).1).mp hΛ
  have hA_full : ∀ q : I, A q = QuotientAddGroup.mk ⁻¹' {q.1} := by
    intro q
    refine Set.Subset.antisymm Set.inter_subset_right fun u hu ↦ ?_
    by_contra hu_not
    have h_union_orth : IsOrthogonalSet μ ({u} ∪ A q) := by
      rw [isOrthogonalSet_iff_fourierZeroSet]
      intro x₁ hx₁ x₂ hx₂ hne
      have hq₁ : QuotientAddGroup.mk x₁ = q.1 := by
        rcases hx₁ with rfl | hx₁
        · exact hu
        · exact hx₁.2
      have hq₂ : QuotientAddGroup.mk x₂ = q.1 := by
        rcases hx₂ with rfl | hx₂
        · exact hu
        · exact hx₂.2
      have hsubT : x₂ - x₁ ∈ (T : Set (EuclideanSpace ℝ (Fin d₁))) := by
        change x₂ - x₁ ∈ T
        rw [sub_eq_add_neg, add_comm, ← QuotientAddGroup.eq]
        exact hq₁.trans hq₂.symm
      rw [← hT] at hsubT
      exact hsubT.resolve_right (sub_ne_zero.mpr hne.symm)
    have hle_one := ((lem2_2_i μ ({u} ∪ A q)).mp h_union_orth (-u)).2
    have heq_two := union_singleton_spectralSum_eq_two μ (hA_spec q) hu_not h_union_orth
    linarith
  obtain ⟨⟨l₀, η₀⟩, hmem₀⟩ := hΛ_ne
  let q₀ : I := ⟨QuotientAddGroup.mk l₀, ⟨l₀, ⟨(l₀, η₀), hmem₀, rfl⟩, rfl⟩⟩
  obtain ⟨c, hc⟩ := hA_ne q₀
  have hshift_eq : (-c + ·) '' A q₀ = (T : Set (EuclideanSpace ℝ (Fin d₁))) := by
    rw [hA_full q₀]
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hc.2, eq_comm, QuotientAddGroup.eq] at hy
      exact hy
    · intro hx
      refine ⟨c + x, ?_, by abel⟩
      rw [← hc.2, eq_comm, QuotientAddGroup.eq]
      simpa using hx
  have hμT : IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d₁))) := by
    rw [← hshift_eq]
    exact IsSpectralPair.image_add_left (hA_spec q₀) (-c)
  classical
  let f₀ : ∀ q : I, A q := fun q ↦ ⟨(hA_ne q).choose, (hA_ne q).choose_spec⟩
  exact ⟨hμT, ⟨_, hB_spec f₀⟩, hA_full, fun f ↦ ⟨hB_disj f, hB_spec f⟩⟩

/-- **Theorem 2.10**: When $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = T$ is
an additive subgroup of $\mathbb{R}^{d_1}$, $\mu \times \nu$ is spectral if and only if $T$ is a
spectrum of $\mu$ and $\nu$ is spectral; moreover, every spectrum $\Lambda$ of $\mu \times \nu$
has full $T$-coset projection blocks and every transversal of vertical sections is a spectrum of
$\nu$. -/
theorem thm2_10 {d₁ d₂ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d₁)))
    (hT : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d₁)))) :
    (IsSpectralMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂)) ↔
      IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d₁))) ∧ IsSpectralMeasure ν) ∧
    (∀ Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)),
      IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
        (prodEuclideanEquiv d₁ d₂ '' Λ) →
      let I : Set (EuclideanSpace ℝ (Fin d₁) ⧸ T) :=
        {q | ∃ l ∈ Prod.fst '' Λ, QuotientAddGroup.mk l = q}
      let A : I → Set (EuclideanSpace ℝ (Fin d₁)) :=
        fun q ↦ (Prod.fst '' Λ) ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
      (∀ q : I, A q = QuotientAddGroup.mk ⁻¹' {q.1}) ∧
      (∀ f : ∀ q : I, A q,
        Pairwise (Function.onFun Disjoint fun q : I ↦ sectionSet Λ (f q).1) ∧
        IsSpectralPair ν (⋃ q : I, sectionSet Λ (f q).1))) := by
  refine ⟨⟨?_, ?_⟩, fun Λ hΛ ↦ (thm2_10_necessity μ ν T hT Λ hΛ).2.2⟩
  · rintro ⟨Λ', hΛ'⟩
    have hΛ_eq : prodEuclideanEquiv d₁ d₂ '' ((prodEuclideanEquiv d₁ d₂) ⁻¹' Λ') = Λ' :=
      (prodEuclideanEquiv d₁ d₂).image_preimage Λ'
    have h := thm2_10_necessity μ ν T hT _ (hΛ_eq.symm ▸ hΛ')
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hμT, ⟨Γ, hνΓ⟩⟩
    exact ⟨_, isSpectralPair_prod_of_isSpectralPair hμT hνΓ⟩

/-- **Theorem 1.3**: Subgroup-factor spectrality and full coset block
structure for product measures $\mu \times \nu$. -/
theorem thm1_3 {d₁ d₂ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) (ν : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d₁)))
    (hT : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d₁)))) :
    (IsSpectralMeasure ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂)) ↔
      IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d₁))) ∧ IsSpectralMeasure ν) ∧
    (∀ Λ : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)),
      IsSpectralPair ((μ.prod ν).map (prodEuclideanEquiv d₁ d₂))
        (prodEuclideanEquiv d₁ d₂ '' Λ) →
      let I : Set (EuclideanSpace ℝ (Fin d₁) ⧸ T) :=
        {q | ∃ l ∈ Prod.fst '' Λ, QuotientAddGroup.mk l = q}
      let A : I → Set (EuclideanSpace ℝ (Fin d₁)) :=
        fun q ↦ (Prod.fst '' Λ) ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
      (∀ q : I, A q = QuotientAddGroup.mk ⁻¹' {q.1}) ∧
      (∀ f : ∀ q : I, A q,
        Pairwise (Function.onFun Disjoint fun q : I ↦ sectionSet Λ (f q).1) ∧
        IsSpectralPair ν (⋃ q : I, sectionSet Λ (f q).1))) :=
  thm2_10 μ ν T hT

end Theorem210

/-! ### Corollary 2.11: Unit-cube product factor theorem -/

section Corollary211

private lemma fourierZeroSet_volume_restrict_unitCube_one :
    fourierZeroSet (volume.restrict (unitCubeIcc 1)) ∪ {0} =
      (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext ξ
  simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_singleton_iff,
    SetLike.mem_coe, mem_zLattice_iff]
  rw [← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def,
    fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one) ξ]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  by_cases h0 : ξ 0 = 0
  · have hξ : ξ = 0 := by ext i; fin_cases i; exact h0
    simp only [hξ, or_true, true_iff]
    exact ⟨0, zLatticeVec_zero 1⟩
  · have hne_ξ : ξ ≠ 0 := fun h ↦ h0 (by simp [h])
    let c : ℂ := -(2 * Real.pi * ξ 0 : ℝ) * Complex.I
    have hc : c ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h0))) Complex.I_ne_zero
    have hint : (∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I)) =
        (Complex.exp c - 1) / c := by
      have hcongr : (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp (c * t) := by
        ext t; congr 1; dsimp only [c]; push_cast; ring
      rw [hcongr, integral_exp_mul_complex hc]
      simp
    rw [hint, or_iff_left hne_ξ, div_eq_zero_iff, or_iff_left hc, sub_eq_zero,
      Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨fun _ ↦ -m, ?_⟩
      ext i; fin_cases i
      change ((-m : ℤ) : ℝ) = ξ 0
      rw [Int.cast_neg]
      have him := congrArg Complex.im hm
      have hlhs : c.im = -(2 * Real.pi * ξ 0) := by dsimp only [c]; simp
      have hrhs : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
        rw [show (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [hlhs, hrhs] at him
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hcancel : -ξ 0 = (m : ℝ) := mul_left_cancel₀ hpi (by linarith)
      linarith
    · rintro ⟨k, rfl⟩
      refine ⟨-k 0, ?_⟩
      dsimp only [c]
      rw [zLatticeVec_apply]
      push_cast
      ring

private noncomputable def finEquivIsometryEquiv {n₁ n₂ : ℕ} (σ : Fin n₁ ≃ Fin n₂) :
    EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₂) where
  toFun x := WithLp.toLp 2 fun j ↦ x (σ.symm j)
  invFun y := WithLp.toLp 2 fun i ↦ y (σ i)
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    exact σ.symm.sum_comp fun i ↦ (x i) ^ 2

private lemma finEquivIsometryEquiv_apply {n₁ n₂ : ℕ} (σ : Fin n₁ ≃ Fin n₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (j : Fin n₂) :
    finEquivIsometryEquiv σ x j = x (σ.symm j) := rfl

private lemma isSpectralMeasure_map_of_linearIsometryEquiv {d₁ d₂ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (e : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    IsSpectralMeasure (μ.map e) ↔ IsSpectralMeasure μ := by
  have hprob : IsProbabilityMeasure (μ.map e) ↔ IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable
  have hf : ∀ ξ : EuclideanSpace ℝ (Fin d₁),
      fourierMeasure (μ.map e) (e ξ) = fourierMeasure μ ξ := fun ξ ↦ by
    rw [fourierMeasure_def, fourierMeasure_def,
      integral_map e.continuous.measurable.aemeasurable
        (measurable_expChar _).aestronglyMeasurable]
    congr 1; ext x
    simp only [expChar_def, LinearIsometryEquiv.inner_map_map]
  have hsum : ∀ (Λ : Set (EuclideanSpace ℝ (Fin d₁))) (ξ : EuclideanSpace ℝ (Fin d₁)),
      spectralSum (μ.map e) (e '' Λ) (e ξ) = spectralSum μ Λ ξ := fun Λ ξ ↦ by
    rw [spectralSum_def, spectralSum_def, ← (Equiv.Set.image e Λ e.injective).tsum_eq]
    refine tsum_congr fun l ↦ ?_
    change ‖fourierMeasure (μ.map e) (e ξ + e l.1)‖ ^ 2 = _
    rw [← map_add, hf]
  constructor
  · rintro ⟨Λ', hΛ'⟩
    have := IsSpectralPair.isProbabilityMeasure hΛ'
    have := hprob.mp inferInstance
    refine ⟨e ⁻¹' Λ', ?_⟩
    rw [isSpectralPair_iff_spectralSum_eq_one]
    intro ξ
    rw [← hsum, Set.image_preimage_eq _ e.surjective]
    exact (lem2_2_ii (μ.map e) Λ').mp hΛ' (e ξ)
  · rintro ⟨Λ, hΛ⟩
    have := IsSpectralPair.isProbabilityMeasure hΛ
    have := hprob.mpr inferInstance
    refine ⟨e '' Λ, ?_⟩
    rw [isSpectralPair_iff_spectralSum_eq_one]
    intro ξ'
    obtain ⟨ξ, rfl⟩ := e.surjective ξ'
    rw [hsum]
    exact (lem2_2_ii μ Λ).mp hΛ ξ

private lemma map_finEquivIsometryEquiv_volume_restrict_unitCube
    {n₁ n₂ : ℕ} (σ : Fin n₁ ≃ Fin n₂) :
    (volume.restrict (unitCubeIcc n₁)).map (finEquivIsometryEquiv σ) =
      volume.restrict (unitCubeIcc n₂) := by
  have : IsProbabilityMeasure
      ((volume.restrict (unitCubeIcc n₁)).map (finEquivIsometryEquiv σ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (finEquivIsometryEquiv σ).continuous.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_fourierMeasure
  ext ξ'
  obtain ⟨ξ, rfl⟩ := (finEquivIsometryEquiv σ).surjective ξ'
  rw [fourierMeasure_def,
    integral_map (finEquivIsometryEquiv σ).continuous.measurable.aemeasurable
      (measurable_expChar _).aestronglyMeasurable]
  have hcongr : (fun x ↦ expChar (finEquivIsometryEquiv σ ξ) (finEquivIsometryEquiv σ x)) =
      expChar ξ := by
    ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
  rw [hcongr, ← fourierMeasure_def,
    ← volume_restrict_unitCubeIco_eq n₁, ← volume_restrict_unitCubeIco_eq n₂,
    unitCubeIco_def, unitCubeIco_def,
    fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
    fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)]
  exact (σ.symm.prod_comp _).symm

private lemma prod_unitCube_one_map_eq (k : ℕ) :
    ((volume.restrict (unitCubeIcc 1)).prod (volume.restrict (unitCubeIcc k))).map
        (prodEuclideanEquiv 1 k) =
      volume.restrict (unitCubeIcc (1 + k)) := by
  have : IsProbabilityMeasure
      (((volume.restrict (unitCubeIcc 1)).prod (volume.restrict (unitCubeIcc k))).map
        (prodEuclideanEquiv 1 k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv 1 k).continuous.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_fourierMeasure
  ext ξ_tot
  obtain ⟨⟨ξ₁, ξ₂⟩, rfl⟩ := (prodEuclideanEquiv 1 k).surjective ξ_tot
  rw [fourierMeasure_map_prodEuclideanEquiv_prod,
    ← volume_restrict_unitCubeIco_eq 1, ← volume_restrict_unitCubeIco_eq k,
    ← volume_restrict_unitCubeIco_eq (1 + k),
    unitCubeIco_def, unitCubeIco_def, unitCubeIco_def,
    fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
    fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
    fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
    ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  simp

private lemma unitCube_succ_prod_map_eq (k m : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure ν] :
    let σ_assoc : Fin ((k + 1) + m) ≃ Fin (1 + (k + m)) :=
      (finCongr (Nat.add_comm k 1)).sumCongr (Equiv.refl (Fin m)) |> fun e ↦
      finSumFinEquiv.symm.trans ((e.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))).trans
        finSumFinEquiv)
    (((volume.restrict (unitCubeIcc (k + 1))).prod ν).map (prodEuclideanEquiv (k + 1) m)).map
        (finEquivIsometryEquiv σ_assoc) =
      ((volume.restrict (unitCubeIcc 1)).prod
        (((volume.restrict (unitCubeIcc k)).prod ν).map (prodEuclideanEquiv k m))).map
        (prodEuclideanEquiv 1 (k + m)) := by
  intro σ_assoc
  let e_cast := finEquivIsometryEquiv σ_assoc
  let e_cube := finEquivIsometryEquiv (finCongr (Nat.add_comm 1 k))
  have hcube :
      (volume.restrict (unitCubeIcc (1 + k))).map e_cube = volume.restrict (unitCubeIcc (k + 1)) :=
    map_finEquivIsometryEquiv_volume_restrict_unitCube _
  have : IsProbabilityMeasure
      ((((volume.restrict (unitCubeIcc (k + 1))).prod ν).map
        (prodEuclideanEquiv (k + 1) m)).map e_cast) :=
    (Measure.isProbabilityMeasure_map_iff e_cast.continuous.measurable.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff
        (prodEuclideanEquiv (k + 1) m).continuous.measurable.aemeasurable).mpr inferInstance)
  have : IsProbabilityMeasure
      (((volume.restrict (unitCubeIcc k)).prod ν).map (prodEuclideanEquiv k m)) :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv k m).continuous.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (((volume.restrict (unitCubeIcc 1)).prod
        (((volume.restrict (unitCubeIcc k)).prod ν).map (prodEuclideanEquiv k m))).map
        (prodEuclideanEquiv 1 (k + m))) :=
    (Measure.isProbabilityMeasure_map_iff
      (prodEuclideanEquiv 1 (k + m)).continuous.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_fourierMeasure
  ext ξ_tot
  obtain ⟨⟨ξ₁, ξ_km⟩, rfl⟩ := (prodEuclideanEquiv 1 (k + m)).surjective ξ_tot
  obtain ⟨⟨ξ₂, ζ⟩, rfl⟩ := (prodEuclideanEquiv k m).surjective ξ_km
  let ξ_k1 : EuclideanSpace ℝ (Fin (k + 1)) := e_cube (prodEuclideanEquiv 1 k (ξ₁, ξ₂))
  have hcoord : e_cast (prodEuclideanEquiv (k + 1) m (ξ_k1, ζ)) =
      prodEuclideanEquiv 1 (k + m) (ξ₁, prodEuclideanEquiv k m (ξ₂, ζ)) := by
    ext r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    rcases s with i₁ | j_km
    · simp [e_cast, ξ_k1, e_cube, finEquivIsometryEquiv, σ_assoc, finSumFinEquiv_apply_left]
    · obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j_km
      rcases s₂ with i₂ | j_m
      · have h1 : finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl i₂))) =
            Fin.natAdd 1 (Fin.castAdd m i₂) := by
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        have hσ : σ_assoc.symm (Fin.natAdd 1 (Fin.castAdd m i₂)) =
            Fin.castAdd m ((finCongr (Nat.add_comm 1 k)) (Fin.natAdd 1 i₂)) := by
          ext; simp [σ_assoc]
        rw [h1, prodEuclideanEquiv_apply_natAdd, prodEuclideanEquiv_apply_castAdd]
        dsimp only [e_cast, ξ_k1, e_cube]
        rw [finEquivIsometryEquiv_apply, hσ, prodEuclideanEquiv_apply_castAdd,
          finEquivIsometryEquiv_apply, Equiv.symm_apply_apply, prodEuclideanEquiv_apply_natAdd]
      · simp [e_cast, ξ_k1, e_cube, finEquivIsometryEquiv, σ_assoc, finSumFinEquiv_apply_right]
  conv_lhs => rw [← hcoord]
  rw [fourierMeasure_def,
    integral_map e_cast.continuous.measurable.aemeasurable
      (measurable_expChar _).aestronglyMeasurable]
  have hcongr :
      (fun x ↦ expChar (e_cast (prodEuclideanEquiv (k + 1) m (ξ_k1, ζ))) (e_cast x)) =
        expChar (prodEuclideanEquiv (k + 1) m (ξ_k1, ζ)) := by
    ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
  rw [hcongr, ← fourierMeasure_def, fourierMeasure_map_prodEuclideanEquiv_prod,
    fourierMeasure_map_prodEuclideanEquiv_prod, fourierMeasure_map_prodEuclideanEquiv_prod,
    ← hcube, fourierMeasure_def,
    integral_map e_cube.continuous.measurable.aemeasurable
      (measurable_expChar _).aestronglyMeasurable]
  have hcongr2 :
      (fun x ↦ expChar (e_cube (prodEuclideanEquiv 1 k (ξ₁, ξ₂))) (e_cube x)) =
        expChar (prodEuclideanEquiv 1 k (ξ₁, ξ₂)) := by
    ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
  rw [hcongr2, ← fourierMeasure_def, ← prod_unitCube_one_map_eq k,
    fourierMeasure_map_prodEuclideanEquiv_prod, mul_assoc]

/-- **Corollary 2.11**: For every $d, m \in \mathbb{N}$ and every Borel
probability measure $\nu$ on $\mathbb{R}^m$, the product measure $L_{[0,1]^d} \times \nu$ is
spectral if and only if $\nu$ is spectral. -/
theorem cor2_11 (d m : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν] :
    IsSpectralMeasure
        (((volume.restrict (unitCubeIcc d)).prod ν).map (prodEuclideanEquiv d m)) ↔
      IsSpectralMeasure ν := by
  induction d with
  | zero =>
    let e0 := finEquivIsometryEquiv ((Equiv.emptySum (Fin 0) (Fin m)).symm.trans finSumFinEquiv)
    have h0 :
        ((volume.restrict (unitCubeIcc 0)).prod ν).map (prodEuclideanEquiv 0 m) = ν.map e0 := by
      have : IsProbabilityMeasure
          (((volume.restrict (unitCubeIcc 0)).prod ν).map (prodEuclideanEquiv 0 m)) :=
        (Measure.isProbabilityMeasure_map_iff
          (prodEuclideanEquiv 0 m).continuous.measurable.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (ν.map e0) :=
        (Measure.isProbabilityMeasure_map_iff
          e0.continuous.measurable.aemeasurable).mpr inferInstance
      apply Measure.ext_of_fourierMeasure
      ext ξ_tot
      obtain ⟨⟨ξ₀, ζ⟩, rfl⟩ := (prodEuclideanEquiv 0 m).surjective ξ_tot
      have hξ₀ : ξ₀ = 0 := Subsingleton.elim _ _
      subst hξ₀
      have hcoord : prodEuclideanEquiv 0 m (0, ζ) = e0 ζ := by
        ext r
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
        rcases s with i | j
        · exact Fin.elim0 i
        · have hidx : Fin.natAdd 0 j = finSumFinEquiv (Sum.inr j) := by
            rw [finSumFinEquiv_apply_right]
          have hσ : ((Equiv.emptySum (Fin 0) (Fin m)).symm.trans finSumFinEquiv).symm
              (Fin.natAdd 0 j) = j := by
            rw [hidx, Equiv.symm_trans_apply, Equiv.symm_symm, finSumFinEquiv.symm_apply_apply]
            rfl
          rw [finSumFinEquiv_apply_right, prodEuclideanEquiv_apply_natAdd]
          dsimp only [e0]
          rw [finEquivIsometryEquiv_apply, hσ]
      rw [fourierMeasure_map_prodEuclideanEquiv_prod, fourierMeasure_zero_eq_one, one_mul, hcoord]
      conv_rhs =>
        rw [fourierMeasure_def,
          integral_map e0.continuous.measurable.aemeasurable
            (measurable_expChar _).aestronglyMeasurable]
      rw [fourierMeasure_def]
      congr 1; ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
    rw [h0, isSpectralMeasure_map_of_linearIsometryEquiv]
  | succ k ih =>
    have : IsProbabilityMeasure
        (((volume.restrict (unitCubeIcc k)).prod ν).map (prodEuclideanEquiv k m)) :=
      (Measure.isProbabilityMeasure_map_iff
        (prodEuclideanEquiv k m).continuous.measurable.aemeasurable).mpr inferInstance
    have h1_spec : IsSpectralPair (volume.restrict (unitCubeIcc 1))
        (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [zLattice_def]; exact isSpectralPair_restrict_unitCube 1
    rw [← isSpectralMeasure_map_of_linearIsometryEquiv _ (finEquivIsometryEquiv _),
      unitCube_succ_prod_map_eq k m ν,
      (thm2_10 (volume.restrict (unitCubeIcc 1))
        (((volume.restrict (unitCubeIcc k)).prod ν).map (prodEuclideanEquiv k m))
        (zLattice 1) fourierZeroSet_volume_restrict_unitCube_one).1,
      and_iff_right h1_spec, ih]

end Corollary211

end Papers.arxiv_2610_33987
