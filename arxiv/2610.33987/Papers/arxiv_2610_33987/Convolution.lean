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
public import Papers.arxiv_2610_33987.FourierAnalytic

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Spectrality of Convolution Measures via Block Decomposition

Formalizes Subsection 2.2 and Theorem 1.1 of Ting Zhou,
*Spectrality of convolution and product measures: a block decomposition approach*
(`arXiv:2610.33987`): the subgroup characterization of spectral convolution measures, block
partition criterion for convolution spectra, and Wu-type factor spectrality without finite-support
or Fourier-periodicity assumptions on the second factor.

## Main declarations

* `Papers.arxiv_2610_33987.thm2_4_iff`,
  `Papers.arxiv_2610_33987.thm2_4_spectrum_structure`,
  `Papers.arxiv_2610_33987.thm2_4_add_spectrum`,
  `Papers.arxiv_2610_33987.thm1_1`: full subgroup characterization of spectral convolution
  measures $\mu * \nu$ when $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = T$, block structure of
  spectra, periodicity $|\widehat{\nu}(\xi + t)|^2 = |\widehat{\nu}(\xi)|^2$, and additive
  reconstruction $\Gamma + T$.
* `Papers.arxiv_2610_33987.cor2_5`: block-partition spectrality characterization for
  convolution measures.
* `Papers.arxiv_2610_33987.cor2_6`: factor spectrality of both $\mu$ and $\nu$ when
  $\mu * \nu$ is spectral and $(D - D) \cap \mathcal{Z}(\widehat{\mu * \nu}) \subset D$ for
  $D = \mathcal{Z}(\widehat{\mu}) \setminus \mathcal{Z}(\widehat{\nu})$.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Theorem 1.1: `thm1_1`.
  * Theorem 2.4 (Eq. (2.2)): `thm2_4_iff`,
    `thm2_4_spectrum_structure`, `thm2_4_add_spectrum`.
  * Corollary 2.5: `cor2_5`.
  * Corollary 2.6 (Eq. (2.6)): `cor2_6`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Convolution ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

namespace Papers.arxiv_2610_33987

/-! ### Block decomposition core for convolution spectra -/

section BlockDecomposition

private lemma bddAbove_norm_fourierMeasure_sq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (S : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    BddAbove (Set.range fun l : S ↦ ‖fourierMeasure ν (ξ + l.1)‖ ^ 2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨l, rfl⟩
  have hle := norm_fourierMeasure_le_one ν (ξ + l.1)
  nlinarith [norm_nonneg (fourierMeasure ν (ξ + l.1))]
private lemma continuous_norm_fourierMeasure_add_sq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (l : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖fourierMeasure ν (ξ + l)‖ ^ 2) :=
  ((continuous_fourierMeasure ν).comp (continuous_id.add continuous_const)).norm.pow 2
private lemma injective_transversal_of_pairwise_disjoint {ι α : Type*} {B : ι → Set α}
    (hB_disj : Pairwise (Disjoint on B)) (f : ∀ i : ι, B i) :
    Function.Injective (fun i : ι ↦ (f i).1) := by
  intro i₁ i₂ heq
  by_contra hne
  have h2 : (f i₁).1 ∈ B i₂ := by dsimp only at heq; rw [heq]; exact (f i₂).2
  exact Set.disjoint_left.mp (hB_disj hne) (f i₁).2 h2
private def sigmaBlocksEquivUnion {ι α : Type*} {B : ι → Set α} {Λ : Set α}
    (hB_union : (⋃ i, B i) = Λ) (hB_disj : Pairwise (Disjoint on B)) :
    (Σ i : ι, B i) ≃ Λ where
  toFun p := ⟨p.2.1, hB_union ▸ Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩
  invFun l :=
    let hl : l.1 ∈ ⋃ i, B i := hB_union.symm ▸ l.2
    ⟨Classical.choose (Set.mem_iUnion.mp hl), ⟨l.1, Classical.choose_spec (Set.mem_iUnion.mp hl)⟩⟩
  left_inv := by
    rintro ⟨i, l⟩
    dsimp only
    have hl : l.1 ∈ ⋃ j, B j := Set.mem_iUnion.mpr ⟨i, l.2⟩
    set j := Classical.choose (Set.mem_iUnion.mp hl)
    have hj : l.1 ∈ B j := Classical.choose_spec (Set.mem_iUnion.mp hl)
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_disj hne) hj l.2
    exact Sigma.subtype_ext hji rfl
  right_inv _ := Subtype.ext rfl

private lemma conv_block_bessel_equality_at {d : ℕ} {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectralPair (μ ∗ ν) Λ)
    (B : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hB_union : (⋃ i, B i) = Λ)
    (hB_disj : Pairwise (Disjoint on B))
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_orth_μ : ∀ i, IsOrthogonalSet μ (B i))
    (hB_orth_ν : ∀ f : ∀ i, B i, IsOrthogonalSet ν (Set.range fun i ↦ (f i).1))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let M : ι → ℝ := fun i ↦ ⨆ l : B i, ‖fourierMeasure ν (ξ + l.1)‖ ^ 2
    (∑' i : ι, M i = 1) ∧
    (∀ i : ι, ∀ l ∈ B i,
      0 < ‖fourierMeasure μ (ξ + l)‖ ^ 2 → ‖fourierMeasure ν (ξ + l)‖ ^ 2 = M i) ∧
    (∀ i : ι, 0 < M i → spectralSum μ (B i) ξ = 1) := by
  intro M
  have hQ_conv := (lem2_2_ii (μ ∗ ν) Λ).mp hΛ ξ
  let e := sigmaBlocksEquivUnion hB_union hB_disj
  let a : EuclideanSpace ℝ (Fin d) → ℝ := fun l ↦ ‖fourierMeasure μ (ξ + l)‖ ^ 2
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun l ↦ ‖fourierMeasure ν (ξ + l)‖ ^ 2
  have hb_bdd : ∀ i, BddAbove (Set.range fun l : B i ↦ b l.1) := fun i ↦
    bddAbove_norm_fourierMeasure_sq ν (B i) ξ
  have ha_spec : ∀ i, Summable (fun l : B i ↦ a l.1) ∧ (∑' l : B i, a l.1) ≤ 1 := fun i ↦
    (lem2_2_i μ (B i)).mp (hB_orth_μ i) ξ
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ by
    obtain ⟨l₀, hl₀⟩ := hB_ne i
    exact (sq_nonneg _).trans (le_ciSup (hb_bdd i) ⟨l₀, hl₀⟩)
  have hM_fin_le : ∀ F : Finset ι, ∑ i ∈ F, M i ≤ 1 := by
    intro F
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF_ne.card_pos
      let δ : ℝ := ε / F.card
      have hex : ∀ i : ι, ∃ l : B i, M i - δ < b l.1 := fun i ↦ by
        have : Nonempty (B i) := (hB_ne i).to_subtype
        exact (lt_ciSup_iff (hb_bdd i)).mp (sub_lt_self (M i) (div_pos hε hcard_pos))
      choose f hf using hex
      let ef : ι ≃ Set.range (fun i : ι ↦ (f i).1) :=
        Equiv.ofInjective _ (injective_transversal_of_pairwise_disjoint hB_disj f)
      have hsumm_f : Summable (fun i : ι ↦ b (f i).1) :=
        ef.summable_iff.mpr (((lem2_2_i ν _).mp (hB_orth_ν f) ξ).1)
      have htsum_f : (∑' i : ι, b (f i).1) ≤ 1 :=
        (Equiv.tsum_eq ef (fun x : Set.range (fun i : ι ↦ (f i).1) ↦ b x.1)).trans_le
          ((lem2_2_i ν _).mp (hB_orth_ν f) ξ).2
      have hsum_le : ∑ i ∈ F, M i ≤ ∑ i ∈ F, (b (f i).1 + δ) :=
        Finset.sum_le_sum fun i _ ↦ le_of_lt (by linarith [hf i])
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne'] at hsum_le
      linarith [hsumm_f.sum_le_tsum F (fun i _ ↦ sq_nonneg _)]
  have hM_summ : Summable M := summable_of_sum_le (c := 1) hM_nonneg hM_fin_le
  have hconv_summ : Summable (fun p : Σ i : ι, B i ↦ a p.2.1 * b p.2.1) := by
    refine (e.summable_iff.mpr (summable_of_spectralSum_eq_one hQ_conv)).congr fun p ↦ ?_
    change ‖fourierMeasure (μ ∗ ν) (ξ + p.2.1)‖ ^ 2 = a p.2.1 * b p.2.1
    rw [fourierMeasure_conv, norm_mul, mul_pow]
  have hab_sum : ∑' i : ι, ∑' l : B i, a l.1 * b l.1 = 1 := by
    rw [← hconv_summ.tsum_sigma' (fun _ ↦ hconv_summ.comp_injective sigma_mk_injective)]
    refine (Equiv.tsum_eq e (fun x : Λ ↦ a x.1 * b x.1)).trans ?_
    have hcongr : (fun x : Λ ↦ a x.1 * b x.1) =
        fun x : Λ ↦ ‖fourierMeasure (μ ∗ ν) (ξ + x.1)‖ ^ 2 := by
      ext x; rw [fourierMeasure_conv, norm_mul, mul_pow]
    rw [hcongr]
    exact hQ_conv
  obtain ⟨hM_one, _, _, ha_pos_imp, hM_pos_imp⟩ :=
    lem2_3 B hB_ne a b (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hb_bdd
      (fun i ↦ (ha_spec i).1) M (fun _ ↦ rfl) hM_summ (fun i ↦ (ha_spec i).2)
      (hM_summ.tsum_le_of_sum_le hM_fin_le) hab_sum
  exact ⟨hM_one, ha_pos_imp, hM_pos_imp⟩

private lemma block_decomposition_of_isSpectralPair_conv {d : ℕ} {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectralPair (μ ∗ ν) Λ)
    (B : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hB_union : (⋃ i, B i) = Λ)
    (hB_disj : Pairwise (Disjoint on B))
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_orth_μ : ∀ i, IsOrthogonalSet μ (B i))
    (hB_orth_ν : ∀ f : ∀ i, B i, IsOrthogonalSet ν (Set.range fun i ↦ (f i).1)) :
    (∀ i, IsSpectralPair μ (B i)) ∧
    (∀ f : ∀ i, B i, IsSpectralPair ν (Set.range fun i ↦ (f i).1)) ∧
    (∀ i : ι, ∀ l₁ ∈ B i, ∀ l₂ ∈ B i, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure ν (ξ + l₁)‖ ^ 2 = ‖fourierMeasure ν (ξ + l₂)‖ ^ 2) := by
  have hle_block : ∀ i : ι, ∀ l₁ ∈ B i, ∀ l₂ ∈ B i, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure ν (ξ + l₁)‖ ^ 2 ≤ ‖fourierMeasure ν (ξ + l₂)‖ ^ 2 := by
    intro i l₁ hl₁ l₂ hl₂ ξ
    have hdense := dense_setOf_fourierMeasure_add_ne_zero μ hsupp l₂
    have hclosed : IsClosed {ζ : EuclideanSpace ℝ (Fin d) |
        ‖fourierMeasure ν (ζ + l₁)‖ ^ 2 ≤ ‖fourierMeasure ν (ζ + l₂)‖ ^ 2} :=
      isClosed_le (continuous_norm_fourierMeasure_add_sq ν l₁)
        (continuous_norm_fourierMeasure_add_sq ν l₂)
    have hsub : {ζ : EuclideanSpace ℝ (Fin d) | fourierMeasure μ (ζ + l₂) ≠ 0} ⊆
        {ζ | ‖fourierMeasure ν (ζ + l₁)‖ ^ 2 ≤ ‖fourierMeasure ν (ζ + l₂)‖ ^ 2} := by
      intro ζ hζ
      obtain ⟨_, ha_pos, _⟩ :=
        conv_block_bessel_equality_at μ ν hΛ B hB_union hB_disj hB_ne hB_orth_μ hB_orth_ν ζ
      exact (le_ciSup (bddAbove_norm_fourierMeasure_sq ν (B i) ζ) ⟨l₁, hl₁⟩).trans_eq
        (ha_pos i l₂ hl₂ (sq_pos_of_pos (norm_pos_iff.mpr hζ))).symm
    have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        {ζ | ‖fourierMeasure ν (ζ + l₁)‖ ^ 2 ≤ ‖fourierMeasure ν (ζ + l₂)‖ ^ 2} := by
      rw [← hdense.closure_eq]; exact closure_minimal hsub hclosed
    exact huniv (Set.mem_univ ξ)
  have heq_block : ∀ i : ι, ∀ l₁ ∈ B i, ∀ l₂ ∈ B i, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure ν (ξ + l₁)‖ ^ 2 = ‖fourierMeasure ν (ξ + l₂)‖ ^ 2 :=
    fun i l₁ hl₁ l₂ hl₂ ξ ↦ le_antisymm (hle_block i l₁ hl₁ l₂ hl₂ ξ) (hle_block i l₂ hl₂ l₁ hl₁ ξ)
  have hM_eq : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (i : ι) {l₀ : EuclideanSpace ℝ (Fin d)}
      (hl₀ : l₀ ∈ B i),
      (⨆ l : B i, ‖fourierMeasure ν (ξ + l.1)‖ ^ 2) = ‖fourierMeasure ν (ξ + l₀)‖ ^ 2 := by
    intro ξ i l₀ hl₀
    have : Nonempty (B i) := ⟨⟨l₀, hl₀⟩⟩
    have hconst : (fun l : B i ↦ ‖fourierMeasure ν (ξ + l.1)‖ ^ 2) =
        fun _ ↦ ‖fourierMeasure ν (ξ + l₀)‖ ^ 2 := funext fun l ↦ heq_block i l.1 l.2 l₀ hl₀ ξ
    rw [hconst, ciSup_const]
  refine ⟨?_, ?_, heq_block⟩
  · intro i
    obtain ⟨l₀, hl₀⟩ := hB_ne i
    rw [lem2_2_ii]
    refine spectralSum_eq_one_of_eqOn_nhds μ hsupp (hB_orth_μ i) (ξ₀ := -l₀) ?_
    have hval0 : ‖fourierMeasure ν (-l₀ + l₀)‖ ^ 2 = 1 := by
      rw [neg_add_cancel, fourierMeasure_zero_eq_one, norm_one, one_pow]
    have hnhds : {ξ : EuclideanSpace ℝ (Fin d) | 0 < ‖fourierMeasure ν (ξ + l₀)‖ ^ 2} ∈
        𝓝 (-l₀) :=
      (isOpen_lt continuous_const (continuous_norm_fourierMeasure_add_sq ν l₀)).mem_nhds
        (by change 0 < ‖fourierMeasure ν (-l₀ + l₀)‖ ^ 2; linarith)
    filter_upwards [hnhds] with ξ hξ_pos
    obtain ⟨_, _, hM_pos_imp⟩ :=
      conv_block_bessel_equality_at μ ν hΛ B hB_union hB_disj hB_ne hB_orth_μ hB_orth_ν ξ
    have hM_pos : 0 < ⨆ l : B i, ‖fourierMeasure ν (ξ + l.1)‖ ^ 2 := by
      rw [hM_eq ξ i hl₀]; exact hξ_pos
    exact hM_pos_imp i hM_pos
  · intro f
    rw [lem2_2_ii]
    intro ξ
    obtain ⟨hM_one, _, _⟩ :=
      conv_block_bessel_equality_at μ ν hΛ B hB_union hB_disj hB_ne hB_orth_μ hB_orth_ν ξ
    let ef : ι ≃ Set.range (fun i : ι ↦ (f i).1) :=
      Equiv.ofInjective _ (injective_transversal_of_pairwise_disjoint hB_disj f)
    rw [spectralSum_def]
    refine (Equiv.tsum_eq ef
      (fun x : Set.range (fun i : ι ↦ (f i).1) ↦ ‖fourierMeasure ν (ξ + x.1)‖ ^ 2)).symm.trans ?_
    have hcongr : (fun i : ι ↦ ‖fourierMeasure ν (ξ + (ef i).1)‖ ^ 2) =
        fun i : ι ↦ ⨆ l : B i, ‖fourierMeasure ν (ξ + l.1)‖ ^ 2 :=
      funext fun i ↦ (hM_eq ξ i (f i).2).symm
    rw [hcongr, hM_one]

end BlockDecomposition

/-! ### Theorem 2.4 and Theorem 1.1: Subgroup convolution characterization -/

section Theorem24

private lemma quotientAddGroup_mk_preimage_eq_vadd {d : ℕ}
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    (QuotientAddGroup.mk ⁻¹' {(QuotientAddGroup.mk c : EuclideanSpace ℝ (Fin d) ⧸ T)}) =
      c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
  exact ⟨fun h ↦ by simpa [neg_add_rev, add_comm] using T.neg_mem h,
    fun h ↦ by simpa [neg_add_rev, add_comm] using T.neg_mem h⟩

private lemma nonempty_of_isSpectralPair {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsSpectralPair μ Λ) : Λ.Nonempty := by
  have := hΛ.isProbabilityMeasure
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  have h0 := ((lem2_2_ii μ ∅).mp hΛ) 0
  simp at h0

private lemma thm2_4_necessity {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (hZ : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectralPair (μ ∗ ν) Λ) :
    IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d))) ∧ IsSpectralMeasure ν ∧
    (∃ a : EuclideanSpace ℝ (Fin d),
      ν.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ c : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) =
        c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (let I := {q : EuclideanSpace ℝ (Fin d) ⧸ T | ∃ l ∈ Λ, QuotientAddGroup.mk l = q}
     let B : I → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦ Λ ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
     ∀ f : ∀ q : I, B q, IsSpectralPair ν (Set.range fun q : I ↦ (f q).1)) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d), ∀ t ∈ T,
      ‖fourierMeasure ν (ξ + t)‖ ^ 2 = ‖fourierMeasure ν ξ‖ ^ 2) := by
  let I := {q : EuclideanSpace ℝ (Fin d) ⧸ T | ∃ l ∈ Λ, QuotientAddGroup.mk l = q}
  let B : I → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦ Λ ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
  have hB_ne : ∀ q : I, (B q).Nonempty := fun q ↦ by
    obtain ⟨l, hlΛ, hlq⟩ := q.2; exact ⟨l, hlΛ, hlq⟩
  have hB_disj : Pairwise (Disjoint on B) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (Subtype.ext (hx₁.2.symm.trans hx₂.2))
  have hB_union : (⋃ q : I, B q) = Λ := by
    ext x
    simp only [Set.mem_iUnion, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hxΛ, _⟩ ↦ hxΛ, fun hxΛ ↦ ⟨⟨QuotientAddGroup.mk x, x, hxΛ, rfl⟩, hxΛ, rfl⟩⟩
  have hB_orth_μ : ∀ q : I, IsOrthogonalSet μ (B q) := by
    intro q
    rw [isOrthogonalSet_iff_fourierZeroSet]
    intro l₁ hl₁ l₂ hl₂ hne
    have hdiff_T : l₂ - l₁ ∈ T := by
      simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp (hl₁.2.trans hl₂.2.symm)
    have hmem : l₂ - l₁ ∈ fourierZeroSet μ ∪ {0} := hZ.symm ▸ (SetLike.mem_coe.mpr hdiff_T)
    exact (Set.mem_union _ _ _).mp hmem |>.resolve_right (sub_ne_zero.mpr hne.symm)
  have hB_orth_ν : ∀ f : ∀ q : I, B q, IsOrthogonalSet ν (Set.range fun q : I ↦ (f q).1) := by
    intro f
    rw [isOrthogonalSet_iff_fourierZeroSet]
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
    have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg (fun q : I ↦ (f q).1) h)
    have hdiff_not_T : (f q₂).1 - (f q₁).1 ∉ T := by
      intro hmem
      apply hq_ne
      apply Subtype.ext
      rw [← (f q₁).2.2, ← (f q₂).2.2, QuotientAddGroup.eq]
      simpa [sub_eq_add_neg, add_comm] using hmem
    have hdiff_not_μ : fourierMeasure μ ((f q₂).1 - (f q₁).1) ≠ 0 := fun h0 ↦ by
      have hm : (f q₂).1 - (f q₁).1 ∈ (T : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [← hZ]; exact Set.mem_union_left _ h0
      exact hdiff_not_T hm
    have horth_conv := (isOrthogonalSet_iff_fourierZeroSet (μ ∗ ν) Λ).mp
      (IsSpectralPair.isOrthogonalSet hΛ) (f q₁).1 (f q₁).2.1 (f q₂).1 (f q₂).2.1 hne
    rw [mem_fourierZeroSet_iff, fourierMeasure_conv] at horth_conv
    rw [mem_fourierZeroSet_iff]
    exact (mul_eq_zero.mp horth_conv).resolve_left hdiff_not_μ
  obtain ⟨hμ_blocks, hν_transv, heq_block⟩ :=
    block_decomposition_of_isSpectralPair_conv μ hsupp ν hΛ B hB_union hB_disj hB_ne
      hB_orth_μ hB_orth_ν
  have hcoset_full : ∀ c : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) =
        c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))) := by
    intro c hne_c
    have hq_mem : QuotientAddGroup.mk c ∈ I := by
      obtain ⟨l, hlΛ, hlc⟩ := hne_c
      refine ⟨l, hlΛ, ?_⟩
      rwa [← quotientAddGroup_mk_preimage_eq_vadd] at hlc
    let q₀ : I := ⟨QuotientAddGroup.mk c, hq_mem⟩
    refine Set.Subset.antisymm Set.inter_subset_right fun u hu ↦ ⟨?_, hu⟩
    by_contra huΛ
    have hsum_one := ((lem2_2_ii μ (B q₀)).mp (hμ_blocks q₀)) (-u)
    have hsum_zero : spectralSum μ (B q₀) (-u) = 0 := by
      rw [spectralSum_def]
      convert tsum_zero with l
      have hl2 : l.1 ∈ Λ ∩ (QuotientAddGroup.mk ⁻¹' {q₀.1}) := l.2
      rw [quotientAddGroup_mk_preimage_eq_vadd] at hl2
      have hdiff_T : -u + l.1 ∈ T := by
        rw [show -u + l.1 = (-c + l.1) - (-c + u) by abel]
        exact T.sub_mem (Set.mem_vadd_set_iff_neg_vadd_mem.mp hl2.2)
          (Set.mem_vadd_set_iff_neg_vadd_mem.mp hu)
      have hdiff_ne : -u + l.1 ≠ 0 := fun h0 ↦ huΛ <| by
        have : l.1 = u := by simpa using congrArg (u + ·) h0
        exact this ▸ l.2.1
      have hzero : fourierMeasure μ (-u + l.1) = 0 :=
        (Set.mem_union _ _ _).mp (by rw [hZ]; exact SetLike.mem_coe.mpr hdiff_T)
          |>.resolve_right hdiff_ne
      rw [hzero, norm_zero, sq_eq_zero_iff]
    linarith
  obtain ⟨c₀, hc₀⟩ := nonempty_of_isSpectralPair hΛ
  have hne_c₀ : (Λ ∩ (c₀ +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))))).Nonempty :=
    ⟨c₀, hc₀, Set.mem_vadd_set.mpr ⟨0, T.zero_mem, by simp⟩⟩
  let q₀ : I := ⟨QuotientAddGroup.mk c₀, ⟨c₀, hc₀, rfl⟩⟩
  have hBq₀_eq : B q₀ = c₀ +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))) := by
    have h1 : B q₀ = Λ ∩ (c₀ +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
      dsimp only [B, q₀]; rw [quotientAddGroup_mk_preimage_eq_vadd]
    exact h1.trans (hcoset_full c₀ hne_c₀)
  have hμT : IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d))) := by
    have hshift : ((· + (-c₀)) '' (B q₀)) = (T : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hBq₀_eq]; ext x
      simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
      exact ⟨by rintro ⟨y, hy, rfl⟩; convert hy using 1; abel,
        fun hx ↦ ⟨c₀ + x, by convert hx using 1; abel, by abel⟩⟩
    rw [← hshift]; exact (hμ_blocks q₀).image_add_right (-c₀)
  have : Nonempty (∀ q : I, B q) := ⟨fun q ↦ ⟨(hB_ne q).choose, (hB_ne q).choose_spec⟩⟩
  have hper : ∀ ξ : EuclideanSpace ℝ (Fin d), ∀ t ∈ T,
      ‖fourierMeasure ν (ξ + t)‖ ^ 2 = ‖fourierMeasure ν ξ‖ ^ 2 := by
    intro ξ t ht
    have hc₀_B : c₀ ∈ B q₀ := hBq₀_eq ▸ Set.mem_vadd_set.mpr ⟨0, T.zero_mem, by simp⟩
    have hc₀t_B : c₀ + t ∈ B q₀ :=
      hBq₀_eq ▸ Set.mem_vadd_set.mpr ⟨t, ht, by simp [vadd_eq_add]⟩
    have h1 := heq_block q₀ (c₀ + t) hc₀t_B c₀ hc₀_B (ξ - c₀)
    rwa [show (ξ - c₀) + (c₀ + t) = ξ + t by abel, show (ξ - c₀) + c₀ = ξ by abel] at h1
  have hsupp_ν : ∃ a : EuclideanSpace ℝ (Fin d),
      ν.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d))) :=
    support_subset_vadd_annihilatorSubgroup_of_norm_fourierMeasure_eq_one ν T fun t ht ↦ by
      have h0 := hper 0 t ht
      rw [zero_add, fourierMeasure_zero_eq_one, norm_one, one_pow, sq_eq_one_iff] at h0
      exact h0.resolve_right (by linarith [norm_nonneg (fourierMeasure ν t)])
  exact ⟨hμT, ⟨_, hν_transv (Classical.arbitrary (∀ q : I, B q))⟩,
    hsupp_ν, hcoset_full, hν_transv, hper⟩

/-- **Theorem 2.4 (spectrum structure and Eq. (2.2))**:
Under the subgroup hypothesis $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = T$, for every spectrum
$\Lambda$ of $\mu * \nu$, every nonempty coset block $\Lambda \cap (c + T)$ equals $c + T$,
every transversal of one point per nonempty coset block is a spectrum of $\nu$, and
$|\widehat{\nu}(\xi + t)|^2 = |\widehat{\nu}(\xi)|^2$ for all $\xi \in \mathbb{R}^d$ and
$t \in T$. -/
theorem thm2_4_spectrum_structure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (hZ : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d))))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsSpectralPair (μ ∗ ν) Λ) :
    (∀ c : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) =
        c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (let I := {q : EuclideanSpace ℝ (Fin d) ⧸ T | ∃ l ∈ Λ, QuotientAddGroup.mk l = q}
     let B : I → Set (EuclideanSpace ℝ (Fin d)) :=
       fun q ↦ Λ ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
     ∀ f : ∀ q : I, B q, IsSpectralPair ν (Set.range fun q : I ↦ (f q).1)) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d), ∀ t ∈ T,
      ‖fourierMeasure ν (ξ + t)‖ ^ 2 = ‖fourierMeasure ν ξ‖ ^ 2) := by
  obtain ⟨_, _, _, h1, h2, h3⟩ := thm2_4_necessity μ hsupp ν T hZ hΛ
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2.4 (sufficiency / additive spectrum)**: If $T$ is a spectrum of
$\mu$, $\mathrm{supp}\,\nu \subset a + T^\perp$ for some $a \in \mathbb{R}^d$, and $\Gamma$ is
any spectrum of $\nu$, then $\Gamma + T$ is a spectrum of $\mu * \nu$. -/
theorem thm2_4_add_spectrum {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (hμT : IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d))))
    (ha : ∃ a : EuclideanSpace ℝ (Fin d),
      ν.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hνΓ : IsSpectralPair ν Γ) :
    IsSpectralPair (μ ∗ ν) (Set.image2 (· + ·) Γ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨a, ha_sub⟩ := ha
  have hexp_eq : ∀ t ∈ T, ∀ x ∈ ν.support, expChar t x = expChar t a := by
    intro t ht x hx
    obtain ⟨k, hk⟩ := (mem_annihilatorSubgroup_iff.mp
      (Set.mem_vadd_set_iff_neg_vadd_mem.mp (ha_sub hx))) t ht
    change ⟪t, -a + x⟫_ℝ = (k : ℝ) at hk
    have h1 : expChar t (-a + x) = 1 := by
      rw [expChar_def, hk, Complex.exp_eq_one_iff]; exact ⟨-k, by push_cast; ring⟩
    calc expChar t x = expChar t (a + (-a + x)) := by congr 1; abel
      _ = expChar t a * expChar t (-a + x) := expChar_add_right t a (-a + x)
      _ = expChar t a := by rw [h1, mul_one]
  have hν_shift : ∀ (ξ t : EuclideanSpace ℝ (Fin d)),
      t ∈ T → fourierMeasure ν (ξ + t) = expChar t a * fourierMeasure ν ξ := by
    intro ξ t ht
    rw [fourierMeasure_def, fourierMeasure_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := ν))] with x hx
    rw [add_comm ξ t, expChar_add_left, hexp_eq t ht x hx]
  have hν_norm_t : ∀ t ∈ T, ‖fourierMeasure ν t‖ = 1 := fun t ht ↦ by
    have h0 := hν_shift 0 t ht
    rw [zero_add, fourierMeasure_zero_eq_one, mul_one] at h0
    rw [h0, norm_expChar]
  have hinj : Function.Injective (fun p : Γ × T ↦ p.1.1 + p.2.1) := by
    rintro ⟨γ₁, t₁⟩ ⟨γ₂, t₂⟩ heq
    have hdiff : γ₂.1 - γ₁.1 = t₁.1 - t₂.1 := by
      have hsub := congrArg (· - (γ₁.1 + t₂.1)) heq
      have hl : (γ₁.1 + t₁.1) - (γ₁.1 + t₂.1) = t₁.1 - t₂.1 := by abel
      have hr : (γ₂.1 + t₂.1) - (γ₁.1 + t₂.1) = γ₂.1 - γ₁.1 := by abel
      exact hr.symm.trans (hsub.symm.trans hl)
    have hγ : γ₁ = γ₂ := by
      by_contra hne
      have horth := (isOrthogonalSet_iff_fourierZeroSet ν Γ).mp
        (IsSpectralPair.isOrthogonalSet hνΓ) γ₁.1 γ₁.2 γ₂.1 γ₂.2 (fun h ↦ hne (Subtype.ext h))
      rw [mem_fourierZeroSet_iff, hdiff] at horth
      have h1 := hν_norm_t (t₁.1 - t₂.1) (T.sub_mem t₁.2 t₂.2)
      rw [horth, norm_zero] at h1
      norm_num at h1
    subst hγ
    have ht : t₁ = t₂ := Subtype.ext (add_left_cancel heq)
    subst ht
    rfl
  let e : (Γ × T) ≃ Set.image2 (· + ·) Γ (T : Set (EuclideanSpace ℝ (Fin d))) :=
    Equiv.ofBijective
      (fun p ↦ ⟨p.1.1 + p.2.1, Set.mem_image2_of_mem p.1.2 p.2.2⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       by rintro ⟨_, γ, hγ, t, ht, rfl⟩; exact ⟨⟨⟨γ, hγ⟩, ⟨t, ht⟩⟩, rfl⟩⟩
  rw [lem2_2_ii]
  intro ξ
  rw [spectralSum_def, ← e.tsum_eq]
  let f : Γ → T → ℝ := fun γ t ↦
    ‖fourierMeasure μ (ξ + γ.1 + t.1)‖ ^ 2 * ‖fourierMeasure ν (ξ + γ.1)‖ ^ 2
  have hcongr : (fun p : Γ × T ↦ ‖fourierMeasure (μ ∗ ν) (ξ + (e p).1)‖ ^ 2) =
      Function.uncurry f := by
    ext ⟨γ, t⟩
    change ‖fourierMeasure (μ ∗ ν) (ξ + (γ.1 + t.1))‖ ^ 2 =
      ‖fourierMeasure μ (ξ + γ.1 + t.1)‖ ^ 2 * ‖fourierMeasure ν (ξ + γ.1)‖ ^ 2
    rw [show ξ + (γ.1 + t.1) = (ξ + γ.1) + t.1 by abel, fourierMeasure_conv, norm_mul,
      mul_pow, hν_shift (ξ + γ.1) t.1 t.2, norm_mul, norm_expChar, one_mul]
  have hf_row : ∀ γ : Γ, Summable (f γ) ∧ (∑' t : T, f γ t) = ‖fourierMeasure ν (ξ + γ.1)‖ ^ 2 := by
    intro γ
    have hμ_row := (lem2_2_i μ (T : Set (EuclideanSpace ℝ (Fin d)))).mp
      (IsSpectralPair.isOrthogonalSet hμT) (ξ + γ.1)
    have hμ_one := ((lem2_2_ii μ (T : Set (EuclideanSpace ℝ (Fin d)))).mp hμT) (ξ + γ.1)
    refine ⟨hμ_row.1.mul_right _, ?_⟩
    rw [tsum_mul_right]
    change spectralSum μ (T : Set (EuclideanSpace ℝ (Fin d))) (ξ + γ.1) *
      ‖fourierMeasure ν (ξ + γ.1)‖ ^ 2 = _
    rw [hμ_one, one_mul]
  have hcongr_sum : (fun γ : Γ ↦ ∑' t : T, f γ t) =
      fun γ : Γ ↦ ‖fourierMeasure ν (ξ + γ.1)‖ ^ 2 := funext fun γ ↦ (hf_row γ).2
  have hprod_summ : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
      ⟨fun γ ↦ (hf_row γ).1,
       by rw [hcongr_sum]; exact ((lem2_2_i ν Γ).mp (IsSpectralPair.isOrthogonalSet hνΓ) ξ).1⟩
  rw [hcongr, hprod_summ.tsum_prod]
  have huncurry : (fun γ : Γ ↦ ∑' t : T, Function.uncurry f (γ, t)) =
      fun γ : Γ ↦ ‖fourierMeasure ν (ξ + γ.1)‖ ^ 2 := hcongr_sum
  rw [huncurry, ← spectralSum_def]
  exact ((lem2_2_ii ν Γ).mp hνΓ) ξ

/-- **Theorem 2.4 (equivalence)**: Under
$\mathcal{Z}(\widehat{\mu}) \cup \{0\} = T$, the convolution $\mu * \nu$ is spectral if and only
if $T$ is a spectrum of $\mu$, $\nu$ is spectral, and $\mathrm{supp}\,\nu \subset a + T^\perp$
for some $a \in \mathbb{R}^d$. -/
theorem thm2_4_iff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (hZ : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d)))) :
    IsSpectralMeasure (μ ∗ ν) ↔
      IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d))) ∧ IsSpectralMeasure ν ∧
      ∃ a : EuclideanSpace ℝ (Fin d),
        ν.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨fun ⟨_, hΛ⟩ ↦ let ⟨h1, h2, h3, _, _, _⟩ := thm2_4_necessity μ hsupp ν T hZ hΛ; ⟨h1, h2, h3⟩,
   fun ⟨hμT, ⟨_, hνΓ⟩, ha⟩ ↦ ⟨_, thm2_4_add_spectrum μ ν T hμT ha hνΓ⟩⟩
/-- **Theorem 1.1**: Combined main convolution characterization, spectrum
block structure, and additive spectrum reconstruction. -/
theorem thm1_1 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (T : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (hZ : fourierZeroSet μ ∪ {0} = (T : Set (EuclideanSpace ℝ (Fin d)))) :
    (IsSpectralMeasure (μ ∗ ν) ↔
      IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d))) ∧ IsSpectralMeasure ν ∧
      ∃ a : EuclideanSpace ℝ (Fin d),
        ν.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsSpectralPair (μ ∗ ν) Λ →
      (∀ c : EuclideanSpace ℝ (Fin d),
        (Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
        Λ ∩ (c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) =
          c +ᵥ (T : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (let I := {q : EuclideanSpace ℝ (Fin d) ⧸ T | ∃ l ∈ Λ, QuotientAddGroup.mk l = q}
       let B : I → Set (EuclideanSpace ℝ (Fin d)) :=
         fun q ↦ Λ ∩ (QuotientAddGroup.mk ⁻¹' {q.1})
       ∀ f : ∀ q : I, B q, IsSpectralPair ν (Set.range fun q : I ↦ (f q).1))) ∧
    ((IsSpectralPair μ (T : Set (EuclideanSpace ℝ (Fin d))) ∧ IsSpectralMeasure ν ∧
      ∃ a : EuclideanSpace ℝ (Fin d),
        ν.support ⊆ a +ᵥ (annihilatorSubgroup T : Set (EuclideanSpace ℝ (Fin d)))) →
      ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), IsSpectralPair ν Γ →
        IsSpectralPair (μ ∗ ν) (Set.image2 (· + ·) Γ (T : Set (EuclideanSpace ℝ (Fin d))))) :=
  ⟨thm2_4_iff μ hsupp ν T hZ,
   fun _ hΛ ↦ let ⟨h1, h2, _⟩ := thm2_4_spectrum_structure μ hsupp ν T hZ hΛ; ⟨h1, h2⟩,
   fun ⟨hμT, _, ha⟩ _ hνΓ ↦ thm2_4_add_spectrum μ ν T hμT ha hνΓ⟩
end Theorem24
/-! ### Corollaries 2.5 and 2.6: Block-partition criterion and factor spectrality -/
section Corollaries25And26

/-- **Corollary 2.5**: Let $\Lambda = \bigcup_{i \in I} B_i$ be a nonempty
set partitioned into nonempty blocks such that each $B_i$ is orthogonal for $\mu$ and every
transversal is orthogonal for $\nu$. Then $\Lambda$ is a spectrum of $\mu * \nu$ if and only if
each $B_i$ is a spectrum of $\mu$ and every transversal is a spectrum of $\nu$; in this case,
$|\widehat{\nu}(\xi + \lambda)|^2$ is constant along each block $B_i$. -/
theorem cor2_5 {d : ℕ} {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hΛ_ne : Λ.Nonempty)
    (B : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hB_union : (⋃ i, B i) = Λ)
    (hB_disj : Pairwise (Disjoint on B))
    (hB_ne : ∀ i, (B i).Nonempty)
    (hB_orth_μ : ∀ i, IsOrthogonalSet μ (B i))
    (hB_orth_ν : ∀ f : ∀ i, B i, IsOrthogonalSet ν (Set.range fun i ↦ (f i).1)) :
    (IsSpectralPair (μ ∗ ν) Λ ↔
      (∀ i, IsSpectralPair μ (B i)) ∧
      (∀ f : ∀ i, B i, IsSpectralPair ν (Set.range fun i ↦ (f i).1))) ∧
    (IsSpectralPair (μ ∗ ν) Λ →
      ∀ i : ι, ∀ l₁ ∈ B i, ∀ l₂ ∈ B i, ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖fourierMeasure ν (ξ + l₁)‖ ^ 2 = ‖fourierMeasure ν (ξ + l₂)‖ ^ 2) := by
  refine ⟨⟨fun hΛ ↦ ?_, fun ⟨hμ_spec, hν_spec⟩ ↦ ?_⟩, fun hΛ ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ :=
      block_decomposition_of_isSpectralPair_conv μ hsupp ν hΛ B hB_union hB_disj hB_ne
        hB_orth_μ hB_orth_ν
    exact ⟨h1, h2⟩
  · classical
    obtain ⟨x₀, hx₀⟩ := hΛ_ne
    obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hB_union.symm ▸ hx₀)
    have : Nonempty ι := ⟨i₀⟩
    let f₀ : ∀ i : ι, B i := fun i ↦ ⟨(hB_ne i).choose, (hB_ne i).choose_spec⟩
    let e₀ : ι ≃ Set.range (fun j : ι ↦ (f₀ j).1) :=
      Equiv.ofInjective _ (injective_transversal_of_pairwise_disjoint hB_disj f₀)
    rw [lem2_2_ii]
    intro ξ
    have hs₀ : Summable (fun j : ι ↦ ‖fourierMeasure ν (ξ + (f₀ j).1)‖ ^ 2) :=
      e₀.summable_iff.mpr
        (((lem2_2_i ν _).mp (IsSpectralPair.isOrthogonalSet (hν_spec f₀)) ξ).1)
    have hsum₀ : (∑' j : ι, ‖fourierMeasure ν (ξ + (f₀ j).1)‖ ^ 2) = 1 :=
      (Equiv.tsum_eq e₀
        (fun x : Set.range (fun j : ι ↦ (f₀ j).1) ↦ ‖fourierMeasure ν (ξ + x.1)‖ ^ 2)).trans
        (((lem2_2_ii ν _).mp (hν_spec f₀)) ξ)
    have heq_block : ∀ i : ι, ∀ l ∈ B i,
        ‖fourierMeasure ν (ξ + l)‖ ^ 2 = ‖fourierMeasure ν (ξ + (f₀ i).1)‖ ^ 2 := by
      intro i l hl
      let fl : ∀ j : ι, B j := Function.update f₀ i ⟨l, hl⟩
      let el : ι ≃ Set.range (fun j : ι ↦ (fl j).1) :=
        Equiv.ofInjective _ (injective_transversal_of_pairwise_disjoint hB_disj fl)
      have hsl : Summable (fun j : ι ↦ ‖fourierMeasure ν (ξ + (fl j).1)‖ ^ 2) :=
        el.summable_iff.mpr
          (((lem2_2_i ν _).mp (IsSpectralPair.isOrthogonalSet (hν_spec fl)) ξ).1)
      have hsuml : (∑' j : ι, ‖fourierMeasure ν (ξ + (fl j).1)‖ ^ 2) = 1 :=
        (Equiv.tsum_eq el
          (fun x : Set.range (fun j : ι ↦ (fl j).1) ↦ ‖fourierMeasure ν (ξ + x.1)‖ ^ 2)).trans
          (((lem2_2_ii ν _).mp (hν_spec fl)) ξ)
      have hsplit₀ := hs₀.tsum_eq_add_tsum_ite i
      have hsplitl := hsl.tsum_eq_add_tsum_ite i
      have htail : (∑' j : ι, if j = i then 0 else ‖fourierMeasure ν (ξ + (fl j).1)‖ ^ 2) =
          ∑' j : ι, if j = i then 0 else ‖fourierMeasure ν (ξ + (f₀ j).1)‖ ^ 2 :=
        tsum_congr fun j ↦ by
          split_ifs with hji
          · rfl
          · simp [fl, Function.update_of_ne hji]
      rw [show (fl i).1 = l by simp [fl], htail] at hsplitl
      linarith
    let e := sigmaBlocksEquivUnion hB_union hB_disj
    have hrow : ∀ i : ι,
        Summable (fun l : B i ↦ ‖fourierMeasure (μ ∗ ν) (ξ + l.1)‖ ^ 2) ∧
        (∑' l : B i, ‖fourierMeasure (μ ∗ ν) (ξ + l.1)‖ ^ 2) =
          ‖fourierMeasure ν (ξ + (f₀ i).1)‖ ^ 2 := by
      intro i
      have hcongr : (fun l : B i ↦ ‖fourierMeasure (μ ∗ ν) (ξ + l.1)‖ ^ 2) =
          fun l : B i ↦
            ‖fourierMeasure μ (ξ + l.1)‖ ^ 2 * ‖fourierMeasure ν (ξ + (f₀ i).1)‖ ^ 2 := by
        ext l; rw [fourierMeasure_conv, norm_mul, mul_pow, heq_block i l.1 l.2]
      rw [hcongr]
      have hμ_i := (lem2_2_i μ (B i)).mp (IsSpectralPair.isOrthogonalSet (hμ_spec i)) ξ
      have hμ_one := ((lem2_2_ii μ (B i)).mp (hμ_spec i)) ξ
      refine ⟨hμ_i.1.mul_right _, ?_⟩
      rw [tsum_mul_right, ← spectralSum_def, hμ_one, one_mul]
    have hcongr_row : (fun i : ι ↦ ∑' l : B i, ‖fourierMeasure (μ ∗ ν) (ξ + l.1)‖ ^ 2) =
        fun i : ι ↦ ‖fourierMeasure ν (ξ + (f₀ i).1)‖ ^ 2 := funext fun i ↦ (hrow i).2
    have hsigma_summ :
        Summable (fun p : Σ i : ι, B i ↦ ‖fourierMeasure (μ ∗ ν) (ξ + p.2.1)‖ ^ 2) :=
      (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
        ⟨fun i ↦ (hrow i).1, by rw [hcongr_row]; exact hs₀⟩
    rw [spectralSum_def]
    refine (Equiv.tsum_eq e (fun x : Λ ↦ ‖fourierMeasure (μ ∗ ν) (ξ + x.1)‖ ^ 2)).symm.trans ?_
    exact (hsigma_summ.tsum_sigma' (fun _ ↦ hsigma_summ.comp_injective sigma_mk_injective)).trans
      (by rw [hcongr_row, hsum₀])
  · obtain ⟨_, _, h3⟩ :=
      block_decomposition_of_isSpectralPair_conv μ hsupp ν hΛ B hB_union hB_disj hB_ne
        hB_orth_μ hB_orth_ν
    exact h3

/-- **Corollary 2.6 (Eq. (2.6))**: Let $\mu$ be compactly
supported and $\nu$ be a Borel probability measure on $\mathbb{R}^d$. Put $\eta = \mu * \nu$ and
$D = \mathcal{Z}(\widehat{\mu}) \setminus \mathcal{Z}(\widehat{\nu})$. If
$(D - D) \cap \mathcal{Z}(\widehat{\eta}) \subset D$ and $\eta$ is spectral, then both $\mu$ and
$\nu$ are spectral. -/
theorem cor2_6 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hD : let η := μ ∗ ν
      let D := fourierZeroSet μ \ fourierZeroSet ν
      ∀ α ∈ D, ∀ β ∈ D, α - β ∈ fourierZeroSet η → α - β ∈ D)
    (hη : IsSpectralMeasure (μ ∗ ν)) :
    IsSpectralMeasure μ ∧ IsSpectralMeasure ν := by
  obtain ⟨Λ, hΛ⟩ := hη
  have hΛ_ne : Λ.Nonempty := nonempty_of_isSpectralPair hΛ
  let D : Set (EuclideanSpace ℝ (Fin d)) := fourierZeroSet μ \ fourierZeroSet ν
  have hD_neg : ∀ x ∈ D, -x ∈ D := fun x hx ↦
    ⟨neg_mem_fourierZeroSet_iff.mpr hx.1, fun hneg ↦ hx.2 (neg_mem_fourierZeroSet_iff.mp hneg)⟩
  let r : Λ → Λ → Prop := fun l₁ l₂ ↦ l₁ = l₂ ∨ l₁.1 - l₂.1 ∈ D
  have hr_equiv : Equivalence r :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro l₁ l₂ (rfl | hd)
        · exact Or.inl rfl
        · exact Or.inr (by rw [show l₂.1 - l₁.1 = -(l₁.1 - l₂.1) by abel]; exact hD_neg _ hd)
      trans := by
        rintro l₁ l₂ l₃ (rfl | hd12) h23
        · exact h23
        · rcases h23 with rfl | hd23
          · exact Or.inr hd12
          · by_cases h13 : l₁ = l₃
            · exact Or.inl h13
            · right
              have hd32 : l₃.1 - l₂.1 ∈ D := by
                rw [show l₃.1 - l₂.1 = -(l₂.1 - l₃.1) by abel]; exact hD_neg _ hd23
              have horth := (isOrthogonalSet_iff_fourierZeroSet (μ ∗ ν) Λ).mp
                (IsSpectralPair.isOrthogonalSet hΛ) l₃.1 l₃.2 l₁.1 l₁.2
                (fun h ↦ h13 (Subtype.ext h.symm))
              have hsub : (l₁.1 - l₂.1) - (l₃.1 - l₂.1) = l₁.1 - l₃.1 := by abel
              rw [← hsub] at horth; rw [← hsub]
              exact hD (l₁.1 - l₂.1) hd12 (l₃.1 - l₂.1) hd32 horth }
  let s : Setoid Λ := ⟨r, hr_equiv⟩
  let B : Quotient s → Set (EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ {x : EuclideanSpace ℝ (Fin d) | ∃ hx : x ∈ Λ, Quotient.mk s ⟨x, hx⟩ = q}
  have hB_ne : ∀ q : Quotient s, (B q).Nonempty := fun q ↦
    Quotient.inductionOn q fun l ↦ ⟨l.1, l.2, rfl⟩
  have hB_disj : Pairwise (Disjoint on B) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, hq₁⟩ ⟨_, hq₂⟩ ↦ hne (hq₁.symm.trans hq₂)
  have hB_union : (⋃ q : Quotient s, B q) = Λ := by
    ext x; simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨Quotient.mk s ⟨x, hx⟩, hx, rfl⟩⟩
  have hB_orth_μ : ∀ q : Quotient s, IsOrthogonalSet μ (B q) := fun q ↦
    (isOrthogonalSet_iff_fourierZeroSet μ (B q)).mpr fun l₁ ⟨hl₁, hq₁⟩ l₂ ⟨hl₂, hq₂⟩ hne ↦ by
      rcases Quotient.exact (hq₂.trans hq₁.symm) with heq | hd
      · exact absurd (congrArg Subtype.val heq).symm hne
      · exact hd.1
  have hB_orth_ν : ∀ f : ∀ q : Quotient s, B q,
      IsOrthogonalSet ν (Set.range fun q : Quotient s ↦ (f q).1) := fun f ↦
    (isOrthogonalSet_iff_fourierZeroSet ν _).mpr <| by
      rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
      obtain ⟨hf₁Λ, hfq₁⟩ := (f q₁).2
      obtain ⟨hf₂Λ, hfq₂⟩ := (f q₂).2
      have hnot_D : (f q₂).1 - (f q₁).1 ∉ D := fun hd ↦ hne (congrArg (fun q : Quotient s ↦ (f q).1)
        (hfq₁.symm.trans ((Quotient.sound (Or.inr hd)).symm.trans hfq₂)))
      have horth_η := (isOrthogonalSet_iff_fourierZeroSet (μ ∗ ν) Λ).mp
        (IsSpectralPair.isOrthogonalSet hΛ) (f q₁).1 hf₁Λ (f q₂).1 hf₂Λ hne
      rw [mem_fourierZeroSet_iff, fourierMeasure_conv] at horth_η
      rw [mem_fourierZeroSet_iff]
      rcases mul_eq_zero.mp horth_η with hμ0 | hν0
      · by_contra hν_ne; exact hnot_D ⟨hμ0, hν_ne⟩
      · exact hν0
  obtain ⟨hμ_blocks, hν_transv⟩ :=
    ((cor2_5 μ hsupp ν Λ hΛ_ne B hB_union hB_disj hB_ne hB_orth_μ hB_orth_ν).1).mp hΛ
  obtain ⟨x₀, hx₀⟩ := hΛ_ne
  have : Nonempty (∀ q : Quotient s, B q) :=
    ⟨fun q ↦ ⟨(hB_ne q).choose, (hB_ne q).choose_spec⟩⟩
  exact ⟨⟨B (Quotient.mk s ⟨x₀, hx₀⟩), hμ_blocks _⟩,
    ⟨_, hν_transv (Classical.arbitrary (∀ q : Quotient s, B q))⟩⟩

end Corollaries25And26

end Papers.arxiv_2610_33987
