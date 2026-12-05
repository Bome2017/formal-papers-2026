/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Ruei Lin, "Metric Rigidity in Anchored
   Sobolev Spaces on Intervals", arXiv:2607.27646v1, https://arxiv.org/abs/2607.27646. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.27646/README.md.
-/

public import PaperLib.Analysis.Normed.PositiveSphere.LpComplex
public import Papers.arxiv_2607_27646.AtomicLp

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Order-Isomorphism Structure and Coordinate Representation

This module formalizes the map characterizations and structural representation theorems of Section 2
of `arXiv:2607.27646v1` (*Metric Rigidity in Anchored Sobolev Spaces on Intervals*, Min-Ruei Lin):

1. **Definition 2.1 (`isPhaseIsometry_anchoredSobolev_iff`, `isNormAdditiveMap_anchoredSobolev_iff`,
   `isComplexLinearIsometricOrderIso_anchoredSobolev_iff`)**: characterization of phase-isometries,
   norm-additive maps, and complex-linear isometric order isomorphisms on positive unit spheres
   and anchored Sobolev spaces.
2. **Remark 2.4 (`linfty_starAlgEquiv_iff_isComplexLinearIsometricOrderIso`)**: equivalence between
   `$*$-isomorphisms` and complex-linear isometric order isomorphisms on $L^\infty$ spaces.
3. **Lemma 2.5 (`atomPermutation_of_isOrderIso`, `apply_inl_eq_of_isOrderIso`,
   `restrictAtomless_of_isOrderIso`)**: every complex-linear isometric order isomorphism
   $\widetilde{\Phi} : L^p(\mu_1) \to L^p(\mu_2)$ uniquely induces a permutation
   $\pi \in \mathfrak{S}_k$ of the atomic coordinates and a complex-linear isometric order
   isomorphism $\Lambda : L^p(\Omega_1) \to L^p(\Omega_2)$ on the atomless interval part.
4. **Theorem 2.6 (`unique_complexLinearIsometricOrderIso_of_eqOn_positiveUnitSphere`,
   `anchoredSobolev_isOrderIso_representation`)**: uniqueness of complex-linear isometric order
   isomorphisms agreeing on $S(W^{k,p}(\Omega_1))^+$ and their explicit Taylor + iterated-integral
   coordinate representation in terms of $\pi$ and $\Lambda$.

## Main declarations

* `Papers.«arxiv-2607.27646».isPhaseIsometry_anchoredSobolev_iff`
* `Papers.«arxiv-2607.27646».isNormAdditiveMap_anchoredSobolev_iff`
* `Papers.«arxiv-2607.27646».isComplexLinearIsometricOrderIso_anchoredSobolev_iff`
* `Papers.«arxiv-2607.27646».linfty_starAlgEquiv_iff_isComplexLinearIsometricOrderIso`
* `Papers.«arxiv-2607.27646».atomPermutation_of_isOrderIso`
* `Papers.«arxiv-2607.27646».apply_inl_eq_of_isOrderIso`
* `Papers.«arxiv-2607.27646».restrictAtomless_of_isOrderIso`
* `Papers.«arxiv-2607.27646».unique_complexLinearIsometricOrderIso_of_eqOn_positiveUnitSphere`
* `Papers.«arxiv-2607.27646».anchoredSobolev_isOrderIso_representation`

## Source correspondence

* `METRIC_RIGIDITY_IN_ANCHORED_SOBOLEV_SPACES_ON_INTERVALS.tex`
  (`arXiv:2607.27646v1`): `\label{dfn:2.1}`, `\label{rmk:2.4}`, `\label{lem:2.5}`,
  `\label{thm:2.6}`.
-/

public section

open MeasureTheory Set TauCeti
open scoped ComplexOrder ENNReal

namespace Papers.arxiv_2607_27646

section Helpers

theorem apply_inl_eq_of_ae_eq {k : ℕ} {a b : ℝ} {p : ℝ≥0∞}
    {α : Type*} [NormedAddCommGroup α] {u : Lp α p (augmentedMeasure k a b)}
    {g : Fin k ⊕ ℝ → α} (h : (u : Fin k ⊕ ℝ → α) =ᵐ[augmentedMeasure k a b] g) (i : Fin k) :
    u (Sum.inl i) = g (Sum.inl i) := by
  have h' : ∀ᵐ x ∂augmentedMeasure k a b, u x = g x := h
  rw [ae_iff (μ := augmentedMeasure k a b)] at h'
  have hnm : Sum.inl i ∉ {x | ¬u x = g x} := by
    intro hm
    have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
    rw [augmentedMeasure_singleton_inl, h'] at hle
    exact not_le_of_gt zero_lt_one hle
  simpa using hnm

private lemma apply_inl_nonneg_of_nonneg {k : ℕ} {a b : ℝ} {p : ℝ≥0∞}
    {α : Type*} [NormedAddCommGroup α] [PartialOrder α] {u : Lp α p (augmentedMeasure k a b)}
    (hu : 0 ≤ u) (i : Fin k) :
    0 ≤ u (Sum.inl i) := by
  rw [← Lp.coeFn_nonneg] at hu
  have h' : ∀ᵐ x ∂augmentedMeasure k a b, (0 : α) ≤ u x := hu
  rw [ae_iff (μ := augmentedMeasure k a b)] at h'
  have hnm : Sum.inl i ∉ {x | ¬(0 : α) ≤ u x} := by
    intro hm
    have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
    rw [augmentedMeasure_singleton_inl, h'] at hle
    exact not_le_of_gt zero_lt_one hle
  simpa using hnm

private lemma apply_inl_le_of_le {k : ℕ} {a b : ℝ} {p : ℝ≥0∞}
    {α : Type*} [NormedAddCommGroup α] [PartialOrder α] {u v : Lp α p (augmentedMeasure k a b)}
    (huv : u ≤ v) (i : Fin k) :
    u (Sum.inl i) ≤ v (Sum.inl i) := by
  rw [← Lp.coeFn_le] at huv
  have h' : ∀ᵐ x ∂augmentedMeasure k a b, u x ≤ v x := huv
  rw [ae_iff (μ := augmentedMeasure k a b)] at h'
  have hnm : Sum.inl i ∉ {x | ¬u x ≤ v x} := by
    intro hm
    have hle := measure_mono (μ := augmentedMeasure k a b) (Set.singleton_subset_iff.mpr hm)
    rw [augmentedMeasure_singleton_inl, h'] at hle
    exact not_le_of_gt zero_lt_one hle
  simpa using hnm

/-- Restriction of an element of `Lp ℂ p (augmentedMeasure k a b)` to the continuous part
`(a, b)`. -/
noncomputable def pullbackInrComplexLp (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (w : Lp ℂ p (augmentedMeasure k a b)) :
    Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ)) :=
  have hlt : MemLp (⇑w ∘ Sum.inr) p (volume.restrict (intervalOpen a b : Set ℝ)) := by
    change eLpNorm (⇑w ∘ Sum.inr) p (volume.restrict (intervalOpen a b : Set ℝ)) < ⊤
    rw [← MeasurableEmbedding.eLpNorm_map_measure MeasurableEmbedding.inr]
    exact lt_of_le_of_lt (eLpNorm_le_add_measure_left w _ _) (Lp.memLp w)
  MemLp.toLp (⇑w ∘ Sum.inr) hlt

theorem coeFn_pullbackInrComplexLp (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (w : Lp ℂ p (augmentedMeasure k a b)) :
    (pullbackInrComplexLp k a b p w : ℝ → ℂ) =ᵐ[volume.restrict (intervalOpen a b : Set ℝ)]
      fun x ↦ w (Sum.inr x) := by
  unfold pullbackInrComplexLp
  exact MemLp.coeFn_toLp _

theorem pullbackInrComplexLp_add (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (w₁ w₂ : Lp ℂ p (augmentedMeasure k a b)) :
    pullbackInrComplexLp k a b p (w₁ + w₂) =
      pullbackInrComplexLp k a b p w₁ + pullbackInrComplexLp k a b p w₂ := by
  ext1
  have hadd := (ae_add_measure_iff.mp (Lp.coeFn_add w₁ w₂)).2
  rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hadd
  filter_upwards [coeFn_pullbackInrComplexLp k a b p (w₁ + w₂),
    Lp.coeFn_add (pullbackInrComplexLp k a b p w₁) (pullbackInrComplexLp k a b p w₂),
    coeFn_pullbackInrComplexLp k a b p w₁, coeFn_pullbackInrComplexLp k a b p w₂, hadd]
    with x h1 h2 h3 h4 ha
  rw [h1, h2, Pi.add_apply, h3, h4, ha, Pi.add_apply]

theorem pullbackInrComplexLp_smul (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    (c : ℂ) (w : Lp ℂ p (augmentedMeasure k a b)) :
    pullbackInrComplexLp k a b p (c • w) = c • pullbackInrComplexLp k a b p w := by
  ext1
  have hsm := (ae_add_measure_iff.mp (Lp.coeFn_smul c w)).2
  rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsm
  filter_upwards [coeFn_pullbackInrComplexLp k a b p (c • w),
    Lp.coeFn_smul c (pullbackInrComplexLp k a b p w),
    coeFn_pullbackInrComplexLp k a b p w, hsm]
    with x h1 h2 h3 hs
  rw [h1, h2, Pi.smul_apply, h3, hs, Pi.smul_apply]

private lemma pullbackInrComplexLp_nonneg (k : ℕ) (a b : ℝ) (p : ℝ≥0∞)
    {w : Lp ℂ p (augmentedMeasure k a b)} (hw : 0 ≤ w) :
    0 ≤ pullbackInrComplexLp k a b p w := by
  rw [← Lp.coeFn_nonneg] at hw ⊢
  have hinr := (ae_add_measure_iff.mp hw).2
  rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hinr
  filter_upwards [coeFn_pullbackInrComplexLp k a b p w, hinr] with x h1 h2
  change (0 : ℂ) ≤ (pullbackInrComplexLp k a b p w) x
  rw [h1]
  exact h2

theorem contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero
    (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {w : Lp ℂ p (augmentedMeasure k a b)} (hw : ∀ j : Fin k, w (Sum.inl j) = 0) :
    contCoord k a b p (pullbackInrComplexLp k a b p w) = w := by
  ext1
  let φ₁ : Fin k ⊕ ℝ → ℂ := ⇑(contCoord k a b p (pullbackInrComplexLp k a b p w))
  let φ₂ : Fin k ⊕ ℝ → ℂ := ⇑w
  change φ₁ =ᵐ[augmentedMeasure k a b] φ₂
  rw [augmentedMeasure_def]
  refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
  · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
    refine Filter.Eventually.of_forall fun j ↦ ?_
    change (contCoord k a b p (pullbackInrComplexLp k a b p w)) (Sum.inl j) = w (Sum.inl j)
    rw [contCoord_apply_inl, hw j]
  · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
    filter_upwards [contCoord_ae_inr k a b p (pullbackInrComplexLp k a b p w),
      coeFn_pullbackInrComplexLp k a b p w] with x h1 h2
    change (contCoord k a b p (pullbackInrComplexLp k a b p w)) (Sum.inr x) = w (Sum.inr x)
    rw [h1]
    exact h2

private lemma pullbackInrComplexLp_contCoord (k : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume.restrict (intervalOpen a b : Set ℝ))) :
    pullbackInrComplexLp k a b p (contCoord k a b p g) = g := by
  ext1
  filter_upwards [coeFn_pullbackInrComplexLp k a b p (contCoord k a b p g),
    contCoord_ae_inr k a b p g] with x h1 h2
  rw [h1, h2]

end Helpers

section MapCharacterizations

variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
  {hab₁ : a₁ < b₁} {hab₂ : a₂ < b₂} {hx₁ : x₁ ∈ Set.Ioo a₁ b₁} {hx₂ : x₂ ∈ Set.Ioo a₂ b₂}

/-- A map between positive unit spheres of anchored Sobolev spaces is a phase-isometry iff it
preserves `{‖f - α • g‖ | α ∈ 𝕋}` for all `f, g` in the positive unit sphere. -/
theorem isPhaseIsometry_anchoredSobolev_iff
    (T : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)) :
    NormedSpace.IsPhaseIsometry T ↔
      ∀ f g : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
        {r : ℝ | ∃ α : Circle, ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) -
            (α : ℂ) • (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ = r} =
          {r : ℝ | ∃ α : Circle, ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) -
            (α : ℂ) • (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ = r} :=
  NormedSpace.isPhaseIsometry_iff T

/-- A map between positive unit spheres of anchored Sobolev spaces is norm-additive iff
`‖φ f + φ g‖ = ‖f + g‖` for all `f, g` in the positive unit sphere. -/
theorem isNormAdditiveMap_anchoredSobolev_iff
    (φ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)) :
    NormedSpace.IsNormAdditiveMap φ ↔
      ∀ f g : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
        ‖(φ f : AnchoredSobolev k₂ p hab₂ hx₂) + (φ g : AnchoredSobolev k₂ p hab₂ hx₂)‖ =
          ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) + (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ :=
  NormedSpace.isNormAdditiveMap_iff φ

/-- A complex-linear surjective isometry `Φ` between anchored Sobolev spaces is a complex-linear
isometric order isomorphism iff `Φ` and `Φ.symm` map the respective positive cones onto each
other. -/
theorem isComplexLinearIsometricOrderIso_anchoredSobolev_iff
    (Φ : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂) :
    NormedSpace.IsComplexLinearIsometricOrderIso Φ ↔
      Φ '' {f : AnchoredSobolev k₁ p hab₁ hx₁ | 0 ≤ f} =
        {g : AnchoredSobolev k₂ p hab₂ hx₂ | 0 ≤ g} ∧
      Φ.symm '' {g : AnchoredSobolev k₂ p hab₂ hx₂ | 0 ≤ g} =
        {f : AnchoredSobolev k₁ p hab₁ hx₁ | 0 ≤ f} :=
  ⟨fun hΦ ↦ ⟨hΦ.image_cone_eq, hΦ.symm.image_cone_eq⟩,
    fun ⟨h1, _⟩ ↦ NormedSpace.IsComplexLinearIsometricOrderIso.of_image_cone_eq h1⟩

end MapCharacterizations

section LinftyStarEquivalence

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β}

/-- A map `Φ : Lp ℂ ∞ μ₁ ≃ₗᵢ[ℂ] Lp ℂ ∞ μ₂` is a complex-linear isometric order isomorphism if and
only if it agrees with a `C*`-algebra `$*$-isomorphism`. -/
theorem linfty_starAlgEquiv_iff_isComplexLinearIsometricOrderIso
    (Φ : Lp ℂ ∞ μ₁ ≃ₗᵢ[ℂ] Lp ℂ ∞ μ₂) :
    NormedSpace.IsComplexLinearIsometricOrderIso Φ ↔
      ∃ e : Lp ℂ ∞ μ₁ ≃⋆ₐ[ℂ] Lp ℂ ∞ μ₂, ∀ f : Lp ℂ ∞ μ₁, e f = Φ f := by
  refine ⟨fun hΦ ↦ ⟨Lp.starAlgEquivOfIsComplexLinearIsometricOrderIso Φ hΦ, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  have horder := Lp.isComplexLinearIsometricOrderIso_of_starAlgEquiv e
  intro f
  have h1 : Φ f = e f := (he f).symm
  rw [h1]
  exact horder f

end LinftyStarEquivalence

section AugmentedLpDecomposition

variable (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (a₁ b₁ a₂ b₂ : ℝ)

private lemma exists_preimage_atomCoord
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) (j : Fin k) :
    ∃ i : Fin k, Φ.symm (atomCoord k a₂ b₂ p j) = atomCoord k a₁ b₁ p i := by
  have hj := (isNormOneLatticeAtom_augmentedLp_iff k a₂ b₂ p (atomCoord k a₂ b₂ p j)).mpr ⟨j, rfl⟩
  have hsym_sph : Φ.symm (atomCoord k a₂ b₂ p j) ∈
      NormedSpace.positiveUnitSphere (Lp ℂ p (augmentedMeasure k a₁ b₁)) := by
    rw [NormedSpace.mem_positiveUnitSphere_iff, Φ.symm.norm_map, hΦ.symm]
    exact hj.1
  have hzero : hΦ.symm.orderIso 0 = 0 := by
    change Φ.symm 0 = 0
    exact map_zero Φ.symm
  have hsym_atom : Order.IsLatticeAtom (Φ.symm (atomCoord k a₂ b₂ p j)) := by
    simpa only [NormedSpace.IsComplexLinearIsometricOrderIso.orderIso_apply] using
      hj.2.map_of_orderIso hΦ.symm.orderIso hzero (fun r x ↦ Φ.symm.map_smul r x)
  exact (isNormOneLatticeAtom_augmentedLp_iff k a₁ b₁ p _).mp ⟨hsym_sph, hsym_atom⟩

/-- Every complex-linear isometric order isomorphism
`Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂)` induces a
permutation `π : Equiv.Perm (Fin k)` satisfying
`Φ (atomCoord k a₁ b₁ p (π j)) = atomCoord k a₂ b₂ p j`. -/
noncomputable def atomPermutation_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    Equiv.Perm (Fin k) := by
  let f : Fin k → Fin k :=
    fun j ↦ Classical.choose (exists_preimage_atomCoord k p a₁ b₁ a₂ b₂ Φ hΦ j)
  have hf_spec : ∀ j : Fin k, Φ (atomCoord k a₁ b₁ p (f j)) = atomCoord k a₂ b₂ p j := fun j ↦ by
    have h := Classical.choose_spec (exists_preimage_atomCoord k p a₁ b₁ a₂ b₂ Φ hΦ j)
    have h' := congrArg Φ h
    rw [Φ.apply_symm_apply] at h'
    exact h'.symm
  have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ by
    have heq : atomCoord k a₂ b₂ p j₁ = atomCoord k a₂ b₂ p j₂ := by
      rw [← hf_spec j₁, ← hf_spec j₂, hj]
    have hval := congrArg (fun u : Lp ℂ p (augmentedMeasure k a₂ b₂) ↦ u (Sum.inl j₁)) heq
    rw [atomCoord_apply_inl, atomCoord_apply_inl] at hval
    simp only [↓reduceIte] at hval
    by_contra hne
    simp only [hne, ↓reduceIte, one_ne_zero] at hval
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

theorem atomPermutation_of_isOrderIso_spec
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) (j : Fin k) :
    Φ (atomCoord k a₁ b₁ p (atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ j)) =
      atomCoord k a₂ b₂ p j := by
  dsimp [atomPermutation_of_isOrderIso]
  have h := Classical.choose_spec (exists_preimage_atomCoord k p a₁ b₁ a₂ b₂ Φ hΦ j)
  have h' := congrArg Φ h
  rw [Φ.apply_symm_apply] at h'
  exact h'.symm

theorem atomPermutation_unique_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) (π' : Equiv.Perm (Fin k))
    (hπ' : ∀ j : Fin k, Φ (atomCoord k a₁ b₁ p (π' j)) = atomCoord k a₂ b₂ p j) :
    π' = atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ := by
  refine Equiv.ext fun j ↦ ?_
  have heq : Φ (atomCoord k a₁ b₁ p (π' j)) =
      Φ (atomCoord k a₁ b₁ p (atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ j)) :=
    (hπ' j).trans (atomPermutation_of_isOrderIso_spec k p a₁ b₁ a₂ b₂ Φ hΦ j).symm
  have hat : atomCoord k a₁ b₁ p (π' j) =
      atomCoord k a₁ b₁ p (atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ j) :=
    Φ.injective heq
  have hval := congrArg (fun u : Lp ℂ p (augmentedMeasure k a₁ b₁) ↦ u (Sum.inl (π' j))) hat
  rw [atomCoord_apply_inl, atomCoord_apply_inl] at hval
  simp only [↓reduceIte] at hval
  by_contra hne
  simp only [hne, ↓reduceIte, one_ne_zero] at hval

private lemma apply_inl_eq_zero_of_isOrderIso_of_nonneg
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ)
    {w : Lp ℂ p (augmentedMeasure k a₁ b₁)} (hw0 : 0 ≤ w)
    (hw_inl : ∀ i : Fin k, w (Sum.inl i) = 0) (j : Fin k) :
    (Φ w) (Sum.inl j) = 0 := by
  have hΦw0 : 0 ≤ Φ w := (hΦ w).mpr hw0
  have hval0 : (0 : ℂ) ≤ (Φ w) (Sum.inl j) := apply_inl_nonneg_of_nonneg hΦw0 j
  let c : ℝ := ((Φ w) (Sum.inl j)).re
  have hc_nonneg : 0 ≤ c := (Complex.nonneg_iff.mp hval0).1
  have him_zero : ((Φ w) (Sum.inl j)).im = 0 := (Complex.nonneg_iff.mp hval0).2.symm
  by_contra hne
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hc_nonneg fun hc0 ↦ hne ?_
    apply Complex.ext
    · exact hc0.symm
    · exact him_zero
  let π := atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ
  have hle_rhs : c • atomCoord k a₂ b₂ p j ≤ Φ w := by
    rw [← Lp.coeFn_le]
    let φ₁ : Fin k ⊕ ℝ → ℂ := ⇑(c • atomCoord k a₂ b₂ p j)
    let φ₂ : Fin k ⊕ ℝ → ℂ := ⇑(Φ w)
    change φ₁ ≤ᵐ[augmentedMeasure k a₂ b₂] φ₂
    rw [augmentedMeasure_def]
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inl]
      refine Filter.Eventually.of_forall fun j' ↦ ?_
      change (c • atomCoord k a₂ b₂ p j) (Sum.inl j') ≤ (Φ w) (Sum.inl j')
      have hsc : (c • atomCoord k a₂ b₂ p j) (Sum.inl j') =
          (c • (atomCoord k a₂ b₂ p j : Fin k ⊕ ℝ → ℂ)) (Sum.inl j') :=
        apply_inl_eq_of_ae_eq (Lp.coeFn_smul c (atomCoord k a₂ b₂ p j)) j'
      rw [hsc, Pi.smul_apply, atomCoord_apply_inl]
      by_cases hj' : j' = j
      · subst hj'
        simp only [↓reduceIte, Complex.real_smul, mul_one]
        have hceq : ((Φ w) (Sum.inl j')) = (c : ℂ) := by
          apply Complex.ext <;> simp [c, him_zero]
        rw [hceq]
      · simp only [hj', ↓reduceIte, smul_zero]
        exact apply_inl_nonneg_of_nonneg hΦw0 j'
    · rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr]
      have hΦw_inr := (ae_add_measure_iff.mp ((Lp.coeFn_nonneg (f := Φ w)).mpr hΦw0)).2
      have hsc_inr := (ae_add_measure_iff.mp (Lp.coeFn_smul c (atomCoord k a₂ b₂ p j))).2
      have hat_inr := (ae_add_measure_iff.mp (coeFn_atomCoord k a₂ b₂ p j)).2
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hΦw_inr hsc_inr hat_inr
      filter_upwards [hΦw_inr, hsc_inr, hat_inr] with x hx1 hx2 hx3
      change (c • atomCoord k a₂ b₂ p j) (Sum.inr x) ≤ (Φ w) (Sum.inr x)
      rw [hx2, Pi.smul_apply, hx3, Set.indicator_of_notMem (by simp), smul_zero]
      exact hx1
  have hle_lhs : c • atomCoord k a₁ b₁ p (π j) ≤ w := by
    have hstep := (hΦ.symm.le_iff (c • atomCoord k a₂ b₂ p j) (Φ w)).mpr hle_rhs
    rw [← IsScalarTower.algebraMap_smul ℂ c, Φ.symm.map_smul, IsScalarTower.algebraMap_smul,
      Φ.symm_apply_apply] at hstep
    have hπj : Φ.symm (atomCoord k a₂ b₂ p j) = atomCoord k a₁ b₁ p (π j) := by
      apply Φ.injective
      rw [Φ.apply_symm_apply, atomPermutation_of_isOrderIso_spec]
    rwa [hπj] at hstep
  have hle_pt := apply_inl_le_of_le hle_lhs (π j)
  have hsc_lhs : (c • atomCoord k a₁ b₁ p (π j)) (Sum.inl (π j)) = (c : ℂ) := by
    have hsc := apply_inl_eq_of_ae_eq (Lp.coeFn_smul c (atomCoord k a₁ b₁ p (π j))) (π j)
    rw [hsc, Pi.smul_apply, atomCoord_apply_inl]
    simp only [↓reduceIte, Complex.real_smul, mul_one]
  rw [hsc_lhs, hw_inl (π j)] at hle_pt
  have hle_re := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle_pt)).1
  simp only [zero_sub, Complex.neg_re, Complex.ofReal_re, Right.nonneg_neg_iff] at hle_re
  exact not_le_of_gt hc_pos hle_re

private lemma apply_inl_eq_zero_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ)
    {v : Lp ℂ p (augmentedMeasure k a₁ b₁)} (hv_inl : ∀ i : Fin k, v (Sum.inl i) = 0)
    (j : Fin k) :
    (Φ v) (Sum.inl j) = 0 := by
  have hre_inl : ∀ i : Fin k, (Lp.reCLM ℂ p _ v) (Sum.inl i) = 0 := fun i ↦ by
    rw [apply_inl_eq_of_ae_eq (Lp.coeFn_reCLM v) i, hv_inl i, map_zero]
  have him_inl : ∀ i : Fin k, (Lp.imCLM ℂ p _ v) (Sum.inl i) = 0 := fun i ↦ by
    rw [apply_inl_eq_of_ae_eq (Lp.coeFn_imCLM v) i, hv_inl i, map_zero]
  have hreal_vanish : ∀ u : Lp ℝ p (augmentedMeasure k a₁ b₁),
      (∀ i : Fin k, u (Sum.inl i) = 0) →
        (Φ (Lp.ofRealLI ℂ p _ u)) (Sum.inl j) = 0 := fun u hu_inl ↦ by
    let up : Lp ℝ p (augmentedMeasure k a₁ b₁) := u ⊔ 0
    let un : Lp ℝ p (augmentedMeasure k a₁ b₁) := (-u) ⊔ 0
    have hup_inl : ∀ i : Fin k, (Lp.ofRealLI ℂ p _ up) (Sum.inl i) = 0 := fun i ↦ by
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_ofRealLI (𝕜 := ℂ) up) i,
        apply_inl_eq_of_ae_eq (Lp.coeFn_sup u 0) i, Pi.sup_apply,
        apply_inl_eq_of_ae_eq (Lp.coeFn_zero ℝ p _) i, Pi.zero_apply, hu_inl i, max_self]
      simp
    have hun_inl : ∀ i : Fin k, (Lp.ofRealLI ℂ p _ un) (Sum.inl i) = 0 := fun i ↦ by
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_ofRealLI (𝕜 := ℂ) un) i,
        apply_inl_eq_of_ae_eq (Lp.coeFn_sup (-u) 0) i, Pi.sup_apply,
        apply_inl_eq_of_ae_eq (Lp.coeFn_neg u) i, Pi.neg_apply,
        apply_inl_eq_of_ae_eq (Lp.coeFn_zero ℝ p _) i, Pi.zero_apply, hu_inl i, neg_zero,
        max_self]
      simp
    have hu_eq : u = up - un := by
      ext1
      filter_upwards [Lp.coeFn_sub up un, Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
        Lp.coeFn_zero ℝ p _, Lp.coeFn_neg u] with x hs h1 h2 h0 hneg
      rw [hs, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0,
        Pi.zero_apply]
      rcases le_total 0 (u x) with hux | hux
      · rw [max_eq_left hux, max_eq_right (neg_nonpos.mpr hux), sub_zero]
      · rw [max_eq_right hux, max_eq_left (neg_nonneg.mpr hux), zero_sub, neg_neg]
    have hmap_sub :
        Φ (Lp.ofRealLI ℂ p _ u) = Φ (Lp.ofRealLI ℂ p _ up) - Φ (Lp.ofRealLI ℂ p _ un) := by
      rw [hu_eq, map_sub, map_sub]
    rw [apply_inl_eq_of_ae_eq (hmap_sub ▸ Lp.coeFn_sub _ _) j]
    have h1 : (Φ (Lp.ofRealLI ℂ p _ up)) (Sum.inl j) = 0 :=
      apply_inl_eq_zero_of_isOrderIso_of_nonneg k p a₁ b₁ a₂ b₂ Φ hΦ
        (Lp.ofRealLI_nonneg_iff.mpr le_sup_right) hup_inl j
    have h2 : (Φ (Lp.ofRealLI ℂ p _ un)) (Sum.inl j) = 0 :=
      apply_inl_eq_zero_of_isOrderIso_of_nonneg k p a₁ b₁ a₂ b₂ Φ hΦ
        (Lp.ofRealLI_nonneg_iff.mpr le_sup_right) hun_inl j
    rw [Pi.sub_apply, h1, h2, sub_zero]
  have hv_decomp : Φ v =
      Φ (Lp.ofRealLI ℂ p _ (Lp.reCLM ℂ p _ v)) +
        Complex.I • Φ (Lp.ofRealLI ℂ p _ (Lp.imCLM ℂ p _ v)) := by
    conv_lhs => rw [Lp.eq_ofReal_add_I_smul_ofReal v]
    rw [map_add, Φ.map_smul]
  rw [apply_inl_eq_of_ae_eq (hv_decomp ▸ Lp.coeFn_add _ _) j]
  have h1 := hreal_vanish (Lp.reCLM ℂ p _ v) hre_inl
  have h2 := hreal_vanish (Lp.imCLM ℂ p _ v) him_inl
  rw [Pi.add_apply,
    apply_inl_eq_of_ae_eq
      (Lp.coeFn_smul Complex.I (Φ (Lp.ofRealLI ℂ p _ (Lp.imCLM ℂ p _ v)))) j,
    Pi.smul_apply, h1, h2, smul_zero, add_zero]

/-- For every `u : Lp ℂ p (augmentedMeasure k a₁ b₁)` and `j : Fin k`,
`(Φ u) (Sum.inl j) = u (Sum.inl (π j))`. -/
theorem apply_inl_eq_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ)
    (u : Lp ℂ p (augmentedMeasure k a₁ b₁)) (j : Fin k) :
    (Φ u) (Sum.inl j) = u (Sum.inl (atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ j)) := by
  let π := atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ
  let u_atom : Lp ℂ p (augmentedMeasure k a₁ b₁) :=
    ∑ i : Fin k, u (Sum.inl i) • atomCoord k a₁ b₁ p i
  let u_rest : Lp ℂ p (augmentedMeasure k a₁ b₁) := u - u_atom
  have hsum_eval : ∀ (n m : ℕ) (c d : ℝ) (g : Fin n → Lp ℂ p (augmentedMeasure m c d)) (i : Fin m),
      (∑ r : Fin n, g r) (Sum.inl i) = ∑ r : Fin n, g r (Sum.inl i) := by
    intro n m c d g i
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_zero ℂ p _) i, Pi.zero_apply]
    | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
        apply_inl_eq_of_ae_eq (Lp.coeFn_add _ _) i, Pi.add_apply, ih]
  have hu_rest_inl : ∀ i : Fin k, u_rest (Sum.inl i) = 0 := fun i ↦ by
    change (u - u_atom) (Sum.inl i) = 0
    rw [apply_inl_eq_of_ae_eq (Lp.coeFn_sub u u_atom) i, Pi.sub_apply, hsum_eval]
    have hterm : ∀ r : Fin k,
        (u (Sum.inl r) • atomCoord k a₁ b₁ p r) (Sum.inl i) =
          if r = i then u (Sum.inl i) else 0 := fun r ↦ by
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_smul _ _) i, Pi.smul_apply, atomCoord_apply_inl,
        smul_eq_mul]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri, Ne.symm hri]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  have hΦu : Φ u = ∑ i : Fin k, u (Sum.inl i) • Φ (atomCoord k a₁ b₁ p i) + Φ u_rest := by
    have hu_eq : u = u_atom + u_rest := by simp [u_rest]
    conv_lhs => rw [hu_eq, map_add, map_sum]
    simp only [Φ.map_smul]
  rw [apply_inl_eq_of_ae_eq (hΦu ▸ Lp.coeFn_add _ _) j]
  have h2 := apply_inl_eq_zero_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ hu_rest_inl j
  rw [Pi.add_apply, hsum_eval, h2, add_zero]
  have hterm2 : ∀ i : Fin k,
      (u (Sum.inl i) • Φ (atomCoord k a₁ b₁ p i)) (Sum.inl j) =
        if i = π j then u (Sum.inl (π j)) else 0 := fun i ↦ by
    have hπ_eq : Φ (atomCoord k a₁ b₁ p i) = atomCoord k a₂ b₂ p (π.symm i) := by
      have h := atomPermutation_of_isOrderIso_spec k p a₁ b₁ a₂ b₂ Φ hΦ (π.symm i)
      dsimp [π] at h ⊢
      simpa only [Equiv.apply_symm_apply] using h
    rw [hπ_eq, apply_inl_eq_of_ae_eq (Lp.coeFn_smul _ _) j, Pi.smul_apply, atomCoord_apply_inl,
      smul_eq_mul]
    by_cases hip : i = π j
    · subst hip
      simp
    · have hne : j ≠ π.symm i := fun h ↦ hip (by rw [h, Equiv.apply_symm_apply])
      simp [hne, hip]
  simp only [hterm2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Every complex-linear isometric order isomorphism
`Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂)` restricts to a
unique complex-linear isometric order isomorphism
`Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
  Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ))`
such that `Φ (contCoord k a₁ b₁ p g) = contCoord k a₂ b₂ p (Λ g)`. -/
noncomputable def restrictAtomless_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)) where
  toFun g := pullbackInrComplexLp k a₂ b₂ p (Φ (contCoord k a₁ b₁ p g))
  invFun h := pullbackInrComplexLp k a₁ b₁ p (Φ.symm (contCoord k a₂ b₂ p h))
  map_add' g₁ g₂ := by
    rw [map_add, map_add, pullbackInrComplexLp_add]
  map_smul' c g := by
    rw [map_smul, Φ.map_smul, pullbackInrComplexLp_smul, RingHom.id_apply]
  left_inv g := by
    dsimp only
    have hvan : ∀ j : Fin k, (Φ (contCoord k a₁ b₁ p g)) (Sum.inl j) = 0 := fun j ↦ by
      rw [apply_inl_eq_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ, contCoord_apply_inl]
    rw [contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero k a₂ b₂ p hvan,
      Φ.symm_apply_apply, pullbackInrComplexLp_contCoord]
  right_inv h := by
    dsimp only
    have hvan : ∀ j : Fin k, (Φ.symm (contCoord k a₂ b₂ p h)) (Sum.inl j) = 0 := fun j ↦ by
      rw [apply_inl_eq_of_isOrderIso k p a₂ b₂ a₁ b₁ Φ.symm hΦ.symm, contCoord_apply_inl]
    rw [contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero k a₁ b₁ p hvan,
      Φ.apply_symm_apply, pullbackInrComplexLp_contCoord]
  norm_map' g := by
    have hvan : ∀ j : Fin k, (Φ (contCoord k a₁ b₁ p g)) (Sum.inl j) = 0 := fun j ↦ by
      rw [apply_inl_eq_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ, contCoord_apply_inl]
    calc ‖pullbackInrComplexLp k a₂ b₂ p (Φ (contCoord k a₁ b₁ p g))‖
      _ = ‖contCoord k a₂ b₂ p (pullbackInrComplexLp k a₂ b₂ p (Φ (contCoord k a₁ b₁ p g)))‖ :=
        ((contCoord k a₂ b₂ p).norm_map _).symm
      _ = ‖Φ (contCoord k a₁ b₁ p g)‖ := by
        rw [contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero k a₂ b₂ p hvan]
      _ = ‖contCoord k a₁ b₁ p g‖ := Φ.norm_map _
      _ = ‖g‖ := (contCoord k a₁ b₁ p).norm_map g

theorem apply_contCoord_eq_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ)
    (g : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ))) :
    Φ (contCoord k a₁ b₁ p g) =
      contCoord k a₂ b₂ p (restrictAtomless_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ g) := by
  have hvan : ∀ j : Fin k, (Φ (contCoord k a₁ b₁ p g)) (Sum.inl j) = 0 := fun j ↦ by
    rw [apply_inl_eq_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ, contCoord_apply_inl]
  exact (contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero k a₂ b₂ p hvan).symm

theorem restrictAtomless_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    NormedSpace.IsComplexLinearIsometricOrderIso
      (restrictAtomless_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ) := fun g ↦ by
  rw [← contCoord_nonneg_iff k a₂ b₂ p, ← apply_contCoord_eq_of_isOrderIso, hΦ,
    contCoord_nonneg_iff k a₁ b₁ p]

theorem restrictAtomless_unique_of_isOrderIso
    (Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂))
    (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ)
    (Λ' : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) →ₗ[ℂ]
      Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)))
    (hΛ' : ∀ g, Φ (contCoord k a₁ b₁ p g) = contCoord k a₂ b₂ p (Λ' g)) :
    ∀ g, Λ' g = restrictAtomless_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ g := fun g ↦ by
  apply (contCoord k a₂ b₂ p).injective
  rw [← hΛ' g, apply_contCoord_eq_of_isOrderIso]

end AugmentedLpDecomposition

section OrderIsoRepresentation

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
  {hab₁ : a₁ < b₁} {hab₂ : a₂ < b₂} {hx₁ : x₁ ∈ Set.Ioo a₁ b₁} {hx₂ : x₂ ∈ Set.Ioo a₂ b₂}

/-- Two complex-linear isometric order isomorphisms between anchored Sobolev spaces that agree on
`NormedSpace.positiveUnitSphere` are equal everywhere. -/
theorem unique_complexLinearIsometricOrderIso_of_eqOn_positiveUnitSphere
    (Δ₁ Δ₂ : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂)
    (h : ∀ f ∈ NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁), Δ₁ f = Δ₂ f) :
    Δ₁ = Δ₂ := by
  let J₁ := anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab₂ hx₂
  let Φ₁ : Lp ℂ p (augmentedMeasure k a₁ b₁) →ₗ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂) :=
    (J₁.symm.trans (Δ₁.trans J₂)).toLinearMap
  let Φ₂ : Lp ℂ p (augmentedMeasure k a₁ b₁) →ₗ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂) :=
    (J₁.symm.trans (Δ₂.trans J₂)).toLinearMap
  have hΦ_eq : Φ₁ = Φ₂ := Lp.eq_of_eqOn_positiveUnitSphere Φ₁ Φ₂ fun u hu ↦ by
    have hf_mem : J₁.symm u ∈ NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁) := by
      rw [NormedSpace.mem_positiveUnitSphere_iff, J₁.symm.norm_map, hJ₁.symm]
      exact hu
    change J₂ (Δ₁ (J₁.symm u)) = J₂ (Δ₂ (J₁.symm u))
    rw [h _ hf_mem]
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  have hval := congrArg (fun T ↦ T (J₁ f)) hΦ_eq
  change J₂ (Δ₁ (J₁.symm (J₁ f))) = J₂ (Δ₂ (J₁.symm (J₁ f))) at hval
  rw [J₁.symm_apply_apply] at hval
  exact J₂.injective hval

/-- Every complex-linear isometric order isomorphism
`Δ : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂` is uniquely represented by a
permutation `π : Equiv.Perm (Fin k)` and a complex-linear isometric order isomorphism
`Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
  Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ))`
such that `(Δ f).derivAt j = f.derivAt (π j)`, `(Δ f).topDeriv = Λ f.topDeriv`, and `Δ f` admits the
exact Taylor and iterated-integral formula on `(a₂, b₂)`. -/
theorem anchoredSobolev_isOrderIso_representation
    (Δ : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂)
    (hΔ : NormedSpace.IsComplexLinearIsometricOrderIso Δ) :
    ∃ (π : Equiv.Perm (Fin k))
      (Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
        Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ))),
      NormedSpace.IsComplexLinearIsometricOrderIso Λ ∧
      (∀ f : AnchoredSobolev k p hab₁ hx₁, ∀ j : Fin k, (Δ f).derivAt j = f.derivAt (π j)) ∧
      (∀ f : AnchoredSobolev k p hab₁ hx₁, (Δ f).topDeriv = Λ f.topDeriv) ∧
      (∀ f : AnchoredSobolev k p hab₁ hx₁,
        ((Wkp.value k (Δ f).re : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
          fun x ↦ ∑ j : Fin k, (f.derivAt (π j)).re *
              ((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ)) +
            iteratedIntegral x₂ k (Lp.reCLM ℂ p _ (Λ f.topDeriv)) x) ∧
        ((Wkp.value k (Δ f).im : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
          fun x ↦ ∑ j : Fin k, (f.derivAt (π j)).im *
              ((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ)) +
            iteratedIntegral x₂ k (Lp.imCLM ℂ p _ (Λ f.topDeriv)) x)) := by
  let J₁ := anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab₂ hx₂
  let Φ : Lp ℂ p (augmentedMeasure k a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k a₂ b₂) :=
    J₁.symm.trans (Δ.trans J₂)
  have hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ := hJ₁.symm.trans (hΔ.trans hJ₂)
  let π := atomPermutation_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ
  let Λ := restrictAtomless_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ
  have hΛ : NormedSpace.IsComplexLinearIsometricOrderIso Λ :=
    restrictAtomless_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ
  have hpts : ∀ (f : AnchoredSobolev k p hab₁ hx₁) (j : Fin k), (Δ f).derivAt j = f.derivAt (π j) :=
    fun f j ↦ by
      have h1 : (J₂ (Δ f)) (Sum.inl j) = (Δ f).derivAt j := toLpLinear_apply_inl k hab₂ hx₂ (Δ f) j
      have h2 : (J₁ f) (Sum.inl (π j)) = f.derivAt (π j) :=
        toLpLinear_apply_inl k hab₁ hx₁ f (π j)
      have h3 : Φ (J₁ f) = J₂ (Δ f) := by
        dsimp [Φ]
        rw [J₁.symm_apply_apply]
      rw [← h1, ← h3, apply_inl_eq_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ, h2]
  have htop : ∀ f : AnchoredSobolev k p hab₁ hx₁, (Δ f).topDeriv = Λ f.topDeriv := fun f ↦ by
    apply (contCoord k a₂ b₂ p).injective
    rw [← apply_contCoord_eq_of_isOrderIso k p a₁ b₁ a₂ b₂ Φ hΦ]
    have hΦ_sum : ∀ i : Fin k,
        Φ (f.derivAt i • atomCoord k a₁ b₁ p i) =
          (Δ f).derivAt (π.symm i) • atomCoord k a₂ b₂ p (π.symm i) := fun i ↦ by
      have hπ_eq : Φ (atomCoord k a₁ b₁ p i) = atomCoord k a₂ b₂ p (π.symm i) := by
        have h := atomPermutation_of_isOrderIso_spec k p a₁ b₁ a₂ b₂ Φ hΦ (π.symm i)
        dsimp [π] at h ⊢
        simpa only [Equiv.apply_symm_apply] using h
      rw [Φ.map_smul, hπ_eq, hpts f (π.symm i), Equiv.apply_symm_apply]
    have hJ₂Δ : J₂ (Δ f) = Φ (J₁ f) := by
      dsimp [Φ]
      rw [J₁.symm_apply_apply]
    have hJ₁_exp : Φ (J₁ f) =
        ∑ i : Fin k, Φ (f.derivAt i • atomCoord k a₁ b₁ p i) +
          Φ (contCoord k a₁ b₁ p f.topDeriv) := by
      rw [anchoredSobolevToLpEquiv_apply, toLpLinear_apply, map_add, map_sum]
    have hJ₂_exp : J₂ (Δ f) =
        ∑ j : Fin k, (Δ f).derivAt j • atomCoord k a₂ b₂ p j +
          contCoord k a₂ b₂ p (Δ f).topDeriv := by
      rw [anchoredSobolevToLpEquiv_apply, toLpLinear_apply]
    have hsum_reindex : ∑ i : Fin k, Φ (f.derivAt i • atomCoord k a₁ b₁ p i) =
        ∑ j : Fin k, (Δ f).derivAt j • atomCoord k a₂ b₂ p j := by
      simp only [hΦ_sum]
      exact Equiv.sum_comp π.symm
        (fun j : Fin k ↦ (Δ f).derivAt j • atomCoord k a₂ b₂ p j)
    have heq_sum := hJ₂_exp.symm.trans (hJ₂Δ.trans hJ₁_exp)
    rw [hsum_reindex] at heq_sum
    exact add_left_cancel heq_sum
  refine ⟨π, Λ, hΛ, hpts, htop, fun f ↦ ?_⟩
  obtain ⟨u_poly_re, hpoly_re_pts, hpoly_re_top, hpoly_re_ae⟩ :=
    exists_wkp_taylorPoly (p := p) hab₂ (Ioo_subset_Icc_self hx₂) k
      (fun j : Fin k ↦ (f.derivAt (π j)).re)
  obtain ⟨u_poly_im, hpoly_im_pts, hpoly_im_top, hpoly_im_ae⟩ :=
    exists_wkp_taylorPoly (p := p) hab₂ (Ioo_subset_Icc_self hx₂) k
      (fun j : Fin k ↦ (f.derivAt (π j)).im)
  obtain ⟨u_int_re, hint_re_pts, hint_re_top, hint_re_ae⟩ :=
    exists_wkp_iteratedIntegral (p := p) hab₂ hx₂ k (Lp.reCLM ℂ p _ (Λ f.topDeriv))
  obtain ⟨u_int_im, hint_im_pts, hint_im_top, hint_im_ae⟩ :=
    exists_wkp_iteratedIntegral (p := p) hab₂ hx₂ k (Lp.imCLM ℂ p _ (Λ f.topDeriv))
  let f_rep : AnchoredSobolev k p hab₂ hx₂ := ⟨u_poly_re + u_int_re, u_poly_im + u_int_im⟩
  have hf_eq : Δ f = f_rep := by
    apply AnchoredSobolev.eq_of_derivAt_eq_of_topDeriv_eq
    · intro j
      apply Complex.ext
      · rw [hpts f j]
        change (f.derivAt (π j)).re = realDerivAt x₂ j.1 j.2 (u_poly_re + u_int_re)
        rw [realDerivAt_add hab₂ (Ioo_subset_Icc_self hx₂), hpoly_re_pts j.1 j.2,
          hint_re_pts j.1 j.2, add_zero]
      · rw [hpts f j]
        change (f.derivAt (π j)).im = realDerivAt x₂ j.1 j.2 (u_poly_im + u_int_im)
        rw [realDerivAt_add hab₂ (Ioo_subset_Icc_self hx₂), hpoly_im_pts j.1 j.2,
          hint_im_pts j.1 j.2, add_zero]
    · rw [htop f, AnchoredSobolev.topDeriv_def]
      change Λ f.topDeriv =
        Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl (u_poly_re + u_int_re)) +
          Complex.I • Lp.ofRealLI ℂ p _ (realWeakDerivLp k le_rfl (u_poly_im + u_int_im))
      rw [realWeakDerivLp_add, realWeakDerivLp_add, hpoly_re_top, hpoly_im_top,
        hint_re_top, hint_im_top, zero_add, zero_add,
        ← Lp.eq_ofReal_add_I_smul_ofReal (Λ f.topDeriv)]
  rw [hf_eq]
  refine ⟨?_, ?_⟩
  · have hadd_re : (Wkp.value k (u_poly_re + u_int_re) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
        (Wkp.value k u_poly_re : ℝ → ℝ) + (Wkp.value k u_int_re : ℝ → ℝ) := by
      rw [Wkp.value_add, ← coe_intervalOpen]
      exact Lp.coeFn_add _ _
    filter_upwards [hadd_re, hpoly_re_ae, hint_re_ae] with x h1 h2 h3
    change (Wkp.value k (u_poly_re + u_int_re)) x = _
    rw [h1, Pi.add_apply, h2, h3, taylorPoly_apply]
  · have hadd_im : (Wkp.value k (u_poly_im + u_int_im) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
        (Wkp.value k u_poly_im : ℝ → ℝ) + (Wkp.value k u_int_im : ℝ → ℝ) := by
      rw [Wkp.value_add, ← coe_intervalOpen]
      exact Lp.coeFn_add _ _
    filter_upwards [hadd_im, hpoly_im_ae, hint_im_ae] with x h1 h2 h3
    change (Wkp.value k (u_poly_im + u_int_im)) x = _
    rw [h1, Pi.add_apply, h2, h3, taylorPoly_apply]

end OrderIsoRepresentation

end Papers.arxiv_2607_27646
