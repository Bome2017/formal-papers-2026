module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.Defs
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Papers.arxiv_2610_04136.EvenPowerDesign

/-!
# Rotated Spherical Design Blocks and Generic Moduli

Formalization of Section 4 (Theorem 1.6(i)–(ii), Lemma 4.1, and the block-spanning, generic
rotation, connected-component block recovery, similarity-orbit decomposition, and relative
orientation finiteness results; see `DesignModuliDimension` for the Hausdorff moduli quotient and
covering-dimension proof of Theorem 1.6(iii)) of `arXiv:2610.04136v1` (*Continuous Families of
Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.span_range_eq_top_of_isWeightedSphericalDesign_two`,
  `Papers.arxiv_2610_04136.weightedBlockIsometries`,
  `Papers.arxiv_2610_04136.finite_weightedBlockIsometries`.
* `Papers.arxiv_2610_04136.internalDistanceSet`,
  `Papers.arxiv_2610_04136.genericRotationSet`,
  `Papers.arxiv_2610_04136.isOpen_genericRotationSet`,
  `Papers.arxiv_2610_04136.dense_genericRotationSet`,
  `Papers.arxiv_2610_04136.internalDistanceGraph`,
  `Papers.arxiv_2610_04136.blockRecovery_of_mem_genericRotationSet`.
* `Papers.arxiv_2610_04136.genericRotatedDesign_similarity_decomposition`,
  `Papers.arxiv_2610_04136.genericRelativeRotationSet`,
  `Papers.arxiv_2610_04136.finite_relativeRotation_fiber`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{thm:generic-rotated-design-moduli}` (parts (i)–(ii)) and
  `\label{lem:generic-block-recovery}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

/-! ### 1. Spanning property and finiteness of block symmetries -/

section BlockSpanAndSymmetries

/-- Every weighted spherical $k$-design with $k \ge 2$ spans the ambient Euclidean space $V$. -/
theorem span_range_eq_top_of_isWeightedSphericalDesign_two {N k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (hk : 2 ≤ k) (hdes : IsWeightedSphericalDesign R k m q) :
    Submodule.span ℝ (Set.range q) = ⊤ := by
  rcases isWeightedSphericalDesign_iff.mp hdes with ⟨hR, hM, _, hq, _⟩
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp [totalMass_def] at hM
  have hd_pos : 0 < Module.finrank ℝ V := by
    by_contra hd0
    have hsub : Subsingleton V := (Module.finrank_zero_iff (R := ℝ) (M := V)).mp (by omega)
    have hn0 := hq ⟨0, hN_pos⟩
    rw [Subsingleton.elim (q ⟨0, hN_pos⟩) 0, norm_zero] at hn0; linarith
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro u hu; rw [Submodule.mem_bot]
  have hinner0 : ∀ i : Fin N, ⟪u, q i⟫ = 0 := fun i ↦
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hu
  have hmom := weightedDesign_second_moment hk hdes u u
  simp_rw [hinner0, mul_zero, Finset.sum_const_zero, mul_zero] at hmom
  have hcp : 0 < R ^ 2 / (Module.finrank ℝ V : ℝ) := by positivity
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hmom.symm).resolve_left hcp.ne')

/-- The set $\mathrm{Iso}(X_1, X_2)$ of orthogonal transformations $B \in O(V)$ mapping a
weighted block $(m_1, q_1)$ onto a weighted block $(m_2, q_2)$ via a mass-preserving bijection. -/
def weightedBlockIsometries {N₁ N₂ : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m₁ : Fin N₁ → ℝ) (q₁ : Fin N₁ → V)
    (m₂ : Fin N₂ → ℝ) (q₂ : Fin N₂ → V) : Set (V ≃ₗᵢ[ℝ] V) :=
  {B : V ≃ₗᵢ[ℝ] V | ∃ π : Fin N₁ ≃ Fin N₂,
    (∀ i : Fin N₁, m₂ (π i) = m₁ i) ∧ ∀ i : Fin N₁, B (q₁ i) = q₂ (π i)}

theorem weightedBlockIsometries_def {N₁ N₂ : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m₁ : Fin N₁ → ℝ) (q₁ : Fin N₁ → V)
    (m₂ : Fin N₂ → ℝ) (q₂ : Fin N₂ → V) :
    weightedBlockIsometries m₁ q₁ m₂ q₂ =
      {B : V ≃ₗᵢ[ℝ] V | ∃ π : Fin N₁ ≃ Fin N₂,
        (∀ i : Fin N₁, m₂ (π i) = m₁ i) ∧ ∀ i : Fin N₁, B (q₁ i) = q₂ (π i)} := by
  rfl

@[grind =]
theorem mem_weightedBlockIsometries_iff {N₁ N₂ : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {m₁ : Fin N₁ → ℝ} {q₁ : Fin N₁ → V}
    {m₂ : Fin N₂ → ℝ} {q₂ : Fin N₂ → V} {B : V ≃ₗᵢ[ℝ] V} :
    B ∈ weightedBlockIsometries m₁ q₁ m₂ q₂ ↔
      ∃ π : Fin N₁ ≃ Fin N₂,
        (∀ i : Fin N₁, m₂ (π i) = m₁ i) ∧ ∀ i : Fin N₁, B (q₁ i) = q₂ (π i) := by
  rfl

/-- Whenever $(m_1, q_1)$ spans $V$, the set $\mathrm{Iso}(X_1, X_2)$ of inter-block
orthogonal isometries is finite. -/
theorem finite_weightedBlockIsometries {N₁ N₂ : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {m₁ : Fin N₁ → ℝ} {q₁ : Fin N₁ → V} (hspan : Submodule.span ℝ (Set.range q₁) = ⊤)
    (m₂ : Fin N₂ → ℝ) (q₂ : Fin N₂ → V) :
    (weightedBlockIsometries m₁ q₁ m₂ q₂).Finite := by
  classical
  obtain ⟨ι, hι_sub, hι_span, hι_ind⟩ := exists_linearIndependent ℝ (Set.range q₁)
  let b' : Module.Basis ι ℝ V :=
    Module.Basis.mk hι_ind (ge_of_eq (by rw [Subtype.range_coe]; exact hι_span.trans hspan))
  have hb'_mem (k : ι) : ∃ i : Fin N₁, q₁ i = b' k := by
    rw [Module.Basis.mk_apply]; exact hι_sub k.2
  let idx : ι → Fin N₁ := fun k ↦ (hb'_mem k).choose
  have hidx (k : ι) : q₁ (idx k) = b' k := (hb'_mem k).choose_spec
  by_cases hne : (weightedBlockIsometries m₁ q₁ m₂ q₂).Nonempty
  · obtain ⟨B₀, hB₀⟩ := hne
    let π₀ := (mem_weightedBlockIsometries_iff.mp hB₀).choose
    let Φ : (V ≃ₗᵢ[ℝ] V) → (ι → Fin N₂) := fun B k ↦
      if hB : B ∈ weightedBlockIsometries m₁ q₁ m₂ q₂ then
        (mem_weightedBlockIsometries_iff.mp hB).choose (idx k)
      else π₀ (idx k)
    have : Finite ι := ((Set.finite_range q₁).subset hι_sub).to_subtype
    refine Set.Finite.of_injOn (Set.mapsTo_univ Φ _) (fun B hB B' hB' hEq ↦ ?_) Set.finite_univ
    apply LinearIsometryEquiv.toLinearEquiv_injective; apply LinearEquiv.toLinearMap_injective
    refine b'.ext fun k ↦ ?_
    have hfk := congrFun hEq k; dsimp only [Φ] at hfk; split_ifs at hfk
    change B (b' k) = B' (b' k)
    rw [← hidx k, (mem_weightedBlockIsometries_iff.mp hB).choose_spec.2, hfk,
      ← (mem_weightedBlockIsometries_iff.mp hB').choose_spec.2]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

end BlockSpanAndSymmetries

/-! ### 2. Generic rotation set and connected-component block recovery (Lemma 4.1) -/

section GenericBlockRecovery

section SpecialOrthogonalHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Orthogonal transformation `V ≃ₗᵢ[ℝ] V` underlying an element of
`TauCeti.specialOrthogonalGroup V`. -/
def soToLinearIsometryEquiv [CompleteSpace V] (Q : TauCeti.specialOrthogonalGroup V) :
    V ≃ₗᵢ[ℝ] V :=
  Unitary.linearIsometryEquiv (Q : unitary (V →L[ℝ] V))

@[simp]
theorem soToLinearIsometryEquiv_one [CompleteSpace V] :
    soToLinearIsometryEquiv (1 : TauCeti.specialOrthogonalGroup V) =
      LinearIsometryEquiv.refl ℝ V :=
  map_one Unitary.linearIsometryEquiv

@[simp]
theorem soToLinearIsometryEquiv_mul [CompleteSpace V]
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V) :
    soToLinearIsometryEquiv (Q₁ * Q₂) =
      (soToLinearIsometryEquiv Q₂).trans (soToLinearIsometryEquiv Q₁) := by
  ext x
  change (Unitary.linearIsometryEquiv
    ((Q₁ : unitary (V →L[ℝ] V)) * (Q₂ : unitary (V →L[ℝ] V)))) x = _
  rw [map_mul]; rfl

@[simp]
theorem soToLinearIsometryEquiv_inv [CompleteSpace V] (Q : TauCeti.specialOrthogonalGroup V) :
    soToLinearIsometryEquiv Q⁻¹ = (soToLinearIsometryEquiv Q).symm := by
  ext x; change (Unitary.linearIsometryEquiv (Q : unitary (V →L[ℝ] V))⁻¹) x = _; rw [map_inv]; rfl

theorem soToLinearIsometryEquiv_injective [CompleteSpace V] :
    Function.Injective (soToLinearIsometryEquiv (V := V)) :=
  Unitary.linearIsometryEquiv.injective.comp Subtype.val_injective

theorem continuous_soToLinearIsometryEquiv_apply [CompleteSpace V] (x : V) :
    Continuous (fun Q : TauCeti.specialOrthogonalGroup V ↦ soToLinearIsometryEquiv Q x) :=
  (ContinuousLinearMap.apply ℝ V x).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- Construct an element of `TauCeti.specialOrthogonalGroup V` from an orthogonal
transformation `e : V ≃ₗᵢ[ℝ] V` of determinant `1`. -/
def linearIsometryEquivToSO [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] V)
    (hdet : (e.toLinearEquiv.toLinearMap).det = 1) : TauCeti.specialOrthogonalGroup V :=
  ⟨Unitary.linearIsometryEquiv.symm e, by rw [TauCeti.mem_specialOrthogonalGroup_iff]; exact hdet⟩

@[simp]
theorem soToLinearIsometryEquiv_linearIsometryEquivToSO [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] V)
    (hdet : (e.toLinearEquiv.toLinearMap).det = 1) :
    soToLinearIsometryEquiv (linearIsometryEquivToSO e hdet) = e :=
  Unitary.linearIsometryEquiv.apply_symm_apply e

theorem coe_soToLinearIsometryEquiv [CompleteSpace V] (Q : TauCeti.specialOrthogonalGroup V)
    (x : V) :
    soToLinearIsometryEquiv Q x = ((Q : unitary (V →L[ℝ] V)) : V →L[ℝ] V) x := by
  rfl

theorem coe_soToLinearIsometryEquiv_symm [CompleteSpace V] (Q : TauCeti.specialOrthogonalGroup V)
    (x : V) :
    (soToLinearIsometryEquiv Q).symm x =
      (star ((Q : unitary (V →L[ℝ] V)) : V →L[ℝ] V)) x := by
  rw [← soToLinearIsometryEquiv_inv, coe_soToLinearIsometryEquiv]
  rfl

theorem det_soToLinearIsometryEquiv [FiniteDimensional ℝ V]
    (Q : TauCeti.specialOrthogonalGroup V) :
    (soToLinearIsometryEquiv Q).toLinearEquiv.toLinearMap.det = 1 :=
  TauCeti.mem_specialOrthogonalGroup_iff.mp Q.2

theorem coe_linearIsometryEquivToSO [CompleteSpace V] (e : V ≃ₗᵢ[ℝ] V)
    (hdet : (e.toLinearEquiv.toLinearMap).det = 1) (x : V) :
    ((linearIsometryEquivToSO e hdet : unitary (V →L[ℝ] V)) : V →L[ℝ] V) x = e x := by
  rw [← coe_soToLinearIsometryEquiv, soToLinearIsometryEquiv_linearIsometryEquivToSO]

/-- Planar rotation linear map in the orthonormal plane spanned by `e₁, e₂`. -/
def planarRotationLM (e₁ e₂ : V) (t : ℝ) : V →ₗ[ℝ] V where
  toFun v :=
    v + ((Real.cos t - 1) * ⟪e₁, v⟫ - Real.sin t * ⟪e₂, v⟫) • e₁ +
      (Real.sin t * ⟪e₁, v⟫ + (Real.cos t - 1) * ⟪e₂, v⟫) • e₂
  map_add' u v := by simp only [inner_add_right]; module
  map_smul' c v := by simp only [inner_smul_right, RingHom.id_apply]; module

/-- Action of `planarRotationLM e₁ e₂ t` on `e₁`. -/
theorem planarRotationLM_apply_left {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (t : ℝ) : planarRotationLM e₁ e₂ t e₁ = Real.cos t • e₁ + Real.sin t • e₂ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  dsimp only [planarRotationLM, LinearMap.coe_mk, AddHom.coe_mk]; rw [h11, h21]; module

private lemma inner_planarRotationLM {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) (t : ℝ) (u v : V) :
    ⟪planarRotationLM e₁ e₂ t u, planarRotationLM e₁ e₂ t v⟫ = ⟪u, v⟫ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  dsimp only [planarRotationLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, h11, h22, horth, h21, real_inner_comm e₁ u,
    real_inner_comm e₂ u]
  linear_combination (⟪e₁, u⟫ * ⟪e₁, v⟫ + ⟪e₂, u⟫ * ⟪e₂, v⟫) * Real.cos_sq_add_sin_sq t

private noncomputable def planarRotationLI [FiniteDimensional ℝ V] {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (t : ℝ) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := planarRotationLM e₁ e₂ t
      norm_map' := fun v ↦ by
        have h := inner_planarRotationLM he₁ he₂ horth t v v
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h } rfl

private lemma continuous_planarRotationLI_toCLM [FiniteDimensional ℝ V] {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    Continuous (fun t : ℝ ↦
      (planarRotationLI he₁ he₂ horth t).toContinuousLinearEquiv.toContinuousLinearMap) := by
  refine continuous_clm_apply.mpr fun v ↦ ?_
  change Continuous (fun t : ℝ ↦ planarRotationLM e₁ e₂ t v)
  dsimp only [planarRotationLM, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop

private lemma det_planarRotationLI [FiniteDimensional ℝ V] {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (t : ℝ) :
    ((planarRotationLI he₁ he₂ horth t).toLinearEquiv.toLinearMap).det = 1 := by
  let f : ℝ → ℝ := fun s ↦ ((planarRotationLI he₁ he₂ horth s).toLinearEquiv.toLinearMap).det
  have hf_cont : Continuous f :=
    ContinuousLinearMap.continuous_det.comp (continuous_planarRotationLI_toCLM he₁ he₂ horth)
  have hf0 : f 0 = 1 := by
    have h0 : (planarRotationLI he₁ he₂ horth 0).toLinearEquiv.toLinearMap = LinearMap.id := by
      ext v; change planarRotationLM e₁ e₂ 0 v = v
      dsimp only [planarRotationLM, LinearMap.coe_mk, AddHom.coe_mk]; simp
    dsimp only [f]; rw [h0, LinearMap.det_id]
  have hdet_pm (s : ℝ) : f s = 1 ∨ f s = -1 := Unitary.det_eq_one_or_eq_neg_one
    (Unitary.linearIsometryEquiv.symm (planarRotationLI he₁ he₂ horth s))
  rcases hdet_pm t with h1 | hm1
  · exact h1
  · exfalso
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf_cont.continuousOn
      (Set.Icc_subset_uIcc (by rw [hm1, hf0]; norm_num : (0 : ℝ) ∈ Set.Icc (f t) (f 0)))
    change f s = 0 at hs; rcases hdet_pm s with h1 | hm1' <;> linarith

/-- Special orthogonal planar rotation in `TauCeti.specialOrthogonalGroup V` in the plane
spanned by orthonormal vectors `e₁, e₂`. -/
noncomputable def planarRotationSO [FiniteDimensional ℝ V] {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (t : ℝ) :
    TauCeti.specialOrthogonalGroup V :=
  linearIsometryEquivToSO (planarRotationLI he₁ he₂ horth t) (det_planarRotationLI he₁ he₂ horth t)

/-- Underlying linear action of `planarRotationSO`. -/
@[simp]
theorem planarRotationSO_apply [FiniteDimensional ℝ V] {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (t : ℝ) (v : V) :
    soToLinearIsometryEquiv (planarRotationSO he₁ he₂ horth t) v =
      planarRotationLM e₁ e₂ t v := by
  rw [planarRotationSO, soToLinearIsometryEquiv_linearIsometryEquivToSO]; rfl

private lemma continuous_planarRotationSO [FiniteDimensional ℝ V] {e₁ e₂ : V}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    Continuous (planarRotationSO he₁ he₂ horth) :=
  Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_planarRotationLI_toCLM he₁ he₂ horth) _) _

private lemma exists_unit_orthogonal_of_two_le_finrank [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) {e₁ : V} (he₁ : ‖e₁‖ = 1) :
    ∃ e₂ : V, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  have hspan_eq : Module.finrank ℝ (ℝ ∙ e₁) = 1 := finrank_span_singleton he₁_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁)
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ e₁)ᗮ := by omega
  have : Nontrivial (ℝ ∙ e₁)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨w, hw0⟩ := exists_ne (0 : (ℝ ∙ e₁)ᗮ)
  have hw_ne : (w : V) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  refine ⟨‖(w : V)‖⁻¹ • (w : V), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · rw [inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e₁) w.2, mul_zero]

/-- Given two vectors `x, y` of radius `R > 0` in dimension `≥ 2`, construct an orthonormal pair
`e₁, e₂` such that `x = R • e₁` and `y ∈ span {e₁, e₂}`. -/
theorem exists_orthonormalPair_span [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R) {x y : V}
    (hx : ‖x‖ = R) :
    ∃ e₁ e₂ : V, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      x = R • e₁ ∧ y = ⟪e₁, y⟫ • e₁ + ⟪e₂, y⟫ • e₂ := by
  let e₁ : V := R⁻¹ • x
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx, inv_mul_cancel₀ hR.ne']
  have hx_eq : x = R • e₁ := by dsimp only [e₁]; rw [smul_inv_smul₀ hR.ne']
  by_cases hy_mem : y ∈ ℝ ∙ e₁
  · obtain ⟨e₂, he₂, horth⟩ := exists_unit_orthogonal_of_two_le_finrank hd he₁
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_mem
    have he₁y : ⟪e₁, y⟫ = c := by
      rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
    have he₂y : ⟪e₂, y⟫ = 0 := by rw [← hc, inner_smul_right, real_inner_comm, horth, mul_zero]
    exact ⟨e₁, e₂, he₁, he₂, horth, hx_eq, by rw [he₁y, he₂y, zero_smul, add_zero, hc]⟩
  · let p : V := y - ⟪e₁, y⟫ • e₁
    have hp_ne : p ≠ 0 := fun hp0 ↦
      hy_mem ((sub_eq_zero.mp hp0) ▸ Submodule.mem_span_singleton.mpr ⟨⟪e₁, y⟫, rfl⟩)
    have he₁p : ⟪e₁, p⟫ = 0 := by
      dsimp only [p]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁]; simp
    have hpe₁ : ⟪p, e₁⟫ = 0 := by rwa [real_inner_comm]
    let e₂ : V := ‖p‖⁻¹ • p
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_ne)]
    have horth : ⟪e₁, e₂⟫ = 0 := by rw [inner_smul_right, he₁p, mul_zero]
    have hpy : ⟪p, y⟫ = ⟪p, p⟫ := by
      conv_lhs => rw [show y = p + ⟪e₁, y⟫ • e₁ by dsimp only [p]; abel]
      rw [inner_add_right, inner_smul_right, hpe₁, mul_zero, add_zero]
    have he₂y : ⟪e₂, y⟫ = ‖p‖ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, hpy, real_inner_self_eq_norm_sq,
        sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_ne), one_mul]
    refine ⟨e₁, e₂, he₁, he₂, horth, hx_eq, ?_⟩
    rw [he₂y]; dsimp only [e₂, p]; rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hp_ne)]; abel

private lemma exists_planarRotation_curve [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R) {x y : V}
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    ∃ (γ : ℝ → TauCeti.specialOrthogonalGroup V) (c₀ c₁ c₂ : ℝ),
      Continuous γ ∧ γ 0 = 1 ∧ c₁ ^ 2 + c₂ ^ 2 ≠ 0 ∧
      ∀ (δ t : ℝ),
        ‖soToLinearIsometryEquiv (γ t) x - y‖ ^ 2 - δ ^ 2 =
          (c₀ - δ ^ 2) + c₁ * Real.cos t + c₂ * Real.sin t := by
  obtain ⟨e₁, e₂, he₁, he₂, horth, hx_eq, hy_decomp⟩ := exists_orthonormalPair_span hd hR hx
  have hpair : ⟪e₁, y⟫ ≠ 0 ∨ ⟪e₂, y⟫ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2, zero_smul, zero_smul, add_zero] at hy_decomp
    rw [hy_decomp, norm_zero] at hy; linarith
  refine ⟨planarRotationSO he₁ he₂ horth, 2 * R ^ 2, -2 * R * ⟪e₁, y⟫, -2 * R * ⟪e₂, y⟫,
    continuous_planarRotationSO he₁ he₂ horth, ?_, ?_, ?_⟩
  · apply soToLinearIsometryEquiv_injective; ext v
    rw [soToLinearIsometryEquiv_one, planarRotationSO,
      soToLinearIsometryEquiv_linearIsometryEquivToSO]
    change planarRotationLM e₁ e₂ 0 v = v
    dsimp only [planarRotationLM, LinearMap.coe_mk, AddHom.coe_mk]; simp
  · intro hsum
    have h1 : -2 * R * ⟪e₁, y⟫ = 0 := by
      nlinarith [sq_nonneg (-2 * R * ⟪e₁, y⟫), sq_nonneg (-2 * R * ⟪e₂, y⟫)]
    have h2 : -2 * R * ⟪e₂, y⟫ = 0 := by
      nlinarith [sq_nonneg (-2 * R * ⟪e₁, y⟫), sq_nonneg (-2 * R * ⟪e₂, y⟫)]
    have hR2 : -2 * R ≠ 0 := by linarith
    rcases hpair with hy1 | hy2
    · exact hy1 ((mul_eq_zero.mp h1).resolve_left hR2)
    · exact hy2 ((mul_eq_zero.mp h2).resolve_left hR2)
  · intro δ t
    have hnorm_rot : ‖soToLinearIsometryEquiv (planarRotationSO he₁ he₂ horth t) x‖ = R := by
      rw [LinearIsometryEquiv.norm_map, hx]
    have hrot_x : soToLinearIsometryEquiv (planarRotationSO he₁ he₂ horth t) x =
        (R * Real.cos t) • e₁ + (R * Real.sin t) • e₂ := by
      rw [planarRotationSO, soToLinearIsometryEquiv_linearIsometryEquivToSO]
      change planarRotationLM e₁ e₂ t x = _
      rw [hx_eq, map_smul, planarRotationLM_apply_left he₁ horth t, smul_add]; simp only [smul_smul]
    rw [norm_sub_sq_real, hnorm_rot, hy, hrot_x]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring

private lemma exists_mem_Ioo_trig_ne_zero {a b c ε : ℝ} (hε : 0 < ε) (hbc : b ^ 2 + c ^ 2 ≠ 0) :
    ∃ t ∈ Set.Ioo 0 ε, a + b * Real.cos t + c * Real.sin t ≠ 0 := by
  by_contra hall; push Not at hall
  have hderiv0 (p q : ℝ) (f : ℝ → ℝ) (hf : ∀ t ∈ Set.Ioo 0 ε, f t = 0)
      (hfd : ∀ t, HasDerivAt f (-p * Real.sin t + q * Real.cos t) t)
      (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) : -p * Real.sin t + q * Real.cos t = 0 :=
    (hfd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hf))
  have hg1 : ∀ t ∈ Set.Ioo 0 ε, -b * Real.sin t + c * Real.cos t = 0 :=
    hderiv0 b c _ hall fun t ↦ by
      convert (((Real.hasDerivAt_cos t).const_mul b).const_add a).add
        ((Real.hasDerivAt_sin t).const_mul c) using 1; ring
  have hg2 : ∀ t ∈ Set.Ioo 0 ε, -c * Real.sin t + (-b) * Real.cos t = 0 :=
    hderiv0 c (-b) _ hg1 fun t ↦ by
      convert ((Real.hasDerivAt_sin t).const_mul (-b)).add
        ((Real.hasDerivAt_cos t).const_mul c) using 1; ring
  have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) ε) :=
    (closure_Ioo hε.ne).symm ▸ Set.left_mem_Icc.mpr hε.le
  have h1 : -b * Real.sin 0 + c * Real.cos 0 = 0 :=
    (isClosed_eq (by fun_prop) continuous_const).closure_subset_iff.mpr hg1 h0_mem
  have h2 : -c * Real.sin 0 + (-b) * Real.cos 0 = 0 :=
    (isClosed_eq (by fun_prop) continuous_const).closure_subset_iff.mpr hg2 h0_mem
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add] at h1 h2
  have hb0 : b = 0 := by linarith
  rw [hb0, h1] at hbc; simp at hbc

end SpecialOrthogonalHelpers

section BlockRecoveryMain

variable {s : ℕ} {n : Fin s → ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The finite set $\mathcal{D}$ of Euclidean distances occurring between distinct points within
the individual blocks $X_1, \dots, X_s$. -/
def internalDistanceSet (q : ∀ a : Fin s, Fin (n a) → V) : Set ℝ :=
  {δ : ℝ | ∃ (a : Fin s) (i j : Fin (n a)), i ≠ j ∧ δ = ‖q a i - q a j‖}

omit [InnerProductSpace ℝ V] in
theorem internalDistanceSet_def (q : ∀ a : Fin s, Fin (n a) → V) :
    internalDistanceSet q =
      {δ : ℝ | ∃ (a : Fin s) (i j : Fin (n a)), i ≠ j ∧ δ = ‖q a i - q a j‖} := by
  rfl

omit [InnerProductSpace ℝ V] in
@[grind =]
theorem mem_internalDistanceSet_iff {q : ∀ a : Fin s, Fin (n a) → V} {δ : ℝ} :
    δ ∈ internalDistanceSet q ↔
      ∃ (a : Fin s) (i j : Fin (n a)), i ≠ j ∧ δ = ‖q a i - q a j‖ := by
  rfl

omit [InnerProductSpace ℝ V] in
theorem finite_internalDistanceSet (q : ∀ a : Fin s, Fin (n a) → V) :
    (internalDistanceSet q).Finite :=
  Set.Finite.subset
    (Set.finite_range fun p : (Σ a : Fin s, Fin (n a) × Fin (n a)) ↦ ‖q p.1 p.2.1 - q p.1 p.2.2‖)
    (by rintro δ ⟨a, i, j, _, rfl⟩; exact ⟨⟨a, i, j⟩, rfl⟩)

/-- The generic rotation set $\mathcal{U} \subset SO(V)^s$ of rotation tuples for which no
cross-block distance vanishes or belongs to `internalDistanceSet q`. -/
def genericRotationSet [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V) :
    Set (Fin s → TauCeti.specialOrthogonalGroup V) :=
  {Q | ∀ (a b : Fin s), a ≠ b → ∀ (i : Fin (n a)) (j : Fin (n b)),
    soToLinearIsometryEquiv (Q a) (q a i) ≠ soToLinearIsometryEquiv (Q b) (q b j) ∧
    ‖soToLinearIsometryEquiv (Q a) (q a i) - soToLinearIsometryEquiv (Q b) (q b j)‖ ∉
      internalDistanceSet q}

theorem genericRotationSet_def [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V) :
    genericRotationSet q =
      {Q | ∀ (a b : Fin s), a ≠ b → ∀ (i : Fin (n a)) (j : Fin (n b)),
        soToLinearIsometryEquiv (Q a) (q a i) ≠ soToLinearIsometryEquiv (Q b) (q b j) ∧
        ‖soToLinearIsometryEquiv (Q a) (q a i) - soToLinearIsometryEquiv (Q b) (q b j)‖ ∉
          internalDistanceSet q} := by
  rfl

@[grind =]
theorem mem_genericRotationSet_iff [CompleteSpace V] {q : ∀ a : Fin s, Fin (n a) → V}
    {Q : Fin s → TauCeti.specialOrthogonalGroup V} :
    Q ∈ genericRotationSet q ↔
      ∀ (a b : Fin s), a ≠ b → ∀ (i : Fin (n a)) (j : Fin (n b)),
        soToLinearIsometryEquiv (Q a) (q a i) ≠ soToLinearIsometryEquiv (Q b) (q b j) ∧
        ‖soToLinearIsometryEquiv (Q a) (q a i) - soToLinearIsometryEquiv (Q b) (q b j)‖ ∉
          internalDistanceSet q := by
  rfl

/-- Left-invariance of `genericRotationSet` under diagonal multiplication by `A ∈ SO(V)`. -/
theorem mul_left_mem_genericRotationSet [CompleteSpace V] {q : ∀ a : Fin s, Fin (n a) → V}
    {Q : Fin s → TauCeti.specialOrthogonalGroup V} (hQ : Q ∈ genericRotationSet q)
    (A : TauCeti.specialOrthogonalGroup V) :
    (fun a ↦ A * Q a) ∈ genericRotationSet q := by
  rw [mem_genericRotationSet_iff] at hQ ⊢
  intro a b hab i j; rcases hQ a b hab i j with ⟨hne, hdist⟩
  simp only [soToLinearIsometryEquiv_mul, LinearIsometryEquiv.trans_apply, ← map_sub,
    LinearIsometryEquiv.norm_map]
  exact ⟨fun h ↦ hne ((soToLinearIsometryEquiv A).injective h), hdist⟩

/-- Every generic rotation tuple yields a collision-free block union whenever each individual block
is collision-free. -/
theorem isCollisionFree_of_mem_genericRotationSet [CompleteSpace V]
    {q : ∀ a : Fin s, Fin (n a) → V} (hcf : ∀ a : Fin s, IsCollisionFree (q a))
    {Q : Fin s → TauCeti.specialOrthogonalGroup V} (hQ : Q ∈ genericRotationSet q) :
    IsCollisionFree (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q) := by
  rw [isCollisionFree_iff]
  intro p₁ p₂ hp heq
  obtain ⟨⟨a, i⟩, rfl⟩ := (finBlockEquiv n).surjective p₁
  obtain ⟨⟨b, j⟩, rfl⟩ := (finBlockEquiv n).surjective p₂
  simp only [blockUnionConfig_finBlockEquiv] at heq
  rcases eq_or_ne a b with rfl | hab
  · exact isCollisionFree_iff.mp (hcf a) i j (fun h ↦ hp (by subst h; rfl))
      ((soToLinearIsometryEquiv (Q a)).injective heq)
  · exact ((mem_genericRotationSet_iff.mp hQ) a b hab i j).1 heq

private def crossBadRotationSet [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V)
    (a b : Fin s) (i : Fin (n a)) (j : Fin (n b)) (δ : ℝ) :
    Set (Fin s → TauCeti.specialOrthogonalGroup V) :=
  {Q | ‖soToLinearIsometryEquiv (Q a) (q a i) - soToLinearIsometryEquiv (Q b) (q b j)‖ ≠ δ}

private lemma isOpen_crossBadRotationSet [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V)
    (a b : Fin s) (i : Fin (n a)) (j : Fin (n b)) (δ : ℝ) :
    IsOpen (crossBadRotationSet q a b i j δ) :=
  isOpen_ne.preimage (((continuous_soToLinearIsometryEquiv_apply (q a i)).comp
    (continuous_apply a) |>.sub
    ((continuous_soToLinearIsometryEquiv_apply (q b j)).comp (continuous_apply b))).norm)

private lemma dense_crossBadRotationSet [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R)
    {q : ∀ a : Fin s, Fin (n a) → V} (hq : ∀ a i, ‖q a i‖ = R)
    {a b : Fin s} (hab : a ≠ b) (i : Fin (n a)) (j : Fin (n b)) (δ : ℝ) :
    Dense (crossBadRotationSet q a b i j δ) := by
  classical
  rw [dense_iff_inter_open]
  intro W hW ⟨Q₀, hQ₀⟩
  let x : V := soToLinearIsometryEquiv (Q₀ a) (q a i)
  let y : V := soToLinearIsometryEquiv (Q₀ b) (q b j)
  obtain ⟨γ, c₀, c₁, c₂, hγ_cont, hγ0, hc12, hformula⟩ := exists_planarRotation_curve hd hR
    (by rw [LinearIsometryEquiv.norm_map, hq a i] : ‖x‖ = R)
    (by rw [LinearIsometryEquiv.norm_map, hq b j] : ‖y‖ = R)
  let path : ℝ → (Fin s → TauCeti.specialOrthogonalGroup V) :=
    fun t ↦ Function.update Q₀ a (γ t * Q₀ a)
  have hγ_mul : Continuous (fun t : ℝ ↦ γ t * Q₀ a) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (((ContinuousLinearMap.compL ℝ V V V).flip
      ((Q₀ a : unitary (V →L[ℝ] V)) : V →L[ℝ] V)).continuous).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp hγ_cont))
  have hpath_cont : Continuous path := continuous_pi fun c ↦ by
    by_cases hca : c = a
    · subst hca; simpa [path] using hγ_mul
    · simpa [path, Function.update_of_ne hca] using continuous_const
  have hpath0 : path 0 = Q₀ := by ext c; by_cases hca : c = a <;> simp [path, hca, hγ0]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hW.preimage hpath_cont) 0
    (by rw [Set.mem_preimage, hpath0]; exact hQ₀)
  obtain ⟨t, ht, htrig⟩ := exists_mem_Ioo_trig_ne_zero (a := c₀ - δ ^ 2) hε hc12
  refine ⟨path t,
    hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2), ?_⟩
  dsimp only [crossBadRotationSet, Set.mem_ofPred_eq, path]
  rw [Function.update_self, Function.update_of_ne hab.symm, soToLinearIsometryEquiv_mul,
    LinearIsometryEquiv.trans_apply]
  change ‖soToLinearIsometryEquiv (γ t) x - y‖ ≠ δ
  exact fun heq ↦ htrig (by rw [← hformula δ t, heq, sub_self])

private lemma genericRotationSet_eq_iInter [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V) :
    genericRotationSet q =
      ⋂ (p : Σ (ab : {p : Fin s × Fin s // p.1 ≠ p.2}),
          Fin (n ab.1.1) × Fin (n ab.1.2) × ↥(insert (0 : ℝ) (internalDistanceSet q))),
        crossBadRotationSet q p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1 := by
  ext Q
  simp only [mem_genericRotationSet_iff, Set.mem_iInter, crossBadRotationSet, Set.mem_ofPred_eq,
    Sigma.forall, Subtype.forall, Prod.forall]
  refine ⟨fun hQ a b hab i j δ hδ ↦ ?_, fun hQ a b hab i j ↦
    ⟨fun heq ↦ hQ a b hab i j 0 (Or.inl rfl) (by simp [heq]),
      fun hmem ↦ hQ a b hab i j _ (Or.inr hmem) rfl⟩⟩
  rcases hQ a b hab i j with ⟨hne, hdist⟩
  rcases hδ with rfl | hmem
  · exact fun h0 ↦ hne (sub_eq_zero.mp (norm_eq_zero.mp h0))
  · exact fun hEq ↦ hdist (hEq ▸ hmem)

/-- The generic rotation set $\mathcal{U} \subset SO(V)^s$ is open
(`genericRotationSet` is open; `\label{lem:generic-block-recovery}`). -/
theorem isOpen_genericRotationSet [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V) :
    IsOpen (genericRotationSet q) := by
  have : Finite (internalDistanceSet q) := finite_internalDistanceSet q
  rw [genericRotationSet_eq_iInter]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_crossBadRotationSet q p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1

/-- For $d = \dim V \ge 2$ and blocks on $S_R(V)$ ($R > 0$), the generic rotation set
$\mathcal{U} \subset SO(V)^s$ is dense. -/
theorem dense_genericRotationSet [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) {R : ℝ} (hR : 0 < R)
    {q : ∀ a : Fin s, Fin (n a) → V} (hq : ∀ a i, ‖q a i‖ = R) :
    Dense (genericRotationSet q) := by
  classical
  have : Finite (internalDistanceSet q) := finite_internalDistanceSet q
  rw [genericRotationSet_eq_iInter]
  let ι := Σ (ab : {p : Fin s × Fin s // p.1 ≠ p.2}),
    Fin (n ab.1.1) × Fin (n ab.1.2) × ↥(insert (0 : ℝ) (internalDistanceSet q))
  have hfin : ∀ S : Finset ι,
      IsOpen (⋂ p ∈ S, crossBadRotationSet q p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1) ∧
      Dense (⋂ p ∈ S, crossBadRotationSet q p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | @insert p S _ ih =>
      rw [Finset.set_biInter_insert]
      have hop := isOpen_crossBadRotationSet q p.1.1.1 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1
      have hdn := dense_crossBadRotationSet hd hR hq p.1.2 p.2.1 p.2.2.1 p.2.2.2.1
      exact ⟨hop.inter ih.1, hdn.inter_of_isOpen_right ih.2 ih.1⟩
  have : Finite ι := by dsimp only [ι]; infer_instance
  cases nonempty_fintype ι
  simpa using (hfin Finset.univ).2

/-- Internal-distance metric graph $\Gamma_{\mathbf{Q}}$ on the assembled union
$\bigsqcup_{a=1}^s Q_a X_a$, joining distinct indices whose Euclidean distance belongs to
`internalDistanceSet q`. -/
def internalDistanceGraph [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V)
    (Q : Fin s → TauCeti.specialOrthogonalGroup V) : SimpleGraph (Fin (∑ a, n a)) where
  Adj p p' := p ≠ p' ∧
    ‖blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q p -
      blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q p'‖ ∈
      internalDistanceSet q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem internalDistanceGraph_adj [CompleteSpace V] (q : ∀ a : Fin s, Fin (n a) → V)
    (Q : Fin s → TauCeti.specialOrthogonalGroup V) (p p' : Fin (∑ a, n a)) :
    (internalDistanceGraph q Q).Adj p p' ↔ p ≠ p' ∧
      ‖blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q p -
        blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q p'‖ ∈
        internalDistanceSet q := by
  rfl

/-- Generic connected-component recovery of the rotated blocks: for $\mathbf{Q} \in
\mathcal{U}$, two indices in
`Fin (∑ a, n a)` lie in the same connected component of `internalDistanceGraph q Q` if and only
if they belong to the same block $a$. -/
theorem blockRecovery_of_mem_genericRotationSet [CompleteSpace V]
    {q : ∀ a : Fin s, Fin (n a) → V} {Q : Fin s → TauCeti.specialOrthogonalGroup V}
    (hQ : Q ∈ genericRotationSet q) (p p' : Fin (∑ a, n a)) :
    (internalDistanceGraph q Q).Reachable p p' ↔
      ((finBlockEquiv n).symm p).1 = ((finBlockEquiv n).symm p').1 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      refine Eq.trans ?_ ih
      by_contra hne
      obtain ⟨⟨a, i⟩, rfl⟩ := (finBlockEquiv n).surjective x
      obtain ⟨⟨b, j⟩, rfl⟩ := (finBlockEquiv n).surjective y
      simp only [Equiv.symm_apply_apply] at hne
      have hadj' := hadj.2; simp only [blockUnionConfig_finBlockEquiv] at hadj'
      exact ((mem_genericRotationSet_iff.mp hQ) a b hne i j).2 hadj'
  · intro hblk
    obtain ⟨⟨a, i⟩, rfl⟩ := (finBlockEquiv n).surjective p
    obtain ⟨⟨b, j⟩, rfl⟩ := (finBlockEquiv n).surjective p'
    simp only [Equiv.symm_apply_apply] at hblk; subst hblk
    rcases eq_or_ne i j with rfl | hij
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable
        ⟨fun h ↦ hij (eq_of_heq (Sigma.mk.inj_iff.mp ((finBlockEquiv n).injective h)).2), ?_⟩
      simp only [blockUnionConfig_finBlockEquiv, ← map_sub, LinearIsometryEquiv.norm_map]
      exact ⟨a, i, j, hij, rfl⟩

end BlockRecoveryMain

end GenericBlockRecovery

/-! ### 3. Generic similarity quotient and moduli dimension (Theorem 1.6) -/

section GenericModuli

section SimilarityDecomposition

variable {s : ℕ} {n : Fin s → ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Generic similarity decomposition:
if two generic rotation tuples $\mathbf{Q}, \mathbf{Q}' \in \mathcal{U}$ produce
`IsWeightedSimilar` unions of spherical $k$-designs ($k \ge 2$), then the similarity has zero
translation, unit scale ($A \in O(V)$), and induces a block permutation $\pi \in S_s$ together with
block isometries $B_a \in \mathrm{Iso}(X_a, X_{\pi(a)})$ such that
$Q'_{\pi(a)} = A Q_a B_a^{-1}$. -/
theorem genericRotatedDesign_similarity_decomposition (hs : 1 ≤ s) {k : ℕ} (hk : 2 ≤ k)
    {R : ℝ} {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    {Q Q' : Fin s → TauCeti.specialOrthogonalGroup V}
    (hQ : Q ∈ genericRotationSet q) (hQ' : Q' ∈ genericRotationSet q)
    (hsim : IsWeightedSimilar (blockUnionMass c m)
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q)
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q' a) x) q)) :
    ∃ (A : V ≃ₗᵢ[ℝ] V) (π : Equiv.Perm (Fin s)) (B : Fin s → V ≃ₗᵢ[ℝ] V),
      (∀ a : Fin s, B a ∈ weightedBlockIsometries
        (fun j ↦ c a * m a j) (q a) (fun j ↦ c (π a) * m (π a) j) (q (π a))) ∧
      ∀ a : Fin s,
        soToLinearIsometryEquiv (Q' (π a)) =
          ((B a).symm.trans (soToLinearIsometryEquiv (Q a))).trans A := by
  classical
  let mTot : Fin (∑ a, n a) → ℝ := blockUnionMass c m
  let z : Fin (∑ a, n a) → V :=
    blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q
  let z' : Fin (∑ a, n a) → V :=
    blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q' a) x) q
  have hdes_z := weightedDesign_closure hs hc hdes (Q := fun a ↦ soToLinearIsometryEquiv (Q a))
  have hdes_z' := weightedDesign_closure hs hc hdes (Q := fun a ↦ soToLinearIsometryEquiv (Q' a))
  rcases isWeightedSphericalDesign_iff.mp hdes_z with ⟨hR, hM, _, hz_norm, _⟩
  rcases isWeightedSphericalDesign_iff.mp hdes_z' with ⟨_, _, _, hz'_norm, _⟩
  have hsum_z := weightedDesign_sum_smul_eq_zero (by omega : 1 ≤ k) hdes_z
  have hsum_z' := weightedDesign_sum_smul_eq_zero (by omega : 1 ≤ k) hdes_z'
  rcases isWeightedSimilar_iff.mp hsim with ⟨b, ρ, A, σ, hρ, hmass, hrel⟩
  have hb0 : b = 0 := by
    have hsum_term :
        (∑ p : Fin (∑ a, n a), mTot p • (ρ • A (z (σ p)))) = ρ • A (∑ p, mTot p • z p) := by
      have h1 : (∑ p : Fin (∑ a, n a), mTot p • (ρ • A (z (σ p)))) =
          ρ • A (∑ p : Fin (∑ a, n a), mTot (σ p) • z (σ p)) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmass' : ∀ i, mTot (σ i) = mTot i := hmass
        rw [← hmass' p, map_smul, smul_smul, mul_comm, ← smul_smul]
      rw [h1, Equiv.sum_comp σ (fun p ↦ mTot p • z p)]
    have hsum_z_let : ∑ p : Fin (∑ a, n a), mTot p • z p = 0 := hsum_z
    have hcalc : ∑ p : Fin (∑ a, n a), mTot p • z' p = (totalMass mTot) • b := by
      have hrew : ∀ p, mTot p • z' p = mTot p • (b + ρ • A (z (σ p))) := fun p ↦ by
        change mTot p • blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q' a) x) q p =
          mTot p • (b +
            ρ • A (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q (σ p)))
        rw [hrel p]
      simp_rw [hrew, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← totalMass_def,
        hsum_term, hsum_z_let, map_zero, smul_zero, add_zero]
    rw [hsum_z'] at hcalc
    exact (smul_eq_zero.mp hcalc.symm).resolve_left hM.ne'
  have hN_pos : 0 < ∑ a, n a := by
    by_contra h0; have hN0 : ∑ a, n a = 0 := by omega
    have hemp : IsEmpty (Fin (∑ a, n a)) := by rw [hN0]; infer_instance
    simp [totalMass_def] at hM
  have hρ1 : ρ = 1 := by
    let p₀ : Fin (∑ a, n a) := ⟨0, hN_pos⟩
    have hnorm_eq := congrArg norm (hrel p₀)
    rw [hb0, zero_add, hz'_norm p₀, norm_smul, Real.norm_of_nonneg hρ.le,
      LinearIsometryEquiv.norm_map, hz_norm (σ p₀)] at hnorm_eq
    exact mul_right_cancel₀ hR.ne' (hnorm_eq.symm.trans (one_mul R).symm)
  have hA_rel (p) : z' p = A (z (σ p)) := by
    change blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q' a) x) q p =
      A (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) q (σ p))
    rw [hrel p, hb0, hρ1, zero_add, one_smul]
  have hadj_iff (p₁ p₂) :
      (internalDistanceGraph q Q').Adj p₁ p₂ ↔ (internalDistanceGraph q Q).Adj (σ p₁) (σ p₂) := by
    dsimp only [internalDistanceGraph]
    change (p₁ ≠ p₂ ∧ ‖z' p₁ - z' p₂‖ ∈ internalDistanceSet q) ↔
      (σ p₁ ≠ σ p₂ ∧ ‖z (σ p₁) - z (σ p₂)‖ ∈ internalDistanceSet q)
    rw [hA_rel p₁, hA_rel p₂, ← map_sub, LinearIsometryEquiv.norm_map, σ.injective.ne_iff]
  have hwalk {G₁ G₂ : SimpleGraph (Fin (∑ a, n a))} {f : Fin (∑ a, n a) → Fin (∑ a, n a)}
      (hf : ∀ x y, G₁.Adj x y → G₂.Adj (f x) (f y)) {x y} (hr : G₁.Reachable x y) :
      G₂.Reachable (f x) (f y) := by
    rcases hr with ⟨w⟩; induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v _ hadj _ ih => exact (hf u v hadj).reachable.trans ih
  have hblk_symm_iff (p₁ p₂) :
      ((finBlockEquiv n).symm p₁).1 = ((finBlockEquiv n).symm p₂).1 ↔
        ((finBlockEquiv n).symm (σ.symm p₁)).1 =
          ((finBlockEquiv n).symm (σ.symm p₂)).1 := by
    rw [← blockRecovery_of_mem_genericRotationSet hQ, ← blockRecovery_of_mem_genericRotationSet hQ']
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · simpa using hwalk (fun x y h ↦ (hadj_iff _ _).mpr (by simpa [σ.apply_symm_apply] using h)) hr
    · have h := hwalk (fun x y h ↦ (hadj_iff x y).mp h) hr
      simpa [σ.apply_symm_apply] using h
  have hna_pos (a : Fin s) : 0 < n a := by
    have hMa := (isWeightedSphericalDesign_iff.mp (hdes a)).2.1
    by_contra h0; have hna0 : n a = 0 := by omega
    have hemp : IsEmpty (Fin (n a)) := by rw [hna0]; infer_instance
    simp [totalMass_def] at hMa
  let j₀ (a : Fin s) : Fin (n a) := ⟨0, hna_pos a⟩
  let π_fun (a : Fin s) : Fin s :=
    ((finBlockEquiv n).symm (σ.symm (finBlockEquiv n ⟨a, j₀ a⟩))).1
  have hπ_blk (a : Fin s) (j : Fin (n a)) :
      ((finBlockEquiv n).symm (σ.symm (finBlockEquiv n ⟨a, j⟩))).1 = π_fun a :=
    (hblk_symm_iff (finBlockEquiv n ⟨a, j⟩) (finBlockEquiv n ⟨a, j₀ a⟩)).mp (by simp)
  let π : Equiv.Perm (Fin s) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp
    fun a b hab ↦ by
      simpa using (hblk_symm_iff (finBlockEquiv n ⟨a, j₀ a⟩) (finBlockEquiv n ⟨b, j₀ b⟩)).mpr hab)
  let τ_toFun (a : Fin s) (j : Fin (n a)) : Fin (n (π a)) :=
    Fin.cast (congrArg n (hπ_blk a j)) ((finBlockEquiv n).symm (σ.symm (finBlockEquiv n ⟨a, j⟩))).2
  have hτ_eq (a : Fin s) (j : Fin (n a)) :
      finBlockEquiv n ⟨π a, τ_toFun a j⟩ = σ.symm (finBlockEquiv n ⟨a, j⟩) := by
    have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : Fin m₁), HEq (Fin.cast h x) x :=
      fun h x ↦ by subst h; rfl
    have hpair :
        (⟨π a, τ_toFun a j⟩ : Σ a : Fin s, Fin (n a)) =
          (finBlockEquiv n).symm (σ.symm (finBlockEquiv n ⟨a, j⟩)) :=
      Sigma.ext (hπ_blk a j).symm (hcast (congrArg n (hπ_blk a j)) _)
    rw [hpair, (finBlockEquiv n).apply_symm_apply]
  have hτ_inj (a : Fin s) : Function.Injective (τ_toFun a) := fun j₁ j₂ hEq ↦ by
    have h1 := congrArg (fun l ↦ finBlockEquiv n ⟨π a, l⟩) hEq; rw [hτ_eq, hτ_eq] at h1
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((finBlockEquiv n).injective (σ.symm.injective h1))).2
  have hna_eq (a : Fin s) : n (π a) = n a :=
    ((Finset.sum_eq_sum_iff_of_le fun b _ ↦ by
      simpa using Fintype.card_le_of_injective (τ_toFun b) (hτ_inj b)).mp
      (Equiv.sum_comp π n).symm a (Finset.mem_univ a)).symm
  let τ (a : Fin s) : Fin (n a) ≃ Fin (n (π a)) := Equiv.ofBijective (τ_toFun a)
    ((Fintype.bijective_iff_injective_and_card (τ_toFun a)).mpr ⟨hτ_inj a, by simp [hna_eq a]⟩)
  let B (a : Fin s) : V ≃ₗᵢ[ℝ] V :=
    ((soToLinearIsometryEquiv (Q a)).trans A).trans (soToLinearIsometryEquiv (Q' (π a))).symm
  have hσ_app (a j) : σ (finBlockEquiv n ⟨π a, τ a j⟩) = finBlockEquiv n ⟨a, j⟩ := by
    change σ (finBlockEquiv n ⟨π a, τ_toFun a j⟩) = _; rw [hτ_eq, σ.apply_symm_apply]
  refine ⟨A, π, B, fun a ↦ mem_weightedBlockIsometries_iff.mpr ⟨τ a, fun j ↦ ?_, fun j ↦ ?_⟩,
    fun a ↦ ?_⟩
  · have hm := hmass (finBlockEquiv n ⟨π a, τ a j⟩); rw [hσ_app] at hm; simpa [mTot] using hm.symm
  · have hz_eq := hA_rel (finBlockEquiv n ⟨π a, τ a j⟩); rw [hσ_app] at hz_eq
    simp only [z, z', blockUnionConfig_finBlockEquiv] at hz_eq
    dsimp only [B]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, ← hz_eq,
      LinearIsometryEquiv.symm_apply_apply]
  · ext v; dsimp only [B]; simp [LinearIsometryEquiv.trans_apply]

end SimilarityDecomposition

section RelativeOrientationsAndDimension

variable {s : ℕ} {n : Fin s → ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical index equivalence `Fin s ≃ Fin ((s - 1) + 1)` for `s ≥ 2`. -/
def relativeBlockIndexEquiv {s : ℕ} (hs : 2 ≤ s) : Fin s ≃ Fin ((s - 1) + 1) :=
  finCongr (by omega)

/-- Lift relative rotations $(G_1, \dots, G_{s-1}) \in SO(V)^{s-1}$ to normalized rotation tuples
$(I, G_1, \dots, G_{s-1}) \in SO(V)^s$. -/
def liftRelativeRotations [CompleteSpace V] (hs : 2 ≤ s)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    Fin s → TauCeti.specialOrthogonalGroup V :=
  fun a ↦
    @Fin.cons (s - 1) (fun _ ↦ TauCeti.specialOrthogonalGroup V) 1 G
      (relativeBlockIndexEquiv hs a)

/-- Project a rotation tuple $(Q_0, \dots, Q_{s-1}) \in SO(V)^s$ to relative rotations
$(Q_0^{-1} Q_1, \dots, Q_0^{-1} Q_{s-1}) \in SO(V)^{s-1}$. -/
def projRelativeRotations [CompleteSpace V] (hs : 2 ≤ s)
    (Q : Fin s → TauCeti.specialOrthogonalGroup V) :
    Fin (s - 1) → TauCeti.specialOrthogonalGroup V :=
  fun i ↦
    (Q ((relativeBlockIndexEquiv hs).symm 0))⁻¹ *
      Q ((relativeBlockIndexEquiv hs).symm i.succ)

@[simp]
theorem liftRelativeRotations_apply_zero [CompleteSpace V] (hs : 2 ≤ s)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    liftRelativeRotations hs G ((relativeBlockIndexEquiv hs).symm 0) = 1 := by
  simp [liftRelativeRotations]

@[simp]
theorem liftRelativeRotations_apply_succ [CompleteSpace V] (hs : 2 ≤ s)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) (i : Fin (s - 1)) :
    liftRelativeRotations hs G ((relativeBlockIndexEquiv hs).symm i.succ) = G i := by
  simp [liftRelativeRotations]

theorem liftRelativeRotations_injective [CompleteSpace V] (hs : 2 ≤ s) :
    Function.Injective (liftRelativeRotations (V := V) hs) := by
  intro G₁ G₂ h
  ext i : 1
  have hi := congrFun h ((relativeBlockIndexEquiv hs).symm i.succ)
  rw [liftRelativeRotations_apply_succ, liftRelativeRotations_apply_succ] at hi
  exact hi

@[simp]
theorem projRelativeRotations_apply [CompleteSpace V] (hs : 2 ≤ s)
    (Q : Fin s → TauCeti.specialOrthogonalGroup V) (i : Fin (s - 1)) :
    projRelativeRotations hs Q i =
      (Q ((relativeBlockIndexEquiv hs).symm 0))⁻¹ *
        Q ((relativeBlockIndexEquiv hs).symm i.succ) := by
  dsimp only [projRelativeRotations]

@[simp]
theorem projRelativeRotations_liftRelativeRotations [CompleteSpace V] (hs : 2 ≤ s)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    projRelativeRotations hs (liftRelativeRotations hs G) = G := by
  ext i; simp [projRelativeRotations, liftRelativeRotations]

theorem liftRelativeRotations_projRelativeRotations [CompleteSpace V] (hs : 2 ≤ s)
    (Q : Fin s → TauCeti.specialOrthogonalGroup V) (a : Fin s) :
    liftRelativeRotations hs (projRelativeRotations hs Q) a =
      (Q ((relativeBlockIndexEquiv hs).symm 0))⁻¹ * Q a := by
  dsimp only [liftRelativeRotations, projRelativeRotations]
  refine @Fin.cases (s - 1)
    (fun m ↦ @Fin.cons (s - 1) (fun _ ↦ TauCeti.specialOrthogonalGroup V) 1
      (fun i ↦ (Q ((relativeBlockIndexEquiv hs).symm 0))⁻¹ *
        Q ((relativeBlockIndexEquiv hs).symm i.succ)) m =
      (Q ((relativeBlockIndexEquiv hs).symm 0))⁻¹ * Q ((relativeBlockIndexEquiv hs).symm m))
    (by simp) (fun i ↦ by simp) (relativeBlockIndexEquiv hs a)

/-- The generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(V)^{s-1}$. -/
def genericRelativeRotationSet [CompleteSpace V] (hs : 2 ≤ s)
    (q : ∀ a : Fin s, Fin (n a) → V) :
    Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
  {G | liftRelativeRotations hs G ∈ genericRotationSet q}

theorem genericRelativeRotationSet_def [CompleteSpace V] (hs : 2 ≤ s)
    (q : ∀ a : Fin s, Fin (n a) → V) :
    genericRelativeRotationSet hs q =
      {G | liftRelativeRotations hs G ∈ genericRotationSet q} := by
  rfl

@[grind =]
theorem mem_genericRelativeRotationSet_iff [CompleteSpace V] {hs : 2 ≤ s}
    {q : ∀ a : Fin s, Fin (n a) → V}
    {G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V} :
    G ∈ genericRelativeRotationSet hs q ↔
      liftRelativeRotations hs G ∈ genericRotationSet q := by
  rfl

theorem continuous_liftRelativeRotations [CompleteSpace V] (hs : 2 ≤ s) :
    Continuous (liftRelativeRotations (V := V) hs) := by
  refine continuous_pi fun a ↦ ?_
  dsimp only [liftRelativeRotations]
  refine @Fin.cases (s - 1)
    (fun m ↦ Continuous fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦
      @Fin.cons (s - 1) (fun _ ↦ TauCeti.specialOrthogonalGroup V) 1 G m)
    continuous_const (fun i ↦ continuous_apply i) (relativeBlockIndexEquiv hs a)

theorem continuous_projRelativeRotations [CompleteSpace V] (hs : 2 ≤ s) :
    Continuous (projRelativeRotations (V := V) hs) := by
  refine continuous_pi fun i ↦ ?_
  let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
  let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (Continuous.star (continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_apply a₀)))).mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply ai)))

/-- The generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(V)^{s-1}$ is
open. -/
theorem isOpen_genericRelativeRotationSet [CompleteSpace V] (hs : 2 ≤ s)
    (q : ∀ a : Fin s, Fin (n a) → V) :
    IsOpen (genericRelativeRotationSet hs q) :=
  (isOpen_genericRotationSet q).preimage (continuous_liftRelativeRotations hs)

/-- The generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(V)^{s-1}$ is
dense. -/
theorem dense_genericRelativeRotationSet [FiniteDimensional ℝ V]
    (hd : 2 ≤ Module.finrank ℝ V) (hs : 2 ≤ s) {R : ℝ} (hR : 0 < R)
    {q : ∀ a : Fin s, Fin (n a) → V} (hq : ∀ a i, ‖q a i‖ = R) :
    Dense (genericRelativeRotationSet hs q) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨G₀, hG₀⟩
  obtain ⟨Q, hQW, hQgen⟩ := dense_iff_inter_open.mp (dense_genericRotationSet hd hR hq)
    ((projRelativeRotations hs) ⁻¹' W) (hW.preimage (continuous_projRelativeRotations hs))
    ⟨liftRelativeRotations hs G₀, by simp [hG₀]⟩
  refine ⟨projRelativeRotations hs Q, hQW, ?_⟩
  rw [mem_genericRelativeRotationSet_iff,
    show liftRelativeRotations hs (projRelativeRotations hs Q) =
      fun a ↦ (Q ((relativeBlockIndexEquiv hs).symm 0))⁻¹ * Q a from
      funext (liftRelativeRotations_projRelativeRotations hs Q)]
  exact mul_left_mem_genericRotationSet hQgen _

/-- Finite-to-one similarity fibers on $\mathcal{U}_{\mathrm{rel}}$
(`\label{thm:generic-rotated-design-moduli}` (ii)): for any fixed generic relative orientation
$\mathbf{G}_0 \in \mathcal{U}_{\mathrm{rel}}$, only finitely many relative orientations
$\mathbf{G} \in \mathcal{U}_{\mathrm{rel}}$ yield `IsWeightedSimilar` configurations. -/
theorem finite_relativeRotation_fiber [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    {G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V}
    (hG₀ : G₀ ∈ genericRelativeRotationSet hs q) :
    {G ∈ genericRelativeRotationSet hs q |
      IsWeightedSimilar (blockUnionMass c m)
        (blockUnionConfig
          (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a) x) q)
        (blockUnionConfig
          (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G₀ a) x) q)}.Finite := by
  classical
  let IsoSet (a b : Fin s) : Set (V ≃ₗᵢ[ℝ] V) :=
    weightedBlockIsometries (fun j ↦ c a * m a j) (q a) (fun j ↦ c b * m b j) (q b)
  have hIsoFin (a b : Fin s) : (IsoSet a b).Finite := finite_weightedBlockIsometries
    (span_range_eq_top_of_isWeightedSphericalDesign_two hk (hdes a)) _ _
  let DataType := Σ (π : Equiv.Perm (Fin s)), ∀ a : Fin s, IsoSet a (π a)
  have hDataFin : Finite DataType := by
    have (π : Equiv.Perm (Fin s)) (a : Fin s) : Finite (IsoSet a (π a)) :=
      (hIsoFin a (π a)).to_subtype
    dsimp only [DataType]; infer_instance
  let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
  let recov : DataType → (Fin (s - 1) → V ≃ₗᵢ[ℝ] V) := fun ⟨π, B⟩ i ↦
    let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
    let A : V ≃ₗᵢ[ℝ] V :=
      (B a₀).1.trans (soToLinearIsometryEquiv (liftRelativeRotations hs G₀ (π a₀)))
    (B ai).1.trans ((soToLinearIsometryEquiv (liftRelativeRotations hs G₀ (π ai))).trans A.symm)
  let F := {G ∈ genericRelativeRotationSet hs q |
    IsWeightedSimilar (blockUnionMass c m)
      (blockUnionConfig
        (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a) x) q)
      (blockUnionConfig
        (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G₀ a) x) q)}
  have hsub : (fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦
      fun i ↦ soToLinearIsometryEquiv (G i)) '' F ⊆ Set.range recov := by
    rintro _ ⟨G, ⟨hG, hsim⟩, rfl⟩
    obtain ⟨A, π, B, hBmem, hBrel⟩ :=
      genericRotatedDesign_similarity_decomposition (by omega : 1 ≤ s) hk hc hdes
        (mem_genericRelativeRotationSet_iff.mp hG)
        (mem_genericRelativeRotationSet_iff.mp hG₀) hsim
    refine ⟨⟨π, fun a ↦ ⟨B a, hBmem a⟩⟩, ?_⟩
    ext i v
    have h0 := hBrel a₀
    have ha₀_one : soToLinearIsometryEquiv (liftRelativeRotations hs G a₀) =
        LinearIsometryEquiv.refl ℝ V := by simp [a₀, liftRelativeRotations]
    rw [ha₀_one] at h0
    have hA_eq : A =
        (B a₀).trans (soToLinearIsometryEquiv (liftRelativeRotations hs G₀ (π a₀))) := by
      ext u; simpa [LinearIsometryEquiv.trans_apply] using
        (congrArg (fun e : V ≃ₗᵢ[ℝ] V ↦ e ((B a₀) u)) h0).symm
    let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
    have hi := hBrel ai
    rw [show liftRelativeRotations hs G ai = G i by simp [ai, liftRelativeRotations]] at hi
    have hstep := congrArg (fun e : V ≃ₗᵢ[ℝ] V ↦ A.symm (e ((B ai) v))) hi
    dsimp only [recov]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] at hstep ⊢
    rw [← hA_eq]; exact hstep
  exact Set.Finite.of_finite_image ((Set.finite_range recov).subset hsub)
    (fun _ _ _ _ hEq ↦ funext fun i ↦ soToLinearIsometryEquiv_injective (congrFun hEq i))

end RelativeOrientationsAndDimension

end GenericModuli

end Papers.arxiv_2610_04136
