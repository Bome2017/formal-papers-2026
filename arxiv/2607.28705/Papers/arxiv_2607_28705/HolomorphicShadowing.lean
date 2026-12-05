module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu and Guting Wang,
   "Shadowing and metric expansivity on Fréchet spaces", arXiv:2607.28705 (staged 2026-07-30),
   https://arxiv.org/abs/2607.28705. Original paper copyright (c) 2026 Xinxing Wu and Guting Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, lemmas, theorems, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace
public import PaperLib.Dynamics.LinearDynamics.Shadowing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Shadowing of Weighted Composition Operators on Holomorphic Function Spaces

This module formalizes Section 2 ("Shadowing on $H(\mathbb{C}^d)$") of Xinxing Wu and Guting Wang,
*"Shadowing and metric expansivity on Fréchet spaces"*, `arXiv:2607.28705` (staged `2026-07-30`).
All declarations reside in `namespace Papers.arxiv_2607_28705`.

We establish the following results:

1. **Sufficient summability criterion on Fréchet spaces**: `shadowing_sufficient_condition`
   proves that a continuous linear automorphism `T : X ≃L[𝕜] X` of a Fréchet space has the linear
   shadowing property (`Dynamics.HasLinearShadowing`) whenever every continuous seminorm `p` admits
   a dominating continuous seminorm `q` with summable forward-iterate decay
   `p ((T ^ k) x) ≤ a k * q x` for `k ≥ 1` and eventual summable decay
   `r ((T ^ k) x) ≤ b k * q x` (`k ≥ N`, `N ≥ 1`) for every continuous seminorm `r`.
2. **Weighted composition automorphisms on $H(\Omega)$**: for an open subset `Ω` of a
   finite-dimensional complex normed space `V`, a biholomorphism `ψ` of `Ω` onto itself, and a
   zero-free holomorphic weight `φ : V → ℂ` on `Ω`, `weightedCompositionCLE` constructs the
   continuous `ℂ`-linear automorphism $T f = \varphi \cdot (f \circ \psi)$ on
   `Complex.holomorphicFunctionsOn V Ω`, along with its explicit inverse evaluation and forward
   iterate product formula `weightedCompositionCLE_pow_apply`.
3. **Compact-open shadowing criterion on $H(\Omega)$**: `hasLinearShadowing_weightedCompositionCLE`
   proves that the weighted composition automorphism has the linear shadowing property under compact
   absorption into a compact target `K₀ ⊆ Ω` with summable cocycle supremum bounds.
4. **Linear shadowing on $H(\mathbb{C}^d)$ and $H(\mathbb{C})$**:
   `hasLinearShadowing_matrixWeightedCompositionCLE` proves that $T f(z) = c f(B z)$ on entire
   functions on $\mathbb{C}^d$ (`EuclideanSpace ℂ (Fin d)`) has the linear shadowing property
   whenever $0 < |c| < 1$ and $B \in \mathrm{GL}_d(\mathbb{C})$ has spectral radius strictly less
   than $1$. Bridging to `TauCeti.holomorphicFunctions ⊤` yields
   `hasLinearShadowing_univariateDilation` answering the $H(\mathbb{C})$-part of Problem A of
   Bernardes et al., accompanied by concrete non-vacuity witnesses in dimensions $d = 2$ and
   $d = 1$.

## Main declarations

- `Papers.arxiv_2607_28705.shadowing_sufficient_condition`: Fréchet-space summability criterion
  for `Dynamics.HasLinearShadowing`.
- `Papers.arxiv_2607_28705.weightedCompositionCLE`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_def`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_apply`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_symm_apply`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_pow_apply`: weighted composition automorphism
  $T f = \varphi \cdot (f \circ \psi)$ on `Complex.holomorphicFunctionsOn V Ω` and its evaluation
  and iterate formulas.
- `Papers.arxiv_2607_28705.hasLinearShadowing_weightedCompositionCLE`: compact-open sufficient
  condition for linear shadowing of `weightedCompositionCLE`.
- `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE`,
  `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE_def`,
  `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE_apply`,
  `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE_symm_apply`,
  `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE_pow_apply`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_matrixWeightedCompositionCLE`: weighted linear
  composition automorphism $T f(z) = c f(B z)$ on entire functions over `EuclideanSpace ℂ (Fin d)`
  and its linear shadowing theorem under spectral radius `< 1`.
- `Papers.arxiv_2607_28705.univariateDilationCLE`,
  `Papers.arxiv_2607_28705.univariateDilationCLE_def`,
  `Papers.arxiv_2607_28705.univariateDilationCLE_apply`,
  `Papers.arxiv_2607_28705.univariateDilationCLE_symm_apply`,
  `Papers.arxiv_2607_28705.univariateDilationCLE_pow_apply`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_univariateDilation`: univariate entire dilation
  automorphism $T f(z) = c f(\lambda z)$ on `TauCeti.holomorphicFunctions ⊤` and its linear
  shadowing property for $0 < |c| < 1$ and $0 < |\lambda| < 1$.
- `Papers.arxiv_2607_28705.halfMatrixGL2`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_matrixWeightedCompositionCLE_witness`,
  `Papers.arxiv_2607_28705.isFrechetSpace_tauCeti_holomorphicFunctions`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_univariateDilation_witness`: concrete
  intended-domain witnesses establishing `IsFrechetSpace`, `Nontrivial`, and
  `Dynamics.HasLinearShadowing` jointly.

## Source correspondence

Corresponds to Section 2 of `JFA-2026-01R1-AMS-submission.tex`:

- `prop:shadowing-sufficient-condition`: `Papers.arxiv_2607_28705.shadowing_sufficient_condition`.
- `eq:weighted-composition-operator`: `Papers.arxiv_2607_28705.weightedCompositionCLE`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_def`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_apply`,
  `Papers.arxiv_2607_28705.weightedCompositionCLE_symm_apply`.
- `eq:Iterated-weighted-composition-operator`:
  `Papers.arxiv_2607_28705.weightedCompositionCLE_pow_apply`.
- `prop:compact-open-shadowing`:
  `Papers.arxiv_2607_28705.hasLinearShadowing_weightedCompositionCLE`.
- `thm:HCd-shadowing`: `Papers.arxiv_2607_28705.matrixWeightedCompositionCLE`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_matrixWeightedCompositionCLE`.
- Section 2, Remark 1 (entire dilations on $H(\mathbb{C})$ and concrete witnesses):
  `Papers.arxiv_2607_28705.univariateDilationCLE`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_univariateDilation`,
  `Papers.arxiv_2607_28705.halfMatrixGL2`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_matrixWeightedCompositionCLE_witness`,
  `Papers.arxiv_2607_28705.isFrechetSpace_tauCeti_holomorphicFunctions`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_univariateDilation_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28705

open Complex Complex.HolomorphicFunctionsOn Dynamics Filter Metric Set TopologicalSpace Topology
open scoped NNReal

/-! ### Fréchet-space summability criterion and topological conjugacy -/

section FrechetShadowingCriterion

/-- Sufficient summability criterion for the linear shadowing property on a Fréchet space: let `X`
be a Fréchet space over a nontrivially normed field `𝕜` and `T : X ≃L[𝕜] X` a continuous linear
automorphism. Suppose that for every continuous seminorm `p` on `X`, there exist a continuous
seminorm `q` on `X` and a summable sequence `a : ℕ → ℝ` such that
(i) `p ((T ^ k) x) ≤ a k * q x` for all `k ≥ 1` and `x : X`, and
(ii) for every continuous seminorm `r` on `X`, there exist `N : ℕ` with `1 ≤ N` and a summable
sequence `b : ℕ → ℝ` such that `r ((T ^ k) x) ≤ b k * q x` for all `k ≥ N` and `x : X`.
Then `T` has the linear shadowing property. -/
theorem shadowing_sufficient_condition {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X] (T : X ≃L[𝕜] X)
    (hsum : ∀ p : Seminorm 𝕜 X, Continuous p →
      ∃ q : Seminorm 𝕜 X, Continuous q ∧
        (∃ a : ℕ → ℝ, Summable a ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : X, p ((T ^ k) x) ≤ a k * q x) ∧
        ∀ r : Seminorm 𝕜 X, Continuous r →
          ∃ N : ℕ, 1 ≤ N ∧ ∃ b : ℕ → ℝ, Summable b ∧
            ∀ k : ℕ, N ≤ k → ∀ x : X, r ((T ^ k) x) ≤ b k * q x) :
    HasLinearShadowing T := by
  refine IsFrechetSpace.hasLinearShadowing_of_seminorm_summable T fun p hp ↦ ?_
  obtain ⟨q, hq, ha, hr⟩ := hsum p hp
  refine ⟨q, hq, ha, fun r hr_cont ↦ ?_⟩
  obtain ⟨N, _, b, hb, hrb⟩ := hr r hr_cont
  exact ⟨N, b, hb, hrb⟩

private def cleConjMonoidHom {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] (E : X ≃L[𝕜] Y) :
    (X ≃L[𝕜] X) →* (Y ≃L[𝕜] Y) where
  toFun A := E.symm.trans (A.trans E)
  map_one' := by
    ext y
    exact E.apply_symm_apply y
  map_mul' A B := by
    ext y
    change E (A (B (E.symm y))) = E (A (E.symm (E (B (E.symm y)))))
    rw [E.symm_apply_apply]

private lemma hasLinearShadowing_conj {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] (E : X ≃L[𝕜] Y)
    {T : X ≃L[𝕜] X} (hT : HasLinearShadowing T) :
    HasLinearShadowing (E.symm.trans (T.trans E)) := by
  let S : Y ≃L[𝕜] Y := cleConjMonoidHom E T
  change HasLinearShadowing S
  have hpow : ∀ (n : ℤ) (x : X), (S ^ n) (E x) = E ((T ^ n) x) := fun n x ↦ by
    have hm : S ^ n = cleConjMonoidHom E (T ^ n) := (map_zpow (cleConjMonoidHom E) T n).symm
    rw [hm]
    change E ((T ^ n) (E.symm (E x))) = E ((T ^ n) x)
    rw [E.symm_apply_apply]
  rw [hasLinearShadowing_iff] at hT ⊢
  intro V hV
  have hEV : E ⁻¹' V ∈ nhds (0 : X) :=
    E.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hV)
  obtain ⟨U, hU, hsh⟩ := hT (E ⁻¹' V) hEV
  have hEU : E.symm ⁻¹' U ∈ nhds (0 : Y) :=
    E.symm.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hU)
  refine ⟨E.symm ⁻¹' U, hEU, fun y hy ↦ ?_⟩
  have hx : IsLinearPseudoTrajectory T U (fun n ↦ E.symm (y n)) := fun n ↦ by
    have hdiff : E.symm (y (n + 1)) - T (E.symm (y n)) = E.symm (y (n + 1) - S (y n)) := by
      rw [map_sub]
      congr 1
      change T (E.symm (y n)) = E.symm (E (T (E.symm (y n))))
      exact (E.symm_apply_apply _).symm
    rw [hdiff]
    exact hy n
  obtain ⟨x₀, hx₀⟩ := hsh (fun n ↦ E.symm (y n)) hx
  refine ⟨E x₀, fun n ↦ ?_⟩
  have hmem : E (E.symm (y n) - (T ^ n) x₀) ∈ V := hx₀ n
  rwa [map_sub, E.apply_symm_apply, ← hpow n x₀] at hmem

end FrechetShadowingCriterion

/-! ### Weighted composition operators on `Complex.holomorphicFunctionsOn V Ω` -/

section TopologicalHelpers

private lemma compactsOfSubset {X : Type*} [TopologicalSpace X] {Ω K₀ : Set X}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ Ω) :
    IsCompact (((↑) : Ω → X) ⁻¹' K₀) := by
  have himg : ((↑) : Ω → X) '' (((↑) : Ω → X) ⁻¹' K₀) = K₀ :=
    Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hK₀_sub)
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
  exact hK₀_comp

private lemma continuousOn_iterate_of_mapsTo {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {ψ : X → X} (hψ : ContinuousOn ψ Ω) (hmaps : MapsTo ψ Ω Ω) :
    ∀ j : ℕ, ContinuousOn (ψ^[j]) Ω
  | 0 => continuousOn_id
  | j + 1 => by
    rw [Function.iterate_succ']
    exact hψ.comp (continuousOn_iterate_of_mapsTo hψ hmaps j) (hmaps.iterate j)

private lemma continuousOn_prod_range {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (g : ℕ → X → ℝ) (hg : ∀ j : ℕ, ContinuousOn (g j) Ω) :
    ∀ k : ℕ, ContinuousOn (fun x ↦ ∏ j ∈ Finset.range k, g j x) Ω
  | 0 => by simpa only [Finset.range_zero, Finset.prod_empty] using continuousOn_const
  | k + 1 => by
    have hmul := (continuousOn_prod_range g hg k).mul (hg k)
    exact hmul.congr fun x _ ↦ (Finset.prod_range_succ (fun j ↦ g j x) k).trans rfl

end TopologicalHelpers

section CompactSeminormSup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma compactSeminorm_finset_sup {Ω : Set V} (s : Finset (Compacts Ω)) :
    s.sup compactSeminorm = compactSeminorm (s.sup id) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty, compactSeminorm_bot, Seminorm.bot_eq_zero]
  | insert K t _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, id_eq, compactSeminorm_sup, ih]

private lemma exists_le_compactSeminorm_of_continuous {Ω : Set V}
    {p : Seminorm ℂ (holomorphicFunctionsOn V Ω)} (hp : Continuous p) :
    ∃ (K : Compacts Ω) (C : ℝ), 0 ≤ C ∧ ∀ f, p f ≤ C * compactSeminorm K f := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous withSeminorms_compactSeminorm p hp
  refine ⟨s.sup id, (C : ℝ), C.coe_nonneg, fun f ↦ ?_⟩
  have hle : p f ≤ (C • s.sup compactSeminorm) f := hC f
  rwa [compactSeminorm_finset_sup] at hle

end CompactSeminormSup

section WeightedComposition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private noncomputable def weightedCompositionCLM {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ_diff : DifferentiableOn ℂ ψ Ω) (hψ_maps : MapsTo ψ Ω Ω) {φ : V → ℂ}
    (hφ : DifferentiableOn ℂ φ Ω) :
    holomorphicFunctionsOn V Ω →L[ℂ] holomorphicFunctionsOn V Ω where
  toFun f :=
    of Ω (fun z ↦ φ z * extend f (ψ z))
      (hφ.mul ((differentiableOn_extend f).comp hψ_diff hψ_maps))
  map_add' f₁ f₂ := by
    ext z
    simp only [Subalgebra.coe_add, ContinuousMap.add_apply, of_apply, extend_add, Pi.add_apply,
      mul_add]
  map_smul' c f := by
    ext z
    simp only [RingHom.id_apply, SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul,
      of_apply, extend_smul, Pi.smul_apply, mul_left_comm]
  cont := by
    have : IsTopologicalRing (holomorphicFunctionsOn V Ω) := isTopologicalRing_of_isOpen hΩ
    let ψ_sub : C(Ω, Ω) :=
      ⟨fun z ↦ ⟨ψ z.1, hψ_maps z.2⟩,
        (hψ_diff.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _⟩
    let precomp : holomorphicFunctionsOn V Ω → holomorphicFunctionsOn V Ω := fun f ↦
      of Ω (fun z ↦ extend f (ψ z)) ((differentiableOn_extend f).comp hψ_diff hψ_maps)
    have hprecomp_cont : Continuous precomp := by
      refine continuous_induced_rng.mpr ?_
      have hval :
          (Subtype.val ∘ precomp) = (ContinuousMap.compRightAlgHom ℂ ℂ ψ_sub) ∘ Subtype.val := by
        ext f z
        exact extend_apply_of_mem f (hψ_maps z.2)
      rw [hval]
      exact (ContinuousMap.compRightAlgHom_continuous ℂ ℂ ψ_sub).comp continuous_subtype_val
    have hmul_eq :
        (fun f : holomorphicFunctionsOn V Ω ↦
          of Ω (fun z ↦ φ z * extend f (ψ z))
            (hφ.mul ((differentiableOn_extend f).comp hψ_diff hψ_maps))) =
          fun f ↦ of Ω φ hφ * precomp f := by
      ext f z
      rfl
    rw [hmul_eq]
    exact continuous_const.mul hprecomp_cont

/-- For an open subset `Ω` of a finite-dimensional complex normed space `V`, a biholomorphism
`ψ` of `Ω` onto itself, and a zero-free `ℂ`-differentiable weight `φ : V → ℂ` on `Ω`,
`weightedCompositionCLE` is the continuous `ℂ`-linear automorphism
$T f = \varphi \cdot (f \circ \psi)$ of `Complex.holomorphicFunctionsOn V Ω`. -/
noncomputable def weightedCompositionCLE {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) :
    holomorphicFunctionsOn V Ω ≃L[ℂ] holomorphicFunctionsOn V Ω := by
  have hψ_iff := isBiholomorphicOn_iff.mp hψ
  let ψ_inv : V → V := Classical.choose hψ.exists_symm
  have hspec := Classical.choose_spec hψ.exists_symm
  have hψ_inv_iff := isBiholomorphicOn_iff.mp hspec.1
  have hleft : LeftInvOn ψ_inv ψ Ω := hspec.2.1
  have hright : RightInvOn ψ_inv ψ Ω := hspec.2.2
  have hφ_inv : DifferentiableOn ℂ (fun z ↦ (φ (ψ_inv z))⁻¹) Ω :=
    (hφ.comp hψ_inv_iff.1 hψ_inv_iff.2.1.mapsTo).inv fun z hz ↦
      hφ0 (ψ_inv z) (hψ_inv_iff.2.1.mapsTo hz)
  refine ContinuousLinearEquiv.equivOfInverse
    (weightedCompositionCLM hΩ hψ_iff.1 hψ_iff.2.1.mapsTo hφ)
    (weightedCompositionCLM hΩ hψ_inv_iff.1 hψ_inv_iff.2.1.mapsTo hφ_inv)
    (fun f ↦ ?_) (fun f ↦ ?_)
  · ext z
    have hz_inv : ψ_inv z.1 ∈ Ω := hψ_inv_iff.2.1.mapsTo z.2
    change (φ (ψ_inv z.1))⁻¹ *
        extend (weightedCompositionCLM hΩ hψ_iff.1 hψ_iff.2.1.mapsTo hφ f) (ψ_inv z.1) = f.1 z
    rw [extend_apply_of_mem _ hz_inv]
    change (φ (ψ_inv z.1))⁻¹ * (φ (ψ_inv z.1) * extend f (ψ (ψ_inv z.1))) = f.1 z
    rw [hright z.2, extend_apply_of_mem f z.2, inv_mul_cancel_left₀ (hφ0 (ψ_inv z.1) hz_inv)]
  · ext z
    have hz_fwd : ψ z.1 ∈ Ω := hψ_iff.2.1.mapsTo z.2
    change φ z.1 *
        extend (weightedCompositionCLM hΩ hψ_inv_iff.1 hψ_inv_iff.2.1.mapsTo hφ_inv f) (ψ z.1) =
      f.1 z
    rw [extend_apply_of_mem _ hz_fwd]
    change φ z.1 * ((φ (ψ_inv (ψ z.1)))⁻¹ * extend f (ψ_inv (ψ z.1))) = f.1 z
    rw [hleft z.2, extend_apply_of_mem f z.2, mul_inv_cancel_left₀ (hφ0 z.1 z.2)]

/-- Definitional formula for `weightedCompositionCLE` in terms of `of` and `extend`. -/
theorem weightedCompositionCLE_def {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) (f : holomorphicFunctionsOn V Ω) :
    weightedCompositionCLE hΩ hψ hφ hφ0 f =
      of Ω (fun z ↦ φ z * extend f (ψ z))
        (hφ.mul ((differentiableOn_extend f).comp
          (isBiholomorphicOn_iff.mp hψ).1 (isBiholomorphicOn_iff.mp hψ).2.1.mapsTo)) := by
  rfl

@[simp, grind =]
theorem weightedCompositionCLE_apply {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) (f : holomorphicFunctionsOn V Ω) (z : Ω) :
    (weightedCompositionCLE hΩ hψ hφ hφ0 f).1 z =
      φ z.1 * f.1 ⟨ψ z.1, (isBiholomorphicOn_iff.mp hψ).2.1.mapsTo z.2⟩ := by
  rw [weightedCompositionCLE_def, of_apply,
    extend_apply_of_mem f ((isBiholomorphicOn_iff.mp hψ).2.1.mapsTo z.2)]

private lemma weightedCompositionCLE_symm_apply_of_rightInvOn {Ω : Set V} (hΩ : IsOpen Ω)
    {ψ : V → V} (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ}
    (hφ : DifferentiableOn ℂ φ Ω) (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) {ψ_inv : V → V}
    (hmaps : MapsTo ψ_inv Ω Ω) (hright : RightInvOn ψ_inv ψ Ω)
    (f : holomorphicFunctionsOn V Ω) (z : Ω) :
    ((weightedCompositionCLE hΩ hψ hφ hφ0).symm f).1 z =
      (φ (ψ_inv z.1))⁻¹ * f.1 ⟨ψ_inv z.1, hmaps z.2⟩ := by
  let g := (weightedCompositionCLE hΩ hψ hφ hφ0).symm f
  have hg : weightedCompositionCLE hΩ hψ hφ hφ0 g = f :=
    (weightedCompositionCLE hΩ hψ hφ hφ0).apply_symm_apply f
  have hval := congrArg (fun h : holomorphicFunctionsOn V Ω ↦ h.1 ⟨ψ_inv z.1, hmaps z.2⟩) hg
  rw [weightedCompositionCLE_apply] at hval
  have hpt :
      (⟨ψ (ψ_inv z.1), (isBiholomorphicOn_iff.mp hψ).2.1.mapsTo (hmaps z.2)⟩ : Ω) = z :=
    Subtype.ext (hright z.2)
  rw [hpt] at hval
  have hne : φ (ψ_inv z.1) ≠ 0 := hφ0 (ψ_inv z.1) (hmaps z.2)
  calc g.1 z = (φ (ψ_inv z.1))⁻¹ * (φ (ψ_inv z.1) * g.1 z) :=
        (inv_mul_cancel_left₀ hne (g.1 z)).symm
    _ = (φ (ψ_inv z.1))⁻¹ * f.1 ⟨ψ_inv z.1, hmaps z.2⟩ := by rw [hval]

/-- Pointwise evaluation of `(weightedCompositionCLE hΩ hψ hφ hφ0).symm` via `Function.invFunOn`:
$(T^{-1} f)(z) = \varphi(\psi^{-1}(z))^{-1} f(\psi^{-1}(z))$. -/
@[simp, grind =]
theorem weightedCompositionCLE_symm_apply {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) (f : holomorphicFunctionsOn V Ω) (z : Ω) :
    ((weightedCompositionCLE hΩ hψ hφ hφ0).symm f).1 z =
      (φ (Function.invFunOn ψ Ω z.1))⁻¹ *
        f.1 ⟨Function.invFunOn ψ Ω z.1,
          Function.invFunOn_mem ((isBiholomorphicOn_iff.mp hψ).2.1.surjOn z.2)⟩ :=
  weightedCompositionCLE_symm_apply_of_rightInvOn hΩ hψ hφ hφ0
    (fun _ hw ↦ Function.invFunOn_mem ((isBiholomorphicOn_iff.mp hψ).2.1.surjOn hw))
    (isBiholomorphicOn_iff.mp hψ).2.1.surjOn.rightInvOn_invFunOn f z

/-- Iterate formula for `weightedCompositionCLE`: for every `k : ℕ`, `f ∈ H(Ω)`, and `z : Ω`,
$(T^k f)(z) = \left(\prod_{j=0}^{k-1} \varphi(\psi^{[j]}(z))\right) f(\psi^{[k]}(z))$. -/
theorem weightedCompositionCLE_pow_apply {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) (k : ℕ) (f : holomorphicFunctionsOn V Ω) (z : Ω) :
    ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f).1 z =
      (∏ j ∈ Finset.range k, φ (ψ^[j] z.1)) *
        f.1 ⟨ψ^[k] z.1, (isBiholomorphicOn_iff.mp hψ).2.1.mapsTo.iterate k z.2⟩ := by
  have hmaps := (isBiholomorphicOn_iff.mp hψ).2.1.mapsTo
  induction k generalizing z with
  | zero =>
    change f.1 z = (∏ j ∈ Finset.range 0, φ (ψ^[j] z.1)) * f.1 z
    rw [Finset.range_zero, Finset.prod_empty, one_mul]
  | succ k ih =>
    have hpow :
        (weightedCompositionCLE hΩ hψ hφ hφ0 ^ (k + 1)) f =
          weightedCompositionCLE hΩ hψ hφ hφ0
            ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f) := by
      rw [pow_succ']
      rfl
    rw [hpow, weightedCompositionCLE_apply, ih ⟨ψ z.1, hmaps z.2⟩, Finset.prod_range_succ']
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
    have hpt :
        (⟨ψ^[k] (ψ z.1), hmaps.iterate k (hmaps z.2)⟩ : Ω) =
          ⟨ψ^[k + 1] z.1, hmaps.iterate (k + 1) z.2⟩ :=
      Subtype.ext (Function.iterate_succ_apply ψ k z.1).symm
    rw [hpt]
    ring

/-! ### Compact-open shadowing criterion for weighted composition operators -/

private lemma compactSeminorm_weightedCompositionCLE_pow_le {Ω : Set V} (hΩ : IsOpen Ω)
    {ψ : V → V} (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ}
    (hφ : DifferentiableOn ℂ φ Ω) (hφ0 : ∀ z ∈ Ω, φ z ≠ 0) (K_sub K₀_sub : Compacts Ω)
    {k : ℕ} {γ : ℝ}
    (hmaps : ∀ x ∈ Subtype.val '' (K_sub : Set Ω), ψ^[k] x ∈ Subtype.val '' (K₀_sub : Set Ω))
    (hsup :
      sSup ((fun x ↦ ∏ j ∈ Finset.range k, ‖φ (ψ^[j] x)‖) ''
        (Subtype.val '' (K_sub : Set Ω))) ≤ γ)
    (f : holomorphicFunctionsOn V Ω) :
    compactSeminorm K_sub ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f) ≤
      γ * compactSeminorm K₀_sub f := by
  have hψ_iff := isBiholomorphicOn_iff.mp hψ
  let K : Set V := Subtype.val '' (K_sub : Set Ω)
  let P : V → ℝ := fun x ↦ ∏ j ∈ Finset.range k, ‖φ (ψ^[j] x)‖
  rcases (K_sub : Set Ω).eq_empty_or_nonempty with h_empty | ⟨z₀, hz₀⟩
  · have hbot : K_sub = ⊥ := Compacts.ext h_empty
    have hK_empty : K = ∅ := by simp [K, h_empty]
    have hγ0 : 0 ≤ γ := by simpa only [P, K, hK_empty, image_empty, Real.sSup_empty] using hsup
    rw [hbot, compactSeminorm_bot, zero_apply]
    exact mul_nonneg hγ0 (apply_nonneg _ f)
  · have hK_comp : IsCompact K := K_sub.isCompact.image continuous_subtype_val
    have hK_sub_Ω : K ⊆ Ω := by
      rintro _ ⟨z, _, rfl⟩
      exact z.2
    have hP_cont : ContinuousOn P K := by
      refine (continuousOn_prod_range (fun j x ↦ ‖φ (ψ^[j] x)‖) (fun j ↦ ?_) k).mono hK_sub_Ω
      exact continuous_norm.comp_continuousOn
        (hφ.continuousOn.comp
          (continuousOn_iterate_of_mapsTo hψ_iff.1.continuousOn hψ_iff.2.1.mapsTo j)
          (hψ_iff.2.1.mapsTo.iterate j))
    have hbdd : BddAbove (P '' K) := hK_comp.bddAbove_image hP_cont
    have hPz : ∀ z ∈ K_sub, P z.1 ≤ γ := fun z hz ↦
      (le_csSup hbdd ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩).trans hsup
    have hγ0 : 0 ≤ γ :=
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _).trans (hPz z₀ hz₀)
    refine (compactSeminorm_le_iff (mul_nonneg hγ0 (apply_nonneg _ f))).mpr fun z hz ↦ ?_
    rw [weightedCompositionCLE_pow_apply, norm_mul, norm_prod]
    obtain ⟨w, hwK₀, hw_eq⟩ := hmaps z.1 ⟨z, hz, rfl⟩
    have hw_sub :
        (⟨ψ^[k] z.1, hψ_iff.2.1.mapsTo.iterate k z.2⟩ : Ω) = w := Subtype.ext hw_eq.symm
    rw [hw_sub]
    exact mul_le_mul (hPz z hz) (norm_apply_le_compactSeminorm f hwK₀) (norm_nonneg _) hγ0

/-- Compact-open sufficient condition for linear shadowing of a weighted composition operator
$T f = \varphi \cdot (f \circ \psi)$ on `Complex.holomorphicFunctionsOn V Ω`: if every compact set
`K ⊆ Ω` admits a compact set `K₀ ⊆ Ω` absorbing forward iterates `ψ^[k](K) ⊆ K₀` with summable
cocycle supremum bounds `(α k)` for `k ≥ 1`, and absorbing eventual iterates `ψ^[k](M) ⊆ K₀` of
every compact `M ⊆ Ω` with summable cocycle supremum bounds `(β k)` for `k ≥ N` (`N ≥ 1`), then
`weightedCompositionCLE hΩ hψ hφ hφ0` has the linear shadowing property. -/
theorem hasLinearShadowing_weightedCompositionCLE {Ω : Set V} (hΩ : IsOpen Ω) {ψ : V → V}
    (hψ : Complex.IsBiholomorphicOn ψ Ω Ω) {φ : V → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hφ0 : ∀ z ∈ Ω, φ z ≠ 0)
    (hshad : ∀ K : Set V, IsCompact K → K ⊆ Ω →
      ∃ K₀ : Set V, IsCompact K₀ ∧ K₀ ⊆ Ω ∧
        (∃ α : ℕ → ℝ, Summable α ∧ ∀ k : ℕ, 1 ≤ k →
          (∀ x ∈ K, ψ^[k] x ∈ K₀) ∧
            sSup ((fun x ↦ ∏ j ∈ Finset.range k, ‖φ (ψ^[j] x)‖) '' K) ≤ α k) ∧
        ∀ M : Set V, IsCompact M → M ⊆ Ω →
          ∃ N : ℕ, 1 ≤ N ∧ ∃ β : ℕ → ℝ, Summable β ∧ ∀ k : ℕ, N ≤ k →
            (∀ x ∈ M, ψ^[k] x ∈ K₀) ∧
              sSup ((fun x ↦ ∏ j ∈ Finset.range k, ‖φ (ψ^[j] x)‖) '' M) ≤ β k) :
    Dynamics.HasLinearShadowing (weightedCompositionCLE hΩ hψ hφ hφ0) := by
  have : IsFrechetSpace ℂ (holomorphicFunctionsOn V Ω) := isFrechetSpace_holomorphicFunctionsOn hΩ
  refine shadowing_sufficient_condition (weightedCompositionCLE hΩ hψ hφ hφ0)
    fun p hp ↦ ?_
  obtain ⟨K_sub, C, hC0, hp_le⟩ := exists_le_compactSeminorm_of_continuous hp
  let K : Set V := Subtype.val '' (K_sub : Set Ω)
  have hK_comp : IsCompact K := K_sub.isCompact.image continuous_subtype_val
  have hK_sub : K ⊆ Ω := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  obtain ⟨K₀, hK₀_comp, hK₀_sub, ⟨α, hα_sum, hα⟩, hM_all⟩ := hshad K hK_comp hK_sub
  let K₀_sub : Compacts Ω := ⟨Subtype.val ⁻¹' K₀, compactsOfSubset hK₀_comp hK₀_sub⟩
  have hK₀_img : Subtype.val '' (K₀_sub : Set Ω) = K₀ :=
    Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hK₀_sub)
  refine ⟨compactSeminorm K₀_sub, continuous_compactSeminorm K₀_sub,
    ⟨fun k ↦ C * α k, hα_sum.mul_left C, fun k hk f ↦ ?_⟩, fun r hr ↦ ?_⟩
  · obtain ⟨hmaps, hsup⟩ := hα k hk
    have hmaps' : ∀ x ∈ K, ψ^[k] x ∈ Subtype.val '' (K₀_sub : Set Ω) := by
      rwa [hK₀_img]
    calc p ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f)
        ≤ C * compactSeminorm K_sub ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f) := hp_le _
      _ ≤ C * (α k * compactSeminorm K₀_sub f) :=
          mul_le_mul_of_nonneg_left
            (compactSeminorm_weightedCompositionCLE_pow_le hΩ hψ hφ hφ0 K_sub K₀_sub hmaps' hsup f)
            hC0
      _ = (C * α k) * compactSeminorm K₀_sub f := (mul_assoc _ _ _).symm
  · obtain ⟨M_sub, D, hD0, hr_le⟩ := exists_le_compactSeminorm_of_continuous hr
    let M : Set V := Subtype.val '' (M_sub : Set Ω)
    have hM_comp : IsCompact M := M_sub.isCompact.image continuous_subtype_val
    have hM_sub : M ⊆ Ω := by
      rintro _ ⟨z, _, rfl⟩
      exact z.2
    obtain ⟨N, hN1, β, hβ_sum, hβ⟩ := hM_all M hM_comp hM_sub
    refine ⟨N, hN1, fun k ↦ D * β k, hβ_sum.mul_left D, fun k hk f ↦ ?_⟩
    obtain ⟨hmaps, hsup⟩ := hβ k hk
    have hmaps' : ∀ x ∈ M, ψ^[k] x ∈ Subtype.val '' (K₀_sub : Set Ω) := by
      rwa [hK₀_img]
    calc r ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f)
        ≤ D * compactSeminorm M_sub ((weightedCompositionCLE hΩ hψ hφ hφ0 ^ k) f) := hr_le _
      _ ≤ D * (β k * compactSeminorm K₀_sub f) :=
          mul_le_mul_of_nonneg_left
            (compactSeminorm_weightedCompositionCLE_pow_le hΩ hψ hφ hφ0 M_sub K₀_sub hmaps' hsup f)
            hD0
      _ = (D * β k) * compactSeminorm K₀_sub f := (mul_assoc _ _ _).symm

end WeightedComposition

/-! ### Entire weighted composition operators $T f(z) = c f(B z)$ on $\mathbb{C}^d$ -/

section MatrixWeightedComposition

private noncomputable def toEuclideanCLE (d : ℕ) (B : Matrix.GeneralLinearGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) ≃L[ℂ] EuclideanSpace ℂ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val)
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (↑B⁻¹ : Matrix (Fin d) (Fin d) ℂ))
    (fun x ↦ by
      change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (↑B⁻¹ : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val) x = x
      rw [← map_mul, Units.inv_mul, map_one]
      rfl)
    (fun x ↦ by
      change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val *
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (↑B⁻¹ : Matrix (Fin d) (Fin d) ℂ)) x = x
      rw [← map_mul, Units.mul_inv, map_one]
      rfl)

private lemma isBiholomorphicOn_toEuclideanCLM (d : ℕ)
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ) :
    Complex.IsBiholomorphicOn
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val) Set.univ Set.univ := by
  have h := (toEuclideanCLE d B).isBiholomorphicOn Set.univ
  rwa [Set.image_univ_of_surjective (toEuclideanCLE d B).surjective] at h

/-- For `d : ℕ`, a nonzero complex scalar `c ≠ 0`, and an invertible complex matrix
`B : Matrix.GeneralLinearGroup (Fin d) ℂ`, `matrixWeightedCompositionCLE` is the continuous
`ℂ`-linear automorphism $T f(z) = c f(B z)$ of entire functions on `EuclideanSpace ℂ (Fin d)`. -/
noncomputable def matrixWeightedCompositionCLE (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ) :
    holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ ≃L[ℂ]
      holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ :=
  weightedCompositionCLE isOpen_univ (isBiholomorphicOn_toEuclideanCLM d B)
    (differentiableOn_const c) (fun _ _ ↦ hc)

/-- Definitional characterization of `matrixWeightedCompositionCLE` via `of` and `extend`. -/
theorem matrixWeightedCompositionCLE_def (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ) :
    matrixWeightedCompositionCLE d c hc B f =
      of Set.univ
        (fun z ↦ c * extend f (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val z))
        ((differentiableOn_const c).mul
          ((differentiableOn_extend f).comp
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val).differentiable.differentiableOn
            (mapsTo_univ _ _))) := by
  ext z
  change (weightedCompositionCLE isOpen_univ (isBiholomorphicOn_toEuclideanCLM d B)
    (differentiableOn_const c) (fun _ _ ↦ hc) f).1 z = _
  rw [weightedCompositionCLE_apply, of_apply, extend_apply_of_mem f trivial]

@[simp, grind =]
theorem matrixWeightedCompositionCLE_apply (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ)
    (z : (Set.univ : Set (EuclideanSpace ℂ (Fin d)))) :
    (matrixWeightedCompositionCLE d c hc B f).1 z =
      c * f.1 ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val z.1, trivial⟩ := by
  change (weightedCompositionCLE isOpen_univ (isBiholomorphicOn_toEuclideanCLM d B)
    (differentiableOn_const c) (fun _ _ ↦ hc) f).1 z = _
  rw [weightedCompositionCLE_apply]

@[simp, grind =]
theorem matrixWeightedCompositionCLE_symm_apply (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ)
    (z : (Set.univ : Set (EuclideanSpace ℂ (Fin d)))) :
    ((matrixWeightedCompositionCLE d c hc B).symm f).1 z =
      c⁻¹ *
        f.1 ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
          (↑B⁻¹ : Matrix (Fin d) (Fin d) ℂ) z.1, trivial⟩ :=
  weightedCompositionCLE_symm_apply_of_rightInvOn isOpen_univ
    (isBiholomorphicOn_toEuclideanCLM d B) (differentiableOn_const c) (fun _ _ ↦ hc)
    (mapsTo_univ _ _) (fun x _ ↦ (toEuclideanCLE d B).apply_symm_apply x) f z

/-- Iterate formula for `matrixWeightedCompositionCLE`:
$(T^k f)(z) = c^k f(B^k z)$ for all `k : ℕ`. -/
theorem matrixWeightedCompositionCLE_pow_apply (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (B : Matrix.GeneralLinearGroup (Fin d) ℂ) (k : ℕ)
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin d)) Set.univ)
    (z : (Set.univ : Set (EuclideanSpace ℂ (Fin d)))) :
    ((matrixWeightedCompositionCLE d c hc B ^ k) f).1 z =
      c ^ k * f.1 ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (B.val ^ k) z.1, trivial⟩ := by
  change ((weightedCompositionCLE isOpen_univ (isBiholomorphicOn_toEuclideanCLM d B)
    (differentiableOn_const c) (fun _ _ ↦ hc) ^ k) f).1 z = _
  rw [weightedCompositionCLE_pow_apply, Finset.prod_const, Finset.card_range]
  congr 2
  refine Subtype.ext ?_
  rw [← Dynamics.clm_pow_apply_eq_iterate
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B.val) k z.1, ← map_pow]

private lemma sSup_const_prod_image_le {X : Type*} (S : Set X) (c : ℂ) (k : ℕ) :
    sSup ((fun _ : X ↦ ∏ _j ∈ Finset.range k, ‖c‖) '' S) ≤ ‖c‖ ^ k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [image_empty, Real.sSup_empty]
    positivity
  · refine csSup_le ⟨∏ _j ∈ Finset.range k, ‖c‖, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨_, _, rfl⟩
    rw [Finset.prod_const, Finset.card_range]

/-- **Linear shadowing for entire weighted composition operators on $\mathbb{C}^d$**: if
`0 < ‖c‖ < 1` and `B : Matrix.GeneralLinearGroup (Fin d) ℂ` has spectral radius strictly less than
`1`, then $T f(z) = c f(B z)$ on entire functions over `EuclideanSpace ℂ (Fin d)` has the linear
shadowing property. -/
theorem hasLinearShadowing_matrixWeightedCompositionCLE {d : ℕ} {c : ℂ} (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (hB : spectralRadius ℂ (B : Matrix (Fin d) (Fin d) ℂ) < 1) :
    Dynamics.HasLinearShadowing (matrixWeightedCompositionCLE d c (norm_pos_iff.mp hc0) B) := by
  open scoped Matrix.Norms.L2Operator in
  let A : Matrix (Fin d) (Fin d) ℂ := B
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℂ) := FiniteDimensional.completeSpace ℂ _
  have hgr_lt : gelfandRadius A < 1 := by
    rw [_root_.spectrum.spectralRadius_eq_gelfandRadius] at hB
    exact ENNReal.ofReal_lt_one.mp hB
  have hgr_nonneg : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
  let r : ℝ := (gelfandRadius A + 1) / 2
  have hr_gt : gelfandRadius A < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, hC_pos, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hr_gt
  have hiter_norm : ∀ (n : ℕ) (x : EuclideanSpace ℂ (Fin d)),
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A)^[n] x‖ ≤ C * r ^ n * ‖x‖ := fun n x ↦ by
    rw [← Dynamics.clm_pow_apply_eq_iterate
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A) n x, ← map_pow]
    calc ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (A ^ n) x‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (A ^ n)‖ * ‖x‖ :=
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (A ^ n)).le_opNorm x
      _ = ‖A ^ n‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (C * r ^ n) * ‖x‖ := mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg x)
  have hc_sum : Summable (fun k : ℕ ↦ ‖c‖ ^ k) := summable_geometric_of_lt_one hc0.le hc1
  have : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℝ (EuclideanSpace ℂ (Fin d))
  refine hasLinearShadowing_weightedCompositionCLE isOpen_univ
    (isBiholomorphicOn_toEuclideanCLM d B) (differentiableOn_const c)
    (fun _ _ ↦ norm_pos_iff.mp hc0) fun K hK _ ↦ ?_
  obtain ⟨RK₀, hRK₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin d))
  let RK : ℝ := max RK₀ 1
  have : 0 < RK := lt_of_lt_of_le zero_lt_one (le_max_right RK₀ 1)
  let R : ℝ := max (C * RK) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right (C * RK) 1)
  refine ⟨closedBall 0 R, isCompact_closedBall 0 R, subset_univ _,
    ⟨fun k ↦ ‖c‖ ^ k, hc_sum, fun k _ ↦ ⟨fun x hx ↦ ?_, sSup_const_prod_image_le K c k⟩⟩,
    fun M hM _ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff]
    have hx_le : ‖x‖ ≤ RK := (mem_closedBall_zero_iff.mp (hRK₀ hx)).trans (le_max_left RK₀ 1)
    have hrk : r ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_lt_one.le
    calc ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A)^[k] x‖
        ≤ C * r ^ k * ‖x‖ := hiter_norm k x
      _ ≤ C * 1 * RK := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrk hC_pos.le) hx_le (norm_nonneg x) ?_
          positivity
      _ = C * RK := by ring
      _ ≤ R := le_max_left (C * RK) 1
  · obtain ⟨RM₀, hRM₀⟩ := hM.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin d))
    let RM : ℝ := max RM₀ 1
    have hlim : Tendsto (fun k : ℕ ↦ C * RM * r ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul (C * RM)
    obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp hlim).2 R hR_pos |> eventually_atTop.mp
    refine ⟨max N₀ 1, le_max_right N₀ 1, fun k ↦ ‖c‖ ^ k, hc_sum,
      fun k hk ↦ ⟨fun x hx ↦ ?_, sSup_const_prod_image_le M c k⟩⟩
    rw [mem_closedBall_zero_iff]
    have hx_le : ‖x‖ ≤ RM := (mem_closedBall_zero_iff.mp (hRM₀ hx)).trans (le_max_left RM₀ 1)
    have hkN₀ : N₀ ≤ k := (le_max_left N₀ 1).trans hk
    calc ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A)^[k] x‖
        ≤ C * r ^ k * ‖x‖ := hiter_norm k x
      _ ≤ C * r ^ k * RM :=
          mul_le_mul_of_nonneg_left hx_le (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le k))
      _ = C * RM * r ^ k := by ring
      _ ≤ R := (hN₀ k hkN₀).le

end MatrixWeightedComposition

/-! ### Univariate entire dilations on `TauCeti.holomorphicFunctions ⊤` and concrete witnesses -/

section UnivariateDilationAndWitnesses

private noncomputable def mulConstCLE (lam : ℂ) (hlam : lam ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.mul ℂ ℂ lam)
    (ContinuousLinearMap.mul ℂ ℂ lam⁻¹)
    (fun z ↦ inv_mul_cancel_left₀ hlam z)
    (fun z ↦ mul_inv_cancel_left₀ hlam z)

private lemma isBiholomorphicOn_mulConst (lam : ℂ) (hlam : lam ≠ 0) :
    Complex.IsBiholomorphicOn (fun z : ℂ ↦ lam * z) ((⊤ : Opens ℂ) : Set ℂ)
      ((⊤ : Opens ℂ) : Set ℂ) := by
  have htop : ((⊤ : Opens ℂ) : Set ℂ) = Set.univ := rfl
  rw [htop]
  have h := (mulConstCLE lam hlam).isBiholomorphicOn Set.univ
  rwa [Set.image_univ_of_surjective (mulConstCLE lam hlam).surjective] at h

/-- For nonzero scalars `c, lam : ℂ`, `univariateDilationCLE` is the continuous `ℂ`-linear
automorphism $T f(z) = c f(\lambda z)$ on the Fréchet algebra `TauCeti.holomorphicFunctions ⊤` of
entire functions on `ℂ`, constructed by conjugating `weightedCompositionCLE` via
`continuousLinearEquivTauCeti ⊤`. -/
noncomputable def univariateDilationCLE (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0) :
    TauCeti.holomorphicFunctions ⊤ ≃L[ℂ] TauCeti.holomorphicFunctions ⊤ :=
  (continuousLinearEquivTauCeti ⊤).symm.trans
    ((weightedCompositionCLE (⊤ : Opens ℂ).isOpen (isBiholomorphicOn_mulConst lam hlam)
      (differentiableOn_const c) (fun _ _ ↦ hc)).trans (continuousLinearEquivTauCeti ⊤))

@[simp, grind =]
theorem univariateDilationCLE_apply (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (f : TauCeti.holomorphicFunctions ⊤) (z : (⊤ : Opens ℂ)) :
    (univariateDilationCLE c lam hc hlam f).1 z = c * f.1 ⟨lam * z.1, trivial⟩ :=
  weightedCompositionCLE_apply (⊤ : Opens ℂ).isOpen (isBiholomorphicOn_mulConst lam hlam)
    (differentiableOn_const c) (fun _ _ ↦ hc) ((continuousLinearEquivTauCeti ⊤).symm f) z

/-- Definitional formula for `univariateDilationCLE` via `continuousLinearEquivTauCeti ⊤`. -/
theorem univariateDilationCLE_def (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (f : TauCeti.holomorphicFunctions ⊤) :
    univariateDilationCLE c lam hc hlam f =
      continuousLinearEquivTauCeti ⊤
        (of ((⊤ : Opens ℂ) : Set ℂ)
          (fun z ↦ c * extend ((continuousLinearEquivTauCeti ⊤).symm f) (lam * z))
          ((differentiableOn_const c).mul
            ((differentiableOn_extend ((continuousLinearEquivTauCeti ⊤).symm f)).comp
              (differentiable_id.const_mul lam).differentiableOn
              (fun _ _ ↦ Opens.mem_top _)))) := by
  apply Subtype.ext
  ext z
  rw [univariateDilationCLE_apply]
  change _ = c * extend ((continuousLinearEquivTauCeti ⊤).symm f) (lam * z.1)
  rw [extend_apply_of_mem ((continuousLinearEquivTauCeti ⊤).symm f) (Opens.mem_top _)]
  rfl

@[simp, grind =]
theorem univariateDilationCLE_symm_apply (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (f : TauCeti.holomorphicFunctions ⊤) (z : (⊤ : Opens ℂ)) :
    ((univariateDilationCLE c lam hc hlam).symm f).1 z = c⁻¹ * f.1 ⟨lam⁻¹ * z.1, trivial⟩ :=
  weightedCompositionCLE_symm_apply_of_rightInvOn (⊤ : Opens ℂ).isOpen
    (isBiholomorphicOn_mulConst lam hlam) (differentiableOn_const c) (fun _ _ ↦ hc)
    (fun _ _ ↦ trivial) (fun x _ ↦ mul_inv_cancel_left₀ hlam x)
    ((continuousLinearEquivTauCeti ⊤).symm f) z

/-- Iterate formula for `univariateDilationCLE`:
$(T^k f)(z) = c^k f(\lambda^k z)$ for all `k : ℕ`. -/
theorem univariateDilationCLE_pow_apply (c lam : ℂ) (hc : c ≠ 0) (hlam : lam ≠ 0) (k : ℕ)
    (f : TauCeti.holomorphicFunctions ⊤) (z : (⊤ : Opens ℂ)) :
    ((univariateDilationCLE c lam hc hlam ^ k) f).1 z =
      c ^ k * f.1 ⟨lam ^ k * z.1, trivial⟩ := by
  induction k generalizing z with
  | zero =>
    change f.1 z = c ^ 0 * f.1 ⟨lam ^ 0 * z.1, trivial⟩
    simp
  | succ k ih =>
    have hpow :
        (univariateDilationCLE c lam hc hlam ^ (k + 1)) f =
          univariateDilationCLE c lam hc hlam ((univariateDilationCLE c lam hc hlam ^ k) f) := by
      rw [pow_succ']
      rfl
    rw [hpow, univariateDilationCLE_apply, ih ⟨lam * z.1, trivial⟩]
    have hpt :
        (⟨lam ^ k * (lam * z.1), trivial⟩ : (⊤ : Opens ℂ)) = ⟨lam ^ (k + 1) * z.1, trivial⟩ :=
      Subtype.ext (by ring)
    rw [hpt]
    ring

private noncomputable def scalarMatrixGL (d : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    Matrix.GeneralLinearGroup (Fin d) ℂ where
  val := lam • (1 : Matrix (Fin d) (Fin d) ℂ)
  inv := lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
  val_inv := by
    rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hlam, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hlam, one_smul]

private lemma spectralRadius_smul_one_lt_one (d : ℕ) {lam : ℂ} (hlam1 : ‖lam‖ < 1) :
    spectralRadius ℂ (lam • (1 : Matrix (Fin d) (Fin d) ℂ)) < 1 := by
  open scoped Matrix.Norms.L2Operator in
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [_root_.spectrum.spectralRadius_eq_gelfandRadius]
  refine ENNReal.ofReal_lt_one.mpr ?_
  have hdiag :
      lam • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ : Fin d ↦ lam) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  calc gelfandRadius (lam • (1 : Matrix (Fin d) (Fin d) ℂ))
      ≤ ‖lam • (1 : Matrix (Fin d) (Fin d) ℂ)‖ := gelfandRadius_le_norm _
    _ = ‖Matrix.diagonal (fun _ : Fin d ↦ lam)‖ := by rw [hdiag]
    _ = ‖fun _ : Fin d ↦ lam‖ := Matrix.l2_opNorm_diagonal _
    _ ≤ ‖lam‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg lam)).mpr fun _ ↦ le_rfl
    _ < 1 := hlam1

private noncomputable def euclideanFinOneToComplexCLE : EuclideanSpace ℂ (Fin 1) ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (EuclideanSpace.proj (0 : Fin 1))
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)))
    (fun v ↦ by
      ext i
      rw [Subsingleton.elim i 0]
      simp)
    (fun z ↦ by simp)

private noncomputable def precompCLM {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] {Ω₁ : Set V₁} {Ω₂ : Set V₂} {g : V₁ → V₂}
    (hg : DifferentiableOn ℂ g Ω₁) (hmaps : MapsTo g Ω₁ Ω₂) :
    holomorphicFunctionsOn V₂ Ω₂ →L[ℂ] holomorphicFunctionsOn V₁ Ω₁ where
  toFun f := of Ω₁ (fun z ↦ extend f (g z)) ((differentiableOn_extend f).comp hg hmaps)
  map_add' f₁ f₂ := by
    ext z
    simp only [Subalgebra.coe_add, ContinuousMap.add_apply, of_apply, extend_add, Pi.add_apply]
  map_smul' c f := by
    ext z
    simp only [RingHom.id_apply, SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul,
      of_apply, extend_smul, Pi.smul_apply]
  cont := by
    let g_sub : C(Ω₁, Ω₂) :=
      ⟨fun z ↦ ⟨g z.1, hmaps z.2⟩,
        (hg.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _⟩
    refine continuous_induced_rng.mpr ?_
    have hval :
        (Subtype.val ∘
          fun f : holomorphicFunctionsOn V₂ Ω₂ ↦
            of Ω₁ (fun z ↦ extend f (g z)) ((differentiableOn_extend f).comp hg hmaps)) =
          (ContinuousMap.compRightAlgHom ℂ ℂ g_sub) ∘ Subtype.val := by
      ext f z
      exact extend_apply_of_mem f (hmaps z.2)
    rw [hval]
    exact (ContinuousMap.compRightAlgHom_continuous ℂ ℂ g_sub).comp continuous_subtype_val

private noncomputable def entireFinOneToTauCetiCLE :
    holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 1)) Set.univ ≃L[ℂ]
      TauCeti.holomorphicFunctions ⊤ := by
  let e := euclideanFinOneToComplexCLE
  let pull := precompCLM (Ω₁ := ((⊤ : Opens ℂ) : Set ℂ)) (Ω₂ := Set.univ)
    e.symm.differentiable.differentiableOn (mapsTo_univ _ _)
  let push := precompCLM (Ω₁ := Set.univ) (Ω₂ := ((⊤ : Opens ℂ) : Set ℂ))
    e.differentiable.differentiableOn (fun _ _ ↦ Opens.mem_top _)
  exact (ContinuousLinearEquiv.equivOfInverse pull push
    (fun f ↦ by
      ext v
      change extend (pull f) (e v.1) = f.1 v
      rw [extend_apply_of_mem (pull f) (Opens.mem_top _)]
      change extend f (e.symm (e v.1)) = f.1 v
      rw [e.symm_apply_apply, extend_apply_of_mem f v.2])
    (fun f ↦ by
      ext z
      change extend (push f) (e.symm z.1) = f.1 z
      rw [extend_apply_of_mem (push f) trivial]
      change extend f (e (e.symm z.1)) = f.1 z
      rw [e.apply_symm_apply, extend_apply_of_mem f z.2])).trans
    (continuousLinearEquivTauCeti ⊤)

private lemma entireFinOneToTauCetiCLE_apply
    (f : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 1)) Set.univ) (z : (⊤ : Opens ℂ)) :
    (entireFinOneToTauCetiCLE f).1 z = f.1 ⟨euclideanFinOneToComplexCLE.symm z.1, trivial⟩ :=
  extend_apply_of_mem f trivial

private lemma entireFinOneToTauCetiCLE_symm_apply
    (f : TauCeti.holomorphicFunctions ⊤) (v : (Set.univ : Set (EuclideanSpace ℂ (Fin 1)))) :
    (entireFinOneToTauCetiCLE.symm f).1 v = f.1 ⟨euclideanFinOneToComplexCLE v.1, trivial⟩ :=
  extend_apply_of_mem ((continuousLinearEquivTauCeti ⊤).symm f) trivial

/-- **Linear shadowing for univariate entire dilations on $H(\mathbb{C})$**: for `c, lam : ℂ` with
`0 < ‖c‖ < 1` and `0 < ‖lam‖ < 1`, the dilation operator $T f(z) = c f(\lambda z)$ on
`TauCeti.holomorphicFunctions ⊤` has the linear shadowing property. -/
theorem hasLinearShadowing_univariateDilation {c lam : ℂ} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    Dynamics.HasLinearShadowing
      (univariateDilationCLE c lam (norm_pos_iff.mp hc0) (norm_pos_iff.mp hlam0)) := by
  have hc : c ≠ 0 := norm_pos_iff.mp hc0
  have hlam : lam ≠ 0 := norm_pos_iff.mp hlam0
  let B₁ : Matrix.GeneralLinearGroup (Fin 1) ℂ := scalarMatrixGL 1 lam hlam
  have hspec : spectralRadius ℂ (B₁ : Matrix (Fin 1) (Fin 1) ℂ) < 1 :=
    spectralRadius_smul_one_lt_one 1 hlam1
  have hmat := hasLinearShadowing_matrixWeightedCompositionCLE hc0 hc1 B₁ hspec
  have hconj := hasLinearShadowing_conj entireFinOneToTauCetiCLE hmat
  have heq :
      entireFinOneToTauCetiCLE.symm.trans
        ((matrixWeightedCompositionCLE 1 c hc B₁).trans entireFinOneToTauCetiCLE) =
        univariateDilationCLE c lam hc hlam := by
    refine DFunLike.ext _ _ fun f ↦ Subtype.ext <| ContinuousMap.ext fun z ↦ ?_
    rw [univariateDilationCLE_apply]
    change (entireFinOneToTauCetiCLE
        (matrixWeightedCompositionCLE 1 c hc B₁ (entireFinOneToTauCetiCLE.symm f))).1 z =
      c * f.1 ⟨lam * z.1, trivial⟩
    rw [entireFinOneToTauCetiCLE_apply, matrixWeightedCompositionCLE_apply,
      entireFinOneToTauCetiCLE_symm_apply]
    congr 2
    refine Subtype.ext ?_
    change (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (lam • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (z.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℂ))) 0 = lam * z.1
    rw [map_smul, map_smul, map_one]
    simp [mul_comm]
  rwa [← heq]

/-- The halving scalar matrix `(1 / 2 : ℂ) • 1` in `Matrix.GeneralLinearGroup (Fin 2) ℂ`, with
inverse `(2 : ℂ) • 1`. -/
noncomputable def halfMatrixGL2 : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  inv := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  val_inv := by rw [smul_mul_smul_comm, one_mul]; norm_num
  inv_val := by rw [smul_mul_smul_comm, one_mul]; norm_num

/-- Definitional underlying matrix of `halfMatrixGL2`. -/
theorem halfMatrixGL2_def :
    halfMatrixGL2.val = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

@[simp, grind =]
theorem halfMatrixGL2_val :
    (halfMatrixGL2 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Underlying matrix of `halfMatrixGL2⁻¹`. -/
@[grind =]
theorem halfMatrixGL2_inv_val :
    (↑halfMatrixGL2⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Concrete two-dimensional non-vacuity witness (`d = 2`, `c = 1 / 2`, `B = (1 / 2) • 1`): the
algebra `Complex.holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ` is a nontrivial
Fréchet space over `ℂ`, and `matrixWeightedCompositionCLE 2 (1 / 2) _ halfMatrixGL2` has the linear
shadowing property. -/
theorem hasLinearShadowing_matrixWeightedCompositionCLE_witness :
    IsFrechetSpace ℂ (holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ) ∧
      Nontrivial (holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ) ∧
      Dynamics.HasLinearShadowing
        (matrixWeightedCompositionCLE 2 (1 / 2) (div_ne_zero one_ne_zero two_ne_zero)
          halfMatrixGL2) := by
  have hc0 : 0 < ‖(1 / 2 : ℂ)‖ := by norm_num
  have hc1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hB : spectralRadius ℂ (halfMatrixGL2 : Matrix (Fin 2) (Fin 2) ℂ) < 1 :=
    spectralRadius_smul_one_lt_one 2 hc1
  exact ⟨isFrechetSpace_holomorphicFunctionsOn isOpen_univ, inferInstance,
    hasLinearShadowing_matrixWeightedCompositionCLE hc0 hc1 halfMatrixGL2 hB⟩

/-- For every open subset `U : Opens ℂ`, `TauCeti.holomorphicFunctions U` with the subspace
compact-open topology is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_tauCeti_holomorphicFunctions (U : Opens ℂ) :
    IsFrechetSpace ℂ (TauCeti.holomorphicFunctions U) := by
  have hC : IsFrechetSpace ℂ C((U : Set ℂ), ℂ) := isFrechetSpace_continuousMap U.isOpen
  have hsub : IsFrechetSpace ℂ (TauCeti.holomorphicFunctions U).toSubmodule :=
    @IsFrechetSpace.submodule_of_isClosed ℂ C((U : Set ℂ), ℂ) _ _ _ _ hC
      (TauCeti.holomorphicFunctions U).toSubmodule (TauCeti.isClosed_holomorphicFunctions U)
  exact
    { polynormableSpace := inferInstance
      isUniformAddGroup := hsub.isUniformAddGroup
      firstCountableTopology := hsub.firstCountableTopology
      t2Space := hsub.t2Space
      completeSpace := hsub.completeSpace }

/-- Concrete univariate non-vacuity witness (`c = 1 / 2`, `lam = 1 / 2` on
`TauCeti.holomorphicFunctions ⊤`): `TauCeti.holomorphicFunctions ⊤` is a nontrivial Fréchet space
over `ℂ`, and `univariateDilationCLE (1 / 2) (1 / 2) _ _` has the linear shadowing property. -/
theorem hasLinearShadowing_univariateDilation_witness :
    IsFrechetSpace ℂ (TauCeti.holomorphicFunctions ⊤) ∧
      Nontrivial (TauCeti.holomorphicFunctions ⊤) ∧
      Dynamics.HasLinearShadowing
        (univariateDilationCLE (1 / 2) (1 / 2)
          (div_ne_zero one_ne_zero two_ne_zero) (div_ne_zero one_ne_zero two_ne_zero)) := by
  have hnt : Nontrivial (TauCeti.holomorphicFunctions ⊤) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one
      (congrArg (fun f : TauCeti.holomorphicFunctions ⊤ ↦ f.1 ⟨0, trivial⟩) h)⟩⟩
  have hc0 : 0 < ‖(1 / 2 : ℂ)‖ := by norm_num
  have hc1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact ⟨isFrechetSpace_tauCeti_holomorphicFunctions ⊤, hnt,
    hasLinearShadowing_univariateDilation hc0 hc1 hc0 hc1⟩

end UnivariateDilationAndWitnesses

end Papers.arxiv_2607_28705
