module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "Induced
   dynamics and quasifactors for minimal equicontinuous actions on Stone spaces",
   arXiv:2602.11034, https://arxiv.org/abs/2602.11034. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11034.RegularRecurrence
public import Papers.arxiv_2602_11034.Hyperspaces

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Measure Quasifactors of Subodometers (`arXiv:2602.11034`)

Formalizes Section 5 (`main.tex:1219-1433`) and Introduction Theorem (i)-(iii) for
`RegularProbabilityMeasure X` (`main.tex:179-189`) of María Isabel Cortez and Till Hauser,
*"Induced dynamics and quasifactors for minimal equicontinuous actions on Stone spaces"*
(`arXiv:2602.11034`).

## Main declarations

- `lem_measureConstructionAndControl` (`lem:measureConstructionAndControl`): conditioned
  measures `μ Γ` and weak-* entourages `η Γ` with prescribed stabilizers and return sets.
- `lem_factorMapControl` (`lem:factorMapControl`): characterization of pointed factor maps by
  return-set inclusions.
- `exists_mQuasifactor_areConjugated_of_isFactorOf` (`the:factorsAreMQuasifactors`, Intro (i)):
  every Hausdorff factor of a subodometer is conjugated to an `M`-quasifactor.
- `lem_odometer_regularRecurrenceInCX`, `lem_odometer_regularRecurrenceInCX_pointwise`,
  `lem_odometer_uniformRegularRecurrence_eigenvalue`
  (`lem:odometerUniformRegularRecurrenceEigenvalueChoice`): eigenvalue-controlled regular
  recurrence on `C(X, ℝ)` and `RegularProbabilityMeasure X` for odometers.
- `isFactorOf_of_isMQuasifactor_of_isOdometer`, `mQuasifactor_iff_isFactorOf_of_isOdometer`
  (`the:forOdometersComponentsMXfactor`, Intro (ii)): for odometers, `M`-quasifactors agree
  with factors up to conjugacy.
- `isFactorOf_envelopingOdometer_of_isMQuasifactor`
  (`cor:measureQuasifactorsAreFactorsOfEnvelopingOdometer`): every `M`-quasifactor of a
  subodometer is a factor of `EnvelopingOdometer G X`.
- `exists_mQuasifactor_areConjugated_of_finite_isQuasifactor` (`lem:HXMXtranslation`): every
  finite `H`-quasifactor is conjugated to an `M`-quasifactor.
- `tfae_isOdometer_measure_quasifactors`, `isOdometer_iff_forall_isMQuasifactor_isFactorOf`,
  `isOdometer_iff_forall_finite_isMQuasifactor_isFactorOf`,
  `isOdometer_iff_decomposesIntoFactors_regularProbabilityMeasure`
  (`the:MXcharacterizationOdometerViaMinimalComponents`, Intro (iii)): characterization of
  infinite odometers via `M`-quasifactors and factor decompositions of `M(X)`.

## Source correspondence

- `main.tex`: Introduction (`179-189`) and Section 5 (`1219-1433`).
-/

open Filter MeasureTheory Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity MeasureTheory.RegularProbabilityMeasure
  Papers.arxiv_2602_11034

namespace Papers.arxiv_2602_11034

public section

/-! ### Private Helpers -/

private lemma top_mem_basepointEigenvalues' {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (x : X) : (⊤ : Subgroup G) ∈ basepointEigenvalues G x :=
  mem_basepointEigenvalues_iff.mpr ⟨inferInstance, fun _ ↦ QuotientGroup.mk 1,
    isFactorMap_iff.mpr ⟨continuous_const, fun q ↦ Quotient.inductionOn q fun _ ↦
      ⟨x, QuotientGroup.eq.mpr trivial⟩, fun _ _ ↦ (QuotientGroup.eq.mpr trivial).symm⟩, rfl⟩

private lemma top_mem_eigenvalues' (G X : Type*) [Group G] [TopologicalSpace X] [Nonempty X]
    [MulAction G X] : (⊤ : Subgroup G) ∈ eigenvalues G X :=
  basepointEigenvalues_subset_eigenvalues (Classical.arbitrary X)
    (top_mem_basepointEigenvalues' _)

private lemma exists_invariant_symm_entourage {G Z : Type*} [Group G] [UniformSpace Z]
    [MulAction G Z] [MulAction.IsUniformEquicontinuous G Z] {ε : Set (Z × Z)} (hε : ε ∈ 𝓤 Z) :
    ∃ δ ∈ 𝓤 Z, δ ⊆ ε ∧ (∀ ⦃a b : Z⦄, (a, b) ∈ δ → (b, a) ∈ δ) ∧
      ∀ (g : G) ⦃a b : Z⦄, (a, b) ∈ δ → (g • a, g • b) ∈ δ := by
  obtain ⟨η, hη, hη_eq⟩ := MulAction.isUniformEquicontinuous_iff_entourage.mp
    (inferInstance : MulAction.IsUniformEquicontinuous G Z) ε hε
  let δ : Set (Z × Z) := {p : Z × Z | ∀ g : G, (g • p.1, g • p.2) ∈ ε ∧ (g • p.2, g • p.1) ∈ ε}
  have hδ : δ ∈ 𝓤 Z := Filter.mem_of_superset (symmetrize_mem_uniformity hη) fun ⟨a, b⟩ hab g ↦
    ⟨hη_eq hab.1 g, hη_eq hab.2 g⟩
  refine ⟨δ, hδ, fun ⟨a, b⟩ hab ↦ by simpa using (hab 1).1,
    fun a b hab g ↦ ⟨(hab g).2, (hab g).1⟩, fun g a b hab k ↦ ?_⟩
  change (k • (g • a), k • (g • b)) ∈ ε ∧ (k • (g • b), k • (g • a)) ∈ ε
  simpa only [mul_smul] using hab (k * g)

private lemma eq_of_forall_mem_uniformity {Y : Type*} [UniformSpace Y] [T2Space Y] {y₁ y₂ : Y}
    (h : ∀ ε ∈ 𝓤 Y, (y₁, y₂) ∈ ε) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨ε, hε, hε_sub⟩ := Filter.mem_comap.mp
    ((nhds_eq_comap_uniformity (x := y₁)) ▸ (isOpen_ne (x := y₂)).mem_nhds hne)
  exact absurd rfl (hε_sub (h ε hε))

private lemma surjective_regularProbabilityMeasure_map {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Function.Surjective π) :
    Function.Surjective (fun μ : RegularProbabilityMeasure X ↦ μ.map π hπc) := by
  intro ν
  let φ : RegularProbabilityMeasure X → RegularProbabilityMeasure Y := fun μ ↦ μ.map π hπc
  let K : Set (WeakDual ℝ C(Y, ℝ)) := Set.range (RegularProbabilityMeasure.toWeakDual ∘ φ)
  have hK_cl : IsClosed K := (isCompact_range
    (RegularProbabilityMeasure.isClosedEmbedding_toWeakDual.continuous.comp
      (RegularProbabilityMeasure.continuous_map π hπc))).isClosed
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
    obtain ⟨μ, hμ⟩ := RegularProbabilityMeasure.convex_range_toWeakDual
      ⟨μ₁, rfl⟩ ⟨μ₂, rfl⟩ ha hb hab
    refine ⟨μ, DFunLike.ext _ _ fun f ↦ ?_⟩
    have hcomp (ρ : RegularProbabilityMeasure X) :
        (φ ρ).toWeakDual f = ρ.toWeakDual (f.comp ⟨π, hπc⟩) := by
      rw [RegularProbabilityMeasure.toWeakDual_apply,
        RegularProbabilityMeasure.toWeakDual_apply]
      exact RegularProbabilityMeasure.integral_map π hπc ρ f
    change (φ μ).toWeakDual f = a * (φ μ₁).toWeakDual f + b * (φ μ₂).toWeakDual f
    rw [hcomp μ, hcomp μ₁, hcomp μ₂, hμ]; rfl
  by_contra hnot
  obtain ⟨L, u, hLν, hLK⟩ := geometric_hahn_banach_point_closed hK_conv hK_cl
    fun ⟨μ, hμ⟩ ↦ hnot ⟨μ, RegularProbabilityMeasure.toWeakDual_injective hμ⟩
  obtain ⟨f, hfL⟩ := WeakDual.exists_forall_apply_eq_apply L
  have hlt : ∫ y, f y ∂ν.toMeasure < u := by
    rwa [← RegularProbabilityMeasure.toWeakDual_apply ν f, ← hfL]
  have hle : ∀ y : Y, u ≤ f y := fun y ↦ by
    obtain ⟨x, rfl⟩ := hπs y
    have hgt := hLK _ ⟨RegularProbabilityMeasure.dirac x, rfl⟩
    dsimp [φ] at hgt
    rw [hfL, RegularProbabilityMeasure.toWeakDual_apply,
      RegularProbabilityMeasure.integral_map π hπc _ f,
      RegularProbabilityMeasure.toMeasure_dirac', MeasureTheory.integral_dirac'
        (fun z ↦ f (π z)) x (f.continuous.comp hπc).stronglyMeasurable] at hgt
    exact hgt.le
  have _ := ν.isProbabilityMeasure
  have hint_le : u ≤ ∫ y, f y ∂ν.toMeasure := by
    calc u = ∫ _ : Y, u ∂ν.toMeasure := by simp [ν.measureReal_univ]
      _ ≤ ∫ y, f y ∂ν.toMeasure := integral_mono (integrable_const u)
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle
  linarith

/-! ### Section 5.1: Factors as `M`-Quasifactors -/

/-- **Lemma (`lem:measureConstructionAndControl`)**: given a subodometer `(X, G)` and a scale
`S ⊆ eigenvalues G X`, there exist families `μ : S → RegularProbabilityMeasure X` and
`η : S → Set (RegularProbabilityMeasure X × RegularProbabilityMeasure X)` of entourages such that
for all `Γ, Λ ∈ S` with `Λ ≤ Γ`, `stabilizer G (μ Γ) = Γ` and `entourageReturn G (η Γ) (μ Λ) = Γ`.
-/
theorem lem_measureConstructionAndControl {G X : Type*} [Group G] [UniformSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsSubodometer G X) {S : Set (Subgroup G)} (hS : IsScale S)
    (hSeig : S ⊆ eigenvalues G X) :
    ∃ (μ : S → RegularProbabilityMeasure X)
      (η : S → Set (RegularProbabilityMeasure X × RegularProbabilityMeasure X)),
      (∀ Γ : S, η Γ ∈ 𝓤 (RegularProbabilityMeasure X)) ∧
      ∀ (Γ Λ : S), Λ.1 ≤ Γ.1 →
        MulAction.stabilizer G (μ Γ) = Γ.1 ∧
          entourageReturn G (η Γ) (μ Λ) = (Γ.1 : Set G) := by
  classical
  by_cases hSne : S.Nonempty
  · have ⟨hXcpt, _, _, ⟨x₀⟩, hXmin, hXeq⟩ := isSubodometer_iff.mp hX
    have _ := hXcpt; have _ : Nonempty X := ⟨x₀⟩; have _ := hXmin; have _ := hXeq
    obtain ⟨θ, hθ_inv, -⟩ :=
      MulAction.existsUnique_invariant_regularProbabilityMeasure (G := G) (X := X)
    have hYsub : IsSubodometer G (SubodometerLimit G S) := SubodometerLimit.isSubodometer hS
    have hsub_eig : eigenvalues G (SubodometerLimit G S) ⊆ eigenvalues G X := by
      rw [eigenvalues_subodometerLimit_eq_eigenhull hS hSne]
      exact eigenhull_minimal hSeig (isConjugationInvariant_eigenvalues G X)
        (isUpwardClosed_eigenvalues G X)
    obtain ⟨π, hπ⟩ := isFactorOf_iff.mp ((isFactorOf_iff_eigenvalues_subset hYsub).mpr hsub_eig)
    obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ
    obtain ⟨x₁, hx₁⟩ := hπs (SubodometerLimit.basePt G S)
    let π_of (Γ : S) : X → G ⧸ Γ.1 := SubodometerLimit.proj Γ ∘ π
    have hπ_of_c (Γ : S) : Continuous (π_of Γ) := (SubodometerLimit.continuous_proj Γ).comp hπc
    have hπ_of_eq (Γ : S) (g : G) (x : X) : π_of Γ (g • x) = g • π_of Γ x := by
      simp [π_of, hπeq g x]
    have hπ_of_x₁ (Γ : S) : π_of Γ x₁ = QuotientGroup.mk 1 := by
      simp [π_of, hx₁, SubodometerLimit.proj_apply]
    have hcompat {Λ Γ : S} (hΛΓ : Λ.1 ≤ Γ.1) (x : X) :
        scaleProj hΛΓ (π_of Λ x) = π_of Γ x := by
      simp only [π_of, Function.comp_apply, SubodometerLimit.proj_apply]
      exact (π x).compat hΛΓ
    let A (Γ : S) : Set X := π_of Γ ⁻¹' {QuotientGroup.mk 1}
    have hAo (Γ : S) : IsOpen (A Γ) := (isOpen_discrete _).preimage (hπ_of_c Γ)
    have hAm (Γ : S) : MeasurableSet (A Γ) := (hAo Γ).measurableSet
    have hAne (Γ : S) : (A Γ).Nonempty := ⟨x₁, hπ_of_x₁ Γ⟩
    have hA_pos (Γ : S) : 0 < θ.toMeasure (A Γ) :=
      MulAction.measure_pos_of_isOpen_nonempty_of_isMinimal θ.toMeasure hθ_inv (hAo Γ) (hAne Γ)
    have hA_ne0 (Γ : S) : θ.toMeasure (A Γ) ≠ 0 := (hA_pos Γ).ne'
    have hA_sub {Λ Γ : S} (hΛΓ : Λ.1 ≤ Γ.1) : A Λ ⊆ A Γ := fun x hx ↦ by
      change π_of Γ x = QuotientGroup.mk 1
      rw [← hcompat hΛΓ x, show π_of Λ x = QuotientGroup.mk 1 from hx, scaleProj_mk]
    let μ (Γ : S) : RegularProbabilityMeasure X := θ.restrictDiv (A Γ) (hA_ne0 Γ)
    let f_q (Γ : S) (q : G ⧸ Γ.1) : C(X, ℝ) :=
      (⟨fun r : G ⧸ Γ.1 ↦ if r = q then (1 : ℝ) else 0,
        continuous_of_discreteTopology⟩ : C(G ⧸ Γ.1, ℝ)).comp ⟨π_of Γ, hπ_of_c Γ⟩
    have hint_f {Γ Λ : S} (hΛΓ : Λ.1 ≤ Γ.1) (q : G ⧸ Γ.1) :
        ∫ x, f_q Γ q x ∂(μ Λ).toMeasure = if q = QuotientGroup.mk 1 then 1 else 0 := by
      rw [RegularProbabilityMeasure.integral_restrictDiv]
      by_cases hq : q = QuotientGroup.mk 1
      · subst hq
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hcongr : ∫ x in A Λ, f_q Γ (QuotientGroup.mk 1) x ∂θ.toMeasure =
            ∫ _ in A Λ, (1 : ℝ) ∂θ.toMeasure := setIntegral_congr_fun (hAm Λ) fun x hx ↦ by
          dsimp [f_q]; rw [hA_sub hΛΓ hx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hA_rpos : 0 < θ.toMeasure.real (A Λ) :=
          ENNReal.toReal_pos (hA_ne0 Λ) (measure_ne_top θ.toMeasure (A Λ))
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hA_rpos.ne']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
        have hcongr : ∫ x in A Λ, f_q Γ q x ∂θ.toMeasure =
            ∫ _ in A Λ, (0 : ℝ) ∂θ.toMeasure := setIntegral_congr_fun (hAm Λ) fun x hx ↦ by
          dsimp [f_q]; rw [hA_sub hΛΓ hx, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hq]
        rw [hcongr, integral_zero, mul_zero]
    have hint_smul_f {Γ Λ : S} (hΛΓ : Λ.1 ≤ Γ.1) (g : G) (q : G ⧸ Γ.1) :
        ∫ x, f_q Γ q x ∂(g • μ Λ).toMeasure =
          if g⁻¹ • q = QuotientGroup.mk 1 then 1 else 0 := by
      rw [integral_smul_regularProbabilityMeasure]
      have heq : (fun x : X ↦ f_q Γ q (g • x)) = fun x : X ↦ f_q Γ (g⁻¹ • q) x := by
        ext x; simp [f_q, hπ_of_eq Γ g x, smul_eq_iff_eq_inv_smul]
      rw [heq]; exact hint_f hΛΓ (g⁻¹ • q)
    have hs_spec (Γ : S) :
        ∃ s : Finset C(X, ℝ), ∀ f : C(X, ℝ), f ∈ s ↔ ∃ q : G ⧸ Γ.1, f_q Γ q = f := by
      have _ : Γ.1.FiniteIndex := (isScale_iff.mp hS).1 Γ.1 Γ.2
      let _ : Fintype (G ⧸ Γ.1) := Subgroup.fintypeQuotientOfFiniteIndex
      exact ⟨Finset.univ.image (f_q Γ), fun f ↦ by simp⟩
    choose s hs_mem using hs_spec
    let ε (Γ : S) : ℝ := (2 * (Γ.1.index : ℝ))⁻¹
    have hε_pos (Γ : S) : 0 < ε Γ := by
      have _ : Γ.1.FiniteIndex := (isScale_iff.mp hS).1 Γ.1 Γ.2
      have : (0 : ℝ) < (Γ.1.index : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      positivity
    have hε_lt_one (Γ : S) : ε Γ < 1 := by
      have _ : Γ.1.FiniteIndex := (isScale_iff.mp hS).1 Γ.1 Γ.2
      have hidx : (1 : ℝ) ≤ (Γ.1.index : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      rw [inv_lt_one_iff₀]; right; linarith
    have hmk_mem {Γ : S} {g : G}
        (hmk : g⁻¹ • QuotientGroup.mk (s := Γ.1) 1 = QuotientGroup.mk 1) : g ∈ Γ.1 := by
      have hmk' : QuotientGroup.mk (s := Γ.1) 1 = QuotientGroup.mk g⁻¹ := by simpa using hmk.symm
      exact Γ.1.inv_mem_iff.mp (by simpa using QuotientGroup.eq.mp hmk')
    let η (Γ : S) : Set (RegularProbabilityMeasure X × RegularProbabilityMeasure X) :=
      RegularProbabilityMeasure.weakStarEntourage (s Γ) (ε Γ)
    refine ⟨μ, η, fun Γ ↦
        RegularProbabilityMeasure.hasBasis_uniformity_weakStarEntourage.mem_of_mem
          (i := (s Γ, ε Γ)) (hε_pos Γ), fun Γ Λ hΛΓ ↦ ⟨?_, ?_⟩⟩
    · ext g
      rw [MulAction.mem_stabilizer_iff]
      constructor
      · intro hg
        have h1 := hint_smul_f (le_refl Γ) g (QuotientGroup.mk 1)
        rw [hg, hint_f (le_refl Γ) (QuotientGroup.mk 1),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
        refine hmk_mem (by_contra fun hne ↦ ?_)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h1
        exact one_ne_zero h1
      · intro hg
        have himg : Homeomorph.smul (G := G) g '' A Γ = A Γ := by
          ext x; rw [Set.mem_image]; constructor
          · rintro ⟨y, hy, rfl⟩
            change π_of Γ (g • y) = QuotientGroup.mk 1
            rw [hπ_of_eq Γ g y, show π_of Γ y = QuotientGroup.mk 1 from hy]
            exact QuotientGroup.eq.mpr (by simpa using Γ.1.inv_mem hg)
          · intro hx; refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
            change π_of Γ (g⁻¹ • x) = QuotientGroup.mk 1
            rw [hπ_of_eq Γ g⁻¹ x, show π_of Γ x = QuotientGroup.mk 1 from hx]
            exact QuotientGroup.eq.mpr (by simpa using hg)
        have hpres : MeasurePreserving (Homeomorph.smul (G := G) g) θ.toMeasure θ.toMeasure :=
          ⟨(Homeomorph.smul g).continuous.measurable, hθ_inv g⟩
        have hmap := RegularProbabilityMeasure.map_restrictDiv_homeomorph θ (Homeomorph.smul g)
          hpres (hAm Γ) (hA_ne0 Γ) (himg.symm ▸ hA_ne0 Γ)
        change (μ Γ).map (Homeomorph.smul (G := G) g) (Homeomorph.smul g).continuous = μ Γ
        rw [hmap]
        exact RegularProbabilityMeasure.toMeasure_injective (by
          rw [RegularProbabilityMeasure.toMeasure_restrictDiv,
            RegularProbabilityMeasure.toMeasure_restrictDiv, himg])
    · ext g
      rw [mem_entourageReturn_iff, SetLike.mem_coe]
      constructor
      · intro hg
        have hbound := (RegularProbabilityMeasure.mem_weakStarEntourage_iff.mp hg) _
          ((hs_mem Γ _).mpr ⟨QuotientGroup.mk 1, rfl⟩)
        rw [hint_smul_f hΛΓ g (QuotientGroup.mk 1), hint_f hΛΓ (QuotientGroup.mk 1),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hbound
        refine hmk_mem (by_contra fun hne ↦ ?_)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hbound
        have h1 : |(0 : ℝ) - 1| ≤ ε Γ := hbound
        linarith [hε_lt_one Γ, show |(0 : ℝ) - 1| = 1 by norm_num]
      · intro hg
        refine RegularProbabilityMeasure.mem_weakStarEntourage_iff.mpr fun f hf ↦ ?_
        obtain ⟨q, rfl⟩ := (hs_mem Γ f).mp hf
        rw [hint_smul_f hΛΓ g q, hint_f hΛΓ q]
        have hiff : g⁻¹ • q = QuotientGroup.mk (s := Γ.1) 1 ↔
            q = QuotientGroup.mk (s := Γ.1) 1 := by
          rw [inv_smul_eq_iff, show g • QuotientGroup.mk (s := Γ.1) 1 = QuotientGroup.mk 1 from
            QuotientGroup.eq.mpr (by simpa using Γ.1.inv_mem hg)]
        simp only [hiff, sub_self, abs_zero]
        exact (hε_pos Γ).le
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have : IsEmpty S := ⟨fun ⟨Γ, hΓ⟩ ↦ by simp [hSne] at hΓ⟩
    exact ⟨fun Γ ↦ IsEmpty.elim' inferInstance Γ, fun Γ ↦ IsEmpty.elim' inferInstance Γ,
      fun Γ ↦ IsEmpty.elim' inferInstance Γ, fun Γ ↦ IsEmpty.elim' inferInstance Γ⟩

/-- **Lemma (`lem:factorMapControl`)**: between minimal uniformly equicontinuous compact Hausdorff
actions `(X, G)` and `(Y, G)`, a factor map sending `x` to `y` exists if and only if return sets
at `x` control return sets at `y`. -/
theorem lem_factorMapControl {G X Y : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [UniformSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] [MulAction.IsUniformEquicontinuous G X]
    [MulAction G Y] [ContinuousConstSMul G Y] [MulAction.IsMinimal G Y]
    [MulAction.IsUniformEquicontinuous G Y] (x : X) (y : Y) :
    (∃ π : X → Y, IsFactorMap G π ∧ π x = y) ↔
      ∀ ε ∈ 𝓤 Y, ∃ δ ∈ 𝓤 X, entourageReturn G δ x ⊆ entourageReturn G ε y := by
  constructor
  · rintro ⟨π, hπ, hπx⟩ ε hε
    obtain ⟨hπc, _, hπeq⟩ := isFactorMap_iff.mp hπ
    refine ⟨(Prod.map π π) ⁻¹' ε,
      (CompactSpace.uniformContinuous_of_continuous hπc) hε, fun g hg ↦ ?_⟩
    rw [mem_entourageReturn_iff] at hg ⊢
    change (π (g • x), π x) ∈ ε at hg
    rwa [hπeq g x, hπx] at hg
  · intro hctrl
    have _ : Nonempty X := ⟨x⟩
    have _ : Nonempty Y := ⟨y⟩
    let J : Set (X × Y) := closure (MulAction.orbit G (x, y))
    have hJcl : IsClosed J := isClosed_closure
    have hJcpt : IsCompact J := hJcl.isCompact
    have hJxy : (x, y) ∈ J := subset_closure (MulAction.mem_orbit_self (x, y))
    have hJinv (g : G) ⦃p : X × Y⦄ (hp : p ∈ J) : g • p ∈ J :=
      (image_closure_subset_closure_image (continuous_const_smul g)).trans
        (closure_mono <| by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨g * k, mul_smul g k (x, y)⟩)
        ⟨p, hp, rfl⟩
    have hfst : Prod.fst '' J = Set.univ := Set.eq_univ_of_forall fun z ↦
      closure_minimal (by rintro _ ⟨g, rfl⟩; exact ⟨(g • x, g • y), hJinv g hJxy, rfl⟩)
        (hJcpt.image continuous_fst).isClosed
        ((MulAction.dense_orbit G x).closure_eq.symm ▸ Set.mem_univ z)
    have hsnd : Prod.snd '' J = Set.univ := Set.eq_univ_of_forall fun w ↦
      closure_minimal (by rintro _ ⟨g, rfl⟩; exact ⟨(g • x, g • y), hJinv g hJxy, rfl⟩)
        (hJcpt.image continuous_snd).isClosed
        ((MulAction.dense_orbit G y).closure_eq.symm ▸ Set.mem_univ w)
    have huniq : ∀ (z : X) (y₁ y₂ : Y), (z, y₁) ∈ J → (z, y₂) ∈ J → y₁ = y₂ := by
      intro z y₁ y₂ hy₁ hy₂
      refine eq_of_forall_mem_uniformity fun ε₁ hε₁ ↦ ?_
      obtain ⟨ε₂, hε₂, _, hε₂comp⟩ := comp_symm_mem_uniformity_sets hε₁
      obtain ⟨ε₃, hε₃, _, hε₃comp⟩ := comp_symm_mem_uniformity_sets hε₂
      obtain ⟨ε₀, hε₀, hε₀_sub, _, hε₀_inv⟩ := exists_invariant_symm_entourage (G := G) hε₃
      obtain ⟨δ, hδ, hδ_sub⟩ := hctrl ε₀ hε₀
      obtain ⟨δ', hδ', hδ'_sub, _, hδ'_inv⟩ := exists_invariant_symm_entourage (G := G) hδ
      obtain ⟨δ₂, hδ₂, _, hδ₂comp⟩ := comp_symm_mem_uniformity_sets hδ'
      have hN₁ : {a : X | (a, z) ∈ δ₂} ×ˢ {b : Y | (y₁, b) ∈ ε₀} ∈ 𝓝 (z, y₁) :=
        (nhds_prod_eq (x := z) (y := y₁)) ▸
          Filter.prod_mem_prod (mem_nhds_right z hδ₂) (mem_nhds_left y₁ hε₀)
      obtain ⟨_, ⟨⟨hgz₁, hgy₁⟩, g₁, rfl⟩⟩ := mem_closure_iff_nhds.mp hy₁ _ hN₁
      have hN₂ : {a : X | (z, a) ∈ δ₂} ×ˢ {b : Y | (b, y₂) ∈ ε₀} ∈ 𝓝 (z, y₂) :=
        (nhds_prod_eq (x := z) (y := y₂)) ▸
          Filter.prod_mem_prod (mem_nhds_left z hδ₂) (mem_nhds_right y₂ hε₀)
      obtain ⟨_, ⟨⟨hgz₂, hgy₂⟩, g₂, rfl⟩⟩ := mem_closure_iff_nhds.mp hy₂ _ hN₂
      have hgx : (g₁ • x, g₂ • x) ∈ δ' := hδ₂comp (SetRel.mem_comp.mpr ⟨z, hgz₁, hgz₂⟩)
      have hret : g₂⁻¹ * g₁ ∈ entourageReturn G δ x := by
        rw [mem_entourageReturn_iff, mul_smul]; simpa using hδ'_sub (hδ'_inv g₂⁻¹ hgx)
      have hgy₁₂ : (g₁ • y, g₂ • y) ∈ ε₀ := by
        simpa [mul_smul] using hε₀_inv g₂ (mem_entourageReturn_iff.mp (hδ_sub hret))
      exact hε₂comp (SetRel.mem_comp.mpr ⟨g₂ • y,
        hε₃comp (SetRel.mem_comp.mpr ⟨g₁ • y, hε₀_sub hgy₁, hε₀_sub hgy₁₂⟩),
        hε₃comp (SetRel.mem_comp.mpr ⟨g₂ • y, refl_mem_uniformity hε₃, hε₀_sub hgy₂⟩)⟩)
    have hexists : ∀ z : X, ∃ y' : Y, (z, y') ∈ J := fun z ↦
      let ⟨⟨_, y'⟩, hzy, rfl⟩ := (hfst.symm ▸ Set.mem_univ z : z ∈ Prod.fst '' J); ⟨y', hzy⟩
    let π : X → Y := fun z ↦ (hexists z).choose
    have hπ_mem (z : X) : (z, π z) ∈ J := (hexists z).choose_spec
    have hπ_of_mem {z : X} {w : Y} (hzw : (z, w) ∈ J) : π z = w := huniq z (π z) w (hπ_mem z) hzw
    refine ⟨π, isFactorMap_iff.mpr ⟨continuous_iff_isClosed.mpr fun F hF ↦ ?_,
      fun w ↦ ?_, fun g z ↦ hπ_of_mem (hJinv g (hπ_mem z))⟩, hπ_of_mem hJxy⟩
    · have hpre : π ⁻¹' F = Prod.fst '' (J ∩ (Set.univ ×ˢ F)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
          true_and]
        exact ⟨fun hz ↦ ⟨(z, π z), ⟨hπ_mem z, hz⟩, rfl⟩,
          fun ⟨⟨_, w⟩, ⟨hzw, hw⟩, rfl⟩ ↦ (hπ_of_mem hzw).symm ▸ hw⟩
      rw [hpre]
      exact ((hJcl.inter (isClosed_univ.prod hF)).isCompact.image continuous_fst).isClosed
    · obtain ⟨⟨z, w'⟩, hzw, rfl⟩ := (hsnd.symm ▸ Set.mem_univ w : w ∈ Prod.snd '' J)
      exact ⟨z, hπ_of_mem hzw⟩

/-- **Theorem (`the:factorsAreMQuasifactors`, Intro Theorem (i))**: any Hausdorff factor of a
subodometer `(X, G)` is conjugated to an `M`-quasifactor of `(X, G)`. -/
theorem exists_mQuasifactor_areConjugated_of_isFactorOf {G X Y : Type*} [Group G]
    [UniformSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [T2Space Y] [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y]
    [ContinuousConstSMul G Y] (hX : IsSubodometer G X) (hXY : IsFactorOf G X Y) :
    ∃ (Z : Set (RegularProbabilityMeasure X)) (hZ : IsMQuasifactor G Z),
      AreConjugated G Y (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hZ)) := by
  have ⟨hXcpt, _, _, ⟨x₀⟩, hXmin, hXeq⟩ := isSubodometer_iff.mp hX
  have _ := hXcpt; have _ : Nonempty X := ⟨x₀⟩; have _ := hXmin; have _ := hXeq
  obtain ⟨π₀, hπ₀⟩ := isFactorOf_iff.mp hXY
  obtain ⟨hπ₀c, hπ₀s, hπ₀eq⟩ := isFactorMap_iff.mp hπ₀
  have _ : CompactSpace Y := hπ₀s.compactSpace hπ₀c
  have _ : Nonempty Y := ⟨π₀ x₀⟩
  have _ : MulAction.IsMinimal G Y :=
    MulAction.IsMinimal.of_surjective_equivariant (φ := id) hπ₀c hπ₀s hπ₀eq
  let uY : UniformSpace Y := uniformSpaceOfCompactR1
  have huY_top : ‹TopologicalSpace Y› = uY.toTopologicalSpace := TopologicalSpace.ext_nhds
    fun y ↦ (uY.nhds_eq_comap_uniformity y).trans (@nhds_eq_comap_uniformity Y uY y).symm
  let _ : UniformSpace Y := uY.replaceTopology huY_top
  have hYsub : IsSubodometer G Y := IsSubodometer.of_isFactorOf hX hXY
  let y₀ : Y := π₀ x₀
  let S : Set (Subgroup G) := basepointEigenvalues G y₀
  have hS : IsScale S := (isFilter_iff.mp (isFilter_basepointEigenvalues G y₀)).2
  have hSeig : S ⊆ eigenvalues G X := fun Γ hΓ ↦
    ((isFactorOf_iff_eigenvalues_subset hYsub).mp hXY)
      (basepointEigenvalues_subset_eigenvalues y₀ hΓ)
  obtain ⟨μ_of, η_of, hη_mem, hctrl⟩ := lem_measureConstructionAndControl hX hS hSeig
  let K (Γ : S) : Set (RegularProbabilityMeasure X) :=
    closure {ρ : RegularProbabilityMeasure X | ∃ Λ : S, Λ.1 ≤ Γ.1 ∧ μ_of Λ = ρ}
  have _ : Nonempty S := ⟨⟨⊤, top_mem_basepointEigenvalues' y₀⟩⟩
  have hK_dir : Directed (· ⊇ ·) K := fun Γ₁ Γ₂ ↦ by
    obtain ⟨Δ, hΔS, hΔle⟩ := (isScale_iff.mp hS).2 Γ₁.1 Γ₁.2 Γ₂.1 Γ₂.2
    refine ⟨⟨Δ, hΔS⟩, closure_mono ?_, closure_mono ?_⟩
    · rintro _ ⟨Λ, hΛ, rfl⟩; exact ⟨Λ, hΛ.trans (hΔle.trans inf_le_left), rfl⟩
    · rintro _ ⟨Λ, hΛ, rfl⟩; exact ⟨Λ, hΛ.trans (hΔle.trans inf_le_right), rfl⟩
  obtain ⟨μ₀, hμ₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir
    (fun Γ ↦ ⟨μ_of Γ, subset_closure ⟨Γ, le_rfl, rfl⟩⟩)
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  let Z : Set (RegularProbabilityMeasure X) := closure (MulAction.orbit G μ₀)
  have hZm : MulAction.IsMinimalSet G Z :=
    MulAction.isMinimalSet_closure_orbit_of_isUniformEquicontinuous μ₀
  have hZ : IsMQuasifactor G Z := isMQuasifactor_iff.mpr hZm
  let ZSub := SubMulAction.ofIsMinimalSet hZm
  have hZsub : IsSubodometer G ZSub :=
    (decomposesIntoSubodometers_iff.mp (hX.decomposesIntoSubodometers_induced).2).2 Z hZm
  have ⟨hZ_cpt, hZ_t2, _, _, hZ_min, hZ_eq⟩ := isSubodometer_iff.mp hZsub
  have _ := hZ_cpt; have _ := hZ_t2; have _ := hZ_min; have _ := hZ_eq
  let μZ : ZSub := ⟨μ₀, (SubMulAction.mem_ofIsMinimalSet_iff hZm).mpr
    (subset_closure (MulAction.mem_orbit_self μ₀))⟩
  have hS_sub : S ⊆ basepointEigenvalues G μZ := fun Γ hΓ ↦ by
    let Γ' : S := ⟨Γ, hΓ⟩
    have hΓfi : Γ.FiniteIndex := (isScale_iff.mp hS).1 Γ hΓ
    have _ : Γ.FiniteIndex := hΓfi
    obtain ⟨η₁, hη₁, _, hη₁comp⟩ := comp_symm_mem_uniformity_sets (hη_mem Γ')
    obtain ⟨η₂, hη₂, _, hη₂comp⟩ := comp_symm_mem_uniformity_sets hη₁
    obtain ⟨η_inv, hη_inv, hη_inv_sub, hη_inv_sym, hη_inv_eq⟩ :=
      exists_invariant_symm_entourage (G := G) (Z := RegularProbabilityMeasure X) hη₂
    obtain ⟨_, ⟨hρ_mem, Λ, hΛle, rfl⟩⟩ := mem_closure_iff_nhds.mp (Set.mem_iInter.mp hμ₀ Γ')
      {ρ | (ρ, μ₀) ∈ η_inv} (mem_nhds_right μ₀ hη_inv)
    let δ : Set (ZSub × ZSub) := Prod.map Subtype.val Subtype.val ⁻¹' η_inv
    have hret_sub : entourageReturn G δ μZ ⊆ (Γ : Set G) := fun g hg ↦ by
      have hg' : (g • μZ, μZ) ∈ δ := mem_entourageReturn_iff.mp hg
      have hfull : (g • μ_of Λ, μ_of Λ) ∈ η_of Γ' := hη₁comp (SetRel.mem_comp.mpr ⟨μ₀,
        hη₂comp (SetRel.mem_comp.mpr ⟨g • μ₀, hη_inv_sub (hη_inv_eq g hρ_mem), hη_inv_sub hg'⟩),
        hη₂comp (SetRel.mem_comp.mpr ⟨μ₀, refl_mem_uniformity hη₂,
          hη_inv_sub (hη_inv_sym hρ_mem)⟩)⟩)
      rw [← (hctrl Γ' Λ hΛle).2, mem_entourageReturn_iff]; exact hfull
    obtain ⟨π, hπ, hπμ⟩ := (lem_factorMapControl μZ (QuotientGroup.mk (s := Γ) 1)).mpr
      fun ε hε ↦ ⟨δ, Filter.preimage_mem_comap hη_inv, fun g hg ↦ by
        have hgΓ : g ∈ Γ := hret_sub hg
        have hsmul : g • QuotientGroup.mk (s := Γ) 1 = QuotientGroup.mk 1 :=
          QuotientGroup.eq.mpr (by simpa using Γ.inv_mem hgΓ)
        rw [mem_entourageReturn_iff, hsmul]; exact refl_mem_uniformity hε⟩
    exact mem_basepointEigenvalues_iff.mpr ⟨hΓfi, π, hπ, hπμ⟩
  have hS_dom : basepointEigenvalues G μZ ⊆ eigenhull S := fun Γ hΓ ↦ by
    obtain ⟨hΓfi, π, hπ, hπμ⟩ := mem_basepointEigenvalues_iff.mp hΓ
    obtain ⟨hπc, _, hπeq⟩ := isFactorMap_iff.mp hπ
    have hdiag : Set.diagonal (G ⧸ Γ) ∈ 𝓤 (G ⧸ Γ) := by
      rw [DiscreteUniformity.eq_principal_setRelId (X := G ⧸ Γ)]
      exact Filter.mem_principal_self _
    have hpre_mem : (Prod.map π π) ⁻¹' Set.diagonal (G ⧸ Γ) ∈ 𝓤 ZSub :=
      (CompactSpace.uniformContinuous_of_continuous hπc) hdiag
    rw [uniformity_subtype, Filter.mem_comap] at hpre_mem
    obtain ⟨η, hη, hηsub⟩ := hpre_mem
    obtain ⟨δ₁, hδ₁, _, hδ₁comp⟩ := comp_symm_mem_uniformity_sets hη
    obtain ⟨δ', hδ', hδ'_sub, hδ'_sym, hδ'_inv⟩ :=
      exists_invariant_symm_entourage (G := G) (Z := RegularProbabilityMeasure X) hδ₁
    obtain ⟨_, ⟨hρ_mem, Λ, _, rfl⟩⟩ := mem_closure_iff_nhds.mp
      (Set.mem_iInter.mp hμ₀ ⟨⊤, top_mem_basepointEigenvalues' y₀⟩)
      {ρ | (μ₀, ρ) ∈ δ'} (mem_nhds_left μ₀ hδ')
    have hΛΓ : Λ.1 ≤ Γ := fun g hg ↦ by
      have hg_fix : g • μ_of Λ = μ_of Λ :=
        MulAction.mem_stabilizer_iff.mp ((hctrl Λ Λ le_rfl).1.symm ▸ hg)
      have hη_pair : (g • μ₀, μ₀) ∈ η := hδ₁comp (SetRel.mem_comp.mpr ⟨μ_of Λ,
        hδ'_sub (by simpa [hg_fix] using hδ'_inv g hρ_mem), hδ'_sub (hδ'_sym hρ_mem)⟩)
      have heq : g • QuotientGroup.mk (s := Γ) 1 = QuotientGroup.mk 1 := by
        rw [← hπμ, ← hπeq g μZ]
        exact Set.mem_diagonal_iff.mp (@hηsub (g • μZ, μZ) hη_pair)
      simpa using (QuotientGroup.eq.mp (by simpa using heq.symm) : (1 : G)⁻¹ * g ∈ Γ)
    exact mem_eigenhull_iff.mpr ⟨hΓfi, Λ.1, Λ.2, 1, (conjSubgroup_one _).le.trans hΛΓ⟩
  have heig_eq : eigenvalues G Y = eigenvalues G ZSub := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [← eigenhull_basepointEigenvalues_eq G y₀]
      exact eigenhull_minimal (hS_sub.trans (basepointEigenvalues_subset_eigenvalues μZ))
        (isConjugationInvariant_eigenvalues G ZSub) (isUpwardClosed_eigenvalues G ZSub)
    · rw [← eigenhull_basepointEigenvalues_eq G y₀, ← eigenhull_basepointEigenvalues_eq G μZ]
      exact eigenhull_minimal hS_dom (isConjugationInvariant_eigenhull S)
        (isUpwardClosed_eigenhull S)
  exact ⟨Z, hZ, (areConjugated_iff_eigenvalues_eq hYsub hZsub).mpr heig_eq⟩

/-! ### Section 5.2: `M`-Quasifactors of Odometers and the Enveloping Odometer -/

/-- **Lemma (`lem:odometerUniformRegularRecurrenceEigenvalueChoice`, part (i))**: for an odometer
`(X, G)`, `f : C(X, ℝ)`, and `ε > 0`, there exists `Γ ∈ eigenvalues G X` such that
`‖f - g^* f‖_∞ ≤ ε` for all `g ∈ Γ`. -/
theorem lem_odometer_regularRecurrenceInCX {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : IsOdometer G X)
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ ∈ eigenvalues G X,
      ∀ g ∈ Γ, ‖f - f.comp ⟨(g • ·), continuous_const_smul g⟩‖ ≤ ε := by
  have ⟨_, hXt2, _, hXne, hXmin, _⟩ := isSubodometer_iff.mp (isOdometer_iff.mp hX).1
  have _ := hXt2; have _ := hXne; have _ := hXmin
  have hIRR : IsIntrinsicallyRegularlyRecurrent G X :=
    isOdometer_iff_isIntrinsicallyRegularlyRecurrent.mp hX
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hball : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ :=
    Metric.uniformity_basis_dist.mem_iff.mpr ⟨ε, hε, subset_rfl⟩
  obtain ⟨Γ, hΓeig, hΓ⟩ := (isIntrinsicallyRegularlyRecurrent_iff.mp hIRR) _ (huc hball)
  refine ⟨Γ, hΓeig, fun g hg ↦ (ContinuousMap.norm_le _ hε.le).mpr fun x ↦ ?_⟩
  change ‖f x - f (g • x)‖ ≤ ε
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa [Real.dist_eq] using (hΓ x g hg).le

/-- Pointwise form of `lem_odometer_regularRecurrenceInCX`: `|f x - f (g • x)| ≤ ε` uniformly in
`x` for some `Γ ∈ eigenvalues G X`. -/
theorem lem_odometer_regularRecurrenceInCX_pointwise {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : IsOdometer G X) (f : C(X, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ ∈ eigenvalues G X, ∀ g ∈ Γ, ∀ x : X, |f x - f (g • x)| ≤ ε := by
  have ⟨hXcpt, _, _, _, _, _⟩ := isSubodometer_iff.mp (isOdometer_iff.mp hX).1
  have _ := hXcpt
  obtain ⟨Γ, hΓeig, hΓ⟩ := lem_odometer_regularRecurrenceInCX hX f hε
  refine ⟨Γ, hΓeig, fun g hg x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using
    (ContinuousMap.norm_coe_le_norm (f - f.comp ⟨(g • ·), continuous_const_smul g⟩) x).trans
      (hΓ g hg)

private lemma iInf_finset_mem_eigenvalues {G X ι : Type*} [Group G] [UniformSpace X]
    [MulAction G X] (hX : IsOdometer G X) (s : Finset ι) (Γ : ι → Subgroup G)
    (hΓ : ∀ i ∈ s, Γ i ∈ eigenvalues G X) :
    (⨅ i ∈ s, Γ i) ∈ eigenvalues G X := by
  classical
  have hXsub : IsSubodometer G X := (isOdometer_iff.mp hX).1
  have ⟨_, _, _, hXne, _, _⟩ := isSubodometer_iff.mp hXsub
  have _ := hXne
  have hscale : IsScale (eigenvalues G X) := ((isOdometer_tfae hXsub).out 1 3).mp hX
  have hIC := isIntersectionClosed_iff.mp
    ((isScale_eigenvalues_iff_isIntersectionClosed G X).mp hscale)
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top]
    exact top_mem_eigenvalues' G X
  | insert a t hat ih =>
    rw [Finset.iInf_insert]
    exact hIC (Γ a) (hΓ a (Finset.mem_insert_self a t)) (⨅ i ∈ t, Γ i)
      (ih fun i hi ↦ hΓ i (Finset.mem_insert_of_mem hi))

/-- **Lemma (`lem:odometerUniformRegularRecurrenceEigenvalueChoice`, part (ii))**: for an
odometer `(X, G)` and any `η ∈ 𝓤 (RegularProbabilityMeasure X)`, there exists
`Γ ∈ eigenvalues G X` such that `(g • μ, μ) ∈ η` for all `μ : RegularProbabilityMeasure X` and
`g ∈ Γ`. -/
theorem lem_odometer_uniformRegularRecurrence_eigenvalue {G X : Type*} [Group G] [UniformSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsOdometer G X) {η : Set (RegularProbabilityMeasure X × RegularProbabilityMeasure X)}
    (hη : η ∈ 𝓤 (RegularProbabilityMeasure X)) :
    ∃ Γ ∈ eigenvalues G X, ∀ (μ : RegularProbabilityMeasure X), ∀ g ∈ Γ, (g • μ, μ) ∈ η := by
  have ⟨hXcpt, _, _, _, _, _⟩ := isSubodometer_iff.mp (isOdometer_iff.mp hX).1
  have _ := hXcpt
  obtain ⟨⟨s, ε⟩, hε, hsub⟩ :=
    RegularProbabilityMeasure.hasBasis_uniformity_weakStarEntourage.mem_iff.mp hη
  choose Γ_of hΓeig hΓf using fun f : C(X, ℝ) ↦
    lem_odometer_regularRecurrenceInCX_pointwise hX f hε
  refine ⟨⨅ f ∈ s, Γ_of f, iInf_finset_mem_eigenvalues hX s Γ_of fun f _ ↦ hΓeig f,
    fun μ g hg ↦ hsub (RegularProbabilityMeasure.mem_weakStarEntourage_iff.mpr fun f hf ↦ ?_)⟩
  simp only [Subgroup.mem_iInf] at hg
  have hf1 : Integrable (fun x ↦ f (g • x)) μ.toMeasure :=
    (f.continuous.comp (continuous_const_smul g)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hf2 : Integrable f μ.toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_smul_regularProbabilityMeasure g μ f, ← integral_sub hf1 hf2]
  calc |∫ x, (f (g • x) - f x) ∂μ.toMeasure|
      ≤ ∫ x, |f (g • x) - f x| ∂μ.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, ε ∂μ.toMeasure := integral_mono (hf1.sub hf2).abs (integrable_const ε)
        fun x ↦ (abs_sub_comm _ _).trans_le (hΓf f g (hg f hf) x)
    _ = ε := by simp [MeasureTheory.integral_const, μ.measureReal_univ]

/-- For an odometer `(X, G)`, every `M`-quasifactor of `(X, G)` is a factor of `(X, G)`. -/
theorem isFactorOf_of_isMQuasifactor_of_isOdometer {G X : Type*} [Group G] [UniformSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsOdometer G X) {Y : Set (RegularProbabilityMeasure X)} (hY : IsMQuasifactor G Y) :
    IsFactorOf G X (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hY)) := by
  have hXsub : IsSubodometer G X := (isOdometer_iff.mp hX).1
  have ⟨hXcpt, _, _, hXne, hXmin, _⟩ := isSubodometer_iff.mp hXsub
  have _ := hXcpt; have _ := hXne; have _ := hXmin
  have hYm := isMQuasifactor_iff.mp hY
  let YSub := SubMulAction.ofIsMinimalSet hYm
  have hYsub : IsSubodometer G YSub :=
    (decomposesIntoSubodometers_iff.mp (hXsub.decomposesIntoSubodometers_induced).2).2 Y hYm
  have ⟨hYcpt, hYt2, _, ⟨μ₀⟩, hYmin, _⟩ := isSubodometer_iff.mp hYsub
  have _ := hYcpt; have _ := hYt2; have _ := hYmin
  refine (isFactorOf_iff_eigenvalues_subset hYsub).mpr ?_
  rw [← eigenhull_basepointEigenvalues_eq G μ₀]
  refine eigenhull_minimal (fun Γ hΓ ↦ ?_) (isConjugationInvariant_eigenvalues G X)
    (isUpwardClosed_eigenvalues G X)
  obtain ⟨hΓfi, π, hπ, hπμ⟩ := mem_basepointEigenvalues_iff.mp hΓ
  obtain ⟨hπc, _, hπeq⟩ := isFactorMap_iff.mp hπ
  have hdiag : Set.diagonal (G ⧸ Γ) ∈ 𝓤 (G ⧸ Γ) := by
    rw [DiscreteUniformity.eq_principal_setRelId (X := G ⧸ Γ)]; exact Filter.mem_principal_self _
  have hpre_mem : (Prod.map π π) ⁻¹' Set.diagonal (G ⧸ Γ) ∈ 𝓤 YSub :=
    (CompactSpace.uniformContinuous_of_continuous hπc) hdiag
  rw [uniformity_subtype, Filter.mem_comap] at hpre_mem
  obtain ⟨η, hη, hηsub⟩ := hpre_mem
  obtain ⟨Λ, hΛeig, hΛ⟩ := lem_odometer_uniformRegularRecurrence_eigenvalue hX hη
  refine (isUpwardClosed_iff.mp (isUpwardClosed_eigenvalues G X)) Λ hΛeig Γ hΓfi fun g hg ↦ ?_
  have heq : g • QuotientGroup.mk (s := Γ) 1 = QuotientGroup.mk 1 := by
    rw [← hπμ, ← hπeq g μ₀]
    exact Set.mem_diagonal_iff.mp (@hηsub (g • μ₀, μ₀) (hΛ μ₀.1 g hg))
  simpa using (QuotientGroup.eq.mp (by simpa using heq.symm) : (1 : G)⁻¹ * g ∈ Γ)

/-- **Theorem (`the:forOdometersComponentsMXfactor`, Intro Theorem (ii))**: whenever `(X, G)` is
an odometer, up to conjugacy the `M`-quasifactors of `(X, G)` are precisely the factors of
`(X, G)`. -/
theorem mQuasifactor_iff_isFactorOf_of_isOdometer {G X Y : Type*} [Group G] [UniformSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y] [ContinuousConstSMul G Y]
    (hX : IsOdometer G X) :
    IsFactorOf G X Y ↔
      ∃ (Z : Set (RegularProbabilityMeasure X)) (hZ : IsMQuasifactor G Z),
        AreConjugated G Y (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hZ)) :=
  ⟨exists_mQuasifactor_areConjugated_of_isFactorOf (isOdometer_iff.mp hX).1,
   fun ⟨_, hZ, hconj⟩ ↦
     (isFactorOf_of_isMQuasifactor_of_isOdometer hX hZ).of_areConjugated hconj.symm⟩

/-- **Corollary (`cor:measureQuasifactorsAreFactorsOfEnvelopingOdometer`)**: any `M`-quasifactor
of a subodometer `(X, G)` is a factor of its enveloping odometer `EnvelopingOdometer G X`. -/
theorem isFactorOf_envelopingOdometer_of_isMQuasifactor {G X : Type*} [Group G] [UniformSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [MulAction.IsUniformEquicontinuous G X] (hX : IsSubodometer G X)
    {Y : Set (RegularProbabilityMeasure X)} (hY : IsMQuasifactor G Y) :
    IsFactorOf G (EnvelopingOdometer G X)
      (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hY)) := by
  have ⟨hXcpt, _, hXtd, ⟨x₀⟩, hXmin, _⟩ := isSubodometer_iff.mp hX
  have _ := hXcpt; have _ := hXtd; have _ : Nonempty X := ⟨x₀⟩; have _ := hXmin
  let _ : MeasurableSpace (EnvelopingOdometer G X) := borel (EnvelopingOdometer G X)
  have _ : BorelSpace (EnvelopingOdometer G X) := ⟨rfl⟩
  let π : EnvelopingOdometer G X → X := EnvelopingOdometer.eval x₀
  obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp (EnvelopingOdometer.isFactorMap_eval (G := G) x₀)
  let πM : RegularProbabilityMeasure (EnvelopingOdometer G X) → RegularProbabilityMeasure X :=
    fun μ ↦ μ.map π hπc
  have hπMc : Continuous πM := RegularProbabilityMeasure.continuous_map π hπc
  have hπMeq (g : G) (μ : RegularProbabilityMeasure (EnvelopingOdometer G X)) :
      πM (g • μ) = g • πM μ := by
    refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
    let fπ : C(EnvelopingOdometer G X, ℝ) := f.comp ⟨π, hπc⟩
    let fg : C(X, ℝ) := ⟨fun x ↦ f (g • x), f.continuous.comp (continuous_const_smul g)⟩
    calc ∫ x, f x ∂(πM (g • μ)).toMeasure
        = ∫ p, fπ (g • p) ∂μ.toMeasure := by
          rw [RegularProbabilityMeasure.integral_map π hπc (g • μ) f]
          exact integral_smul_regularProbabilityMeasure g μ fπ
      _ = ∫ p, fg (π p) ∂μ.toMeasure := integral_congr_ae <| Filter.Eventually.of_forall
          fun p ↦ by change f (π (g • p)) = f (g • π p); dsimp only [π]; rw [hπeq g p]
      _ = ∫ x, fg x ∂(πM μ).toMeasure :=
          (RegularProbabilityMeasure.integral_map π hπc μ fg).symm
      _ = ∫ x, f x ∂(g • πM μ).toMeasure :=
          (integral_smul_regularProbabilityMeasure g (πM μ) f).symm
  have hπMs : Function.Surjective πM := surjective_regularProbabilityMeasure_map hπc hπs
  have hYm := isMQuasifactor_iff.mp hY
  let C : Set (RegularProbabilityMeasure (EnvelopingOdometer G X)) := πM ⁻¹' Y
  have hCne : C.Nonempty := let ⟨ν, hνY⟩ := hYm.nonempty; let ⟨μ, hμ⟩ := hπMs ν
    ⟨μ, by change πM μ ∈ Y; rw [hμ]; exact hνY⟩
  have hCcl : IsClosed C := hYm.isClosed.preimage hπMc
  obtain ⟨Z, hZC, hZm⟩ := MulAction.exists_isMinimalSet_of_isCompact_isClosed hCne hCcl.isCompact
    hCcl (fun g : G ↦ by
      rintro _ ⟨μ, hμC, rfl⟩; change πM (g • μ) ∈ Y; rw [hπMeq]; exact hYm.smul_mem g hμC)
  have hZ : IsMQuasifactor G Z := isMQuasifactor_iff.mpr hZm
  have hImg : πM '' Z = Y := hYm.eq_of_subset (Set.image_subset_iff.mpr hZC)
    (hZm.nonempty.image πM) (hZm.isClosed.isCompact.image hπMc).isClosed fun g ↦ by
      rintro _ ⟨_, ⟨μ, hμZ, rfl⟩, rfl⟩; exact ⟨g • μ, hZm.smul_mem g hμZ, hπMeq g μ⟩
  have hZY :
      IsFactorOf G (SubMulAction.ofIsMinimalSet hZm) (SubMulAction.ofIsMinimalSet hYm) := by
    refine isFactorOf_iff.mpr ⟨fun μ ↦ ⟨πM μ.1, (SubMulAction.mem_ofIsMinimalSet_iff hYm).mpr
      (hImg ▸ Set.mem_image_of_mem πM ((SubMulAction.mem_ofIsMinimalSet_iff hZm).mp μ.2))⟩,
      isFactorMap_iff.mpr ⟨(hπMc.comp continuous_subtype_val).subtype_mk _, fun ⟨ν, hν⟩ ↦ ?_,
        fun g μ ↦ Subtype.ext (hπMeq g μ.1)⟩⟩
    obtain ⟨μ, hμZ, hμν⟩ := hImg.symm ▸ (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp hν
    exact ⟨⟨μ, (SubMulAction.mem_ofIsMinimalSet_iff hZm).mpr hμZ⟩, Subtype.ext hμν⟩
  exact (isFactorOf_of_isMQuasifactor_of_isOdometer EnvelopingOdometer.isOdometer hZ).trans hZY

/-! ### Section 5.3: `M`-Quasifactors of Subodometers and Characterization -/

/-- **Lemma (`lem:HXMXtranslation`)**: for a minimal equicontinuous action `(X, G)` on a compact
Hausdorff Borel space, every finite `H`-quasifactor appears as an `M`-quasifactor up to
conjugacy. -/
theorem exists_mQuasifactor_areConjugated_of_finite_isQuasifactor {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    [MulAction.IsUniformEquicontinuous G X] {Y : Set (NonemptyCompacts X)} (hYfin : Y.Finite)
    (hY : IsQuasifactor G Y) :
    ∃ (Z : Set (RegularProbabilityMeasure X)) (hZ : IsMQuasifactor G Z),
      AreConjugated G (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY))
        (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hZ)) := by
  have hYm := isQuasifactor_iff.mp hY
  obtain ⟨A₀, hA₀Y⟩ := hYm.nonempty
  let Γ : Subgroup G := MulAction.stabilizer G A₀
  have horb_sub : MulAction.orbit G A₀ ⊆ Y := by rintro _ ⟨g, rfl⟩; exact hYm.smul_mem g hA₀Y
  have hΓfi : Γ.FiniteIndex :=
    have _ : Finite (MulAction.orbit G A₀) := (hYfin.subset horb_sub).to_subtype
    have _ : Finite (G ⧸ Γ) :=
      (Equiv.finite_iff (MulAction.orbitEquivQuotientStabilizer G A₀)).mp inferInstance
    Subgroup.finiteIndex_of_finite_quotient
  have _ : Γ.FiniteIndex := hΓfi
  let ΓG : Subgroup G := Γ.normalCore
  have _ : ΓG.FiniteIndex := Subgroup.finiteIndex_normalCore Γ
  have _ : ΓG.Normal := Subgroup.normalCore_normal Γ
  have hY_eq : Y = MulAction.orbit G A₀ :=
    (hYm.closure_orbit_eq hA₀Y).symm.trans (hYfin.subset horb_sub).isClosed.closure_eq
  have hΓG_fix : ∀ A ∈ Y, ∀ γ ∈ ΓG, γ • A = A := fun A hAY γ hγ ↦ by
    obtain ⟨g, rfl⟩ := hY_eq ▸ hAY
    have hfix : (g⁻¹ * γ * g) • A₀ = A₀ := MulAction.mem_stabilizer_iff.mp
      (Subgroup.normalCore_le Γ (Subgroup.Normal.conj_mem' ‹_› γ hγ g))
    calc γ • (g • A₀) = (γ * g) • A₀ := (mul_smul γ g A₀).symm
      _ = (g * (g⁻¹ * γ * g)) • A₀ := by group
      _ = g • A₀ := by rw [mul_smul, hfix]
  have hKx_sub {A : NonemptyCompacts X} (hAY : A ∈ Y) {x : X} (hxA : x ∈ (A : Set X)) :
      closure (MulAction.orbit ΓG x) ⊆ (A : Set X) := closure_minimal (by
    rintro _ ⟨γ, rfl⟩
    have hmem : (γ : G) • x ∈ (((γ : G) • A : NonemptyCompacts X) : Set X) := by
      rw [coe_smul_nonemptyCompacts]; exact Set.smul_mem_smul_set hxA
    rwa [hΓG_fix _ hAY γ.1 γ.2] at hmem) A.isCompact.isClosed
  obtain ⟨θ, hθ_inv, -⟩ :=
    MulAction.existsUnique_invariant_regularProbabilityMeasure (G := G) (X := X)
  have hθ_pos {A : NonemptyCompacts X} (hAY : A ∈ Y) : 0 < θ.toMeasure (A : Set X) := by
    obtain ⟨x, hxA⟩ := A.nonempty
    let Kx : Set X := closure (MulAction.orbit ΓG x)
    have hKxm : MulAction.IsMinimalSet ΓG Kx :=
      MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal ΓG x
    exact (MulAction.measure_pos_of_isOpen_nonempty_of_isMinimal θ.toMeasure hθ_inv
      hKxm.isClopen_of_finiteIndex_normal.isOpen hKxm.nonempty).trans_le
      (measure_mono (hKx_sub hAY hxA))
  let YSub := SubMulAction.ofIsMinimalSet hYm
  have _ : Finite YSub := Set.finite_coe_iff.mp <| by
    rw [SubMulAction.coe_ofIsMinimalSet]; exact hYfin
  have _ : DiscreteTopology YSub := inferInstance
  have _ : CompactSpace YSub := SubMulAction.compactSpace_of_isClosed
    (by rw [SubMulAction.coe_ofIsMinimalSet]; exact hYm.isClosed)
  have _ : Nonempty YSub := ⟨⟨A₀, (SubMulAction.mem_ofIsMinimalSet_iff hYm).mpr hA₀Y⟩⟩
  have _ : MulAction.IsMinimal G YSub := SubMulAction.isMinimal_of_isMinimalSet hYm
  let π : YSub → RegularProbabilityMeasure X := fun A ↦
    θ.restrictDiv (A.1 : Set X) (hθ_pos ((SubMulAction.mem_ofIsMinimalSet_iff hYm).mp A.2)).ne'
  have hπc : Continuous π := continuous_of_discreteTopology
  have hπeq (g : G) (A : YSub) : π (g • A) = g • π A := by
    have hpres : MeasurePreserving (Homeomorph.smul (G := G) g) θ.toMeasure θ.toMeasure :=
      ⟨(Homeomorph.smul g).continuous.measurable, hθ_inv g⟩
    have himg : Homeomorph.smul (G := G) g '' (A.1 : Set X) = ((g • A).1 : Set X) := by
      change (g • ·) '' (A.1 : Set X) = ((g • A.1 : NonemptyCompacts X) : Set X)
      rw [coe_smul_nonemptyCompacts]; rfl
    have hneA : θ.toMeasure (A.1 : Set X) ≠ 0 :=
      (hθ_pos ((SubMulAction.mem_ofIsMinimalSet_iff hYm).mp A.2)).ne'
    have hnegA : θ.toMeasure ((g • A).1 : Set X) ≠ 0 :=
      (hθ_pos ((SubMulAction.mem_ofIsMinimalSet_iff hYm).mp (g • A).2)).ne'
    have hmap := RegularProbabilityMeasure.map_restrictDiv_homeomorph θ (Homeomorph.smul g)
      hpres A.1.isCompact.isClosed.measurableSet hneA (himg.symm ▸ hnegA)
    change θ.restrictDiv ((g • A).1 : Set X) hnegA =
      (π A).map (Homeomorph.smul (G := G) g) (Homeomorph.smul g).continuous
    rw [hmap]
    exact RegularProbabilityMeasure.toMeasure_injective (by
      rw [RegularProbabilityMeasure.toMeasure_restrictDiv,
        RegularProbabilityMeasure.toMeasure_restrictDiv, himg])
  have hπinj : Function.Injective π := fun A₁ A₂ hAeq ↦ by
    have hdisj_contra : ∀ {B₁ B₂ : YSub}, π B₁ = π B₂ →
        ∀ x ∈ (B₁.1 : Set X), x ∉ (B₂.1 : Set X) → False := fun {B₁ B₂} hBeq x hxB₁ hxB₂ ↦ by
      have hB₁Y : B₁.1 ∈ Y := (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp B₁.2
      have hB₂Y : B₂.1 ∈ Y := (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp B₂.2
      let Kx : Set X := closure (MulAction.orbit ΓG x)
      have hKxm : MulAction.IsMinimalSet ΓG Kx :=
        MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal ΓG x
      have hKx_disj : Disjoint Kx (B₂.1 : Set X) := Set.disjoint_left.mpr fun z hzK hzB₂ ↦ by
        have hKzm := MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal ΓG z
        have heq_K : Kx = closure (MulAction.orbit ΓG z) :=
          (hKxm.eq_or_disjoint hKzm).resolve_right
            (Set.not_disjoint_iff.mpr ⟨z, hzK, subset_closure (MulAction.mem_orbit_self z)⟩)
        exact hxB₂ (hKx_sub hB₂Y hzB₂ (heq_K ▸ subset_closure (MulAction.mem_orbit_self x)))
      have hKx_pos : 0 < θ.toMeasure Kx := MulAction.measure_pos_of_isOpen_nonempty_of_isMinimal
        θ.toMeasure hθ_inv hKxm.isClopen_of_finiteIndex_normal.isOpen hKxm.nonempty
      have h1 : (π B₁).toMeasure Kx = θ.toMeasure Kx / θ.toMeasure (B₁.1 : Set X) := by
        rw [RegularProbabilityMeasure.restrictDiv_apply θ B₁.1.isCompact.isClosed.measurableSet,
          Set.inter_eq_left.mpr (hKx_sub hB₁Y hxB₁)]
      have h2 : (π B₂).toMeasure Kx = 0 := by
        rw [RegularProbabilityMeasure.restrictDiv_apply θ B₂.1.isCompact.isClosed.measurableSet,
          hKx_disj.inter_eq, measure_empty, ENNReal.zero_div]
      have hpos : 0 < (π B₁).toMeasure Kx :=
        h1 ▸ ENNReal.div_pos hKx_pos.ne' (measure_ne_top θ.toMeasure _)
      rw [hBeq, h2] at hpos; exact lt_irrefl 0 hpos
    by_contra hne
    have hset_ne : (A₁.1 : Set X) ≠ (A₂.1 : Set X) := fun h ↦
      hne (Subtype.ext (SetLike.coe_injective h))
    have hdiff : (∃ x ∈ (A₁.1 : Set X), x ∉ (A₂.1 : Set X)) ∨
        (∃ x ∈ (A₂.1 : Set X), x ∉ (A₁.1 : Set X)) := by
      by_contra hno; push Not at hno; exact hset_ne (Set.Subset.antisymm hno.1 hno.2)
    rcases hdiff with ⟨x, hx₁, hx₂⟩ | ⟨x, hx₂, hx₁⟩
    · exact hdisj_contra hAeq x hx₁ hx₂
    · exact hdisj_contra hAeq.symm x hx₂ hx₁
  let Z : Set (RegularProbabilityMeasure X) := Set.range π
  have hZ_min : MulAction.IsMinimalSet G Z := by
    rw [show Z = π '' Set.univ from Set.image_univ.symm]
    exact (MulAction.isMinimalSet_univ_iff.mpr ⟨‹_›, ‹_›⟩).image_of_surjective
      Function.surjective_id hπc hπeq isCompact_univ
  have hZ : IsMQuasifactor G Z := isMQuasifactor_iff.mpr hZ_min
  let ψ : YSub → SubMulAction.ofIsMinimalSet hZ_min := fun A ↦
    ⟨π A, (SubMulAction.mem_ofIsMinimalSet_iff hZ_min).mpr (Set.mem_range_self A)⟩
  have hψ_bij : Function.Bijective ψ :=
    ⟨fun _ _ h ↦ hπinj (congrArg Subtype.val h), fun ⟨_, hμ⟩ ↦
      let ⟨A, hA⟩ := (SubMulAction.mem_ofIsMinimalSet_iff hZ_min).mp hμ; ⟨A, Subtype.ext hA⟩⟩
  refine ⟨Z, hZ, areConjugated_iff.mpr ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ψ hψ_bij) (hπc.subtype_mk _),
    fun g A ↦ Subtype.ext (hπeq g A)⟩⟩

/-- **Theorem (`the:MXcharacterizationOdometerViaMinimalComponents`)**: three-way equivalence
characterizing infinite odometers among infinite subodometers via `M`-quasifactors. -/
theorem tfae_isOdometer_measure_quasifactors {G X : Type*} [Group G] [UniformSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsSubodometer G X) [Infinite X] :
    List.TFAE
      [ IsOdometer G X,
        ∀ (Y : Set (RegularProbabilityMeasure X)) (hY : IsMQuasifactor G Y),
          IsFactorOf G X (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hY)),
        ∀ (Y : Set (RegularProbabilityMeasure X)), Y.Finite → (hY : IsMQuasifactor G Y) →
          IsFactorOf G X (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hY)) ] := by
  have ⟨hXcpt, _, _, ⟨x₀⟩, hXmin, hXeq⟩ := isSubodometer_iff.mp hX
  have _ := hXcpt; have _ : Nonempty X := ⟨x₀⟩; have _ := hXmin; have _ := hXeq
  tfae_have 1 → 2 := fun hodo Y hY ↦ isFactorOf_of_isMQuasifactor_of_isOdometer hodo hY
  tfae_have 2 → 3 := fun h Y _ hY ↦ h Y hY
  tfae_have 3 → 1 := fun hall ↦
    (isOdometer_iff_forall_finite_isQuasifactor_isFactorOf hX).mpr fun Y hYfin hY ↦ by
      obtain ⟨Z, hZ, hconj⟩ := exists_mQuasifactor_areConjugated_of_finite_isQuasifactor hYfin hY
      obtain ⟨φ, _⟩ := areConjugated_iff.mp hconj
      have _ : Finite (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) :=
        Set.finite_coe_iff.mp (by rw [SubMulAction.coe_ofIsMinimalSet]; exact hYfin)
      have _ : Finite (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hZ)) :=
        Finite.of_equiv _ φ.toEquiv
      have hZfin : Z.Finite := Set.finite_coe_iff.mp (by
        simpa [SubMulAction.coe_ofIsMinimalSet] using
          (inferInstance : Finite (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hZ))))
      exact (hall Z hZfin hZ).of_areConjugated hconj.symm
  tfae_finish

/-- Explicit equivalence between `IsOdometer G X` and all `M`-quasifactors of `(X, G)` being
factors for an infinite subodometer `(X, G)`. -/
theorem isOdometer_iff_forall_isMQuasifactor_isFactorOf {G X : Type*} [Group G] [UniformSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsSubodometer G X) [Infinite X] :
    IsOdometer G X ↔ ∀ (Y : Set (RegularProbabilityMeasure X)) (hY : IsMQuasifactor G Y),
      IsFactorOf G X (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hY)) :=
  (tfae_isOdometer_measure_quasifactors hX).out 1 2

/-- Explicit equivalence between `IsOdometer G X` and all finite `M`-quasifactors of `(X, G)`
being factors for an infinite subodometer `(X, G)`. -/
theorem isOdometer_iff_forall_finite_isMQuasifactor_isFactorOf {G X : Type*} [Group G]
    [UniformSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : IsSubodometer G X) [Infinite X] :
    IsOdometer G X ↔
      ∀ (Y : Set (RegularProbabilityMeasure X)), Y.Finite → (hY : IsMQuasifactor G Y) →
        IsFactorOf G X (SubMulAction.ofIsMinimalSet (isMQuasifactor_iff.mp hY)) :=
  (tfae_isOdometer_measure_quasifactors hX).out 1 3

/-- **Introduction Theorem (iii) (`main.tex:186-188`)**: an infinite subodometer `(X, G)` is an
odometer if and only if `(RegularProbabilityMeasure X, G)` decomposes into factors of `(X, G)`. -/
theorem isOdometer_iff_decomposesIntoFactors_regularProbabilityMeasure {G X : Type*} [Group G]
    [UniformSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : IsSubodometer G X) [Infinite X] :
    IsOdometer G X ↔ DecomposesIntoFactors G X (RegularProbabilityMeasure X) := by
  rw [decomposesIntoFactors_iff]
  refine ⟨fun hodo ↦ ⟨(decomposesIntoSubodometers_iff.mp
      (hX.decomposesIntoSubodometers_induced).2).1, fun K hK ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ?_⟩
  · exact isFactorOf_of_isMQuasifactor_of_isOdometer hodo (isMQuasifactor_iff.mpr hK)
  · exact (isOdometer_iff_forall_isMQuasifactor_isFactorOf hX).mpr
      fun Y hY ↦ hall Y (isMQuasifactor_iff.mp hY)

end

end Papers.arxiv_2602_11034
