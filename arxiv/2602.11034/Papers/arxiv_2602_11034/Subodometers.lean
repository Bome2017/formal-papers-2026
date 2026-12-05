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

public import Papers.arxiv_2602_11034.Limits

/-!
# Fundamental Domains, Eigenvalues, and Subodometers (`arXiv:2602.11034`)

Formalizes Section 2 (`main.tex:345-350, 445-560`) of Cortez–Hauser (`arXiv:2602.11034`):
fundamental domains (`rem:fundamentalDomainsComposition` counterexample to `F' * F` and repair
`F * (Subtype.val '' F')`), induced equicontinuity, eigenhulls/eigenvalues, finite subodometers,
Stone uniformity, factor/conjugacy classification, scales, and universal/enveloping odometers.
-/

open Filter MeasureTheory Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity MeasureTheory.RegularProbabilityMeasure

namespace Papers.arxiv_2602_11034

public section

universe u_v

private lemma factorMap_comp {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [SMul G X] [SMul G Y] [SMul G Z] {π : X → Y} {ρ : Y → Z}
    (hπ : IsFactorMap G π) (hρ : IsFactorMap G ρ) : IsFactorMap G (ρ ∘ π) :=
  let ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ; let ⟨hρc, hρs, hρeq⟩ := isFactorMap_iff.mp hρ
  isFactorMap_iff.mpr ⟨hρc.comp hπc, hρs.comp hπs, fun g x ↦ by simp [hπeq, hρeq]⟩

private lemma isFactorMap_scaleProj {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) :
    IsFactorMap G (scaleProj h) :=
  isFactorMap_iff.mpr ⟨continuous_scaleProj h, surjective_scaleProj h, scaleProj_smul h⟩

/-! ### Section 1: Fundamental Domains and Index Calculus -/

private lemma mem_zpowers_swap01_iff (x : Equiv.Perm (Fin 3)) :
    x ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ↔ x = 1 ∨ x = Equiv.swap 0 1 := by
  have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [one_mem _, Subgroup.mem_zpowers _]⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h]

/-- Counterexample to `F' * F` as a composition of fundamental domains for non-normal
`Λ = ⟨(0 1)⟩ ≤ S_3`, `Γ = ⊥ ≤ Λ`, `F = {1, (0 1)(1 2), (1 2)}`, and `F' = {1, (0 1)}`. -/
theorem rem_fundamentalDomainsComposition_counterexample :
    let Λ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    let Γ : Subgroup (Equiv.Perm (Fin 3)) := ⊥
    let F : Set (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2}
    let F' : Set (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}
    Γ ≤ Λ ∧ F' ⊆ (Λ : Set (Equiv.Perm (Fin 3))) ∧ IsFundamentalDomain Λ F ∧
      IsFundamentalDomain (Γ.subgroupOf Λ) ((Subtype.val : Λ → Equiv.Perm (Fin 3)) ⁻¹' F') ∧
      ¬ IsFundamentalDomain Γ (F' * F) := by
  intro Λ Γ F F'
  refine ⟨bot_le, fun x hx ↦ (mem_zpowers_swap01_iff x).mpr hx,
    isFundamentalDomain_iff.mpr fun g ↦ ?_, isFundamentalDomain_iff.mpr fun ⟨g, hg⟩ ↦ ?_,
    fun h ↦ ?_⟩
  · let l₁ : List (Equiv.Perm (Fin 3)) := [1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2]
    let l₂ : List (Equiv.Perm (Fin 3)) := [1, Equiv.swap 0 1]
    obtain ⟨a, ha, b, hb, hab, hu⟩ := (by decide : ∀ g : Equiv.Perm (Fin 3),
      ∃ a ∈ l₁, ∃ b ∈ l₂, a * b = g ∧ ∀ a' ∈ l₁, ∀ b' ∈ l₂, a' * b' = g → a' = a ∧ b' = b) g
    exact ⟨(⟨a, by simpa [F, l₁] using ha⟩, ⟨b, (mem_zpowers_swap01_iff b).mpr
      (by simpa [l₂] using hb)⟩), hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h ↦ by
        have ⟨h1, h2⟩ := hu a' (by simpa [F, l₁] using ha') b'
          (by simpa [l₂] using (mem_zpowers_swap01_iff b').mp hb') h; subst h1 h2; rfl⟩
  · exact ⟨(⟨⟨g, hg⟩, (mem_zpowers_swap01_iff g).mp hg⟩, ⟨1, Subgroup.one_mem _⟩),
      Subtype.ext (mul_one g), fun ⟨⟨a, _⟩, ⟨b, hb⟩⟩ h ↦ by
        obtain rfl : b = 1 := Subtype.ext (Subgroup.mem_bot.mp hb)
        obtain rfl : a = ⟨g, hg⟩ := Subtype.ext (by simpa using congrArg Subtype.val h); rfl⟩
  · obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, _⟩ :=
      (isFundamentalDomain_iff.mp h) (Equiv.swap 1 2 * Equiv.swap 0 1)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hx
    exact (by decide : ∀ a b : Equiv.Perm (Fin 3), a ∈ ([1, Equiv.swap 0 1] : List _) →
      b ∈ ([1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2] : List _) →
      a * b ≠ Equiv.swap 1 2 * Equiv.swap 0 1) a b (by simpa [F'] using ha)
      (by simpa [F] using hb) (hab.trans (by simpa [Subgroup.mem_bot.mp hy] using hxy))

/-- Sharp composition law for fundamental domains (`F * (Subtype.val '' F')`). -/
theorem isFundamentalDomain_mul {G : Type*} [Group G] {Γ Λ : Subgroup G} (hΓΛ : Γ ≤ Λ)
    {F : Set G} (hF : IsFundamentalDomain Λ F) {F' : Set Λ}
    (hF' : IsFundamentalDomain (Γ.subgroupOf Λ) F') :
    IsFundamentalDomain Γ (F * (Subtype.val '' F')) := by
  rw [isFundamentalDomain_iff] at hF hF' ⊢; intro g
  obtain ⟨⟨⟨f, hf⟩, ⟨l, hl⟩⟩, hfl, huniqF⟩ := hF g
  obtain ⟨⟨⟨f', hf'⟩, ⟨γ, hγ⟩⟩, hf'γ, huniqF'⟩ := hF' ⟨l, hl⟩
  have hf'_eq : (f'.1 : G) * γ.1 = l := congrArg Subtype.val hf'γ
  refine ⟨(⟨f * f'.1, Set.mul_mem_mul hf ⟨f', hf', rfl⟩⟩, ⟨γ.1, hγ⟩),
    by dsimp; rw [mul_assoc, hf'_eq, hfl], fun ⟨⟨x, hx⟩, ⟨γ', hγ'⟩⟩ h ↦ ?_⟩
  dsimp at h; obtain ⟨f₁, hf₁, _, ⟨f₁', hf₁', rfl⟩, rfl⟩ := Set.mem_mul.mp hx
  have hp1 : (⟨⟨f₁, hf₁⟩, ⟨f₁'.1 * γ', Λ.mul_mem f₁'.2 (hΓΛ hγ')⟩⟩ : F × Λ) =
      ⟨⟨f, hf⟩, ⟨l, hl⟩⟩ := huniqF _ (by dsimp; rwa [← mul_assoc])
  have hp2 : (⟨⟨f₁', hf₁'⟩, ⟨⟨γ', hΓΛ hγ'⟩, hγ'⟩⟩ : F' × Γ.subgroupOf Λ) =
      ⟨⟨f', hf'⟩, ⟨γ, hγ⟩⟩ := huniqF' _ (Subtype.ext (congrArg (fun p : F × Λ ↦ p.2.1) hp1))
  have h1 : f₁ = f := congrArg (fun p : F × Λ ↦ p.1.1) hp1
  have h2 : f₁' = f' := congrArg (fun p : F' × Γ.subgroupOf Λ ↦ p.1.1) hp2
  ext; · dsimp; rw [h1, h2]
  · exact congrArg (fun p : F' × Γ.subgroupOf Λ ↦ ((p.2 : Γ.subgroupOf Λ) : Λ).1) hp2

/-- Multiplicativity of subgroup indices `[G : Λ] * [Λ : Γ] = [G : Γ]` for `Γ ≤ Λ`. -/
theorem index_mul_relIndex_eq {G : Type*} [Group G] {Γ Λ : Subgroup G} (hΓΛ : Γ ≤ Λ) :
    Λ.index * Γ.relIndex Λ = Γ.index := (Nat.mul_comm _ _).trans (Subgroup.relIndex_mul_index hΓΛ)

/-- If `Γ ≤ Λ` with `Γ.FiniteIndex` and `Γ.index = Λ.index`, then `Γ = Λ`. -/
theorem eq_of_le_of_index_eq {G : Type*} [Group G] {Γ Λ : Subgroup G} (hΓΛ : Γ ≤ Λ)
    [Γ.FiniteIndex] (hind : Γ.index = Λ.index) : Γ = Λ :=
  have _ : Λ.FiniteIndex := Subgroup.finiteIndex_of_le hΓΛ
  le_antisymm hΓΛ (Subgroup.relIndex_eq_one.mp (Nat.mul_right_cancel
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (by rw [Subgroup.relIndex_mul_index hΓΛ, hind, one_mul])))

/-! ### Section 2: Induced Equicontinuity, Eigenhulls, and Eigenvalues -/

/-- Uniform equicontinuity on `NonemptyCompacts X` inherited from `(X, G)`. -/
theorem isUniformEquicontinuous_nonemptyCompacts (G X : Type*) [Group G] [UniformSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction.IsUniformEquicontinuous G (NonemptyCompacts X) := inferInstance

/-- Uniform equicontinuity on `RegularProbabilityMeasure X` inherited from `(X, G)`. -/
theorem isUniformEquicontinuous_regularProbabilityMeasure (G X : Type*) [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction.IsUniformEquicontinuous G (RegularProbabilityMeasure X) := inferInstance

/-- `eigenhull S` is conjugation invariant. -/
theorem isConjugationInvariant_eigenhull {G : Type*} [Group G] (S : Set (Subgroup G)) :
    IsConjugationInvariant (eigenhull S) := isConjugationInvariant_iff.mpr fun Λ hΛ h ↦
  let ⟨hΛfin, Γ, hΓS, g, hle⟩ := mem_eigenhull_iff.mp hΛ; let _ := hΛfin
  mem_eigenhull_iff.mpr ⟨finiteIndex_conjSubgroup Λ h, Γ, hΓS, h * g,
    (conjSubgroup_conjSubgroup Γ g h).symm ▸ conjSubgroup_mono hle h⟩

/-- `eigenhull S` is upward closed in `subfin G`. -/
theorem isUpwardClosed_eigenhull {G : Type*} [Group G] (S : Set (Subgroup G)) :
    IsUpwardClosed (eigenhull S) := isUpwardClosed_iff.mpr fun _ hΛ₁ _ hΛ₂fin hle ↦
  let ⟨_, Γ, hΓS, g, hΓle⟩ := mem_eigenhull_iff.mp hΛ₁
  mem_eigenhull_iff.mpr ⟨hΛ₂fin, Γ, hΓS, g, hΓle.trans hle⟩

/-- Any family `S ⊆ subfin G` is contained in `eigenhull S`. -/
theorem subset_eigenhull {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hS : ∀ Γ ∈ S, Γ.FiniteIndex) : S ⊆ eigenhull S := fun Γ hΓ ↦
  mem_eigenhull_iff.mpr ⟨hS Γ hΓ, Γ, hΓ, 1, (conjSubgroup_one Γ).le⟩

/-- `eigenhull S` is contained in any conjugation-invariant upward-closed set containing `S`. -/
theorem eigenhull_minimal {G : Type*} [Group G] {S T : Set (Subgroup G)} (hST : S ⊆ T)
    (hconj : IsConjugationInvariant T) (hup : IsUpwardClosed T) : eigenhull S ⊆ T := fun _ hΛ ↦
  let ⟨hΛfin, Γ, hΓS, g, hle⟩ := mem_eigenhull_iff.mp hΛ
  (isUpwardClosed_iff.mp hup) _ ((isConjugationInvariant_iff.mp hconj) Γ (hST hΓS) g) _ hΛfin hle

private def conjQuotMap {G : Type*} [Group G] (Γ : Subgroup G) (g : G) :
    G ⧸ Γ → G ⧸ conjSubgroup Γ g :=
  Quotient.lift (fun h : G ↦ QuotientGroup.mk (s := conjSubgroup Γ g) (h * g⁻¹))
    fun h₁ h₂ h12 ↦ QuotientGroup.eq.mpr <| mem_conjSubgroup_iff.mpr <|
      (by group : g⁻¹ * ((h₁ * g⁻¹)⁻¹ * (h₂ * g⁻¹)) * g = h₁⁻¹ * h₂) ▸
        QuotientGroup.eq.mp (Quotient.sound h12)

private lemma isFactorMap_conjQuotMap {G : Type*} [Group G] (Γ : Subgroup G) (g : G) :
    IsFactorMap G (conjQuotMap Γ g) := isFactorMap_iff.mpr
  ⟨continuous_of_discreteTopology, fun q ↦ Quotient.inductionOn q fun h ↦
    ⟨QuotientGroup.mk (h * g), by simp [conjQuotMap]⟩, fun k q ↦ Quotient.inductionOn q fun h ↦
    by change QuotientGroup.mk (k * h * g⁻¹) = QuotientGroup.mk (k * (h * g⁻¹)); rw [mul_assoc]⟩

/-- For any action `(X, G)`, `eigenvalues G X` is conjugation invariant. -/
theorem isConjugationInvariant_eigenvalues (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] : IsConjugationInvariant (eigenvalues G X) := isConjugationInvariant_iff.mpr
  fun Γ hΓ g ↦ let ⟨hΓfin, hfac⟩ := mem_eigenvalues_iff.mp hΓ; let _ := hΓfin
  let ⟨π, hπ⟩ := isFactorOf_iff.mp hfac; mem_eigenvalues_iff.mpr ⟨finiteIndex_conjSubgroup Γ g,
    isFactorOf_iff.mpr ⟨conjQuotMap Γ g ∘ π, factorMap_comp hπ (isFactorMap_conjQuotMap Γ g)⟩⟩

/-- For any action `(X, G)`, `eigenvalues G X` is upward closed in `subfin G`. -/
theorem isUpwardClosed_eigenvalues (G X : Type*) [Group G] [TopologicalSpace X] [SMul G X] :
    IsUpwardClosed (eigenvalues G X) := isUpwardClosed_iff.mpr fun _ hΓ _ hΛfin hle ↦
  let ⟨_, hfac⟩ := mem_eigenvalues_iff.mp hΓ; let ⟨π, hπ⟩ := isFactorOf_iff.mp hfac
  mem_eigenvalues_iff.mpr
    ⟨hΛfin, isFactorOf_iff.mpr ⟨scaleProj hle ∘ π, factorMap_comp hπ (isFactorMap_scaleProj hle)⟩⟩

/-- For a minimal action `(X, G)` and any `x : X`, `basepointEigenvalues G x` is a filter of
finite-index subgroups. -/
theorem isFilter_basepointEigenvalues (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [MulAction.IsMinimal G X] (x : X) : IsFilter (basepointEigenvalues G x) := by
  rw [isFilter_iff, isUpwardClosed_iff, isScale_iff]
  refine ⟨fun _ hΓ _ hΛfin hle ↦ ?_, fun _ h ↦ (mem_basepointEigenvalues_iff.mp h).1, ?_⟩
  · obtain ⟨_, π, hπ, hπx⟩ := mem_basepointEigenvalues_iff.mp hΓ
    exact mem_basepointEigenvalues_iff.mpr ⟨hΛfin, scaleProj hle ∘ π,
      factorMap_comp hπ (isFactorMap_scaleProj hle), by dsimp; rw [hπx, scaleProj_mk]⟩
  · intro Γ₁ hΓ₁ Γ₂ hΓ₂
    obtain ⟨h1f, π₁, hπ₁, hπ₁x⟩ := mem_basepointEigenvalues_iff.mp hΓ₁
    obtain ⟨h2f, π₂, hπ₂, hπ₂x⟩ := mem_basepointEigenvalues_iff.mp hΓ₂
    have _ := h1f; have _ := h2f; have h1 := isFactorMap_iff.mp hπ₁
    have h2 := isFactorMap_iff.mp hπ₂; let P (z : X) : (G ⧸ Γ₁) × (G ⧸ Γ₂) := (π₁ z, π₂ z)
    have hsm1 (Γ : Subgroup G) (g : G) : g • QuotientGroup.mk (s := Γ) 1 = QuotientGroup.mk g :=
      congrArg QuotientGroup.mk (mul_one g)
    have hP_orb (z : X) : ∃ g : G, P z = (QuotientGroup.mk g, QuotientGroup.mk g) :=
      let ⟨_, hy, g, heq⟩ := (MulAction.dense_orbit G x).inter_open_nonempty
        (P ⁻¹' {P z}) ((isOpen_discrete _).preimage (h1.1.prodMk h2.1)) ⟨z, rfl⟩
      ⟨g, by rw [← hy, ← heq]; simp [P, h1.2.2, h2.2.2, hπ₁x, hπ₂x, hsm1]⟩
    choose f hf using hP_orb
    have hmk {a b : G} (h : (QuotientGroup.mk (s := Γ₁) a, QuotientGroup.mk (s := Γ₂) a) =
        (QuotientGroup.mk b, QuotientGroup.mk b)) :
        QuotientGroup.mk (s := Γ₁ ⊓ Γ₂) a = QuotientGroup.mk b := QuotientGroup.eq.mpr
      ⟨QuotientGroup.eq.mp (Prod.mk.inj h).1, QuotientGroup.eq.mp (Prod.mk.inj h).2⟩
    refine ⟨Γ₁ ⊓ Γ₂, mem_basepointEigenvalues_iff.mpr ⟨inferInstance,
      fun z ↦ QuotientGroup.mk (f z), isFactorMap_iff.mpr
      ⟨continuous_def.mpr fun _ _ ↦ isOpen_iff_mem_nhds.mpr fun z hz ↦
          Filter.mem_of_superset (((isOpen_discrete {P z}).preimage (h1.1.prodMk h2.1)).mem_nhds
            rfl) fun z' (hz' : P z' = P z) ↦
            by simpa [hmk ((hf z').symm.trans (hz'.trans (hf z)))] using hz,
        fun q ↦ Quotient.inductionOn q fun g ↦ ⟨g • x, hmk <| (hf _).symm.trans <| by
          dsimp [P]; rw [h1.2.2, h2.2.2, hπ₁x, hπ₂x, hsm1, hsm1]⟩,
        fun k z ↦ hmk <| (hf _).symm.trans <| by
          have ⟨h1z, h2z⟩ := Prod.mk.inj (hf z); dsimp [P]; rw [h1.2.2, h2.2.2, h1z, h2z]; rfl⟩,
      hmk <| (hf x).symm.trans <| by dsimp [P]; rw [hπ₁x, hπ₂x]⟩, le_rfl⟩

/-- The eigenhull of `basepointEigenvalues G x` equals `eigenvalues G X`. -/
theorem eigenhull_basepointEigenvalues_eq (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (x : X) : eigenhull (basepointEigenvalues G x) = eigenvalues G X := by
  refine Subset.antisymm (eigenhull_minimal (basepointEigenvalues_subset_eigenvalues x)
    (isConjugationInvariant_eigenvalues G X) (isUpwardClosed_eigenvalues G X)) fun Λ hΛ ↦ ?_
  obtain ⟨hΛfin, hfac⟩ := mem_eigenvalues_iff.mp hΛ; have _ := hΛfin
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hfac; obtain ⟨g, hg⟩ := Quotient.exists_rep (π x)
  exact mem_eigenhull_iff.mpr ⟨hΛfin, conjSubgroup Λ g, mem_basepointEigenvalues_iff.mpr
    ⟨finiteIndex_conjSubgroup Λ g, conjQuotMap Λ g ∘ π,
      factorMap_comp hπ (isFactorMap_conjQuotMap Λ g),
      by dsimp; rw [← hg]; exact congrArg QuotientGroup.mk (mul_inv_cancel g)⟩,
    g⁻¹, by rw [conjSubgroup_conjSubgroup, inv_mul_cancel, conjSubgroup_one]⟩

/-! ### Section 3: Finite Subodometers -/

/-- Any finite minimal Hausdorff action is a subodometer. -/
theorem isSubodometer_of_finite (G X : Type*) [Group G] [UniformSpace X] [T2Space X] [Finite X]
    [Nonempty X] [MulAction G X] [MulAction.IsMinimal G X] : IsSubodometer G X :=
  let _ : CompactSpace X := inferInstance; let _ : DiscreteTopology X := inferInstance
  isSubodometer_iff.mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, MulAction.isUniformEquicontinuous_iff_entourage.mpr fun _ hV ↦
      ⟨Set.diagonal X, nhdsSet_diagonal_eq_uniformity (α := X) ▸
        (isOpen_discrete _).mem_nhdsSet.mpr subset_rfl,
        fun x y (hxy : x = y) _ ↦ by subst hxy; exact refl_mem_uniformity hV⟩⟩

/-- For a finite `G`-set `X`, the stabilizer of every point `x : X` has finite index in `G`. -/
theorem finiteIndex_stabilizer_of_finite {G X : Type*} [Group G] [Finite X] [MulAction G X]
    (x : X) : (MulAction.stabilizer G x).FiniteIndex :=
  let _ : Finite (MulAction.orbit G x) := Subtype.finite
  have _ : Finite (G ⧸ MulAction.stabilizer G x) :=
    (Equiv.finite_iff (MulAction.orbitEquivQuotientStabilizer G x)).mp inferInstance
  Subgroup.finiteIndex_of_finite_quotient

private lemma finite_minimal_orbit_eq_univ (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [Finite X] [MulAction G X] [MulAction.IsMinimal G X] (x y : X) :
    ∃ g : G, g • x = y := by
  have _ : DiscreteTopology X := inferInstance
  obtain ⟨_, hy, g, rfl⟩ := (MulAction.dense_orbit G x).inter_open_nonempty {y}
    (isOpen_discrete {y}) ⟨y, rfl⟩; exact ⟨g, hy⟩

/-- Pointed factor maps between finite minimal Hausdorff actions correspond to inclusions of
stabilizers. -/
theorem exists_factorMap_iff_stabilizer_le {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] [Finite X] [Finite Y] [MulAction G X]
    [MulAction G Y] [MulAction.IsMinimal G X] [MulAction.IsMinimal G Y] (x : X) (y : Y) :
    (∃ π : X → Y, IsFactorMap G π ∧ π x = y) ↔
      MulAction.stabilizer G x ≤ MulAction.stabilizer G y := by
  have _ : DiscreteTopology X := inferInstance; have _ : DiscreteTopology Y := inferInstance
  refine ⟨fun ⟨π, hπ, hπx⟩ g (hg : g • x = x) ↦
      by change g • y = y; rw [← hπx, ← (isFactorMap_iff.mp hπ).2.2 g x, hg], fun hle ↦ ?_⟩
  classical
  let c (x' : X) := (finite_minimal_orbit_eq_univ G x x').choose
  have hsmul (g : G) : c (g • x) • y = g • y := by
    rw [← inv_smul_eq_iff, ← mul_smul]; exact hle (by
      change (g⁻¹ * c (g • x)) • x = x
      rw [mul_smul, (finite_minimal_orbit_eq_univ G x (g • x)).choose_spec, inv_smul_smul])
  exact ⟨fun x' ↦ c x' • y, isFactorMap_iff.mpr ⟨continuous_of_discreteTopology,
    fun y' ↦ let ⟨g, hg⟩ := finite_minimal_orbit_eq_univ G y y'; ⟨g • x, (hsmul g).trans hg⟩,
    fun g x' ↦ let ⟨h, hh⟩ := finite_minimal_orbit_eq_univ G x x'
      by rw [← hh, ← mul_smul, hsmul (g * h), hsmul h, mul_smul]⟩, by simpa using hsmul 1⟩

/-- Pointed conjugacies between finite minimal Hausdorff actions correspond to equality of
stabilizers. -/
theorem exists_conjugacy_iff_stabilizer_eq {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] [Finite X] [Finite Y] [MulAction G X]
    [MulAction G Y] [MulAction.IsMinimal G X] [MulAction.IsMinimal G Y] (x : X) (y : Y) :
    (∃ ι : X ≃ₜ Y, IsConjugacy G ι ∧ ι x = y) ↔
      MulAction.stabilizer G x = MulAction.stabilizer G y := by
  have _ : DiscreteTopology X := inferInstance; have _ : DiscreteTopology Y := inferInstance
  refine ⟨fun ⟨ι, hι, hιx⟩ ↦ le_antisymm
    (fun g (hg : g • x = x) ↦ by change g • y = y; rw [← hιx, ← (isConjugacy_iff.mp hι) g x, hg])
    (fun g (hg : g • y = y) ↦ ι.injective (by rw [(isConjugacy_iff.mp hι) g x, hιx, hg])),
    fun heq ↦ ?_⟩
  obtain ⟨π, hπ, hπx⟩ := (exists_factorMap_iff_stabilizer_le x y).mpr heq.le
  obtain ⟨ρ, hρ, hρy⟩ := (exists_factorMap_iff_stabilizer_le y x).mpr heq.ge
  have hπeq := (isFactorMap_iff.mp hπ).2.2; have hρeq := (isFactorMap_iff.mp hρ).2.2
  exact ⟨⟨⟨π, ρ,
      fun x' ↦ by
        obtain ⟨g, rfl⟩ := finite_minimal_orbit_eq_univ G x x'; rw [hπeq, hρeq, hπx, hρy],
      fun y' ↦ by
        obtain ⟨g, rfl⟩ := finite_minimal_orbit_eq_univ G y y'; rw [hρeq, hπeq, hρy, hπx]⟩,
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩,
    isConjugacy_iff.mpr hπeq, hπx⟩

/-- Every finite minimal Hausdorff action `(X, G)` is conjugated to `(G ⧸ stabilizer G x, G)`. -/
theorem areConjugated_quotient_stabilizer {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
    [Finite X] [MulAction G X] [MulAction.IsMinimal G X] (x : X) :
    AreConjugated G X (G ⧸ MulAction.stabilizer G x) :=
  have _ := finiteIndex_stabilizer_of_finite (G := G) x
  have _ : Finite (G ⧸ MulAction.stabilizer G x) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  let ⟨ι, hι, _⟩ := (exists_conjugacy_iff_stabilizer_eq x
    (QuotientGroup.mk (s := MulAction.stabilizer G x) 1)).mpr
    (MulAction.stabilizer_quotient (MulAction.stabilizer G x)).symm
  areConjugated_iff.mpr ⟨ι, isConjugacy_iff.mp hι⟩

/-- For a finite-index subgroup `Γ ≤ G`, `(G ⧸ Γ, G)` is an odometer iff `Γ` is normal. -/
theorem isOdometer_quotient_iff_normal {G : Type*} [Group G] (Γ : Subgroup G) [Γ.FiniteIndex] :
    IsOdometer G (G ⧸ Γ) ↔ Γ.Normal := by
  rw [isOdometer_iff]; constructor
  · rintro ⟨_, hrot⟩; obtain ⟨grp, _, φ, hact⟩ := isGroupRotation_iff.mp hrot; let _ := grp
    exact (Subgroup.ext fun g ↦ by
      have h1 : g ∈ Γ ↔ g • (QuotientGroup.mk (s := Γ) 1) = QuotientGroup.mk (s := Γ) 1 := by
        rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
      rw [MonoidHom.mem_ker, h1, hact g (QuotientGroup.mk 1)]
      exact ⟨fun h ↦ mul_right_cancel (h.trans (one_mul _).symm),
        fun h ↦ by rw [h, one_mul]⟩ : Γ = φ.ker) ▸ φ.normal_ker
  · intro _; have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
    exact ⟨isSubodometer_of_finite G (G ⧸ Γ), isGroupRotation_iff.mpr ⟨inferInstance,
      inferInstance, QuotientGroup.mk' Γ, fun _ q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩⟩

/-! ### Section 4: Subodometers, Stone Uniformity, and Factor Classification -/

private lemma isSubodometer_of_basis_invariant_eqRel {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [MulAction.IsMinimal G X]
    (hbasis : ∀ ε ∈ 𝓤 X, ∃ R : Set (X × X), R ∈ 𝓤 X ∧ R ⊆ ε ∧
      Equivalence (fun x y ↦ (x, y) ∈ R) ∧
      ∀ g : G, ∀ x y : X, (x, y) ∈ R → (g • x, g • y) ∈ R) : IsSubodometer G X :=
  isSubodometer_iff.mpr ⟨inferInstance, inferInstance,
    zeroDimensionalSpace_iff_totallyDisconnectedSpace.mp <|
      zeroDimensionalSpace_iff_forall_isOpen.mpr fun x _ hUo hxU ↦
        let ⟨ε, hε, hεU⟩ := Filter.mem_comap.mp
          (nhds_eq_comap_uniformity (x := x) ▸ hUo.mem_nhds hxU)
        let ⟨R, hR, hRε, hReq, _⟩ := hbasis ε hε
        ⟨{z | (x, z) ∈ R}, ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy ↦
            Filter.mem_of_superset (mem_nhds_left y hR) fun _ hz hzx ↦
              hy (hReq.trans hzx (hReq.symm hz))), isOpen_iff_mem_nhds.mpr fun y hy ↦
            Filter.mem_of_superset (mem_nhds_left y hR) fun _ hz ↦ hReq.trans hy hz⟩,
          hReq.refl x, fun _ hz ↦ hεU (hRε hz)⟩,
    inferInstance, inferInstance, MulAction.isUniformEquicontinuous_iff_entourage.mpr fun ε hε ↦
      let ⟨R, hR, hRε, _, hRinv⟩ := hbasis ε hε; ⟨R, hR, fun _ _ hxy g ↦ hRε (hRinv g _ _ hxy)⟩⟩

/-- **Stone Uniformity Characterization (`pro:characterizationEquicontinuousStone`)**: a minimal
compact Hausdorff action `(X, G)` is a subodometer if and only if `𝓤 X` has a basis of closed
`G`-invariant equivalence relations. -/
theorem isSubodometer_iff_basis_invariant_eqRel (G X : Type*) [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] : IsSubodometer G X ↔ ∀ ε ∈ 𝓤 X, ∃ R : Set (X × X),
      R ∈ 𝓤 X ∧ R ⊆ ε ∧ IsClosed R ∧ Equivalence (fun x y ↦ (x, y) ∈ R) ∧
      ∀ g : G, ∀ x y : X, (x, y) ∈ R → (g • x, g • y) ∈ R := by
  refine ⟨fun hX ε hε ↦ ?_, fun hb ↦ isSubodometer_of_basis_invariant_eqRel fun ε hε ↦
    let ⟨R, hR, hRε, _, hReq, hRinv⟩ := hb ε hε; ⟨R, hR, hRε, hReq, hRinv⟩⟩
  have ⟨_, _, hXtd, _, _, heq⟩ := isSubodometer_iff.mp hX
  obtain ⟨δ, hδ, hδsym, hδcomp⟩ := comp_symm_mem_uniformity_sets hε; have _ := hδsym
  have hcover (x : X) : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ U ×ˢ U ⊆ ε :=
    let ⟨_, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (mem_nhds_left x hδ)
    let ⟨U, hUcl, hxU, hUV⟩ := zeroDimensionalSpace_iff_forall_isOpen.mp
      (zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr hXtd) x _ hVo hxV
    ⟨U, hUcl, hxU, fun _ ⟨ha, hb⟩ ↦ hδcomp ⟨x, SetRel.symm δ (hVsub (hUV ha)), hVsub (hUV hb)⟩⟩
  choose U hUcl hxU hUsub using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hUcl x).isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  let E₀ : Set (X × X) := {p | ∀ x ∈ t, (p.1 ∈ U x ↔ p.2 ∈ U x)}
  have hE₀_clop : IsClopen E₀ := (by ext ⟨a, b⟩; simp [E₀, iff_iff_and_or_not_and_not] :
      E₀ = ⋂ x ∈ t, (U x ×ˢ U x ∪ (U x)ᶜ ×ˢ (U x)ᶜ)) ▸ isClopen_biInter_finset fun x _ ↦
    ((hUcl x).prod (hUcl x)).union ((hUcl x).compl.prod (hUcl x).compl)
  let R : Set (X × X) := {p | ∀ g : G, (g • p.1, g • p.2) ∈ E₀}
  obtain ⟨η, hη, hη_eq⟩ := MulAction.isUniformEquicontinuous_iff_entourage.mp heq E₀
    (nhdsSet_diagonal_eq_uniformity (α := X) ▸
      hE₀_clop.isOpen.mem_nhdsSet.mpr fun ⟨_, _⟩ (h : _ = _) _ _ ↦ h ▸ Iff.rfl)
  refine ⟨R, Filter.mem_of_superset hη (fun _ hab g ↦ hη_eq hab g), fun ⟨a, _⟩ hab ↦
      let ⟨x, hxt, hax⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ a))
      hUsub x ⟨hax, (by simpa using hab 1 x hxt : _ ↔ _).mp hax⟩,
    (by ext ⟨a, b⟩; simp [R] : R = ⋂ g : G, Prod.map (g • ·) (g • ·) ⁻¹' E₀) ▸
      isClosed_iInter fun g ↦ hE₀_clop.isClosed.preimage
        ((continuous_const_smul g).prodMap (continuous_const_smul g)),
    ⟨fun _ _ _ _ ↦ Iff.rfl, fun h g x hx ↦ (h g x hx).symm,
      fun h₁ h₂ g x hx ↦ (h₁ g x hx).trans (h₂ g x hx)⟩,
    fun g x y hxy k ↦ by simpa only [mul_smul] using hxy (k * g)⟩

/-- Equivalence-relation characterization of subodometers without requiring closedness of `R`. -/
theorem isSubodometer_iff_basis_invariant_eqRel' (G X : Type*) [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] : IsSubodometer G X ↔ ∀ ε ∈ 𝓤 X, ∃ R : Set (X × X),
      R ∈ 𝓤 X ∧ R ⊆ ε ∧ Equivalence (fun x y ↦ (x, y) ∈ R) ∧
      ∀ g : G, ∀ x y : X, (x, y) ∈ R → (g • x, g • y) ∈ R :=
  ⟨fun h ε hε ↦ let ⟨R, hR, hRε, _, hReq, hRinv⟩ :=
    (isSubodometer_iff_basis_invariant_eqRel G X).mp h ε hε; ⟨R, hR, hRε, hReq, hRinv⟩,
   isSubodometer_of_basis_invariant_eqRel⟩

/-- **Factor Persistence (`pro:EIGfactorsAndConjugacyInvariant` (iii))**: any Hausdorff
factor of a subodometer is a subodometer. -/
theorem IsSubodometer.of_isFactorOf {G X Y : Type*} [Group G] [UniformSpace X] [UniformSpace Y]
    [T2Space Y] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G Y]
    (hX : IsSubodometer G X) (hXY : IsFactorOf G X Y) : IsSubodometer G Y := by
  have ⟨_, _, hXtd, hXne, _, _⟩ := isSubodometer_iff.mp hX
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hXY; obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ
  have _ : Nonempty Y := ⟨π hXne.some⟩
  have _ : ZeroDimensionalSpace X := zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr hXtd
  have _ := NonemptyCompacts.totallyDisconnectedSpace (X := X)
  have hemb := NonemptyCompacts.isClosedEmbedding_nonemptyCompactFiberMap π hπc hπs
    (MulAction.isOpenMap_of_equivariant_of_isMinimal_isUniformEquicontinuous hπc hπs hπeq)
  exact isSubodometer_iff.mpr ⟨hπs.compactSpace hπc, inferInstance,
    totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr fun x _ hy _ hz ↦
      hemb.injective <| let hcc := hemb.continuous.image_connectedComponent_eq_singleton x
        (hcc ▸ Set.mem_image_of_mem _ hy).trans (hcc ▸ Set.mem_image_of_mem _ hz).symm,
    inferInstance, MulAction.IsMinimal.of_surjective_equivariant (φ := id) hπc hπs hπeq,
    MulAction.IsUniformEquicontinuous.of_surjective_equivariant hπc hπs hπeq⟩

private lemma factorMap_eq_of_eq_at {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [MulAction G X] [MulAction G Y] [MulAction.IsMinimal G X]
    {f₁ f₂ : X → Y} (hf₁c : Continuous f₁) (hf₁eq : ∀ g : G, ∀ x : X, f₁ (g • x) = g • f₁ x)
    (hf₂c : Continuous f₂) (hf₂eq : ∀ g : G, ∀ x : X, f₂ (g • x) = g • f₂ x) {x₀ : X}
    (hx₀ : f₁ x₀ = f₂ x₀) : f₁ = f₂ :=
  funext fun x ↦ ((MulAction.dense_orbit G x₀).closure_eq ▸ closure_minimal
    (by rintro _ ⟨g, rfl⟩; change f₁ (g • x₀) = f₂ (g • x₀); rw [hf₁eq, hf₂eq, hx₀])
    (isClosed_eq hf₁c hf₂c)) (Set.mem_univ x)

private lemma exists_factorMap_limit {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [MulAction G X] [MulAction.IsMinimal G X]
    {S : Set (Subgroup G)} (hS : IsScale S) (x₀ : X) (π : ∀ Γ : S, X → G ⧸ Γ.1)
    (hπ : ∀ Γ : S, IsFactorMap G (π Γ))
    (hcompat₀ : ∀ ⦃Γ Λ : S⦄ (h : Γ.1 ≤ Λ.1), scaleProj h (π Γ x₀) = π Λ x₀) :
    ∃ Φ : X → SubodometerLimit G S, IsFactorMap G Φ ∧ ∀ x Γ, (Φ x).coord Γ = π Γ x := by
  let _ := SubodometerLimit.isMinimal hS; let Φ (x : X) : SubodometerLimit G S :=
    ⟨fun Γ ↦ π Γ x, fun Γ Λ h ↦ congrFun (factorMap_eq_of_eq_at
      ((continuous_scaleProj h).comp (isFactorMap_iff.mp (hπ Γ)).1)
      (fun g z ↦ by simp [(isFactorMap_iff.mp (hπ Γ)).2.2])
      (isFactorMap_iff.mp (hπ Λ)).1 (isFactorMap_iff.mp (hπ Λ)).2.2 (hcompat₀ h)) x⟩
  have hc : Continuous Φ :=
    continuous_induced_rng.mpr (continuous_pi fun Γ ↦ (isFactorMap_iff.mp (hπ Γ)).1)
  have heq : ∀ g x, Φ (g • x) = g • Φ x :=
    fun g x ↦ SubodometerLimit.ext_coord fun Γ ↦ (isFactorMap_iff.mp (hπ Γ)).2.2 g x
  exact ⟨Φ, isFactorMap_iff.mpr ⟨hc, MulAction.surjective_of_isMinimal hc heq, heq⟩,
    fun _ _ ↦ rfl⟩

/-- Every subodometer `(X, G)` is conjugated to `SubodometerLimit G (basepointEigenvalues G x₀)`
for any `x₀ : X`. -/
theorem areConjugated_subodometerLimit_basepointEigenvalues {G X : Type*} [Group G]
    [UniformSpace X] [MulAction G X] (hX : IsSubodometer G X) (x₀ : X) :
    AreConjugated G X (SubodometerLimit G (basepointEigenvalues G x₀)) := by
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX; let S := basepointEigenvalues G x₀
  have hS : IsScale S := (isFilter_iff.mp (isFilter_basepointEigenvalues G x₀)).2
  have _ : ∀ Γ : S, Γ.1.FiniteIndex := fun Γ ↦ (isScale_iff.mp hS).1 Γ.1 Γ.2
  choose π hπ hπx₀ using fun Γ : S ↦ (mem_basepointEigenvalues_iff.mp Γ.2).2
  obtain ⟨Φ, hΦ, hΦc_eq⟩ := exists_factorMap_limit hS x₀ π hπ
    fun Γ Λ h ↦ by rw [hπx₀ Γ, hπx₀ Λ, scaleProj_mk]
  obtain ⟨hΦc, hΦs, hΦeq⟩ := isFactorMap_iff.mp hΦ
  refine areConjugated_iff.mpr ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Φ ⟨fun x y hxy ↦ ?_, hΦs⟩) hΦc, hΦeq⟩
  by_contra hne; obtain ⟨V, hV, hVy⟩ := Filter.mem_comap.mp
    (nhds_eq_comap_uniformity (x := x) ▸ isOpen_ne.mem_nhds hne)
  obtain ⟨R, hR, hRV, _, hReq, hRinv⟩ := (isSubodometer_iff_basis_invariant_eqRel G X).mp hX V hV
  let s : Setoid X := ⟨fun a b ↦ (a, b) ∈ R, hReq⟩
  have _ : DiscreteTopology (Quotient s) := discreteTopology_iff_isOpen_singleton.mpr fun q ↦
    Quotient.inductionOn q fun _ ↦ isOpen_coinduced.mpr <| isOpen_iff_mem_nhds.mpr fun b hb ↦
      Filter.mem_of_superset (mem_nhds_left b hR) fun _ hz ↦
        Quotient.sound (hReq.symm (hReq.trans (hReq.symm (Quotient.eq.mp hb)) hz))
  have _ : Finite (Quotient s) := finite_of_compact_of_discrete
  let _ := MulAction.quotientAction hRinv; have _ := MulAction.isMinimal_quotient hRinv
  let q₀ := Quotient.mk s x₀; let Γ := MulAction.stabilizer G q₀
  have _ := finiteIndex_stabilizer_of_finite (G := G) q₀
  have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  obtain ⟨ι, hι, hιq₀⟩ := (exists_conjugacy_iff_stabilizer_eq q₀
    (QuotientGroup.mk (s := Γ) 1)).mpr (MulAction.stabilizer_quotient Γ).symm
  let ρ : X → G ⧸ Γ := ι ∘ Quotient.mk s; have hρ : IsFactorMap G ρ := isFactorMap_iff.mpr
    ⟨ι.continuous.comp continuous_quotient_mk', ι.surjective.comp Quotient.mk_surjective,
      fun g z ↦ (congrArg ι (MulAction.quotientAction_smul_mk hRinv g z).symm).trans
        ((isConjugacy_iff.mp hι) g (Quotient.mk s z))⟩
  have hΓS : Γ ∈ S := mem_basepointEigenvalues_iff.mpr ⟨‹_›, ρ, hρ, hιq₀⟩
  have h1 := isFactorMap_iff.mp (hπ ⟨Γ, hΓS⟩); have h2 := isFactorMap_iff.mp hρ
  have hcoord := (hΦc_eq x ⟨Γ, hΓS⟩).symm.trans (by rw [hxy, hΦc_eq])
  rw [factorMap_eq_of_eq_at h1.1 h1.2.2 h2.1 h2.2.2 ((hπx₀ ⟨Γ, hΓS⟩).trans hιq₀.symm)] at hcoord
  exact hVy (hRV (Quotient.exact (ι.injective hcoord))) rfl

private lemma top_mem_basepointEigenvalues {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (x : X) : (⊤ : Subgroup G) ∈ basepointEigenvalues G x :=
  mem_basepointEigenvalues_iff.mpr ⟨inferInstance, fun _ ↦ QuotientGroup.mk 1,
    isFactorMap_iff.mpr ⟨continuous_const, fun q ↦ Quotient.inductionOn q fun _ ↦
      ⟨x, QuotientGroup.eq.mpr trivial⟩, fun _ _ ↦ (QuotientGroup.eq.mpr trivial).symm⟩, rfl⟩

/-- **Factor Classification (`pro:EIGfactorsAndConjugacyInvariant` (i))**: for a minimal compact
action `(X, G)` and subodometer `(Y, G)`, `Y` is a factor of `X` if and only if
`eigenvalues G Y ⊆ eigenvalues G X`. -/
theorem isFactorOf_iff_eigenvalues_subset {G X Y : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [MulAction G X] [MulAction.IsMinimal G X] [UniformSpace Y]
    [MulAction G Y] (hY : IsSubodometer G Y) :
    IsFactorOf G X Y ↔ eigenvalues G Y ⊆ eigenvalues G X := by
  constructor; · exact fun hXY Γ hΓ ↦ let ⟨π, hπ⟩ := isFactorOf_iff.mp hXY
      let ⟨hΓfin, hfac⟩ := mem_eigenvalues_iff.mp hΓ; let ⟨ρ, hρ⟩ := isFactorOf_iff.mp hfac
      mem_eigenvalues_iff.mpr ⟨hΓfin, isFactorOf_iff.mpr ⟨ρ ∘ π, factorMap_comp hπ hρ⟩⟩
  · intro hsub; have ⟨_, _, _, ⟨y₀⟩, _, _⟩ := isSubodometer_iff.mp hY; obtain ⟨x₀⟩ := ‹Nonempty X›
    let S := basepointEigenvalues G y₀
    have hS : IsScale S := (isFilter_iff.mp (isFilter_basepointEigenvalues G y₀)).2
    have _ : ∀ Γ : S, Γ.1.FiniteIndex := fun Γ ↦ (isScale_iff.mp hS).1 Γ.1 Γ.2
    let F (Γ : S) : Set (SubodometerLimit G S) :=
      SubodometerLimit.proj Γ ⁻¹' {q | ∃ π : X → G ⧸ Γ.1, IsFactorMap G π ∧ π x₀ = q}
    have hF_ne (Γ : S) : (F Γ).Nonempty :=
      let ⟨_, hfac⟩ :=
        mem_eigenvalues_iff.mp (hsub (basepointEigenvalues_subset_eigenvalues y₀ Γ.2))
      let ⟨π₀, hπ₀⟩ := isFactorOf_iff.mp hfac; let ⟨g, hg⟩ := Quotient.exists_rep (π₀ x₀)
      ⟨g • SubodometerLimit.basePt G S, π₀, hπ₀, by
        rw [← hg, SubodometerLimit.proj_apply, SubodometerLimit.coord_smul,
          SubodometerLimit.coord_basePt]; exact congrArg QuotientGroup.mk (mul_one g).symm⟩
    have hmono {Γ Δ : S} (h : Δ.1 ≤ Γ.1) : F Δ ⊆ F Γ := fun z ⟨π, hπ, hπx⟩ ↦
      ⟨scaleProj h ∘ π, factorMap_comp hπ (isFactorMap_scaleProj h), by
        dsimp; rw [hπx, SubodometerLimit.proj_apply, SubodometerLimit.proj_apply, z.compat h]⟩
    have _ : Nonempty S := ⟨⟨⊤, top_mem_basepointEigenvalues y₀⟩⟩
    obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
      (fun Γ₁ Γ₂ ↦ let ⟨Δ, hΔS, hΔle⟩ := (isScale_iff.mp hS).2 Γ₁.1 Γ₁.2 Γ₂.1 Γ₂.2
        ⟨⟨Δ, hΔS⟩, hmono (hΔle.trans inf_le_left), hmono (hΔle.trans inf_le_right)⟩) hF_ne
      (fun Γ ↦ ((isClosed_discrete _).preimage (SubodometerLimit.continuous_proj Γ)).isCompact)
      fun Γ ↦ (isClosed_discrete _).preimage (SubodometerLimit.continuous_proj Γ)
    choose π hπ hπx using fun Γ : S ↦ Set.mem_iInter.mp hq Γ
    obtain ⟨Φ, hΦ, _⟩ := exists_factorMap_limit hS x₀ π hπ fun Γ Λ h ↦ by
      rw [hπx Γ, hπx Λ, SubodometerLimit.proj_apply, SubodometerLimit.proj_apply, q.compat h]
    exact (isFactorOf_iff.mpr ⟨Φ, hΦ⟩).of_areConjugated
      (areConjugated_subodometerLimit_basepointEigenvalues hY y₀).symm

private lemma isFactorOf_iff_eigenvalues_subset_subodometer {G X Y : Type*} [Group G]
    [UniformSpace X] [UniformSpace Y] [MulAction G X] [MulAction G Y]
    (hX : IsSubodometer G X) (hY : IsSubodometer G Y) :
    IsFactorOf G X Y ↔ eigenvalues G Y ⊆ eigenvalues G X :=
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX; isFactorOf_iff_eigenvalues_subset hY

/-- **Conjugacy Classification (`pro:EIGfactorsAndConjugacyInvariant` (ii))**: two subodometers
`(X, G)` and `(Y, G)` are conjugated if and only if `eigenvalues G X = eigenvalues G Y`. -/
theorem areConjugated_iff_eigenvalues_eq {G X Y : Type*} [Group G] [UniformSpace X]
    [UniformSpace Y] [MulAction G X] [MulAction G Y] (hX : IsSubodometer G X)
    (hY : IsSubodometer G Y) : AreConjugated G X Y ↔ eigenvalues G X = eigenvalues G Y := by
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  have _ : T2Space Y := (isSubodometer_iff.mp hY).2.1
  refine ⟨fun hXY ↦ Subset.antisymm
    ((isFactorOf_iff_eigenvalues_subset_subodometer hY hX).mp hXY.symm.isFactorOf)
    ((isFactorOf_iff_eigenvalues_subset_subodometer hX hY).mp hXY.isFactorOf), fun heq ↦ ?_⟩
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp
    ((isFactorOf_iff_eigenvalues_subset_subodometer hX hY).mpr heq.symm.subset)
  obtain ⟨ρ, hρ⟩ := isFactorOf_iff.mp
    ((isFactorOf_iff_eigenvalues_subset_subodometer hY hX).mpr heq.subset)
  obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ; obtain ⟨hρc, _, hρeq⟩ := isFactorMap_iff.mp hρ
  have hbij := MulAction.bijective_of_equivariant_of_isMinimal_isUniformEquicontinuous
    (hρc.comp hπc) fun g x ↦ by rw [Function.comp_apply, Function.comp_apply, hπeq, hρeq]
  exact areConjugated_iff.mpr ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective π ⟨Function.Injective.of_comp hbij.1, hπs⟩) hπc, hπeq⟩

/-! ### Section 5: Generating Scales and Odometer Characterization -/

/-- For a nonempty scale `S ⊆ subfin G`, `eigenvalues G (SubodometerLimit G S) = eigenhull S`. -/
theorem eigenvalues_subodometerLimit_eq_eigenhull {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hS : IsScale S) (hSne : S.Nonempty) :
    eigenvalues G (SubodometerLimit G S) = eigenhull S := by
  have _ : ∀ Γ : S, Γ.1.FiniteIndex := fun Γ ↦ (isScale_iff.mp hS).1 Γ.1 Γ.2
  refine Subset.antisymm ?_ (eigenhull_minimal (fun Γ hΓ ↦ mem_eigenvalues_iff.mpr
      ⟨(isScale_iff.mp hS).1 Γ hΓ, isFactorOf_iff.mpr
        ⟨SubodometerLimit.proj ⟨Γ, hΓ⟩, SubodometerLimit.isFactorMap_proj _⟩⟩)
    (isConjugationInvariant_eigenvalues G _) (isUpwardClosed_eigenvalues G _))
  intro Λ hΛ; obtain ⟨hΛfin, hfac⟩ := mem_eigenvalues_iff.mp hΛ
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hfac; obtain ⟨hπc, _, hπeq⟩ := isFactorMap_iff.mp hπ
  let x₀ := SubodometerLimit.basePt G S
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp ((isOpen_discrete _).preimage hπc :
    @IsOpen _ (TopologicalSpace.induced _ _) (π ⁻¹' {π x₀}))
  obtain ⟨t, W, hW, hWV⟩ := isOpen_pi_iff.mp hVo _ ((Set.ext_iff.mp hVeq x₀).mpr rfl)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : S, ∀ Γ ∈ t, Δ.1 ≤ Γ.1 := by classical
    exact t.induction_on ⟨⟨_, hSne.some_mem⟩, fun _ h ↦ by simp at h⟩ fun a s _ ⟨Λ₁, hΛ₁⟩ ↦
      let ⟨Λ, hΛS, hΛ⟩ := (isScale_iff.mp hS).2 a.1 a.2 Λ₁.1 Λ₁.2
      ⟨⟨Λ, hΛS⟩, fun Γ hΓ ↦ (Finset.mem_insert.mp hΓ).elim
        (fun h ↦ h ▸ hΛ.trans inf_le_left) fun h ↦ (hΛ.trans inf_le_right).trans (hΛ₁ Γ h)⟩
  obtain ⟨g, hg⟩ := Quotient.exists_rep (π x₀)
  refine mem_eigenhull_iff.mpr ⟨hΛfin, Δ.1, Δ.2, g⁻¹, fun d hd ↦ ?_⟩; let δ := g * d * g⁻¹
  have hδΔ : δ ∈ Δ.1 := by simpa [δ, mem_conjSubgroup_iff, mul_assoc] using hd
  have hπ_δ : δ • π x₀ = π x₀ := by
    rw [← hπeq δ x₀, ← Set.mem_singleton_iff, ← Set.mem_preimage, ← hVeq]
    refine hWV fun Γ hΓt ↦ ?_
    have hcoord : (δ • x₀).coord Γ = x₀.coord Γ := by
      rw [SubodometerLimit.coord_smul, SubodometerLimit.coord_basePt]
      exact QuotientGroup.eq.mpr (by simpa using Γ.1.inv_mem (hΔ Γ hΓt hδΔ))
    simpa [hcoord] using (hW Γ hΓt).2
  rw [← hg] at hπ_δ
  exact (by dsimp [δ]; group : d = ((δ * g)⁻¹ * g)⁻¹) ▸ Λ.inv_mem (QuotientGroup.eq.mp hπ_δ)

/-- A subodometer `(X, G)` is generated by a nonempty scale `S` if and only if
`eigenvalues G X = eigenhull S`. -/
theorem isGeneratedByScale_iff_eigenvalues_eq_eigenhull {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] (hX : IsSubodometer G X) {S : Set (Subgroup G)} (hS : IsScale S)
    (hSne : S.Nonempty) :
    AreConjugated G X (SubodometerLimit G S) ↔ eigenvalues G X = eigenhull S := by
  rw [areConjugated_iff_eigenvalues_eq hX (SubodometerLimit.isSubodometer hS),
    eigenvalues_subodometerLimit_eq_eigenhull hS hSne]

/-- `eigenvalues G X` is a scale if and only if it is intersection closed. -/
theorem isScale_eigenvalues_iff_isIntersectionClosed (G X : Type*) [Group G] [TopologicalSpace X]
    [SMul G X] : IsScale (eigenvalues G X) ↔ IsIntersectionClosed (eigenvalues G X) :=
  ⟨fun hS ↦ IsFilter.isIntersectionClosed (isFilter_iff.mpr ⟨isUpwardClosed_eigenvalues G X, hS⟩),
   fun hIC ↦ isScale_iff.mpr ⟨fun _ h ↦ (mem_eigenvalues_iff.mp h).1,
     fun Γ hΓ Λ hΛ ↦ ⟨Γ ⊓ Λ, (isIntersectionClosed_iff.mp hIC) Γ hΓ Λ hΛ, le_rfl⟩⟩⟩

/-- `eigenvalues G X` is a scale if and only if it is a filter. -/
theorem isScale_eigenvalues_iff_isFilter (G X : Type*) [Group G] [TopologicalSpace X] [SMul G X] :
    IsScale (eigenvalues G X) ↔ IsFilter (eigenvalues G X) :=
  ⟨fun h ↦ isFilter_iff.mpr ⟨isUpwardClosed_eigenvalues G X, h⟩, fun h ↦ (isFilter_iff.mp h).2⟩

private lemma isGroupRotation_of_areConjugated {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [SMul G Y] (hXY : AreConjugated G X Y)
    (hY : IsGroupRotation G Y) : IsGroupRotation G X := by
  obtain ⟨φ, hφ⟩ := areConjugated_iff.mp hXY
  obtain ⟨grpY, topY, ψ, hact⟩ := isGroupRotation_iff.mp hY; let _ := grpY; let _ := topY
  let _ : Group X := φ.toEquiv.group
  let topX : IsTopologicalGroup X :=
    { continuous_mul := by
        simp only [Equiv.mul_def]; exact φ.symm.continuous.comp
          ((φ.continuous.comp continuous_fst).mul (φ.continuous.comp continuous_snd))
      continuous_inv := by
        simp only [Equiv.inv_def]; exact φ.symm.continuous.comp φ.continuous.inv }
  refine isGroupRotation_iff.mpr ⟨‹_›, topX,
    { toFun := fun g ↦ φ.symm (ψ g), map_one' := by simp [Equiv.one_def, ψ.map_one]
      map_mul' := fun g h ↦ by simp [Equiv.mul_def, ψ.map_mul] },
    fun g x ↦ φ.injective (by
      change φ (g • x) = φ (φ.symm (φ (φ.symm (ψ g)) * φ x))
      rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply, hact])⟩

/-- **Odometer Eigenvalue Characterization (`pro:odometerCharacterizationEIG`)**:
four-way equivalence for a subodometer `(X, G)`. -/
theorem isOdometer_tfae {G X : Type*} [Group G] [UniformSpace X] [MulAction G X]
    (hX : IsSubodometer G X) : List.TFAE
      [ IsOdometer G X, ∃ S : Set (Subgroup G), IsScale S ∧ (∀ Γ ∈ S, Γ.Normal) ∧
          AreConjugated G X (SubodometerLimit G S),
        IsScale (eigenvalues G X), IsCoreStable (eigenvalues G X) ] := by
  have ⟨_, _, _, ⟨x₀⟩, _, _⟩ := isSubodometer_iff.mp hX
  tfae_have 1 → 3 := fun hodo ↦ by
    obtain ⟨grp, topgrp, φ, hact⟩ := isGroupRotation_iff.mp (isOdometer_iff.mp hodo).2
    let _ := grp; let _ := topgrp; have hreg := MulAction.IsAutoRegular.of_groupRotation φ hact
    suffices eigenvalues G X = basepointEigenvalues G x₀ from
      this ▸ (isFilter_iff.mp (isFilter_basepointEigenvalues G x₀)).2
    refine Subset.antisymm (fun Γ hΓ ↦ ?_) (basepointEigenvalues_subset_eigenvalues x₀)
    obtain ⟨hΓfin, hfac⟩ := mem_eigenvalues_iff.mp hΓ; obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hfac
    obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ; obtain ⟨y, hy⟩ := hπs (QuotientGroup.mk 1)
    obtain ⟨ι, hιeq, hιx₀⟩ := hreg.exists_equivariant_homeomorph x₀ y
    exact mem_basepointEigenvalues_iff.mpr ⟨hΓfin, π ∘ ι, isFactorMap_iff.mpr
      ⟨hπc.comp ι.continuous, hπs.comp ι.surjective, fun g z ↦ by simp [hιeq, hπeq]⟩,
      by dsimp; rw [hιx₀, hy]⟩
  tfae_have 3 → 4 := fun hscale ↦ isCoreStable_iff.mpr fun Γ hΓ ↦ by
    have _ : Γ.FiniteIndex := (mem_eigenvalues_iff.mp hΓ).1
    have _ : Fintype (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
    have hIC := isIntersectionClosed_iff.mp
      ((isScale_eigenvalues_iff_isIntersectionClosed G X).mp hscale)
    have hconj := isConjugationInvariant_iff.mp (isConjugationInvariant_eigenvalues G X)
    let f (q : G ⧸ Γ) := conjSubgroup Γ q.out
    have hmem (s : Finset (G ⧸ Γ)) (hs : s.Nonempty) : s.inf f ∈ eigenvalues G X :=
      hs.cons_induction (fun a ↦ by simpa [f] using hconj Γ hΓ a.out)
        fun a _ _ _ ih ↦ by rw [Finset.inf_cons]; exact hIC _ (hconj Γ hΓ a.out) _ ih
    suffices Γ.normalCore = Finset.univ.inf f from this ▸ hmem Finset.univ Finset.univ_nonempty
    rw [normalCore_eq_iInf_conjSubgroup]
    refine le_antisymm (Finset.le_inf fun _ _ ↦ iInf_le _ _) (le_iInf fun g ↦ ?_)
    let q : G ⧸ Γ := QuotientGroup.mk g
    have hγ : q.out⁻¹ * g ∈ Γ := QuotientGroup.eq.mp (Quotient.out_eq q)
    have heq : conjSubgroup Γ (q.out⁻¹ * g) = Γ := Subgroup.ext fun x ↦ by
      rw [mem_conjSubgroup_iff, Γ.mul_mem_cancel_right hγ, Γ.mul_mem_cancel_left (Γ.inv_mem hγ)]
    exact (by rw [show g = q.out * (q.out⁻¹ * g) by group, ← conjSubgroup_conjSubgroup, heq] :
      conjSubgroup Γ g = f q) ▸ Finset.inf_le (Finset.mem_univ q)
  tfae_have 4 → 2 := fun hcore ↦ by
    rw [isCoreStable_iff] at hcore; let S : Set (Subgroup G) := {Γ ∈ eigenvalues G X | Γ.Normal}
    have hex {Γ : Subgroup G} (hΓ : Γ ∈ S) : ∃ Λ ∈ basepointEigenvalues G x₀, Λ ≤ Γ :=
      let ⟨_, Λ, hΛ, g, hle⟩ :=
        mem_eigenhull_iff.mp (eigenhull_basepointEigenvalues_eq G x₀ ▸ hΓ.1)
      ⟨Λ, hΛ, by
        simpa [(normal_iff_forall_conjSubgroup _).mp hΓ.2 g⁻¹] using conjSubgroup_mono hle g⁻¹⟩
    have hIC :=
      isIntersectionClosed_iff.mp (isFilter_basepointEigenvalues G x₀).isIntersectionClosed
    have hS : IsScale S := isScale_iff.mpr ⟨fun _ hΓ ↦ (mem_eigenvalues_iff.mp hΓ.1).1,
      fun _ hΓ₁ _ hΓ₂ ↦ let ⟨Λ₁, hΛ₁, h₁⟩ := hex hΓ₁; let ⟨Λ₂, hΛ₂, h₂⟩ := hex hΓ₂
        ⟨(Λ₁ ⊓ Λ₂).normalCore, ⟨hcore _ (basepointEigenvalues_subset_eigenvalues x₀
          (hIC Λ₁ hΛ₁ Λ₂ hΛ₂)), Subgroup.normalCore_normal _⟩,
          (Subgroup.normalCore_le _).trans (inf_le_inf h₁ h₂)⟩⟩
    exact ⟨S, hS, fun _ h ↦ h.2, (isGeneratedByScale_iff_eigenvalues_eq_eigenhull hX hS
      ⟨⊤, basepointEigenvalues_subset_eigenvalues x₀ (top_mem_basepointEigenvalues x₀),
        inferInstance⟩).mpr <| Subset.antisymm (fun Γ hΓ ↦ mem_eigenhull_iff.mpr
        ⟨(mem_eigenvalues_iff.mp hΓ).1, Γ.normalCore, ⟨hcore Γ hΓ, Subgroup.normalCore_normal Γ⟩,
          1, (conjSubgroup_one _).le.trans (Subgroup.normalCore_le Γ)⟩) (eigenhull_minimal
      (fun _ h ↦ h.1) (isConjugationInvariant_eigenvalues G X) (isUpwardClosed_eigenvalues G X))⟩
  tfae_have 2 → 1 := fun ⟨S, hS, hN, hconj⟩ ↦ isOdometer_iff.mpr
    ⟨hX, isGroupRotation_of_areConjugated hconj
      (isOdometer_iff.mp (SubodometerLimit.isOdometer_of_normal hS hN)).2⟩; tfae_finish

/-! ### Section 6: Universal and Enveloping Odometers -/

/-- The eigenvalues of `UniversalOdometer G` are precisely `subfin G`. -/
theorem eigenvalues_universalOdometer (G : Type*) [Group G] :
    eigenvalues G (UniversalOdometer G) = subfin G := by
  rw [eigenvalues_subodometerLimit_eq_eigenhull (normalSubfin_isScale G)
    ⟨⊤, mem_normalSubfin_iff.mpr ⟨inferInstance, inferInstance⟩⟩]
  exact Subset.antisymm (fun _ h ↦ mem_subfin_iff.mpr (mem_eigenhull_iff.mp h).1) fun Γ hΓ ↦
    let _ : Γ.FiniteIndex := mem_subfin_iff.mp hΓ
    mem_eigenhull_iff.mpr ⟨‹_›, Γ.normalCore, mem_normalSubfin_iff.mpr
      ⟨Subgroup.finiteIndex_normalCore Γ, Subgroup.normalCore_normal Γ⟩,
      1, (conjSubgroup_one _).le.trans (Subgroup.normalCore_le Γ)⟩

/-- Every subodometer `(Y, G)` is a factor of `UniversalOdometer G`. -/
theorem isFactorOf_universalOdometer {G Y : Type*} [Group G] [UniformSpace Y] [MulAction G Y]
    (hY : IsSubodometer G Y) : IsFactorOf G (UniversalOdometer G) Y :=
  (isFactorOf_iff_eigenvalues_subset_subodometer
    (isOdometer_iff.mp (UniversalOdometer.isOdometer G)).1 hY).mpr <|
    (eigenvalues_universalOdometer G).symm ▸
      fun _ hΓ ↦ mem_subfin_iff.mpr (mem_eigenvalues_iff.mp hΓ).1

/-- Universal extension property of the enveloping odometer: every odometer `(Z, G)` extending a
subodometer `(X, G)` is an extension of `EnvelopingOdometer G X`. -/
theorem EnvelopingOdometer.universal_extension {G X Z : Type*} [Group G] [UniformSpace X]
    [UniformSpace Z] [MulAction G X] [MulAction G Z] [MulAction.IsUniformEquicontinuous G X]
    (hX : IsSubodometer G X) (hZ : IsOdometer G Z) (hZX : IsFactorOf G Z X) :
    IsFactorOf G Z (EnvelopingOdometer G X) := by
  obtain ⟨hZsub, hZrot⟩ := isOdometer_iff.mp hZ
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  have ⟨_, _, _, ⟨z₀⟩, _, _⟩ := isSubodometer_iff.mp hZsub
  obtain ⟨grpZ, topZ, φ, hact⟩ := isGroupRotation_iff.mp hZrot; let _ := grpZ; let _ := topZ
  have _ := MulAction.IsAutoRegular.of_groupRotation φ hact
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hZX; obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ
  let eZ₀ := EnvelopingOdometer.toEllisHomeomorph (G := G) (X := Z)
  let eX₀ := EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)
  let eZ := eZ₀.trans (MulAction.EllisSemigroup.evalHomeomorphOfIsAutoRegular G z₀)
  let fH := MulAction.EllisSemigroup.factorHom hπc hπs hπeq
  let toE (p : EnvelopingOdometer G Z) : EnvelopingOdometer G X := eX₀.symm (fH (eZ₀ p))
  have heZ (g : G) (z : Z) : eZ.symm (g • z) = g • eZ.symm z := eZ.injective <| by
    have hs (p) : eZ (g • p) = g • eZ p := by simp [eZ, eZ₀,
      MulAction.EllisSemigroup.evalHomeomorphOfIsAutoRegular_apply,
      MulAction.EllisSemigroup.mul_apply, MulAction.EllisSemigroup.toEllisSemigroup_apply]
    rw [eZ.apply_symm_apply, hs, eZ.apply_symm_apply]
  exact isFactorOf_iff.mpr ⟨toE ∘ eZ.symm, isFactorMap_iff.mpr
    ⟨(eX₀.symm.continuous.comp ((MulAction.EllisSemigroup.continuous_factorHom hπc hπs hπeq).comp
        eZ₀.continuous)).comp eZ.symm.continuous,
      (eX₀.symm.surjective.comp ((MulAction.EllisSemigroup.surjective_factorHom hπc hπs hπeq).comp
        eZ₀.surjective)).comp eZ.symm.surjective, fun g z ↦ EnvelopingOdometer.ext <| by
        change (toE (eZ.symm (g • z))).toEllis = (g • toE (eZ.symm z)).toEllis
        rw [heZ]; simp only [toE, eX₀, eZ₀, EnvelopingOdometer.toEllisHomeomorph_symm_apply,
          EnvelopingOdometer.toEllisHomeomorph_apply, EnvelopingOdometer.toEllis_smul]
        rw [fH.map_mul, MulAction.EllisSemigroup.factorHom_toEllisSemigroup]⟩⟩

/-- Any odometer `(Z, G)` extending a subodometer `(X, G)` with the universal extension property
is conjugated to `EnvelopingOdometer G X`. -/
theorem EnvelopingOdometer.unique_up_to_conjugacy {G : Type*} {X : Type u_v} {Z : Type*} [Group G]
    [UniformSpace X] [UniformSpace Z] [MulAction G X] [MulAction G Z]
    [MulAction.IsUniformEquicontinuous G X] (hX : IsSubodometer G X) (hZ : IsOdometer G Z)
    (hZX : IsFactorOf G Z X) (hUniv : ∀ (W : Type u_v) [UniformSpace W] [MulAction G W],
      IsOdometer G W → IsFactorOf G W X → IsFactorOf G W Z) :
    AreConjugated G Z (EnvelopingOdometer G X) := by
  have ⟨_, _, _, ⟨x₀⟩, _, _⟩ := isSubodometer_iff.mp hX
  have hEodo : IsOdometer G (EnvelopingOdometer G X) := EnvelopingOdometer.isOdometer
  have hEsub := (isOdometer_iff.mp hEodo).1; have hZsub := (isOdometer_iff.mp hZ).1
  exact (areConjugated_iff_eigenvalues_eq hZsub hEsub).mpr (Subset.antisymm
    ((isFactorOf_iff_eigenvalues_subset_subodometer hEsub hZsub).mp <| hUniv _ hEodo
      (isFactorOf_iff.mpr ⟨EnvelopingOdometer.eval x₀, EnvelopingOdometer.isFactorMap_eval x₀⟩))
    ((isFactorOf_iff_eigenvalues_subset_subodometer hZsub hEsub).mp <|
      EnvelopingOdometer.universal_extension hX hZ hZX))

end

end Papers.arxiv_2602_11034
