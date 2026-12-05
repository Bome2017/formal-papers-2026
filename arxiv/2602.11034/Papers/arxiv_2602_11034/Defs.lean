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

public import PaperLib.Dynamics.Minimal.Equicontinuous.FactorQuotient
public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import PaperLib.MeasureTheory.Measure.RadonProbability
public import PaperLib.Topology.Hyperspace.CompactUniformity
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.UniformSpace.Closeds
public import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Shared Definitions and Basic API for `arXiv:2602.11034`

Core definitions, scoped instances, and evaluation/membership APIs following Section 2 (and the
regularity/settledness notions of Sections 3–4) of María Isabel Cortez and Till Hauser, *"Induced
dynamics and quasifactors for minimal equicontinuous actions on Stone spaces"* (`arXiv:2602.11034`).

## Main declarations

- `ballEntourage`, `ballEntourageSet`, `hausdorffEntourageSet`: entourage balls and Vietoris
  Hausdorff uniform entourages.
- `subfin`, `normalSubfin`, `conjSubgroup`, `conjInter`, `IsFundamentalDomain`: finite-index
  subgroups, left conjugation `Γ^g = g Γ g⁻¹`, finite conjugate intersections `Γ_I`, and
  fundamental domains.
- Scoped `UniformSpace`, `DiscreteTopology`, `ContinuousConstSMul`, `IsUniformEquicontinuous`, and
  `IsMinimal` instances on coset quotients `G ⧸ Γ`, plus scoped `MulAction G`,
  `ContinuousConstSMul G`, and `IsUniformEquicontinuous G` instances on `NonemptyCompacts X` and
  `RegularProbabilityMeasure X` (together with unfolding and integration lemmas
  `smul_nonemptyCompacts_eq_map`, `smul_regularProbabilityMeasure_eq_map`, and
  `integral_smul_regularProbabilityMeasure`).
- `entourageReturn`, `IsFactorMap`, `IsConjugacy`, `IsFactorOf`, `AreConjugated`,
  `IsGroupRotation`, `IsSubodometer`, `IsOdometer`: equivariant maps, group rotations,
  subodometers, and odometers.
- `eigenvalues`, `basepointEigenvalues`, `IsScale`, `IsIntersectionClosed`, `IsUpwardClosed`,
  `IsFilter`, `IsConjugationInvariant`, `IsCoreStable`, `eigenhull`: eigenset calculus and
  generating scales.
- `IsGTile`, `IsRegularlyRecurrent`, `IsPointwiseRegularlyRecurrent`,
  `IsUniformlyRegularlyRecurrent`, `IsIntrinsicallyRegularlyRecurrent`, `IsSettled`,
  `IsQuasifactor`, `IsMQuasifactor`, `DecomposesIntoSubodometers`, `DecomposesIntoFactors`:
  recurrence, settledness, quasifactor, and decomposition predicates.

## Source correspondence

- `main.tex`: Section 1 (`148-151`), Section 2 (`262-560`), Section 3
  (`573-896`), and Section 4 (`975-1057`).
-/

open Filter MeasureTheory Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity MeasureTheory.RegularProbabilityMeasure

namespace Papers.arxiv_2602_11034

public section

/-! ### Section 1: Entourage Balls and Hyperspace Entourages -/

/-- The `ε`-ball `B_ε(x) = {x' | (x', x) ∈ ε}` around `x` with respect to a relation `ε`. -/
def ballEntourage {X : Type*} (ε : Set (X × X)) (x : X) : Set X :=
  {x' : X | (x', x) ∈ ε}

/-- Definitional unfolding of `ballEntourage`. -/
theorem ballEntourage_def {X : Type*} (ε : Set (X × X)) (x : X) :
    ballEntourage ε x = {x' : X | (x', x) ∈ ε} := by rfl

/-- Membership characterization for `ballEntourage`. -/
@[simp]
theorem mem_ballEntourage_iff {X : Type*} {ε : Set (X × X)} {x x' : X} :
    x' ∈ ballEntourage ε x ↔ (x', x) ∈ ε :=
  Iff.rfl

/-- The `ε`-neighborhood `B_ε(A) = ⋃ x ∈ A, B_ε(x)` of a subset `A ⊆ X`. -/
def ballEntourageSet {X : Type*} (ε : Set (X × X)) (A : Set X) : Set X :=
  ⋃ x ∈ A, ballEntourage ε x

/-- Definitional unfolding of `ballEntourageSet`. -/
theorem ballEntourageSet_def {X : Type*} (ε : Set (X × X)) (A : Set X) :
    ballEntourageSet ε A = ⋃ x ∈ A, ballEntourage ε x := by rfl

/-- Membership characterization for `ballEntourageSet`. -/
@[simp]
theorem mem_ballEntourageSet_iff {X : Type*} {ε : Set (X × X)} {A : Set X} {y : X} :
    y ∈ ballEntourageSet ε A ↔ ∃ x ∈ A, (y, x) ∈ ε := by
  simp [ballEntourageSet]

/-- Hausdorff entourage `η_ε` on `NonemptyCompacts X` associated to `ε ⊆ X × X`: pairs `(A, A')`
with `A ⊆ B_ε(A')` and `A' ⊆ B_ε(A)`. -/
def hausdorffEntourageSet {X : Type*} [TopologicalSpace X] (ε : Set (X × X)) :
    Set (NonemptyCompacts X × NonemptyCompacts X) :=
  {p | (p.1 : Set X) ⊆ ballEntourageSet ε (p.2 : Set X) ∧
    (p.2 : Set X) ⊆ ballEntourageSet ε (p.1 : Set X)}

/-- Membership characterization for `hausdorffEntourageSet`. -/
@[simp]
theorem mem_hausdorffEntourageSet_iff {X : Type*} [TopologicalSpace X] {ε : Set (X × X)}
    {A B : NonemptyCompacts X} :
    (A, B) ∈ hausdorffEntourageSet ε ↔
      (A : Set X) ⊆ ballEntourageSet ε (B : Set X) ∧
        (B : Set X) ⊆ ballEntourageSet ε (A : Set X) :=
  Iff.rfl

/-- For any symmetric entourage `ε ∈ 𝓤 X`, `hausdorffEntourageSet ε` belongs to
`𝓤 (NonemptyCompacts X)`. -/
theorem hausdorffEntourageSet_mem_uniformity {X : Type*} [UniformSpace X] {ε : Set (X × X)}
    (hε : ε ∈ 𝓤 X) (hsym : ε = Prod.swap ⁻¹' ε) :
    hausdorffEntourageSet ε ∈ 𝓤 (NonemptyCompacts X) := by
  refine NonemptyCompacts.mem_uniformity_iff_hausdorff.mpr ⟨ε, hε, fun K L hKL hLK ↦ ?_⟩
  refine mem_hausdorffEntourageSet_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := hKL a ha
    exact mem_ballEntourageSet_iff.mpr ⟨b, hb, hab⟩
  · obtain ⟨a, ha, hab⟩ := hLK b hb
    refine mem_ballEntourageSet_iff.mpr ⟨a, ha, ?_⟩
    rw [hsym]
    exact hab

/-- Every entourage `η ∈ 𝓤 (NonemptyCompacts X)` contains `hausdorffEntourageSet ε` for some
symmetric entourage `ε ∈ 𝓤 X`. -/
theorem exists_symm_hausdorffEntourageSet_subset {X : Type*} [UniformSpace X]
    {η : Set (NonemptyCompacts X × NonemptyCompacts X)} (hη : η ∈ 𝓤 (NonemptyCompacts X)) :
    ∃ ε ∈ 𝓤 X, ε = Prod.swap ⁻¹' ε ∧ hausdorffEntourageSet ε ⊆ η := by
  obtain ⟨U, hU, hUη⟩ := NonemptyCompacts.mem_uniformity_iff_hausdorff.mp hη
  refine ⟨U ∩ Prod.swap ⁻¹' U, symmetrize_mem_uniformity hU, ?_, ?_⟩
  · ext ⟨x, y⟩; simp [and_comm]
  · intro ⟨K, L⟩ hKL
    rw [mem_hausdorffEntourageSet_iff] at hKL
    refine hUη K L (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · obtain ⟨b, hb, hab⟩ := mem_ballEntourageSet_iff.mp (hKL.1 ha)
      exact ⟨b, hb, hab.1⟩
    · obtain ⟨a, ha, hba⟩ := mem_ballEntourageSet_iff.mp (hKL.2 hb)
      exact ⟨a, ha, hba.2⟩

/-! ### Section 2: Finite-Index Subgroups, Conjugation, and Fundamental Domains -/

/-- The family `Sub_fin(G)` of all finite-index subgroups of `G`. -/
def subfin (G : Type*) [Group G] : Set (Subgroup G) :=
  {Γ : Subgroup G | Γ.FiniteIndex}

/-- Definitional unfolding of `subfin`. -/
theorem subfin_def (G : Type*) [Group G] :
    subfin G = {Γ : Subgroup G | Γ.FiniteIndex} := by rfl

/-- Membership characterization for `subfin`. -/
@[simp]
theorem mem_subfin_iff {G : Type*} [Group G] {Γ : Subgroup G} :
    Γ ∈ subfin G ↔ Γ.FiniteIndex :=
  Iff.rfl

/-- The family of all normal finite-index subgroups of `G`. -/
def normalSubfin (G : Type*) [Group G] : Set (Subgroup G) :=
  {Γ : Subgroup G | Γ.FiniteIndex ∧ Γ.Normal}

/-- Membership characterization for `normalSubfin`. -/
@[simp]
theorem mem_normalSubfin_iff {G : Type*} [Group G] {Γ : Subgroup G} :
    Γ ∈ normalSubfin G ↔ Γ.FiniteIndex ∧ Γ.Normal :=
  Iff.rfl

/-- Left conjugate `Γ^g = g Γ g⁻¹` of a subgroup `Γ ≤ G` by `g : G`. -/
def conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) (g : G) : Subgroup G where
  carrier := {x : G | g⁻¹ * x * g ∈ Γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have h : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    rw [Set.mem_ofPred_eq, h]
    exact Γ.mul_mem ha hb
  inv_mem' {a} ha := by
    have h : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
    rw [Set.mem_ofPred_eq, h]
    exact Γ.inv_mem ha

/-- Membership characterization for `conjSubgroup Γ g` (`x ∈ g Γ g⁻¹ ↔ g⁻¹ x g ∈ Γ`). -/
@[simp]
theorem mem_conjSubgroup_iff {G : Type*} [Group G] {Γ : Subgroup G} {g x : G} :
    x ∈ conjSubgroup Γ g ↔ g⁻¹ * x * g ∈ Γ :=
  Iff.rfl

/-- Conjugation by `1 : G` fixes every subgroup. -/
@[simp]
theorem conjSubgroup_one {G : Type*} [Group G] (Γ : Subgroup G) :
    conjSubgroup Γ 1 = Γ := by
  ext x; simp

/-- Left-action composition law `(Γ^g)^h = Γ^(h * g)` for `conjSubgroup`. -/
@[simp]
theorem conjSubgroup_conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) (g h : G) :
    conjSubgroup (conjSubgroup Γ g) h = conjSubgroup Γ (h * g) := by
  ext x; simp [mul_assoc]

/-- Monotonicity of `conjSubgroup` in the subgroup argument. -/
theorem conjSubgroup_mono {G : Type*} [Group G] {Γ Λ : Subgroup G} (hΓΛ : Γ ≤ Λ) (g : G) :
    conjSubgroup Γ g ≤ conjSubgroup Λ g := fun _ hx ↦ hΓΛ hx

private def conjSubgroupQuotEquiv {G : Type*} [Group G] (Γ : Subgroup G) (g : G) :
    G ⧸ conjSubgroup Γ g ≃ G ⧸ Γ where
  toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (s := Γ) (x * g)) fun x y hxy ↦ by
    apply QuotientGroup.eq.mpr
    have h : (x * g)⁻¹ * (y * g) = g⁻¹ * (x⁻¹ * y) * g := by group
    rw [h]
    exact QuotientGroup.eq.mp (Quotient.sound hxy)
  invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (s := conjSubgroup Γ g) (x * g⁻¹))
    fun x y hxy ↦ by
      apply QuotientGroup.eq.mpr
      have h : g⁻¹ * ((x * g⁻¹)⁻¹ * (y * g⁻¹)) * g = x⁻¹ * y := by group
      change g⁻¹ * ((x * g⁻¹)⁻¹ * (y * g⁻¹)) * g ∈ Γ
      rw [h]
      exact QuotientGroup.eq.mp (Quotient.sound hxy)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change QuotientGroup.mk (s := conjSubgroup Γ g) (x * g * g⁻¹) = QuotientGroup.mk x
      simp
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change QuotientGroup.mk (s := Γ) (x * g⁻¹ * g) = QuotientGroup.mk x
      simp

/-- Conjugating a finite-index subgroup by `g` preserves finite index. -/
theorem finiteIndex_conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) [Γ.FiniteIndex] (g : G) :
    (conjSubgroup Γ g).FiniteIndex := by
  have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  have _ : Finite (G ⧸ conjSubgroup Γ g) :=
    (Equiv.finite_iff (conjSubgroupQuotEquiv Γ g)).mpr inferInstance
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Index invariance `[G : Γ^g] = [G : Γ]` under conjugation. -/
@[simp]
theorem index_conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) (g : G) :
    (conjSubgroup Γ g).index = Γ.index :=
  Nat.card_congr (conjSubgroupQuotEquiv Γ g)

/-- Normality of `Γ` is equivalent to `conjSubgroup Γ g = Γ` for all `g : G`. -/
theorem normal_iff_forall_conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) :
    Γ.Normal ↔ ∀ g : G, conjSubgroup Γ g = Γ := by
  constructor
  · intro hN g
    ext x
    constructor
    · intro hx
      have h1 : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      rw [h1]
      exact hN.conj_mem _ hx g
    · intro hx
      exact hN.conj_mem' x hx g
  · intro h
    refine ⟨fun n hn g ↦ ?_⟩
    have heq : conjSubgroup Γ g = Γ := h g
    rw [← heq]
    have h2 : g⁻¹ * (g * n * g⁻¹) * g = n := by group
    change g⁻¹ * (g * n * g⁻¹) * g ∈ Γ
    rw [h2]
    exact hn

/-- The normal core `Γ.normalCore` equals `⨅ g : G, conjSubgroup Γ g`. -/
theorem normalCore_eq_iInf_conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) :
    Γ.normalCore = ⨅ g : G, conjSubgroup Γ g := by
  rw [Subgroup.normalCore_eq_ker]
  ext x
  simp only [MonoidHom.mem_ker, MulAction.toPermHom_apply, Equiv.Perm.ext_iff,
    Equiv.Perm.coe_one, id_eq, MulAction.toPerm_apply, Subgroup.mem_iInf,
    mem_conjSubgroup_iff]
  constructor
  · intro hx g
    have hq' : QuotientGroup.mk (s := Γ) (x * g) = QuotientGroup.mk g := by
      simpa using hx (QuotientGroup.mk g)
    have hmem : g⁻¹ * (x * g) ∈ Γ := QuotientGroup.eq.mp hq'.symm
    simpa [mul_assoc] using hmem
  · intro hx q
    induction q using Quotient.inductionOn with
    | h g =>
      change QuotientGroup.mk (s := Γ) (x * g) = QuotientGroup.mk g
      exact (QuotientGroup.eq.mpr (by simpa [mul_assoc] using hx g)).symm

/-- Finite intersection of conjugates `Γ_I = ⋂_{g ∈ I} Γ^g` of a subgroup `Γ` over `I ⊆ G`. -/
def conjInter {G : Type*} [Group G] (Γ : Subgroup G) (I : Set G) : Subgroup G :=
  ⨅ g ∈ I, conjSubgroup Γ g

/-- Membership characterization for `conjInter Γ I`. -/
@[simp]
theorem mem_conjInter_iff {G : Type*} [Group G] {Γ : Subgroup G} {I : Set G} {x : G} :
    x ∈ conjInter Γ I ↔ ∀ g ∈ I, g⁻¹ * x * g ∈ Γ := by
  simp [conjInter]

/-- `conjInter Γ G` coincides with the normal core `Γ.normalCore`. -/
theorem conjInter_univ_eq_normalCore {G : Type*} [Group G] (Γ : Subgroup G) :
    conjInter Γ Set.univ = Γ.normalCore := by
  rw [normalCore_eq_iInf_conjSubgroup]
  ext x; simp

/-- A subset `F ⊆ G` is a fundamental domain for `Γ ≤ G` if every `g ∈ G` decomposes uniquely as
`g = h * γ` with `(h, γ) ∈ F × Γ` (`Subgroup.IsComplement F (Γ : Set G)`). -/
def IsFundamentalDomain {G : Type*} [Group G] (Γ : Subgroup G) (F : Set G) : Prop :=
  Subgroup.IsComplement F (Γ : Set G)

/-- Definitional unfolding of `IsFundamentalDomain`. -/
theorem isFundamentalDomain_def {G : Type*} [Group G] (Γ : Subgroup G) (F : Set G) :
    IsFundamentalDomain Γ F = Subgroup.IsComplement F (Γ : Set G) := by rfl

/-- Characterization of `IsFundamentalDomain` by unique factorization `g = h * γ`. -/
@[simp]
theorem isFundamentalDomain_iff {G : Type*} [Group G] {Γ : Subgroup G} {F : Set G} :
    IsFundamentalDomain Γ F ↔ ∀ g : G, ∃! p : F × Γ, (p.1 : G) * p.2 = g :=
  Subgroup.isComplement_iff_existsUnique

/-- Every subgroup `Γ ≤ G` admits a fundamental domain `F` containing `1 : G`. -/
theorem exists_fundamentalDomain_one_mem {G : Type*} [Group G] (Γ : Subgroup G) :
    ∃ F : Set G, IsFundamentalDomain Γ F ∧ (1 : G) ∈ F :=
  Subgroup.exists_isComplement_left Γ 1

/-- Any fundamental domain of a finite-index subgroup `Γ ≤ G` is finite and has `Nat.card` equal
to `[G : Γ]`. -/
theorem finite_and_natCard_of_isFundamentalDomain {G : Type*} [Group G] {Γ : Subgroup G}
    [Γ.FiniteIndex] {F : Set G} (hF : IsFundamentalDomain Γ F) :
    F.Finite ∧ Nat.card F = Γ.index := by
  let e : F ≃ G ⧸ Γ := hF.leftQuotientEquiv.symm
  have _ : Fintype (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  have _ : Finite F := (Equiv.finite_iff e).mpr inferInstance
  exact ⟨Set.toFinite F, Nat.card_congr e⟩

/-! ### Section 3: Scoped Topological/Dynamical Instances on Quotients, Hyperspaces, and Measures -/

section ScopedInstances

/-- Discrete uniformity on left coset quotients `G ⧸ Γ`. -/
scoped instance instUniformSpaceQuot (G : Type*) [Group G] (Γ : Subgroup G) :
    UniformSpace (G ⧸ Γ) := ⊥

/-- Discrete topology on `G ⧸ Γ` matching `instUniformSpaceQuot`. -/
scoped instance instDiscreteTopologyQuot (G : Type*) [Group G] (Γ : Subgroup G) :
    DiscreteTopology (G ⧸ Γ) := ⟨rfl⟩

/-- Continuity of left multiplication translations on discrete `G ⧸ Γ`. -/
scoped instance instContinuousConstSMulQuot (G : Type*) [Group G] (Γ : Subgroup G) :
    ContinuousConstSMul G (G ⧸ Γ) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Uniform equicontinuity of the `G`-action on discrete `G ⧸ Γ`. -/
scoped instance instIsUniformEquicontinuousQuot (G : Type*) [Group G] (Γ : Subgroup G) :
    MulAction.IsUniformEquicontinuous G (G ⧸ Γ) := by
  rw [MulAction.isUniformEquicontinuous_iff_entourage]
  intro V hV
  refine ⟨SetRel.id, ?_, fun x y hxy g ↦ ?_⟩
  · rw [DiscreteUniformity.eq_principal_setRelId (X := G ⧸ Γ)]
    exact Filter.mem_principal_self _
  · rcases hxy with rfl
    exact refl_mem_uniformity hV

/-- Minimality of `(G ⧸ Γ, G)` for any subgroup `Γ ≤ G`. -/
scoped instance instIsMinimalQuot (G : Type*) [Group G] (Γ : Subgroup G) :
    MulAction.IsMinimal G (G ⧸ Γ) :=
  inferInstance

/-- Induced left `G`-action on `NonemptyCompacts X` given by `g • A = {g • x | x ∈ A}`. -/
noncomputable scoped instance instMulActionNonemptyCompacts (G X : Type*) [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    MulAction G (NonemptyCompacts X) where
  smul g A := NonemptyCompacts.map (g • ·) (continuous_const_smul g) A
  one_smul A := by
    ext x
    change x ∈ ((1 : G) • ·) '' (A : Set X) ↔ x ∈ A
    simp
  mul_smul g h A := by
    ext x
    change x ∈ ((g * h : G) • ·) '' (A : Set X) ↔
      x ∈ (g • ·) '' ((h • ·) '' (A : Set X))
    simp only [Set.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨h • a, ⟨a, ha, rfl⟩, (mul_smul g h a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, mul_smul g h a⟩

/-- Unfolding of `(g • A : NonemptyCompacts X)`. -/
theorem smul_nonemptyCompacts_eq_map {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (A : NonemptyCompacts X) :
    g • A = NonemptyCompacts.map (g • ·) (continuous_const_smul g) A := by
  rfl

/-- Set coercion of `g • A` in `NonemptyCompacts X`. -/
@[simp]
theorem coe_smul_nonemptyCompacts {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (A : NonemptyCompacts X) :
    ((g • A : NonemptyCompacts X) : Set X) = g • (A : Set X) := by
  ext x; simp [smul_nonemptyCompacts_eq_map, Set.mem_smul_set]

/-- Continuity of translations on `NonemptyCompacts X`. -/
scoped instance instContinuousConstSMulNonemptyCompacts (G X : Type*) [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    ContinuousConstSMul G (NonemptyCompacts X) where
  continuous_const_smul g := (continuous_const_smul g).nonemptyCompacts_map

/-- Uniform equicontinuity on `NonemptyCompacts X` inherited from `(X, G)`. -/
scoped instance instIsUniformEquicontinuousNonemptyCompacts (G X : Type*) [Group G]
    [UniformSpace X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction.IsUniformEquicontinuous G (NonemptyCompacts X) :=
  ⟨NonemptyCompacts.uniformEquicontinuous_map (fun g ↦ continuous_const_smul g)
    MulAction.IsUniformEquicontinuous.uniformEquicontinuous⟩

/-- Induced left `G`-action on `RegularProbabilityMeasure X` via Borel pushforward
`g • μ = (g • ·)_* μ`. -/
noncomputable scoped instance instMulActionRegularProbabilityMeasure (G X : Type*) [Group G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    MulAction G (RegularProbabilityMeasure X) where
  smul g μ := μ.map (g • ·) (continuous_const_smul g)
  one_smul μ := by
    have hid : ((1 : G) • · : X → X) = id := funext (one_smul G)
    change μ.map ((1 : G) • ·) _ = μ
    have hcongr : μ.map ((1 : G) • ·) (continuous_const_smul (1 : G)) =
        μ.map id continuous_id := by
      ext s hs
      rw [RegularProbabilityMeasure.toMeasure_map, RegularProbabilityMeasure.toMeasure_map, hid]
    rw [hcongr, RegularProbabilityMeasure.map_id]
  mul_smul g h μ := by
    have hcomp : ((g * h : G) • · : X → X) = (g • ·) ∘ (h • ·) :=
      funext (mul_smul g h)
    change μ.map ((g * h : G) • ·) _ = (μ.map (h • ·) _).map (g • ·) _
    have hcongr : μ.map ((g * h : G) • ·) (continuous_const_smul (g * h)) =
        μ.map ((g • ·) ∘ (h • ·))
          ((continuous_const_smul g).comp (continuous_const_smul h)) := by
      ext s hs
      rw [RegularProbabilityMeasure.toMeasure_map, RegularProbabilityMeasure.toMeasure_map, hcomp]
    rw [hcongr, RegularProbabilityMeasure.map_comp]

/-- Unfolding of `(g • μ : RegularProbabilityMeasure X)`. -/
theorem smul_regularProbabilityMeasure_eq_map {G X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (μ : RegularProbabilityMeasure X) :
    g • μ = μ.map (g • ·) (continuous_const_smul g) := by
  rfl

/-- Underlying Borel measure of `g • μ`. -/
@[simp]
theorem toMeasure_smul_regularProbabilityMeasure {G X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (μ : RegularProbabilityMeasure X) :
    (g • μ : RegularProbabilityMeasure X).toMeasure = Measure.map (g • ·) μ.toMeasure := by
  rw [smul_regularProbabilityMeasure_eq_map, RegularProbabilityMeasure.toMeasure_map]

/-- Weak-* evaluation `(g • μ)(f) = ∫ x, f (g • x) dμ` for `f : C(X, ℝ)`. -/
theorem integral_smul_regularProbabilityMeasure {G X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (μ : RegularProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ x, f x ∂(g • μ : RegularProbabilityMeasure X).toMeasure = ∫ x, f (g • x) ∂μ.toMeasure :=
  RegularProbabilityMeasure.integral_map (g • ·) (continuous_const_smul g) μ f

/-- Continuity of translations on `RegularProbabilityMeasure X`. -/
scoped instance instContinuousConstSMulRegularProbabilityMeasure (G X : Type*) [Group G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    ContinuousConstSMul G (RegularProbabilityMeasure X) where
  continuous_const_smul g := RegularProbabilityMeasure.continuous_map _ (continuous_const_smul g)

/-- Uniform equicontinuity on `RegularProbabilityMeasure X` inherited from `(X, G)`. -/
scoped instance instIsUniformEquicontinuousRegularProbabilityMeasure (G X : Type*) [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction.IsUniformEquicontinuous G (RegularProbabilityMeasure X) :=
  ⟨RegularProbabilityMeasure.uniformEquicontinuous_map (fun g ↦ continuous_const_smul g)
    MulAction.IsUniformEquicontinuous.uniformEquicontinuous.equicontinuous⟩

end ScopedInstances

/-! ### Section 4: Actions, Factor Maps, Conjugacies, Rotations, Subodometers, and Odometers -/

/-- The return set `G_ε(x) = {g ∈ G | (g • x, x) ∈ ε}` of `x` into `B_ε(x)`. -/
def entourageReturn (G : Type*) {X : Type*} [SMul G X] (ε : Set (X × X)) (x : X) : Set G :=
  {g : G | (g • x, x) ∈ ε}

/-- Definitional unfolding of `entourageReturn`. -/
theorem entourageReturn_def (G : Type*) {X : Type*} [SMul G X] (ε : Set (X × X)) (x : X) :
    entourageReturn G ε x = {g : G | (g • x, x) ∈ ε} := by rfl

/-- Membership characterization for `entourageReturn`. -/
@[simp]
theorem mem_entourageReturn_iff {G X : Type*} [SMul G X] {ε : Set (X × X)} {x : X} {g : G} :
    g ∈ entourageReturn G ε x ↔ (g • x, x) ∈ ε :=
  Iff.rfl

/-- A continuous surjective `G`-equivariant map `π : X → Y` is a *factor map*. -/
def IsFactorMap (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ ∀ (g : G) (x : X), π (g • x) = g • π x

/-- Characterization of `IsFactorMap`. -/
@[simp]
theorem isFactorMap_iff {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] {π : X → Y} :
    IsFactorMap G π ↔ Continuous π ∧ Function.Surjective π ∧
      ∀ (g : G) (x : X), π (g • x) = g • π x :=
  Iff.rfl

/-- `(Y, G)` is a *factor* of `(X, G)` (written `IsFactorOf G X Y`) if there exists a factor map
`π : X → Y`. -/
def IsFactorOf (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : Prop :=
  ∃ π : X → Y, IsFactorMap G π

/-- Characterization of `IsFactorOf`. -/
@[simp]
theorem isFactorOf_iff {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] :
    IsFactorOf G X Y ↔ ∃ π : X → Y, IsFactorMap G π :=
  Iff.rfl

/-- An equivariant homeomorphism `φ : X ≃ₜ Y` is a *conjugacy*. -/
def IsConjugacy (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (φ : X ≃ₜ Y) : Prop :=
  ∀ (g : G) (x : X), φ (g • x) = g • φ x

/-- Characterization of `IsConjugacy`. -/
@[simp]
theorem isConjugacy_iff {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] {φ : X ≃ₜ Y} :
    IsConjugacy G φ ↔ ∀ (g : G) (x : X), φ (g • x) = g • φ x :=
  Iff.rfl

/-- `(X, G)` and `(Y, G)` are *conjugated* if there exists an equivariant homeomorphism `X ≃ₜ Y`. -/
def AreConjugated (G X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : Prop :=
  ∃ φ : X ≃ₜ Y, IsConjugacy G φ

/-- Characterization of `AreConjugated`. -/
@[simp]
theorem areConjugated_iff {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] :
    AreConjugated G X Y ↔ ∃ φ : X ≃ₜ Y, ∀ (g : G) (x : X), φ (g • x) = g • φ x :=
  Iff.rfl

/-- Reflexivity of `AreConjugated`. -/
theorem AreConjugated.refl {G X : Type*} [TopologicalSpace X] [SMul G X] :
    AreConjugated G X X :=
  ⟨Homeomorph.refl X, fun _ _ ↦ rfl⟩

/-- Symmetry of `AreConjugated`. -/
theorem AreConjugated.symm {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (h : AreConjugated G X Y) : AreConjugated G Y X := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun g y ↦ φ.injective ?_⟩
  rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]

/-- Transitivity of `AreConjugated`. -/
theorem AreConjugated.trans {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [SMul G X] [SMul G Y] [SMul G Z]
    (hXY : AreConjugated G X Y) (hYZ : AreConjugated G Y Z) : AreConjugated G X Z := by
  obtain ⟨φ, hφ⟩ := hXY
  obtain ⟨ψ, hψ⟩ := hYZ
  exact ⟨φ.trans ψ, fun g x ↦ by rw [Homeomorph.trans_apply, hφ, hψ]; rfl⟩

/-- Any conjugacy is a factor map (`IsFactorOf`). -/
theorem AreConjugated.isFactorOf {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (h : AreConjugated G X Y) : IsFactorOf G X Y := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, φ.continuous, φ.surjective, hφ⟩

/-- Transitivity of `IsFactorOf`. -/
theorem IsFactorOf.trans {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [SMul G X] [SMul G Y] [SMul G Z]
    (hXY : IsFactorOf G X Y) (hYZ : IsFactorOf G Y Z) : IsFactorOf G X Z := by
  obtain ⟨π₁, hπ₁c, hπ₁s, hπ₁eq⟩ := hXY
  obtain ⟨π₂, hπ₂c, hπ₂s, hπ₂eq⟩ := hYZ
  exact ⟨π₂ ∘ π₁, hπ₂c.comp hπ₁c, hπ₂s.comp hπ₁s, fun g x ↦ by simp [hπ₁eq, hπ₂eq]⟩

/-- An action `(X, G)` is a *group rotation* if `X` admits a topological group structure and a
group homomorphism `φ : G →* X` such that `g • x = φ g * x` for all `g, x`. -/
def IsGroupRotation (G X : Type*) [Group G] [TopologicalSpace X] [SMul G X] : Prop :=
  ∃ (_ : Group X) (_ : IsTopologicalGroup X) (φ : G →* X),
    ∀ (g : G) (x : X), g • x = φ g * x

/-- Characterization of `IsGroupRotation`. -/
@[simp]
theorem isGroupRotation_iff {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X] :
    IsGroupRotation G X ↔ ∃ (_ : Group X) (_ : IsTopologicalGroup X) (φ : G →* X),
      ∀ (g : G) (x : X), g • x = φ g * x :=
  Iff.rfl

/-- An action `(X, G)` is a *subodometer* if `X` is a Stone space (nonempty totally disconnected
compact Hausdorff space) on which `G` acts minimally and uniformly equicontinuously. -/
def IsSubodometer (G X : Type*) [Group G] [UniformSpace X] [MulAction G X] : Prop :=
  CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X ∧ Nonempty X ∧
    MulAction.IsMinimal G X ∧ MulAction.IsUniformEquicontinuous G X

/-- Definitional unfolding of `IsSubodometer`. -/
theorem isSubodometer_def (G X : Type*) [Group G] [UniformSpace X] [MulAction G X] :
    IsSubodometer G X = (CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X ∧ Nonempty X ∧
      MulAction.IsMinimal G X ∧ MulAction.IsUniformEquicontinuous G X) := by rfl

/-- Characterization of `IsSubodometer`. -/
@[simp]
theorem isSubodometer_iff {G X : Type*} [Group G] [UniformSpace X] [MulAction G X] :
    IsSubodometer G X ↔ CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X ∧ Nonempty X ∧
      MulAction.IsMinimal G X ∧ MulAction.IsUniformEquicontinuous G X :=
  Iff.rfl

/-- An action `(X, G)` is an *odometer* if it is a subodometer that is a group rotation. -/
def IsOdometer (G X : Type*) [Group G] [UniformSpace X] [MulAction G X] : Prop :=
  IsSubodometer G X ∧ IsGroupRotation G X

/-- Characterization of `IsOdometer`. -/
@[simp]
theorem isOdometer_iff {G X : Type*} [Group G] [UniformSpace X] [MulAction G X] :
    IsOdometer G X ↔ IsSubodometer G X ∧ IsGroupRotation G X :=
  Iff.rfl

/-! ### Section 5: Eigenvalues, Scales, and Inverse Limits -/

/-- The set `Eig(X, G)` of finite-index subgroups `Γ ≤ G` such that `(G ⧸ Γ, G)` is a factor of
`(X, G)`. -/
def eigenvalues (G X : Type*) [Group G] [TopologicalSpace X] [SMul G X] : Set (Subgroup G) :=
  {Γ : Subgroup G | Γ.FiniteIndex ∧ IsFactorOf G X (G ⧸ Γ)}

/-- Membership characterization for `eigenvalues G X`. -/
@[simp]
theorem mem_eigenvalues_iff {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    {Γ : Subgroup G} :
    Γ ∈ eigenvalues G X ↔ Γ.FiniteIndex ∧ IsFactorOf G X (G ⧸ Γ) :=
  Iff.rfl

/-- The pointed eigenset `Eig_x(X, G)` consisting of `Γ ∈ Sub_fin(G)` admitting a factor map
`π : X → G ⧸ Γ` sending `x` to the base coset `Γ = 1 * Γ`. -/
def basepointEigenvalues (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    (x : X) : Set (Subgroup G) :=
  {Γ : Subgroup G | Γ.FiniteIndex ∧ ∃ π : X → G ⧸ Γ, IsFactorMap G π ∧ π x = QuotientGroup.mk 1}

/-- Membership characterization for `basepointEigenvalues G x`. -/
@[simp]
theorem mem_basepointEigenvalues_iff {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    {x : X} {Γ : Subgroup G} :
    Γ ∈ basepointEigenvalues G x ↔
      Γ.FiniteIndex ∧ ∃ π : X → G ⧸ Γ, IsFactorMap G π ∧ π x = QuotientGroup.mk 1 :=
  Iff.rfl

/-- `Eig_x(X, G) ⊆ Eig(X, G)` for every `x : X`. -/
theorem basepointEigenvalues_subset_eigenvalues {G X : Type*} [Group G] [TopologicalSpace X]
    [SMul G X] (x : X) : basepointEigenvalues G x ⊆ eigenvalues G X := fun _ h ↦
  ⟨h.1, h.2.imp fun _ hp ↦ hp.1⟩

/-- A subset `S ⊆ Sub_fin(G)` is a *scale* if all elements have finite index and `S` is downward
filtered (`∀ Γ, Γ' ∈ S, ∃ Λ ∈ S, Λ ≤ Γ ⊓ Γ'`). -/
def IsScale {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  (∀ Γ ∈ S, Γ.FiniteIndex) ∧ ∀ Γ ∈ S, ∀ Γ' ∈ S, ∃ Λ ∈ S, Λ ≤ Γ ⊓ Γ'

/-- Characterization of `IsScale`. -/
@[simp]
theorem isScale_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsScale S ↔ (∀ Γ ∈ S, Γ.FiniteIndex) ∧ ∀ Γ ∈ S, ∀ Γ' ∈ S, ∃ Λ ∈ S, Λ ≤ Γ ⊓ Γ' :=
  Iff.rfl

/-- A family `S` of subgroups is *intersection closed* if `Γ, Λ ∈ S → Γ ⊓ Λ ∈ S`. -/
def IsIntersectionClosed {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  ∀ Γ ∈ S, ∀ Λ ∈ S, Γ ⊓ Λ ∈ S

/-- Characterization of `IsIntersectionClosed`. -/
@[simp]
theorem isIntersectionClosed_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsIntersectionClosed S ↔ ∀ Γ ∈ S, ∀ Λ ∈ S, Γ ⊓ Λ ∈ S :=
  Iff.rfl

/-- A family `S ⊆ Sub_fin(G)` is *upward closed* if `Γ ∈ S`, `Λ.FiniteIndex`, `Γ ≤ Λ` implies
`Λ ∈ S`. -/
def IsUpwardClosed {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  ∀ Γ ∈ S, ∀ Λ : Subgroup G, Λ.FiniteIndex → Γ ≤ Λ → Λ ∈ S

/-- Characterization of `IsUpwardClosed`. -/
@[simp]
theorem isUpwardClosed_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsUpwardClosed S ↔ ∀ Γ ∈ S, ∀ Λ : Subgroup G, Λ.FiniteIndex → Γ ≤ Λ → Λ ∈ S :=
  Iff.rfl

/-- A family `S ⊆ Sub_fin(G)` is a *filter* if it is an upward-closed scale. -/
def IsFilter {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  IsUpwardClosed S ∧ IsScale S

/-- Characterization of `IsFilter`. -/
@[simp]
theorem isFilter_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsFilter S ↔ IsUpwardClosed S ∧ IsScale S :=
  Iff.rfl

/-- A family `S` of subgroups is *conjugation invariant* if `Γ ∈ S → Γ^g ∈ S` for all `g : G`. -/
def IsConjugationInvariant {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  ∀ Γ ∈ S, ∀ g : G, conjSubgroup Γ g ∈ S

/-- Characterization of `IsConjugationInvariant`. -/
@[simp]
theorem isConjugationInvariant_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsConjugationInvariant S ↔ ∀ Γ ∈ S, ∀ g : G, conjSubgroup Γ g ∈ S :=
  Iff.rfl

/-- A family `S` of subgroups is *core-stable* if `Γ ∈ S → Γ.normalCore ∈ S`. -/
def IsCoreStable {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  ∀ Γ ∈ S, Γ.normalCore ∈ S

/-- Characterization of `IsCoreStable`. -/
@[simp]
theorem isCoreStable_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsCoreStable S ↔ ∀ Γ ∈ S, Γ.normalCore ∈ S :=
  Iff.rfl

/-- Any filter of subgroups is intersection closed. -/
theorem IsFilter.isIntersectionClosed {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hS : IsFilter S) : IsIntersectionClosed S := by
  intro Γ hΓ Λ hΛ
  obtain ⟨Δ, hΔ, hΔle⟩ := hS.2.2 Γ hΓ Λ hΛ
  have _ : Δ.FiniteIndex := hS.2.1 Δ hΔ
  exact hS.1 Δ hΔ (Γ ⊓ Λ) (Subgroup.finiteIndex_of_le hΔle) hΔle

/-- The eigenhull `⟦S⟧` of `S ⊆ Sub_fin(G)`: all finite-index subgroups `Λ` containing some
conjugate `Γ^g` with `Γ ∈ S` and `g : G`. -/
def eigenhull {G : Type*} [Group G] (S : Set (Subgroup G)) : Set (Subgroup G) :=
  {Λ : Subgroup G | Λ.FiniteIndex ∧ ∃ Γ ∈ S, ∃ g : G, conjSubgroup Γ g ≤ Λ}

/-- Membership characterization for `eigenhull S`. -/
@[simp]
theorem mem_eigenhull_iff {G : Type*} [Group G] {S : Set (Subgroup G)} {Λ : Subgroup G} :
    Λ ∈ eigenhull S ↔ Λ.FiniteIndex ∧ ∃ Γ ∈ S, ∃ g : G, conjSubgroup Γ g ≤ Λ :=
  Iff.rfl

/-! ### Section 6: Subactions, Tiles, Regular Recurrence, Settled Subgroups, and Quasifactors -/

/-- Package a `G`-minimal subset `K : Set Z` as a `SubMulAction G Z`. -/
def SubMulAction.ofIsMinimalSet {G Z : Type*} [Group G] [TopologicalSpace Z] [MulAction G Z]
    {K : Set Z} (hK : MulAction.IsMinimalSet G K) : SubMulAction G Z where
  carrier := K
  smul_mem' g _ hx := hK.smul_mem g hx

/-- Coercion of `SubMulAction.ofIsMinimalSet hK` equals `K`. -/
@[simp]
theorem SubMulAction.coe_ofIsMinimalSet {G Z : Type*} [Group G] [TopologicalSpace Z]
    [MulAction G Z] {K : Set Z} (hK : MulAction.IsMinimalSet G K) :
    (SubMulAction.ofIsMinimalSet hK : Set Z) = K := by
  ext x
  change x ∈ (SubMulAction.ofIsMinimalSet hK).carrier ↔ x ∈ K
  rfl

/-- Membership characterization for `SubMulAction.ofIsMinimalSet`. -/
@[simp]
theorem SubMulAction.mem_ofIsMinimalSet_iff {G Z : Type*} [Group G] [TopologicalSpace Z]
    [MulAction G Z] {K : Set Z} (hK : MulAction.IsMinimalSet G K) {x : Z} :
    x ∈ SubMulAction.ofIsMinimalSet hK ↔ x ∈ K :=
  Iff.rfl

/-- Any closed `SubMulAction G Z` inside a compact space is compact. -/
theorem SubMulAction.compactSpace_of_isClosed {G Z : Type*} [Group G] [TopologicalSpace Z]
    [CompactSpace Z] [MulAction G Z] {S : SubMulAction G Z} (hS : IsClosed (S : Set Z)) :
    CompactSpace S :=
  isCompact_iff_compactSpace.mp hS.isCompact

/-- Uniform equicontinuity restricts to any `SubMulAction`. -/
theorem SubMulAction.isUniformEquicontinuous {G Z : Type*} [Group G] [UniformSpace Z]
    [MulAction G Z] [MulAction.IsUniformEquicontinuous G Z] (S : SubMulAction G Z) :
    MulAction.IsUniformEquicontinuous G S := by
  rw [MulAction.isUniformEquicontinuous_iff_entourage]
  intro V hV
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
  obtain ⟨U, hU, hUW⟩ := MulAction.isUniformEquicontinuous_iff_entourage.mp
    (inferInstance : MulAction.IsUniformEquicontinuous G Z) W hW
  refine ⟨Prod.map Subtype.val Subtype.val ⁻¹' U, Filter.preimage_mem_comap hU,
    fun x y hxy g ↦ hWV (hUW hxy g)⟩

/-- Any minimal set `K` induces a minimal action on `SubMulAction.ofIsMinimalSet hK`. -/
theorem SubMulAction.isMinimal_of_isMinimalSet {G Z : Type*} [Group G] [TopologicalSpace Z]
    [MulAction G Z] [ContinuousConstSMul G Z] {K : Set Z} (hK : MulAction.IsMinimalSet G K) :
    MulAction.IsMinimal G (SubMulAction.ofIsMinimalSet hK) := by
  refine ⟨fun x ↦ dense_iff_inter_open.mpr fun U hUo ⟨y, hyU⟩ ↦ ?_⟩
  rw [isOpen_induced_iff] at hUo
  obtain ⟨V, hVo, rfl⟩ := hUo
  have hcl : closure (MulAction.orbit G (x : Z)) = K := hK.closure_orbit_eq x.2
  have hycl : (y : Z) ∈ closure (MulAction.orbit G (x : Z)) := by
    rw [hcl]
    exact y.2
  obtain ⟨z, hzV, g, rfl⟩ := mem_closure_iff.mp hycl V hVo hyU
  exact ⟨g • x, hzV, ⟨g, rfl⟩⟩

/-- Every minimal component `K` of a Stone equicontinuous `G`-space `Z` is a subodometer. -/
theorem SubMulAction.isSubodometer_of_isMinimalSet {G Z : Type*} [Group G] [UniformSpace Z]
    [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] [MulAction.IsUniformEquicontinuous G Z]
    {K : Set Z} (hK : MulAction.IsMinimalSet G K) :
    IsSubodometer G (SubMulAction.ofIsMinimalSet hK) :=
  ⟨SubMulAction.compactSpace_of_isClosed hK.isClosed, inferInstance, inferInstance,
    hK.nonempty.to_subtype, SubMulAction.isMinimal_of_isMinimalSet hK,
    SubMulAction.isUniformEquicontinuous _⟩

/-- An action `(X, G)` is *pointwise almost periodic* if every `x : X` is almost periodic. -/
def IsPointwiseAlmostPeriodic (G X : Type*) [Semigroup G] [TopologicalSpace X] [SMul G X] : Prop :=
  ∀ x : X, MulAction.IsAlmostPeriodicPt G x

/-- Characterization of `IsPointwiseAlmostPeriodic`. -/
@[simp]
theorem isPointwiseAlmostPeriodic_iff {G X : Type*} [Semigroup G] [TopologicalSpace X] [SMul G X] :
    IsPointwiseAlmostPeriodic G X ↔ ∀ x : X, MulAction.IsAlmostPeriodicPt G x :=
  Iff.rfl

/-- An action `(X, G)` is *uniformly almost periodic* if for every `ε ∈ 𝓤 X`, there exists a
syndetic set `S ⊆ G` such that `S • x ⊆ B_ε(x)` for all `x : X`. -/
def IsUniformlyAlmostPeriodic (G X : Type*) [Group G] [UniformSpace X] [SMul G X] : Prop :=
  ∀ ε ∈ 𝓤 X, ∃ S : Set G, Set.IsSyndeticSet S ∧ ∀ (x : X), ∀ g ∈ S, (g • x, x) ∈ ε

/-- Characterization of `IsUniformlyAlmostPeriodic`. -/
@[simp]
theorem isUniformlyAlmostPeriodic_iff {G X : Type*} [Group G] [UniformSpace X] [SMul G X] :
    IsUniformlyAlmostPeriodic G X ↔
      ∀ ε ∈ 𝓤 X, ∃ S : Set G, Set.IsSyndeticSet S ∧ ∀ (x : X), ∀ g ∈ S, (g • x, x) ∈ ε :=
  Iff.rfl

/-- An open subset `A ⊆ X` is a *`G`-tile* if `{g • A | g ∈ G}` forms a partition of `X`. -/
def IsGTile (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] (A : Set X) : Prop :=
  IsOpen A ∧ Setoid.IsPartition (Set.range fun g : G ↦ g • A)

/-- Characterization of `IsGTile` in terms of openness, nonemptiness, covering, and pairwise
disjointness/equality of translates. -/
theorem isGTile_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    {A : Set X} :
    IsGTile G A ↔ IsOpen A ∧ A.Nonempty ∧ (⋃ g : G, g • A) = Set.univ ∧
      ∀ g h : G, g • A = h • A ∨ Disjoint (g • A) (h • A) := by
  constructor
  · rintro ⟨hAo, hne, hpart⟩
    have hAne : A.Nonempty := by
      by_contra hA0
      rw [Set.not_nonempty_iff_eq_empty] at hA0
      apply hne
      exact ⟨1, by simp [hA0]⟩
    refine ⟨hAo, hAne, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨B, ⟨⟨g, rfl⟩, hxB⟩, -⟩ := hpart x
      exact ⟨g, hxB⟩
    · intro g h
      by_cases hne' : ((g • A) ∩ (h • A)).Nonempty
      · left
        obtain ⟨x, hxg, hxh⟩ := hne'
        obtain ⟨_, _, huniq⟩ := hpart x
        have h1 := huniq (g • A) ⟨⟨g, rfl⟩, hxg⟩
        have h2 := huniq (h • A) ⟨⟨h, rfl⟩, hxh⟩
        exact h1.trans h2.symm
      · right
        exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne')
  · rintro ⟨hAo, hAne, hcov, hdisj⟩
    refine ⟨hAo, ?_, fun x ↦ ?_⟩
    · rintro ⟨g, hg⟩
      dsimp at hg
      obtain ⟨a, ha⟩ := hAne
      have hga : g • a ∈ g • A := Set.smul_mem_smul_set ha
      rw [hg] at hga
      exact hga
    · have hx : x ∈ (⋃ g : G, g • A) := hcov ▸ Set.mem_univ x
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
      refine ⟨g • A, ⟨⟨g, rfl⟩, hg⟩, fun B ⟨⟨h, hhB⟩, hh⟩ ↦ ?_⟩
      dsimp at hhB
      subst hhB
      rcases hdisj h g with heq | hdis
      · exact heq
      · exact False.elim ((Set.disjoint_left.mp hdis) hh hg)

/-- A point `x : X` is *regularly recurrent* if every open neighborhood `U` of `x` contains
`Γ • x` for some finite-index subgroup `Γ ≤ G`. -/
def IsRegularlyRecurrent (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ g ∈ Γ, g • x ∈ U

/-- Characterization of `IsRegularlyRecurrent`. -/
@[simp]
theorem isRegularlyRecurrent_iff {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X] {x : X} :
    IsRegularlyRecurrent G x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ g ∈ Γ, g • x ∈ U :=
  Iff.rfl

/-- Neighborhood-filter characterization of `IsRegularlyRecurrent`. -/
theorem isRegularlyRecurrent_iff_nhds {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    {x : X} :
    IsRegularlyRecurrent G x ↔
      ∀ U ∈ 𝓝 x, ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ g ∈ Γ, g • x ∈ U := by
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨Γ, hΓ, hΓV⟩ := h V hVo hxV
    exact ⟨Γ, hΓ, fun g hg ↦ hVU (hΓV g hg)⟩
  · intro h U hUo hxU
    exact h U (hUo.mem_nhds hxU)

/-- An action `(X, G)` is *pointwise regularly recurrent* if every `x : X` is regularly
recurrent. -/
def IsPointwiseRegularlyRecurrent (G X : Type*) [Group G] [TopologicalSpace X] [SMul G X] : Prop :=
  ∀ x : X, IsRegularlyRecurrent G x

/-- Characterization of `IsPointwiseRegularlyRecurrent`. -/
@[simp]
theorem isPointwiseRegularlyRecurrent_iff {G X : Type*} [Group G] [TopologicalSpace X]
    [SMul G X] :
    IsPointwiseRegularlyRecurrent G X ↔ ∀ x : X, IsRegularlyRecurrent G x :=
  Iff.rfl

/-- An action `(X, G)` is *uniformly regularly recurrent* if for every `ε ∈ 𝓤 X`, there exists a
finite-index subgroup `Γ ≤ G` such that `Γ • x ⊆ B_ε(x)` for all `x : X`. -/
def IsUniformlyRegularlyRecurrent (G X : Type*) [Group G] [UniformSpace X] [SMul G X] : Prop :=
  ∀ ε ∈ 𝓤 X, ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ (x : X), ∀ g ∈ Γ, (g • x, x) ∈ ε

/-- Characterization of `IsUniformlyRegularlyRecurrent`. -/
@[simp]
theorem isUniformlyRegularlyRecurrent_iff {G X : Type*} [Group G] [UniformSpace X] [SMul G X] :
    IsUniformlyRegularlyRecurrent G X ↔
      ∀ ε ∈ 𝓤 X, ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ (x : X), ∀ g ∈ Γ, (g • x, x) ∈ ε :=
  Iff.rfl

/-- An action `(X, G)` is *intrinsically regularly recurrent* if for every `ε ∈ 𝓤 X`, there exists
an eigenvalue `Γ ∈ eigenvalues G X` such that `Γ • x ⊆ B_ε(x)` for all `x : X`. -/
def IsIntrinsicallyRegularlyRecurrent (G X : Type*) [Group G] [UniformSpace X] [SMul G X] : Prop :=
  ∀ ε ∈ 𝓤 X, ∃ Γ ∈ eigenvalues G X, ∀ (x : X), ∀ g ∈ Γ, (g • x, x) ∈ ε

/-- Characterization of `IsIntrinsicallyRegularlyRecurrent`. -/
@[simp]
theorem isIntrinsicallyRegularlyRecurrent_iff {G X : Type*} [Group G] [UniformSpace X]
    [SMul G X] :
    IsIntrinsicallyRegularlyRecurrent G X ↔
      ∀ ε ∈ 𝓤 X, ∃ Γ ∈ eigenvalues G X, ∀ (x : X), ∀ g ∈ Γ, (g • x, x) ∈ ε :=
  Iff.rfl

/-- A subgroup `Γ ∈ eigenvalues G X` is *settled* with respect to `(X, G)` if
`Γ^g ⊓ Γ ∈ eigenvalues G X` implies `Γ^g = Γ` for all `g : G`. -/
def IsSettled (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    (Γ : Subgroup G) : Prop :=
  Γ ∈ eigenvalues G X ∧ ∀ g : G, conjSubgroup Γ g ⊓ Γ ∈ eigenvalues G X → conjSubgroup Γ g = Γ

/-- Characterization of `IsSettled`. -/
@[simp]
theorem isSettled_iff {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X] {Γ : Subgroup G} :
    IsSettled G (X := X) Γ ↔
      Γ ∈ eigenvalues G X ∧
        ∀ g : G, conjSubgroup Γ g ⊓ Γ ∈ eigenvalues G X → conjSubgroup Γ g = Γ :=
  Iff.rfl

/-- A minimal component `Y ⊆ NonemptyCompacts X` is an `H`-quasifactor of `(X, G)`. -/
def IsQuasifactor (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (Y : Set (NonemptyCompacts X)) : Prop :=
  MulAction.IsMinimalSet G Y

/-- Characterization of `IsQuasifactor`. -/
@[simp]
theorem isQuasifactor_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {Y : Set (NonemptyCompacts X)} :
    IsQuasifactor G Y ↔ MulAction.IsMinimalSet G Y :=
  Iff.rfl

/-- A minimal component `Y ⊆ RegularProbabilityMeasure X` is an `M`-quasifactor of `(X, G)`. -/
def IsMQuasifactor (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (Y : Set (RegularProbabilityMeasure X)) : Prop :=
  MulAction.IsMinimalSet G Y

/-- Characterization of `IsMQuasifactor`. -/
@[simp]
theorem isMQuasifactor_iff {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {Y : Set (RegularProbabilityMeasure X)} :
    IsMQuasifactor G Y ↔ MulAction.IsMinimalSet G Y :=
  Iff.rfl

/-- `(Y, G)` decomposes into a disjoint union of subodometers if its minimal components cover `Y`
and each minimal component is a subodometer. -/
def DecomposesIntoSubodometers (G Y : Type*) [Group G] [UniformSpace Y] [MulAction G Y] : Prop :=
  (⋃₀ {K : Set Y | MulAction.IsMinimalSet G K} = Set.univ) ∧
    ∀ K : Set Y, (hK : MulAction.IsMinimalSet G K) →
      IsSubodometer G (SubMulAction.ofIsMinimalSet hK)

/-- Characterization of `DecomposesIntoSubodometers`. -/
@[simp]
theorem decomposesIntoSubodometers_iff {G Y : Type*} [Group G] [UniformSpace Y] [MulAction G Y] :
    DecomposesIntoSubodometers G Y ↔
      (⋃₀ {K : Set Y | MulAction.IsMinimalSet G K} = Set.univ) ∧
        ∀ K : Set Y, (hK : MulAction.IsMinimalSet G K) →
          IsSubodometer G (SubMulAction.ofIsMinimalSet hK) :=
  Iff.rfl

/-- `(Y, G)` decomposes into factors of `(X, G)` if its minimal components cover `Y` and each
minimal component is a factor of `(X, G)` (equivalently conjugated to a factor). -/
def DecomposesIntoFactors (G X Y : Type*) [Group G] [TopologicalSpace X] [UniformSpace Y]
    [MulAction G X] [MulAction G Y] : Prop :=
  (⋃₀ {K : Set Y | MulAction.IsMinimalSet G K} = Set.univ) ∧
    ∀ K : Set Y, (hK : MulAction.IsMinimalSet G K) →
      IsFactorOf G X (SubMulAction.ofIsMinimalSet hK)

/-- Characterization of `DecomposesIntoFactors`. -/
@[simp]
theorem decomposesIntoFactors_iff {G X Y : Type*} [Group G] [TopologicalSpace X] [UniformSpace Y]
    [MulAction G X] [MulAction G Y] :
    DecomposesIntoFactors G X Y ↔
      (⋃₀ {K : Set Y | MulAction.IsMinimalSet G K} = Set.univ) ∧
        ∀ K : Set Y, (hK : MulAction.IsMinimalSet G K) →
          IsFactorOf G X (SubMulAction.ofIsMinimalSet hK) :=
  Iff.rfl

/-- Conjugating a factor of `(X, G)` gives a factor of `(X, G)`. -/
theorem IsFactorOf.of_areConjugated {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [SMul G X] [SMul G Y] [SMul G Z]
    (hf : IsFactorOf G X Y) (hc : AreConjugated G Y Z) : IsFactorOf G X Z :=
  hf.trans hc.isFactorOf

end

end Papers.arxiv_2602_11034



