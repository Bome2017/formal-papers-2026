module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Papers.arxiv_2609_09198.ReflexiveHull
public import Mathlib.Algebra.Lie.Ideal

/-!
# Applications to Almost Inner Derivations

Formalization of Section 2.3 of Zeyu Hao and Liangyun Chen,
*Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J. Math., 2026):
the ideal criterion $F \cap \mathrm{Ref}_a(E) \trianglelefteq F$ for any Lie subalgebra
$F \subseteq \mathrm{End}_{\mathbb{C}}(V)$ normalizing a linear subspace $E$ of endomorphisms of
a finite-dimensional complex vector space $V$, the consequence that $\mathrm{AID}(L)$ is a Lie
ideal of $\mathrm{Der}(L)$ for any finite-dimensional complex Lie algebra $L$, Schafer's theorem
that $\mathrm{InnDer}(A)$ is a Lie ideal of $\mathrm{Der}(A)$ for any nonassociative algebra $A$,
and the generalization that $\mathrm{AID}(A)$ is a Lie ideal of $\mathrm{Der}(A)$ for any
finite-dimensional complex nonassociative algebra $A$.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.lie_mem_inf_reflexiveHull`
- `Papers.arxiv_2609_09198.infReflexiveHullLieIdeal`
- `Papers.arxiv_2609_09198.lie_ad_eq_ad_apply`
- `Papers.arxiv_2609_09198.lie_innerLieDer_mem`
- `Papers.arxiv_2609_09198.lieDerSubalgebra_le_endNormalizer_innerLieDer`
- `Papers.arxiv_2609_09198.lie_mem_almostInnerLieDer`
- `Papers.arxiv_2609_09198.almostInnerLieDerIdeal`
- `Papers.arxiv_2609_09198.almostInnerLieDerivationIdeal`
- `Papers.arxiv_2609_09198.lie_mulLeft_eq_mulLeft_apply`
- `Papers.arxiv_2609_09198.lie_mulRight_eq_mulRight_apply`
- `Papers.arxiv_2609_09198.derivation_le_endNormalizer_lieTransformationAlgebra`
- `Papers.arxiv_2609_09198.schaferInnDer_le_ideal`
- `Papers.arxiv_2609_09198.lie_mem_innerDerivationSubalgebra`
- `Papers.arxiv_2609_09198.schaferInnerDerivationIdeal`
- `Papers.arxiv_2609_09198.mem_schaferInnerDerivationIdeal_iff`
- `Papers.arxiv_2609_09198.lie_mem_schaferAID`
- `Papers.arxiv_2609_09198.schaferAIDIdeal`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Theorem — `lie_mem_inf_reflexiveHull`, `infReflexiveHullLieIdeal`
  - Theorem (Section 2.3, L388–390) — `lie_ad_eq_ad_apply`, `lie_innerLieDer_mem`,
    `lie_mem_almostInnerLieDer`, `almostInnerLieDerIdeal`, `almostInnerLieDerivationIdeal`
  - Schafer's ideal theorem (Section 2.3, L424) — `lie_mulLeft_eq_mulLeft_apply`,
    `lie_mulRight_eq_mulRight_apply`, `derivation_le_endNormalizer_lieTransformationAlgebra`,
    `schaferInnDer_le_ideal`, `lie_mem_innerDerivationSubalgebra`,
    `schaferInnerDerivationIdeal`
  - Theorem — `lie_mem_schaferAID`, `schaferAIDIdeal`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. General ideal criterion for algebraic reflexive hulls -/

section IdealCriterion

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- If $F \subseteq \mathrm{End}_{\mathbb{C}}(V)$ is a Lie subalgebra normalizing a linear
subspace $E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ (that is, $[F, E] \subseteq E$), then
$[F, F \cap \mathrm{Ref}_a(E)] \subseteq F \cap \mathrm{Ref}_a(E)$. -/
theorem lie_mem_inf_reflexiveHull (E : Submodule ℂ (Module.End ℂ V))
    (F : LieSubalgebra ℂ (Module.End ℂ V)) (hFE : F.toSubmodule ≤ endNormalizer E)
    {x y : Module.End ℂ V} (hx : x ∈ F) (hy : y ∈ F.toSubmodule ⊓ reflexiveHullSubmodule E) :
    ⁅x, y⁆ ∈ F.toSubmodule ⊓ reflexiveHullSubmodule E := by
  have hxN : x ∈ endNormalizer (reflexiveHullSubmodule E) :=
    endNormalizer_le_endNormalizer_reflexiveHull E (hFE hx)
  exact ⟨F.lie_mem hx hy.1, mem_endNormalizer_iff.mp hxN y hy.2⟩

/-- For a Lie subalgebra $F \subseteq \mathrm{End}_{\mathbb{C}}(V)$ normalizing a linear subspace
$E \subseteq \mathrm{End}_{\mathbb{C}}(V)$, the intersection $F \cap \mathrm{Ref}_a(E)$ forms a
Lie ideal of $F$. -/
def infReflexiveHullLieIdeal (E : Submodule ℂ (Module.End ℂ V))
    (F : LieSubalgebra ℂ (Module.End ℂ V)) (hFE : F.toSubmodule ≤ endNormalizer E) :
    LieIdeal ℂ F where
  carrier := {y : F | (y : Module.End ℂ V) ∈ reflexiveHullSubmodule E}
  add_mem' {_ _} h₁ h₂ := (reflexiveHullSubmodule E).add_mem h₁ h₂
  zero_mem' := (reflexiveHullSubmodule E).zero_mem
  smul_mem' c {_} hy := (reflexiveHullSubmodule E).smul_mem c hy
  lie_mem {x y} hy := (lie_mem_inf_reflexiveHull E F hFE x.2 ⟨y.2, hy⟩).2

/-- Membership characterization for `infReflexiveHullLieIdeal`. -/
@[simp, grind =]
theorem mem_infReflexiveHullLieIdeal_iff {E : Submodule ℂ (Module.End ℂ V)}
    {F : LieSubalgebra ℂ (Module.End ℂ V)} (hFE : F.toSubmodule ≤ endNormalizer E) {y : F} :
    y ∈ infReflexiveHullLieIdeal E F hFE ↔ (y : Module.End ℂ V) ∈ reflexiveHullSubmodule E :=
  Iff.rfl

end IdealCriterion

/-! ### 2. Almost inner derivations of a Lie algebra -/

section AlmostInnerLieDerivations

/-- For any derivation $D \in \mathrm{Der}(L)$ of an `R`-Lie algebra $L$ and any $x \in L$,
$[D, \mathrm{ad}_x] = \mathrm{ad}_{D(x)}$ inside $\mathrm{End}_R(L)$. -/
theorem lie_ad_eq_ad_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D : Module.End R L} (hD : D ∈ lieDerSubalgebra R L) (x : L) :
    ⁅D, LieAlgebra.ad R L x⁆ = LieAlgebra.ad R L (D x) := by
  ext y
  have hleib := (mem_lieDerSubalgebra_iff.mp hD) x y
  change D ⁅x, y⁆ - ⁅x, D y⁆ = ⁅D x, y⁆
  rw [hleib, add_sub_cancel_right]

/-- For any derivation $D \in \mathrm{Der}(L)$ and any inner derivation $f \in \mathrm{Inn}(L)$,
the commutator $[D, f]$ belongs to $\mathrm{Inn}(L)$. -/
theorem lie_innerLieDer_mem {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D f : Module.End R L} (hD : D ∈ lieDerSubalgebra R L) (hf : f ∈ innerLieDerSubmodule R L) :
    ⁅D, f⁆ ∈ innerLieDerSubmodule R L := by
  obtain ⟨x, rfl⟩ := mem_innerLieDerSubmodule_iff.mp hf
  exact mem_innerLieDerSubmodule_iff.mpr ⟨D x, (lie_ad_eq_ad_apply hD x).symm⟩

/-- Every derivation of a Lie algebra $L$ normalizes the subspace $\mathrm{Inn}(L)$ of inner
derivations: $[\mathrm{Der}(L), \mathrm{Inn}(L)] \subseteq \mathrm{Inn}(L)$. -/
theorem lieDerSubalgebra_le_endNormalizer_innerLieDer (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    (lieDerSubalgebra R L).toSubmodule ≤ endNormalizer (innerLieDerSubmodule R L) :=
  fun _ hD ↦ mem_endNormalizer_iff.mpr fun _ hf ↦ lie_innerLieDer_mem hD hf

/-- For a finite-dimensional complex Lie algebra $L$, the commutator of any derivation
$D \in \mathrm{Der}(L)$ with any almost inner derivation $\Delta \in \mathrm{AID}(L)$ is again
an almost inner derivation. -/
theorem lie_mem_almostInnerLieDer {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {D Δ : Module.End ℂ L} (hD : D ∈ lieDerSubalgebra ℂ L)
    (hΔ : Δ ∈ almostInnerLieDerSubmodule ℂ L) :
    ⁅D, Δ⁆ ∈ almostInnerLieDerSubmodule ℂ L := by
  rw [almostInnerLieDerSubmodule_eq_inf_reflexiveHull] at hΔ ⊢
  exact lie_mem_inf_reflexiveHull (innerLieDerSubmodule ℂ L) (lieDerSubalgebra ℂ L)
    (lieDerSubalgebra_le_endNormalizer_innerLieDer ℂ L) hD hΔ

/-- For a finite-dimensional complex Lie algebra $L$, $\mathrm{AID}(L)$ forms a Lie ideal of
$\mathrm{Der}(L)$ inside $\mathrm{End}_{\mathbb{C}}(L)$. -/
def almostInnerLieDerIdeal (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    LieIdeal ℂ (lieDerSubalgebra ℂ L) :=
  infReflexiveHullLieIdeal (innerLieDerSubmodule ℂ L) (lieDerSubalgebra ℂ L)
    (lieDerSubalgebra_le_endNormalizer_innerLieDer ℂ L)

/-- Membership characterization for `almostInnerLieDerIdeal`. -/
@[simp, grind =]
theorem mem_almostInnerLieDerIdeal_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {Δ : lieDerSubalgebra ℂ L} :
    Δ ∈ almostInnerLieDerIdeal L ↔ (Δ : Module.End ℂ L) ∈ almostInnerLieDerSubmodule ℂ L := by
  rw [almostInnerLieDerIdeal, mem_infReflexiveHullLieIdeal_iff,
    almostInnerLieDerSubmodule_eq_inf_reflexiveHull, Submodule.mem_inf,
    LieSubalgebra.mem_toSubmodule]
  exact ⟨fun h ↦ ⟨Δ.2, h⟩, fun h ↦ h.2⟩

private theorem coe_derLieSubalgebraEquivLieDerivation_symm {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (D : LieDerivation ℂ L L) :
    ((LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L).symm D : Module.End ℂ L) =
      (D : Module.End ℂ L) :=
  LinearMap.ext (LieAlgebra.derLieSubalgebraEquivLieDerivation_symm_apply D)

/-- For a finite-dimensional complex Lie algebra $L$, the almost inner derivations form a Lie
ideal of `LieDerivation ℂ L L`, obtained by transporting `almostInnerLieDerIdeal L` along
`(LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L).symm.toLieHom`. -/
def almostInnerLieDerivationIdeal (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] : LieIdeal ℂ (LieDerivation ℂ L L) :=
  (almostInnerLieDerIdeal L).comap
    (LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L).symm.toLieHom

/-- Membership characterization for `almostInnerLieDerivationIdeal`. -/
@[simp, grind =]
theorem mem_almostInnerLieDerivationIdeal_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {D : LieDerivation ℂ L L} :
    D ∈ almostInnerLieDerivationIdeal L ↔
      (D : Module.End ℂ L) ∈ almostInnerLieDerSubmodule ℂ L := by
  rw [almostInnerLieDerivationIdeal, LieIdeal.mem_comap, LieEquiv.coe_coe,
    mem_almostInnerLieDerIdeal_iff, coe_derLieSubalgebraEquivLieDerivation_symm]

/-- Elementwise characterization of `almostInnerLieDerivationIdeal`: a derivation
$D \in \mathrm{Der}(L)$ belongs to $\mathrm{AID}(L)$ if and only if $D(x) \in [L, x]$ for every
$x \in L$. -/
theorem mem_almostInnerLieDerivationIdeal_iff_exists_bracket {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {D : LieDerivation ℂ L L} :
    D ∈ almostInnerLieDerivationIdeal L ↔ ∀ x : L, ∃ y : L, D x = ⁅y, x⁆ := by
  rw [mem_almostInnerLieDerivationIdeal_iff, mem_almostInnerLieDerSubmodule_iff]
  have hD : (D : Module.End ℂ L) ∈ lieDerSubalgebra ℂ L := by
    rw [← coe_derLieSubalgebraEquivLieDerivation_symm D]
    exact ((LieAlgebra.derLieSubalgebraEquivLieDerivation ℂ L).symm D).2
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hD, h⟩⟩

end AlmostInnerLieDerivations

/-! ### 3. Schafer's theorem and almost inner derivations of arbitrary algebras -/

section SchaferAlmostInner

/-- For any derivation $D \in \mathrm{Der}(A)$ and $x \in A$, $[D, L_x] = L_{D(x)}$. -/
theorem lie_mulLeft_eq_mulLeft_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {D : Module.End R A}
    (hD : D ∈ TauCeti.derivationLieAlgebra R A) (x : A) :
    ⁅D, LinearMap.mulLeft R x⁆ = LinearMap.mulLeft R (D x) := by
  ext y
  have hleib := (TauCeti.mem_derivationLieAlgebra.mp hD) x y
  change D (x * y) - x * D y = D x * y
  rw [hleib, add_sub_cancel_right]

/-- For any derivation $D \in \mathrm{Der}(A)$ and $x \in A$, $[D, R_x] = R_{D(x)}$. -/
theorem lie_mulRight_eq_mulRight_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {D : Module.End R A}
    (hD : D ∈ TauCeti.derivationLieAlgebra R A) (x : A) :
    ⁅D, LinearMap.mulRight R x⁆ = LinearMap.mulRight R (D x) := by
  ext y
  have hleib := (TauCeti.mem_derivationLieAlgebra.mp hD) y x
  change D (y * x) - D y * x = y * D x
  rw [hleib, add_sub_cancel_left]

/-- Every derivation $D \in \mathrm{Der}(A)$ normalizes the Lie transformation algebra
$\mathfrak{L}(A)$: $[\mathrm{Der}(A), \mathfrak{L}(A)] \subseteq \mathfrak{L}(A)$. -/
theorem derivation_le_endNormalizer_lieTransformationAlgebra (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (TauCeti.derivationLieAlgebra R A).toSubmodule ≤
      endNormalizer (NonAssocRing.lieTransformationAlgebra R A).toSubmodule := by
  intro D hD
  rw [mem_endNormalizer_iff]
  let K : LieSubalgebra R (Module.End R A) :=
    { carrier := {T | T ∈ NonAssocRing.lieTransformationAlgebra R A ∧
        ⁅D, T⁆ ∈ NonAssocRing.lieTransformationAlgebra R A}
      zero_mem' := ⟨(NonAssocRing.lieTransformationAlgebra R A).zero_mem, by
        rw [lie_zero]
        exact (NonAssocRing.lieTransformationAlgebra R A).zero_mem⟩
      add_mem' := fun {T₁ T₂} h₁ h₂ ↦
        ⟨(NonAssocRing.lieTransformationAlgebra R A).add_mem h₁.1 h₂.1, by
          rw [lie_add]
          exact (NonAssocRing.lieTransformationAlgebra R A).add_mem h₁.2 h₂.2⟩
      smul_mem' := fun c {T} hT ↦
        ⟨(NonAssocRing.lieTransformationAlgebra R A).smul_mem c hT.1, by
          rw [lie_smul]
          exact (NonAssocRing.lieTransformationAlgebra R A).smul_mem c hT.2⟩
      lie_mem' := fun {T₁ T₂} h₁ h₂ ↦
        ⟨(NonAssocRing.lieTransformationAlgebra R A).lie_mem h₁.1 h₂.1, by
          rw [leibniz_lie]
          exact (NonAssocRing.lieTransformationAlgebra R A).add_mem
            ((NonAssocRing.lieTransformationAlgebra R A).lie_mem h₁.2 h₂.1)
            ((NonAssocRing.lieTransformationAlgebra R A).lie_mem h₁.1 h₂.2)⟩ }
  have hle : NonAssocRing.lieTransformationAlgebra R A ≤ K := by
    rw [NonAssocRing.lieTransformationAlgebra_def, LieSubalgebra.lieSpan_le,
      NonAssocRing.lieTransformationGen_def]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · refine ⟨NonAssocRing.mulLeft_mem_lieTransformationAlgebra x, ?_⟩
      rw [lie_mulLeft_eq_mulLeft_apply hD x]
      exact NonAssocRing.mulLeft_mem_lieTransformationAlgebra (D x)
    · refine ⟨NonAssocRing.mulRight_mem_lieTransformationAlgebra x, ?_⟩
      rw [lie_mulRight_eq_mulRight_apply hD x]
      exact NonAssocRing.mulRight_mem_lieTransformationAlgebra (D x)
  intro T hT
  exact (hle hT).2

/-- Schafer's theorem: for any nonassociative `R`-algebra $A$, the inner derivations
$\mathrm{InnDer}(A) = \mathrm{Der}(A) \cap \mathfrak{L}(A)$ are normalized by $\mathrm{Der}(A)$:
$[\mathrm{Der}(A), \mathrm{InnDer}(A)] \subseteq \mathrm{InnDer}(A)$. -/
theorem schaferInnDer_le_ideal (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (TauCeti.derivationLieAlgebra R A).toSubmodule ≤
      endNormalizer (schaferInnDer R A).toSubmodule := by
  intro D hD
  rw [mem_endNormalizer_iff]
  intro T hT
  have hT' := mem_schaferInnDer_iff R A |>.mp hT
  refine (mem_schaferInnDer_iff R A).mpr ⟨(TauCeti.derivationLieAlgebra R A).lie_mem hD hT'.1, ?_⟩
  exact mem_endNormalizer_iff.mp
    (derivation_le_endNormalizer_lieTransformationAlgebra R A hD) T hT'.2

/-- Schafer's theorem: for any nonassociative `R`-algebra $A$, the commutator of any derivation
$D \in \mathrm{Der}(A)$ with any inner derivation $T \in \mathrm{InnDer}(A)$ lies in
$\mathrm{InnDer}(A)$. -/
theorem lie_mem_innerDerivationSubalgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {D T : TauCeti.derivationLieAlgebra R A}
    (hT : T ∈ NonAssocRing.innerDerivationSubalgebra R A) :
    ⁅D, T⁆ ∈ NonAssocRing.innerDerivationSubalgebra R A := by
  rw [NonAssocRing.mem_innerDerivationSubalgebra_iff, LieSubalgebra.coe_bracket]
  exact mem_endNormalizer_iff.mp
    (derivation_le_endNormalizer_lieTransformationAlgebra R A D.2) (T : Module.End R A)
    (NonAssocRing.mem_innerDerivationSubalgebra_iff.mp hT)

/-- Schafer's theorem: for any nonassociative `R`-algebra $A$, the inner derivations
`NonAssocRing.innerDerivationSubalgebra R A` form a Lie ideal of
`TauCeti.derivationLieAlgebra R A`. -/
def schaferInnerDerivationIdeal (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    LieIdeal R (TauCeti.derivationLieAlgebra R A) where
  carrier := NonAssocRing.innerDerivationSubalgebra R A
  add_mem' {_ _} h₁ h₂ := (NonAssocRing.innerDerivationSubalgebra R A).add_mem h₁ h₂
  zero_mem' := (NonAssocRing.innerDerivationSubalgebra R A).zero_mem
  smul_mem' c {_} h := (NonAssocRing.innerDerivationSubalgebra R A).smul_mem c h
  lie_mem {_ _} hy := lie_mem_innerDerivationSubalgebra hy

/-- Membership characterization for `schaferInnerDerivationIdeal`. -/
@[simp, grind =]
theorem mem_schaferInnerDerivationIdeal_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {D : TauCeti.derivationLieAlgebra R A} :
    D ∈ schaferInnerDerivationIdeal R A ↔ D ∈ NonAssocRing.innerDerivationSubalgebra R A :=
  Iff.rfl

/-- For a finite-dimensional complex nonassociative algebra $A$, the commutator of any derivation
$D \in \mathrm{Der}(A)$ with any almost inner derivation $\Delta \in \mathrm{AID}(A)$ is again
an almost inner derivation. -/
theorem lie_mem_schaferAID {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {D Δ : Module.End ℂ A} (hD : D ∈ TauCeti.derivationLieAlgebra ℂ A)
    (hΔ : Δ ∈ schaferAID ℂ A) :
    ⁅D, Δ⁆ ∈ schaferAID ℂ A := by
  rw [schaferAID_def] at hΔ ⊢
  exact lie_mem_inf_reflexiveHull (schaferInnDer ℂ A).toSubmodule
    (TauCeti.derivationLieAlgebra ℂ A) (schaferInnDer_le_ideal ℂ A) hD hΔ

/-- For a finite-dimensional complex nonassociative algebra $A$, $\mathrm{AID}(A)$ forms a Lie
ideal of $\mathrm{Der}(A)$. -/
def schaferAIDIdeal (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    LieIdeal ℂ (TauCeti.derivationLieAlgebra ℂ A) :=
  infReflexiveHullLieIdeal (schaferInnDer ℂ A).toSubmodule
    (TauCeti.derivationLieAlgebra ℂ A) (schaferInnDer_le_ideal ℂ A)

/-- Membership characterization for `schaferAIDIdeal`. -/
@[simp, grind =]
theorem mem_schaferAIDIdeal_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {Δ : TauCeti.derivationLieAlgebra ℂ A} :
    Δ ∈ schaferAIDIdeal A ↔ (Δ : Module.End ℂ A) ∈ schaferAID ℂ A := by
  rw [schaferAIDIdeal, mem_infReflexiveHullLieIdeal_iff, schaferAID_def, Submodule.mem_inf,
    LieSubalgebra.mem_toSubmodule]
  exact ⟨fun h ↦ ⟨Δ.2, h⟩, fun h ↦ h.2⟩

end SchaferAlmostInner

end Papers.arxiv_2609_09198
