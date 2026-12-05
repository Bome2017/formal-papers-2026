module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2609_36021.ArtinianProduct
public import Papers.arxiv_2609_36021.CompressedGraphs

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases

/-!
# Gorenstein Equivalence Relations, Socle Orbits, and Universal Vertices

This module formalizes the comparison between the associate relation ($a \sim b$) and the
annihilator relation ($a \approx b$) on commutative Artinian rings, the projective-line orbit
structure of the local socle, the non-Gorenstein counterexample
$\mathbb{Z}_2[x, y] / (x^2, x y, y^2)$, and the classification of universal vertices in the
compressed zero-divisor graph of an Artinian local ring under standard Lean axioms:

1. **Socle associate orbits and projective lines**: `NonZeroLocalSocle R`, `socleAssociateSetoid R`,
   `SocleAssociateClass R`, `toSocleAssociateClass R`, and `socleOrbitCard R` ($P(R)$), with the set
   model `socleAssociateClasses R`, the vertex embedding `socleAssociateClassToVertex`, the
   punctured residue-line formula $[s]_A = k^\times s = (k s) \setminus \{0\}$, the bijection with
   $1$-dimensional $k$-subspaces of $\mathrm{Soc}(R)$, and the dichotomy $P(R) = 1$ (Gorenstein)
   versus $P(R) \ge 3$ (non-Gorenstein).
2. **Non-Gorenstein square-zero example**: `BasicNonGorensteinIdeal` and `BasicNonGorensteinRing`
   ($\mathbb{Z}_2[x, y] / (x^2, x y, y^2)$), proving local Artinian non-reducedness,
   $\mathfrak{m}^2 = 0$, $\mathrm{Soc}(R) = \mathfrak{m}$ of residue dimension $2$, failure of the
   Gorenstein property, $|V(\Gamma_E(R))| = 1$, $\Gamma_A(R) \cong K_3$ on
   $\{[x]_A, [y]_A, [x + y]_A\}$, $P(R) = 3$, and $\Gamma_A(R) \not\cong \Gamma_E(R)$.
3. **Natural Gorenstein compression characterization**: Kaplansky's local principal-ideal lemma
   $(a) = (b) \iff a \sim b$, the local equivalence between `IsLocalRing.IsGorensteinArtin R` and
   coincidence of $\approx$ with $\sim$, and the global three-way equivalence (`List.TFAE`) for
   commutative Artinian rings between `IsArtinianGorenstein R`, coincidence of `AnnihilatorEquiv R`
   with `Associated`, and `IsGraphIso` of `associateToCompressed R`.
4. **Universal vertices of local compressed zero-divisor graphs**: `localSocleCompressedVertex`
   ($[\mathrm{Soc}(R) \setminus \{0\}]_E$), its universality in $\Gamma_E(R)$, uniqueness whenever
   $|V(\Gamma_E(R))| \neq 2$, the bound $\mathrm{ediam}(\Gamma_E(R)) \le 2$ identifying
   $D(\Gamma_E(R))$ with universal vertices, the exact count $d(S) \in \{1, 2\}$, and the witness
   $S = \mathbb{Z}/8\mathbb{Z}$ realizing $|V(\Gamma_E(S))| = d(S) = 2$.

## Main declarations

* `Papers.arxiv_2609_36021.NonZeroLocalSocle`, `Papers.arxiv_2609_36021.socleAssociateSetoid`,
  `Papers.arxiv_2609_36021.SocleAssociateClass`, `Papers.arxiv_2609_36021.socleOrbitCard`,
  `Papers.arxiv_2609_36021.socleAssociateClassEquivSet`,
  `Papers.arxiv_2609_36021.socleAssociateClassToVertex`,
  `Papers.arxiv_2609_36021.associateClass_eq_residueField_units_smul`,
  `Papers.arxiv_2609_36021.associateClass_eq_punctured_span_line`,
  `Papers.arxiv_2609_36021.socleAssociateClassEquivLines`,
  `Papers.arxiv_2609_36021.socleOrbitCard_pos`,
  `Papers.arxiv_2609_36021.socleOrbitCard_eq_one_iff`,
  `Papers.arxiv_2609_36021.three_le_socleOrbitCard_of_not_isGorensteinArtin`.
* `Papers.arxiv_2609_36021.BasicNonGorensteinIdeal`,
  `Papers.arxiv_2609_36021.BasicNonGorensteinRing`,
  `Papers.arxiv_2609_36021.BasicNonGorensteinAssociateIso`,
  `Papers.arxiv_2609_36021.socleOrbitCard_basicNonGorensteinRing`,
  `Papers.arxiv_2609_36021.not_nonempty_associateClassGraph_iso_compressed_basicNonGorenstein`.
* `Papers.arxiv_2609_36021.span_singleton_eq_span_singleton_iff_associated`,
  `Papers.arxiv_2609_36021.isGorensteinArtin_iff_forall_annihilatorEquiv_iff_associated`,
  `Papers.arxiv_2609_36021.artinianGorenstein_nat_tfae`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_iff_forall_annihilatorEquiv_iff_associated`,
  `Papers.arxiv_2609_36021.isArtinianGorenstein_iff_isGraphIso_associateToCompressed`.
* `Papers.arxiv_2609_36021.localSocleCompressedVertex`,
  `Papers.arxiv_2609_36021.localSocleCompressedVertex_mem_universalVerts`,
  `Papers.arxiv_2609_36021.univ_eq_pair_of_mem_universalVerts_ne_localSocle`,
  `Papers.arxiv_2609_36021.enatCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle`,
  `Papers.arxiv_2609_36021.compressedZeroDivisorGraph_ediam_le_two_of_isLocalRing`,
  `Papers.arxiv_2609_36021.universalVerts_compressedZeroDivisorGraph_ncard`,
  `Papers.arxiv_2609_36021.enatCard_universalVerts_compressedZeroDivisorGraph`,
  `Papers.arxiv_2609_36021.enatCard_compressedVertex_zmod_eight`,
  `Papers.arxiv_2609_36021.universalVerts_compressedZeroDivisorGraph_zmod_eight_ncard`.

## Source correspondence

* Section 2.9 & Lemma 3.1: `NonZeroLocalSocle`, `socleAssociateSetoid`,
  `SocleAssociateClass`, `toSocleAssociateClass`, `socleOrbitCard`, `socleAssociateClasses`,
  `socleAssociateClassEquivSet`, `socleAssociateVertices`, `socleAssociateClassToVertex`,
  `associateClass_eq_residueField_units_smul`, `associateClass_eq_punctured_span_line`,
  `socleAssociateClassEquivLines`, `socleOrbitCard_pos`, `socleOrbitCard_eq_one_iff`,
  `three_le_socleOrbitCard_of_not_isGorensteinArtin`, `enatCard_socleAssociateVertices_eq_one_iff`,
  `three_le_enatCard_socleAssociateVertices_of_not_isGorensteinArtin`.
* Example 3.2: `BasicNonGorensteinIdeal`, `BasicNonGorensteinRing`,
  `basicNonGorensteinX`, `basicNonGorensteinY`, `basicNonGorensteinAlgEquiv`,
  `basicNonGorensteinLinearEquiv`, `not_isReduced_basicNonGorensteinRing`,
  `maximalIdeal_sq_basicNonGorensteinRing`, `localSocle_basicNonGorensteinRing`,
  `finrank_localSocle_basicNonGorensteinRing`, `not_isGorensteinArtin_basicNonGorensteinRing`,
  `enatCard_compressedVertex_basicNonGorensteinRing`, `BasicNonGorensteinAssociateIso`,
  `socleOrbitCard_basicNonGorensteinRing`,
  `not_nonempty_associateClassGraph_iso_compressed_basicNonGorenstein`.
* Theorem 3.3: `span_singleton_eq_span_singleton_iff_associated`,
  `isGorensteinArtin_iff_forall_annihilatorEquiv_iff_associated`, `artinianGorenstein_nat_tfae`,
  `isArtinianGorenstein_iff_forall_annihilatorEquiv_iff_associated`,
  `isArtinianGorenstein_iff_isGraphIso_associateToCompressed`.
* Lemma 3.5, Remark 4.7, & Lemma 5.4:
  `localSocleCompressedVertex`, `localSocleCompressedVertex_mem_universalVerts`,
  `univ_eq_pair_of_mem_universalVerts_ne_localSocle`,
  `enatCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle`,
  `compressedZeroDivisorGraph_ediam_le_two_of_isLocalRing`,
  `universalVerts_compressedZeroDivisorGraph_ncard`,
  `enatCard_universalVerts_compressedZeroDivisorGraph`, `enatCard_compressedVertex_zmod_eight`,
  `universalVerts_compressedZeroDivisorGraph_zmod_eight_ncard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_36021

universe u

/-! ### 1. Socle Associate Orbits and Projective Lines -/

section SocleOrbitsExplicit
variable (R : Type*) [CommSemiring R] [IsLocalRing R]

/-- The subtype $\mathrm{Soc}(R) \setminus \{0\}$ of nonzero elements of `localSocle R`. -/
abbrev NonZeroLocalSocle : Type _ := {s : R // s ∈ localSocle R ∧ s ≠ 0}
theorem nonZeroLocalSocle_def :
    NonZeroLocalSocle R = {s : R // s ∈ localSocle R ∧ s ≠ 0} := rfl

/-- The associate equivalence setoid on `NonZeroLocalSocle R` (`x ≈ y ↔ Associated x.1 y.1`). -/
def socleAssociateSetoid : Setoid (NonZeroLocalSocle R) where
  r x y := Associated x.1 y.1
  iseqv := by exact ⟨fun _ ↦ Associated.refl _, Associated.symm, Associated.trans⟩
theorem socleAssociateSetoid_def (x y : NonZeroLocalSocle R) :
    (socleAssociateSetoid R).r x y = Associated x.1 y.1 := rfl

/-- The quotient of `NonZeroLocalSocle R` by unit association. -/
def SocleAssociateClass : Type _ := Quotient (socleAssociateSetoid R)
theorem socleAssociateClass_def : SocleAssociateClass R = Quotient (socleAssociateSetoid R) := rfl

/-- Canonical projection from `NonZeroLocalSocle R` to `SocleAssociateClass R`. -/
def toSocleAssociateClass (x : NonZeroLocalSocle R) : SocleAssociateClass R :=
  Quotient.mk (socleAssociateSetoid R) x
theorem toSocleAssociateClass_def (x : NonZeroLocalSocle R) :
    toSocleAssociateClass R x = Quotient.mk (socleAssociateSetoid R) x := rfl
theorem toSocleAssociateClass_surjective : Function.Surjective (toSocleAssociateClass R) :=
  Quotient.mk_surjective

/-- Extended cardinality $P(R)$ of associate classes inside $\mathrm{Soc}(R) \setminus \{0\}$. -/
noncomputable def socleOrbitCard : ℕ∞ := ENat.card (SocleAssociateClass R)
theorem socleOrbitCard_def : socleOrbitCard R = ENat.card (SocleAssociateClass R) := rfl

/-- Set of subsets $[s]_A \subseteq R$ generated by nonzero elements $s \in \mathrm{Soc}(R)$. -/
def socleAssociateClasses : Set (Set R) :=
  {C | ∃ s ∈ localSocle R, s ≠ 0 ∧ C = associateClass R s}
theorem socleAssociateClasses_def :
    socleAssociateClasses R = {C | ∃ s ∈ localSocle R, s ≠ 0 ∧ C = associateClass R s} := rfl

/-- Set of vertices in `AssociateVertex R` represented by nonzero socle elements. -/
def socleAssociateVertices : Set (AssociateVertex R) :=
  {v : AssociateVertex R | ∃ s : Ring.nonZeroZeroDivisors R,
    s.1 ∈ localSocle R ∧ v = toAssociateVertex R s}
theorem socleAssociateVertices_def :
    socleAssociateVertices R =
      {v : AssociateVertex R | ∃ s : Ring.nonZeroZeroDivisors R,
        s.1 ∈ localSocle R ∧ v = toAssociateVertex R s} := rfl

end SocleOrbitsExplicit

section SocleOrbitsSemiring
variable {R : Type*} [CommSemiring R] [IsLocalRing R]

@[simp, grind =] theorem socleAssociateSetoid_rel_iff {x y : NonZeroLocalSocle R} :
    (socleAssociateSetoid R).r x y ↔ Associated x.1 y.1 := Iff.rfl
/-- Quotient induction principle for `SocleAssociateClass R`. -/
@[elab_as_elim] theorem SocleAssociateClass.ind {motive : SocleAssociateClass R → Prop}
    (mk : ∀ x : NonZeroLocalSocle R, motive (toSocleAssociateClass R x))
    (c : SocleAssociateClass R) : motive c := Quotient.inductionOn c mk
@[simp, grind =] theorem toSocleAssociateClass_eq_iff {x y : NonZeroLocalSocle R} :
    toSocleAssociateClass R x = toSocleAssociateClass R y ↔ Associated x.1 y.1 := Quotient.eq
@[simp, grind =] theorem mem_socleAssociateClasses_iff {C : Set R} :
    C ∈ socleAssociateClasses R ↔ ∃ s ∈ localSocle R, s ≠ 0 ∧ C = associateClass R s := Iff.rfl
@[simp, grind =] theorem mem_socleAssociateVertices_iff {v : AssociateVertex R} :
    v ∈ socleAssociateVertices R ↔
      ∃ s : Ring.nonZeroZeroDivisors R, s.1 ∈ localSocle R ∧ v = toAssociateVertex R s := Iff.rfl

variable (R) in
/-- Equivalence between `SocleAssociateClass R` and `socleAssociateClasses R`. -/
noncomputable def socleAssociateClassEquivSet :
    SocleAssociateClass R ≃ socleAssociateClasses R :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x : NonZeroLocalSocle R ↦ ⟨associateClass R x.1, by exact ⟨x.1, x.2.1, x.2.2, rfl⟩⟩)
      (by intro _ _ h; exact Subtype.ext (associateClass_eq_iff.mpr h)))
    (by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨_, s, hs, hs0, hC⟩ ↦
        ⟨toSocleAssociateClass R ⟨s, hs, hs0⟩, Subtype.ext hC.symm⟩⟩
      induction c₁ using SocleAssociateClass.ind with | mk x =>
      induction c₂ using SocleAssociateClass.ind with | mk y =>
      exact toSocleAssociateClass_eq_iff.mpr (associateClass_eq_iff.mp (congrArg Subtype.val h)))

variable (R) in
theorem socleAssociateClassEquivSet_def (x : NonZeroLocalSocle R) :
    (socleAssociateClassEquivSet R (toSocleAssociateClass R x) : Set R) =
      associateClass R x.1 := rfl

@[simp, grind =] theorem socleAssociateClassEquivSet_mk (x : NonZeroLocalSocle R) :
    (socleAssociateClassEquivSet R (toSocleAssociateClass R x) : Set R) =
      associateClass R x.1 := rfl

variable (R) in
/-- The set `socleAssociateClasses R` has extended cardinality `socleOrbitCard R`. -/
theorem enatCard_socleAssociateClasses :
    ENat.card (socleAssociateClasses R) = socleOrbitCard R :=
  ENat.card_congr (socleAssociateClassEquivSet R).symm

end SocleOrbitsSemiring

section SocleOrbitsCommRing
variable {R : Type*} [CommRing R] [IsLocalRing R]

private lemma mem_maximalIdeal_iff_not_isUnit {r : R} :
    r ∈ IsLocalRing.maximalIdeal R ↔ ¬ IsUnit r :=
  (IsLocalRing.mem_maximalIdeal r).trans mem_nonunits_iff

private lemma isUnit_of_residue_ne_zero {r : R} (hr : IsLocalRing.residue R r ≠ 0) : IsUnit r := by
  by_contra hnu
  exact hr ((IsLocalRing.residue_eq_zero_iff r).mpr (mem_maximalIdeal_iff_not_isUnit.mpr hnu))

/-- Over a commutative local ring $(R, \mathfrak{m}, k)$, the associate class of any socle element
$s \in \mathrm{Soc}(R)$ coincides with the $k^\times$-orbit $k^\times s$. -/
theorem associateClass_eq_residueField_units_smul {s : R} (hs : s ∈ localSocle R) :
    associateClass R s =
      {y : R | ∃ c : (IsLocalRing.ResidueField R)ˣ,
        ((c : IsLocalRing.ResidueField R) • (⟨s, hs⟩ : localSocle R) : localSocle R).1 = y} := by
  ext y
  rw [mem_associateClass_iff_exists_unit, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨Units.map (IsLocalRing.residue R).toMonoidHom u, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · change (IsLocalRing.residue R (u : R) • (⟨s, hs⟩ : localSocle R)).1 = y
    rwa [residue_smul_localSocle]
  · obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (c : IsLocalRing.ResidueField R)
    have hru : IsUnit r := isUnit_of_residue_ne_zero (hr.symm ▸ c.ne_zero)
    rw [← hr, residue_smul_localSocle] at hc
    exact ⟨hru.unit, hc⟩

/-- Over a commutative local ring $(R, \mathfrak{m}, k)$, the associate class of a nonzero socle
element $s \in \mathrm{Soc}(R) \setminus \{0\}$ equals the punctured $k$-line
$(k \cdot s) \setminus \{0\}$. -/
theorem associateClass_eq_punctured_span_line {s : R} (hs : s ∈ localSocle R) (hs0 : s ≠ 0) :
    associateClass R s =
      (Submodule.span (IsLocalRing.ResidueField R)
        {(⟨s, hs⟩ : localSocle R)} : Set (localSocle R)).image Subtype.val \ {0} := by
  rw [associateClass_eq_residueField_units_smul hs]
  ext y
  rw [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨⟨(c : IsLocalRing.ResidueField R) • ⟨s, hs⟩,
      Submodule.mem_span_singleton.mpr ⟨(c : IsLocalRing.ResidueField R), rfl⟩, hc⟩, fun hy0 ↦ ?_⟩,
    fun ⟨⟨w, hw_span, hw⟩, hy0⟩ ↦ ?_⟩
  · have hzero : (c : IsLocalRing.ResidueField R) • (⟨s, hs⟩ : localSocle R) = 0 :=
      Subtype.ext (hc.trans hy0)
    have hs_eq : (⟨s, hs⟩ : localSocle R) = 0 := by
      simpa using congrArg ((↑c⁻¹ : IsLocalRing.ResidueField R) • ·) hzero
    exact hs0 (congrArg Subtype.val hs_eq)
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
    have ha0 : a ≠ 0 := by
      rintro rfl; simp only [zero_smul, ZeroMemClass.coe_zero] at hw; exact hy0 hw.symm
    exact ⟨Units.mk0 a ha0, hw⟩

private lemma span_residueField_eq_iff_associated {x y : NonZeroLocalSocle R} :
    Submodule.span (IsLocalRing.ResidueField R) {(⟨x.1, x.2.1⟩ : localSocle R)} =
      Submodule.span (IsLocalRing.ResidueField R) {(⟨y.1, y.2.1⟩ : localSocle R)} ↔
      Associated x.1 y.1 := by
  let vx : localSocle R := ⟨x.1, x.2.1⟩
  let vy : localSocle R := ⟨y.1, y.2.1⟩
  change Submodule.span (IsLocalRing.ResidueField R) {vx} =
      Submodule.span (IsLocalRing.ResidueField R) {vy} ↔ Associated x.1 y.1
  refine ⟨fun hspan ↦ ?_, fun hassoc ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_span_singleton_self vy)
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_smul] at ha; exact y.2.2 (congrArg Subtype.val ha.symm)
    rw [← mem_associateClass_iff, associateClass_eq_residueField_units_smul x.2.1]
    exact ⟨Units.mk0 a ha0, congrArg Subtype.val ha⟩
  · have hy : y.1 ∈ associateClass R x.1 := mem_associateClass_iff.mpr hassoc
    rw [associateClass_eq_residueField_units_smul x.2.1] at hy
    obtain ⟨c, hc⟩ := hy
    have hvy : vy = (c : IsLocalRing.ResidueField R) • vx := Subtype.ext hc.symm
    rw [hvy]
    refine le_antisymm
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨(↑c⁻¹ : IsLocalRing.ResidueField R),
          inv_smul_smul c vx⟩)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨(c : IsLocalRing.ResidueField R), rfl⟩)))

private lemma finrank_span_socle_eq_one (x : NonZeroLocalSocle R) :
    Module.finrank (IsLocalRing.ResidueField R)
      (Submodule.span (IsLocalRing.ResidueField R) {(⟨x.1, x.2.1⟩ : localSocle R)}) = 1 := by
  let vx : localSocle R := ⟨x.1, x.2.1⟩
  rw [finrank_eq_one_iff']
  refine ⟨⟨vx, Submodule.mem_span_singleton_self vx⟩,
    fun h0 ↦ x.2.2 (congrArg Subtype.val (congrArg Subtype.val h0)), fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c, rfl⟩

variable (R) in
/-- Bijection between `SocleAssociateClass R` and the $1$-dimensional subspaces (lines) of
`localSocle R` over `IsLocalRing.ResidueField R`. -/
noncomputable def socleAssociateClassEquivLines :
    SocleAssociateClass R ≃
      {L : Submodule (IsLocalRing.ResidueField R) (localSocle R) //
        Module.finrank (IsLocalRing.ResidueField R) L = 1} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x : NonZeroLocalSocle R ↦
        ⟨Submodule.span (IsLocalRing.ResidueField R) {(⟨x.1, x.2.1⟩ : localSocle R)},
          by exact finrank_span_socle_eq_one x⟩)
      (by intro _ _ h; exact Subtype.ext (span_residueField_eq_iff_associated.mpr h)))
    (by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
      · induction c₁ using SocleAssociateClass.ind with | mk x =>
        induction c₂ using SocleAssociateClass.ind with | mk y =>
        exact toSocleAssociateClass_eq_iff.mpr
          (span_residueField_eq_iff_associated.mp (congrArg Subtype.val h))
      · obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hL
        have hv1_ne : v.1.1 ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext (Subtype.ext h0))
        refine ⟨toSocleAssociateClass R ⟨v.1.1, v.1.2, hv1_ne⟩, Subtype.ext ?_⟩
        change Submodule.span (IsLocalRing.ResidueField R) {v.1} = L
        refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)) fun z hz ↦ ?_
        obtain ⟨c, hc⟩ := hv_span ⟨z, hz⟩
        exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)

variable (R) in
theorem socleAssociateClassEquivLines_def (x : NonZeroLocalSocle R) :
    (socleAssociateClassEquivLines R (toSocleAssociateClass R x)).1 =
      Submodule.span (IsLocalRing.ResidueField R) {(⟨x.1, x.2.1⟩ : localSocle R)} := rfl

@[simp, grind =] theorem socleAssociateClassEquivLines_mk (x : NonZeroLocalSocle R) :
    (socleAssociateClassEquivLines R (toSocleAssociateClass R x)).1 =
      Submodule.span (IsLocalRing.ResidueField R) {(⟨x.1, x.2.1⟩ : localSocle R)} := rfl

end SocleOrbitsCommRing

section SocleOrbitsArtinianLocal
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]

/-- Over a non-reduced commutative Artinian local ring `R`, `socleAssociateClassToVertex` embeds
`SocleAssociateClass R` injectively into `AssociateVertex R`. -/
def socleAssociateClassToVertex (hNR : ¬ IsReduced R) :
    SocleAssociateClass R ↪ AssociateVertex R where
  toFun := Quotient.lift
    (fun x : NonZeroLocalSocle R ↦ toAssociateVertex R ⟨x.1, by
      rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
      exact ⟨localSocle_le_maximalIdeal hNR x.2.1, x.2.2⟩⟩)
    (by intro _ _ h; exact toAssociateVertex_eq_iff.mpr h)
  inj' := by
    intro c₁ c₂ h
    induction c₁ using SocleAssociateClass.ind with | mk x =>
    induction c₂ using SocleAssociateClass.ind with | mk y =>
    exact toSocleAssociateClass_eq_iff.mpr (toAssociateVertex_eq_iff.mp h)

theorem socleAssociateClassToVertex_def (hNR : ¬ IsReduced R) (x : NonZeroLocalSocle R) :
    socleAssociateClassToVertex hNR (toSocleAssociateClass R x) =
      toAssociateVertex R ⟨x.1, by
        rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
        exact ⟨localSocle_le_maximalIdeal hNR x.2.1, x.2.2⟩⟩ := rfl

@[simp, grind =] theorem socleAssociateClassToVertex_mk (hNR : ¬ IsReduced R)
    (x : NonZeroLocalSocle R) :
    socleAssociateClassToVertex hNR (toSocleAssociateClass R x) =
      toAssociateVertex R ⟨x.1, by
        rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
        exact ⟨localSocle_le_maximalIdeal hNR x.2.1, x.2.2⟩⟩ := rfl

/-- Range of `socleAssociateClassToVertex` equals `socleAssociateVertices R`. -/
theorem range_socleAssociateClassToVertex (hNR : ¬ IsReduced R) :
    Set.range (socleAssociateClassToVertex hNR) =
      {v : AssociateVertex R | ∃ s : Ring.nonZeroZeroDivisors R,
        s.1 ∈ localSocle R ∧ v = toAssociateVertex R s} := by
  ext v
  refine ⟨?_, fun ⟨s, hs_soc, hv⟩ ↦ ⟨toSocleAssociateClass R ⟨s.1, hs_soc, s.2.1⟩, hv.symm⟩⟩
  rintro ⟨c, rfl⟩
  induction c using SocleAssociateClass.ind with | mk x =>
  exact ⟨⟨x.1, by
    rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
    exact ⟨localSocle_le_maximalIdeal hNR x.2.1, x.2.2⟩⟩, x.2.1, rfl⟩

/-- Over a non-reduced Artinian local ring `R`, `ENat.card (socleAssociateVertices R)` equals
`socleOrbitCard R`. -/
theorem enatCard_socleAssociateVertices (hNR : ¬ IsReduced R) :
    ENat.card (socleAssociateVertices R) = socleOrbitCard R := by
  rw [socleAssociateVertices_def, ← range_socleAssociateClassToVertex hNR, socleOrbitCard_def]
  exact ENat.card_congr (Equiv.ofInjective _ (socleAssociateClassToVertex hNR).injective).symm

/-- Every commutative Artinian local ring has `1 ≤ socleOrbitCard R`. -/
theorem socleOrbitCard_pos : 1 ≤ socleOrbitCard R := by
  rw [socleOrbitCard_def, ENat.one_le_card_iff_nonempty]
  obtain ⟨s, hs, hs0⟩ := exists_mem_localSocle_ne_zero (R := R)
  exact ⟨toSocleAssociateClass R ⟨s, hs, hs0⟩⟩

/-- Over a non-Gorenstein commutative Artinian local ring `R`, `3 ≤ socleOrbitCard R`. -/
theorem three_le_socleOrbitCard_of_not_isGorensteinArtin
    (hG : ¬ IsLocalRing.IsGorensteinArtin R) : 3 ≤ socleOrbitCard R := by
  rw [isGorensteinArtin_iff_finrank_localSocle_eq_one] at hG
  have hpos : 1 ≤ Module.finrank (IsLocalRing.ResidueField R) (localSocle R) := by
    have h1 : (1 : ℕ∞) ≤ Module.length R (localSocle R) := Ideal.one_le_length_socle_maximalIdeal
    rwa [length_eq_finrank_localSocle, Nat.one_le_cast] at h1
  have hgt1 : 1 < Module.finrank (IsLocalRing.ResidueField R) (localSocle R) := by omega
  obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := R)
  let u : localSocle R := ⟨s, hs_soc⟩
  have hu_ne : u ≠ 0 := fun h ↦ hs_ne (congrArg Subtype.val h)
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (R := IsLocalRing.ResidueField R) (M := localSocle R) hgt1 hu_ne
  have hv1_ne : v.1 ≠ 0 := fun h ↦ huv.ne_zero (1 : Fin 2) (Subtype.ext h)
  have huv1_ne : (u + v).1 ≠ 0 := fun h ↦ by
    have hrel :
        (1 : IsLocalRing.ResidueField R) • u + (1 : IsLocalRing.ResidueField R) • v = 0 := by
      simpa using Subtype.ext h
    exact one_ne_zero ((LinearIndependent.pair_iff.mp huv 1 1 hrel).1)
  let xu : NonZeroLocalSocle R := ⟨u.1, u.2, hs_ne⟩
  let xv : NonZeroLocalSocle R := ⟨v.1, v.2, hv1_ne⟩
  let xuv : NonZeroLocalSocle R := ⟨(u + v).1, (u + v).2, huv1_ne⟩
  have hsmul : ∀ {a b : localSocle R}, Associated a.1 b.1 →
      ∃ c : IsLocalRing.ResidueField R, c • a = b := fun {a b} hab ↦ by
    have hmem : b.1 ∈ associateClass R a.1 := hab
    rw [associateClass_eq_residueField_units_smul a.2] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, Subtype.ext hc⟩
  have hnot_uv : ¬ Associated xu.1 xv.1 := fun h ↦ by
    obtain ⟨c, hc⟩ := hsmul (a := u) (b := v) h
    have hrel : c • u + (-1 : IsLocalRing.ResidueField R) • v = 0 := by
      rw [neg_one_smul, hc, add_neg_cancel]
    exact neg_ne_zero.mpr one_ne_zero ((LinearIndependent.pair_iff.mp huv c (-1) hrel).2)
  have hnot_u_uv : ¬ Associated xu.1 xuv.1 := fun h ↦ by
    obtain ⟨c, hc⟩ := hsmul (a := u) (b := u + v) h
    have hrel : (c - 1) • u + (-1 : IsLocalRing.ResidueField R) • v = 0 := by
      rw [sub_smul, one_smul, neg_one_smul, hc]; abel
    exact neg_ne_zero.mpr one_ne_zero ((LinearIndependent.pair_iff.mp huv (c - 1) (-1) hrel).2)
  have hnot_v_uv : ¬ Associated xv.1 xuv.1 := fun h ↦ by
    obtain ⟨c, hc⟩ := hsmul (a := v) (b := u + v) h
    have hrel : (-1 : IsLocalRing.ResidueField R) • u + (c - 1) • v = 0 := by
      rw [sub_smul, one_smul, neg_one_smul, hc]; abel
    exact neg_ne_zero.mpr one_ne_zero ((LinearIndependent.pair_iff.mp huv (-1) (c - 1) hrel).1)
  let f : Fin 3 → SocleAssociateClass R
    | 0 => toSocleAssociateClass R xu
    | 1 => toSocleAssociateClass R xv
    | 2 => toSocleAssociateClass R xuv
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hnot_uv (toSocleAssociateClass_eq_iff.mp hij))
    · exact False.elim (hnot_u_uv (toSocleAssociateClass_eq_iff.mp hij))
    · exact False.elim (hnot_uv (toSocleAssociateClass_eq_iff.mp hij).symm)
    · rfl
    · exact False.elim (hnot_v_uv (toSocleAssociateClass_eq_iff.mp hij))
    · exact False.elim (hnot_u_uv (toSocleAssociateClass_eq_iff.mp hij).symm)
    · exact False.elim (hnot_v_uv (toSocleAssociateClass_eq_iff.mp hij).symm)
    · rfl
  simpa [socleOrbitCard_def] using ENat.card_le_card_of_injective hf

/-- Over a non-Gorenstein Artinian local ring `R`, `3 ≤ socleOrbitCard R`. -/
theorem three_le_socleOrbitCard_of_not_isArtinianGorenstein (hG : ¬ IsArtinianGorenstein R) :
    3 ≤ socleOrbitCard R :=
  three_le_socleOrbitCard_of_not_isGorensteinArtin (mt isArtinianGorenstein_local_iff.mpr hG)

/-- Over an Artinian local ring `R`, `socleOrbitCard R = 1` iff `R` is Gorenstein Artinian. -/
theorem socleOrbitCard_eq_one_iff :
    socleOrbitCard R = 1 ↔ IsLocalRing.IsGorensteinArtin R := by
  refine ⟨fun h1 ↦ by_contra fun hG ↦ ?_, fun hG ↦ ?_⟩
  · have h3 := three_le_socleOrbitCard_of_not_isGorensteinArtin hG
    rw [h1] at h3; exact absurd h3 (by decide)
  · rw [isGorensteinArtin_iff_finrank_localSocle_eq_one] at hG
    obtain ⟨v, _, hv_span⟩ := finrank_eq_one_iff'.mp hG
    have hassoc : ∀ x : NonZeroLocalSocle R, Associated v.1 x.1 := fun x ↦ by
      obtain ⟨a, ha⟩ := hv_span ⟨x.1, x.2.1⟩
      have ha0 : a ≠ 0 := by
        rintro rfl; rw [zero_smul] at ha; exact x.2.2 (congrArg Subtype.val ha.symm)
      rw [← mem_associateClass_iff, associateClass_eq_residueField_units_smul v.2]
      exact ⟨Units.mk0 a ha0, congrArg Subtype.val ha⟩
    have _ : Subsingleton (SocleAssociateClass R) := ⟨by
      intro c₁ c₂
      induction c₁ using SocleAssociateClass.ind with | mk x =>
      induction c₂ using SocleAssociateClass.ind with | mk y =>
      exact toSocleAssociateClass_eq_iff.mpr ((hassoc x).symm.trans (hassoc y))⟩
    exact le_antisymm (by rw [socleOrbitCard_def]; exact ENat.card_le_one) socleOrbitCard_pos

/-- Over an Artinian local ring `R`, `socleOrbitCard R = 1` iff `IsArtinianGorenstein R`. -/
theorem socleOrbitCard_eq_one_iff_isArtinianGorenstein :
    socleOrbitCard R = 1 ↔ IsArtinianGorenstein R :=
  socleOrbitCard_eq_one_iff.trans isArtinianGorenstein_local_iff.symm

/-- Over a non-reduced Artinian local ring `R`, `1 ≤ ENat.card (socleAssociateVertices R)`. -/
theorem one_le_enatCard_socleAssociateVertices (hNR : ¬ IsReduced R) :
    1 ≤ ENat.card (socleAssociateVertices R) := by
  rw [enatCard_socleAssociateVertices hNR]; exact socleOrbitCard_pos

/-- Over a non-reduced Artinian local ring `R`, `ENat.card (socleAssociateVertices R) = 1` iff
`IsLocalRing.IsGorensteinArtin R`. -/
theorem enatCard_socleAssociateVertices_eq_one_iff (hNR : ¬ IsReduced R) :
    ENat.card (socleAssociateVertices R) = 1 ↔ IsLocalRing.IsGorensteinArtin R := by
  rw [enatCard_socleAssociateVertices hNR, socleOrbitCard_eq_one_iff]

/-- Over a non-reduced Artinian local ring `R`, `ENat.card (socleAssociateVertices R) = 1` iff
`IsArtinianGorenstein R`. -/
theorem enatCard_socleAssociateVertices_eq_one_iff_isArtinianGorenstein (hNR : ¬ IsReduced R) :
    ENat.card (socleAssociateVertices R) = 1 ↔ IsArtinianGorenstein R := by
  rw [enatCard_socleAssociateVertices hNR, socleOrbitCard_eq_one_iff_isArtinianGorenstein]

/-- Over a non-Gorenstein Artinian local ring `R`, `3 ≤ ENat.card (socleAssociateVertices R)`. -/
theorem three_le_enatCard_socleAssociateVertices_of_not_isGorensteinArtin
    (hG : ¬ IsLocalRing.IsGorensteinArtin R) :
    3 ≤ ENat.card (socleAssociateVertices R) := by
  have hNR : ¬ IsReduced R := fun hR ↦
    hG (IsLocalRing.isGorensteinArtin_of_isField R (isField_iff_isReduced.mpr hR))
  rw [enatCard_socleAssociateVertices hNR]
  exact three_le_socleOrbitCard_of_not_isGorensteinArtin hG

end SocleOrbitsArtinianLocal

/-! ### 2. Square-Zero Non-Gorenstein Counterexample $\mathbb{Z}_2[x, y] / (x^2, x y, y^2)$ -/

section BasicNonGorensteinExample

/-- Homogeneous quadratic ideal $(X_0^2, X_0 X_1, X_1^2)$ in `MvPolynomial (Fin 2) (ZMod 2)`. -/
noncomputable def BasicNonGorensteinIdeal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span {(MvPolynomial.X 0) ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, (MvPolynomial.X 1) ^ 2}

theorem basicNonGorensteinIdeal_def :
    BasicNonGorensteinIdeal =
      Ideal.span {(MvPolynomial.X (R := ZMod 2) 0) ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, (MvPolynomial.X 1) ^ 2} := rfl

/-- The Artinian local non-Gorenstein ring $\mathbb{Z}_2[x, y] / (x^2, x y, y^2)$. -/
abbrev BasicNonGorensteinRing : Type :=
  MvPolynomial (Fin 2) (ZMod 2) ⧸ BasicNonGorensteinIdeal

theorem basicNonGorensteinRing_def :
    BasicNonGorensteinRing = (MvPolynomial (Fin 2) (ZMod 2) ⧸ BasicNonGorensteinIdeal) := rfl

/-- Residue class $\bar{x}$ of $X_0$ in `BasicNonGorensteinRing`. -/
noncomputable def basicNonGorensteinX : BasicNonGorensteinRing :=
  Ideal.Quotient.mk BasicNonGorensteinIdeal (MvPolynomial.X 0)

theorem basicNonGorensteinX_def :
    basicNonGorensteinX = Ideal.Quotient.mk BasicNonGorensteinIdeal (MvPolynomial.X 0) := rfl

/-- Residue class $\bar{y}$ of $X_1$ in `BasicNonGorensteinRing`. -/
noncomputable def basicNonGorensteinY : BasicNonGorensteinRing :=
  Ideal.Quotient.mk BasicNonGorensteinIdeal (MvPolynomial.X 1)

theorem basicNonGorensteinY_def :
    basicNonGorensteinY = Ideal.Quotient.mk BasicNonGorensteinIdeal (MvPolynomial.X 1) := rfl

private lemma basicNonGorensteinX_sq : basicNonGorensteinX ^ 2 = 0 := by
  rw [basicNonGorensteinX_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)
private lemma basicNonGorensteinX_mul_Y : basicNonGorensteinX * basicNonGorensteinY = 0 := by
  rw [basicNonGorensteinX_def, basicNonGorensteinY_def, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)
private lemma basicNonGorensteinY_sq : basicNonGorensteinY ^ 2 = 0 := by
  rw [basicNonGorensteinY_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- Evaluation homomorphism sending $X_0, X_1$ to $(0, (1, 0))$ and $(0, (0, 1))$ in
`TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)`. -/
noncomputable def basicNonGorensteinEvalHom :
    MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) :=
  MvPolynomial.aeval
    ![TrivSqZeroExt.inr (R := ZMod 2) (M := ZMod 2 × ZMod 2) (1, 0), TrivSqZeroExt.inr (0, 1)]

private lemma basicNonGorensteinEvalHom_eq_zero_of_mem :
    ∀ p ∈ BasicNonGorensteinIdeal, basicNonGorensteinEvalHom p = 0 := by
  have hle : BasicNonGorensteinIdeal ≤ RingHom.ker basicNonGorensteinEvalHom.toRingHom := by
    rw [basicNonGorensteinIdeal_def, Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · change basicNonGorensteinEvalHom (MvPolynomial.X 0 ^ 2) = 0
      simp [basicNonGorensteinEvalHom, sq]
    · change basicNonGorensteinEvalHom (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
      simp [basicNonGorensteinEvalHom]
    · change basicNonGorensteinEvalHom (MvPolynomial.X 1 ^ 2) = 0
      simp [basicNonGorensteinEvalHom, sq]
  exact fun p hp ↦ RingHom.mem_ker.mp (hle hp)

private lemma basicNonGorenstein_linear_decomp (q : BasicNonGorensteinRing) :
    ∃ c a b : ZMod 2,
      q = algebraMap (ZMod 2) BasicNonGorensteinRing c +
        a • basicNonGorensteinX + b • basicNonGorensteinY := by
  have hxx : basicNonGorensteinX * basicNonGorensteinX = 0 := by
    simpa [sq] using basicNonGorensteinX_sq
  have hyy : basicNonGorensteinY * basicNonGorensteinY = 0 := by
    simpa [sq] using basicNonGorensteinY_sq
  have hyx : basicNonGorensteinY * basicNonGorensteinX = 0 := by
    rw [mul_comm, basicNonGorensteinX_mul_Y]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨c, 0, 0, by simp; rfl⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨c₁, a₁, b₁, h₁⟩ := ih₁
    obtain ⟨c₂, a₂, b₂, h₂⟩ := ih₂
    exact ⟨c₁ + c₂, a₁ + a₂, b₁ + b₂, by rw [map_add, h₁, h₂, map_add, add_smul, add_smul]; abel⟩
  | mul_X p' i ih =>
    obtain ⟨c, a, b, hp'⟩ := ih
    fin_cases i
    · refine ⟨0, c, 0, ?_⟩
      change Ideal.Quotient.mk BasicNonGorensteinIdeal p' * basicNonGorensteinX = _
      rw [hp', add_mul, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, hxx, smul_zero, smul_mul_assoc, hyx, smul_zero]; simp
    · refine ⟨0, 0, c, ?_⟩
      change Ideal.Quotient.mk BasicNonGorensteinIdeal p' * basicNonGorensteinY = _
      rw [hp', add_mul, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, basicNonGorensteinX_mul_Y, smul_zero, smul_mul_assoc, hyy, smul_zero]; simp

/-- Canonical `ZMod 2`-algebra isomorphism identifying `BasicNonGorensteinRing` with
`TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)`. -/
noncomputable def basicNonGorensteinAlgEquiv :
    BasicNonGorensteinRing ≃ₐ[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ BasicNonGorensteinIdeal basicNonGorensteinEvalHom
      (by exact basicNonGorensteinEvalHom_eq_zero_of_mem))
    (by
      let φ := Ideal.Quotient.liftₐ BasicNonGorensteinIdeal basicNonGorensteinEvalHom
        basicNonGorensteinEvalHom_eq_zero_of_mem
      have hφX : φ basicNonGorensteinX = TrivSqZeroExt.inr (1, 0) := by
        change basicNonGorensteinEvalHom (MvPolynomial.X 0) = _
        simp [basicNonGorensteinEvalHom]
      have hφY : φ basicNonGorensteinY = TrivSqZeroExt.inr (0, 1) := by
        change basicNonGorensteinEvalHom (MvPolynomial.X 1) = _
        simp [basicNonGorensteinEvalHom]
      let ψ : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) → BasicNonGorensteinRing := fun z ↦
        algebraMap (ZMod 2) BasicNonGorensteinRing z.fst +
          z.snd.1 • basicNonGorensteinX + z.snd.2 • basicNonGorensteinY
      have hright : Function.RightInverse ψ φ := fun z ↦ by
        simp only [ψ, map_add, map_smul, map_one, hφX, hφY, Algebra.algebraMap_eq_smul_one]
        ext <;> simp
      have hleft : Function.LeftInverse ψ φ := fun q ↦ by
        obtain ⟨c, a, b, rfl⟩ := basicNonGorenstein_linear_decomp q
        simp [ψ, map_add, map_smul, hφX, hφY, Algebra.algebraMap_eq_smul_one]
      exact ⟨hleft.injective, hright.surjective⟩)

/-- `ZMod 2`-linear equivalence `BasicNonGorensteinRing ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2` in the
monomial basis $\{1, \bar{x}, \bar{y}\}$. -/
noncomputable def basicNonGorensteinLinearEquiv :
    BasicNonGorensteinRing ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2 where
  toFun q := ((basicNonGorensteinAlgEquiv q).fst,
    (basicNonGorensteinAlgEquiv q).snd.1, (basicNonGorensteinAlgEquiv q).snd.2)
  invFun t :=
    basicNonGorensteinAlgEquiv.symm (TrivSqZeroExt.inl t.1 + TrivSqZeroExt.inr (t.2.1, t.2.2))
  map_add' _ _ := by simp [map_add]; rfl
  map_smul' _ _ := by simp [map_smul]; rfl
  left_inv q := by
    apply basicNonGorensteinAlgEquiv.injective
    rw [basicNonGorensteinAlgEquiv.apply_symm_apply]; ext <;> simp
  right_inv := fun ⟨_, _, _⟩ ↦ by simp

/-- `BasicNonGorensteinRing` is a finite ring of cardinality `8`. -/
noncomputable scoped instance instFintypeBasicNonGorensteinRing : Fintype BasicNonGorensteinRing :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) basicNonGorensteinLinearEquiv.symm.toEquiv

@[simp] private lemma basicNonGorensteinAlgEquiv_X :
    basicNonGorensteinAlgEquiv basicNonGorensteinX = TrivSqZeroExt.inr (1, 0) := by
  change basicNonGorensteinEvalHom (MvPolynomial.X 0) = _
  simp [basicNonGorensteinEvalHom]

@[simp] private lemma basicNonGorensteinAlgEquiv_Y :
    basicNonGorensteinAlgEquiv basicNonGorensteinY = TrivSqZeroExt.inr (0, 1) := by
  change basicNonGorensteinEvalHom (MvPolynomial.X 1) = _
  simp [basicNonGorensteinEvalHom]

/-- `BasicNonGorensteinRing` is a local ring. -/
scoped instance instIsLocalRingBasicNonGorensteinRing : IsLocalRing BasicNonGorensteinRing :=
  basicNonGorensteinAlgEquiv.toRingEquiv.symm.isLocalRing

/-- Explicit theorem form of `instIsLocalRingBasicNonGorensteinRing`. -/
theorem isLocalRing_basicNonGorensteinRing : IsLocalRing BasicNonGorensteinRing := inferInstance

/-- `BasicNonGorensteinRing` is an Artinian ring. -/
scoped instance instIsArtinianRingBasicNonGorensteinRing :
    IsArtinianRing BasicNonGorensteinRing :=
  IsArtinianRing.of_finite (ZMod 2) BasicNonGorensteinRing

/-- Explicit theorem form of `instIsArtinianRingBasicNonGorensteinRing`. -/
theorem isArtinianRing_basicNonGorensteinRing : IsArtinianRing BasicNonGorensteinRing :=
  inferInstance

private lemma mem_maximalIdeal_basicNonGorensteinRing_iff {q : BasicNonGorensteinRing} :
    q ∈ IsLocalRing.maximalIdeal BasicNonGorensteinRing ↔
      (basicNonGorensteinAlgEquiv q).fst = 0 := by
  rw [← RingEquiv.mem_maximalIdeal_iff basicNonGorensteinAlgEquiv.toRingEquiv]
  exact TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero

/-- `BasicNonGorensteinRing` is not reduced. -/
theorem not_isReduced_basicNonGorensteinRing : ¬ IsReduced BasicNonGorensteinRing := by
  intro hR
  have hx0 : basicNonGorensteinX = 0 :=
    IsReduced.eq_zero basicNonGorensteinX ⟨2, basicNonGorensteinX_sq⟩
  simpa using congrArg (fun q ↦ (basicNonGorensteinAlgEquiv q).snd.1) hx0

/-- In `BasicNonGorensteinRing`, `𝔪^2 = ⊥`. -/
theorem maximalIdeal_sq_basicNonGorensteinRing :
    IsLocalRing.maximalIdeal BasicNonGorensteinRing ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Submodule.mul_le]
  intro u hu v hv
  rw [Ideal.mem_bot]
  apply basicNonGorensteinAlgEquiv.injective
  rw [map_mul, map_zero]
  have hu0 := mem_maximalIdeal_basicNonGorensteinRing_iff.mp hu
  have hv0 := mem_maximalIdeal_basicNonGorensteinRing_iff.mp hv
  ext <;> simp [hu0, hv0]

/-- In `BasicNonGorensteinRing`, `localSocle = 𝔪`. -/
theorem localSocle_basicNonGorensteinRing :
    localSocle BasicNonGorensteinRing = IsLocalRing.maximalIdeal BasicNonGorensteinRing := by
  refine le_antisymm (localSocle_le_maximalIdeal not_isReduced_basicNonGorensteinRing) fun x hx ↦ ?_
  rw [mem_localSocle_iff]
  intro m hm
  have hmem : m * x ∈ IsLocalRing.maximalIdeal BasicNonGorensteinRing ^ 2 := by
    rw [sq]; exact Submodule.mul_mem_mul hm hx
  rwa [maximalIdeal_sq_basicNonGorensteinRing, Ideal.mem_bot] at hmem

/-- The socle of `BasicNonGorensteinRing` has dimension `2` over its residue field. -/
theorem finrank_localSocle_basicNonGorensteinRing :
    Module.finrank (IsLocalRing.ResidueField BasicNonGorensteinRing)
      (localSocle BasicNonGorensteinRing) = 2 := by
  have hlen : Module.length BasicNonGorensteinRing (localSocle BasicNonGorensteinRing) = 2 := by
    rw [localSocle_def,
      RingEquiv.length_socle_maximalIdeal_eq basicNonGorensteinAlgEquiv.toRingEquiv,
      TrivSqZeroExt.length_socle_maximalIdeal_prod_self (ZMod 2)]
  rw [length_eq_finrank_localSocle] at hlen
  exact_mod_cast hlen

/-- `BasicNonGorensteinRing` is not Gorenstein Artinian (`¬ IsLocalRing.IsGorensteinArtin`). -/
theorem not_isGorensteinArtin_basicNonGorensteinRing :
    ¬ IsLocalRing.IsGorensteinArtin BasicNonGorensteinRing := by
  rw [isGorensteinArtin_iff_finrank_localSocle_eq_one, finrank_localSocle_basicNonGorensteinRing]
  decide

/-- `BasicNonGorensteinRing` is not Artinian Gorenstein (`¬ IsArtinianGorenstein`). -/
theorem not_isArtinianGorenstein_basicNonGorensteinRing :
    ¬ IsArtinianGorenstein BasicNonGorensteinRing :=
  mt isArtinianGorenstein_local_iff.mp not_isGorensteinArtin_basicNonGorensteinRing

/-- `CompressedVertex BasicNonGorensteinRing` has extended cardinality `1`. -/
theorem enatCard_compressedVertex_basicNonGorensteinRing :
    ENat.card (CompressedVertex BasicNonGorensteinRing) = 1 := by
  have _ : Nonempty (Ring.nonZeroZeroDivisors BasicNonGorensteinRing) :=
    (nonempty_nonZeroZeroDivisors_of_not_isReduced not_isReduced_basicNonGorensteinRing).to_subtype
  have _ : Subsingleton (CompressedVertex BasicNonGorensteinRing) := ⟨by
    intro u v
    induction u using CompressedVertex.ind with | mk x =>
    induction v using CompressedVertex.ind with | mk y =>
    rw [toCompressedVertex_eq_iff, elemAnnihilator_def, elemAnnihilator_def]
    have hx_m : x.1 ∈ localSocle BasicNonGorensteinRing := by
      rw [localSocle_basicNonGorensteinRing]
      exact (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset x.2).1
    have hy_m : y.1 ∈ localSocle BasicNonGorensteinRing := by
      rw [localSocle_basicNonGorensteinRing]
      exact (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset y.2).1
    rw [annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hx_m, x.2.1⟩,
      annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hy_m, y.2.1⟩]⟩
  exact le_antisymm ENat.card_le_one (ENat.one_le_card_iff_nonempty _ |>.mpr inferInstance)

/-- `CompressedVertex BasicNonGorensteinRing` has `Nat.card` equal to `1`. -/
theorem natCard_compressedVertex_basicNonGorensteinRing :
    Nat.card (CompressedVertex BasicNonGorensteinRing) = 1 := by
  rw [← ENat.toNat_card, enatCard_compressedVertex_basicNonGorensteinRing]; rfl

/-- Enumeration of the three nonzero zero divisors $\bar{x}, \bar{y}, \overline{x + y}$ of
`BasicNonGorensteinRing`. -/
noncomputable def basicNonGorensteinZds :
    Fin 3 → Ring.nonZeroZeroDivisors BasicNonGorensteinRing
  | 0 => ⟨basicNonGorensteinX, by
      rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
      refine ⟨mem_maximalIdeal_basicNonGorensteinRing_iff.mpr (by simp), fun h ↦ ?_⟩
      simpa using congrArg (fun q ↦ (basicNonGorensteinAlgEquiv q).snd.1) h⟩
  | 1 => ⟨basicNonGorensteinY, by
      rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
      refine ⟨mem_maximalIdeal_basicNonGorensteinRing_iff.mpr (by simp), fun h ↦ ?_⟩
      simpa using congrArg (fun q ↦ (basicNonGorensteinAlgEquiv q).snd.2) h⟩
  | 2 => ⟨basicNonGorensteinX + basicNonGorensteinY, by
      rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]
      refine ⟨Ideal.add_mem _ (mem_maximalIdeal_basicNonGorensteinRing_iff.mpr (by simp))
        (mem_maximalIdeal_basicNonGorensteinRing_iff.mpr (by simp)), fun h ↦ ?_⟩
      simpa [map_add] using congrArg (fun q ↦ (basicNonGorensteinAlgEquiv q).snd.1) h⟩

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact False.elim (hc rfl)
  · rfl

private lemma associated_eq_on_maximalIdeal_basicNonGorenstein {x y : BasicNonGorensteinRing}
    (hx : x ∈ IsLocalRing.maximalIdeal BasicNonGorensteinRing) (hy : Associated x y) : x = y := by
  obtain ⟨u, rfl⟩ := hy
  have hu_nu : (u : BasicNonGorensteinRing) ∉ IsLocalRing.maximalIdeal BasicNonGorensteinRing :=
    fun hm ↦ mem_maximalIdeal_iff_not_isUnit.mp hm u.isUnit
  have hu_fst : (basicNonGorensteinAlgEquiv (u : BasicNonGorensteinRing)).fst = 1 :=
    zmod_two_eq_one_of_ne_zero (mt mem_maximalIdeal_basicNonGorensteinRing_iff.mpr hu_nu)
  have hx_fst : (basicNonGorensteinAlgEquiv x).fst = 0 :=
    mem_maximalIdeal_basicNonGorensteinRing_iff.mp hx
  apply basicNonGorensteinAlgEquiv.injective
  rw [map_mul]; ext <;> simp [hx_fst, hu_fst]

private lemma basicNonGorensteinZds_surjective : Function.Surjective basicNonGorensteinZds := by
  intro z
  have hz_m : z.1 ∈ IsLocalRing.maximalIdeal BasicNonGorensteinRing :=
    (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset z.2).1
  have hz_fst : (basicNonGorensteinAlgEquiv z.1).fst = 0 :=
    mem_maximalIdeal_basicNonGorensteinRing_iff.mp hz_m
  have hdich : ∀ p : ZMod 2 × ZMod 2, p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
    decide
  rcases hdich (basicNonGorensteinAlgEquiv z.1).snd with h00 | h10 | h01 | h11
  · exfalso
    refine z.2.1 (basicNonGorensteinAlgEquiv.injective ?_)
    ext
    · simpa using hz_fst
    · simpa using congrArg Prod.fst h00
    · simpa using congrArg Prod.snd h00
  · refine ⟨0, Subtype.ext (basicNonGorensteinAlgEquiv.injective ?_)⟩
    ext
    · simpa [basicNonGorensteinZds] using hz_fst.symm
    · simpa [basicNonGorensteinZds] using (congrArg Prod.fst h10).symm
    · simpa [basicNonGorensteinZds] using (congrArg Prod.snd h10).symm
  · refine ⟨1, Subtype.ext (basicNonGorensteinAlgEquiv.injective ?_)⟩
    ext
    · simpa [basicNonGorensteinZds] using hz_fst.symm
    · simpa [basicNonGorensteinZds] using (congrArg Prod.fst h01).symm
    · simpa [basicNonGorensteinZds] using (congrArg Prod.snd h01).symm
  · refine ⟨2, Subtype.ext (basicNonGorensteinAlgEquiv.injective ?_)⟩
    ext
    · simpa [basicNonGorensteinZds, map_add] using hz_fst.symm
    · simpa [basicNonGorensteinZds, map_add] using (congrArg Prod.fst h11).symm
    · simpa [basicNonGorensteinZds, map_add] using (congrArg Prod.snd h11).symm

private lemma basicNonGorensteinZds_injective : Function.Injective basicNonGorensteinZds := by
  intro i j hij
  have heq := congrArg (fun z ↦ (basicNonGorensteinAlgEquiv z.1).snd) hij
  fin_cases i <;> fin_cases j <;> simp [basicNonGorensteinZds, map_add] at heq ⊢

/-- Bijection `Fin 3 ≃ AssociateVertex BasicNonGorensteinRing` sending `0, 1, 2` to
$[\bar{x}]_A, [\bar{y}]_A, [\overline{x + y}]_A$. -/
noncomputable def basicNonGorensteinAssociateEquiv :
    Fin 3 ≃ AssociateVertex BasicNonGorensteinRing :=
  Equiv.ofBijective
    (fun i ↦ toAssociateVertex BasicNonGorensteinRing (basicNonGorensteinZds i))
    (by
      refine ⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩
      · rw [toAssociateVertex_eq_iff] at hij
        have hi_m : (basicNonGorensteinZds i).1 ∈
            IsLocalRing.maximalIdeal BasicNonGorensteinRing :=
          (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset (basicNonGorensteinZds i).2).1
        exact basicNonGorensteinZds_injective
          (Subtype.ext (associated_eq_on_maximalIdeal_basicNonGorenstein hi_m hij))
      · induction v using AssociateVertex.ind with | mk z =>
        obtain ⟨i, rfl⟩ := basicNonGorensteinZds_surjective z
        exact ⟨i, rfl⟩)

/-- Explicit graph isomorphism $\Gamma_A(\mathbb{Z}_2[x, y] / (x^2, x y, y^2)) \simeq_g K_3$ whose
inverse maps $0, 1, 2$ to $[\bar{x}]_A, [\bar{y}]_A, [\overline{x + y}]_A$. -/
noncomputable def BasicNonGorensteinAssociateIso :
    associateClassGraph BasicNonGorensteinRing ≃g (⊤ : SimpleGraph (Fin 3)) :=
  { basicNonGorensteinAssociateEquiv.symm with
    map_rel_iff' := by
      intro u v
      obtain ⟨i, rfl⟩ := basicNonGorensteinAssociateEquiv.surjective u
      obtain ⟨j, rfl⟩ := basicNonGorensteinAssociateEquiv.surjective v
      rw [basicNonGorensteinAssociateEquiv.symm_apply_apply,
        basicNonGorensteinAssociateEquiv.symm_apply_apply]
      change i ≠ j ↔ (associateClassGraph BasicNonGorensteinRing).Adj
        (toAssociateVertex BasicNonGorensteinRing (basicNonGorensteinZds i))
        (toAssociateVertex BasicNonGorensteinRing (basicNonGorensteinZds j))
      have heq : ∀ k, toAssociateVertex BasicNonGorensteinRing (basicNonGorensteinZds k) =
          basicNonGorensteinAssociateEquiv k := fun _ ↦ rfl
      rw [associateClassGraph_adj_mk_iff_ne, heq i, heq j,
        basicNonGorensteinAssociateEquiv.injective.ne_iff]
      refine ⟨fun hne ↦ ⟨hne, ?_⟩, And.left⟩
      have hi_m : (basicNonGorensteinZds i).1 ∈ IsLocalRing.maximalIdeal BasicNonGorensteinRing :=
        (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset (basicNonGorensteinZds i).2).1
      have hj_m : (basicNonGorensteinZds j).1 ∈ IsLocalRing.maximalIdeal BasicNonGorensteinRing :=
        (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset (basicNonGorensteinZds j).2).1
      have hmem : (basicNonGorensteinZds i).1 * (basicNonGorensteinZds j).1 ∈
          IsLocalRing.maximalIdeal BasicNonGorensteinRing ^ 2 := by
        rw [sq]; exact Submodule.mul_mem_mul hi_m hj_m
      rwa [maximalIdeal_sq_basicNonGorensteinRing, Ideal.mem_bot] at hmem }

/-- `BasicNonGorensteinAssociateIso.symm` sends `i : Fin 3` to `[basicNonGorensteinZds i]_A`. -/
@[simp] theorem basicNonGorensteinAssociateIso_symm_apply (i : Fin 3) :
    BasicNonGorensteinAssociateIso.symm i =
      toAssociateVertex BasicNonGorensteinRing (basicNonGorensteinZds i) := rfl

/-- `BasicNonGorensteinAssociateIso.symm` maps `0, 1, 2` to $[\bar{x}]_A, [\bar{y}]_A,
[\overline{x + y}]_A$. -/
theorem basicNonGorensteinAssociateIso_symm_values :
    (∃ hx, BasicNonGorensteinAssociateIso.symm 0 =
      toAssociateVertex BasicNonGorensteinRing ⟨basicNonGorensteinX, hx⟩) ∧
    (∃ hy, BasicNonGorensteinAssociateIso.symm 1 =
      toAssociateVertex BasicNonGorensteinRing ⟨basicNonGorensteinY, hy⟩) ∧
    (∃ hxy, BasicNonGorensteinAssociateIso.symm 2 =
      toAssociateVertex BasicNonGorensteinRing ⟨basicNonGorensteinX + basicNonGorensteinY, hxy⟩) :=
  ⟨⟨(basicNonGorensteinZds 0).2, rfl⟩,
   ⟨(basicNonGorensteinZds 1).2, rfl⟩,
   ⟨(basicNonGorensteinZds 2).2, rfl⟩⟩

/-- In `BasicNonGorensteinRing`, the socle orbit cardinality $P(R)$ equals `3`. -/
theorem socleOrbitCard_basicNonGorensteinRing :
    socleOrbitCard BasicNonGorensteinRing = 3 := by
  have hbij : Function.Bijective
      (socleAssociateClassToVertex not_isReduced_basicNonGorensteinRing) := by
    refine ⟨(socleAssociateClassToVertex not_isReduced_basicNonGorensteinRing).injective,
      fun v ↦ ?_⟩
    rw [← Set.mem_range, range_socleAssociateClassToVertex]
    induction v using AssociateVertex.ind with | mk s =>
    refine ⟨s, ?_, rfl⟩
    rw [localSocle_basicNonGorensteinRing]
    exact (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset s.2).1
  rw [socleOrbitCard_def, ENat.card_congr (Equiv.ofBijective _ hbij),
    ENat.card_congr BasicNonGorensteinAssociateIso.toEquiv]
  simp

/-- The associate class graph and compressed zero-divisor graph of `BasicNonGorensteinRing` are not
isomorphic by any graph isomorphism. -/
theorem not_nonempty_associateClassGraph_iso_compressed_basicNonGorenstein :
    ¬ Nonempty (associateClassGraph BasicNonGorensteinRing ≃g
      compressedZeroDivisorGraph BasicNonGorensteinRing) := by
  rintro ⟨e⟩
  have hcard : ENat.card (AssociateVertex BasicNonGorensteinRing) =
      ENat.card (CompressedVertex BasicNonGorensteinRing) := ENat.card_congr e.toEquiv
  have hA : ENat.card (AssociateVertex BasicNonGorensteinRing) = 3 := by
    simpa using ENat.card_congr BasicNonGorensteinAssociateIso.toEquiv
  rw [hA, enatCard_compressedVertex_basicNonGorensteinRing] at hcard
  exact absurd hcard (by decide)

end BasicNonGorensteinExample

/-! ### 3. Natural Compression Characterization of Artinian Gorenstein Rings -/

section NaturalGorensteinCharacterization

/-- Kaplansky's local principal-ideal lemma: over any commutative local ring `R`, two elements
generate the same principal ideal if and only if they are unit associates. -/
theorem span_singleton_eq_span_singleton_iff_associated {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} :
    Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R) ↔ Associated a b := by
  constructor
  · intro h
    have ha : a ∈ Ideal.span ({b} : Set R) := h ▸ Ideal.subset_span (Set.mem_singleton a)
    have hb : b ∈ Ideal.span ({a} : Set R) := h.symm ▸ Ideal.subset_span (Set.mem_singleton b)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨s, hbs⟩ := Ideal.mem_span_singleton.mp hb
    by_cases hr : IsUnit r
    · exact Associated.symm ⟨hr.unit, rfl⟩
    · have hrm : r ∈ IsLocalRing.maximalIdeal R := mem_maximalIdeal_iff_not_isUnit.mpr hr
      have hsrm : s * r ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_left _ s hrm
      have hu : IsUnit (1 - s * r) := by
        by_contra hnu
        have hmem := mem_maximalIdeal_iff_not_isUnit.mpr hnu
        have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          simpa using Ideal.add_mem _ hmem hsrm
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      have hzero : b * (1 - s * r) = 0 := by
        calc b * (1 - s * r) = b - b * r * s := by ring
          _ = b - b := by rw [← hbs]
          _ = 0 := sub_self b
      have hb0 : b = 0 := hu.mul_left_eq_zero.mp hzero
      subst hb0; rw [zero_mul]
  · rintro ⟨u, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨↑u⁻¹, by simp [mul_assoc]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨u, rfl⟩

/-- Over a commutative Artinian local ring `R`, `IsLocalRing.IsGorensteinArtin R` holds if and only
if equal annihilators imply unit association for all `a, b : R`. -/
theorem isGorensteinArtin_iff_forall_annihilatorEquiv_iff_associated {R : Type*} [CommRing R]
    [IsLocalRing R] [IsArtinianRing R] :
    IsLocalRing.IsGorensteinArtin R ↔
      ∀ a b : R, AnnihilatorEquiv R a b ↔ Associated a b := by
  refine ⟨fun hG a b ↦ ⟨fun hab ↦ ?_, annihilatorEquiv_of_associated⟩, fun hEq ↦ ?_⟩
  · rw [annihilatorEquiv_iff, elemAnnihilator_def, elemAnnihilator_def] at hab
    have hbaer := isGorensteinArtin_iff_forall_annihilator_annihilator.mp hG
    have hspan : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R) := by
      rw [← hbaer (Ideal.span {a}), ← hbaer (Ideal.span {b}), hab]
    exact span_singleton_eq_span_singleton_iff_associated.mp hspan
  · rw [← socleOrbitCard_eq_one_iff]
    have _ : Subsingleton (SocleAssociateClass R) := ⟨by
      intro c₁ c₂
      induction c₁ using SocleAssociateClass.ind with | mk x =>
      induction c₂ using SocleAssociateClass.ind with | mk y =>
      have hx := annihilator_span_singleton_eq_maximalIdeal_iff.mpr x.2
      have hy := annihilator_span_singleton_eq_maximalIdeal_iff.mpr y.2
      have heq : AnnihilatorEquiv R x.1 y.1 := by
        rw [annihilatorEquiv_iff, elemAnnihilator_def, elemAnnihilator_def, hx, hy]
      exact toSocleAssociateClass_eq_iff.mpr ((hEq x.1 y.1).mp heq)⟩
    exact le_antisymm (by rw [socleOrbitCard_def]; exact ENat.card_le_one) socleOrbitCard_pos

private lemma forall_annihilatorEquiv_iff_associated_of_ringEquiv {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S) :
    (∀ a b : R, AnnihilatorEquiv R a b ↔ Associated a b) ↔
      (∀ x y : S, AnnihilatorEquiv S x y ↔ Associated x y) := by
  have hassoc : ∀ a b : R, Associated (e a) (e b) ↔ Associated a b := fun a b ↦
    ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, fun h ↦ h.map e.toMonoidHom⟩
  refine ⟨fun hR x y ↦ ?_, fun hS a b ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [annihilatorEquiv_iff, elemAnnihilator_map_eq_iff e, ← annihilatorEquiv_iff, hassoc, hR a b]
  · rw [annihilatorEquiv_iff, ← elemAnnihilator_map_eq_iff e, ← annihilatorEquiv_iff,
      ← hassoc, hS (e a) (e b)]

private lemma forall_annihilatorEquiv_iff_associated_pi {ι : Type*} {T : ι → Type*}
    [∀ i, CommRing (T i)] :
    (∀ a b : ∀ i, T i, AnnihilatorEquiv (∀ i, T i) a b ↔ Associated a b) ↔
      ∀ i, ∀ x y : T i, AnnihilatorEquiv (T i) x y ↔ Associated x y := by
  classical
  refine ⟨fun hPi i x y ↦ ⟨fun hxy ↦ ?_, annihilatorEquiv_of_associated⟩, fun hCoord a b ↦ ?_⟩
  · let a : ∀ j, T j := Function.update 0 i x
    let b : ∀ j, T j := Function.update 0 i y
    have hab : AnnihilatorEquiv (∀ j, T j) a b := by
      rw [annihilatorEquiv_pi_iff]
      intro j
      by_cases hji : j = i
      · subst hji; simpa [a, b] using hxy
      · simp [a, b, hji]
    simpa [a, b] using associated_pi_iff.mp ((hPi a b).mp hab) i
  · rw [annihilatorEquiv_pi_iff, associated_pi_iff]
    exact forall_congr' fun i ↦ hCoord i (a i) (b i)

/-- Over any commutative Artinian ring `R`, `IsArtinianGorenstein R` holds if and only if
`AnnihilatorEquiv R` and `Associated` coincide on all of `R`. -/
theorem isArtinianGorenstein_iff_forall_annihilatorEquiv_iff_associated {R : Type u} [CommRing R]
    [IsArtinianRing R] :
    IsArtinianGorenstein R ↔ ∀ a b : R, AnnihilatorEquiv R a b ↔ Associated a b := by
  rw [isArtinianGorenstein_iff_forall,
    forall_annihilatorEquiv_iff_associated_of_ringEquiv
      (artinianEquivPiLocalization R).toRingEquiv,
    forall_annihilatorEquiv_iff_associated_pi]
  exact forall_congr' fun _ ↦ isGorensteinArtin_iff_forall_annihilatorEquiv_iff_associated

/-- Over any commutative Artinian ring `R`, `AnnihilatorEquiv R` and `Associated` coincide on `R`
if and only if `associateToCompressed R` is a graph isomorphism. -/
theorem forall_annihilatorEquiv_iff_associated_iff_isGraphIso_associateToCompressed
    {R : Type*} [CommRing R] [IsArtinianRing R] :
    (∀ a b : R, AnnihilatorEquiv R a b ↔ Associated a b) ↔
      IsGraphIso (associateClassGraph R) (compressedZeroDivisorGraph R)
        (associateToCompressed R) := by
  rw [isGraphIso_associateToCompressed_iff_forall]
  refine ⟨fun h x y hxy ↦ (h x.1 y.1).mp (annihilatorEquiv_iff.mpr hxy),
    fun hZ a b ↦ ⟨fun hab ↦ ?_, annihilatorEquiv_of_associated⟩⟩
  rw [annihilatorEquiv_iff] at hab
  by_cases ha0 : a = 0
  · subst ha0
    rw [elemAnnihilator_zero] at hab
    have hb0 : b = 0 := elemAnnihilator_eq_top_iff.mp hab.symm
    subst hb0; exact Associated.refl 0
  · by_cases hau : IsUnit a
    · have ha_bot : elemAnnihilator R a = ⊥ := elemAnnihilator_of_isUnit hau
      have hb_mem : b ∈ annihilatorClass R 1 := by
        rw [annihilatorClass_one, Set.mem_ofPred_eq, ← hab, ha_bot]
      rw [annihilatorClass_one_of_isArtinianRing R, Set.mem_ofPred_eq] at hb_mem
      exact ⟨hau.unit⁻¹ * hb_mem.unit, by simp [← mul_assoc]⟩
    · have ha_ne_bot : elemAnnihilator R a ≠ ⊥ := fun hbot ↦ hau <| by
        have ha_mem : a ∈ annihilatorClass R 1 := by
          rw [annihilatorClass_one, Set.mem_ofPred_eq, hbot]
        rwa [annihilatorClass_one_of_isArtinianRing R, Set.mem_ofPred_eq] at ha_mem
      have ha_zds : a ∈ Ring.nonZeroZeroDivisors R := by
        rw [Ring.nonZeroZeroDivisors_eq_diff_zero]
        exact ⟨elemAnnihilator_ne_bot_iff.mp ha_ne_bot, ha0⟩
      have hb_zds : b ∈ Ring.nonZeroZeroDivisors R :=
        annihilatorClass_subset_nonZeroZeroDivisors ha_zds (mem_annihilatorClass_iff.mpr hab.symm)
      exact hZ ⟨a, ha_zds⟩ ⟨b, hb_zds⟩ hab

/-- Over any commutative Artinian ring `R`, `IsArtinianGorenstein R` holds if and only if the
natural comparison map `associateToCompressed R` is a graph isomorphism. -/
theorem isArtinianGorenstein_iff_isGraphIso_associateToCompressed {R : Type u} [CommRing R]
    [IsArtinianRing R] :
    IsArtinianGorenstein R ↔
      IsGraphIso (associateClassGraph R) (compressedZeroDivisorGraph R)
        (associateToCompressed R) :=
  isArtinianGorenstein_iff_forall_annihilatorEquiv_iff_associated.trans
    forall_annihilatorEquiv_iff_associated_iff_isGraphIso_associateToCompressed

/-- Three-way equivalence (`List.TFAE`) for a commutative Artinian ring `R` between:
(1) `IsArtinianGorenstein R`;
(2) coincidence of `AnnihilatorEquiv R` and `Associated` on `R`;
(3) `associateToCompressed R` being a graph isomorphism from $\Gamma_A(R)$ to $\Gamma_E(R)$. -/
theorem artinianGorenstein_nat_tfae (R : Type u) [CommRing R] [IsArtinianRing R] :
    List.TFAE
      [ IsArtinianGorenstein R,
        ∀ a b : R, AnnihilatorEquiv R a b ↔ Associated a b,
        IsGraphIso (associateClassGraph R) (compressedZeroDivisorGraph R)
          (associateToCompressed R) ] := by
  tfae_have 1 ↔ 2 := isArtinianGorenstein_iff_forall_annihilatorEquiv_iff_associated
  tfae_have 2 ↔ 3 := forall_annihilatorEquiv_iff_associated_iff_isGraphIso_associateToCompressed
  tfae_finish

end NaturalGorensteinCharacterization

/-! ### 4. Universal Vertices in Compressed Zero-Divisor Graphs of Artinian Local Rings -/

section LocalUniversalVertices

section LocalResults
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]

private lemma mem_zds_of_mem_maximalIdeal {m : R} (hm : m ∈ IsLocalRing.maximalIdeal R)
    (hm0 : m ≠ 0) : m ∈ Ring.nonZeroZeroDivisors R := by
  rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]; exact ⟨hm, hm0⟩

private lemma elim_compressedVertex_of_isReduced (hR : IsReduced R) {P : Prop}
    (u : CompressedVertex R) : P := by
  induction u using CompressedVertex.ind with | mk x =>
  have hx_m : x.1 ∈ IsLocalRing.maximalIdeal R :=
    (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset x.2).1
  rw [maximalIdeal_eq_bot_iff_isReduced.mpr hR, Ideal.mem_bot] at hx_m
  exact False.elim (x.2.1 hx_m)

/-- The canonical compressed vertex $[\mathrm{Soc}(R) \setminus \{0\}]_E$ of a non-reduced
commutative Artinian local ring `R`. -/
noncomputable def localSocleCompressedVertex (hNR : ¬ IsReduced R) : CompressedVertex R :=
  let hs := exists_mem_localSocle_ne_zero (R := R)
  toCompressedVertex R ⟨Classical.choose hs, by
    exact mem_zds_of_mem_maximalIdeal (localSocle_le_maximalIdeal hNR (Classical.choose_spec hs).1)
      (Classical.choose_spec hs).2⟩

theorem localSocleCompressedVertex_def (hNR : ¬ IsReduced R) :
    localSocleCompressedVertex hNR =
      (let hs := exists_mem_localSocle_ne_zero (R := R)
       toCompressedVertex R ⟨Classical.choose hs, by
         exact mem_zds_of_mem_maximalIdeal
           (localSocle_le_maximalIdeal hNR (Classical.choose_spec hs).1)
           (Classical.choose_spec hs).2⟩) := rfl

/-- The annihilator ideal of `localSocleCompressedVertex hNR` is `𝔪_R`. -/
@[simp, grind =] theorem compressedVertexAnnihilator_localSocleCompressedVertex
    (hNR : ¬ IsReduced R) :
    compressedVertexAnnihilator (localSocleCompressedVertex hNR) = IsLocalRing.maximalIdeal R := by
  rw [localSocleCompressedVertex_def, compressedVertexAnnihilator_mk, elemAnnihilator_def]
  exact annihilator_span_singleton_eq_maximalIdeal_iff.mpr
    (Classical.choose_spec (exists_mem_localSocle_ne_zero (R := R)))

/-- `x` maps to `localSocleCompressedVertex hNR` iff `x.1 ∈ localSocle R`. -/
@[simp, grind =] theorem toCompressedVertex_eq_localSocleCompressedVertex_iff (hNR : ¬ IsReduced R)
    {x : Ring.nonZeroZeroDivisors R} :
    toCompressedVertex R x = localSocleCompressedVertex hNR ↔ x.1 ∈ localSocle R := by
  rw [← (compressedVertexAnnihilator_injective R).eq_iff, compressedVertexAnnihilator_mk,
    compressedVertexAnnihilator_localSocleCompressedVertex hNR, elemAnnihilator_def,
    annihilator_span_singleton_eq_maximalIdeal_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, x.2.1⟩⟩

private lemma mem_universalVerts_iff {V : Type*} {G : SimpleGraph V} {u : V} :
    u ∈ G.universalVerts ↔ ∀ ⦃w : V⦄, u ≠ w → G.Adj u w := Iff.rfl

/-- `localSocleCompressedVertex hNR` is universal in `compressedZeroDivisorGraph R`. -/
theorem localSocleCompressedVertex_mem_universalVerts (hNR : ¬ IsReduced R) :
    localSocleCompressedVertex hNR ∈ (compressedZeroDivisorGraph R).universalVerts := by
  rw [mem_universalVerts_iff]
  intro w hne
  induction w using CompressedVertex.ind with | mk y =>
  obtain ⟨s, hs_eq⟩ := toCompressedVertex_surjective R (localSocleCompressedVertex hNR)
  rw [← hs_eq] at hne ⊢
  have hs_soc : s.1 ∈ localSocle R :=
    (toCompressedVertex_eq_localSocleCompressedVertex_iff hNR).mp hs_eq
  have hy_m : y.1 ∈ IsLocalRing.maximalIdeal R :=
    (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset y.2).1
  exact compressedZeroDivisorGraph_adj_mk_iff_ne.mpr
    ⟨hne, mem_localSocle_iff_mul_right.mp hs_soc y.1 hy_m⟩

/-- Over any Artinian local ring `R`, `(compressedZeroDivisorGraph R).ediam ≤ 2`. -/
theorem compressedZeroDivisorGraph_ediam_le_two_of_isLocalRing :
    (compressedZeroDivisorGraph R).ediam ≤ 2 := by
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  by_cases hR : IsReduced R
  · exact elim_compressedVertex_of_isReduced hR u
  · let s₀ := localSocleCompressedVertex hR
    have hs₀ := mem_universalVerts_iff.mp (localSocleCompressedVertex_mem_universalVerts hR)
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hus : u = s₀
      · subst hus
        exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hs₀ huv)).le.trans (by decide)
      · by_cases hvs : v = s₀
        · subst hvs
          exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hs₀ (Ne.symm hus)).symm).le.trans
            (by decide)
        · exact (SimpleGraph.Walk.cons ((hs₀ (Ne.symm hus)).symm)
            (.cons (hs₀ (Ne.symm hvs)) .nil)).edist_le

/-- Over any Artinian local ring `R`, `graphCore (compressedZeroDivisorGraph R) = Set.univ`. -/
theorem graphCore_compressedZeroDivisorGraph_of_isLocalRing :
    graphCore (compressedZeroDivisorGraph R) = Set.univ :=
  graphCore_eq_univ_of_ediam_le_two compressedZeroDivisorGraph_ediam_le_two_of_isLocalRing

/-- Over any Artinian local ring `R`, `coreDominatingSet (compressedZeroDivisorGraph R)` equals
`(compressedZeroDivisorGraph R).universalVerts`. -/
theorem coreDominatingSet_compressedZeroDivisorGraph_of_isLocalRing :
    coreDominatingSet (compressedZeroDivisorGraph R) =
      (compressedZeroDivisorGraph R).universalVerts :=
  coreDominatingSet_eq_universalVerts_of_graphCore_eq_univ
    graphCore_compressedZeroDivisorGraph_of_isLocalRing

/-- Over a non-reduced Artinian local ring `R`, if `u` is a universal vertex of
`compressedZeroDivisorGraph R` distinct from `localSocleCompressedVertex hNR`, then `u` and
`localSocleCompressedVertex hNR` are the only vertices of `compressedZeroDivisorGraph R`. -/
theorem univ_eq_pair_of_mem_universalVerts_ne_localSocle (hNR : ¬ IsReduced R)
    {u : CompressedVertex R} (hu : u ∈ (compressedZeroDivisorGraph R).universalVerts)
    (hne : u ≠ localSocleCompressedVertex hNR) :
    (Set.univ : Set (CompressedVertex R)) = {u, localSocleCompressedVertex hNR} := by
  rw [mem_universalVerts_iff] at hu
  induction u using CompressedVertex.ind with | mk x =>
  have hx_nsoc : x.1 ∉ localSocle R :=
    mt (toCompressedVertex_eq_localSocleCompressedVertex_iff hNR).mpr hne
  have hx_m : x.1 ∈ IsLocalRing.maximalIdeal R :=
    (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset x.2).1
  have hm_case : ∀ {m : R} (hm : m ∈ IsLocalRing.maximalIdeal R) (hm0 : m ≠ 0),
      elemAnnihilator R x.1 = elemAnnihilator R m ∨ x.1 * m = 0 := fun {m} hm hm0 ↦ by
    by_cases hmx : toCompressedVertex R x =
        toCompressedVertex R ⟨m, mem_zds_of_mem_maximalIdeal hm hm0⟩
    · rw [toCompressedVertex_eq_iff] at hmx; exact Or.inl hmx
    · exact Or.inr (compressedZeroDivisorGraph_adj_mk.mp (hu hmx)).2
  have hxx_ne : x.1 * x.1 ≠ 0 := fun hxx ↦ hx_nsoc <| by
    rw [mem_localSocle_iff]
    intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · rcases hm_case hm hm0 with hann | hxm
      · exact mem_elemAnnihilator_iff.mp (hann ▸ mem_elemAnnihilator_iff.mpr hxx)
      · exact mul_comm x.1 m ▸ hxm
  ext w
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  by_cases hwu : w = toCompressedVertex R x
  · exact Or.inl hwu
  · refine Or.inr ?_
    induction w using CompressedVertex.ind with | mk y =>
    rw [toCompressedVertex_eq_localSocleCompressedVertex_iff hNR, mem_localSocle_iff]
    have hxy0 : x.1 * y.1 = 0 := (compressedZeroDivisorGraph_adj_mk.mp (hu (Ne.symm hwu))).2
    have hy_m : y.1 ∈ IsLocalRing.maximalIdeal R :=
      (nonZeroZeroDivisors_eq_maximalIdeal_diff_zero.subset y.2).1
    have hmul_sum : x.1 * (x.1 + y.1) = x.1 * x.1 := by rw [mul_add, hxy0, add_zero]
    have hsum_ne0 : x.1 + y.1 ≠ 0 := fun h0 ↦ hxx_ne (hmul_sum ▸ by simp [h0])
    have hann_xpy : elemAnnihilator R x.1 = elemAnnihilator R (x.1 + y.1) :=
      (hm_case (Ideal.add_mem _ hx_m hy_m) hsum_ne0).resolve_right (hmul_sum ▸ hxx_ne)
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · rcases hm_case hz hz0 with hann_z | hxz0
      · exact mem_elemAnnihilator_iff.mp (hann_z ▸ mem_elemAnnihilator_iff.mpr hxy0)
      · have hxpyz : (x.1 + y.1) * z = 0 :=
          mem_elemAnnihilator_iff.mp (hann_xpy ▸ mem_elemAnnihilator_iff.mpr hxz0)
        rw [add_mul, hxz0, zero_add] at hxpyz
        exact mul_comm y.1 z ▸ hxpyz

private lemma finTwoInjective {α : Type*} {a b : α} (hne : a ≠ b) :
    Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hne hij)
  · exact False.elim (hne hij.symm)
  · rfl

private noncomputable def finTwoEquivOfPairUniv {α : Type*} {a b : α} (hne : a ≠ b)
    (huniv : (Set.univ : Set α) = {a, b}) : Fin 2 ≃ α :=
  Equiv.ofBijective ![a, b] ⟨finTwoInjective hne, fun x ↦ by
    rcases (huniv ▸ Set.mem_univ x : x ∈ ({a, b} : Set α)) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩⟩

/-- Under a second universal vertex `u ≠ localSocleCompressedVertex hNR`, `CompressedVertex R` is
finite. -/
theorem finite_compressedVertex_of_mem_universalVerts_ne_localSocle (hNR : ¬ IsReduced R)
    {u : CompressedVertex R} (hu : u ∈ (compressedZeroDivisorGraph R).universalVerts)
    (hne : u ≠ localSocleCompressedVertex hNR) : Finite (CompressedVertex R) :=
  Finite.of_equiv (Fin 2)
    (finTwoEquivOfPairUniv hne (univ_eq_pair_of_mem_universalVerts_ne_localSocle hNR hu hne))

/-- Under a second universal vertex `u ≠ localSocleCompressedVertex hNR`, `CompressedVertex R` has
extended cardinality `2`. -/
theorem enatCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle (hNR : ¬ IsReduced R)
    {u : CompressedVertex R} (hu : u ∈ (compressedZeroDivisorGraph R).universalVerts)
    (hne : u ≠ localSocleCompressedVertex hNR) : ENat.card (CompressedVertex R) = 2 := by
  simpa using ENat.card_congr
    (finTwoEquivOfPairUniv hne (univ_eq_pair_of_mem_universalVerts_ne_localSocle hNR hu hne)).symm

/-- Under a second universal vertex `u ≠ localSocleCompressedVertex hNR`, `CompressedVertex R` has
`Nat.card` equal to `2`. -/
theorem natCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle (hNR : ¬ IsReduced R)
    {u : CompressedVertex R} (hu : u ∈ (compressedZeroDivisorGraph R).universalVerts)
    (hne : u ≠ localSocleCompressedVertex hNR) : Nat.card (CompressedVertex R) = 2 := by
  rw [← ENat.toNat_card,
    enatCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle hNR hu hne]; rfl

end LocalResults

section UniversalVertsCount
variable {S : Type*} [CommRing S] [IsLocalRing S] [IsArtinianRing S]

/-- For every Artinian local ring `S`, `((compressedZeroDivisorGraph S).universalVerts).Finite`. -/
theorem finite_universalVerts_compressedZeroDivisorGraph :
    ((compressedZeroDivisorGraph S).universalVerts).Finite := by
  by_cases hR : IsReduced S
  · have heq : (compressedZeroDivisorGraph S).universalVerts = ∅ := by
      ext u; exact ⟨fun _ ↦ elim_compressedVertex_of_isReduced hR u, False.elim⟩
    rw [heq]; exact Set.finite_empty
  · by_cases hex : ∃ u ∈ (compressedZeroDivisorGraph S).universalVerts,
        u ≠ localSocleCompressedVertex hR
    · obtain ⟨u, hu, hne⟩ := hex
      have : Finite (CompressedVertex S) :=
        finite_compressedVertex_of_mem_universalVerts_ne_localSocle hR hu hne
      exact Set.toFinite _
    · push Not at hex
      have heq : (compressedZeroDivisorGraph S).universalVerts =
          {localSocleCompressedVertex hR} := by
        ext u
        exact ⟨fun hu ↦ hex u hu,
          fun hu ↦ hu.symm ▸ localSocleCompressedVertex_mem_universalVerts hR⟩
      rw [heq]; exact Set.finite_singleton _

/-- Over a non-reduced Artinian local ring `S`, the universal-vertex count (`Set.ncard`) of
`compressedZeroDivisorGraph S` is `2` if `ENat.card (CompressedVertex S) = 2` and `1` otherwise. -/
theorem universalVerts_compressedZeroDivisorGraph_ncard (hNR : ¬ IsReduced S) :
    ((compressedZeroDivisorGraph S).universalVerts).ncard =
      if ENat.card (CompressedVertex S) = 2 then 2 else 1 := by
  let s₀ := localSocleCompressedVertex hNR
  have hs₀ : s₀ ∈ (compressedZeroDivisorGraph S).universalVerts :=
    localSocleCompressedVertex_mem_universalVerts hNR
  by_cases hex : ∃ u ∈ (compressedZeroDivisorGraph S).universalVerts, u ≠ s₀
  · obtain ⟨u, hu, hne⟩ := hex
    have hcard : ENat.card (CompressedVertex S) = 2 :=
      enatCard_compressedVertex_eq_two_of_mem_universalVerts_ne_localSocle hNR hu hne
    have huniv := univ_eq_pair_of_mem_universalVerts_ne_localSocle hNR hu hne
    have heq : (compressedZeroDivisorGraph S).universalVerts = {u, s₀} := by
      refine Set.Subset.antisymm (fun v _ ↦ huniv ▸ Set.mem_univ v) fun v hv ↦ ?_
      rcases hv with rfl | rfl
      · exact hu
      · exact hs₀
    rw [heq, Set.ncard_pair hne, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcard)]
  · push Not at hex
    have heq : (compressedZeroDivisorGraph S).universalVerts = {s₀} := by
      ext u; exact ⟨fun hu ↦ hex u hu, fun hu ↦ hu.symm ▸ hs₀⟩
    have hne2 : ENat.card (CompressedVertex S) ≠ 2 := by
      intro hcard2
      have _ : Finite (CompressedVertex S) := ENat.card_lt_top.mp (by rw [hcard2]; decide)
      have _ : Nontrivial (CompressedVertex S) :=
        (ENat.one_lt_card_iff_nontrivial _).mp (by rw [hcard2]; decide)
      obtain ⟨u, hne⟩ := exists_ne s₀
      have hnat2 : Nat.card (CompressedVertex S) = 2 := by
        rw [← ENat.toNat_card, hcard2]; rfl
      let e2 : CompressedVertex S ≃ Fin 2 := Finite.equivFinOfCardEq hnat2
      have hbij_comp : Function.Bijective (e2 ∘ ![u, s₀]) :=
        Finite.injective_iff_bijective.mp (e2.injective.comp (finTwoInjective hne))
      have hu_univ : u ∈ (compressedZeroDivisorGraph S).universalVerts := by
        rw [mem_universalVerts_iff]
        intro w huw
        obtain ⟨i, hi⟩ := hbij_comp.2 (e2 w)
        obtain rfl : ![u, s₀] i = w := e2.injective hi
        fin_cases i
        · exact False.elim (huw rfl)
        · exact ((mem_universalVerts_iff.mp hs₀) hne.symm).symm
      exact hne (hex u hu_univ)
    rw [heq, Set.ncard_singleton]; simp [hne2]

/-- Over a non-reduced Artinian local ring `S`, `ENat.card` of universal vertices of
`compressedZeroDivisorGraph S` is `2` if `ENat.card (CompressedVertex S) = 2` and `1` otherwise. -/
theorem enatCard_universalVerts_compressedZeroDivisorGraph (hNR : ¬ IsReduced S) :
    ENat.card ((compressedZeroDivisorGraph S).universalVerts) =
      if ENat.card (CompressedVertex S) = 2 then 2 else 1 := by
  have _ : Finite ((compressedZeroDivisorGraph S).universalVerts) :=
    finite_universalVerts_compressedZeroDivisorGraph.to_subtype
  have hlt : ENat.card ((compressedZeroDivisorGraph S).universalVerts) < ⊤ :=
    ENat.card_lt_top_of_finite
  rw [← ENat.natCast_toNat_eq_self.mpr hlt.ne, ENat.toNat_card, Nat.card_coe_set_eq,
    universalVerts_compressedZeroDivisorGraph_ncard hNR]
  split_ifs <;> rfl

/-- Over a non-reduced Artinian local ring `S`, `(coreDominatingSet _).ncard` equals `2` if
`ENat.card (CompressedVertex S) = 2` and `1` otherwise. -/
theorem coreDominatingSet_compressedZeroDivisorGraph_ncard_of_isLocalRing (hNR : ¬ IsReduced S) :
    (coreDominatingSet (compressedZeroDivisorGraph S)).ncard =
      if ENat.card (CompressedVertex S) = 2 then 2 else 1 := by
  rw [coreDominatingSet_compressedZeroDivisorGraph_of_isLocalRing,
    universalVerts_compressedZeroDivisorGraph_ncard hNR]

/-- Over a non-reduced Artinian local ring `S`, `ENat.card (coreDominatingSet _)` equals `2` if
`ENat.card (CompressedVertex S) = 2` and `1` otherwise. -/
theorem enatCard_coreDominatingSet_compressedZeroDivisorGraph_of_isLocalRing
    (hNR : ¬ IsReduced S) :
    ENat.card (coreDominatingSet (compressedZeroDivisorGraph S)) =
      if ENat.card (CompressedVertex S) = 2 then 2 else 1 := by
  rw [coreDominatingSet_compressedZeroDivisorGraph_of_isLocalRing,
    enatCard_universalVerts_compressedZeroDivisorGraph hNR]

end UniversalVertsCount

/-! ### 5. Concrete Witness $S = \mathbb{Z} / 8 \mathbb{Z}$ with Two Universal Vertices -/

section ZModEightWitness

private lemma isLocalRing_zmod_eight : IsLocalRing (ZMod 8) := by
  have _ : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have hsq : ∀ a : ZMod 8, a * a = 1 ∨ (1 - a) * (1 - a) = 1 := by decide
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (hsq a).imp (IsUnit.of_mul_eq_one a) (IsUnit.of_mul_eq_one (1 - a))
private lemma isArtinianRing_zmod_eight : IsArtinianRing (ZMod 8) :=
  IsArtinianRing.of_finite (ZMod 8) (ZMod 8)
private lemma not_isReduced_zmod_eight : ¬ IsReduced (ZMod 8) := by
  intro hR; exact absurd (IsReduced.eq_zero (4 : ZMod 8) ⟨2, by decide⟩) (by decide)
private lemma zmod_eight_two_mem_zds : (2 : ZMod 8) ∈ Ring.nonZeroZeroDivisors (ZMod 8) :=
  Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨by decide, 4, by decide, by decide⟩
private lemma zmod_eight_four_mem_zds : (4 : ZMod 8) ∈ Ring.nonZeroZeroDivisors (ZMod 8) :=
  Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨by decide, 2, by decide, by decide⟩
private lemma elemAnnihilator_two_ne_four_zmod_eight :
    elemAnnihilator (ZMod 8) 2 ≠ elemAnnihilator (ZMod 8) 4 := fun h ↦ by
  have hmem : (2 : ZMod 8) ∈ elemAnnihilator (ZMod 8) 4 := mem_elemAnnihilator_iff.mpr (by decide)
  rw [← h, mem_elemAnnihilator_iff] at hmem; exact absurd hmem (by decide)

private lemma zmod_eight_zds_annihilator_dichotomy (x : Ring.nonZeroZeroDivisors (ZMod 8)) :
    elemAnnihilator (ZMod 8) x.1 = elemAnnihilator (ZMod 8) 2 ∨
      elemAnnihilator (ZMod 8) x.1 = elemAnnihilator (ZMod 8) 4 := by
  obtain ⟨hnot0, y, hy0, hxy⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp x.2
  have hnotU : ¬ IsUnit x.1 := fun hu ↦ hy0 (hu.mul_right_eq_zero.mp hxy)
  have hdich : ∀ v : ZMod 8, v = 0 ∨ v * v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 6 := by decide
  rcases hdich x.1 with h0 | hu | h2 | h4 | h6
  · exact False.elim (hnot0 h0)
  · exact False.elim (hnotU (IsUnit.of_mul_eq_one x.1 hu))
  · rw [h2]; exact Or.inl rfl
  · rw [h4]; exact Or.inr rfl
  · rw [h6]
    have hassoc : Associated (2 : ZMod 8) 6 := ⟨Units.mkOfMulEqOne 7 7 (by decide), by decide⟩
    exact Or.inl (elemAnnihilator_eq_of_associated hassoc).symm

/-- `CompressedVertex (ZMod 8)` has extended cardinality `2` (classes $[2]_E$ and $[4]_E$). -/
theorem enatCard_compressedVertex_zmod_eight :
    ENat.card (CompressedVertex (ZMod 8)) = 2 := by
  let v2 := toCompressedVertex (ZMod 8) ⟨2, zmod_eight_two_mem_zds⟩
  let v4 := toCompressedVertex (ZMod 8) ⟨4, zmod_eight_four_mem_zds⟩
  have hne : v2 ≠ v4 := by
    rw [ne_eq, toCompressedVertex_eq_iff]; exact elemAnnihilator_two_ne_four_zmod_eight
  have hf_surj : Function.Surjective ![v2, v4] := fun u ↦ by
    induction u using CompressedVertex.ind with | mk x =>
    rcases zmod_eight_zds_annihilator_dichotomy x with h2 | h4
    · exact ⟨0, toCompressedVertex_eq_iff.mpr h2.symm⟩
    · exact ⟨1, toCompressedVertex_eq_iff.mpr h4.symm⟩
  simpa using ENat.card_congr (Equiv.ofBijective ![v2, v4] ⟨finTwoInjective hne, hf_surj⟩).symm

/-- `CompressedVertex (ZMod 8)` has `Nat.card` equal to `2`. -/
theorem natCard_compressedVertex_zmod_eight :
    Nat.card (CompressedVertex (ZMod 8)) = 2 := by
  rw [← ENat.toNat_card, enatCard_compressedVertex_zmod_eight]; rfl

/-- `compressedZeroDivisorGraph (ZMod 8)` has `2` universal vertices (`Set.ncard = 2`). -/
theorem universalVerts_compressedZeroDivisorGraph_zmod_eight_ncard :
    ((compressedZeroDivisorGraph (ZMod 8)).universalVerts).ncard = 2 := by
  let _ : IsLocalRing (ZMod 8) := isLocalRing_zmod_eight
  let _ : IsArtinianRing (ZMod 8) := isArtinianRing_zmod_eight
  rw [universalVerts_compressedZeroDivisorGraph_ncard not_isReduced_zmod_eight,
    enatCard_compressedVertex_zmod_eight]; rfl

/-- `compressedZeroDivisorGraph (ZMod 8)` has extended cardinality `2` of universal vertices. -/
theorem enatCard_universalVerts_compressedZeroDivisorGraph_zmod_eight :
    ENat.card ((compressedZeroDivisorGraph (ZMod 8)).universalVerts) = 2 := by
  let _ : IsLocalRing (ZMod 8) := isLocalRing_zmod_eight
  let _ : IsArtinianRing (ZMod 8) := isArtinianRing_zmod_eight
  rw [enatCard_universalVerts_compressedZeroDivisorGraph not_isReduced_zmod_eight,
    enatCard_compressedVertex_zmod_eight]; rfl

end ZModEightWitness
end LocalUniversalVertices
end Papers.arxiv_2609_36021
