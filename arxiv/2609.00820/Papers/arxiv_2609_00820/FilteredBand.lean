module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Band.Limits
public import PaperLib.Algebra.Band.Rings
public import PaperLib.Algebra.Band.Subband
public import Papers.arxiv_2609_00820.BandFiltration
public import Papers.arxiv_2609_00820.NullLocus

import Mathlib.Algebra.BigOperators.Fin

/-!
# Reconstruction Criteria for Filtered Bands, Idylls, and Subbands

This module formalizes Section 2.2 (and Theorem 1.1) of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`), building on
`NullLocus` and `BandFiltration`:

1. **Closure of the null locus (`lem:closure-null`)**:
   `BandFiltration.forall_isNullFamily_mk_iff_mem_closure_nullLocus` and
   `BandFiltration.forall_sum_of_mk_mem_nullIdeal_iff_mem_closure_nullLocus` identify levelwise
   quotient nullity `[a₁]_i + ⋯ + [a_r]_i ∈ N_{B / U_i}` for all `i : Λ` with membership in the
   closure of `nullLocus B r` in `U.prodTopology r`.
2. **Main reconstruction criterion (`thm:criterion`, `thm:intro-main`)**:
   `BandFiltration.canonicalHom_reflectsNull_iff_forall_isClosed_nullLocus`,
   `BandFiltration.exists_bandEquiv_canonicalHom_iff`,
   `BandFiltration.exists_bandEquiv_canonicalHom_iff_bijective`,
   `BandFiltration.isIso_canonicalHom_iff`, and
   `BandFiltration.krasnerCompletionEquivOfClosedNullLocus`.
3. **Idyll criterion (`cor:idyll-criterion`)**:
   `GroupQuotient.mapInclusion`, `BandFiltration.UnitQuotientLimit`,
   `BandFiltration.canonicalUnitsHom`, `BandFiltration.unitQuotientLimitMulEquiv`,
   `BandFiltration.bijective_canonicalHom_iff_bijective_canonicalUnitsHom`,
   `BandFiltration.exists_mulEquiv_canonicalHom_iff_bijective_canonicalUnitsHom`, and
   `BandFiltration.krasnerCompletionEquivOfUnitsBijective`.
4. **Subband reconstruction (`cor:subband-reconstruction`)**:
   `subband_isClosed_nullLocus_of_topology_le`, `subbandKrasnerCompletionEquiv`,
   `subbandKrasnerCompletionEquivOfMulEquiv`, `exists_bandEquiv_subband_canonicalHom`,
   `exists_bandEquiv_subband_canonicalHom_of_bijective`, and
   `subbandKrasnerCompletionEquivOfUnitsBijective`.
5. **Non-vacuity witness**:
   `BandFiltration.bot` and `BandFiltration.exists_nontrivial_reconstructed_filtered_subband`
   instantiating `subbandKrasnerCompletionEquivOfUnitsBijective` on `Band.signSubbandRat` inside
   `ℚ`.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - `\label{thm:intro-main}`:
    `Papers.arxiv_2609_00820.BandFiltration.exists_bandEquiv_canonicalHom_iff_bijective`,
    `Papers.arxiv_2609_00820.BandFiltration.krasnerCompletionEquivOfClosedNullLocus`.
  - `\label{lem:closure-null}`:
    `BandFiltration.forall_isNullFamily_mk_iff_mem_closure_nullLocus`,
    `BandFiltration.forall_sum_of_mk_mem_nullIdeal_iff_mem_closure_nullLocus`.
  - `\label{thm:criterion}`:
    `BandFiltration.exists_bandEquiv_canonicalHom_iff`,
    `BandFiltration.isIso_canonicalHom_iff`,
    `BandFiltration.canonicalHom_reflectsNull_iff_forall_isClosed_nullLocus`.
  - `\label{cor:idyll-criterion}`:
    `Papers.arxiv_2609_00820.GroupQuotient.mapInclusion`,
    `Papers.arxiv_2609_00820.BandFiltration.UnitQuotientLimit`,
    `Papers.arxiv_2609_00820.BandFiltration.canonicalUnitsHom`,
    `Papers.arxiv_2609_00820.BandFiltration.unitQuotientLimitMulEquiv`,
    `BandFiltration.exists_mulEquiv_canonicalHom_iff_bijective_canonicalUnitsHom`,
    `BandFiltration.bijective_canonicalHom_iff_bijective_canonicalUnitsHom`,
    `Papers.arxiv_2609_00820.BandFiltration.krasnerCompletionEquivOfUnitsBijective`.
  - `\label{cor:subband-reconstruction}`:
    `Papers.arxiv_2609_00820.subband_isClosed_nullLocus_of_topology_le`,
    `Papers.arxiv_2609_00820.exists_bandEquiv_subband_canonicalHom`,
    `Papers.arxiv_2609_00820.exists_bandEquiv_subband_canonicalHom_of_bijective`,
    `Papers.arxiv_2609_00820.subbandKrasnerCompletionEquiv`,
    `Papers.arxiv_2609_00820.subbandKrasnerCompletionEquivOfMulEquiv`,
    `Papers.arxiv_2609_00820.subbandKrasnerCompletionEquivOfUnitsBijective`.
-/

public section

namespace Papers.arxiv_2609_00820

open CategoryTheory
open scoped Band Topology

universe u v w

section TopologyHelpers

private lemma isClosed_preimage_pi {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) {r : ℕ} {s : Set (Fin r → β)} (hs : IsClosed s) :
    IsClosed ((fun (a : Fin r → α) i ↦ f (a i)) ⁻¹' s) :=
  hs.preimage (continuous_pi fun i ↦ hf.comp (continuous_apply i))

private lemma mem_closure_of_basis {X ι : Type*} [TopologicalSpace X] {a : X} {S : Set X}
    {b : ι → Set X} (hb : (nhds a).HasBasis (fun _ : ι ↦ True) b) :
    a ∈ closure S ↔ ∀ i : ι, (b i ∩ S).Nonempty := by
  rw [mem_closure_iff_nhds_basis' hb]; simp only [forall_const]

private lemma isClosed_iff_forall_mem_of_mem_closure {X : Type*} [TopologicalSpace X]
    {S : Set X} : IsClosed S ↔ ∀ a : X, a ∈ closure S → a ∈ S := by
  rw [← closure_subset_iff_isClosed, Set.subset_def]

private lemma self_mem_of_mem_nhds {X : Type*} [TopologicalSpace X] {x : X} {s : Set X}
    (hs : s ∈ nhds x) : x ∈ s := mem_of_mem_nhds hs

end TopologyHelpers

/-! ### Closure of the Null Locus and Main Reconstruction Criterion -/

namespace BandFiltration

section ClosureNull
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- Closure characterization of levelwise quotient null relations:
for a filtered band `(B, U)` and `a : Fin r → B`, `[a₁]_i + ⋯ + [a_r]_i ∈ N_{B / U_i}` holds for
every `i : Λ` iff `a` lies in the closure of `nullLocus B r` in `U.prodTopology r`. -/
theorem forall_isNullFamily_mk_iff_mem_closure_nullLocus [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) {r : ℕ} (a : Fin r → B) :
    (∀ i : Λ, Band.IsNullFamily (Finset.univ : Finset (Fin r)) fun k ↦
        QuotientBand.mk (U i) (a k)) ↔
      a ∈ @closure (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [@mem_closure_of_basis (Fin r → B) Λ (U.prodTopology r) a (nullLocus B r) _
    (U.hasBasis_nhds_prod r a)]
  refine forall_congr' fun i ↦ ?_
  rw [QuotientBand.fin_isNullFamily_mk_iff]
  refine ⟨fun ⟨u, hu, hnull⟩ ↦
      ⟨fun k ↦ a k * (u k : B), fun k _ ↦ U.mem_orbitSet_iff.mpr ⟨u k, hu k, rfl⟩,
        mem_nullLocus_iff.mpr hnull⟩,
    fun ⟨b, hb_orb, hb_null⟩ ↦ ?_⟩
  have hb_orb' : ∀ k : Fin r, ∃ u ∈ U i, b k = a k * (u : B) :=
    fun k ↦ U.mem_orbitSet_iff.mp (hb_orb k trivial)
  choose u hu hbu using hb_orb'
  exact ⟨u, hu, by simpa only [← hbu, mem_nullLocus_iff] using hb_null⟩

/-- Formal-sum version of `BandFiltration.forall_isNullFamily_mk_iff_mem_closure_nullLocus`. -/
theorem forall_sum_of_mk_mem_nullIdeal_iff_mem_closure_nullLocus [IsDirected Λ (· ≤ ·)]
    [Nonempty Λ] (U : BandFiltration B Λ) {r : ℕ} (a : Fin r → B) :
    (∀ i : Λ, (∑ k, PointedFormalSum.of (QuotientBand.mk (U i) (a k))) ∈
        Band.nullIdeal (QuotientBand B (U i))) ↔
      a ∈ @closure (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  simp_rw [Band.sum_of_mem_nullIdeal_iff]
  exact U.forall_isNullFamily_mk_iff_mem_closure_nullLocus a

end ClosureNull

section Criterion
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- For a filtered band `(B, U)`, `U.canonicalHom : B →ᵇ U.KrasnerCompletion` reflects null
relations iff `nullLocus B r` is closed in `U.prodTopology r` for every `r ≥ 1`. -/
theorem canonicalHom_reflectsNull_iff_forall_isClosed_nullLocus [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) :
    U.canonicalHom.ReflectsNull ↔
      ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [reflectsNull_iff_forall_mem_nullLocus]
  refine forall₂_congr fun r _ ↦ ?_
  rw [@isClosed_iff_forall_mem_of_mem_closure (Fin r → B) (U.prodTopology r) (nullLocus B r)]
  refine forall_congr' fun a ↦ ?_
  have hmem : (fun k ↦ U.canonicalHom (a k)) ∈ nullLocus U.KrasnerCompletion r ↔
      a ∈ @closure (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
    rw [mem_nullLocus_iff, U.isNullFamily_krasnerCompletion_iff]
    simp only [U.canonicalHom_apply]
    exact U.forall_isNullFamily_mk_iff_mem_closure_nullLocus a
  rw [hmem]

/-- `U.canonicalHom` underlies a pointed multiplicative equivalence `B ≃* U.KrasnerCompletion` iff
`U.canonicalHom` is bijective. -/
theorem exists_mulEquiv_canonicalHom_iff_bijective (U : BandFiltration B Λ) :
    (∃ e₀ : B ≃* U.KrasnerCompletion, ∀ a, e₀ a = U.canonicalHom a) ↔
      Function.Bijective U.canonicalHom := by
  refine ⟨fun ⟨e₀, he₀⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · have hfun : (U.canonicalHom : B → U.KrasnerCompletion) = ⇑e₀ := funext fun a ↦ (he₀ a).symm
    rw [hfun]; exact e₀.bijective
  · exact ⟨MulEquiv.ofBijective U.canonicalHom.toMonoidWithZeroHom.toMonoidHom hbij,
      fun _ ↦ rfl⟩

/-- Promote `U.canonicalHom` to a band isomorphism `B ≃ᵇ U.KrasnerCompletion` when `U.canonicalHom`
is bijective and every null locus `nullLocus B r` (`r ≥ 1`) is closed in `U.prodTopology r`. -/
noncomputable def krasnerCompletionEquivOfClosedNullLocus [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) (hbij : Function.Bijective U.canonicalHom)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r)) :
    B ≃ᵇ U.KrasnerCompletion :=
  BandEquiv.ofBijectiveReflects U.canonicalHom hbij
    (U.canonicalHom_reflectsNull_iff_forall_isClosed_nullLocus.mpr hClosed)

/-- Forward evaluation of `BandFiltration.krasnerCompletionEquivOfClosedNullLocus`. -/
@[simp, grind =] lemma krasnerCompletionEquivOfClosedNullLocus_apply [IsDirected Λ (· ≤ ·)]
    [Nonempty Λ] (U : BandFiltration B Λ) (hbij : Function.Bijective U.canonicalHom)
    (hClosed : ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r))
    (a : B) :
    U.krasnerCompletionEquivOfClosedNullLocus hbij hClosed a = U.canonicalHom a := by
  dsimp only [krasnerCompletionEquivOfClosedNullLocus]
  exact BandEquiv.ofBijectiveReflects_apply _ _ _ a

/-- Underlying band homomorphism of `krasnerCompletionEquivOfClosedNullLocus`. -/
@[simp] lemma toBandHom_krasnerCompletionEquivOfClosedNullLocus [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) (hbij : Function.Bijective U.canonicalHom)
    (hClosed : ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r)) :
    (U.krasnerCompletionEquivOfClosedNullLocus hbij hClosed).toBandHom = U.canonicalHom := by
  dsimp only [krasnerCompletionEquivOfClosedNullLocus]
  exact BandEquiv.toBandHom_ofBijectiveReflects _ _ _

/-- Bijectivity form of the main Krasner reconstruction criterion:
`U.canonicalHom` is an isomorphism of bands iff it is bijective and `nullLocus B r` is closed in
`U.prodTopology r` for every `r ≥ 1`. -/
theorem exists_bandEquiv_canonicalHom_iff_bijective [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) :
    (∃ e : B ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a) ↔
      Function.Bijective U.canonicalHom ∧
        ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [← U.canonicalHom_reflectsNull_iff_forall_isClosed_nullLocus,
    ← BandHom.exists_inv_iff_bijective_and_reflectsNull]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨g, hgf, hfg⟩ ↦
    ⟨BandEquiv.ofBandHom U.canonicalHom g hgf hfg, fun _ ↦ rfl⟩⟩
  have hhom : e.toBandHom = U.canonicalHom := BandHom.ext he
  refine ⟨e.symm.toBandHom, ?_, ?_⟩
  · exact BandHom.ext fun a ↦ by simp [← hhom]
  · exact BandHom.ext fun b ↦ by simp [← hhom]

/-- Pointed-monoid isomorphism form of the main Krasner reconstruction criterion:
`U.canonicalHom` is an isomorphism of bands iff it is an isomorphism of
pointed commutative monoids and `nullLocus B r` is closed in `U.prodTopology r` for every
`r ≥ 1`. -/
theorem exists_bandEquiv_canonicalHom_iff [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) :
    (∃ e : B ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a) ↔
      (∃ e₀ : B ≃* U.KrasnerCompletion, ∀ a, e₀ a = U.canonicalHom a) ∧
        ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [U.exists_bandEquiv_canonicalHom_iff_bijective, U.exists_mulEquiv_canonicalHom_iff_bijective]

end Criterion

section CategoricalCriterion
variable {B : Type u} [Band B] {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]

/-- Categorical `BandCat.{u}` form of the Krasner reconstruction criterion with pointed-monoid
isomorphism condition. -/
theorem isIso_canonicalHom_iff (U : BandFiltration B Λ) :
    IsIso (BandCat.ofHom U.canonicalHom) ↔
      (∃ e₀ : B ≃* U.KrasnerCompletion, ∀ a, e₀ a = U.canonicalHom a) ∧
        ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [BandCat.isIso_iff_bijective_and_reflectsNull]
  change Function.Bijective U.canonicalHom ∧ U.canonicalHom.ReflectsNull ↔ _
  rw [← U.exists_mulEquiv_canonicalHom_iff_bijective,
    U.canonicalHom_reflectsNull_iff_forall_isClosed_nullLocus]

/-- Categorical `BandCat.{u}` form of the Krasner reconstruction criterion with bijectivity
condition. -/
theorem isIso_canonicalHom_iff_bijective (U : BandFiltration B Λ) :
    IsIso (BandCat.ofHom U.canonicalHom) ↔
      Function.Bijective U.canonicalHom ∧
        ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [U.isIso_canonicalHom_iff, U.exists_mulEquiv_canonicalHom_iff_bijective]

end CategoricalCriterion

end BandFiltration

/-! ### Idyll Criterion -/

namespace GroupQuotient

/-- Canonical quotient-group homomorphism `G ⧸ V →* G ⧸ U` associated with an inclusion `V ≤ U` of
subgroups of an abelian group `G`. -/
def mapInclusion {G : Type*} [CommGroup G] {V U : Subgroup G} (hVU : V ≤ U) : G ⧸ V →* G ⧸ U :=
  QuotientGroup.map V U (MonoidHom.id G) hVU

/-- Unfolding lemma for `GroupQuotient.mapInclusion`. -/
lemma mapInclusion_def {G : Type*} [CommGroup G] {V U : Subgroup G} (hVU : V ≤ U) :
    mapInclusion hVU = QuotientGroup.map V U (MonoidHom.id G) hVU := by rfl

/-- Evaluation of `GroupQuotient.mapInclusion` on `QuotientGroup.mk`. -/
@[simp, grind =] theorem mapInclusion_mk {G : Type*} [CommGroup G] {V U : Subgroup G}
    (hVU : V ≤ U) (g : G) : mapInclusion hVU (QuotientGroup.mk g) = QuotientGroup.mk g := by rfl

/-- `GroupQuotient.mapInclusion` for a reflexive inclusion is the identity homomorphism. -/
@[simp] theorem mapInclusion_refl {G : Type*} [CommGroup G] (U : Subgroup G)
    (hUU : U ≤ U := le_rfl) : mapInclusion hUU = MonoidHom.id (G ⧸ U) :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl

/-- Composition of `GroupQuotient.mapInclusion` along transitive subgroup inclusions. -/
theorem mapInclusion_comp {G : Type*} [CommGroup G] {W V U : Subgroup G} (hVU : V ≤ U)
    (hWV : W ≤ V) :
    (mapInclusion hVU).comp (mapInclusion hWV) = mapInclusion (hWV.trans hVU) :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl

end GroupQuotient

namespace BandFiltration

section UnitQuotientLimit
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- Inverse limit $\varprojlim_{i \in \Lambda} B^\times / U_i$ of the unit-group quotients
associated with a filtration `U : BandFiltration B Λ`. -/
@[expose] def UnitQuotientLimit (U : BandFiltration B Λ) : Type (max v u) :=
  {ξ : ∀ i : Λ, Bˣ ⧸ U i //
    ∀ ⦃i j : Λ⦄ (hij : i ≤ j), GroupQuotient.mapInclusion (U.antitone hij) (ξ j) = ξ i}

/-- Coercion of `ξ : U.UnitQuotientLimit` to its coordinate family `∀ i : Λ, Bˣ ⧸ U i`. -/
instance instCoeFunUnitQuotientLimit (U : BandFiltration B Λ) :
    CoeFun U.UnitQuotientLimit (fun _ ↦ ∀ i : Λ, Bˣ ⧸ U i) := ⟨Subtype.val⟩

/-- Two elements of `U.UnitQuotientLimit` are equal if they agree at every coordinate `i : Λ`. -/
@[ext] theorem UnitQuotientLimit.ext {U : BandFiltration B Λ} {ξ₁ ξ₂ : U.UnitQuotientLimit}
    (h : ∀ i : Λ, ξ₁ i = ξ₂ i) : ξ₁ = ξ₂ := Subtype.ext (funext h)

/-- Compatibility equation for coordinates of `ξ : U.UnitQuotientLimit`. -/
@[simp, grind =] lemma UnitQuotientLimit.mapInclusion_eq {U : BandFiltration B Λ}
    (ξ : U.UnitQuotientLimit) {i j : Λ} (hij : i ≤ j) :
    GroupQuotient.mapInclusion (U.antitone hij) (ξ j) = ξ i := ξ.2 hij

/-- Identity element `(1)_i` in `U.UnitQuotientLimit`. -/
instance instOneUnitQuotientLimit (U : BandFiltration B Λ) : One U.UnitQuotientLimit :=
  ⟨⟨1, fun _ _ hij ↦ map_one (GroupQuotient.mapInclusion (U.antitone hij))⟩⟩

/-- Coordinatewise multiplication on `U.UnitQuotientLimit`. -/
instance instMulUnitQuotientLimit (U : BandFiltration B Λ) : Mul U.UnitQuotientLimit :=
  ⟨fun ξ₁ ξ₂ ↦ ⟨ξ₁.1 * ξ₂.1, fun _ _ hij ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, ξ₁.2 hij, ξ₂.2 hij]⟩⟩

/-- Coordinatewise inverse on `U.UnitQuotientLimit`. -/
instance instInvUnitQuotientLimit (U : BandFiltration B Λ) : Inv U.UnitQuotientLimit :=
  ⟨fun ξ ↦ ⟨ξ.1⁻¹, fun _ _ hij ↦ by rw [Pi.inv_apply, Pi.inv_apply, map_inv, ξ.2 hij]⟩⟩

/-- Coordinatewise division on `U.UnitQuotientLimit`. -/
instance instDivUnitQuotientLimit (U : BandFiltration B Λ) : Div U.UnitQuotientLimit :=
  ⟨fun ξ₁ ξ₂ ↦ ⟨ξ₁.1 / ξ₂.1, fun _ _ hij ↦ by
    rw [Pi.div_apply, Pi.div_apply, map_div, ξ₁.2 hij, ξ₂.2 hij]⟩⟩

/-- Coordinatewise natural-number power on `U.UnitQuotientLimit`. -/
instance instPowNatUnitQuotientLimit (U : BandFiltration B Λ) : Pow U.UnitQuotientLimit ℕ :=
  ⟨fun ξ n ↦ ⟨ξ.1 ^ n, fun _ _ hij ↦ by rw [Pi.pow_apply, Pi.pow_apply, map_pow, ξ.2 hij]⟩⟩

/-- Coordinatewise integer power on `U.UnitQuotientLimit`. -/
instance instPowIntUnitQuotientLimit (U : BandFiltration B Λ) : Pow U.UnitQuotientLimit ℤ :=
  ⟨fun ξ z ↦ ⟨ξ.1 ^ z, fun i j hij ↦ by
    change GroupQuotient.mapInclusion (U.antitone hij) (ξ j ^ z) = ξ i ^ z
    rw [map_zpow, ξ.2 hij]⟩⟩

/-- Abelian group structure on `U.UnitQuotientLimit`. -/
instance instCommGroupUnitQuotientLimit (U : BandFiltration B Λ) :
    CommGroup U.UnitQuotientLimit :=
  (Subtype.coe_injective :
      Function.Injective (Subtype.val : U.UnitQuotientLimit → ∀ i : Λ, Bˣ ⧸ U i))
    |>.commGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)

/-- Identity element evaluates to `1` at every coordinate. -/
@[simp] lemma UnitQuotientLimit.one_apply (U : BandFiltration B Λ) (i : Λ) :
    (1 : U.UnitQuotientLimit) i = 1 := by rfl

/-- Multiplication in `U.UnitQuotientLimit` is coordinatewise. -/
@[simp, grind =] lemma UnitQuotientLimit.mul_apply {U : BandFiltration B Λ}
    (ξ₁ ξ₂ : U.UnitQuotientLimit) (i : Λ) : (ξ₁ * ξ₂) i = ξ₁ i * ξ₂ i := by rfl

/-- Inversion in `U.UnitQuotientLimit` is coordinatewise. -/
@[simp, grind =] lemma UnitQuotientLimit.inv_apply {U : BandFiltration B Λ}
    (ξ : U.UnitQuotientLimit) (i : Λ) : ξ⁻¹ i = (ξ i)⁻¹ := by rfl

/-- Division in `U.UnitQuotientLimit` is coordinatewise. -/
@[simp, grind =] lemma UnitQuotientLimit.div_apply {U : BandFiltration B Λ}
    (ξ₁ ξ₂ : U.UnitQuotientLimit) (i : Λ) : (ξ₁ / ξ₂) i = ξ₁ i / ξ₂ i := by rfl

/-- Canonical group homomorphism
$\eta_B^\times : B^\times \to \varprojlim_{i \in \Lambda} B^\times / U_i$ sending `u : Bˣ` to
`(QuotientGroup.mk u)_i`. -/
def canonicalUnitsHom (U : BandFiltration B Λ) : Bˣ →* U.UnitQuotientLimit where
  toFun u := ⟨fun _ ↦ QuotientGroup.mk u, fun _ _ _ ↦ rfl⟩
  map_one' := UnitQuotientLimit.ext fun i ↦ QuotientGroup.mk_one (U i)
  map_mul' _ _ := UnitQuotientLimit.ext fun _ ↦ rfl

/-- Unfolding lemma for `BandFiltration.canonicalUnitsHom`. -/
lemma canonicalUnitsHom_def (U : BandFiltration B Λ) (u : Bˣ) :
    (U.canonicalUnitsHom u : ∀ i : Λ, Bˣ ⧸ U i) = fun _ ↦ QuotientGroup.mk u := by rfl

/-- Coordinatewise evaluation of `BandFiltration.canonicalUnitsHom`. -/
@[simp, grind =] theorem canonicalUnitsHom_apply (U : BandFiltration B Λ) (u : Bˣ) (i : Λ) :
    U.canonicalUnitsHom u i = QuotientGroup.mk u := by rfl

/-- The kernel of `U.canonicalUnitsHom` is the intersection `⨅ i : Λ, U i`. -/
@[simp] theorem ker_canonicalUnitsHom (U : BandFiltration B Λ) :
    U.canonicalUnitsHom.ker = ⨅ i : Λ, U i := by
  ext u
  simp only [MonoidHom.mem_ker, UnitQuotientLimit.ext_iff, canonicalUnitsHom_apply,
    UnitQuotientLimit.one_apply, QuotientGroup.eq_one_iff, Subgroup.mem_iInf]

/-- `U.canonicalUnitsHom` is injective iff the subgroup intersection `⨅ i : Λ, U i` is trivial. -/
theorem injective_canonicalUnitsHom_iff (U : BandFiltration B Λ) :
    Function.Injective U.canonicalUnitsHom ↔ (⨅ i : Λ, U i) = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_canonicalUnitsHom]

/-- Canonical multiplicative isomorphism
$\varprojlim_{i \in \Lambda} B^\times / U_i \simeq^* \varprojlim_{i \in \Lambda} (B / U_i)^\times$
induced levelwise by `QuotientBand.unitsEquiv`. -/
noncomputable def unitQuotientLimitMulEquiv (U : BandFiltration B Λ) :
    U.UnitQuotientLimit ≃* U.quotientTower.UnitLimit where
  toFun ξ :=
    ⟨fun i ↦ QuotientBand.unitsEquiv (U i) (ξ i), fun i j hij ↦ by
      change (QuotientBand.transition (U.antitone hij)).unitsMap
        (QuotientBand.unitsEquiv (U j) (ξ j)) = QuotientBand.unitsEquiv (U i) (ξ i)
      rw [QuotientBand.unitsMap_transition_unitsEquiv, ← GroupQuotient.mapInclusion_def,
        ξ.2 hij]⟩
  invFun w :=
    ⟨fun i ↦ (QuotientBand.unitsEquiv (U i)).symm (w i), fun i j hij ↦ by
      let wj : (QuotientBand B (U j))ˣ := w j
      let wi : (QuotientBand B (U i))ˣ := w i
      have hw : (QuotientBand.transition (U.antitone hij)).unitsMap wj = wi := w.2 hij
      apply (QuotientBand.unitsEquiv (U i)).injective
      have htr := QuotientBand.unitsMap_transition_unitsEquiv (U.antitone hij)
        ((QuotientBand.unitsEquiv (U j)).symm wj)
      rw [← GroupQuotient.mapInclusion_def, MulEquiv.apply_symm_apply] at htr
      exact htr.symm.trans (hw.trans ((QuotientBand.unitsEquiv (U i)).apply_symm_apply wi).symm)⟩
  left_inv ξ := UnitQuotientLimit.ext fun i ↦ (QuotientBand.unitsEquiv (U i)).symm_apply_apply _
  right_inv w := BandTower.UnitLimit.ext fun i ↦ (QuotientBand.unitsEquiv (U i)).apply_symm_apply _
  map_mul' _ _ := BandTower.UnitLimit.ext fun i ↦ map_mul (QuotientBand.unitsEquiv (U i)) _ _

/-- Forward evaluation of `BandFiltration.unitQuotientLimitMulEquiv`. -/
@[simp, grind =] lemma unitQuotientLimitMulEquiv_apply (U : BandFiltration B Λ)
    (ξ : U.UnitQuotientLimit) (i : Λ) :
    U.unitQuotientLimitMulEquiv ξ i = QuotientBand.unitsEquiv (U i) (ξ i) := by rfl

/-- Inverse evaluation of `BandFiltration.unitQuotientLimitMulEquiv`. -/
@[simp, grind =] lemma unitQuotientLimitMulEquiv_symm_apply (U : BandFiltration B Λ)
    (w : U.quotientTower.UnitLimit) (i : Λ) :
    U.unitQuotientLimitMulEquiv.symm w i = (QuotientBand.unitsEquiv (U i)).symm (w i) := by rfl

/-- `U.unitQuotientLimitMulEquiv` intertwines `U.canonicalUnitsHom` with
`U.quotientTower.liftUnits`. -/
@[simp] lemma unitQuotientLimitMulEquiv_canonicalUnitsHom (U : BandFiltration B Λ) (u : Bˣ) :
    U.unitQuotientLimitMulEquiv (U.canonicalUnitsHom u) =
      U.quotientTower.liftUnits (fun i ↦ QuotientBand.mkBandHom (U i))
        (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij)) u := by
  refine BandTower.UnitLimit.ext fun i ↦ ?_
  rw [U.unitQuotientLimitMulEquiv_apply, U.canonicalUnitsHom_apply]
  exact (QuotientBand.unitsEquiv_mk (U i) u).trans
    (U.quotientTower.liftUnits_apply (fun i ↦ QuotientBand.mkBandHom (U i))
      (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij)) u i).symm

end UnitQuotientLimit

section IdyllCriterion
variable {B : Type u} [Band B] [Band.IsIdyll B] {Λ : Type v} [Preorder Λ]
  [IsDirected Λ (· ≤ ·)] [Nonempty Λ]

/-- For a filtered idyll `(B, U)`, `U.canonicalHom : B →ᵇ U.KrasnerCompletion` is bijective iff
`U.canonicalUnitsHom : Bˣ →* U.UnitQuotientLimit` is bijective. -/
theorem bijective_canonicalHom_iff_bijective_canonicalUnitsHom (U : BandFiltration B Λ) :
    Function.Bijective U.canonicalHom ↔ Function.Bijective U.canonicalUnitsHom := by
  have hFun :
      ⇑U.canonicalHom =
        ⇑(U.quotientTower.lift (fun i ↦ QuotientBand.mkBandHom (U i))
          (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij))) := by
    funext c
    refine KrasnerCompletion.ext fun i ↦ ?_
    rw [U.canonicalHom_apply, ← QuotientBand.mkBandHom_apply]
    exact (U.quotientTower.lift_apply (fun i ↦ QuotientBand.mkBandHom (U i))
      (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij)) c i).symm
  have hTower :
      Function.Bijective U.canonicalHom ↔
        Function.Bijective
          (U.quotientTower.liftUnits (fun i ↦ QuotientBand.mkBandHom (U i))
            (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij))) := by
    rw [hFun]
    exact U.quotientTower.bijective_lift_iff_bijective_liftUnits
      (fun i ↦ QuotientBand.mkBandHom (U i))
      (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij))
  have hComp :
      ⇑(U.quotientTower.liftUnits (fun i ↦ QuotientBand.mkBandHom (U i))
          (fun _ _ hij ↦ QuotientBand.transition_comp_mkBandHom (U.antitone hij))) =
        ⇑U.unitQuotientLimitMulEquiv ∘ ⇑U.canonicalUnitsHom :=
    funext fun u ↦ (U.unitQuotientLimitMulEquiv_canonicalUnitsHom u).symm
  rw [hTower, hComp]
  let e := U.unitQuotientLimitMulEquiv.toEquiv
  exact ⟨fun h ↦ ⟨fun u₁ u₂ hu ↦ h.1 (congrArg e hu),
      fun ξ ↦ let ⟨u, hu⟩ := h.2 (e ξ); ⟨u, e.injective hu⟩⟩,
    fun h ↦ e.bijective.comp h⟩

/-- For a filtered idyll `(B, U)`, `U.canonicalHom` is an isomorphism of pointed commutative
monoids iff `U.canonicalUnitsHom` is bijective. -/
theorem exists_mulEquiv_canonicalHom_iff_bijective_canonicalUnitsHom (U : BandFiltration B Λ) :
    (∃ e₀ : B ≃* U.KrasnerCompletion, ∀ a, e₀ a = U.canonicalHom a) ↔
      Function.Bijective U.canonicalUnitsHom := by
  rw [U.exists_mulEquiv_canonicalHom_iff_bijective,
    U.bijective_canonicalHom_iff_bijective_canonicalUnitsHom]

/-- For a filtered idyll `(B, U)`, `U.canonicalHom` is an isomorphism of bands iff
`U.canonicalUnitsHom` is bijective and every `nullLocus B r` (`r ≥ 1`) is closed. -/
theorem exists_bandEquiv_canonicalHom_iff_bijective_canonicalUnitsHom (U : BandFiltration B Λ) :
    (∃ e : B ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a) ↔
      Function.Bijective U.canonicalUnitsHom ∧
        ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r) := by
  rw [U.exists_bandEquiv_canonicalHom_iff_bijective,
    U.bijective_canonicalHom_iff_bijective_canonicalUnitsHom]

/-- Construct the Krasner completion band isomorphism `B ≃ᵇ U.KrasnerCompletion` for a filtered
idyll `(B, U)` from bijectivity of `U.canonicalUnitsHom` and closedness of `nullLocus B r`
(`r ≥ 1`). -/
noncomputable def krasnerCompletionEquivOfUnitsBijective (U : BandFiltration B Λ)
    (hbij : Function.Bijective U.canonicalUnitsHom)
    (hClosed : ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r)) :
    B ≃ᵇ U.KrasnerCompletion :=
  U.krasnerCompletionEquivOfClosedNullLocus
    (U.bijective_canonicalHom_iff_bijective_canonicalUnitsHom.mpr hbij) hClosed

/-- Forward evaluation of `BandFiltration.krasnerCompletionEquivOfUnitsBijective`. -/
@[simp, grind =] lemma krasnerCompletionEquivOfUnitsBijective_apply (U : BandFiltration B Λ)
    (hbij : Function.Bijective U.canonicalUnitsHom)
    (hClosed : ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r))
    (a : B) :
    U.krasnerCompletionEquivOfUnitsBijective hbij hClosed a = U.canonicalHom a :=
  U.krasnerCompletionEquivOfClosedNullLocus_apply _ _ a

/-- Underlying band homomorphism of `krasnerCompletionEquivOfUnitsBijective`. -/
@[simp] lemma toBandHom_krasnerCompletionEquivOfUnitsBijective (U : BandFiltration B Λ)
    (hbij : Function.Bijective U.canonicalUnitsHom)
    (hClosed : ∀ r : ℕ, 1 ≤ r → @IsClosed (Fin r → B) (U.prodTopology r) (nullLocus B r)) :
    (U.krasnerCompletionEquivOfUnitsBijective hbij hClosed).toBandHom = U.canonicalHom :=
  U.toBandHom_krasnerCompletionEquivOfClosedNullLocus _ _

end IdyllCriterion

end BandFiltration

/-! ### Subband Reconstruction -/

section SubbandReconstruction
variable {C : Type u} [Band C]

/-- If every `r`-th null locus (`r ≥ 1`) of an ambient band `C` is closed for `tC` and the
filtration topology `U.topology` on `S : Subband C` is finer than the subspace topology induced
from `tC`, then every `r`-th null locus (`r ≥ 1`) of `S` is closed in `U.prodTopology r`. -/
theorem subband_isClosed_nullLocus_of_topology_le (S : Subband C) (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC) {r : ℕ} (hr : 1 ≤ r) :
    @IsClosed (Fin r → S) (U.prodTopology r) (nullLocus S r) := by
  rw [nullLocus_subband_eq_preimage, BandFiltration.prodTopology_def]
  exact @isClosed_preimage_pi S C U.topology tC _
    (continuous_iff_le_induced.mpr hFiner) r (nullLocus C r) (hClosed r hr)

/-- Explicit band isomorphism `S ≃ᵇ U.KrasnerCompletion` for a filtered subband `S : Subband C`
whose filtration topology is finer than the subspace topology from `(C, tC)` with closed null loci,
assuming `U.canonicalHom` is bijective. -/
noncomputable def subbandKrasnerCompletionEquiv (S : Subband C) (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (hbij : Function.Bijective U.canonicalHom) : S ≃ᵇ U.KrasnerCompletion :=
  U.krasnerCompletionEquivOfClosedNullLocus hbij fun _ hr ↦
    subband_isClosed_nullLocus_of_topology_le S tC hClosed U hFiner hr

/-- Forward evaluation of `subbandKrasnerCompletionEquiv`. -/
@[simp, grind =] lemma subbandKrasnerCompletionEquiv_apply (S : Subband C)
    (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (hbij : Function.Bijective U.canonicalHom) (a : S) :
    subbandKrasnerCompletionEquiv S tC hClosed U hFiner hbij a = U.canonicalHom a :=
  U.krasnerCompletionEquivOfClosedNullLocus_apply _ _ a

/-- Underlying band homomorphism of `subbandKrasnerCompletionEquiv`. -/
@[simp] lemma toBandHom_subbandKrasnerCompletionEquiv (S : Subband C) (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (hbij : Function.Bijective U.canonicalHom) :
    (subbandKrasnerCompletionEquiv S tC hClosed U hFiner hbij).toBandHom = U.canonicalHom :=
  U.toBandHom_krasnerCompletionEquivOfClosedNullLocus _ _

/-- Explicit band isomorphism `S ≃ᵇ U.KrasnerCompletion` for a filtered subband `S : Subband C`
constructed directly from a pointed multiplicative isomorphism `e₀ : S ≃* U.KrasnerCompletion`
agreeing with `U.canonicalHom`. -/
noncomputable def subbandKrasnerCompletionEquivOfMulEquiv (S : Subband C) (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (e₀ : S ≃* U.KrasnerCompletion) (he₀ : ∀ a, e₀ a = U.canonicalHom a) :
    S ≃ᵇ U.KrasnerCompletion :=
  subbandKrasnerCompletionEquiv S tC hClosed U hFiner
    (U.exists_mulEquiv_canonicalHom_iff_bijective.mp ⟨e₀, he₀⟩)

/-- Forward evaluation of `subbandKrasnerCompletionEquivOfMulEquiv`. -/
@[simp, grind =] lemma subbandKrasnerCompletionEquivOfMulEquiv_apply (S : Subband C)
    (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (e₀ : S ≃* U.KrasnerCompletion) (he₀ : ∀ a, e₀ a = U.canonicalHom a) (a : S) :
    subbandKrasnerCompletionEquivOfMulEquiv S tC hClosed U hFiner e₀ he₀ a =
      U.canonicalHom a :=
  subbandKrasnerCompletionEquiv_apply S tC hClosed U hFiner _ a

/-- Underlying band homomorphism of `subbandKrasnerCompletionEquivOfMulEquiv`. -/
@[simp] lemma toBandHom_subbandKrasnerCompletionEquivOfMulEquiv (S : Subband C)
    (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (e₀ : S ≃* U.KrasnerCompletion) (he₀ : ∀ a, e₀ a = U.canonicalHom a) :
    (subbandKrasnerCompletionEquivOfMulEquiv S tC hClosed U hFiner e₀ he₀).toBandHom =
      U.canonicalHom :=
  toBandHom_subbandKrasnerCompletionEquiv S tC hClosed U hFiner _

/-- Subband reconstruction principle: if `C` is equipped with
a topology `tC` in which every `nullLocus C r` (`r ≥ 1`) is closed, `S : Subband C` carries a
filtration `U` whose filtration topology is finer than the subspace topology inherited from
`tC`, and `U.canonicalHom` is an isomorphism of pointed commutative monoids, then `U.canonicalHom`
is an isomorphism of bands. -/
theorem exists_bandEquiv_subband_canonicalHom (S : Subband C) (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (he₀ : ∃ e₀ : S ≃* U.KrasnerCompletion, ∀ a, e₀ a = U.canonicalHom a) :
    ∃ e : S ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a := by
  rcases he₀ with ⟨e₀, he₀⟩
  exact ⟨subbandKrasnerCompletionEquivOfMulEquiv S tC hClosed U hFiner e₀ he₀,
    subbandKrasnerCompletionEquivOfMulEquiv_apply S tC hClosed U hFiner e₀ he₀⟩

/-- Bijectivity variant of `exists_bandEquiv_subband_canonicalHom`. -/
theorem exists_bandEquiv_subband_canonicalHom_of_bijective (S : Subband C) (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (hbij : Function.Bijective U.canonicalHom) :
    ∃ e : S ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a :=
  ⟨subbandKrasnerCompletionEquiv S tC hClosed U hFiner hbij,
    subbandKrasnerCompletionEquiv_apply S tC hClosed U hFiner hbij⟩

/-- Explicit band isomorphism `S ≃ᵇ U.KrasnerCompletion` for an idyll subband `S : Subband C`
(`Band.IsIdyll S`) obtained from bijectivity of `U.canonicalUnitsHom` and `hFiner`. -/
noncomputable def subbandKrasnerCompletionEquivOfUnitsBijective (S : Subband C) [Band.IsIdyll S]
    (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (hbij : Function.Bijective U.canonicalUnitsHom) : S ≃ᵇ U.KrasnerCompletion :=
  subbandKrasnerCompletionEquiv S tC hClosed U hFiner
    (U.bijective_canonicalHom_iff_bijective_canonicalUnitsHom.mpr hbij)

/-- Forward evaluation of `subbandKrasnerCompletionEquivOfUnitsBijective`. -/
@[simp, grind =] lemma subbandKrasnerCompletionEquivOfUnitsBijective_apply (S : Subband C)
    [Band.IsIdyll S] (tC : TopologicalSpace C)
    (hClosed : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → C) (@Pi.topologicalSpace _ _ fun _ ↦ tC) (nullLocus C r))
    {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration S Λ)
    (hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val tC)
    (hbij : Function.Bijective U.canonicalUnitsHom) (a : S) :
    subbandKrasnerCompletionEquivOfUnitsBijective S tC hClosed U hFiner hbij a =
      U.canonicalHom a :=
  subbandKrasnerCompletionEquiv_apply S tC hClosed U hFiner _ a

end SubbandReconstruction

/-! ### Concrete Non-Vacuity Witness -/

namespace BandFiltration

/-- Constant trivial filtration `i ↦ ⊥` on any band `B` over any preordered index set `Λ`. -/
def bot (B : Type u) [Band B] (Λ : Type v) [Preorder Λ] : BandFiltration B Λ where
  subgroup _ := ⊥
  antitone' _ _ _ := le_rfl

/-- Evaluation of `BandFiltration.bot`. -/
@[simp, grind =] lemma bot_apply (B : Type u) [Band B] (Λ : Type v) [Preorder Λ] (i : Λ) :
    bot B Λ i = ⊥ := by rfl

/-- Non-vacuity witness: the three-element idyll subband `Band.signSubbandRat` ($\{0, 1, -1\}
\subseteq \mathbb{Q}$, which does not arise from any Krasner hyperring) equipped with
`BandFiltration.bot` over `ℕ` satisfies all hypotheses of
`subbandKrasnerCompletionEquivOfUnitsBijective` inside `ℚ` and reconstructs canonically as a
nontrivial idyll. -/
theorem exists_nontrivial_reconstructed_filtered_subband :
    let U := BandFiltration.bot Band.signSubbandRat ℕ
    Nontrivial U.KrasnerCompletion ∧
      ∃ e : Band.signSubbandRat ≃ᵇ U.KrasnerCompletion, ∀ a, e a = U.canonicalHom a := by
  let U := BandFiltration.bot Band.signSubbandRat ℕ
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have _ : ContinuousAdd ℚ := ⟨continuous_of_discreteTopology⟩
  have _ : T1Space ℚ := inferInstance
  have hClosedQ : ∀ r : ℕ, 1 ≤ r →
      @IsClosed (Fin r → ℚ) (@Pi.topologicalSpace _ _ fun _ ↦ ⊥) (nullLocus ℚ r) :=
    fun r _ ↦ @isClosed_nullLocus_commRing ℚ _ ⊥ _ _ r
  have hFiner : U.topology ≤ TopologicalSpace.induced Subtype.val (⊥ : TopologicalSpace ℚ) := by
    rw [U.topology_le_iff_forall_ne_zero]
    intro a _ s hs
    refine ⟨0, ?_⟩
    rintro b hb
    rcases U.mem_orbitSet_iff.mp hb with ⟨u, hu, rfl⟩
    rw [bot_apply, Subgroup.mem_bot] at hu; subst hu
    simpa using @self_mem_of_mem_nhds Band.signSubbandRat
      (TopologicalSpace.induced Subtype.val (⊥ : TopologicalSpace ℚ)) a s hs
  have hUnitsBij : Function.Bijective U.canonicalUnitsHom := by
    refine ⟨U.injective_canonicalUnitsHom_iff.mpr (by simp [U]), fun ξ ↦ ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (ξ 0)
    refine ⟨u, UnitQuotientLimit.ext fun n ↦ ?_⟩
    have h0n : 0 ≤ n := Nat.zero_le n
    have htr : GroupQuotient.mapInclusion (U.antitone h0n) (ξ n) = ξ 0 := ξ.2 h0n
    have hinj : Function.Injective (GroupQuotient.mapInclusion (U.antitone h0n)) := by
      intro x y hxy
      revert hxy
      refine QuotientGroup.induction_on x fun gx ↦ QuotientGroup.induction_on y fun gy hxy ↦ ?_
      rw [GroupQuotient.mapInclusion_mk, GroupQuotient.mapInclusion_mk, QuotientGroup.eq] at hxy
      rw [QuotientGroup.eq]
      simpa [U] using hxy
    exact hinj (by simp [← hu, htr])
  let e := subbandKrasnerCompletionEquivOfUnitsBijective Band.signSubbandRat ⊥ hClosedQ U hFiner
    hUnitsBij
  exact ⟨e.symm.nontrivial, e,
    subbandKrasnerCompletionEquivOfUnitsBijective_apply Band.signSubbandRat ⊥ hClosedQ U hFiner
      hUnitsBij⟩

end BandFiltration

end Papers.arxiv_2609_00820

end
