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

public import Mathlib.Topology.Algebra.Field
public import Papers.arxiv_2609_00820.FilteredBand

/-!
# Partial-Field Bands and Multiplicative Reconstruction

This module formalizes the general partial-field band construction and reconstruction theorem from
Section 3.3 of Toshiro Hiranouchi, *"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **Partial-field subbands $B_G = G \cup \{0\}$ (`partialFieldSubband`, `PartialFieldBand`)**:
   for any field `K` and multiplicative subgroup `G : Subgroup Kˣ` containing `-1`, the subband
   $B_G = G \cup \{0\} \subseteq K$ with multiplication and null ideal inherited from the field
   band `K` (`Band.ofCommRing`), its `Band.IsIdyll` instance (`instIsIdyllPartialFieldBand`) via
   `Subband.isIdyll`, the canonical unit-group isomorphism $G \simeq^* B_G^\times$
   (`partialFieldUnitsEquiv`), and explicit null-ideal characterizations
   (`partialFieldBand_sum_of_mem_nullIdeal_iff`, `partialFieldBand_mem_nullSet_iff`,
   `partialFieldBand_mem_nullIdeal_iff`).
2. **Abelian group filtrations (`GroupFiltration`)**: decreasing subgroup filtrations
   $\mathcal{U} = (U_i)_{i \in \Lambda}$ of an abelian group `G`, their inverse-limit quotient
   group $\varprojlim_{i \in \Lambda} G / U_i$ (`GroupFiltration.QuotientLimit`), canonical
   homomorphism `GroupFiltration.canonicalHom`, coset neighborhoods `GroupFiltration.orbitSet`,
   filtration topology `GroupFiltration.topology`, and transport along `partialFieldUnitsEquiv` to
   a band filtration on `PartialFieldBand G hG` (`GroupFiltration.toBandFiltration`).
3. **Partial-field Krasner reconstruction (`partialFieldKrasnerEquiv`,
   `exists_bandEquiv_partialField_canonicalHom`)**: over any Hausdorff topological field `K`, if
   $G \to \varprojlim_{i \in \Lambda} G / U_i$ is bijective and the filtration topology on `G` is
   at least as fine as the subspace topology from `K`, then the canonical morphism
   $B_G \to \varprojlim_{i \in \Lambda} B_G / U_i$ is an isomorphism of bands.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - Section 3.3 (partial-field band $B_G = G \cup \{0\}$ and idyll property):
    `Papers.arxiv_2609_00820.partialFieldSubband`,
    `Papers.arxiv_2609_00820.PartialFieldBand`,
    `Papers.arxiv_2609_00820.instIsIdyllPartialFieldBand`,
    `Papers.arxiv_2609_00820.partialFieldUnitsEquiv`,
    `Papers.arxiv_2609_00820.partialFieldBand_sum_of_mem_nullIdeal_iff`,
    `Papers.arxiv_2609_00820.partialFieldBand_mem_nullSet_iff`,
    `Papers.arxiv_2609_00820.partialFieldBand_mem_nullIdeal_iff`.
  - `\label{cor:partial-field-reconstruction}`:
    `Papers.arxiv_2609_00820.GroupFiltration`,
    `Papers.arxiv_2609_00820.GroupFiltration.QuotientLimit`,
    `Papers.arxiv_2609_00820.GroupFiltration.canonicalHom`,
    `Papers.arxiv_2609_00820.GroupFiltration.orbitSet`,
    `Papers.arxiv_2609_00820.GroupFiltration.topology`,
    `Papers.arxiv_2609_00820.GroupFiltration.toBandFiltration`,
    `Papers.arxiv_2609_00820.GroupFiltration.unitQuotientLimitMulEquiv`,
    `Papers.arxiv_2609_00820.GroupFiltration.toBandFiltration_topology_le`,
    `Papers.arxiv_2609_00820.partialFieldKrasnerEquiv`,
    `Papers.arxiv_2609_00820.exists_bandEquiv_partialField_canonicalHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00820

open scoped Band Topology

universe u v w

section TopologyHelpers

private lemma nhds_induced_bot {X Y : Type*} (f : X → Y) (x : X) :
    @nhds X (TopologicalSpace.induced f ⊥) x = Filter.principal (f ⁻¹' {f x}) := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  rw [nhds_induced, nhds_discrete, Filter.comap_pure]

private lemma isOpen_induced_bot {X Y : Type*} (f : X → Y) (s : Set Y) :
    @IsOpen X (TopologicalSpace.induced f ⊥) (f ⁻¹' s) := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  exact isOpen_induced (isOpen_discrete s)

private lemma isClosed_of_le_induced_bot {X Y : Type*} [tX : TopologicalSpace X] (f : X → Y)
    (hle : tX ≤ TopologicalSpace.induced f ⊥) (s : Set Y) : IsClosed (f ⁻¹' s) := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  exact (isClosed_discrete s).preimage (continuous_iff_le_induced.mpr hle)

end TopologyHelpers

/-! ### Partial-Field Subbands $B_G = G \cup \{0\}$ -/

section PartialFieldBand
variable {K : Type u} [Field K]

/-- For a field `K` and a multiplicative subgroup `G : Subgroup Kˣ` containing `-1`, the
partial-field subband `partialFieldSubband G hG : Subband K` has carrier
$G \cup \{0\} \subseteq K$. -/
def partialFieldSubband (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) : Subband K where
  carrier := {x : K | x = 0 ∨ ∃ u ∈ G, (u : K) = x}
  one_mem' := Or.inr ⟨1, G.one_mem, Units.val_one⟩
  mul_mem' := by
    rintro x y (rfl | ⟨u, hu, rfl⟩) (rfl | ⟨v, hv, rfl⟩)
    · exact Or.inl (zero_mul 0)
    · exact Or.inl (zero_mul _)
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨u * v, G.mul_mem hu hv, Units.val_mul u v⟩
  zero_mem' := Or.inl rfl
  eps_mem' := by
    rw [eps_ofCommRing]
    exact Or.inr ⟨-1, hG, by simp⟩

/-- Carrier unfolding lemma for `partialFieldSubband`. -/
lemma partialFieldSubband_def (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) :
    (partialFieldSubband G hG : Set K) = {x : K | x = 0 ∨ ∃ u ∈ G, (u : K) = x} := by rfl

/-- Membership in `partialFieldSubband G hG` holds iff the element of `K` is `0` or lies in the
subgroup `G ≤ Kˣ`. -/
@[simp, grind =] theorem mem_partialFieldSubband_iff {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    {x : K} :
    x ∈ partialFieldSubband G hG ↔ x = 0 ∨ ∃ u ∈ G, (u : K) = x := by rfl

/-- Carrier type $B_G = G \cup \{0\}$ of the partial-field band associated with a subgroup
`G : Subgroup Kˣ` containing `-1`. -/
abbrev PartialFieldBand (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) : Type u :=
  ↥(partialFieldSubband G hG)

/-- The partial-field subband `partialFieldSubband G hG` is closed under multiplicative inversion
in `K`. -/
theorem inv_mem_partialFieldSubband {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    {x : K} (hx : x ∈ partialFieldSubband G hG) :
    x⁻¹ ∈ partialFieldSubband G hG := by
  rw [mem_partialFieldSubband_iff] at hx ⊢
  rcases hx with rfl | ⟨u, hu, rfl⟩
  · exact Or.inl inv_zero
  · exact Or.inr ⟨u⁻¹, G.inv_mem hu, Units.val_inv_eq_inv_val u⟩

/-- Every partial-field band `PartialFieldBand G hG` over a field `K` is an idyll
(`Band.IsIdyll`). -/
instance instIsIdyllPartialFieldBand (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) :
    Band.IsIdyll (PartialFieldBand G hG) :=
  (partialFieldSubband G hG).isIdyll fun a ha ha0 ↦
    ⟨a⁻¹, inv_mem_partialFieldSubband ha, mul_inv_cancel₀ ha0⟩

/-- Additive band inversion `Band.addInv` on `PartialFieldBand G hG` coerces to field negation in
`K`. -/
@[grind =] theorem coe_addInv_partialFieldBand {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    (a : PartialFieldBand G hG) :
    ((Band.addInv a : PartialFieldBand G hG) : K) = -(a : K) := by
  rw [(partialFieldSubband G hG).coe_addInv, Band.addInv_ofCommRing]

/-- The distinguished additive sign `Band.eps` of `PartialFieldBand G hG` coerces to `-1 : K`. -/
theorem coe_eps_partialFieldBand (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) :
    ((Band.eps (PartialFieldBand G hG) : PartialFieldBand G hG) : K) = -1 := by
  rw [(partialFieldSubband G hG).coe_eps, eps_ofCommRing]

/-- Canonical multiplicative isomorphism $G \simeq^* B_G^\times$ identifying `G : Subgroup Kˣ` with
the unit group `(PartialFieldBand G hG)ˣ` of the partial-field band. -/
noncomputable def partialFieldUnitsEquiv (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) :
    G ≃* (PartialFieldBand G hG)ˣ where
  toFun g :=
    { val := ⟨(g.1 : K), Or.inr ⟨g.1, g.2, rfl⟩⟩
      inv := ⟨((g.1⁻¹ : Kˣ) : K), Or.inr ⟨g.1⁻¹, G.inv_mem g.2, rfl⟩⟩
      val_inv := Subtype.ext <| Units.mul_inv g.1
      inv_val := Subtype.ext <| Units.inv_mul g.1 }
  invFun u :=
    let uK : Kˣ := Units.map (partialFieldSubband G hG).toSubmonoidWithZero.subtype.toMonoidHom u
    have huK : (uK : K) = ((u : PartialFieldBand G hG) : K) :=
      SubmonoidWithZero.subtype_apply (u : PartialFieldBand G hG)
    ⟨uK, by
      rcases u.1.2 with h0 | ⟨v, hv, hvu⟩
      · exact False.elim (uK.ne_zero (huK.trans h0))
      · have hv_eq : v = uK := Units.ext (hvu.trans huK.symm)
        rwa [← hv_eq]⟩
  left_inv g := Subtype.ext <| Units.ext <|
    SubmonoidWithZero.subtype_apply (⟨(g.1 : K), Or.inr ⟨g.1, g.2, rfl⟩⟩ : PartialFieldBand G hG)
  right_inv u := Units.ext <| Subtype.ext <|
    SubmonoidWithZero.subtype_apply (u : PartialFieldBand G hG)
  map_mul' _ _ := Units.ext <| Subtype.ext rfl

/-- Forward coercion of `partialFieldUnitsEquiv` into the ambient field `K`. -/
@[simp, grind =] theorem coe_partialFieldUnitsEquiv_apply {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    (g : G) :
    (((partialFieldUnitsEquiv G hG g : (PartialFieldBand G hG)ˣ) :
      PartialFieldBand G hG) : K) = (g.1 : K) := by rfl

/-- Inverse coercion of `partialFieldUnitsEquiv` into the ambient field `K`. -/
@[simp, grind =] theorem val_coe_partialFieldUnitsEquiv_symm_apply {G : Subgroup Kˣ}
    {hG : (-1 : Kˣ) ∈ G} (u : (PartialFieldBand G hG)ˣ) :
    ((((partialFieldUnitsEquiv G hG).symm u : G) : Kˣ) : K) =
      ((u : PartialFieldBand G hG) : K) :=
  SubmonoidWithZero.subtype_apply (u : PartialFieldBand G hG)

/-- Evaluation homomorphism `PointedFormalSum (PartialFieldBand G hG) →+* K` summing a pointed
formal sum in $B_G^+$ inside the ambient field `K`. -/
noncomputable def partialFieldEvalSum (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) :
    PointedFormalSum (PartialFieldBand G hG) →+* K :=
  PointedFormalSum.lift (partialFieldSubband G hG).toSubmonoidWithZero.subtype

/-- Unfolding lemma for `partialFieldEvalSum`. -/
lemma partialFieldEvalSum_def (G : Subgroup Kˣ) (hG : (-1 : Kˣ) ∈ G) :
    partialFieldEvalSum G hG =
      PointedFormalSum.lift (partialFieldSubband G hG).toSubmonoidWithZero.subtype := by rfl

/-- Evaluation of `partialFieldEvalSum` on a generator `PointedFormalSum.of a`. -/
@[simp, grind =] lemma partialFieldEvalSum_of {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    (a : PartialFieldBand G hG) :
    partialFieldEvalSum G hG (PointedFormalSum.of a) = (a : K) := by
  rw [partialFieldEvalSum_def, PointedFormalSum.lift_of, SubmonoidWithZero.subtype_apply]

/-- In `PartialFieldBand G hG`, a multiset belongs to `Band.nullSet` iff the sum of its coerced
entries in `K` is `0`. -/
theorem partialFieldBand_mem_nullSet_iff {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    {m : Multiset (PartialFieldBand G hG)} :
    m ∈ Band.nullSet ↔ (m.map Subtype.val).sum = 0 := by
  rw [(partialFieldSubband G hG).mem_nullSet_iff, Band.mem_nullSet_ofCommRing_iff]

/-- In `PartialFieldBand G hG`, a finite formal sum `∑ i ∈ t, PointedFormalSum.of (a i)` belongs
to `Band.nullIdeal` iff the sum `∑ i ∈ t, (a i : K)` vanishes in `K`. -/
theorem partialFieldBand_sum_of_mem_nullIdeal_iff {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    {ι : Type*} {t : Finset ι} {a : ι → PartialFieldBand G hG} :
    (∑ i ∈ t, PointedFormalSum.of (a i)) ∈ Band.nullIdeal (PartialFieldBand G hG) ↔
      ∑ i ∈ t, (a i : K) = 0 := by
  rw [(partialFieldSubband G hG).sum_of_mem_nullIdeal_iff,
    Band.sum_of_mem_nullIdeal_ofCommRing_iff]

/-- Explicit characterization of the null ideal $N_{B_G} \subseteq B_G^+$: a pointed formal sum
`s` is null iff it can be written as a finite formal sum `∑ i : Fin r, PointedFormalSum.of (a i)`
whose sum in `K` is `0`. -/
theorem partialFieldBand_mem_nullIdeal_iff {G : Subgroup Kˣ} {hG : (-1 : Kˣ) ∈ G}
    {s : PointedFormalSum (PartialFieldBand G hG)} :
    s ∈ Band.nullIdeal (PartialFieldBand G hG) ↔
      ∃ (r : ℕ) (a : Fin r → PartialFieldBand G hG),
        ∑ i, PointedFormalSum.of (a i) = s ∧ ∑ i, (a i : K) = 0 := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨r, _, a, rfl⟩ := PointedFormalSum.exists_fin_sum_of s
    exact ⟨r, a, rfl, partialFieldBand_sum_of_mem_nullIdeal_iff.mp hs⟩
  · rintro ⟨r, a, rfl, hsum⟩
    exact partialFieldBand_sum_of_mem_nullIdeal_iff.mpr hsum

end PartialFieldBand

/-! ### Abelian Group Filtrations and Transport to `PartialFieldBand` -/

/-- A decreasing filtration $\mathcal{U} = (U_i)_{i \in \Lambda}$ of an abelian group `G` by
subgroups `U i : Subgroup G` satisfying $U_j \le U_i$ whenever $i \le j$. -/
structure GroupFiltration (G : Type u) [CommGroup G] (Λ : Type v) [Preorder Λ] where
  /-- Subgroup $U_i \le G$ at filtration index `i : Λ`. -/
  subgroup : Λ → Subgroup G
  /-- Antitonicity $i \le j \implies U_j \le U_i$ of the subgroup family. -/
  antitone' : Antitone subgroup

namespace GroupFiltration

section Basic
variable {G : Type u} [CommGroup G] {Λ : Type v} [Preorder Λ]

/-- `FunLike` coercion evaluating `U : GroupFiltration G Λ` at `i : Λ` to `U i : Subgroup G`. -/
instance instFunLike : FunLike (GroupFiltration G Λ) Λ (Subgroup G) where
  coe U := U.subgroup
  coe_injective U₁ U₂ h := by cases U₁; cases U₂; congr

/-- Coercing `U : GroupFiltration G Λ` equals `U.subgroup`. -/
@[simp] lemma subgroup_eq_coe (U : GroupFiltration G Λ) : U.subgroup = ⇑U := by rfl

/-- Evaluating `GroupFiltration.mk subgroup h` recovers `subgroup`. -/
@[simp] lemma coe_mk (subgroup : Λ → Subgroup G) (h : Antitone subgroup) :
    ⇑(GroupFiltration.mk subgroup h) = subgroup := by rfl

/-- Pointwise evaluation of `GroupFiltration.mk`. -/
@[simp, grind =] lemma mk_apply (subgroup : Λ → Subgroup G) (h : Antitone subgroup) (i : Λ) :
    GroupFiltration.mk subgroup h i = subgroup i := by rfl

/-- Two filtrations of `G` indexed by `Λ` are equal if they agree at every index `i : Λ`. -/
@[ext] theorem ext {U₁ U₂ : GroupFiltration G Λ} (h : ∀ i : Λ, U₁ i = U₂ i) : U₁ = U₂ :=
  DFunLike.ext U₁ U₂ h

/-- Antitonicity of a group filtration: `i ≤ j → U j ≤ U i`. -/
theorem antitone (U : GroupFiltration G Λ) ⦃i j : Λ⦄ (hij : i ≤ j) : U j ≤ U i := U.antitone' hij

/-! #### Inverse Limit of Quotient Groups and Canonical Homomorphism -/

/-- Inverse limit $\varprojlim_{i \in \Lambda} G / U_i$ of the quotient groups associated with a
group filtration `U : GroupFiltration G Λ`. -/
@[expose] def QuotientLimit (U : GroupFiltration G Λ) : Type (max v u) :=
  {ξ : ∀ i : Λ, G ⧸ U i //
    ∀ ⦃i j : Λ⦄ (h : i ≤ j), GroupQuotient.mapInclusion (U.antitone h) (ξ j) = ξ i}

/-- Coercion of `ξ : U.QuotientLimit` to its coordinate family `∀ i : Λ, G ⧸ U i`. -/
instance instCoeFunQuotientLimit (U : GroupFiltration G Λ) :
    CoeFun U.QuotientLimit (fun _ ↦ ∀ i : Λ, G ⧸ U i) := ⟨Subtype.val⟩

/-- Two elements of `U.QuotientLimit` are equal if they agree at every coordinate `i : Λ`. -/
@[ext] theorem QuotientLimit.ext {U : GroupFiltration G Λ} {ξ₁ ξ₂ : U.QuotientLimit}
    (h : ∀ i : Λ, ξ₁ i = ξ₂ i) : ξ₁ = ξ₂ := Subtype.ext (funext h)

/-- Compatibility equation for coordinates of `ξ : U.QuotientLimit`. -/
@[simp, grind =] lemma QuotientLimit.mapInclusion_eq {U : GroupFiltration G Λ}
    (ξ : U.QuotientLimit) {i j : Λ} (hij : i ≤ j) :
    GroupQuotient.mapInclusion (U.antitone hij) (ξ j) = ξ i := ξ.2 hij

/-- Identity element `(1)_i` in `U.QuotientLimit`. -/
instance instOneQuotientLimit (U : GroupFiltration G Λ) : One U.QuotientLimit :=
  ⟨⟨1, fun _ _ hij ↦ map_one (GroupQuotient.mapInclusion (U.antitone hij))⟩⟩

/-- Coordinatewise multiplication on `U.QuotientLimit`. -/
instance instMulQuotientLimit (U : GroupFiltration G Λ) : Mul U.QuotientLimit :=
  ⟨fun ξ₁ ξ₂ ↦ ⟨ξ₁.1 * ξ₂.1, fun _ _ hij ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, ξ₁.2 hij, ξ₂.2 hij]⟩⟩

/-- Coordinatewise inverse on `U.QuotientLimit`. -/
instance instInvQuotientLimit (U : GroupFiltration G Λ) : Inv U.QuotientLimit :=
  ⟨fun ξ ↦ ⟨ξ.1⁻¹, fun _ _ hij ↦ by rw [Pi.inv_apply, Pi.inv_apply, map_inv, ξ.2 hij]⟩⟩

/-- Coordinatewise division on `U.QuotientLimit`. -/
instance instDivQuotientLimit (U : GroupFiltration G Λ) : Div U.QuotientLimit :=
  ⟨fun ξ₁ ξ₂ ↦ ⟨ξ₁.1 / ξ₂.1, fun _ _ hij ↦ by
    rw [Pi.div_apply, Pi.div_apply, map_div, ξ₁.2 hij, ξ₂.2 hij]⟩⟩

/-- Coordinatewise natural-number power on `U.QuotientLimit`. -/
instance instPowNatQuotientLimit (U : GroupFiltration G Λ) : Pow U.QuotientLimit ℕ :=
  ⟨fun ξ n ↦ ⟨ξ.1 ^ n, fun _ _ hij ↦ by rw [Pi.pow_apply, Pi.pow_apply, map_pow, ξ.2 hij]⟩⟩

/-- Coordinatewise integer power on `U.QuotientLimit`. -/
instance instPowIntQuotientLimit (U : GroupFiltration G Λ) : Pow U.QuotientLimit ℤ :=
  ⟨fun ξ z ↦ ⟨ξ.1 ^ z, fun i j hij ↦ by
    change GroupQuotient.mapInclusion (U.antitone hij) (ξ j ^ z) = ξ i ^ z
    rw [map_zpow, ξ.2 hij]⟩⟩

/-- Abelian group structure on `U.QuotientLimit`. -/
instance instCommGroupQuotientLimit (U : GroupFiltration G Λ) : CommGroup U.QuotientLimit :=
  (Subtype.coe_injective :
      Function.Injective (Subtype.val : U.QuotientLimit → ∀ i : Λ, G ⧸ U i))
    |>.commGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)

/-- Identity element evaluates to `1` at every coordinate. -/
@[simp] lemma QuotientLimit.one_apply (U : GroupFiltration G Λ) (i : Λ) :
    (1 : U.QuotientLimit) i = 1 := by rfl

/-- Multiplication in `U.QuotientLimit` is coordinatewise. -/
@[simp, grind =] lemma QuotientLimit.mul_apply {U : GroupFiltration G Λ}
    (ξ₁ ξ₂ : U.QuotientLimit) (i : Λ) : (ξ₁ * ξ₂) i = ξ₁ i * ξ₂ i := by rfl

/-- Inversion in `U.QuotientLimit` is coordinatewise. -/
@[simp, grind =] lemma QuotientLimit.inv_apply {U : GroupFiltration G Λ}
    (ξ : U.QuotientLimit) (i : Λ) : ξ⁻¹ i = (ξ i)⁻¹ := by rfl

/-- Division in `U.QuotientLimit` is coordinatewise. -/
@[simp, grind =] lemma QuotientLimit.div_apply {U : GroupFiltration G Λ}
    (ξ₁ ξ₂ : U.QuotientLimit) (i : Λ) : (ξ₁ / ξ₂) i = ξ₁ i / ξ₂ i := by rfl

/-- Canonical group homomorphism $G \to \varprojlim_{i \in \Lambda} G / U_i$ sending `g : G` to
`(QuotientGroup.mk g)_i`. -/
def canonicalHom (U : GroupFiltration G Λ) : G →* U.QuotientLimit where
  toFun g :=
    ⟨fun _ ↦ QuotientGroup.mk g, fun _ _ hij ↦ GroupQuotient.mapInclusion_mk (U.antitone hij) g⟩
  map_one' := QuotientLimit.ext fun i ↦ QuotientGroup.mk_one (U i)
  map_mul' _ _ := QuotientLimit.ext fun _ ↦ rfl

/-- Unfolding lemma for `GroupFiltration.canonicalHom`. -/
lemma canonicalHom_def (U : GroupFiltration G Λ) (g : G) :
    (U.canonicalHom g : ∀ i : Λ, G ⧸ U i) = fun _ ↦ QuotientGroup.mk g := by rfl

/-- Coordinatewise evaluation of `GroupFiltration.canonicalHom`. -/
@[simp, grind =] theorem canonicalHom_apply (U : GroupFiltration G Λ) (g : G) (i : Λ) :
    U.canonicalHom g i = QuotientGroup.mk g := by rfl

/-- The kernel of `U.canonicalHom` is the intersection `⨅ i : Λ, U i`. -/
@[simp] theorem ker_canonicalHom (U : GroupFiltration G Λ) :
    U.canonicalHom.ker = ⨅ i : Λ, U i := by
  ext g
  simp only [MonoidHom.mem_ker, QuotientLimit.ext_iff, canonicalHom_apply,
    QuotientLimit.one_apply, QuotientGroup.eq_one_iff, Subgroup.mem_iInf]

/-- `U.canonicalHom` is injective iff the subgroup intersection `⨅ i : Λ, U i` is trivial. -/
theorem injective_canonicalHom_iff (U : GroupFiltration G Λ) :
    Function.Injective U.canonicalHom ↔ (⨅ i : Λ, U i) = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_canonicalHom]

/-! #### Coset Neighborhoods and Filtration Topology on `G` -/

/-- Multiplicative `U i`-coset neighborhood $g U_i = \{h \in G \mid \exists u \in U_i,\; h = g u\}$
of `g : G` at filtration level `i : Λ`. -/
def orbitSet (U : GroupFiltration G Λ) (i : Λ) (g : G) : Set G :=
  {h : G | ∃ u ∈ U i, h = g * u}

/-- Unfolding lemma for `GroupFiltration.orbitSet`. -/
lemma orbitSet_def (U : GroupFiltration G Λ) (i : Λ) (g : G) :
    U.orbitSet i g = {h : G | ∃ u ∈ U i, h = g * u} := by rfl

/-- Membership characterization for `GroupFiltration.orbitSet`. -/
@[simp, grind =] theorem mem_orbitSet_iff {U : GroupFiltration G Λ} {i : Λ} {g h : G} :
    h ∈ U.orbitSet i g ↔ ∃ u ∈ U i, h = g * u := by rfl

/-- Every element `g : G` belongs to its own coset `U.orbitSet i g`. -/
theorem self_mem_orbitSet (U : GroupFiltration G Λ) (i : Λ) (g : G) : g ∈ U.orbitSet i g :=
  ⟨1, (U i).one_mem, by simp⟩

/-- At the identity `1 : G`, `U.orbitSet i 1` coincides with `(U i : Set G)`. -/
@[simp] theorem orbitSet_one (U : GroupFiltration G Λ) (i : Λ) :
    U.orbitSet i 1 = (U i : Set G) := by
  ext h
  simp only [mem_orbitSet_iff, one_mul, SetLike.mem_coe]
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun hh ↦ ⟨h, hh, rfl⟩⟩

/-- `U.orbitSet i g` is the fiber of `QuotientGroup.mk' (U i)` over `QuotientGroup.mk' (U i) g`. -/
theorem orbitSet_eq_preimage_mk (U : GroupFiltration G Λ) (i : Λ) (g : G) :
    U.orbitSet i g = QuotientGroup.mk' (U i) ⁻¹' {QuotientGroup.mk' (U i) g} := by
  ext h
  rw [mem_orbitSet_iff, Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq]
  refine ⟨?_, fun hmem ↦ ⟨g⁻¹ * h, ?_, by simp⟩⟩
  · rintro ⟨u, hu, rfl⟩
    have hinv : (g * u)⁻¹ * g = u⁻¹ := by simp [mul_comm]
    rw [hinv]
    exact (U i).inv_mem hu
  · have hinv : (h⁻¹ * g)⁻¹ = g⁻¹ * h := by simp
    rw [← hinv]
    exact (U i).inv_mem hmem

/-- Coset neighborhoods shrink as the index grows (`i ≤ j → g U_j ⊆ g U_i`). -/
theorem orbitSet_mono (U : GroupFiltration G Λ) {i j : Λ} (hij : i ≤ j) (g : G) :
    U.orbitSet j g ⊆ U.orbitSet i g := by
  rintro h ⟨u, hu, rfl⟩; exact ⟨u, U.antitone hij hu, rfl⟩

/-- Filtration topology on `G` induced by `U : GroupFiltration G Λ`, defined as the infimum over
`i : Λ` of the pullback of the discrete topology `⊥` along `QuotientGroup.mk' (U i)`. -/
@[instance_reducible]
def topology (U : GroupFiltration G Λ) : TopologicalSpace G :=
  ⨅ i : Λ, TopologicalSpace.induced (QuotientGroup.mk' (U i)) ⊥

/-- Unfolding lemma for `GroupFiltration.topology`. -/
lemma topology_def (U : GroupFiltration G Λ) :
    U.topology = ⨅ i : Λ, TopologicalSpace.induced (QuotientGroup.mk' (U i)) ⊥ := by rfl

/-- Explicit filter formula for neighborhoods in `U.topology` as the infimum of principal filters
on `U.orbitSet i g`. -/
theorem nhds_eq_iInf_principal (U : GroupFiltration G Λ) (g : G) :
    @nhds G U.topology g = ⨅ i : Λ, Filter.principal (U.orbitSet i g) := by
  rw [topology_def, nhds_iInf]; refine iInf_congr fun i ↦ ?_
  rw [nhds_induced_bot, orbitSet_eq_preimage_mk]

/-- Every coset `U.orbitSet i g` is open in `U.topology`. -/
theorem isOpen_orbitSet (U : GroupFiltration G Λ) (i : Λ) (g : G) :
    @IsOpen G U.topology (U.orbitSet i g) := by
  have hle : U.topology ≤ TopologicalSpace.induced (QuotientGroup.mk' (U i)) ⊥ := by
    rw [topology_def]
    exact iInf_le _ i
  rw [orbitSet_eq_preimage_mk]; exact hle _ (isOpen_induced_bot _ _)

/-- Every coset `U.orbitSet i g` is closed in `U.topology`. -/
theorem isClosed_orbitSet (U : GroupFiltration G Λ) (i : Λ) (g : G) :
    @IsClosed G U.topology (U.orbitSet i g) := by
  have hle : U.topology ≤ TopologicalSpace.induced (QuotientGroup.mk' (U i)) ⊥ := by
    rw [topology_def]
    exact iInf_le _ i
  rw [orbitSet_eq_preimage_mk]
  exact @isClosed_of_le_induced_bot G _ U.topology (QuotientGroup.mk' (U i)) hle _

/-- Over a nonempty directed index set `Λ`, the cosets `U.orbitSet i g` (`i : Λ`) form a
neighborhood basis of `g` in `U.topology`. -/
theorem hasBasis_nhds [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : GroupFiltration G Λ) (g : G) :
    (@nhds G U.topology g).HasBasis (fun _ : Λ ↦ True) (fun i ↦ U.orbitSet i g) := by
  rw [nhds_eq_iInf_principal]
  have hDir : Directed (· ≥ ·) (fun i : Λ ↦ Filter.principal (U.orbitSet i g)) := fun i j ↦
    let ⟨k, hik, hjk⟩ := exists_ge_ge i j
    ⟨k, Filter.principal_mono.mpr (U.orbitSet_mono hik g),
      Filter.principal_mono.mpr (U.orbitSet_mono hjk g)⟩
  refine ⟨fun s ↦ ?_⟩
  rw [Filter.mem_iInf_of_directed hDir]; simp only [Filter.mem_principal, true_and]

/-- Basis criterion for `U.topology ≤ t` over a nonempty directed index set `Λ`: every
`t`-neighborhood of `g` contains some coset `U.orbitSet i g`. -/
theorem topology_le_iff [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : GroupFiltration G Λ)
    (t : TopologicalSpace G) :
    U.topology ≤ t ↔ ∀ g : G, ∀ s ∈ @nhds G t g, ∃ i : Λ, U.orbitSet i g ⊆ s := by
  rw [le_iff_nhds]
  refine forall_congr' fun g ↦ ⟨fun hle s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · simpa using (U.hasBasis_nhds g).mem_iff.mp (hle hs)
  · exact (U.hasBasis_nhds g).mem_iff.mpr (by simpa using h s hs)

end Basic

/-! #### Transport to a Band Filtration on `PartialFieldBand G hG` -/

section ToBandFiltration
variable {K : Type u} [Field K] {G : Subgroup Kˣ} {Λ : Type v} [Preorder Λ]

/-- Transport a group filtration `U : GroupFiltration G Λ` on `G : Subgroup Kˣ` along
`partialFieldUnitsEquiv G hG : G ≃* (PartialFieldBand G hG)ˣ` to a band filtration on
`PartialFieldBand G hG`. -/
noncomputable def toBandFiltration (U : GroupFiltration G Λ) (hG : (-1 : Kˣ) ∈ G) :
    BandFiltration (PartialFieldBand G hG) Λ where
  subgroup i := (U i).map (partialFieldUnitsEquiv G hG).toMonoidHom
  antitone' _ _ hij := Subgroup.map_mono (U.antitone hij)

/-- Unfolding lemma for `GroupFiltration.toBandFiltration`. -/
lemma toBandFiltration_def (U : GroupFiltration G Λ) (hG : (-1 : Kˣ) ∈ G) (i : Λ) :
    U.toBandFiltration hG i = (U i).map (partialFieldUnitsEquiv G hG).toMonoidHom := by rfl

/-- Membership characterization for `GroupFiltration.toBandFiltration`. -/
@[simp, grind =] theorem mem_toBandFiltration_iff {U : GroupFiltration G Λ} {hG : (-1 : Kˣ) ∈ G}
    {i : Λ} {u : (PartialFieldBand G hG)ˣ} :
    u ∈ U.toBandFiltration hG i ↔ (partialFieldUnitsEquiv G hG).symm u ∈ U i := by
  rw [toBandFiltration_def, Subgroup.mem_map]
  exact ⟨fun ⟨g, hg, hgu⟩ ↦ by simpa [← hgu] using hg,
    fun h ↦ ⟨(partialFieldUnitsEquiv G hG).symm u, h,
      (partialFieldUnitsEquiv G hG).apply_symm_apply u⟩⟩

/-- Membership of `partialFieldUnitsEquiv G hG g` in `U.toBandFiltration hG i`. -/
@[grind =] theorem partialFieldUnitsEquiv_mem_toBandFiltration_iff
    {U : GroupFiltration G Λ} {hG : (-1 : Kˣ) ∈ G} {i : Λ} {g : G} :
    partialFieldUnitsEquiv G hG g ∈ U.toBandFiltration hG i ↔ g ∈ U i := by
  rw [mem_toBandFiltration_iff, MulEquiv.symm_apply_apply]

/-- Levelwise multiplicative isomorphism `(PartialFieldBand G hG)ˣ ⧸ U.toBandFiltration hG i ≃*
G ⧸ U i` induced by `(partialFieldUnitsEquiv G hG).symm`. -/
noncomputable def levelQuotientMulEquiv (U : GroupFiltration G Λ) (hG : (-1 : Kˣ) ∈ G) (i : Λ) :
    ((PartialFieldBand G hG)ˣ ⧸ U.toBandFiltration hG i) ≃* (G ⧸ U i) where
  toFun := QuotientGroup.map (U.toBandFiltration hG i) (U i)
    (partialFieldUnitsEquiv G hG).symm.toMonoidHom fun _ hu ↦ mem_toBandFiltration_iff.mp hu
  invFun := QuotientGroup.map (U i) (U.toBandFiltration hG i)
    (partialFieldUnitsEquiv G hG).toMonoidHom fun _ hg ↦
      Subgroup.mem_map_of_mem (partialFieldUnitsEquiv G hG).toMonoidHom hg
  left_inv x := QuotientGroup.induction_on x fun u ↦
    congrArg QuotientGroup.mk ((partialFieldUnitsEquiv G hG).apply_symm_apply u)
  right_inv y := QuotientGroup.induction_on y fun g ↦
    congrArg QuotientGroup.mk ((partialFieldUnitsEquiv G hG).symm_apply_apply g)
  map_mul' := map_mul _

/-- Forward evaluation of `GroupFiltration.levelQuotientMulEquiv` on cosets. -/
@[simp, grind =] lemma levelQuotientMulEquiv_mk (U : GroupFiltration G Λ) (hG : (-1 : Kˣ) ∈ G)
    (i : Λ) (u : (PartialFieldBand G hG)ˣ) :
    U.levelQuotientMulEquiv hG i (QuotientGroup.mk u) =
      QuotientGroup.mk ((partialFieldUnitsEquiv G hG).symm u) := by rfl

/-- Inverse evaluation of `GroupFiltration.levelQuotientMulEquiv` on cosets. -/
@[simp, grind =] lemma levelQuotientMulEquiv_symm_mk (U : GroupFiltration G Λ)
    (hG : (-1 : Kˣ) ∈ G) (i : Λ) (g : G) :
    (U.levelQuotientMulEquiv hG i).symm (QuotientGroup.mk g) =
      QuotientGroup.mk (partialFieldUnitsEquiv G hG g) := by rfl

/-- Canonical multiplicative isomorphism
$\varprojlim_{i \in \Lambda} B_G^\times / U_i \simeq^* \varprojlim_{i \in \Lambda} G / U_i$
commuting with `(U.toBandFiltration hG).canonicalUnitsHom` and `U.canonicalHom`. -/
noncomputable def unitQuotientLimitMulEquiv (U : GroupFiltration G Λ) (hG : (-1 : Kˣ) ∈ G) :
    (U.toBandFiltration hG).UnitQuotientLimit ≃* U.QuotientLimit where
  toFun ξ :=
    ⟨fun i ↦ U.levelQuotientMulEquiv hG i (ξ i), fun i j hij ↦ by
      have hcomm : ∀ x : (PartialFieldBand G hG)ˣ ⧸ U.toBandFiltration hG j,
          GroupQuotient.mapInclusion (U.antitone hij) (U.levelQuotientMulEquiv hG j x) =
            U.levelQuotientMulEquiv hG i
              (GroupQuotient.mapInclusion ((U.toBandFiltration hG).antitone hij) x) :=
        fun x ↦ QuotientGroup.induction_on x fun u ↦ by
          rw [U.levelQuotientMulEquiv_mk, GroupQuotient.mapInclusion_mk,
            GroupQuotient.mapInclusion_mk, U.levelQuotientMulEquiv_mk]
      rw [hcomm, ξ.2 hij]⟩
  invFun η :=
    ⟨fun i ↦ (U.levelQuotientMulEquiv hG i).symm (η i), fun i j hij ↦ by
      have hcomm : ∀ y : G ⧸ U j,
          GroupQuotient.mapInclusion ((U.toBandFiltration hG).antitone hij)
              ((U.levelQuotientMulEquiv hG j).symm y) =
            (U.levelQuotientMulEquiv hG i).symm
              (GroupQuotient.mapInclusion (U.antitone hij) y) :=
        fun y ↦ QuotientGroup.induction_on y fun g ↦ by
          rw [U.levelQuotientMulEquiv_symm_mk, GroupQuotient.mapInclusion_mk,
            GroupQuotient.mapInclusion_mk, U.levelQuotientMulEquiv_symm_mk]
      rw [hcomm, η.2 hij]⟩
  left_inv ξ := BandFiltration.UnitQuotientLimit.ext fun i ↦
    (U.levelQuotientMulEquiv hG i).symm_apply_apply (ξ i)
  right_inv η := QuotientLimit.ext fun i ↦
    (U.levelQuotientMulEquiv hG i).apply_symm_apply (η i)
  map_mul' _ _ := QuotientLimit.ext fun i ↦ map_mul (U.levelQuotientMulEquiv hG i) _ _

/-- Forward evaluation of `GroupFiltration.unitQuotientLimitMulEquiv`. -/
@[simp, grind =] lemma unitQuotientLimitMulEquiv_apply (U : GroupFiltration G Λ)
    (hG : (-1 : Kˣ) ∈ G) (ξ : (U.toBandFiltration hG).UnitQuotientLimit) (i : Λ) :
    U.unitQuotientLimitMulEquiv hG ξ i = U.levelQuotientMulEquiv hG i (ξ i) := by rfl

/-- Inverse evaluation of `GroupFiltration.unitQuotientLimitMulEquiv`. -/
@[simp, grind =] lemma unitQuotientLimitMulEquiv_symm_apply (U : GroupFiltration G Λ)
    (hG : (-1 : Kˣ) ∈ G) (η : U.QuotientLimit) (i : Λ) :
    (U.unitQuotientLimitMulEquiv hG).symm η i = (U.levelQuotientMulEquiv hG i).symm (η i) := by
  rfl

/-- `U.unitQuotientLimitMulEquiv hG` intertwines `(U.toBandFiltration hG).canonicalUnitsHom` and
`U.canonicalHom` along `partialFieldUnitsEquiv G hG`. -/
@[simp] theorem unitQuotientLimitMulEquiv_canonicalUnitsHom (U : GroupFiltration G Λ)
    (hG : (-1 : Kˣ) ∈ G) (g : G) :
    U.unitQuotientLimitMulEquiv hG
        ((U.toBandFiltration hG).canonicalUnitsHom (partialFieldUnitsEquiv G hG g)) =
      U.canonicalHom g :=
  QuotientLimit.ext fun i ↦ by
    rw [U.unitQuotientLimitMulEquiv_apply, BandFiltration.canonicalUnitsHom_apply,
      U.levelQuotientMulEquiv_mk, MulEquiv.symm_apply_apply, U.canonicalHom_apply]

/-- Inverse commutation law `(U.unitQuotientLimitMulEquiv hG).symm (U.canonicalHom g) =
(U.toBandFiltration hG).canonicalUnitsHom (partialFieldUnitsEquiv G hG g)`. -/
@[simp] theorem unitQuotientLimitMulEquiv_symm_canonicalHom (U : GroupFiltration G Λ)
    (hG : (-1 : Kˣ) ∈ G) (g : G) :
    (U.unitQuotientLimitMulEquiv hG).symm (U.canonicalHom g) =
      (U.toBandFiltration hG).canonicalUnitsHom (partialFieldUnitsEquiv G hG g) :=
  BandFiltration.UnitQuotientLimit.ext fun i ↦ by
    rw [U.unitQuotientLimitMulEquiv_symm_apply, U.canonicalHom_apply,
      U.levelQuotientMulEquiv_symm_mk, BandFiltration.canonicalUnitsHom_apply]

/-- `(U.toBandFiltration hG).canonicalUnitsHom` is bijective iff `U.canonicalHom` is bijective. -/
theorem bijective_canonicalUnitsHom_toBandFiltration_iff (U : GroupFiltration G Λ)
    (hG : (-1 : Kˣ) ∈ G) :
    Function.Bijective (U.toBandFiltration hG).canonicalUnitsHom ↔
      Function.Bijective U.canonicalHom := by
  let eL := (U.unitQuotientLimitMulEquiv hG).toEquiv
  let eG := (partialFieldUnitsEquiv G hG).toEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hComp : ⇑U.canonicalHom = ⇑eL ∘ ⇑(U.toBandFiltration hG).canonicalUnitsHom ∘ ⇑eG :=
      funext fun g ↦ (U.unitQuotientLimitMulEquiv_canonicalUnitsHom hG g).symm
    rw [hComp]
    exact eL.bijective.comp (h.comp eG.bijective)
  · have hComp : ⇑(U.toBandFiltration hG).canonicalUnitsHom =
        ⇑eL.symm ∘ ⇑U.canonicalHom ∘ ⇑eG.symm :=
      funext fun u ↦ by
        change (U.toBandFiltration hG).canonicalUnitsHom u =
          (U.unitQuotientLimitMulEquiv hG).symm
            (U.canonicalHom ((partialFieldUnitsEquiv G hG).symm u))
        rw [U.unitQuotientLimitMulEquiv_symm_canonicalHom hG, MulEquiv.apply_symm_apply]
    rw [hComp]
    exact eL.symm.bijective.comp (h.comp eG.symm.bijective)

/-- If the filtration topology `U.topology` on `G` is finer than the subspace topology inherited
from `(K, tK)`, then the band filtration topology `(U.toBandFiltration hG).topology` on
`PartialFieldBand G hG` is finer than the subspace topology inherited from `tK` (since `0` is
isolated in the band filtration topology). -/
theorem toBandFiltration_topology_le [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : GroupFiltration G Λ) (hG : (-1 : Kˣ) ∈ G) (tK : TopologicalSpace K)
    (hTop : U.topology ≤ TopologicalSpace.induced (fun g : G ↦ ((g.1 : Kˣ) : K)) tK) :
    (U.toBandFiltration hG).topology ≤ TopologicalSpace.induced Subtype.val tK := by
  let tSubB : TopologicalSpace (PartialFieldBand G hG) := TopologicalSpace.induced Subtype.val tK
  rw [(U.toBandFiltration hG).topology_le_iff_forall_ne_zero]
  intro a ha s hs
  obtain ⟨u_a, rfl⟩ := Band.isUnit_iff.mpr ha
  let g : G := (partialFieldUnitsEquiv G hG).symm u_a
  have hga : partialFieldUnitsEquiv G hG g = u_a :=
    (partialFieldUnitsEquiv G hG).apply_symm_apply u_a
  let ι : G → PartialFieldBand G hG := fun g' ↦ (partialFieldUnitsEquiv G hG g' : _)
  have hιg : ι g = (u_a : PartialFieldBand G hG) := congrArg Units.val hga
  have hInd : TopologicalSpace.induced (fun g' : G ↦ ((g'.1 : Kˣ) : K)) tK =
      TopologicalSpace.induced ι tSubB := by
    dsimp only [tSubB]
    rw [induced_compose]
    have hfun : (fun g' : G ↦ ((g'.1 : Kˣ) : K)) = Subtype.val ∘ ι :=
      funext fun g' ↦ (coe_partialFieldUnitsEquiv_apply g').symm
    rw [hfun]
  have hpre : ι ⁻¹' s ∈ @nhds G
      (TopologicalSpace.induced (fun g' : G ↦ ((g'.1 : Kˣ) : K)) tK) g := by
    rw [hInd]
    let _ : TopologicalSpace (PartialFieldBand G hG) := tSubB
    rw [nhds_induced, hιg]
    exact Filter.preimage_mem_comap hs
  obtain ⟨i, hi⟩ := (U.topology_le_iff _).mp hTop g (ι ⁻¹' s) hpre
  refine ⟨i, ?_⟩
  rintro b hb
  rcases (U.toBandFiltration hG).mem_orbitSet_iff.mp hb with ⟨w, hw, rfl⟩
  have hgw : g * (partialFieldUnitsEquiv G hG).symm w ∈ U.orbitSet i g :=
    ⟨(partialFieldUnitsEquiv G hG).symm w, mem_toBandFiltration_iff.mp hw, rfl⟩
  have hmem : ι (g * (partialFieldUnitsEquiv G hG).symm w) ∈ s := hi hgw
  have hι_mul : ι (g * (partialFieldUnitsEquiv G hG).symm w) =
      (u_a : PartialFieldBand G hG) * (w : PartialFieldBand G hG) := by
    change ((partialFieldUnitsEquiv G hG (g * (partialFieldUnitsEquiv G hG).symm w) :
      (PartialFieldBand G hG)ˣ) : PartialFieldBand G hG) = _
    rw [map_mul, hga, MulEquiv.apply_symm_apply, Units.val_mul]
  rwa [← hι_mul]

end ToBandFiltration

end GroupFiltration

/-! ### Partial-Field Krasner Reconstruction -/

section PartialFieldReconstruction
variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
  {G : Subgroup Kˣ} {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]

/-- **Partial-field Krasner reconstruction**: if `K`
is a Hausdorff topological field, `G : Subgroup Kˣ` contains `-1`, `U : GroupFiltration G Λ` is a
filtration over a nonempty directed index set `Λ` such that `U.canonicalHom : G →* U.QuotientLimit`
is bijective, and `U.topology` is at least as fine as the subspace topology inherited from `K`,
then `(U.toBandFiltration hG).canonicalHom` promotes to a canonical isomorphism of bands
$B_G \xrightarrow{\simeq} \varprojlim_{i \in \Lambda} B_G / U_i$. -/
noncomputable def partialFieldKrasnerEquiv (hG : (-1 : Kˣ) ∈ G) (U : GroupFiltration G Λ)
    (hBij : Function.Bijective U.canonicalHom)
    (hTop : U.topology ≤
      TopologicalSpace.induced (fun g : G ↦ ((g.1 : Kˣ) : K)) ‹TopologicalSpace K›) :
    PartialFieldBand G hG ≃ᵇ (U.toBandFiltration hG).KrasnerCompletion :=
  subbandKrasnerCompletionEquivOfUnitsBijective (partialFieldSubband G hG) ‹TopologicalSpace K›
    (fun r _ ↦ isClosed_nullLocus_commRing K r)
    (U.toBandFiltration hG)
    (U.toBandFiltration_topology_le hG ‹TopologicalSpace K› hTop)
    ((U.bijective_canonicalUnitsHom_toBandFiltration_iff hG).mpr hBij)

/-- Forward evaluation of `partialFieldKrasnerEquiv`. -/
@[simp, grind =] theorem partialFieldKrasnerEquiv_apply (hG : (-1 : Kˣ) ∈ G)
    (U : GroupFiltration G Λ) (hBij : Function.Bijective U.canonicalHom)
    (hTop : U.topology ≤
      TopologicalSpace.induced (fun g : G ↦ ((g.1 : Kˣ) : K)) ‹TopologicalSpace K›)
    (a : PartialFieldBand G hG) :
    partialFieldKrasnerEquiv hG U hBij hTop a = (U.toBandFiltration hG).canonicalHom a := by
  dsimp only [partialFieldKrasnerEquiv]
  exact subbandKrasnerCompletionEquivOfUnitsBijective_apply (partialFieldSubband G hG)
    ‹TopologicalSpace K› (fun r _ ↦ isClosed_nullLocus_commRing K r) (U.toBandFiltration hG)
    (U.toBandFiltration_topology_le hG ‹TopologicalSpace K› hTop)
    ((U.bijective_canonicalUnitsHom_toBandFiltration_iff hG).mpr hBij) a

/-- Underlying band homomorphism of `partialFieldKrasnerEquiv`. -/
@[simp] lemma toBandHom_partialFieldKrasnerEquiv (hG : (-1 : Kˣ) ∈ G) (U : GroupFiltration G Λ)
    (hBij : Function.Bijective U.canonicalHom)
    (hTop : U.topology ≤
      TopologicalSpace.induced (fun g : G ↦ ((g.1 : Kˣ) : K)) ‹TopologicalSpace K›) :
    (partialFieldKrasnerEquiv hG U hBij hTop).toBandHom =
      (U.toBandFiltration hG).canonicalHom :=
  BandHom.ext fun a ↦ partialFieldKrasnerEquiv_apply hG U hBij hTop a

/-- Existence form of partial-field Krasner reconstruction: under the hypotheses of
`partialFieldKrasnerEquiv`, there exists a band isomorphism
`PartialFieldBand G hG ≃ᵇ (U.toBandFiltration hG).KrasnerCompletion` agreeing pointwise with
`(U.toBandFiltration hG).canonicalHom`. -/
theorem exists_bandEquiv_partialField_canonicalHom (hG : (-1 : Kˣ) ∈ G)
    (U : GroupFiltration G Λ) (hBij : Function.Bijective U.canonicalHom)
    (hTop : U.topology ≤
      TopologicalSpace.induced (fun g : G ↦ ((g.1 : Kˣ) : K)) ‹TopologicalSpace K›) :
    ∃ e : PartialFieldBand G hG ≃ᵇ (U.toBandFiltration hG).KrasnerCompletion,
      ∀ a, e a = (U.toBandFiltration hG).canonicalHom a :=
  ⟨partialFieldKrasnerEquiv hG U hBij hTop, partialFieldKrasnerEquiv_apply hG U hBij hTop⟩

end PartialFieldReconstruction

end Papers.arxiv_2609_00820

end
