module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2609_25957.GroupRealizations
public import Papers.arxiv_2609_25957.RecursiveConstruction

import Mathlib.Algebra.Group.Ext

/-!
# Realization Fibres, Elementary Extensions, and Order-8 Classifications

Formalization of Section 6 algebraic extensions and the Appendix realization-fibre theory and
order-`8` group classification of `arXiv:2609.25957` inside `namespace Papers.arxiv_2609_25957`,
under standard Lean axioms:

1. **Elementary abelian direct extensions (Section 6)**: `elementary_extension`,
   `isPoeComplRealization_elementaryExtension_two_pow`, and `vertical_tower`
   (`(m, d) ↦ (m + t, d)`).
2. **Realization fibres (Appendix)**: `finiteGroupIsoSetoid`, `FiniteGroupIsoClass`, `isoClass`,
   `realizationFibre`, `fibre_characterization`, `isoClass_mem_realizationFibre_iff`, and
   `finite_realizationFibre`.
3. **Parameter extension and infinite graph towers**: `parameter_extension` and `graph_tower`.
4. **Order-`8` uniqueness (`|R_{1,2}| = 1`) and all five order-`8` `D*(G)` witnesses**:
   `mulEquiv_quaternionGroup_two_of_realizes_xGraph_two_three`,
   `isPoeComplRealization_quaternionGroup_two_xGraph_two_three`,
   `realizationFibre_one_two_eq_singleton`, `ncard_realizationFibre_one_two`,
   `quaternionGroup_two_realization_properties`,
   `isPoeComplRealization_zmod_four_prod_two_xGraph_four_one`,
   `zmod_four_prod_two_realization_properties`, `properPoeComplGraphElemAbelianThreeIsoBot`,
   `elemAbelianThree_realization_properties`, `properPoeComplGraphDihedralFourIso`,
   `cycleGraphFourIsoCocktailPartyTwo`, `spectrumMultiset_properPoeComplGraph_dihedralFour`,
   `dihedralFour_realization_properties`,
   `two_add_two_sqrt_three_mem_spectrumMultiset_zmod_eight`,
   `not_isIntegralGraph_properPoeComplGraph_zmod_eight`, `zmod_eight_realization_properties`,
   `order_eight_pairwise_nonIso`, and `order_eight_summary`.

## Source correspondence

`Integral_graph.tex`:
- Section 6, `\label{vertical_tower}` (lines 973–975) and `\label{elementary_extension}`
  (lines 977–987).
- Appendix, `\label{realization_fibre}` (lines 1017–1030) and `\label{fibre_characterization}`
  (lines 1032–1045), Table entry `|R_{1,2}| = 1` (line 1070), `\label{parameter_extension}`
  (lines 1116–1121), `\label{graph_tower}` (lines 1125–1130), and order-`8` summary (line 1135).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Algebraic Extensions and Vertical Realization Tower -/

section AlgebraicExtensions

private lemma elemAbelianTwo_sq_eq_one (t : ℕ) (v : Fin t → Multiplicative (ZMod 2)) :
    v ^ 2 = 1 := by
  ext i
  have hall : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1 := fun x ↦ by fin_cases x <;> decide
  exact hall (v i)

private lemma natCard_elemAbelianTwo (t : ℕ) :
    Nat.card (Fin t → Multiplicative (ZMod 2)) = 2 ^ t := by
  rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma elementary_extension_subgroup_data {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {h r : ℕ}
    (hh : Nat.card ↥H = h) (hr : H.index = r + 1) (t : ℕ) :
    Monoid.exponent (G × (Fin t → Multiplicative (ZMod 2))) = 4 ∧
      ∃ H' : Subgroup (G × (Fin t → Multiplicative (ZMod 2))),
        (H' : Set (G × (Fin t → Multiplicative (ZMod 2)))) = {x | x ^ 2 = 1} ∧
          Nat.card ↥H' = 2 ^ t * h ∧ H'.index = r + 1 := by
  have hdvd2 : Monoid.exponent (Fin t → Multiplicative (ZMod 2)) ∣ 2 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (elemAbelianTwo_sq_eq_one t)
  have hdvd4 : Monoid.exponent (Fin t → Multiplicative (ZMod 2)) ∣ 4 :=
    dvd_trans hdvd2 (by decide)
  have hexp_prod : Monoid.exponent (G × (Fin t → Multiplicative (ZMod 2))) = 4 := by
    rw [Monoid.exponent_prod, hexp, (lcm_eq_left_iff 4 _ (normalize_eq 4)).mpr hdvd4]
  let H' : Subgroup (G × (Fin t → Multiplicative (ZMod 2))) := H.prod ⊤
  have hH'_coe : (H' : Set (G × (Fin t → Multiplicative (ZMod 2)))) = {x | x ^ 2 = 1} := by
    ext ⟨g, v⟩
    simp only [H', SetLike.mem_coe, Subgroup.mem_prod, Subgroup.mem_top, and_true,
      Set.mem_ofPred_eq, Prod.pow_mk, Prod.mk_eq_one, elemAbelianTwo_sq_eq_one t v,
      mem_iff_sq_eq_one_of_coe_eq hH]
  let eH : ↥H' ≃ ↥H × (Fin t → Multiplicative (ZMod 2)) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2)
      invFun := fun p ↦ ⟨(p.1.1, p.2), p.1.2, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hH'_card : Nat.card ↥H' = 2 ^ t * h := by
    rw [Nat.card_congr eH, Nat.card_prod, natCard_elemAbelianTwo, hh, mul_comm]
  have hpos_h : 0 < h := hh ▸ Nat.card_pos
  have hH'_idx : H'.index = r + 1 := by
    have hmul1 := H'.card_mul_index
    have hmul2 := H.card_mul_index
    rw [hH'_card, Nat.card_prod, natCard_elemAbelianTwo] at hmul1
    rw [hh, hr] at hmul2
    have hmul3 : (2 ^ t * h) * H'.index = (2 ^ t * h) * (r + 1) := by
      calc (2 ^ t * h) * H'.index = Nat.card G * 2 ^ t := hmul1
        _ = (h * (r + 1)) * 2 ^ t := by rw [hmul2]
        _ = (2 ^ t * h) * (r + 1) := by ring
    exact Nat.mul_left_cancel (Nat.mul_pos (pow_pos (by decide) t) hpos_h) hmul3
  exact ⟨hexp_prod, H', hH'_coe, hH'_card, hH'_idx⟩

/-- Theorem `\label{elementary_extension}` (Section 6): if `G` realizes `XGraph h r`, then for
every `t : ℕ`, `G × (Fin t → Multiplicative (ZMod 2))` realizes `XGraph (2 ^ t * h) r`. -/
theorem elementary_extension {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Finite G] (hreal : IsPoeComplRealization G (XGraph h r)) (t : ℕ) :
    IsPoeComplRealization (G × (Fin t → Multiplicative (ZMod 2))) (XGraph (2 ^ t * h) r) := by
  obtain ⟨_, hexp, H, hH, hcard, hidx⟩ := converse_realization hh he hr hreal
  obtain ⟨hexp', H', hH', hcard', hidx'⟩ :=
    elementary_extension_subgroup_data hexp H hH hcard hidx t
  exact forward_realization_of_card_index hexp' H' hH' hcard' hidx'

/-- Vertical parameter specialization of `elementary_extension`: realizing
`XGraph (2 ^ m) (2 ^ d - 1)` yields a realization of `XGraph (2 ^ (m + t)) (2 ^ d - 1)`. -/
theorem isPoeComplRealization_elementaryExtension_two_pow {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {G : Type*} [Group G] [Finite G]
    (hreal : IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) (t : ℕ) :
    IsPoeComplRealization (G × (Fin t → Multiplicative (ZMod 2)))
      (XGraph (2 ^ (m + t)) (2 ^ d - 1)) := by
  have hh : 2 ≤ 2 ^ m :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hm)
  have he : Even (2 ^ m) := by
    rw [← Nat.sub_add_cancel hm, pow_succ']
    exact even_two.mul_right _
  have hd2 : 2 ≤ 2 ^ d :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hd)
  rw [show 2 ^ (m + t) = 2 ^ t * 2 ^ m by rw [pow_add, mul_comm]]
  exact elementary_extension hh he (by omega) hreal t

/-- Remark `\label{vertical_tower}`: direct multiplication by `Fin t → Multiplicative (ZMod 2)`
produces a vertical realization tower `(m, d) ↦ (m + t, d)` fixing `[G : H(G)] = 2 ^ d` while
scaling `|H(G)| = 2 ^ m` to `2 ^ (m + t)`. -/
theorem vertical_tower {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {G : Type*} [Group G] [Finite G]
    (hreal : IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1))) (t : ℕ) :
    IsPoeComplRealization (G × (Fin t → Multiplicative (ZMod 2)))
        (XGraph (2 ^ (m + t)) (2 ^ d - 1)) ∧
      ∃ H : Subgroup (G × (Fin t → Multiplicative (ZMod 2))),
        (H : Set (G × (Fin t → Multiplicative (ZMod 2)))) = {x | x ^ 2 = 1} ∧
          Nat.card ↥H = 2 ^ (m + t) ∧ H.index = 2 ^ d := by
  have hreal' := isPoeComplRealization_elementaryExtension_two_pow hm hd hreal t
  have hh : 2 ≤ 2 ^ (m + t) :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he : Even (2 ^ (m + t)) := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ m + t), pow_succ']
    exact even_two.mul_right _
  have hd2 : 2 ≤ 2 ^ d :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨_, _, H, hH, hcard, hidx⟩ := converse_realization hh he (by omega) hreal'
  exact ⟨hreal', H, hH, hcard, by omega⟩

end AlgebraicExtensions

/-! ### 2. Realization Fibres and Isomorphism Classes -/

section RealizationFibre

/-- Group isomorphism equivalence on `FiniteGrp.{0}` via `Nonempty (G ≃* K)`. -/
def finiteGroupIsoSetoid : Setoid FiniteGrp.{0} where
  r G K := Nonempty (G ≃* K)
  iseqv :=
    ⟨fun G ↦ ⟨MulEquiv.refl G⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Quotient of `FiniteGrp.{0}` by group isomorphism (`MulEquiv`). -/
abbrev FiniteGroupIsoClass : Type 1 := Quotient finiteGroupIsoSetoid

private lemma exists_finiteGrp_zero_mulEquiv (G : Type*) [Group G] [Finite G] :
    ∃ K : FiniteGrp.{0}, Nonempty (G ≃* K) := by
  obtain ⟨G', _, _, h⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  exact ⟨FiniteGrp.of G', h⟩

/-- Canonical isomorphism class `[G]_≅ : FiniteGroupIsoClass` of any finite group `G` in any
universe, obtained via `Finite.exists_type_univ_nonempty_mulEquiv`. -/
noncomputable def isoClass (G : Type*) [Group G] [Finite G] : FiniteGroupIsoClass :=
  let h := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  let _ : Group h.choose := h.choose_spec.choose
  let _ : Fintype h.choose := h.choose_spec.choose_spec.choose
  Quotient.mk finiteGroupIsoSetoid (FiniteGrp.of h.choose)

private lemma nonempty_mulEquiv_isoClass_rep (G : Type*) [Group G] [Finite G] :
    ∃ K : FiniteGrp.{0}, Nonempty (G ≃* K) ∧
      isoClass G = Quotient.mk finiteGroupIsoSetoid K := by
  let h := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  let _ : Group h.choose := h.choose_spec.choose
  let _ : Fintype h.choose := h.choose_spec.choose_spec.choose
  exact ⟨FiniteGrp.of h.choose, h.choose_spec.choose_spec.choose_spec, rfl⟩

/-- On a term `G : FiniteGrp.{0}`, `isoClass G` equals `Quotient.mk finiteGroupIsoSetoid G`. -/
theorem isoClass_eq_mk (G : FiniteGrp.{0}) :
    isoClass G = Quotient.mk finiteGroupIsoSetoid G := by
  obtain ⟨K, ⟨e⟩, hEq⟩ := nonempty_mulEquiv_isoClass_rep G
  rw [hEq]
  exact Quotient.sound ⟨e.symm⟩

/-- Two finite groups `G` and `K` (in arbitrary universes) have equal `isoClass` if and only if
they are isomorphic (`Nonempty (G ≃* K)`). -/
theorem isoClass_eq_iff (G K : Type*) [Group G] [Finite G] [Group K] [Finite K] :
    isoClass G = isoClass K ↔ Nonempty (G ≃* K) := by
  obtain ⟨K₁, ⟨e₁⟩, hEq₁⟩ := nonempty_mulEquiv_isoClass_rep G
  obtain ⟨K₂, ⟨e₂⟩, hEq₂⟩ := nonempty_mulEquiv_isoClass_rep K
  rw [hEq₁, hEq₂, Quotient.eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨(e₁.trans e).trans e₂.symm⟩, fun ⟨e⟩ ↦ ⟨(e₁.symm.trans e).trans e₂⟩⟩

/-- Isomorphic finite groups have equal `isoClass`. -/
theorem isoClass_congr {G K : Type*} [Group G] [Finite G] [Group K] [Finite K] (e : G ≃* K) :
    isoClass G = isoClass K :=
  (isoClass_eq_iff G K).mpr ⟨e⟩

/-- Definition `\label{realization_fibre}`: the set `R_{m,d}` of isomorphism classes of finite
`2`-groups `G` of exponent `4` whose `2`-torsion `{x : G | x ^ 2 = 1}` is a subgroup of order
`2 ^ m` and index `2 ^ d`. -/
def realizationFibre (m d : ℕ) : Set FiniteGroupIsoClass :=
  { c | ∃ G : FiniteGrp.{0}, c = Quotient.mk finiteGroupIsoSetoid G ∧
      IsPGroup 2 G ∧ Monoid.exponent G = 4 ∧
      ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
        Nat.card ↥H = 2 ^ m ∧ H.index = 2 ^ d }

/-- Definitional expansion of `realizationFibre`. -/
theorem realizationFibre_def (m d : ℕ) :
    realizationFibre m d =
      { c | ∃ G : FiniteGrp.{0}, c = Quotient.mk finiteGroupIsoSetoid G ∧
          IsPGroup 2 G ∧ Monoid.exponent G = 4 ∧
          ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
            Nat.card ↥H = 2 ^ m ∧ H.index = 2 ^ d } :=
  rfl

/-- Membership characterization for `realizationFibre`. -/
@[simp, grind =]
theorem mem_realizationFibre (m d : ℕ) (c : FiniteGroupIsoClass) :
    c ∈ realizationFibre m d ↔
      ∃ G : FiniteGrp.{0}, c = Quotient.mk finiteGroupIsoSetoid G ∧
        IsPGroup 2 G ∧ Monoid.exponent G = 4 ∧
        ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
          Nat.card ↥H = 2 ^ m ∧ H.index = 2 ^ d :=
  Iff.rfl

/-- Proposition `\label{fibre_characterization}`: for positive integers `m, d ≥ 1`,
`c ∈ realizationFibre m d` if and only if `c = [G]_≅` for some finite group `G` realizing
`XGraph (2 ^ m) (2 ^ d - 1)`. -/
theorem fibre_characterization {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (c : FiniteGroupIsoClass) :
    c ∈ realizationFibre m d ↔
      ∃ G : FiniteGrp.{0}, c = Quotient.mk finiteGroupIsoSetoid G ∧
        IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) := by
  have hd2 : 2 ≤ 2 ^ d :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hd)
  constructor
  · rintro ⟨G, rfl, _, hexp, H, hH, hcard, hidx⟩
    exact ⟨G, rfl, forward_realization_of_card_index hexp H hH hcard (by omega)⟩
  · rintro ⟨G, rfl, hreal⟩
    have hh : 2 ≤ 2 ^ m :=
      (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hm)
    have he : Even (2 ^ m) := by
      rw [← Nat.sub_add_cancel hm, pow_succ']
      exact even_two.mul_right _
    obtain ⟨h2G, hexp, H, hH, hcard, hidx⟩ := converse_realization hh he (by omega) hreal
    exact ⟨G, rfl, h2G, hexp, H, hH, hcard, by omega⟩

/-- Universe-polymorphic membership characterization in `realizationFibre m d`. -/
theorem isoClass_mem_realizationFibre_iff {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {G : Type*} [Group G] [Finite G] :
    isoClass G ∈ realizationFibre m d ↔
      IsPoeComplRealization G (XGraph (2 ^ m) (2 ^ d - 1)) := by
  rw [fibre_characterization hm hd]
  constructor
  · rintro ⟨K, hEq, hK⟩
    obtain ⟨e⟩ := (isoClass_eq_iff G K).mp (hEq.trans (isoClass_eq_mk K).symm)
    exact hK.of_mulEquiv e.symm
  · intro hG
    obtain ⟨K, ⟨e⟩⟩ := exists_finiteGrp_zero_mulEquiv G
    exact ⟨K, (isoClass_congr e).trans (isoClass_eq_mk K), hG.of_mulEquiv e⟩

/-- Every realization fibre `realizationFibre m d` is finite (hence its `Set.ncard` is exact). -/
theorem finite_realizationFibre (m d : ℕ) : (realizationFibre m d).Finite := by
  let N := 2 ^ (m + d)
  have hfin_grp : Finite (Group (Fin N)) := by
    refine Finite.of_injective (fun g : Group (Fin N) ↦ @Mul.mul (Fin N) g.toMul) ?_
    intro g₁ g₂ h
    exact Group.ext (funext fun x ↦ funext fun y ↦ congrFun (congrFun h x) y)
  let toClass : Group (Fin N) → FiniteGroupIsoClass := fun g ↦
    Quotient.mk finiteGroupIsoSetoid (@FiniteGrp.of (Fin N) g inferInstance)
  refine (Set.finite_range toClass).subset ?_
  intro c hc
  obtain ⟨G, rfl, _, _, H, _, hcardH, hidxH⟩ := (mem_realizationFibre m d c).mp hc
  have hcardG : Nat.card G = N := by
    rw [← H.card_mul_index, hcardH, hidxH, ← pow_add]
  let _ := Fintype.ofFinite G
  have hfinG : Fintype.card G = N := by rwa [← Nat.card_eq_fintype_card]
  let e : Fin N ≃ G := (Fintype.equivFinOfCardEq hfinG).symm
  let gFin : Group (Fin N) := e.group
  exact ⟨gFin, Quotient.sound ⟨@Equiv.mulEquiv (Fin N) G e _⟩⟩

end RealizationFibre

/-! ### 3. Parameter Extension and Infinite Graph Realization Tower -/

section Towers

/-- Remark `\label{parameter_extension}`: if `[G]_≅ ∈ realizationFibre m d`, then for every
`t : ℕ`, `[G × (Fin t → Multiplicative (ZMod 2))]_≅ ∈ realizationFibre (m + t) d`. -/
theorem parameter_extension {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {G : Type*} [Group G] [Finite G] (hmem : isoClass G ∈ realizationFibre m d) (t : ℕ) :
    isoClass (G × (Fin t → Multiplicative (ZMod 2))) ∈ realizationFibre (m + t) d :=
  (isoClass_mem_realizationFibre_iff (by omega) hd).mpr
    (isPoeComplRealization_elementaryExtension_two_pow hm hd
      ((isoClass_mem_realizationFibre_iff hm hd).mp hmem) t)

/-- Remark `\label{graph_tower}`: any realizable `XGraph h r` (`2 ≤ h`, `Even h`, `1 ≤ r`)
generates an infinite tower `{X_{2^t h, r}}` (`t : ℕ`) of pairwise non-isomorphic, connected,
regular, integral, realizable graphs. -/
theorem graph_tower {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Finite G] (hreal : IsPoeComplRealization G (XGraph h r)) :
    ∀ t : ℕ,
      IsPoeComplRealizable (XGraph (2 ^ t * h) r) ∧
        (XGraph (2 ^ t * h) r).Connected ∧
        (XGraph (2 ^ t * h) r).IsRegularOfDegree (r * (2 ^ t * h)) ∧
        IsIntegralGraph (XGraph (2 ^ t * h) r) ∧
        ∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → IsEmpty (XGraph (2 ^ t₁ * h) r ≃g XGraph (2 ^ t₂ * h) r) := by
  intro t
  have hpow_ge : ∀ s : ℕ, 2 ≤ 2 ^ s * h := fun s ↦ by
    have hs : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    nlinarith
  have hpow_even : ∀ s : ℕ, Even (2 ^ s * h) := fun s ↦ he.mul_left (2 ^ s)
  have hreal_t : IsPoeComplRealizable (XGraph (2 ^ t * h) r) := by
    rw [isPoeComplRealizable_iff_exists]
    let K := G × (Fin t → Multiplicative (ZMod 2))
    let _ := Fintype.ofFinite K
    exact ⟨K, inferInstance, inferInstance, elementary_extension hh he hr hreal t⟩
  refine ⟨hreal_t, connected_XGraph (hpow_ge t) (hpow_even t) hr,
    isRegularOfDegree_XGraph (hpow_even t) hr,
    isIntegralGraph_XGraph (hpow_ge t) (hpow_even t) hr, fun t₁ t₂ hne ↦ ⟨fun φ ↦ ?_⟩⟩
  have hcard : Fintype.card (XVertex (2 ^ t₁ * h) r) =
      Fintype.card (XVertex (2 ^ t₂ * h) r) := Fintype.card_congr φ.toEquiv
  rw [card_XVertex (hpow_ge t₁) (hpow_even t₁),
    card_XVertex (hpow_ge t₂) (hpow_even t₂)] at hcard
  have hmul1 : 1 ≤ (r + 1) * (2 ^ t₁ * h) := by nlinarith [hpow_ge t₁]
  have hmul2 : 1 ≤ (r + 1) * (2 ^ t₂ * h) := by nlinarith [hpow_ge t₂]
  have heq_mul : (r + 1) * (2 ^ t₁ * h) = (r + 1) * (2 ^ t₂ * h) := by omega
  have heq_h : 2 ^ t₁ * h = 2 ^ t₂ * h := Nat.mul_left_cancel (by omega : 0 < r + 1) heq_mul
  exact hne (Nat.pow_right_injective (by decide : 1 < 2)
    (Nat.mul_right_cancel (by omega : 0 < h) heq_h))

end Towers

/-! ### 4. Order-`8` Uniqueness (`|R_{1,2}| = 1`) and Order-`8` `D*(G)` Witnesses -/

section OrderEight

/-- Any finite group `G` realizing `XGraph 2 3` is isomorphic to `QuaternionGroup 2`. -/
theorem mulEquiv_quaternionGroup_two_of_realizes_xGraph_two_three
    {G : Type*} [Group G] [Finite G] (hreal : IsPoeComplRealization G (XGraph 2 3)) :
    Nonempty (QuaternionGroup 2 ≃* G) := by
  obtain ⟨_, hexp, H, hH, hcardH, hidxH⟩ :=
    converse_realization (by decide : 2 ≤ 2) even_two (by decide : 1 ≤ 3) hreal
  have hcardG : Nat.card G = 8 := by rw [← H.card_mul_index, hcardH, hidxH]
  have hntH : Nontrivial ↥H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨z, hzH⟩, hz1_sub⟩ := exists_ne (1 : ↥H)
  have hz1 : z ≠ 1 := fun h1 ↦ hz1_sub (Subtype.ext h1)
  have hz_sq : z ^ 2 = 1 := (mem_iff_sq_eq_one_of_coe_eq hH).mp hzH
  have hH_set : (H : Set G) = {1, z} := by
    have hsub : ({1, z} : Set G) ⊆ (H : Set G) := by
      rintro u (rfl | rfl)
      · exact H.one_mem
      · exact hzH
    have hncard : (H : Set G).ncard ≤ ({1, z} : Set G).ncard := by
      rw [Set.ncard_pair hz1.symm, Set.ncard_def]
      change Nat.card ↥H ≤ 2
      omega
    exact (Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _)).symm
  have h_sq_iff : ∀ u : G, u ^ 2 = 1 ↔ u = 1 ∨ u = z := fun u ↦ by
    rw [← mem_iff_sq_eq_one_of_coe_eq hH, ← SetLike.mem_coe, hH_set]
    rfl
  have hz_center : ∀ g : G, g * z = z * g := fun g ↦ by
    have hconj_sq : (g * z * g⁻¹) ^ 2 = 1 := by rw [conj_pow, hz_sq, mul_one, mul_inv_cancel]
    have hconj_ne : g * z * g⁻¹ ≠ 1 := fun h1 ↦ hz1 (by
      have heq := eq_mul_of_mul_inv_eq h1
      rw [one_mul] at heq
      exact mul_left_cancel (heq.trans (mul_one g).symm))
    have hcz : g * z * g⁻¹ = z := ((h_sq_iff _).mp hconj_sq).resolve_left hconj_ne
    calc g * z = (g * z * g⁻¹) * g := by group
      _ = z * g := by rw [hcz]
  have hnot_H_sq : ∀ g : G, g ∉ H → g ^ 2 = z ∧ orderOf g = 4 := by
    intro g hg
    have hg1 : g ≠ 1 := fun h1 ↦ hg (h1 ▸ H.one_mem)
    have hg2 : g ^ 2 ≠ 1 := fun h2 ↦ hg ((mem_iff_sq_eq_one_of_coe_eq hH).mpr h2)
    have hg4 : g ^ 4 = 1 := hexp ▸ Monoid.pow_exponent_eq_one g
    have hgsq : g ^ 2 = z := ((h_sq_iff _).mp (by rw [← pow_mul]; exact hg4)).resolve_left hg2
    have hord : orderOf g = 4 := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp
        (show orderOf g ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one hg4) with ⟨k, hk, hpow⟩
      interval_cases k
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hpow)) hg1
      · exact absurd ((by simpa using hpow) ▸ pow_orderOf_eq_one g) hg2
      · exact hpow
    exact ⟨hgsq, hord⟩
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.card_top, hcardG] at hcardH; omega
  obtain ⟨c, hcH⟩ : ∃ c : G, c ∉ H := by
    by_contra h; push Not at h; exact hH_ne_top (eq_top_iff.mpr fun g _ ↦ h g)
  obtain ⟨hc_sq, hc_ord⟩ := hnot_H_sq c hcH
  have hH_le_c : H ≤ Subgroup.zpowers c := fun u hu ↦ by
    rcases (h_sq_iff u).mp ((mem_iff_sq_eq_one_of_coe_eq hH).mp hu) with rfl | rfl
    · exact Subgroup.one_mem _
    · rw [← hc_sq]; exact (Subgroup.zpowers c).pow_mem (Subgroup.mem_zpowers c) 2
  have hc_ne_top : Subgroup.zpowers c ≠ ⊤ := fun htop ↦ by
    have hcard_c : Nat.card (Subgroup.zpowers c) = 4 := by rw [Nat.card_zpowers, hc_ord]
    rw [htop, Subgroup.card_top, hcardG] at hcard_c; omega
  obtain ⟨x, hx_not⟩ : ∃ x : G, x ∉ Subgroup.zpowers c := by
    by_contra h; push Not at h; exact hc_ne_top (eq_top_iff.mpr fun g _ ↦ h g)
  have hxH : x ∉ H := fun hm ↦ hx_not (hH_le_c hm)
  obtain ⟨hx_sq, _⟩ := hnot_H_sq x hxH
  have hxc_not : x * c ∉ H := fun hm ↦ by
    rcases (h_sq_iff (x * c)).mp ((mem_iff_sq_eq_one_of_coe_eq hH).mp hm) with h1 | h2
    · rw [mul_eq_one_iff_eq_inv.mp h1] at hx_not
      exact hx_not (Subgroup.inv_mem _ (Subgroup.mem_zpowers c))
    · rw [mul_right_cancel (h2.trans hc_sq.symm |>.trans (sq c))] at hx_not
      exact hx_not (Subgroup.mem_zpowers c)
  obtain ⟨hxc_sq, _⟩ := hnot_H_sq (x * c) hxc_not
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    have hx_inv : x⁻¹ = x * z := inv_eq_of_mul_eq_one_right (by
      calc x * (x * z) = x ^ 2 * z := by rw [sq, mul_assoc]
        _ = z ^ 2 := by rw [hx_sq, sq]
        _ = 1 := hz_sq)
    calc x * c * x⁻¹ = x * c * (x * z) := by rw [hx_inv]
      _ = ((x * c) ^ 2) * c⁻¹ * z := by rw [sq]; group
      _ = z * c⁻¹ * z := by rw [hxc_sq]
      _ = c⁻¹ * (z * z) := by rw [← hz_center c⁻¹, mul_assoc]
      _ = c⁻¹ := by rw [← sq, hz_sq, mul_one]
  have hgen : Subgroup.closure ({c, x} : Set G) = ⊤ := by
    let K := Subgroup.closure ({c, x} : Set G)
    have hle : Subgroup.zpowers c < K := lt_of_le_of_ne
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) fun heq ↦
        hx_not (heq ▸ Subgroup.subset_closure (by simp))
    have hlt_card : 4 < Nat.card ↥K := by
      have hss : (Subgroup.zpowers c : Set G) ⊂ (K : Set G) := SetLike.coe_ssubset_coe.mpr hle
      have hlt : (Subgroup.zpowers c : Set G).ncard < (K : Set G).ncard :=
        Set.ncard_lt_ncard hss (Set.toFinite _)
      rw [Set.ncard_def, Set.ncard_def] at hlt
      change Nat.card ↥(Subgroup.zpowers c) < Nat.card ↥K at hlt
      rwa [Nat.card_zpowers, hc_ord] at hlt
    have hdvd8 : Nat.card ↥K ∣ 8 := hcardG ▸ Subgroup.card_subgroup_dvd_card K
    have hcardK : Nat.card ↥K = 8 := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card ↥K ∣ 2 ^ 3 from hdvd8) with
        ⟨j, hj, hpow⟩
      interval_cases j <;> simp_all
    exact Subgroup.eq_top_of_card_eq K (hcardK.trans hcardG.symm)
  exact QuaternionGroup.nonempty_liftMulEquiv hc_ord (hx_sq.trans hc_sq.symm) hconj hx_not hgen

/-- `QuaternionGroup 2` realizes `XGraph 2 3`. -/
theorem isPoeComplRealization_quaternionGroup_two_xGraph_two_three :
    IsPoeComplRealization (QuaternionGroup 2) (XGraph 2 3) := by
  let H : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 2)
  have hord2 : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (by decide)).mpr rfl
  have hsq2 : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 := by
    have hp := pow_orderOf_eq_one (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2)
    rwa [hord2] at hp
  have hH_coe : (H : Set (QuaternionGroup 2)) = {x : QuaternionGroup 2 | x ^ 2 = 1} := by
    ext g
    simp only [H, SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      rw [← zpow_natCast (n := 2), ← zpow_mul,
        show k * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * k from mul_comm _ _,
        zpow_mul, zpow_natCast, hsq2, one_zpow]
    · by_cases hg1 : g = 1
      · rw [hg1]; exact H.one_mem
      · rw [(QuaternionGroup.orderOf_eq_two_iff (by decide)).mp (orderOf_eq_prime hg hg1)]
        exact Subgroup.mem_zpowers _
  have hcardH : Nat.card ↥H = 2 := by rw [Nat.card_zpowers, hord2]
  have hidxH : H.index = 3 + 1 := by
    have hmul := H.card_mul_index
    rw [hcardH, QuaternionGroup.nat_card] at hmul
    omega
  exact forward_realization_of_card_index TauCeti.exponent_quaternionGroup_two
    H hH_coe hcardH hidxH

/-- Appendix Table `n = 3` (line 1070): `realizationFibre 1 2` is the singleton
`{isoClass (QuaternionGroup 2)}`. -/
theorem realizationFibre_one_two_eq_singleton :
    realizationFibre 1 2 = {isoClass (QuaternionGroup 2)} := by
  ext c
  rw [fibre_characterization (by decide : 1 ≤ 1) (by decide : 1 ≤ 2), Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, rfl, hreal⟩
    obtain ⟨e⟩ := mulEquiv_quaternionGroup_two_of_realizes_xGraph_two_three hreal
    rw [← isoClass_eq_mk, isoClass_congr e.symm]
  · intro hc
    obtain ⟨K, ⟨e⟩⟩ := exists_finiteGrp_zero_mulEquiv (QuaternionGroup 2)
    refine ⟨K, ?_, isPoeComplRealization_quaternionGroup_two_xGraph_two_three.of_mulEquiv e⟩
    rw [hc, isoClass_congr e, isoClass_eq_mk]

/-- Appendix Table `n = 3` (line 1070): `|R_{1,2}| = 1`. -/
theorem ncard_realizationFibre_one_two : (realizationFibre 1 2).ncard = 1 := by
  rw [realizationFibre_one_two_eq_singleton, Set.ncard_singleton]

/-- Order-`8` witness 1 (`Q_8 = QuaternionGroup 2`): realizes `XGraph 2 3`, connected,
`6`-regular, integral with spectrum `{[6]^1, [-1]^6}`, and represents the unique class in
`R_{1,2}`. -/
theorem quaternionGroup_two_realization_properties :
    Fintype.card (QuaternionGroup 2) = 8 ∧
      (properPoeComplGraph (QuaternionGroup 2)).Connected ∧
      (properPoeComplGraph (QuaternionGroup 2)).IsRegularOfDegree 6 ∧
      IsIntegralGraph (properPoeComplGraph (QuaternionGroup 2)) ∧
      (properPoeComplGraph (QuaternionGroup 2)).spectrumMultiset =
        {(6 : ℝ)} + Multiset.replicate 6 (-1 : ℝ) ∧
      isoClass (QuaternionGroup 2) ∈ realizationFibre 1 2 := by
  obtain ⟨φ⟩ := isPoeComplRealization_quaternionGroup_two_xGraph_two_three
  have hspec : (properPoeComplGraph (QuaternionGroup 2)).spectrumMultiset =
      {(6 : ℝ)} + Multiset.replicate 6 (-1 : ℝ) := by
    rw [φ.spectrumMultiset_eq, xGraph_two_spectrumMultiset 3]
    norm_num
  exact ⟨QuaternionGroup.card (n := 2),
    φ.connected_iff.mpr (connected_XGraph (by decide) even_two (by decide)),
    isRegularOfDegree_properPoeComplGraph_quaternionGroup_two,
    (iso_isIntegralGraph_iff φ).mpr (isIntegralGraph_XGraph (by decide) even_two (by decide)),
    hspec, by rw [realizationFibre_one_two_eq_singleton]; rfl⟩

private lemma zmod_four_prod_two_exponent_eq_four :
    Monoid.exponent (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) = 4 := by
  have hz4_all : ∀ x : Multiplicative (ZMod 4), x ^ 4 = 1 := fun x ↦ by fin_cases x <;> decide
  have hz4_ord : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hz4_exp : Monoid.exponent (Multiplicative (ZMod 4)) = 4 := by
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hz4_all) ?_
    have hdvd := Monoid.order_dvd_exponent (Multiplicative.ofAdd (1 : ZMod 4))
    rwa [hz4_ord] at hdvd
  have hz2_all : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1 := fun y ↦ by fin_cases y <;> decide
  have hz2_dvd : Monoid.exponent (Multiplicative (ZMod 2)) ∣ 4 :=
    dvd_trans (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hz2_all) (by decide)
  rw [Monoid.exponent_prod, hz4_exp, (lcm_eq_left_iff 4 _ (normalize_eq 4)).mpr hz2_dvd]

/-- Order-`8` witness 2 (`C_4 × C_2`): `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`
realizes `XGraph 4 1`. -/
theorem isPoeComplRealization_zmod_four_prod_two_xGraph_four_one :
    IsPoeComplRealization (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) (XGraph 4 1) := by
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  have hclosed : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := fun x y hx hy ↦ by
    rw [mul_pow, hx, hy, mul_one]
  let H := involutionSubgroup G hclosed
  have hH : (H : Set G) = {x : G | x ^ 2 = 1} := involutionSubgroup_def G hclosed
  let e : Bool × Bool ≃ ↥H :=
    { toFun := fun (b₁, b₂) ↦
        ⟨(Multiplicative.ofAdd (if b₁ then 2 else 0),
          Multiplicative.ofAdd (if b₂ then 1 else 0)), by
          rw [mem_iff_sq_eq_one_of_coe_eq hH]
          cases b₁ <;> cases b₂ <;> decide⟩
      invFun := fun x ↦ (decide (x.1.1.toAdd = 2), decide (x.1.2.toAdd = 1))
      left_inv := fun (b₁, b₂) ↦ by cases b₁ <;> cases b₂ <;> rfl
      right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        rw [mem_iff_sq_eq_one_of_coe_eq hH] at h
        revert h
        fin_cases x <;> fin_cases y <;> intro h <;>
          first | exact absurd h (by decide) | (ext1; rfl) }
  have hcardH : Nat.card ↥H = 4 := by
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  have hcardG : Nat.card G = 8 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
  have hidxH : H.index = 1 + 1 := by
    have hmul := H.card_mul_index
    rw [hcardH, hcardG] at hmul
    omega
  exact forward_realization_of_card_index zmod_four_prod_two_exponent_eq_four H hH hcardH hidxH

/-- Order-`8` witness 2 (`C_4 × C_2`): `D*(C_4 × C_2)` is connected, `4`-regular, integral with
spectrum `{[4]^1, [-3]^1, [1]^1, [0]^2, [-1]^2}`, and `[C_4 × C_2]_≅ ∈ R_{2,1}`. -/
theorem zmod_four_prod_two_realization_properties :
    Fintype.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) = 8 ∧
      (properPoeComplGraph (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))).Connected ∧
      (properPoeComplGraph
        (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))).IsRegularOfDegree 4 ∧
      IsIntegralGraph (properPoeComplGraph (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) ∧
      (properPoeComplGraph (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))).spectrumMultiset =
        {(4 : ℝ)} + Multiset.replicate 1 (-3 : ℝ) + Multiset.replicate 1 (1 : ℝ) +
          Multiset.replicate 2 (0 : ℝ) + Multiset.replicate 2 (-1 : ℝ) ∧
      isoClass (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∈ realizationFibre 2 1 := by
  obtain ⟨φ⟩ := isPoeComplRealization_zmod_four_prod_two_xGraph_four_one
  have hreg : (properPoeComplGraph
      (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))).IsRegularOfDegree 4 := fun v ↦ by
    rw [← φ.degree_eq v, isRegularOfDegree_XGraph (h := 4) (r := 1) (by decide) (by decide) (φ v)]
  have hspec : (properPoeComplGraph
      (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))).spectrumMultiset =
        {(4 : ℝ)} + Multiset.replicate 1 (-3 : ℝ) + Multiset.replicate 1 (1 : ℝ) +
          Multiset.replicate 2 (0 : ℝ) + Multiset.replicate 2 (-1 : ℝ) := by
    rw [φ.spectrumMultiset_eq, xGraph_spectrumMultiset (by decide) (by decide) (by decide)]
    norm_num
  exact ⟨by simp,
    φ.connected_iff.mpr (connected_XGraph (by decide) (by decide) (by decide)),
    hreg,
    (iso_isIntegralGraph_iff φ).mpr (isIntegralGraph_XGraph (by decide) (by decide) (by decide)),
    hspec,
    (isoClass_mem_realizationFibre_iff (by decide) (by decide)).mpr
      isPoeComplRealization_zmod_four_prod_two_xGraph_four_one⟩

/-- Order-`8` witness 3 (`C_2^3`): `D*(Fin 3 → Multiplicative (ZMod 2))` is isomorphic to the
empty graph `⊥ : SimpleGraph (Fin 7)`. -/
noncomputable def properPoeComplGraphElemAbelianThreeIsoBot :
    properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2)) ≃g (⊥ : SimpleGraph (Fin 7)) := by
  let G := Fin 3 → Multiplicative (ZMod 2)
  have hcard : Fintype.card {x : G // x ≠ 1} = 7 := by
    rw [card_nonidentity, Fintype.card_fun, Fintype.card_fin]
    simp
  have hsq_all : ∀ v : G, v ^ 2 = 1 := fun v ↦ funext fun i ↦ by
    have hall : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1 := fun x ↦ by fin_cases x <;> decide
    exact hall (v i)
  have hadj_bot : ∀ x y : {x : G // x ≠ 1}, ¬ (properPoeComplGraph G).Adj x y := by
    intro x y hadj
    rw [properPoeComplGraph_adj] at hadj
    apply hadj.2
    have hsq : (x.1 * y.1) ^ 2 = 1 := hsq_all (x.1 * y.1)
    have hne1 : x.1 * y.1 ≠ 1 := fun h1 ↦ hadj.1 (Subtype.ext (by
      have hy_inv : y.1⁻¹ = y.1 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq_all y.1)
      exact (mul_eq_one_iff_eq_inv.mp h1).trans hy_inv))
    exact (orderOf_eq_prime hsq hne1).symm ▸ Nat.prime_two
  exact { toEquiv := Fintype.equivFinOfCardEq hcard
          map_rel_iff' := fun {x y} ↦ by
            rw [bot_adj]
            exact ⟨False.elim, hadj_bot x y⟩ }

private lemma not_connected_bot_fin_seven : ¬ (⊥ : SimpleGraph (Fin 7)).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn.preconnected 0 1
  cases w with
  | cons hadj _ => exact hadj

private lemma spectrumMultiset_bot_fin (k : ℕ) :
    (⊥ : SimpleGraph (Fin k)).spectrumMultiset = Multiset.replicate k (0 : ℝ) := by
  have hzero : (⊥ : SimpleGraph (Fin k)).adjMatrix ℝ = 0 := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [spectrumMultiset_def, hzero, Matrix.charpoly_zero, Fintype.card_fin,
    Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton]

/-- Order-`8` witness 3 (`C_2^3`): `D*(C_2^3)` is disconnected, integral with spectrum `{[0]^7}`,
and not isomorphic to `XGraph h r` for any even `h ≥ 2`, `r ≥ 1`. -/
theorem elemAbelianThree_realization_properties :
    Fintype.card (Fin 3 → Multiplicative (ZMod 2)) = 8 ∧
      ¬ (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))).Connected ∧
      IsIntegralGraph (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))) ∧
      (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))).spectrumMultiset =
        Multiset.replicate 7 (0 : ℝ) ∧
      ∀ h r : ℕ, 2 ≤ h → Even h → 1 ≤ r →
        IsEmpty (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2)) ≃g XGraph h r) := by
  let φ := properPoeComplGraphElemAbelianThreeIsoBot
  have hdisconn : ¬ (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))).Connected :=
    fun h ↦ not_connected_bot_fin_seven (φ.connected_iff.mp h)
  have hspec : (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))).spectrumMultiset =
      Multiset.replicate 7 (0 : ℝ) := by
    rw [φ.spectrumMultiset_eq, spectrumMultiset_bot_fin 7]
  have hint : IsIntegralGraph (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))) := by
    intro μ hμ
    rw [hspec, Multiset.mem_replicate] at hμ
    exact ⟨0, by rw [hμ.2, Int.cast_zero]⟩
  exact ⟨by simp, hdisconn, hint, hspec,
    fun h r hh he hr ↦ ⟨fun ψ ↦ hdisconn (ψ.connected_iff.mpr (connected_XGraph hh he hr))⟩⟩

/-- Order-`8` witness 4 (`D_8 = DihedralGroup 4`): `D*(DihedralGroup 4)` is isomorphic to the
disjoint union `cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3))`. -/
def properPoeComplGraphDihedralFourIso :
    properPoeComplGraph (DihedralGroup 4) ≃g cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3)) := by
  have h2G : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  let toD : Fin 4 ⊕ Fin 3 → {x : DihedralGroup 4 // x ≠ 1}
    | .inl i => ⟨DihedralGroup.sr (i.val : ZMod 4), fun h1 ↦ by
        rw [DihedralGroup.one_def] at h1; exact nomatch h1⟩
    | .inr j => ⟨DihedralGroup.r ((j.val + 1 : ℕ) : ZMod 4), fun h1 ↦ by
        rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at h1
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : j.val + 1 < 4)] at hv
        omega⟩
  let ofD : {x : DihedralGroup 4 // x ≠ 1} → Fin 4 ⊕ Fin 3 := fun x ↦
    match hx : x.1 with
    | .sr k => .inl ⟨k.val, ZMod.val_lt k⟩
    | .r k =>
        have hk0 : k.val ≠ 0 := fun h0 ↦ x.2 (by
          rw [hx, DihedralGroup.one_def, DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val k, h0,
            Nat.cast_zero])
        .inr ⟨k.val - 1, by have := ZMod.val_lt k; omega⟩
  have hleft : Function.LeftInverse ofD toD := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · simp only [toD, ofD]; congr 1; ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    · simp only [toD, ofD]; congr 1; ext
      dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  have hright : Function.RightInverse ofD toD := by
    intro ⟨g, hg⟩
    rcases g with k | k
    · have hk0 : k.val ≠ 0 := fun h0 ↦ hg (by
        rw [DihedralGroup.one_def, DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val k, h0,
          Nat.cast_zero])
      simp only [ofD, toD]; ext1; dsimp only
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), ZMod.natCast_zmod_val]
    · simp only [ofD, toD]; ext1; dsimp only; rw [ZMod.natCast_zmod_val]
  let equiv : (Fin 4 ⊕ Fin 3) ≃ {x : DihedralGroup 4 // x ≠ 1} :=
    { toFun := toD, invFun := ofD, left_inv := hleft, right_inv := hright }
  have hadj : ∀ a b : Fin 4 ⊕ Fin 3,
      (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3))).Adj a b ↔
        (properPoeComplGraph (DihedralGroup 4)).Adj (equiv a) (equiv b) := by
    intro a b
    rw [properPoeComplGraph_adj_iff_of_isPGroup_two h2G, equiv.injective.ne_iff]
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
    · simp only [equiv, Equiv.coe_fn_mk, toD, sum_adj_inl, ne_eq, Sum.inl.injEq,
        DihedralGroup.sr_mul_sr, DihedralGroup.orderOf_r]
      fin_cases i₁ <;> fin_cases i₂ <;> decide
    · simp [equiv, toD, DihedralGroup.sr_mul_r, DihedralGroup.orderOf_sr]
    · simp [equiv, toD, DihedralGroup.r_mul_sr, DihedralGroup.orderOf_sr]
    · simp only [equiv, Equiv.coe_fn_mk, toD, sum_adj_inr, top_adj, ne_eq, Sum.inr.injEq,
        DihedralGroup.r_mul_r, DihedralGroup.orderOf_r]
      fin_cases j₁ <;> fin_cases j₂ <;> decide
  exact ({ toEquiv := equiv, map_rel_iff' := fun {a b} ↦ (hadj a b).symm } :
    cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3)) ≃g properPoeComplGraph (DihedralGroup 4)).symm

/-- Graph isomorphism `cycleGraph 4 ≃g cocktailPartyGraph 2` (`C_4 ≅ K_{2,2}`). -/
def cycleGraphFourIsoCocktailPartyTwo : cycleGraph 4 ≃g cocktailPartyGraph 2 where
  toFun i := (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, decide (i.val < 2))
  invFun p := if p.2 then ⟨p.1.val, by omega⟩ else ⟨p.1.val + 2, by omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv p := by rcases p with ⟨j, b⟩; fin_cases j <;> cases b <;> decide
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Exact adjacency spectrum of `D*(DihedralGroup 4)`: `{[2]^2, [0]^2, [-1]^2, [-2]^1}`. -/
theorem spectrumMultiset_properPoeComplGraph_dihedralFour :
    (properPoeComplGraph (DihedralGroup 4)).spectrumMultiset =
      Multiset.replicate 2 (2 : ℝ) + Multiset.replicate 2 (0 : ℝ) +
        Multiset.replicate 2 (-1 : ℝ) + {(-2 : ℝ)} := by
  rw [properPoeComplGraphDihedralFourIso.spectrumMultiset_eq, spectrumMultiset_sum,
    cycleGraphFourIsoCocktailPartyTwo.spectrumMultiset_eq,
    cocktailPartyGraph_spectrumMultiset (by decide : 1 ≤ 2),
    spectrumMultiset_top_fin (by decide : 1 ≤ 3)]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [show (2 * (2 : ℝ) - 2 : ℝ) = 2 by norm_num, Multiset.replicate_one,
    show Multiset.replicate 2 (2 : ℝ) = {(2 : ℝ)} + {(2 : ℝ)} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add]]
  ac_rfl

private lemma not_connected_sum {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : ¬ (G ⊕g H).Connected := by
  intro hconn
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨p⟩ := hconn.preconnected (.inl v₀) (.inr w₀)
  have hstay : ∀ {x y : V ⊕ W}, (G ⊕g H).Walk x y → (∃ u, x = .inl u) → ∃ u', y = .inl u' := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b _ hadj _ ih =>
      rintro ⟨u, rfl⟩
      rcases b with u₁ | _
      · exact ih ⟨u₁, rfl⟩
      · exact False.elim (not_adj_sum_inl_inr _ _ hadj)
  obtain ⟨_, heq⟩ := hstay p ⟨v₀, rfl⟩
  exact nomatch heq

/-- Order-`8` witness 4 (`D_8 = DihedralGroup 4`): `D*(DihedralGroup 4)` is disconnected, integral
with spectrum `{[2]^2, [0]^2, [-1]^2, [-2]^1}`, and not isomorphic to `XGraph h r`. -/
theorem dihedralFour_realization_properties :
    Fintype.card (DihedralGroup 4) = 8 ∧
      ¬ (properPoeComplGraph (DihedralGroup 4)).Connected ∧
      IsIntegralGraph (properPoeComplGraph (DihedralGroup 4)) ∧
      (properPoeComplGraph (DihedralGroup 4)).spectrumMultiset =
        Multiset.replicate 2 (2 : ℝ) + Multiset.replicate 2 (0 : ℝ) +
          Multiset.replicate 2 (-1 : ℝ) + {(-2 : ℝ)} ∧
      ∀ h r : ℕ, 2 ≤ h → Even h → 1 ≤ r →
        IsEmpty (properPoeComplGraph (DihedralGroup 4) ≃g XGraph h r) := by
  have hdisconn : ¬ (properPoeComplGraph (DihedralGroup 4)).Connected := fun h ↦
    not_connected_sum (cycleGraph 4) (⊤ : SimpleGraph (Fin 3))
      (properPoeComplGraphDihedralFourIso.connected_iff.mp h)
  have hspec := spectrumMultiset_properPoeComplGraph_dihedralFour
  have hint : IsIntegralGraph (properPoeComplGraph (DihedralGroup 4)) := by
    intro μ hμ
    rw [hspec, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_replicate, Multiset.mem_replicate, Multiset.mem_singleton] at hμ
    rcases hμ with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨-2, by simp⟩
  exact ⟨DihedralGroup.card (n := 4), hdisconn, hint, hspec,
    fun h r hh he hr ↦ ⟨fun ψ ↦ hdisconn (ψ.connected_iff.mpr (connected_XGraph hh he hr))⟩⟩

private lemma properPoeComplGraph_zmod8_adj (a b : {x : Multiplicative (ZMod 8) // x ≠ 1}) :
    (properPoeComplGraph (Multiplicative (ZMod 8))).Adj a b ↔
      a.1 ≠ b.1 ∧ a.1.toAdd + b.1.toAdd ≠ 4 := by
  have h2G : IsPGroup 2 (Multiplicative (ZMod 8)) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [properPoeComplGraph_adj_iff_of_isPGroup_two h2G, ne_eq, Subtype.ext_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [orderOf_eq_prime_iff]
  have h4 : ∀ w : Multiplicative (ZMod 8), (w ^ 2 = 1 ∧ w ≠ 1) ↔ w.toAdd = 4 := fun w ↦ by
    fin_cases w <;> decide
  rw [h4, toAdd_mul]

private lemma zmod8_odd_neighbor_card {a : ZMod 8} (ha_odd : a.val % 2 = 1) :
    (Finset.univ.filter fun y : ZMod 8 ↦ y ≠ 0 ∧ a ≠ y ∧ a + y ≠ 4 ∧ y.val % 2 = 1).card = 2 ∧
      (Finset.univ.filter fun y : ZMod 8 ↦ y ≠ 0 ∧ a ≠ y ∧ a + y ≠ 4 ∧ y.val % 2 ≠ 1).card =
        3 := by
  fin_cases a <;> first | exact absurd ha_odd (by decide) | decide

private lemma zmod8_even_neighbor_card {a : ZMod 8} (ha_odd : a.val % 2 ≠ 1) :
    (Finset.univ.filter fun y : ZMod 8 ↦ y ≠ 0 ∧ a ≠ y ∧ a + y ≠ 4 ∧ y.val % 2 = 1).card = 4 ∧
      (Finset.univ.filter fun y : ZMod 8 ↦ y ≠ 0 ∧ a ≠ y ∧ a + y ≠ 4 ∧ y.val % 2 ≠ 1).card =
        2 := by
  fin_cases a <;> first | exact absurd ha_odd (by decide) | decide

/-- Order-`8` witness 5 (`C_8 = Multiplicative (ZMod 8)`): `2 + 2 * √3` is an adjacency eigenvalue
of `D*(Multiplicative (ZMod 8))`, witnessed by the explicit equitable eigenvector taking `3` on
`{1, 3, 5, 7}` and `2 * √3` on `{2, 4, 6}`. -/
theorem two_add_two_sqrt_three_mem_spectrumMultiset_zmod_eight :
    2 + 2 * Real.sqrt 3 ∈ (properPoeComplGraph (Multiplicative (ZMod 8))).spectrumMultiset := by
  classical
  rw [mem_spectrumMultiset_iff_exists_eigenvector]
  let ev : {x : Multiplicative (ZMod 8) // x ≠ 1} → ℝ := fun g ↦
    if g.1.toAdd.val % 2 = 1 then 3 else 2 * Real.sqrt 3
  refine ⟨ev, ?_, ?_⟩
  · intro h0
    have hv1 := congrFun h0 ⟨Multiplicative.ofAdd 1, by decide⟩
    dsimp only [ev, Pi.zero_apply] at hv1
    rw [toAdd_ofAdd] at hv1
    simp only [show (1 : ZMod 8).val % 2 = 1 by decide, ↓reduceIte] at hv1
    norm_num at hv1
  · rw [mem_eigenspace_iff]
    ext a
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ b : {x : Multiplicative (ZMod 8) // x ≠ 1},
        (properPoeComplGraph (Multiplicative (ZMod 8))).adjMatrix ℝ a b * ev b =
        if a.1.toAdd ≠ b.1.toAdd ∧ a.1.toAdd + b.1.toAdd ≠ 4 then ev b else 0 := fun b ↦ by
      rw [SimpleGraph.adjMatrix_apply]
      by_cases hadj : (properPoeComplGraph (Multiplicative (ZMod 8))).Adj a b
      · have h := (properPoeComplGraph_zmod8_adj a b).mp hadj
        have hne : a.1.toAdd ≠ b.1.toAdd := fun heq ↦ h.1 (Multiplicative.toAdd.injective heq)
        simp only [hadj, ↓reduceIte, one_mul]
        exact (ite_eq_left_iff.mpr fun nh ↦ (nh ⟨hne, h.2⟩).elim).symm
      · have nh : ¬ (a.1.toAdd ≠ b.1.toAdd ∧ a.1.toAdd + b.1.toAdd ≠ 4) := fun h ↦
          hadj ((properPoeComplGraph_zmod8_adj a b).mpr
            ⟨fun heq ↦ h.1 (congrArg Multiplicative.toAdd heq), h.2⟩)
        simp only [hadj, ↓reduceIte, zero_mul]
        exact (ite_eq_right_iff.mpr fun h ↦ (nh h).elim).symm
    let eZ : {x : Multiplicative (ZMod 8) // x ≠ 1} ≃ {y : ZMod 8 // y ≠ 0} :=
      { toFun := fun x ↦ ⟨x.1.toAdd, fun h0 ↦ x.2 (Multiplicative.toAdd.injective h0)⟩
        invFun := fun y ↦ ⟨Multiplicative.ofAdd y.1,
          fun h1 ↦ y.2 (congrArg Multiplicative.toAdd h1)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_ite :
        (∑ b : {x : Multiplicative (ZMod 8) // x ≠ 1},
          (properPoeComplGraph (Multiplicative (ZMod 8))).adjMatrix ℝ a b * ev b) =
        ∑ y : ZMod 8,
          if y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 then
            (if y.val % 2 = 1 then (3 : ℝ) else 2 * Real.sqrt 3)
          else 0 := by
      simp_rw [hterm]
      rw [Fintype.sum_equiv eZ _
        (fun y : {y : ZMod 8 // y ≠ 0} ↦
          if a.1.toAdd ≠ y.1 ∧ a.1.toAdd + y.1 ≠ 4 then
            (if y.1.val % 2 = 1 then (3 : ℝ) else 2 * Real.sqrt 3)
          else 0)
        (fun x ↦ by dsimp [ev, eZ])]
      have hsub :
          (∑ y ∈ Finset.univ.filter fun y : ZMod 8 ↦ y ≠ 0,
            if a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 then
              (if y.val % 2 = 1 then (3 : ℝ) else 2 * Real.sqrt 3) else 0) =
          ∑ y : {y : ZMod 8 // y ≠ 0},
            if a.1.toAdd ≠ y.1 ∧ a.1.toAdd + y.1 ≠ 4 then
              (if y.1.val % 2 = 1 then (3 : ℝ) else 2 * Real.sqrt 3) else 0 :=
        Finset.sum_subtype _ (by simp) _
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy0 : y ≠ 0 <;> simp [hy0]
    have hsplit :
        (∑ y : ZMod 8,
          if y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 then
            (if y.val % 2 = 1 then (3 : ℝ) else 2 * Real.sqrt 3)
          else 0) =
        ((Finset.univ.filter
            fun y : ZMod 8 ↦ y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 ∧ y.val % 2 = 1).card :
            ℝ) * 3 +
          ((Finset.univ.filter
            fun y : ZMod 8 ↦ y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 ∧ y.val % 2 ≠ 1).card :
            ℝ) * (2 * Real.sqrt 3) := by
      have hpart : ∀ y : ZMod 8,
          (if y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 then
            (if y.val % 2 = 1 then (3 : ℝ) else 2 * Real.sqrt 3) else 0) =
          (if y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 ∧ y.val % 2 = 1 then (3 : ℝ) else 0) +
          (if y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 ∧ y.val % 2 ≠ 1 then
            2 * Real.sqrt 3 else 0) := fun y ↦ by
        by_cases hP : y ≠ 0 ∧ a.1.toAdd ≠ y ∧ a.1.toAdd + y ≠ 4 <;>
          by_cases hQ : y.val % 2 = 1 <;> simp [hP, hQ]
      simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    have hsqrt_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [hsum_ite, hsplit]
    by_cases ha_odd : a.1.toAdd.val % 2 = 1
    · obtain ⟨h1, h2⟩ := zmod8_odd_neighbor_card ha_odd
      rw [h1, h2]
      simp only [ev, ha_odd, ↓reduceIte]
      norm_num
      ring
    · obtain ⟨h1, h2⟩ := zmod8_even_neighbor_card ha_odd
      rw [h1, h2]
      simp only [ev, ha_odd, ↓reduceIte]
      norm_num
      linear_combination 4 * hsqrt_sq.symm

/-- Order-`8` witness 5 (`C_8 = Multiplicative (ZMod 8)`): `D*(C_8)` is not integral because
`2 + 2 * √3` is a non-integer eigenvalue. -/
theorem not_isIntegralGraph_properPoeComplGraph_zmod_eight :
    ¬ IsIntegralGraph (properPoeComplGraph (Multiplicative (ZMod 8))) := by
  intro hint
  obtain ⟨z, hz⟩ := hint _ two_add_two_sqrt_three_mem_spectrumMultiset_zmod_eight
  have hsq : ((z - 2 : ℤ) ^ 2 : ℝ) = (12 : ℤ) := by
    have h1 : 2 * Real.sqrt 3 = (z : ℝ) - 2 := by linarith
    have h2 : (2 * Real.sqrt 3) ^ 2 = ((z : ℝ) - 2) ^ 2 := by rw [h1]
    have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    push_cast
    linarith [h2, hsqrt_sq]
  rw [← Int.cast_pow] at hsq
  have hz_int : (z - 2) ^ 2 = 12 := Int.cast_injective hsq
  have hlt1 : -2 < z := by nlinarith [hz_int]
  have hlt2 : z < 6 := by nlinarith [hz_int]
  interval_cases z <;> norm_num at hz_int

/-- Order-`8` witness 5 (`C_8 = Multiplicative (ZMod 8)`): `D*(C_8)` is non-regular, non-integral,
and not isomorphic to any `XGraph h r`. -/
theorem zmod_eight_realization_properties :
    Fintype.card (Multiplicative (ZMod 8)) = 8 ∧
      ¬ (∃ k : ℕ, (properPoeComplGraph (Multiplicative (ZMod 8))).IsRegularOfDegree k) ∧
      ¬ IsIntegralGraph (properPoeComplGraph (Multiplicative (ZMod 8))) ∧
      ∀ h r : ℕ, 2 ≤ h → Even h → 1 ≤ r →
        IsEmpty (properPoeComplGraph (Multiplicative (ZMod 8)) ≃g XGraph h r) :=
  ⟨by simp, not_exists_isRegularOfDegree_properPoeComplGraph_zmod_eight,
    not_isIntegralGraph_properPoeComplGraph_zmod_eight, fun _ _ hh he hr ↦ ⟨fun φ ↦
      not_isIntegralGraph_properPoeComplGraph_zmod_eight
        ((iso_isIntegralGraph_iff φ).mpr (isIntegralGraph_XGraph hh he hr))⟩⟩

private lemma exp_zmod8 : Monoid.exponent (Multiplicative (ZMod 8)) = 8 := by
  have hall : ∀ x : Multiplicative (ZMod 8), x ^ 8 = 1 := fun x ↦ by fin_cases x <;> decide
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 8)) = 8 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hall) ?_
  have hdvd := Monoid.order_dvd_exponent (Multiplicative.ofAdd (1 : ZMod 8))
  rwa [hord] at hdvd

private lemma exp_elemAbelianThree :
    Monoid.exponent (Fin 3 → Multiplicative (ZMod 2)) = 2 := by
  have hnt : Nontrivial (Fin 3 → Multiplicative (ZMod 2)) :=
    ⟨⟨fun _ ↦ Multiplicative.ofAdd 1, 1, fun h ↦
      absurd (Multiplicative.ofAdd.injective (congrFun h 0)) (by decide)⟩⟩
  rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
  intro g hg
  exact orderOf_eq_prime (elemAbelianTwo_sq_eq_one 3 g) hg

private lemma exp_dihedralFour : Monoid.exponent (DihedralGroup 4) = 4 := by
  rw [DihedralGroup.exponent]
  decide

private lemma isoClass_ne_of_exponent_ne {G K : Type*} [Group G] [Finite G]
    [Group K] [Finite K] (h : Monoid.exponent G ≠ Monoid.exponent K) :
    isoClass G ≠ isoClass K := by
  intro heq
  obtain ⟨e⟩ := (isoClass_eq_iff G K).mp heq
  exact h (Monoid.exponent_eq_of_mulEquiv e)

private lemma isoClass_ne_of_comm_not_comm {G K : Type*} [CommGroup G] [Finite G]
    [Group K] [Finite K] (h : ∃ a b : K, a * b ≠ b * a) :
    isoClass G ≠ isoClass K := by
  intro heq
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨e⟩ := (isoClass_eq_iff G K).mp heq
  apply hab
  calc a * b = e (e.symm a * e.symm b) := by simp
    _ = e (e.symm b * e.symm a) := by rw [mul_comm]
    _ = b * a := by simp

/-- The five standard groups of order `8` (`Q_8`, `C_4 × C_2`, `C_2^3`, `D_8`, `C_8`) represent
pairwise distinct isomorphism classes. -/
theorem order_eight_pairwise_nonIso :
    [isoClass (QuaternionGroup 2),
      isoClass (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)),
      isoClass (Fin 3 → Multiplicative (ZMod 2)),
      isoClass (DihedralGroup 4),
      isoClass (Multiplicative (ZMod 8))].Pairwise (· ≠ ·) := by
  have hQ8_D8 : isoClass (QuaternionGroup 2) ≠ isoClass (DihedralGroup 4) := fun h ↦
    QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (by decide : (2 : ℕ) ≠ 0)
      ((isoClass_eq_iff (QuaternionGroup 2) (DihedralGroup 4)).mp h)
  have hQ8_nc : ∃ a b : QuaternionGroup 2, a * b ≠ b * a :=
    ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩
  have hD8_nc : ∃ a b : DihedralGroup 4, a * b ≠ b * a :=
    ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, and_true]
  refine ⟨⟨?_, ?_, hQ8_D8, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ ↦ trivial⟩
  · exact (isoClass_ne_of_comm_not_comm (G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2))
      hQ8_nc).symm
  · apply isoClass_ne_of_exponent_ne
    rw [TauCeti.exponent_quaternionGroup_two, exp_elemAbelianThree]; decide
  · apply isoClass_ne_of_exponent_ne
    rw [TauCeti.exponent_quaternionGroup_two, exp_zmod8]; decide
  · apply isoClass_ne_of_exponent_ne
    rw [zmod_four_prod_two_exponent_eq_four, exp_elemAbelianThree]; decide
  · exact isoClass_ne_of_comm_not_comm hD8_nc
  · apply isoClass_ne_of_exponent_ne
    rw [zmod_four_prod_two_exponent_eq_four, exp_zmod8]; decide
  · apply isoClass_ne_of_exponent_ne
    rw [exp_elemAbelianThree, exp_dihedralFour]; decide
  · apply isoClass_ne_of_exponent_ne
    rw [exp_elemAbelianThree, exp_zmod8]; decide
  · apply isoClass_ne_of_exponent_ne
    rw [exp_dihedralFour, exp_zmod8]; decide

/-- Summary of the Appendix order-`8` remark (line 1135): of the `5` pairwise non-isomorphic
groups of order `8`, `4` have integral `D*(G)` (`Q_8` and `C_4 × C_2` realize `XGraph 2 3` and
`XGraph 4 1`, while `C_2^3` and `D_8` yield disconnected integral graphs outside `{X_{h,r}}`) and
`1` (`C_8`) has non-integral `D*(C_8)`. -/
theorem order_eight_summary :
    (isoClass (QuaternionGroup 2) ∈ realizationFibre 1 2 ∧
        IsIntegralGraph (properPoeComplGraph (QuaternionGroup 2))) ∧
      (isoClass (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∈ realizationFibre 2 1 ∧
        IsIntegralGraph
          (properPoeComplGraph (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)))) ∧
      (¬ (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))).Connected ∧
        IsIntegralGraph (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2))) ∧
        ∀ h r : ℕ, 2 ≤ h → Even h → 1 ≤ r →
          IsEmpty (properPoeComplGraph (Fin 3 → Multiplicative (ZMod 2)) ≃g XGraph h r)) ∧
      (¬ (properPoeComplGraph (DihedralGroup 4)).Connected ∧
        IsIntegralGraph (properPoeComplGraph (DihedralGroup 4)) ∧
        ∀ h r : ℕ, 2 ≤ h → Even h → 1 ≤ r →
          IsEmpty (properPoeComplGraph (DihedralGroup 4) ≃g XGraph h r)) ∧
      (¬ IsIntegralGraph (properPoeComplGraph (Multiplicative (ZMod 8))) ∧
        ∀ h r : ℕ, 2 ≤ h → Even h → 1 ≤ r →
          IsEmpty (properPoeComplGraph (Multiplicative (ZMod 8)) ≃g XGraph h r)) :=
  ⟨⟨quaternionGroup_two_realization_properties.2.2.2.2.2,
      quaternionGroup_two_realization_properties.2.2.2.1⟩,
    ⟨zmod_four_prod_two_realization_properties.2.2.2.2.2,
      zmod_four_prod_two_realization_properties.2.2.2.1⟩,
    ⟨elemAbelianThree_realization_properties.2.1,
      elemAbelianThree_realization_properties.2.2.1,
      elemAbelianThree_realization_properties.2.2.2.2⟩,
    ⟨dihedralFour_realization_properties.2.1,
      dihedralFour_realization_properties.2.2.1,
      dihedralFour_realization_properties.2.2.2.2⟩,
    ⟨zmod_eight_realization_properties.2.2.1,
      zmod_eight_realization_properties.2.2.2⟩⟩

end OrderEight

end Papers.arxiv_2609_25957
