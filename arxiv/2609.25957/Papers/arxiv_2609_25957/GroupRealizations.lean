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

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Papers.arxiv_2609_25957.IntegralFamily
public import Papers.arxiv_2609_25957.PoeGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Algebraic Realizations of `XGraph h r` by Finite `2`-Groups of Exponent `4`

Formalization of the core realization theorems of Section 5 of `arXiv:2609.25957` inside
`namespace Papers.arxiv_2609_25957`, stated on canonical `Subgroup`, `Monoid.exponent`,
`IsPGroup 2`, `Subgroup.IsElemAbelian 2`, `CommGroup.invariantFactors`, and
`SimpleGraph.adjSpectralRadius`:

1. **Canonical `2`-torsion subgroup and elementary abelian `2`-groups**: `involutionSubgroup`,
   characteristicity, normality, elementary abelianness of `H` and `G ⧸ H` when
   `Monoid.exponent G = 4`, index/order bounds, and the elementary abelian `2`-group decomposition
   `isElemAbelian_two_top_nonempty_mulEquiv_fin_zmod_two`.
2. **Forward realization** and **integrality**: if `Monoid.exponent G = 4` and `H = {x : G | x ^
2 = 1}` is a
   subgroup of `G` with `h = Nat.card ↥H` and `H.index = r + 1`, then
   `properPoeComplGraph G ≃g XGraph h r`, which is connected, `(r * h)`-regular, and integral with
   the exact spectrum of `XGraph h r`.
3. **Converse realization**: if `properPoeComplGraph G ≃g
   XGraph h r` (`2 ≤ h`, `Even h`, `1 ≤ r`), then `IsPGroup 2 G`, `Monoid.exponent G = 4`, and
   `H = {x : G | x ^ 2 = 1}` is a subgroup of `G` with `Nat.card ↥H = h` and `H.index = r + 1`.
4. **Exact characterization and spectral invariants**: the
   iff criterion together with spectral determination of `Fintype.card G`, `involutionCount G`,
   `Nat.card ↥H`, and `H.index` from `n` and `ρ = (properPoeComplGraph G).adjSpectralRadius`
   (including invariance across any cospectral graph).
5. **Parameter restriction**: realizable `XGraph h r` must
   have `h = 2 ^ m` and `r = 2 ^ d - 1` for `1 ≤ m, d`.

## Main declarations

- `Papers.arxiv_2609_25957.involutionSubgroup`, `involutionSubgroup_characteristic`,
  `isElemAbelian_two_of_coe_eq_sq_eq_one`, `quotient_isElemAbelian_two_of_exponent_eq_four`,
  `isElemAbelian_two_top_nonempty_mulEquiv_fin_zmod_two`,
  `isElemAbelian_two_subgroup_nonempty_mulEquiv_fin_zmod_two`.
- `Papers.arxiv_2609_25957.forward_realization`, `forward_realization_of_card_index`,
  `forward_realization_params`, `forward_integral_connected_regular`,
  `forward_integral_spectrumMultiset`, `forward_integral`.
- `Papers.arxiv_2609_25957.converse_realization`.
- `Papers.arxiv_2609_25957.exact_characterization`, `areCospectral_adjSpectralRadius_eq`,
  `adjSpectralRadius_properPoeComplGraph_eq`, `exact_characterization_spectral_invariants`,
  `exact_characterization_of_areCospectral`.
- `Papers.arxiv_2609_25957.parameter_restriction`,
  `isPoeComplRealizable_xGraph_parameter_restriction`.

## Source correspondence

`Integral_graph.tex`, Section 5 (lines 429–630):
- Theorem `\label{forward_realization}` (lines 434–518): `forward_realization`,
  `forward_realization_of_card_index`.
- Corollary `\label{forward_integral}` (lines 521–535): `forward_integral_connected_regular`,
  `forward_integral_spectrumMultiset`, `forward_integral`.
- Theorem `\label{converse_realization}` (lines 537–576): `converse_realization`.
- Theorem `\label{exact_characterization}` (lines 579–601): `exact_characterization`,
  `exact_characterization_spectral_invariants`, `exact_characterization_of_areCospectral`.
- Corollary `\label{parameter_restriction}` (lines 606–619): `parameter_restriction`,
  `isPoeComplRealizable_xGraph_parameter_restriction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph

/-! ### 1. Canonical `2`-Torsion Subgroup and Elementary Abelian `2`-Group API -/

section TorsionSubgroup

/-- When `{x : G | x ^ 2 = 1}` is closed under multiplication, it forms a subgroup of `G`. -/
def involutionSubgroup (G : Type*) [Group G]
    (hclosed : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1) : Subgroup G where
  carrier := {x : G | x ^ 2 = 1}
  mul_mem' := hclosed _ _
  one_mem' := one_pow 2
  inv_mem' hx := by
    change (_ : G) ^ 2 = 1
    rw [inv_pow, hx, inv_one]

/-- Definitional expansion of `involutionSubgroup`. -/
theorem involutionSubgroup_def (G : Type*) [Group G]
    (hclosed : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1) :
    (involutionSubgroup G hclosed : Set G) = {x : G | x ^ 2 = 1} :=
  rfl

/-- Membership characterization of `involutionSubgroup`. -/
@[simp, grind =]
theorem mem_involutionSubgroup {G : Type*} [Group G]
    (hclosed : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1) (x : G) :
    x ∈ involutionSubgroup G hclosed ↔ x ^ 2 = 1 :=
  Iff.rfl

/-- Membership characterization for any subgroup `H` with carrier `{x : G | x ^ 2 = 1}`. -/
theorem mem_iff_sq_eq_one_of_coe_eq {G : Type*} [Group G] {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {x : G} :
    x ∈ H ↔ x ^ 2 = 1 := by
  rw [← SetLike.mem_coe, hH]
  rfl

/-- Any subgroup `H` with carrier `{x : G | x ^ 2 = 1}` is characteristic in `G`. -/
theorem characteristic_of_coe_eq_sq_eq_one {G : Type*} [Group G] {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    H.Characteristic := by
  refine Subgroup.characteristic_iff_comap_eq.mpr fun φ ↦ ?_
  ext x
  rw [Subgroup.mem_comap, mem_iff_sq_eq_one_of_coe_eq hH, mem_iff_sq_eq_one_of_coe_eq hH,
    ← map_pow, map_eq_one_iff φ.toMonoidHom φ.injective]

/-- `involutionSubgroup` is characteristic in `G`. -/
theorem involutionSubgroup_characteristic (G : Type*) [Group G]
    (hclosed : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1) :
    (involutionSubgroup G hclosed).Characteristic :=
  characteristic_of_coe_eq_sq_eq_one (involutionSubgroup_def G hclosed)

/-- Any subgroup `H` with carrier `{x : G | x ^ 2 = 1}` is normal in `G`. -/
theorem normal_of_coe_eq_sq_eq_one {G : Type*} [Group G] {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    H.Normal :=
  let _ := characteristic_of_coe_eq_sq_eq_one hH
  Subgroup.normal_of_characteristic H

private lemma mul_comm_of_sq_eq_one {G : Type*} [Group G]
    (hsq : ∀ x : G, x ^ 2 = 1) (x y : G) : x * y = y * x := by
  have hinv : ∀ a : G, a⁻¹ = a := fun a ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq a)
  calc
    x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]

/-- Any subgroup `H` with carrier `{x : G | x ^ 2 = 1}` is an elementary abelian `2`-subgroup. -/
theorem isElemAbelian_two_of_coe_eq_sq_eq_one {G : Type*} [Group G] {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    H.IsElemAbelian 2 := by
  refine ⟨⟨⟨fun a b ↦ ?_⟩⟩, fun x hx ↦ (mem_iff_sq_eq_one_of_coe_eq hH).mp hx⟩
  have ha : (a : G) ^ 2 = 1 := (mem_iff_sq_eq_one_of_coe_eq hH).mp a.2
  have hb : (b : G) ^ 2 = 1 := (mem_iff_sq_eq_one_of_coe_eq hH).mp b.2
  have hab : (a * b : G) ^ 2 = 1 := (mem_iff_sq_eq_one_of_coe_eq hH).mp (H.mul_mem a.2 b.2)
  have hinv : ∀ u : G, u ^ 2 = 1 → u⁻¹ = u := fun u hu ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hu)
  apply Subtype.ext
  calc
    (a : G) * (b : G) = ((a : G) * (b : G))⁻¹ := (hinv _ hab).symm
    _ = (b : G)⁻¹ * (a : G)⁻¹ := mul_inv_rev _ _
    _ = (b : G) * (a : G) := by rw [hinv _ hb, hinv _ ha]

/-- When `Monoid.exponent G = 4` and `H = {x : G | x ^ 2 = 1}` is a subgroup, every element of
`G ⧸ H` satisfies `q ^ 2 = 1`. -/
theorem quotient_sq_eq_one_of_exponent_eq_four {G : Type*} [Group G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G} [H.Normal]
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    ∀ q : G ⧸ H, q ^ 2 = 1 := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_iff_sq_eq_one_of_coe_eq hH]
  calc
    (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
    _ = 1 := by rw [← hexp, Monoid.pow_exponent_eq_one]

/-- When `Monoid.exponent G = 4` and `H = {x : G | x ^ 2 = 1}` is a subgroup, `G ⧸ H` is an
elementary abelian `2`-group. -/
theorem quotient_isElemAbelian_two_of_exponent_eq_four {G : Type*} [Group G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G} [H.Normal]
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    (⊤ : Subgroup (G ⧸ H)).IsElemAbelian 2 := by
  have hsq : ∀ q : G ⧸ H, q ^ 2 = 1 := quotient_sq_eq_one_of_exponent_eq_four hexp hH
  refine ⟨⟨⟨fun a b ↦ Subtype.ext (mul_comm_of_sq_eq_one hsq a.1 b.1)⟩⟩, fun q _ ↦ hsq q⟩

private lemma exists_sq_ne_one_of_exponent_eq_four {G : Type*} [Group G]
    (hexp : Monoid.exponent G = 4) : ∃ x : G, x ^ 2 ≠ 1 := by
  by_contra h
  push Not at h
  have hdvd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h
  rw [hexp] at hdvd
  omega

/-- Under `Monoid.exponent G = 4` and `H = {x : G | x ^ 2 = 1}`, `2 ≤ Nat.card ↥H`. -/
theorem two_le_natCard_of_exponent_eq_four {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    2 ≤ Nat.card ↥H := by
  obtain ⟨x, hx2⟩ := exists_sq_ne_one_of_exponent_eq_four hexp
  have hx4 : (x ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * 2 = 4 by decide, ← hexp, Monoid.pow_exponent_eq_one]
  have hmem : x ^ 2 ∈ H := (mem_iff_sq_eq_one_of_coe_eq hH).mpr hx4
  have hnt : Nontrivial ↥H := ⟨⟨⟨x ^ 2, hmem⟩, 1, fun h1 ↦ hx2 (congrArg Subtype.val h1)⟩⟩
  exact Nat.succ_le_of_lt Finite.one_lt_card

/-- Under `Monoid.exponent G = 4` and `H = {x : G | x ^ 2 = 1}`, `2 ≤ H.index`. -/
theorem two_le_index_of_exponent_eq_four {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    2 ≤ H.index := by
  let _ := normal_of_coe_eq_sq_eq_one hH
  obtain ⟨x, hx2⟩ := exists_sq_ne_one_of_exponent_eq_four hexp
  have hxnot : x ∉ H := fun hm ↦ hx2 ((mem_iff_sq_eq_one_of_coe_eq hH).mp hm)
  have hq : (x : G ⧸ H) ≠ 1 := fun h1 ↦ hxnot ((QuotientGroup.eq_one_iff x).mp h1)
  have hnt : Nontrivial (G ⧸ H) := ⟨⟨(x : G ⧸ H), 1, hq⟩⟩
  rw [H.index_eq_card]
  exact Nat.succ_le_of_lt Finite.one_lt_card

/-- Under `Monoid.exponent G = 4` and `H = {x : G | x ^ 2 = 1}`, `Even (Nat.card ↥H)`. -/
theorem even_natCard_of_exponent_eq_four {G : Type*} [Group G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G}
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    Even (Nat.card ↥H) := by
  obtain ⟨x, hx2⟩ := exists_sq_ne_one_of_exponent_eq_four hexp
  have hx4 : (x ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * 2 = 4 by decide, ← hexp, Monoid.pow_exponent_eq_one]
  have hmem : x ^ 2 ∈ H := (mem_iff_sq_eq_one_of_coe_eq hH).mpr hx4
  let u : ↥H := ⟨x ^ 2, hmem⟩
  have hu1 : u ≠ 1 := fun h1 ↦ hx2 (congrArg Subtype.val h1)
  have husq : u ^ 2 = 1 := Subtype.ext hx4
  have hord : orderOf u = 2 := orderOf_eq_prime husq hu1
  exact even_iff_two_dvd.mpr (hord ▸ orderOf_dvd_natCard u)

private lemma zmod_ringEquivCongr_cancel_left {a b : ℕ} (h : a = b) (x : ZMod a) :
    ZMod.ringEquivCongr h.symm (ZMod.ringEquivCongr h x) = x := by
  subst h
  simp

private lemma zmod_ringEquivCongr_cancel_right {a b : ℕ} (h : a = b) (y : ZMod b) :
    ZMod.ringEquivCongr h (ZMod.ringEquivCongr h.symm y) = y := by
  subst h
  simp

/-- Any finite group `E` satisfying `∀ x : E, x ^ 2 = 1` has order `2 ^ m` and is isomorphic to
`Fin m → Multiplicative (ZMod 2)`. -/
theorem isElemAbelian_two_top_nonempty_mulEquiv_fin_zmod_two {E : Type*} [Group E] [Finite E]
    (hsq : ∀ x : E, x ^ 2 = 1) :
    ∃ m : ℕ, 2 ^ m = Nat.card E ∧
      Nonempty (E ≃* (Fin m → Multiplicative (ZMod 2))) := by
  let instComm : CommGroup E :=
    { ‹Group E› with mul_comm := mul_comm_of_sq_eq_one hsq }
  let d : List ℕ := @CommGroup.invariantFactors E instComm _
  have hd_chain : AddCommGroup.IsInvariantFactorChain d :=
    @CommGroup.isInvariantFactorChain_invariantFactors E instComm _
  obtain ⟨e⟩ := @CommGroup.nonempty_mulEquiv_invariantFactors E instComm _
  have hexp_dvd : @Monoid.exponent E instComm.toMonoid ∣ 2 :=
    @Monoid.exponent_dvd_iff_forall_pow_eq_one E instComm.toMonoid 2 |>.mpr hsq
  have hd_two : ∀ i : Fin d.length, d[i] = 2 := by
    intro i
    have hne : d ≠ [] := List.ne_nil_of_length_pos (Fin.pos i)
    have h1 : 1 < d[i] := hd_chain.one_lt (List.getElem_mem i.2)
    have hlast : d[i] ∣ d.getLast hne := hd_chain.dvd_getLast hne (List.getElem_mem i.2)
    have hlast_exp : d.getLast hne = @Monoid.exponent E instComm.toMonoid :=
      @CommGroup.getLast_invariantFactors_eq_exponent E instComm _ hne
    have hdvd2 : d[i] ∣ 2 := hlast_exp ▸ hlast |>.trans hexp_dvd
    exact (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left h1.ne'
  have hprod : d.prod = 2 ^ d.length := by
    have hmap : d = List.replicate d.length 2 := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simpa using hd_two ⟨j, hj⟩
    conv_lhs => rw [hmap, List.prod_replicate]
  have hcard : 2 ^ d.length = Nat.card E := by
    rw [← hprod]
    exact @CommGroup.prod_invariantFactors E instComm _
  let e_pi : (∀ i : Fin d.length, Multiplicative (ZMod d[i])) ≃*
      (Fin d.length → Multiplicative (ZMod 2)) :=
    { toFun := fun f i ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (hd_two i) (f i).toAdd)
      invFun := fun g i ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (hd_two i).symm (g i).toAdd)
      left_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective
        (zmod_ringEquivCongr_cancel_left (hd_two i) (f i).toAdd)
      right_inv := fun g ↦ funext fun i ↦ Multiplicative.toAdd.injective
        (zmod_ringEquivCongr_cancel_right (hd_two i) (g i).toAdd)
      map_mul' := fun f g ↦ funext fun i ↦ by
        simp [map_add] }
  exact ⟨d.length, hcard, ⟨e.trans e_pi⟩⟩

/-- Subgroup version of `isElemAbelian_two_top_nonempty_mulEquiv_fin_zmod_two`. -/
theorem isElemAbelian_two_subgroup_nonempty_mulEquiv_fin_zmod_two {G : Type*} [Group G]
    (H : Subgroup G) [Finite ↥H] (hH : ∀ x ∈ H, x ^ 2 = 1) :
    ∃ m : ℕ, Nat.card ↥H = 2 ^ m ∧
      Nonempty (↥H ≃* (Fin m → Multiplicative (ZMod 2))) := by
  obtain ⟨m, hm, ⟨e⟩⟩ :=
    isElemAbelian_two_top_nonempty_mulEquiv_fin_zmod_two (E := ↥H)
      fun x ↦ Subtype.ext (hH x.1 x.2)
  exact ⟨m, hm.symm, ⟨e⟩⟩

end TorsionSubgroup

/-! ### 2. Forward Realization and Integrality (`forward_realization`, `forward_integral`) -/

section ForwardRealization

private def cosetMatchingGraph {G : Type*} [Group G] (H : Subgroup G)
    (q : G ⧸ H) : SimpleGraph {x : G // (x : G ⧸ H) = q} where
  Adj x y := x ≠ y ∧ x.1 * y.1 = 1
  symm.symm _ _ h := ⟨h.1.symm, by
    have hinv : _ = _ := mul_eq_one_iff_inv_eq.mp h.2
    rw [← hinv, inv_mul_cancel]⟩
  loopless.irrefl _ h := h.1 rfl

private lemma cosetMatchingGraph_adj {G : Type*} [Group G] (H : Subgroup G)
    (q : G ⧸ H) (x y : {g : G // (g : G ⧸ H) = q}) :
    (cosetMatchingGraph H q).Adj x y ↔ x ≠ y ∧ x.1 * y.1 = 1 :=
  Iff.rfl

private lemma cosetMatchingGraph_isRegularOfDegree_one {G : Type*} [Group G] [Fintype G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G} [H.Normal]
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {q : G ⧸ H} (hq : q ≠ 1)
    [DecidablePred fun x : G ↦ (x : G ⧸ H) = q]
    [DecidableRel (cosetMatchingGraph H q).Adj] :
    (cosetMatchingGraph H q).IsRegularOfDegree 1 := by
  have hqsq : q ^ 2 = 1 := quotient_sq_eq_one_of_exponent_eq_four hexp hH q
  have hqinv : q⁻¹ = q := inv_eq_of_mul_eq_one_right (by simpa [sq] using hqsq)
  intro x
  have hxinv_q : ((x.1⁻¹ : G) : G ⧸ H) = q := by
    rw [QuotientGroup.mk_inv, x.2, hqinv]
  have hxinv_ne : (⟨x.1⁻¹, hxinv_q⟩ : {g : G // (g : G ⧸ H) = q}) ≠ x := by
    intro heq
    have hval : x.1⁻¹ = x.1 := congrArg Subtype.val heq
    have hx2 : x.1 ^ 2 = 1 := by
      rw [sq]
      calc x.1 * x.1 = x.1 * x.1⁻¹ := by nth_rw 2 [← hval]
        _ = 1 := mul_inv_cancel x.1
    have hxH : x.1 ∈ H := (mem_iff_sq_eq_one_of_coe_eq hH).mpr hx2
    apply hq
    rw [← x.2, QuotientGroup.eq_one_iff]
    exact hxH
  rw [← card_neighborFinset_eq_degree]
  have hnb : (cosetMatchingGraph H q).neighborFinset x = {⟨x.1⁻¹, hxinv_q⟩} := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_singleton, cosetMatchingGraph_adj]
    constructor
    · intro hadj
      exact Subtype.ext (eq_inv_of_mul_eq_one_right hadj.2)
    · intro hy
      subst hy
      exact ⟨hxinv_ne.symm, mul_inv_cancel x.1⟩
  rw [hnb, Finset.card_singleton]

private lemma card_coset_eq_card_subgroup {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [H.Normal] (q : G ⧸ H)
    [DecidablePred fun x : G ↦ (x : G ⧸ H) = q] :
    Fintype.card {x : G // (x : G ⧸ H) = q} = Nat.card ↥H := by
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective q
  let e : ↥H ≃ {x : G // (x : G ⧸ H) = q} :=
    { toFun := fun u ↦ ⟨g₀ * u.1, by
        rw [QuotientGroup.mk_mul, hg₀, (QuotientGroup.eq_one_iff u.1).mpr u.2, mul_one]⟩
      invFun := fun x ↦ ⟨g₀⁻¹ * x.1, by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg₀, x.2,
          inv_mul_cancel]⟩
      left_inv := fun u ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e.symm]

private lemma nonempty_coset_iso_perfectMatchingGraph {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) {H : Subgroup G} [H.Normal]
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {q : G ⧸ H} (hq : q ≠ 1) :
    Nonempty (perfectMatchingGraph (Nat.card ↥H / 2) ≃g cosetMatchingGraph H q) := by
  classical
  let _ := Fintype.ofFinite G
  have hreg := cosetMatchingGraph_isRegularOfDegree_one hexp hH hq
  have heven := even_natCard_of_exponent_eq_four hexp hH
  have hcard : Fintype.card {x : G // (x : G ⧸ H) = q} = 2 * (Nat.card ↥H / 2) := by
    rw [card_coset_eq_card_subgroup H q]
    obtain ⟨m, hm⟩ := heven
    omega
  exact nonempty_iso_perfectMatchingGraph_of_isRegularOfDegree_one hreg hcard

/-- Theorem `\label{forward_realization}`: if `Monoid.exponent G = 4` and
`H = {x : G | x ^ 2 = 1}` is a subgroup of a finite group `G`, then `properPoeComplGraph G` is
isomorphic to `XGraph (Nat.card ↥H) (H.index - 1)`. -/
theorem forward_realization {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) :
    IsPoeComplRealization G (XGraph (Nat.card ↥H) (H.index - 1)) := by
  classical
  let _ := Fintype.ofFinite G
  have : H.Normal := normal_of_coe_eq_sq_eq_one hH
  let h := Nat.card ↥H
  let r := H.index - 1
  have h2G : IsPGroup 2 G := isPGroup_two_of_exponent_eq_four hexp
  have hqsq : ∀ q : G ⧸ H, q ^ 2 = 1 := quotient_sq_eq_one_of_exponent_eq_four hexp hH
  have hh2 : 2 ≤ h := two_le_natCard_of_exponent_eq_four hexp hH
  have hidx2 : 2 ≤ H.index := two_le_index_of_exponent_eq_four hexp hH
  have hcardH : Fintype.card {x : ↥H // x ≠ 1} = h - 1 := by
    rw [card_nonidentity, ← Nat.card_eq_fintype_card]
  have hcardQ : Fintype.card {q : G ⧸ H // q ≠ 1} = r := by
    rw [card_nonidentity, ← Nat.card_eq_fintype_card, ← H.index_eq_card]
  let eH : Fin (h - 1) ≃ {x : ↥H // x ≠ 1} := Fintype.equivFinOfCardEq hcardH |>.symm
  let eQ : Fin r ≃ {q : G ⧸ H // q ≠ 1} := Fintype.equivFinOfCardEq hcardQ |>.symm
  let φ : ∀ i : Fin r,
      perfectMatchingGraph (h / 2) ≃g cosetMatchingGraph H (eQ i).1 := fun i ↦
    (nonempty_coset_iso_perfectMatchingGraph hexp hH (eQ i).2).some
  have mem_H_sq : ∀ {g : G}, g ∈ H ↔ g ^ 2 = 1 := mem_iff_sq_eq_one_of_coe_eq hH
  have notMem_H_order_ne_two : ∀ {g : G}, g ∉ H → orderOf g ≠ 2 := by
    intro g hg hord
    apply hg
    rw [mem_H_sq, ← hord, pow_orderOf_eq_one]
  let toG : XVertex h r → {g : G // g ≠ 1} := fun v ↦
    match v with
    | .inl u => ⟨(eH u).1.1, fun h1 ↦ (eH u).2 (Subtype.ext h1)⟩
    | .inr (i, p) =>
        ⟨(φ i p).1, fun h1 ↦ (eQ i).2 (by rw [← (φ i p).2, h1, QuotientGroup.mk_one])⟩
  let ofG : {g : G // g ≠ 1} → XVertex h r := fun x ↦
    if hx : x.1 ∈ H then
      Sum.inl (eH.symm ⟨⟨x.1, hx⟩, fun h1 ↦ x.2 (congrArg Subtype.val h1)⟩)
    else
      let q : {q : G ⧸ H // q ≠ 1} :=
        ⟨QuotientGroup.mk x.1, fun h1 ↦ hx ((QuotientGroup.eq_one_iff x.1).mp h1)⟩
      let i : Fin r := eQ.symm q
      let cx : {y : G // (y : G ⧸ H) = (eQ i).1} :=
        ⟨x.1, by simp [i, q, eQ.apply_symm_apply]⟩
      Sum.inr (i, (φ i).symm cx)
  have hleft : Function.LeftInverse ofG toG := by
    rintro (u | ⟨i, p⟩)
    · have hmem : (eH u).1.1 ∈ H := (eH u).1.2
      simp only [toG, ofG, hmem, ↓reduceDIte]
      have hsub :
          (⟨(eH u).1, fun h1 ↦ (eH u).2 h1⟩ : {x : ↥H // x ≠ 1}) = eH u :=
        Subtype.ext (Subtype.ext rfl)
      rw [hsub, eH.symm_apply_apply]
    · have hnot : (φ i p).1 ∉ H := fun hm ↦
        (eQ i).2 (by rw [← (φ i p).2, QuotientGroup.eq_one_iff]; exact hm)
      simp only [toG, ofG, hnot, ↓reduceDIte]
      have hqeq :
          (⟨QuotientGroup.mk (φ i p).1,
              fun h1 ↦ hnot ((QuotientGroup.eq_one_iff (φ i p).1).mp h1)⟩ :
            {q : G ⧸ H // q ≠ 1}) = eQ i :=
        Subtype.ext (φ i p).2
      have hieq : eQ.symm ⟨QuotientGroup.mk (φ i p).1,
          fun h1 ↦ hnot ((QuotientGroup.eq_one_iff (φ i p).1).mp h1)⟩ = i := by
        rw [hqeq, eQ.symm_apply_apply]
      congr 1
      refine Prod.ext hieq ?_
      have hcast : ∀ {j : Fin r} (hj : j = i) (y : {g : G // (g : G ⧸ H) = (eQ j).1})
          (hy : y.1 = (φ i p).1), (φ j).symm y = p := by
        rintro j rfl y hy
        have hy' : y = φ j p := Subtype.ext hy
        rw [hy', (φ j).symm_apply_apply]
      exact hcast hieq _ rfl
  have hright : Function.RightInverse ofG toG := by
    intro ⟨g, hg⟩
    by_cases hm : g ∈ H
    · simp only [ofG, hm, ↓reduceDIte, toG, eH.apply_symm_apply]
    · simp only [ofG, hm, ↓reduceDIte, toG]
      ext
      dsimp only
      set q : {q : G ⧸ H // q ≠ 1} :=
        ⟨QuotientGroup.mk g, fun h1 ↦ hm ((QuotientGroup.eq_one_iff g).mp h1)⟩
      set i : Fin r := eQ.symm q
      set cx : {y : G // (y : G ⧸ H) = (eQ i).1} :=
        ⟨g, by simp [i, q, eQ.apply_symm_apply]⟩
      have hinv : φ i ((φ i).symm cx) = cx := (φ i).apply_symm_apply cx
      exact congrArg Subtype.val hinv
  let equiv : XVertex h r ≃ {g : G // g ≠ 1} :=
    { toFun := toG, invFun := ofG, left_inv := hleft, right_inv := hright }
  have hadj_iff : ∀ a b : XVertex h r,
      (XGraph h r).Adj a b ↔ (properPoeComplGraph G).Adj (equiv a) (equiv b) := by
    intro a b
    rw [properPoeComplGraph_adj_iff_of_isPGroup_two h2G]
    have hne_iff : equiv a ≠ equiv b ↔ a ≠ b := equiv.injective.ne_iff
    rw [hne_iff]
    rcases a with u₁ | ⟨i₁, p₁⟩ <;> rcases b with u₂ | ⟨i₂, p₂⟩
    · -- (1) `H^*` is independent in `D*(G)`
      simp only [XGraph_adj, false_iff, not_and]
      intro hne
      have hxH : (equiv (.inl u₁)).1 ∈ H := (eH u₁).1.2
      have hyH : (equiv (.inl u₂)).1 ∈ H := (eH u₂).1.2
      have hmul_H : (equiv (.inl u₁)).1 * (equiv (.inl u₂)).1 ∈ H := H.mul_mem hxH hyH
      have hmul_sq : ((equiv (.inl u₁)).1 * (equiv (.inl u₂)).1) ^ 2 = 1 :=
        mem_H_sq.mp hmul_H
      have hmul_ne : (equiv (.inl u₁)).1 * (equiv (.inl u₂)).1 ≠ 1 := by
        intro h1
        apply hne
        apply equiv.injective
        ext
        have hinv1 : (equiv (.inl u₁)).1⁻¹ = (equiv (.inl u₁)).1 :=
          inv_eq_of_mul_eq_one_right (by simpa [sq] using mem_H_sq.mp hxH)
        have heq2 : (equiv (.inl u₂)).1 = (equiv (.inl u₁)).1⁻¹ :=
          eq_inv_of_mul_eq_one_right h1
        exact (heq2.trans hinv1).symm
      exact not_not.mpr (orderOf_eq_prime hmul_sq hmul_ne)
    · -- (2) `H^*` is completely joined to every nontrivial coset `C_i`
      have hne : Sum.inl u₁ ≠ (Sum.inr (i₂, p₂) : XVertex h r) := by simp
      have hxH : (equiv (.inl u₁)).1 ∈ H := (eH u₁).1.2
      have hy_not : (equiv (.inr (i₂, p₂))).1 ∉ H := fun hm ↦
        (eQ i₂).2 (by rw [← (φ i₂ p₂).2, QuotientGroup.eq_one_iff]; exact hm)
      have hmul_not : (equiv (.inl u₁)).1 * (equiv (.inr (i₂, p₂))).1 ∉ H := by
        intro hm
        apply hy_not
        have hinv : (equiv (.inl u₁)).1⁻¹ ∈ H := H.inv_mem hxH
        simpa using H.mul_mem hinv hm
      simp [hne, notMem_H_order_ne_two hmul_not]
    · -- (2) symmetric: nontrivial coset `C_i` to `H^*`
      have hne : (Sum.inr (i₁, p₁) : XVertex h r) ≠ Sum.inl u₂ := by simp
      have hyH : (equiv (.inl u₂)).1 ∈ H := (eH u₂).1.2
      have hx_not : (equiv (.inr (i₁, p₁))).1 ∉ H := fun hm ↦
        (eQ i₁).2 (by rw [← (φ i₁ p₁).2, QuotientGroup.eq_one_iff]; exact hm)
      have hmul_not : (equiv (.inr (i₁, p₁))).1 * (equiv (.inl u₂)).1 ∉ H := by
        intro hm
        apply hx_not
        have hinv : (equiv (.inl u₂)).1⁻¹ ∈ H := H.inv_mem hyH
        simpa [mul_assoc] using H.mul_mem hm hinv
      simp [hne, notMem_H_order_ne_two hmul_not]
    · by_cases hi : i₁ = i₂
      · -- (3) Each `C_i` induces `(h/2) K_2` via `x ↔ x⁻¹`
        subst hi
        have hx_q : ((equiv (.inr (i₁, p₁))).1 : G ⧸ H) = (eQ i₁).1 := (φ i₁ p₁).2
        have hy_q : ((equiv (.inr (i₁, p₂))).1 : G ⧸ H) = (eQ i₁).1 := (φ i₁ p₂).2
        have hmul_H : (equiv (.inr (i₁, p₁))).1 * (equiv (.inr (i₁, p₂))).1 ∈ H := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hx_q, hy_q, ← sq, hqsq]
        have hmul_sq : ((equiv (.inr (i₁, p₁))).1 * (equiv (.inr (i₁, p₂))).1) ^ 2 = 1 :=
          mem_H_sq.mp hmul_H
        have hord_iff : orderOf ((equiv (.inr (i₁, p₁))).1 * (equiv (.inr (i₁, p₂))).1) ≠ 2 ↔
            (equiv (.inr (i₁, p₁))).1 * (equiv (.inr (i₁, p₂))).1 = 1 := by
          constructor
          · intro hne2
            by_contra hne1
            exact hne2 (orderOf_eq_prime hmul_sq hne1)
          · intro h1
            rw [h1, orderOf_one]
            decide
        have hadj_coset :
            (XGraph h r).Adj (.inr (i₁, p₁)) (.inr (i₁, p₂)) ↔
              (cosetMatchingGraph H (eQ i₁).1).Adj (φ i₁ p₁) (φ i₁ p₂) := by
          rw [(φ i₁).map_rel_iff]
          simp [XGraph_adj, perfectMatchingGraph_adj]
        rw [hadj_coset, cosetMatchingGraph_adj, hord_iff]
        have hne_sub : (φ i₁ p₁ ≠ φ i₁ p₂) ↔
            ((Sum.inr (i₁, p₁) : XVertex h r) ≠ Sum.inr (i₁, p₂)) := by
          constructor
          · intro hneq heq
            apply hneq
            have hp : p₁ = p₂ := congrArg Prod.snd (Sum.inr.inj heq)
            subst hp
            rfl
          · intro hneq heq
            apply hneq
            have hp : p₁ = p₂ := (φ i₁).injective heq
            subst hp
            rfl
        simp only [hne_sub]
        rfl
      · -- (4) Distinct nontrivial cosets are completely joined
        have hne : (Sum.inr (i₁, p₁) : XVertex h r) ≠ Sum.inr (i₂, p₂) := by
          intro h
          exact hi (congrArg Prod.fst (Sum.inr.inj h))
        have hx_q : ((equiv (.inr (i₁, p₁))).1 : G ⧸ H) = (eQ i₁).1 := (φ i₁ p₁).2
        have hy_q : ((equiv (.inr (i₂, p₂))).1 : G ⧸ H) = (eQ i₂).1 := (φ i₂ p₂).2
        have hmul_not : (equiv (.inr (i₁, p₁))).1 * (equiv (.inr (i₂, p₂))).1 ∉ H := by
          intro hm
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hx_q, hy_q] at hm
          have hqinv : (eQ i₁).1⁻¹ = (eQ i₁).1 :=
            inv_eq_of_mul_eq_one_right (by simpa [sq] using hqsq (eQ i₁).1)
          have hqeq : (eQ i₂).1 = (eQ i₁).1 := (eq_inv_of_mul_eq_one_right hm).trans hqinv
          exact hi (eQ.injective (Subtype.ext hqeq.symm))
        simp [XGraph_adj, hi, hne, notMem_H_order_ne_two hmul_not]
  exact ⟨({ toEquiv := equiv, map_rel_iff' := fun {a b} ↦ (hadj_iff a b).symm } :
    XGraph h r ≃g properPoeComplGraph G).symm⟩

/-- Corollary of `forward_realization` with explicit parameters `h = Nat.card ↥H` and
`H.index = r + 1`. -/
theorem forward_realization_of_card_index {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {h r : ℕ}
    (hh : Nat.card ↥H = h) (hr : H.index = r + 1) :
    IsPoeComplRealization G (XGraph h r) := by
  have hr' : H.index - 1 = r := by omega
  subst hh
  subst hr'
  exact forward_realization hexp H hH

/-- Parameter bounds `(2 ≤ h, Even h, 1 ≤ r)` under the hypotheses of `forward_realization`. -/
theorem forward_realization_params {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {h r : ℕ}
    (hh : Nat.card ↥H = h) (hr : H.index = r + 1) :
    2 ≤ h ∧ Even h ∧ 1 ≤ r := by
  have hh2 : 2 ≤ h := hh ▸ two_le_natCard_of_exponent_eq_four hexp hH
  have hhe : Even h := hh ▸ even_natCard_of_exponent_eq_four hexp hH
  have hr2 : 2 ≤ H.index := two_le_index_of_exponent_eq_four hexp hH
  exact ⟨hh2, hhe, by omega⟩

/-- Corollary `\label{forward_integral}` (connectedness and regularity): under the hypotheses of
`forward_realization`, `properPoeComplGraph G` is connected and `(r * h)`-regular. -/
theorem forward_integral_connected_regular {G : Type*} [Group G] [Fintype G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {h r : ℕ}
    (hh : Nat.card ↥H = h) (hr : H.index = r + 1) :
    (properPoeComplGraph G).Connected ∧ (properPoeComplGraph G).IsRegularOfDegree (r * h) := by
  obtain ⟨φ⟩ := forward_realization_of_card_index hexp H hH hh hr
  obtain ⟨hh2, hhe, hr1⟩ := forward_realization_params hexp H hH hh hr
  have hconn : (properPoeComplGraph G).Connected :=
    φ.connected_iff.mpr (connected_XGraph hh2 hhe hr1)
  have hregX := isRegularOfDegree_XGraph hhe hr1
  have hreg : (properPoeComplGraph G).IsRegularOfDegree (r * h) := fun v ↦ by
    rw [← φ.degree_eq v, hregX (φ v)]
  exact ⟨hconn, hreg⟩

/-- Corollary `\label{forward_integral}` (spectrum multiset): under the hypotheses of
`forward_realization`, `properPoeComplGraph G` has the exact spectrum multiset of `XGraph h r`. -/
theorem forward_integral_spectrumMultiset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {h r : ℕ}
    (hh : Nat.card ↥H = h) (hr : H.index = r + 1) :
    (properPoeComplGraph G).spectrumMultiset =
      {((r * h : ℕ) : ℝ)} + Multiset.replicate r (1 - (h : ℝ)) +
        Multiset.replicate (r * (h / 2 - 1)) (1 : ℝ) +
        Multiset.replicate (h - 2) (0 : ℝ) +
        Multiset.replicate (r * h / 2) (-1 : ℝ) := by
  obtain ⟨φ⟩ := forward_realization_of_card_index hexp H hH hh hr
  obtain ⟨hh2, hhe, hr1⟩ := forward_realization_params hexp H hH hh hr
  rw [φ.spectrumMultiset_eq, xGraph_spectrumMultiset hh2 hhe hr1]

/-- Corollary `\label{forward_integral}`: under the hypotheses of `forward_realization`,
`properPoeComplGraph G` is connected, `(r * h)`-regular, and integral with the exact spectrum
multiset of `XGraph h r`. -/
theorem forward_integral {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hexp : Monoid.exponent G = 4) (H : Subgroup G)
    (hH : (H : Set G) = {x : G | x ^ 2 = 1}) {h r : ℕ}
    (hh : Nat.card ↥H = h) (hr : H.index = r + 1) :
    (properPoeComplGraph G).Connected ∧
      (properPoeComplGraph G).IsRegularOfDegree (r * h) ∧
      IsIntegralGraph (properPoeComplGraph G) ∧
      (properPoeComplGraph G).spectrumMultiset =
        {((r * h : ℕ) : ℝ)} + Multiset.replicate r (1 - (h : ℝ)) +
          Multiset.replicate (r * (h / 2 - 1)) (1 : ℝ) +
          Multiset.replicate (h - 2) (0 : ℝ) +
          Multiset.replicate (r * h / 2) (-1 : ℝ) := by
  obtain ⟨φ⟩ := forward_realization_of_card_index hexp H hH hh hr
  obtain ⟨hh2, hhe, hr1⟩ := forward_realization_params hexp H hH hh hr
  obtain ⟨hconn, hreg⟩ := forward_integral_connected_regular hexp H hH hh hr
  have hint : IsIntegralGraph (properPoeComplGraph G) :=
    (iso_isIntegralGraph_iff φ).mpr (isIntegralGraph_XGraph hh2 hhe hr1)
  have hspec := forward_integral_spectrumMultiset hexp H hH hh hr
  exact ⟨hconn, hreg, hint, hspec⟩

end ForwardRealization

/-! ### 3. Converse Realization (`converse_realization`) -/

section ConverseRealization

private lemma exists_mem_center_orderOf_eq_two {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (h2G : IsPGroup 2 G) : ∃ z : G, z ∈ Subgroup.center G ∧ orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Subgroup.center G).ohm 2 1 ≠ ⊥ := h2G.center_ohm_one_ne_bot
  by_contra h
  push Not at h
  apply hne
  rw [← le_bot_iff, Subgroup.ohm_le_iff]
  intro z hz hpow
  rw [pow_one] at hpow
  by_contra hz1
  rw [Subgroup.mem_bot] at hz1
  exact h z hz (orderOf_eq_prime hpow hz1)

private def tagVertex {h r : ℕ} :
    Fin (h - 1) ⊕ (Fin r × (Fin (h / 2) × Bool)) → Option (Fin r)
  | .inl _ => none
  | .inr (i, _) => some i

private lemma xGraphComplSum_reach_tag {h r : ℕ}
    {a b : Fin (h - 1) ⊕ (Fin r × (Fin (h / 2) × Bool))}
    (hreach :
      ((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Reachable a b) :
    tagVertex a = tagVertex b := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons x y _ hxy _ ih =>
    have hstep : tagVertex x = tagVertex y := by
      rcases x with u₁ | ⟨i₁, p₁⟩ <;> rcases y with u₂ | ⟨i₂, p₂⟩
      · rfl
      · simp at hxy
      · simp at hxy
      · rw [sum_adj_inr, repSum_adj] at hxy
        dsimp only at hxy
        simp [tagVertex, hxy.1]
    exact hstep.trans ih

private lemma cocktailPartyGraph_unique_nonneighbor {d : ℕ} {p q₁ q₂ : Fin d × Bool}
    (hq₁ : q₁ ≠ p) (hq₂ : q₂ ≠ p)
    (hn₁ : ¬ (cocktailPartyGraph d).Adj p q₁) (hn₂ : ¬ (cocktailPartyGraph d).Adj p q₂) :
    q₁ = q₂ := by
  simp only [cocktailPartyGraph_adj, not_not] at hn₁ hn₂
  rcases p with ⟨a, b⟩
  rcases q₁ with ⟨a₁, b₁⟩
  rcases q₂ with ⟨a₂, b₂⟩
  dsimp only at hn₁ hn₂
  have ha₁ : a₁ = a := hn₁.symm
  have ha₂ : a₂ = a := hn₂.symm
  subst ha₁ ha₂
  have hb₁ : b₁ ≠ b := fun hb ↦ hq₁ (by subst hb; rfl)
  have hb₂ : b₂ ≠ b := fun hb ↦ hq₂ (by subst hb; rfl)
  cases b₁ <;> cases b₂ <;> cases b <;> simp_all

private lemma xGraphComplSum_unique_reachable_nonneighbor {h r : ℕ}
    {va vb vb' : Fin (h - 1) ⊕ (Fin r × (Fin (h / 2) × Bool))}
    (hreach1 :
      ((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Reachable va vb)
    (hreach2 :
      ((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Reachable va vb')
    (hne1 : va ≠ vb) (hne2 : va ≠ vb')
    (hn1 :
      ¬ ((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Adj va vb)
    (hn2 :
      ¬ ((⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))).Adj va vb') :
    vb = vb' := by
  have ht1 := xGraphComplSum_reach_tag hreach1
  have ht2 := xGraphComplSum_reach_tag hreach2
  rcases va with u | ⟨i, p⟩
  · rcases vb with u₁ | ⟨j₁, q₁⟩
    · exfalso
      apply hn1
      simp only [sum_adj_inl, top_adj]
      intro heq
      apply hne1
      rw [heq]
    · simp [tagVertex] at ht1
  · rcases vb with u₁ | ⟨j₁, q₁⟩
    · simp [tagVertex] at ht1
    · rcases vb' with u₂ | ⟨j₂, q₂⟩
      · simp [tagVertex] at ht2
      · simp only [tagVertex, Option.some.injEq] at ht1 ht2
        subst ht1 ht2
        have hq₁ : q₁ ≠ p := fun heq ↦ hne1 (by rw [heq])
        have hq₂ : q₂ ≠ p := fun heq ↦ hne2 (by rw [heq])
        rw [sum_adj_inr, repSum_adj] at hn1 hn2
        have hnq₁ : ¬ (cocktailPartyGraph (h / 2)).Adj p q₁ := fun hadj ↦ hn1 ⟨rfl, hadj⟩
        have hnq₂ : ¬ (cocktailPartyGraph (h / 2)).Adj p q₂ := fun hadj ↦ hn2 ⟨rfl, hadj⟩
        have hqeq := cocktailPartyGraph_unique_nonneighbor hq₁ hq₂ hnq₁ hnq₂
        rw [hqeq]

private lemma involutions_commute_of_isPoeComplRealization_xGraph {h r : ℕ}
    (hh : 2 ≤ h) {G : Type*} [Group G] [Finite G]
    (h2G : IsPGroup 2 G) (hexp : Monoid.exponent G = 4) (hinv_cnt : involutionCount G = h - 1)
    (φ : properPoeComplGraph G ≃g XGraph h r) :
    ∀ a b : G, orderOf a = 2 → orderOf b = 2 → a * b = b * a := by
  let _ := Fintype.ofFinite G
  by_cases hh2 : h = 2
  · have hcard1 : Nat.card {z : G // orderOf z = 2} = 1 := by
      rw [← involutionCount_def, hinv_cnt, hh2]
    let _ : Subsingleton {z : G // orderOf z = 2} :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    intro a b ha hb
    have hab : (⟨a, ha⟩ : {z : G // orderOf z = 2}) = ⟨b, hb⟩ := Subsingleton.elim _ _
    have hval : a = b := congrArg Subtype.val hab
    rw [hval]
  · have hnt : Nontrivial G := by
      have hcard : 2 ≤ Fintype.card G := by
        have hv : Fintype.card {x : G // x ≠ 1} = Fintype.card (XVertex h r) :=
          Fintype.card_congr φ.toEquiv
        have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
        rw [card_nonidentity] at hv
        have hpos : 0 < Fintype.card (XVertex h r) := by
          have : Nonempty (Fin (h - 1)) := Fin.pos_iff_nonempty.mp (by omega)
          exact Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨0, by omega⟩⟩
        omega
      exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z, hz_center, hz_ord⟩ := exists_mem_center_orderOf_eq_two h2G
    have hz1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
    have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
    have hreach_z : ∀ {t : G} (ht : orderOf t = 2) (ht1 : t ≠ 1),
        (properPrimeOrderGraph G).Reachable ⟨z, hz1⟩ ⟨t, ht1⟩ := by
      intro t ht ht1
      by_cases hzt : z = t
      · have hsub : (⟨z, hz1⟩ : {g : G // g ≠ 1}) = ⟨t, ht1⟩ := Subtype.ext hzt
        rw [hsub]
      · have hcomm : z * t = t * z := (Subgroup.mem_center_iff.mp hz_center t).symm
        have htsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
        have hmul_sq : (z * t) ^ 2 = 1 := by
          rw [Commute.mul_pow hcomm, hz_sq, htsq, mul_one]
        have hmul_ne1 : z * t ≠ 1 := by
          intro h1
          apply hzt
          have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz_sq)
          exact (hzinv.symm.trans (eq_inv_of_mul_eq_one_right h1).symm)
        have hmul_ord : orderOf (z * t) = 2 := orderOf_eq_prime hmul_sq hmul_ne1
        have hadj : (properPrimeOrderGraph G).Adj ⟨z, hz1⟩ ⟨t, ht1⟩ :=
          (properPrimeOrderGraph_adj_iff_of_isPGroup_two h2G _ _).mpr
            ⟨fun heq ↦ hzt (congrArg Subtype.val heq), hmul_ord⟩
        exact hadj.reachable
    let φc : properPrimeOrderGraph G ≃g (XGraph h r)ᶜ :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := fun {x y} ↦ by
          rw [← compl_properPoeComplGraph G, compl_adj, compl_adj, RelIso.coe_fn_toEquiv,
            φ.injective.ne_iff, φ.map_rel_iff] }
    let ψ : properPrimeOrderGraph G ≃g
        (⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2)) :=
      φc.trans (xGraphComplIso h r)
    intro a b ha hb
    by_contra hcomm_ab
    have ha1 : a ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ha; omega
    have hb1 : b ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hb; omega
    have ha_sq : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
    have hb_sq : b ^ 2 = 1 := hb ▸ pow_orderOf_eq_one b
    have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha_sq)
    have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb_sq)
    let c := a * b
    let u := c ^ 2
    have hcsq_ne : c ^ 2 ≠ 1 := by
      intro hsq
      apply hcomm_ab
      have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
      calc
        a * b = c := rfl
        _ = c⁻¹ := hcinv.symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [hbinv, hainv]
    have hc4 : c ^ 4 = 1 := by rw [← hexp]; exact Monoid.pow_exponent_eq_one c
    have husq : u ^ 2 = 1 := by dsimp [u]; rw [← pow_mul]; exact hc4
    have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by simpa [sq] using husq)
    have hconj_a : a * c * a⁻¹ = c⁻¹ := by
      dsimp [c]
      rw [hainv, mul_inv_rev, hainv, hbinv]
      calc
        a * (a * b) * a = (a * a) * b * a := by group
        _ = a ^ 2 * b * a := by rw [sq]
        _ = b * a := by rw [ha_sq, one_mul]
    have hconj_b : b * c * b⁻¹ = c⁻¹ := by
      dsimp [c]
      rw [hbinv, mul_inv_rev, hainv, hbinv]
      calc
        b * (a * b) * b = b * a * (b * b) := by group
        _ = b * a * b ^ 2 := by rw [sq]
        _ = b * a := by rw [hb_sq, mul_one]
    have hcomm_au : a * u = u * a := by
      have hconj_u : a * u * a⁻¹ = u := by
        calc
          a * u * a⁻¹ = a * (c * c) * a⁻¹ := by rw [show u = c * c from sq c]
          _ = (a * c * a⁻¹) * (a * c * a⁻¹) := by group
          _ = c⁻¹ * c⁻¹ := by rw [hconj_a]
          _ = (c * c)⁻¹ := (mul_inv_rev c c).symm
          _ = u⁻¹ := by rw [← sq]
          _ = u := huinv
      calc
        a * u = (a * u * a⁻¹) * a := by group
        _ = u * a := by rw [hconj_u]
    have hcomm_bu : b * u = u * b := by
      have hconj_u : b * u * b⁻¹ = u := by
        calc
          b * u * b⁻¹ = b * (c * c) * b⁻¹ := by rw [show u = c * c from sq c]
          _ = (b * c * b⁻¹) * (b * c * b⁻¹) := by group
          _ = c⁻¹ * c⁻¹ := by rw [hconj_b]
          _ = (c * c)⁻¹ := (mul_inv_rev c c).symm
          _ = u⁻¹ := by rw [← sq]
          _ = u := huinv
      calc
        b * u = (b * u * b⁻¹) * b := by group
        _ = u * b := by rw [hconj_u]
    let b' := b * u
    have hb'sq : b' ^ 2 = 1 := by
      dsimp [b']
      rw [Commute.mul_pow hcomm_bu, hb_sq, husq, mul_one]
    have hb'1 : b' ≠ 1 := by
      intro h1
      apply hcomm_ab
      have hbu : u = b := (mul_eq_one_iff_inv_eq.mp h1).symm.trans hbinv
      rw [← hbu, hcomm_au]
    have hb'ord : orderOf b' = 2 := orderOf_eq_prime hb'sq hb'1
    have hbb' : b ≠ b' := by
      intro heq
      apply hcsq_ne
      have heq' : b * 1 = b * u := by simpa [b'] using heq
      exact (mul_left_cancel heq').symm
    have hcomm_ab' : a * b' ≠ b' * a := by
      intro heq
      have h1 : c * u = c⁻¹ * u := by
        calc
          c * u = a * (b * u) := by dsimp [c]; group
          _ = a * b' := rfl
          _ = b' * a := heq
          _ = b * (u * a) := by dsimp [b']; group
          _ = b * (a * u) := by rw [hcomm_au]
          _ = (b * a) * u := by group
          _ = c⁻¹ * u := by dsimp [c]; rw [mul_inv_rev, hainv, hbinv]
      have hccinv : c = c⁻¹ := mul_right_cancel h1
      apply hcsq_ne
      rw [sq]
      calc c * c = c * c⁻¹ := by nth_rw 2 [hccinv]
        _ = 1 := mul_inv_cancel c
    have not_adj_of_noncomm : ∀ {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2)
        (hx1 : x ≠ 1) (hy1 : y ≠ 1), x * y ≠ y * x →
        ¬ (properPrimeOrderGraph G).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ := by
      intro x y hx hy hx1 hy1 hnc hadj
      rw [properPrimeOrderGraph_adj_iff_of_isPGroup_two h2G] at hadj
      have hmul_sq : (x * y) ^ 2 = 1 := hadj.2 ▸ pow_orderOf_eq_one (x * y)
      have hxsq : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
      have hysq : y ^ 2 = 1 := hy ▸ pow_orderOf_eq_one y
      have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hxsq)
      have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa [sq] using hysq)
      have hinv : (x * y)⁻¹ = x * y :=
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hmul_sq)
      apply hnc
      calc
        x * y = (x * y)⁻¹ := hinv.symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hyinv, hxinv]
    have hreach_ab :
        (properPrimeOrderGraph G).Reachable ⟨a, ha1⟩ ⟨b, hb1⟩ :=
      (hreach_z ha ha1).symm.trans (hreach_z hb hb1)
    have hreach_ab' :
        (properPrimeOrderGraph G).Reachable ⟨a, ha1⟩ ⟨b', hb'1⟩ :=
      (hreach_z ha ha1).symm.trans (hreach_z hb'ord hb'1)
    have hn_ab : ¬ (properPrimeOrderGraph G).Adj ⟨a, ha1⟩ ⟨b, hb1⟩ :=
      not_adj_of_noncomm ha hb ha1 hb1 hcomm_ab
    have hn_ab' : ¬ (properPrimeOrderGraph G).Adj ⟨a, ha1⟩ ⟨b', hb'1⟩ :=
      not_adj_of_noncomm ha hb'ord ha1 hb'1 hcomm_ab'
    have hne_ab : (⟨a, ha1⟩ : {g : G // g ≠ 1}) ≠ ⟨b, hb1⟩ := fun heq ↦
      hcomm_ab (by have hab : a = b := congrArg Subtype.val heq; rw [hab])
    have hne_ab' : (⟨a, ha1⟩ : {g : G // g ≠ 1}) ≠ ⟨b', hb'1⟩ := fun heq ↦
      hcomm_ab' (by have hab' : a = b' := congrArg Subtype.val heq; rw [hab'])
    have hveq := xGraphComplSum_unique_reachable_nonneighbor
      (ψ.reachable_iff.mpr hreach_ab)
      (ψ.reachable_iff.mpr hreach_ab')
      (ψ.injective.ne hne_ab)
      (ψ.injective.ne hne_ab')
      (fun hadj ↦ hn_ab (ψ.map_rel_iff.mp hadj))
      (fun hadj ↦ hn_ab' (ψ.map_rel_iff.mp hadj))
    exact hbb' (congrArg Subtype.val (ψ.injective hveq))

/-- Theorem `\label{converse_realization}`: if `properPoeComplGraph G ≃g XGraph h r` for even
`h ≥ 2` and `r ≥ 1`, then `G` is a finite `2`-group of exponent `4` whose `2`-torsion set
`{x : G | x ^ 2 = 1}` is a subgroup of order `h` and index `r + 1`. -/
theorem converse_realization {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Finite G]
    (hreal : IsPoeComplRealization G (XGraph h r)) :
    IsPGroup 2 G ∧ Monoid.exponent G = 4 ∧
      ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
        Nat.card ↥H = h ∧ H.index = r + 1 := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨φ⟩ := hreal
  have hcard_nonid : Fintype.card {x : G // x ≠ 1} = (r + 1) * h - 1 := by
    rw [Fintype.card_congr φ.toEquiv, card_XVertex hh he]
  have hmul_ge : 4 ≤ (r + 1) * h := by nlinarith
  have hcardG : Fintype.card G = (r + 1) * h := by
    have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
    rw [card_nonidentity] at hcard_nonid
    omega
  have hevenG : Even (Fintype.card G) := hcardG ▸ he.mul_left (r + 1)
  have hregX := isRegularOfDegree_XGraph he hr
  have hregG : (properPoeComplGraph G).IsRegularOfDegree (r * h) := fun v ↦ by
    rw [← φ.degree_eq v, hregX (φ v)]
  have h2G : IsPGroup 2 G :=
    isPGroup_two_of_even_card_of_isRegularOfDegree_properPoeComplGraph hevenG hregG
  have hexp_le : Monoid.exponent G ≤ 4 :=
    (exists_isRegularOfDegree_properPoeComplGraph_iff_exponent_le_four h2G).mp ⟨r * h, hregG⟩
  have hpos_nonid : 0 < (r + 1) * h - 1 := by omega
  have hexp_ne_two : Monoid.exponent G ≠ 2 := by
    intro h2
    have hinv_all : involutionCount G = Fintype.card G - 1 := by
      have hcard_sq : Nat.card {x : G // x ^ 2 = 1} = Fintype.card G := by
        have e : {x : G // x ^ 2 = 1} ≃ G :=
          { toFun := Subtype.val
            invFun := fun g ↦ ⟨g, by rw [← h2]; exact Monoid.pow_exponent_eq_one g⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      have hsucc := card_sq_eq_one_eq_succ_involutionCount G
      omega
    obtain ⟨v⟩ : Nonempty {x : G // x ≠ 1} :=
      Fintype.card_pos_iff.mp (hcard_nonid ▸ hpos_nonid)
    have hord_le : orderOf v.1 ≤ 4 :=
      (Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite v.1).trans hexp_le
    have hdeg := degree_properPoeComplGraph_of_isPGroup_two h2G v
    simp only [hord_le, ite_true, hregG v, hinv_all] at hdeg
    have hrh : 1 ≤ r * h := by nlinarith
    omega
  have hexp : Monoid.exponent G = 4 := by
    have hexp_pos : 0 < Monoid.exponent G :=
      Monoid.ExponentExists.of_finite.exponent_pos
    have hdvd : Monoid.exponent G ∣ 4 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hdvd_card : Monoid.exponent G ∣ Nat.card G := Group.exponent_dvd_nat_card
      obtain ⟨k, _, hpk⟩ := h2G.nontrivial_iff_card.mp
        (Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcardG]; omega))
      rw [hpk] at hdvd_card
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card
      rw [hj] at hexp_le ⊢
      have hj_le : j ≤ 2 := by
        by_contra hgt
        have h8 : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      interval_cases j <;> simp
    have hne1 : Monoid.exponent G ≠ 1 := by
      intro h1
      have hsub : Subsingleton G := Monoid.exp_eq_one_iff.mp h1
      have hlt : 1 < Fintype.card G := by rw [hcardG]; omega
      exact hlt.ne' (Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subsingleton.elim x 1⟩)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show Monoid.exponent G ∣ 2 ^ 2 from hdvd) with
      ⟨j, hj, hpow⟩
    interval_cases j <;> simp_all
  have hinv_cnt : involutionCount G = h - 1 := by
    obtain ⟨v⟩ : Nonempty {x : G // x ≠ 1} :=
      Fintype.card_pos_iff.mp (hcard_nonid ▸ hpos_nonid)
    have hord_le : orderOf v.1 ≤ 4 :=
      (Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite v.1).trans hexp.le
    have hdeg := degree_properPoeComplGraph_of_isPGroup_two h2G v
    simp only [hord_le, ite_true, hregG v, hcardG] at hdeg
    have hinv_le : involutionCount G ≤ (r + 1) * h - 1 := by
      rw [involutionCount_def, ← hcard_nonid, ← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective
        (fun z : {z : G // orderOf z = 2} ↦ (⟨z.1, fun h1 ↦ by
          have hz := z.2
          rw [h1, orderOf_one] at hz
          omega⟩ : {x : G // x ≠ 1}))
        fun _ _ h1 ↦ Subtype.ext (Subtype.mk.inj h1)
    have hrh : (r + 1) * h = r * h + h := by ring
    omega
  have hcomm := involutions_commute_of_isPoeComplRealization_xGraph hh h2G hexp hinv_cnt φ
  have hclosed : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
    intro x y hx hy
    by_cases hx1 : x = 1
    · simpa [hx1] using hy
    · by_cases hy1 : y = 1
      · simpa [hy1] using hx
      · have hordx : orderOf x = 2 := orderOf_eq_prime hx hx1
        have hordy : orderOf y = 2 := orderOf_eq_prime hy hy1
        rw [Commute.mul_pow (hcomm x y hordx hordy), hx, hy, mul_one]
  let H := involutionSubgroup G hclosed
  have hH : (H : Set G) = {x : G | x ^ 2 = 1} := involutionSubgroup_def G hclosed
  have hH_card : Nat.card ↥H = h := by
    change Nat.card {x : G // x ^ 2 = 1} = h
    rw [card_sq_eq_one_eq_succ_involutionCount, hinv_cnt]
    omega
  have hH_index : H.index = r + 1 := by
    have hmul := H.card_mul_index
    rw [hH_card, Nat.card_eq_fintype_card, hcardG] at hmul
    have hmul' : h * H.index = h * (r + 1) := by rw [hmul, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) hmul'
  exact ⟨h2G, hexp, H, hH, hH_card, hH_index⟩

end ConverseRealization

/-! ### 4. Exact Characterization and Spectral Invariants (`exact_characterization`) -/

section ExactCharacterization

/-- Theorem `\label{exact_characterization}` (realization equivalence): for even `h ≥ 2` and
`r ≥ 1`, `properPoeComplGraph G ≃g XGraph h r` if and only if `Monoid.exponent G = 4` and
`{x : G | x ^ 2 = 1}` is a subgroup of `G` of order `h` and index `r + 1`. -/
theorem exact_characterization {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    (G : Type*) [Group G] [Finite G] :
    IsPoeComplRealization G (XGraph h r) ↔
      Monoid.exponent G = 4 ∧
        ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
          Nat.card ↥H = h ∧ H.index = r + 1 := by
  constructor
  · intro hreal
    obtain ⟨_, hexp, H, hH, hcard, hidx⟩ := converse_realization hh he hr hreal
    exact ⟨hexp, H, hH, hcard, hidx⟩
  · rintro ⟨hexp, H, hH, hcard, hidx⟩
    exact forward_realization_of_card_index hexp H hH hcard hidx

private lemma mem_spectrumMultiset_le_adjSpectralRadius {U : Type*} [Fintype U] [DecidableEq U]
    [Nonempty U] (K : SimpleGraph U) [DecidableRel K.Adj] {μ : ℝ}
    (hμ : μ ∈ K.spectrumMultiset) : μ ≤ K.adjSpectralRadius := by
  rw [spectrumMultiset_eq_map_adjEigenvalues] at hμ
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hμ
  rw [adjSpectralRadius_eq_adjEigenvalues_zero]
  exact K.adjEigenvalues_antitone (Fin.zero_le i)

private lemma adjSpectralRadius_mem_spectrumMultiset {U : Type*} [Fintype U] [DecidableEq U]
    [Nonempty U] (K : SimpleGraph U) [DecidableRel K.Adj] :
    K.adjSpectralRadius ∈ K.spectrumMultiset := by
  rw [adjSpectralRadius_eq_adjEigenvalues_zero, spectrumMultiset_eq_map_adjEigenvalues]
  exact Multiset.mem_map.mpr
    ⟨⟨0, Fintype.card_pos⟩, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩

/-- Cospectral finite simple graphs have equal adjacency spectral radii. -/
theorem areCospectral_adjSpectralRadius_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) :
    G.adjSpectralRadius = H.adjSpectralRadius := by
  have hcard : Fintype.card V = Fintype.card W := hcos.card_eq
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
    have hspec : G.spectrumMultiset = H.spectrumMultiset :=
      (areCospectral_iff_spectrumMultiset_eq G H).mp hcos
    have hmemG : G.adjSpectralRadius ∈ H.spectrumMultiset :=
      hspec ▸ adjSpectralRadius_mem_spectrumMultiset G
    have hmemH : H.adjSpectralRadius ∈ G.spectrumMultiset :=
      hspec.symm ▸ adjSpectralRadius_mem_spectrumMultiset H
    exact le_antisymm
      (mem_spectrumMultiset_le_adjSpectralRadius H hmemG)
      (mem_spectrumMultiset_le_adjSpectralRadius G hmemH)

/-- The adjacency spectral radius of `properPoeComplGraph G` equals `r * h` when `G` realizes
`XGraph h r`. -/
theorem adjSpectralRadius_properPoeComplGraph_eq {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Fintype G]
    (hreal : IsPoeComplRealization G (XGraph h r)) :
    (properPoeComplGraph G).adjSpectralRadius = ((r * h : ℕ) : ℝ) := by
  obtain ⟨φ⟩ := hreal
  have hmul_ge : 4 ≤ (r + 1) * h := by nlinarith
  have hpos : 0 < (r + 1) * h - 1 := by omega
  let _ : Nonempty {x : G // x ≠ 1} :=
    Fintype.card_pos_iff.mp (by rw [Fintype.card_congr φ.toEquiv, card_XVertex hh he]; exact hpos)
  have hregX := isRegularOfDegree_XGraph he hr
  have hregG : (properPoeComplGraph G).IsRegularOfDegree (r * h) := fun v ↦ by
    rw [← φ.degree_eq v, hregX (φ v)]
  exact adjSpectralRadius_eq_of_isRegularOfDegree hregG

/-- Theorem `\label{exact_characterization}` (spectral determination of group invariants): from
`n = Fintype.card {x : G // x ≠ 1}` and `ρ = (properPoeComplGraph G).adjSpectralRadius`, the
spectrum determines `|G|`, `|H(G)|`, `r₂(G)`, and `[G : H(G)]` over both `ℝ` and `ℕ`. -/
theorem exact_characterization_spectral_invariants {h r : ℕ} (hh : 2 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {G : Type*} [Group G] [Fintype G]
    (hreal : IsPoeComplRealization G (XGraph h r)) :
    ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
      let n := Fintype.card {x : G // x ≠ 1}
      let ρ := (properPoeComplGraph G).adjSpectralRadius
      Fintype.card G = n + 1 ∧
        (Nat.card ↥H : ℝ) = (n : ℝ) - ρ + 1 ∧
        (involutionCount G : ℝ) = (n : ℝ) - ρ ∧
        (H.index : ℝ) = 1 + ρ / ((n : ℝ) - ρ + 1) ∧
        Nat.card ↥H = n - Nat.floor ρ + 1 ∧
        involutionCount G = n - Nat.floor ρ ∧
        H.index = 1 + Nat.floor ρ / (n - Nat.floor ρ + 1) := by
  obtain ⟨_, _, H, hH, hcardH, hidxH⟩ := converse_realization hh he hr hreal
  have ⟨φ⟩ := hreal
  have hcard_nonid : Fintype.card {x : G // x ≠ 1} = (r + 1) * h - 1 := by
    rw [Fintype.card_congr φ.toEquiv, card_XVertex hh he]
  have hmul_ge : 4 ≤ (r + 1) * h := by nlinarith
  have hcardG : Fintype.card G = (r + 1) * h := by
    have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
    rw [card_nonidentity] at hcard_nonid
    omega
  have hinv_cnt : involutionCount G = h - 1 := by
    have hsq := card_sq_eq_one_eq_succ_involutionCount G
    have hsub : Nat.card ↥H = Nat.card {x : G // x ^ 2 = 1} := Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, (mem_iff_sq_eq_one_of_coe_eq hH).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (mem_iff_sq_eq_one_of_coe_eq hH).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    omega
  have hρ : (properPoeComplGraph G).adjSpectralRadius = ((r * h : ℕ) : ℝ) :=
    adjSpectralRadius_properPoeComplGraph_eq hh he hr hreal
  have hh_ne : (h : ℝ) ≠ 0 := by positivity
  refine ⟨H, hH, ?_⟩
  dsimp only
  rw [hcard_nonid, hcardG, hρ, Nat.floor_natCast]
  have hr1 : 1 ≤ (r + 1) * h := by nlinarith
  have hsub : (r + 1) * h - 1 - r * h = h - 1 := by
    have : (r + 1) * h = r * h + h := by ring
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcardH, Nat.cast_sub hr1]
    push_cast
    ring
  · rw [hinv_cnt, Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub hr1]
    push_cast
    ring
  · rw [hidxH, Nat.cast_sub hr1, Nat.cast_one]
    have hden : ((((r + 1) * h : ℕ) : ℝ) - 1 - ((r * h : ℕ) : ℝ) + 1) = (h : ℝ) := by
      push_cast; ring
    rw [hden, Nat.cast_mul, mul_div_cancel_right₀ _ hh_ne]
    push_cast
    ring
  · rw [hsub, hcardH]
    omega
  · rw [hsub, hinv_cnt]
  · rw [hsub, show h - 1 + 1 = h by omega, Nat.mul_div_left r (by omega), hidxH]
    omega

/-- Cospectral invariance of the spectral determination formulas: any graph `Γ` cospectral to
`properPoeComplGraph G` determines the same group invariants of `G`. -/
theorem exact_characterization_of_areCospectral {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hreal : IsPoeComplRealization G (XGraph h r))
    {W : Type*} [Fintype W] [DecidableEq W] (Γ : SimpleGraph W) [DecidableRel Γ.Adj]
    (hcos : (properPoeComplGraph G).AreCospectral Γ) :
    ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ 2 = 1} ∧
      let n := Fintype.card W
      let ρ := Γ.adjSpectralRadius
      Fintype.card G = n + 1 ∧
        (Nat.card ↥H : ℝ) = (n : ℝ) - ρ + 1 ∧
        (involutionCount G : ℝ) = (n : ℝ) - ρ ∧
        (H.index : ℝ) = 1 + ρ / ((n : ℝ) - ρ + 1) ∧
        Nat.card ↥H = n - Nat.floor ρ + 1 ∧
        involutionCount G = n - Nat.floor ρ ∧
        H.index = 1 + Nat.floor ρ / (n - Nat.floor ρ + 1) := by
  obtain ⟨H, hH, hspec⟩ := exact_characterization_spectral_invariants hh he hr hreal
  have hcard : Fintype.card W = Fintype.card {x : G // x ≠ 1} := hcos.card_eq.symm
  have hρ : Γ.adjSpectralRadius = (properPoeComplGraph G).adjSpectralRadius :=
    (areCospectral_adjSpectralRadius_eq hcos).symm
  refine ⟨H, hH, ?_⟩
  simpa only [hcard, hρ] using hspec

end ExactCharacterization

/-! ### 5. Parameter Restriction (`parameter_restriction`) -/

section ParameterRestriction

/-- Corollary `\label{parameter_restriction}`: if `G` realizes `XGraph h r` (`2 ≤ h`, `Even h`,
`1 ≤ r`), then `h = 2 ^ m` and `r = 2 ^ d - 1` for some `1 ≤ m` and `1 ≤ d`. -/
theorem parameter_restriction {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {G : Type*} [Group G] [Finite G]
    (hreal : IsPoeComplRealization G (XGraph h r)) :
    ∃ m d : ℕ, 1 ≤ m ∧ 1 ≤ d ∧ h = 2 ^ m ∧ r = 2 ^ d - 1 := by
  obtain ⟨_, hexp, H, hH, hcardH, hidxH⟩ := converse_realization hh he hr hreal
  have : H.Normal := normal_of_coe_eq_sq_eq_one hH
  obtain ⟨m, hm_card, _⟩ :=
    isElemAbelian_two_subgroup_nonempty_mulEquiv_fin_zmod_two H
      fun x hx ↦ (mem_iff_sq_eq_one_of_coe_eq hH).mp hx
  obtain ⟨d, hd_card, _⟩ :=
    isElemAbelian_two_top_nonempty_mulEquiv_fin_zmod_two
      (quotient_sq_eq_one_of_exponent_eq_four hexp hH)
  have hh_pow : h = 2 ^ m := by omega
  have hr_pow : r = 2 ^ d - 1 := by
    rw [← H.index_eq_card] at hd_card
    omega
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    omega
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    subst hd_zero
    omega
  exact ⟨m, d, hm1, hd1, hh_pow, hr_pow⟩

/-- Realizability corollary: every realizable graph `XGraph h r` (`2 ≤ h`, `Even h`, `1 ≤ r`)
has the form `XGraph (2 ^ m) (2 ^ d - 1)` for `1 ≤ m, d`. -/
theorem isPoeComplRealizable_xGraph_parameter_restriction {h r : ℕ} (hh : 2 ≤ h) (he : Even h)
    (hr : 1 ≤ r) (hreal : IsPoeComplRealizable (XGraph h r)) :
    ∃ m d : ℕ, 1 ≤ m ∧ 1 ≤ d ∧ h = 2 ^ m ∧ r = 2 ^ d - 1 ∧
      HEq (XGraph h r) (XGraph (2 ^ m) (2 ^ d - 1)) ∧
      IsPoeComplRealizable (XGraph (2 ^ m) (2 ^ d - 1)) := by
  obtain ⟨G, _, _, hG⟩ := hreal
  obtain ⟨m, d, hm1, hd1, hm, hd⟩ := parameter_restriction hh he hr hG
  refine ⟨m, d, hm1, hd1, hm, hd, ?_, ?_⟩
  · subst hm hd
    exact HEq.rfl
  · subst hm hd
    exact ⟨G, inferInstance, inferInstance, hG⟩

end ParameterRestriction

end Papers.arxiv_2609_25957
