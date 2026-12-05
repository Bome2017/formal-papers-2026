module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2609_19882.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.GroupTheory.LocallyFinite

import PaperLib.GroupTheory.Solvable.DerivedLength
import Mathlib.GroupTheory.Schreier
import Mathlib.RingTheory.Coprime.Basic
import Papers.arxiv_2609_19882.FactorExtensions
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# Group Rings of Generalized $t$-Fine and Generalized Fine Rings

Complete formalization of Subsection 2.4 (*Group Rings*) of Mai Hoang Bien, Peter Vassilev Danchev,
and Mojtaba Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings* (`arXiv:2609.19882`),
proved under standard Lean axioms on the canonical group-ring carrier `MonoidAlgebra R G` equipped
with the augmentation homomorphism `TauCeti.MonoidAlgebra.augmentation R G`.

## Main declarations

* Connell's augmentation-ideal propositions:
  `exists_prime_mem_jacobson_and_isPGroup_of_ker_augmentation_le_jacobson` (Connell, *On the group
  ring*, Proposition 15(i): if $R$ and $G$ are nontrivial and $\Delta(RG) \subseteq \mathrm{J}(RG)$,
  then $G$ is a $p$-group for some prime $p \in \mathrm{J}(R)$) and
  `isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup` (Connell, Proposition 16(ii): if
  $G$ is a locally finite $p$-group for a prime $p \in \mathrm{Nil}(R)$, then
  $\Delta(RG) \subseteq \mathrm{Nil}(RG)$).
* Necessary and sufficient group-ring conditions:
  `isGeneralizedTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra`,
  `isGeneralizedFineRing_and_exists_prime_isPGroup_of_monoidAlgebra`,
  `isGeneralizedTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup`, and
  `isGeneralizedFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup`.
* Locally solvable groups and NR group-ring characterization: `IsLocallySolvableGroup`,
  `isLocallySolvableGroup_def`, `isLocallySolvableGroup_iff`,
  `IsLocallySolvableGroup.of_isSolvable`, `IsLocallySolvableGroup.of_commGroup`,
  `IsLocallySolvableGroup.subgroup`,
  `isLocallyFinite_of_isLocallySolvableGroup_of_isMulTorsion` (Robinson, *A Course in the Theory of
  Groups*, Theorem 5.4.11),
  `isGeneralizedTFineRing_monoidAlgebra_iff_of_isNRRing_of_isLocallySolvableGroup`, and the
  non-abelian non-semisimple benchmark witness
  `isGeneralizedTFineRing_monoidAlgebra_zmod_four_dihedral_four`.

## Source correspondence

In `Generalized_t-Fine_Rings__final.tex`: Subsection 2.4
(*Group Rings*, lines 781–834), covering the augmentation ideal $\Delta(RG)$ (lines 782–785),
Theorem 2.22 (`\label{group ring1}`, lines 791–827), locally solvable torsion groups (line 829), and
Corollary 2.23 (`\label{group ring nilpotent}`, lines 831–834).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19882

/-! ### Subgroup unit reflection and Connell's augmentation-ideal propositions -/

section ConnellAugmentation

private noncomputable def restrictSubgroup {R G : Type*} [Semiring R] [Group G] (H : Subgroup G)
    (z : MonoidAlgebra R G) : MonoidAlgebra R H :=
  MonoidAlgebra.ofCoeff (Finsupp.comapDomain H.subtype z.coeff H.subtype_injective.injOn)

private lemma coeff_restrictSubgroup {R G : Type*} [Semiring R] [Group G] (H : Subgroup G)
    (z : MonoidAlgebra R G) (h : H) : (restrictSubgroup H z).coeff h = z.coeff (h : G) := by
  simp [restrictSubgroup]

private lemma restrictSubgroup_one {R G : Type*} [Semiring R] [Group G] (H : Subgroup G) :
    restrictSubgroup H (1 : MonoidAlgebra R G) = 1 := by
  ext h
  by_cases hh : h = 1 <;> simp [coeff_restrictSubgroup, MonoidAlgebra.one_def, hh]

private lemma restrictSubgroup_add {R G : Type*} [Semiring R] [Group G] (H : Subgroup G)
    (x y : MonoidAlgebra R G) :
    restrictSubgroup H (x + y) = restrictSubgroup H x + restrictSubgroup H y := by
  ext h
  simp [coeff_restrictSubgroup]

private lemma restrictSubgroup_mapDomain_mul {R G : Type*} [Semiring R] [Group G] (H : Subgroup G)
    (x : MonoidAlgebra R H) (w : MonoidAlgebra R G) :
    restrictSubgroup H (MonoidAlgebra.mapDomainRingHom R H.subtype x * w) =
      x * restrictSubgroup H w := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    ext h
    simp [coeff_restrictSubgroup]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, add_mul, restrictSubgroup_add, ih₁, ih₂, add_mul]
  | single h₀ r =>
    ext h
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      coeff_restrictSubgroup, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_single_mul_apply, coeff_restrictSubgroup, Subgroup.coe_mul,
      Subgroup.coe_inv]
    rfl

private lemma restrictSubgroup_mul_mapDomain {R G : Type*} [Semiring R] [Group G] (H : Subgroup G)
    (w : MonoidAlgebra R G) (x : MonoidAlgebra R H) :
    restrictSubgroup H (w * MonoidAlgebra.mapDomainRingHom R H.subtype x) =
      restrictSubgroup H w * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    ext h
    simp [coeff_restrictSubgroup]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, mul_add, restrictSubgroup_add, ih₁, ih₂, mul_add]
  | single h₀ r =>
    ext h
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      coeff_restrictSubgroup, MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_mul_single_apply, coeff_restrictSubgroup, Subgroup.coe_mul,
      Subgroup.coe_inv]
    rfl

private lemma isLocalHom_mapDomainRingHom_subgroup {R G : Type*} [Semiring R] [Group G]
    (H : Subgroup G) : IsLocalHom (MonoidAlgebra.mapDomainRingHom R H.subtype) where
  map_nonunit x hx := by
    obtain ⟨u, hu⟩ := hx
    have hmul : MonoidAlgebra.mapDomainRingHom R H.subtype x * ((u⁻¹ : _) : _) = 1 :=
      hu ▸ u.val_inv
    have hinv : ((u⁻¹ : _) : _) * MonoidAlgebra.mapDomainRingHom R H.subtype x = 1 :=
      hu ▸ u.inv_val
    refine isUnit_iff_exists.mpr ⟨restrictSubgroup H ((u⁻¹ : _) : _), ?_, ?_⟩
    · rw [← restrictSubgroup_mapDomain_mul, hmul, restrictSubgroup_one]
    · rw [← restrictSubgroup_mul_mapDomain, hinv, restrictSubgroup_one]

private lemma ker_augmentation_le_jacobson_of_subgroup {R G : Type*} [Ring R] [Group G]
    (hΔ : RingHom.ker (MonoidAlgebra.augmentation R G) ≤
      Ring.jacobson (MonoidAlgebra R G))
    (H : Subgroup G) :
    RingHom.ker (MonoidAlgebra.augmentation R H) ≤ Ring.jacobson (MonoidAlgebra R H) := by
  let ι := MonoidAlgebra.mapDomainRingHom R H.subtype
  have : IsLocalHom ι := isLocalHom_mapDomainRingHom_subgroup H
  intro x hx
  have hιx : ι x ∈ RingHom.ker (MonoidAlgebra.augmentation R G) := by
    rw [RingHom.mem_ker, ← RingHom.comp_apply,
      MonoidAlgebra.augmentation_comp_mapDomainRingHom]
    exact hx
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
  refine (isUnit_map_iff ι (1 + y * x)).mp ?_
  simpa [map_add, map_mul] using
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hΔ hιx) (ι y)

private lemma not_ker_augmentation_multiplicative_int_le_jacobson {R : Type*} [Ring R]
    [Nontrivial R] :
    ¬ (RingHom.ker (MonoidAlgebra.augmentation R (Multiplicative ℤ)) ≤
      Ring.jacobson (MonoidAlgebra R (Multiplicative ℤ))) := by
  classical
  intro hΔ
  let A := MonoidAlgebra R (Multiplicative ℤ)
  let t : A := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1
  have ht_ker : t - 1 ∈ RingHom.ker (MonoidAlgebra.augmentation R (Multiplicative ℤ)) := by
    rw [RingHom.mem_ker, map_sub, map_one, MonoidAlgebra.augmentation_single, sub_self]
  obtain ⟨u, hu_eq⟩ :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hΔ ht_ker) t
  let v : A := ((u⁻¹ : Aˣ) : A)
  have huv : (1 + t * (t - 1)) * v = 1 := hu_eq ▸ u.val_inv
  have hv_ne : v ≠ 0 := fun hv0 ↦ one_ne_zero (α := A) (by simpa [hv0] using huv.symm)
  have hsupp : v.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt MonoidAlgebra.coeff_eq_zero.mp hv_ne)
  let S : Finset ℤ := v.coeff.support.image Multiplicative.toAdd
  have hS : S.Nonempty := hsupp.image _
  let a : ℤ := S.min' hS
  let b : ℤ := S.max' hS
  have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hS)
  have hmem_iff : ∀ k : ℤ, k ∈ S ↔ v.coeff (Multiplicative.ofAdd k) ≠ 0 := fun k ↦ by
    simp only [S, Finset.mem_image, Finsupp.mem_support_iff]
    exact ⟨fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm, fun hk ↦ ⟨Multiplicative.ofAdd k, hk, rfl⟩⟩
  have ha_ne : v.coeff (Multiplicative.ofAdd a) ≠ 0 := (hmem_iff a).mp (Finset.min'_mem S hS)
  have hb_ne : v.coeff (Multiplicative.ofAdd b) ≠ 0 := (hmem_iff b).mp (Finset.max'_mem S hS)
  have hzero_lt : ∀ k : ℤ, k < a → v.coeff (Multiplicative.ofAdd k) = 0 := fun k hk ↦ by
    by_contra hkne
    exact not_le_of_gt hk (Finset.min'_le S k ((hmem_iff k).mpr hkne))
  have hzero_gt : ∀ k : ℤ, b < k → v.coeff (Multiplicative.ofAdd k) = 0 := fun k hk ↦ by
    by_contra hkne
    exact not_le_of_gt hk (Finset.le_max' S k ((hmem_iff k).mpr hkne))
  have hcoeff : ∀ k : ℤ, ((1 + t * (t - 1)) * v).coeff (Multiplicative.ofAdd k) =
      v.coeff (Multiplicative.ofAdd k) - v.coeff (Multiplicative.ofAdd (k - 1)) +
        v.coeff (Multiplicative.ofAdd (k - 2)) := fun k ↦ by
    have htt : t * t = MonoidAlgebra.single (Multiplicative.ofAdd (2 : ℤ)) (1 : R) := by
      change MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : R) *
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : R) = _
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
      norm_num
    have ht_exp : 1 + t * (t - 1) =
        1 - MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : R) +
          MonoidAlgebra.single (Multiplicative.ofAdd (2 : ℤ)) (1 : R) := by
      rw [mul_sub, mul_one, htt]
      change 1 + (MonoidAlgebra.single (Multiplicative.ofAdd (2 : ℤ)) (1 : R) -
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : R)) = _
      abel
    rw [ht_exp, add_mul, sub_mul, one_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub,
      Finsupp.add_apply, Finsupp.sub_apply, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_single_mul_apply, one_mul, one_mul]
    have h1 : (Multiplicative.ofAdd (1 : ℤ))⁻¹ * Multiplicative.ofAdd k =
        Multiplicative.ofAdd (k - 1) := by
      rw [← ofAdd_neg, ← ofAdd_add]
      congr 1
      omega
    have h2 : (Multiplicative.ofAdd (2 : ℤ))⁻¹ * Multiplicative.ofAdd k =
        Multiplicative.ofAdd (k - 2) := by
      rw [← ofAdd_neg, ← ofAdd_add]
      congr 1
      omega
    rw [h1, h2]
  have ha0 : a = 0 := by
    have h1a := congrArg (fun z : A ↦ z.coeff (Multiplicative.ofAdd a)) huv
    rw [hcoeff a, hzero_lt (a - 1) (by omega), hzero_lt (a - 2) (by omega), sub_zero, add_zero,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1a
    by_contra ha0
    have hne : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd a := fun h ↦
      ha0 (Multiplicative.toAdd.injective h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at h1a
    exact ha_ne h1a
  have hb2 : b + 2 = 0 := by
    have h1b := congrArg (fun z : A ↦ z.coeff (Multiplicative.ofAdd (b + 2))) huv
    have hsub1 : b + 2 - 1 = b + 1 := by omega
    have hsub2 : b + 2 - 2 = b := by omega
    rw [hcoeff (b + 2), hsub1, hsub2, hzero_gt (b + 2) (by omega), hzero_gt (b + 1) (by omega),
      sub_self, zero_add, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply] at h1b
    by_contra hb2
    have hne : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd (b + 2) := fun h ↦
      hb2 (Multiplicative.toAdd.injective h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at h1b
    exact hb_ne h1b
  omega

private lemma isOfFinOrder_of_ker_augmentation_le_jacobson {R G : Type*} [Ring R] [Nontrivial R]
    [Group G]
    (hΔ : RingHom.ker (MonoidAlgebra.augmentation R G) ≤
      Ring.jacobson (MonoidAlgebra R G))
    (g : G) : IsOfFinOrder g := by
  by_contra hinf
  let φ : Multiplicative ℤ →* Subgroup.zpowers g :=
    { toFun := fun n ↦ ⟨g ^ n.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨n.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp [zpow_add]) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨_, k, rfl⟩ ↦ ⟨Multiplicative.ofAdd k, rfl⟩⟩
    have hzpow : g ^ (x.toAdd - y.toAdd) = 1 := by
      rw [zpow_sub, mul_inv_eq_one]
      exact congrArg Subtype.val hxy
    let n : ℕ := (x.toAdd - y.toAdd).natAbs
    have hgn : g ^ n = 1 := by
      rcases Int.natAbs_eq (x.toAdd - y.toAdd) with hn | hn
      · exact zpow_natCast g n ▸ (hn ▸ hzpow)
      · have hinv : (g ^ n)⁻¹ = 1 := by
          rw [← zpow_natCast, ← zpow_neg, ← hn]
          exact hzpow
        exact inv_eq_one.mp hinv
    have hn0 : n = 0 := by
      by_contra hn0
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn0, hgn⟩)
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn0))
  let e : Multiplicative ℤ ≃* Subgroup.zpowers g := MulEquiv.ofBijective φ hbij
  let E := MonoidAlgebra.mapDomainRingEquiv R e
  have hΔ_sub := ker_augmentation_le_jacobson_of_subgroup hΔ (Subgroup.zpowers g)
  refine not_ker_augmentation_multiplicative_int_le_jacobson (R := R) fun z hz ↦ ?_
  have hEz : E z ∈ RingHom.ker (MonoidAlgebra.augmentation R (Subgroup.zpowers g)) := by
    rw [RingHom.mem_ker, MonoidAlgebra.augmentation_mapDomainRingEquiv]
    exact hz
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
  have hu : IsUnit (E (1 + y * z)) := by
    simpa [map_add, map_mul] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hΔ_sub hEz) (E y)
  simpa using hu.map E.symm.toRingHom

private lemma mem_jacobson_prime_of_orderOf_eq {R G : Type*} [Ring R] [Group G]
    (hΔ : RingHom.ker (MonoidAlgebra.augmentation R G) ≤
      Ring.jacobson (MonoidAlgebra R G))
    {p : ℕ} (hp : p.Prime) {h : G} (hord : orderOf h = p) : (p : R) ∈ Ring.jacobson R := by
  classical
  by_contra hpJ
  have hex := (Ideal.eq_jacobson_iff_notMem (I := Ring.jacobson R)).mp
    (by rw [← Ideal.jacobson_bot, Ideal.jacobson_idem]) (p : R) hpJ
  obtain ⟨L, ⟨_, hL_max⟩, hpL⟩ := hex
  have htop : L ⊔ Ideal.span {(p : R)} = ⊤ := hL_max.1.2 _
    (lt_of_le_of_ne le_sup_left fun hle ↦
      hpL (hle ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)))
  obtain ⟨ℓ, hℓL, q, hq, hℓq⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
  change ℓ + c * (p : R) = 1 at hℓq
  have hℓ_eq : 1 - c * (p : R) = ℓ := (eq_sub_of_add_eq hℓq).symm
  let H : Subgroup G := Subgroup.zpowers h
  have hcardH : Nat.card H = p := by rw [Nat.card_zpowers, hord]
  have : Finite H := Nat.finite_of_card_ne_zero (hcardH ▸ hp.ne_zero)
  let _ : Fintype H := Fintype.ofFinite H
  have hfcardH : Fintype.card H = p := by rw [← Nat.card_eq_fintype_card, hcardH]
  let h₀ : H := ⟨h, Subgroup.mem_zpowers h⟩
  have hh₀_ne : h₀ ≠ 1 := fun hh1 ↦
    hp.ne_one (hord ▸ orderOf_eq_one_iff.mpr (congrArg Subtype.val hh1))
  let N : MonoidAlgebra R H := ∑ x : H, MonoidAlgebra.single x (1 : R)
  have hN_ker : (p : MonoidAlgebra R H) - N ∈
      RingHom.ker (MonoidAlgebra.augmentation R H) := by
    rw [RingHom.mem_ker, map_sub, MonoidAlgebra.natCast_def,
      MonoidAlgebra.augmentation_single]
    dsimp only [N]
    rw [map_sum]
    simp [hfcardH]
  have hΔH := ker_augmentation_le_jacobson_of_subgroup hΔ H
  obtain ⟨u, hu_eq⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hΔH hN_ker)
    (-MonoidAlgebra.single (1 : H) c)
  have hu_form : (u : MonoidAlgebra R H) =
      MonoidAlgebra.single (1 : H) ℓ + ∑ x : H, MonoidAlgebra.single x c := by
    rw [hu_eq, neg_mul, MonoidAlgebra.natCast_def, mul_sub, MonoidAlgebra.single_mul_single,
      mul_one]
    dsimp only [N]
    rw [Finset.mul_sum]
    have hsum : ∑ x : H, MonoidAlgebra.single (1 : H) c * MonoidAlgebra.single x (1 : R) =
        ∑ x : H, MonoidAlgebra.single x c := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rw [hsum, neg_sub, ← hℓ_eq, MonoidAlgebra.single_sub, ← MonoidAlgebra.one_def]
    abel
  let v : MonoidAlgebra R H := ((u⁻¹ : (MonoidAlgebra R H)ˣ) : MonoidAlgebra R H)
  have hvu : v * (MonoidAlgebra.single (1 : H) ℓ + ∑ x : H, MonoidAlgebra.single x c) = 1 :=
    hu_form ▸ u.inv_val
  let s : R := ∑ g : H, v.coeff g
  have hvu_coeff : ∀ y : H, (1 : MonoidAlgebra R H).coeff y = v.coeff y * ℓ + s * c := fun y ↦ by
    let evalY : MonoidAlgebra R H →+ R :=
      { toFun := fun z ↦ z.coeff y, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change evalY 1 = v.coeff y * ℓ + s * c
    rw [← hvu, mul_add, map_add evalY, Finset.mul_sum, map_sum evalY]
    change (v * MonoidAlgebra.single (1 : H) ℓ).coeff y +
        ∑ x : H, (v * MonoidAlgebra.single x c).coeff y = v.coeff y * ℓ + s * c
    rw [MonoidAlgebra.coeff_mul_single_one]
    congr 1
    simp only [MonoidAlgebra.coeff_mul_single_apply, ← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulLeft y)) _ _ fun x ↦ rfl
  have hy1 : (1 : R) = v.coeff 1 * ℓ + s * c := by
    have h1 := hvu_coeff 1
    rwa [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  have hyh : (0 : R) = v.coeff h₀ * ℓ + s * c := by
    have hh := hvu_coeff h₀
    rwa [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hh₀_ne] at hh
  have h1_eq : (1 : R) = (v.coeff 1 - v.coeff h₀) * ℓ := by
    calc (1 : R) = (v.coeff 1 * ℓ + s * c) - (v.coeff h₀ * ℓ + s * c) := by
          rw [← hy1, ← hyh, sub_zero]
      _ = (v.coeff 1 - v.coeff h₀) * ℓ := by rw [add_sub_add_right_eq_sub, sub_mul]
  exact hL_max.ne_top ((Ideal.eq_top_iff_one L).mpr (h1_eq ▸ L.mul_mem_left _ hℓL))

private lemma orderOf_pow_div_prime {G : Type*} [Group G] {g : G} {p : ℕ} (hp : p.Prime)
    (hpos : 0 < orderOf g) (hdvd : p ∣ orderOf g) : orderOf (g ^ (orderOf g / p)) = p := by
  let m : ℕ := orderOf g / p
  have hm_eq : m * p = orderOf g := Nat.div_mul_cancel hdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_right (hm_eq.symm ▸ hpos)
  have hpow : (g ^ m) ^ p = 1 := by rw [← pow_mul, hm_eq, pow_orderOf_eq_one]
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp'
  · exfalso
    have hgm : g ^ m = 1 := orderOf_eq_one_iff.mp h1
    have hle : orderOf g ≤ m := orderOf_le_of_pow_eq_one hm_pos hgm
    have hgt : m < m * p := lt_mul_of_one_lt_right hm_pos hp.one_lt
    omega
  · exact hp'

private lemma exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → ∃ k s : ℕ, 0 < s ∧ s.Coprime p ∧ m = p ^ k * s := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hdvd : p ∣ m
    · obtain ⟨m', rfl⟩ := hdvd
      have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left hm
      obtain ⟨k, s, hs_pos, hcop, rfl⟩ := ih m' (lt_mul_of_one_lt_left hm'_pos hp.one_lt) hm'_pos
      exact ⟨k + 1, s, hs_pos, hcop, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, m, hm, (hp.coprime_iff_not_dvd.mpr hdvd).symm, by simp⟩

/-- **Connell's augmentation-radical criterion**: over any nontrivial associative unital ring $R$
and nontrivial group $G$, if the augmentation ideal $\Delta(RG)$ is contained in the Jacobson
radical $\mathrm{J}(RG)$, then $G$ is a $p$-group for some prime $p$ with
$(p : R) \in \mathrm{J}(R)$. -/
theorem exists_prime_mem_jacobson_and_isPGroup_of_ker_augmentation_le_jacobson {R G : Type*}
    [Ring R] [Nontrivial R] [Group G] [Nontrivial G]
    (hΔ : RingHom.ker (MonoidAlgebra.augmentation R G) ≤
      Ring.jacobson (MonoidAlgebra R G)) :
    ∃ p : ℕ, p.Prime ∧ (p : R) ∈ Ring.jacobson R ∧ IsPGroup p G := by
  obtain ⟨g₀, hg₀_ne⟩ := exists_ne (1 : G)
  have hg₀_fin : IsOfFinOrder g₀ := isOfFinOrder_of_ker_augmentation_le_jacobson hΔ g₀
  have hg₀_pos : 0 < orderOf g₀ := hg₀_fin.orderOf_pos
  have hg₀_gt1 : 1 < orderOf g₀ := by
    have hne1 : orderOf g₀ ≠ 1 := mt orderOf_eq_one_iff.mp hg₀_ne
    omega
  let p : ℕ := (orderOf g₀).minFac
  have hp : p.Prime := Nat.minFac_prime hg₀_gt1.ne'
  have hp_dvd : p ∣ orderOf g₀ := Nat.minFac_dvd (orderOf g₀)
  have hpJ : (p : R) ∈ Ring.jacobson R :=
    mem_jacobson_prime_of_orderOf_eq hΔ hp (orderOf_pow_div_prime hp hg₀_pos hp_dvd)
  refine ⟨p, hp, hpJ, isPGroup_iff_pow_pow_eq_one.mpr fun g ↦ ?_⟩
  have hg_pos : 0 < orderOf g := (isOfFinOrder_of_ker_augmentation_le_jacobson hΔ g).orderOf_pos
  obtain ⟨k, s, hs_pos, hcop, hord_eq⟩ := exists_prime_pow_mul_coprime hp (orderOf g) hg_pos
  have hs1 : s = 1 := by
    by_contra hs_ne1
    let q : ℕ := s.minFac
    have hq : q.Prime := Nat.minFac_prime hs_ne1
    have hq_dvd_s : q ∣ s := Nat.minFac_dvd s
    have hq_dvd_ord : q ∣ orderOf g := hq_dvd_s.trans ⟨p ^ k, by rw [hord_eq, mul_comm]⟩
    have hqJ : (q : R) ∈ Ring.jacobson R :=
      mem_jacobson_prime_of_orderOf_eq hΔ hq (orderOf_pow_div_prime hq hg_pos hq_dvd_ord)
    have hqp_cop : q.Coprime p := hcop.coprime_dvd_left hq_dvd_s
    have hbez : (q : ℤ) * Nat.gcdA q p + (p : ℤ) * Nat.gcdB q p = 1 := by
      simpa [hqp_cop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab q p).symm
    have hcast := congrArg (Int.castRingHom R) hbez
    simp only [map_add, map_mul, map_one, map_natCast, eq_intCast] at hcast
    rw [(q.cast_commute (Nat.gcdA q p : R)).eq, (p.cast_commute (Nat.gcdB q p : R)).eq] at hcast
    have h1J : (1 : R) ∈ Ring.jacobson R := hcast ▸ (Ring.jacobson R).add_mem
      ((Ring.jacobson R).mul_mem_left _ hqJ) ((Ring.jacobson R).mul_mem_left _ hpJ)
    exact (Ring.jacobson_lt_top R).ne ((Ideal.eq_top_iff_one (Ring.jacobson R)).mpr h1J)
  refine ⟨k, ?_⟩
  have hord_pk : orderOf g = p ^ k := by rw [hord_eq, hs1, mul_one]
  rw [← hord_pk, pow_orderOf_eq_one]

private lemma pow_prime_single_sub_one_eq_zero_of_char_zero {S H : Type*} [Ring S] [Group H]
    {p : ℕ} (hp : p.Prime) (hpS : (p : S) = 0) {z : H} (hzp : z ^ p = 1) :
    (MonoidAlgebra.single z (1 : S) - 1) ^ p = 0 := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have hp_alg : (p : MonoidAlgebra S H) = 0 := by simp [MonoidAlgebra.natCast_def, hpS]
    have : CharP (MonoidAlgebra S H) p := ⟨fun n ↦ ⟨fun hn ↦ by
        by_contra hndvd
        have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
        have hbez : (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p = 1 := by
          simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab n p).symm
        have hcast := congrArg (Int.castRingHom (MonoidAlgebra S H)) hbez
        simp only [map_add, map_mul, map_one, map_natCast, hn, hp_alg, zero_mul, add_zero] at hcast
        exact zero_ne_one hcast,
      fun ⟨d, hd⟩ ↦ by rw [hd, Nat.cast_mul, hp_alg, zero_mul]⟩⟩
    have : ExpChar (MonoidAlgebra S H) p := ExpChar.prime hp
    simpa [MonoidAlgebra.single_pow, hzp, MonoidAlgebra.one_def] using
      ExpChar.sub_one_pow_expChar_pow p (MonoidAlgebra.single z (1 : S)) 1

private lemma exists_list_prod_ker_augmentation_eq_zero_of_char_zero {S : Type*} [Ring S] {p : ℕ}
    (hp : p.Prime) (hpS : (p : S) = 0) :
    ∀ (n : ℕ) {H : Type*} [Group H] [Finite H],
      Nat.card H = n → IsPGroup p H →
      ∃ m : ℕ, 0 < m ∧ ∀ L : List (MonoidAlgebra S H), L.length = m →
        (∀ y ∈ L, y ∈ RingHom.ker (MonoidAlgebra.augmentation S H)) → L.prod = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH
    by_cases hle : n ≤ 1
    · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hle)
      refine ⟨1, Nat.one_pos, fun L hlen hmem ↦ ?_⟩
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hy : y ∈ RingHom.ker (MonoidAlgebra.augmentation S H) :=
        hmem y (List.mem_singleton.mpr rfl)
      have hy_eq : y = MonoidAlgebra.single 1 (y.coeff 1) := by
        ext g
        rcases Subsingleton.elim g 1 with rfl
        simp
      have hy0 : y.coeff 1 = 0 := by
        rw [RingHom.mem_ker, hy_eq, MonoidAlgebra.augmentation_single] at hy
        exact hy
      rw [hy_eq, hy0, MonoidAlgebra.single_zero, List.prod_singleton]
    · push Not at hle
      let _ : Fact p.Prime := ⟨hp⟩
      have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hle)
      have : Nontrivial (Subgroup.center H) := hH.center_nontrivial
      obtain ⟨⟨z₀, hz₀_mem⟩, hz₀_ne⟩ := exists_ne (1 : Subgroup.center H)
      have hz₀_ne1 : z₀ ≠ 1 := fun h1 ↦ hz₀_ne (Subtype.ext h1)
      obtain ⟨r, hr_ord⟩ := hH.exists_orderOf_eq_pow z₀
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
        rw [hr0, pow_zero] at hr_ord
        exact hz₀_ne1 (orderOf_eq_one_iff.mp hr_ord)
      let z : H := z₀ ^ p ^ (r - 1)
      have hz_center : z ∈ Subgroup.center H := (Subgroup.center H).pow_mem hz₀_mem _
      have hzp : z ^ p = 1 := by
        rw [← pow_mul, ← pow_succ, show r - 1 + 1 = r by omega, ← hr_ord, pow_orderOf_eq_one]
      have hz_ord : orderOf z = p := by
        rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hzp) with h1 | hp'
        · exfalso
          have hz1 : z = 1 := orderOf_eq_one_iff.mp h1
          have hle_ord : orderOf z₀ ≤ p ^ (r - 1) :=
            orderOf_le_of_pow_eq_one (pow_pos hp.pos (r - 1)) hz1
          have hlt_pow : p ^ (r - 1) < p ^ r :=
            Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        · exact hp'
      let Z : Subgroup H := Subgroup.zpowers z
      have : Z.Normal := ⟨fun x hx g ↦ by
        have hxc : x ∈ Subgroup.center H := Subgroup.zpowers_le.mpr hz_center hx
        rwa [Subgroup.mem_center_iff.mp hxc g, mul_inv_cancel_right]⟩
      have hcardZ : Nat.card Z = p := by rw [Nat.card_zpowers, hz_ord]
      have hcardQ_lt : Nat.card (H ⧸ Z) < n := by
        have hmul : Nat.card Z * Nat.card (H ⧸ Z) = n := by
          rw [← Z.index_eq_card, Z.card_mul_index, hcard]
        have hQ_pos : 0 < Nat.card (H ⧸ Z) := Nat.card_pos
        rw [hcardZ] at hmul
        nlinarith [hp.one_lt]
      obtain ⟨m₁, hm₁_pos, hm₁⟩ := ih (Nat.card (H ⧸ Z)) hcardQ_lt rfl (hH.to_quotient Z)
      let π := MonoidAlgebra.mapDomainRingHom S (QuotientGroup.mk' Z)
      let c : MonoidAlgebra S H := MonoidAlgebra.single z (1 : S) - 1
      have hc_comm : ∀ w : MonoidAlgebra S H, Commute c w := fun w ↦
        (MonoidAlgebra.single_commute (fun g ↦ (Subgroup.mem_center_iff.mp hz_center g).symm)
          .one_left w).sub_left (Commute.one_left w)
      have hcp : c ^ p = 0 := pow_prime_single_sub_one_eq_zero_of_char_zero hp hpS hzp
      have hker_π : ∀ w ∈ RingHom.ker π, ∃ y : MonoidAlgebra S H, w = y * c := fun w hw ↦ by
        rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span] at hw
        have hle_span : Ideal.span (Set.range fun k : (QuotientGroup.mk' Z).ker ↦
            MonoidAlgebra.single (k : H) (1 : S) - 1) ≤ Ideal.span {c} := by
          rw [Ideal.span_le]
          rintro _ ⟨k, rfl⟩
          have hkZ : (k : H) ∈ Subgroup.closure ({z} : Set H) := by
            have hk : (k : H) ∈ Subgroup.zpowers z := by
              simpa [Z, QuotientGroup.ker_mk'] using k.2
            rwa [Subgroup.zpowers_eq_closure] at hk
          simpa [c] using TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure S hkZ
        obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (hle_span hw)
        exact ⟨y, hy.symm⟩
      have hblock : ∀ M : List (MonoidAlgebra S H), M.length = m₁ →
          (∀ y ∈ M, y ∈ RingHom.ker (MonoidAlgebra.augmentation S H)) →
          ∃ y : MonoidAlgebra S H, M.prod = y * c := fun M hMlen hMmem ↦ by
        refine hker_π M.prod (RingHom.mem_ker.mpr ?_)
        rw [map_list_prod]
        refine hm₁ (M.map π) (by simp [hMlen]) fun y' hy' ↦ ?_
        obtain ⟨y, hyM, rfl⟩ := List.mem_map.mp hy'
        rw [RingHom.mem_ker, ← RingHom.comp_apply,
          MonoidAlgebra.augmentation_comp_mapDomainRingHom]
        exact hMmem y hyM
      have hiter : ∀ (t : ℕ) (L : List (MonoidAlgebra S H)), L.length = t * m₁ →
          (∀ y ∈ L, y ∈ RingHom.ker (MonoidAlgebra.augmentation S H)) →
          ∃ y : MonoidAlgebra S H, L.prod = y * c ^ t := by
        intro t
        induction t with
        | zero =>
          intro L hLlen _
          rw [zero_mul, List.length_eq_zero_iff] at hLlen
          exact ⟨1, by simp [hLlen]⟩
        | succ t iht =>
          intro L hLlen hLmem
          let L₁ := L.take m₁
          let L₂ := L.drop m₁
          have hL₁_len : L₁.length = m₁ := by simp [L₁, hLlen, Nat.succ_mul]
          have hL₂_len : L₂.length = t * m₁ := by simp [L₂, hLlen, Nat.succ_mul]
          obtain ⟨y₁, hy₁⟩ := hblock L₁ hL₁_len fun y hy ↦ hLmem y (List.mem_of_mem_take hy)
          obtain ⟨y₂, hy₂⟩ := iht L₂ hL₂_len fun y hy ↦ hLmem y (List.mem_of_mem_drop hy)
          refine ⟨y₁ * y₂, ?_⟩
          conv_lhs => rw [← List.take_append_drop m₁ L, List.prod_append]
          change L₁.prod * L₂.prod = (y₁ * y₂) * c ^ (t + 1)
          rw [hy₁, hy₂, pow_succ', ← mul_assoc, mul_assoc y₁ c y₂, (hc_comm y₂).eq,
            ← mul_assoc y₁ y₂ c, mul_assoc]
      refine ⟨p * m₁, mul_pos hp.pos hm₁_pos, fun L hLlen hLmem ↦ ?_⟩
      obtain ⟨y, hy⟩ := hiter p L hLlen hLmem
      rw [hy, hcp, mul_zero]

private lemma isNilpotent_mem_ker_augmentation_of_finite_of_isPGroup {R H : Type*} [Ring R]
    [Group H] [Finite H] {p : ℕ} (hp : p.Prime) (hpR : IsNilpotent (p : R)) (hH : IsPGroup p H)
    {x : MonoidAlgebra R H} (hx : x ∈ RingHom.ker (MonoidAlgebra.augmentation R H)) :
    IsNilpotent x := by
  classical
  obtain ⟨k, hpk⟩ := hpR
  let Ip : Ideal R := Ideal.span {(p : R)}
  have : Ip.IsTwoSided := ⟨fun {z} b hz ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact Submodule.mem_span_singleton.mpr ⟨a * b, by
      change (a * b) * (p : R) = (a * (p : R)) * b
      rw [mul_assoc, (p.cast_commute b).symm.eq, ← mul_assoc]⟩⟩
  let πp : R →+* R ⧸ Ip := Ideal.Quotient.mk Ip
  have hpQ : (p : R ⧸ Ip) = 0 := by
    rw [← map_natCast πp, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨m, _, hm⟩ :=
    exists_list_prod_ker_augmentation_eq_zero_of_char_zero hp hpQ (Nat.card H) rfl hH
  have haug_comp : (MonoidAlgebra.augmentation (R ⧸ Ip) H).comp
      (MonoidAlgebra.mapRingHom H πp) = πp.comp (MonoidAlgebra.augmentation R H) := by
    apply MonoidAlgebra.ringHom_ext <;> intro <;> simp
  have hxQ : MonoidAlgebra.mapRingHom H πp x ∈
      RingHom.ker (MonoidAlgebra.augmentation (R ⧸ Ip) H) := by
    rw [RingHom.mem_ker, ← RingHom.comp_apply, haug_comp, RingHom.comp_apply,
      RingHom.mem_ker.mp hx, map_zero]
  have hpowQ : MonoidAlgebra.mapRingHom H πp (x ^ m) = 0 := by
    rw [map_pow, ← List.prod_replicate]
    exact hm (List.replicate m _) (List.length_replicate) fun y hy ↦ by
      rw [List.eq_of_mem_replicate hy]
      exact hxQ
  have hmem_Ip : ∀ h : H, ∃ r : R, r * (p : R) = (x ^ m).coeff h := fun h ↦ by
    have h0 : πp ((x ^ m).coeff h) = 0 := by
      rw [← MonoidAlgebra.coeff_mapRingHom, hpowQ, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact Submodule.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  choose r hr using hmem_Ip
  let _ : Fintype H := Fintype.ofFinite H
  let w : MonoidAlgebra R H := ∑ h : H, MonoidAlgebra.single h (r h)
  have hxm_eq : x ^ m = w * (p : MonoidAlgebra R H) := by
    ext g
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.coeff_mul_single_one]
    have hw_coeff : w.coeff g = r g := by
      simp [w, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hw_coeff, hr g]
  refine ⟨m * k, ?_⟩
  have hp_pow : (p : MonoidAlgebra R H) ^ k = 0 := by
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_pow, one_pow, hpk,
      MonoidAlgebra.single_zero]
  rw [pow_mul, hxm_eq, (Nat.cast_commute p w).symm.mul_pow, hp_pow, mul_zero]

/-- **Connell's locally finite $p$-group nilpotency theorem**: over any associative unital ring $R$
and locally finite group $G$, if $G$ is a $p$-group for a prime $p$ with $p \in \mathrm{Nil}(R)$,
then every element of the augmentation ideal $\Delta(RG)$ is nilpotent in $RG$. -/
theorem isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup {R G : Type*} [Ring R]
    [Group G] [TauCeti.Group.IsLocallyFinite G] {p : ℕ} (hp : p.Prime)
    (hpR : IsNilpotent (p : R)) (hG : IsPGroup p G) {x : MonoidAlgebra R G}
    (hx : x ∈ RingHom.ker (MonoidAlgebra.augmentation R G)) : IsNilpotent x := by
  classical
  let H : Subgroup G := Subgroup.closure (x.coeff.support : Set G)
  have : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset x.coeff.support
  let xH : MonoidAlgebra R H := restrictSubgroup H x
  have hmap : MonoidAlgebra.mapDomainRingHom R H.subtype xH = x := by
    ext g
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain]
    by_cases hg : g ∈ H
    · let h : H := ⟨g, hg⟩
      change (Finsupp.mapDomain H.subtype xH.coeff) (H.subtype h) = x.coeff g
      rw [Finsupp.mapDomain_apply_of_injective H.subtype_injective, coeff_restrictSubgroup]
    · have hg_range : g ∉ Set.range H.subtype := by simpa using hg
      rw [Finsupp.mapDomain_of_notMem_range _ _ hg_range]
      symm
      by_contra hcoeff
      exact hg (Subgroup.subset_closure (Finsupp.mem_support_iff.mpr hcoeff))
  have hxH_ker : xH ∈ RingHom.ker (MonoidAlgebra.augmentation R H) := by
    rw [RingHom.mem_ker, ← MonoidAlgebra.augmentation_comp_mapDomainRingHom R H.subtype,
      RingHom.comp_apply, hmap]
    exact hx
  exact hmap ▸ (isNilpotent_mem_ker_augmentation_of_finite_of_isPGroup hp hpR
    (hG.to_subgroup H) hxH_ker).map (MonoidAlgebra.mapDomainRingHom R H.subtype)

end ConnellAugmentation

/-! ### Generalized $t$-fine and generalized fine group rings -/

section GroupRingMainTheorems

private lemma augmentation_surjective (R G : Type*) [Semiring R] [Monoid G] :
    Function.Surjective (MonoidAlgebra.augmentation R G) :=
  fun r ↦ ⟨MonoidAlgebra.single 1 r, MonoidAlgebra.augmentation_single R 1 r⟩

private lemma ker_augmentation_le_jacobson_of_isGeneralizedFineRing {R G : Type*} [Ring R]
    [Group G] [IsGeneralizedFineRing (MonoidAlgebra R G)] :
    RingHom.ker (MonoidAlgebra.augmentation R G) ≤ Ring.jacobson (MonoidAlgebra R G) := by
  have : Nontrivial R := (MonoidAlgebra.singleOneRingHom (R := R) (M := G)).domain_nontrivial
  intro α hα
  by_contra hαJ
  obtain ⟨u, q, hq, rfl⟩ := isFineElement_iff.mp <|
    ((isGeneralizedFineRing_iff (R := MonoidAlgebra R G)).mp inferInstance).2 α hαJ
  let ε := MonoidAlgebra.augmentation R G
  have hε0 : ε (u : MonoidAlgebra R G) + ε q = 0 := by
    simpa [map_add] using RingHom.mem_ker.mp hα
  have hεu : ε (u : MonoidAlgebra R G) = -ε q := eq_neg_of_add_eq_zero_left hε0
  obtain ⟨n, hqn⟩ := (hq.map ε).neg
  exact not_isUnit_zero (hqn ▸ hεu ▸ (u.isUnit.map ε).pow n)

/-- Over any associative unital ring $R$ and nontrivial group $G$, if the group ring $RG$ is a
generalized $t$-fine ring, then $R$ is a generalized $t$-fine ring and $G$ is a $p$-group for some
prime $p \in \mathrm{J}(R)$. -/
theorem isGeneralizedTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra {R G : Type*} [Ring R]
    [Group G] [Nontrivial G] [IsGeneralizedTFineRing (MonoidAlgebra R G)] :
    IsGeneralizedTFineRing R ∧ ∃ p : ℕ, p.Prime ∧ (p : R) ∈ Ring.jacobson R ∧ IsPGroup p G := by
  have : Nontrivial (MonoidAlgebra R G) := IsGeneralizedTFineRing.nontrivial _
  have : Nontrivial R := (MonoidAlgebra.singleOneRingHom (R := R) (M := G)).domain_nontrivial
  exact ⟨IsGeneralizedTFineRing.of_surjective (MonoidAlgebra.augmentation R G)
      (augmentation_surjective R G),
    exists_prime_mem_jacobson_and_isPGroup_of_ker_augmentation_le_jacobson
      ker_augmentation_le_jacobson_of_isGeneralizedFineRing⟩

/-- Over any associative unital ring $R$ and nontrivial group $G$, if the group ring $RG$ is a
generalized fine ring, then $R$ is a generalized fine ring and $G$ is a $p$-group for some prime
$p \in \mathrm{J}(R)$. -/
theorem isGeneralizedFineRing_and_exists_prime_isPGroup_of_monoidAlgebra {R G : Type*} [Ring R]
    [Group G] [Nontrivial G] [IsGeneralizedFineRing (MonoidAlgebra R G)] :
    IsGeneralizedFineRing R ∧ ∃ p : ℕ, p.Prime ∧ (p : R) ∈ Ring.jacobson R ∧ IsPGroup p G := by
  have : Nontrivial R := (MonoidAlgebra.singleOneRingHom (R := R) (M := G)).domain_nontrivial
  exact ⟨IsGeneralizedFineRing.of_surjective (MonoidAlgebra.augmentation R G)
      (augmentation_surjective R G),
    exists_prime_mem_jacobson_and_isPGroup_of_ker_augmentation_le_jacobson
      ker_augmentation_le_jacobson_of_isGeneralizedFineRing⟩

/-- If $R$ is a generalized $t$-fine ring and $G$ is a locally finite $p$-group for some prime
$p \in \mathrm{Nil}(R)$, then the group ring $RG$ is a generalized $t$-fine ring. -/
theorem isGeneralizedTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup {R G : Type*} [Ring R]
    [IsGeneralizedTFineRing R] [Group G] [TauCeti.Group.IsLocallyFinite G] {p : ℕ} (hp : p.Prime)
    (hpR : (p : R) ∈ nilpotentSet R) (hG : IsPGroup p G) :
    IsGeneralizedTFineRing (MonoidAlgebra R G) :=
  isGeneralizedTFineRing_of_surjective_of_ker_nil (MonoidAlgebra.augmentation R G)
    (augmentation_surjective R G) fun _ ↦
      isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup hp
        (mem_nilpotentSet_iff.mp hpR) hG

/-- If $R$ is a generalized fine ring and $G$ is a locally finite $p$-group for some prime
$p \in \mathrm{Nil}(R)$, then the group ring $RG$ is a generalized fine ring. -/
theorem isGeneralizedFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup {R G : Type*} [Ring R]
    [IsGeneralizedFineRing R] [Group G] [TauCeti.Group.IsLocallyFinite G] {p : ℕ} (hp : p.Prime)
    (hpR : (p : R) ∈ nilpotentSet R) (hG : IsPGroup p G) :
    IsGeneralizedFineRing (MonoidAlgebra R G) :=
  isGeneralizedFineRing_of_surjective_of_ker_nil (MonoidAlgebra.augmentation R G)
    (augmentation_surjective R G) fun _ ↦
      isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup hp
        (mem_nilpotentSet_iff.mp hpR) hG

end GroupRingMainTheorems

/-! ### Locally solvable groups and NR generalized $t$-fine group rings -/

section LocallySolvableGroupRings

/-- A group $G$ is *locally solvable* if every finitely generated subgroup of $G$ is solvable. -/
class IsLocallySolvableGroup (G : Type*) [Group G] : Prop where
  /-- Every finitely generated subgroup of $G$ is solvable. -/
  isSolvable_fg : ∀ H : Subgroup G, Group.FG H → Group.IsSolvable H

/-- Defining characterization of `IsLocallySolvableGroup`. -/
theorem isLocallySolvableGroup_iff {G : Type*} [Group G] :
    IsLocallySolvableGroup G ↔ ∀ H : Subgroup G, Group.FG H → Group.IsSolvable H :=
  ⟨fun h ↦ h.isSolvable_fg, fun h ↦ ⟨h⟩⟩

/-- Propositional equality expansion of `IsLocallySolvableGroup`. -/
theorem isLocallySolvableGroup_def (G : Type*) [Group G] :
    IsLocallySolvableGroup G = (∀ H : Subgroup G, Group.FG H → Group.IsSolvable H) :=
  propext isLocallySolvableGroup_iff

/-- Every solvable group is locally solvable. -/
instance IsLocallySolvableGroup.of_isSolvable {G : Type*} [Group G] [Group.IsSolvable G] :
    IsLocallySolvableGroup G :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Every commutative group is locally solvable. -/
theorem IsLocallySolvableGroup.of_commGroup (A : Type*) [CommGroup A] :
    IsLocallySolvableGroup A := inferInstance

/-- Every subgroup of a locally solvable group is locally solvable. -/
theorem IsLocallySolvableGroup.subgroup {G : Type*} [Group G] [IsLocallySolvableGroup G]
    (H : Subgroup G) : IsLocallySolvableGroup H := by
  refine ⟨fun K hK_fg ↦ ?_⟩
  let e : K ≃* K.map H.subtype := K.equivMapOfInjective H.subtype H.subtype_injective
  have : Group.FG K := hK_fg
  have hmap_fg : Group.FG (K.map H.subtype) := by
    classical
    obtain ⟨S, hS⟩ := Group.exists_of_isMulFG K
    refine Group.isMulFG_iff.mpr ⟨S.image e.toMonoidHom, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr e.surjective]
  obtain ⟨d, hd⟩ := (Group.isSolvable_def _).mp (IsLocallySolvableGroup.isSolvable_fg _ hmap_fg)
  refine ⟨⟨d, ?_⟩⟩
  rw [← Subgroup.map_eq_bot_iff_of_injective _ (f := e.toMonoidHom) e.injective,
    Subgroup.map_derivedSeries_eq e.surjective]
  exact hd

private lemma finite_of_fg_of_derivedSeries_eq_bot :
    ∀ (d : ℕ) {K : Type*} [Group K] [Group.FG K],
      IsMulTorsion K → Subgroup.derivedSeries K d = ⊥ → Finite K
  | 0, K, _, _, _, hbot => by
    rw [Subgroup.derivedSeries_zero] at hbot
    have : Subsingleton K := ⟨fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
      exact ha.trans hb.symm⟩
    exact Finite.of_subsingleton
  | d + 1, K, _, _, htor, hbot => by
    classical
    let N : Subgroup K := _root_.commutator K
    have hsurj_ab : Function.Surjective (Group.Abelianization.of : K →* Group.Abelianization K) :=
      QuotientGroup.mk_surjective
    have hfg_ab : Group.FG (Group.Abelianization K) := by
      obtain ⟨S, hS⟩ := Group.exists_of_isMulFG K
      refine Group.isMulFG_iff.mpr ⟨S.image Group.Abelianization.of, ?_⟩
      rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr hsurj_ab]
    have hfin_ab : Finite (Group.Abelianization K) :=
      CommGroup.finite_of_fg_isMulTorsion (Group.Abelianization K) (htor.of_surjective hsurj_ab)
    have : Finite (K ⧸ N) := hfin_ab
    have : N.FiniteIndex := N.finiteIndex_of_finite_quotient
    have hNd : Subgroup.derivedSeries N d = ⊥ := by
      have hmap := Subgroup.map_subtype_derivedSeries (G := K) 1 d
      rw [Subgroup.derivedSeries_one, Nat.one_add] at hmap
      exact (Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp (hmap.trans hbot)
    have : Finite N := finite_of_fg_of_derivedSeries_eq_bot d (htor.subgroup N) hNd
    refine Nat.finite_of_card_ne_zero ?_
    rw [← N.card_mul_index]
    exact mul_ne_zero Nat.card_pos.ne' N.index_ne_zero_of_finite

/-- **Robinson's locally solvable torsion theorem**: every locally solvable torsion group is locally
finite. -/
theorem isLocallyFinite_of_isLocallySolvableGroup_of_isMulTorsion {G : Type*} [Group G]
    [IsLocallySolvableGroup G] (htor : IsMulTorsion G) : TauCeti.Group.IsLocallyFinite G := by
  refine TauCeti.Group.isLocallyFinite_iff_forall_fg.mpr fun H hH_fg ↦ ?_
  have : Group.FG H := hH_fg
  obtain ⟨d, hd⟩ := (Group.isSolvable_def H).mp (IsLocallySolvableGroup.isSolvable_fg H hH_fg)
  exact finite_of_fg_of_derivedSeries_eq_bot d (htor.subgroup H) hd

/-- Over any NR ring $R$ and nontrivial locally solvable group $G$, the group ring $RG$ is a
generalized $t$-fine ring if and only if $R$ is a generalized $t$-fine ring and $G$ is a $p$-group
for some prime $p \in \mathrm{Nil}(R)$. -/
theorem isGeneralizedTFineRing_monoidAlgebra_iff_of_isNRRing_of_isLocallySolvableGroup {R G : Type*}
    [Ring R] [IsNRRing R] [Group G] [Nontrivial G] [IsLocallySolvableGroup G] :
    IsGeneralizedTFineRing (MonoidAlgebra R G) ↔
      IsGeneralizedTFineRing R ∧ ∃ p : ℕ, p.Prime ∧ (p : R) ∈ nilpotentSet R ∧ IsPGroup p G := by
  refine ⟨fun hRG ↦ ?_, fun ⟨hR, p, hp, hpR, hG⟩ ↦ ?_⟩
  · have : IsGeneralizedTFineRing (MonoidAlgebra R G) := hRG
    obtain ⟨hR, p, hp, hpJ, hG⟩ :=
      isGeneralizedTFineRing_and_exists_prime_isPGroup_of_monoidAlgebra (R := R) (G := G)
    have : IsGeneralizedTFineRing R := hR
    exact ⟨hR, p, hp,
      mem_nilpotentSet_iff.mpr (isNilpotent_mem_jacobson_of_isNRRing_of_isGeneralizedTFineRing hpJ),
      hG⟩
  · have : IsGeneralizedTFineRing R := hR
    have : TauCeti.Group.IsLocallyFinite G :=
      isLocallyFinite_of_isLocallySolvableGroup_of_isMulTorsion (hG.isOfFinOrder hp.ne_zero)
    exact isGeneralizedTFineRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup hp hpR hG

/-- Non-abelian, non-semisimple intended-domain witness: over the non-field NR generalized $t$-fine
ring $\mathbb{Z}/4\mathbb{Z}$ and the non-abelian dihedral $2$-group $D_8$ (`DihedralGroup 4`), the
noncommutative group ring $(\mathbb{Z}/4\mathbb{Z})[D_8]$ is generalized $t$-fine. -/
theorem isGeneralizedTFineRing_monoidAlgebra_zmod_four_dihedral_four :
    IsGeneralizedTFineRing (MonoidAlgebra (ZMod 4) (DihedralGroup 4)) := by
  have hGTF4 : IsGeneralizedTFineRing (ZMod 4) :=
    isGeneralizedTFineRing_zmod_four_and_not_isFineRing.1
  have : Group.IsMetabelian (DihedralGroup 4) := DihedralGroup.isMetabelian 4
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]
    norm_num
  have : Nontrivial (DihedralGroup 4) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have h2_nil : ((2 : ℕ) : ZMod 4) ∈ nilpotentSet (ZMod 4) :=
    mem_nilpotentSet_iff.mpr ⟨2, by decide⟩
  exact isGeneralizedTFineRing_monoidAlgebra_iff_of_isNRRing_of_isLocallySolvableGroup.mpr
    ⟨hGTF4, 2, Nat.prime_two, h2_nil, IsPGroup.of_card hcard⟩

end LocallySolvableGroupRings

end Papers.arxiv_2609_19882
