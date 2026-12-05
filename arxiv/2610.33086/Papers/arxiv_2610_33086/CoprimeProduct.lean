module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Dimmock, "Non-Induced Representations
   in Characteristic Zero", arXiv:2610.33086, https://arxiv.org/abs/2610.33086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2610_33086.AbelianPresentation
public import Papers.arxiv_2610_33086.Cyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Group.Conj.Prod
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.RepresentationRing.Induction
import TauCeti.RepresentationTheory.RepresentationRing.Injective
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Coprime Products and Classification of `Q_k(G)` for Finite Abelian Groups

This module formalizes the conclusion of Section 2 (Lemma 10, the finite abelian primary
decomposition trichotomy, and Theorem 11 parts (1)–(3)) of Sean Dimmock,
*Non-Induced Representations in Characteristic Zero* (`arXiv:2610.33086`).

## Main declarations

* `Papers.«arxiv-2610.33086».coprime_subgroup_eq_prod`: every subgroup of `G × H` splits as
  `K_G × K_H` when `gcd(|G|, |H|) = 1` (`main.tex:303`).
* `Papers.«arxiv-2610.33086».repRingProdEquiv`: `R_k(G) ⊗[ℤ] R_k(H) ≃+* R_k(G × H)` for finite
  groups `G, H` over an algebraically closed field `k` of characteristic `0` (`main.tex:304`).
* `Papers.«arxiv-2610.33086».nonInducedRepRing_prod_equiv`: Lemma 10 (`main.tex:297-301`) —
  `Q_k(G × H) ≃+* Q_k(G) ⊗[ℤ] Q_k(H)` for finite groups `G, H` of coprime orders.
* `Papers.«arxiv-2610.33086».pPrimeComplement` and
  `Papers.«arxiv-2610.33086».abelian_primary_trichotomy`: primary decomposition trichotomy for
  finite abelian groups (`main.tex:119-123`).
* `Papers.«arxiv-2610.33086».mixedCyclotomicScaledIdeal`: the ideal
  `(Φ_n(X), (u_1^{p^{a_1-1}}, ..., u_r^{p^{a_r-1}})^{p-1})` in `(ZMod p)[X, u_1, ..., u_r]`.
* `Papers.«arxiv-2610.33086».nonInducedRepRing_abelian_cyclic`,
  `Papers.«arxiv-2610.33086».nonInducedRepRing_abelian_uniqueNonCyclic_algEquiv`,
  `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_abelian_uniqueNonCyclic`, and
  `Papers.«arxiv-2610.33086».nonInducedRepRing_abelian_twoNonCyclic`: Theorem 11 parts (1)–(3)
  (`main.tex:311-324`).

## Source correspondence

* Lemma 10 (`main.tex:297-309`): `coprime_subgroup_eq_prod`, `repRingProdEquiv`,
  `nonInducedRepRing_prod_equiv`.
* Finite abelian trichotomy (`main.tex:119-123`): `pPrimeComplement`,
  `pPrimaryProdComplementEquiv`, `abelian_primary_trichotomy`.
* Theorem 11 (`main.tex:311-324`): `mixedCyclotomicScaledIdeal`,
  `nonInducedRepRing_abelian_cyclic`, `nonInducedRepRing_abelian_uniqueNonCyclic_algEquiv`,
  `finrank_nonInducedRepRing_abelian_uniqueNonCyclic`, `nonInducedRepRing_abelian_twoNonCyclic`.

-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2610_33086

universe u

section CoprimeSubgroups

private theorem coprime_mem_fst_one {G H : Type*} [Group G] [Group H]
    (hCop : Nat.Coprime (Nat.card G) (Nat.card H)) {K : Subgroup (G × H)} {g : G} {h : H}
    (hgh : (g, h) ∈ K) : (g, 1) ∈ K := by
  let a : ℤ := Nat.gcdA (Nat.card G) (Nat.card H)
  let b : ℤ := Nat.gcdB (Nat.card G) (Nat.card H)
  have hBez : (Nat.card G : ℤ) * a + (Nat.card H : ℤ) * b = 1 := by
    have hEq := Nat.gcd_eq_gcd_ab (Nat.card G) (Nat.card H)
    rw [hCop.gcd_eq_one, Nat.cast_one] at hEq
    exact hEq.symm
  have hz : (g, h) ^ ((Nat.card H : ℤ) * b) ∈ K := K.zpow_mem hgh _
  have hPairEq : (g, h) ^ ((Nat.card H : ℤ) * b) = (g, 1) := by
    apply Prod.ext
    · have hFst : ((g, h) ^ ((Nat.card H : ℤ) * b)).1 = g ^ ((Nat.card H : ℤ) * b) :=
        (MonoidHom.fst G H).map_zpow (g, h) _
      rw [hFst]
      calc g ^ ((Nat.card H : ℤ) * b)
          = 1 * g ^ ((Nat.card H : ℤ) * b) := (one_mul _).symm
        _ = (g ^ (Nat.card G : ℤ)) ^ a * g ^ ((Nat.card H : ℤ) * b) := by
            rw [zpow_natCast, pow_card_eq_one', one_zpow]
        _ = g ^ ((Nat.card G : ℤ) * a + (Nat.card H : ℤ) * b) := by
            rw [zpow_add, zpow_mul g (Nat.card G : ℤ) a]
        _ = g := by rw [hBez, zpow_one]
    · have hSnd : ((g, h) ^ ((Nat.card H : ℤ) * b)).2 = h ^ ((Nat.card H : ℤ) * b) :=
        (MonoidHom.snd G H).map_zpow (g, h) _
      rw [hSnd, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  rwa [hPairEq] at hz

private theorem coprime_mem_one_snd {G H : Type*} [Group G] [Group H]
    (hCop : Nat.Coprime (Nat.card G) (Nat.card H)) {K : Subgroup (G × H)} {g : G} {h : H}
    (hgh : (g, h) ∈ K) : (1, h) ∈ K := by
  have hg1 : (g, (1 : H)) ∈ K := coprime_mem_fst_one hCop hgh
  have hmul : (g, (1 : H))⁻¹ * (g, h) ∈ K := K.mul_mem (K.inv_mem hg1) hgh
  simpa using hmul

/-- Subgroups of a direct product of groups of coprime `Nat.card` split as products of subgroups
of the factors (`main.tex:303`). -/
theorem coprime_subgroup_eq_prod {G H : Type*} [Group G] [Group H]
    (hCop : Nat.Coprime (Nat.card G) (Nat.card H)) (K : Subgroup (G × H)) :
    K = (K.map (MonoidHom.fst G H)).prod (K.map (MonoidHom.snd G H)) := by
  ext ⟨g, h⟩
  rw [Subgroup.mem_prod]
  constructor
  · intro hk
    exact ⟨Subgroup.mem_map.mpr ⟨(g, h), hk, rfl⟩, Subgroup.mem_map.mpr ⟨(g, h), hk, rfl⟩⟩
  · rintro ⟨⟨⟨g₁, h₁⟩, hk₁, hg₁⟩, ⟨⟨g₂, h₂⟩, hk₂, hh₂⟩⟩
    rw [MonoidHom.coe_fst] at hg₁
    rw [MonoidHom.coe_snd] at hh₂
    subst hg₁
    subst hh₂
    have h1 : (g₁, (1 : H)) ∈ K := coprime_mem_fst_one hCop hk₁
    have h2 : ((1 : G), h₂) ∈ K := coprime_mem_one_snd hCop hk₂
    simpa using K.mul_mem h1 h2

theorem subgroup_prod_eq_top_iff {G H : Type*} [Group G] [Group H]
    {K_G : Subgroup G} {K_H : Subgroup H} :
    K_G.prod K_H = ⊤ ↔ K_G = ⊤ ∧ K_H = ⊤ := by
  constructor
  · intro hTop
    refine ⟨eq_top_iff.mpr fun g _ => ?_, eq_top_iff.mpr fun h _ => ?_⟩
    · have hm : (g, (1 : H)) ∈ K_G.prod K_H := hTop ▸ Subgroup.mem_top _
      exact (Subgroup.mem_prod.mp hm).1
    · have hm : ((1 : G), h) ∈ K_G.prod K_H := hTop ▸ Subgroup.mem_top _
      exact (Subgroup.mem_prod.mp hm).2
  · rintro ⟨rfl, rfl⟩
    ext ⟨g, h⟩
    simp

/-- Canonical multiplicative isomorphism `K_G.prod K_H ≃* K_G × K_H`. -/
def subgroupProdMulEquiv {G H : Type*} [Group G] [Group H]
    (K_G : Subgroup G) (K_H : Subgroup H) :
    K_G.prod K_H ≃* K_G × K_H where
  toFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end CoprimeSubgroups

section ProductRepRing

private noncomputable def repRingIrredBasisVec (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type u) [Group G] [Finite G] :
    Fin (Nat.card (ConjClasses G)) → TauCeti.repRing k G :=
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  fun i =>
    (TauCeti.mem_range_repRingCharacter_iff.mpr
      (TauCeti.irreducibleCharacter_mem_virtualCharacters i)).choose

private theorem repRingCharacter_repRingIrredBasisVec (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type u) [Group G] [Finite G]
    [instInv : Invertible (Nat.card G : k)] (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.repRingCharacter k G (repRingIrredBasisVec k G i) =
      TauCeti.irreducibleCharacter k i := by
  have hInst : invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne') = instInv :=
    Subsingleton.elim _ _
  subst hInst
  exact (TauCeti.mem_range_repRingCharacter_iff.mpr
    (TauCeti.irreducibleCharacter_mem_virtualCharacters i)).choose_spec

private noncomputable def repRingIrredBasis (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type u) [Group G] [Finite G] :
    Module.Basis (Fin (Nat.card (ConjClasses G))) ℤ (TauCeti.repRing k G) := by
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hLinInd : LinearIndependent ℤ (repRingIrredBasisVec k G) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hChar0 : TauCeti.repRingCharacter k G
        (∑ j, c j • repRingIrredBasisVec k G j) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hChar0
    have hCharSum : ∑ j, (c j : k) • TauCeti.irreducibleCharacter k j = 0 := by
      rw [← hChar0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, repRingCharacter_repRingIrredBasisVec, Int.cast_smul_eq_zsmul]
    have hc_k := Fintype.linearIndependent_iff.mp
      (TauCeti.linearIndependent_irreducibleCharacter (k := k) (G := G)) (fun j => (c j : k))
      hCharSum i
    exact Int.cast_eq_zero.mp hc_k
  have hSpan : (⊤ : Submodule ℤ (TauCeti.repRing k G)) ≤
      Submodule.span ℤ (Set.range (repRingIrredBasisVec k G)) := by
    intro x _
    have hxMem := TauCeti.repRingCharacter_mem_virtualCharacters x
    obtain ⟨c, hc⟩ := TauCeti.mem_virtualCharacters_iff.mp hxMem
    have hxEq : x = ∑ j, c j • repRingIrredBasisVec k G j := by
      apply TauCeti.repRingCharacter_injective
      rw [hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, repRingCharacter_repRingIrredBasisVec, Int.cast_smul_eq_zsmul]
    rw [hxEq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Basis.mk hLinInd hSpan

/-- Natural `ℤ`-algebra homomorphism `R_k(G) ⊗[ℤ] R_k(H) →ₐ[ℤ] R_k(G × H)` sending `x ⊗ y` to
`Res_{fst}(x) * Res_{snd}(y)`. -/
noncomputable def repRingProdAlgHom (k : Type u) [Field k] (G H : Type u) [Group G] [Group H] :
    TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) →ₐ[ℤ]
      TauCeti.repRing k (G × H) :=
  Algebra.TensorProduct.lift
    (TauCeti.repRingRes k (MonoidHom.fst G H)).toIntAlgHom
    (TauCeti.repRingRes k (MonoidHom.snd G H)).toIntAlgHom
    (fun _ _ => Commute.all _ _)

@[simp]
theorem repRingProdAlgHom_tmul (k : Type u) [Field k] (G H : Type u) [Group G] [Group H]
    (x : TauCeti.repRing k G) (y : TauCeti.repRing k H) :
    repRingProdAlgHom k G H (x ⊗ₜ[ℤ] y) =
      TauCeti.repRingRes k (MonoidHom.fst G H) x *
        TauCeti.repRingRes k (MonoidHom.snd G H) y := by
  simp [repRingProdAlgHom]

/-- External tensor product isomorphism `R_k(G) ⊗[ℤ] R_k(H) ≃+* R_k(G × H)` for finite groups
`G, H` over an algebraically closed field `k` of characteristic `0` (`main.tex:304`). -/
noncomputable def repRingProdEquiv (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G H : Type u) [Group G] [Finite G] [Group H] [Finite H] :
    TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) ≃+*
      TauCeti.repRing k (G × H) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card H : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card (G × H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let bG := repRingIrredBasis k G
  let bH := repRingIrredBasis k H
  let bGH := bG.tensorProduct bH
  let idx := Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses H))
  have hbG_char : ∀ i, TauCeti.repRingCharacter k G (bG i) = TauCeti.irreducibleCharacter k i := by
    intro i
    simp only [bG, repRingIrredBasis, Module.Basis.mk_apply]
    exact repRingCharacter_repRingIrredBasisVec k G i
  have hbH_char : ∀ j, TauCeti.repRingCharacter k H (bH j) = TauCeti.irreducibleCharacter k j := by
    intro j
    simp only [bH, repRingIrredBasis, Module.Basis.mk_apply]
    exact repRingCharacter_repRingIrredBasisVec k H j
  let w : idx → TauCeti.repRing k (G × H) := fun p => repRingProdAlgHom k G H (bGH p)
  have hw_char : ∀ (p : idx) (gh : G × H),
      TauCeti.repRingCharacter k (G × H) (w p) gh =
        TauCeti.irreducibleCharacter k p.1 gh.1 *
          TauCeti.irreducibleCharacter k p.2 gh.2 := by
    intro p gh
    have hbGH_p : bGH p = bG p.1 ⊗ₜ[ℤ] bH p.2 := Module.Basis.tensorProduct_apply bG bH p.1 p.2
    simp only [w, hbGH_p, repRingProdAlgHom_tmul, map_mul, Pi.mul_apply,
      TauCeti.repRingCharacter_repRingRes_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
      hbG_char, hbH_char]
  let cf : idx → TauCeti.ClassFunction k (G × H) := fun p =>
    ⟨TauCeti.repRingCharacter k (G × H) (w p), TauCeti.repRingCharacter_mem_classFunction _⟩
  have hPair : ∀ p q : idx,
      TauCeti.ClassFunction.characterPairing (cf p) (cf q) = if p = q then 1 else 0 := by
    intro p q
    rw [TauCeti.ClassFunction.characterPairing_apply]
    have hCardProd : (Nat.card (G × H) : k)⁻¹ = (Nat.card G : k)⁻¹ * (Nat.card H : k)⁻¹ := by
      rw [Nat.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
    have hSumSplit : (∑ gh : G × H, (cf p).1 gh * (cf q).1 gh⁻¹) =
        (∑ g : G, TauCeti.characterTable k G p.1 (ConjClasses.mk g) *
            TauCeti.characterTable k G q.1 (ConjClasses.mk g⁻¹)) *
          (∑ h : H, TauCeti.characterTable k H p.2 (ConjClasses.mk h) *
            TauCeti.characterTable k H q.2 (ConjClasses.mk h⁻¹)) := by
      simp_rw [TauCeti.characterTable_apply]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      change TauCeti.repRingCharacter k (G × H) (w p) (g, h) *
        TauCeti.repRingCharacter k (G × H) (w q) (g⁻¹, h⁻¹) = _
      rw [hw_char, hw_char]
      ring
    have hOrthG := TauCeti.card_inv_mul_sum_characterTable_mul_characterTable_inv
      (k := k) (G := G) p.1 q.1
    have hOrthH := TauCeti.card_inv_mul_sum_characterTable_mul_characterTable_inv
      (k := k) (G := H) p.2 q.2
    calc (Nat.card (G × H) : k)⁻¹ * ∑ gh : G × H, (cf p).1 gh * (cf q).1 gh⁻¹
        = ((Nat.card G : k)⁻¹ * ∑ g : G, TauCeti.characterTable k G p.1 (ConjClasses.mk g) *
              TauCeti.characterTable k G q.1 (ConjClasses.mk g⁻¹)) *
            ((Nat.card H : k)⁻¹ * ∑ h : H, TauCeti.characterTable k H p.2 (ConjClasses.mk h) *
              TauCeti.characterTable k H q.2 (ConjClasses.mk h⁻¹)) := by
          rw [hCardProd, hSumSplit]
          ring
      _ = (if p.1 = q.1 then (1 : k) else 0) * (if p.2 = q.2 then (1 : k) else 0) := by
          rw [hOrthG, hOrthH]
      _ = if p = q then 1 else 0 := by
          rcases p with ⟨i₁, j₁⟩
          rcases q with ⟨i₂, j₂⟩
          dsimp only
          by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
          · subst hi; subst hj; simp
          · subst hi
            have hne : (i₁, j₁) ≠ (i₁, j₂) := fun h => hj (Prod.mk.inj h).2
            simp [hj, hne]
          · subst hj
            have hne : (i₁, j₁) ≠ (i₂, j₁) := fun h => hi (Prod.mk.inj h).1
            simp [hi, hne]
          · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (Prod.mk.inj h).1
            simp [hi, hne]
  have hw_irred : ∀ p : idx,
      TauCeti.repRingCharacter k (G × H) (w p) ∈ TauCeti.irreducibleCharacters k (G × H) := by
    intro p
    refine TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one (f := cf p)
      (TauCeti.repRingCharacter_mem_virtualCharacters (w p))
      (by rw [hPair]; simp)
      (n := TauCeti.characterDegree k p.1 * TauCeti.characterDegree k p.2) ?_
    change TauCeti.repRingCharacter k (G × H) (w p) (1, 1) = _
    rw [hw_char, TauCeti.irreducibleCharacter_one, TauCeti.irreducibleCharacter_one, Nat.cast_mul]
  let toIrred : idx → TauCeti.irreducibleCharacters k (G × H) :=
    fun p => ⟨TauCeti.repRingCharacter k (G × H) (w p), hw_irred p⟩
  have hToIrredInj : Function.Injective toIrred := by
    intro p q hpq
    have hVal : (toIrred p).1 = (toIrred q).1 := congrArg Subtype.val hpq
    have hEqCF : cf p = cf q := Subtype.ext hVal
    have h1 : TauCeti.ClassFunction.characterPairing (cf p) (cf q) = 1 := by
      rw [← hEqCF, hPair]
      simp
    rw [hPair] at h1
    by_contra hne
    simp [hne] at h1
  let : Fintype (TauCeti.irreducibleCharacters k (G × H)) := Fintype.ofFinite _
  have hToIrredBij : Function.Bijective toIrred := by
    refine (Fintype.bijective_iff_injective_and_card toIrred).mpr ⟨hToIrredInj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, TauCeti.card_irreducibleCharacters, ConjClasses.natCard_prod]
  have hWLinInd : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hZeroCF : (∑ q : idx, (c q : k) • cf q) = 0 := by
      apply Subtype.ext
      funext gh
      have h0 := congrFun (congrArg (TauCeti.repRingCharacter k (G × H)) hc) gh
      rw [map_sum, map_zero, Pi.zero_apply, Finset.sum_apply] at h0
      rw [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [SetLike.val_smul, Pi.smul_apply, map_zsmul, Pi.smul_apply, Int.cast_smul_eq_zsmul]
    have hPair0 := congrArg (TauCeti.ClassFunction.characterPairing (cf p)) hZeroCF
    rw [map_zero, map_sum] at hPair0
    have hEval : (∑ q : idx,
        TauCeti.ClassFunction.characterPairing (cf p) ((c q : k) • cf q)) = (c p : k) := by
      simp_rw [map_smul, hPair, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Ne.symm hqp]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ p))
    rw [hEval] at hPair0
    exact Int.cast_eq_zero.mp hPair0
  have hWSpan : (⊤ : Submodule ℤ (TauCeti.repRing k (G × H))) ≤
      Submodule.span ℤ (Set.range w) := by
    intro z _
    have hzMem := TauCeti.repRingCharacter_mem_virtualCharacters z
    rw [TauCeti.virtualCharacters_eq_closure_irreducibleCharacters] at hzMem
    have hRangeEq : TauCeti.irreducibleCharacters k (G × H) =
        Set.range (fun p : idx => TauCeti.repRingCharacter k (G × H) (w p)) := by
      ext f
      constructor
      · intro hf
        obtain ⟨p, hp⟩ := hToIrredBij.2 ⟨f, hf⟩
        exact ⟨p, congrArg Subtype.val hp⟩
      · rintro ⟨p, rfl⟩
        exact hw_irred p
    rw [hRangeEq] at hzMem
    have hClosureMap : AddSubgroup.closure
        (Set.range fun p : idx => TauCeti.repRingCharacter k (G × H) (w p)) ≤
        (Submodule.span ℤ (Set.range w)).toAddSubgroup.map
          (TauCeti.repRingCharacter k (G × H)).toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨w p, Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    obtain ⟨z', hz'Span, hz'Char⟩ := hClosureMap hzMem
    have hzz' : z' = z := TauCeti.repRingCharacter_injective hz'Char
    rwa [← hzz']
  let bProd : Module.Basis idx ℤ (TauCeti.repRing k (G × H)) := Module.Basis.mk hWLinInd hWSpan
  let linEqv : TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) ≃ₗ[ℤ]
      TauCeti.repRing k (G × H) := bGH.equiv bProd (Equiv.refl idx)
  have hEqLin : (repRingProdAlgHom k G H).toLinearMap = linEqv.toLinearMap := by
    apply bGH.ext
    intro p
    simp only [linEqv, bProd, w, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Module.Basis.mk_apply]
    rfl
  have hBij : Function.Bijective (repRingProdAlgHom k G H).toRingHom := by
    change Function.Bijective (repRingProdAlgHom k G H).toLinearMap
    rw [hEqLin]
    exact linEqv.bijective
  exact RingEquiv.ofBijective (repRingProdAlgHom k G H).toRingHom hBij

@[simp]
theorem repRingProdEquiv_tmul (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G H : Type u) [Group G] [Finite G] [Group H] [Finite H]
    (x : TauCeti.repRing k G) (y : TauCeti.repRing k H) :
    repRingProdEquiv k G H (x ⊗ₜ[ℤ] y) =
      TauCeti.repRingRes k (MonoidHom.fst G H) x *
        TauCeti.repRingRes k (MonoidHom.snd G H) y := by
  change (repRingProdAlgHom k G H) (x ⊗ₜ[ℤ] y) = _
  exact repRingProdAlgHom_tmul k G H x y

/-- Compatibility of `repRingProdEquiv` with induction from product subgroups `K_G.prod K_H`
(`main.tex:304`). -/
theorem repRingProdEquiv_repRingInd (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (K_G : Subgroup G) (K_H : Subgroup H)
    (x : TauCeti.repRing k K_G) (y : TauCeti.repRing k K_H) :
    repRingProdEquiv k G H (TauCeti.repRingInd k K_G x ⊗ₜ[ℤ] TauCeti.repRingInd k K_H y) =
      TauCeti.repRingInd k (K_G.prod K_H)
        ((repRingCongr k (subgroupProdMulEquiv K_G K_H)).symm
          (repRingProdEquiv k K_G K_H (x ⊗ₜ[ℤ] y))) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  apply TauCeti.repRingCharacter_injective
  funext ⟨g, h⟩
  rw [repRingProdEquiv_tmul, map_mul, Pi.mul_apply, TauCeti.repRingCharacter_repRingRes_apply,
    TauCeti.repRingCharacter_repRingRes_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
    TauCeti.repRingCharacter_repRingInd, TauCeti.repRingCharacter_repRingInd,
    TauCeti.repRingCharacter_repRingInd]
  have hUnitG : IsUnit (Nat.card K_G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hUnitH : IsUnit (Nat.card K_H : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hUnitGH : IsUnit (Nat.card (K_G.prod K_H) : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum K_G hUnitG
        (TauCeti.repRingCharacter_mem_classFunction x) g,
      Subgroup.indClassFun_eq_natCard_inv_mul_sum K_H hUnitH
        (TauCeti.repRingCharacter_mem_classFunction y) h,
      Subgroup.indClassFun_eq_natCard_inv_mul_sum (K_G.prod K_H) hUnitGH
        (TauCeti.repRingCharacter_mem_classFunction _) (g, h)]
  have hCardSub : (Nat.card (K_G.prod K_H) : k)⁻¹ =
      (Nat.card K_G : k)⁻¹ * (Nat.card K_H : k)⁻¹ := by
    have hc : Nat.card (K_G.prod K_H) = Nat.card K_G * Nat.card K_H :=
      (Nat.card_congr (subgroupProdMulEquiv K_G K_H).toEquiv).trans (Nat.card_prod K_G K_H)
    rw [hc, Nat.cast_mul, mul_inv_rev, mul_comm]
  have hSumEq : (∑ uv : G × H,
      if huv : uv⁻¹ * (g, h) * uv ∈ K_G.prod K_H then
        TauCeti.repRingCharacter k (K_G.prod K_H)
          ((repRingCongr k (subgroupProdMulEquiv K_G K_H)).symm
            (repRingProdEquiv k K_G K_H (x ⊗ₜ[ℤ] y))) ⟨uv⁻¹ * (g, h) * uv, huv⟩
      else 0) =
      (∑ u : G, if hu : u⁻¹ * g * u ∈ K_G then
          TauCeti.repRingCharacter k K_G x ⟨u⁻¹ * g * u, hu⟩ else 0) *
        (∑ v : H, if hv : v⁻¹ * h * v ∈ K_H then
          TauCeti.repRingCharacter k K_H y ⟨v⁻¹ * h * v, hv⟩ else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u⁻¹ * g * u ∈ K_G <;> by_cases hv : v⁻¹ * h * v ∈ K_H
    · have huv : (u, v)⁻¹ * (g, h) * (u, v) ∈ K_G.prod K_H := ⟨hu, hv⟩
      simp only [hu, hv, huv, ↓reduceDIte, repRingCongr_symm_apply,
        TauCeti.repRingCharacter_repRingRes_apply, repRingProdEquiv_tmul, map_mul, Pi.mul_apply,
        MonoidHom.coe_fst, MonoidHom.coe_snd]
      rfl
    · simp [Subgroup.mem_prod, hu, hv]
    · simp [Subgroup.mem_prod, hu, hv]
    · simp [Subgroup.mem_prod, hu, hv]
  rw [hCardSub, hSumEq]
  ring

private theorem repRingInd_top_eq_self (k : Type u) [Field k] [CharZero k]
    {G : Type u} [Group G] [Finite G] (y : TauCeti.repRing k G) :
    TauCeti.repRingInd k (⊤ : Subgroup G) (TauCeti.repRingRes k (⊤ : Subgroup G).subtype y) =
      y := by
  apply TauCeti.repRingCharacter_injective
  funext g
  rw [TauCeti.repRingCharacter_repRingInd,
    Subgroup.indClassFun_top
      (TauCeti.ClassFunction.mem_iff.mp (TauCeti.repRingCharacter_mem_classFunction _)),
    TauCeti.repRingCharacter_repRingRes_apply]
  rfl

private theorem repRingInd_subgroupCongr (k : Type u) [Field k] [CharZero k]
    {G : Type u} [Group G] [Finite G]
    {K₁ K₂ : Subgroup G} (h : K₁ = K₂) (w : TauCeti.repRing k K₁) :
    TauCeti.repRingInd k K₁ w =
      TauCeti.repRingInd k K₂ (repRingCongr k (MulEquiv.subgroupCongr h) w) := by
  subst h
  congr 1
  apply TauCeti.repRingCharacter_injective
  funext x
  rw [repRingCongr_apply, TauCeti.repRingCharacter_repRingRes_apply]
  rfl

/-- **Lemma 10 (`main.tex:297-301`)**: For finite groups `G` and `H` of coprime orders over an
algebraically closed field `k` of characteristic `0`,
`Q_k(G × H) ≃+* Q_k(G) ⊗[ℤ] Q_k(H)`. -/
noncomputable def nonInducedRepRing_prod_equiv (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hCop : Nat.Coprime (Nat.card G) (Nat.card H)) :
    nonInducedRepRing k (G × H) ≃+*
      TensorProduct ℤ (nonInducedRepRing k G) (nonInducedRepRing k H) := by
  let eR := repRingProdEquiv k G H
  let inl : TauCeti.repRing k G →ₐ[ℤ] TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) :=
    Algebra.TensorProduct.includeLeft
  let inr : TauCeti.repRing k H →ₐ[ℤ] TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) :=
    Algebra.TensorProduct.includeRight
  let Jprod := (fullInducedIdeal k G).map inl.toRingHom ⊔ (fullInducedIdeal k H).map inr.toRingHom
  have hMapIdeal : Ideal.map eR.toRingHom Jprod = fullInducedIdeal k (G × H) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      dsimp only [Jprod]
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap, fullInducedIdeal_def]
        refine iSup₂_le fun K_G hKG => ?_
        intro z hz
        obtain ⟨x, rfl⟩ := (mem_inducedIdeal_iff k K_G).mp hz
        rw [Ideal.mem_comap]
        change eR (TauCeti.repRingInd k K_G x ⊗ₜ[ℤ] 1) ∈ fullInducedIdeal k (G × H)
        rw [← repRingInd_top_eq_self k (1 : TauCeti.repRing k H), repRingProdEquiv_repRingInd]
        have hProper : K_G.prod (⊤ : Subgroup H) ≠ ⊤ := fun hTop =>
          hKG (subgroup_prod_eq_top_iff.mp hTop).1
        exact inducedIdeal_le_fullInducedIdeal k hProper (repRingInd_mem_inducedIdeal k _ _)
      · rw [Ideal.map_le_iff_le_comap, fullInducedIdeal_def]
        refine iSup₂_le fun K_H hKH => ?_
        intro z hz
        obtain ⟨y, rfl⟩ := (mem_inducedIdeal_iff k K_H).mp hz
        rw [Ideal.mem_comap]
        change eR (1 ⊗ₜ[ℤ] TauCeti.repRingInd k K_H y) ∈ fullInducedIdeal k (G × H)
        rw [← repRingInd_top_eq_self k (1 : TauCeti.repRing k G), repRingProdEquiv_repRingInd]
        have hProper : (⊤ : Subgroup G).prod K_H ≠ ⊤ := fun hTop =>
          hKH (subgroup_prod_eq_top_iff.mp hTop).2
        exact inducedIdeal_le_fullInducedIdeal k hProper (repRingInd_mem_inducedIdeal k _ _)
    · rw [fullInducedIdeal_def]
      refine iSup₂_le fun K hK => ?_
      intro z hz
      obtain ⟨w, rfl⟩ := (mem_inducedIdeal_iff k K).mp hz
      have hSplit : K = (K.map (MonoidHom.fst G H)).prod (K.map (MonoidHom.snd G H)) :=
        coprime_subgroup_eq_prod hCop K
      let K_G := K.map (MonoidHom.fst G H)
      let K_H := K.map (MonoidHom.snd G H)
      have hProperSplit : K_G ≠ ⊤ ∨ K_H ≠ ⊤ := by
        by_contra hBoth
        apply hK
        rw [hSplit, subgroup_prod_eq_top_iff]
        exact ⟨not_ne_iff.mp fun h1 => hBoth (Or.inl h1),
          not_ne_iff.mp fun h2 => hBoth (Or.inr h2)⟩
      let w' : TauCeti.repRing k (K_G.prod K_H) :=
        repRingCongr k (MulEquiv.subgroupCongr hSplit) w
      have hwInd : TauCeti.repRingInd k K w = TauCeti.repRingInd k (K_G.prod K_H) w' :=
        repRingInd_subgroupCongr k hSplit w
      rw [hwInd]
      let eSub := subgroupProdMulEquiv K_G K_H
      let t : TensorProduct ℤ (TauCeti.repRing k K_G) (TauCeti.repRing k K_H) :=
        (repRingProdEquiv k K_G K_H).symm (repRingCongr k eSub w')
      have hw'Eq : w' = (repRingCongr k eSub).symm (repRingProdEquiv k K_G K_H t) := by
        dsimp only [t]
        rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
      rw [hw'Eq]
      refine TensorProduct.inductionOn t (fun x y => ?_) (fun t₁ t₂ ih₁ ih₂ => ?_)
      · rw [← repRingProdEquiv_repRingInd]
        apply Ideal.mem_map_of_mem eR.toRingHom
        have hFactor : TauCeti.repRingInd k K_G x ⊗ₜ[ℤ] TauCeti.repRingInd k K_H y =
            inl (TauCeti.repRingInd k K_G x) * inr (TauCeti.repRingInd k K_H y) := by
          simp [inl, inr, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hFactor]
        rcases hProperSplit with hKG | hKH
        · refine Ideal.mul_mem_right _ Jprod (Ideal.mem_sup_left ?_)
          exact Ideal.mem_map_of_mem inl.toRingHom
            (inducedIdeal_le_fullInducedIdeal k hKG (repRingInd_mem_inducedIdeal k K_G x))
        · refine Ideal.mul_mem_left Jprod _ (Ideal.mem_sup_right ?_)
          exact Ideal.mem_map_of_mem inr.toRingHom
            (inducedIdeal_le_fullInducedIdeal k hKH (repRingInd_mem_inducedIdeal k K_H y))
      · rw [map_add, map_add, map_add]
        exact (Ideal.map eR.toRingHom Jprod).add_mem ih₁ ih₂
  let eqvQuot : (TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) ⧸ Jprod) ≃+*
      nonInducedRepRing k (G × H) :=
    Ideal.quotientEquiv Jprod (fullInducedIdeal k (G × H)) eR hMapIdeal.symm
  let eqvTP : TensorProduct ℤ (nonInducedRepRing k G) (nonInducedRepRing k H) ≃+*
      (TensorProduct ℤ (TauCeti.repRing k G) (TauCeti.repRing k H) ⧸ Jprod) :=
    (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := ℤ)
      (fullInducedIdeal k G) (fullInducedIdeal k H)).toRingEquiv
  exact eqvQuot.symm.trans eqvTP.symm

end ProductRepRing

section AbelianPrimaryTrichotomy

/-- The `p'`-complement subgroup `{g ∈ G | ¬ p ∣ orderOf g}` of an abelian group `G`. -/
def pPrimeComplement (p : ℕ) (hp : p.Prime) (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {g : G | ¬ p ∣ orderOf g}
  one_mem' := by
    change ¬ p ∣ orderOf (1 : G)
    rw [orderOf_one]
    exact hp.not_dvd_one
  inv_mem' := by
    intro g hg
    change ¬ p ∣ orderOf g⁻¹
    rwa [orderOf_inv]
  mul_mem' := by
    intro a b ha hb hdvd
    have hpow : (a * b) ^ (orderOf a * orderOf b) = 1 := by
      rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, pow_mul', pow_orderOf_eq_one,
        one_pow]
    have hdvd_prod : p ∣ orderOf a * orderOf b :=
      dvd_trans hdvd (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    rcases hp.dvd_mul.mp hdvd_prod with h1 | h2
    · exact ha h1
    · exact hb h2

@[simp]
theorem mem_pPrimeComplement_iff {p : ℕ} {hp : p.Prime} {G : Type*} [CommGroup G] {g : G} :
    g ∈ pPrimeComplement p hp G ↔ ¬ p ∣ orderOf g :=
  Iff.rfl

private theorem exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, 0 < d → ∃ v m : ℕ, d = p ^ v * m ∧ ¬ p ∣ m := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases hdvd : p ∣ d
    · rcases hdvd with ⟨d', rfl⟩
      have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left hd
      have hd'_lt : d' < p * d' :=
        lt_mul_of_one_lt_left hd'_pos hp.one_lt
      obtain ⟨v, m, hdm, hm⟩ := ih d' hd'_lt hd'_pos
      refine ⟨v + 1, m, ?_, hm⟩
      rw [hdm, pow_succ']
      ring
    · exact ⟨0, d, by simp, hdvd⟩

/-- Canonical decomposition `G_p × G_{p'} ≃* G` of a finite abelian group at a prime `p`. -/
noncomputable def pPrimaryProdComplementEquiv {p : ℕ} (hp : p.Prime)
    (G : Type u) [CommGroup G] [Finite G] :
    pPrimaryComponent p G × pPrimeComplement p hp G ≃* G := by
  let mulHom : pPrimaryComponent p G × pPrimeComplement p hp G →* G :=
    { toFun := fun xy => xy.1.1 * xy.2.1
      map_one' := mul_one 1
      map_mul' := fun a b => by
        calc a.1.1 * b.1.1 * (a.2.1 * b.2.1)
            = a.1.1 * (b.1.1 * a.2.1) * b.2.1 := by group
          _ = a.1.1 * (a.2.1 * b.1.1) * b.2.1 := by rw [mul_comm b.1.1 a.2.1]
          _ = a.1.1 * a.2.1 * (b.1.1 * b.2.1) := by group }
  refine MulEquiv.ofBijective mulHom ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    obtain ⟨m, hxm⟩ := mem_pPrimaryComponent_iff.mp hx
    dsimp only [mulHom, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
    have hx_eq : x = y⁻¹ := eq_inv_iff_mul_eq_one.mpr hxy
    have hnx : ¬ p ∣ orderOf x := by
      rw [hx_eq, orderOf_inv]
      exact hy
    have hdvd_pm : orderOf x ∣ p ^ m := orderOf_dvd_iff_pow_eq_one.mpr hxm
    have hCop : Nat.Coprime (orderOf x) (p ^ m) :=
      ((hp.coprime_iff_not_dvd.mpr hnx).pow_left m).symm
    have hOrd1 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hCop dvd_rfl hdvd_pm
    have hx1 : x = 1 := orderOf_eq_one_iff.mp hOrd1
    have hy1 : y = 1 := by
      rw [hx1] at hx_eq
      exact inv_eq_one.mp hx_eq.symm
    ext <;> simp [hx1, hy1]
  · intro g
    have hd_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
    obtain ⟨v, m, hdm, hm⟩ := exists_pow_mul_not_dvd hp (orderOf g) hd_pos
    have hCop : Nat.Coprime (p ^ v) m := (hp.coprime_iff_not_dvd.mpr hm).pow_left v
    let a : ℤ := Nat.gcdA (p ^ v) m
    let b : ℤ := Nat.gcdB (p ^ v) m
    have hBez : ((p ^ v : ℕ) : ℤ) * a + (m : ℤ) * b = 1 := by
      have hEq := Nat.gcd_eq_gcd_ab (p ^ v) m
      rw [hCop.gcd_eq_one, Nat.cast_one] at hEq
      exact hEq.symm
    let x : G := g ^ ((m : ℤ) * b)
    let y : G := g ^ (((p ^ v : ℕ) : ℤ) * a)
    have hxP : x ∈ pPrimaryComponent p G := by
      rw [mem_pPrimaryComponent_iff]
      refine ⟨v, ?_⟩
      dsimp only [x]
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (m : ℤ) * b * ((p ^ v : ℕ) : ℤ) = ((orderOf g : ℕ) : ℤ) * b := by
        rw [hdm, Nat.cast_mul]
        ring
      rw [hexp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hyQ : y ∈ pPrimeComplement p hp G := by
      rw [mem_pPrimeComplement_iff]
      intro hp_dvd
      have hy_pow : y ^ m = 1 := by
        dsimp only [y]
        rw [← zpow_natCast, ← zpow_mul]
        have hexp : ((p ^ v : ℕ) : ℤ) * a * (m : ℤ) = ((orderOf g : ℕ) : ℤ) * a := by
          rw [hdm, Nat.cast_mul]
          ring
        rw [hexp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      exact hm (dvd_trans hp_dvd (orderOf_dvd_iff_pow_eq_one.mpr hy_pow))
    refine ⟨(⟨x, hxP⟩, ⟨y, hyQ⟩), ?_⟩
    dsimp only [mulHom, MonoidHom.coe_mk, OneHom.coe_mk, x, y]
    rw [← zpow_add, add_comm, hBez, zpow_one]

theorem not_dvd_card_pPrimeComplement {p : ℕ} (hp : p.Prime) (G : Type u) [CommGroup G]
    [Finite G] : ¬ p ∣ Nat.card (pPrimeComplement p hp G) := by
  let Q := pPrimeComplement p hp G
  let : Fintype Q := Fintype.ofFinite Q
  intro hdvd
  rw [Nat.card_eq_fintype_card] at hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hyOrd⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hyOrdG : orderOf (y : G) = p := (Subgroup.orderOf_coe y).trans hyOrd
  exact y.2 (by rw [hyOrdG])

theorem coprime_card_pPrimary_pPrimeComplement {p : ℕ} (hp : p.Prime)
    (G : Type u) [CommGroup G] [Finite G] :
    Nat.Coprime (Nat.card (pPrimaryComponent p G)) (Nat.card (pPrimeComplement p hp G)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isPGroup_pPrimaryComponent p G)
  rw [hk]
  exact (hp.coprime_iff_not_dvd.mpr (not_dvd_card_pPrimeComplement hp G)).pow_left k

theorem exists_hasNonCyclicPPrimary_of_not_isCyclic {G : Type u} [CommGroup G] [Finite G]
    (hNonCyc : ¬ IsCyclic G) : ∃ p : ℕ, HasNonCyclicPPrimary p G := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    have hn_gt1 : 1 < n := by
      by_contra hle
      have hSub : Subsingleton G :=
        Finite.card_le_one_iff_subsingleton.mp (hn ▸ not_lt.mp hle)
      exact hNonCyc inferInstance
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    let P := pPrimaryComponent p G
    let Q := pPrimeComplement p hp G
    let ePQ := pPrimaryProdComplementEquiv hp G
    by_cases hPCyc : IsCyclic P
    · have hQNonCyc : ¬ IsCyclic Q := by
        intro hQCyc
        have hProdCyc : IsCyclic (P × Q) :=
          Group.isCyclic_prod_iff.mpr ⟨hPCyc, hQCyc, coprime_card_pPrimary_pPrimeComplement hp G⟩
        exact hNonCyc (ePQ.isCyclic.mp hProdCyc)
      have hCardProd : Nat.card P * Nat.card Q = n := by
        rw [← Nat.card_prod, Nat.card_congr ePQ.toEquiv, hn]
      have hp_dvd_P : p ∣ Nat.card P := by
        rw [← hCardProd] at hp_dvd
        exact (hp.dvd_mul.mp hp_dvd).resolve_right (not_dvd_card_pPrimeComplement hp G)
      have hCardP_gt1 : 1 < Nat.card P :=
        lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvd_P)
      have hCardQ_lt : Nat.card Q < n := by
        rw [← hCardProd]
        exact lt_mul_of_one_lt_left Nat.card_pos hCardP_gt1
      obtain ⟨q, hq, hqNonCycQ⟩ := ih (Nat.card Q) hCardQ_lt hQNonCyc rfl
      refine ⟨q, hq, fun hqCycG => hqNonCycQ ?_⟩
      let emb : pPrimaryComponent q Q →* pPrimaryComponent q G :=
        { toFun := fun x => ⟨x.1.1, by
            rw [mem_pPrimaryComponent_iff]
            obtain ⟨m, hm⟩ := mem_pPrimaryComponent_iff.mp x.2
            exact ⟨m, congrArg Subtype.val hm⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hEmbInj : Function.Injective emb := by
        intro a b hab
        have hVal : (emb a).1 = (emb b).1 := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext hVal)
      exact isCyclic_of_injective emb hEmbInj
    · exact ⟨p, hp, hPCyc⟩

/-- Primary decomposition trichotomy for finite abelian groups (`main.tex:119-123`): every finite
abelian group `G` is either cyclic, has a unique prime `p` with a non-cyclic `p`-primary component
(in which case `G ≃* G_p × C` with `C` cyclic and `p ∤ |C|`), or has at least two distinct primes
with non-cyclic primary components. -/
theorem abelian_primary_trichotomy (G : Type u) [CommGroup G] [Finite G] :
    IsCyclic G ∨
      (∃ p : ℕ, HasNonCyclicPPrimary p G ∧
        (∀ q : ℕ, HasNonCyclicPPrimary q G → q = p) ∧
        ∃ (C : Subgroup G), IsCyclic C ∧ ¬ p ∣ Nat.card C ∧
          Nonempty (pPrimaryComponent p G × C ≃* G)) ∨
      (∃ p q : ℕ, p ≠ q ∧ HasNonCyclicPPrimary p G ∧ HasNonCyclicPPrimary q G) := by
  by_cases hCyc : IsCyclic G
  · exact Or.inl hCyc
  · obtain ⟨p, hpG⟩ := exists_hasNonCyclicPPrimary_of_not_isCyclic hCyc
    by_cases hOther : ∃ q : ℕ, q ≠ p ∧ HasNonCyclicPPrimary q G
    · obtain ⟨q, hqp, hqG⟩ := hOther
      exact Or.inr (Or.inr ⟨p, q, hqp.symm, hpG, hqG⟩)
    · refine Or.inr (Or.inl ⟨p, hpG, ?_, ?_⟩)
      · intro q hqG
        exact not_ne_iff.mp fun hqp => hOther ⟨q, hqp, hqG⟩
      · let C := pPrimeComplement p hpG.1 G
        have hCCyc : IsCyclic C := by
          by_contra hCNonCyc
          obtain ⟨q, hq, hqNonCycC⟩ := exists_hasNonCyclicPPrimary_of_not_isCyclic hCNonCyc
          by_cases hqp : q = p
          · subst hqp
            have hSub : Subsingleton (pPrimaryComponent q C) := by
              refine ⟨fun a b => ?_⟩
              have h1 : ∀ z : pPrimaryComponent q C, z = 1 := by
                rintro ⟨⟨y, hy⟩, hz⟩
                obtain ⟨m, hym⟩ := mem_pPrimaryComponent_iff.mp hz
                have hyG : y ^ (q ^ m) = 1 := congrArg Subtype.val hym
                have hdvd : orderOf y ∣ q ^ m := orderOf_dvd_iff_pow_eq_one.mpr hyG
                have hCop : Nat.Coprime (orderOf y) (q ^ m) :=
                  ((hq.coprime_iff_not_dvd.mpr hy).pow_left m).symm
                have hOrd1 : orderOf y = 1 := Nat.eq_one_of_dvd_coprimes hCop dvd_rfl hdvd
                exact Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp hOrd1))
              rw [h1 a, h1 b]
            exact hqNonCycC inferInstance
          · apply hOther
            refine ⟨q, hqp, hq, fun hqCycG => hqNonCycC ?_⟩
            let emb : pPrimaryComponent q C →* pPrimaryComponent q G :=
              { toFun := fun x => ⟨x.1.1, by
                  rw [mem_pPrimaryComponent_iff]
                  obtain ⟨m, hm⟩ := mem_pPrimaryComponent_iff.mp x.2
                  exact ⟨m, congrArg Subtype.val hm⟩⟩
                map_one' := rfl
                map_mul' := fun _ _ => rfl }
            have hEmbInj : Function.Injective emb := by
              intro a b hab
              have hVal : (emb a).1 = (emb b).1 := congrArg Subtype.val hab
              exact Subtype.ext (Subtype.ext hVal)
            exact isCyclic_of_injective emb hEmbInj
        exact ⟨C, hCCyc, not_dvd_card_pPrimeComplement hpG.1 G,
          ⟨pPrimaryProdComplementEquiv hpG.1 G⟩⟩

end AbelianPrimaryTrichotomy

section TheoremEleven

/-- The combined ideal `(Φ_n(X), (u_1^{p^{a_1-1}}, ..., u_r^{p^{a_r-1}})^{p-1})` in
`(ZMod p)[X, u_1, ..., u_r]` (`Option (Fin r)`, with `none` for `X` and `some i` for `u_i`)
appearing in Theorem 11(2) (`main.tex:318`) and Theorem 16 (`main.tex:393`). -/
noncomputable def mixedCyclotomicScaledIdeal (p n : ℕ) {r : ℕ} (a : Fin r → ℕ) :
    Ideal (MvPolynomial (Option (Fin r)) (ZMod p)) :=
  Ideal.span {Polynomial.aeval (MvPolynomial.X none) (Polynomial.cyclotomic n (ZMod p))} ⊔
    (Ideal.span (Set.range fun i : Fin r =>
      (MvPolynomial.X (some i)) ^ (p ^ (a i - 1)))) ^ (p - 1)

theorem mixedCyclotomicScaledIdeal_def (p n : ℕ) {r : ℕ} (a : Fin r → ℕ) :
    mixedCyclotomicScaledIdeal p n a =
      Ideal.span {Polynomial.aeval (MvPolynomial.X none) (Polynomial.cyclotomic n (ZMod p))} ⊔
        (Ideal.span (Set.range fun i : Fin r =>
          (MvPolynomial.X (some i)) ^ (p ^ (a i - 1)))) ^ (p - 1) := by
  rfl

/-- Universal-property ring isomorphism identifying
`((ZMod p)[u_1, ..., u_r] ⧸ (u_i^{p^{a_i-1}})^{p-1}) ⊗[ℤ] (ℤ[X] ⧸ (Φ_n(X)))` with
`(ZMod p)[X, u_1, ..., u_r] ⧸ mixedCyclotomicScaledIdeal p n a`. -/
noncomputable def tensorQuotientMixedRingEquiv {p n r : ℕ} (a : Fin r → ℕ) :
    TensorProduct ℤ
        (MvPolynomial (Fin r) (ZMod p) ⧸
          scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1))
        (Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ}) ≃+*
      (MvPolynomial (Option (Fin r)) (ZMod p) ⧸ mixedCyclotomicScaledIdeal p n a) := by
  let b : Fin r → ℕ := fun i => p ^ (a i - 1)
  let I_u := scaledVarsPowIdeal (ZMod p) b (p - 1)
  let S := MvPolynomial (Fin r) (ZMod p) ⧸ I_u
  let I_c : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.cyclotomic n ℤ}
  let T := Polynomial ℤ ⧸ I_c
  let J := mixedCyclotomicScaledIdeal p n a
  let Q := MvPolynomial (Option (Fin r)) (ZMod p) ⧸ J
  let inlPoly : MvPolynomial (Fin r) (ZMod p) →ₐ[ZMod p] Q :=
    (Ideal.Quotient.mkₐ (ZMod p) J).comp (MvPolynomial.rename some)
  have hMapIu : Ideal.map (MvPolynomial.rename (R := ZMod p) some).toRingHom I_u ≤ J := by
    dsimp only [I_u, J]
    rw [scaledVarsPowIdeal_def, mixedCyclotomicScaledIdeal_def, Ideal.map_pow, Ideal.map_span]
    refine le_trans (pow_le_pow_left' ?_ (p - 1)) le_sup_right
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    dsimp only [b]
    change ((MvPolynomial.rename some) (MvPolynomial.X i ^ p ^ (a i - 1))) ∈ _
    rw [map_pow, MvPolynomial.rename_X]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hKerInl : I_u ≤ RingHom.ker inlPoly.toRingHom := by
    intro f hf
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk J ((MvPolynomial.rename some).toRingHom f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hMapIu (Ideal.mem_map_of_mem _ hf))
  let φ_S : S →+* Q := Ideal.Quotient.lift I_u inlPoly.toRingHom hKerInl
  let inrPoly : Polynomial ℤ →+* Q :=
    (Ideal.Quotient.mk J).comp
      ((Polynomial.aeval (MvPolynomial.X (none : Option (Fin r)))).toRingHom.comp
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
  have hKerInr : I_c ≤ RingHom.ker inrPoly := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk J
      (Polynomial.aeval (MvPolynomial.X none)
        (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.cyclotomic n ℤ))) = 0
    dsimp only [J]
    rw [Polynomial.map_cyclotomic_int, Ideal.Quotient.eq_zero_iff_mem,
      mixedCyclotomicScaledIdeal_def]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  let φ_T : T →+* Q := Ideal.Quotient.lift I_c inrPoly hKerInr
  let φAlg : TensorProduct ℤ S T →ₐ[ℤ] Q :=
    Algebra.TensorProduct.lift φ_S.toIntAlgHom φ_T.toIntAlgHom (fun _ _ => Commute.all _ _)
  let φ : TensorProduct ℤ S T →+* Q := φAlg.toRingHom
  let inlST : S →+* TensorProduct ℤ S T :=
    Algebra.TensorProduct.includeLeftRingHom
  let inrST : T →+* TensorProduct ℤ S T :=
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := T)).toRingHom
  let backEval : MvPolynomial (Option (Fin r)) (ZMod p) →ₐ[ZMod p] TensorProduct ℤ S T :=
    MvPolynomial.aeval fun o =>
      Option.casesOn o
        (1 ⊗ₜ[ℤ] Ideal.Quotient.mk I_c Polynomial.X)
        (fun i => Ideal.Quotient.mk I_u (MvPolynomial.X i) ⊗ₜ[ℤ] 1)
  have hKerBack : J ≤ RingHom.ker backEval.toRingHom := by
    dsimp only [J]
    rw [mixedCyclotomicScaledIdeal_def]
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have hPolyEq : (backEval.toRingHom.comp
          (Polynomial.aeval (MvPolynomial.X (none : Option (Fin r)))).toRingHom).comp
            (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
          inrST.comp (Ideal.Quotient.mk I_c) := by
        apply Polynomial.ringHom_ext'
        · exact RingHom.ext_int _ _
        · simp [backEval, inrST]
      have hApp := congrArg (fun h : Polynomial ℤ →+* TensorProduct ℤ S T =>
        h (Polynomial.cyclotomic n ℤ)) hPolyEq
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_cyclotomic_int]
        at hApp
      exact hApp.trans (by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero])
    · have hRenameEq : backEval.toRingHom.comp
          (MvPolynomial.rename (R := ZMod p) some).toRingHom =
          inlST.comp (Ideal.Quotient.mk I_u) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          have hSub : Subsingleton (ZMod p →+* TensorProduct ℤ S T) :=
            ⟨fun f₁ f₂ => RingHom.ext fun z => by
              obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
              rw [map_intCast, map_intCast]⟩
          exact congrFun (congrArg DFunLike.coe (hSub.elim
            ((backEval.toRingHom.comp (MvPolynomial.rename some).toRingHom).comp MvPolynomial.C)
            ((inlST.comp (Ideal.Quotient.mk I_u)).comp MvPolynomial.C))) c
        · intro i
          simp [backEval, inlST]
      have hSubMap : (Ideal.span (Set.range fun i : Fin r =>
          (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) (ZMod p)) ^ (b i))) ^ (p - 1) =
          Ideal.map (MvPolynomial.rename (R := ZMod p) some).toRingHom I_u := by
        dsimp only [I_u]
        rw [scaledVarsPowIdeal_def, Ideal.map_pow, Ideal.map_span]
        congr 2
        ext f
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨MvPolynomial.X i ^ b i, ⟨i, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, by simp⟩
      change (Ideal.span (Set.range fun i : Fin r =>
          (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) (ZMod p)) ^ (b i))) ^ (p - 1) ≤
        RingHom.ker backEval.toRingHom
      rw [hSubMap, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hRenameEq, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let ψ : Q →+* TensorProduct ℤ S T := Ideal.Quotient.lift J backEval.toRingHom hKerBack
  have hφ_tmul : ∀ (s : S) (t : T), φ (s ⊗ₜ[ℤ] t) = φ_S s * φ_T t := fun _ _ => rfl
  have hψ_mk : ∀ f, ψ (Ideal.Quotient.mk J f) = backEval f := fun _ => rfl
  have hφS_mk : ∀ f, φ_S (Ideal.Quotient.mk I_u f) = inlPoly f := fun _ => rfl
  have hφT_mk : ∀ f, φ_T (Ideal.Quotient.mk I_c f) = inrPoly f := fun _ => rfl
  have hRightInv : φ.comp ψ = RingHom.id Q := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      have hSub : Subsingleton (ZMod p →+* Q) :=
        ⟨fun f₁ f₂ => RingHom.ext fun z => by
          obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
          rw [map_intCast, map_intCast]⟩
      exact congrFun (congrArg DFunLike.coe (hSub.elim
        (((φ.comp ψ).comp (Ideal.Quotient.mk J)).comp MvPolynomial.C)
        ((Ideal.Quotient.mk J).comp MvPolynomial.C))) c
    · rintro (_ | i)
      · change φ (ψ (Ideal.Quotient.mk J (MvPolynomial.X none))) =
          Ideal.Quotient.mk J (MvPolynomial.X none)
        rw [hψ_mk, MvPolynomial.aeval_X]
        dsimp only
        rw [hφ_tmul, map_one, one_mul, hφT_mk]
        simp [inrPoly]
      · change φ (ψ (Ideal.Quotient.mk J (MvPolynomial.X (some i)))) =
          Ideal.Quotient.mk J (MvPolynomial.X (some i))
        rw [hψ_mk, MvPolynomial.aeval_X]
        dsimp only
        rw [hφ_tmul, map_one, mul_one, hφS_mk]
        simp [inlPoly]
  have hLeftInv : ψ.comp φ = RingHom.id (TensorProduct ℤ S T) := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        have hSub : Subsingleton (ZMod p →+* TensorProduct ℤ S T) :=
          ⟨fun f₁ f₂ => RingHom.ext fun z => by
            obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
            rw [map_intCast, map_intCast]⟩
        exact congrFun (congrArg DFunLike.coe (hSub.elim
          ((((ψ.comp φ).comp Algebra.TensorProduct.includeLeftRingHom).comp
            (Ideal.Quotient.mk I_u)).comp MvPolynomial.C)
          ((((RingHom.id (TensorProduct ℤ S T)).comp Algebra.TensorProduct.includeLeftRingHom).comp
            (Ideal.Quotient.mk I_u)).comp MvPolynomial.C))) c
      · intro i
        change ψ (φ (Ideal.Quotient.mk I_u (MvPolynomial.X i) ⊗ₜ[ℤ] 1)) =
          Ideal.Quotient.mk I_u (MvPolynomial.X i) ⊗ₜ[ℤ] 1
        rw [hφ_tmul, map_one, mul_one, hφS_mk]
        simp [inlPoly, hψ_mk, backEval]
    · apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · change ψ (φ (1 ⊗ₜ[ℤ] Ideal.Quotient.mk I_c Polynomial.X)) =
          1 ⊗ₜ[ℤ] Ideal.Quotient.mk I_c Polynomial.X
        rw [hφ_tmul, map_one, one_mul, hφT_mk]
        simp [inrPoly, hψ_mk, backEval]
  exact
    { φ with
      invFun := ψ
      left_inv := fun z => congrFun (congrArg DFunLike.coe hLeftInv) z
      right_inv := fun q => congrFun (congrArg DFunLike.coe hRightInv) q }

/-- Linear dimension formula for `(ZMod p)[X, u_1, ..., u_r] ⧸ mixedCyclotomicScaledIdeal p n a`:
for `p` prime, `1 ≤ n`, `1 < r`, and `0 < a i`,
`dim_{𝔽_p} = φ(n) * p^{(∑ a_i) - r} * (p + r - 2).choose r`. -/
theorem finrank_quotient_mixedCyclotomicScaledIdeal {p n r : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hr : 1 < r) {a : Fin r → ℕ} (ha : ∀ i, 0 < a i) :
    Module.finrank (ZMod p)
      (MvPolynomial (Option (Fin r)) (ZMod p) ⧸ mixedCyclotomicScaledIdeal p n a) =
      Nat.totient n * p ^ ((∑ i : Fin r, a i) - r) * (p + r - 2).choose r := by
  have hp : p.Prime := Fact.out
  let : NeZero n := ⟨hn.ne'⟩
  let b : Fin r → ℕ := fun i => p ^ (a i - 1)
  let S := MvPolynomial (Fin r) (ZMod p) ⧸ scaledVarsPowIdeal (ZMod p) b (p - 1)
  let T := AdjoinRoot (Polynomial.cyclotomic n ℤ)
  let pbT : Module.Basis (Fin (Nat.totient n)) ℤ T :=
    (AdjoinRoot.powerBasisAux' (Polynomial.cyclotomic.monic n ℤ)).reindex
      (finCongr (Polynomial.natDegree_cyclotomic n ℤ))
  let eT : T ≃ₗ[ℤ] (Fin (Nat.totient n) → ℤ) := pbT.equivFun
  have hSmulTmul : ∀ (c : ZMod p) (s : S) (t : T), c • (s ⊗ₜ[ℤ] t) = (c • s) ⊗ₜ[ℤ] t :=
    fun c s t => TensorProduct.smul_tmul' c s t
  let bil : S →ₗ[ℤ] T →ₗ[ℤ] (Fin (Nat.totient n) → S) :=
    { toFun := fun s =>
        { toFun := fun t j => eT t j • s
          map_add' := fun t₁ t₂ => by
            ext j
            simp [add_smul]
          map_smul' := fun z t => by
            ext j
            rw [RingHom.id_apply, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
              mul_smul] }
      map_add' := fun s₁ s₂ => by
        ext t j
        simp [smul_add]
      map_smul' := fun z s => by
        ext t j
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          Pi.smul_apply]
        rw [smul_comm] }
  let toPiInt : TensorProduct ℤ S T →ₗ[ℤ] (Fin (Nat.totient n) → S) := TensorProduct.lift bil
  let toPi : TensorProduct ℤ S T →ₗ[ZMod p] (Fin (Nat.totient n) → S) :=
    { toFun := toPiInt
      map_add' := toPiInt.map_add
      map_smul' := fun c z => by
        refine TensorProduct.inductionOn z (fun s t => ?_) (fun x y ihx ihy => ?_)
        · rw [hSmulTmul, RingHom.id_apply]
          ext j
          change eT t j • (c • s) = c • (eT t j • s)
          exact smul_comm (eT t j) c s
        · rw [smul_add, map_add, ihx, ihy, map_add, smul_add] }
  let fromPi : (Fin (Nat.totient n) → S) →ₗ[ZMod p] TensorProduct ℤ S T :=
    { toFun := fun f => ∑ j : Fin (Nat.totient n), f j ⊗ₜ[ℤ] pbT j
      map_add' := fun f₁ f₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.add_apply, TensorProduct.add_tmul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, hSmulTmul] }
  let eqvPi : TensorProduct ℤ S T ≃ₗ[ZMod p] (Fin (Nat.totient n) → S) :=
    { toPi with
      invFun := fromPi
      left_inv := fun z => by
        change fromPi (toPi z) = z
        refine TensorProduct.inductionOn z (fun s t => ?_) (fun x y ihx ihy => ?_)
        · change (∑ j : Fin (Nat.totient n), (eT t j • s) ⊗ₜ[ℤ] pbT j) = s ⊗ₜ[ℤ] t
          have hMove : (∑ j : Fin (Nat.totient n), (eT t j • s) ⊗ₜ[ℤ] pbT j) =
              s ⊗ₜ[ℤ] (∑ j : Fin (Nat.totient n), eT t j • pbT j) := by
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [TensorProduct.smul_tmul]
          rw [hMove]
          congr 1
          exact pbT.sum_equivFun t
        · rw [map_add, map_add, ihx, ihy]
      right_inv := fun f => by
        change toPi (fromPi f) = f
        ext k
        change (toPiInt (∑ j : Fin (Nat.totient n), f j ⊗ₜ[ℤ] pbT j)) k = f k
        rw [map_sum, Finset.sum_apply]
        have hSingle : ∀ j : Fin (Nat.totient n),
            (toPiInt (f j ⊗ₜ[ℤ] pbT j)) k = (if j = k then (1 : ℤ) else 0) • f j := by
          intro j
          change eT (pbT j) k • f j = _
          simp [eT]
        simp_rw [hSingle]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [hjk]
        · intro hAbs
          exact False.elim (hAbs (Finset.mem_univ k)) }
  let eqvAlg : TensorProduct ℤ S T ≃ₐ[ZMod p]
      (MvPolynomial (Option (Fin r)) (ZMod p) ⧸ mixedCyclotomicScaledIdeal p n a) :=
    algEquivZModOfRingEquiv (tensorQuotientMixedRingEquiv a)
  have hDimS : Module.finrank (ZMod p) S =
      p ^ ((∑ i : Fin r, a i) - r) * (p + r - 2).choose r := by
    rw [finrank_quotient_scaledVarsPowIdeal (ZMod p) (by omega)
      (by have := hp.two_le; omega) (fun i => pow_pos hp.pos (a i - 1))]
    congr 1
    · have hProdPow : ∀ s : Finset (Fin r),
          (∏ i ∈ s, p ^ (a i - 1)) = p ^ ∑ i ∈ s, (a i - 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
      rw [hProdPow Finset.univ]
      congr 1
      have hSum : (∑ i : Fin r, (a i - 1)) + r = ∑ i : Fin r, a i := by
        calc (∑ i : Fin r, (a i - 1)) + r
            = (∑ i : Fin r, (a i - 1)) + ∑ _ : Fin r, 1 := by simp
          _ = ∑ i : Fin r, (a i - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin r, a i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
      omega
    · have hEq : r + (p - 1) - 1 = p + r - 2 := by have := hp.two_le; omega
      rw [hEq]
  have hDimSPos : 0 < Module.finrank (ZMod p) S := by
    rw [hDimS]
    exact mul_pos (pow_pos hp.pos _) (Nat.choose_pos (by have := hp.two_le; omega))
  let : Module.Finite (ZMod p) S := FiniteDimensional.of_finrank_pos hDimSPos
  rw [← eqvAlg.toLinearEquiv.finrank_eq, eqvPi.finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hDimS, mul_assoc]

/-- **Theorem 11(1) (`main.tex:314-316`)**: If `G` is a finite cyclic group of order `n` over an
algebraically closed field `k` of characteristic `0`, then `Q_k(G) ≃+* ℤ[X] ⧸ (Φ_n(X))` and is a
free `ℤ`-module of rank `φ(n)`. -/
theorem nonInducedRepRing_abelian_cyclic (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type u) [CommGroup G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    Nonempty (nonInducedRepRing k G ≃+*
      Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ}) ∧
      Module.Free ℤ (nonInducedRepRing k G) ∧
      Module.finrank ℤ (nonInducedRepRing k G) = Nat.totient n :=
  ⟨nonInducedRepRing_cyclic_charZero k G hn, finrank_nonInducedRepRing_cyclic_charZero k G hn⟩

/-- **Theorem 11(2) (`main.tex:317-319`, algebra isomorphism)**: Let `G` be a finite abelian group
with a unique non-cyclic `p`-primary component `G_p` of invariant-factor type `(a_1, ..., a_r)`
(`a_i > 0`), and write `G ≃* G_p × C` with `C` cyclic of order `n` (`p ∤ n`). Then `Q_k(G)` is
isomorphic as a `ZMod p`-algebra to `(ZMod p)[X, u_1, ..., u_r] ⧸ mixedCyclotomicScaledIdeal p n a`.
-/
noncomputable def nonInducedRepRing_abelian_uniqueNonCyclic_algEquiv (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p n r : ℕ} {G C : Type u} [CommGroup G] [Finite G]
    [Group C] [Finite C] [IsCyclic C] {a : Fin r → ℕ}
    (hNonCycP : HasNonCyclicPPrimary p G) (hType : HasPPrimaryType p G a)
    (hn : Nat.card C = n) (hndvd : ¬ p ∣ n)
    (eGC : G ≃* pPrimaryComponent p G × C) :
    @AlgEquiv (ZMod p) (nonInducedRepRing k G)
      (MvPolynomial (Option (Fin r)) (ZMod p) ⧸ mixedCyclotomicScaledIdeal p n a)
      _ _ _ (zmodAlgebraOfNonCyclicPPrimary k hNonCycP) _ := by
  have hp : p.Prime := hNonCycP.1
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) (nonInducedRepRing k G) := zmodAlgebraOfNonCyclicPPrimary k hNonCycP
  let P := pPrimaryComponent p G
  have hPG : IsPGroup p P := isPGroup_pPrimaryComponent p G
  have hPNonCyc : ¬ IsCyclic P := hNonCycP.2
  have hTypeP : HasPPrimaryType p P a := by
    refine ⟨hp, hType.2.1, ?_⟩
    obtain ⟨ePrim⟩ := hType.2.2
    refine ⟨?_⟩
    exact (MulEquiv.subgroupCongr (pPrimaryComponent_eq_top_of_isPGroup hPG)).trans
      (Subgroup.topEquiv.trans ePrim)
  have hCop : Nat.Coprime (Nat.card P) (Nat.card C) := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hPG
    rw [hm, hn]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left m
  let eqvCongr : nonInducedRepRing k G ≃+* nonInducedRepRing k (P × C) :=
    nonInducedRepRingCongr k eGC
  let eqvProd : nonInducedRepRing k (P × C) ≃+*
      TensorProduct ℤ (nonInducedRepRing k P) (nonInducedRepRing k C) :=
    nonInducedRepRing_prod_equiv k hCop
  let _ : Algebra (ZMod p) (nonInducedRepRing k P) :=
    zmodAlgebraOfNonCyclicPPrimary k
      ⟨hp, by
        rw [pPrimaryComponent_eq_top_of_isPGroup hPG]
        exact fun hTop => hPNonCyc
          (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)⟩
  let eqvP := (nonInducedRepRing_abelianPGroup_algEquiv k hPG hPNonCyc hTypeP).toRingEquiv
  let eqvC := (nonInducedRepRing_cyclic_charZero k C hn).some
  let eqvFactors : TensorProduct ℤ (nonInducedRepRing k P) (nonInducedRepRing k C) ≃+*
      TensorProduct ℤ
        (MvPolynomial (Fin r) (ZMod p) ⧸
          scaledVarsPowIdeal (ZMod p) (fun i => p ^ (a i - 1)) (p - 1))
        (Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ}) :=
    (Algebra.TensorProduct.congr eqvP.toIntAlgEquiv eqvC.toIntAlgEquiv).toRingEquiv
  exact algEquivZModOfRingEquiv
    (((eqvCongr.trans eqvProd).trans eqvFactors).trans (tensorQuotientMixedRingEquiv a))

/-- **Theorem 11(2) (`main.tex:319-320`, dimension formula)**: Under the hypotheses of
`nonInducedRepRing_abelian_uniqueNonCyclic_algEquiv`,
`dim_{𝔽_p} Q_k(G) = φ(n) * p^{(∑ a_i) - r} * (p + r - 2).choose r`. -/
theorem finrank_nonInducedRepRing_abelian_uniqueNonCyclic (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {p n r : ℕ} {G C : Type u} [CommGroup G] [Finite G]
    [Group C] [Finite C] [IsCyclic C] {a : Fin r → ℕ}
    (hNonCycP : HasNonCyclicPPrimary p G) (hType : HasPPrimaryType p G a)
    (hn : Nat.card C = n) (hndvd : ¬ p ∣ n)
    (eGC : G ≃* pPrimaryComponent p G × C) :
    @Module.finrank (ZMod p) (nonInducedRepRing k G) _ _
      (zmodAlgebraOfNonCyclicPPrimary k hNonCycP).toModule =
      Nat.totient n * p ^ ((∑ i : Fin r, a i) - r) * (p + r - 2).choose r := by
  have hp : p.Prime := hNonCycP.1
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := hn ▸ Nat.card_pos
  have hr_gt1 : 1 < r := by
    rw [← hType.pRank_eq]
    exact (hasNonCyclicPPrimary_iff_one_lt_pRank hp G).mp hNonCycP
  let _ : Algebra (ZMod p) (nonInducedRepRing k G) := zmodAlgebraOfNonCyclicPPrimary k hNonCycP
  let eqv := nonInducedRepRing_abelian_uniqueNonCyclic_algEquiv k hNonCycP hType hn hndvd eGC
  rw [eqv.toLinearEquiv.finrank_eq]
  exact finrank_quotient_mixedCyclotomicScaledIdeal hn_pos hr_gt1 hType.2.1

/-- **Theorem 11(3) (`main.tex:320-322`)**: If a finite abelian group `G` has non-cyclic `p`-primary
and `q`-primary components for two distinct primes `p ≠ q`, then `Q_k(G) = 0`. -/
theorem nonInducedRepRing_abelian_twoNonCyclic (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {p q : ℕ} {G : Type u} [CommGroup G] [Finite G] (hpq : p ≠ q)
    (hp : HasNonCyclicPPrimary p G) (hq : HasNonCyclicPPrimary q G) :
    Subsingleton (nonInducedRepRing k G) :=
  nonInducedRepRing_subsingleton_of_two_nonCyclicPPrimary k hpq hp hq

end TheoremEleven

end Papers.arxiv_2610_33086
