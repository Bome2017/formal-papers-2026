module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.QuotientTower
public import PaperLib.Algebra.Group.RingUnits.GroupBasis
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Outer Automorphisms and the Unit `μ` in `ℤ[1/2][H]`

This module formalizes Section 3.1 of Brecht F. Verbeken's paper (`arXiv:2608.03254v1`):
1. Outerness of `δ` on `W` and of `σ_H` on `H = Q ⋊ W` (`centralizer_wGen_inf_centralizer_bGen`,
   `delta_not_mem_innerAut`, `sigmaH_not_mem_innerAut`).
2. The central idempotent `e = (1 + z) / 2`, element `s = w + w⁻¹`, and unit
   `μ = e + (1 - e)s` over any commutative ring with `Invertible (2 : R)`, proving that `μ`
   implements `σ_H` as an inner automorphism over `Localization.Away (2 : ℤ)` and over any such
   ring `R` (`muUnitIn`, `muUnitH`, `muHUnit`, `mapDomainRingEquiv_sigmaH_eq_conj`).

## Main declarations

- `Papers.«arxiv-2608.03254».wGen_pow_mul_bGen`,
  `Papers.«arxiv-2608.03254».wGen_zpow_mul_bGen`.
- `Papers.«arxiv-2608.03254».centralizer_wGen_inf_centralizer_bGen`,
  `Papers.«arxiv-2608.03254».delta_not_mem_innerAut`,
  `Papers.«arxiv-2608.03254».sigmaH_not_mem_innerAut`.
- `Papers.«arxiv-2608.03254».halfIdem`, `Papers.«arxiv-2608.03254».wSumElem`,
  `Papers.«arxiv-2608.03254».muElement`, `Papers.«arxiv-2608.03254».muElementInv`,
  `Papers.«arxiv-2608.03254».one_sub_halfIdem_mul_wSumElem_sq`,
  `Papers.«arxiv-2608.03254».one_sub_halfIdem_mul_wSumElem_sq_hom`,
  `Papers.«arxiv-2608.03254».muElement_mul_muElementInv`,
  `Papers.«arxiv-2608.03254».muElementInv_mul_muElement`,
  `Papers.«arxiv-2608.03254».muUnitIn`, `Papers.«arxiv-2608.03254».muUnitOfHom`,
  `Papers.«arxiv-2608.03254».commute_single_muElement_of_commute`,
  `Papers.«arxiv-2608.03254».commute_single_bGen_muElement`,
  `Papers.«arxiv-2608.03254».single_cGen_mul_muElement`,
  `Papers.«arxiv-2608.03254».muElementInv_mul_single_cGen_mul_muElement`,
  `Papers.«arxiv-2608.03254».eRatVerbeken`, `Papers.«arxiv-2608.03254».sRatVerbeken`,
  `Papers.«arxiv-2608.03254».halfIntInvTwo`, `Papers.«arxiv-2608.03254».muUnitH`,
  `Papers.«arxiv-2608.03254».muElementInv_mul_single_mul_muElement_H`,
  `Papers.«arxiv-2608.03254».mapDomainRingEquiv_sigmaH_eq_conj_in`,
  `Papers.«arxiv-2608.03254».muH`, `Papers.«arxiv-2608.03254».muHInv`,
  `Papers.«arxiv-2608.03254».muHUnit`, `Papers.«arxiv-2608.03254».isUnit_muH`,
  `Papers.«arxiv-2608.03254».muHInv_mul_single_mul_muH`,
  `Papers.«arxiv-2608.03254».mapDomainRingEquiv_sigmaH_eq_conj`.

## Source correspondence (`arXiv:2608.03254v1`)

- Section 3.1, `\eqref{eq:delta}`: `centralizer_wGen_inf_centralizer_bGen`,
  `delta_not_mem_innerAut`, `sigmaH_not_mem_innerAut`.
- `\eqref{eq:eandmu}`, `\label{lem:mu}`: `halfIdem`, `wSumElem`, `muElement`, `muElementInv`,
  `one_sub_halfIdem_mul_wSumElem_sq`, `muUnitIn`, `muUnitH`, `eRatVerbeken`, `sRatVerbeken`,
  `halfIntInvTwo`, `muH`, `muHInv`, `muHUnit`, `isUnit_muH`, `muHInv_mul_single_mul_muH`,
  `mapDomainRingEquiv_sigmaH_eq_conj_in`, `mapDomainRingEquiv_sigmaH_eq_conj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

open MonoidAlgebra

/-! ### 1. Outerness of `delta` and `sigmaH` (`\eqref{eq:delta}`) -/

private lemma wGen_pow_eq_one_iff (i : Fin 8) : wGen ^ (i : ℕ) = 1 ↔ i = 0 := by
  refine ⟨fun hi ↦ ?_, fun h ↦ by subst h; simp⟩
  have hnf : wNormalFormEquiv (i, 0, 0) = wNormalFormEquiv (0, 0, 0) := by
    simp [wNormalFormEquiv_apply, hi]
  exact congrArg Prod.fst (wNormalFormEquiv.injective hnf)

/-- Dihedral commutation `w ^ t * b = b * (w⁻¹) ^ t` for `t : ℕ`. -/
theorem wGen_pow_mul_bGen (t : ℕ) :
    wGen ^ t * bGen = bGen * (wGen⁻¹) ^ t := by
  have hstep : wGen * bGen = bGen * wGen⁻¹ := by
    calc
      wGen * bGen = (bGen * bGen) * wGen * bGen := by simp
      _ = bGen * (bGen * wGen * bGen) := by group
      _ = bGen * wGen⁻¹ := by rw [bGen_mul_wGen_mul_bGen]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_assoc, hstep, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- Dihedral commutation `w ^ s * b = b * w ^ (-s)` for `s : ℤ`. -/
theorem wGen_zpow_mul_bGen (s : ℤ) :
    wGen ^ s * bGen = bGen * wGen ^ (-s) := by
  cases s with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_neg, wGen_pow_mul_bGen, inv_pow]
  | negSucc n =>
    have h := wGen_pow_mul_bGen (n + 1)
    have hinv : (wGen ^ (n + 1))⁻¹ * bGen = bGen * wGen ^ (n + 1) := by
      calc
        (wGen ^ (n + 1))⁻¹ * bGen
            = (wGen ^ (n + 1))⁻¹ * (bGen * (wGen⁻¹) ^ (n + 1)) * wGen ^ (n + 1) := by
              rw [mul_assoc, inv_pow, inv_mul_cancel_right]
        _ = (wGen ^ (n + 1))⁻¹ * (wGen ^ (n + 1) * bGen) * wGen ^ (n + 1) := by rw [← h]
        _ = bGen * wGen ^ (n + 1) := by group
    rw [Int.negSucc_eq, neg_neg, ← Int.natCast_succ, zpow_natCast, zpow_neg, zpow_natCast]
    exact hinv

/-- Intersection of centralizers `C_W(w) ∩ C_W(b) = ⟨z⟩` in `W`. -/
theorem centralizer_wGen_inf_centralizer_bGen :
    Subgroup.centralizer {wGen} ⊓ Subgroup.centralizer {bGen} = Subgroup.zpowers zGen := by
  apply le_antisymm
  · intro y hy
    obtain ⟨hyw, hyb⟩ := Subgroup.mem_inf.mp hy
    rw [centralizer_wGen, Subgroup.mem_zpowers_iff] at hyw
    rcases hyw with ⟨k, rfl⟩
    have hpow : wGen ^ k = wGen ^ (k % 8).toNat := by
      have hk0 : 0 ≤ k % 8 := Int.emod_nonneg k (by decide)
      conv_lhs => rw [← Int.mul_ediv_add_emod k 8]
      rw [zpow_add, zpow_mul, zpow_ofNat, wGen_pow_eight, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg hk0]
    have hlt : (k % 8).toNat < 8 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 8); omega
    let i : Fin 8 := ⟨(k % 8).toNat, hlt⟩
    have hcomm : (wGen ^ (i : ℕ)) * bGen = bGen * (wGen ^ (i : ℕ)) := by
      simpa [i, ← hpow] using (Subgroup.mem_centralizer_singleton_iff.mp hyb).eq
    rw [wGen_pow_mul_bGen] at hcomm
    have hinv_eq : (wGen⁻¹) ^ (i : ℕ) = wGen ^ (i : ℕ) := mul_left_cancel hcomm
    have h2i : wGen ^ (2 * (i : ℕ)) = 1 := by
      calc
        wGen ^ (2 * (i : ℕ)) = wGen ^ (i : ℕ) * wGen ^ (i : ℕ) := by rw [two_mul, pow_add]
        _ = wGen ^ (i : ℕ) * (wGen⁻¹) ^ (i : ℕ) := by rw [hinv_eq]
        _ = 1 := by rw [inv_pow, mul_inv_cancel]
    have hmod : wGen ^ (2 * (i : ℕ) % 8) = 1 := by
      have hdiv := Nat.div_add_mod (2 * (i : ℕ)) 8
      have h1 : wGen ^ (2 * (i : ℕ)) =
          (wGen ^ 8) ^ (2 * (i : ℕ) / 8) * wGen ^ (2 * (i : ℕ) % 8) := by
        conv_lhs => rw [← hdiv]
        rw [pow_add, pow_mul]
      rw [h1, wGen_pow_eight, one_pow, one_mul] at h2i
      exact h2i
    have h0 : (⟨2 * (i : ℕ) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 :=
      (wGen_pow_eq_one_iff _).mp hmod
    have hmod0 : 2 * (i : ℕ) % 8 = 0 := congrArg Fin.val h0
    have hi04 : (i : ℕ) = 0 ∨ (i : ℕ) = 4 := by omega
    rw [hpow]
    rcases hi04 with h0 | h4
    · rw [show (k % 8).toNat = 0 from h0, pow_zero]
      exact one_mem _
    · rw [show (k % 8).toNat = 4 from h4, wGen_pow_four]
      exact Subgroup.mem_zpowers zGen
  · rw [le_inf_iff, centralizer_wGen, centralizer_bGen, Subgroup.zpowers_le, Subgroup.zpowers_le]
    exact ⟨by rw [← wGen_pow_four]; exact pow_mem (Subgroup.mem_zpowers wGen) 4,
      Subgroup.subset_closure (by simp)⟩

/-- `delta` is not an inner automorphism of `W`. -/
theorem delta_not_mem_innerAut : delta ∉ MulAut.innerAut W := by
  intro h
  obtain ⟨y, hy⟩ := MulAut.mem_innerAut_iff.mp h
  have hyw : y ∈ Subgroup.centralizer {wGen} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hw := congrArg (fun f : MulAut W ↦ f wGen) hy
    rw [MulAut.conj_apply, delta_wGen] at hw
    exact mul_inv_eq_iff_eq_mul.mp hw
  have hyb : y ∈ Subgroup.centralizer {bGen} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hb := congrArg (fun f : MulAut W ↦ f bGen) hy
    rw [MulAut.conj_apply, delta_bGen] at hb
    exact mul_inv_eq_iff_eq_mul.mp hb
  have hyz : y ∈ Subgroup.zpowers zGen :=
    centralizer_wGen_inf_centralizer_bGen ▸ Subgroup.mem_inf.mpr ⟨hyw, hyb⟩
  have hzc : y * cGen * y⁻¹ = cGen := by
    have hmem : y ∈ Subgroup.center W := (Subgroup.zpowers_le.mpr zGen_mem_center) hyz
    rw [← Subgroup.mem_center_iff.mp hmem cGen, mul_inv_cancel_right]
  have hdc := congrArg (fun f : MulAut W ↦ f cGen) hy
  rw [MulAut.conj_apply, hzc, delta_cGen] at hdc
  have h1 : 1 * cGen = zGen * cGen := by simpa using hdc
  exact zGen_ne_one (mul_right_cancel h1).symm

/-- `sigmaH r` is not an inner automorphism of `HGroup r`. -/
theorem sigmaH_not_mem_innerAut (r : ℕ) : sigmaH r ∉ MulAut.innerAut (HGroup r) := by
  intro h
  obtain ⟨g, hg⟩ := MulAut.mem_innerAut_iff.mp h
  apply delta_not_mem_innerAut
  rw [MulAut.mem_innerAut_iff]
  refine ⟨hToWHom r g, ?_⟩
  apply MulEquiv.ext; intro y
  obtain ⟨x, rfl⟩ := hToWHom_surjective r y
  have hx := congrArg (hToWHom r) (congrArg (fun f : MulAut (HGroup r) ↦ f x) hg)
  rw [MulAut.conj_apply, hToWHom_sigmaH, map_mul, map_mul, map_inv] at hx
  exact hx

/-! ### 2. Rational idempotent `e` and unit `μ` (`\eqref{eq:eandmu}`, `\label{lem:mu}`) -/

/-- Central idempotent `(1 + z) / 2` in `MonoidAlgebra R X` when `2` is invertible in `R`. -/
noncomputable def halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (z : X) : MonoidAlgebra R X :=
  (⅟(2 : R)) • (1 + single z 1)

/-- Definitional formula for `halfIdem`. -/
theorem halfIdem_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (z : X) :
    halfIdem R z = (⅟(2 : R)) • (1 + single z 1) := by rfl

/-- Symmetric element `w + w⁻¹` in `MonoidAlgebra R X`. -/
noncomputable def wSumElem (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    MonoidAlgebra R X :=
  single w 1 + single w⁻¹ 1

/-- Definitional formula for `wSumElem`. -/
theorem wSumElem_def (R : Type*) [CommRing R] {X : Type*} [Group X] (w : X) :
    wSumElem R w = single w 1 + single w⁻¹ 1 := by rfl

/-- Element `μ = e + (1 - e)(w + w⁻¹)` in `MonoidAlgebra R X`. -/
noncomputable def muElement (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) : MonoidAlgebra R X :=
  halfIdem R (w ^ 4) + (1 - halfIdem R (w ^ 4)) * wSumElem R w

/-- Definitional formula for `muElement`. -/
theorem muElement_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) :
    muElement R w = halfIdem R (w ^ 4) + (1 - halfIdem R (w ^ 4)) * wSumElem R w := by rfl

/-- Inverse element `μ⁻¹ = e + (1/2)(1 - e)(w + w⁻¹)` in `MonoidAlgebra R X`. -/
noncomputable def muElementInv (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) : MonoidAlgebra R X :=
  halfIdem R (w ^ 4) + (⅟(2 : R)) • ((1 - halfIdem R (w ^ 4)) * wSumElem R w)

/-- Definitional formula for `muElementInv`. -/
theorem muElementInv_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) :
    muElementInv R w =
      halfIdem R (w ^ 4) + (⅟(2 : R)) • ((1 - halfIdem R (w ^ 4)) * wSumElem R w) := by rfl

private lemma commute_single_of_commute (R : Type*) [CommRing R] {X : Type*} [Group X]
    {a b : X} (hab : Commute a b) :
    Commute (single a (1 : R)) (single b (1 : R)) := by
  rw [commute_iff_eq, single_mul_single, single_mul_single, hab.eq, mul_comm (1 : R)]

private lemma two_smul_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (z : X) :
    (2 : R) • halfIdem R z = 1 + single z 1 := by
  rw [halfIdem_def, smul_smul, mul_invOf_self, one_smul]

private lemma single_mul_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    single z (1 : R) * halfIdem R z = halfIdem R z := by
  rw [halfIdem_def, mul_smul_comm, mul_add, mul_one, single_mul_single, one_mul, ← sq, hz,
    ← MonoidAlgebra.one_def, add_comm]

private lemma halfIdem_mul_single (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    halfIdem R z * single z (1 : R) = halfIdem R z := by
  have hcomm : Commute (single z (1 : R)) (halfIdem R z) := by
    rw [halfIdem_def]
    exact ((Commute.one_right _).add_right
      (commute_single_of_commute R (Commute.refl z))).smul_right (⅟(2 : R))
  rw [← hcomm.eq, single_mul_halfIdem R hz]

private lemma halfIdem_mul_self (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    halfIdem R z * halfIdem R z = halfIdem R z := by
  calc
    halfIdem R z * halfIdem R z = (⅟(2 : R)) • ((1 + single z 1) * halfIdem R z) := by
      nth_rw 1 [halfIdem_def]; rw [smul_mul_assoc]
    _ = (⅟(2 : R)) • (halfIdem R z + halfIdem R z) := by
      rw [add_mul, one_mul, single_mul_halfIdem R hz]
    _ = (⅟(2 : R)) • ((2 : R) • halfIdem R z) := by rw [← two_smul R]
    _ = halfIdem R z := by rw [smul_smul, invOf_mul_self, one_smul]

private lemma one_sub_halfIdem_mul_self (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    (1 - halfIdem R z) * (1 - halfIdem R z) = 1 - halfIdem R z := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, halfIdem_mul_self R hz, sub_self,
    sub_zero]

private lemma halfIdem_mul_one_sub (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    halfIdem R z * (1 - halfIdem R z) = 0 := by
  rw [mul_sub, mul_one, halfIdem_mul_self R hz, sub_self]

private lemma one_sub_halfIdem_mul_halfIdem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    (1 - halfIdem R z) * halfIdem R z = 0 := by
  rw [sub_mul, one_mul, halfIdem_mul_self R hz, sub_self]

private lemma one_sub_halfIdem_mul_one_add_single (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    (1 - halfIdem R z) * (1 + single z (1 : R)) = 0 := by
  rw [← two_smul_halfIdem R z, mul_smul_comm, one_sub_halfIdem_mul_halfIdem R hz, smul_zero]

private lemma one_sub_halfIdem_mul_single (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {z : X} (hz : z ^ 2 = 1) :
    (1 - halfIdem R z) * single z (1 : R) = -(1 - halfIdem R z) := by
  rw [sub_mul, one_mul, halfIdem_mul_single R hz]
  have h2 : halfIdem R z + halfIdem R z = 1 + single z (1 : R) := by
    rw [← two_smul R, two_smul_halfIdem]
  calc
    single z (1 : R) - halfIdem R z
        = (1 + single z (1 : R)) - 1 - halfIdem R z := by abel
    _ = (halfIdem R z + halfIdem R z) - 1 - halfIdem R z := by rw [h2]
    _ = -(1 - halfIdem R z) := by abel

private lemma commute_halfIdem_wSumElem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) :
    Commute (halfIdem R (w ^ 4)) (wSumElem R w) := by
  have hwz : Commute (w ^ 4) w := Commute.pow_left (Commute.refl w) 4
  rw [halfIdem_def, wSumElem_def]
  exact ((Commute.one_left _).add_left
    ((commute_single_of_commute R hwz).add_right
      (commute_single_of_commute R hwz.inv_right))).smul_left (⅟(2 : R))

private lemma commute_one_sub_halfIdem_wSumElem (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (w : X) :
    Commute (1 - halfIdem R (w ^ 4)) (wSumElem R w) :=
  (Commute.one_left _).sub_left (commute_halfIdem_wSumElem R w)

/-- On the `(1 - e)`-component, `(1 - e)(w + w⁻¹)^2 = 2(1 - e)` whenever `w ^ 8 = 1`. -/
theorem one_sub_halfIdem_mul_wSumElem_sq (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {w : X} (hw8 : w ^ 8 = 1) :
    (1 - halfIdem R (w ^ 4)) * wSumElem R w ^ 2 = (2 : R) • (1 - halfIdem R (w ^ 4)) := by
  have hz2 : (w ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hw8
  have hwinv2 : w⁻¹ ^ 2 = w ^ 4 * w ^ 2 := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      w ^ 2 * (w ^ 4 * w ^ 2) = w ^ (2 + (4 + 2)) := by rw [← pow_add, ← pow_add]
      _ = 1 := hw8
  have hs2 : wSumElem R w ^ 2 = (2 : R) • (1 : MonoidAlgebra R X) +
      (1 + single (w ^ 4) (1 : R)) * single (w ^ 2) (1 : R) := by
    rw [sq, wSumElem_def, add_mul, mul_add, mul_add, single_mul_single, single_mul_single,
      single_mul_single, single_mul_single, one_mul, mul_inv_cancel, inv_mul_cancel, ← sq w,
      ← sq w⁻¹, hwinv2, ← MonoidAlgebra.one_def, add_mul, one_mul, single_mul_single, one_mul,
      ← add_assoc, add_right_comm _ 1 1, two_smul R (1 : MonoidAlgebra R X)]
    abel
  rw [hs2, mul_add, ← mul_assoc, one_sub_halfIdem_mul_one_add_single R hz2, zero_mul, add_zero,
    mul_smul_comm, mul_one]

/-- Homomorphism form of `(1 - e) s^2 = 2 (1 - e)` along `f : W →* X`. -/
theorem one_sub_halfIdem_mul_wSumElem_sq_hom (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    (1 - halfIdem R (f zGen)) * wSumElem R (f wGen) ^ 2 =
      (2 : R) • (1 - halfIdem R (f zGen)) := by
  rw [← wGen_pow_four, map_pow]
  exact one_sub_halfIdem_mul_wSumElem_sq R (by rw [← map_pow, wGen_pow_eight, map_one])

private lemma one_sub_mul_wSumElem_sq_assoc (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {w : X} (hw8 : w ^ 8 = 1) :
    ((1 - halfIdem R (w ^ 4)) * wSumElem R w) *
        ((1 - halfIdem R (w ^ 4)) * wSumElem R w) = (2 : R) • (1 - halfIdem R (w ^ 4)) := by
  have hz2 : (w ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hw8
  have hcomm := commute_one_sub_halfIdem_wSumElem R w
  calc
    ((1 - halfIdem R (w ^ 4)) * wSumElem R w) *
        ((1 - halfIdem R (w ^ 4)) * wSumElem R w)
        = (1 - halfIdem R (w ^ 4)) * ((wSumElem R w * (1 - halfIdem R (w ^ 4))) *
            wSumElem R w) := by simp only [mul_assoc]
    _ = ((1 - halfIdem R (w ^ 4)) * (1 - halfIdem R (w ^ 4))) *
          (wSumElem R w * wSumElem R w) := by
        rw [hcomm.symm.eq]; simp only [mul_assoc]
    _ = (1 - halfIdem R (w ^ 4)) * wSumElem R w ^ 2 := by
        rw [one_sub_halfIdem_mul_self R hz2, ← sq]
    _ = (2 : R) • (1 - halfIdem R (w ^ 4)) := one_sub_halfIdem_mul_wSumElem_sq R hw8

/-- `muElement R w * muElementInv R w = 1` whenever `w ^ 8 = 1`. -/
theorem muElement_mul_muElementInv (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {w : X} (hw8 : w ^ 8 = 1) :
    muElement R w * muElementInv R w = 1 := by
  have hz2 : (w ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hw8
  have hcomm := commute_one_sub_halfIdem_wSumElem R w
  have hzero : (1 - halfIdem R (w ^ 4)) * wSumElem R w * halfIdem R (w ^ 4) = 0 := by
    rw [hcomm.eq, mul_assoc, one_sub_halfIdem_mul_halfIdem R hz2, mul_zero]
  rw [muElement_def, muElementInv_def, add_mul, mul_add, mul_add]
  rw [halfIdem_mul_self R hz2, mul_smul_comm, ← mul_assoc (halfIdem R _),
    halfIdem_mul_one_sub R hz2, zero_mul, smul_zero, add_zero]
  rw [hzero, zero_add]
  rw [mul_smul_comm, one_sub_mul_wSumElem_sq_assoc R hw8, smul_smul, invOf_mul_self, one_smul,
    add_sub_cancel]

/-- `muElementInv R w * muElement R w = 1` whenever `w ^ 8 = 1`. -/
theorem muElementInv_mul_muElement (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {w : X} (hw8 : w ^ 8 = 1) :
    muElementInv R w * muElement R w = 1 := by
  have hz2 : (w ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hw8
  have hcomm := commute_one_sub_halfIdem_wSumElem R w
  have hzero : (1 - halfIdem R (w ^ 4)) * wSumElem R w * halfIdem R (w ^ 4) = 0 := by
    rw [hcomm.eq, mul_assoc, one_sub_halfIdem_mul_halfIdem R hz2, mul_zero]
  rw [muElementInv_def, muElement_def, add_mul, mul_add, mul_add]
  rw [halfIdem_mul_self R hz2, ← mul_assoc (halfIdem R _),
    halfIdem_mul_one_sub R hz2, zero_mul, add_zero]
  rw [smul_mul_assoc, hzero, smul_zero, zero_add]
  rw [smul_mul_assoc, one_sub_mul_wSumElem_sq_assoc R hw8, smul_smul, invOf_mul_self, one_smul,
    add_sub_cancel]

/-- Unit `μ` in `MonoidAlgebra R X` associated to a group homomorphism `f : W →* X`. -/
noncomputable def muUnitIn (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) : (MonoidAlgebra R X)ˣ where
  val := muElement R (f wGen)
  inv := muElementInv R (f wGen)
  val_inv := muElement_mul_muElementInv R (by rw [← map_pow, wGen_pow_eight, map_one])
  inv_val := muElementInv_mul_muElement R (by rw [← map_pow, wGen_pow_eight, map_one])

/-- Definitional formula for `muUnitIn`. -/
theorem muUnitIn_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    (muUnitIn R f : MonoidAlgebra R X) = muElement R (f wGen) := by rfl

@[simp, grind =] theorem coe_muUnitIn (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    (muUnitIn R f : MonoidAlgebra R X) = muElement R (f wGen) := by rfl

@[simp, grind =] theorem coe_inv_muUnitIn (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    (↑(muUnitIn R f)⁻¹ : MonoidAlgebra R X) = muElementInv R (f wGen) := by rfl

/-- Alias for `muUnitIn`. -/
noncomputable def muUnitOfHom (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) : (MonoidAlgebra R X)ˣ :=
  muUnitIn R f

/-- Definitional formula for `muUnitOfHom`. -/
theorem muUnitOfHom_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    muUnitOfHom R f = muUnitIn R f := by rfl

/-- Any element `q : X` commuting with `w` commutes with `muElement R w`. -/
theorem commute_single_muElement_of_commute (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] {w q : X} (hq : Commute q w) :
    Commute (single q (1 : R)) (muElement R w) := by
  have hqz : Commute (single q (1 : R)) (halfIdem R (w ^ 4)) := by
    rw [halfIdem_def]
    exact ((Commute.one_right _).add_right
      (commute_single_of_commute R (hq.pow_right 4))).smul_right (⅟(2 : R))
  have hqs : Commute (single q (1 : R)) (wSumElem R w) := by
    rw [wSumElem_def]
    exact (commute_single_of_commute R hq).add_right (commute_single_of_commute R hq.inv_right)
  rw [muElement_def]
  exact hqz.add_right (((Commute.one_right _).sub_right hqz).mul_right hqs)

/-- `f bGen` commutes with `muElement R (f wGen)` for any `f : W →* X`. -/
theorem commute_single_bGen_muElement (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    Commute (single (f bGen) (1 : R)) (muElement R (f wGen)) := by
  have hbz : bGen * wGen ^ 4 = wGen ^ 4 * bGen := by
    rw [wGen_pow_four]; exact Subgroup.mem_center_iff.mp zGen_mem_center bGen
  have hbw : bGen * wGen = wGen⁻¹ * bGen := by
    calc
      bGen * wGen = (bGen * wGen * bGen) * bGen := by rw [mul_assoc, bGen_mul_bGen, mul_one]
      _ = wGen⁻¹ * bGen := by rw [bGen_mul_wGen_mul_bGen]
  have hbwinv : bGen * wGen⁻¹ = wGen * bGen := by
    have h := (wGen_pow_mul_bGen 1).symm
    simpa using h
  have hce : Commute (single (f bGen) (1 : R)) (halfIdem R (f wGen ^ 4)) := by
    rw [halfIdem_def, ← map_pow]
    exact ((Commute.one_right _).add_right
      (commute_single_of_commute R
        (by simp only [commute_iff_eq, ← map_mul, hbz]))).smul_right (⅟(2 : R))
  have hcs : Commute (single (f bGen) (1 : R)) (wSumElem R (f wGen)) := by
    rw [commute_iff_eq, wSumElem_def, mul_add, add_mul]
    simp only [single_mul_single, one_mul, ← map_inv, ← map_mul, hbw, hbwinv, add_comm]
  rw [muElement_def]
  exact hce.add_right (((Commute.one_right _).sub_right hce).mul_right hcs)

/-- `single (f cGen) 1 * muElement R (f wGen)` equals
`muElement R (f wGen) * single (f (zGen * cGen)) 1`. -/
theorem single_cGen_mul_muElement (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    single (f cGen) (1 : R) * muElement R (f wGen) =
      muElement R (f wGen) * single (f (zGen * cGen)) (1 : R) := by
  have hcz : Commute cGen (wGen ^ 4) := by
    rw [wGen_pow_four]; exact Subgroup.mem_center_iff.mp zGen_mem_center cGen
  have hcw : cGen * wGen = wGen ^ 4 * wGen * cGen := by
    calc
      cGen * wGen = (cGen * wGen * cGen) * cGen := by rw [mul_assoc, cGen_mul_cGen, mul_one]
      _ = wGen ^ 5 * cGen := by rw [cGen_mul_wGen_mul_cGen]
      _ = wGen ^ 4 * wGen * cGen := by rw [pow_succ]
  have hcwinv : cGen * wGen⁻¹ = wGen ^ 4 * wGen⁻¹ * cGen := by
    have hw5 : wGen ^ 5 * (wGen ^ 4 * wGen⁻¹) = 1 := by
      calc
        wGen ^ 5 * (wGen ^ 4 * wGen⁻¹) = wGen ^ 8 * (wGen * wGen⁻¹) := by group
        _ = 1 := by rw [wGen_pow_eight, mul_inv_cancel, mul_one]
    have hw5inv : (wGen ^ 5)⁻¹ = wGen ^ 4 * wGen⁻¹ := inv_eq_of_mul_eq_one_right hw5
    calc
      cGen * wGen⁻¹ = (cGen * wGen⁻¹ * cGen) * cGen := by rw [mul_assoc, cGen_mul_cGen, mul_one]
      _ = (cGen * wGen * cGen)⁻¹ * cGen := by
        rw [mul_inv_rev, mul_inv_rev, cGen_inv]; group
      _ = (wGen ^ 5)⁻¹ * cGen := by rw [cGen_mul_wGen_mul_cGen]
      _ = wGen ^ 4 * wGen⁻¹ * cGen := by rw [hw5inv]
  have hz2 : (f wGen ^ 4) ^ 2 = 1 := by rw [← pow_mul, ← map_pow, wGen_pow_eight, map_one]
  have hce : Commute (single (f cGen) (1 : R)) (halfIdem R (f wGen ^ 4)) := by
    rw [halfIdem_def, ← map_pow]
    exact ((Commute.one_right _).add_right
      (commute_single_of_commute R (hcz.map f))).smul_right (⅟(2 : R))
  have hcs : single (f cGen) (1 : R) * wSumElem R (f wGen) =
      single (f wGen ^ 4) (1 : R) * wSumElem R (f wGen) * single (f cGen) (1 : R) := by
    rw [wSumElem_def, mul_add, mul_add, add_mul]
    simp only [single_mul_single, one_mul, ← map_inv, ← map_pow, ← map_mul, hcw, hcwinv]
  have hez : halfIdem R (f wGen ^ 4) * single (f wGen ^ 4) (1 : R) = halfIdem R (f wGen ^ 4) :=
    halfIdem_mul_single R hz2
  have h1ez : (1 - halfIdem R (f wGen ^ 4)) * single (f wGen ^ 4) (1 : R) =
      -(1 - halfIdem R (f wGen ^ 4)) :=
    one_sub_halfIdem_mul_single R hz2
  have hcomm_z_s : Commute (single (f wGen ^ 4) (1 : R)) (wSumElem R (f wGen)) := by
    rw [wSumElem_def]
    exact (commute_single_of_commute R (Commute.pow_left (Commute.refl _) 4)).add_right
      (commute_single_of_commute R (Commute.pow_left (Commute.refl _) 4).inv_right)
  calc
    single (f cGen) (1 : R) * muElement R (f wGen)
        = single (f cGen) (1 : R) * halfIdem R (f wGen ^ 4) +
            (single (f cGen) (1 : R) * (1 - halfIdem R (f wGen ^ 4))) *
              wSumElem R (f wGen) := by
          rw [muElement_def, mul_add, ← mul_assoc]
    _ = halfIdem R (f wGen ^ 4) * single (f cGen) (1 : R) +
          (1 - halfIdem R (f wGen ^ 4)) *
            (single (f cGen) (1 : R) * wSumElem R (f wGen)) := by
          rw [hce.eq, ((Commute.one_right _).sub_right hce).eq, mul_assoc]
    _ = halfIdem R (f wGen ^ 4) * single (f cGen) (1 : R) +
          ((1 - halfIdem R (f wGen ^ 4)) * single (f wGen ^ 4) (1 : R)) *
            wSumElem R (f wGen) * single (f cGen) (1 : R) := by
          rw [hcs]; simp only [mul_assoc]
    _ = (halfIdem R (f wGen ^ 4) - (1 - halfIdem R (f wGen ^ 4)) * wSumElem R (f wGen)) *
          single (f cGen) (1 : R) := by
          rw [h1ez, neg_mul, neg_mul, ← sub_eq_add_neg]; simp only [sub_mul]
    _ = (halfIdem R (f wGen ^ 4) * single (f wGen ^ 4) (1 : R) +
          (1 - halfIdem R (f wGen ^ 4)) * single (f wGen ^ 4) (1 : R) * wSumElem R (f wGen)) *
          single (f cGen) (1 : R) := by
          rw [hez, h1ez, neg_mul, ← sub_eq_add_neg]
    _ = muElement R (f wGen) * (single (f wGen ^ 4) (1 : R) * single (f cGen) (1 : R)) := by
          rw [muElement_def, add_mul, mul_assoc (1 - halfIdem R _),
            hcomm_z_s.eq, ← mul_assoc (1 - halfIdem R _), mul_assoc, mul_assoc, ← add_mul]
    _ = muElement R (f wGen) * single (f (zGen * cGen)) (1 : R) := by
          rw [single_mul_single, one_mul, ← map_pow, wGen_pow_four, ← map_mul]

/-- Conjugation by `muUnitIn R f` sends `f cGen` to `f (delta cGen)`. -/
theorem muElementInv_mul_single_cGen_mul_muElement (R : Type*) [CommRing R] [Invertible (2 : R)]
    {X : Type*} [Group X] (f : W →* X) :
    muElementInv R (f wGen) * single (f cGen) (1 : R) * muElement R (f wGen) =
      single (f (delta cGen)) (1 : R) := by
  have hw8 : f wGen ^ 8 = 1 := by rw [← map_pow, wGen_pow_eight, map_one]
  rw [mul_assoc, single_cGen_mul_muElement R f, ← mul_assoc,
    muElementInv_mul_muElement R hw8, one_mul, delta_cGen]

private lemma muElementInv_mul_single_mul_muElement_of_commute (R : Type*) [CommRing R]
    [Invertible (2 : R)] {X : Type*} [Group X] {w q : X} (hw8 : w ^ 8 = 1) (hq : Commute q w) :
    muElementInv R w * single q (1 : R) * muElement R w = single q (1 : R) := by
  rw [mul_assoc, (commute_single_muElement_of_commute R hq).eq, ← mul_assoc,
    muElementInv_mul_muElement R hw8, one_mul]

/-- Rational idempotent `e = (1 + z) / 2` in `ℚ[G_r]`. -/
noncomputable def eRatVerbeken (r : ℕ) : MonoidAlgebra ℚ (VerbekenGroup r) :=
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  halfIdem ℚ (zElem r)

/-- Definitional formula for `eRatVerbeken`. -/
theorem eRatVerbeken_def (r : ℕ) :
    eRatVerbeken r = @halfIdem ℚ _ (invertibleOfNonzero (by norm_num)) _ _ (zElem r) := by rfl

/-- Symmetric element `s = w + w⁻¹` in `ℚ[G_r]`. -/
noncomputable def sRatVerbeken (r : ℕ) : MonoidAlgebra ℚ (VerbekenGroup r) :=
  wSumElem ℚ (wElem r)

/-- Definitional formula for `sRatVerbeken`. -/
theorem sRatVerbeken_def (r : ℕ) : sRatVerbeken r = wSumElem ℚ (wElem r) := by rfl

/-- Explicit witness `Invertible (2 : Localization.Away (2 : ℤ))` (non-instance). -/
@[instance_reducible]
noncomputable def halfIntInvTwo : Invertible (2 : Localization.Away (2 : ℤ)) where
  invOf := IsLocalization.Away.invSelf (2 : ℤ)
  invOf_mul_self := by
    have h2 : algebraMap ℤ (Localization.Away (2 : ℤ)) (2 : ℤ) = 2 := map_ofNat _ 2
    rw [mul_comm, ← h2]
    exact IsLocalization.Away.mul_invSelf (2 : ℤ)
  mul_invOf_self := by
    have h2 : algebraMap ℤ (Localization.Away (2 : ℤ)) (2 : ℤ) = 2 := map_ofNat _ 2
    rw [← h2]
    exact IsLocalization.Away.mul_invSelf (2 : ℤ)

/-- Generic unit `μ ∈ (R[H])ˣ` over any commutative ring `R` with `Invertible (2 : R)`. -/
noncomputable def muUnitH (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    (MonoidAlgebra R (HGroup r))ˣ :=
  muUnitIn R (SemidirectProduct.inr : W →* HGroup r)

/-- Definitional formula for `muUnitH`. -/
theorem muUnitH_def (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    muUnitH R r = muUnitIn R (SemidirectProduct.inr : W →* HGroup r) := by rfl

@[simp, grind =] theorem coe_muUnitH (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    (muUnitH R r : MonoidAlgebra R (HGroup r)) =
      muElement R (SemidirectProduct.inr wGen) := by rfl

@[simp, grind =] theorem coe_inv_muUnitH (R : Type*) [CommRing R]
    [Invertible (2 : R)] (r : ℕ) :
    (↑(muUnitH R r)⁻¹ : MonoidAlgebra R (HGroup r)) =
      muElementInv R (SemidirectProduct.inr wGen) := by
  rfl

/-- Conjugation by `μ` in `R[H]` implements `sigmaH r` on every group element `x : HGroup r`. -/
theorem muElementInv_mul_single_mul_muElement_H (R : Type*) [CommRing R] [Invertible (2 : R)]
    (r : ℕ) (x : HGroup r) :
    muElementInv R (SemidirectProduct.inr wGen) * single x (1 : R) *
        muElement R (SemidirectProduct.inr wGen) =
      single (sigmaH r x) (1 : R) := by
  let f : W →* HGroup r := SemidirectProduct.inr
  let u : (MonoidAlgebra R (HGroup r))ˣ := muUnitH R r
  have hu_conj (g : HGroup r) :
      muElementInv R (f wGen) * single g (1 : R) * muElement R (f wGen) =
        (↑u⁻¹ : MonoidAlgebra R (HGroup r)) * single g 1 *
          (u : MonoidAlgebra R (HGroup r)) := rfl
  have hconj_mul (a b : HGroup r) :
      muElementInv R (f wGen) * single (a * b) (1 : R) * muElement R (f wGen) =
        (muElementInv R (f wGen) * single a (1 : R) * muElement R (f wGen)) *
          (muElementInv R (f wGen) * single b (1 : R) * muElement R (f wGen)) := by
    have hsb : single (a * b) (1 : R) = single a 1 * single b 1 := by
      rw [single_mul_single, one_mul]
    rw [hu_conj, hu_conj, hu_conj, hsb]
    calc
      (↑u⁻¹ : MonoidAlgebra R (HGroup r)) * (single a 1 * single b 1) * (u : MonoidAlgebra R _)
          = (↑u⁻¹ : MonoidAlgebra R _) * single a 1 * ((u : MonoidAlgebra R _) *
              (↑u⁻¹ : MonoidAlgebra R _)) * single b 1 * (u : MonoidAlgebra R _) := by
            rw [u.mul_inv, mul_one]; simp only [mul_assoc]
      _ = ((↑u⁻¹ : MonoidAlgebra R _) * single a 1 * (u : MonoidAlgebra R _)) *
            ((↑u⁻¹ : MonoidAlgebra R _) * single b 1 * (u : MonoidAlgebra R _)) := by
            simp only [mul_assoc]
  have hconj_pow (g : HGroup r) (k : ℕ)
      (hg : muElementInv R (f wGen) * single g (1 : R) * muElement R (f wGen) =
        single (sigmaH r g) (1 : R)) :
      muElementInv R (f wGen) * single (g ^ k) (1 : R) * muElement R (f wGen) =
        single (sigmaH r (g ^ k)) (1 : R) := by
    induction k with
    | zero =>
      simp only [pow_zero, map_one, ← MonoidAlgebra.one_def, mul_one]
      exact muElementInv_mul_muElement R (by rw [← map_pow, wGen_pow_eight, map_one])
    | succ k ih =>
      rw [pow_succ, hconj_mul, ih, hg, single_mul_single, one_mul, map_mul, map_pow]
  have hw8 : f wGen ^ 8 = 1 := by rw [← map_pow, wGen_pow_eight, map_one]
  have hq (q : QGroup r) :
      muElementInv R (f wGen) * single (SemidirectProduct.inl q) (1 : R) *
          muElement R (f wGen) =
        single (sigmaH r (SemidirectProduct.inl q)) (1 : R) := by
    have hcomm : Commute (SemidirectProduct.inl q : HGroup r) (f wGen) := by
      rw [commute_iff_eq]; ext <;> simp [f]
    rw [muElementInv_mul_single_mul_muElement_of_commute R hw8 hcomm]
    congr 1; ext <;> simp
  have hw :
      muElementInv R (f wGen) * single (f wGen) (1 : R) * muElement R (f wGen) =
        single (sigmaH r (f wGen)) (1 : R) := by
    rw [muElementInv_mul_single_mul_muElement_of_commute R hw8 (Commute.refl _)]
    congr 1; ext <;> simp [f]
  have hb :
      muElementInv R (f wGen) * single (f bGen) (1 : R) * muElement R (f wGen) =
        single (sigmaH r (f bGen)) (1 : R) := by
    rw [mul_assoc, (commute_single_bGen_muElement R f).eq, ← mul_assoc,
      muElementInv_mul_muElement R hw8, one_mul]
    congr 1; ext <;> simp [f]
  have hc :
      muElementInv R (f wGen) * single (f cGen) (1 : R) * muElement R (f wGen) =
        single (sigmaH r (f cGen)) (1 : R) := by
    rw [muElementInv_mul_single_cGen_mul_muElement R f]
    congr 1; ext <;> simp [f]
  obtain ⟨i, j, k, hy⟩ := exists_wNormalForm x.right
  have hx : x = SemidirectProduct.inl x.left *
      (f wGen ^ (i : ℕ) * f bGen ^ (j : ℕ) * f cGen ^ (k : ℕ)) := by
    calc
      x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right :=
        (SemidirectProduct.inl_left_mul_inr_right x).symm
      _ = SemidirectProduct.inl x.left *
            (f wGen ^ (i : ℕ) * f bGen ^ (j : ℕ) * f cGen ^ (k : ℕ)) := by
        rw [hy]; simp [f]
  rw [hx, hconj_mul, hconj_mul, hconj_mul, hq, hconj_pow _ _ hw, hconj_pow _ _ hb,
    hconj_pow _ _ hc, single_mul_single, single_mul_single, single_mul_single, one_mul, one_mul,
    one_mul, ← map_mul, ← map_mul, ← map_mul]

/-- Over any commutative ring `R` with `Invertible (2 : R)`, `mapDomainRingEquiv R (sigmaH r)`
equals `(RingEquiv.conj (muUnitH R r)).symm`. -/
theorem mapDomainRingEquiv_sigmaH_eq_conj_in (R : Type*) [CommRing R] [Invertible (2 : R)]
    (r : ℕ) :
    mapDomainRingEquiv R (sigmaH r) = (RingEquiv.conj (muUnitH R r)).symm := by
  refine RingEquiv.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g c =>
    have hsg : single g c = (c • (1 : MonoidAlgebra R (HGroup r))) * single g 1 := by
      rw [smul_mul_assoc, one_mul, smul_single, smul_eq_mul, mul_one]
    have hc_conj :
        (RingEquiv.conj (muUnitH R r)).symm (c • (1 : MonoidAlgebra R (HGroup r))) =
          c • 1 := by
      rw [RingEquiv.conj_symm_apply, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul]
    rw [mapDomainRingEquiv_single, hsg, map_mul, hc_conj, RingEquiv.conj_symm_apply,
      coe_inv_muUnitH, coe_muUnitH, muElementInv_mul_single_mul_muElement_H, smul_mul_assoc,
      one_mul, smul_single, smul_eq_mul, mul_one]

/-- Element `μ ∈ ℤ[1/2][H]`. -/
noncomputable def muH (r : ℕ) : MonoidAlgebra (Localization.Away (2 : ℤ)) (HGroup r) :=
  let _ : Invertible (2 : Localization.Away (2 : ℤ)) := halfIntInvTwo
  muElement (Localization.Away (2 : ℤ)) (SemidirectProduct.inr wGen)

/-- Definitional formula for `muH`. -/
theorem muH_def (r : ℕ) :
    muH r = @muElement (Localization.Away (2 : ℤ)) _ halfIntInvTwo (HGroup r) _
      (SemidirectProduct.inr wGen) := by rfl

/-- Explicit inverse `μ⁻¹ ∈ ℤ[1/2][H]`. -/
noncomputable def muHInv (r : ℕ) : MonoidAlgebra (Localization.Away (2 : ℤ)) (HGroup r) :=
  let _ : Invertible (2 : Localization.Away (2 : ℤ)) := halfIntInvTwo
  muElementInv (Localization.Away (2 : ℤ)) (SemidirectProduct.inr wGen)

/-- Definitional formula for `muHInv`. -/
theorem muHInv_def (r : ℕ) :
    muHInv r = @muElementInv (Localization.Away (2 : ℤ)) _ halfIntInvTwo (HGroup r) _
      (SemidirectProduct.inr wGen) := by rfl

/-- Unit `μ ∈ (ℤ[1/2][H])ˣ`. -/
noncomputable def muHUnit (r : ℕ) : (MonoidAlgebra (Localization.Away (2 : ℤ)) (HGroup r))ˣ :=
  let _ : Invertible (2 : Localization.Away (2 : ℤ)) := halfIntInvTwo
  muUnitH (Localization.Away (2 : ℤ)) r

/-- Definitional formula for `muHUnit`. -/
theorem muHUnit_def (r : ℕ) :
    muHUnit r = @muUnitH (Localization.Away (2 : ℤ)) _ halfIntInvTwo r := by rfl

@[simp, grind =] theorem coe_muHUnit (r : ℕ) :
    (muHUnit r : MonoidAlgebra (Localization.Away (2 : ℤ)) (HGroup r)) = muH r := by rfl

@[simp, grind =] theorem coe_inv_muHUnit (r : ℕ) :
    (↑(muHUnit r)⁻¹ : MonoidAlgebra (Localization.Away (2 : ℤ)) (HGroup r)) =
      muHInv r := by rfl

/-- `muH r` is a unit in `ℤ[1/2][H]`. -/
theorem isUnit_muH (r : ℕ) : IsUnit (muH r) := ⟨muHUnit r, rfl⟩

/-- `muHInv r * single x 1 * muH r = single (sigmaH r x) 1` for every `x : HGroup r`. -/
theorem muHInv_mul_single_mul_muH (r : ℕ) (x : HGroup r) :
    muHInv r * single x 1 * muH r = single (sigmaH r x) 1 := by
  let _ : Invertible (2 : Localization.Away (2 : ℤ)) := halfIntInvTwo
  exact muElementInv_mul_single_mul_muElement_H (Localization.Away (2 : ℤ)) r x

/-- On `ℤ[1/2][H]`, the linear extension of `sigmaH r` is conjugation by `muHUnit r`. -/
theorem mapDomainRingEquiv_sigmaH_eq_conj (r : ℕ) :
    mapDomainRingEquiv (Localization.Away (2 : ℤ)) (sigmaH r) =
      (RingEquiv.conj (muHUnit r)).symm := by
  let _ : Invertible (2 : Localization.Away (2 : ℤ)) := halfIntInvTwo
  exact mapDomainRingEquiv_sigmaH_eq_conj_in (Localization.Away (2 : ℤ)) r

end Papers.arxiv_2608_03254
