module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_27846.IndexTwo
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Index-2 Table Family Evaluations for `arXiv:2610.27846`

Computes `Nat.card`, `NoCyclicSylowInCenter`, and exact `Group.normalizedElementOrderSum` ($\psi'$)
for the index-$2$-cyclic Table 1 and Table 2 families of Pálfy--Simonyi (`arXiv:2610.27846`):
split metacyclic groups $C_m \rtimes C_{2^a}$, $C_{2^{a-1}} \times D_6$, $C_3 \rtimes M_{2^a}$,
$C_m \rtimes Q_8$, general dihedral groups $D_{2m}$, $D_{20}$, and $D_{24}$.

## Main declarations

* `Papers.arxiv_2610_27846.split_nat_card`,
  `Papers.arxiv_2610_27846.split_noCyclicSylowInCenter`,
  `Papers.arxiv_2610_27846.split_psiPrime_eq`: order, `NoCyclicSylowInCenter`, and $\psi'$ for
  $C_m \rtimes C_{2^a}$ ($m \ge 3$ odd, $a \ge 1$).
* `Papers.arxiv_2610_27846.zmod_prod_dihedral3_props`,
  `Papers.arxiv_2610_27846.c3SemidirectMod2_props`,
  `Papers.arxiv_2610_27846.zmodSemidirectQuat_props`: structural and $\psi'$ evaluations for
  $C_{2^{a-1}} \times D_6$, $C_3 \rtimes M_{2^a}$, and $C_m \rtimes Q_8$.
* `Papers.arxiv_2610_27846.dihedral_noCyclicSylowInCenter`,
  `Papers.arxiv_2610_27846.dihedral_ten_psiPrime_eq`,
  `Papers.arxiv_2610_27846.dihedral_twelve_psiPrime_eq`: `NoCyclicSylowInCenter` for $D_{2m}$
  ($m \ge 3$) and exact $\psi'$ for $D_{20}$ and $D_{24}$.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 155, 159, 161, 199, 203, 415--465: `split_noCyclicSylowInCenter`, `split_psiPrime_eq`.
* Lines 163, 165, 171, 191, 195, 205, 209: `zmod_prod_dihedral3_props`,
  `c3SemidirectMod2_props`, `zmodSemidirectQuat_props`, `dihedral_noCyclicSylowInCenter`,
  `dihedral_ten_psiPrime_eq`, `dihedral_twelve_psiPrime_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2610_27846

open Multiplicative (toAdd ofAdd)

/-! ### Shared Sylow and Order-Evaluation Helpers -/

section Helpers

private lemma not_sylow_le_center_of_noncomm {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (x y : G) {k : ℕ} (hord : orderOf x = p ^ k) (hxy : x * y ≠ y * x)
    (P : Sylow p G) : ¬ (P : Subgroup G) ≤ Subgroup.center G := by
  intro hPZ
  have : Fact p.Prime := ⟨hp⟩
  have hPN : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hPZ
  have : Unique (Sylow p G) := Sylow.unique_of_normal P hPN
  have hz : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.iff_card.mpr ⟨k, by rw [Nat.card_zpowers, hord]⟩
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  rw [Subsingleton.elim Q P] at hQ
  have hxZ : x ∈ Subgroup.center G := hPZ (hQ (Subgroup.mem_zpowers x))
  exact hxy ((Subgroup.mem_center_iff.mp hxZ y).symm)

private lemma zmod_card_eq' (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private noncomputable def rangeMulEquiv {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) : f.range ≃* A :=
  (MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).symm

private lemma sylow_of_mulEquiv' {G T : Type*} [Group G] [Finite G] [Group T] {p a : ℕ}
    (hp : p.Prime) (hfact : (Nat.card G).factorization p = a) (H₀ : Subgroup G)
    (eH : H₀ ≃* T) (hcardT : Nat.card T = p ^ a) :
    ∃ H : Sylow p G, Nonempty (H ≃* T) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcardH₀ : Nat.card H₀ = p ^ a := by rw [Nat.card_congr eH.toEquiv, hcardT]
  let H : Sylow p G := Sylow.ofCard H₀ (by
    rw [hcardH₀, ← hfact, ← (default : Sylow p G).card_eq_multiplicity, Sylow.card_eq_multiplicity])
  have hH_eq : (H : Subgroup G) = H₀ := Sylow.coe_ofCard _ _
  have eH' : H ≃* H₀ := ⟨⟨fun x ↦ ⟨x.1, hH_eq ▸ x.2⟩, fun y ↦ ⟨y.1, hH_eq.symm ▸ y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact ⟨H, ⟨eH'.trans eH⟩⟩

private lemma zmod_neg_one_ne_one {m : ℕ} (hm : 3 ≤ m) : (-1 : ZMod m) ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  intro hneg
  have h2z : ((2 : ℕ) : ZMod m) = 0 := by
    rw [← one_add_one_eq_two, Nat.cast_add, Nat.cast_one]
    nth_rw 2 [← hneg]
    exact add_neg_cancel 1
  exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp h2z)) (by omega)

private lemma zmod_neg_div_ne_self {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : p ∣ m) : -((m / p : ℕ) : ZMod m) ≠ (m / p : ℕ) := by
  intro hneg
  let d := m / p
  have hmd : m = p * d := (Nat.mul_div_cancel' hpm).symm
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm) hp.pos
  have h2z : ((2 * d : ℕ) : ZMod m) = 0 := by
    have hsum : (d : ZMod m) + (d : ZMod m) = 0 := by
      nth_rw 2 [← hneg]
      exact add_neg_cancel (d : ZMod m)
    rwa [two_mul, Nat.cast_add]
  have hdvd2d : m ∣ 2 * d := (ZMod.natCast_eq_zero_iff (2 * d) m).mp h2z
  rw [hmd] at hdvd2d
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_right hd_pos hdvd2d)).resolve_left hp.ne_one)

private lemma addOrderOf_div_prime {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hpm : p ∣ m) :
    addOrderOf ((m / p : ℕ) : ZMod m) = p := by
  let d := m / p
  have hmd : m = p * d := (Nat.mul_div_cancel' hpm).symm
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm) hp.pos
  rw [ZMod.addOrderOf_coe d hm0, Nat.gcd_eq_right ⟨p, by rw [hmd, mul_comm]⟩]
  exact Nat.div_eq_of_eq_mul_left hd_pos hmd

private lemma five_div_fourteen_formula {a : ℕ} (ha : 2 ≤ a) :
    ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      ((3 : ℚ) / (Nat.cyclicElementOrderSum 3 : ℚ)) *
        (((2 : ℚ) ^ (2 * a - 1) + 4) / ((2 : ℚ) ^ (2 * a + 1) + 1)) =
      5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
  rw [show Nat.cyclicElementOrderSum 3 = 7 by simp]
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (2 * a + 1) + 1 := by positivity
  have hpow : (2 : ℚ) ^ (2 * a + 1) = 4 * (2 : ℚ) ^ (2 * a - 1) := by
    rw [show 2 * a + 1 = (2 * a - 1) + 2 by omega, pow_add]; ring
  have hcyc : (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) = ((2 : ℚ) ^ (2 * a + 1) + 1) / 3 := by
    rw [Nat.prime_two.cast_cyclicElementOrderSum_pow a]; norm_num
  rw [hcyc, hpow]
  field_simp [hpos2.ne']
  ring

private lemma ordCompl_two_mul_odd {a m : ℕ} (hodd : Odd m) :
    ordCompl[2] (2 ^ a * m) = m := by
  have hm2 : ¬ 2 ∣ m := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hm_eq : ordCompl[2] m = m := by
    rw [Nat.factorization_eq_zero_of_not_dvd hm2, pow_zero, Nat.div_one]
  rw [Nat.ordCompl_mul, Nat.ordCompl_self_pow (k := a) Nat.prime_two, one_mul, hm_eq]

end Helpers

/-! ### Split Metacyclic Family $C_m \rtimes C_{2^a}$ -/

section SplitMetacyclicEvaluations

/-- Order of $C_m \rtimes C_{2^a}$: $m \cdot 2^a$. -/
theorem split_nat_card {m a : ℕ} (ha : 1 ≤ a) :
    Nat.card (SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)) =
      m * 2 ^ a :=
  SplitMetacyclicGroup.nat_card m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)

/-- For odd $m \ge 3$ and $a \ge 1$, $C_m \rtimes C_{2^a}$ has no cyclic Sylow subgroup in its
center. -/
theorem split_noCyclicSylowInCenter {m a : ℕ} (hm : 3 ≤ m) (_hodd : Odd m) (ha : 1 ≤ a) :
    NoCyclicSylowInCenter
      (SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have : Finite (SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let aG := SplitMetacyclicGroup.a m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  let sG := SplitMetacyclicGroup.s m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  have hconj_s : ∀ i : ZMod m, sG * SemidirectProduct.inl (Multiplicative.ofAdd i) * sG⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd (-i)) := fun i ↦ by
    have h := SplitMetacyclicGroup.conj_s_inl m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha) i
    have hu : ((invUnit m : (ZMod m)ˣ) : ZMod m) = -1 := by rw [invUnit_def]; simp
    rw [hu, neg_one_mul] at h
    exact h
  have hord_s : orderOf sG = 2 ^ a := by
    rw [show sG = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (2 ^ a))) from rfl,
      orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (2 ^ a)) = 2 ^ a
    rw [ZMod.addOrderOf_one]
  rw [noCyclicSylowInCenter_iff]
  intro p hp hdvd P _
  rw [split_nat_card ha] at hdvd
  by_cases hp2 : p = 2
  · subst hp2
    refine not_sylow_le_center_of_noncomm Nat.prime_two sG aG hord_s ?_ P
    intro hcomm
    have heq : sG * aG * sG⁻¹ = aG := by rw [hcomm, mul_inv_cancel_right]
    rw [show aG = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod m)) from rfl,
      hconj_s 1] at heq
    exact zmod_neg_one_ne_one hm (ofAdd.injective (SemidirectProduct.inl_injective heq))
  · have hpm : p ∣ m := (hp.dvd_mul.mp hdvd).resolve_right fun hp2a ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2a) |>.resolve_left
        hp.ne_one)
    let x := SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m (2 ^ a) (invUnit m)
      (invUnit_pow_two_pow m ha)) (ofAdd ((m / p : ℕ) : ZMod m))
    have hord_x : orderOf x = p ^ 1 := by
      rw [pow_one, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
      exact addOrderOf_div_prime (by omega) hp hpm
    refine not_sylow_le_center_of_noncomm hp x sG hord_x ?_ P
    intro hcomm
    have heq : sG * x * sG⁻¹ = x := by rw [← hcomm, mul_inv_cancel_right]
    dsimp only [x] at heq
    rw [hconj_s ((m / p : ℕ) : ZMod m)] at heq
    exact zmod_neg_div_ne_self (by omega) hp hp2 hpm
      (ofAdd.injective (SemidirectProduct.inl_injective heq))

private lemma split_exists_cyclic_index_two {m a : ℕ} (_hm : 3 ≤ m) (hodd : Odd m) (ha : 1 ≤ a)
    (hm0 : m ≠ 0) :
    ∃ C : Subgroup
      (SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)),
      IsCyclic C ∧ C.index = 2 := by
  let G := SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  have : NeZero m := ⟨hm0⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let aG : G := SplitMetacyclicGroup.a m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  let sG : G := SplitMetacyclicGroup.s m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  let cast2 : ZMod (2 ^ a) →+ ZMod 2 :=
    (ZMod.castHom (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ a) (ZMod 2)).toAddMonoidHom
  let φ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ ofAdd (cast2 (toAdd g.right))
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [SemidirectProduct.mul_right, toAdd_mul, map_add, ofAdd_add] }
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hy : y = 1 ∨ y = ofAdd (1 : ZMod 2) := by
      have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact (hz (toAdd y)).imp (fun h ↦ toAdd.injective h) (fun h ↦ toAdd.injective h)
    rcases hy with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · refine ⟨sG, ?_⟩
      change ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ a) (ZMod 2)
        (1 : ZMod (2 ^ a))) = ofAdd (1 : ZMod 2)
      rw [map_one]
  let C : Subgroup G := φ.ker
  have hCidx : C.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top, zmod_card_eq' 2]
  have hCcard : Nat.card C = m * 2 ^ (a - 1) := by
    have h1 := C.card_mul_index
    rw [hCidx, split_nat_card ha] at h1
    conv_rhs at h1 =>
      rw [show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel ha]]
    exact Nat.mul_right_cancel two_pos (by rw [h1]; ring)
  have ha_mem : aG ∈ C := by
    change ofAdd (cast2 (0 : ZMod (2 ^ a))) = 1; simp
  have hs2_mem : sG ^ 2 ∈ C := by
    change φ (sG ^ 2) = 1
    rw [map_pow]
    have hφs : φ sG = ofAdd (1 : ZMod 2) := by
      change ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ a) (ZMod 2)
        (1 : ZMod (2 ^ a))) = ofAdd (1 : ZMod 2)
      rw [map_one]
    rw [hφs]
    exact toAdd.injective (by change (2 : ℕ) • (1 : ZMod 2) = 0; decide)
  have hconj_s : ∀ i : ZMod m, sG * SemidirectProduct.inl (ofAdd i) * sG⁻¹ =
      SemidirectProduct.inl (ofAdd (-i)) := fun i ↦ by
    have h := SplitMetacyclicGroup.conj_s_inl m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha) i
    have hu : ((invUnit m : (ZMod m)ˣ) : ZMod m) = -1 := by rw [invUnit_def]; simp
    rw [hu, neg_one_mul] at h
    exact h
  have hcomm : Commute aG (sG ^ 2) := by
    rw [Commute, SemiconjBy]
    have hinv : sG * aG * sG⁻¹ = aG⁻¹ := by
      rw [show aG = SemidirectProduct.inl (ofAdd (1 : ZMod m)) from rfl, hconj_s 1,
        ← SemidirectProduct.inl.map_inv, ← ofAdd_neg]
    have hsq : sG ^ 2 * aG * (sG ^ 2)⁻¹ = aG := by
      calc sG ^ 2 * aG * (sG ^ 2)⁻¹
          = sG * (sG * aG * sG⁻¹) * sG⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = sG * aG⁻¹ * sG⁻¹ := by rw [hinv]
        _ = (sG * aG * sG⁻¹)⁻¹ := by group
        _ = aG := by rw [hinv, inv_inv]
    calc aG * sG ^ 2 = (sG ^ 2 * aG * (sG ^ 2)⁻¹) * sG ^ 2 := by rw [hsq]
      _ = sG ^ 2 * aG := inv_mul_cancel_right _ _
  have hord_a : orderOf aG = m := by
    rw [show aG = SemidirectProduct.inl (ofAdd (1 : ZMod m)) from rfl,
      orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod m) = m; rw [ZMod.addOrderOf_one]
  have hord_s2 : orderOf (sG ^ 2) = 2 ^ (a - 1) := by
    have hord_s : orderOf sG = 2 ^ a := by
      rw [show sG = SemidirectProduct.inr (ofAdd (1 : ZMod (2 ^ a))) from rfl,
        orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
      change addOrderOf (1 : ZMod (2 ^ a)) = 2 ^ a; rw [ZMod.addOrderOf_one]
    rw [orderOf_pow, hord_s, Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),
      show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel ha],
      Nat.mul_div_cancel _ two_pos]
  have hcop : Nat.Coprime (orderOf aG) (orderOf (sG ^ 2)) := by
    rw [hord_a, hord_s2]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)).symm.pow_right (a - 1)
  let z : C := ⟨aG * sG ^ 2, C.mul_mem ha_mem hs2_mem⟩
  have hord_z : orderOf z = m * 2 ^ (a - 1) := by
    rw [← Subgroup.orderOf_coe, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_a, hord_s2]
  have htop : Subgroup.zpowers z = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hord_z, hCcard])
  have hCcyc : IsCyclic C := by
    have : IsCyclic (Subgroup.zpowers z) := inferInstance
    rw [htop] at this
    exact isCyclic_of_surjective (Subgroup.topEquiv (G := C)).toMonoidHom
      (Subgroup.topEquiv (G := C)).surjective
  exact ⟨C, hCcyc, hCidx⟩

/-- Exact $\psi'$ formula for $C_m \rtimes C_{2^a}$ ($m \ge 3$ odd, $a \ge 1$). -/
theorem split_psiPrime_eq {m a : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (ha : 1 ≤ a) :
    Group.normalizedElementOrderSum
        (SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)) =
      ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
        ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
          ((3 * (2 : ℚ) ^ (2 * a - 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1)) := by
  let G := SplitMetacyclicGroup m (2 ^ a) (invUnit m) (invUnit_pow_two_pow m ha)
  have hZ := split_noCyclicSylowInCenter hm hodd ha
  obtain ⟨C, _, hCidx⟩ := split_exists_cyclic_index_two hm hodd ha (by omega)
  have hGcard : Nat.card G = m * 2 ^ a := split_nat_card ha
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hfact2 : (Nat.card G).factorization 2 = a := by
    rw [hGcard, Nat.factorization_mul (by omega) (pow_ne_zero a two_ne_zero), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr h)), zero_add, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same]
  have hord2 : ordCompl[2] (Nat.card G) = m := by
    rw [hGcard, mul_comm]
    exact ordCompl_two_mul_odd hodd
  let inrH : Multiplicative (ZMod (2 ^ a)) →* G := SemidirectProduct.inr
  let eH₀ : inrH.range ≃* Multiplicative (ZMod (2 ^ a)) :=
    rangeMulEquiv inrH SemidirectProduct.inr_injective
  obtain ⟨H, ⟨eH⟩⟩ := sylow_of_mulEquiv' Nat.prime_two hfact2 inrH.range eH₀
    (zmod_card_eq' (2 ^ a))
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic a
  have hc := index_two_table3_cases hZ hCidx H
  rw [hfact2] at hord2 hc
  rw [hord2] at hc
  rcases hc with ⟨_, _, _, ⟨_, _, _, _, _, hψ⟩ | ⟨ha2, ⟨e2⟩, _⟩ | ⟨ha4, ⟨e3⟩, _⟩ |
      ⟨ha3, ⟨e4⟩, _⟩ | ⟨ha4, ⟨e5⟩, _⟩ | ⟨ha3, ⟨e6⟩, _⟩⟩
  · exact hψ
  · exact absurd ⟨eH.symm.trans e2⟩ (hnoniso.1 ha2)
  · exact absurd ⟨eH.symm.trans e3⟩ (hnoniso.2.1 ha4)
  · exact absurd ⟨eH.symm.trans e4⟩ (hnoniso.2.2.1 ha3)
  · exact absurd ⟨eH.symm.trans e5⟩ (hnoniso.2.2.2.1 ha4)
  · exact absurd ⟨eH.symm.trans e6⟩ (hnoniso.2.2.2.2.1 ha3)

end SplitMetacyclicEvaluations

/-! ### Remaining Index-2 Table Families and Dihedral Evaluations -/

section OtherIndexTwoEvaluations

/-- Properties for Table 1 Row 8: $C_{2^{a-1}} \times D_6$ ($a \ge 2$). -/
theorem zmod_prod_dihedral3_props {a : ℕ} (ha : 2 ≤ a) :
    Nat.card (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) = 2 ^ a * 3 ∧
    NoCyclicSylowInCenter (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) ∧
    Group.normalizedElementOrderSum (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) =
      5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
  let G := Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3
  have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hGcard : Nat.card G = 2 ^ a * 3 := by
    rw [Nat.card_prod, zmod_card_eq', DihedralGroup.nat_card,
      show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  have hne_sr : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 ≠
      DihedralGroup.r 1 * DihedralGroup.sr 0 := by
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub]
    intro h
    exact absurd (DihedralGroup.sr.inj h) (by decide)
  have hZ : NoCyclicSylowInCenter G := by
    rw [noCyclicSylowInCenter_iff]
    intro p hp hdvd P _
    rw [hGcard] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp2a | hp3
    · have hp2 : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2a)).resolve_left hp.ne_one
      subst hp2
      exact not_sylow_le_center_of_noncomm Nat.prime_two
        ((1 : Multiplicative (ZMod (2 ^ (a - 1)))), DihedralGroup.sr (0 : ZMod 3))
        (1, DihedralGroup.r 1)
        (by rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left, DihedralGroup.orderOf_sr, pow_one])
        (fun h ↦ hne_sr (congrArg Prod.snd h)) P
    · have hp3' : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp hp3).resolve_left hp.ne_one
      subst hp3'
      exact not_sylow_le_center_of_noncomm Nat.prime_three
        ((1 : Multiplicative (ZMod (2 ^ (a - 1)))), DihedralGroup.r (1 : ZMod 3))
        (1, DihedralGroup.sr 0)
        (by rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left, DihedralGroup.orderOf_r_one,
          pow_one])
        (fun h ↦ hne_sr (congrArg Prod.snd h).symm) P
  let φ : G →* Multiplicative (ZMod 2) :=
    (TauCeti.dihedralReflectionParity 3).comp (MonoidHom.snd _ _)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨d, hd⟩ := TauCeti.dihedralReflectionParity_surjective 3 y
    exact ⟨(1, d), hd⟩
  let C : Subgroup G := φ.ker
  have hCidx : C.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top, zmod_card_eq' 2]
  have hCcard : Nat.card C = 2 ^ (a - 1) * 3 := by
    have h1 := C.card_mul_index
    rw [hCidx, hGcard,
      show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at h1
    exact Nat.mul_right_cancel two_pos (by rw [h1]; ring)
  let z0 : G := (ofAdd (1 : ZMod (2 ^ (a - 1))), DihedralGroup.r (1 : ZMod 3))
  have hz0_mem : z0 ∈ C := by
    change TauCeti.dihedralReflectionParity 3 (DihedralGroup.r (1 : ZMod 3)) = 1
    exact TauCeti.dihedralReflectionParity_r 1
  have hord_z0 : orderOf z0 = 2 ^ (a - 1) * 3 := by
    have h1 : orderOf (ofAdd (1 : ZMod (2 ^ (a - 1)))) = 2 ^ (a - 1) := by
      change addOrderOf (1 : ZMod (2 ^ (a - 1))) = 2 ^ (a - 1); rw [ZMod.addOrderOf_one]
    have h2 : orderOf (DihedralGroup.r (1 : ZMod 3)) = 3 := DihedralGroup.orderOf_r_one
    rw [Prod.orderOf_mk, h1, h2]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_left (a - 1)).lcm_eq_mul
  have hCcyc : IsCyclic C := by
    have htop : Subgroup.zpowers (⟨z0, hz0_mem⟩ : C) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hord_z0, hCcard])
    have : IsCyclic (Subgroup.zpowers (⟨z0, hz0_mem⟩ : C)) := inferInstance
    rw [htop] at this
    exact isCyclic_of_surjective (Subgroup.topEquiv (G := C)).toMonoidHom
      (Subgroup.topEquiv (G := C)).surjective
  let f2 : Multiplicative (ZMod 2) →* DihedralGroup 3 :=
    { toFun := fun x ↦ if x = 1 then 1 else DihedralGroup.sr 0
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hz2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = ofAdd 1 := fun z ↦ by
          have h := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (toAdd z)
          exact h.imp (fun h0 ↦ toAdd.injective h0) (fun h1 ↦ toAdd.injective h1)
        have hne : ofAdd (1 : ZMod 2) ≠ 1 := fun h ↦ absurd (ofAdd.injective h) (by decide)
        have hsq : ofAdd (1 : ZMod 2) * ofAdd 1 = 1 :=
          toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)
        rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp [hne, hsq] }
  have hf2_inj : Function.Injective f2 := fun x y hxy ↦ by
    have hz2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = ofAdd 1 := fun z ↦ by
      have h := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (toAdd z)
      exact h.imp (fun h0 ↦ toAdd.injective h0) (fun h1 ↦ toAdd.injective h1)
    have hne : ofAdd (1 : ZMod 2) ≠ 1 := fun h ↦ absurd (ofAdd.injective h) (by decide)
    rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp only [f2] at hxy
    · rfl
    · exact absurd hxy.symm (TauCeti.dihedralSr_ne_one 0)
    · exact absurd hxy (TauCeti.dihedralSr_ne_one 0)
    · rfl
  let emb : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1))) →* G :=
    MonoidHom.prod (MonoidHom.snd _ _) (f2.comp (MonoidHom.fst _ _))
  have hemb_inj : Function.Injective emb := fun p q h ↦ Prod.ext
    (hf2_inj (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have hfact2 : (Nat.card G).factorization 2 = a := by
    rw [hGcard, Nat.factorization_mul (pow_ne_zero a two_ne_zero) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
  have hord2 : ordCompl[2] (Nat.card G) = 3 := by
    rw [hGcard]
    exact ordCompl_two_mul_odd (by decide)
  have hTcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) =
      2 ^ a := by
    rw [Nat.card_prod, zmod_card_eq' 2, zmod_card_eq', ← pow_succ', Nat.sub_add_cancel (by omega)]
  obtain ⟨H, ⟨eH⟩⟩ := sylow_of_mulEquiv' Nat.prime_two hfact2 emb.range
    (rangeMulEquiv emb hemb_inj) hTcard
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic a
  have hc := index_two_table3_cases hZ hCidx H
  rw [hfact2] at hord2 hc
  rw [hord2] at hc
  rcases hc with ⟨_, _, _, ⟨_, _, ⟨e1⟩, _⟩ | ⟨_, _, _, _, hψ⟩ | ⟨ha4, ⟨e3⟩, _⟩ |
      ⟨ha3, ⟨e4⟩, _⟩ | ⟨ha4, ⟨e5⟩, _⟩ | ⟨ha3, ⟨e6⟩, _⟩⟩
  · exact absurd ⟨e1.symm.trans eH⟩ (hnoniso.1 ha)
  · exact ⟨hGcard, hZ, hψ.trans (five_div_fourteen_formula ha)⟩
  · exact absurd ⟨eH.symm.trans e3⟩ (hnoniso.2.2.2.2.2.1 ha4)
  · exact absurd ⟨eH.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.1 ha3)
  · exact absurd ⟨eH.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.1 ha4)
  · exact absurd ⟨eH.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.1 ha3)

/-- Properties for Table 1 Row 9: $C_3 \rtimes M_{2^a}$ ($a \ge 4$). -/
theorem c3SemidirectMod2_props {a : ℕ} (ha : 4 ≤ a) :
    Nat.card (C3SemidirectMod2 (a - 3)) = 2 ^ a * 3 ∧
    NoCyclicSylowInCenter (C3SemidirectMod2 (a - 3)) ∧
    Group.normalizedElementOrderSum (C3SemidirectMod2 (a - 3)) =
      5 / 14 + (11 / 14) * (1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
  let k := a - 3
  let M := ModularMaximalCyclicGroup 2 k
  let G := C3SemidirectMod2 k
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hk3 : k + 3 = a := by omega
  have hk2 : k + 2 = a - 1 := by omega
  have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hGcard : Nat.card G = 2 ^ a * 3 := by
    rw [SemidirectProduct.card, zmod_card_eq' 3, ModularMaximalCyclicGroup.nat_card, hk3, mul_comm]
  let sM : M := SplitMetacyclicGroup.s _ _ _ _
  let aM : M := SplitMetacyclicGroup.a _ _ _ _
  let x2 : G := SemidirectProduct.inr sM
  let x3 : G := SemidirectProduct.inl (ofAdd (1 : ZMod 3))
  have hord_x2 : orderOf x2 = 2 ^ 1 := by
    rw [pow_one, orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    dsimp only [sM]; rw [SplitMetacyclicGroup.s_def]
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod 2) = 2
    rw [ZMod.addOrderOf_one]
  have hord_x3 : orderOf x3 = 3 ^ 1 := by
    rw [pow_one, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod 3) = 3
    rw [ZMod.addOrderOf_one]
  have hne_x23 : x2 * x3 ≠ x3 * x2 := fun hcomm ↦ by
    have h1 : x2 * x3 * x2⁻¹ = x3 := by rw [hcomm, mul_inv_cancel_right]
    have hconj : x2 * x3 * x2⁻¹ = SemidirectProduct.inl (mod2InvAction k sM (ofAdd 1)) := by
      dsimp only [x2, x3]
      rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut]
    rw [hconj, mod2InvAction_apply] at h1
    have hsM : sM.right = ofAdd (1 : ZMod 2) := rfl
    rw [hsM, zmodTwoInvAction_ofAdd_one, zmodInvAut_apply, ← ofAdd_neg] at h1
    exact absurd (ofAdd.injective (SemidirectProduct.inl_injective h1)) (by decide)
  have hZ : NoCyclicSylowInCenter G := by
    rw [noCyclicSylowInCenter_iff]
    intro p hp hdvd P _
    rw [hGcard] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp2a | hp3
    · have hp2 : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2a)).resolve_left hp.ne_one
      subst hp2
      exact not_sylow_le_center_of_noncomm Nat.prime_two x2 x3 hord_x2 hne_x23 P
    · have hp3' : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp hp3).resolve_left hp.ne_one
      subst hp3'
      exact not_sylow_le_center_of_noncomm Nat.prime_three x3 x2 hord_x3 hne_x23.symm P
  let φ : G →* Multiplicative (ZMod 2) :=
    SemidirectProduct.rightHom.comp SemidirectProduct.rightHom
  have hφ_surj : Function.Surjective φ := fun y ↦
    ⟨SemidirectProduct.inr (SemidirectProduct.inr y), rfl⟩
  let C : Subgroup G := φ.ker
  have hCidx : C.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top, zmod_card_eq' 2]
  have hCcard : Nat.card C = 2 ^ (a - 1) * 3 := by
    have h1 := C.card_mul_index
    rw [hCidx, hGcard,
      show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at h1
    exact Nat.mul_right_cancel two_pos (by rw [h1]; ring)
  have hcomm_a : Commute x3 (SemidirectProduct.inr aM) := by
    rw [Commute, SemiconjBy]
    have hact1 : mod2InvAction k aM = 1 := by
      rw [mod2InvAction_apply]
      have haM : aM.right = 1 := rfl
      rw [haM, map_one]
    have hconj : SemidirectProduct.inr aM * x3 * (SemidirectProduct.inr aM)⁻¹ = x3 := by
      dsimp only [x3]
      rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, hact1, MulAut.one_apply]
    calc x3 * SemidirectProduct.inr aM
        = (SemidirectProduct.inr aM * x3 * (SemidirectProduct.inr aM)⁻¹) *
            SemidirectProduct.inr aM := by rw [hconj]
      _ = SemidirectProduct.inr aM * x3 := inv_mul_cancel_right _ _
  have hz_mem : x3 * SemidirectProduct.inr aM ∈ C := by
    change φ (x3 * SemidirectProduct.inr aM) = 1
    rw [map_mul]
    have h1 : φ x3 = 1 := by
      change SemidirectProduct.rightHom (1 : M) = 1
      exact map_one _
    have h2 : φ (SemidirectProduct.inr aM) = 1 := by
      have haM : aM.right = 1 := rfl
      change SemidirectProduct.rightHom aM = 1
      simpa using haM
    rw [h1, h2, mul_one]
  have hord_aM : orderOf (SemidirectProduct.inr aM : G) = 2 ^ (a - 1) := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    dsimp only [aM]; rw [SplitMetacyclicGroup.a_def]
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod (2 ^ (k + 2))) = 2 ^ (a - 1)
    rw [hk2, ZMod.addOrderOf_one]
  have hord_z : orderOf (x3 * SemidirectProduct.inr aM) = 2 ^ (a - 1) * 3 := by
    have hcop : Nat.Coprime (orderOf x3) (orderOf (SemidirectProduct.inr aM : G)) := by
      rw [hord_x3, pow_one, hord_aM]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right (a - 1)
    rw [hcomm_a.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_x3, pow_one, hord_aM, mul_comm]
  have hCcyc : IsCyclic C := by
    have htop : Subgroup.zpowers (⟨x3 * SemidirectProduct.inr aM, hz_mem⟩ : C) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hord_z, hCcard])
    have : IsCyclic (Subgroup.zpowers (⟨x3 * SemidirectProduct.inr aM, hz_mem⟩ : C)) :=
      inferInstance
    rw [htop] at this
    exact isCyclic_of_surjective (Subgroup.topEquiv (G := C)).toMonoidHom
      (Subgroup.topEquiv (G := C)).surjective
  have hfact2 : (Nat.card G).factorization 2 = a := by
    rw [hGcard, Nat.factorization_mul (pow_ne_zero a two_ne_zero) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
  have hord2 : ordCompl[2] (Nat.card G) = 3 := by
    rw [hGcard]
    exact ordCompl_two_mul_odd (by decide)
  have hTcard : Nat.card M = 2 ^ a := by rw [ModularMaximalCyclicGroup.nat_card, hk3]
  obtain ⟨H, ⟨eH⟩⟩ := sylow_of_mulEquiv' Nat.prime_two hfact2 SemidirectProduct.inr.range
    (rangeMulEquiv SemidirectProduct.inr SemidirectProduct.inr_injective) hTcard
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic a
  have hc := index_two_table3_cases hZ hCidx H
  rw [hfact2] at hord2 hc
  rw [hord2] at hc
  rcases hc with ⟨_, _, _, ⟨_, _, ⟨e1⟩, _⟩ | ⟨_, ⟨e2⟩, _⟩ | ⟨_, _, _, _, _, hψ⟩ |
      ⟨ha3, ⟨e4⟩, _⟩ | ⟨ha4, ⟨e5⟩, _⟩ | ⟨ha3, ⟨e6⟩, _⟩⟩
  · exact absurd ⟨e1.symm.trans eH⟩ (hnoniso.2.1 ha)
  · exact absurd ⟨e2.symm.trans eH⟩ (hnoniso.2.2.2.2.2.1 ha)
  · exact ⟨hGcard, hZ, hψ.trans (five_div_fourteen_formula (by omega))⟩
  · exact absurd ⟨eH.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.2.2.2.1 ha)
  · exact absurd ⟨eH.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.1 ha)
  · exact absurd ⟨eH.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.1 ha)

/-- Properties for $C_m \rtimes Q_8$ ($m \ge 3$ odd): cardinality, `NoCyclicSylowInCenter`, and
exact $\psi'$ formula. -/
theorem zmodSemidirectQuat_props {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    Nat.card (ZModSemidirectQuaternion m 2) = 8 * m ∧
    NoCyclicSylowInCenter (ZModSemidirectQuaternion m 2) ∧
    Group.normalizedElementOrderSum (ZModSemidirectQuaternion m 2) =
      11 / 43 + (16 / 43) * ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) := by
  let G := ZModSemidirectQuaternion m 2
  have : NeZero m := ⟨by omega⟩
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hQ8 : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  have hGcard : Nat.card G = 8 * m := by
    rw [SemidirectProduct.card, zmod_card_eq' m, hQ8, mul_comm]
  let xa0 : G := SemidirectProduct.inr (QuaternionGroup.xa (0 : ZMod (2 * 2)))
  let g1 : G := SemidirectProduct.inl (ofAdd (1 : ZMod m))
  have hord_xa0 : orderOf xa0 = 2 ^ 2 := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective,
      QuaternionGroup.orderOf_xa]; decide
  have hconj_xa : ∀ i : ZMod m, xa0 * SemidirectProduct.inl (ofAdd i) * xa0⁻¹ =
      SemidirectProduct.inl (ofAdd (-i)) := fun i ↦ by
    dsimp only [xa0]
    rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, quatInvAction_xa,
      zmodInvAut_apply, ← ofAdd_neg]
  have hZ : NoCyclicSylowInCenter G := by
    rw [noCyclicSylowInCenter_iff]
    intro p hp hdvd P _
    rw [hGcard] at hdvd
    by_cases hp2 : p = 2
    · subst hp2
      refine not_sylow_le_center_of_noncomm Nat.prime_two xa0 g1 hord_xa0 ?_ P
      intro hcomm
      have h1 : xa0 * g1 * xa0⁻¹ = g1 := by rw [hcomm, mul_inv_cancel_right]
      rw [show g1 = SemidirectProduct.inl (ofAdd (1 : ZMod m)) from rfl, hconj_xa 1] at h1
      exact zmod_neg_one_ne_one hm (ofAdd.injective (SemidirectProduct.inl_injective h1))
    · have hpm : p ∣ m := (hp.dvd_mul.mp hdvd).resolve_left fun hp8 ↦
        hp2 (((Nat.dvd_prime Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8))).resolve_left hp.ne_one)
      let x := SemidirectProduct.inl (φ := quatInvAction m 2) (ofAdd ((m / p : ℕ) : ZMod m))
      have hord_x : orderOf x = p ^ 1 := by
        rw [pow_one, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
        exact addOrderOf_div_prime (by omega) hp hpm
      refine not_sylow_le_center_of_noncomm hp x xa0 hord_x ?_ P
      intro hcomm
      have h1 : xa0 * x * xa0⁻¹ = x := by rw [← hcomm, mul_inv_cancel_right]
      dsimp only [x] at h1
      rw [hconj_xa ((m / p : ℕ) : ZMod m)] at h1
      exact zmod_neg_div_ne_self (by omega) hp hp2 hpm
        (ofAdd.injective (SemidirectProduct.inl_injective h1))
  let φ : G →* Multiplicative (ZMod 2) :=
    (TauCeti.quaternionCosetParity 2).comp SemidirectProduct.rightHom
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨q, hq⟩ := TauCeti.quaternionCosetParity_surjective 2 y
    exact ⟨SemidirectProduct.inr q, hq⟩
  let C : Subgroup G := φ.ker
  have hCidx : C.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top, zmod_card_eq' 2]
  have hCcard : Nat.card C = 4 * m := by
    have h1 := C.card_mul_index
    rw [hCidx, hGcard] at h1
    exact Nat.mul_right_cancel two_pos (by rw [h1]; ring)
  let aQ : QuaternionGroup 2 := QuaternionGroup.a (1 : ZMod (2 * 2))
  have hcomm_a : Commute g1 (SemidirectProduct.inr aQ) := by
    rw [Commute, SemiconjBy]
    have hconj : SemidirectProduct.inr aQ * g1 * (SemidirectProduct.inr aQ)⁻¹ = g1 := by
      dsimp only [g1]
      rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, quatInvAction_a,
        MulAut.one_apply]
    calc g1 * SemidirectProduct.inr aQ
        = (SemidirectProduct.inr aQ * g1 * (SemidirectProduct.inr aQ)⁻¹) *
            SemidirectProduct.inr aQ := by rw [hconj]
      _ = SemidirectProduct.inr aQ * g1 := inv_mul_cancel_right _ _
  have hz_mem : g1 * SemidirectProduct.inr aQ ∈ C := by
    change φ (g1 * SemidirectProduct.inr aQ) = 1
    rw [map_mul]
    have h1 : φ g1 = 1 := by
      change TauCeti.quaternionCosetParity 2 1 = 1
      exact map_one _
    have h2 : φ (SemidirectProduct.inr aQ) = 1 := by
      change TauCeti.quaternionCosetParity 2 aQ = 1
      exact TauCeti.quaternionCosetParity_a 1
    rw [h1, h2, mul_one]
  have hord_g1 : orderOf g1 = m := by
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod m) = m; rw [ZMod.addOrderOf_one]
  have hord_aQ : orderOf (SemidirectProduct.inr aQ : G) = 4 := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    let eR := TauCeti.quaternionRotationsMulEquiv 2
    have haQ : aQ ∈ TauCeti.quaternionRotations 2 := TauCeti.a_mem_quaternionRotations 1
    change orderOf ((⟨aQ, haQ⟩ : TauCeti.quaternionRotations 2) : QuaternionGroup 2) = 4
    rw [Subgroup.orderOf_coe, ← eR.orderOf_eq, TauCeti.quaternionRotationsMulEquiv_a]
    change addOrderOf (1 : ZMod (2 * 2)) = 4; rw [ZMod.addOrderOf_one]
  have hord_z : orderOf (g1 * SemidirectProduct.inr aQ) = 4 * m := by
    have hcop : Nat.Coprime (orderOf g1) (orderOf (SemidirectProduct.inr aQ : G)) := by
      rw [hord_g1, hord_aQ]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
        (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)).symm.pow_right 2
    rw [hcomm_a.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hord_g1, hord_aQ, mul_comm]
  have hCcyc : IsCyclic C := by
    have htop : Subgroup.zpowers (⟨g1 * SemidirectProduct.inr aQ, hz_mem⟩ : C) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hord_z, hCcard])
    have : IsCyclic (Subgroup.zpowers (⟨g1 * SemidirectProduct.inr aQ, hz_mem⟩ : C)) :=
      inferInstance
    rw [htop] at this
    exact isCyclic_of_surjective (Subgroup.topEquiv (G := C)).toMonoidHom
      (Subgroup.topEquiv (G := C)).surjective
  have hfact2 : (Nat.card G).factorization 2 = 3 := by
    rw [hGcard, show (8 : ℕ) = 2 ^ 3 by decide, Nat.factorization_mul (by decide) (by omega),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦
        (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)), add_zero]
  have hord2 : ordCompl[2] (Nat.card G) = m := by
    rw [hGcard, show (8 : ℕ) = 2 ^ 3 by decide]
    exact ordCompl_two_mul_odd hodd
  obtain ⟨H, ⟨eH⟩⟩ := sylow_of_mulEquiv' Nat.prime_two hfact2 SemidirectProduct.inr.range
    (rangeMulEquiv SemidirectProduct.inr SemidirectProduct.inr_injective) hQ8
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic 3
  have hc := index_two_table3_cases hZ hCidx H
  rw [hfact2] at hord2 hc
  rw [hord2] at hc
  rcases hc with ⟨_, _, _, ⟨_, _, ⟨e1⟩, _⟩ | ⟨_, ⟨e2⟩, _⟩ | ⟨ha4, _⟩ |
      ⟨_, _, _, _, hψ⟩ | ⟨ha4, _⟩ | ⟨_, ⟨e6⟩, _⟩⟩
  · exact absurd ⟨e1.symm.trans eH⟩ (hnoniso.2.2.1 (by decide))
  · exact absurd ⟨e2.symm.trans eH⟩ (hnoniso.2.2.2.2.2.2.1 (by decide))
  · omega
  · refine ⟨hGcard, hZ, ?_⟩
    rw [hψ]; ring
  · omega
  · exact absurd ⟨eH.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide))

/-- For every $m \ge 3$, `DihedralGroup m` satisfies `NoCyclicSylowInCenter`. -/
theorem dihedral_noCyclicSylowInCenter {m : ℕ} (hm : 3 ≤ m) :
    NoCyclicSylowInCenter (DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  have hne_sr : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r 1 ≠
      DihedralGroup.r 1 * DihedralGroup.sr 0 := by
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub]
    intro h
    exact zmod_neg_one_ne_one hm (DihedralGroup.sr.inj h).symm
  rw [noCyclicSylowInCenter_iff]
  intro p hp hdvd P _
  rw [DihedralGroup.nat_card] at hdvd
  by_cases hp2 : p = 2
  · subst hp2
    exact not_sylow_le_center_of_noncomm Nat.prime_two
      (DihedralGroup.sr (0 : ZMod m)) (DihedralGroup.r 1)
      (by rw [DihedralGroup.orderOf_sr, pow_one]) hne_sr P
  · have hpm : p ∣ m := (hp.dvd_mul.mp hdvd).resolve_left fun hp2' ↦
      hp2 (((Nat.dvd_prime Nat.prime_two).mp hp2').resolve_left hp.ne_one)
    let rHom : Multiplicative (ZMod m) →* DihedralGroup m :=
      ⟨⟨fun x ↦ DihedralGroup.r (toAdd x), rfl⟩, fun _ _ ↦ by simp [DihedralGroup.r_mul_r]⟩
    have hrInj : Function.Injective rHom := fun _ _ h ↦ toAdd.injective (DihedralGroup.r.inj h)
    have hord_r : orderOf (DihedralGroup.r ((m / p : ℕ) : ZMod m)) = p ^ 1 := by
      rw [pow_one,
        show DihedralGroup.r ((m / p : ℕ) : ZMod m) = rHom (ofAdd ((m / p : ℕ) : ZMod m)) from rfl,
        orderOf_injective rHom hrInj]
      exact addOrderOf_div_prime (by omega) hp hpm
    refine not_sylow_le_center_of_noncomm hp (DihedralGroup.r ((m / p : ℕ) : ZMod m))
      (DihedralGroup.sr 0) hord_r ?_ P
    intro hcomm
    have h1 : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r ((m / p : ℕ) : ZMod m) *
        (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r ((m / p : ℕ) : ZMod m) := by
      rw [← hcomm, mul_inv_cancel_right]
    have hconj : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r ((m / p : ℕ) : ZMod m) *
        (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r (-((m / p : ℕ) : ZMod m)) := by
      rw [TauCeti.conj_eq_inv_of_notMem_dihedralRotations
        (TauCeti.sr_notMem_dihedralRotations 0) (TauCeti.r_mem_dihedralRotations _)]
      rfl
    rw [hconj] at h1
    exact zmod_neg_div_ne_self (by omega) hp hp2 hpm (DihedralGroup.r.inj h1)

/-- Exact evaluation $\psi'(D_{20}) = 83 / 231$ (Table 2 Row 6). -/
theorem dihedral_ten_psiPrime_eq :
    Group.normalizedElementOrderSum (DihedralGroup 10) = 83 / 231 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ := dihedral_noCyclicSylowInCenter (m := 10) (by decide)
  have hC : (TauCeti.dihedralRotations 10).index = 2 := TauCeti.index_dihedralRotations 10
  have hfact2 : (Nat.card (DihedralGroup 10)).factorization 2 = 2 := by
    rw [DihedralGroup.nat_card, show 2 * 10 = 2 ^ 2 * 5 by norm_num,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5), add_zero]
  have hord2 : ordCompl[2] (Nat.card (DihedralGroup 10)) = 5 := by
    rw [DihedralGroup.nat_card, show 2 * 10 = 2 ^ 2 * 5 by norm_num]
    exact ordCompl_two_mul_odd (by decide)
  let H : Sylow 2 (DihedralGroup 10) := default
  have hHcard : Nat.card H = 4 := by rw [H.card_eq_multiplicity, hfact2]; norm_num
  have hno4 : ∀ g : DihedralGroup 10, orderOf g ≠ 4 := fun g ↦ by
    rcases g with i | i
    · have hd : orderOf (DihedralGroup.r i) ∣ 10 := orderOf_dvd_of_pow_eq_one (by
        rw [DihedralGroup.r_pow, show ((10 : ℕ) : ZMod 10) = 0 by decide, mul_zero]; rfl)
      intro h4; rw [h4] at hd; exact absurd hd (by decide)
    · rw [DihedralGroup.orderOf_sr]; decide
  have hHnc : ¬ IsCyclic H := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    rw [hHcard, ← Subgroup.orderOf_coe] at hg
    exact hno4 g hg
  have hc := index_two_table3_cases hZ hC H
  rw [hfact2] at hord2 hc
  rw [hord2] at hc
  rcases hc with ⟨_, _, _, ⟨hcyc, _⟩ | ⟨_, _, _, _, hψ⟩ | ⟨ha4, _⟩ | ⟨ha3, _⟩ |
      ⟨ha4, _⟩ | ⟨ha3, _⟩⟩
  · exact absurd hcyc hHnc
  · rw [hψ, show Nat.cyclicElementOrderSum 5 = 21 by
      have h5 := (by decide : Nat.Prime 5).cyclicElementOrderSum_pow 1; simpa using h5]
    norm_num
  · omega
  · omega
  · omega
  · omega

/-- Exact evaluation $\psi'(D_{24}) = 101 / 301$ (Table 2 Row 13). -/
theorem dihedral_twelve_psiPrime_eq :
    Group.normalizedElementOrderSum (DihedralGroup 12) = 101 / 301 := by
  have hZ := dihedral_noCyclicSylowInCenter (m := 12) (by decide)
  have hC : (TauCeti.dihedralRotations 12).index = 2 := TauCeti.index_dihedralRotations 12
  let s0 : DihedralGroup 12 := DihedralGroup.sr 0
  let t0 : DihedralGroup 12 := DihedralGroup.sr 3
  have hs : s0 * s0 = 1 := DihedralGroup.sr_mul_self 0
  have ht : t0 * t0 = 1 := DihedralGroup.sr_mul_self 3
  have hs1 : s0 ≠ 1 := TauCeti.dihedralSr_ne_one 0
  have ht1 : t0 ≠ 1 := TauCeti.dihedralSr_ne_one 3
  have hst : s0 * t0 = DihedralGroup.r (3 : ZMod 12) := by
    dsimp only [s0, t0]; rw [DihedralGroup.sr_mul_sr, sub_zero]
  have hord4 : orderOf (s0 * t0) = 4 := by
    let rHom : Multiplicative (ZMod 12) →* DihedralGroup 12 :=
      ⟨⟨fun x ↦ DihedralGroup.r (toAdd x), rfl⟩, fun _ _ ↦ by simp [DihedralGroup.r_mul_r]⟩
    have hrInj : Function.Injective rHom := fun _ _ h ↦ toAdd.injective (DihedralGroup.r.inj h)
    rw [hst, show DihedralGroup.r (3 : ZMod 12) = rHom (ofAdd (3 : ZMod 12)) from rfl,
      orderOf_injective rHom hrInj]
    change addOrderOf ((3 : ℕ) : ZMod 12) = 4
    rw [ZMod.addOrderOf_coe 3 (by decide)]; decide
  let f := TauCeti.dihedralHom (n := 4) hs ht (hord4 ▸ pow_orderOf_eq_one (s0 * t0))
  have hfinj : Function.Injective f := TauCeti.dihedralHom_injective hs ht hs1 ht1 hord4
  have hfact2 : (Nat.card (DihedralGroup 12)).factorization 2 = 3 := by
    rw [DihedralGroup.nat_card, show 2 * 12 = 2 ^ 3 * 3 by norm_num,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
  have hord2 : ordCompl[2] (Nat.card (DihedralGroup 12)) = 3 := by
    rw [DihedralGroup.nat_card, show 2 * 12 = 2 ^ 3 * 3 by norm_num]
    exact ordCompl_two_mul_odd (by decide)
  have hD4card : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; decide
  obtain ⟨H, ⟨eH⟩⟩ := sylow_of_mulEquiv' Nat.prime_two hfact2 f.range
    (rangeMulEquiv f hfinj) hD4card
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic 3
  have hc := index_two_table3_cases hZ hC H
  rw [hfact2] at hord2 hc
  rw [hord2] at hc
  rcases hc with ⟨_, _, _, ⟨_, _, ⟨e1⟩, _⟩ | ⟨_, ⟨e2⟩, _⟩ | ⟨ha4, _⟩ |
      ⟨_, ⟨e4⟩, _⟩ | ⟨ha4, _⟩ | ⟨_, _, _, _, hψ⟩⟩
  · exact absurd ⟨e1.symm.trans eH⟩ (hnoniso.2.2.2.2.1 (by decide))
  · exact absurd ⟨e2.symm.trans eH⟩ (hnoniso.2.2.2.2.2.2.2.2.1 (by decide))
  · omega
  · exact absurd ⟨e4.symm.trans eH⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide))
  · omega
  · rw [hψ, show Nat.cyclicElementOrderSum 3 = 7 by simp]; norm_num

end OtherIndexTwoEvaluations

end Papers.arxiv_2610_27846
