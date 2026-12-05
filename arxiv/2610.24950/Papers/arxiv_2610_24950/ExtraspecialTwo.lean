module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "On the strong
   domination relation of order sequences for some group extensions", arXiv:2610.24950v1,
   https://arxiv.org/abs/2610.24950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Extraspecial $2$-Groups, Central Products, and Order Sequences

This module formalizes the extraspecial $2$-group constructions and element-order counts needed in
Section 2 of Lazorec (`arXiv:2610.24950`):

* Canonical isomorphism between the order-$2$ centers of any two extraspecial $2$-groups.
* Iterated central products $D_8^{\circ n}$ (`D8CentralPow`) and $Q_8 \circ D_8^{\circ (n-1)}$
  (`Q8D8CentralPow`) for $n \ge 1$, together with their extraspeciality and cardinality
  $2^{2n+1}$.
* The central product equivalence $D_8 \circ D_8 \simeq_* Q_8 \circ Q_8$ (equation `(r1)`).
* Square-character counting across central products $G \circ D_8$ and the exact exponent and
  order-type formulas for $D_8^{\circ n}$ and $Q_8 \circ D_8^{\circ (n-1)}$ (Lemma 2.1(i)–(ii)).

## Main declarations

* `Papers.arxiv_2610_24950.centerIsoTwo`, `Papers.arxiv_2610_24950.centerIsoTwo_apply_of_ne_one`
* `Papers.arxiv_2610_24950.D8CentralPow`, `Papers.arxiv_2610_24950.instGroupD8CentralPow`,
  `Papers.arxiv_2610_24950.instFiniteD8CentralPow`,
  `Papers.arxiv_2610_24950.isExtraspecialPGroup_d8CentralPow`,
  `Papers.arxiv_2610_24950.natCard_d8CentralPow`
* `Papers.arxiv_2610_24950.Q8D8CentralPow`, `Papers.arxiv_2610_24950.instGroupQ8D8CentralPow`,
  `Papers.arxiv_2610_24950.instFiniteQ8D8CentralPow`,
  `Papers.arxiv_2610_24950.isExtraspecialPGroup_q8D8CentralPow`,
  `Papers.arxiv_2610_24950.natCard_q8D8CentralPow`
* `Papers.arxiv_2610_24950.nonempty_mulEquiv_d8_central_d8_q8_central_q8`
* `Papers.arxiv_2610_24950.orderType_four_centralProduct_dihedralGroup_four`
* `Papers.arxiv_2610_24950.exponent_d8CentralPow`, `Papers.arxiv_2610_24950.lemma_2_1_i`,
  `Papers.arxiv_2610_24950.exponent_q8D8CentralPow`, `Papers.arxiv_2610_24950.lemma_2_1_ii`

## Source correspondence

* `arXiv:2610.24950`
  `On_the_strong_domination_relation_of_order_sequences_for_some_group_extensions.tex`:
  * Section 2, central products and equation `(r1)`: `centerIsoTwo`, `D8CentralPow`,
    `Q8D8CentralPow`, `isExtraspecialPGroup_d8CentralPow`, `natCard_d8CentralPow`,
    `isExtraspecialPGroup_q8D8CentralPow`, `natCard_q8D8CentralPow`,
    `nonempty_mulEquiv_d8_central_d8_q8_central_q8`.
  * Section 2, Lemma 2.1(i)–(ii): `orderType_four_centralProduct_dihedralGroup_four`,
    `exponent_d8CentralPow`, `lemma_2_1_i`, `exponent_q8D8CentralPow`, `lemma_2_1_ii`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24950

section CenterIso

lemma two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma center_natCard_eq_two {G : Type*} [Group G] (hG : IsExtraspecialPGroup 2 G) :
    Nat.card ↥(Subgroup.center G) = 2 :=
  (isExtraspecialPGroup_iff.mp hG).2.2.2

/-- The unique non-identity central element of an extraspecial $2$-group. -/
noncomputable def centerInvolution {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) : ↥(Subgroup.center G) :=
  have := two_prime
  have := hG.finite_center
  have : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (by have := center_natCard_eq_two hG; omega)
  Classical.choose (exists_ne (1 : Subgroup.center G))

lemma centerInvolution_ne_one {G : Type*} [Group G] (hG : IsExtraspecialPGroup 2 G) :
    centerInvolution hG ≠ 1 :=
  have := two_prime
  have := hG.finite_center
  have : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (by have := center_natCard_eq_two hG; omega)
  Classical.choose_spec (exists_ne (1 : Subgroup.center G))

lemma center_eq_one_or_involution {G : Type*} [Group G] (hG : IsExtraspecialPGroup 2 G)
    (z : ↥(Subgroup.center G)) : z = 1 ∨ z = centerInvolution hG := by
  classical
  have := two_prime
  have := hG.finite_center
  let _ := Fintype.ofFinite ↥(Subgroup.center G)
  by_contra h
  push Not at h
  have hc_ne : centerInvolution hG ≠ 1 := centerInvolution_ne_one hG
  have hcard3 : ({1, centerInvolution hG, z} : Finset ↥(Subgroup.center G)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm h.2]
    · simp [Ne.symm hc_ne, Ne.symm h.1]
  have hle : ({1, centerInvolution hG, z} : Finset ↥(Subgroup.center G)).card ≤ 2 := by
    calc ({1, centerInvolution hG, z} : Finset ↥(Subgroup.center G)).card
        ≤ Fintype.card ↥(Subgroup.center G) := Finset.card_le_univ _
      _ = Nat.card ↥(Subgroup.center G) := (Nat.card_eq_fintype_card).symm
      _ = 2 := center_natCard_eq_two hG
  omega

lemma centerInvolution_sq {G : Type*} [Group G] (hG : IsExtraspecialPGroup 2 G) :
    centerInvolution hG ^ 2 = 1 := by
  have := two_prime
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  exact Subtype.ext (hP.pow_prime_eq_one_of_mem_center hΦ hZ (centerInvolution hG).2)

/-- Canonical isomorphism from the center of an extraspecial $2$-group to
`Multiplicative (ZMod 2)`. -/
noncomputable def centerMulEquivZModTwo {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) :
    ↥(Subgroup.center G) ≃* Multiplicative (ZMod 2) := by
  classical
  exact
    { toFun := fun z ↦ if z = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun u ↦ if u = 1 then 1 else centerInvolution hG
      left_inv := fun z ↦ by
        rcases center_eq_one_or_involution hG z with rfl | rfl
        · simp
        · simp [centerInvolution_ne_one hG]
      right_inv := fun u ↦ by
        have hu : u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2) := by
          have h2 : Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 := by
            generalize Multiplicative.toAdd u = a
            fin_cases a
            · left; rfl
            · right; rfl
          rcases h2 with h0 | h1
          · left; exact Multiplicative.toAdd.injective (by simpa using h0)
          · right; exact Multiplicative.toAdd.injective (by simpa using h1)
        rcases hu with rfl | rfl
        · simp
        · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
          simp [hne, centerInvolution_ne_one hG]
      map_mul' := fun z₁ z₂ ↦ by
        have hsq : centerInvolution hG * centerInvolution hG = 1 := by
          rw [← sq]; exact centerInvolution_sq hG
        have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
          decide
        rcases center_eq_one_or_involution hG z₁ with rfl | rfl <;>
          rcases center_eq_one_or_involution hG z₂ with rfl | rfl <;>
          simp [centerInvolution_ne_one hG, hsq, hmul] }

/-- Canonical group isomorphism between the centers of two extraspecial $2$-groups, identifying
the identity elements and the unique nontrivial central involutions. -/
noncomputable def centerIsoTwo {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂) :=
  (centerMulEquivZModTwo hG₁).trans (centerMulEquivZModTwo hG₂).symm

/-- `centerIsoTwo` sends any nontrivial central element of $G_1$ to any nontrivial central
element of $G_2$. -/
theorem centerIsoTwo_apply_of_ne_one {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂)
    {z₁ : ↥(Subgroup.center G₁)} {z₂ : ↥(Subgroup.center G₂)}
    (hz₁ : z₁ ≠ 1) (hz₂ : z₂ ≠ 1) :
    centerIsoTwo hG₁ hG₂ z₁ = z₂ := by
  have h1 := (center_eq_one_or_involution hG₁ z₁).resolve_left hz₁
  have h2 := (center_eq_one_or_involution hG₂ z₂).resolve_left hz₂
  rw [h1, h2]
  unfold centerIsoTwo centerMulEquivZModTwo
  simp [centerInvolution_ne_one hG₁, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

end CenterIso

section IteratedCentralProducts

/-- Internal recursion data bundling carrier, group, finiteness, and extraspeciality for
iterated central products. -/
structure CentralPowData (n : ℕ) where
  /-- Underlying carrier type. -/
  Carrier : Type
  /-- Canonical group structure on `Carrier`. -/
  grp : Group Carrier
  /-- Canonical finiteness proof for `Carrier`. -/
  fin : Finite Carrier
  /-- Extraspeciality of `Carrier` at the prime `2` when `1 ≤ n`. -/
  esp : 1 ≤ n → @IsExtraspecialPGroup 2 Carrier grp

/-- Recursive construction of iterated central products `Base ∘ D_8^{∘(n-1)}`. -/
noncomputable def iterCentralPowData (Base : Type) [Group Base] [Finite Base]
    (hBase : IsExtraspecialPGroup 2 Base) : ∀ n : ℕ, CentralPowData n
  | 0 =>
    { Carrier := PUnit
      grp := inferInstance
      fin := inferInstance
      esp := fun h ↦ by omega }
  | 1 =>
    { Carrier := Base
      grp := inferInstance
      fin := inferInstance
      esp := fun _ ↦ hBase }
  | n + 2 =>
    let prev := iterCentralPowData Base hBase (n + 1)
    let _ := prev.grp
    let _ := prev.fin
    have hprev := prev.esp (Nat.le_add_left 1 n)
    { Carrier := Group.CentralProduct (le_refl _) (le_refl _)
        (centerIsoTwo hprev isExtraspecialPGroup_two_dihedralGroup_four)
      grp := Group.CentralProduct.instGroup _ _ _
      fin := Group.CentralProduct.instFinite _ _ _
      esp := fun _ ↦
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        Group.CentralProduct.isExtraspecialPGroup hprev
          isExtraspecialPGroup_two_dihedralGroup_four _ }

private theorem natCard_iterCentralPow (Base : Type) [Group Base] [Finite Base]
    (hBase : IsExtraspecialPGroup 2 Base) (hCard : Nat.card Base = 8) :
    ∀ {n : ℕ}, 1 ≤ n → Nat.card (iterCentralPowData Base hBase n).Carrier = 2 ^ (2 * n + 1)
  | 0, hn => by omega
  | 1, _ => hCard.trans (by decide)
  | n + 2, _ => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    dsimp only [iterCentralPowData]
    let _ := (iterCentralPowData Base hBase (n + 1)).grp
    let _ := (iterCentralPowData Base hBase (n + 1)).fin
    have hprev := (iterCentralPowData Base hBase (n + 1)).esp (Nat.le_add_left 1 n)
    have ih := natCard_iterCentralPow Base hBase hCard (Nat.le_add_left 1 n)
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup hprev _, ih, DihedralGroup.nat_card]
    have hpow : 2 ^ (2 * (n + 2) + 1) = 2 ^ (2 * (n + 1) + 1) * 4 := by
      rw [show 2 * (n + 2) + 1 = (2 * (n + 1) + 1) + 2 by omega, pow_add]
      norm_num
    omega

/-- Iterated central product $D_8^{\circ n}$, defined as `PUnit` for $n = 0$, `DihedralGroup 4`
for $n = 1$, and $D_8^{\circ (n-1)} \circ D_8$ for $n \ge 2$. -/
noncomputable def D8CentralPow (n : ℕ) : Type :=
  (iterCentralPowData (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four n).Carrier

/-- Canonical group instance on `D8CentralPow n`. -/
noncomputable instance instGroupD8CentralPow (n : ℕ) : Group (D8CentralPow n) :=
  (iterCentralPowData (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four n).grp

/-- Canonical finiteness instance on `D8CentralPow n`. -/
instance instFiniteD8CentralPow (n : ℕ) : Finite (D8CentralPow n) :=
  (iterCentralPowData (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four n).fin

/-- For every $n \ge 1$, $D_8^{\circ n}$ is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_d8CentralPow {n : ℕ} (hn : 1 ≤ n) :
    IsExtraspecialPGroup 2 (D8CentralPow n) :=
  (iterCentralPowData (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four n).esp hn

/-- For every $n \ge 1$, $|D_8^{\circ n}| = 2^{2n+1}$. -/
theorem natCard_d8CentralPow {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (D8CentralPow n) = 2 ^ (2 * n + 1) :=
  natCard_iterCentralPow (DihedralGroup 4) isExtraspecialPGroup_two_dihedralGroup_four
    (by rw [DihedralGroup.nat_card]) hn

/-- Iterated central product $Q_8 \circ D_8^{\circ (n-1)}$, defined as `PUnit` for $n = 0$,
`QuaternionGroup 2` for $n = 1$, and $(Q_8 \circ D_8^{\circ (n-2)}) \circ D_8$ for $n \ge 2$. -/
noncomputable def Q8D8CentralPow (n : ℕ) : Type :=
  (iterCentralPowData (QuaternionGroup 2) isExtraspecialPGroup_two_quaternionGroup_two n).Carrier

/-- Canonical group instance on `Q8D8CentralPow n`. -/
noncomputable instance instGroupQ8D8CentralPow (n : ℕ) : Group (Q8D8CentralPow n) :=
  (iterCentralPowData (QuaternionGroup 2) isExtraspecialPGroup_two_quaternionGroup_two n).grp

/-- Canonical finiteness instance on `Q8D8CentralPow n`. -/
instance instFiniteQ8D8CentralPow (n : ℕ) : Finite (Q8D8CentralPow n) :=
  (iterCentralPowData (QuaternionGroup 2) isExtraspecialPGroup_two_quaternionGroup_two n).fin

/-- For every $n \ge 1$, $Q_8 \circ D_8^{\circ (n-1)}$ is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_q8D8CentralPow {n : ℕ} (hn : 1 ≤ n) :
    IsExtraspecialPGroup 2 (Q8D8CentralPow n) :=
  (iterCentralPowData (QuaternionGroup 2) isExtraspecialPGroup_two_quaternionGroup_two n).esp hn

/-- For every $n \ge 1$, $|Q_8 \circ D_8^{\circ (n-1)}| = 2^{2n+1}$. -/
theorem natCard_q8D8CentralPow {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Q8D8CentralPow n) = 2 ^ (2 * n + 1) :=
  natCard_iterCentralPow (QuaternionGroup 2) isExtraspecialPGroup_two_quaternionGroup_two
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) hn

end IteratedCentralProducts

section CentralProductIso

private abbrev Q8CentralQ8 : Type :=
  Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
      isExtraspecialPGroup_two_quaternionGroup_two)

private noncomputable abbrev inlQ8 : QuaternionGroup 2 →* Q8CentralQ8 :=
  Group.CentralProduct.inl (le_refl _) (le_refl _)
    (centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
      isExtraspecialPGroup_two_quaternionGroup_two)

private noncomputable abbrev inrQ8 : QuaternionGroup 2 →* Q8CentralQ8 :=
  Group.CentralProduct.inr (le_refl _) (le_refl _)
    (centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
      isExtraspecialPGroup_two_quaternionGroup_two)

private abbrev qA (i : ZMod 4) : QuaternionGroup 2 := QuaternionGroup.a i

private abbrev qXA (i : ZMod 4) : QuaternionGroup 2 := QuaternionGroup.xa i

private noncomputable abbrev cQ8 : Q8CentralQ8 := inlQ8 (qA 2)

private lemma mem_center_quaternion_a_two :
    qA 2 ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  intro x
  fin_cases x <;> decide

private lemma inrQ8_a_two_eq_cQ8 : inrQ8 (qA 2) = cQ8 := by
  have hθ : centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
      isExtraspecialPGroup_two_quaternionGroup_two
      ⟨qA 2, mem_center_quaternion_a_two⟩ = ⟨qA 2, mem_center_quaternion_a_two⟩ :=
    centerIsoTwo_apply_of_ne_one _ _ (by decide) (by decide)
  have hcoe := Group.CentralProduct.inl_coe_eq_inr_theta
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
      isExtraspecialPGroup_two_quaternionGroup_two)
    ⟨qA 2, mem_center_quaternion_a_two⟩
  rw [hθ] at hcoe
  exact hcoe.symm

private lemma cQ8_sq : cQ8 ^ 2 = 1 := by
  rw [cQ8, ← map_pow, show qA 2 ^ 2 = 1 by decide, map_one]

private lemma commute_cQ8_inl (x : QuaternionGroup 2) : Commute cQ8 (inlQ8 x) :=
  (show Commute (qA 2) x from
    (Subgroup.mem_center_iff.mp mem_center_quaternion_a_two x).symm).map inlQ8

private lemma commute_cQ8_inr (x : QuaternionGroup 2) : Commute cQ8 (inrQ8 x) :=
  Group.CentralProduct.commute_inl_inr _ _ _ _ _

private lemma d8_hom_aux {u v : Q8CentralQ8} (hu : u * u = 1) (hw : (u * v) * (u * v) = cQ8)
    (hc : cQ8 * cQ8 = 1) (hcu : Commute cQ8 u) (hcw : Commute cQ8 (u * v))
    (huw : u * (u * v) = (u * v) ^ 3 * u) :
    ∀ a b : DihedralGroup 4,
      (match a * b with
       | DihedralGroup.r m => (u * v) ^ m.val
       | DihedralGroup.sr m => u * (u * v) ^ m.val) =
      (match a with
       | DihedralGroup.r m => (u * v) ^ m.val
       | DihedralGroup.sr m => u * (u * v) ^ m.val) *
      (match b with
       | DihedralGroup.r m => (u * v) ^ m.val
       | DihedralGroup.sr m => u * (u * v) ^ m.val) := by
  set w := u * v
  have hw4 : w ^ 4 = 1 := by
    calc w ^ 4 = (w * w) * (w * w) := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
      _ = cQ8 * cQ8 := by rw [hw]
      _ = 1 := hc
  have hw3 : w ^ 3 = cQ8 * w := by
    calc w ^ 3 = (w * w) * w := by rw [pow_three, ← mul_assoc]
      _ = cQ8 * w := by rw [hw]
  have huw' : u * w = cQ8 * (w * u) := by
    rw [huw, hw3, mul_assoc]
  have hcw2 : Commute cQ8 (w ^ 2) := hcw.pow_right 2
  have hcw3 : Commute cQ8 (w ^ 3) := hcw.pow_right 3
  have hw2 : w ^ 2 = cQ8 := by rw [sq, hw]
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hneg4 : ∀ x : ZMod 4, (-x).val = (4 - x.val) % 4 := by decide
  have hc_w : ∀ x, w * (cQ8 * x) = cQ8 * (w * x) := fun x ↦ by
    rw [← mul_assoc, hcw.symm.eq, mul_assoc]
  have hc_u : ∀ x, u * (cQ8 * x) = cQ8 * (u * x) := fun x ↦ by
    rw [← mul_assoc, hcu.symm.eq, mul_assoc]
  have hc_c : ∀ x, cQ8 * (cQ8 * x) = x := fun x ↦ by
    rw [← mul_assoc, hc, one_mul]
  have hu_u : ∀ x, u * (u * x) = x := fun x ↦ by
    rw [← mul_assoc, hu, one_mul]
  have hw_w : ∀ x, w * (w * x) = cQ8 * x := fun x ↦ by
    rw [← mul_assoc, hw]
  have hu_w : ∀ x, u * (w * x) = cQ8 * (w * (u * x)) := fun x ↦ by
    rw [← mul_assoc, huw', mul_assoc, mul_assoc]
  clear_value w
  intro a b
  suffices h1 :
      (match a * b with
       | DihedralGroup.r m => w ^ m.val
       | DihedralGroup.sr m => u * w ^ m.val) * 1 =
      ((match a with
        | DihedralGroup.r m => w ^ m.val
        | DihedralGroup.sr m => u * w ^ m.val) *
       (match b with
        | DihedralGroup.r m => w ^ m.val
        | DihedralGroup.sr m => u * w ^ m.val)) * 1 by
    simpa only [mul_one] using h1
  rcases a with i | i <;> rcases b with j | j <;>
    rcases h4 i with rfl | rfl | rfl | rfl <;>
    rcases h4 j with rfl | rfl | rfl | rfl <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, sub_eq_add_neg, ZMod.val_add, hneg4,
      show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] <;>
    norm_num <;>
    (try simp only [hw2]) <;>
    (try simp only [hw3]) <;>
    repeat (first
      | rw [mul_assoc]
      | rw [hc_w]
      | rw [hc_u]
      | rw [hu_w]
      | rw [hc_c]
      | rw [hu_u]
      | rw [hw_w]
      | rw [hu]
      | rw [hc]
      | rw [hw]
      | rw [huw']
      | rw [hcw.symm.eq]
      | rw [hcu.symm.eq]
      | rw [mul_one])

private noncomputable def d8ToQ8CentralQ8 {u v : Q8CentralQ8} (hu : u * u = 1)
    (hw : (u * v) * (u * v) = cQ8) (hcu : Commute cQ8 u) (hcw : Commute cQ8 (u * v))
    (huw : u * (u * v) = (u * v) ^ 3 * u) :
    DihedralGroup 4 →* Q8CentralQ8 where
  toFun
    | DihedralGroup.r m => (u * v) ^ m.val
    | DihedralGroup.sr m => u * (u * v) ^ m.val
  map_one' := by
    change (u * v) ^ (0 : ZMod 4).val = 1
    simp
  map_mul' a b := d8_hom_aux hu hw (by rw [← sq]; exact cQ8_sq) hcu hcw huw a b

/-- The central product $D_8 \circ D_8$ is isomorphic to $Q_8 \circ Q_8$ (equation `(r1)`). -/
theorem nonempty_mulEquiv_d8_central_d8_q8_central_q8 :
    Nonempty (D8CentralPow 2 ≃* Group.CentralProduct (le_refl _) (le_refl _)
      (centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
        isExtraspecialPGroup_two_quaternionGroup_two)) := by
  let i₁ : Q8CentralQ8 := inlQ8 (qA 1)
  let j₁ : Q8CentralQ8 := inlQ8 (qXA 0)
  let k₁ : Q8CentralQ8 := inlQ8 (qXA 1)
  let i₂ : Q8CentralQ8 := inrQ8 (qA 1)
  let j₂ : Q8CentralQ8 := inrQ8 (qXA 0)
  let k₂ : Q8CentralQ8 := inrQ8 (qXA 1)
  let u₁ : Q8CentralQ8 := i₁ * j₂
  let v₁ : Q8CentralQ8 := i₁ * i₂
  let u₂ : Q8CentralQ8 := j₁ * k₂
  let v₂ : Q8CentralQ8 := k₁ * k₂
  have hc_sq : cQ8 * cQ8 = 1 := by rw [← sq]; exact cQ8_sq
  have hi₁_sq : i₁ * i₁ = cQ8 := by
    rw [← map_mul, show qA 1 * qA 1 = qA 2 by decide]
  have hj₁_sq : j₁ * j₁ = cQ8 := by
    rw [← map_mul, show qXA 0 * qXA 0 = qA 2 by decide]
  have hk₁_sq : k₁ * k₁ = cQ8 := by
    rw [← map_mul, show qXA 1 * qXA 1 = qA 2 by decide]
  have hi₂_sq : i₂ * i₂ = cQ8 := by
    rw [← map_mul, show qA 1 * qA 1 = qA 2 by decide, inrQ8_a_two_eq_cQ8]
  have hj₂_sq : j₂ * j₂ = cQ8 := by
    rw [← map_mul, show qXA 0 * qXA 0 = qA 2 by decide, inrQ8_a_two_eq_cQ8]
  have hk₂_sq : k₂ * k₂ = cQ8 := by
    rw [← map_mul, show qXA 1 * qXA 1 = qA 2 by decide, inrQ8_a_two_eq_cQ8]
  have hcomm12 : ∀ (x y : QuaternionGroup 2), Commute (inlQ8 x) (inrQ8 y) :=
    fun x y ↦ Group.CentralProduct.commute_inl_inr _ _ _ x y
  have hu₁_sq : u₁ * u₁ = 1 := by
    calc (i₁ * j₂) * (i₁ * j₂) = (i₁ * i₁) * (j₂ * j₂) := by
          rw [mul_assoc i₁ j₂ (i₁ * j₂), ← mul_assoc j₂ i₁ j₂, (hcomm12 (qA 1) (qXA 0)).symm.eq]
          simp only [mul_assoc]
          rfl
      _ = cQ8 * cQ8 := by rw [hi₁_sq, hj₂_sq]
      _ = 1 := hc_sq
  have hu₂_sq : u₂ * u₂ = 1 := by
    calc (j₁ * k₂) * (j₁ * k₂) = (j₁ * j₁) * (k₂ * k₂) := by
          rw [mul_assoc j₁ k₂ (j₁ * k₂), ← mul_assoc k₂ j₁ k₂, (hcomm12 (qXA 0) (qXA 1)).symm.eq]
          simp only [mul_assoc]
          rfl
      _ = cQ8 * cQ8 := by rw [hj₁_sq, hk₂_sq]
      _ = 1 := hc_sq
  have hw₁_eq : u₁ * v₁ = cQ8 * k₂ := by
    have hj₂i₂ : j₂ * i₂ = k₂ := by
      rw [← map_mul, show qXA 0 * qA 1 = qXA 1 by decide]
    calc (i₁ * j₂) * (i₁ * i₂) = (i₁ * i₁) * (j₂ * i₂) := by
          rw [mul_assoc i₁ j₂ (i₁ * i₂), ← mul_assoc j₂ i₁ i₂, (hcomm12 (qA 1) (qXA 0)).symm.eq]
          simp only [mul_assoc]
          rfl
      _ = cQ8 * k₂ := by rw [hi₁_sq, hj₂i₂]
  have hw₁_sq : (u₁ * v₁) * (u₁ * v₁) = cQ8 := by
    rw [hw₁_eq]
    calc (cQ8 * k₂) * (cQ8 * k₂) = (cQ8 * cQ8) * (k₂ * k₂) := by
          rw [mul_assoc cQ8 k₂ (cQ8 * k₂), ← mul_assoc k₂ cQ8 k₂, (commute_cQ8_inr (qXA 1)).symm.eq]
          simp only [mul_assoc]
          rfl
      _ = cQ8 := by rw [hc_sq, one_mul, hk₂_sq]
  have hw₂_eq : u₂ * v₂ = i₁ := by
    have hj₁k₁ : j₁ * k₁ = cQ8 * i₁ := by
      rw [← map_mul, ← map_mul, show qXA 0 * qXA 1 = qA 2 * qA 1 by decide]
    calc (j₁ * k₂) * (k₁ * k₂) = (j₁ * k₁) * (k₂ * k₂) := by
          rw [mul_assoc j₁ k₂ (k₁ * k₂), ← mul_assoc k₂ k₁ k₂, (hcomm12 (qXA 1) (qXA 1)).symm.eq]
          simp only [mul_assoc]
          rfl
      _ = (cQ8 * i₁) * cQ8 := by rw [hj₁k₁, hk₂_sq]
      _ = (cQ8 * cQ8) * i₁ := by
          rw [mul_assoc cQ8 i₁ cQ8, show i₁ * cQ8 = cQ8 * i₁ from (commute_cQ8_inl (qA 1)).symm.eq]
          exact (mul_assoc cQ8 cQ8 i₁).symm
      _ = i₁ := by rw [hc_sq, one_mul]
  have hw₂_sq : (u₂ * v₂) * (u₂ * v₂) = cQ8 := by
    rw [hw₂_eq]
    exact hi₁_sq
  have hu₁w₁ : u₁ * (u₁ * v₁) = (u₁ * v₁) ^ 3 * u₁ := by
    have hj₂k₂ : j₂ * k₂ = cQ8 * i₂ := by
      rw [← map_mul, show qXA 0 * qXA 1 = qA 2 * qA 1 by decide,
        map_mul, inrQ8_a_two_eq_cQ8]
    have hk₂j₂ : k₂ * j₂ = i₂ := by
      rw [← map_mul, show qXA 1 * qXA 0 = qA 1 by decide]
    rw [hw₁_eq, pow_three]
    dsimp only [u₁]
    calc (i₁ * j₂) * (cQ8 * k₂) = cQ8 * (i₁ * (j₂ * k₂)) := by
          rw [← mul_assoc (i₁ * j₂) cQ8 k₂, ← ((commute_cQ8_inl (qA 1)).mul_right
            (commute_cQ8_inr (qXA 0))).eq, mul_assoc, mul_assoc]
      _ = cQ8 * (i₁ * (cQ8 * i₂)) := by rw [hj₂k₂]
      _ = (cQ8 * cQ8) * (i₁ * i₂) := by
          rw [← mul_assoc i₁ cQ8 i₂, ← (commute_cQ8_inl (qA 1)).eq]
          simp only [mul_assoc]
          rfl
      _ = (cQ8 * cQ8) * (k₂ * (i₁ * j₂)) := by
          rw [← mul_assoc k₂ i₁ j₂, ← (hcomm12 (qA 1) (qXA 1)).eq, mul_assoc i₁ k₂ j₂, hk₂j₂]
      _ = (cQ8 * k₂) * ((cQ8 * k₂) * (cQ8 * k₂)) * (i₁ * j₂) := by
          have hk₂_3 : (cQ8 * k₂) * ((cQ8 * k₂) * (cQ8 * k₂)) = (cQ8 * cQ8) * k₂ := by
            rw [← mul_assoc (cQ8 * k₂), ← hw₁_eq, hw₁_sq, hw₁_eq, ← mul_assoc cQ8 cQ8 k₂]
          rw [hk₂_3]; simp only [mul_assoc]
  have hu₂w₂ : u₂ * (u₂ * v₂) = (u₂ * v₂) ^ 3 * u₂ := by
    have hj₁i₁ : j₁ * i₁ = k₁ := by
      rw [← map_mul, show qXA 0 * qA 1 = qXA 1 by decide]
    have hi₁j₁ : i₁ * j₁ = cQ8 * k₁ := by
      rw [← map_mul, ← map_mul, show qA 1 * qXA 0 = qA 2 * qXA 1 by decide]
    rw [hw₂_eq, pow_three]
    dsimp only [u₂]
    calc (j₁ * k₂) * i₁ = (j₁ * i₁) * k₂ := by
          rw [mul_assoc j₁ k₂ i₁, (hcomm12 (qA 1) (qXA 1)).symm.eq, ← mul_assoc]
      _ = k₁ * k₂ := by rw [hj₁i₁]
      _ = (cQ8 * cQ8) * (k₁ * k₂) := by rw [hc_sq, one_mul]
      _ = i₁ * ((i₁ * i₁) * (j₁ * k₂)) := by
          have hcomm_ci1 : cQ8 * i₁ = i₁ * cQ8 := (commute_cQ8_inl (qA 1)).eq
          rw [hi₁_sq, ← mul_assoc i₁ cQ8 (j₁ * k₂), ← hcomm_ci1,
            mul_assoc cQ8 i₁ (j₁ * k₂), ← mul_assoc i₁ j₁ k₂, hi₁j₁,
            ← mul_assoc cQ8 (cQ8 * k₁) k₂, ← mul_assoc cQ8 cQ8 k₁,
            mul_assoc (cQ8 * cQ8) k₁ k₂]
      _ = i₁ * (i₁ * i₁) * (j₁ * k₂) := by simp only [mul_assoc]
  let φ₁ : DihedralGroup 4 →* Q8CentralQ8 :=
    d8ToQ8CentralQ8 hu₁_sq hw₁_sq ((commute_cQ8_inl _).mul_right (commute_cQ8_inr _))
      (hw₁_eq ▸ (Commute.refl cQ8).mul_right (commute_cQ8_inr _)) hu₁w₁
  let φ₂ : DihedralGroup 4 →* Q8CentralQ8 :=
    d8ToQ8CentralQ8 hu₂_sq hw₂_sq ((commute_cQ8_inl _).mul_right (commute_cQ8_inr _))
      (hw₂_eq ▸ commute_cQ8_inl _) hu₂w₂
  have hcomm_gen : Commute u₁ u₂ ∧ Commute u₁ v₂ ∧ Commute v₁ u₂ ∧ Commute v₁ v₂ := by
    have hi₁j₁_c : i₁ * j₁ = cQ8 * (j₁ * i₁) := by
      rw [← map_mul, ← map_mul, ← map_mul, show qA 1 * qXA 0 = qA 2 * (qXA 0 * qA 1) by decide]
    have hi₁k₁_c : i₁ * k₁ = cQ8 * (k₁ * i₁) := by
      rw [← map_mul, ← map_mul, ← map_mul, show qA 1 * qXA 1 = qA 2 * (qXA 1 * qA 1) by decide]
    have hj₂k₂_c : j₂ * k₂ = cQ8 * (k₂ * j₂) := by
      rw [← map_mul, ← map_mul, show qXA 0 * qXA 1 = qA 2 * (qXA 1 * qXA 0) by decide,
        map_mul, inrQ8_a_two_eq_cQ8]
    have hi₂k₂_c : i₂ * k₂ = cQ8 * (k₂ * i₂) := by
      rw [← map_mul, ← map_mul, show qA 1 * qXA 1 = qA 2 * (qXA 1 * qA 1) by decide,
        map_mul, inrQ8_a_two_eq_cQ8]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [Commute, SemiconjBy, u₁, u₂]
      calc (i₁ * j₂) * (j₁ * k₂) = (i₁ * j₁) * (j₂ * k₂) := by
            rw [mul_assoc i₁ j₂ (j₁ * k₂), ← mul_assoc j₂ j₁ k₂,
              (hcomm12 (qXA 0) (qXA 0)).symm.eq]
            simp only [mul_assoc]
            rfl
        _ = (cQ8 * (j₁ * i₁)) * (cQ8 * (k₂ * j₂)) := by rw [hi₁j₁_c, hj₂k₂_c]
        _ = (cQ8 * cQ8) * ((j₁ * i₁) * (k₂ * j₂)) := by
            rw [mul_assoc cQ8 (j₁ * i₁), ← mul_assoc (j₁ * i₁) cQ8,
              ← ((commute_cQ8_inl _).mul_right (commute_cQ8_inl _)).eq]
            simp only [mul_assoc]
            rfl
        _ = (j₁ * k₂) * (i₁ * j₂) := by
            rw [hc_sq, one_mul, mul_assoc j₁ i₁ (k₂ * j₂), ← mul_assoc i₁ k₂ j₂,
              (hcomm12 (qA 1) (qXA 1)).eq]
            simp only [mul_assoc]
            rfl
    · dsimp [Commute, SemiconjBy, u₁, v₂]
      calc (i₁ * j₂) * (k₁ * k₂) = (i₁ * k₁) * (j₂ * k₂) := by
            simp only [mul_assoc]
            rw [← mul_assoc j₂ k₁ k₂, (hcomm12 (qXA 1) (qXA 0)).symm.eq, mul_assoc]
        _ = (cQ8 * (k₁ * i₁)) * (cQ8 * (k₂ * j₂)) := by rw [hi₁k₁_c, hj₂k₂_c]
        _ = (cQ8 * cQ8) * ((k₁ * i₁) * (k₂ * j₂)) := by
            rw [mul_assoc cQ8 (k₁ * i₁), ← mul_assoc (k₁ * i₁) cQ8,
              ← ((commute_cQ8_inl _).mul_right (commute_cQ8_inl _)).eq]
            simp only [mul_assoc]
            rfl
        _ = (k₁ * k₂) * (i₁ * j₂) := by
            rw [hc_sq, one_mul]
            simp only [mul_assoc]
            rw [← mul_assoc i₁ k₂ j₂, (hcomm12 (qA 1) (qXA 1)).eq, mul_assoc]
    · dsimp [Commute, SemiconjBy, v₁, u₂]
      calc (i₁ * i₂) * (j₁ * k₂) = (i₁ * j₁) * (i₂ * k₂) := by
            simp only [mul_assoc]
            rw [← mul_assoc i₂ j₁ k₂, (hcomm12 (qXA 0) (qA 1)).symm.eq, mul_assoc]
        _ = (cQ8 * (j₁ * i₁)) * (cQ8 * (k₂ * i₂)) := by rw [hi₁j₁_c, hi₂k₂_c]
        _ = (cQ8 * cQ8) * ((j₁ * i₁) * (k₂ * i₂)) := by
            rw [mul_assoc cQ8 (j₁ * i₁), ← mul_assoc (j₁ * i₁) cQ8,
              ← ((commute_cQ8_inl _).mul_right (commute_cQ8_inl _)).eq]
            simp only [mul_assoc]
            rfl
        _ = (j₁ * k₂) * (i₁ * i₂) := by
            rw [hc_sq, one_mul]
            simp only [mul_assoc]
            rw [← mul_assoc i₁ k₂ i₂, (hcomm12 (qA 1) (qXA 1)).eq, mul_assoc]
    · dsimp [Commute, SemiconjBy, v₁, v₂]
      calc (i₁ * i₂) * (k₁ * k₂) = (i₁ * k₁) * (i₂ * k₂) := by
            simp only [mul_assoc]
            rw [← mul_assoc i₂ k₁ k₂, (hcomm12 (qXA 1) (qA 1)).symm.eq, mul_assoc]
        _ = (cQ8 * (k₁ * i₁)) * (cQ8 * (k₂ * i₂)) := by rw [hi₁k₁_c, hi₂k₂_c]
        _ = (cQ8 * cQ8) * ((k₁ * i₁) * (k₂ * i₂)) := by
            rw [mul_assoc cQ8 (k₁ * i₁), ← mul_assoc (k₁ * i₁) cQ8,
              ← ((commute_cQ8_inl _).mul_right (commute_cQ8_inl _)).eq]
            simp only [mul_assoc]
            rfl
        _ = (k₁ * k₂) * (i₁ * i₂) := by
            rw [hc_sq, one_mul]
            simp only [mul_assoc]
            rw [← mul_assoc i₁ k₂ i₂, (hcomm12 (qA 1) (qXA 1)).eq, mul_assoc]
  have hcomm_φ : ∀ x y : DihedralGroup 4, Commute (φ₁ x) (φ₂ y) := by
    have hcomm_w1_u2 : Commute (u₁ * v₁) u₂ := hcomm_gen.1.mul_left hcomm_gen.2.2.1
    have hcomm_w1_v2 : Commute (u₁ * v₁) v₂ := hcomm_gen.2.1.mul_left hcomm_gen.2.2.2
    have hcomm_w1_w2 : Commute (u₁ * v₁) (u₂ * v₂) := hcomm_w1_u2.mul_right hcomm_w1_v2
    have hcomm_u1_w2 : Commute u₁ (u₂ * v₂) := hcomm_gen.1.mul_right hcomm_gen.2.1
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · exact hcomm_w1_w2.pow_pow i.val j.val
    · exact (hcomm_w1_u2.pow_left i.val).mul_right (hcomm_w1_w2.pow_pow i.val j.val)
    · exact (hcomm_u1_w2.pow_right j.val).mul_left (hcomm_w1_w2.pow_pow i.val j.val)
    · exact (hcomm_gen.1.mul_right (hcomm_u1_w2.pow_right j.val)).mul_left
        ((hcomm_w1_u2.pow_left i.val).mul_right (hcomm_w1_w2.pow_pow i.val j.val))
  let ψ : DihedralGroup 4 × DihedralGroup 4 →* Q8CentralQ8 :=
    { toFun := fun p ↦ φ₁ p.1 * φ₂ p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc (φ₁ p.1 * φ₁ q.1) * (φ₂ p.2 * φ₂ q.2)
            = φ₁ p.1 * ((φ₁ q.1 * φ₂ p.2) * φ₂ q.2) := by simp only [mul_assoc]
          _ = φ₁ p.1 * ((φ₂ p.2 * φ₁ q.1) * φ₂ q.2) := by rw [(hcomm_φ q.1 p.2).eq]
          _ = (φ₁ p.1 * φ₂ p.2) * (φ₁ q.1 * φ₂ q.2) := by simp only [mul_assoc] }
  let θD := centerIsoTwo isExtraspecialPGroup_two_dihedralGroup_four
    isExtraspecialPGroup_two_dihedralGroup_four
  have hker : Subgroup.centralProductDiag (le_refl (Subgroup.center (DihedralGroup 4)))
      (le_refl (Subgroup.center (DihedralGroup 4))) θD ≤ ψ.ker := by
    intro y hy
    rw [Subgroup.mem_centralProductDiag_iff] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [MonoidHom.mem_ker]
    have hmem_r2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
      rw [Subgroup.mem_center_iff]
      intro x
      fin_cases x <;> decide
    rcases center_eq_one_or_involution isExtraspecialPGroup_two_dihedralGroup_four z with h1 | hc'
    · have hz1 : z = 1 := h1
      simp [ψ, hz1]
    · have hr2_ne : (⟨DihedralGroup.r 2, hmem_r2⟩ : ↥(Subgroup.center (DihedralGroup 4))) ≠ 1 := by
        intro h
        have hv : DihedralGroup.r (2 : ZMod 4) = 1 := congrArg Subtype.val h
        revert hv; decide
      have hzr2 : z = ⟨DihedralGroup.r 2, hmem_r2⟩ :=
        hc'.trans ((center_eq_one_or_involution isExtraspecialPGroup_two_dihedralGroup_four
          ⟨DihedralGroup.r 2, hmem_r2⟩).resolve_left hr2_ne).symm
      have hθr2 : θD ⟨DihedralGroup.r 2, hmem_r2⟩ = ⟨DihedralGroup.r 2, hmem_r2⟩ :=
        centerIsoTwo_apply_of_ne_one _ _ hr2_ne hr2_ne
      have hinv_r2 : (DihedralGroup.r (2 : ZMod 4))⁻¹ = DihedralGroup.r 2 := by decide
      have hφ1 : φ₁ (DihedralGroup.r 2) = cQ8 := by
        change (u₁ * v₁) ^ (2 : ZMod 4).val = cQ8
        rw [show (2 : ZMod 4).val = 2 from rfl, sq, hw₁_sq]
      have hφ2 : φ₂ (DihedralGroup.r 2) = cQ8 := by
        change (u₂ * v₂) ^ (2 : ZMod 4).val = cQ8
        rw [show (2 : ZMod 4).val = 2 from rfl, sq, hw₂_sq]
      change φ₁ (z : DihedralGroup 4) * φ₂ ((θD z : DihedralGroup 4))⁻¹ = 1
      rw [hzr2, hθr2, hinv_r2, hφ1, hφ2, hc_sq]
  let mkD2 : DihedralGroup 4 × DihedralGroup 4 →* D8CentralPow 2 := by
    dsimp only [D8CentralPow, instGroupD8CentralPow, iterCentralPowData]
    exact Group.CentralProduct.mkHom (le_refl _) (le_refl _) θD
  let Φ : D8CentralPow 2 →* Q8CentralQ8 := by
    dsimp only [D8CentralPow, instGroupD8CentralPow, iterCentralPowData]
    exact QuotientGroup.lift (Subgroup.centralProductDiag (le_refl _) (le_refl _) θD) ψ hker
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top]
    have hΦ_mk : ∀ p : DihedralGroup 4 × DihedralGroup 4, Φ (mkD2 p) = ψ p := by
      intro p
      dsimp only [Φ, mkD2, D8CentralPow, instGroupD8CentralPow, iterCentralPowData]
      rw [Group.CentralProduct.mkHom_def]
      exact QuotientGroup.lift_mk _ _ _
    have hu₁_mem : u₁ ∈ Φ.range := ⟨mkD2 (DihedralGroup.sr 0, 1), by
      rw [hΦ_mk]; dsimp [ψ]; rw [map_one, mul_one]; simp [φ₁, d8ToQ8CentralQ8]⟩
    have hv₁_mem : v₁ ∈ Φ.range := ⟨mkD2 (DihedralGroup.sr 1, 1), by
      rw [hΦ_mk]; dsimp [ψ]; rw [map_one, mul_one]
      simp [φ₁, d8ToQ8CentralQ8, show (1 : ZMod 4).val = 1 from rfl, u₁, ← mul_assoc, hu₁_sq]⟩
    have hu₂_mem : u₂ ∈ Φ.range := ⟨mkD2 (1, DihedralGroup.sr 0), by
      rw [hΦ_mk]; dsimp [ψ]; rw [map_one, one_mul]; simp [φ₂, d8ToQ8CentralQ8]⟩
    have hv₂_mem : v₂ ∈ Φ.range := ⟨mkD2 (1, DihedralGroup.sr 1), by
      rw [hΦ_mk]; dsimp [ψ]; rw [map_one, one_mul]
      simp [φ₂, d8ToQ8CentralQ8, show (1 : ZMod 4).val = 1 from rfl, u₂, ← mul_assoc, hu₂_sq]⟩
    have hc_mem : cQ8 ∈ Φ.range := by
      rw [← hw₁_sq]
      exact mul_mem (mul_mem hu₁_mem hv₁_mem) (mul_mem hu₁_mem hv₁_mem)
    have hk₂_mem : k₂ ∈ Φ.range := by
      have hk2_eq : k₂ = cQ8 * (u₁ * v₁) := by
        rw [hw₁_eq, ← mul_assoc, hc_sq, one_mul]
      rw [hk2_eq]
      exact mul_mem hc_mem (mul_mem hu₁_mem hv₁_mem)
    have hj₁_mem : j₁ ∈ Φ.range := by
      have hj1_eq : j₁ = u₂ * k₂⁻¹ := by
        dsimp [u₂]; rw [mul_inv_cancel_right]
      rw [hj1_eq]
      exact mul_mem hu₂_mem (inv_mem hk₂_mem)
    have hk₁_mem : k₁ ∈ Φ.range := by
      have hk1_eq : k₁ = v₂ * k₂⁻¹ := by
        dsimp [v₂]; rw [mul_inv_cancel_right]
      rw [hk1_eq]
      exact mul_mem hv₂_mem (inv_mem hk₂_mem)
    have hi₁_mem : i₁ ∈ Φ.range := hw₂_eq ▸ mul_mem hu₂_mem hv₂_mem
    have hj₂_mem : j₂ ∈ Φ.range := by
      have hj2_eq : j₂ = i₁⁻¹ * u₁ := by
        dsimp [u₁]; rw [inv_mul_cancel_left]
      rw [hj2_eq]
      exact mul_mem (inv_mem hi₁_mem) hu₁_mem
    have hi₂_mem : i₂ ∈ Φ.range := by
      have hi2_eq : i₂ = i₁⁻¹ * v₁ := by
        dsimp [v₁]; rw [inv_mul_cancel_left]
      rw [hi2_eq]
      exact mul_mem (inv_mem hi₁_mem) hv₁_mem
    have hq_all : ∀ x : QuaternionGroup 2,
        x = qA 0 ∨ x = qA 1 ∨ x = qA 2 ∨ x = qA 3 ∨
          x = qXA 0 ∨ x = qXA 1 ∨ x = qXA 2 ∨ x = qXA 3 := by decide
    have hinl_le : inlQ8.range ≤ Φ.range := by
      rintro _ ⟨x, rfl⟩
      have ha2 : inlQ8 (qA 2) ∈ Φ.range := by
        rw [show inlQ8 (qA 2) = cQ8 from rfl, ← hi₁_sq]
        exact mul_mem hi₁_mem hi₁_mem
      have ha3 : inlQ8 (qA 3) ∈ Φ.range := by
        rw [show qA 3 = qA 2 * qA 1 by decide, map_mul]
        exact mul_mem ha2 hi₁_mem
      have hxa2 : inlQ8 (qXA 2) ∈ Φ.range := by
        rw [show qXA 2 = qA 2 * qXA 0 by decide, map_mul]
        exact mul_mem ha2 hj₁_mem
      have hxa3 : inlQ8 (qXA 3) ∈ Φ.range := by
        rw [show qXA 3 = qA 2 * qXA 1 by decide, map_mul]
        exact mul_mem ha2 hk₁_mem
      rcases hq_all x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show qA 0 = 1 from rfl, map_one]; exact one_mem _
      · exact hi₁_mem
      · exact ha2
      · exact ha3
      · exact hj₁_mem
      · exact hk₁_mem
      · exact hxa2
      · exact hxa3
    have hinr_le : inrQ8.range ≤ Φ.range := by
      rintro _ ⟨x, rfl⟩
      have ha2 : inrQ8 (qA 2) ∈ Φ.range := by
        rw [inrQ8_a_two_eq_cQ8, ← hi₂_sq]
        exact mul_mem hi₂_mem hi₂_mem
      have ha3 : inrQ8 (qA 3) ∈ Φ.range := by
        rw [show qA 3 = qA 2 * qA 1 by decide, map_mul]
        exact mul_mem ha2 hi₂_mem
      have hxa2 : inrQ8 (qXA 2) ∈ Φ.range := by
        rw [show qXA 2 = qA 2 * qXA 0 by decide, map_mul]
        exact mul_mem ha2 hj₂_mem
      have hxa3 : inrQ8 (qXA 3) ∈ Φ.range := by
        rw [show qXA 3 = qA 2 * qXA 1 by decide, map_mul]
        exact mul_mem ha2 hk₂_mem
      rcases hq_all x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show qA 0 = 1 from rfl, map_one]; exact one_mem _
      · exact hi₂_mem
      · exact ha2
      · exact ha3
      · exact hj₂_mem
      · exact hk₂_mem
      · exact hxa2
      · exact hxa3
    rw [eq_top_iff, ← Group.CentralProduct.inl_range_sup_inr_range_eq_top (le_refl _) (le_refl _) _]
    exact sup_le hinl_le hinr_le
  have hcard_eq : Nat.card (D8CentralPow 2) = Nat.card Q8CentralQ8 := by
    have := two_prime
    rw [natCard_d8CentralPow (by decide : 1 ≤ 2),
      Group.CentralProduct.natCard_of_isExtraspecialPGroup
        isExtraspecialPGroup_two_quaternionGroup_two _,
      Nat.card_eq_fintype_card, QuaternionGroup.card]
    norm_num
  have hbij : Function.Bijective Φ := by
    let _ := Fintype.ofFinite (D8CentralPow 2)
    let _ := Fintype.ofFinite Q8CentralQ8
    exact (Fintype.bijective_iff_surjective_and_card Φ).mpr
      ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
  exact ⟨MulEquiv.ofBijective Φ hbij⟩

end CentralProductIso

section OrderCounts

private lemma sq_eq_one_or_centerInvolution {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) (g : G) :
    g ^ 2 = 1 ∨ g ^ 2 = (centerInvolution hG : G) := by
  have := two_prime
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hmem : g ^ 2 ∈ Subgroup.center G := hP.pow_prime_mem_center hΦ hZ g
  rcases center_eq_one_or_involution hG ⟨g ^ 2, hmem⟩ with h1 | hc
  · left; exact congrArg Subtype.val h1
  · right; exact congrArg Subtype.val hc

private lemma sq_eq_centerInvolution_iff_orderOf_eq_four {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) (g : G) :
    g ^ 2 = (centerInvolution hG : G) ↔ orderOf g = 4 := by
  have hc_ne : (centerInvolution hG : G) ≠ 1 :=
    fun h ↦ centerInvolution_ne_one hG (Subtype.ext h)
  have hc_sq : (centerInvolution hG : G) ^ 2 = 1 :=
    congrArg Subtype.val (centerInvolution_sq hG)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h4 : g ^ 4 = 1 := by
      calc g ^ 4 = (g ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        _ = (centerInvolution hG : G) ^ 2 := by rw [h]
        _ = 1 := hc_sq
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hndvd : ¬ (orderOf g ∣ 2) := fun h2 ↦ hc_ne (h ▸ orderOf_dvd_iff_pow_eq_one.mp h2)
    have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hord : orderOf g <;> simp_all
  · have hne1 : g ^ 2 ≠ 1 := fun h1 ↦ by
      have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h1
      rw [h] at hdvd
      omega
    exact (sq_eq_one_or_centerInvolution hG g).resolve_left hne1

private lemma pow_four_eq_one_of_isExtraspecialPGroup {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) (g : G) : g ^ 4 = 1 := by
  have hc_sq : (centerInvolution hG : G) ^ 2 = 1 :=
    congrArg Subtype.val (centerInvolution_sq hG)
  rcases sq_eq_one_or_centerInvolution hG g with h1 | hc
  · calc g ^ 4 = (g ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      _ = 1 := by rw [h1, one_pow]
  · calc g ^ 4 = (g ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      _ = 1 := by rw [hc, hc_sq]

private lemma orderType_eq_zero_of_not_mem_one_two_four {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) {d : ℕ} (hd : d ∉ ({1, 2, 4} : Finset ℕ)) :
    Monoid.orderType G d = 0 := by
  rw [Monoid.orderType_def]
  have hemp : Monoid.orderSlice d G = ∅ := by
    ext g
    simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
    intro hord
    have hdvd : orderOf g ∣ 4 :=
      orderOf_dvd_of_pow_eq_one (pow_four_eq_one_of_isExtraspecialPGroup hG g)
    have hmem : orderOf g ∈ (4 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at hmem
    exact hd (hord ▸ hmem)
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

private lemma natCard_eq_one_add_orderType_two_add_orderType_four {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) :
    Nat.card G = 1 + Monoid.orderType G 2 + Monoid.orderType G 4 := by
  have hexp4 : Monoid.exponentType G 4 = Nat.card G := by
    rw [Monoid.exponentType_def]
    have huniv : Monoid.powSolSet 4 G = Set.univ := by
      ext g; simp [pow_four_eq_one_of_isExtraspecialPGroup hG g]
    rw [huniv]
    exact Nat.card_congr (Equiv.Set.univ G)
  have hsum := Monoid.exponentType_eq_sum_divisors (M := G) (by decide : 4 ≠ 0)
  rw [hexp4, show (4 : ℕ).divisors = {1, 2, 4} by decide] at hsum
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton,
    Monoid.orderType_one] at hsum
  omega

private lemma exponent_eq_four_of_isExtraspecialPGroup {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) (h4 : 0 < Monoid.orderType G 4) :
    Monoid.exponent G = 4 := by
  have hdvd4 : Monoid.exponent G ∣ 4 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (pow_four_eq_one_of_isExtraspecialPGroup hG)
  rw [Monoid.orderType_def] at h4
  obtain ⟨⟨g, hg⟩⟩ := Nat.card_pos_iff.mp h4
  have h4dvd : 4 ∣ Monoid.exponent G :=
    (Monoid.mem_orderSlice_iff.mp hg) ▸ orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
  exact Nat.dvd_antisymm hdvd4 h4dvd

private lemma orderType_four_of_exponentType_two_four {G : Type*} [Group G] [Finite G] :
    Monoid.orderType G 4 = Monoid.exponentType G 4 - Monoid.exponentType G 2 := by
  have h2 : Monoid.exponentType G 2 = 1 + Monoid.orderType G 2 := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 2 ≠ 0),
      show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide),
      Monoid.orderType_one]
  have h4 : Monoid.exponentType G 4 = 1 + Monoid.orderType G 2 + Monoid.orderType G 4 := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 4 ≠ 0),
      show (4 : ℕ).divisors = {1, 2, 4} by decide]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton,
      Monoid.orderType_one]
    omega
  omega

private lemma orderType_dihedralGroup_four_four :
    Monoid.orderType (DihedralGroup 4) 4 = 2 := by
  have h4 := orderType_four_of_exponentType_two_four (G := DihedralGroup 4)
  have he2 := DihedralGroup.exponentType_eq 4 2
  have he4 := DihedralGroup.exponentType_eq 4 4
  have hev : Even 4 := ⟨2, rfl⟩
  simp [hev] at he2 he4
  omega

/-- In the central product $G \circ D_8$ of a finite extraspecial $2$-group $G$ with $D_8$, the
number of elements of order $4$ satisfies $o_{G \circ D_8}(4) = 2\,o_G(4) + |G|$. -/
theorem orderType_four_centralProduct_dihedralGroup_four {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) :
    Monoid.orderType (Group.CentralProduct (le_refl _) (le_refl _)
      (centerIsoTwo hG isExtraspecialPGroup_two_dihedralGroup_four)) 4 =
      2 * Monoid.orderType G 4 + Nat.card G := by
  classical
  have := two_prime
  let θ := centerIsoTwo hG isExtraspecialPGroup_two_dihedralGroup_four
  let P := Group.CentralProduct (le_refl _) (le_refl _) θ
  have hP : IsExtraspecialPGroup 2 P :=
    Group.CentralProduct.isExtraspecialPGroup hG isExtraspecialPGroup_two_dihedralGroup_four θ
  let π := Group.CentralProduct.mkHom (le_refl _) (le_refl _) θ
  let inlP := Group.CentralProduct.inl (le_refl _) (le_refl _) θ
  let inrP := Group.CentralProduct.inr (le_refl _) (le_refl _) θ
  let cG : G := (centerInvolution hG : G)
  let cP : P := (centerInvolution hP : P)
  have hcG_mem : cG ∈ Subgroup.center G := (centerInvolution hG).2
  have hcG_ne : cG ≠ 1 := fun h ↦ centerInvolution_ne_one hG (Subtype.ext h)
  have hcP_sq : cP ^ 2 = 1 := congrArg Subtype.val (centerInvolution_sq hP)
  have hcP_ne : cP ≠ 1 := fun h ↦ centerInvolution_ne_one hP (Subtype.ext h)
  have hinl_cG : inlP cG = cP := by
    have hmem_P : inlP cG ∈ Subgroup.center P := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨⟨x, y⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ _ θ q
      change π (x, y) * inlP cG = inlP cG * π (x, y)
      rw [show π (x, y) = inlP x * inrP y by
        rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
          Prod.mk_mul_mk, mul_one, one_mul]]
      exact ((Commute.map (Subgroup.mem_center_iff.mp hcG_mem x) inlP).mul_left
        (Group.CentralProduct.commute_inl_inr _ _ θ cG y).symm).eq
    have hne_P : inlP cG ≠ 1 := fun h ↦
      hcG_ne ((injective_iff_map_eq_one inlP).mp (Group.CentralProduct.inl_injective _ _ θ) cG h)
    exact congrArg Subtype.val
      ((center_eq_one_or_involution hP ⟨inlP cG, hmem_P⟩).resolve_left (fun h ↦
        hne_P (congrArg Subtype.val h)))
  have hmem_r2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]; intro x; fin_cases x <;> decide
  have hr2_ne : (⟨DihedralGroup.r 2, hmem_r2⟩ : ↥(Subgroup.center (DihedralGroup 4))) ≠ 1 := by
    intro h
    have hv : DihedralGroup.r (2 : ZMod 4) = 1 := congrArg Subtype.val h
    revert hv; decide
  have hinr_r2 : inrP (DihedralGroup.r 2) = cP := by
    have hθ : θ ⟨cG, hcG_mem⟩ = ⟨DihedralGroup.r 2, hmem_r2⟩ :=
      centerIsoTwo_apply_of_ne_one _ _ (centerInvolution_ne_one hG) hr2_ne
    have h := Group.CentralProduct.inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ ⟨cG, hcG_mem⟩
    rw [hθ] at h
    exact h.symm.trans hinl_cG
  have hord4_iff : ∀ (g : G) (d : DihedralGroup 4),
      orderOf (π (g, d)) = 4 ↔ (orderOf g = 4 ↔ orderOf d ≠ 4) := by
    intro g d
    rw [← sq_eq_centerInvolution_iff_orderOf_eq_four hP]
    have hsq_prod : (π (g, d)) ^ 2 = inlP (g ^ 2) * inrP (d ^ 2) := by
      rw [← map_pow, Prod.pow_mk, show π (g ^ 2, d ^ 2) = inlP (g ^ 2) * inrP (d ^ 2) by
        rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
          Prod.mk_mul_mk, mul_one, one_mul]]
    have hg_cases : (orderOf g = 4 ∧ inlP (g ^ 2) = cP) ∨
        (orderOf g ≠ 4 ∧ inlP (g ^ 2) = 1) := by
      by_cases hg4 : orderOf g = 4
      · left
        refine ⟨hg4, ?_⟩
        rw [(sq_eq_centerInvolution_iff_orderOf_eq_four hG g).mpr hg4, hinl_cG]
      · right
        refine ⟨hg4, ?_⟩
        have h1 := (sq_eq_one_or_centerInvolution hG g).resolve_right
          (mt (sq_eq_centerInvolution_iff_orderOf_eq_four hG g).mp hg4)
        rw [h1, map_one]
    have hd_cases : (orderOf d = 4 ∧ inrP (d ^ 2) = cP) ∨
        (orderOf d ≠ 4 ∧ inrP (d ^ 2) = 1) := by
      by_cases hd4 : orderOf d = 4
      · left
        refine ⟨hd4, ?_⟩
        have hsq := (sq_eq_centerInvolution_iff_orderOf_eq_four
          isExtraspecialPGroup_two_dihedralGroup_four d).mpr hd4
        have hcD : centerInvolution isExtraspecialPGroup_two_dihedralGroup_four =
            ⟨DihedralGroup.r 2, hmem_r2⟩ :=
          ((center_eq_one_or_involution isExtraspecialPGroup_two_dihedralGroup_four
            ⟨DihedralGroup.r 2, hmem_r2⟩).resolve_left hr2_ne).symm
        rw [hsq, hcD, hinr_r2]
      · right
        refine ⟨hd4, ?_⟩
        have h1 := (sq_eq_one_or_centerInvolution
          isExtraspecialPGroup_two_dihedralGroup_four d).resolve_right
          (mt (sq_eq_centerInvolution_iff_orderOf_eq_four
            isExtraspecialPGroup_two_dihedralGroup_four d).mp hd4)
        rw [h1, map_one]
    rw [hsq_prod]
    change _ = cP ↔ _
    rcases hg_cases with ⟨hg4, hgl⟩ | ⟨hg4, hgl⟩ <;>
      rcases hd_cases with ⟨hd4, hdr⟩ | ⟨hd4, hdr⟩ <;>
      simp [hg4, hd4, hgl, hdr, Ne.symm hcP_ne, ← sq, hcP_sq]
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite P
  have hfib_card : ∀ p : P,
      (Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ π x = p)).card = 2 := by
    intro p
    obtain ⟨x₀, hx₀⟩ := Group.CentralProduct.mkHom_surjective _ _ θ p
    let e : {x : G × DihedralGroup 4 // π x = p} ≃ π.ker :=
      { toFun := fun x ↦ ⟨x₀⁻¹ * x.1, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, x.2, hx₀, inv_mul_cancel]⟩
        invFun := fun k ↦ ⟨x₀ * k.1, by
          rw [map_mul, MonoidHom.mem_ker.mp k.2, hx₀, mul_one]⟩
        left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left x₀ x.1)
        right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left x₀ k.1) }
    have hcard_sub : (Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ π x = p)).card =
        Nat.card {x : G × DihedralGroup 4 // π x = p} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard_sub, Nat.card_congr e, Group.CentralProduct.ker_mkHom,
      Subgroup.natCard_centralProductDiag, center_natCard_eq_two hG]
  have hprod_card : (Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ orderOf (π x) = 4)).card =
      2 * Monoid.orderType P 4 := by
    have hbi : Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ orderOf (π x) = 4) =
        (Finset.univ.filter (fun p : P ↦ orderOf p = 4)).biUnion
          (fun p ↦ Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ π x = p)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨π x, h, rfl⟩, fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp⟩
    rw [hbi, Finset.card_biUnion]
    · simp only [hfib_card, Finset.sum_const, smul_eq_mul, mul_comm, Monoid.orderType_def,
        Monoid.orderSlice_def, ← Fintype.card_coe, Nat.card_eq_fintype_card]
      exact congrArg (2 * ·) (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp))
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hD4 : Monoid.orderType (DihedralGroup 4) 4 = 2 := orderType_dihedralGroup_four_four
  have hsplit_card : (Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ orderOf (π x) = 4)).card =
      Monoid.orderType G 4 * 6 + (Nat.card G - Monoid.orderType G 4) * 2 := by
    have hunion : Finset.univ.filter (fun x : G × DihedralGroup 4 ↦ orderOf (π x) = 4) =
        (Finset.univ.filter (fun g : G ↦ orderOf g = 4)) ×ˢ
          (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d ≠ 4)) ∪
        (Finset.univ.filter (fun g : G ↦ orderOf g ≠ 4)) ×ˢ
          (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d = 4)) := by
      ext ⟨g, d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hord4_iff, Finset.mem_union,
        Finset.mem_product]
      tauto
    have hdisj : Disjoint
        ((Finset.univ.filter (fun g : G ↦ orderOf g = 4)) ×ˢ
          (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d ≠ 4)))
        ((Finset.univ.filter (fun g : G ↦ orderOf g ≠ 4)) ×ˢ
          (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d = 4))) := by
      rw [Finset.disjoint_left]
      intro ⟨g, d⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact h2.1.2 h1.1.2
    have hG4 : (Finset.univ.filter (fun g : G ↦ orderOf g = 4)).card = Monoid.orderType G 4 := by
      rw [Monoid.orderType_def, Monoid.orderSlice_def, ← Fintype.card_coe, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    have hGnot4 : (Finset.univ.filter (fun g : G ↦ orderOf g ≠ 4)).card =
        Nat.card G - Monoid.orderType G 4 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
        (fun g : G ↦ orderOf g = 4)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hG4] at htot
      have hcongr : (Finset.univ.filter (fun g : G ↦ orderOf g ≠ 4)).card =
          (Finset.univ.filter (fun g : G ↦ ¬orderOf g = 4)).card :=
        congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
      omega
    have hD4' : (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d = 4)).card = 2 := by
      rw [← hD4, Monoid.orderType_def, Monoid.orderSlice_def, ← Fintype.card_coe,
        Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    have hDnot4 : (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d ≠ 4)).card = 6 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (DihedralGroup 4))) (fun d : DihedralGroup 4 ↦ orderOf d = 4)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, DihedralGroup.nat_card, hD4'] at htot
      have hcongr : (Finset.univ.filter (fun d : DihedralGroup 4 ↦ orderOf d ≠ 4)).card =
          (Finset.univ.filter (fun d : DihedralGroup 4 ↦ ¬orderOf d = 4)).card :=
        congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hG4, hGnot4, hD4', hDnot4]
  have hle : Monoid.orderType G 4 ≤ Nat.card G := by
    have hsum := natCard_eq_one_add_orderType_two_add_orderType_four hG
    omega
  change Monoid.orderType P 4 = _
  omega

private lemma orderType_quaternionGroup_two_four :
    Monoid.orderType (QuaternionGroup 2) 4 = 6 := by
  have h4 := orderType_four_of_exponentType_two_four (G := QuaternionGroup 2)
  have he2 := QuaternionGroup.exponentType_eq 2 2
  have he4 := QuaternionGroup.exponentType_eq 2 4
  simp at he2 he4
  omega

/-- For every $n \ge 1$, the iterated central product $D_8^{\circ n}$ has exponent $4$. -/
theorem exponent_d8CentralPow {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (D8CentralPow n) = 4 := by
  have hG := isExtraspecialPGroup_d8CentralPow hn
  refine exponent_eq_four_of_isExtraspecialPGroup hG ?_
  rcases n with _ | _ | k
  · omega
  · have h4 : Monoid.orderType (D8CentralPow 1) 4 = 2 := orderType_dihedralGroup_four_four
    rw [h4]
    decide
  · have hstep : Monoid.orderType (D8CentralPow (k + 2)) 4 =
        2 * Monoid.orderType (D8CentralPow (k + 1)) 4 + Nat.card (D8CentralPow (k + 1)) := by
      dsimp only [D8CentralPow, instGroupD8CentralPow, instFiniteD8CentralPow, iterCentralPowData]
      exact orderType_four_centralProduct_dihedralGroup_four
        (isExtraspecialPGroup_d8CentralPow (Nat.le_add_left 1 k))
    rw [show k + 1 + 1 = k + 2 by omega, hstep]
    have : 0 < Nat.card (D8CentralPow (k + 1)) := Nat.card_pos
    omega

/-- Exact order sequence counts of $D_8^{\circ n}$ for $n \ge 1$:
$o(1) = 1$, $o(2) = 2^{2n} + 2^n - 1$, $o(4) = 2^{2n} - 2^n$, and $o(d) = 0$ otherwise. -/
theorem lemma_2_1_i {n : ℕ} (hn : 1 ≤ n) :
    Monoid.orderType (D8CentralPow n) 1 = 1 ∧
      Monoid.orderType (D8CentralPow n) 2 = 2 ^ (2 * n) + 2 ^ n - 1 ∧
      Monoid.orderType (D8CentralPow n) 4 = 2 ^ (2 * n) - 2 ^ n ∧
      ∀ d, d ∉ ({1, 2, 4} : Finset ℕ) → Monoid.orderType (D8CentralPow n) d = 0 := by
  have hG := isExtraspecialPGroup_d8CentralPow hn
  have ho4 : Monoid.orderType (D8CentralPow n) 4 = 2 ^ (2 * n) - 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact orderType_dihedralGroup_four_four
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      have hstep : Monoid.orderType (D8CentralPow (m + 2)) 4 =
          2 * Monoid.orderType (D8CentralPow (m + 1)) 4 + Nat.card (D8CentralPow (m + 1)) := by
        dsimp only [D8CentralPow, instGroupD8CentralPow, instFiniteD8CentralPow, iterCentralPowData]
        exact orderType_four_centralProduct_dihedralGroup_four
          (isExtraspecialPGroup_d8CentralPow (Nat.le_add_left 1 m))
      rw [show m + 1 + 1 = m + 2 by omega, hstep,
        ih (isExtraspecialPGroup_d8CentralPow (Nat.le_add_left 1 m)), natCard_d8CentralPow hk]
      have hp1 : 2 ^ (m + 1) ≤ 2 ^ (2 * (m + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ (2 * (m + 2)) = 2 * 2 ^ (2 * (m + 1)) + 2 ^ (2 * (m + 1) + 1) := by
        rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega, pow_succ, pow_succ]
        omega
      have hp3 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
  have hcard := natCard_eq_one_add_orderType_two_add_orderType_four hG
  rw [natCard_d8CentralPow hn, ho4] at hcard
  have hp1 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ]; omega
  refine ⟨Monoid.orderType_one _, ?_, ho4,
    fun d hd ↦ orderType_eq_zero_of_not_mem_one_two_four hG hd⟩
  omega

/-- For every $n \ge 1$, the iterated central product $Q_8 \circ D_8^{\circ (n-1)}$ has
exponent $4$. -/
theorem exponent_q8D8CentralPow {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (Q8D8CentralPow n) = 4 := by
  have hG := isExtraspecialPGroup_q8D8CentralPow hn
  refine exponent_eq_four_of_isExtraspecialPGroup hG ?_
  rcases n with _ | _ | k
  · omega
  · have h4 : Monoid.orderType (Q8D8CentralPow 1) 4 = 6 := orderType_quaternionGroup_two_four
    rw [h4]
    decide
  · have hstep : Monoid.orderType (Q8D8CentralPow (k + 2)) 4 =
        2 * Monoid.orderType (Q8D8CentralPow (k + 1)) 4 + Nat.card (Q8D8CentralPow (k + 1)) := by
      dsimp only [Q8D8CentralPow, instGroupQ8D8CentralPow, instFiniteQ8D8CentralPow,
        iterCentralPowData]
      exact orderType_four_centralProduct_dihedralGroup_four
        (isExtraspecialPGroup_q8D8CentralPow (Nat.le_add_left 1 k))
    rw [show k + 1 + 1 = k + 2 by omega, hstep]
    have : 0 < Nat.card (Q8D8CentralPow (k + 1)) := Nat.card_pos
    omega

/-- Exact order sequence counts of $Q_8 \circ D_8^{\circ (n-1)}$ for $n \ge 1$:
$o(1) = 1$, $o(2) = 2^{2n} - 2^n - 1$, $o(4) = 2^{2n} + 2^n$, and $o(d) = 0$ otherwise. -/
theorem lemma_2_1_ii {n : ℕ} (hn : 1 ≤ n) :
    Monoid.orderType (Q8D8CentralPow n) 1 = 1 ∧
      Monoid.orderType (Q8D8CentralPow n) 2 = 2 ^ (2 * n) - 2 ^ n - 1 ∧
      Monoid.orderType (Q8D8CentralPow n) 4 = 2 ^ (2 * n) + 2 ^ n ∧
      ∀ d, d ∉ ({1, 2, 4} : Finset ℕ) → Monoid.orderType (Q8D8CentralPow n) d = 0 := by
  have hG := isExtraspecialPGroup_q8D8CentralPow hn
  have ho4 : Monoid.orderType (Q8D8CentralPow n) 4 = 2 ^ (2 * n) + 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact orderType_quaternionGroup_two_four
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      have hstep : Monoid.orderType (Q8D8CentralPow (m + 2)) 4 =
          2 * Monoid.orderType (Q8D8CentralPow (m + 1)) 4 + Nat.card (Q8D8CentralPow (m + 1)) := by
        dsimp only [Q8D8CentralPow, instGroupQ8D8CentralPow, instFiniteQ8D8CentralPow,
          iterCentralPowData]
        exact orderType_four_centralProduct_dihedralGroup_four
          (isExtraspecialPGroup_q8D8CentralPow (Nat.le_add_left 1 m))
      rw [show m + 1 + 1 = m + 2 by omega, hstep,
        ih (isExtraspecialPGroup_q8D8CentralPow (Nat.le_add_left 1 m)), natCard_q8D8CentralPow hk]
      have hp2 : 2 ^ (2 * (m + 2)) = 2 * 2 ^ (2 * (m + 1)) + 2 ^ (2 * (m + 1) + 1) := by
        rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega, pow_succ, pow_succ]
        omega
      have hp3 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
  have hcard := natCard_eq_one_add_orderType_two_add_orderType_four hG
  rw [natCard_q8D8CentralPow hn, ho4] at hcard
  have hp1 : 2 ^ n + 1 ≤ 2 ^ (2 * n) := by
    have : 2 ^ (n + 1) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at this
    omega
  have hp2 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ]; omega
  refine ⟨Monoid.orderType_one _, ?_, ho4,
    fun d hd ↦ orderType_eq_zero_of_not_mem_one_two_four hG hd⟩
  omega

end OrderCounts

end Papers.arxiv_2610_24950

end
