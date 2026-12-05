module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Papers.arxiv_2606_08591.Defs

import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Transfer
import Papers.arxiv_2606_08591.SplitExtension

/-!
# Normal Subgroups of Finite Groups with Cyclic Sylow Subgroups

This module formalizes Section 3 of Prashun Kumar, *On the normal subgroups of a split extension*
(`arXiv:2606.08591`), establishing the metacyclic presentation of finite groups whose Sylow
subgroups are all cyclic (`IsZGroup`, called "`C`-groups" in the paper) and classifying all normal
subgroups of every finite `IsZGroup` strictly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08591».orderOf_cGroupGenA`, `Papers.«arxiv-2606.08591».orderOf_cGroupGenX`,
  `Papers.«arxiv-2606.08591».cGroupGenX_conj_cGroupGenA`,
  `Papers.«arxiv-2606.08591».zpowers_cGroupGenA_sup_zpowers_cGroupGenX`: presentation identities.
* `Papers.«arxiv-2606.08591».commutator_cGroupSemidirect_eq`,
  `Papers.«arxiv-2606.08591».isMulCommutative_cGroupSemidirect_iff_eq_one_and_zero`: commutator
  and abelian/cyclic criteria for `cGroupSemidirect m l r hr`.
* `Papers.«arxiv-2606.08591».isZGroup_cGroupSemidirect_iff`,
  `Papers.«arxiv-2606.08591».exists_mulEquiv_cGroupSemidirect_of_isZGroup`:
  Holder-Burnside-Zassenhaus characterization and metacyclic presentation of finite `C`-groups.
* `Papers.«arxiv-2606.08591».thm_normal_subgroups_cGroupSemidirect`,
  `Papers.«arxiv-2606.08591».thm_normal_subgroups_cGroupSemidirect_of_coprime`,
  `Papers.«arxiv-2606.08591».thm_normal_subgroups_of_isZGroup`: classification of normal
  subgroups.
* `Papers.«arxiv-2606.08591».nonvacuity_cGroupSemidirect_order_21`,
  `Papers.«arxiv-2606.08591».nonvacuity_cGroupSemidirect_all_three_branches`: concrete non-abelian
  `C`-groups of orders `21` and `63`.

## Source correspondence

* Section 3 opening paragraphs (lines 271-278) -> `orderOf_cGroupGenA`, `orderOf_cGroupGenX`,
  `cGroupGenX_conj_cGroupGenA`, `zpowers_cGroupGenA_sup_zpowers_cGroupGenX`,
  `isMulCommutative_cGroupSemidirect_iff_eq_one_and_zero`, `isZGroup_cGroupSemidirect_iff`,
  `exists_mulEquiv_cGroupSemidirect_of_isZGroup`
* Theorem 3.1 (lines 283-303) -> `thm_normal_subgroups_cGroupSemidirect`,
  `thm_normal_subgroups_cGroupSemidirect_of_coprime`, `thm_normal_subgroups_of_isZGroup`,
  `exists_int_dvd_modEq_pow_sub_one_iff`
-/

public section

namespace Papers.arxiv_2606_08591

open SemidirectProduct
open scoped commutatorElement Pointwise

private lemma pow_sub_one_eq_mul_sub_one {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ y : R, x ^ n - 1 = y * (x - 1) := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨x * y + 1, by calc
      x ^ (n + 1) - 1 = x * (x ^ n - 1) + (x - 1) := by ring
      _ = x * (y * (x - 1)) + (x - 1) := by rw [hy]
      _ = (x * y + 1) * (x - 1) := by ring⟩

private lemma zpowers_ofAdd_one_eq_top (n : ℕ) :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun y ↦ ?_
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
  exact ⟨z, Multiplicative.toAdd.injective (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
    mul_one, hz])⟩

/-! ### Presentation, Commutator, and Abelian Criterion for `cGroupSemidirect` -/

section Presentation

variable (m l r : ℕ) [NeZero l] (hr : r ^ l ≡ 1 [MOD m])

private lemma toAdd_cGroupAction_ofAdd_natCast (j : ℕ) (z : Multiplicative (ZMod m)) :
    Multiplicative.toAdd (cGroupAction m l r hr (Multiplicative.ofAdd (j : ZMod l)) z) =
      (r : ZMod m) ^ j * Multiplicative.toAdd z := by
  rw [toAdd_cGroupAction_apply, toAdd_ofAdd, ZMod.val_natCast]
  have hpow : (r : ZMod m) ^ l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (r ^ l) 1 m).mpr hr
  have hj : (r : ZMod m) ^ j = (r : ZMod m) ^ (j % l) := by
    conv_lhs => rw [← Nat.mod_add_div j l, pow_add, pow_mul, hpow, one_pow, mul_one]
  rw [hj]

private lemma cGroupAction_mem_subgroup (N' : Subgroup (Multiplicative (ZMod m)))
    (q : Multiplicative (ZMod l)) {n : Multiplicative (ZMod m)} (hn : n ∈ N') :
    cGroupAction m l r hr q n ∈ N' := by
  have heq : cGroupAction m l r hr q n = n ^ (r ^ (Multiplicative.toAdd q).val) :=
    Multiplicative.toAdd.injective
      (by rw [toAdd_cGroupAction_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_pow])
  exact heq ▸ N'.pow_mem hn _

/-- Cardinality of `cGroupSemidirect m l r hr` for `m ≥ 1` and `l ≥ 1`. -/
theorem natCard_cGroupSemidirect [NeZero m] :
    Nat.card (cGroupSemidirect m l r hr) = m * l := by simp [SemidirectProduct.card]

private lemma cGroupGenA_pow (j : ℕ) :
    cGroupGenA m l r hr ^ j = inl (Multiplicative.ofAdd (j : ZMod m)) := by
  rw [cGroupGenA_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

private lemma cGroupGenX_pow (j : ℕ) :
    cGroupGenX m l r hr ^ j = inr (Multiplicative.ofAdd (j : ZMod l)) := by
  rw [cGroupGenX_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- Defining relation `a ^ m = 1` in `cGroupSemidirect m l r hr`. -/
@[simp] theorem cGroupGenA_pow_self : cGroupGenA m l r hr ^ m = 1 := by
  rw [cGroupGenA_pow, ZMod.natCast_self, ofAdd_zero, map_one]

/-- Defining relation `x ^ l = 1` in `cGroupSemidirect m l r hr`. -/
@[simp] theorem cGroupGenX_pow_self : cGroupGenX m l r hr ^ l = 1 := by
  rw [cGroupGenX_pow, ZMod.natCast_self, ofAdd_zero, map_one]

/-- The order of the canonical normal generator `a` in `cGroupSemidirect m l r hr` is `m`. -/
@[simp] theorem orderOf_cGroupGenA : orderOf (cGroupGenA m l r hr) = m := by
  rw [cGroupGenA_def, orderOf_injective inl inl_injective, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]

/-- The order of the canonical complementing generator `x` in `cGroupSemidirect m l r hr` is `l`.
-/
@[simp] theorem orderOf_cGroupGenX : orderOf (cGroupGenX m l r hr) = l := by
  rw [cGroupGenX_def, orderOf_injective inr inr_injective, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]

/-- Defining conjugation relation `x * a * x⁻¹ = a ^ r` in `cGroupSemidirect m l r hr`. -/
theorem cGroupGenX_conj_cGroupGenA :
    cGroupGenX m l r hr * cGroupGenA m l r hr * (cGroupGenX m l r hr)⁻¹ =
      cGroupGenA m l r hr ^ r := by
  rw [cGroupGenA_pow, cGroupGenX_def, ← map_inv, cGroupGenA_def]
  ext
  · simp only [mul_left, left_inr, right_inr, left_inl, one_mul, mul_one, map_one, toAdd_ofAdd]
    rw [← Nat.cast_one (R := ZMod l), toAdd_cGroupAction_ofAdd_natCast, pow_one, toAdd_ofAdd,
      mul_one]
  · simp

private lemma zpowers_cGroupGenA_eq_map_top :
    Subgroup.zpowers (cGroupGenA m l r hr) =
      (⊤ : Subgroup (Multiplicative (ZMod m))).map inl := by
  rw [cGroupGenA_def, ← MonoidHom.map_zpowers, zpowers_ofAdd_one_eq_top]

/-- The elements `a` and `x` generate `cGroupSemidirect m l r hr`. -/
theorem zpowers_cGroupGenA_sup_zpowers_cGroupGenX :
    Subgroup.zpowers (cGroupGenA m l r hr) ⊔ Subgroup.zpowers (cGroupGenX m l r hr) = ⊤ := by
  rw [zpowers_cGroupGenA_eq_map_top, cGroupGenX_def, ← MonoidHom.map_zpowers,
    zpowers_ofAdd_one_eq_top, ← semiProdSubgroup_def, semiProdSubgroup_top_top]

/-- Expressing `semiProdSubgroup` of cyclic subgroups generated by `m₁` and `l₁` in terms of
powers of the canonical generators `a` and `x`. -/
theorem semiProdSubgroup_cGroupAction_zpowers_eq (m₁ l₁ : ℕ) :
    semiProdSubgroup (cGroupAction m l r hr)
        (Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod m)))
        (Subgroup.zpowers (Multiplicative.ofAdd (l₁ : ZMod l))) =
      Subgroup.zpowers (cGroupGenA m l r hr ^ m₁) ⊔
        Subgroup.zpowers (cGroupGenX m l r hr ^ l₁) := by
  rw [semiProdSubgroup_def, MonoidHom.map_zpowers, MonoidHom.map_zpowers, cGroupGenA_pow,
    cGroupGenX_pow]

/-- The derived subgroup of `cGroupSemidirect m l r hr` is the cyclic subgroup of
`Multiplicative (ZMod m)` generated by `(r : ZMod m) - 1`. -/
theorem commutator_cGroupSemidirect_eq :
    _root_.commutator (cGroupSemidirect m l r hr) =
      (Subgroup.zpowers (Multiplicative.ofAdd ((r : ZMod m) - 1))).map inl := by
  refine le_antisymm ?_ ?_
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    rintro g₁ - g₂ -
    have hright : (⁅g₁, g₂⁆).right = 1 := by simp [commutatorElement_def]
    have hl := congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.left)
      (by simp [commutatorElement_def, mul_assoc] : g₁ * g₂ = ⁅g₁, g₂⁆ * (g₂ * g₁))
    simp only [Function.comp_apply, mul_left, hright, map_one, MulAut.one_apply, toAdd_mul,
      toAdd_cGroupAction_apply] at hl
    have hleft_eq : Multiplicative.toAdd (⁅g₁, g₂⁆).left =
        ((r : ZMod m) ^ (Multiplicative.toAdd g₁.right).val - 1) * Multiplicative.toAdd g₂.left -
        ((r : ZMod m) ^ (Multiplicative.toAdd g₂.right).val - 1) * Multiplicative.toAdd g₁.left :=
      add_right_cancel (b := Multiplicative.toAdd g₂.left +
        (r : ZMod m) ^ (Multiplicative.toAdd g₂.right).val * Multiplicative.toAdd g₁.left)
        (by rw [← hl]; ring)
    obtain ⟨y₁, hy₁⟩ :=
      pow_sub_one_eq_mul_sub_one (r : ZMod m) (Multiplicative.toAdd g₁.right).val
    obtain ⟨y₂, hy₂⟩ :=
      pow_sub_one_eq_mul_sub_one (r : ZMod m) (Multiplicative.toAdd g₂.right).val
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective
      (y₁ * Multiplicative.toAdd g₂.left - y₂ * Multiplicative.toAdd g₁.left)
    refine ⟨(⁅g₁, g₂⁆).left, ⟨z, Multiplicative.toAdd.injective ?_⟩,
      SemidirectProduct.ext rfl hright.symm⟩
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hz, hleft_eq, hy₁, hy₂]; ring
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap]
    have hmem : ⁅(cGroupGenA m l r hr)⁻¹, cGroupGenX m l r hr⁆ ∈
        _root_.commutator (cGroupSemidirect m l r hr) :=
      Subgroup.commutator_mem_commutator trivial trivial
    have heq : ⁅(cGroupGenA m l r hr)⁻¹, cGroupGenX m l r hr⁆ =
        inl (Multiplicative.ofAdd ((r : ZMod m) - 1)) := by
      calc ⁅(cGroupGenA m l r hr)⁻¹, cGroupGenX m l r hr⁆
          = (cGroupGenA m l r hr)⁻¹ * (cGroupGenX m l r hr * cGroupGenA m l r hr *
              (cGroupGenX m l r hr)⁻¹) := by simp [commutatorElement_def, mul_assoc]
        _ = (cGroupGenA m l r hr)⁻¹ * cGroupGenA m l r hr ^ r :=
            congr_arg _ (cGroupGenX_conj_cGroupGenA m l r hr)
        _ = inl (Multiplicative.ofAdd ((r : ZMod m) - 1)) := by
            rw [cGroupGenA_pow, cGroupGenA_def, ← map_inv, ← map_mul]
            exact congr_arg inl
              (Multiplicative.toAdd.injective (by simp [sub_eq_add_neg, add_comm]))
    rwa [heq] at hmem

private lemma isMulCommutative_cGroupSemidirect_iff :
    IsMulCommutative (cGroupSemidirect m l r hr) ↔ (r : ZMod m) = 1 := by
  have hcomm_bot : IsMulCommutative (cGroupSemidirect m l r hr) ↔
      _root_.commutator (cGroupSemidirect m l r hr) = ⊥ :=
    ⟨fun _ ↦ by
      rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact fun x _ y _ ↦ mul_comm' y x,
     fun hbot ↦ ⟨⟨fun x y ↦ commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator trivial trivial))⟩⟩⟩
  rw [hcomm_bot, commutator_cGroupSemidirect_eq,
    Subgroup.map_eq_bot_iff_of_injective _ inl_injective, Subgroup.zpowers_eq_bot,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd, toAdd_one, sub_eq_zero]

/-- Under `IsUnit ((r : ZMod m) - 1)`, `cGroupSemidirect m l r hr` (`m ≥ 1`) is commutative if and
only if `m = 1`. -/
theorem isMulCommutative_cGroupSemidirect_iff_eq_one [NeZero m]
    (hu : IsUnit ((r : ZMod m) - 1)) :
    IsMulCommutative (cGroupSemidirect m l r hr) ↔ m = 1 := by
  rw [isMulCommutative_cGroupSemidirect_iff]
  refine ⟨fun hr1 ↦ ?_, fun hm ↦ hm ▸ Subsingleton.elim _ _⟩
  rw [hr1, sub_self] at hu
  have _ : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one (hu.mul_left_inj.mp (by simp))
  simpa using (Nat.card_unique : Nat.card (ZMod m) = 1)

/-- Under `r < m` and `IsUnit ((r : ZMod m) - 1)`, `cGroupSemidirect m l r hr` (`m ≥ 1`) is
commutative if and only if `m = 1 ∧ r = 0`. -/
theorem isMulCommutative_cGroupSemidirect_iff_eq_one_and_zero [NeZero m]
    (hr_lt : r < m) (hu : IsUnit ((r : ZMod m) - 1)) :
    IsMulCommutative (cGroupSemidirect m l r hr) ↔ m = 1 ∧ r = 0 := by
  rw [isMulCommutative_cGroupSemidirect_iff_eq_one m l r hr hu]; omega

/-- Under `r < m` and `IsUnit ((r : ZMod m) - 1)`, `cGroupSemidirect m l r hr` (`m ≥ 1`) is cyclic
if and only if `m = 1 ∧ r = 0`. -/
theorem isCyclic_cGroupSemidirect_iff_eq_one_and_zero [NeZero m]
    (hr_lt : r < m) (hu : IsUnit ((r : ZMod m) - 1)) :
    IsCyclic (cGroupSemidirect m l r hr) ↔ m = 1 ∧ r = 0 := by
  refine ⟨fun hcyc ↦ ?_, ?_⟩
  · let _ := hcyc.commGroup
    exact (isMulCommutative_cGroupSemidirect_iff_eq_one_and_zero m l r hr hr_lt hu).mp
      inferInstance
  · rintro ⟨rfl, rfl⟩
    refine isCyclic_of_injective (rightHom : cGroupSemidirect 1 l 0 hr →* Multiplicative (ZMod l))
      (fun x y hxy ↦ SemidirectProduct.ext (Subsingleton.elim _ _) hxy)

end Presentation

/-! ### Holder-Burnside-Zassenhaus Characterization of Finite `C`-Groups -/

section HolderBurnsideZassenhaus

private instance instIsCyclicMultiplicativeZMod (n : ℕ) : IsCyclic (Multiplicative (ZMod n)) :=
  isAddCyclic_additive_iff.mp (by infer_instance)

/-- For `m, l ≥ 1` and `r ^ l ≡ 1 [MOD m]`, all Sylow subgroups of `cGroupSemidirect m l r hr` are
cyclic (`IsZGroup`, called a "`C`-group" in the paper) if and only if `m` and `l` are coprime. -/
theorem isZGroup_cGroupSemidirect_iff (m l r : ℕ) [NeZero m] [NeZero l]
    (hr : r ^ l ≡ 1 [MOD m]) :
    IsZGroup (cGroupSemidirect m l r hr) ↔ Nat.Coprime m l := by
  refine ⟨fun hZ ↦ ?_, fun hcop ↦ ?_⟩
  · let G := cGroupSemidirect m l r hr
    have _ : Finite G := Finite.of_equiv _ equivProd.symm
    have hA_cyc : IsCyclic (Group.Abelianization G) := IsZGroup.isCyclic_abelianization
    have hL_pos : 0 < m.lcm l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne l))
    let ψ_pow : G →* Group.Abelianization G :=
      (powMonoidHom (m.lcm l)).comp Group.Abelianization.of
    have hker_top : ψ_pow.ker = ⊤ := by
      rw [eq_top_iff, ← zpowers_cGroupGenA_sup_zpowers_cGroupGenX m l r hr]
      refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
      · obtain ⟨k, hk⟩ := Nat.dvd_lcm_left m l
        change (Group.Abelianization.of (cGroupGenA m l r hr)) ^ (m.lcm l) = 1
        rw [← map_pow, hk, pow_mul, cGroupGenA_pow_self, one_pow, map_one]
      · obtain ⟨k, hk⟩ := Nat.dvd_lcm_right m l
        change (Group.Abelianization.of (cGroupGenX m l r hr)) ^ (m.lcm l) = 1
        rw [← map_pow, hk, pow_mul, cGroupGenX_pow_self, one_pow, map_one]
    obtain ⟨g, hg_ord⟩ := hA_cyc.exists_ofOrder_eq_natCard
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep g
    have hA_dvd_L : Nat.card (Group.Abelianization G) ∣ m.lcm l :=
      hg_ord ▸ orderOf_dvd_of_pow_eq_one
        (MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top g₀ : g₀ ∈ ψ_pow.ker))
    have hgcd_dvd_comm : m.gcd l ∣ Nat.card (_root_.commutator G) := by
      have hdvd : m.gcd l * m.lcm l ∣ Nat.card (_root_.commutator G) * m.lcm l := by
        calc m.gcd l * m.lcm l = m * l := Nat.gcd_mul_lcm m l
          _ = Nat.card G := (natCard_cGroupSemidirect m l r hr).symm
          _ = Nat.card (_root_.commutator G) * (_root_.commutator G).index :=
            (_root_.commutator G).card_mul_index.symm
          _ = Nat.card (_root_.commutator G) * Nat.card (Group.Abelianization G) := by
            rw [Subgroup.index_eq_card]; rfl
          _ ∣ Nat.card (_root_.commutator G) * m.lcm l := Nat.mul_dvd_mul_left _ hA_dvd_L
      exact (Nat.mul_dvd_mul_iff_right hL_pos).mp hdvd
    obtain ⟨c, hc⟩ : Nat.card (_root_.commutator G) ∣ m := by
      rw [commutator_cGroupSemidirect_eq, Subgroup.card_map_of_injective inl_injective]
      simpa using
        (Subgroup.zpowers (Multiplicative.ofAdd ((r : ZMod m) - 1))).card_subgroup_dvd_card
    have hl_dvd_idx : l ∣ (_root_.commutator G).index :=
      ⟨c, Nat.mul_left_cancel Nat.card_pos <| by
        rw [(_root_.commutator G).card_mul_index, natCard_cGroupSemidirect]
        conv_lhs => rw [hc]
        ring⟩
    have hcop_comm := IsZGroup.coprime_commutator_index G
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp (hcop_comm.gcd_eq_one ▸
      Nat.dvd_gcd hgcd_dvd_comm ((Nat.gcd_dvd_right m l).trans hl_dvd_idx)))
  · exact isZGroup_of_coprime SemidirectProduct.range_inl_eq_ker_rightHom.ge (by simpa using hcop)

/-- In any finite group whose Sylow subgroups are all cyclic (`IsZGroup`, called a "`C`-group"
in the paper), the commutator subgroup has odd order. -/
theorem odd_card_commutator_of_isZGroup {G : Type*} [Group G] [Finite G] (hG : IsZGroup G) :
    Odd (Nat.card (_root_.commutator G)) := by
  rw [Nat.odd_iff]; by_contra hnot
  have h2 : 2 ∣ Nat.card (_root_.commutator G) := by
    have hpos : 0 < Nat.card (_root_.commutator G) := Nat.card_pos; omega
  have h2G : 2 ∣ Nat.card G := h2.trans (_root_.commutator G).card_subgroup_dvd_card
  have hleG : 2 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos h2G
  have hmin : (Nat.card G).minFac = 2 :=
    le_antisymm (Nat.minFac_le_of_dvd (by decide) h2G) (Nat.minFac_prime (by omega)).two_le
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : IsCyclic P := inferInstance
  let _ := hP.commGroup
  let f := MonoidHom.transferSylow P (hP.normalizer_le_centralizer hmin)
  exact MonoidHom.not_dvd_card_ker_transferSylow P (hP.normalizer_le_centralizer hmin)
    (h2.trans (Subgroup.card_dvd_of_le (Group.Abelianization.commutator_le_ker f)))

/-- Holder-Burnside-Zassenhaus theorem: every finite `IsZGroup` (called a "`C`-group" in the
paper) `G` has cyclic derived subgroup `commutator G` of odd order `m` coprime to
`l = (commutator G).index`, cyclic quotient `G ⧸ commutator G` of order `l`, and is isomorphic to
`cGroupSemidirect m l r hr` for some `r < m` satisfying `r ^ l ≡ 1 [MOD m]` and
`IsUnit ((r : ZMod m) - 1)`. -/
theorem exists_mulEquiv_cGroupSemidirect_of_isZGroup {G : Type*} [Group G] [Finite G]
    (hG : IsZGroup G) :
    IsCyclic (_root_.commutator G) ∧ IsCyclic (G ⧸ _root_.commutator G) ∧
    Odd (Nat.card (_root_.commutator G)) ∧
    Nat.Coprime (Nat.card (_root_.commutator G)) (_root_.commutator G).index ∧
    ∃ (m l r : ℕ) (_ : NeZero m) (_ : NeZero l) (hr : r ^ l ≡ 1 [MOD m]),
      m = Nat.card (_root_.commutator G) ∧ l = (_root_.commutator G).index ∧
      r < m ∧ Nat.Coprime m l ∧ Odd m ∧ IsUnit ((r : ZMod m) - 1) ∧
      Nonempty (cGroupSemidirect m l r hr ≃* G) := by
  have hcyc_comm := IsZGroup.isCyclic_commutator G
  have hcyc_quot := IsZGroup.isCyclic_abelianization (G := G)
  have hodd := odd_card_commutator_of_isZGroup hG
  have hcop := IsZGroup.coprime_commutator_index G
  let m : ℕ := Nat.card (_root_.commutator G)
  let l : ℕ := (_root_.commutator G).index
  have hm_ne : NeZero m := ⟨Nat.card_pos.ne'⟩
  have hl_ne : NeZero l := ⟨Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have he_quot : G ⧸ _root_.commutator G ≃* H := hH.symm.QuotientMulEquiv
  have hH_cyc : IsCyclic H := isCyclic_of_surjective _ he_quot.surjective
  have hH_card : Nat.card H = l :=
    (Nat.card_congr he_quot.symm.toEquiv).trans (_root_.commutator G).index_eq_card.symm
  obtain ⟨gN, hgN⟩ := hcyc_comm.exists_generator
  obtain ⟨gH, hgH⟩ := hH_cyc.exists_generator
  let eN : Multiplicative (ZMod m) ≃* _root_.commutator G := zmodMulEquivOfGenerator hgN rfl
  let eH : Multiplicative (ZMod l) ≃* H := zmodMulEquivOfGenerator hgH hH_card
  let ψ : Multiplicative (ZMod l) →* MulAut (Multiplicative (ZMod m)) :=
    MonoidHom.comp (MulAut.congr eN.symm)
      (((_root_.commutator G).normalizerMonoidHom.comp
        (Subgroup.inclusion ((_root_.commutator G).normalizer_eq_top ▸ le_top))).comp
        eH.symm.symm.toMonoidHom)
  let e₀ : (Multiplicative (ZMod m) ⋊[ψ] Multiplicative (ZMod l)) ≃* G :=
    (SemidirectProduct.congr' eN.symm eH.symm).symm.trans (SemidirectProduct.mulEquivSubgroup hH)
  let x₁ : Multiplicative (ZMod l) := Multiplicative.ofAdd (1 : ZMod l)
  let z₀ : ZMod m := Multiplicative.toAdd (ψ x₁ (Multiplicative.ofAdd (1 : ZMod m)))
  let r : ℕ := z₀.val
  have hψ_one : ∀ y : ZMod m,
      Multiplicative.toAdd (ψ x₁ (Multiplicative.ofAdd y)) = (r : ZMod m) * y := fun y ↦ by
    have hy : y = (y.val : ZMod m) := (ZMod.natCast_zmod_val y).symm
    have hmul : Multiplicative.ofAdd y = Multiplicative.ofAdd (1 : ZMod m) ^ y.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ← hy]
    rw [hmul, map_pow, toAdd_pow,
      show Multiplicative.toAdd (ψ x₁ (Multiplicative.ofAdd (1 : ZMod m))) = z₀ from rfl,
      ← ZMod.natCast_zmod_val z₀, nsmul_eq_mul, ← hy, mul_comm]
  have hψ_pow : ∀ (j : ℕ) (y : ZMod m),
      Multiplicative.toAdd (((ψ x₁) ^ j) (Multiplicative.ofAdd y)) = (r : ZMod m) ^ j * y := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro y; rw [pow_succ', MulAut.mul_apply,
        ← ofAdd_toAdd (((ψ x₁) ^ j) (Multiplicative.ofAdd y)), hψ_one, ih, pow_succ', mul_assoc]
  have hr : r ^ l ≡ 1 [MOD m] := by
    have h2 : (ψ x₁) ^ l = 1 := by
      rw [← map_pow, show x₁ ^ l = 1 by simp [x₁, ← ofAdd_nsmul, nsmul_eq_mul], map_one]
    exact (ZMod.natCast_eq_natCast_iff (r ^ l) 1 m).mp (by simpa [h2] using (hψ_pow l 1).symm)
  have hψ_eq : ψ = cGroupAction m l r hr := by
    rw [MonoidHom.eq_iff_eq_on_generator (g := x₁) (fun q ↦ by
      rw [show x₁ = Multiplicative.ofAdd (1 : ZMod l) from rfl, zpowers_ofAdd_one_eq_top]
      trivial)]
    ext a; apply Multiplicative.toAdd.injective
    have hL : Multiplicative.toAdd (ψ x₁ a) = (r : ZMod m) * Multiplicative.toAdd a := by
      conv_lhs => rw [← ofAdd_toAdd a]; exact hψ_one (Multiplicative.toAdd a)
    rw [hL, show x₁ = Multiplicative.ofAdd ((1 : ℕ) : ZMod l) by simp [x₁],
      toAdd_cGroupAction_ofAdd_natCast, pow_one]
  let e : cGroupSemidirect m l r hr ≃* G :=
    (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _)
      (fun q ↦ by rw [hψ_eq]; rfl)).trans e₀
  have hu : IsUnit ((r : ZMod m) - 1) := by
    have hmap_comm : (_root_.commutator (cGroupSemidirect m l r hr)).map e.toMonoidHom =
        _root_.commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ e.surjective]
    have hcard_comm : Nat.card (_root_.commutator (cGroupSemidirect m l r hr)) = m := by
      rw [← Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective, hmap_comm]
    rw [commutator_cGroupSemidirect_eq,
      Subgroup.card_map_of_injective inl_injective] at hcard_comm
    have htop : Subgroup.zpowers (Multiplicative.ofAdd ((r : ZMod m) - 1)) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by simpa [m] using hcard_comm)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod m)))
    exact IsUnit.of_mul_eq_one (z : ZMod m)
      (by simpa [zsmul_eq_mul, mul_comm] using congr_arg Multiplicative.toAdd hz)
  exact ⟨hcyc_comm, hcyc_quot, hodd, hcop, m, l, r, hm_ne, hl_ne, hr,
    rfl, rfl, ZMod.val_lt z₀, hcop, hodd, hu, ⟨e⟩⟩

end HolderBurnsideZassenhaus

/-! ### Complete Classification of Normal Subgroups of Finite `C`-Groups -/

section NormalSubgroupClassification

private lemma map_inr_centralizerInQ_cGroupAction (m l r : ℕ) [NeZero l]
    (hr : r ^ l ≡ 1 [MOD m]) :
    (centralizerInQ (cGroupAction m l r hr)).map inr =
      Subgroup.zpowers (cGroupGenX m l r hr ^ orderOf (r : ZMod m)) := by
  have hcent : centralizerInQ (cGroupAction m l r hr) =
      Subgroup.zpowers (Multiplicative.ofAdd ((orderOf (r : ZMod m) : ℕ) : ZMod l)) := by
    refine le_antisymm (fun q hq ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
    · rw [mem_centralizerInQ] at hq
      have hpow1 : (r : ZMod m) ^ (Multiplicative.toAdd q).val = 1 := by
        simpa using congr_arg Multiplicative.toAdd
          (DFunLike.congr_fun hq (Multiplicative.ofAdd (1 : ZMod m)))
      obtain ⟨t, ht⟩ := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      refine ⟨(t : ℤ), Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm, ← ht,
        ZMod.natCast_zmod_val]
    · rw [mem_centralizerInQ]; ext a
      exact Multiplicative.toAdd.injective
        (by rw [toAdd_cGroupAction_ofAdd_natCast, MulAut.one_apply, pow_orderOf_eq_one, one_mul])
  rw [hcent, MonoidHom.map_zpowers, cGroupGenX_pow]

private lemma exists_dvd_eq_zpowers_ofAdd (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n))) :
    ∃ d : ℕ, d ∣ n ∧ H = Subgroup.zpowers (Multiplicative.ofAdd (d : ZMod n)) := by
  let d : ℕ := H.index
  have hmul : Nat.card H * d = n := by simp [d]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hmem : Multiplicative.ofAdd (d : ZMod n) ∈ H := by
    let g₁ : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
    have hq_pow : (QuotientGroup.mk g₁ : Multiplicative (ZMod n) ⧸ H) ^ H.index = 1 := by
      rw [H.index_eq_card]; exact pow_card_eq_one'
    simpa [d, g₁, ← ofAdd_nsmul, nsmul_eq_mul] using
      (QuotientGroup.eq_one_iff (g₁ ^ H.index)).mp hq_pow
  have hcard_ge : Nat.card H ≤
      Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (d : ZMod n))) := by
    rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
    let u : ℕ := addOrderOf (d : ZMod n)
    have hu_pos : 0 < u := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite _)
    have hu_zero : u • (d : ZMod n) = 0 := addOrderOf_nsmul_eq_zero (d : ZMod n)
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hu_zero
    exact Nat.le_of_dvd hu_pos ((Nat.mul_dvd_mul_iff_right hd_pos).mp (hmul.symm ▸ hu_zero))
  exact ⟨d, ⟨Nat.card H, hmul.symm.trans (mul_comm _ _)⟩,
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem) hcard_ge).symm⟩

/-- Equivalence between the integer congruence `(m₁ : ℤ) ∣ s ∧ s ≡ r ^ l₁ - 1 [ZMOD m]`
and the junk-free natural-number formulation `m₁ ∣ s ∧ (s : ZMod m) = (r : ZMod m) ^ l₁ - 1`. -/
theorem exists_int_dvd_modEq_pow_sub_one_iff (m : ℕ) [NeZero m] (r m₁ l₁ : ℕ) :
    (∃ s : ℤ, (m₁ : ℤ) ∣ s ∧ s ≡ (r : ℤ) ^ l₁ - 1 [ZMOD (m : ℤ)]) ↔
      (∃ s : ℕ, m₁ ∣ s ∧ (s : ZMod m) = (r : ZMod m) ^ l₁ - 1) := by
  refine ⟨?_, fun ⟨s, hs_dvd, hs_zmod⟩ ↦ ⟨(s : ℤ), Int.natCast_dvd_natCast.mpr hs_dvd,
    (ZMod.intCast_eq_intCast_iff (s : ℤ) ((r : ℤ) ^ l₁ - 1) m).mp (by simpa using hs_zmod)⟩⟩
  rintro ⟨s, ⟨c, rfl⟩, hmod⟩
  have hzmod : (((m₁ : ℤ) * c : ℤ) : ZMod m) = (r : ZMod m) ^ l₁ - 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff ((m₁ : ℤ) * c) ((r : ℤ) ^ l₁ - 1) m).mpr hmod
  have hm_pos : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hnonneg : 0 ≤ c + (c.natAbs : ℤ) * (m : ℤ) := by
    have := le_mul_of_one_le_right (Nat.cast_nonneg c.natAbs) hm_pos; omega
  let u : ℕ := (c + (c.natAbs : ℤ) * (m : ℤ)).toNat
  refine ⟨m₁ * u, dvd_mul_right m₁ u, ?_⟩
  have hcast : ((m₁ * u : ℕ) : ZMod m) = (((m₁ : ℤ) * (u : ℤ) : ℤ) : ZMod m) := by push_cast; rfl
  rw [hcast, Int.toNat_of_nonneg hnonneg]; simpa [mul_add] using hzmod

/-- Classification of all normal subgroups of `cGroupSemidirect m l r hr` when `m` and `l` are
coprime (`m, l ≥ 1`): `N` is normal if and only if `N ≤ ⟨a⟩`, `N ≤ ⟨x ^ ord_m(r)⟩`, or
`N = ⟨a ^ m₁⟩ ⋊ ⟨x ^ l₁⟩` for some `m₁, l₁ : ℕ` and `s : ℤ` with `(m₁ : ℤ) ∣ s` and
`s ≡ r ^ l₁ - 1 [ZMOD m]`. -/
theorem thm_normal_subgroups_cGroupSemidirect_of_coprime (m l r : ℕ) [NeZero m] [NeZero l]
    (hr : r ^ l ≡ 1 [MOD m]) (hcop : Nat.Coprime m l)
    (N : Subgroup (cGroupSemidirect m l r hr)) :
    N.Normal ↔
      N ≤ Subgroup.zpowers (cGroupGenA m l r hr) ∨
      N ≤ Subgroup.zpowers (cGroupGenX m l r hr ^ orderOf (r : ZMod m)) ∨
      ∃ (m₁ l₁ : ℕ) (s : ℤ),
        (m₁ : ℤ) ∣ s ∧ s ≡ (r : ℤ) ^ l₁ - 1 [ZMOD (m : ℤ)] ∧
        N = semiProdSubgroup (cGroupAction m l r hr)
          (Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod m)))
          (Subgroup.zpowers (Multiplicative.ofAdd (l₁ : ZMod l))) := by
  let φ := cGroupAction m l r hr
  have hcop_card : Nat.Coprime (Nat.card (Multiplicative (ZMod m)))
      (Nat.card (Multiplicative (ZMod l))) := by simpa using hcop
  have hsolv : Group.IsSolvable (Multiplicative (ZMod m)) ∨
      Group.IsSolvable (Multiplicative (ZMod l)) :=
    Or.inl (Group.isSolvable_of_comm fun x y ↦ mul_comm x y)
  constructor
  · intro hN
    rcases (thm_normal_subgroup_of_split_extension_of_solvable hcop_card hsolv N).mp hN with
      ⟨N', rfl, -, -⟩ | ⟨Q', rfl, hQ'_cent, -⟩ | ⟨N', Q', rfl, -, htrans, -⟩
    · exact Or.inl (zpowers_cGroupGenA_eq_map_top m l r hr ▸ Subgroup.map_mono le_top)
    · exact Or.inr (Or.inl (map_inr_centralizerInQ_cGroupAction m l r hr ▸
        Subgroup.map_mono hQ'_cent))
    · right; right
      obtain ⟨m₁, -, hN'_eq⟩ := exists_dvd_eq_zpowers_ofAdd m N'
      obtain ⟨l₁, -, hQ'_eq⟩ := exists_dvd_eq_zpowers_ofAdd l Q'
      let p : Multiplicative (ZMod m) := (Multiplicative.ofAdd (1 : ZMod m))⁻¹
      let q : Multiplicative (ZMod l) := Multiplicative.ofAdd (l₁ : ZMod l)
      obtain ⟨u, hu, c, hc, huc⟩ := containsTransversal_iff_mul_eq.mp htrans p
      have hc_fix : φ q c = c := (mem_centralizerInN φ).mp hc q (hQ'_eq ▸ Subgroup.mem_zpowers q)
      have hp_comm_mem : p * (φ q p)⁻¹ ∈ N' := by
        have hp_eq : p * (φ q p)⁻¹ = u * (φ q u)⁻¹ := by rw [← huc, map_mul, hc_fix]; group
        exact hp_eq ▸ N'.mul_mem hu (N'.inv_mem (cGroupAction_mem_subgroup m l r hr N' q hu))
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hN'_eq ▸ hp_comm_mem)
      have hzmod : (((m₁ : ℤ) * z : ℤ) : ZMod m) = (r : ZMod m) ^ l₁ - 1 := by
        have hadd := congr_arg Multiplicative.toAdd hz
        simp only [p, q, φ, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, toAdd_mul, toAdd_inv,
          toAdd_cGroupAction_ofAdd_natCast, mul_neg, mul_one, neg_neg] at hadd
        push_cast; rw [mul_comm, hadd]; ring
      exact ⟨m₁, l₁, (m₁ : ℤ) * z, ⟨z, rfl⟩,
        (ZMod.intCast_eq_intCast_iff ((m₁ : ℤ) * z) ((r : ℤ) ^ l₁ - 1) m).mp
          (by simpa using hzmod), by rw [hN'_eq, hQ'_eq]⟩
  · rintro (hA | hX | ⟨m₁, l₁, s, ⟨c, rfl⟩, hmod, rfl⟩)
    · have hle_range :
          N ≤ (inl : Multiplicative (ZMod m) →* cGroupSemidirect m l r hr).range := by
        rwa [MonoidHom.range_eq_map, ← zpowers_cGroupGenA_eq_map_top]
      rw [← Subgroup.map_comap_eq_self hle_range]
      exact (normal_map_inl_iff (N.comap inl)).mpr
        ⟨inferInstance, cGroupAction_mem_subgroup m l r hr (N.comap inl)⟩
    · have hle_cent : N ≤ (centralizerInQ φ).map inr := by
        rwa [map_inr_centralizerInQ_cGroupAction]
      have hle_range : N ≤ (inr : Multiplicative (ZMod l) →* cGroupSemidirect m l r hr).range :=
        hle_cent.trans (by rw [MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top)
      rw [← Subgroup.map_comap_eq_self hle_range]
      refine (normal_map_inr_iff (N.comap inr)).mpr ⟨fun q hq ↦ ?_, inferInstance⟩
      rcases hle_cent hq with ⟨q', hq', heq⟩; rwa [← inr_injective heq]
    · let N' : Subgroup (Multiplicative (ZMod m)) :=
        Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod m))
      let Q' : Subgroup (Multiplicative (ZMod l)) :=
        Subgroup.zpowers (Multiplicative.ofAdd (l₁ : ZMod l))
      rw [cor_normal_subgroups (fun q _ n hn ↦ cGroupAction_mem_subgroup m l r hr N' q hn)]
      refine ⟨(normal_map_inl_iff N').mpr ⟨inferInstance, cGroupAction_mem_subgroup m l r hr N'⟩,
        inferInstance, Subgroup.commutator_le.mpr ?_⟩
      rintro _ ⟨n, -, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [commutator_inl_inr]; refine ⟨n * (φ q n)⁻¹, ?_, rfl⟩
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
      let d : ℕ := (z : ZMod l).val
      have hq_eq : Multiplicative.ofAdd (l₁ : ZMod l) ^ z =
          Multiplicative.ofAdd ((d * l₁ : ℕ) : ZMod l) := Multiplicative.toAdd.injective (by
        rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul, Nat.cast_mul,
          ZMod.natCast_zmod_val])
      have hzmod : (r : ZMod m) ^ l₁ - 1 = (c : ZMod m) * (m₁ : ZMod m) := by
        simpa [mul_comm] using
          ((ZMod.intCast_eq_intCast_iff ((m₁ : ℤ) * c) ((r : ℤ) ^ l₁ - 1) m).mpr hmod).symm
      obtain ⟨y, hy⟩ := pow_sub_one_eq_mul_sub_one ((r : ZMod m) ^ l₁) d
      have hdiff : Multiplicative.toAdd (n * (φ (Multiplicative.ofAdd (l₁ : ZMod l) ^ z) n)⁻¹) =
          (-(y * (c : ZMod m) * Multiplicative.toAdd n)) * (m₁ : ZMod m) := by
        rw [hq_eq, toAdd_mul, toAdd_inv, toAdd_cGroupAction_ofAdd_natCast, mul_comm d l₁, pow_mul]
        have hpow : ((r : ZMod m) ^ l₁) ^ d = y * ((c : ZMod m) * (m₁ : ZMod m)) + 1 := by
          rw [← hzmod, ← hy]; ring
        rw [hpow]; ring
      obtain ⟨w, hw⟩ := ZMod.intCast_surjective (-(y * (c : ZMod m) * Multiplicative.toAdd n))
      exact ⟨w, Multiplicative.toAdd.injective
        (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hw, hdiff])⟩

/-- Classification of all normal subgroups of `G = cGroupSemidirect m l r hr` when `G` is a
finite `IsZGroup` (called a "`C`-group" in the paper, `m, l ≥ 1`). -/
theorem thm_normal_subgroups_cGroupSemidirect (m l r : ℕ) [NeZero m] [NeZero l]
    (hr : r ^ l ≡ 1 [MOD m]) (hC : IsZGroup (cGroupSemidirect m l r hr))
    (N : Subgroup (cGroupSemidirect m l r hr)) :
    N.Normal ↔
      N ≤ Subgroup.zpowers (cGroupGenA m l r hr) ∨
      N ≤ Subgroup.zpowers (cGroupGenX m l r hr ^ orderOf (r : ZMod m)) ∨
      ∃ (m₁ l₁ : ℕ) (s : ℤ),
        (m₁ : ℤ) ∣ s ∧ s ≡ (r : ℤ) ^ l₁ - 1 [ZMOD (m : ℤ)] ∧
        N = semiProdSubgroup (cGroupAction m l r hr)
          (Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod m)))
          (Subgroup.zpowers (Multiplicative.ofAdd (l₁ : ZMod l))) :=
  thm_normal_subgroups_cGroupSemidirect_of_coprime m l r hr
    ((isZGroup_cGroupSemidirect_iff m l r hr).mp hC) N

/-- Complete classification of normal subgroups of an arbitrary finite `IsZGroup` (called a
"`C`-group" in the paper) `G` via its Holder-Burnside-Zassenhaus generators `a` and `x`. -/
theorem thm_normal_subgroups_of_isZGroup {G : Type*} [Group G] [Finite G] (hG : IsZGroup G) :
    ∃ (a x : G) (m l r : ℕ) (_ : NeZero m) (_ : NeZero l),
      m = Nat.card (_root_.commutator G) ∧ l = (_root_.commutator G).index ∧
      r < m ∧ Nat.Coprime m l ∧ Odd m ∧ r ^ l ≡ 1 [MOD m] ∧ IsUnit ((r : ZMod m) - 1) ∧
      orderOf a = m ∧ orderOf x = l ∧ x * a * x⁻¹ = a ^ r ∧
      Subgroup.zpowers a ⊔ Subgroup.zpowers x = ⊤ ∧
      ∀ N : Subgroup G,
        N.Normal ↔
          N ≤ Subgroup.zpowers a ∨
          N ≤ Subgroup.zpowers (x ^ orderOf (r : ZMod m)) ∨
          ∃ (m₁ l₁ : ℕ) (s : ℤ),
            (m₁ : ℤ) ∣ s ∧ s ≡ (r : ℤ) ^ l₁ - 1 [ZMOD (m : ℤ)] ∧
            N = Subgroup.zpowers (a ^ m₁) ⊔ Subgroup.zpowers (x ^ l₁) := by
  obtain ⟨-, -, -, -, m, l, r, hm, hl, hr, hm_eq, hl_eq, hr_lt, hcop, hodd, hu, ⟨e⟩⟩ :=
    exists_mulEquiv_cGroupSemidirect_of_isZGroup hG
  let a : G := e (cGroupGenA m l r hr)
  let x : G := e (cGroupGenX m l r hr)
  refine ⟨a, x, m, l, r, hm, hl, hm_eq, hl_eq, hr_lt, hcop, hodd, hr, hu,
    by change orderOf (e.toMonoidHom _) = m
       rw [orderOf_injective _ e.injective, orderOf_cGroupGenA],
    by change orderOf (e.toMonoidHom _) = l
       rw [orderOf_injective _ e.injective, orderOf_cGroupGenX],
    by simp only [a, x, ← map_inv, ← map_mul, ← map_pow, cGroupGenX_conj_cGroupGenA], ?_, ?_⟩
  · have hsup := congr_arg (Subgroup.map e.toMonoidHom)
      (zpowers_cGroupGenA_sup_zpowers_cGroupGenX m l r hr)
    rwa [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      Subgroup.map_top_of_surjective _ e.surjective] at hsup
  · intro N
    have hmap_comap : (N.comap e.toMonoidHom).map e.toMonoidHom = N := by
      ext g
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hg ↦ ⟨e.symm g, by simpa using hg, by simp⟩⟩
    have hnorm_iff : N.Normal ↔ (N.comap e.toMonoidHom).Normal :=
      ⟨fun hN ↦ ⟨fun y hy g ↦ by simpa [Subgroup.mem_comap] using hN.conj_mem (e y) hy (e g)⟩,
       fun hK ↦ ⟨fun y hy g ↦ by
        simpa [Subgroup.mem_comap] using
          hK.conj_mem (e.symm y) (by simpa [Subgroup.mem_comap] using hy) (e.symm g)⟩⟩
    rw [hnorm_iff, thm_normal_subgroups_cGroupSemidirect_of_coprime m l r hr hcop]
    have hle_iff : ∀ K : Subgroup (cGroupSemidirect m l r hr),
        N.comap e.toMonoidHom ≤ K ↔ N ≤ K.map e.toMonoidHom := fun K ↦
      ⟨fun hle ↦ hmap_comap ▸ Subgroup.map_mono hle,
       fun hle y hy ↦ by rcases hle hy with ⟨z, hz, heq⟩; rwa [← e.injective heq]⟩
    have hX : (Subgroup.zpowers (cGroupGenX m l r hr ^ orderOf (r : ZMod m))).map e.toMonoidHom =
        Subgroup.zpowers (x ^ orderOf (r : ZMod m)) := by
      rw [MonoidHom.map_zpowers, map_pow]; rfl
    rw [hle_iff, hle_iff, MonoidHom.map_zpowers e.toMonoidHom (cGroupGenA m l r hr), hX]
    refine or_congr_right (or_congr_right (exists_congr fun m₁ ↦ exists_congr fun l₁ ↦
      exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_))
    rw [semiProdSubgroup_cGroupAction_zpowers_eq]
    have hmap_sup : (Subgroup.zpowers (cGroupGenA m l r hr ^ m₁) ⊔
        Subgroup.zpowers (cGroupGenX m l r hr ^ l₁)).map e.toMonoidHom =
        Subgroup.zpowers (a ^ m₁) ⊔ Subgroup.zpowers (x ^ l₁) := by
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, map_pow, map_pow]; rfl
    refine ⟨fun heq ↦ hmap_comap ▸ hmap_sup ▸ congr_arg (Subgroup.map e.toMonoidHom) heq,
      fun heq ↦ ?_⟩
    ext y; rw [Subgroup.mem_comap, heq, ← hmap_sup]
    exact ⟨fun ⟨z, hz, hez⟩ ↦ e.injective hez ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

end NormalSubgroupClassification

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-abelian Frobenius `C`-group `C_7 ⋊_2 C_3` of order `21` witnessing the
Holder-Burnside-Zassenhaus presentation invariants (`m = 7` odd, `l = 3`, `gcd(7, 3) = 1`,
`r = 2 < 7`, `IsUnit ((2 : ZMod 7) - 1)`). -/
theorem nonvacuity_cGroupSemidirect_order_21 :
    ∃ (hr : 2 ^ 3 ≡ 1 [MOD 7]),
      let G := cGroupSemidirect 7 3 2 hr
      IsZGroup G ∧ ¬ IsMulCommutative G ∧ Nat.card G = 21 ∧
      Nat.card (_root_.commutator G) = 7 ∧ Odd (Nat.card (_root_.commutator G)) ∧
      IsUnit ((2 : ZMod 7) - 1) ∧ orderOf (2 : ZMod 7) = 3 := by
  have hr : 2 ^ 3 ≡ 1 [MOD 7] := by decide
  refine ⟨hr, ?_⟩; dsimp only
  have _ : Finite (cGroupSemidirect 7 3 2 hr) := Finite.of_equiv _ equivProd.symm
  have hCG : IsZGroup (cGroupSemidirect 7 3 2 hr) :=
    (isZGroup_cGroupSemidirect_iff 7 3 2 hr).mpr (by decide)
  have hu : IsUnit ((2 : ZMod 7) - 1) := (by decide : (2 : ZMod 7) - 1 = 1) ▸ isUnit_one
  have hcomm_card : Nat.card (_root_.commutator (cGroupSemidirect 7 3 2 hr)) = 7 := by
    rw [commutator_cGroupSemidirect_eq, Subgroup.card_map_of_injective inl_injective,
      (by decide : ((2 : ℕ) : ZMod 7) - 1 = 1), zpowers_ofAdd_one_eq_top]
    simp
  refine ⟨hCG, ?_, by simp, hcomm_card, odd_card_commutator_of_isZGroup hCG, hu,
    orderOf_eq_prime (by decide) (by decide)⟩
  rw [isMulCommutative_cGroupSemidirect_iff_eq_one 7 3 2 hr hu]; decide

/-- Concrete non-abelian `C`-group `G = C_7 ⋊_2 C_9` of order `63` (`m = 7` odd, `l = 9`,
`r = 2 < 7`, `IsUnit ((2 : ZMod 7) - 1)`) simultaneously possessing nontrivial proper normal
subgroups strictly realizing each of the three branches of
`thm_normal_subgroups_cGroupSemidirect`. -/
theorem nonvacuity_cGroupSemidirect_all_three_branches :
    ∃ (hr : 2 ^ 9 ≡ 1 [MOD 7]),
      let G := cGroupSemidirect 7 9 2 hr
      let a := cGroupGenA 7 9 2 hr
      let x := cGroupGenX 7 9 2 hr
      IsZGroup G ∧ ¬ IsMulCommutative G ∧ IsUnit ((2 : ZMod 7) - 1) ∧
      (∃ N₁ : Subgroup G, N₁ ≠ ⊥ ∧ N₁ ≠ ⊤ ∧ N₁.Normal ∧ N₁ ≤ Subgroup.zpowers a) ∧
      (∃ N₂ : Subgroup G, N₂ ≠ ⊥ ∧ N₂ ≠ ⊤ ∧ N₂.Normal ∧
        N₂ ≤ Subgroup.zpowers (x ^ orderOf (2 : ZMod 7))) ∧
      (∃ N₃ : Subgroup G, N₃ ≠ ⊥ ∧ N₃ ≠ ⊤ ∧ N₃.Normal ∧
        ¬ N₃ ≤ Subgroup.zpowers a ∧ ¬ N₃ ≤ Subgroup.zpowers (x ^ orderOf (2 : ZMod 7)) ∧
        ∃ (m₁ l₁ : ℕ) (s : ℤ),
          (m₁ : ℤ) ∣ s ∧ s ≡ (2 : ℤ) ^ l₁ - 1 [ZMOD (7 : ℤ)] ∧
          N₃ = semiProdSubgroup (cGroupAction 7 9 2 hr)
            (Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod 7)))
            (Subgroup.zpowers (Multiplicative.ofAdd (l₁ : ZMod 9)))) := by
  have hr : 2 ^ 9 ≡ 1 [MOD 7] := by decide
  refine ⟨hr, ?_⟩; dsimp only
  let G := cGroupSemidirect 7 9 2 hr
  let a := cGroupGenA 7 9 2 hr
  let x := cGroupGenX 7 9 2 hr
  have hCG : IsZGroup G := (isZGroup_cGroupSemidirect_iff 7 9 2 hr).mpr (by decide)
  have hu : IsUnit ((2 : ZMod 7) - 1) := (by decide : (2 : ZMod 7) - 1 = 1) ▸ isUnit_one
  have hord2 : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  have ha_ne_one : a ≠ 1 := fun h1 ↦ by
    have ho : orderOf a = 7 := orderOf_cGroupGenA 7 9 2 hr
    rw [h1, orderOf_one] at ho; omega
  have hx3_ne_one : x ^ 3 ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [orderOf_cGroupGenX] at hdvd; omega
  have ha_not_in_inr : a ∉ (⊤ : Subgroup (Multiplicative (ZMod 9))).map inr := by
    rintro ⟨q, -, hq⟩
    have h01 : (0 : ZMod 7) = 1 := by
      simpa [a, cGroupGenA_def] using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.left) hq
    exact (by decide : (0 : ZMod 7) ≠ 1) h01
  have hxpow_le_inr : Subgroup.zpowers (x ^ orderOf (2 : ZMod 7)) ≤
      (⊤ : Subgroup (Multiplicative (ZMod 9))).map inr := by
    have hx_inr : x = inr (Multiplicative.ofAdd (1 : ZMod 9)) := cGroupGenX_def 7 9 2 hr
    rw [hx_inr, Subgroup.zpowers_le]; refine ⟨Multiplicative.ofAdd (3 : ZMod 9), trivial, ?_⟩
    rw [hord2, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]; rfl
  have hx3_not_in_A : x ^ 3 ∉ Subgroup.zpowers a := by
    intro h; rw [zpowers_cGroupGenA_eq_map_top] at h; rcases h with ⟨n, -, hn⟩
    have h03 : (0 : ZMod 9) = 3 := by
      simpa [x, cGroupGenX_pow] using
        congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.right) hn
    exact (by decide : (0 : ZMod 9) ≠ 3) h03
  refine ⟨hCG, by rw [isMulCommutative_cGroupSemidirect_iff_eq_one 7 9 2 hr hu]; decide, hu,
    ⟨Subgroup.zpowers a, Subgroup.zpowers_ne_bot.mpr ha_ne_one,
      fun htop ↦ hx3_not_in_A (htop ▸ Subgroup.mem_top (x ^ 3)),
      (thm_normal_subgroups_cGroupSemidirect 7 9 2 hr hCG _).mpr (Or.inl le_rfl), le_rfl⟩,
    ⟨Subgroup.zpowers (x ^ orderOf (2 : ZMod 7)),
      by rw [hord2]; exact Subgroup.zpowers_ne_bot.mpr hx3_ne_one,
      fun htop ↦ ha_not_in_inr (hxpow_le_inr (htop ▸ Subgroup.mem_top a)),
      (thm_normal_subgroups_cGroupSemidirect 7 9 2 hr hCG _).mpr (Or.inr (Or.inl le_rfl)),
      le_rfl⟩,
    ?_⟩
  let N₃ : Subgroup G := semiProdSubgroup (cGroupAction 7 9 2 hr)
    (Subgroup.zpowers (Multiplicative.ofAdd ((1 : ℕ) : ZMod 7)))
    (Subgroup.zpowers (Multiplicative.ofAdd ((3 : ℕ) : ZMod 9)))
  have hN₃_eq : N₃ = Subgroup.zpowers a ⊔ Subgroup.zpowers (x ^ 3) := by
    simpa [N₃, a, x] using semiProdSubgroup_cGroupAction_zpowers_eq 7 9 2 hr 1 3
  have hN₃_wit : ∃ (m₁ l₁ : ℕ) (s : ℤ),
      (m₁ : ℤ) ∣ s ∧ s ≡ (2 : ℤ) ^ l₁ - 1 [ZMOD (7 : ℤ)] ∧
      N₃ = semiProdSubgroup (cGroupAction 7 9 2 hr)
        (Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod 7)))
        (Subgroup.zpowers (Multiplicative.ofAdd (l₁ : ZMod 9))) :=
    ⟨1, 3, 7, one_dvd 7, by decide, rfl⟩
  have ha_mem₃ : a ∈ N₃ := hN₃_eq ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
  have hx3_mem₃ : x ^ 3 ∈ N₃ := hN₃_eq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers (x ^ 3))
  refine ⟨N₃, fun hbot ↦ ha_ne_one (Subgroup.mem_bot.mp (hbot ▸ ha_mem₃)), fun htop ↦ ?_,
    (thm_normal_subgroups_cGroupSemidirect 7 9 2 hr hCG N₃).mpr (Or.inr (Or.inr hN₃_wit)),
    fun hleA ↦ hx3_not_in_A (hleA hx3_mem₃),
    fun hleX ↦ ha_not_in_inr (hxpow_le_inr (hleX ha_mem₃)), hN₃_wit⟩
  rcases Subgroup.mem_zpowers_iff.mp (((mem_semiProdSubgroup_iff (cGroupAction 7 9 2 hr)
      (fun q _ n hn ↦ cGroupAction_mem_subgroup 7 9 2 hr _ q hn) x).mp
      (htop ▸ Subgroup.mem_top x)).2) with ⟨k, hk⟩
  have hadd := congr_arg Multiplicative.toAdd hk
  simp only [x, cGroupGenX_def, right_inr, toAdd_zpow, toAdd_ofAdd] at hadd
  exact (by decide : ∀ z : ZMod 9, ¬ (z • (3 : ZMod 9) = 1)) (k : ZMod 9) (by simpa using hadd)

end NonVacuity

end Papers.arxiv_2606_08591
