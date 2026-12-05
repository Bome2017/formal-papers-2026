module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fariha Iftikhar, Gábor P. Nagy,
   "Enumeration of Nilpotent Loops by Orbit Counting", arXiv:2602.17788v1,
   https://arxiv.org/abs/2602.17788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17788.PTame

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-!
# Small-Order `2`-Tameness Characterization and Orbit Counting for `C_4 × C_2`

Formalization of the small-order remark (`< 12`) and Lemma `lem:C4C2` from Section 6 of
*Enumeration of Nilpotent Loops by Orbit Counting* (`arXiv:2602.17788v1`), together with the `C_6`
counterexample witnessing the missing `Z_r(F) = {1}` hypothesis in `thm:p-tame-conditions`(i).

## Main declarations

- `remark_L934_not_isPTameNonexact_two`, `remark_L934_isPTameNonexact_two`: every centrally
  nilpotent loop of order `< 12` satisfies `(8)` for `p = 2` unless it is isomorphic to
  `C_4 × C_2`.
- `errata_p_tame_stretched_c6_counterexample`: explicit counterexample showing `C_6` has
  `|Z_2(C_6)| = 2` yet fails `(9)` at `r = 3, d = 1`.
- `C4C2`, `c4c2Z1`, `c4c2Z2`, `c4c2_z1_mem`, `c4c2_z2_mem`, `c4c2_quotient_z1`, `c4c2_quotient_z2`:
  the group `C_4 × C_2`, its distinguished involutions `z₁, z₂`, and their quotient isomorphisms.
- `c4c2_mem_centerTorsion_of_quotient_c2c2`, `c4c2_mem_centerTorsion_of_quotient_c4`: membership in
  `Z_2(C_4 × C_2)` deduced from the quotient hypotheses `F / ⟨z₁⟩ ≃* C_2^2` and `F / ⟨z₂⟩ ≃* C_4`.
- `lem_C4C2_nonexact`, `lem_C4C2_stretched`: Lemma `lem:C4C2` equation `(10)` and repaired
  equation `(11)` for all `z₁, z₂ ∈ C_4 × C_2` with `F / ⟨z₁⟩ ≃* C_2^2` and `F / ⟨z₂⟩ ≃* C_4`,
  every prime `p ≠ 2`, and `d : ℕ`.

## Source correspondence

Corresponds to the remark after `thm:p-tame-conditions` and `lem:C4C2` (`eq:C4C2-ext`,
`eq:C4C2-stretched`) in Section 6 (`sec:exact-extensions`) of
`main.tex` (`arXiv:2602.17788v1`):
- `errata_p_tame_stretched_c6_counterexample` witnesses that `C_6` (`|Z_2(C_6)| = 2`,
  `|C_6| = 6 < 12`) fails `(9)` at `r = 3, d = 1` because `Z_3(C_6) ≠ {1}`.
- Equation `(11)` of `lem:C4C2` writes `p` instead of `p^d` and omits `p ≠ 2`;
  `lem_C4C2_stretched` proves the repaired identity for all primes `p ≠ 2` and `d : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2602_17788

private theorem zmod_fun_nsmul_zero {p d : ℕ} (a : Fin d → ZMod p) : p • a = 0 := by
  ext i; simp

private theorem bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩

private theorem powLeft_eq_pow_of_group {G : Type*} [Group G] (x : G) (k : ℕ) :
    Loop.powLeft G x k = x ^ k := by
  induction k with
  | zero => rw [Loop.powLeft_zero, pow_zero]
  | succ k ih => rw [Loop.powLeft_succ, pow_succ, ih]

/-! ### 5. Remark on Order `< 12` and Lemma `lem:C4C2` -/

section RemarkAndC4C2

private theorem not_isPTameNonexact_two_imp_c4c2 {F : Type*} [Loop F] [Finite F]
    (hnil : Loop.IsCentrallyNilpotent F) (hlt : Nat.card F < 12)
    (hnot : ¬ IsPTameNonexact F 2) :
    4 ≤ Nat.card (Loop.centerTorsion F 2) ∧
      Nonempty (F ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
  let _ := Loop.centerGroup F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := Loop.natCard_centerTorsion_eq_prime_pow F (p := 2)
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hcard1 : Nat.card (Loop.centerTorsionSet F 2) = 1 := by
      rw [Loop.natCard_centerTorsionSet_eq, hk, hk0, pow_zero]
    rw [Nat.card_eq_one_iff_unique] at hcard1
    rcases hcard1 with ⟨hsub, _⟩
    apply hnot; intro d _ z hz hz1
    exfalso; apply hz1
    exact congrArg Subtype.val
      (@Subsingleton.elim (Loop.centerTorsionSet F 2) hsub ⟨z, hz⟩
        ⟨1, (Loop.isSubloop_centerTorsionSet F 2).one_mem⟩)
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    apply hnot
    exact p_tame_nonexact_of_card_centerTorsion_eq 2 (by rw [hk, hk1, pow_one])
  have hk2 : 2 ≤ k := by omega
  have h4le : 4 ≤ Nat.card (Loop.centerTorsion F 2) := by
    rw [hk]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hdvd_F : Nat.card (Loop.centerTorsion F 2) ∣ Nat.card F := by
    rw [← Loop.natCard_centerTorsionSet_eq]
    exact (Loop.isNormalSubloop_centerTorsionSet F 2).natCard_dvd
  have h4dvd : 4 ∣ Nat.card F := by
    have h1 : 4 ∣ 2 ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [pow_add]; exact dvd_mul_right _ _
    exact h1.trans (hk ▸ hdvd_F)
  have hF_pos : 0 < Nat.card F := Nat.card_pos
  have hF48 : Nat.card F = 4 ∨ Nat.card F = 8 := by
    rcases h4dvd with ⟨m, hm⟩
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl <;> omega
  have hF8 : Nat.card F = 8 := by
    rcases hF48 with h4 | h8
    · exfalso; exact hnot (isPTame_of_card_sq hnil (by rw [h4]; decide)).1
    · exact h8
  have hZ_ge4 : 4 ≤ Nat.card (Loop.center F) :=
    h4le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have hq_le : Nat.card (Loop.Quotient (Loop.center F) Loop.isNormalSubloop_center) ≤ 2 := by
    have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := F)
    rw [hF8] at hprod
    have hmul : Nat.card (Loop.Quotient (Loop.center F) Loop.isNormalSubloop_center) * 4 ≤ 8 :=
      (Nat.mul_le_mul_left _ hZ_ge4).trans_eq hprod.symm
    omega
  have hassoc := Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le
  have hmemC : ∀ x : F, x ∈ Loop.center F := fun x ↦
    ⟨⟨⟨fun y z ↦ hassoc.1 x y z, fun y z ↦ hassoc.1 y x z⟩, fun y z ↦ hassoc.1 y z x⟩,
      fun y ↦ hassoc.2 x y⟩
  let _ : CommGroup F := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
  have htor_dvd8 : 2 ^ k ∣ 8 := by rw [← hk, ← hF8]; exact hdvd_F
  have hk_le3 : k ≤ 3 := by
    by_contra hk4
    have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hle8 : 2 ^ k ≤ 8 := Nat.le_of_dvd (by decide) htor_dvd8
    omega
  have hk_eq2 : k = 2 := by
    by_cases hk3 : k = 3
    · exfalso
      have hcard_tor : Nat.card (Loop.centerTorsionSet F 2) = 8 := by
        rw [Loop.natCard_centerTorsionSet_eq, hk, hk3]; norm_num
      have hbij := bijective_of_injective_of_card_eq Subtype.val_injective
        (hcard_tor.trans hF8.symm)
      have hpA : ∀ a : Additive F, 2 • a = 0 := fun a ↦ Additive.toMul.injective <| by
        obtain ⟨y, hy⟩ := hbij.2 (Additive.toMul a)
        have h2 : Loop.powLeft F y.1 2 = 1 := y.2.2
        rw [toMul_nsmul, ← hy, ← powLeft_eq_pow_of_group]
        exact h2
      obtain ⟨eA⟩ := nonempty_addEquiv_fin_zmod (d := 3) hpA
        ((Nat.card_congr Additive.toMul).trans hF8)
      let eF : F ≃* Multiplicative (Fin 3 → ZMod 2) :=
        { toFun := fun x ↦ Multiplicative.ofAdd (eA (Additive.ofMul x))
          invFun := fun v ↦ Additive.toMul (eA.symm (Multiplicative.toAdd v))
          left_inv := fun x ↦ by simp
          right_inv := fun v ↦ by simp
          map_mul' := fun x y ↦ by simp [ofMul_mul, map_add, ofAdd_add] }
      exact hnot (isPTame_of_elemAbelian ⟨eF⟩).1
    · omega
  have htor4 : Nat.card (Loop.centerTorsionSet F 2) = 4 := by
    rw [Loop.natCard_centerTorsionSet_eq, hk, hk_eq2]; decide
  have hex_not_tor : ∃ a : F, a ∉ Loop.centerTorsionSet F 2 := by
    by_contra h
    push Not at h
    have hbij : Function.Bijective (Subtype.val : Loop.centerTorsionSet F 2 → F) :=
      ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, h x⟩, rfl⟩⟩
    have hcard_eq := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [htor4, hF8] at hcard_eq
    omega
  obtain ⟨a, ha⟩ := hex_not_tor
  have ha8 : a ^ 8 = 1 := hF8 ▸ pow_card_eq_one'
  have hpow_eq : ∀ (x : F) (m : ℕ), x ^ m = Loop.powLeft F x m := fun x m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Loop.powLeft_succ, ih]
  have ha_sq : a ^ 2 ≠ 1 := by
    intro h2; apply ha
    exact ⟨hmemC a, by rw [← hpow_eq]; exact h2⟩
  have ha_pow4 : a ^ 4 = 1 := by
    by_contra h4
    have hord : orderOf a = 8 := by
      have hdvd : orderOf a ∣ 8 := orderOf_dvd_of_pow_eq_one ha8
      have hne1 : orderOf a ≠ 1 := fun h ↦ ha_sq (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf a ≠ 2 := fun h ↦ ha_sq (h ▸ pow_orderOf_eq_one a)
      have hne4 : orderOf a ≠ 4 := fun h ↦ h4 (h ▸ pow_orderOf_eq_one a)
      have hle8 : orderOf a ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      have : orderOf a = 0 ∨ orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 4 ∨
          orderOf a = 5 ∨ orderOf a = 6 ∨ orderOf a = 7 ∨ orderOf a = 8 := by omega
      rcases this with h | h | h | h | h | h | h | h | h
      · exact absurd h (Nat.pos_iff_ne_zero.mp (orderOf_pos a))
      · exact absurd h hne1
      · exact absurd h hne2
      · exfalso; rw [h] at hdvd; revert hdvd; decide
      · exact absurd h hne4
      · exfalso; rw [h] at hdvd; revert hdvd; decide
      · exfalso; rw [h] at hdvd; revert hdvd; decide
      · exfalso; rw [h] at hdvd; revert hdvd; decide
      · exact h
    have : IsCyclic F := isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨a, hord.trans hF8.symm⟩
    let eC : F ≃* Multiplicative (ZMod 8) := mulEquivOfCyclicCardEq
      (by rw [hF8, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    have hcard2 : Nat.card (Loop.centerTorsionSet F 2) = 2 := by
      have hmem : ∀ x : F, x ∈ Loop.centerTorsionSet F 2 ↔ eC x ∈ ({1, Multiplicative.ofAdd 4} :
          Set (Multiplicative (ZMod 8))) := fun x ↦ by
        have h1 : x ∈ Loop.centerTorsionSet F 2 ↔ x ^ 2 = 1 := by
          rw [Loop.mem_centerTorsionSet_iff, ← hpow_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmemC x, h⟩⟩
        rw [h1, ← eC.apply_eq_iff_eq, map_pow, map_one]
        generalize eC x = y
        revert y; decide
      have heq : Loop.centerTorsionSet F 2 ≃ ({1, Multiplicative.ofAdd (4 : ZMod 8)} :
          Set (Multiplicative (ZMod 8))) :=
        { toFun := fun x ↦ ⟨eC x.1, (hmem x.1).mp x.2⟩
          invFun := fun y ↦ ⟨eC.symm y.1, (hmem (eC.symm y.1)).mpr (by simp)⟩
          left_inv := fun x ↦ Subtype.ext (eC.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (eC.apply_symm_apply y.1) }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
      decide
    omega
  have hb_ex : ∃ b ∈ Loop.centerTorsionSet F 2, b ∉ Subgroup.zpowers a := by
    by_contra h
    push Not at h
    let f : Loop.centerTorsionSet F 2 → Subgroup.zpowers a := fun x ↦ ⟨x.1, h x.1 x.2⟩
    have hinj_f : Function.Injective f := fun _ _ hxy ↦
      Subtype.ext (congrArg (fun (y : Subgroup.zpowers a) ↦ (y : F)) hxy)
    have hord_a : orderOf a = 4 := by
      have hdvd : orderOf a ∣ 4 := orderOf_dvd_of_pow_eq_one ha_pow4
      have hne1 : orderOf a ≠ 1 := fun h ↦ ha_sq (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf a ≠ 2 := fun h ↦ ha_sq (h ▸ pow_orderOf_eq_one a)
      have hle4 : orderOf a ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have : orderOf a = 0 ∨ orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 4 := by
        omega
      rcases this with h | h | h | h | h
      · exact absurd h (Nat.pos_iff_ne_zero.mp (orderOf_pos a))
      · exact absurd h hne1
      · exact absurd h hne2
      · exfalso; rw [h] at hdvd; revert hdvd; decide
      · exact h
    have hcard_z : Nat.card (Subgroup.zpowers a) = 4 := by rw [Nat.card_zpowers, hord_a]
    have hbij := bijective_of_injective_of_card_eq hinj_f (htor4.trans hcard_z.symm)
    obtain ⟨⟨x, hx⟩, hxa⟩ := hbij.2 ⟨a, Subgroup.mem_zpowers a⟩
    have hx_eq : x = a := congrArg (fun (y : Subgroup.zpowers a) ↦ (y : F)) hxa
    exact ha (hx_eq ▸ hx)
  obtain ⟨b, hb_mem, hb_not⟩ := hb_ex
  have hb_sq : b ^ 2 = 1 := by rw [hpow_eq]; exact hb_mem.2
  let ψ : Multiplicative (ZMod 4 × ZMod 2) →* F :=
    { toFun := fun x ↦ a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
        rcases hy : Multiplicative.toAdd y with ⟨y1, y2⟩
        have h1 : a ^ (x1 + y1).val = a ^ x1.val * a ^ y1.val := by
          rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (x1.val + y1.val) 4, pow_add, pow_mul, ha_pow4,
            one_pow, one_mul]
        have h2 : b ^ (x2 + y2).val = b ^ x2.val * b ^ y2.val := by
          rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (x2.val + y2.val) 2, pow_add, pow_mul, hb_sq,
            one_pow, one_mul]
        rw [toAdd_mul, hx, hy]
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [h1, h2, mul_mul_mul_comm] }
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rcases hxy : Multiplicative.toAdd x with ⟨x1, x2⟩
    have hψ : a ^ x1.val * b ^ x2.val = 1 := by
      change a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val = 1 at hx
      rwa [hxy] at hx
    have hx2 : x2 = 0 := by
      by_contra hx2_ne
      have hx2_1 : x2 = 1 := by fin_cases x2 <;> [exact absurd rfl hx2_ne; rfl]
      rw [hx2_1, ZMod.val_one, pow_one] at hψ
      apply hb_not
      have hb_eq : b = a ^ (-x1).val := by
        have hb_inv : b = (a ^ x1.val)⁻¹ := eq_inv_of_mul_eq_one_right hψ
        rw [hb_inv]
        symm
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_add]
        have hadd := Nat.div_add_mod (x1.val + (-x1).val) 4
        have hmod : (x1.val + (-x1).val) % 4 = 0 := by
          rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
        rw [← hadd, hmod, add_zero, pow_mul, ha_pow4, one_pow]
      rw [hb_eq]
      exact ⟨((-x1).val : ℤ), rfl⟩
    rw [hx2, ZMod.val_zero, pow_zero, mul_one] at hψ
    have hx1 : x1 = 0 := by
      have hx1_lt : x1.val < 4 := x1.val_lt
      have hcases : x1.val = 0 ∨ x1.val = 1 ∨ x1.val = 2 ∨ x1.val = 3 := by omega
      rcases hcases with h | h | h | h
      · exact ZMod.val_injective 4 (by simp [h])
      · exfalso; rw [h, pow_one] at hψ; exact ha_sq (by rw [hψ, one_pow])
      · exfalso; rw [h] at hψ; exact ha_sq hψ
      · exfalso
        have h3 : a ^ 3 = 1 := h ▸ hψ
        have ha1 : a = 1 := by
          calc a = a ^ 4 * (a ^ 3)⁻¹ := by
                rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', mul_inv_cancel_right]
            _ = 1 := by rw [ha_pow4, h3, inv_one, mul_one]
        exact ha_sq (by rw [ha1, one_pow])
    apply Multiplicative.toAdd.injective
    rw [hxy, toAdd_one, hx1, hx2]; rfl
  have hcard_eq : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = Nat.card F := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, hF8]
  have hbij := bijective_of_injective_of_card_eq hinj hcard_eq
  exact ⟨h4le, ⟨(MulEquiv.ofBijective ψ hbij).symm⟩⟩

/-- Remark (line 934) part 1: if a finite centrally nilpotent loop `F` of order `< 12` is not
`IsPTameNonexact F 2`, then `|Z_2(F)| ≥ 4` and `F ≃* C_4 × C_2`. -/
theorem remark_L934_not_isPTameNonexact_two {F : Type*} [Loop F] [Finite F]
    (hnil : Loop.IsCentrallyNilpotent F) (hlt : Nat.card F < 12)
    (hnot : ¬ IsPTameNonexact F 2) :
    4 ≤ Nat.card (Loop.centerTorsion F 2) ∧
      Nonempty (F ≃* Multiplicative (ZMod 4 × ZMod 2)) :=
  not_isPTameNonexact_two_imp_c4c2 hnil hlt hnot

/-- Remark (line 934) part 2: every finite centrally nilpotent loop `F` of order `< 12` not
isomorphic to `C_4 × C_2` satisfies `IsPTameNonexact F 2` (and Eq `(13)` whenever
`Z_r(F) = {1}`). -/
theorem remark_L934_isPTameNonexact_two {F : Type*} [Loop F] [Finite F]
    (hnil : Loop.IsCentrallyNilpotent F) (hlt : Nat.card F < 12)
    (hnc : ¬ Nonempty (F ≃* Multiplicative (ZMod 4 × ZMod 2))) :
    IsPTameNonexact F 2 := by
  by_contra hnot
  exact hnc (not_isPTameNonexact_two_imp_c4c2 hnil hlt hnot).2

/-- Counterexample showing `C_6` (`|Z_2(C_6)| = 2`, `|C_6| = 6 < 12`) fails Eq `(13)` at `r = 3,
d = 1` because `Z_3(C_6) ≠ {1}` (refuting both the unrepaired `thm:p-tame-conditions`(i) for `(13)`
and the `(13)` reading of Remark line 934). -/
theorem errata_p_tame_stretched_c6_counterexample :
    Loop.IsCentrallyNilpotent (Multiplicative (ZMod 6)) ∧
    Nat.card (Multiplicative (ZMod 6)) = 6 ∧
    Nat.card (Loop.centerTorsion (Multiplicative (ZMod 6)) 2) = 2 ∧
    ¬ IsPTameStretched (Multiplicative (ZMod 6)) 2 := by
  let F := Multiplicative (ZMod 6)
  have hnil : Loop.IsCentrallyNilpotent F := Loop.isCentrallyNilpotent_group_iff.mpr inferInstance
  have hcard6 : Nat.card F = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardZ2 : Nat.card (Loop.centerTorsion F 2) = 2 := by
    let _ := Loop.centerGroup F
    have hmem : ∀ x : Loop.center F, x ∈ Loop.centerTorsion F 2 ↔
        x.1 ∈ ({1, Multiplicative.ofAdd (3 : ZMod 6)} : Set F) := fun x ↦ by
      rw [Loop.mem_centerTorsion_iff, powLeft_eq_pow_of_group]
      have hx : x.1 ^ 2 = 1 ↔ x.1 ∈ ({1, Multiplicative.ofAdd (3 : ZMod 6)} : Set F) := by
        generalize x.1 = y; revert y; decide
      exact hx
    have heq : Loop.centerTorsion F 2 ≃ ({1, Multiplicative.ofAdd (3 : ZMod 6)} : Set F) :=
      { toFun := fun x ↦ ⟨x.1.1, (hmem x.1).mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]
          exact Subgroup.mem_top _⟩, (hmem _).mpr y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
    decide
  refine ⟨hnil, hcard6, hcardZ2, fun hst ↦ ?_⟩
  let z : F := Multiplicative.ofAdd 3
  have hz : z ∈ Loop.centerTorsionSet F 2 := by
    refine ⟨?_, ?_⟩
    · rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]; exact Subgroup.mem_top _
    · decide
  have hz1 : z ≠ 1 := by decide
  have heq := hst 3 1 (by decide) (by decide) (le_refl 1) z hz hz1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let eSt := qExactStretchedEquivOrbits F 3 1 2 (by decide)
  rw [Nat.card_congr eSt] at heq
  let SubOrbits := {o : MulAction.orbitRel.Quotient (AutStar F (Fin 1 → ZMod 3))ᵐᵒᵖ
      (NormCocycle F (Fin 1 → ZMod 3)) //
      (qClassPrimePowEquivOrbits F 3 1).symm o ∉ QNonexact F 3 1 ∧
      orbitMeetsRestrictedCocycles 3 1 2 o }
  let liftPred : ∀ x : SubOrbits, ∃ μ : NormCocycle F (Fin 1 → ZMod 3),
      μ ∈ restrictedCocycles F 3 1 2 z ∧ Quotient.mk'' μ = x.1 := fun ⟨o, _, ho⟩ ↦ by
    induction o using Quotient.ind with | _ θ =>
    rw [orbitMeetsRestrictedCocycles_mk] at ho
    rcases ho with ⟨z', hz', hz'1, hθ⟩
    have hzp := zpowers_eq_of_card_centerTorsion_eq_prime hcardZ2 hz' hz'1 hz hz1
    rw [← restrictedCocycles_eq_of_zpowers_eq_of_ne (by decide) hz'.1 hz.1 hzp]
    exact ⟨θ, hθ, rfl⟩
  let f : SubOrbits → OOrbits F 3 1 2 z hz := fun x ↦
    OOrbits.mk ⟨Classical.choose (liftPred x), (Classical.choose_spec (liftPred x)).1⟩
  let j := oorbitsToOrbits F 3 1 2 z hz
  have hf_inj : Function.Injective f := fun x₁ x₂ hx ↦ by
    apply Subtype.ext
    have h1 := congrArg j hx
    have hspec : ∀ x, j (f x) = x.1 := fun x ↦ by
      dsimp only [j, f]; rw [oorbitsToOrbits_mk]
      exact (Classical.choose_spec (liftPred x)).2
    rwa [hspec x₁, hspec x₂] at h1
  have hbij := bijective_of_injective_of_card_eq hf_inj heq
  let o0 : OOrbits F 3 1 2 z hz := OOrbits.mk (0 : restrictedCocycles F 3 1 2 z)
  obtain ⟨⟨o, hnot, ho⟩, ho0⟩ := hbij.2 o0
  have ho_eq : o = Quotient.mk'' (0 : NormCocycle F (Fin 1 → ZMod 3)) := by
    have h1 := congrArg j ho0
    have hspec : j (f ⟨o, hnot, ho⟩) = o := by
      dsimp only [j, f]; rw [oorbitsToOrbits_mk]
      exact (Classical.choose_spec (liftPred ⟨o, hnot, ho⟩)).2
    rw [hspec] at h1
    exact h1.trans (oorbitsToOrbits_mk F 3 1 2 z hz 0)
  rw [ho_eq] at hnot
  apply hnot
  rw [mem_qNonexact_symm_mk_iff]
  refine ⟨Multiplicative.ofAdd 2, ⟨?_, ?_⟩, by decide, ?_⟩
  · rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]; exact Subgroup.mem_top _
  · decide
  · exact Submodule.zero_mem _

/-! #### Lemma `lem:C4C2`: Orbit Counting for `F = C_4 × C_2` -/

/-- Underlying group `C_4 × C_2` used in `lem:C4C2`. -/
abbrev C4C2 : Type := Multiplicative (ZMod 4 × ZMod 2)
/-- Order-2 element `z₁ = (2, 0)` of `C_4 × C_2`. -/
def c4c2Z1 : C4C2 := Multiplicative.ofAdd (2, 0)
/-- Order-2 element `z₂ = (0, 1)` of `C_4 × C_2`. -/
def c4c2Z2 : C4C2 := Multiplicative.ofAdd (0, 1)
private def c4c2Z3 : C4C2 := Multiplicative.ofAdd (2, 1)

/-- `z₁ = (2, 0)` lies in `Z_2(C_4 × C_2)`. -/
theorem c4c2_z1_mem : c4c2Z1 ∈ Loop.centerTorsionSet C4C2 2 := by
  refine ⟨?_, by decide⟩
  rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]; exact Subgroup.mem_top _

/-- `z₂ = (0, 1)` lies in `Z_2(C_4 × C_2)`. -/
theorem c4c2_z2_mem : c4c2Z2 ∈ Loop.centerTorsionSet C4C2 2 := by
  refine ⟨?_, by decide⟩
  rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]; exact Subgroup.mem_top _

private theorem c4c2_z3_mem : c4c2Z3 ∈ Loop.centerTorsionSet C4C2 2 := by
  refine ⟨?_, by decide⟩
  rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]; exact Subgroup.mem_top _

private theorem c4c2_z1_ne : c4c2Z1 ≠ 1 := by decide
private theorem c4c2_z2_ne : c4c2Z2 ≠ 1 := by decide
private theorem c4c2_z3_ne : c4c2Z3 ≠ 1 := by decide

private theorem c4c2_mem_centerTorsion_cases {z : C4C2} (hz : z ∈ Loop.centerTorsionSet C4C2 2)
    (hz1 : z ≠ 1) : z = c4c2Z1 ∨ z = c4c2Z2 ∨ z = c4c2Z3 := by
  have h2 : Loop.powLeft C4C2 z 2 = 1 := hz.2
  clear hz
  revert z h2 hz1; decide

/-- Quotient `F / ⟨z₁⟩ ≃* C_2 × C_2` for `F = C_4 × C_2` and `z₁ = (2, 0)`. -/
theorem c4c2_quotient_z1 :
    Nonempty (Loop.Quotient (Subgroup.zpowers c4c2Z1 : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z1)) ≃*
      Multiplicative (ZMod 2 × ZMod 2)) := by
  let hN := Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z1)
  let π : C4C2 →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        (((Multiplicative.toAdd x).1.val : ZMod 2), (Multiplicative.toAdd x).2)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        rcases hx : Multiplicative.toAdd x with ⟨a1, b1⟩
        rcases hy : Multiplicative.toAdd y with ⟨a2, b2⟩
        have h : (((a1 + a2).val : ℕ) : ZMod 2) = (a1.val : ZMod 2) + (a2.val : ZMod 2) :=
          (by decide : ∀ (u v : ZMod 4),
            (((u + v).val : ℕ) : ZMod 2) = (u.val : ZMod 2) + (v.val : ZMod 2)) a1 a2
        rw [toAdd_mul, hx, hy]
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [h]; rfl }
  have hvan : ∀ x ∈ (Subgroup.zpowers c4c2Z1 : Set C4C2), π x = 1 := by
    intro x hx
    have hmem : x ∈ ({1, c4c2Z1} : Set C4C2) := by
      rcases hx with ⟨k, rfl⟩
      have h2 : c4c2Z1 ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; change c4c2Z1 ^ (m + m) = 1; rw [← two_mul, zpow_mul, h2, one_zpow]
      · right; change c4c2Z1 ^ (2 * m + 1) ∈ ({c4c2Z1} : Set C4C2)
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]; rfl
    rcases hmem with rfl | rfl <;> decide
  let φ := Loop.Quotient.lift hN π hvan
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [Loop.Quotient.lift_injective_iff]
    intro x hx
    have hmem : x ∈ ({1, c4c2Z1} : Set C4C2) := by revert x hx; decide
    rcases hmem with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers c4c2Z1
  · intro y
    rcases hy : Multiplicative.toAdd y with ⟨u, v⟩
    refine ⟨Loop.Quotient.mk' hN (Multiplicative.ofAdd ((u.val : ZMod 4), v)), ?_⟩
    rw [Loop.Quotient.lift_mk']
    have hy' : y = Multiplicative.ofAdd (u, v) := by rw [← hy, ofAdd_toAdd]
    rw [hy']
    change Multiplicative.ofAdd ((((u.val : ZMod 4).val : ℕ) : ZMod 2), v) =
      Multiplicative.ofAdd (u, v)
    exact congrArg Multiplicative.ofAdd
      (Prod.ext ((by decide : ∀ a : ZMod 2, (((a.val : ZMod 4).val : ℕ) : ZMod 2) = a) u) rfl)

/-- Quotient `F / ⟨z₂⟩ ≃* C_4` for `F = C_4 × C_2` and `z₂ = (0, 1)`. -/
theorem c4c2_quotient_z2 :
    Nonempty (Loop.Quotient (Subgroup.zpowers c4c2Z2 : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z2)) ≃*
      Multiplicative (ZMod 4)) := by
  let hN := Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z2)
  let π : C4C2 →* Multiplicative (ZMod 4) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x).1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hvan : ∀ x ∈ (Subgroup.zpowers c4c2Z2 : Set C4C2), π x = 1 := by
    intro x hx
    have hmem : x ∈ ({1, c4c2Z2} : Set C4C2) := by
      rcases hx with ⟨k, rfl⟩
      have h2 : c4c2Z2 ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; change c4c2Z2 ^ (m + m) = 1; rw [← two_mul, zpow_mul, h2, one_zpow]
      · right; change c4c2Z2 ^ (2 * m + 1) ∈ ({c4c2Z2} : Set C4C2)
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]; rfl
    rcases hmem with rfl | rfl <;> decide
  let φ := Loop.Quotient.lift hN π hvan
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [Loop.Quotient.lift_injective_iff]
    intro x hx
    have hmem : x ∈ ({1, c4c2Z2} : Set C4C2) := by revert x hx; decide
    rcases hmem with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers c4c2Z2
  · intro y
    exact ⟨Loop.Quotient.mk' hN (Multiplicative.ofAdd (Multiplicative.toAdd y, 0)), rfl⟩

private theorem c4c2_mulAut_fix_z1 (α : MulAut C4C2) : α c4c2Z1 = c4c2Z1 := by
  let u : C4C2 := Multiplicative.ofAdd (1, 0)
  have hu : u * u = c4c2Z1 := by decide
  have hsq : ∀ x : C4C2, x * x = 1 ∨ x * x = c4c2Z1 := by decide
  have h1 : α u * α u = α c4c2Z1 := by rw [← map_mul, hu]
  have hne : α c4c2Z1 ≠ 1 := fun h ↦ c4c2_z1_ne (α.injective (h.trans (map_one α).symm))
  rcases hsq (α u) with h | h
  · exact absurd (h1.symm.trans h) hne
  · exact h1.symm.trans h

private def c4c2SwapMulAut : MulAut C4C2 where
  toFun x := Multiplicative.ofAdd
    ((Multiplicative.toAdd x).1 + (if (Multiplicative.toAdd x).2 = 1 then 2 else 0),
     (Multiplicative.toAdd x).2)
  invFun x := Multiplicative.ofAdd
    ((Multiplicative.toAdd x).1 + (if (Multiplicative.toAdd x).2 = 1 then 2 else 0),
     (Multiplicative.toAdd x).2)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

private theorem c4c2_autStarStab_z1_eq_top (p d : ℕ) :
    AutStarStab C4C2 p d c4c2Z1 c4c2_z1_mem.1 = ⊤ := by
  rw [eq_top_iff]; intro g _
  rw [mem_autStarStab_iff]
  have hfix : g.alpha c4c2Z1 = c4c2Z1 := c4c2_mulAut_fix_z1 g.alpha
  have heq : (⟨g.alpha c4c2Z1, (Loop.map_mem_center_iff g.alpha c4c2Z1).mpr c4c2_z1_mem.1⟩ :
      Loop.center C4C2) = ⟨c4c2Z1, c4c2_z1_mem.1⟩ := Subtype.ext hfix
  rw [heq]

private theorem c4c2_autStarStab_z2_iff {p d : ℕ} (g : AutStar C4C2 (Fin d → ZMod p)) :
    g ∈ AutStarStab C4C2 p d c4c2Z2 c4c2_z2_mem.1 ↔ g.alpha c4c2Z2 = c4c2Z2 := by
  let _ := Loop.centerGroup C4C2
  rw [mem_autStarStab_iff]
  constructor
  · intro heq
    have hmem : (⟨g.alpha c4c2Z2, (Loop.map_mem_center_iff g.alpha c4c2Z2).mpr
        c4c2_z2_mem.1⟩ : Loop.center C4C2) ∈
        Subgroup.zpowers (⟨c4c2Z2, c4c2_z2_mem.1⟩ : Loop.center C4C2) :=
      heq ▸ Subgroup.mem_zpowers _
    rcases hmem with ⟨k, hk⟩
    have hval : g.alpha c4c2Z2 = c4c2Z2 ∨ g.alpha c4c2Z2 = 1 := by
      have hk_eq : (⟨c4c2Z2, c4c2_z2_mem.1⟩ : Loop.center C4C2) ^ k =
          ⟨g.alpha c4c2Z2, (Loop.map_mem_center_iff g.alpha c4c2Z2).mpr c4c2_z2_mem.1⟩ := hk
      have h2 : (⟨c4c2Z2, c4c2_z2_mem.1⟩ : Loop.center C4C2) ^ (2 : ℤ) = 1 := by
        apply Subtype.ext; decide
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · right
        rw [← two_mul, zpow_mul, h2, one_zpow] at hk_eq
        exact (congrArg Subtype.val hk_eq).symm
      · left
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk_eq
        exact (congrArg Subtype.val hk_eq).symm
    rcases hval with h | h
    · exact h
    · exact absurd (g.alpha.injective (h.trans (map_one g.alpha).symm)) c4c2_z2_ne
  · intro heq
    have hsub : (⟨g.alpha c4c2Z2, (Loop.map_mem_center_iff g.alpha c4c2Z2).mpr c4c2_z2_mem.1⟩ :
        Loop.center C4C2) = ⟨c4c2Z2, c4c2_z2_mem.1⟩ := Subtype.ext heq
    rw [hsub]

private theorem c4c2_gen_sq_mul_z1_inv :
    (Multiplicative.ofAdd (1, 0) : C4C2) ^ 2 * c4c2Z1⁻¹ = 1 := by decide

private theorem c4c2_gen_sq_mul_z2_mul_z3_inv :
    ((Multiplicative.ofAdd (1, 0) : C4C2) ^ 2 * c4c2Z2) * c4c2Z3⁻¹ = 1 := by decide

private theorem c4c2_split_zero_orbit {p d : ℕ} [hp : Fact p.Prime]
    (θ : NormCocycle C4C2 (Fin d → ZMod p))
    (h12 : (θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z1 ∧
              θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z2) ∨
           (θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z2 ∧
              θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z3)) :
    (Quotient.mk'' θ : MulAction.orbitRel.Quotient
      (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ (NormCocycle C4C2 (Fin d → ZMod p))) =
      Quotient.mk'' (0 : NormCocycle C4C2 (Fin d → ZMod p)) := by
  let L := CartesianLoop θ
  have hz1_mem : ∀ (hθ : θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z1),
      CartesianLoop.sec θ c4c2Z1 ∈ Loop.center L := fun hθ ↦
    (cartesianLoop_mem_center_iff θ c4c2Z1 0).mpr
      ⟨c4c2_z1_mem.1, (mem_restrictedCocycles_iff.mp hθ).1⟩
  have hz2_mem : ∀ (hθ : θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z2),
      CartesianLoop.sec θ c4c2Z2 ∈ Loop.center L := fun hθ ↦
    (cartesianLoop_mem_center_iff θ c4c2Z2 0).mpr
      ⟨c4c2_z2_mem.1, (mem_restrictedCocycles_iff.mp hθ).1⟩
  have hz3_mem : ∀ (hθ : θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z3),
      CartesianLoop.sec θ c4c2Z3 ∈ Loop.center L := fun hθ ↦
    (cartesianLoop_mem_center_iff θ c4c2Z3 0).mpr
      ⟨c4c2_z3_mem.1, (mem_restrictedCocycles_iff.mp hθ).1⟩
  have hall : ∀ x : C4C2, x ∈ ({1, c4c2Z1, c4c2Z2, c4c2Z3} : Set C4C2) →
      ∃ c ∈ Loop.center L, c.fst = x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, Loop.one_mem_center, rfl⟩
    · rcases h12 with ⟨h1, _⟩ | ⟨h2, h3⟩
      · exact ⟨CartesianLoop.sec θ c4c2Z1, hz1_mem h1, rfl⟩
      · refine ⟨CartesianLoop.sec θ c4c2Z2 * CartesianLoop.sec θ c4c2Z3,
          Loop.mul_mem_center (hz2_mem h2) (hz3_mem h3), ?_⟩
        rw [CartesianLoop.mul_fst, CartesianLoop.sec_fst, CartesianLoop.sec_fst]; decide
    · rcases h12 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact ⟨CartesianLoop.sec θ c4c2Z2, hz2_mem h2, rfl⟩
    · rcases h12 with ⟨h1, h2⟩ | ⟨_, h3⟩
      · refine ⟨CartesianLoop.sec θ c4c2Z1 * CartesianLoop.sec θ c4c2Z2,
          Loop.mul_mem_center (hz1_mem h1) (hz2_mem h2), ?_⟩
        rw [CartesianLoop.mul_fst, CartesianLoop.sec_fst, CartesianLoop.sec_fst]; decide
      · exact ⟨CartesianLoop.sec θ c4c2Z3, hz3_mem h3, rfl⟩
  have hmem_of_set : ∀ w : L, w.fst ∈ ({1, c4c2Z1, c4c2Z2, c4c2Z3} : Set C4C2) →
      w ∈ Loop.center L := by
    intro w hw
    obtain ⟨c, hc, hcf⟩ := hall w.fst hw
    have hdiv : Quasigroup.ldiv c w ∈ CartesianLoop.centerSubloop θ := by
      rw [CartesianLoop.mem_centerSubloop_iff]
      apply Quasigroup.mul_left_cancel (x := c.fst)
      rw [← CartesianLoop.mul_fst, Quasigroup.mul_ldiv_cancel, hcf, mul_one]
    rw [← Quasigroup.mul_ldiv_cancel c w]
    exact Loop.mul_mem_center hc (CartesianLoop.centerSubloop_subset_center θ hdiv)
  let u0 := CartesianLoop.sec θ (Multiplicative.ofAdd (1, 0))
  let QZ := Loop.Quotient (Loop.center L) Loop.isNormalSubloop_center
  let πZ := Loop.Quotient.mk' (L := L) Loop.isNormalSubloop_center
  have hq2 : ∀ q : QZ, q = 1 ∨ q = πZ u0 := by
    intro q
    obtain ⟨w, rfl⟩ := Loop.Quotient.mk'_surjective Loop.isNormalSubloop_center q
    have hcases : w.fst ∈ ({1, c4c2Z1, c4c2Z2, c4c2Z3} : Set C4C2) ∨
        (Multiplicative.ofAdd (1, 0) : C4C2)⁻¹ * w.fst ∈
          ({1, c4c2Z1, c4c2Z2, c4c2Z3} : Set C4C2) := by
      generalize w.fst = y; revert y; decide
    rcases hcases with hw | hw
    · left; rw [Loop.Quotient.mk'_eq_one_iff]; exact hmem_of_set w hw
    · right; symm; rw [Loop.Quotient.mk'_eq_mk'_iff]
      refine hmem_of_set _ ?_
      have hldiv : (Quasigroup.ldiv u0 w).fst = (Multiplicative.ofAdd (1, 0) : C4C2)⁻¹ * w.fst := by
        apply Quasigroup.mul_left_cancel (x := (Multiplicative.ofAdd (1, 0) : C4C2))
        have hu0 : u0.fst = Multiplicative.ofAdd (1, 0) := rfl
        rw [← hu0, ← CartesianLoop.mul_fst, Quasigroup.mul_ldiv_cancel, hu0, ← mul_assoc,
          mul_inv_cancel, one_mul]
      rwa [hldiv]
  have hle2 : Nat.card QZ ≤ 2 := by
    classical
    let f : QZ → Bool := fun q ↦ decide (q = 1)
    have hinj : Function.Injective f := fun q₁ q₂ h ↦ by
      rcases hq2 q₁ with rfl | rfl <;> rcases hq2 q₂ with rfl | rfl
      · rfl
      · have h1 : decide (πZ u0 = 1) = true := by simpa [f] using h.symm
        exact (of_decide_eq_true h1).symm
      · have h1 : decide (πZ u0 = 1) = true := by simpa [f] using h
        exact of_decide_eq_true h1
      · rfl
    exact (Nat.card_le_card_of_injective f hinj).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])
  have hassoc := Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hle2
  let _ : CommGroup L := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
  have hpow_L : ∀ (x : L) (m : ℕ), x ^ m = Loop.powLeft L x m := fun x m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Loop.powLeft_succ, ih]
  have huv : ∃ u v : L, u.fst = Multiplicative.ofAdd (1, 0) ∧ v.fst = c4c2Z2 ∧
      u ^ 4 = 1 ∧ v ^ 2 = 1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hv_tor : (CartesianLoop.sec θ c4c2Z2) ^ 2 = 1 := by
        have hv_mem : CartesianLoop.sec θ c4c2Z2 ∈ Loop.centerTorsionSet L 2 := by
          rw [CartesianLoop.sec_def, cartesianLoop_mem_centerTorsionSet_iff]
          rcases h12 with ⟨_, h2⟩ | ⟨h2, _⟩ <;>
            exact ⟨c4c2_z2_mem, mem_restrictedCocycles_self_iff.mp h2⟩
        rw [hpow_L]; exact hv_mem.2
      refine ⟨u0, CartesianLoop.sec θ c4c2Z2, rfl, rfl, ?_, hv_tor⟩
      rcases h12 with ⟨h1, _⟩ | ⟨_, h3⟩
      · have hz1_tor : (CartesianLoop.sec θ c4c2Z1) ^ 2 = 1 := by
          have hz1_mem : CartesianLoop.sec θ c4c2Z1 ∈ Loop.centerTorsionSet L 2 := by
            rw [CartesianLoop.sec_def, cartesianLoop_mem_centerTorsionSet_iff]
            exact ⟨c4c2_z1_mem, mem_restrictedCocycles_self_iff.mp h1⟩
          rw [hpow_L]; exact hz1_mem.2
        have hdiff : u0 ^ 2 * (CartesianLoop.sec θ c4c2Z1)⁻¹ ∈ CartesianLoop.centerSubloop θ := by
          rw [CartesianLoop.mem_centerSubloop_iff]
          change CartesianLoop.proj θ (u0 ^ 2 * (CartesianLoop.sec θ c4c2Z1)⁻¹) = 1
          rw [map_mul, map_pow, map_inv]
          have hu1 : CartesianLoop.proj θ u0 = Multiplicative.ofAdd (1, 0) := rfl
          have hz1p : CartesianLoop.proj θ (CartesianLoop.sec θ c4c2Z1) = c4c2Z1 := rfl
          rw [hu1, hz1p]
          exact c4c2_gen_sq_mul_z1_inv
        have hdiff2 : (u0 ^ 2 * (CartesianLoop.sec θ c4c2Z1)⁻¹) ^ 2 = 1 := by
          let a : Fin d → ZMod 2 := (u0 ^ 2 * (CartesianLoop.sec θ c4c2Z1)⁻¹).snd
          have heq : u0 ^ 2 * (CartesianLoop.sec θ c4c2Z1)⁻¹ =
              CartesianLoop.inl θ (Multiplicative.ofAdd a) := CartesianLoop.ext hdiff rfl
          rw [heq, ← map_pow, ← ofAdd_nsmul, zmod_fun_nsmul_zero, ofAdd_zero, map_one]
        rw [mul_pow, inv_pow, hz1_tor, inv_one, mul_one] at hdiff2
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hdiff2]
      · have hz3_tor : (CartesianLoop.sec θ c4c2Z3) ^ 2 = 1 := by
          have hz3_mem : CartesianLoop.sec θ c4c2Z3 ∈ Loop.centerTorsionSet L 2 := by
            rw [CartesianLoop.sec_def, cartesianLoop_mem_centerTorsionSet_iff]
            exact ⟨c4c2_z3_mem, mem_restrictedCocycles_self_iff.mp h3⟩
          rw [hpow_L]; exact hz3_mem.2
        have hdiff : (u0 ^ 2 * CartesianLoop.sec θ c4c2Z2) * (CartesianLoop.sec θ c4c2Z3)⁻¹ ∈
            CartesianLoop.centerSubloop θ := by
          rw [CartesianLoop.mem_centerSubloop_iff]
          change CartesianLoop.proj θ
            ((u0 ^ 2 * CartesianLoop.sec θ c4c2Z2) * (CartesianLoop.sec θ c4c2Z3)⁻¹) = 1
          rw [map_mul, map_mul, map_pow, map_inv]
          have hu1 : CartesianLoop.proj θ u0 = Multiplicative.ofAdd (1, 0) := rfl
          have hz2p : CartesianLoop.proj θ (CartesianLoop.sec θ c4c2Z2) = c4c2Z2 := rfl
          have hz3p : CartesianLoop.proj θ (CartesianLoop.sec θ c4c2Z3) = c4c2Z3 := rfl
          rw [hu1, hz2p, hz3p]
          exact c4c2_gen_sq_mul_z2_mul_z3_inv
        have hdiff2 : ((u0 ^ 2 * CartesianLoop.sec θ c4c2Z2) *
            (CartesianLoop.sec θ c4c2Z3)⁻¹) ^ 2 = 1 := by
          let a : Fin d → ZMod 2 :=
            ((u0 ^ 2 * CartesianLoop.sec θ c4c2Z2) * (CartesianLoop.sec θ c4c2Z3)⁻¹).snd
          have heq : (u0 ^ 2 * CartesianLoop.sec θ c4c2Z2) * (CartesianLoop.sec θ c4c2Z3)⁻¹ =
              CartesianLoop.inl θ (Multiplicative.ofAdd a) := CartesianLoop.ext hdiff rfl
          rw [heq, ← map_pow, ← ofAdd_nsmul, zmod_fun_nsmul_zero, ofAdd_zero, map_one]
        rw [mul_pow, mul_pow, inv_pow, hz3_tor, inv_one, mul_one, hv_tor, mul_one] at hdiff2
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hdiff2]
    · have hndvd2 : ¬ 2 ∣ p := fun h ↦ hp2 ((Nat.dvd_prime hp.out).mp h |>.resolve_left
        (by decide) |>.symm)
      have hp_mod2 : p % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦
        hndvd2 (Nat.dvd_of_mod_eq_zero h0)
      have hex_k : ∃ k : ℕ, (p * k) % 8 = 1 := by
        have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases hp8 with h | h | h | h
        · exact ⟨1, by omega⟩
        · exact ⟨3, by omega⟩
        · exact ⟨5, by omega⟩
        · exact ⟨7, by omega⟩
      obtain ⟨k, hk⟩ := hex_k
      let w₁ : L := u0
      let w₂ : L := CartesianLoop.sec θ c4c2Z2
      have hw1_p : (w₁ ^ 4) ^ p = 1 := by
        have hfst : (w₁ ^ 4).fst = 1 := by
          have : CartesianLoop.proj θ (w₁ ^ 4) = (CartesianLoop.proj θ w₁) ^ 4 := map_pow _ _ 4
          have hw : CartesianLoop.proj θ w₁ = Multiplicative.ofAdd (1, 0) := rfl
          rw [CartesianLoop.proj_apply] at this; rw [this, hw]
          exact (by decide : (Multiplicative.ofAdd (1, 0) : C4C2) ^ 4 = 1)
        let a : Fin d → ZMod p := (w₁ ^ 4).snd
        have heq : w₁ ^ 4 = CartesianLoop.inl θ (Multiplicative.ofAdd a) :=
          CartesianLoop.ext hfst rfl
        rw [heq, ← map_pow, ← ofAdd_nsmul, zmod_fun_nsmul_zero, ofAdd_zero, map_one]
      have hw2_p : (w₂ ^ 2) ^ p = 1 := by
        have hfst : (w₂ ^ 2).fst = 1 := by
          have : CartesianLoop.proj θ (w₂ ^ 2) = (CartesianLoop.proj θ w₂) ^ 2 := map_pow _ _ 2
          have hw : CartesianLoop.proj θ w₂ = c4c2Z2 := rfl
          rw [CartesianLoop.proj_apply] at this; rw [this, hw]
          exact (by decide : c4c2Z2 ^ 2 = 1)
        let a : Fin d → ZMod p := (w₂ ^ 2).snd
        have heq : w₂ ^ 2 = CartesianLoop.inl θ (Multiplicative.ofAdd a) :=
          CartesianLoop.ext hfst rfl
        rw [heq, ← map_pow, ← ofAdd_nsmul, zmod_fun_nsmul_zero, ofAdd_zero, map_one]
      refine ⟨w₁ ^ (p * k), w₂ ^ (p * k), ?_, ?_, ?_, ?_⟩
      · have hproj : CartesianLoop.proj θ (w₁ ^ (p * k)) = (CartesianLoop.proj θ w₁) ^ (p * k) :=
          map_pow _ _ _
        rw [CartesianLoop.proj_apply] at hproj
        have hw : CartesianLoop.proj θ w₁ = Multiplicative.ofAdd (1, 0) := rfl
        rw [hproj, hw, ← Nat.div_add_mod (p * k) 8, hk, pow_add, pow_mul,
          show (Multiplicative.ofAdd (1, 0) : C4C2) ^ 8 = 1 from by decide, one_pow, one_mul,
          pow_one]
      · have hproj : CartesianLoop.proj θ (w₂ ^ (p * k)) = (CartesianLoop.proj θ w₂) ^ (p * k) :=
          map_pow _ _ _
        rw [CartesianLoop.proj_apply] at hproj
        have hw : CartesianLoop.proj θ w₂ = c4c2Z2 := rfl
        rw [hproj, hw, ← Nat.div_add_mod (p * k) 8, hk, pow_add, pow_mul,
          show c4c2Z2 ^ 8 = 1 from by decide, one_pow, one_mul, pow_one]
      · rw [← pow_mul, mul_comm (p * k) 4, pow_mul, pow_mul, hw1_p, one_pow]
      · rw [← pow_mul, mul_comm (p * k) 2, pow_mul, pow_mul, hw2_p, one_pow]
  obtain ⟨u, v, hu_fst, hv_fst, hu4, hv2⟩ := huv
  let s : C4C2 →* L :=
    { toFun := fun x ↦ u ^ (Multiplicative.toAdd x).1.val * v ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
        rcases hy : Multiplicative.toAdd y with ⟨y1, y2⟩
        have h1 : u ^ (x1 + y1).val = u ^ x1.val * u ^ y1.val := by
          rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (x1.val + y1.val) 4, pow_add, pow_mul, hu4, one_pow,
            one_mul]
        have h2 : v ^ (x2 + y2).val = v ^ x2.val * v ^ y2.val := by
          rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (x2.val + y2.val) 2, pow_add, pow_mul, hv2, one_pow,
            one_mul]
        rw [toAdd_mul, hx, hy]
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [h1, h2, mul_mul_mul_comm] }
  have hs_proj : ∀ x : C4C2, CartesianLoop.proj θ (s x) = x := fun x ↦ by
    rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
    have hx' : x = Multiplicative.ofAdd (x1, x2) := by rw [← hx, ofAdd_toAdd]
    dsimp only [s, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hx, map_mul, map_pow, map_pow, CartesianLoop.proj_apply, CartesianLoop.proj_apply, hu_fst,
      hv_fst, hx']
    exact (by decide : ∀ (a : ZMod 4) (b : ZMod 2),
      (Multiplicative.ofAdd (1, 0) : C4C2) ^ a.val * c4c2Z2 ^ b.val =
        Multiplicative.ofAdd (a, b)) x1 x2
  let ψ : CartesianLoop (0 : NormCocycle C4C2 (Fin d → ZMod p)) →* L :=
    { toFun := fun q ↦ s q.fst * CartesianLoop.inl θ (Multiplicative.ofAdd q.snd)
      map_one' := by
        apply CartesianLoop.ext <;> simp [s, ofAdd_zero]
      map_mul' := fun q₁ q₂ ↦ by
        have hmul0 : (q₁ * q₂).fst = q₁.fst * q₂.fst ∧ (q₁ * q₂).snd = q₁.snd + q₂.snd := by
          simp [CartesianLoop.mul_fst, CartesianLoop.mul_snd]
        rw [hmul0.1, hmul0.2, map_mul, ofAdd_add, map_mul, mul_mul_mul_comm] }
  have hψ_inl : ∀ k : Multiplicative (Fin d → ZMod p),
      ψ (CartesianLoop.inl 0 k) = CartesianLoop.inl θ k := fun k ↦ by
    change s (CartesianLoop.inl 0 k).fst *
      CartesianLoop.inl θ (Multiplicative.ofAdd (CartesianLoop.inl 0 k).snd) = CartesianLoop.inl θ k
    simp [CartesianLoop.inl_apply]
  have hψ_proj : ∀ q, CartesianLoop.proj θ (ψ q) = CartesianLoop.proj 0 q := fun q ↦ by
    change CartesianLoop.proj θ (s q.fst * CartesianLoop.inl θ (Multiplicative.ofAdd q.snd)) =
      q.fst
    rw [map_mul, hs_proj,
      (CartesianLoop.isNuclearExtension θ).1.proj_inl (Multiplicative.ofAdd q.snd), mul_one]
  have hbij := Loop.bijective_of_comp_inl_of_proj_comp
    (CartesianLoop.isNuclearExtension (0 : NormCocycle C4C2 (Fin d → ZMod p))).1
    (CartesianLoop.isNuclearExtension θ).1 ψ hψ_inl hψ_proj
  let φ : CartesianLoop (0 : NormCocycle C4C2 (Fin d → ZMod p)) ≃* L :=
    MulEquiv.ofBijective ψ hbij
  have hφ_img : φ '' CartesianLoop.centerSubloop 0 = CartesianLoop.centerSubloop θ := by
    rw [← CartesianLoop.range_inl_eq_centerSubloop, ← CartesianLoop.range_inl_eq_centerSubloop]
    ext y; constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (hψ_inl k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨CartesianLoop.inl 0 k, ⟨k, rfl⟩, hψ_inl k⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := existsUnique_autStar_of_iso φ hφ_img
  apply Quotient.sound
  change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
    (NormCocycle C4C2 (Fin d → ZMod p))).r θ 0
  rw [MulAction.orbitRel_apply]
  exact ⟨MulOpposite.op g, hg.symm⟩

private theorem c4c2_card_oorbits_union {p d : ℕ} [hp : Fact p.Prime] :
    let j₁ := oorbitsToOrbits C4C2 p d 2 c4c2Z1 c4c2_z1_mem
    let j₂ := oorbitsToOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem
    Nat.card (↥(Set.range j₁ ∪ Set.range j₂)) + 1 =
      Nat.card (OOrbits C4C2 p d 2 c4c2Z1 c4c2_z1_mem) +
        Nat.card (OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem) := by
  classical
  intro j₁ j₂
  have hj₁_inj : Function.Injective j₁ := by
    intro o₁ o₂ h
    induction o₁ using OOrbits.ind with | _ θ₁ =>
    induction o₂ using OOrbits.ind with | _ θ₂ =>
    simp only [j₁, oorbitsToOrbits_mk, Quotient.eq] at h
    change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
      (NormCocycle C4C2 (Fin d → ZMod p))).r θ₁.1 θ₂.1 at h
    rw [MulAction.orbitRel_apply] at h
    rcases h with ⟨g, hg⟩
    rw [OOrbits.eq_iff]
    have hg_mem : g.unop ∈ AutStarStab C4C2 p d c4c2Z1 c4c2_z1_mem.1 := by
      rw [c4c2_autStarStab_z1_eq_top]; trivial
    exact ⟨⟨g.unop, hg_mem⟩, hg⟩
  let g₀ : AutStar C4C2 (Fin d → ZMod p) := ⟨c4c2SwapMulAut, 0, 0⟩
  have hg₀_zero : AutStar.actCocycle g₀ (0 : NormCocycle C4C2 (Fin d → ZMod p)) = 0 := by
    apply NormCocycle.ext_curry; intro _ _
    simp [AutStar.actCocycle_apply, g₀]
  have hg₀_z2 : g₀.alpha c4c2Z2 = c4c2Z3 :=
    (by decide : c4c2SwapMulAut c4c2Z2 = c4c2Z3)
  have hg₀_z3 : g₀.alpha c4c2Z3 = c4c2Z2 :=
    (by decide : c4c2SwapMulAut c4c2Z3 = c4c2Z2)
  have hj₂_inj : Function.Injective j₂ := by
    intro o₁ o₂ h
    induction o₁ using OOrbits.ind with | _ θ₁ =>
    induction o₂ using OOrbits.ind with | _ θ₂ =>
    simp only [j₂, oorbitsToOrbits_mk, Quotient.eq] at h
    change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
      (NormCocycle C4C2 (Fin d → ZMod p))).r θ₁.1 θ₂.1 at h
    rw [MulAction.orbitRel_apply] at h
    rcases h with ⟨g, hg⟩
    have hg_act : AutStar.actCocycle g.unop θ₂.1 = θ₁.1 := hg
    by_cases hstab : g.unop ∈ AutStarStab C4C2 p d c4c2Z2 c4c2_z2_mem.1
    · rw [OOrbits.eq_iff]
      exact ⟨⟨g.unop, hstab⟩, hg_act⟩
    · have hα_ne2 : g.unop.alpha c4c2Z2 ≠ c4c2Z2 :=
        (c4c2_autStarStab_z2_iff g.unop).not.mp hstab
      have hα_ne1 : g.unop.alpha c4c2Z2 ≠ 1 :=
        fun h1 ↦ c4c2_z2_ne (g.unop.alpha.injective (h1.trans (map_one g.unop.alpha).symm))
      have hα_neZ1 : g.unop.alpha c4c2Z2 ≠ c4c2Z1 := fun h1 ↦
        (by decide : c4c2Z2 ≠ c4c2Z1)
          (g.unop.alpha.injective (h1.trans (c4c2_mulAut_fix_z1 g.unop.alpha).symm))
      have hα_mem := (Loop.map_mem_centerTorsionSet_iff g.unop.alpha 2 c4c2Z2).mpr c4c2_z2_mem
      have hα_z3 : g.unop.alpha c4c2Z2 = c4c2Z3 := by
        rcases c4c2_mem_centerTorsion_cases hα_mem hα_ne1 with h | h | h
        · exact absurd h hα_neZ1
        · exact absurd h hα_ne2
        · exact h
      have hθ₁_z3 : θ₁.1 ∈ restrictedCocycles C4C2 p d 2 c4c2Z3 := by
        rw [← hg_act, ← hα_z3]
        exact (actCocycle_mem_restrictedCocycles_iff c4c2_z2_mem g.unop θ₂.1).mpr θ₂.2
      have ho₁ : Quotient.mk'' θ₁.1 = (Quotient.mk''
          (0 : NormCocycle C4C2 (Fin d → ZMod p)) : MulAction.orbitRel.Quotient
          (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ (NormCocycle C4C2 (Fin d → ZMod p))) :=
        c4c2_split_zero_orbit θ₁.1 (Or.inr ⟨θ₁.2, hθ₁_z3⟩)
      have ho₂ : Quotient.mk'' θ₂.1 = (Quotient.mk''
          (0 : NormCocycle C4C2 (Fin d → ZMod p)) : MulAction.orbitRel.Quotient
          (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ (NormCocycle C4C2 (Fin d → ZMod p))) := by
        rw [← ho₁]; apply Quotient.sound
        change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
          (NormCocycle C4C2 (Fin d → ZMod p))).r _ _
        refine MulAction.orbitRel_apply.mpr ⟨g⁻¹, ?_⟩
        change AutStar.actCocycle g.unop⁻¹ θ₁.1 = θ₂.1
        rw [← hg_act, ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
      have hzero_stab : ∀ θ : restrictedCocycles C4C2 p d 2 c4c2Z2,
          (Quotient.mk'' θ.1 : MulAction.orbitRel.Quotient
            (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ (NormCocycle C4C2 (Fin d → ZMod p))) =
            Quotient.mk'' 0 →
          (OOrbits.mk θ : OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem) =
            OOrbits.mk (0 : restrictedCocycles C4C2 p d 2 c4c2Z2) := by
        intro θ hθ
        rw [Quotient.eq] at hθ
        change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
          (NormCocycle C4C2 (Fin d → ZMod p))).r θ.1 0 at hθ
        rw [MulAction.orbitRel_apply] at hθ
        rcases hθ with ⟨k, hk⟩
        have hk_act : AutStar.actCocycle k.unop 0 = θ.1 := hk
        by_cases hk_stab : k.unop ∈ AutStarStab C4C2 p d c4c2Z2 c4c2_z2_mem.1
        · rw [OOrbits.eq_iff]
          exact ⟨⟨k.unop, hk_stab⟩, hk_act⟩
        · have hk_z3 : k.unop.alpha c4c2Z2 = c4c2Z3 := by
            have hk1 : k.unop.alpha c4c2Z2 ≠ 1 :=
              fun h ↦ c4c2_z2_ne (k.unop.alpha.injective (h.trans (map_one k.unop.alpha).symm))
            have hkZ1 : k.unop.alpha c4c2Z2 ≠ c4c2Z1 := fun h ↦
              (by decide : c4c2Z2 ≠ c4c2Z1)
                (k.unop.alpha.injective (h.trans (c4c2_mulAut_fix_z1 k.unop.alpha).symm))
            rcases c4c2_mem_centerTorsion_cases
                ((Loop.map_mem_centerTorsionSet_iff k.unop.alpha 2 c4c2Z2).mpr c4c2_z2_mem)
                hk1 with h | h | h
            · exact absurd h hkZ1
            · exact absurd h ((c4c2_autStarStab_z2_iff k.unop).not.mp hk_stab)
            · exact h
          have hk_z3_2 : k.unop.alpha c4c2Z3 = c4c2Z2 := by
            have h1 : k.unop.alpha c4c2Z3 ≠ 1 :=
              fun h ↦ c4c2_z3_ne (k.unop.alpha.injective (h.trans (map_one k.unop.alpha).symm))
            have hZ1 : k.unop.alpha c4c2Z3 ≠ c4c2Z1 := fun h ↦
              (by decide : c4c2Z3 ≠ c4c2Z1)
                (k.unop.alpha.injective (h.trans (c4c2_mulAut_fix_z1 k.unop.alpha).symm))
            have hZ3 : k.unop.alpha c4c2Z3 ≠ c4c2Z3 := fun h ↦
              (by decide : c4c2Z2 ≠ c4c2Z3) (k.unop.alpha.injective (hk_z3.trans h.symm))
            rcases c4c2_mem_centerTorsion_cases
                ((Loop.map_mem_centerTorsionSet_iff k.unop.alpha 2 c4c2Z3).mpr c4c2_z3_mem)
                h1 with h | h | h
            · exact absurd h hZ1
            · exact h
            · exact absurd h hZ3
          have hgk_stab : g₀ * k.unop ∈ AutStarStab C4C2 p d c4c2Z2 c4c2_z2_mem.1 := by
            rw [c4c2_autStarStab_z2_iff, AutStar.mul_alpha_apply, hg₀_z2, hk_z3_2]
          rw [OOrbits.eq_iff]
          refine ⟨⟨g₀ * k.unop, hgk_stab⟩, ?_⟩
          change AutStar.actCocycle (g₀ * k.unop) 0 = θ.1
          rw [AutStar.actCocycle_mul, hg₀_zero, hk_act]
      exact (hzero_stab θ₁ ho₁).trans (hzero_stab θ₂ ho₂).symm
  have hinter : Set.range j₁ ∩ Set.range j₂ =
      {Quotient.mk'' (0 : NormCocycle C4C2 (Fin d → ZMod p))} := by
    ext o; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨o1, rfl⟩, ⟨o2, ho2⟩⟩
      induction o1 using OOrbits.ind with | _ θ₁ =>
      induction o2 using OOrbits.ind with | _ θ₂ =>
      simp only [j₁, j₂, oorbitsToOrbits_mk, Quotient.eq] at ho2
      change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle C4C2 (Fin d → ZMod p))).r θ₂.1 θ₁.1 at ho2
      rw [MulAction.orbitRel_apply] at ho2
      rcases ho2 with ⟨g, hg⟩
      have hg_act : AutStar.actCocycle g.unop θ₁.1 = θ₂.1 := hg
      have hθ₁_alpha : θ₁.1 ∈ restrictedCocycles C4C2 p d 2 (g.unop.alpha.symm c4c2Z2) := by
        have hg_symm : AutStar.actCocycle g.unop⁻¹ θ₂.1 = θ₁.1 := by
          rw [← hg_act, ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
        rw [← hg_symm]
        exact (actCocycle_mem_restrictedCocycles_iff c4c2_z2_mem g.unop⁻¹ θ₂.1).mpr θ₂.2
      have hα_cases : g.unop.alpha.symm c4c2Z2 = c4c2Z2 ∨ g.unop.alpha.symm c4c2Z2 = c4c2Z3 := by
        have hm := (Loop.map_mem_centerTorsionSet_iff g.unop.alpha.symm 2 c4c2Z2).mpr c4c2_z2_mem
        have h1 : g.unop.alpha.symm c4c2Z2 ≠ 1 := fun h ↦ c4c2_z2_ne
          (g.unop.alpha.symm.injective (h.trans (map_one g.unop.alpha.symm).symm))
        have hZ1 : g.unop.alpha.symm c4c2Z2 ≠ c4c2Z1 := fun h ↦
          (by decide : c4c2Z2 ≠ c4c2Z1)
            (g.unop.alpha.symm.injective (h.trans (c4c2_mulAut_fix_z1 g.unop.alpha.symm).symm))
        rcases c4c2_mem_centerTorsion_cases hm h1 with h | h | h
        · exact absurd h hZ1
        · exact Or.inl h
        · exact Or.inr h
      dsimp only [j₁]; rw [oorbitsToOrbits_mk]
      rcases hα_cases with h2 | h3
      · rw [h2] at hθ₁_alpha
        exact c4c2_split_zero_orbit θ₁.1 (Or.inl ⟨θ₁.2, hθ₁_alpha⟩)
      · rw [h3] at hθ₁_alpha
        have hg₀_z1 : g₀.alpha c4c2Z1 = c4c2Z1 := c4c2_mulAut_fix_z1 c4c2SwapMulAut
        have hact1 : AutStar.actCocycle g₀ θ₁.1 ∈ restrictedCocycles C4C2 p d 2 c4c2Z1 := by
          simpa only [hg₀_z1] using
            (actCocycle_mem_restrictedCocycles_iff c4c2_z1_mem g₀ θ₁.1).mpr θ₁.2
        have hact2 : AutStar.actCocycle g₀ θ₁.1 ∈ restrictedCocycles C4C2 p d 2 c4c2Z2 := by
          rw [← hg₀_z3]
          exact (actCocycle_mem_restrictedCocycles_iff c4c2_z3_mem g₀ θ₁.1).mpr hθ₁_alpha
        have ho_eq : (Quotient.mk'' θ₁.1 : MulAction.orbitRel.Quotient
            (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ (NormCocycle C4C2 (Fin d → ZMod p))) =
            Quotient.mk'' (AutStar.actCocycle g₀ θ₁.1) := by
          apply Quotient.sound
          change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
            (NormCocycle C4C2 (Fin d → ZMod p))).r _ _
          rw [MulAction.orbitRel_apply]
          refine ⟨MulOpposite.op g₀⁻¹, ?_⟩
          change AutStar.actCocycle g₀⁻¹ (AutStar.actCocycle g₀ θ₁.1) = θ₁.1
          rw [← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
        rw [ho_eq]
        exact c4c2_split_zero_orbit _ (Or.inl ⟨hact1, hact2⟩)
    · rintro rfl
      refine ⟨⟨OOrbits.mk (0 : restrictedCocycles C4C2 p d 2 c4c2Z1), rfl⟩,
        ⟨OOrbits.mk (0 : restrictedCocycles C4C2 p d 2 c4c2Z2), rfl⟩⟩
  let s1 := (Set.range j₁).toFinite.toFinset
  let s2 := (Set.range j₂).toFinite.toFinset
  have hcard1 : s1.card = Nat.card (OOrbits C4C2 p d 2 c4c2Z1 c4c2_z1_mem) := by
    have heq : ↥(Set.range j₁) ≃ ↥s1 := Equiv.subtypeEquivRight fun x ↦
      (Set.Finite.mem_toFinset _).symm
    rw [← Fintype.card_coe s1, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq]
    exact Nat.card_congr (Equiv.ofInjective j₁ hj₁_inj).symm
  have hcard2 : s2.card = Nat.card (OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem) := by
    have heq : ↥(Set.range j₂) ≃ ↥s2 := Equiv.subtypeEquivRight fun x ↦
      (Set.Finite.mem_toFinset _).symm
    rw [← Fintype.card_coe s2, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq]
    exact Nat.card_congr (Equiv.ofInjective j₂ hj₂_inj).symm
  have hcardU : (s1 ∪ s2).card = Nat.card (↥(Set.range j₁ ∪ Set.range j₂)) := by
    have heq : ↥(Set.range j₁ ∪ Set.range j₂) ≃ ↥(s1 ∪ s2) :=
      Equiv.subtypeEquivRight fun x ↦ by
        simp only [s1, s2, Finset.mem_union, Set.mem_union, Set.Finite.mem_toFinset]
    rw [← Fintype.card_coe (s1 ∪ s2), ← Nat.card_eq_fintype_card, ← Nat.card_congr heq]
  have hcardI : (s1 ∩ s2).card = 1 := by
    have hsi : s1 ∩ s2 = {Quotient.mk'' (0 : NormCocycle C4C2 (Fin d → ZMod p))} := by
      ext o
      simp only [s1, s2, Finset.mem_inter, Finset.mem_singleton, Set.Finite.mem_toFinset]
      have h := congrArg (o ∈ ·) hinter
      simpa only [Set.mem_inter_iff, Set.mem_singleton_iff] using (iff_of_eq h)
    rw [hsi, Finset.card_singleton]
  have hpie := Finset.card_union_add_card_inter s1 s2
  rw [hcardU, hcardI, hcard1, hcard2] at hpie
  exact hpie

private theorem c4c2_mem_union_iff {p d : ℕ} [Fact p.Prime]
    (o : MulAction.orbitRel.Quotient (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
      (NormCocycle C4C2 (Fin d → ZMod p))) :
    o ∈ Set.range (oorbitsToOrbits C4C2 p d 2 c4c2Z1 c4c2_z1_mem) ∪
        Set.range (oorbitsToOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem) ↔
      orbitMeetsRestrictedCocycles p d 2 o := by
  let g₀ : AutStar C4C2 (Fin d → ZMod p) := ⟨c4c2SwapMulAut, 0, 0⟩
  have hg₀_z3 : g₀.alpha c4c2Z3 = c4c2Z2 :=
    (by decide : c4c2SwapMulAut c4c2Z3 = c4c2Z2)
  induction o using Quotient.ind with | _ θ =>
  rw [orbitMeetsRestrictedCocycles_mk]
  constructor
  · rintro (⟨o1, ho1⟩ | ⟨o2, ho2⟩)
    · induction o1 using OOrbits.ind with | _ μ =>
      rw [oorbitsToOrbits_mk, Quotient.eq] at ho1
      change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle C4C2 (Fin d → ZMod p))).r μ.1 θ at ho1
      rw [MulAction.orbitRel_apply] at ho1
      rcases ho1 with ⟨g, hg⟩
      have hg_act : AutStar.actCocycle g.unop θ = μ.1 := hg
      have hg_inv : AutStar.actCocycle g.unop⁻¹ μ.1 = θ := by
        rw [← hg_act, ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
      refine ⟨g.unop⁻¹.alpha c4c2Z1,
        (Loop.map_mem_centerTorsionSet_iff g.unop⁻¹.alpha 2 c4c2Z1).mpr c4c2_z1_mem,
        fun h ↦ c4c2_z1_ne (g.unop⁻¹.alpha.injective (h.trans (map_one g.unop⁻¹.alpha).symm)), ?_⟩
      rw [← hg_inv]
      exact (actCocycle_mem_restrictedCocycles_iff c4c2_z1_mem g.unop⁻¹ μ.1).mpr μ.2
    · induction o2 using OOrbits.ind with | _ μ =>
      rw [oorbitsToOrbits_mk, Quotient.eq] at ho2
      change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle C4C2 (Fin d → ZMod p))).r μ.1 θ at ho2
      rw [MulAction.orbitRel_apply] at ho2
      rcases ho2 with ⟨g, hg⟩
      have hg_act : AutStar.actCocycle g.unop θ = μ.1 := hg
      have hg_inv : AutStar.actCocycle g.unop⁻¹ μ.1 = θ := by
        rw [← hg_act, ← AutStar.actCocycle_mul, mul_inv_cancel, AutStar.actCocycle_one]
      refine ⟨g.unop⁻¹.alpha c4c2Z2,
        (Loop.map_mem_centerTorsionSet_iff g.unop⁻¹.alpha 2 c4c2Z2).mpr c4c2_z2_mem,
        fun h ↦ c4c2_z2_ne (g.unop⁻¹.alpha.injective (h.trans (map_one g.unop⁻¹.alpha).symm)), ?_⟩
      rw [← hg_inv]
      exact (actCocycle_mem_restrictedCocycles_iff c4c2_z2_mem g.unop⁻¹ μ.1).mpr μ.2
  · rintro ⟨z, hz, hz1, hθ⟩
    rcases c4c2_mem_centerTorsion_cases hz hz1 with rfl | rfl | rfl
    · exact Or.inl ⟨OOrbits.mk ⟨θ, hθ⟩, rfl⟩
    · exact Or.inr ⟨OOrbits.mk ⟨θ, hθ⟩, rfl⟩
    · right
      have hact : AutStar.actCocycle g₀ θ ∈ restrictedCocycles C4C2 p d 2 c4c2Z2 := by
        rw [← hg₀_z3]
        exact (actCocycle_mem_restrictedCocycles_iff c4c2_z3_mem g₀ θ).mpr hθ
      refine ⟨OOrbits.mk ⟨AutStar.actCocycle g₀ θ, hact⟩, ?_⟩
      rw [oorbitsToOrbits_mk]
      apply Quotient.sound
      change (MulAction.orbitRel (AutStar C4C2 (Fin d → ZMod p))ᵐᵒᵖ
        (NormCocycle C4C2 (Fin d → ZMod p))).r (AutStar.actCocycle g₀ θ) θ
      rw [MulAction.orbitRel_apply]
      exact ⟨MulOpposite.op g₀, rfl⟩

private theorem c4c2_card_eq_eight : Nat.card C4C2 = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private theorem c4c2_mem_zpowers_sq_eq_one {z x : C4C2} (hz2 : z ^ 2 = 1)
    (hx : x ∈ (Subgroup.zpowers z : Set C4C2)) : x = 1 ∨ x = z := by
  rcases hx with ⟨k, rfl⟩
  have h2 : z ^ (2 : ℤ) = 1 := by exact_mod_cast hz2
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; change z ^ (m + m) = 1; rw [← two_mul, zpow_mul, h2, one_zpow]
  · right; change z ^ (2 * m + 1) = z; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

private theorem c4c2_mem_centerTorsion_of_quotient_card_four {z : C4C2}
    (hcard : Nat.card (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z))) = 4) :
    z = c4c2Z1 ∨ z = c4c2Z2 ∨ z = c4c2Z3 := by
  have hprod :=
    (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z)).natCard_eq_quotient_mul
  rw [c4c2_card_eq_eight, hcard] at hprod
  have hzp : Nat.card (Subgroup.zpowers z) = 2 := by
    change Nat.card (↥(Subgroup.zpowers z : Set C4C2)) = 2
    omega
  rw [Nat.card_zpowers] at hzp
  have hz2 : Loop.powLeft C4C2 z 2 = 1 := by
    have h := pow_orderOf_eq_one z
    rw [hzp, pow_two] at h
    rw [Loop.powLeft_succ, Loop.powLeft_one]
    exact h
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hzp
  have hzmem : z ∈ Loop.centerTorsionSet C4C2 2 :=
    ⟨by rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]
        exact Subgroup.mem_top _,
     hz2⟩
  exact c4c2_mem_centerTorsion_cases hzmem hz1

private theorem c4c2_eq_z1_of_quotient_c2c2 {z : C4C2}
    (hz : Nonempty (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z)) ≃*
      Multiplicative (ZMod 2 × ZMod 2))) :
    z = c4c2Z1 := by
  rcases hz with ⟨e⟩
  have hcard : Nat.card (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z))) = 4 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_zmod]
  have hu2 : (Multiplicative.ofAdd (1, 0) : C4C2) * Multiplicative.ofAdd (1, 0) = c4c2Z1 := by
    decide
  have hc2c2_sq : ∀ v : Multiplicative (ZMod 2 × ZMod 2), v * v = 1 := by decide
  rcases c4c2_mem_centerTorsion_of_quotient_card_four hcard with rfl | rfl | rfl
  · rfl
  · exfalso
    let u : C4C2 := Multiplicative.ofAdd (1, 0)
    let hN := Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z2)
    have hq2 : Loop.Quotient.mk' hN u * Loop.Quotient.mk' hN u = 1 := e.injective <| by
      rw [map_mul, map_one e]; exact hc2c2_sq _
    rw [← map_mul (Loop.Quotient.mk' hN), Loop.Quotient.mk'_eq_one_iff] at hq2
    rcases c4c2_mem_zpowers_sq_eq_one (by decide : c4c2Z2 ^ 2 = 1) (hu2 ▸ hq2) with h | h <;>
      exact absurd h (by decide)
  · exfalso
    let u : C4C2 := Multiplicative.ofAdd (1, 0)
    let hN := Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z3)
    have hq2 : Loop.Quotient.mk' hN u * Loop.Quotient.mk' hN u = 1 := e.injective <| by
      rw [map_mul, map_one e]; exact hc2c2_sq _
    rw [← map_mul (Loop.Quotient.mk' hN), Loop.Quotient.mk'_eq_one_iff] at hq2
    rcases c4c2_mem_zpowers_sq_eq_one (by decide : c4c2Z3 ^ 2 = 1) (hu2 ▸ hq2) with h | h <;>
      exact absurd h (by decide)

private theorem c4c2_eq_z2_or_z3_of_quotient_c4 {z : C4C2}
    (hz : Nonempty (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z)) ≃*
      Multiplicative (ZMod 4))) :
    z = c4c2Z2 ∨ z = c4c2Z3 := by
  rcases hz with ⟨e⟩
  have hcard : Nat.card (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z))) = 4 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsq_all : ∀ x : C4C2, x * x = 1 ∨ x * x = c4c2Z1 := by decide
  have hc4_ne : (Multiplicative.ofAdd (1 : ZMod 4)) * Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 := by
    decide
  rcases c4c2_mem_centerTorsion_of_quotient_card_four hcard with rfl | rfl | rfl
  · exfalso
    let hN := Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers c4c2Z1)
    obtain ⟨x, hx⟩ := Loop.Quotient.mk'_surjective hN (e.symm (Multiplicative.ofAdd (1 : ZMod 4)))
    have hmem : x * x ∈ (Subgroup.zpowers c4c2Z1 : Set C4C2) := by
      rcases hsq_all x with h | h
      · rw [h]; exact Subgroup.one_mem _
      · rw [h]; exact Subgroup.mem_zpowers c4c2Z1
    have hq2 : Loop.Quotient.mk' hN x * Loop.Quotient.mk' hN x = 1 := by
      rw [← map_mul (Loop.Quotient.mk' hN), Loop.Quotient.mk'_eq_one_iff]; exact hmem
    rw [hx] at hq2
    have he1 := congrArg e hq2
    rw [map_mul e, e.apply_symm_apply, map_one e] at he1
    exact absurd he1 hc4_ne
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Any `z ∈ C_4 × C_2` with `F / ⟨z⟩ ≃* C_2 × C_2` lies in `Z_2(C_4 × C_2)`. -/
theorem c4c2_mem_centerTorsion_of_quotient_c2c2 {z : C4C2}
    (hz : Nonempty (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z)) ≃*
      Multiplicative (ZMod 2 × ZMod 2))) :
    z ∈ Loop.centerTorsionSet C4C2 2 := by
  rw [c4c2_eq_z1_of_quotient_c2c2 hz]; exact c4c2_z1_mem

/-- Any `z ∈ C_4 × C_2` with `F / ⟨z⟩ ≃* C_4` lies in `Z_2(C_4 × C_2)`. -/
theorem c4c2_mem_centerTorsion_of_quotient_c4 {z : C4C2}
    (hz : Nonempty (Loop.Quotient (Subgroup.zpowers z : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z)) ≃*
      Multiplicative (ZMod 4))) :
    z ∈ Loop.centerTorsionSet C4C2 2 := by
  rcases c4c2_eq_z2_or_z3_of_quotient_c4 hz with rfl | rfl
  · exact c4c2_z2_mem
  · exact c4c2_z3_mem

private theorem c4c2_autStarStab_z3_iff {p d : ℕ} (g : AutStar C4C2 (Fin d → ZMod p)) :
    g ∈ AutStarStab C4C2 p d c4c2Z3 c4c2_z3_mem.1 ↔ g.alpha c4c2Z3 = c4c2Z3 := by
  let _ := Loop.centerGroup C4C2
  rw [mem_autStarStab_iff]
  constructor
  · intro heq
    have hmem : (⟨g.alpha c4c2Z3, (Loop.map_mem_center_iff g.alpha c4c2Z3).mpr
        c4c2_z3_mem.1⟩ : Loop.center C4C2) ∈
        Subgroup.zpowers (⟨c4c2Z3, c4c2_z3_mem.1⟩ : Loop.center C4C2) :=
      heq ▸ Subgroup.mem_zpowers _
    rcases hmem with ⟨k, hk⟩
    have hval : g.alpha c4c2Z3 = c4c2Z3 ∨ g.alpha c4c2Z3 = 1 := by
      have hk_eq : (⟨c4c2Z3, c4c2_z3_mem.1⟩ : Loop.center C4C2) ^ k =
          ⟨g.alpha c4c2Z3, (Loop.map_mem_center_iff g.alpha c4c2Z3).mpr c4c2_z3_mem.1⟩ := hk
      have h2 : (⟨c4c2Z3, c4c2_z3_mem.1⟩ : Loop.center C4C2) ^ (2 : ℤ) = 1 := by
        apply Subtype.ext; decide
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · right
        rw [← two_mul, zpow_mul, h2, one_zpow] at hk_eq
        exact (congrArg Subtype.val hk_eq).symm
      · left
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk_eq
        exact (congrArg Subtype.val hk_eq).symm
    rcases hval with h | h
    · exact h
    · exact absurd (g.alpha.injective (h.trans (map_one g.alpha).symm)) c4c2_z3_ne
  · intro heq
    have hsub : (⟨g.alpha c4c2Z3, (Loop.map_mem_center_iff g.alpha c4c2Z3).mpr c4c2_z3_mem.1⟩ :
        Loop.center C4C2) = ⟨c4c2Z3, c4c2_z3_mem.1⟩ := Subtype.ext heq
    rw [hsub]

private theorem c4c2_card_oorbits_eq_of_eq {p d : ℕ} {z w : C4C2} (hzw : z = w)
    (hz : z ∈ Loop.centerTorsionSet C4C2 2) (hw : w ∈ Loop.centerTorsionSet C4C2 2) :
    Nat.card (OOrbits C4C2 p d 2 z hz) = Nat.card (OOrbits C4C2 p d 2 w hw) := by
  subst hzw; rfl

private theorem c4c2_card_oorbits_z3_eq (p d : ℕ) :
    Nat.card (OOrbits C4C2 p d 2 c4c2Z3 c4c2_z3_mem) =
      Nat.card (OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem) := by
  let g₀ : AutStar C4C2 (Fin d → ZMod p) := ⟨c4c2SwapMulAut, 0, 0⟩
  have hg₀_z2 : g₀.alpha c4c2Z2 = c4c2Z3 :=
    (by decide : c4c2SwapMulAut c4c2Z2 = c4c2Z3)
  have hg₀_z3 : g₀.alpha c4c2Z3 = c4c2Z2 :=
    (by decide : c4c2SwapMulAut c4c2Z3 = c4c2Z2)
  have hg₀_inv_z2 : g₀⁻¹.alpha c4c2Z2 = c4c2Z3 := by
    rw [AutStar.inv_alpha_apply]; exact g₀.alpha.symm_apply_eq.mpr hg₀_z3.symm
  have hg₀_inv_z3 : g₀⁻¹.alpha c4c2Z3 = c4c2Z2 := by
    rw [AutStar.inv_alpha_apply]; exact g₀.alpha.symm_apply_eq.mpr hg₀_z2.symm
  have hconj23 : ∀ k : AutStar C4C2 (Fin d → ZMod p),
      k ∈ AutStarStab C4C2 p d c4c2Z2 c4c2_z2_mem.1 →
      g₀⁻¹ * k * g₀ ∈ AutStarStab C4C2 p d c4c2Z3 c4c2_z3_mem.1 := by
    intro k hk
    rw [c4c2_autStarStab_z2_iff] at hk
    rw [c4c2_autStarStab_z3_iff, AutStar.mul_alpha_apply, AutStar.mul_alpha_apply, hg₀_inv_z3,
      hk, hg₀_z2]
  have hconj32 : ∀ k : AutStar C4C2 (Fin d → ZMod p),
      k ∈ AutStarStab C4C2 p d c4c2Z3 c4c2_z3_mem.1 →
      g₀⁻¹ * k * g₀ ∈ AutStarStab C4C2 p d c4c2Z2 c4c2_z2_mem.1 := by
    intro k hk
    rw [c4c2_autStarStab_z3_iff] at hk
    rw [c4c2_autStarStab_z2_iff, AutStar.mul_alpha_apply, AutStar.mul_alpha_apply, hg₀_inv_z2,
      hk, hg₀_z3]
  let _ := mulActionOppositeRestrictedCocycles C4C2 p d 2 c4c2Z3 c4c2_z3_mem
  let _ := mulActionOppositeRestrictedCocycles C4C2 p d 2 c4c2Z2 c4c2_z2_mem
  let toFun : OOrbits C4C2 p d 2 c4c2Z3 c4c2_z3_mem →
      OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem :=
    Quotient.lift (fun θ ↦ OOrbits.mk (hz := c4c2_z2_mem)
      ⟨AutStar.actCocycle g₀ θ.1, by
        rw [← hg₀_z3]
        exact (actCocycle_mem_restrictedCocycles_iff c4c2_z3_mem g₀ θ.1).mpr θ.2⟩)
      fun θ₁ θ₂ hrel ↦ by
        have heq : OOrbits.mk (hz := c4c2_z3_mem) θ₁ = OOrbits.mk (hz := c4c2_z3_mem) θ₂ :=
          Quotient.sound hrel
        rw [OOrbits.eq_iff] at heq ⊢
        rcases heq with ⟨⟨k, hk⟩, hact⟩
        refine ⟨⟨g₀⁻¹ * k * g₀, hconj32 k hk⟩, ?_⟩
        change AutStar.actCocycle (g₀⁻¹ * k * g₀) (AutStar.actCocycle g₀ θ₂.1) =
          AutStar.actCocycle g₀ θ₁.1
        rw [← AutStar.actCocycle_mul,
          show g₀ * (g₀⁻¹ * k * g₀) = k * g₀ from by group,
          AutStar.actCocycle_mul, hact]
  let invFun : OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem →
      OOrbits C4C2 p d 2 c4c2Z3 c4c2_z3_mem :=
    Quotient.lift (fun θ ↦ OOrbits.mk (hz := c4c2_z3_mem)
      ⟨AutStar.actCocycle g₀ θ.1, by
        rw [← hg₀_z2]
        exact (actCocycle_mem_restrictedCocycles_iff c4c2_z2_mem g₀ θ.1).mpr θ.2⟩)
      fun θ₁ θ₂ hrel ↦ by
        have heq : OOrbits.mk (hz := c4c2_z2_mem) θ₁ = OOrbits.mk (hz := c4c2_z2_mem) θ₂ :=
          Quotient.sound hrel
        rw [OOrbits.eq_iff] at heq ⊢
        rcases heq with ⟨⟨k, hk⟩, hact⟩
        refine ⟨⟨g₀⁻¹ * k * g₀, hconj23 k hk⟩, ?_⟩
        change AutStar.actCocycle (g₀⁻¹ * k * g₀) (AutStar.actCocycle g₀ θ₂.1) =
          AutStar.actCocycle g₀ θ₁.1
        rw [← AutStar.actCocycle_mul,
          show g₀ * (g₀⁻¹ * k * g₀) = k * g₀ from by group,
          AutStar.actCocycle_mul, hact]
  have hg₀_sq : g₀ * g₀ = 1 := by
    have hswap : ∀ x : C4C2, c4c2SwapMulAut (c4c2SwapMulAut x) = x := by decide
    apply AutStar.ext
    · exact MulEquiv.ext hswap
    · ext v; rfl
    · ext x; simp [g₀]
  refine Nat.card_congr ⟨toFun, invFun, fun o ↦ ?_, fun o ↦ ?_⟩
  · induction o using OOrbits.ind with | _ θ =>
    change OOrbits.mk (hz := c4c2_z3_mem) _ = OOrbits.mk (hz := c4c2_z3_mem) θ
    congr 1; apply Subtype.ext
    change AutStar.actCocycle g₀ (AutStar.actCocycle g₀ θ.1) = θ.1
    rw [← AutStar.actCocycle_mul, hg₀_sq, AutStar.actCocycle_one]
  · induction o using OOrbits.ind with | _ θ =>
    change OOrbits.mk (hz := c4c2_z2_mem) _ = OOrbits.mk (hz := c4c2_z2_mem) θ
    congr 1; apply Subtype.ext
    change AutStar.actCocycle g₀ (AutStar.actCocycle g₀ θ.1) = θ.1
    rw [← AutStar.actCocycle_mul, hg₀_sq, AutStar.actCocycle_one]

private theorem lem_C4C2_nonexact_aux (d : ℕ) :
    Nat.card (QNonexact C4C2 2 d) + 1 =
      Nat.card (OOrbits C4C2 2 d 2 c4c2Z1 c4c2_z1_mem) +
        Nat.card (OOrbits C4C2 2 d 2 c4c2Z2 c4c2_z2_mem) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let j₁ := oorbitsToOrbits C4C2 2 d 2 c4c2Z1 c4c2_z1_mem
  let j₂ := oorbitsToOrbits C4C2 2 d 2 c4c2Z2 c4c2_z2_mem
  let toUnion : QNonexact C4C2 2 d → ↥(Set.range j₁ ∪ Set.range j₂) := fun ⟨q, hq⟩ ↦
    ⟨qClassPrimePowEquivOrbits C4C2 2 d q, by
      rw [c4c2_mem_union_iff]
      induction ho_ind : qClassPrimePowEquivOrbits C4C2 2 d q using Quotient.ind with | _ θ =>
      rw [orbitMeetsRestrictedCocycles_mk]
      have hq' : (qClassPrimePowEquivOrbits C4C2 2 d).symm (Quotient.mk'' θ) ∈
          QNonexact C4C2 2 d := by
        simpa [← ho_ind, Equiv.symm_apply_apply] using hq
      exact (mem_qNonexact_symm_mk_iff θ).mp hq'⟩
  have heq_card : Nat.card (QNonexact C4C2 2 d) = Nat.card ↥(Set.range j₁ ∪ Set.range j₂) := by
    refine Nat.card_congr (Equiv.ofBijective toUnion ⟨?_, ?_⟩)
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
      exact Subtype.ext ((qClassPrimePowEquivOrbits C4C2 2 d).injective (congrArg Subtype.val heq))
    · rintro ⟨o, ho⟩
      have hmem : (qClassPrimePowEquivOrbits C4C2 2 d).symm o ∈ QNonexact C4C2 2 d := by
        rw [c4c2_mem_union_iff] at ho
        induction o using Quotient.ind with | _ θ =>
        rw [orbitMeetsRestrictedCocycles_mk] at ho
        exact (mem_qNonexact_symm_mk_iff θ).mpr ho
      exact ⟨⟨(qClassPrimePowEquivOrbits C4C2 2 d).symm o, hmem⟩,
        Subtype.ext ((qClassPrimePowEquivOrbits C4C2 2 d).apply_symm_apply o)⟩
  rw [heq_card]
  exact c4c2_card_oorbits_union

/-- Lemma `lem:C4C2` equation `(15)`: for `F = C_4 × C_2`, every `z₁, z₂ ∈ F` satisfying
`F / ⟨z₁⟩ ≃* C_2 × C_2` and `F / ⟨z₂⟩ ≃* C_4`, and every `d : ℕ`,
`|\boldQnonexact(F, 2^d)| + 1 = |\boldO(F, 2^d, z₁)| + |\boldO(F, 2^d, z₂)|`. -/
theorem lem_C4C2_nonexact (z₁ z₂ : C4C2)
    (hz₁ : Nonempty (Loop.Quotient (Subgroup.zpowers z₁ : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z₁)) ≃*
      Multiplicative (ZMod 2 × ZMod 2)))
    (hz₂ : Nonempty (Loop.Quotient (Subgroup.zpowers z₂ : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z₂)) ≃*
      Multiplicative (ZMod 4))) (d : ℕ) :
    Nat.card (QNonexact C4C2 2 d) + 1 =
      Nat.card (OOrbits C4C2 2 d 2 z₁ (c4c2_mem_centerTorsion_of_quotient_c2c2 hz₁)) +
        Nat.card (OOrbits C4C2 2 d 2 z₂ (c4c2_mem_centerTorsion_of_quotient_c4 hz₂)) := by
  rw [c4c2_card_oorbits_eq_of_eq (c4c2_eq_z1_of_quotient_c2c2 hz₁) _ c4c2_z1_mem]
  rcases c4c2_eq_z2_or_z3_of_quotient_c4 hz₂ with h2 | h3
  · rw [c4c2_card_oorbits_eq_of_eq h2 _ c4c2_z2_mem]
    exact lem_C4C2_nonexact_aux d
  · rw [c4c2_card_oorbits_eq_of_eq h3 _ c4c2_z3_mem, c4c2_card_oorbits_z3_eq]
    exact lem_C4C2_nonexact_aux d

private theorem lem_C4C2_stretched_aux {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℕ) :
    Nat.card (QExactStretched C4C2 p d 2) + 1 =
      Nat.card (OOrbits C4C2 p d 2 c4c2Z1 c4c2_z1_mem) +
        Nat.card (OOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htriv_p : Loop.centerTorsionSet C4C2 p = {1} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨(Loop.isSubloop_centerTorsionSet C4C2 p).one_mem,
      fun z hz ↦ ?_⟩
    have hz8 : z ^ 8 = 1 := by
      have hcard8 : Nat.card C4C2 = 8 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
      exact hcard8 ▸ pow_card_eq_one'
    have h8 : Loop.powLeft C4C2 z 8 = 1 := by rwa [powLeft_eq_pow_of_group]
    have hcop : Nat.Coprime p 8 :=
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2).pow_right 3
    let _ := Loop.centerGroup C4C2
    have h1 : (⟨z, hz.1⟩ : Loop.center C4C2) ^ p = 1 := Subtype.ext <| by
      rw [Loop.coe_pow_centerGroup C4C2]; exact hz.2
    have h2 : (⟨z, hz.1⟩ : Loop.center C4C2) ^ 8 = 1 := Subtype.ext <| by
      rw [Loop.coe_pow_centerGroup C4C2]; exact h8
    have hdvd : orderOf (⟨z, hz.1⟩ : Loop.center C4C2) ∣ 1 :=
      hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    exact congrArg Subtype.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))
  let j₁ := oorbitsToOrbits C4C2 p d 2 c4c2Z1 c4c2_z1_mem
  let j₂ := oorbitsToOrbits C4C2 p d 2 c4c2Z2 c4c2_z2_mem
  let eSt := qExactStretchedEquivOrbits C4C2 p d 2 hp2
  have heq_card : Nat.card (QExactStretched C4C2 p d 2) =
      Nat.card ↥(Set.range j₁ ∪ Set.range j₂) := by
    refine (Nat.card_congr eSt).trans ?_
    refine Nat.card_congr (Equiv.ofBijective (fun x ↦
      (⟨x.1, (c4c2_mem_union_iff x.1).mpr x.2.2⟩ : ↥(Set.range j₁ ∪ Set.range j₂))) ⟨?_, ?_⟩)
    · rintro ⟨o₁, _⟩ ⟨o₂, _⟩ heq
      have ho : o₁ = o₂ := congrArg Subtype.val heq
      exact Subtype.ext ho
    · rintro ⟨o, ho⟩
      have hnot : (qClassPrimePowEquivOrbits C4C2 p d).symm o ∉ QNonexact C4C2 p d := by
        induction o using Quotient.ind with | _ θ =>
        rw [mem_qNonexact_symm_mk_iff]
        rintro ⟨w, hw, hw1, _⟩
        rw [htriv_p, Set.mem_singleton_iff] at hw
        exact hw1 hw
      exact ⟨⟨o, hnot, (c4c2_mem_union_iff o).mp ho⟩, rfl⟩
  rw [heq_card]
  exact c4c2_card_oorbits_union

/-- Lemma `lem:C4C2` repaired equation `(16)`: for `F = C_4 × C_2`, every `z₁, z₂ ∈ F`
satisfying `F / ⟨z₁⟩ ≃* C_2 × C_2` and `F / ⟨z₂⟩ ≃* C_4`, every prime `p ≠ 2`, and every
`d : ℕ`,
`|\boldQexact(F, p^d; 2-stretched)| + 1 = |\boldO(F, p^d, z₁)| + |\boldO(F, p^d, z₂)|`. -/
theorem lem_C4C2_stretched (z₁ z₂ : C4C2)
    (hz₁ : Nonempty (Loop.Quotient (Subgroup.zpowers z₁ : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z₁)) ≃*
      Multiplicative (ZMod 2 × ZMod 2)))
    (hz₂ : Nonempty (Loop.Quotient (Subgroup.zpowers z₂ : Set C4C2)
      (Loop.isNormalSubloop_of_normalSubgroup (Subgroup.zpowers z₂)) ≃*
      Multiplicative (ZMod 4)))
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℕ) :
    Nat.card (QExactStretched C4C2 p d 2) + 1 =
      Nat.card (OOrbits C4C2 p d 2 z₁ (c4c2_mem_centerTorsion_of_quotient_c2c2 hz₁)) +
        Nat.card (OOrbits C4C2 p d 2 z₂ (c4c2_mem_centerTorsion_of_quotient_c4 hz₂)) := by
  rw [c4c2_card_oorbits_eq_of_eq (c4c2_eq_z1_of_quotient_c2c2 hz₁) _ c4c2_z1_mem]
  rcases c4c2_eq_z2_or_z3_of_quotient_c4 hz₂ with h2 | h3
  · rw [c4c2_card_oorbits_eq_of_eq h2 _ c4c2_z2_mem]
    exact lem_C4C2_stretched_aux hp2 d
  · rw [c4c2_card_oorbits_eq_of_eq h3 _ c4c2_z3_mem, c4c2_card_oorbits_z3_eq]
    exact lem_C4C2_stretched_aux hp2 d

end RemarkAndC4C2

end Papers.arxiv_2602_17788
