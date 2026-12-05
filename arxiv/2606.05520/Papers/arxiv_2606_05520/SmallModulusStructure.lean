module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.CyclicBridge
public import Papers.arxiv_2606_05520.SmallModulusCohomology

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Small-Modulus Extension Structure: Additive Group, Odd-Prime Socle, and Center

This module formalizes Subsubsection 2.1.1 (the underlying additive group structure of
$E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}$) and the odd-prime portion of
Subsubsection 2.1.2 (socle, repaired center, explicit parameterizations, and cardinalities) of
`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex` (`arXiv:2606.05520v1`), under standard
Lean axioms.

## Main declarations

- Underlying additive group (Subsubsection 2.1.1): `addOrderOf_w1_subsec21`,
  `nsmul_eq_zero_subsec21`, `addMonoidExponent_extCycleSet_subsec21`,
  `extCycleSet_addEquiv_subsec21`.
- Odd-prime socle (Subsubsection 2.1.2): `pow_eq_one_iff_subsec21_odd`,
  `choose_mul_pow_eq_zero_subsec21_odd`, `mem_socle_subsec21_odd`,
  `mem_socle_subsec21_odd_of_f₀_eq_zero`, `natCard_socle_subsec21_odd_of_f₀_eq_zero`,
  `mem_socle_subsec21_odd_of_f₀_ne_zero`, `natCard_socle_subsec21_odd_of_f₀_ne_zero`.
- Odd-prime repaired center (Subsubsection 2.1.2): `mem_center_subsec21_odd`,
  `mem_center_subsec21_odd_iff_max`, `mem_center_subsec21_odd_of_u_add_one_le_beta`,
  `counterexample_center_subsec21_odd_unrepaired`, `delta_subsec21_eq_min_of_ne`,
  `le_delta_subsec21_of_eq`, `mem_center_subsec21_odd_iff_delta`,
  `mem_center_subsec21_odd_of_f₀_eq_zero`, `natCard_center_subsec21_odd_of_f₀_eq_zero`,
  `mem_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min`,
  `natCard_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min`,
  `mem_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`,
  `natCard_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`,
  `mem_center_subsec21_odd_of_f₀_ne_zero`.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Subsubsection 2.1.1, Remark (lines 704–716): `addOrderOf_w1_subsec21`,
    `nsmul_eq_zero_subsec21`, `addMonoidExponent_extCycleSet_subsec21`,
    `extCycleSet_addEquiv_subsec21`.
  - Subsubsection 2.1.2, Proposition `\label{socalo caso 2 del primer teorema}` (lines 724–788):
    `pow_eq_one_iff_subsec21_odd`, `choose_mul_pow_eq_zero_subsec21_odd`,
    `mem_socle_subsec21_odd`.
  - Subsubsection 2.1.2, Remark (lines 790–799): `mem_socle_subsec21_odd_of_f₀_eq_zero`,
    `natCard_socle_subsec21_odd_of_f₀_eq_zero`, `mem_socle_subsec21_odd_of_f₀_ne_zero`,
    `natCard_socle_subsec21_odd_of_f₀_ne_zero`.
  - Subsubsection 2.1.2, Proposition `\label{centro caso 2 del primer teorema}` (lines 801–829,
    repaired) and Remark (lines 831–869): `mem_center_subsec21_odd`,
    `mem_center_subsec21_odd_iff_max`, `mem_center_subsec21_odd_of_u_add_one_le_beta`,
    `counterexample_center_subsec21_odd_unrepaired`, `delta_subsec21_eq_min_of_ne`,
    `le_delta_subsec21_of_eq`, `mem_center_subsec21_odd_iff_delta`,
    `mem_center_subsec21_odd_of_f₀_eq_zero`, `natCard_center_subsec21_odd_of_f₀_eq_zero`,
    `mem_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min`,
    `natCard_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min`,
    `mem_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`,
    `natCard_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`,
    `mem_center_subsec21_odd_of_f₀_ne_zero`.

## Source notes

In Proposition `\label{centro caso 2 del primer teorema}` (line 803) and the following Remark
(lines 833–839), the condition $b h = 0$ (equivalently $p^{r - \beta} \mid h$) was omitted because
line 810 wrote $b a^l y h$ instead of $b a^l z h$ when evaluating $(z + w_l) \cdot (y + w_h)$.
The omission is redundant when $u + 1 \le \beta$ (`mem_center_subsec21_odd_of_u_add_one_le_beta`)
and fails on Theorem `\label{prop 4.10}` parameters (`paramSet21`) when $\beta < u + 1$ and
$\mathfrak{f}_0 = 0$ (`counterexample_center_subsec21_odd_unrepaired`, refuting both L803 and the
$\mathfrak{f}_0 = 0$ cardinality formula at L839). By contrast, when $\mathfrak{f}_0 \ne 0$ and
$(\gamma, \mathfrak{f}_0) \in \mathrm{paramSet21}$, the bound $\mathfrak{f}_0 < p^q$ forces
$r - \beta < r - u_2$ whenever $\beta < u + 1$, so the Remark's $\xi' = \max(r - u - 1, r - u_2)$
formula at lines 843–847 holds verbatim on `paramSet21`
(`mem_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`,
`natCard_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`).
-/

public section

namespace Papers.arxiv_2606_05520

open LeftBrace (LinearCycleSet TrivialLinearCycleSet LinearCycleSetHom LinearCycleSetEquiv)

/-! ### Private arithmetic and counting helpers -/

private lemma ne_two_of_odd' {p : ℕ} (hodd : Odd p) : p ≠ 2 := by
  rintro rfl; obtain ⟨k, hk⟩ := hodd; omega

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le; have hne := ne_two_of_odd' hodd; omega

private lemma add_two_le_three_pow {t : ℕ} (ht : 1 ≤ t) : t + 2 ≤ 3 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · decide
    · have h := ih ht'; rw [pow_succ']; omega

private lemma pow_dvd_val_iff_pow_dvd_cast {p η r k : ℕ} (hp : p.Prime) (hkr : k ≤ r)
    (h : ZMod (p ^ η)) :
    p ^ k ∣ h.val ↔ k ≤ ZMod.pVal p r (h.val : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [← ZMod.pow_dvd_val_iff_le_pVal hp hkr, ZMod.val_natCast]
  have hdvd : p ^ k ∣ p ^ r := pow_dvd_pow p hkr
  constructor
  · intro h1; exact (Nat.dvd_mod_iff hdvd).mpr h1
  · intro h1; exact (Nat.dvd_mod_iff hdvd).mp h1

private lemma cast_zmod_eq_castHom {p η r : ℕ} (hp : p.Prime) (hrη : r ≤ η) (x : ZMod (p ^ η)) :
    (x.val : ZMod (p ^ r)) = ZMod.castHom (pow_dvd_pow p hrη) (ZMod (p ^ r)) x := by
  have : NeZero (p ^ η) := ⟨pow_ne_zero η hp.ne_zero⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]

private lemma cast_zmod_mul_pow {p η r k : ℕ} (hp : p.Prime) (hrη : r ≤ η) (ht : ZMod (p ^ η)) :
    ((((p : ZMod (p ^ η)) ^ k * ht).val : ℕ) : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ k * (ht.val : ZMod (p ^ r)) := by
  rw [cast_zmod_eq_castHom hp hrη, map_mul, map_pow, map_natCast, ← cast_zmod_eq_castHom hp hrη]

private lemma pow_dvd_val_iff_exists_pow_mul {p η k : ℕ} (hp : p.Prime) (hkη : k ≤ η)
    (h : ZMod (p ^ η)) :
    p ^ k ∣ h.val ↔ ∃ ht : ZMod (p ^ η), h = (p : ZMod (p ^ η)) ^ k * ht := by
  rw [ZMod.pow_dvd_val_iff_le_pVal hp hkη, ← ZMod.pow_dvd_iff_le_pVal hp hkη]
  simp only [dvd_iff_exists_eq_mul_right, Nat.cast_pow]

private lemma natCard_extSubgroup_of_split {p η r : ℕ} [Fact p.Prime] {a b γ f₀ : ZMod (p ^ r)}
    {hadm : IsAdmissiblePrimePowerPair p η r a b}
    {hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker}
    (S : Set (ExtCycleSet p η r a b γ f₀ hadm hker))
    (ky kh : ℕ) (hky : ky ≤ r) (hkh : kh ≤ η)
    (hmem : ∀ y h, extElem hadm hker y h ∈ S ↔ p ^ ky ∣ y.val ∧ p ^ kh ∣ h.val) :
    Nat.card S = p ^ (r - ky + (η - kh)) := by
  have hp : p.Prime := Fact.out
  let Ay := AddSubgroup.zmultiples ((p ^ ky : ℕ) : ZMod (p ^ r))
  let Ah := AddSubgroup.zmultiples ((p ^ kh : ℕ) : ZMod (p ^ η))
  let φ : ↥Ay × ↥Ah → S := fun z ↦
    ⟨extElem hadm hker z.1.1 z.2.1, (hmem z.1.1 z.2.1).mpr
      ⟨(ZMod.pow_dvd_val_iff_le_pVal hp hky z.1.1).mpr
          ((ZMod.mem_zmultiples_pow_iff_le_pVal hp hky z.1.1).mp z.1.2),
       (ZMod.pow_dvd_val_iff_le_pVal hp hkh z.2.1).mpr
          ((ZMod.mem_zmultiples_pow_iff_le_pVal hp hkh z.2.1).mp z.2.2)⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y₁, hy₁⟩, ⟨h₁, hh₁⟩⟩ ⟨⟨y₂, hy₂⟩, ⟨h₂, hh₂⟩⟩ heq
      have h' := (extElem_eq_iff hadm hker).mp (congrArg Subtype.val heq)
      exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)
    · rintro ⟨x, hx⟩
      obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
      have hpair := (hmem y h).mp hx
      refine ⟨(⟨y, (ZMod.mem_zmultiples_pow_iff_le_pVal hp hky y).mpr
          ((ZMod.pow_dvd_val_iff_le_pVal hp hky y).mp hpair.1)⟩,
        ⟨h, (ZMod.mem_zmultiples_pow_iff_le_pVal hp hkh h).mpr
          ((ZMod.pow_dvd_val_iff_le_pVal hp hkh h).mp hpair.2)⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, ZMod.natCard_zmultiples_pow hp,
    ZMod.natCard_zmultiples_pow hp, min_eq_left hky, min_eq_left hkh, pow_add]

private lemma pVal_sub_eq_min_of_ne {p r : ℕ} (hp : p.Prime) {x y : ZMod (p ^ r)}
    (hne : ZMod.pVal p r x ≠ ZMod.pVal p r y) :
    ZMod.pVal p r (x - y) = min (ZMod.pVal p r x) (ZMod.pVal p r y) := by
  have hge := ZMod.pVal_sub_ge_min hp x y
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le] at hge ⊢
    refine le_antisymm ?_ hge
    by_contra hlt'
    have hgt' : ZMod.pVal p r x < ZMod.pVal p r (x - y) := not_le.mp hlt'
    have hadd := ZMod.pVal_add_ge_min hp (x - y) y
    rw [sub_add_cancel] at hadd
    omega
  · rw [min_eq_right hgt.le] at hge ⊢
    refine le_antisymm ?_ hge
    by_contra hlt'
    have hgt' : ZMod.pVal p r y < ZMod.pVal p r (x - y) := not_le.mp hlt'
    have hsub := ZMod.pVal_sub_ge_min hp x (x - y)
    rw [sub_sub_cancel] at hsub
    omega

private lemma pow_mul_unit_eq_zero_iff {p r e : ℕ} (hp : p.Prime) (he : e ≤ r)
    (u : (ZMod (p ^ r))ˣ) (x : ZMod (p ^ r)) :
    (p : ZMod (p ^ r)) ^ e * (u : ZMod (p ^ r)) * x = 0 ↔ p ^ (r - e) ∣ x.val := by
  have h1 : (p : ZMod (p ^ r)) ^ e * (u : ZMod (p ^ r)) * x = 0 ↔
      (u : ZMod (p ^ r)) * (((p ^ e : ℕ) : ZMod (p ^ r)) * x) = 0 := by
    rw [Nat.cast_pow]; exact iff_of_eq (congrArg (· = 0) (by ring))
  rw [h1, u.isUnit.mul_right_eq_zero]
  have hsub : r - (r - e) = e := by omega
  have h2 := ZMod.pow_mul_eq_zero_iff_le_pVal hp (Nat.sub_le r e) x
  rw [hsub] at h2
  rw [h2, ← ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r e)]

private lemma mul_eq_zero_iff_pow_dvd_val {p r : ℕ} [Fact p.Prime] (c x : ZMod (p ^ r)) :
    c * x = 0 ↔ p ^ (r - ZMod.pVal p r c) ∣ x.val := by
  have hp : p.Prime := Fact.out
  conv_lhs => rw [← mul_zmodUnitPart c]
  exact pow_mul_unit_eq_zero_iff hp (ZMod.pVal_le hp c) (zmodUnitPart p r c) x

private lemma mul_eq_zero_iff_pow_dvd_val_cast {p η r : ℕ} [Fact p.Prime]
    (c : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    c * (h.val : ZMod (p ^ r)) = 0 ↔ p ^ (r - ZMod.pVal p r c) ∣ h.val := by
  have hp : p.Prime := Fact.out
  rw [mul_eq_zero_iff_pow_dvd_val, ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _),
    ← pow_dvd_val_iff_pow_dvd_cast hp (Nat.sub_le r _)]

private lemma pow_mul_add_pow_sub_eq_iff {p r β : ℕ} [Fact p.Prime] (hβ : β ≤ r)
    (u : (ZMod (p ^ r))ˣ) (y y₀ : ZMod (p ^ r)) :
    (p : ZMod (p ^ r)) ^ β * (u : ZMod (p ^ r)) * y =
        (p : ZMod (p ^ r)) ^ β * (u : ZMod (p ^ r)) * y₀ ↔
      ∃ w : ZMod (p ^ r), y = y₀ + (p : ZMod (p ^ r)) ^ (r - β) * w := by
  have hp : p.Prime := Fact.out
  rw [← sub_eq_zero, ← mul_sub, pow_mul_unit_eq_zero_iff hp hβ u (y - y₀),
    ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r β),
    ← ZMod.pow_dvd_iff_le_pVal hp (Nat.sub_le r β)]
  simp only [dvd_iff_exists_eq_mul_right, Nat.cast_pow]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨w, eq_add_of_sub_eq' hw⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, by ring⟩

private def zmodAddEquivOfEq' {n m : ℕ} (h : n = m) : ZMod n ≃+ ZMod m :=
  h ▸ AddEquiv.refl (ZMod n)

/-! ### Part 1: Underlying additive group $U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ -/

section AdditiveGroupStructure

variable {p η r : ℕ} [Fact p.Prime]

private lemma padicValNat_lt_of_lt_pow {p z b : ℕ} (hp : p.Prime) (hz : z ≠ 0) (hlt : z < p ^ b) :
    padicValNat p z < b := by
  have hdvd : p ^ padicValNat p z ∣ z := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p z
  have hle : p ^ padicValNat p z ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle hlt)

private lemma pVal_gamma_subsec21 {a b γ : ZMod (p ^ r)} {z₁ : ℕ}
    (hz₁ : z₁ < p ^ min (betaParam p r b) (uParam21 p r a + 1))
    (hγ : γ = (p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
      (z₁ : ZMod (p ^ r))) :
    ZMod.pVal p r γ =
      r - min (betaParam p r b) (uParam21 p r a + 1) +
        if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁ := by
  have hp : p.Prime := Fact.out
  set βbar := min (betaParam p r b) (uParam21 p r a + 1)
  have hβbar_le : βbar ≤ r := le_trans (min_le_left _ _) (betaParam_le_r hp b)
  have hmin_comm : min (uParam21 p r a + 1) (betaParam p r b) = βbar := min_comm _ _
  rw [hmin_comm] at hγ
  by_cases hz : z₁ = 0
  · subst hz; simp only [Nat.cast_zero, mul_zero] at hγ; subst hγ
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ZMod.pVal_zero]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), hγ, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp,
      ZMod.pVal_natCast_of_ne_zero hp hz]
    have hlt_βbar : padicValNat p z₁ < βbar := padicValNat_lt_of_lt_pow hp hz hz₁
    omega

private lemma u1_le_betaBar {p r : ℕ} (hp : p.Prime) {a b : ZMod (p ^ r)} {z₁ : ℕ}
    (hz₁ : z₁ < p ^ min (betaParam p r b) (uParam21 p r a + 1)) :
    (if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁) ≤
      min (betaParam p r b) (uParam21 p r a + 1) := by
  by_cases hz : z₁ = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
    exact (padicValNat_lt_of_lt_pow hp hz hz₁).le

/-- Order of the distinguished generator
$w_1 \in U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ in the small-modulus regime:
$\mathrm{ord}(w_1) = p^{\eta + \overline{\beta} - u_1}$. -/
theorem addOrderOf_w1_subsec21 (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    {z₁ : ℕ} (hz₁ : z₁ < p ^ min (betaParam p r b) (uParam21 p r a + 1))
    (hγ : γ = (p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
      (z₁ : ZMod (p ^ r))) :
    addOrderOf (w1 hadm hker) =
      p ^ (η + min (betaParam p r b) (uParam21 p r a + 1) -
        if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁) := by
  have hp : p.Prime := Fact.out
  have hη : 1 ≤ η := le_trans hreg.one_le_r hreg.r_le_eta
  set βbar := min (betaParam p r b) (uParam21 p r a + 1)
  set u₁ := if z₁ = 0 then βbar else padicValNat p z₁
  have hβbar_le : βbar ≤ r := le_trans (min_le_left _ _) (betaParam_le_r hp b)
  have hu₁_le : u₁ ≤ βbar := u1_le_betaBar hp hz₁
  have hpv : ZMod.pVal p r γ = r - βbar + u₁ := pVal_gamma_subsec21 hz₁ hγ
  have hsub_pv : r - ZMod.pVal p r γ = βbar - u₁ := by omega
  have hnsmul_iff : ∀ n : ℕ, n • w1 hadm hker = 0 ↔ p ^ (η + βbar - u₁) ∣ n := fun n ↦ by
    rw [nsmul_w1 hadm hker hη n, ← extElem_zero_zero hadm hker, extElem_eq_iff,
      ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨hmγ, hdvdη⟩
      obtain ⟨m, rfl⟩ := hdvdη
      rw [Nat.mul_div_cancel_left m (pow_pos hp.pos η), mul_comm] at hmγ
      have hdvd_m : p ^ (βbar - u₁) ∣ m := by
        have hval := (mul_eq_zero_iff_pow_dvd_val γ (m : ZMod (p ^ r))).mp hmγ
        rw [hsub_pv] at hval
        have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
        rw [ZMod.val_natCast] at hval
        exact (Nat.dvd_mod_iff (pow_dvd_pow p (by omega : βbar - u₁ ≤ r))).mp hval
      rw [show η + βbar - u₁ = η + (βbar - u₁) by omega, pow_add]
      exact Nat.mul_dvd_mul_left (p ^ η) hdvd_m
    · intro hdvd
      rw [show η + βbar - u₁ = η + (βbar - u₁) by omega, pow_add] at hdvd
      obtain ⟨k, rfl⟩ := hdvd
      refine ⟨?_, ⟨p ^ (βbar - u₁) * k, by ring⟩⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos η), mul_comm,
        mul_eq_zero_iff_pow_dvd_val, hsub_pv]
      have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (pow_dvd_pow p (by omega : βbar - u₁ ≤ r))).mpr (dvd_mul_right _ _)
  refine Nat.dvd_antisymm ?_ ?_
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((hnsmul_iff _).mpr dvd_rfl)
  · exact (hnsmul_iff _).mp (addOrderOf_nsmul_eq_zero _)

/-- Every element of $U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ is annihilated by
$p^{\eta + \overline{\beta} - u_1}$. -/
theorem nsmul_eq_zero_subsec21 (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    {z₁ : ℕ} (hz₁ : z₁ < p ^ min (betaParam p r b) (uParam21 p r a + 1))
    (hγ : γ = (p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
      (z₁ : ZMod (p ^ r)))
    (e : ExtCycleSet p η r a b γ f₀ hadm hker) :
    p ^ (η + min (betaParam p r b) (uParam21 p r a + 1) -
        if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁) • e =
      0 := by
  have hp : p.Prime := Fact.out
  set βbar := min (betaParam p r b) (uParam21 p r a + 1)
  set u₁ := if z₁ = 0 then βbar else padicValNat p z₁
  have hu₁_le : u₁ ≤ βbar := u1_le_betaBar hp hz₁
  have hr_le : r ≤ η + βbar - u₁ := by have := hreg.r_le_eta; omega
  have hord := addOrderOf_w1_subsec21 hreg hadm hker hz₁ hγ
  have hw1_zero : p ^ (η + βbar - u₁) • w1 hadm hker = 0 := by
    rw [← hord, addOrderOf_nsmul_eq_zero]
  obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker e
  rw [extElem_eq_add_nsmul_w1, smul_add, nsmul_extElem_zero, smul_comm, hw1_zero, smul_zero,
    add_zero]
  have hzero : ((p ^ (η + βbar - u₁) : ℕ) : ZMod (p ^ r)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hr_le)
  rw [hzero, zero_mul, extElem_zero_zero]

/-- Exponent of $U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ in the small-modulus
regime: $\exp\bigl(U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})\bigr) =
p^{\eta + \overline{\beta} - u_1}$. -/
theorem addMonoidExponent_extCycleSet_subsec21 (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    {z₁ : ℕ} (hz₁ : z₁ < p ^ min (betaParam p r b) (uParam21 p r a + 1))
    (hγ : γ = (p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
      (z₁ : ZMod (p ^ r))) :
    AddMonoid.exponent (ExtCycleSet p η r a b γ f₀ hadm hker) =
      p ^ (η + min (betaParam p r b) (uParam21 p r a + 1) -
        if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁) :=
  AddCommGroup.exponent_eq_of_forall_nsmul_eq_zero_of_exists_addOrderOf_eq
    (nsmul_eq_zero_subsec21 hreg hadm hker hz₁ hγ)
    ⟨w1 hadm hker, addOrderOf_w1_subsec21 hreg hadm hker hz₁ hγ⟩

/-- Additive isomorphism
$U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}) \simeq^+
\mathbb{Z}/p^{\eta + \overline{\beta} - u_1}\mathbb{Z} \times
\mathbb{Z}/p^{r - \overline{\beta} + u_1}\mathbb{Z}$
in the small-modulus regime. -/
noncomputable def extCycleSet_addEquiv_subsec21 (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    {z₁ : ℕ} (hz₁ : z₁ < p ^ min (betaParam p r b) (uParam21 p r a + 1))
    (hγ : γ = (p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
      (z₁ : ZMod (p ^ r))) :
    ExtCycleSet p η r a b γ f₀ hadm hker ≃+
      ZMod (p ^ (η + min (betaParam p r b) (uParam21 p r a + 1) -
          if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁)) ×
      ZMod (p ^ (r - min (betaParam p r b) (uParam21 p r a + 1) +
          if z₁ = 0 then min (betaParam p r b) (uParam21 p r a + 1) else padicValNat p z₁)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set βbar := min (betaParam p r b) (uParam21 p r a + 1)
  set u₁ := if z₁ = 0 then βbar else padicValNat p z₁
  have hβbar_le : βbar ≤ r := le_trans (min_le_left _ _) (betaParam_le_r hp b)
  have hu₁_le : u₁ ≤ βbar := u1_le_betaBar hp hz₁
  have hgen : AddSubgroup.closure ({extElem hadm hker 1 0, w1 hadm hker} :
      Set (ExtCycleSet p η r a b γ f₀ hadm hker)) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker e
    have hy : extElem hadm hker y 0 = y.val • extElem hadm hker 1 0 := by
      rw [nsmul_extElem_zero, mul_one, ZMod.natCast_zmod_val]
    have he : extElem hadm hker y h = y.val • extElem hadm hker 1 0 + h.val • w1 hadm hker := by
      rw [extElem_eq_add_nsmul_w1, hy]
    rw [he]
    refine AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ ?_ _) (AddSubgroup.nsmul_mem _ ?_ _)
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
  have hrank : AddGroup.rank (ExtCycleSet p η r a b γ f₀ hadm hker) ≤ 2 :=
    AddCommGroup.rank_le_two_of_closure_pair hgen
  have hres := AddCommGroup.addEquiv_zmod_prime_pow_prod_of_addOrderOf_eq hp
    (natCard_extCycleSet hadm hker) hrank
    (nsmul_eq_zero_subsec21 hreg hadm hker hz₁ hγ)
    ⟨w1 hadm hker, addOrderOf_w1_subsec21 hreg hadm hker hz₁ hγ⟩
  have hsub : r + η - (η + βbar - u₁) = r - βbar + u₁ := by omega
  exact (Classical.choice hres.2.2).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (zmodAddEquivOfEq' (congrArg (p ^ ·) hsub)))

end AdditiveGroupStructure

/-! ### Part 2: Odd-prime socle (Subsubsection 2.1.2) -/

section OddSocle

variable {p η r : ℕ} [Fact p.Prime]

/-- For an odd prime $p$ in the small-modulus regime and admissible $(a, b)$,
$a^h = 1$ in $\mathbb{Z}/p^r\mathbb{Z}$ if and only if $p^{r - u - 1} \mid h$. -/
theorem pow_eq_one_iff_subsec21_odd (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) (h : ℕ) :
    a ^ h = 1 ↔ p ^ (r - uParam21 p r a - 1) ∣ h := by
  have hp : p.Prime := Fact.out
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  have hu_le : uParam21 p r a + 1 ≤ r := by
    have := uParam21_le_r_sub_one hp a; have := hreg.one_le_r; omega
  conv_lhs => rw [a_eq_one_add_pow_uParam21_mul_sUnit21 hreg ha]
  rw [ZMod.one_add_pow_mul_pow_eq_one_iff hp (ne_two_of_odd' hodd) (by omega) hu_le
    (sUnit21 p r a).isUnit, Nat.sub_sub]

/-- Odd-prime binomial vanishing in the small-modulus regime: if $p$ is an odd prime,
$u + 1 \le r$, $p^{r - u - 1} \mid h$, and $l \ge 1$, then
$\binom{h}{l + 1} p^{(u + 1) l} = 0$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem choose_mul_pow_eq_zero_subsec21_odd (hodd : Odd p) {u h l : ℕ}
    (hu : u + 1 ≤ r) (hdvd : p ^ (r - u - 1) ∣ h) (hl : 1 ≤ l) :
    (Nat.choose h (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ ((u + 1) * l) = 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  set t := (l + 1).factorization p
  have hnotdvd : ¬ p ^ (t + 1) ∣ l + 1 := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero l)]
    exact Nat.not_succ_le_self t
  have ht_le_pred : t + 1 ≤ l := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · omega
    · have hpt_dvd : p ^ t ∣ l + 1 := Nat.ordProj_dvd (l + 1) p
      have hpt_le : p ^ t ≤ l + 1 := Nat.le_of_dvd (Nat.succ_pos l) hpt_dvd
      have h3t : t + 2 ≤ 3 ^ t := add_two_le_three_pow htpos
      have h3p : 3 ^ t ≤ p ^ t := Nat.pow_le_pow_left hp3 t
      omega
  rcases le_or_gt (r - u - 1) t with hge | hlt
  · have hexp : r ≤ (u + 1) * l := by
      have h1 : (u + 1) * (r - u) ≤ (u + 1) * l := Nat.mul_le_mul_left _ (by omega)
      have hru : r - u = (r - u - 1) + 1 := by omega
      have h2 : r ≤ (u + 1) * (r - u) := by
        calc r = u + (r - u - 1) + 1 := by omega
          _ ≤ u * (r - u - 1) + (u + (r - u - 1) + 1) := Nat.le_add_left _ _
          _ = (u + 1) * ((r - u - 1) + 1) := by ring
          _ = (u + 1) * (r - u) := by rw [← hru]
      exact le_trans h2 h1
    have hzero : (p : ZMod (p ^ r)) ^ ((u + 1) * l) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p hexp
    rw [hzero, mul_zero]
  · have hchoose : p ^ (r - u - 1 - t) ∣ Nat.choose h (l + 1) :=
      Nat.pow_sub_dvd_choose hp (by omega) hdvd hnotdvd
    have hdvd_prod : p ^ (r - u - 1 - t + (u + 1) * l) ∣
        Nat.choose h (l + 1) * p ^ ((u + 1) * l) := by
      rw [pow_add]; exact Nat.mul_dvd_mul_right hchoose _
    have hexp : r ≤ r - u - 1 - t + (u + 1) * l := by
      have hul : u ≤ u * l := Nat.le_mul_of_pos_right u hl
      have hmul : (u + 1) * l = u * l + l := by ring
      omega
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (pow_dvd_pow p hexp) hdvd_prod

private lemma two_mul_choose_two_eq_zmod {m : ℕ} (h : ℕ) :
    (2 : ZMod m) * (Nat.choose h 2 : ZMod m) = (h : ZMod m) * ((h : ZMod m) - 1) := by
  have hnat : 2 * Nat.choose h 2 = h * (h - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · have hcast := congrArg (fun n : ℕ ↦ (n : ZMod m)) hnat
    push_cast [hh] at hcast
    exact hcast

private lemma fCocycleZp_one_eq_of_dvd_odd (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (f₀ : ZMod (p ^ r)) {h : ZMod (p ^ η)} (hdvd : p ^ (r - uParam21 p r a - 1) ∣ h.val) :
    fCocycleZp p η r a b f₀ h 1 =
      (h.val : ZMod (p ^ r)) * f₀ + b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ := by
  have hp : p.Prime := Fact.out
  have hη : 1 ≤ η := le_trans hreg.one_le_r hreg.r_le_eta
  have h1val : (1 : ZMod (p ^ η)).val = 1 :=
    have : Fact (1 < p ^ η) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    ZMod.val_one (p ^ η)
  set u := uParam21 p r a
  set β := betaParam p r b
  have hu_le : u + 1 ≤ r := by have := uParam21_le_r_sub_one hp a; have := hreg.one_le_r; omega
  have h2β : r ≤ 2 * β :=
    (remark_1_11_subsec21_iff hp hreg b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2
  have hterm1 : ∀ l : ℕ, 1 ≤ l →
      (Nat.choose h.val (l + 1) : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l = 0 := fun l hl ↦ by
    rw [mul_pow, ← pow_mul, ← mul_assoc,
      choose_mul_pow_eq_zero_subsec21_odd hodd hu_le hdvd hl, zero_mul]
  have hterm2 : ∀ l : ℕ, 1 ≤ l →
      (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
        ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
          ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l) = 0 := fun l hl ↦ by
    rw [mul_pow, ← pow_mul]
    rcases le_or_gt β (u + 1) with hle | hgt
    · have hexp : r ≤ β + (u + 1) * l := by
        have : (u + 1) ≤ (u + 1) * l := Nat.le_mul_of_pos_right _ hl
        omega
      have hpow0 : (p : ZMod (p ^ r)) ^ (β + (u + 1) * l) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hexp
      calc (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
            ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
              ((p : ZMod (p ^ r)) ^ ((u + 1) * l) * (sUnit21 p r a : ZMod (p ^ r)) ^ l))
          = (p : ZMod (p ^ r)) ^ (β + (u + 1) * l) * (kPrimeUnit p r b : ZMod (p ^ r)) *
              (Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
              (sUnit21 p r a : ZMod (p ^ r)) ^ l := by rw [pow_add]; ring
        _ = 0 := by rw [hpow0]; ring
    · have hch0 := choose_mul_pow_eq_zero_subsec21_odd (l := l + 1) hodd hu_le hdvd (by omega)
      have hsplit : β + (u + 1) * l = (β - (u + 1)) + (u + 1) * (l + 1) := by
        rw [mul_add, mul_one]; omega
      calc (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
            ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
              ((p : ZMod (p ^ r)) ^ ((u + 1) * l) * (sUnit21 p r a : ZMod (p ^ r)) ^ l))
          = (p : ZMod (p ^ r)) ^ (β - (u + 1)) * (kPrimeUnit p r b : ZMod (p ^ r)) *
              (sUnit21 p r a : ZMod (p ^ r)) ^ l *
              ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
                (p : ZMod (p ^ r)) ^ ((u + 1) * (l + 1))) := by
            have hp_eq : (p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ ((u + 1) * l) =
                (p : ZMod (p ^ r)) ^ (β - (u + 1)) *
                  (p : ZMod (p ^ r)) ^ ((u + 1) * (l + 1)) := by
              rw [← pow_add, ← pow_add, hsplit]
            calc (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
                  ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
                    ((p : ZMod (p ^ r)) ^ ((u + 1) * l) * (sUnit21 p r a : ZMod (p ^ r)) ^ l))
                = ((p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ ((u + 1) * l)) *
                    (kPrimeUnit p r b : ZMod (p ^ r)) * (Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
                    (sUnit21 p r a : ZMod (p ^ r)) ^ l := by ring
              _ = _ := by rw [hp_eq]; ring
        _ = 0 := by rw [hch0, mul_zero]
  rw [fCocycleZp_apply, fCocycle_subsec21 hreg hadm f₀ h 1, h1val, Nat.cast_one]
  rcases Nat.eq_zero_or_pos h.val with h0 | hpos
  · simp [h0]
  · have hsum1 : ∑ l ∈ Finset.range h.val,
        (Nat.choose h.val (l + 1) : ZMod (p ^ r)) *
          ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l * f₀ * 1 =
        (h.val : ZMod (p ^ r)) * f₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0; rw [hterm1 l (Nat.pos_of_ne_zero hl0), zero_mul, zero_mul]
      · intro hmem; exact absurd (Finset.mem_range.mpr hpos) hmem
    have hsum2 : (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
        ∑ l ∈ Finset.range h.val,
          (((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (l + 1) : ZMod (p ^ r)) -
            (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
          ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l * f₀ * 1 =
        b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ := by
      rw [Finset.mul_sum, Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, zero_add, Nat.choose_one_right]
        have hb_eq : (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) = b :=
          b_eq_pow_betaParam_mul_kPrimeUnit b
        rw [hb_eq]
        have hch := two_mul_choose_two_eq_zmod (m := p ^ r) h.val
        calc b * ((((h.val : ZMod (p ^ r)) - 1) * (h.val : ZMod (p ^ r)) -
              (Nat.choose h.val 2 : ZMod (p ^ r))) * f₀)
            = b * (((h.val : ZMod (p ^ r)) * ((h.val : ZMod (p ^ r)) - 1) -
              (Nat.choose h.val 2 : ZMod (p ^ r))) * f₀) := by ring
          _ = b * ((2 * (Nat.choose h.val 2 : ZMod (p ^ r)) -
              (Nat.choose h.val 2 : ZMod (p ^ r))) * f₀) := by rw [← hch]
          _ = b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ := by ring
      · intro l _ hl0
        have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
        have h1 := hterm1 l hl1
        have h2 := hterm2 l hl1
        calc (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
              ((((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (l + 1) : ZMod (p ^ r)) -
                (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
              ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l * f₀ * 1)
            = (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
                ((h.val : ZMod (p ^ r)) - 1) * f₀ *
                ((Nat.choose h.val (l + 1) : ZMod (p ^ r)) *
                  ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l) -
              ((p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) *
                ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
                  ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l)) * f₀ := by
              ring
          _ = 0 := by rw [h1, h2]; ring
      · intro hmem; exact absurd (Finset.mem_range.mpr hpos) hmem
    rw [hsum1, hsum2]

private lemma isUnit_two_zmod_prime_pow (hodd : Odd p) (r : ℕ) :
    IsUnit (2 : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime 2 (p ^ r) :=
    ((hp.coprime_iff_not_dvd.mpr fun h2p ↦ by
      have := Nat.le_of_dvd (by decide) h2p
      have := three_le_of_prime_odd hp hodd
      omega).symm).pow_right r
  exact (ZMod.isUnit_iff_coprime 2 (p ^ r)).mpr hcop

/-- Socle characterization for odd prime $p$ in the small-modulus regime:
$y + w_h \in \mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}) \iff
p^{r - u - 1} \mid h \wedge h \mathfrak{f}_0 = -b y$. -/
theorem mem_socle_subsec21_odd (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - uParam21 p r a - 1) ∣ h.val ∧ (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hη : 1 ≤ η := le_trans hreg.one_le_r hreg.r_le_eta
  have hb2 : b ^ 2 = 0 := (isAdmissiblePrimePowerPair_iff.mp hadm).2.2
  have h2u : IsUnit (2 : ZMod (p ^ r)) := isUnit_two_zmod_prime_pow hodd r
  rw [mem_socle_extCycleSet_iff_one hadm hker hη, pow_eq_one_iff_subsec21_odd hodd hreg hadm]
  refine and_congr_right fun hdvd ↦ ?_
  rw [fCocycleZp_one_eq_of_dvd_odd hodd hreg hadm f₀ hdvd]
  have hkill : b * ((h.val : ZMod (p ^ r)) * f₀) = 0 →
      b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ = 0 := fun hbf ↦ by
    refine h2u.mul_right_eq_zero.mp ?_
    calc (2 : ZMod (p ^ r)) * (b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀)
        = b * ((2 : ZMod (p ^ r)) * (Nat.choose h.val 2 : ZMod (p ^ r))) * f₀ := by ring
      _ = b * ((h.val : ZMod (p ^ r)) * ((h.val : ZMod (p ^ r)) - 1)) * f₀ := by
          rw [two_mul_choose_two_eq_zmod]
      _ = ((h.val : ZMod (p ^ r)) - 1) * (b * ((h.val : ZMod (p ^ r)) * f₀)) := by ring
      _ = 0 := by rw [hbf, mul_zero]
  constructor
  · intro heq
    have hbf : b * ((h.val : ZMod (p ^ r)) * f₀) = 0 := by
      have h1 : (h.val : ZMod (p ^ r)) * f₀ =
          -b * (y + (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀) := by
        linear_combination heq
      rw [h1]
      calc b * (-b * (y + (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀))
          = -(b ^ 2) * (y + (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀) := by ring
        _ = 0 := by rw [hb2]; ring
    rw [hkill hbf, add_zero] at heq
    exact heq
  · intro heq
    have hbf : b * ((h.val : ZMod (p ^ r)) * f₀) = 0 := by
      rw [heq]
      calc b * (-b * y) = -(b ^ 2) * y := by ring
        _ = 0 := by rw [hb2]; ring
    rw [hkill hbf, add_zero]
    exact heq

/-- Explicit socle description when $\mathfrak{f}_0 = 0$ and $p$ is odd:
$y + w_h \in \mathrm{Soc}(E) \iff p^{r - u - 1} \mid h \wedge p^{r - \beta} \mid y$. -/
theorem mem_socle_subsec21_odd_of_f₀_eq_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (hf₀ : f₀ = 0)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - uParam21 p r a - 1) ∣ h.val ∧ p ^ (r - betaParam p r b) ∣ y.val := by
  rw [mem_socle_subsec21_odd hodd hreg hadm hker, hf₀, mul_zero, eq_comm, neg_mul, neg_eq_zero,
    mul_eq_zero_iff_pow_dvd_val, ← betaParam_def]

/-- Cardinality of the socle when $\mathfrak{f}_0 = 0$ and $p$ is odd:
$|\mathrm{Soc}(E)| = p^{\eta + u + 1 + \beta - r}$. -/
theorem natCard_socle_subsec21_odd_of_f₀_eq_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (hf₀ : f₀ = 0) :
    Nat.card (LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η + uParam21 p r a + 1 + betaParam p r b - r) := by
  have hp : p.Prime := Fact.out
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hu_le : uParam21 p r a + 1 ≤ r := by
    have := uParam21_le_r_sub_one hp a; have := hreg.one_le_r; omega
  have hrη : r ≤ η := hreg.r_le_eta
  have hkh : r - uParam21 p r a - 1 ≤ η := by omega
  have hcard := natCard_extSubgroup_of_split
    (S := (LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) :
      Set (ExtCycleSet p η r a b γ f₀ hadm hker)))
    (r - betaParam p r b) (r - uParam21 p r a - 1) (Nat.sub_le r _) hkh
    (fun y h ↦ by
      change extElem hadm hker y h ∈ LinearCycleSet.socle _ ↔ _
      rw [mem_socle_subsec21_odd_of_f₀_eq_zero hodd hreg hadm hker hf₀, and_comm])
  rw [show Nat.card (LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      Nat.card (LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) :
        Set (ExtCycleSet p η r a b γ f₀ hadm hker)) from rfl, hcard]
  exact congrArg (p ^ ·) (by omega)

private lemma mul_f0_eq_neg_b_mul_iff (hrη : r ≤ η)
    {b f₀ : ZMod (p ^ r)} {ξ : ℕ} (hξ_ge : betaParam p r b - ZMod.pVal p r f₀ ≤ ξ)
    (hξ_le : ξ ≤ η) (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    (p ^ ξ ∣ h.val ∧ (h.val : ZMod (p ^ r)) * f₀ = -b * y) ↔
      ∃ ht : ZMod (p ^ η), h = (p : ZMod (p ^ η)) ^ ξ * ht ∧
        ∃ w : ZMod (p ^ r),
          y = -(p : ZMod (p ^ r)) ^ (ξ + ZMod.pVal p r f₀ - betaParam p r b) *
                (ht.val : ZMod (p ^ r)) * (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
                ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) +
              (p : ZMod (p ^ r)) ^ (r - betaParam p r b) * w := by
  have hp : p.Prime := Fact.out
  set β := betaParam p r b
  set u₂ := ZMod.pVal p r f₀
  set s₂ := zmodUnitPart p r f₀
  have hβ_le : β ≤ r := betaParam_le_r hp b
  have hβ_le_sum : β ≤ ξ + u₂ := by omega
  rw [pow_dvd_val_iff_exists_pow_mul hp hξ_le h]
  constructor
  · rintro ⟨⟨ht, rfl⟩, heq⟩
    refine ⟨ht, rfl, ?_⟩
    set y₀ : ZMod (p ^ r) :=
      -(p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (ht.val : ZMod (p ^ r)) * (s₂ : ZMod (p ^ r)) *
        ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ)
    refine (pow_mul_add_pow_sub_eq_iff hβ_le (kPrimeUnit p r b) y y₀).mp ?_
    have hmul_y₀ : (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) * y₀ =
        -((((p : ZMod (p ^ η)) ^ ξ * ht).val : ℕ) : ZMod (p ^ r)) * f₀ := by
      rw [cast_zmod_mul_pow hp hrη]
      conv_rhs => rw [← mul_zmodUnitPart f₀]
      have hpow : (p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) =
          (p : ZMod (p ^ r)) ^ ξ * (p : ZMod (p ^ r)) ^ u₂ := by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hβ_le_sum]
      calc (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) * y₀
          = -(((p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ (ξ + u₂ - β)) *
              (ht.val : ZMod (p ^ r)) * (s₂ : ZMod (p ^ r)) *
              ((kPrimeUnit p r b : ZMod (p ^ r)) * ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ))) := by
            dsimp [y₀]; ring
        _ = -(((p : ZMod (p ^ r)) ^ ξ * (p : ZMod (p ^ r)) ^ u₂) *
              (ht.val : ZMod (p ^ r)) * (s₂ : ZMod (p ^ r)) * 1) := by
            rw [hpow, Units.mul_inv]
        _ = -((p : ZMod (p ^ r)) ^ ξ * (ht.val : ZMod (p ^ r))) *
              ((p : ZMod (p ^ r)) ^ u₂ * (s₂ : ZMod (p ^ r))) := by ring
    have hb_eq : (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) = b :=
      b_eq_pow_betaParam_mul_kPrimeUnit b
    rw [hmul_y₀, hb_eq]
    linear_combination heq
  · rintro ⟨ht, rfl, w, rfl⟩
    refine ⟨⟨ht, rfl⟩, ?_⟩
    rw [cast_zmod_mul_pow hp hrη]
    conv_lhs => rw [← mul_zmodUnitPart f₀]
    conv_rhs => lhs; rw [← b_eq_pow_betaParam_mul_kPrimeUnit b]
    have hpow : (p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) =
        (p : ZMod (p ^ r)) ^ ξ * (p : ZMod (p ^ r)) ^ u₂ := by
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hβ_le_sum]
    have hpr : (p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ (r - β) = 0 := by
      rw [← pow_add, Nat.add_sub_cancel' hβ_le, ← Nat.cast_pow, ZMod.natCast_self]
    calc (p : ZMod (p ^ r)) ^ ξ * (ht.val : ZMod (p ^ r)) *
          ((p : ZMod (p ^ r)) ^ u₂ * (s₂ : ZMod (p ^ r)))
        = ((p : ZMod (p ^ r)) ^ ξ * (p : ZMod (p ^ r)) ^ u₂) *
            (ht.val : ZMod (p ^ r)) * (s₂ : ZMod (p ^ r)) * 1 := by ring
      _ = ((p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ (ξ + u₂ - β)) *
            (ht.val : ZMod (p ^ r)) * (s₂ : ZMod (p ^ r)) *
            ((kPrimeUnit p r b : ZMod (p ^ r)) * ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ)) -
            ((p : ZMod (p ^ r)) ^ β * (p : ZMod (p ^ r)) ^ (r - β)) *
              (kPrimeUnit p r b : ZMod (p ^ r)) * w := by
          rw [hpow, Units.mul_inv, hpr]; ring
      _ = -((p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r))) *
            (-(p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (ht.val : ZMod (p ^ r)) *
              (s₂ : ZMod (p ^ r)) * ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) +
              (p : ZMod (p ^ r)) ^ (r - β) * w) := by ring

private lemma pow_beta_sub_u2_dvd_of_mul_eq
    {b f₀ y : ZMod (p ^ r)} {h : ZMod (p ^ η)}
    (heq : (h.val : ZMod (p ^ r)) * f₀ = -b * y) :
    p ^ (betaParam p r b - ZMod.pVal p r f₀) ∣ h.val := by
  have hp : p.Prime := Fact.out
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hle : betaParam p r b - ZMod.pVal p r f₀ ≤ r := by omega
  rw [pow_dvd_val_iff_pow_dvd_cast hp hle]
  have hpv_lhs : ZMod.pVal p r ((h.val : ZMod (p ^ r)) * f₀) =
      min r (ZMod.pVal p r (h.val : ZMod (p ^ r)) + ZMod.pVal p r f₀) :=
    ZMod.pVal_mul_eq_min hp _ _
  have hpv_rhs : betaParam p r b ≤ ZMod.pVal p r (-b * y) := by
    rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_neg hp, ← betaParam_def]
    omega
  rw [heq] at hpv_lhs
  omega

/-- Explicit parameterization of the socle when $\mathfrak{f}_0 \ne 0$ and $p$ is odd:
with $u_2 = \mathrm{pVal}_{p, r}(\mathfrak{f}_0)$,
$s_2 = \mathrm{zmodUnitPart}_{p, r}(\mathfrak{f}_0)$,
and $\xi = \max(r - u - 1, \beta - u_2)$, $y + w_h \in \mathrm{Soc}(E)$ iff
$h = p^\xi \tilde{h}$ and
$y \in -p^{\xi + u_2 - \beta} \tilde{h} s_2 (k')^{-1} + p^{r - \beta} \mathbb{Z}_{p^r}$. -/
theorem mem_socle_subsec21_odd_of_f₀_ne_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (_hf₀ : f₀ ≠ 0)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      ∃ ht : ZMod (p ^ η),
        h = (p : ZMod (p ^ η)) ^ max (r - uParam21 p r a - 1)
              (betaParam p r b - ZMod.pVal p r f₀) * ht ∧
        ∃ w : ZMod (p ^ r),
          y = -(p : ZMod (p ^ r)) ^ (max (r - uParam21 p r a - 1)
                  (betaParam p r b - ZMod.pVal p r f₀) +
                ZMod.pVal p r f₀ - betaParam p r b) *
              (ht.val : ZMod (p ^ r)) * (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
              ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) +
            (p : ZMod (p ^ r)) ^ (r - betaParam p r b) * w := by
  have hp : p.Prime := Fact.out
  set ξ := max (r - uParam21 p r a - 1) (betaParam p r b - ZMod.pVal p r f₀)
  have hξ_le : ξ ≤ η := by
    have := betaParam_le_r hp b; have := hreg.r_le_eta; omega
  rw [mem_socle_subsec21_odd hodd hreg hadm hker,
    ← mul_f0_eq_neg_b_mul_iff hreg.r_le_eta (le_max_right _ _) hξ_le]
  constructor
  · rintro ⟨hdvd1, heq⟩
    have hdvd2 := pow_beta_sub_u2_dvd_of_mul_eq heq
    refine ⟨?_, heq⟩
    rcases le_total (r - uParam21 p r a - 1) (betaParam p r b - ZMod.pVal p r f₀) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  · rintro ⟨hdvd, heq⟩
    exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hdvd, heq⟩

/-- Cardinality of the socle when $\mathfrak{f}_0 \ne 0$ and $p$ is odd:
$|\mathrm{Soc}(E)| = p^{\eta - \xi + \beta}$ with $\xi = \max(r - u - 1, \beta - u_2)$. -/
theorem natCard_socle_subsec21_odd_of_f₀_ne_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (_hf₀ : f₀ ≠ 0) :
    Nat.card (LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - max (r - uParam21 p r a - 1) (betaParam p r b - ZMod.pVal p r f₀) +
        betaParam p r b) := by
  have hp : p.Prime := Fact.out
  set β := betaParam p r b
  set u₂ := ZMod.pVal p r f₀
  set ξ := max (r - uParam21 p r a - 1) (β - u₂)
  have hβ_le : β ≤ r := betaParam_le_r hp b
  have hξ_le : ξ ≤ η := by have := hreg.r_le_eta; omega
  let Ah := AddSubgroup.zmultiples ((p ^ ξ : ℕ) : ZMod (p ^ η))
  let Ay := AddSubgroup.zmultiples ((p ^ (r - β) : ℕ) : ZMod (p ^ r))
  have hex_y₀ : ∀ h : ↥Ah, ∃ y₀ : ZMod (p ^ r), (h.1.val : ZMod (p ^ r)) * f₀ = -b * y₀ := by
    intro h
    have hdvd : p ^ ξ ∣ h.1.val :=
      (ZMod.pow_dvd_val_iff_le_pVal hp hξ_le h.1).mpr
        ((ZMod.mem_zmultiples_pow_iff_le_pVal hp hξ_le h.1).mp h.2)
    obtain ⟨ht, hht⟩ := (pow_dvd_val_iff_exists_pow_mul hp hξ_le h.1).mp hdvd
    let y₀ : ZMod (p ^ r) :=
      -(p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (ht.val : ZMod (p ^ r)) *
        (zmodUnitPart p r f₀ : ZMod (p ^ r)) * ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ)
    refine ⟨y₀, ?_⟩
    exact ((mul_f0_eq_neg_b_mul_iff hreg.r_le_eta (le_max_right _ _) hξ_le y₀ h.1).mpr
      ⟨ht, hht, 0, by simp [y₀, ξ, u₂, β]⟩).2
  choose y₀ hy₀ using hex_y₀
  have hsoc_iff : ∀ y h,
      extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
        ∃ hh : h ∈ Ah, y - y₀ ⟨h, hh⟩ ∈ Ay := fun y h ↦ by
    rw [mem_socle_subsec21_odd hodd hreg hadm hker]
    constructor
    · rintro ⟨hdvd1, heq⟩
      have hdvd2 := pow_beta_sub_u2_dvd_of_mul_eq heq
      have hdvdξ : p ^ ξ ∣ h.val := by
        rcases le_total (r - uParam21 p r a - 1) (β - u₂) with hle | hle
        · rwa [show ξ = β - u₂ from max_eq_right hle]
        · rwa [show ξ = r - uParam21 p r a - 1 from max_eq_left hle]
      have hh : h ∈ Ah :=
        (ZMod.mem_zmultiples_pow_iff_le_pVal hp hξ_le h).mpr
          ((ZMod.pow_dvd_val_iff_le_pVal hp hξ_le h).mp hdvdξ)
      refine ⟨hh, ?_⟩
      have hdiff : b * (y - y₀ ⟨h, hh⟩) = 0 := by
        have h1 := hy₀ ⟨h, hh⟩
        linear_combination -(heq.symm.trans h1)
      rw [mul_eq_zero_iff_pow_dvd_val, ← betaParam_def] at hdiff
      exact (ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r β) _).mpr
        ((ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r β) _).mp hdiff)
    · rintro ⟨hh, hdiff⟩
      have hdvdξ : p ^ ξ ∣ h.val :=
        (ZMod.pow_dvd_val_iff_le_pVal hp hξ_le h).mpr
          ((ZMod.mem_zmultiples_pow_iff_le_pVal hp hξ_le h).mp hh)
      have hbdiff : b * (y - y₀ ⟨h, hh⟩) = 0 := by
        rw [mul_eq_zero_iff_pow_dvd_val, ← betaParam_def]
        exact (ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r β) _).mpr
          ((ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r β) _).mp hdiff)
      refine ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hdvdξ, ?_⟩
      have h1 := hy₀ ⟨h, hh⟩
      linear_combination h1 + hbdiff
  let φ : ↥Ah × ↥Ay → LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) := fun z ↦
    ⟨extElem hadm hker (z.2.1 + y₀ z.1) z.1.1,
      (hsoc_iff (z.2.1 + y₀ z.1) z.1.1).mpr ⟨z.1.2, by simp [z.2.2]⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h₁, hh₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨h₂, hh₂⟩, ⟨w₂, hw₂⟩⟩ heq
      have h' := (extElem_eq_iff hadm hker).mp (congrArg Subtype.val heq)
      have hh_eq : (⟨h₁, hh₁⟩ : ↥Ah) = ⟨h₂, hh₂⟩ := Subtype.ext h'.2
      have hw_eq : w₁ = w₂ := by
        have h1 := h'.1
        rw [hh_eq] at h1
        exact add_right_cancel h1
      exact Prod.ext hh_eq (Subtype.ext hw_eq)
    · rintro ⟨x, hx⟩
      obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
      obtain ⟨hh, hdiff⟩ := (hsoc_iff y h).mp hx
      refine ⟨(⟨h, hh⟩, ⟨y - y₀ ⟨h, hh⟩, hdiff⟩), ?_⟩
      apply Subtype.ext
      simp [φ, sub_add_cancel]
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, ZMod.natCard_zmultiples_pow hp,
    ZMod.natCard_zmultiples_pow hp, min_eq_left hξ_le, min_eq_left (Nat.sub_le r β), ← pow_add]
  exact congrArg (p ^ ·) (by omega)

end OddSocle

/-! ### Part 3: Odd-prime repaired center (Subsubsection 2.1.2) -/

section OddCenter

variable {p η r : ℕ} [Fact p.Prime]

private lemma fCocycleZp_eq_mul_of_socle_odd (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (f₀ : ZMod (p ^ r)) {h : ZMod (p ^ η)}
    (hdvd : p ^ (r - uParam21 p r a - 1) ∣ h.val)
    (hbh : b * (h.val : ZMod (p ^ r)) = 0) (l : ZMod (p ^ η)) :
    fCocycleZp p η r a b f₀ l h = (l.val : ZMod (p ^ r)) * ((h.val : ZMod (p ^ r)) * f₀) := by
  have hp : p.Prime := Fact.out
  set u := uParam21 p r a
  have hu_le : u + 1 ≤ r := by have := uParam21_le_r_sub_one hp a; have := hreg.one_le_r; omega
  have hpu_h : (p : ZMod (p ^ r)) ^ (u + 1) * (h.val : ZMod (p ^ r)) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have hsplit : p ^ r = p ^ (u + 1) * p ^ (r - u - 1) := by
      rw [← pow_add]; exact congrArg (p ^ ·) (by omega)
    rw [hsplit]
    exact Nat.mul_dvd_mul_left _ hdvd
  rw [fCocycleZp_apply, fCocycle_subsec21 hreg hadm f₀ l h]
  have hsum2 : (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
      ∑ j ∈ Finset.range l.val,
        (((l.val : ZMod (p ^ r)) - 1) * (Nat.choose l.val (j + 1) : ZMod (p ^ r)) -
          (Nat.choose l.val (j + 2) : ZMod (p ^ r))) *
        ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ j * f₀ *
        (h.val : ZMod (p ^ r)) = 0 := by
    rw [b_eq_pow_betaParam_mul_kPrimeUnit, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc b * ((((l.val : ZMod (p ^ r)) - 1) * (Nat.choose l.val (j + 1) : ZMod (p ^ r)) -
            (Nat.choose l.val (j + 2) : ZMod (p ^ r))) *
          ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ j * f₀ *
          (h.val : ZMod (p ^ r)))
        = (b * (h.val : ZMod (p ^ r))) *
            ((((l.val : ZMod (p ^ r)) - 1) * (Nat.choose l.val (j + 1) : ZMod (p ^ r)) -
              (Nat.choose l.val (j + 2) : ZMod (p ^ r))) *
            ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ j * f₀) := by ring
      _ = 0 := by rw [hbh, zero_mul]
  rw [hsum2, add_zero]
  rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
  · simp [hl0]
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro j _ hj0
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hpow : ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ j *
          (h.val : ZMod (p ^ r)) = 0 := by
        rw [← Nat.sub_add_cancel hj1, pow_succ]
        calc ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ (j - 1) *
              ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) *
              (h.val : ZMod (p ^ r))
            = ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ (j - 1) *
                (sUnit21 p r a : ZMod (p ^ r)) *
                ((p : ZMod (p ^ r)) ^ (u + 1) * (h.val : ZMod (p ^ r))) := by ring
          _ = 0 := by rw [hpu_h, mul_zero]
      calc (Nat.choose l.val (j + 1) : ZMod (p ^ r)) *
            ((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ j * f₀ *
            (h.val : ZMod (p ^ r))
          = (Nat.choose l.val (j + 1) : ZMod (p ^ r)) * f₀ *
              (((p : ZMod (p ^ r)) ^ (u + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ j *
                (h.val : ZMod (p ^ r))) := by ring
        _ = 0 := by rw [hpow, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr hlpos) hmem

private lemma pow_mul_eq_add_mul_of_sub_mul_eq {R : Type*} [CommRing R] {a b y : R}
    (hb2 : b ^ 2 = 0) (hab : (a - 1) * y = b * y) (m : ℕ) :
    a ^ m * y = y + (m : R) * b * y := by
  have hay : a * y = y + b * y := by linear_combination hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, hay, Nat.cast_add, Nat.cast_one]
    calc y + b * y + a * ((m : R) * b * y)
        = y + b * y + (m : R) * b * (a * y) := by ring
      _ = y + b * y + (m : R) * b * (y + b * y) := by rw [hay]
      _ = y + ((m : R) + 1) * b * y + (m : R) * b ^ 2 * y := by ring
      _ = y + ((m : R) + 1) * b * y := by rw [hb2]; ring

/-- Repaired center characterization for odd prime $p$ in the small-modulus regime:
$y + w_h \in Z(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}) \iff
p^{r - u - 1} \mid h \wedge b h = 0 \wedge (a - 1) y = b y \wedge h \mathfrak{f}_0 = -b y$. -/
theorem mem_center_subsec21_odd (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - uParam21 p r a - 1) ∣ h.val ∧
        b * (h.val : ZMod (p ^ r)) = 0 ∧
        (a - 1) * y = b * y ∧
        (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hp : p.Prime := Fact.out
  have hη : 1 ≤ η := le_trans hreg.one_le_r hreg.r_le_eta
  have h1val : (1 : ZMod (p ^ η)).val = 1 :=
    have : Fact (1 < p ^ η) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    ZMod.val_one (p ^ η)
  have hb2 : b ^ 2 = 0 := (isAdmissiblePrimePowerPair_iff.mp hadm).2.2
  rw [mem_center_extCycleSet_iff, mem_socle_subsec21_odd hodd hreg hadm hker]
  constructor
  · rintro ⟨⟨hdvd, hhf₀⟩, hbh, hfix⟩
    refine ⟨hdvd, hbh, ?_, hhf₀⟩
    have h1 := hfix 1
    rw [h1val, pow_one, fCocycleZp_eq_mul_of_socle_odd hreg hadm f₀ hdvd hbh 1, h1val,
      Nat.cast_one, one_mul, hhf₀] at h1
    linear_combination -h1
  · rintro ⟨hdvd, hbh, hab, hhf₀⟩
    refine ⟨⟨hdvd, hhf₀⟩, hbh, fun l ↦ ?_⟩
    rw [fCocycleZp_eq_mul_of_socle_odd hreg hadm f₀ hdvd hbh l, hhf₀,
      pow_mul_eq_add_mul_of_sub_mul_eq hb2 hab l.val]
    ring

/-- Equivalent center characterization combining the two divisibility conditions on $h$:
$p^{\max(r - u - 1, r - \beta)} \mid h$. -/
theorem mem_center_subsec21_odd_iff_max (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ max (r - uParam21 p r a - 1) (r - betaParam p r b) ∣ h.val ∧
        (a - 1) * y = b * y ∧
        (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  rw [mem_center_subsec21_odd hodd hreg hadm hker,
    mul_eq_zero_iff_pow_dvd_val_cast, ← betaParam_def]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h3, h4⟩
    rcases le_total (r - uParam21 p r a - 1) (r - betaParam p r b) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  · rintro ⟨hm, h3, h4⟩
    exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hm,
      dvd_trans (pow_dvd_pow p (le_max_right _ _)) hm, h3, h4⟩

/-- Exact special case where the source paper's center formula holds without the extra $b h = 0$
condition: when $u + 1 \le \beta$, $p^{r - u - 1} \mid h$ automatically implies $b h = 0$. -/
theorem mem_center_subsec21_odd_of_u_add_one_le_beta (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hle : uParam21 p r a + 1 ≤ betaParam p r b) (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - uParam21 p r a - 1) ∣ h.val ∧
        (a - 1) * y = b * y ∧
        (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  rw [mem_center_subsec21_odd_iff_max hodd hreg hadm hker,
    max_eq_left (by omega : r - betaParam p r b ≤ r - uParam21 p r a - 1)]

/-- Concrete counterexample showing that the extra condition $b h = 0$ in `mem_center_subsec21_odd`
cannot be omitted when $\beta < u + 1$: for $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) =
(3, 2, 2, 1, 3, 0, 0)$, the pair $(0, 0)$ lies in Theorem `\label{prop 4.10}`'s parameter set
`paramSet21 3 2 1 3`, the element $0 + w_1$ satisfies the three conditions of Proposition
`\label{centro caso 2 del primer teorema}` yet does not belong to the center, and the true center
has cardinality $3^2$ (refuting the $\mathfrak{f}_0 = 0$ formula $3^3$ at line 839). -/
theorem counterexample_center_subsec21_odd_unrepaired :
    ∃ (hadm : IsAdmissiblePrimePowerPair 3 2 2 1 3)
      (hker : ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈
        (T1Zp 3 2 2 1).ker ⊓ (T2Zp 3 2 2 1 3).ker),
      ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈ paramSet21 3 2 1 3 ∧
        3 ^ (2 - uParam21 3 2 (1 : ZMod (3 ^ 2)) - 1) ∣ (1 : ZMod (3 ^ 2)).val ∧
        ((1 : ZMod (3 ^ 2)) - 1) * 0 = 3 * 0 ∧
        ((1 : ZMod (3 ^ 2)).val : ZMod (3 ^ 2)) * 0 = -3 * 0 ∧
        extElem hadm hker 0 1 ∉
          LinearCycleSet.center (ExtCycleSet 3 2 2 1 3 0 0 hadm hker) ∧
        Nat.card (LinearCycleSet.center (ExtCycleSet 3 2 2 1 3 0 0 hadm hker)) = 3 ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hadm : IsAdmissiblePrimePowerPair 3 2 2 1 3 := by
    rw [isAdmissiblePrimePowerPair_iff]; decide
  have hreg : IsSubsec21Regime 3 2 2 :=
    isSubsec21Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd3, le_rfl⟩⟩
  have hker : ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈
      (T1Zp 3 2 2 1).ker ⊓ (T2Zp 3 2 2 1 3).ker := by
    rw [mem_ker_inf_iff_subsec21 hreg hadm, ZMod.pVal_zero]; exact Nat.sub_le _ _
  have hparam : ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈ paramSet21 3 2 1 3 := by
    rw [mem_paramSet21_iff]
    exact ⟨0, 0, Nat.pow_pos (by decide), Nat.pow_pos (by decide), by simp⟩
  have hβ : betaParam 3 2 (3 : ZMod (3 ^ 2)) = 1 := by
    rw [betaParam_def, show (3 : ZMod (3 ^ 2)) =
      (3 : ZMod (3 ^ 2)) ^ 1 * ((1 : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2)) by decide]
    exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
  have hcard : Nat.card (LinearCycleSet.center (ExtCycleSet 3 2 2 1 3 0 0 hadm hker)) = 3 ^ 2 := by
    have hmem : ∀ y h, extElem hadm hker y h ∈
        LinearCycleSet.center (ExtCycleSet 3 2 2 1 3 0 0 hadm hker) ↔
        3 ^ 1 ∣ y.val ∧ 3 ^ 1 ∣ h.val := by
      intro y h
      rw [mem_center_subsec21_odd_iff_max hodd3 hreg hadm hker, uParam21_one, hβ]
      simp only [show 2 - (2 - 1) - 1 = 0 from rfl, show 2 - 1 = 1 from rfl,
        max_eq_right (Nat.zero_le 1), mul_zero, sub_self, zero_mul,
        eq_comm (a := (0 : ZMod (3 ^ 2))), neg_mul, neg_eq_zero]
      have h3y : (3 : ZMod (3 ^ 2)) * y = 0 ↔ 3 ^ 1 ∣ y.val := by
        rw [← ZMod.pVal_eq_r_iff (by decide), ZMod.pVal_mul_eq_min (by decide), ← betaParam_def, hβ,
          ZMod.pow_dvd_val_iff_le_pVal (by decide) (by omega)]
        omega
      rw [h3y]; tauto
    have hc := natCard_extSubgroup_of_split
      (S := (LinearCycleSet.center (ExtCycleSet 3 2 2 1 3 0 0 hadm hker) :
        Set (ExtCycleSet 3 2 2 1 3 0 0 hadm hker))) 1 1 (by omega) (by omega) hmem
    exact hc.trans (by norm_num)
  refine ⟨hadm, hker, hparam, ?_, by simp, by simp, ?_, hcard⟩
  · simp [uParam21_one]
  · intro hmem
    rw [mem_center_subsec21_odd hodd3 hreg hadm hker] at hmem
    have hbh : (3 : ZMod (3 ^ 2)) * ((1 : ZMod (3 ^ 2)).val : ZMod (3 ^ 2)) = 0 := hmem.2.1
    exact absurd hbh (by decide)

/-- Valuation of $a - 1 - b$ when $u + 1 \ne \beta$:
$\delta = \mathrm{pVal}_{p, r}(a - 1 - b) = \min(u + 1, \beta)$. -/
theorem delta_subsec21_eq_min_of_ne (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hne : uParam21 p r a + 1 ≠ betaParam p r b) :
    ZMod.pVal p r (a - 1 - b) = min (uParam21 p r a + 1) (betaParam p r b) := by
  have hp : p.Prime := Fact.out
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  have hpva := pVal_sub_one_eq_uParam21_add_one hp hreg ha
  have hne' : ZMod.pVal p r (a - 1) ≠ ZMod.pVal p r b := by
    rw [hpva, ← betaParam_def]; exact hne
  rw [pVal_sub_eq_min_of_ne hp hne', hpva, ← betaParam_def]

/-- Lower bound on $\delta = \mathrm{pVal}_{p, r}(a - 1 - b)$ when $u + 1 = \beta$:
$u + 1 \le \delta$. -/
theorem le_delta_subsec21_of_eq (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (heq : uParam21 p r a + 1 = betaParam p r b) :
    uParam21 p r a + 1 ≤ ZMod.pVal p r (a - 1 - b) := by
  have hp : p.Prime := Fact.out
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  have hpva := pVal_sub_one_eq_uParam21_add_one hp hreg ha
  have hge := ZMod.pVal_sub_ge_min hp (a - 1) b
  rw [hpva, ← betaParam_def, ← heq, min_self] at hge
  exact hge

/-- Repaired center characterization in terms of $\delta = \mathrm{pVal}_{p, r}(a - 1 - b)$:
$y + w_h \in Z(E) \iff p^{r - \delta} \mid y \wedge p^{\max(r - u - 1, r - \beta)} \mid h \wedge
h \mathfrak{f}_0 = -b y$. -/
theorem mem_center_subsec21_odd_iff_delta (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val ∧
        p ^ max (r - uParam21 p r a - 1) (r - betaParam p r b) ∣ h.val ∧
        (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  rw [mem_center_subsec21_odd_iff_max hodd hreg hadm hker]
  have hy_iff : (a - 1) * y = b * y ↔ p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val := by
    rw [← sub_eq_zero, ← sub_mul, mul_eq_zero_iff_pow_dvd_val]
  rw [hy_iff]
  tauto

private lemma min_delta_beta_eq (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    min (ZMod.pVal p r (a - 1 - b)) (betaParam p r b) =
      min (uParam21 p r a + 1) (betaParam p r b) := by
  by_cases h : uParam21 p r a + 1 = betaParam p r b
  · have hle := le_delta_subsec21_of_eq hreg hadm h
    omega
  · rw [delta_subsec21_eq_min_of_ne hreg hadm h]; omega

/-- Repaired center characterization when $\mathfrak{f}_0 = 0$ and $p$ is odd:
$y + w_h \in Z(E) \iff p^{r - \min(u + 1, \beta)} \mid y \wedge
p^{\max(r - u - 1, r - \beta)} \mid h$. -/
theorem mem_center_subsec21_odd_of_f₀_eq_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (hf₀ : f₀ = 0)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) ∣ y.val ∧
        p ^ max (r - uParam21 p r a - 1) (r - betaParam p r b) ∣ h.val := by
  rw [mem_center_subsec21_odd_iff_delta hodd hreg hadm hker, hf₀, mul_zero, eq_comm, neg_mul,
    neg_eq_zero, mul_eq_zero_iff_pow_dvd_val, ← betaParam_def p r b]
  have hmin := min_delta_beta_eq hreg hadm
  have hmax : max (r - ZMod.pVal p r (a - 1 - b)) (r - betaParam p r b) =
      r - min (uParam21 p r a + 1) (betaParam p r b) := by omega
  constructor
  · rintro ⟨hy1, hh, hy2⟩
    refine ⟨?_, hh⟩
    rw [← hmax]
    rcases le_total (r - ZMod.pVal p r (a - 1 - b)) (r - betaParam p r b) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  · rintro ⟨hy, hh⟩
    rw [← hmax] at hy
    exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hy, hh,
      dvd_trans (pow_dvd_pow p (le_max_right _ _)) hy⟩

/-- Repaired cardinality of the center when $\mathfrak{f}_0 = 0$ and $p$ is odd:
$|Z(E)| = p^{\eta - \max(r - u - 1, r - \beta) + \min(u + 1, \beta)}$. -/
theorem natCard_center_subsec21_odd_of_f₀_eq_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (hf₀ : f₀ = 0) :
    Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - max (r - uParam21 p r a - 1) (r - betaParam p r b) +
        min (uParam21 p r a + 1) (betaParam p r b)) := by
  have hp : p.Prime := Fact.out
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hu_le : uParam21 p r a + 1 ≤ r := by
    have := uParam21_le_r_sub_one hp a; have := hreg.one_le_r; omega
  have hrη : r ≤ η := hreg.r_le_eta
  have hkh : max (r - uParam21 p r a - 1) (r - betaParam p r b) ≤ η := by omega
  have hcard := natCard_extSubgroup_of_split
    (S := (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) :
      Set (ExtCycleSet p η r a b γ f₀ hadm hker)))
    (r - min (uParam21 p r a + 1) (betaParam p r b))
    (max (r - uParam21 p r a - 1) (r - betaParam p r b))
    (Nat.sub_le r _) hkh
    (fun y h ↦ by
      change extElem hadm hker y h ∈ LinearCycleSet.center _ ↔ _
      exact mem_center_subsec21_odd_of_f₀_eq_zero hodd hreg hadm hker hf₀ y h)
  rw [show Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) :
        Set (ExtCycleSet p η r a b γ f₀ hadm hker)) from rfl, hcard]
  exact congrArg (p ^ ·) (by omega)

/-- Repaired center characterization when $\mathfrak{f}_0 \ne 0$, $p$ is odd, and
$\delta = \min(u + 1, \beta)$:
$y + w_h \in Z(E) \iff p^{r - \delta} \mid y \wedge
p^{\max(r - u - 1, \max(r - \beta, r - u_2))} \mid h$. -/
theorem mem_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min
    (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (_hf₀ : f₀ ≠ 0)
    (hδ : ZMod.pVal p r (a - 1 - b) = min (uParam21 p r a + 1) (betaParam p r b))
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val ∧
        p ^ max (r - uParam21 p r a - 1)
          (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) ∣ h.val := by
  have hδ_le_β : ZMod.pVal p r (a - 1 - b) ≤ betaParam p r b := by rw [hδ]; exact min_le_right _ _
  rw [mem_center_subsec21_odd_iff_delta hodd hreg hadm hker]
  refine and_congr_right fun hy ↦ ?_
  have hby : b * y = 0 := by
    rw [mul_eq_zero_iff_pow_dvd_val, ← betaParam_def]
    exact dvd_trans (pow_dvd_pow p (by omega)) hy
  rw [neg_mul, hby, neg_zero, mul_comm, mul_eq_zero_iff_pow_dvd_val_cast]
  have hmax_assoc : max (max (r - uParam21 p r a - 1) (r - betaParam p r b))
      (r - ZMod.pVal p r f₀) =
      max (r - uParam21 p r a - 1) (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) :=
    max_assoc _ _ _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← hmax_assoc]
    rcases le_total (max (r - uParam21 p r a - 1) (r - betaParam p r b))
        (r - ZMod.pVal p r f₀) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  · intro hm
    rw [← hmax_assoc] at hm
    exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hm,
      dvd_trans (pow_dvd_pow p (le_max_right _ _)) hm⟩

/-- Repaired cardinality of the center when $\mathfrak{f}_0 \ne 0$, $p$ is odd, and
$\delta = \min(u + 1, \beta)$:
$|Z(E)| = p^{\eta - \max(r - u - 1, \max(r - \beta, r - u_2)) + \delta}$. -/
theorem natCard_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min
    (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (hf₀ : f₀ ≠ 0)
    (hδ : ZMod.pVal p r (a - 1 - b) = min (uParam21 p r a + 1) (betaParam p r b)) :
    Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - max (r - uParam21 p r a - 1)
            (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) +
        ZMod.pVal p r (a - 1 - b)) := by
  have hp : p.Prime := Fact.out
  have hδ_le : ZMod.pVal p r (a - 1 - b) ≤ r := ZMod.pVal_le hp _
  have hrη : r ≤ η := hreg.r_le_eta
  have hkh : max (r - uParam21 p r a - 1)
      (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) ≤ η := by omega
  have hcard := natCard_extSubgroup_of_split
    (S := (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) :
      Set (ExtCycleSet p η r a b γ f₀ hadm hker)))
    (r - ZMod.pVal p r (a - 1 - b))
    (max (r - uParam21 p r a - 1) (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)))
    (Nat.sub_le r _) hkh
    (fun y h ↦ by
      change extElem hadm hker y h ∈ LinearCycleSet.center _ ↔ _
      exact mem_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min hodd hreg hadm hker hf₀ hδ y h)
  rw [show Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) :
        Set (ExtCycleSet p η r a b γ f₀ hadm hker)) from rfl, hcard]
  exact congrArg (p ^ ·) (by omega)

private lemma beta_sub_le_max_of_mem_paramSet21 (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hparam : (γ, f₀) ∈ paramSet21 p r a b) (hf₀ : f₀ ≠ 0) :
    r - betaParam p r b ≤ max (r - uParam21 p r a - 1) (r - ZMod.pVal p r f₀) := by
  have hp : p.Prime := Fact.out
  rcases le_or_gt (uParam21 p r a + 1) (betaParam p r b) with hle | hlt
  · exact le_trans (by omega) (le_max_left _ _)
  · have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
    have hpva : ZMod.pVal p r (a - 1) = uParam21 p r a + 1 :=
      pVal_sub_one_eq_uParam21_add_one hp hreg ha
    let ua : (ZMod (p ^ r))ˣ := ⟨a, a ^ (p ^ η - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), ha],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), ha]⟩
    have hpv_ba : ZMod.pVal p r (b * a) = betaParam p r b := by
      change ZMod.pVal p r (b * (ua : ZMod (p ^ r))) = betaParam p r b
      rw [ZMod.pVal_mul_unit hp, ← betaParam_def]
    have hq_eq : qParam p r a b = betaParam p r b := by
      rw [qParam_def, show b * a + a - 1 = b * a + (a - 1) by ring]
      have hne : ZMod.pVal p r (b * a) ≠ ZMod.pVal p r (a - 1) := by rw [hpv_ba, hpva]; omega
      have hadd : ZMod.pVal p r (b * a + (a - 1)) =
          min (ZMod.pVal p r (b * a)) (ZMod.pVal p r (a - 1)) := by
        have h := pVal_sub_eq_min_of_ne hp (x := b * a) (y := -(a - 1)) (by
          rw [ZMod.pVal_neg hp]; exact hne)
        rw [sub_neg_eq_add, ZMod.pVal_neg hp] at h
        exact h
      rw [hadd, hpv_ba, hpva]; omega
    rcases (mem_paramSet21_iff).mp hparam with ⟨_, z₂, _, hz₂_lt, hpair⟩
    have hf₀_eq : f₀ = (z₂ : ZMod (p ^ r)) := (Prod.mk.inj hpair).2
    have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
    have hz₂_lt_pr : z₂ < p ^ r :=
      lt_of_lt_of_le hz₂_lt (by rw [hq_eq]; exact Nat.pow_le_pow_right hp.pos hβ_le)
    have hf₀_val : f₀.val = z₂ := by rw [hf₀_eq, ZMod.val_natCast_of_lt hz₂_lt_pr]
    have hu2_lt : ZMod.pVal p r f₀ < betaParam p r b := by
      by_contra hge
      have hge' : betaParam p r b ≤ ZMod.pVal p r f₀ := Nat.le_of_not_lt hge
      have hdvd : p ^ betaParam p r b ∣ f₀.val :=
        (ZMod.pow_dvd_val_iff_le_pVal hp hβ_le f₀).mpr hge'
      have hpos : 0 < f₀.val := Nat.pos_of_ne_zero fun h0 ↦ hf₀ ((ZMod.val_eq_zero f₀).mp h0)
      have hle_val : p ^ betaParam p r b ≤ f₀.val := Nat.le_of_dvd hpos hdvd
      rw [hf₀_val] at hle_val
      rw [hq_eq] at hz₂_lt
      omega
    exact le_trans (by omega) (le_max_right _ _)

/-- Verbatim Remark (lines 843–847) on Theorem `\label{prop 4.10}` parameters (`paramSet21`):
when $(\gamma, \mathfrak{f}_0) \in \mathrm{paramSet21}\;p\;r\;a\;b$, $\mathfrak{f}_0 \ne 0$, and
$\delta = \min(u + 1, \beta)$, the extra bound $r - \beta$ is absorbed by
$\xi' = \max(r - u - 1, r - u_2)$, so
$y + w_h \in \mathcal{Z}(E) \iff p^{r - \delta} \mid y \wedge p^{\xi'} \mid h$. -/
theorem mem_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min
    (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hparam : (γ, f₀) ∈ paramSet21 p r a b) (hf₀ : f₀ ≠ 0)
    (hδ : ZMod.pVal p r (a - 1 - b) = min (uParam21 p r a + 1) (betaParam p r b))
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val ∧
        p ^ max (r - uParam21 p r a - 1) (r - ZMod.pVal p r f₀) ∣ h.val := by
  have hle := beta_sub_le_max_of_mem_paramSet21 hreg hadm hparam hf₀
  rw [mem_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min hodd hreg hadm hker hf₀ hδ]
  have hmax : max (r - uParam21 p r a - 1)
      (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) =
      max (r - uParam21 p r a - 1) (r - ZMod.pVal p r f₀) := by omega
  rw [hmax]

/-- Verbatim cardinality Remark (line 847) on Theorem `\label{prop 4.10}` parameters (`paramSet21`):
when $(\gamma, \mathfrak{f}_0) \in \mathrm{paramSet21}\;p\;r\;a\;b$, $\mathfrak{f}_0 \ne 0$, and
$\delta = \min(u + 1, \beta)$,
$|\mathcal{Z}(E)| = p^{\eta - \max(r - u - 1, r - u_2) + \delta}$. -/
theorem natCard_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min
    (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hparam : (γ, f₀) ∈ paramSet21 p r a b) (hf₀ : f₀ ≠ 0)
    (hδ : ZMod.pVal p r (a - 1 - b) = min (uParam21 p r a + 1) (betaParam p r b)) :
    Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - max (r - uParam21 p r a - 1) (r - ZMod.pVal p r f₀) +
        ZMod.pVal p r (a - 1 - b)) := by
  have hle := beta_sub_le_max_of_mem_paramSet21 hreg hadm hparam hf₀
  rw [natCard_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min hodd hreg hadm hker hf₀ hδ]
  have hmax : max (r - uParam21 p r a - 1)
      (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) =
      max (r - uParam21 p r a - 1) (r - ZMod.pVal p r f₀) := by omega
  rw [hmax]

/-- General repaired parameterization of the center when $\mathfrak{f}_0 \ne 0$ and $p$ is odd:
with $\xi_c = \max(r - u - 1, \max(r - \beta, \beta - u_2))$, $y + w_h \in Z(E)$ iff
$h = p^{\xi_c} \tilde{h}$, $p^{r - \delta} \mid y$, and
$y \in -p^{\xi_c + u_2 - \beta} \tilde{h} s_2 (k')^{-1} + p^{r - \beta} \mathbb{Z}_{p^r}$. -/
theorem mem_center_subsec21_odd_of_f₀_ne_zero (hodd : Odd p) (hreg : IsSubsec21Regime p η r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (_hf₀ : f₀ ≠ 0)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      ∃ ht : ZMod (p ^ η),
        h = (p : ZMod (p ^ η)) ^
              max (r - uParam21 p r a - 1)
                (max (r - betaParam p r b) (betaParam p r b - ZMod.pVal p r f₀)) * ht ∧
        p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val ∧
        ∃ w : ZMod (p ^ r),
          y = -(p : ZMod (p ^ r)) ^
                (max (r - uParam21 p r a - 1)
                  (max (r - betaParam p r b) (betaParam p r b - ZMod.pVal p r f₀)) +
                  ZMod.pVal p r f₀ - betaParam p r b) *
                (ht.val : ZMod (p ^ r)) * (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
                ((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) +
              (p : ZMod (p ^ r)) ^ (r - betaParam p r b) * w := by
  have hp : p.Prime := Fact.out
  set ξc := max (r - uParam21 p r a - 1)
    (max (r - betaParam p r b) (betaParam p r b - ZMod.pVal p r f₀))
  have hξc_ge : betaParam p r b - ZMod.pVal p r f₀ ≤ ξc :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hξc_le : ξc ≤ η := by
    have := betaParam_le_r hp b; have := hreg.r_le_eta; omega
  have hmax_eq : ξc = max (max (r - uParam21 p r a - 1) (r - betaParam p r b))
      (betaParam p r b - ZMod.pVal p r f₀) := (max_assoc _ _ _).symm
  rw [mem_center_subsec21_odd_iff_delta hodd hreg hadm hker]
  have hrew : (p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val ∧
      p ^ max (r - uParam21 p r a - 1) (r - betaParam p r b) ∣ h.val ∧
      (h.val : ZMod (p ^ r)) * f₀ = -b * y) ↔
      (p ^ (r - ZMod.pVal p r (a - 1 - b)) ∣ y.val ∧
        (p ^ ξc ∣ h.val ∧ (h.val : ZMod (p ^ r)) * f₀ = -b * y)) := by
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨hdvd1, heq⟩
      have hdvd2 := pow_beta_sub_u2_dvd_of_mul_eq heq
      refine ⟨?_, heq⟩
      rw [hmax_eq]
      rcases le_total (max (r - uParam21 p r a - 1) (r - betaParam p r b))
          (betaParam p r b - ZMod.pVal p r f₀) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    · rintro ⟨hdvd, heq⟩
      rw [hmax_eq] at hdvd
      exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hdvd, heq⟩
  rw [hrew, mul_f0_eq_neg_b_mul_iff hreg.r_le_eta hξc_ge hξc_le y h]
  constructor
  · rintro ⟨hy, ⟨ht, hht, hw⟩⟩; exact ⟨ht, hht, hy, hw⟩
  · rintro ⟨ht, hht, hy, hw⟩; exact ⟨hy, ⟨ht, hht, hw⟩⟩

end OddCenter

end Papers.arxiv_2606_05520
