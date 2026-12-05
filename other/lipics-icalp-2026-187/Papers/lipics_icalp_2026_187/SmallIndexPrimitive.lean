module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.lipics_icalp_2026_187.GroupSupports
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.lipics_icalp_2026_187.SmallIndexArith
import Papers.lipics_icalp_2026_187.SmallIndexCycles
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Primitive Small-Index Subgroups of Symmetric Groups

Proves the primitive case of Dixon–Mortimer Theorem 5.2B unconditionally under standard Lean
axioms: if `H ≤ Equiv.Perm α` is primitive on `α` with `8 < Fintype.card α`, `1 ≤ k`,
`4 * k ≤ Fintype.card α`, and `H.index < (Fintype.card α).choose k`, then
`alternatingGroup α ≤ H`.
-/

namespace Papers.lipics_icalp_2026_187

public section

private lemma natCard_orbit_mul_stabilizer (G : Type*) {α : Type*} [Group G] [MulAction G α]
    (x : α) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x),
    Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)]

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  let e : { x : α // x ≠ a } ≃ { x : α // x ∉ ({a} : Finset α) } :=
    Equiv.subtypeEquivRight (by simp)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton]

private lemma surjective_of_injective_of_card_eq {A B : Type*} [Finite A] [Finite B]
    {f : A → B} (hf : Function.Injective f) (hcard : Nat.card A = Nat.card B) :
    Function.Surjective f := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  exact ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, by simpa [Nat.card_eq_fintype_card] using hcard⟩).2

private lemma not_primitive_thirteen {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 13) {H : Subgroup (Equiv.Perm α)}
    (hprim : MulAction.IsPreprimitive H α) (hnoalt : ¬ alternatingGroup α ≤ H)
    (hidx : H.index = 210) : False := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcardH : Nat.card H = 29652480 := by
    have hlag := H.index_mul_card
    rw [hidx, Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm, hcard] at hlag
    have h13 : Nat.factorial 13 = 210 * 29652480 := by decide
    omega
  obtain ⟨gH, hgH_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) 11 (by rw [hcardH]; decide)
  let g : Equiv.Perm α := gH.1
  have hg_ord : orderOf g = 11 :=
    (orderOf_injective H.subtype Subtype.val_injective gH).trans hgH_ord
  obtain ⟨hg_cyc, hg_supp⟩ := pCycle_of_orderOf_eq_prime (by decide) (by omega) hg_ord
  let P_H : Subgroup H := Subgroup.zpowers gH
  have hcard_PH : Nat.card P_H = 11 ^ 1 := by rw [Nat.card_zpowers, hgH_ord, pow_one]
  have hmod := Sylow.card_normalizer_modEq_card (p := 11) (n := 1) hcard_PH
  rw [hcardH] at hmod
  let N_Sym := Subgroup.normalizer (Subgroup.zpowers g : Set (Equiv.Perm α))
  let N_H := Subgroup.normalizer (P_H : Set H)
  have hNSym_dvd : Nat.card N_Sym ∣ 220 := by
    have h := card_normalizer_pCycle_dvd (by decide : Nat.Prime 11) hg_cyc hg_supp
    rw [hcard] at h; simpa [Nat.factorial] using h
  let ι : N_H →* N_Sym := normalizerZpowersHom H.subtype gH
  have hι_inj : Function.Injective ι :=
    normalizerZpowersHom_injective H.subtype Subtype.val_injective gH
  have hNH_dvd_NSym : Nat.card N_H ∣ Nat.card N_Sym := card_dvd_of_injective_hom ι hι_inj
  have hNH_dvd_220 : Nat.card N_H ∣ 220 := hNH_dvd_NSym.trans hNSym_dvd
  have hNH_eq : Nat.card N_H = 220 := by
    have hmod' : Nat.card N_H % 121 = 99 := by
      have : 29652480 % 121 = 99 := by decide
      change Nat.card N_H % 11 ^ 2 = 29652480 % 11 ^ 2 at hmod
      simpa [this] using hmod
    have hle : Nat.card N_H ≤ 220 := Nat.le_of_dvd (by norm_num) hNH_dvd_220
    have hcases : Nat.card N_H = 99 ∨ Nat.card N_H = 220 := by omega
    rcases hcases with h99 | h220
    · rw [h99] at hNH_dvd_220; exact absurd hNH_dvd_220 (by decide)
    · exact h220
  have hNSym_eq : Nat.card N_Sym = 220 := by
    have hle1 : 220 ≤ Nat.card N_Sym := hNH_eq ▸ Nat.le_of_dvd Nat.card_pos hNH_dvd_NSym
    have hle2 : Nat.card N_Sym ≤ 220 := Nat.le_of_dvd (by norm_num) hNSym_dvd
    omega
  have hNSym_le_H : N_Sym ≤ H := by
    have hsurj : Function.Surjective ι :=
      surjective_of_injective_of_card_eq hι_inj (hNH_eq.trans hNSym_eq.symm)
    intro τ hτ
    obtain ⟨σ, hσ⟩ := hsurj ⟨τ, hτ⟩
    have hval : (ι σ).1 = τ := congrArg Subtype.val hσ
    change σ.1.1 = τ at hval
    rw [← hval]; exact σ.1.2
  have hcompl_card : g.supportᶜ.card = 2 := by rw [Finset.card_compl, hcard, hg_supp]
  rcases Finset.card_eq_two.1 hcompl_card with ⟨a, b, hab, hcompl_eq⟩
  have ha : a ∉ g.support := Finset.mem_compl.1 (by rw [hcompl_eq]; simp)
  have hb : b ∉ g.support := Finset.mem_compl.1 (by rw [hcompl_eq]; simp)
  have hcomm : Equiv.swap a b * g = g * Equiv.swap a b := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hga : g a = a := by rwa [Equiv.Perm.mem_support, not_not] at ha
    have hgb : g b = b := by rwa [Equiv.Perm.mem_support, not_not] at hb
    by_cases hxa : x = a
    · subst hxa; rw [hga, Equiv.swap_apply_left, hgb]
    · by_cases hxb : x = b
      · subst hxb; rw [hgb, Equiv.swap_apply_right, hga]
      · have hgx_a : g x ≠ a := fun h => hxa (g.injective (h.trans hga.symm))
        have hgx_b : g x ≠ b := fun h => hxb (g.injective (h.trans hgb.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hgx_a hgx_b]
  have hswap_mem : Equiv.swap a b ∈ N_Sym := by
    intro x
    have hpow_comm : ∀ k : ℤ, Equiv.swap a b * g ^ k * (Equiv.swap a b)⁻¹ = g ^ k := fun k => by
      rw [← conj_zpow, show Equiv.swap a b * g * (Equiv.swap a b)⁻¹ = g by rw [hcomm]; group]
    constructor
    · intro hx; rcases Subgroup.mem_zpowers_iff.1 hx with ⟨k, rfl⟩
      rw [hpow_comm]; exact Subgroup.zpow_mem_zpowers g k
    · intro hx; rcases Subgroup.mem_zpowers_iff.1 hx with ⟨k, hk⟩
      have hx_eq : x = (Equiv.swap a b)⁻¹ * g ^ k * Equiv.swap a b := by rw [hk]; group
      rw [hx_eq, Equiv.swap_inv, show Equiv.swap a b * g ^ k * Equiv.swap a b =
        Equiv.swap a b * g ^ k * (Equiv.swap a b)⁻¹ by simp, hpow_comm]
      exact Subgroup.zpow_mem_zpowers g k
  have halt : alternatingGroup α ≤ H :=
    TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim (by decide : Nat.Prime 2)
      (by rw [Nat.card_eq_fintype_card, hcard]; norm_num) (Equiv.Perm.isCycle_swap hab)
      (by rw [Equiv.Perm.support_swap hab]; simp [hab]) (hNSym_le_H hswap_mem)
  exact hnoalt halt

private lemma not_primitive_twelve {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 12) {H : Subgroup (Equiv.Perm α)}
    (hprim : MulAction.IsPreprimitive H α) (hidx : H.index = 210) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcardH : Nat.card H = 2280960 := by
    have hlag := H.index_mul_card
    rw [hidx, Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm, hcard] at hlag
    have h12 : Nat.factorial 12 = 210 * 2280960 := by decide
    omega
  obtain ⟨gH, hgH_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) 11 (by rw [hcardH]; decide)
  let g : Equiv.Perm α := gH.1
  have hg_ord : orderOf g = 11 :=
    (orderOf_injective H.subtype Subtype.val_injective gH).trans hgH_ord
  obtain ⟨hg_cyc, hg_supp⟩ := pCycle_of_orderOf_eq_prime (by decide) (by omega) hg_ord
  let P_H : Subgroup H := Subgroup.zpowers gH
  have hcard_PH : Nat.card P_H = 11 ^ 1 := by rw [Nat.card_zpowers, hgH_ord, pow_one]
  have hmod := Sylow.card_normalizer_modEq_card (p := 11) (n := 1) hcard_PH
  rw [hcardH] at hmod
  let N_Sym := Subgroup.normalizer (Subgroup.zpowers g : Set (Equiv.Perm α))
  let N_H := Subgroup.normalizer (P_H : Set H)
  have hNSym_dvd : Nat.card N_Sym ∣ 110 := by
    have h := card_normalizer_pCycle_dvd (by decide : Nat.Prime 11) hg_cyc hg_supp
    rw [hcard] at h; simpa [Nat.factorial] using h
  let ι : N_H →* N_Sym := normalizerZpowersHom H.subtype gH
  have hι_inj : Function.Injective ι :=
    normalizerZpowersHom_injective H.subtype Subtype.val_injective gH
  have hNH_dvd_NSym : Nat.card N_H ∣ Nat.card N_Sym := card_dvd_of_injective_hom ι hι_inj
  have hNH_dvd_110 : Nat.card N_H ∣ 110 := hNH_dvd_NSym.trans hNSym_dvd
  have hNH_eq : Nat.card N_H = 110 := by
    have hmod' : Nat.card N_H % 121 = 110 := by
      have : 2280960 % 121 = 110 := by decide
      change Nat.card N_H % 11 ^ 2 = 2280960 % 11 ^ 2 at hmod
      simpa [this] using hmod
    have hle : Nat.card N_H ≤ 110 := Nat.le_of_dvd (by norm_num) hNH_dvd_110
    omega
  have hNSym_eq : Nat.card N_Sym = 110 := by
    have hle1 : 110 ≤ Nat.card N_Sym := hNH_eq ▸ Nat.le_of_dvd Nat.card_pos hNH_dvd_NSym
    have hle2 : Nat.card N_Sym ≤ 110 := Nat.le_of_dvd (by norm_num) hNSym_dvd
    omega
  have hNSym_le_H : N_Sym ≤ H := by
    have hsurj : Function.Surjective ι :=
      surjective_of_injective_of_card_eq hι_inj (hNH_eq.trans hNSym_eq.symm)
    intro τ hτ
    obtain ⟨σ, hσ⟩ := hsurj ⟨τ, hτ⟩
    have hval : (ι σ).1 = τ := congrArg Subtype.val hσ
    change σ.1.1 = τ at hval
    rw [← hval]; exact σ.1.2
  have hcompl_card : g.supportᶜ.card = 1 := by rw [Finset.card_compl, hcard, hg_supp]
  rcases Finset.card_eq_one.1 hcompl_card with ⟨a₀, ha₀_eq⟩
  have ha₀ : a₀ ∉ g.support := Finset.mem_compl.1 (ha₀_eq ▸ Finset.mem_singleton_self a₀)
  obtain ⟨x₀, hx₀⟩ : g.support.Nonempty := by rw [← Finset.card_pos, hg_supp]; norm_num
  let u2 : (ZMod 11)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let h : Equiv.Perm α := cycleAffine hg_cyc hg_supp x₀ hx₀ u2
  have hh_mem_H : h ∈ H := hNSym_le_H (cycleAffine_mem_normalizer hg_cyc hg_supp x₀ hx₀ u2)
  have hh_fix : h a₀ = a₀ := cycleAffine_apply_not_mem hg_cyc hg_supp x₀ hx₀ u2 ha₀
  have hh_ord : orderOf h = 10 := by
    rw [cycleAffine_orderOf]
    have hpow : ∀ k : ℕ, (u2 ^ k).val = (2 : ZMod 11) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Units.val_mul, ih, pow_succ']
        have hu2v : u2.val = (2 : ZMod 11) := by change ((2 : ℕ) : ZMod 11) = 2; norm_num
        rw [hu2v]
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨Units.ext (by rw [hpow]; decide), fun m hm hpos => ?_⟩
    intro heq
    have hv := congrArg Units.val heq
    rw [hpow, Units.val_one] at hv
    interval_cases m <;> exact absurd hv (by decide)
  let H₀ : Subgroup H := MulAction.stabilizer H a₀
  have hcard_H₀ : Nat.card H₀ = 190080 := by
    have htrans : MulAction.IsPretransitive H α := hprim.toIsPretransitive
    have horb := natCard_orbit_mul_stabilizer H a₀
    have horb_eq : Nat.card (MulAction.orbit H a₀) = 12 := by
      rw [MulAction.orbit_eq_univ H a₀, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, hcard]
    rw [horb_eq, hcardH] at horb; change 12 * Nat.card H₀ = 2280960 at horb; omega
  let β := { x : α // x ≠ a₀ }
  have hβ_card : Fintype.card β = 11 := by rw [card_subtype_ne, hcard]
  let res : H₀ →* Equiv.Perm β :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ.1.1 x.1, fun hm => x.2 (σ.1.1.injective (hm.trans σ.2.symm))⟩
          invFun := fun x => ⟨σ.1.1⁻¹ x.1, fun hm => x.2 (by
            have h1 := congrArg σ.1.1 hm
            have hmul : σ.1.1 (σ.1.1⁻¹ x.1) = x.1 := by
              change (σ.1.1 * σ.1.1⁻¹) x.1 = x.1; rw [mul_inv_cancel, Equiv.Perm.one_apply]
            rw [hmul] at h1; exact h1.trans σ.2)⟩
          left_inv := fun _ => Subtype.ext (by simp)
          right_inv := fun _ => Subtype.ext (by simp) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hres_inj : Function.Injective res := by
    intro σ τ hst
    apply Subtype.ext; apply Subtype.ext; ext x
    by_cases hx : x = a₀
    · subst hx; exact σ.2.trans τ.2.symm
    · exact congrArg Subtype.val (Equiv.Perm.ext_iff.1 hst ⟨x, hx⟩)
  let h₀ : H₀ := ⟨⟨h, hh_mem_H⟩, hh_fix⟩
  let q₀ : H₀ := h₀ ^ 2
  have hq₀_ord : orderOf q₀ = 5 := by
    have hh₀_ord : orderOf h₀ = 10 := by
      have h1 := orderOf_injective (H.subtype.comp H₀.subtype)
        (Subtype.val_injective.comp Subtype.val_injective) h₀
      exact h1.symm.trans hh_ord
    rw [show q₀ = h₀ ^ 2 from rfl, orderOf_pow, hh₀_ord]; decide
  let Q₀ : Subgroup H₀ := Subgroup.zpowers q₀
  have hcard_Q₀ : Nat.card Q₀ = 5 ^ 1 := by rw [Nat.card_zpowers, hq₀_ord, pow_one]
  have hmod5 := Sylow.card_normalizer_modEq_card (p := 5) (n := 1) hcard_Q₀
  rw [hcard_H₀] at hmod5
  let qβ : Equiv.Perm β := res q₀
  have hqβ_ord : orderOf qβ = 5 := (orderOf_injective res hres_inj q₀).trans hq₀_ord
  have hx1_ne : (g ^ (1 : ZMod 11).val) x₀ ≠ a₀ := fun heq =>
    ha₀ (heq ▸ (cycleEquiv hg_cyc hg_supp x₀ hx₀ 1).2)
  have hx2_ne : (g ^ (2 : ZMod 11).val) x₀ ≠ a₀ := fun heq =>
    ha₀ (heq ▸ (cycleEquiv hg_cyc hg_supp x₀ hx₀ 2).2)
  let x₁ : β := ⟨(g ^ (1 : ZMod 11).val) x₀, hx1_ne⟩
  let x₂ : β := ⟨(g ^ (2 : ZMod 11).val) x₀, hx2_ne⟩
  have hqβ_pow : ∀ (k : ℕ) (i : ZMod 11) (hne : (g ^ i.val) x₀ ≠ a₀),
      ((qβ ^ k) ⟨(g ^ i.val) x₀, hne⟩).1 = (g ^ ((4 : ZMod 11) ^ k * i).val) x₀ := by
    intro k
    induction k with
    | zero => intro i hne; simp
    | succ k ih =>
      intro i hne
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hstep : ∀ (j : ZMod 11) (hj : (g ^ j.val) x₀ ≠ a₀),
          (qβ ⟨(g ^ j.val) x₀, hj⟩).1 = (g ^ ((4 : ZMod 11) * j).val) x₀ := by
        intro j hj
        change (h ^ 2) ((g ^ j.val) x₀) = _
        rw [pow_two, Equiv.Perm.mul_apply, cycleAffine_apply_mem, cycleAffine_apply_mem]
        have hu2v : u2.val = (2 : ZMod 11) := rfl
        rw [hu2v, show (2 : ZMod 11) * ((2 : ZMod 11) * j) = (4 : ZMod 11) * j by ring]
      have hprev_ne : (g ^ ((4 : ZMod 11) ^ k * i).val) x₀ ≠ a₀ := by
        rw [← ih i hne]; exact ((qβ ^ k) ⟨(g ^ i.val) x₀, hne⟩).2
      have hprev : (qβ ^ k) ⟨(g ^ i.val) x₀, hne⟩ =
          ⟨(g ^ ((4 : ZMod 11) ^ k * i).val) x₀, hprev_ne⟩ := Subtype.ext (ih i hne)
      rw [hprev, hstep]
      congr 2; rw [pow_succ', mul_assoc]
  have hx₁_supp : x₁ ∈ qβ.support := by
    rw [Equiv.Perm.mem_support]; intro hfix
    have h1 := congrArg Subtype.val hfix
    have h2 := hqβ_pow 1 1 hx1_ne; rw [pow_one] at h2; rw [h2] at h1
    let e := cycleEquiv hg_cyc hg_supp x₀ hx₀
    have h41 : (4 : ZMod 11) * 1 = 1 := e.injective (Subtype.ext (by
      rw [cycleEquiv_apply_val, cycleEquiv_apply_val]; exact h1))
    exact (by decide : (4 : ZMod 11) * 1 ≠ 1) h41
  have hx₂_supp : x₂ ∈ qβ.support := by
    rw [Equiv.Perm.mem_support]; intro hfix
    have h1 := congrArg Subtype.val hfix
    have h2 := hqβ_pow 1 2 hx2_ne; rw [pow_one] at h2; rw [h2] at h1
    let e := cycleEquiv hg_cyc hg_supp x₀ hx₀
    have h42 : (4 : ZMod 11) * 2 = 2 := e.injective (Subtype.ext (by
      rw [cycleEquiv_apply_val, cycleEquiv_apply_val]; exact h1))
    exact (by decide : (4 : ZMod 11) * 2 ≠ 2) h42
  have hdisj_orb : ∀ i : ZMod 5, (qβ ^ i.val) x₁ ≠ x₂ := by
    intro i heq
    have h1 := congrArg Subtype.val heq
    rw [hqβ_pow i.val 1 hx1_ne] at h1
    let e := cycleEquiv hg_cyc hg_supp x₀ hx₀
    have heq' : (4 : ZMod 11) ^ i.val * 1 = 2 := e.injective (Subtype.ext (by
      rw [cycleEquiv_apply_val, cycleEquiv_apply_val]; exact h1))
    have hbad : ∀ i : ZMod 5, (4 : ZMod 11) ^ i.val * 1 ≠ 2 := by decide
    exact hbad i heq'
  have hNβ_dvd : Nat.card (Subgroup.normalizer (Subgroup.zpowers qβ : Set (Equiv.Perm β))) ∣ 200 :=
    card_normalizer_doubleFiveCycle_dvd hβ_card hqβ_ord x₁ x₂ hx₁_supp hx₂_supp hdisj_orb
  let N₀ := Subgroup.normalizer (Q₀ : Set H₀)
  have hN₀_dvd_200 : Nat.card N₀ ∣ 200 :=
    (card_dvd_of_injective_hom (normalizerZpowersHom res q₀)
      (normalizerZpowersHom_injective res hres_inj q₀)).trans hNβ_dvd
  have hN₀_dvd_H₀ : Nat.card N₀ ∣ 190080 := hcard_H₀ ▸ Subgroup.card_subgroup_dvd_card N₀
  have hN₀_dvd_40 : Nat.card N₀ ∣ 40 := by
    have := Nat.dvd_gcd hN₀_dvd_H₀ hN₀_dvd_200
    simpa [show Nat.gcd 190080 200 = 40 by decide] using this
  have hh₀_mem_N₀ : h₀ ∈ N₀ := by
    intro x
    have hcomm : h₀ * q₀ * h₀⁻¹ = q₀ := by change h₀ * (h₀ ^ 2) * h₀⁻¹ = h₀ ^ 2; group
    constructor
    · intro hx; rcases Subgroup.mem_zpowers_iff.1 hx with ⟨k, rfl⟩
      rw [← conj_zpow, hcomm]; exact Subgroup.zpow_mem_zpowers q₀ k
    · intro hx; rcases Subgroup.mem_zpowers_iff.1 hx with ⟨k, hk⟩
      have hx_eq : x = h₀⁻¹ * q₀ ^ k * h₀ := by rw [hk]; group
      have hcomm_inv : h₀⁻¹ * q₀ * h₀ = q₀ := by change h₀⁻¹ * (h₀ ^ 2) * h₀ = h₀ ^ 2; group
      have hinv : h₀⁻¹ * q₀ ^ k * h₀ = (h₀⁻¹ * q₀ * h₀) ^ k := by
        simpa using (conj_zpow (a := h₀⁻¹) (b := q₀) (i := k)).symm
      rw [hx_eq, hinv, hcomm_inv]; exact Subgroup.zpow_mem_zpowers q₀ k
  have h10_dvd : 10 ∣ Nat.card N₀ := by
    have hh₀_ord : orderOf (⟨h₀, hh₀_mem_N₀⟩ : N₀) = 10 := by
      have h1 := orderOf_injective ((H.subtype.comp H₀.subtype).comp N₀.subtype)
        ((Subtype.val_injective.comp Subtype.val_injective).comp Subtype.val_injective)
        ⟨h₀, hh₀_mem_N₀⟩
      exact h1.symm.trans hh_ord
    rw [← hh₀_ord]
    exact orderOf_dvd_natCard _
  have hmod' : Nat.card N₀ % 25 = 5 := by
    have : 190080 % 25 = 5 := by decide
    change Nat.card N₀ % 5 ^ 2 = 190080 % 5 ^ 2 at hmod5
    simpa [this] using hmod5
  have hle40 : Nat.card N₀ ≤ 40 := Nat.le_of_dvd (by norm_num) hN₀_dvd_40
  rcases h10_dvd with ⟨t, ht⟩
  have h30 : Nat.card N₀ = 30 := by omega
  rw [h30] at hN₀_dvd_40
  exact absurd hN₀_dvd_40 (by decide)

/-- Helper: a nontrivial normal subgroup of a primitive group is transitive. -/
private lemma isPretransitive_of_normal_of_isPreprimitive {α : Type*}
    {H : Subgroup (Equiv.Perm α)} (hprim : MulAction.IsPreprimitive H α)
    {K : Subgroup (Equiv.Perm α)} (hKH : K ≤ H) (hnorm : (K.subgroupOf H).Normal)
    (hne : K ≠ ⊥) : MulAction.IsPretransitive K α := by
  have hne_exists : ∃ σ ∈ K, σ ≠ 1 := by
    by_contra hall; push Not at hall
    apply hne; ext σ; simp only [Subgroup.mem_bot]
    exact ⟨hall σ, fun h => h ▸ K.one_mem⟩
  obtain ⟨σ, hσK, hσ1⟩ := hne_exists
  have hmove : ∃ a : α, σ a ≠ a := by
    by_contra hall; push Not at hall
    exact hσ1 (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hmove
  let B : Set α := MulAction.orbit K a
  have hB_block : MulAction.IsBlock H B := by
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
    intro g ⟨y, hy1, hy2⟩
    rcases hy1 with ⟨x, hx, rfl⟩
    rcases hx with ⟨k₁, rfl⟩
    rcases hy2 with ⟨k₂, hk₂⟩
    ext z
    constructor
    · rintro ⟨w, ⟨k₃, rfl⟩, rfl⟩
      have hconj : g.1 * (k₃.1 * k₁.1⁻¹) * g.1⁻¹ ∈ K := by
        have hmem : (⟨k₃.1 * k₁.1⁻¹, hKH (K.mul_mem k₃.2 (K.inv_mem k₁.2))⟩ : H) ∈ K.subgroupOf H :=
          K.mul_mem k₃.2 (K.inv_mem k₁.2)
        exact hnorm.conj_mem _ hmem g
      refine ⟨⟨(g.1 * (k₃.1 * k₁.1⁻¹) * g.1⁻¹) * k₂.1, K.mul_mem hconj k₂.2⟩, ?_⟩
      change (g.1 * (k₃.1 * k₁.1⁻¹) * g.1⁻¹ * k₂.1) a = g.1 (k₃.1 a)
      have hk₂' : k₂.1 a = g.1 (k₁.1 a) := hk₂
      simp [Equiv.Perm.mul_apply, hk₂']
    · rintro ⟨k₃, rfl⟩
      have hconj : g.1⁻¹ * (k₃.1 * k₂.1⁻¹) * g.1 ∈ K := by
        have hmem : (⟨k₃.1 * k₂.1⁻¹, hKH (K.mul_mem k₃.2 (K.inv_mem k₂.2))⟩ : H) ∈ K.subgroupOf H :=
          K.mul_mem k₃.2 (K.inv_mem k₂.2)
        have hc := hnorm.conj_mem _ hmem g⁻¹
        exact Subgroup.mem_subgroupOf.1 (by simpa [mul_assoc] using hc)
      refine ⟨(g.1⁻¹ * (k₃.1 * k₂.1⁻¹) * g.1 * k₁.1) a,
        ⟨⟨(g.1⁻¹ * (k₃.1 * k₂.1⁻¹) * g.1) * k₁.1, K.mul_mem hconj k₁.2⟩, rfl⟩, ?_⟩
      change g.1 ((g.1⁻¹ * (k₃.1 * k₂.1⁻¹) * g.1 * k₁.1) a) = k₃.1 a
      have hk₂' : k₂.1 a = g.1 (k₁.1 a) := hk₂
      simp [Equiv.Perm.mul_apply, ← hk₂']
  have htriv := hprim.isTrivialBlock_of_isBlock hB_block
  have hnot_sub : ¬ B.Subsingleton := by
    intro hsub
    exact ha (hsub ⟨⟨σ, hσK⟩, rfl⟩ (MulAction.mem_orbit_self a))
  have hB_univ : B = Set.univ := htriv.resolve_left hnot_sub
  refine ⟨fun x y => ?_⟩
  rcases (hB_univ ▸ Set.mem_univ x : x ∈ B) with ⟨k₁, rfl⟩
  rcases (hB_univ ▸ Set.mem_univ y : y ∈ B) with ⟨k₂, rfl⟩
  exact ⟨k₂ * k₁⁻¹, by simp [mul_smul]⟩

/-- Helper: cardinality of pointwise stabilizer of `S` inside `alternatingGroup α` divides
`(|α| - |S|)! / 2` (when `|α| - |S| ≥ 2`). -/
private lemma card_le_alt_compl_dvd {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} (hG_alt : G ≤ alternatingGroup α) {S : Finset α}
    (hG_fix : G ≤ pointwiseStab S) (h2 : 2 ≤ Fintype.card α - S.card) :
    Nat.card G ∣ Nat.factorial (Fintype.card α - S.card) / 2 := by
  let β := { x : α // x ∉ S }
  have hβ_card : Fintype.card β = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  let res : G →* alternatingGroup β :=
    { toFun := fun σ =>
        let p : Equiv.Perm β :=
          { toFun := fun x => ⟨σ.1 x.1, fun hm => x.2 (by
              have hfix := hG_fix σ.2 (σ.1 x.1) hm
              exact (σ.1.injective hfix) ▸ hm)⟩
            invFun := fun x => ⟨σ.1⁻¹ x.1, fun hm => x.2 (by
              have hfix := hG_fix σ.2 (σ.1⁻¹ x.1) hm
              have hmul : σ.1 (σ.1⁻¹ x.1) = x.1 := by
                change (σ.1 * σ.1⁻¹) x.1 = x.1; rw [mul_inv_cancel, Equiv.Perm.one_apply]
              rw [← hmul, hfix]; exact hm)⟩
            left_inv := fun _ => Subtype.ext (by simp)
            right_inv := fun _ => Subtype.ext (by simp) }
        ⟨p, by
          rw [Equiv.Perm.mem_alternatingGroup]
          have hof : Equiv.Perm.ofSubtype p = σ.1 := by
            ext x
            by_cases hx : x ∉ S
            · exact Equiv.Perm.ofSubtype_apply_of_mem p hx
            · push Not at hx
              rw [Equiv.Perm.ofSubtype_apply_of_not_mem p (not_not.2 hx)]
              exact (hG_fix σ.2 x hx).symm
          rw [← Equiv.Perm.sign_ofSubtype p, hof]
          exact Equiv.Perm.mem_alternatingGroup.1 (hG_alt σ.2)⟩
      map_one' := Subtype.ext (by ext x; rfl)
      map_mul' := fun _ _ => Subtype.ext (by ext x; rfl) }
  have hres_inj : Function.Injective res := by
    intro σ τ hst
    apply Subtype.ext; ext x
    by_cases hx : x ∈ S
    · exact (hG_fix σ.2 x hx).trans (hG_fix τ.2 x hx).symm
    · exact congrArg Subtype.val (Equiv.Perm.ext_iff.1 (congrArg Subtype.val hst) ⟨x, hx⟩)
  have hdvd := card_dvd_of_injective_hom res hres_inj
  have halt_card : Nat.card (alternatingGroup β) = Nat.factorial (Fintype.card α - S.card) / 2 := by
    have h2 := (alternatingGroup β).index_mul_card
    rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card (α := Equiv.Perm β),
      Fintype.card_perm, hβ_card] at h2
    exact Nat.eq_div_of_mul_eq_right two_ne_zero h2
  rwa [halt_card] at hdvd

private lemma not_primitive_nine {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 9) {H : Subgroup (Equiv.Perm α)}
    (hprim : MulAction.IsPreprimitive H α) (hnoalt : ¬ alternatingGroup α ≤ H)
    (hidx : H.index = 30) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcardH : Nat.card H = 12096 := by
    have hlag := H.index_mul_card
    rw [hidx, Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm, hcard] at hlag
    have h9 : Nat.factorial 9 = 30 * 12096 := by decide
    omega
  -- Step 1: Prove H ≤ alternatingGroup α
  have hH_alt : H ≤ alternatingGroup α := by
    by_contra hnot_alt
    let K : Subgroup (Equiv.Perm α) := H ⊓ alternatingGroup α
    have hK_le_H : K ≤ H := inf_le_left
    have hK_norm : (K.subgroupOf H).Normal := by
      constructor
      intro n hn g
      refine ⟨H.mul_mem (H.mul_mem g.2 hn.1) (H.inv_mem g.2), ?_⟩
      have hsign : Equiv.Perm.sign (g.1 * n.1 * g.1⁻¹) = Equiv.Perm.sign n.1 := by
        rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
      change g.1 * n.1 * g.1⁻¹ ∈ alternatingGroup α
      rw [Equiv.Perm.mem_alternatingGroup, hsign]
      exact Equiv.Perm.mem_alternatingGroup.1 hn.2
    have hcard_K : Nat.card K = 6048 := by
      let sgn : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
      have hker : sgn.ker = K.subgroupOf H := by
        ext σ
        simp only [sgn, K, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
          Subgroup.coe_subtype, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
          Equiv.Perm.mem_alternatingGroup]
        exact ⟨fun h => ⟨σ.2, h⟩, fun h => h.2⟩
      have hsurj : Function.Surjective sgn := by
        intro z
        have hex : ∃ σ ∈ H, Equiv.Perm.sign σ = -1 := by
          by_contra hall; push Not at hall
          apply hnot_alt
          intro σ hσ
          rw [Equiv.Perm.mem_alternatingGroup]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
          · exact h1
          · exact absurd hm1 (hall σ hσ)
        obtain ⟨σ, hσH, hσm1⟩ := hex
        rcases Int.units_eq_one_or z with rfl | rfl
        · exact ⟨1, map_one sgn⟩
        · exact ⟨⟨σ, hσH⟩, hσm1⟩
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sgn.ker
      have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective sgn hsurj).toEquiv
      have h2_card : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      have hker_card : Nat.card sgn.ker = Nat.card K := by
        rw [hker]
        exact Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h2, h2_card, hker_card, hcardH] at h1; omega
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot; rw [hbot, Subgroup.card_bot] at hcard_K; omega
    have hK_trans : MulAction.IsPretransitive K α :=
      isPretransitive_of_normal_of_isPreprimitive hprim hK_le_H hK_norm hK_ne_bot
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    let Ka : Subgroup K := MulAction.stabilizer K a
    have hcard_Ka : Nat.card Ka = 672 := by
      have horb := natCard_orbit_mul_stabilizer K a
      have horb_eq : Nat.card (MulAction.orbit K a) = 9 := by
        rw [MulAction.orbit_eq_univ K a, Nat.card_coe_set_eq, Set.ncard_univ,
          Nat.card_eq_fintype_card, hcard]
      rw [horb_eq, hcard_K] at horb; change 9 * Nat.card Ka = 6048 at horb; omega
    let β := { x : α // x ≠ a }
    have hβ_card : Fintype.card β = 8 := by rw [card_subtype_ne, hcard]
    let res : Ka →* Equiv.Perm β :=
      { toFun := fun σ =>
          { toFun := fun x => ⟨σ.1.1 x.1, fun hm => x.2 (σ.1.1.injective (hm.trans σ.2.symm))⟩
            invFun := fun x => ⟨σ.1.1⁻¹ x.1, fun hm => x.2 (by
              have h1 := congrArg σ.1.1 hm
              have hmul : σ.1.1 (σ.1.1⁻¹ x.1) = x.1 := by
                change (σ.1.1 * σ.1.1⁻¹) x.1 = x.1; rw [mul_inv_cancel, Equiv.Perm.one_apply]
              rw [hmul] at h1; exact h1.trans σ.2)⟩
            left_inv := fun _ => Subtype.ext (by simp)
            right_inv := fun _ => Subtype.ext (by simp) }
        map_one' := by ext x; rfl
        map_mul' := fun _ _ => by ext x; rfl }
    have hres_inj : Function.Injective res := by
      intro σ τ hst
      apply Subtype.ext; apply Subtype.ext; ext x
      by_cases hx : x = a
      · subst hx; exact σ.2.trans τ.2.symm
      · exact congrArg Subtype.val (Equiv.Perm.ext_iff.1 hst ⟨x, hx⟩)
    have hres_even : ∀ σ : Ka, Equiv.Perm.sign (res σ) = 1 := by
      intro σ
      have hof : Equiv.Perm.ofSubtype (res σ) = σ.1.1 := by
        ext x
        by_cases hx : x ≠ a
        · exact Equiv.Perm.ofSubtype_apply_of_mem (res σ) hx
        · push Not at hx; subst hx
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem (res σ) (not_not.2 rfl)]
          exact σ.2.symm
      rw [← Equiv.Perm.sign_ofSubtype (res σ), hof]
      exact Equiv.Perm.mem_alternatingGroup.1 σ.1.2.2
    obtain ⟨g₀, hg₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := Ka) 7 (by rw [hcard_Ka]; decide)
    let gβ : Equiv.Perm β := res g₀
    have hgβ_ord : orderOf gβ = 7 := (orderOf_injective res hres_inj g₀).trans hg₀_ord
    obtain ⟨hgβ_cyc, hgβ_supp⟩ := pCycle_of_orderOf_eq_prime (by decide) (by omega) hgβ_ord
    let Nβ := Subgroup.normalizer (Subgroup.zpowers gβ : Set (Equiv.Perm β))
    have hNβ_dvd : Nat.card Nβ ∣ 42 := by
      have h := card_normalizer_pCycle_dvd (by decide : Nat.Prime 7) hgβ_cyc hgβ_supp
      rw [hβ_card] at h; simpa [Nat.factorial] using h
    obtain ⟨x₀, hx₀⟩ : gβ.support.Nonempty := by rw [← Finset.card_pos, hgβ_supp]; norm_num
    let u3 : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
    let oddEl : Equiv.Perm β := cycleAffine hgβ_cyc hgβ_supp x₀ hx₀ u3
    have hodd_mem : oddEl ∈ Nβ := cycleAffine_mem_normalizer hgβ_cyc hgβ_supp x₀ hx₀ u3
    have hodd_sign : Equiv.Perm.sign oddEl = -1 := by
      rw [cycleAffine_sign]; exact sign_mulUnitPerm_three_seven u3 rfl
    let sgnN : Nβ →* ℤˣ := Equiv.Perm.sign.comp Nβ.subtype
    have hsgnN_surj : Function.Surjective sgnN := by
      intro z
      rcases Int.units_eq_one_or z with rfl | rfl
      · exact ⟨1, map_one sgnN⟩
      · exact ⟨⟨oddEl, hodd_mem⟩, hodd_sign⟩
    have hkerN_dvd : Nat.card sgnN.ker ∣ 21 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sgnN.ker
      have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective sgnN hsgnN_surj).toEquiv
      have h2_card : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      rw [h2, h2_card] at h1
      rcases hNβ_dvd with ⟨t, ht⟩
      rw [h1, mul_assoc] at ht
      exact ⟨t, Nat.mul_left_cancel (by norm_num : 0 < 2) ht⟩
    let P₀ : Subgroup Ka := Subgroup.zpowers g₀
    have hcard_P₀ : Nat.card P₀ = 7 ^ 1 := by rw [Nat.card_zpowers, hg₀_ord, pow_one]
    have hmod7 := Sylow.card_normalizer_modEq_card (p := 7) (n := 1) hcard_P₀
    rw [hcard_Ka] at hmod7
    let NKa := Subgroup.normalizer (P₀ : Set Ka)
    let j : NKa →* sgnN.ker :=
      { toFun := fun σ => ⟨normalizerZpowersHom res g₀ σ, by
          change Equiv.Perm.sign (normalizerZpowersHom res g₀ σ).1 = 1
          rw [normalizerZpowersHom_coe]; exact hres_even σ.1⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
    have hj_inj : Function.Injective j := fun _ _ h =>
      normalizerZpowersHom_injective res hres_inj g₀ (congrArg Subtype.val h)
    have hNKa_dvd_21 : Nat.card NKa ∣ 21 := (card_dvd_of_injective_hom j hj_inj).trans hkerN_dvd
    have hmod' : Nat.card NKa % 49 = 35 := by
      have : 672 % 49 = 35 := by decide
      change Nat.card NKa % 7 ^ 2 = 672 % 7 ^ 2 at hmod7
      simpa [this] using hmod7
    have hle21 : Nat.card NKa ≤ 21 := Nat.le_of_dvd (by norm_num) hNKa_dvd_21
    omega
  -- Step 2: For every 4-subset F of α, |H ⊓ pointwiseStab F| = 4!
  have hstab1 : ∀ a : α, Nat.card (H ⊓ pointwiseStab ({a} : Finset α) : Subgroup (Equiv.Perm α)) =
    1344 := by
    intro a
    have htrans : MulAction.IsPretransitive H α := hprim.toIsPretransitive
    have horb := natCard_orbit_mul_stabilizer H a
    have horb_eq : Nat.card (MulAction.orbit H a) = 9 := by
      rw [MulAction.orbit_eq_univ H a, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, hcard]
    have hstab_eq : Nat.card (MulAction.stabilizer H a) =
        Nat.card (H ⊓ pointwiseStab ({a} : Finset α) : Subgroup (Equiv.Perm α)) :=
      Nat.card_congr
        { toFun := fun σ => ⟨σ.1.1, σ.1.2, fun x hx => by
            rw [Finset.mem_singleton.1 hx]; exact σ.2⟩
          invFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, σ.2.2 a (Finset.mem_singleton_self a)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [horb_eq, hstab_eq, hcardH] at horb; omega
  have hstab2 : ∀ a b : α, a ≠ b →
      Nat.card (H ⊓ pointwiseStab ({a, b} : Finset α) : Subgroup (Equiv.Perm α)) = 168 := by
    intro a b hab
    let G₁ : Subgroup (Equiv.Perm α) := H ⊓ pointwiseStab ({a} : Finset α)
    have hG₁_card : Nat.card G₁ = 1344 := hstab1 a
    have hno_fix : ∀ c : α, c ≠ a → Nat.card (MulAction.orbit G₁ c) ≠ 1 := by
      intro c hca h1
      have horb := natCard_orbit_mul_stabilizer G₁ c
      rw [h1, one_mul, hG₁_card] at horb
      have hfix_ac : G₁ ≤ pointwiseStab ({a, c} : Finset α) := by
        intro σ hσ x hx
        rcases Finset.mem_insert.1 hx with hxa | hx'
        · rw [hxa]; exact hσ.2 a (Finset.mem_singleton_self a)
        · rw [Finset.mem_singleton.1 hx']
          have hmem : (⟨σ, hσ⟩ : G₁) ∈ MulAction.stabilizer G₁ c := by
            have : Nat.card (MulAction.stabilizer G₁ c) = Nat.card G₁ := by rw [horb, hG₁_card]
            have hidx1 : (MulAction.stabilizer G₁ c).index = 1 := by
              have hlag := (MulAction.stabilizer G₁ c).index_mul_card
              rw [this] at hlag; have hpos : 0 < Nat.card G₁ := Nat.card_pos; nlinarith
            rw [Subgroup.index_eq_one.1 hidx1]; trivial
          exact hmem
      have hdvd := card_le_alt_compl_dvd (inf_le_left.trans hH_alt) hfix_ac
        (by rw [hcard, Finset.card_pair hca.symm]; norm_num)
      rw [hcard, Finset.card_pair hca.symm, hG₁_card] at hdvd
      exact (by decide : ¬ 1344 ∣ Nat.factorial 7 / 2) hdvd
    obtain ⟨g₁, hg₁_ord⟩ := exists_prime_orderOf_dvd_card' (G := G₁) 7 (by rw [hG₁_card]; decide)
    have hg₁_hord : orderOf g₁.1 = 7 :=
      (orderOf_injective G₁.subtype Subtype.val_injective g₁).trans hg₁_ord
    obtain ⟨hg₁_cyc, hg₁_supp⟩ := pCycle_of_orderOf_eq_prime (by decide) (by omega) hg₁_hord
    have h7_le_orb : ∀ x ∈ g₁.1.support, 7 ≤ Nat.card (MulAction.orbit G₁ x) := by
      intro x hx
      have hsub : (g₁.1.support : Set α) ⊆ MulAction.orbit G₁ x := by
        intro y hy
        obtain ⟨k, hk⟩ :=
          hg₁_cyc.sameCycle (Equiv.Perm.mem_support.1 hx) (Equiv.Perm.mem_support.1 hy)
        exact ⟨g₁ ^ k, hk⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hg₁_supp, ← Nat.card_coe_set_eq] at hle
      exact hle
    have ha_not_supp : a ∉ g₁.1.support := by
      rw [Equiv.Perm.mem_support, not_not]; exact g₁.2.2 a (Finset.mem_singleton_self a)
    have horb_b_eq_8 : Nat.card (MulAction.orbit G₁ b) = 8 := by
      obtain ⟨x, hx⟩ : g₁.1.support.Nonempty := by rw [← Finset.card_pos, hg₁_supp]; norm_num
      have hx_ne : x ≠ a := fun h => ha_not_supp (h ▸ hx)
      have hx_le8 : Nat.card (MulAction.orbit G₁ x) ≤ 8 := by
        have hsub : MulAction.orbit G₁ x ⊆ ({a} : Set α)ᶜ := by
          rintro _ ⟨σ, rfl⟩ hmem
          rw [Set.mem_singleton_iff] at hmem
          exact hx_ne (σ.1.injective (hmem.trans (σ.2.2 a (Finset.mem_singleton_self a)).symm))
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,
          Nat.card_eq_fintype_card (α := α), hcard] at hle
        exact hle
      have hx_ge7 := h7_le_orb x hx
      have hx_eq8 : Nat.card (MulAction.orbit G₁ x) = 8 := by
        by_contra hne8
        have hx7 : Nat.card (MulAction.orbit G₁ x) = 7 := by omega
        classical
        let Sx : Finset α := Finset.univ.filter (fun y => y ∈ MulAction.orbit G₁ x)
        have hSx_card : Sx.card = 7 := by
          have : Sx.card = (MulAction.orbit G₁ x).ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [Sx]
          rw [this, ← Nat.card_coe_set_eq, hx7]
        have ha_not_Sx : a ∉ Sx := by
          simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨σ, hσ⟩
          exact hx_ne (σ.1.injective (hσ.trans (σ.2.2 a (Finset.mem_singleton_self a)).symm))
        have hcompl1 : (insert a Sx)ᶜ.card = 1 := by
          rw [Finset.card_compl, Finset.card_insert_of_notMem ha_not_Sx, hcard, hSx_card]
        rcases Finset.card_eq_one.1 hcompl1 with ⟨c, hc_eq⟩
        have hc_not : c ∉ insert a Sx := Finset.mem_compl.1 (hc_eq ▸ Finset.mem_singleton_self c)
        have hca : c ≠ a := fun h => hc_not (h ▸ Finset.mem_insert_self a Sx)
        have hc_fix : ∀ σ : G₁, σ.1 c = c := by
          intro σ
          have hσc_not : σ.1 c ∉ insert a Sx := by
            intro hm
            rcases Finset.mem_insert.1 hm with h1 | h2
            · exact hca (σ.1.injective (h1.trans (σ.2.2 a (Finset.mem_singleton_self a)).symm))
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              rcases h2 with ⟨τ, hτ⟩
              apply hc_not
              exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨σ⁻¹ * τ, by
                  have hτ' : τ.1 x = σ.1 c := hτ
                  change σ.1⁻¹ (τ.1 x) = c
                  rw [hτ']
                  change (σ.1⁻¹ * σ.1) c = c
                  rw [inv_mul_cancel, Equiv.Perm.one_apply]⟩⟩)
          exact Finset.mem_singleton.1 (hc_eq ▸ Finset.mem_compl.2 hσc_not)
        have horb_c1 : Nat.card (MulAction.orbit G₁ c) = 1 := by
          have : MulAction.orbit G₁ c = {c} := by
            ext y; constructor
            · rintro ⟨σ, rfl⟩; exact hc_fix σ
            · rintro rfl; exact MulAction.mem_orbit_self y
          rw [this, Nat.card_coe_set_eq, Set.ncard_singleton]
        exact hno_fix c hca horb_c1
      have horb_eq : MulAction.orbit G₁ x = ({a} : Set α)ᶜ := by
        apply Set.eq_of_subset_of_ncard_le
        · rintro _ ⟨σ, rfl⟩ hmem
          rw [Set.mem_singleton_iff] at hmem
          exact hx_ne (σ.1.injective (hmem.trans (σ.2.2 a (Finset.mem_singleton_self a)).symm))
        · have h1 : (MulAction.orbit G₁ x).ncard = 8 := by rw [← Nat.card_coe_set_eq]; exact hx_eq8
          have h2 : ({a} : Set α)ᶜ.ncard = 8 := by
            rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, hcard]
          omega
        · exact Set.toFinite _
      have hb_mem : b ∈ MulAction.orbit G₁ x :=
        horb_eq.symm ▸ (fun h => hab (Set.mem_singleton_iff.1 h).symm)
      rw [MulAction.orbit_eq_iff.2 hb_mem, hx_eq8]
    have horb := natCard_orbit_mul_stabilizer G₁ b
    have hstab_eq : Nat.card (MulAction.stabilizer G₁ b) =
        Nat.card (H ⊓ pointwiseStab ({a, b} : Finset α) : Subgroup (Equiv.Perm α)) :=
      Nat.card_congr
        { toFun := fun σ => ⟨σ.1.1, σ.1.2.1, fun x hx => by
            rcases Finset.mem_insert.1 hx with hxa | hx'
            · rw [hxa]; exact σ.1.2.2 a (Finset.mem_singleton_self a)
            · rw [Finset.mem_singleton.1 hx']; exact σ.2⟩
          invFun := fun σ => ⟨⟨σ.1, σ.2.1, fun x hx => by
              rw [Finset.mem_singleton.1 hx]
              exact σ.2.2 a (Finset.mem_insert_self a _)⟩,
            σ.2.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [horb_b_eq_8, hstab_eq, hG₁_card] at horb; omega
  have hstab3 : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
      Nat.card (H ⊓ pointwiseStab ({a, b, c} : Finset α) : Subgroup (Equiv.Perm α)) = 24 := by
    intro a b c hab hac hbc
    let G₂ : Subgroup (Equiv.Perm α) := H ⊓ pointwiseStab ({a, b} : Finset α)
    have hG₂_card : Nat.card G₂ = 168 := hstab2 a b hab
    obtain ⟨g₂, hg₂_ord⟩ := exists_prime_orderOf_dvd_card' (G := G₂) 7 (by rw [hG₂_card]; decide)
    have hg₂_hord : orderOf g₂.1 = 7 :=
      (orderOf_injective G₂.subtype Subtype.val_injective g₂).trans hg₂_ord
    obtain ⟨hg₂_cyc, hg₂_supp⟩ := pCycle_of_orderOf_eq_prime (by decide) (by omega) hg₂_hord
    have hsupp_sub : g₂.1.support ⊆ ({a, b} : Finset α)ᶜ := by
      intro x hx; rw [Finset.mem_compl]; intro hmem
      exact (Equiv.Perm.mem_support.1 hx) (g₂.2.2 x hmem)
    have hsupp_eq : g₂.1.support = ({a, b} : Finset α)ᶜ := by
      apply Finset.eq_of_subset_of_card_le hsupp_sub
      rw [Finset.card_compl, hcard, Finset.card_pair hab, hg₂_supp]
    have hc_supp : c ∈ g₂.1.support := by
      rw [hsupp_eq, Finset.mem_compl]; simp [hac.symm, hbc.symm]
    have horb_c : MulAction.orbit G₂ c = ({a, b} : Set α)ᶜ := by
      ext y; constructor
      · rintro ⟨σ, rfl⟩ hmem
        have hmem' : σ.1 c ∈ ({a, b} : Finset α) := by
          have h0 : σ.1 c = σ • c := rfl
          rw [h0]
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
        have hfix : σ.1 (σ.1 c) = σ.1 c := σ.2.2 (σ.1 c) hmem'
        have hceq : c = σ.1 c := σ.1.injective hfix.symm
        rw [← hceq] at hmem'; simp [hac.symm, hbc.symm] at hmem'
      · intro hy
        have hy_supp : y ∈ g₂.1.support := by rw [hsupp_eq, Finset.mem_compl]; simpa using hy
        obtain ⟨k, hk⟩ := hg₂_cyc.sameCycle (Equiv.Perm.mem_support.1 hc_supp)
          (Equiv.Perm.mem_support.1 hy_supp)
        exact ⟨g₂ ^ k, hk⟩
    have horb_card : Nat.card (MulAction.orbit G₂ c) = 7 := by
      rw [horb_c, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair hab,
        Nat.card_eq_fintype_card (α := α), hcard]
    have horb := natCard_orbit_mul_stabilizer G₂ c
    have hstab_eq : Nat.card (MulAction.stabilizer G₂ c) =
        Nat.card (H ⊓ pointwiseStab ({a, b, c} : Finset α) : Subgroup (Equiv.Perm α)) :=
      Nat.card_congr
        { toFun := fun σ => ⟨σ.1.1, σ.1.2.1, fun x hx => by
            rcases Finset.mem_insert.1 hx with hxa | hx'
            · rw [hxa]; exact σ.1.2.2 a (Finset.mem_insert_self a _)
            · rcases Finset.mem_insert.1 hx' with hxb | hx''
              · rw [hxb]; exact σ.1.2.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              · rw [Finset.mem_singleton.1 hx'']; exact σ.2⟩
          invFun := fun σ => ⟨⟨σ.1, σ.2.1, fun x hx => by
              rcases Finset.mem_insert.1 hx with hxa | hx'
              · rw [hxa]; exact σ.2.2 a (Finset.mem_insert_self a _)
              · rw [Finset.mem_singleton.1 hx']
                exact σ.2.2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))⟩,
            σ.2.2 c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self c)))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [horb_card, hstab_eq, hG₂_card] at horb; omega
  have hstab4 : ∀ F : Finset α, F.card = 4 →
      Nat.card (H ⊓ pointwiseStab F : Subgroup (Equiv.Perm α)) = 4 := by
    intro F hF4
    obtain ⟨d, hdF⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
    let F₃ := F.erase d
    have hF₃_card : F₃.card = 3 := by rw [Finset.card_erase_of_mem hdF, hF4]
    obtain ⟨a, b, c, hab, hac, hbc, hF₃_eq⟩ := Finset.card_eq_three.1 hF₃_card
    have hd_not : d ∉ ({a, b, c} : Finset α) := by rw [← hF₃_eq]; exact Finset.notMem_erase d F
    have hda : d ≠ a := fun h => hd_not (by simp [h])
    have hdb : d ≠ b := fun h => hd_not (by simp [h])
    have hdc : d ≠ c := fun h => hd_not (by simp [h])
    let G₃ : Subgroup (Equiv.Perm α) := H ⊓ pointwiseStab ({a, b, c} : Finset α)
    have hG₃_card : Nat.card G₃ = 24 := hstab3 a b c hab hac hbc
    have horb_d : Nat.card (MulAction.orbit G₃ d) = 6 := by
      have hle6 : Nat.card (MulAction.orbit G₃ d) ≤ 6 := by
        have hsub : MulAction.orbit G₃ d ⊆ ({a, b, c} : Set α)ᶜ := by
          rintro _ ⟨σ, rfl⟩ hmem
          have hmem' : σ.1 d ∈ ({a, b, c} : Finset α) := by
            have h0 : σ.1 d = σ • d := rfl
            rw [h0]
            simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
          have hfix : σ.1 (σ.1 d) = σ.1 d := σ.2.2 (σ.1 d) hmem'
          have hdeq := σ.1.injective hfix
          rw [hdeq] at hmem'; simp [hda, hdb, hdc] at hmem'
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_eq_fintype_card (α := α), hcard] at hle
        have h3 : ({a, b, c} : Set α).ncard = 3 := by
          have hset : ({a, b, c} : Set α) = ↑({a, b, c} : Finset α) := by simp
          rw [hset, Set.ncard_coe_finset, ← hF₃_eq, hF₃_card]
        omega
      have horb_dvd : Nat.card (MulAction.orbit G₃ d) ∣ 24 := by
        have horb := natCard_orbit_mul_stabilizer G₃ d
        rw [hG₃_card] at horb; exact ⟨_, horb.symm⟩
      have hno_123 : ∀ x : α, x ∉ ({a, b, c} : Finset α) →
          Nat.card (MulAction.orbit G₃ x) ≠ 1 ∧
          Nat.card (MulAction.orbit G₃ x) ≠ 2 ∧
          Nat.card (MulAction.orbit G₃ x) ≠ 3 := by
        intro x hx
        refine ⟨?_, ?_, ?_⟩
        · intro h1
          have hfix : G₃ ≤ pointwiseStab (insert x {a, b, c}) := by
            intro σ hσ y hy
            rcases Finset.mem_insert.1 hy with hyx | hy'
            · rw [hyx]
              have horb := natCard_orbit_mul_stabilizer G₃ x
              rw [h1, one_mul] at horb
              have hidx1 : (MulAction.stabilizer G₃ x).index = 1 := by
                have hlag := (MulAction.stabilizer G₃ x).index_mul_card
                rw [horb] at hlag; have hpos : 0 < Nat.card G₃ := Nat.card_pos; nlinarith
              have : (⟨σ, hσ⟩ : G₃) ∈ MulAction.stabilizer G₃ x := by
                rw [Subgroup.index_eq_one.1 hidx1]; trivial
              exact this
            · exact hσ.2 y hy'
          have hcard4 : (insert x ({a, b, c} : Finset α)).card = 4 := by
            rw [Finset.card_insert_of_notMem hx, ← hF₃_eq, hF₃_card]
          have hdvd := card_le_alt_compl_dvd (inf_le_left.trans hH_alt) hfix (by omega)
          rw [hcard, hcard4, hG₃_card] at hdvd
          exact (by decide : ¬ 24 ∣ Nat.factorial 5 / 2) hdvd
        · intro h2
          classical
          let Ox : Finset α := Finset.univ.filter (fun z => z ∈ MulAction.orbit G₃ x)
          have hOx_card : Ox.card = 2 := by
            have : Ox.card = (MulAction.orbit G₃ x).ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [Ox]
            rw [this, ← Nat.card_coe_set_eq, h2]
          rcases Finset.card_eq_two.1 hOx_card with ⟨u, v, huv, hOx_eq⟩
          have hx_in : x ∈ Ox := Finset.mem_filter.2 ⟨Finset.mem_univ _, MulAction.mem_orbit_self x⟩
          have ⟨y, hxy, hOx_pair⟩ : ∃ y, x ≠ y ∧ Ox = {x, y} := by
            rw [hOx_eq] at hx_in
            rcases Finset.mem_insert.1 hx_in with hxu | hxv
            · exact ⟨v, hxu ▸ huv, by rw [hOx_eq, ← hxu]⟩
            · have hxv' := Finset.mem_singleton.1 hxv
              exact ⟨u, hxv' ▸ huv.symm, by rw [hOx_eq, ← hxv', Finset.pair_comm]⟩
          have horb := natCard_orbit_mul_stabilizer G₃ x
          rw [h2, hG₃_card] at horb
          have hcard_G4 : Nat.card (MulAction.stabilizer G₃ x) = 12 := by omega
          let G₄ : Subgroup (Equiv.Perm α) := (MulAction.stabilizer G₃ x).map G₃.subtype
          have hG₄_card : Nat.card G₄ = 12 := by
            have := Nat.card_congr (Subgroup.equivMapOfInjective (MulAction.stabilizer G₃ x)
              G₃.subtype Subtype.val_injective).toEquiv
            exact this.symm.trans hcard_G4
          have hG₄_fix : G₄ ≤ pointwiseStab (insert y (insert x {a, b, c})) := by
            intro σ hσ z hz
            rcases hσ with ⟨τ, hτx, rfl⟩
            rcases Finset.mem_insert.1 hz with hzy | hz'
            · rw [hzy]
              have hy_Ox : y ∈ Ox := by rw [hOx_pair]; simp
              have hτy_Ox : τ.1 y ∈ Ox := by
                simp only [Ox, Finset.mem_filter, Finset.mem_univ, true_and] at hy_Ox ⊢
                rcases hy_Ox with ⟨ρ, rfl⟩; exact ⟨τ * ρ, rfl⟩
              rw [hOx_pair] at hτy_Ox
              rcases Finset.mem_insert.1 hτy_Ox with h1 | h2'
              · exfalso; exact hxy (τ.1.injective (hτx.trans h1.symm))
              · exact Finset.mem_singleton.1 h2'
            · rcases Finset.mem_insert.1 hz' with hzx | hz''
              · rw [hzx]; exact hτx
              · exact τ.2.2 z hz''
          have hy_not3 : y ∉ ({a, b, c} : Finset α) := by
            intro hy3
            have hy_mem : y ∈ Ox := by rw [hOx_pair]; simp
            have hy_Ox : y ∈ MulAction.orbit G₃ x := (Finset.mem_filter.1 hy_mem).2
            rcases hy_Ox with ⟨σ, hσ⟩
            have hfix : σ.1 y = y := σ.2.2 y hy3
            exact hx ((σ.1.injective (hσ.trans hfix.symm)) ▸ hy3)
          have hS5_card : (insert y (insert x ({a, b, c} : Finset α))).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy.symm, hy_not3]),
              Finset.card_insert_of_notMem hx, ← hF₃_eq, hF₃_card]
          have : Fact (Nat.Prime 3) := ⟨by decide⟩
          obtain ⟨τ, hτ_ord⟩ := exists_prime_orderOf_dvd_card' (G :=
            G₄) 3 (by rw [hG₄_card]; decide)
          have hτ_ord' : orderOf τ.1 = 3 :=
            (orderOf_injective G₄.subtype Subtype.val_injective τ).trans hτ_ord
          let γ := { z : α // z ∉ insert y (insert x ({a, b, c} : Finset α)) }
          have hγ_card : Fintype.card γ = 4 := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hS5_card]
          let τγ : Equiv.Perm γ :=
            { toFun := fun z => ⟨τ.1 z.1, fun hm => z.2 (by
                have hfix := hG₄_fix τ.2 (τ.1 z.1) hm
                exact (τ.1.injective hfix) ▸ hm)⟩
              invFun := fun z => ⟨τ.1⁻¹ z.1, fun hm => z.2 (by
                have hfix := hG₄_fix τ.2 (τ.1⁻¹ z.1) hm
                have hmul : τ.1 (τ.1⁻¹ z.1) = z.1 := by
                  change (τ.1 * τ.1⁻¹) z.1 = z.1; rw [mul_inv_cancel, Equiv.Perm.one_apply]
                rw [← hmul, hfix]; exact hm)⟩
              left_inv := fun _ => Subtype.ext (by simp)
              right_inv := fun _ => Subtype.ext (by simp) }
          have hof : Equiv.Perm.ofSubtype τγ = τ.1 := by
            ext z
            by_cases hz : z ∉ insert y (insert x ({a, b, c} : Finset α))
            · exact Equiv.Perm.ofSubtype_apply_of_mem τγ hz
            · push Not at hz
              rw [Equiv.Perm.ofSubtype_apply_of_not_mem τγ (not_not.2 hz)]
              exact (hG₄_fix τ.2 z hz).symm
          have hτγ_ord : orderOf τγ = 3 := by
            have := orderOf_injective (Equiv.Perm.ofSubtype (p := fun z =>
              z ∉ insert y (insert x ({a, b, c} : Finset α)))) Equiv.Perm.ofSubtype_injective τγ
            rw [hof, hτ_ord'] at this; exact this.symm
          obtain ⟨hτγ_cyc, hτγ_supp⟩ := pCycle_of_orderOf_eq_prime (by decide) (by omega) hτγ_ord
          have hτ_3cyc : τ.1.IsThreeCycle :=
            card_support_eq_three_iff.1
              (by rw [← hof, Equiv.Perm.support_ofSubtype, Finset.card_map, hτγ_supp])
          have hτ_H : τ.1 ∈ H := by
            rcases τ.2 with ⟨σ, _, hseq⟩; rw [← hseq]; exact σ.2.1
          exact hnoalt (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
            hτ_3cyc hτ_H)
        · intro h3
          classical
          let Ox : Finset α := Finset.univ.filter (fun z => z ∈ MulAction.orbit G₃ x)
          have hOx_card : Ox.card = 3 := by
            have : Ox.card = (MulAction.orbit G₃ x).ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [Ox]
            rw [this, ← Nat.card_coe_set_eq, h3]
          let Oy : Finset α := ({a, b, c} : Finset α)ᶜ \ Ox
          have hOx_sub : Ox ⊆ ({a, b, c} : Finset α)ᶜ := by
            intro z hz; rw [Finset.mem_compl]; intro h3m
            rcases (Finset.mem_filter.1 hz).2 with ⟨σ, rfl⟩
            exact hx ((σ.1.injective (σ.2.2 (σ.1 x) h3m)) ▸ h3m)
          have hOy_card : Oy.card = 3 := by
            rw [Finset.card_sdiff_of_subset hOx_sub, Finset.card_compl, hcard, ← hF₃_eq, hF₃_card,
              hOx_card]
          let ψ : G₃ →* Equiv.Perm Ox × Equiv.Perm Oy :=
            { toFun := fun σ =>
                (⟨fun z => ⟨σ.1 z.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                    rcases (Finset.mem_filter.1 z.2).2 with ⟨τ, hτ⟩
                    exact ⟨σ * τ, by
                      have hτ' : τ.1 x = z.1 := hτ
                      change σ.1 (τ.1 x) = σ.1 z.1; rw [hτ']⟩⟩⟩,
                  fun z => ⟨σ.1⁻¹ z.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                    rcases (Finset.mem_filter.1 z.2).2 with ⟨τ, hτ⟩
                    exact ⟨σ⁻¹ * τ, by
                      have hτ' : τ.1 x = z.1 := hτ
                      change σ.1⁻¹ (τ.1 x) = σ.1⁻¹ z.1; rw [hτ']⟩⟩⟩,
                  fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩,
                 ⟨fun z => ⟨σ.1 z.1, Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h3m => by
                    have hfix := σ.2.2 (σ.1 z.1) h3m
                    exact (Finset.mem_compl.1 (Finset.mem_sdiff.1 z.2).1)
                      ((σ.1.injective hfix) ▸ h3m),
                    fun hm => by
                    rcases (Finset.mem_filter.1 hm).2 with ⟨τ, hτ⟩
                    exact (Finset.mem_sdiff.1 z.2).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      ⟨σ⁻¹ * τ, by
                        have hτ' : τ.1 x = σ.1 z.1 := hτ
                        change σ.1⁻¹ (τ.1 x) = z.1; rw [hτ']
                        change (σ.1⁻¹ * σ.1) z.1 =
                          z.1; rw [inv_mul_cancel, Equiv.Perm.one_apply]⟩⟩)⟩⟩,
                  fun z => ⟨σ.1⁻¹ z.1, Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h3m => by
                    have hfix := σ.2.2 (σ.1⁻¹ z.1) h3m
                    have hmul : σ.1 (σ.1⁻¹ z.1) = z.1 := by
                      change (σ.1 * σ.1⁻¹) z.1 = z.1; rw [mul_inv_cancel, Equiv.Perm.one_apply]
                    exact (Finset.mem_compl.1 (Finset.mem_sdiff.1 z.2).1)
                      ((hmul ▸ hfix) ▸ h3m),
                    fun hm => by
                    rcases (Finset.mem_filter.1 hm).2 with ⟨τ, hτ⟩
                    exact (Finset.mem_sdiff.1 z.2).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      ⟨σ * τ, by
                        have hτ' : τ.1 x = σ.1⁻¹ z.1 := hτ
                        change σ.1 (τ.1 x) = z.1; rw [hτ']
                        change (σ.1 * σ.1⁻¹) z.1 =
                          z.1; rw [mul_inv_cancel, Equiv.Perm.one_apply]⟩⟩)⟩⟩,
                  fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩)
              map_one' := Prod.ext (by ext z; rfl) (by ext z; rfl)
              map_mul' := fun _ _ => Prod.ext (by ext z; rfl) (by ext z; rfl) }
          have hψ_inj : Function.Injective ψ := by
            intro σ τ hst
            apply Subtype.ext; ext z
            by_cases hz3 : z ∈ ({a, b, c} : Finset α)
            · exact (σ.2.2 z hz3).trans (τ.2.2 z hz3).symm
            · by_cases hzOx : z ∈ Ox
              · exact congrArg Subtype.val
                  (Equiv.Perm.ext_iff.1 (Prod.ext_iff.1 hst).1 ⟨z, hzOx⟩)
              · have hzOy : z ∈ Oy := Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 hz3, hzOx⟩
                exact congrArg Subtype.val
                  (Equiv.Perm.ext_iff.1 (Prod.ext_iff.1 hst).2 ⟨z, hzOy⟩)
          let sgnP : Equiv.Perm Ox × Equiv.Perm Oy →* ℤˣ :=
            { toFun := fun p => Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2
              map_one' := by simp
              map_mul' := fun p q => by dsimp; rw [map_mul, map_mul]; ac_rfl }
          have hψ_ker : ∀ σ : G₃, sgnP (ψ σ) = 1 := by
            intro σ
            have hprod : Equiv.Perm.ofSubtype (ψ σ).1 * Equiv.Perm.ofSubtype (ψ σ).2 = σ.1 := by
              ext z
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              by_cases hzOx : z ∈ Ox
              · have hz_notOy : z ∉ Oy := fun h => (Finset.mem_sdiff.1 h).2 hzOx
                rw [Equiv.Perm.ofSubtype_apply_of_not_mem (ψ σ).2 hz_notOy,
                  Equiv.Perm.ofSubtype_apply_of_mem (ψ σ).1 hzOx]; rfl
              · by_cases hzOy : z ∈ Oy
                · have hσz_Oy : σ.1 z ∈ Oy := ((ψ σ).2 ⟨z, hzOy⟩).2
                  have hσz_notOx : σ.1 z ∉ Ox := (Finset.mem_sdiff.1 hσz_Oy).2
                  rw [Equiv.Perm.ofSubtype_apply_of_mem (ψ σ).2 hzOy]
                  exact Equiv.Perm.ofSubtype_apply_of_not_mem (ψ σ).1 hσz_notOx
                · have hz3 : z ∈ ({a, b, c} : Finset α) := by
                    by_contra hnot
                    exact hzOy (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 hnot, hzOx⟩)
                  rw [Equiv.Perm.ofSubtype_apply_of_not_mem (ψ σ).2 hzOy,
                    Equiv.Perm.ofSubtype_apply_of_not_mem (ψ σ).1 hzOx]
                  exact (σ.2.2 z hz3).symm
            change Equiv.Perm.sign (ψ σ).1 * Equiv.Perm.sign (ψ σ).2 = 1
            rw [← Equiv.Perm.sign_ofSubtype (ψ σ).1, ← Equiv.Perm.sign_ofSubtype (ψ σ).2,
              ← map_mul, hprod]
            exact Equiv.Perm.mem_alternatingGroup.1 (hH_alt σ.2.1)
          have hker_card : Nat.card sgnP.ker = 18 := by
            have hsgnP_surj : Function.Surjective sgnP := by
              intro z
              rcases Int.units_eq_one_or z with rfl | rfl
              · exact ⟨1, map_one sgnP⟩
              · obtain ⟨u, hu⟩ : Ox.Nonempty := Finset.card_pos.1 (by omega)
                obtain ⟨v, hv⟩ : (Ox.erase u).Nonempty :=
                  Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hu, hOx_card]; norm_num)
                have hne : (⟨u, hu⟩ : Ox) ≠ ⟨v, Finset.mem_of_mem_erase hv⟩ :=
                  fun h => (Finset.ne_of_mem_erase hv).symm (congrArg Subtype.val h)
                refine ⟨(Equiv.swap ⟨u, hu⟩ ⟨v, Finset.mem_of_mem_erase hv⟩, 1), ?_⟩
                simp [sgnP, Equiv.Perm.sign_swap hne]
            have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sgnP.ker
            have h2 := Nat.card_congr
              (QuotientGroup.quotientKerEquivOfSurjective sgnP hsgnP_surj).toEquiv
            have h2_card : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
            have h36 : Nat.card (Equiv.Perm Ox × Equiv.Perm Oy) = 36 := by
              rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe,
                hOx_card, hOy_card]; decide
            rw [h2, h2_card, h36] at h1; omega
          have h24_le_18 : Nat.card G₃ ≤ Nat.card sgnP.ker := by
            have : Fintype G₃ := Fintype.ofFinite _
            have : Fintype sgnP.ker := Fintype.ofFinite _
            simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective
              (fun σ : G₃ => (⟨ψ σ, hψ_ker σ⟩ : sgnP.ker))
              (fun _ _ h => hψ_inj (congrArg Subtype.val h))
          omega
      have hd_not123 := hno_123 d hd_not
      have hne45 : Nat.card (MulAction.orbit G₃ d) ≠ 4 ∧ Nat.card (MulAction.orbit G₃ d) ≠ 5 := by
        constructor
        · intro h4
          classical
          let Od : Finset α := Finset.univ.filter (fun z => z ∈ MulAction.orbit G₃ d)
          have hOd_card : Od.card = 4 := by
            have : Od.card = (MulAction.orbit G₃ d).ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [Od]
            rw [this, ← Nat.card_coe_set_eq, h4]
          have hOd_sub : Od ⊆ ({a, b, c} : Finset α)ᶜ := by
            intro z hz; rw [Finset.mem_compl]; intro h3m
            rcases (Finset.mem_filter.1 hz).2 with ⟨σ, rfl⟩
            exact hd_not ((σ.1.injective (σ.2.2 (σ.1 d) h3m)) ▸ h3m)
          have hrem : (({a, b, c} : Finset α)ᶜ \ Od).card = 2 := by
            rw [Finset.card_sdiff_of_subset hOd_sub, Finset.card_compl, hcard, ← hF₃_eq, hF₃_card,
              hOd_card]
          obtain ⟨y, hy⟩ : (({a, b, c} : Finset α)ᶜ \ Od).Nonempty := Finset.card_pos.1 (by omega)
          rw [Finset.mem_sdiff, Finset.mem_compl] at hy
          have horb_y_le : Nat.card (MulAction.orbit G₃ y) ≤ 2 := by
            have hsub : MulAction.orbit G₃ y ⊆ (({a, b, c} : Finset α)ᶜ \ Od : Finset α) := by
              rintro _ ⟨σ, rfl⟩
              rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_compl]
              refine ⟨fun h3m => hy.1 ((σ.1.injective (σ.2.2 (σ.1 y) h3m)) ▸ h3m), fun hm => ?_⟩
              rcases (Finset.mem_filter.1 hm).2 with ⟨τ, hτ⟩
              exact hy.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨σ⁻¹ * τ, by
                  have hτ' : τ.1 d = σ.1 y := hτ
                  change σ.1⁻¹ (τ.1 d) = y; rw [hτ']
                  change (σ.1⁻¹ * σ.1) y = y; rw [inv_mul_cancel, Equiv.Perm.one_apply]⟩⟩)
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [← Nat.card_coe_set_eq, Set.ncard_coe_finset, hrem] at hle; exact hle
          have hy_pos : 0 < Nat.card (MulAction.orbit G₃ y) := by
            rw [Nat.card_coe_set_eq]
            exact (Set.ncard_pos (Set.toFinite _)).2 ⟨y, MulAction.mem_orbit_self y⟩
          have hy_no := hno_123 y hy.1
          omega
        · intro h5; rw [h5] at horb_dvd; exact absurd horb_dvd (by decide)
      have hd_pos : 0 < Nat.card (MulAction.orbit G₃ d) := by
        rw [Nat.card_coe_set_eq]
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨d, MulAction.mem_orbit_self d⟩
      omega
    have horb := natCard_orbit_mul_stabilizer G₃ d
    have hF_eq : F = insert d ({a, b, c} : Finset α) := by rw [← hF₃_eq, Finset.insert_erase hdF]
    have hstab_eq : Nat.card (MulAction.stabilizer G₃ d) =
        Nat.card (H ⊓ pointwiseStab F : Subgroup (Equiv.Perm α)) := by
      rw [hF_eq]
      exact Nat.card_congr
        { toFun := fun σ => ⟨σ.1.1, σ.1.2.1, fun x hx => by
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact σ.2
            · exact σ.1.2.2 x hx'⟩
          invFun := fun σ => ⟨⟨σ.1, σ.2.1, fun x hx => σ.2.2 x (Finset.mem_insert_of_mem hx)⟩,
            σ.2.2 d (Finset.mem_insert_self d _)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [horb_d, hstab_eq, hG₃_card] at horb; omega
  -- Step 3: For every 4-subset F, B(F) := Fix(H ⊓ pointwiseStab F) has size 5, and F' ⊆ B(F) ↔
  -- B(F') = B(F)!
  classical
  let B : Finset α → Finset α := fun F =>
    Finset.univ.filter fun x => ∀ σ ∈ (H ⊓ pointwiseStab F : Subgroup (Equiv.Perm α)), σ x = x
  have hB_sub : ∀ F : Finset α, F ⊆ B F := fun F x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun σ hσ => hσ.2 x hx⟩
  have hB_card : ∀ F : Finset α, F.card = 4 → (B F).card = 5 := by
    intro F hF4
    let G₄ : Subgroup (Equiv.Perm α) := H ⊓ pointwiseStab F
    have hG₄_card : Nat.card G₄ = 4 := hstab4 F hF4
    have hle5 : (B F).card ≤ 5 := by
      by_contra hgt
      have hG₄_fix : G₄ ≤ pointwiseStab (B F) := fun σ hσ x hx => (Finset.mem_filter.1 hx).2 σ hσ
      by_cases hle7 : (B F).card ≤ 7
      · have hdvd := card_le_alt_compl_dvd (inf_le_left.trans hH_alt) hG₄_fix (by omega)
        rw [hcard, hG₄_card] at hdvd
        have hcases : 9 - (B F).card = 2 ∨ 9 - (B F).card = 3 := by omega
        rcases hcases with h2 | h2 <;> rw [h2] at hdvd <;> simp [Nat.factorial] at hdvd
      · have hG₄_eq1 : ∀ σ ∈ G₄, σ = 1 := by
          intro σ hσ; ext x
          by_cases hx : x ∈ B F
          · exact (Finset.mem_filter.1 hx).2 σ hσ
          · have hcompl1 : (B F)ᶜ.card ≤ 1 := by rw [Finset.card_compl, hcard]; omega
            have hx_c : x ∈ (B F)ᶜ := Finset.mem_compl.2 hx
            have hσx_c : σ x ∈ (B F)ᶜ := Finset.mem_compl.2 fun hm => by
              have hfix := (Finset.mem_filter.1 hm).2 σ hσ
              exact hx ((σ.injective hfix) ▸ hm)
            have h1 : (B F)ᶜ.card = 1 := by
              have := Finset.card_pos.2 ⟨x, hx_c⟩; omega
            rcases Finset.card_eq_one.1 h1 with ⟨u, hu⟩
            rw [hu] at hx_c hσx_c
            exact (Finset.mem_singleton.1 hσx_c).trans (Finset.mem_singleton.1 hx_c).symm
        have hbot : G₄ = ⊥ := by
          ext σ; exact ⟨hG₄_eq1 σ, fun h => h ▸ G₄.one_mem⟩
        rw [hbot, Subgroup.card_bot] at hG₄_card; omega
    have hge5 : 5 ≤ (B F).card := by
      by_contra hlt
      have hBeq : B F = F := (Finset.eq_of_subset_of_card_le (hB_sub F) (by omega)).symm
      have heven : ∀ x ∈ Fᶜ, Even (Nat.card (MulAction.orbit G₄ x)) := by
        intro x hx
        have hdvd : Nat.card (MulAction.orbit G₄ x) ∣ 4 := by
          have horb := natCard_orbit_mul_stabilizer G₄ x
          rw [hG₄_card] at horb; exact ⟨_, horb.symm⟩
        have hne1 : Nat.card (MulAction.orbit G₄ x) ≠ 1 := by
          intro h1
          have horb := natCard_orbit_mul_stabilizer G₄ x
          rw [h1, one_mul] at horb
          have hidx1 : (MulAction.stabilizer G₄ x).index = 1 := by
            have hlag := (MulAction.stabilizer G₄ x).index_mul_card
            rw [horb] at hlag; have hpos : 0 < Nat.card G₄ := Nat.card_pos; nlinarith
          have hxB : x ∈ B F := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun σ hσ => by
            have : (⟨σ, hσ⟩ : G₄) ∈ MulAction.stabilizer G₄ x := by
              rw [Subgroup.index_eq_one.1 hidx1]; trivial
            exact this⟩
          rw [hBeq] at hxB
          exact Finset.mem_compl.1 hx hxB
        have hpos : 0 < Nat.card (MulAction.orbit G₄ x) := by
          rw [Nat.card_coe_set_eq]; exact (Set.ncard_pos (Set.toFinite _)).2 ⟨x,
            MulAction.mem_orbit_self x⟩
        have hle4 : Nat.card (MulAction.orbit G₄ x) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
        have hne3 : Nat.card (MulAction.orbit G₄ x) ≠ 3 := fun h3 =>
          absurd (h3 ▸ hdvd) (by decide)
        have h24 : Nat.card (MulAction.orbit G₄ x) = 2 ∨ Nat.card (MulAction.orbit G₄ x) = 4 := by
          omega
        rcases h24 with h2 | h4
        · rw [h2]; exact ⟨1, rfl⟩
        · rw [h4]; exact ⟨2, rfl⟩
      let orbOf : α → Finset α := fun x => Finset.univ.filter (fun y => y ∈ MulAction.orbit G₄ x)
      have hcard_orbOf : ∀ x, (orbOf x).card = Nat.card (MulAction.orbit G₄ x) := fun x => by
        have : (orbOf x).card = (MulAction.orbit G₄ x).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [orbOf]
        rw [this, ← Nat.card_coe_set_eq]
      have hpart : Fᶜ.card = ∑ O ∈ Fᶜ.image orbOf, O.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · intro hy; exact ⟨orbOf y, ⟨y, hy, rfl⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, MulAction.mem_orbit_self y⟩⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, hyO⟩
            rw [Finset.mem_compl]; intro hyF
            rcases (Finset.mem_filter.1 hyO).2 with ⟨σ, rfl⟩
            exact (Finset.mem_compl.1 hx) ((σ.1.injective (σ.2.2 (σ.1 x) hyF)) ▸ hyF)
        · intro O₁ hO₁ O₂ hO₂ hne
          rcases Finset.mem_image.1 hO₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.1 hO₂ with ⟨x₂, _, rfl⟩
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          apply hne
          have heq_orb : MulAction.orbit G₄ x₁ = MulAction.orbit G₄ x₂ :=
            (MulAction.orbit_eq_iff.2 (Finset.mem_filter.1 hz1).2).symm.trans
              (MulAction.orbit_eq_iff.2 (Finset.mem_filter.1 hz2).2)
          ext w; simp [orbOf, heq_orb]
      have h5 : Fᶜ.card = 5 := by rw [Finset.card_compl, hcard, hF4]
      have hsum_even : Even (∑ O ∈ Fᶜ.image orbOf, O.card) := by
        refine Finset.even_sum _ fun O hO => ?_
        rcases Finset.mem_image.1 hO with ⟨x, hx, rfl⟩
        rw [hcard_orbOf]
        exact heven x hx
      rw [← hpart, h5] at hsum_even
      exact (by decide : ¬ Even 5) hsum_even
    omega
  have hB_fiber : ∀ {F F' : Finset α}, F.card = 4 → F'.card = 4 →
      (B F' = B F ↔ F' ⊆ B F) := by
    intro F F' hF4 hF'4
    constructor
    · intro heq; rw [← heq]; exact hB_sub F'
    · intro hsub
      have hle : (H ⊓ pointwiseStab F : Subgroup (Equiv.Perm α)) ≤ H ⊓ pointwiseStab F' := by
        intro σ hσ
        exact ⟨hσ.1, fun x hx => (Finset.mem_filter.1 (hsub hx)).2 σ hσ⟩
      have heq_sub : (H ⊓ pointwiseStab F : Subgroup (Equiv.Perm α)) = H ⊓ pointwiseStab F' := by
        apply Subgroup.eq_of_le_of_card_ge hle
        rw [hstab4 F hF4, hstab4 F' hF'4]
      ext x; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, heq_sub]
  let F4 : Finset (Finset α) := Finset.univ.powersetCard 4
  have hF4_card : F4.card = 126 := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard]; decide
  have hfiber_sum := Finset.card_eq_sum_card_fiberwise (s := F4) (t := F4.image B) (f := B)
    (fun F hF => Finset.mem_image_of_mem B hF)
  have hfiber_5 : ∀ S ∈ F4.image B, ({F ∈ F4 | B F = S}).card = 5 := by
    intro S hS
    rcases Finset.mem_image.1 hS with ⟨F₀, hF₀, rfl⟩
    have hF₀4 : F₀.card = 4 := (Finset.mem_powersetCard.1 hF₀).2
    have hfilt_eq : ({F ∈ F4 | B F = B F₀} : Finset (Finset α)) = (B F₀).powersetCard 4 := by
      ext F
      simp only [Finset.mem_filter, F4, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hF4, hBeq⟩ => ⟨(hB_fiber hF₀4 hF4).1 hBeq, hF4⟩,
        fun ⟨hsub, hF4⟩ => ⟨hF4, (hB_fiber hF₀4 hF4).2 hsub⟩⟩
    rw [hfilt_eq, Finset.card_powersetCard, hB_card F₀ hF₀4]; decide
  rw [hF4_card, Finset.sum_congr rfl hfiber_5, Finset.sum_const, smul_eq_mul] at hfiber_sum
  omega

/-- **Primitive case of Dixon–Mortimer Theorem 5.2B**:
If `H ≤ Equiv.Perm α` is primitive on `α` (`|α| > 8`), `1 ≤ k`, `4 * k ≤ |α|`, and
`H.index < |α|.choose k`, then `alternatingGroup α ≤ H`. -/
theorem alternatingGroup_le_of_isPreprimitive_of_index_lt {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : 8 < Fintype.card α) (hk4 : 4 * k ≤ Fintype.card α)
    {H : Subgroup (Equiv.Perm α)} (hprim : MulAction.IsPreprimitive H α)
    (hidx : H.index < (Fintype.card α).choose k) :
    alternatingGroup α ≤ H := by
  by_contra hnoalt
  have hdvd : primorial (Fintype.card α - 3) ∣ H.index :=
    primorial_dvd_index_of_isPreprimitive hprim hnoalt
  have hidx_pos : 0 < H.index := by
    have hlag := H.index_mul_card
    have hpos : 0 < Nat.card (Equiv.Perm α) := Nat.card_pos
    by_contra h0
    have : H.index = 0 := by omega
    rw [this, zero_mul] at hlag; omega
  have hle_choose : (Fintype.card α).choose k ≤ (Fintype.card α).choose (Fintype.card α / 4) :=
    choose_le_choose_div_four hk4
  have hidx_lt : H.index < (Fintype.card α).choose (Fintype.card α / 4) :=
    lt_of_lt_of_le hidx hle_choose
  have hprim_le : primorial (Fintype.card α - 3) ≤ H.index := Nat.le_of_dvd hidx_pos hdvd
  by_cases h9 : Fintype.card α = 9
  · have hp6 : primorial 6 = 30 := by decide
    have hc9 : (9).choose (9 / 4) = 36 := by decide
    rw [h9] at hdvd hidx_lt
    rw [show 9 - 3 = 6 by norm_num, hp6] at hdvd
    rw [hc9] at hidx_lt
    have hidx30 : H.index = 30 := by rcases hdvd with ⟨t, ht⟩; omega
    exact not_primitive_nine h9 hprim hnoalt hidx30
  by_cases h12 : Fintype.card α = 12
  · have hp9 : primorial 9 = 210 := by decide
    have hc12 : (12).choose (12 / 4) = 220 := by decide
    rw [h12] at hdvd hidx_lt
    rw [show 12 - 3 = 9 by norm_num, hp9] at hdvd
    rw [hc12] at hidx_lt
    have hidx210 : H.index = 210 := by rcases hdvd with ⟨t, ht⟩; omega
    exact not_primitive_twelve h12 hprim hidx210
  by_cases h13 : Fintype.card α = 13
  · have hp10 : primorial 10 = 210 := by decide
    have hc13 : (13).choose (13 / 4) = 286 := by decide
    rw [h13] at hdvd hidx_lt
    rw [show 13 - 3 = 10 by norm_num, hp10] at hdvd
    rw [hc13] at hidx_lt
    have hidx210 : H.index = 210 := by rcases hdvd with ⟨t, ht⟩; omega
    exact not_primitive_thirteen h13 hprim hnoalt hidx210
  have hbound := choose_div_four_le_primorial (by omega) h12 h13
  omega


end

end Papers.lipics_icalp_2026_187
