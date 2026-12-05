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

public import Papers.arxiv_2606_05520.LargeModulusLtEta

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Large-Modulus Prime-Power Cohomology: Odd-Prime Case $q < \eta$ (Subcases 4–5)

Formalizes Subcases 4 and 5 of Theorem `\label{prop 4.10'}` Third Case ($p$ odd, $\eta < r$,
$q < \eta$, $q = \beta < q'$, split according to $q' \le r - \eta + \beta$ versus
$r - \eta + \beta < q'$), together with the corresponding
$H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$ group structure theorems
(Third and Fourth Cases) from Subsection 2.2 of `arXiv:2606.05520v1`, under standard Lean axioms.

## Main declarations

- Valuation invariance & exactness for $1 - \kappa k'$:
  `pVal_one_sub_mul_kPrime_min_eq`, `pVal_one_sub_mul_kPrime_min_q'_sub_β_eq`,
  `pVal_one_sub_mul_kPrime_min_r_sub_η_eq`, `pVal_one_sub_kappa_mul_kPrime_eq_zero`.
- Subcase 4 ($q = \beta < q'$ and $q' \le r - \eta + \beta$, L1082–1085, L1575–1578):
  `paramSet22_lt_q_eq_β_le`, `paramSet22_lt_q_eq_β_le_def`, `mem_paramSet22_lt_q_eq_β_le_iff`,
  `theorem_prop_4_10_prime_lt_q_eq_β_le`, `h2ModelZp_lt_q_eq_β_le_lt_equiv`,
  `h2ModelZp_lt_q_eq_β_le_ge_equiv`.
- Subcase 5 ($q = \beta < q'$ and $r - \eta + \beta < q'$, L1087–1090, L1580–1583):
  `paramSet22_lt_q_eq_β_gt`, `paramSet22_lt_q_eq_β_gt_def`, `mem_paramSet22_lt_q_eq_β_gt_iff`,
  `theorem_prop_4_10_prime_lt_q_eq_β_gt`, `h2ModelZp_lt_q_eq_β_gt_lt_equiv`,
  `h2ModelZp_lt_q_eq_β_gt_ge_equiv`.
- Concrete joint non-vacuity witnesses:
  `witness_subcase4_lt_q_eq_β_le`, `witness_subcase5_lt_q_eq_β_gt`.
-/

public section

namespace Papers.arxiv_2606_05520

/-! ### Private prime-power arithmetic, valuation, and shared kernel-parametrization helpers -/

private lemma subsec22Regime_of_odd_lt_qβ {p η r : ℕ} (hodd : Odd p) (hηr : η < r) :
    IsSubsec22Regime p η r :=
  isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩

private lemma mul_eq_zero_iff_sub_pVal_le_qβ {p r : ℕ} (hp : p.Prime) (w z : ZMod (p ^ r)) :
    w * z = 0 ↔ r - ZMod.pVal p r w ≤ ZMod.pVal p r z := by
  have hw : ZMod.pVal p r w ≤ r := ZMod.pVal_le hp w
  rw [← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp]
  omega

private lemma eq_of_le_pVal_natCast_sub_qβ {p r k z w : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (hz : z < p ^ k) (hw : w < p ^ k)
    (hpv : k ≤ ZMod.pVal p r ((z : ZMod (p ^ r)) - (w : ZMod (p ^ r)))) : z = w := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hcast : ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))
      ((z : ZMod (p ^ r)) - (w : ZMod (p ^ r))) = 0 :=
    (ZMod.castHom_eq_zero_iff_le_pVal hp hk _).mpr hpv
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hcast
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hz, ZMod.val_natCast_of_lt hw] at hval

private lemma eq_of_pow_mul_natCast_eq_qβ {p r k z w : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (hz : z < p ^ (r - k)) (hw : w < p ^ (r - k))
    (h : (p : ZMod (p ^ r)) ^ k * (z : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ k * (w : ZMod (p ^ r))) : z = w := by
  have hpv := (mul_eq_zero_iff_sub_pVal_le_qβ hp ((p : ZMod (p ^ r)) ^ k)
    ((z : ZMod (p ^ r)) - (w : ZMod (p ^ r)))).mp (by rw [mul_sub, sub_eq_zero]; exact h)
  rw [ZMod.pVal_pow hp] at hpv
  exact eq_of_le_pVal_natCast_sub_qβ hp (Nat.sub_le r k) hz hw (by omega)

private def zmodAddEquivOfEq_qβ {n m : ℕ} (h : n = m) : ZMod n ≃+ ZMod m :=
  h ▸ AddEquiv.refl (ZMod n)

private lemma trichotomy_lt_q_eq_β {p η r : ℕ} (hp : p.Prime) (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b) :
    a ≠ 1 ∧ betaParam p r b = r - η + uParam22 p η r a ∧
      r ≤ 2 * betaParam p r b ∧ r ≤ betaParam p r b + η := by
  have hreg := subsec22Regime_of_odd_lt_qβ hodd hηr
  obtain ⟨hne, htri, _⟩ := subsec22_trichotomy_of_not_all_eq hp hreg hadm hodd (by omega)
  have hrem := (remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2
  have h2β : r ≤ 2 * betaParam p r b := le_trans hrem (min_le_left _ _)
  have hβη : r ≤ betaParam p r b + η := le_trans hrem (min_le_right _ _)
  rcases htri with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, h1, _⟩ <;> exact ⟨hne, by omega, h2β, hβη⟩

private lemma pVal_min_eq_of_le_pVal_sub {p r d : ℕ} (hp : p.Prime) {x y : ZMod (p ^ r)}
    (hd : d ≤ ZMod.pVal p r (x - y)) :
    min (ZMod.pVal p r x) d = min (ZMod.pVal p r y) d := by
  have h1 := ZMod.pVal_add_ge_min hp (x - y) y
  rw [sub_add_cancel] at h1
  have h2 := ZMod.pVal_sub_ge_min hp x (x - y)
  rw [sub_sub_cancel] at h2
  omega

private lemma isUnit_two_zmod_pow_qβ {p r : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsUnit (2 : ZMod (p ^ r)) := by
  have hne2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
  have hndvd : ¬ p ∣ 2 := fun hdvd ↦ ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim hp.ne_one hne2
  exact (ZMod.isUnit_iff_coprime 2 (p ^ r)).mpr
    (((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right r)

private lemma exists_nat_lt_pow_mul_eq {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r)
    {z : ZMod (p ^ r)} (hpv : k ≤ ZMod.pVal p r z) :
    ∃ m : ℕ, m < p ^ (r - k) ∧ z = (p : ZMod (p ^ r)) ^ k * (m : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set m := z.val / p ^ k
  have hmul : p ^ k * m = z.val :=
    Nat.mul_div_cancel' ((ZMod.pow_dvd_val_iff_le_pVal hp hk z).mpr hpv)
  have hlt : m < p ^ (r - k) := (Nat.mul_lt_mul_left (pow_pos hp.pos k)).mp
    (by rw [hmul, ← pow_add, Nat.add_sub_cancel' hk]; exact z.val_lt)
  refine ⟨m, hlt, ?_⟩
  rw [← Nat.cast_pow, ← Nat.cast_mul, hmul, ZMod.natCast_zmod_val]

private abbrev KerParamMem (p η r e₁ e₂ : ℕ) [Fact p.Prime] (a b κ : ZMod (p ^ r)) : Prop :=
  ∀ x' y' : ZMod (p ^ r),
    let c := shearCoeffA p η r a b κ
    let y := (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) * x' +
      (p : ZMod (p ^ r)) ^ (r - η) * y'
    ((p : ZMod (p ^ r)) ^ e₁ * x' - (c : ZMod (p ^ r)) * y, y) ∈
      (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker

private noncomputable def kerParamHom {p η r e₁ e₂ : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hmem : KerParamMem p η r e₁ e₂ a b κ) :
    ZMod (p ^ r) × ZMod (p ^ r) →+
      ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) :=
  AddMonoidHom.mk'
    (fun z ↦
      let c := shearCoeffA p η r a b κ
      let y := (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) * z.1 +
        (p : ZMod (p ^ r)) ^ (r - η) * z.2
      ⟨((p : ZMod (p ^ r)) ^ e₁ * z.1 - (c : ZMod (p ^ r)) * y, y), hmem z.1 z.2⟩)
    (fun _ _ ↦ by
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add] <;> ring)

private lemma kerParamHom_fst {p η r e₁ e₂ : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hmem : KerParamMem p η r e₁ e₂ a b κ) (x' y' : ZMod (p ^ r)) :
    (kerParamHom hmem (x', y')).1.1 = (p : ZMod (p ^ r)) ^ e₁ * x' -
      (shearCoeffA p η r a b κ : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) * x' +
          (p : ZMod (p ^ r)) ^ (r - η) * y') := rfl

private lemma kerParamHom_snd {p η r e₁ e₂ : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hmem : KerParamMem p η r e₁ e₂ a b κ) (x' y' : ZMod (p ^ r)) :
    (kerParamHom hmem (x', y')).1.2 =
      (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) * x' +
        (p : ZMod (p ^ r)) ^ (r - η) * y' := rfl

private lemma kerParamHom_inj_nat {p η r e₁ e₂ : ℕ} [Fact p.Prime] (hηr : η < r) (he₁ : e₁ ≤ r)
    {a b κ : ZMod (p ^ r)} {hmem : KerParamMem p η r e₁ e₂ a b κ}
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : x₁ < p ^ (r - e₁)) (hy₁ : y₁ < p ^ η)
    (hx₂ : x₂ < p ^ (r - e₁)) (hy₂ : y₂ < p ^ η)
    (heq : kerParamHom hmem ((x₁ : ZMod (p ^ r)), (y₁ : ZMod (p ^ r))) =
      kerParamHom hmem ((x₂ : ZMod (p ^ r)), (y₂ : ZMod (p ^ r)))) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp : p.Prime := Fact.out
  have h1 := congrArg (fun z ↦ z.1.1) heq
  have h2 := congrArg (fun z ↦ z.1.2) heq
  rw [kerParamHom_fst, kerParamHom_fst] at h1
  rw [kerParamHom_snd, kerParamHom_snd] at h2
  have hx_eq : (p : ZMod (p ^ r)) ^ e₁ * (x₁ : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ e₁ * (x₂ : ZMod (p ^ r)) := by
    rw [h2] at h1; exact sub_left_inj.mp h1
  have hxx : x₁ = x₂ := eq_of_pow_mul_natCast_eq_qβ hp he₁ hx₁ hx₂ hx_eq
  subst hxx
  have hy_eq : (p : ZMod (p ^ r)) ^ (r - η) * (y₁ : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ (r - η) * (y₂ : ZMod (p ^ r)) := add_left_cancel h2
  have hyy : y₁ = y₂ := eq_of_pow_mul_natCast_eq_qβ hp (Nat.sub_le r _)
    (by rwa [Nat.sub_sub_self hηr.le]) (by rwa [Nat.sub_sub_self hηr.le]) hy_eq
  exact ⟨rfl, hyy⟩

private lemma natCard_ker_of_kerParamHom {p η r e₁ e₂ : ℕ} [Fact p.Prime] (hηr : η < r)
    (he₁ : e₁ ≤ r) {a b κ : ZMod (p ^ r)} {hmem : KerParamMem p η r e₁ e₂ a b κ}
    (hsurj : ∀ z, ∃ x' y' : ℕ, x' < p ^ (r - e₁) ∧ y' < p ^ η ∧
      kerParamHom hmem ((x' : ZMod (p ^ r)), (y' : ZMod (p ^ r))) = z) :
    Nat.card ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) =
      p ^ (r - e₁ + η) := by
  let f : Fin (p ^ (r - e₁)) × Fin (p ^ η) →
      ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) :=
    fun ⟨x', y'⟩ ↦ kerParamHom hmem ((x'.1 : ZMod (p ^ r)), (y'.1 : ZMod (p ^ r)))
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := kerParamHom_inj_nat hηr he₁ hx₁ hy₁ hx₂ hy₂ h; rfl
    · obtain ⟨x', y', hx', hy', hz⟩ := hsurj z; exact ⟨(⟨x', hx'⟩, ⟨y', hy'⟩), hz⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_fin, Nat.card_fin,
    pow_add]

private lemma isCompleteCosetRepSet_of_kerParamHom {p η r e₁ e₂ : ℕ} [Fact p.Prime] (hηr : η < r)
    (he₁ : e₁ ≤ η) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hmem : KerParamMem p η r e₁ e₂ a b (kappaUnit p r a b : ZMod (p ^ r)))
    (hcardK : Nat.card ↥((tildeT1A (p ^ η) (mulEnd a)
          (shearCoeffA p η r a b (kappaUnit p r a b : ZMod (p ^ r)))).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b)
          (shearCoeffA p η r a b (kappaUnit p r a b : ZMod (p ^ r)))).ker) = p ^ (r - e₁ + η)) :
    IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (η - e₁) ∧ z₂ < p ^ qParam p r a b ∧
        x = ((p : ZMod (p ^ r)) ^ e₁ * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by
  have hp : p.Prime := Fact.out
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  set c := shearCoeffA p η r a b κ
  set K := (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker
  set L := (tildeSA (p ^ η) (mulEnd a) (mulEnd b) c).range
  set K' : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
    { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (η - e₁) ∧ z₂ < p ^ qParam p r a b ∧
      x = (kerParamHom hmem ((z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))).1 }
  have hRK : K' ⊆ K := by
    rintro _ ⟨z₁, z₂, _, _, rfl⟩
    exact (kerParamHom hmem ((z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))).2
  have hcardK' : Nat.card K' = p ^ (η - e₁ + qParam p r a b) := by
    let f : Fin (p ^ (η - e₁)) × Fin (p ^ qParam p r a b) → K' := fun ⟨z₁, z₂⟩ ↦
      ⟨(kerParamHom hmem ((z₁.1 : ZMod (p ^ r)), (z₂.1 : ZMod (p ^ r)))).1,
        ⟨z₁.1, z₂.1, z₁.2, z₂.2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ h ↦ ?_, fun y ↦ ?_⟩
      · have hval : (kerParamHom hmem ((z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))).1 =
            (kerParamHom hmem ((w₁ : ZMod (p ^ r)), (w₂ : ZMod (p ^ r)))).1 := by
          dsimp only [f] at h; exact Subtype.mk.inj h
        obtain ⟨rfl, rfl⟩ := kerParamHom_inj_nat hηr (by omega)
          (lt_of_lt_of_le hz₁ (Nat.pow_le_pow_right hp.pos (by omega)))
          (lt_of_lt_of_le hz₂ (Nat.pow_le_pow_right hp.pos (by omega)))
          (lt_of_lt_of_le hw₁ (Nat.pow_le_pow_right hp.pos (by omega)))
          (lt_of_lt_of_le hw₂ (Nat.pow_le_pow_right hp.pos (by omega))) (Subtype.ext hval)
        rfl
      · rcases y with ⟨_, z₁, z₂, hz₁, hz₂, rfl⟩
        exact ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_fin, Nat.card_fin,
      pow_add]
  have hrep : IsCompleteCosetRepSet K L K' := by
    refine isCompleteCosetRepSet_of_card (range_tildeSA_le_ker_tildeA_subsec22_lt hadm) hRK ?_ ?_
    · rw [hcardK', natCard_range_tildeSA_subsec22_lt hadm hqη hκ, hcardK, ← pow_add]
      congr 1; omega
    · rintro _ ⟨z₁, z₂, hz₁, hz₂, rfl⟩ _ ⟨w₁, w₂, hw₁, hw₂, rfl⟩ hdiff
      obtain ⟨t, ht⟩ := hdiff
      rw [tildeSA_eq_subsec22_lt hadm hqη hκ] at ht
      have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      rw [Prod.fst_sub, kerParamHom_fst, kerParamHom_fst] at h1
      rw [Prod.snd_sub, kerParamHom_snd, kerParamHom_snd] at h2
      set y₁ := (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) *
        (z₁ : ZMod (p ^ r)) + (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))
      set y₂ := (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) *
        (w₁ : ZMod (p ^ r)) + (p : ZMod (p ^ r)) ^ (r - η) * (w₂ : ZMod (p ^ r))
      have hcy : (c : ZMod (p ^ r)) * (y₁ - y₂) = (p : ZMod (p ^ r)) ^ η * t := by
        rw [← h2, shearCoeffA_cast,
          show (p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ *
            ((p : ZMod (p ^ r)) ^ qParam p r a b *
              (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t) =
            (((p : ZMod (p ^ r)) ^ (η - qParam p r a b) *
              (p : ZMod (p ^ r)) ^ qParam p r a b) * κ *
              (kDoublePrimeUnit p r a b : ZMod (p ^ r))) * t by ring,
          ← pow_add, Nat.sub_add_cancel hqη.le, hκ]
      have hpx : (p : ZMod (p ^ r)) ^ e₁ * ((z₁ : ZMod (p ^ r)) - (w₁ : ZMod (p ^ r))) =
          (p : ZMod (p ^ r)) ^ η * t := by
        have h1' : (p : ZMod (p ^ r)) ^ e₁ * (z₁ : ZMod (p ^ r)) -
            (p : ZMod (p ^ r)) ^ e₁ * (w₁ : ZMod (p ^ r)) -
            (c : ZMod (p ^ r)) * (y₁ - y₂) = 0 := by
          have hring : (p : ZMod (p ^ r)) ^ e₁ * (z₁ : ZMod (p ^ r)) -
              (p : ZMod (p ^ r)) ^ e₁ * (w₁ : ZMod (p ^ r)) - (c : ZMod (p ^ r)) * (y₁ - y₂) =
              ((p : ZMod (p ^ r)) ^ e₁ * (z₁ : ZMod (p ^ r)) - (c : ZMod (p ^ r)) * y₁) -
                ((p : ZMod (p ^ r)) ^ e₁ * (w₁ : ZMod (p ^ r)) - (c : ZMod (p ^ r)) * y₂) := by
            ring
          rw [hring]; exact h1.symm
        rw [← mul_sub, hcy, sub_eq_zero] at h1'
        exact h1'
      have hpv1 : η - e₁ ≤ ZMod.pVal p r ((z₁ : ZMod (p ^ r)) - (w₁ : ZMod (p ^ r))) := by
        have h := congrArg (ZMod.pVal p r) hpx
        rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp,
          ZMod.pVal_pow hp] at h
        omega
      have hzw1 : z₁ = w₁ := eq_of_le_pVal_natCast_sub_qβ hp (by omega) hz₁ hw₁ hpv1
      subst hzw1
      have hpηt : (p : ZMod (p ^ r)) ^ η * t = 0 := by rw [← hpx, sub_self, mul_zero]
      have ht_pv : r - η ≤ ZMod.pVal p r t := by
        have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp ((p : ZMod (p ^ r)) ^ η) t).mp hpηt
        rw [ZMod.pVal_pow hp] at h; omega
      have hpy : (p : ZMod (p ^ r)) ^ (r - η) * ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r))) =
          (p : ZMod (p ^ r)) ^ qParam p r a b *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t := by
        calc _ = y₁ - y₂ := by dsimp [y₁, y₂]; ring
          _ = _ := h2.symm
      have hpv2 : qParam p r a b ≤ ZMod.pVal p r ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r))) := by
        have h := congrArg (ZMod.pVal p r) hpy
        rw [show (p : ZMod (p ^ r)) ^ qParam p r a b *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t =
          ((p : ZMod (p ^ r)) ^ qParam p r a b * t) *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) by ring,
          ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_mul_eq_min hp,
          ZMod.pVal_pow hp, ZMod.pVal_pow hp] at h
        omega
      rw [eq_of_le_pVal_natCast_sub_qβ hp (by omega) hz₂ hw₂ hpv2]
  have hmapped := hrep.map_PhiA
  rw [← T1Zp_def, ← T2Zp_def, ← SZp_def] at hmapped
  have hset : PhiA (ZMod (p ^ r)) c '' K' =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (η - e₁) ∧ z₂ < p ^ qParam p r a b ∧
        x = ((p : ZMod (p ^ r)) ^ e₁ * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ e₂ * (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, PhiA_apply, zsmul_eq_mul]
    constructor
    · rintro ⟨_, ⟨z₁, z₂, hz₁, hz₂, rfl⟩, huv⟩
      refine ⟨z₁, z₂, hz₁, hz₂, ?_⟩
      rw [kerParamHom_fst, kerParamHom_snd, sub_add_cancel] at huv
      exact huv.symm
    · rintro ⟨z₁, z₂, hz₁, hz₂, huv⟩
      refine ⟨(kerParamHom hmem ((z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))).1,
        ⟨z₁, z₂, hz₁, hz₂, rfl⟩, ?_⟩
      rw [kerParamHom_fst, kerParamHom_snd, sub_add_cancel]
      exact huv.symm
  rwa [hset] at hmapped

private noncomputable def h2ModelZp_equiv_of_kerParamHom {p η r e₁ e₂ M : ℕ} [Fact p.Prime]
    (hηr : η < r) (he₁ : e₁ ≤ r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hN : r - qParam p r a b ≤ r - e₁ + η)
    (hmem : KerParamMem p η r e₁ e₂ a b (kappaUnit p r a b : ZMod (p ^ r)))
    (hsurj : ∀ z, ∃ x' y' : ℕ, x' < p ^ (r - e₁) ∧ y' < p ^ η ∧
      kerParamHom hmem ((x' : ZMod (p ^ r)), (y' : ZMod (p ^ r))) = z)
    (hnsmul : ∀ x' y' : ZMod (p ^ r),
      r - ZMod.pVal p r (kerParamHom hmem (x', y')).1.1 ≤ M ∧
        qParam p r a b - ZMod.pVal p r (kerParamHom hmem (x', y')).1.2 ≤ M)
    (hex : ∃ x' y' : ZMod (p ^ r),
      max (r - ZMod.pVal p r (kerParamHom hmem (x', y')).1.1)
        (qParam p r a b - ZMod.pVal p r (kerParamHom hmem (x', y')).1.2) = M) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ M) × ZMod (p ^ (r - e₁ + η - (r - qParam p r a b) - M)) := by
  have hp : p.Prime := Fact.out
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  set c := shearCoeffA p η r a b κ
  set K := (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker
  set L := (tildeSA (p ^ η) (mulEnd a) (mulEnd b) c).range
  set Q := ↥K ⧸ L.comap K.subtype
  let ψ := kerParamHom hmem
  let f : ZMod (p ^ r) × ZMod (p ^ r) →+ Q := (QuotientAddGroup.mk' (L.comap K.subtype)).comp ψ
  have hf_surj : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective _).comp fun z ↦ by
      obtain ⟨x', y', _, _, h⟩ := hsurj z
      exact ⟨((x' : ZMod (p ^ r)), (y' : ZMod (p ^ r))), h⟩
  have hcardK : Nat.card K = p ^ (r - e₁ + η) := natCard_ker_of_kerParamHom hηr he₁ hsurj
  have hcardQ : Nat.card Q = p ^ (r - e₁ + η - (r - qParam p r a b)) :=
    natCard_quotient_tildeA_subsec22_lt hadm hqη hκ hcardK hN
  have hnsmul' : ∀ g : Q, p ^ M • g = 0 := by
    intro g
    obtain ⟨⟨x', y'⟩, rfl⟩ := hf_surj g
    change p ^ M • QuotientAddGroup.mk (ψ (x', y')) = 0
    rw [pow_nsmul_mk_eq_zero_iff_subsec22_lt hadm hqη hκ _ M]
    exact hnsmul x' y'
  have hex' : ∃ g : Q, addOrderOf g = p ^ M := by
    obtain ⟨x', y', hmax⟩ := hex
    refine ⟨QuotientAddGroup.mk (ψ (x', y')), ?_⟩
    rw [addOrderOf_mk_eq_prime_pow_subsec22_lt hadm hqη hκ, hmax]
  have hstruc := AddCommGroup.addEquiv_zmod_prime_pow_prod_of_surjective_prod_zmod hp f hf_surj
    hcardQ hnsmul' hex'
  exact (PhiABarEquiv (p ^ η) (mulEnd a) (mulEnd b) c).symm.trans (Classical.choice hstruc.2.2)

/-! ### Invariance and exact value of $v_p(1 - \kappa k')$ -/

/-- Choice independence of $\min(v_p(1 - \kappa k'), d)$ for $d \le r - \eta$: any two
$\kappa_1, \kappa_2 \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying $p^\eta \kappa_i k'' = p^\eta$
satisfy $r - \eta \le v_p(\kappa_1 - \kappa_2)$, hence yield the same truncated valuation
$\min(v_p(1 - \kappa_i k'), d)$. -/
theorem pVal_one_sub_mul_kPrime_min_eq {p η r d : ℕ} [Fact p.Prime] (hηr : η < r)
    (hd : d ≤ r - η) {a b κ₁ κ₂ : ZMod (p ^ r)}
    (hκ₁ : (p : ZMod (p ^ r)) ^ η * κ₁ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hκ₂ : (p : ZMod (p ^ r)) ^ η * κ₂ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    min (ZMod.pVal p r (1 - κ₁ * (kPrimeUnit p r b : ZMod (p ^ r)))) d =
      min (ZMod.pVal p r (1 - κ₂ * (kPrimeUnit p r b : ZMod (p ^ r)))) d := by
  have hp : p.Prime := Fact.out
  have hsub0 : (p : ZMod (p ^ r)) ^ η * ((κ₂ - κ₁) * (kDoublePrimeUnit p r a b : ZMod (p ^ r))) =
      0 := by
    calc (p : ZMod (p ^ r)) ^ η * ((κ₂ - κ₁) * (kDoublePrimeUnit p r a b : ZMod (p ^ r)))
        = (p : ZMod (p ^ r)) ^ η * κ₂ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
          (p : ZMod (p ^ r)) ^ η * κ₁ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) := by ring
      _ = 0 := by rw [hκ₂, hκ₁, sub_self]
  have hdiff : r - η ≤ ZMod.pVal p r (κ₂ - κ₁) := by
    have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp ((p : ZMod (p ^ r)) ^ η) _).mp hsub0
    rw [ZMod.pVal_pow hp, ZMod.pVal_mul_unit hp] at h
    omega
  refine pVal_min_eq_of_le_pVal_sub hp ?_
  rw [show (1 - κ₁ * (kPrimeUnit p r b : ZMod (p ^ r))) -
        (1 - κ₂ * (kPrimeUnit p r b : ZMod (p ^ r))) =
      (κ₂ - κ₁) * (kPrimeUnit p r b : ZMod (p ^ r)) by ring,
    ZMod.pVal_mul_unit hp]
  omega

/-- Choice independence in Subcase 4 ($q' \le r - \eta + \beta$):
$\min(v_p(1 - \kappa k'), q' - \beta)$ is independent of the choice of $\kappa$ satisfying
$p^\eta \kappa k'' = p^\eta$. -/
theorem pVal_one_sub_mul_kPrime_min_q'_sub_β_eq {p η r : ℕ} [Fact p.Prime] (hηr : η < r)
    {a b κ₁ κ₂ : ZMod (p ^ r)} (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b)
    (hκ₁ : (p : ZMod (p ^ r)) ^ η * κ₁ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hκ₂ : (p : ZMod (p ^ r)) ^ η * κ₂ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    min (ZMod.pVal p r (1 - κ₁ * (kPrimeUnit p r b : ZMod (p ^ r))))
        (qPrimeParam p r a b - betaParam p r b) =
      min (ZMod.pVal p r (1 - κ₂ * (kPrimeUnit p r b : ZMod (p ^ r))))
        (qPrimeParam p r a b - betaParam p r b) :=
  pVal_one_sub_mul_kPrime_min_eq hηr (by omega) hκ₁ hκ₂

/-- Choice independence in Subcase 5: $\min(v_p(1 - \kappa k'), r - \eta)$ is independent of the
choice of $\kappa$ satisfying $p^\eta \kappa k'' = p^\eta$. -/
theorem pVal_one_sub_mul_kPrime_min_r_sub_η_eq {p η r : ℕ} [Fact p.Prime] (hηr : η < r)
    {a b κ₁ κ₂ : ZMod (p ^ r)}
    (hκ₁ : (p : ZMod (p ^ r)) ^ η * κ₁ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hκ₂ : (p : ZMod (p ^ r)) ^ η * κ₂ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    min (ZMod.pVal p r (1 - κ₁ * (kPrimeUnit p r b : ZMod (p ^ r)))) (r - η) =
      min (ZMod.pVal p r (1 - κ₂ * (kPrimeUnit p r b : ZMod (p ^ r)))) (r - η) :=
  pVal_one_sub_mul_kPrime_min_eq hηr le_rfl hκ₁ hκ₂

/-- Structural valuation identity for $q = \beta < q'$: when $p$ is odd, $\eta < r$, $(a, b)$ is
admissible, $q < \eta$, $q = \beta < q'$, and $p^\eta \kappa k'' = p^\eta$, we always have
$k'' \equiv 2 k' \pmod p$ and hence $v_p(1 - \kappa k') = 0$. Consequently, Case a always holds
in both Subcase 4 ($v = 0 < q' - \beta$) and Subcase 5 ($v = 0 < r - \eta$). -/
theorem pVal_one_sub_kappa_mul_kPrime_eq_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    ZMod.pVal p r (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) = 0 := by
  have hp : p.Prime := Fact.out
  have hreg := subsec22Regime_of_odd_lt_qβ hodd hηr
  obtain ⟨_, hβ_eq_m, h2β, _⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  have hba1_zero : b * (a - 1) = 0 := by
    rw [mul_eq_zero_iff_sub_pVal_le_qβ hp, ← betaParam_def p r b,
      pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg (isAdmissiblePrimePowerPair_iff.mp hadm).1]
    omega
  have ha_eq : a - 1 = (p : ZMod (p ^ r)) ^ betaParam p r b * (sUnit22 p r a : ZMod (p ^ r)) := by
    have h := a_eq_one_add_pow_uParam22_mul_sUnit22 hreg
      (isAdmissiblePrimePowerPair_iff.mp hadm).1
    rw [show a - 1 = (1 + (p : ZMod (p ^ r)) ^ (r - η + uParam22 p η r a) *
      (sUnit22 p r a : ZMod (p ^ r))) - 1 by rw [← h], add_sub_cancel_left, ← hβ_eq_m]
  have hsub_ge : 1 ≤ ZMod.pVal p r ((kPrimeUnit p r b : ZMod (p ^ r)) -
      (sUnit22 p r a : ZMod (p ^ r))) := by
    have hq'_eq : b * a - a + 1 = (p : ZMod (p ^ r)) ^ betaParam p r b *
        ((kPrimeUnit p r b : ZMod (p ^ r)) - (sUnit22 p r a : ZMod (p ^ r))) := by
      rw [mul_sub, b_eq_pow_betaParam_mul_kPrimeUnit b, ← ha_eq,
        show b * a - a + 1 = b * (a - 1) + (b - (a - 1)) by ring, hba1_zero, zero_add]
    have hq' : qPrimeParam p r a b = ZMod.pVal p r ((p : ZMod (p ^ r)) ^ betaParam p r b *
        ((kPrimeUnit p r b : ZMod (p ^ r)) - (sUnit22 p r a : ZMod (p ^ r)))) := by
      rw [qPrimeParam_def, hq'_eq]
    rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp] at hq'
    omega
  have hk''_ge : 1 ≤ ZMod.pVal p r ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
      2 * (kPrimeUnit p r b : ZMod (p ^ r))) := by
    have hsum0 : (p : ZMod (p ^ r)) ^ betaParam p r b *
        ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
          ((kPrimeUnit p r b : ZMod (p ^ r)) + (sUnit22 p r a : ZMod (p ^ r)))) = 0 := by
      rw [mul_sub, mul_add, ← hq_eq_β, ← ba_add_a_sub_one_eq, hq_eq_β,
        b_eq_pow_betaParam_mul_kPrimeUnit b, ← ha_eq,
        show b * a + a - 1 - (b + (a - 1)) = b * (a - 1) by ring, hba1_zero]
    have h1 : r - betaParam p r b ≤ ZMod.pVal p r ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
        ((kPrimeUnit p r b : ZMod (p ^ r)) + (sUnit22 p r a : ZMod (p ^ r)))) := by
      have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp
        ((p : ZMod (p ^ r)) ^ betaParam p r b) _).mp hsum0
      rw [ZMod.pVal_pow hp] at h; omega
    have h2 := ZMod.pVal_sub_ge_min hp
      ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
        ((kPrimeUnit p r b : ZMod (p ^ r)) + (sUnit22 p r a : ZMod (p ^ r))))
      ((kPrimeUnit p r b : ZMod (p ^ r)) - (sUnit22 p r a : ZMod (p ^ r)))
    rw [show (kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
          ((kPrimeUnit p r b : ZMod (p ^ r)) + (sUnit22 p r a : ZMod (p ^ r))) -
          ((kPrimeUnit p r b : ZMod (p ^ r)) - (sUnit22 p r a : ZMod (p ^ r))) =
        (kDoublePrimeUnit p r a b : ZMod (p ^ r)) - 2 * (kPrimeUnit p r b : ZMod (p ^ r))
      by ring] at h2
    omega
  have hκk''_ge : 1 ≤ ZMod.pVal p r (1 - κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r))) := by
    have h0 : (p : ZMod (p ^ r)) ^ η *
        (1 - κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r))) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hκ, sub_self]
    have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp ((p : ZMod (p ^ r)) ^ η) _).mp h0
    rw [ZMod.pVal_pow hp] at h; omega
  have h2_ge : 1 ≤ ZMod.pVal p r (2 * (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) - 1) := by
    have hid : 2 * (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) - 1 =
        (1 - κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r))) +
          κ * ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
            2 * (kPrimeUnit p r b : ZMod (p ^ r))) := by ring
    rw [hid]
    have hadd := ZMod.pVal_add_ge_min hp (1 - κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)))
      (κ * ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) - 2 * (kPrimeUnit p r b : ZMod (p ^ r))))
    have hmul : 1 ≤ ZMod.pVal p r (κ * ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) -
        2 * (kPrimeUnit p r b : ZMod (p ^ r)))) := by
      rw [ZMod.pVal_mul_eq_min hp]; omega
    omega
  have hu2 : IsUnit (2 : ZMod (p ^ r)) := isUnit_two_zmod_pow_qβ hp hodd
  have hpv1 : ZMod.pVal p r (1 : ZMod (p ^ r)) = 0 :=
    (ZMod.pVal_eq_zero_iff_isUnit hp).mpr isUnit_one
  have hpv_two_mul : ZMod.pVal p r (2 * (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r)))) =
      ZMod.pVal p r (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) := by
    rw [mul_comm, show (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * 2 =
        (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * (hu2.unit : ZMod (p ^ r)) by
      rw [IsUnit.unit_spec], ZMod.pVal_mul_unit hp]
  have hsub := ZMod.pVal_sub_ge_min hp (2 * (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))))
    (2 * (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) - 1)
  rw [sub_sub_cancel, hpv1, hpv_two_mul] at hsub
  omega

/-! ### Subcase 4: $q = \beta < q'$ and $q' \le r - \eta + \beta$ -/

/-- Parameter set for Subcase 4 ($q = \beta < q'$ and $q' \le r - \eta + \beta$):
$\{(p^{r - q'} z_1, p^{r + \beta - q' - \eta} k' z_1 + p^{r - \eta} z_2) :
0 \le z_1 < p^{q' + \eta - r},\, 0 \le z_2 < p^q\}$. -/
noncomputable def paramSet22_lt_q_eq_β_le (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (qPrimeParam p r a b + η - r) ∧ z₂ < p ^ qParam p r a b ∧
      x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
          (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) }

/-- Definitional unfolding of `paramSet22_lt_q_eq_β_le`. -/
theorem paramSet22_lt_q_eq_β_le_def (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    paramSet22_lt_q_eq_β_le p η r a b =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (qPrimeParam p r a b + η - r) ∧ z₂ < p ^ qParam p r a b ∧
          x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
            (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
              (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
            (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by rfl

/-- Membership characterization for `paramSet22_lt_q_eq_β_le`. -/
@[simp, grind =]
theorem mem_paramSet22_lt_q_eq_β_le_iff {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    {x : ZMod (p ^ r) × ZMod (p ^ r)} :
    x ∈ paramSet22_lt_q_eq_β_le p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ (qPrimeParam p r a b + η - r) ∧ z₂ < p ^ qParam p r a b ∧
        x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
            (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

private lemma kerParamLe_mem {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b) (x' y' : ZMod (p ^ r)) :
    let c := shearCoeffA p η r a b κ
    let y := (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
        (kPrimeUnit p r b : ZMod (p ^ r)) * x' + (p : ZMod (p ^ r)) ^ (r - η) * y'
    ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * x' - (c : ZMod (p ^ r)) * y, y) ∈
      (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker := by
  have hp : p.Prime := Fact.out
  have hq'_le_r : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hq'_pv : qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) :=
    qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta (subsec22Regime_of_odd_lt_qβ hodd hηr) hadm hqη
  dsimp only
  rw [mem_ker_tildeA_subsec22_lt_iff_t2 hodd hηr hadm hqη hκ, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [mul_eq_zero_iff_sub_pVal_le_qβ hp, ← hq'_pv, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
    omega
  · have hpr0 : (p : ZMod (p ^ r)) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add,
      show η + (r + betaParam p r b - qPrimeParam p r a b - η) =
        betaParam p r b + (r - qPrimeParam p r a b) by omega,
      ← mul_assoc ((p : ZMod (p ^ r)) ^ η), ← pow_add, Nat.add_sub_cancel' hηr.le, hpr0,
      zero_mul, add_zero, pow_add,
      show (p : ZMod (p ^ r)) ^ betaParam p r b * (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) *
          (kPrimeUnit p r b : ZMod (p ^ r)) * x' =
        ((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))) *
          ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * x') by ring,
      b_eq_pow_betaParam_mul_kPrimeUnit b, sub_self]

private lemma kerParamLe_surj_nat {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b)
    (z : ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker)) :
    ∃ x' y' : ℕ, x' < p ^ (r - (r - qPrimeParam p r a b)) ∧ y' < p ^ η ∧
      kerParamHom (kerParamLe_mem hodd hηr hadm hqη hκ hq'_le)
        ((x' : ZMod (p ^ r)), (y' : ZMod (p ^ r))) = z := by
  have hp : p.Prime := Fact.out
  have hq'_le_r : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hq'_pv : qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) :=
    qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta (subsec22Regime_of_odd_lt_qβ hodd hηr) hadm hqη
  let c := shearCoeffA p η r a b κ
  obtain ⟨h1, h2⟩ := (mem_ker_tildeA_subsec22_lt_iff_t2 hodd hηr hadm hqη hκ z.1.1 z.1.2).mp z.2
  have hcyx_pv : r - qPrimeParam p r a b ≤
      ZMod.pVal p r ((c : ZMod (p ^ r)) * z.1.2 + z.1.1) := by
    have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp (b - a + 1) _).mp h1
    rwa [← hq'_pv] at h
  obtain ⟨x', hx'_lt, hx'_eq⟩ := exists_nat_lt_pow_mul_eq hp (Nat.sub_le r _) hcyx_pv
  have hy_sub_zero : (p : ZMod (p ^ r)) ^ η * (z.1.2 -
      (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
        (kPrimeUnit p r b : ZMod (p ^ r)) * (x' : ZMod (p ^ r))) = 0 := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add,
      show η + (r + betaParam p r b - qPrimeParam p r a b - η) =
        betaParam p r b + (r - qPrimeParam p r a b) by omega,
      pow_add, show (p : ZMod (p ^ r)) ^ betaParam p r b *
        (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) *
        (kPrimeUnit p r b : ZMod (p ^ r)) * (x' : ZMod (p ^ r)) =
        ((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))) *
          ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (x' : ZMod (p ^ r))) by ring,
      b_eq_pow_betaParam_mul_kPrimeUnit b, ← hx'_eq]
    exact h2
  have hy_pv : r - η ≤ ZMod.pVal p r (z.1.2 -
      (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
        (kPrimeUnit p r b : ZMod (p ^ r)) * (x' : ZMod (p ^ r))) := by
    have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp ((p : ZMod (p ^ r)) ^ η) _).mp hy_sub_zero
    rw [ZMod.pVal_pow hp] at h; omega
  obtain ⟨y', hy'_lt, hy'_eq⟩ := exists_nat_lt_pow_mul_eq hp (Nat.sub_le r _) hy_pv
  rw [Nat.sub_sub_self hηr.le] at hy'_lt
  refine ⟨x', y', hx'_lt, hy'_lt, ?_⟩
  have hy_eq : (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
      (kPrimeUnit p r b : ZMod (p ^ r)) * (x' : ZMod (p ^ r)) +
      (p : ZMod (p ^ r)) ^ (r - η) * (y' : ZMod (p ^ r)) = z.1.2 := by
    rw [← hy'_eq]; ring
  apply Subtype.ext; apply Prod.ext
  · rw [kerParamHom_fst, hy_eq, ← hx'_eq]; dsimp only [c]; ring
  · rw [kerParamHom_snd, hy_eq]

/-- Theorem `\label{prop 4.10'}` Third Case, Subcase 4 ($p$ odd, $\eta < r$, $q < \eta$,
$q = \beta < q'$, and $q' \le r - \eta + \beta$): $a \ne 1$, $r - q = \eta - u$, and
`paramSet22_lt_q_eq_β_le p η r a b` is a complete irredundant set of coset representatives of
$\ker T_1 \cap \ker T_2$ modulo $\mathrm{Im}(S)$. -/
theorem theorem_prop_4_10_prime_lt_q_eq_β_le {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b) :
    a ≠ 1 ∧ r - qParam p r a b = η - uParam22 p η r a ∧
      IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
        (paramSet22_lt_q_eq_β_le p η r a b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hne, hβ_eq_m, _, hβη⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  have hq'_le_r : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  refine ⟨hne, by omega, ?_⟩
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have hmem := kerParamLe_mem hodd hηr hadm hqη hκ hq'_le
  have hcardK := natCard_ker_of_kerParamHom hηr (Nat.sub_le r _)
    (kerParamLe_surj_nat hodd hηr hadm hqη hκ hq'_le)
  have hrep := isCompleteCosetRepSet_of_kerParamHom hηr (by omega) hadm hqη hmem hcardK
  rw [show η - (r - qPrimeParam p r a b) = qPrimeParam p r a b + η - r by omega,
    ← paramSet22_lt_q_eq_β_le_def] at hrep
  exact hrep

private lemma kerParamLeHom_coords_eq {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b) (x' y' : ZMod (p ^ r)) :
    (kerParamHom (kerParamLe_mem hodd hηr hadm hqη hκ hq'_le) (x', y')).1.1 =
        (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) *
          ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * x' -
            (p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * κ * y') ∧
      (kerParamHom (kerParamLe_mem hodd hηr hadm hqη hκ hq'_le) (x', y')).1.2 =
        (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
          ((kPrimeUnit p r b : ZMod (p ^ r)) * x' +
            (p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * y') := by
  have hp : p.Prime := Fact.out
  have hq'_le_r : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  refine ⟨?_, ?_⟩
  · rw [kerParamHom_fst, shearCoeffA_cast, hq_eq_β, mul_add]
    have h1 : (p : ZMod (p ^ r)) ^ (η - betaParam p r b) * κ *
        ((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
          (kPrimeUnit p r b : ZMod (p ^ r)) * x') =
        (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) *
          (κ * (kPrimeUnit p r b : ZMod (p ^ r)) * x') := by
      calc _ = ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) *
            (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η)) *
            (κ * (kPrimeUnit p r b : ZMod (p ^ r)) * x') := by ring
        _ = _ := by rw [← pow_add]; congr 2; omega
    have h2 : (p : ZMod (p ^ r)) ^ (η - betaParam p r b) * κ *
        ((p : ZMod (p ^ r)) ^ (r - η) * y') =
        (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) *
          ((p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * κ * y') := by
      calc _ = ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (p : ZMod (p ^ r)) ^ (r - η)) *
            (κ * y') := by ring
        _ = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) *
            (p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b)) * (κ * y') := by
          rw [← pow_add, ← pow_add]; congr 2; omega
        _ = _ := by ring
    rw [h1, h2]; ring
  · rw [kerParamHom_snd, mul_add, ← mul_assoc, ← mul_assoc ((p : ZMod (p ^ r)) ^ _), ← pow_add,
      show r + betaParam p r b - qPrimeParam p r a b - η +
        (qPrimeParam p r a b - betaParam p r b) = r - η by omega]

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in Subcase 4, Case a ($q = \beta < q'$, $q' \le r - \eta + \beta$, and
$v = v_p(1 - \kappa k') < q' - \beta$):
$H^2 \simeq_+ \mathbb{Z}_{p^{\max(q' + \eta - r, q' - v)}} \times
\mathbb{Z}_{p^{q' + \eta - r + q - \max(q' + \eta - r, q' - v)}}$. -/
noncomputable def h2ModelZp_lt_q_eq_β_le_lt_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b)
    (hv : ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
        (kPrimeUnit p r b : ZMod (p ^ r))) < qPrimeParam p r a b - betaParam p r b) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ max (qPrimeParam p r a b + η - r)
        (qPrimeParam p r a b - ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
          (kPrimeUnit p r b : ZMod (p ^ r))))) ×
      ZMod (p ^ (qPrimeParam p r a b + η - r + qParam p r a b -
        max (qPrimeParam p r a b + η - r)
          (qPrimeParam p r a b - ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
            (kPrimeUnit p r b : ZMod (p ^ r)))))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hβη⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  have hq'_le_r : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  set v := ZMod.pVal p r (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r)))
  set M := max (qPrimeParam p r a b + η - r) (qPrimeParam p r a b - v)
  have hmem := kerParamLe_mem hodd hηr hadm hqη hκ hq'_le
  refine (h2ModelZp_equiv_of_kerParamHom (M := M) hηr (Nat.sub_le r _) hadm hqη (by omega) hmem
    (kerParamLe_surj_nat hodd hηr hadm hqη hκ hq'_le) ?_ ?_).trans
      ((AddEquiv.refl _).prodCongr (zmodAddEquivOfEq_qβ (congrArg (p ^ ·) (by omega))))
  · intro x' y'
    obtain ⟨hx_eq, hy_eq⟩ := kerParamLeHom_coords_eq hodd hηr hadm hqη hq_eq_β hβ_lt_q' hκ hq'_le
      x' y'
    have hxpv : r - qPrimeParam p r a b + v ≤
        ZMod.pVal p r (kerParamHom hmem (x', y')).1.1 := by
      rw [hx_eq, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
      have hterm1 : v ≤ ZMod.pVal p r ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * x') := by
        rw [ZMod.pVal_mul_eq_min hp]; omega
      have hterm2 : qPrimeParam p r a b - betaParam p r b ≤ ZMod.pVal p r
          ((p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * κ * y') := by
        rw [mul_assoc, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
      have hsub := ZMod.pVal_sub_ge_min hp
        ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * x')
        ((p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * κ * y')
      omega
    have hypv : r + betaParam p r b - qPrimeParam p r a b - η ≤
        ZMod.pVal p r (kerParamHom hmem (x', y')).1.2 := by
      rw [hy_eq, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
    exact ⟨by omega, by omega⟩
  · refine ⟨1, 0, ?_⟩
    obtain ⟨hx_eq, hy_eq⟩ := kerParamLeHom_coords_eq hodd hηr hadm hqη hq_eq_β hβ_lt_q' hκ hq'_le
      1 0
    have hxpv : ZMod.pVal p r (kerParamHom hmem (1, 0)).1.1 = r - qPrimeParam p r a b + v := by
      rw [hx_eq, mul_one, mul_zero, sub_zero, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
    have hypv : ZMod.pVal p r (kerParamHom hmem (1, 0)).1.2 =
        r + betaParam p r b - qPrimeParam p r a b - η := by
      rw [hy_eq, mul_one, mul_zero, add_zero, ZMod.pVal_mul_unit hp, ZMod.pVal_pow hp]; omega
    rw [hxpv, hypv]; omega

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in Subcase 4, Case b ($q = \beta < q'$, $q' \le r - \eta + \beta$, and
$q' - \beta \le v_p(1 - \kappa k')$):
$H^2 \simeq_+ \mathbb{Z}_{p^\beta} \times \mathbb{Z}_{p^{q' + \eta - r}}$. -/
noncomputable def h2ModelZp_lt_q_eq_β_le_ge_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hq'_le : qPrimeParam p r a b ≤ r - η + betaParam p r b)
    (hv : qPrimeParam p r a b - betaParam p r b ≤
      ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
        (kPrimeUnit p r b : ZMod (p ^ r)))) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ betaParam p r b) × ZMod (p ^ (qPrimeParam p r a b + η - r)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hβη⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  have hq'_le_r : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have hmem := kerParamLe_mem hodd hηr hadm hqη hκ hq'_le
  refine (h2ModelZp_equiv_of_kerParamHom (M := betaParam p r b) hηr (Nat.sub_le r _) hadm hqη
    (by omega) hmem (kerParamLe_surj_nat hodd hηr hadm hqη hκ hq'_le) ?_ ?_).trans
      ((AddEquiv.refl _).prodCongr (zmodAddEquivOfEq_qβ (congrArg (p ^ ·) (by omega))))
  · intro x' y'
    obtain ⟨hx_eq, hy_eq⟩ := kerParamLeHom_coords_eq hodd hηr hadm hqη hq_eq_β hβ_lt_q' hκ hq'_le
      x' y'
    have hxpv : r - betaParam p r b ≤ ZMod.pVal p r (kerParamHom hmem (x', y')).1.1 := by
      rw [hx_eq, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
      have hterm1 : qPrimeParam p r a b - betaParam p r b ≤
          ZMod.pVal p r ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * x') := by
        rw [ZMod.pVal_mul_eq_min hp]; omega
      have hterm2 : qPrimeParam p r a b - betaParam p r b ≤ ZMod.pVal p r
          ((p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * κ * y') := by
        rw [mul_assoc, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
      have hsub := ZMod.pVal_sub_ge_min hp
        ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * x')
        ((p : ZMod (p ^ r)) ^ (qPrimeParam p r a b - betaParam p r b) * κ * y')
      omega
    have hypv : r + betaParam p r b - qPrimeParam p r a b - η ≤
        ZMod.pVal p r (kerParamHom hmem (x', y')).1.2 := by
      rw [hy_eq, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
    exact ⟨by omega, by omega⟩
  · refine ⟨0, 1, ?_⟩
    obtain ⟨hx_eq, _⟩ := kerParamLeHom_coords_eq hodd hηr hadm hqη hq_eq_β hβ_lt_q' hκ hq'_le 0 1
    have hxpv : ZMod.pVal p r (kerParamHom hmem (0, 1)).1.1 = r - betaParam p r b := by
      rw [hx_eq, mul_zero, zero_sub, mul_one, mul_neg, ZMod.pVal_neg hp, ← mul_assoc, ← pow_add,
        show r - qPrimeParam p r a b + (qPrimeParam p r a b - betaParam p r b) =
          r - betaParam p r b by omega,
        ZMod.pVal_mul_unit hp, ZMod.pVal_pow hp]
      omega
    have hypv : ZMod.pVal p r (kerParamHom hmem (0, 1)).1.2 = r - η := by
      rw [kerParamHom_snd, mul_zero, zero_add, mul_one, ZMod.pVal_pow hp]; omega
    rw [hxpv, hypv]; omega

/-! ### Subcase 5: $q = \beta < q'$ and $r - \eta + \beta < q'$ -/

/-- Parameter set for Subcase 5 ($q = \beta < q'$ and $r - \eta + \beta < q'$):
$\{(p^{\eta - \beta} z_1, k' z_1 + p^{r - \eta} z_2) :
0 \le z_1 < p^\beta,\, 0 \le z_2 < p^\beta\}$. -/
noncomputable def paramSet22_lt_q_eq_β_gt (p η r : ℕ) [Fact p.Prime] (b : ZMod (p ^ r)) :
    Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ betaParam p r b ∧ z₂ < p ^ betaParam p r b ∧
      x = ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (z₁ : ZMod (p ^ r)),
        (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) }

/-- Definitional unfolding of `paramSet22_lt_q_eq_β_gt`. -/
theorem paramSet22_lt_q_eq_β_gt_def (p η r : ℕ) [Fact p.Prime] (b : ZMod (p ^ r)) :
    paramSet22_lt_q_eq_β_gt p η r b =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ betaParam p r b ∧ z₂ < p ^ betaParam p r b ∧
          x = ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (z₁ : ZMod (p ^ r)),
            (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
            (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by rfl

/-- Membership characterization for `paramSet22_lt_q_eq_β_gt`. -/
@[simp, grind =]
theorem mem_paramSet22_lt_q_eq_β_gt_iff {p η r : ℕ} [Fact p.Prime] {b : ZMod (p ^ r)}
    {x : ZMod (p ^ r) × ZMod (p ^ r)} :
    x ∈ paramSet22_lt_q_eq_β_gt p η r b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ betaParam p r b ∧ z₂ < p ^ betaParam p r b ∧
        x = ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (z₁ : ZMod (p ^ r)),
          (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

private lemma kerParamGt_mem {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hgt : r - η + betaParam p r b < qPrimeParam p r a b) (t t' : ZMod (p ^ r)) :
    let c := shearCoeffA p η r a b κ
    let y := (p : ZMod (p ^ r)) ^ 0 * (kPrimeUnit p r b : ZMod (p ^ r)) * t +
      (p : ZMod (p ^ r)) ^ (r - η) * t'
    ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * t - (c : ZMod (p ^ r)) * y, y) ∈
      (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker := by
  have hp : p.Prime := Fact.out
  have hq'_pv : qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) :=
    qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta (subsec22Regime_of_odd_lt_qβ hodd hηr) hadm hqη
  dsimp only
  rw [mem_ker_tildeA_subsec22_lt_iff_t2 hodd hηr hadm hqη hκ, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [mul_eq_zero_iff_sub_pVal_le_qβ hp, ← hq'_pv, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
    omega
  · have hpr0 : (p : ZMod (p ^ r)) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hpow : (p : ZMod (p ^ r)) ^ η = (p : ZMod (p ^ r)) ^ betaParam p r b *
        (p : ZMod (p ^ r)) ^ (η - betaParam p r b) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hterm : (p : ZMod (p ^ r)) ^ η * ((kPrimeUnit p r b : ZMod (p ^ r)) * t) =
        b * ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * t) := by
      rw [hpow]
      calc _ = ((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))) *
            ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * t) := by ring
        _ = _ := by rw [b_eq_pow_betaParam_mul_kPrimeUnit b]
    rw [pow_zero, one_mul, mul_add, hterm, ← mul_assoc ((p : ZMod (p ^ r)) ^ η), ← pow_add,
      Nat.add_sub_cancel' hηr.le, hpr0, zero_mul, add_zero, sub_self]

private lemma kerParamGt_surj_nat {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hgt : r - η + betaParam p r b < qPrimeParam p r a b)
    (z : ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker)) :
    ∃ t t' : ℕ, t < p ^ (r - (η - betaParam p r b)) ∧ t' < p ^ η ∧
      kerParamHom (kerParamGt_mem hodd hηr hadm hqη hq_eq_β hκ hgt)
        ((t : ZMod (p ^ r)), (t' : ZMod (p ^ r))) = z := by
  have hp : p.Prime := Fact.out
  let c := shearCoeffA p η r a b κ
  obtain ⟨_, h2⟩ := (mem_ker_tildeA_subsec22_lt_iff_t2 hodd hηr hadm hqη hκ z.1.1 z.1.2).mp z.2
  have hcyx_pv : η - betaParam p r b ≤ ZMod.pVal p r ((c : ZMod (p ^ r)) * z.1.2 + z.1.1) := by
    have heq : ((p : ZMod (p ^ r)) ^ betaParam p r b * ((c : ZMod (p ^ r)) * z.1.2 + z.1.1)) *
        (kPrimeUnit p r b : ZMod (p ^ r)) = (p : ZMod (p ^ r)) ^ η * z.1.2 := by
      calc _ = ((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))) *
            ((c : ZMod (p ^ r)) * z.1.2 + z.1.1) := by ring
        _ = b * ((c : ZMod (p ^ r)) * z.1.2 + z.1.1) := by
          rw [b_eq_pow_betaParam_mul_kPrimeUnit b]
        _ = _ := (sub_eq_zero.mp h2).symm
    have hpv := congrArg (ZMod.pVal p r) heq
    rw [ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_mul_eq_min hp,
      ZMod.pVal_pow hp, ZMod.pVal_pow hp] at hpv
    omega
  obtain ⟨t, ht_lt, ht_eq⟩ := exists_nat_lt_pow_mul_eq hp (by omega : η - betaParam p r b ≤ r)
    hcyx_pv
  have hy_sub_zero : (p : ZMod (p ^ r)) ^ η * (z.1.2 -
      (kPrimeUnit p r b : ZMod (p ^ r)) * (t : ZMod (p ^ r))) = 0 := by
    have hpow : (p : ZMod (p ^ r)) ^ η = (p : ZMod (p ^ r)) ^ betaParam p r b *
        (p : ZMod (p ^ r)) ^ (η - betaParam p r b) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hterm : (p : ZMod (p ^ r)) ^ η *
        ((kPrimeUnit p r b : ZMod (p ^ r)) * (t : ZMod (p ^ r))) =
        b * ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (t : ZMod (p ^ r))) := by
      rw [hpow]
      calc _ = ((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))) *
            ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (t : ZMod (p ^ r))) := by ring
        _ = _ := by rw [b_eq_pow_betaParam_mul_kPrimeUnit b]
    rw [mul_sub, hterm, ← ht_eq]
    exact h2
  have hy_pv : r - η ≤ ZMod.pVal p r (z.1.2 -
      (kPrimeUnit p r b : ZMod (p ^ r)) * (t : ZMod (p ^ r))) := by
    have h := (mul_eq_zero_iff_sub_pVal_le_qβ hp ((p : ZMod (p ^ r)) ^ η) _).mp hy_sub_zero
    rw [ZMod.pVal_pow hp] at h; omega
  obtain ⟨t', ht'_lt, ht'_eq⟩ := exists_nat_lt_pow_mul_eq hp (Nat.sub_le r _) hy_pv
  rw [Nat.sub_sub_self hηr.le] at ht'_lt
  refine ⟨t, t', ht_lt, ht'_lt, ?_⟩
  have hy_eq : (p : ZMod (p ^ r)) ^ 0 * (kPrimeUnit p r b : ZMod (p ^ r)) * (t : ZMod (p ^ r)) +
      (p : ZMod (p ^ r)) ^ (r - η) * (t' : ZMod (p ^ r)) = z.1.2 := by
    rw [pow_zero, one_mul, ← ht'_eq]; ring
  apply Subtype.ext; apply Prod.ext
  · rw [kerParamHom_fst, hy_eq, ← ht_eq]; dsimp only [c]; ring
  · rw [kerParamHom_snd, hy_eq]

/-- Theorem `\label{prop 4.10'}` Third Case, Subcase 5 ($p$ odd, $\eta < r$, $q < \eta$,
$q = \beta < q'$, and $r - \eta + \beta < q'$): $a \ne 1$, $r - q = \eta - u$, and
`paramSet22_lt_q_eq_β_gt p η r b` is a complete irredundant set of coset representatives of
$\ker T_1 \cap \ker T_2$ modulo $\mathrm{Im}(S)$. -/
theorem theorem_prop_4_10_prime_lt_q_eq_β_gt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hgt : r - η + betaParam p r b < qPrimeParam p r a b) :
    a ≠ 1 ∧ r - qParam p r a b = η - uParam22 p η r a ∧
      IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
        (paramSet22_lt_q_eq_β_gt p η r b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hne, hβ_eq_m, _, _⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  refine ⟨hne, by omega, ?_⟩
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have hmem := kerParamGt_mem hodd hηr hadm hqη hq_eq_β hκ hgt
  have hcardK := natCard_ker_of_kerParamHom hηr (by omega)
    (kerParamGt_surj_nat hodd hηr hadm hqη hq_eq_β hκ hgt)
  have hrep := isCompleteCosetRepSet_of_kerParamHom hηr (by omega) hadm hqη hmem hcardK
  rw [show η - (η - betaParam p r b) = betaParam p r b by omega, hq_eq_β] at hrep
  have hset : { x : ZMod (p ^ r) × ZMod (p ^ r) |
      ∃ z₁ z₂ : ℕ, z₁ < p ^ betaParam p r b ∧ z₂ < p ^ betaParam p r b ∧
        x = ((p : ZMod (p ^ r)) ^ (η - betaParam p r b) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ 0 * (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) +
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } =
      paramSet22_lt_q_eq_β_gt p η r b := by
    ext x; simp [pow_zero, one_mul]
  rwa [hset] at hrep

private lemma kerParamGtHom_coords_eq {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hgt : r - η + betaParam p r b < qPrimeParam p r a b) (t t' : ZMod (p ^ r)) :
    (kerParamHom (kerParamGt_mem hodd hηr hadm hqη hq_eq_β hκ hgt) (t, t')).1.1 =
        (p : ZMod (p ^ r)) ^ (η - betaParam p r b) *
          ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * t -
            (p : ZMod (p ^ r)) ^ (r - η) * κ * t') ∧
      (kerParamHom (kerParamGt_mem hodd hηr hadm hqη hq_eq_β hκ hgt) (t, t')).1.2 =
        (kPrimeUnit p r b : ZMod (p ^ r)) * t + (p : ZMod (p ^ r)) ^ (r - η) * t' := by
  refine ⟨?_, ?_⟩
  · rw [kerParamHom_fst, shearCoeffA_cast, hq_eq_β, pow_zero, one_mul]; ring
  · rw [kerParamHom_snd, pow_zero, one_mul]

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in Subcase 5, Case a ($q = \beta < q'$, $r - \eta + \beta < q'$, and
$v = v_p(1 - \kappa k') < r - \eta$):
$H^2 \simeq_+ \mathbb{Z}_{p^{r - \eta + \beta - v}} \times
\mathbb{Z}_{p^{\beta + \eta - r + v}}$. -/
noncomputable def h2ModelZp_lt_q_eq_β_gt_lt_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hgt : r - η + betaParam p r b < qPrimeParam p r a b)
    (hv : ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
        (kPrimeUnit p r b : ZMod (p ^ r))) < r - η) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ (r - η + betaParam p r b -
        ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
          (kPrimeUnit p r b : ZMod (p ^ r))))) ×
      ZMod (p ^ (betaParam p r b + η - r +
        ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
          (kPrimeUnit p r b : ZMod (p ^ r))))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hβη⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  set v := ZMod.pVal p r (1 - κ * (kPrimeUnit p r b : ZMod (p ^ r)))
  set M := r - η + betaParam p r b - v
  have hmem := kerParamGt_mem hodd hηr hadm hqη hq_eq_β hκ hgt
  refine (h2ModelZp_equiv_of_kerParamHom (M := M) hηr (by omega) hadm hqη (by omega) hmem
    (kerParamGt_surj_nat hodd hηr hadm hqη hq_eq_β hκ hgt) ?_ ?_).trans
      ((AddEquiv.refl _).prodCongr (zmodAddEquivOfEq_qβ (congrArg (p ^ ·) (by omega))))
  · intro t t'
    obtain ⟨hx_eq, _⟩ := kerParamGtHom_coords_eq hodd hηr hadm hqη hq_eq_β hκ hgt t t'
    have hxpv : η - betaParam p r b + v ≤ ZMod.pVal p r (kerParamHom hmem (t, t')).1.1 := by
      rw [hx_eq, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
      have hterm1 : v ≤ ZMod.pVal p r ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * t) := by
        rw [ZMod.pVal_mul_eq_min hp]; omega
      have hterm2 : r - η ≤ ZMod.pVal p r ((p : ZMod (p ^ r)) ^ (r - η) * κ * t') := by
        rw [mul_assoc, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
      have hsub := ZMod.pVal_sub_ge_min hp
        ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * t)
        ((p : ZMod (p ^ r)) ^ (r - η) * κ * t')
      omega
    exact ⟨by omega, by omega⟩
  · refine ⟨1, 0, ?_⟩
    obtain ⟨hx_eq, hy_eq⟩ := kerParamGtHom_coords_eq hodd hηr hadm hqη hq_eq_β hκ hgt 1 0
    have hxpv : ZMod.pVal p r (kerParamHom hmem (1, 0)).1.1 = η - betaParam p r b + v := by
      rw [hx_eq, mul_one, mul_zero, sub_zero, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
    have hypv : ZMod.pVal p r (kerParamHom hmem (1, 0)).1.2 = 0 := by
      rw [hy_eq, mul_one, mul_zero, add_zero,
        (ZMod.pVal_eq_zero_iff_isUnit hp).mpr (Units.isUnit _)]
    rw [hxpv, hypv]; omega

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in Subcase 5, Case b ($q = \beta < q'$, $r - \eta + \beta < q'$, and
$r - \eta \le v_p(1 - \kappa k')$):
$H^2 \simeq_+ \mathbb{Z}_{p^\beta} \times \mathbb{Z}_{p^\beta}$. -/
noncomputable def h2ModelZp_lt_q_eq_β_gt_ge_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_β : qParam p r a b = betaParam p r b)
    (hβ_lt_q' : betaParam p r b < qPrimeParam p r a b)
    (hgt : r - η + betaParam p r b < qPrimeParam p r a b)
    (hv : r - η ≤ ZMod.pVal p r (1 - (kappaUnit p r a b : ZMod (p ^ r)) *
      (kPrimeUnit p r b : ZMod (p ^ r)))) :
    H2ModelZp p η r a b ≃+ ZMod (p ^ betaParam p r b) × ZMod (p ^ betaParam p r b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hβη⟩ := trichotomy_lt_q_eq_β hp hodd hηr hadm hq_eq_β hβ_lt_q'
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have hmem := kerParamGt_mem hodd hηr hadm hqη hq_eq_β hκ hgt
  refine (h2ModelZp_equiv_of_kerParamHom (M := betaParam p r b) hηr (by omega) hadm hqη (by omega)
    hmem (kerParamGt_surj_nat hodd hηr hadm hqη hq_eq_β hκ hgt) ?_ ?_).trans
      ((AddEquiv.refl _).prodCongr (zmodAddEquivOfEq_qβ (congrArg (p ^ ·) (by omega))))
  · intro t t'
    obtain ⟨hx_eq, _⟩ := kerParamGtHom_coords_eq hodd hηr hadm hqη hq_eq_β hκ hgt t t'
    have hxpv : r - betaParam p r b ≤ ZMod.pVal p r (kerParamHom hmem (t, t')).1.1 := by
      rw [hx_eq, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
      have hterm1 : r - η ≤ ZMod.pVal p r ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * t) := by
        rw [ZMod.pVal_mul_eq_min hp]; omega
      have hterm2 : r - η ≤ ZMod.pVal p r ((p : ZMod (p ^ r)) ^ (r - η) * κ * t') := by
        rw [mul_assoc, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
      have hsub := ZMod.pVal_sub_ge_min hp
        ((1 - κ * (kPrimeUnit p r b : ZMod (p ^ r))) * t)
        ((p : ZMod (p ^ r)) ^ (r - η) * κ * t')
      omega
    exact ⟨by omega, by omega⟩
  · refine ⟨0, 1, ?_⟩
    obtain ⟨hx_eq, hy_eq⟩ := kerParamGtHom_coords_eq hodd hηr hadm hqη hq_eq_β hκ hgt 0 1
    have hxpv : ZMod.pVal p r (kerParamHom hmem (0, 1)).1.1 = r - betaParam p r b := by
      rw [hx_eq, mul_zero, zero_sub, mul_one, mul_neg, ZMod.pVal_neg hp, ← mul_assoc, ← pow_add,
        show η - betaParam p r b + (r - η) = r - betaParam p r b by omega,
        ZMod.pVal_mul_unit hp, ZMod.pVal_pow hp]
      omega
    have hypv : ZMod.pVal p r (kerParamHom hmem (0, 1)).1.2 = r - η := by
      rw [hy_eq, mul_zero, zero_add, mul_one, ZMod.pVal_pow hp]; omega
    rw [hxpv, hypv]; omega

/-! ### Concrete joint non-vacuity witnesses -/

private lemma pVal_zmod81_eq {k u : ℕ} {x : ZMod (3 ^ 4)} (hk : k ≤ 4)
    (hcop : Nat.Coprime u (3 ^ 4)) (hx : x = ((3 : ℕ) : ZMod (3 ^ 4)) ^ k * (u : ZMod (3 ^ 4))) :
    ZMod.pVal 3 4 x = k := by
  have hp3 : Nat.Prime 3 := by decide
  have hu : IsUnit (u : ZMod (3 ^ 4)) := (ZMod.isUnit_iff_coprime u (3 ^ 4)).mpr hcop
  rw [hx, show ((3 : ℕ) : ZMod (3 ^ 4)) ^ k * (u : ZMod (3 ^ 4)) =
      ((3 : ℕ) : ZMod (3 ^ 4)) ^ k * (hu.unit : ZMod (3 ^ 4)) by rw [IsUnit.unit_spec],
    ZMod.pVal_mul_unit hp3, ZMod.pVal_pow hp3, min_eq_right hk]

/-- Concrete joint non-vacuity witness for Subcase 4 (Case a): for $(p, \eta, r, a, b) =
(3, 3, 4, 37, 9)$, all standing and local hypotheses of Subcase 4 hold with
$q = \beta = 2 < q' = 3 = r - \eta + \beta$, $v_3(1 - \kappa k') = 0 < 1 = q' - \beta$, and
$H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{3^3}, \mathbb{Z}_{3^4}) \simeq_+
\mathbb{Z}_{3^3} \times \mathbb{Z}_{3^1}$. -/
theorem witness_subcase4_lt_q_eq_β_le :
    Odd 3 ∧ 3 < 4 ∧
      IsAdmissiblePrimePowerPair 3 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ∧
      qParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) < 3 ∧
      qParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) = betaParam 3 4 (9 : ZMod (3 ^ 4)) ∧
      betaParam 3 4 (9 : ZMod (3 ^ 4)) < qPrimeParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ∧
      qPrimeParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ≤
        4 - 3 + betaParam 3 4 (9 : ZMod (3 ^ 4)) ∧
      Nonempty (H2ModelZp 3 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ≃+
        ZMod (3 ^ 3) × ZMod (3 ^ 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hηr : 3 < 4 := by decide
  have hadm : IsAdmissiblePrimePowerPair 3 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) := by
    rw [isAdmissiblePrimePowerPair_iff]; exact ⟨by decide, by decide, by decide⟩
  have hβ : betaParam 3 4 (9 : ZMod (3 ^ 4)) = 2 := by
    rw [betaParam_def]; exact pVal_zmod81_eq (u := 1) (by decide) (by decide) (by decide)
  have hq : qParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) = 2 := by
    rw [qParam_def]; exact pVal_zmod81_eq (u := 5) (by decide) (by decide) (by decide)
  have hq' : qPrimeParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) = 3 := by
    rw [qPrimeParam_def]; exact pVal_zmod81_eq (u := 2) (by decide) (by decide) (by decide)
  have hqη : qParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) < 3 := by rw [hq]; decide
  have hq_eq_β : qParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) =
      betaParam 3 4 (9 : ZMod (3 ^ 4)) := by rw [hq, hβ]
  have hβ_lt_q' : betaParam 3 4 (9 : ZMod (3 ^ 4)) <
      qPrimeParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) := by rw [hβ, hq']; decide
  have hq'_le : qPrimeParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ≤
      4 - 3 + betaParam 3 4 (9 : ZMod (3 ^ 4)) := by rw [hq', hβ]
  have hv0 : ZMod.pVal 3 4 (1 - (kappaUnit 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) :
      ZMod (3 ^ 4)) * (kPrimeUnit 3 4 (9 : ZMod (3 ^ 4)) : ZMod (3 ^ 4))) = 0 :=
    pVal_one_sub_kappa_mul_kPrime_eq_zero hodd hηr hadm hqη hq_eq_β hβ_lt_q'
      (pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := 3) _ _)
  have hv : ZMod.pVal 3 4 (1 - (kappaUnit 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) :
      ZMod (3 ^ 4)) * (kPrimeUnit 3 4 (9 : ZMod (3 ^ 4)) : ZMod (3 ^ 4))) <
      qPrimeParam 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) -
        betaParam 3 4 (9 : ZMod (3 ^ 4)) := by
    rw [hv0, hq', hβ]; decide
  have heq : Nonempty (H2ModelZp 3 3 4 (37 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ≃+
      ZMod (3 ^ 3) × ZMod (3 ^ 1)) := by
    have e := h2ModelZp_lt_q_eq_β_le_lt_equiv hodd hηr hadm hqη hq_eq_β hβ_lt_q' hq'_le hv
    rw [hq', hq, hv0] at e; exact ⟨e⟩
  exact ⟨hodd, hηr, hadm, hqη, hq_eq_β, hβ_lt_q', hq'_le, heq⟩

/-- Concrete joint non-vacuity witness for Subcase 5 (Case a): for $(p, \eta, r, a, b) =
(3, 3, 4, 10, 9)$, all standing and local hypotheses of Subcase 5 hold with
$q = \beta = 2 < r - \eta + \beta = 3 < q' = 4$, $v_3(1 - \kappa k') = 0 < 1 = r - \eta$, and
$H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{3^3}, \mathbb{Z}_{3^4}) \simeq_+
\mathbb{Z}_{3^3} \times \mathbb{Z}_{3^1}$. -/
theorem witness_subcase5_lt_q_eq_β_gt :
    Odd 3 ∧ 3 < 4 ∧
      IsAdmissiblePrimePowerPair 3 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ∧
      qParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) < 3 ∧
      qParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) = betaParam 3 4 (9 : ZMod (3 ^ 4)) ∧
      betaParam 3 4 (9 : ZMod (3 ^ 4)) < qPrimeParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ∧
      4 - 3 + betaParam 3 4 (9 : ZMod (3 ^ 4)) <
        qPrimeParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ∧
      Nonempty (H2ModelZp 3 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ≃+
        ZMod (3 ^ 3) × ZMod (3 ^ 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hηr : 3 < 4 := by decide
  have hadm : IsAdmissiblePrimePowerPair 3 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) := by
    rw [isAdmissiblePrimePowerPair_iff]; exact ⟨by decide, by decide, by decide⟩
  have hβ : betaParam 3 4 (9 : ZMod (3 ^ 4)) = 2 := by
    rw [betaParam_def]; exact pVal_zmod81_eq (u := 1) (by decide) (by decide) (by decide)
  have hq : qParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) = 2 := by
    rw [qParam_def]; exact pVal_zmod81_eq (u := 2) (by decide) (by decide) (by decide)
  have hq' : qPrimeParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) = 4 := by
    have hval : (9 : ZMod (3 ^ 4)) * 10 - 10 + 1 = 0 := by decide
    rw [qPrimeParam_def, hval, ZMod.pVal_zero]
  have hqη : qParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) < 3 := by rw [hq]; decide
  have hq_eq_β : qParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) =
      betaParam 3 4 (9 : ZMod (3 ^ 4)) := by rw [hq, hβ]
  have hβ_lt_q' : betaParam 3 4 (9 : ZMod (3 ^ 4)) <
      qPrimeParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) := by rw [hβ, hq']; decide
  have hgt : 4 - 3 + betaParam 3 4 (9 : ZMod (3 ^ 4)) <
      qPrimeParam 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) := by rw [hβ, hq']; decide
  have hv0 : ZMod.pVal 3 4 (1 - (kappaUnit 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) :
      ZMod (3 ^ 4)) * (kPrimeUnit 3 4 (9 : ZMod (3 ^ 4)) : ZMod (3 ^ 4))) = 0 :=
    pVal_one_sub_kappa_mul_kPrime_eq_zero hodd hηr hadm hqη hq_eq_β hβ_lt_q'
      (pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := 3) _ _)
  have hv : ZMod.pVal 3 4 (1 - (kappaUnit 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) :
      ZMod (3 ^ 4)) * (kPrimeUnit 3 4 (9 : ZMod (3 ^ 4)) : ZMod (3 ^ 4))) < 4 - 3 := by
    rw [hv0]; decide
  have heq : Nonempty (H2ModelZp 3 3 4 (10 : ZMod (3 ^ 4)) (9 : ZMod (3 ^ 4)) ≃+
      ZMod (3 ^ 3) × ZMod (3 ^ 1)) := by
    have e := h2ModelZp_lt_q_eq_β_gt_lt_equiv hodd hηr hadm hqη hq_eq_β hβ_lt_q' hgt hv
    rw [hβ, hv0] at e; exact ⟨e⟩
  exact ⟨hodd, hηr, hadm, hqη, hq_eq_β, hβ_lt_q', hgt, heq⟩

end Papers.arxiv_2606_05520
