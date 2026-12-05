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

public import Papers.arxiv_2602_17788.Enumeration

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-!
# Algebraic Decompositions for Table 1 (`n < 24`)

Formalization of the enumeration-strategy identities for all rows `n = 8, 9, 10, 12, 14, 15, 16,
18, 20, 21, 22` of Table 1 (`tab:less-than-24`, Section 7) of *Enumeration of Nilpotent Loops by
Orbit Counting* (`arXiv:2602.17788v1`), proved under standard Lean axioms.

## Main declarations

- `loopClassC4`, `loopClassC2C2`, `npl_four_eq`, `nplFinset_four_eq`: classification `\NPL(4)`.
- `natCard_npl_8`: `|\NPL(8)| + 1 = |\boldQ(C_4, 2)| + |\boldQ(C_2 \times C_2, 2)|`.
- `natCard_npl_12`, `errata_table1_n12_double_subtraction`, `natCard_npl_12_unstretched`:
  `|\NPL(12)| + 2 = TS(4, 3) + TS(6, 2) + |\boldQ(C_3, 4)|`,
  `TS(4, 3; 2) + 2 = TS(4, 3)`, and
  `|\NPL(12)| = TS(4, 3; 2) + TS(6, 2) + |\boldQ(C_3, 4)|` (documenting the double subtraction
  of `- 2` alongside `TS(4, 3; 2)` in Table 1 row `n = 12`).
- `not_isPTameNonexact_c4c2`, `natCard_npl_16`: `C_4 \times C_2` is not `2`-tame and
  `|\NPL(16)| = TS(2, 8) + TS(4, 4) + TS(8, 2) + |\boldQexact(C_4 \times C_2, 2)| + 1`
  (documenting the omitted `+ 1` for `[C_2^4] \in \NPL(16, 16)` in Table 1 row `n = 16`).
- `natCard_npl_18`: `|\NPL(18)| = TS(6, 3; 2) + TS(9, 2)` (holds exactly as stated in Table 1).
- `natCard_npl_20_ts`: `|\NPL(20)| + 2 = TS(10, 2) + TS(4, 5) + |\boldQ(C_5, 4)|` (documenting
  the omitted `- 2` for `[C_4 \times C_5]` and `[C_2^2 \times C_5]` in Table 1 row `n = 20`).
- `natCard_npl_9`, `natCard_npl_10`, `natCard_npl_14`, `natCard_npl_15`, `natCard_npl_21`,
  `natCard_npl_22`: prime-square and semiprime rows of Table 1.

## Source correspondence

Corresponds to all strategy rows of Table 1 (`tab:less-than-24`) in Section 7 of
`main.tex` (`arXiv:2602.17788v1`).
-/

public section

namespace Papers.arxiv_2602_17788

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Shared Private Helpers -/

private theorem powLeft_eq_pow_of_group {G : Type*} [Group G] (x : G) (k : ℕ) :
    Loop.powLeft G x k = x ^ k := by
  induction k with
  | zero => rw [Loop.powLeft_zero, pow_zero]
  | succ k ih => rw [Loop.powLeft_succ, pow_succ, ih]

private theorem natCard_set_eq_toFinset_card {α : Type*} [Finite α] (S : Set α) :
    Nat.card S = S.toFinite.toFinset.card := by
  have heq : ↥S ≃ ↥(S.toFinite.toFinset : Finset α) :=
    Equiv.subtypeEquivRight fun x ↦ (Set.Finite.mem_toFinset _).symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private def mulProdEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun q := (Multiplicative.ofAdd (Multiplicative.toAdd q).1,
    Multiplicative.ofAdd (Multiplicative.toAdd q).2)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private theorem eq_of_mul_eq_mul_of_pow_coprime {G : Type*} [CommGroup G]
    {a₁ a₂ b₁ b₂ : G} {p r : ℕ} (hcop : p.Coprime r)
    (ha1 : a₁ ^ p = 1) (ha2 : a₂ ^ p = 1) (hb1 : b₁ ^ r = 1) (hb2 : b₂ ^ r = 1)
    (h : a₁ * b₁ = a₂ * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hinv : a₁ * a₂⁻¹ = b₂ * b₁⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq, mul_comm b₂]; exact h
  have hxp : (a₁ * a₂⁻¹) ^ p = 1 := by rw [mul_pow, inv_pow, ha1, ha2, inv_one, mul_one]
  have hxr : (a₁ * a₂⁻¹) ^ r = 1 := by rw [hinv, mul_pow, inv_pow, hb2, hb1, inv_one, mul_one]
  have hg : orderOf (a₁ * a₂⁻¹) ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxp) (orderOf_dvd_of_pow_eq_one hxr)
  have hx1 : a₁ * a₂⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg)
  exact ⟨eq_of_mul_inv_eq_one hx1, (eq_of_mul_inv_eq_one (hinv ▸ hx1)).symm⟩

private theorem isPExact_multiplicative {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (p d : ℕ) (h : (Finset.univ.filter fun q : A ↦ p • q = 0).card = p ^ d) :
    IsPExact (Multiplicative A) p d := by
  rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq]
  have heq : Loop.centerTorsionSet (Multiplicative A) p ≃ { q : A // p • q = 0 } :=
    { toFun := fun x ↦ ⟨Multiplicative.toAdd x.1, by
        have hpow : x.1 ^ p = 1 := by rw [← powLeft_eq_pow_of_group]; exact x.2.2
        simpa [toAdd_pow] using congrArg Multiplicative.toAdd hpow⟩
      invFun := fun y ↦ ⟨Multiplicative.ofAdd y.1,
        ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
         by rw [powLeft_eq_pow_of_group, ← ofAdd_nsmul, y.2, ofAdd_zero]⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h

private theorem isPExact_c4_2_1 : IsPExact (Multiplicative (ZMod 4)) 2 1 :=
  isPExact_multiplicative 2 1 (by decide)
private theorem isPExact_c2c2_2_2 : IsPExact (Multiplicative (ZMod 2 × ZMod 2)) 2 2 :=
  isPExact_multiplicative 2 2 (by decide)
private theorem isPExact_c8_2_1 : IsPExact (Multiplicative (ZMod 8)) 2 1 :=
  isPExact_multiplicative 2 1 (by decide)
private theorem isPExact_c4c3_2_1 : IsPExact (Multiplicative (ZMod 4 × ZMod 3)) 2 1 :=
  isPExact_multiplicative 2 1 (by decide)
private theorem isPExact_c4c3_3_1 : IsPExact (Multiplicative (ZMod 4 × ZMod 3)) 3 1 :=
  isPExact_multiplicative 3 1 (by decide)
private theorem isPExact_c2c2c3_2_2 :
    IsPExact (Multiplicative ((ZMod 2 × ZMod 2) × ZMod 3)) 2 2 :=
  isPExact_multiplicative 2 2 (by decide)
private theorem isPExact_c2c2c3_3_1 :
    IsPExact (Multiplicative ((ZMod 2 × ZMod 2) × ZMod 3)) 3 1 :=
  isPExact_multiplicative 3 1 (by decide)
private theorem isPExact_c4c2_2_2 : IsPExact C4C2 2 2 := isPExact_multiplicative 2 2 (by decide)

private theorem actCocycle_ofTau_apply {F A : Type*} [MulOneClass F] [AddCommGroup A]
    (τ : MapZero F A) (θ : NormCocycle F A) (x y : F) :
    AutStar.actCocycle (AutStar.ofTau τ) θ (x, y) = θ (x, y) + τ (x * y) - τ x - τ y := by
  rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau]; rfl

private theorem one_lt_card_center_and_dvd {m : ℕ} (hm : 1 < m) {c : LoopIsoClass m}
    (hc : c ∈ NPL m) :
    1 < Nat.card (Loop.center c.rep) ∧ Nat.card (Loop.center c.rep) ∣ m := by
  rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
  have : Nontrivial c.rep := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [LoopIsoClass.card_rep]; exact hm)
  obtain ⟨z, hz, hz1⟩ := hc.nontrivial_center
  let _ := Loop.centerGroup c.rep
  have : Nontrivial (Loop.center c.rep) :=
    ⟨⟨⟨z, hz⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
  exact ⟨Finite.one_lt_card, by
    simpa only [LoopIsoClass.card_rep] using
      Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)⟩

private theorem centerTorsionSet_eq_singleton_of_card_one {L : Type*} [Loop L]
    {p : ℕ} (h1 : Nat.card (Loop.centerTorsion L p) = 1) :
    Loop.centerTorsionSet L p = {1} := by
  have hcard1 : Nat.card (Loop.centerTorsionSet L p) = 1 := by
    rw [Loop.natCard_centerTorsionSet_eq, h1]
  rw [Nat.card_eq_one_iff_unique] at hcard1
  rcases hcard1 with ⟨hsub, _⟩
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨(Loop.isSubloop_centerTorsionSet L p).one_mem, fun x hx ↦ ?_⟩
  exact congrArg Subtype.val (@Subsingleton.elim (Loop.centerTorsionSet L p) hsub ⟨x, hx⟩
    ⟨1, (Loop.isSubloop_centerTorsionSet L p).one_mem⟩)

private theorem exists_primePow_centerTorsion {L : Type*} [Loop L] [Finite L]
    {m p : ℕ} [hp : Fact p.Prime] (hLm : Nat.card L = m)
    (hdvd : p ∣ Nat.card (Loop.center L)) :
    ∃ d : ℕ, 1 ≤ d ∧ p ^ d ∣ m ∧ IsPExact L p d := by
  let _ := Loop.centerGroup L
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Loop.center L) p hdvd
  have htor : 1 < Nat.card (Loop.centerTorsion L p) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    have hw_mem : w ∈ Loop.centerTorsion L p := by
      rw [Loop.mem_centerTorsion_iff, ← Loop.coe_pow_centerGroup]
      exact congrArg Subtype.val (hw ▸ pow_orderOf_eq_one w)
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw; exact hp.out.ne_one hw.symm
    exact ⟨⟨⟨w, hw_mem⟩, 1, fun h ↦ hw1 (congrArg Subtype.val h)⟩⟩
  obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow L (p := p)
  have hdvd_p : p ^ d ∣ m := by
    rw [← hd, ← Loop.natCard_centerTorsionSet_eq, ← hLm]
    exact (Loop.isNormalSubloop_centerTorsionSet L p).natCard_dvd
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    subst hd_zero; rw [pow_zero] at hd; omega
  exact ⟨d, hd_pos, hdvd_p, hd⟩

private theorem exists_isPExact_two_of_mem_npl {k : ℕ} (hk : 1 ≤ k) {c : LoopIsoClass (2 ^ k)}
    (hc : c ∈ NPL (2 ^ k)) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ c ∈ NPLPrimePow (2 ^ k) 2 d := by
  have ⟨h1lt, hdvd⟩ := one_lt_card_center_and_dvd
    (one_lt_pow₀ (by decide : 1 < 2) (by omega)) hc
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have h0 : j = 0 := by omega
    rw [h0, pow_zero] at hj; omega
  have h2_dvd : 2 ∣ Nat.card (Loop.center c.rep) := by
    rw [hj]; exact dvd_pow_self 2 (by omega)
  obtain ⟨d, hd_pos, hdvd', hd⟩ := exists_primePow_centerTorsion (p := 2)
    (LoopIsoClass.card_rep c) h2_dvd
  refine ⟨d, hd_pos, (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hdvd', ?_⟩
  rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]
  exact ⟨by rwa [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc, hd⟩

private theorem natCard_nplPrimePow_self (p d : ℕ) [hp : Fact p.Prime] :
    Nat.card (NPLPrimePow (p ^ d) p d) = 1 := by
  rw [nilpotent_decomposition hp.out (dvd_refl _), Nat.div_self (pow_pos hp.out.pos d),
    nplFinset_one_eq_singleton, Finset.sum_singleton]
  obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassOne Nat.card_unique).mpr rfl
  rw [Nat.card_congr (QExact.equivOfMulEquiv e p d),
    natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton d
      (centerTorsionSet_eq_singleton_of_coprime (by simp)),
    natCard_qClass_eq, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun o₁ o₂ ↦ ?_⟩, ⟨Quotient.mk'' 0⟩⟩
  induction o₁ using Quotient.ind with | _ θ₁ =>
  induction o₂ using Quotient.ind with | _ θ₂ =>
  congr 1; ext ⟨x, y⟩ i
  rw [Subsingleton.elim x 1, θ₁.map_one_left, θ₂.map_one_left]

private theorem natCard_nplPrimePow_of_prime_quot {m p d q : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hm : m = p ^ d * q) (hcop : p.Coprime q) :
    Nat.card (NPLPrimePow m p d) =
      Nat.card (QClassPrimePow (Multiplicative (ZMod q)) p d) := by
  rw [nilpotent_decomposition hp.out (hm ▸ dvd_mul_right (p ^ d) q),
    hm, Nat.mul_div_cancel_left q (pow_pos hp.out.pos d),
    nplFinset_prime_eq_singleton q, Finset.sum_singleton]
  obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (loopClassPrime q) _).mpr rfl
  rw [Nat.card_congr (QExact.equivOfMulEquiv e p d)]
  exact natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton d
    (centerTorsionSet_eq_singleton_of_coprime (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact hcop))

private theorem isPTameNonexact_two_of_mem_nplFinset {k : ℕ} (hk : k < 12) (hk8 : k ≠ 8)
    (F : LoopIsoClass k) (hF : F ∈ nplFinset k) : IsPTameNonexact F.rep 2 := by
  refine remark_L934_isPTameNonexact_two ?_ (by rw [LoopIsoClass.card_rep]; exact hk) ?_
  · rw [mem_nplFinset_iff, ← LoopIsoClass.of_rep F, mem_NPL_of_iff] at hF; exact hF
  · rintro ⟨e⟩
    have hcard := Nat.card_congr e.toEquiv
    rw [LoopIsoClass.card_rep, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod] at hcard
    exact hk8 hcard

private theorem isPTameNonexact_of_mem_nplFinset_coprime {k p : ℕ} [Fact p.Prime]
    (hcop : p.Coprime k) (F : LoopIsoClass k) : IsPTameNonexact F.rep p :=
  isPTameNonexact_of_centerTorsionSet_eq_singleton
    (centerTorsionSet_eq_singleton_of_coprime (by rw [LoopIsoClass.card_rep]; exact hcop))

private theorem card_c4c2 : Nat.card C4C2 = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private theorem commGroup_order_4_iso {G : Type*} [CommGroup G]
    (hcard : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  by_cases hcyc : IsCyclic G
  · exact Or.inl ⟨mulEquivOfCyclicCardEq (by
      rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩
  · right
    have hexp : Monoid.exponent G = 2 :=
      (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hcard).mp hcyc
    have hpA : ∀ a : Additive G, 2 • a = 0 := fun a ↦ Additive.toMul.injective <| by
      simpa [toMul_nsmul, ← hexp] using Monoid.pow_exponent_eq_one (Additive.toMul a)
    obtain ⟨eA⟩ := nonempty_addEquiv_fin_zmod (d := 2) hpA
      ((Nat.card_congr Additive.toMul).trans hcard)
    let e2 : (Fin 2 → ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
      { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact ⟨{ toFun := fun x ↦ Multiplicative.ofAdd (e2 (eA (Additive.ofMul x)))
             invFun := fun p ↦ Additive.toMul (eA.symm (e2.symm (Multiplicative.toAdd p)))
             left_inv := fun x ↦ by simp, right_inv := fun p ↦ by simp
             map_mul' := fun x y ↦ by simp [ofMul_mul, map_add, ofAdd_add] }⟩

/-! ### 1. Classification of `nplFinset 4` and Order `n = 8` -/

section OrderEight

/-- Isomorphism class `[C_4] ∈ \NPL(4)`. -/
noncomputable def loopClassC4 : LoopIsoClass 4 :=
  LoopIsoClass.of (Multiplicative (ZMod 4))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

/-- Isomorphism class `[C_2 × C_2] ∈ \NPL(4)`. -/
noncomputable def loopClassC2C2 : LoopIsoClass 4 :=
  LoopIsoClass.of (Multiplicative (ZMod 2 × ZMod 2))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod])

private theorem loopClassC4_ne_loopClassC2C2 : loopClassC4 ≠ loopClassC2C2 := by
  intro heq
  rw [loopClassC4, loopClassC2C2, LoopIsoClass.ofEquiv] at heq
  obtain ⟨e⟩ := heq
  have h3 := isPExact_c4_2_1.of_equiv e
  rw [isPExact_def, isPExact_c2c2_2_2] at h3; omega

/-- Every centrally nilpotent loop of order `4` is isomorphic to `C_4` or `C_2 × C_2`. -/
theorem npl_four_eq : NPL 4 = {loopClassC4, loopClassC2C2} := by
  ext c; rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hnil
    have hZ_ge2 : 2 ≤ Nat.card (Loop.center c.rep) :=
      (one_lt_card_center_and_dvd (by decide)
        (by rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff]; exact hnil)).1
    have hq_le : Nat.card (Loop.Quotient (Loop.center c.rep) Loop.isNormalSubloop_center) ≤ 2 := by
      have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := c.rep)
      rw [LoopIsoClass.card_rep] at hprod
      have hmul :
          Nat.card (Loop.Quotient (Loop.center c.rep) Loop.isNormalSubloop_center) * 2 ≤ 4 :=
        (Nat.mul_le_mul_left _ hZ_ge2).trans_eq hprod.symm
      omega
    have hassoc := Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le
    let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
    rcases commGroup_order_4_iso (LoopIsoClass.card_rep c) with h4 | h22
    · left
      have h := (LoopIsoClass.nonempty_mulEquiv_rep_iff c (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])).mp h4
      rwa [LoopIsoClass.of_rep]
    · right
      have h := (LoopIsoClass.nonempty_mulEquiv_rep_iff c (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod])).mp h22
      rwa [LoopIsoClass.of_rep]
  · intro hc
    rw [LoopIsoClass.of_rep] at hc
    rcases hc with rfl | rfl
    · obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassC4 _).mpr rfl
      exact (Loop.isCentrallyNilpotent_group_iff.mpr inferInstance).of_equiv e.symm
    · obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassC2C2 _).mpr rfl
      exact (Loop.isCentrallyNilpotent_group_iff.mpr inferInstance).of_equiv e.symm

/-- `nplFinset 4 = {[C_4], [C_2 × C_2]}`. -/
theorem nplFinset_four_eq :
    let _ := Classical.typeDecidableEq (LoopIsoClass 4)
    nplFinset 4 = {loopClassC4, loopClassC2C2} := by
  intro _
  ext c; simp [mem_nplFinset_iff, npl_four_eq]

private theorem commGroup_order_8_isPExact_2_2_iso_c4c2 {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 8) (h22 : IsPExact G 2 2) :
    Nonempty (G ≃* C4C2) := by
  classical
  have htor_eq : Loop.centerTorsionSet G 2 = {x : G | x ^ 2 = 1} := Set.ext fun x ↦
    ⟨fun hx ↦ by change x ^ 2 = 1; rw [← powLeft_eq_pow_of_group]; exact hx.2,
     fun hx ↦ ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
       by rw [powLeft_eq_pow_of_group]; exact hx⟩⟩
  have htor_card : Nat.card {x : G | x ^ 2 = 1} = 4 := by
    rw [← htor_eq, Loop.natCard_centerTorsionSet_eq, h22]; norm_num
  have ha_ex : ∃ a : G, a ^ 2 ≠ 1 := by
    by_contra hall; push Not at hall
    have huniv : {x : G | x ^ 2 = 1} = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, Nat.card_congr (Equiv.Set.univ G), hcard] at htor_card; omega
  obtain ⟨a, ha2⟩ := ha_ex
  have ha8 : a ^ 8 = 1 := hcard ▸ pow_card_eq_one'
  have ha4 : a ^ 4 = 1 := by
    by_contra h4
    have hdvd8 : orderOf a ∣ 8 := orderOf_dvd_of_pow_eq_one ha8
    have hndvd4 : ¬ orderOf a ∣ 4 := fun h ↦ h4 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hord8 : orderOf a = 8 := by
      have hle : orderOf a ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
      interval_cases ho : orderOf a <;> simp_all
    have hcyc : IsCyclic G := isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨a, hord8.trans hcard.symm⟩
    have e8 : G ≃* Multiplicative (ZMod 8) := mulEquivOfCyclicCardEq (by
      rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    have h1 := h22.of_equiv e8
    rw [isPExact_def, isPExact_c8_2_1] at h1; omega
  have hb_ex : ∃ b : G, b ^ 2 = 1 ∧ b ≠ 1 ∧ b ≠ a ^ 2 := by
    by_contra h; push Not at h
    have hsub : {x : G | x ^ 2 = 1}.toFinite.toFinset ⊆ ({1, a ^ 2} : Finset G) := by
      intro x hx; rw [Set.Finite.mem_toFinset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = 1; · exact Or.inl h1
      · exact Or.inr (h x hx h1)
    have hle : ({x : G | x ^ 2 = 1}.toFinite.toFinset).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [← natCard_set_eq_toFinset_card, htor_card] at hle; omega
  obtain ⟨b, hb2, hb1, hba2⟩ := hb_ex
  have hpow : ∀ {g : G} {n : ℕ} [NeZero n], g ^ n = 1 → ∀ x y : ZMod n,
      g ^ (x + y).val = g ^ x.val * g ^ y.val := fun {g n} _ hg x y ↦ by
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) n, pow_add, pow_mul, hg, one_pow, one_mul]
  let ψ : C4C2 →* G :=
    { toFun := fun x ↦ a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
        rcases hy : Multiplicative.toAdd y with ⟨y1, y2⟩
        rw [toAdd_mul, hx, hy]; dsimp only [Prod.fst_add, Prod.snd_add]
        rw [hpow ha4, hpow hb2, mul_mul_mul_comm] }
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]; intro x hx
    rcases hxy : Multiplicative.toAdd x with ⟨x1, x2⟩
    have hψ : a ^ x1.val * b ^ x2.val = 1 := by
      change a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val = 1 at hx
      rwa [hxy] at hx
    have hx1lt : x1.val < 4 := x1.val_lt
    have hx2lt : x2.val < 2 := x2.val_lt
    have hzero : x1.val = 0 ∧ x2.val = 0 := by
      interval_cases h1 : x1.val <;> interval_cases h2 : x2.val <;>
        simp only [pow_zero, pow_one, mul_one, one_mul] at hψ
      · exact ⟨rfl, rfl⟩
      · exact absurd hψ hb1
      · exact absurd (by rw [hψ, one_pow]) ha2
      · have hba : b = a⁻¹ := eq_inv_of_mul_eq_one_right hψ
        exact absurd (by rw [← inv_inj, ← inv_pow, ← hba, hb2, inv_one]) ha2
      · exact absurd hψ ha2
      · exact absurd (by
          have h' := congrArg (a ^ 2 * ·) hψ
          rwa [← mul_assoc, ← pow_add, show 2 + 2 = 4 by rfl, ha4, one_mul, mul_one] at h') hba2
      · exact absurd (by
          have h' := congrArg (a * ·) hψ
          rw [← pow_succ', show 3 + 1 = 4 by rfl, ha4, mul_one] at h'
          rw [h'.symm, one_pow]) ha2
      · exact absurd (by
          have h' := congrArg (a * ·) hψ
          rw [← mul_assoc, ← pow_succ', show 3 + 1 = 4 by rfl, ha4, one_mul, mul_one] at h'
          exact h' ▸ hb2) ha2
    apply Multiplicative.toAdd.injective; rw [hxy, toAdd_one]
    exact Prod.ext (ZMod.val_injective 4 (by simpa using hzero.1))
      (ZMod.val_injective 2 (by simpa using hzero.2))
  let _ := Fintype.ofFinite C4C2; let _ := Fintype.ofFinite G
  have hbij : Function.Bijective ψ := (Fintype.bijective_iff_injective_and_card ψ).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using card_c4c2.trans hcard.symm⟩
  exact ⟨(MulEquiv.ofBijective ψ hbij).symm⟩

private theorem natCard_qNonexact_c4_2_1 :
    Nat.card (QNonexact (Multiplicative (ZMod 4)) 2 1) = 1 := by
  have htame : IsPTameNonexact (Multiplicative (ZMod 4)) 2 :=
    p_tame_nonexact_of_card_centerTorsion_eq 2 isPExact_c4_2_1
  have hz : Multiplicative.ofAdd (2 : ZMod 4) ∈
      Loop.centerTorsionSet (Multiplicative (ZMod 4)) 2 :=
    ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
     by decide⟩
  rw [htame 1 (le_refl 1) _ hz (by decide), Nat.card_eq_one_iff_unique]
  have horb : ∀ θ : restrictedCocycles (Multiplicative (ZMod 4)) 2 1 2
      (Multiplicative.ofAdd 2),
      OOrbits.mk (hz := hz) θ = OOrbits.mk (hz := hz) 0 := by
    rintro ⟨θ, hθ⟩
    let a1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    let a2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    let a3 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 3
    obtain ⟨u, hu⟩ : ∃ u : ZMod 2, θ (a1, a1) 0 = u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ZMod 2, θ (a1, a2) 0 = v := ⟨_, rfl⟩
    let τ : MapZero (Multiplicative (ZMod 4)) (Fin 1 → ZMod 2) :=
      { toFun := fun x _ ↦
          if x = 1 then 0 else if x = a1 then 0 else if x = a2 then u else u + v
        map_one' := by ext i; simp }
    rw [OOrbits.eq_iff]
    refine ⟨⟨AutStar.ofTau τ, by simp [mem_autStarStab_iff]⟩, ?_⟩
    change AutStar.actCocycle (AutStar.ofTau τ) 0 = θ
    rw [mem_restrictedCocycles_self_iff] at hθ
    rcases hθ with ⟨⟨hc1, hc2, _, hc4⟩, hord⟩
    rw [restrictedOrderCond_iff, Finset.sum_range_succ, Finset.sum_range_one,
      Loop.powLeft_zero, Loop.powLeft_one, θ.map_one_left, zero_add] at hord
    have hchar : ∀ w : ZMod 2, w + w = 0 := fun w ↦ by fin_cases w <;> decide
    have ⟨ha11, ha12, ha13, ha21, ha31, ha32⟩ :
        a1 * a1 = a2 ∧ a1 * a2 = a3 ∧ a1 * a3 = 1 ∧
        a2 * a1 = a3 ∧ a3 * a1 = 1 ∧ a3 * a2 = a1 := by decide
    have h22 : θ (a2, a2) 0 = 0 := congrFun hord 0
    have h21 : θ (a2, a1) 0 = v := (congrFun (hc1 a1) 0).trans hv
    have h13 : θ (a1, a3) 0 = u + v := by
      have h := congrFun (hc2 a1 a1) 0
      change θ (a1, a1) 0 + θ (a1 * a1, a2) 0 = θ (a1, a2) 0 + θ (a1, a1 * a2) 0 at h
      rw [ha11, ha12, hu, h22, hv, add_zero] at h
      have h' := congrArg (v + ·) h
      rw [← add_assoc, hchar, zero_add] at h'; exact h'.symm.trans (add_comm v u)
    have h32 : θ (a3, a2) 0 = v := by
      have h := congrFun (hc2 a1 a3) 0
      change θ (a1, a3) 0 + θ (a1 * a3, a2) 0 = θ (a3, a2) 0 + θ (a1, a3 * a2) 0 at h
      rw [ha13, ha32, h13, θ.map_one_left, Pi.zero_apply, add_zero, hu] at h
      have h' := congrArg (u + ·) h
      rw [← add_assoc, hchar, zero_add, add_left_comm, hchar, add_zero] at h'; exact h'.symm
    have h23 : θ (a2, a3) 0 = v := (congrFun (hc1 a3) 0).trans h32
    have h31 : θ (a3, a1) 0 = u + v := by
      have h := congrFun (hc4 a1 a1) 0
      change θ (a2, a1) 0 + θ (a2 * a1, a1) 0 = θ (a1, a1) 0 + θ (a2, a1 * a1) 0 at h
      rw [ha21, ha11, h21, hu, h22, add_zero] at h
      have h' := congrArg (v + ·) h
      rw [← add_assoc, hchar, zero_add] at h'; exact h'.trans (add_comm v u)
    have h33 : θ (a3, a3) 0 = u := by
      have h := congrFun (hc2 a3 a1) 0
      change θ (a3, a1) 0 + θ (a3 * a1, a2) 0 = θ (a1, a2) 0 + θ (a3, a1 * a2) 0 at h
      rw [ha31, ha12, h31, θ.map_one_left, Pi.zero_apply, add_zero, hv] at h
      have h' := congrArg (v + ·) h
      rw [add_left_comm, hchar, add_zero, ← add_assoc, hchar, zero_add] at h'; exact h'.symm
    ext ⟨x, y⟩ i; fin_cases i
    change (AutStar.actCocycle (AutStar.ofTau τ) 0) (x, y) 0 = θ (x, y) 0
    rw [actCocycle_ofTau_apply]
    have hx : x = 1 ∨ x = a1 ∨ x = a2 ∨ x = a3 := by revert x; decide
    have hy : y = 1 ∨ y = a1 ∨ y = a2 ∨ y = a3 := by revert y; decide
    have hz2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := fun q ↦ by
      fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hz2 u with rfl | rfl <;> rcases hz2 v with rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [NormCocycle.zero_apply, NormCocycle.map_one_left, NormCocycle.map_one_right,
        Pi.sub_apply, Pi.zero_apply, zero_add, hu, hv, h22, h21, h13, h32, h23, h31, h33,
        τ, MapZero.coe_mk] <;> decide
  refine ⟨⟨fun o₁ o₂ ↦ ?_⟩, ⟨OOrbits.mk 0⟩⟩
  induction o₁ using OOrbits.ind with | _ θ₁ =>
  induction o₂ using OOrbits.ind with | _ θ₂ =>
  exact (horb θ₁).trans (horb θ₂).symm

private def c2c2Theta1 : NormCocycle (Multiplicative (ZMod 2 × ZMod 2)) (Fin 1 → ZMod 2) where
  toFun p :=
    if (Multiplicative.toAdd p.1).2 = 1 ∧ (Multiplicative.toAdd p.2).2 = 1 then fun _ ↦ 1 else 0
  map_one_left' _ := by simp
  map_one_right' _ := by simp

private theorem natCard_qNonexact_c2c2_2_1 :
    Nat.card (QNonexact (Multiplicative (ZMod 2 × ZMod 2)) 2 1) = 2 := by
  let G := Multiplicative (ZMod 2 × ZMod 2)
  let e22 : G ≃* Multiplicative (Fin 2 → ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ![(Multiplicative.toAdd x).1,
        (Multiplicative.toAdd x).2]
      invFun := fun v ↦ Multiplicative.ofAdd (Multiplicative.toAdd v 0, Multiplicative.toAdd v 1)
      left_inv := fun x ↦ by apply Multiplicative.toAdd.injective; ext <;> rfl
      right_inv := fun v ↦ by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
      map_mul' := fun x y ↦ by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl }
  have htame : IsPTameNonexact G 2 := (isPTame_of_elemAbelian ⟨e22⟩).1
  let z : G := Multiplicative.ofAdd (1, 0)
  let w : G := Multiplicative.ofAdd (0, 1)
  let zw : G := Multiplicative.ofAdd (1, 1)
  have hz : z ∈ Loop.centerTorsionSet G 2 :=
    ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
     by decide⟩
  rw [htame 1 (le_refl 1) z hz (by decide)]
  have hθ₁_mem : c2c2Theta1 ∈ restrictedCocycles G 2 1 2 z := by
    have hzr : ∀ x : G, (Multiplicative.toAdd (x * z)).2 = (Multiplicative.toAdd x).2 :=
      fun x ↦ by rw [toAdd_mul]; simp [z]
    have hzl : ∀ x : G, (Multiplicative.toAdd (z * x)).2 = (Multiplicative.toAdd x).2 :=
      fun x ↦ by rw [toAdd_mul]; simp [z]
    rw [mem_restrictedCocycles_self_iff]
    refine ⟨⟨fun x ↦ by ext i; fin_cases i; simp [c2c2Theta1, z],
      fun x y ↦ by ext i; fin_cases i; simp [c2c2Theta1, z, hzr],
      fun x y ↦ by ext i; fin_cases i; simp [c2c2Theta1, z, hzr, hzl],
      fun x y ↦ by ext i; fin_cases i; simp [c2c2Theta1, z, hzl]⟩, ?_⟩
    rw [restrictedOrderCond_iff, Finset.sum_range_succ, Finset.sum_range_one,
      Loop.powLeft_zero, Loop.powLeft_one]
    ext i; fin_cases i; simp [c2c2Theta1, z]
  let o₀ : OOrbits G 2 1 2 z hz := OOrbits.mk 0
  let o₁ : OOrbits G 2 1 2 z hz := OOrbits.mk ⟨c2c2Theta1, hθ₁_mem⟩
  have hne : o₀ ≠ o₁ := by
    intro heq
    rw [OOrbits.eq_iff] at heq; rcases heq with ⟨g, hg⟩
    have hg' : AutStar.actCocycle g.1 c2c2Theta1 = 0 := hg
    let iso : CartesianLoop c2c2Theta1 ≃* CartesianLoop (0 : NormCocycle G (Fin 1 → ZMod 2)) :=
      hg' ▸ isoOfAutStar g.1 c2c2Theta1
    have hsq0 : ∀ u : CartesianLoop (0 : NormCocycle G (Fin 1 → ZMod 2)), u * u = 1 := fun u ↦ by
      apply CartesianLoop.ext
      · rw [CartesianLoop.mul_fst, CartesianLoop.one_fst]
        apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_one]
        ext <;> exact CharTwo.add_self_eq_zero _
      · ext i; fin_cases i
        simp [CartesianLoop.mul_snd, CartesianLoop.one_snd, CharTwo.add_self_eq_zero]
    let v : CartesianLoop c2c2Theta1 := CartesianLoop.mk w 0
    have hv : v * v = 1 := iso.injective <| by rw [map_mul, map_one, hsq0]
    have hval := congrFun (congrArg CartesianLoop.snd hv) 0
    have hww : c2c2Theta1 (w, w) 0 = 1 := by decide
    dsimp only [v] at hval
    rw [CartesianLoop.mul_snd, CartesianLoop.one_snd, Pi.add_apply, Pi.zero_apply,
      CartesianLoop.mk_fst, CartesianLoop.mk_snd, hww] at hval
    revert hval; decide
  have hcases : ∀ o : OOrbits G 2 1 2 z hz, o = o₀ ∨ o = o₁ := by
    intro o; induction o using OOrbits.ind with | _ θ =>
    rcases θ with ⟨θ, hθ⟩
    rw [mem_restrictedCocycles_self_iff] at hθ
    rcases hθ with ⟨⟨hc1, hc2, _, hc4⟩, hord⟩
    rw [restrictedOrderCond_iff, Finset.sum_range_succ, Finset.sum_range_one,
      Loop.powLeft_zero, Loop.powLeft_one, θ.map_one_left, zero_add] at hord
    have hchar : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
    have ⟨hww, hwz, hzw_mul, hzz_mul, hwzw_mul⟩ :
        w * w = 1 ∧ w * z = zw ∧ z * w = zw ∧ z * z = 1 ∧ w * zw = z := by decide
    obtain ⟨u, hu⟩ : ∃ u : ZMod 2, θ (w, w) 0 = u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ZMod 2, θ (w, z) 0 = v := ⟨_, rfl⟩
    have hzz : θ (z, z) 0 = 0 := congrFun hord 0
    have hzw : θ (z, w) 0 = v := (congrFun (hc1 w) 0).trans hv
    have hwwz : θ (w, zw) 0 = u + v := by
      have h := congrFun (hc2 w w) 0
      change θ (w, w) 0 + θ (w * w, z) 0 = θ (w, z) 0 + θ (w, w * z) 0 at h
      rw [hww, hwz, hu, θ.map_one_left, Pi.zero_apply, add_zero, hv] at h
      have h' := congrArg (v + ·) h
      rw [← add_assoc, hchar, zero_add] at h'; exact h'.symm.trans (add_comm v u)
    have hzwz : θ (zw, z) 0 = v := by
      have h := congrFun (hc2 w z) 0
      change θ (w, z) 0 + θ (w * z, z) 0 = θ (z, z) 0 + θ (w, z * z) 0 at h
      rw [hwz, hzz_mul, hv, hzz, θ.map_one_right, Pi.zero_apply, add_zero] at h
      have h' := congrArg (v + ·) h
      rw [← add_assoc, hchar, zero_add, add_zero] at h'; exact h'
    have hzzw : θ (z, zw) 0 = v := (congrFun (hc1 zw) 0).trans hzwz
    have hzww : θ (zw, w) 0 = u + v := by
      have h := congrFun (hc4 w w) 0
      change θ (z, w) 0 + θ (z * w, w) 0 = θ (w, w) 0 + θ (z, w * w) 0 at h
      rw [hzw_mul, hww, hzw, hu, θ.map_one_right, Pi.zero_apply, add_zero] at h
      have h' := congrArg (v + ·) h
      rw [← add_assoc, hchar, zero_add] at h'; exact h'.trans (add_comm v u)
    have hzwzw : θ (zw, zw) 0 = u := by
      have h := congrFun (hc4 w zw) 0
      change θ (z, w) 0 + θ (z * w, zw) 0 = θ (w, zw) 0 + θ (z, w * zw) 0 at h
      rw [hzw_mul, hwzw_mul, hzw, hwwz, hzz, add_zero] at h
      have h' := congrArg (v + ·) h
      rw [← add_assoc, hchar, zero_add, add_left_comm, hchar, add_zero] at h'; exact h'
    let τ : MapZero G (Fin 1 → ZMod 2) :=
      { toFun := fun x ↦ if x = zw then fun _ ↦ v else 0
        map_one' := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (1 : G) ≠ zw) }
    have hx4 : ∀ x : G, x = 1 ∨ x = z ∨ x = w ∨ x = zw := by decide
    have hz2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := fun q ↦ by
      fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hz2 u with rfl | rfl
    · left; rw [OOrbits.eq_iff]
      refine ⟨⟨AutStar.ofTau τ, by simp [mem_autStarStab_iff]⟩, ?_⟩
      change AutStar.actCocycle (AutStar.ofTau τ) 0 = θ
      ext ⟨x, y⟩ i; fin_cases i
      change (AutStar.actCocycle (AutStar.ofTau τ) 0) (x, y) 0 = θ (x, y) 0
      rw [actCocycle_ofTau_apply]
      rcases hz2 v with rfl | rfl <;>
        rcases hx4 x with rfl | rfl | rfl | rfl <;> rcases hx4 y with rfl | rfl | rfl | rfl <;>
        simp only [NormCocycle.zero_apply, NormCocycle.map_one_left, NormCocycle.map_one_right,
          Pi.sub_apply, Pi.zero_apply, zero_add, hu, hv, hzz, hzw, hwwz,
          hzwz, hzzw, hzww, hzwzw, τ, MapZero.coe_mk] <;> decide
    · right; rw [OOrbits.eq_iff]
      refine ⟨⟨AutStar.ofTau τ, by simp [mem_autStarStab_iff]⟩, ?_⟩
      change AutStar.actCocycle (AutStar.ofTau τ) c2c2Theta1 = θ
      ext ⟨x, y⟩ i; fin_cases i
      change (AutStar.actCocycle (AutStar.ofTau τ) c2c2Theta1) (x, y) 0 = θ (x, y) 0
      rw [actCocycle_ofTau_apply]
      rcases hz2 v with rfl | rfl <;>
        rcases hx4 x with rfl | rfl | rfl | rfl <;> rcases hx4 y with rfl | rfl | rfl | rfl <;>
        simp only [NormCocycle.map_one_left, NormCocycle.map_one_right, Pi.add_apply,
          Pi.sub_apply, Pi.zero_apply, zero_add, hu, hv, hzz, hzw, hwwz, hzwz, hzzw,
          hzww, hzwzw, τ, MapZero.coe_mk, c2c2Theta1] <;> decide
  classical
  let _ : Fintype (OOrbits G 2 1 2 z hz) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (OOrbits G 2 1 2 z hz)) = {o₀, o₁} := by
    ext o; simp [hcases o]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]

/-- Table 1 row `n = 8`:
`|\NPL(8)| + 1 = |\boldQ(C_4, 2)| + |\boldQ(C_2 \times C_2, 2)|`. -/
theorem natCard_npl_8 :
    Nat.card (NPL 8) + 1 =
      Nat.card (QClassPrimePow (Multiplicative (ZMod 4)) 2 1) +
        Nat.card (QClassPrimePow (Multiplicative (ZMod 2 × ZMod 2)) 2 1) := by
  classical
  have hunion : NPL 8 = NPLPrimePow 8 2 1 ∪ NPLPrimePow 8 2 2 ∪ NPLPrimePow 8 2 3 := by
    apply Set.Subset.antisymm
    · intro c hc
      obtain ⟨d, hd1, hd3, hmem⟩ := exists_isPExact_two_of_mem_npl (k := 3) (by decide) hc
      have hd123 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd123 with rfl | rfl | rfl
      · exact Or.inl (Or.inl hmem)
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr hmem
    · rintro c ((hc | hc) | hc) <;> exact hc.1
  have hcard_2_3 : Nat.card (NPLPrimePow 8 2 3) = 1 := natCard_nplPrimePow_self 2 3
  have hcard_2_2 : Nat.card (NPLPrimePow 8 2 2) = 1 := by
    let c₀ : LoopIsoClass 8 := LoopIsoClass.of C4C2 card_c4c2
    have hset : NPLPrimePow 8 2 2 = {c₀} := by
      ext c; rw [Set.mem_singleton_iff, ← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]
      constructor
      · rintro ⟨_, hex⟩
        have hZ4 : 4 ≤ Nat.card (Loop.center c.rep) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ = Nat.card (Loop.centerTorsion c.rep 2) := hex.symm
            _ ≤ Nat.card (Loop.center c.rep) :=
                Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        have hq_le : Nat.card (Loop.Quotient (Loop.center c.rep)
            Loop.isNormalSubloop_center) ≤ 2 := by
          have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := c.rep)
          rw [LoopIsoClass.card_rep] at hprod
          have hmul : Nat.card (Loop.Quotient (Loop.center c.rep)
              Loop.isNormalSubloop_center) * 4 ≤ 8 :=
            (Nat.mul_le_mul_left _ hZ4).trans_eq hprod.symm
          omega
        have hassoc := Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le
        let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
        have h := (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c4c2).mp
          (commGroup_order_8_isPExact_2_2_iso_c4c2 (LoopIsoClass.card_rep c) hex)
        rwa [LoopIsoClass.of_rep]
      · intro hc
        rw [LoopIsoClass.of_rep] at hc; subst hc
        obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff c₀ card_c4c2).mpr rfl
        exact ⟨(Loop.isCentrallyNilpotent_group_iff.mpr inferInstance).of_equiv e.symm,
          isPExact_c4c2_2_2.of_equiv e.symm⟩
    rw [hset, natCard_set_eq_toFinset_card]; simp
  have hcard_2_1 : Nat.card (NPLPrimePow 8 2 1) =
      Nat.card (QExact (Multiplicative (ZMod 4)) 2 1) +
        Nat.card (QExact (Multiplicative (ZMod 2 × ZMod 2)) 2 1) := by
    have h4 : nplFinset 4 = {loopClassC4, loopClassC2C2} := by convert nplFinset_four_eq
    rw [nilpotent_decomposition Nat.prime_two (by decide), show 8 / 2 ^ 1 = 4 by decide,
      h4, Finset.sum_pair loopClassC4_ne_loopClassC2C2]
    obtain ⟨e1⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassC4 _).mpr rfl
    obtain ⟨e2⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassC2C2 _).mpr rfl
    rw [Nat.card_congr (QExact.equivOfMulEquiv e1 2 1),
      Nat.card_congr (QExact.equivOfMulEquiv e2 2 1)]
  let s1 := (NPLPrimePow 8 2 1).toFinite.toFinset
  let s2 := (NPLPrimePow 8 2 2).toFinite.toFinset
  let s3 := (NPLPrimePow 8 2 3).toFinite.toFinset
  have hdisj : ∀ {d₁ d₂ : ℕ}, d₁ ≠ d₂ →
      Disjoint (NPLPrimePow 8 2 d₁).toFinite.toFinset (NPLPrimePow 8 2 d₂).toFinite.toFinset :=
    fun hne ↦ Finset.disjoint_left.mpr fun c hc1 hc2 ↦
      Set.disjoint_left.mp (nplPrimePow_disjoint (m := 8) (p := 2) (by decide) hne)
        ((Set.Finite.mem_toFinset _).mp hc1) ((Set.Finite.mem_toFinset _).mp hc2)
  have hunion_fin : (NPL 8).toFinite.toFinset = s1 ∪ s2 ∪ s3 := by
    ext c; rw [Set.Finite.mem_toFinset, hunion]
    simp only [s1, s2, s3, Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hsum : Nat.card (NPL 8) =
      Nat.card (NPLPrimePow 8 2 1) + Nat.card (NPLPrimePow 8 2 2) +
        Nat.card (NPLPrimePow 8 2 3) := by
    rw [natCard_set_eq_toFinset_card, hunion_fin,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj (by decide), hdisj (by decide)⟩),
      Finset.card_union_of_disjoint (hdisj (by decide)), ← natCard_set_eq_toFinset_card,
      ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card]
  have hq4 := natCard_qExact_add_qNonexact_eq (Multiplicative (ZMod 4)) 2 1
  have hq22 := natCard_qExact_add_qNonexact_eq (Multiplicative (ZMod 2 × ZMod 2)) 2 1
  have hne4 := natCard_qNonexact_c4_2_1
  have hne22 := natCard_qNonexact_c2c2_2_1
  omega

end OrderEight

/-! ### 2. Order `n = 12` and Table 1 Double-Subtraction Erratum -/

section OrderTwelve

private theorem card_c4c3 : Nat.card (Multiplicative (ZMod 4 × ZMod 3)) = 12 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private theorem card_c2c2c3 :
    Nat.card (Multiplicative ((ZMod 2 × ZMod 2) × ZMod 3)) = 12 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod]

private noncomputable def loopClassC4C3 : LoopIsoClass 12 :=
  LoopIsoClass.of (Multiplicative (ZMod 4 × ZMod 3)) card_c4c3

private noncomputable def loopClassC2C2C3 : LoopIsoClass 12 :=
  LoopIsoClass.of (Multiplicative ((ZMod 2 × ZMod 2) × ZMod 3)) card_c2c2c3

private theorem commGroup_order_12_iso {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 12) :
    Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 3)) ∨
      Nonempty (G ≃* Multiplicative ((ZMod 2 × ZMod 2) × ZMod 3)) := by
  let P2 : Subgroup G := (powMonoidHom 4 : G →* G).ker
  let P3 : Subgroup G := (powMonoidHom 3 : G →* G).ker
  let φ : P2 × P3 →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime (by decide : Nat.Coprime 4 3)
      a₁.2 a₂.2 b₁.2 b₂.2 h
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hg12 : g ^ 12 = 1 := hcard ▸ pow_card_eq_one'
    have hg3 : (g ^ 3)⁻¹ ∈ P2 := by
      change ((g ^ 3)⁻¹) ^ 4 = 1
      rw [inv_pow, ← pow_mul, show 3 * 4 = 12 by rfl, hg12, inv_one]
    have hg4 : g ^ 4 ∈ P3 := by
      change (g ^ 4) ^ 3 = 1; rw [← pow_mul, show 4 * 3 = 12 by rfl, hg12]
    refine ⟨(⟨(g ^ 3)⁻¹, hg3⟩, ⟨g ^ 4, hg4⟩), ?_⟩
    change (g ^ 3)⁻¹ * g ^ 4 = g
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, ← mul_assoc, inv_mul_cancel, one_mul]
  let e : P2 × P3 ≃* G := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hprod : Nat.card P2 * Nat.card P3 = 12 := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hcard]
  have hP2 : IsPGroup 2 P2 := fun a ↦ ⟨2, Subtype.ext (by change (a.1 : G) ^ 4 = 1; exact a.2)⟩
  have hP3 : IsPGroup 3 P3 := fun b ↦ ⟨1, Subtype.ext (by change (b.1 : G) ^ 3 = 1; exact b.2)⟩
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp hP2; obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hP3
  rw [hi, hj] at hprod
  have hi_le : i ≤ 3 := by
    have h1 : 2 ^ i ≤ 12 := hprod ▸ Nat.le_mul_of_pos_right _ (pow_pos (by decide) j)
    by_contra hi4
    have h16 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hj_le : j ≤ 2 := by
    have h1 : 3 ^ j ≤ 12 := hprod ▸ Nat.le_mul_of_pos_left _ (pow_pos (by decide) i)
    by_contra hj3
    have h27 : 3 ^ 3 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hij : i = 2 ∧ j = 1 := by interval_cases i <;> interval_cases j <;> simp_all
  have hcard2 : Nat.card P2 = 4 := by rw [hi, hij.1]; norm_num
  have hcard3 : Nat.card P3 = 3 := by rw [hj, hij.2, pow_one]
  let e3 : P3 ≃* Multiplicative (ZMod 3) := mulEquivOfPrimeCardEq hcard3
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  rcases commGroup_order_4_iso hcard2 with h | h
  · obtain ⟨e2⟩ := h
    exact Or.inl ⟨e.symm.trans ((e2.prodCongr e3).trans (mulProdEquiv (ZMod 4) (ZMod 3)))⟩
  · obtain ⟨e2⟩ := h
    exact Or.inr
      ⟨e.symm.trans ((e2.prodCongr e3).trans (mulProdEquiv (ZMod 2 × ZMod 2) (ZMod 3)))⟩

private theorem card_quotient_center_le_two_of_pCenters_12 {L : Type*} [Loop L] [Finite L]
    (hL12 : Nat.card L = 12) (d₁ d₂ : ℕ) (h1 : IsPExact L 2 d₁) (h2 : IsPExact L 3 d₂)
    (hge : 6 ≤ 2 ^ d₁ * 3 ^ d₂) :
    (∀ x y z : L, (x * y) * z = x * (y * z)) ∧ (∀ x y : L, x * y = y * x) := by
  let _ := Loop.centerGroup L
  let ψ : Loop.centerTorsion L 2 × Loop.centerTorsion L 3 →* Loop.center L :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ by dsimp; exact mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective ψ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime (by decide : Nat.Coprime 2 3)
      ((Loop.centerTorsion_isElemAbelian L 2).pow_eq_one a₁.2)
      ((Loop.centerTorsion_isElemAbelian L 2).pow_eq_one a₂.2)
      ((Loop.centerTorsion_isElemAbelian L 3).pow_eq_one b₁.2)
      ((Loop.centerTorsion_isElemAbelian L 3).pow_eq_one b₂.2) h
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hle : 2 ^ d₁ * 3 ^ d₂ ≤ Nat.card (Loop.center L) := by
    rw [← h1, ← h2, ← Nat.card_prod]; exact Nat.card_le_card_of_injective ψ hinj
  have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := L)
  rw [hL12] at hprod
  have hq_le : Nat.card (Loop.Quotient (Loop.center L) Loop.isNormalSubloop_center) ≤ 2 := by
    have hmul_le :
        Nat.card (Loop.Quotient (Loop.center L) Loop.isNormalSubloop_center) * 6 ≤ 12 :=
      (Nat.mul_le_mul_left _ (hge.trans hle)).trans_eq hprod.symm
    omega
  exact Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le

private theorem nplPrimePow_12_2_1_inter_3_1 :
    NPLPrimePow 12 2 1 ∩ NPLPrimePow 12 3 1 = {loopClassC4C3} := by
  ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hc1, hc2⟩
    rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc1 hc2
    have hassoc := card_quotient_center_le_two_of_pCenters_12 (LoopIsoClass.card_rep c) 1 1
      hc1.2 hc2.2 (by decide)
    let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
    rcases commGroup_order_12_iso (LoopIsoClass.card_rep c) with h | h
    · exact (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c4c3).mp h
    · obtain ⟨e⟩ := h; have h2 := hc1.2.of_equiv e
      rw [isPExact_def, isPExact_c2c2c3_2_2] at h2; omega
  · rintro rfl; refine ⟨?_, ?_⟩ <;> rw [loopClassC4C3, mem_NPLPrimePow_of_iff]
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c4c3_2_1⟩
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c4c3_3_1⟩

private theorem nplPrimePow_12_2_2_inter_3_1 :
    NPLPrimePow 12 2 2 ∩ NPLPrimePow 12 3 1 = {loopClassC2C2C3} := by
  ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hc1, hc2⟩
    rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc1 hc2
    have hassoc := card_quotient_center_le_two_of_pCenters_12 (LoopIsoClass.card_rep c) 2 1
      hc1.2 hc2.2 (by decide)
    let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
    rcases commGroup_order_12_iso (LoopIsoClass.card_rep c) with h | h
    · obtain ⟨e⟩ := h; have h2 := hc1.2.of_equiv e
      rw [isPExact_def, isPExact_c4c3_2_1] at h2; omega
    · exact (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c2c2c3).mp h
  · rintro rfl; refine ⟨?_, ?_⟩ <;> rw [loopClassC2C2C3, mem_NPLPrimePow_of_iff]
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c2c2c3_2_2⟩
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c2c2c3_3_1⟩

private theorem npl_12_eq_union :
    NPL 12 = NPLPrimePow 12 2 1 ∪ NPLPrimePow 12 2 2 ∪ NPLPrimePow 12 3 1 := by
  apply Set.Subset.antisymm
  · intro c hc
    have ⟨h1lt, hdvd⟩ := one_lt_card_center_and_dvd (by decide) hc
    have hnil : Loop.IsCentrallyNilpotent c.rep := by
      rwa [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
    have h23 : 2 ∣ Nat.card (Loop.center c.rep) ∨ 3 ∣ Nat.card (Loop.center c.rep) := by
      have hle : Nat.card (Loop.center c.rep) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
      interval_cases hcardZ : Nat.card (Loop.center c.rep) <;> simp_all
    rcases h23 with h2 | h3
    · obtain ⟨d, hd_pos, hdvd2, hd⟩ := exists_primePow_centerTorsion (p := 2)
        (LoopIsoClass.card_rep c) h2
      have hd12 : d = 1 ∨ d = 2 := by
        by_contra h
        have h8 : 8 ∣ 12 := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ d)).trans hdvd2
        revert h8; decide
      rcases hd12 with rfl | rfl
      · exact Or.inl (Or.inl (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩))
      · exact Or.inl (Or.inr (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩))
    · obtain ⟨d, hd_pos, hdvd3, hd⟩ := exists_primePow_centerTorsion (p := 3)
        (LoopIsoClass.card_rep c) h3
      have hd1 : d = 1 := by
        by_contra hne
        have h9 : 9 ∣ 12 := (Nat.pow_dvd_pow 3 (by omega : 2 ≤ d)).trans hdvd3
        revert h9; decide
      subst hd1
      exact Or.inr (by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩)
  · rintro c ((hc | hc) | hc) <;> exact hc.1

private theorem natCard_nplPrimePow_12_3_1 : Nat.card (NPLPrimePow 12 3 1) = TS 4 3 1 := by
  simpa only [show 12 / 3 ^ 1 = 4 by decide] using
    natCard_nplPrimePow_eq_TS (m := 12) (p := 3) (d := 1) (by decide)
      fun F _ ↦ isPTameNonexact_of_mem_nplFinset_coprime (by decide) F

private theorem loopClassC4C3_ne_loopClassC2C2C3 : loopClassC4C3 ≠ loopClassC2C2C3 := fun heq ↦ by
  have h1 := (nplPrimePow_12_2_1_inter_3_1 ▸ Set.mem_singleton loopClassC4C3).1
  have h2 := (nplPrimePow_12_2_2_inter_3_1 ▸ Set.mem_singleton loopClassC2C2C3).1
  exact Set.disjoint_left.mp (nplPrimePow_disjoint (m := 12) (p := 2) (by decide) (by decide))
    h1 (heq ▸ h2)

/-- Repaired Table 1 row `n = 12` using unstretched-unrestricted `TS(4, 3)`:
`|\NPL(12)| + 2 = TS(4, 3) + TS(6, 2) + |\boldQ(C_3, 4)|`. -/
theorem natCard_npl_12 :
    Nat.card (NPL 12) + 2 =
      TS 4 3 1 + TS 6 2 1 + Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 2 2) := by
  classical
  let s1 := (NPLPrimePow 12 2 1).toFinite.toFinset
  let s2 := (NPLPrimePow 12 2 2).toFinite.toFinset
  let s3 := (NPLPrimePow 12 3 1).toFinite.toFinset
  have h12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun c hc1 hc2 ↦
    Set.disjoint_left.mp (nplPrimePow_disjoint (m := 12) (p := 2) (by decide) (by decide))
      ((Set.Finite.mem_toFinset _).mp hc1) ((Set.Finite.mem_toFinset _).mp hc2)
  have h13 : s1 ∩ s3 = {loopClassC4C3} := by
    ext c; rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Finset.mem_singleton]
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using
      congrArg (c ∈ ·) nplPrimePow_12_2_1_inter_3_1
  have h23 : s2 ∩ s3 = {loopClassC2C2C3} := by
    ext c; rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Finset.mem_singleton]
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using
      congrArg (c ∈ ·) nplPrimePow_12_2_2_inter_3_1
  have hunion : (NPL 12).toFinite.toFinset = s1 ∪ s2 ∪ s3 := by
    ext c; rw [Set.Finite.mem_toFinset, npl_12_eq_union]
    simp only [s1, s2, s3, Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hcard_union : Nat.card (NPL 12) + 2 =
      Nat.card (NPLPrimePow 12 3 1) + Nat.card (NPLPrimePow 12 2 1) +
        Nat.card (NPLPrimePow 12 2 2) := by
    have h1 := Finset.card_union_add_card_inter (s1 ∪ s2) s3
    rw [← hunion, Finset.union_inter_distrib_right, h13, h23, Finset.card_union_of_disjoint h12,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr
        loopClassC4C3_ne_loopClassC2C2C3),
      Finset.card_singleton, Finset.card_singleton, ← natCard_set_eq_toFinset_card,
      ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card,
      ← natCard_set_eq_toFinset_card] at h1
    omega
  have hc21 : Nat.card (NPLPrimePow 12 2 1) = TS 6 2 1 := by
    simpa only [show 12 / 2 ^ 1 = 6 by decide] using
      natCard_nplPrimePow_eq_TS (m := 12) (p := 2) (d := 1) (by decide)
        fun F hF ↦ isPTameNonexact_two_of_mem_nplFinset (by decide) (by decide) F hF
  have hc22 : Nat.card (NPLPrimePow 12 2 2) =
      Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 2 2) :=
    natCard_nplPrimePow_of_prime_quot (m := 12) (p := 2) (d := 2) (q := 3) (by decide) (by decide)
  rw [hcard_union, natCard_nplPrimePow_12_3_1, hc21, hc22]

/-- Erratum for Table 1 row `n = 12`: `TS(4, 3; 2) + 2 = TS(4, 3)`, so subtracting `2` from
`TS(4, 3; 2) + TS(6, 2) + |\boldQ(C_3, 4)|` double-subtracts the two abelian groups
`C_4 × C_3` and `C_2^2 × C_3`. -/
theorem errata_table1_n12_double_subtraction :
    TSStretched 4 3 1 2 + 2 = TS 4 3 1 := by
  classical
  have huns : Nat.card { c : NPLPrimePow 12 3 1 // Loop.centerTorsionSet c.1.rep 2 = {1} } =
      TSStretched 4 3 1 2 := by
    simpa only [show 12 / 3 ^ 1 = 4 by decide] using
      natCard_nplPrimePow_unstretched_eq_TSStretched (m := 12) (p := 3) (d := 1) (r := 2)
        (by decide) fun F _ ↦ isPTameNonexact_of_mem_nplFinset_coprime (by decide) F
  let _ : Fintype (NPLPrimePow 12 3 1) := Fintype.ofFinite _
  let U : Finset (NPLPrimePow 12 3 1) :=
    Finset.univ.filter fun c ↦ Loop.centerTorsionSet c.1.rep 2 = {1}
  have hmem1 : loopClassC4C3 ∈ NPLPrimePow 12 3 1 :=
    (nplPrimePow_12_2_1_inter_3_1 ▸ Set.mem_singleton loopClassC4C3).2
  have hmem2 : loopClassC2C2C3 ∈ NPLPrimePow 12 3 1 :=
    (nplPrimePow_12_2_2_inter_3_1 ▸ Set.mem_singleton loopClassC2C2C3).2
  have hne : (⟨loopClassC4C3, hmem1⟩ : NPLPrimePow 12 3 1) ≠ ⟨loopClassC2C2C3, hmem2⟩ :=
    fun h ↦ loopClassC4C3_ne_loopClassC2C2C3 (congrArg Subtype.val h)
  have hcompl : Uᶜ = {⟨loopClassC4C3, hmem1⟩, ⟨loopClassC2C2C3, hmem2⟩} := by
    ext ⟨c, hc⟩
    simp only [U, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
    constructor
    · intro hne1
      obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow c.rep (p := 2)
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have h0 : d = 0 := by omega
        exact hne1 (centerTorsionSet_eq_singleton_of_card_one (by rw [hd, h0, pow_zero]))
      have hdvd : 2 ^ d ∣ 12 := by
        rw [← hd, ← Loop.natCard_centerTorsionSet_eq]
        simpa only [LoopIsoClass.card_rep] using
          (Loop.isNormalSubloop_centerTorsionSet c.rep 2).natCard_dvd
      have hnil : Loop.IsCentrallyNilpotent c.rep := by
        have hc1 := hc.1; rwa [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc1
      have hd12 : d = 1 ∨ d = 2 := by
        by_contra h
        have h8 : 8 ∣ 12 := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ d)).trans hdvd
        revert h8; decide
      rcases hd12 with rfl | rfl
      · left; exact Set.mem_singleton_iff.mp (nplPrimePow_12_2_1_inter_3_1 ▸
          ⟨by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩, hc⟩)
      · right; exact Set.mem_singleton_iff.mp (nplPrimePow_12_2_2_inter_3_1 ▸
          ⟨by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩, hc⟩)
    · rintro (rfl | rfl) htriv
      · have h21 := (nplPrimePow_12_2_1_inter_3_1 ▸ Set.mem_singleton loopClassC4C3).1
        rw [← LoopIsoClass.of_rep loopClassC4C3, mem_NPLPrimePow_of_iff] at h21
        have hcard : Nat.card (Loop.centerTorsionSet loopClassC4C3.rep 2) = 2 := by
          rw [Loop.natCard_centerTorsionSet_eq, h21.2]; norm_num
        rw [htriv, Nat.card_unique] at hcard; omega
      · have h22 := (nplPrimePow_12_2_2_inter_3_1 ▸ Set.mem_singleton loopClassC2C2C3).1
        rw [← LoopIsoClass.of_rep loopClassC2C2C3, mem_NPLPrimePow_of_iff] at h22
        have hcard : Nat.card (Loop.centerTorsionSet loopClassC2C2C3.rep 2) = 4 := by
          rw [Loop.natCard_centerTorsionSet_eq, h22.2]; norm_num
        rw [htriv, Nat.card_unique] at hcard; omega
  have hsum := Finset.card_add_card_compl U
  rw [show U.card = TSStretched 4 3 1 2 by rw [← huns, Nat.card_eq_fintype_card,
    Fintype.card_subtype], hcompl, Finset.card_pair hne, ← Nat.card_eq_fintype_card,
    natCard_nplPrimePow_12_3_1] at hsum
  exact hsum

/-- Repaired Table 1 row `n = 12` using `TS(4, 3; 2)` (with no `- 2` term):
`|\NPL(12)| = TS(4, 3; 2) + TS(6, 2) + |\boldQ(C_3, 4)|`. -/
theorem natCard_npl_12_unstretched :
    Nat.card (NPL 12) =
      TSStretched 4 3 1 2 + TS 6 2 1 +
        Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 2 2) := by
  have h1 := natCard_npl_12
  have h2 := errata_table1_n12_double_subtraction
  omega

end OrderTwelve

/-! ### 3. Non-`2`-Tameness of `C_4 × C_2` and Order `n = 16` -/

section OrderSixteen

private def pullCocycle {F₁ F₂ A : Type*} [MulOneClass F₁] [MulOneClass F₂] [AddCommGroup A]
    (e : F₁ ≃* F₂) (θ : NormCocycle F₂ A) : NormCocycle F₁ A where
  toFun p := θ (e p.1, e p.2)
  map_one_left' _ := by rw [map_one, θ.map_one_left]
  map_one_right' _ := by rw [map_one, θ.map_one_right]

private def conjAutStar {F₁ F₂ A : Type*} [MulOneClass F₁] [MulOneClass F₂] [AddCommGroup A]
    (e : F₁ ≃* F₂) (g : AutStar F₁ A) : AutStar F₂ A where
  alpha := e.symm.trans (g.alpha.trans e)
  beta := g.beta
  tau := { toFun := fun y ↦ g.tau (e.symm y), map_one' := by rw [map_one, g.tau.map_one] }

private theorem pullCocycle_mem_restrictedCocycles {F₁ F₂ : Type*} [Loop F₁] [Loop F₂]
    {p d : ℕ} (e : F₁ ≃* F₂) {z : F₁} {θ : NormCocycle F₂ (Fin d → ZMod p)} :
    pullCocycle e θ ∈ restrictedCocycles F₁ p d p z ↔
      θ ∈ restrictedCocycles F₂ p d p (e z) := by
  rw [mem_restrictedCocycles_self_iff, mem_restrictedCocycles_self_iff]
  constructor
  · rintro ⟨⟨hc1, hc2, hc3, hc4⟩, hord⟩
    refine ⟨⟨fun x ↦ by simpa [pullCocycle] using hc1 (e.symm x),
      fun x y ↦ by simpa [pullCocycle, map_mul] using hc2 (e.symm x) (e.symm y),
      fun x y ↦ by simpa [pullCocycle, map_mul] using hc3 (e.symm x) (e.symm y),
      fun x y ↦ by simpa [pullCocycle, map_mul] using hc4 (e.symm x) (e.symm y)⟩, ?_⟩
    rw [restrictedOrderCond_iff] at hord ⊢
    convert hord using 2 with i
    exact (congrArg (fun u ↦ θ (u, e z)) (Loop.map_powLeft e.toMonoidHom z i)).symm
  · rintro ⟨⟨hc1, hc2, hc3, hc4⟩, hord⟩
    refine ⟨⟨fun x ↦ hc1 (e x),
      fun x y ↦ by simpa [pullCocycle, map_mul] using hc2 (e x) (e y),
      fun x y ↦ by simpa [pullCocycle, map_mul] using hc3 (e x) (e y),
      fun x y ↦ by simpa [pullCocycle, map_mul] using hc4 (e x) (e y)⟩, ?_⟩
    rw [restrictedOrderCond_iff] at hord ⊢
    convert hord using 2 with i
    exact congrArg (fun u ↦ θ (u, e z)) (Loop.map_powLeft e.toMonoidHom z i)

private theorem pullCocycle_actCocycle {F₁ F₂ A : Type*} [MulOneClass F₁] [MulOneClass F₂]
    [AddCommGroup A] (e : F₁ ≃* F₂) (g : AutStar F₁ A) (θ : NormCocycle F₂ A) :
    pullCocycle e (AutStar.actCocycle (conjAutStar e g) θ) =
      AutStar.actCocycle g (pullCocycle e θ) :=
  NormCocycle.ext_curry fun x y ↦ by
    change (AutStar.actCocycle (conjAutStar e g) θ) (e x, e y) =
      (AutStar.actCocycle g (pullCocycle e θ)) (x, y)
    simp [AutStar.actCocycle_apply, pullCocycle, conjAutStar, map_mul]

private theorem conjAutStar_mem_autStarStab_iff {F₁ F₂ : Type*} [Loop F₁] [Loop F₂]
    {p d : ℕ} (e : F₁ ≃* F₂) {z : F₁} (hz : z ∈ Loop.center F₁)
    (g : AutStar F₁ (Fin d → ZMod p)) :
    conjAutStar e g ∈ AutStarStab F₂ p d (e z) ((Loop.map_mem_center_iff e z).mpr hz) ↔
      g ∈ AutStarStab F₁ p d z hz := by
  let _ := Loop.centerGroup F₁; let _ := Loop.centerGroup F₂
  rw [mem_autStarStab_iff, mem_autStarStab_iff]
  have h1 : (⟨(conjAutStar e g).alpha (e z),
      (Loop.map_mem_center_iff (conjAutStar e g).alpha (e z)).mpr
        ((Loop.map_mem_center_iff e z).mpr hz)⟩ : Loop.center F₂) =
      Loop.centerGroupEquiv e ⟨g.alpha z, (Loop.map_mem_center_iff g.alpha z).mpr hz⟩ :=
    Subtype.ext (by simp [conjAutStar])
  have h2 : (⟨e z, (Loop.map_mem_center_iff e z).mpr hz⟩ : Loop.center F₂) =
      Loop.centerGroupEquiv e ⟨z, hz⟩ := Subtype.ext rfl
  rw [h1, h2]
  change Subgroup.zpowers ((Loop.centerGroupEquiv e).toMonoidHom _) =
    Subgroup.zpowers ((Loop.centerGroupEquiv e).toMonoidHom _) ↔ _
  rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
  exact (Subgroup.map_injective (Loop.centerGroupEquiv e).injective).eq_iff

private theorem natCard_oorbits_of_mulEquiv {F₁ F₂ : Type*} [Loop F₁] [Loop F₂]
    {p d : ℕ} (e : F₁ ≃* F₂) {z : F₁} (hz : z ∈ Loop.centerTorsionSet F₁ p) :
    Nat.card (OOrbits F₂ p d p (e z) ((Loop.map_mem_centerTorsionSet_iff e p z).mpr hz)) =
      Nat.card (OOrbits F₁ p d p z hz) := by
  let hz2 := (Loop.map_mem_centerTorsionSet_iff e p z).mpr hz
  let _ := mulActionOppositeRestrictedCocycles F₁ p d p z hz
  let _ := mulActionOppositeRestrictedCocycles F₂ p d p (e z) hz2
  let toFun : OOrbits F₂ p d p (e z) hz2 → OOrbits F₁ p d p z hz :=
    Quotient.lift (fun θ ↦ OOrbits.mk (hz := hz)
      ⟨pullCocycle e θ.1, (pullCocycle_mem_restrictedCocycles e).mpr θ.2⟩) fun θ₁ θ₂ hrel ↦ by
      have heq : OOrbits.mk (hz := hz2) θ₁ = OOrbits.mk (hz := hz2) θ₂ := Quotient.sound hrel
      rw [OOrbits.eq_iff] at heq ⊢; rcases heq with ⟨⟨g, hg⟩, hact⟩
      let g₁ : AutStar F₁ (Fin d → ZMod p) := conjAutStar e.symm g
      have hconj : conjAutStar e g₁ = g := by
        cases g with | mk α β τ =>
        change AutStar.mk _ _ _ = AutStar.mk α β τ
        congr 1 <;> (ext y; simp [g₁, conjAutStar])
      refine ⟨⟨g₁, (conjAutStar_mem_autStarStab_iff e hz.1 g₁).mp (hconj.symm ▸ hg)⟩, ?_⟩
      change AutStar.actCocycle g₁ (pullCocycle e θ₂.1) = pullCocycle e θ₁.1
      rw [← pullCocycle_actCocycle e g₁ θ₂.1, hconj, hact]
  let invFun : OOrbits F₁ p d p z hz → OOrbits F₂ p d p (e z) hz2 :=
    Quotient.lift (fun θ ↦ OOrbits.mk (hz := hz2)
      ⟨pullCocycle e.symm θ.1, (pullCocycle_mem_restrictedCocycles e.symm).mpr
        (by rw [e.symm_apply_apply]; exact θ.2)⟩) fun θ₁ θ₂ hrel ↦ by
      have heq : OOrbits.mk (hz := hz) θ₁ = OOrbits.mk (hz := hz) θ₂ := Quotient.sound hrel
      rw [OOrbits.eq_iff] at heq ⊢; rcases heq with ⟨⟨g, hg⟩, hact⟩
      refine ⟨⟨conjAutStar e g, (conjAutStar_mem_autStarStab_iff e hz.1 g).mpr hg⟩, ?_⟩
      change AutStar.actCocycle (conjAutStar e g) (pullCocycle e.symm θ₂.1) =
        pullCocycle e.symm θ₁.1
      have hback : pullCocycle e (AutStar.actCocycle (conjAutStar e g) (pullCocycle e.symm θ₂.1)) =
          pullCocycle e (pullCocycle e.symm θ₁.1) := by
        rw [pullCocycle_actCocycle e g (pullCocycle e.symm θ₂.1)]
        have hp : ∀ η : NormCocycle F₁ (Fin d → ZMod p),
            pullCocycle e (pullCocycle e.symm η) = η := fun η ↦
          NormCocycle.ext_curry fun x y ↦ by simp [pullCocycle]
        rw [hp θ₂.1, hp θ₁.1, hact]
      exact NormCocycle.ext_curry fun x y ↦ by
        simpa [pullCocycle] using congrFun (congrArg DFunLike.coe hback) (e.symm x, e.symm y)
  refine Nat.card_congr ⟨toFun, invFun, fun o ↦ ?_, fun o ↦ ?_⟩
  · induction o using OOrbits.ind with | _ θ =>
    change OOrbits.mk (hz := hz2) _ = OOrbits.mk (hz := hz2) θ
    congr 1; exact Subtype.ext (NormCocycle.ext_curry fun x y ↦ by simp [pullCocycle])
  · induction o using OOrbits.ind with | _ θ =>
    change OOrbits.mk (hz := hz) _ = OOrbits.mk (hz := hz) θ
    congr 1; exact Subtype.ext (NormCocycle.ext_curry fun x y ↦ by simp [pullCocycle])

private theorem isPTameNonexact_of_mulEquiv {F₁ F₂ : Type*} [Loop F₁] [Finite F₁]
    [Loop F₂] [Finite F₂] {p : ℕ} [Fact p.Prime] (e : F₁ ≃* F₂)
    (ht : IsPTameNonexact F₁ p) : IsPTameNonexact F₂ p := by
  intro d hd z₂ hz₂ hz₂1
  let z₁ := e.symm z₂
  have hz₁ : z₁ ∈ Loop.centerTorsionSet F₁ p :=
    (Loop.map_mem_centerTorsionSet_iff e.symm p z₂).mpr hz₂
  have hz₁1 : z₁ ≠ 1 := fun h ↦ hz₂1 (e.symm.injective (h.trans (map_one e.symm).symm))
  have hq1 := natCard_qExact_add_qNonexact_eq F₁ p d
  have hq2 := natCard_qExact_add_qNonexact_eq F₂ p d
  have hqe : Nat.card (QExact F₁ p d) = Nat.card (QExact F₂ p d) :=
    Nat.card_congr (QExact.equivOfMulEquiv e p d)
  have hqc : Nat.card (QClassPrimePow F₁ p d) = Nat.card (QClassPrimePow F₂ p d) :=
    Nat.card_congr (QClass.congrLeft e (Fin d → ZMod p))
  have hnon : Nat.card (QNonexact F₂ p d) = Nat.card (QNonexact F₁ p d) := by omega
  rw [hnon, ht d hd z₁ hz₁ hz₁1, ← natCard_oorbits_of_mulEquiv (d := d) e.symm hz₂]

private def c4c2Theta8 : NormCocycle C4C2 (Fin 1 → ZMod 2) where
  toFun p := fun _ ↦
    if 4 ≤ (Multiplicative.toAdd p.1).1.val + (Multiplicative.toAdd p.2).1.val then 1 else 0
  map_one_left' y := by
    ext i; have hy : (Multiplicative.toAdd y).1.val < 4 := (Multiplicative.toAdd y).1.val_lt
    simp [Nat.not_le.mpr hy]
  map_one_right' x := by
    ext i; have hx : (Multiplicative.toAdd x).1.val < 4 := (Multiplicative.toAdd x).1.val_lt
    simp [Nat.not_le.mpr hx]

/-- `C_4 × C_2` does not satisfy `IsPTameNonexact C4C2 2`, because `|\boldO(C_4 × C_2, 2, z₂)| ≥ 2`
(distinguished by `C_4 × C_2^2` and `C_8 × C_2`) and `lem_C4C2_nonexact` then forces
`|\boldQnonexact(C_4 × C_2, 2)| > |\boldO(C_4 × C_2, 2, z₁)|`. -/
theorem not_isPTameNonexact_c4c2 : ¬ IsPTameNonexact C4C2 2 := by
  intro htame
  have h1 := lem_C4C2_nonexact c4c2Z1 c4c2Z2 c4c2_quotient_z1 c4c2_quotient_z2 1
  have h2 := htame 1 (le_refl 1) c4c2Z1 c4c2_z1_mem (by decide)
  have hcard_z2 : Nat.card (OOrbits C4C2 2 1 2 c4c2Z2 c4c2_z2_mem) = 1 := by omega
  have hθ_mem : c4c2Theta8 ∈ restrictedCocycles C4C2 2 1 2 c4c2Z2 := by
    have hfst : ∀ x : C4C2, (Multiplicative.toAdd (x * c4c2Z2)).1 = (Multiplicative.toAdd x).1 ∧
        (Multiplicative.toAdd (c4c2Z2 * x)).1 = (Multiplicative.toAdd x).1 := by
      have hz2 : (Multiplicative.toAdd c4c2Z2).1 = 0 := by decide
      intro x
      exact ⟨by rw [toAdd_mul, Prod.fst_add, hz2, add_zero],
        by rw [toAdd_mul, Prod.fst_add, hz2, zero_add]⟩
    have hzl : ∀ x : C4C2, c4c2Theta8 (c4c2Z2, x) = 0 := fun x ↦ by
      ext i; have hx : (Multiplicative.toAdd x).1.val < 4 := (Multiplicative.toAdd x).1.val_lt
      change (if 4 ≤ (0 : ZMod 4).val + (Multiplicative.toAdd x).1.val then 1 else 0) = 0
      rw [ZMod.val_zero, zero_add, ite_eq_right_iff]; exact fun h ↦ absurd h (Nat.not_le.mpr hx)
    have hzr : ∀ x : C4C2, c4c2Theta8 (x, c4c2Z2) = 0 := fun x ↦ by
      ext i; have hx : (Multiplicative.toAdd x).1.val < 4 := (Multiplicative.toAdd x).1.val_lt
      change (if 4 ≤ (Multiplicative.toAdd x).1.val + (0 : ZMod 4).val then 1 else 0) = 0
      rw [ZMod.val_zero, add_zero, ite_eq_right_iff]; exact fun h ↦ absurd h (Nat.not_le.mpr hx)
    have hs (x y : C4C2) : c4c2Theta8 (x * c4c2Z2, y) = c4c2Theta8 (x, y) ∧
        c4c2Theta8 (x, y * c4c2Z2) = c4c2Theta8 (x, y) ∧
        c4c2Theta8 (c4c2Z2 * x, y) = c4c2Theta8 (x, y) ∧
        c4c2Theta8 (x, c4c2Z2 * y) = c4c2Theta8 (x, y) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;>
        change (if 4 ≤ _ then _ else _) = (if 4 ≤ _ then _ else _) <;>
        simp only [(hfst x).1, (hfst y).1, (hfst x).2, (hfst y).2]
    rw [mem_restrictedCocycles_self_iff]
    refine ⟨⟨fun x ↦ by rw [hzl, hzr],
      fun x y ↦ by rw [hzr, hzr, (hs x y).2.1, add_zero, zero_add],
      fun x y ↦ by rw [hzr, hzl, (hs x y).1, (hs x y).2.2.2, zero_add],
      fun x y ↦ by rw [hzl, hzl, (hs x y).2.2.1, zero_add, add_zero]⟩, ?_⟩
    rw [restrictedOrderCond_iff, Finset.sum_range_succ, Finset.sum_range_one,
      Loop.powLeft_zero, Loop.powLeft_one, c4c2Theta8.map_one_left, hzl, add_zero]
  rw [Nat.card_eq_one_iff_unique] at hcard_z2; rcases hcard_z2 with ⟨hsub, _⟩
  have heq : OOrbits.mk (hz := c4c2_z2_mem) 0 =
      OOrbits.mk (hz := c4c2_z2_mem) ⟨c4c2Theta8, hθ_mem⟩ :=
    @Subsingleton.elim _ hsub _ _
  rw [OOrbits.eq_iff] at heq; rcases heq with ⟨g, hg⟩
  have hg' : AutStar.actCocycle g.1 c4c2Theta8 = 0 := hg
  let iso : CartesianLoop c4c2Theta8 ≃* CartesianLoop (0 : NormCocycle C4C2 (Fin 1 → ZMod 2)) :=
    hg' ▸ isoOfAutStar g.1 c4c2Theta8
  have hpow4_0 : ∀ u : CartesianLoop (0 : NormCocycle C4C2 (Fin 1 → ZMod 2)),
      (u * u) * (u * u) = 1 := fun u ↦ by
    apply CartesianLoop.ext
    · rw [CartesianLoop.mul_fst, CartesianLoop.mul_fst, CartesianLoop.one_fst]
      apply Multiplicative.toAdd.injective
      rcases hx : Multiplicative.toAdd u.fst with ⟨a, b⟩
      simp only [toAdd_mul, hx, toAdd_one]
      ext
      · change (a + a) + (a + a) = 0; fin_cases a <;> decide
      · change (b + b) + (b + b) = 0; fin_cases b <;> decide
    · ext i; fin_cases i
      simp only [CartesianLoop.mul_snd, CartesianLoop.one_snd, NormCocycle.zero_apply,
        Pi.add_apply, Pi.zero_apply, add_zero]
      have hchar : ∀ w : ZMod 2, w + w = 0 := fun w ↦ by fin_cases w <;> decide
      simp [hchar]
  let v : CartesianLoop c4c2Theta8 := CartesianLoop.mk (Multiplicative.ofAdd (1, 0)) 0
  have hv : (v * v) * (v * v) = 1 := iso.injective <| by rw [map_mul, map_mul, map_one, hpow4_0]
  have hval := congrFun (congrArg CartesianLoop.snd hv) 0
  have hv_snd : ((v * v) * (v * v)).snd 0 = 1 := by
    simp only [CartesianLoop.mul_snd, CartesianLoop.mul_fst, v, CartesianLoop.mk_fst,
      CartesianLoop.mk_snd, Pi.add_apply, zero_add]
    have h11 : c4c2Theta8 (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)),
        Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))) 0 = 0 := by decide
    have h22 : c4c2Theta8
        (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)) *
          Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)),
         Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)) *
          Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))) 0 = 1 := by decide
    rw [h11, h22]; decide
  rw [hv_snd, CartesianLoop.one_snd, Pi.zero_apply] at hval
  exact one_ne_zero hval

/-- Repaired Table 1 row `n = 16` (restoring the omitted `+ 1` for `[C_2^4] \in \NPL(16, 16)`):
`|\NPL(16)| = TS(2, 8) + TS(4, 4) + TS(8, 2) + |\boldQexact(C_4 \times C_2, 2)| + 1`. -/
theorem natCard_npl_16 :
    Nat.card (NPL 16) =
      TS 2 2 3 + TS 4 2 2 + TS 8 2 1 + Nat.card (QExact C4C2 2 1) + 1 := by
  classical
  have hunion : NPL 16 = NPLPrimePow 16 2 1 ∪ NPLPrimePow 16 2 2 ∪
      NPLPrimePow 16 2 3 ∪ NPLPrimePow 16 2 4 := by
    apply Set.Subset.antisymm
    · intro c hc
      obtain ⟨d, hd1, hd4, hmem⟩ := exists_isPExact_two_of_mem_npl (k := 4) (by decide) hc
      have hd1234 : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases hd1234 with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hmem))
      · exact Or.inl (Or.inl (Or.inr hmem))
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr hmem
    · rintro c (((hc | hc) | hc) | hc) <;> exact hc.1
  let s1 := (NPLPrimePow 16 2 1).toFinite.toFinset
  let s2 := (NPLPrimePow 16 2 2).toFinite.toFinset
  let s3 := (NPLPrimePow 16 2 3).toFinite.toFinset
  let s4 := (NPLPrimePow 16 2 4).toFinite.toFinset
  have hdisj : ∀ {d₁ d₂ : ℕ}, d₁ ≠ d₂ →
      Disjoint (NPLPrimePow 16 2 d₁).toFinite.toFinset
        (NPLPrimePow 16 2 d₂).toFinite.toFinset := fun hne ↦
    Finset.disjoint_left.mpr fun c hc1 hc2 ↦
      Set.disjoint_left.mp (nplPrimePow_disjoint (m := 16) (p := 2) (by decide) hne)
        ((Set.Finite.mem_toFinset _).mp hc1) ((Set.Finite.mem_toFinset _).mp hc2)
  have hunion_fin : (NPL 16).toFinite.toFinset = s1 ∪ s2 ∪ s3 ∪ s4 := by
    ext c; rw [Set.Finite.mem_toFinset, hunion]
    simp only [s1, s2, s3, s4, Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hsum : Nat.card (NPL 16) =
      Nat.card (NPLPrimePow 16 2 1) + Nat.card (NPLPrimePow 16 2 2) +
        Nat.card (NPLPrimePow 16 2 3) + Nat.card (NPLPrimePow 16 2 4) := by
    rw [natCard_set_eq_toFinset_card, hunion_fin,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩,
          hdisj (by decide)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj (by decide), hdisj (by decide)⟩),
      Finset.card_union_of_disjoint (hdisj (by decide)), ← natCard_set_eq_toFinset_card,
      ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card,
      ← natCard_set_eq_toFinset_card]
  have hc4 : Nat.card (NPLPrimePow 16 2 4) = 1 := natCard_nplPrimePow_self 2 4
  have hc3 : Nat.card (NPLPrimePow 16 2 3) = TS 2 2 3 := by
    simpa only [show 16 / 2 ^ 3 = 2 by decide] using
      natCard_nplPrimePow_eq_TS (m := 16) (p := 2) (d := 3) (by decide)
        fun F hF ↦ isPTameNonexact_two_of_mem_nplFinset (by decide) (by decide) F hF
  have hc2 : Nat.card (NPLPrimePow 16 2 2) = TS 4 2 2 := by
    simpa only [show 16 / 2 ^ 2 = 4 by decide] using
      natCard_nplPrimePow_eq_TS (m := 16) (p := 2) (d := 2) (by decide)
        fun F hF ↦ isPTameNonexact_two_of_mem_nplFinset (by decide) (by decide) F hF
  have hc1 : Nat.card (NPLPrimePow 16 2 1) = TS 8 2 1 + Nat.card (QExact C4C2 2 1) := by
    let c42 : LoopIsoClass 8 := LoopIsoClass.of C4C2 card_c4c2
    obtain ⟨e42⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff c42 card_c4c2).mpr rfl
    have hnot_tame : c42 ∉ nplPTameFinset 8 2 := by
      rw [mem_nplPTameFinset_iff]
      rintro ⟨_, ht⟩; exact not_isPTameNonexact_c4c2 (isPTameNonexact_of_mulEquiv e42 ht)
    have hfin8 : nplFinset 8 = insert c42 (nplPTameFinset 8 2) := by
      ext F; rw [Finset.mem_insert, mem_nplPTameFinset_iff]; constructor
      · intro hF
        by_cases hFc : F = c42
        · exact Or.inl hFc
        · refine Or.inr ⟨hF, remark_L934_isPTameNonexact_two ?_
            (by rw [LoopIsoClass.card_rep]; decide)
            fun hiso ↦ hFc ((LoopIsoClass.nonempty_mulEquiv_rep_iff F card_c4c2).mp hiso)⟩
          rw [mem_nplFinset_iff, ← LoopIsoClass.of_rep F, mem_NPL_of_iff] at hF; exact hF
      · rintro (rfl | ⟨hF, _⟩)
        · rw [mem_nplFinset_iff, mem_NPL_of_iff]
          exact Loop.isCentrallyNilpotent_group_iff.mpr inferInstance
        · exact hF
    rw [nilpotent_decomposition Nat.prime_two (by decide), show 16 / 2 ^ 1 = 8 by decide,
      hfin8, Finset.sum_insert hnot_tame, ← ts_def, Nat.card_congr (QExact.equivOfMulEquiv e42 2 1),
      add_comm]
  rw [hsum, hc1, hc2, hc3, hc4]; omega

end OrderSixteen

/-! ### 4. Order `n = 18` -/

section OrderEighteen

/-- Table 1 row `n = 18` (holds exactly as stated in `tab:less-than-24`):
`|\NPL(18)| = TS(6, 3; 2) + TS(9, 2)`. -/
theorem natCard_npl_18 :
    Nat.card (NPL 18) = TSStretched 6 3 1 2 + TS 9 2 1 := by
  classical
  have htame6 : ∀ F ∈ nplFinset 6, IsPTameNonexact F.rep 3 := by
    intro F _
    obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow F.rep (p := 3)
    have hdvd : 3 ^ d ∣ 6 := by
      rw [← hd, ← Loop.natCard_centerTorsionSet_eq]
      simpa only [LoopIsoClass.card_rep] using
        (Loop.isNormalSubloop_centerTorsionSet F.rep 3).natCard_dvd
    have hd01 : d = 0 ∨ d = 1 := by
      by_contra h
      have h9 : 9 ∣ 6 := (Nat.pow_dvd_pow 3 (by omega : 2 ≤ d)).trans hdvd
      revert h9; decide
    rcases hd01 with rfl | rfl
    · exact isPTameNonexact_of_centerTorsionSet_eq_singleton
        (centerTorsionSet_eq_singleton_of_card_one (by rw [hd, pow_zero]))
    · exact p_tame_nonexact_of_card_centerTorsion_eq 3 (by simpa using hd)
  have hc2 : Nat.card (NPLPrimePow 18 2 1) = TS 9 2 1 := by
    simpa only [show 18 / 2 ^ 1 = 9 by decide] using
      natCard_nplPrimePow_eq_TS (m := 18) (p := 2) (d := 1) (by decide)
        fun F _ ↦ isPTameNonexact_of_mem_nplFinset_coprime (by decide) F
  have huns : Nat.card { c : NPLPrimePow 18 3 1 // Loop.centerTorsionSet c.1.rep 2 = {1} } =
      TSStretched 6 3 1 2 := by
    simpa only [show 18 / 3 ^ 1 = 6 by decide] using
      natCard_nplPrimePow_unstretched_eq_TSStretched (m := 18) (p := 3) (d := 1) (r := 2)
        (by decide) htame6
  let U : Set (LoopIsoClass 18) :=
    { c | c ∈ NPLPrimePow 18 3 1 ∧ Loop.centerTorsionSet c.rep 2 = {1} }
  have hU_card : Nat.card U = TSStretched 6 3 1 2 := by
    rw [← huns]
    exact Nat.card_congr
      { toFun := fun ⟨c, hc, htriv⟩ ↦ ⟨⟨c, hc⟩, htriv⟩
        invFun := fun ⟨⟨c, hc⟩, htriv⟩ ↦ ⟨c, hc, htriv⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdisj : Disjoint U (NPLPrimePow 18 2 1) := Set.disjoint_left.mpr fun c hcU hc2' ↦ by
    rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc2'
    have hcard : Nat.card (Loop.centerTorsionSet c.rep 2) = 2 := by
      rw [Loop.natCard_centerTorsionSet_eq, hc2'.2]; norm_num
    rw [hcU.2, Nat.card_unique] at hcard; omega
  have hunion : NPL 18 = U ∪ NPLPrimePow 18 2 1 := by
    apply Set.Subset.antisymm
    · intro c hc
      by_cases hc2' : c ∈ NPLPrimePow 18 2 1
      · exact Or.inr hc2'
      · left
        have ⟨h1lt, hdvdZ⟩ := one_lt_card_center_and_dvd (by decide) hc
        have hnil : Loop.IsCentrallyNilpotent c.rep := by
          rwa [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
        have hnot2 : ¬ (2 ∣ Nat.card (Loop.center c.rep)) := by
          intro h2
          obtain ⟨d, hd_pos, hdvd2, hd⟩ := exists_primePow_centerTorsion (p := 2)
            (LoopIsoClass.card_rep c) h2
          have hd1 : d = 1 := by
            by_contra hne
            have h4 : 4 ∣ 18 := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ d)).trans hdvd2
            revert h4; decide
          subst hd1
          exact hc2' (by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩)
        have htriv2 : Loop.centerTorsionSet c.rep 2 = {1} := by
          obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow c.rep (p := 2)
          have hd0 : d = 0 := by
            by_contra hne
            have h2dvd : 2 ∣ Nat.card (Loop.center c.rep) := by
              have hle : 2 ∣ 2 ^ d := dvd_pow_self 2 hne
              rw [← hd] at hle; let _ := Loop.centerGroup c.rep
              exact hle.trans (Subgroup.card_subgroup_dvd_card (Loop.centerTorsion c.rep 2))
            exact hnot2 h2dvd
          exact centerTorsionSet_eq_singleton_of_card_one (by rw [hd, hd0, pow_zero])
        have h3dvd : 3 ∣ Nat.card (Loop.center c.rep) := by
          have hle : Nat.card (Loop.center c.rep) ≤ 18 := Nat.le_of_dvd (by decide) hdvdZ
          interval_cases hcardZ : Nat.card (Loop.center c.rep) <;> simp_all
        obtain ⟨d, hd_pos, hdvd3, hd⟩ := exists_primePow_centerTorsion (p := 3)
          (LoopIsoClass.card_rep c) h3dvd
        have hd_le2 : d ≤ 2 := by
          by_contra hgt
          have h27 : 27 ∣ 18 := (Nat.pow_dvd_pow 3 (by omega : 3 ≤ d)).trans hdvd3
          revert h27; decide
        have hd1 : d = 1 := by
          by_contra hne
          have hd2 : d = 2 := by omega
          subst hd2
          have hZ9 : 9 ≤ Nat.card (Loop.center c.rep) := by
            calc 9 = 3 ^ 2 := by norm_num
              _ = Nat.card (Loop.centerTorsion c.rep 3) := hd.symm
              _ ≤ Nat.card (Loop.center c.rep) :=
                  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          have hq_le : Nat.card (Loop.Quotient (Loop.center c.rep)
              Loop.isNormalSubloop_center) ≤ 2 := by
            have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := c.rep)
            rw [LoopIsoClass.card_rep] at hprod
            have hmul : Nat.card (Loop.Quotient (Loop.center c.rep)
                Loop.isNormalSubloop_center) * 9 ≤ 18 :=
              (Nat.mul_le_mul_left _ hZ9).trans_eq hprod.symm
            omega
          have hassoc := Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le
          have hZ_univ : Loop.center c.rep = Set.univ := by
            ext x; simp only [Set.mem_univ, iff_true]
            refine ⟨Loop.mem_nucleus_iff.mpr ⟨fun y w ↦ hassoc.1 x y w,
              fun y w ↦ hassoc.1 y x w, fun y w ↦ hassoc.1 y w x⟩, fun y ↦ hassoc.2 x y⟩
          have hZ18 : Nat.card (Loop.center c.rep) = 18 := by
            rw [hZ_univ, Nat.card_congr (Equiv.Set.univ c.rep), LoopIsoClass.card_rep]
          exact hnot2 (by rw [hZ18]; decide)
        subst hd1
        exact ⟨by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hnil, hd⟩, htriv2⟩
    · rintro c (hcU | hc2')
      · exact hcU.1.1
      · exact hc2'.1
  let s1 := U.toFinite.toFinset; let s2 := (NPLPrimePow 18 2 1).toFinite.toFinset
  have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun c hc1 hc2' ↦
    Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hc1)
      ((Set.Finite.mem_toFinset _).mp hc2')
  have hunion_fin : (NPL 18).toFinite.toFinset = s1 ∪ s2 := by
    ext c; rw [Set.Finite.mem_toFinset, hunion]
    simp only [s1, s2, Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  rw [natCard_set_eq_toFinset_card, hunion_fin, Finset.card_union_of_disjoint hd12,
    ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card, hU_card, hc2]

end OrderEighteen

/-! ### 5. Order `n = 20` -/

section OrderTwenty

/-- Repaired Table 1 row `n = 20` (restoring the omitted `- 2` for `[C_4 × C_5]` and
`[C_2^2 × C_5]`):
`|\NPL(20)| + 2 = TS(10, 2) + TS(4, 5) + |\boldQ(C_5, 4)|`. -/
theorem natCard_npl_20_ts :
    Nat.card (NPL 20) + 2 =
      TS 10 2 1 + TS 4 5 1 + Nat.card (QClassPrimePow (Multiplicative (ZMod 5)) 2 2) := by
  have h20 := natCard_npl_20
  have hc21 : Nat.card (NPLPrimePow 20 2 1) = TS 10 2 1 := by
    simpa only [show 20 / 2 ^ 1 = 10 by decide] using
      natCard_nplPrimePow_eq_TS (m := 20) (p := 2) (d := 1) (by decide)
        fun F hF ↦ isPTameNonexact_two_of_mem_nplFinset (by decide) (by decide) F hF
  have hc51 : Nat.card (NPLPrimePow 20 5 1) = TS 4 5 1 := by
    simpa only [show 20 / 5 ^ 1 = 4 by decide] using
      natCard_nplPrimePow_eq_TS (m := 20) (p := 5) (d := 1) (by decide)
        fun F _ ↦ isPTameNonexact_of_mem_nplFinset_coprime (by decide) F
  have hc22 : Nat.card (NPLPrimePow 20 2 2) =
      Nat.card (QClassPrimePow (Multiplicative (ZMod 5)) 2 2) :=
    natCard_nplPrimePow_of_prime_quot (m := 20) (p := 2) (d := 2) (q := 5) (by decide) (by decide)
  rw [h20, hc21, hc22, hc51]; omega

end OrderTwenty

/-! ### 6. Prime-Square and Semiprime Rows of Table 1 (`n = 9, 10, 14, 15, 21, 22`) -/

section PrimeSquareAndSemiprimeRows

/-- Table 1 row `n = 9`: `|\NPL(9)| = |\boldQ(C_3, 3)|`. -/
theorem natCard_npl_9 :
    Nat.card (NPL 9) = Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 3 1) :=
  natCard_npl_prime_sq 3

/-- Table 1 row `n = 10`: `|\NPL(10)| = |\boldQ(C_5, 2)|`. -/
theorem natCard_npl_10 :
    Nat.card (NPL 10) = Nat.card (QClassPrimePow (Multiplicative (ZMod 5)) 2 1) :=
  natCard_npl_two_mul_odd_prime (q := 5) (by decide)

/-- Table 1 row `n = 14`: `|\NPL(14)| = |\boldQ(C_7, 2)|`. -/
theorem natCard_npl_14 :
    Nat.card (NPL 14) = Nat.card (QClassPrimePow (Multiplicative (ZMod 7)) 2 1) :=
  natCard_npl_two_mul_odd_prime (q := 7) (by decide)

/-- Table 1 row `n = 15`: `|\NPL(15)| + 1 = |\boldQ(C_5, 3)| + |\boldQ(C_3, 5)|`. -/
theorem natCard_npl_15 :
    Nat.card (NPL 15) + 1 =
      Nat.card (QClassPrimePow (Multiplicative (ZMod 5)) 3 1) +
        Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 5 1) :=
  natCard_npl_prime_mul_prime (p := 3) (q := 5) (by decide)

/-- Table 1 row `n = 21`: `|\NPL(21)| + 1 = |\boldQ(C_7, 3)| + |\boldQ(C_3, 7)|`. -/
theorem natCard_npl_21 :
    Nat.card (NPL 21) + 1 =
      Nat.card (QClassPrimePow (Multiplicative (ZMod 7)) 3 1) +
        Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 7 1) :=
  natCard_npl_prime_mul_prime (p := 3) (q := 7) (by decide)

/-- Table 1 row `n = 22`: `|\NPL(22)| = |\boldQ(C_{11}, 2)|`. -/
theorem natCard_npl_22 :
    Nat.card (NPL 22) = Nat.card (QClassPrimePow (Multiplicative (ZMod 11)) 2 1) :=
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩; natCard_npl_two_mul_odd_prime (q := 11) (by decide)

end PrimeSquareAndSemiprimeRows

end Papers.arxiv_2602_17788
