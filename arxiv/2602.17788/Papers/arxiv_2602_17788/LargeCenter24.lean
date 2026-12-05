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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Enumeration of Nilpotent Loops of Order 24 with Large Center

Formalization of Section 8 (Theorem `thm:large-center-24` and Table 2 `tab:order-24`) of
*Enumeration of Nilpotent Loops by Orbit Counting* (`arXiv:2602.17788v1`), proved under standard
Lean axioms. Counterexamples for the literal statement errata are formalized in
`ErrataCounterexamples.lean`.

## Main declarations

- `natCard_qClassPrimePow_c3_two_eq_three`, `natCard_qClassPrimePow_c3_two_pow_eq_four`: exact
  orbit counts `|\boldQ(C_3, 2)| = 3` and `|\boldQ(C_3, 2^d)| = 4` (`2 ≤ d`).
- `natCard_npl_24_8_eq`, `natCard_npl_24_8`, `natCard_npl_24_4_eq`, `natCard_npl_24_3_eq`:
  Table 2 rows 1–3.
- `loopClassC8C3`, `loopClassC4C2C3`, `loopClassC2CubeC3`, `nplPrimePow_24_8_inter_4`,
  `nplPrimePow_24_8_inter_3`, `nplPrimePow_24_4_inter_3`, `natCard_npl_24_union_8_4_3`:
  intersections and inclusion-exclusion count for `\NPL(24, 8) ∪ \NPL(24, 4) ∪ \NPL(24, 3)`.
- `natCard_center_eq_six_iff_mulEquiv_c2c3`, `natCard_npl_24_dvd_six_center`,
  `natCard_npl_24_center_card_six`: exact count of loops in `\NPL(24)` with center `C_2 × C_3`.
- `npl_24_large_p_center_eq_union`, `npl_24_center_ge_three_not_cyclic2_eq_union`,
  `thm_large_center_24_repaired`: exact repaired characterization and cardinality formula.

## Source correspondence

Corresponds to Section 8 (`thm:large-center-24`, `tab:order-24`) of
`main.tex` (`arXiv:2602.17788v1`):
- `thm:large-center-24` and Table 2 omit loops of order `24` with cyclic center `C_4` or `C_8`;
  `thm_large_center_24_repaired` proves the repaired equality excluding cyclic centers `C_4, C_8`.
- `TS(6, 4)` (`natCard_npl_24_4_eq`) filters `\NPL(6)` by `(8)`-tameness (`IsPTameNonexact`),
  not `(8) ∧ (9)` (`IsPTame`), because `C_6` fails `(9)` at `r = 3` (`ErrataCounterexamples`).
-/

public section

namespace Papers.arxiv_2602_17788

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

private theorem bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩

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
  have hx1 : a₁ * a₂⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxp) (orderOf_dvd_of_pow_eq_one hxr)))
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
    have h0 : d = 0 := by omega
    subst h0; rw [pow_zero] at hd; omega
  exact ⟨d, hd_pos, hdvd_p, hd⟩

/-! ### 1. Exact Orbit Counts `|\boldQ(C_3, 2)| = 3` and `|\boldQ(C_3, 2^d)| = 4` (`d ≥ 2`) -/

section C3TwoPowOrbits

private abbrev C3 := Multiplicative (ZMod 3)
private abbrev Vec2 (d : ℕ) := Fin d → ZMod 2
private def c3One : C3 := Multiplicative.ofAdd (1 : ZMod 3)
private def c3Two : C3 := Multiplicative.ofAdd (2 : ZMod 3)

private theorem c3_cases (x : C3) : x = 1 ∨ x = c3One ∨ x = c3Two := by
  have h : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 ∨
      Multiplicative.toAdd x = 2 := by
    generalize Multiplicative.toAdd x = a
    fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  rcases h with h0 | h1 | h2
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h1))
  · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h2))

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private def c3Inv : MulAut C3 where
  toFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by rw [toAdd_mul, neg_add, ofAdd_add]

private theorem c3One_ne_one : c3One ≠ 1 := by decide
private theorem c3Two_ne_one : c3Two ≠ 1 := by decide
private theorem c3One_ne_c3Two : c3One ≠ c3Two := by decide
private theorem c3One_mul_c3One : c3One * c3One = c3Two := by decide
private theorem c3Two_mul_c3Two : c3Two * c3Two = c3One := by decide
private theorem c3One_mul_c3Two : c3One * c3Two = 1 := by decide
private theorem c3Two_mul_c3One : c3Two * c3One = 1 := by decide
private theorem c3Inv_c3One : c3Inv c3One = c3Two := by decide
private theorem c3Inv_c3Two : c3Inv c3Two = c3One := by decide

private theorem mulAut_c3_cases (α : MulAut C3) : α = 1 ∨ α = c3Inv := by
  rcases c3_cases (α c3One) with h0 | h1 | h2
  · exact absurd (α.injective (h0.trans (map_one α).symm)) c3One_ne_one
  · left; ext x; rcases c3_cases x with rfl | rfl | rfl
    · exact map_one α
    · exact h1
    · rw [← c3One_mul_c3One, map_mul, h1, c3One_mul_c3One]; rfl
  · right; ext x; rcases c3_cases x with rfl | rfl | rfl
    · exact (map_one α).trans (map_one c3Inv).symm
    · exact h2.trans c3Inv_c3One.symm
    · rw [← c3One_mul_c3One, map_mul, h2, c3Two_mul_c3Two, map_mul, c3Inv_c3One, c3Two_mul_c3Two]

private theorem vec2_add_self {d : ℕ} (v : Vec2 d) : v + v = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (v i)
private theorem vec2_sub_eq_add {d : ℕ} (u v : Vec2 d) : u - v = u + v :=
  funext fun i ↦ CharTwo.sub_eq_add (u i) (v i)

private def c3InvPair {d : ℕ} (θ : NormCocycle C3 (Vec2 d)) : Vec2 d × Vec2 d :=
  (θ (c3One, c3Two) + θ (c3One, c3One) + θ (c3Two, c3Two),
   θ (c3Two, c3One) + θ (c3One, c3One) + θ (c3Two, c3Two))

private def c3CocycleOfPair {d : ℕ} (p : Vec2 d × Vec2 d) : NormCocycle C3 (Vec2 d) where
  toFun q := if q = (c3One, c3Two) then p.1 else if q = (c3Two, c3One) then p.2 else 0
  map_one_left' x := by
    have h1 : (1, x) ≠ (c3One, c3Two) := fun h ↦ c3One_ne_one (congrArg Prod.fst h).symm
    have h2 : (1, x) ≠ (c3Two, c3One) := fun h ↦ c3Two_ne_one (congrArg Prod.fst h).symm
    simp only [h1, h2, ↓reduceIte]
  map_one_right' x := by
    have h1 : (x, 1) ≠ (c3One, c3Two) := fun h ↦ c3Two_ne_one (congrArg Prod.snd h).symm
    have h2 : (x, 1) ≠ (c3Two, c3One) := fun h ↦ c3One_ne_one (congrArg Prod.snd h).symm
    simp only [h1, h2, ↓reduceIte]

private theorem c3CocycleOfPair_vals {d : ℕ} (p : Vec2 d × Vec2 d) :
    c3CocycleOfPair p (c3One, c3One) = 0 ∧ c3CocycleOfPair p (c3Two, c3Two) = 0 ∧
      c3CocycleOfPair p (c3One, c3Two) = p.1 ∧ c3CocycleOfPair p (c3Two, c3One) = p.2 := by
  have h11a : (c3One, c3One) ≠ (c3One, c3Two) := fun h ↦ c3One_ne_c3Two (congrArg Prod.snd h)
  have h11b : (c3One, c3One) ≠ (c3Two, c3One) := fun h ↦ c3One_ne_c3Two (congrArg Prod.fst h)
  have h22a : (c3Two, c3Two) ≠ (c3One, c3Two) := fun h ↦ c3One_ne_c3Two (congrArg Prod.fst h).symm
  have h22b : (c3Two, c3Two) ≠ (c3Two, c3One) := fun h ↦ c3One_ne_c3Two (congrArg Prod.snd h).symm
  have h21a : (c3Two, c3One) ≠ (c3One, c3Two) := fun h ↦ c3One_ne_c3Two (congrArg Prod.fst h).symm
  refine ⟨?_, ?_, rfl, ?_⟩
  · change (if (c3One, c3One) = (c3One, c3Two) then p.1
      else if (c3One, c3One) = (c3Two, c3One) then p.2 else 0) = 0
    simp only [h11a, h11b, ↓reduceIte]
  · change (if (c3Two, c3Two) = (c3One, c3Two) then p.1
      else if (c3Two, c3Two) = (c3Two, c3One) then p.2 else 0) = 0
    simp only [h22a, h22b, ↓reduceIte]
  · change (if (c3Two, c3One) = (c3One, c3Two) then p.1
      else if (c3Two, c3One) = (c3Two, c3One) then p.2 else 0) = p.2
    simp only [h21a, ↓reduceIte]

private theorem c3InvPair_cocycleOfPair {d : ℕ} (p : Vec2 d × Vec2 d) :
    c3InvPair (c3CocycleOfPair p) = p := by
  obtain ⟨h11, h22, h12, h21⟩ := c3CocycleOfPair_vals p
  ext i <;> simp [c3InvPair, h11, h22, h12, h21]

private theorem c3InvPair_coboundary {d : ℕ} (σ : MapZero C3 (Vec2 d)) :
    c3InvPair (coboundaryMap C3 (Vec2 d) σ) = (0, 0) := by
  have h11 : coboundaryMap C3 (Vec2 d) σ (c3One, c3One) = σ c3Two := by
    rw [coboundaryMap_apply, c3One_mul_c3One, vec2_sub_eq_add, vec2_sub_eq_add, add_assoc,
      vec2_add_self, add_zero]
  have h22 : coboundaryMap C3 (Vec2 d) σ (c3Two, c3Two) = σ c3One := by
    rw [coboundaryMap_apply, c3Two_mul_c3Two, vec2_sub_eq_add, vec2_sub_eq_add, add_assoc,
      vec2_add_self, add_zero]
  have h12 : coboundaryMap C3 (Vec2 d) σ (c3One, c3Two) = σ c3One + σ c3Two := by
    rw [coboundaryMap_apply, c3One_mul_c3Two, σ.map_one, vec2_sub_eq_add, vec2_sub_eq_add, zero_add]
  have h21 : coboundaryMap C3 (Vec2 d) σ (c3Two, c3One) = σ c3Two + σ c3One := by
    rw [coboundaryMap_apply, c3Two_mul_c3One, σ.map_one, vec2_sub_eq_add, vec2_sub_eq_add, zero_add]
  refine Prod.ext ?_ ?_ <;>
    · change coboundaryMap C3 (Vec2 d) σ _ + coboundaryMap C3 (Vec2 d) σ _ +
        coboundaryMap C3 (Vec2 d) σ _ = 0
      rw [h11, h22]; first | rw [h12] | rw [h21]
      calc _ = (σ c3One + σ c3One) + (σ c3Two + σ c3Two) := by abel
        _ = 0 := by rw [vec2_add_self, vec2_add_self, add_zero]

private theorem c3InvPair_actCocycle {d : ℕ} (g : AutStar C3 (Vec2 d))
    (θ : NormCocycle C3 (Vec2 d)) :
    (g.alpha = 1 ∧ c3InvPair (AutStar.actCocycle g θ) =
      (g.beta (c3InvPair θ).1, g.beta (c3InvPair θ).2)) ∨
    (g.alpha = c3Inv ∧ c3InvPair (AutStar.actCocycle g θ) =
      (g.beta (c3InvPair θ).2, g.beta (c3InvPair θ).1)) := by
  let σ : MapZero C3 (Vec2 d) :=
    ⟨fun x ↦ g.tau (g.alpha.symm x), by rw [map_one, g.tau.map_one]⟩
  have hdecomp : AutStar.actCocycle g θ =
      AutStar.actLinearCocycle g.alpha g.beta θ + coboundaryMap C3 (Vec2 d) σ :=
    NormCocycle.ext_curry fun x y ↦ by
      simp only [AutStar.actCocycle_apply, NormCocycle.add_apply, AutStar.actLinearCocycle_apply,
        coboundaryMap_apply, σ, MapZero.coe_mk, map_mul]; abel
  have hadd : ∀ θ₁ θ₂ : NormCocycle C3 (Vec2 d), c3InvPair (θ₁ + θ₂) =
      ((c3InvPair θ₁).1 + (c3InvPair θ₂).1, (c3InvPair θ₁).2 + (c3InvPair θ₂).2) :=
    fun _ _ ↦ Prod.ext (by simp only [c3InvPair, NormCocycle.add_apply]; abel)
      (by simp only [c3InvPair, NormCocycle.add_apply]; abel)
  rw [hdecomp, hadd, c3InvPair_coboundary]; simp only [add_zero]
  rcases mulAut_c3_cases g.alpha with hα | hα
  · left; refine ⟨hα, Prod.ext ?_ ?_⟩ <;>
      simp only [c3InvPair, AutStar.actLinearCocycle_apply, hα, map_add] <;> rfl
  · right
    have hsymm : c3Inv.symm = c3Inv := rfl
    refine ⟨hα, Prod.ext ?_ ?_⟩ <;>
      · simp only [c3InvPair, AutStar.actLinearCocycle_apply, hα, hsymm, c3Inv_c3One, c3Inv_c3Two,
          map_add]; abel

private theorem c3_exists_ofTau_eq_cocycleOfPair {d : ℕ} (θ : NormCocycle C3 (Vec2 d)) :
    ∃ τ : MapZero C3 (Vec2 d),
      AutStar.actCocycle (AutStar.ofTau τ) θ = c3CocycleOfPair (c3InvPair θ) := by
  let τ : MapZero C3 (Vec2 d) :=
    ⟨fun x ↦ if x = c3One then θ (c3Two, c3Two) else if x = c3Two then θ (c3One, c3One) else 0,
      by simp only [c3One_ne_one.symm, c3Two_ne_one.symm, ↓reduceIte]⟩
  have hτ1 : τ c3One = θ (c3Two, c3Two) := by simp [τ]
  have hτ2 : τ c3Two = θ (c3One, c3One) := by simp [τ, c3One_ne_c3Two.symm]
  obtain ⟨h11, h22, h12, h21⟩ := c3CocycleOfPair_vals (c3InvPair θ)
  refine ⟨τ, NormCocycle.ext_curry fun x y ↦ ?_⟩
  rcases c3_cases x with rfl | rfl | rfl <;> rcases c3_cases y with rfl | rfl | rfl <;>
    try (simp; done)
  · rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau,
      AddAut.zero_apply, h11]
    change θ (c3One, c3One) + τ (c3One * c3One) - τ c3One - τ c3One = 0
    rw [c3One_mul_c3One, hτ1, hτ2, vec2_sub_eq_add, vec2_sub_eq_add]
    calc _ = (θ (c3One, c3One) + θ (c3One, c3One)) + (θ (c3Two, c3Two) + θ (c3Two, c3Two)) := by
          abel
      _ = 0 := by rw [vec2_add_self, vec2_add_self, add_zero]
  · rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau,
      AddAut.zero_apply, h12]
    change θ (c3One, c3Two) + τ (c3One * c3Two) - τ c3One - τ c3Two =
      θ (c3One, c3Two) + θ (c3One, c3One) + θ (c3Two, c3Two)
    rw [c3One_mul_c3Two, τ.map_one, hτ1, hτ2, vec2_sub_eq_add, vec2_sub_eq_add, add_zero]; abel
  · rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau,
      AddAut.zero_apply, h21]
    change θ (c3Two, c3One) + τ (c3Two * c3One) - τ c3Two - τ c3One =
      θ (c3Two, c3One) + θ (c3One, c3One) + θ (c3Two, c3Two)
    rw [c3Two_mul_c3One, τ.map_one, hτ1, hτ2, vec2_sub_eq_add, vec2_sub_eq_add, add_zero]
  · rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau,
      AddAut.zero_apply, h22]
    change θ (c3Two, c3Two) + τ (c3Two * c3Two) - τ c3Two - τ c3Two = 0
    rw [c3Two_mul_c3Two, hτ1, hτ2, vec2_sub_eq_add, vec2_sub_eq_add]
    calc _ = (θ (c3Two, c3Two) + θ (c3Two, c3Two)) + (θ (c3One, c3One) + θ (c3One, c3One)) := by
          abel
      _ = 0 := by rw [vec2_add_self, vec2_add_self, add_zero]

private def c3PairClass {d : ℕ} (p : Vec2 d × Vec2 d) : Fin 4 :=
  if p.1 = 0 ∧ p.2 = 0 then 0 else if p.1 = 0 ∨ p.2 = 0 then 1 else if p.1 = p.2 then 2 else 3

private theorem c3PairClass_iff {d : ℕ} (p : Vec2 d × Vec2 d) :
    (c3PairClass p = 0 ↔ p.1 = 0 ∧ p.2 = 0) ∧
    (c3PairClass p = 1 ↔ (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2 = 0)) ∧
    (c3PairClass p = 2 ↔ p.1 ≠ 0 ∧ p.1 = p.2) ∧
    (c3PairClass p = 3 ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) := by
  unfold c3PairClass
  by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> by_cases h3 : p.1 = p.2 <;> simp [h1, h2, h3]

private theorem c3PairClass_actCocycle {d : ℕ} (g : AutStar C3 (Vec2 d))
    (θ : NormCocycle C3 (Vec2 d)) :
    c3PairClass (c3InvPair (AutStar.actCocycle g θ)) = c3PairClass (c3InvPair θ) := by
  have hmap : ∀ (β : AddAut (Vec2 d)) (u v : Vec2 d),
      c3PairClass (β u, β v) = c3PairClass (u, v) := fun β u v ↦ by
    unfold c3PairClass; simp only [map_eq_zero_iff β β.injective, β.injective.eq_iff]
  have hswap : ∀ (u v : Vec2 d), c3PairClass (v, u) = c3PairClass (u, v) := fun u v ↦ by
    unfold c3PairClass
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> by_cases huv : u = v <;>
      simp [hu, hv, huv, eq_comm]
  rcases c3InvPair_actCocycle g θ with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, hmap]
  · rw [h, hmap, hswap]

private theorem exists_linearEquiv_of_linearIndependent {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {ι : Type*}
    {f g : ι → V} (hf : LinearIndependent (ZMod 2) f) (hg : LinearIndependent (ZMod 2) g) :
    ∃ e : V ≃ₗ[ZMod 2] V, ∀ i, e (f i) = g i := by
  let S := Submodule.span (ZMod 2) (Set.range f); let T := Submodule.span (ZMod 2) (Set.range g)
  let bS : Module.Basis ι (ZMod 2) S := Module.Basis.span hf
  let bT : Module.Basis ι (ZMod 2) T := Module.Basis.span hg
  let eST : S ≃ₗ[ZMod 2] T := bS.equiv bT (Equiv.refl ι)
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S; obtain ⟨T', hT'⟩ := Submodule.exists_isCompl T
  have hrankS : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) T := eST.finrank_eq
  have hsumS : Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) S' =
      Module.finrank (ZMod 2) V := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl S S' hS').finrank_eq]
  have hsumT : Module.finrank (ZMod 2) T + Module.finrank (ZMod 2) T' =
      Module.finrank (ZMod 2) V := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl T T' hT').finrank_eq]
  let eST' : S' ≃ₗ[ZMod 2] T' := LinearEquiv.ofFinrankEq S' T' (by omega)
  let e : V ≃ₗ[ZMod 2] V := (Submodule.prodEquivOfIsCompl S S' hS').symm.trans
    ((LinearEquiv.prodCongr eST eST').trans (Submodule.prodEquivOfIsCompl T T' hT'))
  refine ⟨e, fun i ↦ ?_⟩
  have hfi : f i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hgi : g i ∈ T := Submodule.subset_span ⟨i, rfl⟩
  have hbS : bS i = ⟨f i, hfi⟩ := Module.Basis.span_apply hf i
  have hbT : bT i = ⟨g i, hgi⟩ := Module.Basis.span_apply hg i
  have heST_i : eST ⟨f i, hfi⟩ = ⟨g i, hgi⟩ := by
    rw [← hbS, ← hbT]; exact Module.Basis.equiv_apply (b := bS) (b' := bT) (e := Equiv.refl ι) i
  have hsymm := Submodule.prodEquivOfIsCompl_symm_apply_left (p := S) (q := S') hS' ⟨f i, hfi⟩
  change Submodule.prodEquivOfIsCompl T T' hT' (LinearEquiv.prodCongr eST eST'
    ((Submodule.prodEquivOfIsCompl S S' hS').symm (⟨f i, hfi⟩ : S))) = g i
  rw [hsymm]; change (eST ⟨f i, hfi⟩ : V) + (eST' 0 : V) = g i
  rw [heST_i, map_zero, ZeroMemClass.coe_zero, add_zero]

private theorem exists_addAut_map_single {d : ℕ} {u v : Vec2 d} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ β : AddAut (Vec2 d), β u = v := by
  have hli : ∀ w : Vec2 d, w ≠ 0 → LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ w) := by
    intro w hw; rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
    · exact h0
    · rw [h1, one_smul] at hc; exact absurd hc hw
  obtain ⟨e, he⟩ := exists_linearEquiv_of_linearIndependent (hli u hu) (hli v hv)
  exact ⟨e.toAddEquiv, he 0⟩

private theorem exists_addAut_map_pair {d : ℕ} {u₁ u₂ v₁ v₂ : Vec2 d}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu : u₁ ≠ u₂)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv : v₁ ≠ v₂) :
    ∃ β : AddAut (Vec2 d), β u₁ = v₁ ∧ β u₂ = v₂ := by
  have hli : ∀ w₁ w₂ : Vec2 d, w₁ ≠ 0 → w₂ ≠ 0 → w₁ ≠ w₂ →
      LinearIndependent (ZMod 2) ![w₁, w₂] := by
    intro w₁ w₂ hw₁ hw₂ hw; rw [Fintype.linearIndependent_iff]; intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc
    have h01 : c 0 = 0 ∧ c 1 = 0 := by
      rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
      · exact ⟨h0, h1⟩
      · rw [h0, h1, zero_smul, zero_add, one_smul] at hc; exact absurd hc hw₂
      · rw [h0, h1, zero_smul, add_zero, one_smul] at hc; exact absurd hc hw₁
      · rw [h0, h1, one_smul, one_smul] at hc
        exact absurd (calc w₁ = w₁ + (w₂ + w₂) := by rw [vec2_add_self, add_zero]
          _ = (w₁ + w₂) + w₂ := by abel
          _ = w₂ := by rw [hc, zero_add]) hw
    fin_cases i <;> [exact h01.1; exact h01.2]
  obtain ⟨e, he⟩ := exists_linearEquiv_of_linearIndependent
    (hli u₁ u₂ hu₁ hu₂ hu) (hli v₁ v₂ hv₁ hv₂ hv)
  exact ⟨e.toAddEquiv, he 0, he 1⟩

private theorem c3_actCocycle_linear_cocycleOfPair {d : ℕ}
    (β : AddAut (Vec2 d)) (p : Vec2 d × Vec2 d) :
    AutStar.actCocycle ⟨1, β, 0⟩ (c3CocycleOfPair p) = c3CocycleOfPair (β p.1, β p.2) ∧
    AutStar.actCocycle ⟨c3Inv, β, 0⟩ (c3CocycleOfPair p) = c3CocycleOfPair (β p.2, β p.1) := by
  obtain ⟨h11, h22, h12, h21⟩ := c3CocycleOfPair_vals p
  obtain ⟨k11, k22, k12, k21⟩ := c3CocycleOfPair_vals (β p.1, β p.2)
  obtain ⟨m11, m22, m12, m21⟩ := c3CocycleOfPair_vals (β p.2, β p.1)
  constructor
  · apply NormCocycle.ext_curry; intro x y
    rcases c3_cases x with rfl | rfl | rfl <;> rcases c3_cases y with rfl | rfl | rfl <;>
      try (simp; done)
    · change β (c3CocycleOfPair p (c3One, c3One)) + 0 - 0 - 0 = _; rw [h11, k11]; simp
    · change β (c3CocycleOfPair p (c3One, c3Two)) + 0 - 0 - 0 = _; rw [h12, k12]; simp
    · change β (c3CocycleOfPair p (c3Two, c3One)) + 0 - 0 - 0 = _; rw [h21, k21]; simp
    · change β (c3CocycleOfPair p (c3Two, c3Two)) + 0 - 0 - 0 = _; rw [h22, k22]; simp
  · apply NormCocycle.ext_curry; intro x y
    rcases c3_cases x with rfl | rfl | rfl <;> rcases c3_cases y with rfl | rfl | rfl <;>
      try (simp; done)
    · change β (c3CocycleOfPair p (c3Inv c3One, c3Inv c3One)) + 0 - 0 - 0 = _
      rw [c3Inv_c3One, h22, m11]; simp
    · change β (c3CocycleOfPair p (c3Inv c3One, c3Inv c3Two)) + 0 - 0 - 0 = _
      rw [c3Inv_c3One, c3Inv_c3Two, h21, m12]; simp
    · change β (c3CocycleOfPair p (c3Inv c3Two, c3Inv c3One)) + 0 - 0 - 0 = _
      rw [c3Inv_c3One, c3Inv_c3Two, h12, m21]; simp
    · change β (c3CocycleOfPair p (c3Inv c3Two, c3Inv c3Two)) + 0 - 0 - 0 = _
      rw [c3Inv_c3Two, h11, m22]; simp

private theorem c3_orbit_eq_of_pairClass_eq {d : ℕ} (θ₁ θ₂ : NormCocycle C3 (Vec2 d))
    (hcls : c3PairClass (c3InvPair θ₁) = c3PairClass (c3InvPair θ₂)) :
    (Quotient.mk'' θ₁ :
        MulAction.orbitRel.Quotient (AutStar C3 (Vec2 d))ᵐᵒᵖ (NormCocycle C3 (Vec2 d))) =
      Quotient.mk'' θ₂ := by
  have hmk : ∀ θ : NormCocycle C3 (Vec2 d),
      (Quotient.mk'' θ :
        MulAction.orbitRel.Quotient (AutStar C3 (Vec2 d))ᵐᵒᵖ (NormCocycle C3 (Vec2 d))) =
      Quotient.mk'' (c3CocycleOfPair (c3InvPair θ)) := fun θ ↦ by
    obtain ⟨τ, hτ⟩ := c3_exists_ofTau_eq_cocycleOfPair θ
    symm; apply Quotient.sound; change (MulAction.orbitRel _ _).r _ _
    rw [MulAction.orbitRel_apply]; exact ⟨MulOpposite.op (AutStar.ofTau τ), hτ⟩
  rw [hmk θ₁, hmk θ₂]
  set p₁ := c3InvPair θ₁; set p₂ := c3InvPair θ₂
  have hrel : ∃ g : AutStar C3 (Vec2 d),
      AutStar.actCocycle g (c3CocycleOfPair p₂) = c3CocycleOfPair p₁ := by
    match hc : c3PairClass p₁ with
    | 0 =>
      obtain ⟨h1a, h1b⟩ := (c3PairClass_iff p₁).1.mp hc
      obtain ⟨h2a, h2b⟩ := (c3PairClass_iff p₂).1.mp (hcls.symm.trans hc)
      refine ⟨1, ?_⟩
      rw [AutStar.actCocycle_one]; congr 1; exact Prod.ext (h2a.trans h1a.symm) (h2b.trans h1b.symm)
    | 1 =>
      rcases (c3PairClass_iff p₁).2.1.mp hc with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases (c3PairClass_iff p₂).2.1.mp (hcls.symm.trans hc) with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · obtain ⟨β, hβ⟩ := exists_addAut_map_single h2b h1b
        refine ⟨⟨1, β, 0⟩, ?_⟩
        rw [(c3_actCocycle_linear_cocycleOfPair β p₂).1, h2a, map_zero, hβ]
        congr 1; exact Prod.ext h1a.symm rfl
      · obtain ⟨β, hβ⟩ := exists_addAut_map_single h2a h1b
        refine ⟨⟨c3Inv, β, 0⟩, ?_⟩
        rw [(c3_actCocycle_linear_cocycleOfPair β p₂).2, h2b, map_zero, hβ]
        congr 1; exact Prod.ext h1a.symm rfl
      · obtain ⟨β, hβ⟩ := exists_addAut_map_single h2b h1a
        refine ⟨⟨c3Inv, β, 0⟩, ?_⟩
        rw [(c3_actCocycle_linear_cocycleOfPair β p₂).2, h2a, map_zero, hβ]
        congr 1; exact Prod.ext rfl h1b.symm
      · obtain ⟨β, hβ⟩ := exists_addAut_map_single h2a h1a
        refine ⟨⟨1, β, 0⟩, ?_⟩
        rw [(c3_actCocycle_linear_cocycleOfPair β p₂).1, h2b, map_zero, hβ]
        congr 1; exact Prod.ext rfl h1b.symm
    | 2 =>
      obtain ⟨h1a, h1eq⟩ := (c3PairClass_iff p₁).2.2.1.mp hc
      obtain ⟨h2a, h2eq⟩ := (c3PairClass_iff p₂).2.2.1.mp (hcls.symm.trans hc)
      obtain ⟨β, hβ⟩ := exists_addAut_map_single h2a h1a
      refine ⟨⟨1, β, 0⟩, ?_⟩
      rw [(c3_actCocycle_linear_cocycleOfPair β p₂).1, ← h2eq, hβ]
      congr 1; exact Prod.ext rfl h1eq
    | 3 =>
      obtain ⟨h1a, h1b, h1ne⟩ := (c3PairClass_iff p₁).2.2.2.mp hc
      obtain ⟨h2a, h2b, h2ne⟩ := (c3PairClass_iff p₂).2.2.2.mp (hcls.symm.trans hc)
      obtain ⟨β, hβ1, hβ2⟩ := exists_addAut_map_pair h2a h2b h2ne h1a h1b h1ne
      exact ⟨⟨1, β, 0⟩, by rw [(c3_actCocycle_linear_cocycleOfPair β p₂).1, hβ1, hβ2]⟩
  obtain ⟨g, hg⟩ := hrel
  apply Quotient.sound; change (MulAction.orbitRel _ _).r _ _
  rw [MulAction.orbitRel_apply]; exact ⟨MulOpposite.op g, hg⟩

private def c3OrbitToFin4 (d : ℕ) :
    MulAction.orbitRel.Quotient (AutStar C3 (Vec2 d))ᵐᵒᵖ (NormCocycle C3 (Vec2 d)) → Fin 4 :=
  Quotient.lift (fun θ ↦ c3PairClass (c3InvPair θ)) fun θ₁ θ₂ hrel ↦ by
    change (MulAction.orbitRel _ _).r θ₁ θ₂ at hrel
    rw [MulAction.orbitRel_apply] at hrel; obtain ⟨g, rfl⟩ := hrel
    exact c3PairClass_actCocycle g.unop θ₂

private theorem c3OrbitToFin4_injective (d : ℕ) : Function.Injective (c3OrbitToFin4 d) := by
  intro o₁ o₂ h
  induction o₁ using Quotient.ind with | _ θ₁ =>
  induction o₂ using Quotient.ind with | _ θ₂ =>
  exact c3_orbit_eq_of_pairClass_eq θ₁ θ₂ h

private theorem c3OrbitToFin4_cocycleOfPair {d : ℕ} (p : Vec2 d × Vec2 d) :
    c3OrbitToFin4 d (Quotient.mk'' (c3CocycleOfPair p)) = c3PairClass p := by
  change c3PairClass (c3InvPair (c3CocycleOfPair p)) = c3PairClass p
  rw [c3InvPair_cocycleOfPair]

/-- Exact orbit count `|\boldQ(C_3, 2)| = 3`. -/
theorem natCard_qClassPrimePow_c3_two_eq_three :
    Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 2 1) = 3 := by
  rw [natCard_qClass_eq]
  let e₀ : Vec2 1 := fun _ ↦ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h 0)
  have hlt : ∀ o, (c3OrbitToFin4 1 o).val < 3 := fun o ↦ by
    induction o using Quotient.ind with | _ θ =>
    change (c3PairClass (c3InvPair θ)).val < 3; by_contra hge
    have h3 : c3PairClass (c3InvPair θ) = 3 :=
      Fin.ext (by have := (c3PairClass (c3InvPair θ)).isLt; omega)
    obtain ⟨h1, h2, hne⟩ := (c3PairClass_iff _).2.2.2.mp h3
    have hvec : ∀ v : Vec2 1, v ≠ 0 → v = e₀ := fun v hv ↦ funext fun i ↦ by
      fin_cases i; rcases zmod2_eq_zero_or_one (v 0) with h0 | h1'
      · exact absurd (funext fun j ↦ by fin_cases j; exact h0) hv
      · exact h1'
    exact hne ((hvec _ h1).trans (hvec _ h2).symm)
  let f : MulAction.orbitRel.Quotient (AutStar C3 (Vec2 1))ᵐᵒᵖ (NormCocycle C3 (Vec2 1)) →
      Fin 3 := fun o ↦ ⟨(c3OrbitToFin4 1 o).val, hlt o⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ c3OrbitToFin4_injective 1 (Fin.ext (congrArg (fun x : Fin 3 ↦ x.val) h)),
      fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (0, 0)), Fin.ext <| by
        change (c3OrbitToFin4 1 _).val = 0
        rw [c3OrbitToFin4_cocycleOfPair, (c3PairClass_iff (0, 0)).1.mpr ⟨rfl, rfl⟩]; rfl⟩
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (e₀, 0)), Fin.ext <| by
        change (c3OrbitToFin4 1 _).val = 1
        rw [c3OrbitToFin4_cocycleOfPair, (c3PairClass_iff (e₀, 0)).2.1.mpr (Or.inr ⟨he₀, rfl⟩)]
        rfl⟩
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (e₀, e₀)), Fin.ext <| by
        change (c3OrbitToFin4 1 _).val = 2
        rw [c3OrbitToFin4_cocycleOfPair, (c3PairClass_iff (e₀, e₀)).2.2.1.mpr ⟨he₀, rfl⟩]; rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- Exact orbit count `|\boldQ(C_3, 2^d)| = 4` for every `d ≥ 2`. -/
theorem natCard_qClassPrimePow_c3_two_pow_eq_four {d : ℕ} (hd : 2 ≤ d) :
    Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 2 d) = 4 := by
  rw [natCard_qClass_eq]
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp only [i₀, i₁] at this; omega
  let e₀ : Vec2 d := fun i ↦ if i = i₀ then 1 else 0
  let e₁ : Vec2 d := fun i ↦ if i = i₁ then 1 else 0
  have he₀ : e₀ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [e₀] using congrFun h i₀)
  have he₁ : e₁ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [e₁] using congrFun h i₁)
  have he01 : e₀ ≠ e₁ := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (by simpa [e₀, e₁, hi01] using congrFun h i₀)
  have hsurj : Function.Surjective (c3OrbitToFin4 d) := fun k ↦ by
    fin_cases k
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (0, 0)),
        (c3OrbitToFin4_cocycleOfPair _).trans ((c3PairClass_iff _).1.mpr ⟨rfl, rfl⟩)⟩
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (e₀, 0)),
        (c3OrbitToFin4_cocycleOfPair _).trans ((c3PairClass_iff _).2.1.mpr (Or.inr ⟨he₀, rfl⟩))⟩
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (e₀, e₀)),
        (c3OrbitToFin4_cocycleOfPair _).trans ((c3PairClass_iff _).2.2.1.mpr ⟨he₀, rfl⟩)⟩
    · exact ⟨Quotient.mk'' (c3CocycleOfPair (e₀, e₁)),
        (c3OrbitToFin4_cocycleOfPair _).trans ((c3PairClass_iff _).2.2.2.mpr ⟨he₀, he₁, he01⟩)⟩
  rw [Nat.card_congr (Equiv.ofBijective (c3OrbitToFin4 d) ⟨c3OrbitToFin4_injective d, hsurj⟩),
    Nat.card_fin]

end C3TwoPowOrbits

/-! ### 2. Table 2 Rows 1–3: `|\NPL(24, 8)|`, `|\NPL(24, 4)|`, and `|\NPL(24, 3)|` -/

section TableTwoRows

/-- Row 1 algebraic reduction of Table 2: `|\NPL(24, 8)| = |\boldQ(C_3, 8)|`. -/
theorem natCard_npl_24_8_eq :
    Nat.card (NPLPrimePow 24 2 3) = Nat.card (QClassPrimePow (Multiplicative (ZMod 3)) 2 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [nilpotent_decomposition Nat.prime_two (by decide : 2 ^ 3 ∣ 24),
    show 24 / 2 ^ 3 = 3 by decide, nplFinset_prime_eq_singleton 3, Finset.sum_singleton]
  have hcard3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (loopClassPrime 3) hcard3).mpr rfl
  rw [Nat.card_congr (QExact.equivOfMulEquiv e 2 3)]
  exact natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton 3
    (centerTorsionSet_eq_singleton_of_coprime (by rw [hcard3]; decide))

/-- Row 1 concrete value of Table 2: `|\NPL(24, 8)| = 4`. -/
theorem natCard_npl_24_8 : Nat.card (NPLPrimePow 24 2 3) = 4 := by
  rw [natCard_npl_24_8_eq, natCard_qClassPrimePow_c3_two_pow_eq_four (by decide)]

/-- Row 2 of Table 2: `|\NPL(24, 4)| = TS(6, 4)`. -/
theorem natCard_npl_24_4_eq : Nat.card (NPLPrimePow 24 2 2) = TS 6 2 2 :=
  natCard_nplPrimePow_eq_TS (m := 24) (p := 2) (d := 2) (by decide) fun F hF ↦ by
    change F ∈ nplFinset 6 at hF
    rw [mem_nplFinset_iff, ← LoopIsoClass.of_rep F, mem_NPL_of_iff] at hF
    refine remark_L934_isPTameNonexact_two hF (by rw [LoopIsoClass.card_rep]; decide) fun ⟨e⟩ ↦ ?_
    have hcard := Nat.card_congr e.toEquiv
    rw [LoopIsoClass.card_rep, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod] at hcard; omega

/-- Row 3 of Table 2: `|\NPL(24, 3)| = ∑_{F ∈ \NPL(8)} |\boldQ(F, 3)|`. -/
theorem natCard_npl_24_3_eq :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Nat.card (NPLPrimePow 24 3 1) =
      ∑ F ∈ nplFinset 8, Nat.card (QClassPrimePow F.rep 3 1) := by
  intro _
  rw [nilpotent_decomposition (by decide : Nat.Prime 3) (by decide : 3 ^ 1 ∣ 24),
    show 24 / 3 ^ 1 = 8 by decide]
  exact Finset.sum_congr rfl fun F _ ↦
    natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton 1
      (centerTorsionSet_eq_singleton_of_coprime (by rw [LoopIsoClass.card_rep]; decide))

end TableTwoRows

/-! ### 3. Abelian Groups of Orders `4, 6, 8, 24` and Table 2 Intersections -/

section Order24Intersections

private theorem natCard_centerTorsion_of_centerEquiv {L : Type*} [Loop L]
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (e : let _ := Loop.centerGroup L; Loop.center L ≃* Multiplicative A) (p : ℕ) :
    Nat.card (Loop.centerTorsion L p) = (Finset.univ.filter fun q : A ↦ p • q = 0).card := by
  let _ := Loop.centerGroup L
  have hmem : ∀ x : Loop.center L,
      x ∈ Loop.centerTorsion L p ↔ p • Multiplicative.toAdd (e x) = 0 := fun x ↦ by
    rw [Loop.mem_centerTorsion_iff, ← Loop.coe_pow_centerGroup]
    constructor
    · intro hx
      have hpow : x ^ p = 1 := Subtype.ext hx
      have hmap : (e x) ^ p = 1 := by rw [← map_pow, hpow, map_one]
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hmap
    · intro hx
      have hmap : (e x) ^ p = 1 :=
        Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one, hx])
      exact congrArg Subtype.val (e.injective ((map_pow e x p).trans (hmap.trans (map_one e).symm)))
  have heq : Loop.centerTorsion L p ≃ { q : A // p • q = 0 } :=
    { toFun := fun x ↦ ⟨Multiplicative.toAdd (e x.1), (hmem x.1).mp x.2⟩
      invFun := fun q ↦ ⟨e.symm (Multiplicative.ofAdd q.1), (hmem _).mpr (by simpa using q.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem commGroup_coprime_decomp {G : Type*} [CommGroup G] [Finite G]
    {a b : ℕ} (hcop : a.Coprime b) (hcard : Nat.card G = a * b) :
    ∃ (A B : Subgroup G), Nonempty (G ≃* A × B) ∧ Nat.card A = a ∧ Nat.card B = b := by
  let A : Subgroup G := (powMonoidHom a : G →* G).ker
  let B : Subgroup G := (powMonoidHom b : G →* G).ker
  let φ : A × B →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime hcop a₁.2 a₂.2 b₁.2 b₂.2 h
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hgab : g ^ (a * b) = 1 := hcard ▸ pow_card_eq_one'
    let u : ℤ := Nat.gcdA a b; let v : ℤ := Nat.gcdB a b
    have huv : (a : ℤ) * u + (b : ℤ) * v = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
    have h1 : (g ^ (b * v)) ^ a = 1 := by
      rw [← zpow_natCast, ← zpow_mul,
        show (b : ℤ) * v * (a : ℤ) = ((a * b : ℕ) : ℤ) * v by push_cast; ring,
        zpow_mul, zpow_natCast, hgab, one_zpow]
    have h2 : (g ^ (a * u)) ^ b = 1 := by
      rw [← zpow_natCast, ← zpow_mul,
        show (a : ℤ) * u * (b : ℤ) = ((a * b : ℕ) : ℤ) * u by push_cast; ring,
        zpow_mul, zpow_natCast, hgab, one_zpow]
    refine ⟨(⟨g ^ (b * v), h1⟩, ⟨g ^ (a * u), h2⟩), ?_⟩
    change g ^ (b * v) * g ^ (a * u) = g
    rw [← zpow_add, show (b : ℤ) * v + (a : ℤ) * u = (a : ℤ) * u + (b : ℤ) * v by ring,
      huv, zpow_one]
  let e : A × B ≃* G := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hprod : Nat.card A * Nat.card B = a * b := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hcard]
  have hcop_sub : ∀ (H : Subgroup G) (n m : ℕ), (∀ x : H, (x.1 : G) ^ n = 1) →
      n.Coprime m → (Nat.card H).Coprime m := fun H n m hpow hnm ↦ by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne; have : Fact p.Prime := ⟨hp⟩
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := H) p (hpg.trans (Nat.gcd_dvd_left _ _))
    have hpn : p ∣ n := hw ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (hpow w))
    exact hp.not_dvd_one (hnm.gcd_eq_one ▸ Nat.dvd_gcd hpn (hpg.trans (Nat.gcd_dvd_right _ _)))
  have hcardA : Nat.card A = a := Nat.dvd_antisymm
    ((hcop_sub A a b (fun x ↦ x.2) hcop).dvd_of_dvd_mul_right ⟨Nat.card B, hprod.symm⟩)
    ((hcop_sub B b a (fun x ↦ x.2) hcop.symm).symm.dvd_of_dvd_mul_right
      ⟨b, by rw [mul_comm (Nat.card A), ← hprod, mul_comm]⟩)
  have hcardB : Nat.card B = b :=
    Nat.eq_of_mul_eq_mul_left (by have : 0 < Nat.card A := Nat.card_pos; omega) (hcardA ▸ hprod)
  exact ⟨A, B, ⟨e.symm⟩, hcardA, hcardB⟩

private theorem commGroup_order_4_iso {G : Type*} [CommGroup G]
    (hcard : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* Multiplicative (Fin 2 → ZMod 2)) := by
  by_cases hcyc : IsCyclic G
  · exact Or.inl ⟨mulEquivOfCyclicCardEq
      (by rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩
  · right
    have h22 : Nat.card G = 2 ^ 2 := by rw [hcard]; norm_num
    have hexp := (not_isCyclic_iff_exponent_eq_prime Nat.prime_two h22).mp hcyc
    have hpA : ∀ a : Additive G, 2 • a = 0 := fun a ↦ Additive.toMul.injective <| by
      simpa [toMul_nsmul, ← hexp] using Monoid.pow_exponent_eq_one (Additive.toMul a)
    obtain ⟨ea⟩ := nonempty_addEquiv_fin_zmod hpA ((Nat.card_congr Additive.toMul).trans h22)
    exact ⟨{ toFun := fun x ↦ Multiplicative.ofAdd (ea (Additive.ofMul x))
             invFun := fun v ↦ Additive.toMul (ea.symm (Multiplicative.toAdd v))
             left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
             map_mul' := fun _ _ ↦ by simp [ofMul_mul, map_add, ofAdd_add] }⟩

private theorem commGroup_order_6_iso {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 6) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 3)) := by
  obtain ⟨P2, P3, ⟨e⟩, h2, h3⟩ := commGroup_coprime_decomp (a := 2) (b := 3) (by decide) hcard
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e2 : P2 ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq h2 (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let e3 : P3 ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq h3 (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact ⟨e.trans ((e2.prodCongr e3).trans (mulProdEquiv (ZMod 2) (ZMod 3)))⟩

private theorem dvd_8_ne_8_dvd_4 {n : ℕ} (hdvd : n ∣ 8) (hne : n ≠ 8) : n ∣ 4 := by
  have hle : n ≤ 8 := Nat.le_of_dvd (by decide) hdvd; interval_cases n <;> simp_all

private theorem commGroup_order_8_iso {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 8) :
    Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
      Nonempty (G ≃* Multiplicative (Fin 3 → ZMod 2)) := by
  by_cases hcyc : IsCyclic G
  · exact Or.inl ⟨mulEquivOfCyclicCardEq
      (by rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩
  · by_cases hall : ∀ x : G, x ^ 2 = 1
    · right; right
      have h23 : Nat.card G = 2 ^ 3 := by rw [hcard]; norm_num
      have hpA : ∀ a : Additive G, 2 • a = 0 := fun a ↦ Additive.toMul.injective <| by
        simpa [toMul_nsmul] using hall (Additive.toMul a)
      obtain ⟨ea⟩ := nonempty_addEquiv_fin_zmod hpA ((Nat.card_congr Additive.toMul).trans h23)
      exact ⟨{ toFun := fun x ↦ Multiplicative.ofAdd (ea (Additive.ofMul x))
               invFun := fun v ↦ Additive.toMul (ea.symm (Multiplicative.toAdd v))
               left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
               map_mul' := fun _ _ ↦ by simp [ofMul_mul, map_add, ofAdd_add] }⟩
    · right; left; push Not at hall; obtain ⟨a, ha_sq⟩ := hall
      have hpow4 : ∀ x : G, x ^ 4 = 1 := fun x ↦ orderOf_dvd_iff_pow_eq_one.mp <|
        dvd_8_ne_8_dvd_4 (hcard ▸ orderOf_dvd_natCard x) fun h8 ↦
          hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, h8.trans hcard.symm⟩)
      have ha4 : a ^ 4 = 1 := hpow4 a
      have hord_a : orderOf a = 4 := by
        have hdvd := orderOf_dvd_of_pow_eq_one ha4
        have hpos := orderOf_pos a; have hle := Nat.le_of_dvd (by decide) hdvd
        have hne1 : orderOf a ≠ 1 := fun h ↦ ha_sq (by rw [orderOf_eq_one_iff.mp h, one_pow])
        have hne2 : orderOf a ≠ 2 := fun h ↦ ha_sq (h ▸ pow_orderOf_eq_one a)
        interval_cases ho : orderOf a <;> simp_all
      let H : Subgroup G := Subgroup.zpowers a
      have hcardH : Nat.card H = 4 := by rw [Nat.card_zpowers, hord_a]
      have hnot_sub : ∃ c : G, c ∉ H := by
        by_contra h; push Not at h
        let eHG : H ≃ G :=
          { toFun := Subtype.val, invFun := fun x ↦ ⟨x, h x⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        have := (Nat.card_congr eHG).trans hcard; omega
      obtain ⟨c, hc⟩ := hnot_sub
      have hcardQ : Nat.card (G ⧸ H) = 2 := by
        have hlag := Subgroup.card_mul_index H; rw [hcard, hcardH] at hlag
        have hidx : H.index = 2 := by omega
        rwa [← Subgroup.index_eq_card]
      have hc2_mem : c ^ 2 ∈ H := by
        rw [← QuotientGroup.eq_one_iff]
        change (QuotientGroup.mk' H) (c ^ 2) = 1
        rw [map_pow]; exact hcardQ ▸ pow_card_eq_one'
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hc2_mem
      have hmod : ∃ r : Fin 4, a ^ r.val = c ^ 2 := by
        refine ⟨⟨(k % 4).toNat, by omega⟩, ?_⟩
        have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
        calc a ^ (k % 4).toNat = a ^ ((k % 4).toNat : ℤ) := (zpow_natCast a _).symm
          _ = a ^ (k % 4) * (a ^ (4 : ℕ)) ^ (k / 4) := by
              rw [Int.toNat_of_nonneg hnn, ha4, one_zpow, mul_one]
          _ = a ^ ((k % 4) + 4 * (k / 4)) := by
              rw [← zpow_natCast a 4, ← zpow_mul, ← zpow_add]; rfl
          _ = c ^ 2 := by rw [Int.emod_add_mul_ediv, hk]
      obtain ⟨r, hr⟩ := hmod
      have hb_ex : ∃ b : G, b ∉ H ∧ b ^ 2 = 1 := by
        have hc4 : c ^ 4 = 1 := hpow4 c
        fin_cases r
        · exact ⟨c, hc, by simpa using hr.symm⟩
        · exfalso; apply ha_sq
          calc a ^ 2 = (a ^ 1) ^ 2 := by simp
            _ = (c ^ 2) ^ 2 := by rw [hr]
            _ = 1 := by rw [← pow_mul]; exact hc4
        · refine ⟨c * a⁻¹, fun hm ↦ hc (by simpa using H.mul_mem hm (Subgroup.mem_zpowers a)),
            by rw [mul_pow, inv_pow, ← hr]; exact mul_inv_cancel (a ^ 2)⟩
        · exfalso; apply ha_sq
          have h6 : a ^ 6 = 1 := calc a ^ 6 = (a ^ 3) ^ 2 := by rw [← pow_mul]
            _ = (c ^ 2) ^ 2 := by rw [hr]
            _ = 1 := by rw [← pow_mul]; exact hc4
          calc a ^ 2 = a ^ 6 * (a ^ 4)⁻¹ := by
                rw [show (6 : ℕ) = 2 + 4 by rfl, pow_add, mul_inv_cancel_right]
            _ = 1 := by rw [h6, ha4, inv_one, mul_one]
      obtain ⟨b, hb_not, hb_sq⟩ := hb_ex
      have hpow_zmod : ∀ {g : G} {m : ℕ} [NeZero m], g ^ m = 1 → ∀ x y : ZMod m,
          g ^ (x + y).val = g ^ x.val * g ^ y.val := fun hg x y ↦ by
        rw [ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) _, pow_add, pow_mul, hg, one_pow, one_mul]
      let ψ : Multiplicative (ZMod 4 × ZMod 2) →* G :=
        { toFun := fun x ↦ a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
          map_one' := by simp
          map_mul' := fun x y ↦ by
            rcases hx : Multiplicative.toAdd x with ⟨x1, x2⟩
            rcases hy : Multiplicative.toAdd y with ⟨y1, y2⟩
            rw [toAdd_mul, hx, hy]; dsimp only [Prod.fst_add, Prod.snd_add]
            rw [hpow_zmod ha4, hpow_zmod hb_sq, mul_mul_mul_comm] }
      have hinj : Function.Injective ψ := by
        rw [injective_iff_map_eq_one]; intro x hx
        rcases hxy : Multiplicative.toAdd x with ⟨x1, x2⟩
        have hψ : a ^ x1.val * b ^ x2.val = 1 := by
          change a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val = 1 at hx
          rwa [hxy] at hx
        have hx2 : x2 = 0 := by
          rcases zmod2_eq_zero_or_one x2 with h0 | h1
          · exact h0
          · exfalso; rw [h1, ZMod.val_one, pow_one] at hψ
            apply hb_not; rw [eq_inv_of_mul_eq_one_right hψ]
            exact H.inv_mem (H.pow_mem (Subgroup.mem_zpowers a) x1.val)
        rw [hx2, ZMod.val_zero, pow_zero, mul_one] at hψ
        have hdv : orderOf a ∣ x1.val := orderOf_dvd_of_pow_eq_one hψ
        rw [hord_a] at hdv
        have hx1 : x1 = 0 :=
          ZMod.val_injective 4 (by simpa using Nat.eq_zero_of_dvd_of_lt hdv x1.val_lt)
        exact Multiplicative.toAdd.injective (by rw [hxy, toAdd_one, hx1, hx2]; rfl)
      have hcard_eq : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = Nat.card G := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, hcard]
      exact ⟨(MulEquiv.ofBijective ψ (bijective_of_injective_of_card_eq hinj hcard_eq)).symm⟩

private theorem commGroup_order_24_iso {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 24) :
    Nonempty (G ≃* Multiplicative (ZMod 8 × ZMod 3)) ∨
      Nonempty (G ≃* Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) ∨
      Nonempty (G ≃* Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) := by
  obtain ⟨P2, P3, ⟨e⟩, h8, h3⟩ := commGroup_coprime_decomp (a := 8) (b := 3) (by decide) hcard
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e3 : P3 ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq h3 (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  rcases commGroup_order_8_iso h8 with h | h | h
  · obtain ⟨e2⟩ := h
    exact Or.inl ⟨e.trans ((e2.prodCongr e3).trans (mulProdEquiv (ZMod 8) (ZMod 3)))⟩
  · obtain ⟨e2⟩ := h
    exact Or.inr (Or.inl
      ⟨e.trans ((e2.prodCongr e3).trans (mulProdEquiv (ZMod 4 × ZMod 2) (ZMod 3)))⟩)
  · obtain ⟨e2⟩ := h
    exact Or.inr (Or.inr
      ⟨e.trans ((e2.prodCongr e3).trans (mulProdEquiv (Fin 3 → ZMod 2) (ZMod 3)))⟩)

private theorem card_c8c3 : Nat.card (Multiplicative (ZMod 8 × ZMod 3)) = 24 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
private theorem card_c4c2c3 : Nat.card (Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) = 24 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod,
    Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
private theorem card_c2CubeC3 :
    Nat.card (Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) = 24 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_zmod, Nat.card_fin]; norm_num

/-- Isomorphism class of the abelian group `C_8 × C_3` of order `24`. -/
noncomputable def loopClassC8C3 : LoopIsoClass 24 :=
  LoopIsoClass.of (Multiplicative (ZMod 8 × ZMod 3)) card_c8c3
/-- Isomorphism class of the abelian group `(C_4 × C_2) × C_3` of order `24`. -/
noncomputable def loopClassC4C2C3 : LoopIsoClass 24 :=
  LoopIsoClass.of (Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) card_c4c2c3
/-- Isomorphism class of the abelian group `C_2^3 × C_3` of order `24`. -/
noncomputable def loopClassC2CubeC3 : LoopIsoClass 24 :=
  LoopIsoClass.of (Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) card_c2CubeC3

theorem loopClassC8C3_eq_of (h : Nat.card (Multiplicative (ZMod 8 × ZMod 3)) = 24) :
    loopClassC8C3 = LoopIsoClass.of (Multiplicative (ZMod 8 × ZMod 3)) h := by rfl
theorem loopClassC4C2C3_eq_of (h : Nat.card (Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) = 24) :
    loopClassC4C2C3 = LoopIsoClass.of (Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) h := by rfl
theorem loopClassC2CubeC3_eq_of
    (h : Nat.card (Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) = 24) :
    loopClassC2CubeC3 = LoopIsoClass.of (Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) h := by rfl

private theorem isPExact_c8c3_2_1 : IsPExact (Multiplicative (ZMod 8 × ZMod 3)) 2 1 :=
  isPExact_multiplicative 2 1 (by decide)
private theorem isPExact_c4c2c3_2_2 :
    IsPExact (Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) 2 2 :=
  isPExact_multiplicative 2 2 (by decide)
private theorem isPExact_c4c2c3_3_1 :
    IsPExact (Multiplicative ((ZMod 4 × ZMod 2) × ZMod 3)) 3 1 :=
  isPExact_multiplicative 3 1 (by decide)
private theorem isPExact_c2CubeC3_2_3 :
    IsPExact (Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) 2 3 :=
  isPExact_multiplicative 2 3 (by decide)
private theorem isPExact_c2CubeC3_3_1 :
    IsPExact (Multiplicative ((Fin 3 → ZMod 2) × ZMod 3)) 3 1 :=
  isPExact_multiplicative 3 1 (by decide)

private theorem loopClassC8C3_ne_c4c2c3 : loopClassC8C3 ≠ loopClassC4C2C3 := fun h ↦ by
  rw [loopClassC8C3_eq_of card_c8c3, loopClassC4C2C3_eq_of card_c4c2c3, LoopIsoClass.ofEquiv] at h
  obtain ⟨e⟩ := h; have h2 := isPExact_c8c3_2_1.of_equiv e
  rw [isPExact_def, isPExact_c4c2c3_2_2] at h2; omega
private theorem loopClassC8C3_ne_c2CubeC3 : loopClassC8C3 ≠ loopClassC2CubeC3 := fun h ↦ by
  rw [loopClassC8C3_eq_of card_c8c3, loopClassC2CubeC3_eq_of card_c2CubeC3,
    LoopIsoClass.ofEquiv] at h
  obtain ⟨e⟩ := h; have h2 := isPExact_c8c3_2_1.of_equiv e
  rw [isPExact_def, isPExact_c2CubeC3_2_3] at h2; omega
private theorem loopClassC4C2C3_ne_c2CubeC3 : loopClassC4C2C3 ≠ loopClassC2CubeC3 := fun h ↦ by
  rw [loopClassC4C2C3_eq_of card_c4c2c3, loopClassC2CubeC3_eq_of card_c2CubeC3,
    LoopIsoClass.ofEquiv] at h
  obtain ⟨e⟩ := h; have h2 := isPExact_c4c2c3_2_2.of_equiv e
  rw [isPExact_def, isPExact_c2CubeC3_2_3] at h2; omega

private theorem commGroup_of_order_24_center_ge_twelve {L : Type*} [Loop L] [Finite L]
    (hL24 : Nat.card L = 24) (hZ12 : 12 ≤ Nat.card (Loop.center L)) :
    (∀ x y z : L, (x * y) * z = x * (y * z)) ∧ (∀ x y : L, x * y = y * x) := by
  have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := L)
  rw [hL24] at hprod
  have hq_le : Nat.card (Loop.Quotient (Loop.center L) Loop.isNormalSubloop_center) ≤ 2 := by
    have := (Nat.mul_le_mul_left (Nat.card (Loop.Quotient (Loop.center L)
      Loop.isNormalSubloop_center)) hZ12).trans_eq hprod.symm; omega
  exact Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le

private theorem commGroup_of_pCenters_24 {c : LoopIsoClass 24} {d : ℕ}
    (hc1 : c ∈ NPLPrimePow 24 2 d) (hc2 : c ∈ NPLPrimePow 24 3 1) (hd : 2 ≤ d) :
    c = loopClassC8C3 ∨ c = loopClassC4C2C3 ∨ c = loopClassC2CubeC3 := by
  rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc1 hc2
  let _ := Loop.centerGroup c.rep
  let ψ : Loop.centerTorsion c.rep 2 × Loop.centerTorsion c.rep 3 →* Loop.center c.rep :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ by dsimp; exact mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective ψ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime (by decide : Nat.Coprime 2 3)
      ((Loop.centerTorsion_isElemAbelian c.rep 2).pow_eq_one a₁.2)
      ((Loop.centerTorsion_isElemAbelian c.rep 2).pow_eq_one a₂.2)
      ((Loop.centerTorsion_isElemAbelian c.rep 3).pow_eq_one b₁.2)
      ((Loop.centerTorsion_isElemAbelian c.rep 3).pow_eq_one b₂.2) h
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have h12 : 12 ≤ Nat.card (Loop.center c.rep) := by
    have h4 : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hd)
    have hle : 2 ^ d * 3 ^ 1 ≤ Nat.card (Loop.center c.rep) := by
      rw [← hc1.2, ← hc2.2, ← Nat.card_prod]; exact Nat.card_le_card_of_injective ψ hinj
    omega
  have hassoc := commGroup_of_order_24_center_ge_twelve (LoopIsoClass.card_rep c) h12
  let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
  rcases commGroup_order_24_iso (LoopIsoClass.card_rep c) with h | h | h
  · exact Or.inl ((loopClassC8C3_eq_of card_c8c3).symm ▸
      (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c8c3).mp h)
  · exact Or.inr (Or.inl ((loopClassC4C2C3_eq_of card_c4c2c3).symm ▸
      (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c4c2c3).mp h))
  · exact Or.inr (Or.inr ((loopClassC2CubeC3_eq_of card_c2CubeC3).symm ▸
      (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c2CubeC3).mp h))

/-- `\NPL(24, 8) ∩ \NPL(24, 4) = ∅`. -/
theorem nplPrimePow_24_8_inter_4 : NPLPrimePow 24 2 3 ∩ NPLPrimePow 24 2 2 = ∅ :=
  (nplPrimePow_disjoint (m := 24) (p := 2) (by decide) (by decide)).inter_eq

/-- Row 4 of Table 2: `\NPL(24, 8) ∩ \NPL(24, 3) = {[C_2^3 × C_3]}`. -/
theorem nplPrimePow_24_8_inter_3 :
    NPLPrimePow 24 2 3 ∩ NPLPrimePow 24 3 1 = {loopClassC2CubeC3} := by
  ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hc1, hc2⟩
    rcases commGroup_of_pCenters_24 hc1 hc2 (by decide) with rfl | rfl | rfl
    · rw [loopClassC8C3_eq_of card_c8c3, mem_NPLPrimePow_of_iff] at hc1
      have := hc1.2; rw [isPExact_def, isPExact_c8c3_2_1] at this; omega
    · rw [loopClassC4C2C3_eq_of card_c4c2c3, mem_NPLPrimePow_of_iff] at hc1
      have := hc1.2; rw [isPExact_def, isPExact_c4c2c3_2_2] at this; omega
    · rfl
  · rintro rfl
    refine ⟨?_, ?_⟩ <;> rw [loopClassC2CubeC3_eq_of card_c2CubeC3, mem_NPLPrimePow_of_iff]
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c2CubeC3_2_3⟩
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c2CubeC3_3_1⟩

/-- Row 4 count of Table 2: `|\NPL(24, 8) ∩ \NPL(24, 3)| = 1`. -/
theorem natCard_nplPrimePow_24_8_inter_3 :
    Nat.card ↥(NPLPrimePow 24 2 3 ∩ NPLPrimePow 24 3 1) = 1 := by
  rw [nplPrimePow_24_8_inter_3, natCard_set_eq_toFinset_card, Set.toFinite_toFinset,
    Set.toFinset_singleton, Finset.card_singleton]

/-- Row 5 of Table 2: `\NPL(24, 4) ∩ \NPL(24, 3) = {[(C_4 × C_2) × C_3]}`. -/
theorem nplPrimePow_24_4_inter_3 :
    NPLPrimePow 24 2 2 ∩ NPLPrimePow 24 3 1 = {loopClassC4C2C3} := by
  ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hc1, hc2⟩
    rcases commGroup_of_pCenters_24 hc1 hc2 (by decide) with rfl | rfl | rfl
    · rw [loopClassC8C3_eq_of card_c8c3, mem_NPLPrimePow_of_iff] at hc1
      have := hc1.2; rw [isPExact_def, isPExact_c8c3_2_1] at this; omega
    · rfl
    · rw [loopClassC2CubeC3_eq_of card_c2CubeC3, mem_NPLPrimePow_of_iff] at hc1
      have := hc1.2; rw [isPExact_def, isPExact_c2CubeC3_2_3] at this; omega
  · rintro rfl
    refine ⟨?_, ?_⟩ <;> rw [loopClassC4C2C3_eq_of card_c4c2c3, mem_NPLPrimePow_of_iff]
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c4c2c3_2_2⟩
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c4c2c3_3_1⟩

/-- Row 5 count of Table 2: `|\NPL(24, 4) ∩ \NPL(24, 3)| = 1`. -/
theorem natCard_nplPrimePow_24_4_inter_3 :
    Nat.card ↥(NPLPrimePow 24 2 2 ∩ NPLPrimePow 24 3 1) = 1 := by
  rw [nplPrimePow_24_4_inter_3, natCard_set_eq_toFinset_card, Set.toFinite_toFinset,
    Set.toFinset_singleton, Finset.card_singleton]

/-- Inclusion-exclusion identity for `\NPL(24, 8) ∪ \NPL(24, 4) ∪ \NPL(24, 3)`. -/
theorem natCard_npl_24_union_8_4_3 :
    Nat.card ↥(NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1) + 2 =
      Nat.card (NPLPrimePow 24 2 3) + Nat.card (NPLPrimePow 24 2 2) +
        Nat.card (NPLPrimePow 24 3 1) := by
  classical
  let s1 := (NPLPrimePow 24 2 3).toFinite.toFinset
  let s2 := (NPLPrimePow 24 2 2).toFinite.toFinset
  let s3 := (NPLPrimePow 24 3 1).toFinite.toFinset
  have h12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    have hm : c ∈ NPLPrimePow 24 2 3 ∩ NPLPrimePow 24 2 2 :=
      ⟨(Set.Finite.mem_toFinset _).mp hc1, (Set.Finite.mem_toFinset _).mp hc2⟩
    rw [nplPrimePow_24_8_inter_4] at hm; exact hm
  have h13 : s1 ∩ s3 = {loopClassC2CubeC3} := by
    ext c; rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Finset.mem_singleton]
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using congrArg (c ∈ ·) nplPrimePow_24_8_inter_3
  have h23 : s2 ∩ s3 = {loopClassC4C2C3} := by
    ext c; rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Finset.mem_singleton]
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using congrArg (c ∈ ·) nplPrimePow_24_4_inter_3
  have hunion : (NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1).toFinite.toFinset =
      (s1 ∪ s2) ∪ s3 := by
    ext c; simp only [s1, s2, s3, Set.Finite.mem_toFinset, Set.mem_union, Finset.mem_union]
  have hinter : (s1 ∪ s2) ∩ s3 = {loopClassC2CubeC3, loopClassC4C2C3} := by
    rw [Finset.union_inter_distrib_right, h13, h23]; ext c; simp
  have htotal := Finset.card_union_add_card_inter (s1 ∪ s2) s3
  rw [← hunion, hinter, Finset.card_pair loopClassC4C2C3_ne_c2CubeC3.symm,
    Finset.card_union_of_disjoint h12,
    ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card,
    ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card] at htotal
  exact htotal

end Order24Intersections

/-! ### 4. Table 2 Row 6: Nilpotent Loops of Order `24` with Center of Size `6` -/

section CenterSizeSix

private theorem dvd_24_and_dvd_6_imp {n : ℕ} (h6 : 6 ∣ n) (h24 : n ∣ 24) (h0 : 0 < n)
    (hne : n ≠ 6) : 12 ≤ n := by
  rcases h6 with ⟨k, rfl⟩; have : 6 * k ≤ 24 := Nat.le_of_dvd (by decide) h24; omega

/-- A finite loop has center of order `6` iff its center is isomorphic to `C_2 × C_3`. -/
theorem natCard_center_eq_six_iff_mulEquiv_c2c3 (L : Type*) [Loop L] [Finite L] :
    Nat.card (Loop.center L) = 6 ↔
      Nonempty (let _ := Loop.centerGroup L;
        Loop.center L ≃* Multiplicative (ZMod 2 × ZMod 3)) := by
  let _ := Loop.centerGroup L
  exact ⟨commGroup_order_6_iso, fun ⟨e⟩ ↦ by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod]⟩

/-- Centrally nilpotent loops of order `24` whose center order is divisible by `6` are counted by
`∑_{F ∈ \NPL(8)} |\boldQexact(F, 3; 2-stretched)|`. -/
theorem natCard_npl_24_dvd_six_center :
    Nat.card { c : LoopIsoClass 24 // c ∈ NPL 24 ∧ 6 ∣ Nat.card (Loop.center c.rep) } =
      ∑ F ∈ nplFinset 8, Nat.card (QExactStretched F.rep 3 1 2) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ∀ c : LoopIsoClass 24,
      (c ∈ NPL 24 ∧ 6 ∣ Nat.card (Loop.center c.rep)) ↔
        (c ∈ NPLPrimePow 24 3 1 ∧ Loop.centerTorsionSet c.rep 2 ≠ {1}) := fun c ↦ by
    constructor
    · rintro ⟨hc, h6⟩
      obtain ⟨d3, hd3_pos, hdvd3, h3ex⟩ := exists_primePow_centerTorsion (p := 3)
        (LoopIsoClass.card_rep c) (dvd_trans (by decide : 3 ∣ 6) h6)
      have hd3_1 : d3 = 1 := by
        by_contra hne
        have h9 : 9 ∣ 24 := (Nat.pow_dvd_pow 3 (by omega : 2 ≤ d3)).trans hdvd3
        revert h9; decide
      subst hd3_1
      obtain ⟨d2, hd2_pos, _, h2ex⟩ := exists_primePow_centerTorsion (p := 2)
        (LoopIsoClass.card_rep c) (dvd_trans (by decide : 2 ∣ 6) h6)
      have h2ne : Loop.centerTorsionSet c.rep 2 ≠ {1} := fun htriv ↦ by
        have h1 : Nat.card (Loop.centerTorsion c.rep 2) = 1 := by
          rw [← Loop.natCard_centerTorsionSet_eq, htriv, natCard_set_eq_toFinset_card,
            Set.toFinite_toFinset, Set.toFinset_singleton, Finset.card_singleton]
        rw [isPExact_def, h1] at h2ex
        have hge : 2 ≤ 2 ^ d2 :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd2_pos)
        omega
      rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
      exact ⟨by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, h3ex⟩, h2ne⟩
    · rintro ⟨hc, h2ne⟩
      refine ⟨hc.1, ?_⟩
      rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc
      let _ := Loop.centerGroup c.rep
      have h3dvd : 3 ∣ Nat.card (Loop.center c.rep) := by
        have hdvd := Subgroup.card_subgroup_dvd_card (Loop.centerTorsion c.rep 3)
        rw [isPExact_def, pow_one] at hc; rwa [hc.2] at hdvd
      have h2dvd : 2 ∣ Nat.card (Loop.center c.rep) := by
        obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow c.rep (p := 2)
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          subst h0; rw [pow_zero, ← Loop.natCard_centerTorsionSet_eq] at hd
          have hsub := Finite.card_le_one_iff_subsingleton.mp hd.le
          exact h2ne (Set.eq_singleton_iff_unique_mem.mpr
            ⟨(Loop.isSubloop_centerTorsionSet c.rep 2).one_mem, fun x hx ↦
              congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Loop.centerTorsionSet c.rep 2)
                ⟨1, (Loop.isSubloop_centerTorsionSet c.rep 2).one_mem⟩)⟩)
        exact (dvd_pow_self 2 (by omega)).trans
          (hd ▸ Subgroup.card_subgroup_dvd_card (Loop.centerTorsion c.rep 2))
      exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2dvd h3dvd
  let eChar : { c : LoopIsoClass 24 // c ∈ NPL 24 ∧ 6 ∣ Nat.card (Loop.center c.rep) } ≃
      { c : NPLPrimePow 24 3 1 // Loop.centerTorsionSet c.1.rep 2 ≠ {1} } :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨⟨c, ((hchar c).mp hc).1⟩, ((hchar c).mp hc).2⟩
      invFun := fun ⟨⟨c, hc1⟩, hc2⟩ ↦ ⟨c, (hchar c).mpr ⟨hc1, hc2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eChar]
  have hdiv : 24 / 3 ^ 1 = 8 := by decide
  have htame : ∀ F ∈ nplFinset (24 / 3 ^ 1), IsPTameNonexact F.rep 3 := fun F _ ↦
    isPTameNonexact_of_centerTorsionSet_eq_singleton
      (centerTorsionSet_eq_singleton_of_coprime (by rw [LoopIsoClass.card_rep, hdiv]; decide))
  have hunst := natCard_nplPrimePow_unstretched_eq_TSStretched (m := 24) (p := 3) (d := 1) (r := 2)
    (by decide) htame
  rw [tsStretched_def, hdiv] at hunst
  have hfilt : nplPTameFinset 8 3 = nplFinset 8 := by
    ext F; rw [mem_nplPTameFinset_iff, and_iff_left_iff_imp]; exact htame F
  rw [hfilt] at hunst
  have htot := nilpotent_decomposition (m := 24) (p := 3) (d := 1) (by decide) (by decide)
  rw [hdiv] at htot
  let _ : Fintype (NPLPrimePow 24 3 1) := Fintype.ofFinite _
  let sU : Finset (NPLPrimePow 24 3 1) :=
    { c : NPLPrimePow 24 3 1 | Loop.centerTorsionSet c.1.rep 2 = {1} }.toFinite.toFinset
  have hsUc : sUᶜ =
      { c : NPLPrimePow 24 3 1 | Loop.centerTorsionSet c.1.rep 2 ≠ {1} }.toFinite.toFinset := by
    ext c; simp [sU]
  have hpart := Finset.card_add_card_compl sU
  rw [hsUc, ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card,
    ← Nat.card_eq_fintype_card, htot] at hpart
  change Nat.card { c : NPLPrimePow 24 3 1 // Loop.centerTorsionSet c.1.rep 2 = {1} } +
    Nat.card { c : NPLPrimePow 24 3 1 // Loop.centerTorsionSet c.1.rep 2 ≠ {1} } = _ at hpart
  rw [hunst] at hpart
  have hsum_add :
      (∑ F ∈ nplFinset 8, (Nat.card (QExact F.rep 3 1) - Nat.card (QExactStretched F.rep 3 1 2))) +
        ∑ F ∈ nplFinset 8, Nat.card (QExactStretched F.rep 3 1 2) =
      ∑ F ∈ nplFinset 8, Nat.card (QExact F.rep 3 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun F _ ↦
      Nat.sub_add_cancel (natCard_qExactStretched_le_natCard_qExact F.rep 3 1 2)
  omega

/-- Row 6 of Table 2: the number of centrally nilpotent loops of order `24` with center of size `6`
(equivalently `C_2 × C_3`) satisfies
`|\{[L] \in \NPL(24) \mid |Z(L)| = 6\}| + 3 = \sum_{F \in \NPL(8)} |\boldQexact(F, 3; 2)|`. -/
theorem natCard_npl_24_center_card_six :
    Nat.card { c : LoopIsoClass 24 // c ∈ NPL 24 ∧ Nat.card (Loop.center c.rep) = 6 } + 3 =
      ∑ F ∈ nplFinset 8, Nat.card (QExactStretched F.rep 3 1 2) := by
  classical
  rw [← natCard_npl_24_dvd_six_center]
  let S6 : Set (LoopIsoClass 24) := { c | c ∈ NPL 24 ∧ 6 ∣ Nat.card (Loop.center c.rep) }
  let E6 : Set (LoopIsoClass 24) := { c | c ∈ NPL 24 ∧ Nat.card (Loop.center c.rep) = 6 }
  let Ab24 : Set (LoopIsoClass 24) := {loopClassC8C3, loopClassC4C2C3, loopClassC2CubeC3}
  have hcenter24 : ∀ {G : Type} [CommGroup G] [Finite G] (hG : Nat.card G = 24),
      LoopIsoClass.of G hG ∈ NPL 24 ∧
        Nat.card (Loop.center (LoopIsoClass.of G hG).rep) = 24 := by
    intro G _ _ hG
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of G hG) hG).mpr rfl
    have hZ_G : Nat.card (Loop.center G) = 24 := by
      have huniv : Loop.center G = Set.univ := by
        ext x; simp [Loop.center_group_eq, Subgroup.mem_center_iff, mul_comm]
      rw [huniv, Nat.card_congr (Equiv.Set.univ G), hG]
    let _ := Loop.centerGroup (LoopIsoClass.of G hG).rep; let _ := Loop.centerGroup G
    exact ⟨by rw [mem_NPL_of_iff]; exact Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
      (Nat.card_congr (Loop.centerGroupEquiv e).toEquiv).trans hZ_G⟩
  have hAb_mem : ∀ c ∈ Ab24, c ∈ NPL 24 ∧ Nat.card (Loop.center c.rep) = 24 := by
    rintro c (rfl | rfl | rfl)
    · rw [loopClassC8C3_eq_of card_c8c3]; exact hcenter24 card_c8c3
    · rw [loopClassC4C2C3_eq_of card_c4c2c3]; exact hcenter24 card_c4c2c3
    · rw [loopClassC2CubeC3_eq_of card_c2CubeC3]; exact hcenter24 card_c2CubeC3
  have hunion : S6 = E6 ∪ Ab24 := by
    ext c; constructor
    · rintro ⟨hc, h6⟩
      by_cases hcard6 : Nat.card (Loop.center c.rep) = 6
      · exact Or.inl ⟨hc, hcard6⟩
      · right
        have hdvd24 : Nat.card (Loop.center c.rep) ∣ 24 := by
          simpa only [LoopIsoClass.card_rep] using
            Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)
        let _ := Loop.centerGroup c.rep
        have h12 := dvd_24_and_dvd_6_imp h6 hdvd24 Nat.card_pos hcard6
        have hassoc := commGroup_of_order_24_center_ge_twelve (LoopIsoClass.card_rep c) h12
        let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
        rcases commGroup_order_24_iso (LoopIsoClass.card_rep c) with h | h | h
        · exact Or.inl ((loopClassC8C3_eq_of card_c8c3).symm ▸
            (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c8c3).mp h)
        · exact Or.inr (Or.inl ((loopClassC4C2C3_eq_of card_c4c2c3).symm ▸
            (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c4c2c3).mp h))
        · exact Or.inr (Or.inr ((loopClassC2CubeC3_eq_of card_c2CubeC3).symm ▸
            (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c2CubeC3).mp h))
    · rintro (⟨hc, h6⟩ | hAb)
      · exact ⟨hc, by rw [h6]⟩
      · obtain ⟨hc, h24⟩ := hAb_mem c hAb; exact ⟨hc, by rw [h24]; decide⟩
  have hcardAb : Ab24.toFinite.toFinset.card = 3 := by
    have hset : Ab24.toFinite.toFinset = {loopClassC8C3, loopClassC4C2C3, loopClassC2CubeC3} := by
      ext c; simp [Ab24]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_pair loopClassC4C2C3_ne_c2CubeC3]
    simp [loopClassC8C3_ne_c4c2c3, loopClassC8C3_ne_c2CubeC3]
  have hunion_fin : S6.toFinite.toFinset = E6.toFinite.toFinset ∪ Ab24.toFinite.toFinset := by
    ext c; rw [Set.Finite.mem_toFinset, hunion]
    simp only [Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hdisj_fin : Disjoint E6.toFinite.toFinset Ab24.toFinite.toFinset :=
    Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      have := ((Set.Finite.mem_toFinset _).mp h1).2
      have := (hAb_mem c ((Set.Finite.mem_toFinset _).mp h2)).2; omega
  change Nat.card E6 + 3 = Nat.card S6
  rw [natCard_set_eq_toFinset_card E6, natCard_set_eq_toFinset_card S6, hunion_fin,
    Finset.card_union_of_disjoint hdisj_fin, hcardAb]

end CenterSizeSix

/-! ### 5. Repaired Characterization and Cardinality Formula for Theorem 8.1 -/

section LargeCenter24Repaired

private theorem pow2_dvd_24_ge_4 {d : ℕ} (h4 : 4 ≤ 2 ^ d) (hdvd : 2 ^ d ∣ 24) :
    d = 2 ∨ d = 3 := by
  have hle : 2 ^ d ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hd_le : d ≤ 4 := by
    by_contra h5; have : 2 ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega); omega
  interval_cases d <;> simp_all

private theorem pow3_dvd_24_ge_3 {d : ℕ} (h3 : 3 ≤ 3 ^ d) (hdvd : 3 ^ d ∣ 24) : d = 1 := by
  have hle : 3 ^ d ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hd_le : d ≤ 2 := by
    by_contra h3'; have : 3 ^ 3 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) (by omega); omega
  interval_cases d <;> simp_all

private theorem dvd_24_ge_3_cases {n : ℕ} (h3 : 3 ≤ n) (h24 : n ∣ 24) :
    3 ∣ n ∨ n = 4 ∨ n = 8 := by
  have hle : n ≤ 24 := Nat.le_of_dvd (by decide) h24; interval_cases n <;> simp_all

/-- Exact elementary-abelian `p`-center characterization of
`\NPL(24, 8) ∪ \NPL(24, 4) ∪ \NPL(24, 3)`. -/
theorem npl_24_large_p_center_eq_union :
    { c : LoopIsoClass 24 | c ∈ NPL 24 ∧
        (4 ≤ Nat.card (Loop.centerTorsion c.rep 2) ∨
          3 ≤ Nat.card (Loop.centerTorsion c.rep 3)) } =
      NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 := by
  ext c; constructor
  · rintro ⟨hc, h2 | h3⟩
    · rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
      obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow c.rep (p := 2)
      have hdvd : 2 ^ d ∣ 24 := by
        rw [← hd, ← Loop.natCard_centerTorsionSet_eq]
        simpa only [LoopIsoClass.card_rep] using
          (Loop.isNormalSubloop_centerTorsionSet c.rep 2).natCard_dvd
      rcases pow2_dvd_24_ge_4 (hd ▸ h2) hdvd with rfl | rfl
      · exact Or.inl (Or.inr (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩))
      · exact Or.inl (Or.inl (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩))
    · rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow c.rep (p := 3)
      have hdvd : 3 ^ d ∣ 24 := by
        rw [← hd, ← Loop.natCard_centerTorsionSet_eq]
        simpa only [LoopIsoClass.card_rep] using
          (Loop.isNormalSubloop_centerTorsionSet c.rep 3).natCard_dvd
      have hd1 : d = 1 := pow3_dvd_24_ge_3 (hd ▸ h3) hdvd
      subst hd1
      exact Or.inr (by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩)
  · rintro ((hc | hc) | hc)
    · refine ⟨hc.1, Or.inl ?_⟩
      rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc; rw [isPExact_def] at hc; omega
    · refine ⟨hc.1, Or.inl ?_⟩
      rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc; rw [isPExact_def] at hc; omega
    · refine ⟨hc.1, Or.inr ?_⟩
      rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc; rw [isPExact_def] at hc; omega

/-- Exact repaired center characterization of `\NPL(24, 8) ∪ \NPL(24, 4) ∪ \NPL(24, 3)`:
centrally nilpotent loops of order `24` with center of size at least `3` whose center is not a
cyclic `2`-group (`C_4` or `C_8`). -/
theorem npl_24_center_ge_three_not_cyclic2_eq_union :
    { c : LoopIsoClass 24 | c ∈ NPL 24 ∧ 3 ≤ Nat.card (Loop.center c.rep) ∧
        ¬ Nonempty (let _ := Loop.centerGroup c.rep;
          Loop.center c.rep ≃* Multiplicative (ZMod 4)) ∧
        ¬ Nonempty (let _ := Loop.centerGroup c.rep;
          Loop.center c.rep ≃* Multiplicative (ZMod 8)) } =
      NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 := by
  rw [← npl_24_large_p_center_eq_union]
  ext c; constructor
  · rintro ⟨hc, hge3, hnc4, hnc8⟩
    refine ⟨hc, ?_⟩
    let _ := Loop.centerGroup c.rep
    have hdvd24 : Nat.card (Loop.center c.rep) ∣ 24 := by
      simpa only [LoopIsoClass.card_rep] using
        Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)
    rcases dvd_24_ge_3_cases hge3 hdvd24 with h3dvd | h4 | h8
    · right; have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨d, hd_pos, _, h3ex⟩ :=
        exists_primePow_centerTorsion (p := 3) (LoopIsoClass.card_rep c) h3dvd
      rw [isPExact_def] at h3ex
      have h3le : 3 ≤ 3 ^ d :=
        le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hd_pos)
      omega
    · left
      rcases commGroup_order_4_iso h4 with h | h
      · exact absurd h hnc4
      · obtain ⟨e⟩ := h; rw [natCard_centerTorsion_of_centerEquiv e 2]; decide
    · left
      rcases commGroup_order_8_iso h8 with h | h | h
      · exact absurd h hnc8
      · obtain ⟨e⟩ := h; rw [natCard_centerTorsion_of_centerEquiv e 2]; decide
      · obtain ⟨e⟩ := h; rw [natCard_centerTorsion_of_centerEquiv e 2]; decide
  · rintro ⟨hc, h2 | h3⟩
    · let _ := Loop.centerGroup c.rep
      have hdvdZ := Subgroup.card_subgroup_dvd_card (Loop.centerTorsion c.rep 2)
      have hge4 : 4 ≤ Nat.card (Loop.center c.rep) := le_trans h2 (Nat.le_of_dvd Nat.card_pos hdvdZ)
      refine ⟨hc, by omega, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
      · rw [natCard_centerTorsion_of_centerEquiv e 2] at h2; revert h2; decide
      · rw [natCard_centerTorsion_of_centerEquiv e 2] at h2; revert h2; decide
    · let _ := Loop.centerGroup c.rep
      have hdvdZ := Subgroup.card_subgroup_dvd_card (Loop.centerTorsion c.rep 3)
      have hge3 : 3 ≤ Nat.card (Loop.center c.rep) := le_trans h3 (Nat.le_of_dvd Nat.card_pos hdvdZ)
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow c.rep (p := 3)
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have h0 : d = 0 := by omega
        subst h0; rw [pow_zero] at hd; omega
      have h3dvd : 3 ∣ Nat.card (Loop.center c.rep) :=
        (dvd_pow_self 3 (by omega)).trans (hd ▸ hdvdZ)
      refine ⟨hc, hge3, fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
      · have hcard := Nat.card_congr e.toEquiv
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard
        rw [hcard] at h3dvd; revert h3dvd; decide
      · have hcard := Nat.card_congr e.toEquiv
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard
        rw [hcard] at h3dvd; revert h3dvd; decide

/-- Repaired Theorem `thm:large-center-24`: the number of centrally nilpotent loops of order `24`
with center of size at least `3` and center not isomorphic to `C_4` or `C_8` satisfies
`N + 2 = 4 + TS(6, 4) + \sum_{F \in \NPL(8)} |\boldQ(F, 3)|`. -/
theorem thm_large_center_24_repaired :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Nat.card { c : LoopIsoClass 24 // c ∈ NPL 24 ∧ 3 ≤ Nat.card (Loop.center c.rep) ∧
        ¬ Nonempty (let _ := Loop.centerGroup c.rep;
          Loop.center c.rep ≃* Multiplicative (ZMod 4)) ∧
        ¬ Nonempty (let _ := Loop.centerGroup c.rep;
          Loop.center c.rep ≃* Multiplicative (ZMod 8)) } + 2 =
      4 + TS 6 2 2 + ∑ F ∈ nplFinset 8, Nat.card (QClassPrimePow F.rep 3 1) := by
  intro _
  have hset :
      Nat.card { c : LoopIsoClass 24 // c ∈ NPL 24 ∧ 3 ≤ Nat.card (Loop.center c.rep) ∧
          ¬ Nonempty (let _ := Loop.centerGroup c.rep;
            Loop.center c.rep ≃* Multiplicative (ZMod 4)) ∧
          ¬ Nonempty (let _ := Loop.centerGroup c.rep;
            Loop.center c.rep ≃* Multiplicative (ZMod 8)) } =
        Nat.card ↥(NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1) := by
    rw [← npl_24_center_ge_three_not_cyclic2_eq_union]; rfl
  rw [hset, natCard_npl_24_union_8_4_3, natCard_npl_24_8, natCard_npl_24_4_eq, natCard_npl_24_3_eq]

end LargeCenter24Repaired

end Papers.arxiv_2602_17788
