module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_14915.AmplifierModel
import Papers.arxiv_2602_14915.Combinatorics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric MGF bounds and small-set union bound for bipartite amplifiers

This module proves the hypergeometric MGF tilt bound `perm_sum_pow_le_tilt` and the small-set
union bound `card_bad_small_lt` (`|L| ≤ (10 q) / 200000`) for the 3-permutation amplifier model.
-/

public section

namespace Papers.arxiv_2602_14915

/-! ### Part 3: Hypergeometric MGF bounds -/

section HypergeomMGF

/-- For any `L, R ⊆ Fin a` and `x ≥ 0`,
`∑ π, (1 + x)^|π(L) ∩ R| ≤ a! * (1 + (|R|/a) * x)^|L|`. -/
private theorem perm_sum_one_add_pow_le {a : ℕ} (ha : 0 < a) (L R : Finset (Fin a))
    {x : ℝ} (hx : 0 ≤ x) :
    (∑ π : Equiv.Perm (Fin a), (1 + x) ^ (L.filter fun u => π u ∈ R).card : ℝ) ≤
      (Nat.factorial a : ℝ) * (1 + (R.card : ℝ) / a * x) ^ L.card := by
  classical
  -- Expand `(1 + x)^|A| = ∑ E ⊆ L, if E ⊆ A then x^|E| else 0`.
  have hexp : ∀ π : Equiv.Perm (Fin a),
      (1 + x) ^ (L.filter fun u => π u ∈ R).card =
      ∑ E ∈ L.powerset, if ∀ u ∈ E, π u ∈ R then x ^ E.card else 0 := by
    intro π
    let A := L.filter fun u => π u ∈ R
    have h1 : (1 + x) ^ A.card = ∑ E ∈ A.powerset, x ^ E.card := by
      rw [add_comm (1 : ℝ), add_pow]
      symm
      rw [Finset.sum_powerset]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst : ∑ t ∈ A.powersetCard k, x ^ t.card = ∑ _t ∈ A.powersetCard k, x ^ k :=
        Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_powersetCard.1 ht).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, one_pow, mul_one,
        mul_comm]
    rw [h1]
    have hsub : A.powerset = L.powerset.filter fun E => ∀ u ∈ E, π u ∈ R := by
      ext E
      simp only [Finset.mem_powerset, Finset.mem_filter, A]
      constructor
      · intro hE
        exact ⟨fun u hu => (Finset.mem_filter.1 (hE hu)).1,
               fun u hu => (Finset.mem_filter.1 (hE hu)).2⟩
      · rintro ⟨hEL, hER⟩ u hu
        exact Finset.mem_filter.2 ⟨hEL hu, hER u hu⟩
    rw [hsub, Finset.sum_filter]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hterm : ∀ E ∈ L.powerset,
      (∑ π : Equiv.Perm (Fin a), if ∀ u ∈ E, π u ∈ R then x ^ E.card else 0) ≤
      (Nat.factorial a : ℝ) * ((R.card : ℝ) / a * x) ^ E.card := by
    intro E hE
    have hcard_eq : (∑ π : Equiv.Perm (Fin a), if ∀ u ∈ E, π u ∈ R then x ^ E.card else 0) =
        ((Finset.univ.filter fun π : Equiv.Perm (Fin a) => ∀ u ∈ E, π u ∈ R).card : ℝ) *
          x ^ E.card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcard_eq]
    have hfilt_eq :
        (Finset.univ.filter fun π : Equiv.Perm (Fin a) => ∀ u ∈ E, π u ∈ R) =
        (Finset.univ.filter fun π : Equiv.Perm (Fin a) => E.image π ⊆ R) := by
      ext π; simp [Finset.image_subset_iff]
    have hcount := card_perm_image_subset E R
    have hEa : E.card ≤ a := by simpa using Finset.card_le_univ E
    have hchoose_pos : (0 : ℝ) < (Nat.choose a E.card : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos hEa)
    have hfall : ((Finset.univ.filter fun π : Equiv.Perm (Fin a) => ∀ u ∈ E, π u ∈ R).card : ℝ) ≤
        (Nat.factorial a : ℝ) * ((R.card : ℝ) / a) ^ E.card := by
      rw [hfilt_eq]
      have hcountR : ((Finset.univ.filter fun π : Equiv.Perm (Fin a) => E.image π ⊆ R).card : ℝ) *
          (Nat.choose a E.card : ℝ) = (Nat.choose R.card E.card : ℝ) * (Nat.factorial a : ℝ) := by
        exact_mod_cast hcount
      suffices hch : (Nat.choose R.card E.card : ℝ) ≤
          (Nat.choose a E.card : ℝ) * ((R.card : ℝ) / a) ^ E.card by
        have hmul : ((Finset.univ.filter fun π : Equiv.Perm (Fin a) => E.image π ⊆ R).card : ℝ) *
            (Nat.choose a E.card : ℝ) ≤
            (Nat.factorial a : ℝ) * ((R.card : ℝ) / a) ^ E.card * (Nat.choose a E.card : ℝ) := by
          rw [hcountR]
          calc (Nat.choose R.card E.card : ℝ) * (Nat.factorial a : ℝ)
              ≤ (Nat.choose a E.card : ℝ) * ((R.card : ℝ) / a) ^ E.card *
                  (Nat.factorial a : ℝ) := mul_le_mul_of_nonneg_right hch (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right hmul hchoose_pos
      by_cases hER : E.card ≤ R.card
      · have haR : R.card ≤ a := by simpa using Finset.card_le_univ R
        have hdesc : ∀ k : ℕ, k ≤ R.card →
            (Nat.descFactorial R.card k : ℝ) * (a : ℝ) ^ k ≤
              (Nat.descFactorial a k : ℝ) * (R.card : ℝ) ^ k := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
            have hstep := ih (Nat.le_of_succ_le hk)
            have hfrac : ((R.card - k : ℕ) : ℝ) * (a : ℝ) ≤ ((a - k : ℕ) : ℝ) * (R.card : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
              have haR' : (R.card : ℝ) ≤ a := Nat.cast_le.2 haR
              have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              nlinarith
            push_cast
            calc ((R.card - k : ℕ) : ℝ) * (Nat.descFactorial R.card k : ℝ) * ((a : ℝ) ^ k * a)
                = ((R.card - k : ℕ) : ℝ) * a *
                    ((Nat.descFactorial R.card k : ℝ) * (a : ℝ) ^ k) := by ring
              _ ≤ ((a - k : ℕ) : ℝ) * R.card *
                    ((Nat.descFactorial a k : ℝ) * (R.card : ℝ) ^ k) :=
                  mul_le_mul hfrac hstep (by positivity) (by positivity)
              _ = ((a - k : ℕ) : ℝ) * (Nat.descFactorial a k : ℝ) *
                    ((R.card : ℝ) ^ k * R.card) := by ring
        have hd := hdesc E.card hER
        have hfacE_pos : (0 : ℝ) < (Nat.factorial E.card : ℝ) :=
          Nat.cast_pos.2 (Nat.factorial_pos _)
        have hcdR : (Nat.descFactorial R.card E.card : ℝ) =
            (Nat.factorial E.card : ℝ) * (Nat.choose R.card E.card : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose R.card E.card
        have hcdA : (Nat.descFactorial a E.card : ℝ) =
            (Nat.factorial E.card : ℝ) * (Nat.choose a E.card : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose a E.card
        rw [hcdR, hcdA] at hd
        have haR0 : (0 : ℝ) < (a : ℝ) ^ E.card := by positivity
        rw [div_pow, mul_div_assoc', le_div_iff₀ haR0]
        have hmul : (Nat.choose R.card E.card : ℝ) * (a : ℝ) ^ E.card *
              (Nat.factorial E.card : ℝ) ≤
            (Nat.choose a E.card : ℝ) * (R.card : ℝ) ^ E.card * (Nat.factorial E.card : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right hmul hfacE_pos
      · have h0 : Nat.choose R.card E.card = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [h0, Nat.cast_zero]
        positivity
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfall (by positivity)
  calc (∑ E ∈ L.powerset, ∑ π : Equiv.Perm (Fin a), if ∀ u ∈ E, π u ∈ R then x ^ E.card else 0)
      ≤ ∑ E ∈ L.powerset, (Nat.factorial a : ℝ) * ((R.card : ℝ) / a * x) ^ E.card :=
        Finset.sum_le_sum hterm
    _ = (Nat.factorial a : ℝ) * ∑ E ∈ L.powerset, ((R.card : ℝ) / a * x) ^ E.card :=
        (Finset.mul_sum _ _ _).symm
    _ = (Nat.factorial a : ℝ) * (1 + (R.card : ℝ) / a * x) ^ L.card := by
        congr 1
        rw [Finset.sum_powerset, add_comm (1 : ℝ), add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconst : ∑ t ∈ L.powersetCard k, ((R.card : ℝ) / a * x) ^ t.card =
            ∑ _t ∈ L.powersetCard k, ((R.card : ℝ) / a * x) ^ k :=
          Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_powersetCard.1 ht).2]
        rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, one_pow, mul_one,
          mul_comm]

/-- Tilt MGF bound for hypergeometric overlap `|π(L) ∩ R|`: for any `θ ≥ 0` and `x > 0`,
`∑ π, θ^(2 |π(L) ∩ R|) ≤ a! * (1 + θ² x)^|L| * (1 + x)^(a - |L|) / (x^|R| * C(a, |R|))`. -/
theorem perm_sum_pow_le_tilt {a : ℕ} (L R : Finset (Fin a)) {θ x : ℝ}
    (_hθ : 0 ≤ θ) (hx : 0 < x) :
    (∑ π : Equiv.Perm (Fin a), θ ^ (2 * (L.filter fun u => π u ∈ R).card) : ℝ) ≤
      (Nat.factorial a : ℝ) *
        ((1 + θ ^ 2 * x) ^ L.card * (1 + x) ^ (a - L.card) /
          (x ^ R.card * (Nat.choose a R.card : ℝ))) := by
  classical
  -- Reindex `π ↦ π.symm` so the overlap is `(R.image π ∩ L).card`.
  have hsymm : (∑ π : Equiv.Perm (Fin a), θ ^ (2 * (L.filter fun u => π u ∈ R).card) : ℝ) =
      ∑ π : Equiv.Perm (Fin a), θ ^ (2 * (R.image π ∩ L).card) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin a))) _ _ fun π => ?_
    congr 2
    refine Finset.card_bij (fun u _ => u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter] at hu
      exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨π u, hu.2, π.symm_apply_apply u⟩, hu.1⟩
    · intro a _ b _ h; exact h
    · intro u hu
      rcases Finset.mem_inter.1 hu with ⟨himg, huL⟩
      rcases Finset.mem_image.1 himg with ⟨v, hvR, hvu⟩
      refine ⟨u, Finset.mem_filter.2 ⟨huL, ?_⟩, rfl⟩
      have : π u = v := by rw [← hvu]; exact π.apply_symm_apply v
      rwa [this]
  rw [hsymm]
  -- Group by `F = R.image π ∈ Finset.univ.powersetCard R.card`.
  have hfiber : ∀ F ∈ Finset.univ.powersetCard R.card,
      (Finset.univ.filter fun π : Equiv.Perm (Fin a) => R.image π = F).card =
        Nat.factorial R.card * Nat.factorial (a - R.card) := by
    intro F hF
    have hFcard : F.card = R.card := (Finset.mem_powersetCard.1 hF).2
    have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin a) => R.image π = F) =
        (Finset.univ.filter fun π : Equiv.Perm (Fin a) => R.image π ⊆ F) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [h]
      · intro h
        exact Finset.eq_of_subset_of_card_le h
          (by rw [Finset.card_image_of_injective _ π.injective, hFcard])
    rw [hsub]
    have hRa : R.card ≤ a := by simpa using Finset.card_le_univ R
    have hcnt := card_perm_image_subset R F
    rw [hFcard, Nat.choose_self, one_mul] at hcnt
    have hfac := Nat.choose_mul_factorial_mul_factorial hRa
    have hch_pos : 0 < Nat.choose a R.card := Nat.choose_pos hRa
    have hmul_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin a) => R.image π ⊆ F).card *
        Nat.choose a R.card =
        (Nat.factorial R.card * Nat.factorial (a - R.card)) * Nat.choose a R.card := by
      rw [hcnt, ← hfac]; ring
    exact Nat.eq_of_mul_eq_mul_right hch_pos hmul_eq
  have hgroup :
      (∑ π : Equiv.Perm (Fin a), θ ^ (2 * (R.image π ∩ L).card) : ℝ) =
      ((Nat.factorial R.card * Nat.factorial (a - R.card) : ℕ) : ℝ) *
        ∑ F ∈ Finset.univ.powersetCard R.card, θ ^ (2 * (F ∩ L).card) := by
    rw [Finset.mul_sum]
    have hpart :
        (∑ π : Equiv.Perm (Fin a), θ ^ (2 * (R.image π ∩ L).card) : ℝ) =
        ∑ F ∈ Finset.univ.powersetCard R.card,
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin a) => R.image π = F),
            θ ^ (2 * (R.image π ∩ L).card) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun π _ => ?_) _
      exact Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, Finset.card_image_of_injective _ π.injective⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin a) => R.image π = F),
        θ ^ (2 * (R.image π ∩ L).card) = θ ^ (2 * (F ∩ L).card) := by
      intro π hπ; rw [(Finset.mem_filter.1 hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber F hF]
  -- Bound `x^|R| * ∑_{|F|=|R|} θ^(2 |F ∩ L|) ≤ (1 + θ² x)^|L| * (1 + x)^(a - |L|)`.
  have hgen : x ^ R.card * ∑ F ∈ Finset.univ.powersetCard R.card, θ ^ (2 * (F ∩ L).card) ≤
      (1 + θ ^ 2 * x) ^ L.card * (1 + x) ^ (a - L.card) := by
    have hle_all :
        x ^ R.card * ∑ F ∈ Finset.univ.powersetCard R.card, θ ^ (2 * (F ∩ L).card) ≤
        ∑ F : Finset (Fin a), (θ ^ 2 * x) ^ (F ∩ L).card * x ^ (F \ L).card := by
      rw [Finset.mul_sum]
      calc ∑ F ∈ Finset.univ.powersetCard R.card, x ^ R.card * θ ^ (2 * (F ∩ L).card)
          = ∑ F ∈ Finset.univ.powersetCard R.card,
              (θ ^ 2 * x) ^ (F ∩ L).card * x ^ (F \ L).card := by
            refine Finset.sum_congr rfl fun F hF => ?_
            have hFc : (F ∩ L).card + (F \ L).card = R.card := by
              rw [Finset.card_inter_add_card_sdiff, (Finset.mem_powersetCard.1 hF).2]
            rw [← hFc, pow_add, mul_pow, ← pow_mul]; ring
        _ ≤ ∑ F : Finset (Fin a), (θ ^ 2 * x) ^ (F ∩ L).card * x ^ (F \ L).card :=
            Finset.sum_le_univ_sum_of_nonneg fun F => by positivity
    have hall_eq :
        (∑ F : Finset (Fin a), (θ ^ 2 * x) ^ (F ∩ L).card * x ^ (F \ L).card : ℝ) =
        (1 + θ ^ 2 * x) ^ L.card * (1 + x) ^ (a - L.card) := by
      let w : Fin a → Bool → ℝ := fun u b =>
        if b then (if u ∈ L then θ ^ 2 * x else x) else 1
      have hprod : ∏ u : Fin a, ∑ b : Bool, w u b =
          (1 + θ ^ 2 * x) ^ L.card * (1 + x) ^ (a - L.card) := by
        have hstep : ∀ u : Fin a, (∑ b : Bool, w u b) =
            if u ∈ L then (1 + θ ^ 2 * x) else (1 + x) := by
          intro u; rw [Fintype.sum_bool]
          simp only [w, ↓reduceIte, Bool.false_eq_true]; split_ifs <;> ring
        simp_rw [hstep, Finset.prod_ite, Finset.prod_const]
        have h1 : (Finset.univ.filter fun u : Fin a => u ∈ L).card = L.card := by
          congr 1; ext u; simp
        have h2 : (Finset.univ.filter fun u : Fin a => u ∉ L).card = a - L.card := by
          have := Finset.card_filter_add_card_filter_not
            (s := Finset.univ) (p := fun u : Fin a => u ∈ L)
          simp only [Finset.card_univ, Fintype.card_fin, h1] at this
          omega
        rw [h1, h2]
      rw [← hprod, Fintype.prod_sum]
      let e : (Fin a → Bool) ≃ Finset (Fin a) :=
        { toFun := fun g => Finset.univ.filter fun u => g u = true
          invFun := fun F u => decide (u ∈ F)
          left_inv := fun g => by ext u; simp
          right_inv := fun F => by ext u; simp }
      symm
      refine Fintype.sum_equiv e _ _ fun g => ?_
      have hprod_g : ∏ u : Fin a, w u (g u) =
          (θ ^ 2 * x) ^ ((e g) ∩ L).card * x ^ ((e g) \ L).card := by
        have hw : ∀ u : Fin a, w u (g u) =
            (if u ∈ e g ∩ L then θ ^ 2 * x else 1) * (if u ∈ e g \ L then x else 1) := by
          intro u
          dsimp only [w, e]
          cases hgu : g u <;> by_cases hu : u ∈ L <;> simp [hgu, hu]
        simp_rw [hw, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
        congr 2 <;> (congr 1; ext u; simp)
      exact hprod_g
    exact hle_all.trans_eq hall_eq
  rw [hgroup]
  have hRa : R.card ≤ a := by simpa using Finset.card_le_univ R
  have hchoose_pos : (0 : ℝ) < (Nat.choose a R.card : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos hRa)
  have hfac_eq : (Nat.factorial a : ℝ) =
      (Nat.choose a R.card : ℝ) *
        ((Nat.factorial R.card * Nat.factorial (a - R.card) : ℕ) : ℝ) := by
    have := (Nat.choose_mul_factorial_mul_factorial hRa).symm
    have h' : Nat.factorial a =
        Nat.choose a R.card * (Nat.factorial R.card * Nat.factorial (a - R.card)) := by
      linarith [mul_assoc (Nat.choose a R.card) (Nat.factorial R.card) (Nat.factorial (a - R.card))]
    exact_mod_cast h'
  rw [hfac_eq]
  have hden : 0 < x ^ R.card * (Nat.choose a R.card : ℝ) := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden]
  calc ((Nat.factorial R.card * Nat.factorial (a - R.card) : ℕ) : ℝ) *
        (∑ F ∈ Finset.univ.powersetCard R.card, θ ^ (2 * (F ∩ L).card)) *
        (x ^ R.card * (Nat.choose a R.card : ℝ))
      = (Nat.choose a R.card : ℝ) *
        ((Nat.factorial R.card * Nat.factorial (a - R.card) : ℕ) : ℝ) *
        (x ^ R.card * ∑ F ∈ Finset.univ.powersetCard R.card, θ ^ (2 * (F ∩ L).card)) := by ring
    _ ≤ (Nat.choose a R.card : ℝ) *
        ((Nat.factorial R.card * Nat.factorial (a - R.card) : ℕ) : ℝ) *
        ((1 + θ ^ 2 * x) ^ L.card * (1 + x) ^ (a - L.card)) :=
        mul_le_mul_of_nonneg_left hgen (by positivity)

end HypergeomMGF

/-! ### Part 4: Small-`l` and Large-`l` union bounds -/

section UnionBounds

/-- Elementary binomial upper bound `C(n, r) ≤ (e * n / r)^r` (for `r ≥ 1`, `= 1` for `r = 0`). -/
private theorem choose_le_exp_pow {n r : ℕ} (hr : 0 < r) :
    (Nat.choose n r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / r) ^ r := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hfac : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp r := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
    have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.2 (Nat.lt_succ_self r)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hexp_r : Real.exp (r : ℝ) = Real.exp 1 ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_r] at hfac
  have hch : (Nat.choose n r : ℝ) * (Nat.factorial r : ℝ) ≤ (n : ℝ) ^ r := by
    have hnat : Nat.choose n r * Nat.factorial r ≤ n ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n r
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  have h1 : (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ r / (Nat.factorial r : ℝ) :=
    (le_div_iff₀ hfac_pos).2 hch
  have h2 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ Real.exp 1 ^ r / (r : ℝ) ^ r := by
    rw [div_le_div_iff₀ hfac_pos (by positivity), one_mul]
    exact (div_le_iff₀ hfac_pos).1 hfac
  calc (Nat.choose n r : ℝ)
      ≤ (n : ℝ) ^ r * (1 / (Nat.factorial r : ℝ)) := by simpa [div_eq_mul_inv] using h1
    _ ≤ (n : ℝ) ^ r * (Real.exp 1 ^ r / (r : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / r) ^ r := by rw [div_pow, mul_pow]; ring

private theorem pow_choose_le_exp {m r : ℕ} {a l c : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hc : 0 < c) (hm : (m : ℝ) ≤ c * a) :
    (Nat.choose m r : ℝ) ≤ (a / l) ^ r * Real.exp (c * l) := by
  by_cases hr : r = 0
  · subst hr
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  · have hr0 : 0 < r := Nat.pos_of_ne_zero hr
    have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr0
    have h1 := choose_le_exp_pow (n := m) hr0
    have h2 : Real.exp 1 * (m : ℝ) / r ≤ (a / l) * (Real.exp 1 * (c * l / r)) := by
      have : Real.exp 1 * (m : ℝ) / r ≤ Real.exp 1 * (c * a) / r := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Real.exp_pos 1).le) hrR.le
      calc Real.exp 1 * (m : ℝ) / r ≤ Real.exp 1 * (c * a) / r := this
        _ = (a / l) * (Real.exp 1 * (c * l / r)) := by field_simp [hl.ne', hrR.ne']
    have hlog : (Real.exp 1 * (c * l / r)) ^ r ≤ Real.exp (c * l) := by
      have hpos : 0 < c * l / r := by positivity
      have hstep : Real.log (Real.exp 1 * (c * l / r)) ≤ c * l / r := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hmul : (r : ℝ) * Real.log (Real.exp 1 * (c * l / r)) ≤ c * l := by
        calc (r : ℝ) * Real.log (Real.exp 1 * (c * l / r))
            ≤ (r : ℝ) * (c * l / r) := mul_le_mul_of_nonneg_left hstep hrR.le
          _ = c * l := mul_div_cancel₀ _ hrR.ne'
      rw [← Real.exp_log (show 0 < (Real.exp 1 * (c * l / r)) ^ r by positivity), Real.log_pow]
      exact Real.exp_le_exp.2 hmul
    calc (Nat.choose m r : ℝ)
        ≤ (Real.exp 1 * (m : ℝ) / r) ^ r := h1
      _ ≤ ((a / l) * (Real.exp 1 * (c * l / r))) ^ r :=
          pow_le_pow_left₀ (by positivity) h2 r
      _ = (a / l) ^ r * (Real.exp 1 * (c * l / r)) ^ r := mul_pow _ _ r
      _ ≤ (a / l) ^ r * Real.exp (c * l) := mul_le_mul_of_nonneg_left hlog (by positivity)

private theorem two_pow_choose_le_exp {m r : ℕ} {a l c : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hc : 0 < c) (hm : 2 * (m : ℝ) ≤ c * a) :
    (2 : ℝ) ^ r * (Nat.choose m r : ℝ) ≤ (a / l) ^ r * Real.exp (c * l) := by
  by_cases hr : r = 0
  · subst hr
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  · have hr0 : 0 < r := Nat.pos_of_ne_zero hr
    have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr0
    have h1 := choose_le_exp_pow (n := m) hr0
    have h2 : 2 * (Real.exp 1 * (m : ℝ) / r) ≤ (a / l) * (Real.exp 1 * (c * l / r)) := by
      have : 2 * (Real.exp 1 * (m : ℝ) / r) ≤ Real.exp 1 * (c * a) / r := by
        have hmul := mul_le_mul_of_nonneg_left hm (Real.exp_pos 1).le
        have hdiv := div_le_div_of_nonneg_right hmul hrR.le
        linarith [show 2 * (Real.exp 1 * (m : ℝ) / r) = Real.exp 1 * (2 * (m : ℝ)) / r by ring]
      calc 2 * (Real.exp 1 * (m : ℝ) / r) ≤ Real.exp 1 * (c * a) / r := this
        _ = (a / l) * (Real.exp 1 * (c * l / r)) := by field_simp [hl.ne', hrR.ne']
    have hlog : (Real.exp 1 * (c * l / r)) ^ r ≤ Real.exp (c * l) := by
      have hpos : 0 < c * l / r := by positivity
      have hstep : Real.log (Real.exp 1 * (c * l / r)) ≤ c * l / r := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hmul : (r : ℝ) * Real.log (Real.exp 1 * (c * l / r)) ≤ c * l := by
        calc (r : ℝ) * Real.log (Real.exp 1 * (c * l / r))
            ≤ (r : ℝ) * (c * l / r) := mul_le_mul_of_nonneg_left hstep hrR.le
          _ = c * l := mul_div_cancel₀ _ hrR.ne'
      rw [← Real.exp_log (show 0 < (Real.exp 1 * (c * l / r)) ^ r by positivity), Real.log_pow]
      exact Real.exp_le_exp.2 hmul
    calc (2 : ℝ) ^ r * (Nat.choose m r : ℝ)
        ≤ (2 : ℝ) ^ r * (Real.exp 1 * (m : ℝ) / r) ^ r :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * (Real.exp 1 * (m : ℝ) / r)) ^ r := (mul_pow _ _ r).symm
      _ ≤ ((a / l) * (Real.exp 1 * (c * l / r))) ^ r :=
          pow_le_pow_left₀ (by positivity) h2 r
      _ = (a / l) ^ r * (Real.exp 1 * (c * l / r)) ^ r := mul_pow _ _ r
      _ ≤ (a / l) ^ r * Real.exp (c * l) := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- 3-variable AM-GM: `u₁ * u₂ * u₃ ≤ ((u₁ + u₂ + u₃) / 3) ^ 3` for `u₁, u₂, u₃ ≥ 0`. -/
private theorem am_gm_three {u₁ u₂ u₃ : ℝ} (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂) (h3 : 0 ≤ u₃) :
    u₁ * u₂ * u₃ ≤ ((u₁ + u₂ + u₃) / 3) ^ 3 := by
  have h : (u₁ + u₂ + u₃) ^ 3 - 27 * (u₁ * u₂ * u₃) =
      (u₁ + u₂ + u₃) * ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2) / 2 +
        3 * (u₁ * (u₂ - u₃) ^ 2 + u₂ * (u₃ - u₁) ^ 2 + u₃ * (u₁ - u₂) ^ 2) := by ring
  have hnonneg : 0 ≤ (u₁ + u₂ + u₃) ^ 3 - 27 * (u₁ * u₂ * u₃) := by
    rw [h]; positivity
  linarith [show ((u₁ + u₂ + u₃) / 3) ^ 3 = (u₁ + u₂ + u₃) ^ 3 / 27 by ring]

/-- Fixed-`(cs, sR2, L)` probability bound in the small-set regime:
`#{(π₁, π₂, π₃) : e₁ + e₂ + e₃ ≥ e} ≤ (a!)^3 * (343 / 27)^|L| * (|L| / a)^e`
whenever `H_R ≤ 4 * |L|` and `0 < H_R`. -/
private theorem card_bad_small_fixed_le {q : ℕ} (hq : 1 ≤ q)
    (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q)))
    {e : ℕ} (hHR_pos : 0 < (∑ c : Fin (3 * q), stHR (cs c)) +
      3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card)
    (hHR_le : (∑ c : Fin (3 * q), stHR (cs c)) +
      3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card ≤ 4 * L.card) :
    ((Finset.univ.filter fun
        t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) ×
            Equiv.Perm (Fin (10 * q)) =>
      e ≤ (L.filter fun u => t.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
          (L.filter fun u => t.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
          (L.filter fun u => t.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card).card : ℝ) ≤
    ((Nat.factorial (10 * q) : ℝ) ^ 3) *
      ((343 / 27 : ℝ) ^ L.card * ((L.card : ℝ) / (10 * q : ℕ)) ^ e) := by
  classical
  let a := 10 * q
  have ha : 0 < a := by omega
  have haR : (0 : ℝ) < a := Nat.cast_pos.2 ha
  set HR := (∑ c : Fin (3 * q), stHR (cs c)) +
    3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card
  have hHRR : (0 : ℝ) < HR := Nat.cast_pos.2 hHR_pos
  set x : ℝ := 4 * (a : ℝ) / HR
  have hx : 0 < x := by positivity
  have h1x : (a : ℝ) / L.card ≤ 1 + x := by
    have h4L : 0 < 4 * L.card := lt_of_lt_of_le hHR_pos hHR_le
    have hLpos : 0 < L.card := by omega
    have hLR : (0 : ℝ) < L.card := Nat.cast_pos.2 hLpos
    have h1 : (a : ℝ) / L.card ≤ x := by
      dsimp only [x]
      rw [div_le_div_iff₀ hLR hHRR]
      have : (HR : ℝ) ≤ 4 * L.card := by exact_mod_cast hHR_le
      nlinarith
    linarith
  let S : Finset (Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) :=
    Finset.univ.filter fun t =>
      e ≤ (L.filter fun u => t.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
          (L.filter fun u => t.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
          (L.filter fun u => t.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card
  have hmarkov : (S.card : ℝ) * (1 + x) ^ e ≤
      (∑ π₁ : Equiv.Perm (Fin a),
          (1 + x) ^ (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card) *
      (∑ π₂ : Equiv.Perm (Fin a),
          (1 + x) ^ (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card) *
      (∑ π₃ : Equiv.Perm (Fin a),
          (1 + x) ^ (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card) := by
    let f1 : Equiv.Perm (Fin a) → ℝ := fun π =>
      (1 + x) ^ (L.filter fun u => π u ∈ colorSet (colorMap1 q) cs sR2).card
    let f2 : Equiv.Perm (Fin a) → ℝ := fun π =>
      (1 + x) ^ (L.filter fun u => π u ∈ colorSet (colorMap2 q) cs sR2).card
    let f3 : Equiv.Perm (Fin a) → ℝ := fun π =>
      (1 + x) ^ (L.filter fun u => π u ∈ colorSet (colorMap3 q) cs sR2).card
    have hprod_sum :
        (∑ π₁ : Equiv.Perm (Fin a), f1 π₁) * (∑ π₂ : Equiv.Perm (Fin a), f2 π₂) *
          (∑ π₃ : Equiv.Perm (Fin a), f3 π₃) =
        ∑ t : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a),
          f1 t.1 * f2 t.2.1 * f3 t.2.2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    change (S.card : ℝ) * (1 + x) ^ e ≤ (∑ π₁, f1 π₁) * (∑ π₂, f2 π₂) * (∑ π₃, f3 π₃)
    rw [hprod_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _t ∈ S, (1 + x) ^ e
        ≤ ∑ t ∈ S, f1 t.1 * f2 t.2.1 * f3 t.2.2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          dsimp only [f1, f2, f3]
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ (by linarith) (Finset.mem_filter.1 ht).2
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by dsimp only [f1, f2, f3]; positivity
  have hm1 := perm_sum_one_add_pow_le ha L (colorSet (colorMap1 q) cs sR2) hx.le
  have hm2 := perm_sum_one_add_pow_le ha L (colorSet (colorMap2 q) cs sR2) hx.le
  have hm3 := perm_sum_one_add_pow_le ha L (colorSet (colorMap3 q) cs sR2) hx.le
  have hamgm :
      (1 + ((colorSet (colorMap1 q) cs sR2).card : ℝ) / a * x) *
      (1 + ((colorSet (colorMap2 q) cs sR2).card : ℝ) / a * x) *
      (1 + ((colorSet (colorMap3 q) cs sR2).card : ℝ) / a * x) ≤ (7 / 3 : ℝ) ^ 3 := by
    have hsum_m :
        (1 + ((colorSet (colorMap1 q) cs sR2).card : ℝ) / a * x) +
        (1 + ((colorSet (colorMap2 q) cs sR2).card : ℝ) / a * x) +
        (1 + ((colorSet (colorMap3 q) cs sR2).card : ℝ) / a * x) = 7 := by
      have htot := card_colorSet_sum cs sR2
      have htotR : ((colorSet (colorMap1 q) cs sR2).card : ℝ) +
          ((colorSet (colorMap2 q) cs sR2).card : ℝ) +
          ((colorSet (colorMap3 q) cs sR2).card : ℝ) = HR := by exact_mod_cast htot
      dsimp only [x]
      have hsum : (((colorSet (colorMap1 q) cs sR2).card : ℝ) / a +
          ((colorSet (colorMap2 q) cs sR2).card : ℝ) / a +
          ((colorSet (colorMap3 q) cs sR2).card : ℝ) / a) * (4 * (a : ℝ) / HR) = 4 := by
        rw [← add_div, ← add_div, htotR]
        field_simp [haR.ne', hHRR.ne']
      linarith
    have hle := am_gm_three (u₁ := 1 + ((colorSet (colorMap1 q) cs sR2).card : ℝ) / a * x)
      (u₂ := 1 + ((colorSet (colorMap2 q) cs sR2).card : ℝ) / a * x)
      (u₃ := 1 + ((colorSet (colorMap3 q) cs sR2).card : ℝ) / a * x)
      (by positivity) (by positivity) (by positivity)
    rwa [hsum_m] at hle
  have hprod_le :
      (∑ π₁ : Equiv.Perm (Fin a),
          (1 + x) ^ (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card) *
      (∑ π₂ : Equiv.Perm (Fin a),
          (1 + x) ^ (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card) *
      (∑ π₃ : Equiv.Perm (Fin a),
          (1 + x) ^ (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card) ≤
      (Nat.factorial a : ℝ) ^ 3 * (343 / 27 : ℝ) ^ L.card := by
    have h12 := mul_le_mul hm1 hm2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hm3 (by positivity) (by positivity)
    have hpow :
        ((1 + ((colorSet (colorMap1 q) cs sR2).card : ℝ) / a * x) *
         (1 + ((colorSet (colorMap2 q) cs sR2).card : ℝ) / a * x) *
         (1 + ((colorSet (colorMap3 q) cs sR2).card : ℝ) / a * x)) ^ L.card ≤
        (343 / 27 : ℝ) ^ L.card := by
      have h343 : (7 / 3 : ℝ) ^ 3 = 343 / 27 := by norm_num
      rw [← h343]
      exact pow_le_pow_left₀ (by positivity) hamgm L.card
    calc _ ≤ _ := h123
      _ = (Nat.factorial a : ℝ) ^ 3 *
            ((1 + ((colorSet (colorMap1 q) cs sR2).card : ℝ) / a * x) *
             (1 + ((colorSet (colorMap2 q) cs sR2).card : ℝ) / a * x) *
             (1 + ((colorSet (colorMap3 q) cs sR2).card : ℝ) / a * x)) ^ L.card := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (Nat.factorial a : ℝ) ^ 3 * (343 / 27 : ℝ) ^ L.card :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpow_1x : ((a : ℝ) / L.card) ^ e ≤ (1 + x) ^ e :=
    pow_le_pow_left₀ (by positivity) h1x e
  have hcomb : (S.card : ℝ) * ((a : ℝ) / L.card) ^ e ≤
      (Nat.factorial a : ℝ) ^ 3 * (343 / 27 : ℝ) ^ L.card :=
    (mul_le_mul_of_nonneg_left hpow_1x (Nat.cast_nonneg _)).trans (hmarkov.trans hprod_le)
  have hLpos : (0 : ℝ) < L.card :=
    Nat.cast_pos.2 (by have := lt_of_lt_of_le hHR_pos hHR_le; omega)
  have hinv : ((L.card : ℝ) / a) ^ e = (((a : ℝ) / L.card) ^ e)⁻¹ := by
    rw [← inv_pow, inv_div]
  change (S.card : ℝ) ≤
    (Nat.factorial a : ℝ) ^ 3 * ((343 / 27 : ℝ) ^ L.card * ((L.card : ℝ) / a) ^ e)
  rw [← mul_assoc, hinv, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).2 hcomb

/-- Count of `Fin 7`-valued contact configurations with prescribed `(s₁, s₂, t)` where
`s₁ = #{c : cs c ∈ {4, 5}}`, `s₂ = #{c : cs c = 6}`, and
`t = #{c : cs c ∈ {1, 2}} + 2 * #{c : cs c = 3}`. -/
private def csS1 {q : ℕ} (cs : Fin (3 * q) → Fin 7) : ℕ :=
  (Finset.univ.filter fun c => cs c = ⟨4, by omega⟩ ∨ cs c = ⟨5, by omega⟩).card

private def csS2 {q : ℕ} (cs : Fin (3 * q) → Fin 7) : ℕ :=
  (Finset.univ.filter fun c => cs c = ⟨6, by omega⟩).card

private def csT {q : ℕ} (cs : Fin (3 * q) → Fin 7) : ℕ :=
  (Finset.univ.filter fun r : Fin (6 * q) =>
    stInC (cs ⟨r.val / 2, by omega⟩) = false ∧ cfgR1Mem cs r = true).card

private theorem cs_sums_eq {q : ℕ} (cs : Fin (3 * q) → Fin 7) :
    (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) = csS1 cs + csS2 cs ∧
    (∑ c : Fin (3 * q), stPen (cs c)) = 2 * csS1 cs + 3 * csS2 cs + 3 * csT cs ∧
    (∑ c : Fin (3 * q), stHR (cs c)) = 2 * csS1 cs + 4 * csS2 cs + 2 * csT cs := by
  have hT_eq : csT cs = ∑ c : Fin (3 * q),
      (if cs c = ⟨1, by omega⟩ ∨ cs c = ⟨2, by omega⟩ then 1
       else if cs c = ⟨3, by omega⟩ then 2 else 0) := by
    let e : Fin (3 * q) × Bool ≃ Fin (6 * q) :=
      { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by
          cases p.2
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte]; omega⟩
        invFun := fun r => (⟨r.val / 2, by omega⟩, decide (r.val % 2 = 1))
        left_inv := fun ⟨c, b⟩ => by
          cases b
          · exact Prod.ext (Fin.ext (by simp)) (by simp)
          · exact Prod.ext (Fin.ext (by simp; omega)) (by simp)
        right_inv := fun r => by
          apply Fin.ext; dsimp
          by_cases hm : r.val % 2 = 1 <;> simp [hm] <;> omega }
    rw [csT, Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool, add_comm]
    have hd0 : (e (c, false)).val / 2 = c.val := by simp [e]
    have hd1 : (e (c, true)).val / 2 = c.val := by simp [e]; omega
    have hr0 : cfgR1Mem cs (e (c, false)) = stInR0 (cs c) := by simp [e, cfgR1Mem_eq]
    have hr1 : cfgR1Mem cs (e (c, true)) = stInR1 (cs c) := by
      have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
      simp only [e, cfgR1Mem_eq, Equiv.coe_fn_mk, ↓reduceIte,
        show (2 * c.val + 1) % 2 ≠ 0 by omega]
      exact congrArg (fun x => stInR1 (cs x)) (Fin.ext hdiv)
    have hf0 : (⟨(e (c, false)).val / 2, by omega⟩ : Fin (3 * q)) = c := Fin.ext hd0
    have hf1 : (⟨(e (c, true)).val / 2, by omega⟩ : Fin (3 * q)) = c := Fin.ext hd1
    rw [hf0, hf1, hr0, hr1]
    generalize cs c = x
    fin_cases x <;> decide
  rw [csS1, csS2, hT_eq, Finset.card_filter, Finset.card_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    generalize cs c = x
    fin_cases x <;> decide
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    generalize cs c = x
    fin_cases x <;> decide
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    generalize cs c = x
    fin_cases x <;> decide

private theorem card_cs_with_counts_le {q : ℕ} (s1 s2 t : ℕ) :
    (Finset.univ.filter fun cs : Fin (3 * q) → Fin 7 =>
      csS1 cs = s1 ∧ csS2 cs = s2 ∧ csT cs = t).card ≤
    2 ^ s1 * Nat.choose (3 * q) s1 * Nat.choose (3 * q) s2 * Nat.choose (6 * q) t := by
  classical
  -- Map `cs` injectively to `(S1, S2, T, side)` where:
  -- `S1` is the `s1`-subset of `Fin (3 q)`, `S2` is the `s2`-subset of `Fin (3 q)`,
  -- `T` is the `t`-subset of `Fin (6 q)` of active non-C private neighbors,
  -- `side : Fin (3 q) → Bool` (restricted to `S1`, encoded as a subset `S1' ⊆ S1`, `2^s1` choices).
  let f : (Fin (3 * q) → Fin 7) →
      Finset (Fin (3 * q)) × Finset (Fin (3 * q)) × Finset (Fin (6 * q)) × Finset (Fin (3 * q)) :=
    fun cs =>
      (Finset.univ.filter fun c => cs c = ⟨4, by omega⟩ ∨ cs c = ⟨5, by omega⟩,
       Finset.univ.filter fun c => cs c = ⟨6, by omega⟩,
       Finset.univ.filter fun r : Fin (6 * q) =>
         stInC (cs ⟨r.val / 2, by omega⟩) = false ∧ cfgR1Mem cs r = true,
       Finset.univ.filter fun c => cs c = ⟨5, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro cs1 cs2 h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2.1) h
    have h4 := congrArg (fun p => p.2.2.2) h
    funext c
    have hm1 : (cs1 c = ⟨4, by omega⟩ ∨ cs1 c = ⟨5, by omega⟩) ↔
        (cs2 c = ⟨4, by omega⟩ ∨ cs2 c = ⟨5, by omega⟩) := by
      have := Finset.ext_iff.1 h1 c; simpa [f] using this
    have hm2 : cs1 c = ⟨6, by omega⟩ ↔ cs2 c = ⟨6, by omega⟩ := by
      have := Finset.ext_iff.1 h2 c; simpa [f] using this
    have hm4 : cs1 c = ⟨5, by omega⟩ ↔ cs2 c = ⟨5, by omega⟩ := by
      have := Finset.ext_iff.1 h4 c; simpa [f] using this
    have hm30 : (stInC (cs1 c) = false ∧ stInR0 (cs1 c) = true) ↔
        (stInC (cs2 c) = false ∧ stInR0 (cs2 c) = true) := by
      have := Finset.ext_iff.1 h3 ⟨2 * c.val, by omega⟩
      have hd : (⟨(2 * c.val) / 2, by omega⟩ : Fin (3 * q)) = c := Fin.ext (by simp)
      have hr : ∀ cs, cfgR1Mem cs ⟨2 * c.val, by omega⟩ = stInR0 (cs c) := fun cs => by
        simp [cfgR1Mem_eq]
      simpa [f, hd, hr] using this
    have hm31 : (stInC (cs1 c) = false ∧ stInR1 (cs1 c) = true) ↔
        (stInC (cs2 c) = false ∧ stInR1 (cs2 c) = true) := by
      have := Finset.ext_iff.1 h3 ⟨2 * c.val + 1, by omega⟩
      have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
      have hd : (⟨(2 * c.val + 1) / 2, by omega⟩ : Fin (3 * q)) = c := Fin.ext hdiv
      have hr : ∀ cs, cfgR1Mem cs ⟨2 * c.val + 1, by omega⟩ = stInR1 (cs c) := fun cs => by
        simp only [cfgR1Mem_eq, show (2 * c.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        exact congrArg (fun x => stInR1 (cs x)) (Fin.ext hdiv)
      simpa [f, hd, hr] using this
    generalize cs1 c = x1 at hm1 hm2 hm4 hm30 hm31 ⊢
    generalize cs2 c = x2 at hm1 hm2 hm4 hm30 hm31 ⊢
    fin_cases x1 <;> fin_cases x2 <;> simp_all [stInC_eq, stInR0_eq, stInR1_eq]
  -- Bound the image inside the fibered product over `S1 ∈ powersetCard s1`, `S1' ⊆ S1`, etc.
  let target : Finset (Finset (Fin (3 * q)) × Finset (Fin (3 * q)) ×
      Finset (Fin (6 * q)) × Finset (Fin (3 * q))) :=
    (Finset.univ.powersetCard s1).biUnion fun A =>
      ((Finset.univ.powersetCard s2) ×ˢ (Finset.univ.powersetCard t) ×ˢ A.powerset).map
        ⟨fun p => (A, p.1, p.2.1, p.2.2), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl, rfl⟩; rfl⟩
  have hmaps : ∀ cs ∈ Finset.univ.filter (fun cs : Fin (3 * q) → Fin 7 =>
      csS1 cs = s1 ∧ csS2 cs = s2 ∧ csT cs = t), f cs ∈ target := by
    intro cs hcs
    obtain ⟨hs1, hs2, ht⟩ := (Finset.mem_filter.1 hcs).2
    refine Finset.mem_biUnion.2 ⟨(f cs).1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hs1⟩,
      Finset.mem_map.2 ⟨((f cs).2.1, (f cs).2.2.1, (f cs).2.2.2), ?_, rfl⟩⟩
    refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hs2⟩,
      Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ht⟩,
        Finset.mem_powerset.2 fun c hc => ?_⟩⟩
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact Or.inr hc
  calc (Finset.univ.filter fun cs : Fin (3 * q) → Fin 7 =>
          csS1 cs = s1 ∧ csS2 cs = s2 ∧ csT cs = t).card
      ≤ target.card := Finset.card_le_card_of_injOn f hmaps (fun a _ b _ h => hf_inj h)
    _ ≤ ∑ A ∈ Finset.univ.powersetCard s1,
          (((Finset.univ.powersetCard s2) ×ˢ (Finset.univ.powersetCard t) ×ˢ A.powerset).map
            ⟨fun p => (A, p.1, p.2.1, p.2.2), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl, rfl⟩; rfl⟩).card :=
        Finset.card_biUnion_le
    _ = ∑ A ∈ Finset.univ.powersetCard s1,
          Nat.choose (3 * q) s2 * Nat.choose (6 * q) t * 2 ^ s1 := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [Finset.card_map, Finset.card_product, Finset.card_product,
          Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powerset,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
          (Finset.mem_powersetCard.1 hA).2]
        ring
    _ = 2 ^ s1 * Nat.choose (3 * q) s1 * Nat.choose (3 * q) s2 * Nat.choose (6 * q) t := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring

/-- **Small-set union bound**: the number of triples `(π₁, π₂, π₃)` admitting a violating
configuration with `|L| ≤ (10 q) / 200000` is strictly less than `(10 q)!³ / 1000` for large `q`. -/
theorem card_bad_small_lt :
    ∃ q₁ : ℕ, 1 ≤ q₁ ∧ ∀ q : ℕ, q₁ ≤ q →
      ((@Finset.filter _
          (fun t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) ×
              Equiv.Perm (Fin (10 * q)) =>
            ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q))),
              L.card ≤ (10 * q) / 200000 ∧
              1 ≤ (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ∧
              2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
              (∑ c : Fin (3 * q), stPen (cs c)) +
                3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
                3 * L.card + 1 ≤
              2 * ((L.filter fun u => t.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
                   (L.filter fun u => t.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
                   (L.filter fun u => t.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card))
          (fun _ => Classical.propDecidable _) Finset.univ).card : ℝ) <
      (Nat.factorial (10 * q) : ℝ) ^ 3 / 1000 := by
  classical
  -- Choose `q₁` large enough so the finite `l < 100` sum `< 1/2000` (while `l ≥ 100` is `< 1/2000`
  -- unconditionally!).
  -- First compute the constant for `l < 100`: `100 * (300)^4 * exp(5.7 * 100) * 100^2`.
  let C_fin : ℝ := 100 * (300 : ℝ) ^ 4 * Real.exp (5.7 * 100) * 100 ^ 2
  have hC_pos : 0 < C_fin := by positivity
  let q₁ : ℕ := max 1 (Nat.ceil (Real.sqrt (2000 * C_fin)) + 1)
  refine ⟨q₁, le_max_left _ _, fun q hq => ?_⟩
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
  set a := 10 * q
  have ha : 0 < a := by omega
  have haR : (0 : ℝ) < a := Nat.cast_pos.2 ha
  -- Bound the filtered set of triples by summing over valid parameter tuples `(l, s1, s2, t, r2)`.
  -- For any valid bad `(cs, sR2, L)` with `l = L.card ≤ a / 200000`:
  -- `2 ≤ l`, `s1 ≤ 3*l`, `s2 ≤ 3*l`, `t ≤ 3*l`, `r2 ≤ 3*l`, `1 ≤ s1 + s2`,
  -- `2*s1 + 3*s2 + 3*t + 3*r2 < 3*l`, and `e = (2*s1 + 3*s2 + 3*t + 3*r2 + 3*l) / 2 + 1`.
  let paramSet := (Finset.Icc 2 (a / 200000)).biUnion fun l =>
    ((Finset.range (3 * l + 1)) ×ˢ (Finset.range (3 * l + 1)) ×ˢ
     (Finset.range (3 * l + 1)) ×ˢ (Finset.range (3 * l + 1))).filter
      (fun p => 1 ≤ p.1 + p.2.1 ∧ 2 * p.1 + 3 * p.2.1 + 3 * p.2.2.1 + 3 * p.2.2.2 < 3 * l) |>.map
      ⟨fun p => (l, p.1, p.2.1, p.2.2.1, p.2.2.2), fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl, rfl, rfl⟩; rfl⟩
  let badForParam : ℕ × ℕ × ℕ × ℕ × ℕ →
      Finset (Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) :=
    fun ⟨l, s1, s2, t, r2⟩ =>
      Finset.univ.filter fun tr =>
        ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin a)),
          L.card = l ∧ csS1 cs = s1 ∧ csS2 cs = s2 ∧ csT cs = t ∧
          (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card = r2 ∧
          (2 * s1 + 3 * s2 + 3 * t + 3 * r2 + 3 * l) / 2 + 1 ≤
            (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
            (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
            (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card
  have hsub : (Finset.univ.filter fun
      tr : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a) =>
    ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin a)),
      L.card ≤ a / 200000 ∧
      1 ≤ (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ∧
      2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
      (∑ c : Fin (3 * q), stPen (cs c)) +
        3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
        3 * L.card + 1 ≤
      2 * ((L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
           (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
           (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)) ⊆
      paramSet.biUnion badForParam := by
    intro tr htr
    rcases (Finset.mem_filter.1 htr).2 with ⟨cs, sR2, L, hLle, hc1, _, hineq⟩
    obtain ⟨hc_eq, hpen_eq, hHR_eq⟩ := cs_sums_eq cs
    set s1 := csS1 cs; set s2 := csS2 cs; set t := csT cs
    set r2 := (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card
    set l := L.card
    rw [hc_eq] at hc1
    rw [hpen_eq] at hineq
    have he_le_L :
        (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
        (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
        (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card ≤ 3 * l := by
      have h1 := Finset.card_filter_le L (fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2)
      have h2 := Finset.card_filter_le L (fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2)
      have h3 := Finset.card_filter_le L (fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2)
      omega
    have he_le_R :
        (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
        (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
        (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card ≤
        2 * s1 + 4 * s2 + 2 * t + 3 * r2 := by
      have hle_j : ∀ (f : Fin a → Fin (6 * q) ⊕ Fin (6 * q)) (π : Equiv.Perm (Fin a)),
          (L.filter fun u => π u ∈ colorSet f cs sR2).card ≤ (colorSet f cs sR2).card := by
        intro f π
        exact Finset.card_le_card_of_injOn π (fun u hu => (Finset.mem_filter.1 hu).2)
          (fun x _ y _ h => π.injective h)
      have h1 := hle_j (colorMap1 q) tr.1
      have h2 := hle_j (colorMap2 q) tr.2.1
      have h3 := hle_j (colorMap3 q) tr.2.2
      have htot := card_colorSet_sum cs sR2
      omega
    have hl2 : 2 ≤ l := by omega
    have hlt3l : 2 * s1 + 3 * s2 + 3 * t + 3 * r2 < 3 * l := by omega
    refine Finset.mem_biUnion.2 ⟨(l, s1, s2, t, r2), ?_, ?_⟩
    · refine Finset.mem_biUnion.2 ⟨l, Finset.mem_Icc.2 ⟨hl2, hLle⟩,
        Finset.mem_map.2 ⟨(s1, s2, t, r2), Finset.mem_filter.2 ⟨?_, ⟨by omega, hlt3l⟩⟩, rfl⟩⟩
      simp only [Finset.mem_product, Finset.mem_range]; omega
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, cs, sR2, L, rfl, rfl, rfl, rfl, rfl, by omega⟩
  -- Bound each `badForParam (l, s1, s2, t, r2)`!
  have hper_param : ∀ l s1 s2 t r2 : ℕ,
      2 ≤ l → l ≤ a / 200000 → 1 ≤ s1 + s2 → 2 * s1 + 3 * s2 + 3 * t + 3 * r2 < 3 * l →
      ((badForParam (l, s1, s2, t, r2)).card : ℝ) ≤
        (Nat.factorial a : ℝ) ^ 3 *
          (Real.exp (5.65 * l) * ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))) := by
    intro l s1 s2 t r2 hl2 hLle hs12 hlt3l
    set e := (2 * s1 + 3 * s2 + 3 * t + 3 * r2 + 3 * l) / 2 + 1
    set V := s1 + s2 + t + r2 + l
    -- Union bound over `(cs, sR2, L)` with the given counts.
    let cfgs :=
      (Finset.univ.filter fun cs : Fin (3 * q) → Fin 7 =>
        csS1 cs = s1 ∧ csS2 cs = s2 ∧ csT cs = t) ×ˢ
      (Finset.univ.filter fun sR2 : Fin (6 * q) → Bool =>
        (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card = r2) ×ˢ
      (Finset.univ.powersetCard l : Finset (Finset (Fin a)))
    have hsub_cfg : badForParam (l, s1, s2, t, r2) ⊆
        cfgs.biUnion fun cfg =>
          Finset.univ.filter fun
              tr : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a) =>
            e ≤ (cfg.2.2.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cfg.1 cfg.2.1).card +
                (cfg.2.2.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cfg.1 cfg.2.1).card +
                (cfg.2.2.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cfg.1 cfg.2.1).card := by
      intro tr htr
      rcases (Finset.mem_filter.1 htr).2 with ⟨cs, sR2, L, hL, h1, h2, ht, hr2, he⟩
      refine Finset.mem_biUnion.2 ⟨(cs, sR2, L), ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
      simp only [cfgs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨⟨h1, h2, ht⟩, hr2, Finset.subset_univ _, hL⟩
    have hcard_bi : ((badForParam (l, s1, s2, t, r2)).card : ℝ) ≤
        (cfgs.card : ℝ) * ((Nat.factorial a : ℝ) ^ 3 *
          ((343 / 27 : ℝ) ^ l * ((l : ℝ) / a) ^ e)) := by
      have h1 := Finset.card_le_card hsub_cfg
      have h2 := Finset.card_biUnion_le (s := cfgs) (t := fun cfg =>
        Finset.univ.filter fun tr : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a) =>
          e ≤ (cfg.2.2.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cfg.1 cfg.2.1).card +
              (cfg.2.2.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cfg.1 cfg.2.1).card +
              (cfg.2.2.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cfg.1 cfg.2.1).card)
      have hleR : ((badForParam (l, s1, s2, t, r2)).card : ℝ) ≤
          ∑ cfg ∈ cfgs,
            ((Finset.univ.filter fun
                tr : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a) =>
              e ≤ (cfg.2.2.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cfg.1 cfg.2.1).card +
                  (cfg.2.2.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cfg.1 cfg.2.1).card +
                  (cfg.2.2.filter fun u =>
                    tr.2.2 u ∈ colorSet (colorMap3 q) cfg.1 cfg.2.1).card).card : ℝ) := by
        exact_mod_cast (h1.trans h2)
      refine hleR.trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ⟨cs, sR2, L⟩ hcfg => ?_
      simp only [cfgs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hcfg
      obtain ⟨⟨h1', h2', ht'⟩, hr2', _, hL'⟩ := hcfg
      obtain ⟨_, _, hHR_eq⟩ := cs_sums_eq cs
      have hHR_pos : 0 < (∑ c : Fin (3 * q), stHR (cs c)) +
          3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card := by omega
      have hHR_le : (∑ c : Fin (3 * q), stHR (cs c)) +
          3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card ≤ 4 * L.card := by omega
      have hfix := card_bad_small_fixed_le hq1 cs sR2 L (e := e) hHR_pos hHR_le
      rwa [hL'] at hfix
    -- Bound `cfgs.card` using `card_cs_with_counts_le` and `pow_choose_le_exp`!
    have hR2_card : (Finset.univ.filter fun sR2 : Fin (6 * q) → Bool =>
        (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card = r2).card =
        Nat.choose (6 * q) r2 := by
      let eB : (Fin (6 * q) → Bool) ≃ Finset (Fin (6 * q)) :=
        { toFun := fun g => Finset.univ.filter fun r => g r = true
          invFun := fun S r => decide (r ∈ S)
          left_inv := fun g => by ext r; simp
          right_inv := fun S => by ext r; simp }
      have hbij : (Finset.univ.filter fun sR2 : Fin (6 * q) → Bool =>
          (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card = r2).card =
          (Finset.univ.powersetCard r2 : Finset (Finset (Fin (6 * q)))).card := by
        refine Finset.card_bij (fun g _ => eB g) ?_ ?_ ?_
        · intro g hg
          exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hg).2⟩
        · intro g1 _ g2 _ h; exact eB.injective h
        · intro S hS
          refine ⟨eB.symm S, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eB.apply_symm_apply S⟩
          have h1 : eB (eB.symm S) = S := eB.apply_symm_apply S
          change (eB (eB.symm S)).card = r2
          rw [h1]; exact (Finset.mem_powersetCard.1 hS).2
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcfgs_le : (cfgs.card : ℝ) ≤ ((a : ℝ) / l) ^ V * Real.exp (3.1 * l) := by
      have hcard_prod : cfgs.card ≤
          2 ^ s1 * Nat.choose (3 * q) s1 * Nat.choose (3 * q) s2 * Nat.choose (6 * q) t *
          Nat.choose (6 * q) r2 * Nat.choose a l := by
        simp only [cfgs, Finset.card_product, hR2_card, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        have hcs := card_cs_with_counts_le (q := q) s1 s2 t
        nlinarith [Nat.zero_le (Nat.choose (6 * q) r2 * Nat.choose a l)]
      have hlR : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
      have hb1 := two_pow_choose_le_exp (m := 3 * q) (r := s1) haR hlR (by norm_num : (0 : ℝ) < 0.6)
        (by dsimp only [a]; push_cast; linarith)
      have hb2 := pow_choose_le_exp (m := 3 * q) (r := s2) haR hlR (by norm_num : (0 : ℝ) < 0.3)
        (by dsimp only [a]; push_cast; linarith)
      have hb3 := pow_choose_le_exp (m := 6 * q) (r := t) haR hlR (by norm_num : (0 : ℝ) < 0.6)
        (by dsimp only [a]; push_cast; linarith)
      have hb4 := pow_choose_le_exp (m := 6 * q) (r := r2) haR hlR (by norm_num : (0 : ℝ) < 0.6)
        (by dsimp only [a]; push_cast; linarith)
      have hb5 := pow_choose_le_exp (m := a) (r := l) haR hlR zero_lt_one
        (by linarith)
      have hcast : (cfgs.card : ℝ) ≤
          ((2 : ℝ) ^ s1 * (Nat.choose (3 * q) s1 : ℝ)) * (Nat.choose (3 * q) s2 : ℝ) *
          (Nat.choose (6 * q) t : ℝ) * (Nat.choose (6 * q) r2 : ℝ) * (Nat.choose a l : ℝ) := by
        exact_mod_cast hcard_prod
      have hm12 := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      have hm123 := mul_le_mul hm12 hb3 (by positivity) (by positivity)
      have hm1234 := mul_le_mul hm123 hb4 (by positivity) (by positivity)
      have hm12345 := mul_le_mul hm1234 hb5 (by positivity) (by positivity)
      refine hcast.trans (hm12345.trans_eq ?_)
      have hpowV : ((a : ℝ) / l) ^ s1 * ((a : ℝ) / l) ^ s2 * ((a : ℝ) / l) ^ t *
          ((a : ℝ) / l) ^ r2 * ((a : ℝ) / l) ^ l = ((a : ℝ) / l) ^ V := by
        dsimp only [V]; simp only [pow_add]
      have hexp31 : Real.exp (0.6 * l) * Real.exp (0.3 * l) * Real.exp (0.6 * l) *
          Real.exp (0.6 * l) * Real.exp (1 * l) = Real.exp (3.1 * l) := by
        simp only [← Real.exp_add]; congr 1; ring
      calc _ = (((a : ℝ) / l) ^ s1 * ((a : ℝ) / l) ^ s2 * ((a : ℝ) / l) ^ t *
            ((a : ℝ) / l) ^ r2 * ((a : ℝ) / l) ^ l) *
            (Real.exp (0.6 * l) * Real.exp (0.3 * l) * Real.exp (0.6 * l) *
            Real.exp (0.6 * l) * Real.exp (1 * l)) := by ring
        _ = ((a : ℝ) / l) ^ V * Real.exp (3.1 * l) := by rw [hpowV, hexp31]
    -- Combine `hcfgs_le` with `(343/27)^l * (l/a)^e`!
    have h343 : (343 / 27 : ℝ) ≤ Real.exp 2.55 := by
      have h27 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (7.387 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h2]; nlinarith
      have h55 : (1.728 : ℝ) ≤ Real.exp 0.55 := by
        have ht := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.55 by norm_num) 4
        have hsum4 : ∑ i ∈ Finset.range 4, (0.55 : ℝ) ^ i / (i.factorial : ℝ) =
            1 + 0.55 + 0.55 ^ 2 / 2 + 0.55 ^ 3 / 6 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
          simp only [Nat.factorial]
          push_cast; ring
        rw [hsum4] at ht
        linarith
      have hsp : Real.exp (2.55 : ℝ) = Real.exp 2 * Real.exp 0.55 := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp]
      nlinarith
    have heV : max 2 ((l + 1) / 2) ≤ e - V := by
      dsimp only [e, V]; omega
    have hV_le_e : V ≤ e := by dsimp only [e, V]; omega
    have hla_le1 : (l : ℝ) / a ≤ 1 := by
      rw [div_le_one haR]; exact_mod_cast (hLle.trans (Nat.div_le_self _ _))
    have hcancel : ((a : ℝ) / l) ^ V * ((l : ℝ) / a) ^ e = ((l : ℝ) / a) ^ (e - V) := by
      have hlR : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
      have he_eq : e = V + (e - V) := (Nat.add_sub_of_le hV_le_e).symm
      conv_lhs => rhs; rw [he_eq, pow_add]
      rw [← mul_assoc, ← mul_pow]
      have h1 : (a : ℝ) / l * ((l : ℝ) / a) = 1 := by field_simp [haR.ne', hlR.ne']
      rw [h1, one_pow, one_mul]
    calc ((badForParam (l, s1, s2, t, r2)).card : ℝ)
        ≤ (cfgs.card : ℝ) * ((Nat.factorial a : ℝ) ^ 3 *
            ((343 / 27 : ℝ) ^ l * ((l : ℝ) / a) ^ e)) := hcard_bi
      _ ≤ (((a : ℝ) / l) ^ V * Real.exp (3.1 * l)) *
            ((Nat.factorial a : ℝ) ^ 3 * ((Real.exp 2.55) ^ l * ((l : ℝ) / a) ^ e)) := by
          refine mul_le_mul hcfgs_le ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h343 l) (by positivity)
      _ = (Nat.factorial a : ℝ) ^ 3 *
            ((Real.exp (3.1 * l) * Real.exp (2.55 * l)) *
              (((a : ℝ) / l) ^ V * ((l : ℝ) / a) ^ e)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ = (Nat.factorial a : ℝ) ^ 3 *
            (Real.exp (5.65 * l) * ((l : ℝ) / a) ^ (e - V)) := by
          rw [← Real.exp_add, hcancel]; congr 2; congr 1; ring
      _ ≤ (Nat.factorial a : ℝ) ^ 3 *
            (Real.exp (5.65 * l) * ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact pow_le_pow_of_le_one (by positivity) hla_le1 heV
  -- Now sum over `paramSet`, splitting `l < 100` vs `100 ≤ l ≤ a / 200000`!
  have hsum_all :
      ((Finset.univ.filter fun
          tr : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a) =>
        ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin a)),
          L.card ≤ a / 200000 ∧
          1 ≤ (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ∧
          2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
          (∑ c : Fin (3 * q), stPen (cs c)) +
            3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
            3 * L.card + 1 ≤
          2 * ((L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
               (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
               (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)).card : ℝ) ≤
      (Nat.factorial a : ℝ) ^ 3 *
        ∑ l ∈ Finset.Icc 2 (a / 200000),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) := by
    refine le_trans (show _ ≤ ∑ p ∈ paramSet, ((badForParam p).card : ℝ) from by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le) ?_
    rw [Finset.mul_sum]
    let box (l : ℕ) :=
      (Finset.range (3 * l + 1)) ×ˢ (Finset.range (3 * l + 1)) ×ˢ
        (Finset.range (3 * l + 1)) ×ˢ (Finset.range (3 * l + 1))
    let fiber (l : ℕ) :=
      ((box l).filter fun p =>
        1 ≤ p.1 + p.2.1 ∧ 2 * p.1 + 3 * p.2.1 + 3 * p.2.2.1 + 3 * p.2.2.2 < 3 * l).map
        ⟨fun p => (l, p.1, p.2.1, p.2.2.1, p.2.2.2), fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl, rfl, rfl⟩; rfl⟩
    have h2 : ∑ p ∈ paramSet, ((badForParam p).card : ℝ) ≤
        ∑ l ∈ Finset.Icc 2 (a / 200000), ∑ p ∈ fiber l, ((badForParam p).card : ℝ) := by
      refine (Finset.sum_biUnion fun l1 _ l2 _ hne =>
        Finset.disjoint_left.2 fun p hp1 hp2 => ?_).le
      rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hp2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
    refine h2.trans (Finset.sum_le_sum fun l hl => ?_)
    obtain ⟨hl2, hlU⟩ := Finset.mem_Icc.1 hl
    have h3 : ∑ p ∈ fiber l, ((badForParam p).card : ℝ) ≤
        ∑ _p ∈ fiber l, (Nat.factorial a : ℝ) ^ 3 *
          (Real.exp (5.65 * l) * ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_map.1 hp with ⟨⟨s1, s2, t, r2⟩, hmem, rfl⟩
      obtain ⟨hs12, hlt3l⟩ := (Finset.mem_filter.1 hmem).2
      exact hper_param l s1 s2 t r2 hl2 hlU hs12 hlt3l
    refine h3.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((fiber l).card : ℝ) ≤ ((3 * l + 1 : ℕ) : ℝ) ^ 4 := by
      dsimp only [fiber]
      rw [Finset.card_map]
      have hnat := Finset.card_filter_le (box l)
        (fun p => 1 ≤ p.1 + p.2.1 ∧ 2 * p.1 + 3 * p.2.1 + 3 * p.2.2.1 + 3 * p.2.2.2 < 3 * l)
      simp only [box, Finset.card_product, Finset.card_range] at hnat
      have hpow : (3 * l + 1) * ((3 * l + 1) * ((3 * l + 1) * (3 * l + 1))) = (3 * l + 1) ^ 4 := by
        ring
      rw [hpow] at hnat
      exact_mod_cast hnat
    calc _ ≤ ((3 * l + 1 : ℕ) : ℝ) ^ 4 *
              ((Nat.factorial a : ℝ) ^ 3 *
                (Real.exp (5.65 * l) * ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = _ := by ring
  -- Bound the sum over `l ∈ Icc 2 (a / 200000)` by `< 1 / 1000`!
  have hsum_lt :
      ∑ l ∈ Finset.Icc 2 (a / 200000),
        ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
          ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) < 1 / 1000 := by
    have hsplit_l :
        ∑ l ∈ Finset.Icc 2 (a / 200000),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) =
        (∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => l < 100),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))) +
        (∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => ¬ l < 100),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_l]
    -- Part A: `l < 100`
    have hpartA :
        ∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => l < 100),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) < 1 / 2000 := by
      have htermA : ∀ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => l < 100),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) ≤
          (300 : ℝ) ^ 4 * Real.exp (5.7 * 100) * (100 : ℝ) ^ 2 / (a : ℝ) ^ 2 := by
        intro l hl
        obtain ⟨hlIcc, hl100⟩ := Finset.mem_filter.1 hl
        obtain ⟨hl2, hlU⟩ := Finset.mem_Icc.1 hlIcc
        have h3l : ((3 * l + 1 : ℕ) : ℝ) ≤ 300 := by exact_mod_cast (by omega : 3 * l + 1 ≤ 300)
        have hexp : Real.exp (5.65 * l) ≤ Real.exp (5.7 * 100) :=
          Real.exp_le_exp.2 (by
            have : (l : ℝ) ≤ 100 := by exact_mod_cast hl100.le
            linarith)
        have hla1 : (l : ℝ) / a ≤ 1 := by
          rw [div_le_one haR]; exact_mod_cast (hlU.trans (Nat.div_le_self _ _))
        have hpow2 : ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) ≤ (100 : ℝ) ^ 2 / (a : ℝ) ^ 2 := by
          calc ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))
              ≤ ((l : ℝ) / a) ^ 2 := pow_le_pow_of_le_one (by positivity) hla1 (le_max_left _ _)
            _ = (l : ℝ) ^ 2 / (a : ℝ) ^ 2 := div_pow _ _ 2
            _ ≤ (100 : ℝ) ^ 2 / (a : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl100.le) 2)
                  (by positivity)
        have h12 := mul_le_mul (pow_le_pow_left₀ (by positivity) h3l 4) hexp
          (by positivity) (by positivity)
        have h123 := mul_le_mul h12 hpow2 (by positivity) (by positivity)
        simpa [mul_div_assoc] using h123
      have hcardA : (((Finset.Icc 2 (a / 200000)).filter (fun l => l < 100)).card : ℝ) ≤ 100 := by
        have hsubA : (Finset.Icc 2 (a / 200000)).filter (fun l => l < 100) ⊆ Finset.range 100 :=
          fun l hl => Finset.mem_range.2 (Finset.mem_filter.1 hl).2
        exact_mod_cast (Finset.card_le_card hsubA).trans (by simp)
      have ha_big : Real.sqrt (2000 * C_fin) < (a : ℝ) := by
        have hq_ge : (Nat.ceil (Real.sqrt (2000 * C_fin)) + 1 : ℕ) ≤ q :=
          (le_max_right _ _).trans hq
        have h1 : Real.sqrt (2000 * C_fin) ≤ Nat.ceil (Real.sqrt (2000 * C_fin)) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.sqrt (2000 * C_fin)) : ℝ) + 1 ≤ q := by exact_mod_cast hq_ge
        have h3 : (q : ℝ) ≤ a := by dsimp only [a]; push_cast; linarith
        linarith
      have ha2 : 2000 * C_fin < (a : ℝ) ^ 2 := by
        have hsq := Real.sq_sqrt (show 0 ≤ 2000 * C_fin by positivity)
        nlinarith [Real.sqrt_nonneg (2000 * C_fin)]
      calc ∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => l < 100), _
          ≤ ∑ _l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => l < 100),
              (300 : ℝ) ^ 4 * Real.exp (5.7 * 100) * (100 : ℝ) ^ 2 / (a : ℝ) ^ 2 :=
            Finset.sum_le_sum htermA
        _ = (((Finset.Icc 2 (a / 200000)).filter (fun l => l < 100)).card : ℝ) *
              ((300 : ℝ) ^ 4 * Real.exp (5.7 * 100) * (100 : ℝ) ^ 2 / (a : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 100 * ((300 : ℝ) ^ 4 * Real.exp (5.7 * 100) * (100 : ℝ) ^ 2 / (a : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcardA (by positivity)
        _ = C_fin / (a : ℝ) ^ 2 := by dsimp only [C_fin]; ring
        _ < 1 / 2000 := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
    -- Part B: `100 ≤ l ≤ a / 200000`.
    -- For every `l ≥ 100`, `(3*l+1)^4 ≤ exp(0.28 * l)` and
    -- `(l / a)^((l+1)/2) ≤ (1 / 200000)^(l / 2) ≤ exp(-6.1 * l)` (since `exp(12.2) < 200000`),
    -- so each term is `≤ exp(-0.17 * l) ≤ (9/10)^l`, whose tail sum from `l = 100` is `< 1/2000`.
    have hpartB :
        ∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => ¬ l < 100),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) < 1 / 2000 := by
      have hexp122 : Real.exp (12.2 : ℝ) < 200000 := by
        have he1 : Real.exp 1 < 27183 / 10000 :=
          Real.exp_one_lt_d9.trans (by norm_num)
        have hsplit : Real.exp (12.2 : ℝ) = Real.exp (12 : ℝ) * Real.exp (0.2 : ℝ) := by
          rw [← Real.exp_add]; congr 1; ring
        have h12' : Real.exp (12 : ℝ) < 162800 := by
          have heq : Real.exp (12 : ℝ) = Real.exp 1 ^ 12 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [heq]
          have hp3 : (27183 / 10000 : ℝ) ^ 3 < 20086 / 1000 := by norm_num
          have hp6 : (27183 / 10000 : ℝ) ^ 6 < 40345 / 100 := by
            calc (27183 / 10000 : ℝ) ^ 6 = ((27183 / 10000 : ℝ) ^ 3) ^ 2 := by ring
              _ < (20086 / 1000 : ℝ) ^ 2 := pow_lt_pow_left₀ hp3 (by positivity) (by norm_num)
              _ < 40345 / 100 := by norm_num
          have hpow : (27183 / 10000 : ℝ) ^ 12 < 162800 := by
            calc (27183 / 10000 : ℝ) ^ 12 = ((27183 / 10000 : ℝ) ^ 6) ^ 2 := by ring
              _ < (40345 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hp6 (by positivity) (by norm_num)
              _ < 162800 := by norm_num
          exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans hpow
        have h005 : Real.exp (0.05 : ℝ) ≤ 20 / 19 := by
          have h := Real.add_one_le_exp (-0.05 : ℝ)
          have hmul : Real.exp (0.05 : ℝ) * Real.exp (-0.05 : ℝ) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (0.05 : ℝ)]
        have h02'' : Real.exp (0.2 : ℝ) ≤ (20 / 19 : ℝ) ^ 4 := by
          have h4 : Real.exp (0.2 : ℝ) = Real.exp (0.05 : ℝ) ^ 4 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [h4]; exact pow_le_pow_left₀ (Real.exp_pos _).le h005 4
        rw [hsplit]
        nlinarith [Real.exp_pos (12 : ℝ),
          show (162800 : ℝ) * (20 / 19 : ℝ) ^ 4 < 200000 by norm_num]
      have htermB : ∀ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => ¬ l < 100),
          ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
            ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) ≤ (9 / 10 : ℝ) ^ l := by
        intro l hl
        obtain ⟨hlIcc, hl100⟩ := Finset.mem_filter.1 hl
        have hl100' : 100 ≤ l := Nat.le_of_not_lt hl100
        obtain ⟨_, hlU⟩ := Finset.mem_Icc.1 hlIcc
        -- `exp(0.07 * l) = exp(7) * exp(0.07 * (l - 100)) ≥ 500 * (1 + 0.07 * (l - 100)) ≥ 4 * l`.
        have hpoly : ((3 * l + 1 : ℕ) : ℝ) ^ 4 ≤ Real.exp (0.28 * l) := by
          have hlR : (100 : ℝ) ≤ l := by exact_mod_cast hl100'
          have h4l : ((3 * l + 1 : ℕ) : ℝ) ≤ 4 * l := by push_cast; linarith
          have hexp7 : (500 : ℝ) ≤ Real.exp 7 := by
            have h1 : (27 / 10 : ℝ) < Real.exp 1 :=
              (by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
            have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [h7]
            have : (500 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 := by norm_num
            exact this.trans (pow_le_pow_left₀ (by norm_num) h1.le 7)
          have hlin : 4 * (l : ℝ) ≤ Real.exp (0.07 * l) := by
            have hsp : Real.exp (0.07 * l) = Real.exp 7 * Real.exp (0.07 * (l - 100)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsp]
            have h1 := Real.add_one_le_exp (0.07 * ((l : ℝ) - 100))
            nlinarith
          calc ((3 * l + 1 : ℕ) : ℝ) ^ 4 ≤ (4 * (l : ℝ)) ^ 4 :=
                pow_le_pow_left₀ (by positivity) h4l 4
            _ ≤ (Real.exp (0.07 * l)) ^ 4 := pow_le_pow_left₀ (by positivity) hlin 4
            _ = Real.exp (0.28 * l) := by rw [← Real.exp_nat_mul]; congr 1; ring
        -- Bound `(l / a)^(max 2 ((l+1)/2)) ≤ (1 / 200000)^((l+1)/2) ≤ exp(-6.1 * l)`.
        have hla_le : (l : ℝ) / a ≤ 1 / 200000 := by
          rw [div_le_div_iff₀ haR (by norm_num)]
          have : l * 200000 ≤ a := by
            have := Nat.mul_le_mul_right 200000 hlU
            exact this.trans (Nat.div_mul_le_self a 200000)
          exact_mod_cast (by linarith : l * 200000 ≤ 1 * a)
        have hpow_le : ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2)) ≤ Real.exp (-6.1 * l) := by
          have hexp_inv : (1 / 200000 : ℝ) ≤ Real.exp (-12.2 : ℝ) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) hexp122.le
          have hm : (l + 1) / 2 ≤ max 2 ((l + 1) / 2) := le_max_right _ _
          have hhalf : (l : ℝ) / 2 ≤ (((l + 1) / 2 : ℕ) : ℝ) := by
            have : l ≤ 2 * ((l + 1) / 2) := by omega
            have h' : (l : ℝ) ≤ 2 * (((l + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          calc ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))
              ≤ (1 / 200000 : ℝ) ^ (max 2 ((l + 1) / 2)) :=
                pow_le_pow_left₀ (by positivity) hla_le _
            _ ≤ (1 / 200000 : ℝ) ^ ((l + 1) / 2) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
            _ ≤ (Real.exp (-12.2 : ℝ)) ^ ((l + 1) / 2) :=
                pow_le_pow_left₀ (by norm_num) hexp_inv _
            _ = Real.exp (-12.2 * (((l + 1) / 2 : ℕ) : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-6.1 * l) := Real.exp_le_exp.2 (by linarith)
        -- Combine: `exp(0.28 * l) * exp(5.65 * l) * exp(-6.1 * l) = exp(-0.17 * l) ≤ (9/10)^l`!
        have he17 : Real.exp (-0.17 : ℝ) ≤ 9 / 10 := by
          have h := Real.add_one_le_exp (0.17 : ℝ)
          have hmul : Real.exp (-0.17 : ℝ) * Real.exp (0.17 : ℝ) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-0.17 : ℝ)]
        calc ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
              ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))
            ≤ Real.exp (0.28 * l) * Real.exp (5.65 * l) * Real.exp (-6.1 * l) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity)) hpow_le
                (by positivity) (by positivity)
          _ = Real.exp (-0.17 * l) := by simp only [← Real.exp_add]; congr 1; ring
          _ = (Real.exp (-0.17 : ℝ)) ^ l := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (9 / 10 : ℝ) ^ l := pow_le_pow_left₀ (Real.exp_pos _).le he17 l
      -- Geometric sum bound: `∑_{l ≥ 100} (9/10)^l ≤ 10 * (9/10)^100 < 1/2000`!
      have hgeom :
          ∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => ¬ l < 100), (9 / 10 : ℝ) ^ l ≤
          10 * (9 / 10 : ℝ) ^ 100 := by
        let N := a / 200000 + 1
        have hsubN : (Finset.Icc 2 (a / 200000)).filter (fun l => ¬ l < 100) ⊆
            (Finset.range N).image (fun j => j + 100) := by
          intro l hl
          obtain ⟨hlIcc, hl100⟩ := Finset.mem_filter.1 hl
          have hl100' : 100 ≤ l := Nat.le_of_not_lt hl100
          have hlU := (Finset.mem_Icc.1 hlIcc).2
          exact Finset.mem_image.2 ⟨l - 100, Finset.mem_range.2 (by omega), by omega⟩
        calc ∑ l ∈ (Finset.Icc 2 (a / 200000)).filter (fun l => ¬ l < 100), (9 / 10 : ℝ) ^ l
            ≤ ∑ l ∈ (Finset.range N).image (fun j => j + 100), (9 / 10 : ℝ) ^ l :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ => by positivity
          _ = ∑ j ∈ Finset.range N, (9 / 10 : ℝ) ^ (j + 100) :=
              Finset.sum_image fun _ _ _ _ h => by omega
          _ = (9 / 10 : ℝ) ^ 100 * ∑ j ∈ Finset.range N, (9 / 10 : ℝ) ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
          _ ≤ (9 / 10 : ℝ) ^ 100 * 10 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
              have hnonneg : 0 ≤ (9 / 10 : ℝ) ^ N := by positivity
              rw [div_le_iff_of_neg (by norm_num : (9 / 10 : ℝ) - 1 < 0)]
              linarith
          _ = 10 * (9 / 10 : ℝ) ^ 100 := by ring
      have h910 : 10 * (9 / 10 : ℝ) ^ 100 < 1 / 2000 := by
        have h5 : (9 / 10 : ℝ) ^ 5 < 6 / 10 := by norm_num
        have h10 : (9 / 10 : ℝ) ^ 10 < 36 / 100 := by
          calc (9 / 10 : ℝ) ^ 10 = ((9 / 10 : ℝ) ^ 5) ^ 2 := by ring
            _ < (6 / 10 : ℝ) ^ 2 := pow_lt_pow_left₀ h5 (by positivity) (by norm_num)
            _ = 36 / 100 := by norm_num
        have h100 : (9 / 10 : ℝ) ^ 100 < (36 / 100 : ℝ) ^ 10 := by
          rw [show (9 / 10 : ℝ) ^ 100 = ((9 / 10 : ℝ) ^ 10) ^ 10 by rw [← pow_mul]]
          exact pow_lt_pow_left₀ h10 (by positivity) (by norm_num)
        have h36_5 : (36 / 100 : ℝ) ^ 5 < 1 / 150 := by norm_num
        have h36 : (36 / 100 : ℝ) ^ 10 < 1 / 20000 := by
          calc (36 / 100 : ℝ) ^ 10 = ((36 / 100 : ℝ) ^ 5) ^ 2 := by ring
            _ < (1 / 150 : ℝ) ^ 2 := pow_lt_pow_left₀ h36_5 (by positivity) (by norm_num)
            _ < 1 / 20000 := by norm_num
        linarith
      exact (Finset.sum_le_sum htermB).trans_lt (hgeom.trans_lt h910)
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial a : ℝ) ^ 3 := by positivity
  refine (le_of_eq (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_))).trans_lt
    (hsum_all.trans_lt ?_)
  · ext tr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
  · calc (Nat.factorial a : ℝ) ^ 3 *
          ∑ l ∈ Finset.Icc 2 (a / 200000),
            ((3 * l + 1 : ℕ) : ℝ) ^ 4 * Real.exp (5.65 * l) *
              ((l : ℝ) / a) ^ (max 2 ((l + 1) / 2))
        < (Nat.factorial a : ℝ) ^ 3 * (1 / 1000) := mul_lt_mul_of_pos_left hsum_lt hfac_pos
      _ = (Nat.factorial a : ℝ) ^ 3 / 1000 := by ring

end UnionBounds

end Papers.arxiv_2602_14915
