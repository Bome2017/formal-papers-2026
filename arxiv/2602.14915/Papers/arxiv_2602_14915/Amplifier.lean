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


public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_14915.Ising
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_14915.AmplifierCert
import Papers.arxiv_2602_14915.AmplifierModel
import Papers.arxiv_2602_14915.AmplifierSmall
import Papers.arxiv_2602_14915.Combinatorics

/-!
# Existence of bipartite `(2, 3)`-amplifiers with `12 k` edges

This module proves the large-set union bound `card_bad_large_lt` (via the interval certificate
`exists_large_tilt_bound`) and combines it with `card_validAmpTriples_ge` and `card_bad_small_lt`
to establish `exists_bipartite_amplifier`.
-/

public section

namespace Papers.arxiv_2602_14915

/-- Triples `(π₁, π₂, π₃)` admitting a violating configuration with `|L| = l`. -/
private noncomputable def badForLSet (q l : ℕ) :
    Finset (Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q))) :=
  Finset.univ.filter fun tr =>
    ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q))),
      L.card = l ∧
      2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
      (∑ c : Fin (3 * q), stPen (cs c)) +
        3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
        3 * l ≤
      2 * ((L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
           (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
           (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)

/-- Per-size large-set union bound for a fixed `l ∈ Ioc ((10 * q) / 200000) (10 * q)`. -/
private theorem card_badForL_le {q l : ℕ} (hq : 1 ≤ q)
    (hl : l ∈ Finset.Ioc ((10 * q) / 200000) (10 * q)) :
    ((badForLSet q l).card : ℝ) ≤
      (Nat.factorial (10 * q) : ℝ) ^ 3 *
        (((10 * q + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-((10 * q : ℕ) : ℝ) / 2000000)) := by
    classical
    set a := 10 * q
    have ha : 0 < a := by omega
    have haR : (0 : ℝ) < a := Nat.cast_pos.2 ha
    let badForL : ℕ →
        Finset (Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) := badForLSet q
    obtain ⟨hl_gt, hl_le⟩ := Finset.mem_Ioc.1 hl
    set y : ℝ := (l : ℝ) / a
    have hy0 : (1 / 200000 : ℝ) ≤ y := by
      dsimp only [y]
      rw [div_le_div_iff₀ (by norm_num) haR]
      have : a < 200000 * l := by
        have h1 := Nat.div_add_mod a 200000
        have h2 := Nat.mod_lt a (by norm_num : 0 < 200000)
        omega
      exact_mod_cast (by omega : 1 * a ≤ l * 200000)
    have hy1 : y ≤ 1 := by dsimp only [y]; rw [div_le_one haR]; exact_mod_cast hl_le
    obtain ⟨θ, β, γ, hθ1, hβ0, hγ0, hγ1, hcert⟩ := exists_large_tilt_bound hy0 hy1
    have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ1
    -- Define the uniform upper bound `M_max` on `β^{-m} * E[θ^{2 e(l, m)}]` over `0 ≤ m ≤ a`.
    let wC : Fin 7 → ℝ := fun st =>
      (if stInC st then γ else 1) * θ ^ (-(stPen st : ℤ)) * β ^ (stHR st)
    let WC : ℝ := (1 + β ^ 2 / θ ^ 3) ^ 2 + γ * (2 * β ^ 2 / θ ^ 2 + β ^ 4 / θ ^ 3)
    let WR2 : ℝ := 1 + β ^ 3 / θ ^ 3
    have hWC_sum : ∑ st : Fin 7, wC st = WC := by
      rw [Fin.sum_univ_seven]
      have h0 : wC 0 = 1 := by
        change (if false then γ else 1) * θ ^ (-(0 : ℤ)) * β ^ 0 = 1; simp
      have h1 : wC 1 = β ^ 2 / θ ^ 3 := by
        change (if false then γ else 1) * θ ^ (-(3 : ℤ)) * β ^ 2 = β ^ 2 / θ ^ 3
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zpow_neg,
          show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
        ring
      have h2 : wC 2 = β ^ 2 / θ ^ 3 := by
        change (if false then γ else 1) * θ ^ (-(3 : ℤ)) * β ^ 2 = β ^ 2 / θ ^ 3
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zpow_neg,
          show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
        ring
      have h3 : wC 3 = β ^ 4 / θ ^ 6 := by
        change (if false then γ else 1) * θ ^ (-(6 : ℤ)) * β ^ 4 = β ^ 4 / θ ^ 6
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zpow_neg,
          show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast]
        ring
      have h4 : wC 4 = γ * β ^ 2 / θ ^ 2 := by
        change (if true then γ else 1) * θ ^ (-(2 : ℤ)) * β ^ 2 = γ * β ^ 2 / θ ^ 2
        simp only [↓reduceIte, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        ring
      have h5 : wC 5 = γ * β ^ 2 / θ ^ 2 := by
        change (if true then γ else 1) * θ ^ (-(2 : ℤ)) * β ^ 2 = γ * β ^ 2 / θ ^ 2
        simp only [↓reduceIte, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        ring
      have h6 : wC 6 = γ * β ^ 4 / θ ^ 3 := by
        change (if true then γ else 1) * θ ^ (-(3 : ℤ)) * β ^ 4 = γ * β ^ 4 / θ ^ 3
        simp only [↓reduceIte, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
        ring
      rw [h0, h1, h2, h3, h4, h5, h6]
      dsimp only [WC]
      field_simp [hθ0.ne']
      ring
    have hWC_pos : 0 < WC := by dsimp only [WC]; positivity
    have hWR2_pos : 0 < WR2 := by dsimp only [WR2]; positivity
    -- Bound the tilt-weighted sum over all `(cs, sR2)` (with `2 * cCnt ≤ 3 * q`) and `|L| = l`.
    let Rcfgs :=
      (Finset.univ.filter fun cs : Fin (3 * q) → Fin 7 =>
        2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q) ×ˢ
      (Finset.univ : Finset (Fin (6 * q) → Bool))
    -- For every `(cs, sR2) ∈ Rcfgs` and `L ∈ univ.powersetCard l`, if `tr` is bad, then
    -- `1 ≤ γ^{cCnt - (3*q)/2} * θ^{2*(e1+e2+e3) - pen - 3*r2 - 3*l}`
    --   `= γ^{-(3*q)/2} * θ^{-3*l} * (γ^{cCnt} * θ^{-pen - 3*r2} * β^{m1+m2+m3})`
    --     `* ∏_j (β^{-m_j} * θ^{2*e_j})`.
    -- We bound `(badForL l).card` by summing the RHS over all `tr`, `(cs, sR2)`, `L`.
    let M : ℝ := ((a + 1 : ℕ) : ℝ) *
      Real.exp (-(a : ℝ) / 6000000 - (a : ℝ) / 3 *
        (binEnt y - 3 * y * Real.log θ +
          (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2)))
    -- Show that for EVERY `L` of card `l` and EVERY `R : Finset (Fin a)`:
    -- `β^{-R.card} * ∑ π, θ^{2 * |π(L) ∩ R|} ≤ a! * M`!
    have hM_bound : ∀ (L R : Finset (Fin a)), L.card = l →
        β ^ (-(R.card : ℤ)) *
          (∑ π : Equiv.Perm (Fin a), θ ^ (2 * (L.filter fun u => π u ∈ R).card) : ℝ) ≤
        (Nat.factorial a : ℝ) * M := by
      intro L R hLcard
      have hRa : R.card ≤ a := by simpa using Finset.card_le_univ R
      set z : ℝ := (R.card : ℝ) / a
      have hz0 : 0 ≤ z := by positivity
      have hz1 : z ≤ 1 := by dsimp only [z]; rw [div_le_one haR]; exact_mod_cast hRa
      obtain ⟨x, hx0, hce⟩ := hcert z hz0 hz1
      have htilt := perm_sum_pow_le_tilt L R hθ0.le hx0
      have hch_lo := exp_binEnt_le_choose ha hRa
      have hch_pos : (0 : ℝ) < (Nat.choose a R.card : ℝ) :=
        Nat.cast_pos.2 (Nat.choose_pos hRa)
      -- Convert `(1 + θ² x)^l * (1 + x)^(a - l) / (β^m * x^m * C(a, m))` to `exp` form!
      have hexp_form :
          β ^ (-(R.card : ℤ)) *
            ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) / (x ^ R.card * (Nat.choose a R.card : ℝ))) ≤
          ((a + 1 : ℕ) : ℝ) *
            Real.exp ((a : ℝ) * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
              z * Real.log (β * x) - binEnt z)) := by
        have hinv_ch : (1 : ℝ) / (Nat.choose a R.card : ℝ) ≤
            ((a + 1 : ℕ) : ℝ) * Real.exp (-(a : ℝ) * binEnt z) := by
          rw [div_le_iff₀ hch_pos]
          have h1 : (1 : ℝ) = Real.exp ((a : ℝ) * binEnt z) * Real.exp (-(a : ℝ) * binEnt z) := by
            rw [← Real.exp_add]; simp
          have hch_lo' : Real.exp ((a : ℝ) * binEnt z) ≤
              ((a + 1 : ℕ) : ℝ) * (Nat.choose a R.card : ℝ) := by
            dsimp only [z]; push_cast; exact hch_lo
          rw [h1]
          have hmul := mul_le_mul_of_nonneg_right hch_lo' (Real.exp_pos (-(a : ℝ) * binEnt z)).le
          linarith [show ((a + 1 : ℕ) : ℝ) * Real.exp (-(a : ℝ) * binEnt z) *
              (Nat.choose a R.card : ℝ) =
              ((a + 1 : ℕ) : ℝ) * (Nat.choose a R.card : ℝ) *
              Real.exp (-(a : ℝ) * binEnt z) by ring]
        have hl_eq : (l : ℝ) = (a : ℝ) * y := by
          dsimp only [y]; rw [mul_div_cancel₀ _ haR.ne']
        have hal_eq : ((a - l : ℕ) : ℝ) = (a : ℝ) * (1 - y) := by
          rw [Nat.cast_sub hl_le, mul_sub, mul_one, ← hl_eq]
        have hm_eq : (R.card : ℝ) = (a : ℝ) * z := by
          dsimp only [z]; rw [mul_div_cancel₀ _ haR.ne']
        have hpow_eq :
            β ^ (-(R.card : ℤ)) * ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) / x ^ R.card) =
            Real.exp ((a : ℝ) * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
              z * Real.log (β * x))) := by
          have hposL : 0 < (1 + θ ^ 2 * x) ^ l := by positivity
          have hposR : 0 < (1 + x) ^ (a - l) := by positivity
          have hposB : 0 < β ^ R.card := by positivity
          have hposX : 0 < x ^ R.card := by positivity
          rw [zpow_neg, zpow_natCast]
          have hrew : (β ^ R.card)⁻¹ * ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) / x ^ R.card) =
              ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l)) / (β * x) ^ R.card := by
            rw [mul_pow]; field_simp [hposB.ne', hposX.ne']
          rw [hrew, ← Real.exp_log (by positivity :
            0 < ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l)) / (β * x) ^ R.card)]
          congr 1
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul hposL.ne' hposR.ne',
            Real.log_pow, Real.log_pow, Real.log_pow, hl_eq, hal_eq, hm_eq]
          ring
        calc β ^ (-(R.card : ℤ)) *
              ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) / (x ^ R.card * (Nat.choose a R.card : ℝ)))
            = (β ^ (-(R.card : ℤ)) * ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) / x ^ R.card)) *
                (1 / (Nat.choose a R.card : ℝ)) := by ring
          _ ≤ Real.exp ((a : ℝ) * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
                z * Real.log (β * x))) *
              (((a + 1 : ℕ) : ℝ) * Real.exp (-(a : ℝ) * binEnt z)) := by
              rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hinv_ch (by positivity)
          _ = ((a + 1 : ℕ) : ℝ) *
              Real.exp ((a : ℝ) * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
                z * Real.log (β * x) - binEnt z)) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hce_exp :
          (a : ℝ) * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
            z * Real.log (β * x) - binEnt z) ≤
          -(a : ℝ) / 6000000 - (a : ℝ) / 3 *
            (binEnt y - 3 * y * Real.log θ +
              (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2)) := by
        rw [ampTiltExponent_eq] at hce
        have hce' : 3 * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
            z * Real.log (β * x) - binEnt z) ≤
            -(1 / 2000000 : ℝ) - (binEnt y - 3 * y * Real.log θ +
              (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2)) := by
          dsimp only [WC, WR2]; linarith
        nlinarith
      calc β ^ (-(R.card : ℤ)) *
            (∑ π : Equiv.Perm (Fin a), θ ^ (2 * (L.filter fun u => π u ∈ R).card) : ℝ)
          ≤ β ^ (-(R.card : ℤ)) * ((Nat.factorial a : ℝ) *
              ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) /
                (x ^ R.card * (Nat.choose a R.card : ℝ)))) := by
            rw [← hLcard]
            exact mul_le_mul_of_nonneg_left htilt (by positivity)
        _ = (Nat.factorial a : ℝ) * (β ^ (-(R.card : ℤ)) *
              ((1 + θ ^ 2 * x) ^ l * (1 + x) ^ (a - l) /
                (x ^ R.card * (Nat.choose a R.card : ℝ)))) := by ring
        _ ≤ (Nat.factorial a : ℝ) * (((a + 1 : ℕ) : ℝ) *
              Real.exp ((a : ℝ) * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
                z * Real.log (β * x) - binEnt z))) :=
            mul_le_mul_of_nonneg_left hexp_form (by positivity)
        _ ≤ (Nat.factorial a : ℝ) * M := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hce_exp) (by positivity)
    -- Now Markov + generating-function sum over `tr ∈ badForL l`!
    -- For every `tr ∈ badForL l`, there exists `(cs, sR2) ∈ Rcfgs` and `L ∈ univ.powersetCard l`
    -- with `1 ≤ γ^cCnt * γ^{-(3q)/2} * θ^{2(e1+e2+e3) - pen - 3*r2 - 3*l}`!
    have hmarkovL :
        ((badForL l).card : ℝ) ≤
        Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
          ∑ L ∈ (Finset.univ.powersetCard l : Finset (Finset (Fin a))),
            ∑ p ∈ Rcfgs,
              ((∏ c : Fin (3 * q), wC (p.1 c)) *
               (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) *
              ((β ^ (-((colorSet (colorMap1 q) p.1 p.2).card : ℤ)) *
                  ∑ π₁ : Equiv.Perm (Fin a),
                    θ ^ (2 * (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) p.1 p.2).card)) *
               (β ^ (-((colorSet (colorMap2 q) p.1 p.2).card : ℤ)) *
                  ∑ π₂ : Equiv.Perm (Fin a),
                    θ ^ (2 * (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) p.1 p.2).card)) *
               (β ^ (-((colorSet (colorMap3 q) p.1 p.2).card : ℤ)) *
                  ∑ π₃ : Equiv.Perm (Fin a),
                    θ ^ (2 * (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) p.1 p.2).card))) := by
      -- For a single `tr`, `(if tr ∈ badForL l then 1 else 0)` is bounded by the sum over `(L, p)`
      -- of the single-triple tilt weight!
      have hsingle : ∀ tr ∈ badForL l, (1 : ℝ) ≤
          ∑ L ∈ (Finset.univ.powersetCard l : Finset (Finset (Fin a))),
            ∑ p ∈ Rcfgs,
              Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
              ((∏ c : Fin (3 * q), wC (p.1 c)) *
               (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) *
              (β ^ (-((colorSet (colorMap1 q) p.1 p.2).card : ℤ)) *
                  θ ^ (2 * (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) p.1 p.2).card) *
               (β ^ (-((colorSet (colorMap2 q) p.1 p.2).card : ℤ)) *
                  θ ^ (2 * (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) p.1 p.2).card)) *
               (β ^ (-((colorSet (colorMap3 q) p.1 p.2).card : ℤ)) *
                  θ ^ (2 *
                    (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) p.1 p.2).card))) := by
        intro tr htr
        rcases (Finset.mem_filter.1 htr).2 with ⟨cs, sR2, L, hLcard, hc_le, hineq⟩
        have hLmem : L ∈ (Finset.univ.powersetCard l : Finset (Finset (Fin a))) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hLcard⟩
        have hpmem : (cs, sR2) ∈ Rcfgs :=
          Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc_le⟩, Finset.mem_univ _⟩
        have hterm_ge : (1 : ℝ) ≤
            Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
            ((∏ c : Fin (3 * q), wC (cs c)) *
             (∏ r : Fin (6 * q), if sR2 r then β ^ 3 / θ ^ 3 else 1)) *
            (β ^ (-((colorSet (colorMap1 q) cs sR2).card : ℤ)) *
                θ ^ (2 * (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card) *
             (β ^ (-((colorSet (colorMap2 q) cs sR2).card : ℤ)) *
                θ ^ (2 * (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card)) *
             (β ^ (-((colorSet (colorMap3 q) cs sR2).card : ℤ)) *
                θ ^ (2 * (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card))) := by
          -- Collapse the products over `c` and `r`!
          set cCnt := ∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0
          set penSum := ∑ c : Fin (3 * q), stPen (cs c)
          set hrSum := ∑ c : Fin (3 * q), stHR (cs c)
          set r2Cnt := (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card
          have hprodC : ∏ c : Fin (3 * q), wC (cs c) =
              γ ^ cCnt * θ ^ (-(penSum : ℤ)) * β ^ hrSum := by
            simp only [wC, Finset.prod_mul_distrib]
            have h1 : ∏ c : Fin (3 * q), (if stInC (cs c) then γ else 1) = γ ^ cCnt := by
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
              congr 1; dsimp only [cCnt]; rw [Finset.card_filter]
            have h2 : ∏ c : Fin (3 * q), θ ^ (-(stPen (cs c) : ℤ)) = θ ^ (-(penSum : ℤ)) := by
              simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib,
                Finset.prod_pow_eq_pow_sum]
              rfl
            have h3 : ∏ c : Fin (3 * q), β ^ (stHR (cs c)) = β ^ hrSum := by
              rw [← Finset.prod_pow_eq_pow_sum]
            rw [h1, h2, h3]
          have hprodR2 : (∏ r : Fin (6 * q), if sR2 r then β ^ 3 / θ ^ 3 else 1) =
              β ^ (3 * r2Cnt) * θ ^ (-(3 * r2Cnt : ℤ)) := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            have hc : (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card = r2Cnt := rfl
            rw [hc, div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, zpow_neg,
              show (3 * (r2Cnt : ℤ)) = ((3 * r2Cnt : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
          rw [hprodC, hprodR2]
          -- Cancel all powers of `β` using `card_colorSet_sum`!
          have hβ_cancel :
              β ^ hrSum * β ^ (3 * r2Cnt) *
              (β ^ (-((colorSet (colorMap1 q) cs sR2).card : ℤ)) *
               β ^ (-((colorSet (colorMap2 q) cs sR2).card : ℤ)) *
               β ^ (-((colorSet (colorMap3 q) cs sR2).card : ℤ))) = 1 := by
            have htot := card_colorSet_sum cs sR2
            rw [← pow_add, ← zpow_natCast, ← zpow_add₀ hβ0.ne', ← zpow_add₀ hβ0.ne',
              ← zpow_add₀ hβ0.ne']
            have hexp0 : ((hrSum + 3 * r2Cnt : ℕ) : ℤ) +
                (-((colorSet (colorMap1 q) cs sR2).card : ℤ) +
                 -((colorSet (colorMap2 q) cs sR2).card : ℤ) +
                 -((colorSet (colorMap3 q) cs sR2).card : ℤ)) = 0 := by
              dsimp only [hrSum, r2Cnt]; omega
            rw [show ((hrSum + 3 * r2Cnt : ℕ) : ℤ) +
                (-((colorSet (colorMap1 q) cs sR2).card : ℤ) +
                 -((colorSet (colorMap2 q) cs sR2).card : ℤ) +
                 -((colorSet (colorMap3 q) cs sR2).card : ℤ)) = 0 from hexp0, zpow_zero]
          -- Show `γ^cCnt * exp(-(3q)/2 * log γ) ≥ 1` (since `2*cCnt ≤ 3*q` and `0 < γ ≤ 1`).
          have hγ_ge : (1 : ℝ) ≤ Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * γ ^ cCnt := by
            rw [← Real.exp_log (pow_pos hγ0 cCnt), Real.log_pow, ← Real.exp_add]
            have hlog_nonpos : Real.log γ ≤ 0 := Real.log_nonpos hγ0.le hγ1
            have hcR : (cCnt : ℝ) ≤ (3 * q : ℝ) / 2 := by
              have : (2 * cCnt : ℝ) ≤ 3 * q := by exact_mod_cast hc_le
              linarith
            exact Real.one_le_exp (by nlinarith)
          -- Show `θ^{2*(e1+e2+e3) - penSum - 3*r2Cnt - 3*l} ≥ 1` (since `θ ≥ 1` and `hineq`)!
          have hθ_ge : (1 : ℝ) ≤
              θ ^ (-(3 * l : ℤ)) * θ ^ (-(penSum : ℤ)) * θ ^ (-(3 * r2Cnt : ℤ)) *
              (θ ^ (2 * (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card) *
               θ ^ (2 * (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card) *
               θ ^ (2 * (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)) := by
            rw [← pow_add, ← pow_add, ← zpow_natCast,
              ← zpow_add₀ hθ0.ne', ← zpow_add₀ hθ0.ne', ← zpow_add₀ hθ0.ne']
            have hexp_nonneg : (0 : ℤ) ≤
                -(3 * l : ℤ) + -(penSum : ℤ) + -(3 * r2Cnt : ℤ) +
                ((2 * (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
                  2 * (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
                  2 * (L.filter fun u =>
                    tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card : ℕ) : ℤ) := by
              have hle :
                  penSum + 3 * r2Cnt + 3 * l ≤
                    2 * ((L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
                         (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
                         (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card) :=
                hineq
              omega
            exact one_le_zpow₀ hθ1 hexp_nonneg
          have hrearr :
              Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
              (γ ^ cCnt * θ ^ (-(penSum : ℤ)) * β ^ hrSum *
               (β ^ (3 * r2Cnt) * θ ^ (-(3 * r2Cnt : ℤ)))) *
              (β ^ (-((colorSet (colorMap1 q) cs sR2).card : ℤ)) *
                  θ ^ (2 * (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card) *
               (β ^ (-((colorSet (colorMap2 q) cs sR2).card : ℤ)) *
                  θ ^ (2 * (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card)) *
               (β ^ (-((colorSet (colorMap3 q) cs sR2).card : ℤ)) *
                  θ ^ (2 * (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card))) =
              (Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * γ ^ cCnt) *
              (θ ^ (-(3 * l : ℤ)) * θ ^ (-(penSum : ℤ)) * θ ^ (-(3 * r2Cnt : ℤ)) *
                (θ ^ (2 * (L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card) *
                 θ ^ (2 * (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card) *
                 θ ^ (2 * (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card))) *
              (β ^ hrSum * β ^ (3 * r2Cnt) *
                (β ^ (-((colorSet (colorMap1 q) cs sR2).card : ℤ)) *
                 β ^ (-((colorSet (colorMap2 q) cs sR2).card : ℤ)) *
                 β ^ (-((colorSet (colorMap3 q) cs sR2).card : ℤ)))) := by ring
          rw [hrearr, hβ_cancel, mul_one]
          nlinarith
        refine hterm_ge.trans ?_
        let g : Finset (Fin a) → (Fin (3 * q) → Fin 7) × (Fin (6 * q) → Bool) → ℝ :=
          fun L' p =>
            Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
            ((∏ c : Fin (3 * q), wC (p.1 c)) *
             (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) *
            (β ^ (-((colorSet (colorMap1 q) p.1 p.2).card : ℤ)) *
                θ ^ (2 * (L'.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) p.1 p.2).card) *
             (β ^ (-((colorSet (colorMap2 q) p.1 p.2).card : ℤ)) *
                θ ^ (2 * (L'.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) p.1 p.2).card)) *
             (β ^ (-((colorSet (colorMap3 q) p.1 p.2).card : ℤ)) *
                θ ^ (2 * (L'.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) p.1 p.2).card)))
        have hg0 : ∀ L' p, 0 ≤ g L' p := fun L' p => by
          dsimp only [g]
          have hwC0 : ∀ st, 0 ≤ wC st := fun st => by dsimp only [wC]; split_ifs <;> positivity
          have h1 : 0 ≤ ∏ c : Fin (3 * q), wC (p.1 c) := Finset.prod_nonneg fun c _ => hwC0 _
          have h2 : 0 ≤ ∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1 :=
            Finset.prod_nonneg fun r _ => by split_ifs <;> positivity
          positivity
        have hinner : g L (cs, sR2) ≤ ∑ p ∈ Rcfgs, g L p :=
          Finset.single_le_sum (fun p _ => hg0 L p) hpmem
        exact hinner.trans (Finset.single_le_sum
          (fun L' _ => Finset.sum_nonneg fun p _ => hg0 L' p) hLmem)
      calc ((badForL l).card : ℝ)
          = ∑ _tr ∈ badForL l, (1 : ℝ) := by simp
        _ ≤ ∑ tr ∈ badForL l, _ := Finset.sum_le_sum hsingle
        _ ≤ ∑ tr : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a), _ :=
            Finset.sum_le_univ_sum_of_nonneg fun tr =>
              Finset.sum_nonneg fun L _ => Finset.sum_nonneg fun p _ => by
                have hwC0 : ∀ st, 0 ≤ wC st := fun st => by
                  dsimp only [wC]; split_ifs <;> positivity
                have h1 : 0 ≤ ∏ c : Fin (3 * q), wC (p.1 c) := Finset.prod_nonneg fun c _ => hwC0 _
                have h2 : 0 ≤ ∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1 :=
                  Finset.prod_nonneg fun r _ => by split_ifs <;> positivity
                positivity
        _ = _ := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_comm (s := Finset.univ) (t := Rcfgs)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun L _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1; congr 1; congr 1
            simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    -- Apply `hM_bound` to each of the 3 colors, then sum over `Rcfgs` via `Fintype.prod_sum`!
    have hRcfgs_sum :
        ∑ p ∈ Rcfgs, ((∏ c : Fin (3 * q), wC (p.1 c)) *
          (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) ≤
        WC ^ (3 * q) * WR2 ^ (6 * q) := by
      have hwC0 : ∀ st, 0 ≤ wC st := fun st => by dsimp only [wC]; split_ifs <;> positivity
      calc ∑ p ∈ Rcfgs, _
          ≤ ∑ p : (Fin (3 * q) → Fin 7) × (Fin (6 * q) → Bool),
              ((∏ c : Fin (3 * q), wC (p.1 c)) *
               (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) :=
            Finset.sum_le_univ_sum_of_nonneg fun p => mul_nonneg
              (Finset.prod_nonneg fun c _ => hwC0 _)
              (Finset.prod_nonneg fun r _ => by split_ifs <;> positivity)
        _ = (∑ cs : Fin (3 * q) → Fin 7, ∏ c : Fin (3 * q), wC (cs c)) *
            (∑ sR2 : Fin (6 * q) → Bool,
              ∏ r : Fin (6 * q), if sR2 r then β ^ 3 / θ ^ 3 else 1) := by
            rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum]
            symm; rw [Finset.sum_mul]
        _ = WC ^ (3 * q) * WR2 ^ (6 * q) := by
            have h1 : (∑ cs : Fin (3 * q) → Fin 7, ∏ c : Fin (3 * q), wC (cs c)) =
                WC ^ (3 * q) := by
              rw [← Fintype.prod_sum]; simp [hWC_sum]
            have h2 : (∑ sR2 : Fin (6 * q) → Bool,
                ∏ r : Fin (6 * q), if sR2 r then β ^ 3 / θ ^ 3 else 1) = WR2 ^ (6 * q) := by
              let gR2 : Fin (6 * q) → Bool → ℝ := fun _ b => if b then β ^ 3 / θ ^ 3 else 1
              have hprod := (Fintype.prod_sum gR2).symm
              dsimp only [gR2] at hprod
              rw [hprod]
              simp [WR2, add_comm]
            rw [h1, h2]
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    have hpref0 : 0 ≤ Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
        (WC ^ (3 * q) * WR2 ^ (6 * q)) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (zpow_nonneg hθ0.le _))
        (mul_nonneg (pow_nonneg hWC_pos.le _) (pow_nonneg hWR2_pos.le _))
    have hstep2 : ((badForL l).card : ℝ) ≤
        Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
        (Nat.choose a l : ℝ) * (WC ^ (3 * q) * WR2 ^ (6 * q)) *
        ((Nat.factorial a : ℝ) * M) ^ 3 := by
      refine hmarkovL.trans ?_
      have hinner :
          ∑ L ∈ (Finset.univ.powersetCard l : Finset (Finset (Fin a))),
            ∑ p ∈ Rcfgs,
              ((∏ c : Fin (3 * q), wC (p.1 c)) *
               (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) *
              ((β ^ (-((colorSet (colorMap1 q) p.1 p.2).card : ℤ)) *
                  ∑ π₁ : Equiv.Perm (Fin a),
                    θ ^ (2 * (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) p.1 p.2).card)) *
               (β ^ (-((colorSet (colorMap2 q) p.1 p.2).card : ℤ)) *
                  ∑ π₂ : Equiv.Perm (Fin a),
                    θ ^ (2 * (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) p.1 p.2).card)) *
               (β ^ (-((colorSet (colorMap3 q) p.1 p.2).card : ℤ)) *
                  ∑ π₃ : Equiv.Perm (Fin a),
                    θ ^ (2 * (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) p.1 p.2).card))) ≤
          (Nat.choose a l : ℝ) * (WC ^ (3 * q) * WR2 ^ (6 * q)) *
            ((Nat.factorial a : ℝ) * M) ^ 3 := by
        have hwC0 : ∀ st, 0 ≤ wC st := fun st => by dsimp only [wC]; split_ifs <;> positivity
        have hfacM0 : 0 ≤ (Nat.factorial a : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM0
        calc ∑ L ∈ Finset.univ.powersetCard l, ∑ p ∈ Rcfgs, _
            ≤ ∑ L ∈ Finset.univ.powersetCard l, ∑ p ∈ Rcfgs,
                ((∏ c : Fin (3 * q), wC (p.1 c)) *
                 (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1)) *
                ((Nat.factorial a : ℝ) * M) ^ 3 := by
              refine Finset.sum_le_sum fun L hL => Finset.sum_le_sum fun p _ => ?_
              have hLc := (Finset.mem_powersetCard.1 hL).2
              have h1 := hM_bound L (colorSet (colorMap1 q) p.1 p.2) hLc
              have h2 := hM_bound L (colorSet (colorMap2 q) p.1 p.2) hLc
              have h3 := hM_bound L (colorSet (colorMap3 q) p.1 p.2) hLc
              have h12 := mul_le_mul h1 h2 (by positivity) hfacM0
              have h123 := mul_le_mul h12 h3 (by positivity) (mul_nonneg hfacM0 hfacM0)
              have hp3 : ((Nat.factorial a : ℝ) * M) * ((Nat.factorial a : ℝ) * M) *
                  ((Nat.factorial a : ℝ) * M) = ((Nat.factorial a : ℝ) * M) ^ 3 := by ring
              rw [hp3] at h123
              exact mul_le_mul_of_nonneg_left h123 (mul_nonneg
                (Finset.prod_nonneg fun c _ => hwC0 _)
                (Finset.prod_nonneg fun r _ => by split_ifs <;> positivity))
          _ = (Nat.choose a l : ℝ) *
                (∑ p ∈ Rcfgs, ((∏ c : Fin (3 * q), wC (p.1 c)) *
                  (∏ r : Fin (6 * q), if p.2 r then β ^ 3 / θ ^ 3 else 1))) *
                ((Nat.factorial a : ℝ) * M) ^ 3 := by
              simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (Nat.choose a l : ℝ) * (WC ^ (3 * q) * WR2 ^ (6 * q)) *
                ((Nat.factorial a : ℝ) * M) ^ 3 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRcfgs_sum (Nat.cast_nonneg _)) (pow_nonneg hfacM0 3)
      calc _ ≤ Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
            ((Nat.choose a l : ℝ) * (WC ^ (3 * q) * WR2 ^ (6 * q)) *
              ((Nat.factorial a : ℝ) * M) ^ 3) :=
          mul_le_mul_of_nonneg_left hinner
            (mul_nonneg (Real.exp_pos _).le (zpow_nonneg hθ0.le _))
        _ = _ := by ring
    -- Finally, simplify the product of exponentials — everything cancels cleanly to
    -- `(a!)^3 * (a + 1)^3 * exp(-a / 2000000)`!
    refine hstep2.trans ?_
    have hch_ub : (Nat.choose a l : ℝ) ≤ Real.exp ((a : ℝ) * binEnt y) :=
      choose_le_exp_binEnt ha hl_le
    have hM3 : M ^ 3 = ((a + 1 : ℕ) : ℝ) ^ 3 *
        Real.exp (-(a : ℝ) / 2000000 - (a : ℝ) *
          (binEnt y - 3 * y * Real.log θ +
            (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2))) := by
      dsimp only [M]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hexp_pref :
        Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
        (WC ^ (3 * q) * WR2 ^ (6 * q)) =
        Real.exp ((a : ℝ) * (-3 * y * Real.log θ +
          (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2))) := by
      have hθl : θ ^ (-(3 * l : ℤ)) = Real.exp (-(3 * l : ℝ) * Real.log θ) := by
        rw [zpow_neg, show (3 * (l : ℤ)) = ((3 * l : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          ← Real.exp_log (pow_pos hθ0 (3 * l)), Real.log_pow, ← Real.exp_neg]
        congr 1; push_cast; ring
      have hWCp : WC ^ (3 * q) = Real.exp ((3 * q : ℝ) * Real.log WC) := by
        rw [← Real.exp_log (pow_pos hWC_pos (3 * q)), Real.log_pow]; push_cast; rfl
      have hWR2p : WR2 ^ (6 * q) = Real.exp ((6 * q : ℝ) * Real.log WR2) := by
        rw [← Real.exp_log (pow_pos hWR2_pos (6 * q)), Real.log_pow]; push_cast; rfl
      rw [hθl, hWCp, hWR2p, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hl_eq : (l : ℝ) = (a : ℝ) * y := by
        dsimp only [y]; rw [mul_div_cancel₀ _ haR.ne']
      have hq_eq : (q : ℝ) = (a : ℝ) / 10 := by dsimp only [a]; push_cast; ring
      rw [hl_eq, hq_eq]; ring
    calc Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
          (Nat.choose a l : ℝ) * (WC ^ (3 * q) * WR2 ^ (6 * q)) *
          ((Nat.factorial a : ℝ) * M) ^ 3
        = (Nat.factorial a : ℝ) ^ 3 *
            ((Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
              (WC ^ (3 * q) * WR2 ^ (6 * q))) * (Nat.choose a l : ℝ) * M ^ 3) := by
          rw [mul_pow]; ring
      _ ≤ (Nat.factorial a : ℝ) ^ 3 *
            ((Real.exp (-(3 * q : ℝ) / 2 * Real.log γ) * θ ^ (-(3 * l : ℤ)) *
              (WC ^ (3 * q) * WR2 ^ (6 * q))) * Real.exp ((a : ℝ) * binEnt y) * M ^ 3) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hch_ub hpref0) (pow_nonneg hM0 3))
            (pow_nonneg (Nat.cast_nonneg _) 3)
      _ = (Nat.factorial a : ℝ) ^ 3 *
            (((a + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(a : ℝ) / 2000000)) := by
          rw [hexp_pref, hM3]
          have hcomb :
              Real.exp ((a : ℝ) * (-3 * y * Real.log θ +
                (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2))) *
              Real.exp ((a : ℝ) * binEnt y) *
              (((a + 1 : ℕ) : ℝ) ^ 3 *
                Real.exp (-(a : ℝ) / 2000000 - (a : ℝ) *
                  (binEnt y - 3 * y * Real.log θ +
                    (3 / 10 : ℝ) * (Real.log WC - (1 / 2 : ℝ) * Real.log γ + 2 * Real.log WR2)))) =
              ((a + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(a : ℝ) / 2000000) := by
            rw [mul_comm (((a + 1 : ℕ) : ℝ) ^ 3), ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
              mul_comm _ (((a + 1 : ℕ) : ℝ) ^ 3)]
            congr 2; ring
          rw [hcomb]

/-- **Large-set union bound**: the number of triples `(π₁, π₂, π₃)` admitting a violating
configuration with `|L| > (10 q) / 200000` is strictly less than `(10 q)!³ / 1000` for large `q`. -/
private theorem card_bad_large_lt :
    ∃ q₂ : ℕ, 1 ≤ q₂ ∧ ∀ q : ℕ, q₂ ≤ q →
      ((@Finset.filter _
          (fun t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) ×
              Equiv.Perm (Fin (10 * q)) =>
            ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q))),
              (10 * q) / 200000 < L.card ∧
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
  -- Choose `q₂` large enough so `(10*q + 1)^4 * exp(-10*q / 2000000) < 1 / 1000`!
  -- Using `u^5 / 120 ≤ exp u`, `exp(-a / 2000000) ≤ 120 * 2000000^5 / a^5`, so for
  -- `a ≥ 1000 * 120 * 2^4 * 2000000^5` we have `(a + 1)^4 / a^5 ≤ 16 / a`!
  let q₂ : ℕ := 1000 * 120 * 16 * 2000000 ^ 5
  refine ⟨q₂, by dsimp only [q₂]; norm_num, fun q hq => ?_⟩
  set a := 10 * q
  have hq1 : 1 ≤ q := by dsimp only [q₂] at hq; omega
  have ha : 0 < a := by dsimp only [a]; omega
  have haR : (0 : ℝ) < a := Nat.cast_pos.2 ha
  let badAll : Finset (Equiv.Perm (Fin a) × Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) :=
    Finset.univ.filter fun tr =>
      ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin a)),
        a / 200000 < L.card ∧
        1 ≤ (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ∧
        2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
        (∑ c : Fin (3 * q), stPen (cs c)) +
          3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
          3 * L.card + 1 ≤
        2 * ((L.filter fun u => tr.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
             (L.filter fun u => tr.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
             (L.filter fun u => tr.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)
  have hsub : badAll ⊆ (Finset.Ioc (a / 200000) a).biUnion (badForLSet q) := by
    intro tr htr
    rcases (Finset.mem_filter.1 htr).2 with ⟨cs, sR2, L, hLgt, _, hc_le, hineq⟩
    have hLle : L.card ≤ a := by simpa using Finset.card_le_univ L
    refine Finset.mem_biUnion.2 ⟨L.card, Finset.mem_Ioc.2 ⟨hLgt, hLle⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, cs, sR2, L, rfl, hc_le,
        Nat.le_of_succ_le hineq⟩⟩
  -- Sum `card_badForL_le` over `l ∈ Ioc (a / 200000) a` (`≤ a + 1` terms)!
  have hsum_L : (badAll.card : ℝ) ≤
      (Nat.factorial a : ℝ) ^ 3 *
        (((a + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(a : ℝ) / 2000000)) := by
    have h1 : (badAll.card : ℝ) ≤
        ∑ l ∈ Finset.Ioc (a / 200000) a, ((badForLSet q l).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans ?_
    calc ∑ l ∈ Finset.Ioc (a / 200000) a, ((badForLSet q l).card : ℝ)
        ≤ ∑ _l ∈ Finset.Ioc (a / 200000) a,
            (Nat.factorial a : ℝ) ^ 3 *
              (((a + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(a : ℝ) / 2000000)) :=
          Finset.sum_le_sum fun l hl => card_badForL_le hq1 hl
      _ = ((Finset.Ioc (a / 200000) a).card : ℝ) *
            ((Nat.factorial a : ℝ) ^ 3 *
              (((a + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(a : ℝ) / 2000000))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((a + 1 : ℕ) : ℝ) *
            ((Nat.factorial a : ℝ) ^ 3 *
              (((a + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(a : ℝ) / 2000000))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Ioc (a / 200000) a).card ≤ a + 1 := by
            rw [Nat.card_Ioc]; omega
          exact_mod_cast hcard
      _ = _ := by ring
  -- Bound `(a + 1)^4 * exp(-a / 2000000) < 1 / 1000` using `u^5 / 120 ≤ exp u`!
  have hdecay : ((a + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(a : ℝ) / 2000000) < 1 / 1000 := by
    set u : ℝ := (a : ℝ) / 2000000
    have hu0 : 0 < u := by positivity
    have hpow5 : u ^ 5 / 120 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu0.le 6
      have hmem : 5 ∈ Finset.range 6 := Finset.mem_range.2 (by norm_num)
      have hsingle := Finset.single_le_sum (f := fun k => u ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) hmem
      have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hfac5] at hsingle
      exact hsingle.trans hsum
    have hexp_neg : Real.exp (-u) ≤ 120 / u ^ 5 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity), one_mul]
      calc u ^ 5 = u ^ 5 / 120 * 120 := by ring
        _ ≤ Real.exp u * 120 := mul_le_mul_of_nonneg_right hpow5 (by positivity)
        _ = 120 * Real.exp u := by ring
    have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ 2 * a := by
      have : a + 1 ≤ 2 * a := by omega
      exact_mod_cast this
    have ha_ge : (1000 * 120 * 16 * (2000000 : ℝ) ^ 5) < a := by
      have hq' : (1000 * 120 * 16 * 2000000 ^ 5 : ℕ) ≤ q := hq
      have hqR : (1000 * 120 * 16 * (2000000 : ℝ) ^ 5) ≤ q := by exact_mod_cast hq'
      have ha10 : (a : ℝ) = 10 * q := by dsimp only [a]; push_cast; ring
      linarith
    have h1 : ((a + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-u) ≤ (2 * (a : ℝ)) ^ 4 * (120 / u ^ 5) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) ha1_le 4) hexp_neg
        (by positivity) (by positivity)
    have h2 : (2 * (a : ℝ)) ^ 4 * (120 / u ^ 5) =
        (120 * 16 * (2000000 : ℝ) ^ 5) / a := by
      dsimp only [u]; field_simp [haR.ne']; ring
    have h3 : (120 * 16 * (2000000 : ℝ) ^ 5) / a < 1 / 1000 := by
      rw [div_lt_div_iff₀ haR (by norm_num)]; linarith
    have hneg_eq : -(a : ℝ) / 2000000 = -u := by dsimp only [u]; ring
    rw [hneg_eq]
    exact h1.trans_lt (h2.le.trans_lt h3)
  have hfac_pos : (0 : ℝ) < (Nat.factorial a : ℝ) ^ 3 := by positivity
  have hbad_lt : (badAll.card : ℝ) < (Nat.factorial a : ℝ) ^ 3 / 1000 :=
    calc (badAll.card : ℝ)
        ≤ (Nat.factorial a : ℝ) ^ 3 * (((a + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(a : ℝ) / 2000000)) :=
          hsum_L
      _ < (Nat.factorial a : ℝ) ^ 3 * (1 / 1000) := mul_lt_mul_of_pos_left hdecay hfac_pos
      _ = (Nat.factorial a : ℝ) ^ 3 / 1000 := by ring
  refine (le_of_eq (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_))).trans_lt hbad_lt
  ext tr; simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and, a]

/-! ### Part 5: Main existence theorem for bipartite `(2, 3)`-amplifiers -/

/-- **Existence of bipartite `(2, 3)`-amplifiers with `12 k` edges**:
There exists `k₀ ≥ 1` such that for every `k ≥ k₀` divisible by `3`, there exists a simple
bipartite graph `G` on `n` vertices and a subset `C` of `k` contact vertices such that:
1. every contact `v ∈ C` has degree `2`,
2. every non-contact `v ∉ C` has degree `3`,
3. `G` has exactly `12 * k` edges, and
4. for every `{false, true}`-coloring `σ`,
   `min |{v ∈ C : σ v = true}| |{v ∈ C : σ v = false}| ≤ cutSize G σ`. -/
theorem exists_bipartite_amplifier :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → 3 ∣ k →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (C : Finset (Fin n)),
        C.card = k ∧
        (∀ v ∈ C, G.degree v = 2) ∧
        (∀ v, v ∉ C → G.degree v = 3) ∧
        (∃ col : Fin n → Bool,
          (∀ u v, G.Adj u v → col u ≠ col v) ∧ (∀ v ∈ C, col v = false)) ∧
        G.edgeFinset.card = 12 * k ∧
        (∀ σ : Fin n → Bool,
          min ((C.filter fun v => σ v = true).card) ((C.filter fun v => σ v = false).card) ≤
            cutSize G σ) := by
  classical
  obtain ⟨q₁, hq₁, hsmall⟩ := card_bad_small_lt
  obtain ⟨q₂, hq₂, hlarge⟩ := card_bad_large_lt
  let q₀ := max 100 (max q₁ q₂)
  refine ⟨3 * q₀, by omega, fun k hk h3 => ?_⟩
  rcases h3 with ⟨q, rfl⟩
  have hq : q₀ ≤ q := by omega
  have hq100 : 100 ≤ q := (le_max_left _ _).trans hq
  have hq1 : 1 ≤ q := by omega
  have hvalid_ge := card_validAmpTriples_ge hq100
  have hsm := hsmall q (((le_max_left _ _).trans (le_max_right _ _)).trans hq)
  have hlg := hlarge q (((le_max_right _ _).trans (le_max_right _ _)).trans hq)
  -- Show there exists a valid triple `(π₁, π₂, π₃)` that is NOT bad!
  have hexists : ∃ π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q)),
      IsValidAmpTriple q hq1 π₁ π₂ π₃ ∧ ¬ IsBadTriple q π₁ π₂ π₃ := by
    by_contra hnone
    push Not at hnone
    set Vset := Finset.univ.filter fun
      t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) =>
        IsValidAmpTriple q hq1 t.1 t.2.1 t.2.2
    set Bsm := Finset.univ.filter fun
      t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) =>
        ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q))),
          L.card ≤ (10 * q) / 200000 ∧
          1 ≤ (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ∧
          2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
          (∑ c : Fin (3 * q), stPen (cs c)) +
            3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
            3 * L.card + 1 ≤
          2 * ((L.filter fun u => t.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
               (L.filter fun u => t.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
               (L.filter fun u => t.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)
    set Blg := Finset.univ.filter fun
      t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) =>
        ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q))),
          (10 * q) / 200000 < L.card ∧
          1 ≤ (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ∧
          2 * (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤ 3 * q ∧
          (∑ c : Fin (3 * q), stPen (cs c)) +
            3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card +
            3 * L.card + 1 ≤
          2 * ((L.filter fun u => t.1 u ∈ colorSet (colorMap1 q) cs sR2).card +
               (L.filter fun u => t.2.1 u ∈ colorSet (colorMap2 q) cs sR2).card +
               (L.filter fun u => t.2.2 u ∈ colorSet (colorMap3 q) cs sR2).card)
    have hsub : Vset ⊆ Bsm ∪ Blg := by
      intro t ht
      have hbad := hnone t.1 t.2.1 t.2.2 (Finset.mem_filter.1 ht).2
      rcases hbad with ⟨cs, sR2, L, hc1, hc2, hineq⟩
      by_cases hL : L.card ≤ (10 * q) / 200000
      · exact Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, cs, sR2, L, hL, hc1, hc2, hineq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, cs, sR2, L, Nat.lt_of_not_le hL, hc1, hc2, hineq⟩)
    have hcard_le : (Vset.card : ℝ) ≤ (Bsm.card : ℝ) + (Blg.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Bsm Blg)
    have hV_ge : (Nat.factorial (10 * q) : ℝ) ^ 3 / 400 ≤ (Vset.card : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hVeq : Vset = @Finset.filter _
          (fun t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) ×
              Equiv.Perm (Fin (10 * q)) =>
            IsValidAmpTriple q (by omega) t.1 t.2.1 t.2.2)
          (fun _ => Classical.propDecidable _) Finset.univ :=
        Finset.ext fun _ => by simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (Nat.factorial (10 * q) : ℝ) ^ 3 ≤ 400 * (Vset.card : ℝ) := by
        rw [hVeq]; exact_mod_cast hvalid_ge
      linarith
    have hsm' : (Bsm.card : ℝ) < (Nat.factorial (10 * q) : ℝ) ^ 3 / 1000 := by
      refine (le_of_eq (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_))).trans_lt hsm
      ext _; simp only [Bsm, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlg' : (Blg.card : ℝ) < (Nat.factorial (10 * q) : ℝ) ^ 3 / 1000 := by
      refine (le_of_eq (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_))).trans_lt hlg
      ext _; simp only [Blg, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (10 * q) : ℝ) ^ 3 := by positivity
    linarith
  obtain ⟨π₁, π₂, π₃, hvalid, hnotbad⟩ := hexists
  -- Transport `ampGraph q π₁ π₂ π₃` from `AmpVert q` to `Fin (Fintype.card (AmpVert q))`!
  let e : Fin (Fintype.card (AmpVert q)) ≃ AmpVert q := (Fintype.equivFin (AmpVert q)).symm
  let G0 : SimpleGraph (AmpVert q) := ampGraph q π₁ π₂ π₃
  let G : SimpleGraph (Fin (Fintype.card (AmpVert q))) := G0.comap e
  let C : Finset (Fin (Fintype.card (AmpVert q))) :=
    (Finset.univ : Finset (Fin (3 * q))).map
      ⟨fun c => e.symm (vC c), fun a b h => vC_injective (e.symm.injective h)⟩
  have hdeg : ∀ v, G.degree v = G0.degree (e v) := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      exact (SimpleGraph.mem_neighborFinset G0 (e v) (e w)).2
        ((SimpleGraph.mem_neighborFinset G v w).1 hw)
    · intro w1 _ w2 _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, (SimpleGraph.mem_neighborFinset G v (e.symm w)).2 ?_,
        e.apply_symm_apply w⟩
      change G0.Adj (e v) (e (e.symm w))
      rw [e.apply_symm_apply]
      exact (SimpleGraph.mem_neighborFinset G0 (e v) w).1 hw
  refine ⟨Fintype.card (AmpVert q), G, inferInstance, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [C]
  · intro v hv
    rcases Finset.mem_map.1 hv with ⟨c, _, rfl⟩
    trans G0.degree (e (e.symm (vC c)))
    · convert hdeg (e.symm (vC c))
    · rw [e.apply_symm_apply]
      exact ampGraph_deg_C π₁ π₂ π₃ c
  · intro v hv
    trans G0.degree (e v)
    · convert hdeg v
    · have hnotC : ∀ c : Fin (3 * q), e v ≠ vC c := by
        intro c heq
        apply hv
        refine Finset.mem_map.2 ⟨c, Finset.mem_univ _, ?_⟩
        change e.symm (vC c) = v
        rw [← heq, e.symm_apply_apply]
      rcases h : e v with c | r1 | r2 | u
      · exact False.elim (hnotC c h)
      · exact ampGraph_deg_R1 hvalid r1
      · exact ampGraph_deg_R2 hvalid r2
      · exact ampGraph_deg_L hvalid u
  · refine ⟨fun v => ampBipColor (e v),
      fun u v huv => ampGraph_bipartite q π₁ π₂ π₃ _ _ huv, ?_⟩
    intro v hv
    rcases Finset.mem_map.1 hv with ⟨c, _, rfl⟩
    change ampBipColor (e (e.symm (vC c))) = false
    rw [e.apply_symm_apply]; rfl
  · have hedge_eq : G.edgeFinset.card = G0.edgeFinset.card := by
      refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
      · intro s hs
        refine Sym2.ind (fun u v => ?_) s hs
        intro huv
        change s(e u, e v) ∈ G0.edgeFinset
        exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.mem_edgeFinset.1 huv : G.Adj u v)
      · intro s1 _ s2 _ h
        exact Sym2.map.injective e.injective h
      · intro s hs
        refine Sym2.ind (fun u v => ?_) s hs
        intro huv
        refine ⟨s(e.symm u, e.symm v), SimpleGraph.mem_edgeFinset.2 ?_, by simp⟩
        change G0.Adj (e (e.symm u)) (e (e.symm v))
        simpa using SimpleGraph.mem_edgeFinset.1 huv
    trans 36 * q
    · convert hedge_eq.trans (by convert ampGraph_card_edges hvalid)
    · ring
  · intro σ
    by_contra hlt
    push Not at hlt
    let σ0 : AmpVert q → Bool := fun v => σ (e.symm v)
    have hcut_eq : cutSize G σ = cutSize G0 σ0 := by
      rw [cutSize_eq, cutSize_eq, cutEdges_eq, cutEdges_eq]
      refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
      · intro s hs
        refine Sym2.ind (fun u v => ?_) s hs
        intro h
        obtain ⟨hE, hne⟩ := Finset.mem_filter.1 h
        change s(e u, e v) ∈ G0.edgeFinset.filter _
        refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2
          (SimpleGraph.mem_edgeFinset.1 hE : G.Adj u v), ?_⟩
        simpa [σ0] using hne
      · intro s1 _ s2 _ h; exact Sym2.map.injective e.injective h
      · intro s hs
        refine Sym2.ind (fun u v => ?_) s hs
        intro h
        obtain ⟨hE, hne⟩ := Finset.mem_filter.1 h
        refine ⟨s(e.symm u, e.symm v), Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, ?_⟩,
          by simp⟩
        · change G0.Adj (e (e.symm u)) (e (e.symm v))
          simpa using SimpleGraph.mem_edgeFinset.1 hE
        · simpa [σ0] using hne
    have hC_card : ∀ b : Bool, (C.filter fun v => σ v = b).card =
        (Finset.univ.filter fun c : Fin (3 * q) => σ0 (vC c) = b).card := fun b => by
      symm
      refine Finset.card_bij (fun c _ => e.symm (vC c)) ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨c, Finset.mem_univ _, rfl⟩,
          (Finset.mem_filter.1 hc).2⟩
      · intro c1 _ c2 _ h
        exact vC_injective (e.symm.injective h)
      · intro v hv
        obtain ⟨hmem, hσ⟩ := Finset.mem_filter.1 hv
        rcases Finset.mem_map.1 hmem with ⟨c, _, rfl⟩
        exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩, rfl⟩
    have hlt0 : cutSize G0 σ0 <
        min ((Finset.univ.filter fun c : Fin (3 * q) => σ0 (vC c) = true).card)
            ((Finset.univ.filter fun c : Fin (3 * q) => σ0 (vC c) = false).card) := by
      rw [← hC_card true, ← hC_card false, ← hcut_eq]
      convert hlt
    exact hnotbad (exists_badTriple_of_cut_lt hvalid (by convert hlt0))

end Papers.arxiv_2602_14915
