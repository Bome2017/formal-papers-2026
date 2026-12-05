module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07396.TriangleGraph

import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Triangle Counting Lower Bound: Claim 6.8 and Theorem 6.6 (Section 6.2)

Completes Section 6.2 of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`):

- **Claim 6.8 (`clm:pi_correct`, `6x2-triangle_counting.tex:47-53`)**: `claim_pi_correct`.
- **Theorem 6.6 (`thm:tricount_lb`, `6x2-triangle_counting.tex:13-15`)**:
  `triangle_counting_space_lb` across all parameter regimes (`ε² τ ≥ n`, `ε² τ < n ∧ τ ≥ n / c₂²`,
  and `τ < n / c₂²`).
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF Cslib.Streaming

namespace Papers.arxiv_2607_07396

public section

section TriangleCounting

open CommProtocol

/-! ### Claim 6.8 (`clm:pi_correct`, `6x2-triangle_counting.tex:47-53`) -/

/-- Elementary lower bound `2 * exp (-7) ≤ 9 / 1000`. -/
private theorem two_mul_exp_neg_seven_le : 2 * Real.exp (-7 : ℝ) ≤ 9 / 1000 := by
  have hexp7 : (250 : ℝ) ≤ Real.exp 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 7 := Real.exp_pos 7
  have hinv : (Real.exp 7)⁻¹ ≤ (250 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp7
  linarith

/-- **Claim 6.8 (`clm:pi_correct`, `6x2-triangle_counting.tex:47-53`)**: any `S`-bit randomized
streaming algorithm answering `TriangleCountingRel n τ ε` with error `≤ 1 / 1000` on length-`≤ m`
streams yields a 1-round Alice-to-Bob protocol of communication cost `S` solving problem `P`
(`ApproxSumRel (FixedWeightInd (k * k) w) (1 / 100)`) over `indDist^t` with probability `≥ 0.99`. -/
theorem claim_pi_correct {σ : Type*} {n m S a t b k w : ℕ} {τ ε : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 128 ≤ t) (hw : 1 ≤ w) (h2w : 2 * w ≤ k * k)
    (hV : a + 2 * t * b * k + 2 * 0 ≤ n)
    (hE : t * b * w + 2 * t * b * a ≤ m)
    (hτ_lo : (4 / 5 : ℝ) * τ ≤ (a : ℝ) * b * t / 2)
    (hτ_hi : (a : ℝ) * b * t / 2 ≤ τ)
    (hε_pos : 0 < ε) (hacc : (4 / 3 : ℝ) * ε * Real.sqrt t ≤ 1 / 100)
    (μ : Randomized σ (Fin n × Fin n) ℝ)
    (hspace : μ.SpaceLE m S) (hsol : μ.Solves (1 / 1000) (TriangleCountingRel n τ ε) m) :
    ∃ π : CommProtocol (Fin t → FixedWeightVec (k * k) w) (Fin t → Fin (k * k)) ℝ,
      π.rounds = 1 ∧ π.AliceSpeaksLast ∧ π.commCost = S ∧
      (99 / 100 : ℝ) ≤ π.successProb (prodPMF (indDist hw h2w) t)
        (ApproxSumRel (FixedWeightInd (k * k) w) (1 / 100)) := by
  classical
  let ν := prodPMF (indDist hw h2w) t
  let G : Set ((Fin t → FixedWeightVec (k * k) w) × (Fin t → Fin (k * k))) :=
    {p | |sumFold (FixedWeightInd (k * k) w) p.1 p.2| ≤ (t : ℝ) / 3}
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  -- Hoeffding bound: `Pr[|sumFold| > t / 3] ≤ 2 exp(-t / 18) ≤ 2 exp(-7) ≤ 9 / 1000`.
  have hG_prob : (ν.toOuterMeasure Gᶜ).toReal ≤ 9 / 1000 := by
    let e : (Fin t → FixedWeightVec (k * k) w × Fin (k * k)) ≃
        (Fin t → FixedWeightVec (k * k) w) × (Fin t → Fin (k * k)) :=
      { toFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
        invFun := fun p i ↦ (p.1 i, p.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hν_map : ν = (pi fun _ : Fin t ↦ indDist hw h2w).map e := by
      ext ⟨xs, ys⟩
      rw [map_equiv_apply, pi_apply]
      exact prodPMF_apply (indDist hw h2w) t xs ys
    let score : Fin t → FixedWeightVec (k * k) w × Fin (k * k) → ℝ :=
      fun _ p ↦ if FixedWeightInd (k * k) w p.1 p.2 then 1 else 0
    have hmean : ∑ i : Fin t, ∑ p : FixedWeightVec (k * k) w × Fin (k * k),
        (indDist hw h2w p).toReal * score i p = (t : ℝ) / 2 := by
      have h1 (i : Fin t) : ∑ p : FixedWeightVec (k * k) w × Fin (k * k),
          (indDist hw h2w p).toReal * score i p = 1 / 2 := by
        have hbal := indDist_balanced hw h2w
        rw [pmfExpect_eq_sum] at hbal
        have hrel : ∑ p : FixedWeightVec (k * k) w × Fin (k * k),
            (indDist hw h2w p).toReal * score i p =
            (1 / 2 : ℝ) * (∑ p, (indDist hw h2w p).toReal +
              ∑ p, (indDist hw h2w p).toReal * sign (FixedWeightInd (k * k) w p.1 p.2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [score]
          cases FixedWeightInd (k * k) w p.1 p.2 <;> simp; ring
        rw [hrel, sum_toReal, hbal]; ring
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hhoef := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin t ↦ indDist hw h2w) score
      (fun _ p _ ↦ by dsimp only [score]; split_ifs <;> norm_num) (γ := 1 / 6) (by norm_num)
    rw [hmean, Fintype.card_fin] at hhoef
    have hsub : e ⁻¹' Gᶜ ⊆ {z : Fin t → FixedWeightVec (k * k) w × Fin (k * k) |
        (t : ℝ) * (1 / 6 : ℝ) ≤ |(∑ i : Fin t, score i (z i)) - (t : ℝ) / 2|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_le] at hz
      have hsum_eq : sumFold (FixedWeightInd (k * k) w) (e z).1 (e z).2 =
          2 * ((∑ i : Fin t, score i (z i)) - (t : ℝ) / 2) := by
        rw [sumFold_eq_sum]
        have h2 : (t : ℝ) = ∑ _i : Fin t, (1 : ℝ) := by simp
        rw [mul_sub, Finset.mul_sum]
        have hhalf : 2 * ((t : ℝ) / 2) = ∑ _i : Fin t, (1 : ℝ) := by simp; ring
        rw [hhalf, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [e, score]
        cases FixedWeightInd (k * k) w (z i).1 (z i).2 <;> norm_num [sign_true, sign_false]
      rw [hsum_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hz
      simp only [Set.mem_ofPred_eq]; linarith
    have hprob_le : (ν.toOuterMeasure Gᶜ).toReal ≤
        2 * Real.exp (-2 * (t : ℝ) * (1 / 6 : ℝ) ^ 2) := by
      rw [hν_map, PMF.toOuterMeasure_map_apply]
      exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((pi fun _ : Fin t ↦ indDist hw h2w).toOuterMeasure.mono hsub)).trans hhoef
    have hexp_le : Real.exp (-2 * (t : ℝ) * (1 / 6 : ℝ) ^ 2) ≤ Real.exp (-7 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      have ht128 : (128 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    linarith [two_mul_exp_neg_seven_le]
  -- Apply Yao averaging to obtain the 1-round protocol `π`.
  obtain ⟨π, hr, hal, hcc, herr⟩ := exists_oneWayProtocol_of_streaming
    (R_c := ApproxSumRel (FixedWeightInd (k * k) w) (1 / 100)) μ hspace hsol ν
    (triAliceStream hV) (triBobStream hV) (fun est ↦ 2 * est / ((a : ℝ) * b) - t)
    (fun S ℓ ↦ by
      rw [List.length_append, length_triAliceStream, length_triBobStream]
      omega)
    G (by norm_num) (by norm_num) hG_prob fun S ℓ hG est htri ↦ by
      have hT_eq := triangleCount_triStream_eq_sumFold hV S ℓ
      simp only [Set.mem_ofPred_eq, G, abs_le] at hG
      have hT_lo : τ / 2 ≤ (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ) := by
        rw [hT_eq]
        have h1 : (2 / 3 : ℝ) * t ≤ t + sumFold (FixedWeightInd (k * k) w) S ℓ := by linarith
        have h2 : (a : ℝ) * b / 2 * ((2 / 3 : ℝ) * t) ≤
            (a : ℝ) * b / 2 * (t + sumFold (FixedWeightInd (k * k) w) S ℓ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hT_hi_ab : (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ) ≤
          (2 / 3 : ℝ) * (a : ℝ) * b * t := by
        rw [hT_eq]
        have h1 : t + sumFold (FixedWeightInd (k * k) w) S ℓ ≤ (4 / 3 : ℝ) * t := by linarith
        have h2 : (a : ℝ) * b / 2 * (t + sumFold (FixedWeightInd (k * k) w) S ℓ) ≤
            (a : ℝ) * b / 2 * ((4 / 3 : ℝ) * t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hT_hi : (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ) ≤ 2 * τ := by
        linarith
      have hest := htri ⟨hT_lo, hT_hi⟩
      rw [approxSumRel_iff]
      have hab_pos : (0 : ℝ) < (a : ℝ) * b := by positivity
      have hdiff : 2 * est / ((a : ℝ) * b) - t - sumFold (FixedWeightInd (k * k) w) S ℓ =
          (2 / ((a : ℝ) * b)) *
            (est - (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ)) := by
        rw [hT_eq]; field_simp [hab_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((a : ℝ) * b))]
      calc (2 / ((a : ℝ) * b)) *
            |est - (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ)|
          ≤ (2 / ((a : ℝ) * b)) *
            (ε * (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hest (by positivity)
        _ ≤ (2 / ((a : ℝ) * b)) * (ε * ((2 / 3 : ℝ) * (a : ℝ) * b * t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hT_hi_ab hε_pos.le) (by positivity)
        _ = (4 / 3 : ℝ) * ε * t := by field_simp [hab_pos.ne']; ring
        _ = ((4 / 3 : ℝ) * ε * Real.sqrt t) * Real.sqrt t := by
              rw [mul_assoc ((4 / 3 : ℝ) * ε), Real.mul_self_sqrt htR.le]
        _ ≤ (1 / 100 : ℝ) * Real.sqrt t :=
              mul_le_mul_of_nonneg_right hacc (Real.sqrt_nonneg _)
  refine ⟨π, hr, hal, hcc, ?_⟩
  have hsuc := (π.errorProb_le_iff_successProb_ge ν
    (ApproxSumRel (FixedWeightInd (k * k) w) (1 / 100)) (1 / 100)).mp (by linarith)
  linarith

/-! ### Theorem 6.6 (`thm:tricount_lb`, `6x2-triangle_counting.tex:13-15`) -/

/-- Helper for Regime 1 (`n ≤ ε² τ`) of **Theorem 6.6**: proves `m n / (192 · 10¹¹ ε² τ) ≤ S`. -/
private theorem triangle_counting_regime1 {σ : Type*} {n m S : ℕ} {τ ε : ℝ}
    (hm_le : m ≤ n ^ 2)
    (hτ_lo : 1 ≤ τ)
    (hτ_hi : τ ≤ (1 / 100000000000000000000 : ℝ) * min (m : ℝ) ((n : ℝ) ^ 3 / m))
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1600)
    (hreg : (n : ℝ) ≤ ε ^ 2 * τ)
    (μ : Randomized σ (Fin n × Fin n) ℝ)
    (hspace : μ.SpaceLE m S) (hsol : μ.Solves (1 / 1000) (TriangleCountingRel n τ ε) m) :
    (m : ℝ) * n / (19200000000000 * ε ^ 2 * τ) ≤ S := by
  have hτ_m : τ ≤ (1 / 100000000000000000000 : ℝ) * m :=
    hτ_hi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hτ_n3 : τ ≤ (1 / 100000000000000000000 : ℝ) * ((n : ℝ) ^ 3 / m) :=
    hτ_hi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hm_big : (100000000000000000000 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn_big : (10000000000 : ℝ) ≤ n := by
    have hm_leR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < n := by linarith
  -- Choose `t = ⌊1 / (20000 * ε²)⌋`.
  let t : ℕ := Nat.floor (1 / (20000 * ε ^ 2))
  have ht_real_ge : (128 : ℝ) ≤ 1 / (20000 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have ht_ge128 : 128 ≤ t := Nat.le_floor ht_real_ge
  have ht_le : (t : ℝ) ≤ 1 / (20000 * ε ^ 2) := Nat.floor_le (by positivity)
  have ht_ge : 1 / (40000 * ε ^ 2) ≤ t := by
    have hlt : 1 / (20000 * ε ^ 2) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : 1 / (40000 * ε ^ 2) = (1 / (20000 * ε ^ 2)) / 2 := by ring
    have ht128R : (128 : ℝ) ≤ t := by exact_mod_cast ht_ge128
    linarith only [hlt, hhalf, ht128R]
  have ht_pos : (0 : ℝ) < t := by linarith [show (128 : ℝ) ≤ t by exact_mod_cast ht_ge128]
  -- Choose `a = n / 2`.
  let a : ℕ := n / 2
  have ha_ge : 1 ≤ a := by
    have : 10000000000 ≤ n := by exact_mod_cast hn_big
    omega
  have ha_le : (a : ℝ) ≤ (n : ℝ) / 2 := by
    have : 2 * a ≤ n := Nat.mul_div_le n 2
    have : (2 : ℝ) * a ≤ n := by exact_mod_cast this
    linarith
  have ha_ge_n3 : (n : ℝ) / 3 ≤ a := by
    have : 10000000000 ≤ n := by exact_mod_cast hn_big
    have : n ≤ 3 * a := by omega
    have : (n : ℝ) ≤ 3 * a := by exact_mod_cast this
    linarith
  have ha_pos : (0 : ℝ) < a := by linarith
  -- Choose `b = ⌊2 * τ / (a * t)⌋`.
  let b : ℕ := Nat.floor (2 * τ / ((a : ℝ) * t))
  have h2τ_ge : (80000 : ℝ) ≤ 2 * τ / ((a : ℝ) * t) := by
    rw [le_div_iff₀ (by positivity)]
    have hat_le : (a : ℝ) * t ≤ (n : ℝ) / (40000 * ε ^ 2) := by
      calc (a : ℝ) * t ≤ ((n : ℝ) / 2) * (1 / (20000 * ε ^ 2)) :=
            mul_le_mul ha_le ht_le ht_pos.le (by positivity)
        _ = (n : ℝ) / (40000 * ε ^ 2) := by ring
    have hmul := mul_le_mul_of_nonneg_left hat_le (by norm_num : (0 : ℝ) ≤ 80000)
    have hsimp : 80000 * ((n : ℝ) / (40000 * ε ^ 2)) = 2 * (n : ℝ) / ε ^ 2 := by
      field_simp [hε_pos.ne']; ring
    have hdiv : 2 * (n : ℝ) / ε ^ 2 ≤ 2 * τ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hb_ge5 : 5 ≤ b := Nat.le_floor (by linarith)
  have hb_ge1 : 1 ≤ b := by omega
  have hb_le : (b : ℝ) ≤ 2 * τ / ((a : ℝ) * t) := Nat.floor_le (by positivity)
  have hτ_hi_abt : (a : ℝ) * b * t / 2 ≤ τ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * t)).mp hb_le
    linarith
  have hτ_lo_abt : (4 / 5 : ℝ) * τ ≤ (a : ℝ) * b * t / 2 := by
    have hlt := Nat.lt_floor_add_one (2 * τ / ((a : ℝ) * t))
    have hb5R : (5 : ℝ) ≤ b := by exact_mod_cast hb_ge5
    have h1 : 2 * τ / ((a : ℝ) * t) ≤ (5 / 4 : ℝ) * b := by linarith
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * t)).mp h1
    linarith
  have htb_pos : (0 : ℝ) < (t : ℝ) * b := by positivity
  have htb_le : (t : ℝ) * b ≤ 6 * τ / n := by
    have h1 : (a : ℝ) * ((t : ℝ) * b) ≤ 2 * τ := by linarith
    have h2 : (n : ℝ) / 3 * ((t : ℝ) * b) ≤ 2 * τ := by nlinarith
    rw [le_div_iff₀ hn_pos]; linarith
  -- Choose `k = ⌊√(m / (t * b))⌋`, `w = k² / 10`.
  let k : ℕ := Nat.floor (Real.sqrt ((m : ℝ) / ((t : ℝ) * b)))
  let w : ℕ := k * k / 10
  have hmtb_ge : (m : ℝ) * n / (6 * τ) ≤ (m : ℝ) / ((t : ℝ) * b) := by
    rw [div_le_div_iff₀ (by positivity) htb_pos]
    have h1 := (le_div_iff₀ hn_pos).mp htb_le
    nlinarith
  have hmtb_big : (10000000000 : ℝ) ≤ (m : ℝ) / ((t : ℝ) * b) := by
    have hmnτ : (100000000000000000000 : ℝ) * n ≤ (m : ℝ) * n / τ := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [hτ_m, hn_pos]
    have hdiv6 : (m : ℝ) * n / (6 * τ) = ((m : ℝ) * n / τ) / 6 := by ring
    linarith only [hmnτ, hmtb_ge, hdiv6, hn_big]
  have hsqrt_ge : (100000 : ℝ) ≤ Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) := by
    calc (100000 : ℝ) = Real.sqrt (100000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) := Real.sqrt_le_sqrt (by linarith only [hmtb_big])
  have hk_ge : 100000 ≤ k := Nat.le_floor hsqrt_ge
  have hk_le : (k : ℝ) ≤ Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (m : ℝ) / ((t : ℝ) * b) := by
    calc (k : ℝ) ^ 2 ≤ Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
      _ = (m : ℝ) / ((t : ℝ) * b) := Real.sq_sqrt (by positivity)
  have hk_ge_half : Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) / 2 ≤ k := by
    have hlt : Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkR : (100000 : ℝ) ≤ k := by exact_mod_cast hk_ge
    linarith only [hlt, hkR]
  have hk_sq_ge : (m : ℝ) * n / (24 * τ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (m : ℝ) / ((t : ℝ) * b) / 4 ≤ (k : ℝ) ^ 2 := by
      calc (m : ℝ) / ((t : ℝ) * b) / 4
          = (Real.sqrt ((m : ℝ) / ((t : ℝ) * b)) / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge_half 2
    have hdiv24 : (m : ℝ) * n / (24 * τ) = ((m : ℝ) * n / (6 * τ)) / 4 := by ring
    linarith only [h1, hmtb_ge, hdiv24]
  have hw_ge1 : 1 ≤ w := by
    have : 10 ≤ k * k := by nlinarith only [hk_ge]
    exact Nat.div_pos this (by norm_num)
  have h2w : 2 * w ≤ k * k := by omega
  have hw_ge : (m : ℝ) * n / (480 * τ) ≤ w := by
    have h1 : k * k ≤ 10 * w + 9 := by
      have := Nat.div_add_mod (k * k) 10
      have := Nat.mod_lt (k * k) (by norm_num : 0 < 10)
      omega
    have h2 : (k : ℝ) ^ 2 ≤ 10 * (w : ℝ) + 9 := by
      have hcast : ((k * k : ℕ) : ℝ) ≤ ((10 * w + 9 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hcast; linarith only [hcast]
    have hkR : (100000 : ℝ) ≤ k := by exact_mod_cast hk_ge
    have h9 : (9 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by nlinarith only [hkR]
    have hdiv480 : (m : ℝ) * n / (480 * τ) = ((m : ℝ) * n / (24 * τ)) / 20 := by ring
    linarith only [h2, hk_sq_ge, h9, hdiv480]
  -- Check vertex budget `a + 2 * t * b * k + 0 ≤ n`.
  have hV : a + 2 * t * b * k + 2 * 0 ≤ n := by
    have hprod_le : (2 * (t : ℝ) * b * k) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
      have h1 : (2 * (t : ℝ) * b * k) ^ 2 = 4 * ((t : ℝ) * b) ^ 2 * (k : ℝ) ^ 2 := by ring
      rw [h1]
      have h2 : 4 * ((t : ℝ) * b) ^ 2 * (k : ℝ) ^ 2 ≤ 4 * ((t : ℝ) * b) * (m : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hk_sq_le
          (by positivity : (0 : ℝ) ≤ 4 * ((t : ℝ) * b) ^ 2)
        have hsimp : 4 * ((t : ℝ) * b) ^ 2 * ((m : ℝ) / ((t : ℝ) * b)) =
            4 * ((t : ℝ) * b) * (m : ℝ) := by field_simp [htb_pos.ne']
        linarith only [h, hsimp]
      have h3 : 4 * ((t : ℝ) * b) * (m : ℝ) ≤ 24 * τ * (m : ℝ) / n := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htb_le (by norm_num : (0 : ℝ) ≤ 4)) hm_pos.le
        have hsimp : 4 * (6 * τ / n) * m = 24 * τ * m / n := by ring
        linarith only [h, hsimp]
      have h4 : τ * (m : ℝ) ≤ (1 / 100000000000000000000 : ℝ) * (n : ℝ) ^ 3 := by
        have h := mul_le_mul_of_nonneg_right hτ_n3 hm_pos.le
        have hsimp : (1 / 100000000000000000000 : ℝ) * ((n : ℝ) ^ 3 / m) * m =
            (1 / 100000000000000000000 : ℝ) * (n : ℝ) ^ 3 := by field_simp [hm_pos.ne']
        linarith only [h, hsimp]
      have h5 : 24 * τ * (m : ℝ) / n ≤ (24 / 100000000000000000000 : ℝ) * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hn_pos]
        have hn3 : (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 := by ring
        linarith only [h4, hn3]
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hquarter : ((n : ℝ) / 2) ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by ring
      linarith only [h2, h3, h5, hn2, hquarter]
    have h2tbk_le : 2 * (t : ℝ) * b * k ≤ (n : ℝ) / 2 := by
      nlinarith only [hprod_le, hn_pos, htb_pos, Nat.cast_nonneg (α := ℝ) k]
    have hnat : ((a + 2 * t * b * k : ℕ) : ℝ) ≤ n := by
      push_cast; linarith only [ha_le, h2tbk_le]
    have : a + 2 * t * b * k ≤ n := by exact_mod_cast hnat
    omega
  -- Check edge budget `t * b * w + 2 * t * b * a ≤ m`.
  have hE : t * b * w + 2 * t * b * a ≤ m := by
    have hw_le : (w : ℝ) ≤ (k : ℝ) ^ 2 / 10 := by
      have : 10 * w ≤ k * k := Nat.mul_div_le (k * k) 10
      have hcast : ((10 * w : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h1 : (t : ℝ) * b * w ≤ (m : ℝ) / 10 := by
      calc (t : ℝ) * b * w ≤ (t : ℝ) * b * ((k : ℝ) ^ 2 / 10) :=
            mul_le_mul_of_nonneg_left hw_le htb_pos.le
        _ ≤ (t : ℝ) * b * (((m : ℝ) / ((t : ℝ) * b)) / 10) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk_sq_le (by norm_num)) htb_pos.le
        _ = (m : ℝ) / 10 := by field_simp [htb_pos.ne']
    have h2 : 2 * (t : ℝ) * b * a ≤ 4 * τ := by linarith
    have hsum : ((t * b * w + 2 * t * b * a : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast hsum
  -- Check accuracy `(4 / 3) * ε * √t ≤ 1 / 100`.
  have hacc : (4 / 3 : ℝ) * ε * Real.sqrt t ≤ 1 / 100 := by
    have hsq : ((4 / 3 : ℝ) * ε * Real.sqrt t) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]
      have h1 := mul_le_mul_of_nonneg_left ht_le
        (by positivity : (0 : ℝ) ≤ ((4 / 3 : ℝ) ^ 2 * ε ^ 2))
      have hsimp : (4 / 3 : ℝ) ^ 2 * ε ^ 2 * (1 / (20000 * ε ^ 2)) = (4 / 3 : ℝ) ^ 2 / 20000 := by
        field_simp [hε_pos.ne']
      linarith only [h1, hsimp]
    nlinarith only [hsq, hε_pos, Real.sqrt_nonneg (t : ℝ)]
  -- Chain Claim 6.8 and Claim 6.7!
  obtain ⟨π, hr1, hal, hcc, hsuc⟩ := claim_pi_correct ha_ge hb_ge1 ht_ge128 hw_ge1 h2w hV hE
    hτ_lo_abt hτ_hi_abt hε_pos hacc μ hspace hsol
  have hlb := (claim_pi_lb (by omega) hw_ge1 h2w π hr1 hal hsuc).trans
    (π.infoCost_le_commCost (prodPMF (indDist hw_ge1 h2w) t))
  rw [hcc] at hlb
  -- Bound `logb 2 t ≤ 4 * n` using `t ≤ 1 / (20000 * ε²) ≤ τ / (20000 * n) ≤ n²`.
  have hlog_le : Real.logb 2 t ≤ 4 * n := by
    have ht_le_n2 : (t : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : 1 / (20000 * ε ^ 2) ≤ τ / (20000 * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h : 1 * (20000 * (n : ℝ)) = 20000 * n := by ring
        have h' : τ * (20000 * ε ^ 2) = 20000 * (ε ^ 2 * τ) := by ring
        linarith only [hreg, h, h']
      have h2 : τ / (20000 * n) ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        have h3 : (n : ℝ) ^ 3 / m ≤ (n : ℝ) ^ 3 :=
          div_le_self hn3_nn (by linarith only [hm_big])
        have hτ3 : τ ≤ (n : ℝ) ^ 3 := by linarith only [hτ_n3, h3, hn3_nn]
        have hn3 : (n : ℝ) ^ 2 * (20000 * n) = 20000 * (n : ℝ) ^ 3 := by ring
        linarith only [hτ3, hn3, hn3_nn]
      linarith only [ht_le, h1, h2]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
      linarith only [h]
    calc Real.logb 2 t ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two ht_pos ht_le_n2
      _ = 2 * Real.logb 2 n := by rw [Real.logb_pow]; norm_num
      _ = 2 * (Real.log n / Real.log 2) := rfl
      _ ≤ 2 * ((n : ℝ) / (1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc Real.log n / Real.log 2 ≤ (n : ℝ) / Real.log 2 :=
                div_le_div_of_nonneg_right
                  (by linarith only [Real.log_le_sub_one_of_pos hn_pos])
                  (by linarith only [hlog2_ge])
            _ ≤ (n : ℝ) / (1 / 2 : ℝ) :=
                div_le_div_of_nonneg_left hn_pos.le (by norm_num) hlog2_ge
      _ = 4 * n := by ring
  -- Since `w / 500000 ≥ 4 * 10^11 * n`, we have `56 + 8 * logb 2 t ≤ w / 1000000`.
  have hmargin : (w : ℝ) / 1000000 ≤ (w : ℝ) / 500000 - 56 - 8 * Real.logb 2 t := by
    have hmnτ : (100000000000000000000 : ℝ) * n ≤ (m : ℝ) * n / τ := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [hτ_m, hn_pos]
    have hdiv480 : (m : ℝ) * n / (480 * τ) = ((m : ℝ) * n / τ) / 480 := by ring
    have hw_big : (100000000000000000 : ℝ) * n ≤ w := by
      linarith only [hmnτ, hw_ge, hdiv480, hn_pos]
    linarith only [hw_big, hlog_le, hn_big]
  have hw_div : (m : ℝ) * n / (480000000 * τ) ≤ (w : ℝ) / 1000000 := by
    have h : (m : ℝ) * n / (480000000 * τ) = ((m : ℝ) * n / (480 * τ)) / 1000000 := by ring
    linarith only [h, hw_ge]
  calc (m : ℝ) * n / (19200000000000 * ε ^ 2 * τ)
      = (1 / (40000 * ε ^ 2)) * ((m : ℝ) * n / (480000000 * τ)) := by
        field_simp [hε_pos.ne', (show (0 : ℝ) < τ by linarith).ne']; ring
    _ ≤ (t : ℝ) * ((w : ℝ) / 1000000) :=
        mul_le_mul ht_ge hw_div (by positivity) ht_pos.le
    _ ≤ (t : ℝ) * ((w : ℝ) / 500000 - 56 - 8 * Real.logb 2 t) :=
        mul_le_mul_of_nonneg_left hmargin ht_pos.le
    _ ≤ S := hlb

/-- Helper for Regime 2b (`τ < 2560000 * n`) of **Theorem 6.6**: embeds a single `FixedWeightInd`
instance (`t = 1`, `d_dum = b`) to prove `m / (4 * 10^16) ≤ S`. -/
private theorem triangle_counting_regime2b {σ : Type*} {n m S : ℕ} {τ ε : ℝ}
    (hm_le : m ≤ n ^ 2)
    (hτ_lo : 1 ≤ τ)
    (hτ_hi : τ ≤ (1 / 100000000000000000000 : ℝ) * min (m : ℝ) ((n : ℝ) ^ 3 / m))
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1600)
    (hτ_small : τ < 2560000 * n)
    (μ : Randomized σ (Fin n × Fin n) ℝ)
    (hspace : μ.SpaceLE m S) (hsol : μ.Solves (1 / 1000) (TriangleCountingRel n τ ε) m) :
    (m : ℝ) / 40000000000000000 ≤ S := by
  have hτ_m : τ ≤ (1 / 100000000000000000000 : ℝ) * m :=
    hτ_hi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hτ_n3 : τ ≤ (1 / 100000000000000000000 : ℝ) * ((n : ℝ) ^ 3 / m) :=
    hτ_hi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hm_big : (100000000000000000000 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn_big : (10000000000 : ℝ) ≤ n := by
    have hm_leR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_nat : 10000000000 ≤ n := by exact_mod_cast hn_big
  have hn_pos : (0 : ℝ) < n := by linarith
  let a : ℕ := min (Nat.floor τ) (n / 4)
  have ha_ge1 : 1 ≤ a := by
    have h1 : 1 ≤ Nat.floor τ := Nat.le_floor (by simpa using hτ_lo)
    have h2 : 1 ≤ n / 4 := by omega
    exact le_min h1 h2
  have ha_le_n4 : a ≤ n / 4 := min_le_right _ _
  have ha_le_τ : (a : ℝ) ≤ τ := by
    have : a ≤ Nat.floor τ := min_le_left _ _
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  let b : ℕ := Nat.floor (τ / a)
  have hb_ge1 : 1 ≤ b := Nat.le_floor (by simpa using (one_le_div ha_pos).mpr ha_le_τ)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hab_le_τ : (a : ℝ) * b ≤ τ := by
    have h := (le_div_iff₀ ha_pos).mp (Nat.floor_le (by positivity) : (b : ℝ) ≤ τ / a)
    linarith
  have hab_ge_half : τ / 2 ≤ (a : ℝ) * b := by
    have hlt := Nat.lt_floor_add_one (τ / a)
    have hb1R : (1 : ℝ) ≤ b := by exact_mod_cast hb_ge1
    have h1 : τ / a ≤ 2 * (b : ℝ) := by linarith
    have h2 := (div_le_iff₀ ha_pos).mp h1
    linarith
  have hb_le_const : (b : ℝ) ≤ 12800000 := by
    by_cases hfl : Nat.floor τ ≤ n / 4
    · have ha_eq : a = Nat.floor τ := min_eq_left hfl
      have hlt : τ < (a : ℝ) + 1 := by rw [ha_eq]; exact Nat.lt_floor_add_one τ
      have hdiv : τ / a < 2 := by
        rw [div_lt_iff₀ ha_pos]
        have : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha_ge1
        linarith
      have : (b : ℝ) ≤ τ / a := Nat.floor_le (by positivity)
      linarith
    · have ha_eq : a = n / 4 := min_eq_right (Nat.le_of_not_ge hfl)
      have ha_ge_n5 : (n : ℝ) / 5 ≤ a := by
        have : n ≤ 5 * (n / 4) := by omega
        have : (n : ℝ) ≤ 5 * (n / 4 : ℕ) := by exact_mod_cast this
        rw [ha_eq]; linarith
      have h1 : (b : ℝ) ≤ τ / a := Nat.floor_le (by positivity)
      have h2 : τ / a ≤ 5 * τ / n := by
        rw [div_le_div_iff₀ ha_pos hn_pos]; nlinarith
      have h3 : 5 * τ / n ≤ 12800000 := by
        rw [div_le_iff₀ hn_pos]; linarith
      linarith
  -- Choose `k = ⌊√(m / (64 * b))⌋`, `w = k² / 10`.
  let k : ℕ := Nat.floor (Real.sqrt ((m : ℝ) / (64 * b)))
  let w : ℕ := k * k / 10
  have hmb_big : (10000000000 : ℝ) ≤ (m : ℝ) / (64 * b) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsqrt_ge : (100000 : ℝ) ≤ Real.sqrt ((m : ℝ) / (64 * b)) := by
    calc (100000 : ℝ) = Real.sqrt (100000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((m : ℝ) / (64 * b)) := Real.sqrt_le_sqrt (by linarith)
  have hk_ge : 100000 ≤ k := Nat.le_floor hsqrt_ge
  have hk_le : (k : ℝ) ≤ Real.sqrt ((m : ℝ) / (64 * b)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (m : ℝ) / (64 * b) := by
    calc (k : ℝ) ^ 2 ≤ Real.sqrt ((m : ℝ) / (64 * b)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
      _ = (m : ℝ) / (64 * b) := Real.sq_sqrt (by positivity)
  have hk_ge_half : Real.sqrt ((m : ℝ) / (64 * b)) / 2 ≤ k := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt ((m : ℝ) / (64 * b)))
    have hkR : (100000 : ℝ) ≤ k := by exact_mod_cast hk_ge
    linarith
  have hk_sq_ge : (m : ℝ) / (256 * b) ≤ (k : ℝ) ^ 2 := by
    calc (m : ℝ) / (256 * b)
        = (Real.sqrt ((m : ℝ) / (64 * b)) / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge_half 2
  have hw_ge1 : 1 ≤ w := by
    have : 10 ≤ k * k := by nlinarith
    exact Nat.div_pos this (by norm_num)
  have h2w : 2 * w ≤ k * k := by omega
  have hw_ge : (m : ℝ) / (5120 * b) ≤ w := by
    have h1 : k * k ≤ 10 * w + 9 := by
      have := Nat.div_add_mod (k * k) 10
      have := Nat.mod_lt (k * k) (by norm_num : 0 < 10)
      omega
    have h2 : (k : ℝ) ^ 2 ≤ 10 * (w : ℝ) + 9 := by
      have hcast : ((k * k : ℕ) : ℝ) ≤ ((10 * w + 9 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hcast; linarith
    have hkR : (100000 : ℝ) ≤ k := by exact_mod_cast hk_ge
    have h9 : (9 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by nlinarith only [hkR]
    have h5120 : (m : ℝ) / (5120 * b) = ((m : ℝ) / (256 * b)) / 20 := by ring
    linarith only [h2, hk_sq_ge, h9, h5120]
  -- Check vertex budget `a + 2 * 1 * b * k + 2 * b ≤ n`.
  have hV : a + 2 * 1 * b * k + 2 * b ≤ n := by
    have hbm_le : (b : ℝ) * m ≤ (n : ℝ) ^ 2 := by
      by_cases hfl : Nat.floor τ ≤ n / 4
      · have ha_eq : a = Nat.floor τ := min_eq_left hfl
        have hb1 : b = 1 := by
          have hlt : τ < (a : ℝ) + 1 := by rw [ha_eq]; exact Nat.lt_floor_add_one τ
          have hdiv : τ / a < 2 := by
            rw [div_lt_iff₀ ha_pos]
            have : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha_ge1
            linarith only [hlt, this]
          have hb_lt2 : b < 2 := Nat.floor_lt (by positivity) |>.mpr hdiv
          omega
        rw [hb1, Nat.cast_one, one_mul]
        exact_mod_cast hm_le
      · have ha_eq : a = n / 4 := min_eq_right (Nat.le_of_not_ge hfl)
        have ha_ge_n5 : (n : ℝ) / 5 ≤ a := by
          have : n ≤ 5 * (n / 4) := by omega
          have : (n : ℝ) ≤ 5 * (n / 4 : ℕ) := by exact_mod_cast this
          rw [ha_eq]; linarith only [this]
        have hb_le_5τ : (b : ℝ) ≤ 5 * τ / n := by
          have h1 : (b : ℝ) ≤ τ / a := Nat.floor_le (by positivity)
          have h2 : τ / a ≤ 5 * τ / n := by
            rw [div_le_div_iff₀ ha_pos hn_pos]; nlinarith only [ha_ge_n5, hτ_lo]
          linarith only [h1, h2]
        have h1 : (b : ℝ) * m ≤ 5 * τ * m / n := by
          have h := mul_le_mul_of_nonneg_right hb_le_5τ hm_pos.le
          have hsimp : 5 * τ / (n : ℝ) * m = 5 * τ * m / n := by ring
          linarith only [h, hsimp]
        have h2 : τ * m ≤ (1 / 100000000000000000000 : ℝ) * (n : ℝ) ^ 3 := by
          have h := mul_le_mul_of_nonneg_right hτ_n3 hm_pos.le
          have hsimp : (1 / 100000000000000000000 : ℝ) * ((n : ℝ) ^ 3 / m) * m =
              (1 / 100000000000000000000 : ℝ) * (n : ℝ) ^ 3 := by field_simp [hm_pos.ne']
          linarith only [h, hsimp]
        have h3 : 5 * τ * m / n ≤ (5 / 100000000000000000000 : ℝ) * (n : ℝ) ^ 2 := by
          rw [div_le_iff₀ hn_pos]
          have hn3 : (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 := by ring
          linarith only [h2, hn3]
        have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        linarith only [h1, h3, hn2]
    have h2bk_le : 2 * (b : ℝ) * k ≤ (n : ℝ) / 4 := by
      have hsq : (2 * (b : ℝ) * k) ^ 2 ≤ ((n : ℝ) / 4) ^ 2 := by
        have h16 : (b : ℝ) * m / 16 ≤ ((n : ℝ) / 4) ^ 2 := by
          have h : ((n : ℝ) / 4) ^ 2 = (n : ℝ) ^ 2 / 16 := by ring
          linarith only [h, hbm_le]
        calc (2 * (b : ℝ) * k) ^ 2 = 4 * (b : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
          _ ≤ 4 * (b : ℝ) ^ 2 * ((m : ℝ) / (64 * b)) :=
              mul_le_mul_of_nonneg_left hk_sq_le (by positivity)
          _ = (b : ℝ) * m / 16 := by field_simp [hb_pos.ne']; ring
          _ ≤ ((n : ℝ) / 4) ^ 2 := h16
      nlinarith only [hsq, hn_pos, hb_pos, Nat.cast_nonneg (α := ℝ) k]
    have ha_leR : (a : ℝ) ≤ (n : ℝ) / 4 := by
      have : 4 * a ≤ n := by omega
      have : (4 : ℝ) * a ≤ n := by exact_mod_cast this
      linarith only [this]
    have hnat : ((a + 2 * 1 * b * k + 2 * b : ℕ) : ℝ) ≤ n := by
      push_cast; linarith only [ha_leR, h2bk_le, hb_le_const, hn_big]
    exact_mod_cast hnat
  -- Check edge budget `1 * b * w + (2 * 1 * b * a + b * (1 + 2 * a)) ≤ m`.
  have hE : 1 * b * w + (2 * 1 * b * a + b * (1 + 2 * a)) ≤ m := by
    have hw_le : (w : ℝ) ≤ (k : ℝ) ^ 2 / 10 := by
      have : 10 * w ≤ k * k := Nat.mul_div_le (k * k) 10
      have hcast : ((10 * w : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith only [hcast]
    have h1 : (b : ℝ) * w ≤ (m : ℝ) / 640 := by
      calc (b : ℝ) * w ≤ (b : ℝ) * ((k : ℝ) ^ 2 / 10) :=
            mul_le_mul_of_nonneg_left hw_le hb_pos.le
        _ ≤ (b : ℝ) * (((m : ℝ) / (64 * b)) / 10) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk_sq_le (by norm_num)) hb_pos.le
        _ = (m : ℝ) / 640 := by field_simp [hb_pos.ne']; ring
    have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha_ge1
    have h2 : (2 * (b : ℝ) * a + b * (1 + 2 * a)) ≤ 5 * τ := by
      nlinarith only [hab_le_τ, ha1, hb_pos]
    have hsum : ((1 * b * w + (2 * 1 * b * a + b * (1 + 2 * a)) : ℕ) : ℝ) ≤ m := by
      push_cast; linarith only [h1, h2, hτ_m, hm_pos]
    exact_mod_cast hsum
  -- Reduce single-instance `FixedWeightInd (k * k) w` to `μ` via Yao averaging (`G = Set.univ`).
  let uA : FixedWeightVec (k * k) w → List (Fin n × Fin n) :=
    fun S ↦ triAliceStream (t := 1) (d_dum := b) hV (fun _ ↦ S)
  let vB : Fin (k * k) → List (Fin n × Fin n) :=
    fun ℓ ↦ triBobStream (t := 1) (d_dum := b) hV (fun _ ↦ ℓ)
  let dec : ℝ → Bool := fun est ↦ decide ((3 / 2 : ℝ) * (a : ℝ) * b ≤ est)
  obtain ⟨π, hr1, hal, hcc, herr⟩ := exists_oneWayProtocol_of_streaming
    (R_c := fun S ℓ res ↦ res = FixedWeightInd (k * k) w S ℓ) μ hspace hsol
    (indDist hw_ge1 h2w) uA vB dec
    (fun S ℓ ↦ by
      rw [List.length_append, length_triAliceStream, length_triBobStream]
      exact hE)
    Set.univ (by norm_num) le_rfl (by simp) fun S ℓ _ est htri ↦ by
      have hT := triangleCount_triStream (t := 1) (d_dum := b) hV (fun _ ↦ S) (fun _ ↦ ℓ)
      have hcard : (Finset.univ.filter fun _ : Fin 1 ↦
            FixedWeightInd (k * k) w S ℓ = true).card =
          if FixedWeightInd (k * k) w S ℓ = true then 1 else 0 := by
        cases FixedWeightInd (k * k) w S ℓ <;> simp
      rw [hcard] at hT
      cases hb_val : FixedWeightInd (k * k) w S ℓ
      · simp only [hb_val, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add] at hT
        have hTR : (triangleCount n (uA S ++ vB ℓ) : ℝ) = (a : ℝ) * b := by
          change (triangleCount n (triAliceStream (t := 1) (d_dum := b) hV (fun _ ↦ S) ++
            triBobStream (t := 1) (d_dum := b) hV (fun _ ↦ ℓ)) : ℝ) = _
          rw [hT]; push_cast; rfl
        have hest := htri ⟨by linarith, by linarith⟩
        rw [hTR, abs_le] at hest
        have hlt : est < (3 / 2 : ℝ) * (a : ℝ) * b := by nlinarith
        exact decide_eq_false (not_le.mpr hlt)
      · simp only [hb_val, ↓reduceIte, mul_one] at hT
        have hTR : (triangleCount n (uA S ++ vB ℓ) : ℝ) = 2 * ((a : ℝ) * b) := by
          change (triangleCount n (triAliceStream (t := 1) (d_dum := b) hV (fun _ ↦ S) ++
            triBobStream (t := 1) (d_dum := b) hV (fun _ ↦ ℓ)) : ℝ) = _
          rw [hT]; push_cast; ring
        have hest := htri ⟨by linarith, by linarith⟩
        rw [hTR, abs_le] at hest
        have hge : (3 / 2 : ℝ) * (a : ℝ) * b ≤ est := by nlinarith
        exact decide_eq_true hge
  have hsuc : (501 / 1000 : ℝ) ≤
      π.successProb (indDist hw_ge1 h2w) (fun S ℓ res ↦ res = FixedWeightInd (k * k) w S ℓ) := by
    have h := (π.errorProb_le_iff_successProb_ge (indDist hw_ge1 h2w)
      (fun S ℓ res ↦ res = FixedWeightInd (k * k) w S ℓ) (1 / 1000)).mp (by linarith)
    linarith
  have hlb := (ind_info_lb hw_ge1 h2w π hr1 hal hsuc).trans
    (π.infoCost_le_commCost (indDist hw_ge1 h2w))
  rw [hcc] at hlb
  have hw_m : (m : ℝ) / 40000000000000000 ≤ (w : ℝ) / 500000 := by
    have h1 : (m : ℝ) / (5120 * 12800000) ≤ (m : ℝ) / (5120 * b) :=
      div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith only [hb_le_const])
    have h2 : (m : ℝ) / 40000000000000000 ≤ ((m : ℝ) / (5120 * 12800000)) / 500000 := by
      have h : ((m : ℝ) / (5120 * 12800000)) / 500000 = (m : ℝ) / 32768000000000000 := by ring
      linarith only [h, hm_pos]
    linarith only [h1, h2, hw_ge]
  exact hw_m.trans hlb

/-- **Theorem 6.6 (`thm:tricount_lb`, `6x2-triangle_counting.tex:13-15`)**: for any `n, m` with
`m ≤ n²`, `1 ≤ τ ≤ 10⁻²⁰ · min(m, n³ / m)`, and `ε ∈ (0, 1 / 1600]`, any single-pass randomized
streaming algorithm answering `TriangleCountingRel n τ ε` with probability `≥ 0.999` on edge
streams of length `≤ m` requires at least `min(m, m n / (ε² τ)) / (4 · 10¹⁶)` bits of space. -/
theorem triangle_counting_space_lb {σ : Type*} {n m S : ℕ} {τ ε : ℝ}
    (hm_le : m ≤ n ^ 2)
    (hτ_lo : 1 ≤ τ)
    (hτ_hi : τ ≤ (1 / 100000000000000000000 : ℝ) * min (m : ℝ) ((n : ℝ) ^ 3 / m))
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1600)
    (μ : Randomized σ (Fin n × Fin n) ℝ)
    (hspace : μ.SpaceLE m S) (hsol : μ.Solves (1 / 1000) (TriangleCountingRel n τ ε) m) :
    min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) / 40000000000000000 ≤ S := by
  by_cases hreg : (n : ℝ) ≤ ε ^ 2 * τ
  · -- Regime 1: `ε² τ ≥ n`.
    have hlb := triangle_counting_regime1 hm_le hτ_lo hτ_hi hε_pos hε_hi hreg μ hspace hsol
    have hmin : min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) / 40000000000000000 ≤
        (m : ℝ) * n / (19200000000000 * ε ^ 2 * τ) := by
      have h1 : min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) ≤ (m : ℝ) * n / (ε ^ 2 * τ) :=
        min_le_right _ _
      have h2 : (m : ℝ) * n / (ε ^ 2 * τ) / 40000000000000000 ≤
          (m : ℝ) * n / (19200000000000 * ε ^ 2 * τ) := by
        rw [div_div]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hpos : (0 : ℝ) < ε ^ 2 * τ := by positivity
        nlinarith
      linarith
    exact hmin.trans hlb
  · push Not at hreg
    by_cases hτ_large : 2560000 * (n : ℝ) ≤ τ
    · -- Regime 2a: `ε² τ < n` and `τ ≥ 2560000 n`; weaken `ε` to `ε' = √(n / τ)`.
      let ε' : ℝ := Real.sqrt ((n : ℝ) / τ)
      have hn_pos : (0 : ℝ) < n := by
        have hτ_m : τ ≤ (1 / 100000000000000000000 : ℝ) * m :=
          hτ_hi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        have hm_pos : (0 : ℝ) < m := by linarith
        have hm_leR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hε'_pos : 0 < ε' := Real.sqrt_pos.mpr (div_pos hn_pos (by linarith))
      have hε'_sq : ε' ^ 2 = (n : ℝ) / τ := Real.sq_sqrt (div_nonneg hn_pos.le (by linarith))
      have hε_le_ε' : ε ≤ ε' := by
        have hsq : ε ^ 2 ≤ ε' ^ 2 := by
          rw [hε'_sq, le_div_iff₀ (by linarith)]; exact hreg.le
        nlinarith
      have hε'_hi : ε' ≤ 1 / 1600 := by
        have hsq : ε' ^ 2 ≤ (1 / 1600 : ℝ) ^ 2 := by
          rw [hε'_sq, div_le_iff₀ (by linarith)]; linarith
        nlinarith
      have hreg' : (n : ℝ) ≤ ε' ^ 2 * τ := by
        rw [hε'_sq, div_mul_cancel₀ _ (by linarith)]
      have hsol' : μ.Solves (1 / 1000) (TriangleCountingRel n τ ε') m := fun s hs ↦ by
        have hsub : {A : Algorithm σ (Fin n × Fin n) ℝ | ¬TriangleCountingRel n τ ε' s (A.run s)} ⊆
            {A | ¬TriangleCountingRel n τ ε s (A.run s)} :=
          fun A hA hR ↦ hA (triangleCountingRel_mono hε_le_ε' hR)
        exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono hsub)).trans (hsol s hs)
      have hlb := triangle_counting_regime1 hm_le hτ_lo hτ_hi hε'_pos hε'_hi hreg' μ hspace hsol'
      have hsimp : (m : ℝ) * n / (19200000000000 * ε' ^ 2 * τ) = (m : ℝ) / 19200000000000 := by
        rw [hε'_sq]
        have hτ0 : τ ≠ 0 := by linarith
        field_simp [hτ0, hn_pos.ne']
      rw [hsimp] at hlb
      have hmin : min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) / 40000000000000000 ≤
          (m : ℝ) / 19200000000000 := by
        have h1 : min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) ≤ (m : ℝ) := min_le_left _ _
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      exact hmin.trans hlb
    · -- Regime 2b: `τ < 2560000 n`.
      push Not at hτ_large
      have hlb := triangle_counting_regime2b hm_le hτ_lo hτ_hi hε_pos hε_hi hτ_large μ hspace hsol
      have hmin : min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) / 40000000000000000 ≤
          (m : ℝ) / 40000000000000000 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      exact hmin.trans hlb

end TriangleCounting

end

end Papers.arxiv_2607_07396
