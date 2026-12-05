module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.KubiliusSieve
public import Papers.arxiv_2611_13753.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Geometric
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Kubilius Total-Variation Model and Moment Transfer

Specializes the Kubilius total-variation bound to $y(x) = x^{1/\log_3 x}$, establishes the
asymptotic smallness corollaries (`eq:TVfirst`, `eq:TVsecond`), pushes forward the geometric
model to the independent Bernoulli indicator model, and derives the bounded first- and
second-moment expectation transfer bounds under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory ArithmeticFunction
open scoped BigOperators ENNReal Topology unitInterval

namespace ProbabilityTheory

private lemma card_good_five_eighths_le {x y : ℝ} (hx2 : 2 ≤ x) (hy2 : 2 ≤ y)
    (hu : (10 ^ 12 : ℝ) ≤ Real.log x / Real.log y)
    (hreg : 4 * Real.log y < Real.log (Real.log x / Real.log y)) :
    let G := ((Finset.Icc 1 ⌊x ^ (5 / 8 : ℝ)⌋₊).filter
      (fun m ↦ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)).image (primeValVec y)
    (G.card : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
  intro G
  set u := Real.log x / Real.log y
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) Nat.exp_half_le_two
  have hlogy : 1 / 2 ≤ Real.log y := hlog2.trans (Real.log_le_log two_pos hy2)
  have hu_pos : 0 < u := by linarith
  have hx1 : 1 ≤ x := by linarith
  set B : ℕ := ⌊Real.log x / Real.log 2⌋₊ + 1
  have hsub_fun : G ⊆ (Finset.univ.image (fun (f : ↥(Nat.primesLE ⌊y⌋₊) → Fin B) ↦
      fun p ↦ (f p).1)) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hmI, _⟩
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hmI).1
    have hm_le_x : (m : ℝ) ≤ x := ((Nat.le_floor_iff (by positivity)).mp
      (Finset.mem_Icc.mp hmI).2).trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
    have hlt_B : ∀ p : ↥(Nat.primesLE ⌊y⌋₊), primeValVec y m p < B := by
      intro p
      have hpow : (2 : ℝ) ^ (m.factorization p.1) ≤ x := by
        have h1 : (2 : ℝ) ^ (m.factorization p.1) ≤ ((p.1 : ℝ) ^ (m.factorization p.1)) :=
          pow_le_pow_left₀ zero_le_two (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2) _
        have h2 : ((p.1 ^ m.factorization p.1 : ℕ) : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p.1))
        exact h1.trans (by exact_mod_cast h2.trans hm_le_x)
      have hlog_pow : ((m.factorization p.1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
      have hle_fl := Nat.le_floor ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog_pow)
      rw [primeValVec_apply]; omega
    exact Finset.mem_image.mpr ⟨fun p ↦ ⟨primeValVec y m p, hlt_B p⟩, Finset.mem_univ _, rfl⟩
  have hcard_le : G.card ≤ B ^ (Nat.primesLE ⌊y⌋₊).card :=
    (Finset.card_le_card hsub_fun).trans (Finset.card_image_le.trans (by simp [Fintype.card_pi]))
  have hp_card : (Nat.primesLE ⌊y⌋₊).card ≤ ⌊y⌋₊ :=
    (Finset.card_le_card (t := Finset.Icc 1 ⌊y⌋₊) fun p hp ↦ Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩).trans (by simp)
  have hlogx_eq : Real.log x = u * Real.log y := by simp only [u]; field_simp [hlogy_pos.ne']
  have hlogx_ge : (1 / 2 : ℝ) * u ≤ Real.log x := by
    rw [hlogx_eq]; exact (mul_le_mul_of_nonneg_right hlogy hu_pos.le).trans_eq (by ring)
  have hlogx_nn : (0 : ℝ) ≤ Real.log x := by linarith
  have hB_le : (B : ℝ) ≤ 3 * Real.log x := by
    have hfl_le : (⌊Real.log x / Real.log 2⌋₊ : ℝ) ≤ 2 * Real.log x := by
      have hfl0 := Nat.floor_le (div_nonneg hlogx_nn (Real.log_pos one_lt_two).le)
      have hdiv2 : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
        rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
      linarith
    have h1lx : 1 ≤ Real.log x := by linarith
    push_cast [B]; linarith
  have hy_lt : y < u ^ (1 / 4 : ℝ) := by
    rw [← Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos hu_pos _), Real.log_rpow hu_pos]
    linarith
  have hG_rpow : (G.card : ℝ) ≤ Real.exp (y * Real.log (3 * Real.log x)) := by
    have h1 : (G.card : ℝ) ≤ (B : ℝ) ^ ⌊y⌋₊ :=
      (Nat.cast_le.mpr hcard_le).trans
        (by exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) hp_card)
    have h3lx_pos : 0 < 3 * Real.log x := by linarith
    have h2 : (B : ℝ) ^ ⌊y⌋₊ ≤ (3 * Real.log x) ^ y :=
      (pow_le_pow_left₀ (by positivity) hB_le _).trans (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.floor_le (by linarith)))
    refine h1.trans (h2.trans_eq ?_)
    rw [Real.rpow_def_of_pos h3lx_pos, mul_comm]
  have hexp_cmp : y * Real.log (3 * Real.log x) ≤ (1 / 16 : ℝ) * Real.log x := by
    have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith)
    have hlog_sub : Real.log x ≤ u * (Real.log u / 4) := by
      rw [hlogx_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
    have hlu_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have h3lx : 3 * Real.log x ≤ u ^ (2 : ℕ) :=
      (mul_le_mul_of_nonneg_left hlog_sub (by norm_num)).trans (by
        calc (3 : ℝ) * (u * (Real.log u / 4)) = (3 / 4 : ℝ) * (u * Real.log u) := by ring
          _ ≤ 1 * (u * u) := mul_le_mul (by norm_num)
              (mul_le_mul_of_nonneg_left hlu_le hu_pos.le) (by positivity) zero_le_one
          _ = u ^ (2 : ℕ) := by ring)
    have hlog3lx : Real.log (3 * Real.log x) ≤ 2 * Real.log u := by
      have h := Real.log_le_log (by linarith) h3lx
      rw [Real.log_pow] at h; norm_num at h; exact h
    have hlu_le_u14 : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hu_pos] at this; linarith
    have hu12 : 10 ^ 6 ≤ u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_mul hu_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith
    have hprod : y * Real.log (3 * Real.log x) ≤ 8 * u ^ (1 / 2 : ℝ) := by
      have hlog3lx_nn : 0 ≤ Real.log (3 * Real.log x) := Real.log_nonneg (by linarith)
      have h2 : y * Real.log (3 * Real.log x) ≤ u ^ (1 / 4 : ℝ) * (8 * u ^ (1 / 4 : ℝ)) :=
        mul_le_mul hy_lt.le (hlog3lx.trans (by linarith)) hlog3lx_nn (Real.rpow_nonneg hu_pos.le _)
      exact h2.trans_eq (by
        rw [show u ^ (1 / 4 : ℝ) * (8 * u ^ (1 / 4 : ℝ)) =
          8 * (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hu_pos,
          show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num])
    have hu_le : 8 * u ^ (1 / 2 : ℝ) ≤ (1 / 32 : ℝ) * u := by
      have h1 : 256 * u ^ (1 / 2 : ℝ) ≤ u :=
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)).trans_eq
          (by rw [← Real.rpow_add hu_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one])
      linarith
    linarith
  exact hG_rpow.trans ((Real.exp_le_exp.mpr hexp_cmp).trans_eq (by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]))

private lemma kubilius_tvDist_large_u {x y : ℝ} (hx2 : 2 ≤ x) (hy2 : 2 ≤ y)
    (hu : (10 ^ 12 : ℝ) ≤ Real.log x / Real.log y) :
    kubiliusTV x y ≤
      (16 * Real.exp 170 + 10) *
        (Real.exp (-(1 / 300 : ℝ) * (Real.log x / Real.log y) *
          Real.log (Real.log x / Real.log y)) + x ^ (-(1 / 2 : ℝ))) := by
  set u := Real.log x / Real.log y
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) Nat.exp_half_le_two
  have hlogy : 1 / 2 ≤ Real.log y := hlog2.trans (Real.log_le_log two_pos hy2)
  have hu_pos : 0 < u := by linarith
  have hx_ge : (2 : ℝ) ^ (10 ^ 12 : ℕ) ≤ x := by
    have hlogx : ((10 ^ 12 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
      have : Real.log x = u * Real.log y := by simp only [u]; field_simp [hlogy_pos.ne']
      rw [this]
      exact mul_le_mul (by exact_mod_cast hu) (Real.log_le_log two_pos hy2)
        (Real.log_pos one_lt_two).le (by positivity)
    rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
    exact hlogx
  have hx_large : (10 ^ 100 : ℝ) ≤ x := by
    have h1 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
    have h2 : ((10 : ℝ) ^ 3) ^ 40 ≤ ((2 : ℝ) ^ 10) ^ 40 := pow_le_pow_left₀ (by positivity) h1 40
    have h3 : (10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ 400 ≤ (2 : ℝ) ^ (10 ^ 12 : ℕ) := pow_le_pow_right₀ one_le_two (by norm_num)
    exact (h3.trans (by simpa [← pow_mul] using h2)).trans (h4.trans hx_ge)
  have hx1 : 1 ≤ x := by linarith
  have hfx_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hfx_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
  let b₀ : ℕ := ⌊u / 128⌋₊
  have hb₀_ge : 120000 ≤ b₀ := Nat.le_floor (by norm_num; linarith)
  have hb₀_lo : u / 130 ≤ (b₀ : ℝ) := by linarith [Nat.lt_floor_add_one (u / 128)]
  have hb₀_hi : 4 * (b₀ : ℝ) + 9 ≤ u / 16 := by
    have hfl : (b₀ : ℝ) ≤ u / 128 := Nat.floor_le (by positivity)
    linarith
  set D : ℝ := y ^ (4 * (b₀ : ℝ) + 9)
  have hD_le : D ≤ x ^ (1 / 16 : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hb₀_hi).trans_eq ?_
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1; simp only [u]; field_simp [hlogy_pos.ne']
  set θ := ∑ k ∈ Finset.range (Nat.brunLadderLength y),
    Finset.brunTheta (fun d : ℕ ↦ 1 / (d : ℝ)) 2 (Nat.brunLadderStep ∅ y k) (b₀ + k)
  have hθ_pair := sum_brunTheta_order_le hy2 hb₀_ge
  have hθ_exp : (85 ^ 2 / (b₀ : ℝ)) ^ b₀ ≤ Real.exp (-(1 / 300 : ℝ) * u * Real.log u) := by
    have hbratio : u ^ (1 / 2 : ℝ) ≤ (b₀ : ℝ) / 85 ^ 2 := by
      have h1 : (85 : ℝ) ^ 2 * 130 ≤ u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul hu_pos.le]; norm_num; linarith
      have h2 : (85 : ℝ) ^ 2 * 130 * u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le (1 / 2 : ℝ))
      have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [le_div_iff₀ (by positivity)]
      linarith [hb₀_lo, h2, hsq]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (85 ^ 2 / (b₀ : ℝ)) ≤ -(1 / 2 : ℝ) * Real.log u := by
      rw [Real.log_div (by positivity) (by positivity), ← neg_sub,
        ← Real.log_div (by positivity) (by positivity), neg_mul]
      exact neg_le_neg (by
        simpa [Real.log_rpow hu_pos] using Real.log_le_log (Real.rpow_pos_of_pos hu_pos _) hbratio)
    have h1 := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg b₀)
    have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hb₀_lo hlu_nn]
  have hθ_bound : θ ≤ 2 * Real.exp 170 * Real.exp (-(1 / 300 : ℝ) * u * Real.log u) :=
    (show θ ≤ 2 * Real.exp 170 * (85 ^ 2 / (b₀ : ℝ)) ^ b₀ from hθ_pair.1).trans
      (mul_le_mul_of_nonneg_left hθ_exp (by positivity))
  set V := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))
  have hV_nn : 0 ≤ V := Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2; linarith
  have hV_le1 : V ≤ 1 := (Finset.prod_le_prod₀ (fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2; linarith)
    (fun p _ ↦ sub_le_self _ (by positivity))).trans_eq Finset.prod_const_one
  have hgood_bound : ∀ (M_exp : ℝ), M_exp ≤ 5 / 8 →
      ∀ (G : Finset (↥(Nat.primesLE ⌊y⌋₊) → ℕ)),
      (∀ v ∈ G, (valProd y v : ℝ) ≤ x ^ M_exp) →
      ∑ v ∈ G, |((unifIntMeasure x).map (primeValVec y)).real {v} -
          (geomPrimeMeasure y).real {v}| ≤
        4 * θ + (G.card : ℝ) * (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x) := by
    intro M_exp hM_le G hG_mem
    have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun k _ ↦
      Finset.brunTheta_nonneg 2 (fun p _ ↦ by positivity) (b₀ + k)
    have hsingle : ∀ v ∈ G,
        |((unifIntMeasure x).map (primeValVec y)).real {v} - (geomPrimeMeasure y).real {v}| ≤
          4 * θ * (geomPrimeMeasure y).real {v} + (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x) := by
      intro v hv
      set m := valProd y v; have hm_pos : 0 < m := valProd_pos y v
      have hm_le : (m : ℝ) ≤ x ^ (5 / 8 : ℝ) :=
        (hG_mem v hv).trans (Real.rpow_le_rpow_of_exponent_le hx1 hM_le)
      set N := ⌊x⌋₊ / m
      have hN_ge : x ^ (3 / 8 : ℝ) / 4 ≤ (N : ℝ) := by
        have hm_cast : (0 : ℝ) < m := by exact_mod_cast hm_pos
        have h1 : (⌊x⌋₊ : ℝ) / (m : ℝ) - 1 ≤ (N : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hm_cast]
          exact_mod_cast (Nat.lt_mul_div_succ ⌊x⌋₊ hm_pos).le.trans_eq (mul_comm _ _)
        have h2 : x ^ (3 / 8 : ℝ) ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hm_cast]
          exact (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg (by linarith) _)).trans_eq (by
            rw [← Real.rpow_add (by linarith), show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num,
              Real.rpow_one])
        have h3 : x / (2 * (m : ℝ)) ≤ (⌊x⌋₊ : ℝ) / (m : ℝ) := by
          rw [← div_div]
          exact (div_le_div_iff_of_pos_right hm_cast).mpr hfx_ge
        have h4 : 4 ≤ x ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 8),
            ← Real.rpow_mul (by linarith), show (3 / 8 : ℝ) * 8 = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h3p : (10 ^ 100 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hx_large 3
          exact (by norm_num : (4 : ℝ) ^ (8 : ℕ) ≤ (10 ^ 100 : ℝ) ^ (3 : ℕ)).trans h3p
        have hxm : x / (2 * (m : ℝ)) = (x / (m : ℝ)) / 2 := by ring
        linarith
      have hDN : D ^ 2 < (N : ℝ) := by
        have hD2 : D ^ 2 ≤ x ^ (1 / 8 : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hD_le 2).trans_eq (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num)
        have hx14 : 4 < x ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4),
            ← Real.rpow_mul (by linarith)]; norm_num; linarith
        have hlt : x ^ (1 / 8 : ℝ) < x ^ (3 / 8 : ℝ) / 4 := by
          have hmul : x ^ (1 / 8 : ℝ) * 4 < x ^ (1 / 8 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_lt_mul_of_pos_left hx14 (Real.rpow_pos_of_pos (by linarith) _)
          have hadd : x ^ (1 / 8 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          linarith
        exact hD2.trans_lt (hlt.trans_le hN_ge)
      have hsieve := siftedSeqSum_const_one_abs_sub_le hy2 hb₀_ge hDN
      rw [map_unifIntMeasure_real_singleton hx1 v, geomPrimeMeasure_real_singleton y v]
      have hm_cast : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hN_le_div : (N : ℝ) ≤ (⌊x⌋₊ : ℝ) / (m : ℝ) := Nat.cast_div_le
      have hN_ge_div : (⌊x⌋₊ : ℝ) / (m : ℝ) - 1 ≤ (N : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hm_cast]
        exact_mod_cast (Nat.lt_mul_div_succ ⌊x⌋₊ hm_pos).le.trans_eq (mul_comm _ _)
      have hN_div_le : (N : ℝ) / (⌊x⌋₊ : ℝ) ≤ 1 / (m : ℝ) := by
        rw [div_le_div_iff₀ hfx_pos hm_cast, one_mul]
        exact (mul_le_mul_of_nonneg_right hN_le_div hm_cast.le).trans_eq
          (div_mul_cancel₀ _ hm_cast.ne')
      have hN_div_abs : |(N : ℝ) / (⌊x⌋₊ : ℝ) - 1 / (m : ℝ)| ≤ 1 / (⌊x⌋₊ : ℝ) := by
        rw [abs_le]
        have hlo : 1 / (m : ℝ) - 1 / (⌊x⌋₊ : ℝ) ≤ (N : ℝ) / (⌊x⌋₊ : ℝ) := by
          rw [div_sub_div _ _ hm_cast.ne' hfx_pos.ne',
            div_le_div_iff₀ (mul_pos hm_cast hfx_pos) hfx_pos]
          have h1' : (⌊x⌋₊ : ℝ) - (m : ℝ) ≤ (N : ℝ) * (m : ℝ) := by
            have := mul_le_mul_of_nonneg_right hN_ge_div hm_cast.le
            rw [sub_mul, div_mul_cancel₀ _ hm_cast.ne'] at this; linarith
          nlinarith
        exact ⟨by linarith, by linarith⟩
      have htri : |Nat.siftedSeqSum (fun _ ↦ 1) N (Nat.siftingPrimeProd ∅ y) / (⌊x⌋₊ : ℝ) -
            V / (m : ℝ)| ≤
          |Nat.siftedSeqSum (fun _ ↦ 1) N (Nat.siftingPrimeProd ∅ y) - (N : ℝ) * V| /
            (⌊x⌋₊ : ℝ) + |(N : ℝ) / (⌊x⌋₊ : ℝ) - 1 / (m : ℝ)| * V := by
        rw [show Nat.siftedSeqSum (fun _ ↦ 1) N (Nat.siftingPrimeProd ∅ y) / (⌊x⌋₊ : ℝ) -
              V / (m : ℝ) =
            (Nat.siftedSeqSum (fun _ ↦ 1) N (Nat.siftingPrimeProd ∅ y) - (N : ℝ) * V) /
              (⌊x⌋₊ : ℝ) + ((N : ℝ) / (⌊x⌋₊ : ℝ) - 1 / (m : ℝ)) * V by ring]
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_of_pos hfx_pos])
          (by rw [abs_mul, abs_of_nonneg hV_nn]))
      have hterm1 : |Nat.siftedSeqSum (fun _ ↦ 1) N (Nat.siftingPrimeProd ∅ y) - (N : ℝ) * V| /
            (⌊x⌋₊ : ℝ) ≤
          4 * θ * (V / (m : ℝ)) + x ^ (1 / 16 : ℝ) / (x / 2) := by
        have hs1 := div_le_div_of_nonneg_right hsieve hfx_pos.le
        have hmain_le : (4 * θ * (N : ℝ) * V) / (⌊x⌋₊ : ℝ) ≤ 4 * θ * (V / (m : ℝ)) := by
          rw [show (4 * θ * (N : ℝ) * V) / (⌊x⌋₊ : ℝ) = 4 * θ * V * ((N : ℝ) / (⌊x⌋₊ : ℝ)) by ring,
            show 4 * θ * (V / (m : ℝ)) = 4 * θ * V * (1 / (m : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hN_div_le (by positivity)
        have hD_div : D / (⌊x⌋₊ : ℝ) ≤ x ^ (1 / 16 : ℝ) / (x / 2) :=
          div_le_div₀ (Real.rpow_nonneg (by linarith) _) hD_le (by linarith) hfx_ge
        rw [add_div] at hs1; linarith
      have hterm2 : |(N : ℝ) / (⌊x⌋₊ : ℝ) - 1 / (m : ℝ)| * V ≤ 2 / x := by
        have h1 : 1 / (⌊x⌋₊ : ℝ) ≤ 2 / x := by rw [div_le_div_iff₀ hfx_pos (by linarith)]; linarith
        exact (mul_le_mul_of_nonneg_right (hN_div_abs.trans h1) hV_nn).trans
          (mul_le_of_le_one_right (by positivity) hV_le1)
      linarith
    calc ∑ v ∈ G,
          |((unifIntMeasure x).map (primeValVec y)).real {v} - (geomPrimeMeasure y).real {v}|
        ≤ ∑ v ∈ G, (4 * θ * (geomPrimeMeasure y).real {v} + (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x)) :=
          Finset.sum_le_sum hsingle
      _ = 4 * θ * (∑ v ∈ G, (geomPrimeMeasure y).real {v}) +
          (G.card : ℝ) * (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * θ + (G.card : ℝ) * (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x) := by
          have hG_le1 : ∑ v ∈ G, (geomPrimeMeasure y).real {v} ≤ 1 := by
            rw [← measureReal_finset_eq_sum (geomPrimeMeasure y) G]
            exact measureReal_le_one
          have h4θ : 4 * θ * ∑ v ∈ G, (geomPrimeMeasure y).real {v} ≤ 4 * θ :=
            mul_le_of_le_one_right (by positivity) hG_le1
          linarith only [h4θ]
  have hm_pv : Measurable (primeValVec y) := measurable_of_countable _
  have hprob_x : IsProbabilityMeasure ((unifIntMeasure x).map (primeValVec y)) :=
    (Measure.isProbabilityMeasure_map_iff hm_pv.aemeasurable).mpr inferInstance
  have hrem_x_fn : ∀ {G : Finset (↥(Nat.primesLE ⌊y⌋₊) → ℕ)}, (G.card : ℝ) ≤ x ^ (1 / 4 : ℝ) →
      (G.card : ℝ) * (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x) ≤ 4 * x ^ (-(1 / 2 : ℝ)) := by
    intro G hGc
    have h1 : x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x ≤ 4 * x ^ (-(15 / 16 : ℝ)) := by
      have h2x : 2 / x ≤ 2 * x ^ (-(15 / 16 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) zero_le_two
      have h16 : x ^ (1 / 16 : ℝ) / (x / 2) = 2 * x ^ (-(15 / 16 : ℝ)) := by
        rw [div_div_eq_mul_div, div_eq_mul_inv, mul_comm (x ^ (1 / 16 : ℝ)) 2, mul_assoc,
          ← Real.rpow_neg_one x, ← Real.rpow_add (by linarith)]; norm_num
      linarith
    calc (G.card : ℝ) * (x ^ (1 / 16 : ℝ) / (x / 2) + 2 / x)
        ≤ x ^ (1 / 4 : ℝ) * (4 * x ^ (-(15 / 16 : ℝ))) :=
          mul_le_mul hGc h1 (by positivity) (Real.rpow_nonneg (by linarith) _)
      _ = 4 * x ^ (-(11 / 16 : ℝ)) := by
          rw [← mul_assoc, mul_comm (x ^ (1 / 4 : ℝ)) 4, mul_assoc, ← Real.rpow_add (by linarith)]
          norm_num
      _ ≤ 4 * x ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  by_cases hreg : Real.log u ≤ 4 * Real.log y
  · set G := ((Finset.Icc 1 ⌊x ^ (1 / 4 : ℝ)⌋₊).filter
      (fun m ↦ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)).image (primeValVec y)
    have hG_mem : ∀ v ∈ G, (valProd y v : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      rcases Finset.mem_filter.mp hm with ⟨hmI, hm_sub⟩
      rw [valProd_primeValVec_eq (by have := (Finset.mem_Icc.mp hmI).1; omega) hm_sub]
      exact (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mp (Finset.mem_Icc.mp hmI).2
    have hG_card : (G.card : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans (by simp)))).trans
        (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have hbad : 1 - ∑ v ∈ G, (geomPrimeMeasure y).real {v} ≤
        Real.exp (-(1 / 300 : ℝ) * u * Real.log u) :=
      (bad_tail_geom_le_of_log_le hx2 hy2 hu hreg).trans (Real.exp_le_exp.mpr (by
        have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        nlinarith))
    have hgood := (hgood_bound (1 / 4) (by norm_num) G hG_mem).trans
      (add_le_add_right (hrem_x_fn hG_card) _)
    have htv := tvDist_half_le_sum_good_add_bad
      ((unifIntMeasure x).map (primeValVec y)) (geomPrimeMeasure y) G
    rw [kubiliusTV_def]
    have hexp_nn : 0 ≤ Real.exp (-(1 / 300 : ℝ) * u * Real.log u) := (Real.exp_pos _).le
    have hxp_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have h170_nn : 0 ≤ Real.exp 170 := (Real.exp_pos _).le
    calc tvDist ((unifIntMeasure x).map (primeValVec y)) (geomPrimeMeasure y) / 2
        ≤ 4 * θ + 4 * x ^ (-(1 / 2 : ℝ)) + Real.exp (-(1 / 300 : ℝ) * u * Real.log u) := by linarith
      _ ≤ 8 * Real.exp 170 * Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
            4 * x ^ (-(1 / 2 : ℝ)) + Real.exp (-(1 / 300 : ℝ) * u * Real.log u) := by linarith
      _ = (8 * Real.exp 170 + 1) * Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
            4 * x ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (16 * Real.exp 170 + 10) * Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
            (16 * Real.exp 170 + 10) * x ^ (-(1 / 2 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hexp_nn)
            (mul_le_mul_of_nonneg_right (by linarith) hxp_nn)
      _ = (16 * Real.exp 170 + 10) *
            (Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
              x ^ (-(1 / 2 : ℝ))) := (mul_add _ _ _).symm
  · push Not at hreg
    set G := ((Finset.Icc 1 ⌊x ^ (5 / 8 : ℝ)⌋₊).filter
      (fun m ↦ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊)).image (primeValVec y)
    have hG_mem : ∀ v ∈ G, (valProd y v : ℝ) ≤ x ^ (5 / 8 : ℝ) := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      rcases Finset.mem_filter.mp hm with ⟨hmI, hm_sub⟩
      rw [valProd_primeValVec_eq (by have := (Finset.mem_Icc.mp hmI).1; omega) hm_sub]
      exact (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mp (Finset.mem_Icc.mp hmI).2
    have hG_card : (G.card : ℝ) ≤ x ^ (1 / 16 : ℝ) := card_good_five_eighths_le hx2 hy2 hu hreg
    have hGc14 : (G.card : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      hG_card.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    set S_good := ∑ v ∈ G, |((unifIntMeasure x).map (primeValVec y)).real {v} -
      (geomPrimeMeasure y).real {v}|
    set S_geom := ∑ v ∈ G, (geomPrimeMeasure y).real {v}
    have hbad : 1 - S_geom ≤ x ^ (-(1 / 2 : ℝ)) := bad_tail_geom_le_of_lt_log hx2 hy2 hu hreg
    have hgood : S_good ≤ 4 * θ + 4 * x ^ (-(1 / 2 : ℝ)) :=
      (hgood_bound (5 / 8) le_rfl G hG_mem).trans (add_le_add_right (hrem_x_fn hGc14) _)
    have htv : tvDist ((unifIntMeasure x).map (primeValVec y)) (geomPrimeMeasure y) / 2 ≤
        S_good + (1 - S_geom) :=
      tvDist_half_le_sum_good_add_bad ((unifIntMeasure x).map (primeValVec y))
        (geomPrimeMeasure y) G
    rw [kubiliusTV_def]
    have hexp_nn : 0 ≤ Real.exp (-(1 / 300 : ℝ) * u * Real.log u) := (Real.exp_pos _).le
    have hxp_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith only [hx2]) _
    have h170_nn : 0 ≤ Real.exp 170 := (Real.exp_pos _).le
    calc tvDist ((unifIntMeasure x).map (primeValVec y)) (geomPrimeMeasure y) / 2
        ≤ 4 * θ + 4 * x ^ (-(1 / 2 : ℝ)) + x ^ (-(1 / 2 : ℝ)) := by
          linarith only [htv, hgood, hbad]
      _ ≤ 8 * Real.exp 170 * Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
            5 * x ^ (-(1 / 2 : ℝ)) := by linarith only [hθ_bound]
      _ ≤ (16 * Real.exp 170 + 10) * Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
            (16 * Real.exp 170 + 10) * x ^ (-(1 / 2 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h170_nn]) hexp_nn)
            (mul_le_mul_of_nonneg_right (by linarith only [h170_nn]) hxp_nn)
      _ = (16 * Real.exp 170 + 10) *
            (Real.exp (-(1 / 300 : ℝ) * u * Real.log u) +
              x ^ (-(1 / 2 : ℝ))) := (mul_add _ _ _).symm

/-- Integer Kubilius total-variation estimate for `(v_p(n) : p ≤ y)` against independent
geometric variables (`eq:TVinput`). -/
theorem kubilius_tvDist_primeValVec_le :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x y : ℝ,
      2 ≤ y → y ≤ x → 2 ≤ Real.log x / Real.log y →
      kubiliusTV x y ≤
        C * (Real.exp (-c * (Real.log x / Real.log y) *
          Real.log (Real.log x / Real.log y)) + x ^ (-(1 / 2 : ℝ))) := by
  let c : ℝ := 1 / 300; let C₀ : ℝ := 16 * Real.exp 170 + 10; let U₀ : ℝ := 10 ^ 12
  let C : ℝ := max C₀ (Real.exp (c * U₀ * Real.log U₀))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), c, by norm_num [c],
    fun x y hy2 hyx hu2 ↦ ?_⟩
  set u := Real.log x / Real.log y
  by_cases hu_big : U₀ ≤ u
  · have h := kubilius_tvDist_large_u (hy2.trans hyx) hy2 hu_big
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)))
  · have hu_lt : u < U₀ := not_le.mp hu_big
    have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have hexp_ge : Real.exp (-c * U₀ * Real.log U₀) ≤ Real.exp (-c * u * Real.log u) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : u * Real.log u ≤ U₀ * Real.log U₀ :=
        mul_le_mul hu_lt.le (Real.log_le_log (by linarith) hu_lt.le) hlu_nn (by positivity)
      nlinarith [show 0 < c by norm_num [c]]
    have hC1 : 1 ≤ C * Real.exp (-c * u * Real.log u) := by
      have h1 : 1 ≤ Real.exp (c * U₀ * Real.log U₀) * Real.exp (-c * u * Real.log u) :=
        (by rw [← Real.exp_add]; ring_nf; simp :
          (1 : ℝ) = Real.exp (c * U₀ * Real.log U₀) * Real.exp (-c * U₀ * Real.log U₀)).trans_le
          (mul_le_mul_of_nonneg_left hexp_ge (Real.exp_nonneg _))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
    calc kubiliusTV x y ≤ 1 := kubiliusTV_le_one x y
      _ ≤ C * Real.exp (-c * u * Real.log u) := hC1
      _ = C * Real.exp (-c * u * Real.log u) + 0 := (add_zero _).symm
      _ ≤ C * Real.exp (-c * u * Real.log u) + C * x ^ (-(1 / 2 : ℝ)) :=
        add_le_add_right (mul_nonneg hC_nn (Real.rpow_nonneg (by linarith) _)) _
      _ = C * (Real.exp (-c * u * Real.log u) + x ^ (-(1 / 2 : ℝ))) := (mul_add _ _ _).symm

/-- Integer Kubilius total-variation bound at the cutoff `y(x) = x ^ (1 / log_3 x)`
(`eq:TVinput`). -/
theorem kubilius_tvDist_cutoffY_le :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ x in atTop,
      kubiliusTV x (cutoffY x) ≤
        C * (Real.exp (-c * Real.iterLog 3 x * Real.iterLog 4 x) + x ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, hC, c, hc, hmain⟩ := kubilius_tvDist_primeValVec_le
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [eventually_cutoff_ranges,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 2,
    eventually_gt_atTop (1 : ℝ)] with x ⟨h2y, hyx, _⟩ hl3 hx1
  have hlog_eq : Real.log x / Real.log (cutoffY x) = Real.iterLog 3 x := by
    rw [log_cutoffY_eq (by linarith)]
    have hpos3 : Real.iterLog 3 x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    field_simp [hpos3]
  have h := hmain x (cutoffY x) h2y.le hyx.le (hlog_eq ▸ hl3)
  rw [hlog_eq, ← Real.iterLog_succ 3 x] at h
  exact h

/-- `eq:TVsmall`: `(log_2 x)^A * δ_x(y(x)) → 0` for every fixed `A : ℝ`. -/
theorem tendsto_pow_mul_kubiliusTV_zero (A : ℝ) :
    Tendsto (fun x ↦ (Real.iterLog 2 x) ^ A * kubiliusTV x (cutoffY x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, c, hc, hev⟩ := kubilius_tvDist_cutoffY_le
  have hterm1 : Tendsto (fun x ↦ (Real.iterLog 2 x) ^ A *
      Real.exp (-c * Real.iterLog 3 x * Real.iterLog 4 x)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ Real.exp (-t * (c * Real.log t - A))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [show (fun t : ℝ ↦ -t * (c * Real.log t - A)) =
        fun t ↦ -(t * (c * Real.log t - A)) by ext t; ring, tendsto_neg_atBot_iff]
      exact Tendsto.atTop_mul_atTop₀ tendsto_id
        ((Real.tendsto_log_atTop.const_mul_atTop hc).atTop_add tendsto_const_nhds)
    refine (hpow.comp (Real.tendsto_iterLog_atTop 3)).congr' ?_
    filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0] with x hl2
    have hexp_eq : (Real.iterLog 2 x) ^ A = Real.exp (A * Real.iterLog 3 x) := by
      rw [Real.rpow_def_of_pos hl2, Real.iterLog_succ 2 x, mul_comm]
    change Real.exp (-Real.iterLog 3 x * (c * Real.log (Real.iterLog 3 x) - A)) =
      (Real.iterLog 2 x) ^ A * Real.exp (-c * Real.iterLog 3 x * Real.iterLog 4 x)
    rw [hexp_eq, ← Real.exp_add, Real.iterLog_succ 3 x]; congr 1; ring
  have hterm2 : Tendsto (fun x ↦ (Real.iterLog 2 x) ^ A * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    set K : ℝ := 4 * max 1 |A|; have hK : 0 < K := by positivity
    have hlog_bound : ∀ {s : ℝ}, 1 ≤ s → |A| * Real.log s ≤ (1 / 4 : ℝ) * s + |A| * Real.log K := by
      intro s hs
      have h1 : Real.log (s / K) ≤ s / K - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) hK)
      rw [Real.log_div (by linarith) hK.ne'] at h1
      have hAK : |A| / K ≤ 1 / 4 := by
        rw [div_le_iff₀ hK]; simp only [K]; nlinarith [le_max_right (1 : ℝ) |A|]
      have h2 : Real.log s ≤ s / K + Real.log K := by linarith
      calc |A| * Real.log s ≤ |A| * (s / K + Real.log K) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg A)
        _ = (|A| / K) * s + |A| * Real.log K := by ring
        _ ≤ (1 / 4 : ℝ) * s + |A| * Real.log K := by nlinarith
    have hdom : Tendsto (fun s : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * s + |A| * Real.log K))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [show (fun s : ℝ ↦ -(1 / 4 : ℝ) * s + |A| * Real.log K) =
        fun s ↦ -((1 / 4 : ℝ) * s - |A| * Real.log K) by ext s; ring, tendsto_neg_atBot_iff]
      exact (tendsto_id.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hdom.comp Real.tendsto_log_atTop) ?_ ?_
    · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
        eventually_gt_atTop (0 : ℝ)] with x hl2 hx0
      exact mul_nonneg (Real.rpow_nonneg hl2.le _) (Real.rpow_nonneg hx0.le _)
    · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 1,
        (Real.tendsto_iterLog_atTop 1).eventually_ge_atTop 1,
        eventually_gt_atTop (1 : ℝ)] with x hl2 hl1 hx1
      have hl2_pos : 0 < Real.iterLog 2 x := by linarith
      have hl1_pos : 0 < Real.log x := by simpa using lt_of_lt_of_le zero_lt_one hl1
      have hx0 : 0 < x := by linarith
      have hll2 : Real.log (Real.iterLog 2 x) ≤ Real.log (Real.log x) :=
        Real.log_le_log hl2_pos (by
          rw [Real.iterLog_two]; exact (Real.log_le_sub_one_of_pos hl1_pos).trans (by linarith))
      have hA_le : A * Real.log (Real.iterLog 2 x) ≤ |A| * Real.log (Real.log x) :=
        (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_nonneg hl2)).trans
          (mul_le_mul_of_nonneg_left hll2 (abs_nonneg A))
      have heq : (Real.iterLog 2 x) ^ A * x ^ (-(1 / 2 : ℝ)) =
          Real.exp (A * Real.log (Real.iterLog 2 x) - (1 / 2 : ℝ) * Real.log x) := by
        rw [Real.rpow_def_of_pos hl2_pos, Real.rpow_def_of_pos hx0, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith [hlog_bound (s := Real.log x) (by simpa using hl1)])
  have hsum : Tendsto (fun x ↦ C * ((Real.iterLog 2 x) ^ A *
      Real.exp (-c * Real.iterLog 3 x * Real.iterLog 4 x) +
      (Real.iterLog 2 x) ^ A * x ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have h := (hterm1.add hterm2).const_mul C
    rw [add_zero, mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 0] with x hl2
    exact mul_nonneg (Real.rpow_nonneg hl2 _) (kubiliusTV_nonneg x (cutoffY x))
  · filter_upwards [hev, (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 0] with x hx hl2
    have := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hl2 A); linarith

/-- `eq:TVsecond` (for `Q`): `(log_3 x / log_2 x) * Q(x)^2 * δ_x(y(x)) → 0`. -/
theorem tendsto_cutoffQ_sq_mul_kubiliusTV_zero :
    Tendsto (fun x ↦ (Real.iterLog 3 x / Real.iterLog 2 x) * (cutoffQ x) ^ 2 *
      kubiliusTV x (cutoffY x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_kubiliusTV_zero 10) ?_ ?_
  · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
    exact mul_nonneg (mul_nonneg (div_nonneg hl3.le hl2.le) (sq_nonneg _))
      (kubiliusTV_nonneg x (cutoffY x))
  · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
    have h32 : Real.iterLog 3 x ≤ Real.iterLog 2 x := by
      rw [Real.iterLog_succ 2 x]; exact (Real.log_le_sub_one_of_pos hl2).trans (by linarith)
    have hQ2 : (cutoffQ x) ^ 2 = (Real.iterLog 2 x) ^ (10 : ℝ) := by
      rw [cutoffQ_def, ← pow_mul, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hQ2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg hl2.le _) ((div_le_one hl2).mpr h32))
      (kubiliusTV_nonneg x (cutoffY x))

/-- `eq:TVsecond` (for `z`): `z(x)^2 * δ_x(y(x)) → 0`. -/
theorem tendsto_cutoffZ_sq_mul_kubiliusTV_zero :
    Tendsto (fun x ↦ (cutoffZ x) ^ 2 * kubiliusTV x (cutoffY x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_kubiliusTV_zero 2) ?_ ?_
  · filter_upwards with x; exact mul_nonneg (sq_nonneg _) (kubiliusTV_nonneg x (cutoffY x))
  · filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1] with x hl2 hl3
    have hz_le : cutoffZ x ≤ Real.iterLog 2 x := by
      rw [cutoffZ_def]; exact div_le_self hl2 (by nlinarith)
    have hz2 : (cutoffZ x) ^ 2 ≤ (Real.iterLog 2 x) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (div_nonneg hl2 (sq_nonneg _)) hz_le 2
    exact mul_le_mul_of_nonneg_right hz2 (kubiliusTV_nonneg x (cutoffY x))

/-- Pushing forward the independent geometric prime-valuation law `(G_p : p ≤ y)` along
`v ↦ (decide (1 ≤ v p) : p ≤ y)` yields `bernoulliPrimeMeasure y`. -/
theorem map_geomPrimeMeasure_pos_eq_bernoulliPrimeMeasure (y : ℝ) :
    (geomPrimeMeasure y).map (fun v p ↦ decide (1 ≤ v p)) = bernoulliPrimeMeasure y := by
  rw [geomPrimeMeasure_def, bernoulliPrimeMeasure_def,
    Measure.pi_map_pi (f := fun _ (n : ℕ) ↦ decide (1 ≤ n))
      (fun _ ↦ (measurable_of_countable _).aemeasurable)]
  congr 1; funext p; refine Measure.ext_of_singleton fun b ↦ ?_
  have hp_prime : p.1.Prime := Nat.prime_of_mem_primesLE p.2
  have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
  have hne := primeOneSubInvUnitInterval_ne_zero hp_prime
  have hm : Measurable (fun n : ℕ ↦ decide (1 ≤ n)) := measurable_of_countable _
  rw [Measure.map_apply hm (measurableSet_singleton b)]
  cases b
  · rw [show (fun n : ℕ ↦ decide (1 ≤ n)) ⁻¹' {false} = {0} by ext n; simp [Nat.one_le_iff_ne_zero],
      geometricMeasure_singleton hne 0, bernoulliMeasure_apply _ (measurableSet_singleton false),
      ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    simp only [pow_zero, one_mul, Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte,
      ENNReal.coe_toReal, unitInterval.coe_toNNReal]
    rw [← primeOneSubInvUnitInterval_def, ENNReal.toReal_ofReal (unitInterval.nonneg _)]
  · have h0 : geometricMeasure (primeOneSubInvUnitInterval p.1) {0} =
        ENNReal.ofReal (1 - 1 / (p.1 : ℝ)) := by
      rw [geometricMeasure_singleton hne 0, primeOneSubInvUnitInterval_coe]
      simp [pow_zero, one_mul]
    have hcompl : geometricMeasure (primeOneSubInvUnitInterval p.1) ({0}ᶜ) =
        1 - ENNReal.ofReal (1 - 1 / (p.1 : ℝ)) := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, h0]
    have h1sub : 1 - ENNReal.ofReal (1 - 1 / (p.1 : ℝ)) = ENNReal.ofReal (1 / (p.1 : ℝ)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
        have h1 : (1 : ℝ) ≤ p.1 := by linarith
        have : 1 / (p.1 : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
        have : 0 ≤ 1 / (p.1 : ℝ) := by positivity
        linarith)]
      congr 1; ring
    rw [show (fun n : ℕ ↦ decide (1 ≤ n)) ⁻¹' {true} = {0}ᶜ by ext n; simp [Nat.one_le_iff_ne_zero],
      hcompl, h1sub, bernoulliMeasure_apply _ (measurableSet_singleton true),
      ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte,
      ENNReal.coe_toReal, unitInterval.coe_toNNReal]
    rw [primeInvUnitInterval_def, one_div]
    exact ENNReal.toReal_ofReal (by positivity)

private lemma primeFactors_truncProd_eq {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p).primeFactors =
      (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ 1 ≤ n.factorization p) := by
  have hprimes : ∀ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [Nat.primeFactors_prod hprimes]; ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, Nat.le_floor_iff hy]
  refine ⟨fun ⟨⟨hp, hdvd, hn0⟩, hpy⟩ ↦ ⟨⟨hpy, hp⟩, (hp.dvd_iff_one_le_factorization hn0).mp hdvd⟩,
    fun ⟨⟨hpy, hp⟩, hfac⟩ ↦ ?_⟩
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hfac
  exact ⟨⟨hp, (hp.dvd_iff_one_le_factorization hn0).mpr hfac, hn0⟩, hpy⟩

private lemma classWitnessCount_truncProd_eq {y : ℝ} (hy : 0 ≤ y) (q n : ℕ) :
    posClassWitnessCount q (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p) =
      modelClassCountPlus y q (fun p ↦ decide (1 ≤ primeValVec y n p)) ∧
    negClassWitnessCount q (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p) =
      modelClassCountMinus y q (fun p ↦ decide (1 ≤ primeValVec y n p)) := by
  constructor
  · rw [posClassWitnessCount_def, primeFactors_truncProd_eq hy, modelClassCountPlus_def]
    refine Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2,
        decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hmod, hdec⟩
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨p.2, of_decide_eq_true hdec⟩,
        hmod⟩, rfl⟩
  · rw [negClassWitnessCount_def, primeFactors_truncProd_eq hy, modelClassCountMinus_def]
    refine Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2,
        decide_eq_true (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hmod, hdec⟩
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨p.2, of_decide_eq_true hdec⟩,
        hmod⟩, rfl⟩

private lemma truncArithCoordVec_eq_modelCoordVec {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) :
    truncArithCoordVec K x n =
      modelCoordVec K x (fun p ↦ decide (1 ≤ primeValVec (cutoffY x) n p)) := by
  have hy : 0 ≤ cutoffY x := Real.rpow_nonneg hx _
  ext i; rw [truncArithCoordVec_def, modelCoordVec_apply, modelCoordSum_def]; dsimp only
  set ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool := fun p ↦ decide (1 ≤ primeValVec (cutoffY x) n p)
  by_cases h0 : (i : ℕ) = 0
  · split_ifs with hk
    · simp only [truncOccupancyCount_def, occupancyIndicator_inl, Nat.cast_sum, modelCoordInd_def,
        h0, ↓reduceIte]
      refine Finset.sum_congr (by ext q; simp) fun q _ ↦ ?_
      rw [(classWitnessCount_truncProd_eq hy q n).1]
      dsimp only [ω]; split_ifs <;> simp
    · omega
  · by_cases h1 : (i : ℕ) = 1
    · split_ifs
      simp only [truncOccupancyCount_def, occupancyIndicator_inr, Nat.cast_sum, modelCoordInd_def,
        h1, ↓reduceIte]
      refine Finset.sum_congr (by ext q; simp) fun q _ ↦ ?_
      rw [(classWitnessCount_truncProd_eq hy q n).1, (classWitnessCount_truncProd_eq hy q n).2]
      dsimp only [ω]; split_ifs <;> simp_all
    · split_ifs with h2
      · simp only [truncOccupancyCount_def, occupancyIndicator_inl, Nat.cast_sum,
          ← Finset.sum_sub_distrib, modelCoordInd_def, h0, h1, ↓reduceIte]
        refine Finset.sum_congr (by ext q; simp) fun q _ ↦ ?_
        rw [(classWitnessCount_truncProd_eq hy q n).1]
        set c := modelClassCountPlus (cutoffY x) q ω
        rw [show (i : ℕ) - 2 + 2 = (i : ℕ) by omega, show (i : ℕ) - 1 + 2 = (i : ℕ) + 1 by omega]
        by_cases hic : c = (i : ℕ)
        · simp [hic]
        · by_cases hle : (i : ℕ) ≤ c
          · simp [hle, show (i : ℕ) + 1 ≤ c by omega, hic]
          · simp [hle, show ¬ (i : ℕ) + 1 ≤ c by omega, hic]
      · omega

/-- Deterministic map pushforward preserves total variation: the truncated arithmetic coordinate
vector `truncArithCoordVec K x` under `unifIntMeasure x` is within `kubiliusTV x (cutoffY x)`
of the Bernoulli model vector `modelCoordVec K x` under `bernoulliPrimeMeasure (cutoffY x)`. -/
theorem tvDist_truncArithCoordVec_modelCoordVec_le {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 1 ≤ x) :
    tvDist ((unifIntMeasure x).map (truncArithCoordVec K x))
        ((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)) / 2 ≤
      kubiliusTV x (cutoffY x) := by
  let g : (↥(Nat.primesLE ⌊cutoffY x⌋₊) → ℕ) → Fin (K + 1) → ℝ :=
    fun v ↦ modelCoordVec K x (fun p ↦ decide (1 ≤ v p))
  have hcomp_x : truncArithCoordVec K x = g ∘ primeValVec (cutoffY x) := by
    ext n i; exact congrFun (truncArithCoordVec_eq_modelCoordVec hK (zero_le_one.trans hx) n) i
  have hm_pv : Measurable (primeValVec (cutoffY x)) := measurable_of_countable _
  have hm_pos : Measurable (fun (v : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → ℕ) p ↦ decide (1 ≤ v p)) :=
    measurable_of_countable _
  have hm_mc : Measurable (modelCoordVec K x) := measurable_of_countable _
  have hm_g : Measurable g := hm_mc.comp hm_pos
  have hmap_x : (unifIntMeasure x).map (truncArithCoordVec K x) =
      ((unifIntMeasure x).map (primeValVec (cutoffY x))).map g := by
    rw [hcomp_x, Measure.map_map hm_g hm_pv]
  have hmap_b : (bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x) =
      (geomPrimeMeasure (cutoffY x)).map g := by
    rw [← map_geomPrimeMeasure_pos_eq_bernoulliPrimeMeasure (cutoffY x),
      Measure.map_map hm_mc hm_pos]; rfl
  have hprob1 : IsProbabilityMeasure ((unifIntMeasure x).map (primeValVec (cutoffY x))) :=
    (Measure.isProbabilityMeasure_map_iff hm_pv.aemeasurable).mpr inferInstance
  rw [hmap_x, hmap_b, kubiliusTV_def]
  exact div_le_div_of_nonneg_right (tvDist_map_le_of_prob hm_g _ _) zero_le_two

private lemma modelCoordVec_bounds {K : ℕ} {x : ℝ} (hx : Real.exp (Real.exp 1) < x)
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) (i : Fin (K + 1)) :
    0 ≤ modelCoordVec K x ω i ∧ modelCoordVec K x ω i ≤ cutoffQ x := by
  rw [modelCoordVec_apply, modelCoordSum_def]
  refine ⟨Finset.sum_nonneg fun q _ ↦ by rw [modelCoordInd_def]; split_ifs <;> norm_num, ?_⟩
  have h1 : ∀ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·),
      modelCoordInd K (cutoffY x) i q ω ≤ 1 := fun q _ ↦ by
    rw [modelCoordInd_def]; split_ifs <;> norm_num
  have hcard : (((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card : ℝ) ≤ cutoffQ x := by
    have hc : ((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card ≤ ⌊cutoffQ x⌋₊ :=
      (Finset.card_le_card (t := Finset.Icc 1 ⌊cutoffQ x⌋₊) fun q hq ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos,
          Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1⟩).trans (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (cutoffQ_pos_of_exp_exp_lt hx).le)
  exact (Finset.sum_le_sum h1).trans (by simpa using hcard)

private lemma one_le_of_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp 1) < x) : 1 ≤ x := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2 : Real.exp 1 + 1 < Real.exp (Real.exp 1) :=
    Real.add_one_lt_exp (Real.exp_pos 1).ne'
  linarith

/-- First-moment expectation transfer between the truncated arithmetic coordinate `T̂_i` and the
Bernoulli model coordinate `Z_i`. -/
theorem abs_integral_truncArith_sub_modelCoord_le {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) (i : Fin (K + 1)) :
    |∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x -
        ∫ ω, modelCoordVec K x ω i ∂bernoulliPrimeMeasure (cutoffY x)| ≤
      cutoffQ x * kubiliusTV x (cutoffY x) := by
  have hx1 : 1 ≤ x := one_le_of_exp_exp_lt hx
  have hm_T : Measurable (truncArithCoordVec K x) := measurable_of_countable _
  have hm_Z : Measurable (modelCoordVec K x) := measurable_of_countable _
  let f : (Fin (K + 1) → ℝ) → ℝ := fun v ↦ min (cutoffQ x) (max 0 (v i))
  have hf_meas : Measurable f := measurable_const.min (measurable_const.max (measurable_pi_apply i))
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ le_min (cutoffQ_pos_of_exp_exp_lt hx).le (le_max_left 0 _)
  have hfM : ∀ v, f v ≤ cutoffQ x := fun v ↦ min_le_left _ _
  have h1 : ∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x =
      ∫ v, f v ∂((unifIntMeasure x).map (truncArithCoordVec K x)) := by
    rw [integral_map hm_T.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_); dsimp only
    rw [truncArithCoordVec_eq_modelCoordVec hK (zero_le_one.trans hx1) n]
    have hb := modelCoordVec_bounds hx (fun p ↦ decide (1 ≤ primeValVec (cutoffY x) n p)) i
    simp only [f, max_eq_right hb.1, min_eq_right hb.2]
  have h2 : ∫ ω, modelCoordVec K x ω i ∂bernoulliPrimeMeasure (cutoffY x) =
      ∫ v, f v ∂((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)) := by
    rw [integral_map hm_Z.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
    have hb := modelCoordVec_bounds hx ω i
    simp only [f, max_eq_right hb.1, min_eq_right hb.2]
  have hprob1 : IsProbabilityMeasure ((unifIntMeasure x).map (truncArithCoordVec K x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_T.aemeasurable).mpr inferInstance
  have hprob2 :
      IsProbabilityMeasure ((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_Z.aemeasurable).mpr inferInstance
  rw [h1, h2]
  exact (abs_integral_sub_integral_le_mul_tvDist _ _ hf_meas hf0 hfM).trans
    (mul_le_mul_of_nonneg_left (tvDist_truncArithCoordVec_modelCoordVec_le hK hx1)
      (cutoffQ_pos_of_exp_exp_lt hx).le)

/-- Second-moment expectation transfer between `T̂_i * T̂_j` and `Z_i * Z_j`. -/
theorem abs_integral_truncArith_mul_sub_modelCoord_mul_le {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) (i j : Fin (K + 1)) :
    |∫ n, truncArithCoordVec K x n i * truncArithCoordVec K x n j ∂unifIntMeasure x -
        ∫ ω, modelCoordVec K x ω i * modelCoordVec K x ω j ∂bernoulliPrimeMeasure (cutoffY x)| ≤
      (cutoffQ x) ^ 2 * kubiliusTV x (cutoffY x) := by
  have hx1 : 1 ≤ x := one_le_of_exp_exp_lt hx
  have hm_T : Measurable (truncArithCoordVec K x) := measurable_of_countable _
  have hm_Z : Measurable (modelCoordVec K x) := measurable_of_countable _
  let f : (Fin (K + 1) → ℝ) → ℝ :=
    fun v ↦ min (cutoffQ x) (max 0 (v i)) * min (cutoffQ x) (max 0 (v j))
  have hf_meas : Measurable f :=
    (measurable_const.min (measurable_const.max (measurable_pi_apply i))).mul
      (measurable_const.min (measurable_const.max (measurable_pi_apply j)))
  have hQ0 : 0 ≤ cutoffQ x := (cutoffQ_pos_of_exp_exp_lt hx).le
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦
    mul_nonneg (le_min hQ0 (le_max_left 0 _)) (le_min hQ0 (le_max_left 0 _))
  have hfM : ∀ v, f v ≤ (cutoffQ x) ^ 2 := fun v ↦
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hQ0 (le_max_left 0 _)) hQ0).trans_eq
      (sq _).symm
  have h1 : ∫ n, truncArithCoordVec K x n i * truncArithCoordVec K x n j ∂unifIntMeasure x =
      ∫ v, f v ∂((unifIntMeasure x).map (truncArithCoordVec K x)) := by
    rw [integral_map hm_T.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_); dsimp only
    rw [truncArithCoordVec_eq_modelCoordVec hK (zero_le_one.trans hx1) n]
    have hbi := modelCoordVec_bounds hx (fun p ↦ decide (1 ≤ primeValVec (cutoffY x) n p)) i
    have hbj := modelCoordVec_bounds hx (fun p ↦ decide (1 ≤ primeValVec (cutoffY x) n p)) j
    simp only [f, max_eq_right hbi.1, min_eq_right hbi.2, max_eq_right hbj.1, min_eq_right hbj.2]
  have h2 : ∫ ω, modelCoordVec K x ω i * modelCoordVec K x ω j ∂bernoulliPrimeMeasure (cutoffY x) =
      ∫ v, f v ∂((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)) := by
    rw [integral_map hm_Z.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
    have hbi := modelCoordVec_bounds hx ω i; have hbj := modelCoordVec_bounds hx ω j
    simp only [f, max_eq_right hbi.1, min_eq_right hbi.2, max_eq_right hbj.1, min_eq_right hbj.2]
  have hprob1 : IsProbabilityMeasure ((unifIntMeasure x).map (truncArithCoordVec K x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_T.aemeasurable).mpr inferInstance
  have hprob2 :
      IsProbabilityMeasure ((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_Z.aemeasurable).mpr inferInstance
  rw [h1, h2]
  exact (abs_integral_sub_integral_le_mul_tvDist _ _ hf_meas hf0 hfM).trans
    (mul_le_mul_of_nonneg_left (tvDist_truncArithCoordVec_modelCoordVec_le hK hx1) (sq_nonneg _))

end ProbabilityTheory

end
