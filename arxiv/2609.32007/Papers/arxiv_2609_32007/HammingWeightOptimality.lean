module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.HammingWeight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Round Hamming-Weight dsIPP and Query Lower Bounds (`arXiv:2609.32007`, §§3.1.1 & 3.2)

This module formalizes Section 3.1.1 (Theorem 3.4) and Section 3.2
(Proposition 3.5; Proposition 3.6;
and Remark 3.7) of `arXiv:2609.32007` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_32007

open Filter Finset PaperLib PaperLib.Probability
open scoped ENNReal Topology

/-- Elementary logarithmic ceiling bound `⌈log₂ N⌉ ≤ 2 ln N + 1` for `N ≥ 1`. -/
theorem nat_clog_le_two_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
  by_cases h1 : N = 1
  · subst h1; simp
  · let c := Nat.clog 2 N
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have h0 : c = 0 := by omega
      have hle2 : N ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two N
      rw [h0, pow_zero] at hle2; omega
    have hpow_nat : 2 ^ (c - 1) < N := by
      by_contra hle; push Not at hle
      have hc_le : c ≤ c - 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle
      omega
    have hpow : (2 : ℝ) ^ (c - 1) ≤ (N : ℝ) := by exact_mod_cast hpow_nat.le
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1' := Real.add_one_le_exp (-0.065 : ℝ)
      have h2' : (1 - 0.065 : ℝ) ^ (10 : ℕ) ≤ Real.exp (-0.65) := by
        rw [show Real.exp (-0.65) =
          Real.exp (-0.065) ^ (10 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
      have h3' : Real.exp 0.65 ≤ 2 := by
        have hp : Real.exp 0.65 * Real.exp (-0.65) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (0.65 : ℝ), show (1 : ℝ) ≤
          2 * (1 - 0.065 : ℝ) ^ (10 : ℕ) by norm_num]
      linarith [(Real.le_log_iff_exp_le (by norm_num)).mpr h3']
    have hlN := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at hlN
    have hc0 : 0 ≤ (c : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hc1)
    linarith [mul_le_mul_of_nonneg_left hlog2.le hc0]

/-- Asymptotic helper: `(1 / g)^a · ln^b(2 / g) = o(n)` when `a < 2` and `1 / g² = o(n)`. -/
theorem rpow_log_o_of_inv_sq_o {g : ℕ → ℝ} {a : ℝ} {b : ℕ} (ha : a < 2)
    (hg0 : ∀ i, 0 < g i) (hg1 : ∀ i, g i ≤ 1)
    (ho : Tendsto (fun i ↦ (1 / (g i) ^ 2) / ((i + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ((1 / g i) ^ a * (Real.log (2 / g i)) ^ b) / ((i + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  let δ : ℝ := (2 - a) / (b + 1 : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hlim_log := isLittleO_log_rpow_atTop hδ
  rw [Asymptotics.isLittleO_iff] at hlim_log
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim_log (show (0 : ℝ) < 1 by norm_num))
  have hbound : ∀ x : ℝ, 2 ≤ x → Real.log x ≤ max 1 (Real.log (max 2 M)) * x ^ δ := by
    intro x hx
    by_cases hxM : max 2 M ≤ x
    · have h1 := hM x (le_trans (le_max_right 2 M) hxM)
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        Real.norm_of_nonneg (by positivity), one_mul] at h1
      exact h1.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · push Not at hxM
      have hlog : Real.log x ≤ Real.log (max 2 M) := Real.log_le_log (by linarith) hxM.le
      have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
      calc Real.log x ≤ max 1 (Real.log (max 2 M)) := hlog.trans (le_max_right _ _)
        _ ≤ max 1 (Real.log (max 2 M)) * x ^ δ :=
            le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) hxδ
  set C := (max 1 (Real.log (max 2 M)) * (2 : ℝ) ^ δ) ^ b
  have hpoint : ∀ i,
      0 ≤ ((1 / g i) ^ a * (Real.log (2 / g i)) ^ b) / ((i + 1 : ℕ) : ℝ) ∧
        ((1 / g i) ^ a * (Real.log (2 / g i)) ^ b) / ((i + 1 : ℕ) : ℝ) ≤
          C * ((1 / (g i) ^ 2) / ((i + 1 : ℕ) : ℝ)) := by
    intro i
    have hgi0 := hg0 i
    have hinv1 : 1 ≤ 1 / g i := (one_le_div hgi0).mpr (hg1 i)
    have h2g : 2 ≤ 2 / g i := by rw [div_eq_mul_one_div]; linarith
    have hlog0 : 0 ≤ Real.log (2 / g i) := Real.log_nonneg (by linarith)
    refine ⟨by positivity, ?_⟩
    have hl : Real.log (2 / g i) ≤ (max 1 (Real.log (max 2 M)) * (2 : ℝ) ^ δ) * (1 / g i) ^ δ := by
      calc Real.log (2 / g i) ≤ max 1 (Real.log (max 2 M)) * (2 / g i) ^ δ := hbound _ h2g
        _ = (max 1 (Real.log (max 2 M)) * (2 : ℝ) ^ δ) * (1 / g i) ^ δ := by
            rw [div_eq_mul_one_div, Real.mul_rpow (by norm_num) (by positivity)]; ring
    have hlb : (Real.log (2 / g i)) ^ b ≤ C * (1 / g i) ^ ((b : ℝ) * δ) := by
      calc (Real.log (2 / g i)) ^ b
          ≤ ((max 1 (Real.log (max 2 M)) * (2 : ℝ) ^ δ) * (1 / g i) ^ δ) ^ b :=
            pow_le_pow_left₀ hlog0 hl b
        _ = C * (1 / g i) ^ ((b : ℝ) * δ) := by
            rw [mul_pow, ← Real.rpow_natCast ((1 / g i) ^ δ),
              ← Real.rpow_mul (by positivity), mul_comm δ]
    have hexp_le : a + (b : ℝ) * δ ≤ 2 := by
      have : (b : ℝ) * δ = (2 - a) * ((b : ℝ) / (b + 1 : ℝ)) := by dsimp [δ]; ring
      have hfrac : (b : ℝ) / (b + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    have hnum : (1 / g i) ^ a * (Real.log (2 / g i)) ^ b ≤ C * (1 / (g i) ^ 2) := by
      calc (1 / g i) ^ a * (Real.log (2 / g i)) ^ b
          ≤ (1 / g i) ^ a * (C * (1 / g i) ^ ((b : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left hlb (by positivity)
        _ = C * (1 / g i) ^ (a + (b : ℝ) * δ) := by
            rw [mul_left_comm, ← Real.rpow_add (by positivity)]
        _ ≤ C * (1 / g i) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hinv1 hexp_le)
              (by positivity)
        _ = C * (1 / (g i) ^ 2) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div, inv_pow,
              one_div]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  exact squeeze_zero (fun i ↦ (hpoint i).1) (fun i ↦ (hpoint i).2)
    (by simpa using ho.const_mul C)

/-- `⌈log₂(n + 1)⌉ / (n + 1) → 0` as `n → ∞`. -/
theorem clog_div_succ_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (Nat.clog 2 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (2 * Real.log x + 1) / x) atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have hi : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum := (hl.const_mul 2).add hi
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ by field_simp⟩)
  have hcomp := h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hcomp
  dsimp only [Function.comp_def]
  exact div_le_div_of_nonneg_right (nat_clog_le_two_log_add_one (by omega)) (by positivity)

/-- Convert `Tendsto (fun n ↦ (f n : ℝ) / (n + 1)) atTop (𝓝 0)` into `(fun n ↦ (f n : ℝ)) =o[atTop]
(fun n : ℕ ↦ (n : ℝ))`. -/
theorem isLittleO_nat_of_div_succ_tendsto_zero {f : ℕ → ℕ}
    (h : Tendsto (fun n ↦ (f n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ (f n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨1, fun n hn h0 ↦ by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; linarith⟩)]
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (by simpa using h.const_mul 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf0 : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [← mul_div_assoc, div_le_div_iff₀ hn_pos (by linarith)]
  nlinarith

/-- **Corollary 3.2 (Doubly-Sublinear Regime `1 / g² = o(n)`)** (`\label{cor:log-round-hw}`,
`hamming_weight.tex:71, 150-154`): for any parameter family `0 ≤ ε_c n < ε_f n ≤ 1` with
`1 / g(n)² = o(n + 1)`, the resource bounds of `logRoundHW_isHWIPP` on input length `n + 1`
satisfy `IsDoublySublinear` (all party queries, samples, and total communication are `o(n)`). -/
theorem logRoundHW_isDoublySublinear {ε_c ε_f : ℕ → ℝ}
    (hεc : ∀ n, 0 ≤ ε_c n) (hε : ∀ n, ε_c n < ε_f n) (hεf : ∀ n, ε_f n ≤ 1)
    (ho : Tendsto (fun n ↦ (1 / (toleranceGap (ε_c n) (ε_f n)) ^ 2) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) :
    let g := fun n ↦ toleranceGap (ε_c n) (ε_f n)
    let m := fun n ↦ ⌈24 / (g n) ^ 2⌉₊
    let q := fun n ↦ ⌈4 * Real.log 6 / g n⌉₊
    let c := fun n ↦ Nat.clog 2 ((m n) ^ 2 * (n + 1) ^ 2 + (n + 1)) + Nat.clog 2 (m n + 1) +
      Nat.clog 2 (m n) * (q n + q n * Nat.clog 2 (m n + 1))
    IsDoublySublinear q (fun n ↦ min (m n) (n + 1)) (fun _ ↦ 0) (fun _ ↦ 0) c := by
  intro g m q c
  have hg0 : ∀ n, 0 < g n := fun n ↦ toleranceGap_pos (hε n)
  have hg1 : ∀ n, g n ≤ 1 := fun n ↦ toleranceGap_le_one (hεc n) (hεf n)
  have hinv1 : ∀ n, 1 ≤ 1 / g n := fun n ↦ (one_le_div (hg0 n)).mpr (hg1 n)
  have hinv2 : ∀ n, 1 ≤ 1 / (g n) ^ 2 := fun n ↦ by
    rw [one_div, ← inv_pow, ← one_div]; exact one_le_pow₀ (hinv1 n)
  have hlog6 : Real.log 6 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr <| by
    rw [show Real.exp 2 = Real.exp (1 / 5) ^ (10 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (show (6 : ℝ) ≤ (6 / 5 : ℝ) ^ (10 : ℕ) by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]) 10)
  have hq_ub : ∀ n, (q n : ℝ) ≤ 9 * (1 / g n) := fun n ↦ by
    have hgn := hg0 n
    have hlg0 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have h1 : (q n : ℝ) ≤ 4 * Real.log 6 / g n + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 4 * Real.log 6 / g n ≤ 8 * (1 / g n) := by
      rw [div_eq_mul_one_div]; nlinarith [hinv1 n]
    linarith [hinv1 n]
  have hm_ub : ∀ n, (m n : ℝ) ≤ 25 * (1 / (g n) ^ 2) := fun n ↦ by
    have hgn := hg0 n
    have h1 : (m n : ℝ) ≤ 24 / (g n) ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [div_eq_mul_one_div] at h1; linarith [hinv2 n]
  have hclog_m1 : ∀ n, (Nat.clog 2 (m n + 1) : ℝ) ≤ 14 * Real.log (2 / g n) := fun n ↦ by
    have h2g : 2 ≤ 2 / g n := by rw [div_eq_mul_one_div]; linarith [hinv1 n]
    have hlog2g : (1 / 2 : ℝ) ≤ Real.log (2 / g n) := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hp : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.add_one_le_exp (-(1 / 2 : ℝ))]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr this).trans
        (Real.log_le_log (by norm_num) h2g)
    have hle : ((m n + 1 : ℕ) : ℝ) ≤ (2 / g n) ^ (6 : ℕ) := by
      have hm1 : ((m n + 1 : ℕ) : ℝ) ≤ 26 * (1 / g n) ^ (2 : ℕ) := by
        have := hm_ub n; rw [Nat.cast_add, Nat.cast_one]
        simpa [one_div, inv_pow] using (show (m n : ℝ) + 1 ≤ 26 * (1 / (g n) ^ 2) by
          linarith [hinv2 n])
      have hpow : (2 / g n) ^ (6 : ℕ) = 64 * (1 / g n) ^ (2 : ℕ) * (1 / g n) ^ (4 : ℕ) := by ring
      have h4 : 1 ≤ (1 / g n) ^ (4 : ℕ) := one_le_pow₀ (hinv1 n)
      nlinarith [show 0 ≤ (1 / g n) ^ (2 : ℕ) by positivity]
    have hcl := nat_clog_le_two_log_add_one (show 1 ≤ m n + 1 by omega)
    have hl : Real.log ((m n + 1 : ℕ) : ℝ) ≤ 6 * Real.log (2 / g n) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
    linarith
  refine ⟨isLittleO_nat_of_div_succ_tendsto_zero ?_,
    isLittleO_nat_of_div_succ_tendsto_zero ?_,
    isLittleO_nat_of_div_succ_tendsto_zero (by simp),
    isLittleO_nat_of_div_succ_tendsto_zero (by simp),
    isLittleO_nat_of_div_succ_tendsto_zero ?_⟩
  · -- `q n / (n + 1) → 0`.
    have ho9 : Tendsto (fun n ↦ 9 * ((1 / (g n) ^ 2) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h := ho.const_mul 9; rwa [mul_zero] at h
    refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n ↦ ?_)
      ho9
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((hq_ub n).trans ?_) (Nat.cast_nonneg _)
    have : 1 / g n ≤ 1 / (g n) ^ 2 := by
      have : 1 / (g n) ^ 2 = (1 / g n) * (1 / g n) := by ring
      nlinarith [hinv1 n]
    linarith
  · -- `min (m n) (n + 1) / (n + 1) → 0`.
    have ho25 : Tendsto (fun n ↦ 25 * ((1 / (g n) ^ 2) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h := ho.const_mul 25; rwa [mul_zero] at h
    refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n ↦ ?_)
      ho25
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((Nat.cast_le.mpr (min_le_left _ _)).trans (hm_ub n)) (Nat.cast_nonneg _)
  · -- `c n / (n + 1) → 0`.
    have hsub := rpow_log_o_of_inv_sq_o (a := 1) (b := 2) (by norm_num) hg0 hg1 ho
    have hlogm := rpow_log_o_of_inv_sq_o (a := 0) (b := 1) (by norm_num) hg0 hg1 ho
    simp only [Real.rpow_one, Real.rpow_zero, one_mul, pow_one] at hsub hlogm
    have hcomb := ((clog_div_succ_tendsto_zero.const_mul 5).add (hlogm.const_mul 44)).add
      (hsub.const_mul 2000)
    simp only [mul_zero, add_zero] at hcomb
    refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) hcomb
    have hlog2g : (1 / 2 : ℝ) ≤ Real.log (2 / g n) := by
      have h2g : 2 ≤ 2 / g n := by rw [div_eq_mul_one_div]; linarith [hinv1 n]
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hp : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.add_one_le_exp (-(1 / 2 : ℝ))]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr this).trans
        (Real.log_le_log (by norm_num) h2g)
    have hcl_k : (Nat.clog 2 ((m n) ^ 2 * (n + 1) ^ 2 + (n + 1)) : ℝ) ≤
        5 * (Nat.clog 2 (n + 1) : ℝ) + 30 * Real.log (2 / g n) := by
      have hk_le : (m n) ^ 2 * (n + 1) ^ 2 + (n + 1) ≤
          2 ^ (2 * Nat.clog 2 (m n + 1) + 2 * Nat.clog 2 (n + 1) + 1) := by
        have hm_p := Nat.le_pow_clog Nat.one_lt_two (m n + 1)
        have hn_p := Nat.le_pow_clog Nat.one_lt_two (n + 1)
        have h1 : (m n) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (m n + 1)) := by
          rw [mul_comm 2, pow_mul]; exact Nat.pow_le_pow_left (by omega) 2
        have h2 : (n + 1) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (n + 1)) := by
          rw [mul_comm 2, pow_mul]; exact Nat.pow_le_pow_left hn_p 2
        have hmul : (m n) ^ 2 * (n + 1) ^ 2 ≤
            2 ^ (2 * Nat.clog 2 (m n + 1) + 2 * Nat.clog 2 (n + 1)) := by
          rw [pow_add]; exact Nat.mul_le_mul h1 h2
        have hn_le : n + 1 ≤ 2 ^ (2 * Nat.clog 2 (m n + 1) + 2 * Nat.clog 2 (n + 1)) :=
          hn_p.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc (m n) ^ 2 * (n + 1) ^ 2 + (n + 1)
            ≤ 2 ^ (2 * Nat.clog 2 (m n + 1) + 2 * Nat.clog 2 (n + 1)) +
                2 ^ (2 * Nat.clog 2 (m n + 1) + 2 * Nat.clog 2 (n + 1)) :=
              Nat.add_le_add hmul hn_le
          _ = 2 ^ (2 * Nat.clog 2 (m n + 1) + 2 * Nat.clog 2 (n + 1) + 1) := by
              rw [pow_succ, Nat.mul_two]
      have hcr : (Nat.clog 2 ((m n) ^ 2 * (n + 1) ^ 2 + (n + 1)) : ℝ) ≤
          2 * (Nat.clog 2 (m n + 1) : ℝ) + 2 * (Nat.clog 2 (n + 1) : ℝ) + 1 := by
        exact_mod_cast (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hk_le
      have hcn0 : 0 ≤ (Nat.clog 2 (n + 1) : ℝ) := Nat.cast_nonneg _
      linarith [hclog_m1 n]
    have hcl_m13 : (Nat.clog 2 (m n + 1) : ℝ) ≤ 13 * Real.log (2 / g n) := by
      have h2g : 2 ≤ 2 / g n := by rw [div_eq_mul_one_div]; linarith [hinv1 n]
      have hle : ((m n + 1 : ℕ) : ℝ) ≤ (2 / g n) ^ (5 : ℕ) := by
        have hm1 : ((m n + 1 : ℕ) : ℝ) ≤ 26 * (1 / g n) ^ (2 : ℕ) := by
          have := hm_ub n; rw [Nat.cast_add, Nat.cast_one]
          simpa [one_div, inv_pow] using (show (m n : ℝ) + 1 ≤ 26 * (1 / (g n) ^ 2) by
            linarith [hinv2 n])
        have hpow : (2 / g n) ^ (5 : ℕ) = 32 * (1 / g n) ^ (2 : ℕ) * (1 / g n) ^ (3 : ℕ) := by
          ring
        have h3 : 1 ≤ (1 / g n) ^ (3 : ℕ) := one_le_pow₀ (hinv1 n)
        nlinarith [show 0 ≤ (1 / g n) ^ (2 : ℕ) by positivity]
      have hcl := nat_clog_le_two_log_add_one (show 1 ≤ m n + 1 by omega)
      have hl : Real.log ((m n + 1 : ℕ) : ℝ) ≤ 5 * Real.log (2 / g n) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
      linarith
    have hprod2 : (Nat.clog 2 (m n) : ℝ) *
        ((q n : ℝ) + (q n : ℝ) * (Nat.clog 2 (m n + 1) : ℝ)) ≤
        2000 * ((1 / g n) * (Real.log (2 / g n)) ^ 2) := by
      have hgn := hg0 n
      have hcm : (Nat.clog 2 (m n) : ℝ) ≤ 13 * Real.log (2 / g n) :=
        (Nat.cast_le.mpr (Nat.clog_mono_right 2 (Nat.le_succ _))).trans hcl_m13
      have h1 : 1 + (Nat.clog 2 (m n + 1) : ℝ) ≤ 15 * Real.log (2 / g n) := by
        linarith [hcl_m13]
      calc (Nat.clog 2 (m n) : ℝ) * ((q n : ℝ) + (q n : ℝ) * (Nat.clog 2 (m n + 1) : ℝ))
          = (Nat.clog 2 (m n) : ℝ) * ((q n : ℝ) * (1 + (Nat.clog 2 (m n + 1) : ℝ))) := by ring
        _ ≤ (13 * Real.log (2 / g n)) * ((9 * (1 / g n)) * (15 * Real.log (2 / g n))) :=
            mul_le_mul hcm (mul_le_mul (hq_ub n) h1 (by linarith) (by positivity))
              (by positivity) (by linarith)
        _ = 1755 * ((1 / g n) * (Real.log (2 / g n)) ^ 2) := by ring
        _ ≤ 2000 * ((1 / g n) * (Real.log (2 / g n)) ^ 2) := by
            nlinarith [show 0 ≤ (1 / g n) * (Real.log (2 / g n)) ^ 2 by positivity]
    have hc_le : (c n : ℝ) ≤ 5 * (Nat.clog 2 (n + 1) : ℝ) + 44 * Real.log (2 / g n) +
        2000 * ((1 / g n) * (Real.log (2 / g n)) ^ 2) := by
      dsimp only [c]; push_cast; linarith [hcl_k, hclog_m1 n, hprod2]
    calc (c n : ℝ) / ((n + 1 : ℕ) : ℝ)
        ≤ (5 * (Nat.clog 2 (n + 1) : ℝ) + 44 * Real.log (2 / g n) +
            2000 * ((1 / g n) * (Real.log (2 / g n)) ^ 2)) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hc_le (by positivity)
      _ = 5 * ((Nat.clog 2 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) +
            44 * (Real.log (2 / g n) / ((n + 1 : ℕ) : ℝ)) +
            2000 * (((1 / g n) * (Real.log (2 / g n)) ^ 2) / ((n + 1 : ℕ) : ℝ)) := by ring

/-! ### Section 3.1.1: One-Round Sample-And-Verify Protocol and Theorem 3.4 -/

/-- Decode a bundled one-round prover reply `(W, w_0, ..., w_{bk - 1})` from its bit list. -/
private def decodeOneRoundMsg (m ℓ : ℕ) (bs : List Bool) :
    Option (Fin (m + 1) × (Fin (numBlocks m ℓ) → Fin (ℓ + 1))) :=
  let cW := Nat.clog 2 (m + 1)
  match decodeFin (m + 1) (bs.take cW),
      decodeVec (Nat.clog 2 (ℓ + 1)) (decodeFin (ℓ + 1)) (numBlocks m ℓ) (bs.drop cW) with
  | some W, some w => some (W, w)
  | _, _ => none

private lemma decodeOneRoundMsg_encode {m ℓ : ℕ} (W : Fin (m + 1))
    (w : Fin (numBlocks m ℓ) → Fin (ℓ + 1)) :
    decodeOneRoundMsg m ℓ (encodeFin W ++ encodeVec encodeFin w) = some (W, w) := by
  have hlen : (encodeFin W).length = Nat.clog 2 (m + 1) := length_encodeFin W
  unfold decodeOneRoundMsg
  dsimp only
  rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le,
    List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_of_le hlen.le, List.nil_append,
    decodeFin_encodeFin,
    decodeVec_encodeVec (fun i : Fin (ℓ + 1) ↦ length_encodeFin i)
      (fun i : Fin (ℓ + 1) ↦ decodeFin_encodeFin i) w]

/-- **One-Round Sample-And-Verify Protocol** (Figure 2, `hamming_weight.tex:168-210`): in a single
round (`rounds = 1`), the verifier sends a pairwise-independent hash seed `sd : Fin k`, the prover
replies with `(W, w_0, ..., w_{bk - 1})`, and the verifier checks the tolerant weight threshold,
block-sum consistency, and executes the multi-scale block checker `oneRoundCheckProg` on `x ∘ h`. -/
noncomputable def oneRoundHWProto (n m ℓ σ : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ) (ε_c ε_f : ℝ) {k : ℕ}
    (ν : PMF (Fin k)) (evalH : Fin k → Fin m → Fin n) :
    OracleProtocol (Fin n) Bool (Fin n) Bool PUnit :=
  let g := toleranceGap ε_c ε_f
  let d := g / 4 * (m : ℝ)
  { rounds := 1
    VState := Fin k × OneRoundCoins m ℓ d (1 / 6) ×
      Option (Fin (m + 1) × (Fin (numBlocks m ℓ) → Fin (ℓ + 1)))
    PState := PUnit
    vInit := ν.bind fun sd ↦ (oneRoundCoinsPMF hm hℓ d (1 / 6)).map fun coins ↦ (sd, coins, none)
    pInit := PMF.pure PUnit.unit
    vSend := fun _ st ↦ .ret (encodeFin st.1, st)
    vRecv := fun _ st mp ↦ (st.1, st.2.1, decodeOneRoundMsg m ℓ mp)
    pRespond := fun _ _ mv ↦
      match decodeFin k mv with
      | none => .ret ([], PUnit.unit)
      | some sd =>
        (queryVecDedup (evalH sd)).andThen fun y ↦
          let W : Fin (m + 1) :=
            ⟨absHammingWeight y, Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          let w : Fin (numBlocks m ℓ) → Fin (ℓ + 1) := fun r ↦
            ⟨intervalHW y (blockLo ℓ r) (blockLen m ℓ r),
              Nat.lt_succ_of_le ((intervalHW_le y _ _).trans
                ((block_partition_props hm hℓ).2.1 r).2.1)⟩
          .ret (encodeFin W ++ encodeVec encodeFin w, PUnit.unit)
    vDecide := fun st ↦
      match st.2.2 with
      | none => .ret false
      | some (W, w) =>
        if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 ∧
            (∀ r, (w r).1 ≤ blockLen m ℓ r) ∧ (∑ r, (w r).1) = W.1 then
          (oneRoundCheckProg hm hℓ (fun r ↦ (w r).1) st.2.1).mapOracle (evalH st.1) (fun _ b ↦ b)
        else
          .ret false }

/-- **Theorem 3.4 (One-Round dsIPP for Hamming Weight)** (`\label{thm:one-round-hw}`,
`hamming_weight.tex:214-250`): for every `0 < n`, `σ : ℕ`, and `0 ≤ ε_c < ε_f ≤ 1` with
`g = ε_f - ε_c`, there exists a single-round (`P.rounds = 1`) `(ε_c, ε_f)`-IPP for `HW_n(σ)` with
verifier queries `qV ≤ 2000000 · (1 / g)^{4/3} · ln³(2 / g) = Õ(1 / g^{4/3})`, honest-prover
distinct queries `min m n ≤ ⌈96 / g²⌉₊ = O(1 / g²)`, and communication
`c ≤ 5 · ⌈log₂ n⌉ + 250 · (1 / g)^{4/3} · ln(2 / g) = O(log n) + Õ(1 / g^{4/3})` bits. -/
theorem oneRoundHW_isHWIPP {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n) {ε_c ε_f : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1) :
    let g := toleranceGap ε_c ε_f
    let m := ⌈96 / g ^ 2⌉₊
    let d := g / 4 * (m : ℝ)
    let ℓ := max 1 ⌈d ^ ((2 : ℝ) / 3)⌉₊
    let qV := oneRoundQueries m ℓ d (1 / 6)
    ∃ (k : ℕ) (c : ℕ) (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit),
      k ≤ m ^ 2 * n ^ 2 + n ∧
      c = Nat.clog 2 k + Nat.clog 2 (m + 1) + numBlocks m ℓ * Nat.clog 2 (ℓ + 1) ∧
      IsHWIPP n σ ε_c ε_f P ∧
      P.rounds = 1 ∧
      (∀ x, P.VerifierQueriesAtMost x qV) ∧
      (∀ x, P.VerifierSamplesAtMost x 0) ∧
      (∀ x, P.ProverDistinctQueriesAtMost x x (min m n)) ∧
      (∀ x, P.ProverQueriesFilteredAtMost (fun _ ↦ true) x x m) ∧
      (∀ x, P.ProverSamplesAtMost x x 0) ∧
      (∀ x, P.CommBitsAtMost x x c) ∧
      (qV : ℝ) ≤ 2000000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 3 ∧
      (c : ℝ) ≤ 5 * (Nat.clog 2 n : ℝ) + 250 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by
  intro g m d ℓ qV
  have hg0 : 0 < g := toleranceGap_pos hε
  have hg1 : g ≤ 1 := toleranceGap_le_one hεc hεf
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hℓ : 0 < ℓ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hd0 : 0 < d := by dsimp [d]; positivity
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, _, ν, evalH, hk_le, h1, h2⟩ :=
    exists_pairwiseIndependentPMF_card_le (Fin m) (Fin n)
  simp only [Fintype.card_fin] at hk_le
  let P := oneRoundHWProto n m ℓ σ hm hℓ ε_c ε_f ν evalH
  let c := Nat.clog 2 k + Nat.clog 2 (m + 1) + numBlocks m ℓ * Nat.clog 2 (ℓ + 1)
  obtain ⟨hcomm_blk, hqV_ub⟩ := oneRound_canonical_complexity hg0 hg1
  -- Pairwise-independent Chebyshev concentration on `x ∘ evalH sd`.
  have hcheb : ∀ (x : Fin n → Bool) {τ : ℝ}, 0 < τ →
      ((ν.toOuterMeasure {sd : Fin k |
        τ ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|}).toReal) ≤
        1 / (4 * (m : ℝ) * τ ^ 2) := by
    intro x τ hτ
    let ind : Fin n → ℝ := fun idx ↦ if x idx = true then 1 else 0
    have hind : ∀ idx, ind idx ∈ Set.Icc (0 : ℝ) 1 := fun idx ↦ by
      dsimp [ind]; split_ifs <;> constructor <;> norm_num
    have h1' : ∀ h : Fin m → Fin n,
        (∑ i : Fin m, ind (h i)) / (m : ℝ) = relHammingWeight (fun i ↦ x (h i)) :=
      fun h ↦ relHammingWeight_eq_ind_avg _ (fun i ↦ ind (h i)) fun _ ↦ rfl
    have h2' : (∑ idx : Fin n, ind idx) / (n : ℝ) = relHammingWeight x :=
      relHammingWeight_eq_ind_avg x ind fun _ ↦ rfl
    have hpre : {sd : Fin k |
        τ ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|} =
        evalH ⁻¹' {h : Fin m → Fin n |
          τ ≤ |(∑ i : Fin m, ind (h i)) / (Fintype.card (Fin m) : ℝ) -
            (∑ idx : Fin n, ind idx) / (Fintype.card (Fin n) : ℝ)|} := by
      ext sd; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin, h1', h2']
    rw [hpre, ← PMF.toOuterMeasure_map_apply]
    simpa [Fintype.card_fin] using h1.empirical_mean_chebyshev h2 (by simpa using hm) ind hind hτ
  have hm_lb : 96 / g ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hmg2 : 1 / ((m : ℝ) * g ^ 2) ≤ 1 / 96 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_right hm_lb (sq_nonneg g)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hg0).ne'] at this
  refine ⟨k, c, P, hk_le, rfl, ⟨hεc, hε, hεf, fun x hclose ↦ ?_, fun x hfar C ↦ ?_⟩,
    rfl, fun x st _ ↦ ?_, fun x st _ ↦ ?_, fun x st _ sp _ ↦ ?_, fun x st _ sp _ ↦ ?_,
    fun x st _ sp _ ↦ ?_, fun x st _ sp _ ↦ ?_, hqV_ub, ?_⟩
  · -- Completeness ≥ 2 / 3 (in fact ≥ 1 - 1/24 - 1/6 = 19/24).
    have hrun : P.runAgainst x unitPMF (P.honestStrategy x unitPMF) =
        ν.bind fun sd ↦
          let y : Fin m → Bool := fun i ↦ x (evalH sd i)
          let w : Fin (numBlocks m ℓ) → ℕ := fun r ↦ intervalHW y (blockLo ℓ r) (blockLen m ℓ r)
          if |relHammingWeight y - (σ : ℝ) / (n : ℝ)| ≤ ε_c + g / 4 then
            (oneRoundCoinsPMF hm hℓ d (1 / 6)).map (oneRoundAllPass hm hℓ y w)
          else PMF.pure false := by
      have h0 : 0 < P.rounds := Nat.one_pos
      have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
      change ((ν.bind fun sd ↦
        (oneRoundCoinsPMF hm hℓ d (1 / 6)).map fun coins ↦ (sd, coins, none)).bind fun sv₀ ↦
        (PMF.pure PUnit.unit).bind fun sp₀ ↦
          P.runFrom x unitPMF (P.honestStrategy x unitPMF) 0 sv₀ sp₀) = _
      simp only [PMF.bind_bind, PMF.bind_map, PMF.pure_bind]
      dsimp only [Function.comp_def]
      refine pmf_bind_congr _ fun sd _ ↦ ?_
      have hcoin : ∀ coins : OneRoundCoins m ℓ d (1 / 6),
          P.runFrom x unitPMF (P.honestStrategy x unitPMF) 0 (sd, coins, none) PUnit.unit =
            let y : Fin m → Bool := fun i ↦ x (evalH sd i)
            let w : Fin (numBlocks m ℓ) → ℕ := fun r ↦ intervalHW y (blockLo ℓ r) (blockLen m ℓ r)
            if |relHammingWeight y - (σ : ℝ) / (n : ℝ)| ≤ ε_c + g / 4 then
              PMF.pure (oneRoundAllPass hm hℓ y w coins)
            else PMF.pure false := by
        intro coins
        let sp0 : P.PState := PUnit.unit
        refine (P.runFrom_honest_lt x x unitPMF h0 (sd, coins, none) sp0).trans ?_
        have hvs : P.vSend ⟨0, h0⟩ (sd, coins, none) =
            .ret (encodeFin sd, (sd, coins, none)) := rfl
        have hpr : (P.pRespond ⟨0, h0⟩ sp0 (encodeFin sd)).eval x unitPMF =
            let y : Fin m → Bool := fun i ↦ x (evalH sd i)
            let W : Fin (m + 1) := ⟨absHammingWeight y,
              Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
            let w : Fin (numBlocks m ℓ) → Fin (ℓ + 1) := fun r ↦
              ⟨intervalHW y (blockLo ℓ r) (blockLen m ℓ r),
                Nat.lt_succ_of_le ((intervalHW_le y _ _).trans
                  ((block_partition_props hm hℓ).2.1 r).2.1)⟩
            PMF.pure ((encodeFin W ++ encodeVec encodeFin w, sp0) : List Bool × P.PState) := by
          dsimp only [P, sp0, oneRoundHWProto]
          rw [decodeFin_encodeFin, OracleProg.eval_andThen,
            (queryVecDedup_spec x unitPMF (evalH sd)).1, PMF.pure_bind]
          exact OracleProg.eval_ret _ _ _
        simp only [hvs, OracleProg.eval_ret, PMF.pure_bind, hpr]
        refine (P.runFrom_ge x unitPMF (P.honestStrategy x unitPMF) h1ge _ _).trans ?_
        have hvr : ∀ (W : Fin (m + 1)) (w : Fin (numBlocks m ℓ) → Fin (ℓ + 1)),
            P.vRecv ⟨0, h0⟩ (sd, coins, none) (encodeFin W ++ encodeVec encodeFin w) =
              (sd, coins, some (W, w)) := fun W w ↦ by
          dsimp only [P, oneRoundHWProto]; rw [decodeOneRoundMsg_encode]
        rw [hvr]; dsimp only [P, oneRoundHWProto, g, d]
        let y : Fin m → Bool := fun i ↦ x (evalH sd i)
        have hvalid : (∀ r, intervalHW y (blockLo ℓ r) (blockLen m ℓ r) ≤ blockLen m ℓ r) ∧
            (∑ r, intervalHW y (blockLo ℓ r) (blockLen m ℓ r)) = absHammingWeight y :=
          ⟨fun r ↦ intervalHW_le y _ _, (block_partition_props hm hℓ).2.2 y⟩
        by_cases hpass : |relHammingWeight y - (σ : ℝ) / (n : ℝ)| ≤ ε_c + g / 4
        · have hc' : |(absHammingWeight y : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ)| ≤
              ε_c + toleranceGap ε_c ε_f / 4 ∧
              (∀ r, intervalHW y (blockLo ℓ r) (blockLen m ℓ r) ≤ blockLen m ℓ r) ∧
              (∑ r, intervalHW y (blockLo ℓ r) (blockLen m ℓ r)) = absHammingWeight y :=
            ⟨hpass, hvalid.1, hvalid.2⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc' h,
            ite_eq_left_iff.mpr fun h ↦ absurd hpass h, OracleProg.eval_mapOracle]
          exact (oneRoundCheckProg_spec hm hℓ y unitPMF _ coins).1
        · have hnc : ¬(|(absHammingWeight y : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ)| ≤
              ε_c + toleranceGap ε_c ε_f / 4 ∧
              (∀ r, intervalHW y (blockLo ℓ r) (blockLen m ℓ r) ≤ blockLen m ℓ r) ∧
              (∑ r, intervalHW y (blockLo ℓ r) (blockLen m ℓ r)) = absHammingWeight y) :=
            fun h ↦ hpass h.1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
            ite_eq_right_iff.mpr fun h ↦ absurd h hpass, OracleProg.eval_ret]
      simp_rw [hcoin]
      by_cases hpass : |relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ)| ≤
          ε_c + g / 4
      · simp only [hpass, ↓reduceIte]; rfl
      · simp only [hpass, ↓reduceIte]
        ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change 1 - 1 / 3 ≤ ((P.runAgainst x unitPMF (P.honestStrategy x unitPMF)) true).toReal
    rw [hrun, pmf_bool_true_eq_outerMeasure]
    let bad : Set (Fin k) :=
      {sd | g / 4 ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|}
    have hbad : (ν.toOuterMeasure bad).toReal ≤ 1 / 24 := by
      refine (hcheb x (by positivity)).trans ?_
      have : 1 / (4 * (m : ℝ) * (g / 4) ^ 2) = 4 * (1 / ((m : ℝ) * g ^ 2)) := by field_simp
      rw [this]; linarith
    let F : Fin k → PMF Bool := fun sd ↦
      let y : Fin m → Bool := fun i ↦ x (evalH sd i)
      let w : Fin (numBlocks m ℓ) → ℕ := fun r ↦ intervalHW y (blockLo ℓ r) (blockLen m ℓ r)
      if |relHammingWeight y - (σ : ℝ) / (n : ℝ)| ≤ ε_c + g / 4 then
        (oneRoundCoinsPMF hm hℓ d (1 / 6)).map (oneRoundAllPass hm hℓ y w)
      else PMF.pure false
    have hrej_le := pmf_bind_prob_le_split ν (fun sd ↦ (F sd).map Bool.not) badᶜ {true}
      (b := 1 / 6) (by norm_num) fun sd _ hsd ↦ by
        simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hsd
        have hpass : |relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ)| ≤
            ε_c + g / 4 := by
          have htri : |relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ)| ≤
              |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x| +
                |relHammingWeight x - (σ : ℝ) / (n : ℝ)| := by
            have : relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ) =
                (relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x) +
                  (relHammingWeight x - (σ : ℝ) / (n : ℝ)) := by ring
            rw [this]; exact abs_add_le _ _
          have hcx : |relHammingWeight x - (σ : ℝ) / (n : ℝ)| ≤ ε_c := by
            have hc' : stringPropDist x (hammingWeightSet n σ) ≤ ε_c := hclose
            rwa [stringPropDist_hammingWeightSet hn hσ x, hwDist_le_iff] at hc'
          linarith
        dsimp only [F]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpass h, PMF.toOuterMeasure_map_apply,
          show Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp,
          pmf_prob_compl, PMF.toOuterMeasure_map_apply]
        have hcmp := oneRoundCheck_complete hm hℓ (d := d)
          (show (0 : ℝ) < 1 / 6 by norm_num) (fun i ↦ x (evalH sd i))
          (fun r ↦ intervalHW (fun i ↦ x (evalH sd i)) (blockLo ℓ r) (blockLen m ℓ r)) fun _ ↦ rfl
        change 1 - ((oneRoundCoinsPMF hm hℓ d (1 / 6)).toOuterMeasure
          {c | oneRoundAllPass hm hℓ _ _ c = true}).toReal ≤ 1 / 6
        linarith
    have hnot_eq : ((ν.bind fun sd ↦ (F sd).map Bool.not).toOuterMeasure {true}).toReal =
        1 - ((ν.bind F).toOuterMeasure {true}).toReal := by
      rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply]
      have : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [this, pmf_prob_compl]
    rw [compl_compl] at hrej_le
    change 1 - 1 / 3 ≤ ((ν.bind F).toOuterMeasure {true}).toReal
    linarith
  · -- Soundness ≤ 1 / 3 (in fact ≤ 1/96 + 1/6 = 17/96).
    have hrun : P.runAgainst x unitPMF C =
        ν.bind fun sd ↦ C.init.bind fun sc₀ ↦
          (C.respond ⟨0, Nat.one_pos⟩ sc₀ (encodeFin sd)).bind fun resP ↦
            match decodeOneRoundMsg m ℓ resP.1 with
            | none => PMF.pure false
            | some (W, w) =>
              if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 ∧
                  (∀ r, (w r).1 ≤ blockLen m ℓ r) ∧ (∑ r, (w r).1) = W.1 then
                (oneRoundCoinsPMF hm hℓ d (1 / 6)).map
                  (oneRoundAllPass hm hℓ (fun i ↦ x (evalH sd i)) (fun r ↦ (w r).1))
              else PMF.pure false := by
      have h0 : 0 < P.rounds := Nat.one_pos
      have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
      change ((ν.bind fun sd ↦
        (oneRoundCoinsPMF hm hℓ d (1 / 6)).map fun coins ↦ (sd, coins, none)).bind fun sv₀ ↦
        C.init.bind fun sc₀ ↦ P.runFrom x unitPMF C 0 sv₀ sc₀) = _
      simp only [PMF.bind_bind, PMF.bind_map]
      dsimp only [Function.comp_def]
      refine pmf_bind_congr _ fun sd _ ↦ ?_
      rw [PMF.bind_comm]
      refine pmf_bind_congr _ fun sc₀ _ ↦ ?_
      have hstep : ∀ coins,
          P.runFrom x unitPMF C 0 (sd, coins, none) sc₀ =
            (C.respond ⟨0, Nat.one_pos⟩ sc₀ (encodeFin sd)).bind fun resP ↦
              match decodeOneRoundMsg m ℓ resP.1 with
              | none => PMF.pure false
              | some (W, w) =>
                if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 ∧
                    (∀ r, (w r).1 ≤ blockLen m ℓ r) ∧ (∑ r, (w r).1) = W.1 then
                  PMF.pure (oneRoundAllPass hm hℓ (fun i ↦ x (evalH sd i)) (fun r ↦ (w r).1) coins)
                else PMF.pure false := by
        intro coins
        refine (P.runFrom_lt x unitPMF C h0 _ _).trans ?_
        have hvs : P.vSend ⟨0, h0⟩ (sd, coins, none) = .ret (encodeFin sd, (sd, coins, none)) := rfl
        simp only [hvs, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        refine (P.runFrom_ge x unitPMF C h1ge _ _).trans ?_
        dsimp only [P, oneRoundHWProto, g, d]
        cases decodeOneRoundMsg m ℓ resP.1 with
        | none => rfl
        | some Ww =>
          rcases Ww with ⟨W, w⟩; dsimp only; split_ifs
          · rw [OracleProg.eval_mapOracle]
            exact (oneRoundCheckProg_spec hm hℓ (fun i ↦ x (evalH sd i)) unitPMF _ coins).1
          · rfl
      simp_rw [hstep]
      rw [PMF.bind_comm]
      refine pmf_bind_congr _ fun resP _ ↦ ?_
      cases decodeOneRoundMsg m ℓ resP.1 with
      | none =>
        dsimp only; ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      | some Ww =>
        rcases Ww with ⟨W, w⟩; dsimp only; split_ifs
        · rfl
        · ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change ((P.runAgainst x unitPMF C) true).toReal ≤ 1 / 3
    rw [hrun, pmf_bool_true_eq_outerMeasure]
    let bad : Set (Fin k) :=
      {sd | g / 2 ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|}
    have hbad : (ν.toOuterMeasure bad).toReal ≤ 1 / 96 := by
      refine (hcheb x (by positivity)).trans ?_
      have : 1 / (4 * (m : ℝ) * (g / 2) ^ 2) = 1 / ((m : ℝ) * g ^ 2) := by field_simp; ring
      rwa [this]
    refine (pmf_bind_prob_le_split ν _ badᶜ {true} (b := 1 / 6) (by norm_num)
      fun sd _ hsd ↦ ?_).trans (by rw [compl_compl]; linarith)
    simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hsd
    refine pmf_bind_prob_le C.init _ {true} (by norm_num) fun sc₀ _ ↦
      pmf_bind_prob_le _ _ {true} (by norm_num) fun resP _ ↦ ?_
    cases decodeOneRoundMsg m ℓ resP.1 with
    | none => simp
    | some Ww =>
      rcases Ww with ⟨W, w⟩; dsimp only; split_ifs with hok
      · rw [PMF.toOuterMeasure_map_apply]
        have hgap : d < |(W.1 : ℝ) - (absHammingWeight (fun i ↦ x (evalH sd i)) : ℝ)| := by
          have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hrel : g / 4 < |(W.1 : ℝ) / (m : ℝ) -
            relHammingWeight (fun i ↦ x (evalH sd i))| := by
            have hf' : ε_f < stringPropDist x (hammingWeightSet n σ) := hfar
            rw [stringPropDist_hammingWeightSet hn hσ x, lt_hwDist_iff] at hf'
            have htri : |relHammingWeight x - (σ : ℝ) / (n : ℝ)| ≤
                |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x| +
                  |(W.1 : ℝ) / (m : ℝ) - relHammingWeight (fun i ↦ x (evalH sd i))| +
                  |(W.1 : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ)| := by
              have h1 : relHammingWeight x - (σ : ℝ) / (n : ℝ) =
                  -(relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x) -
                    ((W.1 : ℝ) / (m : ℝ) - relHammingWeight (fun i ↦ x (evalH sd i))) +
                    ((W.1 : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ)) := by ring
              rw [h1]
              have ha := abs_add_le
                (-(relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x) -
                  ((W.1 : ℝ) / (m : ℝ) - relHammingWeight (fun i ↦ x (evalH sd i))))
                ((W.1 : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ))
              have hb := abs_sub
                (-(relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x))
                ((W.1 : ℝ) / (m : ℝ) - relHammingWeight (fun i ↦ x (evalH sd i)))
              rw [abs_neg] at hb; linarith
            have : ε_f - ε_c = g := rfl
            linarith [hok.1]
          have hdiv : |(W.1 : ℝ) / (m : ℝ) - relHammingWeight (fun i ↦ x (evalH sd i))| =
              |(W.1 : ℝ) - (absHammingWeight (fun i ↦ x (evalH sd i)) : ℝ)| / (m : ℝ) := by
            rw [abs_sub_comm, relHammingWeight_sub_div, abs_div, abs_of_pos hm_r, abs_sub_comm]
          rw [hdiv, lt_div_iff₀ hm_r] at hrel
          exact hrel
        exact oneRoundCheck_sound hm hℓ hd0 (show (0 : ℝ) < 1 / 6 by norm_num)
          (show (1 / 6 : ℝ) < 1 by norm_num)
          (fun i ↦ x (evalH sd i)) (fun r ↦ (w r).1) hok.2.1 hok.2.2 hgap
      · simp
  · -- Verifier query complexity ≤ qV.
    refine (P.vQueryFrom_iff (fun _ ↦ true) x 0 st qV).mpr ?_
    have h0 : 0 < P.rounds := Nat.one_pos
    have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
    simp only [h0, ↓reduceDIte]; dsimp only [P,
      oneRoundHWProto]; simp only [OracleProg.queryBudget_ret]
    intro mp
    refine (P.vQueryFrom_iff (fun _ ↦ true) x 1 _ qV).mpr ?_
    simp only [h1ge, ↓reduceDIte]; dsimp only [P, oneRoundHWProto]
    cases decodeOneRoundMsg m ℓ mp with
    | none => trivial
    | some Ww =>
      rcases Ww with ⟨W, w⟩; dsimp only; split_ifs
      · exact OracleProg.queryBudget_mapOracle (evalH st.1) (fun _ b ↦ b) x (fun _ ↦ true)
          (oneRoundCheckProg_spec hm hℓ (fun i ↦ x (evalH st.1 i)) unitPMF _ st.2.1).2.1
      · trivial
  · -- Verifier samples ≤ 0.
    refine (P.vSampleFrom_iff x 0 st 0).mpr ?_
    have h0 : 0 < P.rounds := Nat.one_pos
    have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
    simp only [h0, ↓reduceDIte]; dsimp only [P, oneRoundHWProto]
    simp only [OracleProg.sampleBudget_ret]; intro mp
    refine (P.vSampleFrom_iff x 1 _ 0).mpr ?_
    simp only [h1ge, ↓reduceDIte]; dsimp only [P, oneRoundHWProto]
    cases decodeOneRoundMsg m ℓ mp with
    | none => trivial
    | some Ww =>
      rcases Ww with ⟨W, w⟩; dsimp only; split_ifs
      · exact OracleProg.sampleBudget_mapOracle (evalH st.1) (fun _ b ↦ b) x
          (oneRoundCheckProg_spec hm hℓ (fun i ↦ x (evalH st.1 i)) unitPMF _ st.2.1).2.2
      · trivial
  · -- Prover distinct queries ≤ min m n.
    refine (P.pDistinctFrom_iff x x (min m n) 0 st sp ∅).mpr ?_
    have h0 : 0 < P.rounds := Nat.one_pos
    have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
    simp only [h0, ↓reduceDIte]; dsimp only [P, oneRoundHWProto]
    simp only [OracleProg.forallOutcomes_ret, decodeFin_encodeFin]
    refine OracleProg.distinctQueryPost_andThen
      ((queryVecDedup_spec x unitPMF (evalH st.1)).2.1 ∅ _ ?_)
    simp only [OracleProg.distinctQueryPost_ret]
    refine (P.pDistinctFrom_iff x x (min m n) 1 _ _ _).mpr ?_
    simp only [h1ge, ↓reduceDIte, empty_union]
    exact (card_image_le_min (evalH st.1)).trans (by simp [Fintype.card_fin])
  · -- Prover total queries ≤ m.
    refine (P.pQueryFilteredFrom_iff (fun _ ↦ true) x x 0 st sp m).mpr ?_
    have h0 : 0 < P.rounds := Nat.one_pos
    have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
    have hvs : P.vSend ⟨0, h0⟩ st = .ret (encodeFin st.1, st) := rfl
    let cont : (Fin m → Bool) → OracleProg (Fin n) Bool PUnit (List Bool × P.PState) := fun y ↦
      let W : Fin (m + 1) :=
        ⟨absHammingWeight y, Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
      let w : Fin (numBlocks m ℓ) → Fin (ℓ + 1) := fun r ↦
        ⟨intervalHW y (blockLo ℓ r) (blockLen m ℓ r),
          Nat.lt_succ_of_le ((intervalHW_le y _ _).trans
            ((block_partition_props hm hℓ).2.1 r).2.1)⟩
      .ret (encodeFin W ++ encodeVec encodeFin w, PUnit.unit)
    have hpr : P.pRespond ⟨0, h0⟩ sp (encodeFin st.1) =
        (queryVecDedup (evalH st.1)).andThen cont := by
      dsimp only [P, oneRoundHWProto]; simp only [decodeFin_encodeFin]; rfl
    simp only [h0, ↓reduceDIte, hvs, OracleProg.forallOutcomes_ret, hpr]
    exact (OracleProg.queryBudget_andThen (k := cont) (q := m + 0)
      (post := fun (res : List Bool × P.PState) _ ↦ ∀ r,
        P.pQueryFilteredFrom (fun _ ↦ true) x x 1 (P.vRecv ⟨0, h0⟩ st res.1) res.2 r)
      (queryVecDedup_queryBudget (fun _ ↦ true) x (evalH st.1) 0 fun _ _ r ↦
        (P.pQueryFilteredFrom_iff _ x x 1 _ _ r).mpr (by simp only [h1ge, ↓reduceDIte]))).mono
      (by omega) fun _ _ r₂ h _ ↦ h r₂
  · -- Prover samples ≤ 0.
    refine (P.pSampleFrom_iff x x 0 st sp 0).mpr ?_
    have h0 : 0 < P.rounds := Nat.one_pos
    have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
    simp only [h0, ↓reduceDIte]; dsimp only [P, oneRoundHWProto]
    simp only [OracleProg.forallOutcomes_ret, decodeFin_encodeFin]
    refine OracleProg.sampleBudget_andThen
      ((queryVecDedup_spec x unitPMF (evalH st.1)).2.2.1 0 _ ?_)
    simp only [OracleProg.sampleBudget_ret]
    exact (P.pSampleFrom_iff x x 1 _ _ 0).mpr (by simp only [h1ge, ↓reduceDIte])
  · -- Communication ≤ c.
    refine (P.commFrom_iff x x 0 st sp c).mpr ?_
    have h0 : 0 < P.rounds := Nat.one_pos
    have h1ge : ¬ (1 < P.rounds) := by change ¬ (1 < 1); omega
    have hvs : P.vSend ⟨0, h0⟩ st = .ret (encodeFin st.1, st) := rfl
    let cont : (Fin m → Bool) → OracleProg (Fin n) Bool PUnit (List Bool × P.PState) := fun y ↦
      let W : Fin (m + 1) :=
        ⟨absHammingWeight y, Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
      let w : Fin (numBlocks m ℓ) → Fin (ℓ + 1) := fun r ↦
        ⟨intervalHW y (blockLo ℓ r) (blockLen m ℓ r),
          Nat.lt_succ_of_le ((intervalHW_le y _ _).trans
            ((block_partition_props hm hℓ).2.1 r).2.1)⟩
      .ret (encodeFin W ++ encodeVec encodeFin w, PUnit.unit)
    have hpr : P.pRespond ⟨0, h0⟩ sp (encodeFin st.1) =
        (queryVecDedup (evalH st.1)).andThen cont := by
      dsimp only [P, oneRoundHWProto]; simp only [decodeFin_encodeFin]; rfl
    simp only [h0, ↓reduceDIte, hvs, OracleProg.forallOutcomes_ret, hpr]
    refine OracleProg.forallOutcomes_andThen
      ((queryVecDedup_spec x unitPMF (evalH st.1)).2.2.2 _ ?_)
    dsimp only [cont]; simp only [OracleProg.forallOutcomes_ret]
    refine ⟨?_, (P.commFrom_iff x x 1 _ _ _).mpr (by simp only [h1ge, ↓reduceDIte])⟩
    simp only [List.length_append, length_encodeFin,
      length_encodeVec (fun i : Fin (ℓ + 1) ↦ length_encodeFin i), c]
    omega
  · -- Explicit `O(log n) + Õ(1 / g ^ (4 / 3))` communication bound.
    have hinv1 : 1 ≤ 1 / g := (one_le_div hg0).mpr hg1
    have hg43_1 : 1 ≤ (1 / g) ^ ((4 : ℝ) / 3) := Real.one_le_rpow hinv1 (by norm_num)
    have h2g : 2 ≤ 2 / g := by rw [div_eq_mul_one_div]; linarith
    have hlog2g : (1 / 2 : ℝ) ≤ Real.log (2 / g) := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hp : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.add_one_le_exp (-(1 / 2 : ℝ))]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr this).trans
        (Real.log_le_log (by norm_num) h2g)
    have hcl_m1 : (Nat.clog 2 (m + 1) : ℝ) ≤ 16 * Real.log (2 / g) := by
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (2 / g) ^ (7 : ℕ) := by
        have hlt := (Nat.ceil_lt_add_one (show 0 ≤ 96 / g ^ 2 by positivity)).le
        have h1g2 : 1 ≤ (1 / g) ^ (2 : ℕ) := one_le_pow₀ hinv1
        have hm1' : ((m + 1 : ℕ) : ℝ) ≤ 98 * (1 / g) ^ (2 : ℕ) := by
          rw [Nat.cast_add, Nat.cast_one]
          have : 96 / g ^ 2 = 96 * (1 / g) ^ (2 : ℕ) := by ring
          linarith
        have hp7 : (2 / g) ^ (7 : ℕ) = 128 * (1 / g) ^ (2 : ℕ) * (1 / g) ^ (5 : ℕ) := by ring
        have h5 : 1 ≤ (1 / g) ^ (5 : ℕ) := one_le_pow₀ hinv1
        nlinarith [show 0 ≤ (1 / g) ^ (2 : ℕ) by positivity]
      have hcl := nat_clog_le_two_log_add_one (show 1 ≤ m + 1 by omega)
      have hl : Real.log ((m + 1 : ℕ) : ℝ) ≤ 7 * Real.log (2 / g) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hm1_le
      linarith
    have hcl_k : (Nat.clog 2 k : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) + 34 * Real.log (2 / g) := by
      have hk_p : k ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2 * Nat.clog 2 n + 1) := by
        have h1 : m ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (m + 1)) := by
          rw [mul_comm 2, pow_mul]
          exact Nat.pow_le_pow_left
            ((Nat.le_succ m).trans (Nat.le_pow_clog Nat.one_lt_two (m + 1))) 2
        have h2 : n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 n) := by
          rw [mul_comm 2, pow_mul]
          exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) 2
        have hmul : m ^ 2 * n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2 * Nat.clog 2 n) := by
          rw [pow_add]; exact Nat.mul_le_mul h1 h2
        have hn_p : n ≤ 2 ^ (2 * Nat.clog 2 (m + 1) + 2 * Nat.clog 2 n) :=
          (Nat.le_pow_clog Nat.one_lt_two n).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [pow_succ]; omega
      have hcr : (Nat.clog 2 k : ℝ) ≤ 2 * (Nat.clog 2 (m + 1) : ℝ) + 2 * (Nat.clog 2 n : ℝ) + 1 :=
        by exact_mod_cast (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hk_p
      linarith
    dsimp only [c]; push_cast
    have h50 : 50 * Real.log (2 / g) ≤ 50 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by
      nlinarith
    have hcn0 : 0 ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Theorem 3.4 (Doubly-Sublinear Regime `1 / g² = o(n)`)** (`\label{thm:one-round-hw}`,
`hamming_weight.tex:216`): when `1 / g(n)² = o(n + 1)`, the one-round protocol of
`oneRoundHW_isHWIPP` is doubly sublinear. -/
theorem oneRoundHW_isDoublySublinear {ε_c ε_f : ℕ → ℝ}
    (hεc : ∀ n, 0 ≤ ε_c n) (hε : ∀ n, ε_c n < ε_f n) (hεf : ∀ n, ε_f n ≤ 1)
    (ho : Tendsto (fun n ↦ (1 / (toleranceGap (ε_c n) (ε_f n)) ^ 2) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0))
    {qV qP c : ℕ → ℕ}
    (hqV : ∀ n, (qV n : ℝ) ≤ 2000000 * (1 / toleranceGap (ε_c n) (ε_f n)) ^ ((4 : ℝ) / 3) *
      (Real.log (2 / toleranceGap (ε_c n) (ε_f n))) ^ 3)
    (hqP : ∀ n, qP n ≤ ⌈96 / (toleranceGap (ε_c n) (ε_f n)) ^ 2⌉₊)
    (hc : ∀ n, (c n : ℝ) ≤ 5 * (Nat.clog 2 (n + 1) : ℝ) +
      250 * (1 / toleranceGap (ε_c n) (ε_f n)) ^ ((4 : ℝ) / 3) *
        Real.log (2 / toleranceGap (ε_c n) (ε_f n))) :
    IsDoublySublinear qV qP (fun _ ↦ 0) (fun _ ↦ 0) c := by
  have hg0 : ∀ n, 0 < toleranceGap (ε_c n) (ε_f n) := fun n ↦ toleranceGap_pos (hε n)
  have hg1 : ∀ n, toleranceGap (ε_c n) (ε_f n) ≤ 1 := fun n ↦ toleranceGap_le_one (hεc n) (hεf n)
  refine ⟨isLittleO_nat_of_div_succ_tendsto_zero ?_,
    isLittleO_nat_of_div_succ_tendsto_zero ?_,
    isLittleO_nat_of_div_succ_tendsto_zero (by simp),
    isLittleO_nat_of_div_succ_tendsto_zero (by simp),
    isLittleO_nat_of_div_succ_tendsto_zero ?_⟩
  · have h := (rpow_log_o_of_inv_sq_o (a := 4 / 3) (b := 3) (by norm_num) hg0 hg1 ho).const_mul
      2000000
    simp only [mul_zero] at h
    exact squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ (div_le_div_of_nonneg_right (hqV n) (by positivity)).trans_eq (by ring)) h
  · refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) (by simpa using ho.const_mul 97)
    have hgn := hg0 n
    have hinv1 : 1 ≤ 1 / toleranceGap (ε_c n) (ε_f n) := (one_le_div hgn).mpr (hg1 n)
    have hinv2 : 1 ≤ 1 / (toleranceGap (ε_c n) (ε_f n)) ^ 2 := by
      rw [one_div, ← inv_pow, ← one_div]; exact one_le_pow₀ hinv1
    have h1 := (Nat.cast_le.mpr (hqP n)).trans
      (Nat.ceil_lt_add_one (show 0 ≤ 96 / (toleranceGap (ε_c n) (ε_f n)) ^ 2 by positivity)).le
    have h2 : (qP n : ℝ) ≤ 97 * (1 / (toleranceGap (ε_c n) (ε_f n)) ^ 2) := by
      rw [div_eq_mul_one_div] at h1; linarith
    rw [← mul_div_assoc]
    simpa [one_div] using div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (n + 1))
  · have h1 := (rpow_log_o_of_inv_sq_o (a := 4 / 3) (b := 1) (by norm_num) hg0 hg1 ho).const_mul 250
    have h2 := (clog_div_succ_tendsto_zero.const_mul 5).add h1
    simp only [pow_one, mul_zero, add_zero] at h2
    exact squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ (div_le_div_of_nonneg_right (hc n) (Nat.cast_nonneg _)).trans_eq (by ring)) h2

/-! ### Section 3.2: Optimality — Propositions 3.5 and 3.6 -/

/-- **Proposition 3.5 (Query Complexity Lower Bounds for Tolerant Hamming-Weight IPPs)**
(`\label{prop:hw-query-lower-bounds}`, `hamming_weight.tex:281-381`): for every `n : ℕ` and
`0 ≤ ε_c < ε_f ≤ 1 / 4` with `g = ε_f - ε_c` and `1 / g² ≤ n`, there exists a claimed absolute
weight `σ ≤ n` such that *every* `(ε_c, ε_f)`-IPP `P` for `HW_n(σ)` with worst-case verifier query
complexity `qV` and honest-prover distinct-query complexity `qP` (with arbitrary rounds and
communication) satisfies `Q_V ≥ 1 / (18 g)` and `Q_V + Q_P ≥ 1 / (567 g²)`. -/
theorem hw_query_lower_bounds {n : ℕ} {ε_c ε_f : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1 / 4)
    (hn_ge : 1 / (toleranceGap ε_c ε_f) ^ 2 ≤ (n : ℝ)) :
    let g := toleranceGap ε_c ε_f
    ∃ σ ≤ n,
      ∀ (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit) (qV qP : ℕ),
        IsHWIPP n σ ε_c ε_f P →
        (∀ x, P.VerifierQueriesAtMost x qV) →
        (∀ x, P.ProverDistinctQueriesAtMost x x qP) →
        1 / (18 * g) ≤ (qV : ℝ) ∧ 1 / (567 * g ^ 2) ≤ ((qV + qP : ℕ) : ℝ) := by
  intro g
  have hg0 : 0 < g := toleranceGap_pos hε
  have hg_le : g ≤ 1 / 4 := toleranceGap_le_of_le hεc hεf
  have hn_ge16 : 16 ≤ n := by
    exact_mod_cast (show (16 : ℝ) ≤ 1 / g ^ 2 by
      rw [le_div_iff₀ (sq_pos_of_pos hg0)]; nlinarith).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgn_ge4 : 4 ≤ g * (n : ℝ) := by
    have h1 : 1 ≤ (n : ℝ) * g ^ 2 := (div_le_iff₀ (sq_pos_of_pos hg0)).mp hn_ge
    nlinarith
  -- Rounding-safe slice weights `kY` (YES) and `kN = kY + d` (NO) for `σ = (n + 3) / 4`.
  let σ : ℕ := (n + 3) / 4
  let kY : ℕ := σ + ⌊ε_c * (n : ℝ)⌋₊
  let d : ℕ := ⌊g * (n : ℝ)⌋₊ + 2
  let kN : ℕ := kY + d
  have hσ_lb : (n : ℝ) / 4 ≤ (σ : ℝ) := by
    linarith [show (n : ℝ) ≤ 4 * (σ : ℝ) by exact_mod_cast (show n ≤ 4 * σ by dsimp [σ]; omega)]
  have hσ_ub : (σ : ℝ) ≤ (n : ℝ) / 4 + 3 / 4 := by
    linarith [show 4 * (σ : ℝ) ≤ (n : ℝ) + 3 by
      exact_mod_cast (show 4 * σ ≤ n + 3 by dsimp [σ]; omega)]
  have hfl_c_le : (⌊ε_c * (n : ℝ)⌋₊ : ℝ) ≤ ε_c * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hεc hn_pos.le)
  have hfl_c_gt : ε_c * (n : ℝ) - 1 < (⌊ε_c * (n : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (ε_c * (n : ℝ))]
  have hd_le : (d : ℝ) ≤ (3 / 2 : ℝ) * (g * (n : ℝ)) := by
    have hfl : (⌊g * (n : ℝ)⌋₊ : ℝ) ≤ g * (n : ℝ) := Nat.floor_le (by positivity)
    dsimp [d]; push_cast; linarith
  have hd_gt : g * (n : ℝ) + 1 < (d : ℝ) := by
    dsimp [d]; push_cast; linarith [Nat.lt_floor_add_one (g * (n : ℝ))]
  have hkY_lb : (n : ℝ) / 4 ≤ (kY : ℝ) := by
    dsimp [kY]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊ε_c * (n : ℝ)⌋₊]
  have hkY_ub : (kY : ℝ) ≤ (9 / 16 : ℝ) * (n : ℝ) := by
    have hεcn : ε_c * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by nlinarith
    have h16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge16
    dsimp [kY]; push_cast; linarith
  have hkN_ub : (kN : ℝ) ≤ (11 / 16 : ℝ) * (n : ℝ) := by
    have h16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge16
    have hsum : (⌊ε_c * (n : ℝ)⌋₊ : ℝ) + (⌊g * (n : ℝ)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have hfg : (⌊g * (n : ℝ)⌋₊ : ℝ) ≤ g * (n : ℝ) := Nat.floor_le (by positivity)
      have : ε_c + g = ε_f := add_toleranceGap ε_c ε_f
      nlinarith
    dsimp [kN, kY, d]; push_cast; linarith
  have hkN_le : kN ≤ n := by
    have : (kN : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hkY_le : kY ≤ n := le_trans (Nat.le_add_right kY d) hkN_le
  have hσ_le : σ ≤ n := le_trans (Nat.le_add_right σ _) hkY_le
  have hYES : ∀ x ∈ sliceFinset n kY, hwDist x ((σ : ℝ) / (n : ℝ)) ≤ ε_c := by
    intro x hx
    have hwx : absHammingWeight x = kY := (mem_filter.mp hx).2
    rw [hwDist_div_natCast (by omega), hwx, div_le_iff₀ hn_pos]
    have hsub : (kY : ℝ) - (σ : ℝ) = (⌊ε_c * (n : ℝ)⌋₊ : ℝ) := by dsimp [kY]; push_cast; ring
    rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]; exact hfl_c_le
  have hNO : ∀ x ∈ sliceFinset n kN, ε_f < hwDist x ((σ : ℝ) / (n : ℝ)) := by
    intro x hx
    have hwx : absHammingWeight x = kN := (mem_filter.mp hx).2
    rw [hwDist_div_natCast (by omega), hwx, lt_div_iff₀ hn_pos]
    have hsub : (kN : ℝ) - (σ : ℝ) = (⌊ε_c * (n : ℝ)⌋₊ : ℝ) + (d : ℝ) := by
      dsimp [kN, kY]; push_cast; ring
    have hefg : (ε_c + g) * (n : ℝ) = ε_f * (n : ℝ) := by rw [add_toleranceGap]
    have hgt : ε_f * (n : ℝ) < (kN : ℝ) - (σ : ℝ) := by linarith
    exact lt_of_lt_of_le hgt (le_abs_self _)
  refine ⟨σ, hσ_le, fun P qV qP hipp hV hP ↦ ⟨?_, ?_⟩⟩
  · -- Part 1: `Q_V ≥ 1 / (18 g)` by flipping a uniform `d`-subset of zeros of a fixed YES string.
    obtain ⟨x₀, hx₀⟩ := sliceFinset_nonempty hkY_le
    let Z : Finset (Fin n) := univ.filter fun i ↦ x₀ i = false
    have hz_eq : #Z = n - kY := by
      have hwx : #(univ.filter fun i : Fin n ↦ x₀ i = true) = kY := (mem_filter.mp hx₀).2
      have hpart : #Z + #(univ.filter fun i : Fin n ↦ x₀ i = true) = n := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 ↦ by
          have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; rw [a] at b; cases b)]
        have : Z ∪ univ.filter (fun i : Fin n ↦ x₀ i = true) = univ := by
          ext i; simp only [Z, mem_union, mem_filter, mem_univ, true_and]; cases x₀ i <;> simp
        rw [this, card_fin]
      omega
    have hz_lb : (n : ℝ) / 4 ≤ (#Z : ℝ) := by
      rw [hz_eq, Nat.cast_sub hkY_le]; linarith
    have hd_le_Z : d ≤ #Z := by rw [hz_eq]; omega
    let subs : Finset (Finset (Fin n)) := Z.powersetCard d
    have hsubs_ne : subs.Nonempty := by
      obtain ⟨I, hIZ, hId⟩ := exists_subset_card_eq hd_le_Z
      exact ⟨I, mem_powersetCard.mpr ⟨hIZ, hId⟩⟩
    let flip : Finset (Fin n) → Fin n → Bool := fun I i ↦ if i ∈ I then true else x₀ i
    have hflip_NO : ∀ I ∈ subs, flip I ∈ sliceFinset n kN := by
      intro I hI
      obtain ⟨hIZ, hId⟩ := mem_powersetCard.mp hI
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have heq : (univ.filter fun i : Fin n ↦ flip I i = true) =
          (univ.filter fun i : Fin n ↦ x₀ i = true) ∪ I := by
        ext i; by_cases hi : i ∈ I <;> simp [flip, hi]
      have hdisj : Disjoint (univ.filter fun i : Fin n ↦ x₀ i = true) I :=
        disjoint_left.mpr fun i h1 h2 ↦ by
          have a := (mem_filter.mp h1).2
          have b := (mem_filter.mp (hIZ h2)).2
          rw [a] at b; cases b
      rw [heq, card_union_of_disjoint hdisj, (mem_filter.mp hx₀).2, hId]
    -- Fix cheating prover `C = P.honestStrategy x₀ unitPMF` and extract verifier query tree `ν`.
    let C := P.honestStrategy x₀ unitPMF
    obtain ⟨ν, hdepth, hsim⟩ :=
      P.exists_verifier_queryTree (fun _ ↦ true) x₀ unitPMF C qV (fun orc _ ↦ hV orc)
    have hacc_eq : ∀ orc : Fin n → Bool,
        P.acceptProbAgainst orc unitPMF C =
          ((ν.toOuterMeasure {T | T.eval orc = true}).toReal) := by
      intro orc
      rw [P.acceptProbAgainst_eq_outerMeasure, hsim orc (fun _ h ↦ by cases h),
        PMF.toOuterMeasure_map_apply]
      rfl
    have hyes_p : 2 / 3 ≤ ((ν.toOuterMeasure {T | T.eval x₀ = true}).toReal) := by
      rw [← hacc_eq x₀]
      have hc : 1 - 1 / 3 ≤ P.acceptProbAgainst x₀ unitPMF C := hipp.2.2.2.1 x₀ (by
        change stringPropDist x₀ (hammingWeightSet n σ) ≤ ε_c
        rw [stringPropDist_hammingWeightSet (by omega) hσ_le x₀]; exact hYES x₀ hx₀)
      linarith
    have hno_p : ∀ I ∈ subs, ((ν.toOuterMeasure {T | T.eval (flip I) = true}).toReal) ≤ 1 / 3 := by
      intro I hI; rw [← hacc_eq (flip I)]; refine hipp.2.2.2.2 (flip I) ?_ C
      change ε_f < stringPropDist (flip I) (hammingWeightSet n σ)
      rw [stringPropDist_hammingWeightSet (by omega) hσ_le (flip I)]
      exact hNO (flip I) (hflip_NO I hI)
    -- Uniform hypergeometric hit probability: for each `i : Fin n`, `#{I ∈ subs | i ∈ I} * #Z ≤ d *
    -- #subs`.
    have hhit_coord : ∀ i : Fin n, (#(subs.filter fun I ↦ i ∈ I) : ℝ) ≤
        (d : ℝ) / (#Z : ℝ) * (#subs : ℝ) := by
      intro i
      have hz_pos : (0 : ℝ) < (#Z : ℝ) := by linarith
      by_cases hiZ : i ∈ Z
      · have hcount : #(subs.filter fun I ↦ i ∈ I) * #Z = d * #subs := by
          have hd_pos : 1 ≤ d := by dsimp [d]; omega
          have h1 : #(subs.filter fun I ↦ i ∈ I) = (Nat.choose (#Z - 1) (d - 1)) := by
            rw [← card_erase_of_mem hiZ, ← card_powersetCard (d - 1) (Z.erase i)]
            exact card_bij (fun I _ ↦ I.erase i)
              (fun I hI ↦ by
                obtain ⟨hIs, hiI⟩ := mem_filter.mp hI
                obtain ⟨hIZ, hId⟩ := mem_powersetCard.mp hIs
                exact mem_powersetCard.mpr ⟨erase_subset_erase i hIZ,
                  by rw [card_erase_of_mem hiI, hId]⟩)
              (fun I₁ h₁ I₂ h₂ heq ↦ by
                have := congrArg (insert i) heq
                simpa [insert_erase (mem_filter.mp h₁).2, insert_erase (mem_filter.mp h₂).2]
                  using this)
              (fun J hJ ↦ by
                obtain ⟨hJZ, hJd⟩ := mem_powersetCard.mp hJ
                have hiJ : i ∉ J := fun hm ↦ notMem_erase i Z (hJZ hm)
                refine ⟨insert i J, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr
                  ⟨hiZ, hJZ.trans (erase_subset i Z)⟩,
                  by rw [card_insert_of_notMem hiJ, hJd]; omega⟩, mem_insert_self i J⟩,
                  erase_insert hiJ⟩)
          have h2 : #subs = Nat.choose #Z d := card_powersetCard d Z
          rw [h1, h2]
          have hz1 : 1 ≤ #Z := le_trans hd_pos hd_le_Z
          have hid := Nat.add_one_mul_choose_eq (#Z - 1) (d - 1)
          rw [show #Z - 1 + 1 = #Z by omega, show d - 1 + 1 = d by omega] at hid
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hz_pos]
        exact_mod_cast hcount.le
      · have hemp : subs.filter (fun I ↦ i ∈ I) = ∅ := by
          ext I; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hIs hiI; exact hiZ ((mem_powersetCard.mp hIs).1 hiI)
        rw [hemp, card_empty, Nat.cast_zero]; positivity
    -- For every fixed tree `T ∈ ν.support`, `#(subs.filter (hit)) ≤ qV * (d / #Z) * #subs`.
    have htree_diff : ∀ T ∈ ν.support, T.eval x₀ = true →
        (1 - 6 * g * (qV : ℝ)) ≤
          ((#(subs.filter fun I ↦ T.eval (flip I) = true) : ℝ) / (#subs : ℝ)) := by
      intro T hT hev
      have hcard_Q : #(T.queriedSet x₀) ≤ qV := T.card_queriedSet_le (hdepth T hT) x₀
      have hsubs_pos : (0 : ℝ) < (#subs : ℝ) := Nat.cast_pos.mpr hsubs_ne.card_pos
      have hbad_sub : subs.filter (fun I ↦ T.eval (flip I) ≠ true) ⊆
          (T.queriedSet x₀).biUnion fun i ↦ subs.filter fun I ↦ i ∈ I := by
        intro I hI
        obtain ⟨hIs, hne⟩ := mem_filter.mp hI
        rw [mem_biUnion]
        by_contra hdisj
        push Not at hdisj
        have heq := T.eval_congr (x := x₀) (y := flip I) fun i hi ↦ by
          have hni : i ∉ I := fun hm ↦ hdisj i hi (mem_filter.mpr ⟨hIs, hm⟩)
          simp [flip, hni]
        exact hne (heq.symm.trans hev)
      have hbad_card : (#(subs.filter fun I ↦ T.eval (flip I) ≠ true) : ℝ) ≤
          6 * g * (qV : ℝ) * (#subs : ℝ) := by
        have h1 : (#(subs.filter fun I ↦ T.eval (flip I) ≠ true) : ℝ) ≤
            ∑ i ∈ T.queriedSet x₀, (#(subs.filter fun I ↦ i ∈ I) : ℝ) := by
          exact_mod_cast (card_le_card hbad_sub).trans card_biUnion_le
        have hdz : (d : ℝ) / (#Z : ℝ) ≤ 6 * g := by
          rw [div_le_iff₀ (by linarith)]
          calc (d : ℝ) ≤ (3 / 2) * (g * (n : ℝ)) := hd_le
            _ = 6 * g * ((n : ℝ) / 4) := by ring
            _ ≤ 6 * g * (#Z : ℝ) := mul_le_mul_of_nonneg_left hz_lb (by positivity)
        calc (#(subs.filter fun I ↦ T.eval (flip I) ≠ true) : ℝ)
            ≤ ∑ _i ∈ T.queriedSet x₀, (d : ℝ) / (#Z : ℝ) * (#subs : ℝ) :=
              h1.trans (sum_le_sum fun i _ ↦ hhit_coord i)
          _ = (#(T.queriedSet x₀) : ℝ) * ((d : ℝ) / (#Z : ℝ)) * (#subs : ℝ) := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ (qV : ℝ) * (6 * g) * (#subs : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (Nat.cast_le.mpr hcard_Q) hdz (by positivity) (by positivity))
                (by positivity)
          _ = 6 * g * (qV : ℝ) * (#subs : ℝ) := by ring
      have hsplit : #(subs.filter fun I ↦ T.eval (flip I) = true) +
          #(subs.filter fun I ↦ T.eval (flip I) ≠ true) = #subs :=
        card_filter_add_card_filter_not _
      have hsplit_r : (#(subs.filter fun I ↦ T.eval (flip I) = true) : ℝ) =
          (#subs : ℝ) - (#(subs.filter fun I ↦ T.eval (flip I) ≠ true) : ℝ) := by
        have : (#(subs.filter fun I ↦ T.eval (flip I) = true) : ℝ) +
            (#(subs.filter fun I ↦ T.eval (flip I) ≠ true) : ℝ) = (#subs : ℝ) := by
          exact_mod_cast hsplit
        linarith
      rw [le_div_iff₀ hsubs_pos, hsplit_r]; linarith
    -- Conclude `1 / (18 g) ≤ qV` by averaging over `I ∈ subs` and `T ~ ν`.
    by_cases hbig : 1 ≤ 6 * g * (qV : ℝ)
    · rw [div_le_iff₀ (by positivity)]; linarith
    · push Not at hbig
      have hc0 : 0 ≤ 1 - 6 * g * (qV : ℝ) := by linarith
      let μI := Cslib.Probability.PMF.uniformOfFinset subs hsubs_ne
      have havg_ub : ((μI.bind fun I ↦ ν.map (fun T ↦ T.eval (flip I))).toOuterMeasure
          {true}).toReal ≤ 1 / 3 :=
        pmf_bind_prob_le μI _ {true} (by norm_num) fun I hI ↦ by
          rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hI
          rw [PMF.toOuterMeasure_map_apply]; exact hno_p I hI
      have hcomm : (μI.bind fun I ↦ ν.map (fun T ↦ T.eval (flip I))) =
          ν.bind fun T ↦ μI.map (fun I ↦ T.eval (flip I)) := PMF.bind_comm _ _ _
      rw [hcomm] at havg_ub
      classical
      have hpt_lb : ∀ T,
          ENNReal.ofReal (1 - 6 * g * (qV : ℝ)) *
              (if T.eval x₀ = true then (1 : ℝ≥0∞) else 0) ≤
            (if T ∈ ν.support then
              (μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure {true} else 1) := by
        intro T
        by_cases hT : T ∈ ν.support
        · simp only [hT, ↓reduceIte]
          by_cases hev : T.eval x₀ = true
          · simp only [hev, ↓reduceIte, mul_one]
            have hprob : ((μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure {true}).toReal =
                (#(subs.filter fun I ↦ T.eval (flip I) = true) : ℝ) / (#subs : ℝ) := by
              rw [PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
              simp only [μI, Cslib.Probability.PMF.uniformOfFinset_apply, Set.mem_preimage,
                Set.mem_singleton_iff]
              have hfilt : (univ.filter fun I ↦ I ∈ subs ∧ T.eval (flip I) = true) =
                  subs.filter fun I ↦ T.eval (flip I) = true := by
                ext I; simp only [mem_filter, mem_univ, true_and]
              refine Eq.trans (sum_congr rfl fun I _ ↦ ?_)
                (b := ∑ I : Finset (Fin n),
                  (if I ∈ subs ∧ T.eval (flip I) = true then (1 : ℝ) else 0) * (#subs : ℝ)⁻¹) ?_
              · by_cases h1' : I ∈ subs <;> by_cases h2' : T.eval (flip I) = true <;>
                  simp [h1', h2']
              · rw [← sum_mul, ← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_one,
                  ← div_eq_mul_inv]
            have hnt := ne_top_of_le_ne_top ENNReal.one_ne_top
              (pmf_outerMeasure_le_one (μI.map fun I ↦ T.eval (flip I)) {true})
            rw [← ENNReal.ofReal_toReal hnt]
            exact ENNReal.ofReal_le_ofReal ((htree_diff T hT hev).trans_eq hprob.symm)
          · simp [hev]
        · simp only [hT, ↓reduceIte]
          by_cases hev : T.eval x₀ = true
          · simp only [hev, ↓reduceIte, mul_one]
            exact ENNReal.ofReal_le_one.mpr (by linarith [show 0 ≤ 6 * g * (qV : ℝ) by positivity])
          · simp [hev]
      have htsum : ENNReal.ofReal (1 - 6 * g * (qV : ℝ)) *
          ν.toOuterMeasure {T | T.eval x₀ = true} ≤
          (ν.bind fun T ↦ μI.map (fun I ↦ T.eval (flip I))).toOuterMeasure {true} := by
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine CompleteLattice.summable.tsum_le_tsum (fun T ↦ ?_) CompleteLattice.summable
        by_cases hT : T ∈ ν.support
        · have h := mul_le_mul_of_nonneg_right (hpt_lb T) (zero_le : 0 ≤ ν T)
          simp only [hT, ↓reduceIte] at h
          calc ENNReal.ofReal (1 - 6 * g * (qV : ℝ)) *
                Set.indicator {T | T.eval x₀ = true} ν T
              = (ENNReal.ofReal (1 - 6 * g * (qV : ℝ)) *
                  if T.eval x₀ = true then 1 else 0) * ν T := by
                by_cases hev : T.eval x₀ = true <;> simp [hev, mul_assoc]
            _ ≤ _ * ν T := h
            _ = ν T * _ := mul_comm _ _
        · rw [PMF.mem_support_iff, not_not] at hT
          simp [Set.indicator_apply, hT]
      have hreal : (1 - 6 * g * (qV : ℝ)) * (2 / 3) ≤ 1 / 3 := by
        have h1 := (ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _)))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))).mpr htsum
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h1
        have h2 := mul_le_mul_of_nonneg_left hyes_p hc0
        linarith
      have h18 : 1 ≤ 18 * g * (qV : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]; linarith
  · -- Part 2: `Q_V + Q_P ≥ 1 / (567 g²)` via `exists_combined_queryTree` + slice KL/Pinsker.
    set q := qV + qP
    by_cases hbig : (n : ℝ) / 8 ≤ (q : ℝ)
    · calc 1 / (567 * g ^ 2) ≤ (1 / g ^ 2) / 8 := by
            have : 0 ≤ 1 / g ^ 2 := by positivity
            linarith [show 1 / (567 * g ^ 2) = (1 / 567) * (1 / g ^ 2) by ring,
              show (1 / g ^ 2) / 8 = (1 / 8) * (1 / g ^ 2) by ring]
        _ ≤ (n : ℝ) / 8 := div_le_div_of_nonneg_right hn_ge (by norm_num)
        _ ≤ (q : ℝ) := hbig
    · push Not at hbig
      obtain ⟨ν, hdepth, hsim⟩ := P.exists_combined_queryTree unitPMF qV qP hV hP
      let μY := uniformSlicePMF n kY hkY_le
      let μN := uniformSlicePMF n kN hkN_le
      have haccY : 2 / 3 ≤ ((ν.bind fun T ↦ μY.map T.eval).toOuterMeasure {true}).toReal := by
        rw [← mix_acceptProb_eq_queryTree μY ν _ hsim]
        have hpt : ∀ x : Fin n → Bool, (μY x).toReal * (2 / 3) ≤
            (μY x).toReal *
              ((P.runAgainst x unitPMF (P.honestStrategy x unitPMF)) true).toReal := by
          intro x
          by_cases hx : x ∈ μY.support
          · have hxs : x ∈ sliceFinset n kY :=
              (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ x).mp hx
            have hc : 1 - 1 / 3 ≤
              ((P.runAgainst x unitPMF (P.honestStrategy x unitPMF)) true).toReal :=
              hipp.2.2.2.1 x (by
                change stringPropDist x (hammingWeightSet n σ) ≤ ε_c
                rw [stringPropDist_hammingWeightSet (by omega) hσ_le x]; exact hYES x hxs)
            exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
          · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
        calc (2 / 3 : ℝ) = (∑ x, (μY x).toReal) * (2 / 3) := by rw [pmf_sum_toReal, one_mul]
          _ = ∑ x, (μY x).toReal * (2 / 3) := sum_mul _ _ _
          _ ≤ _ := sum_le_sum fun x _ ↦ hpt x
      have haccN : ((ν.bind fun T ↦ μN.map T.eval).toOuterMeasure {true}).toReal ≤ 1 / 3 := by
        rw [← mix_acceptProb_eq_queryTree μN ν _ hsim]
        have hpt : ∀ x : Fin n → Bool,
            (μN x).toReal * ((P.runAgainst x unitPMF (P.honestStrategy x unitPMF)) true).toReal ≤
              (μN x).toReal * (1 / 3) := by
          intro x
          by_cases hx : x ∈ μN.support
          · have hxs : x ∈ sliceFinset n kN :=
              (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ x).mp hx
            refine mul_le_mul_of_nonneg_left (hipp.2.2.2.2 x ?_ _) ENNReal.toReal_nonneg
            change ε_f < stringPropDist x (hammingWeightSet n σ)
            rw [stringPropDist_hammingWeightSet (by omega) hσ_le x]; exact hNO x hxs
          · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
        calc _ ≤ ∑ x, (μN x).toReal * (1 / 3) := sum_le_sum fun x _ ↦ hpt x
          _ = (∑ x, (μN x).toReal) * (1 / 3) := (sum_mul _ _ _).symm
          _ = 1 / 3 := by rw [pmf_sum_toReal, one_mul]
      have hkl_step : ∀ t s : ℕ, t < q → s ≤ t →
          0 < kY - s ∧ kY - s < n - t ∧ 0 < kN - s ∧ kN - s < n - t ∧
          binaryKL (((kY - s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ))
            (((kN - s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ≤ 126 * g ^ 2 := by
        intro t s htq hst
        have ht_lt : (t : ℝ) < (n : ℝ) / 8 := lt_of_lt_of_le (Nat.cast_lt.mpr htq) hbig.le
        have hs_le : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst
        have ht_le_n : t ≤ n := Nat.cast_le.mp (show (t : ℝ) ≤ (n : ℝ) by linarith)
        have hs_lt_kY : s < kY := Nat.cast_lt.mp (show (s : ℝ) < (kY : ℝ) by linarith)
        have hs_le_kN : s ≤ kN := (lt_of_lt_of_le hs_lt_kY (Nat.le_add_right kY d)).le
        have hkN_sub_lt : kN - s < n - t := (Nat.cast_lt (α := ℝ)).mp (by
          rw [Nat.cast_sub hs_le_kN, Nat.cast_sub ht_le_n]
          linarith [Nat.cast_nonneg (α := ℝ) s])
        have hkY_sub_lt : kY - s < n - t :=
          lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_add_right _ _) s) hkN_sub_lt
        have hkY_sub_pos : 0 < kY - s := Nat.sub_pos_of_lt hs_lt_kY
        have hkN_sub_pos : 0 < kN - s :=
          Nat.sub_pos_of_lt (lt_of_lt_of_le hs_lt_kY (Nat.le_add_right kY d))
        refine ⟨hkY_sub_pos, hkY_sub_lt, hkN_sub_pos, hkN_sub_lt, ?_⟩
        set m' : ℝ := ((n - t : ℕ) : ℝ)
        have hm'_eq : m' = (n : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_n
        have hm'_lb : (7 / 8 : ℝ) * (n : ℝ) ≤ m' := by linarith
        have hm'_pos : 0 < m' := by linarith
        set u : ℝ := ((kY - s : ℕ) : ℝ) / m'
        set v : ℝ := ((kN - s : ℕ) : ℝ) / m'
        have hu_eq : u = ((kY : ℝ) - (s : ℝ)) / m' := by
          dsimp only [u]; rw [Nat.cast_sub hs_lt_kY.le]
        have hv_eq : v = ((kN : ℝ) - (s : ℝ)) / m' := by dsimp only [v]; rw [Nat.cast_sub hs_le_kN]
        have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hm'_pos.le
        have hu1 : u ≤ 1 := (div_le_one hm'_pos).mpr (Nat.cast_le.mpr hkY_sub_lt.le)
        have hv_lb : 1 / 8 ≤ v := by
          rw [hv_eq, le_div_iff₀ hm'_pos]
          linarith [show (kY : ℝ) ≤ (kN : ℝ) from Nat.cast_le.mpr (Nat.le_add_right kY d)]
        have h1v_lb : 3 / 16 ≤ 1 - v := by
          rw [show 1 - v = (m' - ((kN : ℝ) - (s : ℝ))) / m' by rw [hv_eq]; field_simp,
            le_div_iff₀ hm'_pos]
          linarith
        have hdiff : |u - v| ≤ (12 / 7 : ℝ) * g := by
          have hvu : u - v = -(d : ℝ) / m' := by
            rw [hu_eq, hv_eq, ← sub_div]; congr 1; dsimp [kN]; push_cast; ring
          rw [hvu, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hm'_pos,
            div_le_iff₀ hm'_pos]
          calc (d : ℝ) ≤ (3 / 2) * (g * (n : ℝ)) := hd_le
            _ = (12 / 7) * g * ((7 / 8) * (n : ℝ)) := by ring
            _ ≤ (12 / 7) * g * m' := mul_le_mul_of_nonneg_left hm'_lb (by positivity)
        refine (binaryKL_le_sq_div hu0 hu1 (by linarith) (by linarith)).trans ?_
        have hsq : (u - v) ^ 2 ≤ (144 / 49 : ℝ) * g ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          rw [sq_abs] at this; linarith [show ((12 / 7 : ℝ) * g) ^ 2 = (144 / 49) * g ^ 2 by ring]
        have hden : (3 / 128 : ℝ) ≤ v * (1 - v) :=
          (show (3 / 128 : ℝ) = (1 / 8) * (3 / 16) by norm_num).trans_le
            (mul_le_mul hv_lb h1v_lb (by norm_num) (by linarith))
        have hg20 : 0 ≤ g ^ 2 := sq_nonneg g
        have hstep1 := div_le_div_of_nonneg_right hsq (show 0 ≤ v * (1 - v) by linarith)
        have hstep2 := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤
          144 / 49) hg20)
          (by norm_num : (0 : ℝ) < 3 / 128) hden
        have hstep3 : ((144 / 49 : ℝ) * g ^ 2) / (3 / 128 : ℝ) ≤ 126 * g ^ 2 := by
          rw [show ((144 / 49 : ℝ) * g ^ 2) / (3 / 128 : ℝ) = (6144 / 49 : ℝ) * g ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hg20
        exact hstep1.trans (hstep2.trans hstep3)
      have hpinsker := queryTree_uniformSlice_pinsker (τ := QueryTree (Fin n) Bool Bool)
        (γ := Bool) hkY_le hkN_le (B := 126 * g ^ 2) (by positivity) ν (fun T ↦ T) hdepth
        ({true} : Set Bool) hkl_step
      set pY : ℝ := ((ν.bind fun T ↦ μY.map T.eval).toOuterMeasure {true}).toReal
      set pN : ℝ := ((ν.bind fun T ↦ μN.map T.eval).toOuterMeasure {true}).toReal
      have hsq : (1 / 3 : ℝ) ^ 2 ≤ (pY - pN) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (show (1 / 3 : ℝ) ≤ pY - pN by linarith) 2
      have hp2 : 2 * (pY - pN) ^ 2 ≤ (q : ℝ) * (126 * g ^ 2) := hpinsker
      have hgap_sq : (2 / 9 : ℝ) ≤ (q : ℝ) * (126 * g ^ 2) := by linarith
      rw [div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hg0))]; linarith

/-- **Proposition 3.5 (Prover Lower Bound Corollary)**: whenever `Q_V + Q_P ≥ c / g²` and
`Q_V = o(1 / g²)`, eventually `Q_P ≥ (c / 2) / g²` (`Q_P = Ω(1 / g²)`). -/
theorem hw_prover_query_lb_of_subquadratic_verifier {g : ℕ → ℝ} {qV qP : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ i, 0 < g i)
    (hsum : ∀ i, c / (g i) ^ 2 ≤ ((qV i + qP i : ℕ) : ℝ))
    (ho : Tendsto (fun i ↦ (qV i : ℝ) / (1 / (g i) ^ 2)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, (c / 2) / (g i) ^ 2 ≤ (qP i : ℝ) := by
  filter_upwards [ho.eventually (gt_mem_nhds (half_pos hc))] with i hi
  have h1 : (qV i : ℝ) < (c / 2) / (g i) ^ 2 := by
    have hgi : 0 < g i := hg i
    have hpos : 0 < 1 / (g i) ^ 2 := by positivity
    rw [div_lt_iff₀ hpos] at hi
    rwa [div_eq_mul_one_div]
  have h2 := hsum i
  rw [Nat.cast_add, show c / (g i) ^ 2 = (c / 2) / (g i) ^ 2 + (c / 2) / (g i) ^ 2 by ring] at h2
  linarith

/-- **Proposition 3.6 (No Perfect Completeness for Sublinear Hamming-Weight IPPs)**
(`\label{prop:no-perfect}`, `hamming_weight.tex:386-440`; **Remark 3.7**,
`hamming_weight.tex:441-450`): for every `n σ : ℕ` with
`1 ≤ σ < n`, `0 ≤ ε_c < ε_f ≤ 1` with `ε_f < max (σ / n) (1 - σ / n)`, and any constant soundness
error `δ_s < 1`, *every* `(ε_c, ε_f)`-IPP `P` for `HW_n(σ)` with perfect completeness (`δ_c = 0`),
soundness error `δ_s`, worst-case verifier queries `qV`, and honest-prover distinct queries `qP`
satisfies `min σ (n - σ) < qV + qP` (in fact `n - σ < qV + qP` when `ε_f < σ / n`, and
`σ < qV + qP` when `ε_f < 1 - σ / n`). -/
theorem hw_no_perfect_completeness {n σ : ℕ} (hσ1 : 1 ≤ σ) (hσn : σ < n)
    {ε_c ε_f δ_s : ℝ} (hδs : δ_s < 1)
    (hεf_lt : ε_f < max ((σ : ℝ) / (n : ℝ)) (1 - (σ : ℝ) / (n : ℝ)))
    (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit) (qV qP : ℕ)
    (hipp : IsHWIPPWithErrors n σ ε_c ε_f 0 δ_s P)
    (hV : ∀ x, P.VerifierQueriesAtMost x qV)
    (hP : ∀ x, P.ProverDistinctQueriesAtMost x x qP) :
    min σ (n - σ) < qV + qP := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ν, hdepth, hsim⟩ := P.exists_combined_queryTree unitPMF qV qP hV hP
  -- Every tree `T ∈ ν.support` must accept EVERY exact-weight string `x ∈ hammingWeightSet n σ`.
  have hall_yes : ∀ x : Fin n → Bool, absHammingWeight x = σ →
      ∀ T ∈ ν.support, T.eval x = true := by
    intro x hwx T hT
    by_contra hne
    have hfalse : T.eval x = false := Bool.eq_false_iff.mpr hne
    have hdist0 : hwDist x ((σ : ℝ) / (n : ℝ)) ≤ ε_c := by
      have : hwDist x ((σ : ℝ) / (n : ℝ)) = 0 := by
        rw [hwDist_div_natCast (by omega), hwx, sub_self, abs_zero, zero_div]
      rw [this]; exact hipp.1
    have hcomp : 1 - 0 ≤ ((P.runAgainst x unitPMF (P.honestStrategy x unitPMF)) true).toReal :=
      hipp.2.2.2.1 x (by
        change stringPropDist x (hammingWeightSet n σ) ≤ ε_c
        rwa [stringPropDist_hammingWeightSet (by omega) hσn.le x])
    rw [sub_zero, hsim x] at hcomp
    have hfalse_pos : 0 < ((ν.map (fun T' ↦ T'.eval x)) false).toReal := by
      have hle : ν T ≤ (ν.map (fun T' ↦ T'.eval x)) false := by
        rw [PMF.map_apply]
        refine le_trans (by simp [hfalse])
          (CompleteLattice.summable.le_tsum T fun _ _ ↦ zero_le)
      exact ENNReal.toReal_pos (ne_bot_of_gt (lt_of_lt_of_le
        (pos_iff_ne_zero.mpr ((PMF.mem_support_iff ν T).mp hT)) hle)) (PMF.apply_ne_top _ _)
    have hsum1 := (Fintype.sum_bool _).symm.trans (pmf_sum_toReal (ν.map (fun T' ↦ T'.eval x)))
    linarith
  have hex_rej : ∀ z : Fin n → Bool, ε_f < hwDist z ((σ : ℝ) / (n : ℝ)) →
      ∃ T ∈ ν.support, T.eval z = false := by
    intro z hfar
    have hsound : ((P.runAgainst z unitPMF (P.honestStrategy z unitPMF)) true).toReal ≤ δ_s :=
      hipp.2.2.2.2 z (by
        change ε_f < stringPropDist z (hammingWeightSet n σ)
        rwa [stringPropDist_hammingWeightSet (by omega) hσn.le z]) (P.honestStrategy z unitPMF)
    rw [hsim z] at hsound
    by_contra hall; push Not at hall
    have hpt : ∀ T, ν T ≠ 0 → T.eval z = true := fun T hT ↦
      Bool.eq_true_of_not_eq_false (hall T ((PMF.mem_support_iff ν T).mpr hT))
    have hmap1 : (ν.map (fun T ↦ T.eval z)) true = 1 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun T ↦ ?_).trans ν.tsum_coe
      by_cases h0 : ν T = 0 <;> simp [h0, hpt T]
    rw [hmap1, ENNReal.toReal_one] at hsound; linarith
  rcases lt_max_iff.mp hεf_lt with hcase1 | hcase2
  · -- Case 1: `ε_f < σ / n` — run on `0^n` and plant `σ` ones outside `T.queriedSet 0^n`.
    let z₀ : Fin n → Bool := fun _ ↦ false
    have hfar₀ : ε_f < hwDist z₀ ((σ : ℝ) / (n : ℝ)) := by
      have : hwDist z₀ ((σ : ℝ) / (n : ℝ)) = (σ : ℝ) / (n : ℝ) := by
        rw [hwDist_div_natCast (by omega)]
        simp [z₀, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) σ)]
      rwa [this]
    obtain ⟨T, hT, hrej⟩ := hex_rej z₀ hfar₀
    let Q := T.queriedSet z₀
    have hQ : #Q ≤ qV + qP := T.card_queriedSet_le (hdepth T hT) z₀
    suffices hlt : n - σ < qV + qP from lt_of_le_of_lt (min_le_right _ _) hlt
    by_contra hle
    have hσ_compl : σ ≤ #(univ \ Q) := by
      rw [card_sdiff_of_subset (subset_univ Q), card_fin]; omega
    obtain ⟨R, hRQ, hRcard⟩ := exists_subset_card_eq hσ_compl
    let x' : Fin n → Bool := fun i ↦ decide (i ∈ R)
    have hwx' : absHammingWeight x' = σ := absHammingWeight_eq_of_filter_card <| by
      rw [show (univ.filter fun i : Fin n ↦ x' i = true) = R by ext i; simp [x'], hRcard]
    have hcongr : T.eval z₀ = T.eval x' := T.eval_congr fun i hiQ ↦ by
      have hiR : i ∉ R := fun hm ↦ (mem_sdiff.mp (hRQ hm)).2 hiQ
      simp [z₀, x', hiR]
    have hyes := hall_yes x' hwx' T hT
    rw [hcongr, hyes] at hrej; cases hrej
  · -- Case 2: `ε_f < 1 - σ / n` — run on `1^n` and keep `Q` plus `σ - #Q` ones outside `Q`.
    let z₁ : Fin n → Bool := fun _ ↦ true
    have hfar₁ : ε_f < hwDist z₁ ((σ : ℝ) / (n : ℝ)) := by
      have : hwDist z₁ ((σ : ℝ) / (n : ℝ)) = 1 - (σ : ℝ) / (n : ℝ) := by
        rw [hwDist_div_natCast (by omega)]; simp only [z₁, absHammingWeight_const_true]
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hσn.le)), sub_div, div_self hn_pos.ne']
      rwa [this]
    obtain ⟨T, hT, hrej⟩ := hex_rej z₁ hfar₁
    let Q := T.queriedSet z₁
    have hQ : #Q ≤ qV + qP := T.card_queriedSet_le (hdepth T hT) z₁
    suffices hlt : σ < qV + qP from lt_of_le_of_lt (min_le_left _ _) hlt
    by_contra hle
    have hrem_compl : σ - #Q ≤ #(univ \ Q) := by
      rw [card_sdiff_of_subset (subset_univ Q), card_fin]; omega
    obtain ⟨R, hRQ, hRcard⟩ := exists_subset_card_eq hrem_compl
    have hdisj : Disjoint Q R :=
      disjoint_left.mpr fun i hiQ hiR ↦ (mem_sdiff.mp (hRQ hiR)).2 hiQ
    let x' : Fin n → Bool := fun i ↦ decide (i ∈ Q ∪ R)
    have hwx' : absHammingWeight x' = σ := absHammingWeight_eq_of_filter_card <| by
      rw [show (univ.filter fun i : Fin n ↦ x' i = true) = Q ∪ R by ext i; simp [x'],
        card_union_of_disjoint hdisj, hRcard]; omega
    have hcongr : T.eval z₁ = T.eval x' := T.eval_congr fun i hiQ ↦ by
      have hiQ' : i ∈ Q := hiQ; simp [z₁, x', hiQ']
    have hyes := hall_yes x' hwx' T hT
    rw [hcongr, hyes] at hrej; cases hrej

/-- **Proposition 3.6 (Asymptotic `Ω(n)` Lower Bound & No Perfectly Complete dsIPP)**
(`\label{prop:no-perfect}`, `hamming_weight.tex:386-398`): for any interior relative weight sequence
`σ (n + 1)` with `min(σ / (n + 1), 1 - σ / (n + 1)) ≥ c₀ > 0`, fixed `0 ≤ ε_c < ε_f ≤ 1` with
`ε_f < max(σ / (n + 1), 1 - σ / (n + 1))`, and constant soundness error `δ_s < 1`, every perfectly
complete `(ε_c, ε_f)`-IPP family satisfies `Q_V(n) + Q_P(n) > c₀ · (n + 1)` (hence is *not* doubly
sublinear). -/
theorem hw_no_perfect_completeness_dsIPP {σ qV qP sV sP comm : ℕ → ℕ}
    {c₀ ε_c ε_f δ_s : ℝ} (hc₀ : 0 < c₀) (hδs : δ_s < 1)
    (hint : ∀ n, c₀ ≤ min ((σ n : ℝ) / ((n + 1 : ℕ) : ℝ))
      (1 - (σ n : ℝ) / ((n + 1 : ℕ) : ℝ)))
    (hεf : ∀ n, ε_f < max ((σ n : ℝ) / ((n + 1 : ℕ) : ℝ))
      (1 - (σ n : ℝ) / ((n + 1 : ℕ) : ℝ)))
    (P : ∀ n, OracleProtocol (Fin (n + 1)) Bool (Fin (n + 1)) Bool PUnit)
    (hipp : ∀ n, IsHWIPPWithErrors (n + 1) (σ n) ε_c ε_f 0 δ_s (P n))
    (hV : ∀ n x, (P n).VerifierQueriesAtMost x (qV n))
    (hP : ∀ n x, (P n).ProverDistinctQueriesAtMost x x (qP n)) :
    (∀ n, c₀ * ((n + 1 : ℕ) : ℝ) < ((qV n + qP n : ℕ) : ℝ)) ∧
      ¬ IsDoublySublinear qV qP sV sP comm := by
  have hlin : ∀ n, c₀ * ((n + 1 : ℕ) : ℝ) < ((qV n + qP n : ℕ) : ℝ) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : c₀ * ((n + 1 : ℕ) : ℝ) ≤ (σ n : ℝ) :=
      (le_div_iff₀ hn_pos).mp (le_trans (hint n) (min_le_left _ _))
    have h2 : c₀ * ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - (σ n : ℝ) := by
      have := le_trans (hint n) (min_le_right _ _)
      have heq : 1 - (σ n : ℝ) / ((n + 1 : ℕ) : ℝ) =
          (((n + 1 : ℕ) : ℝ) - (σ n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by field_simp
      rw [heq, le_div_iff₀ hn_pos] at this; exact this
    have hσ1 : 1 ≤ σ n := by
      have : (0 : ℝ) < (σ n : ℝ) := lt_of_lt_of_le (by positivity) h1
      exact Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp this).ne'
    have hσn : σ n < n + 1 := by
      have : (σ n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        linarith [show 0 < c₀ * ((n + 1 : ℕ) : ℝ) by positivity]
      exact_mod_cast this
    have hlt := hw_no_perfect_completeness hσ1 hσn hδs (hεf n) (P n) (qV n) (qP n)
      (hipp n) (hV n) (hP n)
    have hlt_r : ((min (σ n) (n + 1 - σ n) : ℕ) : ℝ) < ((qV n + qP n : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt
    rw [Nat.cast_min, Nat.cast_sub hσn.le] at hlt_r
    exact lt_of_le_of_lt (le_min h1 h2) hlt_r
  refine ⟨hlin, fun hds ↦ ?_⟩
  have hsum := hds.1.add hds.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hsum hc₀)
  let M := max N 1
  have hbad := hN M (le_max_left N 1)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbad
  have hlinM := hlin M
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hlinM
  linarith

end Papers.arxiv_2609_32007
