module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11070.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2609_11070.LogarithmicIdentity
import Papers.arxiv_2609_11070.MontgomeryVaughanDyadic

/-!
# Effective Montgomery–Vaughan Minor-Arc Input

Complete formalization under standard Lean axioms of the effective Montgomery–Vaughan exponential
sum estimate (`prop:MV`, `eq:MV-input`) for multiplicative functions in the class $\mathcal{F}_A$,
for Nicolas Robles, *Effective estimates for exponential sums with multiplicative coefficients*
(`arXiv:2609.11070`):

- Aggregation of the dyadic Whitney bilinear prime-block bounds (`exists_dyadic_prime_div_le`)
  across all dyadic blocks $2^k < p \le 2^{k+1}$ via the logarithmic identity
  (`exists_log_mul_multExpSum_sub_prime_sum_le`), yielding the effective rational-phase bound
  `exists_montgomery_vaughan_rational_bound`.
- Dirichlet rational approximation (`exists_rat_approx_le`) combined with discrete Abel partial
  summation to establish the effective minor-arc bound `exists_montgomery_vaughan_minor_arc_bound`.

## Main declarations

- `Papers.«arxiv-2609.11070».exists_montgomery_vaughan_rational_bound`
- `Papers.«arxiv-2609.11070».exists_montgomery_vaughan_minor_arc_bound`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{prop:MV}`, `\label{eq:MV-input}`:
  `exists_montgomery_vaughan_rational_bound`, `exists_montgomery_vaughan_minor_arc_bound`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Monotonicity and scaling of $(\log(2u))^{3/2} / \sqrt{u}$ -/

private noncomputable def mvScale (u : ℝ) : ℝ :=
  Real.log (2 * u) ^ ((3 : ℝ) / 2) / Real.sqrt u

private lemma mvScale_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ mvScale u :=
  div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.sqrt_nonneg _)

private lemma mvScale_eq_sqrt_cube {u : ℝ} (hu : 1 ≤ u) :
    mvScale u = Real.sqrt (Real.log (2 * u) ^ 3 / u) := by
  have hlu : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
  rw [mvScale, Real.sqrt_div (pow_nonneg hlu 3), Real.sqrt_eq_rpow (Real.log (2 * u) ^ 3),
    ← Real.rpow_natCast (Real.log (2 * u)) 3, ← Real.rpow_mul hlu]
  norm_num

private lemma mul_mvScale_div_eq {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    t * mvScale (t / q) =
      Real.sqrt (q * t) * Real.log (2 * t / q) ^ ((3 : ℝ) / 2) := by
  rw [mvScale, Real.sqrt_div ht, show 2 * (t / q) = 2 * t / q by ring]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hsq_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsq_q : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
    rw [Real.sqrt_mul hq.le]
    field_simp [hsq_t.ne', hsq_q.ne']
    rw [sq, Real.mul_self_sqrt ht_pos.le]
    ring

private lemma inv_sqrt_le_four_mul_mvScale {u : ℝ} (hu : 1 ≤ u) :
    1 / Real.sqrt u ≤ 4 * mvScale u := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * u) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos (by linarith))
  have hrpow : (1 / 4 : ℝ) ≤ Real.log (2 * u) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by positivity) hlog (by positivity))
  rw [mvScale, show 4 * (Real.log (2 * u) ^ ((3 : ℝ) / 2) / Real.sqrt u) =
    (4 * Real.log (2 * u) ^ ((3 : ℝ) / 2)) / Real.sqrt u by ring]
  exact div_le_div_of_nonneg_right (by linarith) hsq_pos.le

private lemma exp_three_lt_twenty_one : Real.exp 3 < 21 := by
  have he2 : Real.exp 2 < (37 / 5 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos 2]

private lemma mvScale_anti_of_eleven_le {s t : ℝ} (hs : 11 ≤ s) (hst : s ≤ t) :
    mvScale t ≤ mvScale s := by
  set a : ℝ := 2 * s
  set b : ℝ := 2 * t
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by linarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hlog_a3 : 3 < Real.log a :=
    (Real.log_exp 3).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 3) (exp_three_lt_twenty_one.trans_le (by dsimp [a]; linarith)))
  have hlog_a_pos : 0 < Real.log a := by linarith
  have hlog_b_pos : 0 < Real.log b := hlog_a_pos.trans_le (Real.log_le_log ha_pos hab)
  have hd_nn : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha_pos hab)
  have hquot : Real.log b / Real.log a ≤ Real.exp ((Real.log b - Real.log a) / 3) := by
    have h1 : Real.log b / Real.log a = 1 + (Real.log b - Real.log a) / Real.log a := by
      field_simp [hlog_a_pos.ne']; ring
    have h2 : (Real.log b - Real.log a) / Real.log a ≤ (Real.log b - Real.log a) / 3 :=
      div_le_div_of_nonneg_left hd_nn three_pos hlog_a3.le
    have h12 : Real.log b / Real.log a ≤ 1 + (Real.log b - Real.log a) / 3 := by linarith
    exact h12.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  have hcube : (Real.log b / Real.log a) ^ 3 ≤ t / s := by
    refine (pow_le_pow_left₀ (by positivity) hquot 3).trans_eq ?_
    rw [← Real.exp_nat_mul,
      show (3 : ℕ) * ((Real.log b - Real.log a) / 3) = Real.log b - Real.log a by push_cast; ring,
      Real.exp_sub, Real.exp_log hb_pos, Real.exp_log ha_pos]
    dsimp [a, b]; field_simp [hs_pos.ne']
  have hdiv : Real.log b ^ 3 / t ≤ Real.log a ^ 3 / s := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hs_pos] at hcube
    rw [div_le_div_iff₀ ht_pos hs_pos]; nlinarith
  rw [mvScale_eq_sqrt_cube (by linarith), mvScale_eq_sqrt_cube (by linarith)]
  exact Real.sqrt_le_sqrt hdiv

private lemma mvScale_le_eight_of_two_le_eleven {u : ℝ} (hu2 : 2 ≤ u) (hu11 : u ≤ 11) :
    mvScale u ≤ 8 := by
  have hlog_le : Real.log (2 * u) ≤ 4 := by
    have h2u : 2 * u ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num; linarith
    have h1 := (Real.log_le_log (by positivity) h2u).trans_eq (Real.log_pow 2 5)
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  have hcube : Real.log (2 * u) ^ 3 / u ≤ 64 := by
    have hlu : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
    have hpow : Real.log (2 * u) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ hlu hlog_le 3
    have hdiv : Real.log (2 * u) ^ 3 / u ≤ Real.log (2 * u) ^ 3 :=
      div_le_self (pow_nonneg hlu 3) (by linarith)
    norm_num at hpow; linarith
  have h8 : (8 : ℝ) = Real.sqrt 64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [mvScale_eq_sqrt_cube (by linarith), h8]
  exact Real.sqrt_le_sqrt hcube

private lemma mvScale_le_thirty_two_mul {R u : ℝ} (hR : 2 ≤ R) (hRu : R ≤ u) :
    mvScale u ≤ 32 * mvScale R := by
  rcases le_or_gt 11 R with hR11 | hR11
  · have h1 := mvScale_anti_of_eleven_le hR11 hRu
    have hnn := mvScale_nonneg (by linarith : 1 ≤ R)
    linarith
  · have hlb : (1 / 4 : ℝ) ≤ mvScale R := by
      have hlog4 : 1 ≤ Real.log (2 * R) := by
        have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 * R) :=
          Real.log_le_log (by positivity) (by norm_num; linarith)
        rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
      have hrpow1 : 1 ≤ Real.log (2 * R) ^ ((3 : ℝ) / 2) :=
        Real.one_le_rpow hlog4 (by positivity)
      have hsqR : Real.sqrt R ≤ 4 :=
        (Real.sqrt_le_left (by positivity)).mpr (by linarith)
      have hsqR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
      rw [mvScale]
      exact (div_le_div_of_nonneg_left zero_le_one hsqR_pos hsqR).trans
        (div_le_div_of_nonneg_right hrpow1 hsqR_pos.le)
    have hub : mvScale u ≤ 8 := by
      rcases le_or_gt u 11 with hu11 | hu11
      · exact mvScale_le_eight_of_two_le_eleven (hR.trans hRu) hu11
      · exact (mvScale_anti_of_eleven_le (by norm_num) hu11.le).trans
          (mvScale_le_eight_of_two_le_eleven (by norm_num) le_rfl)
    linarith

private lemma mvScale_ge_quarter_le {R₀ u : ℝ} (hR₀ : 8 ≤ R₀) (hu : R₀ / 4 ≤ u) :
    mvScale u ≤ 64 * mvScale R₀ := by
  have h1 : mvScale u ≤ 32 * mvScale (R₀ / 4) :=
    mvScale_le_thirty_two_mul (by linarith) hu
  have h2 : mvScale (R₀ / 4) ≤ 2 * mvScale R₀ := by
    have hlog : Real.log (2 * (R₀ / 4)) ≤ Real.log (2 * R₀) :=
      Real.log_le_log (by positivity) (by linarith)
    have hrpow : Real.log (2 * (R₀ / 4)) ^ ((3 : ℝ) / 2) ≤
        Real.log (2 * R₀) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog (by positivity)
    have hsq : Real.sqrt (R₀ / 4) = Real.sqrt R₀ / 2 := by
      rw [Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    have hsq_pos : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr (by linarith)
    rw [mvScale, mvScale, hsq,
      show Real.log (2 * (R₀ / 4)) ^ ((3 : ℝ) / 2) / (Real.sqrt R₀ / 2) =
        2 * (Real.log (2 * (R₀ / 4)) ^ ((3 : ℝ) / 2) / Real.sqrt R₀) by
        field_simp [hsq_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow hsq_pos.le) two_pos.le
  linarith

/-! ### Elementary dyadic series and floor helpers -/

private lemma floor_nat_div_eq (t p : ℕ) : ⌊(t : ℝ) / (p : ℝ)⌋₊ = t / p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ hpR]
      exact_mod_cast Nat.div_mul_le_self t p
    · rw [div_lt_iff₀ hpR]
      have hdiv := Nat.div_add_mod t p
      have hmod := Nat.mod_lt t hp_pos
      have hlt : t < (t / p + 1) * p := by nlinarith
      exact_mod_cast hlt

private lemma nat_succ_le_eight_mul_nine_eighths_pow (k : ℕ) :
    ((k : ℝ) + 1) ≤ 8 * (9 / 8 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 7 with hk7 | hk7
    · have h1 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ (k + 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9 / 8)
      have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
      push_cast; nlinarith
    · have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk7
      have hstep : ((k : ℝ) + 1 + 1) ≤ (9 / 8 : ℝ) * ((k : ℝ) + 1) := by linarith
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 9 / 8)]

private lemma real_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    Real.sqrt (a ^ m) = Real.sqrt a ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha _), ih, pow_succ]

private lemma sum_Icc_sqrt_succ_div_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 4 K, Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ)) ≤ 12 := by
  have hterm : ∀ k : ℕ, Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ)) ≤ 3 * (3 / 4 : ℝ) ^ k :=
    fun k ↦ by
      have h1 := nat_succ_le_eight_mul_nine_eighths_pow k
      have h916 : (9 / 8 : ℝ) ^ k / (2 : ℝ) ^ k = ((3 / 4 : ℝ) ^ k) ^ 2 := by
        rw [← div_pow, show (9 / 8 : ℝ) / 2 = (3 / 4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm,
          pow_mul]
      have hdiv : ((k : ℝ) + 1) / (2 ^ k : ℝ) ≤ (3 * (3 / 4 : ℝ) ^ k) ^ 2 := by
        calc ((k : ℝ) + 1) / (2 ^ k : ℝ)
            ≤ (8 * (9 / 8 : ℝ) ^ k) / (2 ^ k : ℝ) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ = 8 * ((3 / 4 : ℝ) ^ k) ^ 2 := by rw [mul_div_assoc, h916]
          _ ≤ (3 * (3 / 4 : ℝ) ^ k) ^ 2 := by nlinarith [sq_nonneg ((3 / 4 : ℝ) ^ k)]
      exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  have hsub : Finset.Icc 4 K ⊆ Finset.range (K + 1) := fun k hk ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hgeo := geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) (K + 1)
  have hsum_range : ∑ k ∈ Finset.range (K + 1), (3 / 4 : ℝ) ^ k ≤ 4 := by
    have : 0 ≤ (3 / 4 : ℝ) ^ (K + 1) := by positivity
    have hrhs : ((3 / 4 : ℝ) ^ (K + 1) - 1) / (3 / 4 - 1) =
        4 - 4 * (3 / 4 : ℝ) ^ (K + 1) := by ring
    rw [hrhs] at hgeo
    linarith
  calc ∑ k ∈ Finset.Icc 4 K, Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ))
      ≤ ∑ k ∈ Finset.range (K + 1), Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.sqrt_nonneg _
    _ ≤ ∑ k ∈ Finset.range (K + 1), 3 * (3 / 4 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 3 * ∑ k ∈ Finset.range (K + 1), (3 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 12 := by linarith

private lemma sum_Icc_sqrt_two_pow_le {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Icc 4 (Nat.log 2 (t - 1)),
      Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) ≤ 5 * (t : ℝ) := by
  set K : ℕ := Nat.log 2 (t - 1)
  have h75 : (7 / 5 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  have hsub : Finset.Icc 4 K ⊆ Finset.range (K + 1) := fun k hk ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hpow_le : (2 ^ K : ℝ) ≤ (t : ℝ) := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · simp [K]
    · have h1 : 2 ^ K ≤ t - 1 := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast h1.trans (Nat.sub_le t 1)
  have hgeo := geom_sum_eq (ne_of_gt ((by norm_num : (1 : ℝ) < 7 / 5).trans h75)) (K + 1)
  have hsum_sq2 : ∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k ≤ 5 * Real.sqrt (t : ℝ) := by
    have hd_pos : 0 < Real.sqrt 2 - 1 := by linarith
    have hnum_le : (Real.sqrt 2) ^ (K + 1) - 1 ≤ 2 * Real.sqrt (t : ℝ) := by
      have hsq2_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left two_pos.le).mpr (by norm_num)
      have hpow_eq : (Real.sqrt 2) ^ K = Real.sqrt (2 ^ K : ℝ) :=
        (real_sqrt_pow two_pos.le K).symm
      calc (Real.sqrt 2) ^ (K + 1) - 1
          ≤ (Real.sqrt 2) ^ (K + 1) := by linarith
        _ = Real.sqrt 2 * Real.sqrt (2 ^ K : ℝ) := by rw [pow_succ', hpow_eq]
        _ ≤ 2 * Real.sqrt (t : ℝ) :=
            mul_le_mul hsq2_le (Real.sqrt_le_sqrt hpow_le) (Real.sqrt_nonneg _) two_pos.le
    rw [hgeo, div_le_iff₀ hd_pos]
    nlinarith [Real.sqrt_nonneg (t : ℝ)]
  calc ∑ k ∈ Finset.Icc 4 K, Real.sqrt ((t : ℝ) * (2 ^ k : ℝ))
      ≤ ∑ k ∈ Finset.range (K + 1), Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.sqrt_nonneg _
    _ = Real.sqrt (t : ℝ) * ∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg t), real_sqrt_pow two_pos.le k]
    _ ≤ Real.sqrt (t : ℝ) * (5 * Real.sqrt (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_sq2 (Real.sqrt_nonneg _)
    _ = 5 * (t : ℝ) := by
        rw [← mul_assoc, mul_comm (Real.sqrt (t : ℝ)) 5, mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg t)]

private lemma sum_Icc_inv_two_pow_two_div_three_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 4 K, (1 / (2 ^ (2 * (k / 3)) : ℝ)) ≤ 7 := by
  have hterm : ∀ k ∈ Finset.Icc 4 K,
      (1 / (2 ^ (2 * (k / 3)) : ℝ)) ≤ 2 * (5 / 7 : ℝ) ^ k := fun k hk ↦ by
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdiv_le : k / 2 ≤ 2 * (k / 3) := by omega
    have hpow1 : (2 ^ (k / 2) : ℝ) ≤ (2 ^ (2 * (k / 3)) : ℝ) :=
      pow_le_pow_right₀ one_le_two hdiv_le
    have hpow2 : (7 / 5 : ℝ) ^ k ≤ 2 * (2 ^ (k / 2) : ℝ) := by
      have h75_sq : (7 / 5 : ℝ) ^ 2 ≤ 2 := by norm_num
      have hmod : k ≤ 2 * (k / 2) + 1 := by omega
      calc (7 / 5 : ℝ) ^ k
          ≤ (7 / 5 : ℝ) ^ (2 * (k / 2) + 1) :=
            pow_le_pow_right₀ (by norm_num) hmod
        _ = (7 / 5 : ℝ) * ((7 / 5 : ℝ) ^ 2) ^ (k / 2) := by rw [pow_succ', pow_mul]
        _ ≤ 2 * (2 : ℝ) ^ (k / 2) :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) h75_sq _)
              (by positivity) two_pos.le
    have hpos : (0 : ℝ) < (7 / 5 : ℝ) ^ k := by positivity
    calc 1 / (2 ^ (2 * (k / 3)) : ℝ)
        ≤ 1 / (2 ^ (k / 2) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hpow1
      _ ≤ 2 / (7 / 5 : ℝ) ^ k := by
          rw [div_le_div_iff₀ (by positivity) hpos]; linarith
      _ = 2 * (5 / 7 : ℝ) ^ k := by
          rw [div_eq_mul_inv, ← inv_pow]; norm_num
  have hsub : Finset.Icc 4 K ⊆ Finset.range (K + 1) := fun k hk ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hgeo := geom_sum_eq (by norm_num : (5 / 7 : ℝ) ≠ 1) (K + 1)
  have hsum_range : ∑ k ∈ Finset.range (K + 1), (5 / 7 : ℝ) ^ k ≤ 7 / 2 := by
    have : 0 ≤ (5 / 7 : ℝ) ^ (K + 1) := by positivity
    have hrhs : ((5 / 7 : ℝ) ^ (K + 1) - 1) / (5 / 7 - 1) =
        7 / 2 - (7 / 2) * (5 / 7 : ℝ) ^ (K + 1) := by ring
    rw [hrhs] at hgeo
    linarith
  calc ∑ k ∈ Finset.Icc 4 K, (1 / (2 ^ (2 * (k / 3)) : ℝ))
      ≤ ∑ k ∈ Finset.Icc 4 K, 2 * (5 / 7 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (K + 1), 2 * (5 / 7 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 2 * ∑ k ∈ Finset.range (K + 1), (5 / 7 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 7 := by linarith

/-! ### Effective rational-phase Montgomery–Vaughan bound -/

private lemma dyadic_prime_sum_eq {f : ℕ → ℂ} {t : ℕ} (ht : 17 ≤ t) (α : ℝ) :
    ∑ p ∈ (Finset.Ioc 16 t).filter Nat.Prime,
        f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc 4 (Nat.log 2 (t - 1)),
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          f p * (Real.log (p : ℝ) : ℂ) *
            ∑ n ∈ Finset.Ioc 0 (t / p),
              f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * α) := by
  classical
  set K : ℕ := Nat.log 2 (t - 1)
  let D : ℕ → Finset ℕ := fun k ↦ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime
  have hdisj : (Finset.Icc 4 K : Set ℕ).PairwiseDisjoint D := fun k₁ _ k₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt
      omega
  let g : ℕ → ℂ := fun p ↦ f p * (Real.log (p : ℝ) : ℂ) *
    ∑ n ∈ Finset.Ioc 0 (t / p), f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * α)
  rw [← Finset.sum_biUnion hdisj]
  have hsub : (Finset.Ioc 16 t).filter Nat.Prime ⊆ (Finset.Icc 4 K).biUnion D := fun p hp ↦ by
    obtain ⟨hp_Ioc, hp_pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp16, hpt⟩ := Finset.mem_Ioc.mp hp_Ioc
    let k := Nat.log 2 (p - 1)
    have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ p - 1)
    have hkK : k ≤ K := Nat.log_mono_right (by omega : p - 1 ≤ t - 1)
    have hlo : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (p - 1)
    rw [pow_succ'] at hhi
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk4, hkK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp_pr⟩⟩
  have hzero : ∀ p ∈ (Finset.Icc 4 K).biUnion D,
      p ∉ (Finset.Ioc 16 t).filter Nat.Prime → g p = 0 := fun p hp hnot ↦ by
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨hpk_Ioc, hp_pr⟩ := Finset.mem_filter.mp hpk
    have hp16 : 16 < p := lt_of_le_of_lt
      (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk4)
      (Finset.mem_Ioc.mp hpk_Ioc).1
    have htp : t < p := by
      by_contra! hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp16, hle⟩, hp_pr⟩)
    dsimp [g]
    rw [Nat.div_eq_of_lt htp]
    simp
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  dsimp [g]
  rw [multExpSum_def, floor_nat_div_eq]
  have hIcc : Finset.Icc 1 (t / p) = Finset.Ioc 0 (t / p) := by ext; simp; omega
  rw [hIcc]
  have hsum : (∑ n ∈ Finset.Ioc 0 (t / p), f n * CircleMethod.stdExp ((n : ℝ) * ((p : ℝ) * α))) =
      ∑ n ∈ Finset.Ioc 0 (t / p), f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * α) :=
    Finset.sum_congr rfl fun n _ ↦ by congr 2; ring
  rw [hsum]
  ring

private lemma norm_prime_sum_le_sixteen_add_tail {A : ℝ} {f : ℕ → ℂ} {t : ℕ}
    (hf : IsMontgomeryVaughanClass A f) (ht : 17 ≤ t) (α : ℝ) :
    ‖∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime,
        f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
      64 * A ^ 2 * (t : ℝ) +
        ‖∑ p ∈ (Finset.Ioc 16 t).filter Nat.Prime,
            f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ := by
  have hA_pos : 0 < A := hf.pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hpart_primes : (Finset.Icc 1 t).filter Nat.Prime =
      (Finset.Icc 1 16).filter Nat.Prime ∪ (Finset.Ioc 16 t).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ (le_or_gt p 16).imp (fun h ↦ ⟨⟨h1, h⟩, hp⟩)
      (fun h ↦ ⟨⟨h, h2⟩, hp⟩),
      fun h ↦ h.elim (fun ⟨⟨h1, h⟩, hp⟩ ↦ ⟨⟨h1, by omega⟩, hp⟩)
        (fun ⟨⟨h, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩)⟩
  have hdisj_primes : Disjoint ((Finset.Icc 1 16).filter Nat.Prime)
      ((Finset.Ioc 16 t).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
  have hsmall_bd : ‖∑ p ∈ (Finset.Icc 1 16).filter Nat.Prime,
      f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
      64 * A ^ 2 * (t : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ (Finset.Icc 1 16).filter Nat.Prime,
        ‖f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
          4 * A ^ 2 * (t : ℝ) := fun p hp ↦ by
      obtain ⟨hp_Icc, hp_pr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp16⟩ := Finset.mem_Icc.mp hp_Icc
      have hpR1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      have htp1 : 1 ≤ (t : ℝ) / (p : ℝ) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast (hp16.trans (by omega)))
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR1
      have hlogp4 : Real.log (p : ℝ) ≤ 4 := by
        have h16 : (p : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) :=
          (by exact_mod_cast hp16 : (p : ℝ) ≤ 16).trans_eq (by norm_num)
        have h1 := (Real.log_le_log (by positivity) h16).trans_eq (Real.log_pow 2 4)
        push_cast at h1; linarith [Real.log_two_lt_d9]
      have hS : ‖multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α)‖ ≤ A * (t : ℝ) :=
        (hf.norm_multExpSum_le htp1 _).trans
          (mul_le_mul_of_nonneg_left (div_le_self ht_pos.le hpR1) hA_pos.le)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
      calc ‖f p‖ * ‖multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α)‖ * Real.log (p : ℝ)
          ≤ A * (A * (t : ℝ)) * 4 :=
            mul_le_mul (mul_le_mul (hf.norm_prime_le hp_pr) hS (norm_nonneg _) hA_pos.le)
              hlogp4 hlogp_nn (by positivity)
        _ = 4 * A ^ 2 * (t : ℝ) := by ring
    have hcard : (((Finset.Icc (1 : ℕ) 16).filter Nat.Prime).card : ℝ) ≤ 16 := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by decide : (Finset.Icc (1 : ℕ) 16).card ≤ 16)
    calc ∑ p ∈ (Finset.Icc (1 : ℕ) 16).filter Nat.Prime, _
        ≤ ∑ _p ∈ (Finset.Icc (1 : ℕ) 16).filter Nat.Prime, (4 * A ^ 2 * (t : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (((Finset.Icc (1 : ℕ) 16).filter Nat.Prime).card : ℝ) * (4 * A ^ 2 * (t : ℝ)) := by simp
      _ ≤ 16 * (4 * A ^ 2 * (t : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 64 * A ^ 2 * (t : ℝ) := by ring
  rw [hpart_primes, Finset.sum_union hdisj_primes]
  exact (norm_add_le _ _).trans (add_le_add hsmall_bd le_rfl)

private lemma norm_prime_tail_sixteen_le {A C_dyad Cφ : ℝ} {f : ℕ → ℂ} {t q : ℕ} {a : ℤ}
    (hf : IsMontgomeryVaughanClass A f) (hCdyad_pos : 0 < C_dyad) (hCφ_pos : 0 < Cφ)
    (hCφ : ∀ ⦃m : ℕ⦄, 1 ≤ m → (m : ℝ) / (m.totient : ℝ) ≤ Cφ * Real.log (Real.log (3 * (m : ℝ))))
    (hCdyad : ∀ ⦃A : ℝ⦄ ⦃f : ℕ → ℂ⦄ ⦃k J q t : ℕ⦄ ⦃a : ℤ⦄,
      IsMontgomeryVaughanClass A f → 4 ≤ k → J ≤ k → 1 ≤ q → IsCoprime a (q : ℤ) → 2 ^ k ≤ t →
      ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          f p * (Real.log (p : ℝ) : ℂ) *
            ∑ n ∈ Finset.Ioc 0 (t / p),
              f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
        C_dyad * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
          (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) +
          (if J < k then ((t : ℝ) / (2 ^ J : ℝ)) *
            (if (2 ^ (k - J)) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1) else 0)))
    (ht17 : 17 ≤ t) (hq2 : 2 ≤ q) (hqt : q ≤ t) (hcop : IsCoprime a (q : ℤ)) :
    ‖∑ p ∈ (Finset.Ioc 16 t).filter Nat.Prime,
        f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (Real.log (p : ℝ) : ℂ)‖ ≤
      24 * C_dyad * A ^ 2 * (t : ℝ) +
        (C_dyad * A ^ 2 * (4 * Real.sqrt (2 * Cφ) + 64)) * Real.log (t : ℝ) *
          ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have htq1 : 1 ≤ (t : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqt)
  have h2tq_ge2 : 2 ≤ 2 * (t : ℝ) / (q : ℝ) := by rw [mul_div_assoc]; linarith
  have hmv_q_nn : 0 ≤ (t : ℝ) * mvScale (q : ℝ) := mul_nonneg ht_pos.le (mvScale_nonneg hq1R)
  have hmv_tq_nn : 0 ≤ (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)) :=
    mul_nonneg ht_pos.le (mvScale_nonneg htq1)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  rw [dyadic_prime_sum_eq ht17 ((a : ℝ) / (q : ℝ))]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Nat.log 2 (t - 1) = K := ⟨_, rfl⟩
  rw [hK]
  have h2K_nat : 2 ^ K ≤ t := by
    rw [← hK]
    exact (Nat.pow_log_le_self 2 (by omega)).trans (Nat.sub_le t 1)
  have hcard_K : ((Finset.Icc 4 K).card : ℝ) ≤ 2 * Real.log (t : ℝ) := by
    have hcard_le : ((Finset.Icc 4 K).card : ℝ) ≤ (K : ℝ) := by
      simp only [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - 4 ≤ K)
    have h2K : (2 : ℝ) ^ K ≤ (t : ℝ) := by exact_mod_cast h2K_nat
    have hlogK := Real.log_le_log (by positivity) h2K
    rw [Real.log_pow] at hlogK
    have hK_le : (K : ℝ) ≤ 2 * Real.log (t : ℝ) := by nlinarith [Real.log_two_gt_d9]
    exact hcard_le.trans hK_le
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℕ, min q (t / q) = S₀ := ⟨_, rfl⟩
  have hS₀_pos : 1 ≤ S₀ := by rw [← hS₀]; exact le_min (by omega) (Nat.div_pos hqt (by omega))
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, Nat.log 2 S₀ = J₀ := ⟨_, rfl⟩
  have hJ₀_log : (J₀ : ℝ) + 1 ≤ 4 * Real.log (2 * (t : ℝ) / (q : ℝ)) := by
    have h2J₀ : (2 : ℝ) ^ J₀ ≤ (t : ℝ) / (q : ℝ) := by
      have h1 : 2 ^ J₀ ≤ t / q := by
        rw [← hJ₀, ← hS₀]
        exact (Nat.pow_log_le_self 2 (by omega)).trans (min_le_right _ _)
      exact (by exact_mod_cast h1 : (2 : ℝ) ^ J₀ ≤ ((t / q : ℕ) : ℝ)).trans Nat.cast_div_le
    have hlog1 := Real.log_le_log (by positivity)
      (h2J₀.trans (by rw [mul_div_assoc]; linarith : (t : ℝ) / q ≤ 2 * (t : ℝ) / q))
    rw [Real.log_pow] at hlog1
    have hlog_lb : (1 / 2 : ℝ) ≤ Real.log (2 * (t : ℝ) / (q : ℝ)) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log two_pos h2tq_ge2)
    nlinarith [Real.log_two_gt_d9]
  have hinv_2J₀ : 1 / (2 ^ J₀ : ℝ) ≤
      8 * mvScale (q : ℝ) + 16 * mvScale ((t : ℝ) / (q : ℝ)) := by
    have hlt_S₀ : (S₀ : ℝ) ≤ 2 * (2 ^ J₀ : ℝ) := by
      have h1 : S₀ < 2 ^ (J₀ + 1) := by rw [← hJ₀]; exact Nat.lt_pow_succ_log_self (by decide) S₀
      rw [pow_succ'] at h1; exact_mod_cast h1.le
    have hS₀_R1 : (1 : ℝ) ≤ S₀ := by exact_mod_cast hS₀_pos
    have hsq_S₀ : Real.sqrt (S₀ : ℝ) ≤ (S₀ : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg S₀), Real.one_le_sqrt.mpr hS₀_R1]
    have h1 : 1 / (2 ^ J₀ : ℝ) ≤ 2 / Real.sqrt (S₀ : ℝ) := by
      have hd := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (hsq_S₀.trans hlt_S₀)
      calc 1 / (2 ^ J₀ : ℝ) = 2 * (1 / (2 * (2 ^ J₀ : ℝ))) := by field_simp
        _ ≤ 2 * (1 / Real.sqrt (S₀ : ℝ)) := mul_le_mul_of_nonneg_left hd two_pos.le
        _ = 2 / Real.sqrt (S₀ : ℝ) := by ring
    rcases min_cases q (t / q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hS₀_eq : S₀ = q := by rw [← hS₀, hmin]
      have h2 : 2 / Real.sqrt (S₀ : ℝ) ≤ 8 * mvScale (q : ℝ) := by
        rw [hS₀_eq, show 2 / Real.sqrt (q : ℝ) = 2 * (1 / Real.sqrt (q : ℝ)) by ring]
        linarith [inv_sqrt_le_four_mul_mvScale hq1R]
      linarith [mvScale_nonneg htq1]
    · have hS₀_eq : S₀ = t / q := by rw [← hS₀, hmin]
      have hdiv_lb : (t : ℝ) / (2 * (q : ℝ)) ≤ (S₀ : ℝ) := by
        rw [hS₀_eq, div_le_iff₀ (by positivity)]
        have hmod := Nat.mod_lt t (by omega : 0 < q)
        have hdiv := Nat.div_add_mod t q
        have hgt : t < (t / q) * (2 * q) := by
          have hd1 : 1 ≤ t / q := Nat.div_pos hqt (by omega)
          nlinarith
        exact_mod_cast hgt.le
      have hsq_lb : Real.sqrt ((t : ℝ) / (q : ℝ)) / 2 ≤ Real.sqrt (S₀ : ℝ) := by
        have h4 : ((t : ℝ) / (q : ℝ)) / 4 ≤ (S₀ : ℝ) :=
          (by rw [div_div, mul_comm (q : ℝ) 4] :
            ((t : ℝ) / q) / 4 = (t : ℝ) / (4 * q)).trans_le
            ((div_le_div_of_nonneg_left ht_pos.le (by positivity) (by linarith)).trans hdiv_lb)
        have hsq4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
        have hrew : Real.sqrt ((t : ℝ) / q) / 2 = Real.sqrt (((t : ℝ) / q) / 4) := by
          symm; rw [Real.sqrt_div (by positivity), hsq4]
        exact hrew.trans_le (Real.sqrt_le_sqrt h4)
      have h2 : 2 / Real.sqrt (S₀ : ℝ) ≤ 16 * mvScale ((t : ℝ) / (q : ℝ)) := by
        have hpos_sq : 0 < Real.sqrt ((t : ℝ) / (q : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        calc 2 / Real.sqrt (S₀ : ℝ)
            ≤ 2 / (Real.sqrt ((t : ℝ) / (q : ℝ)) / 2) :=
              div_le_div_of_nonneg_left two_pos.le (by positivity) hsq_lb
          _ = 4 * (1 / Real.sqrt ((t : ℝ) / (q : ℝ))) := by field_simp [hpos_sq.ne']; ring
          _ ≤ 16 * mvScale ((t : ℝ) / (q : ℝ)) := by
              linarith [inv_sqrt_le_four_mul_mvScale htq1]
      linarith [mvScale_nonneg hq1R]
  have htot_mv : 1 / Real.sqrt (q.totient : ℝ) ≤ Real.sqrt (2 * Cφ) * mvScale (q : ℝ) := by
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have h3q_sq : 3 * (q : ℝ) ≤ (2 * (q : ℝ)) ^ (2 : ℕ) := by nlinarith [hq2R]
    have hll_le : Real.log (Real.log (3 * (q : ℝ))) ≤ 2 * Real.log (2 * (q : ℝ)) := by
      have h1 : Real.log (Real.log (3 * (q : ℝ))) ≤ Real.log (3 * (q : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith [hq2R]))).trans
          (by linarith [Real.log_pos (by linarith [hq2R] : 1 < 3 * (q : ℝ))])
      have h2 : Real.log (3 * (q : ℝ)) ≤ 2 * Real.log (2 * (q : ℝ)) := by
        have hl := Real.log_le_log (by linarith [hq2R]) h3q_sq
        rw [Real.log_pow] at hl; push_cast at hl; exact hl
      exact h1.trans h2
    have hlog4 : 1 ≤ Real.log (2 * (q : ℝ)) := by
      have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 * (q : ℝ)) :=
        Real.log_le_log (by positivity) (by norm_num; linarith [hq2R])
      rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
    have h2Cφ_nn : 0 ≤ 2 * Cφ := mul_nonneg two_pos.le hCφ_pos.le
    have hquot : (q : ℝ) / (q.totient : ℝ) ≤ 2 * Cφ * Real.log (2 * (q : ℝ)) ^ 3 := by
      calc (q : ℝ) / (q.totient : ℝ)
          ≤ Cφ * Real.log (Real.log (3 * (q : ℝ))) := hCφ (by omega)
        _ ≤ 2 * Cφ * Real.log (2 * (q : ℝ)) :=
            (mul_le_mul_of_nonneg_left hll_le hCφ_pos.le).trans_eq (by ring)
        _ ≤ 2 * Cφ * Real.log (2 * (q : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hlog4 (by decide : 3 ≠ 0)) h2Cφ_nn
    have hdiv_tot : 1 / (q.totient : ℝ) ≤
        2 * Cφ * (Real.log (2 * (q : ℝ)) ^ 3 / (q : ℝ)) := by
      rw [show 1 / (q.totient : ℝ) = ((q : ℝ) / q.totient) / (q : ℝ) by field_simp [hq_pos.ne']]
      exact (div_le_div_of_nonneg_right hquot hq_pos.le).trans_eq (by ring)
    rw [mvScale_eq_sqrt_cube hq1R, ← Real.sqrt_mul h2Cφ_nn,
      show 1 / Real.sqrt (q.totient : ℝ) = Real.sqrt (1 / (q.totient : ℝ)) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt hdiv_tot
  have hlog2_2tq : Real.log (2 + 2 * (t : ℝ) / (q : ℝ)) ≤
      2 * Real.log (2 * (t : ℝ) / (q : ℝ)) := by
    have hsq : 2 + 2 * (t : ℝ) / (q : ℝ) ≤ (2 * (t : ℝ) / (q : ℝ)) ^ (2 : ℕ) := by
      nlinarith [h2tq_ge2]
    have hl := Real.log_le_log (by linarith [h2tq_ge2]) hsq
    rw [Real.log_pow] at hl; push_cast at hl; exact hl
  refine (norm_sum_le _ _).trans ?_
  let J : ℕ → ℕ := fun k ↦ min (2 * (k / 3)) J₀
  have hk_bd : ∀ k ∈ Finset.Icc 4 K,
      ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          f p * (Real.log (p : ℝ) : ℂ) *
            ∑ n ∈ Finset.Ioc 0 (t / p),
              f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
        C_dyad * A ^ 2 * (
          (t : ℝ) * Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ)) +
          Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          (t : ℝ) * (1 / (2 ^ (2 * (k / 3)) : ℝ)) +
          ((Real.sqrt (2 * Cφ) + 8) * ((t : ℝ) * mvScale (q : ℝ)) +
            24 * ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))))) := fun k hk ↦ by
    obtain ⟨hk4, hkK⟩ := Finset.mem_Icc.mp hk
    have hJk_lt : J k < k := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have hkt : 2 ^ k ≤ t := (Nat.pow_le_pow_right (by decide) hkK).trans h2K_nat
    have hd := hCdyad hf hk4 hJk_lt.le (by omega) hcop hkt
    have hnot_cube : ¬ ((2 ^ (k - J k)) ^ 3 < 2 ^ k) := by
      rw [not_lt, ← pow_mul]
      have hJK_le : J k ≤ 2 * (k / 3) := min_le_left _ _
      exact Nat.pow_le_pow_right (by decide) (by omega : k ≤ (k - J k) * 3)
    simp only [hJk_lt, hnot_cube, ↓reduceIte, mul_one] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have ht2 : (t : ℝ) / Real.sqrt (q.totient : ℝ) ≤
        Real.sqrt (2 * Cφ) * ((t : ℝ) * mvScale (q : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left htot_mv ht_pos.le).trans_eq (by ring)
    have ht4 : ((J k : ℝ) + 1) *
        Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) ≤
        8 * ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
      have hJk1 : (J k : ℝ) + 1 ≤ 4 * Real.log (2 * (t : ℝ) / (q : ℝ)) := by
        have hle : (J k : ℝ) ≤ J₀ := Nat.cast_le.mpr (min_le_right _ _)
        linarith [hJ₀_log]
      have hsq_rad : Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) ≤
          2 * Real.sqrt ((q : ℝ) * (t : ℝ)) *
            Real.sqrt (Real.log (2 * (t : ℝ) / (q : ℝ))) := by
        calc Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))
            ≤ Real.sqrt ((q : ℝ) * (t : ℝ) * (2 * Real.log (2 * (t : ℝ) / (q : ℝ)))) :=
              Real.sqrt_le_sqrt (by rw [mul_comm (t : ℝ) (q : ℝ)]
                                    exact mul_le_mul_of_nonneg_left hlog2_2tq (by positivity))
          _ = Real.sqrt 2 * Real.sqrt ((q : ℝ) * (t : ℝ)) *
                Real.sqrt (Real.log (2 * (t : ℝ) / (q : ℝ))) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]; ring
          _ ≤ 2 * Real.sqrt ((q : ℝ) * (t : ℝ)) *
                Real.sqrt (Real.log (2 * (t : ℝ) / (q : ℝ))) := by
              have hsq2 : Real.sqrt 2 ≤ 2 :=
                (Real.sqrt_le_left two_pos.le).mpr (by norm_num)
              gcongr
      set L₀ : ℝ := Real.log (2 * (t : ℝ) / (q : ℝ))
      have hL₀_nn : 0 ≤ L₀ := Real.log_nonneg (by linarith [h2tq_ge2])
      have hrpow_eq : L₀ * Real.sqrt L₀ = L₀ ^ ((3 : ℝ) / 2) := by
        rcases eq_or_lt_of_le hL₀_nn with h0 | hpos
        · rw [← h0]; norm_num
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      calc ((J k : ℝ) + 1) *
            Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))
          ≤ (4 * L₀) * (2 * Real.sqrt ((q : ℝ) * (t : ℝ)) * Real.sqrt L₀) :=
            mul_le_mul hJk1 hsq_rad (Real.sqrt_nonneg _) (by positivity)
        _ = 8 * (Real.sqrt ((q : ℝ) * (t : ℝ)) * (L₀ * Real.sqrt L₀)) := by ring
        _ = 8 * ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
            rw [hrpow_eq, ← mul_mvScale_div_eq ht_pos.le hq_pos]
    have ht5 : (t : ℝ) / (2 ^ J k : ℝ) ≤
        (t : ℝ) * (1 / (2 ^ (2 * (k / 3)) : ℝ)) +
          8 * ((t : ℝ) * mvScale (q : ℝ)) + 16 * ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
      have hmin_split : 1 / (2 ^ J k : ℝ) ≤
          1 / (2 ^ (2 * (k / 3)) : ℝ) + 1 / (2 ^ J₀ : ℝ) := by
        rcases min_cases (2 * (k / 3)) J₀ with ⟨hm, _⟩ | ⟨hm, _⟩
        · dsimp [J]; rw [hm]; linarith [show (0 : ℝ) ≤ 1 / (2 ^ J₀ : ℝ) by positivity]
        · dsimp [J]; rw [hm]
          linarith [show (0 : ℝ) ≤ 1 / (2 ^ (2 * (k / 3)) : ℝ) by positivity]
      rw [div_eq_mul_one_div]
      calc (t : ℝ) * (1 / (2 ^ J k : ℝ))
          ≤ (t : ℝ) * (1 / (2 ^ (2 * (k / 3)) : ℝ) +
              (8 * mvScale (q : ℝ) + 16 * mvScale ((t : ℝ) / (q : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith [hmin_split, hinv_2J₀]) ht_pos.le
        _ = _ := by ring
    linarith
  set M_const : ℝ := (Real.sqrt (2 * Cφ) + 8) * ((t : ℝ) * mvScale (q : ℝ)) +
    24 * ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))
  have hM_nn : 0 ≤ M_const := by dsimp [M_const]; positivity
  have hs1 := mul_le_mul_of_nonneg_left (sum_Icc_sqrt_succ_div_two_pow_le K) ht_pos.le
  have hs2 := by
    have hs := sum_Icc_sqrt_two_pow_le (by omega : 1 ≤ t)
    rwa [hK] at hs
  have hs3 := mul_le_mul_of_nonneg_left (sum_Icc_inv_two_pow_two_div_three_le K) ht_pos.le
  have hs4 := mul_le_mul_of_nonneg_right hcard_K hM_nn
  have hinner_sum : ∑ k ∈ Finset.Icc 4 K, (
        (t : ℝ) * Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ)) +
        Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
        (t : ℝ) * (1 / (2 ^ (2 * (k / 3)) : ℝ)) + M_const) ≤
      24 * (t : ℝ) + (2 * Real.log (t : ℝ)) * M_const := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact (add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4).trans_eq (by ring)
  calc ∑ k ∈ Finset.Icc 4 K,
          ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
            f p * (Real.log (p : ℝ) : ℂ) *
              ∑ n ∈ Finset.Ioc 0 (t / p),
                f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))‖
      ≤ C_dyad * A ^ 2 * ∑ k ∈ Finset.Icc 4 K, (
          (t : ℝ) * Real.sqrt (((k : ℝ) + 1) / (2 ^ k : ℝ)) +
          Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          (t : ℝ) * (1 / (2 ^ (2 * (k / 3)) : ℝ)) + M_const) :=
        (Finset.sum_le_sum hk_bd).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ C_dyad * A ^ 2 * (24 * (t : ℝ) + (2 * Real.log (t : ℝ)) * M_const) :=
        mul_le_mul_of_nonneg_left hinner_sum (by positivity)
    _ ≤ 24 * C_dyad * A ^ 2 * (t : ℝ) +
          (C_dyad * A ^ 2 * (4 * Real.sqrt (2 * Cφ) + 64)) * Real.log (t : ℝ) *
            ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
        rw [mul_add]
        refine add_le_add (by ring_nf; exact le_rfl) ?_
        dsimp [M_const]
        have h1 : 0 ≤ C_dyad * A ^ 2 * Real.log (t : ℝ) *
            ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by positivity
        have h2 : 0 ≤ C_dyad * A ^ 2 * Real.log (t : ℝ) *
            ((t : ℝ) * mvScale (q : ℝ)) := by positivity
        have h3 : 0 ≤ C_dyad * A ^ 2 * Real.log (t : ℝ) * Real.sqrt (2 * Cφ) *
            ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by positivity
        have h4 : 0 ≤ C_dyad * A ^ 2 * Real.log (t : ℝ) * Real.sqrt (2 * Cφ) *
            ((t : ℝ) * mvScale (q : ℝ)) := by positivity
        linarith [show C_dyad * A ^ 2 * (2 * Real.log (t : ℝ) *
            ((Real.sqrt (2 * Cφ) + 8) * ((t : ℝ) * mvScale (q : ℝ)) +
              24 * ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))))) =
            2 * (C_dyad * A ^ 2 * Real.log (t : ℝ) * Real.sqrt (2 * Cφ) *
              ((t : ℝ) * mvScale (q : ℝ))) +
            16 * (C_dyad * A ^ 2 * Real.log (t : ℝ) * ((t : ℝ) * mvScale (q : ℝ))) +
            48 * (C_dyad * A ^ 2 * Real.log (t : ℝ) *
              ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))) by ring,
          show C_dyad * A ^ 2 * (4 * Real.sqrt (2 * Cφ) + 64) * Real.log (t : ℝ) *
            ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) =
            4 * (C_dyad * A ^ 2 * Real.log (t : ℝ) * Real.sqrt (2 * Cφ) *
              ((t : ℝ) * mvScale (q : ℝ))) +
            4 * (C_dyad * A ^ 2 * Real.log (t : ℝ) * Real.sqrt (2 * Cφ) *
              ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))) +
            64 * (C_dyad * A ^ 2 * Real.log (t : ℝ) * ((t : ℝ) * mvScale (q : ℝ))) +
            64 * (C_dyad * A ^ 2 * Real.log (t : ℝ) *
              ((t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))) by ring]

/-- **Effective Montgomery–Vaughan rational exponential sum bound**: for every $A \ge 1$, there
exists an effective constant $C > 0$ depending only on $A$ such that for every $f \in
\mathcal{F}_A$, integers $t \ge 3$ and $2 \le q \le t$, and $a \in \mathbb{Z}$ with
$\gcd(a, q) = 1$,
$$|S_f(t, a/q)| \le C \left(\frac{t}{\log(2t)} + \frac{t}{\sqrt{q}} (\log(2q))^{3/2}
  + \sqrt{q t} \, (\log(2t/q))^{3/2}\right).$$ -/
theorem exists_montgomery_vaughan_rational_bound {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃t q : ℕ⦄ ⦃a : ℤ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ t → 2 ≤ q → q ≤ t → IsCoprime a (q : ℤ) →
      ‖multExpSum f (t : ℝ) ((a : ℝ) / (q : ℝ))‖ ≤
        C * ((t : ℝ) / Real.log (2 * (t : ℝ)) +
          (t : ℝ) / Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) ^ ((3 : ℝ) / 2) +
          Real.sqrt ((q : ℝ) * (t : ℝ)) *
            Real.log (2 * (t : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C_log, hClog_pos, hClog⟩ := exists_log_mul_multExpSum_sub_prime_sum_le hA
  obtain ⟨C_dyad, hCdyad_pos, hCdyad⟩ := exists_dyadic_prime_div_le
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_div_totient_le_log_log
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set C₁ : ℝ := C_log + 64 * A ^ 2 + 24 * C_dyad * A ^ 2
  set C₂ : ℝ := C_dyad * A ^ 2 * (4 * Real.sqrt (2 * Cφ) + 64)
  refine ⟨max (12 * A) (2 * C₁ + C₂), by positivity, fun {f t q a} hf ht3 hq2 hqt hcop ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht3R : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have htq1 : 1 ≤ (t : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqt)
  have h2tq_ge2 : 2 ≤ 2 * (t : ℝ) / (q : ℝ) := by rw [mul_div_assoc]; linarith
  have hmv_q_nn : 0 ≤ (t : ℝ) * mvScale (q : ℝ) := mul_nonneg ht_pos.le (mvScale_nonneg hq1R)
  have hmv_tq_nn : 0 ≤ (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)) :=
    mul_nonneg ht_pos.le (mvScale_nonneg htq1)
  have hrw1 : (t : ℝ) / Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) ^ ((3 : ℝ) / 2) =
      (t : ℝ) * mvScale (q : ℝ) := by rw [mvScale]; ring
  have hrw2 : Real.sqrt ((q : ℝ) * (t : ℝ)) * Real.log (2 * (t : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2) =
      (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)) := (mul_mvScale_div_eq ht_pos.le hq_pos).symm
  rw [hrw1, hrw2]
  rcases lt_or_ge t 17 with ht17 | ht17
  · have ht16 : (t : ℝ) ≤ 16 := by exact_mod_cast (by omega : t ≤ 16)
    have hlog2t_pos : 0 < Real.log (2 * (t : ℝ)) := Real.log_pos (by linarith)
    have hlog2t_le : Real.log (2 * (t : ℝ)) ≤ 12 := by
      have h2t : 2 * (t : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num; linarith
      have h1 := (Real.log_le_log (by positivity) h2t).trans_eq (Real.log_pow 2 6)
      push_cast at h1; linarith [Real.log_two_lt_d9]
    have htriv : ‖multExpSum f (t : ℝ) ((a : ℝ) / (q : ℝ))‖ ≤ A * (t : ℝ) :=
      hf.norm_multExpSum_le (by exact_mod_cast (by omega : 1 ≤ t)) _
    have ht_le : (t : ℝ) ≤ 12 * ((t : ℝ) / Real.log (2 * (t : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ hlog2t_pos]; nlinarith
    have h12A : 12 * A ≤ max (12 * A) (2 * C₁ + C₂) := le_max_left _ _
    have hsum_nn : 0 ≤ (t : ℝ) / Real.log (2 * (t : ℝ)) +
        (t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)) := by positivity
    calc ‖multExpSum f (t : ℝ) ((a : ℝ) / (q : ℝ))‖
        ≤ 12 * A * ((t : ℝ) / Real.log (2 * (t : ℝ))) := by nlinarith
      _ ≤ 12 * A * ((t : ℝ) / Real.log (2 * (t : ℝ)) +
            (t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ max (12 * A) (2 * C₁ + C₂) * ((t : ℝ) / Real.log (2 * (t : ℝ)) +
            (t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right h12A hsum_nn
  · set α : ℝ := (a : ℝ) / (q : ℝ)
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hlog2t_le : Real.log (2 * (t : ℝ)) ≤ 2 * Real.log (t : ℝ) := by
      have hsq : 2 * (t : ℝ) ≤ (t : ℝ) ^ (2 : ℕ) := by
        have : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
        nlinarith
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
    have hlog_id := hClog hf (N := (t : ℝ)) (α := α) (by exact_mod_cast ht3)
    rw [Nat.floor_natCast] at hlog_id
    have hlarge_bd : ‖∑ p ∈ (Finset.Ioc 16 t).filter Nat.Prime,
        f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
        24 * C_dyad * A ^ 2 * (t : ℝ) +
          C₂ * Real.log (t : ℝ) *
            ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) :=
      norm_prime_tail_sixteen_le hf hCdyad_pos hCφ_pos hCφ hCdyad ht17 hq2 hqt hcop
    have hlog_mul : Real.log (t : ℝ) * ‖multExpSum f (t : ℝ) α‖ ≤
        C₁ * (t : ℝ) + C₂ * Real.log (t : ℝ) *
          ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
      have hnorm_lhs : ‖(Real.log (t : ℝ) : ℂ) * multExpSum f (t : ℝ) α‖ =
          Real.log (t : ℝ) * ‖multExpSum f (t : ℝ) α‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogt_pos.le]
      set P_all := ∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime,
        f p * multExpSum f ((t : ℝ) / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)
      have htri1 : ‖(Real.log (t : ℝ) : ℂ) * multExpSum f (t : ℝ) α‖ ≤
          ‖(Real.log (t : ℝ) : ℂ) * multExpSum f (t : ℝ) α - P_all‖ + ‖P_all‖ := by
        simpa using norm_add_le ((Real.log (t : ℝ) : ℂ) * multExpSum f (t : ℝ) α - P_all) P_all
      have htri2 : ‖P_all‖ ≤ 64 * A ^ 2 * (t : ℝ) +
          (24 * C_dyad * A ^ 2 * (t : ℝ) +
            C₂ * Real.log (t : ℝ) *
              ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))) :=
        (norm_prime_sum_le_sixteen_add_tail hf ht17 α).trans (add_le_add le_rfl hlarge_bd)
      rw [← hnorm_lhs]
      exact (htri1.trans (add_le_add hlog_id htri2)).trans_eq (by dsimp [C₁]; ring)
    have hdiv := (le_div_iff₀' hlogt_pos).mpr hlog_mul
    have ht_div_log : (t : ℝ) / Real.log (t : ℝ) ≤ 2 * ((t : ℝ) / Real.log (2 * (t : ℝ))) := by
      have hlog2t_pos : 0 < Real.log (2 * (t : ℝ)) := Real.log_pos (by linarith)
      rw [mul_div_assoc', div_le_div_iff₀ hlogt_pos hlog2t_pos]
      nlinarith
    have hsplit_div : (C₁ * (t : ℝ) + C₂ * Real.log (t : ℝ) *
        ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))) / Real.log (t : ℝ) =
        C₁ * ((t : ℝ) / Real.log (t : ℝ)) +
          C₂ * ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
      field_simp [hlogt_pos.ne']
    rw [hsplit_div] at hdiv
    have hC_max : 2 * C₁ + C₂ ≤ max (12 * A) (2 * C₁ + C₂) := le_max_right _ _
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have h1 := mul_le_mul_of_nonneg_left ht_div_log hC₁_nn
    have hnn_log : 0 ≤ (t : ℝ) / Real.log (2 * (t : ℝ)) :=
      div_nonneg ht_pos.le (Real.log_nonneg (by linarith))
    calc ‖multExpSum f (t : ℝ) α‖
        ≤ C₁ * ((t : ℝ) / Real.log (t : ℝ)) +
            C₂ * ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := hdiv
      _ ≤ 2 * C₁ * ((t : ℝ) / Real.log (2 * (t : ℝ))) +
            C₂ * ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
          refine add_le_add ?_ le_rfl
          exact h1.trans_eq (by ring)
      _ ≤ (2 * C₁ + C₂) * ((t : ℝ) / Real.log (2 * (t : ℝ)) +
            (t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) := by
          have : 0 ≤ C₁ * ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) :=
            by positivity
          have : 0 ≤ C₂ * ((t : ℝ) / Real.log (2 * (t : ℝ))) := by positivity
          linarith [show (2 * C₁ + C₂) * ((t : ℝ) / Real.log (2 * (t : ℝ)) +
              (t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) =
            2 * C₁ * ((t : ℝ) / Real.log (2 * (t : ℝ))) +
              C₂ * ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) +
              2 * (C₁ * ((t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ)))) +
              C₂ * ((t : ℝ) / Real.log (2 * (t : ℝ))) by ring]
      _ ≤ max (12 * A) (2 * C₁ + C₂) * ((t : ℝ) / Real.log (2 * (t : ℝ)) +
            (t : ℝ) * mvScale (q : ℝ) + (t : ℝ) * mvScale ((t : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_max (by positivity)

/-! ### Discrete Abel summation and minor-arc transference -/

private lemma multExpSum_phase_shift_abel (f : ℕ → ℂ) (α₀ η : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      multExpSum f (n : ℝ) (α₀ + η) =
        multExpSum f (n : ℝ) α₀ * CircleMethod.stdExp ((n : ℝ) * η) +
          ∑ m ∈ Finset.Ico 1 n,
            multExpSum f (m : ℝ) α₀ *
              (CircleMethod.stdExp ((m : ℝ) * η) -
                CircleMethod.stdExp (((m + 1 : ℕ) : ℝ) * η)) := by
  refine Nat.le_induction ?_ fun n _ ih ↦ ?_
  · simp [multExpSum_def, mul_add, CircleMethod.stdExp_add, mul_assoc]
  · have hIcc : ∀ k : ℕ, Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := fun k ↦ by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hstep_lhs : multExpSum f ((n + 1 : ℕ) : ℝ) (α₀ + η) =
        multExpSum f (n : ℝ) (α₀ + η) +
          (f (n + 1) * CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * α₀)) *
            CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * η) := by
      simp only [multExpSum_def, Nat.floor_natCast]
      rw [hIcc n, Finset.sum_insert (by simp), add_comm, mul_add, CircleMethod.stdExp_add,
        mul_assoc]
    have hstep_S : multExpSum f ((n + 1 : ℕ) : ℝ) α₀ =
        multExpSum f (n : ℝ) α₀ + f (n + 1) * CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * α₀) := by
      simp only [multExpSum_def, Nat.floor_natCast]
      rw [hIcc n, Finset.sum_insert (by simp), add_comm]
    rw [hstep_lhs, ih, hIco, Finset.sum_insert (by simp), hstep_S]
    ring

private lemma norm_multExpSum_phase_shift_le (f : ℕ → ℂ) (α₀ η : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖multExpSum f (n : ℝ) (α₀ + η)‖ ≤
      ‖multExpSum f (n : ℝ) α₀‖ +
        2 * Real.pi * |η| * ∑ m ∈ Finset.Ico 1 n, ‖multExpSum f (m : ℝ) α₀‖ := by
  rw [multExpSum_phase_shift_abel f α₀ η n hn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
  have hsum_norm : ‖∑ m ∈ Finset.Ico 1 n,
      multExpSum f (m : ℝ) α₀ *
        (CircleMethod.stdExp ((m : ℝ) * η) -
          CircleMethod.stdExp (((m + 1 : ℕ) : ℝ) * η))‖ ≤
      2 * Real.pi * |η| * ∑ m ∈ Finset.Ico 1 n, ‖multExpSum f (m : ℝ) α₀‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_mul]
    have hdiff := CircleMethod.norm_stdExp_sub_stdExp_le ((m : ℝ) * η) (((m + 1 : ℕ) : ℝ) * η)
    have habs : |(m : ℝ) * η - ((m + 1 : ℕ) : ℝ) * η| = |η| := by
      rw [show (m : ℝ) * η - ((m + 1 : ℕ) : ℝ) * η = -η by push_cast; ring, abs_neg]
    rw [habs] at hdiff
    exact (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_eq (by ring)
  linarith

private lemma div_log_two_mul_le_four_mul {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) / Real.log (2 * (m : ℝ)) ≤ 4 * ((n : ℝ) / Real.log (2 * (n : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hm1.trans hmn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hlog2m_lb : (1 / 2 : ℝ) ≤ Real.log (2 * (m : ℝ)) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]))
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hsqrt_le_div : Real.sqrt (n : ℝ) ≤ 2 * ((n : ℝ) / Real.log (2 * (n : ℝ))) := by
    have hlog_ub : Real.log (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ (2 : ℕ) := (Real.sq_sqrt hn_pos.le).symm
      rw [Real.log_mul two_ne_zero hn_pos.ne']
      have hl : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        conv_lhs => rw [hsq]
        rw [Real.log_pow]; push_cast; rfl
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      linarith [Real.log_two_lt_d9]
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [mul_div_assoc', le_div_iff₀ hlog2n_pos]
    exact (mul_le_mul_of_nonneg_left hlog_ub (Real.sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc, mul_comm (Real.sqrt (n : ℝ)) 2, mul_assoc, Real.mul_self_sqrt hn_pos.le])
  rcases le_or_gt (m : ℝ) (Real.sqrt (n : ℝ)) with hm_sq | hm_sq
  · calc (m : ℝ) / Real.log (2 * (m : ℝ))
        ≤ (m : ℝ) / (1 / 2 : ℝ) := div_le_div_of_nonneg_left hm_pos.le (by positivity) hlog2m_lb
      _ = 2 * (m : ℝ) := by ring
      _ ≤ 2 * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hm_sq two_pos.le
      _ ≤ 4 * ((n : ℝ) / Real.log (2 * (n : ℝ))) := by linarith
  · have h2n_le : 2 * (n : ℝ) ≤ (2 * (m : ℝ)) ^ (2 : ℕ) := by
      have hlt : (n : ℝ) < (m : ℝ) ^ 2 := by
        simpa [Real.sq_sqrt hn_pos.le] using
          pow_lt_pow_left₀ hm_sq (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
      nlinarith
    have hlog_cmp : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (2 * (m : ℝ)) :=
      (Real.log_le_log (by positivity) h2n_le).trans_eq (by rw [Real.log_pow]; norm_num)
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    calc (m : ℝ) / Real.log (2 * (m : ℝ))
        ≤ (n : ℝ) / (Real.log (2 * (n : ℝ)) / 2) :=
          div_le_div₀ hn_pos.le hmnR (by positivity) ((div_le_iff₀' two_pos).mpr hlog_cmp)
      _ = 2 * ((n : ℝ) / Real.log (2 * (n : ℝ))) := by field_simp [hlog2n_pos.ne']
      _ ≤ 4 * ((n : ℝ) / Real.log (2 * (n : ℝ))) := by linarith [div_pos hn_pos hlog2n_pos]

private lemma rat_denom_ge_half_of_approx {u a : ℤ} {v q : ℕ} {Q γ : ℝ}
    (hv : 1 ≤ v) (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hvQ : (v : ℝ) ≤ Q / 2)
    (hu_cop : IsCoprime u (v : ℤ)) (ha_cop : IsCoprime a (q : ℤ))
    (hγu : |γ - (u : ℝ) / (v : ℝ)| ≤ 1 / (v : ℝ) ^ 2)
    (hγa : |γ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Q)) :
    (v : ℝ) / 2 ≤ (q : ℝ) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  by_cases heq : (a : ℝ) / (q : ℝ) = (u : ℝ) / (v : ℝ)
  · have hmulZ : a * (v : ℤ) = u * (q : ℤ) := by
      exact_mod_cast (div_eq_div_iff hq_pos.ne' hv_pos.ne').mp heq
    have hqv : q = v := Nat.dvd_antisymm
      (Int.ofNat_dvd.mp (ha_cop.symm.dvd_of_dvd_mul_left ⟨u, by linarith⟩))
      (Int.ofNat_dvd.mp (hu_cop.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩))
    subst hqv; linarith
  · have hmul_ne : a * (v : ℤ) ≠ (q : ℤ) * u := fun h ↦ heq <| by
      rw [div_eq_div_iff hq_pos.ne' hv_pos.ne']
      have hR : (a : ℝ) * (v : ℝ) = (q : ℝ) * (u : ℝ) := by exact_mod_cast h
      linarith
    have hgap : 1 / ((q : ℝ) * (v : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (u : ℝ) / (v : ℝ)| := by
      have habs : (1 : ℝ) ≤ |(a : ℝ) * (v : ℝ) - (q : ℝ) * (u : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmul_ne)
      rw [div_sub_div _ _ hq_pos.ne' hv_pos.ne', abs_div, abs_of_pos (mul_pos hq_pos hv_pos)]
      exact div_le_div_of_nonneg_right habs (mul_pos hq_pos hv_pos).le
    have htri : |(a : ℝ) / (q : ℝ) - (u : ℝ) / (v : ℝ)| ≤
        1 / ((q : ℝ) * Q) + 1 / (v : ℝ) ^ 2 :=
      ((by ring_nf : |(a : ℝ) / (q : ℝ) - (u : ℝ) / (v : ℝ)| =
          |(γ - (u : ℝ) / (v : ℝ)) - (γ - (a : ℝ) / (q : ℝ))|).trans_le
        (abs_sub _ _)).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hgap.trans htri) (mul_pos hq_pos hv_pos).le
    have h1 : (q : ℝ) * (v : ℝ) * (1 / ((q : ℝ) * (v : ℝ))) = 1 := by
      field_simp [hq_pos.ne', hv_pos.ne']
    have h2 : (q : ℝ) * (v : ℝ) * (1 / ((q : ℝ) * Q) + 1 / (v : ℝ) ^ 2) =
        (v : ℝ) / Q + (q : ℝ) / (v : ℝ) := by
      field_simp [hq_pos.ne', hv_pos.ne', hQ_pos.ne']
    have hvQ_div : (v : ℝ) / Q ≤ 1 / 2 := (div_le_div_iff₀ hQ_pos two_pos).mpr (by linarith)
    have hqv_ge : 1 / 2 ≤ (q : ℝ) / (v : ℝ) := by linarith
    have hqv_mul := (div_le_div_iff₀ two_pos hv_pos).mp hqv_ge
    linarith

/-- **Effective Montgomery–Vaughan minor-arc bound**: for every $A \ge 1$, there exists an
effective constant $C > 0$ depending only on $A$ such that for every $f \in \mathcal{F}_A$, real
$x \ge 3$, $u \in \mathbb{Z}$, $v \in \mathbb{N}$, and real $R_0 \ge 2$ satisfying $\gcd(u, v) =
1$, $|\gamma - u/v| \le v^{-2}$, and $R_0 \le v \le x / R_0$,
$$|S_f(x, \gamma)| \le C \left(\frac{x}{\log(2x)}
  + \frac{x}{\sqrt{R_0}} (\log(2 R_0))^{3/2}\right).$$ -/
theorem exists_montgomery_vaughan_minor_arc_bound {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃x γ R₀ : ℝ⦄ ⦃u : ℤ⦄ ⦃v : ℕ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ x → 2 ≤ R₀ →
      IsCoprime u (v : ℤ) → |γ - (u : ℝ) / (v : ℝ)| ≤ 1 / (v : ℝ) ^ 2 →
      R₀ ≤ (v : ℝ) → (v : ℝ) ≤ x / R₀ →
      ‖multExpSum f x γ‖ ≤
        C * (x / Real.log (2 * x) + x / Real.sqrt R₀ * Real.log (2 * R₀) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C_rat, hCrat_pos, hCrat⟩ := exists_montgomery_vaughan_rational_bound hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set C_main : ℝ := 4800 * A + 2400 * C_rat
  refine ⟨C_main, by positivity, fun {f x γ R₀ u v} hf hx3 hR₀2 hcop happrox hRv hvxR ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hrw_R₀ : x / Real.sqrt R₀ * Real.log (2 * R₀) ^ ((3 : ℝ) / 2) = x * mvScale R₀ := by
    rw [mvScale]; ring
  rw [hrw_R₀]
  have hmvR₀_nn : 0 ≤ x * mvScale R₀ := mul_nonneg hx_pos.le (mvScale_nonneg (by linarith))
  have hxlog_nn : 0 ≤ x / Real.log (2 * x) := div_nonneg hx_pos.le hlog2x_pos.le
  rcases lt_or_ge x 64 with hx64 | hx64
  · have hlog_le : Real.log (2 * x) ≤ 7 := by
      have h2x : 2 * x ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num; linarith
      have h1 := (Real.log_le_log (by positivity) h2x).trans_eq (Real.log_pow 2 7)
      push_cast at h1; linarith [Real.log_two_lt_d9]
    have hx_le : x ≤ 7 * (x / Real.log (2 * x)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog2x_pos]; nlinarith
    have htriv := hf.norm_multExpSum_le hx1 γ
    have h7A : 7 * A ≤ C_main := by dsimp [C_main]; linarith
    calc ‖multExpSum f x γ‖
        ≤ 7 * A * (x / Real.log (2 * x)) := by nlinarith
      _ ≤ C_main * (x / Real.log (2 * x) + x * mvScale R₀) := by nlinarith
  · rcases lt_or_ge R₀ 8 with hR₀8 | hR₀8
    · have hmv_lb : (1 / 4 : ℝ) ≤ mvScale R₀ := by
        have hlog4 : 1 ≤ Real.log (2 * R₀) := by
          have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 * R₀) :=
            Real.log_le_log (by positivity) (by norm_num; linarith)
          rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
        have hrpow1 : 1 ≤ Real.log (2 * R₀) ^ ((3 : ℝ) / 2) :=
          Real.one_le_rpow hlog4 (by positivity)
        have hsqR : Real.sqrt R₀ ≤ 4 := (Real.sqrt_le_left (by positivity)).mpr (by linarith)
        have hsqR_pos : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr (by linarith)
        rw [mvScale]
        exact (div_le_div_of_nonneg_left zero_le_one hsqR_pos hsqR).trans
          (div_le_div_of_nonneg_right hrpow1 hsqR_pos.le)
      have htriv := hf.norm_multExpSum_le hx1 γ
      have h4A : 4 * A ≤ C_main := by dsimp [C_main]; linarith
      have hx_mv : x ≤ 4 * (x * mvScale R₀) := by nlinarith
      calc ‖multExpSum f x γ‖
          ≤ A * x := htriv
        _ ≤ 4 * A * (x * mvScale R₀) :=
            (mul_le_mul_of_nonneg_left hx_mv hA_pos.le).trans_eq (by ring)
        _ ≤ 4 * A * (x / Real.log (2 * x) + x * mvScale R₀) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ C_main * (x / Real.log (2 * x) + x * mvScale R₀) :=
            mul_le_mul_of_nonneg_right h4A (by positivity)
    · set n : ℕ := ⌊x⌋₊
      have hn64 : 64 ≤ n := Nat.le_floor hx64
      have hn1 : 1 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hnx : (n : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hx2n : x ≤ 2 * (n : ℝ) := by
        have hlt := Nat.lt_floor_add_one x
        change x < (n : ℝ) + 1 at hlt
        have hn64R : (64 : ℝ) ≤ n := by exact_mod_cast hn64
        linarith
      have hS_eq : multExpSum f x γ = multExpSum f (n : ℝ) γ := by
        simp [multExpSum_def, n]
      rw [hS_eq]
      set R₁ : ℝ := R₀ / 2
      have hR₁4 : 4 ≤ R₁ := by dsimp [R₁]; linarith
      have hR₁_pos : 0 < R₁ := by linarith
      have hv1 : 1 ≤ v := by
        have : (2 : ℝ) ≤ v := hR₀2.trans hRv
        exact_mod_cast (by linarith : (1 : ℝ) ≤ v)
      have hv_nR₁ : (v : ℝ) ≤ (n : ℝ) / R₁ := by
        calc (v : ℝ) ≤ x / R₀ := hvxR
          _ ≤ (2 * (n : ℝ)) / (2 * R₁) := by
              rw [show R₀ = 2 * R₁ by dsimp [R₁]; ring]
              exact div_le_div_of_nonneg_right hx2n (by positivity)
          _ = (n : ℝ) / R₁ := by ring
      set Q : ℝ := 2 * (n : ℝ) / R₁
      have hQ8 : 8 ≤ Q := by
        have hv4 : 4 ≤ (v : ℝ) := hR₁4.trans (by dsimp [R₁]; linarith [hRv])
        have hnR₁_ge4 : 4 ≤ (n : ℝ) / R₁ := hv4.trans hv_nR₁
        dsimp [Q]; rw [mul_div_assoc]; linarith
      obtain ⟨a, q, ha_cop, hq1, hqQ, hγa⟩ := exists_rat_approx_le (by linarith : 1 ≤ Q) γ
      have hq_ge : R₀ / 4 ≤ (q : ℝ) := by
        have hvQ2 : (v : ℝ) ≤ Q / 2 := hv_nR₁.trans_eq (by dsimp [Q]; ring)
        have hv2 : (v : ℝ) / 2 ≤ (q : ℝ) :=
          rat_denom_ge_half_of_approx hv1 hq1 (by linarith) hvQ2 hcop ha_cop happrox hγa
        linarith [hRv]
      have hq2 : 2 ≤ q := by exact_mod_cast (by linarith : (2 : ℝ) ≤ q)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      have hq_le_half_n : (q : ℝ) ≤ (n : ℝ) / 2 := by
        calc (q : ℝ) ≤ 2 * (n : ℝ) / R₁ := hqQ
          _ ≤ 2 * (n : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) four_pos hR₁4
          _ = (n : ℝ) / 2 := by ring
      have hqn : q ≤ n := by
        exact_mod_cast (hq_le_half_n.trans (by linarith : (n : ℝ) / 2 ≤ (n : ℝ)))
      have hnq_ge : R₀ / 4 ≤ (n : ℝ) / (q : ℝ) := by
        have h1 : R₁ / 2 ≤ (n : ℝ) / (q : ℝ) := by
          rw [div_le_div_iff₀ two_pos hq_pos]
          have hmul : (q : ℝ) * R₁ ≤ 2 * (n : ℝ) := (le_div_iff₀ hR₁_pos).mp hqQ
          linarith
        dsimp [R₁] at h1; linarith
      set α₀ : ℝ := (a : ℝ) / (q : ℝ)
      set η : ℝ := γ - α₀
      have hγ_eq : γ = α₀ + η := by dsimp [η]; ring
      have hη_bd : |η| ≤ R₁ / (2 * (q : ℝ) * (n : ℝ)) := by
        have h1 : |η| ≤ 1 / ((q : ℝ) * Q) := hγa
        refine h1.trans_eq ?_
        dsimp [Q]; field_simp [hq_pos.ne', hn_pos.ne', hR₁_pos.ne']
      have hη_inv_n : |η| ≤ 1 / (n : ℝ) := by
        refine hη_bd.trans ?_
        have hR₁_2q : R₁ ≤ 2 * (q : ℝ) := by dsimp [R₁]; linarith [hq_ge]
        calc R₁ / (2 * (q : ℝ) * (n : ℝ))
            ≤ (2 * (q : ℝ)) / (2 * (q : ℝ) * (n : ℝ)) :=
              div_le_div_of_nonneg_right hR₁_2q (by positivity)
          _ = 1 / (n : ℝ) := by field_simp [hq_pos.ne', hn_pos.ne']
      rw [hγ_eq]
      have habel := norm_multExpSum_phase_shift_le f α₀ η hn1
      have hlog_cmp_nx : (n : ℝ) / Real.log (2 * (n : ℝ)) ≤ 2 * (x / Real.log (2 * x)) := by
        have h2x_sq : 2 * x ≤ (2 * (n : ℝ)) ^ (2 : ℕ) := by
          have hn64R : (64 : ℝ) ≤ n := by exact_mod_cast hn64
          nlinarith
        have hl : Real.log (2 * x) ≤ 2 * Real.log (2 * (n : ℝ)) :=
          (Real.log_le_log (by positivity) h2x_sq).trans_eq (by rw [Real.log_pow]; norm_num)
        have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
        calc (n : ℝ) / Real.log (2 * (n : ℝ))
            ≤ x / (Real.log (2 * x) / 2) :=
              div_le_div₀ hx_pos.le hnx (by positivity) ((div_le_iff₀' two_pos).mpr hl)
          _ = 2 * (x / Real.log (2 * x)) := by field_simp [hlog2x_pos.ne']
      have hOne_le : 1 ≤ 2 * (x / Real.log (2 * x)) := by
        have hsq : Real.sqrt x ≤ 2 * (x / Real.log (2 * x)) := by
          have hl : Real.log (2 * x) ≤ 2 * Real.sqrt x := by
            rw [Real.log_mul two_ne_zero hx_pos.ne',
              show Real.log x = 2 * Real.log (Real.sqrt x) by
                conv_lhs => rw [← Real.sq_sqrt hx_pos.le]; rw [Real.log_pow]; norm_num]
            linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos), Real.log_two_lt_d9]
          rw [mul_div_assoc', le_div_iff₀ hlog2x_pos]
          exact (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)).trans_eq
            (by rw [← mul_assoc, mul_comm (Real.sqrt x) 2, mul_assoc, Real.mul_self_sqrt hx_pos.le])
        have h8 : (8 : ℝ) ≤ Real.sqrt x := by
          rw [show (8 : ℝ) = Real.sqrt 64 by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
          exact Real.sqrt_le_sqrt hx64
        linarith
      have hterm_n : ‖multExpSum f (n : ℝ) α₀‖ ≤
          C_rat * (2 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)) := by
        have hr := hCrat hf hn3 hq2 hqn ha_cop
        rw [show (n : ℝ) / Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) ^ ((3 : ℝ) / 2) =
            (n : ℝ) * mvScale (q : ℝ) by rw [mvScale]; ring,
          ← mul_mvScale_div_eq hn_pos.le hq_pos] at hr
        have hm1 : (n : ℝ) * mvScale (q : ℝ) ≤ 64 * (x * mvScale R₀) :=
          (mul_le_mul hnx (mvScale_ge_quarter_le hR₀8 hq_ge)
            (mvScale_nonneg (by linarith)) hx_pos.le).trans_eq (by ring)
        have hm2 : (n : ℝ) * mvScale ((n : ℝ) / (q : ℝ)) ≤ 64 * (x * mvScale R₀) :=
          (mul_le_mul hnx (mvScale_ge_quarter_le hR₀8 hnq_ge)
            (mvScale_nonneg (by linarith)) hx_pos.le).trans_eq (by ring)
        exact hr.trans (mul_le_mul_of_nonneg_left (by linarith) hCrat_pos.le)
      let S_lo := (Finset.Ico 1 n).filter (fun m ↦ m < max 17 q)
      let S_hi := (Finset.Ico 1 n).filter (fun m ↦ ¬ m < max 17 q)
      have hsplit_Ico : ∑ m ∈ Finset.Ico 1 n, ‖multExpSum f (m : ℝ) α₀‖ =
          (∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖) + ∑ m ∈ S_hi, ‖multExpSum f (m : ℝ) α₀‖ :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hlo_bd : |η| * ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖ ≤
          580 * A * (x / Real.log (2 * x)) := by
        rcases le_or_gt q 17 with hq17 | hq17
        · have hsub17 : S_lo ⊆ Finset.Ico 1 17 := fun m hm ↦ by
            obtain ⟨hm_Ico, hlt⟩ := Finset.mem_filter.mp hm
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm_Ico).1,
              lt_of_lt_of_le hlt (max_eq_left hq17).le⟩
          have hsum17 : ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖ ≤ 289 * A := by
            calc ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖
                ≤ ∑ m ∈ Finset.Ico (1 : ℕ) 17, ‖multExpSum f (m : ℝ) α₀‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub17 fun _ _ _ ↦ norm_nonneg _
              _ ≤ ∑ _m ∈ Finset.Ico (1 : ℕ) 17, (A * 17) := Finset.sum_le_sum fun m hm ↦ by
                  obtain ⟨hm1, hm17⟩ := Finset.mem_Ico.mp hm
                  exact (hf.norm_multExpSum_le (by exact_mod_cast hm1) α₀).trans
                    (mul_le_mul_of_nonneg_left (by exact_mod_cast hm17.le) hA_pos.le)
              _ ≤ 289 * A := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
                  norm_num; linarith
          have hp : |η| * ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖ ≤ 289 * A := by
            calc |η| * ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖
                ≤ (1 / (n : ℝ)) * (289 * A) :=
                  mul_le_mul hη_inv_n hsum17
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
              _ ≤ 1 * (289 * A) := mul_le_mul_of_nonneg_right
                  (div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le) (by positivity)
              _ = 289 * A := one_mul _
          exact hp.trans ((le_mul_of_one_le_right (by positivity) hOne_le).trans_eq (by ring)
            |>.trans (mul_le_mul_of_nonneg_right (by linarith : 578 * A ≤ 580 * A) hxlog_nn))
        · have hsubq : S_lo ⊆ Finset.Ico 1 q := fun m hm ↦ by
            obtain ⟨hm_Ico, hlt⟩ := Finset.mem_filter.mp hm
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm_Ico).1,
              lt_of_lt_of_le hlt (max_eq_right hq17.le).le⟩
          have hq_sum : ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖ ≤ A * (q : ℝ) ^ 2 := by
            calc ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖
                ≤ ∑ m ∈ Finset.Ico 1 q, ‖multExpSum f (m : ℝ) α₀‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsubq fun _ _ _ ↦ norm_nonneg _
              _ ≤ ∑ _m ∈ Finset.Ico 1 q, (A * (q : ℝ)) := Finset.sum_le_sum fun m hm ↦ by
                  obtain ⟨hm1, hmq⟩ := Finset.mem_Ico.mp hm
                  exact (hf.norm_multExpSum_le (by exact_mod_cast hm1) α₀).trans
                    (mul_le_mul_of_nonneg_left (by exact_mod_cast hmq.le) hA_pos.le)
              _ = ((Finset.Ico 1 q).card : ℝ) * (A * (q : ℝ)) := by simp
              _ ≤ (q : ℝ) * (A * (q : ℝ)) := mul_le_mul_of_nonneg_right
                  (by simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le q 1) (by positivity)
              _ = A * (q : ℝ) ^ 2 := by ring
          have hqR₁ : R₁ * (q : ℝ) ≤ 2 * (n : ℝ) := by
            have := (le_div_iff₀ hR₁_pos).mp hqQ; linarith
          have hp2 : |η| * ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖ ≤ A := by
            calc |η| * ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖
                ≤ (R₁ / (2 * (q : ℝ) * (n : ℝ))) * (A * (q : ℝ) ^ 2) :=
                  mul_le_mul hη_bd hq_sum
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
              _ = A * ((R₁ * (q : ℝ)) / (2 * (n : ℝ))) := by
                  field_simp [hq_pos.ne', hn_pos.ne']
              _ ≤ A * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr hqR₁) hA_pos.le
              _ = A := mul_one _
          exact hp2.trans ((le_mul_of_one_le_right hA_pos.le hOne_le).trans_eq (by ring)
            |>.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * A ≤ 580 * A) hxlog_nn))
      have hhi_bd : |η| * ∑ m ∈ S_hi, ‖multExpSum f (m : ℝ) α₀‖ ≤
          C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)) := by
        have hpt : ∀ m ∈ S_hi, ‖multExpSum f (m : ℝ) α₀‖ ≤
            C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)) := fun m hm ↦ by
          obtain ⟨hm_Ico, hge⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp hm_Ico
          have hm17 : 17 ≤ m := (le_max_left 17 q).trans (not_lt.mp hge)
          have hqm : q ≤ m := (le_max_right 17 q).trans (not_lt.mp hge)
          have hmn_le : m ≤ n := hmn.le
          have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn_le
          have hr := hCrat hf (by omega : 3 ≤ m) hq2 hqm ha_cop
          rw [show (m : ℝ) / Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) ^ ((3 : ℝ) / 2) =
              (m : ℝ) * mvScale (q : ℝ) by rw [mvScale]; ring] at hr
          have ht1 : (m : ℝ) / Real.log (2 * (m : ℝ)) ≤ 8 * (x / Real.log (2 * x)) :=
            (div_log_two_mul_le_four_mul hm1 hmn_le).trans (by linarith [hlog_cmp_nx])
          have ht2 : (m : ℝ) * mvScale (q : ℝ) ≤ 64 * (x * mvScale R₀) :=
            (mul_le_mul (hmnR.trans hnx) (mvScale_ge_quarter_le hR₀8 hq_ge)
              (mvScale_nonneg (by linarith)) hx_pos.le).trans_eq (by ring)
          have ht3 : Real.sqrt ((q : ℝ) * (m : ℝ)) *
                Real.log (2 * (m : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2) ≤
              64 * (x * mvScale R₀) := by
            have hmq1 : 1 ≤ (m : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqm)
            have h2mq_ge2 : 2 ≤ 2 * (m : ℝ) / (q : ℝ) := by rw [mul_div_assoc]; linarith
            have hsq_le : Real.sqrt ((q : ℝ) * (m : ℝ)) ≤ Real.sqrt ((q : ℝ) * (n : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmnR hq_pos.le)
            have hlog_le : Real.log (2 * (m : ℝ) / (q : ℝ)) ≤ Real.log (2 * (n : ℝ) / (q : ℝ)) :=
              Real.log_le_log (by linarith [h2mq_ge2])
                (div_le_div_of_nonneg_right (by linarith) hq_pos.le)
            have hlu_nn : 0 ≤ Real.log (2 * (m : ℝ) / (q : ℝ)) :=
              Real.log_nonneg (by linarith [h2mq_ge2])
            have hrpow_le : Real.log (2 * (m : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2) ≤
                Real.log (2 * (n : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow hlu_nn hlog_le (by positivity)
            calc Real.sqrt ((q : ℝ) * (m : ℝ)) *
                  Real.log (2 * (m : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2)
                ≤ Real.sqrt ((q : ℝ) * (n : ℝ)) *
                    Real.log (2 * (n : ℝ) / (q : ℝ)) ^ ((3 : ℝ) / 2) :=
                  mul_le_mul hsq_le hrpow_le (Real.rpow_nonneg hlu_nn _) (Real.sqrt_nonneg _)
              _ = (n : ℝ) * mvScale ((n : ℝ) / (q : ℝ)) :=
                  (mul_mvScale_div_eq hn_pos.le hq_pos).symm
              _ ≤ 64 * (x * mvScale R₀) :=
                  (mul_le_mul hnx (mvScale_ge_quarter_le hR₀8 hnq_ge)
                    (mvScale_nonneg (by linarith)) hx_pos.le).trans_eq (by ring)
          exact hr.trans (mul_le_mul_of_nonneg_left
            ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)) hCrat_pos.le)
        have hcard_hi : (S_hi.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
            (by simp only [Nat.card_Ico]; exact Nat.sub_le n 1)
        calc |η| * ∑ m ∈ S_hi, ‖multExpSum f (m : ℝ) α₀‖
            ≤ (1 / (n : ℝ)) * ((S_hi.card : ℝ) *
                (C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)))) :=
              mul_le_mul hη_inv_n ((Finset.sum_le_sum hpt).trans_eq (by simp))
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          _ ≤ (1 / (n : ℝ)) * ((n : ℝ) *
                (C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_hi (by positivity)) (by positivity)
          _ = C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)) := by
              field_simp [hn_pos.ne']
      have h2pi_le8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      have htail_tot : 2 * Real.pi * |η| * ∑ m ∈ Finset.Ico 1 n, ‖multExpSum f (m : ℝ) α₀‖ ≤
          8 * (580 * A * (x / Real.log (2 * x)) +
            C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀))) := by
        rw [mul_assoc, hsplit_Ico, mul_add]
        have hsum_nn : 0 ≤ |η| * ∑ m ∈ S_lo, ‖multExpSum f (m : ℝ) α₀‖ +
            |η| * ∑ m ∈ S_hi, ‖multExpSum f (m : ℝ) α₀‖ :=
          add_nonneg (mul_nonneg (abs_nonneg η) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
            (mul_nonneg (abs_nonneg η) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        exact mul_le_mul h2pi_le8 (add_le_add hlo_bd hhi_bd) hsum_nn (by positivity)
      calc ‖multExpSum f (n : ℝ) (α₀ + η)‖
          ≤ C_rat * (2 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)) +
              8 * (580 * A * (x / Real.log (2 * x)) +
                C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀))) :=
            habel.trans (add_le_add hterm_n htail_tot)
        _ ≤ C_main * (x / Real.log (2 * x) + x * mvScale R₀) := by
            dsimp [C_main]
            have : 0 ≤ A * (x / Real.log (2 * x)) := mul_nonneg hA_pos.le hxlog_nn
            have : 0 ≤ A * (x * mvScale R₀) := mul_nonneg hA_pos.le hmvR₀_nn
            have : 0 ≤ C_rat * (x / Real.log (2 * x)) := mul_nonneg hCrat_pos.le hxlog_nn
            have : 0 ≤ C_rat * (x * mvScale R₀) := mul_nonneg hCrat_pos.le hmvR₀_nn
            linarith [show C_rat * (2 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀)) +
                8 * (580 * A * (x / Real.log (2 * x)) +
                  C_rat * (8 * (x / Real.log (2 * x)) + 128 * (x * mvScale R₀))) =
              4640 * (A * (x / Real.log (2 * x))) + 66 * (C_rat * (x / Real.log (2 * x))) +
                1152 * (C_rat * (x * mvScale R₀)) by ring,
              show (4800 * A + 2400 * C_rat) * (x / Real.log (2 * x) + x * mvScale R₀) =
                4800 * (A * (x / Real.log (2 * x))) + 4800 * (A * (x * mvScale R₀)) +
                  2400 * (C_rat * (x / Real.log (2 * x))) +
                  2400 * (C_rat * (x * mvScale R₀)) by ring]

end Papers.arxiv_2609_11070

