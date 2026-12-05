module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rutschmann, "Small and Large
   Quasi-Kernels in General Digraphs", arXiv:2610.29659, https://arxiv.org/abs/2610.29659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29659.RecursiveBounds

/-!
# Iterated Recursive Bound and the `n^{2/3} / ln^{2/3} n` Large Quasi-Kernel Bound

This module completes Section 3.1 of Rutschmann's paper (`arxiv.tex`)
under standard Lean axioms, building on `Papers.arxiv_2610_29659.RecursiveBounds`:

1. **Iterated recursive bound**: Proposition 1(6) (`extendableVertBound_ge_iterated`) and the
   complete packaged Proposition 1 (`\label{prop:recursive_bounds}`, `recursive_bounds`).
2. **Main large quasi-kernel theorem**: Theorem 1 (`\label{theo:main_large}`, `main_large`),
   proving that every finite loopless digraph `D` on `n ≥ 2` vertices admits a quasi-kernel `Q`
   with `|N^+[Q]| ≥ 0.2917 * n^{2/3} / (ln n)^{2/3}`.

## Main declarations

- `Papers.arxiv_2610_29659.extendableVertBound_ge_iterated`
- `Papers.arxiv_2610_29659.recursive_bounds`
- `Papers.arxiv_2610_29659.main_large`

## Source correspondence

- `arxiv.tex` (Section 3.1, lines 186–188, 319, 439–533):
  - `\label{prop:recursive_bounds}` (6): `extendableVertBound_ge_iterated`, `recursive_bounds`.
  - `\label{theo:main_large}`: `main_large`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29659

open scoped ENNReal

/-! ### 1. Proposition 1(6): Iterated Exponential-Amplification Bound -/

section IteratedBound

private lemma coe_ennreal_enat_of_ne_top {x : ℕ∞} (hx : x ≠ ⊤) :
    ((x : ℝ≥0∞) : EReal) = ((x.toNat : ℝ) : EReal) := by
  have hx_eq : x = (x.toNat : ℕ∞) := (ENat.natCast_toNat hx).symm
  conv_lhs => rw [hx_eq]
  norm_cast

private lemma coe_ennreal_enat_top : (((⊤ : ℕ∞) : ℝ≥0∞) : EReal) = ⊤ := by
  rw [ENat.toENNReal_top, EReal.coe_ennreal_top]

private lemma exp_bound_four_lt {x ub : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hub : (∑ m ∈ Finset.range 4, x ^ m / m.factorial) +
      x ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) < ub) :
    Real.exp x < ub :=
  (Real.exp_bound' hx0 hx1 (n := 4) (by norm_num)).trans_lt hub

private lemma exp_eight_lt_self_pow (m : ℕ) (hm2 : 2 ≤ m) (hm26 : m ≤ 26) :
    Real.exp m < (m : ℝ) ^ 8 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexpm : Real.exp m = (Real.exp 1) ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * 1 by simp, Real.exp_nat_mul]
  rw [hexpm]
  have hpow : (Real.exp 1) ^ m ≤ (2.7182818286 : ℝ) ^ m :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp1.le m
  refine hpow.trans_lt ?_
  interval_cases m <;> norm_num

private lemma log_div_lt_eight_of_le_26 {m : ℕ} (hm2 : 2 ≤ m) (hm26 : m ≤ 26) :
    (m : ℝ) / Real.log m < 8 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [div_lt_iff₀ hlog_pos, ← Real.exp_lt_exp,
    show (8 : ℝ) * Real.log m = ((8 : ℕ) : ℝ) * Real.log m by norm_num,
    Real.exp_nat_mul, Real.exp_log hm_pos]
  exact exp_eight_lt_self_pow m hm2 hm26

private lemma twenty_seven_le_of_eight_le_div_log {m : ℕ} (hm2 : 2 ≤ m)
    (hdiv : 8 ≤ (m : ℝ) / Real.log m) : 27 ≤ m := by
  by_contra hlt
  exact (log_div_lt_eight_of_le_26 hm2 (by omega)).not_ge hdiv

private lemma delta_gt_n'_div_log {n k : ℕ} (hn3 : 3 ≤ n) (hk1 : 1 ≤ k)
    (hn'_ge : 27 ≤ ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊) :
    let x : ℝ := (1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)
    let n' : ℕ := ⌈x⌉₊
    (n' : ℝ) / Real.log n' < ((n : ℝ) - x) / (2 * (k : ℝ)) := by
  intro x n'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_gt1 : 1 < Real.log n := by
    rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3)
  have hbase_pos : 0 < 1 - 1 / Real.log n := sub_pos.mpr ((div_lt_one hlogn_pos).mpr hlogn_gt1)
  have hbase_lt1 : 1 - 1 / Real.log n < 1 := by linarith [show 0 < 1 / Real.log n by positivity]
  have hx_gt26 : (26 : ℝ) < x := by
    have h26 : (26 : ℕ) < ⌈x⌉₊ := by
      have : 27 ≤ n' := hn'_ge
      change 27 ≤ ⌈x⌉₊ at this
      omega
    exact_mod_cast Nat.lt_ceil.mp h26
  have hx_pos : 0 < x := by linarith
  have hs_gt : (13 / 4 : ℝ) < Real.log x := by
    rw [← Real.exp_lt_exp, Real.exp_log hx_pos]
    have hpow4 : (Real.exp (13 / 4 : ℝ)) ^ 4 < (26 : ℝ) ^ 4 := by
      have hexp13 : (Real.exp (13 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 13 := by
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (13 / 4 : ℝ) = (13 : ℕ) * 1 by norm_num,
          Real.exp_nat_mul]
      rw [hexp13]
      have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h13 : (2.7182818286 : ℝ) ^ 13 < (26 : ℝ) ^ 4 := by norm_num
      exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)).trans h13
    have hlt26 : Real.exp (13 / 4 : ℝ) < 26 := by
      by_contra hge
      push Not at hge
      linarith [pow_le_pow_left₀ (by norm_num) hge 4]
    exact hlt26.trans hx_gt26
  let s : ℝ := Real.log x
  let L : ℝ := Real.log n
  have hx_lt_n : x < (n : ℝ) := by
    have hpow_lt1 : (1 - 1 / L) ^ (2 * k) < 1 := pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega)
    simpa only [one_mul] using mul_lt_mul_of_pos_right hpow_lt1 hn_pos
  let u : ℝ := L - s
  have hu_pos : 0 < u := sub_pos.mpr (Real.log_lt_log hx_pos hx_lt_n)
  have hu_exp : (n : ℝ) = x * Real.exp u := by
    rw [show u = Real.log n - Real.log x by rfl, Real.exp_sub, Real.exp_log hn_pos,
      Real.exp_log hx_pos]
    field_simp
  have h2k_lt : 2 * (k : ℝ) < (s + u) * u := by
    have hadd1 : 1 - 1 / L < Real.exp (-1 / L) := by
      rw [show 1 - 1 / L = -1 / L + 1 by ring]
      exact Real.add_one_lt_exp (by positivity)
    have hpow_lt : (1 - 1 / L) ^ (2 * k) < (Real.exp (-1 / L)) ^ (2 * k) :=
      pow_lt_pow_left₀ hadd1 hbase_pos.le (by omega)
    have hexp_eq : (Real.exp (-1 / L)) ^ (2 * k) = Real.exp (-(2 * (k : ℝ)) / L) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp_eq] at hpow_lt
    have hx_div : x / (n : ℝ) = (1 - 1 / L) ^ (2 * k) := by
      dsimp only [x, L]
      field_simp
    have hlog_div : Real.log (x / (n : ℝ)) < -(2 * (k : ℝ)) / L := by
      rw [← Real.exp_lt_exp, Real.exp_log (div_pos hx_pos hn_pos), hx_div]
      exact hpow_lt
    have hlog_sub : Real.log (x / (n : ℝ)) = -u := by
      rw [Real.log_div hx_pos.ne' hn_pos.ne']
      change s - L = -(L - s)
      ring
    rw [hlog_sub, show L = s + u by change L = s + (L - s); ring] at hlog_div
    have hsu_pos : 0 < s + u := by linarith
    have hmul := mul_lt_mul_of_pos_right hlog_div hsu_pos
    have hsimp : -(2 * (k : ℝ)) / (s + u) * (s + u) = -(2 * (k : ℝ)) := by field_simp
    rw [hsimp] at hmul
    linarith
  have hexp_u_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_s_ge : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ x := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ s by linarith) 4
    rw [Real.exp_log hx_pos] at hsum
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hsu_pos : 0 < s + u := by linarith
  have hs_pos : 0 < s := by linarith
  have hpoly_ineq : u * (x * (s / 2 - 1) - 1) ≥ s := by
    let t : ℝ := s - 13 / 4
    have ht : 0 < t := by dsimp only [t]; linarith
    have hs_eq : s = 13 / 4 + t := by dsimp only [t]; ring
    have hP_pos : 0 < s / 2 - 1 := by linarith
    have hxs_ge :
        (1 + s + s ^ 2 / 2 + s ^ 3 / 6) * (s / 2 - 1) - 1 ≤ x * (s / 2 - 1) - 1 := by
      have hmul := mul_le_mul_of_nonneg_right hexp_s_ge hP_pos.le
      linarith
    by_cases hu1 : u ≤ 1
    · have h2_lt : 2 < (s + 1) * u := by
        have h1 : 2 ≤ 2 * (k : ℝ) := by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
        have h2 : (s + u) * u ≤ (s + 1) * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
        linarith
      have hQ1 : s * (s + 1) ≤ 2 * ((1 + s + s ^ 2 / 2 + s ^ 3 / 6) * (s / 2 - 1) - 1) := by
        have hpos :
            0 ≤ 4997 / 1536 + (59 / 3) * t + (179 / 16) * t ^ 2 + (7 / 3) * t ^ 3 +
              (1 / 6) * t ^ 4 := by
          positivity
        have hid :
            2 * ((1 + (13 / 4 + t) + (13 / 4 + t) ^ 2 / 2 + (13 / 4 + t) ^ 3 / 6) *
                  ((13 / 4 + t) / 2 - 1) - 1) -
                (13 / 4 + t) * ((13 / 4 + t) + 1) =
              4997 / 1536 + (59 / 3) * t + (179 / 16) * t ^ 2 + (7 / 3) * t ^ 3 +
                (1 / 6) * t ^ 4 := by
          ring
        rw [hs_eq]
        linarith
      have hQ1_x : s * (s + 1) ≤ 2 * (x * (s / 2 - 1) - 1) := by linarith
      have hprod : s * ((s + 1) * u) ≤ 2 * (u * (x * (s / 2 - 1) - 1)) := by
        have hmul := mul_le_mul_of_nonneg_right hQ1_x hu_pos.le
        linarith
      have h2s : 2 * s < s * ((s + 1) * u) := by
        have hmul := mul_lt_mul_of_pos_left h2_lt hs_pos
        linarith
      linarith
    · have hu_ge1 : 1 ≤ u := le_of_not_ge hu1
      have hQ2 : s ≤ (1 + s + s ^ 2 / 2 + s ^ 3 / 6) * (s / 2 - 1) - 1 := by
        have hpos :
            0 ≤ 16229 / 3072 + (151 / 12) * t + (195 / 32) * t ^ 2 + (7 / 6) * t ^ 3 +
              (1 / 12) * t ^ 4 := by
          positivity
        have hid :
            ((1 + (13 / 4 + t) + (13 / 4 + t) ^ 2 / 2 + (13 / 4 + t) ^ 3 / 6) *
                  ((13 / 4 + t) / 2 - 1) - 1) -
                (13 / 4 + t) =
              16229 / 3072 + (151 / 12) * t + (195 / 32) * t ^ 2 + (7 / 6) * t ^ 3 +
                (1 / 12) * t ^ 4 := by
          ring
        rw [hs_eq]
        linarith
      have hQx : s ≤ x * (s / 2 - 1) - 1 := by linarith
      have hmul : s * 1 ≤ (x * (s / 2 - 1) - 1) * u :=
        mul_le_mul hQx hu_ge1 (by norm_num) (by linarith)
      linarith
  have hmid : (x + 1) / s ≤ x * (1 + u / 2) / (s + u) := by
    rw [div_le_div_iff₀ hs_pos hsu_pos]
    linarith
  have hΔ_gt : x * (1 + u / 2) / (s + u) < ((n : ℝ) - x) / (2 * (k : ℝ)) := by
    have hnum_ge : x * (u * (1 + u / 2)) ≤ (n : ℝ) - x := by
      rw [hu_exp]
      have hmul := mul_le_mul_of_nonneg_left hexp_u_ge hx_pos.le
      linarith
    have hnum_pos : 0 < x * (u * (1 + u / 2)) := by positivity
    calc
      x * (1 + u / 2) / (s + u) = x * (u * (1 + u / 2)) / ((s + u) * u) := by field_simp
      _ < x * (u * (1 + u / 2)) / (2 * (k : ℝ)) :=
        div_lt_div_of_pos_left hnum_pos (by positivity) h2k_lt
      _ ≤ ((n : ℝ) - x) / (2 * (k : ℝ)) := div_le_div_of_nonneg_right hnum_ge (by positivity)
  have hn'_lt : (n' : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hlogn'_ge : s ≤ Real.log n' := Real.log_le_log hx_pos (Nat.le_ceil x)
  have hn'_div_le : (n' : ℝ) / Real.log n' < (x + 1) / s :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs_pos hlogn'_ge).trans_lt
      (div_lt_div_of_pos_right hn'_lt hs_pos)
  exact hn'_div_le.trans (hmid.trans_lt hΔ_gt)

private lemma iterated_rec_step {A : ℕ} (hA : 0 < A)
    {m₀ m₁ m₂ n' : ℕ} (hfin₀ : extendableVertBound A m₀ ≠ ⊤)
    (hm₀₁ : m₁ ≤ m₀) (hm₁₂ : m₂ ≤ m₁) (hn'_le : n' ≤ m₂) (hn'_ge : 27 ≤ n')
    (h4A_lt : 4 * A < n') {B Δ : ℝ} (hΔ_gt : (n' : ℝ) / Real.log n' < Δ)
    (hΔ_le₀₁ : Δ < (m₀ : ℝ) - (m₁ : ℝ) + 1) (hΔ_le₁₂ : Δ < (m₁ : ℝ) - (m₂ : ℝ) + 1)
    (hB_def : B = (n' : ℝ) ^ 2 / (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2)) :
    B * (((extendableVertBound A m₂).toNat : ℝ) - 2 * (A : ℝ)) ≤
      ((extendableVertBound A m₀).toNat : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
  have hlog_pos : 0 < Real.log n' := Real.log_pos (by exact_mod_cast (by omega : 1 < n'))
  let F : ℕ → ℕ := fun m ↦ (extendableVertBound A m).toNat
  let G : ℕ → ℕ := fun m ↦ (extendableOutDegBound A m).toNat
  have htop_f₁ : extendableVertBound A m₁ ≠ ⊤ := extendableVertBound_ne_top_of_le hm₀₁ hfin₀
  have htop_f₂ : extendableVertBound A m₂ ≠ ⊤ :=
    extendableVertBound_ne_top_of_le (hm₁₂.trans hm₀₁) hfin₀
  have htop_g₁ : extendableOutDegBound A m₁ ≠ ⊤ :=
    extendableOutDegBound_ne_top_of_le (by omega) le_rfl htop_f₁
  have hquot_lt : ∀ {a b : ℕ}, b ≤ a → Δ < (a : ℝ) - (b : ℝ) + 1 →
      (n' : ℝ) / ((A : ℝ) * Real.log n') < (((a - b) / A + 1 : ℕ) : ℝ) := by
    intro a b hba hΔ_ab
    have hmod : a - b + 1 ≤ ((a - b) / A + 1) * A := by
      have hd := Nat.div_add_mod (a - b) A
      have hm := Nat.mod_lt (a - b) hA
      have hr : ((a - b) / A + 1) * A = A * ((a - b) / A) + A := by ring
      omega
    have h1 : Δ < ((((a - b) / A + 1 : ℕ) : ℝ)) * (A : ℝ) := by
      have hcast : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by rw [Nat.cast_sub hba]
      have h2 : ((a - b + 1 : ℕ) : ℝ) ≤ ((((a - b) / A + 1) * A : ℕ) : ℝ) := by exact_mod_cast hmod
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hdiv := hΔ_gt.trans h1
    rw [div_lt_iff₀ (mul_pos hA_pos hlog_pos)]
    rw [div_lt_iff₀ hlog_pos] at hdiv
    linarith
  -- Step 1: F m₀ ≥ (n' / (A * log n')) * G m₁
  let r₁ : ℕ := (m₀ - m₁) / A
  have hr₁A_le : r₁ * A ≤ m₀ - m₁ := Nat.div_mul_le_self (m₀ - m₁) A
  have hr₁_rem : (r₁ + 1) * A < m₀ := by
    have : 4 * A < m₁ := by omega
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hstep1_nat : (r₁ + 1) * G m₁ ≤ F m₀ := by
    have hmul_enat := extendableVertBound_ge_mul_outDegBound hA hr₁_rem
    have hmono := extendableOutDegBound_mono A (by omega : m₁ ≤ m₀ - r₁ * A)
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_mul, ENat.natCast_toNat htop_g₁,
      ENat.natCast_toNat hfin₀]
    exact (mul_le_mul_right hmono _).trans hmul_enat
  have hstep1_real : ((n' : ℝ) / ((A : ℝ) * Real.log n')) * (G m₁ : ℝ) ≤ (F m₀ : ℝ) :=
    (mul_le_mul_of_nonneg_right (hquot_lt hm₀₁ hΔ_le₀₁).le (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hstep1_nat)
  -- Step 2: G m₁ ≥ (n' / (2 * A * log n')) * (F m₂ / (2 * A))
  let q₂ : ℕ := (m₁ - m₂) / A
  let R₂ : ℕ := q₂ + 1
  have hR₂_pos : 1 ≤ R₂ := Nat.le_add_left 1 q₂
  have hR₂_sub : (R₂ - 1) * A ≤ m₁ - m₂ := by
    change q₂ * A ≤ m₁ - m₂; exact Nat.div_mul_le_self _ _
  have hR₂_rem : (R₂ - 1) * A < m₁ := by omega
  have hnat_le₂ : (R₂ * (F m₂ / (2 * A)) + 1) / 2 ≤ G m₁ := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop_g₁]
    exact natCast_le_extendableOutDegBound_of_rem hA hR₂_pos hR₂_rem (by omega) htop_f₂
  have hstep2_real :
      ((n' : ℝ) / (2 * (A : ℝ) * Real.log n')) * ((F m₂ / (2 * A) : ℕ) : ℝ) ≤ (G m₁ : ℝ) := by
    have h1 : (R₂ * (F m₂ / (2 * A)) : ℕ) ≤ 2 * G m₁ := by omega
    have h2 : ((R₂ : ℝ) * ((F m₂ / (2 * A) : ℕ) : ℝ)) / 2 ≤ (G m₁ : ℝ) := by
      have h3 : (R₂ : ℝ) * ((F m₂ / (2 * A) : ℕ) : ℝ) ≤ 2 * (G m₁ : ℝ) := by exact_mod_cast h1
      linarith
    have hR₂_ge : (n' : ℝ) / ((A : ℝ) * Real.log n') < (R₂ : ℝ) := hquot_lt hm₁₂ hΔ_le₁₂
    calc
      ((n' : ℝ) / (2 * (A : ℝ) * Real.log n')) * ((F m₂ / (2 * A) : ℕ) : ℝ)
          = (((n' : ℝ) / ((A : ℝ) * Real.log n')) * ((F m₂ / (2 * A) : ℕ) : ℝ)) / 2 := by ring
      _ ≤ ((R₂ : ℝ) * ((F m₂ / (2 * A) : ℕ) : ℝ)) / 2 := by gcongr
      _ ≤ (G m₁ : ℝ) := h2
  have hdiv_ge : ((F m₂ : ℝ) - 2 * (A : ℝ)) / (2 * (A : ℝ)) ≤ ((F m₂ / (2 * A) : ℕ) : ℝ) := by
    have hlt : F m₂ < (F m₂ / (2 * A) + 1) * (2 * A) := by
      have hd := Nat.div_add_mod (F m₂) (2 * A)
      have hm := Nat.mod_lt (F m₂) (by omega : 0 < 2 * A)
      have hr : (F m₂ / (2 * A) + 1) * (2 * A) = (2 * A) * (F m₂ / (2 * A)) + (2 * A) := by ring
      omega
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (A : ℝ))]
    have hlt_r : (F m₂ : ℝ) < (((F m₂ / (2 * A) : ℕ) : ℝ) + 1) * (2 * (A : ℝ)) := by
      exact_mod_cast hlt
    linarith
  have hprod_ge : B * ((F m₂ : ℝ) - 2 * (A : ℝ)) ≤
      ((n' : ℝ) / ((A : ℝ) * Real.log n')) *
        (((n' : ℝ) / (2 * (A : ℝ) * Real.log n')) * ((F m₂ / (2 * A) : ℕ) : ℝ)) := by
    have hcoef :
        ((n' : ℝ) / ((A : ℝ) * Real.log n')) *
          (((n' : ℝ) / (2 * (A : ℝ) * Real.log n')) *
            (((F m₂ : ℝ) - 2 * (A : ℝ)) / (2 * (A : ℝ)))) =
        B * ((F m₂ : ℝ) - 2 * (A : ℝ)) := by
      rw [hB_def]; field_simp; ring
    rw [← hcoef]
    gcongr
  exact hprod_ge.trans ((mul_le_mul_of_nonneg_left hstep2_real (by positivity)).trans hstep1_real)

private lemma hn_ge_three_of_iterated_hB {A n k : ℕ} (hk_pos : 0 < k)
    (hB : (2 : ℝ) ≤ (⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ) ^ 2 /
      (4 * (A : ℝ) ^ 3 * (Real.log ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊) ^ 2)) :
    2 ≤ ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ ∧ 3 ≤ n := by
  let n' : ℕ := ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊
  have hlogn'_ne : Real.log n' ≠ 0 := by
    intro h0
    have hB0 : (n' : ℝ) ^ 2 / (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2) = 0 := by simp [h0]
    change (2 : ℝ) ≤ (n' : ℝ) ^ 2 / (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2) at hB
    linarith
  have hn'2 : 2 ≤ n' := by
    by_contra hlt
    have hn'_le1 : n' ≤ 1 := by omega
    interval_cases h : n'
    · exact hlogn'_ne (by simpa only [h, Nat.cast_zero] using Real.log_zero)
    · exact hlogn'_ne (by simpa only [h, Nat.cast_one] using Real.log_one)
  refine ⟨hn'2, ?_⟩
  dsimp only [n'] at hn'2
  clear hlogn'_ne n'
  by_contra hlt
  have hn2 : n ≤ 2 := by omega
  interval_cases n
  · simp at hn'2
  · simp at hn'2
  · have hlog2_gt : (2 / 3 : ℝ) < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
    have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      exact Real.exp_one_gt_two
    have habs : |1 - 1 / Real.log ((2 : ℕ) : ℝ)| < 1 / 2 := by
      have h1 : 1 < 1 / Real.log (2 : ℝ) := (one_lt_div (by linarith)).mpr hlog2_lt1
      have h2 : 1 / Real.log (2 : ℝ) < 3 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      norm_num at *
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpow_le : (1 - 1 / Real.log ((2 : ℕ) : ℝ)) ^ (2 * k) < (1 / 2 : ℝ) := by
      have h1 : |1 - 1 / Real.log ((2 : ℕ) : ℝ)| ^ (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (abs_nonneg _) habs.le (2 * k)
      have h2 : (1 / 2 : ℝ) ^ (2 * k) < (1 / 2 : ℝ) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hsq : |1 - 1 / Real.log ((2 : ℕ) : ℝ)| ^ (2 * k) =
          (1 - 1 / Real.log ((2 : ℕ) : ℝ)) ^ (2 * k) := by
        have heven : Even (2 * k) := even_two_mul k
        rw [← heven.pow_abs (1 - 1 / Real.log ((2 : ℕ) : ℝ))]
      linarith [h1, h2]
    have hx_le1 : (1 - 1 / Real.log ((2 : ℕ) : ℝ)) ^ (2 * k) * ((2 : ℕ) : ℝ) ≤ (1 : ℕ) := by
      norm_num at *
      linarith
    have hn'_le1 : ⌈(1 - 1 / Real.log ((2 : ℕ) : ℝ)) ^ (2 * k) * ((2 : ℕ) : ℝ)⌉₊ ≤ 1 :=
      Nat.ceil_le.mpr hx_le1
    omega

/-- Proposition 1(6): for `0 < A`, `k : ℕ`, and `n' := ⌈(1 - 1 / ln n)^(2k) * n⌉`, if
`B := n'^2 / (4 * A^3 * (ln n')^2) ≥ 2`, then `B^k * (f(n') - 4 * A) + 4 * A ≤ f(n)` in `EReal`. -/
theorem extendableVertBound_ge_iterated {A : ℕ} (hA : 0 < A) {n k : ℕ}
    (hB : (2 : ℝ) ≤ (⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ) ^ 2 /
      (4 * (A : ℝ) ^ 3 * (Real.log ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊) ^ 2)) :
    ((((⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ) ^ 2 /
        (4 * (A : ℝ) ^ 3 * (Real.log ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊) ^ 2)) ^ k : ℝ) :
        EReal) *
        (((extendableVertBound A ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ≥0∞) : EReal) -
          ((4 * A : ℕ) : EReal)) +
        ((4 * A : ℕ) : EReal) ≤
      ((extendableVertBound A n : ℝ≥0∞) : EReal) := by
  let x : ℝ := (1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)
  let n' : ℕ := ⌈x⌉₊
  let B : ℝ := (n' : ℝ) ^ 2 / (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2)
  change (B ^ k : ℝ) * (((extendableVertBound A n' : ℝ≥0∞) : EReal) - ((4 * A : ℕ) : EReal)) +
      ((4 * A : ℕ) : EReal) ≤ ((extendableVertBound A n : ℝ≥0∞) : EReal)
  change (2 : ℝ) ≤ B at hB
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hn'_eq : n' = n := by
      change ⌈(1 - 1 / Real.log n) ^ (2 * 0) * (n : ℝ)⌉₊ = n
      simp
    rw [pow_zero, EReal.coe_one, one_mul, hn'_eq]
    by_cases htop : extendableVertBound A n = ⊤
    · rw [htop, coe_ennreal_enat_top]
      exact le_top
    · rw [coe_ennreal_enat_of_ne_top htop]
      have h4A_cast : ((4 * A : ℕ) : EReal) = ((4 * (A : ℝ) : ℝ) : EReal) := by norm_cast
      rw [h4A_cast, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · by_cases htop : extendableVertBound A n = ⊤
    · rw [htop, coe_ennreal_enat_top]
      exact le_top
    · obtain ⟨hn'2, hn3⟩ := hn_ge_three_of_iterated_hB hk_pos hB
      change 2 ≤ n' at hn'2
      have hA2 : 2 ≤ A := by
        by_contra hlt
        have hA1 : A = 1 := by omega
        subst hA1
        obtain ⟨m₀, D, hm₀, hD, hQA⟩ := exists_valid_digraph_of_extendableVertBound_ne_top htop
        obtain ⟨Q, hQ, hsqrt⟩ := large_root_n hD
        have hm₀_real : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hn3.trans hm₀
        have h1_lt_sqrt : (1 : ℝ) < Real.sqrt (Nat.card (Fin m₀)) := by
          rw [Nat.card_fin, ← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        have hQ_le : ((D.closedOutImage Q).ncard : ℝ) ≤ 1 := by exact_mod_cast hQA Q hQ
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn_gt1 : 1 < Real.log n := by
        rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
        exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3)
      have hbase_pos : 0 < 1 - 1 / Real.log n := sub_pos.mpr ((div_lt_one hlogn_pos).mpr hlogn_gt1)
      have hbase_lt1 : 1 - 1 / Real.log n < 1 := by linarith [show 0 < 1 / Real.log n by positivity]
      have hx_pos : 0 < x := by positivity
      have hx_lt_n : x < (n : ℝ) := by
        have hpow_lt1 : (1 - 1 / Real.log n) ^ (2 * k) < 1 :=
          pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega)
        simpa only [one_mul] using mul_lt_mul_of_pos_right hpow_lt1 hn_pos
      have hn'_le_n : n' ≤ n := Nat.ceil_le.mpr hx_lt_n.le
      have hlogn'_pos : 0 < Real.log n' := Real.log_pos (by exact_mod_cast (by omega : 1 < n'))
      have hB_mul : 2 * (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2) ≤ (n' : ℝ) ^ 2 := by
        rwa [le_div_iff₀ (by positivity)] at hB
      have hA_real : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      have hdiv_ge8 : 8 ≤ (n' : ℝ) / Real.log n' := by
        have hpow3 : (8 : ℝ) ≤ (A : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hA_real 3
          norm_num at this ⊢
          exact this
        have h64 : (64 : ℝ) ≤ 2 * (4 * (A : ℝ) ^ 3) := by linarith
        have h2 : 64 * (Real.log n') ^ 2 ≤ 2 * (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2) := by
          nlinarith [sq_nonneg (Real.log n')]
        have hsq64 : (64 : ℝ) ≤ ((n' : ℝ) / Real.log n') ^ 2 := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          exact h2.trans hB_mul
        have hdiv_nn : 0 ≤ (n' : ℝ) / Real.log n' := div_nonneg (Nat.cast_nonneg _) hlogn'_pos.le
        nlinarith
      have hn'_ge27 : 27 ≤ n' := twenty_seven_le_of_eight_le_div_log hn'2 hdiv_ge8
      have h4A_lt_n' : 4 * A < n' := by
        have hlog27 : (1 : ℝ) < Real.log n' := by
          rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
          exact Real.exp_one_lt_three.trans_le (by exact_mod_cast (by omega : 3 ≤ n'))
        have h16_le : (4 * (A : ℝ)) ^ 2 ≤ 8 * (A : ℝ) ^ 3 := by
          have hA2_pos : 0 < (A : ℝ) ^ 2 := by positivity
          nlinarith
        have hlog_sq : 1 < (Real.log n') ^ 2 := by nlinarith
        have hprod : 8 * (A : ℝ) ^ 3 < 2 * (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2) := by
          have hpos : 0 < 8 * (A : ℝ) ^ 3 := by positivity
          nlinarith
        have hsq : (4 * (A : ℝ)) ^ 2 < (n' : ℝ) ^ 2 := (h16_le.trans_lt hprod).trans_le hB_mul
        have hlt_r : 4 * (A : ℝ) < (n' : ℝ) := by nlinarith
        exact_mod_cast hlt_r
      have hfin_all : ∀ m, m ≤ n → extendableVertBound A m ≠ ⊤ := fun m hm ↦
        extendableVertBound_ne_top_of_le hm htop
      have hΔ_gt := delta_gt_n'_div_log hn3 hk_pos hn'_ge27
      let Δ : ℝ := ((n : ℝ) - x) / (2 * (k : ℝ))
      let seq : ℕ → ℕ := fun j ↦ ⌈(n : ℝ) - (j : ℝ) * Δ⌉₊
      have hseq_zero : seq 0 = n := by
        change ⌈(n : ℝ) - (0 : ℕ) * Δ⌉₊ = n
        simp
      have hseq_end : seq (2 * k) = n' := by
        change ⌈(n : ℝ) - ((2 * k : ℕ) : ℝ) * (((n : ℝ) - x) / (2 * (k : ℝ)))⌉₊ = n'
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
        have hsimp : (n : ℝ) - ((2 * k : ℕ) : ℝ) * (((n : ℝ) - x) / (2 * (k : ℝ))) = x := by
          push_cast; field_simp; ring
        rw [hsimp]
      have hseq_anti : ∀ j, seq (j + 1) ≤ seq j := fun j ↦ by
        refine Nat.ceil_mono ?_
        have hΔ_pos : 0 < Δ := by
          dsimp only [Δ]; exact div_pos (sub_pos.mpr hx_lt_n) (by positivity)
        push_cast; linarith
      have hseq_le_n : ∀ j, seq j ≤ n := fun j ↦ by
        induction j with
        | zero => exact hseq_zero.le
        | succ j ih => exact (hseq_anti j).trans ih
      have hn'_le_seq : ∀ j, j ≤ 2 * k → n' ≤ seq j := fun j hj ↦ by
        rw [← hseq_end]
        have hrec : ∀ d, seq (j + d) ≤ seq j := fun d ↦ by
          induction d with
          | zero => exact le_rfl
          | succ d ihd => exact (hseq_anti (j + d)).trans ihd
        exact (by omega : j + (2 * k - j) = 2 * k) ▸ hrec (2 * k - j)
      have hseq_diff : ∀ j, j < 2 * k → Δ < (seq j : ℝ) - (seq (j + 1) : ℝ) + 1 := fun j hj ↦ by
        have hpos_j1 : 0 ≤ (n : ℝ) - ((j + 1 : ℕ) : ℝ) * Δ := by
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            push_cast; exact_mod_cast (by omega : j + 1 ≤ 2 * k)
          have hΔ_nonneg : 0 ≤ Δ := by
            dsimp only [Δ]; exact div_nonneg (sub_pos.mpr hx_lt_n).le (by positivity)
          have hprod : ((j + 1 : ℕ) : ℝ) * Δ ≤ (n : ℝ) - x := by
            calc
              ((j + 1 : ℕ) : ℝ) * Δ ≤ (2 * (k : ℝ)) * Δ := by gcongr
              _ = (n : ℝ) - x := by
                dsimp only [Δ]
                have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
                field_simp
          linarith
        have h1 : (n : ℝ) - (j : ℝ) * Δ ≤ (seq j : ℝ) := Nat.le_ceil _
        have h2 : (seq (j + 1) : ℝ) < (n : ℝ) - ((j + 1 : ℕ) : ℝ) * Δ + 1 :=
          Nat.ceil_lt_add_one hpos_j1
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hcast] at h2
        linarith
      have hrec_chain : ∀ i ≤ k,
          B ^ i * (((extendableVertBound A (seq (2 * k))).toNat : ℝ) - 4 * (A : ℝ)) + 4 * (A : ℝ) ≤
            ((extendableVertBound A (seq (2 * (k - i)))).toNat : ℝ) := by
        intro i hi
        induction i with
        | zero => simp only [pow_zero, one_mul, Nat.sub_zero]; linarith
        | succ i ih =>
          have hik : i ≤ k := by omega
          have ih' := ih hik
          let m₀ := seq (2 * (k - (i + 1)))
          let m₁ := seq (2 * (k - (i + 1)) + 1)
          let m₂ := seq (2 * (k - i))
          have hm₀₁ : m₁ ≤ m₀ := hseq_anti (2 * (k - (i + 1)))
          have hm₁₂ : m₂ ≤ m₁ := by
            have heq : 2 * (k - (i + 1)) + 1 + 1 = 2 * (k - i) := by omega
            simpa only [m₂, ← heq] using hseq_anti (2 * (k - (i + 1)) + 1)
          have hn'_m₂ : n' ≤ m₂ := hn'_le_seq (2 * (k - i)) (by omega)
          have hfin₀ : extendableVertBound A m₀ ≠ ⊤ :=
            hfin_all m₀ (hseq_le_n (2 * (k - (i + 1))))
          have hΔ₀₁ : Δ < (m₀ : ℝ) - (m₁ : ℝ) + 1 := hseq_diff (2 * (k - (i + 1))) (by omega)
          have hΔ₁₂ : Δ < (m₁ : ℝ) - (m₂ : ℝ) + 1 := by
            have heq : 2 * (k - (i + 1)) + 1 + 1 = 2 * (k - i) := by omega
            simpa only [m₂, ← heq] using hseq_diff (2 * (k - (i + 1)) + 1) (by omega)
          have hstep := iterated_rec_step hA hfin₀ hm₀₁ hm₁₂ hn'_m₂ hn'_ge27 h4A_lt_n' hΔ_gt
            hΔ₀₁ hΔ₁₂ rfl
          have hB_pos : 0 ≤ B := by linarith
          have halg :
              B ^ (i + 1) * (((extendableVertBound A (seq (2 * k))).toNat : ℝ) - 4 * (A : ℝ)) +
                  4 * (A : ℝ) ≤
                B * (((extendableVertBound A m₂).toNat : ℝ) - 2 * (A : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left ih' hB_pos
            have heq : B ^ (i + 1) = B * B ^ i := by ring
            rw [heq, mul_assoc]
            nlinarith
          exact halg.trans hstep
      have hfin_n' : extendableVertBound A n' ≠ ⊤ := hfin_all n' hn'_le_n
      rw [coe_ennreal_enat_of_ne_top htop, coe_ennreal_enat_of_ne_top hfin_n']
      have h1 := hrec_chain k le_rfl
      rw [Nat.sub_self, Nat.mul_zero, hseq_zero, hseq_end] at h1
      have h4A_cast : ((4 * A : ℕ) : EReal) = ((4 * (A : ℝ) : ℝ) : EReal) := by norm_cast
      rw [h4A_cast, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h1

/-- **Proposition 1**: complete packaged statement of all six
recursive inequalities relating `extendableVertBound` ($f$) and `extendableOutDegBound` ($g$). -/
theorem recursive_bounds {A : ℕ} (hA : 0 < A) :
    Monotone (extendableVertBound A) ∧
    Monotone (extendableOutDegBound A) ∧
    extendableVertBound A 1 = 1 ∧
    extendableOutDegBound A 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) : ℝ) : EReal) ≤
        ((extendableVertBound A n : ℝ≥0∞) : EReal)) ∧
    (∀ n : ℕ, A < n →
      extendableVertBound A (n - A) + extendableOutDegBound A n ≤ extendableVertBound A n) ∧
    (∀ n : ℕ, max 6 A < n →
      (((n : ℝ) / ((A : ℝ) * Real.log n) : ℝ) : EReal) *
          ((extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ : ℝ≥0∞) : EReal) ≤
        ((extendableVertBound A n : ℝ≥0∞) : EReal)) ∧
    (∀ n : ℕ, 3 ≤ n →
      (((n : ℝ) / (2 * (A : ℝ) * Real.log n) : ℝ) : EReal) *
          ((((ENat.toENNReal (ENat.map (fun x : ℕ ↦ x / (2 * A))
            (extendableVertBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊))) : ℝ≥0∞) : EReal)) ≤
        ((extendableOutDegBound A n : ℝ≥0∞) : EReal)) ∧
    (∀ n k : ℕ, (2 : ℝ) ≤ (⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ) ^ 2 /
        (4 * (A : ℝ) ^ 3 * (Real.log ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊) ^ 2) →
      ((((⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ) ^ 2 /
          (4 * (A : ℝ) ^ 3 * (Real.log ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊) ^ 2)) ^ k :
          ℝ) : EReal) *
          (((extendableVertBound A ⌈(1 - 1 / Real.log n) ^ (2 * k) * (n : ℝ)⌉₊ : ℝ≥0∞) : EReal) -
            ((4 * A : ℕ) : EReal)) +
          ((4 * A : ℕ) : EReal) ≤
        ((extendableVertBound A n : ℝ≥0∞) : EReal)) :=
  ⟨extendableVertBound_mono A, extendableOutDegBound_mono A, extendableVertBound_one hA,
    extendableOutDegBound_one hA, fun _ hn ↦ extendableVertBound_ge_quadratic hA hn,
    fun _ hn ↦ extendableVertBound_ge_add_outDegBound hA hn,
    fun _ hn ↦ extendableVertBound_ge_log_outDegBound hA hn,
    fun _ hn ↦ extendableOutDegBound_ge_log_vertBound hA hn,
    fun _ _ hB ↦ extendableVertBound_ge_iterated hA hB⟩

end IteratedBound

/-! ### 2. Theorem 1: Large Quasi-Kernel Bound `0.2917 * n^{2/3} / (ln n)^{2/3}` -/

section MainTheorem

private lemma log_hundred_gt : (4605 / 1000 : ℝ) < Real.log 100 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num),
    show (4605 / 1000 : ℝ) = ((4 : ℕ) : ℝ) * 1 + 605 / 1000 by norm_num,
    Real.exp_add, Real.exp_nat_mul]
  have hpow4 : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
  have h605 : Real.exp (605 / 1000 : ℝ) < 18314 / 10000 := by
    have hb := Real.exp_bound' (x := (605 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 5)
      (by norm_num)
    exact hb.trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact (mul_lt_mul' hpow4.le h605 (Real.exp_pos _).le (by positivity)).trans (by norm_num)

private lemma log_hundred_lt : Real.log 100 < 461 / 100 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num),
    show (461 / 100 : ℝ) = ((4 : ℕ) : ℝ) * 1 + 61 / 100 by norm_num,
    Real.exp_add, Real.exp_nat_mul]
  have hpow4 : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have h61 : (1833 / 1000 : ℝ) < Real.exp (61 / 100 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (61 / 100 : ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  exact (by norm_num : (100 : ℝ) < (2.7182818283 : ℝ) ^ 4 * (1833 / 1000)).trans
    (mul_lt_mul' hpow4.le h61 (by norm_num) (by positivity))

private lemma exp_four_div_sqrt3_lt :
    Real.exp (4 / Real.sqrt 3) < 1 / (4 * (2917 / 10000 : ℝ) ^ 3) := by
  have hsqrt3 : (34641 / 20000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h4_lt : 4 / Real.sqrt 3 < 80000 / 34641 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  have hrem : Real.exp (10718 / 34641 : ℝ) < 136275 / 100000 :=
    exp_bound_four_lt (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hsplit :
      Real.exp (80000 / 34641 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (10718 / 34641 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; norm_num
  have hexp2 : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
  have hub : Real.exp (80000 / 34641 : ℝ) < 1 / (4 * (2917 / 10000 : ℝ) ^ 3) := by
    rw [hsplit]
    exact (mul_lt_mul' hexp2.le hrem (Real.exp_pos _).le (by positivity)).trans (by norm_num)
  exact (Real.exp_lt_exp.mpr h4_lt).trans hub

private lemma main_large_small_n {n : ℕ} (hn2 : 2 ≤ n) (hn100 : n < 100) :
    (2917 / 10000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log n) ^ ((2 : ℝ) / 3) ≤
      Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (693 / 1000 : ℝ) < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log n := by linarith
  have hn16_lt : (n : ℝ) ^ ((1 : ℝ) / 6) < 22 / 10 := by
    refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact (by exact_mod_cast hn100 : (n : ℝ) < 100).trans (by norm_num)
  have hlog23_gt : (3 / 4 : ℝ) < (Real.log n) ^ ((2 : ℝ) / 3) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_natCast ((Real.log n) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hlog_pos.le]
    norm_num
    have hlt : (3 / 4 : ℝ) ^ 3 < (Real.log n) ^ 2 :=
      (by norm_num : (3 / 4 : ℝ) ^ 3 < (693 / 1000 : ℝ) ^ 2).trans
        (pow_lt_pow_left₀ hlog_ge (by norm_num) (by norm_num))
    norm_num at hlt; exact hlt
  have hsplit : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  rw [hsplit, div_le_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
  have h1 : (2917 / 10000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt n) ≤
      (2917 / 10000 : ℝ) * ((22 / 10 : ℝ) * Real.sqrt n) := by gcongr
  have h2 : (2917 / 10000 : ℝ) * ((22 / 10 : ℝ) * Real.sqrt n) ≤
      Real.sqrt n * (3 / 4 : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have h3 : Real.sqrt n * (3 / 4 : ℝ) ≤ Real.sqrt n * (Real.log n) ^ ((2 : ℝ) / 3) := by gcongr
  linarith

private lemma main_large_ge_100 {n A : ℕ} (hn_ge100 : 100 ≤ n) (hA_pos : 0 < A)
    (hA_lt_T : (A : ℝ) < (2917 / 10000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (Real.log n) ^ ((2 : ℝ) / 3))
    (htop_n : extendableVertBound A n ≠ ⊤) (hfn_le : (extendableVertBound A n).toNat ≤ n) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let L : ℝ := Real.log n
  have hL_gt : (4605 / 1000 : ℝ) < L :=
    log_hundred_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn_ge100))
  have hL_pos : 0 < L := by linarith
  let T : ℝ := (2917 / 10000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((2 : ℝ) / 3)
  change (A : ℝ) < T at hA_lt_T
  let k : ℕ := ⌊L / Real.sqrt 12⌋₊
  have hsqrt12_eq : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt12_lt : Real.sqrt 12 < 3465 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hk_pos : 1 ≤ k := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith)
  let x : ℝ := (1 - 1 / L) ^ (2 * k) * (n : ℝ)
  let n' : ℕ := ⌈x⌉₊
  let B : ℝ := (n' : ℝ) ^ 2 / (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2)
  have hr_exp : Real.exp (-(2 * (k : ℝ)) / (L - 1)) ≤ (1 - 1 / L) ^ (2 * k) := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hLm1_ne : L - 1 ≠ 0 := by linarith
    have hmul_one : (1 - 1 / L) * (1 + 1 / (L - 1)) = 1 := by field_simp; ring
    have hinv : (1 - 1 / L)⁻¹ = 1 + 1 / (L - 1) := (eq_inv_of_mul_eq_one_right hmul_one).symm
    have hle_exp : (1 - 1 / L)⁻¹ ≤ Real.exp (1 / (L - 1)) := by
      rw [hinv, add_comm]; exact Real.add_one_le_exp _
    have h1mL : 0 < 1 - 1 / L := sub_pos.mpr ((div_lt_one hL_pos).mpr (by linarith))
    have hbase : Real.exp (-1 / (L - 1)) ≤ 1 - 1 / L := by
      rw [neg_div, Real.exp_neg]
      exact (inv_le_comm₀ h1mL (Real.exp_pos _)).mp hle_exp
    calc Real.exp (-(2 * (k : ℝ)) / (L - 1))
        = (Real.exp (-1 / (L - 1))) ^ (2 * k) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 - 1 / L) ^ (2 * k) := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  have h2k_le : (2 * (k : ℝ)) ≤ L / Real.sqrt 3 := by
    have hk_le : (k : ℝ) ≤ L / Real.sqrt 12 := Nat.floor_le (by positivity)
    rw [hsqrt12_eq] at hk_le
    calc (2 * (k : ℝ)) ≤ 2 * (L / (2 * Real.sqrt 3)) := by linarith
      _ = L / Real.sqrt 3 := by ring
  have hcr_le : (2 * (k : ℝ)) / (L - 1) < 738 / 1000 := by
    have h1 : (2 * (k : ℝ)) / (L - 1) ≤ L / (Real.sqrt 3 * (L - 1)) := by
      rw [div_le_div_iff₀ (by linarith)
        (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith))]
      calc (2 * (k : ℝ)) * (Real.sqrt 3 * (L - 1))
          = (2 * (k : ℝ) * Real.sqrt 3) * (L - 1) := by ring
        _ ≤ L * (L - 1) := mul_le_mul_of_nonneg_right
            ((le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp h2k_le) (by linarith)
    have hL_ratio : L / (L - 1) ≤ (4605 / 1000) / (3605 / 1000) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : L / (Real.sqrt 3 * (L - 1)) ≤ (4605 / 3605) / Real.sqrt 3 := by
      rw [mul_comm (Real.sqrt 3) (L - 1), div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h3 : (4605 / 3605 : ℝ) / Real.sqrt 3 < 738 / 1000 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    linarith
  have hr_num : (1000 / 2093 : ℝ) < (1 - 1 / L) ^ (2 * k) := by
    have hexp738 : Real.exp (738 / 1000 : ℝ) < 2093 / 1000 :=
      exp_bound_four_lt (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hinv : (1000 / 2093 : ℝ) < Real.exp (-(738 / 1000 : ℝ)) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    have hle_exp : -(738 / 1000 : ℝ) ≤ -(2 * (k : ℝ)) / (L - 1) := by
      rw [neg_div]; linarith
    exact hinv.trans_le ((Real.exp_le_exp.mpr hle_exp).trans hr_exp)
  have hn'_ge : (1000 / 2093 : ℝ) * (n : ℝ) < (n' : ℝ) :=
    (mul_lt_mul_of_pos_right hr_num hn_pos).trans_le (Nat.le_ceil x)
  have hn'_le_n : n' ≤ n := Nat.ceil_le.mpr (by
    have hpow1 : (1 - 1 / L) ^ (2 * k) ≤ 1 := pow_le_one₀
      (by rw [sub_nonneg, div_le_one hL_pos]; linarith)
      (by linarith [show 0 ≤ 1 / L by positivity])
    nlinarith)
  have hn'_gt2 : 2 < (n' : ℝ) := by
    linarith [show (100 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_ge100]
  have hlogn'_pos : 0 < Real.log n' := Real.log_pos (by linarith)
  have hlogn'_le : Real.log n' ≤ L := Real.log_le_log (by linarith) (by exact_mod_cast hn'_le_n)
  have hA_cubed :
      4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2 < 4 * (2917 / 10000 : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
    have hAT3 : (A : ℝ) ^ 3 < T ^ 3 := pow_lt_pow_left₀ hA_lt_T (Nat.cast_nonneg _) (by norm_num)
    have hT3_eq : T ^ 3 = (2917 / 10000 : ℝ) ^ 3 * (n : ℝ) ^ 2 / L ^ 2 := by
      dsimp only [T]
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le]
      norm_num
    have hlog_sq : (Real.log n') ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogn'_pos.le hlogn'_le 2
    have h1 : 4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2 ≤ 4 * (A : ℝ) ^ 3 * L ^ 2 := by gcongr
    have h2 : 4 * (A : ℝ) ^ 3 * L ^ 2 < 4 * T ^ 3 * L ^ 2 := by gcongr
    rw [hT3_eq] at h2
    have hsimp : 4 * ((2917 / 10000 : ℝ) ^ 3 * (n : ℝ) ^ 2 / L ^ 2) * L ^ 2 =
        4 * (2917 / 10000 : ℝ) ^ 3 * (n : ℝ) ^ 2 := by field_simp
    linarith
  have hB_exp : Real.exp (4 / Real.sqrt 3 - 4 * (k : ℝ) / (L - 1)) ≤ B := by
    have h4_le : Real.exp (4 / Real.sqrt 3) * (4 * (2917 / 10000 : ℝ) ^ 3) < 1 :=
      (mul_lt_mul_of_pos_right exp_four_div_sqrt3_lt (by positivity)).trans_eq (by field_simp)
    have h1 : Real.exp (4 / Real.sqrt 3) * Real.exp (-(4 * (k : ℝ)) / (L - 1)) ≤
        ((1 - 1 / L) ^ (2 * k)) ^ 2 / (4 * (2917 / 10000 : ℝ) ^ 3) := by
      have hr2 : Real.exp (-(4 * (k : ℝ)) / (L - 1)) ≤ ((1 - 1 / L) ^ (2 * k)) ^ 2 := by
        rw [show -(4 * (k : ℝ)) / (L - 1) =
            ((2 : ℕ) : ℝ) * (-(2 * (k : ℝ)) / (L - 1)) by push_cast; ring,
          Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hr_exp 2
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (4 / Real.sqrt 3) * Real.exp (-(4 * (k : ℝ)) / (L - 1)) *
            (4 * (2917 / 10000 : ℝ) ^ 3)
          = (Real.exp (4 / Real.sqrt 3) * (4 * (2917 / 10000 : ℝ) ^ 3)) *
              Real.exp (-(4 * (k : ℝ)) / (L - 1)) := by ring
        _ ≤ 1 * ((1 - 1 / L) ^ (2 * k)) ^ 2 :=
            mul_le_mul h4_le.le hr2 (Real.exp_pos _).le (by norm_num)
        _ = ((1 - 1 / L) ^ (2 * k)) ^ 2 := one_mul _
    rw [← Real.exp_add, show 4 / Real.sqrt 3 + -(4 * (k : ℝ)) / (L - 1) =
        4 / Real.sqrt 3 - 4 * (k : ℝ) / (L - 1) by ring] at h1
    have h2 : ((1 - 1 / L) ^ (2 * k)) ^ 2 / (4 * (2917 / 10000 : ℝ) ^ 3) ≤ B := by
      dsimp only [B]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnp2 : x ^ 2 ≤ (n' : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil x) 2
      have hx2_eq : x ^ 2 = ((1 - 1 / L) ^ (2 * k)) ^ 2 * (n : ℝ) ^ 2 := by dsimp only [x]; ring
      calc ((1 - 1 / L) ^ (2 * k)) ^ 2 * (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2)
          ≤ ((1 - 1 / L) ^ (2 * k)) ^ 2 * (4 * (2917 / 10000 : ℝ) ^ 3 * (n : ℝ) ^ 2) := by gcongr
        _ = x ^ 2 * (4 * (2917 / 10000 : ℝ) ^ 3) := by rw [hx2_eq]; ring
        _ ≤ (n' : ℝ) ^ 2 * (4 * (2917 / 10000 : ℝ) ^ 3) := by gcongr
    exact h1.trans h2
  have hB_ge2 : (2 : ℝ) ≤ B := by
    dsimp only [B]
    rw [le_div_iff₀ (by positivity)]
    have hnp2 : ((1000 / 2093 : ℝ) * (n : ℝ)) ^ 2 ≤ (n' : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn'_ge.le 2
    have h2c : (2 : ℝ) * (4 * (2917 / 10000 : ℝ) ^ 3) ≤ (1000 / 2093 : ℝ) ^ 2 := by norm_num
    calc 2 * (4 * (A : ℝ) ^ 3 * (Real.log n') ^ 2)
        ≤ 2 * (4 * (2917 / 10000 : ℝ) ^ 3 * (n : ℝ) ^ 2) := by linarith
      _ = (2 * (4 * (2917 / 10000 : ℝ) ^ 3)) * (n : ℝ) ^ 2 := by ring
      _ ≤ (1000 / 2093 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by gcongr
      _ = ((1000 / 2093 : ℝ) * (n : ℝ)) ^ 2 := by ring
      _ ≤ (n' : ℝ) ^ 2 := hnp2
  have hBk_lb : (n : ℝ) ^ ((1 : ℝ) / 3) / (4862 / 1000 : ℝ) ≤ B ^ k := by
    have hexp_pen : Real.exp (1581 / 1000 : ℝ) < 4862 / 1000 := by
      rw [show (1581 / 1000 : ℝ) = 1 + 581 / 1000 by norm_num, Real.exp_add]
      have h581 : Real.exp (581 / 1000 : ℝ) < 17885 / 10000 :=
        exp_bound_four_lt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      exact (mul_lt_mul' Real.exp_one_lt_d9.le h581 (Real.exp_pos _).le (by positivity)).trans
        (by norm_num)
    have hLm1_ne : L - 1 ≠ 0 := by linarith
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hbase_exp : Real.exp (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))) ≤ B := by
      have h4k_le : 4 * (k : ℝ) ≤ 2 * (L / Real.sqrt 3) := by linarith
      have h1 : 4 * (k : ℝ) / (L - 1) ≤ 2 * L / (Real.sqrt 3 * (L - 1)) := by
        rw [show 2 * L / (Real.sqrt 3 * (L - 1)) = (2 * (L / Real.sqrt 3)) / (L - 1) by field_simp]
        exact div_le_div_of_nonneg_right h4k_le (by linarith)
      have h2 :
          2 * L / (Real.sqrt 3 * (L - 1)) = 2 / Real.sqrt 3 + 2 / (Real.sqrt 3 * (L - 1)) := by
        field_simp; ring
      have harg_le : 2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1)) ≤
          4 / Real.sqrt 3 - 4 * (k : ℝ) / (L - 1) := by
        calc 2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))
            = 4 / Real.sqrt 3 - (2 / Real.sqrt 3 + 2 / (Real.sqrt 3 * (L - 1))) := by ring
          _ = 4 / Real.sqrt 3 - 2 * L / (Real.sqrt 3 * (L - 1)) := by rw [← h2]
          _ ≤ 4 / Real.sqrt 3 - 4 * (k : ℝ) / (L - 1) := sub_le_sub_left h1 _
      exact (Real.exp_le_exp.mpr harg_le).trans hB_exp
    have harg_pos : 0 ≤ 2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1)) := by
      rw [sub_nonneg, div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith))
        (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hk_gt : L / (2 * Real.sqrt 3) - 1 < (k : ℝ) := by
      rw [← hsqrt12_eq]; exact Nat.sub_one_lt_floor _
    have hexp_k :
        L / 3 - 1581 / 1000 ≤ (k : ℝ) * (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))) := by
      have h1 : (L / (2 * Real.sqrt 3) - 1) * (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))) ≤
          (k : ℝ) * (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))) :=
        mul_le_mul_of_nonneg_right hk_gt.le harg_pos
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hprod :
          (L / (2 * Real.sqrt 3) - 1) * (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))) =
            L / 3 - 2 / Real.sqrt 3 - L / (3 * (L - 1)) + 2 / (Real.sqrt 3 * (L - 1)) := by
        rw [show (L / (2 * Real.sqrt 3) - 1) * (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1))) =
            L / Real.sqrt 3 ^ 2 - 2 / Real.sqrt 3 - L / (Real.sqrt 3 ^ 2 * (L - 1)) +
              2 / (Real.sqrt 3 * (L - 1)) by field_simp; ring, hsq3]
      have h2_sqrt3 : 2 / Real.sqrt 3 < 1155 / 1000 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      have h3L_pos : 0 < 3 * (L - 1) := by linarith
      have hL_term : L / (3 * (L - 1)) < 426 / 1000 := by
        rw [div_lt_iff₀ h3L_pos]; linarith
      have hdrop : 0 ≤ 2 / (Real.sqrt 3 * (L - 1)) :=
        div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      linarith
    calc (n : ℝ) ^ ((1 : ℝ) / 3) / (4862 / 1000 : ℝ)
        ≤ Real.exp (L / 3) / Real.exp (1581 / 1000) := by
          rw [show (n : ℝ) ^ ((1 : ℝ) / 3) = Real.exp (L / 3) by
            rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp only [L]; ring]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hexp_pen.le
      _ = Real.exp (L / 3 - 1581 / 1000) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp ((k : ℝ) * (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1)))) :=
          Real.exp_le_exp.mpr hexp_k
      _ = (Real.exp (2 / Real.sqrt 3 - 2 / (Real.sqrt 3 * (L - 1)))) ^ k := by
          rw [Real.exp_nat_mul]
      _ ≤ B ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hbase_exp k
  have htop_n' : extendableVertBound A n' ≠ ⊤ := extendableVertBound_ne_top_of_le hn'_le_n htop_n
  have hfnp_diff : 6 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
      ((extendableVertBound A n').toNat : ℝ) - 4 * (A : ℝ) := by
    have hn'_ge1 : 1 ≤ n' := (Nat.cast_pos (α := ℝ)).mp (by linarith)
    have hq := extendableVertBound_ge_quadratic hA_pos hn'_ge1
    rw [coe_ennreal_enat_of_ne_top htop_n', EReal.coe_le_coe_iff] at hq
    have hL43 : (75 / 10 : ℝ) < L ^ ((4 : ℝ) / 3) := by
      refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
      rw [← Real.rpow_natCast (L ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hL_pos.le]; norm_num
      have h4 : (4605 / 1000 : ℝ) ^ 4 < L ^ 4 :=
        pow_lt_pow_left₀ hL_gt (by norm_num) (by norm_num)
      linarith [show (75 / 10 : ℝ) ^ 3 < (4605 / 1000 : ℝ) ^ 4 by norm_num]
    have hL23 : (275 / 100 : ℝ) < L ^ ((2 : ℝ) / 3) := by
      refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
      rw [← Real.rpow_natCast (L ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hL_pos.le]; norm_num
      have h2 : (4605 / 1000 : ℝ) ^ 2 < L ^ 2 :=
        pow_lt_pow_left₀ hL_gt (by norm_num) (by norm_num)
      linarith [show (275 / 100 : ℝ) ^ 3 < (4605 / 1000 : ℝ) ^ 2 by norm_num]
    have hA_ub : 4 * (A : ℝ) ≤ 5 / 10 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : 4 * (A : ℝ) < 4 * T := by linarith
      have h2 : 4 * T < 4 * ((2917 / 10000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / (275 / 100 : ℝ)) := by
        dsimp only [T]; gcongr
      linarith
    have hf_lb : (65 / 10 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n' : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) := by
      have hnp2 : ((1000 / 2093 : ℝ) * (n : ℝ)) ^ 2 ≤ (n' : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hn'_ge.le 2
      have hA2_lt : (A : ℝ) ^ 2 < T ^ 2 :=
        pow_lt_pow_left₀ hA_lt_T (Nat.cast_nonneg _) (by norm_num)
      have hT2_eq :
          T ^ 2 = (2917 / 10000 : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
        dsimp only [T]; rw [div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
          ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le]
        norm_num
      have hn2_eq : (n : ℝ) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos]; norm_cast; norm_num
      have hden : 3 * (A : ℝ) ^ 2 <
          3 * ((2917 / 10000 : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)) := by
        rw [← hT2_eq]; gcongr
      rw [le_div_iff₀ (by positivity)]
      calc (65 / 10 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) * (3 * (A : ℝ) ^ 2)
          ≤ (65 / 10 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) *
              (3 * ((2917 / 10000 : ℝ) ^ 2 * (n : ℝ) ^ ((4 : ℝ) / 3) / L ^ ((4 : ℝ) / 3))) := by
            gcongr
        _ = ((65 / 10 : ℝ) * 3 * (2917 / 10000 : ℝ) ^ 2 / L ^ ((4 : ℝ) / 3)) *
              (n : ℝ) ^ 2 := by rw [hn2_eq]; ring
        _ ≤ ((65 / 10 : ℝ) * 3 * (2917 / 10000 : ℝ) ^ 2 / (75 / 10 : ℝ)) * (n : ℝ) ^ 2 := by
            gcongr
        _ ≤ (1000 / 2093 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
            have hnum : (65 / 10 : ℝ) * 3 * (2917 / 10000 : ℝ) ^ 2 / (75 / 10 : ℝ) ≤
                (1000 / 2093 : ℝ) ^ 2 := by norm_num
            gcongr
        _ ≤ (n' : ℝ) ^ 2 := by
            linarith [show ((1000 / 2093 : ℝ) * (n : ℝ)) ^ 2 =
              (1000 / 2093 : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
    linarith
  have hit := extendableVertBound_ge_iterated hA_pos (n := n) (k := k) hB_ge2
  have h4A_cast : ((4 * A : ℕ) : EReal) = ((4 * (A : ℝ) : ℝ) : EReal) := by norm_cast
  have hit_real : B ^ k * (((extendableVertBound A n').toNat : ℝ) - 4 * (A : ℝ)) + 4 * (A : ℝ) ≤
      ((extendableVertBound A n).toNat : ℝ) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_mul, EReal.coe_sub, ← h4A_cast,
      ← coe_ennreal_enat_of_ne_top htop_n, ← coe_ennreal_enat_of_ne_top htop_n']
    exact hit
  have hprod_lt : (n : ℝ) < B ^ k * (((extendableVertBound A n').toNat : ℝ) - 4 * (A : ℝ)) := by
    have h1 : (n : ℝ) < ((n : ℝ) ^ ((1 : ℝ) / 3) / (4862 / 1000 : ℝ)) *
        (6 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hrp : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlt : (n : ℝ) < (6 / (4862 / 1000 : ℝ)) * (n : ℝ) :=
        lt_mul_of_one_lt_left hn_pos (by norm_num)
      refine hlt.trans_eq ?_
      conv_lhs => rw [← hrp]
      ring
    have hBk_nn : 0 ≤ B ^ k := pow_nonneg (by linarith only [hB_ge2]) k
    have h6_nn : 0 ≤ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)
    exact h1.trans_le (mul_le_mul hBk_lb hfnp_diff h6_nn hBk_nn)
  have hfn_real : ((extendableVertBound A n).toNat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfn_le
  linarith only [hit_real, hprod_lt, hfn_real, show (0 : ℝ) ≤ 4 * (A : ℝ) by positivity]

/-- **Theorem 1**: every finite loopless digraph `D` on `n ≥ 2`
vertices admits a quasi-kernel `Q` whose closed out-neighborhood has cardinality at least
`0.2917 * n^{2/3} / (ln n)^{2/3}`. -/
theorem main_large {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hn : 2 ≤ Nat.card V) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (2917 / 10000 : ℝ) * (Nat.card V : ℝ) ^ ((2 : ℝ) / 3) /
          (Real.log (Nat.card V : ℝ)) ^ ((2 : ℝ) / 3) ≤
        ((D.closedOutImage Q).ncard : ℝ) := by
  let n : ℕ := Nat.card V
  by_cases hn100 : n < 100
  · obtain ⟨Q, hQ, hsqrt⟩ := large_root_n hD
    exact ⟨Q, hQ, (main_large_small_n hn hn100).trans hsqrt⟩
  · have hn_ge100 : 100 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let L : ℝ := Real.log n
    have hL_gt : (4605 / 1000 : ℝ) < L :=
      log_hundred_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn_ge100))
    have hL_pos : 0 < L := by linarith
    let T : ℝ := (2917 / 10000 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((2 : ℝ) / 3)
    have hdiv18 : (18 : ℝ) ≤ (n : ℝ) / L := by
      let s : ℝ := Real.sqrt ((n : ℝ) / 100)
      have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by
        rw [le_div_iff₀ (by norm_num)]; norm_num; exact_mod_cast hn_ge100)
      have hn_eq : (n : ℝ) = 100 * s ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
      have hlog_eq : L = Real.log 100 + 2 * Real.log s := by
        dsimp only [L]
        rw [hn_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hL_ub : L ≤ 461 / 100 + 2 * (s - 1) := by linarith [log_hundred_lt]
      rw [le_div_iff₀ hL_pos]
      nlinarith [sq_nonneg (s - 1)]
    have hT_gt2 : 2 < T := by
      have hpow : (20000 / 2917 : ℝ) ^ 3 < ((n : ℝ) / L) ^ 2 :=
        (by norm_num : (20000 / 2917 : ℝ) ^ 3 < 18 ^ 2).trans_le
          (pow_le_pow_left₀ (by norm_num) hdiv18 2)
      have hrpow_gt : (20000 / 2917 : ℝ) < ((n : ℝ) / L) ^ ((2 : ℝ) / 3) := by
        refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
        rw [← Real.rpow_natCast (((n : ℝ) / L) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (div_pos hn_pos hL_pos).le]
        norm_num
        norm_num at hpow; exact hpow
      dsimp only [T]
      rw [mul_div_assoc, ← Real.div_rpow hn_pos.le hL_pos.le]
      linarith [show (2 : ℝ) = (2917 / 10000 : ℝ) * (20000 / 2917 : ℝ) by norm_num]
    by_contra hnot
    push Not at hnot
    let A : ℕ := Nat.ceil T - 1
    have hceil_ge3 : 3 ≤ Nat.ceil T := by
      by_contra hlt
      have hle2 : (Nat.ceil T : ℝ) ≤ 2 := by exact_mod_cast (by omega : Nat.ceil T ≤ 2)
      linarith [Nat.le_ceil T]
    have hA_pos : 0 < A := by omega
    have hA_lt_T : (A : ℝ) < T := by
      have h1 : (A : ℝ) = (Nat.ceil T : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil T), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T)]
    have hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A := by
      intro Q hQ
      have hQ_lt : ((D.closedOutImage Q).ncard : ℝ) < T := hnot Q hQ
      have h1 : ((D.closedOutImage Q).ncard : ℝ) < (Nat.ceil T : ℝ) :=
        hQ_lt.trans_le (Nat.le_ceil T)
      have h2 : (D.closedOutImage Q).ncard < Nat.ceil T := Nat.cast_lt.mp h1
      omega
    have hfn_le : (extendableVertBound A n).toNat ≤ n := by
      have hle := extendableVertBound_le_ncard hD (le_rfl : n ≤ Nat.card V) hQA
      have htop : extendableVertBound A n ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop]
      have hcard : (extendableVertSet D).ncard ≤ n := by
        simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      exact hle.trans (Nat.cast_le.mpr hcard)
    have htop_n : extendableVertBound A n ≠ ⊤ :=
      extendableVertBound_ne_top_of_exists hD le_rfl hQA
    exact main_large_ge_100 hn_ge100 hA_pos hA_lt_T htop_n hfn_le

end MainTheorem

end Papers.arxiv_2610_29659
