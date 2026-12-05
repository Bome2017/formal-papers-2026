module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Granha Jeronimo, Qizhao Huang,
   Lenny Liu, "Dimension-Free Polylogarithmic Quantum Shadow Tomography", arXiv:2608.06345,
   https://arxiv.org/abs/2608.06345. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06345.BinomialMoments
public import Papers.arxiv_2608_06345.SequentialPGM
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Moment Sequential PGM Analysis (Warm-Up Bounds)

This module formalizes Section 3 of
*Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`):

## Main definitions

* `Papers.arxiv_2608_06345.signedPower`: the signed-power map
  `Φ_{a, r}(u) = sgn(u - a) |u - a|^r`.
* `Papers.arxiv_2608_06345.momentCoeff`: the recursive moment constants `C_r`
  (Eq. `eq:Cr-recurrence`).

## Main results

* `Papers.arxiv_2608_06345.signed_power_one_step`: Lemma 3.1 (`lem:signed-power-step`).
* `Papers.arxiv_2608_06345.signed_power_perturbation`: Lemma 3.2 (`lem:signed-perturbation`).
* `Papers.arxiv_2608_06345.finite_ensemble_moment_bound`: Theorem 3.3
  (`thm:finite-ensemble-moment`).
* `Papers.arxiv_2608_06345.moment_coeff_growth`: Proposition 3.4 (`prop:constant-growth`).
* `Papers.arxiv_2608_06345.finite_prior_sample_complexity`: Corollary 3.5
  (`cor:finite-prior-sample-complexity`).
-/

public section

namespace Papers.arxiv_2608_06345

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Section 3.1: Signed-Power Function Estimates -/

/-- The real sign function `sgn(x) ∈ {-1, 0, 1}`. -/
@[expose] noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- The signed-power coordinate transform `Φ_{a, r}(u) = sgn(u - a) |u - a|^r`. -/
noncomputable def signedPower (a : ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  realSign (u - a) * |u - a| ^ r

/-- Superadditivity of integer powers `a^r + b^r ≤ (a + b)^r` on `[0, ∞)` for `r ≥ 1`. -/
private theorem pow_add_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 : a ^ (k + 1) + b ^ (k + 1) ≤ (a ^ k + b ^ k) * (a + b) := by
      have hab1 : 0 ≤ a ^ k * b := by positivity
      have hab2 : 0 ≤ b ^ k * a := by positivity
      nlinarith [pow_succ a k, pow_succ b k]
    exact h1.trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith))

/-- Convexity inequality `(a + b)^r ≤ 2^(r - 1) * (a^r + b^r)` for `a, b ≥ 0`, `r ≥ 1`. -/
private theorem add_pow_le_two_pow_mul_pow_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r : ℕ} (hr : 1 ≤ r) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv := (convexOn_pow r).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : ((1 / 2 : ℝ) * a + (1 / 2) * b) ^ r = (a + b) ^ r / 2 ^ r := by
    rw [← div_pow]
    congr 1
    ring
  rw [hhalf] at hconv
  have h2pos : (0 : ℝ) < 2 ^ r := by positivity
  have hmul := (div_le_iff₀ h2pos).mp hconv
  have hpow : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [hpow] at hmul
  linarith

/-- Sign-times-power evaluation for nonnegative arguments. -/
private theorem sign_mul_abs_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    realSign x * |x| ^ r = x ^ r := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [zero_pow (by omega : r ≠ 0)]
  · simp [realSign, hpos, abs_of_pos hpos]

/-- Sign-times-power evaluation for nonpositive arguments. -/
private theorem sign_mul_abs_pow_of_nonpos {x : ℝ} (hx : x ≤ 0) {r : ℕ} (hr : 1 ≤ r) :
    realSign x * |x| ^ r = -(|x| ^ r) := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · simp [zero_pow (by omega : r ≠ 0)]
  · have hnot : ¬0 < x := not_lt.mpr hx
    simp [realSign, hnot, hneg]

/-- Lemma 3.1 (`lem:signed-power-step`): for every `r ≥ 2` and `a, u, v ∈ ℝ`,
`|u - v|^(2 r) ≤ 2^(2 r - 2) * |Φ_{a, r}(u) - Φ_{a, r}(v)|²`. -/
theorem signed_power_one_step {r : ℕ} (hr : 2 ≤ r) (a u v : ℝ) :
    |u - v| ^ (2 * r) ≤ 2 ^ (2 * r - 2) * |signedPower a r u - signedPower a r v| ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  let x := u - a
  let y := v - a
  have hdiff : u - v = x - y := by dsimp only [x, y]; ring
  have hstep : |x - y| ^ r ≤ 2 ^ (r - 1) * |realSign x * |x| ^ r - realSign y * |y| ^ r| := by
    have h2ge1 : (1 : ℝ) ≤ 2 ^ (r - 1) := one_le_pow₀ (by norm_num)
    by_cases hxy : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)
    · -- Same sign: `|x - y|^r ≤ ||x|^r - |y|^r| = |Φ(x) - Φ(y)|`
      have hsame : |realSign x * |x| ^ r - realSign y * |y| ^ r| = |(|x| ^ r) - |y| ^ r| := by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [sign_mul_abs_pow_of_nonneg hx hr1, sign_mul_abs_pow_of_nonneg hy hr1,
            abs_of_nonneg hx, abs_of_nonneg hy]
        · rw [sign_mul_abs_pow_of_nonpos hx hr1, sign_mul_abs_pow_of_nonpos hy hr1]
          rw [show -(|x| ^ r) - -(|y| ^ r) = -(|x| ^ r - |y| ^ r) by ring, abs_neg]
      have habs_eq : |x - y| = |(|x| - |y|)| := by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [abs_of_nonneg hx, abs_of_nonneg hy]
        · rw [abs_of_nonpos hx, abs_of_nonpos hy, show -x - -y = -(x - y) by ring, abs_neg]
      have h1 : |(|x| - |y|)| ^ r ≤ |(|x| ^ r) - |y| ^ r| := by
        rcases le_total |y| |x| with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg y) hle r))]
          have hsup := pow_add_pow_le_add_pow (sub_nonneg.mpr hle) (abs_nonneg y) hr1
          rw [sub_add_cancel] at hsup
          linarith
        · rw [abs_sub_comm |x| |y|, abs_sub_comm (|x| ^ r) (|y| ^ r),
            abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg x) hle r))]
          have hsup := pow_add_pow_le_add_pow (sub_nonneg.mpr hle) (abs_nonneg x) hr1
          rw [sub_add_cancel] at hsup
          linarith
      rw [habs_eq, hsame]
      calc |(|x| - |y|)| ^ r
          ≤ 1 * |(|x| ^ r) - |y| ^ r| := by rw [one_mul]; exact h1
        _ ≤ 2 ^ (r - 1) * |(|x| ^ r) - |y| ^ r| :=
            mul_le_mul_of_nonneg_right h2ge1 (abs_nonneg _)
    · -- Opposite signs: `|x - y| = |x| + |y|` and `|Φ(x) - Φ(y)| = |x|^r + |y|^r`
      push Not at hxy
      have hopp : (0 ≤ x ∧ y < 0) ∨ (x < 0 ∧ 0 ≤ y) := by
        rcases le_total 0 x with hx | hx
        · exact Or.inl ⟨hx, hxy.1 hx⟩
        · exact Or.inr ⟨lt_of_le_of_ne hx (fun h0 ↦ by
            have := hxy.1 h0.symm.le
            have := hxy.2 hx
            linarith), (hxy.2 hx).le⟩
      have habs_eq : |x - y| = |x| + |y| := by
        rcases hopp with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_nonneg (by linarith)]
          ring
        · rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonpos (by linarith)]
          ring
      have hphi_eq : |realSign x * |x| ^ r - realSign y * |y| ^ r| = |x| ^ r + |y| ^ r := by
        rcases hopp with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [sign_mul_abs_pow_of_nonneg hx hr1, sign_mul_abs_pow_of_nonpos hy.le hr1,
            abs_of_nonneg hx, sub_neg_eq_add, abs_of_nonneg (by positivity)]
        · rw [sign_mul_abs_pow_of_nonpos hx.le hr1, sign_mul_abs_pow_of_nonneg hy hr1,
            abs_of_nonneg hy, show -(|x| ^ r) - y ^ r = -(|x| ^ r + y ^ r) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
      rw [habs_eq, hphi_eq]
      exact add_pow_le_two_pow_mul_pow_add_pow (abs_nonneg x) (abs_nonneg y) hr1
  have hsq := pow_le_pow_left₀ (by positivity) hstep 2
  rw [← pow_mul, mul_pow, ← pow_mul] at hsq
  have h2r : r * 2 = 2 * r := mul_comm r 2
  have h2r2 : (r - 1) * 2 = 2 * r - 2 := by omega
  rw [h2r, h2r2] at hsq
  simpa only [signedPower, hdiff, x, y] using hsq

/-- Lemma 3.2 (`lem:signed-perturbation`): for every `r ≥ 1` and `u, e ∈ ℝ`,
`|sgn(u + e) |u + e|^r - sgn(u) |u|^r| ≤ ∑_{k=1}^r C(r, k) |u|^{r-k} |e|^k`. -/
theorem signed_power_perturbation {r : ℕ} (hr : 1 ≤ r) (u e : ℝ) :
    |realSign (u + e) * |u + e| ^ r - realSign u * |u| ^ r| ≤
      ∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * |u| ^ (r - k) * |e| ^ k := by
  -- Step 1: Binomial identity `∑_{k=1}^r C(r, k) |u|^{r-k} |e|^k = (|u| + |e|)^r - |u|^r`
  have hbinom :
      ∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * |u| ^ (r - k) * |e| ^ k =
      (|u| + |e|) ^ r - |u| ^ r := by
    have hadd := add_pow |e| |u| r
    rw [add_comm |e| |u|, Finset.sum_range_succ'] at hadd
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      mul_one] at hadd
    have hshift :
        ∑ k ∈ Finset.range r, |e| ^ (k + 1) * |u| ^ (r - (k + 1)) * (Nat.choose r (k + 1) : ℝ) =
        ∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * |u| ^ (r - k) * |e| ^ k := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; ring
    linarith
  rw [hbinom]
  -- Step 2: Case split on same sign vs opposite signs of `u` and `u + e`
  by_cases hsame : (0 ≤ u ∧ 0 ≤ u + e) ∨ (u ≤ 0 ∧ u + e ≤ 0)
  · have hdiff : |realSign (u + e) * |u + e| ^ r - realSign u * |u| ^ r| =
        |(|u + e| ^ r) - |u| ^ r| := by
      rcases hsame with ⟨hu, hue⟩ | ⟨hu, hue⟩
      · rw [sign_mul_abs_pow_of_nonneg hue hr, sign_mul_abs_pow_of_nonneg hu hr,
          abs_of_nonneg hue, abs_of_nonneg hu]
      · rw [sign_mul_abs_pow_of_nonpos hue hr, sign_mul_abs_pow_of_nonpos hu hr,
          show -(|u + e| ^ r) - -(|u| ^ r) = -(|u + e| ^ r - |u| ^ r) by ring, abs_neg]
    rw [hdiff]
    rcases le_total |u| |u + e| with hge | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg u) hge r))]
      have htri : |u + e| ≤ |u| + |e| := abs_add_le u e
      linarith [pow_le_pow_left₀ (abs_nonneg _) htri r]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hlt r))]
      have hgeom : |u| ^ r - |u + e| ^ r ≤ (r : ℝ) * |u| ^ (r - 1) * |e| := by
        have hfac := geom_sum₂_mul |u| |u + e| r
        have hsum_le : ∑ i ∈ Finset.range r, |u| ^ i * |u + e| ^ (r - 1 - i) ≤
            (r : ℝ) * |u| ^ (r - 1) := by
          calc ∑ i ∈ Finset.range r, |u| ^ i * |u + e| ^ (r - 1 - i)
              ≤ ∑ _i ∈ Finset.range r, |u| ^ (r - 1) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hir : i < r := Finset.mem_range.mp hi
                have hle : |u| ^ i * |u + e| ^ (r - 1 - i) ≤ |u| ^ i * |u| ^ (r - 1 - i) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlt _) (by positivity)
                refine hle.trans_eq ?_
                rw [← pow_add, show i + (r - 1 - i) = r - 1 by omega]
            _ = (r : ℝ) * |u| ^ (r - 1) := by simp
        have hsub_le : |u| - |u + e| ≤ |e| := by
          have := abs_sub_abs_le_abs_sub u (u + e)
          rw [show u - (u + e) = -e by ring, abs_neg] at this
          exact this
        have hsub_nn : 0 ≤ |u| - |u + e| := sub_nonneg.mpr hlt
        calc |u| ^ r - |u + e| ^ r
            = (∑ i ∈ Finset.range r, |u| ^ i * |u + e| ^ (r - 1 - i)) * (|u| - |u + e|) :=
              hfac.symm
          _ ≤ ((r : ℝ) * |u| ^ (r - 1)) * |e| :=
              mul_le_mul hsum_le hsub_le hsub_nn (by positivity)
      have hbinom_ge : (r : ℝ) * |u| ^ (r - 1) * |e| ≤ (|u| + |e|) ^ r - |u| ^ r := by
        rw [← hbinom]
        have h1mem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
        have hsing := Finset.single_le_sum
          (f := fun k ↦ (Nat.choose r k : ℝ) * |u| ^ (r - k) * |e| ^ k)
          (fun k _ ↦ by positivity) h1mem
        simpa only [Nat.choose_one_right, pow_one] using hsing
      exact hgeom.trans hbinom_ge
  · -- Opposite signs: `|e| = |u| + |u + e|`
    push Not at hsame
    have hopp : (0 ≤ u ∧ u + e < 0) ∨ (u < 0 ∧ 0 ≤ u + e) := by
      rcases le_total 0 u with hu | hu
      · exact Or.inl ⟨hu, hsame.1 hu⟩
      · exact Or.inr ⟨lt_of_le_of_ne hu (fun h0 ↦ by
          have := hsame.1 h0.symm.le
          have := hsame.2 hu
          linarith), (hsame.2 hu).le⟩
    have hphi : |realSign (u + e) * |u + e| ^ r - realSign u * |u| ^ r| =
        |u + e| ^ r + |u| ^ r := by
      rcases hopp with ⟨hu, hue⟩ | ⟨hu, hue⟩
      · rw [sign_mul_abs_pow_of_nonpos hue.le hr, sign_mul_abs_pow_of_nonneg hu hr,
          abs_of_nonneg hu, show -(|u + e| ^ r) - u ^ r = -(|u + e| ^ r + u ^ r) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      · rw [sign_mul_abs_pow_of_nonneg hue hr, sign_mul_abs_pow_of_nonpos hu.le hr,
          abs_of_nonneg hue, sub_neg_eq_add, abs_of_nonneg (by positivity)]
    have he_eq : |e| = |u| + |u + e| := by
      rcases hopp with ⟨hu, hue⟩ | ⟨hu, hue⟩
      · rw [abs_of_nonneg hu, abs_of_neg hue, abs_of_neg (by linarith)]
        ring
      · rw [abs_of_neg hu, abs_of_nonneg hue, abs_of_pos (by linarith)]
        ring
    rw [hphi, he_eq, show |u| + (|u| + |u + e|) = 2 * |u| + |u + e| by ring]
    have hsup := pow_add_pow_le_add_pow (show 0 ≤ 2 * |u| by positivity) (abs_nonneg (u + e)) hr
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
    have h2u : 2 * |u| ^ r ≤ (2 * |u|) ^ r := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h2r (by positivity)
    linarith

/-! ### Section 3.2: Moment-Constant Recurrence and Finite-Ensemble Moment Bound -/

/-- Recursive moment constants `C_r` (Eq. `eq:Cr-recurrence`):
`C_1 = 1/2`, `C_r = 2^(2r-1) ∑_{k,m=1}^r C(r,k) C(r,m) C_{r-1}^{(2r-k-m)/(2r-2)} b_{k+m}`. -/
noncomputable def momentCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | r + 2 =>
    let r' : ℕ := r + 2
    2 ^ (2 * r' - 1) *
      ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
        (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
          (momentCoeff (r + 1)) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) *
          binomialMomentConst (k + m)

/-- `C_1 = 1/2`. -/
theorem momentCoeff_one : momentCoeff 1 = 1 / 2 := by
  rfl

/-- Unfolding of `momentCoeff r` for `r ≥ 2`. -/
theorem momentCoeff_of_ge_two {r : ℕ} (hr : 2 ≤ r) :
    momentCoeff r =
      2 ^ (2 * r - 1) *
        ∑ k ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc 1 r,
          (Nat.choose r k : ℝ) * (Nat.choose r m : ℝ) *
            (momentCoeff (r - 1)) ^ ((2 * (r : ℝ) - k - m) / (2 * (r : ℝ) - 2)) *
            binomialMomentConst (k + m) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rfl

/-- Discrete finite Jensen's inequality for the concave function `t ↦ t^p` (`0 ≤ p ≤ 1`). -/
private theorem sum_mul_rpow_le_rpow_sum_mul {α : Type*} [Fintype α]
    (w x : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : α, w i = 1)
    (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : α, w i * (x i) ^ p ≤ (∑ i : α, w i * x i) ^ p := by
  rcases eq_or_lt_of_le hp0 with rfl | hppos
  · simp [hsum]
  · have hq1 : 1 ≤ 1 / p := (one_le_div hppos).mpr hp1
    have hconv := (convexOn_rpow hq1).map_sum_le (t := Finset.univ)
      (w := w) (p := fun i ↦ (x i) ^ p) (fun i _ ↦ hw i) hsum
      (fun i _ ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (hx i) p))
    simp only [smul_eq_mul] at hconv
    have hcancel : ∀ i : α, ((x i) ^ p) ^ (1 / p) = x i := fun i ↦ by
      rw [← Real.rpow_mul (hx i), mul_one_div_cancel hppos.ne', Real.rpow_one]
    simp_rw [hcancel] at hconv
    have hnn_lhs : 0 ≤ ∑ i : α, w i * (x i) ^ p :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (hx i) p)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn_lhs _) hconv hp0
    rw [← Real.rpow_mul hnn_lhs, one_div_mul_cancel hppos.ne', Real.rpow_one] at hpow
    exact hpow

/-- Theorem 3.3 (`thm:finite-ensemble-moment`): for every finite ensemble `E`, every `r, n ≥ 1`,
and every observable `0 ≼ O ≼ I`,
`𝔼 |Tr(O ρ_X) - Tr(O ρ_{Y_r})|^{2 r} ≤ C_r / n^r`. -/
theorem finite_ensemble_moment_bound {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (E : FiniteEnsemble X ι) {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {O : Matrix ι ι ℂ} (hO : IsObservable O) :
    ∑ x : X, ∑ y : X,
        E.weight x * seqFinalProb E n r hr x y *
          |expectVal O (E.state x) - expectVal O (E.state y)| ^ (2 * r) ≤
      momentCoeff r / (n : ℝ) ^ r := by
  classical
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let θ : X → ℝ := fun x ↦ expectVal O (E.state x)
  have hθ_mem : ∀ x : X, θ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    expectVal_mem_Icc hO (E.isDensityMatrix x)
  induction r, hr using Nat.le_induction with
  | base =>
    -- Base case `r = 1`: direct comparison with `{O, I - O}^{⊗ n}` via Theorem 2.4
    rw [momentCoeff_one, pow_one, mul_one]
    have hfinal1 : ∀ x y : X,
        seqFinalProb E n 1 (le_refl 1) x y =
          (completedPGM E n).densityProb (tensorPow n (E.state x)) y :=
      fun x y ↦ seqFinalProb_one E n x y
    have habs2 : ∀ x y : X,
        |expectVal O (E.state x) - expectVal O (E.state y)| ^ 2 = (θ x - θ y) ^ 2 :=
      fun _ _ ↦ sq_abs _
    simp_rw [hfinal1, habs2]
    let N := productObservablePOVM n hO
    let zHat : (Fin n → Bool) → ℝ := fun ω ↦ (binomialCount ω : ℝ) / n
    have hft := factor_two_tensorPow E n θ N zHat
    refine hft.trans ?_
    have hcomp :
        ∑ x : X, ∑ ω : Fin n → Bool,
          E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (θ x - zHat ω) ^ 2 ≤
        1 / (4 * (n : ℝ)) := by
      have hterm : ∀ x : X,
          ∑ ω : Fin n → Bool,
            E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (θ x - zHat ω) ^ 2 ≤
          E.weight x * (1 / (4 * (n : ℝ))) := by
        intro x
        have hpull :
            ∑ ω : Fin n → Bool,
              E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (θ x - zHat ω) ^ 2 =
            E.weight x * binomialExpect n (θ x) (fun k ↦ ((k : ℝ) / n - θ x) ^ 2) := by
          rw [← binomialExpect_eq_sum_pi_coin n (hθ_mem x), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [productObservablePOVM_densityProb_eq_pi_coin n hO (E.isDensityMatrix x) ω]
          dsimp only [zHat]
          ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (binomial_variance_le hn (hθ_mem x)) (E.weight_nonneg x)
      calc ∑ x : X, ∑ ω : Fin n → Bool,
              E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (θ x - zHat ω) ^ 2
          ≤ ∑ x : X, E.weight x * (1 / (4 * (n : ℝ))) := Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (∑ x : X, E.weight x) * (1 / (4 * (n : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ = 1 / (4 * (n : ℝ)) := by rw [E.sum_weight, one_mul]
    exact (mul_le_mul_of_nonneg_left hcomp (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  | succ r hr ih =>
    -- Inductive step from `r ≥ 1` to `r' = r + 1 ≥ 2`
    set r' := r + 1
    have hr'2 : 2 ≤ r' := by omega
    have hr'1 : 1 ≤ r' := by omega
    -- Step 1: For each history `h : Fin r → X`, pick a center `a h ∈ [0, 1]` minimizing
    -- `𝔼[|θ_X - a|^{2r} | H_r = h]`
    have hex_a : ∀ h : Fin r → X, ∃ a ∈ Set.Icc (0 : ℝ) 1,
        ∑ x : X, (seqPosterior E n r h).weight x * |θ x - a| ^ (2 * r) ≤
        ∑ x : X, (seqPosterior E n r h).weight x *
          |θ x - θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)| ^ (2 * r) := fun h ↦
      ⟨θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩), hθ_mem _, le_rfl⟩
    choose a ha_mem ha_le using hex_a
    -- Check induction bound for `𝔼[|θ_X - a_H|^{2r}] ≤ C_r / n^r`
    have hIH_a :
        ∑ h : Fin r → X, ∑ x : X,
          seqMargHistProb E n r h * (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r) ≤
        momentCoeff r / (n : ℝ) ^ r := by
      have h1 :
          ∑ h : Fin r → X, ∑ x : X,
            seqMargHistProb E n r h * (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r) ≤
          ∑ h : Fin r → X, ∑ x : X,
            seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
              |θ x - θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)| ^ (2 * r) := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hl :
            ∑ x : X, seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
              |θ x - a h| ^ (2 * r) =
            seqMargHistProb E n r h *
              ∑ x : X, (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        have hr_eq :
            ∑ x : X, seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
              |θ x - θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)| ^ (2 * r) =
            seqMargHistProb E n r h *
              ∑ x : X, (seqPosterior E n r h).weight x *
                |θ x - θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)| ^ (2 * r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hl, hr_eq]
        exact mul_le_mul_of_nonneg_left (ha_le h) (seqMargHistProb_nonneg E n r h)
      refine h1.trans ?_
      have hrew :
          ∑ h : Fin r → X, ∑ x : X,
            seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
              |θ x - θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)| ^ (2 * r) =
          ∑ x : X, ∑ y : X, E.weight x * seqFinalProb E n r hr x y * |θ x - θ y| ^ (2 * r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [← seqHistProb_bayes]
        have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin r → X)))
          (g := fun h : Fin r → X ↦ h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
          (f := fun h : Fin r → X ↦
            E.weight x * seqHistProb E n r x h *
              |θ x - θ (h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)| ^ (2 * r))
        rw [← hfib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [seqFinalProb_eq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [(Finset.mem_filter.mp hh).2]
      rw [hrew]
      exact ih
    -- Step 2: Express the `(r+1)`-round `2r'`-moment conditioned on `H_r`
    have hsplit_round :
        ∑ x : X, ∑ y : X, E.weight x * seqFinalProb E n r' hr'1 x y * |θ x - θ y| ^ (2 * r') =
        ∑ h : Fin r → X, seqMargHistProb E n r h *
          ∑ x : X, ∑ y : X,
            (seqPosterior E n r h).weight x *
              (completedPGM (seqPosterior E n r h) n).densityProb
                (tensorPow n ((seqPosterior E n r h).state x)) y *
              |θ x - θ y| ^ (2 * r') := by
      have hfinal : ∀ x y : X,
          seqFinalProb E n r' hr'1 x y =
          ∑ h : Fin r → X, seqHistProb E n r' x (Fin.snoc h y) :=
        fun x y ↦ seqFinalProb_succ E n r hr'1 x y
      simp_rw [hfinal, Finset.mul_sum, Finset.sum_mul]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [seqHistProb_snoc, ← mul_assoc, ← mul_assoc, seqHistProb_bayes, seqCondPGM_eq,
        seqPosterior_state]
      ring
    -- Step 3: Apply `signed_power_one_step` and `factor_two_tensorPow` conditioned on each `h`
    let N := productObservablePOVM n hO
    have hcond_le : ∀ h : Fin r → X,
        ∑ x : X, ∑ y : X,
            (seqPosterior E n r h).weight x *
              (completedPGM (seqPosterior E n r h) n).densityProb
                (tensorPow n ((seqPosterior E n r h).state x)) y *
              |θ x - θ y| ^ (2 * r') ≤
        2 ^ (2 * r' - 1) *
          ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
            (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              (∑ x : X, (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r' - k - m)) *
              binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) := by
      intro h
      have hstep1 :
          ∑ x : X, ∑ y : X,
              (seqPosterior E n r h).weight x *
                (completedPGM (seqPosterior E n r h) n).densityProb
                  (tensorPow n ((seqPosterior E n r h).state x)) y *
                |θ x - θ y| ^ (2 * r') ≤
          2 ^ (2 * r' - 2) *
            ∑ x : X, ∑ y : X,
              (seqPosterior E n r h).weight x *
                (completedPGM (seqPosterior E n r h) n).densityProb
                  (tensorPow n ((seqPosterior E n r h).state x)) y *
                (signedPower (a h) r' (θ x) - signedPower (a h) r' (θ y)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hwt_nn : 0 ≤ (seqPosterior E n r h).weight x *
            (completedPGM (seqPosterior E n r h) n).densityProb
              (tensorPow n ((seqPosterior E n r h).state x)) y :=
          mul_nonneg ((seqPosterior E n r h).weight_nonneg x)
            ((completedPGM (seqPosterior E n r h) n).densityProb_nonneg
              (posSemidef_tensorPow n ((seqPosterior E n r h).isDensityMatrix x).posSemidef) y)
        have hsp := signed_power_one_step hr'2 (a h) (θ x) (θ y)
        rw [sq_abs] at hsp
        have hmul := mul_le_mul_of_nonneg_left hsp hwt_nn
        linarith [show (seqPosterior E n r h).weight x *
            (completedPGM (seqPosterior E n r h) n).densityProb
              (tensorPow n ((seqPosterior E n r h).state x)) y *
            (2 ^ (2 * r' - 2) * (signedPower (a h) r' (θ x) - signedPower (a h) r' (θ y)) ^ 2) =
          2 ^ (2 * r' - 2) * ((seqPosterior E n r h).weight x *
            (completedPGM (seqPosterior E n r h) n).densityProb
              (tensorPow n ((seqPosterior E n r h).state x)) y *
            (signedPower (a h) r' (θ x) - signedPower (a h) r' (θ y)) ^ 2) by ring]
      have hft := factor_two_tensorPow (seqPosterior E n r h) n
        (fun x ↦ signedPower (a h) r' (θ x)) N
        (fun ω ↦ signedPower (a h) r' ((binomialCount ω : ℝ) / n))
      have hstep2 :
          2 ^ (2 * r' - 2) *
            ∑ x : X, ∑ y : X,
              (seqPosterior E n r h).weight x *
                (completedPGM (seqPosterior E n r h) n).densityProb
                  (tensorPow n ((seqPosterior E n r h).state x)) y *
                (signedPower (a h) r' (θ x) - signedPower (a h) r' (θ y)) ^ 2 ≤
          2 ^ (2 * r' - 1) *
            ∑ x : X, ∑ ω : Fin n → Bool,
              (seqPosterior E n r h).weight x *
                N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                (signedPower (a h) r' (θ x) -
                  signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 := by
        have h2pow : (2 : ℝ) ^ (2 * r' - 2) * 2 = 2 ^ (2 * r' - 1) := by
          rw [← pow_succ, show 2 * r' - 2 + 1 = 2 * r' - 1 by omega]
        calc 2 ^ (2 * r' - 2) * _
            ≤ 2 ^ (2 * r' - 2) * (2 * _) := mul_le_mul_of_nonneg_left hft (by positivity)
          _ = 2 ^ (2 * r' - 1) * _ := by rw [← mul_assoc, h2pow]
      -- Step 3b: Apply `signed_power_perturbation` and Lemma A.1 (`binomial_moments_bound`)
      have hstep3 :
          ∑ x : X, ∑ ω : Fin n → Bool,
              (seqPosterior E n r h).weight x *
                N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                (signedPower (a h) r' (θ x) -
                  signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
            (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              (∑ x : X, (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r' - k - m)) *
              binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) := by
        have hpt : ∀ (x : X) (ω : Fin n → Bool),
            (signedPower (a h) r' (θ x) - signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 ≤
            ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
              (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                |θ x - a h| ^ (2 * r' - k - m) *
                |(binomialCount ω : ℝ) / n - θ x| ^ (k + m) := by
          intro x ω
          have hpert := signed_power_perturbation hr'1 (θ x - a h)
            ((binomialCount ω : ℝ) / n - θ x)
          have hadd_eq : θ x - a h + ((binomialCount ω : ℝ) / n - θ x) =
              (binomialCount ω : ℝ) / n - a h := by ring
          rw [hadd_eq] at hpert
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hpert 2
          rw [abs_sub_comm (realSign ((binomialCount ω : ℝ) / n - a h) * _), sq_abs] at hsq
          change (signedPower (a h) r' (θ x) -
            signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 ≤ _ at hsq
          refine hsq.trans_eq ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          have hkr : k ≤ r' := (Finset.mem_Icc.mp hk).2
          have hmr : m ≤ r' := (Finset.mem_Icc.mp hm).2
          have hexp1 : (r' - k) + (r' - m) = 2 * r' - k - m := by omega
          calc (Nat.choose r' k : ℝ) * |θ x - a h| ^ (r' - k) *
                |(binomialCount ω : ℝ) / n - θ x| ^ k *
                ((Nat.choose r' m : ℝ) * |θ x - a h| ^ (r' - m) *
                  |(binomialCount ω : ℝ) / n - θ x| ^ m)
              = (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                (|θ x - a h| ^ (r' - k) * |θ x - a h| ^ (r' - m)) *
                (|(binomialCount ω : ℝ) / n - θ x| ^ k *
                  |(binomialCount ω : ℝ) / n - θ x| ^ m) := by ring
            _ = (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                |θ x - a h| ^ (2 * r' - k - m) *
                |(binomialCount ω : ℝ) / n - θ x| ^ (k + m) := by
                rw [← pow_add, ← pow_add, hexp1]
        have hper_x : ∀ x : X,
            ∑ ω : Fin n → Bool,
              N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                (signedPower (a h) r' (θ x) -
                  signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 ≤
            ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
              (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                |θ x - a h| ^ (2 * r' - k - m) *
                binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) := by
          intro x
          have h1 :
              ∑ ω : Fin n → Bool,
                N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                  (signedPower (a h) r' (θ x) -
                    signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 ≤
              ∑ ω : Fin n → Bool,
                N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                  ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
                    (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                      |θ x - a h| ^ (2 * r' - k - m) *
                      |(binomialCount ω : ℝ) / n - θ x| ^ (k + m) :=
            Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt x ω)
              (N.densityProb_nonneg
                (posSemidef_tensorPow n ((seqPosterior E n r h).isDensityMatrix x).posSemidef) ω)
          refine h1.trans ?_
          have hswap :
              ∑ ω : Fin n → Bool,
                N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                  ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
                    (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                      |θ x - a h| ^ (2 * r' - k - m) *
                      |(binomialCount ω : ℝ) / n - θ x| ^ (k + m) =
              ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
                (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                  |θ x - a h| ^ (2 * r' - k - m) *
                  binomialExpect n (θ x) (fun j ↦ |(j : ℝ) / n - θ x| ^ (k + m)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← binomialExpect_eq_sum_pi_coin n (hθ_mem x), Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [seqPosterior_state,
              productObservablePOVM_densityProb_eq_pi_coin n hO (E.isDensityMatrix x) ω]
            ring
          rw [hswap]
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun m hm ↦ ?_
          have hkm2 : 2 ≤ k + m := by
            have hk1 := (Finset.mem_Icc.mp hk).1
            have hm1 := (Finset.mem_Icc.mp hm).1
            omega
          have hbm := binomial_moments_bound hkm2 hn (hθ_mem x)
          have hmul := mul_le_mul_of_nonneg_left hbm
            (show 0 ≤ (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              |θ x - a h| ^ (2 * r' - k - m) by positivity)
          linarith [show (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              |θ x - a h| ^ (2 * r' - k - m) *
              (binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)) =
            (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              |θ x - a h| ^ (2 * r' - k - m) *
              binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) by ring]
        have hsum_x :
            ∑ x : X, ∑ ω : Fin n → Bool,
              (seqPosterior E n r h).weight x *
                N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                (signedPower (a h) r' (θ x) -
                  signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 ≤
            ∑ x : X, (seqPosterior E n r h).weight x *
              ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
                (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                  |θ x - a h| ^ (2 * r' - k - m) *
                  binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hpull :
              ∑ ω : Fin n → Bool,
                (seqPosterior E n r h).weight x *
                  N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                  (signedPower (a h) r' (θ x) -
                    signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 =
              (seqPosterior E n r h).weight x *
                ∑ ω : Fin n → Bool,
                  N.densityProb (tensorPow n ((seqPosterior E n r h).state x)) ω *
                    (signedPower (a h) r' (θ x) -
                      signedPower (a h) r' ((binomialCount ω : ℝ) / n)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by ring
          rw [hpull]
          exact mul_le_mul_of_nonneg_left (hper_x x) ((seqPosterior E n r h).weight_nonneg x)
        refine hsum_x.trans_eq ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity)))
    -- Step 4: Average over `H_r` and apply joint Jensen's inequality + IH
    rw [hsplit_round]
    have havg :
        ∑ h : Fin r → X, seqMargHistProb E n r h *
          ∑ x : X, ∑ y : X,
            (seqPosterior E n r h).weight x *
              (completedPGM (seqPosterior E n r h) n).densityProb
                (tensorPow n ((seqPosterior E n r h).state x)) y *
              |θ x - θ y| ^ (2 * r') ≤
        2 ^ (2 * r' - 1) *
          ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
            (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              (∑ h : Fin r → X, ∑ x : X,
                seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
                  |θ x - a h| ^ (2 * r' - k - m)) *
              binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) := by
      have h1 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hcond_le h) (seqMargHistProb_nonneg E n r h)
      refine h1.trans_eq ?_
      have hpull :
          ∑ h : Fin r → X, seqMargHistProb E n r h * (2 ^ (2 * r' - 1) *
            ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
              (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                (∑ x : X, (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r' - k - m)) *
                binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)) =
          2 ^ (2 * r' - 1) * ∑ h : Fin r → X,
            ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
              seqMargHistProb E n r h *
                ((Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
                  (∑ x : X, (seqPosterior E n r h).weight x * |θ x - a h| ^ (2 * r' - k - m)) *
                  binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [← mul_assoc, mul_comm (seqMargHistProb E n r h), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hpull]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      conv_lhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    refine havg.trans ?_
    rw [momentCoeff_of_ge_two hr'2, show r' - 1 = r by omega]
    rw [mul_div_assoc, Finset.sum_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkr := (Finset.mem_Icc.mp hk).2
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmr := (Finset.mem_Icc.mp hm).2
    let p : ℝ := (2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)
    have hden_eq : 2 * (r' : ℝ) - 2 = 2 * (r : ℝ) := by
      simp only [r', Nat.cast_add, Nat.cast_one]; ring
    have hden_pos : 0 < 2 * (r' : ℝ) - 2 := by rw [hden_eq]; positivity
    have hp0 : 0 ≤ p := by
      dsimp only [p]
      refine div_nonneg ?_ hden_pos.le
      have hkR : (k : ℝ) ≤ r' := by exact_mod_cast hkr
      have hmR : (m : ℝ) ≤ r' := by exact_mod_cast hmr
      linarith
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      rw [div_le_one hden_pos]
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    have hjensen :
        ∑ h : Fin r → X, ∑ x : X,
          seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
            |θ x - a h| ^ (2 * r' - k - m) ≤
        (momentCoeff r / (n : ℝ) ^ r) ^ p := by
      let W : (Fin r → X) × X → ℝ := fun hx ↦
        seqMargHistProb E n r hx.1 * (seqPosterior E n r hx.1).weight hx.2
      let V : (Fin r → X) × X → ℝ := fun hx ↦ |θ hx.2 - a hx.1| ^ (2 * r)
      have hW_nn : ∀ hx, 0 ≤ W hx := fun hx ↦
        mul_nonneg (seqMargHistProb_nonneg E n r hx.1)
          ((seqPosterior E n r hx.1).weight_nonneg hx.2)
      have hW_sum : ∑ hx : (Fin r → X) × X, W hx = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [W, ← Finset.mul_sum, (seqPosterior E n r _).sum_weight, mul_one]
        exact sum_seqMargHistProb E n r
      have hV_nn : ∀ hx, 0 ≤ V hx := fun _ ↦ by positivity
      have hpow_eq : ∀ hx : (Fin r → X) × X,
          |θ hx.2 - a hx.1| ^ (2 * r' - k - m) = (V hx) ^ p := by
        intro hx
        rcases eq_or_lt_of_le (abs_nonneg (θ hx.2 - a hx.1)) with h0 | hpos
        · have h0' : |θ hx.2 - a hx.1| = 0 := h0.symm
          rw [h0']
          by_cases he : 2 * r' - k - m = 0
          · have hpz : p = 0 := by
              dsimp only [p]
              have hnum : 2 * (r' : ℝ) - k - m = 0 := by
                have : k + m = 2 * r' := by omega
                have hcast : (k : ℝ) + (m : ℝ) = 2 * (r' : ℝ) := by exact_mod_cast this
                linarith
              rw [hnum, zero_div]
            rw [he, pow_zero, hpz, Real.rpow_zero]
          · have hp_ne : p ≠ 0 := by
              dsimp only [p]
              have hnum : 0 < 2 * (r' : ℝ) - k - m := by
                have : k + m < 2 * r' := by omega
                have hcast : (k : ℝ) + (m : ℝ) < 2 * (r' : ℝ) := by exact_mod_cast this
                linarith
              exact (div_pos hnum hden_pos).ne'
            rw [zero_pow he]
            dsimp only [V]
            rw [h0', zero_pow (by omega : 2 * r ≠ 0), Real.zero_rpow hp_ne]
        · dsimp only [V]
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
          congr 1
          have hsub : ((2 * r' - k - m : ℕ) : ℝ) = 2 * (r' : ℝ) - k - m := by
            have h1 : k + m ≤ 2 * r' := by omega
            have h2 : ((2 * r' - (k + m) : ℕ) : ℝ) = (2 * r' : ℕ) - ((k + m : ℕ) : ℝ) :=
              Nat.cast_sub h1
            rw [show 2 * r' - k - m = 2 * r' - (k + m) by omega, h2]
            push_cast
            ring
          rw [hsub, show p = (2 * (r' : ℝ) - k - m) / (2 * (r : ℝ)) by rw [← hden_eq]]
          have hr2 : (2 * (r : ℝ)) ≠ 0 := by positivity
          push_cast
          field_simp [hr2]
      have hrew :
          ∑ h : Fin r → X, ∑ x : X,
            seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
              |θ x - a h| ^ (2 * r' - k - m) =
          ∑ hx : (Fin r → X) × X, W hx * (V hx) ^ p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hpow_eq (h, x)]
      rw [hrew]
      refine (sum_mul_rpow_le_rpow_sum_mul W V hW_nn hW_sum hV_nn hp0 hp1).trans ?_
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun hx _ ↦ mul_nonneg (hW_nn hx) (hV_nn hx)) ?_ hp0
      rw [Fintype.sum_prod_type]
      exact hIH_a
    have hcoeff_nn : 0 ≤ momentCoeff r := by
      have hnn := Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦
        Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦
          mul_nonneg (mul_nonneg (seqMargHistProb_nonneg E n r h)
            ((seqPosterior E n r h).weight_nonneg x))
            (pow_nonneg (abs_nonneg (θ x - a h)) (2 * r))
      have h0 : 0 ≤ momentCoeff r / (n : ℝ) ^ r := hnn.trans hIH_a
      exact (div_nonneg_iff.mp h0).elim And.left fun h ↦ by linarith [pow_pos hnpos r, h.2]
    have hnr_split :
        (momentCoeff r / (n : ℝ) ^ r) ^ p * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2) =
        (momentCoeff r) ^ p / (n : ℝ) ^ r' := by
      rw [Real.div_rpow hcoeff_nn (by positivity), div_mul_eq_mul_div,
        ← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_mul hnpos.le,
        ← Real.rpow_natCast (n : ℝ) r', div_eq_mul_inv, mul_assoc,
        ← Real.rpow_neg hnpos.le, ← Real.rpow_add hnpos]
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
      congr 2
      have hp_eq : (r : ℝ) * p = (2 * (r' : ℝ) - k - m) / 2 := by
        rw [show p = (2 * (r' : ℝ) - k - m) / (2 * (r : ℝ)) by rw [← hden_eq]]
        have hrpos : (r : ℝ) ≠ 0 := by positivity
        field_simp [hrpos]
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hjensen
        (show 0 ≤ (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) by positivity))
      (mul_nonneg (binomialMomentConst_nonneg (k + m))
        (by positivity : 0 ≤ (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)))
    calc (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
            (∑ h : Fin r → X, ∑ x : X,
              seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
                |θ x - a h| ^ (2 * r' - k - m)) *
            binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)
        = (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
            (∑ h : Fin r → X, ∑ x : X,
              seqMargHistProb E n r h * (seqPosterior E n r h).weight x *
                |θ x - a h| ^ (2 * r' - k - m)) *
            (binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)) := by ring
      _ ≤ (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
            (momentCoeff r / (n : ℝ) ^ r) ^ p *
            (binomialMomentConst (k + m) * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)) := hmul
      _ = (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
            ((momentCoeff r / (n : ℝ) ^ r) ^ p * (n : ℝ) ^ (-((k + m : ℕ) : ℝ) / 2)) *
            binomialMomentConst (k + m) := by ring
      _ = (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
            ((momentCoeff r) ^ p / (n : ℝ) ^ r') * binomialMomentConst (k + m) := by rw [hnr_split]
      _ = (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
            (momentCoeff r) ^ p * binomialMomentConst (k + m) / (n : ℝ) ^ r' := by ring

/-! ### Section 3.3: Growth of `C_r` (Proposition 3.4) and Warm-Up Sample Complexity -/

/-- Lower bound `2^{(r-1)² - 1} (r!)² ≤ C_r` for every `r ≥ 1` (Proof of Proposition 3.4). -/
theorem momentCoeff_lower {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ ((r - 1) ^ 2) / 2 * ((Nat.factorial r : ℝ) ^ 2) ≤ momentCoeff r := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [momentCoeff_one]
    norm_num
  | succ r hr ih =>
    set r' := r + 1
    have hr'2 : 2 ≤ r' := by omega
    rw [momentCoeff_of_ge_two hr'2, show r' - 1 = r by omega]
    have h1mem : 1 ∈ Finset.Icc 1 r' := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm_nn : ∀ k ∈ Finset.Icc 1 r', ∀ m ∈ Finset.Icc 1 r',
        0 ≤ (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
          (momentCoeff r) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) *
          binomialMomentConst (k + m) := fun k _ m _ ↦ by
      have hCnn : 0 ≤ momentCoeff r := le_trans (by positivity) ih
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hCnn _))
        (binomialMomentConst_nonneg _)
    have hsing1 := Finset.single_le_sum (s := Finset.Icc 1 r')
      (f := fun k ↦ ∑ m ∈ Finset.Icc 1 r',
        (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
          (momentCoeff r) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) *
          binomialMomentConst (k + m))
      (fun k hk ↦ Finset.sum_nonneg fun m hm ↦ hterm_nn k hk m hm) h1mem
    have hsing2 := Finset.single_le_sum (s := Finset.Icc 1 r')
      (f := fun m ↦ (Nat.choose r' 1 : ℝ) * (Nat.choose r' m : ℝ) *
        (momentCoeff r) ^ ((2 * (r' : ℝ) - (1 : ℕ) - m) / (2 * (r' : ℝ) - 2)) *
        binomialMomentConst (1 + m))
      (fun m hm ↦ hterm_nn 1 h1mem m hm) h1mem
    have hge := mul_le_mul_of_nonneg_left (hsing2.trans hsing1)
      (by positivity : (0 : ℝ) ≤ 2 ^ (2 * r' - 1))
    have hexp1 : (2 * (r' : ℝ) - (1 : ℕ) - (1 : ℕ)) / (2 * (r' : ℝ) - 2) = 1 := by
      have hpos : 2 * (r' : ℝ) - 2 ≠ 0 := by
        have : (2 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'2
        linarith
      rw [Nat.cast_one, show 2 * (r' : ℝ) - 1 - 1 = 2 * (r' : ℝ) - 2 by ring, div_self hpos]
    rw [hexp1, Real.rpow_one, Nat.choose_one_right, show (1 : ℕ) + 1 = 2 by rfl,
      binomialMomentConst_two] at hge
    refine le_trans ?_ hge
    have hfac : (Nat.factorial r' : ℝ) = (r' : ℝ) * Nat.factorial r := by
      rw [show r' = r + 1 by rfl, Nat.factorial_succ, Nat.cast_mul]
    have hpow2 : (2 : ℝ) ^ (2 * r' - 1) * (1 / 4 : ℝ) * (2 : ℝ) ^ ((r - 1) ^ 2) / 2 =
        (2 : ℝ) ^ ((r' - 1) ^ 2) / 2 := by
      have hexp : 2 * r' - 3 + (r - 1) ^ 2 = (r' - 1) ^ 2 := by
        have hsub : r' - 1 = r := rfl
        have h2r3 : 2 * r' - 3 = 2 * r - 1 := by omega
        rw [hsub, h2r3]
        zify [hr, show 1 ≤ 2 * r by omega]
        ring
      have hsplit : (2 : ℝ) ^ (2 * r' - 1) * (1 / 4 : ℝ) = (2 : ℝ) ^ (2 * r' - 3) := by
        have h3 : 2 * r' - 1 = (2 * r' - 3) + 2 := by omega
        rw [h3, pow_add]
        ring
      rw [hsplit, ← pow_add, hexp]
    have hmul := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (2 : ℝ) ^ (2 * r' - 1) * ((r' : ℝ) * (r' : ℝ)) * (1 / 4 : ℝ) by positivity)
    calc (2 : ℝ) ^ ((r' - 1) ^ 2) / 2 * (Nat.factorial r' : ℝ) ^ 2
        = ((2 : ℝ) ^ (2 * r' - 1) * (1 / 4 : ℝ) * (2 : ℝ) ^ ((r - 1) ^ 2) / 2) *
            ((r' : ℝ) * Nat.factorial r) ^ 2 := by rw [hpow2, hfac]
      _ = (2 : ℝ) ^ (2 * r' - 1) * ((r' : ℝ) * (r' : ℝ)) * (1 / 4 : ℝ) *
            ((2 : ℝ) ^ ((r - 1) ^ 2) / 2 * (Nat.factorial r : ℝ) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (2 * r' - 1) * ((r' : ℝ) * (r' : ℝ)) * (1 / 4 : ℝ) * momentCoeff r := hmul
      _ = 2 ^ (2 * r' - 1) * ((r' : ℝ) * (r' : ℝ) * momentCoeff r * (1 / 4 : ℝ)) := by ring

/-- Positivity of `C_r` for every `r ≥ 1`. -/
theorem momentCoeff_pos {r : ℕ} (hr : 1 ≤ r) : 0 < momentCoeff r := by
  refine lt_of_lt_of_le ?_ (momentCoeff_lower hr)
  have hfac : 0 < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  positivity

/-- Elementary bound `(2 r - 2) * √r * 2^{-(r - 3)/2} < 9` for every integer `r ≥ 2`. -/
private theorem growth_exponent_lt_nine {r : ℕ} (hr : 2 ≤ r) :
    (2 * (r : ℝ) - 2) * Real.sqrt r * (2 : ℝ) ^ (-(((r : ℝ) - 3) / 2)) < 9 := by
  -- Equivalent after squaring: `32 * (r - 1)² * r < 81 * 2^r`
  have hnat : 32 * (r - 1) ^ 2 * r < 81 * 2 ^ r := by
    by_cases h7 : 7 ≤ r
    · induction r, h7 using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : 32 * k ^ 2 * (k + 1) < 2 * (32 * (k - 1) ^ 2 * k) := by
          have hk' : k = (k - 1) + 1 := by omega
          zify [show 1 ≤ k by omega]
          nlinarith [show (7 : ℤ) ≤ k by omega]
        calc 32 * ((k + 1) - 1) ^ 2 * (k + 1)
            = 32 * k ^ 2 * (k + 1) := by simp
          _ < 2 * (32 * (k - 1) ^ 2 * k) := h1
          _ < 2 * (81 * 2 ^ k) := by omega
          _ = 81 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    · interval_cases r <;> norm_num
  have hreal : (32 : ℝ) * ((r : ℝ) - 1) ^ 2 * r < 81 * (2 : ℝ) ^ r := by
    have hcast : ((32 * (r - 1) ^ 2 * r : ℕ) : ℝ) < ((81 * 2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hcast
    exact hcast
  have hsq : ((2 * (r : ℝ) - 2) * Real.sqrt r * (2 : ℝ) ^ (-(((r : ℝ) - 3) / 2))) ^ 2 < 9 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(((r : ℝ) - 3) / 2))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(((r : ℝ) - 3) / 2) * (2 : ℕ) = 3 - (r : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    have h2r : (0 : ℝ) < 2 ^ r := by positivity
    rw [show (2 * (r : ℝ) - 2) ^ 2 * r * (8 / 2 ^ r) =
      (32 * ((r : ℝ) - 1) ^ 2 * r) / 2 ^ r by ring, div_lt_iff₀ h2r]
    linarith
  have hlhs_nn : 0 ≤ (2 * (r : ℝ) - 2) * Real.sqrt r * (2 : ℝ) ^ (-(((r : ℝ) - 3) / 2)) := by
    have h2r : (0 : ℝ) ≤ 2 * (r : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact mul_nonneg (mul_nonneg h2r (Real.sqrt_nonneg _)) (by positivity)
  nlinarith

/-- Upper bound `C_r ≤ 2^(r² + 13 r - 15) * (r!)³` for every `r ≥ 1` (Proof of Proposition 3.4). -/
theorem momentCoeff_upper {r : ℕ} (hr : 1 ≤ r) :
    momentCoeff r ≤ (2 : ℝ) ^ ((r : ℤ) ^ 2 + 13 * r - 15) * ((Nat.factorial r : ℝ) ^ 3) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [momentCoeff_one]
    norm_num
  | succ r hr ih =>
    set r' := r + 1
    have hr'2 : 2 ≤ r' := by omega
    have hCpos : 0 < momentCoeff r := momentCoeff_pos hr
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hr'pos : (0 : ℝ) < r' := Nat.cast_pos.mpr (by omega)
    -- Step 1: One-step bound `C_{r'} ≤ 2^(2 r' + 12) * r'^3 * C_r`
    have hstep : momentCoeff r' ≤ (2 : ℝ) ^ (2 * r' + 12) * (r' : ℝ) ^ 3 * momentCoeff r := by
      rw [momentCoeff_of_ge_two hr'2, show r' - 1 = r by omega]
      let A : ℝ := (momentCoeff r) ^ (1 / (2 * (r : ℝ)))
      have hApos : 0 < A := Real.rpow_pos_of_pos hCpos _
      have hden_eq : 2 * (r' : ℝ) - 2 = 2 * (r : ℝ) := by
        simp only [r', Nat.cast_add, Nat.cast_one]; ring
      -- Bound `b_{k+m} ≤ (√r')^{k+m}` and factor the double sum
      have hsum_le :
          ∑ k ∈ Finset.Icc 1 r', ∑ m ∈ Finset.Icc 1 r',
            (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              (momentCoeff r) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) *
              binomialMomentConst (k + m) ≤
          ((A + Real.sqrt r') ^ r' - A ^ r') ^ 2 := by
        have hterm : ∀ k ∈ Finset.Icc 1 r', ∀ m ∈ Finset.Icc 1 r',
            (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              (momentCoeff r) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) *
              binomialMomentConst (k + m) ≤
            ((Nat.choose r' k : ℝ) * A ^ (r' - k) * (Real.sqrt r') ^ k) *
              ((Nat.choose r' m : ℝ) * A ^ (r' - m) * (Real.sqrt r') ^ m) := by
          intro k hk m hm
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkr := (Finset.mem_Icc.mp hk).2
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hmr := (Finset.mem_Icc.mp hm).2
          have hkm2 : 2 ≤ k + m := by omega
          have hbm : binomialMomentConst (k + m) ≤ (Real.sqrt r') ^ (k + m) := by
            refine (binomial_moment_const_le hkm2).trans ?_
            have hle_r' : ((k + m : ℕ) : ℝ) / 2 ≤ (r' : ℝ) := by
              have : k + m ≤ 2 * r' := by omega
              have hcast : ((k + m : ℕ) : ℝ) ≤ 2 * (r' : ℝ) := by exact_mod_cast this
              linarith
            have hpow_le := Real.rpow_le_rpow (by positivity) hle_r'
              (show (0 : ℝ) ≤ ((k + m : ℕ) : ℝ) / 2 by positivity)
            refine hpow_le.trans_eq ?_
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr'pos.le]
            congr 1; ring
          have hA_eq :
              (momentCoeff r) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) =
              A ^ (r' - k) * A ^ (r' - m) := by
            dsimp only [A]
            rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hCpos.le, hden_eq]
            congr 1
            have hexp : ((r' - k + (r' - m) : ℕ) : ℝ) = 2 * (r' : ℝ) - k - m := by
              rw [show r' - k + (r' - m) = 2 * r' - (k + m) by omega,
                Nat.cast_sub (by omega : k + m ≤ 2 * r')]
              push_cast; ring
            rw [hexp]; ring
          have hmul := mul_le_mul_of_nonneg_left hbm
            (show 0 ≤ (Nat.choose r' k : ℝ) * (Nat.choose r' m : ℝ) *
              (momentCoeff r) ^ ((2 * (r' : ℝ) - k - m) / (2 * (r' : ℝ) - 2)) by positivity)
          refine hmul.trans_eq ?_
          rw [hA_eq, pow_add]
          ring
        refine (Finset.sum_le_sum fun k hk ↦
          Finset.sum_le_sum fun m hm ↦ hterm k hk m hm).trans_eq ?_
        rw [← Finset.sum_mul_sum, ← sq]
        congr 1
        have hadd := add_pow (Real.sqrt r') A r'
        rw [add_comm (Real.sqrt r') A, Finset.sum_range_succ'] at hadd
        simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          mul_one] at hadd
        have hshift :
            ∑ k ∈ Finset.range r',
              (Real.sqrt r') ^ (k + 1) * A ^ (r' - (k + 1)) * (Nat.choose r' (k + 1) : ℝ) =
            ∑ k ∈ Finset.Icc 1 r', (Nat.choose r' k : ℝ) * A ^ (r' - k) * (Real.sqrt r') ^ k := by
          refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
          · intro a _ b _ hab; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _; ring
        linarith
      -- Factor out `A^{r'}` and set `x = √r' / A`
      let x : ℝ := Real.sqrt r' / A
      have hxnn : 0 ≤ x := by positivity
      have hfactor : ((A + Real.sqrt r') ^ r' - A ^ r') ^ 2 ≤
          (r' : ℝ) ^ 3 * momentCoeff r * (1 + x) ^ (2 * r) := by
        have hrew : (A + Real.sqrt r') ^ r' - A ^ r' = A ^ r' * ((1 + x) ^ r' - 1) := by
          rw [mul_sub, mul_one, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hApos.ne']
        have hgeom : (1 + x) ^ r' - 1 ≤ (r' : ℝ) * x * (1 + x) ^ r := by
          have hfac := geom_sum_mul (1 + x) r'
          have hsub : (1 + x) - 1 = x := by ring
          rw [hsub] at hfac
          have hsum_le : ∑ i ∈ Finset.range r', (1 + x) ^ i ≤ (r' : ℝ) * (1 + x) ^ r := by
            calc ∑ i ∈ Finset.range r', (1 + x) ^ i
                ≤ ∑ _i ∈ Finset.range r', (1 + x) ^ r :=
                  Finset.sum_le_sum fun i hi ↦ pow_le_pow_right₀ (by linarith)
                    (by have := Finset.mem_range.mp hi; omega)
              _ = (r' : ℝ) * (1 + x) ^ r := by simp
          calc (1 + x) ^ r' - 1
              = (∑ i ∈ Finset.range r', (1 + x) ^ i) * x := hfac.symm
            _ ≤ ((r' : ℝ) * (1 + x) ^ r) * x := mul_le_mul_of_nonneg_right hsum_le hxnn
            _ = (r' : ℝ) * x * (1 + x) ^ r := by ring
        have hnn : 0 ≤ (1 + x) ^ r' - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
        have hsq : ((A + Real.sqrt r') ^ r' - A ^ r') ^ 2 ≤
            (A ^ r') ^ 2 * ((r' : ℝ) * x * (1 + x) ^ r) ^ 2 := by
          rw [hrew, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hgeom 2) (by positivity)
        refine hsq.trans_eq ?_
        have hA2r : A ^ (2 * r) = momentCoeff r := by
          dsimp only [A]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le, Nat.cast_mul, Nat.cast_ofNat,
            one_div_mul_cancel (by positivity), Real.rpow_one]
        have hA_ratio : (A ^ r') ^ 2 * x ^ 2 = (r' : ℝ) * momentCoeff r := by
          dsimp only [x]
          rw [div_pow, Real.sq_sqrt hr'pos.le, ← pow_mul, show r' * 2 = 2 * r + 2 by omega,
            pow_add, hA2r]
          field_simp [hApos.ne']
        calc (A ^ r') ^ 2 * ((r' : ℝ) * x * (1 + x) ^ r) ^ 2
            = (r' : ℝ) ^ 2 * ((A ^ r') ^ 2 * x ^ 2) * ((1 + x) ^ r) ^ 2 := by ring
          _ = (r' : ℝ) ^ 3 * momentCoeff r * (1 + x) ^ (2 * r) := by
              rw [hA_ratio, ← pow_mul, mul_comm r 2]; ring
      -- Bound `(1 + x)^{2r} ≤ e^9 < 2^13` using the lower bound on `C_r`
      have h1x_le : (1 + x) ^ (2 * r) ≤ (2 : ℝ) ^ 13 := by
        have hA_low : (2 : ℝ) ^ (((r' : ℝ) - 3) / 2) ≤ A := by
          have hlow := momentCoeff_lower hr
          have hfac1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) ^ 2 := by
            have h1 : (1 : ℝ) ≤ Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
            nlinarith
          have h2low : (2 : ℝ) ^ ((r - 1) ^ 2) / 2 ≤ momentCoeff r := by
            calc (2 : ℝ) ^ ((r - 1) ^ 2) / 2
                = (2 : ℝ) ^ ((r - 1) ^ 2) / 2 * 1 := (mul_one _).symm
              _ ≤ (2 : ℝ) ^ ((r - 1) ^ 2) / 2 * (Nat.factorial r : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hfac1 (by positivity)
              _ ≤ momentCoeff r := hlow
          have hpow_eq : (2 : ℝ) ^ ((r - 1) ^ 2) / 2 = (2 : ℝ) ^ (((r : ℝ) - 1) ^ 2 - 1) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
            congr 1
            rw [← Real.rpow_natCast, Nat.cast_pow, Nat.cast_sub hr, Nat.cast_one]
          rw [hpow_eq] at h2low
          have hrpow := Real.rpow_le_rpow (by positivity) h2low
            (show (0 : ℝ) ≤ 1 / (2 * (r : ℝ)) by positivity)
          refine le_trans ?_ hrpow
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          apply le_of_eq
          congr 1
          have hr_eq : (r' : ℝ) = (r : ℝ) + 1 := by simp [r']
          rw [hr_eq]
          field_simp [hrpos.ne']
          ring
        have hx_le : x ≤ Real.sqrt r' * (2 : ℝ) ^ (-(((r' : ℝ) - 3) / 2)) := by
          dsimp only [x]
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hA_low
        have hexp_bound : (2 * (r : ℝ)) * x < 9 := by
          have h1 : (2 * (r : ℝ)) * x ≤
              (2 * (r' : ℝ) - 2) * Real.sqrt r' * (2 : ℝ) ^ (-(((r' : ℝ) - 3) / 2)) := by
            rw [hden_eq]
            conv_rhs => rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ 2 * (r : ℝ))
          exact h1.trans_lt (growth_exponent_lt_nine hr'2)
        have h1x_exp : (1 + x) ^ (2 * r) ≤ Real.exp 9 := by
          calc (1 + x) ^ (2 * r)
              ≤ (Real.exp x) ^ (2 * r) :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) (2 * r)
            _ = Real.exp ((2 * (r : ℝ)) * x) := by
                rw [← Real.exp_nat_mul]; push_cast; rfl
            _ ≤ Real.exp 9 := Real.exp_le_exp.mpr hexp_bound.le
        have he9 : Real.exp 9 ≤ (2 : ℝ) ^ 13 := by
          have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
          have he9_eq : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
          rw [he9_eq]
          have h1 : (Real.exp 1) ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 9
          linarith [show (2.7182818286 : ℝ) ^ 9 < (2 : ℝ) ^ 13 by norm_num]
        exact h1x_exp.trans he9
      calc 2 ^ (2 * r' - 1) * _
          ≤ 2 ^ (2 * r' - 1) * ((A + Real.sqrt r') ^ r' - A ^ r') ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ 2 ^ (2 * r' - 1) * ((r' : ℝ) ^ 3 * momentCoeff r * (1 + x) ^ (2 * r)) :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ ≤ 2 ^ (2 * r' - 1) * ((r' : ℝ) ^ 3 * momentCoeff r * (2 : ℝ) ^ 13) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1x_le (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (2 * r' + 12) * (r' : ℝ) ^ 3 * momentCoeff r := by
            have hpow : (2 : ℝ) ^ (2 * r' - 1) * (2 : ℝ) ^ 13 = (2 : ℝ) ^ (2 * r' + 12) := by
              rw [← pow_add, show 2 * r' - 1 + 13 = 2 * r' + 12 by omega]
            calc 2 ^ (2 * r' - 1) * ((r' : ℝ) ^ 3 * momentCoeff r * (2 : ℝ) ^ 13)
                = (2 ^ (2 * r' - 1) * (2 : ℝ) ^ 13) * (r' : ℝ) ^ 3 * momentCoeff r := by ring
              _ = (2 : ℝ) ^ (2 * r' + 12) * (r' : ℝ) ^ 3 * momentCoeff r := by rw [hpow]
    -- Step 2: Combine with IH
    refine hstep.trans ?_
    have hmul := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (2 : ℝ) ^ (2 * r' + 12) * (r' : ℝ) ^ 3 by positivity)
    refine hmul.trans_eq ?_
    have hfac : (Nat.factorial r' : ℝ) = (r' : ℝ) * Nat.factorial r := by
      rw [show r' = r + 1 by rfl, Nat.factorial_succ, Nat.cast_mul]
    have hpowz : (2 : ℝ) ^ (2 * r' + 12) * (2 : ℝ) ^ ((r : ℤ) ^ 2 + 13 * r - 15) =
        (2 : ℝ) ^ ((r' : ℤ) ^ 2 + 13 * r' - 15) := by
      rw [← zpow_natCast (2 : ℝ) (2 * r' + 12), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      have : (r' : ℤ) = (r : ℤ) + 1 := by simp [r']
      push_cast
      rw [this]
      ring
    rw [hfac, mul_pow]
    calc (2 : ℝ) ^ (2 * r' + 12) * (r' : ℝ) ^ 3 *
          ((2 : ℝ) ^ ((r : ℤ) ^ 2 + 13 * r - 15) * (Nat.factorial r : ℝ) ^ 3)
        = ((2 : ℝ) ^ (2 * r' + 12) * (2 : ℝ) ^ ((r : ℤ) ^ 2 + 13 * r - 15)) *
          ((r' : ℝ) ^ 3 * (Nat.factorial r : ℝ) ^ 3) := by ring
      _ = (2 : ℝ) ^ ((r' : ℤ) ^ 2 + 13 * r' - 15) * ((r' : ℝ) ^ 3 * (Nat.factorial r : ℝ) ^ 3) := by
          rw [hpowz]

/-- Proposition 3.4 (`prop:constant-growth`): there is a universal constant `C > 0` such that
`log C_r ≤ C r²` for every integer `r ≥ 1`. -/
theorem moment_coeff_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → Real.log (momentCoeff r) ≤ C * (r : ℝ) ^ 2 := by
  refine ⟨18, by norm_num, fun r hr ↦ ?_⟩
  have hup := momentCoeff_upper hr
  have hCpos := momentCoeff_pos hr
  have hfac_le : (Nat.factorial r : ℝ) ≤ (2 : ℝ) ^ (r ^ 2) := by
    have hnat : ∀ m : ℕ, Nat.factorial m ≤ 2 ^ (m ^ 2) := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hk2 : k + 1 ≤ 2 ^ (2 * k + 1) := by
          have := Nat.lt_two_pow_self (n := 2 * k + 1)
          omega
        calc Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
          _ ≤ 2 ^ (2 * k + 1) * 2 ^ (k ^ 2) := Nat.mul_le_mul hk2 ih
          _ = 2 ^ ((k + 1) ^ 2) := by rw [← pow_add]; congr 1; ring
    exact_mod_cast hnat r
  have hbound : momentCoeff r ≤ (2 : ℝ) ^ (17 * r ^ 2) := by
    refine hup.trans ?_
    have hfac3 : (Nat.factorial r : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * r ^ 2) := by
      calc (Nat.factorial r : ℝ) ^ 3
          ≤ ((2 : ℝ) ^ (r ^ 2)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfac_le 3
        _ = (2 : ℝ) ^ (3 * r ^ 2) := by rw [← pow_mul, mul_comm]
    have h2z : (2 : ℝ) ^ ((r : ℤ) ^ 2 + 13 * r - 15) ≤ (2 : ℝ) ^ (14 * r ^ 2) := by
      rw [← zpow_natCast (2 : ℝ) (14 * r ^ 2)]
      refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
      push_cast
      nlinarith
    calc (2 : ℝ) ^ ((r : ℤ) ^ 2 + 13 * r - 15) * (Nat.factorial r : ℝ) ^ 3
        ≤ (2 : ℝ) ^ (14 * r ^ 2) * (2 : ℝ) ^ (3 * r ^ 2) :=
          mul_le_mul h2z hfac3 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (17 * r ^ 2) := by rw [← pow_add]; congr 1; ring
  have hlog := Real.log_le_log hCpos hbound
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at this
  refine hlog.trans ?_
  push_cast
  nlinarith [sq_nonneg (r : ℝ)]

/-- Corollary 3.5 (`cor:finite-prior-sample-complexity`): warm-up dimension-independent
sample complexity `T ≤ (C / η²) exp(C √(log(e M / δ)))` for finite ensembles. -/
theorem finite_prior_sample_complexity :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
        (E : FiniteEnsemble X ι) {M : ℕ}, 1 ≤ M →
        ∀ (O : Fin M → Matrix ι ι ℂ), (∀ j, IsObservable (O j)) →
        ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ → δ < 1 →
        ∃ (r n : ℕ) (hr : 1 ≤ r), 1 ≤ n ∧
          (have := Classical.decPred (fun xy : X × X ↦
              ∃ j : Fin M, η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|)
            ∑ xy : X × X with
              (∃ j : Fin M, η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|),
              E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2) ≤ δ ∧
          ((r * n : ℕ) : ℝ) ≤
            (C / η ^ 2) * Real.exp (C * Real.sqrt (Real.log (Real.exp 1 * M / δ))) := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := moment_coeff_growth
  let C : ℝ := max 4 (2 * C₀ + 2)
  refine ⟨C, by positivity, ?_⟩
  intro X ι _ _ _ E M hM O hO η δ hη0 hη1 hδ0 hδ1
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  let S : ℝ := Real.sqrt (Real.log (Real.exp 1 * M / δ))
  have harg : Real.exp 1 < Real.exp 1 * M / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith [Real.exp_pos 1]
  have hlog_gt1 : 1 < Real.log (Real.exp 1 * M / δ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) harg
    rwa [Real.log_exp] at h
  have hS_gt1 : 1 < S := by
    dsimp only [S]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hlog_gt1
  let r : ℕ := Nat.ceil S
  have hr2 : 2 ≤ r := by
    have h1 : (1 : ℝ) < (r : ℝ) := hS_gt1.trans_le (Nat.le_ceil S)
    have : 1 < r := by exact_mod_cast h1
    omega
  have hr1 : 1 ≤ r := by omega
  have hr_ge_S : S ≤ (r : ℝ) := Nat.le_ceil S
  have hr_le_2S : (r : ℝ) ≤ 2 * S := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ S)
    linarith
  have hCpos : 0 < momentCoeff r := momentCoeff_pos hr1
  have hC_ge1 : 1 ≤ momentCoeff r := by
    have hlow := momentCoeff_lower hr1
    have hfac : (2 : ℝ) ≤ (Nat.factorial r : ℝ) := by
      have : 2 ≤ Nat.factorial r := by
        calc 2 = Nat.factorial 2 := by norm_num
          _ ≤ Nat.factorial r := Nat.factorial_le hr2
      exact_mod_cast this
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((r - 1) ^ 2) := one_le_pow₀ (by norm_num)
    nlinarith
  let target : ℝ := (1 / η ^ 2) * (momentCoeff r) ^ (1 / (r : ℝ)) *
    ((M : ℝ) / δ) ^ (1 / (r : ℝ))
  have htarget_ge1 : 1 ≤ target := by
    dsimp only [target]
    have h1 : 1 ≤ 1 / η ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hη0)]
      nlinarith
    have h2 : 1 ≤ (momentCoeff r) ^ (1 / (r : ℝ)) :=
      Real.one_le_rpow hC_ge1 (by positivity)
    have h3 : 1 ≤ ((M : ℝ) / δ) ^ (1 / (r : ℝ)) :=
      Real.one_le_rpow (by rw [one_le_div hδ0]; linarith) (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  let n : ℕ := Nat.ceil target
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) ≤ (n : ℝ) := htarget_ge1.trans (Nat.le_ceil target)
    exact_mod_cast h
  have hn_ge : target ≤ (n : ℝ) := Nat.le_ceil target
  have hn_le : (n : ℝ) ≤ 2 * target := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ target)
    linarith
  refine ⟨r, n, hr1, hn1, ?_, ?_⟩
  · -- Tail bound via Markov's inequality + union bound + Theorem 3.3
    have hwt_nn : ∀ xy : X × X, 0 ≤ E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 := fun xy ↦
      mul_nonneg (E.weight_nonneg xy.1) (seqFinalProb_nonneg E n r hr1 xy.1 xy.2)
    have hle_union :
        (have := Classical.decPred (fun xy : X × X ↦
            ∃ j : Fin M, η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|)
          ∑ xy : X × X with
            (∃ j : Fin M, η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|),
            E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2) ≤
        ∑ j : Fin M,
          ∑ xy : X × X with η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
            E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 := by
      rw [Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun xy _ ↦ ?_
      by_cases h : ∃ j : Fin M,
          η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|
      · rw [ite_eq_left h]
        obtain ⟨j₀, hj₀⟩ := h
        let g : Fin M → ℝ := fun j ↦
          if η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|
          then E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 else 0
        calc E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2
            = g j₀ := (ite_eq_left hj₀).symm
          _ ≤ ∑ j : Fin M, g j :=
              Finset.single_le_sum (f := g) (fun j _ ↦ by
                dsimp only [g]; split_ifs <;> [exact hwt_nn xy; exact le_rfl]) (Finset.mem_univ j₀)
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hwt_nn xy; exact le_rfl]
    refine hle_union.trans ?_
    have hmarkov : ∀ j : Fin M,
        ∑ xy : X × X with η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
          E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 ≤
        momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r)) := by
      intro j
      have h1 :
          ∑ xy : X × X with η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
            E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 ≤
          ∑ xy : X × X,
            E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 *
              (|expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)| ^ (2 * r) /
                η ^ (2 * r)) := by
        refine (Finset.sum_le_sum fun xy hxy ↦ ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun xy ↦
            mul_nonneg (hwt_nn xy) (div_nonneg (by positivity) (by positivity)))
        have hgt : η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)| :=
          (Finset.mem_filter.mp hxy).2
        have hge1 :
            1 ≤ |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)| ^ (2 * r) /
              η ^ (2 * r) := by
          rw [one_le_div (pow_pos hη0 _)]
          exact pow_le_pow_left₀ hη0.le hgt.le _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (hwt_nn xy)
      refine h1.trans ?_
      have hpull :
          ∑ xy : X × X,
            E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 *
              (|expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)| ^ (2 * r) /
                η ^ (2 * r)) =
          (∑ x : X, ∑ y : X, E.weight x * seqFinalProb E n r hr1 x y *
            |expectVal (O j) (E.state x) - expectVal (O j) (E.state y)| ^ (2 * r)) /
            η ^ (2 * r) := by
        rw [Fintype.sum_prod_type, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hpull]
      have hmom := finite_ensemble_moment_bound E hr1 hn1 (hO j)
      calc _ ≤ (momentCoeff r / (n : ℝ) ^ r) / η ^ (2 * r) :=
            div_le_div_of_nonneg_right hmom (by positivity)
        _ = momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r)) := div_div _ _ _
    have hsum_le :
        ∑ j : Fin M,
          ∑ xy : X × X with η < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
            E.weight xy.1 * seqFinalProb E n r hr1 xy.1 xy.2 ≤
        (M : ℝ) * (momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r))) := by
      calc _ ≤ ∑ _j : Fin M, (momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r))) :=
            Finset.sum_le_sum fun j _ ↦ hmarkov j
        _ = _ := by simp
    refine hsum_le.trans ?_
    have htarget_pow : target ^ r * η ^ (2 * r) = momentCoeff r * ((M : ℝ) / δ) := by
      dsimp only [target]
      rw [mul_pow, mul_pow, _root_.one_div_pow,
        ← Real.rpow_natCast ((momentCoeff r) ^ (1 / (r : ℝ))) r, ← Real.rpow_mul hCpos.le,
        one_div_mul_cancel (by positivity), Real.rpow_one,
        ← Real.rpow_natCast (((M : ℝ) / δ) ^ (1 / (r : ℝ))) r,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one,
        ← pow_mul]
      field_simp [hη0.ne']
    have hdenom_ge : momentCoeff r * ((M : ℝ) / δ) ≤ (n : ℝ) ^ r * η ^ (2 * r) := by
      rw [← htarget_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn_ge r) (by positivity)
    have hdiv : (M : ℝ) * momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r)) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hdenom_ge hδ0.le
      have hsimp : δ * (momentCoeff r * ((M : ℝ) / δ)) = (M : ℝ) * momentCoeff r := by
        field_simp [hδ0.ne']
      linarith
    linarith [show (M : ℝ) * (momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r))) =
      (M : ℝ) * momentCoeff r / ((n : ℝ) ^ r * η ^ (2 * r)) by ring]
  · -- Copy complexity bound `T = r * n ≤ (C / η²) exp(C S)`
    have hCr_exp : (momentCoeff r) ^ (1 / (r : ℝ)) ≤ Real.exp (2 * C₀ * S) := by
      rw [Real.rpow_def_of_pos hCpos]
      refine Real.exp_le_exp.mpr ?_
      have hlogC := hC₀ r hr1
      have h1 : Real.log (momentCoeff r) * (1 / (r : ℝ)) ≤ C₀ * (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hlogC (show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity)
        refine hmul.trans_eq ?_
        have hrne : (r : ℝ) ≠ 0 := by positivity
        field_simp [hrne]
      exact h1.trans (by nlinarith)
    have hM_exp : ((M : ℝ) / δ) ^ (1 / (r : ℝ)) ≤ Real.exp S := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : Real.log ((M : ℝ) / δ) ≤ S ^ 2 := by
        dsimp only [S]
        rw [Real.sq_sqrt (by linarith)]
        refine Real.log_le_log (by positivity) ?_
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : (M : ℝ) ≤ Real.exp 1 * M := by nlinarith
        exact div_le_div_of_nonneg_right h1 hδ0.le
      have h1 : Real.log ((M : ℝ) / δ) * (1 / (r : ℝ)) ≤ S ^ 2 * (1 / S) := by
        have hlog_nn : 0 ≤ Real.log ((M : ℝ) / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
        exact mul_le_mul hlog_le (one_div_le_one_div_of_le (by linarith) hr_ge_S)
          (by positivity) (by positivity)
      refine h1.trans_eq ?_
      field_simp [(by linarith : S ≠ 0)]
    have hr_exp : (r : ℝ) ≤ 2 * Real.exp S := by
      have hS_exp : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
      linarith
    have hC4 : (4 : ℝ) ≤ C := le_max_left _ _
    have hCexp : 2 * C₀ + 2 ≤ C := le_max_right _ _
    rw [Nat.cast_mul]
    calc (r : ℝ) * (n : ℝ)
        ≤ (r : ℝ) * (2 * target) := mul_le_mul_of_nonneg_left hn_le (Nat.cast_nonneg r)
      _ = 2 * (r : ℝ) * ((1 / η ^ 2) * (momentCoeff r) ^ (1 / (r : ℝ)) *
            ((M : ℝ) / δ) ^ (1 / (r : ℝ))) := by dsimp only [target]; ring
      _ ≤ 2 * (2 * Real.exp S) * ((1 / η ^ 2) * Real.exp (2 * C₀ * S) * Real.exp S) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hr_exp (by norm_num))
            (mul_le_mul (mul_le_mul_of_nonneg_left hCr_exp (by positivity)) hM_exp
              (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (4 / η ^ 2) * Real.exp ((2 * C₀ + 2) * S) := by
          rw [show (2 * C₀ + 2) * S = S + (2 * C₀ * S + S) by ring, Real.exp_add, Real.exp_add]
          ring
      _ ≤ (C / η ^ 2) * Real.exp (C * S) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hC4 (sq_nonneg η))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCexp (by linarith)))
            (Real.exp_nonneg _) (by positivity)

end Papers.arxiv_2608_06345
