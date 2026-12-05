module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.GeneralRates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hybrid Potential and Log-Ratio Crossing Estimates (`arXiv:2605.28613`)

Establishes elementary exponential/logarithm Taylor bounds, the hybrid comparison potential
`fHyb` and gap function `gapH`, monotonicity of `gapH` on `[x_c, x_mid]` for `N ≥ 4`, and the
midpoint-crossing log-ratio bound `crossing_log_ratio_le`.
-/

public section

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### 1. Elementary Taylor / Log Bounds -/

theorem le_of_deriv_nonneg (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have hm : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (fun x hx ↦ by
        rw [interior_Icc] at hx; obtain ⟨_, hd, _⟩ := hd x hx
        exact hd.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; obtain ⟨_, hd, h0⟩ := hd x hx; rw [hd.deriv]; exact h0)
  exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hle := le_of_deriv_nonneg (fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) hu (by fun_prop)
    fun x _ ↦ by
    have h1 := (((hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)).fun_add
      ((hasDerivAt_pow 2 x).div_const 2))
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact ⟨-1 + x + Real.exp (-x), (h1.fun_sub h2).congr_deriv (by norm_num),
      by linarith [Real.add_one_le_exp (-x)]⟩
  norm_num at hle; linarith

theorem exp_neg_le_quartic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have h3 : ∀ x : ℝ, 0 ≤ x → 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := fun x hx ↦ by
    have hle := le_of_deriv_nonneg (fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      hx (by fun_prop) fun t ht ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      have h2 := ((((hasDerivAt_const t 1).fun_sub (hasDerivAt_id' t)).fun_add
        ((hasDerivAt_pow 2 t).div_const 2)).fun_sub ((hasDerivAt_pow 3 t).div_const 6))
      exact ⟨1 - t + t ^ 2 / 2 - Real.exp (-t), (h1.fun_sub h2).congr_deriv (by norm_num; ring),
        by linarith [exp_neg_le_quad ht.1.le]⟩
    norm_num at hle; linarith
  have hle := le_of_deriv_nonneg
    (fun t ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t)) hu (by fun_prop)
    fun t ht ↦ by
    have h1 := (((((hasDerivAt_const t 1).fun_sub (hasDerivAt_id' t)).fun_add
      ((hasDerivAt_pow 2 t).div_const 2)).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24))
    have h2 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact ⟨-1 + t - t ^ 2 / 2 + t ^ 3 / 6 + Real.exp (-t),
      (h1.fun_sub h2).congr_deriv (by norm_num; ring), by linarith [h3 t ht.1.le]⟩
  norm_num at hle; linarith

theorem abs_log_one_sub_le_eleven_tenths {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 6 / 35) :
    Real.exp (-(11 / 10 : ℝ) * r) ≤ 1 - r ∧ |Real.log (1 - r)| ≤ (11 / 10 : ℝ) * r := by
  set u := (11 / 10 : ℝ) * r
  have hu₀ : 0 < u := by positivity
  have hu_ub : u ≤ 33 / 175 := by dsimp only [u]; linarith
  have hinner : u / 2 - u ^ 2 / 6 + u ^ 3 / 24 - 1 / 11 ≤ 0 := by
    rcases le_or_gt u (1 / 6) with hu6 | hu6
    · have := pow_le_pow_left₀ hu₀.le hu6 3; nlinarith [sq_nonneg u]
    · have := pow_le_pow_left₀ (by norm_num) hu6.le 2
      have := pow_le_pow_left₀ hu₀.le hu_ub 3; nlinarith
  have hmul : u * (u / 2 - u ^ 2 / 6 + u ^ 3 / 24 - 1 / 11) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hu₀.le hinner
  have hexp : Real.exp (-u) ≤ 1 - r := by
    have := exp_neg_le_quartic hu₀.le
    linarith [show (10 / 11 : ℝ) * u = r by dsimp only [u]; ring]
  have h1r : 0 < 1 - r := by linarith
  refine ⟨by rwa [show -(11 / 10 : ℝ) * r = -u by dsimp only [u]; ring], ?_⟩
  rw [abs_of_neg (Real.log_neg h1r (by linarith))]
  have := (Real.le_log_iff_exp_le h1r).mpr hexp
  dsimp only [u] at this ⊢; linarith

theorem log_one_add_ge_sub_half_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  have hcont : ContinuousOn (fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)) (Set.Icc 0 x) :=
    (Real.continuousOn_log.comp (by fun_prop) fun s hs ↦ ne_of_gt (by linarith [hs.1])).sub
      (by fun_prop)
  have hle := le_of_deriv_nonneg (fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)) hx hcont
    fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      (((hasDerivAt_id' t).const_add 1).log h1t.ne').congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ s - s ^ 2 / 2) (1 - t) t :=
      ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by norm_num)
    refine ⟨_, hd1.fun_sub hd2, ?_⟩
    rw [sub_nonneg, le_div_iff₀ h1t]; nlinarith [sq_nonneg t]
  norm_num [Real.log_one] at hle; linarith

theorem log_one_add_div_one_sub_bounds {q q₀ : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ q₀)
    (hq₀1 : q₀ < 1) :
    2 * (q + q ^ 3 / 3 + q ^ 5 / 5) ≤ Real.log ((1 + q) / (1 - q)) ∧
      Real.log ((1 + q) / (1 - q)) ≤
        2 * (q + q ^ 3 / 3 + q ^ 5 / 5 + q ^ 7 / (7 * (1 - q₀ ^ 2))) := by
  have hdL : ∀ t ∈ Set.Icc 0 q, 0 < 1 - t ∧
      HasDerivAt (fun s ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hpt : 0 < 1 + t := by linarith [ht.1]
    have hdq : HasDerivAt (fun s ↦ (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t :=
      (((hasDerivAt_id' t).const_add 1).fun_div ((hasDerivAt_const t 1).fun_sub (hasDerivAt_id' t))
        h1t.ne').congr_deriv (by field_simp [h1t.ne']; ring)
    refine ⟨h1t, (hdq.log (div_pos hpt h1t).ne').congr_deriv ?_⟩
    rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]; field_simp [hpt.ne', h1t.ne']
  have hcontL : ContinuousOn (fun s ↦ Real.log ((1 + s) / (1 - s))) (Set.Icc 0 q) :=
    Real.continuousOn_log.comp
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.2]))
      fun t ht ↦ (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne'
  have hcontP1 : ContinuousOn (fun s ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) (Set.Icc 0 q) := by
    fun_prop
  have hlo : 2 * (q + q ^ 3 / 3 + q ^ 5 / 5) ≤ Real.log ((1 + q) / (1 - q)) := by
    have hle := le_of_deriv_nonneg (fun s ↦ Real.log ((1 + s) / (1 - s)) -
        2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) hq₀ (hcontL.sub hcontP1) fun t ht ↦ by
      have hL := (hdL t ⟨ht.1.le, ht.2.le⟩).2
      have hP : HasDerivAt (fun s ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
          (2 * (1 + t ^ 2 + t ^ 4)) t :=
        ((((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 3 t).div_const 3)).fun_add
          ((hasDerivAt_pow 5 t).div_const 5)).const_mul 2).congr_deriv (by norm_num)
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ⟨_, hL.fun_sub hP, ?_⟩; rw [sub_nonneg, le_div_iff₀ h1t2]
      linarith [pow_nonneg ht.1.le 6, show 2 * (1 + t ^ 2 + t ^ 4) * (1 - t ^ 2) =
        2 - 2 * t ^ 6 by ring]
    norm_num [Real.log_one] at hle; linarith
  have hcontP2 : ContinuousOn
      (fun s ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - q₀ ^ 2)))) (Set.Icc 0 q) := by
    fun_prop
  have hhi : Real.log ((1 + q) / (1 - q)) ≤
      2 * (q + q ^ 3 / 3 + q ^ 5 / 5 + q ^ 7 / (7 * (1 - q₀ ^ 2))) := by
    have hq₀2 : 0 < 1 - q₀ ^ 2 := by nlinarith [le_trans hq₀ hq]
    have hle := le_of_deriv_nonneg
      (fun s ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - q₀ ^ 2))) -
        Real.log ((1 + s) / (1 - s))) hq₀ (hcontP2.sub hcontL) fun t ht ↦ by
      have hL := (hdL t ⟨ht.1.le, ht.2.le⟩).2
      have hP : HasDerivAt (fun s ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - q₀ ^ 2))))
          (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / (1 - q₀ ^ 2))) t :=
        (((((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 3 t).div_const 3)).fun_add
          ((hasDerivAt_pow 5 t).div_const 5)).fun_add
          ((hasDerivAt_pow 7 t).div_const (7 * (1 - q₀ ^ 2)))).const_mul 2).congr_deriv
            (by norm_num; field_simp [hq₀2.ne'])
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ⟨_, hP.fun_sub hL, ?_⟩; rw [sub_nonneg, div_le_iff₀ h1t2]
      have hsub : 1 - q₀ ^ 2 ≤ 1 - t ^ 2 := by
        have := sq_le_sq' (by linarith [ht.1, ht.2, hq]) (le_trans ht.2.le hq); linarith
      rw [show 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / (1 - q₀ ^ 2)) * (1 - t ^ 2) =
        2 + 2 * t ^ 6 * ((1 - t ^ 2) / (1 - q₀ ^ 2) - 1) by field_simp [hq₀2.ne']; ring]
      nlinarith [(one_le_div hq₀2).mpr hsub, show 0 ≤ 2 * t ^ 6 by positivity]
    norm_num [Real.log_one] at hle; linarith
  exact ⟨hlo, hhi⟩

/-! ### 2. Hybrid Potential, Gap Function, and Crossing Estimate -/

theorem xmid_pow_eq {N : ℕ} (hN : 4 ≤ N) :
    ((cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))) ^ (2 * N - 2) = cConst N := by
  have hc₀ : 0 < cConst N := cConst_pos (by omega)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcast : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀.le, hcast,
    one_div_mul_cancel (by linarith : 2 * (N : ℝ) - 2 ≠ 0), Real.rpow_one]

/-- Hybrid potential comparing `t^{N - 1}(1 - t^N)` against `fHyb'`. -/
@[expose] def fHyb (N : ℕ) (x : ℝ) : ℝ :=
  -1 / (((N : ℝ) - 2) * x ^ (N - 2)) + (1 / (N : ℝ)) * Real.log (x ^ N / (1 - x ^ N))

/-- Equation lemma for `fHyb`. -/
theorem fHyb_def (N : ℕ) (x : ℝ) :
    fHyb N x =
      -1 / (((N : ℝ) - 2) * x ^ (N - 2)) + (1 / (N : ℝ)) * Real.log (x ^ N / (1 - x ^ N)) :=
  rfl

/-- Gap functional comparing the hybrid phase-1 bound with the target log ratio on `[x_c, x_mid]`.
-/
@[expose] def gapH (N : ℕ) (x : ℝ) : ℝ :=
  let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
  (11 / 10 : ℝ) * cConst N * (N : ℝ) * (fHyb N x - fHyb N xc) -
    Real.log ((N : ℝ) * (1 - xc) / (1 - x ^ N))

/-- Equation lemma for `gapH`. -/
theorem gapH_def (N : ℕ) (x : ℝ) :
    gapH N x =
      let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
      (11 / 10 : ℝ) * cConst N * (N : ℝ) * (fHyb N x - fHyb N xc) -
        Real.log ((N : ℝ) * (1 - xc) / (1 - x ^ N)) :=
  rfl

private theorem fHyb_hasDerivAt {N : ℕ} (hN : 4 ≤ N) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (fHyb N) (1 / x ^ (N - 1) + 1 / (x * (1 - x ^ N))) x := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have h1xN : 0 < 1 - x ^ N := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by omega))
  have hd1 : HasDerivAt (fun t : ℝ ↦ -1 / (((N : ℝ) - 2) * t ^ (N - 2))) (1 / x ^ (N - 1)) x := by
    have hp := (hasDerivAt_pow (N - 2) x).const_mul ((N : ℝ) - 2)
    refine ((hasDerivAt_const x (-1 : ℝ)).div hp (mul_ne_zero hN2 (pow_ne_zero _
      hx₀.ne'))).congr_deriv ?_
    have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hpow : x ^ (N - 2 - 1) * x ^ (N - 1) = (x ^ (N - 2)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [hcast]; field_simp [hN2, hx₀.ne']; linear_combination ((N : ℝ) - 2) * hpow
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / (N : ℝ)) * Real.log (t ^ N / (1 - t ^ N)))
      (1 / (x * (1 - x ^ N))) x := by
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t ^ N) (-((N : ℝ) * x ^ (N - 1))) x :=
      ((hasDerivAt_const x 1).sub (hasDerivAt_pow N x)).congr_deriv (by simp)
    have hdq : HasDerivAt (fun t : ℝ ↦ t ^ N / (1 - t ^ N))
        ((N : ℝ) * x ^ (N - 1) / (1 - x ^ N) ^ 2) x :=
      ((hasDerivAt_pow N x).div hd_den h1xN.ne').congr_deriv (by field_simp [h1xN.ne']; ring)
    refine ((hdq.log (div_pos (pow_pos hx₀ N) h1xN).ne').const_mul
      (1 / (N : ℝ))).congr_deriv ?_
    have hpow : x ^ (N - 1) * x = x ^ N := by rw [← pow_succ]; congr 1; omega
    field_simp [(by positivity : (N : ℝ) ≠ 0), hx₀.ne', h1xN.ne']; rw [hpow]
  have heq : fHyb N = fun t : ℝ ↦
      -1 / (((N : ℝ) - 2) * t ^ (N - 2)) + (1 / (N : ℝ)) * Real.log (t ^ N / (1 - t ^ N)) :=
    funext (fHyb_def N)
  rw [heq]
  exact hd1.add hd2

private theorem inv_g_le_fHyb_deriv {N : ℕ} (hN : 4 ≤ N) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    1 / (x ^ (N - 1) * (1 - x ^ N)) ≤ 1 / x ^ (N - 1) + 1 / (x * (1 - x ^ N)) := by
  have h1xN : 0 < 1 - x ^ N := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by omega))
  have hp : x ^ (N - 1) * x = x ^ N := by rw [← pow_succ]; congr 1; omega
  have h1 : 1 / (x ^ (N - 1) * (1 - x ^ N)) - 1 / x ^ (N - 1) =
      x ^ N / (x ^ (N - 1) * (1 - x ^ N)) := by
    field_simp [(pow_pos hx₀ _).ne', h1xN.ne']; ring
  have h2 : x ^ N / (x ^ (N - 1) * (1 - x ^ N)) = x / (1 - x ^ N) := by
    rw [← hp]; field_simp [(pow_pos hx₀ _).ne', h1xN.ne']
  have h3 : x / (1 - x ^ N) ≤ 1 / (x * (1 - x ^ N)) := by
    have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    rw [div_le_div_iff₀ h1xN (mul_pos hx₀ h1xN)]; nlinarith [mul_nonneg h1xN.le hx2]
  linarith

theorem fHyb_step_ge {N : ℕ} (hN : 4 ≤ N) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((2 * (N : ℝ) - 1) * 1 ^ (2 - 2 / (N : ℝ)))) (j : ℕ) :
    (j : ℝ) * η ≤
      fHyb N (scalarRec N ((cConst N) ^ ((1 : ℝ) / (N : ℝ))) η 1 j) -
        fHyb N ((cConst N) ^ ((1 : ℝ) / (N : ℝ))) := by
  set xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
  have hc₀ : 0 < cConst N := cConst_pos (by omega)
  have hxc₀ : 0 < xc := Real.rpow_pos_of_pos hc₀ _
  have hxc_lt1 : xc ^ N < 1 := by
    rw [rpow_one_div_pow_nat hc₀.le (by omega)]; exact cConst_lt_one (by omega)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hηN : η < 1 / ((N : ℝ) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) :=
    lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity) (by
      simp only [Real.one_rpow, mul_one]; linarith))
  have hlt := scalarRec_lt_of_gt (by omega) hxc₀ hxc_lt1 hη₀ hηN
  have hg_anti := gFun_antitoneOn (N := N) (μ := 1) (by omega) zero_lt_one
  rw [show (cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) = xc by rw [mul_one]] at hg_anti
  induction j with
  | zero => simp
  | succ j ih =>
      obtain ⟨hja, hjst, hj1⟩ := hlt j
      have hj1' : scalarRec N xc η 1 (j + 1) < 1 := by simpa using (hlt (j + 1)).2.2
      have hcont : ContinuousOn (fHyb N) (Set.Icc (scalarRec N xc η 1 j)
          (scalarRec N xc η 1 (j + 1))) := fun x hx ↦
        (fHyb_hasDerivAt hN (lt_of_lt_of_le (lt_of_lt_of_le hxc₀ hja) hx.1)
          (lt_of_le_of_lt hx.2 hj1')).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fHyb N)
        (fun t ↦ 1 / t ^ (N - 1) + 1 / (t * (1 - t ^ N))) hjst hcont fun x hx ↦
          fHyb_hasDerivAt hN (lt_of_lt_of_le (lt_of_lt_of_le hxc₀ hja) hx.1.le)
            (lt_of_le_of_lt hx.2.le hj1')
      have hc₀' : 0 < c := lt_of_lt_of_le (lt_of_lt_of_le hxc₀ hja) hc_mem.1.le
      have hc₁' : c < 1 := lt_of_le_of_lt hc_mem.2.le hj1'
      have hcN_lt : c ^ N < 1 := pow_lt_one₀ hc₀'.le hc₁' (by omega)
      have hderiv_lb := inv_g_le_fHyb_deriv hN hc₀' hc₁'
      have hgc_pos : 0 < c ^ (N - 1) * (1 - c ^ N) :=
        mul_pos (pow_pos hc₀' _) (sub_pos.mpr hcN_lt)
      have hg_inv := one_div_le_one_div_of_le hgc_pos
        (hg_anti hja (le_trans hja hc_mem.1.le) hc_mem.1.le)
      have hmul := (le_div_iff₀ (sub_pos.mpr hjst)).mp (le_trans hg_inv (hc_eq ▸ hderiv_lb))
      have hstep_eq : scalarRec N xc η 1 (j + 1) - scalarRec N xc η 1 j =
          η * (scalarRec N xc η 1 j ^ (N - 1) * (1 - scalarRec N xc η 1 j ^ N)) := by
        rw [scalarRec_succ]; ring
      have hj_pos : 0 < scalarRec N xc η 1 j := lt_of_lt_of_le hxc₀ hja
      have hjN_lt : scalarRec N xc η 1 j ^ N < 1 :=
        pow_lt_one₀ hj_pos.le (by simpa using hj1) (by omega)
      have hpow_ne : scalarRec N xc η 1 j ^ (N - 1) ≠ 0 := (pow_pos hj_pos _).ne'
      have h1_ne : 1 - scalarRec N xc η 1 j ^ N ≠ 0 := (sub_pos.mpr hjN_lt).ne'
      rw [hstep_eq, show 1 / (scalarRec N xc η 1 j ^ (N - 1) * (1 - scalarRec N xc η 1 j ^ N)) *
        (η * (scalarRec N xc η 1 j ^ (N - 1) * (1 - scalarRec N xc η 1 j ^ N))) = η by
        field_simp [hpow_ne, h1_ne]] at hmul
      push_cast; linarith

theorem gapH_mono {N : ℕ} (hN : 4 ≤ N) :
    MonotoneOn (gapH N) (Set.Icc ((cConst N) ^ ((1 : ℝ) / (N : ℝ)))
      ((cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2)))) := by
  set xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
  set xm := (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
  have hc₀ : 0 < cConst N := cConst_pos (by omega)
  have hxc₀ : 0 < xc := Real.rpow_pos_of_pos hc₀ _
  have hxc1 : xc < 1 := cConst_one_div_rpow_lt_one (by omega)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N2 : 0 < 2 * (N : ℝ) - 2 := by linarith
  have hxm1 : xm < 1 := Real.rpow_lt_one hc₀.le (cConst_lt_one (by omega)) (by positivity)
  have hderiv : ∀ x, 0 < x → x < 1 → HasDerivAt (gapH N)
      ((11 / 10 : ℝ) * cConst N * (N : ℝ) * (1 / x ^ (N - 1) + 1 / (x * (1 - x ^ N))) -
        (N : ℝ) * x ^ (N - 1) / (1 - x ^ N)) x := fun x hx₀ hx₁ ↦ by
    have h1xN : 0 < 1 - x ^ N := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by omega))
    have hd1 := ((fHyb_hasDerivAt hN hx₀ hx₁).sub_const (fHyb N xc)).const_mul
      ((11 / 10 : ℝ) * cConst N * (N : ℝ))
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t ^ N) (-((N : ℝ) * x ^ (N - 1))) x :=
      ((hasDerivAt_const x 1).sub (hasDerivAt_pow N x)).congr_deriv (by simp)
    have hdq : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * (1 - xc) / (1 - t ^ N))
        ((N : ℝ) * (1 - xc) * ((N : ℝ) * x ^ (N - 1)) / (1 - x ^ N) ^ 2) x :=
      ((hasDerivAt_const x ((N : ℝ) * (1 - xc))).div hd_den h1xN.ne').congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log ((N : ℝ) * (1 - xc) / (1 - t ^ N)))
        ((N : ℝ) * x ^ (N - 1) / (1 - x ^ N)) x :=
      (hdq.log (div_pos (mul_pos (by positivity) (sub_pos.mpr hxc1)) h1xN).ne').congr_deriv (by
        field_simp [(by positivity : (N : ℝ) ≠ 0), (sub_pos.mpr hxc1).ne', h1xN.ne'])
    have heq : gapH N = fun t : ℝ ↦
        (11 / 10 : ℝ) * cConst N * (N : ℝ) * (fHyb N t - fHyb N xc) -
          Real.log ((N : ℝ) * (1 - xc) / (1 - t ^ N)) :=
      funext (gapH_def N)
    rw [heq]
    exact hd1.sub hd2
  have hcont : ContinuousOn (gapH N) (Set.Icc xc xm) := fun x hx ↦
    (hderiv x (lt_of_lt_of_le hxc₀ hx.1) (lt_of_le_of_lt hx.2 hxm1)).continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc xc xm) hcont
  · intro x hx; rw [interior_Icc] at hx
    exact (hderiv x (lt_trans hxc₀ hx.1) (lt_trans hx.2 hxm1)).differentiableAt
      |>.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx
    have hx₀ : 0 < x := lt_trans hxc₀ hx.1
    have hx₁ : x < 1 := lt_trans hx.2 hxm1
    have h1xN : 0 < 1 - x ^ N := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by omega))
    rw [(hderiv x hx₀ hx₁).deriv]
    have hx_pow : x ^ (2 * N - 2) ≤ cConst N := by
      rw [← xmid_pow_eq hN]; exact pow_le_pow_left₀ hx₀.le hx.2.le _
    have h1 : (N : ℝ) * x ^ (N - 1) / (1 - x ^ N) ≤
        cConst N * (N : ℝ) * (1 / (x ^ (N - 1) * (1 - x ^ N))) := by
      rw [mul_one_div, div_le_div_iff₀ h1xN (mul_pos (pow_pos hx₀ _) h1xN)]
      calc (N : ℝ) * x ^ (N - 1) * (x ^ (N - 1) * (1 - x ^ N))
          = (N : ℝ) * x ^ (2 * N - 2) * (1 - x ^ N) := by
            rw [← mul_assoc, mul_assoc (N : ℝ), ← pow_add,
              show N - 1 + (N - 1) = 2 * N - 2 by omega]
        _ ≤ (N : ℝ) * cConst N * (1 - x ^ N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_pow (by positivity)) h1xN.le
        _ = cConst N * (N : ℝ) * (1 - x ^ N) := by ring
    have hxN_le := inv_g_le_fHyb_deriv hN hx₀ hx₁
    have hcN_nn : 0 ≤ cConst N * (N : ℝ) := mul_nonneg hc₀.le (by positivity)
    have h2 : cConst N * (N : ℝ) * (1 / (x ^ (N - 1) * (1 - x ^ N))) ≤
        (11 / 10 : ℝ) * cConst N * (N : ℝ) * (1 / (x ^ (N - 1) * (1 - x ^ N))) := by
      have : 0 ≤ 1 / (x ^ (N - 1) * (1 - x ^ N)) := by positivity
      linarith [mul_nonneg hcN_nn this]
    have h3 : (11 / 10 : ℝ) * cConst N * (N : ℝ) * (1 / (x ^ (N - 1) * (1 - x ^ N))) ≤
        (11 / 10 : ℝ) * cConst N * (N : ℝ) * (1 / x ^ (N - 1) + 1 / (x * (1 - x ^ N))) :=
      mul_le_mul_of_nonneg_left hxN_le (by positivity)
    linarith

private theorem bernoulli_sub_le_pow (n : ℕ) {t : ℝ} (_ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
      push_cast
      calc 1 - ((n : ℝ) + 1) * t ≤ 1 - ((n : ℝ) + 1) * t + (n : ℝ) * t ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t))
        _ = (1 - t) * (1 - (n : ℝ) * t) := by ring
        _ ≤ (1 - t) * (1 - t) ^ n := mul_le_mul_of_nonneg_left ih h1t
        _ = (1 - t) ^ (n + 1) := (pow_succ' (1 - t) n).symm

theorem crossing_log_ratio_le {N : ℕ} (hN : 4 ≤ N) {η z : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1 / (3 * (N : ℝ) - 2))
    (hz_lo : (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2)) -
      η * ((cConst N) ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1) * (1 - cConst N) ≤ z)
    (hz_hi : z ≤ (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))) :
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let xm := (cConst N) ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
    let r := η * (N : ℝ) * cConst N
    let rlo := η * (N : ℝ) * z ^ (2 * N - 2)
    r ≤ 6 / 35 ∧ 0 < rlo ∧ rlo ≤ r ∧
      Real.log ((1 - rlo) / (1 - r)) ≤ 1 / (29 * xc * xm) := by
  intro xc xm r rlo
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N2 : 0 < 3 * (N : ℝ) - 2 := by linarith
  have h2N1 : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hc₀ : 0 < cConst N := cConst_pos (by omega)
  have hc₁ : cConst N < 1 := cConst_lt_one (by omega)
  have h1c : 0 < 1 - cConst N := sub_pos.mpr hc₁
  have hxc₀ : 0 < xc := Real.rpow_pos_of_pos hc₀ _
  have hxm₀ : 0 < xm := Real.rpow_pos_of_pos hc₀ _
  have hxcN : xc ^ N = cConst N := rpow_one_div_pow_nat hc₀.le (by omega)
  have hxm_pow : xm ^ (2 * N - 2) = cConst N := xmid_pow_eq hN
  have hr_le : r ≤ 6 / 35 := by
    have h35 : 35 * (N : ℝ) * ((N : ℝ) - 1) ≤ 6 * (2 * (N : ℝ) - 1) * (3 * (N : ℝ) - 2) := by
      nlinarith [show 6 * (2 * (N : ℝ) - 1) * (3 * (N : ℝ) - 2) - 35 * (N : ℝ) * ((N : ℝ) - 1) =
        ((N : ℝ) - 3) * ((N : ℝ) - 4) by ring]
    have hc_eq : cConst N = ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) := cConst_def N
    rw [show r = η * (N : ℝ) * cConst N by rfl, hc_eq, mul_div_assoc',
      div_le_iff₀ h2N1]
    calc η * (N : ℝ) * ((N : ℝ) - 1) = η * ((N : ℝ) * ((N : ℝ) - 1)) := by ring
      _ ≤ (1 / (3 * (N : ℝ) - 2)) * ((N : ℝ) * ((N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hη₁.le (mul_nonneg (by positivity) (by linarith))
      _ ≤ 6 / 35 * (2 * (N : ℝ) - 1) := by
          rw [one_div_mul_eq_div, div_le_iff₀ h3N2]; linarith
  set δ := η * xc ^ (N - 1) * (1 - cConst N)
  have hδ₀ : 0 < δ := by positivity
  have hxc_le_xm : xc ≤ xm := Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁.le (by
    rw [one_div_le_one_div (by linarith) (by positivity)]; linarith)
  have hxc_pow_le : xc ^ (N - 1) ≤ xm := by
    have h1 : xc ^ (N - 1) = xc ^ (N - 2) * xc := by rw [← pow_succ]; congr 1; omega
    have h2 : xc ^ (N - 2) ≤ 1 := pow_le_one₀ hxc₀.le (cConst_one_div_rpow_lt_one (by omega)).le
    exact le_trans (by rw [h1]; exact mul_le_of_le_one_left hxc₀.le h2) hxc_le_xm
  have hδ_lt_xm : δ < xm := by
    have hη_lt1 : η < 1 := lt_of_lt_of_le hη₁ (div_le_one_of_le₀ (by linarith) h3N2.le)
    dsimp only [δ]
    calc η * xc ^ (N - 1) * (1 - cConst N) < η * xc ^ (N - 1) * 1 :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = η * xc ^ (N - 1) := mul_one _
      _ ≤ 1 * xm :=
          mul_le_mul hη_lt1.le hxc_pow_le (pow_nonneg hxc₀.le _) zero_le_one
      _ = xm := one_mul xm
  have hz₀ : 0 < z := by linarith
  have hrlo₀ : 0 < rlo := by positivity
  have hrlo_le : rlo ≤ r := mul_le_mul_of_nonneg_left
    (by rw [← hxm_pow]; exact pow_le_pow_left₀ hz₀.le hz_hi _) (by positivity)
  have h1r : 0 < 1 - r := by linarith
  have hbern := bernoulli_sub_le_pow (2 * N - 2) (div_nonneg hδ₀.le hxm₀.le)
    ((div_le_one hxm₀).mpr hδ_lt_xm.le)
  rw [show ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 by
    rw [Nat.cast_sub (by omega)]; push_cast; ring] at hbern
  have hz_pow_lb : cConst N * (1 - (2 * (N : ℝ) - 2) * (δ / xm)) ≤ z ^ (2 * N - 2) := by
    have hxm_mul : xm * (1 - δ / xm) ≤ z := by
      rw [show xm * (1 - δ / xm) = xm - δ by field_simp [hxm₀.ne']]; linarith
    calc cConst N * (1 - (2 * (N : ℝ) - 2) * (δ / xm))
        ≤ xm ^ (2 * N - 2) * (1 - δ / xm) ^ (2 * N - 2) := by
          rw [hxm_pow]; exact mul_le_mul_of_nonneg_left hbern hc₀.le
      _ = (xm * (1 - δ / xm)) ^ (2 * N - 2) := (mul_pow _ _ _).symm
      _ ≤ z ^ (2 * N - 2) :=
          pow_le_pow_left₀ (mul_nonneg hxm₀.le (sub_nonneg.mpr ((div_le_one hxm₀).mpr
            hδ_lt_xm.le))) hxm_mul _
  have hxc_sub : xc ^ (N - 1) = cConst N / xc := by
    have hp : xc ^ (N - 1) * xc = xc ^ N := by rw [← pow_succ]; congr 1; omega
    field_simp [hxc₀.ne']; rw [hp, hxcN]
  have hr_diff : r - rlo ≤
      η ^ 2 * (N : ℝ) * (2 * (N : ℝ) - 2) * cConst N ^ 2 * (1 - cConst N) / (xc * xm) := by
    have hmul_lb := mul_le_mul_of_nonneg_left hz_pow_lb (by positivity : 0 ≤ η * (N : ℝ))
    have hexp_eq : η * (N : ℝ) * (cConst N * (1 - (2 * (N : ℝ) - 2) * (δ / xm))) =
        r - η * (N : ℝ) * (cConst N * ((2 * (N : ℝ) - 2) * (δ / xm))) := by
      dsimp only [r]; ring
    have h1 : r - rlo ≤ η * (N : ℝ) * (cConst N * ((2 * (N : ℝ) - 2) * (δ / xm))) := by
      dsimp only [rlo] at hmul_lb ⊢; linarith
    refine le_trans h1 ?_; dsimp only [δ]; rw [hxc_sub]
    have heq : η * (N : ℝ) * (cConst N * ((2 * (N : ℝ) - 2) * (η * (cConst N / xc) *
        (1 - cConst N) / xm))) =
        η ^ 2 * (N : ℝ) * (2 * (N : ℝ) - 2) * cConst N ^ 2 * (1 - cConst N) / (xc * xm) := by
      field_simp [hxc₀.ne', hxm₀.ne']
    exact heq.le
  have hpoly : 35 * (N : ℝ) * (2 * (N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ) ≤
      (3 * (N : ℝ) - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 3 := by
    have hid : (3 * (N : ℝ) - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 3 -
        35 * (N : ℝ) * (2 * (N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ) =
        2 * (N : ℝ) ^ 5 + 6 * (N : ℝ) ^ 4 + (N : ℝ) ^ 2 * (20 * (N : ℝ) - 59) +
          (36 * (N : ℝ) - 4) := by ring
    nlinarith [pow_pos (by linarith : (0 : ℝ) < (N : ℝ)) 5,
      pow_pos (by linarith : (0 : ℝ) < (N : ℝ)) 4, sq_nonneg (N : ℝ)]
  have hnum_le : η ^ 2 * (N : ℝ) * (2 * (N : ℝ) - 2) * cConst N ^ 2 * (1 - cConst N) ≤
      29 / 35 / 29 := by
    have hη_sq : η ^ 2 ≤ 1 / (3 * (N : ℝ) - 2) ^ 2 := by
      have := pow_le_pow_left₀ hη₀.le hη₁.le 2; rwa [div_pow, one_pow] at this
    have hc_eq : cConst N = ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) := cConst_def N
    have h1c_eq : 1 - cConst N = (N : ℝ) / (2 * (N : ℝ) - 1) := by
      rw [hc_eq, one_sub_div h2N1.ne']; ring
    calc η ^ 2 * (N : ℝ) * (2 * (N : ℝ) - 2) * cConst N ^ 2 * (1 - cConst N)
        ≤ (1 / (3 * (N : ℝ) - 2) ^ 2) * (N : ℝ) * (2 * (N : ℝ) - 2) *
            (((N : ℝ) - 1) / (2 * (N : ℝ) - 1)) ^ 2 * ((N : ℝ) / (2 * (N : ℝ) - 1)) := by
          rw [h1c_eq, hc_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_sq (by positivity))
              (by linarith)) (by positivity)) (by positivity)
      _ = ((N : ℝ) * (2 * (N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ)) /
            ((3 * (N : ℝ) - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 3) := by
          field_simp [h3N2.ne', h2N1.ne']
      _ ≤ 1 / 35 := by
          rw [div_le_div_iff₀ (mul_pos (pow_pos h3N2 2) (pow_pos h2N1 3)) (by norm_num)]; linarith
      _ = 29 / 35 / 29 := by norm_num
  have hlog_ub : Real.log ((1 - rlo) / (1 - r)) ≤ (r - rlo) / (1 - r) := by
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - rlo) h1r)
    have hsub : (1 - rlo) / (1 - r) - 1 = (r - rlo) / (1 - r) := by field_simp [h1r.ne']; ring
    linarith
  have hfinal : (r - rlo) / (1 - r) ≤ 1 / (29 * xc * xm) := by
    calc (r - rlo) / (1 - r)
        ≤ (29 / 35 / 29 / (xc * xm)) / (29 / 35) :=
          div_le_div₀ (by positivity) (le_trans hr_diff (div_le_div_of_nonneg_right hnum_le
            (by positivity))) (by norm_num) (by linarith)
      _ = 1 / (29 * xc * xm) := by field_simp [hxc₀.ne', hxm₀.ne']
  exact ⟨hr_le, hrlo₀, hrlo_le, le_trans hlog_ub hfinal⟩

end Papers.arxiv_2605_28613
