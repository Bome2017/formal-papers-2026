module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import PaperLib.Analysis.SpecialFunctions.StirlingBinet

/-!
# Finite Binomial Atom Lower Bound (`lem:binomial-atom`)

Formalization of Supporting Lemma `lem:binomial-atom` from Section A / Section B of
`arXiv:2610.10860`, giving an explicit uniform lower bound on central binomial probabilities
via Robbins' Stirling inequalities and quadratic KL divergence bounds.
-/

public section

namespace Papers.arxiv_2610_10860

/-! ### 1. Finite binomial atom lower bound (`lem:binomial-atom`) -/

section BinomialAtom

private lemma kl_div_quadratic_bound {q p : ℝ} (hp0 : 1 / 3 ≤ p) (hp1 : p ≤ 2 / 3)
    (hq0 : 1 / 4 ≤ q) (hq1 : q ≤ 3 / 4) :
    -q * Real.log (p / q) - (1 - q) * Real.log ((1 - p) / (1 - q)) ≤ 8 / 3 * (q - p) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))
  let f' : ℝ → ℝ := fun x ↦ Real.log (x / p) - Real.log ((1 - x) / (1 - p))
  let g : ℝ → ℝ := fun x ↦ 8 / 3 * (x - p) ^ 2 - f x
  let g' : ℝ → ℝ := fun x ↦ 16 / 3 * (x - p) - f' x
  have hp_pos : 0 < p := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hf_eq : -q * Real.log (p / q) - (1 - q) * Real.log ((1 - p) / (1 - q)) = f q := by
    dsimp only [f]
    rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith),
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]; ring
  have hf_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx0 : 0 < x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ t / p) (1 / p) x := by
      simpa using (hasDerivAt_id x).div_const p
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - p)) (-1 / (1 - p)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).div_const (1 - p)
    have h1mt : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hd1 := (hasDerivAt_id x).fun_mul (h1.log (div_pos hx0 hp_pos).ne')
    have hd2 := h1mt.fun_mul (h2.log (div_pos h1mx h1mp).ne')
    convert hd1.fun_add hd2 using 1
    · rfl
    · rw [show f' x = Real.log (x / p) - Real.log ((1 - x) / (1 - p)) from rfl, id_eq]
      field_simp [hx0.ne', h1mx.ne', hp_pos.ne', h1mp.ne']; ring
  have hf'_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      HasDerivAt f' (1 / (x * (1 - x))) x := fun x hx ↦ by
    have hx0 : 0 < x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ t / p) (1 / p) x := by
      simpa using (hasDerivAt_id x).div_const p
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - p)) (-1 / (1 - p)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).div_const (1 - p)
    convert (h1.log (div_pos hx0 hp_pos).ne').fun_sub
      (h2.log (div_pos h1mx h1mp).ne') using 1
    field_simp [hx0.ne', h1mx.ne', hp_pos.ne', h1mp.ne']; ring
  have hg_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - p) 1 x := by
      simpa using (hasDerivAt_id x).sub_const p
    have hsq : HasDerivAt (fun t : ℝ ↦ 8 / 3 * (t - p) ^ 2) (16 / 3 * (x - p)) x := by
      convert (hsub.fun_pow 2).const_mul (8 / 3 : ℝ) using 1; ring
    exact hsq.fun_sub (hf_deriv x hx)
  have hg'_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      HasDerivAt g' (16 / 3 - 1 / (x * (1 - x))) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 16 / 3 * (t - p)) (16 / 3 : ℝ) x := by
      simpa using ((hasDerivAt_id x).sub_const p).const_mul (16 / 3 : ℝ)
    exact h1.fun_sub (hf'_deriv x hx)
  have hg'_mono : MonotoneOn g' (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' := interior_subset hx
    rw [(hg'_deriv x hx').deriv]
    have hinv : 1 / (x * (1 - x)) ≤ 16 / 3 := by
      rw [div_le_iff₀ (by nlinarith [hx'.1, hx'.2])]; nlinarith [hx'.1, hx'.2]
    linarith
  have hp_mem : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith, by linarith⟩
  have hgp_zero : g p = 0 := by
    dsimp only [g, f]; simp [div_self hp_pos.ne', div_self h1mp.ne']
  have hg'p_zero : g' p = 0 := by
    dsimp only [g', f']; simp [div_self hp_pos.ne', div_self h1mp.ne']
  have hg_cont : ContinuousOn g (Set.Icc (1 / 4 : ℝ) (3 / 4)) := fun x hx ↦
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg_nonneg : 0 ≤ g q := by
    rcases le_total p q with hpq | hqp
    · rw [← hgp_zero]
      refine (monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hg_cont.mono (Set.Icc_subset_Icc_left hp_mem.1))
        (fun x hx ↦ (hg_deriv x (Set.Icc_subset_Icc_left hp_mem.1
          (interior_subset hx))).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_) ⟨le_rfl, hp_mem.2⟩ ⟨hpq, hq1⟩ hpq
      have hxi := interior_subset hx
      rw [(hg_deriv x (Set.Icc_subset_Icc_left hp_mem.1 hxi)).deriv, ← hg'p_zero]
      exact hg'_mono hp_mem (Set.Icc_subset_Icc_left hp_mem.1 hxi) hxi.1
    · rw [← hgp_zero]
      refine (antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hg_cont.mono (Set.Icc_subset_Icc_right hp_mem.2))
        (fun x hx ↦ (hg_deriv x (Set.Icc_subset_Icc_right hp_mem.2
          (interior_subset hx))).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_) ⟨hq0, hqp⟩ ⟨hp_mem.1, le_rfl⟩ hqp
      have hxi := interior_subset hx
      rw [(hg_deriv x (Set.Icc_subset_Icc_right hp_mem.2 hxi)).deriv, ← hg'p_zero]
      exact hg'_mono (Set.Icc_subset_Icc_right hp_mem.2 hxi) hp_mem hxi.2
  rw [hf_eq]; dsimp only [g] at hg_nonneg; linarith

/-- Explicit finite binomial atom lower bound (`lem:binomial-atom`):
for $n \ge \max(4, \lceil 144 A^2 \rceil)$, $p \in [1/3, 2/3]$, and $|j - np| \le A \sqrt{n}$,
$\mathbb{P}\{\mathrm{Bin}(n, p) = j\} \ge \frac{c_A}{\sqrt{n}}$ with
$c_A = \sqrt{2/\pi} \exp(-2/3 - 8 A^2 / 3)$. -/
theorem binomialAtom_ge {A : ℝ} (hA : 0 < A) {n j : ℕ}
    (hn : max 4 ⌈144 * A ^ 2⌉₊ ≤ n) {p : ℝ} (hp0 : 1 / 3 ≤ p) (hp1 : p ≤ 2 / 3)
    (hj : j ≤ n) (hdev : |(j : ℝ) - (n : ℝ) * p| ≤ A * Real.sqrt n) :
    (Real.sqrt (2 / Real.pi) * Real.exp (-2 / 3 - 8 / 3 * A ^ 2)) / Real.sqrt n ≤
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h144 : 144 * A ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hA_div : A / Real.sqrt n ≤ 1 / 12 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : (12 * A) ^ 2 ≤ (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; linarith
    nlinarith [sq_nonneg (Real.sqrt n - 12 * A), (by linarith : 0 ≤ 12 * A)]
  set q : ℝ := (j : ℝ) / n
  have hqp : |q - p| ≤ A / Real.sqrt n := by
    rw [show q - p = ((j : ℝ) - (n : ℝ) * p) / n by dsimp only [q]; field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc |(j : ℝ) - (n : ℝ) * p| ≤ A * Real.sqrt n := hdev
      _ = (A / Real.sqrt n) * (Real.sqrt n * Real.sqrt n) := by field_simp [hsqrt_pos.ne']
      _ = (A / Real.sqrt n) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hq0 : 1 / 4 ≤ q := by linarith [(abs_le.mp (hqp.trans hA_div)).1]
  have hq1 : q ≤ 3 / 4 := by linarith [(abs_le.mp (hqp.trans hA_div)).2]
  have hj_ge_n4 : (n : ℝ) / 4 ≤ (j : ℝ) := by linarith [(le_div_iff₀ hn_pos).mp hq0]
  have hnj_ge_n4 : (n : ℝ) / 4 ≤ ((n - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj]; linarith [(div_le_iff₀ hn_pos).mp hq1]
  have hj_ge1 : 1 ≤ j := by exact_mod_cast (by linarith [hj_ge_n4] : (1 : ℝ) ≤ j)
  have hnmj_ge1 : 1 ≤ n - j := by exact_mod_cast (by linarith [hnj_ge_n4] : (1 : ℝ) ≤ (n - j : ℕ))
  have hst_n := Real.stirling_robbins_lt_factorial (by omega : 1 ≤ n)
  have hst_j := Real.factorial_lt_stirling_robbins hj_ge1
  have hst_nj := Real.factorial_lt_stirling_robbins hnmj_ge1
  have hfac_j_pos : (0 : ℝ) < j.factorial := by positivity
  have hfac_nj_pos : (0 : ℝ) < (n - j).factorial := by positivity
  have hchoose_eq : (n.choose j : ℝ) =
      (n.factorial : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hj
    rw [mul_assoc] at hmul
    exact eq_div_of_mul_eq (mul_pos hfac_j_pos hfac_nj_pos).ne' (by exact_mod_cast hmul)
  have hden_lt : (j.factorial : ℝ) * ((n - j).factorial : ℝ) <
      (Real.sqrt (2 * Real.pi * j) * ((j : ℝ) / Real.exp 1) ^ j *
        Real.exp (1 / (12 * (j : ℝ)))) *
      (Real.sqrt (2 * Real.pi * ((n - j : ℕ) : ℝ)) *
        (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j) *
        Real.exp (1 / (12 * ((n - j : ℕ) : ℝ)))) :=
    mul_lt_mul hst_j hst_nj.le (by positivity) (by positivity)
  have hchoose_gt :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ) + 1))) /
        ((Real.sqrt (2 * Real.pi * j) * ((j : ℝ) / Real.exp 1) ^ j *
            Real.exp (1 / (12 * (j : ℝ)))) *
          (Real.sqrt (2 * Real.pi * ((n - j : ℕ) : ℝ)) *
            (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j) *
            Real.exp (1 / (12 * ((n - j : ℕ) : ℝ))))) < (n.choose j : ℝ) := by
    rw [hchoose_eq]
    exact (div_lt_div_of_pos_left (by positivity) (mul_pos hfac_j_pos hfac_nj_pos) hden_lt).trans
      (div_lt_div_of_pos_right hst_n (mul_pos hfac_j_pos hfac_nj_pos))
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj_ge1
  have hnj_pos : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast hnmj_ge1
  have hpi_pos := Real.pi_pos
  have hj_eq : (j : ℝ) = (n : ℝ) * q := by dsimp only [q]; field_simp [hn_pos.ne']
  have hnj_eq : ((n - j : ℕ) : ℝ) = (n : ℝ) * (1 - q) := by
    rw [Nat.cast_sub hj]; dsimp only [q]; field_simp [hn_pos.ne']
  have hq_pos : 0 < q := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hp_pos : 0 < p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hsqrt_id : Real.sqrt (2 * Real.pi * n) /
      (Real.sqrt (2 * Real.pi * j) * Real.sqrt (2 * Real.pi * ((n - j : ℕ) : ℝ))) =
      Real.sqrt (1 / (2 * Real.pi * (n : ℝ) * q * (1 - q))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; rw [hj_eq, hnj_eq]; field_simp [hn_pos.ne', hpi_pos.ne', hq_pos.ne', h1mq_pos.ne']
  have hexp_e_id : ((n : ℝ) / Real.exp 1) ^ n /
      (((j : ℝ) / Real.exp 1) ^ j * (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j)) =
      (n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j)) := by
    rw [div_pow, div_pow, div_pow]
    have hpow_e : Real.exp 1 ^ j * Real.exp 1 ^ (n - j) = Real.exp 1 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    field_simp [(Real.exp_pos 1).ne', hj_pos.ne', hnj_pos.ne', hn_pos.ne']; rw [hpow_e]
  have hpow_entropy : ((n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j))) *
      (p ^ j * (1 - p) ^ (n - j)) =
      Real.exp ((n : ℝ) * (q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q)))) := by
    have hlog : Real.log (((n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j))) *
        (p ^ j * (1 - p) ^ (n - j))) =
        (n : ℝ) * (q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q))) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div h1mp_pos.ne' h1mq_pos.ne',
        hj_eq, hnj_eq, Real.log_mul hn_pos.ne' hq_pos.ne', Real.log_mul hn_pos.ne' h1mq_pos.ne']
      ring
    rw [← hlog, Real.exp_log (by positivity)]
  have hrem_ge : Real.exp (-2 / 3) ≤ Real.exp (1 / (12 * (n : ℝ) + 1)) /
      (Real.exp (1 / (12 * (j : ℝ))) * Real.exp (1 / (12 * ((n - j : ℕ) : ℝ)))) := by
    rw [← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
    have hr_j : 1 / (12 * (j : ℝ)) ≤ 1 / (3 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hr_nj : 1 / (12 * ((n - j : ℕ) : ℝ)) ≤ 1 / (3 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h23n : 2 / (3 * (n : ℝ)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsum : 1 / (3 * (n : ℝ)) + 1 / (3 * (n : ℝ)) = 2 / (3 * (n : ℝ)) := by ring
    linarith [(by positivity : 0 < 1 / (12 * (n : ℝ) + 1))]
  have hsqrt_ge : Real.sqrt (2 / Real.pi) / Real.sqrt n ≤
      Real.sqrt (1 / (2 * Real.pi * (n : ℝ) * q * (1 - q))) := by
    have hq_prod : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    rw [← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hden_pos : 0 < 2 * Real.pi * (n : ℝ) * q * (1 - q) :=
      mul_pos (mul_pos (by positivity) hq_pos) h1mq_pos
    calc (2 / Real.pi) / n = 1 / (2 * Real.pi * n * (1 / 4)) := by
          field_simp [hpi_pos.ne', hn_pos.ne']; ring
      _ ≤ 1 / (2 * Real.pi * n * q * (1 - q)) := div_le_div_of_nonneg_left (by norm_num)
          hden_pos (by
            rw [mul_assoc (2 * Real.pi * (n : ℝ))]
            exact mul_le_mul_of_nonneg_left hq_prod (by positivity))
  have hkl_exp : Real.exp (-8 / 3 * A ^ 2) ≤
      Real.exp ((n : ℝ) * (q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q)))) := by
    rw [Real.exp_le_exp]
    have hqp_sq : (q - p) ^ 2 ≤ A ^ 2 / n := by
      have hsq : |q - p| ^ 2 ≤ (A / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hqp 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hbound : (n : ℝ) * (8 / 3 * (q - p) ^ 2) ≤ 8 / 3 * A ^ 2 := by
      calc (n : ℝ) * (8 / 3 * (q - p) ^ 2) ≤ (n : ℝ) * (8 / 3 * (A ^ 2 / n)) := by gcongr
        _ = 8 / 3 * A ^ 2 := by field_simp [hn_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (kl_div_quadratic_bound hp0 hp1 hq0 hq1) hn_pos.le]
  have hsplit_choose :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ) + 1))) /
        ((Real.sqrt (2 * Real.pi * j) * ((j : ℝ) / Real.exp 1) ^ j *
            Real.exp (1 / (12 * (j : ℝ)))) *
          (Real.sqrt (2 * Real.pi * ((n - j : ℕ) : ℝ)) *
            (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j) *
            Real.exp (1 / (12 * ((n - j : ℕ) : ℝ))))) =
      Real.sqrt (1 / (2 * Real.pi * (n : ℝ) * q * (1 - q))) *
        ((n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j))) *
        (Real.exp (1 / (12 * (n : ℝ) + 1)) /
          (Real.exp (1 / (12 * (j : ℝ))) * Real.exp (1 / (12 * ((n - j : ℕ) : ℝ))))) := by
    rw [← hsqrt_id, ← hexp_e_id]; ring
  calc (Real.sqrt (2 / Real.pi) * Real.exp (-2 / 3 - 8 / 3 * A ^ 2)) / Real.sqrt n
      = (Real.sqrt (2 / Real.pi) / Real.sqrt n) * Real.exp (-8 / 3 * A ^ 2) *
          Real.exp (-2 / 3) := by
          rw [show (-2 / 3 - 8 / 3 * A ^ 2 : ℝ) = (-8 / 3 * A ^ 2) + (-2 / 3) by ring,
            Real.exp_add]; ring
    _ ≤ Real.sqrt (1 / (2 * Real.pi * (n : ℝ) * q * (1 - q))) *
          Real.exp ((n : ℝ) * (q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q)))) *
          (Real.exp (1 / (12 * (n : ℝ) + 1)) /
            (Real.exp (1 / (12 * (j : ℝ))) * Real.exp (1 / (12 * ((n - j : ℕ) : ℝ))))) := by
        gcongr
    _ = (Real.sqrt (1 / (2 * Real.pi * (n : ℝ) * q * (1 - q))) *
          ((n : ℝ) ^ n / ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j))) *
          (Real.exp (1 / (12 * (n : ℝ) + 1)) /
            (Real.exp (1 / (12 * (j : ℝ))) * Real.exp (1 / (12 * ((n - j : ℕ) : ℝ)))))) *
          (p ^ j * (1 - p) ^ (n - j)) := by rw [← hpow_entropy]; ring
    _ ≤ (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by
        rw [← hsplit_choose]; exact (mul_lt_mul_of_pos_right hchoose_gt (by positivity)).le
    _ = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by ring

/-- Existential finite binomial atom lower bound (`lem:binomial-atom`). -/
theorem lem_binomial_atom {A : ℝ} (hA : 0 < A) :
    ∃ c_A > 0, ∃ n_A ≥ 1, ∀ n : ℕ, n_A ≤ n → ∀ p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), ∀ j : ℕ,
      j ≤ n → |(j : ℝ) - (n : ℝ) * p| ≤ A * Real.sqrt n →
      c_A / Real.sqrt n ≤ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
  ⟨Real.sqrt (2 / Real.pi) * Real.exp (-2 / 3 - 8 / 3 * A ^ 2), by positivity,
    max 4 ⌈144 * A ^ 2⌉₊, le_trans (by omega) (le_max_left _ _),
    fun _ hn _ hp _ hj hdev ↦ binomialAtom_ge hA hn hp.1 hp.2 hj hdev⟩

end BinomialAtom

end Papers.arxiv_2610_10860
