module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Nichita, "Remembering Solomon
   Marcus", arXiv:2609.18224 (v1), https://arxiv.org/abs/2609.18224v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18224.Defs

/-!
# Real Operations, Generalized Logarithms, and Mean Inequalities (`arXiv:2609.18224v1`)

This module formalizes Sections 1 and 2 of Florin Nichita, *Remembering Solomon Marcus*
(`arXiv:2609.18224v1`), covering the arithmetic identities from Section 1, the universal
logarithms $L_2, L_3$ and generalized radical $R_2$ (Section 2.1), the binary operations
$\circ$, $\oplus$, and symmetric exponentiation $\widehat{a^b}$ (Section 2.2), the two chains
of mean-type inequalities together with their sharp domain boundaries (Section 2.3), and the
extended tropical-like Euler identity on $\mathbb{R} \cup \{-\infty\}$ (Section 2.4).

## Main declarations

- Section 1: `project_euler_sum`, `complex_euler_identity`.
- Section 2.1: `univLog2_four`, `univLog2_twenty_seven`, `univLog3_sixteen`, `univLog3_one`,
  `univLog3_ten_tower`, `genRad2_four`, `univLog2_le_genRad2_of_mem`, `univLog2_one_eq_genRad2`,
  `univLog2_four_eq_genRad2`, `univLog2_256_eq_genRad2`, `exists_genRad2_lt_univLog2`.
- Section 2.2: `rpow_logAdd`, `logAdd_comm`, `logAdd_assoc`, `logAdd_self`, `logAdd_four_self`,
  `tropDeformAdd_comm`, `tropDeformAdd_three_self`, `not_tropDeformAdd_assoc`, `symmPow_comm`,
  `symmPow_eq_rpow_logb_left`, `symmPow_eq_rpow_logb_right`, `symmPow_two_two`,
  `symmPow_two_sqrt_two`, `symmPow_two_one`, `symmPow_two_four`.
- Section 2.3: `sqrt_mul_le_arith_mean`, `arith_mean_le_logAdd_sub_two`,
  `univLog2_rpow_le_sqrt_mul_of_le`, `first_mean_chain_of_le`, `first_mean_chain_diag`,
  `exists_sqrt_mul_lt_univLog2_rpow`, `genRad2_symmPow_le_sqrt_mul`,
  `arith_mean_le_tropDeformAdd_sub`, `second_mean_chain`.
- Section 2.4: `withBotTropDeformAdd_neutral`, `two_rpow_logEulerPair_sum_eq_one`.

## Source correspondence

- `SM5final5bis11.tex` Section 1: `project_euler_sum`, `complex_euler_identity`.
- `SM5final5bis11.tex` Section 2.1: `univLog2_four` through `exists_genRad2_lt_univLog2`.
- `SM5final5bis11.tex` Section 2.2: `rpow_logAdd` through `symmPow_two_four`.
- `SM5final5bis11.tex` Section 2.3: `sqrt_mul_le_arith_mean` through `second_mean_chain`.
- `SM5final5bis11.tex` Section 2.4: `withBotTropDeformAdd_neutral`,
  `two_rpow_logEulerPair_sum_eq_one`.
-/

public section

namespace Papers.arxiv_2609_18224

/-! ### Private Helpers for Base $\sqrt{2}$ -/

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := by positivity

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 :=
  le_of_lt one_lt_sqrt_two

private lemma sqrt_two_ne_one : Real.sqrt 2 ≠ 1 :=
  ne_of_gt one_lt_sqrt_two

private lemma sqrt_two_rpow_two : (Real.sqrt 2) ^ (2 : ℝ) = 2 := by
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact Real.sq_sqrt zero_le_two

private lemma sqrt_two_rpow_four : (Real.sqrt 2) ^ (4 : ℝ) = 4 := by
  have h : (4 : ℝ) = 2 + 2 := by norm_num
  rw [h, Real.rpow_add sqrt_two_pos, sqrt_two_rpow_two]
  norm_num

private lemma log_sqrt_two : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
  rw [Real.sqrt_eq_rpow, Real.log_rpow zero_lt_two]
  ring

private lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  rw [← Real.log_exp 1]
  apply Real.log_lt_log (Real.exp_pos 1)
  have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  rw [Real.exp_neg] at hthird
  have he : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have h1 : 2 / 3 * Real.exp (1 / 3 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hthird (le_of_lt hpos)
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have hpos : 0 ≤ Real.exp (1 / 3 : ℝ) := Real.exp_nonneg _
  calc
    Real.exp 1 = Real.exp (1 / 3 : ℝ) * (Real.exp (1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    _ ≤ (3 / 2) * ((3 / 2) * (3 / 2)) :=
      mul_le_mul he (mul_self_le_mul_self hpos he) (mul_nonneg hpos hpos) (by norm_num)
    _ < 4 := by norm_num

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)
  linarith

/-! ### Section 1: Arithmetic and Complex Euler Identities -/

/-- The Project Euler self-power sum $\sum_{k=1}^{10} k^k = 10405071317$ from Section 1. -/
theorem project_euler_sum : ∑ k ∈ Finset.Icc 1 10, k ^ k = 10405071317 := by
  decide

/-- Euler's identity $e^{i\pi} + 1 = 0$ in $\mathbb{C}$ from Section 1. -/
theorem complex_euler_identity : Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
  rw [mul_comm, Complex.exp_pi_mul_I]
  ring

/-! ### Section 2.1: Universal Logarithms and Generalized Radicals -/

/-- $L_2(4) = 2$. -/
theorem univLog2_four : univLog2 4 = 2 :=
  univLog2_eq_of_rpow_eq (by norm_num) (by norm_num) (by norm_num)

/-- $L_2(27) = 3$. -/
theorem univLog2_twenty_seven : univLog2 27 = 3 :=
  univLog2_eq_of_rpow_eq (by norm_num) (by norm_num) (by norm_num)

/-- $L_3(16) = L_3(2^{2^2}) = 2$. -/
theorem univLog3_sixteen : univLog3 16 = 2 :=
  univLog3_eq_of_rpow_eq (by norm_num) (by norm_num) (by norm_num)

/-- $L_3(1) = L_3(1^{1^1}) = 1$ (correcting the typographical `2` for $L_3(1^{1^1})$ on line 328
of `SM5final5bis11.tex`). -/
theorem univLog3_one : univLog3 1 = 1 :=
  univLog3_eq_of_rpow_eq le_rfl le_rfl (by norm_num)

/-- Disproof of the typographical source claim $L_3(1) = 2$. -/
theorem univLog3_one_ne_two : univLog3 1 ≠ 2 := by
  rw [univLog3_one]
  norm_num

/-- $L_3(10^{10^{10}}) = 10$. -/
theorem univLog3_ten_tower : univLog3 ((10 : ℝ) ^ ((10 : ℝ) ^ (10 : ℝ))) = 10 := by
  have hx : (1 : ℝ) ≤ (10 : ℝ) ^ ((10 : ℝ) ^ (10 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  exact univLog3_eq_of_rpow_eq hx (by norm_num) rfl

/-- $R_2(4) = \sqrt{2}^{\sqrt{\log_{\sqrt{2}} 4}} = 2$. -/
theorem genRad2_four : genRad2 4 = 2 := by
  rw [genRad2_def, ← sqrt_two_rpow_four,
    Real.logb_rpow sqrt_two_pos sqrt_two_ne_one]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hsqrt4, sqrt_two_rpow_two]

private lemma t_le_sqrt_two_rpow_of_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    t ≤ (Real.sqrt 2) ^ t := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp
  · have hlog : Real.log t ≤ t * Real.log (Real.sqrt 2) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos htpos zero_lt_two)
      rw [Real.log_div (ne_of_gt htpos) (by norm_num)] at hsub
      have h1 : 0 < 1 - Real.log 2 := sub_pos.mpr log_two_lt_one
      have h2 : 0 ≤ 1 - t / 2 := by linarith
      rw [log_sqrt_two]
      nlinarith
    calc
      t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
      _ ≤ Real.exp (t * Real.log (Real.sqrt 2)) := Real.exp_le_exp.mpr hlog
      _ = (Real.sqrt 2) ^ t := by
        rw [Real.rpow_def_of_pos sqrt_two_pos, mul_comm]

private lemma t_le_sqrt_two_rpow_of_four_le {t : ℝ} (ht4 : 4 ≤ t) :
    t ≤ (Real.sqrt 2) ^ t := by
  have htpos : 0 < t := by linarith
  have hlog : Real.log t ≤ t * Real.log (Real.sqrt 2) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div (ne_of_gt htpos) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hsub
    have hslope : (0 : ℝ) < Real.log 2 / 2 - 1 / 4 := by
      have h4 : (1 : ℝ) < 2 * Real.log 2 := by
        simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] using log_four_gt_one
      linarith
    rw [log_sqrt_two]
    nlinarith
  calc
    t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
    _ ≤ Real.exp (t * Real.log (Real.sqrt 2)) := Real.exp_le_exp.mpr hlog
    _ = (Real.sqrt 2) ^ t := by
      rw [Real.rpow_def_of_pos sqrt_two_pos, mul_comm]

/-- On $[1, 4] \cup [256, \infty)$, the universal logarithm $L_2(x)$ is bounded above by the
generalized radical $R_2(x)$. -/
theorem univLog2_le_genRad2_of_mem {x : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) 4 ∪ Set.Ici (256 : ℝ)) :
    univLog2 x ≤ genRad2 x := by
  have hx1 : 1 ≤ x := by
    rcases hx with hIcc | hIci
    · exact hIcc.1
    · linarith [show (256 : ℝ) ≤ x from hIci]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set u := Real.logb (Real.sqrt 2) x
  have hu0 : 0 ≤ u := Real.logb_nonneg one_lt_sqrt_two hx1
  set t := Real.sqrt u
  have ht0 : 0 ≤ t := Real.sqrt_nonneg u
  have hgen : genRad2 x = (Real.sqrt 2) ^ t := genRad2_def x
  have hgen1 : 1 ≤ genRad2 x := by
    rw [hgen]
    exact Real.one_le_rpow one_le_sqrt_two ht0
  rw [univLog2_le_iff hx1 hgen1]
  have ht_bound : t ≤ (Real.sqrt 2) ^ t := by
    rcases hx with hIcc | hIci
    · apply t_le_sqrt_two_rpow_of_le_two ht0
      have hu4 : u ≤ 4 := by
        calc
          u ≤ Real.logb (Real.sqrt 2) 4 :=
            Real.logb_le_logb_of_le one_lt_sqrt_two hxpos hIcc.2
          _ = Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ (4 : ℝ)) := by rw [sqrt_two_rpow_four]
          _ = 4 := Real.logb_rpow sqrt_two_pos sqrt_two_ne_one
      calc
        t ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hu4
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    · apply t_le_sqrt_two_rpow_of_four_le
      have h256 : (Real.sqrt 2) ^ (16 : ℝ) = 256 := by
        have h16 : (16 : ℝ) = (4 : ℕ) * (4 : ℝ) := by norm_num
        rw [h16, mul_comm, Real.rpow_mul (Real.sqrt_nonneg 2), sqrt_two_rpow_four]
        norm_num
      have hu16 : 16 ≤ u := by
        calc
          (16 : ℝ) = Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ (16 : ℝ)) :=
            (Real.logb_rpow sqrt_two_pos sqrt_two_ne_one).symm
          _ = Real.logb (Real.sqrt 2) 256 := by rw [h256]
          _ ≤ u := Real.logb_le_logb_of_le one_lt_sqrt_two (by norm_num) hIci
      calc
        (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ t := Real.sqrt_le_sqrt (by linarith)
  have htsq : t * t = u := Real.mul_self_sqrt hu0
  have hx_eq : x = (Real.sqrt 2) ^ (t * t) := by
    rw [htsq]
    exact (Real.rpow_logb sqrt_two_pos sqrt_two_ne_one hxpos).symm
  rw [hgen]
  calc
    x = (Real.sqrt 2) ^ (t * t) := hx_eq
    _ ≤ (Real.sqrt 2) ^ (t * (Real.sqrt 2) ^ t) :=
      Real.rpow_le_rpow_of_exponent_le one_le_sqrt_two
        (mul_le_mul_of_nonneg_left ht_bound ht0)
    _ = ((Real.sqrt 2) ^ t) ^ ((Real.sqrt 2) ^ t) := by
      rw [Real.rpow_mul (Real.sqrt_nonneg 2)]

/-- Equality $L_2(1) = R_2(1)$ at the lower endpoint $x = 1$. -/
theorem univLog2_one_eq_genRad2 : univLog2 1 = genRad2 1 := by
  have hL : univLog2 1 = 1 := univLog2_eq_of_rpow_eq le_rfl le_rfl (by norm_num)
  have hR : genRad2 1 = 1 := by simp [genRad2_def]
  rw [hL, hR]

/-- Equality $L_2(4) = R_2(4)$ at the interior boundary $x = 4$. -/
theorem univLog2_four_eq_genRad2 : univLog2 4 = genRad2 4 := by
  rw [univLog2_four, genRad2_four]

/-- Equality $L_2(256) = R_2(256)$ at the upper boundary $x = 256$. -/
theorem univLog2_256_eq_genRad2 : univLog2 256 = genRad2 256 := by
  have hL : univLog2 256 = 4 :=
    univLog2_eq_of_rpow_eq (by norm_num) (by norm_num) (by norm_num)
  have h256 : (Real.sqrt 2) ^ (16 : ℝ) = 256 := by
    have h16 : (16 : ℝ) = (4 : ℕ) * (4 : ℝ) := by norm_num
    rw [h16, mul_comm, Real.rpow_mul (Real.sqrt_nonneg 2), sqrt_two_rpow_four]
    norm_num
  have hR : genRad2 256 = 4 := by
    rw [genRad2_def, ← h256, Real.logb_rpow sqrt_two_pos sqrt_two_ne_one]
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt16, sqrt_two_rpow_four]
  rw [hL, hR]

/-- Strict reversal $R_2(x) < L_2(x)$ in the gap $(4, 256)$, witnessed by $x = 16\sqrt{2}$. -/
theorem exists_genRad2_lt_univLog2 : ∃ x > 1, genRad2 x < univLog2 x := by
  refine ⟨16 * Real.sqrt 2, ?_, ?_⟩
  · nlinarith [one_lt_sqrt_two]
  · have hx1 : (1 : ℝ) ≤ 16 * Real.sqrt 2 := by nlinarith [one_lt_sqrt_two]
    have h9 : (Real.sqrt 2) ^ (9 : ℝ) = 16 * Real.sqrt 2 := by
      have h9eq : (9 : ℝ) = 4 + 4 + 1 := by norm_num
      rw [h9eq, Real.rpow_add sqrt_two_pos, Real.rpow_add sqrt_two_pos,
        sqrt_two_rpow_four, Real.rpow_one]
      ring
    have hgen : genRad2 (16 * Real.sqrt 2) = 2 * Real.sqrt 2 := by
      rw [genRad2_def, ← h9, Real.logb_rpow sqrt_two_pos sqrt_two_ne_one]
      have hsqrt9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt9, show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add sqrt_two_pos,
        sqrt_two_rpow_two, Real.rpow_one]
    have hgen1 : 1 ≤ genRad2 (16 * Real.sqrt 2) := by
      rw [hgen]
      nlinarith [one_lt_sqrt_two]
    rw [← not_le, univLog2_le_iff hx1 hgen1, not_le, hgen]
    have hypos : 0 < 2 * Real.sqrt 2 := by positivity
    have hxpos : 0 < 16 * Real.sqrt 2 := by positivity
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hypos _) hxpos,
      Real.log_rpow hypos]
    have hlog_y : Real.log (2 * Real.sqrt 2) = 3 * Real.log 2 / 2 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt sqrt_two_pos), log_sqrt_two]
      ring
    have hlog_x : Real.log (16 * Real.sqrt 2) = 9 * Real.log 2 / 2 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt sqrt_two_pos),
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, log_sqrt_two]
      ring
    rw [hlog_y, hlog_x]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrt2 : 2 * Real.sqrt 2 < 3 := by
      nlinarith [Real.sq_sqrt zero_le_two, sqrt_two_pos]
    nlinarith

/-! ### Section 2.2: New Operations on Real Numbers -/

/-- Exponential homomorphism $\sqrt{2}^{a \circ b} = \sqrt{2}^a + \sqrt{2}^b$. -/
theorem rpow_logAdd (a b : ℝ) :
    (Real.sqrt 2) ^ logAdd a b = (Real.sqrt 2) ^ a + (Real.sqrt 2) ^ b := by
  rw [logAdd_def]
  exact Real.rpow_logb sqrt_two_pos sqrt_two_ne_one (by positivity)

/-- Commutativity $a \circ b = b \circ a$ of logarithmic addition. -/
theorem logAdd_comm (a b : ℝ) : logAdd a b = logAdd b a := by
  simp only [logAdd_def, add_comm]

/-- Associativity $(a \circ b) \circ c = a \circ (b \circ c)$ of logarithmic addition. -/
theorem logAdd_assoc (a b c : ℝ) :
    logAdd (logAdd a b) c = logAdd a (logAdd b c) := by
  rw [logAdd_def (logAdd a b) c, rpow_logAdd, add_assoc, ← rpow_logAdd b c, ← logAdd_def]

/-- Diagonal identity $a \circ a = a + 2$. -/
theorem logAdd_self (a : ℝ) : logAdd a a = a + 2 := by
  have hsum : (Real.sqrt 2) ^ a + (Real.sqrt 2) ^ a = (Real.sqrt 2) ^ (a + 2) := by
    rw [Real.rpow_add sqrt_two_pos, sqrt_two_rpow_two]
    ring
  rw [logAdd_def, hsum, Real.logb_rpow sqrt_two_pos sqrt_two_ne_one]

/-- Four-fold self-addition $a \circ a \circ a \circ a = a + 4$. -/
theorem logAdd_four_self (a : ℝ) :
    logAdd (logAdd (logAdd a a) a) a = a + 4 := by
  have hsum : (Real.sqrt 2) ^ a + (Real.sqrt 2) ^ a +
      (Real.sqrt 2) ^ a + (Real.sqrt 2) ^ a = (Real.sqrt 2) ^ (a + 4) := by
    rw [Real.rpow_add sqrt_two_pos, sqrt_two_rpow_four]
    ring
  rw [logAdd_def (logAdd (logAdd a a) a) a, rpow_logAdd,
    rpow_logAdd, hsum, Real.logb_rpow sqrt_two_pos sqrt_two_ne_one]

/-- Commutativity $a \oplus b = b \oplus a$ of tropical-like deformed addition. -/
theorem tropDeformAdd_comm (a b : ℝ) : tropDeformAdd a b = tropDeformAdd b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [tropDeformAdd_of_ne hab, tropDeformAdd_of_ne hab.symm, max_comm]

/-- Three-fold self-addition $a \oplus a \oplus a = a + 3$ (correcting the operation symbol
printed as $a \circ a \circ a$ in `SM5final5bis11.tex`). -/
theorem tropDeformAdd_three_self (a : ℝ) :
    tropDeformAdd (tropDeformAdd a a) a = a + 3 := by
  rw [tropDeformAdd_self, tropDeformAdd_of_ne (by linarith : a + 2 ≠ a)]
  have hmax : max (a + 2) a = a + 2 := max_eq_left (by linarith)
  rw [hmax]
  ring

/-- Tropical-like deformed addition $\oplus$ is not associative. -/
theorem not_tropDeformAdd_assoc : ¬ Std.Associative tropDeformAdd := by
  intro hassoc
  have h := hassoc.assoc 0 0 3
  have hlhs : tropDeformAdd (tropDeformAdd 0 0) 3 = 4 := by
    rw [tropDeformAdd_self, tropDeformAdd_of_ne (by norm_num : (0 : ℝ) + 2 ≠ 3)]
    norm_num
  have hrhs : tropDeformAdd 0 (tropDeformAdd 0 3) = 5 := by
    rw [tropDeformAdd_of_ne (by norm_num : (0 : ℝ) ≠ 3),
      tropDeformAdd_of_ne (by norm_num : (0 : ℝ) ≠ max 0 3 + 1)]
    norm_num
  linarith

/-- Counterexample showing $a \circ a \circ a = a + 3$ fails for logarithmic addition $\circ$
(at $a = 0$, $0 \circ 0 \circ 0 = \log_{\sqrt{2}} 3 \ne 3$), confirming line 366 of
`SM5final5bis11.tex` intends $a \oplus a \oplus a = a + 3$. -/
theorem exists_logAdd_three_self_ne :
    ∃ a : ℝ, logAdd (logAdd a a) a ≠ a + 3 := by
  refine ⟨0, ?_⟩
  intro heq
  have hpow := congr_arg (fun y : ℝ ↦ (Real.sqrt 2) ^ y) heq
  rw [rpow_logAdd, rpow_logAdd, Real.rpow_zero, zero_add] at hpow
  have h3 : (Real.sqrt 2) ^ (3 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add sqrt_two_pos,
      sqrt_two_rpow_two, Real.rpow_one]
  rw [h3] at hpow
  have hsq := congr_arg (fun y : ℝ ↦ y ^ 2) hpow
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Symmetry $\widehat{a^b} = \widehat{b^a}$ of symmetric exponentiation. -/
theorem symmPow_comm (a b : ℝ) : symmPow a b = symmPow b a := by
  simp only [symmPow_def, mul_comm]

/-- Left exponential identity $\widehat{a^b} = a^{\log_{\sqrt{2}} b}$ for $a > 0$. -/
theorem symmPow_eq_rpow_logb_left {a b : ℝ} (ha : 0 < a) :
    symmPow a b = a ^ Real.logb (Real.sqrt 2) b := by
  rw [symmPow_def, Real.rpow_mul (Real.sqrt_nonneg 2),
    Real.rpow_logb sqrt_two_pos sqrt_two_ne_one ha]

/-- Right exponential identity $\widehat{a^b} = b^{\log_{\sqrt{2}} a}$ for $b > 0$. -/
theorem symmPow_eq_rpow_logb_right {a b : ℝ} (hb : 0 < b) :
    symmPow a b = b ^ Real.logb (Real.sqrt 2) a := by
  rw [symmPow_comm, symmPow_eq_rpow_logb_left hb]

/-- $\widehat{2^2} = 4$. -/
theorem symmPow_two_two : symmPow 2 2 = 4 := by
  have hlog : Real.logb (Real.sqrt 2) 2 = 2 := by
    conv_lhs => arg 2; rw [← sqrt_two_rpow_two]
    exact Real.logb_rpow sqrt_two_pos sqrt_two_ne_one
  rw [symmPow_eq_rpow_logb_left zero_lt_two, hlog]
  norm_num

/-- $\widehat{2^{\sqrt{2}}} = 2$. -/
theorem symmPow_two_sqrt_two : symmPow 2 (Real.sqrt 2) = 2 := by
  rw [symmPow_eq_rpow_logb_left zero_lt_two,
    Real.logb_self_eq_one one_lt_sqrt_two, Real.rpow_one]

/-- $\widehat{2^1} = 1$. -/
theorem symmPow_two_one : symmPow 2 1 = 1 := by
  rw [symmPow_eq_rpow_logb_left zero_lt_two, Real.logb_one, Real.rpow_zero]

/-- $\widehat{2^4} = 16$. -/
theorem symmPow_two_four : symmPow 2 4 = 16 := by
  have hlog : Real.logb (Real.sqrt 2) 4 = 4 := by
    conv_lhs => rw [← sqrt_two_rpow_four]
    exact Real.logb_rpow sqrt_two_pos sqrt_two_ne_one
  rw [symmPow_eq_rpow_logb_left zero_lt_two, hlog]
  norm_num

/-! ### Section 2.3: Mean-Type Inequalities -/

/-- AM--GM inequality $\sqrt{ab} \le \frac{a + b}{2}$ for $a, b \ge 0$. -/
theorem sqrt_mul_le_arith_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have hsq : Real.sqrt (a * b) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg ha hb)]
    nlinarith [sq_nonneg (a - b)]
  have hnonneg : 0 ≤ (a + b) / 2 := by linarith
  nlinarith [Real.sqrt_nonneg (a * b)]

/-- Upper logarithmic bound $\frac{a + b}{2} \le a \circ b - 2$ for all $a, b \in \mathbb{R}$. -/
theorem arith_mean_le_logAdd_sub_two (a b : ℝ) :
    (a + b) / 2 ≤ logAdd a b - 2 := by
  have h_amgm : 2 * ((Real.sqrt 2) ^ (a / 2) * (Real.sqrt 2) ^ (b / 2)) ≤
      (Real.sqrt 2) ^ a + (Real.sqrt 2) ^ b := by
    have h2 : 2 * (Real.sqrt 2) ^ (a / 2) * (Real.sqrt 2) ^ (b / 2) ≤
        ((Real.sqrt 2) ^ (a / 2)) ^ 2 + ((Real.sqrt 2) ^ (b / 2)) ^ 2 :=
      two_mul_le_add_sq _ _
    have ha : ((Real.sqrt 2) ^ (a / 2)) ^ 2 = (Real.sqrt 2) ^ a := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg 2)]
      ring_nf
    have hb : ((Real.sqrt 2) ^ (b / 2)) ^ 2 = (Real.sqrt 2) ^ b := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg 2)]
      ring_nf
    linarith
  have hlhs : (Real.sqrt 2) ^ ((a + b) / 2 + 2) =
      2 * ((Real.sqrt 2) ^ (a / 2) * (Real.sqrt 2) ^ (b / 2)) := by
    rw [Real.rpow_add sqrt_two_pos, sqrt_two_rpow_two,
      show (a + b) / 2 = a / 2 + b / 2 by ring, Real.rpow_add sqrt_two_pos]
    ring
  have hlogb : (a + b) / 2 + 2 ≤ logAdd a b := by
    rw [logAdd_def]
    calc
      (a + b) / 2 + 2 = Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ ((a + b) / 2 + 2)) :=
        (Real.logb_rpow sqrt_two_pos sqrt_two_ne_one).symm
      _ ≤ Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ a + (Real.sqrt 2) ^ b) :=
        Real.logb_le_logb_of_le one_lt_sqrt_two (by positivity) (hlhs ▸ h_amgm)
  linarith

/-- Lower universal-logarithm bound $L_2(a^b) \le \sqrt{ab}$ on the order-consistent domain
$4 \le b \le a$. -/
theorem univLog2_rpow_le_sqrt_mul_of_le {a b : ℝ} (hb : 4 ≤ b) (hba : b ≤ a) :
    univLog2 (a ^ b) ≤ Real.sqrt (a * b) := by
  have hbpos : 0 < b := by linarith
  have hapos : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hab1 : 1 ≤ a ^ b := Real.one_le_rpow ha1 (le_of_lt hbpos)
  set g := Real.sqrt (a * b)
  have hg4 : 4 ≤ g := by
    calc
      (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ g := Real.sqrt_le_sqrt (by nlinarith)
  have hg1 : 1 ≤ g := by linarith
  have hgpos : 0 < g := by linarith
  rw [univLog2_le_iff hab1 hg1,
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos hapos b) (Real.rpow_pos_of_pos hgpos g),
    Real.log_rpow hapos, Real.log_rpow hgpos]
  set r := Real.sqrt a / Real.sqrt b
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
  have hr1 : 1 ≤ r := (one_le_div hsb_pos).mpr (Real.sqrt_le_sqrt hba)
  have hrpos : 0 < r := by linarith
  have ha_eq : a = r ^ 2 * b := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (le_of_lt hapos), Real.sq_sqrt (le_of_lt hbpos),
      div_mul_cancel₀ a (ne_of_gt hbpos)]
  have hg_eq : g = r * b := by
    dsimp [g, r]
    rw [Real.sqrt_mul (le_of_lt hapos), div_mul_eq_mul_div,
      mul_div_assoc, Real.div_sqrt]
  have hloga : Real.log a = 2 * Real.log r + Real.log b := by
    rw [ha_eq, Real.log_mul (pow_ne_zero 2 (ne_of_gt hrpos)) (ne_of_gt hbpos), Real.log_pow]
    push_cast
    ring
  have hlogg : Real.log g = Real.log r + Real.log b := by
    rw [hg_eq, Real.log_mul (ne_of_gt hrpos) (ne_of_gt hbpos)]
  have hlogb_ge : 1 ≤ Real.log b := by
    have h4b : Real.log 4 ≤ Real.log b := Real.log_le_log (by norm_num) hb
    linarith [log_four_gt_one]
  have hkey : (2 - r) * Real.log r ≤ (r - 1) * Real.log b := by
    have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg hr1
    rcases le_or_gt 2 r with hr2 | hr2
    · nlinarith
    · have hlogr_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrpos
      nlinarith
  rw [hloga, hlogg, hg_eq]
  nlinarith

/-- First mean-type inequality chain $L_2(a^b) \le \sqrt{ab} \le \frac{a+b}{2} \le a \circ b - 2$
for $4 \le b \le a$. -/
theorem first_mean_chain_of_le {a b : ℝ} (hb : 4 ≤ b) (hba : b ≤ a) :
    univLog2 (a ^ b) ≤ Real.sqrt (a * b) ∧
      Real.sqrt (a * b) ≤ (a + b) / 2 ∧
      (a + b) / 2 ≤ logAdd a b - 2 :=
  ⟨univLog2_rpow_le_sqrt_mul_of_le hb hba,
   sqrt_mul_le_arith_mean (by linarith) (by linarith),
   arith_mean_le_logAdd_sub_two a b⟩

/-- Diagonal first mean-type inequality chain for $a \ge 4$. -/
theorem first_mean_chain_diag {a : ℝ} (ha : 4 ≤ a) :
    univLog2 (a ^ a) ≤ Real.sqrt (a * a) ∧
      Real.sqrt (a * a) ≤ (a + a) / 2 ∧
      (a + a) / 2 ≤ logAdd a a - 2 :=
  first_mean_chain_of_le ha le_rfl

/-- Counterexample showing $L_2(a^b) \le \sqrt{ab}$ fails when $b > a \ge 4$, witnessed by
$a = 4, b = 100$ ($20^{20} < 4^{100}$). -/
theorem exists_sqrt_mul_lt_univLog2_rpow :
    ∃ a b : ℝ, 4 ≤ a ∧ 4 ≤ b ∧ Real.sqrt (a * b) < univLog2 (a ^ b) := by
  refine ⟨4, 100, le_rfl, by norm_num, ?_⟩
  have hsqrt : Real.sqrt ((4 : ℝ) * 100) = 20 := by
    rw [show (4 : ℝ) * 100 = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, ← not_le,
    univLog2_le_iff (Real.one_le_rpow (by norm_num) (by norm_num)) (by norm_num), not_le]
  norm_num

/-- Lower generalized-radical bound $R_2(\widehat{a^b}) \le \sqrt{ab}$ for $a, b \ge 1$. -/
theorem genRad2_symmPow_le_sqrt_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    genRad2 (symmPow a b) ≤ Real.sqrt (a * b) := by
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  set u := Real.logb (Real.sqrt 2) a
  set v := Real.logb (Real.sqrt 2) b
  have hu : 0 ≤ u := Real.logb_nonneg one_lt_sqrt_two ha
  have hv : 0 ≤ v := Real.logb_nonneg one_lt_sqrt_two hb
  have hgen : genRad2 (symmPow a b) = (Real.sqrt 2) ^ Real.sqrt (u * v) := by
    rw [genRad2_def, symmPow_def, Real.logb_rpow sqrt_two_pos sqrt_two_ne_one]
  have hrhs : Real.sqrt (a * b) = (Real.sqrt 2) ^ ((u + v) / 2) := by
    have ha_eq : (Real.sqrt 2) ^ u = a := Real.rpow_logb sqrt_two_pos sqrt_two_ne_one hapos
    have hb_eq : (Real.sqrt 2) ^ v = b := Real.rpow_logb sqrt_two_pos sqrt_two_ne_one hbpos
    calc
      Real.sqrt (a * b) = (a * b) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (a * b)
      _ = (((Real.sqrt 2) ^ u) * ((Real.sqrt 2) ^ v)) ^ ((1 : ℝ) / 2) := by rw [ha_eq, hb_eq]
      _ = ((Real.sqrt 2) ^ (u + v)) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add sqrt_two_pos]
      _ = (Real.sqrt 2) ^ ((u + v) / 2) := by
        rw [← Real.rpow_mul (Real.sqrt_nonneg 2)]
        ring_nf
  rw [hgen, hrhs]
  exact Real.rpow_le_rpow_of_exponent_le one_le_sqrt_two (sqrt_mul_le_arith_mean hu hv)

/-- Discrete upper tropical-like bound $\frac{a + b}{2} \le a \oplus b - \frac{3}{2}$ for
natural numbers $a, b \ge 1$. -/
theorem arith_mean_le_tropDeformAdd_sub {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a : ℝ) + b) / 2 ≤ tropDeformAdd a b - 3 / 2 := by
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  rcases eq_or_ne a b with rfl | hab
  · rw [tropDeformAdd_self]
    linarith
  · have hne : (a : ℝ) ≠ (b : ℝ) := Nat.cast_injective.ne hab
    rw [tropDeformAdd_of_ne hne]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmax : max (a : ℝ) (b : ℝ) = (b : ℝ) := max_eq_right (by linarith)
      rw [hmax]
      linarith
    · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hmax : max (a : ℝ) (b : ℝ) = (a : ℝ) := max_eq_left (by linarith)
      rw [hmax]
      linarith

/-- Second mean-type inequality chain
$R_2(\widehat{a^b}) \le \sqrt{ab} \le \frac{a + b}{2} \le a \oplus b - \frac{3}{2}$ for natural
numbers $a, b \ge 1$. -/
theorem second_mean_chain {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    genRad2 (symmPow a b) ≤ Real.sqrt ((a : ℝ) * b) ∧
      Real.sqrt ((a : ℝ) * b) ≤ ((a : ℝ) + b) / 2 ∧
      ((a : ℝ) + b) / 2 ≤ tropDeformAdd a b - 3 / 2 :=
  ⟨genRad2_symmPow_le_sqrt_mul (Nat.one_le_cast.mpr ha) (Nat.one_le_cast.mpr hb),
   sqrt_mul_le_arith_mean (Nat.cast_nonneg a) (Nat.cast_nonneg b),
   arith_mean_le_tropDeformAdd_sub ha hb⟩

/-! ### Section 2.4: Euler Formula on $\mathbb{R} \cup \{-\infty\}$ -/

/-- $\bot$ ($-\infty$) is a two-sided neutral element for `withBotTropDeformAdd`. -/
theorem withBotTropDeformAdd_neutral (x : WithBot ℝ) :
    withBotTropDeformAdd ⊥ x = x ∧ withBotTropDeformAdd x ⊥ = x :=
  ⟨bot_withBotTropDeformAdd x, withBotTropDeformAdd_bot x⟩

/-- Extended base-$\sqrt{2}$ exponential on $\mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`), sending
$-\infty \mapsto 0$ and finite $t \mapsto \sqrt{2}^t$. -/
noncomputable def withBotSqrtTwoPow : WithBot ℝ → ℝ
  | ⊥ => 0
  | (t : ℝ) => (Real.sqrt 2) ^ t

/-- Value of `withBotSqrtTwoPow` at $-\infty$. -/
@[simp]
theorem withBotSqrtTwoPow_bot : withBotSqrtTwoPow ⊥ = 0 := by
  unfold withBotSqrtTwoPow; rfl

/-- Value of `withBotSqrtTwoPow` at a finite real $t$. -/
@[simp]
theorem withBotSqrtTwoPow_coe (t : ℝ) : withBotSqrtTwoPow (t : WithBot ℝ) = (Real.sqrt 2) ^ t := by
  unfold withBotSqrtTwoPow; rfl

/-- Additivity $\sqrt{2}^{s \oplus t} = \sqrt{2}^s + \sqrt{2}^t$ holds when $s = t$ or when
either operand is $-\infty$. -/
theorem withBotSqrtTwoPow_tropDeformAdd_self (s : WithBot ℝ) :
    withBotSqrtTwoPow (withBotTropDeformAdd s s) =
      withBotSqrtTwoPow s + withBotSqrtTwoPow s := by
  cases s with
  | bot => simp
  | coe a =>
    simp only [coe_withBotTropDeformAdd, tropDeformAdd_self, withBotSqrtTwoPow_coe]
    rw [Real.rpow_add sqrt_two_pos, sqrt_two_rpow_two]
    ring

/-- Additivity $\sqrt{2}^{s \oplus t} = \sqrt{2}^s + \sqrt{2}^t$ fails in general for $s \ne t$
(e.g., $s = 0, t = 2$), whereas it holds identically for $s \circ t$ (`rpow_logAdd`). -/
theorem exists_sqrt_two_rpow_tropDeformAdd_ne :
    ∃ s t : ℝ, (Real.sqrt 2) ^ tropDeformAdd s t ≠ (Real.sqrt 2) ^ s + (Real.sqrt 2) ^ t := by
  refine ⟨0, 2, ?_⟩
  rw [tropDeformAdd_of_ne (by norm_num : (0 : ℝ) ≠ 2),
    show max (0 : ℝ) 2 + 1 = 3 by norm_num, Real.rpow_zero, sqrt_two_rpow_two]
  have h3 : (Real.sqrt 2) ^ (3 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add sqrt_two_pos,
      sqrt_two_rpow_two, Real.rpow_one]
  rw [h3]
  intro heq
  have hsq := congr_arg (fun y : ℝ ↦ y ^ 2) heq
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Euler-type identity $2^{[\log_2(\cos^2(\sqrt{2}^t)), \log_2(\sin^2(\sqrt{2}^t))]_1} +
2^{[\log_2(\cos^2(\sqrt{2}^t)), \log_2(\sin^2(\sqrt{2}^t))]_2} = 1$ off the zeros of $\cos$ and
$\sin$. -/
theorem two_rpow_logEulerPair_sum_eq_one {t : ℝ}
    (hc : Real.cos ((Real.sqrt 2) ^ t) ≠ 0)
    (hs : Real.sin ((Real.sqrt 2) ^ t) ≠ 0) :
    (2 : ℝ) ^ (logEulerPair t).1 + (2 : ℝ) ^ (logEulerPair t).2 = 1 := by
  rw [logEulerPair_def,
    Real.rpow_logb zero_lt_two (by norm_num : (2 : ℝ) ≠ 1) (sq_pos_of_ne_zero hc),
    Real.rpow_logb zero_lt_two (by norm_num : (2 : ℝ) ≠ 1) (sq_pos_of_ne_zero hs),
    Real.cos_sq_add_sin_sq]

end Papers.arxiv_2609_18224
