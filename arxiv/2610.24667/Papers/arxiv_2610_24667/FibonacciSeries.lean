module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hacène Belbachir, "Inverse trigonometric
   and hyperbolic identities,series and products for Lucas sequences", arXiv:2610.24667,
   https://arxiv.org/abs/2610.24667. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_24667/README.md.
-/

public import Papers.arxiv_2610_24667.Preliminaries
public import Papers.arxiv_2610_24667.TwoTermSeries

/-!
# Fibonacci and Lucas Inverse Tangent and Hyperbolic Tangent Series

This module formalizes the Fibonacci and Lucas series specializations in Section 7.2 of
Belbachir (`arXiv:2610.24667`), specializing the general telescoping and alternating series
at parameter $x = 1$ ($s \in \{1, 2\}$) to obtain all twenty-four Fibonacci and Lucas series of
Corollary `\label{C3}` (including Lehmer's series
$\sum_{m \ge 1} \arctan(1 / F_{2m+1}) = \pi / 4$ and the golden-ratio logarithm evaluations
$\mathrm{artanh}(\sqrt{5} / 3) = 2\log\varphi$), each in both `HasSum` and `tsum` forms under
standard Lean axioms. (The twenty-four duplication series of Corollary `\label{C5}` reside in
`Papers.arxiv_2610_24667.FibonacciDupSeries`.)

## Main declarations

* `Papers.arxiv_2610_24667.hasSum_arctan_one_div_fib_odd`,
  `hasSum_arctan_lucas_four_mul_div_fib_sq`,
  `hasSum_alternating_arctan_lucas_even_div_fib_sq`, and the remaining twenty-one Fibonacci and
  Lucas series of Corollary `\label{C3}` in `HasSum` and `tsum` forms, together with
  `artanh_sqrt_five_div_three_eq_two_mul_log_goldenRatio`.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 7.2:
  * Corollary `\label{C3}` (lines 330–351): items 1–8 (24 series in `HasSum` and `tsum` forms,
    plus $\mathrm{artanh}(\sqrt{5} / 3) = 2\log\varphi$ on line 347).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Small Fibonacci/Lucas Evaluations and Golden-Ratio Evaluation -/

private lemma fib_two : Int.fib 2 = 1 := by
  rw [show (2 : ℤ) = 0 + 2 from rfl, Int.fib_add_two]; norm_num

private lemma fib_three : Int.fib 3 = 2 := by
  rw [show (3 : ℤ) = 1 + 2 from rfl, Int.fib_add_two]; norm_num [fib_two]

private lemma fib_four : Int.fib 4 = 3 := by
  rw [show (4 : ℤ) = 2 + 2 from rfl, Int.fib_add_two]; norm_num [fib_three, fib_two]

private lemma fib_five : Int.fib 5 = 5 := by
  rw [show (5 : ℤ) = 3 + 2 from rfl, Int.fib_add_two]; norm_num [fib_four, fib_three]

private lemma fib_six : Int.fib 6 = 8 := by
  rw [show (6 : ℤ) = 4 + 2 from rfl, Int.fib_add_two]; norm_num [fib_five, fib_four]

private lemma lucas_two : Int.lucas 2 = 3 := by
  rw [show (2 : ℤ) = 0 + 2 from rfl, Int.lucas_add_two]; norm_num

private lemma lucas_three : Int.lucas 3 = 4 := by
  rw [show (3 : ℤ) = 1 + 2 from rfl, Int.lucas_add_two]; norm_num [lucas_two]

private lemma lucas_four : Int.lucas 4 = 7 := by
  rw [show (4 : ℤ) = 2 + 2 from rfl, Int.lucas_add_two]; norm_num [lucas_three, lucas_two]

private lemma lucas_five : Int.lucas 5 = 11 := by
  rw [show (5 : ℤ) = 3 + 2 from rfl, Int.lucas_add_two]; norm_num [lucas_four, lucas_three]

private lemma binetW_one_1_1 : binetW 1 1 1 = √5 := by
  rw [binetW_one_one_param]; norm_num

private lemma binetW_one_1_2 : binetW 1 1 2 = √5 := by
  rw [binetW_one_one_param, fib_two]; norm_num

private lemma binetW_one_1_3 : binetW 1 1 3 = 2 * √5 := by
  rw [binetW_one_one_param, fib_three]; push_cast; ring

private lemma binetW_one_1_4 : binetW 1 1 4 = 3 * √5 := by
  rw [binetW_one_one_param, fib_four]; push_cast; ring

private lemma binetW_one_1_5 : binetW 1 1 5 = 5 * √5 := by
  rw [binetW_one_one_param, fib_five]; push_cast; ring

private lemma binetW_one_1_6 : binetW 1 1 6 = 8 * √5 := by
  rw [binetW_one_one_param, fib_six]; push_cast; ring

private lemma binetW_one_2_1 : binetW 1 2 1 = 1 := by
  rw [binetW_one_two_param]; norm_num

private lemma binetW_one_2_2 : binetW 1 2 2 = 3 := by
  rw [binetW_one_two_param, lucas_two]; norm_num

private lemma binetW_one_2_3 : binetW 1 2 3 = 4 := by
  rw [binetW_one_two_param, lucas_three]; norm_num

private lemma binetW_one_2_4 : binetW 1 2 4 = 7 := by
  rw [binetW_one_two_param, lucas_four]; norm_num

private lemma binetW_one_2_5 : binetW 1 2 5 = 11 := by
  rw [binetW_one_two_param, lucas_five]; norm_num

private lemma sqrtDisc_one : sqrtDisc 1 = √5 := by
  rw [sqrtDisc_def, disc_def]; norm_num

private lemma sq_sqrt_five : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < √5 := by
  rw [← Real.sqrt_sq zero_le_two]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_five_lt_three : (√5 : ℝ) < 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Golden-ratio hyperbolic evaluation $\mathrm{artanh}(\sqrt{5} / 3) = 2\log\varphi$. -/
theorem artanh_sqrt_five_div_three_eq_two_mul_log_goldenRatio :
    Real.artanh (√5 / 3) = 2 * Real.log Real.goldenRatio := by
  have h := artanh_binetW_one_div_two_of_even_nat 1 (s := 2) ⟨1, rfl⟩
  norm_num [binetW_one_1_2, binetW_one_2_2, domRoot_one_eq_goldenRatio] at h
  exact h

/-! ### Part 2: Argument Reduction Helpers for `seriesArgT3 1` -/

private lemma seriesArgT3_eq_same_par (x : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ}
    {s : ℕ} (hη : (η : ℝ) = (-1 : ℝ) ^ (s : ℤ)) (r n : ℕ) :
    seriesArgT3 x i η s r n =
      binetW x 1 s ^ 2 * binetW x (3 - i) (2 * (s : ℤ) * n + r) /
        binetW x i (2 * (s : ℤ) * n + r) ^ 2 := by
  rw [seriesArgT3_def]
  have hadd := binetW_add_sub_of_eq_neg_one_pow x hi (2 * (s : ℤ) * n + r) s hη
  rw [show (2 * (s : ℤ) * n + r) + s = (2 * (n : ℤ) + 1) * s + r by ring,
    show (2 * (s : ℤ) * n + r) - s = (2 * (n : ℤ) - 1) * s + r by ring] at hadd
  rw [hadd]
  ring

private lemma seriesArgT3_eq_opp_par (x : ℝ) (i : ℕ) {η : ℤ} {s : ℕ}
    (hη : (η : ℝ) = -((-1 : ℝ) ^ (s : ℤ))) (r n : ℕ) :
    seriesArgT3 x i η s r n =
      binetW x 1 s * binetW x 2 s / binetW x i (2 * (s : ℤ) * n + r) := by
  rw [seriesArgT3_def]
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow x i (2 * (s : ℤ) * n + r) s hη
  rw [show (2 * (s : ℤ) * n + r) + s = (2 * (n : ℤ) + 1) * s + r by ring,
    show (2 * (s : ℤ) * n + r) - s = (2 * (n : ℤ) - 1) * s + r by ring] at hadd
  rw [hadd]
  by_cases hW : binetW x i (2 * (s : ℤ) * n + r) = 0
  · simp [hW]
  · field_simp [hW]

private lemma seriesArgT3_one_1_1_1 (r n : ℕ) :
    seriesArgT3 1 1 1 1 r n = 1 / (Int.fib (2 * (n : ℤ) + r) : ℝ) := by
  rw [seriesArgT3_eq_opp_par 1 1 (s := 1) (by norm_num)]
  simp only [Nat.cast_one, mul_one]
  rw [binetW_one_1_1, binetW_one_2_1, binetW_one_one_param]
  simpa using mul_div_mul_left 1 (Int.fib (2 * (n : ℤ) + r) : ℝ) (by positivity : (√5 : ℝ) ≠ 0)

private lemma seriesArgT3_one_1_neg1_1 (r n : ℕ) :
    seriesArgT3 1 1 (-1) 1 r n =
      (Int.lucas (2 * (n : ℤ) + r) : ℝ) / (Int.fib (2 * (n : ℤ) + r) : ℝ) ^ 2 := by
  rw [seriesArgT3_eq_same_par 1 (Or.inl rfl) (s := 1) (by norm_num), show 3 - 1 = 2 from rfl]
  simp only [Nat.cast_one, mul_one]
  rw [binetW_one_1_1, binetW_one_two_param, binetW_one_one_param]
  simp only [mul_pow, sq_sqrt_five]
  simpa [mul_comm (5 : ℝ)] using
    mul_div_mul_left (Int.lucas (2 * (n : ℤ) + r) : ℝ) ((Int.fib (2 * (n : ℤ) + r) : ℝ) ^ 2)
      (by norm_num : (5 : ℝ) ≠ 0)

private lemma seriesArgT3_one_1_1_2 (r n : ℕ) :
    seriesArgT3 1 1 1 2 r n =
      (Int.lucas (4 * (n : ℤ) + r) : ℝ) / (Int.fib (4 * (n : ℤ) + r) : ℝ) ^ 2 := by
  rw [seriesArgT3_eq_same_par 1 (Or.inl rfl) (s := 2) (by norm_num), show 3 - 1 = 2 from rfl]
  simp only [Nat.cast_ofNat]
  rw [binetW_one_1_2, binetW_one_two_param, binetW_one_one_param]
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, mul_pow, sq_sqrt_five]
  simpa [mul_comm (5 : ℝ)] using
    mul_div_mul_left (Int.lucas (4 * (n : ℤ) + r) : ℝ) ((Int.fib (4 * (n : ℤ) + r) : ℝ) ^ 2)
      (by norm_num : (5 : ℝ) ≠ 0)

private lemma seriesArgT3_one_1_neg1_2 (r n : ℕ) :
    seriesArgT3 1 1 (-1) 2 r n = 3 / (Int.fib (4 * (n : ℤ) + r) : ℝ) := by
  rw [seriesArgT3_eq_opp_par 1 1 (s := 2) (by norm_num)]
  simp only [Nat.cast_ofNat]
  rw [binetW_one_1_2, binetW_one_2_2, binetW_one_one_param]
  simp only [show (2 : ℤ) * 2 = 4 by norm_num]
  simpa [mul_comm (3 : ℝ)] using
    mul_div_mul_left 3 (Int.fib (4 * (n : ℤ) + r) : ℝ) (by positivity : (√5 : ℝ) ≠ 0)

private lemma seriesArgT3_one_2_1_1 (r n : ℕ) :
    seriesArgT3 1 2 1 1 r n = √5 / (Int.lucas (2 * (n : ℤ) + r) : ℝ) := by
  rw [seriesArgT3_eq_opp_par 1 2 (s := 1) (by norm_num)]
  simp only [Nat.cast_one, mul_one]
  rw [binetW_one_1_1, binetW_one_2_1, binetW_one_two_param]
  simp

private lemma seriesArgT3_one_2_neg1_1 (r n : ℕ) :
    seriesArgT3 1 2 (-1) 1 r n =
      5 * √5 * (Int.fib (2 * (n : ℤ) + r) : ℝ) / (Int.lucas (2 * (n : ℤ) + r) : ℝ) ^ 2 := by
  rw [seriesArgT3_eq_same_par 1 (Or.inr rfl) (s := 1) (by norm_num), show 3 - 2 = 1 from rfl]
  simp only [Nat.cast_one, mul_one]
  rw [binetW_one_1_1, binetW_one_one_param, binetW_one_two_param]
  simp [mul_assoc]

private lemma seriesArgT3_one_2_1_2 (r n : ℕ) :
    seriesArgT3 1 2 1 2 r n =
      5 * √5 * (Int.fib (4 * (n : ℤ) + r) : ℝ) / (Int.lucas (4 * (n : ℤ) + r) : ℝ) ^ 2 := by
  rw [seriesArgT3_eq_same_par 1 (Or.inr rfl) (s := 2) (by norm_num), show 3 - 2 = 1 from rfl]
  simp only [Nat.cast_ofNat]
  rw [binetW_one_1_2, binetW_one_one_param, binetW_one_two_param]
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, sq_sqrt_five]
  ring

private lemma seriesArgT3_one_2_neg1_2 (r n : ℕ) :
    seriesArgT3 1 2 (-1) 2 r n = 3 * √5 / (Int.lucas (4 * (n : ℤ) + r) : ℝ) := by
  rw [seriesArgT3_eq_opp_par 1 2 (s := 2) (by norm_num)]
  simp only [Nat.cast_ofNat]
  rw [binetW_one_1_2, binetW_one_2_2, binetW_one_two_param]
  simp only [show (2 : ℤ) * 2 = 4 by norm_num]
  ring

private lemma hasSum_arctan_one_seriesArgT3_pi_div_two_sub (i s r : ℕ)
    (hi : i = 1 ∨ i = 2) (hs : 1 ≤ s) (hr : r < 2 * s)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * (1 : ℤ) = 1)
    {g : ℕ → ℝ} {t : ℝ}
    (hg : ∀ m : ℕ, Real.arctan (seriesArgT3 1 i 1 s r (m + 1)) = g m)
    (ht : binetW 1 i ((s + r : ℕ) : ℤ) / binetW 1 1 s = t) :
    HasSum g (Real.pi / 2 - Real.arctan t) := by
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one hi (Or.inl rfl) (s := s) (r := r)
    hs hr (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one, Int.cast_one, one_pow, one_mul] at h
  rw [arctan_binetW_one_div_eq_pi_div_two_sub zero_lt_one hs, ht] at h
  exact h.congr_fun fun m ↦ (hg m).symm

/-! ### Part 3: The Twenty-Four Fibonacci and Lucas Series (`Corollary 7.3`) -/

/-! #### Item 1: Circular Fibonacci series summing to $\pi / 4$ -/

/-- Lehmer's Fibonacci arctangent series:
$\sum_{m=0}^\infty \arctan(1 / F_{2(m+1)+1}) = \pi / 4$. -/
theorem hasSum_arctan_one_div_fib_odd :
    HasSum (fun m : ℕ ↦ Real.arctan (1 / (Int.fib (2 * (m + 1) + 1) : ℝ))) (Real.pi / 4) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inl rfl) (Or.inl rfl) (s := 1) (r := 1)
    le_rfl (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one] at h
  norm_num [binetW_one_1_1, binetW_one_1_2, sqrtDisc_one, Real.arctan_one] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_arctan_one_div_fib_odd`. -/
theorem tsum_arctan_one_div_fib_odd :
    (∑' m : ℕ, Real.arctan (1 / (Int.fib (2 * (m + 1) + 1) : ℝ))) = Real.pi / 4 :=
  hasSum_arctan_one_div_fib_odd.tsum_eq

/-- Circular Fibonacci–Lucas series:
$\sum_{m=0}^\infty \arctan(L_{4(m+1)} / F_{4(m+1)}^2) = \pi / 4$. -/
theorem hasSum_arctan_lucas_four_mul_div_fib_sq :
    HasSum (fun m : ℕ ↦
      Real.arctan ((Int.lucas (4 * (m + 1)) : ℝ) / (Int.fib (4 * (m + 1)) : ℝ) ^ 2))
      (Real.pi / 4) := by
  have h := hasSum_arctan_genFib_even_sq_mul_genLucas zero_lt_one (s := 1) le_rfl
  refine h.congr_fun fun m ↦ ?_
  simp only [Nat.cast_one, mul_one, genFib_one_param, genLucas_one_param]
  have h2 : Int.fib 2 = 1 := fib_two
  rw [h2]; norm_num

/-- `tsum` form of `hasSum_arctan_lucas_four_mul_div_fib_sq`. -/
theorem tsum_arctan_lucas_four_mul_div_fib_sq :
    (∑' m : ℕ, Real.arctan ((Int.lucas (4 * (m + 1)) : ℝ) / (Int.fib (4 * (m + 1)) : ℝ) ^ 2)) =
      Real.pi / 4 :=
  hasSum_arctan_lucas_four_mul_div_fib_sq.tsum_eq

/-- Alternating circular Fibonacci–Lucas series:
$\sum_{m=0}^\infty (-1)^m \arctan(L_{2(m+1)} / F_{2(m+1)}^2) = \pi / 4$. -/
theorem hasSum_alternating_arctan_lucas_even_div_fib_sq :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m *
        Real.arctan ((Int.lucas (2 * (m + 1)) : ℝ) / (Int.fib (2 * (m + 1)) : ℝ) ^ 2))
      (Real.pi / 4) := by
  have h := hasSum_alternating_arctan_genFib_odd_sq_mul_genLucas zero_lt_one (s := 1) le_rfl
  refine h.congr_fun fun m ↦ ?_
  have hi1 : 2 * ((1 : ℕ) : ℤ) - 1 = 1 := by norm_num
  have hi2 : (4 * ((1 : ℕ) : ℤ) - 2) * (m + 1) = 2 * ((m : ℤ) + 1) := by ring
  rw [hi1, hi2, genFib_one_param, genLucas_one_param, genFib_one_param]
  norm_num

/-- `tsum` form of `hasSum_alternating_arctan_lucas_even_div_fib_sq`. -/
theorem tsum_alternating_arctan_lucas_even_div_fib_sq :
    (∑' m : ℕ, (-1 : ℝ) ^ m *
      Real.arctan ((Int.lucas (2 * (m + 1)) : ℝ) / (Int.fib (2 * (m + 1)) : ℝ) ^ 2)) =
      Real.pi / 4 :=
  hasSum_alternating_arctan_lucas_even_div_fib_sq.tsum_eq

/-! #### Item 2: Circular Fibonacci series with $s = 2$ -/

/-- Circular Fibonacci–Lucas series along $4m + 2$:
$\sum_{m=0}^\infty \arctan(L_{4(m+1)+2} / F_{4(m+1)+2}^2) = \pi / 2 - \arctan 3$. -/
theorem hasSum_arctan_lucas_four_mul_add_two_div_fib_sq :
    HasSum (fun m : ℕ ↦
      Real.arctan ((Int.lucas (4 * (m + 1) + 2) : ℝ) / (Int.fib (4 * (m + 1) + 2) : ℝ) ^ 2))
      (Real.pi / 2 - Real.arctan 3) :=
  hasSum_arctan_one_seriesArgT3_pi_div_two_sub 1 2 2 (Or.inl rfl) (by decide) (by decide)
    (by decide)
    (fun m ↦ by rw [seriesArgT3_one_1_1_2]; push_cast; ring_nf)
    (by norm_num [binetW_one_1_2, binetW_one_1_4])

/-- `tsum` form of `hasSum_arctan_lucas_four_mul_add_two_div_fib_sq`. -/
theorem tsum_arctan_lucas_four_mul_add_two_div_fib_sq :
    (∑' m : ℕ,
      Real.arctan ((Int.lucas (4 * (m + 1) + 2) : ℝ) / (Int.fib (4 * (m + 1) + 2) : ℝ) ^ 2)) =
      Real.pi / 2 - Real.arctan 3 :=
  hasSum_arctan_lucas_four_mul_add_two_div_fib_sq.tsum_eq

/-- Alternating circular Fibonacci series along $4m + 1$:
$\sum_{m=0}^\infty (-1)^m \arctan(3 / F_{4(m+1)+1}) = \arctan(1 / 2)$. -/
theorem hasSum_alternating_arctan_three_div_fib_four_mul_add_one :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 / (Int.fib (4 * (m + 1) + 1) : ℝ)))
      (Real.arctan (1 / 2)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inl rfl) (Or.inr rfl) (s := 2) (r := 1)
    (by decide) (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one] at h
  norm_num [binetW_one_1_2, binetW_one_1_3] at h
  rw [show √5 / (2 * √5) = 1 / 2 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_three_div_fib_four_mul_add_one`. -/
theorem tsum_alternating_arctan_three_div_fib_four_mul_add_one :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 / (Int.fib (4 * (m + 1) + 1) : ℝ))) =
      Real.arctan (1 / 2) :=
  hasSum_alternating_arctan_three_div_fib_four_mul_add_one.tsum_eq

/-- Alternating circular Fibonacci series along $4m + 3$:
$\sum_{m=0}^\infty (-1)^m \arctan(3 / F_{4(m+1)+3}) = \arctan(1 / 5)$. -/
theorem hasSum_alternating_arctan_three_div_fib_four_mul_add_three :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 / (Int.fib (4 * (m + 1) + 3) : ℝ)))
      (Real.arctan (1 / 5)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (3 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inl rfl) (Or.inr rfl) (s := 2) (r := 3)
    (by decide) (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one] at h
  norm_num [binetW_one_1_2, binetW_one_1_5] at h
  rw [show √5 / (5 * √5) = 1 / 5 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_three_div_fib_four_mul_add_three`. -/
theorem tsum_alternating_arctan_three_div_fib_four_mul_add_three :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 / (Int.fib (4 * (m + 1) + 3) : ℝ))) =
      Real.arctan (1 / 5) :=
  hasSum_alternating_arctan_three_div_fib_four_mul_add_three.tsum_eq

/-! #### Item 3: Hyperbolic Fibonacci series -/

/-- Hyperbolic Fibonacci series starting at $m = 2$:
$\sum_{m=0}^\infty \mathrm{artanh}(1 / F_{2(m+2)}) = \mathrm{artanh}(1 / 2)$. -/
theorem hasSum_artanh_one_div_fib_even :
    HasSum (fun m : ℕ ↦ Real.artanh (1 / (Int.fib (2 * (m + 2)) : ℝ)))
      (Real.artanh (1 / 2)) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW 1 1 ((1 : ℕ) : ℤ) < binetW 1 1 ((2 * ((2 : ℕ) : ℤ) - 1) * (1 : ℕ) + (0 : ℕ)) := by
    intro _
    norm_num [binetW_one_1_1, binetW_one_1_3, sqrtDisc_one]
  have h := hasSum_invTrig_seriesArgT3_from zero_lt_one (Or.inl rfl) (Or.inl rfl)
    (s := 1) (r := 0) (m₀ := 2) le_rfl (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_1, binetW_one_1_3, sqrtDisc_one] at h
  rw [show √5 / (2 * √5) = 1 / 2 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_one_div_fib_even`. -/
theorem tsum_artanh_one_div_fib_even :
    (∑' m : ℕ, Real.artanh (1 / (Int.fib (2 * (m + 2)) : ℝ))) = Real.artanh (1 / 2) :=
  hasSum_artanh_one_div_fib_even.tsum_eq

/-- Hyperbolic Fibonacci–Lucas series along $4m + 1$:
$\sum_{m=0}^\infty \mathrm{artanh}(L_{4(m+1)+1} / F_{4(m+1)+1}^2) = \mathrm{artanh}(1 / 2)$. -/
theorem hasSum_artanh_lucas_four_mul_add_one_div_fib_sq :
    HasSum (fun m : ℕ ↦
      Real.artanh ((Int.lucas (4 * (m + 1) + 1) : ℝ) / (Int.fib (4 * (m + 1) + 1) : ℝ) ^ 2))
      (Real.artanh (1 / 2)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 1 ((2 + 1 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_1_3]
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inl rfl) (Or.inl rfl) (s := 2) (r := 1)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_1_3] at h
  rw [show √5 / (2 * √5) = 1 / 2 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_lucas_four_mul_add_one_div_fib_sq`. -/
theorem tsum_artanh_lucas_four_mul_add_one_div_fib_sq :
    (∑' m : ℕ,
      Real.artanh ((Int.lucas (4 * (m + 1) + 1) : ℝ) / (Int.fib (4 * (m + 1) + 1) : ℝ) ^ 2)) =
      Real.artanh (1 / 2) :=
  hasSum_artanh_lucas_four_mul_add_one_div_fib_sq.tsum_eq

/-- Hyperbolic Fibonacci–Lucas series along $4m + 3$:
$\sum_{m=0}^\infty \mathrm{artanh}(L_{4(m+1)+3} / F_{4(m+1)+3}^2) = \mathrm{artanh}(1 / 5)$. -/
theorem hasSum_artanh_lucas_four_mul_add_three_div_fib_sq :
    HasSum (fun m : ℕ ↦
      Real.artanh ((Int.lucas (4 * (m + 1) + 3) : ℝ) / (Int.fib (4 * (m + 1) + 3) : ℝ) ^ 2))
      (Real.artanh (1 / 5)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (3 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (3 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 1 ((2 + 3 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_1_5]
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inl rfl) (Or.inl rfl) (s := 2) (r := 3)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_1_5] at h
  rw [show √5 / (5 * √5) = 1 / 5 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_lucas_four_mul_add_three_div_fib_sq`. -/
theorem tsum_artanh_lucas_four_mul_add_three_div_fib_sq :
    (∑' m : ℕ,
      Real.artanh ((Int.lucas (4 * (m + 1) + 3) : ℝ) / (Int.fib (4 * (m + 1) + 3) : ℝ) ^ 2)) =
      Real.artanh (1 / 5) :=
  hasSum_artanh_lucas_four_mul_add_three_div_fib_sq.tsum_eq

/-! #### Item 4: Alternating hyperbolic Fibonacci series -/

/-- Alternating hyperbolic Fibonacci–Lucas series starting at $m = 2$:
$\sum_{m=0}^\infty (-1)^{m+1} \mathrm{artanh}(L_{2(m+2)+1} / F_{2(m+2)+1}^2) =
-\mathrm{artanh}(1 / 3)$. -/
theorem hasSum_alternating_artanh_lucas_odd_div_fib_sq :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ (m + 1) *
        Real.artanh ((Int.lucas (2 * (m + 2) + 1) : ℝ) / (Int.fib (2 * (m + 2) + 1) : ℝ) ^ 2))
      (-Real.artanh (1 / 3)) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 → binetW 1 1 ((1 : ℕ) : ℤ) < binetW 1 1 ((2 * ((2 : ℕ) : ℤ) - 1) * (1 : ℕ) + (1 : ℕ)) := by
    intro _
    norm_num [binetW_one_1_1, binetW_one_1_4, sqrtDisc_one]
  have h := hasSum_invTrig_seriesArgT3_from zero_lt_one (Or.inl rfl) (Or.inr rfl)
    (s := 1) (r := 1) (m₀ := 2) le_rfl (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_1, binetW_one_1_4, sqrtDisc_one] at h
  rw [show √5 / (3 * √5) = 1 / 3 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_neg1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_artanh_lucas_odd_div_fib_sq`. -/
theorem tsum_alternating_artanh_lucas_odd_div_fib_sq :
    (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) *
      Real.artanh ((Int.lucas (2 * (m + 2) + 1) : ℝ) / (Int.fib (2 * (m + 2) + 1) : ℝ) ^ 2)) =
      -Real.artanh (1 / 3) :=
  hasSum_alternating_artanh_lucas_odd_div_fib_sq.tsum_eq

/-- Alternating hyperbolic Fibonacci series along $4m + 2$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3 / F_{4(m+1)+2}) = \mathrm{artanh}(1 / 3)$. -/
theorem hasSum_alternating_artanh_three_div_fib_four_mul_add_two :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (3 / (Int.fib (4 * (m + 1) + 2) : ℝ)))
      (Real.artanh (1 / 3)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (2 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (2 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 1 ((2 + 2 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_1_4]
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inl rfl) (Or.inr rfl) (s := 2) (r := 2)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_1_4] at h
  rw [show √5 / (3 * √5) = 1 / 3 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_artanh_three_div_fib_four_mul_add_two`. -/
theorem tsum_alternating_artanh_three_div_fib_four_mul_add_two :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 / (Int.fib (4 * (m + 1) + 2) : ℝ))) =
      Real.artanh (1 / 3) :=
  hasSum_alternating_artanh_three_div_fib_four_mul_add_two.tsum_eq

/-- Alternating hyperbolic Fibonacci series along $4m$ starting at $m = 2$:
$\sum_{m=0}^\infty (-1)^{m+1} \mathrm{artanh}(3 / F_{4(m+2)}) = -\mathrm{artanh}(1 / 8)$. -/
theorem hasSum_alternating_artanh_three_div_fib_four_mul :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * Real.artanh (3 / (Int.fib (4 * (m + 2)) : ℝ)))
      (-Real.artanh (1 / 8)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 1 ((2 * ((2 : ℕ) : ℤ) - 1) * (2 : ℕ) + (0 : ℕ)) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_1_6]
  have h := hasSum_invTrig_seriesArgT3_from zero_lt_one (Or.inl rfl) (Or.inr rfl)
    (s := 2) (r := 0) (m₀ := 2) (by decide) (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_1_6] at h
  rw [show √5 / (8 * √5) = 1 / 8 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_1_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_artanh_three_div_fib_four_mul`. -/
theorem tsum_alternating_artanh_three_div_fib_four_mul :
    (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * Real.artanh (3 / (Int.fib (4 * (m + 2)) : ℝ))) =
      -Real.artanh (1 / 8) :=
  hasSum_alternating_artanh_three_div_fib_four_mul.tsum_eq

/-! #### Item 5: Circular Lucas series -/

/-- Circular Lucas series along $2m$:
$\sum_{m=0}^\infty \arctan(\sqrt{5} / L_{2(m+1)}) = \pi / 2 - \arctan(1 / \sqrt{5})$. -/
theorem hasSum_arctan_sqrt_five_div_lucas_even :
    HasSum (fun m : ℕ ↦ Real.arctan (√5 / (Int.lucas (2 * (m + 1)) : ℝ)))
      (Real.pi / 2 - Real.arctan (1 / √5)) :=
  hasSum_arctan_one_seriesArgT3_pi_div_two_sub 2 1 0 (Or.inr rfl) le_rfl (by decide) (by decide)
    (fun m ↦ by rw [seriesArgT3_one_2_1_1]; push_cast; ring_nf)
    (by norm_num [binetW_one_2_1, binetW_one_1_1, sqrtDisc_one])

/-- `tsum` form of `hasSum_arctan_sqrt_five_div_lucas_even`. -/
theorem tsum_arctan_sqrt_five_div_lucas_even :
    (∑' m : ℕ, Real.arctan (√5 / (Int.lucas (2 * (m + 1)) : ℝ))) =
      Real.pi / 2 - Real.arctan (1 / √5) :=
  hasSum_arctan_sqrt_five_div_lucas_even.tsum_eq

/-- Circular Lucas–Fibonacci series along $4m + 1$:
$\sum_{m=0}^\infty \arctan(5\sqrt{5} F_{4(m+1)+1} / L_{4(m+1)+1}^2) =
\pi / 2 - \arctan(4 / \sqrt{5})$. -/
theorem hasSum_arctan_five_sqrt_five_fib_four_mul_add_one :
    HasSum (fun m : ℕ ↦
      Real.arctan (5 * √5 * (Int.fib (4 * (m + 1) + 1) : ℝ) /
        (Int.lucas (4 * (m + 1) + 1) : ℝ) ^ 2))
      (Real.pi / 2 - Real.arctan (4 / √5)) :=
  hasSum_arctan_one_seriesArgT3_pi_div_two_sub 2 2 1 (Or.inr rfl) (by decide) (by decide)
    (by decide)
    (fun m ↦ by rw [seriesArgT3_one_2_1_2]; push_cast; ring_nf)
    (by norm_num [binetW_one_2_3, binetW_one_1_2])

/-- `tsum` form of `hasSum_arctan_five_sqrt_five_fib_four_mul_add_one`. -/
theorem tsum_arctan_five_sqrt_five_fib_four_mul_add_one :
    (∑' m : ℕ, Real.arctan (5 * √5 * (Int.fib (4 * (m + 1) + 1) : ℝ) /
      (Int.lucas (4 * (m + 1) + 1) : ℝ) ^ 2)) = Real.pi / 2 - Real.arctan (4 / √5) :=
  hasSum_arctan_five_sqrt_five_fib_four_mul_add_one.tsum_eq

/-- Circular Lucas–Fibonacci series along $4m + 3$:
$\sum_{m=0}^\infty \arctan(5\sqrt{5} F_{4(m+1)+3} / L_{4(m+1)+3}^2) =
\pi / 2 - \arctan(11 / \sqrt{5})$. -/
theorem hasSum_arctan_five_sqrt_five_fib_four_mul_add_three :
    HasSum (fun m : ℕ ↦
      Real.arctan (5 * √5 * (Int.fib (4 * (m + 1) + 3) : ℝ) /
        (Int.lucas (4 * (m + 1) + 3) : ℝ) ^ 2))
      (Real.pi / 2 - Real.arctan (11 / √5)) :=
  hasSum_arctan_one_seriesArgT3_pi_div_two_sub 2 2 3 (Or.inr rfl) (by decide) (by decide)
    (by decide)
    (fun m ↦ by rw [seriesArgT3_one_2_1_2]; push_cast; ring_nf)
    (by norm_num [binetW_one_2_5, binetW_one_1_2])

/-- `tsum` form of `hasSum_arctan_five_sqrt_five_fib_four_mul_add_three`. -/
theorem tsum_arctan_five_sqrt_five_fib_four_mul_add_three :
    (∑' m : ℕ, Real.arctan (5 * √5 * (Int.fib (4 * (m + 1) + 3) : ℝ) /
      (Int.lucas (4 * (m + 1) + 3) : ℝ) ^ 2)) = Real.pi / 2 - Real.arctan (11 / √5) :=
  hasSum_arctan_five_sqrt_five_fib_four_mul_add_three.tsum_eq

/-! #### Item 6: Alternating circular Lucas series -/

/-- Alternating circular Lucas–Fibonacci series along $2m + 1$:
$\sum_{m=0}^\infty (-1)^m \arctan(5\sqrt{5} F_{2(m+1)+1} / L_{2(m+1)+1}^2) =
\arctan(\sqrt{5} / 3)$. -/
theorem hasSum_alternating_arctan_five_sqrt_five_fib_odd :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m *
        Real.arctan (5 * √5 * (Int.fib (2 * (m + 1) + 1) : ℝ) /
          (Int.lucas (2 * (m + 1) + 1) : ℝ) ^ 2))
      (Real.arctan (√5 / 3)) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inr rfl) (s := 1) (r := 1)
    le_rfl (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one] at h
  norm_num [binetW_one_1_1, binetW_one_2_2, sqrtDisc_one] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_neg1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_five_sqrt_five_fib_odd`. -/
theorem tsum_alternating_arctan_five_sqrt_five_fib_odd :
    (∑' m : ℕ, (-1 : ℝ) ^ m *
      Real.arctan (5 * √5 * (Int.fib (2 * (m + 1) + 1) : ℝ) /
        (Int.lucas (2 * (m + 1) + 1) : ℝ) ^ 2)) = Real.arctan (√5 / 3) :=
  hasSum_alternating_arctan_five_sqrt_five_fib_odd.tsum_eq

/-- Alternating circular Lucas series along $4m$:
$\sum_{m=0}^\infty (-1)^m \arctan(3\sqrt{5} / L_{4(m+1)}) = \arctan(\sqrt{5} / 3)$. -/
theorem hasSum_alternating_arctan_three_sqrt_five_div_lucas_four_mul :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 * √5 / (Int.lucas (4 * (m + 1)) : ℝ)))
      (Real.arctan (√5 / 3)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inr rfl) (s := 2) (r := 0)
    (by decide) (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one] at h
  norm_num [binetW_one_1_2, binetW_one_2_2] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_three_sqrt_five_div_lucas_four_mul`. -/
theorem tsum_alternating_arctan_three_sqrt_five_div_lucas_four_mul :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 * √5 / (Int.lucas (4 * (m + 1)) : ℝ))) =
      Real.arctan (√5 / 3) :=
  hasSum_alternating_arctan_three_sqrt_five_div_lucas_four_mul.tsum_eq

/-- Alternating circular Lucas series along $4m + 2$:
$\sum_{m=0}^\infty (-1)^m \arctan(3\sqrt{5} / L_{4(m+1)+2}) = \arctan(\sqrt{5} / 7)$. -/
theorem hasSum_alternating_arctan_three_sqrt_five_div_lucas_four_mul_add_two :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 * √5 / (Int.lucas (4 * (m + 1) + 2) : ℝ)))
      (Real.arctan (√5 / 7)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (2 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inr rfl) (s := 2) (r := 2)
    (by decide) (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one] at h
  norm_num [binetW_one_1_2, binetW_one_2_4] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_three_sqrt_five_div_lucas_four_mul_add_two`. -/
theorem tsum_alternating_arctan_three_sqrt_five_div_lucas_four_mul_add_two :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 * √5 / (Int.lucas (4 * (m + 1) + 2) : ℝ))) =
      Real.arctan (√5 / 7) :=
  hasSum_alternating_arctan_three_sqrt_five_div_lucas_four_mul_add_two.tsum_eq

/-! #### Item 7: Hyperbolic Lucas series -/

/-- Hyperbolic Lucas series along $2m + 1$:
$\sum_{m=0}^\infty \mathrm{artanh}(\sqrt{5} / L_{2(m+1)+1}) = \mathrm{artanh}(\sqrt{5} / 3)$. -/
theorem hasSum_artanh_sqrt_five_div_lucas_odd :
    HasSum (fun m : ℕ ↦ Real.artanh (√5 / (Int.lucas (2 * (m + 1) + 1) : ℝ)))
      (Real.artanh (√5 / 3)) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW 1 1 ((1 : ℕ) : ℤ) < binetW 1 2 ((1 + 1 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_1, binetW_one_2_2, sqrtDisc_one]
    exact sqrt_five_lt_three
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inl rfl) (s := 1) (r := 1)
    le_rfl (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_1, binetW_one_2_2, sqrtDisc_one] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_sqrt_five_div_lucas_odd`. -/
theorem tsum_artanh_sqrt_five_div_lucas_odd :
    (∑' m : ℕ, Real.artanh (√5 / (Int.lucas (2 * (m + 1) + 1) : ℝ))) = Real.artanh (√5 / 3) :=
  hasSum_artanh_sqrt_five_div_lucas_odd.tsum_eq

/-- Golden-ratio logarithm form of `hasSum_artanh_sqrt_five_div_lucas_odd`. -/
theorem hasSum_artanh_sqrt_five_div_lucas_odd_eq_two_mul_log_goldenRatio :
    HasSum (fun m : ℕ ↦ Real.artanh (√5 / (Int.lucas (2 * (m + 1) + 1) : ℝ)))
      (2 * Real.log Real.goldenRatio) :=
  artanh_sqrt_five_div_three_eq_two_mul_log_goldenRatio ▸ hasSum_artanh_sqrt_five_div_lucas_odd

/-- `tsum` golden-ratio logarithm form of `hasSum_artanh_sqrt_five_div_lucas_odd`. -/
theorem tsum_artanh_sqrt_five_div_lucas_odd_eq_two_mul_log_goldenRatio :
    (∑' m : ℕ, Real.artanh (√5 / (Int.lucas (2 * (m + 1) + 1) : ℝ))) =
      2 * Real.log Real.goldenRatio :=
  hasSum_artanh_sqrt_five_div_lucas_odd_eq_two_mul_log_goldenRatio.tsum_eq

/-- Hyperbolic Lucas–Fibonacci series along $4m$:
$\sum_{m=0}^\infty \mathrm{artanh}(5\sqrt{5} F_{4(m+1)} / L_{4(m+1)}^2) =
\mathrm{artanh}(\sqrt{5} / 3)$. -/
theorem hasSum_artanh_five_sqrt_five_fib_four_mul :
    HasSum (fun m : ℕ ↦
      Real.artanh (5 * √5 * (Int.fib (4 * (m + 1)) : ℝ) / (Int.lucas (4 * (m + 1)) : ℝ) ^ 2))
      (Real.artanh (√5 / 3)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 2 ((2 + 0 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_2_2]
    exact sqrt_five_lt_three
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inl rfl) (s := 2) (r := 0)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_2_2] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_five_sqrt_five_fib_four_mul`. -/
theorem tsum_artanh_five_sqrt_five_fib_four_mul :
    (∑' m : ℕ,
      Real.artanh (5 * √5 * (Int.fib (4 * (m + 1)) : ℝ) / (Int.lucas (4 * (m + 1)) : ℝ) ^ 2)) =
      Real.artanh (√5 / 3) :=
  hasSum_artanh_five_sqrt_five_fib_four_mul.tsum_eq

/-- Golden-ratio logarithm form of `hasSum_artanh_five_sqrt_five_fib_four_mul`. -/
theorem hasSum_artanh_five_sqrt_five_fib_four_mul_eq_two_mul_log_goldenRatio :
    HasSum (fun m : ℕ ↦
      Real.artanh (5 * √5 * (Int.fib (4 * (m + 1)) : ℝ) / (Int.lucas (4 * (m + 1)) : ℝ) ^ 2))
      (2 * Real.log Real.goldenRatio) :=
  artanh_sqrt_five_div_three_eq_two_mul_log_goldenRatio ▸ hasSum_artanh_five_sqrt_five_fib_four_mul

/-- `tsum` golden-ratio logarithm form of `hasSum_artanh_five_sqrt_five_fib_four_mul`. -/
theorem tsum_artanh_five_sqrt_five_fib_four_mul_eq_two_mul_log_goldenRatio :
    (∑' m : ℕ,
      Real.artanh (5 * √5 * (Int.fib (4 * (m + 1)) : ℝ) / (Int.lucas (4 * (m + 1)) : ℝ) ^ 2)) =
      2 * Real.log Real.goldenRatio :=
  hasSum_artanh_five_sqrt_five_fib_four_mul_eq_two_mul_log_goldenRatio.tsum_eq

/-- Hyperbolic Lucas–Fibonacci series along $4m + 2$:
$\sum_{m=0}^\infty \mathrm{artanh}(5\sqrt{5} F_{4(m+1)+2} / L_{4(m+1)+2}^2) =
\mathrm{artanh}(\sqrt{5} / 7)$. -/
theorem hasSum_artanh_five_sqrt_five_fib_four_mul_add_two :
    HasSum (fun m : ℕ ↦
      Real.artanh (5 * √5 * (Int.fib (4 * (m + 1) + 2) : ℝ) /
        (Int.lucas (4 * (m + 1) + 2) : ℝ) ^ 2))
      (Real.artanh (√5 / 7)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (2 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (2 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 2 ((2 + 2 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_2_4]
    linarith [sqrt_five_lt_three]
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inl rfl) (s := 2) (r := 2)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_2_4] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_five_sqrt_five_fib_four_mul_add_two`. -/
theorem tsum_artanh_five_sqrt_five_fib_four_mul_add_two :
    (∑' m : ℕ, Real.artanh (5 * √5 * (Int.fib (4 * (m + 1) + 2) : ℝ) /
      (Int.lucas (4 * (m + 1) + 2) : ℝ) ^ 2)) = Real.artanh (√5 / 7) :=
  hasSum_artanh_five_sqrt_five_fib_four_mul_add_two.tsum_eq

/-! #### Item 8: Alternating hyperbolic Lucas series -/

/-- Alternating hyperbolic Lucas–Fibonacci series along $2m$ starting at $m = 2$:
$\sum_{m=0}^\infty (-1)^{m+1} \mathrm{artanh}(5\sqrt{5} F_{2(m+2)} / L_{2(m+2)}^2) =
-\mathrm{artanh}(\sqrt{5} / 4)$. -/
theorem hasSum_alternating_artanh_five_sqrt_five_fib_even :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ (m + 1) *
        Real.artanh (5 * √5 * (Int.fib (2 * (m + 2)) : ℝ) / (Int.lucas (2 * (m + 2)) : ℝ) ^ 2))
      (-Real.artanh (√5 / 4)) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 → binetW 1 1 ((1 : ℕ) : ℤ) < binetW 1 2 ((2 * ((2 : ℕ) : ℤ) - 1) * (1 : ℕ) + (0 : ℕ)) := by
    intro _
    norm_num [binetW_one_1_1, binetW_one_2_3, sqrtDisc_one]
    linarith [sqrt_five_lt_three]
  have h := hasSum_invTrig_seriesArgT3_from zero_lt_one (Or.inr rfl) (Or.inr rfl)
    (s := 1) (r := 0) (m₀ := 2) le_rfl (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_1, binetW_one_2_3, sqrtDisc_one] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_neg1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_artanh_five_sqrt_five_fib_even`. -/
theorem tsum_alternating_artanh_five_sqrt_five_fib_even :
    (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) *
      Real.artanh (5 * √5 * (Int.fib (2 * (m + 2)) : ℝ) / (Int.lucas (2 * (m + 2)) : ℝ) ^ 2)) =
      -Real.artanh (√5 / 4) :=
  hasSum_alternating_artanh_five_sqrt_five_fib_even.tsum_eq

/-- Alternating hyperbolic Lucas series along $4m + 1$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3\sqrt{5} / L_{4(m+1)+1}) =
\mathrm{artanh}(\sqrt{5} / 4)$. -/
theorem hasSum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_one :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (3 * √5 / (Int.lucas (4 * (m + 1) + 1) : ℝ)))
      (Real.artanh (√5 / 4)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (1 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (1 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 2 ((2 + 1 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_2_3]
    linarith [sqrt_five_lt_three]
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inr rfl) (s := 2) (r := 1)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_2_3] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_one`. -/
theorem tsum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_one :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 * √5 / (Int.lucas (4 * (m + 1) + 1) : ℝ))) =
      Real.artanh (√5 / 4) :=
  hasSum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_one.tsum_eq

/-- Alternating hyperbolic Lucas series along $4m + 3$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3\sqrt{5} / L_{4(m+1)+3}) =
\mathrm{artanh}(\sqrt{5} / 11)$. -/
theorem hasSum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_three :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (3 * √5 / (Int.lucas (4 * (m + 1) + 3) : ℝ)))
      (Real.artanh (√5 / 11)) := by
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (3 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (3 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 → binetW 1 1 ((2 : ℕ) : ℤ) < binetW 1 2 ((2 + 3 : ℕ) : ℤ) := by
    intro _
    norm_num [binetW_one_1_2, binetW_one_2_5]
    linarith [sqrt_five_lt_three]
  have h := hasSum_invTrig_seriesArgT3 zero_lt_one (Or.inr rfl) (Or.inr rfl) (s := 2) (r := 3)
    (by decide) (by decide) hdom
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_neg_one] at h
  norm_num [binetW_one_1_2, binetW_one_2_5] at h
  refine h.congr_fun fun m ↦ ?_
  rw [seriesArgT3_one_2_neg1_2]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_three`. -/
theorem tsum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_three :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 * √5 / (Int.lucas (4 * (m + 1) + 3) : ℝ))) =
      Real.artanh (√5 / 11) :=
  hasSum_alternating_artanh_three_sqrt_five_div_lucas_four_mul_add_three.tsum_eq

end Papers.arxiv_2610_24667
