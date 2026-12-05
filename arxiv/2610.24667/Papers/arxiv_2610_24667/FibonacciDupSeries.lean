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
public import Papers.arxiv_2610_24667.Duplication

/-!
# Fibonacci and Lucas Constant-Numerator Duplication Series

This module formalizes the twenty-four Fibonacci and Lucas duplication series in Section 7.2 of
Belbachir (`arXiv:2610.24667`, Corollary `\label{C5}`), specializing the duplication series theorem
at parameter $x = 1$ ($s \in \{1, 2\}$) in both `HasSum` and `tsum` forms in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2610_24667.hasSum_arctan_one_div_lucas_even`,
  `hasSum_alternating_arctan_one_div_fib_even`, and the remaining twenty-two duplication series of
  Corollary `\label{C5}` in `HasSum` and `tsum` forms.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 7.2:
  * Corollary `\label{C5}` (lines 355–372): items 1–6 (24 duplication series in `HasSum` and
    `tsum` forms).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Small Evaluations, Radical Logarithm Identities, and Quotient Helpers -/

private lemma fib_eval (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) :
    Int.fib n = match n with | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | _ => Int.fib n := by
  have h2 : Int.fib 2 = 1 := by rw [show (2 : ℤ) = 0 + 2 from rfl, Int.fib_add_two]; norm_num
  have h3 : Int.fib 3 = 2 := by
    rw [show (3 : ℤ) = 1 + 2 from rfl, Int.fib_add_two]; norm_num [h2]
  have h4 : Int.fib 4 = 3 := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, Int.fib_add_two]; norm_num [h3, h2]
  have h5 : Int.fib 5 = 5 := by
    rw [show (5 : ℤ) = 3 + 2 from rfl, Int.fib_add_two]; norm_num [h4, h3]
  rcases hn with rfl | rfl | rfl | rfl <;> assumption

private lemma lucas_eval (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) :
    Int.lucas n = match n with | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 11 | _ => Int.lucas n := by
  have h2 : Int.lucas 2 = 3 := by rw [show (2 : ℤ) = 0 + 2 from rfl, Int.lucas_add_two]; norm_num
  have h3 : Int.lucas 3 = 4 := by
    rw [show (3 : ℤ) = 1 + 2 from rfl, Int.lucas_add_two]; norm_num [h2]
  have h4 : Int.lucas 4 = 7 := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, Int.lucas_add_two]; norm_num [h3, h2]
  have h5 : Int.lucas 5 = 11 := by
    rw [show (5 : ℤ) = 3 + 2 from rfl, Int.lucas_add_two]; norm_num [h4, h3]
  rcases hn with rfl | rfl | rfl | rfl <;> assumption

private lemma binetW_one_1_1 : binetW 1 1 1 = √5 := by rw [binetW_one_one_param]; norm_num
private lemma binetW_one_1_2 : binetW 1 1 2 = √5 := by
  rw [binetW_one_one_param, show (2 : ℤ) = (2 : ℕ) from rfl, fib_eval 2 (Or.inl rfl)]; norm_num
private lemma binetW_one_1_3 : binetW 1 1 3 = 2 * √5 := by
  rw [binetW_one_one_param, show (3 : ℤ) = (3 : ℕ) from rfl,
    fib_eval 3 (Or.inr (Or.inl rfl))]; push_cast; ring
private lemma binetW_one_1_4 : binetW 1 1 4 = 3 * √5 := by
  rw [binetW_one_one_param, show (4 : ℤ) = (4 : ℕ) from rfl,
    fib_eval 4 (Or.inr (Or.inr (Or.inl rfl)))]; push_cast; ring
private lemma binetW_one_1_5 : binetW 1 1 5 = 5 * √5 := by
  rw [binetW_one_one_param, show (5 : ℤ) = (5 : ℕ) from rfl,
    fib_eval 5 (Or.inr (Or.inr (Or.inr rfl)))]; push_cast; ring

private lemma binetW_one_2_1 : binetW 1 2 1 = 1 := by rw [binetW_one_two_param]; norm_num
private lemma binetW_one_2_2 : binetW 1 2 2 = 3 := by
  rw [binetW_one_two_param, show (2 : ℤ) = (2 : ℕ) from rfl, lucas_eval 2 (Or.inl rfl)]; norm_num
private lemma binetW_one_2_3 : binetW 1 2 3 = 4 := by
  rw [binetW_one_two_param, show (3 : ℤ) = (3 : ℕ) from rfl,
    lucas_eval 3 (Or.inr (Or.inl rfl))]; norm_num
private lemma binetW_one_2_4 : binetW 1 2 4 = 7 := by
  rw [binetW_one_two_param, show (4 : ℤ) = (4 : ℕ) from rfl,
    lucas_eval 4 (Or.inr (Or.inr (Or.inl rfl)))]; norm_num
private lemma binetW_one_2_5 : binetW 1 2 5 = 11 := by
  rw [binetW_one_two_param, show (5 : ℤ) = (5 : ℕ) from rfl,
    lucas_eval 5 (Or.inr (Or.inr (Or.inr rfl)))]; norm_num

private lemma sqrtDisc_one : sqrtDisc 1 = √5 := by
  rw [sqrtDisc_def, disc_def]; norm_num

private lemma sq_sqrt_five : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < √5 := by
  rw [← Real.sqrt_sq zero_le_two]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma half_artanh_two_div_three :
    (1 / 2 : ℝ) * Real.artanh (2 / 3) = (1 / 4 : ℝ) * Real.log 5 := by
  rw [Real.artanh_eq_half_log (by norm_num)]
  norm_num
  ring

private lemma half_artanh_two_div_sqrt_five :
    (1 / 2 : ℝ) * Real.artanh (2 / √5) = (3 / 2 : ℝ) * Real.log Real.goldenRatio := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hlt : 2 / √5 < 1 := (div_lt_one h5).mpr two_lt_sqrt_five
  have hpos : 0 < 2 / √5 := div_pos zero_lt_two h5
  rw [Real.artanh_eq_half_log ⟨by linarith, hlt.le⟩]
  have hquot : (1 + 2 / √5) / (1 - 2 / √5) = Real.goldenRatio ^ 6 := by
    have h1 : (1 + 2 / √5) / (1 - 2 / √5) = 9 + 4 * √5 := by
      rw [div_eq_iff (sub_ne_zero.mpr hlt.ne.symm)]
      field_simp [h5.ne']
      rw [← sub_eq_zero]; ring_nf; rw [sq_sqrt_five]; norm_num
    have h2 : Real.goldenRatio ^ 6 = 9 + 4 * √5 := by
      have hsq := Real.goldenRatio_sq
      have h6 : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
        calc Real.goldenRatio ^ 6 = (Real.goldenRatio ^ 2) ^ 3 := by ring
          _ = (Real.goldenRatio + 1) ^ 3 := by rw [hsq]
          _ = Real.goldenRatio * Real.goldenRatio ^ 2 + 3 * Real.goldenRatio ^ 2 +
              3 * Real.goldenRatio + 1 := by ring
          _ = Real.goldenRatio * (Real.goldenRatio + 1) + 3 * (Real.goldenRatio + 1) +
              3 * Real.goldenRatio + 1 := by rw [hsq]
          _ = Real.goldenRatio ^ 2 + 7 * Real.goldenRatio + 4 := by ring
          _ = (Real.goldenRatio + 1) + 7 * Real.goldenRatio + 4 := by rw [hsq]
          _ = 8 * Real.goldenRatio + 5 := by ring
      rw [h6, Real.goldenRatio]; ring
    rw [h1, h2]
  rw [hquot, Real.log_pow]
  push_cast
  ring

private lemma half_artanh_inv_sqrt_five :
    (1 / 2 : ℝ) * Real.artanh (1 / √5) = (1 / 2 : ℝ) * Real.log Real.goldenRatio := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hlt : 1 / √5 < 1 := (div_lt_one h5).mpr (by linarith [two_lt_sqrt_five])
  have hpos : 0 < 1 / √5 := div_pos zero_lt_one h5
  rw [Real.artanh_eq_half_log ⟨by linarith, hlt.le⟩]
  have hquot : (1 + 1 / √5) / (1 - 1 / √5) = Real.goldenRatio ^ 2 := by
    have h1 : (1 + 1 / √5) / (1 - 1 / √5) = (3 + √5) / 2 := by
      rw [div_eq_iff (sub_ne_zero.mpr hlt.ne.symm)]
      field_simp [h5.ne']
      rw [← sub_eq_zero]; ring_nf; rw [sq_sqrt_five]; norm_num
    have h2 : Real.goldenRatio ^ 2 = (3 + √5) / 2 := by
      rw [Real.goldenRatio]
      rw [← sub_eq_zero]; ring_nf; rw [sq_sqrt_five]; norm_num
    rw [h1, h2]
  rw [hquot, Real.log_pow]
  push_cast
  ring

private lemma dup_quot_2_1_1 (m : ℤ) :
    binetW 1 (dupJ 1 1) 1 / binetW 1 (dupJPrime 2 1 1) m = 1 / (Int.lucas m : ℝ) := by
  rw [dupJPrime_two, dupJ_one_one, binetW_one_2_1, binetW_one_two_param]

private lemma dup_quot_2_neg1_1 (m : ℤ) :
    binetW 1 (dupJ (-1) 1) 1 / binetW 1 (dupJPrime 2 (-1) 1) m = 1 / (Int.fib m : ℝ) := by
  rw [dupJPrime_two, dupJ_neg_one_one, binetW_one_1_1, binetW_one_one_param]
  simpa using mul_div_mul_left 1 (Int.fib m : ℝ) (by positivity : (√5 : ℝ) ≠ 0)

private lemma dup_quot_2_1_2 (m : ℤ) :
    binetW 1 (dupJ 1 2) 2 / binetW 1 (dupJPrime 2 1 2) m = 1 / (Int.fib m : ℝ) := by
  rw [dupJPrime_two, dupJ_one_two, binetW_one_1_2, binetW_one_one_param]
  simpa using mul_div_mul_left 1 (Int.fib m : ℝ) (by positivity : (√5 : ℝ) ≠ 0)

private lemma dup_quot_2_neg1_2 (m : ℤ) :
    binetW 1 (dupJ (-1) 2) 2 / binetW 1 (dupJPrime 2 (-1) 2) m = 3 / (Int.lucas m : ℝ) := by
  rw [dupJPrime_two, dupJ_neg_one_two, binetW_one_2_2, binetW_one_two_param]

private lemma dup_quot_1_1_1 (m : ℤ) :
    binetW 1 (dupJ 1 1) 1 / binetW 1 (dupJPrime 1 1 1) m =
      1 / (√5 * (Int.fib m : ℝ)) := by
  rw [dupJPrime_one, dupJ_one_one, show (3 : ℕ) - 2 = 1 from rfl, binetW_one_2_1,
    binetW_one_one_param]

private lemma dup_quot_1_neg1_1 (m : ℤ) :
    binetW 1 (dupJ (-1) 1) 1 / binetW 1 (dupJPrime 1 (-1) 1) m =
      √5 / (Int.lucas m : ℝ) := by
  rw [dupJPrime_one, dupJ_neg_one_one, show (3 : ℕ) - 1 = 2 from rfl, binetW_one_1_1,
    binetW_one_two_param]

private lemma dup_quot_1_1_2 (m : ℤ) :
    binetW 1 (dupJ 1 2) 2 / binetW 1 (dupJPrime 1 1 2) m =
      √5 / (Int.lucas m : ℝ) := by
  rw [dupJPrime_one, dupJ_one_two, show (3 : ℕ) - 1 = 2 from rfl, binetW_one_1_2,
    binetW_one_two_param]

private lemma dup_quot_1_neg1_2 (m : ℤ) :
    binetW 1 (dupJ (-1) 2) 2 / binetW 1 (dupJPrime 1 (-1) 2) m =
      3 / (√5 * (Int.fib m : ℝ)) := by
  rw [dupJPrime_one, dupJ_neg_one_two, show (3 : ℕ) - 2 = 1 from rfl, binetW_one_2_2,
    binetW_one_one_param]

private lemma hasSum_arctan_dup_one {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (s r : ℕ) (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1)
    {g : ℕ → ℝ} {t : ℝ}
    (hg : ∀ m : ℕ, (η : ℝ) ^ m * Real.arctan
      (binetW 1 (dupJ η s) s /
        binetW 1 (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)) = g m)
    (ht : 2 / binetW 1 i ((s + r : ℕ) : ℤ) = t) :
    HasSum g ((1 / 2 : ℝ) * Real.arctan t) := by
  have h := hasSum_invTrig_dup_binetW zero_lt_one hi hη (s := s) (r := r) hs
  rw [hθ] at h; simp only [invTrig_one, ht] at h; exact h.congr_fun fun m ↦ (hg m).symm

private lemma hasSum_artanh_dup_one {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (s r : ℕ) (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1)
    {g : ℕ → ℝ} {L : ℝ}
    (hg : ∀ m : ℕ, (η : ℝ) ^ m * Real.artanh
      (binetW 1 (dupJ η s) s /
        binetW 1 (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)) = g m)
    (hL : (1 / 2 : ℝ) * Real.artanh (2 / binetW 1 i ((s + r : ℕ) : ℤ)) = L) :
    HasSum g L := by
  have h := hasSum_invTrig_dup_binetW zero_lt_one hi hη (s := s) (r := r) hs
  rw [hθ] at h; simp only [invTrig_neg_one, hL] at h; exact h.congr_fun fun m ↦ (hg m).symm

/-! ### Part 2: The Twenty-Four Duplication Series (`Corollary 7.4`) -/

/-! #### Item 1: $i = 2, s = 1$ -/

/-- Duplication circular Lucas series:
$\sum_{m=0}^\infty \arctan(1 / L_{2(m+1)}) = \frac{1}{2}\arctan 2$. -/
theorem hasSum_arctan_one_div_lucas_even :
    HasSum (fun m : ℕ ↦ Real.arctan (1 / (Int.lucas (2 * (m + 1)) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan 2) :=
  hasSum_arctan_dup_one (Or.inr rfl) (Or.inl rfl) 1 0 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_1_1, one_pow, one_mul]; ring_nf)
    (by norm_num [binetW_one_2_1])

/-- `tsum` form of `hasSum_arctan_one_div_lucas_even`. -/
theorem tsum_arctan_one_div_lucas_even :
    (∑' m : ℕ, Real.arctan (1 / (Int.lucas (2 * (m + 1)) : ℝ))) = (1 / 2 : ℝ) * Real.arctan 2 :=
  hasSum_arctan_one_div_lucas_even.tsum_eq

/-- Duplication alternating circular Fibonacci series:
$\sum_{m=0}^\infty (-1)^m \arctan(1 / F_{2(m+1)}) = \frac{1}{2}\arctan 2$. -/
theorem hasSum_alternating_arctan_one_div_fib_even :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (1 / (Int.fib (2 * (m + 1)) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan 2) :=
  hasSum_arctan_dup_one (Or.inr rfl) (Or.inr rfl) 1 0 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_neg1_1]; ring_nf)
    (by norm_num [binetW_one_2_1])

/-- `tsum` form of `hasSum_alternating_arctan_one_div_fib_even`. -/
theorem tsum_alternating_arctan_one_div_fib_even :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (1 / (Int.fib (2 * (m + 1)) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan 2 :=
  hasSum_alternating_arctan_one_div_fib_even.tsum_eq

/-- Duplication hyperbolic Lucas series along $2m + 1$:
$\sum_{m=0}^\infty \mathrm{artanh}(1 / L_{2(m+1)+1}) = \frac{1}{4}\log 5$. -/
theorem hasSum_artanh_one_div_lucas_odd :
    HasSum (fun m : ℕ ↦ Real.artanh (1 / (Int.lucas (2 * (m + 1) + 1) : ℝ)))
      ((1 / 4 : ℝ) * Real.log 5) :=
  hasSum_artanh_dup_one (Or.inr rfl) (Or.inl rfl) 1 1 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_1_1, one_pow, one_mul])
    (by norm_num [binetW_one_2_2]; exact half_artanh_two_div_three)

/-- `tsum` form of `hasSum_artanh_one_div_lucas_odd`. -/
theorem tsum_artanh_one_div_lucas_odd :
    (∑' m : ℕ, Real.artanh (1 / (Int.lucas (2 * (m + 1) + 1) : ℝ))) = (1 / 4 : ℝ) * Real.log 5 :=
  hasSum_artanh_one_div_lucas_odd.tsum_eq

/-- Duplication alternating hyperbolic Fibonacci series along $2m + 1$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(1 / F_{2(m+1)+1}) = \frac{1}{4}\log 5$. -/
theorem hasSum_alternating_artanh_one_div_fib_odd :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (1 / (Int.fib (2 * (m + 1) + 1) : ℝ)))
      ((1 / 4 : ℝ) * Real.log 5) :=
  hasSum_artanh_dup_one (Or.inr rfl) (Or.inr rfl) 1 1 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_neg1_1])
    (by norm_num [binetW_one_2_2]; exact half_artanh_two_div_three)

/-- `tsum` form of `hasSum_alternating_artanh_one_div_fib_odd`. -/
theorem tsum_alternating_artanh_one_div_fib_odd :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (1 / (Int.fib (2 * (m + 1) + 1) : ℝ))) =
      (1 / 4 : ℝ) * Real.log 5 :=
  hasSum_alternating_artanh_one_div_fib_odd.tsum_eq

/-! #### Item 2: $i = 2, s = 2, r = 0, 1$ -/

/-- Duplication hyperbolic Fibonacci series along $4m$:
$\sum_{m=0}^\infty \mathrm{artanh}(1 / F_{4(m+1)}) = \frac{1}{4}\log 5$. -/
theorem hasSum_artanh_one_div_fib_four_mul :
    HasSum (fun m : ℕ ↦ Real.artanh (1 / (Int.fib (4 * (m + 1)) : ℝ)))
      ((1 / 4 : ℝ) * Real.log 5) :=
  hasSum_artanh_dup_one (Or.inr rfl) (Or.inl rfl) 2 0 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_1_2, one_pow, one_mul]; ring_nf)
    (by norm_num [binetW_one_2_2]; exact half_artanh_two_div_three)

/-- `tsum` form of `hasSum_artanh_one_div_fib_four_mul`. -/
theorem tsum_artanh_one_div_fib_four_mul :
    (∑' m : ℕ, Real.artanh (1 / (Int.fib (4 * (m + 1)) : ℝ))) = (1 / 4 : ℝ) * Real.log 5 :=
  hasSum_artanh_one_div_fib_four_mul.tsum_eq

/-- Duplication alternating hyperbolic Lucas series along $4m$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3 / L_{4(m+1)}) = \frac{1}{4}\log 5$. -/
theorem hasSum_alternating_artanh_three_div_lucas_four_mul :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (3 / (Int.lucas (4 * (m + 1)) : ℝ)))
      ((1 / 4 : ℝ) * Real.log 5) :=
  hasSum_artanh_dup_one (Or.inr rfl) (Or.inr rfl) 2 0 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_neg1_2]; ring_nf)
    (by norm_num [binetW_one_2_2]; exact half_artanh_two_div_three)

/-- `tsum` form of `hasSum_alternating_artanh_three_div_lucas_four_mul`. -/
theorem tsum_alternating_artanh_three_div_lucas_four_mul :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 / (Int.lucas (4 * (m + 1)) : ℝ))) =
      (1 / 4 : ℝ) * Real.log 5 :=
  hasSum_alternating_artanh_three_div_lucas_four_mul.tsum_eq

/-- Duplication circular Fibonacci series along $4m + 1$:
$\sum_{m=0}^\infty \arctan(1 / F_{4(m+1)+1}) = \frac{1}{2}\arctan(1 / 2)$. -/
theorem hasSum_arctan_one_div_fib_four_mul_add_one :
    HasSum (fun m : ℕ ↦ Real.arctan (1 / (Int.fib (4 * (m + 1) + 1) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (1 / 2)) :=
  hasSum_arctan_dup_one (Or.inr rfl) (Or.inl rfl) 2 1 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_1_2, one_pow, one_mul])
    (by norm_num [binetW_one_2_3])

/-- `tsum` form of `hasSum_arctan_one_div_fib_four_mul_add_one`. -/
theorem tsum_arctan_one_div_fib_four_mul_add_one :
    (∑' m : ℕ, Real.arctan (1 / (Int.fib (4 * (m + 1) + 1) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (1 / 2) :=
  hasSum_arctan_one_div_fib_four_mul_add_one.tsum_eq

/-- Duplication alternating circular Lucas series along $4m + 1$:
$\sum_{m=0}^\infty (-1)^m \arctan(3 / L_{4(m+1)+1}) = \frac{1}{2}\arctan(1 / 2)$. -/
theorem hasSum_alternating_arctan_three_div_lucas_four_mul_add_one :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 / (Int.lucas (4 * (m + 1) + 1) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (1 / 2)) :=
  hasSum_arctan_dup_one (Or.inr rfl) (Or.inr rfl) 2 1 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_neg1_2])
    (by norm_num [binetW_one_2_3])

/-- `tsum` form of `hasSum_alternating_arctan_three_div_lucas_four_mul_add_one`. -/
theorem tsum_alternating_arctan_three_div_lucas_four_mul_add_one :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 / (Int.lucas (4 * (m + 1) + 1) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (1 / 2) :=
  hasSum_alternating_arctan_three_div_lucas_four_mul_add_one.tsum_eq

/-! #### Item 3: $i = 2, s = 2, r = 2, 3$ -/

/-- Duplication hyperbolic Fibonacci series along $4m + 2$:
$\sum_{m=0}^\infty \mathrm{artanh}(1 / F_{4(m+1)+2}) = \frac{1}{2}\mathrm{artanh}(2 / 7)$. -/
theorem hasSum_artanh_one_div_fib_four_mul_add_two :
    HasSum (fun m : ℕ ↦ Real.artanh (1 / (Int.fib (4 * (m + 1) + 2) : ℝ)))
      ((1 / 2 : ℝ) * Real.artanh (2 / 7)) :=
  hasSum_artanh_dup_one (Or.inr rfl) (Or.inl rfl) 2 2 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_1_2, one_pow, one_mul])
    (by norm_num [binetW_one_2_4])

/-- `tsum` form of `hasSum_artanh_one_div_fib_four_mul_add_two`. -/
theorem tsum_artanh_one_div_fib_four_mul_add_two :
    (∑' m : ℕ, Real.artanh (1 / (Int.fib (4 * (m + 1) + 2) : ℝ))) =
      (1 / 2 : ℝ) * Real.artanh (2 / 7) :=
  hasSum_artanh_one_div_fib_four_mul_add_two.tsum_eq

/-- Duplication alternating hyperbolic Lucas series along $4m + 2$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3 / L_{4(m+1)+2}) = \frac{1}{2}\mathrm{artanh}(2 / 7)$. -/
theorem hasSum_alternating_artanh_three_div_lucas_four_mul_add_two :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (3 / (Int.lucas (4 * (m + 1) + 2) : ℝ)))
      ((1 / 2 : ℝ) * Real.artanh (2 / 7)) :=
  hasSum_artanh_dup_one (Or.inr rfl) (Or.inr rfl) 2 2 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_neg1_2])
    (by norm_num [binetW_one_2_4])

/-- `tsum` form of `hasSum_alternating_artanh_three_div_lucas_four_mul_add_two`. -/
theorem tsum_alternating_artanh_three_div_lucas_four_mul_add_two :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 / (Int.lucas (4 * (m + 1) + 2) : ℝ))) =
      (1 / 2 : ℝ) * Real.artanh (2 / 7) :=
  hasSum_alternating_artanh_three_div_lucas_four_mul_add_two.tsum_eq

/-- Duplication circular Fibonacci series along $4m + 3$:
$\sum_{m=0}^\infty \arctan(1 / F_{4(m+1)+3}) = \frac{1}{2}\arctan(2 / 11)$. -/
theorem hasSum_arctan_one_div_fib_four_mul_add_three :
    HasSum (fun m : ℕ ↦ Real.arctan (1 / (Int.fib (4 * (m + 1) + 3) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (2 / 11)) :=
  hasSum_arctan_dup_one (Or.inr rfl) (Or.inl rfl) 2 3 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_1_2, one_pow, one_mul])
    (by norm_num [binetW_one_2_5])

/-- `tsum` form of `hasSum_arctan_one_div_fib_four_mul_add_three`. -/
theorem tsum_arctan_one_div_fib_four_mul_add_three :
    (∑' m : ℕ, Real.arctan (1 / (Int.fib (4 * (m + 1) + 3) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (2 / 11) :=
  hasSum_arctan_one_div_fib_four_mul_add_three.tsum_eq

/-- Duplication alternating circular Lucas series along $4m + 3$:
$\sum_{m=0}^\infty (-1)^m \arctan(3 / L_{4(m+1)+3}) = \frac{1}{2}\arctan(2 / 11)$. -/
theorem hasSum_alternating_arctan_three_div_lucas_four_mul_add_three :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 / (Int.lucas (4 * (m + 1) + 3) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (2 / 11)) :=
  hasSum_arctan_dup_one (Or.inr rfl) (Or.inr rfl) 2 3 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_2_neg1_2])
    (by norm_num [binetW_one_2_5])

/-- `tsum` form of `hasSum_alternating_arctan_three_div_lucas_four_mul_add_three`. -/
theorem tsum_alternating_arctan_three_div_lucas_four_mul_add_three :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 / (Int.lucas (4 * (m + 1) + 3) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (2 / 11) :=
  hasSum_alternating_arctan_three_div_lucas_four_mul_add_three.tsum_eq

/-! #### Item 4: $i = 1, s = 1$ -/

/-- Duplication hyperbolic Fibonacci series with $\sqrt{5}$ along $2m$:
$\sum_{m=0}^\infty \mathrm{artanh}(1 / (\sqrt{5} F_{2(m+1)})) = \frac{3}{2}\log\varphi$. -/
theorem hasSum_artanh_one_div_sqrt_five_mul_fib_even :
    HasSum (fun m : ℕ ↦ Real.artanh (1 / (√5 * (Int.fib (2 * (m + 1)) : ℝ))))
      ((3 / 2 : ℝ) * Real.log Real.goldenRatio) :=
  hasSum_artanh_dup_one (Or.inl rfl) (Or.inl rfl) 1 0 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_1_1, one_pow, one_mul]; ring_nf)
    (by norm_num [binetW_one_1_1, sqrtDisc_one]; exact half_artanh_two_div_sqrt_five)

/-- `tsum` form of `hasSum_artanh_one_div_sqrt_five_mul_fib_even`. -/
theorem tsum_artanh_one_div_sqrt_five_mul_fib_even :
    (∑' m : ℕ, Real.artanh (1 / (√5 * (Int.fib (2 * (m + 1)) : ℝ)))) =
      (3 / 2 : ℝ) * Real.log Real.goldenRatio :=
  hasSum_artanh_one_div_sqrt_five_mul_fib_even.tsum_eq

/-- Duplication alternating hyperbolic Lucas series along $2m$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(\sqrt{5} / L_{2(m+1)}) = \frac{3}{2}\log\varphi$. -/
theorem hasSum_alternating_artanh_sqrt_five_div_lucas_even :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.artanh (√5 / (Int.lucas (2 * (m + 1)) : ℝ)))
      ((3 / 2 : ℝ) * Real.log Real.goldenRatio) :=
  hasSum_artanh_dup_one (Or.inl rfl) (Or.inr rfl) 1 0 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_neg1_1]; ring_nf)
    (by norm_num [binetW_one_1_1, sqrtDisc_one]; exact half_artanh_two_div_sqrt_five)

/-- `tsum` form of `hasSum_alternating_artanh_sqrt_five_div_lucas_even`. -/
theorem tsum_alternating_artanh_sqrt_five_div_lucas_even :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (√5 / (Int.lucas (2 * (m + 1)) : ℝ))) =
      (3 / 2 : ℝ) * Real.log Real.goldenRatio :=
  hasSum_alternating_artanh_sqrt_five_div_lucas_even.tsum_eq

/-- Duplication circular Fibonacci series with $\sqrt{5}$ along $2m + 1$:
$\sum_{m=0}^\infty \arctan(1 / (\sqrt{5} F_{2(m+1)+1})) = \frac{1}{2}\arctan(2 / \sqrt{5})$. -/
theorem hasSum_arctan_one_div_sqrt_five_mul_fib_odd :
    HasSum (fun m : ℕ ↦ Real.arctan (1 / (√5 * (Int.fib (2 * (m + 1) + 1) : ℝ))))
      ((1 / 2 : ℝ) * Real.arctan (2 / √5)) :=
  hasSum_arctan_dup_one (Or.inl rfl) (Or.inl rfl) 1 1 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_1_1, one_pow, one_mul])
    (by norm_num [binetW_one_1_2])

/-- `tsum` form of `hasSum_arctan_one_div_sqrt_five_mul_fib_odd`. -/
theorem tsum_arctan_one_div_sqrt_five_mul_fib_odd :
    (∑' m : ℕ, Real.arctan (1 / (√5 * (Int.fib (2 * (m + 1) + 1) : ℝ)))) =
      (1 / 2 : ℝ) * Real.arctan (2 / √5) :=
  hasSum_arctan_one_div_sqrt_five_mul_fib_odd.tsum_eq

/-- Duplication alternating circular Lucas series along $2m + 1$:
$\sum_{m=0}^\infty (-1)^m \arctan(\sqrt{5} / L_{2(m+1)+1}) = \frac{1}{2}\arctan(2 / \sqrt{5})$. -/
theorem hasSum_alternating_arctan_sqrt_five_div_lucas_odd :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (√5 / (Int.lucas (2 * (m + 1) + 1) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (2 / √5)) :=
  hasSum_arctan_dup_one (Or.inl rfl) (Or.inr rfl) 1 1 le_rfl (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_neg1_1])
    (by norm_num [binetW_one_1_2])

/-- `tsum` form of `hasSum_alternating_arctan_sqrt_five_div_lucas_odd`. -/
theorem tsum_alternating_arctan_sqrt_five_div_lucas_odd :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (√5 / (Int.lucas (2 * (m + 1) + 1) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (2 / √5) :=
  hasSum_alternating_arctan_sqrt_five_div_lucas_odd.tsum_eq

/-! #### Item 5: $i = 1, s = 2, r = 0, 1$ -/

/-- Duplication circular Lucas series along $4m$:
$\sum_{m=0}^\infty \arctan(\sqrt{5} / L_{4(m+1)}) = \frac{1}{2}\arctan(2 / \sqrt{5})$. -/
theorem hasSum_arctan_sqrt_five_div_lucas_four_mul :
    HasSum (fun m : ℕ ↦ Real.arctan (√5 / (Int.lucas (4 * (m + 1)) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (2 / √5)) :=
  hasSum_arctan_dup_one (Or.inl rfl) (Or.inl rfl) 2 0 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_1_2, one_pow, one_mul]; ring_nf)
    (by norm_num [binetW_one_1_2])

/-- `tsum` form of `hasSum_arctan_sqrt_five_div_lucas_four_mul`. -/
theorem tsum_arctan_sqrt_five_div_lucas_four_mul :
    (∑' m : ℕ, Real.arctan (√5 / (Int.lucas (4 * (m + 1)) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (2 / √5) :=
  hasSum_arctan_sqrt_five_div_lucas_four_mul.tsum_eq

/-- Duplication alternating circular Fibonacci series along $4m$:
$\sum_{m=0}^\infty (-1)^m \arctan(3 / (\sqrt{5} F_{4(m+1)})) = \frac{1}{2}\arctan(2 / \sqrt{5})$. -/
theorem hasSum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 / (√5 * (Int.fib (4 * (m + 1)) : ℝ))))
      ((1 / 2 : ℝ) * Real.arctan (2 / √5)) :=
  hasSum_arctan_dup_one (Or.inl rfl) (Or.inr rfl) 2 0 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_neg1_2]; ring_nf)
    (by norm_num [binetW_one_1_2])

/-- `tsum` form of `hasSum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul`. -/
theorem tsum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 / (√5 * (Int.fib (4 * (m + 1)) : ℝ)))) =
      (1 / 2 : ℝ) * Real.arctan (2 / √5) :=
  hasSum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul.tsum_eq

/-- Duplication hyperbolic Lucas series along $4m + 1$:
$\sum_{m=0}^\infty \mathrm{artanh}(\sqrt{5} / L_{4(m+1)+1}) = \frac{1}{2}\log\varphi$. -/
theorem hasSum_artanh_sqrt_five_div_lucas_four_mul_add_one :
    HasSum (fun m : ℕ ↦ Real.artanh (√5 / (Int.lucas (4 * (m + 1) + 1) : ℝ)))
      ((1 / 2 : ℝ) * Real.log Real.goldenRatio) :=
  hasSum_artanh_dup_one (Or.inl rfl) (Or.inl rfl) 2 1 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_1_2, one_pow, one_mul])
    (by
      norm_num [binetW_one_1_3]
      rw [show (2 : ℝ) / (2 * √5) = 1 / √5 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]]
      linarith [half_artanh_inv_sqrt_five])

/-- `tsum` form of `hasSum_artanh_sqrt_five_div_lucas_four_mul_add_one`. -/
theorem tsum_artanh_sqrt_five_div_lucas_four_mul_add_one :
    (∑' m : ℕ, Real.artanh (√5 / (Int.lucas (4 * (m + 1) + 1) : ℝ))) =
      (1 / 2 : ℝ) * Real.log Real.goldenRatio :=
  hasSum_artanh_sqrt_five_div_lucas_four_mul_add_one.tsum_eq

/-- Duplication alternating hyperbolic Fibonacci series along $4m + 1$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3 / (\sqrt{5} F_{4(m+1)+1})) = \frac{1}{2}\log\varphi$. -/
theorem hasSum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_one :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.artanh (3 / (√5 * (Int.fib (4 * (m + 1) + 1) : ℝ))))
      ((1 / 2 : ℝ) * Real.log Real.goldenRatio) :=
  hasSum_artanh_dup_one (Or.inl rfl) (Or.inr rfl) 2 1 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_neg1_2])
    (by
      norm_num [binetW_one_1_3]
      rw [show (2 : ℝ) / (2 * √5) = 1 / √5 by field_simp [(by positivity : (√5 : ℝ) ≠ 0)]]
      linarith [half_artanh_inv_sqrt_five])

/-- `tsum` form of `hasSum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_one`. -/
theorem tsum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_one :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 / (√5 * (Int.fib (4 * (m + 1) + 1) : ℝ)))) =
      (1 / 2 : ℝ) * Real.log Real.goldenRatio :=
  hasSum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_one.tsum_eq

/-! #### Item 6: $i = 1, s = 2, r = 2, 3$ -/

/-- Duplication circular Lucas series along $4m + 2$:
$\sum_{m=0}^\infty \arctan(\sqrt{5} / L_{4(m+1)+2}) = \frac{1}{2}\arctan(2 / (3\sqrt{5}))$. -/
theorem hasSum_arctan_sqrt_five_div_lucas_four_mul_add_two :
    HasSum (fun m : ℕ ↦ Real.arctan (√5 / (Int.lucas (4 * (m + 1) + 2) : ℝ)))
      ((1 / 2 : ℝ) * Real.arctan (2 / (3 * √5))) :=
  hasSum_arctan_dup_one (Or.inl rfl) (Or.inl rfl) 2 2 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_1_2, one_pow, one_mul])
    (by norm_num [binetW_one_1_4])

/-- `tsum` form of `hasSum_arctan_sqrt_five_div_lucas_four_mul_add_two`. -/
theorem tsum_arctan_sqrt_five_div_lucas_four_mul_add_two :
    (∑' m : ℕ, Real.arctan (√5 / (Int.lucas (4 * (m + 1) + 2) : ℝ))) =
      (1 / 2 : ℝ) * Real.arctan (2 / (3 * √5)) :=
  hasSum_arctan_sqrt_five_div_lucas_four_mul_add_two.tsum_eq

/-- Duplication alternating circular Fibonacci series along $4m + 2$:
$\sum_{m=0}^\infty (-1)^m \arctan(3 / (\sqrt{5} F_{4(m+1)+2})) =
\frac{1}{2}\arctan(2 / (3\sqrt{5}))$. -/
theorem hasSum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul_add_two :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (3 / (√5 * (Int.fib (4 * (m + 1) + 2) : ℝ))))
      ((1 / 2 : ℝ) * Real.arctan (2 / (3 * √5))) :=
  hasSum_arctan_dup_one (Or.inl rfl) (Or.inr rfl) 2 2 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_neg1_2])
    (by norm_num [binetW_one_1_4])

/-- `tsum` form of `hasSum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul_add_two`. -/
theorem tsum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul_add_two :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (3 / (√5 * (Int.fib (4 * (m + 1) + 2) : ℝ)))) =
      (1 / 2 : ℝ) * Real.arctan (2 / (3 * √5)) :=
  hasSum_alternating_arctan_three_div_sqrt_five_mul_fib_four_mul_add_two.tsum_eq

/-- Duplication hyperbolic Lucas series along $4m + 3$:
$\sum_{m=0}^\infty \mathrm{artanh}(\sqrt{5} / L_{4(m+1)+3}) =
\frac{1}{2}\mathrm{artanh}(2 / (5\sqrt{5}))$. -/
theorem hasSum_artanh_sqrt_five_div_lucas_four_mul_add_three :
    HasSum (fun m : ℕ ↦ Real.artanh (√5 / (Int.lucas (4 * (m + 1) + 3) : ℝ)))
      ((1 / 2 : ℝ) * Real.artanh (2 / (5 * √5))) :=
  hasSum_artanh_dup_one (Or.inl rfl) (Or.inl rfl) 2 3 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_1_2, one_pow, one_mul])
    (by norm_num [binetW_one_1_5])

/-- `tsum` form of `hasSum_artanh_sqrt_five_div_lucas_four_mul_add_three`. -/
theorem tsum_artanh_sqrt_five_div_lucas_four_mul_add_three :
    (∑' m : ℕ, Real.artanh (√5 / (Int.lucas (4 * (m + 1) + 3) : ℝ))) =
      (1 / 2 : ℝ) * Real.artanh (2 / (5 * √5)) :=
  hasSum_artanh_sqrt_five_div_lucas_four_mul_add_three.tsum_eq

/-- Duplication alternating hyperbolic Fibonacci series along $4m + 3$:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(3 / (\sqrt{5} F_{4(m+1)+3})) =
\frac{1}{2}\mathrm{artanh}(2 / (5\sqrt{5}))$. -/
theorem hasSum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_three :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.artanh (3 / (√5 * (Int.fib (4 * (m + 1) + 3) : ℝ))))
      ((1 / 2 : ℝ) * Real.artanh (2 / (5 * √5))) :=
  hasSum_artanh_dup_one (Or.inl rfl) (Or.inr rfl) 2 3 (by decide) (by decide)
    (fun m ↦ by push_cast; rw [dup_quot_1_neg1_2])
    (by norm_num [binetW_one_1_5])

/-- `tsum` form of `hasSum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_three`. -/
theorem tsum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_three :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (3 / (√5 * (Int.fib (4 * (m + 1) + 3) : ℝ)))) =
      (1 / 2 : ℝ) * Real.artanh (2 / (5 * √5)) :=
  hasSum_alternating_artanh_three_div_sqrt_five_mul_fib_four_mul_add_three.tsum_eq

end Papers.arxiv_2610_24667
