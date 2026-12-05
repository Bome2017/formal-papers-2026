module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05062.ReducedPA

/-!
# Partisan Voter Model on Complex Networks: Four-Class Multinomial Moments

Formalizes the four-class multinomial neighborhood distribution `M_s^p(k, n)` (Equation (19))
and its exact normalization, first moments `⟨n_i⟩ = k p_i` (Equation (A7)), second moments
`⟨n_i^2⟩ = k p_i + k(k - 1) p_i^2` (Equation (A8)), and mixed moments
`⟨n_i n_j⟩ = k(k - 1) p_i p_j` for `i ≠ j` (Equation (A9)) from Section 3 and Appendix A of
Jaume Llabrés, Maxi San Miguel, and Raúl Toral, *Partisan voter model on complex networks:
Dynamics of local ordering* (`arXiv:2606.05062v2`).

## Main declarations

- `multinomial4Prob`, `multinomial4Expect`: 4-class multinomial neighborhood distribution
  `M_s^p(k, n)` (Equation (19)).
- `multinomial4Expect_one`: normalization `(p_1 + p_2 + p_3 + p_4)^k`.
- `multinomial4Expect_n1`..`multinomial4Expect_n4`: first moments (Equation (A7)).
- `multinomial4Expect_n1_sq`..`multinomial4Expect_n4_sq`: second moments (Equation (A8)).
- `multinomial4Expect_n1_n2`..`multinomial4Expect_n3_n4`: mixed moments (Equation (A9)).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_05062

open Finset

section MultinomialMoments

/-- Four-class multinomial probability `M(k; n_1, n_2, n_3, n_4)` (`main_v3_arXiv.tex`,
Eq. (19)). -/
@[expose] noncomputable def multinomial4Prob (p1 p2 p3 p4 : ℝ) (k n1 n2 n3 n4 : ℕ) : ℝ :=
  (Nat.factorial k : ℝ) /
    ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
     (Nat.factorial n3 : ℝ) * (Nat.factorial n4 : ℝ)) *
    p1 ^ n1 * p2 ^ n2 * p3 ^ n3 * p4 ^ n4

/-- Expectation `⟨f(n_1, n_2, n_3, n_4)⟩` over the 4-class multinomial distribution with
`n_1 + n_2 + n_3 + n_4 = k`. -/
@[expose] noncomputable def multinomial4Expect (p1 p2 p3 p4 : ℝ) (k : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ n1 ∈ Finset.range (k + 1),
    ∑ n2 ∈ Finset.range (k + 1 - n1),
      ∑ n3 ∈ Finset.range (k + 1 - n1 - n2),
        multinomial4Prob p1 p2 p3 p4 k n1 n2 n3 (k - n1 - n2 - n3) *
          f n1 n2 n3 (k - n1 - n2 - n3)

theorem multinomial4Expect_add (p1 p2 p3 p4 : ℝ) (k : ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 n2 n3 n4 ↦ f n1 n2 n3 n4 + g n1 n2 n3 n4) =
      multinomial4Expect p1 p2 p3 p4 k f + multinomial4Expect p1 p2 p3 p4 k g := by
  simp only [multinomial4Expect, mul_add, Finset.sum_add_distrib]

theorem multinomial4Expect_const_mul (p1 p2 p3 p4 c : ℝ) (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 n2 n3 n4 ↦ c * f n1 n2 n3 n4) =
      c * multinomial4Expect p1 p2 p3 p4 k f := by
  simp only [multinomial4Expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem binomial_coeff_factorial_real {n m : ℕ} (hm : m ≤ n) :
    (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) =
      (Nat.choose n m : ℝ) := by
  have hnat : Nat.factorial n = Nat.choose n m * (Nat.factorial m * Nat.factorial (n - m)) := by
    rw [Nat.mul_comm (Nat.choose n m), ← Nat.choose_mul_factorial_mul_factorial hm]
    ring
  have hm0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : (Nat.factorial (n - m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hreal : (Nat.factorial n : ℝ) =
      (Nat.choose n m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) := by
    exact_mod_cast hnat
  rw [hreal]
  field_simp [hm0, hnm0]

private theorem trinomial_inner_sum (p3 p4 : ℝ) (r : ℕ) :
    ∑ n3 ∈ Finset.range (r + 1),
      (Nat.factorial r : ℝ) / ((Nat.factorial n3 : ℝ) * (Nat.factorial (r - n3) : ℝ)) *
        p3 ^ n3 * p4 ^ (r - n3) = (p3 + p4) ^ r := by
  rw [add_pow p3 p4 r]
  refine Finset.sum_congr rfl fun n3 hn3 ↦ ?_
  have hle : n3 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn3)
  rw [binomial_coeff_factorial_real hle]
  ring

private theorem multinomial4Expect_congr_n3_sum (p1 p2 p3 p4 : ℝ) (k : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hg : ∀ n1 n2, n1 + n2 ≤ k →
      (∑ n3 ∈ Finset.range ((k - n1 - n2) + 1),
        multinomial4Prob p1 p2 p3 p4 k n1 n2 n3 (k - n1 - n2 - n3) *
          f n1 n2 n3 (k - n1 - n2 - n3)) = g n1 n2) :
    multinomial4Expect p1 p2 p3 p4 k f =
      ∑ n1 ∈ Finset.range (k + 1), ∑ n2 ∈ Finset.range (k + 1 - n1), g n1 n2 := by
  unfold multinomial4Expect
  refine Finset.sum_congr rfl fun n1 hn1 ↦ Finset.sum_congr rfl fun n2 hn2 ↦ ?_
  have hle1 : n1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
  have hlt2 : n2 < k + 1 - n1 := Finset.mem_range.mp hn2
  have hidx : k + 1 - n1 - n2 = (k - n1 - n2) + 1 := by omega
  rw [hidx]
  exact hg n1 n2 (by omega)

private theorem collapse_n3 (p1 p2 p3 p4 : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 n2 _ _ ↦ g n1 n2) =
      ∑ n1 ∈ Finset.range (k + 1),
        ∑ n2 ∈ Finset.range (k + 1 - n1),
          (Nat.factorial k : ℝ) /
            ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
             (Nat.factorial (k - n1 - n2) : ℝ)) *
            p1 ^ n1 * p2 ^ n2 * (p3 + p4) ^ (k - n1 - n2) * g n1 n2 := by
  refine multinomial4Expect_congr_n3_sum p1 p2 p3 p4 k _ _ fun n1 n2 _ ↦ ?_
  unfold multinomial4Prob
  have hf : (Nat.factorial (k - n1 - n2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ n3 ∈ Finset.range ((k - n1 - n2) + 1),
      (Nat.factorial k : ℝ) /
        ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
         (Nat.factorial n3 : ℝ) * (Nat.factorial (k - n1 - n2 - n3) : ℝ)) *
        p1 ^ n1 * p2 ^ n2 * p3 ^ n3 * p4 ^ (k - n1 - n2 - n3) * g n1 n2 =
      ((Nat.factorial k : ℝ) /
        ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
         (Nat.factorial (k - n1 - n2) : ℝ)) * p1 ^ n1 * p2 ^ n2 * g n1 n2) *
      ((Nat.factorial (k - n1 - n2) : ℝ) /
        ((Nat.factorial n3 : ℝ) * (Nat.factorial ((k - n1 - n2) - n3) : ℝ)) *
        p3 ^ n3 * p4 ^ ((k - n1 - n2) - n3)) := by
    intro n3 _
    have hsub : k - n1 - n2 - n3 = (k - n1 - n2) - n3 := by omega
    rw [hsub]
    field_simp [hf]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, trinomial_inner_sum]
  ring

private theorem collapse_n2_n3 (p1 p2 p3 p4 : ℝ) (k : ℕ) (g : ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 _ _ _ ↦ g n1) =
      ∑ n1 ∈ Finset.range (k + 1),
        (Nat.choose k n1 : ℝ) * p1 ^ n1 * (p2 + p3 + p4) ^ (k - n1) * g n1 := by
  rw [collapse_n3 p1 p2 p3 p4 k (fun n1 _ ↦ g n1)]
  refine Finset.sum_congr rfl fun n1 hn1 ↦ ?_
  have hle1 : n1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
  have hidx : k + 1 - n1 = (k - n1) + 1 := by omega
  rw [hidx]
  have hf : (Nat.factorial (k - n1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ n2 ∈ Finset.range ((k - n1) + 1),
      (Nat.factorial k : ℝ) /
        ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
         (Nat.factorial (k - n1 - n2) : ℝ)) *
        p1 ^ n1 * p2 ^ n2 * (p3 + p4) ^ (k - n1 - n2) * g n1 =
      ((Nat.factorial k : ℝ) / ((Nat.factorial n1 : ℝ) * (Nat.factorial (k - n1) : ℝ)) *
        p1 ^ n1 * g n1) *
      ((Nat.factorial (k - n1) : ℝ) /
        ((Nat.factorial n2 : ℝ) * (Nat.factorial ((k - n1) - n2) : ℝ)) *
        p2 ^ n2 * (p3 + p4) ^ ((k - n1) - n2)) := by
    intro n2 _
    have hsub : k - n1 - n2 = (k - n1) - n2 := by omega
    rw [hsub]
    field_simp [hf]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, trinomial_inner_sum,
    binomial_coeff_factorial_real hle1, add_assoc p2 p3 p4]
  ring

/-- Four-class multinomial theorem: the weights sum to `(p_1 + p_2 + p_3 + p_4)^k`. -/
theorem multinomial4Expect_one (p1 p2 p3 p4 : ℝ) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ _ _ ↦ 1) = (p1 + p2 + p3 + p4) ^ k := by
  rw [collapse_n2_n3 p1 p2 p3 p4 k (fun _ ↦ 1)]
  have hsum : p1 + p2 + p3 + p4 = p1 + (p2 + p3 + p4) := by ring
  rw [hsum, add_pow p1 (p2 + p3 + p4) k]
  refine Finset.sum_congr rfl fun n1 _ ↦ by ring

private theorem sum_range_sub_eq_ite {k a : ℕ} (ha : a ≤ k) (g : ℕ → ℝ) :
    ∑ b ∈ Finset.range (k + 1 - a), g b =
      ∑ b ∈ Finset.range (k + 1), if a + b ≤ k then g b else 0 := by
  have hfilter :
      Finset.filter (fun b ↦ a + b ≤ k) (Finset.range (k + 1)) =
        Finset.range (k + 1 - a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← hfilter, Finset.sum_filter]

/-- Permutation symmetry swapping `(p_1, n_1)` and `(p_2, n_2)`. -/
theorem multinomial4Expect_swap12 (p1 p2 p3 p4 : ℝ) (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k f =
      multinomial4Expect p2 p1 p3 p4 k (fun n2 n1 n3 n4 ↦ f n1 n2 n3 n4) := by
  unfold multinomial4Expect
  have hpad : ∀ (q1 q2 : ℝ) (h : ℕ → ℕ → ℕ → ℕ → ℝ),
      (∑ n1 ∈ Finset.range (k + 1),
        ∑ n2 ∈ Finset.range (k + 1 - n1),
          ∑ n3 ∈ Finset.range (k + 1 - n1 - n2),
            multinomial4Prob q1 q2 p3 p4 k n1 n2 n3 (k - n1 - n2 - n3) *
              h n1 n2 n3 (k - n1 - n2 - n3)) =
      ∑ n1 ∈ Finset.range (k + 1), ∑ n2 ∈ Finset.range (k + 1),
        if n1 + n2 ≤ k then
          ∑ n3 ∈ Finset.range (k + 1 - n1 - n2),
            multinomial4Prob q1 q2 p3 p4 k n1 n2 n3 (k - n1 - n2 - n3) *
              h n1 n2 n3 (k - n1 - n2 - n3)
        else 0 := by
    intro q1 q2 h
    refine Finset.sum_congr rfl fun n1 hn1 ↦ ?_
    have hle1 : n1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
    exact sum_range_sub_eq_ite hle1 _
  rw [hpad p1 p2 f, hpad p2 p1 (fun n2 n1 n3 n4 ↦ f n1 n2 n3 n4), Finset.sum_comm]
  refine Finset.sum_congr rfl fun n2 _ ↦ Finset.sum_congr rfl fun n1 _ ↦ ?_
  by_cases h12 : n1 + n2 ≤ k
  · have h21 : n2 + n1 ≤ k := by omega
    simp only [h12, h21, ↓reduceIte]
    have hsub : k + 1 - n1 - n2 = k + 1 - n2 - n1 := by omega
    have hsub' : k - n1 - n2 = k - n2 - n1 := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun n3 _ ↦ ?_
    rw [hsub']
    unfold multinomial4Prob
    ring
  · have h21 : ¬ (n2 + n1 ≤ k) := by omega
    simp only [h12, h21, ↓reduceIte]

/-- Permutation symmetry swapping `(p_2, n_2)` and `(p_3, n_3)`. -/
theorem multinomial4Expect_swap23 (p1 p2 p3 p4 : ℝ) (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k f =
      multinomial4Expect p1 p3 p2 p4 k (fun n1 n3 n2 n4 ↦ f n1 n2 n3 n4) := by
  unfold multinomial4Expect
  refine Finset.sum_congr rfl fun n1 hn1 ↦ ?_
  have hle1 : n1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
  have hidx1 : k + 1 - n1 = (k - n1) + 1 := by omega
  rw [hidx1]
  have hpad : ∀ (q2 q3 : ℝ) (h : ℕ → ℕ → ℕ → ℕ → ℝ),
      (∑ n2 ∈ Finset.range ((k - n1) + 1),
        ∑ n3 ∈ Finset.range ((k - n1) + 1 - n2),
          multinomial4Prob p1 q2 q3 p4 k n1 n2 n3 (k - n1 - n2 - n3) *
            h n1 n2 n3 (k - n1 - n2 - n3)) =
      ∑ n2 ∈ Finset.range ((k - n1) + 1), ∑ n3 ∈ Finset.range ((k - n1) + 1),
        if n2 + n3 ≤ k - n1 then
          multinomial4Prob p1 q2 q3 p4 k n1 n2 n3 (k - n1 - n2 - n3) *
            h n1 n2 n3 (k - n1 - n2 - n3)
        else 0 := by
    intro q2 q3 h
    refine Finset.sum_congr rfl fun n2 hn2 ↦ ?_
    have hle2 : n2 ≤ k - n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn2)
    exact sum_range_sub_eq_ite hle2 _
  rw [hpad p2 p3 f, hpad p3 p2 (fun n1 n3 n2 n4 ↦ f n1 n2 n3 n4), Finset.sum_comm]
  refine Finset.sum_congr rfl fun n3 _ ↦ Finset.sum_congr rfl fun n2 _ ↦ ?_
  by_cases h23 : n2 + n3 ≤ k - n1
  · have h32 : n3 + n2 ≤ k - n1 := by omega
    simp only [h23, h32, ↓reduceIte]
    have hsub' : k - n1 - n2 - n3 = k - n1 - n3 - n2 := by omega
    rw [hsub']
    unfold multinomial4Prob
    ring
  · have h32 : ¬ (n3 + n2 ≤ k - n1) := by omega
    simp only [h23, h32, ↓reduceIte]

/-- Permutation symmetry swapping `(p_3, n_3)` and `(p_4, n_4)`. -/
theorem multinomial4Expect_swap34 (p1 p2 p3 p4 : ℝ) (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k f =
      multinomial4Expect p1 p2 p4 p3 k (fun n1 n2 n4 n3 ↦ f n1 n2 n3 n4) := by
  unfold multinomial4Expect
  refine Finset.sum_congr rfl fun n1 hn1 ↦ Finset.sum_congr rfl fun n2 hn2 ↦ ?_
  have hle1 : n1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
  have hlt2 : n2 < k + 1 - n1 := Finset.mem_range.mp hn2
  have hle2 : n2 ≤ k - n1 := by omega
  have hidx : k + 1 - n1 - n2 = (k - n1 - n2) + 1 := by omega
  rw [hidx, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n4 hn4 ↦ ?_
  have hle4 : n4 ≤ k - n1 - n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn4)
  have h1 : k - n1 - n2 + 1 - 1 - n4 = k - n1 - n2 - n4 := by omega
  have h2 : k - n1 - n2 - (k - n1 - n2 - n4) = n4 := by omega
  rw [h1, h2]
  unfold multinomial4Prob
  ring

private theorem marginal_n1 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) (g : ℕ → ℝ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 _ _ _ ↦ g n1) =
      ∑ n1 ∈ Finset.range (k + 1), g n1 * binomialWeight k n1 p1 := by
  rw [collapse_n2_n3 p1 p2 p3 p4 k g]
  have hp' : p2 + p3 + p4 = 1 - p1 := by linarith
  rw [hp']
  refine Finset.sum_congr rfl fun n1 _ ↦ ?_
  rw [binomialWeight_def]
  ring

/-- First moment `⟨n_1⟩ = k p_1` (`main_v3_arXiv.tex`, Eq. (A7)). -/
theorem multinomial4Expect_n1 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 _ _ _ ↦ (n1 : ℝ)) = (k : ℝ) * p1 := by
  rw [marginal_n1 hp k (fun n1 ↦ (n1 : ℝ)), sum_mul_binomialWeight]

/-- First moment `⟨n_2⟩ = k p_2` (`main_v3_arXiv.tex`, Eq. (A7)). -/
theorem multinomial4Expect_n2 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ n2 _ _ ↦ (n2 : ℝ)) = (k : ℝ) * p2 := by
  have hp' : p2 + p1 + p3 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap12, multinomial4Expect_n1 hp' k]

/-- First moment `⟨n_3⟩ = k p_3` (`main_v3_arXiv.tex`, Eq. (A7)). -/
theorem multinomial4Expect_n3 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ n3 _ ↦ (n3 : ℝ)) = (k : ℝ) * p3 := by
  have hp' : p1 + p3 + p2 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap23, multinomial4Expect_n2 hp' k]

/-- First moment `⟨n_4⟩ = k p_4` (`main_v3_arXiv.tex`, Eq. (A7)). -/
theorem multinomial4Expect_n4 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ _ n4 ↦ (n4 : ℝ)) = (k : ℝ) * p4 := by
  have hp' : p1 + p2 + p4 + p3 = 1 := by linarith
  rw [multinomial4Expect_swap34, multinomial4Expect_n3 hp' k]

/-- Second moment `⟨n_1^2⟩ = k p_1 + k(k - 1) p_1^2` (`main_v3_arXiv.tex`, Eq. (A8)). -/
theorem multinomial4Expect_n1_sq {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 _ _ _ ↦ (n1 : ℝ) ^ 2) =
      (k : ℝ) * p1 + (k : ℝ) * ((k : ℝ) - 1) * p1 ^ 2 := by
  rw [marginal_n1 hp k (fun n1 ↦ (n1 : ℝ) ^ 2), sum_sq_mul_binomialWeight]

/-- Second moment `⟨n_2^2⟩ = k p_2 + k(k - 1) p_2^2` (`main_v3_arXiv.tex`, Eq. (A8)). -/
theorem multinomial4Expect_n2_sq {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ n2 _ _ ↦ (n2 : ℝ) ^ 2) =
      (k : ℝ) * p2 + (k : ℝ) * ((k : ℝ) - 1) * p2 ^ 2 := by
  have hp' : p2 + p1 + p3 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap12, multinomial4Expect_n1_sq hp' k]

/-- Second moment `⟨n_3^2⟩ = k p_3 + k(k - 1) p_3^2` (`main_v3_arXiv.tex`, Eq. (A8)). -/
theorem multinomial4Expect_n3_sq {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ n3 _ ↦ (n3 : ℝ) ^ 2) =
      (k : ℝ) * p3 + (k : ℝ) * ((k : ℝ) - 1) * p3 ^ 2 := by
  have hp' : p1 + p3 + p2 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap23, multinomial4Expect_n2_sq hp' k]

/-- Second moment `⟨n_4^2⟩ = k p_4 + k(k - 1) p_4^2` (`main_v3_arXiv.tex`, Eq. (A8)). -/
theorem multinomial4Expect_n4_sq {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ _ n4 ↦ (n4 : ℝ) ^ 2) =
      (k : ℝ) * p4 + (k : ℝ) * ((k : ℝ) - 1) * p4 ^ 2 := by
  have hp' : p1 + p2 + p4 + p3 = 1 := by linarith
  rw [multinomial4Expect_swap34, multinomial4Expect_n3_sq hp' k]

private theorem expect_n3_add_n4_sq {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ n3 n4 ↦ ((n3 : ℝ) + (n4 : ℝ)) ^ 2) =
      (k : ℝ) * (p3 + p4) + (k : ℝ) * ((k : ℝ) - 1) * (p3 + p4) ^ 2 := by
  have hp0 : p1 + p2 + (p3 + p4) + 0 = 1 := by linarith
  rw [← multinomial4Expect_n3_sq hp0 k]
  unfold multinomial4Expect multinomial4Prob
  refine Finset.sum_congr rfl fun n1 hn1 ↦ Finset.sum_congr rfl fun n2 hn2 ↦ ?_
  have hle1 : n1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
  have hlt2 : n2 < k + 1 - n1 := Finset.mem_range.mp hn2
  have hle2 : n2 ≤ k - n1 := by omega
  have hidx : k + 1 - n1 - n2 = (k - n1 - n2) + 1 := by omega
  rw [hidx]
  conv_rhs => rw [Finset.sum_range_succ]
  have hzero :
      (∑ x ∈ Finset.range (k - n1 - n2),
        (Nat.factorial k : ℝ) /
          ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
           (Nat.factorial x : ℝ) * (Nat.factorial (k - n1 - n2 - x) : ℝ)) *
          p1 ^ n1 * p2 ^ n2 * (p3 + p4) ^ x * (0 : ℝ) ^ (k - n1 - n2 - x) * (x : ℝ) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hlt : x < k - n1 - n2 := Finset.mem_range.mp hx
    have hne : k - n1 - n2 - x ≠ 0 := by omega
    rw [zero_pow hne]
    ring
  rw [hzero, zero_add]
  have hself : k - n1 - n2 - (k - n1 - n2) = 0 := Nat.sub_self _
  rw [hself, pow_zero, mul_one]
  have hf : (Nat.factorial (k - n1 - n2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ n3 ∈ Finset.range ((k - n1 - n2) + 1),
      (Nat.factorial k : ℝ) /
        ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
         (Nat.factorial n3 : ℝ) * (Nat.factorial (k - n1 - n2 - n3) : ℝ)) *
        p1 ^ n1 * p2 ^ n2 * p3 ^ n3 * p4 ^ (k - n1 - n2 - n3) *
        ((n3 : ℝ) + ((k - n1 - n2 - n3 : ℕ) : ℝ)) ^ 2 =
      ((Nat.factorial k : ℝ) /
        ((Nat.factorial n1 : ℝ) * (Nat.factorial n2 : ℝ) *
         (Nat.factorial (k - n1 - n2) : ℝ)) *
        p1 ^ n1 * p2 ^ n2 * ((k - n1 - n2 : ℕ) : ℝ) ^ 2) *
      ((Nat.factorial (k - n1 - n2) : ℝ) /
        ((Nat.factorial n3 : ℝ) * (Nat.factorial ((k - n1 - n2) - n3) : ℝ)) *
        p3 ^ n3 * p4 ^ ((k - n1 - n2) - n3)) := by
    intro n3 hn3
    have hle3 : n3 ≤ k - n1 - n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn3)
    have hsub : k - n1 - n2 - n3 = (k - n1 - n2) - n3 := by omega
    have hcast : (n3 : ℝ) + ((k - n1 - n2 - n3 : ℕ) : ℝ) = ((k - n1 - n2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hle3
    rw [hcast, hsub]
    field_simp [hf]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, trinomial_inner_sum]
  ring

/-- Mixed moment `⟨n_3 n_4⟩ = k(k - 1) p_3 p_4` (`main_v3_arXiv.tex`, Eq. (A9)). -/
theorem multinomial4Expect_n3_n4 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ _ n3 n4 ↦ (n3 : ℝ) * (n4 : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * p3 * p4 := by
  have hsq := expect_n3_add_n4_sq hp k
  have hexp :
      (fun _ _ n3 n4 : ℕ ↦ ((n3 : ℝ) + (n4 : ℝ)) ^ 2) =
      fun _ _ n3 n4 : ℕ ↦ ((n3 : ℝ) ^ 2 + (n4 : ℝ) ^ 2) + 2 * ((n3 : ℝ) * (n4 : ℝ)) := by
    funext _ _ _ _; ring
  rw [hexp, multinomial4Expect_add, multinomial4Expect_add, multinomial4Expect_const_mul,
    multinomial4Expect_n3_sq hp k, multinomial4Expect_n4_sq hp k] at hsq
  linarith [show (k : ℝ) * (p3 + p4) + (k : ℝ) * ((k : ℝ) - 1) * (p3 + p4) ^ 2 =
    ((k : ℝ) * p3 + (k : ℝ) * ((k : ℝ) - 1) * p3 ^ 2) +
    ((k : ℝ) * p4 + (k : ℝ) * ((k : ℝ) - 1) * p4 ^ 2) +
    2 * ((k : ℝ) * ((k : ℝ) - 1) * p3 * p4) by ring]

/-- Mixed moment `⟨n_2 n_4⟩ = k(k - 1) p_2 p_4` (`main_v3_arXiv.tex`, Eq. (A9)). -/
theorem multinomial4Expect_n2_n4 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ n2 _ n4 ↦ (n2 : ℝ) * (n4 : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * p2 * p4 := by
  have hp' : p1 + p3 + p2 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap23, multinomial4Expect_n3_n4 hp' k]

/-- Mixed moment `⟨n_1 n_4⟩ = k(k - 1) p_1 p_4` (`main_v3_arXiv.tex`, Eq. (A9)). -/
theorem multinomial4Expect_n1_n4 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 _ _ n4 ↦ (n1 : ℝ) * (n4 : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * p1 * p4 := by
  have hp' : p2 + p1 + p3 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap12, multinomial4Expect_n2_n4 hp' k]

/-- Mixed moment `⟨n_1 n_3⟩ = k(k - 1) p_1 p_3` (`main_v3_arXiv.tex`, Eq. (A9)). -/
theorem multinomial4Expect_n1_n3 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 _ n3 _ ↦ (n1 : ℝ) * (n3 : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * p1 * p3 := by
  have hp' : p1 + p2 + p4 + p3 = 1 := by linarith
  rw [multinomial4Expect_swap34, multinomial4Expect_n1_n4 hp' k]

/-- Mixed moment `⟨n_1 n_2⟩ = k(k - 1) p_1 p_2` (`main_v3_arXiv.tex`, Eq. (A9)). -/
theorem multinomial4Expect_n1_n2 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun n1 n2 _ _ ↦ (n1 : ℝ) * (n2 : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * p1 * p2 := by
  have hp' : p1 + p3 + p2 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap23, multinomial4Expect_n1_n3 hp' k]

/-- Mixed moment `⟨n_2 n_3⟩ = k(k - 1) p_2 p_3` (`main_v3_arXiv.tex`, Eq. (A9)). -/
theorem multinomial4Expect_n2_n3 {p1 p2 p3 p4 : ℝ} (hp : p1 + p2 + p3 + p4 = 1) (k : ℕ) :
    multinomial4Expect p1 p2 p3 p4 k (fun _ n2 n3 _ ↦ (n2 : ℝ) * (n3 : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * p2 * p3 := by
  have hp' : p2 + p1 + p3 + p4 = 1 := by linarith
  rw [multinomial4Expect_swap12, multinomial4Expect_n1_n3 hp' k]

end MultinomialMoments

end Papers.arxiv_2606_05062
