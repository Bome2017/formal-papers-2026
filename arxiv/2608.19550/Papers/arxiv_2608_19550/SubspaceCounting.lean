module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.RandomAccessModel

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Binomial-Ratio Sum Identities, Side-Minimization, and 3D Inclusion-Exclusion

This module establishes the closed form for the binomial-ratio sum $T_n(m)$, the symmetric
three-variable side-minimization inequality for $\phi_{3a+3}(t)$ (Appendix A), and the
plane-line-point inclusion-exclusion formula for $\beta_P(\mathscr{G}, s)$ in $\mathrm{PG}(3, q)$
for Van de Voorde and Zullo (`arXiv:2608.19550v1`), under standard Lean axioms.

## Main declarations

- **Telescoping binomial-ratio sum and symmetric side-minimization**:
  - `Papers.arxiv_2608_19550.binomialRatioSum`,
    `Papers.arxiv_2608_19550.binomialRatioSum_eq`,
    `Papers.arxiv_2608_19550.binomialRatioSum_eq_of_le`: closed form of
    $T(m) = \sum_{s=3}^{n-1} \binom{m}{s} / \binom{n-1}{s}$.
  - `Papers.arxiv_2608_19550.sidePhi`, `Papers.arxiv_2608_19550.three_mul_sidePhi_le`,
    `Papers.arxiv_2608_19550.three_mul_sidePhi_lt_iff`: side weight $\phi_n(t)$ and strict
    three-variable minimization at $a_1 = a_2 = a_3 = a$ (Appendix A).
- **Inclusion-exclusion in $\mathrm{PG}(3, q)$**:
  - `Papers.arxiv_2608_19550.multisetSubspaceCount`,
    `Papers.arxiv_2608_19550.betaCount_eq_plane_line_point_altSum`,
    `Papers.arxiv_2608_19550.sum_betaCount_div_choose_eq_plane_line_point`: plane-line-point
    inclusion-exclusion identities in 4-dimensional vector spaces over finite fields.

## Source correspondence

- `arxivversion19Aug.tex` (`arXiv:2608.19550v1`), Section 4.1
  (,  algebraic ingredients) and Appendix A.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Telescoping Binomial-Ratio Sum and Symmetric Side-Minimization -/

/-- The binomial-ratio sum $T(m) := \sum_{s=3}^{n-1} \binom{m}{s} / \binom{n-1}{s}$. -/
noncomputable def binomialRatioSum (n m : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 3 (n - 1), (m.choose s : ℝ) / ((n - 1).choose s : ℝ)

/-- Explicit unfolding of `binomialRatioSum`. -/
theorem binomialRatioSum_def (n m : ℕ) :
    binomialRatioSum n m =
      ∑ s ∈ Finset.Icc 3 (n - 1), (m.choose s : ℝ) / ((n - 1).choose s : ℝ) := by
  rfl

/-- `binomialRatioSum n m` vanishes whenever $m \le 2$. -/
@[simp, grind =]
theorem binomialRatioSum_eq_zero_of_le_two {n m : ℕ} (hm : m ≤ 2) :
    binomialRatioSum n m = 0 := by
  rw [binomialRatioSum_def]
  exact Finset.sum_eq_zero fun s hs ↦ by
    rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_Icc] at hs; omega : m < s), Nat.cast_zero,
      zero_div]

/-- **Telescoping closed form of `binomialRatioSum`** (`lem:UT`): for $4 \le n$ and
$2 \le m \le n - 1$,
$T(m) = \frac{m (m - 1) (m - 2)}{(n - 1)(n - 2)(n - m)}$. -/
theorem binomialRatioSum_eq {n m : ℕ} (hn : 4 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n - 1) :
    binomialRatioSum n m =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - (m : ℝ))) := by
  rw [binomialRatioSum_def]
  rcases eq_or_lt_of_le hm2 with hmeq | hm3
  · subst hmeq
    have hzero : (∑ s ∈ Finset.Icc 3 (n - 1), ((2 : ℕ).choose s : ℝ) / ((n - 1).choose s : ℝ)) =
        0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_Icc] at hs; omega : 2 < s), Nat.cast_zero,
        zero_div]
    rw [hzero]; simp
  · let N := n - 1
    have hmN : m ≤ N := hmn
    have hsplit : (∑ s ∈ Finset.Icc 3 N, (m.choose s : ℝ) / (N.choose s : ℝ)) =
        ∑ s ∈ Finset.Icc 3 m, (m.choose s : ℝ) / (N.choose s : ℝ) := by
      have hsub : Finset.Icc 3 m ⊆ Finset.Icc 3 N := Finset.Icc_subset_Icc_right hmN
      rw [← Finset.sum_sdiff hsub]
      have hdiff_zero : (∑ s ∈ Finset.Icc 3 N \ Finset.Icc 3 m,
          (m.choose s : ℝ) / (N.choose s : ℝ)) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hs
          rw [Nat.choose_eq_zero_of_lt (by omega : m < s), Nat.cast_zero, zero_div]
      rw [hdiff_zero, zero_add]
    rw [hsplit]
    let u : ℕ → ℝ := fun s ↦ ((N + 1 - s : ℕ) : ℝ) * (m.choose s : ℝ) / (N.choose s : ℝ)
    have hstep : ∀ s ∈ Finset.Icc 3 m,
        ((N + 1 - m : ℕ) : ℝ) * ((m.choose s : ℝ) / (N.choose s : ℝ)) = u s - u (s + 1) := by
      intro s hs; rw [Finset.mem_Icc] at hs
      rcases eq_or_lt_of_le hs.2 with hseq | hsm
      · rw [hseq]
        have hms1 : m.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
        dsimp only [u]; rw [hms1, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_div_assoc]
      · have hcN : ((N - s : ℕ) : ℝ) * (N.choose s : ℝ) =
            ((s + 1 : ℕ) : ℝ) * (N.choose (s + 1) : ℝ) := by
          have h1 : N.choose (s + 1) * (s + 1) = N.choose s * (N - s) :=
            Nat.choose_succ_right_eq N s
          have h2 : (N.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
              (N.choose s : ℝ) * ((N - s : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hcm : ((m - s : ℕ) : ℝ) * (m.choose s : ℝ) =
            ((s + 1 : ℕ) : ℝ) * (m.choose (s + 1) : ℝ) := by
          have h1 : m.choose (s + 1) * (s + 1) = m.choose s * (m - s) :=
            Nat.choose_succ_right_eq m s
          have h2 : (m.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
              (m.choose s : ℝ) * ((m - s : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hNs_ne : (N.choose s : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hNs1_ne : (N.choose (s + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hratio_u : u (s + 1) = ((m - s : ℕ) : ℝ) * (m.choose s : ℝ) / (N.choose s : ℝ) := by
          dsimp only [u]
          rw [show N + 1 - (s + 1) = N - s by omega, div_eq_div_iff hNs1_ne hNs_ne]
          calc ((N - s : ℕ) : ℝ) * (m.choose (s + 1) : ℝ) * (N.choose s : ℝ)
              = (((N - s : ℕ) : ℝ) * (N.choose s : ℝ)) * (m.choose (s + 1) : ℝ) := by ring
            _ = (((s + 1 : ℕ) : ℝ) * (m.choose (s + 1) : ℝ)) * (N.choose (s + 1) : ℝ) := by
                rw [hcN]; ring
            _ = ((m - s : ℕ) : ℝ) * (m.choose s : ℝ) * (N.choose (s + 1) : ℝ) := by rw [← hcm]
        rw [hratio_u]; dsimp only [u]; rw [← sub_div, ← sub_mul, mul_div_assoc]; congr 2
        rw [Nat.cast_sub (by omega : s ≤ N + 1), Nat.cast_sub (by omega : s ≤ m),
          Nat.cast_sub (by omega : m ≤ N + 1)]; ring
    have htel : (∑ s ∈ Finset.Icc 3 m, (u s - u (s + 1))) = u 3 - u (m + 1) := by
      have hsub : ∀ k : ℕ, (∑ s ∈ Finset.Icc 3 (3 + k), (u s - u (s + 1))) =
          u 3 - u (3 + k + 1) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 3 + (k + 1) = (3 + k) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : 3 ≤ (3 + k) + 1), ih]
          ring
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 3 + k := ⟨m - 3, by omega⟩
      exact hsub k
    have hu_m1 : u (m + 1) = 0 := by simp [u]
    have hsum_u : ((N + 1 - m : ℕ) : ℝ) *
        (∑ s ∈ Finset.Icc 3 m, (m.choose s : ℝ) / (N.choose s : ℝ)) = u 3 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hstep, htel, hu_m1, sub_zero]
    have hchoose3 : ∀ k : ℕ, 2 ≤ k →
        (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := fun k hk2 ↦ by
      have hdesc : (k.descFactorial 3 : ℝ) = 6 * (k.choose 3 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k 3
      have hexp : (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk2]; push_cast; ring
      linarith
    have hN_cast : (N : ℝ) = (n : ℝ) - 1 := by
      dsimp only [N]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rfl
    have hN2_cast : ((N - 2 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      dsimp only [N]; rw [show n - 1 - 2 = n - 3 by omega, Nat.cast_sub (by omega : 3 ≤ n)]
      push_cast; rfl
    have hNm_cast : ((N + 1 - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      dsimp only [N]; rw [show n - 1 + 1 - m = n - m by omega, Nat.cast_sub (by omega : m ≤ n)]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    have hn3_ne : (n : ℝ) - 3 ≠ 0 := by
      have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
      linarith
    have hnm_ne : (n : ℝ) - (m : ℝ) ≠ 0 := by
      have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
      linarith
    have hu3 : u 3 = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      dsimp only [u]
      rw [show N + 1 - 3 = N - 2 by omega, hchoose3 m (by omega), hchoose3 N (by omega),
        hN_cast, hN2_cast]
      have h12 : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
      have h13 : (n : ℝ) - 1 - 2 = (n : ℝ) - 3 := by ring
      rw [h12, h13]
      field_simp [hn1_ne, hn2_ne, hn3_ne]
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hn1_ne hn2_ne) hnm_ne)]
    calc (∑ s ∈ Finset.Icc 3 m, (m.choose s : ℝ) / (N.choose s : ℝ)) *
          (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - (m : ℝ)))
        = (((N + 1 - m : ℕ) : ℝ) * ∑ s ∈ Finset.Icc 3 m, (m.choose s : ℝ) / (N.choose s : ℝ)) *
            (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by rw [hNm_cast]; ring
      _ = u 3 * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by rw [hsum_u]
      _ = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
          rw [hu3, div_mul_cancel₀ _ (mul_ne_zero hn1_ne hn2_ne)]

/-- Uniform closed form of `binomialRatioSum n m` for all $0 \le m \le n - 1$ when $n \ge 4$. -/
theorem binomialRatioSum_eq_of_le {n m : ℕ} (hn : 4 ≤ n) (hmn : m ≤ n - 1) :
    binomialRatioSum n m =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - (m : ℝ))) := by
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · exact binomialRatioSum_eq hn hm hmn

/-- The auxiliary side-weight function
$\phi_n(t) := T_n(t + 2) - 2 \binom{t+1}{2} / \binom{n-1}{2}$. -/
noncomputable def sidePhi (n t : ℕ) : ℝ :=
  binomialRatioSum n (t + 2) - 2 * ((t + 1).choose 2 : ℝ) / ((n - 1).choose 2 : ℝ)

/-- Explicit unfolding of `sidePhi`. -/
theorem sidePhi_def (n t : ℕ) :
    sidePhi n t =
      binomialRatioSum n (t + 2) - 2 * ((t + 1).choose 2 : ℝ) / ((n - 1).choose 2 : ℝ) := by
  rfl

/-- Rational closed form of `sidePhi (3 * a + 3) t` for $t \le 3 a$:
$\phi_{3a+3}(t) = \frac{3 t (t + 1) (t - 2a)}{(3a + 2)(3a + 1)(3a + 1 - t)}$. -/
theorem sidePhi_eq_ratFunc {a t : ℕ} (ht : t ≤ 3 * a) :
    sidePhi (3 * a + 3) t =
      3 * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) - 2 * (a : ℝ)) /
        ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 1 - (t : ℝ))) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have ht0 : t = 0 := by omega
    subst ht0
    rw [sidePhi_def, binomialRatioSum_eq_zero_of_le_two (by decide)]
    simp
  · rw [sidePhi_def,
      binomialRatioSum_eq (by omega : 4 ≤ 3 * a + 3) (by omega : 2 ≤ t + 2) (by omega)]
    have hch2 : ∀ k : ℕ, 1 ≤ k → (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := fun k hk ↦ by
      have hdesc : (k.descFactorial 2 : ℝ) = 2 * (k.choose 2 : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k 2
      have hexp : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
        rw [Nat.cast_sub hk]; push_cast; ring
      linarith
    rw [hch2 (t + 1) (by omega), show (3 * a + 3) - 1 = 3 * a + 2 by omega,
      hch2 (3 * a + 2) (by omega)]
    push_cast
    have hd1 : (3 * (a : ℝ) + 2) ≠ 0 := by positivity
    have hd2 : (3 * (a : ℝ) + 1) ≠ 0 := by positivity
    have hd3 : (3 * (a : ℝ) + 1 - (t : ℝ)) ≠ 0 := by
      have : (t : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast ht
      linarith
    have heq1 : ((3 * (a : ℝ) + 3) - 1) = 3 * (a : ℝ) + 2 := by ring
    have heq2 : ((3 * (a : ℝ) + 3) - 2) = 3 * (a : ℝ) + 1 := by ring
    have heq3 : ((3 * (a : ℝ) + 3) - ((t : ℝ) + 2)) = 3 * (a : ℝ) + 1 - (t : ℝ) := by ring
    have heq4 : ((t : ℝ) + 2 - 1) = (t : ℝ) + 1 := by ring
    have heq5 : ((t : ℝ) + 2 - 2) = (t : ℝ) := by ring
    have heq6 : ((t : ℝ) + 1 - 1) = (t : ℝ) := by ring
    have heq7 : (3 * (a : ℝ) + 2 - 1) = 3 * (a : ℝ) + 1 := by ring
    rw [heq1, heq2, heq3, heq4, heq5, heq6, heq7]
    have h1 : ((t : ℝ) + 2) * ((t : ℝ) + 1) * (t : ℝ) /
        ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 1 - (t : ℝ))) -
        2 * (((t : ℝ) + 1) * (t : ℝ) / 2) / ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) / 2) =
        3 * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) - 2 * (a : ℝ)) /
          ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 1 - (t : ℝ))) := by
      field_simp [hd1, hd2, hd3]; ring
    exact h1

private lemma sideG_poly_id (a u v : ℝ) :
    ((a - u) * (a - u + 1) * (a - u - 2 * a) *
        ((2 * a + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) +
      (a - v) * (a - v + 1) * (a - v - 2 * a) *
        ((2 * a + 1) * (2 * a + u + 1) * (2 * a + 1 - u - v)) +
      (a + u + v) * (a + u + v + 1) * (a + u + v - 2 * a) *
        ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1)) -
      3 * (a * (a + 1) * (a - 2 * a)) *
        ((2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v))) =
      2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1) * (u ^ 2 + u * v + v ^ 2) +
        3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
        2 * (2 * a + 1) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 +
        2 * (2 * a + 1) * (u ^ 2 + u * v + v ^ 2) * (u * v * (u + v)) := by
  ring

private lemma sideG_sum_sub_three_ident {a u v : ℝ} (hd0 : 2 * a + 1 ≠ 0)
    (hd1 : 2 * a + u + 1 ≠ 0) (hd2 : 2 * a + v + 1 ≠ 0) (hd3 : 2 * a + 1 - u - v ≠ 0) :
    let g : ℝ → ℝ := fun t ↦ t * (t + 1) * (t - 2 * a) / (3 * a + 1 - t)
    g (a - u) + g (a - v) + g (a + u + v) - 3 * g a =
      (2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1) * (u ^ 2 + u * v + v ^ 2) +
        3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
        2 * (2 * a + 1) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 +
        2 * (2 * a + 1) * (u ^ 2 + u * v + v ^ 2) * (u * v * (u + v))) /
        ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) := by
  intro g
  have hden_ne : (2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hd3
  rw [eq_div_iff hden_ne]
  dsimp only [g]
  rw [show 3 * a + 1 - (a - u) = 2 * a + u + 1 by ring,
    show 3 * a + 1 - (a - v) = 2 * a + v + 1 by ring,
    show 3 * a + 1 - (a + u + v) = 2 * a + 1 - u - v by ring,
    show 3 * a + 1 - a = 2 * a + 1 by ring]
  have hmul_div : ∀ x y z : ℝ, y ≠ 0 → x / y * (y * z) = x * z := fun x y z hy ↦ by
    rw [← mul_assoc, div_mul_cancel₀ _ hy]
  have ht1 : (a - u) * (a - u + 1) * (a - u - 2 * a) / (2 * a + u + 1) *
      ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) =
      (a - u) * (a - u + 1) * (a - u - 2 * a) *
        ((2 * a + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) := by
    rw [show (2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v) =
        (2 * a + u + 1) * ((2 * a + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) by ring]
    exact hmul_div _ _ _ hd1
  have ht2 : (a - v) * (a - v + 1) * (a - v - 2 * a) / (2 * a + v + 1) *
      ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) =
      (a - v) * (a - v + 1) * (a - v - 2 * a) *
        ((2 * a + 1) * (2 * a + u + 1) * (2 * a + 1 - u - v)) := by
    rw [show (2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v) =
        (2 * a + v + 1) * ((2 * a + 1) * (2 * a + u + 1) * (2 * a + 1 - u - v)) by ring]
    exact hmul_div _ _ _ hd2
  have ht3 : (a + u + v) * (a + u + v + 1) * (a + u + v - 2 * a) / (2 * a + 1 - u - v) *
      ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) =
      (a + u + v) * (a + u + v + 1) * (a + u + v - 2 * a) *
        ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1)) := by
    rw [show (2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v) =
        (2 * a + 1 - u - v) * ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1)) by ring]
    exact hmul_div _ _ _ hd3
  have ht0 : 3 * (a * (a + 1) * (a - 2 * a) / (2 * a + 1)) *
      ((2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) =
      3 * (a * (a + 1) * (a - 2 * a)) *
        ((2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) := by
    rw [show (2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v) =
        (2 * a + 1) * ((2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)) by ring,
      mul_assoc 3, hmul_div _ _ _ hd0, ← mul_assoc]
  rw [sub_mul, add_mul, add_mul, ht1, ht2, ht3, ht0]
  exact sideG_poly_id a u v

private lemma sideG_poly_nonneg_neg_v {a u v : ℝ} (ha : 0 ≤ a) (hua : u ≤ a) (_hvu : v ≤ u)
    (huv0 : 0 ≤ u + v) (hv_neg : v < 0) :
    0 < 2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1) * (u ^ 2 + u * v + v ^ 2) +
      3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
      2 * (2 * a + 1) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 +
      2 * (2 * a + 1) * (u ^ 2 + u * v + v ^ 2) * (u * v * (u + v)) := by
  let w : ℝ := -v
  let X : ℝ := u ^ 2 + u * v + v ^ 2
  let C : ℝ := 2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1)
  let B : ℝ := 3 * (a + 1) * (3 * a + 1) * (3 * a + 2)
  let Yt : ℝ := u * w * (u - w)
  have hw_pos : 0 < w := by dsimp only [w]; linarith
  have hwu : w ≤ u := by dsimp only [w]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hw_pos hwu
  have hX_sq : X = (v + u / 2) ^ 2 + 3 * u ^ 2 / 4 := by dsimp only [X]; ring
  have hX_pos : 0 < X := by rw [hX_sq]; positivity
  have hX_lb : 3 * u ^ 2 / 4 ≤ X := by rw [hX_sq]; linarith [sq_nonneg (v + u / 2)]
  have hYt_bound : Yt ≤ u * X / 3 := by
    have hdiff : u * X - 3 * Yt = u * (u - 2 * w) ^ 2 := by dsimp only [X, Yt, w]; ring
    have hnn : 0 ≤ u * (u - 2 * w) ^ 2 := by positivity
    linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hcoef_pos : 0 < 2 * (2 * a + 1) * (2 * a + 1 - u / 3) :=
    mul_pos (by positivity) (by linarith)
  have hbracket_pos : 0 < C - B * u / 3 + 2 * (2 * a + 1) * (2 * a + 1 - u / 3) * X := by
    have hmono : C - B * u / 3 +
        2 * (2 * a + 1) * (2 * a + 1 - u / 3) * (3 * u ^ 2 / 4) ≤
        C - B * u / 3 + 2 * (2 * a + 1) * (2 * a + 1 - u / 3) * X := by
      linarith [mul_le_mul_of_nonneg_left hX_lb hcoef_pos.le]
    have hid : C - B * u / 3 +
        2 * (2 * a + 1) * (2 * a + 1 - u / 3) * (3 * u ^ 2 / 4) =
        ((4 * a - u + 2) / 2) *
          (9 * a ^ 2 + 9 * a + 2 + (2 * a + 1) * ((a - u) ^ 2 + (a - u))) := by
      dsimp only [C, B]; ring
    rw [hid] at hmono
    have hau : 0 ≤ a - u := by linarith
    exact lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hmono
  have h1 : B * Yt ≤ B * (u * X / 3) := mul_le_mul_of_nonneg_left hYt_bound hB_pos.le
  have h2 : 2 * (2 * a + 1) * X * Yt ≤ 2 * (2 * a + 1) * X * (u * X / 3) :=
    mul_le_mul_of_nonneg_left hYt_bound (by positivity)
  have hmul_pos : 0 < X * (C - B * u / 3 + 2 * (2 * a + 1) * (2 * a + 1 - u / 3) * X) :=
    mul_pos hX_pos hbracket_pos
  have hid2 : C * X + B * (u * v * (u + v)) + 2 * (2 * a + 1) ^ 2 * X ^ 2 +
      2 * (2 * a + 1) * X * (u * v * (u + v)) =
      C * X - B * Yt + 2 * (2 * a + 1) ^ 2 * X ^ 2 - 2 * (2 * a + 1) * X * Yt := by
    dsimp only [Yt, w]; ring
  have hid3 : X * (C - B * u / 3 + 2 * (2 * a + 1) * (2 * a + 1 - u / 3) * X) =
      C * X - B * (u * X / 3) + 2 * (2 * a + 1) ^ 2 * X ^ 2 -
        2 * (2 * a + 1) * X * (u * X / 3) := by
    ring
  dsimp only [X, C, B] at hid2 hid3 h1 h2 hmul_pos ⊢
  linarith

private lemma sideG_poly_nonneg_nonneg_v {a u v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ 2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1) * (u ^ 2 + u * v + v ^ 2) +
      3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
      2 * (2 * a + 1) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 +
      2 * (2 * a + 1) * (u ^ 2 + u * v + v ^ 2) * (u * v * (u + v)) := by
  have hu : 0 ≤ u := hv.trans hvu
  positivity

private lemma sideG_poly_eq_zero_of_nonneg_v {a u v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hvu : v ≤ u)
    (h0 : 2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1) * (u ^ 2 + u * v + v ^ 2) +
      3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
      2 * (2 * a + 1) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 +
      2 * (2 * a + 1) * (u ^ 2 + u * v + v ^ 2) * (u * v * (u + v)) = 0) :
    u = 0 ∧ v = 0 := by
  have hu : 0 ≤ u := hv.trans hvu
  let X : ℝ := u ^ 2 + u * v + v ^ 2
  let C : ℝ := 2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hrest : 0 ≤ 3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
      2 * (2 * a + 1) ^ 2 * X ^ 2 + 2 * (2 * a + 1) * X * (u * v * (u + v)) := by
    dsimp only [X]; positivity
  have hCX0 : C * X ≤ 0 := by dsimp only [X, C] at hrest ⊢; linarith
  have hX_sq : X = (v + u / 2) ^ 2 + 3 * u ^ 2 / 4 := by dsimp only [X]; ring
  have hX0 : X = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hCX0 hC_pos) (by rw [hX_sq]; positivity)
  rw [hX_sq] at hX0
  have hu0 : u = 0 := by nlinarith [sq_nonneg (v + u / 2), sq_nonneg u]
  exact ⟨hu0, le_antisymm (hu0 ▸ hvu) hv⟩

private lemma sideG_sum_sub_three_nonneg_and_pos {a : ℝ} (ha : 0 ≤ a) {x₁ x₂ x₃ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hsum : x₁ + x₂ + x₃ = 3 * a) :
    let g : ℝ → ℝ := fun t ↦ t * (t + 1) * (t - 2 * a) / (3 * a + 1 - t)
    0 ≤ g x₁ + g x₂ + g x₃ - 3 * g a ∧
      (x₁ = a ∧ x₂ = a ∧ x₃ = a ↔ g x₁ + g x₂ + g x₃ - 3 * g a = 0) := by
  intro g
  suffices hord : ∀ b₁ b₂ b₃ : ℝ, 0 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ b₃ → b₁ + b₂ + b₃ = 3 * a →
      0 ≤ g b₁ + g b₂ + g b₃ - 3 * g a ∧
        (b₁ = a ∧ b₂ = a ∧ b₃ = a ↔ g b₁ + g b₂ + g b₃ - 3 * g a = 0) by
    rcases le_total x₁ x₂ with h12 | h21
    · rcases le_total x₂ x₃ with h23 | h32
      · exact hord x₁ x₂ x₃ hx₁ h12 h23 hsum
      · rcases le_total x₁ x₃ with h13 | h31
        · obtain ⟨hge, hiff⟩ := hord x₁ x₃ x₂ hx₁ h13 h32 (by linarith)
          exact ⟨by linarith, by rw [show g x₁ + g x₂ + g x₃ - 3 * g a =
            g x₁ + g x₃ + g x₂ - 3 * g a by ring, ← hiff]; tauto⟩
        · obtain ⟨hge, hiff⟩ := hord x₃ x₁ x₂ hx₃ h31 h12 (by linarith)
          exact ⟨by linarith, by rw [show g x₁ + g x₂ + g x₃ - 3 * g a =
            g x₃ + g x₁ + g x₂ - 3 * g a by ring, ← hiff]; tauto⟩
    · rcases le_total x₁ x₃ with h13 | h31
      · obtain ⟨hge, hiff⟩ := hord x₂ x₁ x₃ hx₂ h21 h13 (by linarith)
        exact ⟨by linarith, by rw [show g x₁ + g x₂ + g x₃ - 3 * g a =
          g x₂ + g x₁ + g x₃ - 3 * g a by ring, ← hiff]; tauto⟩
      · rcases le_total x₂ x₃ with h23 | h32
        · obtain ⟨hge, hiff⟩ := hord x₂ x₃ x₁ hx₂ h23 h31 (by linarith)
          exact ⟨by linarith, by rw [show g x₁ + g x₂ + g x₃ - 3 * g a =
            g x₂ + g x₃ + g x₁ - 3 * g a by ring, ← hiff]; tauto⟩
        · obtain ⟨hge, hiff⟩ := hord x₃ x₂ x₁ hx₃ h32 h21 (by linarith)
          exact ⟨by linarith, by rw [show g x₁ + g x₂ + g x₃ - 3 * g a =
            g x₃ + g x₂ + g x₁ - 3 * g a by ring, ← hiff]; tauto⟩
  intro b₁ b₂ b₃ hb₁ hb12 hb23 hb_sum
  let u : ℝ := a - b₁
  let v : ℝ := a - b₂
  have hua : u ≤ a := by dsimp only [u]; linarith
  have hvu : v ≤ u := by dsimp only [u, v]; linarith
  have huv_pos : 0 ≤ u + v := by dsimp only [u, v]; linarith
  have huv_le : u + v ≤ 2 * a := by linarith
  have hd0 : 0 < 2 * a + 1 := by linarith
  have hd1 : 0 < 2 * a + u + 1 := by linarith
  have hd2 : 0 < 2 * a + v + 1 := by linarith
  have hd3 : 0 < 2 * a + 1 - u - v := by linarith
  let Pa : ℝ := 2 * (2 * a + 1) * (a ^ 3 + 6 * a ^ 2 + 5 * a + 1) * (u ^ 2 + u * v + v ^ 2) +
    3 * (a + 1) * (3 * a + 1) * (3 * a + 2) * (u * v * (u + v)) +
    2 * (2 * a + 1) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 +
    2 * (2 * a + 1) * (u ^ 2 + u * v + v ^ 2) * (u * v * (u + v))
  let Den : ℝ := (2 * a + 1) * (2 * a + u + 1) * (2 * a + v + 1) * (2 * a + 1 - u - v)
  have hden_pos : 0 < Den := mul_pos (mul_pos (mul_pos hd0 hd1) hd2) hd3
  have hident : g b₁ + g b₂ + g b₃ - 3 * g a = Pa / Den := by
    rw [show b₁ = a - u by dsimp only [u]; ring, show b₂ = a - v by dsimp only [v]; ring,
      show b₃ = a + u + v by dsimp only [u, v]; linarith]
    exact sideG_sum_sub_three_ident hd0.ne' hd1.ne' hd2.ne' hd3.ne'
  have hPa : 0 ≤ Pa ∧ (Pa = 0 ↔ u = 0 ∧ v = 0) := by
    rcases le_or_gt 0 v with hv0 | hv_neg
    · refine ⟨sideG_poly_nonneg_nonneg_v ha hv0 hvu,
        ⟨sideG_poly_eq_zero_of_nonneg_v ha hv0 hvu,
         fun ⟨hu_z, hv_z⟩ ↦ by dsimp only [Pa]; rw [hu_z, hv_z]; ring⟩⟩
    · have hPa_pos : 0 < Pa := sideG_poly_nonneg_neg_v ha hua hvu huv_pos hv_neg
      have hu_pos : 0 < u := by linarith
      exact ⟨hPa_pos.le, ⟨fun h0 ↦ absurd h0 hPa_pos.ne', fun ⟨hu_z, _⟩ ↦ absurd hu_z hu_pos.ne'⟩⟩
  rw [hident]
  refine ⟨div_nonneg hPa.1 hden_pos.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne', hPa.2]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨by dsimp only [u]; linarith, by dsimp only [v]; linarith⟩,
    fun ⟨hu_z, hv_z⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- **Symmetric side-minimization inequality**: for all $a, a_1, a_2, a_3 \in \mathbb{N}$ with
$a_1 + a_2 + a_3 = 3 a$,
$3 \phi_{3a+3}(a) \le \phi_{3a+3}(a_1) + \phi_{3a+3}(a_2) + \phi_{3a+3}(a_3)$. -/
theorem three_mul_sidePhi_le {a a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ = 3 * a) :
    3 * sidePhi (3 * a + 3) a ≤
      sidePhi (3 * a + 3) a₁ + sidePhi (3 * a + 3) a₂ + sidePhi (3 * a + 3) a₃ := by
  rw [sidePhi_eq_ratFunc (by omega), sidePhi_eq_ratFunc (by omega),
    sidePhi_eq_ratFunc (by omega), sidePhi_eq_ratFunc (by omega)]
  let c : ℝ := 3 / ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1))
  let g : ℝ → ℝ := fun t ↦ t * (t + 1) * (t - 2 * (a : ℝ)) / (3 * (a : ℝ) + 1 - t)
  have hrew : ∀ t : ℕ,
      3 * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) - 2 * (a : ℝ)) /
        ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 1 - (t : ℝ))) = c * g t :=
    fun t ↦ by dsimp only [c, g]; rw [div_mul_div_comm]; ring
  rw [hrew a, hrew a₁, hrew a₂, hrew a₃]
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  obtain ⟨hge, _⟩ := sideG_sum_sub_three_nonneg_and_pos (Nat.cast_nonneg a)
    (Nat.cast_nonneg a₁) (Nat.cast_nonneg a₂) (Nat.cast_nonneg a₃) (by exact_mod_cast hsum)
  linarith [mul_nonneg hc_pos.le hge]

/-- **Strictness in the symmetric side-minimization inequality**: for all
$a, a_1, a_2, a_3 \in \mathbb{N}$ with $a_1 + a_2 + a_3 = 3 a$,
$3 \phi_{3a+3}(a) < \phi_{3a+3}(a_1) + \phi_{3a+3}(a_2) + \phi_{3a+3}(a_3)$ if and only if
$\neg (a_1 = a \wedge a_2 = a \wedge a_3 = a)$. -/
theorem three_mul_sidePhi_lt_iff {a a₁ a₂ a₃ : ℕ} (hsum : a₁ + a₂ + a₃ = 3 * a) :
    3 * sidePhi (3 * a + 3) a <
        sidePhi (3 * a + 3) a₁ + sidePhi (3 * a + 3) a₂ + sidePhi (3 * a + 3) a₃ ↔
      ¬ (a₁ = a ∧ a₂ = a ∧ a₃ = a) := by
  rw [lt_iff_le_and_ne, and_iff_right (three_mul_sidePhi_le hsum), ne_comm]
  refine not_congr ?_
  rw [sidePhi_eq_ratFunc (by omega), sidePhi_eq_ratFunc (by omega),
    sidePhi_eq_ratFunc (by omega), sidePhi_eq_ratFunc (by omega)]
  let c : ℝ := 3 / ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1))
  let g : ℝ → ℝ := fun t ↦ t * (t + 1) * (t - 2 * (a : ℝ)) / (3 * (a : ℝ) + 1 - t)
  have hrew : ∀ t : ℕ,
      3 * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) - 2 * (a : ℝ)) /
        ((3 * (a : ℝ) + 2) * (3 * (a : ℝ) + 1) * (3 * (a : ℝ) + 1 - (t : ℝ))) = c * g t :=
    fun t ↦ by dsimp only [c, g]; rw [div_mul_div_comm]; ring
  rw [hrew a, hrew a₁, hrew a₂, hrew a₃]
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  obtain ⟨_, hiff⟩ := sideG_sum_sub_three_nonneg_and_pos (Nat.cast_nonneg a)
    (Nat.cast_nonneg a₁) (Nat.cast_nonneg a₂) (Nat.cast_nonneg a₃) (by exact_mod_cast hsum)
  have heq_iff : c * g a₁ + c * g a₂ + c * g a₃ = 3 * (c * g a) ↔
      g a₁ + g a₂ + g a₃ - 3 * g a = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp (by linarith : c * (g a₁ + g a₂ + g a₃ - 3 * g a) = 0)).resolve_left
      hc_pos.ne', fun h ↦ by linarith [congr_arg (c * ·) h]⟩
  rw [heq_iff, ← hiff]; norm_cast

/-! ### 2. Inclusion-Exclusion for $\beta_P(\mathscr{G}, s)$ in $\mathrm{PG}(3, q)$ -/

/-- Multiplicity-counted number of points of a multiset $\mathscr{G}$ contained in a projective
subspace $W \le \mathbb{P}_F(V)$. -/
noncomputable def multisetSubspaceCount {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (G : Multiset (Projectivization F V)) (W : Projectivization.Subspace F V) : ℕ := by
  classical
  exact (G.filter (· ∈ W)).card

/-- Explicit unfolding of `multisetSubspaceCount`. -/
theorem multisetSubspaceCount_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (G : Multiset (Projectivization F V)) (W : Projectivization.Subspace F V) :
    multisetSubspaceCount G W = by classical exact (G.filter (· ∈ W)).card := by
  rfl

private lemma mem_span_singleton_iff_eq' {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P Q : Projectivization F V) :
    P ∈ Projectivization.Subspace.span ({Q} : Set (Projectivization F V)) ↔ P = Q := by
  induction P using Projectivization.ind with | h v hv =>
  induction Q using Projectivization.ind with | h w hw =>
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv,
    Projectivization.Subspace.submodule_span_singleton, Projectivization.submodule_mk,
    Submodule.mem_span_singleton, Projectivization.mk_eq_mk_iff']

/-- On a singleton projective subspace $\mathrm{span}\{Q\}$, `multisetSubspaceCount` equals the
point multiplicity `G.count Q`. -/
@[simp, grind =]
theorem multisetSubspaceCount_span_singleton {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq (Projectivization F V)] (G : Multiset (Projectivization F V))
    (Q : Projectivization F V) :
    multisetSubspaceCount G (Projectivization.Subspace.span {Q}) = G.count Q := by
  classical
  rw [multisetSubspaceCount_def, Multiset.count_eq_card_filter_eq]
  exact congr_arg Multiset.card (Multiset.filter_congr fun _ _ ↦ by
    rw [mem_span_singleton_iff_eq', eq_comm])

private lemma card_hyperplanes_containing_avoiding_point {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    (hV : Module.finrank F V = 4) {U : Submodule F V} {P : Projectivization F V}
    (hPU : ¬ P.submodule ≤ U)
    [DecidablePred fun H : Submodule F V ↦ Module.finrank F H = 3 ∧ U ≤ H ∧ ¬ P.submodule ≤ H] :
    (Module.finrank F U = 1 →
      (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 3 ∧ U ≤ H ∧ ¬ P.submodule ≤ H)).card = Fintype.card F ^ 2) ∧
    (Module.finrank F U = 2 →
      (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 3 ∧ U ≤ H ∧ ¬ P.submodule ≤ H)).card = Fintype.card F) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hP_dim : Module.finrank F P.submodule = 1 := Projectivization.finrank_submodule P
  have hUP_inf : U ⊓ P.submodule = ⊥ := by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan_le : Submodule.span F {x} ≤ U ⊓ P.submodule :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hdim_x : Module.finrank F ↥(Submodule.span F {x}) = 1 := finrank_span_singleton hx0
    have hpos : 1 ≤ Module.finrank F ↥(U ⊓ P.submodule) :=
      hdim_x ▸ Submodule.finrank_mono hspan_le
    have hleP : Module.finrank F ↥(U ⊓ P.submodule) ≤ 1 :=
      hP_dim ▸ Submodule.finrank_mono inf_le_right
    have heqP : U ⊓ P.submodule = P.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    exact hPU (heqP ▸ inf_le_left)
  have hUP_dim : Module.finrank F ↥(U ⊔ P.submodule) = Module.finrank F U + 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U P.submodule
    rw [hUP_inf, finrank_bot, add_zero, hP_dim] at hmod
    exact hmod
  have hU_lt3 : Module.finrank F U + 1 ≤ 4 := by
    rw [← hUP_dim, ← hV]; exact Submodule.finrank_le _
  have hsplit : ∀ d : ℕ, 1 ≤ d → Module.finrank F U + d = 3 →
      (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 3 ∧ U ≤ H ∧ ¬ P.submodule ≤ H)).card +
      (Finset.univ.filter (fun H : Submodule F V ↦
        (U ⊔ P.submodule) ≤ H ∧ H ≤ (⊤ : Submodule F V) ∧
          Module.finrank F H = Module.finrank F ↥(U ⊔ P.submodule) + (d - 1))).card =
      (Finset.univ.filter (fun H : Submodule F V ↦
        U ≤ H ∧ H ≤ (⊤ : Submodule F V) ∧
          Module.finrank F H = Module.finrank F U + d)).card := by
    intro d hd1 hd
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun H h1 h2 ↦
        (Finset.mem_filter.mp h1).2.2.2 (sup_le_iff.mp (Finset.mem_filter.mp h2).2.1).2)]
    congr 1; ext H
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, le_top, sup_le_iff]
    rw [hUP_dim, hd]
    constructor
    · rintro (⟨h3, hUH, hnP⟩ | ⟨⟨hUH, hPH⟩, hdim⟩)
      · exact ⟨hUH, h3⟩
      · exact ⟨hUH, by omega⟩
    · rintro ⟨hUH, h3⟩
      by_cases hPH : P.submodule ≤ H
      · exact Or.inr ⟨⟨hUH, hPH⟩, by omega⟩
      · exact Or.inl ⟨h3, hUH, hPH⟩
  let q := Fintype.card F
  have hq2_1 : qBinom q 2 1 = q + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have hq3_2 : qBinom q 3 2 = q ^ 2 + q + 1 := by
    rw [show 3 = 2 + 1 from rfl, show 2 = 1 + 1 from rfl, qBinom_succ_succ, qBinom_self, hq2_1]
    ring
  constructor
  · intro hU1
    have hs := hsplit 2 (by omega) (by omega)
    rw [Submodule.card_le_and_le_and_finrank_eq (le_top : U ⊔ P.submodule ≤ ⊤) 1,
      Submodule.card_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) 2,
      finrank_top, hV, hUP_dim, hU1] at hs
    have hq_lhs : qBinom (Fintype.card F) (4 - (1 + 1)) 1 = Fintype.card F + 1 := by
      rw [show 4 - (1 + 1) = 2 by rfl]; exact hq2_1
    have hq_rhs : qBinom (Fintype.card F) (4 - 1) 2 = Fintype.card F ^ 2 + Fintype.card F + 1 := by
      rw [show 4 - 1 = 3 by rfl]; exact hq3_2
    rw [hq_lhs, hq_rhs] at hs; omega
  · intro hU2
    have hs := hsplit 1 (by omega) (by omega)
    rw [Submodule.card_le_and_le_and_finrank_eq (le_top : U ⊔ P.submodule ≤ ⊤) 0,
      Submodule.card_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) 1,
      finrank_top, hV, hUP_dim, hU2] at hs
    have hq_lhs : qBinom (Fintype.card F) (4 - (2 + 1)) 0 = 1 :=
      qBinom_zero_right (Fintype.card F) (4 - (2 + 1))
    have hq_rhs : qBinom (Fintype.card F) (4 - 2) 1 = Fintype.card F + 1 := by
      rw [show 4 - 2 = 2 by rfl]; exact hq2_1
    rw [hq_lhs, hq_rhs] at hs; omega

private lemma finite_projectivization_subspace_of_finite {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Finite (Projectivization.Subspace F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective
    (fun W : Projectivization.Subspace F V ↦ (W.submodule : Set V))
    (SetLike.coe_injective.comp Projectivization.Subspace.submodule.injective)

/-- **Plane-line-point inclusion-exclusion for $\beta_P(\mathscr{G}, s)$ in $\mathrm{PG}(3, q)$**:
in a 4-dimensional vector space $V$ over a finite field $\mathbb{F}_q$, for every point
$P \in \mathbb{P}_{\mathbb{F}_q}(V)$, multiset $\mathscr{G}$, and $s \ge 1$,
$\beta_P(\mathscr{G}, s) = \sum_{\Pi \not\ni P} \binom{c_\Pi}{s} -
(q - 1) \sum_{\ell \not\ni P} \binom{c_\ell}{s} +
(q - 1)^2 (q + 1) \sum_{Q \ne P} \binom{c_Q}{s}$, where $\Pi$ ranges over projective planes
(`finrank = 3`), $\ell$ over projective lines (`finrank = 2`), and $Q$ over projective points. -/
theorem betaCount_eq_plane_line_point_altSum {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 4) (P : Projectivization F V)
    (G : Multiset (Projectivization F V)) {s : ℕ} (hs : 1 ≤ s)
    [DecidableEq (Projectivization F V)] :
    (betaCount P G s : ℝ) =
      (∑ᶠ H ∈ {W : Projectivization.Subspace F V | Module.finrank F W.submodule = 3 ∧ P ∉ W},
        ((multisetSubspaceCount G H).choose s : ℝ)) -
      ((Fintype.card F : ℝ) - 1) *
        (∑ᶠ L ∈ {W : Projectivization.Subspace F V | Module.finrank F W.submodule = 2 ∧ P ∉ W},
          ((multisetSubspaceCount G L).choose s : ℝ)) +
      ((Fintype.card F : ℝ) - 1) ^ 2 * ((Fintype.card F : ℝ) + 1) *
        (∑ᶠ Q ∈ {Q : Projectivization F V | Q ≠ P},
          ((G.count Q).choose s : ℝ)) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Finite (Projectivization.Subspace F V) :=
    finite_projectivization_subspace_of_finite
  have _ : Fintype (Projectivization.Subspace F V) := Fintype.ofFinite _
  have _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := exists_enumeration_fin G
  let M : Finset (Finset (Fin G.card)) :=
    ((Finset.univ : Finset (Fin G.card)).powersetCard s).filter
      (fun I ↦ P ∉ Projectivization.Subspace.span (g '' (I : Set (Fin G.card))))
  have hbeta : (betaCount P G s : ℝ) = (M.card : ℝ) := by
    rw [betaCount_eq_card_powersetCard_univ g P hg s]
  have hsub_choose : ∀ W : Projectivization.Subspace F V,
      ((multisetSubspaceCount G W).choose s : ℝ) =
        (((((Finset.univ : Finset (Fin G.card)).powersetCard s).filter
          (fun I : Finset (Fin G.card) ↦
            Projectivization.Subspace.span (g '' (I : Set (Fin G.card))) ≤ W)).card) : ℝ) := by
    intro W
    have hcW : multisetSubspaceCount G W = ((Finset.univ : Finset (Fin G.card)).filter
        (fun i ↦ g i ∈ W)).card := by
      rw [multisetSubspaceCount_def]
      conv_lhs => rw [← hg]
      rw [Multiset.filter_map, Multiset.card_map, ← Finset.card_val, Finset.filter_val]
      congr 1
    rw [hcW, ← Finset.card_powersetCard]; congr 2; ext I
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_iff, Projectivization.Subspace.span_le_subspace_iff, Set.image_subset_iff]
    exact ⟨fun ⟨h, hcard⟩ ↦ ⟨⟨fun _ _ ↦ trivial, hcard⟩, fun _ hi ↦ h hi⟩,
      fun ⟨⟨_, hcard⟩, h⟩ ↦ ⟨fun _ hi ↦ h hi, hcard⟩⟩
  let Sk (k : ℕ) : Finset (Projectivization.Subspace F V) :=
    Finset.univ.filter (fun W : Projectivization.Subspace F V ↦
      Module.finrank F W.submodule = k ∧ P ∉ W)
  have hfinsum_Sk : ∀ (k : ℕ) (f : Projectivization.Subspace F V → ℝ),
      (∑ᶠ W ∈ {W : Projectivization.Subspace F V | Module.finrank F W.submodule = k ∧ P ∉ W},
        f W) = ∑ W ∈ Sk k, f W := fun k f ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    congr 1; ext W; simp [Sk]
  have hfinsum_Q :
      (∑ᶠ Q ∈ {Q : Projectivization F V | Q ≠ P}, ((G.count Q).choose s : ℝ)) =
        ∑ Q ∈ Finset.univ.filter (fun Q : Projectivization F V ↦ Q ≠ P),
          ((G.count Q).choose s : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    congr 1; ext Q; simp
  rw [hfinsum_Sk 3, hfinsum_Sk 2, hfinsum_Q]
  have hpoint_bij : (∑ Q ∈ Finset.univ.filter (fun Q : Projectivization F V ↦ Q ≠ P),
        ((G.count Q).choose s : ℝ)) =
      ∑ W ∈ Sk 1, ((multisetSubspaceCount G W).choose s : ℝ) := by
    refine Finset.sum_bij (fun Q _ ↦ Projectivization.Subspace.span {Q})
      (fun Q hQ ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun W hW ↦ ?_)
      (fun Q _ ↦ congrArg (fun n ↦ (n.choose s : ℝ))
        (multisetSubspaceCount_span_singleton G Q).symm)
    · rw [Finset.mem_filter] at hQ
      simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and, mem_span_singleton_iff_eq']
      refine ⟨?_, Ne.symm hQ.2⟩
      rw [Projectivization.Subspace.submodule_span_singleton]
      exact Projectivization.finrank_submodule Q
    · have hsub := congr_arg Projectivization.Subspace.submodule h
      simp only [Projectivization.Subspace.submodule_span_singleton] at hsub
      exact Projectivization.submodule_injective hsub
    · simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and] at hW
      obtain ⟨v, hv0, hv_span⟩ := finrank_eq_one_iff'.mp hW.1
      have hv0' : (v : V) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
      let Q : Projectivization F V := Projectivization.mk F (v : V) hv0'
      have hWQ : W = Projectivization.Subspace.span ({Q} : Set (Projectivization F V)) := by
        apply Projectivization.Subspace.submodule.injective
        rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.submodule_mk]
        ext x
        rw [Submodule.mem_span_singleton]
        constructor
        · intro hx
          obtain ⟨c, hc⟩ := hv_span ⟨x, hx⟩
          exact ⟨c, congrArg Subtype.val hc⟩
        · rintro ⟨c, rfl⟩
          exact W.submodule.smul_mem c v.2
      refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, fun hQP ↦ hW.2 ?_⟩, hWQ.symm⟩
      rw [hWQ, hQP]; exact Projectivization.Subspace.subset_span _ rfl
  have hswap : ∀ k : ℕ, (∑ W ∈ Sk k, ((multisetSubspaceCount G W).choose s : ℝ)) =
      ∑ I ∈ M, (((Sk k).filter
        (fun W ↦ Projectivization.Subspace.span (g '' (I : Set (Fin G.card))) ≤ W)).card : ℝ) := by
    intro k; simp_rw [hsub_choose]
    have hsub_M : ∀ W ∈ Sk k,
        (((Finset.univ : Finset (Fin G.card)).powersetCard s).filter
          (fun I : Finset (Fin G.card) ↦
            Projectivization.Subspace.span (g '' (I : Set (Fin G.card))) ≤ W)).card =
        (M.filter (fun I : Finset (Fin G.card) ↦
            Projectivization.Subspace.span (g '' (I : Set (Fin G.card))) ≤ W)).card :=
      fun W hW ↦ congr_arg Finset.card <| Finset.ext fun I ↦ by
        have hPW : P ∉ W := (Finset.mem_filter.mp hW).2.2
        exact ⟨fun h ↦ by
            obtain ⟨hIs, hle⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hIs, fun hP ↦ hPW (hle hP)⟩, hle⟩,
          fun h ↦ by
            obtain ⟨hM, hle⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1, hle⟩⟩
    rw [Finset.sum_congr rfl fun W hW ↦ congrArg ((↑) : ℕ → ℝ) (hsub_M W hW)]
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hpoint_bij, hswap 3, hswap 2, hswap 1, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, hbeta, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  let WI := Projectivization.Subspace.span (g '' (I : Set (Fin G.card)))
  have hI_mem : I.card = s ∧ P ∉ WI := by
    simpa only [M, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      using hI
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hg_mem : g i₀ ∈ WI := Projectivization.Subspace.subset_span _ ⟨i₀, hi₀, rfl⟩
  have hWI_pos : 1 ≤ Module.finrank F WI.submodule := by
    have hle : (g i₀).submodule ≤ WI.submodule := by
      rw [← Projectivization.Subspace.submodule_span_singleton (g i₀)]
      exact Projectivization.Subspace.submodule.monotone
        (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hg_mem))
    simpa [Projectivization.finrank_submodule] using Submodule.finrank_mono hle
  have hP_not_le : ¬ P.submodule ≤ WI.submodule := by
    rw [← Projectivization.Subspace.submodule_span_singleton P, OrderIso.le_iff_le,
      Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
    exact hI_mem.2
  have hWI_le3 : Module.finrank F WI.submodule ≤ 3 := by
    by_contra hgt3
    have heq_top : WI.submodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (hV ▸ Submodule.finrank_le WI.submodule) (by omega))
    exact hP_not_le (heq_top ▸ le_top)
  have hcard_Sk : ∀ k : ℕ, ((Sk k).filter (fun W ↦ WI ≤ W)).card =
      (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = k ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card := fun k ↦
    Finset.card_bij (fun W _ ↦ W.submodule)
      (fun W hW ↦ by
        simp only [Finset.mem_filter, Sk, Finset.mem_univ, true_and] at hW ⊢
        refine ⟨hW.1.1, Projectivization.Subspace.submodule.monotone hW.2, ?_⟩
        rw [← Projectivization.Subspace.submodule_span_singleton P, OrderIso.le_iff_le,
          Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
        exact hW.1.2)
      (fun _ _ _ _ h ↦ Projectivization.Subspace.submodule.injective h)
      (fun H hH ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
        have hsub_eq : H.projectivization.submodule = H :=
          Projectivization.Subspace.submodule.apply_symm_apply H
        refine ⟨H.projectivization, ?_, hsub_eq⟩
        simp only [Finset.mem_filter, Sk, Finset.mem_univ, true_and]
        refine ⟨⟨by rw [hsub_eq]; exact hH.1, fun hP_in ↦ hH.2.2 ?_⟩, ?_⟩
        · rw [← hsub_eq, ← Projectivization.Subspace.submodule_span_singleton P,
            OrderIso.le_iff_le, Projectivization.Subspace.span_le_subspace_iff,
            Set.singleton_subset_iff]
          exact hP_in
        · rw [← Projectivization.Subspace.submodule.le_iff_le, hsub_eq]
          exact hH.2.1)
  change (1 : ℝ) = (((Sk 3).filter (WI ≤ ·)).card : ℝ) -
    ((Fintype.card F : ℝ) - 1) * (((Sk 2).filter (WI ≤ ·)).card : ℝ) +
    ((Fintype.card F : ℝ) - 1) ^ 2 * ((Fintype.card F : ℝ) + 1) *
      (((Sk 1).filter (WI ≤ ·)).card : ℝ)
  rw [hcard_Sk 3, hcard_Sk 2, hcard_Sk 1]
  have hplanes := card_hyperplanes_containing_avoiding_point hV hP_not_le
  let q := Fintype.card F
  have hdWI : Module.finrank F WI.submodule = 1 ∨ Module.finrank F WI.submodule = 2 ∨
      Module.finrank F WI.submodule = 3 := by omega
  rcases hdWI with hd1 | hd2 | hd3
  · rw [hplanes.1 hd1]
    have hpts1 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 1 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = 1 := by
      rw [show Finset.univ.filter (fun H : Submodule F V ↦
          Module.finrank F H = 1 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H) = {WI.submodule} from
        Finset.ext fun H ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hdim, hle, _⟩ ↦
              (Submodule.eq_of_le_of_finrank_eq hle (hd1.trans hdim.symm)).symm,
            fun h ↦ by subst h; exact ⟨hd1, le_rfl, hP_not_le⟩⟩,
        Finset.card_singleton]
    have hlines1 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 2 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = q ^ 2 + q := by
      have hUP_inf : WI.submodule ⊓ P.submodule = ⊥ := by
        by_contra hne
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hpos : 1 ≤ Module.finrank F ↥(WI.submodule ⊓ P.submodule) :=
          finrank_span_singleton (K := F) hx0 ▸
            Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
        have hP1 : Module.finrank F P.submodule = 1 := Projectivization.finrank_submodule P
        have hleP : Module.finrank F ↥(WI.submodule ⊓ P.submodule) ≤ 1 :=
          hP1 ▸ Submodule.finrank_mono inf_le_right
        have heqP : WI.submodule ⊓ P.submodule = P.submodule :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
        exact hP_not_le (heqP ▸ inf_le_left)
      have hUP_dim : Module.finrank F ↥(WI.submodule ⊔ P.submodule) = 2 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq WI.submodule P.submodule
        rw [hUP_inf, finrank_bot, add_zero, hd1, Projectivization.finrank_submodule] at hmod
        exact hmod
      have herase : Finset.univ.filter (fun H : Submodule F V ↦
          Module.finrank F H = 2 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H) =
          (Finset.univ.filter (fun H : Submodule F V ↦
            WI.submodule ≤ H ∧ H ≤ (⊤ : Submodule F V) ∧
              Module.finrank F H = Module.finrank F WI.submodule + 1)).erase
            (WI.submodule ⊔ P.submodule) := by
        ext H; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, le_top]
        rw [hd1]
        exact ⟨fun ⟨h2, hle, hnotP⟩ ↦ ⟨fun heq ↦ hnotP (heq ▸ le_sup_right), hle, h2⟩,
          fun ⟨hne, hle, h2⟩ ↦ ⟨h2, hle, fun hPle ↦ hne
            (Submodule.eq_of_le_of_finrank_eq (sup_le hle hPle) (hUP_dim.trans h2.symm)).symm⟩⟩
      have hmem_UP : WI.submodule ⊔ P.submodule ∈ Finset.univ.filter (fun H : Submodule F V ↦
          WI.submodule ≤ H ∧ H ≤ (⊤ : Submodule F V) ∧
            Module.finrank F H = Module.finrank F WI.submodule + 1) := by
        simp [hd1, hUP_dim]
      rw [herase, Finset.card_erase_of_mem hmem_UP,
        Submodule.card_le_and_le_and_finrank_eq (le_top : WI.submodule ≤ ⊤) 1,
        finrank_top, hV, hd1]
      have hq3_1 : qBinom q 3 1 = q ^ 2 + q + 1 := by
        rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          pow_zero, pow_one]; ring
      change qBinom q (4 - 1) 1 - 1 = q ^ 2 + q
      rw [show 4 - 1 = 3 by rfl, hq3_1, Nat.add_sub_cancel]
    rw [hlines1, hpts1]; dsimp only [q]; push_cast; ring
  · rw [hplanes.2 hd2]
    have hlines2 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 2 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = 1 := by
      rw [show Finset.univ.filter (fun H : Submodule F V ↦
          Module.finrank F H = 2 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H) = {WI.submodule} from
        Finset.ext fun H ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hdim, hle, _⟩ ↦
              (Submodule.eq_of_le_of_finrank_eq hle (hd2.trans hdim.symm)).symm,
            fun h ↦ by subst h; exact ⟨hd2, le_rfl, hP_not_le⟩⟩,
        Finset.card_singleton]
    have hpts2 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 1 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, hle, _⟩ ↦ by
        have := Submodule.finrank_mono hle; omega
    rw [hlines2, hpts2]; push_cast; ring
  · have hplanes3 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 3 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = 1 := by
      rw [show Finset.univ.filter (fun H : Submodule F V ↦
          Module.finrank F H = 3 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H) = {WI.submodule} from
        Finset.ext fun H ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hdim, hle, _⟩ ↦
              (Submodule.eq_of_le_of_finrank_eq hle (hd3.trans hdim.symm)).symm,
            fun h ↦ by subst h; exact ⟨hd3, le_rfl, hP_not_le⟩⟩,
        Finset.card_singleton]
    have hlines3 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 2 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, hle, _⟩ ↦ by
        have := Submodule.finrank_mono hle; omega
    have hpts3 : (Finset.univ.filter (fun H : Submodule F V ↦
        Module.finrank F H = 1 ∧ WI.submodule ≤ H ∧ ¬ P.submodule ≤ H)).card = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, hle, _⟩ ↦ by
        have := Submodule.finrank_mono hle; omega
    rw [hplanes3, hlines3, hpts3]; push_cast; ring

/-- **Plane-line-point binomial-ratio sum identity in $\mathrm{PG}(3, q)$**: summing
$\beta_P(\mathscr{G}, s) / \binom{|\mathscr{G}|-1}{s}$ over $3 \le s \le |\mathscr{G}| - 1$ yields
$\sum_{\Pi \not\ni P} T(c_\Pi) - (q - 1) \sum_{\ell \not\ni P} T(c_\ell) +
(q - 1)^2 (q + 1) \sum_{Q \ne P} T(c_Q)$. -/
theorem sum_betaCount_div_choose_eq_plane_line_point {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 4) (P : Projectivization F V)
    (G : Multiset (Projectivization F V)) [DecidableEq (Projectivization F V)] :
    (∑ s ∈ Finset.Icc 3 (G.card - 1),
        (betaCount P G s : ℝ) / ((G.card - 1).choose s : ℝ)) =
      (∑ᶠ H ∈ {W : Projectivization.Subspace F V | Module.finrank F W.submodule = 3 ∧ P ∉ W},
        binomialRatioSum G.card (multisetSubspaceCount G H)) -
      ((Fintype.card F : ℝ) - 1) *
        (∑ᶠ L ∈ {W : Projectivization.Subspace F V | Module.finrank F W.submodule = 2 ∧ P ∉ W},
          binomialRatioSum G.card (multisetSubspaceCount G L)) +
      ((Fintype.card F : ℝ) - 1) ^ 2 * ((Fintype.card F : ℝ) + 1) *
        (∑ᶠ Q ∈ {Q : Projectivization F V | Q ≠ P},
          binomialRatioSum G.card (G.count Q)) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (Projectivization.Subspace F V) :=
    finite_projectivization_subspace_of_finite
  have hF3 : ({W : Projectivization.Subspace F V | Module.finrank F W.submodule = 3 ∧ P ∉ W} :
      Set (Projectivization.Subspace F V)).Finite := Set.toFinite _
  have hF2 : ({W : Projectivization.Subspace F V | Module.finrank F W.submodule = 2 ∧ P ∉ W} :
      Set (Projectivization.Subspace F V)).Finite := Set.toFinite _
  have hF1 : ({Q : Projectivization F V | Q ≠ P} : Set (Projectivization F V)).Finite :=
    Set.toFinite _
  have hterm : ∀ s ∈ Finset.Icc 3 (G.card - 1),
      (betaCount P G s : ℝ) / ((G.card - 1).choose s : ℝ) =
        (∑ H ∈ hF3.toFinset,
          ((multisetSubspaceCount G H).choose s : ℝ) / ((G.card - 1).choose s : ℝ)) -
        ((Fintype.card F : ℝ) - 1) *
          (∑ L ∈ hF2.toFinset,
            ((multisetSubspaceCount G L).choose s : ℝ) / ((G.card - 1).choose s : ℝ)) +
        ((Fintype.card F : ℝ) - 1) ^ 2 * ((Fintype.card F : ℝ) + 1) *
          (∑ Q ∈ hF1.toFinset,
            ((G.count Q).choose s : ℝ) / ((G.card - 1).choose s : ℝ)) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [betaCount_eq_plane_line_point_altSum hV P G (by omega : 1 ≤ s),
      finsum_mem_eq_finite_toFinset_sum _ hF3,
      finsum_mem_eq_finite_toFinset_sum _ hF2,
      finsum_mem_eq_finite_toFinset_sum _ hF1]
    simp only [add_div, sub_div, mul_div_assoc, Finset.sum_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    finsum_mem_eq_finite_toFinset_sum _ hF3,
    finsum_mem_eq_finite_toFinset_sum _ hF2,
    finsum_mem_eq_finite_toFinset_sum _ hF1]
  rw [Finset.sum_comm (s := Finset.Icc 3 (G.card - 1)),
    Finset.sum_comm (s := Finset.Icc 3 (G.card - 1)),
    Finset.sum_comm (s := Finset.Icc 3 (G.card - 1))]
  simp only [binomialRatioSum_def]

end Papers.arxiv_2608_19550
