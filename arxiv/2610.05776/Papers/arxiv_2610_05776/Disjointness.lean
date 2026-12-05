module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Ashburn, "On three conjectures of
   Kimberling concerning the array $\lfloor k\varphi^n\rfloor$", arXiv:2610.05776,
   https://arxiv.org/abs/2610.05776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2610_05776.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjointness of Rows in Kimberling's Array and Quadratic-Unit Generalizations

Section 3 of Alex Ashburn's paper
*On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*
(`arXiv:2610.05776`):

- Skolem--Bang disjointness criterion (`skolem_bang`, ) for irrational Beatty
  sequences via `Beatty.disjoint_posSet_iff`.
- Complete row-disjointness criterion (`disjoint_row_iff`, ): for
  $1 \le i < j$, $R_i \cap R_j = \emptyset$ if and only if $j - i$ is odd and $(j - i) \mid i$,
  together with the concrete examples $R_3 \cap R_6 = \emptyset$ and $13 \in R_2 \cap R_4$.
- Consecutive rows and rank ordering (`disjoint_row_succ`, `arrayEntry_lt_arrayEntry_succ_iff`,
  `mergedPos_arrayEntry`, `mergedPos_arrayEntry_succ`, `image_mergedPos_row`,
  `image_mergedPos_row_succ`, ): consecutive rows $R_m$ and $R_{m+1}$ are
  disjoint and their merged ranks reproduce rows $1$ and $2$, settling Kimberling's conjectures
  (`conjecture_disjoint`, ; `conjecture_strong`, ).
- Quadratic-unit generalization (`quadUnit`, `metallicSeq`, `disjoint_posSet_quadUnit_pow_iff`,
  `disjoint_posSet_quadUnit_pow_succ`, ): extension to positive quadratic units
  of norm $-1$, $x = (c + \sqrt{c^2 + 4}) / 2$ ($c \ge 1$).

## Main declarations

- `Papers.arxiv_2610_05776.skolem_bang`
- `Papers.arxiv_2610_05776.disjoint_row_iff`
- `Papers.arxiv_2610_05776.disjoint_row_succ`,
  `Papers.arxiv_2610_05776.conjecture_disjoint`
- `Papers.arxiv_2610_05776.mergedPos`,
  `Papers.arxiv_2610_05776.arrayEntry_lt_arrayEntry_succ_iff`,
  `Papers.arxiv_2610_05776.mergedPos_arrayEntry`,
  `Papers.arxiv_2610_05776.mergedPos_arrayEntry_succ`,
  `Papers.arxiv_2610_05776.conjecture_strong`
- `Papers.arxiv_2610_05776.quadUnit`, `Papers.arxiv_2610_05776.metallicSeq`,
  `Papers.arxiv_2610_05776.disjoint_posSet_quadUnit_pow_iff`,
  `Papers.arxiv_2610_05776.disjoint_posSet_quadUnit_pow_succ`

## Source correspondence

* `kimberling_golden_array.tex` (`arXiv:2610.05776`):
  * Theorem : `skolem_bang`.
  * Theorem : `disjoint_row_iff`, `disjoint_row_three_six`,
    `thirteen_mem_row_two_inter_row_four`.
  * Corollary  & Conjectures , :
    `disjoint_row_succ`, `conjecture_disjoint`, `arrayEntry_lt_arrayEntry_succ_iff`,
    `mergedPos`, `mergedPos_arrayEntry`, `mergedPos_arrayEntry_succ`,
    `image_mergedPos_row`, `image_mergedPos_row_succ`, `conjecture_strong`.
  * Theorem : `quadUnit`, `metallicSeq`, `coe_metallicSeq_eq_lucasU`,
    `disjoint_posSet_quadUnit_pow_iff`, `disjoint_posSet_quadUnit_pow_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05776

open Real

/-! ### Skolem--Bang and row-pair disjointness -/

section PairDisjointness

/-- Skolem--Bang disjointness theorem: for irrational $\alpha, \beta > 1$,
$B(\alpha) \cap B(\beta) = \emptyset$ if and only if there exist positive integers $r, s$ with
$r / \alpha + s / \beta = 1$. -/
theorem skolem_bang {α β : ℝ} (hα1 : 1 < α) (hβ1 : 1 < β) (hα : Irrational α) (hβ : Irrational β) :
    Disjoint (Beatty.posSet α) (Beatty.posSet β) ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (r : ℝ) / α + (s : ℝ) / β = 1 :=
  Beatty.disjoint_posSet_iff hα1 hβ1 hα hβ

private lemma mul_irrational_add_eq_iff {x : ℝ} (hx : Irrational x) (a₁ b₁ a₂ b₂ : ℤ) :
    (a₁ : ℝ) * x + (b₁ : ℝ) = (a₂ : ℝ) * x + (b₂ : ℝ) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro heq
    have ha : a₁ = a₂ := by
      by_contra hne
      have hsub : ((a₁ - a₂ : ℤ) : ℝ) * x = ((b₂ - b₁ : ℤ) : ℝ) := by
        push_cast
        linarith
      have hne0' : (a₁ : ℝ) - (a₂ : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      have hrat : (((b₂ - b₁ : ℤ) / (a₁ - a₂ : ℤ) : ℚ) : ℝ) = x := by
        push_cast
        push_cast at hsub
        rw [div_eq_iff hne0', mul_comm]
        exact hsub.symm
      exact hx ⟨(b₂ - b₁ : ℤ) / (a₁ - a₂ : ℤ), hrat⟩
    subst ha
    exact ⟨rfl, Int.cast_injective (show (b₁ : ℝ) = (b₂ : ℝ) by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Complete row-disjointness criterion: for $1 \le i < j$ and $d = j - i$,
$R_i \cap R_j = \emptyset$ if and only if $d$ is odd and $d \mid i$. -/
theorem disjoint_row_iff {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    Disjoint (row i) (row j) ↔ Odd (j - i) ∧ (j - i) ∣ i := by
  set d := j - i
  have hd : 1 ≤ d := by omega
  have hj : 1 ≤ j := by omega
  have hsum_ij : i + d = j := by omega
  have hSB := skolem_bang (one_lt_goldenRatio_pow hi) (one_lt_goldenRatio_pow hj)
    (irrational_goldenRatio_pow hi) (irrational_goldenRatio_pow hj)
  simp only [← row_def] at hSB
  have hpow_i_pos : 0 < Real.goldenRatio ^ i := pow_pos Real.goldenRatio_pos i
  have hpow_j_pos : 0 < Real.goldenRatio ^ j := pow_pos Real.goldenRatio_pos j
  have hpow_split : Real.goldenRatio ^ j = Real.goldenRatio ^ i * Real.goldenRatio ^ d := by
    rw [← pow_add, hsum_ij]
  have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr hd
  have hfi_pos : 0 < Nat.fib i := Nat.fib_pos.mpr hi
  have hfj_pos : 0 < Nat.fib j := Nat.fib_pos.mpr hj
  have hdoc : (Nat.fib (j - 1) : ℤ) * Nat.fib d - (Nat.fib j : ℤ) * Nat.fib (d - 1) =
      (-1 : ℤ) ^ (d - 1) * Nat.fib i := by
    have h := Nat.fib_mul_fib_succ_sub (m := j - 1) (n := d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, show j - 1 + 1 = j by omega,
      show j - 1 - (d - 1) = i by omega] at h
    simpa [mul_comm] using h
  rw [hSB]
  have hlin_iff : ∀ r s : ℕ,
      ((r : ℝ) / Real.goldenRatio ^ i + (s : ℝ) / Real.goldenRatio ^ j = 1) ↔
        (r * Nat.fib d = Nat.fib j ∧ r * Nat.fib (d - 1) + s = Nat.fib (j - 1)) := by
    intro r s
    have hmul_j :
        ((r : ℝ) / Real.goldenRatio ^ i + (s : ℝ) / Real.goldenRatio ^ j = 1) ↔
          (r : ℝ) * Real.goldenRatio ^ d + (s : ℝ) = Real.goldenRatio ^ j := by
      rw [hpow_split]
      have hd_ne : Real.goldenRatio ^ d ≠ 0 := (pow_pos Real.goldenRatio_pos d).ne'
      have hi_ne : Real.goldenRatio ^ i ≠ 0 := hpow_i_pos.ne'
      constructor <;> intro h
      · have h1 := congrArg (· * (Real.goldenRatio ^ i * Real.goldenRatio ^ d)) h
        field_simp [hi_ne, hd_ne] at h1
        linear_combination h1
      · field_simp [hi_ne, hd_ne]
        linear_combination h
    rw [hmul_j, goldenRatio_pow_eq_fib hd, goldenRatio_pow_eq_fib hj]
    have hexpand :
        ((r : ℝ) * ((Nat.fib d : ℝ) * Real.goldenRatio + (Nat.fib (d - 1) : ℝ)) + (s : ℝ) =
            (Nat.fib j : ℝ) * Real.goldenRatio + (Nat.fib (j - 1) : ℝ)) ↔
          (((r * Nat.fib d : ℕ) : ℤ) : ℝ) * Real.goldenRatio +
              (((r * Nat.fib (d - 1) + s : ℕ) : ℤ) : ℝ) =
            ((Nat.fib j : ℤ) : ℝ) * Real.goldenRatio + ((Nat.fib (j - 1) : ℤ) : ℝ) := by
      push_cast
      ring_nf
    rw [hexpand, mul_irrational_add_eq_iff Real.goldenRatio_irrational]
    norm_cast
  constructor
  · rintro ⟨r, s, _, hs, hrs⟩
    obtain ⟨h1, h2⟩ := (hlin_iff r s).mp hrs
    have hFs : (Nat.fib d : ℤ) * (s : ℤ) = (-1 : ℤ) ^ (d - 1) * Nat.fib i := by
      have h1Z : (r : ℤ) * Nat.fib d = Nat.fib j := by exact_mod_cast h1
      have h2Z : (r : ℤ) * Nat.fib (d - 1) + s = Nat.fib (j - 1) := by exact_mod_cast h2
      calc (Nat.fib d : ℤ) * (s : ℤ)
          = (Nat.fib d : ℤ) * ((Nat.fib (j - 1) : ℤ) - (r : ℤ) * Nat.fib (d - 1)) := by
            congr 1; omega
        _ = (Nat.fib (j - 1) : ℤ) * Nat.fib d - ((r : ℤ) * Nat.fib d) * Nat.fib (d - 1) := by
            ring
        _ = (Nat.fib (j - 1) : ℤ) * Nat.fib d - (Nat.fib j : ℤ) * Nat.fib (d - 1) := by
            rw [h1Z]
        _ = (-1 : ℤ) ^ (d - 1) * Nat.fib i := hdoc
    have hodd : Odd d := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨k, hk⟩ := hev
      have hk1 : 1 ≤ k := by omega
      have hd1 : d - 1 = 2 * (k - 1) + 1 := by omega
      have hneg : (-1 : ℤ) ^ (d - 1) = -1 := by
        rw [hd1]
        exact Odd.neg_one_pow ⟨k - 1, rfl⟩
      rw [hneg] at hFs
      have hposL : (0 : ℤ) < (Nat.fib d : ℤ) * (s : ℤ) := by positivity
      have hnegR : (-1 : ℤ) * (Nat.fib i : ℤ) < 0 := by
        have : (0 : ℤ) < (Nat.fib i : ℤ) := by exact_mod_cast hfi_pos
        omega
      linarith
    have hdm1_even : Even (d - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    rw [hdm1_even.neg_one_pow, one_mul] at hFs
    have hdvd_fib : Nat.fib d ∣ Nat.fib i := by
      refine ⟨s, ?_⟩
      exact_mod_cast hFs.symm
    refine ⟨hodd, ?_⟩
    rcases eq_or_lt_of_le hd with hd1 | hd2
    · rw [← hd1]
      exact one_dvd i
    · have hd3 : 3 ≤ d := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hgcd_fib : Nat.fib (Nat.gcd d i) = Nat.fib d := by
        rw [Nat.fib_gcd, Nat.gcd_eq_left hdvd_fib]
      have hgcd_le : Nat.gcd d i ≤ d := Nat.gcd_le_left i hd
      have hgcd_pos : 1 ≤ Nat.gcd d i := Nat.gcd_pos_of_pos_left i hd
      have hgcd_eq : Nat.gcd d i = d := by
        by_contra hlt
        have hlt' : Nat.gcd d i < d := lt_of_le_of_ne hgcd_le hlt
        rcases eq_or_lt_of_le hgcd_pos with hg1 | hg2
        · have hf1 : Nat.fib (Nat.gcd d i) = 1 := by rw [← hg1]; rfl
          have hf3 : 2 ≤ Nat.fib d := by
            have : Nat.fib 3 ≤ Nat.fib d := Nat.fib_mono hd3
            have h3 : Nat.fib 3 = 2 := by decide
            omega
          omega
        · have hflt : Nat.fib (Nat.gcd d i) < Nat.fib d := (Nat.fib_lt_fib hg2).mpr hlt'
          omega
      exact Nat.gcd_eq_left_iff_dvd.mp hgcd_eq
  · rintro ⟨hodd, hdi⟩
    have hdj : d ∣ j := by
      rw [← hsum_ij]
      exact dvd_add hdi dvd_rfl
    obtain ⟨s, hs_eq⟩ := Nat.fib_dvd d i hdi
    obtain ⟨r, hr_eq⟩ := Nat.fib_dvd d j hdj
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, mul_zero] at hs_eq
      omega
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr_eq
      omega
    refine ⟨r, s, hr_pos, hs_pos, (hlin_iff r s).mpr ⟨(mul_comm _ _).trans hr_eq.symm, ?_⟩⟩
    have hdm1_even : Even (d - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    rw [hdm1_even.neg_one_pow, one_mul] at hdoc
    have hmul : (Nat.fib d : ℤ) * (r * Nat.fib (d - 1) + s) =
        (Nat.fib d : ℤ) * Nat.fib (j - 1) := by
      have hrZ : (Nat.fib j : ℤ) = Nat.fib d * r := by exact_mod_cast hr_eq
      have hsZ : (Nat.fib i : ℤ) = Nat.fib d * s := by exact_mod_cast hs_eq
      calc (Nat.fib d : ℤ) * (r * Nat.fib (d - 1) + s)
          = (Nat.fib d * r) * Nat.fib (d - 1) + (Nat.fib d * s) := by ring
        _ = (Nat.fib j : ℤ) * Nat.fib (d - 1) + (Nat.fib i : ℤ) := by rw [← hrZ, ← hsZ]
        _ = (Nat.fib d : ℤ) * Nat.fib (j - 1) := by linarith
    have hfdZ : (Nat.fib d : ℤ) ≠ 0 := by exact_mod_cast hfd_pos.ne'
    have hresZ : (r : ℤ) * Nat.fib (d - 1) + s = Nat.fib (j - 1) :=
      mul_left_cancel₀ hfdZ hmul
    exact_mod_cast hresZ

/-- Rows $3$ and $6$ are disjoint ($6 - 3 = 3$ is odd and divides $3$). -/
theorem disjoint_row_three_six : Disjoint (row 3) (row 6) := by
  rw [disjoint_row_iff (by omega) (by omega)]
  exact ⟨⟨1, by omega⟩, by decide⟩

/-- Non-disjointness witness: $13 = \lfloor 5 \varphi^2 \rfloor_+ = \lfloor 2 \varphi^4 \rfloor_+
\in R_2 \cap R_4$. -/
theorem thirteen_mem_row_two_inter_row_four : 13 ∈ row 2 ∩ row 4 := by
  have hbounds := goldenRatio_bounds
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpow4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc Real.goldenRatio ^ 4
        = (Real.goldenRatio ^ 2) ^ 2 := by ring
      _ = (Real.goldenRatio + 1) ^ 2 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [hsq]; ring
  have h25 : arrayEntry 2 5 = 13 := by
    rw [arrayEntry_apply, Nat.floor_eq_iff (by positivity)]
    push_cast
    rw [hsq]
    constructor <;> linarith
  have h42 : arrayEntry 4 2 = 13 := by
    rw [arrayEntry_apply, Nat.floor_eq_iff (by positivity)]
    push_cast
    rw [hpow4]
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · have h := arrayEntry_mem_row 2 (by omega : 1 ≤ 5)
    rwa [h25] at h
  · have h := arrayEntry_mem_row 4 (by omega : 1 ≤ 2)
    rwa [h42] at h

end PairDisjointness

/-! ### Consecutive rows, rank ordering, and Kimberling's first two conjectures -/

section ConsecutiveAndRanks

/-- All consecutive rows $R_m$ and $R_{m+1}$ ($m \ge 1$) are disjoint. -/
theorem disjoint_row_succ {m : ℕ} (hm : 1 ≤ m) : Disjoint (row m) (row (m + 1)) := by
  rw [disjoint_row_iff hm (by omega), show m + 1 - m = 1 by omega]
  exact ⟨odd_one, one_dvd m⟩

/-- Kimberling's row-disjointness conjecture: for every $n \ge 1$, $R_{2n - 1}$ and $R_{2n}$
are disjoint. -/
theorem conjecture_disjoint {n : ℕ} (hn : 1 ≤ n) : Disjoint (row (2 * n - 1)) (row (2 * n)) := by
  have hm : 1 ≤ 2 * n - 1 := by omega
  simpa [show 2 * n - 1 + 1 = 2 * n by omega] using disjoint_row_succ hm

/-- Order invariance across consecutive rows: for all $m \ge 1$ and $k, j \in \mathbb{N}$,
$\lfloor k\varphi^m \rfloor_+ < \lfloor j\varphi^{m+1} \rfloor_+ \iff \lfloor k\varphi \rfloor_+ <
\lfloor j\varphi^2 \rfloor_+$. -/
theorem arrayEntry_lt_arrayEntry_succ_iff {m : ℕ} (hm : 1 ≤ m) (k j : ℕ) :
    arrayEntry m k < arrayEntry (m + 1) j ↔ arrayEntry 1 k < arrayEntry 2 j := by
  have hreal_iff : ∀ (n : ℕ), 1 ≤ n →
      (arrayEntry n k < arrayEntry (n + 1) j ↔ (k : ℝ) < (j : ℝ) * Real.goldenRatio) := by
    intro n hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have hpos := arrayEntry_pos (by omega : 1 ≤ n + 1) hj
        have hposR : (0 : ℝ) < (j : ℝ) * Real.goldenRatio :=
          mul_pos (Nat.cast_pos.mpr hj) Real.goldenRatio_pos
        rw [arrayEntry_zero_right, Nat.cast_zero]
        exact iff_of_true hpos hposR
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [arrayEntry_zero_right, Nat.not_lt_zero, Nat.cast_zero, zero_mul, false_iff,
          not_lt]
        exact Nat.cast_nonneg k
      · have hdisj := disjoint_row_succ hn
        have hne : arrayEntry n k ≠ arrayEntry (n + 1) j := fun heq ↦
          Set.disjoint_left.mp hdisj (arrayEntry_mem_row n hk)
            (heq ▸ arrayEntry_mem_row (n + 1) hj)
        have hneR : (k : ℝ) * Real.goldenRatio ^ n ≠ (j : ℝ) * Real.goldenRatio ^ (n + 1) := by
          intro heq
          have hpow_pos : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
          have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
          have heq' : (k : ℝ) * Real.goldenRatio ^ n =
              ((j : ℝ) * Real.goldenRatio) * Real.goldenRatio ^ n := by
            calc (k : ℝ) * Real.goldenRatio ^ n
                = (j : ℝ) * Real.goldenRatio ^ (n + 1) := heq
              _ = ((j : ℝ) * Real.goldenRatio) * Real.goldenRatio ^ n := by
                  rw [pow_succ]; ring
          have hkj : (k : ℝ) = (j : ℝ) * Real.goldenRatio :=
            mul_right_cancel₀ hpow_pos.ne' heq'
          have hq : (((k : ℚ) / (j : ℚ) : ℚ) : ℝ) = Real.goldenRatio := by
            push_cast
            rw [div_eq_iff hjR, mul_comm]
            exact hkj
          exact Real.goldenRatio_irrational ⟨(k : ℚ) / (j : ℚ), hq⟩
        have hφ_pos : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
        have hmul_iff : (k : ℝ) < (j : ℝ) * Real.goldenRatio ↔
            (k : ℝ) * Real.goldenRatio ^ n < (j : ℝ) * Real.goldenRatio ^ (n + 1) := by
          rw [show (j : ℝ) * Real.goldenRatio ^ (n + 1) =
              ((j : ℝ) * Real.goldenRatio) * Real.goldenRatio ^ n by rw [pow_succ]; ring]
          exact (mul_lt_mul_iff_left₀ hφ_pos).symm
        rw [hmul_iff]
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          have hle_fl : ⌊(j : ℝ) * Real.goldenRatio ^ (n + 1)⌋₊ ≤
              ⌊(k : ℝ) * Real.goldenRatio ^ n⌋₊ := Nat.floor_mono hge
          simp only [arrayEntry_apply] at hlt
          omega
        · intro hlt
          have hle : arrayEntry n k ≤ arrayEntry (n + 1) j := by
            simp only [arrayEntry_apply]
            exact Nat.floor_mono hlt.le
          exact lt_of_le_of_ne hle hne
  rw [hreal_iff m hm, hreal_iff 1 le_rfl]

/-- The $1$-indexed position of `x` when `row m ∪ row (m + 1)` is arranged in increasing
order: `#{y ≤ x : y ∈ row m ∪ row (m + 1)}`. -/
noncomputable def mergedPos (m x : ℕ) : ℕ := by
  classical exact Nat.count (· ∈ row m ∪ row (m + 1)) (x + 1)

/-- Definitional unfolding of `mergedPos`. -/
theorem mergedPos_def (m x : ℕ) [DecidablePred (· ∈ row m ∪ row (m + 1))] :
    mergedPos m x = Nat.count (· ∈ row m ∪ row (m + 1)) (x + 1) := by
  dsimp [mergedPos]
  congr!

/-- `mergedPos m x` equals the $1$-based rank of `x` in the increasing enumeration
`Nat.nth (· ∈ row m ∪ row (m + 1))`: for any $x \in R_m \cup R_{m+1}$, `0 < mergedPos m x` and
`Nat.nth (· ∈ row m ∪ row (m + 1)) (mergedPos m x - 1) = x`. -/
theorem nth_mergedPos_sub_one {m x : ℕ} (hx : x ∈ row m ∪ row (m + 1)) :
    0 < mergedPos m x ∧ Nat.nth (· ∈ row m ∪ row (m + 1)) (mergedPos m x - 1) = x := by
  classical
  have hcount : Nat.count (· ∈ row m ∪ row (m + 1)) (x + 1) =
      Nat.count (· ∈ row m ∪ row (m + 1)) x + 1 := by
    simp only [Nat.count_succ, hx, ↓reduceIte]
  have hpos : 0 < mergedPos m x := by
    rw [mergedPos_def, hcount]
    omega
  refine ⟨hpos, ?_⟩
  rw [mergedPos_def, hcount, Nat.add_sub_cancel]
  exact Nat.nth_count hx

private lemma card_filter_le_eq_self_of_strictMono {f : ℕ → ℕ}
    [DecidablePred fun y ↦ ∃ i : ℕ, 0 < i ∧ f i = y] (hf : StrictMono f) (k : ℕ) :
    ((Finset.range (f k + 1)).filter fun y ↦ ∃ i : ℕ, 0 < i ∧ f i = y).card = k := by
  have himg : (Finset.range (f k + 1)).filter (fun y ↦ ∃ i : ℕ, 0 < i ∧ f i = y) =
      (Finset.Icc 1 k).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, i, hi0, rfl⟩
      refine ⟨i, ⟨hi0, ?_⟩, rfl⟩
      by_contra hgt
      push Not at hgt
      have : f k < f i := hf hgt
      omega
    · rintro ⟨i, ⟨hi1, hik⟩, rfl⟩
      have hle : f i ≤ f k := hf.monotone hik
      exact ⟨by omega, i, hi1, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hf.injective, Nat.card_Icc, Nat.add_sub_cancel]

/-- In the merged increasing ordering of $R_m$ and $R_{m+1}$ ($m \ge 1$),
$\lfloor k\varphi^m \rfloor_+$ ($k \ge 1$) has position $\lfloor k\varphi \rfloor_+$. -/
theorem mergedPos_arrayEntry {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    mergedPos m (arrayEntry m k) = arrayEntry 1 k := by
  classical
  set x := arrayEntry m k
  have hdisj := disjoint_row_succ hm
  rw [mergedPos_def, Nat.count_eq_card_filter_range]
  have hsplit : (Finset.range (x + 1)).filter (· ∈ row m ∪ row (m + 1)) =
      (Finset.range (x + 1)).filter (· ∈ row m) ∪
        (Finset.range (x + 1)).filter (· ∈ row (m + 1)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
    tauto
  have hfin_disj : Disjoint ((Finset.range (x + 1)).filter (· ∈ row m))
      ((Finset.range (x + 1)).filter (· ∈ row (m + 1))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    exact Set.disjoint_left.mp hdisj hy1.2 hy2.2
  rw [hsplit, Finset.card_union_of_disjoint hfin_disj]
  have hcard1 : ((Finset.range (x + 1)).filter (· ∈ row m)).card = k := by
    have heq : (Finset.range (x + 1)).filter (· ∈ row m) =
        (Finset.range (arrayEntry m k + 1)).filter
          (fun y ↦ ∃ i : ℕ, 0 < i ∧ arrayEntry m i = y) := by
      ext y
      simp only [Finset.mem_filter, mem_row_iff, x]
    rw [heq]
    exact card_filter_le_eq_self_of_strictMono (arrayEntry_strictMono hm) k
  have hM_nn : 0 ≤ (k : ℝ) / Real.goldenRatio :=
    div_nonneg k.cast_nonneg Real.goldenRatio_pos.le
  have hcard2 : ((Finset.range (x + 1)).filter (· ∈ row (m + 1))).card =
      ⌊(k : ℝ) / Real.goldenRatio⌋₊ := by
    set M := ⌊(k : ℝ) / Real.goldenRatio⌋₊
    have hne_irr : ∀ j : ℕ, 0 < j → (j : ℝ) * Real.goldenRatio ≠ (k : ℝ) := by
      intro j hj heq
      have hrat : (((k : ℚ) / (j : ℚ) : ℚ) : ℝ) = Real.goldenRatio := by
        push_cast
        rw [div_eq_iff (Nat.cast_ne_zero.mpr hj.ne'), mul_comm]
        exact heq.symm
      exact Real.goldenRatio_irrational ⟨(k : ℚ) / (j : ℚ), hrat⟩
    have himg : (Finset.range (x + 1)).filter (· ∈ row (m + 1)) =
        (Finset.Icc 1 M).image (arrayEntry (m + 1)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, mem_row_iff, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hy, j, hj0, rfl⟩
        have hlt_x : arrayEntry (m + 1) j < x := by
          have hne : arrayEntry (m + 1) j ≠ arrayEntry m k := fun h ↦
            Set.disjoint_left.mp hdisj (arrayEntry_mem_row m hk)
              (h ▸ arrayEntry_mem_row (m + 1) hj0)
          omega
        have hlt_R : (j : ℝ) * Real.goldenRatio < (k : ℝ) := by
          have hiff := arrayEntry_lt_arrayEntry_succ_iff hm k j
          have hlt2 : arrayEntry 2 j < arrayEntry 1 k := by
            by_contra hge
            push Not at hge
            have hne12 : arrayEntry 1 k ≠ arrayEntry 2 j := fun h ↦
              Set.disjoint_left.mp disjoint_row_one_two (arrayEntry_mem_row 1 hk)
                (h ▸ arrayEntry_mem_row 2 hj0)
            have h1lt2 : arrayEntry 1 k < arrayEntry 2 j := lt_of_le_of_ne hge hne12
            have := hiff.mpr h1lt2
            omega
          by_contra hge
          push Not at hge
          have hle_mul : (k : ℝ) * Real.goldenRatio ≤ (j : ℝ) * Real.goldenRatio ^ 2 := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hge Real.goldenRatio_pos.le
          have hle_fl : arrayEntry 1 k ≤ arrayEntry 2 j := by
            simp only [arrayEntry_apply, pow_one]
            exact Nat.floor_mono hle_mul
          omega
        refine ⟨j, ⟨hj0, ?_⟩, rfl⟩
        exact (Nat.le_floor_iff hM_nn).mpr ((le_div_iff₀ Real.goldenRatio_pos).mpr hlt_R.le)
      · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
        have hj_le_R : (j : ℝ) ≤ (k : ℝ) / Real.goldenRatio :=
          (Nat.le_floor_iff hM_nn).mp hjM
        have hjφ_lt : (j : ℝ) * Real.goldenRatio < (k : ℝ) :=
          lt_of_le_of_ne ((le_div_iff₀ Real.goldenRatio_pos).mp hj_le_R) (hne_irr j hj1)
        have hlt_x : arrayEntry (m + 1) j < x := by
          have hpow_pos : 0 < Real.goldenRatio ^ m := pow_pos Real.goldenRatio_pos m
          have hmul : (j : ℝ) * Real.goldenRatio ^ (m + 1) < (k : ℝ) * Real.goldenRatio ^ m := by
            rw [show (j : ℝ) * Real.goldenRatio ^ (m + 1) =
                ((j : ℝ) * Real.goldenRatio) * Real.goldenRatio ^ m by rw [pow_succ]; ring]
            exact mul_lt_mul_of_pos_right hjφ_lt hpow_pos
          have hle : arrayEntry (m + 1) j ≤ arrayEntry m k := by
            simp only [arrayEntry_apply]
            exact Nat.floor_mono hmul.le
          have hne : arrayEntry (m + 1) j ≠ arrayEntry m k := fun h ↦
            Set.disjoint_left.mp hdisj (arrayEntry_mem_row m hk)
              (h ▸ arrayEntry_mem_row (m + 1) hj1)
          exact lt_of_le_of_ne hle hne
        exact ⟨by omega, j, hj1, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (arrayEntry_strictMono (by omega)).injective,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard1, hcard2, arrayEntry_apply, pow_one]
  have hid : (k : ℝ) * Real.goldenRatio = (k : ℝ) / Real.goldenRatio + (k : ℝ) := by
    have hinv : Real.goldenRatio = 1 + Real.goldenRatio⁻¹ := by
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have hpos : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
      calc Real.goldenRatio
          = Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ := by
            rw [sq, mul_assoc, mul_inv_cancel₀ hpos, mul_one]
        _ = (Real.goldenRatio + 1) * Real.goldenRatio⁻¹ := by rw [hsq]
        _ = 1 + Real.goldenRatio⁻¹ := by
            rw [add_mul, mul_inv_cancel₀ hpos, one_mul, add_comm]
    conv_lhs => rw [hinv]
    rw [mul_add, mul_one, div_eq_mul_inv, add_comm]
  rw [hid, Nat.floor_add_natCast hM_nn, add_comm]

/-- In the merged increasing ordering of $R_m$ and $R_{m+1}$ ($m \ge 1$),
$\lfloor j\varphi^{m+1} \rfloor_+$ ($j \ge 1$) has position $\lfloor j\varphi^2 \rfloor_+$. -/
theorem mergedPos_arrayEntry_succ {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    mergedPos m (arrayEntry (m + 1) j) = arrayEntry 2 j := by
  classical
  set y := arrayEntry (m + 1) j
  have hdisj := disjoint_row_succ hm
  rw [mergedPos_def, Nat.count_eq_card_filter_range]
  have hsplit : (Finset.range (y + 1)).filter (· ∈ row m ∪ row (m + 1)) =
      (Finset.range (y + 1)).filter (· ∈ row m) ∪
        (Finset.range (y + 1)).filter (· ∈ row (m + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
    tauto
  have hfin_disj : Disjoint ((Finset.range (y + 1)).filter (· ∈ row m))
      ((Finset.range (y + 1)).filter (· ∈ row (m + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact Set.disjoint_left.mp hdisj hx1.2 hx2.2
  rw [hsplit, Finset.card_union_of_disjoint hfin_disj]
  have hcard2 : ((Finset.range (y + 1)).filter (· ∈ row (m + 1))).card = j := by
    have heq : (Finset.range (y + 1)).filter (· ∈ row (m + 1)) =
        (Finset.range (arrayEntry (m + 1) j + 1)).filter
          (fun x ↦ ∃ i : ℕ, 0 < i ∧ arrayEntry (m + 1) i = x) := by
      ext x
      simp only [Finset.mem_filter, mem_row_iff, y]
    rw [heq]
    exact card_filter_le_eq_self_of_strictMono (arrayEntry_strictMono (by omega)) j
  have hjφ_nn : 0 ≤ (j : ℝ) * Real.goldenRatio :=
    mul_nonneg j.cast_nonneg Real.goldenRatio_pos.le
  have hcard1 :
      ((Finset.range (y + 1)).filter (· ∈ row m)).card = ⌊(j : ℝ) * Real.goldenRatio⌋₊ := by
    set M := ⌊(j : ℝ) * Real.goldenRatio⌋₊
    have hne_irr : ∀ k : ℕ, 0 < k → (k : ℝ) ≠ (j : ℝ) * Real.goldenRatio := by
      intro k hk heq
      have hrat : (((k : ℚ) / (j : ℚ) : ℚ) : ℝ) = Real.goldenRatio := by
        push_cast
        rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm]
        exact heq
      exact Real.goldenRatio_irrational ⟨(k : ℚ) / (j : ℚ), hrat⟩
    have himg : (Finset.range (y + 1)).filter (· ∈ row m) =
        (Finset.Icc 1 M).image (arrayEntry m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, mem_row_iff, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hx, k, hk0, rfl⟩
        have hlt_y : arrayEntry m k < y := by
          have hne : arrayEntry m k ≠ arrayEntry (m + 1) j := fun h ↦
            Set.disjoint_left.mp hdisj (arrayEntry_mem_row m hk0)
              (h ▸ arrayEntry_mem_row (m + 1) hj)
          omega
        have hk_lt : (k : ℝ) < (j : ℝ) * Real.goldenRatio := by
          have hiff := arrayEntry_lt_arrayEntry_succ_iff hm k j
          have hlt12 : arrayEntry 1 k < arrayEntry 2 j := hiff.mp hlt_y
          by_contra hge
          push Not at hge
          have hle_mul : (j : ℝ) * Real.goldenRatio ^ 2 ≤ (k : ℝ) * Real.goldenRatio := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hge Real.goldenRatio_pos.le
          have hle_fl : arrayEntry 2 j ≤ arrayEntry 1 k := by
            simp only [arrayEntry_apply, pow_one]
            exact Nat.floor_mono hle_mul
          omega
        refine ⟨k, ⟨hk0, (Nat.le_floor_iff hjφ_nn).mpr hk_lt.le⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
        have hk_le : (k : ℝ) ≤ (j : ℝ) * Real.goldenRatio :=
          (Nat.le_floor_iff hjφ_nn).mp hkM
        have hk_lt : (k : ℝ) < (j : ℝ) * Real.goldenRatio :=
          lt_of_le_of_ne hk_le (hne_irr k hk1)
        have hpow_pos : 0 < Real.goldenRatio ^ m := pow_pos Real.goldenRatio_pos m
        have hmul : (k : ℝ) * Real.goldenRatio ^ m < (j : ℝ) * Real.goldenRatio ^ (m + 1) := by
          rw [show (j : ℝ) * Real.goldenRatio ^ (m + 1) =
              ((j : ℝ) * Real.goldenRatio) * Real.goldenRatio ^ m by rw [pow_succ]; ring]
          exact mul_lt_mul_of_pos_right hk_lt hpow_pos
        have hle : arrayEntry m k ≤ arrayEntry (m + 1) j := by
          simp only [arrayEntry_apply]
          exact Nat.floor_mono hmul.le
        have hne : arrayEntry m k ≠ arrayEntry (m + 1) j := fun h ↦
          Set.disjoint_left.mp hdisj (arrayEntry_mem_row m hk1) (h ▸ arrayEntry_mem_row (m + 1) hj)
        exact ⟨by omega, k, hk1, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (arrayEntry_strictMono hm).injective,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard1, hcard2, arrayEntry_apply]
  have hid : (j : ℝ) * Real.goldenRatio ^ 2 = (j : ℝ) * Real.goldenRatio + (j : ℝ) := by
    rw [Real.goldenRatio_sq]
    ring
  rw [hid, Nat.floor_add_natCast hjφ_nn]

/-- For every $m \ge 1$, the image of $R_m$ under `mergedPos m` is row $1$. -/
theorem image_mergedPos_row {m : ℕ} (hm : 1 ≤ m) : mergedPos m '' row m = row 1 := by
  ext y
  simp only [Set.mem_image, mem_row_iff]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (mergedPos_arrayEntry hm hk).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨arrayEntry m k, ⟨k, hk, rfl⟩, mergedPos_arrayEntry hm hk⟩

/-- For every $m \ge 1$, the image of $R_{m+1}$ under `mergedPos m` is row $2$. -/
theorem image_mergedPos_row_succ {m : ℕ} (hm : 1 ≤ m) : mergedPos m '' row (m + 1) = row 2 := by
  ext y
  simp only [Set.mem_image, mem_row_iff]
  constructor
  · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (mergedPos_arrayEntry_succ hm hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨arrayEntry (m + 1) j, ⟨j, hj, rfl⟩, mergedPos_arrayEntry_succ hm hj⟩

/-- Kimberling's merged-rank conjecture: for every $n \ge 1$, replacing each entry of
$R_{2n - 1}$ and $R_{2n}$ by its rank in the increasing enumeration of $R_{2n - 1} \cup R_{2n}$
produces $R_1$ and $R_2$. -/
theorem conjecture_strong {n : ℕ} (hn : 1 ≤ n) :
    mergedPos (2 * n - 1) '' row (2 * n - 1) = row 1 ∧
      mergedPos (2 * n - 1) '' row (2 * n) = row 2 := by
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hsucc : 2 * n - 1 + 1 = 2 * n := by omega
  exact ⟨image_mergedPos_row hm, hsucc ▸ image_mergedPos_row_succ hm⟩

end ConsecutiveAndRanks

/-! ### Generalization to quadratic units of norm `-1` (`thm:units`) -/

section QuadraticUnits

/-- The positive quadratic unit $x = (c + \sqrt{c^2 + 4}) / 2 > 1$ satisfying $x^2 = c x + 1$,
for an integer parameter $c \in \mathbb{N}$. -/
noncomputable def quadUnit (c : ℕ) : ℝ :=
  ((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2

/-- Definitional unfolding of `quadUnit`. -/
theorem quadUnit_def (c : ℕ) : quadUnit c = ((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by
  rfl

/-- At $c = 1$, `quadUnit 1 = Real.goldenRatio`. -/
@[simp]
theorem quadUnit_one : quadUnit 1 = Real.goldenRatio := by
  rw [quadUnit_def, Real.goldenRatio]
  norm_num

/-- For every $c \ge 1$, $1 < \mathrm{quadUnit}(c)$. -/
theorem one_lt_quadUnit {c : ℕ} (hc : 1 ≤ c) : 1 < quadUnit c := by
  rw [quadUnit_def]
  have hsqrt : (c : ℝ) < Real.sqrt ((c : ℝ) ^ 2 + 4) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg c)]
    linarith
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  linarith

/-- Quadratic relation `quadUnit c ^ 2 = c * quadUnit c + 1`. -/
theorem quadUnit_sq (c : ℕ) : quadUnit c ^ 2 = (c : ℝ) * quadUnit c + 1 := by
  rw [quadUnit_def]
  have hsq : Real.sqrt ((c : ℝ) ^ 2 + 4) ^ 2 = (c : ℝ) ^ 2 + 4 := by
    exact Real.sq_sqrt (by positivity)
  nlinarith

private lemma not_isSquare_sq_add_four_nat {c : ℕ} (hc : 1 ≤ c) : ¬ IsSquare (c ^ 2 + 4) := by
  rintro ⟨k, hk⟩
  have h1 : c ^ 2 < k * k := by omega
  have h2 : c < k := by nlinarith
  have h3 : (c + 1) * (c + 1) ≤ k * k := Nat.mul_le_mul h2 h2
  have h4 : k < c + 2 := by nlinarith
  have hk_eq : k = c + 1 := by omega
  subst hk_eq
  have : 2 * c = 3 := by nlinarith
  omega

/-- For every $c \ge 1$, `quadUnit c` is irrational. -/
theorem irrational_quadUnit {c : ℕ} (hc : 1 ≤ c) : Irrational (quadUnit c) := by
  have hsqrt : Irrational (Real.sqrt ((c ^ 2 + 4 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr (not_isSquare_sq_add_four_nat hc)
  have hadd : Irrational ((c : ℕ) + Real.sqrt ((c ^ 2 + 4 : ℕ) : ℝ)) :=
    hsqrt.natCast_add c
  have hdiv : Irrational (((c : ℝ) + Real.sqrt ((c ^ 2 + 4 : ℕ) : ℝ)) / (2 : ℚ)) :=
    hadd.div_ratCast (by norm_num)
  convert hdiv using 1
  rw [quadUnit_def]
  push_cast
  ring

/-- The metallic-mean Lucas sequence $P_0 = 0$, $P_1 = 1$, $P_{n+2} = c P_{n+1} + P_n$ in
$\mathbb{N}$. -/
def metallicSeq (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => c * metallicSeq c (n + 1) + metallicSeq c n

/-- Definitional unfolding of `metallicSeq`. -/
theorem metallicSeq_def (c n : ℕ) :
    metallicSeq c n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => c * metallicSeq c (n + 1) + metallicSeq c n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem metallicSeq_zero (c : ℕ) : metallicSeq c 0 = 0 := by rfl

@[simp, grind =]
theorem metallicSeq_one (c : ℕ) : metallicSeq c 1 = 1 := by rfl

@[simp, grind =]
theorem metallicSeq_add_two (c n : ℕ) :
    metallicSeq c (n + 2) = c * metallicSeq c (n + 1) + metallicSeq c n := by
  rfl

/-- Over any commutative ring `R`, `metallicSeq c n` casts to
`LinearRecurrence.lucasU (c : R) (-1) n`. -/
theorem coe_metallicSeq_eq_lucasU {R : Type*} [CommRing R] (c n : ℕ) :
    (metallicSeq c n : R) = LinearRecurrence.lucasU (c : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [metallicSeq_add_two, LinearRecurrence.lucasU_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- For every $c \ge 1$ and $n \ge 1$, `metallicSeq c n` is strictly positive. -/
theorem metallicSeq_pos {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) : 0 < metallicSeq c n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k _ ih1 =>
    rw [metallicSeq_add_two]
    have h1 := ih1 (by omega)
    nlinarith

/-- For every $n \ge 1$, `quadUnit c ^ n = metallicSeq c n * quadUnit c + metallicSeq c (n - 1)`. -/
theorem metallicSeq_pow_eq {c n : ℕ} (hn : 1 ≤ n) :
    quadUnit c ^ n = (metallicSeq c n : ℝ) * quadUnit c + (metallicSeq c (n - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ k ih =>
    calc quadUnit c ^ (k + 1 + 1)
        = quadUnit c * quadUnit c ^ (k + 1) := by ring
      _ = quadUnit c * ((metallicSeq c (k + 1) : ℝ) * quadUnit c + (metallicSeq c k : ℝ)) := by
          rw [ih]
      _ = (metallicSeq c (k + 1) : ℝ) * quadUnit c ^ 2 + (metallicSeq c k : ℝ) * quadUnit c := by
          ring
      _ = (metallicSeq c (k + 1) : ℝ) * ((c : ℝ) * quadUnit c + 1) +
            (metallicSeq c k : ℝ) * quadUnit c := by
          rw [quadUnit_sq]
      _ = ((c * metallicSeq c (k + 1) + metallicSeq c k : ℕ) : ℝ) * quadUnit c +
            (metallicSeq c (k + 1) : ℝ) := by
          push_cast
          ring
      _ = (metallicSeq c (k + 2) : ℝ) * quadUnit c + (metallicSeq c (k + 1) : ℝ) := by
          rw [metallicSeq_add_two]

/-- For every $c \ge 1$ and $n \ge 1$, `quadUnit c ^ n` is irrational. -/
theorem irrational_quadUnit_pow {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    Irrational (quadUnit c ^ n) := by
  rw [metallicSeq_pow_eq hn]
  have hne : metallicSeq c n ≠ 0 := (metallicSeq_pos hc hn).ne'
  exact ((irrational_quadUnit hc).natCast_mul hne).add_natCast (metallicSeq c (n - 1))

private lemma metallicSeq_coprime_succ (c n : ℕ) :
    Nat.Coprime (metallicSeq c n) (metallicSeq c (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, metallicSeq_add_two, Nat.Coprime,
      Nat.add_comm (c * _), Nat.gcd_add_mul_right_right, Nat.gcd_comm]
    exact ih

private lemma metallicSeq_add (c m n : ℕ) :
    metallicSeq c (m + n + 1) =
      metallicSeq c m * metallicSeq c n + metallicSeq c (m + 1) * metallicSeq c (n + 1) := by
  have h := LinearRecurrence.lucasU_add_one (c : ℤ) (-1) m n
  simp only [← coe_metallicSeq_eq_lucasU] at h
  have hZ : (metallicSeq c (m + n + 1) : ℤ) =
      (metallicSeq c m : ℤ) * metallicSeq c n +
        (metallicSeq c (m + 1) : ℤ) * metallicSeq c (n + 1) := by
    linarith
  exact_mod_cast hZ

private lemma gcd_metallicSeq_add_self (c m n : ℕ) :
    Nat.gcd (metallicSeq c m) (metallicSeq c (n + m)) =
      Nat.gcd (metallicSeq c m) (metallicSeq c n) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  calc Nat.gcd (metallicSeq c m) (metallicSeq c (k + 1 + m))
      = Nat.gcd (metallicSeq c m)
          (metallicSeq c k * metallicSeq c m + metallicSeq c (k + 1) * metallicSeq c (m + 1)) := by
        rw [show k + 1 + m = k + m + 1 by omega, metallicSeq_add]
    _ = Nat.gcd (metallicSeq c m) (metallicSeq c (k + 1) * metallicSeq c (m + 1)) := by
        rw [add_comm, Nat.gcd_add_mul_right_right]
    _ = Nat.gcd (metallicSeq c m) (metallicSeq c (k + 1)) :=
        Nat.Coprime.gcd_mul_right_cancel_right (metallicSeq c (k + 1))
          (metallicSeq_coprime_succ c m).symm

private lemma gcd_metallicSeq_add_mul_self (c m n : ℕ) : ∀ k,
    Nat.gcd (metallicSeq c m) (metallicSeq c (n + k * m)) =
      Nat.gcd (metallicSeq c m) (metallicSeq c n)
  | 0 => by simp
  | k + 1 => by
    rw [← gcd_metallicSeq_add_mul_self c m n k, add_mul, ← add_assoc, one_mul,
      gcd_metallicSeq_add_self]

private lemma metallicSeq_gcd (c m n : ℕ) :
    metallicSeq c (Nat.gcd m n) = Nat.gcd (metallicSeq c m) (metallicSeq c n) := by
  induction m, n using Nat.gcd.induction with
  | H0 => simp
  | H1 m n _ h' =>
    rw [← Nat.gcd_rec m n] at h'
    conv_rhs => rw [← Nat.mod_add_div' n m]
    rwa [gcd_metallicSeq_add_mul_self c m (n % m) (n / m), Nat.gcd_comm (metallicSeq c m) _]

private lemma metallicSeq_dvd {c m n : ℕ} (h : m ∣ n) : metallicSeq c m ∣ metallicSeq c n := by
  obtain ⟨k, rfl⟩ := h
  have hZ := LinearRecurrence.lucasU_dvd_lucasU_mul (c : ℤ) (-1) m k
  simp only [← coe_metallicSeq_eq_lucasU] at hZ
  exact Int.natCast_dvd_natCast.mp hZ

private lemma metallicSeq_docagne (c d n : ℕ) :
    (metallicSeq c (d + n) : ℤ) * metallicSeq c (n + 1) -
        (metallicSeq c (d + n + 1) : ℤ) * metallicSeq c n =
      (-1 : ℤ) ^ n * metallicSeq c d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn2 : (metallicSeq c (n + 2) : ℤ) =
        (c : ℤ) * metallicSeq c (n + 1) + metallicSeq c n := by
      exact_mod_cast metallicSeq_add_two c n
    have hdn2 : (metallicSeq c (d + n + 2) : ℤ) =
        (c : ℤ) * metallicSeq c (d + n + 1) + metallicSeq c (d + n) := by
      exact_mod_cast metallicSeq_add_two c (d + n)
    calc (metallicSeq c (d + (n + 1)) : ℤ) * metallicSeq c (n + 1 + 1) -
          (metallicSeq c (d + (n + 1) + 1) : ℤ) * metallicSeq c (n + 1)
        = (metallicSeq c (d + n + 1) : ℤ) *
            ((c : ℤ) * metallicSeq c (n + 1) + metallicSeq c n) -
            ((c : ℤ) * metallicSeq c (d + n + 1) + metallicSeq c (d + n)) *
              metallicSeq c (n + 1) := by
          rw [show d + (n + 1) = d + n + 1 by omega, show n + 1 + 1 = n + 2 from rfl,
            show d + n + 1 + 1 = d + n + 2 from rfl, hn2, hdn2]
      _ = -((metallicSeq c (d + n) : ℤ) * metallicSeq c (n + 1) -
            (metallicSeq c (d + n + 1) : ℤ) * metallicSeq c n) := by ring
      _ = (-1 : ℤ) ^ (n + 1) * metallicSeq c d := by
        rw [ih, pow_succ]
        ring

private lemma metallicSeq_lt_metallicSeq {c g d : ℕ} (hc : 1 ≤ c) (hd : 3 ≤ d) (hg : 1 ≤ g)
    (hgd : g < d) : metallicSeq c g < metallicSeq c d := by
  have hmono2 : ∀ a b : ℕ, 2 ≤ a → a ≤ b → metallicSeq c a ≤ metallicSeq c b := by
    intro a b ha hab
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      refine ih.trans ?_
      have ham : a ≤ m := hm
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      rw [show m.succ = t + 2 by omega, ht, metallicSeq_add_two]
      have hpos := metallicSeq_pos hc (by omega : 1 ≤ t + 1)
      nlinarith
  have hlt2 : ∀ a : ℕ, 2 ≤ a → metallicSeq c a < metallicSeq c (a + 1) := by
    intro a ha
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ha
    conv_rhs => rw [show t + 2 + 1 = (t + 1) + 2 by omega, metallicSeq_add_two]
    nlinarith [metallicSeq_pos hc (show 1 ≤ t + 1 by omega),
      metallicSeq_pos hc (show 1 ≤ t + 2 by omega)]
  rcases eq_or_lt_of_le hg with rfl | hg2
  · have hp3 : metallicSeq c 3 = c * c + 1 := by simp [metallicSeq_add_two]
    have h3 : 1 < metallicSeq c 3 := by rw [hp3]; nlinarith
    exact lt_of_lt_of_le h3 (hmono2 3 d (by omega) hd)
  · have hle : metallicSeq c g ≤ metallicSeq c (d - 1) := hmono2 g (d - 1) hg2 (by omega)
    have hlt : metallicSeq c (d - 1) < metallicSeq c d := by
      have := hlt2 (d - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    exact lt_of_le_of_lt hle hlt

/-- For any quadratic unit $x = (c + \sqrt{c^2 + 4})/2$ ($c \ge 1$) and integers $1 \le i < j$,
$B(x^i) \cap B(x^j) = \emptyset$ if and only if $j - i$ is odd and $(j - i) \mid i$. -/
theorem disjoint_posSet_quadUnit_pow_iff {c : ℕ} (hc : 1 ≤ c) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) :
    Disjoint (Beatty.posSet (quadUnit c ^ i)) (Beatty.posSet (quadUnit c ^ j)) ↔
      Odd (j - i) ∧ (j - i) ∣ i := by
  set x := quadUnit c
  set d := j - i
  have hd : 1 ≤ d := by omega
  have hj : 1 ≤ j := by omega
  have hsum_ij : i + d = j := by omega
  have hx1 : 1 < x := one_lt_quadUnit hc
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hxi1 : 1 < x ^ i := one_lt_pow₀ hx1 (by omega)
  have hxj1 : 1 < x ^ j := one_lt_pow₀ hx1 (by omega)
  have hirr_x : Irrational x := irrational_quadUnit hc
  have hSB := skolem_bang hxi1 hxj1 (irrational_quadUnit_pow hc hi) (irrational_quadUnit_pow hc hj)
  have hpow_i_pos : 0 < x ^ i := pow_pos hx_pos i
  have hpow_j_pos : 0 < x ^ j := pow_pos hx_pos j
  have hpow_split : x ^ j = x ^ i * x ^ d := by rw [← pow_add, hsum_ij]
  have hpd_pos : 0 < metallicSeq c d := metallicSeq_pos hc hd
  have hpi_pos : 0 < metallicSeq c i := metallicSeq_pos hc hi
  have hpj_pos : 0 < metallicSeq c j := metallicSeq_pos hc hj
  have hdoc : (metallicSeq c (j - 1) : ℤ) * metallicSeq c d -
      (metallicSeq c j : ℤ) * metallicSeq c (d - 1) =
      (-1 : ℤ) ^ (d - 1) * metallicSeq c i := by
    have h := metallicSeq_docagne c i (d - 1)
    rw [show i + (d - 1) = j - 1 by omega, show j - 1 + 1 = j by omega,
      show d - 1 + 1 = d by omega] at h
    simpa [mul_comm] using h
  rw [hSB]
  have hlin_iff : ∀ r s : ℕ,
      ((r : ℝ) / x ^ i + (s : ℝ) / x ^ j = 1) ↔
        (r * metallicSeq c d = metallicSeq c j ∧
          r * metallicSeq c (d - 1) + s = metallicSeq c (j - 1)) := by
    intro r s
    have hmul_j :
        ((r : ℝ) / x ^ i + (s : ℝ) / x ^ j = 1) ↔
          (r : ℝ) * x ^ d + (s : ℝ) = x ^ j := by
      rw [hpow_split]
      have hd_ne : x ^ d ≠ 0 := (pow_pos hx_pos d).ne'
      have hi_ne : x ^ i ≠ 0 := hpow_i_pos.ne'
      constructor <;> intro h
      · have h1 := congrArg (· * (x ^ i * x ^ d)) h
        field_simp [hi_ne, hd_ne] at h1
        linear_combination h1
      · field_simp [hi_ne, hd_ne]
        linear_combination h
    rw [hmul_j, metallicSeq_pow_eq hd, metallicSeq_pow_eq hj]
    have hexpand :
        ((r : ℝ) * ((metallicSeq c d : ℝ) * x + (metallicSeq c (d - 1) : ℝ)) + (s : ℝ) =
            (metallicSeq c j : ℝ) * x + (metallicSeq c (j - 1) : ℝ)) ↔
          (((r * metallicSeq c d : ℕ) : ℤ) : ℝ) * x +
              (((r * metallicSeq c (d - 1) + s : ℕ) : ℤ) : ℝ) =
            ((metallicSeq c j : ℤ) : ℝ) * x + ((metallicSeq c (j - 1) : ℤ) : ℝ) := by
      push_cast
      ring_nf
    rw [hexpand, mul_irrational_add_eq_iff hirr_x]
    norm_cast
  constructor
  · rintro ⟨r, s, _, hs, hrs⟩
    obtain ⟨h1, h2⟩ := (hlin_iff r s).mp hrs
    have hPs : (metallicSeq c d : ℤ) * (s : ℤ) = (-1 : ℤ) ^ (d - 1) * metallicSeq c i := by
      have h1Z : (r : ℤ) * metallicSeq c d = metallicSeq c j := by exact_mod_cast h1
      have h2Z : (r : ℤ) * metallicSeq c (d - 1) + s = metallicSeq c (j - 1) := by exact_mod_cast h2
      calc (metallicSeq c d : ℤ) * (s : ℤ)
          = (metallicSeq c d : ℤ) * ((metallicSeq c (j - 1) : ℤ) -
              (r : ℤ) * metallicSeq c (d - 1)) := by congr 1; omega
        _ = (metallicSeq c (j - 1) : ℤ) * metallicSeq c d -
              ((r : ℤ) * metallicSeq c d) * metallicSeq c (d - 1) := by ring
        _ = (metallicSeq c (j - 1) : ℤ) * metallicSeq c d -
              (metallicSeq c j : ℤ) * metallicSeq c (d - 1) := by rw [h1Z]
        _ = (-1 : ℤ) ^ (d - 1) * metallicSeq c i := hdoc
    have hodd : Odd d := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨k, hk⟩ := hev
      have hd1 : d - 1 = 2 * (k - 1) + 1 := by omega
      have hneg : (-1 : ℤ) ^ (d - 1) = -1 := by
        rw [hd1]
        exact Odd.neg_one_pow ⟨k - 1, rfl⟩
      rw [hneg] at hPs
      have hposL : (0 : ℤ) < (metallicSeq c d : ℤ) * (s : ℤ) := by positivity
      have hnegR : (-1 : ℤ) * (metallicSeq c i : ℤ) < 0 := by
        have : (0 : ℤ) < (metallicSeq c i : ℤ) := by exact_mod_cast hpi_pos
        omega
      linarith
    have hdm1_even : Even (d - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    rw [hdm1_even.neg_one_pow, one_mul] at hPs
    have hdvd_P : metallicSeq c d ∣ metallicSeq c i := by
      refine ⟨s, ?_⟩
      exact_mod_cast hPs.symm
    refine ⟨hodd, ?_⟩
    rcases eq_or_lt_of_le hd with hd1 | hd2
    · rw [← hd1]
      exact one_dvd i
    · have hd3 : 3 ≤ d := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hgcd_P : metallicSeq c (Nat.gcd d i) = metallicSeq c d := by
        rw [metallicSeq_gcd, Nat.gcd_eq_left hdvd_P]
      have hgcd_le : Nat.gcd d i ≤ d := Nat.gcd_le_left i hd
      have hgcd_pos : 1 ≤ Nat.gcd d i := Nat.gcd_pos_of_pos_left i hd
      have hgcd_eq : Nat.gcd d i = d := by
        by_contra hlt
        have hlt' : Nat.gcd d i < d := lt_of_le_of_ne hgcd_le hlt
        have hPlt : metallicSeq c (Nat.gcd d i) < metallicSeq c d :=
          metallicSeq_lt_metallicSeq hc hd3 hgcd_pos hlt'
        omega
      exact Nat.gcd_eq_left_iff_dvd.mp hgcd_eq
  · rintro ⟨hodd, hdi⟩
    have hdj : d ∣ j := by
      rw [← hsum_ij]
      exact dvd_add hdi dvd_rfl
    obtain ⟨s, hs_eq⟩ := metallicSeq_dvd (c := c) hdi
    obtain ⟨r, hr_eq⟩ := metallicSeq_dvd (c := c) hdj
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, mul_zero] at hs_eq
      omega
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr_eq
      omega
    refine ⟨r, s, hr_pos, hs_pos, (hlin_iff r s).mpr ⟨(mul_comm _ _).trans hr_eq.symm, ?_⟩⟩
    have hdm1_even : Even (d - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    rw [hdm1_even.neg_one_pow, one_mul] at hdoc
    have hmul : (metallicSeq c d : ℤ) * (r * metallicSeq c (d - 1) + s) =
        (metallicSeq c d : ℤ) * metallicSeq c (j - 1) := by
      have hrZ : (metallicSeq c j : ℤ) = metallicSeq c d * r := by exact_mod_cast hr_eq
      have hsZ : (metallicSeq c i : ℤ) = metallicSeq c d * s := by exact_mod_cast hs_eq
      calc (metallicSeq c d : ℤ) * (r * metallicSeq c (d - 1) + s)
          = (metallicSeq c d * r) * metallicSeq c (d - 1) + (metallicSeq c d * s) := by ring
        _ = (metallicSeq c j : ℤ) * metallicSeq c (d - 1) + (metallicSeq c i : ℤ) := by
            rw [← hrZ, ← hsZ]
        _ = (metallicSeq c d : ℤ) * metallicSeq c (j - 1) := by linarith
    have hpdZ : (metallicSeq c d : ℤ) ≠ 0 := by exact_mod_cast hpd_pos.ne'
    have hresZ : (r : ℤ) * metallicSeq c (d - 1) + s = metallicSeq c (j - 1) :=
      mul_left_cancel₀ hpdZ hmul
    exact_mod_cast hresZ

/-- Consecutive powers $B(x^m)$ and $B(x^{m+1})$ of $x = (c + \sqrt{c^2 + 4})/2$ are disjoint
for all $c \ge 1$ and $m \ge 1$. -/
theorem disjoint_posSet_quadUnit_pow_succ {c m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) :
    Disjoint (Beatty.posSet (quadUnit c ^ m)) (Beatty.posSet (quadUnit c ^ (m + 1))) := by
  rw [disjoint_posSet_quadUnit_pow_iff hc hm (by omega), show m + 1 - m = 1 by omega]
  exact ⟨odd_one, one_dvd m⟩

end QuadraticUnits

end Papers.arxiv_2610_05776
