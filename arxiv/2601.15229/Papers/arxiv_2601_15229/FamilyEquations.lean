module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Vieta jumping and small norms in quadratic number fields", arXiv:2601.15229
(v1, 2026-01-21, vieta-buq.tex), https://arxiv.org/abs/2601.15229. Original paper copyright (c)
2026 Franz Lemmermeyer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2601_15229.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-!
# Binary Quadratic Vieta Conics and Family Equations

Formalization under standard Lean axioms of Section 2 (lines 309–399) of Franz Lemmermeyer, *Vieta
jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 309–399).

We study the integral solutions of the binary quadratic conic $x^2 - p x y + y^2 = q$ as $p$ and
$q$ vary: the Milchev squareness theorem for $p > 2$ and $0 < q \le p + 1$, sharpness at
$q = p + 2$ via a bidirectional Vieta sequence, the special cases $p \in \{2, 1, 0\}$ and
$p < 0$, and the negative-$q$ non-existence and boundary classification theorem for
$3 - p \le q < 0$ and $q = 2 - p$.

## Main declarations

- `Papers.arxiv_2601_15229.theorem_TM1`: if $x^2 - p x y + y^2 = q$ has an integral solution
  with $p > 2$ and $0 < q \le p + 1$, then $q$ is a square.
- `Papers.arxiv_2601_15229.familySharpSeq`,
  `Papers.arxiv_2601_15229.vietaConic_familySharpSeq`,
  `Papers.arxiv_2601_15229.infinite_vietaConic_add_two`: bidirectional Vieta sequence on
  $x^2 - p x y + y^2 = p + 2$ and infinitude of solutions for $p \ge 2$.
- `Papers.arxiv_2601_15229.vietaConic_two_iff`,
  `Papers.arxiv_2601_15229.exists_vietaConic_two_iff`,
  `Papers.arxiv_2601_15229.vietaConic_one_iff`,
  `Papers.arxiv_2601_15229.exists_vietaConic_one_iff`,
  `Papers.arxiv_2601_15229.vietaConic_zero_iff`,
  `Papers.arxiv_2601_15229.exists_vietaConic_zero_iff`,
  `Papers.arxiv_2601_15229.vietaConic_neg_p_iff`,
  `Papers.arxiv_2601_15229.vietaConic_neg_p_nonpos_q_counterexample`: classification of integral
  solvability and closed Vieta orbits for $p = 2, 1, 0$, sign-flip reduction for $p < 0$, and
  counterexamples showing $p < 0$ does not force $q > 0$ without positivity.
- `Papers.arxiv_2601_15229.theorem_Thpq_part1`,
  `Papers.arxiv_2601_15229.thpqSeq`,
  `Papers.arxiv_2601_15229.theorem_Thpq_part2`,
  `Papers.arxiv_2601_15229.vietaConic_one_one_iff`,
  `Papers.arxiv_2601_15229.vietaConic_two_zero_counterexamples`: non-existence for $p > 0$ with
  $3 - p \le q < 0$, full classification of $x^2 - p x y + y^2 = 2 - p$ for $p \ge 3$, the 6-point
  classification for $p = 1, q = 1$, and $(p, q) = (2, 0)$ counterexamples off the $\pm 1$ chains.

## Source correspondence

- Theorem `\label{TM1}` & `\eqref{M1}` (`vieta-buq.tex`, lines 314–321, 336–353):
  `theorem_TM1`.
- Sharpness at $q = p + 2$ (`vieta-buq.tex`, lines 323–334):
  `familySharpSeqNat`, `familySharpSeq`, `familySharpSeq_rec`, `familySharpSeq_neg`,
  `familySharpSeq_mul_add_two`, `vietaConic_familySharpSeq`, `vietaFlat_familySharpSeq`,
  `vietaSharp_familySharpSeq`, `familySharpSeq_chain_steps`, `infinite_vietaConic_add_two`,
  `finite_vietaConic_one_three`.
- Special cases $p = 2, 1, 0$ and $p < 0$ (`vieta-buq.tex`, lines 355–372):
  `vietaConic_two_iff`, `exists_vietaConic_two_iff`, `vietaConic_one_iff`,
  `vietaConic_one_cycle`, `vietaSharp_vietaFlat_one_iterate_three`,
  `exists_vietaConic_one_iff_exists_sq_add_three_mul_sq`, `exists_vietaConic_one_iff`,
  `vietaConic_zero_iff`, `vietaConic_zero_cycle`, `vietaConic_zero_cycle_card`,
  `vietaSharp_vietaFlat_zero_iterate_two`, `exists_vietaConic_zero_iff`, `vietaConic_neg_p_iff`,
  `vietaConic_pos_q_of_neg_p_of_pos`, `vietaConic_neg_p_nonpos_q_counterexample`.
- Theorem `\label{Thpq}` & `\eqref{M2}` (`vieta-buq.tex`, lines 376–398):
  `theorem_Thpq_part1`, `thpqSeqNat`, `thpqSeq`, `thpqSeq_rec`, `thpqSeq_neg`,
  `thpqSeq_mul_add_two`, `vietaConic_thpqSeq`, `vietaFlat_thpqSeq`, `vietaSharp_thpqSeq`,
  `thpqSeq_chain_steps`, `theorem_Thpq_part2`, `vietaConic_one_one_iff`,
  `vietaConic_two_zero_counterexamples`.

## Formalization Notes

- Minor inequality slip in the proof of `\label{TM1}` (`vieta-buq.tex`, line 340,
  `arXiv:2601.15229v1`): the text writes $\frac{a^2 - q}{b} < \frac{a^2}{q} < \frac{ab}{b} = a$,
  where $\frac{a^2 - q}{b} < \frac{a^2}{q}$ fails when $b < q$ (e.g. $q = 100, a = 11, b = 12$).
  Replacing the intermediate denominator $q$ by $b$ (or working directly with $b \cdot b' =
  a^2 - q < a^2 < a b$ over $\mathbb{Z}$) gives a valid elementary descent step without real
  square roots (`theorem_TM1`).
- Infinitude remark for $q = p + 2$ (`vieta-buq.tex`, lines 323–324): the remark inherits $p > 2$
  from the surrounding theorem; infinitude actually holds for all $p \ge 2$
  (`infinite_vietaConic_add_two`), whereas for $p = 1$ the conic $x^2 - x y + y^2 = 3$ has only
  finitely many integral points (`finite_vietaConic_one_three`).
- Sign claim for $p < 0$ (`vieta-buq.tex`, line 370): the statement that $p < 0$ implies $q > 0$
  implicitly assumes positive solutions $x, y > 0$ (`vietaConic_pos_q_of_neg_p_of_pos`); over all
  integers, $(1, -1)$ gives $q = 2 + p < 0$ for $p \le -3$ and $(0, 0)$ gives $q = 0$
  (`vietaConic_neg_p_nonpos_q_counterexample`).
- Statement discrepancy in `\label{Thpq}` Part 2 (`vieta-buq.tex`, lines 384–387): the
  classification of $x^2 - p x y + y^2 = 2 - p$ omits the assumption $p \ge 3$ (making $q < 0$ as
  noted on line 374). At $p = 2, q = 0$, $(0, 0)$ and $(2, 2)$ satisfy the conic while lying
  outside both the `+thpqSeq 2` and `-thpqSeq 2` chains (`vietaConic_two_zero_counterexamples`),
  and at $p = 0, q = 2$ the point $(1, -1)$ lies outside the first and third quadrants. The
  repaired classification for $p \ge 3$ is `theorem_Thpq_part2`, complemented by the 6-point
  classification at $p = 1, q = 1$ (`vietaConic_one_one_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### Theorem `\label{TM1}`: squareness for $p > 2$ and $0 < q \le p + 1$ -/

private lemma vietaConic_not_opp_sign_of_gt_two_le_add_one {p q x y : ℤ}
    (hp : 2 < p) (hq_le : q ≤ p + 1) (hx : 0 < x) (hy : y < 0) :
    ¬ vietaConic p q x y := by
  intro h
  rw [vietaConic_iff] at h
  have hxy : 1 ≤ -x * y := by nlinarith
  have hp_term : p ≤ p * (-x * y) := le_mul_of_one_le_right (by omega) hxy
  nlinarith

/-- If $x^2 - p x y + y^2 = q$ has an integral solution for integers $p > 2$ and
$0 < q \le p + 1$, then $q$ is a square in $\mathbb{Z}$. -/
theorem theorem_TM1 {p q x y : ℤ} (hp : 2 < p) (hq_pos : 0 < q) (hq_le : q ≤ p + 1)
    (hsol : vietaConic p q x y) : IsSquare q := by
  suffices hnonneg :
      ∀ s : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b = s → vietaConic p q a b → IsSquare q by
    rcases le_or_gt 0 x with hx0 | hx_neg
    · rcases le_or_gt 0 y with hy0 | hy_neg
      · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x + y)
        exact hnonneg s x y hx0 hy0 hs hsol
      · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · rw [vietaConic_iff] at hsol; exact ⟨y, by linarith⟩
        · exact False.elim
            (vietaConic_not_opp_sign_of_gt_two_le_add_one hp hq_le hx_pos hy_neg hsol)
    · rcases le_or_gt y 0 with hy0 | hy_pos
      · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -x + -y)
        exact hnonneg s (-x) (-y) (by omega) (by omega) hs (vietaConic_neg hsol)
      · exact False.elim
          (vietaConic_not_opp_sign_of_gt_two_le_add_one hp hq_le hy_pos hx_neg
            (vietaConic_symm hsol))
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha0 hb0 hsum hab
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rw [vietaConic_iff] at hab; exact ⟨b, by linarith⟩
    · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · rw [vietaConic_iff] at hab; exact ⟨a, by linarith⟩
      · have hstep : ∀ u v : ℤ, 0 < u → u ≤ v → u + v = s → vietaConic p q u v → IsSquare q := by
          intro u v hu_pos huv huv_sum huv_sol
          rcases eq_or_lt_of_le huv with rfl | hlt
          · rw [vietaConic_iff] at huv_sol
            have hle : u ^ 2 - p * u * u + u ^ 2 ≤ 0 := by nlinarith
            omega
          · have hv'_sol : vietaConic p q u (vietaSharp p (u, v)).2 :=
              (vietaConic_vietaSharp_iff (p := p) (q := q) (z := (u, v))).mpr huv_sol
            have hprod : v * (vietaSharp p (u, v)).2 = u ^ 2 - q :=
              vietaSharp_root_mul (p := p) (q := q) (z := (u, v)) huv_sol
            have hv_pos : 0 < v := lt_trans hu_pos hlt
            rcases lt_trichotomy (u ^ 2) q with hu2_lt | hu2_eq | hq_lt
            · have hv'_neg : (vietaSharp p (u, v)).2 < 0 := by nlinarith
              exact False.elim
                (vietaConic_not_opp_sign_of_gt_two_le_add_one hp hq_le hu_pos hv'_neg hv'_sol)
            · exact ⟨u, by linarith⟩
            · have hv'_pos : 0 < (vietaSharp p (u, v)).2 := by nlinarith
              have hv'_lt_u : (vietaSharp p (u, v)).2 < u := by nlinarith
              obtain ⟨s', hs'⟩ :=
                Int.eq_ofNat_of_zero_le (by omega : 0 ≤ u + (vietaSharp p (u, v)).2)
              exact ih s' (by omega) u (vietaSharp p (u, v)).2 (le_of_lt hu_pos)
                (le_of_lt hv'_pos) hs' hv'_sol
        rcases le_total a b with hab_le | hba_le
        · exact hstep a b ha_pos hab_le hsum hab
        · exact hstep b a hb_pos hba_le (by omega) (vietaConic_symm hab)

/-! ### Sharpness at $q = p + 2$ -/

/-- Nonnegative-index Vieta sequence for $x^2 - p x y + y^2 = p + 2$, defined by $a_0 = -1$,
$a_1 = 1$, and $a_{n+2} = p a_{n+1} - a_n$. -/
def familySharpSeqNat (p : ℤ) : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | n + 2 => p * familySharpSeqNat p (n + 1) - familySharpSeqNat p n

/-- Bidirectional Vieta-jumping sequence $(a_n)_{n \in \mathbb{Z}}$ for $x^2 - p x y + y^2 = p + 2$,
with $a_0 = -1$, $a_1 = 1$, and $a_{n+2} = p a_{n+1} - a_n$ for all $n \in \mathbb{Z}$. -/
def familySharpSeq (p : ℤ) : ℤ → ℤ
  | Int.ofNat n => familySharpSeqNat p n
  | Int.negSucc n => -familySharpSeqNat p (n + 2)

/-- Evaluation `familySharpSeq p 0 = -1`. -/
@[simp, grind =]
theorem familySharpSeq_zero (p : ℤ) : familySharpSeq p 0 = -1 := rfl

/-- Evaluation `familySharpSeq p 1 = 1`. -/
@[simp, grind =]
theorem familySharpSeq_one (p : ℤ) : familySharpSeq p 1 = 1 := rfl

/-- Evaluation `familySharpSeq p 2 = p + 1`. -/
@[simp, grind =]
theorem familySharpSeq_two (p : ℤ) : familySharpSeq p 2 = p + 1 := by
  change p * 1 - (-1) = p + 1; ring

/-- Evaluation `familySharpSeq p 3 = p ^ 2 + p - 1`. -/
@[simp, grind =]
theorem familySharpSeq_three (p : ℤ) : familySharpSeq p 3 = p ^ 2 + p - 1 := by
  change p * (p * 1 - (-1)) - 1 = p ^ 2 + p - 1; ring

/-- Evaluation `familySharpSeq p (-1) = -p - 1`. -/
@[simp, grind =]
theorem familySharpSeq_neg_one (p : ℤ) : familySharpSeq p (-1) = -p - 1 := by
  change -(p * 1 - (-1)) = -p - 1; ring

/-- Two-step linear recurrence $a_{n+2} = p a_{n+1} - a_n$ for `familySharpSeq p` across all
$n \in \mathbb{Z}$. -/
theorem familySharpSeq_rec (p n : ℤ) :
    familySharpSeq p (n + 2) = p * familySharpSeq p (n + 1) - familySharpSeq p n := by
  cases n with
  | ofNat k =>
    change familySharpSeqNat p (k + 2) = p * familySharpSeqNat p (k + 1) - familySharpSeqNat p k
    rfl
  | negSucc k =>
    rcases k with _ | _ | k
    · change (1 : ℤ) = p * (-1) - -(p * 1 - (-1)); ring
    · change (-1 : ℤ) = p * -(p * 1 - (-1)) - -(p * (p * 1 - (-1)) - 1); ring
    · change -familySharpSeqNat p (k + 2) =
        p * (-familySharpSeqNat p (k + 3)) - (-familySharpSeqNat p (k + 4))
      have hrec : familySharpSeqNat p (k + 4) =
          p * familySharpSeqNat p (k + 3) - familySharpSeqNat p (k + 2) := rfl
      linarith

/-- Reflection symmetry $a_{-n} = -a_{n+1}$ of `familySharpSeq p` for all $n \in \mathbb{Z}$. -/
theorem familySharpSeq_neg (p n : ℤ) :
    familySharpSeq p (-n) = -familySharpSeq p (n + 1) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => change (-1 : ℤ) = -(1 : ℤ); ring
    | succ k => rfl
  | negSucc k =>
    cases k with
    | zero => change (1 : ℤ) = -(-1 : ℤ); ring
    | succ k => change familySharpSeqNat p (k + 2) = -(-familySharpSeqNat p (k + 2)); ring

/-- Casorati determinant invariance $f_n f_{n+2} - f_{n+1}^2 = f_0 f_2 - f_1^2$ for any
bidirectional integer sequence satisfying $f_{k+2} = p f_{k+1} - f_k$. -/
lemma recSeq_det_const {f : ℤ → ℤ} {p : ℤ}
    (hrec : ∀ k : ℤ, f (k + 2) = p * f (k + 1) - f k) (n : ℤ) :
    f n * f (n + 2) - f (n + 1) ^ 2 = f 0 * f 2 - f 1 ^ 2 := by
  have hstep :
      ∀ k : ℤ, f (k + 1) * f (k + 3) - f (k + 2) ^ 2 = f k * f (k + 2) - f (k + 1) ^ 2 := by
    intro k
    have hr1 := hrec k
    have hr2 : f (k + 3) = p * f (k + 2) - f (k + 1) := by simpa [add_assoc] using hrec (k + 1)
    linear_combination f (k + 1) * hr2 - f (k + 2) * hr1
  induction n using Int.induction_on with
  | zero => simp
  | succ i hi =>
    have hs := hstep i
    rw [show (i : ℤ) + 1 + 2 = (i : ℤ) + 3 by omega,
      show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by omega]
    linarith
  | pred i hi =>
    have hs := hstep (-(i : ℤ) - 1)
    have h1 : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by omega
    have h2 : -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 := by omega
    have h3 : -(i : ℤ) - 1 + 3 = -(i : ℤ) + 2 := by omega
    rw [h1, h2, h3] at hs
    rw [h2, h1]
    linarith

/-- Determinant identity $a_n a_{n+2} = a_{n+1}^2 - (p + 2)$ for `familySharpSeq p`. -/
theorem familySharpSeq_mul_add_two (p n : ℤ) :
    familySharpSeq p n * familySharpSeq p (n + 2) = familySharpSeq p (n + 1) ^ 2 - (p + 2) := by
  have hdet := recSeq_det_const (familySharpSeq_rec p) n
  simp at hdet
  linarith

/-- Consecutive terms $(a_n, a_{n+1})$ of `familySharpSeq p` lie on $x^2 - p x y + y^2 = p + 2$. -/
theorem vietaConic_familySharpSeq (p n : ℤ) :
    vietaConic p (p + 2) (familySharpSeq p n) (familySharpSeq p (n + 1)) := by
  rw [vietaConic_iff]
  linear_combination -(familySharpSeq_mul_add_two p n) +
    familySharpSeq p n * familySharpSeq_rec p n

/-- Horizontal Vieta jumping advances $(a_n, a_{n+1})$ along `familySharpSeq p` to
$(a_{n+2}, a_{n+1})$. -/
theorem vietaFlat_familySharpSeq (p n : ℤ) :
    vietaFlat p (familySharpSeq p n, familySharpSeq p (n + 1)) =
      (familySharpSeq p (n + 2), familySharpSeq p (n + 1)) := by
  simp [vietaFlat_apply, familySharpSeq_rec]

/-- Vertical Vieta jumping advances $(a_{n+1}, a_n)$ along `familySharpSeq p` to
$(a_{n+1}, a_{n+2})$. -/
theorem vietaSharp_familySharpSeq (p n : ℤ) :
    vietaSharp p (familySharpSeq p (n + 1), familySharpSeq p n) =
      (familySharpSeq p (n + 1), familySharpSeq p (n + 2)) := by
  simp [vietaSharp_apply, familySharpSeq_rec]

/-- Explicit Vieta jumping links along the two chains on $x^2 - p x y + y^2 = p + 2$ starting from
$(1, -1)$ and $(-1, 1)$. -/
theorem familySharpSeq_chain_steps (p : ℤ) :
    vietaFlat p (1, -1) = (-p - 1, -1) ∧ vietaSharp p (1, -1) = (1, p + 1) ∧
      vietaFlat p (1, p + 1) = (p ^ 2 + p - 1, p + 1) ∧ vietaSharp p (-1, 1) = (-1, -p - 1) ∧
      vietaFlat p (-1, 1) = (p + 1, 1) ∧ vietaSharp p (p + 1, 1) = (p + 1, p ^ 2 + p - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [vietaFlat_apply, vietaSharp_apply] <;> ring

/-- For every integer $p \ge 2$, the conic $x^2 - p x y + y^2 = p + 2$ has infinitely many
integral solutions. -/
theorem infinite_vietaConic_add_two {p : ℤ} (hp : 2 ≤ p) :
    Set.Infinite {z : ℤ × ℤ | vietaConic p (p + 2) z.1 z.2} := by
  have hmono : ∀ n : ℕ, 0 < familySharpSeq p (n + 1) ∧
      familySharpSeq p n < familySharpSeq p (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hpos, hlt⟩ := ih
      have hrec : familySharpSeq p ((n : ℤ) + 2) =
          p * familySharpSeq p ((n : ℤ) + 1) - familySharpSeq p (n : ℤ) :=
        familySharpSeq_rec p n
      have hmul : 2 * familySharpSeq p ((n : ℤ) + 1) ≤ p * familySharpSeq p ((n : ℤ) + 1) := by
        nlinarith
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
        show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
      exact ⟨by linarith, by linarith⟩
  have hstrict : StrictMono (fun n : ℕ ↦ familySharpSeq p n) :=
    strictMono_nat_of_lt_succ fun n ↦ (hmono n).2
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (familySharpSeq p n, familySharpSeq p (n + 1))) ?_ ?_
  · intro m n hmn
    exact hstrict.injective (congrArg Prod.fst hmn)
  · intro n
    simpa [Nat.cast_add] using vietaConic_familySharpSeq p n

/-- Sharpness of $p \ge 2$ for infinitude on $x^2 - p x y + y^2 = p + 2$: at $p = 1$, the conic
$x^2 - x y + y^2 = 3$ has only finitely many integral solutions. -/
theorem finite_vietaConic_one_three :
    Set.Finite {z : ℤ × ℤ | vietaConic 1 3 z.1 z.2} := by
  have hsub : {z : ℤ × ℤ | vietaConic 1 3 z.1 z.2} ⊆
      (Set.Icc (-4 : ℤ) 4) ×ˢ (Set.Icc (-4 : ℤ) 4) := by
    rintro ⟨x, y⟩ hxy
    rw [Set.mem_ofPred_eq, vietaConic_iff] at hxy
    have h4 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 12 := by linarith
    have hy2 : y ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * x - y)]
    have hy_bd : -4 ≤ y ∧ y ≤ 4 := ⟨by nlinarith, by nlinarith⟩
    have hx_bd : -4 ≤ x ∧ x ≤ 4 := ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
    exact ⟨hx_bd, hy_bd⟩
  exact ((Set.finite_Icc (-4 : ℤ) 4).prod (Set.finite_Icc (-4 : ℤ) 4)).subset hsub

/-! ### Special cases $p = 2, 1, 0$ and $p < 0$ -/

/-- Characterization of $x^2 - 2 x y + y^2 = q$ as $(x - y)^2 = q$. -/
theorem vietaConic_two_iff (q x y : ℤ) : vietaConic 2 q x y ↔ (x - y) ^ 2 = q := by
  rw [vietaConic_iff]; constructor <;> intro h <;> linarith

/-- Existence of an integral point on $x^2 - 2 x y + y^2 = q$ is equivalent to $q$ being a
square in $\mathbb{Z}$. -/
theorem exists_vietaConic_two_iff (q : ℤ) :
    (∃ x y : ℤ, vietaConic 2 q x y) ↔ IsSquare q := by
  constructor
  · rintro ⟨x, y, h⟩; rw [vietaConic_two_iff] at h; exact ⟨x - y, by linarith⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, 0, by rw [vietaConic_two_iff]; ring⟩

/-- Characterization of $x^2 - x y + y^2 = q$ as $(2 x - y)^2 + 3 y^2 = 4 q$. -/
theorem vietaConic_one_iff (q x y : ℤ) :
    vietaConic 1 q x y ↔ (2 * x - y) ^ 2 + 3 * y ^ 2 = 4 * q := by
  rw [vietaConic_iff]; constructor <;> intro h <;> linarith

/-- Explicit 6-step closed cycle of alternating `vietaFlat 1` and `vietaSharp 1` jumps on
$x^2 - x y + y^2 = q$. -/
theorem vietaConic_one_cycle (x y : ℤ) :
    vietaFlat 1 (x, y) = (y - x, y) ∧ vietaSharp 1 (y - x, y) = (y - x, -x) ∧
      vietaFlat 1 (y - x, -x) = (-y, -x) ∧ vietaSharp 1 (-y, -x) = (-y, x - y) ∧
      vietaFlat 1 (-y, x - y) = (x, x - y) ∧ vietaSharp 1 (x, x - y) = (x, y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [vietaFlat_apply, vietaSharp_apply] <;> ring

/-- Alternating `vietaSharp 1 ∘ vietaFlat 1` has order dividing 3 (a 6-step Vieta cycle) on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem vietaSharp_vietaFlat_one_iterate_three (z : ℤ × ℤ) :
    (vietaSharp 1 ∘ vietaFlat 1)^[3] z = z := by
  rcases z with ⟨x, y⟩
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  ext <;> simp [vietaFlat_apply, vietaSharp_apply]

/-- Solvability of $x^2 - x y + y^2 = q$ over $\mathbb{Z}$ is equivalent to representability of
$q$ in the form $c^2 + 3 d^2$. -/
theorem exists_vietaConic_one_iff_exists_sq_add_three_mul_sq (q : ℤ) :
    (∃ x y : ℤ, vietaConic 1 q x y) ↔ ∃ c d : ℤ, c ^ 2 + 3 * d ^ 2 = q := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [vietaConic_iff] at h
    rcases Int.even_or_odd y with ⟨d, rfl⟩ | hy_odd
    · exact ⟨x - d, d, by linarith⟩
    · rcases Int.even_or_odd x with ⟨d, rfl⟩ | hx_odd
      · exact ⟨y - d, d, by linarith⟩
      · obtain ⟨c, hc⟩ : Even (x + y) := hx_odd.add_odd hy_odd
        obtain ⟨d, hd⟩ : Even (x - y) := hx_odd.sub_odd hy_odd
        have hc' : x + y = 2 * c := by omega
        have hd' : x - y = 2 * d := by omega
        refine ⟨c, d, ?_⟩
        have h4 : 4 * (c ^ 2 + 3 * d ^ 2) = 4 * q := by
          calc
            4 * (c ^ 2 + 3 * d ^ 2) = (2 * c) ^ 2 + 3 * (2 * d) ^ 2 := by ring
            _ = (x + y) ^ 2 + 3 * (x - y) ^ 2 := by rw [← hc', ← hd']
            _ = 4 * (x ^ 2 - x * y + y ^ 2) := by ring
            _ = 4 * q := by linarith
        omega
  · rintro ⟨c, d, rfl⟩
    exact ⟨c + d, 2 * d, by rw [vietaConic_iff]; ring⟩

private lemma legendreSym_three_eq_one_of_mod_three_eq_one {p : ℕ}
    (hp3 : p % 3 = 1) : legendreSym 3 p = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_zmod : ((p : ℤ) : ZMod 3) = 1 := by
    norm_cast; rw [← ZMod.natCast_mod, hp3, Nat.cast_one]
  refine (legendreSym.eq_one_iff 3 ?_).mpr ⟨1, ?_⟩
  · rw [hp_zmod]; exact one_ne_zero
  · rw [hp_zmod, one_mul]

private lemma not_isSquare_two_zmod_three : ¬ IsSquare (2 : ZMod 3) := by decide

private lemma legendreSym_three_eq_neg_one_of_mod_three_eq_two {p : ℕ}
    (hp3 : p % 3 = 2) : legendreSym 3 p = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_zmod : ((p : ℤ) : ZMod 3) = 2 := by
    norm_cast; rw [← ZMod.natCast_mod, hp3]; rfl
  refine (legendreSym.eq_neg_one_iff 3).mpr ?_
  rw [hp_zmod]; exact not_isSquare_two_zmod_three

private lemma natCard_sq_sub_self_add_one_prime {p : ℕ} (hp : p.Prime) :
    (Nat.card {x : ZMod p // x ^ 2 - x + 1 = 0} : ℤ) = 1 + legendreSym 3 p := by
  have hnot9 : ¬ 9 ∣ p := by
    intro h9
    have hp3 : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (dvd_trans ⟨3, rfl⟩ h9)).symm
    subst hp3; omega
  rw [TauCeti.ZMod.natCard_sq_sub_self_add_one_eq_zero p, ite_eq_right_iff.mpr (by tauto),
    hp.primeFactors, Finset.prod_singleton]

private lemma dvd_both_of_dvd_vietaConic_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card {t : ZMod p // t ^ 2 - t + 1 = 0} = 0 := by
    have hz := natCard_sq_sub_self_add_one_prime hp
    rw [legendreSym_three_eq_neg_one_of_mod_three_eq_two hp3] at hz; omega
  have hempty : IsEmpty {t : ZMod p // t ^ 2 - t + 1 = 0} := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact Nat.card_pos.ne' hcard
  have hzmod : (x : ZMod p) ^ 2 - (x : ZMod p) * (y : ZMod p) + (y : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy_ne
    refine hempty.false ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
    have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne
    have hmul : ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 - (x : ZMod p) * (y : ZMod p)⁻¹ + 1 =
        ((x : ZMod p) ^ 2 - (x : ZMod p) * (y : ZMod p) + (y : ZMod p) ^ 2) *
          ((y : ZMod p) ^ 2)⁻¹ := by
      field_simp
    rw [hmul, hzmod, zero_mul]
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, mul_zero, sub_zero, zero_pow two_ne_zero, add_zero] at hzmod
    exact eq_zero_of_pow_eq_zero hzmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0⟩

private lemma even_padicValNat_of_vietaConic_one {q p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hq : q ≠ 0) (hsol : ∃ x y : ℤ, vietaConic 1 (q : ℤ) x y) :
    Even (padicValNat p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    by_cases hpq : p ∣ q
    · obtain ⟨x, y, h⟩ := hsol
      rw [vietaConic_iff, one_mul] at h
      have hdvd : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
        rw [h]
        exact Int.natCast_dvd_natCast.mpr hpq
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_both_of_dvd_vietaConic_one hp hp3 hdvd
      have hq_eq : (p : ℤ) ^ 2 * (a ^ 2 - a * b + b ^ 2) = q := by linarith
      have hab_nonneg : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
        nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
      obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le hab_nonneg
      have hqq' : q = p ^ 2 * q' := by
        zify
        rw [← hq', hq_eq]
      have hq'_ne : q' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hqq'
        exact hq hqq'
      have hq'_lt : q' < q := by
        have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
        nlinarith [Nat.pos_of_ne_zero hq'_ne]
      have heven' : Even (padicValNat p q') :=
        ih q' hq'_lt hp hp3 hq'_ne ⟨a, b, by rw [vietaConic_iff, one_mul, hq']⟩
      rw [hqq', Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hq'_ne 2]
      rw [Nat.padicValNat_def] at heven'
      exact heven'.add even_two
    · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpq]
      exact Even.zero

private lemma int_mod_rep_half {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ∃ u a : ℤ, x = u + (m : ℤ) * a ∧ 2 * |u| ≤ m := by
  set r : ℤ := x % (m : ℤ)
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hm_pos)
  have hrm : r < m := Int.emod_lt_of_pos x hm_pos
  have hdiv : (m : ℤ) * (x / (m : ℤ)) + r = x := Int.mul_ediv_add_emod x m
  by_cases hle : 2 * r ≤ m
  · exact ⟨r, x / (m : ℤ), by linarith, by rw [abs_of_nonneg hr0]; exact hle⟩
  · exact ⟨r - m, x / (m : ℤ) + 1, by linarith, by rw [abs_of_nonpos (by linarith)]; linarith⟩

private lemma exists_eisensteinNorm_prime_of_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) : ∃ z : QuadraticAlgebra ℤ (-1) 1, z.norm = p := by
  have hcard : 0 < Nat.card {x : ZMod p // x ^ 2 - x + 1 = 0} := by
    have hz := natCard_sq_sub_self_add_one_prime hp
    rw [legendreSym_three_eq_one_of_mod_three_eq_one hp3] at hz; omega
  obtain ⟨⟨r, hr⟩⟩ := Nat.card_pos_iff.mp hcard
  have : Fact p.Prime := ⟨hp⟩
  set t : ℕ := r.val
  have ht_pos : 0 < t := by
    by_contra h0
    have hr0 : r = 0 := by rw [← ZMod.natCast_zmod_val r]; simp [t, show t = 0 by omega]
    rw [hr0] at hr; simp at hr
  have hdvd : (p : ℤ) ∣ (t : ℤ) ^ 2 - (t : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa [t] using hr
  obtain ⟨m, hm⟩ := hdvd
  have ht_le : (t : ℤ) ≤ p - 1 := by have := r.val_lt; omega
  have hm_pos : 0 < m := by nlinarith [show (0 : ℤ) < p by exact_mod_cast hp.pos]
  have hm_lt : m < p := by
    nlinarith [show (1 : ℤ) ≤ t by omega, show (2 : ℤ) ≤ p by exact_mod_cast hp.two_le]
  obtain ⟨m0, hm0⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm_pos)
  subst hm0
  suffices hdesc : ∀ k : ℕ, 0 < k → k < p →
      (∃ z : QuadraticAlgebra ℤ (-1) 1, z.norm = (k : ℤ) * p) →
      ∃ z : QuadraticAlgebra ℤ (-1) 1, z.norm = p from
    hdesc m0 (by omega) (by omega)
      ⟨⟨(t : ℤ), -1⟩, by rw [QuadraticAlgebra.norm_def]; linarith⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rintro hk_pos hk_lt ⟨⟨x, y⟩, hnorm⟩
    rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk_gt_one
    · exact ⟨⟨x, y⟩, by simpa using hnorm⟩
    · obtain ⟨u, a, hx_eq, hu_bd⟩ := int_mod_rep_half hk_pos x
      obtain ⟨v, b, hy_eq, hv_bd⟩ := int_mod_rep_half hk_pos y
      set w : QuadraticAlgebra ℤ (-1) 1 := ⟨u, v⟩
      have hnorm_xy : x ^ 2 + x * y + y ^ 2 = (k : ℤ) * p := by
        rw [QuadraticAlgebra.norm_def] at hnorm; linarith
      have hw_norm_eq : w.norm = u ^ 2 + u * v + v ^ 2 := by
        simp [w, QuadraticAlgebra.norm_def]; ring
      have hdvd_w : (k : ℤ) ∣ w.norm := by
        rw [hw_norm_eq]
        refine ⟨p - (2 * a * u + a * v + b * u + 2 * b * v +
          (k : ℤ) * (a ^ 2 + a * b + b ^ 2)), ?_⟩
        rw [hx_eq, hy_eq] at hnorm_xy; linarith
      obtain ⟨k', hk'⟩ := hdvd_w
      have hw_pos : 0 < w.norm := by
        have h4w : 4 * w.norm = (2 * u + v) ^ 2 + 3 * v ^ 2 := by rw [hw_norm_eq]; ring
        have hw_ge0 : 0 ≤ w.norm := by linarith [sq_nonneg (2 * u + v), sq_nonneg v]
        rcases eq_or_lt_of_le hw_ge0 with hw0 | hw_pos
        · have hv0 : v = 0 := by nlinarith [sq_nonneg (2 * u + v)]
          have hu0 : u = 0 := by nlinarith [hv0]
          rw [hu0, zero_add] at hx_eq; rw [hv0, zero_add] at hy_eq
          have hk2 : (k : ℤ) ^ 2 * (a ^ 2 + a * b + b ^ 2) = (k : ℤ) * p := by
            rw [hx_eq, hy_eq] at hnorm_xy; linarith
          have hab_ge0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
            have h4ab : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
            linarith [sq_nonneg (2 * a + b), sq_nonneg b]
          have hk_ne : (k : ℤ) ≠ 0 := by omega
          have hk_dvd_p : k ∣ p := ⟨(a ^ 2 + a * b + b ^ 2).natAbs, by
            zify; rw [abs_of_nonneg hab_ge0]
            exact mul_left_cancel₀ hk_ne (by linear_combination -hk2)⟩
          rcases hp.eq_one_or_self_of_dvd k hk_dvd_p with h1 | hp_eq <;> omega
        · exact hw_pos
      have hw_lt : w.norm < (k : ℤ) ^ 2 := by
        have hu2 : 4 * u ^ 2 ≤ (k : ℤ) ^ 2 := by
          have : (2 * |u|) ^ 2 ≤ (k : ℤ) ^ 2 := by gcongr
          rw [mul_pow, sq_abs] at this; linarith
        have hv2 : 4 * v ^ 2 ≤ (k : ℤ) ^ 2 := by
          have : (2 * |v|) ^ 2 ≤ (k : ℤ) ^ 2 := by gcongr
          rw [mul_pow, sq_abs] at this; linarith
        have huv : 4 * |u| * |v| ≤ (k : ℤ) ^ 2 := by
          have hmul : (2 * |u|) * (2 * |v|) ≤ (k : ℤ) * (k : ℤ) :=
            mul_le_mul hu_bd hv_bd (by positivity) (by omega)
          linarith
        have h4w : 4 * w.norm ≤ 4 * u ^ 2 + 4 * |u| * |v| + 4 * v ^ 2 := by
          rw [hw_norm_eq]; linarith [le_abs_self (u * v), abs_mul u v]
        nlinarith [show (0 : ℤ) < k by omega]
      have hk'_pos : 0 < k' := by nlinarith [show (0 : ℤ) < k by omega]
      have hk'_lt : k' < k := by nlinarith [show (0 : ℤ) < k by omega]
      obtain ⟨k0, hk0⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk'_pos)
      subst hk0
      let r : QuadraticAlgebra ℤ (-1) 1 := ⟨a, b⟩
      let z' : QuadraticAlgebra ℤ (-1) 1 := (k0 : QuadraticAlgebra ℤ (-1) 1) + r * star w
      have hz_eq :
          (⟨x, y⟩ : QuadraticAlgebra ℤ (-1) 1) = w + (k : QuadraticAlgebra ℤ (-1) 1) * r := by
        ext <;> simp [w, r, hx_eq, hy_eq]
      have hmul : (⟨x, y⟩ : QuadraticAlgebra ℤ (-1) 1) * star w =
          (k : QuadraticAlgebra ℤ (-1) 1) * z' := by
        rw [hz_eq, add_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hk']
        ext <;> simp [z'] <;> ring
      have hnorm_mul : ((⟨x, y⟩ : QuadraticAlgebra ℤ (-1) 1) * star w).norm =
          ((k : QuadraticAlgebra ℤ (-1) 1) * z').norm := congrArg QuadraticAlgebra.norm hmul
      rw [map_mul, map_mul, QuadraticAlgebra.norm_star, QuadraticAlgebra.norm_natCast, hnorm,
        hk'] at hnorm_mul
      have hk_ne : (k : ℤ) ≠ 0 := by omega
      have hz'_norm : z'.norm = (k0 : ℤ) * p :=
        mul_left_cancel₀ (pow_ne_zero 2 hk_ne) (by linear_combination -hnorm_mul)
      have hk0_lt : k0 < k := by exact_mod_cast hk'_lt
      have hk0_pos : 0 < k0 := by exact_mod_cast hk'_pos
      exact ih k0 hk0_lt hk0_pos (lt_trans hk0_lt hk_lt) ⟨z', hz'_norm⟩

private lemma exists_eisensteinNorm_of_primeFactors {b : ℕ} (hb : b ≠ 0)
    (hmod : ∀ p ∈ b.primeFactors, p % 3 ≠ 2) :
    ∃ z : QuadraticAlgebra ℤ (-1) 1, z.norm = b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rcases eq_or_lt_of_le (by omega : 1 ≤ b) with rfl | hb1
    · exact ⟨1, by simp⟩
    · set p : ℕ := b.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ b := Nat.minFac_dvd b
      set n : ℕ := b / p
      have hbn : b = p * n := (Nat.mul_div_cancel' hdvd).symm
      have hn_ne : n ≠ 0 := by
        intro hn0
        rw [hn0, mul_zero] at hbn
        exact hb hbn
      have hn_lt : n < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) hp.one_lt
      have hp_mod : p % 3 ≠ 2 := hmod p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hb⟩)
      have hn_mod : ∀ q ∈ n.primeFactors, q % 3 ≠ 2 := by
        intro q hq
        exact hmod q (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq,
            dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hdvd), hb⟩)
      obtain ⟨zn, hzn⟩ := ih n hn_lt hn_ne hn_mod
      have hp_norm : ∃ zp : QuadraticAlgebra ℤ (-1) 1, zp.norm = p := by
        rcases Nat.lt_trichotomy (p % 3) 1 with h0 | h1 | h2
        · have hp_mod0 : p % 3 = 0 := Nat.lt_one_iff.mp h0
          have hp3 : p = 3 :=
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
              (Nat.dvd_of_mod_eq_zero hp_mod0)).symm
          rw [hp3]
          exact ⟨⟨1, 1⟩, by simp [QuadraticAlgebra.norm_def]⟩
        · exact exists_eisensteinNorm_prime_of_mod_three_eq_one hp h1
        · exact False.elim (hp_mod (by omega))
      obtain ⟨zp, hzp⟩ := hp_norm
      exact ⟨zp * zn, by rw [map_mul, hzp, hzn, hbn, Nat.cast_mul]⟩

/-- Prime-factorization criterion for $x^2 - x y + y^2 = q$ ($q \in \mathbb{N}$): an integral
solution exists if and only if every prime factor $p \equiv 2 \pmod{3}$ of $q$ divides $q$ with an
even $p$-adic valuation. -/
theorem exists_vietaConic_one_iff (q : ℕ) :
    (∃ x y : ℤ, vietaConic 1 (q : ℤ) x y) ↔
      ∀ p ∈ q.primeFactors, p % 3 = 2 → Even (padicValNat p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨fun _ _ hp ↦ by simp at hp, fun _ ↦ ⟨0, 0, by simp [vietaConic_iff]⟩⟩
  refine ⟨fun hsol p hp hp3 ↦
      even_padicValNat_of_vietaConic_one (Nat.prime_of_mem_primeFactors hp) hp3 hq hsol,
    fun hmod ↦ ?_⟩
  obtain ⟨b, a, hb_pos, ha_pos, hab, hb_sf⟩ :=
    Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hq)
  have hb_mod : ∀ p ∈ b.primeFactors, p % 3 ≠ 2 := by
    intro p hp hp3
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_mem_q : p ∈ q.primeFactors := by
      rw [← hab]
      exact Nat.mem_primeFactors.mpr
        ⟨hpp, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (a ^ 2),
          by rw [hab]; exact hq⟩
    have heven := hmod p hp_mem_q hp3
    have hpadic : padicValNat p q = 2 * padicValNat p a + 1 := by
      have : Fact p.Prime := ⟨hpp⟩
      have hb1 : multiplicity p b = 1 := by
        rw [Nat.multiplicity_eq_factorization hpp,
          Nat.factorization_eq_one_of_squarefree hb_sf hpp (Nat.dvd_of_mem_primeFactors hp)]
      rw [← hab, Nat.padicValNat_def, Nat.padicValNat_def,
        Nat.multiplicity_mul (pow_ne_zero 2 ha_pos.ne') hb_pos.ne', Nat.multiplicity_pow, hb1]
    rw [hpadic] at heven
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨zb, hzb⟩ := exists_eisensteinNorm_of_primeFactors hb_pos.ne' hb_mod
  refine ⟨(a : ℤ) * zb.re, -(a : ℤ) * zb.im, ?_⟩
  have hnorm : ((a : QuadraticAlgebra ℤ (-1) 1) * zb).norm = (q : ℤ) := by
    rw [map_mul, QuadraticAlgebra.norm_natCast, hzb, ← hab]
    push_cast
    ring
  rw [vietaConic_iff]
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] at hnorm
  linarith

/-- Characterization of $x^2 - 0 \cdot x y + y^2 = q$ as $x^2 + y^2 = q$. -/
theorem vietaConic_zero_iff (q x y : ℤ) :
    vietaConic 0 q x y ↔ x ^ 2 + y ^ 2 = q := by
  rw [vietaConic_iff]
  constructor <;> intro h <;> linarith

/-- Explicit 4-step closed cycle of alternating `vietaFlat 0` and `vietaSharp 0` jumps on
$x^2 + y^2 = q$. -/
theorem vietaConic_zero_cycle (A B : ℤ) :
    vietaFlat 0 (A, B) = (-A, B) ∧
      vietaSharp 0 (-A, B) = (-A, -B) ∧
      vietaFlat 0 (-A, -B) = (A, -B) ∧
      vietaSharp 0 (A, -B) = (A, B) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [vietaFlat_apply, vietaSharp_apply]

/-- Cardinality of the 4-step Vieta orbit `{(A, B), (-A, B), (-A, -B), (A, -B)}` on
$x^2 + y^2 = q$: 4 distinct points when $A \ne 0$ and $B \ne 0$, collapsing to 2 points when
exactly one coordinate is $0$, and 1 point at $(0, 0)$. -/
theorem vietaConic_zero_cycle_card (A B : ℤ) :
    ({(A, B), (-A, B), (-A, -B), (A, -B)} : Finset (ℤ × ℤ)).card =
      if A = 0 ∧ B = 0 then 1 else if A = 0 ∨ B = 0 then 2 else 4 := by
  by_cases hA : A = 0 <;> by_cases hB : B = 0
  · subst hA; subst hB; simp
  · subst hA
    have hne : ((0 : ℤ), B) ≠ (0, -B) := by simp [eq_neg_iff_add_eq_zero]; omega
    simp [Finset.card_pair hne, hB]
  · subst hB
    have hne : (-A, (0 : ℤ)) ≠ (A, 0) := by simp; omega
    simp [hA, Finset.card_pair hne]
  · simp only [hA, hB, false_and, or_self, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp <;> omega

/-- Alternating `vietaSharp 0 ∘ vietaFlat 0` has order dividing 2 (a 4-step Vieta cycle) on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem vietaSharp_vietaFlat_zero_iterate_two (z : ℤ × ℤ) :
    (vietaSharp 0 ∘ vietaFlat 0)^[2] z = z := by
  rcases z with ⟨x, y⟩
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  ext <;> simp [vietaFlat_apply, vietaSharp_apply]

/-- Prime-factorization criterion for $x^2 + y^2 = q$ ($q \in \mathbb{N}$): an integral solution
exists if and only if every prime factor $p \equiv 3 \pmod{4}$ of $q$ has an even $p$-adic
valuation. -/
theorem exists_vietaConic_zero_iff (q : ℕ) :
    (∃ x y : ℤ, vietaConic 0 (q : ℤ) x y) ↔
      ∀ p ∈ q.primeFactors, p % 4 = 3 → Even (padicValNat p q) := by
  rw [← Nat.eq_sq_add_sq_iff]
  refine ⟨?_, fun ⟨x, y, h⟩ ↦ ⟨x, y, by rw [vietaConic_zero_iff]; exact_mod_cast h.symm⟩⟩
  rintro ⟨x, y, h⟩; rw [vietaConic_zero_iff] at h
  exact ⟨x.natAbs, y.natAbs, by zify; simpa [sq_abs] using h.symm⟩

/-- Negating $p$ transforms $x^2 - p x y + y^2 = q$ via $(x, y) \mapsto (x, -y)$. -/
theorem vietaConic_neg_p_iff (p q x y : ℤ) :
    vietaConic p q x y ↔ vietaConic (-p) q x (-y) := by
  rw [vietaConic_iff, vietaConic_iff]; constructor <;> intro h <;> linarith

/-- When $p < 0$ and $(x, y)$ is a positive integral solution of $x^2 - p x y + y^2 = q$,
necessarily $q > 0$. -/
theorem vietaConic_pos_q_of_neg_p_of_pos {p q x y : ℤ} (hp : p < 0) (hx : 0 < x) (hy : 0 < y)
    (h : vietaConic p q x y) : 0 < q := by
  rw [vietaConic_iff] at h
  have hxy : 0 < (-p) * x * y := mul_pos (mul_pos (by omega) hx) hy
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Counterexamples showing that $p < 0$ does not force $q > 0$ on $x^2 - p x y + y^2 = q$ over
all integers (`vieta-buq.tex`, line 370): $(x, y) = (1, -1)$ gives $q = -1 < 0$ at $p = -3$, and
$(x, y) = (0, 0)$ gives $q = 0$ at $p = -2$. -/
theorem vietaConic_neg_p_nonpos_q_counterexample :
    ((-3 : ℤ) < 0 ∧ ¬ (0 : ℤ) < -1 ∧ vietaConic (-3) (-1) 1 (-1)) ∧
      ((-2 : ℤ) < 0 ∧ ¬ (0 : ℤ) < 0 ∧ vietaConic (-2) 0 0 0) := by
  simp [vietaConic_iff]

/-! ### Theorem `\label{Thpq}`: $3 - p \le q < 0$ and $q = 2 - p$ -/

private lemma vietaConic_same_sign_of_neg {p q x y : ℤ} (hp : 0 < p) (hq : q < 0)
    (h : vietaConic p q x y) : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  rw [vietaConic_iff] at h
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · exact Or.inr ⟨hx_neg, hy_neg⟩
    · nlinarith
    · have hmul : 0 ≤ p * (-x * y) := mul_nonneg (le_of_lt hp) (by nlinarith)
      nlinarith [sq_nonneg x, sq_nonneg y]
  · nlinarith
  · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hmul : 0 ≤ p * (x * -y) := mul_nonneg (le_of_lt hp) (by nlinarith)
      nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith
    · exact Or.inl ⟨hx_pos, hy_pos⟩

private lemma thpq_descent_step {p q x y : ℤ} (hp : 3 ≤ p) (hq_ge : 2 - p ≤ q) (hq_neg : q < 0)
    (hx : 0 < x) (hxy : x ≤ y) (h : vietaConic p q x y) :
    (x = 1 ∧ (y = 1 ∨ y = p - 1) ∧ q = 2 - p) ∨
      (0 < p * x - y ∧ p * x - y < x ∧ vietaConic p q x (p * x - y)) := by
  rw [vietaConic_iff] at h
  have hfac : (y - x) * (y - (p - 1) * x) = q - (2 - p) * x ^ 2 := by linarith
  by_cases hx1 : x = 1
  · subst hx1
    have hfac1 : (y - 1) * (y - (p - 1)) = q - (2 - p) := by linarith
    rcases eq_or_lt_of_le hq_ge with hq_eq | hq_gt
    · rw [← hq_eq, sub_self, mul_eq_zero] at hfac1
      refine Or.inl ⟨rfl, hfac1.elim (fun h1 ↦ Or.inl (sub_eq_zero.mp h1))
        fun h2 ↦ Or.inr (sub_eq_zero.mp h2), hq_eq.symm⟩
    · have hpos : 0 < (y - 1) * (y - (p - 1)) := by linarith
      have hy_gt : p - 1 < y := by
        by_contra hle; exact absurd hpos
          (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)))
      have hprod : y * (p * 1 - y) = 1 ^ 2 - q :=
        vietaSharp_root_mul (p := p) (q := q) (z := (1, y)) (by rw [vietaConic_iff]; linarith)
      have hy_pos : 0 < y := by omega
      nlinarith
  · have hx2 : 2 ≤ x := by omega
    have hx2_sq : 4 ≤ x ^ 2 := by nlinarith
    have h2p_neg : 2 - p ≤ -1 := by omega
    have hbound : (2 - p) * x ^ 2 < 2 - p := by nlinarith
    have hpos : 0 < (y - x) * (y - (p - 1) * x) := by linarith
    have hy_gt : (p - 1) * x < y := by
      by_contra hle; exact absurd hpos
        (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)))
    set y' : ℤ := p * x - y
    have hsol' : vietaConic p q x y' :=
      (vietaConic_vietaSharp_iff (p := p) (q := q) (z := (x, y))).mpr
        (by rw [vietaConic_iff]; linarith)
    have hprod : y * y' = x ^ 2 - q :=
      vietaSharp_root_mul (p := p) (q := q) (z := (x, y)) (by rw [vietaConic_iff]; linarith)
    have hy_pos : 0 < y := by omega
    have hy'_pos : 0 < y' := by nlinarith [sq_nonneg x]
    have hx_mul : (p - 1) * x = p * x - x := by ring
    exact Or.inr ⟨hy'_pos, by omega, hsol'⟩

/-- Non-existence of integral solutions to $x^2 - p x y + y^2 = q$ for $p > 0$ and
$3 - p \le q < 0$. -/
theorem theorem_Thpq_part1 {p q x y : ℤ} (hp : 0 < p) (hq_ge : 3 - p ≤ q) (hq_neg : q < 0) :
    ¬ vietaConic p q x y := by
  intro hsol
  have hp3 : 3 ≤ p := by omega
  suffices hpos :
      ∀ s : ℕ, ∀ a b : ℤ, 0 < a → 0 < b → a + b = s → ¬ vietaConic p q a b by
    rcases vietaConic_same_sign_of_neg hp hq_neg hsol with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x + y)
      exact hpos s x y hx hy hs hsol
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -x + -y)
      exact hpos s (-x) (-y) (by omega) (by omega) hs (vietaConic_neg hsol)
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha hb hsum hab
    have hstep : ∀ u v : ℤ, 0 < u → u ≤ v → u + v = s → ¬ vietaConic p q u v := by
      intro u v hu huv huv_sum huv_sol
      rcases thpq_descent_step hp3 (by omega) hq_neg hu huv huv_sol with
        ⟨_, _, hq_eq⟩ | ⟨hv'_pos, hv'_lt, huv'_sol⟩
      · omega
      · obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ u + (p * u - v))
        exact ih s' (by omega) u (p * u - v) hu hv'_pos hs' huv'_sol
    rcases le_total a b with hab_le | hba_le
    · exact hstep a b ha hab_le hsum hab
    · exact hstep b a hb hba_le (by omega) (vietaConic_symm hab)

/-- Nonnegative-index Vieta sequence for $x^2 - p x y + y^2 = 2 - p$, defined by $a_0 = 1$,
$a_1 = 1$, and $a_{n+2} = p a_{n+1} - a_n$. -/
def thpqSeqNat (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => p * thpqSeqNat p (n + 1) - thpqSeqNat p n

/-- Bidirectional Vieta-jumping sequence $(a_n)_{n \in \mathbb{Z}}$ for $x^2 - p x y + y^2 = 2 - p$,
with $a_0 = 1$, $a_1 = 1$, and $a_{n+2} = p a_{n+1} - a_n$ for all $n \in \mathbb{Z}$. -/
def thpqSeq (p : ℤ) : ℤ → ℤ
  | Int.ofNat n => thpqSeqNat p n
  | Int.negSucc n => thpqSeqNat p (n + 2)

/-- Evaluation `thpqSeq p 0 = 1`. -/
@[simp, grind =]
theorem thpqSeq_zero (p : ℤ) : thpqSeq p 0 = 1 := rfl

/-- Evaluation `thpqSeq p 1 = 1`. -/
@[simp, grind =]
theorem thpqSeq_one (p : ℤ) : thpqSeq p 1 = 1 := rfl

/-- Evaluation `thpqSeq p 2 = p - 1`. -/
@[simp, grind =]
theorem thpqSeq_two (p : ℤ) : thpqSeq p 2 = p - 1 := by
  change p * 1 - 1 = p - 1; ring

/-- Evaluation `thpqSeq p 3 = p ^ 2 - p - 1`. -/
@[simp, grind =]
theorem thpqSeq_three (p : ℤ) : thpqSeq p 3 = p ^ 2 - p - 1 := by
  change p * (p * 1 - 1) - 1 = p ^ 2 - p - 1; ring

/-- Evaluation `thpqSeq p 4 = p ^ 3 - p ^ 2 - 2 * p + 1`. -/
@[simp, grind =]
theorem thpqSeq_four (p : ℤ) : thpqSeq p 4 = p ^ 3 - p ^ 2 - 2 * p + 1 := by
  change p * (p * (p * 1 - 1) - 1) - (p * 1 - 1) = p ^ 3 - p ^ 2 - 2 * p + 1; ring

/-- Evaluation `thpqSeq p (-1) = p - 1`. -/
@[simp, grind =]
theorem thpqSeq_neg_one (p : ℤ) : thpqSeq p (-1) = p - 1 := by
  change p * 1 - 1 = p - 1; ring

/-- Two-step linear recurrence $a_{n+2} = p a_{n+1} - a_n$ for `thpqSeq p` across all
$n \in \mathbb{Z}$. -/
theorem thpqSeq_rec (p n : ℤ) :
    thpqSeq p (n + 2) = p * thpqSeq p (n + 1) - thpqSeq p n := by
  cases n with
  | ofNat k =>
    change thpqSeqNat p (k + 2) = p * thpqSeqNat p (k + 1) - thpqSeqNat p k; rfl
  | negSucc k =>
    rcases k with _ | _ | k
    · change (1 : ℤ) = p * 1 - (p * 1 - 1); ring
    · change (1 : ℤ) = p * (p * 1 - 1) - (p * (p * 1 - 1) - 1); ring
    · change thpqSeqNat p (k + 2) = p * thpqSeqNat p (k + 3) - thpqSeqNat p (k + 4)
      have hrec : thpqSeqNat p (k + 4) = p * thpqSeqNat p (k + 3) - thpqSeqNat p (k + 2) := rfl
      linarith

/-- Reflection symmetry $a_{-n} = a_{n+1}$ of `thpqSeq p` for all $n \in \mathbb{Z}$. -/
theorem thpqSeq_neg (p n : ℤ) :
    thpqSeq p (-n) = thpqSeq p (n + 1) := by
  cases n with
  | ofNat k => cases k <;> rfl
  | negSucc k => cases k <;> rfl

/-- Determinant identity $a_n a_{n+2} = a_{n+1}^2 - (2 - p)$ for `thpqSeq p`. -/
theorem thpqSeq_mul_add_two (p n : ℤ) :
    thpqSeq p n * thpqSeq p (n + 2) = thpqSeq p (n + 1) ^ 2 - (2 - p) := by
  have hdet := recSeq_det_const (thpqSeq_rec p) n
  simp at hdet
  linarith

/-- Consecutive terms $(a_n, a_{n+1})$ of `thpqSeq p` lie on $x^2 - p x y + y^2 = 2 - p$. -/
theorem vietaConic_thpqSeq (p n : ℤ) :
    vietaConic p (2 - p) (thpqSeq p n) (thpqSeq p (n + 1)) := by
  rw [vietaConic_iff]
  linear_combination -(thpqSeq_mul_add_two p n) + thpqSeq p n * thpqSeq_rec p n

/-- Horizontal Vieta jumping advances $(a_n, a_{n+1})$ along `thpqSeq p` to
$(a_{n+2}, a_{n+1})$. -/
theorem vietaFlat_thpqSeq (p n : ℤ) :
    vietaFlat p (thpqSeq p n, thpqSeq p (n + 1)) =
      (thpqSeq p (n + 2), thpqSeq p (n + 1)) := by
  simp [vietaFlat_apply, thpqSeq_rec]

/-- Vertical Vieta jumping advances $(a_{n+1}, a_n)$ along `thpqSeq p` to
$(a_{n+1}, a_{n+2})$. -/
theorem vietaSharp_thpqSeq (p n : ℤ) :
    vietaSharp p (thpqSeq p (n + 1), thpqSeq p n) =
      (thpqSeq p (n + 1), thpqSeq p (n + 2)) := by
  simp [vietaSharp_apply, thpqSeq_rec]

/-- Explicit Vieta jumping links along the first-quadrant chain on $x^2 - p x y + y^2 = 2 - p$
through $(1, 1)$ and $(1, p - 1)$. -/
theorem thpqSeq_chain_steps (p : ℤ) :
    vietaFlat p (1, 1) = (p - 1, 1) ∧ vietaSharp p (1, 1) = (1, p - 1) ∧
      vietaFlat p (1, p - 1) = (p ^ 2 - p - 1, p - 1) ∧
      vietaSharp p (p ^ 2 - p - 1, p - 1) = (p ^ 2 - p - 1, p ^ 3 - p ^ 2 - 2 * p + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [vietaFlat_apply, vietaSharp_apply] <;> ring

private lemma in_thpq_of_pos {p x y : ℤ} (hp : 3 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (h : vietaConic p (2 - p) x y) :
    ∃ n : ℤ, x = thpqSeq p n ∧ y = thpqSeq p (n + 1) := by
  suffices hdesc :
      ∀ s : ℕ, ∀ a b : ℤ, 0 < a → 0 < b → a + b = s → vietaConic p (2 - p) a b →
        ∃ n : ℤ, a = thpqSeq p n ∧ b = thpqSeq p (n + 1) by
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x + y)
    exact hdesc s x y hx hy hs h
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha hb hsum hab
    have hle_step : ∀ u v : ℤ, 0 < u → u ≤ v → u + v = s → vietaConic p (2 - p) u v →
        ∃ n : ℤ, u = thpqSeq p n ∧ v = thpqSeq p (n + 1) := by
      intro u v hu huv huv_sum huv_sol
      rcases thpq_descent_step hp (le_refl (2 - p)) (by omega) hu huv huv_sol with
        ⟨rfl, hy_eq, _⟩ | ⟨hv'_pos, hv'_lt, huv'_sol⟩
      · exact hy_eq.elim (fun h ↦ ⟨0, by simp, by simp [h]⟩)
          fun h ↦ ⟨1, by simp, by simp [h]⟩
      · obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ u + (p * u - v))
        obtain ⟨n, hn1, hn2⟩ := ih s' (by omega) u (p * u - v) hu hv'_pos hs' huv'_sol
        refine ⟨1 - n, ?_, ?_⟩
        · rw [show (1 - n : ℤ) = -(n - 1) by ring, thpqSeq_neg, show (n - 1 : ℤ) + 1 = n by ring]
          exact hn1
        · rw [show (1 - n + 1 : ℤ) = -(n - 2) by ring, thpqSeq_neg,
            show (n - 2 : ℤ) + 1 = n - 1 by ring]
          have hrec := thpqSeq_rec p (n - 1)
          rw [show (n - 1 : ℤ) + 2 = n + 1 by ring,
            show (n - 1 : ℤ) + 1 = n by ring, ← hn1] at hrec
          linarith
    rcases le_total a b with hab_le | hba_le
    · exact hle_step a b ha hab_le hsum hab
    · obtain ⟨n, hn1, hn2⟩ := hle_step b a hb hba_le (by omega) (vietaConic_symm hab)
      exact ⟨-n, by rw [thpqSeq_neg]; exact hn2,
        by rw [show (-n + 1 : ℤ) = -(n - 1) by ring, thpqSeq_neg,
            show (n - 1 : ℤ) + 1 = n by ring]; exact hn1⟩

/-- Classification of all integral points on $x^2 - p x y + y^2 = 2 - p$ for $p \ge 3$: they
are precisely the consecutive pairs $(a_n, a_{n+1})$ of `thpqSeq p` and their third-quadrant
negations $(-a_n, -a_{n+1})$. -/
theorem theorem_Thpq_part2 {p x y : ℤ} (hp : 3 ≤ p) :
    vietaConic p (2 - p) x y ↔
      ∃ n : ℤ,
        (x = thpqSeq p n ∧ y = thpqSeq p (n + 1)) ∨
          (x = -thpqSeq p n ∧ y = -thpqSeq p (n + 1)) := by
  constructor
  · intro hsol
    rcases vietaConic_same_sign_of_neg (by omega) (by omega) hsol with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨n, hn1, hn2⟩ := in_thpq_of_pos hp hx hy hsol
      exact ⟨n, Or.inl ⟨hn1, hn2⟩⟩
    · obtain ⟨n, hn1, hn2⟩ := in_thpq_of_pos hp (by omega) (by omega) (vietaConic_neg hsol)
      exact ⟨n, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact vietaConic_thpqSeq p n
    · exact vietaConic_neg (vietaConic_thpqSeq p n)

/-- Explicit 6-point classification of $x^2 - x y + y^2 = 1$ (the $p = 1, q = 2 - p = 1$ boundary
case). -/
theorem vietaConic_one_one_iff (x y : ℤ) :
    vietaConic 1 1 x y ↔
      (x, y) = (1, 1) ∨ (x, y) = (1, 0) ∨ (x, y) = (0, -1) ∨
        (x, y) = (-1, -1) ∨ (x, y) = (-1, 0) ∨ (x, y) = (0, 1) := by
  rw [vietaConic_one_iff]
  constructor
  · intro h
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x - y)]
    have hy_cases : y = -1 ∨ y = 0 ∨ y = 1 := by
      have : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases hy_cases with rfl | rfl | rfl
    · rcases mul_eq_zero.mp (by linarith : x * (x + 1) = 0) with rfl | hx
      · simp
      · rw [show x = -1 by linarith]; simp
    · rcases mul_eq_zero.mp (by linarith : (x - 1) * (x + 1) = 0) with hx | hx
      · rw [show x = 1 by linarith]; simp
      · rw [show x = -1 by linarith]; simp
    · rcases mul_eq_zero.mp (by linarith : x * (x - 1) = 0) with rfl | hx
      · simp
      · rw [show x = 1 by linarith]; simp
  · rintro (h | h | h | h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> norm_num

private lemma thpqSeq_two_eq_one (n : ℤ) : thpqSeq 2 n = 1 := by
  have hnat : ∀ m : ℕ, thpqSeq 2 m = 1 ∧ thpqSeq 2 (m + 1) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 by push_cast; ring]
      linarith [thpqSeq_rec 2 m, ih.1, ih.2]
  cases n with
  | ofNat m => exact (hnat m).1
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring,
      thpqSeq_neg]
    exact (hnat (m + 1)).2

/-- Counterexamples $(0, 0)$ and $(2, 2)$ on $x^2 - 2 x y + y^2 = 0$, lying outside both the
`+thpqSeq 2` and `-thpqSeq 2` chains and showing why $p \ge 3$ is required in `\label{Thpq}`
Part 2. -/
theorem vietaConic_two_zero_counterexamples :
    vietaConic 2 0 0 0 ∧ vietaConic 2 0 2 2 ∧
      (∀ n : ℤ, ¬ ((0 = thpqSeq 2 n ∧ 0 = thpqSeq 2 (n + 1)) ∨
        (0 = -thpqSeq 2 n ∧ 0 = -thpqSeq 2 (n + 1)))) ∧
      (∀ n : ℤ, ¬ ((2 = thpqSeq 2 n ∧ 2 = thpqSeq 2 (n + 1)) ∨
        (2 = -thpqSeq 2 n ∧ 2 = -thpqSeq 2 (n + 1)))) := by
  refine ⟨by simp [vietaConic_iff], by simp [vietaConic_iff], ?_, ?_⟩ <;>
    intro n h <;> rw [thpqSeq_two_eq_one n, thpqSeq_two_eq_one (n + 1)] at h <;> omega

end Papers.arxiv_2601_15229
