module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Stumpenhusen, "On the Log-Concavity
   of the D'Arcais Polynomials for Normalised Functions", arXiv:2607.14961,
   https://arxiv.org/abs/2607.14961v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14961.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Representation of Diagonal-Offset D'Arcais Coefficients

This module formalizes Section 4.1 of Stumpenhusen (`arXiv:2607.14961`), establishing:
1. Discrete polynomial antidifferences (`exists_poly_of_diff_eq`, `exists_poly_of_diff_eq_from`),
   proving that a sequence $f : \mathbb{N} \to R$ whose backward differences $f(n) - f(n - 1)$
   agree with a polynomial $p_1$ of degree $d - 1 \ge 0$ and leading coefficient $L$ agrees with a
   polynomial $p_0$ of degree $d$ and leading coefficient $L / d$.
2. Exact closed-form solution of the auxiliary max-recurrence (`specialRecurrence`,
   `specialRecurrence_eq`): $a_n = n + \lfloor n / (\kappa - 1) \rfloor$ for $n \ge \kappa - 1$.
3. Polynomiality, degree bounds, and leading coefficients of $a_n^g(n - k) = c_k^g(n)$ for
   $n \ge k$ (`dArcaisRenormCoeff_sub_eq_of_eq_zero`, `exists_poly_dArcaisRenormCoeff_kappa_two`,
   `exists_poly_dArcaisRenormCoeff_of_nonneg`), including the exact leading coefficient
   $\frac{g(2)^k}{2^k k!}$ when $g(2) \ne 0$.

## Main declarations

- `exists_poly_of_diff_eq`, `exists_poly_of_diff_eq_from`: polynomial antidifference lemma with
  exact degree and leading-coefficient transformation.
- `specialRecurrence`, `specialRecurrence_eq`: auxiliary max-recurrence and its floor-quotient
  closed form.
- `dArcaisRenormCoeff_sub_diff`: fundamental finite-difference identity for $a_n^g(n - k)$.
- `dArcaisRenormCoeff_sub_eq_of_eq_zero`: constant evaluation when $g(m) = 0$ for all $m \ge 2$.
- `exists_poly_dArcaisRenormCoeff_kappa_two`: degree $2k$ and leading coefficient
  $\frac{g(2)^k}{2^k k!}$ when $g(2) \ne 0$ (without sign restrictions on $g$).
- `exists_poly_dArcaisRenormCoeff_of_nonneg`: degree bound $k + \lfloor k / (\kappa - 1) \rfloor$,
  exact degree equality whenever $(\kappa - 1) \mid k$, and non-negative leading coefficient for
  non-negative $g$.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.14961`):

- `\label{lem:DifferenceIsAPolynomial}` (Section 4.1): `exists_poly_of_diff_eq`,
  `exists_poly_of_diff_eq_from`.
- `\label{lem:SpecialRecurrenceSolution}` (Section 4.1): `specialRecurrence`,
  `specialRecurrence_eq`.
- `\label{prop:DegreeOfPolynomials}` (Section 4.1): `dArcaisRenormCoeff_sub_diff`,
  `dArcaisRenormCoeff_sub_eq_of_eq_zero`, `exists_poly_dArcaisRenormCoeff_kappa_two`,
  `exists_poly_dArcaisRenormCoeff_of_nonneg`.

## Formalization Notes

- `Proposition 4.3(a)`: for $\kappa \ge 3$ and
  $(\kappa - 1) \nmid k$ (e.g., $\kappa = 3$, $g = 1 + \delta_3$, $k = 1$), $a_n^g(n - k)$ can
  vanish identically so $\deg c_k^g(X) = 0 < k + \lfloor k / (\kappa - 1) \rfloor$; the sharp
  statement gives $\deg c_k^g(X) \le k + \lfloor k / (\kappa - 1) \rfloor$ with equality whenever
  $(\kappa - 1) \mid k$ (in particular, for all $k \in \mathbb{N}$ when $\kappa = 2$).
-/

@[expose] public section

namespace Papers.arxiv_2607_14961

open ArithmeticFunction Finset Nat Polynomial

/-! ### Discrete backward differences and polynomial antidifferences -/

section Antidifference

variable {R : Type*} [Field R] [CharZero R]

private lemma X_pow_sub_X_sub_one_pow_spec {d : ℕ} (hd : 1 ≤ d) :
    (Polynomial.X ^ d - (Polynomial.X - 1 : Polynomial R) ^ d) ≠ 0 ∧
      (Polynomial.X ^ d - (Polynomial.X - 1 : Polynomial R) ^ d).natDegree = d - 1 ∧
      (Polynomial.X ^ d - (Polynomial.X - 1 : Polynomial R) ^ d).leadingCoeff = (d : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    have h1 : (Polynomial.X ^ (0 + 1) - (Polynomial.X - 1 : Polynomial R) ^ (0 + 1)) = 1 := by
      simp
    rw [h1]
    simp
  | succ k ih =>
    obtain ⟨hne_k, hdeg_k, hlc_k⟩ := ih (by omega)
    set Dk : Polynomial R := Polynomial.X ^ (k + 1) - (Polynomial.X - 1 : Polynomial R) ^ (k + 1)
    set Mk : Polynomial R := (Polynomial.X - 1 : Polynomial R) ^ (k + 1)
    have hsplit : Polynomial.X ^ (k + 1 + 1) - (Polynomial.X - 1 : Polynomial R) ^ (k + 1 + 1) =
        Polynomial.X * Dk + Mk := by
      dsimp only [Dk, Mk]
      ring
    have hMk_monic : Mk.Monic := (Polynomial.monic_X_sub_C (1 : R)).pow (k + 1)
    have hX1 : (Polynomial.X - 1 : Polynomial R) = Polynomial.X - Polynomial.C 1 := by simp
    have hMk_deg : Mk.natDegree = k + 1 := by
      dsimp only [Mk]
      rw [hX1, (Polynomial.monic_X_sub_C (1 : R)).natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
    have hMk_coeff : Mk.coeff (k + 1) = 1 := by
      rw [← hMk_deg]
      exact hMk_monic.leadingCoeff
    have hdeg_k' : Dk.natDegree = k := by omega
    have hDk_coeff : Dk.coeff k = ((k + 1 : ℕ) : R) := by
      rw [← hdeg_k', Polynomial.coeff_natDegree, hlc_k, hdeg_k']
    have hXdk_deg : (Polynomial.X * Dk).natDegree ≤ k + 1 := by
      rw [Polynomial.natDegree_X_mul hne_k, hdeg_k]
      omega
    have hsum_deg_le : (Polynomial.X * Dk + Mk).natDegree ≤ k + 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hXdk_deg hMk_deg.le)
    have hcoeff_top : (Polynomial.X * Dk + Mk).coeff (k + 1) = ((k + 1 + 1 : ℕ) : R) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, hDk_coeff, hMk_coeff]
      push_cast
      ring
    have htop_ne : ((k + 1 + 1 : ℕ) : R) ≠ 0 :=
      (Nat.cast_ne_zero (R := R)).mpr (by omega)
    have hne_succ : Polynomial.X * Dk + Mk ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff_top
      exact htop_ne hcoeff_top.symm
    have hdeg_succ : (Polynomial.X * Dk + Mk).natDegree = k + 1 := by
      refine le_antisymm hsum_deg_le ?_
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact htop_ne)
    rw [hsplit]
    refine ⟨hne_succ, ?_, ?_⟩
    · rw [hdeg_succ]
      omega
    · rw [Polynomial.leadingCoeff, hdeg_succ, hcoeff_top]

private lemma exists_polyBackwardDiff_preimage (p : Polynomial R) :
    ∃ q : Polynomial R, q.eval 0 = 0 ∧ q - q.comp (Polynomial.X - 1) = p := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases hp0 : p = 0
    · subst hp0
      exact ⟨0, by simp, by simp⟩
    · set c : R := p.leadingCoeff * (((m + 1 : ℕ) : R)⁻¹)
      have hm1_ne : ((m + 1 : ℕ) : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
      set U : Polynomial R := Polynomial.X ^ (m + 1) - (Polynomial.X - 1 : Polynomial R) ^ (m + 1)
      set u : Polynomial R := c • U
      obtain ⟨_, hu_deg, hu_lc⟩ := X_pow_sub_X_sub_one_pow_spec (R := R) (d := m + 1) (by omega)
      have hu_sub : m + 1 - 1 = m := by omega
      have hu_deg' : U.natDegree = m := hu_deg.trans hu_sub
      change U.leadingCoeff = ((m + 1 : ℕ) : R) at hu_lc
      have hu_coeff_m' : U.coeff m = ((m + 1 : ℕ) : R) := by
        rw [← hu_deg', Polynomial.coeff_natDegree, hu_lc, hu_deg']
      have hu_coeff_m : u.coeff m = p.coeff m := by
        dsimp only [u, c]
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hu_coeff_m',
          mul_assoc, inv_mul_cancel₀ hm1_ne, mul_one, ← hdeg, Polynomial.coeff_natDegree]
      have hu_deg_le : u.natDegree ≤ m := by
        dsimp only [u]
        exact le_trans (Polynomial.natDegree_smul_le _ _) hu_deg'.le
      have hpu_deg_lt : (p - u).natDegree < m ∨ p - u = 0 := by
        by_cases hpu0 : p - u = 0
        · exact Or.inr hpu0
        · left
          refine (Polynomial.natDegree_lt_iff_degree_lt hpu0).mpr ?_
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro k hk
          rw [Polynomial.coeff_sub]
          rcases eq_or_lt_of_le hk with rfl | hlt
          · rw [hu_coeff_m, sub_self]
          · have hp_k : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hu_k : u.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hp_k, hu_k, sub_zero]
      obtain ⟨q', hq'0, hq'diff⟩ :
          ∃ q' : Polynomial R, q'.eval 0 = 0 ∧ q' - q'.comp (Polynomial.X - 1) = p - u := by
        rcases hpu_deg_lt with hlt | h0
        · exact ih (p - u).natDegree hlt (p - u) rfl
        · rw [h0]
          exact ⟨0, by simp, by simp⟩
      refine ⟨q' + c • Polynomial.X ^ (m + 1), ?_, ?_⟩
      · simp [hq'0]
      · have hcomp : (c • (Polynomial.X ^ (m + 1) : Polynomial R)).comp (Polynomial.X - 1) =
            c • (Polynomial.X - 1 : Polynomial R) ^ (m + 1) := by
          rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul]
        calc
          (q' + c • Polynomial.X ^ (m + 1)) -
              (q' + c • Polynomial.X ^ (m + 1)).comp (Polynomial.X - 1)
            = (q' - q'.comp (Polynomial.X - 1)) +
                (c • Polynomial.X ^ (m + 1) -
                  (c • (Polynomial.X ^ (m + 1) : Polynomial R)).comp (Polynomial.X - 1)) := by
              rw [Polynomial.add_comp]; ring
          _ = (p - u) + u := by
              rw [hq'diff, hcomp]
              dsimp only [u]
              rw [smul_sub]
          _ = p := sub_add_cancel p u

private lemma polyBackwardDiff_natDegree_le {s : Polynomial R} {m : ℕ} (hs : s.natDegree ≤ m) :
    (s - s.comp (Polynomial.X - 1)).natDegree ≤ m - 1 := by
  induction m generalizing s with
  | zero =>
    have hs0 : s.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero, Polynomial.degree_le_zero_iff] at hs0
    rw [hs0]
    simp
  | succ m ihm =>
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hsdecomp : s = s.eraseLead +
          Polynomial.C s.leadingCoeff * Polynomial.X ^ s.natDegree :=
        (Polynomial.eraseLead_add_C_mul_X_pow s).symm
      have hel_deg : s.eraseLead.natDegree ≤ m := by
        rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero s with hlt | h0
        · omega
        · simp [h0]
      have hsd : s - s.comp (Polynomial.X - 1) =
          (s.eraseLead - s.eraseLead.comp (Polynomial.X - 1)) +
            Polynomial.C s.leadingCoeff *
              (Polynomial.X ^ s.natDegree -
                (Polynomial.X - 1 : Polynomial R) ^ s.natDegree) := by
        conv_lhs => rw [hsdecomp]
        rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
        ring
      rw [hsd]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (ihm hel_deg) (by omega)
      · by_cases hsdeg0 : s.natDegree = 0
        · simp [hsdeg0]
        · obtain ⟨_, hdeg_s, _⟩ :=
            X_pow_sub_X_sub_one_pow_spec (R := R) (d := s.natDegree) (by omega)
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [hdeg_s]
          omega

private lemma polyBackwardDiff_degree_and_lc {q : Polynomial R} (hq : q ≠ 0)
    (hq1 : 1 ≤ q.natDegree) :
    (q - q.comp (Polynomial.X - 1)) ≠ 0 ∧
      (q - q.comp (Polynomial.X - 1)).natDegree = q.natDegree - 1 ∧
      (q - q.comp (Polynomial.X - 1)).leadingCoeff = (q.natDegree : R) * q.leadingCoeff := by
  set d : ℕ := q.natDegree
  set a : R := q.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  set r : Polynomial R := q.eraseLead
  have hdecomp : q = r + Polynomial.C a * Polynomial.X ^ d := by
    simp [r, a, d]
  have hr_deg : r.natDegree ≤ d - 1 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hlt := Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_right hr0
      dsimp only [r]
      omega
  have hr_diff_deg : (r - r.comp (Polynomial.X - 1)).natDegree ≤ d - 1 := by
    have hX1 : (Polynomial.X - 1 : Polynomial R) = Polynomial.X - Polynomial.C 1 := by simp
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hr_deg ?_)
    rw [hX1, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact hr_deg
  have hmain : q - q.comp (Polynomial.X - 1) =
      (r - r.comp (Polynomial.X - 1)) +
        Polynomial.C a * (Polynomial.X ^ d - (Polynomial.X - 1 : Polynomial R) ^ d) := by
    conv_lhs => rw [hdecomp]
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    ring
  obtain ⟨hxd_ne, hxd_deg, hxd_lc⟩ := X_pow_sub_X_sub_one_pow_spec (R := R) (d := d) hq1
  have hterm_deg :
      (Polynomial.C a * (Polynomial.X ^ d - (Polynomial.X - 1 : Polynomial R) ^ d)).natDegree =
        d - 1 := by
    rw [Polynomial.natDegree_C_mul ha, hxd_deg]
  have hterm_lc :
      (Polynomial.C a * (Polynomial.X ^ d - (Polynomial.X - 1 : Polynomial R) ^ d)).leadingCoeff =
        (d : R) * a := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hxd_lc, mul_comm]
  have hd_ne : (d : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
  have hcoeff_top : (q - q.comp (Polynomial.X - 1)).coeff (d - 1) =
      (r - r.comp (Polynomial.X - 1)).coeff (d - 1) + (d : R) * a := by
    rw [hmain, Polynomial.coeff_add]
    congr 1
    rw [← hterm_deg, Polynomial.coeff_natDegree, hterm_lc]
  by_cases hrc : (r - r.comp (Polynomial.X - 1)).coeff (d - 1) + (d : R) * a = 0
  · exfalso
    have hr_const : r.natDegree = 0 := by
      by_contra hr_pos
      have hsub_deg : (r - r.comp (Polynomial.X - 1)).natDegree ≤ d - 2 := by
        have h1 := polyBackwardDiff_natDegree_le (R := R) hr_deg
        omega
      have hr_coeff0 : (r - r.comp (Polynomial.X - 1)).coeff (d - 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hr_coeff0, zero_add] at hrc
      exact mul_ne_zero hd_ne ha hrc
    have hr_is_C : r = Polynomial.C (r.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hr_const
    have hr_diff0 : r - r.comp (Polynomial.X - 1) = 0 := by
      rw [hr_is_C]
      simp
    rw [hr_diff0, Polynomial.coeff_zero, zero_add] at hrc
    exact mul_ne_zero hd_ne ha hrc
  · have hdeg_le : (q - q.comp (Polynomial.X - 1)).natDegree ≤ d - 1 := by
      rw [hmain]
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hr_diff_deg hterm_deg.le)
    have hne_diff : q - q.comp (Polynomial.X - 1) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff_top
      exact hrc hcoeff_top.symm
    have hdeg_eq : (q - q.comp (Polynomial.X - 1)).natDegree = d - 1 :=
      le_antisymm hdeg_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact hrc))
    have hr_coeff_zero : (r - r.comp (Polynomial.X - 1)).coeff (d - 1) = 0 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · by_cases hrd0 : r.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hrd0]
          simp
        · have hle2 : (r - r.comp (Polynomial.X - 1)).natDegree ≤ d - 2 := by
            have h1 := polyBackwardDiff_natDegree_le (R := R) hr_deg
            omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hr_coeff_zero, zero_add] at hcoeff_top
    refine ⟨hne_diff, hdeg_eq, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]

/-- Discrete polynomial antidifference:
if $f : \mathbb{N} \to R$ satisfies $f(n) - f(n - 1) = p_1(n)$ for all $n \ge 1$ where
$p_1 \ne 0$ has degree $d - 1$ ($d \ge 1$), then there exists $p_0 \in R[X]$ of degree $d$
and leading coefficient $\mathrm{lc}(p_1) / d$ such that $p_0(n) = f(n)$ for all
$n \in \mathbb{N}$. -/
theorem exists_poly_of_diff_eq {d : ℕ} (hd : 1 ≤ d) {f : ℕ → R} {p₁ : Polynomial R}
    (hp₁_ne : p₁ ≠ 0) (hp₁_deg : p₁.natDegree = d - 1)
    (hdiff : ∀ n : ℕ, 1 ≤ n → p₁.eval (n : R) = f n - f (n - 1)) :
    ∃ p₀ : Polynomial R,
      p₀ ≠ 0 ∧ p₀.natDegree = d ∧ p₀.leadingCoeff = p₁.leadingCoeff / (d : R) ∧
        ∀ n : ℕ, p₀.eval (n : R) = f n := by
  obtain ⟨q, hq0, hqdiff⟩ := exists_polyBackwardDiff_preimage p₁
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.zero_comp, sub_zero] at hqdiff
    exact hp₁_ne hqdiff.symm
  have hq_deg1 : 1 ≤ q.natDegree := by
    by_contra h0
    have hq0' : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq0'] at hqdiff
    simp at hqdiff
    exact hp₁_ne hqdiff.symm
  obtain ⟨_, hqd_deg, hqd_lc⟩ := polyBackwardDiff_degree_and_lc hq_ne hq_deg1
  rw [hqdiff, hp₁_deg] at hqd_deg
  have hq_natDeg : q.natDegree = d := by omega
  rw [hqdiff] at hqd_lc
  have hd_ne : (d : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
  have hq_lc : q.leadingCoeff = p₁.leadingCoeff / (d : R) := by
    rw [eq_div_iff hd_ne, mul_comm, ← hq_natDeg, hqd_lc]
  refine ⟨Polynomial.C (f 0) + q, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hdeg0 : (Polynomial.C (f 0) + q).natDegree = 0 := by simp [h0]
    have hdeg_d : (Polynomial.C (f 0) + q).natDegree = d := by
      rw [add_comm, Polynomial.natDegree_add_C, hq_natDeg]
    omega
  · rw [add_comm, Polynomial.natDegree_add_C, hq_natDeg]
  · rw [Polynomial.leadingCoeff_add_of_degree_lt]
    · exact hq_lc
    · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_eq_natDegree hq_ne, hq_natDeg]
      exact WithBot.coe_lt_coe.mpr hd
  · intro n
    induction n with
    | zero => simp [hq0]
    | succ n ih =>
      have heval_diff : (Polynomial.C (f 0) + q).eval ((n + 1 : ℕ) : R) -
          (Polynomial.C (f 0) + q).eval (n : R) = p₁.eval ((n + 1 : ℕ) : R) := by
        rw [← hqdiff]
        simp [Polynomial.eval_sub, Polynomial.eval_comp]
      have hstep := hdiff (n + 1) (by omega)
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub] at hstep
      calc
        (Polynomial.C (f 0) + q).eval ((n + 1 : ℕ) : R)
          = ((Polynomial.C (f 0) + q).eval ((n + 1 : ℕ) : R) -
              (Polynomial.C (f 0) + q).eval (n : R)) +
              (Polynomial.C (f 0) + q).eval (n : R) := (sub_add_cancel _ _).symm
        _ = p₁.eval ((n + 1 : ℕ) : R) + f n := by rw [heval_diff, ih]
        _ = f (n + 1) := by rw [hstep]; exact sub_add_cancel _ _

/-- Shifted version of `exists_poly_of_diff_eq` for sequences agreeing with $f$ on $n \ge k$. -/
theorem exists_poly_of_diff_eq_from {k d : ℕ} (hd : 1 ≤ d) {f : ℕ → R} {p₁ : Polynomial R}
    (hp₁_ne : p₁ ≠ 0) (hp₁_deg : p₁.natDegree = d - 1)
    (hdiff : ∀ n : ℕ, k + 1 ≤ n → p₁.eval (n : R) = f n - f (n - 1)) :
    ∃ p₀ : Polynomial R,
      p₀ ≠ 0 ∧ p₀.natDegree = d ∧ p₀.leadingCoeff = p₁.leadingCoeff / (d : R) ∧
        ∀ n ≥ k, p₀.eval (n : R) = f n := by
  set shift : Polynomial R := Polynomial.X + Polynomial.C (k : R)
  have hshift_monic : shift.Monic := Polynomial.monic_X_add_C (k : R)
  have hshift_deg : shift.natDegree = 1 := Polynomial.natDegree_X_add_C (k : R)
  set p₁' : Polynomial R := p₁.comp shift
  have hp₁'_ne : p₁' ≠ 0 := by
    intro h0
    have hdeg0 := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, hshift_deg, mul_one, hp₁_deg,
      Polynomial.natDegree_zero] at hdeg0
    have heval := congrArg (Polynomial.eval (0 : R)) h0
    simp only [p₁', shift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, zero_add, Polynomial.eval_zero] at heval
    have hdeg1 : p₁.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg1] at hp₁_ne heval
    simp only [Polynomial.eval_C] at heval
    rw [heval, Polynomial.C_0] at hp₁_ne
    exact hp₁_ne rfl
  have hp₁'_deg : p₁'.natDegree = d - 1 := by
    rw [Polynomial.natDegree_comp, hshift_deg, mul_one, hp₁_deg]
  have hp₁'_lc : p₁'.leadingCoeff = p₁.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hshift_deg]; exact one_ne_zero),
      hshift_monic.leadingCoeff, one_pow, mul_one]
  obtain ⟨q₀, hq₀_ne, hq₀_deg, hq₀_lc, hq₀_eval⟩ :=
    exists_poly_of_diff_eq hd hp₁'_ne hp₁'_deg (f := fun m ↦ f (k + m)) fun m hm ↦ by
      have h1 := hdiff (k + m) (by omega)
      have hsub : k + m - 1 = k + (m - 1) := by omega
      rw [hsub] at h1
      simp only [p₁', shift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Nat.cast_add, add_comm] at h1 ⊢
      exact h1
  set unshift : Polynomial R := Polynomial.X - Polynomial.C (k : R)
  have hunshift_monic : unshift.Monic := Polynomial.monic_X_sub_C (k : R)
  have hunshift_deg : unshift.natDegree = 1 := Polynomial.natDegree_X_sub_C (k : R)
  refine ⟨q₀.comp unshift, ?_, ?_, ?_, ?_⟩
  · intro h0
    have heval := congrArg (Polynomial.eval (k : R)) h0
    simp only [Polynomial.eval_comp, unshift, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, Polynomial.eval_zero] at heval
    have hq0_at0 := hq₀_eval 0
    simp only [Nat.cast_zero, add_zero] at hq0_at0
    rw [heval] at hq0_at0
    have hdeg0 := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, hunshift_deg, mul_one, hq₀_deg,
      Polynomial.natDegree_zero] at hdeg0
    omega
  · rw [Polynomial.natDegree_comp, hunshift_deg, mul_one, hq₀_deg]
  · rw [Polynomial.leadingCoeff_comp (by rw [hunshift_deg]; exact one_ne_zero),
      hunshift_monic.leadingCoeff, one_pow, mul_one, hq₀_lc, hp₁'_lc]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Polynomial.eval_comp, unshift, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.cast_add, add_sub_cancel_left]
    exact hq₀_eval m

end Antidifference

/-! ### Auxiliary max-recurrence solution -/

section SpecialRecurrence

/-- Fuel-indexed auxiliary worker for `specialRecurrence`. -/
def specialRecurrenceAux (κ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ κ - 2 then 0
    else 1 + (Finset.Icc κ (n + 1)).sup fun m ↦
      specialRecurrenceAux κ fuel (n + 1 - m) + m - 1

private lemma specialRecurrenceAux_eq_of_lt {κ : ℕ} (hκ : 2 ≤ κ) {fuel₁ fuel₂ n : ℕ}
    (h1 : n < fuel₁) (h2 : n < fuel₂) :
    specialRecurrenceAux κ fuel₁ n = specialRecurrenceAux κ fuel₂ n := by
  induction fuel₁ generalizing fuel₂ n with
  | zero => omega
  | succ f1 ih =>
    cases fuel₂ with
    | zero => omega
    | succ f2 =>
      simp only [specialRecurrenceAux]
      split_ifs with hle
      · rfl
      · congr 1
        refine Finset.sup_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hm1 : κ ≤ m := hm.1
        have hm2 : m ≤ n + 1 := hm.2
        rw [ih (fuel₂ := f2) (by omega) (by omega)]

/-- Auxiliary max-recurrence sequence:
$a_n = 0$ for $0 \le n \le \kappa - 2$, and
$a_n = 1 + \max_{\kappa \le m \le n + 1} \{a_{n + 1 - m} + m - 1\}$ for $n \ge \kappa - 1$. -/
def specialRecurrence (κ n : ℕ) : ℕ :=
  specialRecurrenceAux κ (n + 1) n

/-- Base vanishing of `specialRecurrence` for $n \le \kappa - 2$. -/
theorem specialRecurrence_eq_zero_of_le {κ n : ℕ} (hn : n ≤ κ - 2) :
    specialRecurrence κ n = 0 := by
  simp [specialRecurrence, specialRecurrenceAux, hn]

/-- Recursive unfolding of `specialRecurrence` for $n \ge \kappa - 1$. -/
theorem specialRecurrence_eq_succ_sup {κ : ℕ} (hκ : 2 ≤ κ) {n : ℕ} (hn : ¬ n ≤ κ - 2) :
    specialRecurrence κ n =
      1 + (Finset.Icc κ (n + 1)).sup fun m ↦ specialRecurrence κ (n + 1 - m) + m - 1 := by
  dsimp only [specialRecurrence]
  simp only [specialRecurrenceAux, hn, ↓reduceIte]
  congr 1
  refine Finset.sup_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm1 : κ ≤ m := hm.1
  have hm2 : m ≤ n + 1 := hm.2
  have hstep : specialRecurrenceAux κ n (n + 1 - m) =
      specialRecurrenceAux κ (n + 1 - m + 1) (n + 1 - m) :=
    specialRecurrenceAux_eq_of_lt hκ (by omega) (by omega)
  rw [hstep]
  rfl

/-- Closed-form solution: for $\kappa \ge 2$ and
$n \ge \kappa - 1$, $a_n = n + \lfloor n / (\kappa - 1) \rfloor$. -/
theorem specialRecurrence_eq {κ : ℕ} (hκ : 2 ≤ κ) :
    ∀ n : ℕ, specialRecurrence κ n = if n ≤ κ - 2 then 0 else n + n / (κ - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    split_ifs with hle
    · exact specialRecurrence_eq_zero_of_le hle
    · rw [specialRecurrence_eq_succ_sup hκ hle]
      have hκ1 : 1 ≤ κ - 1 := by omega
      have hsup_eq :
          ((Finset.Icc κ (n + 1)).sup fun m ↦ specialRecurrence κ (n + 1 - m) + m - 1) =
            n + (n + 1 - κ) / (κ - 1) := by
        generalize hqκ : (n + 1 - κ) / (κ - 1) = qκ
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hm1 : κ ≤ m := hm.1
          have hm2 : m ≤ n + 1 := hm.2
          rw [ih (n + 1 - m) (by omega)]
          split_ifs with hsub_le
          · omega
          · have hdiv_le : (n + 1 - m) / (κ - 1) ≤ qκ := by
              rw [← hqκ]
              exact Nat.div_le_div_right (by omega)
            generalize (n + 1 - m) / (κ - 1) = qm at hdiv_le ⊢
            omega
        · by_cases hsub_le : n + 1 - κ ≤ κ - 2
          · have hmem : n + 1 ∈ Finset.Icc κ (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
            refine le_trans ?_ (Finset.le_sup hmem)
            have hsub0 : n + 1 - (n + 1) = 0 := by omega
            rw [hsub0, specialRecurrence_eq_zero_of_le (by omega)]
            have hdiv0 : qκ = 0 := by
              rw [← hqκ]
              exact Nat.div_eq_of_lt (by omega)
            rw [hdiv0]
            omega
          · have hmem : κ ∈ Finset.Icc κ (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
            refine le_trans ?_ (Finset.le_sup hmem)
            rw [ih (n + 1 - κ) (by omega)]
            split_ifs
            rw [hqκ]
            omega
      rw [hsup_eq]
      have hdiv_step : (n + 1 - κ) / (κ - 1) + 1 = n / (κ - 1) := by
        have h1 : n = (n + 1 - κ) + (κ - 1) := by omega
        conv_rhs => rw [h1, Nat.add_div_right _ (by omega)]
      generalize hqκ : (n + 1 - κ) / (κ - 1) = qκ at hdiv_step ⊢
      generalize hqn : n / (κ - 1) = qn at hdiv_step ⊢
      omega

end SpecialRecurrence

/-! ### Polynomial representation of diagonal-offset D'Arcais coefficients -/

section DegreeOfPolynomials

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private noncomputable def descFactorialPoly (m : ℕ) : Polynomial R :=
  ∏ j ∈ Finset.range (m - 1), (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : R))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma descFactorialPoly_monic (m : ℕ) : (descFactorialPoly (R := R) m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma descFactorialPoly_natDegree (m : ℕ) :
    (descFactorialPoly (R := R) m).natDegree = m - 1 := by
  dsimp only [descFactorialPoly]
  rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma descFactorialPoly_eval {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (descFactorialPoly (R := R) m).eval (n : R) =
      (((n - 1).descFactorial (m - 1) : ℕ) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub1 : k + 1 - 1 = k := by omega
  dsimp only [descFactorialPoly]
  rw [hsub1, Polynomial.eval_prod]
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul,
      ih (by omega) (by omega) rfl]
    have hfactor : Polynomial.eval (n : R)
        (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : R)) = ((n - 1 - k : ℕ) : R) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hle : k + 1 ≤ n - 1 := by omega
      have hnat : (n - 1 - k) + (k + 1) = n := by omega
      have hcast : (((n - 1 - k) + (k + 1) : ℕ) : R) = (n : R) := congrArg Nat.cast hnat
      rw [Nat.cast_add] at hcast
      exact (eq_sub_of_add_eq hcast).symm
    rw [hfactor, mul_comm]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Finite-difference recurrence for diagonal-offset D'Arcais coefficients: for normalised $g$ and
$n \ge k + 2$,
$a_n^g(n - (k + 1)) - a_{n - 1}^g((n - 1) - (k + 1)) =
  \sum_{m = 2}^{k + 2} g(m) \frac{(n - 1)!}{(n - m)!} a_{n - m}^g((n - m) - (k + 1 - m))$. -/
theorem dArcaisRenormCoeff_sub_diff {g : ArithmeticFunction R} (hg : IsNormalised g)
    (k n : ℕ) (hn : k + 2 ≤ n) :
    dArcaisRenormCoeff g n (n - (k + 1)) -
      dArcaisRenormCoeff g (n - 1) (n - 1 - (k + 1)) =
      ∑ m ∈ Finset.Icc 2 (k + 2),
        g m * (((n - 1).descFactorial (m - 1) : ℕ) : R) *
          dArcaisRenormCoeff g (n - m) (n - m - (k + 2 - m)) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hk_le_n' : k + 1 ≤ n' := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk_le_n'
  have hidx1 : n' + 1 - (k + 1) = j + 1 := by omega
  have hidx2 : n' + 1 - 1 - (k + 1) = j := by omega
  rw [hidx1, hidx2, dArcaisRenormCoeff_succ_Icc]
  have hlim : n' + 1 - j = k + 2 := by omega
  rw [hlim, Finset.Icc_eq_cons_Ioc (by omega : 1 ≤ k + 2), Finset.sum_cons]
  have hsub_n : n' + 1 - 1 = n' := by omega
  rw [hsub_n]
  have hfirst : ((n'.descFactorial (1 - 1) : ℕ) : R) * g 1 * dArcaisRenormCoeff g n' j =
      dArcaisRenormCoeff g n' j := by
    rw [isNormalised_iff] at hg
    simp [hg]
  rw [hfirst, add_sub_cancel_left, ← Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hsub_m : n' + 1 - m - (k + 2 - m) = j := by omega
  rw [hsub_m]
  ring

/-- Proposition 4.3(b): if $g$ is normalised and $g(m) = 0$ for all $m \ge 2$, then
$a_n^g(n - k) = 1$ for $k = 0$ and $a_n^g(n - k) = 0$ for all $1 \le k \le n$. -/
theorem dArcaisRenormCoeff_sub_eq_of_eq_zero {g : ArithmeticFunction R} (hg : IsNormalised g)
    (hg0 : ∀ m ≥ 2, g m = 0) {k n : ℕ} (hkn : k ≤ n) :
    dArcaisRenormCoeff g n (n - k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [dArcaisRenormCoeff_self hg]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hbase : n + 1 = k + 1
      · rw [hbase, Nat.sub_self, dArcaisRenormCoeff_succ_zero]
      · have hdiff := dArcaisRenormCoeff_sub_diff hg k (n + 1) (by omega)
        have hrhs0 : ∑ m ∈ Finset.Icc 2 (k + 2),
            g m * (((n + 1 - 1).descFactorial (m - 1) : ℕ) : R) *
              dArcaisRenormCoeff g (n + 1 - m) (n + 1 - m - (k + 2 - m)) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          rw [hg0 m hm.1, zero_mul, zero_mul]
        rw [hrhs0] at hdiff
        have hpred : n + 1 - 1 = n := by omega
        rw [hpred] at hdiff
        have hih := ih (by omega)
        linarith

/-- Proposition 4.3(c): if $g$ is normalised and $g(2) \ne 0$ (without assuming $g \ge 0$), then for
every $k \in \mathbb{N}$ there exists a nonzero polynomial $c_k^g \in R[X]$ of degree $2k$ and
leading coefficient $\frac{g(2)^k}{2^k k!}$ such that $a_n^g(n - k) = c_k^g(n)$ for all
$n \ge k$. -/
theorem exists_poly_dArcaisRenormCoeff_kappa_two {g : ArithmeticFunction R} (hg : IsNormalised g)
    (hg2 : g 2 ≠ 0) (k : ℕ) :
    ∃ c : Polynomial R,
      c ≠ 0 ∧ c.natDegree = 2 * k ∧
        c.leadingCoeff = g 2 ^ k / ((2 : R) ^ k * (k.factorial : R)) ∧
        ∀ n ≥ k, dArcaisRenormCoeff g n (n - k) = c.eval (n : R) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨1, one_ne_zero, by simp, by simp, fun n _ ↦ ?_⟩
      simp [dArcaisRenormCoeff_self hg]
    | succ k =>
      choose c hc_ne hc_deg hc_lc hc_eval using fun j (hj : j ≤ k) ↦ ih j (by omega)
      set term : ℕ → Polynomial R := fun m ↦
        if hm : 2 ≤ m ∧ m ≤ k + 2 then
          Polynomial.C (g m) * descFactorialPoly m *
            (c (k + 2 - m) (by have := hm.1; omega)).comp (Polynomial.X - Polynomial.C (m : R))
        else 0
      set p₁ : Polynomial R := ∑ m ∈ Finset.Icc 2 (k + 2), term m
      have hterm_spec : ∀ m ∈ Finset.Icc 2 (k + 2),
          (term m).natDegree ≤ 2 * k + 3 - m ∧
            (m = 2 → (term 2) ≠ 0 ∧ (term 2).natDegree = 2 * k + 1 ∧
              (term 2).leadingCoeff =
                g 2 ^ (k + 1) / ((2 : R) ^ k * (k.factorial : R))) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : 2 ≤ m := hm.1
        have hm2 : m ≤ k + 2 := hm.2
        have hj_le : k + 2 - m ≤ k := by omega
        have hunshift_monic : (Polynomial.X - Polynomial.C (m : R)).Monic :=
          Polynomial.monic_X_sub_C (m : R)
        have hunshift_deg : (Polynomial.X - Polynomial.C (m : R)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C (m : R)
        have hcomp_deg :
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R))).natDegree =
              2 * (k + 2 - m) := by
          rw [Polynomial.natDegree_comp, hunshift_deg, mul_one, hc_deg]
        have hcomp_lc :
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R))).leadingCoeff =
              (c (k + 2 - m) hj_le).leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp (by rw [hunshift_deg]; exact one_ne_zero),
            hunshift_monic.leadingCoeff, one_pow, mul_one]
        have hcomp_ne :
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R))) ≠ 0 := by
          intro h0
          have hlc0 := congrArg Polynomial.leadingCoeff h0
          rw [hcomp_lc, Polynomial.leadingCoeff_zero] at hlc0
          exact Polynomial.leadingCoeff_ne_zero.mpr (hc_ne _ hj_le) hlc0
        have hprod_ne : (descFactorialPoly (R := R) m *
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R)))) ≠ 0 :=
          mul_ne_zero (descFactorialPoly_monic m).ne_zero hcomp_ne
        have hprod_deg : (descFactorialPoly (R := R) m *
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R)))).natDegree =
            2 * k + 3 - m := by
          rw [Polynomial.natDegree_mul (descFactorialPoly_monic m).ne_zero hcomp_ne,
            descFactorialPoly_natDegree, hcomp_deg]
          omega
        refine ⟨?_, ?_⟩
        · dsimp only [term]
          rw [dite_eq_left ⟨hm1, hm2⟩, mul_assoc]
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) hprod_deg.le
        · rintro rfl
          dsimp only [term]
          rw [dite_eq_left ⟨le_rfl, by omega⟩, mul_assoc]
          have hk2 : k + 2 - 2 = k := by omega
          have hsub3 : 2 * k + 3 - 2 = 2 * k + 1 := by omega
          refine ⟨?_, ?_, ?_⟩
          · exact mul_ne_zero (Polynomial.C_ne_zero.mpr hg2) (by simpa [hk2] using hprod_ne)
          · rw [Polynomial.natDegree_C_mul hg2]
            simpa [hk2, hsub3] using hprod_deg
          · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              Polynomial.leadingCoeff_mul, (descFactorialPoly_monic 2).leadingCoeff, one_mul,
              hcomp_lc]
            have hlc_k := hc_lc k le_rfl
            have hcongr : (c (k + 2 - 2) (by omega)).leadingCoeff =
                (c k le_rfl).leadingCoeff := by
              congr 1
            rw [hcongr, hlc_k, _root_.pow_succ']
            ring
      have h2_mem : 2 ∈ Finset.Icc 2 (k + 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      obtain ⟨ht2_ne, ht2_deg, ht2_lc⟩ := (hterm_spec 2 h2_mem).2 rfl
      set rest : Polynomial R := ∑ m ∈ (Finset.Icc 2 (k + 2)).erase 2, term m
      have hp₁_split : p₁ = term 2 + rest := by
        dsimp only [p₁, rest]
        rw [← Finset.add_sum_erase _ _ h2_mem]
      have hrest_deg_lt : rest.natDegree < 2 * k + 1 ∨ rest = 0 := by
        by_cases hrest0 : rest = 0
        · exact Or.inr hrest0
        · left
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_lt]
          refine ⟨by omega, fun m hm ↦ ?_⟩
          obtain ⟨hm_ne2, hm_icc⟩ := Finset.mem_erase.mp hm
          have hm_bounds := Finset.mem_Icc.mp hm_icc
          exact lt_of_le_of_lt (hterm_spec m hm_icc).1 (by have := hm_bounds.1; omega)
      have hp₁_ne : p₁ ≠ 0 := by
        rw [hp₁_split]
        intro h0
        have hlc0 := congrArg Polynomial.leadingCoeff h0
        rw [Polynomial.leadingCoeff_zero] at hlc0
        rcases hrest_deg_lt with hlt | hr0
        · have hrest_ne : rest ≠ 0 := by
            intro h
            rw [h, add_zero] at h0
            exact ht2_ne h0
          have hlc_eq : (term 2 + rest).leadingCoeff = (term 2).leadingCoeff := by
            rw [add_comm]
            exact Polynomial.leadingCoeff_add_of_degree_lt
              (Polynomial.degree_lt_degree (ht2_deg.symm ▸ hlt))
          rw [hlc_eq] at hlc0
          exact Polynomial.leadingCoeff_ne_zero.mpr ht2_ne hlc0
        · rw [hr0, add_zero] at h0
          exact ht2_ne h0
      have hp₁_deg : p₁.natDegree = 2 * (k + 1) - 1 := by
        rw [hp₁_split]
        have h2k1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h2k1, ← ht2_deg]
        rcases hrest_deg_lt with hlt | hr0
        · exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
        · simp [hr0]
      have hp₁_lc : p₁.leadingCoeff =
          g 2 ^ (k + 1) / ((2 : R) ^ k * (k.factorial : R)) := by
        rw [hp₁_split, ← ht2_lc]
        rcases hrest_deg_lt with hlt | hr0
        · by_cases hrest_ne : rest = 0
          · simp [hrest_ne]
          · rw [add_comm]
            exact Polynomial.leadingCoeff_add_of_degree_lt
              (Polynomial.degree_lt_degree (ht2_deg.symm ▸ hlt))
        · simp [hr0]
      have hp₁_eval : ∀ n ≥ (k + 1) + 1,
          p₁.eval (n : R) =
            dArcaisRenormCoeff g n (n - (k + 1)) -
              dArcaisRenormCoeff g (n - 1) (n - 1 - (k + 1)) := by
        intro n hn
        rw [dArcaisRenormCoeff_sub_diff hg k n (by omega)]
        dsimp only [p₁]
        rw [eval_finset_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_icc := Finset.mem_Icc.mp hm
        have hm1 : 2 ≤ m := hm_icc.1
        have hm2 : m ≤ k + 2 := hm_icc.2
        dsimp only [term]
        rw [dite_eq_left ⟨hm1, hm2⟩]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X]
        rw [descFactorialPoly_eval (by omega) (by omega)]
        have hsub_n : (n : R) - (m : R) = ((n - m : ℕ) : R) := by
          have hnat : (n - m) + m = n := by omega
          have hcast : (((n - m) + m : ℕ) : R) = (n : R) := congrArg Nat.cast hnat
          rw [Nat.cast_add] at hcast
          linarith
        rw [hsub_n, ← hc_eval (k + 2 - m) (by omega) (n - m) (by omega)]
      obtain ⟨c_new, hc_new_ne, hc_new_deg, hc_new_lc, hc_new_eval⟩ :=
        exists_poly_of_diff_eq_from (k := k + 1) (d := 2 * (k + 1)) (by omega)
          hp₁_ne hp₁_deg hp₁_eval
      refine ⟨c_new, hc_new_ne, hc_new_deg, ?_, fun n hn ↦ (hc_new_eval n hn).symm⟩
      rw [hc_new_lc, hp₁_lc, div_div, Nat.factorial_succ, Nat.cast_mul, _root_.pow_succ']
      field_simp
      push_cast
      ring

/-- Proposition 4.3(a): if $g$ is normalised, $g(m) \ge 0$ for all $m \in \mathbb{N}$, and
$\kappa \ge 2$ satisfies $g(\kappa) \ne 0$ and $g(m) = 0$ for $2 \le m \le \kappa - 1$, then for
every $k \in \mathbb{N}$ there exists $c_k^g \in R[X]$ of degree
$\le k + \lfloor k / (\kappa - 1) \rfloor$ with non-negative leading coefficient such that
$a_n^g(n - k) = c_k^g(n)$ for all $n \ge k$; moreover, whenever $(\kappa - 1) \mid k$,
$c_k^g \ne 0$, $\deg c_k^g = k + k / (\kappa - 1)$, and $\mathrm{lc}(c_k^g) > 0$. -/
theorem exists_poly_dArcaisRenormCoeff_of_nonneg {g : ArithmeticFunction R} (hg : IsNormalised g)
    (hnonneg : ∀ m, 0 ≤ g m) {κ : ℕ} (hκ : 2 ≤ κ) (hgκ : g κ ≠ 0)
    (hg_zero : ∀ m, 2 ≤ m → m ≤ κ - 1 → g m = 0) (k : ℕ) :
    ∃ c : Polynomial R,
      c.natDegree ≤ k + k / (κ - 1) ∧
        0 ≤ c.leadingCoeff ∧
        ((κ - 1) ∣ k → c ≠ 0 ∧ c.natDegree = k + k / (κ - 1) ∧ 0 < c.leadingCoeff) ∧
        ∀ n ≥ k, dArcaisRenormCoeff g n (n - k) = c.eval (n : R) := by
  have hgκ_pos : 0 < g κ := lt_of_le_of_ne (hnonneg κ) (Ne.symm hgκ)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨1, by simp, by rw [Polynomial.leadingCoeff_one]; exact zero_le_one,
        fun _ ↦ ⟨one_ne_zero, by simp, by rw [Polynomial.leadingCoeff_one]; exact zero_lt_one⟩,
        fun n _ ↦ ?_⟩
      simp [dArcaisRenormCoeff_self hg]
    | succ k =>
      choose c hc_deg hc_lc_nonneg hc_div hc_eval using fun j (hj : j ≤ k) ↦ ih j (by omega)
      set term : ℕ → Polynomial R := fun m ↦
        if hm : 2 ≤ m ∧ m ≤ k + 2 then
          Polynomial.C (g m) * descFactorialPoly m *
            (c (k + 2 - m) (by have := hm.1; omega)).comp (Polynomial.X - Polynomial.C (m : R))
        else 0
      set p₁ : Polynomial R := ∑ m ∈ Finset.Icc κ (k + 2), term m
      have hterm_bound : ∀ m ∈ Finset.Icc κ (k + 2),
          (term m).natDegree ≤ (k + 1) + (k + 1) / (κ - 1) - 1 ∧
            0 ≤ (term m).coeff ((k + 1) + (k + 1) / (κ - 1) - 1) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : 2 ≤ m := by omega
        have hm2 : m ≤ k + 2 := hm.2
        have hj_le : k + 2 - m ≤ k := by omega
        have hunshift_monic : (Polynomial.X - Polynomial.C (m : R)).Monic :=
          Polynomial.monic_X_sub_C (m : R)
        have hunshift_deg : (Polynomial.X - Polynomial.C (m : R)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C (m : R)
        have hcomp_deg :
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R))).natDegree =
              (c (k + 2 - m) hj_le).natDegree := by
          rw [Polynomial.natDegree_comp, hunshift_deg, mul_one]
        have hcomp_lc :
            ((c (k + 2 - m) hj_le).comp (Polynomial.X - Polynomial.C (m : R))).leadingCoeff =
              (c (k + 2 - m) hj_le).leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp (by rw [hunshift_deg]; exact one_ne_zero),
            hunshift_monic.leadingCoeff, one_pow, mul_one]
        have hdeg_m : (term m).natDegree ≤ (k + 1) + (k + 1) / (κ - 1) - 1 := by
          dsimp only [term]
          rw [dite_eq_left ⟨hm1, hm2⟩, mul_assoc]
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [descFactorialPoly_natDegree, hcomp_deg]
          have hsub_div : (k + 2 - m) / (κ - 1) + 1 ≤ (k + 1) / (κ - 1) := by
            have h1 : k + 2 - m + (κ - 1) ≤ k + 1 := by omega
            calc
              (k + 2 - m) / (κ - 1) + 1
                = (k + 2 - m + (κ - 1)) / (κ - 1) :=
                    (Nat.add_div_right _ (by omega)).symm
              _ ≤ (k + 1) / (κ - 1) := Nat.div_le_div_right h1
          have hhc := hc_deg (k + 2 - m) hj_le
          omega
        refine ⟨hdeg_m, ?_⟩
        set D : ℕ := (k + 1) + (k + 1) / (κ - 1) - 1
        by_cases hlt_D : (term m).natDegree < D
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_D]
        · have heq_D : (term m).natDegree = D := le_antisymm hdeg_m (by omega)
          rw [← heq_D, ← Polynomial.leadingCoeff]
          by_cases htm0 : term m = 0
          · simp [htm0]
          · dsimp only [term] at htm0 ⊢
            rw [dite_eq_left ⟨hm1, hm2⟩] at htm0 ⊢
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              (descFactorialPoly_monic m).leadingCoeff, mul_one, hcomp_lc]
            exact mul_nonneg (hnonneg m) (hc_lc_nonneg (k + 2 - m) hj_le)
      set D : ℕ := (k + 1) + (k + 1) / (κ - 1) - 1
      have hp₁_deg_le : p₁.natDegree ≤ D := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le D, fun m hm ↦ (hterm_bound m hm).1⟩
      have hp₁_coeff_D_nonneg : 0 ≤ p₁.coeff D := by
        dsimp only [p₁]
        rw [← Polynomial.lcoeff_apply, map_sum]
        exact Finset.sum_nonneg fun m hm ↦ (hterm_bound m hm).2
      have hp₁_eval : ∀ n ≥ (k + 1) + 1,
          p₁.eval (n : R) =
            dArcaisRenormCoeff g n (n - (k + 1)) -
              dArcaisRenormCoeff g (n - 1) (n - 1 - (k + 1)) := by
        intro n hn
        rw [dArcaisRenormCoeff_sub_diff hg k n (by omega)]
        symm
        calc
          ∑ m ∈ Finset.Icc 2 (k + 2),
              g m * (((n - 1).descFactorial (m - 1) : ℕ) : R) *
                dArcaisRenormCoeff g (n - m) (n - m - (k + 2 - m))
            = ∑ m ∈ Finset.Icc κ (k + 2),
                g m * (((n - 1).descFactorial (m - 1) : ℕ) : R) *
                  dArcaisRenormCoeff g (n - m) (n - m - (k + 2 - m)) := by
              symm
              refine Finset.sum_subset (Finset.Icc_subset_Icc_left hκ) fun m hm hnot ↦ ?_
              rw [Finset.mem_Icc] at hm hnot
              rw [hg_zero m hm.1 (by omega), zero_mul, zero_mul]
          _ = p₁.eval (n : R) := by
              dsimp only [p₁]
              rw [eval_finset_sum]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm_icc := Finset.mem_Icc.mp hm
              have hm1 : 2 ≤ m := by omega
              have hm2 : m ≤ k + 2 := hm_icc.2
              dsimp only [term]
              rw [dite_eq_left ⟨hm1, hm2⟩]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
                Polynomial.eval_sub, Polynomial.eval_X]
              rw [descFactorialPoly_eval (by omega) (by omega)]
              have hsub_n : (n : R) - (m : R) = ((n - m : ℕ) : R) := by
                have hnat : (n - m) + m = n := by omega
                have hcast : (((n - m) + m : ℕ) : R) = (n : R) := congrArg Nat.cast hnat
                rw [Nat.cast_add] at hcast
                linarith
              rw [hsub_n, ← hc_eval (k + 2 - m) (by omega) (n - m) (by omega)]
      have hdiv_coeff_D_pos : (κ - 1) ∣ k + 1 → 0 < p₁.coeff D := by
        intro hdiv
        have hge_κ1 : κ - 1 ≤ k + 1 := Nat.le_of_dvd (by omega) hdiv
        have hκ_mem : κ ∈ Finset.Icc κ (k + 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hdiv_sub : (κ - 1) ∣ (k + 2 - κ) := by
          have hsub_eq : k + 2 - κ = (k + 1) - (κ - 1) := by omega
          rw [hsub_eq]
          exact Nat.dvd_sub hdiv (dvd_refl _)
        obtain ⟨hcκ_ne, hcκ_deg, hcκ_lc⟩ := hc_div (k + 2 - κ) (by omega) hdiv_sub
        have hunshift_monic : (Polynomial.X - Polynomial.C (κ : R)).Monic :=
          Polynomial.monic_X_sub_C (κ : R)
        have hunshift_deg : (Polynomial.X - Polynomial.C (κ : R)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C (κ : R)
        have hcomp_lc :
            ((c (k + 2 - κ) (by omega)).comp (Polynomial.X - Polynomial.C (κ : R))).leadingCoeff =
              (c (k + 2 - κ) (by omega)).leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp (by rw [hunshift_deg]; exact one_ne_zero),
            hunshift_monic.leadingCoeff, one_pow, mul_one]
        have hcomp_deg :
            ((c (k + 2 - κ) (by omega)).comp (Polynomial.X - Polynomial.C (κ : R))).natDegree =
              (c (k + 2 - κ) (by omega)).natDegree := by
          rw [Polynomial.natDegree_comp, hunshift_deg, mul_one]
        have htκ_deg : (term κ).natDegree = D := by
          dsimp only [term]
          rw [dite_eq_left ⟨hκ, by omega⟩, mul_assoc,
            Polynomial.natDegree_C_mul hgκ,
            Polynomial.natDegree_mul (descFactorialPoly_monic κ).ne_zero (by
              intro h0
              have hlc0 := congrArg Polynomial.leadingCoeff h0
              rw [hcomp_lc, Polynomial.leadingCoeff_zero] at hlc0
              exact hcκ_lc.ne' hlc0),
            descFactorialPoly_natDegree, hcomp_deg, hcκ_deg]
          have hdiv_step : (k + 2 - κ) / (κ - 1) + 1 = (k + 1) / (κ - 1) := by
            have h1 : k + 1 = (k + 2 - κ) + (κ - 1) := by omega
            conv_rhs => rw [h1, Nat.add_div_right _ (by omega)]
          dsimp only [D]
          omega
        have htκ_coeff_pos : 0 < (term κ).coeff D := by
          rw [← htκ_deg, ← Polynomial.leadingCoeff]
          dsimp only [term]
          rw [dite_eq_left ⟨hκ, by omega⟩,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            (descFactorialPoly_monic κ).leadingCoeff, mul_one, hcomp_lc]
          exact mul_pos hgκ_pos hcκ_lc
        dsimp only [p₁]
        rw [← Polynomial.lcoeff_apply, map_sum, ← Finset.add_sum_erase _ _ hκ_mem]
        have hrest_nonneg : 0 ≤ ∑ m ∈ (Finset.Icc κ (k + 2)).erase κ,
            (Polynomial.lcoeff R D) (term m) :=
          Finset.sum_nonneg fun m hm ↦ (hterm_bound m (Finset.mem_of_mem_erase hm)).2
        rw [Polynomial.lcoeff_apply]
        linarith
      by_cases hp₁0 : p₁ = 0
      · have hzero_all : ∀ n ≥ k + 1, dArcaisRenormCoeff g n (n - (k + 1)) = 0 := by
          intro n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
          induction m with
          | zero =>
            rw [add_zero, Nat.sub_self, dArcaisRenormCoeff_succ_zero]
          | succ m ihm =>
            have hev := hp₁_eval (k + 1 + (m + 1)) (by omega)
            rw [hp₁0, Polynomial.eval_zero] at hev
            have hpred : k + 1 + (m + 1) - 1 = k + 1 + m := by omega
            rw [hpred, ihm (by omega), sub_zero] at hev
            exact hev.symm
        have hnot_div : ¬ ((κ - 1) ∣ k + 1) := by
          intro hdiv
          have hpos := hdiv_coeff_D_pos hdiv
          rw [hp₁0, Polynomial.coeff_zero] at hpos
          exact lt_irrefl 0 hpos
        exact ⟨0, by simp, by simp, fun hdiv ↦ absurd hdiv hnot_div,
          fun n hn ↦ by simp [hzero_all n hn]⟩
      · set d : ℕ := p₁.natDegree + 1
        have hterm_lc_nonneg : ∀ m ∈ Finset.Icc κ (k + 2), 0 ≤ (term m).leadingCoeff := by
          intro m hm
          by_cases htm0 : term m = 0
          · simp [htm0]
          · have hm_icc := Finset.mem_Icc.mp hm
            have hm1 : 2 ≤ m := by omega
            have hm2 : m ≤ k + 2 := hm_icc.2
            dsimp only [term] at htm0 ⊢
            rw [dite_eq_left ⟨hm1, hm2⟩] at htm0 ⊢
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              (descFactorialPoly_monic m).leadingCoeff, mul_one,
              Polynomial.leadingCoeff_comp (by
                rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
              (Polynomial.monic_X_sub_C (m : R)).leadingCoeff, one_pow, mul_one]
            exact mul_nonneg (hnonneg m) (hc_lc_nonneg (k + 2 - m) (by omega))
        have hp₁_lc_pos : 0 < p₁.leadingCoeff := by
          have hne_lc := Polynomial.leadingCoeff_ne_zero.mpr hp₁0
          have hterm_deg_le_p₁ : ∀ m ∈ Finset.Icc κ (k + 2),
              0 ≤ (term m).coeff p₁.natDegree := by
            intro m hm
            by_cases hlt : (term m).natDegree < p₁.natDegree
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
            · by_cases hgt : p₁.natDegree < (term m).natDegree
              · exfalso
                have hne_icc : (Finset.Icc κ (k + 2)).Nonempty := ⟨m, hm⟩
                obtain ⟨m₀, hm₀_mem, hm₀_sup⟩ :=
                  Finset.exists_mem_eq_sup (Finset.Icc κ (k + 2)) hne_icc
                    fun i ↦ (term i).natDegree
                set M : ℕ := (Finset.Icc κ (k + 2)).sup fun i ↦ (term i).natDegree
                have hM_ge : (term m).natDegree ≤ M :=
                  Finset.le_sup (f := fun i ↦ (term i).natDegree) hm
                have hp₁_lt_M : p₁.natDegree < M := lt_of_lt_of_le hgt hM_ge
                have hp₁_coeff_M : p₁.coeff M = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt hp₁_lt_M
                dsimp only [p₁] at hp₁_coeff_M
                rw [← Polynomial.lcoeff_apply, map_sum] at hp₁_coeff_M
                have hall_nonneg : ∀ i ∈ Finset.Icc κ (k + 2),
                    0 ≤ (Polynomial.lcoeff R M) (term i) := by
                  intro i hi
                  rw [Polynomial.lcoeff_apply]
                  have hi_le : (term i).natDegree ≤ M :=
                    Finset.le_sup (f := fun j ↦ (term j).natDegree) hi
                  by_cases hilt : (term i).natDegree < M
                  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hilt]
                  · have hieq : (term i).natDegree = M := le_antisymm hi_le (by omega)
                    rw [← hieq, ← Polynomial.leadingCoeff]
                    exact hterm_lc_nonneg i hi
                have hm₀_zero := (Finset.sum_eq_zero_iff_of_nonneg hall_nonneg).mp
                  hp₁_coeff_M m₀ hm₀_mem
                rw [Polynomial.lcoeff_apply, hm₀_sup, ← Polynomial.leadingCoeff] at hm₀_zero
                have htm₀_0 : term m₀ = 0 := Polynomial.leadingCoeff_eq_zero.mp hm₀_zero
                rw [htm₀_0, Polynomial.natDegree_zero] at hm₀_sup
                omega
              · have heq : (term m).natDegree = p₁.natDegree := by omega
                rw [← heq, ← Polynomial.leadingCoeff]
                exact hterm_lc_nonneg m hm
          have hp₁_nonneg : 0 ≤ p₁.leadingCoeff := by
            rw [Polynomial.leadingCoeff]
            dsimp only [p₁]
            rw [← Polynomial.lcoeff_apply, map_sum]
            exact Finset.sum_nonneg hterm_deg_le_p₁
          exact lt_of_le_of_ne hp₁_nonneg (Ne.symm hne_lc)
        obtain ⟨c_new, hc_new_ne, hc_new_deg, hc_new_lc, hc_new_eval⟩ :=
          exists_poly_of_diff_eq_from (k := k + 1) (d := d) (by omega)
            hp₁0 (by dsimp only [d]; omega) hp₁_eval
        have hd_pos : (0 : R) < (d : R) := Nat.cast_pos.mpr (by omega)
        have hc_new_lc_pos : 0 < c_new.leadingCoeff := by
          rw [hc_new_lc]
          exact div_pos hp₁_lc_pos hd_pos
        refine ⟨c_new, ?_, hc_new_lc_pos.le, ?_, fun n hn ↦ (hc_new_eval n hn).symm⟩
        · have hp₁_le : p₁.natDegree ≤ (k + 1) + (k + 1) / (κ - 1) - 1 := hp₁_deg_le
          generalize (k + 1) / (κ - 1) = q at hp₁_le ⊢
          dsimp only [d] at hc_new_deg
          omega
        · intro hdiv
          have hp₁_coeff_pos := hdiv_coeff_D_pos hdiv
          have hp₁_deg_eq : p₁.natDegree = (k + 1) + (k + 1) / (κ - 1) - 1 :=
            le_antisymm hp₁_deg_le
              (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hp₁_coeff_pos))
          refine ⟨hc_new_ne, ?_, hc_new_lc_pos⟩
          generalize (k + 1) / (κ - 1) = q at hp₁_deg_eq ⊢
          dsimp only [d] at hc_new_deg
          omega

end DegreeOfPolynomials

end Papers.arxiv_2607_14961
