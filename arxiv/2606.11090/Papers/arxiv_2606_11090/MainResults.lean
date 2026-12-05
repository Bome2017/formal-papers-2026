module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "A short proof of a
   quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
   $\mathbb{C}$: A simple human exposition", arXiv:2606.11090 (v2),
   https://arxiv.org/abs/2606.11090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2606_11090.KernelIncidence
public import Papers.arxiv_2606_11090.PowerSumPoints
public import Papers.arxiv_2606_11090.SymmetricIncidence
public import Papers.arxiv_2606_11090.UpperBounds

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Quadratic Border and Exact Determinantal Complexity Bounds (Sections 5.3, 6.2, 7, 8)

This module completes the formalization of Karthik Sheshadri, *"A short proof of a quadratic lower
bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple
human exposition"* (`arXiv:2606.11090v2`):

1. **Vandermonde and exponential binomial estimates (Section 5.3 & Section 7)**:
   - `ordinaryBezoutCoeff_le_two_pow_mul_choose`:
     $B(m, N) \le 2^{N - 2} \binom{2m - 1}{N - 1}$ (`main.tex:686-688`).
   - `choose_le_exp_mul_div_pow`: $\binom{a}{b} \le (e a / b)^b$ for $1 \le b$ (`main.tex:691`).
   - `ordinaryBezoutCoeff_le_four_exp_pow` (Equation (11), `\label{eq:Bestimate}`,
     `main.tex:693-697`): $B(m, N) \le \left(\frac{4 e m}{N - 1}\right)^{N - 1}$.
   - `symmBezoutCoeff_le_two_exp_pow` (`main.tex:845-846`):
     $2^{N - 2} \binom{m}{N - 1} \le \left(\frac{2 e m}{N - 1}\right)^{N - 1}$.
2. **Border and exact representation lower bounds (Section 5.3, Section 6.2, Section 7)**:
   - `le_of_hasBorderDetRep_diagonalPowerSum` and `le_of_hasDetRep_diagonalPowerSum`:
     $\frac{(N - 1)(d - 1)}{4 e} \le m$ for every size-$m$ border or exact determinantal
     representation of $F_{N,d}$ ($N \ge 3$, $d \ge 2$).
   - `le_of_hasBorderSymmDetRep_diagonalPowerSum` and `le_of_hasSymmDetRep_diagonalPowerSum`:
     $\frac{(N - 1)(d - 1)}{2 e} \le m$ for every size-$m$ border or exact symmetric determinantal
     representation of $F_{N,d}$ ($N \ge 3$, $d \ge 2$).
3. **Headline theorems (Theorem 1.1 and Corollary 8.1) and non-vacuity witness**:
   - `enatToEReal`: canonical order embedding `ℕ∞ ↪o EReal` sending `(m : ℕ) ↦ (m : EReal)` and
     `⊤ ↦ ⊤`.
   - `theorem_1_1_main` (**Theorem 1.1**, `\label{thm:main}`, `main.tex:142-151`, completed in
     Section 8 `main.tex:899, 956-959`): for every $n \ge 3$ over $\mathbb{C}$,
     $\frac{(n - 1)^2}{4 e} \le \bdc(F_n) \le \dc(F_n) \le 1 + n(n - 1)$ and
     $\frac{(n - 1)^2}{2 e} \le \bsdc(F_n) \le \sdc(F_n) \le 1 + 2n(n - 1)$, with explicit
     $\Theta(n^2)$ two-sided quadratic constants.
   - `corollary_8_1_anyDegree` (**Corollary 8.1**, `\label{cor:anydegree}`, `main.tex:970-980`):
     for all $N \ge 3$ and $d \ge 2$ over $\mathbb{C}$,
     $\frac{(N - 1)(d - 1)}{4 e} \le \bdc(F_{N,d}) \le \dc(F_{N,d}) \le 1 + N(d - 1)$ and
     $\frac{(N - 1)(d - 1)}{2 e} \le \bsdc(F_{N,d}) \le \sdc(F_{N,d}) \le 1 + 2N(d - 1)$, with
     explicit $\Theta(Nd)$ two-sided bounds.
   - `nonvacuity_fermat_cubic_witness`: concrete $n = 3$ witness on $F_3 = x_1^3 + x_2^3 + x_3^3$.
-/

public section

namespace Papers.arxiv_2606_11090

open Matrix MvPolynomial
open scoped Topology

/-! ### 1. Vandermonde and exponential binomial estimates (Section 5.3 & Section 7) -/

section BinomialEstimates

/-- **Vandermonde upper bound on $B(m, N)$ (`main.tex:686-688`)**:
$B(m, N) \le 2^{N - 2} \binom{2m - 1}{N - 1}$. -/
theorem ordinaryBezoutCoeff_le_two_pow_mul_choose (m N : ℕ) :
    ordinaryBezoutCoeff m N ≤ 2 ^ (N - 2) * (2 * m - 1).choose (N - 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hm1 : 1 ≤ m := by omega
    calc
      ordinaryBezoutCoeff m N
          ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
              m.choose k * (m - 1).choose (N - 1 - k) * 2 ^ (N - 2) := by
        rw [ordinaryBezoutCoeff_eq_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (N - 2) (k - 1))
      _ = 2 ^ (N - 2) *
            ∑ k ∈ Finset.Icc 1 (N - 1), m.choose k * (m - 1).choose (N - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ 2 ^ (N - 2) *
            ∑ k ∈ Finset.range (N - 1 + 1), m.choose k * (m - 1).choose (N - 1 - k) := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun k hk ↦ ?_)
        rw [Finset.mem_range]
        have hkN : k ≤ N - 1 := (Finset.mem_Icc.mp hk).2
        omega
      _ = 2 ^ (N - 2) * (m + (m - 1)).choose (N - 1) := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      _ = 2 ^ (N - 2) * (2 * m - 1).choose (N - 1) := by
        have hadd : m + (m - 1) = 2 * m - 1 := by omega
        rw [hadd]

/-- **Elementary exponential binomial bound (`main.tex:691`)**: for any $a \in \mathbb{N}$ and
$1 \le b$, $\binom{a}{b} \le \left(\frac{e a}{b}\right)^b$. -/
theorem choose_le_exp_mul_div_pow (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hfact_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp 1 ^ b := by
    calc
      (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) :=
        Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b
      _ = Real.exp ((b : ℝ) * 1) := by rw [mul_one]
      _ = Real.exp 1 ^ b := Real.exp_nat_mul 1 b
  calc
    (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := by
      simpa using (Nat.choose_le_pow_div (α := ℝ) b a)
    _ = ((a : ℝ) / (b : ℝ)) ^ b * ((b : ℝ) ^ b / (b.factorial : ℝ)) := by
      rw [div_pow]
      field_simp [hb_pos.ne', hfact_pos.ne']
    _ ≤ ((a : ℝ) / (b : ℝ)) ^ b * Real.exp 1 ^ b :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
      rw [← mul_pow]
      ring_nf

/-- **Equation (11) (`\label{eq:Bestimate}`, `main.tex:693-697`)**: for $N \ge 2$,
$B(m, N) \le \left(\frac{4 e m}{N - 1}\right)^{N - 1}$. -/
theorem ordinaryBezoutCoeff_le_four_exp_pow (m : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (ordinaryBezoutCoeff m N : ℝ) ≤
      (4 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
  have hN1 : 1 ≤ N - 1 := by omega
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have h2pow : (2 : ℝ) ^ (N - 2) ≤ (2 : ℝ) ^ (N - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2m : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
    exact_mod_cast this
  calc
    (ordinaryBezoutCoeff m N : ℝ)
        ≤ ((2 ^ (N - 2) * (2 * m - 1).choose (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast ordinaryBezoutCoeff_le_two_pow_mul_choose m N
    _ = (2 : ℝ) ^ (N - 2) * ((2 * m - 1).choose (N - 1) : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (N - 2) *
          (Real.exp 1 * ((2 * m - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (N - 1) :=
      mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow (2 * m - 1) hN1) (by positivity)
    _ ≤ (2 : ℝ) ^ (N - 1) *
          (Real.exp 1 * (2 * (m : ℝ)) / ((N - 1 : ℕ) : ℝ)) ^ (N - 1) := by
      refine mul_le_mul h2pow ?_ (by positivity) (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left h2m (by positivity)
    _ = (4 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
      rw [hsub, ← mul_pow]
      ring_nf

/-- **Symmetric exponential Bézout upper bound (`main.tex:845-846`)**: for $N \ge 2$,
$2^{N - 2} \binom{m}{N - 1} \le \left(\frac{2 e m}{N - 1}\right)^{N - 1}$. -/
theorem symmBezoutCoeff_le_two_exp_pow (m : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    ((2 ^ (N - 2) * m.choose (N - 1) : ℕ) : ℝ) ≤
      (2 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
  have hN1 : 1 ≤ N - 1 := by omega
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have h2pow : (2 : ℝ) ^ (N - 2) ≤ (2 : ℝ) ^ (N - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    ((2 ^ (N - 2) * m.choose (N - 1) : ℕ) : ℝ)
        = (2 : ℝ) ^ (N - 2) * (m.choose (N - 1) : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (N - 2) * (Real.exp 1 * (m : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (N - 1) :=
      mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow m hN1) (by positivity)
    _ ≤ (2 : ℝ) ^ (N - 1) * (Real.exp 1 * (m : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ (N - 1) :=
      mul_le_mul_of_nonneg_right h2pow (by positivity)
    _ = (2 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
      rw [hsub, ← mul_pow]
      ring_nf

end BinomialEstimates

/-! ### 2. Border and exact representation lower bounds (Sections 5.3, 6.2, 7, 8.3) -/

section BorderLowerBounds

private lemma exists_radius_for_diagonalPowerSum {N d : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ((N : ℝ) - 2) * ρ ^ d < 1 := by
  let ρ : ℝ := (1 : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨ρ, by positivity, ?_⟩
  have hρ_le_one : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_one hN_pos]
    linarith
  have hpow_le : ρ ^ d ≤ ρ := by
    calc
      ρ ^ d ≤ ρ ^ 1 := pow_le_pow_of_le_one (by positivity) hρ_le_one (by omega)
      _ = ρ := pow_one ρ
  calc
    ((N : ℝ) - 2) * ρ ^ d ≤ ((N : ℝ) - 2) * ρ :=
      mul_le_mul_of_nonneg_left hpow_le (by linarith)
    _ = ((N : ℝ) - 2) / (N : ℝ) := by dsimp [ρ]; ring
    _ < 1 := by
      rw [div_lt_one hN_pos]
      linarith

private lemma boundedCoeffsOfPoly_apply_of_totalDegree_le {N D : ℕ}
    {g : MvPolynomial (Fin N) ℂ} (hg : g.totalDegree ≤ D) (s : MonomialsLe N D) :
    boundedCoeffsOfPoly D g s = g.coeff s.val := by
  have h := congrArg (fun p ↦ p.coeff s.val) (polyOfBoundedCoeffs_boundedCoeffsOfPoly hg)
  rw [coeff_polyOfBoundedCoeffs, dite_eq_left s.deg_le] at h
  have hs_eq : (⟨s.val, s.deg_le⟩ : MonomialsLe N D) = s := MonomialsLe.ext rfl
  rwa [hs_eq] at h

private lemma tendsto_boundedCoeffsOfPoly {N : ℕ} (D : ℕ) {seq : ℕ → MvPolynomial (Fin N) ℂ}
    {f : MvPolynomial (Fin N) ℂ} (hseq_deg : ∀ j, (seq j).totalDegree ≤ D)
    (hf_deg : f.totalDegree ≤ D)
    (htend : ∀ α : Fin N →₀ ℕ,
      Filter.Tendsto (fun j ↦ (seq j).coeff α) Filter.atTop (𝓝 (f.coeff α))) :
    Filter.Tendsto (fun j ↦ boundedCoeffsOfPoly D (seq j)) Filter.atTop
      (𝓝 (boundedCoeffsOfPoly D f)) := by
  refine tendsto_pi_nhds.mpr fun s ↦ ?_
  have hfun : (fun j ↦ boundedCoeffsOfPoly D (seq j) s) = fun j ↦ (seq j).coeff s.val :=
    funext fun j ↦ boundedCoeffsOfPoly_apply_of_totalDegree_le (hseq_deg j) s
  rw [hfun, boundedCoeffsOfPoly_apply_of_totalDegree_le hf_deg s]
  exact htend s.val

/-- **Ordinary border representation lower bound for $F_{N,d}$ (`main.tex:761-784` &
`main.tex:996-1002`)**: for $N \ge 3$ and $d \ge 2$, every size-$m$ border determinantal
representation of $F_{N,d}$ over $\mathbb{C}$ satisfies $\frac{(N - 1)(d - 1)}{4 e} \le m$. -/
theorem le_of_hasBorderDetRep_diagonalPowerSum {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    (hrep : HasBorderDetRep (diagonalPowerSum ℂ N d) m) :
    ((N : ℝ) - 1) * ((d : ℝ) - 1) / (4 * Real.exp 1) ≤ (m : ℝ) := by
  have hf_deg : (diagonalPowerSum ℂ N d).totalDegree ≤ m :=
    totalDegree_le_of_hasBorderDetRep hrep
  have hdm : d ≤ m := by
    rwa [totalDegree_diagonalPowerSum (by omega : 1 ≤ N) d] at hf_deg
  obtain ⟨ρ, hρ_pos, hρ_small⟩ := exists_radius_for_diagonalPowerSum hN hd
  let α : ℂ := (ρ : ℂ) ^ (d - 1)
  obtain ⟨𝒰, hopen, hmem₀, hpers⟩ :=
    persistence_diagonalPowerSum (D := m) hN hd hdm hρ_pos hρ_small (rfl : α = (ρ : ℂ) ^ (d - 1))
  rcases hrep with ⟨seq, hseq_det, htend⟩
  have hconv := tendsto_boundedCoeffsOfPoly m
    (fun j ↦ totalDegree_le_of_hasDetRep (hseq_det j)) hf_deg htend
  have hev : ∀ᶠ j in Filter.atTop, boundedCoeffsOfPoly m (seq j) ∈ 𝒰 :=
    hconv.eventually (hopen.mem_nhds hmem₀)
  obtain ⟨j₀, hj₀⟩ := hev.exists
  obtain ⟨S, hcard_S, hS_sol⟩ := hpers (boundedCoeffsOfPoly m (seq j₀)) hj₀
  have hdeg_j₀ : (seq j₀).totalDegree ≤ m := totalDegree_le_of_hasDetRep (hseq_det j₀)
  rw [polyOfBoundedCoeffs_boundedCoeffsOfPoly hdeg_j₀] at hS_sol
  obtain ⟨A₀, A, hpencil⟩ := hasDetRep_iff_exists_affinePencil.mp (hseq_det j₀)
  have hcount_le : S.card ≤ ordinaryBezoutCoeff m N := by
    refine proposition_5_2_detCount (by omega) A₀ A α S (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [← hpencil]
      exact (hS_sol x hx).1.isIsolatedZero
    · rw [← hpencil]
      exact (hS_sol x hx).2
  have hpow_nat : (d - 1) ^ (N - 1) ≤ ordinaryBezoutCoeff m N := by
    have hsplit : N - 1 = (N - 2) + 1 := by omega
    calc
      (d - 1) ^ (N - 1) = (d - 1) * (d - 1) ^ (N - 2) := by rw [hsplit, pow_succ']
      _ ≤ d * (d - 1) ^ (N - 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ S.card := hcard_S
      _ ≤ ordinaryBezoutCoeff m N := hcount_le
  have hpow_real :
      ((d : ℝ) - 1) ^ (N - 1) ≤
        (4 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    calc
      ((d : ℝ) - 1) ^ (N - 1) = (((d - 1) ^ (N - 1) : ℕ) : ℝ) := by
        rw [← hd_sub]
        norm_cast
      _ ≤ (ordinaryBezoutCoeff m N : ℝ) := by exact_mod_cast hpow_nat
      _ ≤ (4 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) :=
        ordinaryBezoutCoeff_le_four_exp_pow m (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h4e_pos : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  have hroot :
      (d : ℝ) - 1 ≤ 4 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1) :=
    le_of_pow_le_pow_left₀ (by omega : N - 1 ≠ 0) (by positivity) hpow_real
  rw [le_div_iff₀ hN_pos] at hroot
  rw [div_le_iff₀ h4e_pos]
  linarith

/-- **Ordinary exact representation lower bound for $F_{N,d}$ (`main.tex:699-714`)**. -/
theorem le_of_hasDetRep_diagonalPowerSum {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    (hrep : HasDetRep (diagonalPowerSum ℂ N d) m) :
    ((N : ℝ) - 1) * ((d : ℝ) - 1) / (4 * Real.exp 1) ≤ (m : ℝ) := by
  exact le_of_hasBorderDetRep_diagonalPowerSum hN hd hrep.hasBorderDetRep

/-- **Symmetric border representation lower bound for $F_{N,d}$ (`main.tex:842-852` &
`main.tex:1002-1004`)**: for $N \ge 3$ and $d \ge 2$, every size-$m$ border symmetric
determinantal representation of $F_{N,d}$ over $\mathbb{C}$ satisfies
$\frac{(N - 1)(d - 1)}{2 e} \le m$. -/
theorem le_of_hasBorderSymmDetRep_diagonalPowerSum {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    (hrep : HasBorderSymmDetRep (diagonalPowerSum ℂ N d) m) :
    ((N : ℝ) - 1) * ((d : ℝ) - 1) / (2 * Real.exp 1) ≤ (m : ℝ) := by
  have hf_deg : (diagonalPowerSum ℂ N d).totalDegree ≤ m :=
    totalDegree_le_of_hasBorderDetRep hrep.hasBorderDetRep
  have hdm : d ≤ m := by
    rwa [totalDegree_diagonalPowerSum (by omega : 1 ≤ N) d] at hf_deg
  obtain ⟨ρ, hρ_pos, hρ_small⟩ := exists_radius_for_diagonalPowerSum hN hd
  let α : ℂ := (ρ : ℂ) ^ (d - 1)
  obtain ⟨𝒰, hopen, hmem₀, hpers⟩ :=
    persistence_diagonalPowerSum (D := m) hN hd hdm hρ_pos hρ_small (rfl : α = (ρ : ℂ) ^ (d - 1))
  rcases hrep with ⟨seq, hseq_symm, htend⟩
  have hconv := tendsto_boundedCoeffsOfPoly m
    (fun j ↦ totalDegree_le_of_hasDetRep (hseq_symm j).hasDetRep) hf_deg htend
  have hev : ∀ᶠ j in Filter.atTop, boundedCoeffsOfPoly m (seq j) ∈ 𝒰 :=
    hconv.eventually (hopen.mem_nhds hmem₀)
  obtain ⟨j₀, hj₀⟩ := hev.exists
  obtain ⟨S, hcard_S, hS_sol⟩ := hpers (boundedCoeffsOfPoly m (seq j₀)) hj₀
  have hdeg_j₀ : (seq j₀).totalDegree ≤ m :=
    totalDegree_le_of_hasDetRep (hseq_symm j₀).hasDetRep
  rw [polyOfBoundedCoeffs_boundedCoeffsOfPoly hdeg_j₀] at hS_sol
  obtain ⟨A₀, A, hA₀, hA, hpencil⟩ :=
    hasSymmDetRep_iff_exists_affinePencil.mp (hseq_symm j₀)
  have hcount_le : S.card ≤ 2 ^ (N - 2) * m.choose (N - 1) := by
    refine symmetric_detCount (by omega) A₀ A hA₀ hA α S (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [← hpencil]
      exact (hS_sol x hx).1.isIsolatedZero
    · rw [← hpencil]
      exact (hS_sol x hx).2
  have hpow_nat : (d - 1) ^ (N - 1) ≤ 2 ^ (N - 2) * m.choose (N - 1) := by
    have hsplit : N - 1 = (N - 2) + 1 := by omega
    calc
      (d - 1) ^ (N - 1) = (d - 1) * (d - 1) ^ (N - 2) := by rw [hsplit, pow_succ']
      _ ≤ d * (d - 1) ^ (N - 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ S.card := hcard_S
      _ ≤ 2 ^ (N - 2) * m.choose (N - 1) := hcount_le
  have hpow_real :
      ((d : ℝ) - 1) ^ (N - 1) ≤
        (2 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    calc
      ((d : ℝ) - 1) ^ (N - 1) = (((d - 1) ^ (N - 1) : ℕ) : ℝ) := by
        rw [← hd_sub]
        norm_cast
      _ ≤ ((2 ^ (N - 2) * m.choose (N - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_nat
      _ ≤ (2 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) :=
        symmBezoutCoeff_le_two_exp_pow m (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h2e_pos : (0 : ℝ) < 2 * Real.exp 1 := by positivity
  have hroot :
      (d : ℝ) - 1 ≤ 2 * Real.exp 1 * (m : ℝ) / ((N : ℝ) - 1) :=
    le_of_pow_le_pow_left₀ (by omega : N - 1 ≠ 0) (by positivity) hpow_real
  rw [le_div_iff₀ hN_pos] at hroot
  rw [div_le_iff₀ h2e_pos]
  linarith

/-- **Symmetric exact representation lower bound for $F_{N,d}$ (`main.tex:852`)**. -/
theorem le_of_hasSymmDetRep_diagonalPowerSum {N d m : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    (hrep : HasSymmDetRep (diagonalPowerSum ℂ N d) m) :
    ((N : ℝ) - 1) * ((d : ℝ) - 1) / (2 * Real.exp 1) ≤ (m : ℝ) := by
  exact le_of_hasBorderSymmDetRep_diagonalPowerSum hN hd hrep.hasBorderSymmDetRep

/-- **Ordinary border representation lower bound for Fermat $F_n$**
(`main.tex:146`, `main.tex:781`): $\frac{(n - 1)^2}{4 e} \le m$ for $n \ge 3$. -/
theorem le_of_hasBorderDetRep_fermatPowerSum {n m : ℕ} (hn : 3 ≤ n)
    (hrep : HasBorderDetRep (fermatPowerSum ℂ n) m) :
    ((n : ℝ) - 1) ^ 2 / (4 * Real.exp 1) ≤ (m : ℝ) := by
  simpa only [sq] using le_of_hasBorderDetRep_diagonalPowerSum hn (by omega) hrep

/-- **Symmetric border representation lower bound for Fermat $F_n$**
(`main.tex:148`, `main.tex:850`): $\frac{(n - 1)^2}{2 e} \le m$ for $n \ge 3$. -/
theorem le_of_hasBorderSymmDetRep_fermatPowerSum {n m : ℕ} (hn : 3 ≤ n)
    (hrep : HasBorderSymmDetRep (fermatPowerSum ℂ n) m) :
    ((n : ℝ) - 1) ^ 2 / (2 * Real.exp 1) ≤ (m : ℝ) := by
  simpa only [sq] using le_of_hasBorderSymmDetRep_diagonalPowerSum hn (by omega) hrep

end BorderLowerBounds

/-! ### 3. Headline theorems (Theorem 1.1 and Corollary 8.1) and non-vacuity witness -/

section HeadlineComplexityTheorems

/-- Canonical order embedding of `ℕ∞` (`ENat`) into `EReal`, sending `(m : ℕ)` to `(m : EReal)`
and `⊤` to `⊤`. -/
noncomputable def enatToEReal : ℕ∞ ↪o EReal :=
  OrderEmbedding.ofMapLEIff
    (fun c : ℕ∞ ↦ if c = ⊤ then (⊤ : EReal) else ((c.toNat : ℝ) : EReal))
    fun a b ↦ by
      by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤
      · simp [ha, hb]
      · simp only [ha, hb, ↓reduceIte, top_le_iff]
        exact iff_of_false (EReal.coe_lt_top (b.toNat : ℝ)).ne not_false
      · simp [ha, hb]
      · simp only [ha, hb, ↓reduceIte, EReal.coe_le_coe_iff, Nat.cast_le]
        exact ⟨fun h ↦ by
            rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb]
            exact ENat.natCast_le_natCast.mpr h,
          fun h ↦ ENat.toNat_le_toNat h hb⟩

@[simp]
theorem enatToEReal_natCast (m : ℕ) : enatToEReal (m : ℕ∞) = ((m : ℝ) : EReal) := by
  change (if (m : ℕ∞) = ⊤ then (⊤ : EReal) else (((m : ℕ∞).toNat : ℝ) : EReal)) = _
  simp [ENat.natCast_ne_top m]

@[simp]
theorem enatToEReal_top : enatToEReal ⊤ = ⊤ := by
  change (if (⊤ : ℕ∞) = ⊤ then (⊤ : EReal) else (((⊤ : ℕ∞).toNat : ℝ) : EReal)) = _
  simp

private lemma coe_le_enatToEReal_borderDetComplexity {σ : Type*} {f : MvPolynomial σ ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, HasBorderDetRep f m → B ≤ (m : ℝ)) :
    (B : EReal) ≤ enatToEReal (borderDetComplexity f) := by
  by_cases hc : borderDetComplexity f = ⊤
  · rw [hc, enatToEReal_top]
    exact le_top
  · obtain ⟨m₁, hm₁, heq⟩ := exists_hasBorderDetRep_eq_of_ne_top hc
    rw [← heq, enatToEReal_natCast, EReal.coe_le_coe_iff]
    exact hB m₁ hm₁

private lemma coe_le_enatToEReal_borderSymmDetComplexity {σ : Type*} {f : MvPolynomial σ ℂ}
    {B : ℝ} (hB : ∀ m : ℕ, HasBorderSymmDetRep f m → B ≤ (m : ℝ)) :
    (B : EReal) ≤ enatToEReal (borderSymmDetComplexity f) := by
  by_cases hc : borderSymmDetComplexity f = ⊤
  · rw [hc, enatToEReal_top]
    exact le_top
  · obtain ⟨m₁, hm₁, heq⟩ := exists_hasBorderSymmDetRep_eq_of_ne_top hc
    rw [← heq, enatToEReal_natCast, EReal.coe_le_coe_iff]
    exact hB m₁ hm₁

/-- **Corollary 8.1 (`\label{cor:anydegree}`, `main.tex:970-980`)**: for all $N \ge 3$ and
$d \ge 2$ over $\mathbb{C}$,
$$\frac{(N - 1)(d - 1)}{4 e} \le \bdc(F_{N,d}) \le \dc(F_{N,d}) \le 1 + N(d - 1),$$
$$\frac{(N - 1)(d - 1)}{2 e} \le \bsdc(F_{N,d}) \le \sdc(F_{N,d}) \le 1 + 2N(d - 1),$$
and all four complexities are $\Theta(N d)$ via the explicit two-sided bounds
$\frac{1}{12 e} N d \le \bdc(F_{N,d}) \le \dc(F_{N,d}) \le N d$ and
$\frac{1}{6 e} N d \le \bsdc(F_{N,d}) \le \sdc(F_{N,d}) \le 2 N d$. -/
theorem corollary_8_1_anyDegree {N d : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) :
    ((((N : ℝ) - 1) * ((d : ℝ) - 1) / (4 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (diagonalPowerSum ℂ N d)) ∧
      enatToEReal (borderDetComplexity (diagonalPowerSum ℂ N d)) ≤
        enatToEReal (detComplexity (diagonalPowerSum ℂ N d)) ∧
      enatToEReal (detComplexity (diagonalPowerSum ℂ N d)) ≤
        (((1 + N * (d - 1) : ℕ) : ℝ) : EReal) ∧
      ((((N : ℝ) - 1) * ((d : ℝ) - 1) / (2 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (diagonalPowerSum ℂ N d)) ∧
      enatToEReal (borderSymmDetComplexity (diagonalPowerSum ℂ N d)) ≤
        enatToEReal (symmDetComplexity (diagonalPowerSum ℂ N d)) ∧
      enatToEReal (symmDetComplexity (diagonalPowerSum ℂ N d)) ≤
        (((1 + 2 * N * (d - 1) : ℕ) : ℝ) : EReal) ∧
      (((1 / (12 * Real.exp 1)) * ((N : ℝ) * (d : ℝ)) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (diagonalPowerSum ℂ N d)) ∧
      enatToEReal (detComplexity (diagonalPowerSum ℂ N d)) ≤
        (((N : ℝ) * (d : ℝ) : ℝ) : EReal) ∧
      (((1 / (6 * Real.exp 1)) * ((N : ℝ) * (d : ℝ)) : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (diagonalPowerSum ℂ N d)) ∧
      enatToEReal (symmDetComplexity (diagonalPowerSum ℂ N d)) ≤
        ((2 * ((N : ℝ) * (d : ℝ)) : ℝ) : EReal) := by
  have h1 :
      ((((N : ℝ) - 1) * ((d : ℝ) - 1) / (4 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (diagonalPowerSum ℂ N d)) :=
    coe_le_enatToEReal_borderDetComplexity fun _ hm ↦
      le_of_hasBorderDetRep_diagonalPowerSum hN hd hm
  have h2 :
      enatToEReal (borderDetComplexity (diagonalPowerSum ℂ N d)) ≤
        enatToEReal (detComplexity (diagonalPowerSum ℂ N d)) :=
    enatToEReal.monotone (borderDetComplexity_le_detComplexity _)
  have h3 :
      enatToEReal (detComplexity (diagonalPowerSum ℂ N d)) ≤
        (((1 + N * (d - 1) : ℕ) : ℝ) : EReal) := by
    rw [← enatToEReal_natCast]
    exact enatToEReal.monotone (detComplexity_diagonalPowerSum_le ℂ N (by omega))
  have h4 :
      ((((N : ℝ) - 1) * ((d : ℝ) - 1) / (2 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (diagonalPowerSum ℂ N d)) :=
    coe_le_enatToEReal_borderSymmDetComplexity fun _ hm ↦
      le_of_hasBorderSymmDetRep_diagonalPowerSum hN hd hm
  have h5 :
      enatToEReal (borderSymmDetComplexity (diagonalPowerSum ℂ N d)) ≤
        enatToEReal (symmDetComplexity (diagonalPowerSum ℂ N d)) :=
    enatToEReal.monotone (borderSymmDetComplexity_le_symmDetComplexity _)
  have h2_unit : IsUnit (2 : ℂ) := (two_ne_zero : (2 : ℂ) ≠ 0).isUnit
  have h6 :
      enatToEReal (symmDetComplexity (diagonalPowerSum ℂ N d)) ≤
        (((1 + 2 * N * (d - 1) : ℕ) : ℝ) : EReal) := by
    rw [← enatToEReal_natCast]
    exact enatToEReal.monotone (symmDetComplexity_diagonalPowerSum_le h2_unit N (by omega))
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hprod_lb : (1 / 3 : ℝ) * ((N : ℝ) * (d : ℝ)) ≤ ((N : ℝ) - 1) * ((d : ℝ) - 1) := by
    have hN_part : (2 / 3 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hd_part : (1 / 2 : ℝ) * (d : ℝ) ≤ (d : ℝ) - 1 := by linarith
    calc
      (1 / 3 : ℝ) * ((N : ℝ) * (d : ℝ)) = ((2 / 3 : ℝ) * (N : ℝ)) * ((1 / 2 : ℝ) * (d : ℝ)) := by
        ring
      _ ≤ ((N : ℝ) - 1) * ((d : ℝ) - 1) :=
        mul_le_mul hN_part hd_part (by positivity) (by linarith)
  have h7 :
      (((1 / (12 * Real.exp 1)) * ((N : ℝ) * (d : ℝ)) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (diagonalPowerSum ℂ N d)) := by
    refine (EReal.coe_le_coe_iff.mpr ?_).trans h1
    have h4e : (0 : ℝ) < 4 * Real.exp 1 := by positivity
    calc
      (1 / (12 * Real.exp 1)) * ((N : ℝ) * (d : ℝ)) =
          ((1 / 3 : ℝ) * ((N : ℝ) * (d : ℝ))) / (4 * Real.exp 1) := by ring
      _ ≤ (((N : ℝ) - 1) * ((d : ℝ) - 1)) / (4 * Real.exp 1) :=
        div_le_div_of_nonneg_right hprod_lb h4e.le
  have h8 :
      enatToEReal (detComplexity (diagonalPowerSum ℂ N d)) ≤
        (((N : ℝ) * (d : ℝ) : ℝ) : EReal) := by
    refine h3.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hnat : 1 + N * (d - 1) ≤ N * d := by
      have : N * d = N * (d - 1) + N := by
        calc
          N * d = N * ((d - 1) + 1) := by congr 1; omega
          _ = N * (d - 1) + N := by ring
      omega
    exact_mod_cast hnat
  have h9 :
      (((1 / (6 * Real.exp 1)) * ((N : ℝ) * (d : ℝ)) : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (diagonalPowerSum ℂ N d)) := by
    refine (EReal.coe_le_coe_iff.mpr ?_).trans h4
    have h2e : (0 : ℝ) < 2 * Real.exp 1 := by positivity
    calc
      (1 / (6 * Real.exp 1)) * ((N : ℝ) * (d : ℝ)) =
          ((1 / 3 : ℝ) * ((N : ℝ) * (d : ℝ))) / (2 * Real.exp 1) := by ring
      _ ≤ (((N : ℝ) - 1) * ((d : ℝ) - 1)) / (2 * Real.exp 1) :=
        div_le_div_of_nonneg_right hprod_lb h2e.le
  have h10 :
      enatToEReal (symmDetComplexity (diagonalPowerSum ℂ N d)) ≤
        ((2 * ((N : ℝ) * (d : ℝ)) : ℝ) : EReal) := by
    refine h6.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hnat : 1 + 2 * N * (d - 1) ≤ 2 * (N * d) := by
      have : 2 * (N * d) = 2 * N * (d - 1) + 2 * N := by
        calc
          2 * (N * d) = 2 * N * ((d - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
            ring
          _ = 2 * N * (d - 1) + 2 * N := by ring
      omega
    exact_mod_cast hnat
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Theorem 1.1 (`\label{thm:main}`, `main.tex:142-151`, completed in Section 8
`main.tex:899, 956-959`)**: for every integer $n \ge 3$, over $\mathbb{C}$,
$$\frac{(n - 1)^2}{4 e} \le \bdc(F_n) \le \dc(F_n) \le 1 + n(n - 1),$$
$$\frac{(n - 1)^2}{2 e} \le \bsdc(F_n) \le \sdc(F_n) \le 1 + 2n(n - 1),$$
and all four complexities have order $n^2$ via the explicit quadratic sandwich bounds
$\frac{1}{9 e} n^2 \le \bdc(F_n) \le \dc(F_n) \le n^2$ and
$\frac{2}{9 e} n^2 \le \bsdc(F_n) \le \sdc(F_n) \le 2 n^2$. -/
theorem theorem_1_1_main {n : ℕ} (hn : 3 ≤ n) :
    ((((n : ℝ) - 1) ^ 2 / (4 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (fermatPowerSum ℂ n)) ∧
      enatToEReal (borderDetComplexity (fermatPowerSum ℂ n)) ≤
        enatToEReal (detComplexity (fermatPowerSum ℂ n)) ∧
      enatToEReal (detComplexity (fermatPowerSum ℂ n)) ≤
        (((1 + n * (n - 1) : ℕ) : ℝ) : EReal) ∧
      ((((n : ℝ) - 1) ^ 2 / (2 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (fermatPowerSum ℂ n)) ∧
      enatToEReal (borderSymmDetComplexity (fermatPowerSum ℂ n)) ≤
        enatToEReal (symmDetComplexity (fermatPowerSum ℂ n)) ∧
      enatToEReal (symmDetComplexity (fermatPowerSum ℂ n)) ≤
        (((1 + 2 * n * (n - 1) : ℕ) : ℝ) : EReal) ∧
      (((1 / (9 * Real.exp 1)) * (n : ℝ) ^ 2 : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (fermatPowerSum ℂ n)) ∧
      enatToEReal (detComplexity (fermatPowerSum ℂ n)) ≤
        (((n : ℝ) ^ 2 : ℝ) : EReal) ∧
      (((2 / (9 * Real.exp 1)) * (n : ℝ) ^ 2 : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (fermatPowerSum ℂ n)) ∧
      enatToEReal (symmDetComplexity (fermatPowerSum ℂ n)) ≤
        ((2 * (n : ℝ) ^ 2 : ℝ) : EReal) := by
  have hcor := corollary_8_1_anyDegree (N := n) (d := n) hn (by omega)
  rcases hcor with ⟨h1, h2, h3, h4, h5, h6, _, h8, _, h10⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_lb : (4 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
    have hlin : (2 / 3 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
    calc
      (4 / 9 : ℝ) * (n : ℝ) ^ 2 = ((2 / 3 : ℝ) * (n : ℝ)) ^ 2 := by ring
      _ ≤ ((n : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
  have h1' :
      ((((n : ℝ) - 1) ^ 2 / (4 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (fermatPowerSum ℂ n)) := by
    simpa only [sq] using h1
  have h4' :
      ((((n : ℝ) - 1) ^ 2 / (2 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (fermatPowerSum ℂ n)) := by
    simpa only [sq] using h4
  have h7' :
      (((1 / (9 * Real.exp 1)) * (n : ℝ) ^ 2 : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (fermatPowerSum ℂ n)) := by
    refine (EReal.coe_le_coe_iff.mpr ?_).trans h1'
    calc
      (1 / (9 * Real.exp 1)) * (n : ℝ) ^ 2 =
          ((4 / 9 : ℝ) * (n : ℝ) ^ 2) / (4 * Real.exp 1) := by ring
      _ ≤ ((n : ℝ) - 1) ^ 2 / (4 * Real.exp 1) :=
        div_le_div_of_nonneg_right hsq_lb (by positivity)
  have h9' :
      (((2 / (9 * Real.exp 1)) * (n : ℝ) ^ 2 : ℝ) : EReal) ≤
        enatToEReal (borderSymmDetComplexity (fermatPowerSum ℂ n)) := by
    refine (EReal.coe_le_coe_iff.mpr ?_).trans h4'
    calc
      (2 / (9 * Real.exp 1)) * (n : ℝ) ^ 2 =
          ((4 / 9 : ℝ) * (n : ℝ) ^ 2) / (2 * Real.exp 1) := by ring
      _ ≤ ((n : ℝ) - 1) ^ 2 / (2 * Real.exp 1) :=
        div_le_div_of_nonneg_right hsq_lb (by positivity)
  exact ⟨h1', h2, h3, h4', h5, h6, h7', by simpa only [sq] using h8, h9',
    by simpa only [sq] using h10⟩

/-- **Non-vacuity witness on the Fermat cubic $F_3 = x_1^3 + x_2^3 + x_3^3$ (`n = 3`)**:
jointly exhibits the non-triviality of $F_3$ (`totalDegree = 3`), its $6$ simple slice solutions,
and finite non-degenerate two-sided bounds $3 \le \bdc(F_3) \le \dc(F_3) \le 7$ and
$3 \le \bsdc(F_3) \le \sdc(F_3) \le 13$, alongside Theorem 1.1 instantiated at $n = 3$. -/
theorem nonvacuity_fermat_cubic_witness :
    (fermatPowerSum ℂ 3).totalDegree = 3 ∧
      (powerSumSliceSolutions 3 3 (fermatAlpha 3)).card = 6 ∧
      (3 : ℕ∞) ≤ borderDetComplexity (fermatPowerSum ℂ 3) ∧
      borderDetComplexity (fermatPowerSum ℂ 3) ≤ detComplexity (fermatPowerSum ℂ 3) ∧
      detComplexity (fermatPowerSum ℂ 3) ≤ (7 : ℕ∞) ∧
      (3 : ℕ∞) ≤ borderSymmDetComplexity (fermatPowerSum ℂ 3) ∧
      borderSymmDetComplexity (fermatPowerSum ℂ 3) ≤ symmDetComplexity (fermatPowerSum ℂ 3) ∧
      symmDetComplexity (fermatPowerSum ℂ 3) ≤ (13 : ℕ∞) ∧
      ((((3 : ℝ) - 1) ^ 2 / (4 * Real.exp 1) : ℝ) : EReal) ≤
        enatToEReal (borderDetComplexity (fermatPowerSum ℂ 3)) := by
  have hmain := theorem_1_1_main (n := 3) (by decide)
  have hdeg3 : (3 : ℕ∞) ≤ borderDetComplexity (fermatPowerSum ℂ 3) :=
    natCast_le_borderDetComplexity_diagonalPowerSum (by decide : 1 ≤ 3) 3
  have h2_unit : IsUnit (2 : ℂ) := (two_ne_zero : (2 : ℂ) ≠ 0).isUnit
  refine ⟨totalDegree_diagonalPowerSum (by decide : 1 ≤ 3) 3, example_3_2_cubic.1, hdeg3,
    borderDetComplexity_le_detComplexity _, ?_,
    hdeg3.trans (borderDetComplexity_le_borderSymmDetComplexity _),
    borderSymmDetComplexity_le_symmDetComplexity _, ?_, hmain.1⟩
  · simpa using detComplexity_fermatPowerSum_le ℂ (n := 3) (by decide)
  · simpa using symmDetComplexity_fermatPowerSum_le h2_unit (n := 3) (by decide)

end HeadlineComplexityTheorems

end Papers.arxiv_2606_11090
