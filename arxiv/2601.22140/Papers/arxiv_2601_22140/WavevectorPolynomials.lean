module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2601_22140.Defs

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Wavevector Numerator Polynomials, $\mathcal{J}_{d,m}$, and $\mathcal{P}_{d,n+1}$

Foundational polynomial definitions and Table 1 verification for Section 4.2 (`Wavevector integral`,
`main.tex:1764–1972`) of `arXiv:2601.22140v1`.

## Main declarations

* `calM`, `denom_shift_eq`, `diffusiveDenom_shift_add`: shifted wavevector denominator
  $D\mathbf{k}'^2 + D\mathbf{k}''^2 - i\omega = 2D(\mathbf{q}^2 + \mathcal{M}/4)$ (`eq (1770)`).
* `coeffC`, `calA`, `calA_eq_binom_sum`, `calA_eq_c_sum`, `freqIntegrand_polar_eq`,
  `freqIntegrand_term_eq_calA`: polynomial numerators $\mathcal{A}^{(n)}$ and $c_{n,m}$
  (`eq (1779–1812)`).
* `polyJ`, `polyJ_eval_zero`, `polyJ_step0`..`polyJ_step4`, `table1_entries`:
  dimensional-regularization polynomials $\mathcal{J}_{d,m}(x)$ (`eq (1868–1874)`,
  `tab:cJ-functions`).
* `polyP`, `polyP_odd_zero`, `polyP_succ_def`: quantum correction polynomials
  $\mathcal{P}_{d,n+1}(z)$ (`eq (1955–1969)`).

## Source correspondence

* `main.tex`:
  - `\label{sec:one-loop}` (`eq (1768–1876)`, `tab:cJ-functions`, `eq (1955–1962)`): all
    definitions and theorems in this module.
-/

namespace Papers.arxiv_2601_22140

open Complex Polynomial
open scoped BigOperators Nat

@[expose] public section

/-- Shifted mass-like parameter $\mathcal{M} = \mathbf{k}^2 - \frac{2i\omega}{D}$
(`main.tex:1770`). -/
noncomputable def calM {d : ℕ} (D ω : ℂ) (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (‖k‖ ^ 2 : ℂ) - 2 * Complex.I * ω / D

/-- Definitional unfolding of `calM`. -/
theorem calM_def {d : ℕ} (D ω : ℂ) (k : EuclideanSpace ℝ (Fin d)) :
    calM D ω k = (‖k‖ ^ 2 : ℂ) - 2 * Complex.I * ω / D := rfl

/-- Combinatorial coefficients $c_{n,m}$ (`eq (1805–1812)`). -/
def coeffC (n m : ℕ) : ℕ :=
  if m = 0 then 1
  else if m = n then n
  else if 0 < m ∧ m < n then Nat.choose n m + Nat.choose n (m - 1)
  else 0

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (n m : ℕ) :
    coeffC n m =
      if m = 0 then 1
      else if m = n then n
      else if 0 < m ∧ m < n then Nat.choose n m + Nat.choose n (m - 1)
      else 0 := rfl

/-- Polynomial numerator factor $\mathcal{A}^{(n)}(\omega, \mathbf{q})$ evaluated at
$q_2 = \mathbf{q}^2$ (`eq (1790–1795)`). -/
noncomputable def calA (n : ℕ) (D ω q2 : ℂ) : ℂ :=
  (D / (Complex.I * ω)) * q2 * (q2 - Complex.I * ω / D) *
    (q2 ^ n - (q2 - Complex.I * ω / D) ^ n)

/-- Definitional unfolding of `calA`. -/
theorem calA_def (n : ℕ) (D ω q2 : ℂ) :
    calA n D ω q2 =
      (D / (Complex.I * ω)) * q2 * (q2 - Complex.I * ω / D) *
        (q2 ^ n - (q2 - Complex.I * ω / D) ^ n) := rfl

/-- Dimensional-regularization polynomials $\mathcal{J}_{d,m}(x)$ (`eq (1868–1874)`,
`tab:cJ-functions`). -/
noncomputable def polyJ (d : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((Nat.choose m j : ℂ) *
        (ascPochhammer ℂ j).eval (d / 2 + ((m - j : ℕ) : ℂ)) /
        (ascPochhammer ℂ j).eval (d / 2)) * (-Polynomial.X) ^ j

/-- Definitional unfolding of `polyJ`. -/
theorem polyJ_def (d : ℂ) (m : ℕ) :
    polyJ d m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((Nat.choose m j : ℂ) *
            (ascPochhammer ℂ j).eval (d / 2 + ((m - j : ℕ) : ℂ)) /
            (ascPochhammer ℂ j).eval (d / 2)) * (-Polynomial.X) ^ j := rfl

/-- Quantum correction polynomials $\mathcal{P}_{d,n+1}(z)$ (`eq (1961–1962)` for $n \ge 1$,
and $\mathcal{P}_{d,1} = 0$ at $n = 0$ from `eq (1955–1959)` / `eq (1964–1969)`). -/
noncomputable def polyP (d : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n + 1 =>
    -∑ m ∈ Finset.range (n + 2),
      Polynomial.C (coeffC (n + 1) m : ℂ) *
        ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n + 1 - m) * polyJ d (m + 1)

/-- Definitional unfolding of `polyP` at zero ($\mathcal{P}_{d,1} = 0$). -/
theorem polyP_odd_zero (d : ℂ) : polyP d 0 = 0 := rfl

/-- Definitional unfolding of `polyP` at successor index `n + 1`. -/
theorem polyP_succ_def (d : ℂ) (n : ℕ) :
    polyP d (n + 1) =
      -∑ m ∈ Finset.range (n + 2),
        Polynomial.C (coeffC (n + 1) m : ℂ) *
          ((2 : Polynomial ℂ) * (Polynomial.X - 1)) ^ (n + 1 - m) * polyJ d (m + 1) := rfl

end

public section

/-! ### 1. Momentum Shift and $\mathcal{A}^{(n)}, c_{n,m}$ (`eq (1768–1812)`) -/

/-- Momentum shift identity `eq (1770)`: with $\mathbf{k}' = \mathbf{q} + \frac{1}{2}\mathbf{k}$
and $\mathbf{k}'' = \frac{1}{2}\mathbf{k} - \mathbf{q}$,
$D\mathbf{k}'^2 + D\mathbf{k}''^2 - i\omega = 2D(\mathbf{q}^2 + \mathcal{M}/4)$. -/
theorem denom_shift_eq {d : ℕ} {D : ℂ} (hD : D ≠ 0) (ω : ℂ)
    (q k : EuclideanSpace ℝ (Fin d)) :
    D * (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ) + D * (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ) -
        Complex.I * ω =
      2 * D * ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4) := by
  have h1 := norm_add_sq_real q ((1 / 2 : ℝ) • k)
  have h2 := norm_sub_sq_real ((1 / 2 : ℝ) • k) q
  have hsum : ‖q + (1 / 2 : ℝ) • k‖ ^ 2 + ‖(1 / 2 : ℝ) • k - q‖ ^ 2 =
      2 * ‖q‖ ^ 2 + (1 / 2 : ℝ) * ‖k‖ ^ 2 := by
    rw [h1, h2, real_inner_comm ((1 / 2 : ℝ) • k) q, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hsumC : (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ) + (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ) =
      2 * (‖q‖ ^ 2 : ℂ) + (1 / 2 : ℂ) * (‖k‖ ^ 2 : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) hsum
    push_cast at h
    exact h
  rw [calM_def]
  calc
    D * (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ) + D * (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ) -
        Complex.I * ω
      = D * ((‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ) + (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ)) -
          Complex.I * ω := by ring
    _ = D * (2 * (‖q‖ ^ 2 : ℂ) + (1 / 2 : ℂ) * (‖k‖ ^ 2 : ℂ)) - Complex.I * ω := by rw [hsumC]
    _ = 2 * D * ((‖q‖ ^ 2 : ℂ) + ((‖k‖ ^ 2 : ℂ) - 2 * Complex.I * ω / D) / 4) := by
        field_simp [hD]; ring

/-- Connection of the shifted sum of `diffusiveDenom` (`Defs.lean`) to `calM`. -/
theorem diffusiveDenom_shift_add {d : ℕ} {D : ℂ} (hD : D ≠ 0) (ω' ω'' : ℝ)
    (q k : EuclideanSpace ℝ (Fin d)) :
    diffusiveDenom D (ω', q + (1 / 2 : ℝ) • k) +
        diffusiveDenom D (ω'', (1 / 2 : ℝ) • k - q) =
      2 * D * ((‖q‖ ^ 2 : ℂ) + calM D ((ω' + ω'' : ℝ) : ℂ) k / 4) := by
  simp only [diffusiveDenom_def]
  push_cast
  linear_combination denom_shift_eq hD ((ω' : ℂ) + (ω'' : ℂ)) q k

/-- Base value $c_{n,0} = 1$. -/
@[simp]
theorem coeffC_zero_right (n : ℕ) : coeffC n 0 = 1 := by simp [coeffC_def]

/-- Diagonal value $c_{n,n} = n$ for $n \ge 1$. -/
theorem coeffC_self {n : ℕ} (hn : 1 ≤ n) : coeffC n n = n := by
  rw [coeffC_def]; split_ifs <;> omega

/-- Interior formula $c_{n,m} = \binom{n}{m} + \binom{n}{m-1}$ for $0 < m < n$. -/
theorem coeffC_lt {n m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    coeffC n m = Nat.choose n m + Nat.choose n (m - 1) := by
  rw [coeffC_def]; split_ifs <;> omega

/-- Pascal identity reduction $c_{n,m} = \binom{n+1}{m}$ for $m < n$. -/
theorem coeffC_eq_choose_succ {n m : ℕ} (hm : m < n) :
    coeffC n m = Nat.choose (n + 1) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [coeffC_zero_right]
  · rw [coeffC_lt hm0 hm]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    simpa [Nat.succ_sub_one, add_comm] using (Nat.choose_succ_succ n k).symm

/-- Binomial expansion `eq (1797–1799)` for $\mathcal{A}^{(n)}$. -/
theorem calA_eq_binom_sum {n : ℕ} (hn : 1 ≤ n) {D ω : ℂ} (hD : D ≠ 0) (hω : ω ≠ 0)
    (q2 : ℂ) :
    calA n D ω q2 =
      (q2 - Complex.I * ω / D) *
        ∑ m ∈ Finset.range n,
          (Nat.choose n m : ℂ) * q2 ^ (m + 1) * (-Complex.I * ω / D) ^ (n - m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set a : ℂ := -Complex.I * ω / D
  have ha : a ≠ 0 := by simp [a, hω, hD]
  have hqa : q2 - Complex.I * ω / D = q2 + a := by simp only [a]; ring
  have hpref : D / (Complex.I * ω) = -a⁻¹ := by simp only [a]; field_simp [hD, hω]
  have hpow : q2 ^ (k + 1) - (q2 + a) ^ (k + 1) =
      -∑ m ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) m : ℂ) * q2 ^ m * a ^ (k + 1 - m) := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, pow_zero, mul_one, Nat.sub_self]
    rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [calA_def, hqa, hpref, hpow,
    show -a⁻¹ * q2 * (q2 + a) *
        -∑ m ∈ Finset.range (k + 1), (Nat.choose (k + 1) m : ℂ) * q2 ^ m * a ^ (k + 1 - m) =
      (q2 + a) * ∑ m ∈ Finset.range (k + 1),
        a⁻¹ * q2 * ((Nat.choose (k + 1) m : ℂ) * q2 ^ m * a ^ (k + 1 - m)) by
      rw [← Finset.mul_sum]; ring]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < k + 1 := Finset.mem_range.mp hm
  have ha_pow : a ^ (k + 1 - m) = a ^ (k + 1 - m - 1) * a := by
    rw [← pow_succ, show k + 1 - m - 1 + 1 = k + 1 - m by omega]
  rw [ha_pow, pow_succ q2 m]
  field_simp [ha]

/-- Expanded $c_{n,m}$ polynomial representation `eq (1801)` for $\mathcal{A}^{(n)}$. -/
theorem calA_eq_c_sum {n : ℕ} (hn : 1 ≤ n) {D ω : ℂ} (hD : D ≠ 0) (hω : ω ≠ 0) (q2 : ℂ) :
    calA n D ω q2 =
      ∑ m ∈ Finset.range (n + 1),
        (coeffC n m : ℂ) * (-Complex.I * ω / D) ^ (n - m) * q2 ^ (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [calA_eq_binom_sum (by omega) hD hω]
  set a : ℂ := -Complex.I * ω / D
  simp_rw [show ∀ m, k + 1 - m - 1 = k - m from fun _ ↦ by omega]
  rw [show q2 - Complex.I * ω / D = q2 + a by simp only [a]; ring, add_mul,
    Finset.mul_sum, Finset.mul_sum]
  have h1 :
      ∑ m ∈ Finset.range (k + 1), q2 * ((Nat.choose (k + 1) m : ℂ) * q2 ^ (m + 1) * a ^ (k - m)) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = 0 then (0 : ℂ) else (Nat.choose (k + 1) (m - 1) : ℂ)) *
            a ^ (k + 1 - m) * q2 ^ (m + 1) := by
    rw [Finset.sum_range_succ' _ (k + 1)]
    simp only [zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show k + 1 - (m + 1) = k - m by omega, pow_succ', pow_succ]; ring
  have h2 :
      ∑ m ∈ Finset.range (k + 1), a * ((Nat.choose (k + 1) m : ℂ) * q2 ^ (m + 1) * a ^ (k - m)) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = k + 1 then (0 : ℂ) else (Nat.choose (k + 1) m : ℂ)) *
            a ^ (k + 1 - m) * q2 ^ (m + 1) := by
    rw [Finset.sum_range_succ _ (k + 1)]
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [ite_eq_right_iff.mpr (by omega), show k + 1 - m = (k - m) + 1 by omega, pow_succ]; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← add_mul, ← add_mul]
  congr 2
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [coeffC_zero_right]
  · rcases eq_or_lt_of_le hmle with rfl | hlt
    · simp [coeffC_self (by omega), Nat.choose_succ_self_right]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hm0.ne' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hlt.ne h).elim), coeffC_lt hm0 hlt]
      push_cast; ring

/-- Polar ($n = 0$) contribution in the Digamma expansion of `eq (1749–1780)`. -/
theorem freqIntegrand_polar_eq {d : ℕ} {D ω : ℂ} (hD : D ≠ 0) (hb : ℂ)
    (q k : EuclideanSpace ℝ (Fin d))
    (hq1 : (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ) ≠ 0)
    (hq2 : (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ) ≠ 0)
    (hd1 : D * (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ) - Complex.I * ω ≠ 0)
    (hd2 : D * (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ) - Complex.I * ω ≠ 0)
    (hden : (‖q‖ ^ 2 : ℂ) + calM D ω k / 4 ≠ 0) (hhb : hb ≠ 0) :
    let q1 : ℂ := (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ)
    let q2 : ℂ := (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ)
    let den : ℂ := D * q1 + D * q2 - Complex.I * ω
    let z11 := hb / (2 * Real.pi) * (D * q1)
    let z12 := hb / (2 * Real.pi) * (D * q1 - Complex.I * ω)
    let z21 := hb / (2 * Real.pi) * (D * q2)
    let z22 := hb / (2 * Real.pi) * (D * q2 - Complex.I * ω)
    (hb / (2 * Real.pi)) * (D * q1 * (D * q1 - Complex.I * ω) / den) * ((z11 - z12) / (z11 * z12)) +
      (hb / (2 * Real.pi)) * (D * q2 * (D * q2 - Complex.I * ω) / den) *
        ((z21 - z22) / (z21 * z22)) - Complex.I * ω / den =
      (Complex.I * ω / (2 * D)) / ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4) := by
  intro q1 q2 den z11 z12 z21 z22
  have hden_eq : den = 2 * D * ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4) := denom_shift_eq hD ω q k
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc (q0 : ℂ) (hq0 : q0 ≠ 0) (hd0 : D * q0 - Complex.I * ω ≠ 0) :
      (hb / (2 * Real.pi)) * (D * q0 * (D * q0 - Complex.I * ω) / den) *
          ((hb / (2 * Real.pi) * (D * q0) - hb / (2 * Real.pi) * (D * q0 - Complex.I * ω)) /
            ((hb / (2 * Real.pi) * (D * q0)) *
              (hb / (2 * Real.pi) * (D * q0 - Complex.I * ω)))) =
        Complex.I * ω / den := by
    have h1 : hb / (2 * Real.pi) * (D * q0) ≠ 0 :=
      mul_ne_zero (div_ne_zero hhb (by simp [hpi])) (mul_ne_zero hD hq0)
    have h2 : hb / (2 * Real.pi) * (D * q0 - Complex.I * ω) ≠ 0 :=
      mul_ne_zero (div_ne_zero hhb (by simp [hpi])) hd0
    field_simp [hhb, hpi, hD, hq0, hd0, h1, h2]
    ring
  rw [show (hb / (2 * Real.pi)) * (D * q1 * (D * q1 - Complex.I * ω) / den) *
      ((z11 - z12) / (z11 * z12)) = Complex.I * ω / den from hc q1 hq1 hd1,
    show (hb / (2 * Real.pi)) * (D * q2 * (D * q2 - Complex.I * ω) / den) *
      ((z21 - z22) / (z21 * z22)) = Complex.I * ω / den from hc q2 hq2 hd2, hden_eq,
    eq_div_iff hden]
  have hden4 : (‖q‖ ^ 2 : ℂ) * 4 + calM D ω k ≠ 0 := fun h ↦
    hden (by linear_combination (1 / 4 : ℂ) * h)
  field_simp [hD, hden4]; ring

/-- Term-by-term match `eq (1779–1786)` between the $n$-th Digamma Taylor series term and
$\mathcal{A}^{(n)}(\omega, \mathbf{q} \pm \mathbf{k}/2)$. -/
theorem freqIntegrand_term_eq_calA {d : ℕ} (n : ℕ) (hn : 1 ≤ n) {D ω : ℂ} (hD : D ≠ 0)
    (hω : ω ≠ 0) (hb : ℂ) (q k : EuclideanSpace ℝ (Fin d))
    (hden : (‖q‖ ^ 2 : ℂ) + calM D ω k / 4 ≠ 0) :
    let q1 : ℂ := (‖q + (1 / 2 : ℝ) • k‖ ^ 2 : ℂ)
    let q2 : ℂ := (‖q - (1 / 2 : ℝ) • k‖ ^ 2 : ℂ)
    let den : ℂ := D * q1 + D * (‖(1 / 2 : ℝ) • k - q‖ ^ 2 : ℂ) - Complex.I * ω
    (hb / (2 * Real.pi)) * (D * q1 * (D * q1 - Complex.I * ω) / den) *
        ((-1 : ℂ) ^ (n + 1) * riemannZeta (n + 1) *
          ((hb / (2 * Real.pi) * (D * q1)) ^ n -
            (hb / (2 * Real.pi) * (D * q1 - Complex.I * ω)) ^ n)) +
      (hb / (2 * Real.pi)) * (D * q2 * (D * q2 - Complex.I * ω) / den) *
        ((-1 : ℂ) ^ (n + 1) * riemannZeta (n + 1) *
          ((hb / (2 * Real.pi) * (D * q2)) ^ n -
            (hb / (2 * Real.pi) * (D * q2 - Complex.I * ω)) ^ n)) =
      (Complex.I * ω / (2 * D)) * riemannZeta (n + 1) *
        (-(hb * D) / (2 * Real.pi)) ^ (n + 1) *
        ((calA n D ω q1 + calA n D ω q2) / ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4)) := by
  intro q1 q2 den
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hden_eq : den = 2 * D * ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4) := denom_shift_eq hD ω q k
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hterm (q0 : ℂ) :
      (hb / (2 * Real.pi)) * (D * q0 * (D * q0 - Complex.I * ω) / den) *
          ((-1 : ℂ) ^ (m + 1 + 1) * riemannZeta (((m + 1 : ℕ) : ℂ) + 1) *
            ((hb / (2 * Real.pi) * (D * q0)) ^ (m + 1) -
              (hb / (2 * Real.pi) * (D * q0 - Complex.I * ω)) ^ (m + 1))) =
        (Complex.I * ω / (2 * D)) * riemannZeta (((m + 1 : ℕ) : ℂ) + 1) *
          (-(hb * D) / (2 * Real.pi)) ^ (m + 1 + 1) *
          (calA (m + 1) D ω q0 / ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4)) := by
    rw [calA_def, hden_eq]
    have hpow :
        (hb / (2 * Real.pi) * (D * q0)) ^ (m + 1) -
            (hb / (2 * Real.pi) * (D * q0 - Complex.I * ω)) ^ (m + 1) =
          (hb * D / (2 * Real.pi)) ^ (m + 1) *
            (q0 ^ (m + 1) - (q0 - Complex.I * ω / D) ^ (m + 1)) := by
      rw [show hb / (2 * Real.pi) * (D * q0) = (hb * D / (2 * Real.pi)) * q0 by ring,
        show hb / (2 * Real.pi) * (D * q0 - Complex.I * ω) =
          (hb * D / (2 * Real.pi)) * (q0 - Complex.I * ω / D) by field_simp [hD],
        mul_pow, mul_pow, ← mul_sub]
    rw [hpow, show -(hb * D) / (2 * Real.pi) = (-1 : ℂ) * (hb * D / (2 * Real.pi)) by ring,
      mul_pow, pow_succ' (hb * D / (2 * Real.pi)) (m + 1),
      ← mul_div_assoc _ _ ((‖q‖ ^ 2 : ℂ) + calM D ω k / 4), eq_div_iff hden]
    have h4den : (‖q‖ ^ 2 : ℂ) * 4 + calM D ω k ≠ 0 := by
      intro h
      apply hden
      linear_combination h / 4
    field_simp [hD, hω, hpi, hden, h4den]
  rw [hterm q1, hterm q2, ← mul_add, ← add_div]

/-! ### 2. $\mathcal{J}_{d,m}$ Low-Order Steps and Table 1 (`tab:cJ-functions`) -/

/-- Normalization `main.tex:1876`: $\mathcal{J}_{d,m}(0) = 1$. -/
@[simp]
theorem polyJ_eval_zero (d : ℂ) (m : ℕ) : (polyJ d m).eval 0 = 1 := by
  rw [polyJ_def, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h0; simp at h0

/-- Closed-form expression $\mathcal{J}_{d,0}(x) = 1$. -/
theorem polyJ_step0 (d : ℂ) : polyJ d 0 = 1 := by simp [polyJ_def]

/-- Closed-form expression $\mathcal{J}_{d,1}(x) = 1 - x$ away from $d = 0$. -/
theorem polyJ_step1 (d : ℂ) (hd0 : d / 2 ≠ 0) : polyJ d 1 = 1 - X := by
  rw [polyJ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hp0 : (ascPochhammer ℂ 0).eval (d / 2) = 1 := by simp
  have hp1 (x : ℂ) : (ascPochhammer ℂ 1).eval x = x := by simp
  simp only [hp0, hp1]
  norm_num
  rw [div_self hd0, map_one, one_mul]
  ring

/-- Closed-form expression for $\mathcal{J}_{d,2}(x)$ away from $d \in \{0, -2\}$. -/
theorem polyJ_step2 (d : ℂ) (hd0 : d / 2 ≠ 0) (hd1 : d / 2 + 1 ≠ 0) :
    polyJ d 2 = 1 - C (2 * (d / 2 + 1) / (d / 2)) * X + X ^ 2 := by
  rw [polyJ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have hp0 (x : ℂ) : (ascPochhammer ℂ 0).eval x = 1 := by simp
  have hp1 (x : ℂ) : (ascPochhammer ℂ 1).eval x = x := by simp
  have hp2 (x : ℂ) : (ascPochhammer ℂ 2).eval x = x * (x + 1) := by
    simp [ascPochhammer_succ_eval]
  simp only [hp0, hp1, hp2]
  norm_num
  have h2 : (d / 2) * (d / 2 + 1) / ((d / 2) * (d / 2 + 1)) = 1 :=
    div_self (mul_ne_zero hd0 hd1)
  rw [h2, map_one]
  ring

/-- Closed-form expression for $\mathcal{J}_{d,3}(x)$ away from $d \in \{0, -2, -4\}$. -/
theorem polyJ_step3 (d : ℂ) (hd0 : d / 2 ≠ 0) (hd1 : d / 2 + 1 ≠ 0) (hd2 : d / 2 + 2 ≠ 0) :
    polyJ d 3 = 1 - C (3 * (d / 2 + 2) / (d / 2)) * X +
      C (3 * (d / 2 + 2) / (d / 2)) * X ^ 2 - X ^ 3 := by
  rw [polyJ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  have hp0 (x : ℂ) : (ascPochhammer ℂ 0).eval x = 1 := by simp
  have hp1 (x : ℂ) : (ascPochhammer ℂ 1).eval x = x := by simp
  have hp2 (x : ℂ) : (ascPochhammer ℂ 2).eval x = x * (x + 1) := by
    simp [ascPochhammer_succ_eval]
  have hp3 (x : ℂ) : (ascPochhammer ℂ 3).eval x = x * (x + 1) * (x + 2) := by
    simp [ascPochhammer_succ_eval]
  simp only [hp0, hp1, hp2, hp3]
  norm_num
  have h2 : 3 * ((d / 2 + 1) * (d / 2 + 1 + 1)) / (d / 2 * (d / 2 + 1)) =
      3 * (d / 2 + 2) / (d / 2) := by
    rw [show 3 * ((d / 2 + 1) * (d / 2 + 1 + 1)) = 3 * (d / 2 + 2) * (d / 2 + 1) by ring,
      show d / 2 * (d / 2 + 1) = (d / 2) * (d / 2 + 1) by ring, mul_div_mul_right _ _ hd1]
  have h3 : (d / 2) * (d / 2 + 1) * (d / 2 + 2) / ((d / 2) * (d / 2 + 1) * (d / 2 + 2)) = 1 :=
    div_self (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  rw [h2, h3, map_one, show (-X : ℂ[X]) ^ 3 = -X ^ 3 by ring]
  ring

/-- Closed-form expression for $\mathcal{J}_{d,4}(x)$ away from $d \in \{0, -2, -4, -6\}$. -/
theorem polyJ_step4 (d : ℂ) (hd0 : d / 2 ≠ 0) (hd1 : d / 2 + 1 ≠ 0) (hd2 : d / 2 + 2 ≠ 0)
    (hd3 : d / 2 + 3 ≠ 0) :
    polyJ d 4 = 1 - C (4 * (d / 2 + 3) / (d / 2)) * X +
      C (6 * ((d / 2 + 2) * (d / 2 + 3)) / (d / 2 * (d / 2 + 1))) * X ^ 2 -
      C (4 * (d / 2 + 3) / (d / 2)) * X ^ 3 + X ^ 4 := by
  rw [polyJ_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hp0 (x : ℂ) : (ascPochhammer ℂ 0).eval x = 1 := by simp
  have hp1 (x : ℂ) : (ascPochhammer ℂ 1).eval x = x := by simp
  have hp2 (x : ℂ) : (ascPochhammer ℂ 2).eval x = x * (x + 1) := by
    simp [ascPochhammer_succ_eval]
  have hp3 (x : ℂ) : (ascPochhammer ℂ 3).eval x = x * (x + 1) * (x + 2) := by
    simp [ascPochhammer_succ_eval]
  have hp4 (x : ℂ) : (ascPochhammer ℂ 4).eval x = x * (x + 1) * (x + 2) * (x + 3) := by
    simp [ascPochhammer_succ_eval]
  simp only [hp0, hp1, hp2, hp3, hp4]
  norm_num
  have hc : Nat.choose 4 2 = 6 := by decide
  have h2 : (Nat.choose 4 2 : ℂ) * ((d / 2 + 2) * (d / 2 + 2 + 1)) / (d / 2 * (d / 2 + 1)) =
      6 * ((d / 2 + 2) * (d / 2 + 3)) / (d / 2 * (d / 2 + 1)) := by
    rw [hc]; norm_num; ring
  have h3 : 4 * ((d / 2 + 1) * (d / 2 + 1 + 1) * (d / 2 + 1 + 2)) /
      (d / 2 * (d / 2 + 1) * (d / 2 + 2)) = 4 * (d / 2 + 3) / (d / 2) := by
    rw [show 4 * ((d / 2 + 1) * (d / 2 + 1 + 1) * (d / 2 + 1 + 2)) =
        4 * (d / 2 + 3) * ((d / 2 + 1) * (d / 2 + 2)) by ring,
      show d / 2 * (d / 2 + 1) * (d / 2 + 2) = (d / 2) * ((d / 2 + 1) * (d / 2 + 2)) by ring,
      mul_div_mul_right _ _ (mul_ne_zero hd1 hd2)]
  have h4 : (d / 2) * (d / 2 + 1) * (d / 2 + 2) * (d / 2 + 3) /
      ((d / 2) * (d / 2 + 1) * (d / 2 + 2) * (d / 2 + 3)) = 1 :=
    div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hd3)
  rw [h2, h3, h4, map_one, show (-X : ℂ[X]) ^ 3 = -X ^ 3 by ring,
    show (-X : ℂ[X]) ^ 4 = X ^ 4 by ring]
  ring

/-- Verification of all 20 entries of Table 1 (`tab:cJ-functions`, `main.tex:1814–1838`) for
$d \in \{1, 2, 3, 4\}$ and $m \in \{0, 1, 2, 3, 4\}$. -/
theorem table1_entries :
    (polyJ 1 0 = 1 ∧ polyJ 1 1 = 1 - X ∧ polyJ 1 2 = 1 - 6 * X + X ^ 2 ∧
      polyJ 1 3 = 1 - 15 * X + 15 * X ^ 2 - X ^ 3 ∧
      polyJ 1 4 = 1 - 28 * X + 70 * X ^ 2 - 28 * X ^ 3 + X ^ 4) ∧
    (polyJ 2 0 = 1 ∧ polyJ 2 1 = 1 - X ∧ polyJ 2 2 = 1 - 4 * X + X ^ 2 ∧
      polyJ 2 3 = 1 - 9 * X + 9 * X ^ 2 - X ^ 3 ∧
      polyJ 2 4 = 1 - 16 * X + 36 * X ^ 2 - 16 * X ^ 3 + X ^ 4) ∧
    (polyJ 3 0 = 1 ∧ polyJ 3 1 = 1 - X ∧ polyJ 3 2 = 1 - C (10 / 3 : ℂ) * X + X ^ 2 ∧
      polyJ 3 3 = 1 - 7 * X + 7 * X ^ 2 - X ^ 3 ∧
      polyJ 3 4 = 1 - 12 * X + C (126 / 5 : ℂ) * X ^ 2 - 12 * X ^ 3 + X ^ 4) ∧
    (polyJ 4 0 = 1 ∧ polyJ 4 1 = 1 - X ∧ polyJ 4 2 = 1 - 3 * X + X ^ 2 ∧
      polyJ 4 3 = 1 - 6 * X + 6 * X ^ 2 - X ^ 3 ∧
      polyJ 4 4 = 1 - 10 * X + 20 * X ^ 2 - 10 * X ^ 3 + X ^ 4) := by
  refine ⟨⟨polyJ_step0 1, polyJ_step1 1 (by norm_num), ?_, ?_, ?_⟩,
    ⟨polyJ_step0 2, polyJ_step1 2 (by norm_num), ?_, ?_, ?_⟩,
    ⟨polyJ_step0 3, polyJ_step1 3 (by norm_num), ?_, ?_, ?_⟩,
    ⟨polyJ_step0 4, polyJ_step1 4 (by norm_num), ?_, ?_, ?_⟩⟩
  all_goals
    first
      | (rw [polyJ_step2 _ (by norm_num) (by norm_num)]
         ext k; simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X,
           coeff_ofNat_mul]; norm_num)
      | (rw [polyJ_step3 _ (by norm_num) (by norm_num) (by norm_num)]
         ext k; simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X,
           coeff_ofNat_mul]; norm_num)
      | (rw [polyJ_step4 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
         ext k; simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X,
           coeff_ofNat_mul]; norm_num)

end

end Papers.arxiv_2601_22140
