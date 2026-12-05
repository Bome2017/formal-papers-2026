module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Reuter, "Computing the Determinant
   via the Generalized Euclidean Algorithm", arXiv:2608.21932, https://arxiv.org/abs/2608.21932.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21932.ModularDet
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deciding Singularity via Fast Linear System Solving and Rectangular Matrix Multiplication

Formalizes Section 2.1 (`sec:singularity`) of Janina Reuter, "Computing the Determinant via the
Generalized Euclidean Algorithm" (`arXiv:2608.21932`):

* Radix-splitting reduction for **Lemma 1 (`lem:MM`, `main.tex:372-375`)**.
* Matrix inversion **Corollary 1 (`main.tex:393-395`)**.
* **Algorithm 2 (`alg:singularity`, `main.tex:400-411`)** and **Lemma 3 (`lem:singularity`,
  `main.tex:413-421`)** deciding singularity of `B ∈ ℤ^{d × d}` in bit complexity
  `Õ(d^{ω(2)} log ‖B‖)`.

## Main definitions

* `signedDigit`, `radixSplit`, `radixRecombine`: signed base-`R` digit decomposition of a
  large-entry matrix `N ∈ ℤ^{d × d}` into `d × (d · K)` small-entry matrices (`‖·‖_∞ < R`).
* `inverseProg`: matrix inversion via linear system solving with right-hand side `I_d`.
* `singularityWithInvProg`, `singularityProg`: Algorithm 2 (`alg:singularity`) as `FreeM DetOp`
  programs (with Cramer/Hadamard entry-size guard before multiplication).

## Main results

* `mul_eq_radixRecombine`, `matInfNorm_radixSplit_lt`: exact algebraic identity and entry-size
  bound underlying Lemma 1 (`lem:MM`).
* `inverseProg_eval`, `corollary_inverse_bitComplexity`: correctness and `Õ(d^{ω(2)} log ‖B‖)`
  bit-complexity reduction for Corollary 1.
* `singularityWithInvProg_eval_nonsingular`, `singularityWithInvProg_eval_singular`,
  `singularityProg_eval_iff_det_eq_zero`: black-box correctness of Algorithm 2 (zero assumptions
  on the linear solver's output when `B` is singular).
* `singularityWithInvProg_bitComplexity`, `lemma_singularity_omega`: exact `Õ(d^{ω(2)} log ‖B‖)`
  bit-complexity proof for Lemma 3 (`lem:singularity`).
-/

public section

namespace Papers.arxiv_2608_21932

open Matrix Finset Cslib
open scoped BigOperators

/-! ### Radix Splitting Underlying Lemma 1 (`lem:MM`) -/

/-- The `t`-th signed base-`R` digit of an integer `a` (for `2 ≤ R`). -/
@[expose] def signedDigit (R : ℕ) (a : ℤ) (t : ℕ) : ℤ :=
  Int.sign a * (((a.natAbs / R ^ t) % R : ℕ) : ℤ)

/-- Every signed base-`R` digit has absolute value strictly less than `R` (for `0 < R`). -/
theorem natAbs_signedDigit_lt {R : ℕ} (hR : 0 < R) (a : ℤ) (t : ℕ) :
    (signedDigit R a t).natAbs < R := by
  simp only [signedDigit, Int.natAbs_mul, Int.natAbs_natCast]
  have hmod : (a.natAbs / R ^ t) % R < R := Nat.mod_lt _ hR
  have hsign : (Int.sign a).natAbs ≤ 1 := by
    rcases Int.lt_trichotomy a 0 with h | rfl | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp
    · simp [Int.sign_eq_one_of_pos h]
  calc (Int.sign a).natAbs * ((a.natAbs / R ^ t) % R)
      ≤ 1 * ((a.natAbs / R ^ t) % R) := Nat.mul_le_mul_right _ hsign
    _ = (a.natAbs / R ^ t) % R := one_mul _
    _ < R := hmod

/-- Base-`R` expansion of a natural number `n < R^K`. -/
private theorem nat_eq_sum_digits {R K n : ℕ} (hR : 0 < R) (hn : n < R ^ K) :
    n = ∑ t : Fin K, ((n / R ^ t.val) % R) * R ^ t.val := by
  induction K generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this; simp
  | succ K ih =>
    have hdiv : n / R < R ^ K := by
      rw [Nat.div_lt_iff_lt_mul hR, ← pow_succ]
      exact hn
    have hih := ih hdiv
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hstep : ∑ i : Fin K, (n / (R * R ^ i.val)) % R * (R * R ^ i.val) =
        R * ∑ i : Fin K, ((n / R) / R ^ i.val) % R * R ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.div_div_eq_div_mul]
      ring
    rw [hstep, ← hih]
    exact (Nat.mod_add_div n R).symm

/-- Exact signed base-`R` reconstruction for any integer `a` with `|a| < R^K`. -/
theorem int_eq_sum_signedDigit {R K : ℕ} {a : ℤ} (hR : 0 < R) (ha : a.natAbs < R ^ K) :
    a = ∑ t : Fin K, signedDigit R a t.val * (R : ℤ) ^ t.val := by
  have hnat := nat_eq_sum_digits hR ha
  have hz : (a.natAbs : ℤ) =
    ∑ t : Fin K, (((a.natAbs / R ^ t.val) % R : ℕ) : ℤ) * (R : ℤ) ^ t.val := by
    exact_mod_cast hnat
  calc a = Int.sign a * (a.natAbs : ℤ) := (Int.sign_mul_natAbs a).symm
    _ = Int.sign a * ∑ t : Fin K, (((a.natAbs / R ^ t.val) % R : ℕ) : ℤ) * (R : ℤ) ^ t.val := by
        rw [hz]
    _ = ∑ t : Fin K, Int.sign a * ((((a.natAbs / R ^ t.val) % R : ℕ) : ℤ) * (R : ℤ) ^ t.val) :=
        Finset.mul_sum _ _ _
    _ = ∑ t : Fin K, signedDigit R a t.val * (R : ℤ) ^ t.val := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [signedDigit, mul_assoc]

/-- Spread each column of `N ∈ ℤ^{d × d}` into `K` base-`R` digit columns, producing a
rectangular `d × (d · K)` matrix with entries strictly smaller than `R` in absolute value
(`main.tex:251-252`, Lemma 1). -/
@[expose] def radixSplit {d : ℕ} (R K : ℕ) (N : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin d × Fin K) ℤ :=
  Matrix.of fun j p ↦ signedDigit R (N j p.1) p.2.val

/-- Recombine the base-`R` digit columns of a product `P ∈ ℤ^{d × (d · K)}` back into a
`d × d` integer matrix. -/
@[expose] def radixRecombine {d : ℕ} (R K : ℕ) (P : Matrix (Fin d) (Fin d × Fin K) ℤ) :
    Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i k ↦ ∑ t : Fin K, P i (k, t) * (R : ℤ) ^ t.val

/-- Every entry of `radixSplit R K N` has absolute value strictly less than `R`. -/
theorem natAbs_radixSplit_lt {d : ℕ} {R : ℕ} (hR : 0 < R) (K : ℕ)
    (N : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) (p : Fin d × Fin K) :
    (radixSplit R K N j p).natAbs < R :=
  natAbs_signedDigit_lt hR (N j p.1) p.2.val

/-- **Algebraic identity underlying Lemma 1 (`lem:MM`, `main.tex:251-252, 372-375`)**:
if `‖N‖_∞ < R^K` (`R > 0`), then `M * N = radixRecombine R K (M * radixSplit R K N)`. -/
theorem mul_eq_radixRecombine {d : ℕ} {R K : ℕ} (hR : 0 < R)
    (M N : Matrix (Fin d) (Fin d) ℤ) (hN : matInfNorm N < R ^ K) :
    M * N = radixRecombine R K (M * radixSplit R K N) := by
  ext i k
  simp only [radixRecombine, Matrix.of_apply, Matrix.mul_apply, radixSplit]
  calc ∑ j : Fin d, M i j * N j k
      = ∑ j : Fin d, M i j * ∑ t : Fin K, signedDigit R (N j k) t.val * (R : ℤ) ^ t.val := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjk : (N j k).natAbs < R ^ K := (natAbs_entry_le_matInfNorm N j k).trans_lt hN
        rw [← int_eq_sum_signedDigit hR hjk]
    _ = ∑ j : Fin d, ∑ t : Fin K, M i j * (signedDigit R (N j k) t.val * (R : ℤ) ^ t.val) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    _ = ∑ t : Fin K, ∑ j : Fin d, M i j * (signedDigit R (N j k) t.val * (R : ℤ) ^ t.val) :=
        Finset.sum_comm
    _ = ∑ t : Fin K, (∑ j : Fin d, M i j * signedDigit R (N j k) t.val) * (R : ℤ) ^ t.val := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Number of `d × d^2` rectangular matrix-multiplication blocks needed to cover `d × (d · K)`
digit columns: `⌈K / d⌉ = (K + d - 1) / d`. -/
@[expose] def rectBlockCount (d K : ℕ) : ℕ := (K + d - 1) / d

/-- **Bit-complexity accounting for Lemma 1 (`lem:MM`, `main.tex:372-375`)**:
if `K ≤ C_K · d · (log₂(d + L + 2))^{k_K}` (reflecting `log ‖N‖ ∈ Õ(d log ‖M‖)` with base `2^L`),
each of the `⌈K / d⌉` rectangular `d × d` by `d × d^2` multiplications costs `Õ(d^α · L)`
(`3 ≤ α`), and digit recombination costs `O(d^2 · K · (L + log d))`, then total bit cost is
`Õ(d^α · L)` (at `α = rectOmega ℚ 2 = ω(2)`: `Õ(d^{ω(2)} log ‖M‖)`). -/
theorem lemma_MM_radix_bitComplexity {α : ℝ} (hα : 3 ≤ α)
    {T_rect : ℕ → ℕ → ℝ} (hTrect : IsSoftO2 T_rect (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)))
    {C_K : ℝ} {k_K : ℕ} (hCK : 0 < C_K) (K : ℕ → ℕ → ℕ)
    (hK : ∀ d L, 1 ≤ d → 1 ≤ L →
      (K d L : ℝ) ≤ C_K * (d : ℝ) * polylogFactor k_K (d + L)) :
    IsSoftO2
      (fun d L ↦ (rectBlockCount d (K d L) : ℝ) * T_rect d L +
        (d : ℝ) ^ 2 * (K d L : ℝ) * ((L : ℝ) + (Cslib.RAM.bitLength d : ℝ)))
      (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) := by
  obtain ⟨C_r, k_r, hCr, hbr⟩ := hTrect
  let C : ℝ := (C_K + 1) * C_r + 3 * C_K
  let k : ℕ := k_K + k_r + 1
  refine ⟨C, k, by positivity, fun d L hd hL ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hblock_le : (rectBlockCount d (K d L) : ℝ) ≤ (K d L : ℝ) / (d : ℝ) + 1 := by
    have hnat : rectBlockCount d (K d L) ≤ K d L / d + 1 := by
      simp only [rectBlockCount]
      have h1 : K d L + d - 1 ≤ K d L + d := by omega
      calc (K d L + d - 1) / d ≤ (K d L + d) / d := Nat.div_le_div_right h1
        _ = K d L / d + 1 := Nat.add_div_right _ (by omega)
    have hdiv : ((K d L / d : ℕ) : ℝ) ≤ (K d L : ℝ) / (d : ℝ) :=
      Nat.cast_div_le
    calc (rectBlockCount d (K d L) : ℝ) ≤ ((K d L / d + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ((K d L / d : ℕ) : ℝ) + 1 := by push_cast; rfl
      _ ≤ (K d L : ℝ) / (d : ℝ) + 1 := by linarith
  have hKdiv : (K d L : ℝ) / (d : ℝ) ≤ C_K * polylogFactor k_K (d + L) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
    calc (K d L : ℝ) ≤ C_K * (d : ℝ) * polylogFactor k_K (d + L) := hK d L hd hL
      _ = C_K * polylogFactor k_K (d + L) * (d : ℝ) := by ring
  have hpf1 : (1 : ℝ) ≤ polylogFactor k_K (d + L) := one_le_polylogFactor k_K (d + L)
  have hblock_bound : (rectBlockCount d (K d L) : ℝ) ≤
      (C_K + 1) * polylogFactor k_K (d + L) := by
    linarith
  have hT_bound : T_rect d L ≤ C_r * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k_r (d + L) :=
    hbr d L hd hL
  have hterm1 : (rectBlockCount d (K d L) : ℝ) * T_rect d L ≤
      (C_K + 1) * C_r * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k (d + L) := by
    have hpf_le : polylogFactor (k_K + k_r) (d + L) ≤ polylogFactor k (d + L) :=
      polylogFactor_mono_left (by omega) (d + L)
    calc (rectBlockCount d (K d L) : ℝ) * T_rect d L
        ≤ ((C_K + 1) * polylogFactor k_K (d + L)) *
            (C_r * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k_r (d + L)) := by
          rcases le_or_gt 0 (T_rect d L) with hT0 | hTneg
          · exact mul_le_mul hblock_bound hT_bound hT0 (by positivity)
          · have h1 : (rectBlockCount d (K d L) : ℝ) * T_rect d L ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hTneg.le
            have h2 : (0 : ℝ) ≤ ((C_K + 1) * polylogFactor k_K (d + L)) *
                (C_r * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k_r (d + L)) := by
              have := one_le_polylogFactor k_r (d + L)
              positivity
            exact h1.trans h2
      _ = (C_K + 1) * C_r * ((d : ℝ) ^ α * (L : ℝ)) *
            (polylogFactor k_K (d + L) * polylogFactor k_r (d + L)) := by ring
      _ = (C_K + 1) * C_r * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor (k_K + k_r) (d + L) := by
          rw [polylogFactor_mul]
      _ ≤ (C_K + 1) * C_r * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k (d + L) :=
          mul_le_mul_of_nonneg_left hpf_le (by positivity)
  have hd3_le_α : (d : ℝ) ^ (3 : ℕ) ≤ (d : ℝ) ^ α := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by exact_mod_cast hα)
  have hbitd : (Cslib.RAM.bitLength d : ℝ) ≤ 2 * polylogFactor 1 (d + L) :=
    bitLength_le_two_mul_polylogFactor_one d L
  have hLbit : (L : ℝ) + (Cslib.RAM.bitLength d : ℝ) ≤ 3 * (L : ℝ) * polylogFactor 1 (d + L) := by
    have hp1 : (1 : ℝ) ≤ polylogFactor 1 (d + L) := one_le_polylogFactor 1 (d + L)
    nlinarith
  have hterm2 : (d : ℝ) ^ 2 * (K d L : ℝ) * ((L : ℝ) + (Cslib.RAM.bitLength d : ℝ)) ≤
      3 * C_K * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k (d + L) := by
    have hpf_le : polylogFactor (k_K + 1) (d + L) ≤ polylogFactor k (d + L) :=
      polylogFactor_mono_left (by omega) (d + L)
    have h1 : (d : ℝ) ^ 2 * (K d L : ℝ) ≤
        C_K * (d : ℝ) ^ (3 : ℕ) * polylogFactor k_K (d + L) := by
      have hk := hK d L hd hL
      have := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ (d : ℝ) ^ 2 by positivity)
      linarith [show (d : ℝ) ^ 2 * (C_K * (d : ℝ) * polylogFactor k_K (d + L)) =
        C_K * (d : ℝ) ^ (3 : ℕ) * polylogFactor k_K (d + L) by ring]
    calc (d : ℝ) ^ 2 * (K d L : ℝ) * ((L : ℝ) + (Cslib.RAM.bitLength d : ℝ))
        ≤ (C_K * (d : ℝ) ^ (3 : ℕ) * polylogFactor k_K (d + L)) *
            (3 * (L : ℝ) * polylogFactor 1 (d + L)) :=
          mul_le_mul h1 hLbit (by positivity) (by positivity)
      _ = 3 * C_K * ((d : ℝ) ^ (3 : ℕ) * (L : ℝ)) *
            (polylogFactor k_K (d + L) * polylogFactor 1 (d + L)) := by ring
      _ = 3 * C_K * ((d : ℝ) ^ (3 : ℕ) * (L : ℝ)) * polylogFactor (k_K + 1) (d + L) := by
          rw [polylogFactor_mul]
      _ ≤ 3 * C_K * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor k (d + L) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hd3_le_α (by positivity)) (by positivity))
            hpf_le (by linarith [one_le_polylogFactor (k_K + 1) (d + L)]) (by positivity)
  simp only [C]
  linarith

/-! ### Corollary 1: Matrix Inversion via Linear System Solving -/

/-- **Matrix inversion program (Corollary 1, §2.1 `main.tex:393-395`)**:
solves `B X = I_d` via a single call to the linear system solver `DetOp.linSys`. -/
@[expose] def inverseProg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    FreeM DetOp (Option (Matrix (Fin d) (Fin d) ℚ)) :=
  FreeM.lift (DetOp.linSys B 1)

/-- Correctness of `inverseProg` on nonsingular matrices `B`. -/
theorem inverseProg_eval {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0)
    (eval : {ι : Type} → DetOp ι → ι)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ)) :
    (inverseProg B).eval eval = some (B.map (Int.cast : ℤ → ℚ))⁻¹ := by
  obtain ⟨X, hXeval, hXeq⟩ := hLS B 1 hB
  simp only [inverseProg, FreeM.eval_lift, hXeval]
  congr 1
  have hdetQ : (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have h1 : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
    rw [h1]; exact_mod_cast hB
  have hunit : IsUnit (B.map (Int.cast : ℤ → ℚ)).det := isUnit_iff_ne_zero.mpr hdetQ
  have h1 : (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℚ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1] at hXeq
  calc X = 1 * X := (Matrix.one_mul X).symm
    _ = ((B.map (Int.cast : ℤ → ℚ))⁻¹ * (B.map (Int.cast : ℤ → ℚ))) * X := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (B.map (Int.cast : ℤ → ℚ))⁻¹ * ((B.map (Int.cast : ℤ → ℚ)) * X) := Matrix.mul_assoc _ _ _
    _ = (B.map (Int.cast : ℤ → ℚ))⁻¹ := by rw [hXeq, Matrix.mul_one]

/-- **Corollary 1 (`main.tex:393-395`)**: given a linear-system solver for `M X = R`
(`matBitSize R ≤ d · matBitSize M`) running in bit complexity `Õ(d^α log ‖M‖)`, the inverse of
a nonsingular matrix `B ∈ ℤ^{d × d}` is computed by `inverseProg B` in bit complexity
`Õ(d^α log ‖B‖)` (at `α = rectOmega ℚ 2 = ω(2)`: `Õ(d^{ω(2)} log ‖B‖)`). -/
theorem corollary_inverse_bitComplexity {α : ℝ}
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    {T_LS : ℕ → ℕ → ℝ}
    (hw_LS : ∀ {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matBitSize R ≤ d * matBitSize M →
      weight (DetOp.linSys M R) ≤ T_LS d (matBitSize M))
    (hTLS : IsSoftO2 T_LS (fun d L ↦ (d : ℝ) ^ α * (L : ℝ))) :
    (∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), B.det ≠ 0 →
      (inverseProg B).eval eval = some (B.map (Int.cast : ℤ → ℚ))⁻¹) ∧
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) ∧
      ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), 1 ≤ d →
        (inverseProg B).cost eval weight ≤ T d (matBitSize B) := by
  refine ⟨fun B hB ↦ inverseProg_eval B hB eval hLS, T_LS, hTLS, fun B hd ↦ ?_⟩
  simp only [inverseProg, FreeM.cost_lift]
  refine hw_LS B 1 hd ?_
  rw [matBitSize_one hd]
  exact Nat.mul_pos hd (one_le_matBitSize B)

/-! ### Algorithm 2 (`alg:singularity`) and Lemma 3 (`lem:singularity`) -/

/-- **Algorithm 2 (`alg:singularity`, §2.1 `main.tex:400-411`)**, returning `(isSingular, optInv)`:
attempts to solve `B X = I_d` using Lemma 2 (`DetOp.linSys`), clears denominators and checks the
Cramer/Hadamard size bound `H = (d · ‖B‖_∞)^d`, multiplies `B * (L · X)` via Lemma 1
(`DetOp.intMatMul`), and checks `B * (L · X) = L · I_d`. When `B` is nonsingular, also returns
`some B⁻¹` for reuse in Algorithm 3 line 3 (`main.tex:507`). -/
@[expose] def singularityWithInvProg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    FreeM DetOp (Bool × Option (Matrix (Fin d) (Fin d) ℚ)) := do
  let res ← FreeM.lift (DetOp.linSys B 1)
  match res with
  | none => pure (true, none)
  | some X =>
    let H := (d * matInfNorm B) ^ d
    let cleared ← FreeM.lift (DetOp.clearDenoms H X)
    match cleared with
    | none => pure (true, none)
    | some (L, N) =>
      let P ← FreeM.lift (DetOp.intMatMul B N)
      let ok ← FreeM.lift (DetOp.checkScaledId P L)
      if ok then pure (false, some X) else pure (true, none)

/-- Boolean singularity decision of Algorithm 2 (`alg:singularity`). -/
@[expose] def singularityProg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) : FreeM DetOp Bool :=
  Prod.fst <$> singularityWithInvProg B

/-- Evaluation of Algorithm 2 on a nonsingular matrix `B`: returns `(false, some B⁻¹)`. -/
theorem singularityWithInvProg_eval_nonsingular {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0)
    (eval : {ι : Type} → DetOp ι → ι)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))) :
    (singularityWithInvProg B).eval eval = (false, some (B.map (Int.cast : ℤ → ℚ))⁻¹) := by
  have hinv := inverseProg_eval B hB eval hLS
  simp only [inverseProg, FreeM.eval_lift] at hinv
  set X : Matrix (Fin d) (Fin d) ℚ := (B.map (Int.cast : ℤ → ℚ))⁻¹
  have hLle : ratMatrixDenLcm X ≤ (d * matInfNorm B) ^ d :=
    ratMatrixDenLcm_inv_le_hadamard B hB
  have hNle : matInfNorm (clearRatMatrixDen X) ≤ (d * matInfNorm B) ^ d :=
    matInfNorm_clearRatMatrixDen_inv_le_hadamard B hB
  have hBX : (B.map (Int.cast : ℤ → ℚ)) * X = 1 := by
    have hdetQ : (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      have h1 : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
      rw [h1]; exact_mod_cast hB
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ)
  have hBN : B * clearRatMatrixDen X =
      (ratMatrixDenLcm X : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) :=
    (mul_eq_one_iff_clearRatMatrixDen B X).mp hBX
  simp only [singularityWithInvProg, FreeM.eval_bind, FreeM.eval_lift, hinv, hClear, hLle, hNle,
    and_self, ↓reduceIte, hMM, hCheck, hBN, decide_true, FreeM.eval_pure]

/-- Evaluation of Algorithm 2 on a singular matrix `B`: returns `(true, none)`, regardless of
whether `eval (DetOp.linSys B 1)` fails (`none`) or returns an arbitrary bogus matrix `some X`
(`main.tex:398, 420`). -/
theorem singularityWithInvProg_eval_singular {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det = 0)
    (eval : {ι : Type} → DetOp ι → ι)
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))) :
    (singularityWithInvProg B).eval eval = (true, none) := by
  simp only [singularityWithInvProg, FreeM.eval_bind, FreeM.eval_lift]
  cases eval (DetOp.linSys B 1) with
  | none => simp [FreeM.eval_pure]
  | some X =>
    simp only [FreeM.eval_bind, FreeM.eval_lift, hClear]
    split_ifs with hbound
    · simp only [FreeM.eval_bind, FreeM.eval_lift, hMM, hCheck]
      have hne : B * clearRatMatrixDen X ≠
          (ratMatrixDenLcm X : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        intro heq
        have hBX : (B.map (Int.cast : ℤ → ℚ)) * X = 1 :=
          (mul_eq_one_iff_clearRatMatrixDen B X).mpr heq
        have hdet : (B.map (Int.cast : ℤ → ℚ)).det * X.det = 1 := by
          rw [← Matrix.det_mul, hBX, Matrix.det_one]
        have hdet0 : (B.map (Int.cast : ℤ → ℚ)).det = 0 := by
          have h1 : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
            simpa using (RingHom.map_det (Int.castRingHom ℚ) B).symm
          rw [h1, hB, Int.cast_zero]
        rw [hdet0, zero_mul] at hdet
        exact zero_ne_one hdet
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
    · simp [FreeM.eval_pure]

/-- **Lemma 3 (Correctness, `lem:singularity`, §2.1 `main.tex:413-421`)**:
Algorithm 2 returns `true` iff `B` is singular (`B.det = 0`). -/
theorem singularityProg_eval_iff_det_eq_zero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (eval : {ι : Type} → DetOp ι → ι)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))) :
    (singularityProg B).eval eval = true ↔ B.det = 0 := by
  simp only [singularityProg, FreeM.eval_map]
  by_cases hB : B.det = 0
  · rw [singularityWithInvProg_eval_singular B hB eval hMM hClear hCheck]
    simp [hB]
  · rw [singularityWithInvProg_eval_nonsingular B hB eval hLS hMM hClear hCheck]
    simp [hB]

/-- **Lemma 3 (Bit complexity reduction, general exponent `α ≥ 3`, §2.1 `main.tex:413-421`)**:
if Lemma 2 (`linSys`) and Lemma 1 (`intMatMul` when `matBitSize N ≤ bitLength ((d · ‖M‖_∞)^d)`)
have bit complexity `Õ(d^α log ‖M‖)`, and denominator clearing + equality checking against the
Hadamard bound `H = (d · ‖B‖_∞)^d` take `Õ(d^2 · bitLength H) = Õ(d^3 log ‖B‖)` bit operations,
then Algorithm 2 runs in bit complexity `Õ(d^α log ‖B‖)`. -/
theorem singularityWithInvProg_bitComplexity {α : ℝ} (hα : 3 ≤ α)
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    {T_LS T_MM T_clr T_chk : ℕ → ℕ → ℝ}
    (hT_nonneg : ∀ d L, 1 ≤ d → 1 ≤ L →
      0 ≤ T_LS d L ∧ 0 ≤ T_MM d L ∧ 0 ≤ T_clr d L ∧ 0 ≤ T_chk d L)
    (hw_LS : ∀ {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matBitSize R ≤ d * matBitSize M →
      weight (DetOp.linSys M R) ≤ T_LS d (matBitSize M))
    (hw_MM : ∀ {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matInfNorm N ≤ (d * matInfNorm M) ^ d →
      weight (DetOp.intMatMul M N) ≤ T_MM d (matBitSize M))
    (hw_clr : ∀ {d : ℕ} (H : ℕ) (X : Matrix (Fin d) (Fin d) ℚ),
      1 ≤ d → weight (DetOp.clearDenoms H X) ≤ T_clr d (Cslib.RAM.bitLength H))
    (hw_chk : ∀ {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (L : ℕ),
      1 ≤ d → weight (DetOp.checkScaledId P L) ≤
        T_chk d (max (matBitSize P) (Cslib.RAM.bitLength L)))
    (hTclr_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_clr d b₁ ≤ T_clr d b₂)
    (hTchk_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_chk d b₁ ≤ T_chk d b₂)
    (hTLS : IsSoftO2 T_LS (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)))
    (hTMM : IsSoftO2 T_MM (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)))
    (hTclr : IsSoftO2 T_clr (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ)))
    (hTchk : IsSoftO2 T_chk (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ))) :
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) ∧
      ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), 1 ≤ d →
        (singularityWithInvProg B).cost eval weight ≤ T d (matBitSize B) := by
  -- Bound the bit-length of Hadamard entries `H = (d * ‖B‖)^d` and product `P = B * N`.
  let bH : ℕ → ℕ → ℕ := fun d L ↦ d * (Cslib.RAM.bitLength d + L) + 1
  let bP : ℕ → ℕ → ℕ := fun d L ↦ Cslib.RAM.bitLength d + L + bH d L
  let T : ℕ → ℕ → ℝ := fun d L ↦
    T_LS d L + T_clr d (bH d L) + T_MM d L + T_chk d (bP d L)
  refine ⟨T, ?_, ?_⟩
  · -- Prove `IsSoftO2 T (fun d L ↦ d^α * L)`
    obtain ⟨C3, k3, hC3, hb3⟩ := hTclr
    obtain ⟨C4, k4, hC4, hb4⟩ := hTchk
    have hbH_bound : ∀ d L, 1 ≤ d → 1 ≤ L →
        (bH d L : ℝ) ≤ 4 * (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
      intro d L hd hL
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hbd := bitLength_le_two_mul_polylogFactor_one d L
      have hp1 : (1 : ℝ) ≤ polylogFactor 1 (d + L) := one_le_polylogFactor 1 (d + L)
      have h1 : (d : ℝ) * polylogFactor 1 (d + L) ≤
          (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
        nlinarith [mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ d)]
      have h2 : (d : ℝ) * (L : ℝ) ≤ (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) :=
        le_mul_of_one_le_right (by positivity) hp1
      have h3 : (1 : ℝ) ≤ (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
        nlinarith
      simp only [bH, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      nlinarith
    have hbP_bound : ∀ d L, 1 ≤ d → 1 ≤ L →
        (bP d L : ℝ) ≤ 7 * (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
      intro d L hd hL
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hbd := bitLength_le_two_mul_polylogFactor_one d L
      have hp1 : (1 : ℝ) ≤ polylogFactor 1 (d + L) := one_le_polylogFactor 1 (d + L)
      have hbH := hbH_bound d L hd hL
      have h1 : polylogFactor 1 (d + L) ≤ (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
        have hdL : (1 : ℝ) ≤ (d : ℝ) * (L : ℝ) := by nlinarith
        exact le_mul_of_one_le_left (by linarith) hdL
      have h2 : (L : ℝ) ≤ (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L) := by
        have hdP : (1 : ℝ) ≤ (d : ℝ) * polylogFactor 1 (d + L) := by nlinarith
        nlinarith
      simp only [bP, Nat.cast_add]
      nlinarith
    have hbitd_le_d : ∀ d : ℕ, 1 ≤ d → Cslib.RAM.bitLength d ≤ d + 1 := by
      intro d _
      have h1 : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
      simp only [Cslib.RAM.bitLength]; omega
    have hclr_soft : IsSoftO2 (fun d L ↦ T_clr d (bH d L)) (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) := by
      refine ⟨4 * C3 * (4 : ℝ) ^ k3, k3 + 1, by positivity, fun d L hd hL ↦ ?_⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hd3_le : (d : ℝ) ^ (3 : ℕ) ≤ (d : ℝ) ^ α := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by exact_mod_cast hα)
      have h1 := hb3 d (bH d L) hd (by simp [bH])
      have hsum_le : d + bH d L ≤ 8 * (d + L) ^ 2 := by
        have hbd := hbitd_le_d d hd
        simp only [bH]
        nlinarith
      have hpf : polylogFactor k3 (d + bH d L) ≤ (4 : ℝ) ^ k3 * polylogFactor k3 (d + L) :=
        polylogFactor_le_four_pow_of_sq_bound k3 hd hL hsum_le
      have hp1_nn : 0 ≤ polylogFactor 1 (d + L) := by linarith [one_le_polylogFactor 1 (d + L)]
      calc T_clr d (bH d L)
          ≤ C3 * ((d : ℝ) ^ 2 * (bH d L : ℝ)) * polylogFactor k3 (d + bH d L) := h1
        _ ≤ C3 * ((d : ℝ) ^ 2 * (4 * (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L))) *
              ((4 : ℝ) ^ k3 * polylogFactor k3 (d + L)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hbH_bound d L hd hL) (by positivity)) hC3.le)
              hpf (by linarith [one_le_polylogFactor k3 (d + bH d L)]) (by positivity)
        _ = 4 * C3 * (4 : ℝ) ^ k3 * ((d : ℝ) ^ (3 : ℕ) * (L : ℝ)) *
              (polylogFactor k3 (d + L) * polylogFactor 1 (d + L)) := by ring
        _ = 4 * C3 * (4 : ℝ) ^ k3 * ((d : ℝ) ^ (3 : ℕ) * (L : ℝ)) *
              polylogFactor (k3 + 1) (d + L) := by rw [polylogFactor_mul]
        _ ≤ 4 * C3 * (4 : ℝ) ^ k3 * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor (k3 + 1) (d + L) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hd3_le (by positivity)) (by positivity))
              (by linarith [one_le_polylogFactor (k3 + 1) (d + L)])
    have hchk_soft : IsSoftO2 (fun d L ↦ T_chk d (bP d L)) (fun d L ↦ (d : ℝ) ^ α * (L : ℝ)) := by
      refine ⟨7 * C4 * (4 : ℝ) ^ k4, k4 + 1, by positivity, fun d L hd hL ↦ ?_⟩
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hd3_le : (d : ℝ) ^ (3 : ℕ) ≤ (d : ℝ) ^ α := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by exact_mod_cast hα)
      have h1 := hb4 d (bP d L) hd (by simp only [bP, bH]; omega)
      have hsum_le : d + bP d L ≤ 8 * (d + L) ^ 2 := by
        have hbd := hbitd_le_d d hd
        simp only [bP, bH]
        nlinarith
      have hpf : polylogFactor k4 (d + bP d L) ≤ (4 : ℝ) ^ k4 * polylogFactor k4 (d + L) :=
        polylogFactor_le_four_pow_of_sq_bound k4 hd hL hsum_le
      have hp1_nn : 0 ≤ polylogFactor 1 (d + L) := by linarith [one_le_polylogFactor 1 (d + L)]
      calc T_chk d (bP d L)
          ≤ C4 * ((d : ℝ) ^ 2 * (bP d L : ℝ)) * polylogFactor k4 (d + bP d L) := h1
        _ ≤ C4 * ((d : ℝ) ^ 2 * (7 * (d : ℝ) * (L : ℝ) * polylogFactor 1 (d + L))) *
              ((4 : ℝ) ^ k4 * polylogFactor k4 (d + L)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hbP_bound d L hd hL) (by positivity)) hC4.le)
              hpf (by linarith [one_le_polylogFactor k4 (d + bP d L)]) (by positivity)
        _ = 7 * C4 * (4 : ℝ) ^ k4 * ((d : ℝ) ^ (3 : ℕ) * (L : ℝ)) *
              (polylogFactor k4 (d + L) * polylogFactor 1 (d + L)) := by ring
        _ = 7 * C4 * (4 : ℝ) ^ k4 * ((d : ℝ) ^ (3 : ℕ) * (L : ℝ)) *
              polylogFactor (k4 + 1) (d + L) := by rw [polylogFactor_mul]
        _ ≤ 7 * C4 * (4 : ℝ) ^ k4 * ((d : ℝ) ^ α * (L : ℝ)) * polylogFactor (k4 + 1) (d + L) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hd3_le (by positivity)) (by positivity))
              (by linarith [one_le_polylogFactor (k4 + 1) (d + L)])
    have hf0 : ∀ d L : ℕ, 1 ≤ d → 1 ≤ L → (0 : ℝ) ≤ (d : ℝ) ^ α * (L : ℝ) :=
      fun _ _ _ _ ↦ by positivity
    exact isSoftO2_add (isSoftO2_add (isSoftO2_add hTLS hclr_soft hf0) hTMM hf0) hchk_soft hf0
  · -- Prove per-instance cost bound `(singularityWithInvProg B).cost ≤ T d (matBitSize B)`
    intro d B hd
    set L := matBitSize B
    have hL1 : 1 ≤ L := one_le_matBitSize B
    have hLS_le : weight (DetOp.linSys B 1) ≤ T_LS d L := by
      refine hw_LS B 1 hd ?_
      rw [matBitSize_one hd]
      exact Nat.mul_pos hd hL1
    have hnn := hT_nonneg d L hd hL1
    have hnn_clr : 0 ≤ T_clr d (bH d L) := (hT_nonneg d (bH d L) hd (by simp [bH])).2.2.1
    have hnn_chk : 0 ≤ T_chk d (bP d L) :=
      (hT_nonneg d (bP d L) hd (by simp only [bP, bH]; omega)).2.2.2
    simp only [singularityWithInvProg, FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift]
    cases eval (DetOp.linSys B 1) with
    | none =>
      simp only [FreeM.cost_pure, add_zero, T]
      linarith [hnn.2.1]
    | some X =>
      set H := (d * matInfNorm B) ^ d
      have hH_bits : Cslib.RAM.bitLength H ≤ bH d L := bitLength_pow_mul_le d (matInfNorm B)
      have hclr_le : weight (DetOp.clearDenoms H X) ≤ T_clr d (bH d L) :=
        (hw_clr H X hd).trans (hTclr_mono hH_bits)
      simp only [FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift, hClear]
      split_ifs with hbound
      · set DL := ratMatrixDenLcm X
        set N := clearRatMatrixDen X
        have hMM_le : weight (DetOp.intMatMul B N) ≤ T_MM d L := hw_MM B N hd hbound.2
        have hP_norm : matInfNorm (B * N) ≤ d * matInfNorm B * matInfNorm N := by
          refine matInfNorm_le_of_forall _ fun i j ↦ ?_
          have habs : |(B * N) i j| ≤ ((d * matInfNorm B * matInfNorm N : ℕ) : ℤ) := by
            simp only [Matrix.mul_apply]
            calc |∑ k : Fin d, B i k * N k j|
                ≤ ∑ k : Fin d, |B i k * N k j| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k : Fin d, |B i k| * |N k j| :=
                  Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
              _ ≤ ∑ _k : Fin d, (matInfNorm B : ℤ) * (matInfNorm N : ℤ) :=
                  Finset.sum_le_sum fun k _ ↦ mul_le_mul (abs_entry_le_matInfNorm B i k)
                    (abs_entry_le_matInfNorm N k j) (abs_nonneg _) (Int.natCast_nonneg _)
              _ = ((d * matInfNorm B * matInfNorm N : ℕ) : ℤ) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  push_cast; ring
          rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
          exact habs
        have hP_bits : matBitSize (B * N) ≤ bP d L := by
          have h1 := matBitSize_le_bitLength_of_infNorm_le (B * N) hP_norm
          have h2 := Cslib.RAM.bitLength_mul_le (d * matInfNorm B) (matInfNorm N)
          have h3 := Cslib.RAM.bitLength_mul_le d (matInfNorm B)
          have h4 := Cslib.RAM.bitLength_mono hbound.2
          have hL_eq : L = Cslib.RAM.bitLength (matInfNorm B) := matBitSize_eq_bitLength B
          simp only [bP]
          omega
        have hDL_bits : Cslib.RAM.bitLength DL ≤ bP d L := by
          have h1 := Cslib.RAM.bitLength_mono hbound.1
          simp only [bP]
          omega
        have hchk_le : weight (DetOp.checkScaledId (B * N) DL) ≤ T_chk d (bP d L) :=
          (hw_chk (B * N) DL hd).trans (hTchk_mono (max_le hP_bits hDL_bits))
        simp only [FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift, hMM]
        by_cases hok : eval (DetOp.checkScaledId (B * N) DL) = true
        · simp only [hok, ↓reduceIte, FreeM.cost_pure, add_zero, T]; linarith
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, FreeM.cost_pure, add_zero, T]; linarith
      · simp only [FreeM.cost_pure, add_zero, T]
        linarith [hnn.2.1]

/-- **Lemma 3 (`lem:singularity`, §2.1 `main.tex:413-421`) at exponent `ω(2) = rectOmega ℚ 2`**:
Algorithm 2 correctly decides whether `B ∈ ℤ^{d × d}` is singular in bit complexity
`Õ(d^{ω(2)} log ‖B‖)`. -/
theorem lemma_singularity_omega
    (eval : {ι : Type} → DetOp ι → ι) (weight : {ι : Type} → DetOp ι → ℝ)
    (hLS : ∀ {k : ℕ} (M R : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 →
      ∃ X, eval (DetOp.linSys M R) = some X ∧
        (M.map (Int.cast : ℤ → ℚ)) * X = R.map (Int.cast : ℤ → ℚ))
    (hMM : ∀ {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℤ),
      eval (DetOp.intMatMul M N) = M * N)
    (hClear : ∀ {k : ℕ} (H : ℕ) (X : Matrix (Fin k) (Fin k) ℚ),
      eval (DetOp.clearDenoms H X) =
        if ratMatrixDenLcm X ≤ H ∧ matInfNorm (clearRatMatrixDen X) ≤ H then
          some (ratMatrixDenLcm X, clearRatMatrixDen X)
        else none)
    (hCheck : ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (L : ℕ),
      eval (DetOp.checkScaledId P L) =
        decide (P = (L : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ)))
    {T_LS T_MM T_clr T_chk : ℕ → ℕ → ℝ}
    (hT_nonneg : ∀ d L, 1 ≤ d → 1 ≤ L →
      0 ≤ T_LS d L ∧ 0 ≤ T_MM d L ∧ 0 ≤ T_clr d L ∧ 0 ≤ T_chk d L)
    (hw_LS : ∀ {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matBitSize R ≤ d * matBitSize M →
      weight (DetOp.linSys M R) ≤ T_LS d (matBitSize M))
    (hw_MM : ∀ {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ),
      1 ≤ d → matInfNorm N ≤ (d * matInfNorm M) ^ d →
      weight (DetOp.intMatMul M N) ≤ T_MM d (matBitSize M))
    (hw_clr : ∀ {d : ℕ} (H : ℕ) (X : Matrix (Fin d) (Fin d) ℚ),
      1 ≤ d → weight (DetOp.clearDenoms H X) ≤ T_clr d (Cslib.RAM.bitLength H))
    (hw_chk : ∀ {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (L : ℕ),
      1 ≤ d → weight (DetOp.checkScaledId P L) ≤
        T_chk d (max (matBitSize P) (Cslib.RAM.bitLength L)))
    (hTclr_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_clr d b₁ ≤ T_clr d b₂)
    (hTchk_mono : ∀ {d b₁ b₂ : ℕ}, b₁ ≤ b₂ → T_chk d b₁ ≤ T_chk d b₂)
    (hTLS : IsSoftO2 T_LS (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)))
    (hTMM : IsSoftO2 T_MM (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)))
    (hTclr : IsSoftO2 T_clr (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ)))
    (hTchk : IsSoftO2 T_chk (fun d b ↦ (d : ℝ) ^ 2 * (b : ℝ))) :
    (∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ),
      (singularityProg B).eval eval = true ↔ B.det = 0) ∧
    ∃ T : ℕ → ℕ → ℝ,
      IsSoftO2 T (fun d L ↦ (d : ℝ) ^ (rectOmega ℚ 2) * (L : ℝ)) ∧
      ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), 1 ≤ d →
        (singularityProg B).cost eval weight ≤ T d (matBitSize B) := by
  obtain ⟨T, hTsoft, hTcost⟩ :=
    singularityWithInvProg_bitComplexity (three_le_rectOmega_two ℚ) eval weight hClear hMM
      hT_nonneg hw_LS hw_MM hw_clr hw_chk hTclr_mono hTchk_mono hTLS hTMM hTclr hTchk
  refine ⟨fun B ↦ singularityProg_eval_iff_det_eq_zero B eval hLS hMM hClear hCheck,
    T, hTsoft, fun B hd ↦ ?_⟩
  simpa [singularityProg, FreeM.cost_map] using hTcost B hd

end Papers.arxiv_2608_21932
