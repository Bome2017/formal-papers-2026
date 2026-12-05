module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.Defs
public import Papers.arxiv_2606_22538.HighAlphabet

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2606_22538.HammingFourier
import Papers.arxiv_2606_22538.NodeEdgeBounds
import Papers.arxiv_2606_22538.QuantumLP
import Papers.arxiv_2606_22538.QutritBridgeBulk
import Papers.arxiv_2606_22538.QutritBridgeDiscrete
import Papers.arxiv_2606_22538.QutritRanges
import Papers.arxiv_2606_22538.TwoCenterJacobi

/-!
# Qutrit Bridge LP Closure, Theorem 1, and Corollary 4 (`arXiv:2606.22538`)

This module closes the qutrit bridge window (`2 ≤ t`, `72 * t < 17 * n`, `84 * (n - 1) < 373 * t`)
via the quadratically filtered linear-programming polynomial
$f(i) = h_{n, t}(i)\, L_t^{(9, n)}(i)^2$ (`eq:filter`), completes **Theorem 1** (`thm:nonbinary`,
`main.tex:64-67`) for all local dimensions $q \ge 3$, and derives **Corollary 4** (`cor:arbitrary`,
`main.tex:205-208`) for all $q \ge 2$ conditional on the explicit independent binary endpoint
preprint hypothesis `BinaryQuantumHammingConjecture` (`arXiv:2606.15558`).

## Main results

* `Papers.arxiv_2606_22538.qutrit_bridge_hamming`: the qutrit quantum Hamming bound across the
  bridge window `2 ≤ t`, `IsBridgeWindow t n`.
* `Papers.arxiv_2606_22538.nonbinary_quantum_hamming_bound` (**Theorem 1**, `thm:nonbinary`):
  every exact quantum subspace code `((n, K, d))_q` with `K > 1` and `q ≥ 3` satisfies
  `K * V_t^{(q^2)}(n) ≤ q^n` (`t = (d - 1) / 2`).
* `Papers.arxiv_2606_22538.quantum_hamming_bound_arbitrary_dim` (**Corollary 4**,
  `cor:arbitrary`): under `BinaryQuantumHammingConjecture`, the quantum Hamming bound holds for
  every local dimension `q ≥ 2`.
* `Papers.arxiv_2606_22538.qutritShor9_witness`, `Papers.arxiv_2606_22538.binaryCSS4_witness`,
  `Papers.arxiv_2606_22538.highAlphabet_halfGap_witness`,
  `Papers.arxiv_2606_22538.qutrit_bridge_estimate_witness`: non-degenerate joint-hypothesis
  witnesses for Theorems 1, 2, 3, and Corollary 4.
-/

public section

namespace Papers.arxiv_2606_22538

open Finset Polynomial

/-! ### 1. Dual Krawtchouk Operator and Filtered Fourier Transform (`Q = 9`) -/

section FilteredFourier

private def dualD (n : ℕ) (u : ℕ → ℝ) (s : ℕ) : ℝ :=
  (8 * (n : ℝ) - 7 * (s : ℝ)) * u s -
    8 * ((n : ℝ) - (s : ℝ)) * u (s + 1) -
    (s : ℝ) * u (s - 1)

private lemma dualD_congr {n s : ℕ} {u v : ℕ → ℝ} (hsn : s ≤ n) (h : ∀ r ≤ n, u r = v r) :
    dualD n u s = dualD n v s := by
  unfold dualD
  have h0 : u s = v s := h s hsn
  have hm : (s : ℝ) * u (s - 1) = (s : ℝ) * v (s - 1) := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [h (s - 1) (by omega)]
  have hp : 8 * ((n : ℝ) - (s : ℝ)) * u (s + 1) = 8 * ((n : ℝ) - (s : ℝ)) * v (s + 1) := by
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · simp
    · rw [h (s + 1) (by omega)]
  rw [h0, hm, hp]

private lemma dualD_const_mul (n : ℕ) (a : ℝ) (u : ℕ → ℝ) (s : ℕ) :
    dualD n (fun r ↦ a * u r) s = a * dualD n u s := by
  unfold dualD; ring

private lemma nine_mul_krawtchouk_eq_dual {n i s : ℕ} (hsn : s ≤ n) :
    9 * (i : ℝ) * (TauCeti.krawtchouk 9 n i s : ℝ) =
      dualD n (fun r ↦ (TauCeti.krawtchouk 9 n i r : ℝ)) s := by
  let G : ℕ → Polynomial ℤ := fun r ↦ (1 + (9 - 1 : Polynomial ℤ) * X) ^ (n - r) * (1 - X) ^ r
  have hcoeff : ∀ r, (G r).coeff i = TauCeti.krawtchouk 9 n i r := fun r ↦
    TauCeti.coeff_krawtchouk_generating 9 n i r
  have hG8 : ∀ r, G r = (1 + 8 * X) ^ (n - r) * (1 - X) ^ r := fun r ↦ by
    dsimp only [G]; norm_num
  have h9X : (9 : Polynomial ℤ) * X = (1 + 8 * X) - (1 - X) := by ring
  have hd1 : derivative (1 + (8 : Polynomial ℤ) * X) = 8 := by simp
  have hd2 : derivative (1 - (X : Polynomial ℤ)) = -1 := by simp
  have hpoly : (9 : Polynomial ℤ) * X * derivative (G s) =
      ((8 * (n : ℤ) - 7 * (s : ℤ) : ℤ) : Polynomial ℤ) * G s -
      ((8 * ((n : ℤ) - (s : ℤ)) : ℤ) : Polynomial ℤ) * G (s + 1) -
      ((s : ℤ) : Polynomial ℤ) * G (s - 1) := by
    rw [hG8 s, hG8 (s + 1), hG8 (s - 1)]
    rcases eq_or_ne s 0 with rfl | hs0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [Nat.sub_zero, pow_zero, mul_one, zero_add, Nat.zero_sub,
          pow_one, derivative_pow, hd1]
        have hpow : (1 + (8 : Polynomial ℤ) * X) ^ n =
            (1 + 8 * X) * (1 + 8 * X) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [h9X, hpow]
        simp only [map_natCast]; push_cast; ring
    · rcases eq_or_lt_of_le hsn with rfl | hlt
      · simp only [Nat.sub_self, pow_zero, one_mul, derivative_pow, hd2]
        have hsub : s - (s - 1) = 1 := by omega
        have hpow : (1 - (X : Polynomial ℤ)) ^ s = (1 - X) * (1 - X) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        rw [hsub, pow_one, h9X, hpow]
        simp only [map_natCast]; push_cast; ring
      · rw [derivative_mul, derivative_pow, derivative_pow, hd1, hd2]
        have hpow1 : (1 + (8 : Polynomial ℤ) * X) ^ (n - s) =
            (1 + 8 * X) * (1 + 8 * X) ^ (n - s - 1) := by
          conv_lhs => rw [show n - s = (n - s - 1) + 1 by omega, pow_succ']
        have hpow2 : (1 - (X : Polynomial ℤ)) ^ s = (1 - X) * (1 - X) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        have hsub1 : n - (s + 1) = n - s - 1 := by omega
        have hsub2 : n - (s - 1) = (n - s) + 1 := by omega
        rw [hsub1, hsub2, pow_succ', pow_succ', h9X]
        conv_lhs => rw [hpow1, hpow2]
        conv_rhs => rw [hpow1, hpow2]
        simp only [Nat.cast_sub hsn, map_sub, map_natCast]; push_cast; ring
  have hint : 9 * (i : ℤ) * TauCeti.krawtchouk 9 n i s =
      (8 * (n : ℤ) - 7 * (s : ℤ)) * TauCeti.krawtchouk 9 n i s -
        8 * ((n : ℤ) - (s : ℤ)) * TauCeti.krawtchouk 9 n i (s + 1) -
        (s : ℤ) * TauCeti.krawtchouk 9 n i (s - 1) := by
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff i) hpoly
    have hlhs : ((9 : Polynomial ℤ) * X * derivative (G s)).coeff i =
        9 * (i : ℤ) * (G s).coeff i := by
      cases i with
      | zero => simp [mul_assoc]
      | succ k =>
        rw [mul_assoc, show (9 : Polynomial ℤ) = Polynomial.C 9 by rfl,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast; ring
    rw [hlhs] at hc
    simp only [Polynomial.coeff_sub, show ∀ c : ℤ, (c : Polynomial ℤ) = Polynomial.C c from
      fun _ ↦ rfl, Polynomial.coeff_C_mul, hcoeff] at hc
    exact hc
  have hR := congrArg (Int.cast (R := ℝ)) hint
  push_cast at hR
  unfold dualD
  exact hR

private lemma sum_nine_mul_krawtchouk {n s : ℕ} (hsn : s ≤ n) (w : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1),
        (9 * (i : ℝ)) * w i * (TauCeti.krawtchouk 9 n i s : ℝ) =
      dualD n (fun r ↦ ∑ i ∈ Finset.range (n + 1), w i * (TauCeti.krawtchouk 9 n i r : ℝ)) s := by
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (9 * (i : ℝ)) * w i * (TauCeti.krawtchouk 9 n i s : ℝ) =
        w i * dualD n (fun r ↦ (TauCeti.krawtchouk 9 n i r : ℝ)) s := fun i _ ↦ by
    rw [← nine_mul_krawtchouk_eq_dual hsn]; ring
  rw [Finset.sum_congr rfl hterm]
  simp only [dualD, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∀ c : ℝ, ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (n + 1), w i * (c * f i) =
      c * ∑ i ∈ Finset.range (n + 1), w i * f i := fun c f ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h1, h1]

private def filteredG (n t s : ℕ) : ℝ :=
  -((s : ℝ) * ((s : ℝ) - 1)) * (twoBallInter 9 n t (s - 2) : ℝ) +
    (s : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) + 6) *
      (twoBallInter 9 n t (s - 1) : ℝ) +
    (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 40 * (n : ℝ) * (s : ℝ) - 9 * (n : ℝ) +
      49 * (t : ℝ) * (s : ℝ) - 33 * (s : ℝ) ^ 2 - 7 * (s : ℝ)) *
      (twoBallInter 9 n t s : ℝ) +
    8 * ((n : ℝ) - (s : ℝ)) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) - 8) *
      (twoBallInter 9 n t (s + 1) : ℝ) -
    64 * ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ) - 1) *
      (twoBallInter 9 n t (s + 2) : ℝ)

private lemma dualD_filtered_eq (n t s : ℕ) (c : ℕ → ℝ) :
    9 * (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) * c s +
      (8 * (n : ℝ) - 7 * (t : ℝ) + 1) * dualD n c s -
      dualD n (dualD n c) s =
      -((s : ℝ) * ((s : ℝ) - 1)) * c (s - 2) +
        (s : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) + 6) * c (s - 1) +
        (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 40 * (n : ℝ) * (s : ℝ) - 9 * (n : ℝ) +
          49 * (t : ℝ) * (s : ℝ) - 33 * (s : ℝ) ^ 2 - 7 * (s : ℝ)) * c s +
        8 * ((n : ℝ) - (s : ℝ)) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) - 8) * c (s + 1) -
        64 * ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ) - 1) * c (s + 2) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · unfold dualD; simp; ring
  · rcases eq_or_ne s 1 with rfl | hs1
    · unfold dualD; simp; ring
    · have hs2 : 2 ≤ s := by omega
      unfold dualD
      have h1 : s - 1 + 1 = s := by omega
      have h2 : s - 1 - 1 = s - 2 := by omega
      have h3 : s + 1 - 1 = s := by omega
      have h4 : s + 1 + 1 = s + 2 := by omega
      rw [h1, h2, h3, h4, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      ring

private lemma filtered_fourier_eq {n t s : ℕ} (hsn : s ≤ n) :
    9 * ∑ i ∈ Finset.range (n + 1),
        (qutritFilter n t i * (lloydSum 9 n t i) ^ 2) * (TauCeti.krawtchouk 9 n i s : ℝ) =
      (9 : ℝ) ^ n * filteredG n t s := by
  let w : ℕ → ℝ := fun i ↦ (lloydSum 9 n t i) ^ 2
  let U : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (n + 1), w i * (TauCeti.krawtchouk 9 n i r : ℝ)
  let c : ℕ → ℝ := fun r ↦ (twoBallInter 9 n t r : ℝ)
  have hU_eq : ∀ r ≤ n, U r = (9 : ℝ) ^ n * c r := fun r hr ↦ by
    have hinv := twoCenter_fourier_inversion (Q := 9) (n := n) (t := t) (s := r) (by omega) hr
    simpa only [U, w, c, Nat.cast_ofNat] using hinv.symm
  have hpoly : ∀ i : ℕ, 9 * qutritFilter n t i =
      9 * (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) +
        (8 * (n : ℝ) - 7 * (t : ℝ) + 1) * (9 * (i : ℝ)) -
        (9 * (i : ℝ)) * (9 * (i : ℝ)) := fun i ↦ by
    rw [qutritFilter_eq]; ring
  rw [Finset.mul_sum]
  have hrew : ∀ i ∈ Finset.range (n + 1),
      9 * (qutritFilter n t i * w i * (TauCeti.krawtchouk 9 n i s : ℝ)) =
        9 * (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) * (w i * (TauCeti.krawtchouk 9 n i s : ℝ)) +
          (8 * (n : ℝ) - 7 * (t : ℝ) + 1) *
            ((9 * (i : ℝ)) * w i * (TauCeti.krawtchouk 9 n i s : ℝ)) -
          (9 * (i : ℝ)) * ((9 * (i : ℝ)) * w i) * (TauCeti.krawtchouk 9 n i s : ℝ) := fun i _ ↦ by
    have hp := hpoly i
    calc 9 * (qutritFilter n t i * w i * (TauCeti.krawtchouk 9 n i s : ℝ))
        = (9 * qutritFilter n t i) * (w i * (TauCeti.krawtchouk 9 n i s : ℝ)) := by ring
      _ = _ := by rw [hp]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hS1 : ∑ i ∈ Finset.range (n + 1),
      (9 * (i : ℝ)) * w i * (TauCeti.krawtchouk 9 n i s : ℝ) = dualD n U s :=
    sum_nine_mul_krawtchouk hsn w
  have hS2 : ∑ i ∈ Finset.range (n + 1),
      (9 * (i : ℝ)) * ((9 * (i : ℝ)) * w i) * (TauCeti.krawtchouk 9 n i s : ℝ) =
      dualD n (dualD n U) s := by
    rw [sum_nine_mul_krawtchouk hsn (fun i ↦ (9 * (i : ℝ)) * w i)]
    exact dualD_congr hsn (fun r hr ↦ sum_nine_mul_krawtchouk hr w)
  rw [hS1, hS2]
  have hU0 : U s = (9 : ℝ) ^ n * c s := hU_eq s hsn
  have hD1 : dualD n U s = (9 : ℝ) ^ n * dualD n c s := by
    rw [dualD_congr hsn hU_eq, dualD_const_mul]
  have hD2 : dualD n (dualD n U) s = (9 : ℝ) ^ n * dualD n (dualD n c) s := by
    have hinner : ∀ r ≤ n, dualD n U r = (9 : ℝ) ^ n * dualD n c r := fun r hr ↦ by
      rw [dualD_congr hr hU_eq, dualD_const_mul]
    rw [dualD_congr hsn hinner, dualD_const_mul]
  change 9 * (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) * U s +
      (8 * (n : ℝ) - 7 * (t : ℝ) + 1) * dualD n U s - dualD n (dualD n U) s = _
  rw [hU0, hD1, hD2]
  have hlin := dualD_filtered_eq n t s c
  unfold filteredG
  dsimp only [c] at hlin ⊢
  have hmul := congrArg ((9 : ℝ) ^ n * ·) hlin
  linarith

private lemma filtered_origin_norm {n t : ℕ} (ht : 2 ≤ t) (hn : 4 * t + 1 ≤ n) :
    filteredG n t 0 =
      9 * (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) * (TauCeti.hammingBallVolume 9 n t : ℝ) := by
  set V0 : ℝ := (TauCeti.hammingBallVolume 9 (n - 2) (t - 2) : ℝ)
  set M1 : ℝ := (TauCeti.hammingSphereVolume 9 (n - 2) (t - 1) : ℝ)
  set M2 : ℝ := (TauCeti.hammingSphereVolume 9 (n - 2) t : ℝ)
  have hV_n2_t1 : (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) = V0 + M1 := by
    have h : TauCeti.hammingBallVolume 9 (n - 2) ((t - 2) + 1) =
        TauCeti.hammingBallVolume 9 (n - 2) (t - 2) +
          TauCeti.hammingSphereVolume 9 (n - 2) ((t - 2) + 1) :=
      TauCeti.hammingBallVolume_succ 9 (n - 2) (t - 2)
    rw [show (t - 2) + 1 = t - 1 by omega] at h
    dsimp only [V0, M1]; exact_mod_cast h
  have hV_n2_t : (TauCeti.hammingBallVolume 9 (n - 2) t : ℝ) = V0 + M1 + M2 := by
    have h : TauCeti.hammingBallVolume 9 (n - 2) ((t - 1) + 1) =
        TauCeti.hammingBallVolume 9 (n - 2) (t - 1) +
          TauCeti.hammingSphereVolume 9 (n - 2) ((t - 1) + 1) :=
      TauCeti.hammingBallVolume_succ 9 (n - 2) (t - 1)
    rw [show (t - 1) + 1 = t by omega] at h
    have hR : (TauCeti.hammingBallVolume 9 (n - 2) t : ℝ) =
        (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) + M2 := by
      dsimp only [M2]; exact_mod_cast h
    linarith
  have hV_n1_t1 : (TauCeti.hammingBallVolume 9 (n - 1) (t - 1) : ℝ) = 9 * V0 + M1 := by
    have h := hammingBallVolume_succ_n 9 (n - 2) (t - 2)
    rw [show (n - 2) + 1 = n - 1 by omega, show (t - 2) + 1 = t - 1 by omega] at h
    have hR : (TauCeti.hammingBallVolume 9 (n - 1) (t - 1) : ℝ) =
        (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) + 8 * V0 := by
      have h1 := congrArg (Nat.cast (R := ℝ)) h
      push_cast at h1; linarith
    linarith
  have hV_n1_t : (TauCeti.hammingBallVolume 9 (n - 1) t : ℝ) = 9 * V0 + 9 * M1 + M2 := by
    have h := hammingBallVolume_succ_n 9 (n - 2) (t - 1)
    rw [show (n - 2) + 1 = n - 1 by omega, show (t - 1) + 1 = t by omega] at h
    have hR : (TauCeti.hammingBallVolume 9 (n - 1) t : ℝ) =
        (TauCeti.hammingBallVolume 9 (n - 2) t : ℝ) +
          8 * (TauCeti.hammingBallVolume 9 (n - 2) (t - 1) : ℝ) := by
      have h1 := congrArg (Nat.cast (R := ℝ)) h
      push_cast at h1; linarith
    linarith
  have hV_nt : (TauCeti.hammingBallVolume 9 n t : ℝ) = 81 * V0 + 17 * M1 + M2 := by
    have h := hammingBallVolume_succ_n 9 (n - 1) (t - 1)
    rw [show (n - 1) + 1 = n by omega, show (t - 1) + 1 = t by omega] at h
    have hR : (TauCeti.hammingBallVolume 9 n t : ℝ) =
        (TauCeti.hammingBallVolume 9 (n - 1) t : ℝ) +
          8 * (TauCeti.hammingBallVolume 9 (n - 1) (t - 1) : ℝ) := by
      have h1 := congrArg (Nat.cast (R := ℝ)) h
      push_cast at h1; linarith
    linarith
  have hc1 : (twoBallInter 9 n t 1 : ℝ) = 81 * V0 + 9 * M1 := by
    rw [twoBallInter_one (by omega) (by omega)]; push_cast; linarith
  have hc2 : (twoBallInter 9 n t 2 : ℝ) = 81 * V0 + 2 * M1 := by
    rw [twoBallInter_two (by omega) ht]; push_cast; linarith
  have hMrel : (t : ℝ) * M2 = 8 * ((n : ℝ) - 1 - (t : ℝ)) * M1 := by
    have h := hammingSphereVolume_prev_eq (Q := 9) (m := n - 2) (k := t)
      (by omega) (by omega) (by omega)
    have hsub : ((n - 2 - t + 1 : ℕ) : ℝ) = (n : ℝ) - 1 - (t : ℝ) := by
      have : n - 2 - t + 1 = n - 1 - t := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub] at h; simp only [Nat.cast_ofNat] at h
    dsimp only [M1, M2]; linarith
  unfold filteredG
  simp only [Nat.cast_zero, zero_sub, zero_mul, neg_zero, mul_zero, add_zero, sub_zero, zero_add,
    twoBallInter_zero_right]
  rw [hV_nt, hc1, hc2]
  have hid : (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) - 9 * (n : ℝ)) * (81 * V0 + 17 * M1 + M2) +
      8 * (n : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 8) * (81 * V0 + 9 * M1) -
      64 * (n : ℝ) * ((n : ℝ) - 1) * (81 * V0 + 2 * M1) -
      9 * (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) * (81 * V0 + 17 * M1 + M2) =
      -56 * (n : ℝ) * ((t : ℝ) * M2 - 8 * ((n : ℝ) - 1 - (t : ℝ)) * M1) := by ring
  rw [show (t : ℝ) * M2 - 8 * ((n : ℝ) - 1 - (t : ℝ)) * M1 = 0 by linarith, mul_zero] at hid
  linarith

end FilteredFourier

/-! ### 2. Nonoverlapping Shells (`2 * t + 1 ≤ s ≤ n`) -/

section NonoverlappingShells

private lemma filtered_nonoverlap_nonpos {n t s : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n)
    (hs_lo : 2 * t + 1 ≤ s) (hsn : s ≤ n) :
    filteredG n t s ≤ 0 := by
  have hupper_R : 84 * ((n : ℝ) - 1) < 373 * (t : ℝ) := by
    have hR : ((84 * (n - 1) : ℕ) : ℝ) < ((373 * t : ℕ) : ℝ) := Nat.cast_lt.mpr hwin.2.2
    push_cast [Nat.cast_sub (show 1 ≤ n by rcases hwin with ⟨_, hlo, _⟩; omega)] at hR
    linarith
  have hc_zero : ∀ r, 2 * t < r → (twoBallInter 9 n t r : ℝ) = 0 := fun r hr ↦ by
    rw [twoBallInter_eq_zero_of_two_mul_lt hr, Nat.cast_zero]
  unfold filteredG
  rw [hc_zero s (by omega), hc_zero (s + 1) (by omega), hc_zero (s + 2) (by omega)]
  simp only [mul_zero, add_zero, sub_zero]
  by_cases hs3 : 2 * t + 3 ≤ s
  · rw [hc_zero (s - 2) (by omega), hc_zero (s - 1) (by omega)]; simp
  · by_cases hs2 : s = 2 * t + 2
    · subst hs2
      rw [hc_zero (2 * t + 2 - 1) (by omega), mul_zero, add_zero]
      have h1 : (0 : ℝ) ≤ ((2 * t + 2 : ℕ) : ℝ) * (((2 * t + 2 : ℕ) : ℝ) - 1) := by
        have : (2 : ℝ) ≤ ((2 * t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * t + 2)
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (twoBallInter 9 n t (2 * t + 2 - 2))]
    · have hs1 : s = 2 * t + 1 := by omega
      subst hs1
      have hsub2 : 2 * t + 1 - 2 = 2 * t - 1 := by omega
      have hsub1 : 2 * t + 1 - 1 = 2 * t := by omega
      rw [hsub2, hsub1, twoBallInter_two_mul, twoBallInter_two_mul_sub_one (by omega)]
      have hch : (2 * t).choose t = 2 * (2 * t - 1).choose t := by
        have h := Nat.add_one_mul_choose_eq (2 * t - 1) (t - 1)
        rw [show (2 * t - 1) + 1 = 2 * t by omega, show (t - 1) + 1 = t by omega] at h
        have hsym : (2 * t - 1).choose (t - 1) = (2 * t - 1).choose t := by
          rw [← Nat.choose_symm (by omega : t ≤ 2 * t - 1), show 2 * t - 1 - t = t - 1 by omega]
        rw [hsym] at h
        have ht_pos : 0 < t := by omega
        exact Nat.mul_right_cancel ht_pos (by linarith)
      rw [hch]
      push_cast
      have hch_nn : (0 : ℝ) ≤ ((2 * t - 1).choose t : ℝ) := Nat.cast_nonneg _
      have ht_R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hfac : -((2 * (t : ℝ) + 1) * (2 * (t : ℝ) + 1 - 1)) * ((7 * (t : ℝ) + 2) *
            ((2 * t - 1).choose t : ℝ)) +
          (2 * (t : ℝ) + 1) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (2 * (t : ℝ) + 1) + 6) *
            (2 * ((2 * t - 1).choose t : ℝ)) =
          2 * (2 * (t : ℝ) + 1) * ((2 * t - 1).choose t : ℝ) *
            (8 * (n : ℝ) - 21 * (t : ℝ) - 8 - (t : ℝ) * (7 * (t : ℝ) + 2)) := by ring
      rw [hfac]
      have hneg : 8 * (n : ℝ) - 21 * (t : ℝ) - 8 - (t : ℝ) * (7 * (t : ℝ) + 2) ≤ 0 := by
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg

end NonoverlappingShells

/-! ### 3. Overlapping Shell Closures (`1 ≤ s ≤ 2 * t`) -/

section OverlappingClosures

private lemma bridge_window_real_setup {n t : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n) :
    72 * t < 17 * n ∧ 84 * (n - 1) < 373 * t ∧ 4 * t + 1 ≤ n ∧
      (2 : ℝ) ≤ (t : ℝ) ∧ 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by
  have hbridge := hwin.2.1
  have hupper := hwin.2.2
  have hn_ge : 4 * t + 1 ≤ n := by omega
  exact ⟨hbridge, hupper, hn_ge, by exact_mod_cast ht, by exact_mod_cast hn_ge⟩

private lemma bridge_window_pq_setup {n t : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n) :
    let t0 : ℝ := (t : ℝ) - 2
    let p : ℝ := 1428 + 6341 * (t : ℝ) - 1428 * (n : ℝ)
    let q : ℝ := 1428 * (n : ℝ) - 6048 * (t : ℝ)
    let Dn : ℝ := 1428 * (p + q)
    let Nn : ℝ := 6048 * (t : ℝ) * p + (1428 + 6341 * (t : ℝ)) * q
    0 ≤ t0 ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 < Dn ∧ Nn = Dn * (n : ℝ) := by
  intro t0 p q Dn Nn
  have hbridge := hwin.2.1
  have hupper := hwin.2.2
  have hn1 : 1 ≤ n := by omega
  have ht_R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hp : 0 ≤ p := by
    have hR : ((84 * (n - 1) : ℕ) : ℝ) < ((373 * t : ℕ) : ℝ) := Nat.cast_lt.mpr hupper
    push_cast [Nat.cast_sub hn1] at hR
    dsimp [p]; linarith
  have hq : 0 ≤ q := by
    have hR : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
    dsimp [q]; linarith
  have hDn_pos : 0 < Dn := by
    have : p + q = 1428 + 293 * (t : ℝ) := by dsimp [p, q]; ring
    dsimp [Dn]; linarith
  exact ⟨by dsimp [t0]; linarith, hp, hq, hDn_pos, by dsimp [Nn, Dn, p, q]; ring⟩

private lemma filtered_overlap_s1 {n t : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n) :
    (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t 1 ≤
      9 * qutritFilter n t 1 * (lloydSum 9 n t 1) ^ 2 := by
  obtain ⟨hbridge, hupper, hn_ge, ht_R, hn_R⟩ := bridge_window_real_setup ht hwin
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h8n9t : (0 : ℝ) < 8 * (n : ℝ) - 9 * (t : ℝ) := by linarith
  have hV_le := qutrit_bridge_V_le_lloyd_one ht hbridge
  have hc1_le := qutrit_bridge_c1_le_lloyd_one ht hbridge
  have hc2_le := qutrit_bridge_c2_le_lloyd_one ht hbridge
  have hL1_pos : 0 < lloydSum 9 n t 1 := (qutrit_bridge_R1_le ht hbridge).1
  have hV_nn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) := Nat.cast_nonneg _
  have hc0_pos : 0 ≤ 8 * (n : ℝ) + 7 * (t : ℝ) - 8 := by linarith
  have hc1_pos : 0 ≤ 9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) +
      49 * (t : ℝ) - 40 := by nlinarith
  have hc2_pos : 0 ≤ 8 * ((n : ℝ) - 1) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) := by nlinarith
  have hdrop : filteredG n t 1 ≤
      (8 * (n : ℝ) + 7 * (t : ℝ) - 8) * (TauCeti.hammingBallVolume 9 n t : ℝ) +
        (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) + 49 * (t : ℝ) - 40) *
          (twoBallInter 9 n t 1 : ℝ) +
        8 * ((n : ℝ) - 1) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
          (twoBallInter 9 n t 2 : ℝ) := by
    unfold filteredG
    simp only [Nat.cast_one, sub_self, mul_zero, neg_zero, one_mul, Nat.sub_self,
      twoBallInter_zero_right]
    have hneg3 : 0 ≤ 64 * ((n : ℝ) - 1) * ((n : ℝ) - 1 - 1) *
        (twoBallInter 9 n t 3 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) - 1 - 1 := by linarith
      positivity
    linarith
  have hV2 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (TauCeti.hammingBallVolume 9 n t : ℝ) ≤
      (64 * (n : ℝ) ^ 2 / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) * (lloydSum 9 n t 1) ^ 2 := by
    have h := mul_le_mul hV_le hV_le hV_nn (by positivity)
    calc (TauCeti.hammingBallVolume 9 n t : ℝ) * (TauCeti.hammingBallVolume 9 n t : ℝ)
        ≤ _ := h
      _ = _ := by field_simp [h8n9t.ne']; ring
  have hVc1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t 1 : ℝ) ≤
      (72 * (n : ℝ) * (t : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) * (lloydSum 9 n t 1) ^ 2 := by
    have h := mul_le_mul hV_le hc1_le (Nat.cast_nonneg _) (by positivity)
    calc (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t 1 : ℝ)
        ≤ _ := h
      _ = _ := by field_simp [h8n9t.ne']; ring
  have hVc2 : (TauCeti.hammingBallVolume 9 n t : ℝ) *
        (8 * ((n : ℝ) - 1) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) * (twoBallInter 9 n t 2 : ℝ)) ≤
      (8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
        (16 * (n : ℝ) + 63 * (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) *
        (lloydSum 9 n t 1) ^ 2 := by
    have h := mul_le_mul hV_le hc2_le (Nat.cast_nonneg _) (by positivity)
    have hfac : 8 * ((n : ℝ) - 1) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
        ((8 * (n : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ))) * lloydSum 9 n t 1 *
          ((t : ℝ) * (16 * (n : ℝ) + 63 * (t : ℝ)) /
            (8 * ((n : ℝ) - 1) * (8 * (n : ℝ) - 9 * (t : ℝ))) * lloydSum 9 n t 1)) =
        (8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
          (16 * (n : ℝ) + 63 * (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) *
          (lloydSum 9 n t 1) ^ 2 := by
      field_simp [hnm1_pos.ne', h8n9t.ne']
    have hmul := mul_le_mul_of_nonneg_left h hc2_pos
    linarith
  have hstep1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t 1 ≤
      ((64 * (n : ℝ) ^ 2 * (8 * (n : ℝ) + 7 * (t : ℝ) - 8) +
        72 * (n : ℝ) * (t : ℝ) *
          (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) + 49 * (t : ℝ) - 40) +
        8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
          (16 * (n : ℝ) + 63 * (t : ℝ))) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) *
        (lloydSum 9 n t 1) ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hdrop hV_nn
    have hA := mul_le_mul_of_nonneg_left hV2 hc0_pos
    have hB := mul_le_mul_of_nonneg_left hVc1 hc1_pos
    have hcomb : (8 * (n : ℝ) + 7 * (t : ℝ) - 8) *
          ((64 * (n : ℝ) ^ 2 / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) * (lloydSum 9 n t 1) ^ 2) +
        (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) + 49 * (t : ℝ) - 40) *
          ((72 * (n : ℝ) * (t : ℝ) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) * (lloydSum 9 n t 1) ^ 2) +
        (8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
          (16 * (n : ℝ) + 63 * (t : ℝ)) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) *
          (lloydSum 9 n t 1) ^ 2 =
        ((64 * (n : ℝ) ^ 2 * (8 * (n : ℝ) + 7 * (t : ℝ) - 8) +
          72 * (n : ℝ) * (t : ℝ) *
            (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) + 49 * (t : ℝ) - 40) +
          8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
            (16 * (n : ℝ) + 63 * (t : ℝ))) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2) *
          (lloydSum 9 n t 1) ^ 2 := by ring
    linarith
  -- Certificate in `(p, q, t0) ≥ 0`
  obtain ⟨ht0, hp, hq, hDn_pos, hNn_eq⟩ := bridge_window_pq_setup ht hwin
  set t0 : ℝ := (t : ℝ) - 2
  set p : ℝ := 1428 + 6341 * (t : ℝ) - 1428 * (n : ℝ)
  set q : ℝ := 1428 * (n : ℝ) - 6048 * (t : ℝ)
  set Dn : ℝ := 1428 * (p + q)
  set Nn : ℝ := 6048 * (t : ℝ) * p + (1428 + 6341 * (t : ℝ)) * q
  have hpoly : 0 ≤ 9 * (Nn - Dn) * (Nn + 7 * (t : ℝ) * Dn + 8 * Dn) *
        (8 * Nn - 9 * (t : ℝ) * Dn) ^ 2 -
      64 * Nn ^ 2 * Dn * (8 * Nn + 7 * (t : ℝ) * Dn - 8 * Dn) -
      72 * Nn * (t : ℝ) * Dn * (9 * Nn ^ 2 + 7 * Nn * (t : ℝ) * Dn + 31 * Nn * Dn +
        49 * (t : ℝ) * Dn ^ 2 - 40 * Dn ^ 2) -
      8 * Nn * (t : ℝ) * Dn * (8 * Nn + 7 * (t : ℝ) * Dn - 22 * Dn) *
        (16 * Nn + 63 * (t : ℝ) * Dn) := by
    have hteq : (t : ℝ) = t0 + 2 := by dsimp [t0]; ring
    set g1 : ℝ := 329953936944566896 * q ^ 4 + 500525487124999216 * q ^ 4 * t0 +
      272204266031946816 * q ^ 4 * t0 ^ 2 + 61308703437107348 * q ^ 4 * t0 ^ 3 +
      4546850042156441 * q ^ 4 * t0 ^ 4 + 1036276606952217568 * p * q ^ 3 +
      1617155797707636592 * p * q ^ 3 * t0 + 902543478983678280 * p * q ^ 3 * t0 ^ 2 +
      207826760112633284 * p * q ^ 3 * t0 ^ 3
    set g2 : ℝ := 15629400938407424 * p * q ^ 3 * t0 ^ 4 +
      1201430581967917392 * p ^ 2 * q ^ 2 + 1928288550785617776 * p ^ 2 * q ^ 2 * t0 +
      1104893571342989904 * p ^ 2 * q ^ 2 * t0 ^ 2 +
      260312006207679300 * p ^ 2 * q ^ 2 * t0 ^ 3 +
      19857090295908327 * p ^ 2 * q ^ 2 * t0 ^ 4 + 606941618711716512 * p ^ 3 * q +
      1001452775166370800 * p ^ 3 * q * t0 + 589337257302085320 * p ^ 3 * q * t0 ^ 2
    set g3 : ℝ := 142182988657385508 * p ^ 3 * q * t0 ^ 3 +
      11004925729485492 * p ^ 3 * q * t0 ^ 4 + 112031139463334784 * p ^ 4 +
      189909426293246016 * p ^ 4 * t0 + 114807970777495968 * p ^ 4 * t0 ^ 2 +
      28391470789228848 * p ^ 4 * t0 ^ 3 + 2230474770437760 * p ^ 4 * t0 ^ 4
    have hg1 : 0 ≤ g1 := by dsimp [g1]; positivity
    have hg2 : 0 ≤ g2 := by dsimp [g2]; positivity
    have hg3 : 0 ≤ g3 := by dsimp [g3]; positivity
    have hcert : 9 * (Nn - Dn) * (Nn + 7 * (t : ℝ) * Dn + 8 * Dn) *
          (8 * Nn - 9 * (t : ℝ) * Dn) ^ 2 -
        64 * Nn ^ 2 * Dn * (8 * Nn + 7 * (t : ℝ) * Dn - 8 * Dn) -
        72 * Nn * (t : ℝ) * Dn * (9 * Nn ^ 2 + 7 * Nn * (t : ℝ) * Dn + 31 * Nn * Dn +
          49 * (t : ℝ) * Dn ^ 2 - 40 * Dn ^ 2) -
        8 * Nn * (t : ℝ) * Dn * (8 * Nn + 7 * (t : ℝ) * Dn - 22 * Dn) *
          (16 * Nn + 63 * (t : ℝ) * Dn) = (48 : ℝ) * (g1 + g2 + g3) := by
      dsimp only [Nn, Dn, g1, g2, g3]; rw [hteq]; ring
    linarith only [hcert, hg1, hg2, hg3]
  have hfac_le : (64 * (n : ℝ) ^ 2 * (8 * (n : ℝ) + 7 * (t : ℝ) - 8) +
      72 * (n : ℝ) * (t : ℝ) *
        (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) + 49 * (t : ℝ) - 40) +
      8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
        (16 * (n : ℝ) + 63 * (t : ℝ))) / (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2 ≤
      9 * qutritFilter n t 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos h8n9t)]
    have hscale : Dn ^ 4 * (9 * qutritFilter n t 1 * (8 * (n : ℝ) - 9 * (t : ℝ)) ^ 2 -
        (64 * (n : ℝ) ^ 2 * (8 * (n : ℝ) + 7 * (t : ℝ) - 8) +
          72 * (n : ℝ) * (t : ℝ) *
            (9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 31 * (n : ℝ) + 49 * (t : ℝ) - 40) +
          8 * (n : ℝ) * (t : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 22) *
            (16 * (n : ℝ) + 63 * (t : ℝ)))) =
        9 * (Nn - Dn) * (Nn + 7 * (t : ℝ) * Dn + 8 * Dn) *
          (8 * Nn - 9 * (t : ℝ) * Dn) ^ 2 -
        64 * Nn ^ 2 * Dn * (8 * Nn + 7 * (t : ℝ) * Dn - 8 * Dn) -
        72 * Nn * (t : ℝ) * Dn * (9 * Nn ^ 2 + 7 * Nn * (t : ℝ) * Dn + 31 * Nn * Dn +
          49 * (t : ℝ) * Dn ^ 2 - 40 * Dn ^ 2) -
        8 * Nn * (t : ℝ) * Dn * (8 * Nn + 7 * (t : ℝ) * Dn - 22 * Dn) *
          (16 * Nn + 63 * (t : ℝ) * Dn) := by
      rw [qutritFilter_eq]; rw [hNn_eq]; push_cast; ring
    have hDn4 : 0 < Dn ^ 4 := pow_pos hDn_pos 4
    nlinarith only [hpoly, hscale, hDn4]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hfac_le (sq_nonneg _))

private lemma filtered_overlap_s2 {n t : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n) :
    (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t 2 ≤
      9 * qutritFilter n t 2 * (lloydSum 9 n t 2) ^ 2 := by
  obtain ⟨hbridge, hupper, hn_ge, ht_R, hn_R⟩ := bridge_window_real_setup ht hwin
  have hR1 := qutrit_bridge_R1_le ht hbridge
  have hR2 := qutrit_bridge_R2_le ht hwin
  have hbulk2 : 45 * 2 + 52 * t ≤ 32 * n + 57 := by omega
  have hB2 := qutrit_bridge_bulk_ratio ht hwin le_rfl (by omega) hbulk2
  have hL1_pos : 0 < lloydSum 9 n t 1 := hR1.1
  have hL2_pos : 0 < lloydSum 9 n t 2 := hR2.1
  have hV_nn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) := Nat.cast_nonneg _
  set gm1 : ℝ := 2 * (8 * (n : ℝ) + 7 * (t : ℝ) - 22)
  set g0 : ℝ := 9 * (n : ℝ) ^ 2 + (7 * (t : ℝ) + 71) * (n : ℝ) + (98 * (t : ℝ) - 146)
  set gp1 : ℝ := 8 * ((n : ℝ) - 2) * (8 * (n : ℝ) + 7 * (t : ℝ) - 36)
  have hgm1_nn : 0 ≤ gm1 := by dsimp [gm1]; linarith
  have hg0_nn : 0 ≤ g0 := by dsimp [g0]; nlinarith
  have hgp1_nn : 0 ≤ gp1 := by dsimp [gp1]; nlinarith
  have hdrop : filteredG n t 2 ≤
      gm1 * (twoBallInter 9 n t 1 : ℝ) + g0 * (twoBallInter 9 n t 2 : ℝ) +
        gp1 * (twoBallInter 9 n t 3 : ℝ) := by
    unfold filteredG; dsimp only [gm1, g0, gp1]
    have hneg0 : 0 ≤ ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * (twoBallInter 9 n t 0 : ℝ) := by
      positivity
    have hneg4 : 0 ≤ 64 * ((n : ℝ) - 2) * ((n : ℝ) - 2 - 1) * (twoBallInter 9 n t 4 : ℝ) := by
      have h1 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) - 2 - 1 := by linarith
      positivity
    norm_num at hneg0 ⊢
    linarith
  have hVc1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t 1 : ℝ) ≤
      ((1088 / 2209 : ℝ) / (23 / 32 : ℝ) ^ 2) * (lloydSum 9 n t 2) ^ 2 := by
    have h1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t 1 : ℝ) ≤
        (1088 / 2209 : ℝ) * (lloydSum 9 n t 1) ^ 2 := by
      have h := hR1.2; rw [twoCenterRatio_eq] at h
      exact (div_le_iff₀ (sq_pos_of_pos hL1_pos)).mp h
    have h2 : (23 / 32 : ℝ) ^ 2 * (lloydSum 9 n t 1) ^ 2 ≤ (lloydSum 9 n t 2) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) hR2.2.1 2
      linarith [mul_pow (23 / 32 : ℝ) (lloydSum 9 n t 1) 2]
    nlinarith
  have hVc2 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t 2 : ℝ) ≤
      (505856 / 1168561 : ℝ) * (lloydSum 9 n t 2) ^ 2 := by
    have h := hR2.2.2.2; rw [twoCenterRatio_eq] at h
    exact (div_le_iff₀ (sq_pos_of_pos hL2_pos)).mp h
  have hVc3 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t 3 : ℝ) ≤
      ((557 / 746 : ℝ) ^ 2 * (505856 / 1168561 : ℝ)) * (lloydSum 9 n t 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hB2.2.2 hV_nn
    nlinarith
  have hstep1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t 2 ≤
      (((1088 / 2209 : ℝ) / (23 / 32 : ℝ) ^ 2) * gm1 + (505856 / 1168561 : ℝ) * g0 +
        ((557 / 746 : ℝ) ^ 2 * (505856 / 1168561 : ℝ)) * gp1) * (lloydSum 9 n t 2) ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hdrop hV_nn
    have hA := mul_le_mul_of_nonneg_left hVc1 hgm1_nn
    have hB := mul_le_mul_of_nonneg_left hVc2 hg0_nn
    have hC := mul_le_mul_of_nonneg_left hVc3 hgp1_nn
    linarith
  -- Certificate in `(p, q, t0) ≥ 0`
  obtain ⟨ht0, hp, hq, hDn_pos, hNn_eq⟩ := bridge_window_pq_setup ht hwin
  set t0 : ℝ := (t : ℝ) - 2
  set p : ℝ := 1428 + 6341 * (t : ℝ) - 1428 * (n : ℝ)
  set q : ℝ := 1428 * (n : ℝ) - 6048 * (t : ℝ)
  set Dn : ℝ := 1428 * (p + q)
  set Nn : ℝ := 6048 * (t : ℝ) * p + (1428 + 6341 * (t : ℝ)) * q
  have hpoly : 0 ≤ (162580723369 : ℝ) * (Dn ^ 2 * (9 * qutritFilter n t 2 -
      (((1088 / 2209 : ℝ) / (23 / 32 : ℝ) ^ 2) * gm1 + (505856 / 1168561 : ℝ) * g0 +
        ((557 / 746 : ℝ) ^ 2 * (505856 / 1168561 : ℝ)) * gp1))) := by
    have hteq : (t : ℝ) = t0 + 2 := by dsimp [t0]; ring
    have hcert : (162580723369 : ℝ) * (Dn ^ 2 * (9 * qutritFilter n t 2 -
        (((1088 / 2209 : ℝ) / (23 / 32 : ℝ) ^ 2) * gm1 + (505856 / 1168561 : ℝ) * g0 +
          ((557 / 746 : ℝ) ^ 2 * (505856 / 1168561 : ℝ)) * gp1))) =
        374819070222229407196 * q ^ 2 + 215642713259046265096 * q ^ 2 * t0 +
        789699270152796805 * q ^ 2 * t0 ^ 2 + 713187439943249439672 * p * q +
        447202533361904072508 * p * q * t0 + 4666520752860214332 * p * q * t0 ^ 2 +
        331548899384119267872 * p ^ 2 + 229575604801257088416 * p ^ 2 * t0 +
        3732488045922658176 * p ^ 2 * t0 ^ 2 := by
      have hneq : (n : ℝ) = Nn / Dn := (eq_div_iff hDn_pos.ne').mpr (by linarith [hNn_eq])
      rw [qutritFilter_eq]; dsimp only [gm1, g0, gp1]
      rw [hneq]; push_cast
      field_simp [hDn_pos.ne']
      dsimp only [Nn, Dn]; rw [hteq]; ring
    rw [hcert]; positivity
  have hfac_le : ((1088 / 2209 : ℝ) / (23 / 32 : ℝ) ^ 2) * gm1 + (505856 / 1168561 : ℝ) * g0 +
      ((557 / 746 : ℝ) ^ 2 * (505856 / 1168561 : ℝ)) * gp1 ≤ 9 * qutritFilter n t 2 := by
    have hDn2 : 0 < (162580723369 : ℝ) * Dn ^ 2 := by positivity
    nlinarith only [hpoly, hDn2]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hfac_le (sq_nonneg _))

private lemma filtered_bulk_poly_core {p q t0 u v n t s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht0 : 0 ≤ t0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hteq : t = t0 + 2)
    (hDn_pos : 0 < 1428 * (p + q)) (hDs_pos : 0 < 45 * (1428 * (p + q)) * (u + v))
    (hNn_eq : 6048 * t * p + (1428 + 6341 * t) * q = 1428 * (p + q) * n)
    (hNs_eq : 135 * (1428 * (p + q)) * u +
      (32 * (6048 * t * p + (1428 + 6341 * t) * q) - 52 * t * (1428 * (p + q)) +
        57 * (1428 * (p + q))) * v = 45 * (1428 * (p + q)) * (u + v) * s) :
    (505856 / 1168561 : ℝ) * ((625 / 49 : ℝ) * (s * (8 * n + 7 * t - 14 * s + 6)) +
      (9 * n ^ 2 + 7 * n * t + 40 * n * s - 9 * n + 49 * t * s - 33 * s ^ 2 - 7 * s) +
      (557 / 746 : ℝ) ^ 2 * (8 * (n - s) * (8 * n + 7 * t - 14 * s - 8))) ≤
    9 * ((n - s) * (9 * s + n + 7 * t - 1)) := by
  set Dn : ℝ := 1428 * (p + q)
  set Nn : ℝ := 6048 * t * p + (1428 + 6341 * t) * q
  set Ds : ℝ := 45 * Dn * (u + v)
  set Ns : ℝ := 135 * Dn * u + (32 * Nn - 52 * t * Dn + 57 * Dn) * v
  have hpoly : 0 ≤ (7966455445081 : ℝ) * (Ds ^ 2 * (9 * ((n - s) * (9 * s + n + 7 * t - 1)) -
      (505856 / 1168561 : ℝ) * ((625 / 49 : ℝ) * (s * (8 * n + 7 * t - 14 * s + 6)) +
        (9 * n ^ 2 + 7 * n * t + 40 * n * s - 9 * n + 49 * t * s - 33 * s ^ 2 - 7 * s) +
        (557 / 746 : ℝ) ^ 2 * (8 * (n - s) * (8 * n + 7 * t - 14 * s - 8))))) := by
    have hcert : (7966455445081 : ℝ) * (Ds ^ 2 * (9 * ((n - s) * (9 * s + n + 7 * t - 1)) -
        (505856 / 1168561 : ℝ) * ((625 / 49 : ℝ) * (s * (8 * n + 7 * t - 14 * s + 6)) +
          (9 * n ^ 2 + 7 * n * t + 40 * n * s - 9 * n + 49 * t * s - 33 * s ^ 2 - 7 * s) +
          (557 / 746 : ℝ) ^ 2 * (8 * (n - s) * (8 * n + 7 * t - 14 * s - 8))))) =
        (33793693004865473165324924 * q ^ 2 * v ^ 2 + 60563666234320626678252120 * q ^ 2 * u * v +
          21960242990603293999398300 * q ^ 2 * u ^ 2 +
          29829073339370707143123992 * q ^ 2 * t0 * v ^ 2 +
          49047044032472398323434640 * q ^ 2 * t0 * u * v +
          12759482678972721556750200 * q ^ 2 * t0 * u ^ 2 +
          6204620445485354376782909 * q ^ 2 * t0 ^ 2 * v ^ 2 +
          8451086823048879289116090 * q ^ 2 * t0 ^ 2 * u * v +
          78357910080911262976125 * q ^ 2 * t0 ^ 2 * u ^ 2) +
        (55210300757922387308242872 * p * q * v ^ 2 +
          102830897049085723835605680 * p * q * u * v +
          41236403780243784848110200 * p * q * u ^ 2 +
          53058444252611177241626268 * p * q * t0 * v ^ 2 +
          90566631893928660031026360 * p * q * t0 * u * v +
          27234036608746586417372700 * p * q * t0 * u ^ 2 +
          11711065258116233240797020 * p * q * t0 ^ 2 * v ^ 2 +
          16194309367079796528212280 * p * q * t0 ^ 2 * u * v +
          463035521702554767092700 * p * q * t0 ^ 2 * u ^ 2) +
        (22661410738168250070964704 * p ^ 2 * v ^ 2 +
          43379423096469242221303200 * p ^ 2 * u * v +
          18599498845461512480880000 * p ^ 2 * u ^ 2 +
          23591562844360253044795920 * p ^ 2 * t0 * v ^ 2 +
          41843194950373157937718080 * p ^ 2 * t0 * u * v +
          14277670166472533518244400 * p ^ 2 * t0 * u ^ 2 +
          5532790948633385418945600 * p ^ 2 * t0 ^ 2 * v ^ 2 +
          7766761987191952640145600 * p ^ 2 * t0 ^ 2 * u * v +
          370356126356675757513600 * p ^ 2 * t0 ^ 2 * u ^ 2) := by
      have hneq : n = Nn / Dn := (eq_div_iff hDn_pos.ne').mpr (by linarith [hNn_eq])
      have hseq : s = Ns / Ds := (eq_div_iff hDs_pos.ne').mpr (by linarith [hNs_eq])
      rw [hseq, hneq]; field_simp [hDn_pos.ne', hDs_pos.ne']
      dsimp only [Ns, Ds, Nn, Dn]; rw [hteq]; ring
    rw [hcert]; positivity
  have hDs2 : 0 < (7966455445081 : ℝ) * Ds ^ 2 := by positivity
  nlinarith only [hpoly, hDs2]

private lemma filtered_overlap_bulk {n t s : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n)
    (hs3 : 3 ≤ s) (hs2t : s ≤ 2 * t) (hbulk : 45 * s + 52 * t ≤ 32 * n + 57) :
    (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t s ≤
      9 * qutritFilter n t s * (lloydSum 9 n t s) ^ 2 := by
  obtain ⟨hbridge, hupper, hn_ge, ht_R, hn_R⟩ := bridge_window_real_setup ht hwin
  have hs_lo_R : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
  have hs_hi_R : (s : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hs2t
  have hBm1 := qutrit_bridge_bulk_ratio ht hwin (by omega : 2 ≤ s - 1) (by omega) (by omega)
  have hBs := qutrit_bridge_bulk_ratio ht hwin (by omega : 2 ≤ s) hs2t hbulk
  have hLfl := qutrit_bridge_bulk_lloyd ht hbridge hbulk (by omega : 1 ≤ s - 1) (by omega) hs2t
  rw [show s - 1 + 1 = s by omega] at hLfl
  have hLm1_pos : 0 < lloydSum 9 n t (s - 1) := hBm1.1
  have hLs_pos : 0 < lloydSum 9 n t s := hBs.1
  have hV_nn : (0 : ℝ) ≤ (TauCeti.hammingBallVolume 9 n t : ℝ) := Nat.cast_nonneg _
  set gm1 : ℝ := (s : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) + 6)
  set g0 : ℝ := 9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 40 * (n : ℝ) * (s : ℝ) - 9 * (n : ℝ) +
    49 * (t : ℝ) * (s : ℝ) - 33 * (s : ℝ) ^ 2 - 7 * (s : ℝ)
  set gp1 : ℝ := 8 * ((n : ℝ) - (s : ℝ)) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) - 8)
  have hgm1_nn : 0 ≤ gm1 := by dsimp [gm1]; nlinarith only [ht_R, hs_lo_R, hs_hi_R, hn_R]
  have hg0_nn : 0 ≤ g0 := by dsimp [g0]; nlinarith only [ht_R, hs_lo_R, hs_hi_R, hn_R]
  have hgp1_nn : 0 ≤ gp1 := by dsimp [gp1]; nlinarith only [ht_R, hs_lo_R, hs_hi_R, hn_R]
  have hdrop : filteredG n t s ≤
      gm1 * (twoBallInter 9 n t (s - 1) : ℝ) + g0 * (twoBallInter 9 n t s : ℝ) +
        gp1 * (twoBallInter 9 n t (s + 1) : ℝ) := by
    unfold filteredG; dsimp only [gm1, g0, gp1]
    have hneg1 : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) * (twoBallInter 9 n t (s - 2) : ℝ) := by
      have : (0 : ℝ) ≤ (s : ℝ) - 1 := by linarith
      positivity
    have hneg2 : 0 ≤ 64 * ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ) - 1) *
        (twoBallInter 9 n t (s + 2) : ℝ) := by
      have h1 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) := by linarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) - 1 := by linarith
      positivity
    linarith
  have hVcm1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t (s - 1) : ℝ) ≤
      ((505856 / 1168561 : ℝ) * (625 / 49 : ℝ)) * (lloydSum 9 n t s) ^ 2 := by
    have h1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t (s - 1) : ℝ) ≤
        (505856 / 1168561 : ℝ) * (lloydSum 9 n t (s - 1)) ^ 2 := by
      have h := hBm1.2.1; rw [twoCenterRatio_eq] at h
      exact (div_le_iff₀ (sq_pos_of_pos hLm1_pos)).mp h
    have h2 : (7 / 25 : ℝ) * lloydSum 9 n t (s - 1) ≤ lloydSum 9 n t s :=
      (le_div_iff₀ hLm1_pos).mp hLfl.2.2.1
    have h3 : (49 / 625 : ℝ) * (lloydSum 9 n t (s - 1)) ^ 2 ≤ (lloydSum 9 n t s) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) h2 2
      linarith [mul_pow (7 / 25 : ℝ) (lloydSum 9 n t (s - 1)) 2]
    nlinarith
  have hVcs : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t s : ℝ) ≤
      (505856 / 1168561 : ℝ) * (lloydSum 9 n t s) ^ 2 := by
    have h := hBs.2.1; rw [twoCenterRatio_eq] at h
    exact (div_le_iff₀ (sq_pos_of_pos hLs_pos)).mp h
  have hVcp1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * (twoBallInter 9 n t (s + 1) : ℝ) ≤
      ((505856 / 1168561 : ℝ) * (557 / 746 : ℝ) ^ 2) * (lloydSum 9 n t s) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hBs.2.2 hV_nn
    nlinarith
  have hstep1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t s ≤
      ((505856 / 1168561 : ℝ) * ((625 / 49 : ℝ) * gm1 + g0 + (557 / 746 : ℝ) ^ 2 * gp1)) *
        (lloydSum 9 n t s) ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hdrop hV_nn
    have hA := mul_le_mul_of_nonneg_left hVcm1 hgm1_nn
    have hB := mul_le_mul_of_nonneg_left hVcs hg0_nn
    have hC := mul_le_mul_of_nonneg_left hVcp1 hgp1_nn
    linarith
  -- Certificate in `(p, q, t0, u, v) ≥ 0`
  obtain ⟨ht0, hp, hq, hDn_pos, hNn_eq⟩ := bridge_window_pq_setup ht hwin
  set t0 : ℝ := (t : ℝ) - 2
  set p : ℝ := 1428 + 6341 * (t : ℝ) - 1428 * (n : ℝ)
  set q : ℝ := 1428 * (n : ℝ) - 6048 * (t : ℝ)
  set u : ℝ := 32 * (n : ℝ) - 52 * (t : ℝ) + 57 - 45 * (s : ℝ)
  set v : ℝ := 45 * ((s : ℝ) - 3)
  have hu : 0 ≤ u := by
    have hR : 45 * (s : ℝ) + 52 * (t : ℝ) ≤ 32 * (n : ℝ) + 57 := by exact_mod_cast hbulk
    dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  set Dn : ℝ := 1428 * (p + q)
  set Nn : ℝ := 6048 * (t : ℝ) * p + (1428 + 6341 * (t : ℝ)) * q
  set Ds : ℝ := 45 * Dn * (u + v)
  set Ns : ℝ := 135 * Dn * u + (32 * Nn - 52 * (t : ℝ) * Dn + 57 * Dn) * v
  have huv_pos : 0 < u + v := by
    have h1 : u + v = 32 * (n : ℝ) - 52 * (t : ℝ) - 78 := by dsimp [u, v]; ring
    have hR : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
    linarith
  have hDs_pos : 0 < Ds := by dsimp [Ds]; positivity
  have hNs_eq : Ns = Ds * (s : ℝ) := by
    dsimp only [Ns, Ds]; rw [hNn_eq]; dsimp only [u, v]; ring
  have hfac_le : (505856 / 1168561 : ℝ) * ((625 / 49 : ℝ) * gm1 + g0 + (557 / 746 : ℝ) ^ 2 * gp1) ≤
      9 * qutritFilter n t s := by
    rw [qutritFilter_eq]; dsimp only [gm1, g0, gp1]
    exact filtered_bulk_poly_core hp hq ht0 hu hv (by dsimp [t0]; ring) hDn_pos hDs_pos hNn_eq
      hNs_eq
  exact hstep1.trans (mul_le_mul_of_nonneg_right hfac_le (sq_nonneg _))

private lemma tail_step_ratio {n t r : ℕ} (ht : 2 ≤ t) (hbridge : 72 * t < 17 * n)
    (hrt_lo : t < r) (hrt_hi : r ≤ 2 * t)
    (hη_ub : 4 * (2 * t - r) ≤ r - t + 1)
    (hθ_ub : 25 * (2 * t - r) ≤ 2 * (2 * n - 2 * t - r)) :
    (twoBallInter 9 n t (r + 1) : ℝ) ≤
      (11 * (2 * (t : ℝ) - (r : ℝ)) / (19 * (r : ℝ) - 8 * (t : ℝ) + 30)) *
        (twoBallInter 9 n t r : ℝ) := by
  rcases eq_or_lt_of_le hrt_hi with rfl | hlt
  · rw [twoBallInter_eq_zero_of_two_mul_lt (by omega), Nat.cast_zero]
    have hnum : 2 * (t : ℝ) - ((2 * t : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [hnum, mul_zero, zero_div, zero_mul]
  · set kmax : ℕ := t - (r + 1) / 2
    set θmax : ℝ := (kmax : ℝ) / (((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1))
    have hn_ge : 4 * t + 1 ≤ n := by omega
    have hθ_le : θmax ≤ 1 / 100 := by
      have hden1 : (0 : ℝ) < ((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) :=
        mul_pos (Nat.cast_pos.mpr (by dsimp [kmax]; omega)) (by norm_num)
      dsimp only [θmax]; rw [div_le_div_iff₀ hden1 (by norm_num)]
      have hnat : 100 * kmax ≤ (n - 1 - r - kmax + 1) * 8 := by dsimp [kmax]; omega
      have hR : 100 * (kmax : ℝ) ≤ ((n - 1 - r - kmax + 1 : ℕ) : ℝ) * 8 := by exact_mod_cast hnat
      linarith
    have htail := twoBallInter_ratio_tail (Q := 9) (n := n) (t := t) (s := r)
      (by omega) (by omega) hrt_lo.le hlt (by omega)
      (by simpa only [Nat.cast_ofNat] using hθ_le.trans_lt (by norm_num))
    simp only [Nat.cast_ofNat] at htail
    have hc_pos : 0 < (twoBallInter 9 n t r : ℝ) := htail.1
    rw [← div_le_iff₀ hc_pos]
    refine htail.2.trans ?_
    set η : ℝ := ((2 * t - r : ℕ) : ℝ) / (((r - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2))
    set φ : ℝ := ((2 * t - r : ℕ) : ℝ) * ((2 * t - r - 1 : ℕ) : ℝ) /
      ((((r - t + 1 : ℕ) : ℝ) ^ 2) * ((9 : ℝ) - 2) ^ 2)
    set γ : ℝ := 2 * (φ + η) / (1 - θmax)
    set δ : ℝ := (9 : ℝ) * φ / (1 - θmax)
    have hη_nn : 0 ≤ η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 28 := by
      have hden : (0 : ℝ) < ((r - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
      dsimp only [η]; rw [div_le_div_iff₀ hden (by norm_num)]
      have hR : 4 * ((2 * t - r : ℕ) : ℝ) ≤ ((r - t + 1 : ℕ) : ℝ) := by exact_mod_cast hη_ub
      linarith
    have hφ_le : φ ≤ η ^ 2 := by
      dsimp only [φ, η]; rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
    have hφ_lin : φ ≤ (1 / 28 : ℝ) * η := by nlinarith
    have h1mθ : (99 / 100 : ℝ) ≤ 1 - θmax := by linarith
    have hγ_le : γ ≤ (2900 / 1386 : ℝ) * η := by
      have h1 : γ ≤ 2 * ((1 / 28 : ℝ) * η + η) / (99 / 100) :=
        div_le_div₀ (by linarith) (by linarith) (by norm_num) h1mθ
      linarith
    have hδ_le : δ ≤ (100 / 308 : ℝ) * η := by
      have h1 : δ ≤ 9 * ((1 / 28 : ℝ) * η) / (99 / 100) :=
        div_le_div₀ (by linarith) (by linarith) (by norm_num) h1mθ
      linarith
    have hγ_nn : 0 ≤ γ := by dsimp [γ, φ, η]; exact div_nonneg (by positivity) (by linarith)
    have hδ_nn : 0 ≤ δ := by dsimp [δ, φ]; exact div_nonneg (by positivity) (by linarith)
    have hprod : (1 + γ) * (1 + δ) ≤ 1 + (77 / 30 : ℝ) * η := by
      have hgd : γ * δ ≤ (2900 / 1386 : ℝ) * (100 / 308 : ℝ) * (1 / 28 : ℝ) * η := by
        have h1 := mul_le_mul hγ_le hδ_le hδ_nn (by linarith)
        have h2 : η * η ≤ (1 / 28 : ℝ) * η := by nlinarith
        nlinarith
      nlinarith
    have hinv : 1 / (1 + (77 / 30 : ℝ) * η) ≤ 1 / ((1 + γ) * (1 + δ)) := by
      rw [div_le_div_iff₀ (by linarith) (by nlinarith)]; linarith
    have hrt_R : (t : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hrt_lo
    have hden_pos : 0 < 19 * (r : ℝ) - 8 * (t : ℝ) + 30 := by linarith
    have heq_rhs : 1 - 1 / (1 + (77 / 30 : ℝ) * η) =
        11 * (2 * (t : ℝ) - (r : ℝ)) / (19 * (r : ℝ) - 8 * (t : ℝ) + 30) := by
      have hη_eq : η = (2 * (t : ℝ) - (r : ℝ)) / (7 * ((r : ℝ) - (t : ℝ) + 1)) := by
        dsimp only [η]
        rw [Nat.cast_sub hlt.le, Nat.cast_add, Nat.cast_sub hrt_lo.le, Nat.cast_one]
        push_cast; ring
      have h1p_eq : 1 + (77 / 30 : ℝ) * η =
          (19 * (r : ℝ) - 8 * (t : ℝ) + 30) / (30 * ((r : ℝ) - (t : ℝ) + 1)) := by
        rw [hη_eq]
        have hden1 : (0 : ℝ) < (r : ℝ) - (t : ℝ) + 1 := by linarith
        field_simp [hden1.ne']; ring
      rw [h1p_eq, one_div_div, ← sub_eq_zero, sub_sub, ← add_div, sub_eq_zero,
        eq_div_iff hden_pos.ne']; ring
    linarith

private lemma tail_poly_nonneg {a0 b0 c0 : ℝ} (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (hc0 : 0 ≤ c0) :
    let a3 := a0 + 1
    let b3 := b0
    let c3 := c0 + 1
    let T110 := 32 * a3 + 765 * b3 + 17 * c3 + 969
    let N110 := 142 * a3 + 3240 * b3 + 72 * c3 + 4104
    let S110 := 64 * a3 + 1420 * b3 + 34 * c3 + 1938
    let D110 : ℝ := 110
    let N1 := 11 * (b3 + 2) * D110
    let D1 := 19 * (S110 - 2 * D110) - 8 * T110 + 30 * D110
    let N2 := 11 * (b3 + 1) * D110
    let D2 := 19 * (S110 - D110) - 8 * T110 + 30 * D110
    let N3 := 11 * b3 * D110
    let D3 := 19 * S110 - 8 * T110 + 30 * D110
    let neg3 := S110 * (S110 - D110)
    let gm1 := S110 * (8 * N110 + 7 * T110 - 14 * S110 + 6 * D110)
    let g0 := 9 * N110 ^ 2 + 7 * N110 * T110 + 40 * N110 * S110 - 9 * N110 * D110 +
      49 * T110 * S110 - 33 * S110 ^ 2 - 7 * S110 * D110
    let gp1 := 8 * (N110 - S110) * (8 * N110 + 7 * T110 - 14 * S110 - 8 * D110)
    0 ≤ neg3 * D1 * D2 * D3 - gm1 * N1 * D2 * D3 - g0 * N1 * N2 * D3 - gp1 * N1 * N2 * N3 := by
  intro a3 b3 c3 T110 N110 S110 D110 N1 D1 N2 D2 N3 D3 neg3 gm1 g0 gp1
  set g1 : ℝ := 658941760051488 + 1609192378226724 * c0 + 95254649589582 * c0 ^ 2 +
    2122260429090 * c0 ^ 3 + 20910838338 * c0 ^ 4 + 76672278 * c0 ^ 5 +
    1164958274056296 * b0 + 4466041348265792 * b0 * c0 + 199617472418669 * b0 * c0 ^ 2 +
    2970140732172 * b0 * c0 ^ 3
  set g2 : ℝ := 14640823521 * b0 * c0 ^ 4 + 1853618627269760 * b0 ^ 2 +
    4729184172855139 * b0 ^ 2 * c0 + 140650155957297 * b0 ^ 2 * c0 ^ 2 +
    1045147006254 * b0 ^ 2 * c0 ^ 3 + 2662236324079298 * b0 ^ 3 +
    2261736058973389 * b0 ^ 3 * c0 + 33300386731963 * b0 ^ 3 * c0 ^ 2 +
    1810469577681550 * b0 ^ 4 + 411423454543700 * b0 ^ 4 * c0
  set g3 : ℝ := 430039123635100 * b0 ^ 5 + 2839059199466304 * a0 +
    350363534742984 * a0 * c0 + 11866715577690 * a0 * c0 ^ 2 +
    156892403232 * a0 * c0 ^ 3 + 721621440 * a0 * c0 ^ 4 + 7914536405990592 * a0 * b0 +
    735910945641378 * a0 * b0 * c0 + 16631799210951 * a0 * b0 * c0 ^ 2
  set g4 : ℝ := 109959834384 * a0 * b0 * c0 ^ 3 + 8425970237936004 * a0 * b0 ^ 2 +
    519774411884949 * a0 * b0 ^ 2 * c0 + 5861079990717 * a0 * b0 ^ 2 * c0 ^ 2 +
    4053764509071534 * a0 * b0 ^ 3 + 123367389151131 * a0 * b0 ^ 3 * c0 +
    741998860425450 * a0 * b0 ^ 4 + 321977876312352 * a0 ^ 2 +
    22115298255060 * a0 ^ 2 * c0
  set g5 : ℝ := 441426336768 * a0 ^ 2 * c0 ^ 2 + 2716692480 * a0 ^ 2 * c0 ^ 3 +
    677904746184984 * a0 ^ 2 * b0 + 31041533703486 * a0 ^ 2 * b0 * c0 +
    309692837376 * a0 ^ 2 * b0 * c0 ^ 2 + 480006144961452 * a0 ^ 2 * b0 ^ 2 +
    10955442108522 * a0 ^ 2 * b0 ^ 2 * c0 + 114221158380468 * a0 ^ 2 * b0 ^ 3 +
    13736764344960 * a0 ^ 3
  set g6 : ℝ := 551984136192 * a0 ^ 3 * c0 + 5113774080 * a0 ^ 3 * c0 ^ 2 +
    19310261456832 * a0 ^ 3 * b0 + 387652829184 * a0 ^ 3 * b0 * c0 +
    6825488549184 * a0 ^ 3 * b0 ^ 2 + 258833645568 * a0 ^ 4 + 4812963840 * a0 ^ 4 * c0 +
    181963063296 * a0 ^ 4 * b0 + 1811939328 * a0 ^ 5
  have hg1 : 0 ≤ g1 := by dsimp [g1]; positivity
  have hg2 : 0 ≤ g2 := by dsimp [g2]; positivity
  have hg3 : 0 ≤ g3 := by dsimp [g3]; positivity
  have hg4 : 0 ≤ g4 := by dsimp [g4]; positivity
  have hg5 : 0 ≤ g5 := by dsimp [g5]; positivity
  have hg6 : 0 ≤ g6 := by dsimp [g6]; positivity
  have hcert : neg3 * D1 * D2 * D3 - gm1 * N1 * D2 * D3 - g0 * N1 * N2 * D3 -
      gp1 * N1 * N2 * N3 = (2000 : ℝ) * (g1 + g2 + g3 + g4 + g5 + g6) := by
    dsimp only [neg3, gm1, g0, gp1, N1, D1, N2, D2, N3, D3, T110, N110, S110, D110, a3, b3, c3,
      g1, g2, g3, g4, g5, g6]
    ring
  linarith only [hcert, hg1, hg2, hg3, hg4, hg5, hg6]

private lemma filtered_overlap_tail {n t s : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n)
    (hs2t : s ≤ 2 * t) (htail : 32 * n + 57 < 45 * s + 52 * t) :
    filteredG n t s ≤ 0 := by
  have hbridge := hwin.2.1
  set a : ℕ := 17 * n - 72 * t
  set b : ℕ := 2 * t - s
  set c : ℕ := 45 * s + 52 * t - 32 * n - 57
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hT_nat : 110 * t = 32 * a + 765 * b + 17 * c + 969 := by dsimp [a, b, c]; omega
  have hN_nat : 110 * n = 142 * a + 3240 * b + 72 * c + 4104 := by dsimp [a, b, c]; omega
  have hS_nat : 110 * s = 64 * a + 1420 * b + 34 * c + 1938 := by dsimp [a, b, c]; omega
  have hts_gap : t + 10 ≤ s := by omega
  have hs_ge : 12 ≤ s := by omega
  have hr1 := tail_step_ratio (n := n) (t := t) (r := s - 2) ht hbridge (by omega) (by omega)
    (by omega) (by omega)
  have hr2 := tail_step_ratio (n := n) (t := t) (r := s - 1) ht hbridge (by omega) (by omega)
    (by omega) (by omega)
  have hr3 := tail_step_ratio (n := n) (t := t) (r := s) ht hbridge (by omega) hs2t
    (by omega) (by omega)
  rw [show s - 2 + 1 = s - 1 by omega] at hr1
  rw [show s - 1 + 1 = s by omega] at hr2
  set a0 : ℝ := ((a - 1 : ℕ) : ℝ)
  set b0 : ℝ := (b : ℝ)
  set c0 : ℝ := ((c - 1 : ℕ) : ℝ)
  have ha0 : 0 ≤ a0 := Nat.cast_nonneg _
  have hb0 : 0 ≤ b0 := Nat.cast_nonneg _
  have hc0 : 0 ≤ c0 := Nat.cast_nonneg _
  have ha_eq : (a : ℝ) = a0 + 1 := by
    dsimp [a0]; rw [Nat.cast_sub ha1, Nat.cast_one]; ring
  have hc_eq : (c : ℝ) = c0 + 1 := by
    dsimp [c0]; rw [Nat.cast_sub hc1, Nat.cast_one]; ring
  have hT_R : 110 * (t : ℝ) = 32 * (a0 + 1) + 765 * b0 + 17 * (c0 + 1) + 969 := by
    have hR : ((110 * t : ℕ) : ℝ) = ((32 * a + 765 * b + 17 * c + 969 : ℕ) : ℝ) :=
      congrArg Nat.cast hT_nat
    push_cast at hR; rw [ha_eq, hc_eq] at hR; exact hR
  have hN_R : 110 * (n : ℝ) = 142 * (a0 + 1) + 3240 * b0 + 72 * (c0 + 1) + 4104 := by
    have hR : ((110 * n : ℕ) : ℝ) = ((142 * a + 3240 * b + 72 * c + 4104 : ℕ) : ℝ) :=
      congrArg Nat.cast hN_nat
    push_cast at hR; rw [ha_eq, hc_eq] at hR; exact hR
  have hS_R : 110 * (s : ℝ) = 64 * (a0 + 1) + 1420 * b0 + 34 * (c0 + 1) + 1938 := by
    have hR : ((110 * s : ℕ) : ℝ) = ((64 * a + 1420 * b + 34 * c + 1938 : ℕ) : ℝ) :=
      congrArg Nat.cast hS_nat
    push_cast at hR; rw [ha_eq, hc_eq] at hR; exact hR
  have hb0_eq : b0 = 2 * (t : ℝ) - (s : ℝ) := by
    dsimp [b0, b]; rw [Nat.cast_sub hs2t]; push_cast; ring
  have hcast_sm2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hcast_sm1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_sm2] at hr1
  rw [hcast_sm1] at hr2
  set q1 : ℝ := 11 * (2 * (t : ℝ) - ((s : ℝ) - 2)) / (19 * ((s : ℝ) - 2) - 8 * (t : ℝ) + 30)
  set q2 : ℝ := 11 * (2 * (t : ℝ) - ((s : ℝ) - 1)) / (19 * ((s : ℝ) - 1) - 8 * (t : ℝ) + 30)
  set q3 : ℝ := 11 * (2 * (t : ℝ) - (s : ℝ)) / (19 * (s : ℝ) - 8 * (t : ℝ) + 30)
  have hD1_p : 0 < 19 * ((s : ℝ) - 2) - 8 * (t : ℝ) + 30 := by linarith
  have hD2_p : 0 < 19 * ((s : ℝ) - 1) - 8 * (t : ℝ) + 30 := by linarith
  have hD3_p : 0 < 19 * (s : ℝ) - 8 * (t : ℝ) + 30 := by linarith
  have hq1_nn : 0 ≤ q1 := div_nonneg (by linarith) hD1_p.le
  have hq2_nn : 0 ≤ q2 := div_nonneg (by linarith) hD2_p.le
  have hq3_nn : 0 ≤ q3 := div_nonneg (by linarith) hD3_p.le
  have hc_m1 : (twoBallInter 9 n t (s - 1) : ℝ) ≤ q1 * (twoBallInter 9 n t (s - 2) : ℝ) := hr1
  have hc_0 : (twoBallInter 9 n t s : ℝ) ≤ q1 * q2 * (twoBallInter 9 n t (s - 2) : ℝ) := by
    calc (twoBallInter 9 n t s : ℝ)
        ≤ q2 * (twoBallInter 9 n t (s - 1) : ℝ) := hr2
      _ ≤ q2 * (q1 * (twoBallInter 9 n t (s - 2) : ℝ)) := mul_le_mul_of_nonneg_left hc_m1 hq2_nn
      _ = q1 * q2 * (twoBallInter 9 n t (s - 2) : ℝ) := by ring
  have hc_p1 : (twoBallInter 9 n t (s + 1) : ℝ) ≤
      q1 * q2 * q3 * (twoBallInter 9 n t (s - 2) : ℝ) := by
    calc (twoBallInter 9 n t (s + 1) : ℝ)
        ≤ q3 * (twoBallInter 9 n t s : ℝ) := hr3
      _ ≤ q3 * (q1 * q2 * (twoBallInter 9 n t (s - 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_0 hq3_nn
      _ = q1 * q2 * q3 * (twoBallInter 9 n t (s - 2) : ℝ) := by ring
  set gm1 : ℝ := (s : ℝ) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) + 6)
  set g0 : ℝ := 9 * (n : ℝ) ^ 2 + 7 * (n : ℝ) * (t : ℝ) + 40 * (n : ℝ) * (s : ℝ) - 9 * (n : ℝ) +
    49 * (t : ℝ) * (s : ℝ) - 33 * (s : ℝ) ^ 2 - 7 * (s : ℝ)
  set gp1 : ℝ := 8 * ((n : ℝ) - (s : ℝ)) * (8 * (n : ℝ) + 7 * (t : ℝ) - 14 * (s : ℝ) - 8)
  have ht_R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hs_R : (12 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
  have hs2t_R : (s : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hs2t
  have hn_R : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show 4 * t + 1 ≤ n by omega)
  have hgm1_nn : 0 ≤ gm1 := by dsimp [gm1]; nlinarith only [ht_R, hs_R, hs2t_R, hn_R]
  have hg0_nn : 0 ≤ g0 := by dsimp [g0]; nlinarith only [ht_R, hs_R, hs2t_R, hn_R]
  have hgp1_nn : 0 ≤ gp1 := by dsimp [gp1]; nlinarith only [ht_R, hs_R, hs2t_R, hn_R]
  have hdrop : filteredG n t s ≤
      (gm1 * q1 + g0 * (q1 * q2) + gp1 * (q1 * q2 * q3) - (s : ℝ) * ((s : ℝ) - 1)) *
        (twoBallInter 9 n t (s - 2) : ℝ) := by
    unfold filteredG; dsimp only [gm1, g0, gp1]
    have hneg2 : 0 ≤ 64 * ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ) - 1) *
        (twoBallInter 9 n t (s + 2) : ℝ) := by
      have h1 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) := by linarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) - 1 := by linarith
      positivity
    have hA := mul_le_mul_of_nonneg_left hc_m1 hgm1_nn
    have hB := mul_le_mul_of_nonneg_left hc_0 hg0_nn
    have hC := mul_le_mul_of_nonneg_left hc_p1 hgp1_nn
    linarith
  have hcoeff_nonpos :
      gm1 * q1 + g0 * (q1 * q2) + gp1 * (q1 * q2 * q3) - (s : ℝ) * ((s : ℝ) - 1) ≤ 0 := by
    have hpoly := tail_poly_nonneg ha0 hb0 hc0
    have hident : 110 ^ 5 * ((19 * ((s : ℝ) - 2) - 8 * (t : ℝ) + 30) *
        (19 * ((s : ℝ) - 1) - 8 * (t : ℝ) + 30) * (19 * (s : ℝ) - 8 * (t : ℝ) + 30)) *
        ((s : ℝ) * ((s : ℝ) - 1) - (gm1 * q1 + g0 * (q1 * q2) + gp1 * (q1 * q2 * q3))) =
        (let a3 := a0 + 1; let b3 := b0; let c3 := c0 + 1
         let T110 := 32 * a3 + 765 * b3 + 17 * c3 + 969
         let N110 := 142 * a3 + 3240 * b3 + 72 * c3 + 4104
         let S110 := 64 * a3 + 1420 * b3 + 34 * c3 + 1938
         let D110 : ℝ := 110
         let N1 := 11 * (b3 + 2) * D110
         let D1 := 19 * (S110 - 2 * D110) - 8 * T110 + 30 * D110
         let N2 := 11 * (b3 + 1) * D110
         let D2 := 19 * (S110 - D110) - 8 * T110 + 30 * D110
         let N3 := 11 * b3 * D110
         let D3 := 19 * S110 - 8 * T110 + 30 * D110
         let neg3 := S110 * (S110 - D110)
         let gm1' := S110 * (8 * N110 + 7 * T110 - 14 * S110 + 6 * D110)
         let g0' := 9 * N110 ^ 2 + 7 * N110 * T110 + 40 * N110 * S110 - 9 * N110 * D110 +
           49 * T110 * S110 - 33 * S110 ^ 2 - 7 * S110 * D110
         let gp1' := 8 * (N110 - S110) * (8 * N110 + 7 * T110 - 14 * S110 - 8 * D110)
         neg3 * D1 * D2 * D3 - gm1' * N1 * D2 * D3 - g0' * N1 * N2 * D3 -
           gp1' * N1 * N2 * N3) := by
      have hgen : ∀ (tR nR sR T110 N110 S110 b3 : ℝ),
          19 * (sR - 2) - 8 * tR + 30 ≠ 0 → 19 * (sR - 1) - 8 * tR + 30 ≠ 0 →
          19 * sR - 8 * tR + 30 ≠ 0 →
          110 * tR = T110 → 110 * nR = N110 → 110 * sR = S110 → b3 = 2 * tR - sR →
          110 ^ 5 * ((19 * (sR - 2) - 8 * tR + 30) * (19 * (sR - 1) - 8 * tR + 30) *
            (19 * sR - 8 * tR + 30)) *
            (sR * (sR - 1) -
              (sR * (8 * nR + 7 * tR - 14 * sR + 6) *
                  (11 * (2 * tR - (sR - 2)) / (19 * (sR - 2) - 8 * tR + 30)) +
                (9 * nR ^ 2 + 7 * nR * tR + 40 * nR * sR - 9 * nR + 49 * tR * sR -
                  33 * sR ^ 2 - 7 * sR) *
                  ((11 * (2 * tR - (sR - 2)) / (19 * (sR - 2) - 8 * tR + 30)) *
                    (11 * (2 * tR - (sR - 1)) / (19 * (sR - 1) - 8 * tR + 30))) +
                8 * (nR - sR) * (8 * nR + 7 * tR - 14 * sR - 8) *
                  ((11 * (2 * tR - (sR - 2)) / (19 * (sR - 2) - 8 * tR + 30)) *
                    (11 * (2 * tR - (sR - 1)) / (19 * (sR - 1) - 8 * tR + 30)) *
                    (11 * (2 * tR - sR) / (19 * sR - 8 * tR + 30))))) =
          let D110 : ℝ := 110
          let N1 := 11 * (b3 + 2) * D110
          let D1 := 19 * (S110 - 2 * D110) - 8 * T110 + 30 * D110
          let N2 := 11 * (b3 + 1) * D110
          let D2 := 19 * (S110 - D110) - 8 * T110 + 30 * D110
          let N3 := 11 * b3 * D110
          let D3 := 19 * S110 - 8 * T110 + 30 * D110
          let neg3 := S110 * (S110 - D110)
          let gm1' := S110 * (8 * N110 + 7 * T110 - 14 * S110 + 6 * D110)
          let g0' := 9 * N110 ^ 2 + 7 * N110 * T110 + 40 * N110 * S110 - 9 * N110 * D110 +
            49 * T110 * S110 - 33 * S110 ^ 2 - 7 * S110 * D110
          let gp1' := 8 * (N110 - S110) * (8 * N110 + 7 * T110 - 14 * S110 - 8 * D110)
          neg3 * D1 * D2 * D3 - gm1' * N1 * D2 * D3 - g0' * N1 * N2 * D3 -
            gp1' * N1 * N2 * N3 := by
        intro tR nR sR T110 N110 S110 b3 h1 h2 h3 hT hN hS hb
        dsimp only
        field_simp [h1, h2, h3]
        rw [show tR = T110 / 110 by linarith, show nR = N110 / 110 by linarith,
          show sR = S110 / 110 by linarith, show b3 = (2 * T110 - S110) / 110 by linarith]
        ring
      dsimp only [gm1, g0, gp1, q1, q2, q3]
      exact hgen (t : ℝ) (n : ℝ) (s : ℝ) _ _ _ b0 hD1_p.ne' hD2_p.ne' hD3_p.ne'
        hT_R hN_R hS_R hb0_eq
    have hDprod : 0 < 110 ^ 5 * ((19 * ((s : ℝ) - 2) - 8 * (t : ℝ) + 30) *
        (19 * ((s : ℝ) - 1) - 8 * (t : ℝ) + 30) * (19 * (s : ℝ) - 8 * (t : ℝ) + 30)) := by
      positivity
    have hge : 0 ≤ 110 ^ 5 * ((19 * ((s : ℝ) - 2) - 8 * (t : ℝ) + 30) *
        (19 * ((s : ℝ) - 1) - 8 * (t : ℝ) + 30) * (19 * (s : ℝ) - 8 * (t : ℝ) + 30)) *
        ((s : ℝ) * ((s : ℝ) - 1) - (gm1 * q1 + g0 * (q1 * q2) + gp1 * (q1 * q2 * q3))) := by
      rw [hident]; exact hpoly
    have hle := nonneg_of_mul_nonneg_right hge hDprod
    linarith only [hle]
  exact hdrop.trans (mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (Nat.cast_nonneg _))

end OverlappingClosures

/-! ### 4. Qutrit Bridge Closure, Theorem 1, and Corollary 4 -/

section MainTheorems

/-- **Qutrit bridge quantum Hamming bound**: every exact qutrit quantum subspace code
`((n, K, d))_3` with `K ≥ 1`, `2 ≤ t = (d - 1) / 2`, and `IsBridgeWindow t n` satisfies
`K * V_t^{(9)}(n) ≤ 3^n`. -/
theorem qutrit_bridge_hamming {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 ≤ K) (hq : Fintype.card A = 3)
    (ht : 2 ≤ (d - 1) / 2) (hwin : IsBridgeWindow ((d - 1) / 2) (Fintype.card ι)) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  set n := Fintype.card ι
  set t := (d - 1) / 2
  have hn_ge : 4 * t + 1 ≤ n := by rcases hwin with ⟨_, hlo, _⟩; omega
  have h9 : Fintype.card A ^ 2 = 9 := by rw [hq]; norm_num
  let f : ℕ → ℝ := fun i ↦ qutritFilter n t i * (lloydSum 9 n t i) ^ 2
  have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume 9 n t : ℝ) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 9 n t)
  have hfilt0 : qutritFilter n t 0 = (n : ℝ) * ((n : ℝ) + 7 * (t : ℝ) - 1) := by
    rw [qutritFilter_eq]; push_cast; ring
  have hfilt0_pos : 0 < qutritFilter n t 0 := by
    rw [hfilt0]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have hf0_eq : f 0 = qutritFilter n t 0 * (TauCeti.hammingBallVolume 9 n t : ℝ) ^ 2 := by
    simp [f, lloydSum_zero_right (by omega : 1 ≤ 9)]
  have hf0_pos : 0 < f 0 := by rw [hf0_eq]; exact mul_pos hfilt0_pos (sq_pos_of_pos hVpos)
  have hfhat_eq : ∀ s ≤ n,
      ∑ i ∈ Finset.range (n + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) n i s : ℝ) =
      (9 : ℝ) ^ n * filteredG n t s / 9 := fun s hsn ↦ by
    rw [h9]
    have h := filtered_fourier_eq (n := n) (t := t) hsn
    dsimp only [f]
    linarith
  have hfhat0_eq :
      ∑ i ∈ Finset.range (n + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) n i 0 : ℝ) =
      (9 : ℝ) ^ n * qutritFilter n t 0 * (TauCeti.hammingBallVolume 9 n t : ℝ) := by
    rw [hfhat_eq 0 (Nat.zero_le n), filtered_origin_norm ht hn_ge, hfilt0]
    ring
  have hratio :
      (∑ i ∈ Finset.range (n + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) n i 0 : ℝ)) / f 0 =
      (9 : ℝ) ^ n / (TauCeti.hammingBallVolume 9 n t : ℝ) := by
    rw [hfhat0_eq, hf0_eq, sq]
    field_simp [hfilt0_pos.ne', hVpos.ne']
  have hlp := liXing_lp_bound hC hK (by omega) f hf0_pos
    (fun i hin ↦ mul_nonneg (qutritFilter_nonneg (by omega) hin) (sq_nonneg _))
    (by rw [hfhat0_eq]; positivity)
    (fun s hs1 hsd hsn ↦ by
      rw [hfhat_eq s hsn, hratio]
      by_cases hs2t : s ≤ 2 * t
      · have hmain : (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t s ≤
            9 * f s := by
          dsimp only [f]; rw [← mul_assoc]
          rcases eq_or_ne s 1 with rfl | hsne1
          · exact filtered_overlap_s1 ht hwin
          · rcases eq_or_ne s 2 with rfl | hsne2
            · exact filtered_overlap_s2 ht hwin
            · by_cases hbulk : 45 * s + 52 * t ≤ 32 * n + 57
              · exact filtered_overlap_bulk ht hwin (by omega) hs2t hbulk
              · push Not at hbulk
                have hle0 := filtered_overlap_tail ht hwin hs2t hbulk
                have h1 : (TauCeti.hammingBallVolume 9 n t : ℝ) * filteredG n t s ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hVpos.le hle0
                have h2 : 0 ≤ 9 * (qutritFilter n t s * (lloydSum 9 n t s) ^ 2) :=
                  mul_nonneg (by norm_num)
                    (mul_nonneg (qutritFilter_nonneg (by omega) hsn) (sq_nonneg _))
                linarith
        have h9n_nn : (0 : ℝ) ≤ (9 : ℝ) ^ n := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hVpos]
        nlinarith
      · have hle0 := filtered_nonoverlap_nonpos ht hwin (by omega) hsn
        have h1 : (9 : ℝ) ^ n * filteredG n t s / 9 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0)
            (by norm_num)
        have h2 : 0 ≤ (9 : ℝ) ^ n / (TauCeti.hammingBallVolume 9 n t : ℝ) * f s :=
          mul_nonneg (by positivity)
            (mul_nonneg (qutritFilter_nonneg (by omega) hsn) (sq_nonneg _))
        linarith)
    (fun s hds hsn ↦ by
      rw [hfhat_eq s hsn]
      have hd1 : 1 ≤ d := hC.2.1
      have hle0 := filtered_nonoverlap_nonpos ht hwin (by omega) hsn
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0)
        (by norm_num))
  rw [hratio, hq] at hlp
  have h9n : (9 : ℝ) ^ n = (3 : ℝ) ^ n * (3 : ℝ) ^ n := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
  rw [h9n, le_div_iff₀ hVpos] at hlp
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hfinal_R : (K : ℝ) * (TauCeti.hammingBallVolume 9 n t : ℝ) ≤ (3 : ℝ) ^ n := by
    norm_num at hlp ⊢
    nlinarith
  have hfinal_nat : K * TauCeti.hammingBallVolume 9 n t ≤ 3 ^ n := by exact_mod_cast hfinal_R
  simpa only [hq, show 3 ^ 2 = 9 by norm_num] using hfinal_nat

/-- **Theorem 1 (`thm:nonbinary`, `main.tex:64-67`) — Nonbinary Quantum Hamming Bound**:
every exact quantum subspace code `((n, K, d))_q` (`C : Submodule ℂ (Coding.QuditSpace A ι)`,
`n = Fintype.card ι`, `q = Fintype.card A`) with `K > 1` and `q ≥ 3` satisfies the quantum Hamming
bound `K * V_t^{(q^2)}(n) ≤ q^n`, where `t = (d - 1) / 2`. -/
theorem nonbinary_quantum_hamming_bound {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 < K) (hq : 3 ≤ Fintype.card A) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  by_cases hq4 : 4 ≤ Fintype.card A
  · exact quantumHammingBound_of_four_le hC hK hq4
  · have hq3 : Fintype.card A = 3 := by omega
    set t := (d - 1) / 2
    set n := Fintype.card ι
    rcases eq_or_ne t 0 with ht0 | htne
    · rw [ht0, TauCeti.hammingBallVolume_zero_right, mul_one]
      exact hC.le_pow
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero htne
      by_cases hshort : 17 * n ≤ 72 * t
      · exact qutrit_shortRange_hamming hC hK hq3 hshort
      · by_cases hlong : 373 * t ≤ 84 * (n - 1)
        · exact qutrit_longRange_hamming hC (by omega) hq3 ht1 hlong
        · have hwin : IsBridgeWindow t n := ⟨ht1, by omega, by omega⟩
          by_cases ht2 : 2 ≤ t
          · exact qutrit_bridge_hamming hC (by omega) hq3 ht2 hwin
          · have ht_eq : t = 1 := by omega
            have hn_eq : n = 5 := by rcases hwin with ⟨_, hlo, hhi⟩; omega
            exact qutrit_endpoint_one_five hC (by omega) hq3 hn_eq ht_eq

/-- **Corollary 4 (`cor:arbitrary`, `main.tex:205-208`) — Quantum Hamming Bound in Arbitrary Local
Dimension**: combining Theorem 1 (`q ≥ 3`) with the explicit independent binary (`q = 2`) endpoint
preprint hypothesis `BinaryQuantumHammingConjecture` (`arXiv:2606.15558`), every exact quantum
subspace code `((n, K, d))_q` with `K > 1` and `q ≥ 2` satisfies `K * V_t^{(q^2)}(n) ≤ q^n`. -/
theorem quantum_hamming_bound_arbitrary_dim {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 < K) (hq : 2 ≤ Fintype.card A)
    (hBin : BinaryQuantumHammingConjecture) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  by_cases hq3 : 3 ≤ Fintype.card A
  · exact nonbinary_quantum_hamming_bound hC hK hq3
  · have hq2 : Fintype.card A = 2 := by omega
    set n := Fintype.card ι
    let eι : ι ≃ Fin n := Fintype.equivFin ι
    let eA : A ≃ Fin 2 := Fintype.equivFinOfCardEq hq2
    have hC' := hC.map_reindex eι eA
    have hres := hBin n K d _ hC' hK
    simpa only [hq2, show 2 ^ 2 = 4 by norm_num] using hres

end MainTheorems

end Papers.arxiv_2606_22538
