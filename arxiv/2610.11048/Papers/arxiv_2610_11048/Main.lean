module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Qi Zhang, "Revisiting Positive Exponent
   power weighted Stein-Weiss inequalities in $L^1$", arXiv:2610.11048,
   https://arxiv.org/abs/2610.11048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2610_11048.Cocanceling
public import Papers.arxiv_2610_11048.KernelApprox
public import Papers.arxiv_2610_11048.Necessity
public import Papers.arxiv_2610_11048.Prelims
public import Papers.arxiv_2610_11048.Sufficiency

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Positive-Exponent Power-Weighted $L^1$ Stein--Weiss Theorems (`arXiv:2610.11048`)

This module combines the necessity and sufficiency results into the main characterizations
of positive-exponent power-weighted $L^1$ Stein--Weiss inequalities for Riesz potentials
$\mathcal{I}_\lambda$ (`arXiv:2610.11048`), together with concrete non-vacuity and
separation witnesses on `EuclideanSpace ℝ (Fin 3)`:

1. **Generic characterization (`newSW`, `newSW_iff`, `newSW_scalar`)**:
   when `a > 0`, `a ∉ ℕ`, `1 ≤ q < n / (n - λ)`, `(n + b) / q = n - λ + a`, and either
   `λ` is not a positive even integer or `⌊a⌋ < λ`, the weighted Stein--Weiss inequality holds
   for `f ∈ C^∞_c(ℝ^n, E)` if and only if `f` satisfies `VanishingMomentCond ⌊a⌋ f`.
2. **Even-integer characterization (`newSW_even`, `newSW_even_iff`, `newSW_even_scalar`,
   `newSW_even_of_even_int`)**:
   when `λ = 2k` (`1 ≤ k`, `2k < n`) and `2k ≤ ⌊a⌋`, the weighted Stein--Weiss inequality holds
   for `f ∈ C^∞_c(ℝ^n, E)` if and only if `f` satisfies `PolyharmonicMomentCond k ⌊a⌋ f`.
3. **Intended-domain non-vacuity and separation witnesses on `ℝ³`**:
   the Laplacian `laplacianBumpFinThree` of a radial smooth bump `bumpFinThree` satisfies
   `PolyharmonicMomentCond 1 2` and the weighted Stein--Weiss bound for `I_2` (`a = 5/2`,
   `q = 2`, `b = 4`), while violating `VanishingMomentCond 2` and failing the weighted
   Stein--Weiss bound for the non-even exponent `λ = 3/2` (`q = 3/2`, `b = 3`, `a = 5/2`).

## Main declarations

* `Papers.arxiv_2610_11048.nat_ceil_sub_one_eq_floor_of_not_natCast`
* `Papers.arxiv_2610_11048.newSW`, `Papers.arxiv_2610_11048.newSW_iff`,
  `Papers.arxiv_2610_11048.newSW_scalar`
* `Papers.arxiv_2610_11048.newSW_even`, `Papers.arxiv_2610_11048.newSW_even_iff`,
  `Papers.arxiv_2610_11048.newSW_even_scalar`,
  `Papers.arxiv_2610_11048.newSW_even_of_even_int`
* `Papers.arxiv_2610_11048.bumpFinThree`,
  `Papers.arxiv_2610_11048.isSmoothCompactSupp_bumpFinThree`,
  `Papers.arxiv_2610_11048.zero_lt_integral_bumpFinThree`
* `Papers.arxiv_2610_11048.laplacianBumpFinThree`,
  `Papers.arxiv_2610_11048.isSmoothCompactSupp_laplacianBumpFinThree`,
  `Papers.arxiv_2610_11048.integral_eval_mul_laplacian_eq_of_isSmoothCompactSupp`
* `Papers.arxiv_2610_11048.witness_newSW_even_polyharmonicMomentCond`,
  `Papers.arxiv_2610_11048.witness_newSW_even_satisfies_SW`,
  `Papers.arxiv_2610_11048.witness_newSW_even_not_vanishingMomentCond`,
  `Papers.arxiv_2610_11048.witness_newSW_generic_fails_for_non_even`

## Source correspondence

* Source: `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`, Wen Qi Zhang).
* `\label{newSW}`: `Papers.arxiv_2610_11048.newSW`, `Papers.arxiv_2610_11048.newSW_iff`,
  `Papers.arxiv_2610_11048.newSW_scalar`.
* `\label{newSW_even}`: `Papers.arxiv_2610_11048.newSW_even`,
  `Papers.arxiv_2610_11048.newSW_even_iff`, `Papers.arxiv_2610_11048.newSW_even_scalar`,
  `Papers.arxiv_2610_11048.newSW_even_of_even_int`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory TauCeti
open scoped ContDiff ENNReal Gradient Laplacian Topology

namespace Papers.arxiv_2610_11048

/-! ### Section 1: Main Stein--Weiss Theorems -/

section MainTheorems

/-- For a positive non-integer real number `a`, `Nat.ceil a - 1 = Nat.floor a`. -/
theorem nat_ceil_sub_one_eq_floor_of_not_natCast {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ k : ℕ, a ≠ (k : ℝ)) : Nat.ceil a - 1 = Nat.floor a := by
  have hfloor_lt : (Nat.floor a : ℝ) < a :=
    lt_of_le_of_ne (Nat.floor_le ha.le) (ha_int (Nat.floor a)).symm
  have hlt_ceil : Nat.floor a < Nat.ceil a := Nat.lt_ceil.mpr hfloor_lt
  have hceil_le : Nat.ceil a ≤ Nat.floor a + 1 :=
    Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one a).le)
  omega

/-- **Generic power-weighted $L^1$ Stein--Weiss characterization**: for `n ≥ 2`, `0 < λ < n`,
`a > 0` with `a ∉ ℕ`, `1 ≤ q < n / (n - λ)`, `(n + b) / q = n - λ + a`, and either `λ` not a
positive even integer or `⌊a⌋ < λ`, the power-weighted Stein--Weiss inequality holds for
`f ∈ C^∞_c(ℝ^n, E)` if and only if `VanishingMomentCond ⌊a⌋ f` holds. -/
theorem newSW {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (ha : 0 < a) (ha_int : ∀ k : ℕ, a ≠ (k : ℝ)) (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam))
    (hscaling : (n + b) / q = n - lam + a)
    (hcase : (¬ ∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ)) ∨ (Nat.floor a : ℝ) < lam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      VanishingMomentCond (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖)) ∧
    (∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) →
      VanishingMomentCond (Nat.floor a) f) := by
  refine ⟨suff_generic hn hlam0 hlam ha ha_int hq1 hq_lt hscaling, fun {f} hf hSW ↦ ?_⟩
  have hfloor : Nat.ceil a - 1 = Nat.floor a := nat_ceil_sub_one_eq_floor_of_not_natCast ha ha_int
  have hnot : ¬ (∃ k₀ : ℕ, 1 ≤ k₀ ∧ lam = 2 * (k₀ : ℝ) ∧ 2 * k₀ ≤ Nat.ceil a - 1) := by
    rintro ⟨k₀, hk₀, hlam_eq, hle⟩
    rw [hfloor] at hle
    rcases hcase with hno | hlt
    · exact hno ⟨k₀, hk₀, hlam_eq⟩
    · have hle_real : lam ≤ (Nat.floor a : ℝ) := by
        rw [hlam_eq]
        exact_mod_cast hle
      linarith
  have hnec := necessity_mean_0_generic hn hlam0 hlam ha hq1 hscaling hnot hf hSW
  rwa [hfloor] at hnec

/-- Per-function equivalence form of the generic power-weighted $L^1$ Stein--Weiss
characterization for any `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem newSW_iff {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (ha : 0 < a) (ha_int : ∀ k : ℕ, a ≠ (k : ℝ)) (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam))
    (hscaling : (n + b) / q = n - lam + a)
    (hcase : (¬ ∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ)) ∨ (Nat.floor a : ℝ) < lam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) ↔
      VanishingMomentCond (Nat.floor a) f := by
  obtain ⟨⟨C, hC0, hsuff⟩, hnec⟩ :=
    newSW hn hlam0 hlam ha ha_int hq1 hq_lt hscaling hcase (E := E)
  refine ⟨hnec hf, fun hmom ↦ ⟨C, hC0.le, ?_⟩⟩
  rw [← ENNReal.ofReal_mul hC0.le]
  exact hsuff hf hmom

/-- Scalar (`E = ℝ`) specialization of `newSW`. -/
theorem newSW_scalar {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (ha : 0 < a) (ha_int : ∀ k : ℕ, a ≠ (k : ℝ)) (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam))
    (hscaling : (n + b) / q = n - lam + a)
    (hcase : (¬ ∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ)) ∨ (Nat.floor a : ℝ) < lam) :
    (∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, IsSmoothCompactSupp f →
      VanishingMomentCond (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖)) ∧
    (∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, IsSmoothCompactSupp f →
      (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) →
      VanishingMomentCond (Nat.floor a) f) :=
  newSW hn hlam0 hlam ha ha_int hq1 hq_lt hscaling hcase

/-- **Even-exponent power-weighted $L^1$ Stein--Weiss characterization**: for `n ≥ 2`, `1 ≤ k`
with `2k < n`, `a > 0` with `a ∉ ℕ`, `2k ≤ ⌊a⌋`, `1 ≤ q < n / (n - 2k)`, and
`(n + b) / q = n - 2k + a`, the power-weighted Stein--Weiss inequality for `I_{2k}` holds for
`f ∈ C^∞_c(ℝ^n, E)` if and only if `PolyharmonicMomentCond k ⌊a⌋ f` holds. -/
theorem newSW_even {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : (2 * k : ℝ) < n) {a q b : ℝ}
    (ha : 0 < a) (ha_int : ∀ j : ℕ, a ≠ (j : ℝ)) (hk_floor : 2 * k ≤ Nat.floor a)
    (hq1 : 1 ≤ q) (hq_lt : q < n / (n - (2 * k : ℝ)))
    (hscaling : (n + b) / q = n - (2 * k : ℝ) + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      PolyharmonicMomentCond k (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n (2 * k) f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖)) ∧
    (∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n (2 * k) f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) →
      PolyharmonicMomentCond k (Nat.floor a) f) := by
  refine ⟨suff_prop hn hk hkn ha ha_int hk_floor hq1 hq_lt hscaling, fun {f} hf hSW ↦ ?_⟩
  have hnec := (necessity_mean_0_even hn hk rfl hkn ha hq1 hscaling hf hSW).1
  rwa [nat_ceil_sub_one_eq_floor_of_not_natCast ha ha_int] at hnec

/-- Per-function equivalence form of the even-exponent power-weighted $L^1$ Stein--Weiss
characterization for any `f ∈ C^∞_c(ℝ^n, E)`. -/
theorem newSW_even_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : (2 * k : ℝ) < n) {a q b : ℝ}
    (ha : 0 < a) (ha_int : ∀ j : ℕ, a ≠ (j : ℝ)) (hk_floor : 2 * k ≤ Nat.floor a)
    (hq1 : 1 ≤ q) (hq_lt : q < n / (n - (2 * k : ℝ)))
    (hscaling : (n + b) / q = n - (2 * k : ℝ) + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) :
    (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n (2 * k) f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) ↔
      PolyharmonicMomentCond k (Nat.floor a) f := by
  obtain ⟨⟨C, hC0, hsuff⟩, hnec⟩ :=
    newSW_even hn hk hkn ha ha_int hk_floor hq1 hq_lt hscaling (E := E)
  refine ⟨hnec hf, fun hmom ↦ ⟨C, hC0.le, ?_⟩⟩
  rw [← ENNReal.ofReal_mul hC0.le]
  exact hsuff hf hmom

/-- Scalar (`E = ℝ`) specialization of `newSW_even`. -/
theorem newSW_even_scalar {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : (2 * k : ℝ) < n)
    {a q b : ℝ} (ha : 0 < a) (ha_int : ∀ j : ℕ, a ≠ (j : ℝ)) (hk_floor : 2 * k ≤ Nat.floor a)
    (hq1 : 1 ≤ q) (hq_lt : q < n / (n - (2 * k : ℝ)))
    (hscaling : (n + b) / q = n - (2 * k : ℝ) + a) :
    (∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, IsSmoothCompactSupp f →
      PolyharmonicMomentCond k (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n (2 * k) f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖)) ∧
    (∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, IsSmoothCompactSupp f →
      (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n (2 * k) f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) →
      PolyharmonicMomentCond k (Nat.floor a) f) :=
  newSW_even hn hk hkn ha ha_int hk_floor hq1 hq_lt hscaling

/-- Real-exponent form of `newSW_even` parameterized by `λ` satisfying
`∃ k ≥ 1, λ = 2k` and `λ ≤ ⌊a⌋`, with polyharmonic order `Nat.floor (lam / 2) = k`. -/
theorem newSW_even_of_even_int {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ}
    (hlam_even : ∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ)) (hlam : lam < n)
    (ha : 0 < a) (ha_int : ∀ j : ℕ, a ≠ (j : ℝ)) (hlam_floor : lam ≤ (Nat.floor a : ℝ))
    (hq1 : 1 ≤ q) (hq_lt : q < n / (n - lam)) (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      PolyharmonicMomentCond (Nat.floor (lam / 2)) (Nat.floor a) f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal (C * ∫ x, ‖x‖ ^ a * ‖f x‖)) ∧
    (∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      (∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖x‖ ^ a * ‖f x‖)) →
      PolyharmonicMomentCond (Nat.floor (lam / 2)) (Nat.floor a) f) := by
  rcases hlam_even with ⟨k, hk, rfl⟩
  have hk_floor : 2 * k ≤ Nat.floor a := by exact_mod_cast hlam_floor
  have hhalf : Nat.floor ((2 * (k : ℝ)) / 2) = k := by simp
  rw [hhalf]
  exact newSW_even hn hk hlam ha ha_int hk_floor hq1 hq_lt hscaling

end MainTheorems

/-! ### Section 2: Concrete Intended-Domain Non-Vacuity and Separation Witnesses on `ℝ³` -/

section Witnesses

/-- Standard radial smooth bump function on `ℝ³` equal to `1` on `closedBall 0 1` and supported in
`ball 0 2`. -/
noncomputable def bumpFinThree : EuclideanSpace ℝ (Fin 3) → ℝ :=
  ({ rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two } :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)))

/-- `bumpFinThree` is smooth and compactly supported on `ℝ³`. -/
theorem isSmoothCompactSupp_bumpFinThree : IsSmoothCompactSupp bumpFinThree := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : bumpFinThree = b := rfl
  rw [hb]
  exact ⟨b.contDiff, b.hasCompactSupport⟩

/-- The integral of `bumpFinThree` over `ℝ³` is strictly positive. -/
theorem zero_lt_integral_bumpFinThree :
    0 < ∫ x : EuclideanSpace ℝ (Fin 3), bumpFinThree x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : bumpFinThree = b := rfl
  rw [hb]
  refine b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    b.hasCompactSupport (fun _ ↦ b.nonneg) (x := 0) ?_
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.closedBall 0 b.rIn := by simp [b]
  rw [b.one_of_mem_closedBall h0]
  norm_num

/-- The Laplacian `Δ bumpFinThree` on `ℝ³`, serving as a polyharmonic-moment witness separating
`PolyharmonicMomentCond` from `VanishingMomentCond`. -/
noncomputable def laplacianBumpFinThree : EuclideanSpace ℝ (Fin 3) → ℝ :=
  Laplacian.laplacian bumpFinThree

/-- `laplacianBumpFinThree` is smooth and compactly supported on `ℝ³`. -/
theorem isSmoothCompactSupp_laplacianBumpFinThree :
    IsSmoothCompactSupp laplacianBumpFinThree :=
  ⟨isSmoothCompactSupp_bumpFinThree.contDiff.laplacian (by simp),
   isSmoothCompactSupp_bumpFinThree.hasCompactSupport.laplacian⟩

/-- Integration by parts for `Δ` against polynomial evaluations on `ℝ³`:
`∫ x, eval x p * Δ φ x = ∫ x, φ x * eval x (MvPolynomial.laplacian p)` for `φ ∈ C^∞_c(ℝ³)`. -/
theorem integral_eval_mul_laplacian_eq_of_isSmoothCompactSupp (p : MvPolynomial (Fin 3) ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : IsSmoothCompactSupp φ) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        MvPolynomial.eval (fun i ↦ x i) p * Laplacian.laplacian φ x =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        φ x * MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.laplacian p) := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ MvPolynomial.eval (fun i ↦ x i) p
  have hu_cd : ContDiff ℝ ∞ u := by
    dsimp only [u]
    induction p using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add q r hq hr => simpa [map_add] using hq.add hr
    | mul_X q i hq => simpa [map_mul] using hq.mul (EuclideanSpace.proj i).contDiff
  have hu_weak :
      TauCeti.HasWeakFDerivOn volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) u
        (fun x ↦ innerSL ℝ (∇ u x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hu_cd.of_le (by simp)).contDiffOn
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ ∑ i, fderiv ℝ u x (b i) • b i
  have hg_eq : ∇ u = g := by
    funext x
    calc ∇ u x
        = ∑ i, ⟪b i, ∇ u x⟫_ℝ • b i := (b.sum_repr' (∇ u x)).symm
      _ = ∑ i, fderiv ℝ u x (b i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm, ← toDual_gradient, toDual_apply_apply]
  have hf_cd : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu_cd.fderiv_right (m := 1) (by simp)
  have hg_cd : ContDiff ℝ 1 g :=
    ContDiff.sum fun i _ ↦ (hf_cd.clm_apply contDiff_const).smul contDiff_const
  have hg_weak :
      TauCeti.HasWeakFDerivOn volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (∇ u)
        (fderiv ℝ g) := by
    rw [hg_eq]
    exact TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hg_cd.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn (by simp))
      fun x _ ↦ (hg_cd.differentiable one_ne_zero) x
  have hibp := hu_weak.integral_laplacian_smul_eq_integral_smul_trace hg_weak hφ.toTestFunction
  have htrace : ∀ x : EuclideanSpace ℝ (Fin 3),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ g x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.laplacian p) := by
    intro x
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    have hfd_g : fderiv ℝ g x =
        ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x).smulRight (b j) := by
      have hterm_diff : ∀ j ∈ Finset.univ,
          DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b j) • b j) x := fun j _ ↦
        ((hf_cd.differentiable one_ne_zero x).clm_apply
          (differentiableAt_const (b j))).smul_const (b j)
      have hsum_fd := fderiv_fun_sum hterm_diff
      convert hsum_fd using 2 with j _
      exact (fderiv_smul_const ((hf_cd.differentiable one_ne_zero x).clm_apply
        (differentiableAt_const (b j))) (b j)).symm
    have hsum_diag : ∑ i, Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ g x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) i =
        ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      change b.toBasis.repr (fderiv ℝ g x (b i)) i = _
      rw [hfd_g, sum_apply]
      simp [ContinuousLinearMap.smulRight_apply]
    rw [hsum_diag, ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hf_cd.differentiable one_ne_zero) x)]
    have heval := eval_laplacian_iterate 1 p x
    simpa [InnerProductSpace.iteratedLaplacian_one] using heval
  simpa [u, smul_eq_mul, mul_comm, htrace] using hibp

/-- `laplacianBumpFinThree` satisfies `PolyharmonicMomentCond 1 2`. -/
theorem witness_newSW_even_polyharmonicMomentCond :
    PolyharmonicMomentCond 1 2 laplacianBumpFinThree := by
  intro ℓ _ h _ hlap
  have hlap1 : MvPolynomial.laplacian h = 0 := by simpa using hlap
  calc ∫ x : EuclideanSpace ℝ (Fin 3),
        (MvPolynomial.eval (fun i ↦ x i) h) • laplacianBumpFinThree x
      = ∫ x : EuclideanSpace ℝ (Fin 3),
          MvPolynomial.eval (fun i ↦ x i) h * Laplacian.laplacian bumpFinThree x := by
          simp [laplacianBumpFinThree]
    _ = ∫ x : EuclideanSpace ℝ (Fin 3),
          bumpFinThree x * MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.laplacian h) :=
          integral_eval_mul_laplacian_eq_of_isSmoothCompactSupp h isSmoothCompactSupp_bumpFinThree
    _ = 0 := by simp [hlap1]

/-- Non-vacuity witness for `newSW_even`: for `(n = 3, k = 1, lam = 2, a = 5 / 2, q = 2, b = 4)`,
`laplacianBumpFinThree` satisfies the weighted Stein--Weiss inequality for `I_2`. -/
theorem witness_newSW_even_satisfies_SW :
    ∃ C ≥ 0, powerWeightedLpNorm 2 4 (rieszPotentialReal 3 2 laplacianBumpFinThree) Set.univ ≤
      ENNReal.ofReal C *
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ (5 / 2 : ℝ) *
          ‖laplacianBumpFinThree x‖) := by
  have hn : 2 ≤ 3 := by omega
  have hk : 1 ≤ 1 := le_rfl
  have hkn : (2 * (1 : ℕ) : ℝ) < (3 : ℕ) := by norm_num
  have ha : (0 : ℝ) < 5 / 2 := by norm_num
  have ha_int : ∀ j : ℕ, (5 / 2 : ℝ) ≠ (j : ℝ) := fun j heq ↦ by
    have hnat : 5 = 2 * j := by exact_mod_cast (by linarith : (5 : ℝ) = 2 * (j : ℝ))
    omega
  have hfloor : Nat.floor (5 / 2 : ℝ) = 2 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hk_floor : 2 * 1 ≤ Nat.floor (5 / 2 : ℝ) := by omega
  have hq1 : (1 : ℝ) ≤ 2 := by norm_num
  have hq_lt : (2 : ℝ) < (3 : ℕ) / ((3 : ℕ) - (2 * (1 : ℕ) : ℝ)) := by norm_num
  have hscaling : ((3 : ℕ) + (4 : ℝ)) / 2 = (3 : ℕ) - (2 * (1 : ℕ) : ℝ) + 5 / 2 := by norm_num
  have hiff := newSW_even_iff hn hk hkn ha ha_int hk_floor hq1 hq_lt hscaling
    isSmoothCompactSupp_laplacianBumpFinThree
  rw [hfloor] at hiff
  simpa using hiff.mpr witness_newSW_even_polyharmonicMomentCond

/-- Separation witness: `laplacianBumpFinThree` does not satisfy `VanishingMomentCond 2`, because
its quadratic radial moment `∫ ‖x‖^2 Δ bumpFinThree` equals `6 ∫ bumpFinThree > 0`. -/
theorem witness_newSW_even_not_vanishingMomentCond :
    ¬ VanishingMomentCond 2 laplacianBumpFinThree := by
  intro hvan
  have hcoord : ∀ i : Fin 3,
      ∫ x : EuclideanSpace ℝ (Fin 3), x i ^ 2 * laplacianBumpFinThree x = 0 := by
    intro i
    let γ : Fin 3 →₀ ℕ := Finsupp.single i 2
    have hγ : ∑ j : Fin 3, γ j ≤ 2 := by simp [γ]
    have hmom := hvan γ hγ
    rw [momentPos_def] at hmom
    have hprod : ∀ x : EuclideanSpace ℝ (Fin 3),
        (∏ j : Fin 3, x j ^ γ j) • laplacianBumpFinThree x =
          x i ^ 2 * laplacianBumpFinThree x := fun x ↦ by
      rw [smul_eq_mul, Finset.prod_eq_single i
        (fun j _ hj ↦ by simp [γ, Finsupp.single_eq_of_ne hj])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp [γ]
    simp_rw [hprod] at hmom
    exact hmom
  have hint_i : ∀ i : Fin 3,
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i ^ 2 * laplacianBumpFinThree x)
        volume := fun i ↦ by
    have h0 := isSmoothCompactSupp_laplacianBumpFinThree.integrable_eval_smul (MvPolynomial.X i ^ 2)
    refine h0.congr (ae_of_all _ fun x ↦ ?_)
    simp [MvPolynomial.eval_pow, MvPolynomial.eval_X]
  have hsum_zero :
      ∫ x : EuclideanSpace ℝ (Fin 3),
          MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.normSq (Fin 3) ℝ) *
            laplacianBumpFinThree x = 0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.normSq (Fin 3) ℝ) *
          laplacianBumpFinThree x) =
        fun x ↦ ∑ i : Fin 3, x i ^ 2 * laplacianBumpFinThree x := by
      ext x
      rw [MvPolynomial.eval_normSq, Finset.sum_mul]
    rw [heq, integral_finsetSum _ fun i _ ↦ hint_i i]
    exact Finset.sum_eq_zero fun i _ ↦ hcoord i
  have hibp := integral_eval_mul_laplacian_eq_of_isSmoothCompactSupp
    (MvPolynomial.normSq (Fin 3) ℝ) isSmoothCompactSupp_bumpFinThree
  change ∫ x : EuclideanSpace ℝ (Fin 3),
      MvPolynomial.eval (fun i ↦ x i) (MvPolynomial.normSq (Fin 3) ℝ) *
        laplacianBumpFinThree x =
    ∫ x : EuclideanSpace ℝ (Fin 3),
      bumpFinThree x * MvPolynomial.eval (fun i ↦ x i)
        (MvPolynomial.laplacian (MvPolynomial.normSq (Fin 3) ℝ)) at hibp
  have heval_lap : ∀ x : EuclideanSpace ℝ (Fin 3),
      MvPolynomial.eval (fun i ↦ x i)
        (MvPolynomial.laplacian (MvPolynomial.normSq (Fin 3) ℝ)) = 6 := fun x ↦ by
    rw [MvPolynomial.laplacian_normSq, Fintype.card_fin]
    simp only [map_mul, map_ofNat]
    norm_num
  have hpos :
      0 < ∫ x : EuclideanSpace ℝ (Fin 3),
        bumpFinThree x * MvPolynomial.eval (fun i ↦ x i)
          (MvPolynomial.laplacian (MvPolynomial.normSq (Fin 3) ℝ)) := by
    simp_rw [heval_lap, integral_mul_const]
    exact mul_pos zero_lt_integral_bumpFinThree (by norm_num)
  linarith

/-- Non-even exponent failure witness via `newSW`: for `(n = 3, lam = 3 / 2, a = 5 / 2, q = 3 / 2,
b = 3)`, `laplacianBumpFinThree` fails the weighted Stein--Weiss inequality for `I_{3 / 2}`. -/
theorem witness_newSW_generic_fails_for_non_even :
    ¬ ∃ C ≥ 0, powerWeightedLpNorm (3 / 2) 3
        (rieszPotentialReal 3 (3 / 2) laplacianBumpFinThree) Set.univ ≤
      ENNReal.ofReal C *
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ (5 / 2 : ℝ) *
          ‖laplacianBumpFinThree x‖) := by
  intro hSW
  have hn : 2 ≤ 3 := by omega
  have hlam0 : (0 : ℝ) < 3 / 2 := by norm_num
  have hlam : (3 / 2 : ℝ) < (3 : ℕ) := by norm_num
  have ha : (0 : ℝ) < 5 / 2 := by norm_num
  have ha_int : ∀ k : ℕ, (5 / 2 : ℝ) ≠ (k : ℝ) := fun k heq ↦ by
    have hnat : 5 = 2 * k := by exact_mod_cast (by linarith : (5 : ℝ) = 2 * (k : ℝ))
    omega
  have hq1 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hq_lt : (3 / 2 : ℝ) < (3 : ℕ) / ((3 : ℕ) - (3 / 2 : ℝ)) := by norm_num
  have hscaling : ((3 : ℕ) + (3 : ℝ)) / (3 / 2) = (3 : ℕ) - (3 / 2 : ℝ) + 5 / 2 := by norm_num
  have hcase : (¬ ∃ k : ℕ, 1 ≤ k ∧ (3 / 2 : ℝ) = 2 * (k : ℝ)) ∨
      (Nat.floor (5 / 2 : ℝ) : ℝ) < 3 / 2 := by
    left
    rintro ⟨k, _, hk⟩
    have hnat : 3 = 4 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 4 * (k : ℝ))
    omega
  have hvan :=
    (newSW_scalar hn hlam0 hlam ha ha_int hq1 hq_lt hscaling hcase).2
      isSmoothCompactSupp_laplacianBumpFinThree hSW
  have hfloor : Nat.floor (5 / 2 : ℝ) = 2 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  rw [hfloor] at hvan
  exact witness_newSW_even_not_vanishingMomentCond hvan

end Witnesses

end Papers.arxiv_2610_11048
