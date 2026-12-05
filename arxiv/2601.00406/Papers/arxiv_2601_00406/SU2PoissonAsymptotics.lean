module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00406.QuadStationaryPhase
public import Papers.arxiv_2601_00406.SU2FiniteLevel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Poisson Summation and Stationary-Phase Asymptotics for $SU(2)_k$ (Section 2.2.2)

Formalization under standard Lean axioms of Eqs. (2.24)–(2.25) of Sain and Dwivedi
(`arXiv:2601.00406v1`):

* Exact Poisson-summation identities `su2L0_eq_tsum_su2Is` and `su2Lk_eq_tsum_su2Js` rewriting
  `su2L0 k n` and `su2Lk k n` as `tsum`s over `s : ℤ` of the oscillatory integrals `su2Is` and
  `su2Js`.
* Uniform `O(K⁻²)` two-IBP tail bounds `norm_tsum_su2Is_sub_sum_le` and
  `norm_tsum_su2Js_sub_sum_le` outside the stationary ranges `0 ≤ s ≤ n / 2` and
  `1 ≤ s ≤ (n + 1) / 2`.
* Boundary (`K^{-3/2}`) and interior (`K^{-1/2}`) stationary-phase limits for individual `su2Is`
  and `su2Js` terms.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open Complex Filter intervalIntegral MeasureTheory Set
open scoped Real Topology

/-! ### 1. Oscillatory Integrals $I_s, J_s$ and Exact Poisson Summation -/

/-- Oscillatory integral $I_s(K) = \int_0^1 \sin^2(\pi x) e^{i K (n\pi x^2/2 - 2\pi s x)}\,dx$
from Eqs. (2.24)–(2.25). -/
def su2Is (n : ℕ) (s : ℤ) (K : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (K : ℂ) *
        (((n : ℝ) * Real.pi / 2 * x ^ 2 - 2 * Real.pi * (s : ℝ) * x : ℝ) : ℂ))

/-- Definitional unfolding of `su2Is`. -/
theorem su2Is_def (n : ℕ) (s : ℤ) (K : ℝ) :
    su2Is n s K =
      ∫ x in (0 : ℝ)..1,
        ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K : ℂ) *
            (((n : ℝ) * Real.pi / 2 * x ^ 2 - 2 * Real.pi * (s : ℝ) * x : ℝ) : ℂ)) := by
  rfl

/-- Oscillatory integral $J_s(K) = \int_0^1 \sin^2(\pi x) e^{i K (n\pi x^2/2 + \pi x - 2\pi s x)}
\,dx$ from Eqs. (2.24)–(2.25). -/
def su2Js (n : ℕ) (s : ℤ) (K : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (K : ℂ) *
        (((n : ℝ) * Real.pi / 2 * x ^ 2 + Real.pi * x - 2 * Real.pi * (s : ℝ) * x : ℝ) : ℂ))

/-- Definitional unfolding of `su2Js`. -/
theorem su2Js_def (n : ℕ) (s : ℤ) (K : ℝ) :
    su2Js n s K =
      ∫ x in (0 : ℝ)..1,
        ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (K : ℂ) *
            (((n : ℝ) * Real.pi / 2 * x ^ 2 + Real.pi * x -
              2 * Real.pi * (s : ℝ) * x : ℝ) : ℂ)) := by
  rfl

private lemma su2Is_hasSum (k n : ℕ) :
    HasSum (fun s : ℤ ↦ su2Is n s ((k + 2 : ℕ) : ℝ))
      (((k + 2 : ℕ) : ℂ)⁻¹ * ∑ b ∈ Finset.Ico 1 (k + 2),
        ((Real.sin (Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 /
            (2 * ((k + 2 : ℕ) : ℂ)))) := by
  let φ₀ : ℝ → ℝ := fun x ↦ (n : ℝ) * Real.pi / 2 * x ^ 2
  have hφ₀ : ContDiffOn ℝ 2 φ₀ (Icc 0 1) :=
    ((contDiff_const.mul (contDiff_id.pow 2))).contDiffOn
  have hraw := (poisson_sum_sinSq_exp_hasSum hφ₀ (by omega : 1 ≤ k + 2)).mul_left
    ((k + 2 : ℕ) : ℂ)⁻¹
  have hKC : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq :
      ∑ b ∈ Finset.Ico 1 (k + 2),
        ((Real.sin (Real.pi * ((b : ℝ) / ((k + 2 : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ) *
          Complex.exp (I * ((k + 2 : ℕ) : ℂ) * (φ₀ ((b : ℝ) / ((k + 2 : ℕ) : ℝ)) : ℂ)) =
      ∑ b ∈ Finset.Ico 1 (k + 2),
        ((Real.sin (Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 / (2 * ((k + 2 : ℕ) : ℂ))) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    · congr 1; ring
    · simp only [φ₀]; push_cast; field_simp [hKC]
  rw [hsum_eq] at hraw
  refine hraw.congr_fun fun s ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hKC, one_mul, su2Is_def]
  refine integral_congr fun x _ ↦ ?_
  rw [mul_assoc _ (cexp _), ← Complex.exp_add]
  congr 2; simp only [φ₀]; push_cast; ring

private lemma su2Js_hasSum (k n : ℕ) :
    HasSum (fun s : ℤ ↦ su2Js n s ((k + 2 : ℕ) : ℝ))
      (((k + 2 : ℕ) : ℂ)⁻¹ * ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b *
        ((Real.sin (Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 /
            (2 * ((k + 2 : ℕ) : ℂ)))) := by
  let φ₁ : ℝ → ℝ := fun x ↦ (n : ℝ) * Real.pi / 2 * x ^ 2 + Real.pi * x
  have hφ₁ : ContDiffOn ℝ 2 φ₁ (Icc 0 1) :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).contDiffOn
  have hraw := (poisson_sum_sinSq_exp_hasSum hφ₁ (by omega : 1 ≤ k + 2)).mul_left
    ((k + 2 : ℕ) : ℂ)⁻¹
  have hKC : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Complex.exp (Real.pi * Complex.I) = -1 := by
    rw [show (Real.pi : ℂ) * I = ((Real.pi : ℝ) : ℂ) * I from rfl, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]; simp
  have hsum_eq :
      ∑ b ∈ Finset.Ico 1 (k + 2),
        ((Real.sin (Real.pi * ((b : ℝ) / ((k + 2 : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ) *
          Complex.exp (I * ((k + 2 : ℕ) : ℂ) * (φ₁ ((b : ℝ) / ((k + 2 : ℕ) : ℝ)) : ℂ)) =
      ∑ b ∈ Finset.Ico 1 (k + 2), (-1 : ℂ) ^ b *
        ((Real.sin (Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (I * Real.pi * (n : ℂ) * (b : ℂ) ^ 2 / (2 * ((k + 2 : ℕ) : ℂ))) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hexp : Complex.exp (I * ((k + 2 : ℕ) : ℂ) * (φ₁ ((b : ℝ) / ((k + 2 : ℕ) : ℝ)) : ℂ)) =
        (-1 : ℂ) ^ b * Complex.exp (I * (Real.pi : ℂ) * (n : ℂ) * (b : ℂ) ^ 2 /
          (2 * ((k + 2 : ℕ) : ℂ))) := by
      have harg : I * ((k + 2 : ℕ) : ℂ) * (φ₁ ((b : ℝ) / ((k + 2 : ℕ) : ℝ)) : ℂ) =
          (b : ℕ) * (Real.pi * I) +
            I * (Real.pi : ℂ) * (n : ℂ) * (b : ℂ) ^ 2 / (2 * ((k + 2 : ℕ) : ℂ)) := by
        simp only [φ₁]; push_cast at hKC ⊢; field_simp [hKC]; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, hpi]
    rw [hexp, show Real.pi * ((b : ℝ) / ((k + 2 : ℕ) : ℝ)) =
      Real.pi * (b : ℝ) / ((k + 2 : ℕ) : ℝ) by ring]; ring
  rw [hsum_eq] at hraw
  refine hraw.congr_fun fun s ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hKC, one_mul, su2Js_def]
  refine integral_congr fun x _ ↦ ?_
  rw [mul_assoc _ (cexp _), ← Complex.exp_add]
  congr 2; simp only [φ₁]; push_cast; ring

/-- Summability of `su2Is n · (k + 2)` over `ℤ`. -/
theorem summable_su2Is_nat (k n : ℕ) :
    Summable (fun s : ℤ ↦ su2Is n s ((k + 2 : ℕ) : ℝ)) :=
  (su2Is_hasSum k n).summable

/-- Summability of `su2Js n · (k + 2)` over `ℤ`. -/
theorem summable_su2Js_nat (k n : ℕ) :
    Summable (fun s : ℤ ↦ su2Js n s ((k + 2 : ℕ) : ℝ)) :=
  (su2Js_hasSum k n).summable

/-- Exact Poisson-summation representation (Eq. (2.24)) of `su2L0 k n` for all `k, n : ℕ`. -/
theorem su2L0_eq_tsum_su2Is (k n : ℕ) :
    su2L0 k n =
      2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4) *
        ∑' s : ℤ, su2Is n s ((k + 2 : ℕ) : ℝ) := by
  rw [(su2Is_hasSum k n).tsum_eq, su2L0_eq_sum_Ico]
  ring

/-- Exact Poisson-summation representation (Eq. (2.24)) of `su2Lk k n` for all `k, n : ℕ`. -/
theorem su2Lk_eq_tsum_su2Js (k n : ℕ) :
    su2Lk k n =
      -(2 * Complex.exp (-Complex.I * Real.pi * (n : ℂ) / 4)) *
        ∑' s : ℤ, su2Js n s ((k + 2 : ℕ) : ℝ) := by
  rw [(su2Js_hasSum k n).tsum_eq, su2Lk_eq_sum_Ico]
  ring

/-! ### 2. Smoothness & Boundary Derivatives of $\sin^2(\pi x)$ and Uniform `O(K⁻²)` Tails -/

private noncomputable def sinSqPi (x : ℝ) : ℂ :=
  ((Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ)

private lemma contDiffOn_sinSqPi : ContDiffOn ℝ 3 sinSqPi (Icc 0 1) :=
  (Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)).contDiffOn

private lemma sinSqPi_zero : sinSqPi 0 = 0 := by simp [sinSqPi]
private lemma sinSqPi_one : sinSqPi 1 = 0 := by simp [sinSqPi]

private lemma hasDerivAt_sinSqPi (x : ℝ) :
    HasDerivAt sinSqPi (((Real.pi * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ 2)
      (2 * Real.sin (Real.pi * x) ^ (2 - 1) * (Real.cos (Real.pi * x) * (Real.pi * 1))) x :=
    (((hasDerivAt_id x).const_mul Real.pi).sin.pow 2)
  have h2 : 2 * Real.sin (Real.pi * x) ^ (2 - 1) * (Real.cos (Real.pi * x) * (Real.pi * 1)) =
      Real.pi * Real.sin (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
    simp; ring
  exact (h1.congr_deriv h2).ofReal_comp

private lemma derivWithin_sinSqPi {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin sinSqPi (Icc 0 1) x = ((Real.pi * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) :=
  (hasDerivAt_sinSqPi x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma derivWithin_sinSqPi_zero : derivWithin sinSqPi (Icc 0 1) 0 = 0 := by
  rw [derivWithin_sinSqPi (left_mem_Icc.mpr zero_le_one)]; simp

private lemma derivWithin_sinSqPi_one : derivWithin sinSqPi (Icc 0 1) 1 = 0 := by
  rw [derivWithin_sinSqPi (right_mem_Icc.mpr zero_le_one)]; simp

private lemma derivWithin_derivWithin_sinSqPi {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (derivWithin sinSqPi (Icc 0 1)) (Icc 0 1) x =
      ((2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun t : ℝ ↦ ((Real.pi * Real.sin (2 * Real.pi * t) : ℝ) : ℂ))
      (((2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * Real.sin (2 * Real.pi * t))
        (Real.pi * (Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1))) x :=
      ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).const_mul Real.pi)
    exact (h1.congr_deriv (by ring)).ofReal_comp
  exact (hd.hasDerivWithinAt.congr (fun t ht ↦ derivWithin_sinSqPi ht)
    (derivWithin_sinSqPi hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma summable_and_norm_tsum_sub_sum_le {S : Finset ℤ} {g : ℤ → ℂ} {b : ℤ → ℝ}
    (hb_nn : ∀ s, 0 ≤ b s) (hb_sum : Summable b) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ s ∉ S, ‖g s‖ ≤ M * b s) :
    Summable g ∧ ‖(∑' s : ℤ, g s) - ∑ s ∈ S, g s‖ ≤ M * ∑' s : ℤ, b s := by
  let maj : ℤ → ℝ := fun s ↦ if s ∈ S then ‖g s‖ else M * b s
  have hmaj_sum : Summable maj := by
    have hdiff : Summable (fun s ↦ M * b s + (if s ∈ S then ‖g s‖ else 0)) :=
      (hb_sum.mul_left M).add
        (summable_of_ne_finset_zero fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs)
    refine hdiff.of_nonneg_of_le (fun s ↦ by
      have _ := hb_nn s; dsimp [maj]; split_ifs <;> positivity) (fun s ↦ ?_)
    dsimp [maj]; split_ifs with hs
    · exact le_add_of_nonneg_left (mul_nonneg hM (hb_nn s))
    · exact le_add_of_nonneg_right le_rfl
  have hg_sum : Summable g := hmaj_sum.of_norm_bounded fun s ↦ by
    dsimp [maj]; split_ifs with hs
    · exact le_rfl
    · exact hbd s hs
  let tail : ℤ → ℂ := fun s ↦ if s ∈ S then 0 else g s
  have htail_sum : Summable tail := (hb_sum.mul_left M).of_norm_bounded fun s ↦ by
    dsimp [tail]; split_ifs with hs
    · rw [norm_zero]; exact mul_nonneg hM (hb_nn s)
    · exact hbd s hs
  have head_sum : Summable fun s : ℤ ↦ if s ∈ S then g s else 0 :=
    summable_of_ne_finset_zero fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs
  have hsplit : (∑' s : ℤ, g s) = (∑ s ∈ S, g s) + ∑' s : ℤ, tail s := by
    have htsum : (∑' s : ℤ, g s) = ∑' s : ℤ, ((if s ∈ S then g s else 0) + tail s) := by
      congr 1; exact funext fun s ↦ by dsimp [tail]; split_ifs <;> simp
    have hhead_val : (∑' s : ℤ, if s ∈ S then g s else 0) = ∑ s ∈ S, g s := by
      rw [tsum_eq_sum (s := S) (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs)]
      exact Finset.sum_congr rfl fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
    rw [htsum, head_sum.tsum_add htail_sum, hhead_val]
  refine ⟨hg_sum, ?_⟩
  rw [hsplit, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm htail_sum.norm).trans ?_
  rw [← tsum_mul_left]
  exact htail_sum.norm.tsum_le_tsum (fun s ↦ by
    dsimp [tail]; split_ifs with hs
    · rw [norm_zero]; exact mul_nonneg hM (hb_nn s)
    · exact hbd s hs) (hb_sum.mul_left M)

private lemma summable_one_div_sub_sq (a : ℤ) :
    Summable fun s : ℤ ↦ 1 / ((s - a : ℤ) : ℝ) ^ 2 := by
  have h := ((Equiv.subRight a).summable_iff).mpr (Real.summable_one_div_int_pow.mpr one_lt_two)
  exact h.congr fun s ↦ by
    simp only [Function.comp_def, Equiv.subRight_apply, one_div]

/-- **Two-IBP tail bound for $I_s$**: outside $0 \le s \le \lfloor n/2 \rfloor$, `su2Is` is
summable and its tail norm is bounded by `C / K^2` uniformly for all `0 < K`. -/
theorem norm_tsum_su2Is_sub_sum_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
      Summable (fun s : ℤ ↦ su2Is n s K) ∧
      ‖(∑' s : ℤ, su2Is n s K) - ∑ s ∈ Finset.Icc (0 : ℤ) (n / 2 : ℕ), su2Is n s K‖ ≤
        C / K ^ 2 := by
  obtain ⟨C₀, hC₀, hibp⟩ := nonstationary_ibp_two_norm_le (ω := (n : ℝ) * Real.pi)
    (contDiffOn_sinSqPi.of_le (by norm_num)) sinSqPi_zero sinSqPi_one
    derivWithin_sinSqPi_zero derivWithin_sinSqPi_one
  let m : ℤ := (n / 2 : ℕ)
  let S : Finset ℤ := Finset.Icc (0 : ℤ) (n / 2 : ℕ)
  let b : ℤ → ℝ := fun s ↦ 1 / (s : ℝ) ^ 2 + 1 / ((s - m : ℤ) : ℝ) ^ 2
  have hb_nn (s : ℤ) : 0 ≤ b s := by dsimp [b]; positivity
  have hb_sum : Summable b :=
    ((summable_one_div_sub_sq 0).congr fun s ↦ by simp).add (summable_one_div_sub_sq m)
  refine ⟨C₀ * ∑' s : ℤ, b s, mul_nonneg hC₀ (tsum_nonneg hb_nn), fun K hK ↦ ?_⟩
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hbd (s : ℤ) (hs : s ∉ S) : ‖su2Is n s K‖ ≤ (C₀ / K ^ 2) * b s := by
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hs
    have hsu2 : ‖su2Is n s K‖ = ‖∫ x in (0 : ℝ)..1, sinSqPi x *
        cexp (I * (K : ℂ) * ((((n : ℝ) * Real.pi) / 2 * x ^ 2 -
          (2 * Real.pi * (s : ℝ)) * x : ℝ) : ℂ))‖ := by
      congr 2
    rcases hs with hs0 | hsm
    · let Δ : ℝ := Real.pi * (-s : ℝ)
      have hs1 : (1 : ℝ) ≤ (-s : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -s)
      have hΔ1 : 1 ≤ Δ := one_le_mul_of_one_le_of_one_le hpi1 hs1
      have hlb : ∀ x ∈ Icc (0 : ℝ) 1, Δ ≤ |(n : ℝ) * Real.pi * x - 2 * Real.pi * (s : ℝ)| := by
        intro x hx
        have hpos : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx.1
        have harg : (n : ℝ) * Real.pi * x - 2 * Real.pi * (s : ℝ) =
            Real.pi * ((n : ℝ) * x + 2 * (-s : ℝ)) := by ring
        rw [harg, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      rw [hsu2]
      refine (hibp hΔ1 hK hlb).trans ?_
      have hΔ_sq : (s : ℝ) ^ 2 ≤ Δ ^ 2 := by
        have hle : (-s : ℝ) ≤ Δ := le_mul_of_one_le_left (by linarith) hpi1
        rw [← neg_sq (s : ℝ)]; nlinarith
      have hpos_s : 0 < (s : ℝ) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have hle_b : 1 / (s : ℝ) ^ 2 ≤ b s := by
        dsimp [b]; linarith [div_nonneg zero_le_one (sq_nonneg ((s - m : ℤ) : ℝ))]
      calc C₀ / (K ^ 2 * Δ ^ 2) = (C₀ / K ^ 2) * (1 / Δ ^ 2) := by ring
        _ ≤ (C₀ / K ^ 2) * (1 / (s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos_s hΔ_sq) (by positivity)
        _ ≤ (C₀ / K ^ 2) * b s := mul_le_mul_of_nonneg_left hle_b (by positivity)
    · let Δ : ℝ := Real.pi * ((s - m : ℤ) : ℝ)
      have hs1 : (1 : ℝ) ≤ ((s - m : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ s - m)
      have hΔ1 : 1 ≤ Δ := one_le_mul_of_one_le_of_one_le hpi1 hs1
      have h2sn : ((s - m : ℤ) : ℝ) ≤ 2 * (s : ℝ) - (n : ℝ) := by
        exact_mod_cast (by dsimp [m]; omega : s - m ≤ 2 * s - (n : ℤ))
      have hlb : ∀ x ∈ Icc (0 : ℝ) 1, Δ ≤ |(n : ℝ) * Real.pi * x - 2 * Real.pi * (s : ℝ)| := by
        intro x hx
        have hnx : (n : ℝ) * x ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) hx.2
        have hnonneg : 0 ≤ 2 * (s : ℝ) - (n : ℝ) * x := by linarith
        have harg : (n : ℝ) * Real.pi * x - 2 * Real.pi * (s : ℝ) =
            -(Real.pi * (2 * (s : ℝ) - (n : ℝ) * x)) := by ring
        rw [harg, abs_neg, abs_of_nonneg (mul_nonneg Real.pi_pos.le hnonneg)]
        exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      rw [hsu2]
      refine (hibp hΔ1 hK hlb).trans ?_
      have hΔ_sq : ((s - m : ℤ) : ℝ) ^ 2 ≤ Δ ^ 2 := by
        have hle : ((s - m : ℤ) : ℝ) ≤ Δ := le_mul_of_one_le_left (by linarith) hpi1
        nlinarith
      have hpos_sm : 0 < ((s - m : ℤ) : ℝ) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have hle_b : 1 / ((s - m : ℤ) : ℝ) ^ 2 ≤ b s := by
        dsimp [b]; linarith [div_nonneg zero_le_one (sq_nonneg (s : ℝ))]
      calc C₀ / (K ^ 2 * Δ ^ 2) = (C₀ / K ^ 2) * (1 / Δ ^ 2) := by ring
        _ ≤ (C₀ / K ^ 2) * (1 / ((s - m : ℤ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos_sm hΔ_sq) (by positivity)
        _ ≤ (C₀ / K ^ 2) * b s := mul_le_mul_of_nonneg_left hle_b (by positivity)
  have hres := summable_and_norm_tsum_sub_sum_le hb_nn hb_sum (by positivity : 0 ≤ C₀ / K ^ 2) hbd
  exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-- **Two-IBP tail bound for $J_s$**: outside $1 \le s \le \lfloor (n+1)/2 \rfloor$, `su2Js` is
summable and its tail norm is bounded by `C / K^2` uniformly for all `0 < K`. -/
theorem norm_tsum_su2Js_sub_sum_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
      Summable (fun s : ℤ ↦ su2Js n s K) ∧
      ‖(∑' s : ℤ, su2Js n s K) - ∑ s ∈ Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ), su2Js n s K‖ ≤
        C / K ^ 2 := by
  obtain ⟨C₀, hC₀, hibp⟩ := nonstationary_ibp_two_norm_le (ω := (n : ℝ) * Real.pi)
    (contDiffOn_sinSqPi.of_le (by norm_num)) sinSqPi_zero sinSqPi_one
    derivWithin_sinSqPi_zero derivWithin_sinSqPi_one
  let m : ℤ := ((n + 1) / 2 : ℕ)
  let S : Finset ℤ := Finset.Icc (1 : ℤ) ((n + 1) / 2 : ℕ)
  let b : ℤ → ℝ := fun s ↦ 1 / ((s - 1 : ℤ) : ℝ) ^ 2 + 1 / ((s - m : ℤ) : ℝ) ^ 2
  have hb_nn (s : ℤ) : 0 ≤ b s := by dsimp [b]; positivity
  have hb_sum : Summable b := (summable_one_div_sub_sq 1).add (summable_one_div_sub_sq m)
  refine ⟨C₀ * ∑' s : ℤ, b s, mul_nonneg hC₀ (tsum_nonneg hb_nn), fun K hK ↦ ?_⟩
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hbd (s : ℤ) (hs : s ∉ S) : ‖su2Js n s K‖ ≤ (C₀ / K ^ 2) * b s := by
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hs
    have hsu2 : ‖su2Js n s K‖ = ‖∫ x in (0 : ℝ)..1, sinSqPi x *
        cexp (I * (K : ℂ) * ((((n : ℝ) * Real.pi) / 2 * x ^ 2 -
          ((2 * (s : ℝ) - 1) * Real.pi) * x : ℝ) : ℂ))‖ := by
      congr 2; exact integral_congr fun x _ ↦ by simp only [sinSqPi]; ring_nf
    rcases hs with hs1 | hsm
    · let Δ : ℝ := Real.pi * ((1 - s : ℤ) : ℝ)
      have hs_ge : (1 : ℝ) ≤ ((1 - s : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ 1 - s)
      have hΔ1 : 1 ≤ Δ := one_le_mul_of_one_le_of_one_le hpi1 hs_ge
      have hge1 : ((1 - s : ℤ) : ℝ) ≤ 1 - 2 * (s : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) - s ≤ 1 - 2 * s)
      have hlb : ∀ x ∈ Icc (0 : ℝ) 1,
          Δ ≤ |(n : ℝ) * Real.pi * x - (2 * (s : ℝ) - 1) * Real.pi| := by
        intro x hx
        have hpos : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx.1
        have harg : (n : ℝ) * Real.pi * x - (2 * (s : ℝ) - 1) * Real.pi =
            Real.pi * ((n : ℝ) * x + (1 - 2 * (s : ℝ))) := by ring
        rw [harg, abs_of_nonneg (mul_nonneg Real.pi_pos.le (by linarith))]
        exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      rw [hsu2]
      refine (hibp hΔ1 hK hlb).trans ?_
      have hΔ_sq : ((s - 1 : ℤ) : ℝ) ^ 2 ≤ Δ ^ 2 := by
        have hsq : ((s - 1 : ℤ) : ℝ) ^ 2 = ((1 - s : ℤ) : ℝ) ^ 2 := by push_cast; ring
        have hle : ((1 - s : ℤ) : ℝ) ≤ Δ := le_mul_of_one_le_left (by linarith) hpi1
        rw [hsq]; nlinarith
      have hpos_s1 : 0 < ((s - 1 : ℤ) : ℝ) ^ 2 := by
        have hne : ((s - 1 : ℤ) : ℝ) ≠ 0 := by
          intro h; have h1s : ((1 - s : ℤ) : ℝ) = 0 := by push_cast at h ⊢; linarith
          linarith
        exact sq_pos_of_ne_zero hne
      have hle_b : 1 / ((s - 1 : ℤ) : ℝ) ^ 2 ≤ b s := by
        dsimp [b]; linarith [div_nonneg zero_le_one (sq_nonneg ((s - m : ℤ) : ℝ))]
      calc C₀ / (K ^ 2 * Δ ^ 2) = (C₀ / K ^ 2) * (1 / Δ ^ 2) := by ring
        _ ≤ (C₀ / K ^ 2) * (1 / ((s - 1 : ℤ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos_s1 hΔ_sq) (by positivity)
        _ ≤ (C₀ / K ^ 2) * b s := mul_le_mul_of_nonneg_left hle_b (by positivity)
    · let Δ : ℝ := Real.pi * ((s - m : ℤ) : ℝ)
      have hs_ge : (1 : ℝ) ≤ ((s - m : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ s - m)
      have hΔ1 : 1 ≤ Δ := one_le_mul_of_one_le_of_one_le hpi1 hs_ge
      have h2sn : ((s - m : ℤ) : ℝ) ≤ 2 * (s : ℝ) - 1 - (n : ℝ) := by
        exact_mod_cast (by dsimp [m]; omega : s - m ≤ 2 * s - 1 - (n : ℤ))
      have hlb : ∀ x ∈ Icc (0 : ℝ) 1,
          Δ ≤ |(n : ℝ) * Real.pi * x - (2 * (s : ℝ) - 1) * Real.pi| := by
        intro x hx
        have hnx : (n : ℝ) * x ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) hx.2
        have harg : (n : ℝ) * Real.pi * x - (2 * (s : ℝ) - 1) * Real.pi =
            -(Real.pi * (2 * (s : ℝ) - 1 - (n : ℝ) * x)) := by ring
        rw [harg, abs_neg, abs_of_nonneg (mul_nonneg Real.pi_pos.le (by linarith))]
        exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      rw [hsu2]
      refine (hibp hΔ1 hK hlb).trans ?_
      have hΔ_sq : ((s - m : ℤ) : ℝ) ^ 2 ≤ Δ ^ 2 := by
        have hle : ((s - m : ℤ) : ℝ) ≤ Δ := le_mul_of_one_le_left (by linarith) hpi1
        nlinarith
      have hpos_sm : 0 < ((s - m : ℤ) : ℝ) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have hle_b : 1 / ((s - m : ℤ) : ℝ) ^ 2 ≤ b s := by
        dsimp [b]; linarith [div_nonneg zero_le_one (sq_nonneg ((s - 1 : ℤ) : ℝ))]
      calc C₀ / (K ^ 2 * Δ ^ 2) = (C₀ / K ^ 2) * (1 / Δ ^ 2) := by ring
        _ ≤ (C₀ / K ^ 2) * (1 / ((s - m : ℤ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos_sm hΔ_sq) (by positivity)
        _ ≤ (C₀ / K ^ 2) * b s := mul_le_mul_of_nonneg_left hle_b (by positivity)
  have hres := summable_and_norm_tsum_sub_sum_le hb_nn hb_sum (by positivity : 0 ≤ C₀ / K ^ 2) hbd
  exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-! ### 3. Boundary and Interior Stationary-Phase Limits for $I_s$ and $J_s$ -/

private lemma tendsto_sqrt_mul_of_rpow32 {g : ℝ → ℂ} {L : ℂ}
    (h : Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * g K) atTop (𝓝 L)) :
    Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) * g K) atTop (𝓝 0) := by
  have hlim : Tendsto (fun K : ℝ ↦ ((K⁻¹ : ℝ) : ℂ) * (((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * g K))
      atTop (𝓝 (0 * L)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).mul h
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  have hpow : K⁻¹ * K ^ (3 / 2 : ℝ) = Real.sqrt K := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one K, ← Real.rpow_add hK]; norm_num
  rw [← mul_assoc, ← Complex.ofReal_mul, hpow]

/-- Boundary stationary-phase limit ($x_0 = 0$) for $I_0$: $K^{3/2} I_0(K)$ converges to its
explicit nonzero `f''(0)` coefficient. -/
theorem tendsto_su2Is_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * su2Is n 0 K) atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) / (4 * ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (3 * Complex.I * Real.pi / 4) * ((2 * Real.pi ^ 2 : ℝ) : ℂ))) := by
  have hω : 0 < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  have hraw := tendsto_integral_quadPhase_left_vanishing (a := 0) (b := 1) (φ₀ := 0) zero_lt_one
    hω contDiffOn_sinSqPi sinSqPi_zero derivWithin_sinSqPi_zero sinSqPi_one
  rw [derivWithin_derivWithin_sinSqPi (left_mem_Icc.mpr zero_le_one)] at hraw
  simp only [mul_zero, Real.cos_zero, mul_one] at hraw
  refine hraw.congr fun K ↦ ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, su2Is_def, sinSqPi]
  congr 1; exact integral_congr fun x _ ↦ by congr 3; push_cast; ring

/-- Consequently, $\sqrt{K}\, I_0(K) \to 0$ as $K \to \infty$ for every $n \ge 1$. -/
theorem tendsto_sqrt_mul_su2Is_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) * su2Is n 0 K) atTop (𝓝 0) :=
  tendsto_sqrt_mul_of_rpow32 (tendsto_su2Is_zero hn)

/-- Boundary stationary-phase limit ($x_0 = 1$) for $I_s$ when $2 s = n$: $K^{3/2} e^{i K n\pi/2}
I_s(K)$ converges to its explicit `f''(1)` coefficient. -/
theorem tendsto_su2Is_right {n : ℕ} {s : ℤ} (hn : 1 ≤ n) (hs : 2 * s = n) :
    Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (K : ℂ) * ((-((n : ℝ) * Real.pi / 2) : ℝ) : ℂ)) *
        su2Is n s K) atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) / (4 * ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (3 * Complex.I * Real.pi / 4) * ((2 * Real.pi ^ 2 : ℝ) : ℂ))) := by
  have hω : 0 < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  have hraw := tendsto_integral_quadPhase_right_vanishing (a := 0) (b := 1)
    (φ₀ := -((n : ℝ) * Real.pi / 2)) zero_lt_one hω contDiffOn_sinSqPi sinSqPi_one
    derivWithin_sinSqPi_one sinSqPi_zero
  rw [derivWithin_derivWithin_sinSqPi (right_mem_Icc.mpr zero_le_one)] at hraw
  simp only [mul_one, Real.cos_two_pi] at hraw
  have hsR : 2 * (s : ℝ) = n := by exact_mod_cast hs
  refine hraw.congr fun K ↦ ?_
  congr 1; simp only [su2Is_def, sinSqPi]; exact integral_congr fun x _ ↦ by
    congr 3; push_cast
    calc -((n : ℂ) * Real.pi / 2) + (n : ℂ) * Real.pi / 2 * ((x : ℂ) - 1) ^ 2
        = (n : ℂ) * Real.pi / 2 * (x : ℂ) ^ 2 - Real.pi * ((n : ℂ)) * (x : ℂ) := by ring
      _ = (n : ℂ) * Real.pi / 2 * (x : ℂ) ^ 2 - 2 * Real.pi * (s : ℂ) * (x : ℂ) := by
        rw [← show (2 : ℂ) * (s : ℂ) = (n : ℂ) by exact_mod_cast hs]; ring

/-- Consequently, $\sqrt{K}\, I_s(K) \to 0$ as $K \to \infty$ when $2 s = n$. -/
theorem tendsto_sqrt_mul_su2Is_right {n : ℕ} {s : ℤ} (hn : 1 ≤ n) (hs : 2 * s = n) :
    Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) * su2Is n s K) atTop (𝓝 0) := by
  have h0 := tendsto_sqrt_mul_of_rpow32 ((tendsto_su2Is_right hn hs).congr fun K ↦ mul_assoc _ _ _)
  rw [tendsto_zero_iff_norm_tendsto_zero] at h0 ⊢
  refine h0.congr fun K ↦ ?_
  rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_mul]

/-- Boundary stationary-phase limit ($y_0 = 1$) for $J_s$ when $2 s - 1 = n$. -/
theorem tendsto_su2Js_right {n : ℕ} {s : ℤ} (hn : 1 ≤ n) (hs : 2 * s - 1 = n) :
    Tendsto (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (K : ℂ) * ((-((n : ℝ) * Real.pi / 2) : ℝ) : ℂ)) *
        su2Js n s K) atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) / (4 * ((n : ℝ) * Real.pi) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (3 * Complex.I * Real.pi / 4) * ((2 * Real.pi ^ 2 : ℝ) : ℂ))) := by
  have hω : 0 < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  have hraw := tendsto_integral_quadPhase_right_vanishing (a := 0) (b := 1)
    (φ₀ := -((n : ℝ) * Real.pi / 2)) zero_lt_one hω contDiffOn_sinSqPi sinSqPi_one
    derivWithin_sinSqPi_one sinSqPi_zero
  rw [derivWithin_derivWithin_sinSqPi (right_mem_Icc.mpr zero_le_one)] at hraw
  simp only [mul_one, Real.cos_two_pi] at hraw
  refine hraw.congr fun K ↦ ?_
  congr 1; simp only [su2Js_def, sinSqPi]; exact integral_congr fun x _ ↦ by
    congr 3; push_cast
    calc -((n : ℂ) * Real.pi / 2) + (n : ℂ) * Real.pi / 2 * ((x : ℂ) - 1) ^ 2
        = (n : ℂ) * Real.pi / 2 * (x : ℂ) ^ 2 - Real.pi * ((n : ℂ)) * (x : ℂ) := by ring
      _ = (n : ℂ) * Real.pi / 2 * (x : ℂ) ^ 2 + Real.pi * (x : ℂ) -
            2 * Real.pi * (s : ℂ) * (x : ℂ) := by
        rw [← show (2 : ℂ) * (s : ℂ) - 1 = (n : ℂ) by exact_mod_cast hs]; ring

/-- Consequently, $\sqrt{K}\, J_s(K) \to 0$ as $K \to \infty$ when $2 s - 1 = n$. -/
theorem tendsto_sqrt_mul_su2Js_right {n : ℕ} {s : ℤ} (hn : 1 ≤ n) (hs : 2 * s - 1 = n) :
    Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) * su2Js n s K) atTop (𝓝 0) := by
  have h0 := tendsto_sqrt_mul_of_rpow32 ((tendsto_su2Js_right hn hs).congr fun K ↦ mul_assoc _ _ _)
  rw [tendsto_zero_iff_norm_tendsto_zero] at h0 ⊢
  refine h0.congr fun K ↦ ?_
  rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_mul]

/-- Interior stationary-phase limit ($x_0 = 2 s / n \in (0, 1)$) for $I_s$. -/
theorem tendsto_su2Is_interior {n : ℕ} {s : ℤ} (hs_pos : 1 ≤ s) (hs_lt : 2 * s < n) :
    Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) *
        Complex.exp (-Complex.I * (K : ℂ) *
          (((-2 * Real.pi * (s : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ))) *
        su2Is n s K) atTop
      (𝓝 ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
        ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ))) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hω : 0 < (n : ℝ) * Real.pi := mul_pos hnR Real.pi_pos
  have hax : 0 < 2 * (s : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < 2 * s)) hnR
  have hxb : 2 * (s : ℝ) / (n : ℝ) < 1 := (div_lt_one hnR).mpr (by exact_mod_cast hs_lt)
  have hraw := tendsto_integral_quadPhase_interior hax hxb hω
    (φ₀ := -2 * Real.pi * (s : ℝ) ^ 2 / (n : ℝ)) (contDiffOn_sinSqPi.of_le (by norm_num))
  have hsqrt : Real.sqrt (2 * Real.pi / ((n : ℝ) * Real.pi)) = Real.sqrt (2 / (n : ℝ)) := by
    rw [show 2 * Real.pi / ((n : ℝ) * Real.pi) = 2 / (n : ℝ) by field_simp [Real.pi_ne_zero]]
  have hsin : sinSqPi (2 * (s : ℝ) / (n : ℝ)) =
      ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    simp only [sinSqPi]; congr 3; ring
  rw [hsqrt, hsin] at hraw
  refine hraw.congr fun K ↦ ?_
  simp only [su2Is_def, sinSqPi]
  congr 1; exact integral_congr fun x _ ↦ by
    congr 3; push_cast; field_simp [hnC]; ring

/-- Interior stationary-phase limit ($y_0 = (2 s - 1) / n \in (0, 1)$) for $J_s$. -/
theorem tendsto_su2Js_interior {n : ℕ} {s : ℤ} (hs_pos : 1 ≤ s) (hs_lt : 2 * s - 1 < n) :
    Tendsto (fun K : ℝ ↦ (Real.sqrt K : ℂ) *
        Complex.exp (-Complex.I * (K : ℂ) *
          (((-Real.pi * (2 * (s : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ))) *
        su2Js n s K) atTop
      (𝓝 ((Real.sqrt (2 / (n : ℝ)) : ℂ) * Complex.exp (Complex.I * Real.pi / 4) *
        ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ))) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hω : 0 < (n : ℝ) * Real.pi := mul_pos hnR Real.pi_pos
  have hay : 0 < (2 * (s : ℝ) - 1) / (n : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < 2 * s - 1)) hnR
  have hyb : (2 * (s : ℝ) - 1) / (n : ℝ) < 1 :=
    (div_lt_one hnR).mpr (by exact_mod_cast hs_lt)
  have hraw := tendsto_integral_quadPhase_interior hay hyb hω
    (φ₀ := -Real.pi * (2 * (s : ℝ) - 1) ^ 2 / (2 * (n : ℝ)))
    (contDiffOn_sinSqPi.of_le (by norm_num))
  have hsqrt : Real.sqrt (2 * Real.pi / ((n : ℝ) * Real.pi)) = Real.sqrt (2 / (n : ℝ)) := by
    rw [show 2 * Real.pi / ((n : ℝ) * Real.pi) = 2 / (n : ℝ) by field_simp [Real.pi_ne_zero]]
  have hsin : sinSqPi ((2 * (s : ℝ) - 1) / (n : ℝ)) =
      ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    simp only [sinSqPi]
    rw [show Real.pi * ((2 * (s : ℝ) - 1) / (n : ℝ)) =
        -((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) by ring, Real.sin_neg, neg_sq]
  rw [hsqrt, hsin] at hraw
  refine hraw.congr fun K ↦ ?_
  simp only [su2Js_def, sinSqPi]
  congr 1; exact integral_congr fun x _ ↦ by
    congr 3; push_cast; field_simp [hnC]; ring

end Papers.arxiv_2601_00406

end
