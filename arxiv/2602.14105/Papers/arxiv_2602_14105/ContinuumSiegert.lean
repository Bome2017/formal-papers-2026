module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14105.ContinuumScattering
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuum Siegert Resonances, Exceptional Points & Riemann Sheets (`arXiv:2602.14105`)

Formalization of Sec. 2.2 and Appendix B of Naomichi Hatano and Gonzalo Ordonez,
*Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem*
(`arXiv:2602.14105v1`), building on `ContinuumScattering.lean`.

## Main declarations

* `Papers.arxiv_2602_14105.erratum_L315_counterexample`,
  `Papers.arxiv_2602_14105.transferEntry11_doubleBarrier_repair`: disproof of the missing
  `v₁²` prefactor at L315 and its sharp repair factoring into even/odd `eqA120` branches.
* `Papers.arxiv_2602_14105.siegert_eq110_iff`,
  `Papers.arxiv_2602_14105.doubleBarrier_perfect_transmission`: dimensionless double-barrier
  equations (`eq105`, `eqA130`, `eq110`), `ξ ↦ -ξ` symmetry, and perfect transmission (`eq115`).
* `Papers.arxiv_2602_14105.evenCharFn`, `Papers.arxiv_2602_14105.IsExceptionalPoint`:
  general `V₀ ≠ 0` even/odd decoupling (`eq24`, `eqA150`, `eq120`, `eq150`), exceptional-point
  double-root characterization, `K = 0` crossing at `α₀ = 2 α₁ / (2 α₁ + 1)` (`2/3` at
  `α₁ = 1`), large-`α₀` odd-parity limit (`appB`), and two-sheet Riemann classification (`fig7`).

## Source correspondence

* `RMP-Hatano-Ordonez.tex`: Sec. 2.2 (`subsec2-2`, L233--492), App. B (`appB`, L2694--2724).

## Formalization Notes

* L315 (`eqA80` at `v₀ = 0`): omits the factor `v₁²` in `T₁₁ = (1/k²)[...]`; repaired to
  `(v₁² / k²)[-(1 - i k / v₁)² + exp(4 i k ℓ)]`.
* L482 (`subsec2-2`): states anti-bound states lie on the "negative real axis" in the `K`-plane
  context (`fig7(a)`), whereas they lie on the negative imaginary `K`-axis (and on the negative
  real axis of the second Riemann sheet of the `E`-plane, `fig7(b)`).
* L2706 (`figB1` caption): writes `α₀ < 3/2` for `α₀ < 2/3` and `α = 2/3` for `α₀ = 2/3`.
-/

public section

namespace Papers.arxiv_2602_14105

open scoped Topology
open Filter

noncomputable section

private lemma exp_mul_eq_one_s {a b : ℂ} (h : a + b = 0) :
    Complex.exp a * Complex.exp b = 1 := by
  rw [← Complex.exp_add, h, Complex.exp_zero]

private lemma exp_mul_eq_s {a b c : ℂ} (h : a + b = c) :
    Complex.exp a * Complex.exp b = Complex.exp c := by rw [← Complex.exp_add, h]

private lemma exp_iK_pp_s (K : ℂ) (ℓ : ℝ) :
    Complex.exp (Complex.I * K * ℓ) * Complex.exp (Complex.I * K * ℓ) =
      Complex.exp (2 * Complex.I * K * ℓ) := exp_mul_eq_s (by ring)

private lemma exp_iK_np_s (K : ℂ) (ℓ : ℝ) :
    Complex.exp (-Complex.I * K * ℓ) * Complex.exp (Complex.I * K * ℓ) = 1 :=
  exp_mul_eq_one_s (by ring)

private lemma v₁_complex_ne_zero (p : TripleDeltaPotential) (hV₁ : p.V₁ ≠ 0) :
    (p.v₁ : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr; rw [TripleDeltaPotential.v₁_def]
  exact div_ne_zero (mul_ne_zero p.hm.ne' hV₁) (pow_ne_zero 2 p.hℏ.ne')

private lemma parity_matching_of_eqA120 (p : TripleDeltaPotential) {K σ : ℂ}
    (hV₀ : p.V₀ = 0 ∨ σ = -1) (hV₁ : p.V₁ ≠ 0) (hK : K ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (heq : Complex.exp (2 * Complex.I * K * p.ell) = -σ * (1 - Complex.I * K / p.v₁)) :
    ∃ C : ℂ, C ≠ 0 ∧ DeltaMatchingConds p K 0 (σ * C) 1 (σ * 1) 1 (σ * 1) C := by
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h0term : (p.v₀ : ℂ) * (1 + σ * 1 + 1 + σ * 1) = 0 := by
    rcases hV₀ with h | rfl <;> [simp [TripleDeltaPotential.v₀_def, h]; ring]
  have heqS : (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) +
      σ * ((p.v₁ : ℂ) - Complex.I * K) = 0 := by
    rw [heq, ← mul_assoc, mul_comm (p.v₁ : ℂ) (-σ), mul_assoc (-σ), mul_sub, mul_one,
      mul_div_cancel₀ _ hv₁]; ring
  have hpm := exp_mul_eq_s (a := 2 * Complex.I * K * p.ell) (b := -Complex.I * K * p.ell)
    (c := Complex.I * K * p.ell) (by ring)
  have hmp := exp_mul_eq_s (a := -2 * Complex.I * K * p.ell) (b := Complex.I * K * p.ell)
    (c := -Complex.I * K * p.ell) (by ring)
  have h1 := exp_mul_eq_one_s (a := 2 * Complex.I * K * p.ell) (b := -2 * Complex.I * K * p.ell)
    (by ring)
  let C : ℂ := 1 + σ * Complex.exp (-2 * Complex.I * K * p.ell)
  have hC1 : C * Complex.exp (Complex.I * K * p.ell) =
      Complex.exp (Complex.I * K * p.ell) + σ * Complex.exp (-Complex.I * K * p.ell) := by
    dsimp [C]; linear_combination σ * hmp
  refine ⟨C, fun hCz ↦ hK ?_, ?_⟩
  · have hval : Complex.exp (2 * Complex.I * K * p.ell) = -σ := by
      linear_combination Complex.exp (2 * Complex.I * K * p.ell) * hCz - σ * h1
    rw [hval] at heq
    have hK0 : σ * (Complex.I * K / (p.v₁ : ℂ)) = 0 := by linear_combination -heq
    simpa [Complex.I_ne_zero, hv₁] using (mul_eq_zero.mp hK0).resolve_left hσne
  · rw [deltaMatchingConds_def]
    refine ⟨?_, ?_, by ring, by rw [h0term]; ring, by rw [hC1]; ring, ?_⟩
    · rw [mul_assoc σ C, hC1]; linear_combination Complex.exp (-Complex.I * K * p.ell) * hsq
    · simp only [mul_assoc _ _ (Complex.exp (Complex.I * K * p.ell)), hC1]
      linear_combination 2 * σ * Complex.exp (-Complex.I * K * p.ell) * heqS -
        2 * σ * (p.v₁ : ℂ) * hpm -
        ((p.v₁ : ℂ) - Complex.I * K) * Complex.exp (-Complex.I * K * p.ell) * hsq
    · simp only [mul_assoc _ _ (Complex.exp (Complex.I * K * p.ell)), hC1]
      linear_combination 2 * Complex.exp (-Complex.I * K * p.ell) * heqS - 2 * (p.v₁ : ℂ) * hpm

/-- Parity reduction (`eq91`--`eq93`, `eqA120`) for the `V₀ = 0` double-barrier Siegert problem
(`σ = 1` even, `σ = -1` odd): nontrivial matching solutions with `A = 0, B = σ C, J = F,
M = G = σ F` exist iff `exp (2 i K ℓ) = -σ (1 - i K / v₁)`. -/
theorem siegert_parity_doubleBarrier_matching (p : TripleDeltaPotential) {K σ : ℂ}
    (hV₀ : p.V₀ = 0) (hV₁ : p.V₁ ≠ 0) (hK : K ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    (∃ F C : ℂ, (C ≠ 0 ∨ F ≠ 0) ∧
        DeltaMatchingConds p K 0 (σ * C) F (σ * F) F (σ * F) C) ↔
      Complex.exp (2 * Complex.I * K * p.ell) = -σ * (1 - Complex.I * K / p.v₁) := by
  have hv₁ := v₁_complex_ne_zero p hV₁
  constructor
  · rintro ⟨F, C, hnz, hM⟩
    rcases (deltaMatchingConds_def p K 0 (σ * C) F (σ * F) F (σ * F) C).mp hM with
      ⟨_, _, _, _, e5, e6⟩
    have hF : F ≠ 0 := fun hFz ↦ by
      rw [hFz, zero_mul, mul_zero, zero_mul, add_zero] at e5
      exact hnz.elim (· ((mul_eq_zero.mp e5.symm).resolve_right (Complex.exp_ne_zero _))) (· hFz)
    have he6' : 2 * (p.v₁ : ℂ) * F * Complex.exp (Complex.I * K * p.ell) +
        2 * σ * ((p.v₁ : ℂ) - Complex.I * K) * F * Complex.exp (-Complex.I * K * p.ell) = 0 := by
      linear_combination e6 - (Complex.I * K - (p.v₁ : ℂ)) * e5
    have hfac := (mul_eq_zero.mp (by
      linear_combination congrArg (· * Complex.exp (Complex.I * K * p.ell)) he6' -
        2 * (p.v₁ : ℂ) * F * (exp_iK_pp_s K p.ell) -
        2 * σ * ((p.v₁ : ℂ) - Complex.I * K) * F * (exp_iK_np_s K p.ell) :
        F * (2 * (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) +
          2 * σ * ((p.v₁ : ℂ) - Complex.I * K)) = 0)).resolve_left hF
    have hdiv : (p.v₁ : ℂ) * (1 - Complex.I * K / p.v₁) = p.v₁ - Complex.I * K := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hv₁]
    apply eq_of_sub_eq_zero; apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hv₁); rw [mul_zero]
    linear_combination hfac + 2 * σ * hdiv
  · intro heq; obtain ⟨C, hC, hM⟩ := parity_matching_of_eqA120 p (Or.inl hV₀) hV₁ hK hσ heq
    exact ⟨1, C, Or.inl hC, hM⟩

/-- Literal formula from L315 of `RMP-Hatano-Ordonez.tex` (missing the factor `v₁²`). -/
def literalL315Rhs (p : TripleDeltaPotential) (K : ℂ) : ℂ :=
  (1 / K ^ 2) * (-(1 - Complex.I * K / p.v₁) ^ 2 + Complex.exp (4 * Complex.I * K * p.ell))

/-- Corrected `T₁₁` formula for `V₀ = 0` with the missing `v₁²` prefactor restored. -/
def repairedL315Rhs (p : TripleDeltaPotential) (K : ℂ) : ℂ :=
  (p.v₁ ^ 2 / K ^ 2) *
    (-(1 - Complex.I * K / p.v₁) ^ 2 + Complex.exp (4 * Complex.I * K * p.ell))

theorem literalL315Rhs_def (p : TripleDeltaPotential) (K : ℂ) : literalL315Rhs p K =
    (1 / K ^ 2) * (-(1 - Complex.I * K / p.v₁) ^ 2 + Complex.exp (4 * Complex.I * K * p.ell)) := by
  rfl

theorem repairedL315Rhs_def (p : TripleDeltaPotential) (K : ℂ) : repairedL315Rhs p K =
    (p.v₁ ^ 2 / K ^ 2) *
      (-(1 - Complex.I * K / p.v₁) ^ 2 + Complex.exp (4 * Complex.I * K * p.ell)) := by rfl

/-- Concrete double-barrier counterexample configuration `m = 1, ℏ = 1, ℓ = 1, V₀ = 0, V₁ = 2`
for the L315 missing-`v₁²` discrepancy. -/
def doubleBarrierTwo : TripleDeltaPotential where
  m := 1; hbar := 1; ell := 1; V₀ := 0; V₁ := 2
  hm := zero_lt_one; hℏ := zero_lt_one; hℓ := zero_lt_one

/-- Disproof of the literal L315 equality (`T₁₁ = (1/k²)[-(1 - i k / v₁)² + exp(4 i k ℓ)]`) at
`doubleBarrierTwo` (`V₀ = 0`, `V₁ = 2`, `m = ℏ = ℓ = k = 1`). -/
theorem erratum_L315_counterexample :
    doubleBarrierTwo.V₀ = 0 ∧ 0 < doubleBarrierTwo.V₁ ∧
      transferEntry11 doubleBarrierTwo 1 ≠ literalL315Rhs doubleBarrierTwo 1 := by
  refine ⟨rfl, by norm_num [doubleBarrierTwo], fun heq ↦ ?_⟩
  have hv₀ : doubleBarrierTwo.v₀ = 0 := by simp [TripleDeltaPotential.v₀_def, doubleBarrierTwo]
  have hv₁ : doubleBarrierTwo.v₁ = 2 := by simp [TripleDeltaPotential.v₁_def, doubleBarrierTwo]
  have hT : transferEntry11 doubleBarrierTwo 1 =
      4 * (-(1 - Complex.I / 2) ^ 2 + Complex.exp (4 * Complex.I)) := by
    rw [transferEntry11_def, hv₀, hv₁, show doubleBarrierTwo.ell = 1 from rfl]
    simp only [Complex.ofReal_zero, Complex.ofReal_ofNat, Complex.ofReal_one, mul_one, mul_zero,
      add_zero, sub_zero, one_pow, div_one, zero_mul]
    linear_combination ((Complex.I - 2) ^ 2 - 4 * Complex.exp (4 * Complex.I)) * Complex.I_sq
  have hL : literalL315Rhs doubleBarrierTwo 1 =
      -(1 - Complex.I / 2) ^ 2 + Complex.exp (4 * Complex.I) := by
    rw [literalL315Rhs_def, hv₁, show doubleBarrierTwo.ell = 1 from rfl]; simp
  rw [hT, hL] at heq
  have hnorm : ‖Complex.exp ((4 : ℝ) * Complex.I)‖ = ‖(1 - Complex.I / 2) ^ 2‖ :=
    congrArg norm (by linear_combination heq / 3 : Complex.exp ((4 : ℝ) * Complex.I) = _)
  rw [Complex.norm_exp_ofReal_mul_I, norm_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at hnorm; norm_num at hnorm

/-- Sharp repair of L315: for `V₀ = 0` and `V₁ ≠ 0`, `T₁₁` equals `(v₁² / k²)` times the L315
bracket and factors into the even and odd `eqA120` branches. -/
theorem transferEntry11_doubleBarrier_repair (p : TripleDeltaPotential) (K : ℂ)
    (hV₀ : p.V₀ = 0) (hV₁ : p.V₁ ≠ 0) :
    transferEntry11 p K = repairedL315Rhs p K ∧
      repairedL315Rhs p K = (p.v₁ ^ 2 / K ^ 2) *
        (Complex.exp (2 * Complex.I * K * p.ell) + (1 - Complex.I * K / p.v₁)) *
        (Complex.exp (2 * Complex.I * K * p.ell) - (1 - Complex.I * K / p.v₁)) := by
  have hv₀ : (p.v₀ : ℂ) = 0 := by simp [TripleDeltaPotential.v₀_def, hV₀]
  have hv₁ := v₁_complex_ne_zero p hV₁
  constructor
  · rw [transferEntry11_def, repairedL315Rhs_def, hv₀]
    by_cases hK : K = 0
    · simp [hK]
    · have hsq : ((p.v₁ : ℂ) * (1 - Complex.I * K / p.v₁)) ^ 2 = (p.v₁ - Complex.I * K) ^ 2 := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hv₁]
      apply mul_left_cancel₀ (pow_ne_zero 3 hK)
      have hL : K ^ 3 * ((Complex.I / K ^ 3) * ((Complex.I * K - p.v₁) ^ 2 * (Complex.I * K + 0) +
          2 * 0 * p.v₁ * (Complex.I * K - p.v₁) * Complex.exp (2 * Complex.I * K * p.ell) -
          p.v₁ ^ 2 * (Complex.I * K - 0) * Complex.exp (4 * Complex.I * K * p.ell))) =
          K * (-((p.v₁ : ℂ) - Complex.I * K) ^ 2 +
            (p.v₁ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * K * p.ell)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 hK)]
        linear_combination K * ((Complex.I * K - p.v₁) ^ 2 -
          (p.v₁ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * K * p.ell)) * Complex.I_sq
      rw [hL, show K ^ 3 * ((p.v₁ : ℂ) ^ 2 / K ^ 2 *
          (-(1 - Complex.I * K / p.v₁) ^ 2 + Complex.exp (4 * Complex.I * K * p.ell))) =
          K * ((p.v₁ : ℂ) ^ 2 / K ^ 2 * K ^ 2 *
          (-(1 - Complex.I * K / p.v₁) ^ 2 + Complex.exp (4 * Complex.I * K * p.ell))) by ring,
        div_mul_cancel₀ _ (pow_ne_zero 2 hK)]; linear_combination K * hsq
  · rw [repairedL315Rhs_def, ← exp_mul_eq_s (a := 2 * Complex.I * K * p.ell)
      (b := 2 * Complex.I * K * p.ell) (c := 4 * Complex.I * K * p.ell) (by ring)]; ring

/-- Dimensionless double-barrier Siegert equation (`eq105`, Sec. 2.2 L321). -/
theorem siegert_eq105_iff (p : TripleDeltaPotential) (k κ : ℝ) (σ : ℂ) (hV₁ : p.V₁ ≠ 0) :
    let K : ℂ := k + Complex.I * κ
    let ξ : ℝ := k * p.ell
    let η : ℝ := κ * p.ell
    Complex.exp (2 * Complex.I * K * p.ell) = -σ * (1 - Complex.I * K / p.v₁) ↔
      Complex.exp (2 * Complex.I * ξ - 2 * η) = -σ * (1 - (Complex.I * ξ - η) / p.α₁) := by
  have hℓ : (p.ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hℓ.ne'
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hα₁ : (p.α₁ : ℂ) = p.ell * p.v₁ := by rw [TripleDeltaPotential.α₁_def]; push_cast; rfl
  have hexp : 2 * Complex.I * ((k : ℂ) + Complex.I * κ) * p.ell =
      2 * Complex.I * ((k * p.ell : ℝ) : ℂ) - 2 * ((κ * p.ell : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * (κ : ℂ) * (p.ell : ℂ) * Complex.I_sq
  have hrat : Complex.I * ((k : ℂ) + Complex.I * κ) / p.v₁ =
      (Complex.I * ((k * p.ell : ℝ) : ℂ) - ((κ * p.ell : ℝ) : ℂ)) / p.α₁ := by
    rw [hα₁]; field_simp [hℓ, hv₁]; push_cast
    linear_combination (κ : ℂ) * (p.ell : ℂ) * Complex.I_sq
  dsimp only; rw [hexp, hrat]

/-- Real and imaginary parts of the dimensionless double-barrier equation `eq105` (`eqA130`,
Sec. 2.2 L325--328, with `σ = 1` even and `σ = -1` odd). -/
theorem siegert_eqA130_iff (σ α₁ ξ η : ℝ) (hα₁ : α₁ ≠ 0) :
    Complex.exp (2 * Complex.I * ξ - 2 * η) =
        -(σ : ℂ) * (1 - (Complex.I * ξ - η) / (α₁ : ℂ)) ↔
      Real.exp (-2 * η) * Real.cos (2 * ξ) = -σ * (1 + η / α₁) ∧
      Real.exp (-2 * η) * Real.sin (2 * ξ) = σ * (ξ / α₁) := by
  have hrhs : -(σ : ℂ) * (1 - (Complex.I * (ξ : ℂ) - (η : ℂ)) / (α₁ : ℂ)) =
      ((-σ * (1 + η / α₁) : ℝ) : ℂ) + (((σ * (ξ / α₁) : ℝ) : ℂ) * Complex.I) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα₁]; ring
  rw [hrhs, Complex.ext_iff, Complex.exp_re, Complex.exp_im]; simp

/-- Equivalence between `eqA130` and the implicit curve system `eq110` (`eq110a`--`eq110b`)
for `α₁ ≠ 0` and `sin (2 ξ) ≠ 0`, with explicit positivity guard for `Real.log` (used for
`σ = 1` even and `σ = -1` odd). -/
theorem siegert_eq110_iff {σ α₁ ξ η : ℝ} (hα₁ : α₁ ≠ 0) (hsin : Real.sin (2 * ξ) ≠ 0) :
    (Real.exp (-2 * η) * Real.cos (2 * ξ) = -σ * (1 + η / α₁) ∧
        Real.exp (-2 * η) * Real.sin (2 * ξ) = σ * (ξ / α₁)) ↔
      (0 < σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹ ∧
        η = -(1 / 2) * Real.log (σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹) ∧
        η = -ξ * Real.cot (2 * ξ) - α₁) := by
  have hα := show (1 + η / α₁) * α₁ = α₁ + η by rw [add_mul, one_mul, div_mul_cancel₀ η hα₁]
  constructor
  · rintro ⟨hc, hs⟩
    have hexp : Real.exp (-2 * η) = σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹ := by
      rw [← hs, mul_assoc, mul_inv_cancel₀ hsin, mul_one]
    have hc' : Real.exp (-2 * η) * Real.cos (2 * ξ) * α₁ = -σ * (α₁ + η) := by
      rw [hc, ← hα]; ring
    have hs' : Real.exp (-2 * η) * Real.sin (2 * ξ) * α₁ = σ * ξ := by
      rw [hs, mul_assoc, div_mul_cancel₀ ξ hα₁]
    have hlin : Real.exp (-2 * η) * α₁ *
        (ξ * Real.cos (2 * ξ) + (η + α₁) * Real.sin (2 * ξ)) = 0 := by
      linear_combination ξ * hc' + (α₁ + η) * hs'
    have hpoly : ξ * Real.cos (2 * ξ) = -(η + α₁) * Real.sin (2 * ξ) := by
      have h0 := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (Real.exp_ne_zero _) hα₁); linarith
    refine ⟨by rw [← hexp]; exact Real.exp_pos _, by rw [← hexp, Real.log_exp]; ring, ?_⟩
    rw [Real.cot_eq_cos_div_sin, neg_mul, ← mul_div_assoc, hpoly, neg_mul, neg_div,
      mul_div_cancel_right₀ _ hsin]; ring
  · rintro ⟨hpos, hlog, hcot⟩
    have hexp : Real.exp (-2 * η) = σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹ := by
      rw [show -2 * η = Real.log (σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹) by linarith,
        Real.exp_log hpos]
    have hs : Real.exp (-2 * η) * Real.sin (2 * ξ) = σ * (ξ / α₁) := by
      rw [hexp, mul_assoc, inv_mul_cancel₀ hsin, mul_one]
    rw [Real.cot_eq_cos_div_sin] at hcot
    have hmul := congrArg (· * Real.sin (2 * ξ)) hcot
    rw [sub_mul, neg_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hsin] at hmul
    have hcs : ξ * Real.cos (2 * ξ) = -(η + α₁) * Real.sin (2 * ξ) := by linarith
    refine ⟨?_, hs⟩; rw [hexp]; apply mul_right_cancel₀ (mul_ne_zero hsin hα₁)
    rw [show σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹ * Real.cos (2 * ξ) * (Real.sin (2 * ξ) * α₁) =
        σ * (((ξ / α₁) * α₁) * ((Real.sin (2 * ξ))⁻¹ * Real.sin (2 * ξ)) * Real.cos (2 * ξ)) by
      ring, div_mul_cancel₀ _ hα₁, inv_mul_cancel₀ hsin, mul_one,
      show -σ * (1 + η / α₁) * (Real.sin (2 * ξ) * α₁) =
        -σ * ((1 + η / α₁) * α₁) * Real.sin (2 * ξ) by ring, hα]; linear_combination σ * hcs

/-- Even symmetry `ξ ↦ -ξ` of the implicit curves `eq110` (`subsec2-2`, L345--346). -/
theorem siegert_eq110_even_symm (σ α₁ ξ : ℝ) :
    σ * ((-ξ) / α₁) * (Real.sin (2 * (-ξ)))⁻¹ = σ * (ξ / α₁) * (Real.sin (2 * ξ))⁻¹ ∧
      -(-ξ) * Real.cot (2 * (-ξ)) - α₁ = -ξ * Real.cot (2 * ξ) - α₁ := by
  have hsin : Real.sin (2 * (-ξ)) = -Real.sin (2 * ξ) := by rw [mul_neg, Real.sin_neg]
  have hcot : Real.cot (2 * (-ξ)) = -Real.cot (2 * ξ) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, mul_neg, Real.cos_neg, Real.sin_neg]; ring
  exact ⟨by rw [hsin]; ring, by rw [hcot]; ring⟩

/-- Perfect transmission condition (`eq115`, Sec. 2.2 L370--373): for `V₀ = 0`, `V₁ ≠ 0`, real
wave number `k`, and `sin (2 k ℓ) ≠ 0`, the root `k ℓ cot (2 k ℓ) + α₁ = 0` yields `‖T₁₁‖² = 1`
and transmission coefficient `𝒯 = 1`. -/
theorem doubleBarrier_perfect_transmission (p : TripleDeltaPotential) {k : ℝ}
    (hV₀ : p.V₀ = 0) (hV₁ : p.V₁ ≠ 0) (hsin : Real.sin (2 * (k * p.ell)) ≠ 0)
    (heq : k * p.ell * Real.cot (2 * (k * p.ell)) + p.α₁ = 0) :
    k ≠ 0 ∧ transferEntry11 p k = -Complex.exp (4 * Complex.I * (k * p.ell)) ∧
      ‖transferEntry11 p k‖ ^ 2 = 1 ∧ (‖transferEntry11 p k‖ ^ 2)⁻¹ = 1 := by
  set ξ : ℝ := k * p.ell
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hα₁_ne : p.α₁ ≠ 0 := by
    rw [TripleDeltaPotential.α₁_def]; exact mul_ne_zero p.hℓ.ne' (Complex.ofReal_ne_zero.mp hv₁)
  rw [Real.cot_eq_cos_div_sin] at heq
  have hm := congrArg (· * Real.sin (2 * ξ)) heq
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hsin, zero_mul] at hm
  have hcs : ξ * Real.cos (2 * ξ) = -p.α₁ * Real.sin (2 * ξ) := by linarith
  have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ mul_ne_zero (neg_ne_zero.mpr hα₁_ne) hsin
    (by rw [← hcs, hξ0, zero_mul] : (0 : ℝ) = -p.α₁ * Real.sin (2 * ξ)).symm
  have hk_ne : k ≠ 0 := left_ne_zero_of_mul hξ_ne
  have hα₁C : (p.α₁ : ℂ) = (p.ell : ℂ) * (p.v₁ : ℂ) := by
    rw [TripleDeltaPotential.α₁_def]; push_cast; rfl
  have hξC : (ξ : ℂ) = (k : ℂ) * (p.ell : ℂ) := by dsimp [ξ]; push_cast; rfl
  have hTξ : transferEntry11 p k = (1 / (ξ : ℂ) ^ 2) *
      (-((Complex.I * (ξ : ℂ) - p.α₁) ^ 2) + (p.α₁ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * ξ)) := by
    rw [(transferEntry11_doubleBarrier_repair p (k : ℂ) hV₀ hV₁).1, repairedL315Rhs_def, hα₁C,
      show 4 * Complex.I * (k : ℂ) * (p.ell : ℂ) = 4 * Complex.I * (ξ : ℂ) by rw [hξC]; ring,
      hξC]
    field_simp [Complex.ofReal_ne_zero.mpr hk_ne, Complex.ofReal_ne_zero.mpr p.hℓ.ne', hv₁]; ring
  have hexp2 : Complex.exp (2 * Complex.I * (ξ : ℂ)) =
      (Real.cos (2 * ξ) : ℂ) + Complex.I * (Real.sin (2 * ξ) : ℂ) := by
    have h := Complex.exp_mul_I (2 * ξ : ℂ); push_cast at h ⊢; convert h using 2 <;> ring
  have hexp4 :
      Complex.exp (4 * Complex.I * (ξ : ℂ)) = Complex.exp (2 * Complex.I * (ξ : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hcsC : (ξ : ℂ) * (Real.cos (2 * ξ) : ℂ) = -(p.α₁ : ℂ) * (Real.sin (2 * ξ) : ℂ) := by
    exact_mod_cast hcs
  have hsq_lin : (Real.sin (2 * ξ) : ℂ) ^ 2 * (Complex.I * (ξ : ℂ) - p.α₁) ^ 2 =
      (ξ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * (ξ : ℂ)) := by
    have hlin : (Real.sin (2 * ξ) : ℂ) * (Complex.I * (ξ : ℂ) - p.α₁) =
        (ξ : ℂ) * Complex.exp (2 * Complex.I * (ξ : ℂ)) := by rw [hexp2]; linear_combination -hcsC
    rw [hexp4, ← mul_pow, hlin, mul_pow]
  have hpyth : (Real.sin (2 * ξ) : ℂ) ^ 2 + (Real.cos (2 * ξ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (2 * ξ)
  have hcs2 : (p.α₁ : ℂ) ^ 2 * (Real.sin (2 * ξ) : ℂ) ^ 2 =
      (ξ : ℂ) ^ 2 * (Real.cos (2 * ξ) : ℂ) ^ 2 := by
    linear_combination (-(p.α₁ : ℂ) * (Real.sin (2 * ξ) : ℂ) + (ξ : ℂ) * (Real.cos (2 * ξ) : ℂ)) *
      hcsC.symm
  have hTval : transferEntry11 p k = -Complex.exp (4 * Complex.I * (k * p.ell)) := by
    have hsinC : (Real.sin (2 * ξ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have hξCne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_ne
    rw [hTξ]; apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hξCne) (pow_ne_zero 2 hsinC))
    rw [show (ξ : ℂ) ^ 2 * (Real.sin (2 * ξ) : ℂ) ^ 2 * ((1 / (ξ : ℂ) ^ 2) *
        (-((Complex.I * (ξ : ℂ) - p.α₁) ^ 2) + (p.α₁ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * ξ))) =
        (Real.sin (2 * ξ) : ℂ) ^ 2 * (-((Complex.I * (ξ : ℂ) - p.α₁) ^ 2) +
          (p.α₁ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * ξ)) by
      rw [← mul_assoc, mul_comm ((ξ : ℂ) ^ 2), mul_assoc ((Real.sin (2 * ξ) : ℂ) ^ 2),
        one_div, mul_inv_cancel₀ (pow_ne_zero 2 hξCne), mul_one],
      show (ξ : ℂ) ^ 2 * (Real.sin (2 * ξ) : ℂ) ^ 2 *
        (-Complex.exp (4 * Complex.I * (k * p.ell))) =
        -(ξ : ℂ) ^ 2 * (Real.sin (2 * ξ) : ℂ) ^ 2 * Complex.exp (4 * Complex.I * ξ) by
      rw [← hξC]; ring]
    linear_combination -hsq_lin + Complex.exp (4 * Complex.I * ξ) * hcs2 +
      (ξ : ℂ) ^ 2 * Complex.exp (4 * Complex.I * ξ) * hpyth
  have hnorm : ‖transferEntry11 p k‖ = 1 := by
    rw [hTval, norm_neg, show 4 * Complex.I * ((k : ℂ) * p.ell) =
      Complex.I * ((4 * (k * p.ell) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  refine ⟨hk_ne, hTval, ?_, ?_⟩ <;> simp [hnorm]

/-! ### Section 5: General `V₀ ≠ 0`, Even-Parity Equation, and Appendix B -/

/-- Even-parity characteristic function `g(K) = (i K - v₀) e^{2 i K ℓ} + (i K + v₀)(1 - i K / v₁)`
whose roots are the even-parity Siegert eigenvalues (Sec. 2.2 L423, App. B). -/
def evenCharFn (p : TripleDeltaPotential) (K : ℂ) : ℂ :=
  (Complex.I * K - p.v₀) * Complex.exp (2 * Complex.I * K * p.ell) +
    (Complex.I * K + p.v₀) * (1 - Complex.I * K / p.v₁)

theorem evenCharFn_def (p : TripleDeltaPotential) (K : ℂ) :
    evenCharFn p K = (Complex.I * K - p.v₀) * Complex.exp (2 * Complex.I * K * p.ell) +
      (Complex.I * K + p.v₀) * (1 - Complex.I * K / p.v₁) := by rfl

/-- Dimensionless even-parity residual `(i ξ - η - α₀) e^{2 i ξ - 2 η} +
(i ξ - η + α₀)(1 - (i ξ - η)/α₁)` (`eq120`, `eq150`). -/
def evenCharDimless (α₀ α₁ ξ η : ℝ) : ℂ :=
  (Complex.I * ξ - η - α₀) * Complex.exp (2 * Complex.I * ξ - 2 * η) +
    (Complex.I * ξ - η + α₀) * (1 - (Complex.I * ξ - η) / α₁)

theorem evenCharDimless_def (α₀ α₁ ξ η : ℝ) :
    evenCharDimless α₀ α₁ ξ η = (Complex.I * ξ - η - α₀) * Complex.exp (2 * Complex.I * ξ - 2 * η) +
      (Complex.I * ξ - η + α₀) * (1 - (Complex.I * ξ - η) / α₁) := by rfl

/-- Density-plot diagnostic function `f(ξ, η) = log ‖evenCharDimless α₀ α₁ ξ η‖` (`eq150`,
Sec. 2.2 L437). -/
def densityPlotFn (α₀ α₁ ξ η : ℝ) : ℝ := Real.log ‖evenCharDimless α₀ α₁ ξ η‖

theorem densityPlotFn_def (α₀ α₁ ξ η : ℝ) :
    densityPlotFn α₀ α₁ ξ η = Real.log ‖evenCharDimless α₀ α₁ ξ η‖ := by rfl

/-- Odd-parity Siegert states (`ψ(0) = 0`) are independent of `V₀` (Sec. 2.2 L378): for any
`V₀ : ℝ`, any odd-parity root of `eqA120` gives a nontrivial solution of `DeltaMatchingConds`
with `A = 0` and annihilates `T₁₁`. -/
theorem odd_siegert_independent_of_V₀ (p : TripleDeltaPotential) {K : ℂ} (hV₁ : p.V₁ ≠ 0)
    (hK : K ≠ 0) (heq : Complex.exp (2 * Complex.I * K * p.ell) = 1 - Complex.I * K / p.v₁) :
    transferEntry11 p K = 0 ∧
      ∃ F C : ℂ, C ≠ 0 ∧ DeltaMatchingConds p K 0 (-C) F (-F) F (-F) C := by
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hfac :
      (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) + (Complex.I * K - p.v₁) = 0 := by
    rw [heq, mul_sub, mul_one, mul_div_cancel₀ _ hv₁]; ring
  refine ⟨by rw [transferEntry11_factor, hfac, mul_zero, zero_mul], ?_⟩
  obtain ⟨C, hC, hM⟩ :=
    parity_matching_of_eqA120 p (Or.inr rfl) hV₁ hK (Or.inr rfl) (by simpa using heq)
  exact ⟨1, C, hC, by simpa using hM⟩

/-- Even-parity reduction (`eq90`, `eq22c`, `eq24`, `eqA150`): for `A = 0, B = C, J = G, M = F`,
`DeltaMatchingConds` reduces to the three equations at `x = +ℓ` and `x = 0`, yielding `eq24` and
`eqA150`. -/
theorem even_siegert_eq24_eqA150 (p : TripleDeltaPotential) (K F G C : ℂ) :
    (DeltaMatchingConds p K 0 C G F F G C ↔
        (F * Complex.exp (Complex.I * K * p.ell) + G * Complex.exp (-Complex.I * K * p.ell) =
            C * Complex.exp (Complex.I * K * p.ell)) ∧
        (Complex.I * K * (F * Complex.exp (Complex.I * K * p.ell) -
              G * Complex.exp (-Complex.I * K * p.ell)) =
            Complex.I * C * K * Complex.exp (Complex.I * K * p.ell) -
              2 * (p.v₁ : ℂ) * C * Complex.exp (Complex.I * K * p.ell)) ∧
        (-Complex.I * K * (F - G) =
            Complex.I * K * (F - G) + 2 * (p.v₀ : ℂ) * (F + G))) ∧
      (DeltaMatchingConds p K 0 C G F F G C →
        (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) * F = (Complex.I * K - p.v₁) * G ∧
          (Complex.I * K + p.v₀) * F = (Complex.I * K - p.v₀) * G) := by
  refine ⟨?_, fun hM ↦ ?_⟩
  · rw [deltaMatchingConds_def]
    exact ⟨fun ⟨_, _, _, e4, e5, e6⟩ ↦ ⟨e5, by linear_combination e6 - (p.v₁ : ℂ) * e5,
        by linear_combination e4⟩,
      fun ⟨h5, h6, h0⟩ ↦ ⟨by linear_combination -h5, by linear_combination h6 + (p.v₁ : ℂ) * h5,
        by ring, by linear_combination h0, h5, by linear_combination h6 + (p.v₁ : ℂ) * h5⟩⟩
  · rcases (deltaMatchingConds_def p K 0 C G F F G C).mp hM with ⟨_, _, _, h0, h5, e6⟩
    have h6' : 2 * (p.v₁ : ℂ) * F * Complex.exp (Complex.I * K * p.ell) -
        2 * (Complex.I * K - p.v₁) * G * Complex.exp (-Complex.I * K * p.ell) = 0 := by
      linear_combination e6 - (Complex.I * K - p.v₁) * h5
    have he2 := exp_mul_eq_s (a := Complex.I * K * p.ell) (b := Complex.I * K * p.ell)
      (c := 2 * Complex.I * K * p.ell) (by ring)
    have he1 := exp_mul_eq_one_s (a := -Complex.I * K * p.ell)
      (b := Complex.I * K * p.ell) (by ring)
    have hstep : 2 * ((p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) * F -
        (Complex.I * K - p.v₁) * G) = 0 := by
      linear_combination congrArg (· * Complex.exp (Complex.I * K * p.ell)) h6' -
        2 * (p.v₁ : ℂ) * F * he2 + 2 * (Complex.I * K - p.v₁) * G * he1
    exact ⟨by linear_combination hstep / 2, by linear_combination -h0 / 2⟩

/-- Equivalence between nontrivial even-parity matching solutions and `evenCharFn p K = 0`
(Sec. 2.2 L423). -/
theorem even_siegert_char_iff (p : TripleDeltaPotential) {K : ℂ} (hV₁ : p.V₁ ≠ 0) :
    (∃ F G C : ℂ, (F ≠ 0 ∨ G ≠ 0) ∧ DeltaMatchingConds p K 0 C G F F G C) ↔
      evenCharFn p K = 0 := by
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hdiv : (p.v₁ : ℂ) * ((Complex.I * K + p.v₀) * (1 - Complex.I * K / p.v₁)) =
      (Complex.I * K + p.v₀) * (p.v₁ - Complex.I * K) := by
    rw [mul_left_comm, mul_sub, mul_one, mul_div_cancel₀ _ hv₁]
  constructor
  · rintro ⟨F, G, C, hnz, hM⟩
    rcases (even_siegert_eq24_eqA150 p K F G C).2 hM with ⟨h24, hA150⟩
    have hdet : (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) *
        (Complex.I * K - p.v₀) - (Complex.I * K - p.v₁) * (Complex.I * K + p.v₀) = 0 := by
      rcases hnz with hF | hG
      · exact (mul_eq_zero.mp (by linear_combination (Complex.I * K - p.v₀) * h24 -
          (Complex.I * K - p.v₁) * hA150 : F * _ = 0)).resolve_left hF
      · exact (mul_eq_zero.mp (by linear_combination (Complex.I * K + p.v₀) * h24 -
          (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) * hA150 : G * _ = 0)).resolve_left hG
    rw [evenCharFn_def]; apply mul_left_cancel₀ hv₁; rw [mul_zero, mul_add, hdiv]
    linear_combination hdet
  · intro hev; rw [evenCharFn_def] at hev
    have hdet : (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell) *
        (Complex.I * K - p.v₀) = (Complex.I * K - p.v₁) * (Complex.I * K + p.v₀) := by
      have hm := congrArg ((p.v₁ : ℂ) * ·) hev; rw [mul_add, hdiv, mul_zero] at hm
      linear_combination hm
    by_cases hcase : Complex.I * K - p.v₀ = 0 ∧ Complex.I * K - p.v₁ = 0
    · refine ⟨0, 1, Complex.exp (-2 * Complex.I * K * p.ell), Or.inr one_ne_zero, ?_⟩
      rw [(even_siegert_eq24_eqA150 p K 0 1 (Complex.exp (-2 * Complex.I * K * p.ell))).1]
      have hpm := exp_mul_eq_s (a := -2 * Complex.I * K * p.ell) (b := Complex.I * K * p.ell)
        (c := -Complex.I * K * p.ell) (by ring)
      refine ⟨by rw [zero_mul, zero_add, one_mul, hpm], ?_, by linear_combination 2 * hcase.1⟩
      simp only [zero_mul, zero_sub, one_mul]
      linear_combination -2 * Complex.exp (-Complex.I * K * p.ell) * hcase.2 -
        (Complex.I * K - 2 * (p.v₁ : ℂ)) * hpm
    · refine ⟨Complex.I * K - p.v₁, (p.v₁ : ℂ) * Complex.exp (2 * Complex.I * K * p.ell),
        Complex.I * K, Or.inr (mul_ne_zero hv₁ (Complex.exp_ne_zero _)), ?_⟩
      rw [(even_siegert_eq24_eqA150 p K _ _ (Complex.I * K)).1]
      have h2 := exp_mul_eq_s (a := 2 * Complex.I * K * p.ell) (b := -Complex.I * K * p.ell)
        (c := Complex.I * K * p.ell) (by ring)
      exact ⟨by linear_combination (p.v₁ : ℂ) * h2,
        by linear_combination -(Complex.I * K * (p.v₁ : ℂ)) * h2, by linear_combination 2 * hdet⟩

/-- Equivalence between `evenCharFn p K = 0` and the dimensionless `eq120` equation (Sec. 2.2
L427). -/
theorem evenCharFn_eq_zero_iff_eq120 (p : TripleDeltaPotential) (k κ : ℝ) (hV₁ : p.V₁ ≠ 0) :
    let K : ℂ := k + Complex.I * κ
    let ξ : ℝ := k * p.ell
    let η : ℝ := κ * p.ell
    evenCharFn p K = 0 ↔ evenCharDimless p.α₀ p.α₁ ξ η = 0 := by
  have hℓ : (p.ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hℓ.ne'
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hα₀ : (p.α₀ : ℂ) = p.ell * p.v₀ := by rw [TripleDeltaPotential.α₀_def]; push_cast; rfl
  have hα₁ : (p.α₁ : ℂ) = p.ell * p.v₁ := by rw [TripleDeltaPotential.α₁_def]; push_cast; rfl
  have hexp : 2 * Complex.I * ((k : ℂ) + Complex.I * κ) * p.ell =
      2 * Complex.I * ((k * p.ell : ℝ) : ℂ) - 2 * ((κ * p.ell : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * (κ : ℂ) * (p.ell : ℂ) * Complex.I_sq
  have hmul : (p.ell : ℂ) * (Complex.I * ((k : ℂ) + Complex.I * κ)) =
      Complex.I * ((k * p.ell : ℝ) : ℂ) - ((κ * p.ell : ℝ) : ℂ) := by
    push_cast; linear_combination (κ : ℂ) * (p.ell : ℂ) * Complex.I_sq
  have hdiv : Complex.I * ((k : ℂ) + Complex.I * κ) / p.v₁ =
      (Complex.I * ((k * p.ell : ℝ) : ℂ) - ((κ * p.ell : ℝ) : ℂ)) /
        ((p.ell : ℂ) * (p.v₁ : ℂ)) := by rw [← hmul]; field_simp [hℓ, hv₁]
  have hscaled : (p.ell : ℂ) * evenCharFn p (k + Complex.I * κ) =
      evenCharDimless p.α₀ p.α₁ (k * p.ell) (κ * p.ell) := by
    rw [evenCharFn_def, evenCharDimless_def, hα₀, hα₁, hexp, hdiv]
    linear_combination (Complex.exp (2 * Complex.I * ((k * p.ell : ℝ) : ℂ) -
        2 * ((κ * p.ell : ℝ) : ℂ)) + (1 - (Complex.I * ((k * p.ell : ℝ) : ℂ) -
          ((κ * p.ell : ℝ) : ℂ)) / ((p.ell : ℂ) * (p.v₁ : ℂ)))) * hmul
  dsimp only; rw [← hscaled, mul_eq_zero, or_iff_right hℓ]

/-- General-`V₀` parity dichotomy for `T₁₁ = 0`: when `V₁ ≠ 0` and `K ≠ 0`, `T₁₁ = 0` iff `K` is
either an odd-parity root of `eqA120` or an even-parity root of `evenCharFn`. -/
theorem transferEntry11_eq_zero_iff_parity (p : TripleDeltaPotential) {K : ℂ} (hV₁ : p.V₁ ≠ 0)
    (hK : K ≠ 0) : transferEntry11 p K = 0 ↔
      Complex.exp (2 * Complex.I * K * p.ell) = 1 - Complex.I * K / p.v₁ ∨ evenCharFn p K = 0 := by
  have hv₁ := v₁_complex_ne_zero p hV₁
  have hpre : -(Complex.I / K ^ 3) ≠ 0 := by simp [hK, Complex.I_ne_zero]
  have hdiv : (p.v₁ : ℂ) * ((Complex.I * K + p.v₀) * (1 - Complex.I * K / p.v₁)) =
      (Complex.I * K + p.v₀) * (p.v₁ - Complex.I * K) := by
    rw [mul_left_comm, mul_sub, mul_one, mul_div_cancel₀ _ hv₁]
  rw [transferEntry11_factor, mul_eq_zero, mul_eq_zero, or_iff_right hpre]
  constructor
  · rintro (hodd | hev)
    · left; apply eq_of_sub_eq_zero; apply mul_left_cancel₀ hv₁; rw [mul_zero]
      have hsub : (p.v₁ : ℂ) * (1 - Complex.I * K / p.v₁) = p.v₁ - Complex.I * K := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hv₁]
      linear_combination hodd - hsub
    · right; rw [evenCharFn_def]; apply mul_left_cancel₀ hv₁; rw [mul_zero, mul_add, hdiv]
      linear_combination hev
  · rintro (hodd | hev)
    · left; rw [hodd, mul_sub, mul_one, mul_div_cancel₀ _ hv₁]; ring
    · right; rw [evenCharFn_def] at hev
      have hm := congrArg ((p.v₁ : ℂ) * ·) hev; rw [mul_add, hdiv, mul_zero] at hm
      linear_combination hm

/-- Derivative of `evenCharFn p` at any `K : ℂ` (App. B). -/
theorem hasDerivAt_evenCharFn (p : TripleDeltaPotential) (K : ℂ) :
    HasDerivAt (evenCharFn p)
      (Complex.I * (Complex.exp (2 * Complex.I * K * p.ell) *
          (1 + 2 * p.ell * (Complex.I * K - p.v₀)) +
        ((1 - Complex.I * K / p.v₁) - (Complex.I * K + p.v₀) / p.v₁))) K := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.I * z - p.v₀) Complex.I K := by
    simpa using ((hasDerivAt_id K).const_mul Complex.I).sub_const (p.v₀ : ℂ)
  have hlin : HasDerivAt (fun z : ℂ ↦ 2 * Complex.I * z * p.ell) (2 * Complex.I * p.ell) K := by
    simpa [mul_assoc] using (((hasDerivAt_id K).const_mul (2 * Complex.I)).mul_const (p.ell : ℂ))
  have h3 : HasDerivAt (fun z : ℂ ↦ Complex.I * z + p.v₀) Complex.I K := by
    simpa using ((hasDerivAt_id K).const_mul Complex.I).add_const (p.v₀ : ℂ)
  have h4 : HasDerivAt (fun z : ℂ ↦ 1 - Complex.I * z / p.v₁) (-Complex.I / p.v₁) K := by
    simpa [neg_div] using (((hasDerivAt_id K).const_mul Complex.I).div_const (p.v₁ : ℂ)).const_sub 1
  convert (h1.mul ((Complex.hasDerivAt_exp (2 * Complex.I * K * p.ell)).comp K hlin)).add
    (h3.mul h4) using 1 <;> [ext z; skip]
  · rfl
  · dsimp only [Function.comp_def]; ring

theorem deriv_evenCharFn (p : TripleDeltaPotential) (K : ℂ) :
    deriv (evenCharFn p) K = Complex.I * (Complex.exp (2 * Complex.I * K * p.ell) *
      (1 + 2 * p.ell * (Complex.I * K - p.v₀)) +
      ((1 - Complex.I * K / p.v₁) - (Complex.I * K + p.v₀) / p.v₁)) :=
  (hasDerivAt_evenCharFn p K).deriv

/-- Second-order exceptional point of the even-parity Siegert spectrum: a double root where both
`evenCharFn p K = 0` and `deriv (evenCharFn p) K = 0` (`appB`, L2699--2705). -/
def IsExceptionalPoint (p : TripleDeltaPotential) (K : ℂ) : Prop :=
  evenCharFn p K = 0 ∧ deriv (evenCharFn p) K = 0

@[simp, grind =]
theorem isExceptionalPoint_iff (p : TripleDeltaPotential) (K : ℂ) :
    IsExceptionalPoint p K ↔ evenCharFn p K = 0 ∧ deriv (evenCharFn p) K = 0 := by rfl

/-- Polynomial elimination of `exp (2 i K ℓ)` at an exceptional point (`appB`). -/
theorem isExceptionalPoint_poly_elim (p : TripleDeltaPotential) {K : ℂ}
    (hEP : IsExceptionalPoint p K) :
    (Complex.I * K - p.v₀) * ((1 - Complex.I * K / p.v₁) - (Complex.I * K + p.v₀) / p.v₁) -
      (1 + 2 * p.ell * (Complex.I * K - p.v₀)) *
        (Complex.I * K + p.v₀) * (1 - Complex.I * K / p.v₁) = 0 := by
  rcases hEP with ⟨h0, h1⟩
  rw [evenCharFn_def] at h0
  rw [deriv_evenCharFn, mul_eq_zero, or_iff_right Complex.I_ne_zero] at h1
  linear_combination (Complex.I * K - p.v₀) * h1 - (1 + 2 * p.ell * (Complex.I * K - p.v₀)) * h0

/-- The origin `K = 0` is always a trivial zero of `evenCharFn`, and it is an exceptional double
root (`K = 0` crossing, `appB` L2706) iff `α₀ = 2 α₁ / (2 α₁ + 1)` (when `V₁ ≠ 0` and
`2 α₁ + 1 ≠ 0`). -/
theorem evenCharFn_zero (p : TripleDeltaPotential) : evenCharFn p 0 = 0 := by
  simp [evenCharFn_def]

theorem isExceptionalPoint_zero_iff (p : TripleDeltaPotential) (hV₁ : p.V₁ ≠ 0)
    (hden : 2 * p.α₁ + 1 ≠ 0) :
    IsExceptionalPoint p 0 ↔ p.α₀ = 2 * p.α₁ / (2 * p.α₁ + 1) := by
  have hv₁ : p.v₁ ≠ 0 := Complex.ofReal_ne_zero.mp (v₁_complex_ne_zero p hV₁)
  have hα₁_ne : p.α₁ ≠ 0 := by rw [TripleDeltaPotential.α₁_def]; exact mul_ne_zero p.hℓ.ne' hv₁
  rw [isExceptionalPoint_iff, deriv_evenCharFn, evenCharFn_zero]
  simp only [true_and, mul_zero, zero_mul, Complex.exp_zero, zero_sub, zero_div, sub_zero,
    zero_add, one_mul, mul_eq_zero, or_iff_right Complex.I_ne_zero]
  have hid : (1 : ℂ) + 2 * p.ell * -p.v₀ + (1 - p.v₀ / p.v₁) =
      ((2 - 2 * p.ell * p.v₀ - p.v₀ / p.v₁ : ℝ) : ℂ) := by push_cast; ring
  have hrel : p.α₁ * (2 - 2 * p.ell * p.v₀ - p.v₀ / p.v₁) =
      2 * p.α₁ - p.α₀ * (2 * p.α₁ + 1) := by
    rw [TripleDeltaPotential.α₀_def, TripleDeltaPotential.α₁_def]
    have hcan : p.ell * p.v₁ * (p.v₀ / p.v₁) = p.ell * p.v₀ := by
      rw [mul_assoc, mul_div_cancel₀ _ hv₁]
    linear_combination -hcan
  rw [hid, Complex.ofReal_eq_zero, ← mul_eq_zero_iff_left hα₁_ne, hrel, sub_eq_zero, eq_comm,
    eq_div_iff hden, eq_comm]

/-- At `α₁ = 1`, the `K = 0` bound-state crossing occurs strictly at `α₀ = 2 / 3` (`appB` L2706,
confirming the `α = 2/3` and `α₀ < 3/2` typos in the `figB1` caption). -/
theorem isExceptionalPoint_zero_alpha1_one_iff (p : TripleDeltaPotential) (hα₁ : p.α₁ = 1) :
    IsExceptionalPoint p 0 ↔ p.α₀ = 2 / 3 := by
  have hV₁ : p.V₁ ≠ 0 := fun h0 ↦ by
    have : p.α₁ = 0 := by simp [TripleDeltaPotential.α₁_def, TripleDeltaPotential.v₁_def, h0]
    linarith
  rw [isExceptionalPoint_zero_iff p hV₁ (by rw [hα₁]; norm_num), hα₁]; norm_num

/-- Non-vacuity of `IsExceptionalPoint` on the negative imaginary axis (`K = -i z` with `z > 0`,
matching the `figB1` collision near `α₀ ≈ 0.6598`, `η ≈ -0.1228` at `α₁ = 1`). -/
theorem exists_neg_imag_exceptionalPoint :
    ∃ (V₀ z : ℝ), 0 < V₀ ∧ 0 < z ∧ IsExceptionalPoint
      { m := 1, hbar := 1, ell := 1, V₀ := V₀, V₁ := 1,
        hm := zero_lt_one, hℏ := zero_lt_one, hℓ := zero_lt_one } (-Complex.I * z) := by
  let P : ℝ → ℝ := fun z ↦
    (Real.exp (2 * z) - 1 + z) * ((1 + 2 * z) * Real.exp (2 * z) + 1 - 2 * z) -
      z * (Real.exp (2 * z) + 1 - z) * (2 * Real.exp (2 * z) + 1)
  have hlo : P (1 / 10) ≤ 0 := by
    have hbd := Real.exp_bound (x := (1 / 5 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_ofNat, pow_zero, pow_one] at hbd
    have h1 := (abs_sub_le_iff.mp hbd).2; have h2 := (abs_sub_le_iff.mp hbd).1
    norm_num at h1 h2; dsimp [P]; rw [show (2 : ℝ) * (1 / 10) = 1 / 5 by norm_num]; nlinarith
  have hhi : 0 ≤ P (1 / 2) := by
    have he := Real.exp_one_gt_d9
    dsimp [P]; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; nlinarith
  rcases intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2) (by fun_prop) ⟨hlo, hhi⟩
    with ⟨z, hz, hPz⟩
  have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  let denom : ℝ := Real.exp (2 * z) - 1 + z
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith [Real.add_one_le_exp (2 * z)]
  let V₀ : ℝ := z * (Real.exp (2 * z) + 1 - z) / denom
  have hV₀_pos : 0 < V₀ := div_pos
    (mul_pos hz_pos (by linarith [Real.add_one_le_exp (2 * z)])) hdenom_pos
  let p : TripleDeltaPotential := ⟨1, 1, 1, V₀, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩
  refine ⟨V₀, z, hV₀_pos, hz_pos, ?_⟩
  change IsExceptionalPoint p (-Complex.I * z)
  rw [isExceptionalPoint_iff, evenCharFn_def, deriv_evenCharFn,
    show p.v₀ = V₀ by simp [TripleDeltaPotential.v₀_def, p],
    show p.v₁ = 1 by simp [TripleDeltaPotential.v₁_def, p], show (p.ell : ℂ) = 1 by simp [p]]
  have hIK : Complex.I * (-Complex.I * (z : ℂ)) = (z : ℂ) := by
    linear_combination -(z : ℂ) * Complex.I_sq
  have h2IK : 2 * Complex.I * (-Complex.I * (z : ℂ)) * 1 = ((2 * z : ℝ) : ℂ) := by
    rw [mul_one, mul_assoc 2, hIK]; push_cast; ring
  rw [hIK, h2IK]
  have hV₀_eq : V₀ * (Real.exp (2 * z) - 1 + z) = z * (Real.exp (2 * z) + 1 - z) :=
    div_mul_cancel₀ _ hdenom_pos.ne'
  have hC0 : (((z - V₀) * Real.exp (2 * z) + (z + V₀) * (1 - z) : ℝ) : ℂ) = 0 := by
    exact_mod_cast (by linarith : (z - V₀) * Real.exp (2 * z) + (z + V₀) * (1 - z) = 0)
  have hC1 : ((Real.exp (2 * z) * (1 + 2 * (z - V₀)) + (1 - z - (z + V₀)) : ℝ) : ℂ) = 0 := by
    exact_mod_cast (by apply mul_left_cancel₀ hdenom_pos.ne'; dsimp [P] at hPz; nlinarith :
      Real.exp (2 * z) * (1 + 2 * (z - V₀)) + (1 - z - (z + V₀)) = 0)
  push_cast at hC0 hC1
  exact ⟨by simpa [div_one] using hC0,
    by
      simp only [mul_one, div_one, mul_eq_zero, or_iff_right Complex.I_ne_zero]
      push_cast
      exact hC1⟩

/-- Parameter update replacing `V₀` in a `TripleDeltaPotential` configuration. -/
def withV₀ (p : TripleDeltaPotential) (V₀ : ℝ) : TripleDeltaPotential := { p with V₀ := V₀ }

@[simp] theorem withV₀_V₀ (p : TripleDeltaPotential) (V₀ : ℝ) : (withV₀ p V₀).V₀ = V₀ := by rfl
@[simp] theorem withV₀_v₁ (p : TripleDeltaPotential) (V₀ : ℝ) : (withV₀ p V₀).v₁ = p.v₁ := by
  simp [TripleDeltaPotential.v₁_def, withV₀]
@[simp] theorem withV₀_ell (p : TripleDeltaPotential) (V₀ : ℝ) : (withV₀ p V₀).ell = p.ell := by
  rfl

private lemma tendsto_withV₀_inv_zero (p : TripleDeltaPotential) :
    Tendsto (fun V₀ : ℝ ↦ ((withV₀ p V₀).v₀ : ℂ)⁻¹) atTop (𝓝 0) ∧
      ∀ᶠ V₀ in atTop, (withV₀ p V₀).v₀ ≠ 0 := by
  have hv₀_top : Tendsto (fun V₀ : ℝ ↦ (withV₀ p V₀).v₀) atTop atTop := by
    rw [show (fun V₀ : ℝ ↦ (withV₀ p V₀).v₀) = fun V₀ : ℝ ↦ V₀ * (p.m / p.hbar ^ 2) by
      ext V₀; simp [TripleDeltaPotential.v₀_def, withV₀]; ring]
    exact tendsto_id.atTop_mul_const (div_pos p.hm (pow_pos p.hℏ 2))
  have hinv_real : Tendsto (fun V₀ : ℝ ↦ (withV₀ p V₀).v₀⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hv₀_top
  exact ⟨by simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hinv_real,
    hv₀_top.eventually_ne_atTop 0⟩

private lemma evenCharFn_div_v₀_eq (p : TripleDeltaPotential) (K : ℂ) {V₀ : ℝ}
    (hv₀ : (withV₀ p V₀).v₀ ≠ 0) : evenCharFn (withV₀ p V₀) K / ((withV₀ p V₀).v₀ : ℂ) =
      (Complex.I * K * ((withV₀ p V₀).v₀ : ℂ)⁻¹ - 1) * Complex.exp (2 * Complex.I * K * p.ell) +
        (Complex.I * K * ((withV₀ p V₀).v₀ : ℂ)⁻¹ + 1) * (1 - Complex.I * K / p.v₁) := by
  have hv₀C : ((withV₀ p V₀).v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  rw [evenCharFn_def, withV₀_v₁, withV₀_ell]; field_simp [hv₀C]

/-- Large-`α₀` (`V₀ → +∞`) limit of the rescaled even-parity characteristic function: at fixed
`K`, `evenCharFn (withV₀ p V₀) K / v₀ → -exp(2 i K ℓ) + (1 - i K / v₁)` (`appB`, L2723). -/
theorem tendsto_evenCharFn_div_v₀_atTop (p : TripleDeltaPotential) (K : ℂ) :
    Tendsto (fun V₀ : ℝ ↦ evenCharFn (withV₀ p V₀) K / ((withV₀ p V₀).v₀ : ℂ))
      atTop (𝓝 (-Complex.exp (2 * Complex.I * K * p.ell) + (1 - Complex.I * K / p.v₁))) := by
  obtain ⟨hinv_zero, hne⟩ := tendsto_withV₀_inv_zero p
  refine Tendsto.congr' (Filter.EventuallyEq.symm
    (hne.mono fun _ hv₀ ↦ evenCharFn_div_v₀_eq p K hv₀)) ?_
  have h1 := (((tendsto_const_nhds (x := Complex.I * K)).mul hinv_zero).sub
    (tendsto_const_nhds (x := (1 : ℂ)))).mul_const (Complex.exp (2 * Complex.I * K * p.ell))
  have h2 := (((tendsto_const_nhds (x := Complex.I * K)).mul hinv_zero).add
    (tendsto_const_nhds (x := (1 : ℂ)))).mul_const (1 - Complex.I * K / (p.v₁ : ℂ))
  simpa using h1.add h2

/-- Any family of even-parity Siegert roots converging to `K₀` as `V₀ → +∞` converges to a root
of the odd-parity equation `eqA120` with the `+` sign (`appB`, L2723). -/
theorem even_siegert_root_limit_odd (p : TripleDeltaPotential) {K : ℝ → ℂ} {K₀ : ℂ}
    (hroots : ∀ᶠ V₀ in atTop, evenCharFn (withV₀ p V₀) (K V₀) = 0)
    (hlim : Tendsto K atTop (𝓝 K₀)) :
    Complex.exp (2 * Complex.I * K₀ * p.ell) = 1 - Complex.I * K₀ / p.v₁ := by
  obtain ⟨hinv_zero, hne⟩ := tendsto_withV₀_inv_zero p
  have hdiv_zero :
      Tendsto (fun V₀ : ℝ ↦ Complex.I * K V₀ * ((withV₀ p V₀).v₀ : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x := Complex.I)).mul (hlim.mul hinv_zero)
  have hq_lim : Tendsto (fun V₀ : ℝ ↦ evenCharFn (withV₀ p V₀) (K V₀) / ((withV₀ p V₀).v₀ : ℂ))
      atTop (𝓝 (-Complex.exp (2 * Complex.I * K₀ * p.ell) + (1 - Complex.I * K₀ / p.v₁))) := by
    refine Tendsto.congr' (Filter.EventuallyEq.symm (hne.mono fun V₀ hv₀ ↦ by
      change evenCharFn (withV₀ p V₀) (K V₀) / ((withV₀ p V₀).v₀ : ℂ) = _
      rw [evenCharFn_div_v₀_eq p (K V₀) hv₀])) ?_
    have h1 := (hdiv_zero.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_const_nhds (x := (2 * Complex.I : ℂ))).mul hlim).mul_const (p.ell : ℂ)))
    have h2 := (hdiv_zero.add (tendsto_const_nhds (x := (1 : ℂ)))).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub
        (((tendsto_const_nhds (x := Complex.I)).mul hlim).div_const (p.v₁ : ℂ)))
    simpa using h1.add h2
  have hq_const : Tendsto (fun V₀ : ℝ ↦ evenCharFn (withV₀ p V₀) (K V₀) / ((withV₀ p V₀).v₀ : ℂ))
      atTop (𝓝 0) := Tendsto.congr' (hroots.mono fun _ h ↦ by simp [h]) tendsto_const_nhds
  linear_combination -(tendsto_nhds_unique hq_lim hq_const)

/-! ### Section 6: Two-Sheet Riemann Energy Classification and Spatial Asymptotics -/

private lemma energy_eq_mul_sq (p : TripleDeltaPotential) (K : ℂ) :
    p.energy K = ((p.hbar ^ 2 / (2 * p.m) : ℝ) : ℂ) * K ^ 2 := by
  have hm : (p.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hm.ne'
  rw [TripleDeltaPotential.energy_apply]; push_cast; field_simp [hm]

theorem energy_re (p : TripleDeltaPotential) (K : ℂ) :
    (p.energy K).re = (p.hbar ^ 2 / (2 * p.m)) * (K.re ^ 2 - K.im ^ 2) := by
  rw [energy_eq_mul_sq, Complex.re_ofReal_mul, sq K, Complex.mul_re, ← sq, ← sq]

theorem energy_im (p : TripleDeltaPotential) (K : ℂ) :
    (p.energy K).im = (p.hbar ^ 2 / p.m) * (K.re * K.im) := by
  rw [energy_eq_mul_sq, Complex.im_ofReal_mul, sq K, Complex.mul_im]; ring

/-- Sign equivalence for the imaginary part of energy (`fig7(a)`--`(b)`). -/
theorem energy_im_neg_iff (p : TripleDeltaPotential) (K : ℂ) :
    (p.energy K).im < 0 ↔ K.re * K.im < 0 := by
  have hc : 0 < p.hbar ^ 2 / p.m := div_pos (pow_pos p.hℏ 2) p.hm
  rw [energy_im]; constructor <;> intro h <;> nlinarith

theorem energy_im_pos_iff (p : TripleDeltaPotential) (K : ℂ) :
    0 < (p.energy K).im ↔ 0 < K.re * K.im := by
  have hc : 0 < p.hbar ^ 2 / p.m := div_pos (pow_pos p.hℏ 2) p.hm
  rw [energy_im]; constructor <;> intro h <;> nlinarith

theorem energy_im_eq_zero_iff (p : TripleDeltaPotential) (K : ℂ) :
    (p.energy K).im = 0 ↔ K.re = 0 ∨ K.im = 0 := by
  have hc : p.hbar ^ 2 / p.m ≠ 0 := (div_pos (pow_pos p.hℏ 2) p.hm).ne'
  rw [energy_im, mul_eq_zero, or_iff_right hc, mul_eq_zero]

/-- Two-sheet Riemann energy classification (`subsec2-2`, L466--492, `fig7`):
* First Riemann sheet (`0 < K.im`): bound states (`K.re = 0`) lie on the negative real `E`-axis.
* Real `K`-axis (`K.im = 0`): scattering states lie on the nonnegative real `E`-axis (in
  particular, `K.re < 0, K.im = 0` gives `0 < (p.energy K).re`, clarifying the L482 slip).
* Second Riemann sheet (`K.im < 0`): resonant (`0 < K.re`) in `Im E < 0`, anti-resonant
  (`K.re < 0`) in `Im E > 0`, and anti-bound (`K.re = 0`, negative imaginary `K`-axis) on the
  negative real `E`-axis. -/
theorem riemann_sheet_classification (p : TripleDeltaPotential) (K : ℂ) :
    ((0 < K.im → (K.re = 0 ↔ (p.energy K).im = 0 ∧ (p.energy K).re < 0)) ∧
      (K.im = 0 → (p.energy K).im = 0 ∧ 0 ≤ (p.energy K).re ∧ (K.re < 0 → 0 < (p.energy K).re)) ∧
      (K.im < 0 → ((0 < K.re ↔ (p.energy K).im < 0) ∧ (K.re < 0 ↔ 0 < (p.energy K).im) ∧
        (K.re = 0 ↔ (p.energy K).im = 0 ∧ (p.energy K).re < 0)))) := by
  have hc : 0 < p.hbar ^ 2 / (2 * p.m) := div_pos (pow_pos p.hℏ 2) (mul_pos two_pos p.hm)
  refine ⟨fun hKim ↦ ?_, fun hKim ↦ ?_, fun hKim ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [energy_im_eq_zero_iff, energy_re]
    exact ⟨fun h ↦ ⟨Or.inl h, by rw [h]; nlinarith [sq_pos_of_pos hKim]⟩,
      fun ⟨h, _⟩ ↦ h.elim id fun him ↦ absurd him hKim.ne'⟩
  · rw [energy_im, energy_re, hKim]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
      true_and]
    exact ⟨mul_nonneg hc.le (sq_nonneg _), fun h ↦ mul_pos hc (sq_pos_of_neg h)⟩
  · rw [energy_im_neg_iff]; constructor <;> intro h <;> nlinarith
  · rw [energy_im_pos_iff]; constructor <;> intro h <;> nlinarith
  · rw [energy_im_eq_zero_iff, energy_re]
    exact ⟨fun h ↦ ⟨Or.inl h, by rw [h]; nlinarith [sq_pos_of_neg hKim]⟩,
      fun ⟨h, _⟩ ↦ h.elim id fun him ↦ absurd him hKim.ne⟩

/-- Spatial norm decay of bound states (`Im K > 0`, L472) and exponential divergence of
second-sheet Siegert states (`Im K < 0`, L477) as `x → ±∞`. -/
theorem siegert_spatial_asymptotics (K B C : ℂ) :
    (0 < K.im →
      Tendsto (fun x : ℝ ↦ ‖C * Complex.exp (Complex.I * K * x)‖) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ ‖B * Complex.exp (-Complex.I * K * x)‖) atBot (𝓝 0)) ∧
    (K.im < 0 →
      (C ≠ 0 → Tendsto (fun x : ℝ ↦ ‖C * Complex.exp (Complex.I * K * x)‖) atTop atTop) ∧
      (B ≠ 0 → Tendsto (fun x : ℝ ↦ ‖B * Complex.exp (-Complex.I * K * x)‖) atBot atTop)) := by
  simp_rw [show ∀ x : ℝ, ‖C * Complex.exp (Complex.I * K * x)‖ = ‖C‖ * Real.exp ((-K.im) * x) by
      intro x; rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re],
    show ∀ x : ℝ, ‖B * Complex.exp (-Complex.I * K * x)‖ = ‖B‖ * Real.exp (K.im * x) by
      intro x; rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re]]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun hC ↦ ?_, fun hB ↦ ?_⟩⟩
  · simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr h)).mpr tendsto_id)).const_mul ‖C‖
  · simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos h).mpr tendsto_id)).const_mul ‖B‖
  · exact (Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (neg_pos.mpr h)).mpr tendsto_id)).const_mul_atTop
      (norm_pos_iff.mpr hC)
  · exact (Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_neg h).mpr tendsto_id)).const_mul_atTop (norm_pos_iff.mpr hB)

end

end Papers.arxiv_2602_14105
