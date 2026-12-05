module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang and Juan Peypouquet,
   "Accelerated Backward Forward Method for Convex Optimization", arXiv:2604.26420 (2026),
   https://arxiv.org/abs/2604.26420v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_26420.Estimates

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Accelerated Backward Forward Method: Linear Convergence for Strongly Convex Objectives

Linear convergence rate analysis of the constant-momentum accelerated backward-forward (`ABF`)
method when the smooth part `f : H → ℝ` is `μ`-strongly convex (`0 < μ`) and `L`-smooth, from
Section 6 of Zepeng Wang and Juan Peypouquet, *Accelerated Backward Forward Method for Convex
Optimization* (`arXiv:2604.26420`).

## Main declarations

* `Papers.arxiv_2604_26420.quadratic_inner_nonneg`: nonnegativity of positive semidefinite
  two-vector quadratic forms `a * ‖ξ‖ ^ 2 + b * ⟪ξ, ζ⟫_ℝ + c * ‖ζ‖ ^ 2` when `0 ≤ a`, `0 ≤ c`, and
  `b ^ 2 ≤ 4 * a * c`.
* `Papers.arxiv_2604_26420.abfStrongConvexTheta`,
  `Papers.arxiv_2604_26420.abfStrongConvexLambda`: constant-momentum parameters `θ = √(μ * s)`
  and `λ_{k + 1} = (1 - θ) / (1 + θ)`.
* `Papers.arxiv_2604_26420.abfStrongConvexR`, `Papers.arxiv_2604_26420.abfStrongConvexEnergy`,
  `Papers.arxiv_2604_26420.abfStrongConvexR_eq_norm_sq`,
  `Papers.arxiv_2604_26420.abfStrongConvexR_nonneg`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_nonneg`,
  `Papers.arxiv_2604_26420.sub_le_abfStrongConvexEnergy`: Lyapunov energy sequence `E_k` and its
  quadratic remainder `R_k`.
* `Papers.arxiv_2604_26420.abfStrongConvexEnergy_succ_le`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_le_pow_mul`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_zero_le`: geometric contraction
  `E_{k + 1} ≤ (1 - θ) * E_k` and initial energy bound.
* `Papers.arxiv_2604_26420.abf_strongConvex_rate`,
  `Papers.arxiv_2604_26420.abf_strongConvex_rate_step_inv_L`: accelerated linear convergence rate
  `O((1 - √(μ * s)) ^ k)` and `O((1 - √(μ / L)) ^ k)` at `s = 1 / L`.

## Source correspondence

Read against `main.tex` (lines 593–712):

* `\label{E: E_k_SC}` and Remark (lines 597–608):
  `Papers.arxiv_2604_26420.abfStrongConvexR`, `Papers.arxiv_2604_26420.abfStrongConvexEnergy`,
  `Papers.arxiv_2604_26420.abfStrongConvexR_eq_norm_sq`,
  `Papers.arxiv_2604_26420.abfStrongConvexR_nonneg`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_nonneg`,
  `Papers.arxiv_2604_26420.sub_le_abfStrongConvexEnergy`.
* `\label{Lem: quadratic_positive}` (lines 613–619):
  `Papers.arxiv_2604_26420.quadratic_inner_nonneg`.
* Unlabelled Theorem and Remark in Section 6 (lines 624–712):
  `Papers.arxiv_2604_26420.abfStrongConvexTheta`,
  `Papers.arxiv_2604_26420.abfStrongConvexLambda`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_succ_le`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_le_pow_mul`,
  `Papers.arxiv_2604_26420.abfStrongConvexEnergy_zero_le`,
  `Papers.arxiv_2604_26420.abf_strongConvex_rate`,
  `Papers.arxiv_2604_26420.abf_strongConvex_rate_step_inv_L`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_26420

/-! ### Quadratic two-vector inner product inequality -/

section QuadraticLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `0 ≤ a`, `0 ≤ c`, and `b ^ 2 ≤ 4 * a * c`, then
`0 ≤ a * ‖ξ‖ ^ 2 + b * ⟪ξ, ζ⟫_ℝ + c * ‖ζ‖ ^ 2` for every `ξ, ζ : H`. -/
theorem quadratic_inner_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ 4 * a * c)
    (ξ ζ : H) :
    0 ≤ a * ‖ξ‖ ^ 2 + b * ⟪ξ, ζ⟫_ℝ + c * ‖ζ‖ ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_zero : b = 0 := by nlinarith
    rw [hb_zero, zero_mul, zero_mul, zero_add, zero_add]
    positivity
  · have ha_ne : a ≠ 0 := ha_pos.ne'
    have hdisc : 0 ≤ 4 * a * c - b ^ 2 := sub_nonneg.2 hb
    have hterm1 : 0 ≤ a * ‖ξ + (b / (2 * a)) • ζ‖ ^ 2 := by positivity
    have hterm2 : 0 ≤ (4 * a * c - b ^ 2) / (4 * a) * ‖ζ‖ ^ 2 := by positivity
    have hexp :
        a * ‖ξ + (b / (2 * a)) • ζ‖ ^ 2 + (4 * a * c - b ^ 2) / (4 * a) * ‖ζ‖ ^ 2 =
          a * ‖ξ‖ ^ 2 + b * ⟪ξ, ζ⟫_ℝ + c * ‖ζ‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      ring
    linarith

end QuadraticLemma

/-! ### Constant-momentum parameters and Lyapunov energy for strongly convex `ABF` -/

section ParametersAndEnergy

/-- Decay parameter `θ = √(μ * s)` for strongly convex `ABF`. -/
def abfStrongConvexTheta (μ s : ℝ) : ℝ :=
  Real.sqrt (μ * s)

/-- Defining formula for `abfStrongConvexTheta`. -/
theorem abfStrongConvexTheta_def (μ s : ℝ) :
    abfStrongConvexTheta μ s = Real.sqrt (μ * s) :=
  rfl

/-- Constant momentum sequence `λ_{k + 1} = (1 - θ) / (1 + θ)` with `θ = √(μ * s)`. -/
def abfStrongConvexLambda (μ s : ℝ) (_ : ℕ) : ℝ :=
  (1 - abfStrongConvexTheta μ s) / (1 + abfStrongConvexTheta μ s)

/-- Defining formula for `abfStrongConvexLambda`. -/
theorem abfStrongConvexLambda_def (μ s : ℝ) (k : ℕ) :
    abfStrongConvexLambda μ s k =
      (1 - abfStrongConvexTheta μ s) / (1 + abfStrongConvexTheta μ s) :=
  rfl

/-- Strict positivity `0 < abfStrongConvexTheta μ s` when `0 < μ` and `0 < s`. -/
theorem abfStrongConvexTheta_pos {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    0 < abfStrongConvexTheta μ s :=
  Real.sqrt_pos.2 (mul_pos hμ hs)

/-- Upper bound `abfStrongConvexTheta μ s ≤ 1` when `μ * s ≤ 1`. -/
theorem abfStrongConvexTheta_le_one {μ s : ℝ} (hμs : μ * s ≤ 1) :
    abfStrongConvexTheta μ s ≤ 1 :=
  Real.sqrt_le_one.2 hμs

/-- Quadratic identity `abfStrongConvexTheta μ s ^ 2 = μ * s` when `0 ≤ μ` and `0 ≤ s`. -/
theorem abfStrongConvexTheta_sq {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) :
    abfStrongConvexTheta μ s ^ 2 = μ * s :=
  Real.sq_sqrt (mul_nonneg hμ hs)

/-- Nonnegativity of `abfStrongConvexLambda μ s k` when `μ * s ≤ 1`. -/
theorem abfStrongConvexLambda_nonneg {μ s : ℝ} (hμs : μ * s ≤ 1) (k : ℕ) :
    0 ≤ abfStrongConvexLambda μ s k := by
  have hθ_nonneg : 0 ≤ abfStrongConvexTheta μ s := Real.sqrt_nonneg _
  have hθ_le : abfStrongConvexTheta μ s ≤ 1 := abfStrongConvexTheta_le_one hμs
  rw [abfStrongConvexLambda_def]
  exact div_nonneg (sub_nonneg.2 hθ_le) (by linarith)

/-- Strict upper bound `abfStrongConvexLambda μ s k < 1` when `0 < μ` and `0 < s`. -/
theorem abfStrongConvexLambda_lt_one {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) (k : ℕ) :
    abfStrongConvexLambda μ s k < 1 := by
  have hθ_pos : 0 < abfStrongConvexTheta μ s := abfStrongConvexTheta_pos hμ hs
  rw [abfStrongConvexLambda_def, div_lt_one (by linarith)]
  linarith

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic remainder term `R_k` in the strongly convex Lyapunov energy `E_k`. -/
def abfStrongConvexR (s θ : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  ‖y (k + 1) - y k‖ ^ 2 / (2 * s * (1 + θ)) +
    θ / (s * (1 + θ)) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
    θ ^ 2 * ‖x k - xStar‖ ^ 2 / (2 * s * (1 + θ))

/-- Defining formula for `abfStrongConvexR`. -/
theorem abfStrongConvexR_def (s θ : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) :
    abfStrongConvexR s θ x y xStar k =
      ‖y (k + 1) - y k‖ ^ 2 / (2 * s * (1 + θ)) +
        θ / (s * (1 + θ)) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
        θ ^ 2 * ‖x k - xStar‖ ^ 2 / (2 * s * (1 + θ)) :=
  rfl

/-- Sum-of-squares factorization
`abfStrongConvexR s θ x y xStar k = ‖(y (k + 1) - y k) + θ • (x k - xStar)‖ ^ 2 / (2 * s * (1 + θ))`
whenever `s ≠ 0` and `1 + θ ≠ 0`. -/
theorem abfStrongConvexR_eq_norm_sq {s θ : ℝ} (hs : s ≠ 0) (h1θ : 1 + θ ≠ 0)
    (x y : ℕ → H) (xStar : H) (k : ℕ) :
    abfStrongConvexR s θ x y xStar k =
      ‖(y (k + 1) - y k) + θ • (x k - xStar)‖ ^ 2 / (2 * s * (1 + θ)) := by
  rw [abfStrongConvexR_def, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

/-- Nonnegativity of `abfStrongConvexR s θ x y xStar k` when `0 < s` and `0 ≤ θ`. -/
theorem abfStrongConvexR_nonneg {s θ : ℝ} (hs : 0 < s) (hθ : 0 ≤ θ)
    (x y : ℕ → H) (xStar : H) (k : ℕ) :
    0 ≤ abfStrongConvexR s θ x y xStar k := by
  rw [abfStrongConvexR_eq_norm_sq hs.ne' (by linarith)]
  positivity

/-- Strongly convex Lyapunov energy sequence `E_k` for `ABF`. -/
def abfStrongConvexEnergy (f : H → ℝ) (gradF : H → H) (g : H → EReal)
    (s θ : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) (x y z : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  (compositeObj f g (x k) - compositeObj f g xStar) +
    θ / (1 + θ) * abfEta g s γ₀ lam x z xStar k +
    θ / (1 + θ) * abfPsi f gradF x xStar k +
    abfStrongConvexR s θ x y xStar k

/-- Defining formula for `abfStrongConvexEnergy`. -/
theorem abfStrongConvexEnergy_def (f : H → ℝ) (gradF : H → H) (g : H → EReal)
    (s θ : ℝ) (γ₀ : ℝ≥0) (lam : ℕ → ℝ) (x y z : ℕ → H) (xStar : H) (k : ℕ) :
    abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar k =
      (compositeObj f g (x k) - compositeObj f g xStar) +
        θ / (1 + θ) * abfEta g s γ₀ lam x z xStar k +
        θ / (1 + θ) * abfPsi f gradF x xStar k +
        abfStrongConvexR s θ x y xStar k :=
  rfl

/-- Objective suboptimality is bounded above by `abfStrongConvexEnergy` when `0 < s`, `0 ≤ θ`,
`0 ≤ abfEta`, and `0 ≤ abfPsi`. -/
theorem sub_le_abfStrongConvexEnergy {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {s θ : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {k : ℕ}
    (hs : 0 < s) (hθ : 0 ≤ θ)
    (heta : 0 ≤ abfEta g s γ₀ lam x z xStar k)
    (hpsi : 0 ≤ abfPsi f gradF x xStar k) :
    compositeObj f g (x k) - compositeObj f g xStar ≤
      abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar k := by
  rw [abfStrongConvexEnergy_def]
  have hR : 0 ≤ abfStrongConvexR s θ x y xStar k := abfStrongConvexR_nonneg hs hθ x y xStar k
  have h1 : 0 ≤ θ / (1 + θ) * abfEta g s γ₀ lam x z xStar k := by positivity
  have h2 : 0 ≤ θ / (1 + θ) * abfPsi f gradF x xStar k := by positivity
  linarith

/-- Nonnegativity of `abfStrongConvexEnergy` when `xStar` minimizes `erealCompositeObj f g`. -/
theorem abfStrongConvexEnergy_nonneg [CompleteSpace H] {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {s θ : ℝ} {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ w, HasFDerivAt f (innerSL ℝ (gradF w)) w)
    (hs : 0 < s) (hθ : 0 ≤ θ) (hγ₀ : 0 < γ₀) (hlam : ∀ j, 0 ≤ lam j)
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    0 ≤ abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar k := by
  have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
  have hgxk : g (x k) ≠ ⊤ := hseq.g_apply_ne_top hg hlsc hconv hγ₀ hs hlam k
  have hF : 0 ≤ compositeObj f g (x k) - compositeObj f g xStar :=
    sub_nonneg.2 (compositeObj_le_compositeObj_of_isMinOn hg hmin hgxk)
  have heta := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
  have hpsi := abfPsi_nonneg hf_conv x xStar k (hf_deriv (x k))
  exact hF.trans (sub_le_abfStrongConvexEnergy hs hθ heta hpsi)

end Energy

end ParametersAndEnergy

/-! ### Geometric energy contraction and linear convergence rate -/

section LinearConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma abfStrongConvexEnergy_succ_le_of_nontrivial [CompleteSpace H] [Nontrivial H]
    {μ L s : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀)
    (hseq : IsAbfSeq gradF g s γ₀ (abfStrongConvexLambda μ s) x y z)
    {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
        (abfStrongConvexLambda μ s) x y z xStar (k + 1) ≤
      (1 - abfStrongConvexTheta μ s) *
        abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
          (abfStrongConvexLambda μ s) x y z xStar k := by
  set θ := abfStrongConvexTheta μ s
  set lam := abfStrongConvexLambda μ s
  have hmL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
  have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
  have hμs_le : μ * s ≤ 1 := by nlinarith
  have hθ_pos : 0 < θ := abfStrongConvexTheta_pos hμ hs
  have hθ_le : θ ≤ 1 := abfStrongConvexTheta_le_one hμs_le
  have hθ_sq : θ ^ 2 = μ * s := abfStrongConvexTheta_sq hμ.le hs.le
  have hlam : ∀ j, 0 ≤ lam j := abfStrongConvexLambda_nonneg hμs_le
  have hs_ne : s ≠ 0 := hs.ne'
  have h1θ_pos : 0 < 1 + θ := by linarith
  have h1θ_ne : 1 + θ ≠ 0 := h1θ_pos.ne'
  have hlam_val : lam k = (1 - θ) / (1 + θ) := rfl
  have h1lam_val : 1 + lam k = 2 / (1 + θ) := by
    rw [hlam_val]
    field_simp
    ring
  have hgap_mul := compositeObj_succ_sub_mul_le hμ.le hL hf hsmooth hg hlsc hconv hs hsL
    hγ₀ hlam hseq k
  rw [← hθ_sq] at hgap_mul
  have hgap :
      (1 - θ) * (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) +
          1 / (2 * s * (1 + θ)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
          (1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2 ≤
        -(1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2 -
          (1 - θ) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
          (1 - θ) ^ 2 / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
    have hdiv := div_le_div_of_nonneg_right hgap_mul h1θ_pos.le
    have hlhs :
        (1 - θ ^ 2) * (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) / (1 + θ) =
          (1 - θ) * (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) := by
      field_simp
      ring
    have hrhs :
        (-(1 / (2 * s)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
            (1 - θ ^ 2) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
            (1 - θ ^ 2) * (lam k / s) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) / (1 + θ) =
          -(1 / (2 * s * (1 + θ))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
            (1 - θ) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
            (1 - θ) ^ 2 / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
      rw [hlam_val]
      field_simp
      ring
    rw [hlhs, hrhs] at hdiv
    have hneg1 : -(1 / (2 * s * (1 + θ))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 =
        -(1 / (2 * s * (1 + θ)) * ‖y (k + 2) - y (k + 1)‖ ^ 2) := by ring
    have hneg2 : -(1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2 =
        -((1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2) := by ring
    linarith
  have hval_raw :=
    compositeObj_succ_sub_add_eta_psi_le (f := f) hg hlsc hconv hs hγ₀ hlam hseq xStar k
  have hkey := inner_y_succ_sub_ge hsmooth hs hsL hseq xStar k
  have hval :
      θ * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) +
          2 * θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) -
          θ * (1 - θ) / (1 + θ) * abfEta g s γ₀ lam x z xStar k +
          θ / (1 + θ) * abfPsi f gradF x xStar (k + 1) -
          θ * (1 - θ) / (1 + θ) * abfPsi f gradF x xStar k +
          θ / (s * (1 + θ)) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ -
          θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
          θ ^ 2 / (2 * s * (1 + θ)) * ‖x (k + 1) - xStar‖ ^ 2 -
          θ ^ 2 * (1 - θ) / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2 ≤
        θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ +
          θ ^ 3 / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2 -
          θ / (1 + θ) * abfPsi f gradF x xStar k := by
    have hmul_val := mul_le_mul_of_nonneg_left hval_raw hθ_pos.le
    have hmul_key := mul_le_mul_of_nonneg_left hkey
      (by positivity : 0 ≤ θ ^ 2 / (s * (1 + θ)))
    have hsplit_inner :
        ⟪y (k + 1) - y k, x (k + 1) - xStar⟫_ℝ =
          ⟪y (k + 1) - y k, x k - xStar⟫_ℝ + ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
      rw [← inner_add_right, show (x k - xStar) + (x (k + 1) - x k) = x (k + 1) - xStar by abel]
    rw [h1lam_val, hlam_val, hsplit_inner] at hmul_val
    have hcoeff_y2 :
        -(θ * (-(1 / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ)) =
          (θ / (s * (1 + θ)) + θ ^ 2 / (s * (1 + θ))) *
            ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ := by
      field_simp
    have hcoeff_eta1 : θ * (2 / (1 + θ)) = 2 * θ / (1 + θ) := by ring
    have hcoeff_eta0 : θ * ((1 - θ) / (1 + θ)) = θ * (1 - θ) / (1 + θ) := by ring
    have hcoeff_y1 : θ * ((1 - θ) / (1 + θ) / s) = θ * (1 - θ) / (s * (1 + θ)) := by
      field_simp
    have hcoeff_psi :
        θ - θ ^ 2 / (s * (1 + θ)) * s = θ / (1 + θ) := by
      field_simp
      ring
    have hcoeff_x1 :
        θ ^ 2 / (s * (1 + θ)) * (1 / 2) = θ ^ 2 / (2 * s * (1 + θ)) := by
      field_simp
    have hcoeff_x0 :
        θ ^ 2 / (s * (1 + θ)) * (1 / 2) =
          θ ^ 2 * (1 - θ) / (2 * s * (1 + θ)) + θ ^ 3 / (2 * s * (1 + θ)) := by
      field_simp
      ring
    have hcoeff_psi0 :
        θ ^ 2 / (s * (1 + θ)) * s =
          θ / (1 + θ) - θ * (1 - θ) / (1 + θ) := by
      field_simp
      ring
    have hmul_val_d :
        θ * compositeObj f g (x (k + 1)) - θ * compositeObj f g xStar +
          (2 * θ / (1 + θ)) * abfEta g s γ₀ lam x z xStar (k + 1) -
          (θ * (1 - θ) / (1 + θ)) * abfEta g s γ₀ lam x z xStar k +
          θ * abfPsi f gradF x xStar (k + 1) ≤
        -(θ / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
          (θ * (1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
          (θ * (1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
      linarith [show θ * (compositeObj f g (x (k + 1)) - compositeObj f g xStar +
            2 / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) -
            (1 - θ) / (1 + θ) * abfEta g s γ₀ lam x z xStar k +
            abfPsi f gradF x xStar (k + 1)) =
          θ * compositeObj f g (x (k + 1)) - θ * compositeObj f g xStar +
            (2 * θ / (1 + θ)) * abfEta g s γ₀ lam x z xStar (k + 1) -
            (θ * (1 - θ) / (1 + θ)) * abfEta g s γ₀ lam x z xStar k +
            θ * abfPsi f gradF x xStar (k + 1) by ring,
        show θ * (-(1 / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
            (1 - θ) / (1 + θ) / s * (⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
              ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ)) =
          -(θ / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
            (θ * (1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
            (θ * (1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ by
          field_simp
          ring]
    have hmul_key_d :
        (θ ^ 2 / (2 * s * (1 + θ))) * ‖x (k + 1) - xStar‖ ^ 2 -
          (θ ^ 2 / (2 * s * (1 + θ))) * ‖x k - xStar‖ ^ 2 -
          (θ ^ 2 / (s * (1 + θ)) * s) * abfPsi f gradF x xStar (k + 1) +
          (θ ^ 2 / (s * (1 + θ)) * s) * abfPsi f gradF x xStar k ≤
        (θ ^ 2 / (s * (1 + θ))) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ := by
      linarith [show θ ^ 2 / (s * (1 + θ)) * (1 / 2 * ‖x (k + 1) - xStar‖ ^ 2 -
            1 / 2 * ‖x k - xStar‖ ^ 2 - s * abfPsi f gradF x xStar (k + 1) +
            s * abfPsi f gradF x xStar k) =
          (θ ^ 2 / (2 * s * (1 + θ))) * ‖x (k + 1) - xStar‖ ^ 2 -
            (θ ^ 2 / (2 * s * (1 + θ))) * ‖x k - xStar‖ ^ 2 -
            (θ ^ 2 / (s * (1 + θ)) * s) * abfPsi f gradF x xStar (k + 1) +
            (θ ^ 2 / (s * (1 + θ)) * s) * abfPsi f gradF x xStar k by
          field_simp]
    have hsum_d := add_le_add hmul_val_d hmul_key_d
    have hlhs_rearr :
        (θ * compositeObj f g (x (k + 1)) - θ * compositeObj f g xStar +
            (2 * θ / (1 + θ)) * abfEta g s γ₀ lam x z xStar (k + 1) -
            (θ * (1 - θ) / (1 + θ)) * abfEta g s γ₀ lam x z xStar k +
            θ * abfPsi f gradF x xStar (k + 1)) +
          ((θ ^ 2 / (2 * s * (1 + θ))) * ‖x (k + 1) - xStar‖ ^ 2 -
            (θ ^ 2 / (2 * s * (1 + θ))) * ‖x k - xStar‖ ^ 2 -
            (θ ^ 2 / (s * (1 + θ)) * s) * abfPsi f gradF x xStar (k + 1) +
            (θ ^ 2 / (s * (1 + θ)) * s) * abfPsi f gradF x xStar k) =
        (θ * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) +
            2 * θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) -
            θ * (1 - θ) / (1 + θ) * abfEta g s γ₀ lam x z xStar k +
            θ / (1 + θ) * abfPsi f gradF x xStar (k + 1) -
            θ * (1 - θ) / (1 + θ) * abfPsi f gradF x xStar k +
            θ ^ 2 / (2 * s * (1 + θ)) * ‖x (k + 1) - xStar‖ ^ 2 -
            θ ^ 2 * (1 - θ) / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2) +
          (θ / (1 + θ) * abfPsi f gradF x xStar k -
            θ ^ 3 / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2) := by
      set F1 := compositeObj f g (x (k + 1))
      set Fs := compositeObj f g xStar
      set E1 := abfEta g s γ₀ lam x z xStar (k + 1)
      set E0 := abfEta g s γ₀ lam x z xStar k
      set P1 := abfPsi f gradF x xStar (k + 1)
      set P0 := abfPsi f gradF x xStar k
      set X1 := ‖x (k + 1) - xStar‖ ^ 2
      set X0 := ‖x k - xStar‖ ^ 2
      field_simp
      ring
    have hrhs_rearr :
        (-(θ / s) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ +
            (θ * (1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
            (θ * (1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) +
          (θ ^ 2 / (s * (1 + θ))) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ =
        -(θ / (s * (1 + θ)) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ -
            θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ) +
          θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ := by
      set I2 := ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ
      set I1 := ⟪y (k + 1) - y k, x k - xStar⟫_ℝ
      set Id := ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ
      field_simp
      ring
    rw [hlhs_rearr, hrhs_rearr] at hsum_d
    linarith
  have hquad := quadratic_inner_nonneg
    (a := (1 - θ) / (2 * s * (1 + θ)))
    (b := -((1 - θ) / (s * (1 + θ))))
    (c := (1 - θ) / (2 * s))
    (by have : 0 ≤ 1 - θ := sub_nonneg.2 hθ_le; positivity)
    (by have : 0 ≤ 1 - θ := sub_nonneg.2 hθ_le; positivity)
    (by
      have hdisc :
          4 * ((1 - θ) / (2 * s * (1 + θ))) * ((1 - θ) / (2 * s)) -
            (-((1 - θ) / (s * (1 + θ)))) ^ 2 =
          θ * (1 - θ) ^ 2 / (s ^ 2 * (1 + θ) ^ 2) := by
        field_simp
        ring
      have hnonneg : 0 ≤ θ * (1 - θ) ^ 2 / (s ^ 2 * (1 + θ) ^ 2) := by positivity
      linarith)
    (y (k + 1) - y k) (x (k + 1) - x k)
  have heta_succ : 0 ≤ abfEta g s γ₀ lam x z xStar (k + 1) :=
    abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar (k + 1)
  have hpsi_lb : μ / 2 * ‖x k - xStar‖ ^ 2 ≤ abfPsi f gradF x xStar k :=
    half_mul_norm_sq_le_abfPsi hf x xStar k (hsmooth.hasFDerivAt (x k))
  have hpsi_scaled :
      θ ^ 3 / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2 ≤
        θ / (1 + θ) * abfPsi f gradF x xStar k := by
    have hmul := mul_le_mul_of_nonneg_left hpsi_lb (by positivity : 0 ≤ θ / (1 + θ))
    have hcoeff : θ / (1 + θ) * (μ / 2) = θ ^ 3 / (2 * s * (1 + θ)) := by
      have hμ_eq : μ = θ ^ 2 / s := eq_div_of_mul_eq hs_ne hθ_sq.symm
      rw [hμ_eq]
      field_simp
    rw [← mul_assoc, hcoeff] at hmul
    exact hmul
  have hdiff_id :
      abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar (k + 1) -
        (1 - θ) * abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar k =
      ((1 - θ) * (compositeObj f g (x (k + 1)) - compositeObj f g (x k)) +
          1 / (2 * s * (1 + θ)) * ‖y (k + 2) - y (k + 1)‖ ^ 2 -
          (1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2) +
        (θ * (compositeObj f g (x (k + 1)) - compositeObj f g xStar) +
          2 * θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) -
          θ * (1 - θ) / (1 + θ) * abfEta g s γ₀ lam x z xStar k +
          θ / (1 + θ) * abfPsi f gradF x xStar (k + 1) -
          θ * (1 - θ) / (1 + θ) * abfPsi f gradF x xStar k +
          θ / (s * (1 + θ)) * ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ -
          θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x k - xStar⟫_ℝ +
          θ ^ 2 / (2 * s * (1 + θ)) * ‖x (k + 1) - xStar‖ ^ 2 -
          θ ^ 2 * (1 - θ) / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2) -
        θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) := by
    simp only [abfStrongConvexEnergy_def, abfStrongConvexR_def]
    set F1 := compositeObj f g (x (k + 1))
    set F0 := compositeObj f g (x k)
    set Fs := compositeObj f g xStar
    set E1 := abfEta g s γ₀ lam x z xStar (k + 1)
    set E0 := abfEta g s γ₀ lam x z xStar k
    set P1 := abfPsi f gradF x xStar (k + 1)
    set P0 := abfPsi f gradF x xStar k
    set Y2 := ‖y (k + 2) - y (k + 1)‖ ^ 2
    set Y1 := ‖y (k + 1) - y k‖ ^ 2
    set X1 := ‖x (k + 1) - xStar‖ ^ 2
    set X0 := ‖x k - xStar‖ ^ 2
    set I2 := ⟪y (k + 2) - y (k + 1), x (k + 1) - xStar⟫_ℝ
    set I1 := ⟪y (k + 1) - y k, x k - xStar⟫_ℝ
    field_simp
    ring
  have hsum_step :
      abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar (k + 1) -
        (1 - θ) * abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar k ≤
      (-(1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2 -
          (1 - θ) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
          (1 - θ) ^ 2 / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) +
        (θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ +
          θ ^ 3 / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2 -
          θ / (1 + θ) * abfPsi f gradF x xStar k) -
        θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) := by
    rw [hdiff_id]
    exact sub_le_sub_right (add_le_add hgap hval) _
  have hrem_eq :
      (-(1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2 -
          (1 - θ) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2 +
          (1 - θ) ^ 2 / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ) +
        (θ * (1 - θ) / (s * (1 + θ)) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ +
          θ ^ 3 / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2 -
          θ / (1 + θ) * abfPsi f gradF x xStar k) -
        θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) =
      -((1 - θ) / (2 * s * (1 + θ)) * ‖y (k + 1) - y k‖ ^ 2 +
          -((1 - θ) / (s * (1 + θ))) * ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ +
          (1 - θ) / (2 * s) * ‖x (k + 1) - x k‖ ^ 2) +
        (θ ^ 3 / (2 * s * (1 + θ)) * ‖x k - xStar‖ ^ 2 -
          θ / (1 + θ) * abfPsi f gradF x xStar k) -
        θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) := by
    set Y1 := ‖y (k + 1) - y k‖ ^ 2
    set Xd := ‖x (k + 1) - x k‖ ^ 2
    set Id := ⟪y (k + 1) - y k, x (k + 1) - x k⟫_ℝ
    set X0 := ‖x k - xStar‖ ^ 2
    set P0 := abfPsi f gradF x xStar k
    set E1 := abfEta g s γ₀ lam x z xStar (k + 1)
    field_simp
    ring
  have heta_pos_term : 0 ≤ θ / (1 + θ) * abfEta g s γ₀ lam x z xStar (k + 1) := by positivity
  rw [hrem_eq] at hsum_step
  linarith

/-- One-step geometric contraction `E_{k + 1} ≤ (1 - θ) * E_k` for strongly convex `ABF` with
`θ = √(μ * s)` and `λ_{k + 1} = (1 - θ) / (1 + θ)`. -/
theorem abfStrongConvexEnergy_succ_le [CompleteSpace H]
    {μ L s : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀)
    (hseq : IsAbfSeq gradF g s γ₀ (abfStrongConvexLambda μ s) x y z)
    {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
        (abfStrongConvexLambda μ s) x y z xStar (k + 1) ≤
      (1 - abfStrongConvexTheta μ s) *
        abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
          (abfStrongConvexLambda μ s) x y z xStar k := by
  by_cases hsub : Subsingleton H
  · have hx_all : ∀ j, x j = xStar := fun _ ↦ Subsingleton.elim _ _
    have hy_all : ∀ j, y j = y 0 := fun _ ↦ Subsingleton.elim _ _
    have heta_all : ∀ j,
        abfEta g s γ₀ (abfStrongConvexLambda μ s) x z xStar j = 0 := fun j ↦ by
      rw [← hx_all j]
      exact abfEta_self _ _ _ _ _ _ j
    have hpsi_all : ∀ j, abfPsi f gradF x xStar j = 0 := fun j ↦ by
      rw [← hx_all j]
      exact abfPsi_self _ _ _ j
    simp [abfStrongConvexEnergy_def, abfStrongConvexR_def, hx_all, hy_all, heta_all, hpsi_all]
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    exact abfStrongConvexEnergy_succ_le_of_nontrivial hμ hL hf hsmooth hg hlsc hconv hs hsL
      hγ₀ hseq hxStar k

/-- Iterated geometric decay `E_k ≤ (1 - θ) ^ k * E_0` for strongly convex `ABF`. -/
theorem abfStrongConvexEnergy_le_pow_mul [CompleteSpace H]
    {μ L s : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {γ₀ : ℝ≥0} {x y z : ℕ → H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hγ₀ : 0 < γ₀)
    (hseq : IsAbfSeq gradF g s γ₀ (abfStrongConvexLambda μ s) x y z)
    {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
        (abfStrongConvexLambda μ s) x y z xStar k ≤
      (1 - abfStrongConvexTheta μ s) ^ k *
        abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
          (abfStrongConvexLambda μ s) x y z xStar 0 := by
  by_cases hsub : Subsingleton H
  · have hx_all : ∀ j, x j = xStar := fun _ ↦ Subsingleton.elim _ _
    have hy_all : ∀ j, y j = y 0 := fun _ ↦ Subsingleton.elim _ _
    have heta_all : ∀ j,
        abfEta g s γ₀ (abfStrongConvexLambda μ s) x z xStar j = 0 := fun j ↦ by
      rw [← hx_all j]
      exact abfEta_self _ _ _ _ _ _ j
    have hpsi_all : ∀ j, abfPsi f gradF x xStar j = 0 := fun j ↦ by
      rw [← hx_all j]
      exact abfPsi_self _ _ _ j
    simp [abfStrongConvexEnergy_def, abfStrongConvexR_def, hx_all, hy_all, heta_all, hpsi_all]
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hmL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
    have hμs_le : μ * s ≤ 1 := by nlinarith
    have h1θ_nonneg : 0 ≤ 1 - abfStrongConvexTheta μ s :=
      sub_nonneg.2 (abfStrongConvexTheta_le_one hμs_le)
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep := abfStrongConvexEnergy_succ_le hμ hL hf hsmooth hg hlsc hconv hs hsL
        hγ₀ hseq hxStar m
      calc
        abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
            (abfStrongConvexLambda μ s) x y z xStar (m + 1) ≤
          (1 - abfStrongConvexTheta μ s) *
            abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
              (abfStrongConvexLambda μ s) x y z xStar m := hstep
        _ ≤ (1 - abfStrongConvexTheta μ s) *
              ((1 - abfStrongConvexTheta μ s) ^ m *
                abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
                  (abfStrongConvexLambda μ s) x y z xStar 0) :=
          mul_le_mul_of_nonneg_left ih h1θ_nonneg
        _ = (1 - abfStrongConvexTheta μ s) ^ (m + 1) *
              abfStrongConvexEnergy f gradF g s (abfStrongConvexTheta μ s) γ₀
                (abfStrongConvexLambda μ s) x y z xStar 0 := by
          ring

/-- Initial energy upper bound when `y 0 = x 0 - s • gradF (x 0)`:
`E_0 ≤ compositeObj f g (x 0) - compositeObj f g xStar +`
`θ / (1 + θ) * abfEta ... 0 + θ / (2 * s) * ‖x 0 - xStar‖ ^ 2`. -/
theorem abfStrongConvexEnergy_zero_le {L s θ : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {γ₀ : ℝ≥0} {lam : ℕ → ℝ} {x y z : ℕ → H}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f gradF)
    (hs : 0 < s) (hsL : s ≤ 1 / L) (hθ : 0 ≤ θ)
    (hseq : IsAbfSeq gradF g s γ₀ lam x y z)
    (hy₀ : y 0 = x 0 - s • gradF (x 0)) (xStar : H) :
    abfStrongConvexEnergy f gradF g s θ γ₀ lam x y z xStar 0 ≤
      (compositeObj f g (x 0) - compositeObj f g xStar) +
        θ / (1 + θ) * abfEta g s γ₀ lam x z xStar 0 +
        θ / (2 * s) * ‖x 0 - xStar‖ ^ 2 := by
  have hs_ne : s ≠ 0 := hs.ne'
  have h1θ_ne : 1 + θ ≠ 0 := by linarith
  have hy10 : y 1 - y 0 = 0 := by
    rw [hseq.y_succ 0, hy₀, sub_self]
  have hR0 : abfStrongConvexR s θ x y xStar 0 =
      θ ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * s * (1 + θ)) := by
    simp [abfStrongConvexR_def, hy10]
  have hpsi0 := abfPsi_le_half_mul_norm_sq_of_hasLipschitzGrad hsmooth x xStar 0
  have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
  have hL_le : L ≤ 1 / s := (le_div_iff₀ hs).2 (by linarith : L * s ≤ 1)
  have hpsi0_s : abfPsi f gradF x xStar 0 ≤ 1 / (2 * s) * ‖x 0 - xStar‖ ^ 2 := by
    have hcoeff : L / 2 ≤ 1 / (2 * s) := by
      rw [show 1 / (2 * s) = (1 / s) / 2 by ring]
      exact div_le_div_of_nonneg_right hL_le zero_le_two
    exact hpsi0.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  have hpsi0_mul :
      θ / (1 + θ) * abfPsi f gradF x xStar 0 ≤
        θ / (2 * s * (1 + θ)) * ‖x 0 - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpsi0_s (by positivity : 0 ≤ θ / (1 + θ))
    have hcoeff : θ / (1 + θ) * (1 / (2 * s)) = θ / (2 * s * (1 + θ)) := by
      field_simp
    rw [← mul_assoc, hcoeff] at hmul
    exact hmul
  have hcombine :
      θ / (2 * s * (1 + θ)) * ‖x 0 - xStar‖ ^ 2 +
        θ ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * s * (1 + θ)) =
      θ / (2 * s) * ‖x 0 - xStar‖ ^ 2 := by
    field_simp
  rw [abfStrongConvexEnergy_def, hR0]
  linarith

/-- **Accelerated linear convergence rate for strongly convex `ABF`** (Section 6, Theorem at
lines 624–631): for `μ`-strongly convex `L`-smooth `f`, proper lower semicontinuous convex `g`,
step size `s ∈ (0, 1 / L]`, `θ = √(μ * s)`, `λ_{k + 1} = (1 - θ) / (1 + θ)`, `γ₀ = s`, and
`y 0 = x 0 - s • gradF (x 0)`, every global minimizer `xStar` of `erealCompositeObj f g` satisfies
`compositeObj f g (x k) - compositeObj f g xStar ≤ (1 - θ) ^ k *`
`(compositeObj f g (x 0) - compositeObj f g xStar + θ / (1 + θ) * abfEta ... 0 +`
`θ / (2 * s) * ‖x 0 - xStar‖ ^ 2)`. -/
theorem abf_strongConvex_rate [CompleteSpace H]
    {μ L s : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {x y z : ℕ → H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hseq : IsAbfSeq gradF g s (Real.toNNReal s) (abfStrongConvexLambda μ s) x y z)
    (hy₀ : y 0 = x 0 - s • gradF (x 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    compositeObj f g (x k) - compositeObj f g xStar ≤
      (1 - abfStrongConvexTheta μ s) ^ k *
        ((compositeObj f g (x 0) - compositeObj f g xStar) +
          abfStrongConvexTheta μ s / (1 + abfStrongConvexTheta μ s) *
            abfEta g s (Real.toNNReal s) (abfStrongConvexLambda μ s) x z xStar 0 +
          abfStrongConvexTheta μ s / (2 * s) * ‖x 0 - xStar‖ ^ 2) := by
  by_cases hsub : Subsingleton H
  · have hx_all : ∀ j, x j = xStar := fun _ ↦ Subsingleton.elim _ _
    have heta_0 :
        abfEta g s (Real.toNNReal s) (abfStrongConvexLambda μ s) x z xStar 0 = 0 := by
      rw [← hx_all 0]
      exact abfEta_self _ _ _ _ _ _ 0
    simp [hx_all, heta_0]
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hmL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hsL_mul : s * L ≤ 1 := (le_div_iff₀ hL).1 hsL
    have hμs_le : μ * s ≤ 1 := by nlinarith
    have hθ_nonneg : 0 ≤ abfStrongConvexTheta μ s := Real.sqrt_nonneg _
    have h1θ_nonneg : 0 ≤ 1 - abfStrongConvexTheta μ s :=
      sub_nonneg.2 (abfStrongConvexTheta_le_one hμs_le)
    have hγ₀ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
    have hlam : ∀ j, 0 ≤ abfStrongConvexLambda μ s j := abfStrongConvexLambda_nonneg hμs_le
    have hxStar : g xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hg hmin
    have heta_k := abfEta_nonneg hseq hg hlsc hconv hγ₀ hs hlam hxStar k
    have hpsi_k := abfPsi_nonneg (hf.convexOn (fun _ ↦ by positivity)) x xStar k
      (hsmooth.hasFDerivAt (x k))
    have hsub_le := sub_le_abfStrongConvexEnergy (y := y) (z := z) hs hθ_nonneg heta_k hpsi_k
    have hpow := abfStrongConvexEnergy_le_pow_mul hμ hL hf hsmooth hg hlsc hconv hs hsL
      hγ₀ hseq hxStar k
    have hzero := abfStrongConvexEnergy_zero_le (θ := abfStrongConvexTheta μ s) hL hsmooth
      hs hsL hθ_nonneg hseq hy₀ xStar
    exact hsub_le.trans (hpow.trans (mul_le_mul_of_nonneg_left hzero (pow_nonneg h1θ_nonneg k)))

/-- Specialization of `abf_strongConvex_rate` at the canonical step size `s = 1 / L`, yielding
rate `(1 - √(μ / L)) ^ k` (Section 6, Remark at lines 710–712). -/
theorem abf_strongConvex_rate_step_inv_L [CompleteSpace H]
    {μ L : ℝ} {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    {x y z : ℕ → H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : HasLipschitzGrad L f gradF) (hg : IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hseq : IsAbfSeq gradF g (1 / L) (Real.toNNReal (1 / L))
      (abfStrongConvexLambda μ (1 / L)) x y z)
    (hy₀ : y 0 = x 0 - (1 / L) • gradF (x 0))
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    compositeObj f g (x k) - compositeObj f g xStar ≤
      (1 - Real.sqrt (μ / L)) ^ k *
        ((compositeObj f g (x 0) - compositeObj f g xStar) +
          Real.sqrt (μ / L) / (1 + Real.sqrt (μ / L)) *
            abfEta g (1 / L) (Real.toNNReal (1 / L)) (abfStrongConvexLambda μ (1 / L)) x z xStar 0 +
          Real.sqrt (μ / L) * L / 2 * ‖x 0 - xStar‖ ^ 2) := by
  have hrate := abf_strongConvex_rate hμ hL hf hsmooth hg hlsc hconv (one_div_pos.2 hL) le_rfl
    hseq hy₀ hmin k
  have hθ_eq : abfStrongConvexTheta μ (1 / L) = Real.sqrt (μ / L) := by
    rw [abfStrongConvexTheta_def, mul_one_div]
  have hcoeff : Real.sqrt (μ / L) / (2 * (1 / L)) = Real.sqrt (μ / L) * L / 2 := by
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
  rw [hθ_eq, hcoeff] at hrate
  exact hrate

end LinearConvergence

end Papers.arxiv_2604_26420

end
