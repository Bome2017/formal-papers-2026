module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
   Wang, S. Y. Lou, "Painleve solitons of AKNS system and irrational algebraic solitons of NLS
   equations", arXiv:2602.04498 (v3), https://arxiv.org/abs/2602.04498. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04498.LaxSymmetry
public import Papers.arxiv_2602_04498.EllipticSolitons
public import Papers.arxiv_2602_04498.PainleveIVSolitons

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetry Invariance and Consistent Dynamic Systems for Case 1 and Case 2 Solitons

This module verifies that both the Case 1 elliptic soliton ansatz (`c = 0, a = 0, t₀ = -1`) and
the Case 2 Painlevé IV soliton ansatz (`c = 1, x₀ = t₀ = 0, a = -2 b λ`) of Man Jia, Xia-Zhi Hao,
Ruo-Xia Yao, Fa-Ren Wang, and S. Y. Lou, *Painlevé solitons of AKNS system and irrational algebraic
solitons of NLS equations* (`arXiv:2602.04498v3`), satisfy the infinitesimal symmetry-invariance
equations `σ = 0` (`eq:sym`) and therefore solve the consistent `x`- and `t`-dynamic systems
(`eq:xdyn`, `eq:tdyn`, `eq:q`), using standard Lean axioms only.

## Main declarations
- `Papers.«arxiv-2602.04498».ellipticSoliton_symmetryInvariance`: verification of all five
  symmetry-invariance conditions (`σ^p = σ^q = σ^φ = σ^ψ = σ^f = 0`) for Case 1 elliptic solitons.
- `Papers.«arxiv-2602.04498».ellipticSoliton_dynSystem`: verification of all nine equations of
  (`eq:q`, `eq:xdyn`, `eq:tdyn`) for Case 1 elliptic solitons.
- `Papers.«arxiv-2602.04498».pivSoliton_symmetryInvariance`: verification of all five
  symmetry-invariance conditions (`σ^p = σ^q = σ^φ = σ^ψ = σ^f = 0`) for Case 2 Painlevé IV
  solitons.
- `Papers.«arxiv-2602.04498».pivSoliton_dynSystem`: verification of all nine equations of
  (`eq:q`, `eq:xdyn`, `eq:tdyn`) for Case 2 Painlevé IV solitons.
- `Papers.«arxiv-2602.04498».ellipticSoliton_dynSystem_nonvacuous`,
  `Papers.«arxiv-2602.04498».pivSoliton_dynSystem_nonvacuous`: unconditional non-vacuity witnesses
  for both Case 1 and Case 2 symmetry-invariance and dynamic-system theorems.

## Source correspondence
- Case 1 symmetry invariance and dynamic systems (`NLSE.tex:155-169`):
  `ellipticSoliton_symmetryInvariance`, `ellipticSoliton_dynSystem`.
- Case 2 symmetry invariance and dynamic systems (`NLSE.tex:171-188`):
  `pivSoliton_symmetryInvariance`, `pivSoliton_dynSystem`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex

/-! ### Private Transport-Operator Calculus `X ∂_x + T ∂_t` -/

/-- `HasTransportDerivAt X T f v x t` asserts that `f` has partial derivatives at `(x, t)`
satisfying `X * ∂_x f + T * ∂_t f = v`. -/
private def HasTransportDerivAt (X T : ℂ) (f : ℝ → ℝ → ℂ) (v : ℂ) (x t : ℝ) : Prop :=
  ∃ fx ft : ℂ,
    HasDerivAt (fun y ↦ f y t) fx x ∧
    HasDerivAt (fun r ↦ f x r) ft t ∧
    X * fx + T * ft = v

private theorem HasTransportDerivAt.eq_val {X T : ℂ} {f : ℝ → ℝ → ℂ} {v : ℂ} {x t : ℝ}
    (h : HasTransportDerivAt X T f v x t) : X * dx f x t + T * dt f x t = v := by
  rcases h with ⟨fx, ft, hfx, hft, heq⟩
  rw [dx_def, dt_def, hfx.deriv, hft.deriv]; exact heq

private theorem HasTransportDerivAt.congr_val {X T : ℂ} {f : ℝ → ℝ → ℂ} {v w : ℂ} {x t : ℝ}
    (h : HasTransportDerivAt X T f v x t) (hvw : v = w) : HasTransportDerivAt X T f w x t := by
  rwa [← hvw]

private theorem HasTransportDerivAt.congr_fun {X T : ℂ} {f g : ℝ → ℝ → ℂ} {v : ℂ} {x t : ℝ}
    (h : HasTransportDerivAt X T f v x t) (hfg : ∀ y r, f y r = g y r) :
    HasTransportDerivAt X T g v x t := by
  have hfun : f = g := funext₂ hfg; rwa [← hfun]

private theorem hasTransportDerivAt_const (X T c : ℂ) (x t : ℝ) :
    HasTransportDerivAt X T (fun _ _ ↦ c) 0 x t :=
  ⟨0, 0, hasDerivAt_const x c, hasDerivAt_const t c, by ring⟩

private theorem HasTransportDerivAt.add {X T : ℂ} {f g : ℝ → ℝ → ℂ} {vf vg : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (hg : HasTransportDerivAt X T g vg x t) :
    HasTransportDerivAt X T (fun y r ↦ f y r + g y r) (vf + vg) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩; rcases hg with ⟨gx, gt, hgx, hgt, hgeq⟩
  exact ⟨fx + gx, ft + gt, hfx.add hgx, hft.add hgt, by linear_combination hfeq + hgeq⟩

private theorem HasTransportDerivAt.sub {X T : ℂ} {f g : ℝ → ℝ → ℂ} {vf vg : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (hg : HasTransportDerivAt X T g vg x t) :
    HasTransportDerivAt X T (fun y r ↦ f y r - g y r) (vf - vg) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩; rcases hg with ⟨gx, gt, hgx, hgt, hgeq⟩
  exact ⟨fx - gx, ft - gt, hfx.sub hgx, hft.sub hgt, by linear_combination hfeq - hgeq⟩

private theorem HasTransportDerivAt.neg {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) :
    HasTransportDerivAt X T (fun y r ↦ -f y r) (-vf) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩
  exact ⟨-fx, -ft, hfx.neg, hft.neg, by linear_combination -hfeq⟩

private theorem HasTransportDerivAt.const_mul {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (c : ℂ) (hf : HasTransportDerivAt X T f vf x t) :
    HasTransportDerivAt X T (fun y r ↦ c * f y r) (c * vf) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩
  exact ⟨c * fx, c * ft, hfx.const_mul c, hft.const_mul c, by linear_combination c * hfeq⟩

private theorem HasTransportDerivAt.div_const {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (c : ℂ) :
    HasTransportDerivAt X T (fun y r ↦ f y r / c) (vf / c) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩
  exact ⟨fx / c, ft / c, hfx.div_const c, hft.div_const c, by rw [← hfeq]; ring⟩

private theorem HasTransportDerivAt.mul {X T : ℂ} {f g : ℝ → ℝ → ℂ} {vf vg : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (hg : HasTransportDerivAt X T g vg x t) :
    HasTransportDerivAt X T (fun y r ↦ f y r * g y r) (vf * g x t + f x t * vg) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩; rcases hg with ⟨gx, gt, hgx, hgt, hgeq⟩
  exact ⟨fx * g x t + f x t * gx, ft * g x t + f x t * gt,
    hfx.mul hgx, hft.mul hgt, by linear_combination g x t * hfeq + f x t * hgeq⟩

private theorem HasTransportDerivAt.sq {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) :
    HasTransportDerivAt X T (fun y r ↦ f y r ^ 2) (2 * f x t * vf) x t :=
  ((hf.mul hf).congr_fun (fun y r ↦ (_root_.sq (f y r)).symm)).congr_val (by ring)

private theorem HasTransportDerivAt.inv {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (h0 : f x t ≠ 0) :
    HasTransportDerivAt X T (fun y r ↦ (f y r)⁻¹) (-vf / f x t ^ 2) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩
  exact ⟨-fx / f x t ^ 2, -ft / f x t ^ 2, hfx.inv h0, hft.inv h0, by rw [← hfeq]; ring⟩

private theorem HasTransportDerivAt.div {X T : ℂ} {f g : ℝ → ℝ → ℂ} {vf vg : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (hg : HasTransportDerivAt X T g vg x t)
    (h0 : g x t ≠ 0) :
    HasTransportDerivAt X T (fun y r ↦ f y r / g y r)
      ((vf * g x t - f x t * vg) / g x t ^ 2) x t := by
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩; rcases hg with ⟨gx, gt, hgx, hgt, hgeq⟩
  exact ⟨(fx * g x t - f x t * gx) / g x t ^ 2, (ft * g x t - f x t * gt) / g x t ^ 2,
    hfx.div hgx h0, hft.div hgt h0, by rw [← hfeq, ← hgeq]; ring⟩

private theorem HasTransportDerivAt.comp_complex {X T : ℂ} {u : ℂ → ℂ} {f : ℝ → ℝ → ℂ}
    {u' vf : ℂ} {x t : ℝ} (hu : HasDerivAt u u' (f x t))
    (hf : HasTransportDerivAt X T f vf x t) :
    HasTransportDerivAt X T (fun y r ↦ u (f y r)) (u' * vf) x t := by
  have hcomp : ∀ {g : ℝ → ℂ} {g' : ℂ} {s : ℝ},
      HasDerivAt u u' (g s) → HasDerivAt g g' s → HasDerivAt (fun z ↦ u (g z)) (u' * g') s := by
    intro g g' s h1 h2
    have h := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h2
    have heq : (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ u')) g' = u' * g' := by
      change g' * u' = u' * g'; exact mul_comm g' u'
    simpa only [Function.comp_def, heq] using h
  rcases hf with ⟨fx, ft, hfx, hft, hfeq⟩
  exact ⟨u' * fx, u' * ft, hcomp hu hfx, hcomp hu hft, by linear_combination u' * hfeq⟩

private theorem HasTransportDerivAt.cexp {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) :
    HasTransportDerivAt X T (fun y r ↦ Complex.exp (f y r)) (Complex.exp (f x t) * vf) x t :=
  hf.comp_complex (Complex.hasDerivAt_exp (f x t))

private theorem HasTransportDerivAt.tanh {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (hcosh : Complex.cosh (f x t) ≠ 0) :
    HasTransportDerivAt X T (fun y r ↦ Complex.tanh (f y r))
      (Complex.sech (f x t) ^ 2 * vf) x t :=
  hf.comp_complex (Complex.hasDerivAt_tanh hcosh)

private theorem HasTransportDerivAt.sech {X T : ℂ} {f : ℝ → ℝ → ℂ} {vf : ℂ} {x t : ℝ}
    (hf : HasTransportDerivAt X T f vf x t) (hcosh : Complex.cosh (f x t) ≠ 0) :
    HasTransportDerivAt X T (fun y r ↦ Complex.sech (f y r))
      (-(Complex.tanh (f x t) * Complex.sech (f x t)) * vf) x t :=
  (hf.comp_complex (Complex.hasDerivAt_sech hcosh)).congr_val (by ring)

private theorem hasTransportDerivAt_of_t_only {X T : ℂ} {g : ℝ → ℂ} {g' : ℂ} {x t : ℝ}
    (hg : HasDerivAt g g' t) : HasTransportDerivAt X T (fun _ r ↦ g r) (T * g') x t :=
  ⟨0, g', hasDerivAt_const x (g t), hg, by ring⟩

private theorem hasDerivAt_ofReal_var (r : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r :=
  Complex.ofRealCLM.hasDerivAt

private theorem hasTransportDerivAt_shift_zero {g : ℝ → ℂ} {g' : ℂ} {x₀ x t : ℝ}
    (hg : HasDerivAt g g' (x + x₀ * t)) :
    HasTransportDerivAt (x₀ : ℂ) (-1) (fun y r ↦ g (y + x₀ * r)) 0 x t := by
  have hx : HasDerivAt (fun y ↦ g (y + x₀ * t)) g' x := by
    have h := hg.scomp x ((hasDerivAt_id' x).add_const (x₀ * t))
    simpa only [Function.comp_def, one_smul] using h
  have ht : HasDerivAt (fun r ↦ g (x + x₀ * r)) ((x₀ : ℂ) * g') t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ x + x₀ * r) x₀ t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul x₀).const_add x
    simpa only [Function.comp_def, real_smul] using hg.scomp t hlin
  exact ⟨g', (x₀ : ℂ) * g', hx, ht, by ring⟩

private theorem hasTransportDerivAt_pivEta_zero {g : ℝ → ℂ} {g' : ℂ} {b lam x t : ℝ}
    (ht : 0 < t) (hg : HasDerivAt g g' (pivEta b lam x t)) :
    HasTransportDerivAt ((x : ℂ) - 2 * (b : ℂ) * (lam : ℂ) * (t : ℂ)) (2 * (t : ℂ))
      (fun y r ↦ g (pivEta b lam y r)) 0 x t := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hx : HasDerivAt (fun y ↦ g (pivEta b lam y t)) ((Real.sqrt t : ℂ)⁻¹ * g') x := by
    simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_inv] using
      hg.scomp x (hasDerivAt_pivEta_x b lam x t)
  have ht' : HasDerivAt (fun r ↦ g (pivEta b lam x r))
      (((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ))) * g') t := by
    simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat] using hg.scomp t (hasDerivAt_pivEta_t ht)
  refine ⟨_, _, hx, ht', ?_⟩
  rw [pivEta_def]; push_cast; field_simp [hst, ht0]
  linear_combination 4 * (b : ℂ) * (lam : ℂ) * g' * hst_sq

private theorem sb_ne_zero_of_sq' {b sb : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) : sb ≠ 0 := by
  intro h0
  rw [h0, zero_pow two_ne_zero] at hsb; rw [← hsb, zero_pow two_ne_zero] at hb
  exact zero_ne_one hb

/-! ### Part 1: Case 1 Elliptic Solitons (`c = 0, a = 0, t₀ = -1`) -/

/-- Case 1 elliptic solitons (`eq:f`) satisfy all five infinitesimal symmetry-invariance equations
`σ^p = σ^q = σ^φ = σ^ψ = σ^f = 0` (`eq:sym`) for the translation-phase-Möbius symmetry
`a = 0, c = 0, t₀ = -1` whenever `4 x₀² A² = n² + 4 m f₀ √(-b)`. -/
theorem ellipticSoliton_symmetryInvariance
    {b sb A c₁ lam phi₀ m n f₀ H'' : ℂ} {x₀ : ℝ} {F K H sqH : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) (hx₀ : (x₀ : ℂ) ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hparam : 4 * (x₀ : ℂ) ^ 2 * A ^ 2 = n ^ 2 + 4 * m * f₀ * (I * sb))
    (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H) H'' (x + x₀ * t))
    (hsq : sqH (x + x₀ * t) ^ 2 = H (x + x₀ * t))
    (hsq' : HasDerivAt sqH (deriv H (x + x₀ * t) / (2 * sqH (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    let p := ellipticP b x₀ A lam phi₀ m F K H
    let q := ellipticQ b x₀ A lam phi₀ m F K H
    let phi := ellipticPhi x₀ A phi₀ F K sqH
    let psi := ellipticPsi sb x₀ A phi₀ m F K sqH
    let f := ellipticF sb x₀ A m n F
    sigmaP b 0 0 (x₀ : ℂ) (-1) m phi₀ (x : ℂ) (t : ℂ) (p x t) (dx p x t) (dt p x t) (psi x t) = 0 ∧
    sigmaQ b 0 0 (x₀ : ℂ) (-1) m phi₀ (x : ℂ) (t : ℂ) (q x t) (dx q x t) (dt q x t) (phi x t) = 0 ∧
    sigmaPhi b sb 0 0 (x₀ : ℂ) (-1) m n phi₀ (x : ℂ) (t : ℂ)
      (phi x t) (dx phi x t) (dt phi x t) (f x t) = 0 ∧
    sigmaPsi b sb 0 0 (x₀ : ℂ) (-1) m n phi₀ (x : ℂ) (t : ℂ)
      (psi x t) (dx psi x t) (dt psi x t) (f x t) = 0 ∧
    sigmaF sb 0 0 (x₀ : ℂ) (-1) m n f₀ (x : ℂ) (t : ℂ) (f x t) (dx f x t) (dt f x t) = 0 := by
  intro p q phi psi f
  rw [isEllipticReductionAt_def] at hred
  rcases hred with ⟨hHne, H', hF, hK, hH, -⟩
  have hbne : b ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hb, h0, zero_pow two_ne_zero])
  have hsbne : sb ≠ 0 := sb_ne_zero_of_sq' hb hsb
  have hIne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  set ξ : ℝ := x + x₀ * t
  set ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  have hLH := hasTransportDerivAt_shift_zero hH
  have hLH' := hasTransportDerivAt_shift_zero hH''
  have hLF := hasTransportDerivAt_shift_zero hF
  have hLK := hasTransportDerivAt_shift_zero hK
  have hLsq := hasTransportDerivAt_shift_zero hsq'
  have hLt : HasTransportDerivAt (x₀ : ℂ) (-1) (fun _ r ↦ (r : ℂ)) (-1) x t :=
    (hasTransportDerivAt_of_t_only (hasDerivAt_ofReal_var t)).congr_val (by ring)
  have hLzeta : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ A * (F (y + x₀ * r) - (x₀ : ℂ) * (r : ℂ))) (A * (x₀ : ℂ)) x t :=
    ((hLF.sub (hLt.const_mul (x₀ : ℂ))).const_mul A).congr_val (by ring)
  have hLtanh : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ Complex.tanh (A * (F (y + x₀ * r) - (x₀ : ℂ) * (r : ℂ))))
      (A * (x₀ : ℂ) * Complex.sech ζ ^ 2) x t :=
    (hLzeta.tanh hcosh).congr_val (by ring)
  have hLsech : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ Complex.sech (A * (F (y + x₀ * r) - (x₀ : ℂ) * (r : ℂ))))
      (-(A * (x₀ : ℂ) * Complex.tanh ζ * Complex.sech ζ)) x t :=
    (hLzeta.sech hcosh).congr_val (by ring)
  have hLphase : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ phi₀ * (r : ℂ) + K (y + x₀ * r)) (-phi₀) x t :=
    ((hLt.const_mul phi₀).add hLK).congr_val (by ring)
  have hLEp : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ Complex.exp (phi₀ * (r : ℂ) + K (y + x₀ * r)))
      (-phi₀ * Complex.exp (phi₀ * (t : ℂ) + K ξ)) x t :=
    hLphase.cexp.congr_val (by ring)
  have hLEm : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ Complex.exp (-phi₀ * (r : ℂ) - K (y + x₀ * r)))
      (phi₀ * Complex.exp (-phi₀ * (t : ℂ) - K ξ)) x t :=
    ((((hLt.const_mul (-phi₀)).sub hLK).congr_val
      (show -phi₀ * -1 - 0 = phi₀ by ring)).cexp).congr_val (by ring)
  have hLEhp : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ Complex.exp ((phi₀ * (r : ℂ) + K (y + x₀ * r)) / 2))
      (-(phi₀ / 2) * Complex.exp ((phi₀ * (t : ℂ) + K ξ) / 2)) x t :=
    (hLphase.div_const 2).cexp.congr_val (by ring)
  have hLEhm : HasTransportDerivAt (x₀ : ℂ) (-1)
      (fun y r ↦ Complex.exp (-(phi₀ * (r : ℂ) + K (y + x₀ * r)) / 2))
      ((phi₀ / 2) * Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2)) x t :=
    (((hLphase.neg.div_const 2).congr_val
      (show -(-phi₀) / 2 = phi₀ / 2 by ring)).cexp).congr_val (by ring)
  have hExp_m : Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2) ^ 2 =
      Complex.exp (-phi₀ * (t : ℂ) - K ξ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hExp_p : Complex.exp ((phi₀ * (t : ℂ) + K ξ) / 2) ^ 2 =
      Complex.exp (phi₀ * (t : ℂ) + K ξ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hf_elim : 2 * I * sb * m * f x t = 2 * (x₀ : ℂ) * A * Complex.tanh ζ + n := by
    simp only [f, ellipticF_def, ζ, ξ]; field_simp [hm, hsbne, hIne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- sigmaP = 0
    have hpre : HasTransportDerivAt (x₀ : ℂ) (-1)
        (fun y r ↦ (A ^ 2 * (x₀ : ℂ)) / (m * H (y + x₀ * r))) 0 x t :=
      ((hasTransportDerivAt_const _ _ (A ^ 2 * (x₀ : ℂ)) x t).div (hLH.const_mul m)
        (mul_ne_zero hm hHne)).congr_val (by ring)
    have hmid : HasTransportDerivAt (x₀ : ℂ) (-1)
        (fun y r ↦ (1 / 2 : ℂ) * b * deriv H (y + x₀ * r) -
          b * A * H (y + x₀ * r) ^ 2 * Complex.tanh (A * (F (y + x₀ * r) - (x₀ : ℂ) * (r : ℂ))) +
          I * ((x₀ : ℂ) - 2 * b * lam) * H (y + x₀ * r) - I * (x₀ : ℂ))
        (-(b * A ^ 2 * (x₀ : ℂ) * H ξ ^ 2 * Complex.sech ζ ^ 2)) x t :=
      ((((hLH'.const_mul ((1 / 2 : ℂ) * b)).sub ((hLH.sq.const_mul (b * A)).mul hLtanh)).add
        (hLH.const_mul (I * ((x₀ : ℂ) - 2 * b * lam)))).sub
        (hasTransportDerivAt_const _ _ (I * (x₀ : ℂ)) x t)).congr_val (by ring)
    have hLp : HasTransportDerivAt (x₀ : ℂ) (-1) p
        (-(b * A ^ 4 * (x₀ : ℂ) ^ 2 * H ξ / m) * Complex.sech ζ ^ 2 *
          Complex.exp (-phi₀ * (t : ℂ) - K ξ) + phi₀ * p x t) x t := by
      refine (((hpre.mul hmid).mul hLEm).congr_fun
        (fun y r ↦ (ellipticP_def b x₀ A lam phi₀ m F K H y r).symm)).congr_val ?_
      dsimp only [p, ξ, ζ] at hHne ⊢; rw [ellipticP_def]; field_simp [hm, hHne]; ring
    have hpsi2 : m * psi x t ^ 2 =
        -(b * A ^ 4 * (x₀ : ℂ) ^ 2 * H ξ / m) * Complex.sech ζ ^ 2 *
          Complex.exp (-phi₀ * (t : ℂ) - K ξ) := by
      simp only [psi, ellipticPsi_def]
      calc m * (((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) * sqH ξ * Complex.sech ζ *
              Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2)) ^ 2
          = (m * ((x₀ : ℂ) * A ^ 2) ^ 2 / (m ^ 2 * (I ^ 2 * sb ^ 2))) * sqH ξ ^ 2 *
              Complex.sech ζ ^ 2 * Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2) ^ 2 := by ring
        _ = -(b * A ^ 4 * (x₀ : ℂ) ^ 2 * H ξ / m) * Complex.sech ζ ^ 2 *
              Complex.exp (-phi₀ * (t : ℂ) - K ξ) := by
            rw [Complex.I_sq, hsb, hsq, hExp_m]; field_simp [hm, hbne]
            rcases sq_eq_one_iff.mp hb with rfl | rfl <;> ring
    simp only [sigmaP_def, symP_def, symX_def, symT_def]
    linear_combination hpsi2 - hLp.eq_val
  · -- sigmaQ = 0
    have hpre : HasTransportDerivAt (x₀ : ℂ) (-1)
        (fun y r ↦ (b * m) / ((x₀ : ℂ) * A ^ 2 * H (y + x₀ * r))) 0 x t :=
      ((hasTransportDerivAt_const _ _ (b * m) x t).div (hLH.const_mul ((x₀ : ℂ) * A ^ 2))
        (mul_ne_zero (mul_ne_zero hx₀ (pow_ne_zero 2 hA)) hHne)).congr_val (by ring)
    have hmid : HasTransportDerivAt (x₀ : ℂ) (-1)
        (fun y r ↦ (1 / 2 : ℂ) * b * deriv H (y + x₀ * r) -
          A * b * H (y + x₀ * r) ^ 2 * Complex.tanh (A * (F (y + x₀ * r) - (x₀ : ℂ) * (r : ℂ))) +
          I * (2 * b * lam - (x₀ : ℂ)) * H (y + x₀ * r) + I * (x₀ : ℂ))
        (-(b * A ^ 2 * (x₀ : ℂ) * H ξ ^ 2 * Complex.sech ζ ^ 2)) x t :=
      ((((hLH'.const_mul ((1 / 2 : ℂ) * b)).sub ((hLH.sq.const_mul (A * b)).mul hLtanh)).add
        (hLH.const_mul (I * (2 * b * lam - (x₀ : ℂ))))).add
        (hasTransportDerivAt_const _ _ (I * (x₀ : ℂ)) x t)).congr_val (by ring)
    have hLq : HasTransportDerivAt (x₀ : ℂ) (-1) q
        (-(m * H ξ) * Complex.sech ζ ^ 2 * Complex.exp (phi₀ * (t : ℂ) + K ξ) -
          phi₀ * q x t) x t := by
      refine (((hpre.mul hmid).mul hLEp).congr_fun
        (fun y r ↦ (ellipticQ_def b x₀ A lam phi₀ m F K H y r).symm)).congr_val ?_
      dsimp only [q, ξ, ζ] at hHne ⊢; rw [ellipticQ_def]; field_simp [hx₀, hA, hHne]
      rcases sq_eq_one_iff.mp hb with rfl | rfl <;> ring
    have hphi2 : m * phi x t ^ 2 =
        m * H ξ * Complex.sech ζ ^ 2 * Complex.exp (phi₀ * (t : ℂ) + K ξ) := by
      simp only [phi, ellipticPhi_def]
      calc m * (sqH ξ * Complex.sech ζ * Complex.exp ((phi₀ * (t : ℂ) + K ξ) / 2)) ^ 2
          = m * sqH ξ ^ 2 * Complex.sech ζ ^ 2 *
              Complex.exp ((phi₀ * (t : ℂ) + K ξ) / 2) ^ 2 := by ring
        _ = m * H ξ * Complex.sech ζ ^ 2 * Complex.exp (phi₀ * (t : ℂ) + K ξ) := by
            rw [hsq, hExp_p]
    simp only [sigmaQ_def, symQ_def, symX_def, symT_def]
    linear_combination -hphi2 - hLq.eq_val
  · -- sigmaPhi = 0
    have hLphi : HasTransportDerivAt (x₀ : ℂ) (-1) phi
        ((-A * (x₀ : ℂ) * Complex.tanh ζ - phi₀ / 2) * phi x t) x t := by
      refine (((hLsq.mul hLsech).mul hLEhp).congr_fun
        (fun y r ↦ (ellipticPhi_def x₀ A phi₀ F K sqH y r).symm)).congr_val ?_
      dsimp only [phi]; rw [ellipticPhi_def]; ring
    simp only [sigmaPhi_def, symPhi_def, symX_def, symT_def]
    linear_combination -(1 / 2 : ℂ) * phi x t * hf_elim - hLphi.eq_val
  · -- sigmaPsi = 0
    have hLpsi : HasTransportDerivAt (x₀ : ℂ) (-1) psi
        ((-A * (x₀ : ℂ) * Complex.tanh ζ + phi₀ / 2) * psi x t) x t := by
      have h1 := ((hLsq.mul hLsech).mul hLEhm).const_mul (((x₀ : ℂ) * A ^ 2) / (m * (I * sb)))
      refine (h1.congr_fun (fun y r ↦ by dsimp only [psi]; rw [ellipticPsi_def]; ring)).congr_val ?_
      dsimp only [psi]; rw [ellipticPsi_def]; ring
    simp only [sigmaPsi_def, symPsi_def, symX_def, symT_def]
    linear_combination -(1 / 2 : ℂ) * psi x t * hf_elim - hLpsi.eq_val
  · -- sigmaF = 0
    have hLf : HasTransportDerivAt (x₀ : ℂ) (-1) f
        ((2 * (x₀ : ℂ) ^ 2 * A ^ 2 * Complex.sech ζ ^ 2) / (2 * (I * sb) * m)) x t :=
      ((((hLtanh.const_mul (2 * (x₀ : ℂ) * A)).add
        (hasTransportDerivAt_const _ _ n x t)).div_const (2 * (I * sb) * m)).congr_fun
        (fun y r ↦ (ellipticF_def sb x₀ A m n F y r).symm)).congr_val (by ring)
    have hcs : Complex.sech ζ ^ 2 = 1 - Complex.tanh ζ ^ 2 :=
      (Complex.one_sub_tanh_sq_eq_sech_sq hcosh).symm
    have hsym : -I * sb * m * f x t ^ 2 + n * f x t + f₀ =
        (2 * (x₀ : ℂ) ^ 2 * A ^ 2 * Complex.sech ζ ^ 2) / (2 * (I * sb) * m) := by
      simp only [f, ellipticF_def]; rw [hcs]; field_simp [hm, hsbne, hIne]
      linear_combination -hparam
    simp only [sigmaF_def, symF_def, symX_def, symT_def]
    linear_combination hsym - hLf.eq_val

/-- Case 1 elliptic solitons (`eq:f`) satisfy all nine equations of the repaired `q`-relation
(`eq:q`), the `x`-dynamic system (`eq:xdyn`), and the repaired `t`-dynamic system (`eq:tdyn`)
with `a = 0, c = 0, t₀ = -1`. -/
theorem ellipticSoliton_dynSystem
    {b sb smb A c₁ lam phi₀ m n f₀ : ℂ} {x₀ : ℝ} {F K H sqH : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b) (hsmb : smb = I * sb)
    (hx₀ : (x₀ : ℂ) ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hparam : 4 * (x₀ : ℂ) ^ 2 * A ^ 2 = n ^ 2 + 4 * m * f₀ * (I * sb))
    (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hsq : sqH (x + x₀ * t) ^ 2 = H (x + x₀ * t))
    (hsq' : HasDerivAt sqH (deriv H (x + x₀ * t) / (2 * sqH (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    let p := ellipticP b x₀ A lam phi₀ m F K H
    let q := ellipticQ b x₀ A lam phi₀ m F K H
    let phi := ellipticPhi x₀ A phi₀ F K sqH
    let psi := ellipticPsi sb x₀ A phi₀ m F K sqH
    let f := ellipticF sb x₀ A m n F
    let X := symX 0 0 (x₀ : ℂ) (x : ℂ) (t : ℂ)
    let T := symT 0 (-1) (t : ℂ)
    let Fg := symF sb m n f₀ (f x t)
    let phi1 := dynPhi1 0 0 (x₀ : ℂ) lam phi₀ (x : ℂ) (t : ℂ)
    let phi2 := dynPhi2 sb 0 lam n phi₀ (x : ℂ)
    (q x t = -(phi x t ^ 2 / psi x t ^ 2) * p x t +
      2 * (b * sb) * (2 * lam * T + b * X) * phi x t / (T * psi x t) -
      2 * sb * Fg / (T * psi x t ^ 2)) ∧
    (dx f x t = phi x t * psi x t) ∧
    (dx p x t = 2 * I * lam * p x t - smb * p x t ^ 2 * phi x t / psi x t +
      (2 * I * psi x t / (T * phi x t)) *
        (phi2 + b * f x t * m + sb * lam * X + (b * sb) * lam ^ 2 * T) -
      2 * b * I * Fg * p x t / (T * psi x t * phi x t)) ∧
    (dx phi x t = -smb * p x t * phi x t ^ 2 / psi x t +
      (I * phi x t / T) * (2 * b * 0 * (x : ℂ) + 2 * 0 * lam * (t : ℂ) +
        2 * b * (x₀ : ℂ) + 3 * lam * (-1)) -
      (2 * b * I / (T * psi x t)) * (n * f x t + f₀ - smb * m * f x t ^ 2)) ∧
    (dx psi x t = I * (-sb * p x t * phi x t + lam * psi x t)) ∧
    (dt f x t = (Fg - psi x t * phi x t * X) / T) ∧
    (dt p x t = smb * X * phi x t * p x t ^ 2 / (T * psi x t) +
      (m * psi x t ^ 2 - p x t * phi1) / T +
      (2 * b * I * X / (phi x t * psi x t * T ^ 2)) *
        (Fg * p x t - (m * f x t + b * phi2 + (b * sb) * lam * X + sb * lam ^ 2 * T) *
          psi x t ^ 2)) ∧
    (dt phi x t = smb * X * p x t * phi x t ^ 2 / (T * psi x t) -
      (I * phi x t / (2 * T ^ 2)) *
        (4 * b * X ^ 2 +
          T * (2 * sb * f x t * m + 2 * 0 * lam * (x : ℂ) - 2 * 0 * I + n * I - phi₀ * I +
            6 * lam * X)) +
      2 * I * b * Fg * X / (T ^ 2 * psi x t)) ∧
    (dt psi x t = (I / (2 * T)) *
      (2 * sb * X * p x t * phi x t -
        (2 * sb * f x t * m - 2 * 0 * lam * (x : ℂ) + n * I + phi₀ * I + 2 * lam * X) *
          psi x t)) := by
  intro p q phi psi f X T Fg phi1 phi2
  have hred' := hred
  rw [isEllipticReductionAt_def] at hred'
  rcases hred' with ⟨hHne, H', hF, -, -, -⟩
  have hsbne : sb ≠ 0 := sb_ne_zero_of_sq' hb hsb
  have hsqne : sqH (x + x₀ * t) ≠ 0 := fun h0 ↦ hHne (by rw [← hsq, h0, zero_pow two_ne_zero])
  have hsechne : Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0 := by
    rw [Complex.sech_def]; exact inv_ne_zero hcosh
  have hphi_ne : phi x t ≠ 0 := by
    simp only [phi, ellipticPhi_def]
    exact mul_ne_zero (mul_ne_zero hsqne hsechne) (Complex.exp_ne_zero _)
  have hpsi_ne : psi x t ≠ 0 := by
    simp only [psi, ellipticPsi_def]
    have hc : ((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hx₀ (pow_ne_zero 2 hA))
        (mul_ne_zero hm (mul_ne_zero Complex.I_ne_zero hsbne))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hsqne) hsechne) (Complex.exp_ne_zero _)
  have hT : symT 0 (-1) (t : ℂ) ≠ 0 := by simp [symT_def]
  have hdelta : symDelta b 0 0 lam = 0 := by simp [symDelta_def]
  have hlax := ellipticSoliton_isAKNSLaxPairAt hb hsb hx₀ hA hm hred hH'' hsq hsq' hcosh
  rw [isAKNSLaxPairAt_def] at hlax
  rcases hlax with ⟨phix, psix, phit, psit, px, qx, hpx, -, hphix, hpsix, -, hpsit,
    eq_phix, eq_psix, -, eq_psit⟩
  have haux := ellipticSoliton_isAuxFieldAt (lam := lam) (phi₀ := phi₀) (K := K) (n := n)
    hb hsb hx₀ hA hm hHne hsq hF hcosh
  rw [isAuxFieldAt_def] at haux
  rcases haux with ⟨fx, ft, hfx, hft, eq_fx, eq_ft⟩
  have hsym := ellipticSoliton_symmetryInvariance hb hsb hx₀ hA hm hparam hred hH'' hsq hsq' hcosh
  have hpx_eq : dx p x t = px := by rw [dx_def]; exact hpx.deriv
  have hphix_eq : dx phi x t = phix := by rw [dx_def]; exact hphix.deriv
  have hpsix_eq : dx psi x t = psix := by rw [dx_def]; exact hpsix.deriv
  have hpsit_eq : dt psi x t = psit := by rw [dt_def]; exact hpsit.deriv
  have hfx_eq : dx f x t = fx := by rw [dx_def]; exact hfx.deriv
  have hft_eq : dt f x t = ft := by rw [dt_def]; exact hft.deriv
  exact dynSystem_of_symmetryInvariance hb hsb hsmb hT hphi_ne hpsi_ne hdelta
    (hphix_eq ▸ eq_phix) (hpsix_eq ▸ eq_psix) (hpsit_eq ▸ hpx_eq ▸ eq_psit)
    (hfx_eq ▸ eq_fx) (hft_eq ▸ eq_ft) hsym.1 hsym.2.2.1 hsym.2.2.2.1 hsym.2.2.2.2

/-! ### Part 2: Case 2 Painlevé IV Solitons (`c = 1, x₀ = 0, t₀ = 0, a = -2 b λ`) -/

/-- Case 2 Painlevé IV solitons (`eq:PIV`) satisfy all five infinitesimal symmetry-invariance
equations `σ^p = σ^q = σ^φ = σ^ψ = σ^f = 0` (`eq:sym`) for the scaling-Galilean-Möbius symmetry
`a = -2 b λ, c = 1, x₀ = 0, t₀ = 0` whenever `16 A² = n² + 4 m f₀ √(-b)`. -/
theorem pivSoliton_symmetryInvariance
    {b lam x t : ℝ} {A m n f₀ phi₀ sb smb F₃ : ℂ} {F₁ F₂ E tPow sF₁ sE stPow : ℝ → ℂ}
    {U sU : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m ≠ 0)
    (hsb : sb ^ 2 = (b : ℂ)) (hsmb : smb = I * sb)
    (hparam : 16 * A ^ 2 = n ^ 2 + 4 * m * f₀ * smb)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hsF₁ : sF₁ (pivEta b lam x t) ^ 2 = F₁ (pivEta b lam x t))
    (hsE : sE (pivEta b lam x t) ^ 2 = E (pivEta b lam x t))
    (hstPow : stPow t ^ 2 = tPow t) (hsU : sU x t ^ 2 = U x t)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ F₃ (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x)
    (hUt : HasDerivAt (fun r ↦ U x r) (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t)
    (htPow : HasDerivAt tPow ((phi₀ / 2) * tPow t / (t : ℂ)) t)
    (hsF₁' : HasDerivAt sF₁ (F₂ (pivEta b lam x t) / (2 * sF₁ (pivEta b lam x t)))
      (pivEta b lam x t))
    (hsE' : HasDerivAt sE (-I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * sE (pivEta b lam x t)) (pivEta b lam x t))
    (hstPow' : HasDerivAt stPow ((phi₀ / 4) * stPow t / (t : ℂ)) t)
    (hsUx : HasDerivAt (fun z ↦ sU z t)
      (A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * sU x t) x)
    (hsUt : HasDerivAt (fun r ↦ sU x r) (A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * sU x t) t) :
    let p := pivP b lam A m F₁ F₂ E tPow U
    let q := pivQ b lam A m F₁ F₂ E tPow U
    let phi := pivPhi b lam sF₁ sE stPow U sU
    let psi := pivPsi b lam A m smb sF₁ sE stPow U sU
    let f := pivF A m smb n U
    let a : ℂ := -2 * (b : ℂ) * (lam : ℂ)
    sigmaP (b : ℂ) a 1 0 0 m phi₀ (x : ℂ) (t : ℂ) (p x t) (dx p x t) (dt p x t) (psi x t) = 0 ∧
    sigmaQ (b : ℂ) a 1 0 0 m phi₀ (x : ℂ) (t : ℂ) (q x t) (dx q x t) (dt q x t) (phi x t) = 0 ∧
    sigmaPhi (b : ℂ) sb a 1 0 0 m n phi₀ (x : ℂ) (t : ℂ)
      (phi x t) (dx phi x t) (dt phi x t) (f x t) = 0 ∧
    sigmaPsi (b : ℂ) sb a 1 0 0 m n phi₀ (x : ℂ) (t : ℂ)
      (psi x t) (dx psi x t) (dt psi x t) (f x t) = 0 ∧
    sigmaF sb a 1 0 0 m n f₀ (x : ℂ) (t : ℂ) (f x t) (dx f x t) (dt f x t) = 0 := by
  intro p q phi psi f a
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hbne : (b : ℂ) ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hbC, h0, zero_pow two_ne_zero])
  have hsbne : sb ≠ 0 := sb_ne_zero_of_sq' hbC hsb
  have hsmbne : smb ≠ 0 := by rw [hsmb]; exact mul_ne_zero Complex.I_ne_zero hsbne
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hsE0 : sE (pivEta b lam x t) ≠ 0 := fun h0 ↦ hE0 (by rw [← hsE, h0]; ring)
  have hstPow0 : stPow t ≠ 0 := fun h0 ↦ htPow0 (by rw [← hstPow, h0]; ring)
  have hPhase0 : pivPhase b lam x t ≠ 0 := by rw [pivPhase_def]; exact Complex.exp_ne_zero _
  have hHPhase0 : pivHalfPhase b lam x t ≠ 0 := by
    rw [pivHalfPhase_def]; exact Complex.exp_ne_zero _
  have hHPhase_sq : pivHalfPhase b lam x t ^ 2 = pivPhase b lam x t := by
    rw [pivHalfPhase_def, pivPhase_def, sq, ← Complex.exp_add]; congr 1; ring
  set X : ℂ := (x : ℂ) - 2 * (b : ℂ) * (lam : ℂ) * (t : ℂ)
  set T : ℂ := 2 * (t : ℂ)
  have hX_eq : symX a 1 0 (x : ℂ) (t : ℂ) = X := by simp only [symX_def, a, X]; ring
  have hT_eq : symT 1 0 (t : ℂ) = T := by simp only [symT_def, T]; ring
  have hDeta := hasTransportDerivAt_pivEta_zero ht (hasDerivAt_ofReal_var (pivEta b lam x t))
  have hDF₁ := hasTransportDerivAt_pivEta_zero ht hF₁
  have hDF₂ := hasTransportDerivAt_pivEta_zero ht hF₂
  have hDE := hasTransportDerivAt_pivEta_zero ht hE
  have hDsF₁ := hasTransportDerivAt_pivEta_zero ht hsF₁'
  have hDsE := hasTransportDerivAt_pivEta_zero ht hsE'
  have hDt : HasTransportDerivAt X T (fun _ r ↦ (r : ℂ)) (2 * (t : ℂ)) x t :=
    (hasTransportDerivAt_of_t_only (hasDerivAt_ofReal_var t)).congr_val (by simp only [T]; ring)
  have hDsqrt : HasTransportDerivAt X T (fun _ r ↦ (Real.sqrt r : ℂ)) (Real.sqrt t : ℂ) x t := by
    have hsqt : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ)) (1 / (2 * (Real.sqrt t : ℂ))) t := by
      have h := (hasDerivAt_ofReal_var (Real.sqrt t)).scomp t (Real.hasDerivAt_sqrt ht.ne')
      simpa only [Function.comp_def, Complex.real_smul, mul_one, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
    refine (hasTransportDerivAt_of_t_only hsqt).congr_val ?_
    dsimp only [T]; rw [← hst_sq]; field_simp [hst]
  have hDtPow : HasTransportDerivAt X T (fun _ r ↦ tPow r) (phi₀ * tPow t) x t := by
    refine (hasTransportDerivAt_of_t_only htPow).congr_val ?_
    dsimp only [T]; field_simp [ht0]
  have hDstPow : HasTransportDerivAt X T (fun _ r ↦ stPow r) ((phi₀ / 2) * stPow t) x t := by
    refine (hasTransportDerivAt_of_t_only hstPow').congr_val ?_
    dsimp only [T]; field_simp [ht0]; ring
  have hDx : HasTransportDerivAt X T (fun y _ ↦ (y : ℂ)) X x t :=
    ⟨1, 0, hasDerivAt_ofReal_var x, hasDerivAt_const t (x : ℂ), by ring⟩
  have hDPhase : HasTransportDerivAt X T (pivPhase b lam)
      (2 * I * (lam : ℂ) * (x : ℂ) * pivPhase b lam x t) x t := by
    have harg := (hDx.const_mul (2 * I * (lam : ℂ))).add
      (hDt.const_mul (2 * I * (b : ℂ) * (lam : ℂ) ^ 2))
    refine (harg.cexp.congr_fun (fun y r ↦ (pivPhase_def b lam y r).symm)).congr_val ?_
    rw [pivPhase_def]; dsimp only [X]; ring
  have hDHPhase : HasTransportDerivAt X T (pivHalfPhase b lam)
      (I * (lam : ℂ) * (x : ℂ) * pivHalfPhase b lam x t) x t := by
    have harg := (hDx.const_mul (I * (lam : ℂ))).add
      (hDt.const_mul (I * (b : ℂ) * (lam : ℂ) ^ 2))
    refine (harg.cexp.congr_fun (fun y r ↦ (pivHalfPhase_def b lam y r).symm)).congr_val ?_
    rw [pivHalfPhase_def]; dsimp only [X]; ring
  have hDU : HasTransportDerivAt X T U (4 * A * U x t) x t := by
    refine ⟨_, _, hUx, hUt, ?_⟩
    dsimp only [X, T]; rw [pivEta_def]; push_cast; field_simp [hst, ht0]; rw [hst_sq]; ring
  have hDsU : HasTransportDerivAt X T sU (2 * A * sU x t) x t := by
    refine ⟨_, _, hsUx, hsUt, ?_⟩
    dsimp only [X, T]; rw [pivEta_def]; push_cast; field_simp [hst, ht0]; rw [hst_sq]; ring
  have hDratio : HasTransportDerivAt X T (fun y r ↦ (U y r - 1) / (U y r + 1))
      (8 * A * U x t / (U x t + 1) ^ 2) x t :=
    ((hDU.sub (hasTransportDerivAt_const X T 1 x t)).div
      (hDU.add (hasTransportDerivAt_const X T 1 x t)) hU0).congr_val (by ring)
  have hDsechU : HasTransportDerivAt X T (fun y r ↦ 2 * sU y r / (U y r + 1))
      ((-2 * A * ((U x t - 1) / (U x t + 1))) * (2 * sU x t / (U x t + 1))) x t := by
    refine ((hDsU.const_mul 2).div (hDU.add (hasTransportDerivAt_const X T 1 x t)) hU0).congr_val ?_
    field_simp [hU0]; ring
  have hf_elim : 2 * I * sb * m * f x t = n + 4 * A * ((U x t - 1) / (U x t + 1)) := by
    simp only [f, pivF_def, hsmb]; field_simp [hm, hsbne, Complex.I_ne_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- sigmaP = 0
    have hpre : HasTransportDerivAt X T
        (fun y r ↦ -((b : ℂ) * A ^ 2 * tPow r / (m * F₁ (pivEta b lam y r))))
        (phi₀ * -((b : ℂ) * A ^ 2 * tPow t / (m * F₁ (pivEta b lam x t)))) x t := by
      refine (((hDtPow.const_mul ((b : ℂ) * A ^ 2)).div (hDF₁.const_mul m)
        (mul_ne_zero hm hF₁0)).neg).congr_val ?_
      field_simp [hm, hF₁0]; ring
    have hmid : HasTransportDerivAt X T
        (fun y r ↦ 2 * A * F₁ (pivEta b lam y r) ^ 2 * ((U y r - 1) / (U y r + 1)) +
          I * (b : ℂ) * (pivEta b lam y r : ℂ) * F₁ (pivEta b lam y r) -
          2 * I * (b : ℂ) - F₂ (pivEta b lam y r))
        (16 * A ^ 2 * F₁ (pivEta b lam x t) ^ 2 * U x t / (U x t + 1) ^ 2) x t :=
      (((((hDF₁.sq.const_mul (2 * A)).mul hDratio).add
        ((hDeta.const_mul (I * (b : ℂ))).mul hDF₁)).sub
        (hasTransportDerivAt_const X T (2 * I * (b : ℂ)) x t)).sub hDF₂).congr_val (by ring)
    have hPE : HasTransportDerivAt X T (fun y r ↦ pivPhase b lam y r * E (pivEta b lam y r))
        (2 * I * (lam : ℂ) * (x : ℂ) * (pivPhase b lam x t * E (pivEta b lam x t))) x t :=
      (hDPhase.mul hDE).congr_val (by ring)
    have hDp : HasTransportDerivAt X T p
        ((phi₀ + 2 * I * (lam : ℂ) * (x : ℂ)) * p x t -
          16 * (b : ℂ) * A ^ 4 * tPow t * F₁ (pivEta b lam x t) * U x t /
            (m * (U x t + 1) ^ 2) * (pivPhase b lam x t * E (pivEta b lam x t))) x t := by
      refine (((hpre.mul hmid).mul hPE).congr_fun
        (fun y r ↦ (pivP_def b lam A m F₁ F₂ E tPow U y r).symm)).congr_val ?_
      dsimp only [p]; rw [pivP_def]; field_simp [hm, hF₁0, hU0]; ring
    have hpsi2 : m * psi x t ^ 2 =
        -(16 * (b : ℂ) * A ^ 4 * tPow t * F₁ (pivEta b lam x t) * U x t /
          (m * (U x t + 1) ^ 2) * (pivPhase b lam x t * E (pivEta b lam x t))) := by
      simp only [psi, pivPsi_def]
      calc m * ((2 * A ^ 2 / (m * smb)) * sF₁ (pivEta b lam x t) * stPow t *
              (2 * sU x t / (U x t + 1)) *
              (pivHalfPhase b lam x t * sE (pivEta b lam x t))) ^ 2
          = (16 * m * A ^ 4 / (m ^ 2 * smb ^ 2)) * sF₁ (pivEta b lam x t) ^ 2 * stPow t ^ 2 *
              (sU x t ^ 2 / (U x t + 1) ^ 2) *
              (pivHalfPhase b lam x t ^ 2 * sE (pivEta b lam x t) ^ 2) := by
            field_simp [hm, hsmbne, hU0]; ring
        _ = -(16 * (b : ℂ) * A ^ 4 * tPow t * F₁ (pivEta b lam x t) * U x t /
              (m * (U x t + 1) ^ 2) * (pivPhase b lam x t * E (pivEta b lam x t))) := by
            rw [hsF₁, hstPow, hsU, hHPhase_sq, hsE, hsmb]
            have hsmb2 : (I * sb) ^ 2 = -(b : ℂ) := by rw [mul_pow, Complex.I_sq, hsb]; ring
            rw [hsmb2]; field_simp [hm, hbne, hU0]
            rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1]; ring)
    simp only [sigmaP_def, symP_def, hX_eq, hT_eq]
    have ha_b : -I * (b : ℂ) * a * (x : ℂ) * p x t = 2 * I * (lam : ℂ) * (x : ℂ) * p x t := by
      dsimp only [a]; linear_combination 2 * I * (lam : ℂ) * (x : ℂ) * p x t * hbC
    linear_combination ha_b + hpsi2 - hDp.eq_val
  · -- sigmaQ = 0
    have htp_t : HasTransportDerivAt X T (fun _ r ↦ (tPow r * (r : ℂ))⁻¹)
        (-(2 + phi₀) * (tPow t * (t : ℂ))⁻¹) x t := by
      refine ((hDtPow.mul hDt).inv (mul_ne_zero htPow0 ht0)).congr_val ?_
      field_simp [htPow0, ht0]; ring
    have hpre : HasTransportDerivAt X T
        (fun y r ↦ -(m * (tPow r * (r : ℂ))⁻¹ / (4 * A ^ 2 * F₁ (pivEta b lam y r))))
        (-(2 + phi₀) * -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2 * F₁ (pivEta b lam x t)))) x t := by
      refine (((htp_t.const_mul m).div (hDF₁.const_mul (4 * A ^ 2))
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA)) hF₁0)).neg).congr_val ?_
      field_simp [hA, hF₁0]; ring
    have hmid : HasTransportDerivAt X T
        (fun y r ↦ 2 * A * F₁ (pivEta b lam y r) ^ 2 * ((U y r - 1) / (U y r + 1)) -
          I * (b : ℂ) * (pivEta b lam y r : ℂ) * F₁ (pivEta b lam y r) +
          2 * I * (b : ℂ) - F₂ (pivEta b lam y r))
        (16 * A ^ 2 * F₁ (pivEta b lam x t) ^ 2 * U x t / (U x t + 1) ^ 2) x t :=
      (((((hDF₁.sq.const_mul (2 * A)).mul hDratio).sub
        ((hDeta.const_mul (I * (b : ℂ))).mul hDF₁)).add
        (hasTransportDerivAt_const X T (2 * I * (b : ℂ)) x t)).sub hDF₂).congr_val (by ring)
    have hPEinv : HasTransportDerivAt X T
        (fun y r ↦ (pivPhase b lam y r * E (pivEta b lam y r))⁻¹)
        (-2 * I * (lam : ℂ) * (x : ℂ) * (pivPhase b lam x t * E (pivEta b lam x t))⁻¹) x t := by
      refine ((hDPhase.mul hDE).inv (mul_ne_zero hPhase0 hE0)).congr_val ?_
      field_simp [hPhase0, hE0]; ring
    have hDq : HasTransportDerivAt X T q
        ((-2 - phi₀ - 2 * I * (lam : ℂ) * (x : ℂ)) * q x t -
          4 * m * (tPow t * (t : ℂ))⁻¹ * F₁ (pivEta b lam x t) * U x t / (U x t + 1) ^ 2 *
            (pivPhase b lam x t * E (pivEta b lam x t))⁻¹) x t := by
      refine (((hpre.mul hmid).mul hPEinv).congr_fun
        (fun y r ↦ (pivQ_def b lam A m F₁ F₂ E tPow U y r).symm)).congr_val ?_
      dsimp only [q]; rw [pivQ_def]; field_simp [hA, hF₁0, hU0]; ring
    have hphi2 : m * phi x t ^ 2 =
        4 * m * (tPow t * (t : ℂ))⁻¹ * F₁ (pivEta b lam x t) * U x t / (U x t + 1) ^ 2 *
          (pivPhase b lam x t * E (pivEta b lam x t))⁻¹ := by
      simp only [phi, pivPhi_def]
      calc m * (sF₁ (pivEta b lam x t) * ((Real.sqrt t : ℂ) * stPow t)⁻¹ *
              (2 * sU x t / (U x t + 1)) *
              (pivHalfPhase b lam x t * sE (pivEta b lam x t))⁻¹) ^ 2
          = 4 * m * sF₁ (pivEta b lam x t) ^ 2 * (((Real.sqrt t : ℂ) ^ 2 * stPow t ^ 2)⁻¹) *
              (sU x t ^ 2 / (U x t + 1) ^ 2) *
              (pivHalfPhase b lam x t ^ 2 * sE (pivEta b lam x t) ^ 2)⁻¹ := by
            field_simp [hst, hstPow0, hU0, hHPhase0, hsE0]; ring
        _ = 4 * m * (tPow t * (t : ℂ))⁻¹ * F₁ (pivEta b lam x t) * U x t / (U x t + 1) ^ 2 *
              (pivPhase b lam x t * E (pivEta b lam x t))⁻¹ := by
            rw [hsF₁, hst_sq, hstPow, hsU, hHPhase_sq, hsE, mul_comm (t : ℂ) (tPow t)]; ring
    simp only [sigmaQ_def, symQ_def, hX_eq, hT_eq]
    have ha_b : I * (b : ℂ) * a * (x : ℂ) * q x t = -2 * I * (lam : ℂ) * (x : ℂ) * q x t := by
      dsimp only [a]; linear_combination -2 * I * (lam : ℂ) * (x : ℂ) * q x t * hbC
    linear_combination ha_b - hphi2 - hDq.eq_val
  · -- sigmaPhi = 0
    have hden_t : HasTransportDerivAt X T (fun _ r ↦ ((Real.sqrt r : ℂ) * stPow r)⁻¹)
        (-(1 + phi₀ / 2) * ((Real.sqrt t : ℂ) * stPow t)⁻¹) x t := by
      refine ((hDsqrt.mul hDstPow).inv (mul_ne_zero hst hstPow0)).congr_val ?_
      field_simp [hst, hstPow0]
    have hHPEinv : HasTransportDerivAt X T
        (fun y r ↦ (pivHalfPhase b lam y r * sE (pivEta b lam y r))⁻¹)
        (-I * (lam : ℂ) * (x : ℂ) * (pivHalfPhase b lam x t * sE (pivEta b lam x t))⁻¹) x t := by
      refine ((hDHPhase.mul hDsE).inv (mul_ne_zero hHPhase0 hsE0)).congr_val ?_
      field_simp [hHPhase0, hsE0]; ring
    have hDphi : HasTransportDerivAt X T phi
        ((-1 - phi₀ / 2 - 2 * A * ((U x t - 1) / (U x t + 1)) - I * (lam : ℂ) * (x : ℂ)) *
          phi x t) x t := by
      refine ((((hDsF₁.mul hden_t).mul hDsechU).mul hHPEinv).congr_fun
        (fun y r ↦ (pivPhi_def b lam sF₁ sE stPow U sU y r).symm)).congr_val ?_
      dsimp only [phi]; rw [pivPhi_def]; ring
    simp only [sigmaPhi_def, symPhi_def, hX_eq, hT_eq, a]
    linear_combination -I * (lam : ℂ) * (x : ℂ) * phi x t * hbC -
      (1 / 2 : ℂ) * phi x t * hf_elim - hDphi.eq_val
  · -- sigmaPsi = 0
    have hHPE : HasTransportDerivAt X T (fun y r ↦ pivHalfPhase b lam y r * sE (pivEta b lam y r))
        (I * (lam : ℂ) * (x : ℂ) * (pivHalfPhase b lam x t * sE (pivEta b lam x t))) x t :=
      (hDHPhase.mul hDsE).congr_val (by ring)
    have hDpsi : HasTransportDerivAt X T psi
        ((phi₀ / 2 - 2 * A * ((U x t - 1) / (U x t + 1)) + I * (lam : ℂ) * (x : ℂ)) *
          psi x t) x t := by
      have h1 := (((hDsF₁.mul hDstPow).mul hDsechU).mul hHPE).const_mul (2 * A ^ 2 / (m * smb))
      refine (h1.congr_fun (fun y r ↦ by dsimp only [psi]; rw [pivPsi_def]; ring)).congr_val ?_
      dsimp only [psi]; rw [pivPsi_def]; ring
    simp only [sigmaPsi_def, symPsi_def, hX_eq, hT_eq, a]
    linear_combination I * (lam : ℂ) * (x : ℂ) * psi x t * hbC -
      (1 / 2 : ℂ) * psi x t * hf_elim - hDpsi.eq_val
  · -- sigmaF = 0
    have hDf : HasTransportDerivAt X T f
        (16 * A ^ 2 * U x t / (m * smb * (U x t + 1) ^ 2)) x t := by
      have h1 := ((hasTransportDerivAt_const X T n x t).add
        (hDratio.const_mul (4 * A))).const_mul (1 / (2 * m * smb))
      refine (h1.congr_fun (fun y r ↦ (pivF_def A m smb n U y r).symm)).congr_val ?_
      field_simp [hm, hsmbne, hU0]; ring
    have hsym : -I * sb * m * f x t ^ 2 + n * f x t + f₀ =
        16 * A ^ 2 * U x t / (m * smb * (U x t + 1) ^ 2) := by
      simp only [f, pivF_def]
      rw [show -I * sb * m = -(m * smb) by rw [hsmb]; ring]
      field_simp [hm, hsmbne, hU0]
      linear_combination -(U x t + 1) ^ 2 * hparam
    simp only [sigmaF_def, symF_def, hX_eq, hT_eq]
    linear_combination hsym - hDf.eq_val

/-- Case 2 Painlevé IV solitons (`eq:PIV`) satisfy all nine equations of the repaired `q`-relation
(`eq:q`), the `x`-dynamic system (`eq:xdyn`), and the repaired `t`-dynamic system (`eq:tdyn`)
with `a = -2 b λ, c = 1, x₀ = 0, t₀ = 0`. -/
theorem pivSoliton_dynSystem
    {b lam x t : ℝ} {A m n f₀ phi₀ sb smb : ℂ} {F₁ F₂ E tPow sF₁ sE stPow : ℝ → ℂ}
    {U sU : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m ≠ 0)
    (hsb : sb ^ 2 = (b : ℂ)) (hsmb : smb = I * sb)
    (hparam : 16 * A ^ 2 = n ^ 2 + 4 * m * f₀ * smb)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU_ne : U x t ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hsF₁ : sF₁ (pivEta b lam x t) ^ 2 = F₁ (pivEta b lam x t))
    (hsE : sE (pivEta b lam x t) ^ 2 = E (pivEta b lam x t))
    (hstPow : stPow t ^ 2 = tPow t) (hsU : sU x t ^ 2 = U x t)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x)
    (hUt : HasDerivAt (fun r ↦ U x r) (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t)
    (htPow : HasDerivAt tPow ((phi₀ / 2) * tPow t / (t : ℂ)) t)
    (hsF₁' : HasDerivAt sF₁ (F₂ (pivEta b lam x t) / (2 * sF₁ (pivEta b lam x t)))
      (pivEta b lam x t))
    (hsE' : HasDerivAt sE (-I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * sE (pivEta b lam x t)) (pivEta b lam x t))
    (hstPow' : HasDerivAt stPow ((phi₀ / 4) * stPow t / (t : ℂ)) t)
    (hsUx : HasDerivAt (fun z ↦ sU z t)
      (A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * sU x t) x)
    (hsUt : HasDerivAt (fun r ↦ sU x r) (A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * sU x t) t) :
    let p := pivP b lam A m F₁ F₂ E tPow U
    let q := pivQ b lam A m F₁ F₂ E tPow U
    let phi := pivPhi b lam sF₁ sE stPow U sU
    let psi := pivPsi b lam A m smb sF₁ sE stPow U sU
    let f := pivF A m smb n U
    let a : ℂ := -2 * (b : ℂ) * (lam : ℂ)
    let X := symX a 1 0 (x : ℂ) (t : ℂ)
    let T := symT 1 0 (t : ℂ)
    let Fg := symF sb m n f₀ (f x t)
    let phi1 := dynPhi1 a 1 0 (lam : ℂ) phi₀ (x : ℂ) (t : ℂ)
    let phi2 := dynPhi2 sb 1 (lam : ℂ) n phi₀ (x : ℂ)
    (q x t = -(phi x t ^ 2 / psi x t ^ 2) * p x t +
      2 * ((b : ℂ) * sb) * (2 * (lam : ℂ) * T + (b : ℂ) * X) * phi x t / (T * psi x t) -
      2 * sb * Fg / (T * psi x t ^ 2)) ∧
    (dx f x t = phi x t * psi x t) ∧
    (dx p x t = 2 * I * (lam : ℂ) * p x t - smb * p x t ^ 2 * phi x t / psi x t +
      (2 * I * psi x t / (T * phi x t)) *
        (phi2 + (b : ℂ) * f x t * m + sb * (lam : ℂ) * X + ((b : ℂ) * sb) * (lam : ℂ) ^ 2 * T) -
      2 * (b : ℂ) * I * Fg * p x t / (T * psi x t * phi x t)) ∧
    (dx phi x t = -smb * p x t * phi x t ^ 2 / psi x t +
      (I * phi x t / T) *
        (2 * (b : ℂ) * 1 * (x : ℂ) + 2 * 1 * (lam : ℂ) * (t : ℂ) +
          2 * (b : ℂ) * 0 + 3 * (lam : ℂ) * 0) -
      (2 * (b : ℂ) * I / (T * psi x t)) * (n * f x t + f₀ - smb * m * f x t ^ 2)) ∧
    (dx psi x t = I * (-sb * p x t * phi x t + (lam : ℂ) * psi x t)) ∧
    (dt f x t = (Fg - psi x t * phi x t * X) / T) ∧
    (dt p x t = smb * X * phi x t * p x t ^ 2 / (T * psi x t) +
      (m * psi x t ^ 2 - p x t * phi1) / T +
      (2 * (b : ℂ) * I * X / (phi x t * psi x t * T ^ 2)) *
        (Fg * p x t -
          (m * f x t + (b : ℂ) * phi2 + ((b : ℂ) * sb) * (lam : ℂ) * X +
            sb * (lam : ℂ) ^ 2 * T) * psi x t ^ 2)) ∧
    (dt phi x t = smb * X * p x t * phi x t ^ 2 / (T * psi x t) -
      (I * phi x t / (2 * T ^ 2)) *
        (4 * (b : ℂ) * X ^ 2 +
          T * (2 * sb * f x t * m + 2 * 1 * (lam : ℂ) * (x : ℂ) - 2 * 1 * I + n * I - phi₀ * I +
            6 * (lam : ℂ) * X)) +
      2 * I * (b : ℂ) * Fg * X / (T ^ 2 * psi x t)) ∧
    (dt psi x t = (I / (2 * T)) *
      (2 * sb * X * p x t * phi x t -
        (2 * sb * f x t * m - 2 * 1 * (lam : ℂ) * (x : ℂ) + n * I + phi₀ * I +
          2 * (lam : ℂ) * X) * psi x t)) := by
  intro p q phi psi f a X T Fg phi1 phi2
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hsbne : sb ≠ 0 := sb_ne_zero_of_sq' hbC hsb
  have hsmbne : smb ≠ 0 := by rw [hsmb]; exact mul_ne_zero Complex.I_ne_zero hsbne
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsF₁0 : sF₁ (pivEta b lam x t) ≠ 0 := fun h0 ↦ hF₁0 (by rw [← hsF₁, h0]; ring)
  have hsE0 : sE (pivEta b lam x t) ≠ 0 := fun h0 ↦ hE0 (by rw [← hsE, h0]; ring)
  have hstPow0 : stPow t ≠ 0 := fun h0 ↦ htPow0 (by rw [← hstPow, h0]; ring)
  have hsU0 : sU x t ≠ 0 := fun h0 ↦ hU_ne (by rw [← hsU, h0]; ring)
  have hHPhase0 : pivHalfPhase b lam x t ≠ 0 := by
    rw [pivHalfPhase_def]; exact Complex.exp_ne_zero _
  have hphi_ne : phi x t ≠ 0 := by
    simp only [phi, pivPhi_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsF₁0 (inv_ne_zero (mul_ne_zero hst hstPow0)))
      (div_ne_zero (mul_ne_zero two_ne_zero hsU0) hU0))
      (inv_ne_zero (mul_ne_zero hHPhase0 hsE0))
  have hpsi_ne : psi x t ≠ 0 := by
    simp only [psi, pivPsi_def]
    have hc : 2 * A ^ 2 / (m * smb) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hA)) (mul_ne_zero hm hsmbne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hsF₁0) hstPow0)
      (div_ne_zero (mul_ne_zero two_ne_zero hsU0) hU0))
      (mul_ne_zero hHPhase0 hsE0)
  have hT : symT 1 0 (t : ℂ) ≠ 0 := by
    simp only [symT_def, mul_one, add_zero]; exact mul_ne_zero two_ne_zero ht0
  have hdelta : symDelta (b : ℂ) a 1 (lam : ℂ) = 0 := by
    simp only [symDelta_def, a]; linear_combination (lam : ℂ) * hbC
  have hlax := pivSoliton_isAKNSLaxPairAt hb ht hA hm hsb hsmb hF₁0 hU0 hE0 htPow0
    hsF₁ hsE hstPow hF₁ hF₂ hE hUx hUt hsF₁' hsE' hstPow' hsUx hsUt
  rw [isAKNSLaxPairAt_def] at hlax
  rcases hlax with ⟨phix, psix, phit, psit, px, qx, hpx, -, hphix, hpsix, -, hpsit,
    eq_phix, eq_psix, -, eq_psit⟩
  have haux := pivSoliton_isAuxFieldAt (n := n) (F₂ := F₂) hb ht hA hm hsb hsmb hF₁0 hU0 hE0 htPow0
    hsF₁ hsE hstPow hsU hUx hUt
  rw [isAuxFieldAt_def] at haux
  rcases haux with ⟨fx, ft, hfx, hft, eq_fx, eq_ft⟩
  have hsym := pivSoliton_symmetryInvariance hb ht hA hm hsb hsmb hparam hF₁0 hU0 hE0 htPow0
    hsF₁ hsE hstPow hsU hF₁ hF₂ hE hUx hUt htPow hsF₁' hsE' hstPow' hsUx hsUt
  have hpx_eq : dx p x t = px := by rw [dx_def]; exact hpx.deriv
  have hphix_eq : dx phi x t = phix := by rw [dx_def]; exact hphix.deriv
  have hpsix_eq : dx psi x t = psix := by rw [dx_def]; exact hpsix.deriv
  have hpsit_eq : dt psi x t = psit := by rw [dt_def]; exact hpsit.deriv
  have hfx_eq : dx f x t = fx := by rw [dx_def]; exact hfx.deriv
  have hft_eq : dt f x t = ft := by rw [dt_def]; exact hft.deriv
  exact dynSystem_of_symmetryInvariance hbC hsb hsmb hT hphi_ne hpsi_ne hdelta
    (hphix_eq ▸ eq_phix) (hpsix_eq ▸ eq_psix) (hpsit_eq ▸ hpx_eq ▸ eq_psit)
    (hfx_eq ▸ eq_fx) (hft_eq ▸ eq_ft) hsym.1 hsym.2.2.1 hsym.2.2.2.1 hsym.2.2.2.2

/-! ### Part 3: Unconditional Non-Vacuity Witnesses -/

/-- Unconditional non-vacuity witness for Case 1 symmetry invariance and dynamic systems:
the non-constant dark soliton `F(ξ) = ξ`, `K(ξ) = 0`, `H(ξ) = 1`, `sqH(ξ) = 1` with
`(b, sb, smb, x₀, A, c₁, λ, φ₀, m, n, f₀) = (1, 1, i, 1, 1, -8, 0, -i, 1, 2, 0)` simultaneously
inhabits every hypothesis of `ellipticSoliton_symmetryInvariance` and
`ellipticSoliton_dynSystem` everywhere on `ℝ × ℝ`. -/
theorem ellipticSoliton_dynSystem_nonvacuous (x t : ℝ) :
    let F : ℝ → ℂ := fun ξ ↦ (ξ : ℂ);
    let K : ℝ → ℂ := fun _ ↦ 0;
    let H : ℝ → ℂ := fun _ ↦ 1;
    let sqH : ℝ → ℂ := fun _ ↦ 1;
    (1 : ℂ) ^ 2 = 1 ∧ (1 : ℂ) ^ 2 = 1 ∧ (I : ℂ) = I * 1 ∧
    ((1 : ℝ) : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧
    4 * ((1 : ℝ) : ℂ) ^ 2 * (1 : ℂ) ^ 2 = (2 : ℂ) ^ 2 + 4 * 1 * 0 * (I * 1) ∧
    IsEllipticReductionAt 1 ((1 : ℝ) : ℂ) 1 (-8) 0 (-I) F K H (x + 1 * t) ∧
    HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv 1 ((1 : ℝ) : ℂ) 1 (-8) 0 (-I) (H (x + 1 * t))) (x + 1 * t) ∧
    sqH (x + 1 * t) ^ 2 = H (x + 1 * t) ∧
    HasDerivAt sqH (deriv H (x + 1 * t) / (2 * sqH (x + 1 * t))) (x + 1 * t) ∧
    Complex.cosh (1 * (F (x + 1 * t) - ((1 : ℝ) : ℂ) * (t : ℂ))) ≠ 0 := by
  intro F K H sqH
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hderivH : deriv H = fun _ ↦ 0 := by
    funext u; exact (hasDerivAt_const u (1 : ℂ)).deriv
  refine ⟨by norm_num, by norm_num, by ring, by norm_num, by norm_num, by norm_num,
    by simp only [Complex.ofReal_one]; ring,
    ?_, ?_, by simp [sqH, H], ?_, ?_⟩
  · rw [isEllipticReductionAt_def]
    refine ⟨by simp [H], 0, hasDerivAt_ofReal_var (x + 1 * t), ?_, hasDerivAt_const _ (1 : ℂ), ?_⟩
    · convert hasDerivAt_const (x + 1 * t) (0 : ℂ) using 1
      simp only [H]; ring
    · simp only [H]
      linear_combination 4 * hI2
  · rw [hderivH, ellipticQuarticHalfDeriv_def]
    convert hasDerivAt_const (x + 1 * t) (0 : ℂ) using 1
    simp only [H]
    linear_combination -4 * hI2
  · rw [hderivH]
    convert hasDerivAt_const (x + 1 * t) (1 : ℂ) using 1
    simp only [sqH]; ring
  · dsimp only [F]
    have harg : (1 : ℂ) * (((x + 1 * t : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * (t : ℂ)) = (x : ℂ) := by
      push_cast; ring
    rw [harg]
    intro h0
    have hre := congrArg Complex.re h0
    rw [← Complex.ofReal_cosh, Complex.ofReal_re, Complex.zero_re] at hre
    exact (Real.cosh_pos x).ne' hre

/-- Unconditional non-vacuity witness for Case 2 symmetry invariance and dynamic systems:
the rational-exponential solution `F₁(η) = 6 / η`, `E(η) = exp(-(1/3) i η²)`,
`tPow(r) = (√r)⁻¹`, `U(y, r) = y r^{-1/3}` at
`(b, sb, smb, λ, A, m, n, f₀, φ₀, x, t) = (1, 1, i, 0, 1/12, 1, 1/3, 0, -1, 1, 1)` simultaneously
inhabits every hypothesis of `pivSoliton_symmetryInvariance` and `pivSoliton_dynSystem`. -/
theorem pivSoliton_dynSystem_nonvacuous :
    let F₁ : ℝ → ℂ := fun η ↦ 6 / (η : ℂ);
    let F₂ : ℝ → ℂ := fun η ↦ -6 / (η : ℂ) ^ 2;
    let E : ℝ → ℂ := fun η ↦ Complex.exp (-(1 / 3 : ℂ) * I * (η : ℂ) ^ 2);
    let tPow : ℝ → ℂ := fun r ↦ (Real.sqrt r : ℂ)⁻¹;
    let U : ℝ → ℝ → ℂ := fun y r ↦ (y : ℂ) * ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ);
    let sF₁ : ℝ → ℂ := fun η ↦ (Real.sqrt 6 : ℂ) * (Real.sqrt η : ℂ)⁻¹;
    let sE : ℝ → ℂ := fun η ↦ Complex.exp (-(1 / 6 : ℂ) * I * (η : ℂ) ^ 2);
    let stPow : ℝ → ℂ := fun r ↦ ((r ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ);
    let sU : ℝ → ℝ → ℂ := fun y r ↦ (Real.sqrt y : ℂ) * ((r ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ);
    (1 : ℝ) ^ 2 = 1 ∧ (0 : ℝ) < 1 ∧ (1 / 12 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧
    (1 : ℂ) ^ 2 = ((1 : ℝ) : ℂ) ∧ (I : ℂ) = I * 1 ∧
    16 * (1 / 12 : ℂ) ^ 2 = (1 / 3 : ℂ) ^ 2 + 4 * 1 * 0 * I ∧
    F₁ (pivEta 1 0 1 1) ≠ 0 ∧ U 1 1 ≠ 0 ∧ U 1 1 + 1 ≠ 0 ∧
    E (pivEta 1 0 1 1) ≠ 0 ∧ tPow 1 ≠ 0 ∧
    sF₁ (pivEta 1 0 1 1) ^ 2 = F₁ (pivEta 1 0 1 1) ∧
    sE (pivEta 1 0 1 1) ^ 2 = E (pivEta 1 0 1 1) ∧
    stPow 1 ^ 2 = tPow 1 ∧ sU 1 1 ^ 2 = U 1 1 ∧
    HasDerivAt F₁ (F₂ (pivEta 1 0 1 1)) (pivEta 1 0 1 1) ∧
    HasDerivAt F₂ (pivF3 ((1 : ℝ) : ℂ) (1 / 12) (-1) F₁ F₂ (pivEta 1 0 1 1)) (pivEta 1 0 1 1) ∧
    HasDerivAt E (-2 * I * ((1 : ℝ) : ℂ) * ((pivEta 1 0 1 1 : ℂ) / 2 -
      (F₁ (pivEta 1 0 1 1))⁻¹) * E (pivEta 1 0 1 1)) (pivEta 1 0 1 1) ∧
    HasDerivAt (fun z ↦ U z 1)
      (2 * (1 / 12 : ℂ) * F₁ (pivEta 1 0 1 1) / (Real.sqrt 1 : ℂ) * U 1 1) 1 ∧
    HasDerivAt (fun r ↦ U 1 r) (2 * (1 / 12 : ℂ) * (((1 : ℝ) : ℂ)⁻¹ + F₁ (pivEta 1 0 1 1) *
      ((4 * ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (Real.sqrt 1 : ℂ) - (pivEta 1 0 1 1 : ℂ)) /
        (2 * ((1 : ℝ) : ℂ)))) * U 1 1) 1 ∧
    HasDerivAt tPow (((-1 : ℂ) / 2) * tPow 1 / ((1 : ℝ) : ℂ)) 1 ∧
    HasDerivAt sF₁ (F₂ (pivEta 1 0 1 1) / (2 * sF₁ (pivEta 1 0 1 1))) (pivEta 1 0 1 1) ∧
    HasDerivAt sE (-I * ((1 : ℝ) : ℂ) * ((pivEta 1 0 1 1 : ℂ) / 2 -
      (F₁ (pivEta 1 0 1 1))⁻¹) * sE (pivEta 1 0 1 1)) (pivEta 1 0 1 1) ∧
    HasDerivAt stPow (((-1 : ℂ) / 4) * stPow 1 / ((1 : ℝ) : ℂ)) 1 ∧
    HasDerivAt (fun z ↦ sU z 1)
      ((1 / 12 : ℂ) * F₁ (pivEta 1 0 1 1) / (Real.sqrt 1 : ℂ) * sU 1 1) 1 ∧
    HasDerivAt (fun r ↦ sU 1 r) ((1 / 12 : ℂ) * (((1 : ℝ) : ℂ)⁻¹ + F₁ (pivEta 1 0 1 1) *
      ((4 * ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (Real.sqrt 1 : ℂ) - (pivEta 1 0 1 1 : ℂ)) /
        (2 * ((1 : ℝ) : ℂ)))) * sU 1 1) 1 := by
  intro F₁ F₂ E tPow U sF₁ sE stPow sU
  have hη1 : pivEta 1 0 1 1 = 1 := by rw [pivEta_def]; norm_num
  have hsq6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have hsq6_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hsqrt1 : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ)) (1 / 2 : ℂ) 1 := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := Real.sqrt 1)).scomp 1
      (Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0))
    convert h using 1
    · rfl
    · simp only [Complex.real_smul, Complex.ofRealCLM_apply, Real.sqrt_one, Complex.ofReal_one,
        mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hrpow : ∀ p : ℝ, HasDerivAt (fun r : ℝ ↦ ((r ^ p : ℝ) : ℂ)) (p : ℂ) 1 := fun p ↦ by
    have h := (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ) ^ p)).scomp 1
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)))
    convert h using 1
    · rfl
    · simp only [Complex.real_smul, Complex.ofRealCLM_apply, Real.one_rpow, Complex.ofReal_one,
        mul_one]
  have hsq_ofReal : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ 2) 2 1 := by
    convert (hasDerivAt_ofReal_var (1 : ℝ)).pow 2 using 1
    simp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by ring, by norm_num,
    by rw [hη1]; dsimp only [F₁]; norm_num,
    by dsimp only [U]; norm_num,
    by dsimp only [U]; norm_num,
    by dsimp only [E]; exact Complex.exp_ne_zero _,
    by dsimp only [tPow]; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hη1]; dsimp only [sF₁, F₁]; simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, mul_one]
    simpa using hsq6_sq
  · rw [hη1]; dsimp only [sE, E]; rw [sq, ← Complex.exp_add]; congr 1; ring
  · dsimp only [stPow, tPow]; simp only [Real.one_rpow, Real.sqrt_one, Complex.ofReal_one]; norm_num
  · dsimp only [sU, U]; simp only [Real.sqrt_one, Real.one_rpow, Complex.ofReal_one]; norm_num
  · rw [hη1]
    convert ((hasDerivAt_ofReal_var (1 : ℝ)).inv (by simp)).const_mul (6 : ℂ) using 1
    · funext r; simp only [F₁, div_eq_mul_inv, Pi.inv_apply]
    · dsimp only [F₂]; norm_num
  · rw [hη1]
    have hpow2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ 2) 2 1 := hsq_ofReal
    convert (hpow2.inv (by simp)).const_mul (-6 : ℂ) using 1
    · funext r; simp only [F₂, div_eq_mul_inv, Pi.inv_apply]
    · rw [pivF3_def]; dsimp only [F₁, F₂]; norm_num; ring_nf; rw [Complex.I_sq]; ring
  · rw [hη1]
    convert (hsq_ofReal.const_mul (-(1 / 3 : ℂ) * I)).cexp using 1
    dsimp only [E, F₁]; norm_num; ring
  · rw [hη1]
    have hfun : (fun z : ℝ ↦ U z 1) = (fun z : ℝ ↦ (z : ℂ)) := by
      funext z; simp only [U, Real.one_rpow, Complex.ofReal_one, mul_one]
    rw [hfun]
    convert hasDerivAt_ofReal_var (1 : ℝ) using 1
    dsimp only [F₁, U]; norm_num
  · rw [hη1]
    have hfun : (fun r : ℝ ↦ U 1 r) = (fun r : ℝ ↦ ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) := by
      funext r; simp only [U, Complex.ofReal_one, one_mul]
    rw [hfun]
    convert hrpow (-(1 / 3 : ℝ)) using 1
    dsimp only [F₁, U]; norm_num
  · convert hsqrt1.inv (by simp) using 1
    dsimp only [tPow]; simp only [Real.sqrt_one, Complex.ofReal_one]; norm_num
  · rw [hη1]
    have hd := (hsqrt1.inv (by simp)).const_mul (Real.sqrt 6 : ℂ)
    convert hd using 1
    dsimp only [F₂, sF₁]; simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, mul_one]
    field_simp [hsq6_ne]; rw [hsq6_sq]
  · rw [hη1]
    convert (hsq_ofReal.const_mul (-(1 / 6 : ℂ) * I)).cexp using 1
    dsimp only [sE, F₁]; norm_num; ring
  · convert hrpow (-(1 / 4 : ℝ)) using 1
    dsimp only [stPow]; simp only [Real.one_rpow, Complex.ofReal_one]; norm_num
  · rw [hη1]
    have hfun : (fun z : ℝ ↦ sU z 1) = (fun z : ℝ ↦ (Real.sqrt z : ℂ)) := by
      funext z; simp only [sU, Real.one_rpow, Complex.ofReal_one, mul_one]
    rw [hfun]
    convert hsqrt1 using 1
    dsimp only [F₁, sU]; norm_num
  · rw [hη1]
    have hfun : (fun r : ℝ ↦ sU 1 r) = (fun r : ℝ ↦ ((r ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ)) := by
      funext r; simp only [sU, Real.sqrt_one, Complex.ofReal_one, one_mul]
    rw [hfun]
    convert hrpow (-(1 / 6 : ℝ)) using 1
    dsimp only [F₁, sU]; norm_num

end Papers.arxiv_2602_04498

end
