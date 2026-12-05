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

public import Papers.arxiv_2602_04498.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 2 Painlevé IV Solitons of the AKNS System and NLS Equation

This module formalizes Section 2.2 of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and
S. Y. Lou, *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations*
(`arXiv:2602.04498v3`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2602.04498».pivEta`, `pivPhase`, `pivHalfPhase`, `pivF3`, `pivP`, `pivQ`,
  `pivPhi`, `pivPsi`, `pivF`: branch-cut-free formulation of the Case 2 Painlevé IV soliton fields
  (`eq:PIV`).
- `Papers.«arxiv-2602.04498».pivSoliton_isAKNSSolutionAt`,
  `Papers.«arxiv-2602.04498».pivSoliton_isAuxFieldAt`,
  `Papers.«arxiv-2602.04498».pivSoliton_isAKNSLaxPairAt`: master verification that the Case 2
  ansatz solves the AKNS system, auxiliary field equations, and AKNS Lax pair.
- `Papers.«arxiv-2602.04498».pivSoliton_isSignedNLSSolutionAt`,
  `Papers.«arxiv-2602.04498».pivSoliton_isNLSSolutionAt`: NLS reality reduction (`q = b p^*`) for
  real `F₁, F₂, U, A` and unit-modulus `E`.
- `Papers.«arxiv-2602.04498».pivSoliton_of_exp_log`: bridge corollary recovering the explicit
  `tanh`/`exp`/`log` form of `eq:PIV` from `IsPainleveIVReductionAt`.
- `Papers.«arxiv-2602.04498».eq_PIV_psi_literal_counterexample`,
  `Papers.«arxiv-2602.04498».eq_F_K_eta_literal_counterexample`: counterexamples documenting
  literal discrepancies in `v3` at `eq:PIV` (opposite-sign `t^{-φ₀/4}` in `ψ`, `NLSE.tex:179`)
  and `eq:F` (`K_η` prefactor `√(-b)`, `NLSE.tex:184`).

## Source correspondence
- `eq:PIV`–`eq:F` (`NLSE.tex:171-188`): `pivP`, `pivQ`, `pivPhi`, `pivPsi`, `pivF` (where `F₁`,
  `F₂` represent `F_{2η}`, `F_{2ηη}` of `v3`'s `F₂`), `pivSoliton_isAKNSSolutionAt`,
  `pivSoliton_isAuxFieldAt`, `pivSoliton_isAKNSLaxPairAt`, `pivSoliton_of_exp_log`,
  `pivSoliton_isSignedNLSSolutionAt`, `pivSoliton_isNLSSolutionAt`.
- Source discrepancies (`NLSE.tex:179`, `NLSE.tex:184`): `eq_PIV_psi_literal_counterexample`
  (`v3` still
  has opposite-sign `t^{-φ₀/4}` in `ψ`), `eq_F_K_eta_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex

/-! ### Section 1: Case 2 Painlevé IV Soliton Fields -/

/-- Similarity variable `η = (x + 2 b λ t) / √t` for Case 2 Painlevé IV solitons. -/
noncomputable def pivEta (b lam x t : ℝ) : ℝ := (x + 2 * b * lam * t) / Real.sqrt t

theorem pivEta_def (b lam x t : ℝ) :
    pivEta b lam x t = (x + 2 * b * lam * t) / Real.sqrt t := by rfl

/-- Spatial-temporal phase factor `exp(2 i λ x + 2 i b λ² t)` matching
`exp(-2 i b λ² t + 2 i √t λ η)` for `t > 0`. -/
noncomputable def pivPhase (b lam x t : ℝ) : ℂ :=
  Complex.exp (2 * I * (lam : ℂ) * (x : ℂ) + 2 * I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ))

theorem pivPhase_def (b lam x t : ℝ) :
    pivPhase b lam x t =
      Complex.exp (2 * I * (lam : ℂ) * (x : ℂ) + 2 * I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ)) := by
  rfl

/-- Half-phase factor `exp(i λ x + i b λ² t)` satisfying `pivHalfPhase^2 = pivPhase`. -/
noncomputable def pivHalfPhase (b lam x t : ℝ) : ℂ :=
  Complex.exp (I * (lam : ℂ) * (x : ℂ) + I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ))

theorem pivHalfPhase_def (b lam x t : ℝ) :
    pivHalfPhase b lam x t =
      Complex.exp (I * (lam : ℂ) * (x : ℂ) + I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ)) := by rfl

/-- For `t > 0`, `pivPhase` equals `exp(-2 i b λ² t + 2 i √t λ η)`. -/
theorem pivPhase_eq_exp_eta {b lam x t : ℝ} (ht : 0 < t) :
    pivPhase b lam x t = Complex.exp (-2 * I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ) +
      2 * I * (Real.sqrt t : ℂ) * (lam : ℂ) * (pivEta b lam x t : ℂ)) := by
  rw [pivPhase_def, pivEta_def]
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  congr 1; push_cast; field_simp [hst]; ring

/-- Third derivative `F_{2ηηη}` prescribed by the `F₂`-equation (`eq:F`) divided by `F_{2η}`. -/
noncomputable def pivF3 (b A phi₀ : ℂ) (F₁ F₂ : ℝ → ℂ) (η : ℝ) : ℂ :=
  (2 * A ^ 2 * F₁ η ^ 4 - (1 / 2 : ℂ) * I * (I * (η : ℂ) ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
    4 * (η : ℂ) * F₁ η + (3 / 2 : ℂ) * F₂ η ^ 2 + 6) / F₁ η

theorem pivF3_def (b A phi₀ : ℂ) (F₁ F₂ : ℝ → ℂ) (η : ℝ) :
    pivF3 b A phi₀ F₁ F₂ η =
      (2 * A ^ 2 * F₁ η ^ 4 -
        (1 / 2 : ℂ) * I * (I * (η : ℂ) ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
        4 * (η : ℂ) * F₁ η + (3 / 2 : ℂ) * F₂ η ^ 2 + 6) / F₁ η := by rfl

/-- Branch-cut-free Case 2 Painlevé IV soliton field `p` (`eq:PIV`). -/
noncomputable def pivP (b lam : ℝ) (A m : ℂ) (F₁ F₂ E tPow : ℝ → ℂ) (U : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  -((b : ℂ) * A ^ 2 * tPow t / (m * F₁ η)) *
    (2 * A * F₁ η ^ 2 * ((U x t - 1) / (U x t + 1)) +
      I * (b : ℂ) * (η : ℂ) * F₁ η - 2 * I * (b : ℂ) - F₂ η) * (pivPhase b lam x t * E η)

theorem pivP_def (b lam : ℝ) (A m : ℂ) (F₁ F₂ E tPow : ℝ → ℂ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    pivP b lam A m F₁ F₂ E tPow U x t =
      -((b : ℂ) * A ^ 2 * tPow t / (m * F₁ (pivEta b lam x t))) *
        (2 * A * F₁ (pivEta b lam x t) ^ 2 * ((U x t - 1) / (U x t + 1)) +
          I * (b : ℂ) * (pivEta b lam x t : ℂ) * F₁ (pivEta b lam x t) -
          2 * I * (b : ℂ) - F₂ (pivEta b lam x t)) *
        (pivPhase b lam x t * E (pivEta b lam x t)) := by rfl

/-- Branch-cut-free Case 2 Painlevé IV soliton field `q` (`eq:PIV`). -/
noncomputable def pivQ (b lam : ℝ) (A m : ℂ) (F₁ F₂ E tPow : ℝ → ℂ) (U : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2 * F₁ η)) *
    (2 * A * F₁ η ^ 2 * ((U x t - 1) / (U x t + 1)) -
      I * (b : ℂ) * (η : ℂ) * F₁ η + 2 * I * (b : ℂ) - F₂ η) * (pivPhase b lam x t * E η)⁻¹

theorem pivQ_def (b lam : ℝ) (A m : ℂ) (F₁ F₂ E tPow : ℝ → ℂ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    pivQ b lam A m F₁ F₂ E tPow U x t =
      -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2 * F₁ (pivEta b lam x t))) *
        (2 * A * F₁ (pivEta b lam x t) ^ 2 * ((U x t - 1) / (U x t + 1)) -
          I * (b : ℂ) * (pivEta b lam x t : ℂ) * F₁ (pivEta b lam x t) +
          2 * I * (b : ℂ) - F₂ (pivEta b lam x t)) *
        (pivPhase b lam x t * E (pivEta b lam x t))⁻¹ := by rfl

/-- Branch-cut-free Lax eigenfunction `φ` (`eq:PIV`). -/
noncomputable def pivPhi (b lam : ℝ) (sF₁ sE stPow : ℝ → ℂ) (U sU : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  sF₁ η * ((Real.sqrt t : ℂ) * stPow t)⁻¹ * (2 * sU x t / (U x t + 1)) *
    (pivHalfPhase b lam x t * sE η)⁻¹

theorem pivPhi_def (b lam : ℝ) (sF₁ sE stPow : ℝ → ℂ) (U sU : ℝ → ℝ → ℂ) (x t : ℝ) :
    pivPhi b lam sF₁ sE stPow U sU x t =
      sF₁ (pivEta b lam x t) * ((Real.sqrt t : ℂ) * stPow t)⁻¹ * (2 * sU x t / (U x t + 1)) *
        (pivHalfPhase b lam x t * sE (pivEta b lam x t))⁻¹ := by rfl

/-- Branch-cut-free Lax eigenfunction `ψ` with the repaired exponent `t^{φ₀/4}` (`eq:PIV`). -/
noncomputable def pivPsi (b lam : ℝ) (A m smb : ℂ) (sF₁ sE stPow : ℝ → ℂ) (U sU : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  (2 * A ^ 2 / (m * smb)) * sF₁ η * stPow t * (2 * sU x t / (U x t + 1)) *
    (pivHalfPhase b lam x t * sE η)

theorem pivPsi_def (b lam : ℝ) (A m smb : ℂ) (sF₁ sE stPow : ℝ → ℂ) (U sU : ℝ → ℝ → ℂ) (x t : ℝ) :
    pivPsi b lam A m smb sF₁ sE stPow U sU x t =
      (2 * A ^ 2 / (m * smb)) * sF₁ (pivEta b lam x t) * stPow t *
        (2 * sU x t / (U x t + 1)) * (pivHalfPhase b lam x t * sE (pivEta b lam x t)) := by rfl

/-- Branch-cut-free auxiliary field `f` (`eq:PIV`). -/
noncomputable def pivF (A m smb n : ℂ) (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (1 / (2 * m * smb)) * (n + 4 * A * ((U x t - 1) / (U x t + 1)))

theorem pivF_def (A m smb n : ℂ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    pivF A m smb n U x t = (1 / (2 * m * smb)) * (n + 4 * A * ((U x t - 1) / (U x t + 1))) := by
  rfl

/-! ### Section 2: Derivative and Algebraic Helpers -/

/-- Spatial derivative of `pivEta` at `t > 0`. -/
theorem hasDerivAt_pivEta_x (b lam x t : ℝ) :
    HasDerivAt (fun y ↦ pivEta b lam y t) ((Real.sqrt t)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y + 2 * b * lam * t) / Real.sqrt t)
      (1 / Real.sqrt t) x :=
    ((hasDerivAt_id x).add_const (2 * b * lam * t)).div_const (Real.sqrt t)
  simpa only [pivEta_def, one_div] using h1

/-- Temporal derivative of `pivEta` at `t > 0`. -/
theorem hasDerivAt_pivEta_t {b lam x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ pivEta b lam x r)
      ((4 * b * lam * Real.sqrt t - pivEta b lam x t) / (2 * t)) t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hnum : HasDerivAt (fun r : ℝ ↦ x + 2 * b * lam * r) (2 * b * lam) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 * b * lam)).const_add x
  have hdiv := hnum.div (Real.hasDerivAt_sqrt ht0) hst
  have hfun : ((fun r : ℝ ↦ x + 2 * b * lam * r) / Real.sqrt) = (fun r ↦ pivEta b lam x r) := by
    funext r; exact (pivEta_def b lam x r).symm
  rw [hfun] at hdiv
  convert hdiv using 1
  rw [pivEta_def, Real.sq_sqrt ht.le]
  field_simp [hst, ht0]; ring

private theorem hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt

private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r ↦ (f r : ℂ)) (f' : ℂ) x := by
  simpa only [Function.comp_def, Complex.real_smul, mul_one] using
    (hasDerivAt_ofReal (f x)).scomp x hf

private theorem hasDerivAt_cexp_linear (a c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ) + c))
      (a * Complex.exp (a * (x : ℂ) + c)) x := by
  convert (((hasDerivAt_ofReal x).const_mul a).add_const c).cexp using 1; ring

private theorem hasDerivAt_pivPhase_x (b lam x t : ℝ) :
    HasDerivAt (fun y ↦ pivPhase b lam y t) (2 * I * (lam : ℂ) * pivPhase b lam x t) x := by
  simpa only [pivPhase_def] using
    hasDerivAt_cexp_linear (2 * I * (lam : ℂ)) (2 * I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ)) x

private theorem hasDerivAt_pivPhase_t (b lam x t : ℝ) :
    HasDerivAt (fun r ↦ pivPhase b lam x r)
      (2 * I * (b : ℂ) * (lam : ℂ) ^ 2 * pivPhase b lam x t) t := by
  convert hasDerivAt_cexp_linear (2 * I * (b : ℂ) * (lam : ℂ) ^ 2)
    (2 * I * (lam : ℂ) * (x : ℂ)) t using 1 <;> (try funext r) <;> rw [pivPhase_def, add_comm]

private theorem hasDerivAt_pivHalfPhase_x (b lam x t : ℝ) :
    HasDerivAt (fun y ↦ pivHalfPhase b lam y t) (I * (lam : ℂ) * pivHalfPhase b lam x t) x := by
  simpa only [pivHalfPhase_def] using
    hasDerivAt_cexp_linear (I * (lam : ℂ)) (I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ)) x

private theorem hasDerivAt_pivHalfPhase_t (b lam x t : ℝ) :
    HasDerivAt (fun r ↦ pivHalfPhase b lam x r)
      (I * (b : ℂ) * (lam : ℂ) ^ 2 * pivHalfPhase b lam x t) t := by
  convert hasDerivAt_cexp_linear (I * (b : ℂ) * (lam : ℂ) ^ 2) (I * (lam : ℂ) * (x : ℂ)) t
    using 1 <;> (try funext r) <;> rw [pivHalfPhase_def, add_comm]

private theorem pivHalfPhase_sq (b lam x t : ℝ) :
    pivHalfPhase b lam x t ^ 2 = pivPhase b lam x t := by
  rw [pivHalfPhase_def, pivPhase_def, sq, ← Complex.exp_add]; congr 1; ring

private theorem pivPhase_ne_zero (b lam x t : ℝ) : pivPhase b lam x t ≠ 0 := by
  rw [pivPhase_def]; exact Complex.exp_ne_zero _

private theorem pivHalfPhase_ne_zero (b lam x t : ℝ) : pivHalfPhase b lam x t ≠ 0 := by
  rw [pivHalfPhase_def]; exact Complex.exp_ne_zero _

private theorem hasDerivAt_comp_pivEta_x {f : ℝ → ℂ} {f' : ℂ} {b lam x t : ℝ}
    (hf : HasDerivAt f f' (pivEta b lam x t)) :
    HasDerivAt (fun y ↦ f (pivEta b lam y t)) (f' / (Real.sqrt t : ℂ)) x := by
  convert (Function.comp_def f (fun y ↦ pivEta b lam y t) ▸
    hf.scomp x (hasDerivAt_pivEta_x b lam x t)) using 1
  rw [Complex.real_smul, Complex.ofReal_inv, mul_comm, div_eq_mul_inv]

private theorem hasDerivAt_comp_pivEta_t {f : ℝ → ℂ} {f' : ℂ} {b lam x t : ℝ}
    (ht : 0 < t) (hf : HasDerivAt f f' (pivEta b lam x t)) :
    HasDerivAt (fun r ↦ f (pivEta b lam x r))
      (f' * ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) t := by
  convert (Function.comp_def f (fun r ↦ pivEta b lam x r) ▸
    hf.scomp t (hasDerivAt_pivEta_t ht)) using 1
  rw [Complex.real_smul, mul_comm]; push_cast; rfl

private theorem hasDerivAt_tanh_ratio {u : ℝ → ℂ} {u' : ℂ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hu1 : u x + 1 ≠ 0) :
    HasDerivAt (fun y ↦ (u y - 1) / (u y + 1)) (2 * u' / (u x + 1) ^ 2) x := by
  convert (hu.sub_const 1).div (hu.add_const 1) hu1 using 1; ring

private theorem tanh_ratio_one_sub_sq {u : ℂ} (hu1 : u + 1 ≠ 0) :
    1 - ((u - 1) / (u + 1)) ^ 2 = 4 * u / (u + 1) ^ 2 := by field_simp [hu1]; ring

private noncomputable abbrev pivT (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := (U x t - 1) / (U x t + 1)
private noncomputable abbrev pivPfn (b lam : ℝ) (E : ℝ → ℂ) (x t : ℝ) : ℂ :=
  pivPhase b lam x t * E (pivEta b lam x t)
private noncomputable abbrev pivL (b lam : ℝ) (F₁ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  2 * I * ((lam : ℂ) * (Real.sqrt t : ℂ)) - I * (b : ℂ) * (η : ℂ) + 2 * I * (b : ℂ) / F₁ η
private noncomputable abbrev pivDT (b lam : ℝ) (A : ℂ) (F₁ : ℝ → ℂ) (U : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ := A * F₁ (pivEta b lam x t) * (1 - pivT U x t ^ 2)
private noncomputable abbrev pivM (σ : ℂ) (b lam : ℝ) (A : ℂ) (F₁ F₂ : ℝ → ℂ)
    (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  2 * A * F₁ η * pivT U x t + σ * (I * (b : ℂ) * (η : ℂ) - 2 * I * (b : ℂ) / F₁ η) - F₂ η / F₁ η
private noncomputable abbrev pivDM (σ : ℂ) (b lam : ℝ) (A phi₀ : ℂ) (F₁ F₂ : ℝ → ℂ)
    (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  2 * A * F₂ η * pivT U x t + 2 * A * F₁ η * pivDT b lam A F₁ U x t +
    σ * (I * (b : ℂ) + 2 * I * (b : ℂ) * F₂ η / F₁ η ^ 2) -
    pivF3 (b : ℂ) A phi₀ F₁ F₂ η / F₁ η + F₂ η ^ 2 / F₁ η ^ 2
private noncomputable abbrev pivF4 (b A phi₀ : ℂ) (F₁ F₂ : ℝ → ℂ) (η : ℝ) : ℂ :=
  let F₃ := pivF3 b A phi₀ F₁ F₂ η;
  (2 * F₂ η * F₃ + 8 * A ^ 2 * F₁ η ^ 3 * F₂ η + (η : ℂ) * F₁ η ^ 2 +
    (η : ℂ) ^ 2 * F₁ η * F₂ η + 2 * I * b * (1 + phi₀) * F₁ η * F₂ η -
    4 * F₁ η - 4 * (η : ℂ) * F₂ η) / F₁ η
private noncomputable abbrev pivD2M (σ : ℂ) (b lam : ℝ) (A phi₀ : ℂ) (F₁ F₂ : ℝ → ℂ)
    (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  let η := pivEta b lam x t;
  let F₃ := pivF3 (b : ℂ) A phi₀ F₁ F₂ η; let F₄ := pivF4 (b : ℂ) A phi₀ F₁ F₂ η;
  let D2T := A * F₂ η * (1 - pivT U x t ^ 2) - 2 * A * F₁ η * pivT U x t * pivDT b lam A F₁ U x t;
  2 * A * F₃ * pivT U x t + 4 * A * F₂ η * pivDT b lam A F₁ U x t + 2 * A * F₁ η * D2T +
    σ * (2 * I * (b : ℂ) * (F₃ * F₁ η - 2 * F₂ η ^ 2) / F₁ η ^ 3) -
    (F₄ * F₁ η - F₃ * F₂ η) / F₁ η ^ 2 + (2 * F₂ η * F₃ * F₁ η - 2 * F₂ η ^ 3) / F₁ η ^ 3
private noncomputable abbrev pivEtaT (b lam x t : ℝ) : ℂ :=
  (4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) / (2 * (t : ℂ))

private theorem hasDerivAt_pivT_x {b lam x t : ℝ} {A : ℂ} {F₁ : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (ht : 0 < t) (hU0 : U x t + 1 ≠ 0)
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x) :
    HasDerivAt (fun y ↦ pivT U y t) (pivDT b lam A F₁ U x t / (Real.sqrt t : ℂ)) x := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  convert hasDerivAt_tanh_ratio hUx hU0 using 1
  rw [pivDT, pivT, tanh_ratio_one_sub_sq hU0]; field_simp [hU0, hst]; ring

private theorem hasDerivAt_pivT_t {b lam x t : ℝ} {A : ℂ} {F₁ : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (ht : 0 < t) (hU0 : U x t + 1 ≠ 0)
    (hUt : HasDerivAt (fun r ↦ U x r)
      (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) * pivEtaT b lam x t) * U x t) t) :
    HasDerivAt (fun r ↦ pivT U x r)
      ((A / (t : ℂ)) * (1 - pivT U x t ^ 2) + pivEtaT b lam x t * pivDT b lam A F₁ U x t) t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  convert hasDerivAt_tanh_ratio hUt hU0 using 1
  rw [pivDT, pivT, tanh_ratio_one_sub_sq hU0]; field_simp [hU0, ht0]; ring

private theorem hasDerivAt_pivPfn_x {b lam x t : ℝ} {E F₁ : ℝ → ℂ} (ht : 0 < t)
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t)) :
    HasDerivAt (fun y ↦ pivPfn b lam E y t)
      (pivL b lam F₁ x t * pivPfn b lam E x t / (Real.sqrt t : ℂ)) x := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  convert (hasDerivAt_pivPhase_x b lam x t).mul (hasDerivAt_comp_pivEta_x hE) using 1
  field_simp [hst]; ring

private theorem hasDerivAt_pivPfn_t {b lam x t : ℝ} {E F₁ : ℝ → ℂ} (ht : 0 < t)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0)
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t)) :
    HasDerivAt (fun r ↦ pivPfn b lam E x r)
      ((2 * I * (b : ℂ) * (lam : ℂ) ^ 2 +
        (-I * (b : ℂ) * (pivEta b lam x t : ℂ) + 2 * I * (b : ℂ) / F₁ (pivEta b lam x t)) *
          pivEtaT b lam x t) * pivPfn b lam E x t) t := by
  convert (hasDerivAt_pivPhase_t b lam x t).mul (hasDerivAt_comp_pivEta_t ht hE) using 1
  field_simp [hF₁0]; ring

private theorem hasDerivAt_pivM_x (σ : ℂ) {b lam x t : ℝ} {A phi₀ : ℂ} {F₁ F₂ : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x) :
    HasDerivAt (fun y ↦ pivM σ b lam A F₁ F₂ U y t)
      (pivDM σ b lam A phi₀ F₁ F₂ U x t / (Real.sqrt t : ℂ)) x := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hF1y := hasDerivAt_comp_pivEta_x hF₁; have hF2y := hasDerivAt_comp_pivEta_x hF₂
  have hηy : HasDerivAt (fun z ↦ (pivEta b lam z t : ℂ)) ((Real.sqrt t : ℂ)⁻¹) x := by
    simpa only [Complex.ofReal_inv] using hasDerivAt_ofReal_comp (hasDerivAt_pivEta_x b lam x t)
  have hmid := ((hηy.const_mul (I * (b : ℂ))).sub
    ((hF1y.inv hF₁0).const_mul (2 * I * (b : ℂ)))).const_mul σ
  convert ((((hF1y.const_mul (2 * A)).mul (hasDerivAt_pivT_x ht hU0 hUx)).add hmid).sub
    (hF2y.div hF1y hF₁0)) using 1
  · funext z; simp only [pivM, pivT, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.inv_apply,
      div_eq_mul_inv]
  · field_simp [hF₁0, hst]; ring

private theorem hasDerivAt_pivM_t (σ : ℂ) {b lam x t : ℝ} {A phi₀ : ℂ} {F₁ F₂ : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hUt : HasDerivAt (fun r ↦ U x r)
      (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) * pivEtaT b lam x t) * U x t) t) :
    HasDerivAt (fun r ↦ pivM σ b lam A F₁ F₂ U x r)
      ((2 * A ^ 2 * F₁ (pivEta b lam x t) / (t : ℂ)) * (1 - pivT U x t ^ 2) +
        pivEtaT b lam x t * pivDM σ b lam A phi₀ F₁ F₂ U x t) t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hF1t := hasDerivAt_comp_pivEta_t ht hF₁; have hF2t := hasDerivAt_comp_pivEta_t ht hF₂
  have hηt : HasDerivAt (fun r ↦ (pivEta b lam x r : ℂ)) (pivEtaT b lam x t) t := by
    convert hasDerivAt_ofReal_comp (hasDerivAt_pivEta_t ht) using 1; push_cast; rfl
  have hmid := ((hηt.const_mul (I * (b : ℂ))).sub
    ((hF1t.inv hF₁0).const_mul (2 * I * (b : ℂ)))).const_mul σ
  convert ((((hF1t.const_mul (2 * A)).mul (hasDerivAt_pivT_t ht hU0 hUt)).add hmid).sub
    (hF2t.div hF1t hF₁0)) using 1
  · funext r; simp only [pivM, pivT, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.inv_apply,
      div_eq_mul_inv]
  · field_simp [hF₁0, ht0]; ring

private theorem pivP_eq_factor {b lam x t : ℝ} {A m : ℂ} {F₁ F₂ E tPow : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (hm : m ≠ 0) (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) :
    pivP b lam A m F₁ F₂ E tPow U x t =
      -((b : ℂ) * A ^ 2 * tPow t / m) * (pivM 1 b lam A F₁ F₂ U x t * pivPfn b lam E x t) := by
  rw [pivP_def]; dsimp only [pivM, pivT, pivPfn]; field_simp [hF₁0, hm]; ring

private theorem pivQ_eq_factor {b lam x t : ℝ} {A m : ℂ} {F₁ F₂ E tPow : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (hA : A ≠ 0) (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) :
    pivQ b lam A m F₁ F₂ E tPow U x t =
      -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2)) *
        (pivM (-1) b lam A F₁ F₂ U x t * (pivPfn b lam E x t)⁻¹) := by
  rw [pivQ_def]; dsimp only [pivM, pivT, pivPfn]; field_simp [hF₁0, hA]; ring

private theorem hasDerivAt_pivP_x {b lam x t : ℝ} {A m phi₀ : ℂ} {F₁ F₂ E tPow : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hm : m ≠ 0)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x) :
    HasDerivAt (fun z ↦ pivP b lam A m F₁ F₂ E tPow U z t) (-((b : ℂ) * A ^ 2 * tPow t / m) *
      ((pivDM 1 b lam A phi₀ F₁ F₂ U x t + pivL b lam F₁ x t * pivM 1 b lam A F₁ F₂ U x t) *
        pivPfn b lam E x t) / (Real.sqrt t : ℂ)) x := by
  have heq : (fun z ↦ pivP b lam A m F₁ F₂ E tPow U z t) =ᶠ[nhds x]
      (fun z ↦ -((b : ℂ) * A ^ 2 * tPow t / m) *
        (pivM 1 b lam A F₁ F₂ U z t * pivPfn b lam E z t)) := by
    filter_upwards [(hasDerivAt_pivEta_x b lam x t).continuousAt.eventually
      (hF₁.continuousAt.eventually_ne hF₁0)] with z hz; exact pivP_eq_factor hm hz
  convert (((hasDerivAt_pivM_x 1 ht hF₁0 hU0 hF₁ hF₂ hUx).mul
    (hasDerivAt_pivPfn_x ht hE)).const_mul (-((b : ℂ) * A ^ 2 * tPow t / m))).congr_of_eventuallyEq
      heq using 1; ring

private theorem hasDerivAt_pivQ_x {b lam x t : ℝ} {A m phi₀ : ℂ} {F₁ F₂ E tPow : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hA : A ≠ 0)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0) (hE0 : E (pivEta b lam x t) ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x) :
    HasDerivAt (fun z ↦ pivQ b lam A m F₁ F₂ E tPow U z t)
      (-(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2)) * ((pivDM (-1) b lam A phi₀ F₁ F₂ U x t -
        pivL b lam F₁ x t * pivM (-1) b lam A F₁ F₂ U x t) * (pivPfn b lam E x t)⁻¹) /
        (Real.sqrt t : ℂ)) x := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have heq : (fun z ↦ pivQ b lam A m F₁ F₂ E tPow U z t) =ᶠ[nhds x]
      (fun z ↦ -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2)) *
        (pivM (-1) b lam A F₁ F₂ U z t * (pivPfn b lam E z t)⁻¹)) := by
    filter_upwards [(hasDerivAt_pivEta_x b lam x t).continuousAt.eventually
      (hF₁.continuousAt.eventually_ne hF₁0)] with z hz; exact pivQ_eq_factor hA hz
  have hP0 : pivPfn b lam E x t ≠ 0 := mul_ne_zero (pivPhase_ne_zero b lam x t) hE0
  have hPinv : HasDerivAt (fun z ↦ (pivPfn b lam E z t)⁻¹)
      (-pivL b lam F₁ x t * (pivPfn b lam E x t)⁻¹ / (Real.sqrt t : ℂ)) x := by
    convert (hasDerivAt_pivPfn_x ht hE).inv hP0 using 1; field_simp [hP0, hst]
  convert (((hasDerivAt_pivM_x (-1) ht hF₁0 hU0 hF₁ hF₂ hUx).mul hPinv).const_mul
    (-(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2)))).congr_of_eventuallyEq heq using 1; ring

private theorem hasDerivAt_pivF3 {b A phi₀ : ℂ} {F₁ F₂ : ℝ → ℂ} {η : ℝ}
    (hF₁0 : F₁ η ≠ 0) (hF₁ : HasDerivAt F₁ (F₂ η) η)
    (hF₂ : HasDerivAt F₂ (pivF3 b A phi₀ F₁ F₂ η) η) :
    HasDerivAt (pivF3 b A phi₀ F₁ F₂) (pivF4 b A phi₀ F₁ F₂ η) η := by
  have hη := hasDerivAt_ofReal η
  have hF₁4 : HasDerivAt (fun r : ℝ ↦ 2 * A ^ 2 * F₁ r ^ 4) (8 * A ^ 2 * F₁ η ^ 3 * F₂ η) η := by
    convert (hF₁.pow 4).const_mul (2 * A ^ 2) using 1; ring
  have hquad : HasDerivAt
      (fun r : ℝ ↦ (1 / 2 : ℂ) * I * (I * (r : ℂ) ^ 2 - 2 * b - 2 * b * phi₀) * F₁ r ^ 2)
      (-(η : ℂ) * F₁ η ^ 2 - (η : ℂ) ^ 2 * F₁ η * F₂ η -
        2 * I * b * (1 + phi₀) * F₁ η * F₂ η) η := by
    have h1 : HasDerivAt (fun r : ℝ ↦ I * (r : ℂ) ^ 2 - 2 * b - 2 * b * phi₀)
        (2 * I * (η : ℂ)) η := by
      convert (((hη.pow 2).const_mul I).sub_const (2 * b)).sub_const (2 * b * phi₀) using 1; ring
    convert (h1.const_mul ((1 / 2 : ℂ) * I)).mul (hF₁.pow 2) using 1
    simp only [Pi.pow_apply]; ring_nf; rw [Complex.I_sq]; ring
  have hlin : HasDerivAt (fun r : ℝ ↦ 4 * (r : ℂ) * F₁ r) (4 * F₁ η + 4 * (η : ℂ) * F₂ η) η := by
    convert (hη.const_mul 4).mul hF₁ using 1; ring
  have hF₂2 : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℂ) * F₂ r ^ 2)
      (3 * F₂ η * pivF3 b A phi₀ F₁ F₂ η) η := by
    convert (hF₂.pow 2).const_mul (3 / 2 : ℂ) using 1; ring
  convert ((((hF₁4.sub hquad).sub hlin).add hF₂2).add_const 6).div hF₁ hF₁0 using 1
  · funext r; simp only [pivF3_def, Pi.div_apply, Pi.add_apply, Pi.sub_apply]
  · simp only [Pi.add_apply, Pi.sub_apply]
    have hF3eq : pivF3 b A phi₀ F₁ F₂ η * F₁ η = 2 * A ^ 2 * F₁ η ^ 4 -
        (1 / 2 : ℂ) * I * (I * (η : ℂ) ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
        4 * (η : ℂ) * F₁ η + (3 / 2 : ℂ) * F₂ η ^ 2 + 6 := by
      rw [pivF3_def]; exact div_mul_cancel₀ _ hF₁0
    dsimp only [pivF4]; rw [← hF3eq]; field_simp [hF₁0]; ring

private theorem piv_akns_alg {b lam x t : ℝ} {A phi₀ : ℂ} {F₁ F₂ : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (hb : (b : ℂ) ^ 2 = 1) (hF₁ : F₁ (pivEta b lam x t) ≠ 0) :
    let μ : ℂ := (lam : ℂ) * (Real.sqrt t : ℂ);
    let DL := -I * (b : ℂ) - 2 * I * (b : ℂ) * F₂ (pivEta b lam x t) / F₁ (pivEta b lam x t) ^ 2;
    let tEtaT : ℂ := 2 * (b : ℂ) * μ - (pivEta b lam x t : ℂ) / 2;
    let B := 2 * A ^ 2 * F₁ (pivEta b lam x t) * (1 - pivT U x t ^ 2);
    let K := -I * (b : ℂ) * (pivEta b lam x t : ℂ) + 2 * I * (b : ℂ) / F₁ (pivEta b lam x t);
    ((phi₀ / 2) * pivM 1 b lam A F₁ F₂ U x t + B + tEtaT * pivDM 1 b lam A phi₀ F₁ F₂ U x t +
        1 * (2 * I * (b : ℂ) * μ ^ 2 + K * tEtaT) * pivM 1 b lam A F₁ F₂ U x t +
        1 * ((1 / 2 : ℂ) * (b : ℂ) * I * (pivD2M 1 b lam A phi₀ F₁ F₂ U x t +
          DL * pivM 1 b lam A F₁ F₂ U x t +
          2 * pivL b lam F₁ x t * pivDM 1 b lam A phi₀ F₁ F₂ U x t +
          pivL b lam F₁ x t ^ 2 * pivM 1 b lam A F₁ F₂ U x t)) -
        1 * (I * ((b : ℂ) / 4) * pivM 1 b lam A F₁ F₂ U x t ^ 2 *
          pivM (-1) b lam A F₁ F₂ U x t) = 0) ∧
    (-(1 + phi₀ / 2) * pivM (-1) b lam A F₁ F₂ U x t + B +
        tEtaT * pivDM (-1) b lam A phi₀ F₁ F₂ U x t +
        (-1) * (2 * I * (b : ℂ) * μ ^ 2 + K * tEtaT) * pivM (-1) b lam A F₁ F₂ U x t +
        (-1) * ((1 / 2 : ℂ) * (b : ℂ) * I * (pivD2M (-1) b lam A phi₀ F₁ F₂ U x t -
          DL * pivM (-1) b lam A F₁ F₂ U x t -
          2 * pivL b lam F₁ x t * pivDM (-1) b lam A phi₀ F₁ F₂ U x t +
          pivL b lam F₁ x t ^ 2 * pivM (-1) b lam A F₁ F₂ U x t)) -
        (-1) * (I * ((b : ℂ) / 4) * pivM (-1) b lam A F₁ F₂ U x t ^ 2 *
          pivM 1 b lam A F₁ F₂ U x t) = 0) := by
  intro μ DL tEtaT B K
  constructor <;> (
    dsimp only [pivD2M, pivDM, pivDT, pivL, pivM, pivF4, μ, DL, tEtaT, B, K]; rw [pivF3_def]
    generalize pivT U x t = T; generalize F₁ (pivEta b lam x t) = f1 at hF₁ ⊢
    generalize F₂ (pivEta b lam x t) = f2; generalize (pivEta b lam x t : ℂ) = η
    generalize (lam : ℂ) * (Real.sqrt t : ℂ) = mu
    field_simp [hF₁]
    rcases sq_eq_one_iff.mp hb with hb1 | hb1 <;>
      (rw [hb1]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring))

private theorem piv_akns_step {s t C C' P P' b c0 B K S lam2 mu2 eT tEta M M' DM : ℂ}
    (ht0 : t ≠ 0) (hPP' : P * P' = 1) (hCC' : C * C' = b / (4 * t))
    (hmu : t * lam2 = mu2) (htEta : t * eT = tEta)
    (halg : c0 * M + B + tEta * DM + s * (mu2 + K * tEta) * M +
      s * ((1 / 2 : ℂ) * b * I * S) - s * (I * (b / 4) * M ^ 2 * M') = 0) :
    C * ((c0 / t) * M + B / t + eT * DM + s * (lam2 + K * eT) * M) * P +
      s * ((1 / 2 : ℂ) * b * I * (C * S * P / t)) -
      s * (I * (C * (M * P)) ^ 2 * (C' * (M' * P'))) = 0 := by
  rw [← hmu, ← htEta] at halg
  suffices h : t * (C * ((c0 / t) * M + B / t + eT * DM + s * (lam2 + K * eT) * M) * P +
      s * ((1 / 2 : ℂ) * b * I * (C * S * P / t)) -
      s * (I * (C * (M * P)) ^ 2 * (C' * (M' * P')))) = 0 from
    (mul_eq_zero.mp h).resolve_left ht0
  have h1 : t * (I * (C * (M * P)) ^ 2 * (C' * (M' * P'))) =
      C * P * (I * (b / 4) * M ^ 2 * M') := by
    calc _ = t * (C * C') * (I * C * M ^ 2 * M' * (P * (P * P'))) := by ring
      _ = _ := by rw [hCC', hPP', mul_one]; field_simp [ht0]
  rw [mul_sub, mul_left_comm t s, h1, ← mul_zero (C * P), ← halg]; field_simp [ht0]

/-! ### Section 3: Case 2 Master Verification Theorems -/

private theorem hasDerivAt_pivP_t {b lam x t : ℝ} {A m phi₀ : ℂ} {F₁ F₂ E tPow : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hm : m ≠ 0)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUt : HasDerivAt (fun r ↦ U x r)
      (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) * pivEtaT b lam x t) * U x t) t)
    (htPow : HasDerivAt tPow ((phi₀ / 2) * tPow t / (t : ℂ)) t) :
    HasDerivAt (fun r ↦ pivP b lam A m F₁ F₂ E tPow U x r)
      (-((b : ℂ) * A ^ 2 * tPow t / m) *
        (((phi₀ / 2) / (t : ℂ)) * pivM 1 b lam A F₁ F₂ U x t +
          (2 * A ^ 2 * F₁ (pivEta b lam x t) * (1 - pivT U x t ^ 2)) / (t : ℂ) +
          pivEtaT b lam x t * pivDM 1 b lam A phi₀ F₁ F₂ U x t +
          (2 * I * (b : ℂ) * (lam : ℂ) ^ 2 +
            (-I * (b : ℂ) * (pivEta b lam x t : ℂ) + 2 * I * (b : ℂ) / F₁ (pivEta b lam x t)) *
              pivEtaT b lam x t) * pivM 1 b lam A F₁ F₂ U x t) * pivPfn b lam E x t) t := by
  have hCpt : HasDerivAt (fun r ↦ -((b : ℂ) * A ^ 2 * tPow r / m))
      (((phi₀ / 2) / (t : ℂ)) * -((b : ℂ) * A ^ 2 * tPow t / m)) t := by
    convert ((htPow.const_mul ((b : ℂ) * A ^ 2)).div_const m).neg using 1; ring
  have heq : (fun r ↦ pivP b lam A m F₁ F₂ E tPow U x r) =ᶠ[nhds t]
      (fun r ↦ -((b : ℂ) * A ^ 2 * tPow r / m) *
        (pivM 1 b lam A F₁ F₂ U x r * pivPfn b lam E x r)) := by
    filter_upwards [(hasDerivAt_pivEta_t ht).continuousAt.eventually
      (hF₁.continuousAt.eventually_ne hF₁0)] with r hr; exact pivP_eq_factor hm hr
  have hd := hCpt.mul ((hasDerivAt_pivM_t 1 ht hF₁0 hU0 hF₁ hF₂ hUt).mul
    (hasDerivAt_pivPfn_t ht hF₁0 hE))
  convert hd.congr_of_eventuallyEq heq using 1; simp only [Pi.mul_apply]; ring

private theorem hasDerivAt_pivQ_t {b lam x t : ℝ} {A m phi₀ : ℂ} {F₁ F₂ E tPow : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hA : A ≠ 0)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUt : HasDerivAt (fun r ↦ U x r)
      (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) * pivEtaT b lam x t) * U x t) t)
    (htPow : HasDerivAt tPow ((phi₀ / 2) * tPow t / (t : ℂ)) t) :
    HasDerivAt (fun r ↦ pivQ b lam A m F₁ F₂ E tPow U x r)
      (-(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2)) *
        ((-(1 + phi₀ / 2) / (t : ℂ)) * pivM (-1) b lam A F₁ F₂ U x t +
          (2 * A ^ 2 * F₁ (pivEta b lam x t) * (1 - pivT U x t ^ 2)) / (t : ℂ) +
          pivEtaT b lam x t * pivDM (-1) b lam A phi₀ F₁ F₂ U x t -
          (2 * I * (b : ℂ) * (lam : ℂ) ^ 2 +
            (-I * (b : ℂ) * (pivEta b lam x t : ℂ) + 2 * I * (b : ℂ) / F₁ (pivEta b lam x t)) *
              pivEtaT b lam x t) * pivM (-1) b lam A F₁ F₂ U x t) *
        (pivPfn b lam E x t)⁻¹) t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hP0_ne : pivPfn b lam E x t ≠ 0 := mul_ne_zero (pivPhase_ne_zero b lam x t) hE0
  have hCqt : HasDerivAt (fun r ↦ -(m * (tPow r * (r : ℂ))⁻¹ / (4 * A ^ 2)))
      ((-(1 + phi₀ / 2) / (t : ℂ)) * -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2))) t := by
    have hinv := (htPow.mul (hasDerivAt_ofReal t)).inv (mul_ne_zero htPow0 ht0)
    convert ((hinv.const_mul m).div_const (4 * A ^ 2)).neg using 1
    simp only [Pi.mul_apply]; field_simp [htPow0, ht0, hA]; ring
  have heq : (fun r ↦ pivQ b lam A m F₁ F₂ E tPow U x r) =ᶠ[nhds t]
      (fun r ↦ -(m * (tPow r * (r : ℂ))⁻¹ / (4 * A ^ 2)) *
        (pivM (-1) b lam A F₁ F₂ U x r * (pivPfn b lam E x r)⁻¹)) := by
    filter_upwards [(hasDerivAt_pivEta_t ht).continuousAt.eventually
      (hF₁.continuousAt.eventually_ne hF₁0)] with r hr; exact pivQ_eq_factor hA hr
  have hd := hCqt.mul ((hasDerivAt_pivM_t (-1) ht hF₁0 hU0 hF₁ hF₂ hUt).mul
    ((hasDerivAt_pivPfn_t ht hF₁0 hE).inv hP0_ne))
  convert hd.congr_of_eventuallyEq heq using 1
  simp only [Pi.mul_apply, Pi.inv_apply]; field_simp [hP0_ne]; ring

private theorem hasDerivAt_pivDM_x (σ : ℂ) {b lam x t : ℝ} {A phi₀ : ℂ} {F₁ F₂ : ℝ → ℂ}
    {U : ℝ → ℝ → ℂ} (ht : 0 < t) (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x) :
    HasDerivAt (fun y ↦ pivDM σ b lam A phi₀ F₁ F₂ U y t)
      (pivD2M σ b lam A phi₀ F₁ F₂ U x t / (Real.sqrt t : ℂ)) x := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hF1x := hasDerivAt_comp_pivEta_x hF₁
  have hF2x := hasDerivAt_comp_pivEta_x hF₂
  have hF3x := hasDerivAt_comp_pivEta_x (hasDerivAt_pivF3 hF₁0 hF₁ hF₂)
  have hTx := hasDerivAt_pivT_x ht hU0 hUx
  have hDTx : HasDerivAt (fun y ↦ pivDT b lam A F₁ U y t)
      ((A * F₂ (pivEta b lam x t) * (1 - pivT U x t ^ 2) -
        2 * A * F₁ (pivEta b lam x t) * pivT U x t * pivDT b lam A F₁ U x t) /
        (Real.sqrt t : ℂ)) x := by
    convert (hF1x.const_mul A).mul ((hTx.pow 2).const_sub 1) using 1; simp only [Pi.pow_apply]; ring
  have hmid := (((hF2x.const_mul (2 * I * (b : ℂ))).div (hF1x.pow 2)
    (pow_ne_zero 2 hF₁0)).const_add (I * (b : ℂ))).const_mul σ
  have hall := ((((hF2x.const_mul (2 * A)).mul hTx).add ((hF1x.const_mul (2 * A)).mul hDTx)).add
    hmid).sub (hF3x.div hF1x hF₁0) |>.add ((hF2x.pow 2).div (hF1x.pow 2) (pow_ne_zero 2 hF₁0))
  convert hall using 1; simp only [Pi.pow_apply]; dsimp only [pivD2M]; field_simp [hF₁0, hst]; ring

/-- Case 2 Master Theorem: `(pivP, pivQ)` satisfies the AKNS system (`eq:AKNS`) whenever `F₁, F₂`
solve the `F₂`-equation (`eq:F`) and `U, E, tPow` satisfy their logarithmic-derivative ODEs. -/
theorem pivSoliton_isAKNSSolutionAt
    {b lam x t : ℝ} {A m phi₀ : ℂ} {F₁ F₂ E tPow : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m ≠ 0)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), HasDerivAt F₁ (F₂ η) η)
    (hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ η) η)
    (hE : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt E (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * E η) η)
    (hUx : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ U z t)
        (2 * A * F₁ (pivEta b lam y t) / (Real.sqrt t : ℂ) * U y t) y)
    (hUt : HasDerivAt (fun r ↦ U x r)
      (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
        ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
          (2 * (t : ℂ)))) * U x t) t)
    (htPow : HasDerivAt tPow ((phi₀ / 2) * tPow t / (t : ℂ)) t) :
    IsAKNSSolutionAt (b : ℂ) (pivP b lam A m F₁ F₂ E tPow U)
      (pivQ b lam A m F₁ F₂ E tPow U) x t := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  let Cp : ℂ := -((b : ℂ) * A ^ 2 * tPow t / m)
  let Cq : ℂ := -(m * (tPow t * (t : ℂ))⁻¹ / (4 * A ^ 2))
  have hη_cont := (hasDerivAt_pivEta_x b lam x t).continuousAt
  have hF₁_ne := hη_cont.eventually (hF₁.self_of_nhds.continuousAt.eventually_ne hF₁0)
  have hU1_ne := (hUx.self_of_nhds.continuousAt.add continuousAt_const).eventually_ne hU0
  have hE_ne := hη_cont.eventually (hE.self_of_nhds.continuousAt.eventually_ne hE0)
  have hpx_nhds : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ pivP b lam A m F₁ F₂ E tPow U z t)
      (Cp * ((pivDM 1 b lam A phi₀ F₁ F₂ U y t + pivL b lam F₁ y t * pivM 1 b lam A F₁ F₂ U y t) *
        pivPfn b lam E y t) / (Real.sqrt t : ℂ)) y := by
    filter_upwards [hF₁_ne, hU1_ne, hη_cont.eventually hF₁, hη_cont.eventually hF₂,
      hη_cont.eventually hE, hUx] with y h1 h2 h3 h4 h5 h6
    exact hasDerivAt_pivP_x ht hm h1 h2 h3 h4 h5 h6
  have hqx_nhds : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ pivQ b lam A m F₁ F₂ E tPow U z t)
      (Cq * ((pivDM (-1) b lam A phi₀ F₁ F₂ U y t -
        pivL b lam F₁ y t * pivM (-1) b lam A F₁ F₂ U y t) * (pivPfn b lam E y t)⁻¹) /
        (Real.sqrt t : ℂ)) y := by
    filter_upwards [hF₁_ne, hU1_ne, hE_ne, hη_cont.eventually hF₁, hη_cont.eventually hF₂,
      hη_cont.eventually hE, hUx] with y h1 h2 h3 h4 h5 h6 h7
    exact hasDerivAt_pivQ_x ht hA h1 h2 h3 h4 h5 h6 h7
  have hP0_ne : pivPfn b lam E x t ≠ 0 := mul_ne_zero (pivPhase_ne_zero b lam x t) hE0
  have hP0_deriv := hasDerivAt_pivPfn_x ht hE.self_of_nhds
  let DL0 := -I * (b : ℂ) - 2 * I * (b : ℂ) * F₂ (pivEta b lam x t) / F₁ (pivEta b lam x t) ^ 2
  have hLx0 : HasDerivAt (fun y ↦ pivL b lam F₁ y t) (DL0 / (Real.sqrt t : ℂ)) x := by
    have hηx0 : HasDerivAt (fun z ↦ (pivEta b lam z t : ℂ)) ((Real.sqrt t : ℂ)⁻¹) x := by
      simpa only [Complex.ofReal_inv] using hasDerivAt_ofReal_comp (hasDerivAt_pivEta_x b lam x t)
    convert ((hηx0.const_mul (I * (b : ℂ))).const_sub
      (2 * I * ((lam : ℂ) * (Real.sqrt t : ℂ)))).add
      (((hasDerivAt_comp_pivEta_x hF₁.self_of_nhds).inv hF₁0).const_mul (2 * I * (b : ℂ))) using 1
    · funext z; simp only [pivL, Pi.add_apply, Pi.inv_apply, div_eq_mul_inv]
    · dsimp only [DL0]; field_simp [hF₁0, hst]; ring
  have hpxx : HasDerivAt (fun y ↦ dx (pivP b lam A m F₁ F₂ E tPow U) y t)
      (Cp * (pivD2M 1 b lam A phi₀ F₁ F₂ U x t + DL0 * pivM 1 b lam A F₁ F₂ U x t +
        2 * pivL b lam F₁ x t * pivDM 1 b lam A phi₀ F₁ F₂ U x t +
        pivL b lam F₁ x t ^ 2 * pivM 1 b lam A F₁ F₂ U x t) * pivPfn b lam E x t / (t : ℂ)) x := by
    have hdx_eq : (fun y ↦ dx (pivP b lam A m F₁ F₂ E tPow U) y t) =ᶠ[nhds x]
        (fun y ↦ Cp * ((pivDM 1 b lam A phi₀ F₁ F₂ U y t +
          pivL b lam F₁ y t * pivM 1 b lam A F₁ F₂ U y t) * pivPfn b lam E y t) /
          (Real.sqrt t : ℂ)) := by
      filter_upwards [hpx_nhds] with y hy; rw [dx_def]; exact hy.deriv
    have hd := ((((hasDerivAt_pivDM_x 1 ht hF₁0 hU0 hF₁.self_of_nhds hF₂.self_of_nhds
      hUx.self_of_nhds).add (hLx0.mul (hasDerivAt_pivM_x 1 ht hF₁0 hU0 hF₁.self_of_nhds
      hF₂.self_of_nhds hUx.self_of_nhds))).mul hP0_deriv).const_mul Cp).div_const (Real.sqrt t : ℂ)
    convert hd.congr_of_eventuallyEq hdx_eq using 1; simp only [Pi.mul_apply, Pi.add_apply]
    generalize pivD2M 1 b lam A phi₀ F₁ F₂ U x t = D2M0; generalize pivL b lam F₁ x t = L0
    generalize pivDM 1 b lam A phi₀ F₁ F₂ U x t = DM0; generalize pivM 1 b lam A F₁ F₂ U x t = M0
    rw [← hst_sq]; field_simp [hst]; ring
  have hqxx : HasDerivAt (fun y ↦ dx (pivQ b lam A m F₁ F₂ E tPow U) y t)
      (Cq * (pivD2M (-1) b lam A phi₀ F₁ F₂ U x t - DL0 * pivM (-1) b lam A F₁ F₂ U x t -
        2 * pivL b lam F₁ x t * pivDM (-1) b lam A phi₀ F₁ F₂ U x t +
        pivL b lam F₁ x t ^ 2 * pivM (-1) b lam A F₁ F₂ U x t) *
        (pivPfn b lam E x t)⁻¹ / (t : ℂ)) x := by
    have hdx_eq : (fun y ↦ dx (pivQ b lam A m F₁ F₂ E tPow U) y t) =ᶠ[nhds x]
        (fun y ↦ Cq * ((pivDM (-1) b lam A phi₀ F₁ F₂ U y t -
          pivL b lam F₁ y t * pivM (-1) b lam A F₁ F₂ U y t) * (pivPfn b lam E y t)⁻¹) /
          (Real.sqrt t : ℂ)) := by
      filter_upwards [hqx_nhds] with y hy; rw [dx_def]; exact hy.deriv
    have hPinv0 : HasDerivAt (fun z ↦ (pivPfn b lam E z t)⁻¹)
        (-pivL b lam F₁ x t * (pivPfn b lam E x t)⁻¹ / (Real.sqrt t : ℂ)) x := by
      convert hP0_deriv.inv hP0_ne using 1; field_simp [hP0_ne, hst]
    have hd := ((((hasDerivAt_pivDM_x (-1) ht hF₁0 hU0 hF₁.self_of_nhds hF₂.self_of_nhds
      hUx.self_of_nhds).sub (hLx0.mul (hasDerivAt_pivM_x (-1) ht hF₁0 hU0 hF₁.self_of_nhds
      hF₂.self_of_nhds hUx.self_of_nhds))).mul hPinv0).const_mul Cq).div_const (Real.sqrt t : ℂ)
    convert hd.congr_of_eventuallyEq hdx_eq using 1; simp only [Pi.mul_apply, Pi.sub_apply]
    generalize pivD2M (-1) b lam A phi₀ F₁ F₂ U x t = D2M0; generalize pivL b lam F₁ x t = L0
    generalize pivDM (-1) b lam A phi₀ F₁ F₂ U x t = DM0
    generalize pivM (-1) b lam A F₁ F₂ U x t = M0
    rw [← hst_sq]; field_simp [hst]; ring
  have hpt := hasDerivAt_pivP_t ht hm hF₁0 hU0 hF₁.self_of_nhds hF₂.self_of_nhds
    hE.self_of_nhds hUt htPow
  have hqt := hasDerivAt_pivQ_t (m := m) ht hA hF₁0 hU0 hE0 htPow0 hF₁.self_of_nhds
    hF₂.self_of_nhds hE.self_of_nhds hUt htPow
  have hCpCq : Cp * Cq = (b : ℂ) / (4 * (t : ℂ)) := by
    dsimp only [Cp, Cq]; field_simp [hm, hA, htPow0, ht0]
  have hmu : (t : ℂ) * (2 * I * (b : ℂ) * (lam : ℂ) ^ 2) =
      2 * I * (b : ℂ) * ((lam : ℂ) * (Real.sqrt t : ℂ)) ^ 2 := by rw [← hst_sq]; ring
  have htEta : (t : ℂ) * pivEtaT b lam x t =
      2 * (b : ℂ) * ((lam : ℂ) * (Real.sqrt t : ℂ)) - (pivEta b lam x t : ℂ) / 2 := by
    field_simp [ht0]; ring
  have halg := piv_akns_alg (A := A) (phi₀ := phi₀) (F₂ := F₂) (U := U) hbC hF₁0
  rw [isAKNSSolutionAt_def]
  refine ⟨_, _, _, _, _, _, hpx_nhds.self_of_nhds, hpxx, hpt,
    hqx_nhds.self_of_nhds, hqxx, hqt, ?_, ?_⟩
  · have hstep := piv_akns_step (s := 1) (C := Cp) (C' := Cq) ht0 (mul_inv_cancel₀ hP0_ne)
      hCpCq hmu htEta halg.1
    rw [pivP_eq_factor hm hF₁0, pivQ_eq_factor hA hF₁0]; simpa only [one_mul] using hstep
  · have hstep := piv_akns_step (s := -1) (C := Cq) (C' := Cp) ht0 (inv_mul_cancel₀ hP0_ne)
      (by rw [mul_comm, hCpCq]) hmu htEta halg.2
    rw [pivP_eq_factor hm hF₁0, pivQ_eq_factor hA hF₁0]
    have hsub : ∀ a b c : ℂ, a + (-b) * c = a - b * c := fun a b c ↦ by ring
    simpa only [neg_one_mul, hsub, ← sub_eq_add_neg, sub_neg_eq_add] using hstep

/-! ### Section 4: Auxiliary Field and AKNS Lax Pair Verification -/

/-- Case 2 Painlevé IV soliton fields satisfy the auxiliary field equations (`eq:fx`–`eq:ft`). -/
theorem pivSoliton_isAuxFieldAt
    {b lam x t : ℝ} {A m n sb smb : ℂ} {F₁ F₂ E tPow sF₁ sE stPow : ℝ → ℂ} {U sU : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m ≠ 0)
    (hsb : sb ^ 2 = (b : ℂ)) (hsmb : smb = I * sb)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hsF₁ : sF₁ (pivEta b lam x t) ^ 2 = F₁ (pivEta b lam x t))
    (hsE : sE (pivEta b lam x t) ^ 2 = E (pivEta b lam x t))
    (hstPow : stPow t ^ 2 = tPow t) (hsU : sU x t ^ 2 = U x t)
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x)
    (hUt : HasDerivAt (fun r ↦ U x r) (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t) :
    IsAuxFieldAt (b : ℂ) sb (lam : ℂ)
      (pivP b lam A m F₁ F₂ E tPow U) (pivQ b lam A m F₁ F₂ E tPow U)
      (pivPhi b lam sF₁ sE stPow U sU) (pivPsi b lam A m smb sF₁ sE stPow U sU)
      (pivF A m smb n U) x t := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hsb0 : sb ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← hbC, ← hsb, h0, zero_pow two_ne_zero, zero_pow two_ne_zero])
  have hsmb0 : smb ≠ 0 := by rw [hsmb]; exact mul_ne_zero Complex.I_ne_zero hsb0
  have hstPow0 : stPow t ≠ 0 := fun h0 ↦ htPow0 (by rw [← hstPow, h0]; ring)
  have hsE0 : sE (pivEta b lam x t) ≠ 0 := fun h0 ↦ hE0 (by rw [← hsE, h0]; ring)
  have hfx : HasDerivAt (fun y ↦ pivF A m smb n U y t) ((2 * A ^ 2 / (m * smb)) *
      F₁ (pivEta b lam x t) * (4 * U x t / (U x t + 1) ^ 2) / (Real.sqrt t : ℂ)) x := by
    convert (((hasDerivAt_tanh_ratio hUx hU0).const_mul (4 * A)).const_add n).const_mul
      (1 / (2 * m * smb)) using 1
    · funext y; exact (pivF_def A m smb n U y t).symm
    · field_simp [hm, hsmb0, hU0, hst]
  have hft : HasDerivAt (fun r ↦ pivF A m smb n U x r) ((2 * A ^ 2 / (m * smb)) *
      (4 * U x t / (U x t + 1) ^ 2) *
        ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) * pivEtaT b lam x t)) t := by
    convert (((hasDerivAt_tanh_ratio hUt hU0).const_mul (4 * A)).const_add n).const_mul
      (1 / (2 * m * smb)) using 1
    · funext r; exact (pivF_def A m smb n U x r).symm
    · field_simp [hm, hsmb0, hU0, ht0]
  rw [isAuxFieldAt_def]; refine ⟨_, _, hfx, hft, ?_, ?_⟩
  · rw [pivPhi_def, pivPsi_def]
    field_simp [hm, hsmb0, hst, hstPow0, hU0, pivHalfPhase_ne_zero b lam x t, hsE0]
    rw [hsF₁, hsU]; ring
  · have h4 : ∀ a c : ℂ, a ^ 2 = c → a ^ 4 = c ^ 2 := fun a c h ↦ by rw [← h]; ring
    rw [pivP_def, pivQ_def, pivPhi_def, pivPsi_def, hsmb]
    field_simp [hm, hA, hsb0, Complex.I_ne_zero, hF₁0, hU0, hst, ht0, htPow0, hstPow0,
      pivHalfPhase_ne_zero b lam x t, pivPhase_ne_zero b lam x t, hE0, hsE0]
    rw [h4 _ _ hstPow, h4 _ _ hsE, h4 _ _ (pivHalfPhase_sq b lam x t),
      hsF₁, hsE, hstPow, hsU, pivHalfPhase_sq, hst_sq]
    rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;>
      (rw [hb1] at hsb ⊢; ring_nf; simp only [hsb, Complex.I_sq, Complex.I_pow_three]; ring)

private theorem piv_lax_t_alg {b lam x t : ℝ} {A phi₀ : ℂ} {F₁ F₂ : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (hb : (b : ℂ) ^ 2 = 1) (hF₁ : F₁ (pivEta b lam x t) ≠ 0) :
    let μ : ℂ := (lam : ℂ) * (Real.sqrt t : ℂ);
    let tEtaT : ℂ := 2 * (b : ℂ) * μ - (pivEta b lam x t : ℂ) / 2;
    (-(2 + phi₀) / 4 - A * pivT U x t - I * (b : ℂ) * μ ^ 2 -
        (1 / 2 : ℂ) * tEtaT * pivM (-1) b lam A F₁ F₂ U x t =
      -(1 / 2 : ℂ) * I * (2 * (b : ℂ) * μ ^ 2 +
        ((b : ℂ) / 4) * pivM 1 b lam A F₁ F₂ U x t * pivM (-1) b lam A F₁ F₂ U x t) -
      (1 / 4 : ℂ) * I * (b : ℂ) * (pivDM (-1) b lam A phi₀ F₁ F₂ U x t -
        (pivL b lam F₁ x t + 2 * I * μ) * pivM (-1) b lam A F₁ F₂ U x t)) ∧
    (phi₀ / 4 - A * pivT U x t + I * (b : ℂ) * μ ^ 2 -
        (1 / 2 : ℂ) * tEtaT * pivM 1 b lam A F₁ F₂ U x t =
      -(1 / 4 : ℂ) * (b : ℂ) * (2 * μ * pivM 1 b lam A F₁ F₂ U x t -
        I * (pivDM 1 b lam A phi₀ F₁ F₂ U x t +
          pivL b lam F₁ x t * pivM 1 b lam A F₁ F₂ U x t)) +
      (1 / 2 : ℂ) * I * (2 * (b : ℂ) * μ ^ 2 +
        ((b : ℂ) / 4) * pivM 1 b lam A F₁ F₂ U x t * pivM (-1) b lam A F₁ F₂ U x t)) := by
  intro μ tEtaT
  constructor <;> (
    dsimp only [pivDM, pivDT, pivL, pivM, μ, tEtaT]; rw [pivF3_def]
    generalize pivT U x t = T; generalize F₁ (pivEta b lam x t) = f1 at hF₁ ⊢
    generalize F₂ (pivEta b lam x t) = f2; generalize (pivEta b lam x t : ℂ) = η
    generalize (lam : ℂ) * (Real.sqrt t : ℂ) = mu
    field_simp [hF₁]
    rcases sq_eq_one_iff.mp hb with hb1 | hb1 <;>
      (rw [hb1]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring))

/-- Case 2 Painlevé IV soliton fields satisfy the AKNS Lax pair (`eq:Lax`–`eq:Lat`). -/
theorem pivSoliton_isAKNSLaxPairAt
    {b lam x t : ℝ} {A m phi₀ sb smb : ℂ} {F₁ F₂ E tPow sF₁ sE stPow : ℝ → ℂ} {U sU : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m ≠ 0)
    (hsb : sb ^ 2 = (b : ℂ)) (hsmb : smb = I * sb)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hsF₁ : sF₁ (pivEta b lam x t) ^ 2 = F₁ (pivEta b lam x t))
    (hsE : sE (pivEta b lam x t) ^ 2 = E (pivEta b lam x t)) (hstPow : stPow t ^ 2 = tPow t)
    (hF₁ : HasDerivAt F₁ (F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hF₂ : HasDerivAt F₂ (pivF3 (b : ℂ) A phi₀ F₁ F₂ (pivEta b lam x t)) (pivEta b lam x t))
    (hE : HasDerivAt E (-2 * I * (b : ℂ) * ((pivEta b lam x t : ℂ) / 2 -
      (F₁ (pivEta b lam x t))⁻¹) * E (pivEta b lam x t)) (pivEta b lam x t))
    (hUx : HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam x t) / (Real.sqrt t : ℂ) * U x t) x)
    (hUt : HasDerivAt (fun r ↦ U x r) (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t)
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
    IsAKNSLaxPairAt (b : ℂ) sb (lam : ℂ)
      (pivP b lam A m F₁ F₂ E tPow U) (pivQ b lam A m F₁ F₂ E tPow U)
      (pivPhi b lam sF₁ sE stPow U sU) (pivPsi b lam A m smb sF₁ sE stPow U sU) x t := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hsb0 : sb ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← hbC, ← hsb, h0, zero_pow two_ne_zero, zero_pow two_ne_zero])
  have hsmb0 : smb ≠ 0 := by rw [hsmb]; exact mul_ne_zero Complex.I_ne_zero hsb0
  have hsF₁0 : sF₁ (pivEta b lam x t) ≠ 0 := fun h0 ↦ hF₁0 (by rw [← hsF₁, h0]; ring)
  have hsE0 : sE (pivEta b lam x t) ≠ 0 := fun h0 ↦ hE0 (by rw [← hsE, h0]; ring)
  have hstPow0 : stPow t ≠ 0 := fun h0 ↦ htPow0 (by rw [← hstPow, h0]; ring)
  have hH0 := pivHalfPhase_ne_zero b lam x t; have hP0 := pivPhase_ne_zero b lam x t
  have hpx := hasDerivAt_pivP_x (tPow := tPow) ht hm hF₁0 hU0 hF₁ hF₂ hE hUx
  have hqx := hasDerivAt_pivQ_x (m := m) (tPow := tPow) ht hA hF₁0 hU0 hE0 hF₁ hF₂ hE hUx
  let Sx : ℝ → ℂ := fun z ↦ 2 * sU z t / (U z t + 1)
  let St : ℝ → ℂ := fun r ↦ 2 * sU x r / (U x r + 1)
  let HEx : ℝ → ℂ := fun z ↦ pivHalfPhase b lam z t * sE (pivEta b lam z t)
  let HEt : ℝ → ℂ := fun r ↦ pivHalfPhase b lam x r * sE (pivEta b lam x r)
  have hHE0 : HEx x ≠ 0 := mul_ne_zero hH0 hsE0
  have hSx : HasDerivAt Sx
      (-(A * F₁ (pivEta b lam x t) * pivT U x t / (Real.sqrt t : ℂ)) * Sx x) x := by
    convert (hsUx.const_mul 2).div (hUx.add_const 1) hU0 using 1
    dsimp only [Sx, pivT]; field_simp [hU0, hst]; ring
  have hSt : HasDerivAt St
      (-(A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) * pivEtaT b lam x t) * pivT U x t) * St t) t := by
    convert (hsUt.const_mul 2).div (hUt.add_const 1) hU0 using 1
    dsimp only [St, pivT]; field_simp [hU0, ht0]; ring
  have hHEx : HasDerivAt HEx ((pivL b lam F₁ x t / (2 * (Real.sqrt t : ℂ))) * HEx x) x := by
    convert (hasDerivAt_pivHalfPhase_x b lam x t).mul (hasDerivAt_comp_pivEta_x hsE') using 1
    dsimp only [HEx, pivL]; field_simp [hF₁0, hst]; ring
  have hHEt : HasDerivAt HEt ((I * (b : ℂ) * (lam : ℂ) ^ 2 + (-I * (b : ℂ) *
      ((pivEta b lam x t : ℂ) / 2 - (F₁ (pivEta b lam x t))⁻¹)) *
        pivEtaT b lam x t) * HEt t) t := by
    convert (hasDerivAt_pivHalfPhase_t b lam x t).mul (hasDerivAt_comp_pivEta_t ht hsE') using 1
    dsimp only [HEt]; field_simp [hF₁0]
  have hphix : HasDerivAt (fun y ↦ pivPhi b lam sF₁ sE stPow U sU y t)
      ((-I * (lam : ℂ) - pivM (-1) b lam A F₁ F₂ U x t / (2 * (Real.sqrt t : ℂ))) *
        pivPhi b lam sF₁ sE stPow U sU x t) x := by
    convert (((hasDerivAt_comp_pivEta_x hsF₁').mul_const
      (((Real.sqrt t : ℂ) * stPow t)⁻¹)).mul hSx).mul (hHEx.inv hHE0) using 1
    · funext y; exact (pivPhi_def b lam sF₁ sE stPow U sU y t).symm
    · rw [pivPhi_def]; dsimp only [Sx, HEx, pivM, pivL, pivT]
      simp only [Pi.mul_apply, Pi.inv_apply]
      field_simp [hsF₁0, hF₁0, hst, hstPow0, hU0, hH0, hsE0]; rw [hsF₁]; ring
  have hpsix : HasDerivAt (fun y ↦ pivPsi b lam A m smb sF₁ sE stPow U sU y t)
      ((I * (lam : ℂ) - pivM 1 b lam A F₁ F₂ U x t / (2 * (Real.sqrt t : ℂ))) *
        pivPsi b lam A m smb sF₁ sE stPow U sU x t) x := by
    convert ((((hasDerivAt_comp_pivEta_x hsF₁').const_mul
      (2 * A ^ 2 / (m * smb))).mul_const (stPow t)).mul hSx).mul hHEx using 1
    · funext y; exact (pivPsi_def b lam A m smb sF₁ sE stPow U sU y t).symm
    · rw [pivPsi_def]; dsimp only [Sx, HEx, pivM, pivL, pivT]; simp only [Pi.mul_apply]
      field_simp [hm, hsmb0, hsF₁0, hF₁0, hst, hU0, hH0, hsE0]; rw [hsF₁]; ring
  have hsqt_t : HasDerivAt (fun r ↦ (Real.sqrt r : ℂ)) (1 / (2 * (Real.sqrt t : ℂ))) t := by
    convert hasDerivAt_ofReal_comp (Real.hasDerivAt_sqrt ht.ne') using 1; push_cast; rfl
  have hphit : HasDerivAt (fun r ↦ pivPhi b lam sF₁ sE stPow U sU x r)
      (((-(2 + phi₀) / 4 - A * pivT U x t - I * (b : ℂ) * ((lam : ℂ) * (Real.sqrt t : ℂ)) ^ 2 -
        (1 / 2 : ℂ) * ((t : ℂ) * pivEtaT b lam x t) * pivM (-1) b lam A F₁ F₂ U x t) / (t : ℂ)) *
        pivPhi b lam sF₁ sE stPow U sU x t) t := by
    have hinvt := (hsqt_t.mul hstPow').inv (mul_ne_zero hst hstPow0)
    convert (((hasDerivAt_comp_pivEta_t ht hsF₁').mul hinvt).mul hSt).mul (hHEt.inv hHE0) using 1
    · funext r; exact (pivPhi_def b lam sF₁ sE stPow U sU x r).symm
    · rw [pivPhi_def]; dsimp only [St, HEt, pivM, pivT]; simp only [Pi.mul_apply, Pi.inv_apply]
      field_simp [hsF₁0, hF₁0, hst, ht0, hstPow0, hU0, hH0, hsE0]; rw [hsF₁, hst_sq]; ring
  have hpsit : HasDerivAt (fun r ↦ pivPsi b lam A m smb sF₁ sE stPow U sU x r)
      (((phi₀ / 4 - A * pivT U x t + I * (b : ℂ) * ((lam : ℂ) * (Real.sqrt t : ℂ)) ^ 2 -
        (1 / 2 : ℂ) * ((t : ℂ) * pivEtaT b lam x t) * pivM 1 b lam A F₁ F₂ U x t) / (t : ℂ)) *
        pivPsi b lam A m smb sF₁ sE stPow U sU x t) t := by
    convert ((((hasDerivAt_comp_pivEta_t ht hsF₁').const_mul
      (2 * A ^ 2 / (m * smb))).mul hstPow').mul hSt).mul hHEt using 1
    · funext r; exact (pivPsi_def b lam A m smb sF₁ sE stPow U sU x r).symm
    · rw [pivPsi_def]; dsimp only [St, HEt, pivM, pivT]; simp only [Pi.mul_apply]
      field_simp [hm, hsmb0, hsF₁0, hF₁0, hst, ht0, hstPow0, hU0, hH0, hsE0]
      rw [hsF₁, hst_sq]; ring
  have hp0 := pivP_eq_factor (b := b) (lam := lam) (A := A) (F₁ := F₁) (F₂ := F₂)
    (E := E) (tPow := tPow) (U := U) (x := x) (t := t) hm hF₁0
  have hq0 := pivQ_eq_factor (b := b) (lam := lam) (m := m) (F₁ := F₁) (F₂ := F₂)
    (E := E) (tPow := tPow) (U := U) (x := x) (t := t) hA hF₁0
  have htEta : (t : ℂ) * pivEtaT b lam x t =
      2 * (b : ℂ) * ((lam : ℂ) * (Real.sqrt t : ℂ)) - (pivEta b lam x t : ℂ) / 2 := by
    field_simp [ht0]; ring
  have halg := piv_lax_t_alg (A := A) (phi₀ := phi₀) (F₂ := F₂) (U := U) hbC hF₁0
  rw [isAKNSLaxPairAt_def]
  refine ⟨_, _, _, _, _, _, hpx, hqx, hphix, hpsix, hphit, hpsit, ?_, ?_, ?_, ?_⟩
  · rw [hq0, pivPhi_def, pivPsi_def, hsmb]; generalize pivM (-1) b lam A F₁ F₂ U x t = Mq
    field_simp [hm, hA, hsb0, Complex.I_ne_zero, hst, ht0, htPow0, hstPow0, hU0, hH0, hP0,
      hE0, hsE0]
    rw [hstPow, pivHalfPhase_sq, hsE]; ring_nf; rw [hst_sq]; ring
  · rw [hp0, pivPhi_def, pivPsi_def, hsmb]; generalize pivM 1 b lam A F₁ F₂ U x t = Mp
    field_simp [hm, hsb0, Complex.I_ne_zero, hst, hstPow0, hU0, hH0, hP0, hE0, hsE0]
    rw [hstPow, pivHalfPhase_sq, hsE]
    rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;>
      (rw [hb1] at hsb ⊢; ring_nf; simp only [hsb, Complex.I_sq]; ring)
  · rw [htEta, halg.1, hp0, hq0, pivPhi_def, pivPsi_def, hsmb]
    generalize pivDM (-1) b lam A phi₀ F₁ F₂ U x t = DMq; generalize pivL b lam F₁ x t = L0
    generalize pivM 1 b lam A F₁ F₂ U x t = Mp; generalize pivM (-1) b lam A F₁ F₂ U x t = Mq
    field_simp [hm, hA, hsb0, Complex.I_ne_zero, hst, ht0, htPow0, hstPow0, hU0, hH0, hP0,
      hE0, hsE0]
    rw [hstPow, pivHalfPhase_sq, hsE, hst_sq]
    ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  · rw [htEta, halg.2, hp0, hq0, pivPhi_def, pivPsi_def, hsmb]
    generalize pivDM 1 b lam A phi₀ F₁ F₂ U x t = DMp; generalize pivL b lam F₁ x t = L0
    generalize pivM 1 b lam A F₁ F₂ U x t = Mp; generalize pivM (-1) b lam A F₁ F₂ U x t = Mq
    field_simp [hm, hA, hsb0, Complex.I_ne_zero, hst, ht0, htPow0, hstPow0, hU0, hH0, hP0,
      hE0, hsE0]
    rw [hstPow, pivHalfPhase_sq, hsE, hst_sq]
    rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;>
      (rw [hb1] at hsb ⊢; ring_nf; simp only [hsb, Complex.I_sq, Complex.I_pow_three]; ring)

/-! ### Section 5: NLS Reality Reduction and Exponential-Logarithm Bridge -/

private theorem pivQ_eq_mul_conj_pivP
    {b lam A x t : ℝ} {m : ℂ} {F₁ F₂ E tPow : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m * starRingEnd ℂ m = 4 * (A : ℂ) ^ 4)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0)
    (hF₁_re : starRingEnd ℂ (F₁ (pivEta b lam x t)) = F₁ (pivEta b lam x t))
    (hF₂_re : starRingEnd ℂ (F₂ (pivEta b lam x t)) = F₂ (pivEta b lam x t))
    (hU_re : starRingEnd ℂ (U x t) = U x t)
    (hE_unit : E (pivEta b lam x t) * starRingEnd ℂ (E (pivEta b lam x t)) = 1)
    (htPow_eq : tPow t = (Real.sqrt t : ℂ)⁻¹) :
    pivQ b lam (A : ℂ) m F₁ F₂ E tPow U x t =
      (b : ℂ) * starRingEnd ℂ (pivP b lam (A : ℂ) m F₁ F₂ E tPow U x t) := by
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have hmc0 : starRingEnd ℂ m ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr fun h0 ↦ by
    rw [h0, zero_mul] at hm; exact (mul_ne_zero (by norm_num) (pow_ne_zero 4 hAC)) hm.symm
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hphase_conj : starRingEnd ℂ (pivPhase b lam x t) = (pivPhase b lam x t)⁻¹ := by
    rw [pivPhase_def, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1
    simp only [map_add, map_mul, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [pivQ_def, pivP_def, htPow_eq]
  simp only [map_neg, map_mul, map_div₀, map_add, map_sub, map_pow, map_inv₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, hF₁_re, hF₂_re, hU_re, hphase_conj,
    eq_inv_of_mul_eq_one_right hE_unit]
  rw [show ((Real.sqrt t : ℂ)⁻¹ * (t : ℂ))⁻¹ = (Real.sqrt t : ℂ)⁻¹ by
    rw [← hst_sq]; field_simp [hst]]
  field_simp [hAC, hmc0, hF₁0, hst, pivPhase_ne_zero b lam x t, left_ne_zero_of_mul_eq_one hE_unit]
  linear_combination (2 * (A : ℂ) * F₁ (pivEta b lam x t) ^ 2 * ((U x t - 1) / (U x t + 1)) -
    I * (b : ℂ) * (pivEta b lam x t : ℂ) * F₁ (pivEta b lam x t) +
    2 * I * (b : ℂ) - F₂ (pivEta b lam x t)) * (-hm + 4 * (A : ℂ) ^ 4 * hbC)

/-- Signed NLS reduction (`q = b p^*`) of Case 2 Painlevé IV solitons for `b = ±1`, `φ₀ = -1`,
real `A, F₁, F₂, U`, unit-modulus `E`, and `|m|² = 4 A⁴`. -/
theorem pivSoliton_isSignedNLSSolutionAt
    {b lam A x t : ℝ} {m : ℂ} {F₁ F₂ E tPow : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m * starRingEnd ℂ m = 4 * (A : ℂ) ^ 4)
    (hF₁0 : F₁ (pivEta b lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁_re : starRingEnd ℂ (F₁ (pivEta b lam x t)) = F₁ (pivEta b lam x t))
    (hF₂_re : starRingEnd ℂ (F₂ (pivEta b lam x t)) = F₂ (pivEta b lam x t))
    (hU_re : starRingEnd ℂ (U x t) = U x t)
    (hE_unit : E (pivEta b lam x t) * starRingEnd ℂ (E (pivEta b lam x t)) = 1)
    (htPow_eq : tPow t = (Real.sqrt t : ℂ)⁻¹)
    (hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), HasDerivAt F₁ (F₂ η) η)
    (hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt F₂ (pivF3 (b : ℂ) (A : ℂ) (-1) F₁ F₂ η) η)
    (hE : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt E (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * E η) η)
    (hUx : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ U z t)
      (2 * (A : ℂ) * F₁ (pivEta b lam y t) / (Real.sqrt t : ℂ) * U y t) y)
    (hUt : HasDerivAt (fun r ↦ U x r) (2 * (A : ℂ) * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t)
    (htPow : HasDerivAt tPow (((-1 : ℂ) / 2) * tPow t / (t : ℂ)) t) :
    IsSignedNLSSolutionAt b b (pivP b lam (A : ℂ) m F₁ F₂ E tPow U) x t := by
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have hm0 : m ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hm; exact (mul_ne_zero (by norm_num) (pow_ne_zero 4 hAC)) hm.symm
  have hakns := pivSoliton_isAKNSSolutionAt hb ht hAC hm0 hF₁0 hU0
    (left_ne_zero_of_mul_eq_one hE_unit)
    (by rw [htPow_eq]; exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'))
    hF₁ hF₂ hE hUx hUt htPow
  rw [isAKNSSolutionAt_def] at hakns
  rcases hakns with ⟨pt, px, pxx, -, -, -, hpx, hpxx, hpt, -, -, -, hp_eq, -⟩
  rw [isSignedNLSSolutionAt_def]; refine ⟨pt, px, pxx, hpx, hpxx, hpt, ?_⟩
  rw [pivQ_eq_mul_conj_pivP hb ht hA hm hF₁0 hF₁_re hF₂_re hU_re hE_unit htPow_eq] at hp_eq
  have hnorm : pivP b lam (A : ℂ) m F₁ F₂ E tPow U x t *
      starRingEnd ℂ (pivP b lam (A : ℂ) m F₁ F₂ E tPow U x t) =
      ((‖pivP b lam (A : ℂ) m F₁ F₂ E tPow U x t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  linear_combination hp_eq + I * (b : ℂ) * pivP b lam (A : ℂ) m F₁ F₂ E tPow U x t * hnorm

/-- Focusing NLS reduction (`b = 1`, `q = p^*`) of Case 2 Painlevé IV solitons (`eq:nls`). -/
theorem pivSoliton_isNLSSolutionAt
    {lam A x t : ℝ} {m : ℂ} {F₁ F₂ E tPow : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (ht : 0 < t) (hA : A ≠ 0) (hm : m * starRingEnd ℂ m = 4 * (A : ℂ) ^ 4)
    (hF₁0 : F₁ (pivEta 1 lam x t) ≠ 0) (hU0 : U x t + 1 ≠ 0)
    (hF₁_re : starRingEnd ℂ (F₁ (pivEta 1 lam x t)) = F₁ (pivEta 1 lam x t))
    (hF₂_re : starRingEnd ℂ (F₂ (pivEta 1 lam x t)) = F₂ (pivEta 1 lam x t))
    (hU_re : starRingEnd ℂ (U x t) = U x t)
    (hE_unit : E (pivEta 1 lam x t) * starRingEnd ℂ (E (pivEta 1 lam x t)) = 1)
    (htPow_eq : tPow t = (Real.sqrt t : ℂ)⁻¹)
    (hF₁ : ∀ᶠ η : ℝ in nhds (pivEta 1 lam x t), HasDerivAt F₁ (F₂ η) η)
    (hF₂ : ∀ᶠ η : ℝ in nhds (pivEta 1 lam x t),
      HasDerivAt F₂ (pivF3 (1 : ℂ) (A : ℂ) (-1) F₁ F₂ η) η)
    (hE : ∀ᶠ η : ℝ in nhds (pivEta 1 lam x t),
      HasDerivAt E (-2 * I * (1 : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * E η) η)
    (hUx : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ U z t)
      (2 * (A : ℂ) * F₁ (pivEta 1 lam y t) / (Real.sqrt t : ℂ) * U y t) y)
    (hUt : HasDerivAt (fun r ↦ U x r) (2 * (A : ℂ) * ((t : ℂ)⁻¹ + F₁ (pivEta 1 lam x t) *
      ((4 * (1 : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta 1 lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t)
    (htPow : HasDerivAt tPow (((-1 : ℂ) / 2) * tPow t / (t : ℂ)) t) :
    IsNLSSolutionAt 1 (pivP 1 lam (A : ℂ) m F₁ F₂ E tPow U) x t := by
  rw [isNLSSolutionAt_def]
  exact pivSoliton_isSignedNLSSolutionAt (by norm_num) ht hA hm hF₁0 hU0 hF₁_re hF₂_re hU_re
    hE_unit htPow_eq hF₁ (by simpa only [Complex.ofReal_one] using hF₂)
    (by simpa only [Complex.ofReal_one] using hE) hUx
    (by simpa only [Complex.ofReal_one] using hUt) htPow

/-- Bridge corollary: any solution `(F, F₁, K)` of `IsPainleveIVReductionAt` produces a Case 2
AKNS solution in the explicit `exp`/`log`/`tanh` form of `eq:PIV`. -/
theorem pivSoliton_of_exp_log
    {b lam x t : ℝ} {A m phi₀ : ℂ} {F F₁ K : ℝ → ℂ}
    (hb : b ^ 2 = 1) (ht : 0 < t) (hA : A ≠ 0) (hm : m ≠ 0)
    (hF : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), HasDerivAt F (F₁ η) η)
    (hred : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), IsPainleveIVReductionAt (b : ℂ) A phi₀ F₁ K η)
    (hcosh : Complex.cosh (A * (Complex.log (t : ℂ) + F (pivEta b lam x t))) ≠ 0) :
    let E : ℝ → ℂ := fun η ↦ Complex.exp (-2 * K η);
    let tPow : ℝ → ℂ := fun r ↦ Complex.exp ((phi₀ / 2) * Complex.log (r : ℂ));
    let U : ℝ → ℝ → ℂ := fun y r ↦
      Complex.exp (2 * A * (Complex.log (r : ℂ) + F (pivEta b lam y r)));
    IsAKNSSolutionAt (b : ℂ) (pivP b lam A m F₁ (deriv F₁) E tPow U)
      (pivQ b lam A m F₁ (deriv F₁) E tPow U) x t ∧
      (U x t - 1) / (U x t + 1) =
        Complex.tanh (A * (Complex.log (t : ℂ) + F (pivEta b lam x t))) ∧
      pivPhase b lam x t * E (pivEta b lam x t) =
        Complex.exp (-(2 * I * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ) -
          2 * I * (Real.sqrt t : ℂ) * (lam : ℂ) * (pivEta b lam x t : ℂ) +
          2 * K (pivEta b lam x t))) := by
  intro E tPow U
  have hU0 : U x t + 1 ≠ 0 := fun h0 ↦ hcosh <| by
    rw [Complex.cosh, Complex.exp_neg]
    have hmul : U x t = Complex.exp (A * (Complex.log (t : ℂ) + F (pivEta b lam x t))) ^ 2 := by
      dsimp only [U]; rw [mul_assoc, two_mul, Complex.exp_add, sq]
    rw [hmul] at h0
    field_simp [Complex.exp_ne_zero (A * (Complex.log (t : ℂ) + F (pivEta b lam x t)))]
    linear_combination h0
  have hlog : HasDerivAt (fun r : ℝ ↦ Complex.log (r : ℂ)) ((t : ℂ)⁻¹) t := by
    simpa only [Function.comp_def] using
      (Complex.hasDerivAt_log (Or.inl (by simp [ht]) : (t : ℂ) ∈ Complex.slitPlane)).comp_ofReal
  have hF₁0 : F₁ (pivEta b lam x t) ≠ 0 := by
    have h0 := hred.self_of_nhds; rw [isPainleveIVReductionAt_def] at h0; exact h0.1
  have hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), HasDerivAt F₁ (deriv F₁ η) η := by
    filter_upwards [hred] with η hη
    rw [isPainleveIVReductionAt_def] at hη; rcases hη with ⟨-, F₂, -, -, h1, -, -⟩; rwa [h1.deriv]
  have hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt (deriv F₁) (pivF3 (b : ℂ) A phi₀ F₁ (deriv F₁) η) η := by
    filter_upwards [hred] with η hη
    rw [isPainleveIVReductionAt_def] at hη; rcases hη with ⟨hne, F₂, F₃, -, h1, h2, heq⟩
    rwa [← show F₃ = pivF3 (b : ℂ) A phi₀ F₁ (deriv F₁) η by
      rw [pivF3_def, h1.deriv, ← heq]; field_simp [hne]]
  have hE : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt E (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * E η) η := by
    filter_upwards [hred] with η hη
    rw [isPainleveIVReductionAt_def] at hη; rcases hη with ⟨-, -, -, hK, -, -, -⟩
    convert (hK.const_mul (-2)).cexp using 1; dsimp only [E]; ring
  have hUx : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ U z t)
      (2 * A * F₁ (pivEta b lam y t) / (Real.sqrt t : ℂ) * U y t) y := by
    filter_upwards [(hasDerivAt_pivEta_x b lam x t).continuousAt.eventually hF] with y hy
    convert (((hasDerivAt_comp_pivEta_x hy).const_add (Complex.log (t : ℂ))).const_mul
      (2 * A)).cexp using 1; dsimp only [U]; ring
  have hUt : HasDerivAt (fun r ↦ U x r) (2 * A * ((t : ℂ)⁻¹ + F₁ (pivEta b lam x t) *
      ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
        (2 * (t : ℂ)))) * U x t) t := by
    convert ((hlog.add (hasDerivAt_comp_pivEta_t ht hF.self_of_nhds)).const_mul
      (2 * A)).cexp using 1; simp only [U, Pi.add_apply]; ring
  have htPow : HasDerivAt tPow ((phi₀ / 2) * tPow t / (t : ℂ)) t := by
    convert (hlog.const_mul (phi₀ / 2)).cexp using 1; dsimp only [tPow]; ring
  refine ⟨pivSoliton_isAKNSSolutionAt hb ht hA hm hF₁0 hU0 (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) hF₁ hF₂ hE hUx hUt htPow, ?_, ?_⟩
  · have h2 : 2 * (A * (Complex.log (t : ℂ) + F (pivEta b lam x t))) =
        2 * A * (Complex.log (t : ℂ) + F (pivEta b lam x t)) := by ring
    dsimp only [U]; rw [← h2]
    exact (tanh_eq_exp_ratio (by dsimp only [U] at hU0; rwa [← h2] at hU0)).symm
  · rw [pivPhase_eq_exp_eta ht]; dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring

/-! ### Section 6: Literal Source-Errata Counterexamples -/

/-- Counterexample to `v3`'s literal `t^{-φ₀/4}` exponent in `ψ` (`eq:PIV`, `NLSE.tex:179`) on a
genuine exact Case 2 Painlevé IV soliton solution (`b = 1`, `sb = 1`, `smb = i`, `λ = 0`,
`A = 1/12`, `φ₀ = -1`, `m = 1`, `n = 0`, `F₁(η) = 6/η`, `F₂(η) = -6/η²`, `E(η) = exp(-i η²/3)`,
`U(y, r) = y r^{-1/3}`) at `(x, t) = (1, 16)`: the repaired fields (`t^{φ₀/4} = t^{-1/4}`) solve
the AKNS system, AKNS Lax pair, and auxiliary field equations, whereas `v3`'s literal `ψ` with
opposite-sign `t^{-φ₀/4} = t^{1/4}` fails the auxiliary field equations. -/
theorem eq_PIV_psi_literal_counterexample :
    let F₁ : ℝ → ℂ := fun η ↦ 6 / (η : ℂ);
    let F₂ : ℝ → ℂ := fun η ↦ -6 / (η : ℂ) ^ 2;
    let E : ℝ → ℂ := fun η ↦ Complex.exp (-(1 / 3 : ℂ) * I * (η : ℂ) ^ 2);
    let tPow : ℝ → ℂ := fun r ↦ (Real.sqrt r : ℂ)⁻¹;
    let stPow : ℝ → ℂ := fun r ↦ ((r ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ);
    let U : ℝ → ℝ → ℂ := fun y r ↦ (y : ℂ) * ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ);
    let sF₁ : ℝ → ℂ := fun η ↦ (Real.sqrt 6 : ℂ) * (Real.sqrt η : ℂ)⁻¹;
    let sE : ℝ → ℂ := fun η ↦ Complex.exp (-(1 / 6 : ℂ) * I * (η : ℂ) ^ 2);
    let sU : ℝ → ℝ → ℂ := fun y r ↦ (Real.sqrt y : ℂ) * ((r ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ);
    let psiLit : ℝ → ℝ → ℂ := fun y r ↦
      (2 * (1 / 12 : ℂ) ^ 2 / (1 * I)) * sF₁ (pivEta 1 0 y r) *
        ((r ^ (-((-1 : ℝ) / 4)) : ℝ) : ℂ) * (2 * sU y r / (U y r + 1)) *
        (pivHalfPhase 1 0 y r * sE (pivEta 1 0 y r));
    IsAKNSSolutionAt 1 (pivP 1 0 (1 / 12) 1 F₁ F₂ E tPow U)
      (pivQ 1 0 (1 / 12) 1 F₁ F₂ E tPow U) 1 16 ∧
    IsAKNSLaxPairAt 1 1 0 (pivP 1 0 (1 / 12) 1 F₁ F₂ E tPow U)
      (pivQ 1 0 (1 / 12) 1 F₁ F₂ E tPow U) (pivPhi 1 0 sF₁ sE stPow U sU)
      (pivPsi 1 0 (1 / 12) 1 I sF₁ sE stPow U sU) 1 16 ∧
    IsAuxFieldAt 1 1 0 (pivP 1 0 (1 / 12) 1 F₁ F₂ E tPow U)
      (pivQ 1 0 (1 / 12) 1 F₁ F₂ E tPow U) (pivPhi 1 0 sF₁ sE stPow U sU)
      (pivPsi 1 0 (1 / 12) 1 I sF₁ sE stPow U sU) (pivF (1 / 12) 1 I 0 U) 1 16 ∧
    ¬ IsAuxFieldAt 1 1 0 (pivP 1 0 (1 / 12) 1 F₁ F₂ E tPow U)
      (pivQ 1 0 (1 / 12) 1 F₁ F₂ E tPow U) (pivPhi 1 0 sF₁ sE stPow U sU)
      psiLit (pivF (1 / 12) 1 I 0 U) 1 16 := by
  intro F₁ F₂ E tPow stPow U sF₁ sE sU psiLit
  have h16_sqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16_n14 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hη : pivEta 1 0 1 16 = 1 / 4 := by rw [pivEta_def, h16_sqrt]; norm_num
  have hη_pos : 0 < pivEta 1 0 1 16 := by rw [hη]; norm_num
  have hηC_ne : (pivEta 1 0 1 16 : ℂ) ≠ 0 := by exact_mod_cast hη_pos.ne'
  have hne : ∀ᶠ η : ℝ in nhds (pivEta 1 0 1 16), (η : ℂ) ≠ 0 := by
    filter_upwards [eventually_ne_nhds hη_pos.ne'] with η hη0; exact_mod_cast hη0
  have hrpow16 : ∀ p : ℝ,
      HasDerivAt (fun r : ℝ ↦ ((r ^ p : ℝ) : ℂ)) ((p : ℂ) * ((16 ^ p : ℝ) : ℂ) / 16) 16 :=
    fun p ↦ by
      convert hasDerivAt_ofReal_comp
        (Real.hasDerivAt_rpow_const (x := (16 : ℝ)) (p := p) (Or.inl (by norm_num))) using 1
      rw [show p - 1 = p + (-1 : ℝ) by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]
      push_cast; ring
  have hF₁ : ∀ᶠ η : ℝ in nhds (pivEta 1 0 1 16), HasDerivAt F₁ (F₂ η) η := by
    filter_upwards [hne] with η hη0
    convert ((hasDerivAt_ofReal η).inv hη0).const_mul 6 using 1
    · funext r; simp only [F₁, div_eq_mul_inv, Pi.inv_apply]
    · dsimp only [F₂]; field_simp [hη0]
  have hF₂ : ∀ᶠ η : ℝ in nhds (pivEta 1 0 1 16),
      HasDerivAt F₂ (pivF3 ((1 : ℝ) : ℂ) (1 / 12) (-1) F₁ F₂ η) η := by
    filter_upwards [hne] with η hη0
    convert (((hasDerivAt_ofReal η).pow 2).inv (pow_ne_zero 2 hη0)).const_mul (-6) using 1
    · funext r; simp only [F₂, div_eq_mul_inv, Pi.inv_apply, Pi.pow_apply]
    · rw [pivF3_def]; simp only [F₁, F₂, Pi.pow_apply, Complex.ofReal_one]
      field_simp [hη0]; ring_nf; rw [Complex.I_sq]; ring
  have hE : ∀ᶠ η : ℝ in nhds (pivEta 1 0 1 16),
      HasDerivAt E (-2 * I * ((1 : ℝ) : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * E η) η := by
    filter_upwards [hne] with η hη0
    convert (((hasDerivAt_ofReal η).pow 2).const_mul (-(1 / 3 : ℂ) * I)).cexp using 1
    simp only [E, F₁, Pi.pow_apply, Complex.ofReal_one]; field_simp [hη0]; ring
  have hUx : ∀ᶠ y in nhds (1 : ℝ), HasDerivAt (fun z ↦ U z 16)
      (2 * (1 / 12 : ℂ) * F₁ (pivEta 1 0 y 16) / (Real.sqrt 16 : ℂ) * U y 16) y := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with y hy
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    convert (hasDerivAt_ofReal y).mul_const ((16 ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) using 1
    rw [pivEta_def, h16_sqrt]; dsimp only [F₁, U]
    simp only [mul_zero, zero_mul, add_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hyC]; ring
  have hUt : HasDerivAt (fun r ↦ U 1 r)
      (2 * (1 / 12 : ℂ) * ((16 : ℂ)⁻¹ + F₁ (pivEta 1 0 1 16) *
        ((4 * ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (Real.sqrt 16 : ℂ) -
          (pivEta 1 0 1 16 : ℂ)) / (2 * (16 : ℂ)))) * U 1 16) 16 := by
    convert hrpow16 (-(1 / 3 : ℝ)) using 1
    · funext r; simp only [U, Complex.ofReal_one, one_mul]
    · rw [hη, h16_sqrt]; dsimp only [F₁, U]
      simp only [Complex.ofReal_one, Complex.ofReal_zero]; push_cast; ring
  have htPow : HasDerivAt tPow (((-1 : ℂ) / 2) * tPow 16 / (16 : ℂ)) 16 := by
    have hsq : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ)) (1 / (2 * (Real.sqrt 16 : ℂ))) 16 := by
      convert hasDerivAt_ofReal_comp (Real.hasDerivAt_sqrt (x := (16 : ℝ)) (by norm_num)) using 1
      push_cast; rfl
    convert hsq.inv (by rw [h16_sqrt]; norm_num) using 1
    dsimp only [tPow]; rw [h16_sqrt]; norm_num
  have hF₁0 : F₁ (pivEta 1 0 1 16) ≠ 0 := by rw [hη]; dsimp only [F₁]; norm_num
  have hU0 : U 1 16 + 1 ≠ 0 := by
    dsimp only [U]; exact_mod_cast (by positivity : (0 : ℝ) < 1 * (16 : ℝ) ^ (-(1 / 3 : ℝ)) + 1).ne'
  have hE0 : E (pivEta 1 0 1 16) ≠ 0 := Complex.exp_ne_zero _
  have htPow0 : tPow 16 ≠ 0 := by dsimp only [tPow]; rw [h16_sqrt]; norm_num
  have hsF₁ : sF₁ (pivEta 1 0 1 16) ^ 2 = F₁ (pivEta 1 0 1 16) := by
    rw [hη]; dsimp only [sF₁, F₁]
    rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num),
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hsE : sE (pivEta 1 0 1 16) ^ 2 = E (pivEta 1 0 1 16) := by
    dsimp only [sE, E]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hstPow : stPow 16 ^ 2 = tPow 16 := by
    dsimp only [stPow, tPow]; rw [h16_n14, h16_sqrt]; norm_num
  have hsU : sU 1 16 ^ 2 = U 1 16 := by
    dsimp only [sU, U]; rw [mul_pow, Real.sqrt_one, Complex.ofReal_one, one_pow, one_mul, one_mul,
      ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsF₁' : HasDerivAt sF₁ (F₂ (pivEta 1 0 1 16) / (2 * sF₁ (pivEta 1 0 1 16)))
      (pivEta 1 0 1 16) := by
    have hsη : HasDerivAt (fun η : ℝ ↦ (Real.sqrt η : ℂ))
        (1 / (2 * (Real.sqrt (pivEta 1 0 1 16) : ℂ))) (pivEta 1 0 1 16) := by
      convert hasDerivAt_ofReal_comp (Real.hasDerivAt_sqrt hη_pos.ne') using 1; push_cast; rfl
    convert (hsη.inv (by exact_mod_cast (Real.sqrt_pos.mpr hη_pos).ne')).const_mul
      (Real.sqrt 6 : ℂ) using 1
    rw [hη]; dsimp only [F₂, sF₁]
    have hs6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs14 : (Real.sqrt (1 / 4 : ℝ) : ℂ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hs14]; field_simp [show (Real.sqrt 6 : ℂ) ≠ 0 by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; rw [hs6]; norm_num
  have hsE' : HasDerivAt sE (-I * ((1 : ℝ) : ℂ) * ((pivEta 1 0 1 16 : ℂ) / 2 -
      (F₁ (pivEta 1 0 1 16))⁻¹) * sE (pivEta 1 0 1 16)) (pivEta 1 0 1 16) := by
    convert (((hasDerivAt_ofReal (pivEta 1 0 1 16)).pow 2).const_mul
      (-(1 / 6 : ℂ) * I)).cexp using 1
    simp only [sE, F₁, Pi.pow_apply, Complex.ofReal_one]; field_simp [hηC_ne]; ring
  have hstPow' : HasDerivAt stPow (((-1 : ℂ) / 4) * stPow 16 / (16 : ℂ)) 16 := by
    convert hrpow16 (-(1 / 4 : ℝ)) using 1; dsimp only [stPow]; push_cast; ring
  have hsUx : HasDerivAt (fun z ↦ sU z 16)
      ((1 / 12 : ℂ) * F₁ (pivEta 1 0 1 16) / (Real.sqrt 16 : ℂ) * sU 1 16) 1 := by
    have hsy : HasDerivAt (fun z : ℝ ↦ (Real.sqrt z : ℂ)) (1 / (2 * (Real.sqrt 1 : ℂ))) 1 := by
      convert hasDerivAt_ofReal_comp (Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)) using 1
      push_cast; rfl
    convert hsy.mul_const ((16 ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) using 1
    rw [hη, h16_sqrt]; dsimp only [F₁, sU]; simp only [Real.sqrt_one, Complex.ofReal_one]
    norm_num
  have hsUt : HasDerivAt (fun r ↦ sU 1 r)
      ((1 / 12 : ℂ) * ((16 : ℂ)⁻¹ + F₁ (pivEta 1 0 1 16) *
        ((4 * ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (Real.sqrt 16 : ℂ) -
          (pivEta 1 0 1 16 : ℂ)) / (2 * (16 : ℂ)))) * sU 1 16) 16 := by
    convert hrpow16 (-(1 / 6 : ℝ)) using 1
    · funext r; simp only [sU, Real.sqrt_one, Complex.ofReal_one, one_mul]
    · rw [hη, h16_sqrt]; dsimp only [F₁, sU]
      simp only [Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero]; push_cast; ring
  have haux : IsAuxFieldAt 1 1 0 (pivP 1 0 (1 / 12) 1 F₁ F₂ E tPow U)
      (pivQ 1 0 (1 / 12) 1 F₁ F₂ E tPow U) (pivPhi 1 0 sF₁ sE stPow U sU)
      (pivPsi 1 0 (1 / 12) 1 I sF₁ sE stPow U sU) (pivF (1 / 12) 1 I 0 U) 1 16 := by
    simpa only [Complex.ofReal_one, Complex.ofReal_zero] using
      pivSoliton_isAuxFieldAt (b := 1) (lam := 0) (x := 1) (t := 16) (A := 1 / 12) (m := 1)
        (n := 0) (sb := 1) (smb := I) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp) (by simp) hF₁0 hU0 hE0 htPow0 hsF₁ hsE hstPow hsU hUx.self_of_nhds hUt
  refine ⟨?_, ?_, haux, fun hlit ↦ ?_⟩
  · simpa only [Complex.ofReal_one] using
      pivSoliton_isAKNSSolutionAt (b := 1) (lam := 0) (x := 1) (t := 16) (A := 1 / 12) (m := 1)
        (phi₀ := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF₁0 hU0 hE0
        htPow0 hF₁ hF₂ hE hUx hUt htPow
  · simpa only [Complex.ofReal_one, Complex.ofReal_zero] using
      pivSoliton_isAKNSLaxPairAt (b := 1) (lam := 0) (x := 1) (t := 16) (A := 1 / 12) (m := 1)
        (phi₀ := -1) (sb := 1) (smb := I) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp) (by simp) hF₁0 hU0 hE0 htPow0 hsF₁ hsE hstPow
        hF₁.self_of_nhds hF₂.self_of_nhds hE.self_of_nhds hUx.self_of_nhds hUt
        hsF₁' hsE' hstPow' hsUx hsUt
  · rw [isAuxFieldAt_def] at haux hlit
    rcases haux with ⟨fx₁, -, hfx₁, -, hfx₁_eq, -⟩; rcases hlit with ⟨fx₂, -, hfx₂, -, hfx₂_eq, -⟩
    set φ0 := pivPhi 1 0 sF₁ sE stPow U sU 1 16
    set ψ0 := pivPsi 1 0 (1 / 12) 1 I sF₁ sE stPow U sU 1 16
    have h16_p14 : (16 : ℝ) ^ (-((-1 : ℝ) / 4)) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpsiLit_eq : psiLit 1 16 = 4 * ψ0 := by
      dsimp only [ψ0]; rw [pivPsi_def]; dsimp only [psiLit, stPow]
      rw [h16_n14, h16_p14]; push_cast; ring
    have hsF₁0 : sF₁ (pivEta 1 0 1 16) ≠ 0 := fun h0 ↦ hF₁0 (by rw [← hsF₁, h0]; ring)
    have hsU0 : sU 1 16 ≠ 0 := by
      dsimp only [sU]; rw [Real.sqrt_one, Complex.ofReal_one, one_mul]
      exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 16) _).ne'
    have hne_prod : φ0 * ψ0 ≠ 0 := by
      dsimp only [φ0, ψ0]; rw [pivPhi_def, pivPsi_def]; dsimp only [stPow, sE]
      rw [h16_sqrt, h16_n14]
      simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, inv_eq_zero, Complex.exp_ne_zero,
        pivHalfPhase_ne_zero, hU0, hsF₁0, hsU0, Complex.I_ne_zero, false_or, or_false]; norm_num
    have h14 : (1 : ℂ) = 4 := mul_left_cancel₀ hne_prod <| by
      calc φ0 * ψ0 * 1 = φ0 * ψ0 := mul_one _
        _ = fx₁ := hfx₁_eq.symm
        _ = fx₂ := hfx₁.unique hfx₂
        _ = φ0 * psiLit 1 16 := hfx₂_eq
        _ = φ0 * ψ0 * 4 := by rw [hpsiLit_eq]; ring
    norm_num at h14

/-- Counterexample to the literal `K_η = √(-b) (η/2 - F_{2η}⁻¹)` in `eq:F` (`NLSE.tex:184`):
for the rational seed `F₁(η) = 6/η`, `A = 1/12`, `φ₀ = -1`, `λ = 0`, `m = 1` at `(x, t) = (1, 1)`,
the repaired `K_η = i b (η/2 - F_{2η}⁻¹)` solves AKNS for both `b = 1` and `b = -1`, whereas at
`b = -1` the literal real `K_η = (η/2 - F_{2η}⁻¹)` (`E_lit(η) = exp(-η²/3)`) fails the AKNS PDE. -/
theorem eq_F_K_eta_literal_counterexample :
    let F₁ : ℝ → ℂ := fun η ↦ 6 / (η : ℂ);
    let F₂ : ℝ → ℂ := fun η ↦ -6 / (η : ℂ) ^ 2;
    let tPow : ℝ → ℂ := fun r ↦ (Real.sqrt r : ℂ)⁻¹;
    let U : ℝ → ℝ → ℂ := fun y r ↦ (y : ℂ) * ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ);
    let ERep : ℝ → ℝ → ℂ := fun b η ↦ Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2);
    let ELit : ℝ → ℂ := fun η ↦ Complex.exp (-(1 / 3 : ℂ) * (η : ℂ) ^ 2);
    IsAKNSSolutionAt (1 : ℂ)
      (pivP 1 0 (1 / 12) 1 F₁ F₂ (ERep 1) tPow U)
      (pivQ 1 0 (1 / 12) 1 F₁ F₂ (ERep 1) tPow U) 1 1 ∧
    IsAKNSSolutionAt (-1 : ℂ)
      (pivP (-1) 0 (1 / 12) 1 F₁ F₂ (ERep (-1)) tPow U)
      (pivQ (-1) 0 (1 / 12) 1 F₁ F₂ (ERep (-1)) tPow U) 1 1 ∧
    ¬ IsAKNSSolutionAt (-1 : ℂ)
      (pivP (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U)
      (pivQ (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U) 1 1 := by
  intro F₁ F₂ tPow U ERep ELit
  have hrep : ∀ b : ℝ, b ^ 2 = 1 →
      IsAKNSSolutionAt (b : ℂ) (pivP b 0 (1 / 12) 1 F₁ F₂ (ERep b) tPow U)
        (pivQ b 0 (1 / 12) 1 F₁ F₂ (ERep b) tPow U) 1 1 := by
    intro b hb
    have hη1 : pivEta b 0 1 1 = 1 := by rw [pivEta_def]; norm_num
    have hne : ∀ᶠ η : ℝ in nhds (1 : ℝ), (η : ℂ) ≠ 0 := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with η hη; exact_mod_cast hη
    have hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b 0 1 1), HasDerivAt F₁ (F₂ η) η := by
      rw [hη1]; filter_upwards [hne] with η hη
      convert ((hasDerivAt_ofReal η).inv hη).const_mul 6 using 1
      · funext r; simp only [F₁, div_eq_mul_inv, Pi.inv_apply]
      · dsimp only [F₂]; field_simp [hη]
    have hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b 0 1 1),
        HasDerivAt F₂ (pivF3 (b : ℂ) (1 / 12) (-1) F₁ F₂ η) η := by
      rw [hη1]; filter_upwards [hne] with η hη
      convert (((hasDerivAt_ofReal η).pow 2).inv (pow_ne_zero 2 hη)).const_mul (-6) using 1
      · funext r; simp only [F₂, div_eq_mul_inv, Pi.inv_apply, Pi.pow_apply]
      · rw [pivF3_def]; simp only [F₁, F₂, Pi.pow_apply]
        field_simp [hη]; ring_nf; rw [Complex.I_sq]; ring
    have hE : ∀ᶠ η : ℝ in nhds (pivEta b 0 1 1),
        HasDerivAt (ERep b) (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * ERep b η) η := by
      rw [hη1]; filter_upwards [hne] with η hη
      convert (((hasDerivAt_ofReal η).pow 2).const_mul (-(1 / 3 : ℂ) * I * (b : ℂ))).cexp using 1
      simp only [ERep, F₁, Pi.pow_apply]; field_simp [hη]; ring
    have hUx : ∀ᶠ y in nhds (1 : ℝ), HasDerivAt (fun z ↦ U z 1)
        (2 * (1 / 12 : ℂ) * F₁ (pivEta b 0 y 1) / (Real.sqrt 1 : ℂ) * U y 1) y := by
      filter_upwards [hne] with y hy
      rw [show (fun z : ℝ ↦ U z 1) = (fun z : ℝ ↦ (z : ℂ)) by
        funext z; simp only [U, Real.one_rpow, Complex.ofReal_one, mul_one]]
      convert hasDerivAt_ofReal y using 1
      rw [pivEta_def]; simp only [F₁, U, mul_zero, add_zero, Real.sqrt_one, div_one,
        Real.one_rpow, Complex.ofReal_one, mul_one]; field_simp [hy]; ring
    have hUt : HasDerivAt (fun r ↦ U 1 r) (2 * (1 / 12 : ℂ) * ((1 : ℂ)⁻¹ + F₁ (pivEta b 0 1 1) *
        ((4 * (b : ℂ) * (0 : ℂ) * (Real.sqrt 1 : ℂ) - (pivEta b 0 1 1 : ℂ)) /
          (2 * (1 : ℂ)))) * U 1 1) 1 := by
      have hr : HasDerivAt (fun r : ℝ ↦ r ^ (-(1 / 3 : ℝ))) (-(1 / 3 : ℝ)) 1 := by
        simpa only [Real.one_rpow, mul_one] using
          Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
      convert hasDerivAt_ofReal_comp hr using 1
      · funext r; simp only [U, Complex.ofReal_one, one_mul]
      · rw [hη1]; dsimp only [F₁, U]; simp only [Real.one_rpow, Complex.ofReal_one]; norm_num
    have htPow : HasDerivAt tPow (((-1 : ℂ) / 2) * tPow 1 / (1 : ℂ)) 1 := by
      have hsq : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ)) (1 / 2 : ℂ) 1 := by
        simpa only [Real.sqrt_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
          Complex.ofReal_ofNat, mul_one] using
          hasDerivAt_ofReal_comp (Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0))
      convert hsq.inv (by simp) using 1
      dsimp only [tPow]; simp only [Real.sqrt_one, Complex.ofReal_one]; norm_num
    exact pivSoliton_isAKNSSolutionAt hb (by norm_num) (by norm_num) (by norm_num)
      (by rw [hη1]; dsimp only [F₁]; norm_num) (by dsimp only [U]; norm_num)
      (Complex.exp_ne_zero _) (by dsimp only [tPow]; norm_num) hF₁ hF₂ hE hUx hUt htPow
  refine ⟨by simpa only [Complex.ofReal_one] using hrep 1 (by norm_num),
    by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hrep (-1) (by norm_num), ?_⟩
  intro hlit; rw [isAKNSSolutionAt_def] at hlit
  rcases hlit with ⟨pt, px, pxx, -, -, -, hpx_at, hpxx_at, hpt_at, -, -, -, hp_eq, -⟩
  let fx : ℝ → ℂ := fun y ↦ 2 / ((y : ℂ) + 1) - (2 / 3 : ℂ) * I * (y : ℂ)
  let ex : ℝ → ℂ := fun y ↦ Complex.exp (-(1 / 3 : ℂ) * (y : ℂ) ^ 2)
  let gx : ℝ → ℂ := fun y ↦ (1 / 144 : ℂ) * (fx y * ex y)
  have hfx_d : ∀ y : ℝ, 0 < y → HasDerivAt fx (-2 / ((y : ℂ) + 1) ^ 2 - (2 / 3 : ℂ) * I) y := by
    intro y hy; have hy1 : (y : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : y + 1 ≠ 0)
    convert ((((hasDerivAt_ofReal y).add_const 1).inv hy1).const_mul 2).sub
      ((hasDerivAt_ofReal y).const_mul ((2 / 3 : ℂ) * I)) using 1
    · funext z; simp only [fx, Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hy1]
  have hex_d : ∀ y : ℝ, HasDerivAt ex (-(2 / 3 : ℂ) * (y : ℂ) * ex y) y := fun y ↦ by
    convert (((hasDerivAt_ofReal y).pow 2).const_mul (-(1 / 3 : ℂ))).cexp using 1
    simp only [ex, Pi.pow_apply]; ring
  have hgx_eq : (fun y ↦ pivP (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U y 1) =ᶠ[nhds (1 : ℝ)] gx := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hy1 : (y : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : y + 1 ≠ 0)
    rw [pivP_def, pivEta_def, pivPhase_def]; dsimp only [F₁, F₂, ELit, tPow, U, gx, fx, ex]
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, Real.sqrt_one, div_one,
      Real.one_rpow, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, mul_one, inv_one]; field_simp [hy0, hy1]; ring
  have hpxx_val : pxx = (1 / 144 : ℂ) * (17 / 18 + 28 / 27 * I) * Complex.exp (-(1 / 3 : ℂ)) := by
    have hdx_eq : (fun y ↦ dx (pivP (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U) y 1) =ᶠ[nhds (1 : ℝ)]
        (fun y ↦ (1 / 144 : ℂ) * ((-2 / ((y : ℂ) + 1) ^ 2 - (2 / 3 : ℂ) * I -
          (2 / 3 : ℂ) * (y : ℂ) * fx y) * ex y)) := by
      filter_upwards [hgx_eq.eventually_nhds,
        eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy hypos
      rw [dx_def]
      exact ((show HasDerivAt gx _ y by
        convert ((hfx_d y hypos).mul (hex_d y)).const_mul (1 / 144 : ℂ) using 1; ring
        ).congr_of_eventuallyEq hy).deriv
    have h1 : HasDerivAt (fun y : ℝ ↦ -2 / ((y : ℂ) + 1) ^ 2 - (2 / 3 : ℂ) * I -
        (2 / 3 : ℂ) * (y : ℂ) * fx y) ((1 / 2 : ℂ) - (2 / 3 : ℂ) * (1 - (2 / 3 : ℂ) * I) -
          (2 / 3 : ℂ) * (-1 / 2 - (2 / 3 : ℂ) * I)) 1 := by
      convert ((((((hasDerivAt_ofReal 1).add_const 1).pow 2).inv (by norm_num)).const_mul
        (-2)).sub_const ((2 / 3 : ℂ) * I)).sub
        (((hasDerivAt_ofReal 1).const_mul (2 / 3 : ℂ)).mul (hfx_d 1 zero_lt_one)) using 1
      · funext z; simp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]
      · simp only [fx, Pi.pow_apply, Complex.ofReal_one]; ring
    rw [hpxx_at.unique (((h1.mul (hex_d 1)).const_mul (1 / 144 : ℂ)).congr_of_eventuallyEq hdx_eq)]
    simp only [fx, ex, Complex.ofReal_one]; ring
  let gt : ℝ → ℂ := fun r ↦ (1 / 144 : ℂ) * ((2 / (((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) + 1) -
    (2 / 3 : ℂ) * I / (r : ℂ)) * Complex.exp (-(1 / 3 : ℂ) / (r : ℂ)))
  have hgt_eq : (fun r ↦ pivP (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U 1 r) =ᶠ[nhds (1 : ℝ)] gt := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hsr : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
    have hsr_sq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
    have hr1 : ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < r ^ (1 / 3 : ℝ) + 1).ne'
    have hrn1 : ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < r ^ (-(1 / 3 : ℝ)) + 1).ne'
    have hprod : ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hr]; norm_num
    rw [pivP_def, pivEta_def, pivPhase_def]; dsimp only [F₁, F₂, ELit, tPow, U, gt]
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one,
      Complex.ofReal_div]
    rw [show -(1 / 3 : ℂ) * ((1 : ℂ) / (Real.sqrt r : ℂ)) ^ 2 = -(1 / 3 : ℂ) / (r : ℂ) by
      rw [← hsr_sq]; field_simp [hsr]]
    field_simp [hr0, hsr, hr1, hrn1]; rw [hsr_sq]; linear_combination 62208 * (r : ℂ) ^ 2 * hprod
  have hpt_val : pt = (1 / 144 : ℂ) * (1 / 6 + 4 / 9 * I) * Complex.exp (-(1 / 3 : ℂ)) := by
    have hr3 : HasDerivAt (fun r : ℝ ↦ ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)) (1 / 3 : ℂ) 1 := by
      simpa only [Real.one_rpow, mul_one, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using hasDerivAt_ofReal_comp
        (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)))
    have hb1 : HasDerivAt (fun r : ℝ ↦ 2 / (((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) + 1) -
        (2 / 3 : ℂ) * I / (r : ℂ)) (-(1 / 6 : ℂ) + (2 / 3 : ℂ) * I) 1 := by
      convert (((hr3.add_const 1).inv (by norm_num)).const_mul 2).sub
        (((hasDerivAt_ofReal 1).inv (by norm_num)).const_mul ((2 / 3 : ℂ) * I)) using 1
      · funext r; simp only [Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]
      · simp only [Real.one_rpow, Complex.ofReal_one]; ring
    have he1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(1 / 3 : ℂ) / (r : ℂ)))
        ((1 / 3 : ℂ) * Complex.exp (-(1 / 3 : ℂ))) 1 := by
      convert (((hasDerivAt_ofReal 1).inv (by norm_num)).const_mul (-(1 / 3 : ℂ))).cexp using 1
      · funext r; simp only [div_eq_mul_inv, Pi.inv_apply]
      · simp only [Pi.inv_apply, Complex.ofReal_one, inv_one]; ring
    rw [hpt_at.unique (((hb1.mul he1).const_mul (1 / 144 : ℂ)).congr_of_eventuallyEq hgt_eq)]
    simp only [Real.one_rpow, Complex.ofReal_one]; ring
  have hp11 : pivP (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U 1 1 =
      (1 / 144 : ℂ) * (1 - 2 / 3 * I) * Complex.exp (-(1 / 3 : ℂ)) :=
    hgx_eq.self_of_nhds.trans (by dsimp only [gx, fx, ex]; simp only [Complex.ofReal_one]; ring)
  have hq11 : pivQ (-1) 0 (1 / 12) 1 F₁ F₂ ELit tPow U 1 1 =
      (-36 : ℂ) * (1 + 2 / 3 * I) * (Complex.exp (-(1 / 3 : ℂ)))⁻¹ := by
    rw [pivQ_def, pivEta_def, pivPhase_def]; dsimp only [F₁, F₂, ELit, tPow, U]
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_one, div_one, Real.one_rpow,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      mul_one, inv_one, one_pow]; ring
  rw [hpt_val, hpxx_val, hp11, hq11] at hp_eq
  have hexp0 : Complex.exp (-(1 / 3 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hcancel : (1 / 144 : ℂ) * Complex.exp (-(1 / 3 : ℂ)) * (25 / 27 + (1 / 3 : ℂ) * I) = 0 := by
    rw [← hp_eq]; field_simp [hexp0]; ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring
  have hre := congrArg Complex.re
    ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero (by norm_num) hexp0))
  simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.I_re, Complex.I_im,
    Complex.zero_re] at hre; norm_num at hre

end Papers.arxiv_2602_04498
end
