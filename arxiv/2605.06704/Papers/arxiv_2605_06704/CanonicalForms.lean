module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.JetCoframe

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial-Derivative Calculus on `J²` and Canonical Forms `L_{5;1}` and `L_{4;1}`

This module provides the partial-derivative and total-derivative calculus rules on `Jet2` (`ℝ⁴`)
and evaluates the complete hierarchy of Cartan relative invariants $I_1, \dots, I_{15}$, $J_3$,
$K$, and $Q$ on the two canonical linear third-order ODE families of Table 1 in Abuloha,
Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`):

1. **Five-symmetry canonical form $L_{5;1}$**: $\bar{u}''' = s\bar{u}' + \bar{u}$ ($s$ constant),
   for which $I_3 = -1 \neq 0$, $J_3 = -1$, $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$, $K = s$
   (hence $K_x = K_u = K_p = K_q = 0$), and the infinitesimal Lie symmetry generators
   $\partial_x, u\partial_u, f_1(x)\partial_u, f_2(x)\partial_u, f_3(x)\partial_u$ preserve the
   equation.
2. **Four-symmetry canonical form $L_{4;1}$**: $\bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$
   ($\bar{a}(\bar{x}) \neq 0$), for which $I_3 = -\bar{a}(\bar{x})^3 \neq 0$,
   $J_3 = -\bar{a}(\bar{x})$, $I_6 = I_8 = I_{10} = I_{11} = I_{12} = I_{13} = I_{14} = I_{15} = 0$,
   $K = (2\bar{a}\bar{a}'' - 3\bar{a}'^2)/\bar{a}^4$, $\hat{D}_x K = -\bar{a}(\bar{x}) K'(\bar{x})$,
   and the corrected infinitesimal Lie symmetry generators
   $u\partial_u, f_1(x)\partial_u, f_2(x)\partial_u, f_3(x)\partial_u$ ($f_i''' = a(x)^3 f_i$; see
   Formalization notes below) preserve the equation.

## Main declarations

- `Papers.arxiv_2605_06704.jet2Partial_const`, `Papers.arxiv_2605_06704.jet2Partial_add`,
  `Papers.arxiv_2605_06704.jet2Partial_mul`,
  `Papers.arxiv_2605_06704.jet2Partial_of_depends_x`,
  `Papers.arxiv_2605_06704.totalDeriv_congr_nhds`
- `Papers.arxiv_2605_06704.invI3_canonicalL51`, `Papers.arxiv_2605_06704.invK_canonicalL51`,
  `Papers.arxiv_2605_06704.vanishing_invariants_canonicalL51`
- `Papers.arxiv_2605_06704.invI3_canonicalL41`, `Papers.arxiv_2605_06704.invK_canonicalL41`,
  `Papers.arxiv_2605_06704.totalDeriv_invK_canonicalL41`,
  `Papers.arxiv_2605_06704.vanishing_invariants_canonicalL41`
- `Papers.arxiv_2605_06704.IsPointSymmGenerator`,
  `Papers.arxiv_2605_06704.table1_symmetries_L51`,
  `Papers.arxiv_2605_06704.table1_symmetries_L41`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Table 1 (`L_{4;1}`, `L_{5;1}`), equations `(2.46)`, `(3.1)`–`(3.2)`, `(4.15)`, `(4.19)`.

## Formalization notes

- In Table 1 (line 65–66), row $L_{4;1}$ ($u''' = a^3(x) u$) lists $X_1 = \partial_u$ among the four
  point symmetry generators and states $f_i''' + a(x) f_i' = 0$ ($i = 1, 2$) for the remaining
  generators $f_i(x)\partial_u$. When $a(x) \neq 0$, $\partial_u$ is not a symmetry of
  $u''' = a(x)^3 u$, and the four generators are $u\partial_u$ together with three independent
  solutions $f_i(x)\partial_u$ of $f_i''' - a(x)^3 f_i = 0$ (`table1_symmetries_L41`,
  `table1_L41_partialU_not_symmetry`, `table1_L41_aux_ode_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Topology
open scoped ContDiff Topology

/-! ### 1. Partial-derivative calculus on `Jet2` -/

/-- Directional line path `t ↦ Function.update z i (z i + t)` used in `jet2Partial`. -/
def jet2Line (z : Jet2) (i : Fin 4) (t : ℝ) : Jet2 :=
  Function.update z i (z i + t)

@[simp]
theorem jet2Line_zero (z : Jet2) (i : Fin 4) : jet2Line z i 0 = z := by
  simp [jet2Line]

@[simp]
theorem jet2Line_apply_self (z : Jet2) (i : Fin 4) (t : ℝ) :
    jet2Line z i t i = z i + t := by
  simp [jet2Line]

@[simp]
theorem jet2Line_apply_of_ne (z : Jet2) {i j : Fin 4} (hij : j ≠ i) (t : ℝ) :
    jet2Line z i t j = z j := by
  simp [jet2Line, hij]

theorem continuousAt_jet2Line (z : Jet2) (i : Fin 4) :
    ContinuousAt (jet2Line z i) 0 := by
  have hc : Continuous (fun t : ℝ ↦ Function.update z i (z i + t)) :=
    continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; exact continuous_const.add continuous_id
      · simp only [Function.update_of_ne hji]; exact continuous_const
  exact hc.continuousAt

/-- Differentiability of `g` along the `i`-th coordinate line at `z`. -/
def Jet2PartialDiffAt (i : Fin 4) (g : Jet2 → ℝ) (z : Jet2) : Prop :=
  DifferentiableAt ℝ (fun t : ℝ ↦ g (jet2Line z i t)) 0

theorem jet2Partial_eq_deriv (i : Fin 4) (g : Jet2 → ℝ) (z : Jet2) :
    jet2Partial i g z = deriv (fun t : ℝ ↦ g (jet2Line z i t)) 0 := rfl

@[simp]
theorem jet2Partial_const (i : Fin 4) (c : ℝ) (z : Jet2) :
    jet2Partial i (fun _ ↦ c) z = 0 := by
  simp [jet2Partial_def]

@[simp]
theorem jet2Partial_zero (i : Fin 4) (z : Jet2) :
    jet2Partial i (0 : Jet2 → ℝ) z = 0 :=
  jet2Partial_const i 0 z

@[simp] theorem partialX_const (c : ℝ) (z : Jet2) : partialX (fun _ ↦ c) z = 0 :=
  jet2Partial_const 0 c z
@[simp] theorem partialU_const (c : ℝ) (z : Jet2) : partialU (fun _ ↦ c) z = 0 :=
  jet2Partial_const 1 c z
@[simp] theorem partialP_const (c : ℝ) (z : Jet2) : partialP (fun _ ↦ c) z = 0 :=
  jet2Partial_const 2 c z
@[simp] theorem partialQ_const (c : ℝ) (z : Jet2) : partialQ (fun _ ↦ c) z = 0 :=
  jet2Partial_const 3 c z

@[simp] theorem partialX_zero (z : Jet2) : partialX (0 : Jet2 → ℝ) z = 0 := jet2Partial_zero 0 z
@[simp] theorem partialU_zero (z : Jet2) : partialU (0 : Jet2 → ℝ) z = 0 := jet2Partial_zero 1 z
@[simp] theorem partialP_zero (z : Jet2) : partialP (0 : Jet2 → ℝ) z = 0 := jet2Partial_zero 2 z
@[simp] theorem partialQ_zero (z : Jet2) : partialQ (0 : Jet2 → ℝ) z = 0 := jet2Partial_zero 3 z

theorem jet2Partial_congr {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h : ∀ t : ℝ, g₁ (jet2Line z i t) = g₂ (jet2Line z i t)) :
    jet2Partial i g₁ z = jet2Partial i g₂ z := by
  simp only [jet2Partial_eq_deriv]
  congr 1
  exact funext h

theorem jet2Partial_congr_nhds {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h : (fun t ↦ g₁ (jet2Line z i t)) =ᶠ[𝓝 0] (fun t ↦ g₂ (jet2Line z i t))) :
    jet2Partial i g₁ z = jet2Partial i g₂ z :=
  h.deriv_eq

theorem jet2Partial_congr_nhds_jet {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    jet2Partial i g₁ z = jet2Partial i g₂ z := by
  refine jet2Partial_congr_nhds ?_
  have ht : Tendsto (jet2Line z i) (𝓝 0) (𝓝 z) := by
    simpa only [jet2Line_zero] using (continuousAt_jet2Line z i).tendsto
  exact ht.eventually h

theorem totalDeriv_congr_nhds {f g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    totalDeriv f g₁ z = totalDeriv f g₂ z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_congr_nhds_jet (i := 0) h,
    jet2Partial_congr_nhds_jet (i := 1) h,
    jet2Partial_congr_nhds_jet (i := 2) h,
    jet2Partial_congr_nhds_jet (i := 3) h]

theorem jet2Partial_add {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) :
    jet2Partial i (fun y ↦ g₁ y + g₂ y) z = jet2Partial i g₁ z + jet2Partial i g₂ z :=
  deriv_add h₁ h₂

theorem jet2Partial_sub {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) :
    jet2Partial i (fun y ↦ g₁ y - g₂ y) z = jet2Partial i g₁ z - jet2Partial i g₂ z :=
  deriv_sub h₁ h₂

theorem jet2Partial_neg (i : Fin 4) (g : Jet2 → ℝ) (z : Jet2) :
    jet2Partial i (fun y ↦ -g y) z = -jet2Partial i g z := by
  simp [jet2Partial_eq_deriv]

theorem jet2Partial_const_mul (i : Fin 4) (c : ℝ) (g : Jet2 → ℝ) (z : Jet2) :
    jet2Partial i (fun y ↦ c * g y) z = c * jet2Partial i g z := by
  simp [jet2Partial_eq_deriv]

theorem jet2Partial_mul {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) :
    jet2Partial i (fun y ↦ g₁ y * g₂ y) z =
      jet2Partial i g₁ z * g₂ z + g₁ z * jet2Partial i g₂ z := by
  have h : deriv ((fun t ↦ g₁ (jet2Line z i t)) * (fun t ↦ g₂ (jet2Line z i t))) 0 =
      deriv (fun t ↦ g₁ (jet2Line z i t)) 0 * g₂ z +
        g₁ z * deriv (fun t ↦ g₂ (jet2Line z i t)) 0 := by
    simpa only [jet2Line_zero] using deriv_mul h₁ h₂
  exact h

@[simp]
theorem jet2Partial_coord_self (i : Fin 4) (z : Jet2) :
    jet2Partial i (fun y ↦ y i) z = 1 := by
  have h : (fun t : ℝ ↦ jet2Line z i t i) = fun t ↦ z i + t := by
    funext t; simp
  rw [jet2Partial_eq_deriv, h]
  simp

@[simp]
theorem jet2Partial_coord_of_ne {i j : Fin 4} (hij : j ≠ i) (z : Jet2) :
    jet2Partial i (fun y ↦ y j) z = 0 := by
  have h : (fun t : ℝ ↦ jet2Line z i t j) = fun _ ↦ z j := by
    funext t; simp [hij]
  rw [jet2Partial_eq_deriv, h]
  simp

theorem jet2Partial_of_depends_x {i : Fin 4} (hi : i ≠ 0) (φ : ℝ → ℝ) (z : Jet2) :
    jet2Partial i (fun y ↦ φ (xCoord y)) z = 0 := by
  have h : (fun t : ℝ ↦ φ (xCoord (jet2Line z i t))) = fun _ ↦ φ (xCoord z) := by
    funext t
    simp [xCoord_def, hi.symm]
  rw [jet2Partial_eq_deriv, h]
  simp

theorem partialX_of_depends_x {φ : ℝ → ℝ} {z : Jet2} (hφ : DifferentiableAt ℝ φ (xCoord z)) :
    partialX (fun y ↦ φ (xCoord y)) z = deriv φ (xCoord z) := by
  have h : (fun t : ℝ ↦ φ (xCoord (jet2Line z 0 t))) = fun t ↦ φ (xCoord z + t) := by
    funext t; simp [xCoord_def]
  rw [partialX_def, jet2Partial_eq_deriv, h]
  have hd : HasDerivAt (fun t : ℝ ↦ φ (xCoord z + t)) (deriv φ (xCoord z) * 1) 0 := by
    have hφ0 : HasDerivAt φ (deriv φ (xCoord z)) (xCoord z + 0) := by
      simpa only [add_zero] using hφ.hasDerivAt
    exact HasDerivAt.comp (0 : ℝ) hφ0 ((hasDerivAt_id (0 : ℝ)).const_add (xCoord z))
  simpa using hd.deriv

theorem totalDeriv_of_depends_x {φ : ℝ → ℝ} (f : Jet2 → ℝ) {z : Jet2}
    (hφ : DifferentiableAt ℝ φ (xCoord z)) :
    totalDeriv f (fun y ↦ φ (xCoord y)) z = deriv φ (xCoord z) := by
  rw [totalDeriv_def, partialX_of_depends_x hφ]
  have hu : partialU (fun y ↦ φ (xCoord y)) z = 0 :=
    jet2Partial_of_depends_x (by decide) φ z
  have hp : partialP (fun y ↦ φ (xCoord y)) z = 0 :=
    jet2Partial_of_depends_x (by decide) φ z
  have hq : partialQ (fun y ↦ φ (xCoord y)) z = 0 :=
    jet2Partial_of_depends_x (by decide) φ z
  rw [hu, hp, hq]
  ring

@[simp]
theorem totalDeriv_const (f : Jet2 → ℝ) (c : ℝ) (z : Jet2) :
    totalDeriv f (fun _ ↦ c) z = 0 := by
  simp [totalDeriv_def]

@[simp]
theorem totalDeriv_zero (f : Jet2 → ℝ) (z : Jet2) :
    totalDeriv f (0 : Jet2 → ℝ) z = 0 :=
  totalDeriv_const f 0 z

/-! ### 2. Exact invariants of the five-symmetry canonical form `L_{5;1}` -/

@[simp]
theorem partialX_canonicalL51 (s : ℝ) (z : Jet2) :
    partialX (canonicalL51 s) z = 0 := by
  have h : (fun t : ℝ ↦ canonicalL51 s (jet2Line z 0 t)) = fun _ ↦ canonicalL51 s z := by
    funext t; simp [canonicalL51_def, pCoord_def, uCoord_def]
  rw [partialX_def, jet2Partial_eq_deriv, h]; simp

@[simp]
theorem partialU_canonicalL51 (s : ℝ) (z : Jet2) :
    partialU (canonicalL51 s) z = 1 := by
  have h : (fun t : ℝ ↦ canonicalL51 s (jet2Line z 1 t)) =
      fun t ↦ s * pCoord z + (uCoord z + t) := by
    funext t; simp [canonicalL51_def, pCoord_def, uCoord_def]
  rw [partialU_def, jet2Partial_eq_deriv, h]
  have hd : HasDerivAt (fun t : ℝ ↦ s * pCoord z + (uCoord z + t)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (uCoord z)).const_add (s * pCoord z)
  exact hd.deriv

@[simp]
theorem partialP_canonicalL51 (s : ℝ) (z : Jet2) :
    partialP (canonicalL51 s) z = s := by
  have h : (fun t : ℝ ↦ canonicalL51 s (jet2Line z 2 t)) =
      fun t ↦ s * (pCoord z + t) + uCoord z := by
    funext t; simp [canonicalL51_def, pCoord_def, uCoord_def]
  rw [partialP_def, jet2Partial_eq_deriv, h]
  have hd : HasDerivAt (fun t : ℝ ↦ s * (pCoord z + t) + uCoord z) s 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (pCoord z)).const_mul s).add_const (uCoord z)
  exact hd.deriv

@[simp]
theorem partialQ_canonicalL51 (s : ℝ) (z : Jet2) :
    partialQ (canonicalL51 s) z = 0 := by
  have h : (fun t : ℝ ↦ canonicalL51 s (jet2Line z 3 t)) = fun _ ↦ canonicalL51 s z := by
    funext t; simp [canonicalL51_def, pCoord_def, uCoord_def]
  rw [partialQ_def, jet2Partial_eq_deriv, h]; simp

@[simp] theorem invI1_canonicalL51 (s : ℝ) (z : Jet2) : invI1 (canonicalL51 s) z = 0 := by
  simp [invI1_def]

@[simp] theorem invI2_canonicalL51 (s : ℝ) (z : Jet2) : invI2 (canonicalL51 s) z = -s := by
  have h1 : invI1 (canonicalL51 s) = 0 := funext (invI1_canonicalL51 s)
  simp [invI2_def, h1]

@[simp] theorem invI3_canonicalL51 (s : ℝ) (z : Jet2) : invI3 (canonicalL51 s) z = -1 := by
  have h2 : invI2 (canonicalL51 s) = fun _ ↦ -s := funext (invI2_canonicalL51 s)
  simp [invI3_def, h2]

@[simp] theorem invJ3_canonicalL51 (s : ℝ) (z : Jet2) : invJ3 (canonicalL51 s) z = -1 := by
  have h1 : (-1 : ℝ) = -((1 : ℝ) ^ 3) := by norm_num
  rw [invJ3_def, invI3_canonicalL51]
  conv_lhs => rw [h1]
  rw [realCbrt_neg, realCbrt_pow_three_left]

@[simp] theorem invI4_canonicalL51 (s : ℝ) (z : Jet2) : invI4 (canonicalL51 s) z = 0 := by
  have h : invJ3 (canonicalL51 s) = fun _ ↦ -1 := funext (invJ3_canonicalL51 s)
  simp [invI4_def, h]

@[simp] theorem invI5_canonicalL51 (s : ℝ) (z : Jet2) : invI5 (canonicalL51 s) z = 0 := by
  have hj : invJ3 (canonicalL51 s) = fun _ ↦ -1 := funext (invJ3_canonicalL51 s)
  simp [invI5_def, hj]

@[simp] theorem invI6_canonicalL51 (s : ℝ) (z : Jet2) : invI6 (canonicalL51 s) z = 0 := by
  have h1 : invI1 (canonicalL51 s) = 0 := funext (invI1_canonicalL51 s)
  have hj : invJ3 (canonicalL51 s) = fun _ ↦ -1 := funext (invJ3_canonicalL51 s)
  simp [invI6_def, h1, hj]

@[simp] theorem invI7_canonicalL51 (s : ℝ) (z : Jet2) : invI7 (canonicalL51 s) z = 0 := by
  have h5 : invI5 (canonicalL51 s) = 0 := funext (invI5_canonicalL51 s)
  simp [invI7_def, h5]

@[simp] theorem invI8_canonicalL51 (s : ℝ) (z : Jet2) : invI8 (canonicalL51 s) z = 0 := by
  have h4 : invI4 (canonicalL51 s) = 0 := funext (invI4_canonicalL51 s)
  simp [invI8_def, h4]

@[simp] theorem invI9_canonicalL51 (s : ℝ) (z : Jet2) : invI9 (canonicalL51 s) z = s := by
  have h5 : invI5 (canonicalL51 s) = 0 := funext (invI5_canonicalL51 s)
  simp [invI9_def, h5]

@[simp] theorem invI10_canonicalL51 (s : ℝ) (z : Jet2) : invI10 (canonicalL51 s) z = 0 := by
  have h7 : invI7 (canonicalL51 s) = 0 := funext (invI7_canonicalL51 s)
  simp [invI10_def, h7]

@[simp] theorem invI11_canonicalL51 (s : ℝ) (z : Jet2) : invI11 (canonicalL51 s) z = 0 := by
  have hj : invJ3 (canonicalL51 s) = fun _ ↦ -1 := funext (invJ3_canonicalL51 s)
  have h7 : invI7 (canonicalL51 s) = 0 := funext (invI7_canonicalL51 s)
  simp [invI11_def, hj, h7]

@[simp] theorem invI12_canonicalL51 (s : ℝ) (z : Jet2) : invI12 (canonicalL51 s) z = 0 := by
  have h2 : invI2 (canonicalL51 s) = fun _ ↦ -s := funext (invI2_canonicalL51 s)
  have h4 : invI4 (canonicalL51 s) = 0 := funext (invI4_canonicalL51 s)
  have h5 : invI5 (canonicalL51 s) = 0 := funext (invI5_canonicalL51 s)
  simp [invI12_def, h2, h4, h5]

@[simp] theorem invK_canonicalL51 (s : ℝ) (z : Jet2) : invK (canonicalL51 s) z = s := by
  simp [invK_def]

@[simp] theorem invQ_canonicalL51 (s : ℝ) (z : Jet2) : invQ (canonicalL51 s) z = 0 := by
  have hj : invJ3 (canonicalL51 s) = fun _ ↦ -1 := funext (invJ3_canonicalL51 s)
  have h5 : invI5 (canonicalL51 s) = 0 := funext (invI5_canonicalL51 s)
  simp [invQ_def, hj, h5]

/-- Summary of all Cartan invariant conditions of Theorem 3.1 for the canonical form
$L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$. -/
theorem vanishing_invariants_canonicalL51 (s : ℝ) (z : Jet2) :
    invI3 (canonicalL51 s) z ≠ 0 ∧
    invI6 (canonicalL51 s) z = 0 ∧
    invI8 (canonicalL51 s) z = 0 ∧
    invI10 (canonicalL51 s) z = 0 ∧
    invI11 (canonicalL51 s) z = 0 ∧
    invI12 (canonicalL51 s) z = 0 ∧
    partialX (invK (canonicalL51 s)) z = 0 ∧
    partialU (invK (canonicalL51 s)) z = 0 ∧
    partialP (invK (canonicalL51 s)) z = 0 ∧
    partialQ (invK (canonicalL51 s)) z = 0 ∧
    invK (canonicalL51 s) z = s := by
  have hk : invK (canonicalL51 s) = fun _ ↦ s := funext (invK_canonicalL51 s)
  simp [hk]

/-! ### 3. Exact invariants of the four-symmetry canonical form `L_{4;1}` -/

theorem partialX_canonicalL41 {a : ℝ → ℝ} {z : Jet2} (ha : DifferentiableAt ℝ a (xCoord z)) :
    partialX (canonicalL41 a) z = 3 * a (xCoord z) ^ 2 * deriv a (xCoord z) * uCoord z := by
  have h : (fun t : ℝ ↦ canonicalL41 a (jet2Line z 0 t)) =
      fun t ↦ a (xCoord z + t) ^ 3 * uCoord z := by
    funext t; simp [canonicalL41_def, xCoord_def, uCoord_def]
  rw [partialX_def, jet2Partial_eq_deriv, h]
  have hd1 : HasDerivAt (fun t : ℝ ↦ a (xCoord z + t)) (deriv a (xCoord z)) 0 := by
    have ha0 : HasDerivAt a (deriv a (xCoord z)) (xCoord z + 0) := by
      simpa only [add_zero] using ha.hasDerivAt
    exact (HasDerivAt.comp (0 : ℝ) ha0 ((hasDerivAt_id (0 : ℝ)).const_add (xCoord z))).congr_deriv
      (mul_one _)
  have hd2 : HasDerivAt (fun t : ℝ ↦ a (xCoord z + t) ^ 3 * uCoord z)
      ((3 * a (xCoord z) ^ 2 * deriv a (xCoord z)) * uCoord z) 0 := by
    simpa [mul_comm] using (hd1.fun_pow 3).mul_const (uCoord z)
  simpa [mul_assoc] using hd2.deriv

@[simp]
theorem partialU_canonicalL41 (a : ℝ → ℝ) (z : Jet2) :
    partialU (canonicalL41 a) z = a (xCoord z) ^ 3 := by
  have h : (fun t : ℝ ↦ canonicalL41 a (jet2Line z 1 t)) =
      fun t ↦ a (xCoord z) ^ 3 * (uCoord z + t) := by
    funext t; simp [canonicalL41_def, xCoord_def, uCoord_def]
  rw [partialU_def, jet2Partial_eq_deriv, h]
  have hd : HasDerivAt (fun t : ℝ ↦ a (xCoord z) ^ 3 * (uCoord z + t)) (a (xCoord z) ^ 3) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (uCoord z)).const_mul (a (xCoord z) ^ 3)
  exact hd.deriv

@[simp]
theorem partialP_canonicalL41 (a : ℝ → ℝ) (z : Jet2) :
    partialP (canonicalL41 a) z = 0 := by
  have h : (fun t : ℝ ↦ canonicalL41 a (jet2Line z 2 t)) = fun _ ↦ canonicalL41 a z := by
    funext t; simp [canonicalL41_def, xCoord_def, uCoord_def]
  rw [partialP_def, jet2Partial_eq_deriv, h]; simp

@[simp]
theorem partialQ_canonicalL41 (a : ℝ → ℝ) (z : Jet2) :
    partialQ (canonicalL41 a) z = 0 := by
  have h : (fun t : ℝ ↦ canonicalL41 a (jet2Line z 3 t)) = fun _ ↦ canonicalL41 a z := by
    funext t; simp [canonicalL41_def, xCoord_def, uCoord_def]
  rw [partialQ_def, jet2Partial_eq_deriv, h]; simp

@[simp] theorem invI1_canonicalL41 (a : ℝ → ℝ) (z : Jet2) : invI1 (canonicalL41 a) z = 0 := by
  simp [invI1_def]

@[simp] theorem invI2_canonicalL41 (a : ℝ → ℝ) (z : Jet2) : invI2 (canonicalL41 a) z = 0 := by
  have h1 : invI1 (canonicalL41 a) = 0 := funext (invI1_canonicalL41 a)
  simp [invI2_def, h1]

@[simp] theorem invI3_canonicalL41 (a : ℝ → ℝ) (z : Jet2) :
    invI3 (canonicalL41 a) z = -(a (xCoord z) ^ 3) := by
  have h2 : invI2 (canonicalL41 a) = 0 := funext (invI2_canonicalL41 a)
  simp [invI3_def, h2]

@[simp] theorem invJ3_canonicalL41 (a : ℝ → ℝ) (z : Jet2) :
    invJ3 (canonicalL41 a) z = -a (xCoord z) := by
  rw [invJ3_def, invI3_canonicalL41, show -(a (xCoord z) ^ 3) = (-a (xCoord z)) ^ 3 by ring,
    realCbrt_pow_three_left]

@[simp] theorem invI4_canonicalL41 (a : ℝ → ℝ) (z : Jet2) :
    invI4 (canonicalL41 a) z = 0 := by
  have hj : invJ3 (canonicalL41 a) = fun y ↦ -a (xCoord y) := funext (invJ3_canonicalL41 a)
  rw [invI4_def, hj]
  exact jet2Partial_of_depends_x (by decide) (fun x ↦ -a x) z

theorem invI5_canonicalL41 {a : ℝ → ℝ} {z : Jet2} (ha : DifferentiableAt ℝ a (xCoord z))
    (hane : a (xCoord z) ≠ 0) :
    invI5 (canonicalL41 a) z = -deriv a (xCoord z) / a (xCoord z) ^ 2 := by
  have h1 : invI1 (canonicalL41 a) z = 0 := invI1_canonicalL41 a z
  have hj : invJ3 (canonicalL41 a) = fun y ↦ -a (xCoord y) := funext (invJ3_canonicalL41 a)
  have hdj : totalDeriv (canonicalL41 a) (invJ3 (canonicalL41 a)) z = -deriv a (xCoord z) := by
    rw [hj, totalDeriv_of_depends_x (canonicalL41 a) ha.fun_neg]
    simp
  rw [invI5_def, h1, hdj, invJ3_canonicalL41]
  field_simp
  ring

theorem invK_canonicalL41 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {z : Jet2} (hane : a (xCoord z) ≠ 0) :
    invK (canonicalL41 a) z =
      (2 * a (xCoord z) * deriv (deriv a) (xCoord z) - 3 * deriv a (xCoord z) ^ 2) /
        a (xCoord z) ^ 4 := by
  have hdiff1 : ∀ x : ℝ, DifferentiableAt ℝ a x :=
    fun x ↦ (ha.differentiable (by decide)).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (deriv a) (xCoord z) :=
    (((contDiff_infty_iff_deriv.mp ha).2).differentiable (by decide)).differentiableAt
  have hne_nhds : ∀ᶠ x in 𝓝 (xCoord z), a x ≠ 0 :=
    (hdiff1 (xCoord z)).continuousAt.eventually_ne hane
  have hx_cont : ContinuousAt xCoord z := (continuous_apply 0).continuousAt
  have hi5_ev : invI5 (canonicalL41 a) =ᶠ[𝓝 z]
      fun y ↦ -deriv a (xCoord y) / a (xCoord y) ^ 2 := by
    filter_upwards [hx_cont.preimage_mem_nhds hne_nhds] with y hy
    exact invI5_canonicalL41 (hdiff1 (xCoord y)) hy
  have htd5 : totalDeriv (canonicalL41 a) (invI5 (canonicalL41 a)) z =
      deriv (fun x ↦ -deriv a x / a x ^ 2) (xCoord z) := by
    rw [totalDeriv_congr_nhds hi5_ev]
    exact totalDeriv_of_depends_x (canonicalL41 a)
      (hdiff2.neg.fun_div ((hdiff1 (xCoord z)).fun_pow 2) (pow_ne_zero 2 hane))
  have hderiv_quot : deriv (fun x ↦ -deriv a x / a x ^ 2) (xCoord z) =
      (-deriv (deriv a) (xCoord z) * a (xCoord z) + 2 * deriv a (xCoord z) ^ 2) /
        a (xCoord z) ^ 3 := by
    have hd1 : HasDerivAt (fun x ↦ -deriv a x) (-deriv (deriv a) (xCoord z)) (xCoord z) :=
      hdiff2.hasDerivAt.neg
    have hd2 : HasDerivAt (fun x ↦ a x ^ 2) (2 * a (xCoord z) * deriv a (xCoord z)) (xCoord z) := by
      simpa [mul_comm] using (hdiff1 (xCoord z)).hasDerivAt.fun_pow 2
    rw [(hd1.fun_div hd2 (pow_ne_zero 2 hane)).deriv]
    field_simp
    ring
  rw [invK_def, invI9_def, htd5, hderiv_quot, invI2_canonicalL41, invJ3_canonicalL41,
    invI5_canonicalL41 (hdiff1 (xCoord z)) hane]
  field_simp
  ring

theorem vanishing_invariants_canonicalL41 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {z : Jet2}
    (hane : a (xCoord z) ≠ 0) :
    invI3 (canonicalL41 a) z ≠ 0 ∧
    invI6 (canonicalL41 a) z = 0 ∧
    invI8 (canonicalL41 a) z = 0 ∧
    invI10 (canonicalL41 a) z = 0 ∧
    invI11 (canonicalL41 a) z = 0 ∧
    invI12 (canonicalL41 a) z = 0 ∧
    invI13 (canonicalL41 a) z = 0 ∧
    invI14 (canonicalL41 a) z = 0 ∧
    invI15 (canonicalL41 a) z = 0 := by
  have hdiff1 : ∀ x : ℝ, DifferentiableAt ℝ a x :=
    fun x ↦ (ha.differentiable (by decide)).differentiableAt
  have hne_nhds : ∀ᶠ x in 𝓝 (xCoord z), a x ≠ 0 :=
    (hdiff1 (xCoord z)).continuousAt.eventually_ne hane
  have hx_cont : ContinuousAt xCoord z := (continuous_apply 0).continuousAt
  have hz_nhds : ∀ᶠ y in 𝓝 z, a (xCoord y) ≠ 0 := hx_cont.preimage_mem_nhds hne_nhds
  have hi5_ev : invI5 (canonicalL41 a) =ᶠ[𝓝 z]
      fun y ↦ -deriv a (xCoord y) / a (xCoord y) ^ 2 := by
    filter_upwards [hz_nhds] with y hy
    exact invI5_canonicalL41 (hdiff1 (xCoord y)) hy
  have hi7_ev : invI7 (canonicalL41 a) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hz_nhds] with y hy
    have hx_y : ContinuousAt xCoord y := (continuous_apply 0).continuousAt
    have hi5_y : invI5 (canonicalL41 a) =ᶠ[𝓝 y]
        fun w ↦ -deriv a (xCoord w) / a (xCoord w) ^ 2 := by
      filter_upwards [hx_y.preimage_mem_nhds
        ((hdiff1 (xCoord y)).continuousAt.eventually_ne hy)] with w hw
      exact invI5_canonicalL41 (hdiff1 (xCoord w)) hw
    rw [invI7_def, partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hi5_y,
      jet2Partial_of_depends_x (by decide) (fun x ↦ -deriv a x / a x ^ 2) y]
    simp
  have hi7_z : invI7 (canonicalL41 a) z = 0 := hi7_ev.self_of_nhds
  have htd7 : totalDeriv (canonicalL41 a) (invI7 (canonicalL41 a)) z = 0 := by
    rw [totalDeriv_congr_nhds hi7_ev, totalDeriv_zero]
  have hpp7 : partialP (invI7 (canonicalL41 a)) z = 0 := by
    rw [partialP_def, jet2Partial_congr_nhds_jet (i := 2) hi7_ev, jet2Partial_zero]
  let κ : ℝ → ℝ := fun x ↦ (2 * a x * deriv (deriv a) x - 3 * deriv a x ^ 2) / a x ^ 4
  have hk_ev : invK (canonicalL41 a) =ᶠ[𝓝 z] fun y ↦ κ (xCoord y) := by
    filter_upwards [hz_nhds] with y hy
    exact invK_canonicalL41 ha hy
  have hpk_u : partialU (invK (canonicalL41 a)) z = 0 := by
    rw [partialU_def, jet2Partial_congr_nhds_jet (i := 1) hk_ev]
    exact jet2Partial_of_depends_x (by decide) κ z
  have hpk_p : partialP (invK (canonicalL41 a)) z = 0 := by
    rw [partialP_def, jet2Partial_congr_nhds_jet (i := 2) hk_ev]
    exact jet2Partial_of_depends_x (by decide) κ z
  have hpk_q : partialQ (invK (canonicalL41 a)) z = 0 := by
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hk_ev]
    exact jet2Partial_of_depends_x (by decide) κ z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [invI3_canonicalL41]
    exact neg_ne_zero.mpr (pow_ne_zero 3 hane)
  · have h1 : invI1 (canonicalL41 a) = 0 := funext (invI1_canonicalL41 a)
    have hj : invJ3 (canonicalL41 a) = fun y ↦ -a (xCoord y) := funext (invJ3_canonicalL41 a)
    have hpj : partialP (invJ3 (canonicalL41 a)) z = 0 := by
      rw [partialP_def, hj]; exact jet2Partial_of_depends_x (by decide) (fun x ↦ -a x) z
    rw [invI6_def, invI4_canonicalL41, h1, partialQ_zero, hpj]
    ring
  · have h4 : invI4 (canonicalL41 a) = 0 := funext (invI4_canonicalL41 a)
    simp [invI8_def, h4]
  · have h4 : invI4 (canonicalL41 a) = 0 := funext (invI4_canonicalL41 a)
    rw [invI10_def, h4, hpp7, htd7]
    simp
  · have hj : invJ3 (canonicalL41 a) = fun y ↦ -a (xCoord y) := funext (invJ3_canonicalL41 a)
    have huj : partialU (invJ3 (canonicalL41 a)) z = 0 := by
      rw [partialU_def, hj]; exact jet2Partial_of_depends_x (by decide) (fun x ↦ -a x) z
    rw [invI11_def, huj, htd7]
    ring
  · have h1 : invI1 (canonicalL41 a) = 0 := funext (invI1_canonicalL41 a)
    have h2 : invI2 (canonicalL41 a) = 0 := funext (invI2_canonicalL41 a)
    have h4 : invI4 (canonicalL41 a) = 0 := funext (invI4_canonicalL41 a)
    have hpu5 : partialU (invI5 (canonicalL41 a)) z = 0 := by
      rw [partialU_def, jet2Partial_congr_nhds_jet (i := 1) hi5_ev]
      exact jet2Partial_of_depends_x (by decide) (fun x ↦ -deriv a x / a x ^ 2) z
    rw [invI12_def, h1, h2, h4, hi7_z, hpu5]
    simp
  · rw [invI13_def, invI4_canonicalL41, hi7_z, hpk_u, hpk_p]
    ring
  · exact hpk_q
  · rw [invI15_def, invI4_canonicalL41, hpk_p]
    ring

theorem totalDeriv_invK_canonicalL41 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {z : Jet2}
    (hane : a (xCoord z) ≠ 0) :
    totalDeriv (canonicalL41 a) (invK (canonicalL41 a)) z =
      deriv (fun x ↦ (2 * a x * deriv (deriv a) x - 3 * deriv a x ^ 2) / a x ^ 4) (xCoord z) := by
  have hdiff1 : ∀ x : ℝ, DifferentiableAt ℝ a x :=
    fun x ↦ (ha.differentiable (by decide)).differentiableAt
  have hne_nhds : ∀ᶠ x in 𝓝 (xCoord z), a x ≠ 0 :=
    (hdiff1 (xCoord z)).continuousAt.eventually_ne hane
  have hx_cont : ContinuousAt xCoord z := (continuous_apply 0).continuousAt
  have hk_ev : invK (canonicalL41 a) =ᶠ[𝓝 z]
      fun y ↦ (2 * a (xCoord y) * deriv (deriv a) (xCoord y) - 3 * deriv a (xCoord y) ^ 2) /
        a (xCoord y) ^ 4 := by
    filter_upwards [hx_cont.preimage_mem_nhds hne_nhds] with y hy
    exact invK_canonicalL41 ha hy
  rw [totalDeriv_congr_nhds hk_ev]
  have hd_num : DifferentiableAt ℝ
      (fun x ↦ 2 * a x * deriv (deriv a) x - 3 * deriv a x ^ 2) (xCoord z) := by
    have hd2 : DifferentiableAt ℝ (deriv a) (xCoord z) :=
      (((contDiff_infty_iff_deriv.mp ha).2).differentiable (by decide)).differentiableAt
    have hd3 : DifferentiableAt ℝ (deriv (deriv a)) (xCoord z) :=
      (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp ha).2).2).differentiable
        (by decide)).differentiableAt
    exact (((hdiff1 (xCoord z)).const_mul 2).mul hd3).sub ((hd2.fun_pow 2).const_mul 3)
  exact totalDeriv_of_depends_x (canonicalL41 a)
    (hd_num.fun_div ((hdiff1 (xCoord z)).fun_pow 4) (pow_ne_zero 4 hane))

/-! ### 4. Lie point symmetry realizations of `L_{5;1}` and `L_{4;1}` (Table 1) -/

/-- Infinitesimal Lie point symmetry condition $X^{(3)}(u''' - f) = 0$ on-shell ($u''' = f$)
for a $C^3$ point vector field $\xi(x,u)\partial_x + \eta(x,u)\partial_u$ on `(x, u) ∈ ℝ²`,
requiring `ContDiff ℝ 3` regularity on `Function.uncurry ξ` and `Function.uncurry η` and
formalizing the symmetry realizations in Table 1. -/
def IsPointSymmGenerator (f : Jet2 → ℝ) (ξ η : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry ξ) ∧
  ContDiff ℝ 3 (Function.uncurry η) ∧
  ∀ z : Jet2,
    let x := xCoord z
    let u := uCoord z
    let p := pCoord z
    let q := qCoord z
    let ξx := deriv (fun t ↦ ξ t u) x
    let ξu := deriv (fun t ↦ ξ x t) u
    let ηx := deriv (fun t ↦ η t u) x
    let ηu := deriv (fun t ↦ η x t) u
    let ηxx := deriv (fun t ↦ deriv (fun s ↦ η s u) t) x
    let ηxu := deriv (fun t ↦ deriv (fun s ↦ η t s) u) x
    let ηuu := deriv (fun t ↦ deriv (fun s ↦ η x s) t) u
    let ηxxx := deriv (fun t ↦ deriv (fun s ↦ deriv (fun w ↦ η w u) s) t) x
    let ηxxu := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ η r s) u) t) x
    let ηxuu := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ η t s) r) u) x
    let ηuuu := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ η x s) r) t) u
    let ξxx := deriv (fun t ↦ deriv (fun s ↦ ξ s u) t) x
    let ξxu := deriv (fun t ↦ deriv (fun s ↦ ξ t s) u) x
    let ξuu := deriv (fun t ↦ deriv (fun s ↦ ξ x s) t) u
    let ξxxx := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ ξ s u) r) t) x
    let ξxxu := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ ξ r s) u) t) x
    let ξxuu := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ ξ t s) r) u) x
    let ξuuu := deriv (fun t ↦ deriv (fun r ↦ deriv (fun s ↦ ξ x s) r) t) u
    let η1 := ηx + p * ηu - p * ξx - p ^ 2 * ξu
    let η2 := ηxx + 2 * p * ηxu + p ^ 2 * ηuu + q * ηu -
      2 * q * ξx - 3 * p * q * ξu -
      p * ξxx - 2 * p ^ 2 * ξxu - p ^ 3 * ξuu
    ξ x u * partialX f z + η x u * partialU f z + η1 * partialP f z + η2 * partialQ f z =
      ηxxx + 3 * p * ηxxu + 3 * p ^ 2 * ηxuu + p ^ 3 * ηuuu +
      3 * q * ηxu + 3 * p * q * ηuu + f z * (ηu - 3 * ξx - 4 * p * ξu) -
      p * ξxxx - 3 * p ^ 2 * ξxxu - 3 * p ^ 3 * ξxuu - p ^ 4 * ξuuu -
      3 * q * ξxx - 9 * p * q * ξxu - 6 * p ^ 2 * q * ξuu - 3 * q ^ 2 * ξu

/-- Table 1 generators for $L_{5;1}$ ($\bar{u}''' = s\bar{u}' + \bar{u}$):
$X_1 = \partial_x$, $X_2 = u\partial_u$, and $X_{2+i} = f_i(x)\partial_u$ for any $C^3$ solution
$f_i$ of $f_i''' = s f_i' + f_i$, giving a five-dimensional Lie symmetry algebra. -/
theorem table1_symmetries_L51 (s : ℝ) :
    IsPointSymmGenerator (canonicalL51 s) (fun _ _ ↦ 1) (fun _ _ ↦ 0) ∧
    IsPointSymmGenerator (canonicalL51 s) (fun _ _ ↦ 0) (fun _ u ↦ u) ∧
    ∀ (g : ℝ → ℝ), ContDiff ℝ 3 g →
      (∀ x : ℝ, deriv (deriv (deriv g)) x = s * deriv g x + g x) →
      IsPointSymmGenerator (canonicalL51 s) (fun _ _ ↦ 0) (fun x _ ↦ g x) := by
  refine ⟨⟨?_, ?_, fun z ↦ ?_⟩, ⟨?_, ?_, fun z ↦ ?_⟩, ?_⟩
  · rw [Function.uncurry_def]; exact contDiff_const
  · rw [Function.uncurry_def]; exact contDiff_const
  · simp
  · rw [Function.uncurry_def]; exact contDiff_const
  · rw [Function.uncurry_def]; exact contDiff_snd
  · simp only [canonicalL51_def, partialX_canonicalL51, partialU_canonicalL51,
      partialP_canonicalL51, partialQ_canonicalL51, deriv_const', deriv_id'', mul_zero,
      add_zero, sub_zero, zero_add, mul_one]
    ring
  · intro g hg_cd hg
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · rw [Function.uncurry_def]; exact contDiff_const
    · rw [Function.uncurry_def]; exact hg_cd.comp contDiff_fst
    · simp only [canonicalL51_def, partialX_canonicalL51, partialU_canonicalL51,
        partialP_canonicalL51, partialQ_canonicalL51, deriv_const', mul_zero, add_zero,
        sub_zero, zero_add, mul_one]
      linarith [hg (xCoord z)]

/-- Table 1 generators for $L_{4;1}$ ($\bar{u}''' = a(x)^3 \bar{u}$):
$X_1 = u\partial_u$ and $X_{1+i} = f_i(x)\partial_u$ ($i = 1, 2, 3$) for any $C^3$ homogeneous
solution $f_i$ of $f_i''' = a(x)^3 f_i$, giving a four-dimensional Lie symmetry algebra. -/
theorem table1_symmetries_L41 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsPointSymmGenerator (canonicalL41 a) (fun _ _ ↦ 0) (fun _ u ↦ u) ∧
    ∀ (g : ℝ → ℝ), ContDiff ℝ 3 g →
      (∀ x : ℝ, deriv (deriv (deriv g)) x = a x ^ 3 * g x) →
      IsPointSymmGenerator (canonicalL41 a) (fun _ _ ↦ 0) (fun x _ ↦ g x) := by
  refine ⟨⟨?_, ?_, fun z ↦ ?_⟩, ?_⟩
  · rw [Function.uncurry_def]; exact contDiff_const
  · rw [Function.uncurry_def]; exact contDiff_snd
  · simp only [canonicalL41_def, partialX_canonicalL41
      ((ha.differentiable (by decide)).differentiableAt), partialU_canonicalL41,
      partialP_canonicalL41, partialQ_canonicalL41, deriv_const', deriv_id'', mul_zero,
      add_zero, sub_zero, zero_add, mul_one]
    ring
  · intro g hg_cd hg
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · rw [Function.uncurry_def]; exact contDiff_const
    · rw [Function.uncurry_def]; exact hg_cd.comp contDiff_fst
    · simp only [canonicalL41_def, partialX_canonicalL41
        ((ha.differentiable (by decide)).differentiableAt), partialU_canonicalL41,
        partialP_canonicalL41, partialQ_canonicalL41, deriv_const', mul_zero, add_zero,
        sub_zero]
      linarith [hg (xCoord z)]

/-- Disproof of the Table 1 row $L_{4;1}$ listing $X_1 = \partial_u$ as a point symmetry
generator of $u''' = a(x)^3 u$: whenever $a(x_0) \neq 0$, $\partial_u$ fails the infinitesimal
symmetry condition at any jet point with $x = x_0$. -/
theorem table1_L41_partialU_not_symmetry {a : ℝ → ℝ} {x₀ : ℝ} (hane : a x₀ ≠ 0) :
    ¬ IsPointSymmGenerator (canonicalL41 a) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  intro hsym
  have h0 := hsym.2.2 (mkJet2 x₀ 0 0 0)
  simp only [canonicalL41_def, partialU_canonicalL41, partialP_canonicalL41, partialQ_canonicalL41,
    deriv_const', mul_zero, zero_mul, add_zero, sub_zero, zero_add, one_mul, mkJet2_x] at h0
  exact pow_ne_zero 3 hane h0

/-- Disproof of the Table 1 row $L_{4;1}$ auxiliary ODE $f_i''' + a(x) f_i' = 0$: for
$a(x) = x$, the constant function $g(x) = 1$ solves $g''' + a(x) g' = 0$, yet $g(x)\partial_u$
is not a point symmetry of $u''' = x^3 u$. -/
theorem table1_L41_aux_ode_counterexample :
    (∀ x : ℝ, deriv (deriv (deriv (fun _ : ℝ ↦ (1 : ℝ)))) x +
      x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0) ∧
    ¬ IsPointSymmGenerator (canonicalL41 fun x ↦ x) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  refine ⟨fun x ↦ by simp, ?_⟩
  exact table1_L41_partialU_not_symmetry one_ne_zero

private theorem pointSymm_higher_prolong_check :
    IsPointSymmGenerator (fun _ ↦ 0) (fun x _ ↦ x ^ 2) (fun x u ↦ 2 * x * u) ∧
    ¬ IsPointSymmGenerator (fun _ ↦ 0) (fun x _ ↦ x ^ 2) (fun _ _ ↦ 0) ∧
    ¬ IsPointSymmGenerator (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ u ↦ u ^ 3) := by
  have hd_sq : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := by
    funext s; exact (hasDerivAt_pow 2 s).deriv.trans (by ring)
  have hd_2 : deriv (fun s : ℝ ↦ 2 * s) = fun _ ↦ (2 : ℝ) := by
    funext s; exact ((hasDerivAt_id s).const_mul 2).deriv.trans (by ring)
  have hd_lin (c : ℝ) : deriv (fun s : ℝ ↦ c * s) = fun _ ↦ c := by
    funext s; exact ((hasDerivAt_id s).const_mul c).deriv.trans (by ring)
  have hd_lin_r (c : ℝ) : deriv (fun s : ℝ ↦ s * c) = fun _ ↦ c := by
    funext s; exact ((hasDerivAt_id s).mul_const c).deriv.trans (by ring)
  have hd_3 : deriv (fun s : ℝ ↦ s ^ 3) = fun s ↦ 3 * s ^ 2 := by
    funext s; exact (hasDerivAt_pow 3 s).deriv.trans (by ring)
  have hd_3sq : deriv (fun s : ℝ ↦ 3 * s ^ 2) = fun s ↦ 6 * s := by
    funext s; exact ((hasDerivAt_pow 2 s).const_mul 3).deriv.trans (by ring)
  refine ⟨⟨?_, ?_, fun z ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Function.uncurry_def]; exact contDiff_fst.pow 2
  · rw [Function.uncurry_def]
    exact ((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).mul contDiff_snd
  · have hpz : ∀ i : Fin 4, jet2Partial i (fun _ ↦ (0 : ℝ)) z = 0 := fun i ↦ jet2Partial_const i 0 z
    have hpx : partialX (fun _ : Jet2 ↦ (0 : ℝ)) z = 0 := hpz 0
    have hpu : partialU (fun _ : Jet2 ↦ (0 : ℝ)) z = 0 := hpz 1
    have hpp : partialP (fun _ : Jet2 ↦ (0 : ℝ)) z = 0 := hpz 2
    have hpq : partialQ (fun _ : Jet2 ↦ (0 : ℝ)) z = 0 := hpz 3
    have h2 : (fun s : ℝ ↦ 2 * s * uCoord z) = fun s ↦ s * (2 * uCoord z) := by funext s; ring
    rw [hpx, hpu, hpp, hpq]
    simp only [mul_zero, add_zero, sub_zero, zero_add, h2, hd_lin_r, hd_sq, hd_2, hd_lin,
      deriv_const']
    ring
  · have h0 := h.2.2 (mkJet2 0 0 0 1)
    have hpz : ∀ i : Fin 4, jet2Partial i (fun _ ↦ (0 : ℝ)) (mkJet2 0 0 0 1) = 0 :=
      fun i ↦ jet2Partial_const i 0 _
    rw [partialX_def, hpz 0, partialU_def, hpz 1, partialP_def, hpz 2, partialQ_def, hpz 3] at h0
    simp only [mkJet2_x, mkJet2_u, mkJet2_p, mkJet2_q, deriv_const', hd_sq, hd_2,
      mul_zero, zero_mul, add_zero, sub_zero] at h0
    norm_num at h0
  · have h0 := h.2.2 (mkJet2 0 0 1 0)
    have hpz : ∀ i : Fin 4, jet2Partial i (fun _ ↦ (0 : ℝ)) (mkJet2 0 0 1 0) = 0 :=
      fun i ↦ jet2Partial_const i 0 _
    rw [partialX_def, hpz 0, partialU_def, hpz 1, partialP_def, hpz 2, partialQ_def, hpz 3] at h0
    simp only [mkJet2_x, mkJet2_u, mkJet2_p, mkJet2_q, deriv_const', hd_3, hd_3sq,
      show deriv (fun s : ℝ ↦ 6 * s) 0 = 6 from (hd_lin 6).symm ▸ rfl,
      mul_zero, zero_mul, add_zero, sub_zero, zero_add, one_pow, one_mul] at h0
    norm_num at h0

private theorem pointSymm_indicator_rat_not_symm (s : ℝ)
    [DecidablePred (· ∈ Set.range ((↑) : ℚ → ℝ))] :
    ¬ IsPointSymmGenerator (canonicalL51 s)
      (fun x _ ↦ if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0) (fun _ _ ↦ 0) := by
  intro hsym
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0
  have hcont_un : Continuous (Function.uncurry fun x _ : ℝ ↦ g x) := hsym.1.continuous
  have hcont : Continuous (fun x : ℝ ↦ Function.uncurry (fun x _ : ℝ ↦ g x) (x, (0 : ℝ))) :=
    hcont_un.comp (Continuous.prodMk_left (0 : ℝ))
  rw [Function.uncurry_def] at hcont
  dsimp only at hcont
  rcases Metric.continuousAt_iff.mp (hcont.continuousAt : ContinuousAt g 0) (1 / 2 : ℝ)
      (by norm_num) with ⟨δ, hδ, hdist⟩
  rcases exists_irrational_btwn hδ with ⟨r, hr_irr, hr_pos, hr_lt⟩
  have hdist_r : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt
  have hlt := hdist hdist_r
  have h0q : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, Rat.cast_zero⟩
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd h0q h)
  have hgr : g r = 0 := by
    dsimp only [g]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hr_irr)
  rw [hgr, hg0, Real.dist_eq, zero_sub, abs_neg, abs_one] at hlt
  norm_num at hlt

end Papers.arxiv_2605_06704
