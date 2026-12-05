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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jet-Space Base Coframe, Contact Transformations, Structure Groups, and Relative Invariants

This module formalizes the foundational definitions and invariant formulas of Section 2 and
Section 3 of Abuloha, Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`):

1. **Jet coordinates and differential operators**: coordinates `(x, u, p, q) ∈ Fin 4 → ℝ` on the
   second-order jet space $J^2$, partial derivatives `partialX`, `partialU`, `partialP`, `partialQ`,
   and the total derivative operator $\hat{D}_x = \partial_x + p\partial_u + q\partial_p +
   f\partial_q$ (`totalDeriv`).
2. **Base coframe and contact transformations**: the base coframe $(\omega^1, \omega^2, \omega^3,
   \omega^4) = (du - p\,dx, dp - q\,dx, dq - f\,dx, dx)$, contact transformations
   $(\varphi, \psi, \chi)$ on $J^1$ satisfying $d\psi - \chi\,d\varphi = \lambda(du - p\,dx)$
   with non-vanishing Jacobian, their first prolongation $\Phi = (\varphi, \psi, \chi, \eta)$ to
   $J^2$, and the Cartan equivalence condition $\Phi^* \bar{\omega} = S \omega$.
3. **Structure groups and relative invariants**: the 9-dimensional Lie group $G$ and reduced
   groups $G_1, G_2, G_3, G_4, G_5$, together with the relative invariants $I_1, \dots, I_{15}$,
   $J_3 = I_3^{1/3}$, $K = I_9 / J_3^2$, and $Q$, plus their exact evaluations on the canonical
   forms $L_{5;1}$ ($\bar{u}''' = s\bar{u}' + \bar{u}$) and $L_{4;1}$
   ($\bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$).

## Main declarations

- `Papers.arxiv_2605_06704.Jet2`, `Papers.arxiv_2605_06704.Jet1`,
  `Papers.arxiv_2605_06704.totalDeriv`, `Papers.arxiv_2605_06704.baseCoframe`
- `Papers.arxiv_2605_06704.IsContactTransOn`, `Papers.arxiv_2605_06704.prolongContact`,
  `Papers.arxiv_2605_06704.IsContactEquivOn`
- `Papers.arxiv_2605_06704.inStructureGroupG`, `Papers.arxiv_2605_06704.inStructureGroupG1`,
  `Papers.arxiv_2605_06704.inStructureGroupG2`, `Papers.arxiv_2605_06704.inStructureGroupG3`,
  `Papers.arxiv_2605_06704.inStructureGroupG4`, `Papers.arxiv_2605_06704.inStructureGroupG5`
- `Papers.arxiv_2605_06704.invI1`, `Papers.arxiv_2605_06704.invI2`,
  `Papers.arxiv_2605_06704.invI3`, `Papers.arxiv_2605_06704.invJ3`,
  `Papers.arxiv_2605_06704.invI4`, `Papers.arxiv_2605_06704.invI5`,
  `Papers.arxiv_2605_06704.invI6`, `Papers.arxiv_2605_06704.invI7`,
  `Papers.arxiv_2605_06704.invI8`, `Papers.arxiv_2605_06704.invI9`,
  `Papers.arxiv_2605_06704.invI10`, `Papers.arxiv_2605_06704.invI11`,
  `Papers.arxiv_2605_06704.invI12`, `Papers.arxiv_2605_06704.invK`,
  `Papers.arxiv_2605_06704.invI13`, `Papers.arxiv_2605_06704.invI14`,
  `Papers.arxiv_2605_06704.invI15`, `Papers.arxiv_2605_06704.invQ`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Table 1 (`L_{4;1}`, `L_{5;1}`), equations `(2.1)`–`(2.35)`, `(2.46)`, `(3.1)`–`(3.2)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Signed real cube root -/

/-- The real cube root `x ↦ x^(1/3)` extended oddly to negative reals so `(realCbrt x)^3 = x`
holds identically on `ℝ`. -/
def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- Unfolding formula for `realCbrt`. -/
theorem realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := rfl

/-- `realCbrt` at `0` is `0`. -/
@[simp]
theorem realCbrt_zero : realCbrt 0 = 0 := by
  simp [realCbrt_def]

/-- `realCbrt` is an odd function on `ℝ`. -/
@[simp]
theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ (0 : ℝ) ≤ x := not_le.mpr hx
    have h2 : 0 ≤ -x := le_of_lt (neg_pos.mpr hx)
    simp [realCbrt_def, h1, h2]
  · simp
  · have h1 : 0 ≤ x := le_of_lt hx
    have h2 : ¬ (0 : ℝ) ≤ -x := not_le.mpr (neg_lt_zero.mpr hx)
    simp [realCbrt_def, h1, h2]

/-- Cubing `realCbrt x` recovers `x` for every real number `x`. -/
@[simp]
theorem realCbrt_pow_three (x : ℝ) : realCbrt x ^ 3 = x := by
  by_cases hx : 0 ≤ x
  · rw [realCbrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ← Real.rpow_natCast,
      ← Real.rpow_mul hx]
    norm_num
  · have hnx : 0 ≤ -x := le_of_lt (neg_pos.mpr (not_le.mp hx))
    rw [realCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      Odd.neg_pow (by decide : Odd 3), ← Real.rpow_natCast, ← Real.rpow_mul hnx]
    norm_num

/-- `realCbrt` inverts cubing for every real number `x`. -/
@[simp]
theorem realCbrt_pow_three_left (x : ℝ) : realCbrt (x ^ 3) = x := by
  by_cases hx : 0 ≤ x
  · have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    rw [realCbrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx3 h), ← Real.rpow_natCast,
      ← Real.rpow_mul hx]
    norm_num
  · have hnx : 0 ≤ -x := le_of_lt (neg_pos.mpr (not_le.mp hx))
    have hx3 : ¬ (0 : ℝ) ≤ x ^ 3 := not_le.mpr (Odd.pow_neg (by decide : Odd 3) (not_le.mp hx))
    have hneg3 : -(x ^ 3) = (-x) ^ 3 := by ring
    rw [realCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx3), hneg3, ← Real.rpow_natCast,
      ← Real.rpow_mul hnx]
    norm_num

/-- `realCbrt x = 0` iff `x = 0`. -/
@[simp]
theorem realCbrt_eq_zero_iff (x : ℝ) : realCbrt x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ realCbrt_zero⟩
  have h3 := congrArg (fun t : ℝ ↦ t ^ 3) h
  simpa using h3

/-- `realCbrt` is multiplicative on `ℝ`. -/
theorem realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y := by
  rw [← realCbrt_pow_three_left (realCbrt x * realCbrt y), mul_pow, realCbrt_pow_three,
    realCbrt_pow_three]

/-- Derivative of `realCbrt` at any nonzero point `x ≠ 0`. -/
theorem hasDerivAt_realCbrt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt realCbrt (1 / (3 * realCbrt x ^ 2)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnx : 0 < -x := neg_pos.mpr hlt
    have hev : realCbrt =ᶠ[𝓝 x] fun t ↦ -((-t) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      rw [realCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * (-x) ^ (((1 : ℝ) / 3) - 1) * (-1)) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hnx.ne')).comp x (hasDerivAt_neg x)).congr_deriv
        (by ring)
    have hd2 := hd1.neg.congr_of_eventuallyEq hev
    refine hd2.congr_deriv ?_
    have hcb : realCbrt x = -((-x) ^ ((1 : ℝ) / 3)) := by
      rw [realCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))]
    rw [hcb]
    have hpow : ((-x) ^ ((1 : ℝ) / 3)) ^ 2 * (-x) ^ (((1 : ℝ) / 3) - 1) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnx.le, ← Real.rpow_add hnx]
      norm_num
    have hne : ((-x) ^ ((1 : ℝ) / 3)) ^ 2 ≠ 0 := by
      rw [pow_ne_zero_iff (by decide)]
      exact (Real.rpow_pos_of_pos hnx _).ne'
    field_simp
    linarith [hpow]
  · have hev : realCbrt =ᶠ[𝓝 x] fun t ↦ t ^ ((1 : ℝ) / 3) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      rw [realCbrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h)]
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    have hcb : realCbrt x = x ^ ((1 : ℝ) / 3) := by
      rw [realCbrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h)]
    rw [hcb]
    have hpow : (x ^ ((1 : ℝ) / 3)) ^ 2 * x ^ (((1 : ℝ) / 3) - 1) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgt.le, ← Real.rpow_add hgt]
      norm_num
    have hne : (x ^ ((1 : ℝ) / 3)) ^ 2 ≠ 0 := by
      rw [pow_ne_zero_iff (by decide)]
      exact (Real.rpow_pos_of_pos hgt _).ne'
    field_simp
    linarith [hpow]

/-! ### 2. Second-order jet space `J²` and differential operators -/

/-- Local coordinate space `ℝ⁴` for the second-order jet space `J²` with coordinates
`(x, u, p, q)`. -/
abbrev Jet2 : Type := Fin 4 → ℝ

/-- Local coordinate space `ℝ³` for the first-order jet space `J¹` with coordinates `(x, u, p)`. -/
abbrev Jet1 : Type := Fin 3 → ℝ

/-- Pack `(x, u, p, q)` into `Jet2`. -/
def mkJet2 (x u p q : ℝ) : Jet2 := ![x, u, p, q]

/-- Pack `(x, u, p)` into `Jet1`. -/
def mkJet1 (x u p : ℝ) : Jet1 := ![x, u, p]

theorem mkJet2_def (x u p q : ℝ) : mkJet2 x u p q = ![x, u, p, q] := rfl
theorem mkJet1_def (x u p : ℝ) : mkJet1 x u p = ![x, u, p] := rfl

/-- Independent variable coordinate `x` on `Jet2`. -/
def xCoord (z : Jet2) : ℝ := z 0

/-- Dependent variable coordinate `u` on `Jet2`. -/
def uCoord (z : Jet2) : ℝ := z 1

/-- First-derivative coordinate `p = u'` on `Jet2`. -/
def pCoord (z : Jet2) : ℝ := z 2

/-- Second-derivative coordinate `q = u''` on `Jet2`. -/
def qCoord (z : Jet2) : ℝ := z 3

theorem xCoord_def (z : Jet2) : xCoord z = z 0 := rfl
theorem uCoord_def (z : Jet2) : uCoord z = z 1 := rfl
theorem pCoord_def (z : Jet2) : pCoord z = z 2 := rfl
theorem qCoord_def (z : Jet2) : qCoord z = z 3 := rfl

@[simp] theorem mkJet2_x (x u p q : ℝ) : xCoord (mkJet2 x u p q) = x := rfl
@[simp] theorem mkJet2_u (x u p q : ℝ) : uCoord (mkJet2 x u p q) = u := rfl
@[simp] theorem mkJet2_p (x u p q : ℝ) : pCoord (mkJet2 x u p q) = p := rfl
@[simp] theorem mkJet2_q (x u p q : ℝ) : qCoord (mkJet2 x u p q) = q := rfl

/-- Project `Jet2` onto `Jet1` by forgetting `q`. -/
def projJet1 (z : Jet2) : Jet1 := mkJet1 (xCoord z) (uCoord z) (pCoord z)

theorem projJet1_def (z : Jet2) : projJet1 z = mkJet1 (xCoord z) (uCoord z) (pCoord z) := rfl

/-- Coordinate partial derivative `∂_{z_i} g(z)` on `Jet2`. -/
def jet2Partial (i : Fin 4) (g : Jet2 → ℝ) (z : Jet2) : ℝ :=
  deriv (fun t : ℝ ↦ g (Function.update z i (z i + t))) 0

theorem jet2Partial_def (i : Fin 4) (g : Jet2 → ℝ) (z : Jet2) :
    jet2Partial i g z = deriv (fun t : ℝ ↦ g (Function.update z i (z i + t))) 0 := rfl

/-- Partial derivative `∂_x g` on `Jet2`. -/
def partialX (g : Jet2 → ℝ) (z : Jet2) : ℝ := jet2Partial 0 g z

/-- Partial derivative `∂_u g` on `Jet2`. -/
def partialU (g : Jet2 → ℝ) (z : Jet2) : ℝ := jet2Partial 1 g z

/-- Partial derivative `∂_p g` on `Jet2`. -/
def partialP (g : Jet2 → ℝ) (z : Jet2) : ℝ := jet2Partial 2 g z

/-- Partial derivative `∂_q g` on `Jet2`. -/
def partialQ (g : Jet2 → ℝ) (z : Jet2) : ℝ := jet2Partial 3 g z

theorem partialX_def (g : Jet2 → ℝ) (z : Jet2) : partialX g z = jet2Partial 0 g z := rfl
theorem partialU_def (g : Jet2 → ℝ) (z : Jet2) : partialU g z = jet2Partial 1 g z := rfl
theorem partialP_def (g : Jet2 → ℝ) (z : Jet2) : partialP g z = jet2Partial 2 g z := rfl
theorem partialQ_def (g : Jet2 → ℝ) (z : Jet2) : partialQ g z = jet2Partial 3 g z := rfl

/-- Coordinate partial derivative `∂_{w_i} h(w)` on `Jet1`. -/
def jet1Partial (i : Fin 3) (h : Jet1 → ℝ) (w : Jet1) : ℝ :=
  deriv (fun t : ℝ ↦ h (Function.update w i (w i + t))) 0

/-- Total derivative operator $\hat{D}_x = \partial_x + p\partial_u + q\partial_p + f\partial_q$
along the third-order ODE $u''' = f(x, u, p, q)$. -/
def totalDeriv (f g : Jet2 → ℝ) (z : Jet2) : ℝ :=
  partialX g z + pCoord z * partialU g z + qCoord z * partialP g z + f z * partialQ g z

/-- Unfolding formula for `totalDeriv`. -/
theorem totalDeriv_def (f g : Jet2 → ℝ) (z : Jet2) :
    totalDeriv f g z =
      partialX g z + pCoord z * partialU g z + qCoord z * partialP g z + f z * partialQ g z := rfl

/-- Coordinate basis 1-form `dz_i` on `Jet2`. -/
def jet2CoordForm (i : Fin 4) : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Jet2 ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)

/-- Base coframe `(ω¹, ω², ω³, ω⁴) = (du - p dx, dp - q dx, dq - f dx, dx)` of equation `(2.1)` on
`Jet2` associated to the third-order ODE $u''' = f(x, u, p, q)$. -/
def baseCoframe (f : Jet2 → ℝ) (i : Fin 4) : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  match i with
  | 0 => fun z ↦ jet2CoordForm 1 z - pCoord z • jet2CoordForm 0 z
  | 1 => fun z ↦ jet2CoordForm 2 z - qCoord z • jet2CoordForm 0 z
  | 2 => fun z ↦ jet2CoordForm 3 z - f z • jet2CoordForm 0 z
  | 3 => jet2CoordForm 0

/-- Evaluation of `baseCoframe` on a tangent vector `v : Jet2` at `z : Jet2`. -/
theorem baseCoframe_apply_vec (f : Jet2 → ℝ) (i : Fin 4) (z v : Jet2) :
    baseCoframe f i z (fun _ ↦ v) =
      match i with
      | 0 => v 1 - pCoord z * v 0
      | 1 => v 2 - qCoord z * v 0
      | 2 => v 3 - f z * v 0
      | 3 => v 0 := by
  fin_cases i <;> simp [baseCoframe, jet2CoordForm]

/-- The total derivative vector field $\hat{D}_x = (1, p, q, f(z))$ on `Jet2`. -/
def totalDerivVec (f : Jet2 → ℝ) (z : Jet2) : Jet2 :=
  ![1, pCoord z, qCoord z, f z]

/-- The base coframe pairs with `totalDerivVec f z` to give `(0, 0, 0, 1)`. -/
@[simp]
theorem baseCoframe_totalDerivVec (f : Jet2 → ℝ) (i : Fin 4) (z : Jet2) :
    baseCoframe f i z (fun _ ↦ totalDerivVec f z) = if i = 3 then 1 else 0 := by
  fin_cases i <;> simp [baseCoframe_apply_vec, totalDerivVec, pCoord, qCoord]

/-! ### 3. Contact transformations, prolongations, and Cartan equivalence -/

/-- A smooth map `(φ, ψ, χ) : Jet1 → Jet1` is a contact transformation on an open set `U₁ ⊆ Jet1`
if it is smooth with non-vanishing Jacobian determinant on `U₁` and satisfies the contact
condition $d\psi - \chi\,d\varphi = \lambda(du - p\,dx)$ for a non-vanishing scaling factor
$\lambda : Jet1 \to \mathbb{R}$ (equation `(2.4)`). -/
structure IsContactTransOn (U₁ : Set Jet1) (φ ψ χ lam : Jet1 → ℝ) : Prop where
  open_domain : IsOpen U₁
  smooth_φ : ContDiffOn ℝ ∞ φ U₁
  smooth_ψ : ContDiffOn ℝ ∞ ψ U₁
  smooth_χ : ContDiffOn ℝ ∞ χ U₁
  smooth_lam : ContDiffOn ℝ ∞ lam U₁
  lam_ne_zero : ∀ w ∈ U₁, lam w ≠ 0
  contact_dx : ∀ w ∈ U₁, jet1Partial 0 ψ w - χ w * jet1Partial 0 φ w = -w 2 * lam w
  contact_du : ∀ w ∈ U₁, jet1Partial 1 ψ w - χ w * jet1Partial 1 φ w = lam w
  contact_dp : ∀ w ∈ U₁, jet1Partial 2 ψ w - χ w * jet1Partial 2 φ w = 0
  det_ne_zero : ∀ w ∈ U₁,
    (Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ, ψ, χ] i) w).det ≠ 0

/-- First prolongation
$\Phi(x, u, p, q) = (\varphi(x,u,p), \psi(x,u,p), \chi(x,u,p), \eta(x,u,p,q))$
to `Jet2` along the ODE $u''' = f$, where $\eta = \hat{D}_x \chi / \hat{D}_x \varphi$. -/
def prolongContact (f φ ψ χ : Jet2 → ℝ) (z : Jet2) : Jet2 :=
  mkJet2 (φ z) (ψ z) (χ z) (totalDeriv f χ z / totalDeriv f φ z)

theorem prolongContact_def (f φ ψ χ : Jet2 → ℝ) (z : Jet2) :
    prolongContact f φ ψ χ z =
      mkJet2 (φ z) (ψ z) (χ z) (totalDeriv f χ z / totalDeriv f φ z) := rfl

/-- The nine-dimensional structure group $G \subset GL_4(\mathbb{R})$ of equation `(2.5)`. -/
def inStructureGroupG (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  S 0 1 = 0 ∧ S 0 2 = 0 ∧ S 0 3 = 0 ∧
  S 1 2 = 0 ∧ S 1 3 = 0 ∧
  S 2 3 = 0 ∧
  S 3 2 = 0 ∧
  S 0 0 * S 1 1 * S 2 2 * S 3 3 ≠ 0

/-- Pullback identity $\Phi^* \bar{\omega}^i = \sum_j S_{ij} \omega^j$ on an open set `U ⊆ Jet2`
expressing Cartan equivalence of $u''' = f$ and $\bar{u}''' = \bar{f}$ (equation `(2.5)`). -/
def IsCoframeEquivOn (U : Set Jet2) (f fbar : Jet2 → ℝ) (Φ : Jet2 → Jet2)
    (S : Jet2 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsOpen U ∧
  ContDiffOn ℝ ∞ Φ U ∧
  (∀ z ∈ U, ∀ i j : Fin 4, ContDiffAt ℝ ∞ (fun y ↦ S y i j) z) ∧
  (∀ z ∈ U, inStructureGroupG (S z)) ∧
  (∀ z ∈ U,
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (fderiv ℝ Φ z).toLinearMap).det ≠ 0) ∧
  ∀ z ∈ U, ∀ i : Fin 4, ∀ v : Jet2,
    baseCoframe fbar i (Φ z) (fun _ ↦ fderiv ℝ Φ z v) =
      ∑ j : Fin 4, S z i j * baseCoframe f j z (fun _ ↦ v)

/-- Contact equivalence of two third-order ODEs $u''' = f$ and $\bar{u}''' = \bar{f}$ on an open
set `U ⊆ Jet2` via a contact transformation $(\varphi, \psi, \chi)$ (equations `(2.4)`–`(2.5)`). -/
def IsContactEquivOn (U : Set Jet2) (f fbar : Jet2 → ℝ) (φ ψ χ : Jet1 → ℝ) : Prop :=
  ∃ (U₁ : Set Jet1) (lam : Jet1 → ℝ) (S : Jet2 → Matrix (Fin 4) (Fin 4) ℝ),
    IsContactTransOn U₁ φ ψ χ lam ∧
    (∀ z ∈ U, projJet1 z ∈ U₁) ∧
    (∀ z ∈ U, totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0) ∧
    IsCoframeEquivOn U f fbar
      (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
        (fun y ↦ χ (projJet1 y))) S

/-! ### 4. Reduced structure groups `G₁` through `G₅` -/

/-- Reduced structure group $G_1$ after Iteration 1 (`a₆ = a₃²/a₁`, `a₉ = a₁/a₃`, eq. `(2.8)`). -/
def inStructureGroupG1 (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  inStructureGroupG S ∧
  S 2 2 = S 1 1 ^ 2 / S 0 0 ∧
  S 3 3 = S 0 0 / S 1 1

/-- Reduced structure group $G_2$ after Iteration 2
(`a₅ = a₂a₃/a₁ + (a₃²/(3a₁)) I₁`, eq. `(2.12)`). -/
def inStructureGroupG2 (I1 : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  inStructureGroupG1 S ∧
  S 2 1 = S 1 0 * S 1 1 / S 0 0 + S 1 1 ^ 2 / (3 * S 0 0) * I1

/-- Reduced structure group $G_3$ after Iteration 3
(`a₄ = a₂²/(2a₁) + (a₃²/(2a₁)) I₂`, eq. `(2.16)`). -/
def inStructureGroupG3 (I1 I2 : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  inStructureGroupG2 I1 S ∧
  S 2 0 = S 1 0 ^ 2 / (2 * S 0 0) + S 1 1 ^ 2 / (2 * S 0 0) * I2

/-- Reduced structure group $G_4$ after Iteration 5 (`a₃ = a₁/J₃`, `a₂ = a₁ I₅`, `a₈ = I₄`,
eq. `(2.25)`). -/
def inStructureGroupG4 (I1 I2 J3 I4 I5 : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  inStructureGroupG3 I1 I2 S ∧
  J3 ≠ 0 ∧
  S 1 1 = S 0 0 / J3 ∧
  S 1 0 = S 0 0 * I5 ∧
  S 3 1 = I4

/-- Final reduced structure group $G_5$ after Iteration 6 (`a₇ = I₇`, eq. `(2.30)`). -/
def inStructureGroupG5 (I1 I2 J3 I4 I5 I7 : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  inStructureGroupG4 I1 I2 J3 I4 I5 S ∧
  S 3 0 = I7

/-! ### 5. Relative invariants `I₁` through `I₁₅`, `J₃`, `K`, and `Q` -/

/-- Relative invariant $I_1 = -f_q$ (equation `(2.11)` / `(3.2)`). -/
def invI1 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  -partialQ f z

theorem invI1_def (f : Jet2 → ℝ) (z : Jet2) : invI1 f z = -partialQ f z := rfl

/-- Relative invariant $I_2 = -\frac{2}{9}I_1^2 - f_p - \frac{1}{3}\hat{D}_x I_1$
(equation `(2.15)` / `(3.2)`). -/
def invI2 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  -(2 / 9) * invI1 f z ^ 2 - partialP f z - (1 / 3) * totalDeriv f (invI1 f) z

theorem invI2_def (f : Jet2 → ℝ) (z : Jet2) :
    invI2 f z = -(2 / 9) * invI1 f z ^ 2 - partialP f z - (1 / 3) * totalDeriv f (invI1 f) z := rfl

/-- Fundamental Wünschmann relative invariant
$I_3 = -\frac{1}{3}I_1 I_2 - f_u - \frac{1}{2}\hat{D}_x I_2$ (equation `(2.19)` / `(3.2)`). -/
def invI3 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  -(1 / 3) * invI1 f z * invI2 f z - partialU f z - (1 / 2) * totalDeriv f (invI2 f) z

theorem invI3_def (f : Jet2 → ℝ) (z : Jet2) :
    invI3 f z =
      -(1 / 3) * invI1 f z * invI2 f z - partialU f z - (1 / 2) * totalDeriv f (invI2 f) z := rfl

/-- Cube-root invariant $J_3 = I_3^{1/3}$ satisfying $J_3^3 = I_3$ (equation `(2.21)`). -/
def invJ3 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  realCbrt (invI3 f z)

theorem invJ3_def (f : Jet2 → ℝ) (z : Jet2) : invJ3 f z = realCbrt (invI3 f z) := rfl

/-- Cubing `invJ3 f z` always equals `invI3 f z`. -/
@[simp]
theorem invJ3_pow_three (f : Jet2 → ℝ) (z : Jet2) : invJ3 f z ^ 3 = invI3 f z :=
  realCbrt_pow_three (invI3 f z)

/-- `invJ3 f z ≠ 0` iff `invI3 f z ≠ 0`. -/
theorem invJ3_ne_zero_iff (f : Jet2 → ℝ) (z : Jet2) : invJ3 f z ≠ 0 ↔ invI3 f z ≠ 0 :=
  not_congr (realCbrt_eq_zero_iff (invI3 f z))

/-- Relative invariant $I_4 = J_{3_q}$ (equation `(2.24)` / `(3.2)`). -/
def invI4 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  partialQ (invJ3 f) z

theorem invI4_def (f : Jet2 → ℝ) (z : Jet2) : invI4 f z = partialQ (invJ3 f) z := rfl

/-- Relative invariant $I_5 = \frac{1}{3 J_3^2}(I_1 J_3 + 3 \hat{D}_x J_3)$
(equation `(2.24)` / `(3.2)`). -/
def invI5 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  (invI1 f z * invJ3 f z + 3 * totalDeriv f (invJ3 f) z) / (3 * invJ3 f z ^ 2)

theorem invI5_def (f : Jet2 → ℝ) (z : Jet2) :
    invI5 f z = (invI1 f z * invJ3 f z + 3 * totalDeriv f (invJ3 f) z) / (3 * invJ3 f z ^ 2) := rfl

/-- Relative invariant $I_6 = \frac{2}{3} J_{3_q} I_1 - \frac{1}{3} I_{1_q} J_3 - 2 J_{3_p} +
2 J_3 I_4 I_5$ (equation `(2.24)` / `(3.1)`). -/
def invI6 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  (2 / 3) * invI4 f z * invI1 f z - (1 / 3) * partialQ (invI1 f) z * invJ3 f z -
    2 * partialP (invJ3 f) z + 2 * invJ3 f z * invI4 f z * invI5 f z

theorem invI6_def (f : Jet2 → ℝ) (z : Jet2) :
    invI6 f z = (2 / 3) * invI4 f z * invI1 f z - (1 / 3) * partialQ (invI1 f) z * invJ3 f z -
      2 * partialP (invJ3 f) z + 2 * invJ3 f z * invI4 f z * invI5 f z := rfl

/-- Relative invariant $I_7 = -I_{5_q} J_3^2$ (equation `(2.28)` / `(3.2)`). -/
def invI7 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  -partialQ (invI5 f) z * invJ3 f z ^ 2

theorem invI7_def (f : Jet2 → ℝ) (z : Jet2) :
    invI7 f z = -partialQ (invI5 f) z * invJ3 f z ^ 2 := rfl

/-- Relative invariant $I_8 = I_{4_q}$ (equation `(2.28)` / `(3.1)`). -/
def invI8 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  partialQ (invI4 f) z

theorem invI8_def (f : Jet2 → ℝ) (z : Jet2) : invI8 f z = partialQ (invI4 f) z := rfl

/-- Relative invariant $I_9 = 2 J_3 \hat{D}_x I_5 - I_2 + J_3^2 I_5^2$
(equation `(2.34)` / `(3.2)`). -/
def invI9 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  2 * invJ3 f z * totalDeriv f (invI5 f) z - invI2 f z + invJ3 f z ^ 2 * invI5 f z ^ 2

theorem invI9_def (f : Jet2 → ℝ) (z : Jet2) :
    invI9 f z =
      2 * invJ3 f z * totalDeriv f (invI5 f) z - invI2 f z + invJ3 f z ^ 2 * invI5 f z ^ 2 := rfl

/-- Relative invariant $I_{10} = I_4 \hat{D}_x I_7 - J_3 I_{7_p} + J_3^2 (I_4 / J_3)_u$
(equation `(2.34)` / `(3.1)`). -/
def invI10 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  invI4 f z * totalDeriv f (invI7 f) z - invJ3 f z * partialP (invI7 f) z +
    invJ3 f z ^ 2 * partialU (fun y ↦ invI4 f y / invJ3 f y) z

theorem invI10_def (f : Jet2 → ℝ) (z : Jet2) :
    invI10 f z = invI4 f z * totalDeriv f (invI7 f) z - invJ3 f z * partialP (invI7 f) z +
      invJ3 f z ^ 2 * partialU (fun y ↦ invI4 f y / invJ3 f y) z := rfl

/-- Relative invariant $I_{11} = J_{3_u} - \hat{D}_x I_7$ (equation `(2.34)` / `(3.1)`). -/
def invI11 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  partialU (invJ3 f) z - totalDeriv f (invI7 f) z

theorem invI11_def (f : Jet2 → ℝ) (z : Jet2) :
    invI11 f z = partialU (invJ3 f) z - totalDeriv f (invI7 f) z := rfl

/-- Relative invariant $I_{12}$ of equation `(2.34)` / `(3.1)`. -/
def invI12 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  6 * invI1 f z * invJ3 f z * (invI5 f z * invI7 f z - invI4 f z * totalDeriv f (invI5 f) z) -
  18 * invJ3 f z ^ 3 * invI4 f z +
  6 * partialP (invI5 f) z * invI1 f z * invJ3 f z ^ 2 -
  18 * invI2 f z * invJ3 f z * invI4 f z * invI5 f z -
  18 * invJ3 f z * invI7 f z * totalDeriv f (invI5 f) z +
  18 * invJ3 f z ^ 2 * partialU (invI5 f) z +
  18 * invI2 f z * totalDeriv f (invI4 f) z +
  2 * invI1 f z ^ 2 * invI7 f z -
  9 * partialP (invI2 f) z * invJ3 f z +
  6 * invJ3 f z ^ 2 * partialU (fun y ↦ invI1 f y / invJ3 f y) z +
  36 * invI2 f z * invI7 f z

theorem invI12_def (f : Jet2 → ℝ) (z : Jet2) :
    invI12 f z =
      6 * invI1 f z * invJ3 f z * (invI5 f z * invI7 f z - invI4 f z * totalDeriv f (invI5 f) z) -
      18 * invJ3 f z ^ 3 * invI4 f z +
      6 * partialP (invI5 f) z * invI1 f z * invJ3 f z ^ 2 -
      18 * invI2 f z * invJ3 f z * invI4 f z * invI5 f z -
      18 * invJ3 f z * invI7 f z * totalDeriv f (invI5 f) z +
      18 * invJ3 f z ^ 2 * partialU (invI5 f) z +
      18 * invI2 f z * totalDeriv f (invI4 f) z +
      2 * invI1 f z ^ 2 * invI7 f z -
      9 * partialP (invI2 f) z * invJ3 f z +
      6 * invJ3 f z ^ 2 * partialU (fun y ↦ invI1 f y / invJ3 f y) z +
      36 * invI2 f z * invI7 f z := rfl

/-- Fundamental scalar invariant $K = I_9 / J_3^2$ (equation `(2.37)` / `(3.2)`). -/
def invK (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  invI9 f z / invJ3 f z ^ 2

theorem invK_def (f : Jet2 → ℝ) (z : Jet2) : invK f z = invI9 f z / invJ3 f z ^ 2 := rfl

/-- Relative invariant $I_{13} = (J_3 I_4 I_5 - I_7)\hat{D}_x K + J_3 K_u - J_3^2 I_5 K_p$
(equation `(3.1)` of Theorem 3.2). -/
def invI13 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  (invJ3 f z * invI4 f z * invI5 f z - invI7 f z) * totalDeriv f (invK f) z +
    invJ3 f z * partialU (invK f) z - invJ3 f z ^ 2 * invI5 f z * partialP (invK f) z

theorem invI13_def (f : Jet2 → ℝ) (z : Jet2) :
    invI13 f z =
      (invJ3 f z * invI4 f z * invI5 f z - invI7 f z) * totalDeriv f (invK f) z +
        invJ3 f z * partialU (invK f) z - invJ3 f z ^ 2 * invI5 f z * partialP (invK f) z := rfl

/-- Relative invariant $I_{14} = K_q$ (equation `(3.1)` of Theorem 3.2). -/
def invI14 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  partialQ (invK f) z

theorem invI14_def (f : Jet2 → ℝ) (z : Jet2) : invI14 f z = partialQ (invK f) z := rfl

/-- Relative invariant $I_{15} = I_4 \hat{D}_x K - J_3 K_p$ (equation `(3.1)` of Theorem 3.2). -/
def invI15 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  invI4 f z * totalDeriv f (invK f) z - invJ3 f z * partialP (invK f) z

theorem invI15_def (f : Jet2 → ℝ) (z : Jet2) :
    invI15 f z = invI4 f z * totalDeriv f (invK f) z - invJ3 f z * partialP (invK f) z := rfl

/-- Auxiliary coefficient $Q = -\frac{I_1 I_7 + 3 J_3^2 I_{5_p} + 3 J_{3_u} -
3 J_3 I_4 \hat{D}_x I_5}{3 J_3}$ appearing in $\pi'^1$ and Proposition 4.1. -/
def invQ (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  -(invI1 f z * invI7 f z + 3 * invJ3 f z ^ 2 * partialP (invI5 f) z +
    3 * partialU (invJ3 f) z - 3 * invJ3 f z * invI4 f z * totalDeriv f (invI5 f) z) /
    (3 * invJ3 f z)

theorem invQ_def (f : Jet2 → ℝ) (z : Jet2) :
    invQ f z =
      -(invI1 f z * invI7 f z + 3 * invJ3 f z ^ 2 * partialP (invI5 f) z +
        3 * partialU (invJ3 f) z - 3 * invJ3 f z * invI4 f z * totalDeriv f (invI5 f) z) /
        (3 * invJ3 f z) := rfl

/-! ### 6. Canonical forms `L_{5;1}` and `L_{4;1}` from Table 1 -/

/-- Right-hand side $\bar{f}(x, u, p, q) = s p + u$ of the canonical form $L_{5;1}$
(Table 1, admitting a five-dimensional Lie symmetry algebra). -/
def canonicalL51 (s : ℝ) (z : Jet2) : ℝ :=
  s * pCoord z + uCoord z

theorem canonicalL51_def (s : ℝ) (z : Jet2) :
    canonicalL51 s z = s * pCoord z + uCoord z := rfl

/-- Right-hand side $\bar{f}(x, u, p, q) = a(x)^3 u$ of the canonical form $L_{4;1}$
(Table 1, admitting a four-dimensional Lie symmetry algebra). -/
def canonicalL41 (a : ℝ → ℝ) (z : Jet2) : ℝ :=
  a (xCoord z) ^ 3 * uCoord z

theorem canonicalL41_def (a : ℝ → ℝ) (z : Jet2) :
    canonicalL41 a z = a (xCoord z) ^ 3 * uCoord z := rfl

/-- Non-degeneracy and non-constancy condition on `a : ℝ → ℝ` for the canonical form $L_{4;1}$:
$a(x) \neq 0$ and $\left(\frac{2 a a'' - 3 a'^2}{a^4}\right)_x \neq 0$ (Table 1 & Theorem 3.2). -/
def IsAdmissibleL41Coeff (a : ℝ → ℝ) (x : ℝ) : Prop :=
  a x ≠ 0 ∧
  deriv (fun t ↦ (2 * a t * deriv (deriv a) t - 3 * deriv a t ^ 2) / a t ^ 4) x ≠ 0

end Papers.arxiv_2605_06704
