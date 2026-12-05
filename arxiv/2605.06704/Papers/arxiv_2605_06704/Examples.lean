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

public import Papers.arxiv_2605_06704.ContactConstruction
public import Papers.arxiv_2605_06704.PointEquivalence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples and Non-Point-Linearizability Remarks

This module formalizes Section 4 examples and remarks (Examples 4.3 and 4.5, Remarks 4.4 and 4.6)
of Abuloha, Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`):

1. **Example 4.3 (`(4.15)` / `nn2`) and Remark 4.4**:
   - The nonlinear third-order ODE $u''' = \alpha u''^2 / u'$ (`example43RHS α`) on
     `example43Domain = {z | 0 < pCoord z ∧ qCoord z ≠ 0}` with $2\alpha^3 - 9\alpha^2 + 9\alpha
     \neq 0$ satisfies all invariant criteria of Theorem 3.1 (`example43_invariants`) with
     $s = K = (3\alpha^2 - 9\alpha + 9) / (2\alpha^3 - 9\alpha^2 + 9\alpha)^{2/3}$.
   - Steps 1–3 (`example43A1`, `example43Phi`, `example43Psi`, `example43Chi`) solve Proposition 4.1
     (`example43_pde_solution`) and construct a contact equivalence to $L_{5;1}$
     (`example43_contact_equiv`), while `remark44_not_point_linearizable` proves $I_4 = J_{3_q}
     \neq 0$ and rules out point equivalence (`IsPointEquivOn`, via `PointEquivalence`) to
     $L_{5;1}$ on any subset of `example43Domain`.
2. **Example 4.5 (`(4.29)`) and Remark 4.6**:
   - The nonlinear third-order ODE $u''' = -x u'^4 u''^3 + u u'^3 u''^3$ (`example45RHS`) on
     `example45Domain = {z | pCoord z ≠ 0 ∧ qCoord z ≠ 0}` satisfies all invariant criteria of
     Theorem 3.2 (`example45_invariants`) with $K = -3/p^4$ and $\hat{D}_x K = 12q/p^5 \neq 0$.
   - Steps 1–5 (`example45H`, `example45B`, `example45A1`, `example45Phi`, `example45Psi`,
     `example45Chi`) solve Proposition 4.2 with $\bar{a}(\bar{x}) = \bar{x}$
     (`example45_pde_solution`) and construct a contact equivalence to $L_{4;1}$
     (`example45_contact_equiv`), while `remark46_not_point_linearizable` proves $I_4 = J_{3_q}
     = -p \neq 0$ and rules out point equivalence (`IsPointEquivOn`, via `PointEquivalence`) to
     $L_{4;1}$ on any subset of `example45Domain`.

## Main declarations

- `Papers.arxiv_2605_06704.example43RHS`, `Papers.arxiv_2605_06704.example43Domain`,
  `Papers.arxiv_2605_06704.example43Param`, `Papers.arxiv_2605_06704.example43_invariants`,
  `Papers.arxiv_2605_06704.example43_pde_solution`,
  `Papers.arxiv_2605_06704.example43_contact_equiv`,
  `Papers.arxiv_2605_06704.remark44_not_point_linearizable`
- `Papers.arxiv_2605_06704.example45RHS`, `Papers.arxiv_2605_06704.example45Domain`,
  `Papers.arxiv_2605_06704.example45_invariants`,
  `Papers.arxiv_2605_06704.example45_pde_solution`,
  `Papers.arxiv_2605_06704.example45_contact_equiv`,
  `Papers.arxiv_2605_06704.remark46_not_point_linearizable`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Example 4.3, Remark 4.4, Example 4.5, Remark 4.6 (lines 879–938).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Topology
open scoped ContDiff Topology

/-! ### 1. Differential calculus helpers on `Jet2` and `Jet1` -/

private theorem mkJet1_eq (x u p : ℝ) : mkJet1 x u p = ![x, u, p] := rfl
private theorem projJet1_eq (z : Jet2) :
    projJet1 z = mkJet1 (xCoord z) (uCoord z) (pCoord z) := rfl
private theorem isAdmissibleL41Coeff_eq (a : ℝ → ℝ) (x : ℝ) :
    IsAdmissibleL41Coeff a x ↔
      a x ≠ 0 ∧
      deriv (fun t ↦ (2 * a t * deriv (deriv a) t - 3 * deriv a t ^ 2) / a t ^ 4) x ≠ 0 :=
  Iff.rfl

private theorem jet2Partial_congr_open {U : Set Jet2} (hU : IsOpen U) {z : Jet2} (hz : z ∈ U)
    {g g₀ : Jet2 → ℝ} (heq : ∀ y ∈ U, g y = g₀ y) (i : Fin 4) :
    jet2Partial i g z = jet2Partial i g₀ z :=
  jet2Partial_congr_nhds_jet (eventuallyEq_of_mem (hU.mem_nhds hz) heq)

private theorem totalDeriv_congr_open {U : Set Jet2} (hU : IsOpen U) {z : Jet2} (hz : z ∈ U)
    {f g g₀ : Jet2 → ℝ} (heq : ∀ y ∈ U, g y = g₀ y) :
    totalDeriv f g z = totalDeriv f g₀ z :=
  totalDeriv_congr_nhds (eventuallyEq_of_mem (hU.mem_nhds hz) heq)

private theorem contDiff_jet2_coord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Jet2 ↦ z i) :=
  contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i

private theorem contDiff_jet1_coord (i : Fin 3) : ContDiff ℝ ∞ (fun w : Jet1 ↦ w i) :=
  contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i

private theorem contDiff_xCoord : ContDiff ℝ ∞ xCoord := contDiff_jet2_coord 0
private theorem contDiff_uCoord : ContDiff ℝ ∞ uCoord := contDiff_jet2_coord 1
private theorem contDiff_pCoord : ContDiff ℝ ∞ pCoord := contDiff_jet2_coord 2
private theorem contDiff_qCoord : ContDiff ℝ ∞ qCoord := contDiff_jet2_coord 3

private theorem jet2PartialDiffAt_const (i : Fin 4) (c : ℝ) (z : Jet2) :
    Jet2PartialDiffAt i (fun _ ↦ c) z :=
  differentiableAt_const c

private theorem jet2PartialDiffAt_coord (i j : Fin 4) (z : Jet2) :
    Jet2PartialDiffAt i (fun y ↦ y j) z := by
  by_cases hji : j = i
  · subst hji
    have hline : (fun t : ℝ ↦ jet2Line z j t j) = fun t ↦ z j + t := by funext t; simp
    change DifferentiableAt ℝ (fun t : ℝ ↦ jet2Line z j t j) 0
    rw [hline]; exact (differentiableAt_id.const_add (z j))
  · have hline : (fun t : ℝ ↦ jet2Line z i t j) = fun _ ↦ z j := by funext t; simp [hji]
    change DifferentiableAt ℝ (fun t : ℝ ↦ jet2Line z i t j) 0
    rw [hline]; exact differentiableAt_const (z j)

private theorem jet2PartialDiffAt_xCoord (i : Fin 4) (z : Jet2) : Jet2PartialDiffAt i xCoord z :=
  jet2PartialDiffAt_coord i 0 z
private theorem jet2PartialDiffAt_uCoord (i : Fin 4) (z : Jet2) : Jet2PartialDiffAt i uCoord z :=
  jet2PartialDiffAt_coord i 1 z
private theorem jet2PartialDiffAt_pCoord (i : Fin 4) (z : Jet2) : Jet2PartialDiffAt i pCoord z :=
  jet2PartialDiffAt_coord i 2 z
private theorem jet2PartialDiffAt_qCoord (i : Fin 4) (z : Jet2) : Jet2PartialDiffAt i qCoord z :=
  jet2PartialDiffAt_coord i 3 z

private theorem Jet2PartialDiffAt.add {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) :
    Jet2PartialDiffAt i (fun y ↦ g₁ y + g₂ y) z :=
  DifferentiableAt.add h₁ h₂

private theorem Jet2PartialDiffAt.sub {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) :
    Jet2PartialDiffAt i (fun y ↦ g₁ y - g₂ y) z :=
  DifferentiableAt.sub h₁ h₂

private theorem Jet2PartialDiffAt.neg {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (h : Jet2PartialDiffAt i g z) :
    Jet2PartialDiffAt i (fun y ↦ -g y) z :=
  DifferentiableAt.neg h

private theorem Jet2PartialDiffAt.const_mul {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2} (c : ℝ)
    (h : Jet2PartialDiffAt i g z) :
    Jet2PartialDiffAt i (fun y ↦ c * g y) z :=
  DifferentiableAt.const_mul h c

private theorem Jet2PartialDiffAt.mul {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) :
    Jet2PartialDiffAt i (fun y ↦ g₁ y * g₂ y) z :=
  DifferentiableAt.mul h₁ h₂

private theorem Jet2PartialDiffAt.pow {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (h : Jet2PartialDiffAt i g z) (n : ℕ) :
    Jet2PartialDiffAt i (fun y ↦ g y ^ n) z :=
  DifferentiableAt.pow h n

private theorem Jet2PartialDiffAt.div {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) (hne : g₂ z ≠ 0) :
    Jet2PartialDiffAt i (fun y ↦ g₁ y / g₂ y) z :=
  DifferentiableAt.div h₁ h₂ (by simpa only [jet2Line_zero] using hne)

private theorem Jet2PartialDiffAt.rpow_const {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (h : Jet2PartialDiffAt i g z) (hne : g z ≠ 0) (r : ℝ) :
    Jet2PartialDiffAt i (fun y ↦ g y ^ r) z :=
  DifferentiableAt.rpow_const h (Or.inl (by simpa only [jet2Line_zero] using hne))

private theorem jet2Partial_xCoord (i : Fin 4) (z : Jet2) :
    jet2Partial i xCoord z = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · subst hi; exact jet2Partial_coord_self 0 z
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact jet2Partial_coord_of_ne (Ne.symm hi) z

private theorem jet2Partial_uCoord (i : Fin 4) (z : Jet2) :
    jet2Partial i uCoord z = if i = 1 then 1 else 0 := by
  by_cases hi : i = 1
  · subst hi; exact jet2Partial_coord_self 1 z
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact jet2Partial_coord_of_ne (Ne.symm hi) z

private theorem jet2Partial_pCoord (i : Fin 4) (z : Jet2) :
    jet2Partial i pCoord z = if i = 2 then 1 else 0 := by
  by_cases hi : i = 2
  · subst hi; exact jet2Partial_coord_self 2 z
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact jet2Partial_coord_of_ne (Ne.symm hi) z

private theorem jet2Partial_qCoord (i : Fin 4) (z : Jet2) :
    jet2Partial i qCoord z = if i = 3 then 1 else 0 := by
  by_cases hi : i = 3
  · subst hi; exact jet2Partial_coord_self 3 z
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact jet2Partial_coord_of_ne (Ne.symm hi) z

private theorem jet2Partial_pow {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (h : Jet2PartialDiffAt i g z) (n : ℕ) :
    jet2Partial i (fun y ↦ g y ^ n) z = n * g z ^ (n - 1) * jet2Partial i g z := by
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  simpa only [jet2Line_zero] using (h.hasDerivAt.fun_pow n).deriv

private theorem jet2Partial_div {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : Jet2PartialDiffAt i g₁ z) (h₂ : Jet2PartialDiffAt i g₂ z) (hne : g₂ z ≠ 0) :
    jet2Partial i (fun y ↦ g₁ y / g₂ y) z =
      (jet2Partial i g₁ z * g₂ z - g₁ z * jet2Partial i g₂ z) / g₂ z ^ 2 := by
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  have hne0 : g₂ (jet2Line z i 0) ≠ 0 := by simpa only [jet2Line_zero] using hne
  simpa only [jet2Line_zero] using (h₁.hasDerivAt.fun_div h₂.hasDerivAt hne0).deriv

private theorem jet2Partial_rpow_const {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (h : Jet2PartialDiffAt i g z) (hne : g z ≠ 0) (r : ℝ) :
    jet2Partial i (fun y ↦ g y ^ r) z = r * g z ^ (r - 1) * jet2Partial i g z := by
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  have hne0 : g (jet2Line z i 0) ≠ 0 := by simpa only [jet2Line_zero] using hne
  have hd := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hne0)).comp (0 : ℝ) h.hasDerivAt
  simpa only [jet2Line_zero, Function.comp_def] using hd.deriv

private theorem jet2Partial_log {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (h : Jet2PartialDiffAt i g z) (hne : g z ≠ 0) :
    jet2Partial i (fun y ↦ Real.log (g y)) z = jet2Partial i g z / g z := by
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  have hne0 : g (jet2Line z i 0) ≠ 0 := by simpa only [jet2Line_zero] using hne
  simpa only [jet2Line_zero] using (h.hasDerivAt.log hne0).deriv

/-! ### 2. Example 4.3 (`u''' = α u''^2 / u'`) and Remark 4.4 -/

/-- Right-hand side $f(x, u, p, q) = \alpha q^2 / p$ of Example 4.3 (`(4.15)` / `nn2`). -/
def example43RHS (α : ℝ) (z : Jet2) : ℝ :=
  α * qCoord z ^ 2 / pCoord z

/-- Regular domain $\{p > 0,\, q \neq 0\} \subset J^2$ for Example 4.3. -/
def example43Domain : Set Jet2 :=
  {z : Jet2 | 0 < pCoord z ∧ qCoord z ≠ 0}

/-- Canonical-form parameter $s = (3\alpha^2 - 9\alpha + 9)/(2\alpha^3 - 9\alpha^2 + 9\alpha)^{2/3}$
of Example 4.3. -/
def example43Param (α : ℝ) : ℝ :=
  (3 * α ^ 2 - 9 * α + 9) / realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 2

theorem isOpen_example43Domain : IsOpen example43Domain :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter
    (isOpen_ne_fun (continuous_apply 3) continuous_const)

theorem contDiffOn_example43RHS (α : ℝ) :
    ContDiffOn ℝ ∞ (example43RHS α) example43Domain :=
  (contDiff_const.mul (contDiff_qCoord.pow 2)).contDiffOn.div contDiff_pCoord.contDiffOn
    fun _ hz ↦ hz.1.ne'

private theorem example43RHS_partials (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    partialX (example43RHS α) z = 0 ∧
    partialU (example43RHS α) z = 0 ∧
    partialP (example43RHS α) z = -α * qCoord z ^ 2 / pCoord z ^ 2 ∧
    partialQ (example43RHS α) z = 2 * α * qCoord z / pCoord z := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have heq : example43RHS α = fun y ↦ α * qCoord y ^ 2 / pCoord y := rfl
  have hstep : ∀ i : Fin 4, jet2Partial i (example43RHS α) z =
      (2 * α * qCoord z * (if i = 3 then 1 else 0) * pCoord z -
        α * qCoord z ^ 2 * (if i = 2 then 1 else 0)) / pCoord z ^ 2 := fun i ↦ by
    rw [heq, jet2Partial_div
      (((jet2PartialDiffAt_qCoord i z).pow 2).const_mul α) (jet2PartialDiffAt_pCoord i z) hp,
      jet2Partial_const_mul, jet2Partial_pow (jet2PartialDiffAt_qCoord i z) 2,
      jet2Partial_pCoord, jet2Partial_qCoord]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp
  · rw [partialQ_def, hstep 3]; simp; field_simp

theorem invI1_example43 (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    invI1 (example43RHS α) z = -2 * α * qCoord z / pCoord z := by
  rw [invI1_def, (example43RHS_partials α hz).2.2.2]
  ring

private theorem invI1_example43_partials (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    partialX (invI1 (example43RHS α)) z = 0 ∧
    partialU (invI1 (example43RHS α)) z = 0 ∧
    partialP (invI1 (example43RHS α)) z = 2 * α * qCoord z / pCoord z ^ 2 ∧
    partialQ (invI1 (example43RHS α)) z = -2 * α / pCoord z := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hstep : ∀ i : Fin 4, jet2Partial i (invI1 (example43RHS α)) z =
      (-2 * α * (if i = 3 then 1 else 0) * pCoord z -
        (-2 * α * qCoord z) * (if i = 2 then 1 else 0)) / pCoord z ^ 2 := fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI1_example43 α hy) i,
      jet2Partial_div ((jet2PartialDiffAt_qCoord i z).const_mul (-2 * α))
        (jet2PartialDiffAt_pCoord i z) hp,
      jet2Partial_const_mul, jet2Partial_pCoord, jet2Partial_qCoord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp
  · rw [partialQ_def, hstep 3]; simp; field_simp

theorem invI2_example43 (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    invI2 (example43RHS α) z = -α * qCoord z ^ 2 * (2 * α - 3) / (9 * pCoord z ^ 2) := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  obtain ⟨hx1, hu1, hp1, hq1⟩ := invI1_example43_partials α hz
  rw [invI2_def, invI1_example43 α hz, (example43RHS_partials α hz).2.2.1, totalDeriv_def,
    hx1, hu1, hp1, hq1, example43RHS]
  field_simp
  ring

private theorem invI2_example43_partials (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    partialX (invI2 (example43RHS α)) z = 0 ∧
    partialU (invI2 (example43RHS α)) z = 0 ∧
    partialP (invI2 (example43RHS α)) z =
      2 * α * qCoord z ^ 2 * (2 * α - 3) / (9 * pCoord z ^ 3) ∧
    partialQ (invI2 (example43RHS α)) z =
      -2 * α * qCoord z * (2 * α - 3) / (9 * pCoord z ^ 2) := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hrew : (fun y ↦ -α * qCoord y ^ 2 * (2 * α - 3) / (9 * pCoord y ^ 2)) =
      fun y ↦ (-α * (2 * α - 3)) * qCoord y ^ 2 / (9 * pCoord y ^ 2) := by
    funext y; ring
  have hstep : ∀ i : Fin 4, jet2Partial i (invI2 (example43RHS α)) z =
      ((-2 * α * qCoord z * (2 * α - 3) * (if i = 3 then 1 else 0)) * (9 * pCoord z ^ 2) -
        (-α * qCoord z ^ 2 * (2 * α - 3)) * (18 * pCoord z * (if i = 2 then 1 else 0))) /
        (9 * pCoord z ^ 2) ^ 2 := fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI2_example43 α hy) i,
      hrew, jet2Partial_div
        (((jet2PartialDiffAt_qCoord i z).pow 2).const_mul (-α * (2 * α - 3)))
        (((jet2PartialDiffAt_pCoord i z).pow 2).const_mul 9) (mul_ne_zero (by norm_num)
          (pow_ne_zero 2 hp)),
      jet2Partial_const_mul, jet2Partial_const_mul,
      jet2Partial_pow (jet2PartialDiffAt_qCoord i z) 2,
      jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 2,
      jet2Partial_pCoord, jet2Partial_qCoord]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp; field_simp; ring
  · rw [partialQ_def, hstep 3]; simp; field_simp

theorem invI3_example43 (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    invI3 (example43RHS α) z =
      (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z ^ 3 / (27 * pCoord z ^ 3) := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  obtain ⟨hx2, hu2, hp2, hq2⟩ := invI2_example43_partials α hz
  rw [invI3_def, invI1_example43 α hz, invI2_example43 α hz, (example43RHS_partials α hz).2.1,
    totalDeriv_def, hx2, hu2, hp2, hq2, example43RHS]
  field_simp
  ring

theorem invJ3_example43 (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    invJ3 (example43RHS α) z =
      realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z / (3 * pCoord z) := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  rw [invJ3_def, invI3_example43 α hz]
  have hcube : (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z ^ 3 / (27 * pCoord z ^ 3) =
      (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z / (3 * pCoord z)) ^ 3 := by
    rw [div_pow, mul_pow, mul_pow, realCbrt_pow_three]
    ring
  rw [hcube, realCbrt_pow_three_left]

private theorem invJ3_example43_partials (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    partialX (invJ3 (example43RHS α)) z = 0 ∧
    partialU (invJ3 (example43RHS α)) z = 0 ∧
    partialP (invJ3 (example43RHS α)) z =
      -realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z / (3 * pCoord z ^ 2) ∧
    partialQ (invJ3 (example43RHS α)) z =
      realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) / (3 * pCoord z) := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hstep : ∀ i : Fin 4, jet2Partial i (invJ3 (example43RHS α)) z =
      ((realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * (if i = 3 then 1 else 0)) * (3 * pCoord z) -
        (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z) *
          (3 * (if i = 2 then 1 else 0))) / (3 * pCoord z) ^ 2 := fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invJ3_example43 α hy) i,
      jet2Partial_div ((jet2PartialDiffAt_qCoord i z).const_mul _)
        ((jet2PartialDiffAt_pCoord i z).const_mul 3) (mul_ne_zero (by norm_num) hp),
      jet2Partial_const_mul, jet2Partial_const_mul, jet2Partial_pCoord, jet2Partial_qCoord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C
    simp; field_simp
  · rw [partialQ_def, hstep 3]
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C
    simp; field_simp

theorem invI4_example43 (α : ℝ) {z : Jet2} (hz : z ∈ example43Domain) :
    invI4 (example43RHS α) z = realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) / (3 * pCoord z) := by
  rw [invI4_def, (invJ3_example43_partials α hz).2.2.2]

theorem invI5_example43 (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    invI5 (example43RHS α) z = (α - 3) / realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hq : qCoord z ≠ 0 := hz.2
  have hc : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ≠ 0 :=
    (realCbrt_eq_zero_iff _).not.mpr hα
  obtain ⟨hjx, hju, hjp, hjq⟩ := invJ3_example43_partials α hz
  rw [invI5_def, invI1_example43 α hz, invJ3_example43 α hz, totalDeriv_def, hjx, hju, hjp, hjq,
    example43RHS]
  generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
  field_simp
  ring

private theorem invI5_example43_const_derivs (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    (∀ i : Fin 4, jet2Partial i (invI5 (example43RHS α)) z = 0) ∧
    totalDeriv (example43RHS α) (invI5 (example43RHS α)) z = 0 :=
  ⟨fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI5_example43 α hα hy) i,
      jet2Partial_const],
   by rw [totalDeriv_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI5_example43 α hα hy),
      totalDeriv_const]⟩

theorem invI7_example43 (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    invI7 (example43RHS α) z = 0 := by
  rw [invI7_def, partialQ_def, (invI5_example43_const_derivs α hα hz).1 3]
  ring

theorem invK_example43 (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    invK (example43RHS α) z = example43Param α := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hq : qCoord z ≠ 0 := hz.2
  have hc : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ≠ 0 :=
    (realCbrt_eq_zero_iff _).not.mpr hα
  rw [invK_def, invI9_def, (invI5_example43_const_derivs α hα hz).2, invI2_example43 α hz,
    invJ3_example43 α hz, invI5_example43 α hα hz, example43Param]
  generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
  field_simp
  ring

theorem invQ_example43 (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    invQ (example43RHS α) z = 0 := by
  obtain ⟨hp5, htd5⟩ := invI5_example43_const_derivs α hα hz
  rw [invQ_def, invI7_example43 α hα hz, partialP_def, hp5 2,
    (invJ3_example43_partials α hz).2.1, htd5]
  simp

/-- Verification of all Cartan invariant evaluations and Theorem 3.1 conditions for Example 4.3
($u''' = \alpha u''^2 / u'$) on `example43Domain` with $2\alpha^3 - 9\alpha^2 + 9\alpha \neq 0$. -/
theorem example43_invariants (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    invI1 (example43RHS α) z = -2 * α * qCoord z / pCoord z ∧
    invI2 (example43RHS α) z = -α * qCoord z ^ 2 * (2 * α - 3) / (9 * pCoord z ^ 2) ∧
    invI3 (example43RHS α) z =
      (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z ^ 3 / (27 * pCoord z ^ 3) ∧
    invI3 (example43RHS α) z ≠ 0 ∧
    invJ3 (example43RHS α) z =
      realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z / (3 * pCoord z) ∧
    invI4 (example43RHS α) z =
      realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) / (3 * pCoord z) ∧
    invI5 (example43RHS α) z = (α - 3) / realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ∧
    invI6 (example43RHS α) z = 0 ∧
    invI7 (example43RHS α) z = 0 ∧
    invI8 (example43RHS α) z = 0 ∧
    invI9 (example43RHS α) z = (3 * α ^ 2 - 9 * α + 9) * qCoord z ^ 2 / (9 * pCoord z ^ 2) ∧
    invI10 (example43RHS α) z = 0 ∧
    invI11 (example43RHS α) z = 0 ∧
    invI12 (example43RHS α) z = 0 ∧
    invK (example43RHS α) z = example43Param α ∧
    invQ (example43RHS α) z = 0 ∧
    partialX (invK (example43RHS α)) z = 0 ∧
    partialU (invK (example43RHS α)) z = 0 ∧
    partialP (invK (example43RHS α)) z = 0 ∧
    partialQ (invK (example43RHS α)) z = 0 := by
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hq : qCoord z ≠ 0 := hz.2
  have hc : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ≠ 0 :=
    (realCbrt_eq_zero_iff _).not.mpr hα
  obtain ⟨hp5, htd5⟩ := invI5_example43_const_derivs α hα hz
  have hi3ne : invI3 (example43RHS α) z ≠ 0 := by
    rw [invI3_example43 α hz]
    exact div_ne_zero (mul_ne_zero hα (pow_ne_zero 3 hq))
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp))
  have hi6 : invI6 (example43RHS α) z = 0 := by
    rw [invI6_def, invI4_example43 α hz, invI1_example43 α hz,
      (invI1_example43_partials α hz).2.2.2, invJ3_example43 α hz,
      (invJ3_example43_partials α hz).2.2.1, invI5_example43 α hα hz]
    field_simp
    ring
  have hi8 : invI8 (example43RHS α) z = 0 := by
    rw [invI8_def, partialQ_def,
      jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI4_example43 α hy) 3,
      jet2Partial_div (jet2PartialDiffAt_const 3 _ z)
        ((jet2PartialDiffAt_pCoord 3 z).const_mul 3) (mul_ne_zero (by norm_num) hp),
      jet2Partial_const, jet2Partial_const_mul, jet2Partial_pCoord]
    simp
  have hi9 : invI9 (example43RHS α) z =
      (3 * α ^ 2 - 9 * α + 9) * qCoord z ^ 2 / (9 * pCoord z ^ 2) := by
    rw [invI9_def, htd5, invI2_example43 α hz, invJ3_example43 α hz, invI5_example43 α hα hz]
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp
    ring
  have htd7 : totalDeriv (example43RHS α) (invI7 (example43RHS α)) z = 0 := by
    rw [totalDeriv_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI7_example43 α hα hy),
      totalDeriv_const]
  have hp7 : partialP (invI7 (example43RHS α)) z = 0 := by
    rw [partialP_def,
      jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI7_example43 α hα hy) 2,
      jet2Partial_const]
  have hu43 : partialU (fun y ↦ invI4 (example43RHS α) y / invJ3 (example43RHS α) y) z = 0 := by
    rw [partialU_def, jet2Partial_congr_open isOpen_example43Domain hz
      (fun y hy ↦ by rw [invI4_example43 α hy, invJ3_example43 α hy]) 1,
      jet2Partial_div
        ((jet2PartialDiffAt_const 1 (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)) z).div
          ((jet2PartialDiffAt_pCoord 1 z).const_mul 3) (mul_ne_zero (by norm_num) hp))
        (((jet2PartialDiffAt_qCoord 1 z).const_mul
            (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α))).div
          ((jet2PartialDiffAt_pCoord 1 z).const_mul 3) (mul_ne_zero (by norm_num) hp))
        (div_ne_zero (mul_ne_zero hc hq) (mul_ne_zero (by norm_num) hp)),
      jet2Partial_div (jet2PartialDiffAt_const 1 _ z)
        ((jet2PartialDiffAt_pCoord 1 z).const_mul 3) (mul_ne_zero (by norm_num) hp),
      jet2Partial_div ((jet2PartialDiffAt_qCoord 1 z).const_mul _)
        ((jet2PartialDiffAt_pCoord 1 z).const_mul 3) (mul_ne_zero (by norm_num) hp),
      jet2Partial_const, jet2Partial_const_mul,
      jet2Partial_const_mul, jet2Partial_pCoord, jet2Partial_qCoord]
    simp
  have hi10 : invI10 (example43RHS α) z = 0 := by rw [invI10_def, htd7, hp7, hu43]; ring
  have hi11 : invI11 (example43RHS α) z = 0 := by
    rw [invI11_def, (invJ3_example43_partials α hz).2.1, htd7]; ring
  have htd4 : totalDeriv (example43RHS α) (invI4 (example43RHS α)) z =
      -realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * qCoord z / (3 * pCoord z ^ 2) := by
    rw [totalDeriv_congr_open isOpen_example43Domain hz (fun _ hy ↦ invI4_example43 α hy),
      totalDeriv_def]
    have h4p : ∀ i : Fin 4, jet2Partial i
        (fun y ↦ realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) / (3 * pCoord y)) z =
        -(realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * (3 * (if i = 2 then 1 else 0))) /
          (3 * pCoord z) ^ 2 := fun i ↦ by
      rw [jet2Partial_div (jet2PartialDiffAt_const i _ z)
        ((jet2PartialDiffAt_pCoord i z).const_mul 3) (mul_ne_zero (by norm_num) hp),
        jet2Partial_const, jet2Partial_const_mul, jet2Partial_pCoord]
      ring
    rw [partialX_def, partialU_def, partialP_def, partialQ_def, h4p 0, h4p 1, h4p 2, h4p 3]
    simp; field_simp
  have hu13 : partialU (fun y ↦ invI1 (example43RHS α) y / invJ3 (example43RHS α) y) z = 0 := by
    rw [partialU_def, jet2Partial_congr_open isOpen_example43Domain hz
      (fun y hy ↦ by rw [invI1_example43 α hy, invJ3_example43 α hy]) 1,
      jet2Partial_div
        (((jet2PartialDiffAt_qCoord 1 z).const_mul (-2 * α)).div
          (jet2PartialDiffAt_pCoord 1 z) hp)
        (((jet2PartialDiffAt_qCoord 1 z).const_mul
            (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α))).div
          ((jet2PartialDiffAt_pCoord 1 z).const_mul 3) (mul_ne_zero (by norm_num) hp))
        (div_ne_zero (mul_ne_zero hc hq) (mul_ne_zero (by norm_num) hp)),
      jet2Partial_div ((jet2PartialDiffAt_qCoord 1 z).const_mul (-2 * α))
        (jet2PartialDiffAt_pCoord 1 z) hp,
      jet2Partial_div ((jet2PartialDiffAt_qCoord 1 z).const_mul _)
        ((jet2PartialDiffAt_pCoord 1 z).const_mul 3) (mul_ne_zero (by norm_num) hp),
      jet2Partial_const_mul, jet2Partial_const_mul,
      jet2Partial_const_mul, jet2Partial_pCoord, jet2Partial_qCoord]
    simp
  have hi12 : invI12 (example43RHS α) z = 0 := by
    rw [invI12_def, invI1_example43 α hz, invI2_example43 α hz, invJ3_example43 α hz,
      invI4_example43 α hz, invI5_example43 α hα hz, invI7_example43 α hα hz,
      htd5, partialP_def, hp5 2, partialU_def, hp5 1, htd4,
      (invI2_example43_partials α hz).2.2.1, hu13]
    have hc3 : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 3 = 2 * α ^ 3 - 9 * α ^ 2 + 9 * α :=
      realCbrt_pow_three _
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc hc3 ⊢
    field_simp
    linear_combination (-162 * C * qCoord z ^ 3) * hc3
  have hk_const : ∀ i : Fin 4, jet2Partial i (invK (example43RHS α)) z = 0 := fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example43Domain hz (fun _ hy ↦ invK_example43 α hα hy) i,
      jet2Partial_const]
  exact ⟨invI1_example43 α hz, invI2_example43 α hz, invI3_example43 α hz, hi3ne,
    invJ3_example43 α hz, invI4_example43 α hz, invI5_example43 α hα hz, hi6,
    invI7_example43 α hα hz, hi8, hi9, hi10, hi11, hi12, invK_example43 α hα hz,
    invQ_example43 α hα hz, by rw [partialX_def]; exact hk_const 0,
    by rw [partialU_def]; exact hk_const 1, by rw [partialP_def]; exact hk_const 2,
    by rw [partialQ_def]; exact hk_const 3⟩

/-- Auxiliary function $a_1(x, u, p) = p^{\alpha/3 - 1}$ from Step 1 of Example 4.3. -/
def example43A1 (α : ℝ) (w : Jet1) : ℝ :=
  w 2 ^ (α / 3 - 1)

/-- Contact coordinate $\varphi(x, u, p) = -\frac{1}{3}(2\alpha^3 - 9\alpha^2 + 9\alpha)^{1/3}
\ln p$ from Step 2 of Example 4.3. -/
def example43Phi (α : ℝ) (w : Jet1) : ℝ :=
  -(1 / 3) * realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) * Real.log (w 2)

/-- Contact coordinate $\psi(x, u, p) = (u - x p) p^{\alpha/3 - 1}$ from Step 3 of Example 4.3. -/
def example43Psi (α : ℝ) (w : Jet1) : ℝ :=
  (w 1 - w 0 * w 2) * w 2 ^ (α / 3 - 1)

/-- Contact coordinate $\chi(x, u, p) = \frac{\alpha p x - \alpha u + 3u}{(2\alpha^3 - 9\alpha^2
+ 9\alpha)^{1/3}} p^{\alpha/3 - 1}$ from Step 3 of Example 4.3. -/
def example43Chi (α : ℝ) (w : Jet1) : ℝ :=
  ((α * w 2 * w 0 - α * w 1 + 3 * w 1) / realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)) *
    w 2 ^ (α / 3 - 1)

/-- Prolonged coordinate $\eta = \hat{D}_x \chi / \hat{D}_x \varphi$ for Example 4.3. -/
def example43Eta (α : ℝ) (z : Jet2) : ℝ :=
  -((9 * pCoord z ^ 2 + (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * qCoord z) /
      (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 2 * qCoord z)) *
    pCoord z ^ (α / 3 - 1)

private theorem example43_partials_step123 (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z : Jet2} (hz : z ∈ example43Domain) :
    let a₁ : Jet2 → ℝ := fun y ↦ example43A1 α (projJet1 y)
    let φ : Jet2 → ℝ := fun y ↦ example43Phi α (projJet1 y)
    let ψ : Jet2 → ℝ := fun y ↦ example43Psi α (projJet1 y)
    let χ : Jet2 → ℝ := fun y ↦ example43Chi α (projJet1 y)
    let η := example43Eta α
    let C := realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)
    partialQ a₁ z = 0 ∧ partialQ φ z = 0 ∧ partialQ ψ z = 0 ∧ partialQ χ z = 0 ∧
    partialX a₁ z = 0 ∧ partialU a₁ z = 0 ∧
    partialP a₁ z = (α - 3) / (3 * pCoord z) * a₁ z ∧
    partialX φ z = 0 ∧ partialU φ z = 0 ∧ partialP φ z = -C / (3 * pCoord z) ∧
    partialX ψ z = -pCoord z * a₁ z ∧ partialU ψ z = a₁ z ∧
    partialP ψ z = (-α * pCoord z * xCoord z + (α - 3) * uCoord z) / (3 * pCoord z) * a₁ z ∧
    partialX χ z = α * pCoord z / C * a₁ z ∧
    partialU χ z = -(α - 3) / C * a₁ z ∧
    partialP χ z = (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) /
      (3 * pCoord z * C) * a₁ z ∧
    partialX η z = -(α ^ 2 * pCoord z / C ^ 2) * a₁ z ∧
    partialU η z = ((α - 3) ^ 2 / C ^ 2) * a₁ z ∧
    partialP η z = (-3 * (α + 3) * pCoord z / (C ^ 2 * qCoord z) -
      α ^ 3 * xCoord z / (3 * C ^ 2) +
      (α - 3) ^ 3 * uCoord z / (3 * C ^ 2 * pCoord z)) * a₁ z ∧
    partialQ η z = 9 * pCoord z ^ 2 / (C ^ 2 * qCoord z ^ 2) * a₁ z := by
  intro a₁ φ ψ χ η C
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hq : qCoord z ≠ 0 := hz.2
  have hc : C ≠ 0 := (realCbrt_eq_zero_iff _).not.mpr hα
  have hrpow : pCoord z ^ (α / 3 - 1 - 1) = pCoord z ^ (α / 3 - 1) / pCoord z := by
    rw [Real.rpow_sub hz.1, Real.rpow_one]
  have ha₁_def : a₁ = fun y ↦ pCoord y ^ (α / 3 - 1) := rfl
  have hφ_def : φ = fun y ↦ -(1 / 3) * C * Real.log (pCoord y) := rfl
  have hψ_def : ψ = fun y ↦ (uCoord y - xCoord y * pCoord y) * a₁ y := rfl
  have hχ_def : χ = fun y ↦
      ((α * pCoord y * xCoord y - α * uCoord y + 3 * uCoord y) / C) * a₁ y := rfl
  have ha₁_i : ∀ i : Fin 4, jet2Partial i a₁ z =
      (α / 3 - 1) * pCoord z ^ (α / 3 - 1 - 1) * (if i = 2 then 1 else 0) := fun i ↦ by
    rw [ha₁_def, jet2Partial_rpow_const (jet2PartialDiffAt_pCoord i z) hp, jet2Partial_pCoord]
  have hφ_i : ∀ i : Fin 4, jet2Partial i φ z =
      -(1 / 3) * C * ((if i = 2 then 1 else 0) / pCoord z) := fun i ↦ by
    rw [hφ_def, jet2Partial_const_mul, jet2Partial_log (jet2PartialDiffAt_pCoord i z) hp,
      jet2Partial_pCoord]
  have hψ_i : ∀ i : Fin 4, jet2Partial i ψ z =
      ((if i = 1 then 1 else 0) - ((if i = 0 then 1 else 0) * pCoord z +
        xCoord z * (if i = 2 then 1 else 0))) * a₁ z +
      (uCoord z - xCoord z * pCoord z) * jet2Partial i a₁ z := fun i ↦ by
    have hd_a₁ : Jet2PartialDiffAt i a₁ z := (jet2PartialDiffAt_pCoord i z).rpow_const hp _
    rw [hψ_def, jet2Partial_mul ((jet2PartialDiffAt_uCoord i z).sub
      ((jet2PartialDiffAt_xCoord i z).mul (jet2PartialDiffAt_pCoord i z))) hd_a₁,
      jet2Partial_sub (jet2PartialDiffAt_uCoord i z)
        ((jet2PartialDiffAt_xCoord i z).mul (jet2PartialDiffAt_pCoord i z)),
      jet2Partial_mul (jet2PartialDiffAt_xCoord i z) (jet2PartialDiffAt_pCoord i z),
      jet2Partial_xCoord, jet2Partial_uCoord, jet2Partial_pCoord]
  have hχ_i : ∀ i : Fin 4, jet2Partial i χ z =
      ((α * (if i = 2 then 1 else 0) * xCoord z + α * pCoord z * (if i = 0 then 1 else 0) -
        α * (if i = 1 then 1 else 0) + 3 * (if i = 1 then 1 else 0)) / C) * a₁ z +
      ((α * pCoord z * xCoord z - α * uCoord z + 3 * uCoord z) / C) *
        jet2Partial i a₁ z := fun i ↦ by
    have hd_a₁ : Jet2PartialDiffAt i a₁ z := (jet2PartialDiffAt_pCoord i z).rpow_const hp _
    have hd_num : Jet2PartialDiffAt i
        (fun y ↦ α * pCoord y * xCoord y - α * uCoord y + 3 * uCoord y) z :=
      ((((jet2PartialDiffAt_pCoord i z).const_mul α).mul (jet2PartialDiffAt_xCoord i z)).sub
        ((jet2PartialDiffAt_uCoord i z).const_mul α)).add
        ((jet2PartialDiffAt_uCoord i z).const_mul 3)
    rw [hχ_def, jet2Partial_mul (hd_num.div (jet2PartialDiffAt_const i C z) hc) hd_a₁,
      jet2Partial_div hd_num (jet2PartialDiffAt_const i C z) hc,
      jet2Partial_add
        ((((jet2PartialDiffAt_pCoord i z).const_mul α).mul (jet2PartialDiffAt_xCoord i z)).sub
          ((jet2PartialDiffAt_uCoord i z).const_mul α))
        ((jet2PartialDiffAt_uCoord i z).const_mul 3),
      jet2Partial_sub
        (((jet2PartialDiffAt_pCoord i z).const_mul α).mul (jet2PartialDiffAt_xCoord i z))
        ((jet2PartialDiffAt_uCoord i z).const_mul α),
      jet2Partial_mul ((jet2PartialDiffAt_pCoord i z).const_mul α) (jet2PartialDiffAt_xCoord i z),
      jet2Partial_const_mul, jet2Partial_const_mul, jet2Partial_const_mul,
      jet2Partial_const, jet2Partial_xCoord, jet2Partial_uCoord, jet2Partial_pCoord]
    simp only [mul_zero, sub_zero]
    field_simp
  have hη_i : ∀ i : Fin 4, jet2Partial i η z =
      -(((18 * pCoord z * (if i = 2 then 1 else 0) +
          ((α ^ 2 * (if i = 2 then 1 else 0) * xCoord z +
            α ^ 2 * pCoord z * (if i = 0 then 1 else 0) -
            (α - 3) ^ 2 * (if i = 1 then 1 else 0)) * qCoord z +
          (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * (if i = 3 then 1 else 0))) *
          (C ^ 2 * qCoord z) -
        (9 * pCoord z ^ 2 + (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * qCoord z) *
          (C ^ 2 * (if i = 3 then 1 else 0))) /
        (C ^ 2 * qCoord z) ^ 2) * a₁ z +
      -((9 * pCoord z ^ 2 + (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * qCoord z) /
          (C ^ 2 * qCoord z)) * jet2Partial i a₁ z := fun i ↦ by
    have hd_a₁ : Jet2PartialDiffAt i a₁ z := (jet2PartialDiffAt_pCoord i z).rpow_const hp _
    have hd_lin : Jet2PartialDiffAt i
        (fun y ↦ α ^ 2 * pCoord y * xCoord y - (α - 3) ^ 2 * uCoord y) z :=
      (((jet2PartialDiffAt_pCoord i z).const_mul (α ^ 2)).mul (jet2PartialDiffAt_xCoord i z)).sub
        ((jet2PartialDiffAt_uCoord i z).const_mul ((α - 3) ^ 2))
    have hd_num : Jet2PartialDiffAt i (fun y ↦ 9 * pCoord y ^ 2 +
        (α ^ 2 * pCoord y * xCoord y - (α - 3) ^ 2 * uCoord y) * qCoord y) z :=
      (((jet2PartialDiffAt_pCoord i z).pow 2).const_mul 9).add
        (hd_lin.mul (jet2PartialDiffAt_qCoord i z))
    have hd_den : Jet2PartialDiffAt i (fun y ↦ C ^ 2 * qCoord y) z :=
      (jet2PartialDiffAt_qCoord i z).const_mul (C ^ 2)
    have hden_ne : C ^ 2 * qCoord z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hq
    have hη_eq : η = fun y ↦ -((9 * pCoord y ^ 2 +
        (α ^ 2 * pCoord y * xCoord y - (α - 3) ^ 2 * uCoord y) * qCoord y) /
        (C ^ 2 * qCoord y)) * a₁ y := rfl
    rw [hη_eq, jet2Partial_mul (hd_num.div hd_den hden_ne).neg hd_a₁,
      jet2Partial_neg, jet2Partial_div hd_num hd_den hden_ne,
      jet2Partial_add (((jet2PartialDiffAt_pCoord i z).pow 2).const_mul 9)
        (hd_lin.mul (jet2PartialDiffAt_qCoord i z)),
      jet2Partial_const_mul, jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 2,
      jet2Partial_mul hd_lin (jet2PartialDiffAt_qCoord i z),
      jet2Partial_sub (((jet2PartialDiffAt_pCoord i z).const_mul (α ^ 2)).mul
        (jet2PartialDiffAt_xCoord i z)) ((jet2PartialDiffAt_uCoord i z).const_mul ((α - 3) ^ 2)),
      jet2Partial_mul ((jet2PartialDiffAt_pCoord i z).const_mul (α ^ 2))
        (jet2PartialDiffAt_xCoord i z),
      jet2Partial_const_mul, jet2Partial_const_mul, jet2Partial_const_mul,
      jet2Partial_xCoord, jet2Partial_uCoord, jet2Partial_pCoord, jet2Partial_qCoord]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have ha₁_val : a₁ z = pCoord z ^ (α / 3 - 1) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialQ_def, ha₁_i 3]; simp
  · rw [partialQ_def, hφ_i 3]; simp
  · rw [partialQ_def, hψ_i 3, ha₁_i 3]; simp
  · rw [partialQ_def, hχ_i 3, ha₁_i 3]; simp
  · rw [partialX_def, ha₁_i 0]; simp
  · rw [partialU_def, ha₁_i 1]; simp
  · rw [partialP_def, ha₁_i 2, hrpow, ← ha₁_val]; simp; field_simp
  · rw [partialX_def, hφ_i 0]; simp
  · rw [partialU_def, hφ_i 1]; simp
  · rw [partialP_def, hφ_i 2]; simp; field_simp
  · rw [partialX_def, hψ_i 0, ha₁_i 0]; simp
  · rw [partialU_def, hψ_i 1, ha₁_i 1]; simp
  · rw [partialP_def, hψ_i 2, ha₁_i 2, hrpow, ← ha₁_val]; simp; field_simp; ring
  · rw [partialX_def, hχ_i 0, ha₁_i 0]; simp
  · rw [partialU_def, hχ_i 1, ha₁_i 1]; simp; field_simp; left; ring
  · rw [partialP_def, hχ_i 2, ha₁_i 2, hrpow, ← ha₁_val]; simp; field_simp; ring
  · rw [partialX_def, hη_i 0, ha₁_i 0]; simp; field_simp; left; trivial
  · rw [partialU_def, hη_i 1, ha₁_i 1]; simp; field_simp
  · rw [partialP_def, hη_i 2, ha₁_i 2, hrpow, ← ha₁_val]; simp; field_simp; ring
  · rw [partialQ_def, hη_i 3, ha₁_i 3]; simp; field_simp; ring

/-- Verification that the Step 1–3 functions (`example43A1`, `example43Phi`, `example43Psi`,
`example43Chi`, `example43Eta`) solve the Proposition 4.1 PDE system `(4.3)`–`(4.5)` for
Example 4.3 (`u''' = α u''^2 / u'`). -/
theorem example43_pde_solution (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0) :
    IsProp41PdeSolutionOn example43Domain (example43RHS α) (example43Param α)
      (fun z ↦ example43A1 α (projJet1 z)) (fun z ↦ example43Phi α (projJet1 z))
      (fun z ↦ example43Psi α (projJet1 z)) (fun z ↦ example43Chi α (projJet1 z))
      (example43Eta α) := by
  have hp_ne : ∀ z ∈ example43Domain, pCoord z ≠ 0 := fun _ hz ↦ hz.1.ne'
  have hc : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ≠ 0 :=
    (realCbrt_eq_zero_iff _).not.mpr hα
  have hsm_a₁ : ContDiffOn ℝ ∞ (fun z ↦ example43A1 α (projJet1 z)) example43Domain :=
    contDiff_pCoord.contDiffOn.rpow_const_of_ne hp_ne
  have hsm_φ : ContDiffOn ℝ ∞ (fun z ↦ example43Phi α (projJet1 z)) example43Domain :=
    contDiffOn_const.mul (Real.contDiffOn_log.comp contDiff_pCoord.contDiffOn hp_ne)
  have hsm_ψ : ContDiffOn ℝ ∞ (fun z ↦ example43Psi α (projJet1 z)) example43Domain :=
    (contDiff_uCoord.sub (contDiff_xCoord.mul contDiff_pCoord)).contDiffOn.mul hsm_a₁
  have hsm_χ : ContDiffOn ℝ ∞ (fun z ↦ example43Chi α (projJet1 z)) example43Domain :=
    (((((contDiff_const.mul contDiff_pCoord).mul contDiff_xCoord).sub
      (contDiff_const.mul contDiff_uCoord)).add
      (contDiff_const.mul contDiff_uCoord)).contDiffOn.div contDiffOn_const
      (fun _ _ ↦ hc)).mul hsm_a₁
  have hsm_η : ContDiffOn ℝ ∞ (example43Eta α) example43Domain :=
    (((((contDiff_const.mul (contDiff_pCoord.pow 2)).add
      ((((contDiff_const.mul contDiff_pCoord).mul contDiff_xCoord).sub
        (contDiff_const.mul contDiff_uCoord)).mul contDiff_qCoord)).contDiffOn).div
      (contDiff_const.mul contDiff_qCoord).contDiffOn
      (fun (_ : Jet2) (hz : _ ∈ example43Domain) ↦
        mul_ne_zero (pow_ne_zero 2 hc) hz.2)).neg).mul hsm_a₁
  refine ⟨hsm_a₁, hsm_φ, hsm_ψ, hsm_χ, hsm_η, fun z hz ↦ ?_⟩
  obtain ⟨hi1, hi2, _, hi3ne, hj3, hi4, hi5, _, hi7, _, _, _, _, _, _, hiQ, _⟩ :=
    example43_invariants α hα hz
  obtain ⟨hqa, hqφ, hqψ, hqχ, hxa, hua, hpa, hxφ, huφ, hpφ,
    hxψ, huψ, hpψ, hxχ, huχ, hpχ, hxη, huη, hpη, hqη⟩ :=
    example43_partials_step123 α hα hz
  have hp : pCoord z ≠ 0 := hz.1.ne'
  have hq : qCoord z ≠ 0 := hz.2
  have ha₁_ne : example43A1 α (projJet1 z) ≠ 0 := (Real.rpow_pos_of_pos hz.1 _).ne'
  have hc3 : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 3 = 2 * α ^ 3 - 9 * α ^ 2 + 9 * α :=
    realCbrt_pow_three _
  dsimp only at *
  refine ⟨hqa, hqφ, hqψ, hqχ, ha₁_ne, hi3ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [totalDeriv_def, totalDeriv_def, hxψ, huψ, hpψ, hqψ, hxφ, huφ, hpφ, hqφ]
    have hχv : example43Chi α (projJet1 z) =
        ((α * pCoord z * xCoord z - α * uCoord z + 3 * uCoord z) /
          realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)) * example43A1 α (projJet1 z) := rfl
    rw [hχv]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [totalDeriv_def, totalDeriv_def, hxχ, huχ, hpχ, hqχ, hxφ, huφ, hpφ, hqφ]
    have hηv : example43Eta α z =
        -((9 * pCoord z ^ 2 + (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * qCoord z) /
          (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 2 * qCoord z)) *
          example43A1 α (projJet1 z) := rfl
    rw [hηv]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [totalDeriv_def, hxa, hua, hpa, hqa, hj3, hi5]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [hua, hiQ]; ring
  · rw [hpa, hi4, hi5, hi7, hj3]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [totalDeriv_def, hxφ, huφ, hpφ, hqφ, hj3]; ring
  · rw [huφ, hi7]; ring
  · rw [hpφ, hi4]; ring
  · rw [totalDeriv_def, hxη, huη, hpη, hqη, hj3]
    have hψv : example43Psi α (projJet1 z) =
        (uCoord z - xCoord z * pCoord z) * example43A1 α (projJet1 z) := rfl
    have hχv : example43Chi α (projJet1 z) =
        ((α * pCoord z * xCoord z - α * uCoord z + 3 * uCoord z) /
          realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)) * example43A1 α (projJet1 z) := rfl
    rw [hψv, hχv, example43Param, example43RHS]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc hc3 ⊢
    field_simp
    linear_combination (P * qCoord z * (uCoord z - pCoord z * xCoord z)) * hc3
  · rw [huη, hi5, hi2, hj3, hi7, example43Param]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [hpη, hi5, hj3, hi1, hi4]
    have hψv : example43Psi α (projJet1 z) =
        (uCoord z - xCoord z * pCoord z) * example43A1 α (projJet1 z) := rfl
    have hχv : example43Chi α (projJet1 z) =
        ((α * pCoord z * xCoord z - α * uCoord z + 3 * uCoord z) /
          realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)) * example43A1 α (projJet1 z) := rfl
    rw [hψv, hχv, example43Param]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc hc3 ⊢
    field_simp
    linear_combination (P * qCoord z * (uCoord z - pCoord z * xCoord z)) * hc3
  · rw [hqη, hj3]; field_simp; ring
  · rw [totalDeriv_def, hxχ, huχ, hpχ, hqχ, hj3]
    have hηv : example43Eta α z =
        -((9 * pCoord z ^ 2 + (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * qCoord z) /
          (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 2 * qCoord z)) *
          example43A1 α (projJet1 z) := rfl
    rw [hηv]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [huχ, hi5, hi7]; ring
  · rw [hpχ, hj3, hi4]
    have hηv : example43Eta α z =
        -((9 * pCoord z ^ 2 + (α ^ 2 * pCoord z * xCoord z - (α - 3) ^ 2 * uCoord z) * qCoord z) /
          (realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ^ 2 * qCoord z)) *
          example43A1 α (projJet1 z) := rfl
    rw [hηv]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring
  · rw [hi7, huψ]; ring
  · rw [hxψ, hxφ]; ring
  · rw [hpψ, hi4]
    have hχv : example43Chi α (projJet1 z) =
        ((α * pCoord z * xCoord z - α * uCoord z + 3 * uCoord z) /
          realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α)) * example43A1 α (projJet1 z) := rfl
    rw [hχv]
    generalize example43A1 α (projJet1 z) = P
    generalize realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) = C at hc ⊢
    field_simp; ring

/-- **Example 4.3**: for $2\alpha^3 - 9\alpha^2 + 9\alpha \neq 0$, the nonlinear
third-order ODE $u''' = \alpha u''^2 / u'$ is contact-equivalent on `example43Domain` to the
five-symmetry canonical form $L_{5;1}: \bar{u}''' = s \bar{u}' + \bar{u}$ with
$s = (3\alpha^2 - 9\alpha + 9)/(2\alpha^3 - 9\alpha^2 + 9\alpha)^{2/3}$. -/
theorem example43_contact_equiv (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0) :
    IsContactEquivOn example43Domain (example43RHS α) (canonicalL51 (example43Param α))
      (example43Phi α) (example43Psi α) (example43Chi α) := by
  let U₁ : Set Jet1 := {w : Jet1 | 0 < w 2}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_apply 2)
  have hU₁_ne : ∀ w ∈ U₁, w 2 ≠ 0 := fun _ hw ↦ hw.ne'
  have hc : realCbrt (2 * α ^ 3 - 9 * α ^ 2 + 9 * α) ≠ 0 :=
    (realCbrt_eq_zero_iff _).not.mpr hα
  have ha₁₀ : ContDiffOn ℝ ∞ (example43A1 α) U₁ :=
    (contDiff_jet1_coord 2).contDiffOn.rpow_const_of_ne hU₁_ne
  have hφ₀ : ContDiffOn ℝ ∞ (example43Phi α) U₁ :=
    contDiffOn_const.mul (Real.contDiffOn_log.comp (contDiff_jet1_coord 2).contDiffOn hU₁_ne)
  have hψ₀ : ContDiffOn ℝ ∞ (example43Psi α) U₁ :=
    ((contDiff_jet1_coord 1).sub
      ((contDiff_jet1_coord 0).mul (contDiff_jet1_coord 2))).contDiffOn.mul ha₁₀
  have hχ₀ : ContDiffOn ℝ ∞ (example43Chi α) U₁ :=
    (((((contDiff_const.mul (contDiff_jet1_coord 2)).mul (contDiff_jet1_coord 0)).sub
      (contDiff_const.mul (contDiff_jet1_coord 1))).add
      (contDiff_const.mul (contDiff_jet1_coord 1))).contDiffOn.div contDiffOn_const
      (fun _ _ ↦ hc)).mul ha₁₀
  exact (prop41_construct_contact_equiv hU₁ isOpen_example43Domain (contDiffOn_example43RHS α)
    ha₁₀ hφ₀ hψ₀ hχ₀ (fun _ hz ↦ hz.1) (example43_pde_solution α hα)).2

/-- **Remark 4.4**: for $2\alpha^3 - 9\alpha^2 + 9\alpha \neq 0$, the invariant $I_4 = J_{3_q}$ of
$u''' = \alpha u''^2 / u'$ is nonzero on `example43Domain`, so the equation violates the
point-linearizability condition $I_4 = 0$ of Al-Dweik et al. (2019, Theorem 2.1) and is not
point-equivalent (`IsPointEquivOn`) on any open subset of `example43Domain` to $L_{5;1}$. -/
theorem remark44_not_point_linearizable (α : ℝ) (hα : 2 * α ^ 3 - 9 * α ^ 2 + 9 * α ≠ 0)
    {z₀ : Jet2} (hz₀ : z₀ ∈ example43Domain) :
    invI4 (example43RHS α) z₀ ≠ 0 ∧
    ∀ (V : Set Jet2), V ⊆ example43Domain → z₀ ∈ V →
      ∀ (s : ℝ) (φ ψ χ : Jet1 → ℝ),
        ¬ IsPointEquivOn V (example43RHS α) (canonicalL51 s) φ ψ χ := by
  have hi4 : invI4 (example43RHS α) z₀ ≠ 0 := by
    rw [invI4_example43 α hz₀]
    exact div_ne_zero ((realCbrt_eq_zero_iff _).not.mpr hα)
      (mul_ne_zero (by norm_num) hz₀.1.ne')
  exact ⟨hi4, fun V hVU hz₀V s φ ψ χ ↦
    not_pointEquivOn_canonicalL51_of_invI4_ne_zero
      ((contDiffOn_example43RHS α).mono hVU) hz₀V hi4 s φ ψ χ⟩

/-! ### 3. Example 4.5 (`u''' = -x u'^4 u''^3 + u u'^3 u''^3`) and Remark 4.6 -/

/-- Right-hand side $f(x, u, p, q) = -x p^4 q^3 + u p^3 q^3$ of Example 4.5 (`(4.29)`). -/
def example45RHS (z : Jet2) : ℝ :=
  -xCoord z * pCoord z ^ 4 * qCoord z ^ 3 + uCoord z * pCoord z ^ 3 * qCoord z ^ 3

/-- Regular domain $\{p \neq 0,\, q \neq 0\} \subset J^2$ for Example 4.5. -/
def example45Domain : Set Jet2 :=
  {z : Jet2 | pCoord z ≠ 0 ∧ qCoord z ≠ 0}

theorem isOpen_example45Domain : IsOpen example45Domain :=
  (isOpen_ne_fun (continuous_apply 2) continuous_const).inter
    (isOpen_ne_fun (continuous_apply 3) continuous_const)

theorem contDiffOn_example45RHS : ContDiffOn ℝ ∞ example45RHS example45Domain :=
  (((contDiff_xCoord.neg.mul (contDiff_pCoord.pow 4)).mul (contDiff_qCoord.pow 3)).add
    ((contDiff_uCoord.mul (contDiff_pCoord.pow 3)).mul (contDiff_qCoord.pow 3))).contDiffOn

private theorem example45RHS_partials (z : Jet2) :
    partialX example45RHS z = -pCoord z ^ 4 * qCoord z ^ 3 ∧
    partialU example45RHS z = pCoord z ^ 3 * qCoord z ^ 3 ∧
    partialP example45RHS z =
      -4 * xCoord z * pCoord z ^ 3 * qCoord z ^ 3 + 3 * uCoord z * pCoord z ^ 2 * qCoord z ^ 3 ∧
    partialQ example45RHS z =
      -3 * xCoord z * pCoord z ^ 4 * qCoord z ^ 2 + 3 * uCoord z * pCoord z ^ 3 * qCoord z ^ 2 := by
  have heq : example45RHS = fun y ↦
      -xCoord y * pCoord y ^ 4 * qCoord y ^ 3 + uCoord y * pCoord y ^ 3 * qCoord y ^ 3 := rfl
  have hstep : ∀ i : Fin 4, jet2Partial i example45RHS z =
      ((-(if i = 0 then 1 else 0) * pCoord z ^ 4 +
        (-xCoord z) * (4 * pCoord z ^ 3 * (if i = 2 then 1 else 0))) * qCoord z ^ 3 +
        (-xCoord z * pCoord z ^ 4) * (3 * qCoord z ^ 2 * (if i = 3 then 1 else 0))) +
      (((if i = 1 then 1 else 0) * pCoord z ^ 3 +
        uCoord z * (3 * pCoord z ^ 2 * (if i = 2 then 1 else 0))) * qCoord z ^ 3 +
        (uCoord z * pCoord z ^ 3) * (3 * qCoord z ^ 2 * (if i = 3 then 1 else 0))) := fun i ↦ by
    rw [heq, jet2Partial_add
      (((jet2PartialDiffAt_xCoord i z).neg.mul ((jet2PartialDiffAt_pCoord i z).pow 4)).mul
        ((jet2PartialDiffAt_qCoord i z).pow 3))
      (((jet2PartialDiffAt_uCoord i z).mul ((jet2PartialDiffAt_pCoord i z).pow 3)).mul
        ((jet2PartialDiffAt_qCoord i z).pow 3)),
      jet2Partial_mul
        ((jet2PartialDiffAt_xCoord i z).neg.mul ((jet2PartialDiffAt_pCoord i z).pow 4))
        ((jet2PartialDiffAt_qCoord i z).pow 3),
      jet2Partial_mul ((jet2PartialDiffAt_xCoord i z).neg) ((jet2PartialDiffAt_pCoord i z).pow 4),
      jet2Partial_neg,
      jet2Partial_mul
        ((jet2PartialDiffAt_uCoord i z).mul ((jet2PartialDiffAt_pCoord i z).pow 3))
        ((jet2PartialDiffAt_qCoord i z).pow 3),
      jet2Partial_mul (jet2PartialDiffAt_uCoord i z) ((jet2PartialDiffAt_pCoord i z).pow 3),
      jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 4,
      jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 3,
      jet2Partial_pow (jet2PartialDiffAt_qCoord i z) 3,
      jet2Partial_xCoord, jet2Partial_uCoord, jet2Partial_pCoord, jet2Partial_qCoord]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp; ring
  · rw [partialQ_def, hstep 3]; simp; ring

theorem invI1_example45 (z : Jet2) :
    invI1 example45RHS z = 3 * pCoord z ^ 3 * qCoord z ^ 2 * (pCoord z * xCoord z - uCoord z) := by
  rw [invI1_def, (example45RHS_partials z).2.2.2]
  ring

private theorem invI1_example45_partials (z : Jet2) :
    partialX (invI1 example45RHS) z = 3 * pCoord z ^ 4 * qCoord z ^ 2 ∧
    partialU (invI1 example45RHS) z = -3 * pCoord z ^ 3 * qCoord z ^ 2 ∧
    partialP (invI1 example45RHS) z =
      12 * pCoord z ^ 3 * qCoord z ^ 2 * xCoord z - 9 * pCoord z ^ 2 * qCoord z ^ 2 * uCoord z ∧
    partialQ (invI1 example45RHS) z =
      6 * pCoord z ^ 3 * qCoord z * (pCoord z * xCoord z - uCoord z) := by
  have heq : invI1 example45RHS = fun y ↦
      3 * pCoord y ^ 3 * qCoord y ^ 2 * (pCoord y * xCoord y - uCoord y) :=
    funext invI1_example45
  have hstep : ∀ i : Fin 4, jet2Partial i (invI1 example45RHS) z =
      ((3 * (3 * pCoord z ^ 2 * (if i = 2 then 1 else 0))) * qCoord z ^ 2 +
        3 * pCoord z ^ 3 * (2 * qCoord z * (if i = 3 then 1 else 0))) *
        (pCoord z * xCoord z - uCoord z) +
      3 * pCoord z ^ 3 * qCoord z ^ 2 *
        ((if i = 2 then 1 else 0) * xCoord z + pCoord z * (if i = 0 then 1 else 0) -
          (if i = 1 then 1 else 0)) := fun i ↦ by
    rw [heq, jet2Partial_mul
      ((((jet2PartialDiffAt_pCoord i z).pow 3).const_mul 3).mul
        ((jet2PartialDiffAt_qCoord i z).pow 2))
      (((jet2PartialDiffAt_pCoord i z).mul (jet2PartialDiffAt_xCoord i z)).sub
        (jet2PartialDiffAt_uCoord i z)),
      jet2Partial_mul (((jet2PartialDiffAt_pCoord i z).pow 3).const_mul 3)
        ((jet2PartialDiffAt_qCoord i z).pow 2),
      jet2Partial_const_mul, jet2Partial_sub ((jet2PartialDiffAt_pCoord i z).mul
        (jet2PartialDiffAt_xCoord i z)) (jet2PartialDiffAt_uCoord i z),
      jet2Partial_mul (jet2PartialDiffAt_pCoord i z) (jet2PartialDiffAt_xCoord i z),
      jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 3,
      jet2Partial_pow (jet2PartialDiffAt_qCoord i z) 2,
      jet2Partial_xCoord, jet2Partial_uCoord, jet2Partial_pCoord, jet2Partial_qCoord]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp; ring
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp; ring
  · rw [partialQ_def, hstep 3]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
      zero_add, add_zero, sub_self]
    ring

theorem invI2_example45 (z : Jet2) : invI2 example45RHS z = 0 := by
  obtain ⟨hx1, hu1, hp1, hq1⟩ := invI1_example45_partials z
  rw [invI2_def, invI1_example45 z, (example45RHS_partials z).2.2.1, totalDeriv_def,
    hx1, hu1, hp1, hq1, example45RHS]
  ring

theorem invI3_example45 (z : Jet2) : invI3 example45RHS z = -pCoord z ^ 3 * qCoord z ^ 3 := by
  have hi2 : invI2 example45RHS = 0 := funext invI2_example45
  rw [invI3_def, hi2, (example45RHS_partials z).2.1, totalDeriv_zero]
  simp

theorem invJ3_example45 (z : Jet2) : invJ3 example45RHS z = -pCoord z * qCoord z := by
  rw [invJ3_def, invI3_example45 z,
    show -pCoord z ^ 3 * qCoord z ^ 3 = (-pCoord z * qCoord z) ^ 3 by ring,
    realCbrt_pow_three_left]

private theorem invJ3_example45_partials (z : Jet2) :
    partialX (invJ3 example45RHS) z = 0 ∧
    partialU (invJ3 example45RHS) z = 0 ∧
    partialP (invJ3 example45RHS) z = -qCoord z ∧
    partialQ (invJ3 example45RHS) z = -pCoord z := by
  have heq : invJ3 example45RHS = fun y ↦ -pCoord y * qCoord y := funext invJ3_example45
  have hstep : ∀ i : Fin 4, jet2Partial i (invJ3 example45RHS) z =
      -(if i = 2 then 1 else 0) * qCoord z + -pCoord z * (if i = 3 then 1 else 0) := fun i ↦ by
    rw [heq, jet2Partial_mul (jet2PartialDiffAt_pCoord i z).neg (jet2PartialDiffAt_qCoord i z),
      jet2Partial_neg, jet2Partial_pCoord, jet2Partial_qCoord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp
  · rw [partialQ_def, hstep 3]; simp

theorem invI4_example45 (z : Jet2) : invI4 example45RHS z = -pCoord z := by
  rw [invI4_def, (invJ3_example45_partials z).2.2.2]

theorem invI5_example45 {z : Jet2} (hz : z ∈ example45Domain) :
    invI5 example45RHS z = -1 / pCoord z ^ 2 := by
  have hp : pCoord z ≠ 0 := hz.1
  have hq : qCoord z ≠ 0 := hz.2
  obtain ⟨hxj, huj, hpj, hqj⟩ := invJ3_example45_partials z
  rw [invI5_def, invI1_example45 z, invJ3_example45 z, totalDeriv_def, hxj, huj, hpj, hqj,
    example45RHS]
  field_simp
  ring

private theorem invI5_example45_derivs {z : Jet2} (hz : z ∈ example45Domain) :
    partialU (invI5 example45RHS) z = 0 ∧
    partialP (invI5 example45RHS) z = 2 / pCoord z ^ 3 ∧
    partialQ (invI5 example45RHS) z = 0 ∧
    totalDeriv example45RHS (invI5 example45RHS) z = 2 * qCoord z / pCoord z ^ 3 := by
  have hp : pCoord z ≠ 0 := hz.1
  have hstep : ∀ i : Fin 4, jet2Partial i (invI5 example45RHS) z =
      (2 * pCoord z * (if i = 2 then 1 else 0)) / (pCoord z ^ 2) ^ 2 := fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example45Domain hz (fun _ hy ↦ invI5_example45 hy) i,
      jet2Partial_div (jet2PartialDiffAt_const i (-1) z) ((jet2PartialDiffAt_pCoord i z).pow 2)
        (pow_ne_zero 2 hp),
      jet2Partial_const, jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 2, jet2Partial_pCoord]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hx5 : partialX (invI5 example45RHS) z = 0 := by rw [partialX_def, hstep 0]; simp
  have hu5 : partialU (invI5 example45RHS) z = 0 := by rw [partialU_def, hstep 1]; simp
  have hp5 : partialP (invI5 example45RHS) z = 2 / pCoord z ^ 3 := by
    rw [partialP_def, hstep 2]; simp; field_simp
  have hq5 : partialQ (invI5 example45RHS) z = 0 := by rw [partialQ_def, hstep 3]; simp
  refine ⟨hu5, hp5, hq5, ?_⟩
  rw [totalDeriv_def, hx5, hu5, hp5, hq5]
  ring

theorem invI7_example45 {z : Jet2} (hz : z ∈ example45Domain) :
    invI7 example45RHS z = 0 := by
  rw [invI7_def, (invI5_example45_derivs hz).2.2.1]
  ring

theorem invK_example45 {z : Jet2} (hz : z ∈ example45Domain) :
    invK example45RHS z = -3 / pCoord z ^ 4 := by
  have hp : pCoord z ≠ 0 := hz.1
  have hq : qCoord z ≠ 0 := hz.2
  rw [invK_def, invI9_def, (invI5_example45_derivs hz).2.2.2, invI2_example45 z,
    invJ3_example45 z, invI5_example45 hz]
  field_simp
  ring

private theorem invK_example45_partials {z : Jet2} (hz : z ∈ example45Domain) :
    partialX (invK example45RHS) z = 0 ∧
    partialU (invK example45RHS) z = 0 ∧
    partialP (invK example45RHS) z = 12 / pCoord z ^ 5 ∧
    partialQ (invK example45RHS) z = 0 := by
  have hp : pCoord z ≠ 0 := hz.1
  have hstep : ∀ i : Fin 4, jet2Partial i (invK example45RHS) z =
      (12 * pCoord z ^ 3 * (if i = 2 then 1 else 0)) / (pCoord z ^ 4) ^ 2 := fun i ↦ by
    rw [jet2Partial_congr_open isOpen_example45Domain hz (fun _ hy ↦ invK_example45 hy) i,
      jet2Partial_div (jet2PartialDiffAt_const i (-3) z) ((jet2PartialDiffAt_pCoord i z).pow 4)
        (pow_ne_zero 4 hp),
      jet2Partial_const, jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 4, jet2Partial_pCoord]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_def, hstep 0]; simp
  · rw [partialU_def, hstep 1]; simp
  · rw [partialP_def, hstep 2]; simp; field_simp
  · rw [partialQ_def, hstep 3]; simp

theorem invQ_example45 {z : Jet2} (hz : z ∈ example45Domain) :
    invQ example45RHS z = 0 := by
  have hp : pCoord z ≠ 0 := hz.1
  have hq : qCoord z ≠ 0 := hz.2
  obtain ⟨_, hp5, _, htd5⟩ := invI5_example45_derivs hz
  rw [invQ_def, invI7_example45 hz, hp5, (invJ3_example45_partials z).2.1,
    invJ3_example45 z, invI4_example45 z, htd5]
  field_simp
  ring

/-- Verification of all Cartan invariant evaluations and Theorem 3.2 conditions for Example 4.5
($u''' = -x u'^4 u''^3 + u u'^3 u''^3$) on `example45Domain`. -/
theorem example45_invariants {z : Jet2} (hz : z ∈ example45Domain) :
    invI1 example45RHS z = 3 * pCoord z ^ 3 * qCoord z ^ 2 * (pCoord z * xCoord z - uCoord z) ∧
    invI2 example45RHS z = 0 ∧
    invI3 example45RHS z = -pCoord z ^ 3 * qCoord z ^ 3 ∧
    invI3 example45RHS z ≠ 0 ∧
    invJ3 example45RHS z = -pCoord z * qCoord z ∧
    invI4 example45RHS z = -pCoord z ∧
    invI5 example45RHS z = -1 / pCoord z ^ 2 ∧
    invI6 example45RHS z = 0 ∧
    invI7 example45RHS z = 0 ∧
    invI8 example45RHS z = 0 ∧
    invI9 example45RHS z = -3 * qCoord z ^ 2 / pCoord z ^ 2 ∧
    invI10 example45RHS z = 0 ∧
    invI11 example45RHS z = 0 ∧
    invI12 example45RHS z = 0 ∧
    invK example45RHS z = -3 / pCoord z ^ 4 ∧
    invI13 example45RHS z = 0 ∧
    invI14 example45RHS z = 0 ∧
    invI15 example45RHS z = 0 ∧
    invQ example45RHS z = 0 ∧
    totalDeriv example45RHS (invK example45RHS) z ≠ 0 := by
  have hp : pCoord z ≠ 0 := hz.1
  have hq : qCoord z ≠ 0 := hz.2
  obtain ⟨hu5, hp5, _, htd5⟩ := invI5_example45_derivs hz
  have hi3ne : invI3 example45RHS z ≠ 0 := by
    rw [invI3_example45 z]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hp)) (pow_ne_zero 3 hq)
  have hi6 : invI6 example45RHS z = 0 := by
    rw [invI6_def, invI4_example45 z, invI1_example45 z, (invI1_example45_partials z).2.2.2,
      invJ3_example45 z, (invJ3_example45_partials z).2.2.1, invI5_example45 hz]
    field_simp
    ring
  have hi8 : invI8 example45RHS z = 0 := by
    have hi4 : invI4 example45RHS = fun y ↦ -pCoord y := funext invI4_example45
    rw [invI8_def, partialQ_def, hi4, jet2Partial_neg, jet2Partial_pCoord]
    simp
  have hi9 : invI9 example45RHS z = -3 * qCoord z ^ 2 / pCoord z ^ 2 := by
    rw [invI9_def, htd5, invI2_example45 z, invJ3_example45 z, invI5_example45 hz]
    field_simp
    ring
  have htd7 : totalDeriv example45RHS (invI7 example45RHS) z = 0 := by
    rw [totalDeriv_congr_open isOpen_example45Domain hz (fun _ hy ↦ invI7_example45 hy),
      totalDeriv_const]
  have hp7 : partialP (invI7 example45RHS) z = 0 := by
    rw [partialP_def,
      jet2Partial_congr_open isOpen_example45Domain hz (fun _ hy ↦ invI7_example45 hy) 2,
      jet2Partial_const]
  have hu43 : partialU (fun y ↦ invI4 example45RHS y / invJ3 example45RHS y) z = 0 := by
    have heq : (fun y ↦ invI4 example45RHS y / invJ3 example45RHS y) =
        fun y ↦ -pCoord y / (-pCoord y * qCoord y) := by
      funext y; rw [invI4_example45 y, invJ3_example45 y]
    rw [partialU_def, heq,
      jet2Partial_div (jet2PartialDiffAt_pCoord 1 z).neg
        ((jet2PartialDiffAt_pCoord 1 z).neg.mul (jet2PartialDiffAt_qCoord 1 z))
        (mul_ne_zero (neg_ne_zero.mpr hp) hq),
      jet2Partial_mul (jet2PartialDiffAt_pCoord 1 z).neg (jet2PartialDiffAt_qCoord 1 z),
      jet2Partial_neg, jet2Partial_pCoord, jet2Partial_qCoord]
    simp
  have hi10 : invI10 example45RHS z = 0 := by rw [invI10_def, htd7, hp7, hu43]; ring
  have hi11 : invI11 example45RHS z = 0 := by
    rw [invI11_def, (invJ3_example45_partials z).2.1, htd7]; ring
  have hu13 : partialU (fun y ↦ invI1 example45RHS y / invJ3 example45RHS y) z =
      3 * pCoord z ^ 2 * qCoord z := by
    have heq : (fun y ↦ invI1 example45RHS y / invJ3 example45RHS y) =
        fun y ↦ invI1 example45RHS y / (-pCoord y * qCoord y) := by
      funext y; rw [invJ3_example45 y]
    have hd_num : Jet2PartialDiffAt 1 (invI1 example45RHS) z := by
      have heq1 : invI1 example45RHS = fun y ↦
          3 * pCoord y ^ 3 * qCoord y ^ 2 * (pCoord y * xCoord y - uCoord y) :=
        funext invI1_example45
      rw [heq1]
      exact ((((jet2PartialDiffAt_pCoord 1 z).pow 3).const_mul 3).mul
        ((jet2PartialDiffAt_qCoord 1 z).pow 2)).mul
        (((jet2PartialDiffAt_pCoord 1 z).mul (jet2PartialDiffAt_xCoord 1 z)).sub
          (jet2PartialDiffAt_uCoord 1 z))
    rw [partialU_def, heq,
      jet2Partial_div hd_num
        ((jet2PartialDiffAt_pCoord 1 z).neg.mul (jet2PartialDiffAt_qCoord 1 z))
        (mul_ne_zero (neg_ne_zero.mpr hp) hq),
      ← partialU_def, (invI1_example45_partials z).2.1,
      jet2Partial_mul (jet2PartialDiffAt_pCoord 1 z).neg (jet2PartialDiffAt_qCoord 1 z),
      jet2Partial_neg, jet2Partial_pCoord, jet2Partial_qCoord]
    simp; field_simp
  have hi2_0 : invI2 example45RHS = 0 := funext invI2_example45
  have hi12 : invI12 example45RHS z = 0 := by
    rw [invI12_def, invI1_example45 z, invI2_example45 z, invJ3_example45 z, invI4_example45 z,
      invI5_example45 hz, invI7_example45 hz, htd5, hp5, hu5, hi2_0, partialP_zero, hu13]
    field_simp
    ring
  obtain ⟨hxk, huk, hpk, hqk⟩ := invK_example45_partials hz
  have htdK : totalDeriv example45RHS (invK example45RHS) z = 12 * qCoord z / pCoord z ^ 5 := by
    rw [totalDeriv_def, hxk, huk, hpk, hqk]; ring
  have hi13 : invI13 example45RHS z = 0 := by
    rw [invI13_def, invJ3_example45 z, invI4_example45 z, invI5_example45 hz, invI7_example45 hz,
      htdK, huk, hpk]
    field_simp
    ring
  have hi15 : invI15 example45RHS z = 0 := by
    rw [invI15_def, invI4_example45 z, invJ3_example45 z, htdK, hpk]
    field_simp
    ring
  exact ⟨invI1_example45 z, invI2_example45 z, invI3_example45 z, hi3ne, invJ3_example45 z,
    invI4_example45 z, invI5_example45 hz, hi6, invI7_example45 hz, hi8, hi9, hi10, hi11, hi12,
    invK_example45 hz, hi13, by rw [invI14_def, hqk], hi15, invQ_example45 hz,
    by rw [htdK]; exact div_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero 5 hp)⟩

/-- Auxiliary function $H(x, u, p) = 1 / p^2$ from Step 1 of Example 4.5. -/
def example45H (w : Jet1) : ℝ :=
  1 / w 2 ^ 2

/-- Auxiliary function $b(x, u, p) = p$ from Step 2 of Example 4.5. -/
def example45B (w : Jet1) : ℝ :=
  w 2

/-- Auxiliary function $a_1(x, u, p) = 1$ from Step 3 of Example 4.5. -/
def example45A1 (_ : Jet1) : ℝ :=
  1

/-- Contact coordinate $\varphi(x, u, p) = p$ from Step 4 of Example 4.5. -/
def example45Phi (w : Jet1) : ℝ :=
  w 2

/-- Contact coordinate $\psi(x, u, p) = u - p x$ from Step 5 of Example 4.5. -/
def example45Psi (w : Jet1) : ℝ :=
  w 1 - w 2 * w 0

/-- Contact coordinate $\chi(x, u, p) = -x$ from Step 5 of Example 4.5. -/
def example45Chi (w : Jet1) : ℝ :=
  -w 0

/-- Prolonged coordinate $\eta = \hat{D}_x \chi / \hat{D}_x \varphi = -1 / q$ for Example 4.5. -/
def example45Eta (z : Jet2) : ℝ :=
  -1 / qCoord z

/-- Admissibility of $\bar{a}(\bar{x}) = \bar{x}$ for the canonical form $L_{4;1}$ at any
nonzero point. -/
theorem example45_admissible_coeff {p : ℝ} (hp : p ≠ 0) :
    IsAdmissibleL41Coeff (fun x ↦ x) p := by
  rw [isAdmissibleL41Coeff_eq]
  refine ⟨hp, ?_⟩
  have hfn : (fun t : ℝ ↦ (2 * t * deriv (deriv (fun x : ℝ ↦ x)) t -
      3 * deriv (fun x : ℝ ↦ x) t ^ 2) / t ^ 4) = fun t ↦ (-3 : ℝ) * (t ^ 4)⁻¹ := by
    funext t; simp [div_eq_mul_inv]
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ (-3 : ℝ) * (t ^ 4)⁻¹) (12 / p ^ 5) p := by
    have h4 := ((hasDerivAt_id p).fun_pow 4).inv (pow_ne_zero 4 hp)
    refine (h4.const_mul (-3 : ℝ)).congr_deriv ?_
    simp only [id_eq]
    field_simp; ring
  rw [hd.deriv]
  exact div_ne_zero (by norm_num) (pow_ne_zero 5 hp)

/-- Verification that the Step 1–5 functions (`example45H`, `example45B`, `example45A1`,
`example45Phi`, `example45Psi`, `example45Chi`, `example45Eta`) solve the Proposition 4.2 PDE
system `(4.10)`–`(4.14)` for Example 4.5 ($u''' = -x u'^4 u''^3 + u u'^3 u''^3$) with
$\bar{a}(\bar{x}) = \bar{x}$. -/
theorem example45_pde_solution :
    IsProp42PdeSolutionOn example45Domain example45RHS (fun x ↦ x)
      (fun z ↦ example45H (projJet1 z)) (fun z ↦ example45B (projJet1 z))
      (fun z ↦ example45A1 (projJet1 z)) (fun z ↦ example45Phi (projJet1 z))
      (fun z ↦ example45Psi (projJet1 z)) (fun z ↦ example45Chi (projJet1 z))
      example45Eta := by
  have hp_ne : ∀ z ∈ example45Domain, pCoord z ≠ 0 := fun _ hz ↦ hz.1
  have hq_ne : ∀ z ∈ example45Domain, qCoord z ≠ 0 := fun _ hz ↦ hz.2
  have hsm_H : ContDiffOn ℝ ∞ (fun z ↦ example45H (projJet1 z)) example45Domain :=
    contDiffOn_const.div (contDiff_pCoord.pow 2).contDiffOn fun _ hz ↦ pow_ne_zero 2 hz.1
  have hsm_b : ContDiffOn ℝ ∞ (fun z ↦ example45B (projJet1 z)) example45Domain :=
    contDiff_pCoord.contDiffOn
  have hsm_a₁ : ContDiffOn ℝ ∞ (fun z ↦ example45A1 (projJet1 z)) example45Domain :=
    contDiffOn_const
  have hsm_φ : ContDiffOn ℝ ∞ (fun z ↦ example45Phi (projJet1 z)) example45Domain :=
    contDiff_pCoord.contDiffOn
  have hsm_ψ : ContDiffOn ℝ ∞ (fun z ↦ example45Psi (projJet1 z)) example45Domain :=
    (contDiff_uCoord.sub (contDiff_pCoord.mul contDiff_xCoord)).contDiffOn
  have hsm_χ : ContDiffOn ℝ ∞ (fun z ↦ example45Chi (projJet1 z)) example45Domain :=
    contDiff_xCoord.neg.contDiffOn
  have hsm_η : ContDiffOn ℝ ∞ example45Eta example45Domain :=
    contDiffOn_const.div contDiff_qCoord.contDiffOn hq_ne
  refine ⟨hsm_H, hsm_b, hsm_a₁, hsm_φ, hsm_ψ, hsm_χ, hsm_η, fun z hz ↦ ?_⟩
  obtain ⟨hi1, hi2, _, hi3ne, hj3, hi4, hi5, _, hi7, _, _, _, _, _, hiK, _, _, _, hiQ, _⟩ :=
    example45_invariants hz
  have hp : pCoord z ≠ 0 := hz.1
  have hq : qCoord z ≠ 0 := hz.2
  have hH_eq : (fun y ↦ example45H (projJet1 y)) = fun y ↦ 1 / pCoord y ^ 2 := rfl
  have hb_eq : (fun y ↦ example45B (projJet1 y)) = fun y ↦ pCoord y := rfl
  have ha₁_eq : (fun y ↦ example45A1 (projJet1 y)) = fun _ ↦ (1 : ℝ) := rfl
  have hφ_eq : (fun y ↦ example45Phi (projJet1 y)) = fun y ↦ pCoord y := rfl
  have hψ_eq : (fun y ↦ example45Psi (projJet1 y)) = fun y ↦ uCoord y - pCoord y * xCoord y := rfl
  have hχ_eq : (fun y ↦ example45Chi (projJet1 y)) = fun y ↦ -xCoord y := rfl
  have htdH : totalDeriv example45RHS (fun y ↦ example45H (projJet1 y)) z =
      -2 * qCoord z / pCoord z ^ 3 := by
    rw [hH_eq, totalDeriv_def]
    have hHi : ∀ i : Fin 4, jet2Partial i (fun y ↦ 1 / pCoord y ^ 2) z =
        -(2 * pCoord z * (if i = 2 then 1 else 0)) / (pCoord z ^ 2) ^ 2 := fun i ↦ by
      rw [jet2Partial_div (jet2PartialDiffAt_const i 1 z) ((jet2PartialDiffAt_pCoord i z).pow 2)
        (pow_ne_zero 2 hp), jet2Partial_const, jet2Partial_pow (jet2PartialDiffAt_pCoord i z) 2,
        jet2Partial_pCoord]
      simp only [Nat.reduceSub, Nat.cast_ofNat]; ring
    rw [partialX_def, partialU_def, partialP_def, partialQ_def, hHi 0, hHi 1, hHi 2, hHi 3]
    simp; field_simp
  have htdP : totalDeriv example45RHS pCoord z = qCoord z := by
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      jet2Partial_pCoord, jet2Partial_pCoord, jet2Partial_pCoord, jet2Partial_pCoord]
    simp
  have hψi : ∀ i : Fin 4, jet2Partial i (fun y ↦ example45Psi (projJet1 y)) z =
      (if i = 1 then 1 else 0) -
        ((if i = 2 then 1 else 0) * xCoord z + pCoord z * (if i = 0 then 1 else 0)) := fun i ↦ by
    rw [hψ_eq, jet2Partial_sub (jet2PartialDiffAt_uCoord i z)
      ((jet2PartialDiffAt_pCoord i z).mul (jet2PartialDiffAt_xCoord i z)),
      jet2Partial_mul (jet2PartialDiffAt_pCoord i z) (jet2PartialDiffAt_xCoord i z),
      jet2Partial_xCoord, jet2Partial_uCoord, jet2Partial_pCoord]
  have hχi : ∀ i : Fin 4, jet2Partial i (fun y ↦ example45Chi (projJet1 y)) z =
      -(if i = 0 then 1 else 0) := fun i ↦ by
    rw [hχ_eq, jet2Partial_neg, jet2Partial_xCoord]
  have hηi : ∀ i : Fin 4, jet2Partial i example45Eta z =
      (if i = 3 then 1 else 0) / qCoord z ^ 2 := fun i ↦ by
    have heqη : example45Eta = fun y ↦ -1 / qCoord y := rfl
    rw [heqη, jet2Partial_div (jet2PartialDiffAt_const i (-1) z)
      (jet2PartialDiffAt_qCoord i z) hq, jet2Partial_const, jet2Partial_qCoord]
    ring
  refine ⟨contDiffAt_id, ?_, ?_, ?_, ?_, ?_, ?_, one_ne_zero, hp, hi3ne, rfl,
    by rw [hH_eq, hφ_eq, deriv_id''], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH_eq, partialQ_def,
      jet2Partial_div (jet2PartialDiffAt_const 3 1 z) ((jet2PartialDiffAt_pCoord 3 z).pow 2)
        (pow_ne_zero 2 hp), jet2Partial_const, jet2Partial_pow (jet2PartialDiffAt_pCoord 3 z) 2,
      jet2Partial_pCoord]
    simp
  · rw [hb_eq, partialQ_def, jet2Partial_pCoord]; simp
  · rw [ha₁_eq, partialQ_const]
  · rw [hφ_eq, partialQ_def, jet2Partial_pCoord]; simp
  · rw [partialQ_def, hψi 3]; simp
  · rw [partialQ_def, hχi 3]; simp
  · rw [hφ_eq, htdP, totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hψi 0, hψi 1, hψi 2, hψi 3, hχ_eq]
    simp; field_simp
  · rw [hφ_eq, htdP, totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hχi 0, hχi 1, hχi 2, hχi 3, example45Eta]
    simp
  · rw [hj3, htdH, hH_eq, hiK]; field_simp; ring
  · rw [hb_eq, htdP, hj3, hH_eq]; field_simp
  · rw [ha₁_eq, totalDeriv_const, hH_eq, hi5]; ring
  · rw [ha₁_eq, partialU_const, hi7, hiQ]; ring
  · rw [ha₁_eq, partialP_const, hH_eq, hi5, hi7]; ring
  · rw [hφ_eq, htdP, hj3, hb_eq]; field_simp
  · rw [hφ_eq, partialU_def, jet2Partial_pCoord, hi7]; simp
  · rw [hφ_eq, partialP_def, jet2Partial_pCoord, hi4, hb_eq]; simp; field_simp
  · rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hηi 0, hηi 1, hηi 2, hηi 3, hj3, hb_eq, hφ_eq, hψ_eq, example45RHS]
    simp; field_simp; ring
  · rw [partialU_def, hηi 1, hH_eq, hi5, hi2, hi7]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_div, one_div,
      add_zero, zero_mul, sub_zero]
    ring
  · rw [partialP_def, hηi 2, hH_eq, hi5, hj3, hi1, hi4, hb_eq, ha₁_eq, hφ_eq, hψ_eq]
    simp; field_simp; ring
  · rw [partialQ_def, hηi 3, hb_eq, ha₁_eq, hj3]; simp; field_simp
  · rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hχi 0, hχi 1, hχi 2, hχi 3, hj3, hb_eq, example45Eta]
    simp; field_simp
  · rw [partialU_def, hχi 1, hH_eq, hi5, hi7]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, neg_zero, one_div,
      zero_div, zero_mul, sub_zero]
    ring
  · rw [partialP_def, hχi 2, hb_eq, ha₁_eq, hj3, hi4, example45Eta]
    simp; field_simp; ring
  · rw [hi7, partialU_def, hψi 1, ha₁_eq]; simp
  · rw [partialX_def, hψi 0, hφ_eq, partialX_def, jet2Partial_pCoord, ha₁_eq]; simp
  · rw [partialP_def, hψi 2, hi4, hb_eq, hχ_eq]; simp; field_simp

/-- **Example 4.5**: the nonlinear third-order ODE
$u''' = -x u'^4 u''^3 + u u'^3 u''^3$ is contact-equivalent on `example45Domain` to the
four-symmetry canonical form $L_{4;1}: \bar{u}''' = \bar{x}^3 \bar{u}$. -/
theorem example45_contact_equiv :
    IsContactEquivOn example45Domain example45RHS (canonicalL41 (fun x ↦ x))
      example45Phi example45Psi example45Chi := by
  let U₁ : Set Jet1 := {w : Jet1 | w 2 ≠ 0}
  have hU₁ : IsOpen U₁ := isOpen_ne_fun (continuous_apply 2) continuous_const
  have hH₀ : ContDiffOn ℝ ∞ example45H U₁ :=
    contDiffOn_const.div ((contDiff_jet1_coord 2).pow 2).contDiffOn
      fun _ hw ↦ pow_ne_zero 2 hw
  have hb₀ : ContDiffOn ℝ ∞ example45B U₁ := (contDiff_jet1_coord 2).contDiffOn
  have ha₁₀ : ContDiffOn ℝ ∞ example45A1 U₁ := contDiffOn_const
  have hφ₀ : ContDiffOn ℝ ∞ example45Phi U₁ := (contDiff_jet1_coord 2).contDiffOn
  have hψ₀ : ContDiffOn ℝ ∞ example45Psi U₁ :=
    ((contDiff_jet1_coord 1).sub
      ((contDiff_jet1_coord 2).mul (contDiff_jet1_coord 0))).contDiffOn
  have hχ₀ : ContDiffOn ℝ ∞ example45Chi U₁ := (contDiff_jet1_coord 0).neg.contDiffOn
  exact (prop42_construct_contact_equiv hU₁ isOpen_example45Domain contDiffOn_example45RHS
    hH₀ hb₀ ha₁₀ hφ₀ hψ₀ hχ₀ (fun _ hz ↦ hz.1) example45_pde_solution).2

/-- **Remark 4.6**: the invariant $I_4 = J_{3_q} = -p$ of $u''' = -x u'^4 u''^3 + u u'^3 u''^3$
is nonzero on `example45Domain`, so the equation violates the point-linearizability condition
$I_4 = 0$ of Al-Dweik et al. (2018, Theorem 3) and is not point-equivalent (`IsPointEquivOn`)
on any open subset of `example45Domain` to $L_{4;1}$ with smooth non-vanishing coefficient
$\bar{a}$. -/
theorem remark46_not_point_linearizable {z₀ : Jet2} (hz₀ : z₀ ∈ example45Domain) :
    invI4 example45RHS z₀ ≠ 0 ∧
    ∀ (V : Set Jet2), V ⊆ example45Domain → z₀ ∈ V →
      ∀ (abar : ℝ → ℝ) (φ ψ χ : Jet1 → ℝ),
        (∀ z ∈ V, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧ abar (φ (projJet1 z)) ≠ 0) →
        ¬ IsPointEquivOn V example45RHS (canonicalL41 abar) φ ψ χ := by
  have hi4 : invI4 example45RHS z₀ ≠ 0 := by
    rw [invI4_example45 z₀]
    exact neg_ne_zero.mpr hz₀.1
  exact ⟨hi4, fun V hVU hz₀V abar φ ψ χ ha ↦
    not_pointEquivOn_canonicalL41_of_invI4_ne_zero
      (contDiffOn_example45RHS.mono hVU) hz₀V hi4 ha⟩

end Papers.arxiv_2605_06704
