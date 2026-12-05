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

public import Papers.arxiv_2605_06704.CanonicalForms

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Constructive Contact Transformations via Invariant Coframes

This module formalizes Section 4 (Proposition 4.1 and Proposition 4.2, equations `(4.3)`–`(4.19)`)
of Abuloha, Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`), constructing contact
transformations linearizing a third-order ODE $u''' = f(x, u, p, q)$ to the canonical forms
$L_{5;1}$ ($\bar{u}''' = s\bar{u}' + \bar{u}$) and $L_{4;1}$ ($\bar{u}''' = \bar{a}(\bar{x})^3
\bar{u}$) from the invariant five-dimensional coframe on $M^{(1)} = M \times G_5$:

1. **Five-symmetry canonical form $L_{5;1}$ (Proposition 4.1, equations `(4.3)`–`(4.7)`)**:
   - `prop41TargetMat` and `IsProp41PdeSolutionOn` encode the $5 \times 5$ coframe pullback
     identity `(4.7)` and the three-step first-order PDE system `(4.3)`–`(4.5)` for
     $(a_1, \varphi, \psi, \chi, \eta)$.
   - `prop41_coframe_system_iff_pde` establishes the exact equivalence between the $5 \times 5$
     invariant coframe pullback relation `(4.7)` and the PDE system `(4.3)`–`(4.5)`.
   - `prop41_construct_contact_equiv` proves that any smooth solution $(a_1, \varphi, \psi, \chi,
     \eta)$ of `(4.3)`–`(4.5)` defines a non-degenerate contact transformation
     $(\varphi_0, \psi_0, \chi_0)$ on $J^1$ (with $3 \times 3$ Jacobian determinant $a_1^2 \neq 0$
     and prolonged $4 \times 4$ Jacobian determinant $a_1^3 / J_3^2 \neq 0$) realizing contact
     equivalence `IsContactEquivOn U f (canonicalL51 s) φ₀ ψ₀ χ₀`.
2. **Four-symmetry canonical form $L_{4;1}$ (Proposition 4.2, equations `(4.10)`–`(4.19)`)**:
   - `prop42TargetMat` and `IsProp42PdeSolutionOn` encode the $5 \times 5$ coframe pullback
     identity `(4.19)` and the five-step first-order PDE system `(4.10)`–`(4.14)` for
     $(H, b, a_1, \varphi, \psi, \chi, \eta)$.
   - `prop42_coframe_system_iff_pde` establishes the exact equivalence between the $5 \times 5$
     invariant coframe pullback relation `(4.19)` and the PDE system `(4.10)`–`(4.14)`.
   - `prop42_construct_contact_equiv` proves that any smooth solution $(H, b, a_1, \varphi, \psi,
     \chi, \eta)$ of `(4.10)`–`(4.14)` defines a non-degenerate contact transformation
     $(\varphi_0, \psi_0, \chi_0)$ on $J^1$ (with $3 \times 3$ Jacobian determinant $a_1^2 \neq 0$
     and prolonged $4 \times 4$ Jacobian determinant $b^2 a_1^3 / J_3^2 \neq 0$) realizing contact
     equivalence `IsContactEquivOn U f (canonicalL41 abar) φ₀ ψ₀ χ₀`.

## Main declarations

- `Papers.arxiv_2605_06704.prop41TargetMat`, `Papers.arxiv_2605_06704.prop41CoframeMat`,
  `Papers.arxiv_2605_06704.IsProp41PdeSolutionOn`
- `Papers.arxiv_2605_06704.prop41_coframe_system_iff_pde`,
  `Papers.arxiv_2605_06704.prop41_construct_contact_equiv`
- `Papers.arxiv_2605_06704.prop42TargetMat`, `Papers.arxiv_2605_06704.prop42CoframeMat`,
  `Papers.arxiv_2605_06704.IsProp42PdeSolutionOn`
- `Papers.arxiv_2605_06704.prop42_coframe_system_iff_pde`,
  `Papers.arxiv_2605_06704.prop42_construct_contact_equiv`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Proposition 4.1 (`(4.3)`–`(4.7)`) and Proposition 4.2 (`(4.10)`–`(4.19)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Differential calculus and smoothness helpers on `Jet2` and `Jet1` -/

private theorem mkJet2_eq (x u p q : ℝ) : mkJet2 x u p q = ![x, u, p, q] := rfl
private theorem mkJet1_eq (x u p : ℝ) : mkJet1 x u p = ![x, u, p] := rfl
private theorem projJet1_eq (z : Jet2) :
    projJet1 z = mkJet1 (xCoord z) (uCoord z) (pCoord z) := rfl
private theorem jet1Partial_eq (i : Fin 3) (h : Jet1 → ℝ) (w : Jet1) :
    jet1Partial i h w = deriv (fun t : ℝ ↦ h (Function.update w i (w i + t))) 0 := rfl
private theorem totalDerivVec_eq (f : Jet2 → ℝ) (z : Jet2) :
    totalDerivVec f z = ![1, pCoord z, qCoord z, f z] := rfl
private theorem inStructureGroupG_eq (S : Matrix (Fin 4) (Fin 4) ℝ) :
    inStructureGroupG S ↔
      S 0 1 = 0 ∧ S 0 2 = 0 ∧ S 0 3 = 0 ∧ S 1 2 = 0 ∧ S 1 3 = 0 ∧
      S 2 3 = 0 ∧ S 3 2 = 0 ∧ S 0 0 * S 1 1 * S 2 2 * S 3 3 ≠ 0 := Iff.rfl
private theorem fin3_vec_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private theorem contDiffAt_realCbrt {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ realCbrt x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : realCbrt =ᶠ[𝓝 x] fun t ↦ -((-t) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      rw [realCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]
    exact (((Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr hx)).comp x
      contDiffAt_id.neg).neg).congr_of_eventuallyEq hev
  · have hev : realCbrt =ᶠ[𝓝 x] fun t ↦ t ^ ((1 : ℝ) / 3) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      rw [realCbrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h)]
    exact (Real.contDiffAt_rpow_const_of_ne hx).congr_of_eventuallyEq hev

private theorem jet2Line_eq_add_single (z : Jet2) (i : Fin 4) (t : ℝ) :
    jet2Line z i t = z + t • Pi.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [Pi.single_eq_same]
  · simp [hji, Pi.single_eq_of_ne]

private theorem jet2Partial_eq_fderiv {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) :
    jet2Partial i g z = fderiv ℝ g z (Pi.single i 1) := by
  have hline : (fun t : ℝ ↦ g (jet2Line z i t)) =
      g ∘ (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) := by
    funext t; rw [jet2Line_eq_add_single]; rfl
  have hd1 : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
  have hgz : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivAt
  rw [jet2Partial_eq_deriv, hline, (hgz.comp_hasDerivAt 0 hd1).deriv]

private theorem fderiv_jet2_apply {g : Jet2 → ℝ} {z : Jet2} (hg : DifferentiableAt ℝ g z)
    (v : Jet2) :
    fderiv ℝ g z v =
      partialX g z * v 0 + partialU g z * v 1 + partialP g z * v 2 + partialQ g z * v 3 := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
      v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv hg,
    partialX_def, partialU_def, partialP_def, partialQ_def]
  ring

private theorem fderiv_jet2_eq_coframe {f g : Jet2 → ℝ} {z : Jet2} (hg : DifferentiableAt ℝ g z)
    (v : Jet2) :
    fderiv ℝ g z v =
      partialU g z * baseCoframe f 0 z (fun _ ↦ v) +
      partialP g z * baseCoframe f 1 z (fun _ ↦ v) +
      partialQ g z * baseCoframe f 2 z (fun _ ↦ v) +
      totalDeriv f g z * baseCoframe f 3 z (fun _ ↦ v) := by
  rw [fderiv_jet2_apply hg v, totalDeriv_def, baseCoframe_apply_vec, baseCoframe_apply_vec,
    baseCoframe_apply_vec, baseCoframe_apply_vec]
  ring

private theorem totalDeriv_eq_fderiv_vec {f g : Jet2 → ℝ} {z : Jet2} (hg : DifferentiableAt ℝ g z) :
    totalDeriv f g z = fderiv ℝ g z (totalDerivVec f z) := by
  rw [fderiv_jet2_eq_coframe hg (totalDerivVec f z), baseCoframe_totalDerivVec,
    baseCoframe_totalDerivVec, baseCoframe_totalDerivVec, baseCoframe_totalDerivVec]
  norm_num

private theorem coframe_basis_unique {f : Jet2 → ℝ} {z : Jet2} {α₀ α₁ α₂ α₃ β₀ β₁ β₂ β₃ : ℝ} :
    (∀ v : Jet2,
      α₀ * baseCoframe f 0 z (fun _ ↦ v) + α₁ * baseCoframe f 1 z (fun _ ↦ v) +
      α₂ * baseCoframe f 2 z (fun _ ↦ v) + α₃ * baseCoframe f 3 z (fun _ ↦ v) =
      β₀ * baseCoframe f 0 z (fun _ ↦ v) + β₁ * baseCoframe f 1 z (fun _ ↦ v) +
      β₂ * baseCoframe f 2 z (fun _ ↦ v) + β₃ * baseCoframe f 3 z (fun _ ↦ v)) ↔
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ ∧ α₃ = β₃ := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ _ ↦ by rw [h0, h1, h2, h3]⟩
  have h1 := h ![0, 1, 0, 0]
  have h2 := h ![0, 0, 1, 0]
  have h3 := h ![0, 0, 0, 1]
  have h4 := h (totalDerivVec f z)
  simp only [baseCoframe_totalDerivVec] at h4
  simp only [baseCoframe_apply_vec] at h1 h2 h3
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private theorem contDiffOn_jet2Partial {U : Set Jet2} (hU : IsOpen U) {g : Jet2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (jet2Partial i g) U := by
  intro z hz
  have hgz : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hU.mem_nhds hz)
  have hfd : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ g y (Pi.single i 1)) z :=
    (hgz.fderiv_right_succ).clm_apply contDiffAt_const
  have hev : jet2Partial i g =ᶠ[𝓝 z] fun y ↦ fderiv ℝ g y (Pi.single i 1) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact jet2Partial_eq_fderiv ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
  exact (hfd.congr_of_eventuallyEq hev).contDiffWithinAt

private theorem contDiffOn_totalDeriv {U : Set Jet2} (hU : IsOpen U) {f g : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (totalDeriv f g) U := by
  have heq : totalDeriv f g = fun z ↦
      jet2Partial 0 g z + z 2 * jet2Partial 1 g z + z 3 * jet2Partial 2 g z +
        f z * jet2Partial 3 g z := by
    funext z
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def, pCoord_def,
      qCoord_def]
  rw [heq]
  have h2 : ContDiffOn ℝ ∞ (fun z : Jet2 ↦ z 2) U := (contDiff_pi.mp contDiff_id 2).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun z : Jet2 ↦ z 3) U := (contDiff_pi.mp contDiff_id 3).contDiffOn
  exact (((contDiffOn_jet2Partial hU hg 0).add (h2.mul (contDiffOn_jet2Partial hU hg 1))).add
    (h3.mul (contDiffOn_jet2Partial hU hg 2))).add (hf.mul (contDiffOn_jet2Partial hU hg 3))

private theorem contDiffOn_invariants {U : Set Jet2} (hU : IsOpen U) {f : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hi3 : ∀ z ∈ U, invI3 f z ≠ 0) :
    ContDiffOn ℝ ∞ (invI1 f) U ∧ ContDiffOn ℝ ∞ (invI2 f) U ∧
    ContDiffOn ℝ ∞ (invJ3 f) U ∧ ContDiffOn ℝ ∞ (invI4 f) U ∧
    ContDiffOn ℝ ∞ (invI5 f) U ∧ ContDiffOn ℝ ∞ (invI7 f) U := by
  have h1 : ContDiffOn ℝ ∞ (invI1 f) U := by
    have heq : invI1 f = fun z ↦ -jet2Partial 3 f z := by
      funext z; rw [invI1_def, partialQ_def]
    rw [heq]; exact (contDiffOn_jet2Partial hU hf 3).neg
  have h2 : ContDiffOn ℝ ∞ (invI2 f) U := by
    have heq : invI2 f = fun z ↦ -(2 / 9) * invI1 f z ^ 2 - jet2Partial 2 f z -
        (1 / 3) * totalDeriv f (invI1 f) z := by
      funext z; rw [invI2_def, partialP_def]
    rw [heq]
    exact ((contDiffOn_const.mul (h1.pow 2)).sub (contDiffOn_jet2Partial hU hf 2)).sub
      (contDiffOn_const.mul (contDiffOn_totalDeriv hU hf h1))
  have h3 : ContDiffOn ℝ ∞ (invI3 f) U := by
    have heq : invI3 f = fun z ↦ -(1 / 3) * invI1 f z * invI2 f z - jet2Partial 1 f z -
        (1 / 2) * totalDeriv f (invI2 f) z := by
      funext z; rw [invI3_def, partialU_def]
    rw [heq]
    exact (((contDiffOn_const.mul h1).mul h2).sub (contDiffOn_jet2Partial hU hf 1)).sub
      (contDiffOn_const.mul (contDiffOn_totalDeriv hU hf h2))
  have hj3 : ContDiffOn ℝ ∞ (invJ3 f) U := by
    intro z hz
    have hcomp := (contDiffAt_realCbrt (hi3 z hz)).comp z (h3.contDiffAt (hU.mem_nhds hz))
    have hev : (realCbrt ∘ invI3 f) = invJ3 f := by funext y; simp [invJ3_def]
    rw [← hev]; exact hcomp.contDiffWithinAt
  have h4 : ContDiffOn ℝ ∞ (invI4 f) U := by
    have heq : invI4 f = jet2Partial 3 (invJ3 f) := by
      funext z; rw [invI4_def, partialQ_def]
    rw [heq]; exact contDiffOn_jet2Partial hU hj3 3
  have h5 : ContDiffOn ℝ ∞ (invI5 f) U := by
    have heq : invI5 f = fun z ↦
        (invI1 f z * invJ3 f z + 3 * totalDeriv f (invJ3 f) z) / (3 * invJ3 f z ^ 2) := by
      funext z; rw [invI5_def]
    rw [heq]
    refine ((h1.mul hj3).add (contDiffOn_const.mul (contDiffOn_totalDeriv hU hf hj3))).div
      (contDiffOn_const.mul (hj3.pow 2)) (fun z hz ↦ ?_)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ((invJ3_ne_zero_iff f z).mpr (hi3 z hz)))
  have h7 : ContDiffOn ℝ ∞ (invI7 f) U := by
    have heq : invI7 f = fun z ↦ -jet2Partial 3 (invI5 f) z * invJ3 f z ^ 2 := by
      funext z; rw [invI7_def, partialQ_def]
    rw [heq]; exact (contDiffOn_jet2Partial hU h5 3).neg.mul (hj3.pow 2)
  exact ⟨h1, h2, hj3, h4, h5, h7⟩

private theorem isOpen_projJet1_image {U₁ : Set Jet1} (hU₁ : IsOpen U₁) {U : Set Jet2}
    (hU : IsOpen U) :
    IsOpen {w ∈ U₁ | ∃ z ∈ U, projJet1 z = w} := by
  change IsOpen (U₁ ∩ {w | ∃ z ∈ U, projJet1 z = w})
  refine hU₁.inter (Metric.isOpen_iff.mpr ?_)
  rintro w ⟨z, hzU, hzw⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU z hzU
  refine ⟨r, hrpos, fun w' hw' ↦ ⟨![w' 0, w' 1, w' 2, z 3], hrsub ?_, ?_⟩⟩
  · simp only [Metric.mem_ball, dist_pi_lt_iff hrpos] at hw' ⊢
    intro i
    fin_cases i
    · simpa [← hzw, projJet1_eq, mkJet1_eq, xCoord_def] using hw' 0
    · simpa [← hzw, projJet1_eq, mkJet1_eq, uCoord_def] using hw' 1
    · simpa [← hzw, projJet1_eq, mkJet1_eq, pCoord_def] using hw' 2
    · simpa using hrpos
  · ext i; fin_cases i <;> rfl

private theorem jet2Partial_lift_jet1 (h : Jet1 → ℝ) (z : Jet2) (i : Fin 3) :
    jet2Partial (Fin.castSucc i) (fun y ↦ h (projJet1 y)) z = jet1Partial i h (projJet1 z) := by
  have hline : (fun t : ℝ ↦ h (projJet1 (jet2Line z (Fin.castSucc i) t))) =
      fun t : ℝ ↦ h (Function.update (projJet1 z) i ((projJet1 z) i + t)) := by
    funext t; congr 1; ext k
    fin_cases k <;> fin_cases i <;>
      simp [projJet1_eq, mkJet1_eq, xCoord_def, uCoord_def, pCoord_def]
  rw [jet2Partial_eq_deriv, jet1Partial_eq, hline]

private theorem det_jet1_jac_formula {φ₀ ψ₀ χ₀ : Jet1 → ℝ} {w : Jet1} {a₁v : ℝ}
    (hdx : jet1Partial 0 ψ₀ w - χ₀ w * jet1Partial 0 φ₀ w = -w 2 * a₁v)
    (hdu : jet1Partial 1 ψ₀ w - χ₀ w * jet1Partial 1 φ₀ w = a₁v)
    (hdp : jet1Partial 2 ψ₀ w - χ₀ w * jet1Partial 2 φ₀ w = 0) (q : ℝ) :
    (Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ₀, ψ₀, χ₀] i) w).det =
      a₁v * ((jet1Partial 0 φ₀ w + w 2 * jet1Partial 1 φ₀ w + q * jet1Partial 2 φ₀ w) *
        jet1Partial 2 χ₀ w -
        jet1Partial 2 φ₀ w *
        (jet1Partial 0 χ₀ w + w 2 * jet1Partial 1 χ₀ w + q * jet1Partial 2 χ₀ w)) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fin3_vec_two]
  linear_combination
    (jet1Partial 2 φ₀ w * jet1Partial 1 χ₀ w - jet1Partial 1 φ₀ w * jet1Partial 2 χ₀ w) * hdx +
    (jet1Partial 0 φ₀ w * jet1Partial 2 χ₀ w - jet1Partial 2 φ₀ w * jet1Partial 0 χ₀ w) * hdu +
    (jet1Partial 1 φ₀ w * jet1Partial 0 χ₀ w - jet1Partial 0 φ₀ w * jet1Partial 1 χ₀ w) * hdp

private theorem det_fderiv_prolong_eq {φ ψ χ η : Jet2 → ℝ} {z : Jet2}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z)
    (hχ : DifferentiableAt ℝ χ z) (hη : DifferentiableAt ℝ η z)
    (hqφ : partialQ φ z = 0) (hqψ : partialQ ψ z = 0) (hqχ : partialQ χ z = 0) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (fderiv ℝ (fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)) z).toLinearMap).det =
      (Matrix.of fun i j : Fin 3 ↦ jet2Partial (Fin.castSucc j) (![φ, ψ, χ] i) z).det *
        partialQ η z := by
  let Φ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
  have hΦ : ∀ i : Fin 4, DifferentiableAt ℝ (fun y ↦ Φ y i) z := by
    intro i; fin_cases i <;> simpa [Φ, mkJet2_eq]
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
    (fderiv ℝ Φ z).toLinearMap
  have hentry : ∀ (i j : Fin 4), M i j = jet2Partial j (![φ, ψ, χ, η] i) z := by
    intro i j
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
      Pi.basisFun_repr, fderiv_pi hΦ, ContinuousLinearMap.pi_apply,
      ← jet2Partial_eq_fderiv (hΦ i)]
    fin_cases i <;> rfl
  have h03 : M 0 3 = 0 := by rw [hentry, ← partialQ_def]; exact hqφ
  have h13 : M 1 3 = 0 := by rw [hentry, ← partialQ_def]; exact hqψ
  have h23 : M 2 3 = 0 := by rw [hentry, ← partialQ_def]; exact hqχ
  have h33 : M 3 3 = partialQ η z := by rw [hentry, ← partialQ_def]; rfl
  have hsub : M.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove =
      Matrix.of fun i j : Fin 3 ↦ jet2Partial (Fin.castSucc j) (![φ, ψ, χ] i) z := by
    ext i j
    have hsucc : ∀ k : Fin 3, (3 : Fin 4).succAbove k = Fin.castSucc k := by
      intro k; fin_cases k <;> rfl
    rw [Matrix.submatrix_apply, hsucc, hsucc, hentry]
    fin_cases i <;> rfl
  change M.det = _
  rw [Matrix.det_succ_column M 3, Fin.sum_univ_four]
  simp only [h03, h13, h23, h33, hsub, mul_zero, zero_mul, zero_add]
  norm_num [mul_comm]

private theorem build_contact_trans_and_jac {U₁ : Set Jet1} {U : Set Jet2}
    (hU₁ : IsOpen U₁) (hU : IsOpen U) {f : Jet2 → ℝ}
    {a₁₀ φ₀ ψ₀ χ₀ : Jet1 → ℝ} {η : Jet2 → ℝ}
    (ha₁₀ : ContDiffOn ℝ ∞ a₁₀ U₁) (hφ₀ : ContDiffOn ℝ ∞ φ₀ U₁)
    (hψ₀ : ContDiffOn ℝ ∞ ψ₀ U₁) (hχ₀ : ContDiffOn ℝ ∞ χ₀ U₁)
    (hφ : ContDiffOn ℝ ∞ (fun z ↦ φ₀ (projJet1 z)) U)
    (hψ : ContDiffOn ℝ ∞ (fun z ↦ ψ₀ (projJet1 z)) U)
    (hχ : ContDiffOn ℝ ∞ (fun z ↦ χ₀ (projJet1 z)) U)
    (hη : ContDiffOn ℝ ∞ η U)
    (hpt : ∀ z ∈ U,
      let a₁ := fun y ↦ a₁₀ (projJet1 y)
      let φ := fun y ↦ φ₀ (projJet1 y)
      let ψ := fun y ↦ ψ₀ (projJet1 y)
      let χ := fun y ↦ χ₀ (projJet1 y)
      partialQ φ z = 0 ∧ partialQ ψ z = 0 ∧ partialQ χ z = 0 ∧
      a₁ z ≠ 0 ∧ totalDeriv f φ z ≠ 0 ∧ partialQ η z ≠ 0 ∧
      η z = totalDeriv f χ z / totalDeriv f φ z ∧
      partialU ψ z - χ z * partialU φ z = a₁ z ∧
      partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
      partialP ψ z = χ z * partialP φ z ∧
      totalDeriv f φ z * partialP χ z - partialP φ z * totalDeriv f χ z = a₁ z) :
    let U₁' := {w ∈ U₁ | ∃ z ∈ U, projJet1 z = w}
    let φ : Jet2 → ℝ := fun z ↦ φ₀ (projJet1 z)
    let ψ : Jet2 → ℝ := fun z ↦ ψ₀ (projJet1 z)
    let χ : Jet2 → ℝ := fun z ↦ χ₀ (projJet1 z)
    IsContactTransOn U₁' φ₀ ψ₀ χ₀ a₁₀ ∧
      ContDiffOn ℝ ∞ (prolongContact f φ ψ χ) U ∧
      (∀ z ∈ U,
        (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
          (fderiv ℝ (prolongContact f φ ψ χ) z).toLinearMap).det ≠ 0) := by
  intro U₁' φ ψ χ
  have hU₁' : IsOpen U₁' := isOpen_projJet1_image hU₁ hU
  have hsub : U₁' ⊆ U₁ := fun _ hw ↦ hw.1
  have hcontact_pt : ∀ z ∈ U,
      (jet1Partial 0 ψ₀ (projJet1 z) - χ₀ (projJet1 z) * jet1Partial 0 φ₀ (projJet1 z) =
        -(projJet1 z) 2 * a₁₀ (projJet1 z)) ∧
      (jet1Partial 1 ψ₀ (projJet1 z) - χ₀ (projJet1 z) * jet1Partial 1 φ₀ (projJet1 z) =
        a₁₀ (projJet1 z)) ∧
      (jet1Partial 2 ψ₀ (projJet1 z) - χ₀ (projJet1 z) * jet1Partial 2 φ₀ (projJet1 z) = 0) ∧
      (Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ₀, ψ₀, χ₀] i) (projJet1 z)).det =
        a₁₀ (projJet1 z) ^ 2 := by
    intro z hz
    obtain ⟨hqφ, hqψ, hqχ, _, _, _, _, huψ, hxψ, hpψ, hjac⟩ := hpt z hz
    have hdx : jet1Partial 0 ψ₀ (projJet1 z) - χ₀ (projJet1 z) * jet1Partial 0 φ₀ (projJet1 z) =
        -(projJet1 z) 2 * a₁₀ (projJet1 z) := by
      rw [← jet2Partial_lift_jet1 ψ₀ z 0, ← jet2Partial_lift_jet1 φ₀ z 0]
      change partialX ψ z - χ z * partialX φ z = -(projJet1 z) 2 * a₁₀ (projJet1 z)
      have hp : (projJet1 z) 2 = pCoord z := rfl
      rw [hp]; linarith
    have hdu : jet1Partial 1 ψ₀ (projJet1 z) - χ₀ (projJet1 z) * jet1Partial 1 φ₀ (projJet1 z) =
        a₁₀ (projJet1 z) := by
      rw [← jet2Partial_lift_jet1 ψ₀ z 1, ← jet2Partial_lift_jet1 φ₀ z 1]
      exact huψ
    have hdp : jet1Partial 2 ψ₀ (projJet1 z) - χ₀ (projJet1 z) * jet1Partial 2 φ₀ (projJet1 z) =
        0 := by
      rw [← jet2Partial_lift_jet1 ψ₀ z 2, ← jet2Partial_lift_jet1 φ₀ z 2]
      change partialP ψ z - χ z * partialP φ z = 0
      rw [hpψ]; ring
    have hdet := det_jet1_jac_formula hdx hdu hdp (qCoord z)
    have hφtd : jet1Partial 0 φ₀ (projJet1 z) + (projJet1 z) 2 * jet1Partial 1 φ₀ (projJet1 z) +
        qCoord z * jet1Partial 2 φ₀ (projJet1 z) = totalDeriv f φ z := by
      rw [← jet2Partial_lift_jet1 φ₀ z 0, ← jet2Partial_lift_jet1 φ₀ z 1,
        ← jet2Partial_lift_jet1 φ₀ z 2]
      change partialX φ z + (projJet1 z) 2 * partialU φ z + qCoord z * partialP φ z =
        totalDeriv f φ z
      have hp : (projJet1 z) 2 = pCoord z := rfl
      rw [hp, totalDeriv_def, hqφ]; ring
    have hχtd : jet1Partial 0 χ₀ (projJet1 z) + (projJet1 z) 2 * jet1Partial 1 χ₀ (projJet1 z) +
        qCoord z * jet1Partial 2 χ₀ (projJet1 z) = totalDeriv f χ z := by
      rw [← jet2Partial_lift_jet1 χ₀ z 0, ← jet2Partial_lift_jet1 χ₀ z 1,
        ← jet2Partial_lift_jet1 χ₀ z 2]
      change partialX χ z + (projJet1 z) 2 * partialU χ z + qCoord z * partialP χ z =
        totalDeriv f χ z
      have hp : (projJet1 z) 2 = pCoord z := rfl
      rw [hp, totalDeriv_def, hqχ]; ring
    have hφp : jet1Partial 2 φ₀ (projJet1 z) = partialP φ z := by
      rw [← jet2Partial_lift_jet1 φ₀ z 2]; rfl
    have hχp : jet1Partial 2 χ₀ (projJet1 z) = partialP χ z := by
      rw [← jet2Partial_lift_jet1 χ₀ z 2]; rfl
    rw [hφtd, hχtd, hφp, hχp, hjac] at hdet
    exact ⟨hdx, hdu, hdp, by rw [hdet]; ring⟩
  have htrans : IsContactTransOn U₁' φ₀ ψ₀ χ₀ a₁₀ :=
    { open_domain := hU₁'
      smooth_φ := hφ₀.mono hsub
      smooth_ψ := hψ₀.mono hsub
      smooth_χ := hχ₀.mono hsub
      smooth_lam := ha₁₀.mono hsub
      lam_ne_zero := by rintro _ ⟨_, z, hz, rfl⟩; exact (hpt z hz).2.2.2.1
      contact_dx := by rintro _ ⟨_, z, hz, rfl⟩; exact (hcontact_pt z hz).1
      contact_du := by rintro _ ⟨_, z, hz, rfl⟩; exact (hcontact_pt z hz).2.1
      contact_dp := by rintro _ ⟨_, z, hz, rfl⟩; exact (hcontact_pt z hz).2.2.1
      det_ne_zero := by
        rintro _ ⟨_, z, hz, rfl⟩
        rw [(hcontact_pt z hz).2.2.2]
        exact pow_ne_zero 2 (hpt z hz).2.2.2.1 }
  let Φ₀ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
  have hprolong_eq : ∀ z ∈ U, prolongContact f φ ψ χ z = Φ₀ z := by
    intro z hz; rw [prolongContact_def, ← (hpt z hz).2.2.2.2.2.2.1]
  have hΦ₀_smooth : ContDiffOn ℝ ∞ Φ₀ U := by
    have heq : Φ₀ = fun y ↦ ![φ y, ψ y, χ y, η y] := by
      funext y; ext i; fin_cases i <;> rfl
    rw [heq, contDiffOn_pi]; intro i; fin_cases i <;> assumption
  refine ⟨htrans, hΦ₀_smooth.congr hprolong_eq, fun z hz ↦ ?_⟩
  have hev : prolongContact f φ ψ χ =ᶠ[𝓝 z] Φ₀ := by
    filter_upwards [hU.mem_nhds hz] with y hy; exact hprolong_eq y hy
  rw [hev.fderiv_eq]
  have hdφ := (hφ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  have hdψ := (hψ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  have hdχ := (hχ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  have hdη := (hη.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  obtain ⟨hqφ, hqψ, hqχ, ha₁ne, _, hqηne, _⟩ := hpt z hz
  rw [det_fderiv_prolong_eq hdφ hdψ hdχ hdη hqφ hqψ hqχ]
  have h3eq : (Matrix.of fun i j : Fin 3 ↦
      jet2Partial (Fin.castSucc j) (![φ, ψ, χ] i) z).det = a₁₀ (projJet1 z) ^ 2 := by
    rw [← (hcontact_pt z hz).2.2.2]
    congr 1; ext i j; fin_cases i <;> exact jet2Partial_lift_jet1 _ z j
  rw [h3eq]
  exact mul_ne_zero (pow_ne_zero 2 ha₁ne) hqηne

/-! ### 2. Proposition 4.1: construction of contact transformations to `L_{5;1}` -/

/-- Target $5 \times 5$ invariant coframe matrix of equation `(4.7)` in Proposition 4.1
reducing the third-order ODE $u''' = f(x, u, p, q)$ to the five-symmetry canonical form
$L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$. -/
def prop41TargetMat (f : Jet2 → ℝ) (z : Jet2) (s a₁ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![a₁, 0, 0, 0, 0],
    ![-invI5 f z * a₁, -a₁ / invJ3 f z, 0, 0, 0],
    ![((s + invI5 f z ^ 2) / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * a₁,
      (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * a₁,
      a₁ / invJ3 f z ^ 2, 0, 0],
    ![-invI7 f z, -invI4 f z, 0, -invJ3 f z, 0],
    ![invQ f z, invI7 f z / invJ3 f z - invI4 f z * invI5 f z, 0, -invJ3 f z * invI5 f z, 1 / a₁]]

/-- Reduced $4 \times 4$ coframe transition matrix $S \in G_5$ extracted from the upper-left block
of `prop41TargetMat`. -/
def prop41CoframeMat (f : Jet2 → ℝ) (s : ℝ) (a₁ : Jet2 → ℝ) (z : Jet2) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.submatrix (prop41TargetMat f z s (a₁ z)) Fin.castSucc Fin.castSucc

/-- Five-dimensional coframe vector $(\omega^1(v), \omega^2(v), \omega^3(v), \omega^4(v), da_1(v))$
on `Jet2` at `z` evaluated on a tangent vector `v : Jet2` (equation `(2.35)`). -/
def coframe5 (f : Jet2 → ℝ) (a₁ : Jet2 → ℝ) (z v : Jet2) : Fin 5 → ℝ :=
  ![baseCoframe f 0 z (fun _ ↦ v),
    baseCoframe f 1 z (fun _ ↦ v),
    baseCoframe f 2 z (fun _ ↦ v),
    baseCoframe f 3 z (fun _ ↦ v),
    fderiv ℝ a₁ z v]

/-- Left-hand side $(\Phi^*\bar{\omega}^1(v), \Phi^*\bar{\omega}^2(v), \Phi^*\bar{\omega}^3(v),
\Phi^*\bar{\omega}^4(v), 0)$ of equation `(4.7)` for `L_{5;1}` at `z` along `v`. -/
def prop41PullbackLhs (s : ℝ) (φ ψ χ η : Jet2 → ℝ) (z v : Jet2) : Fin 5 → ℝ :=
  let Φ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
  ![baseCoframe (canonicalL51 s) 0 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    baseCoframe (canonicalL51 s) 1 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    baseCoframe (canonicalL51 s) 2 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    baseCoframe (canonicalL51 s) 3 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    0]

/-- First-order PDE system of Steps 1, 2, and 3 (equations `(4.3)`, `(4.4)`, and `(4.5)`) of
Proposition 4.1 constructing a contact transformation linearizing $u''' = f$ to $L_{5;1}$. -/
def IsProp41PdeSolutionOn (U : Set Jet2) (f : Jet2 → ℝ) (s : ℝ)
    (a₁ φ ψ χ η : Jet2 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ a₁ U ∧
  ContDiffOn ℝ ∞ φ U ∧
  ContDiffOn ℝ ∞ ψ U ∧
  ContDiffOn ℝ ∞ χ U ∧
  ContDiffOn ℝ ∞ η U ∧
  (∀ z ∈ U,
    partialQ a₁ z = 0 ∧ partialQ φ z = 0 ∧ partialQ ψ z = 0 ∧ partialQ χ z = 0 ∧
    a₁ z ≠ 0 ∧ invI3 f z ≠ 0 ∧
    χ z = totalDeriv f ψ z / totalDeriv f φ z ∧
    η z = totalDeriv f χ z / totalDeriv f φ z ∧
    totalDeriv f a₁ z = invJ3 f z * invI5 f z * a₁ z ∧
    partialU a₁ z = -invQ f z * a₁ z ∧
    partialP a₁ z = (invI4 f z * invI5 f z - invI7 f z / invJ3 f z) * a₁ z ∧
    totalDeriv f φ z = -invJ3 f z ∧
    partialU φ z = -invI7 f z ∧
    partialP φ z = -invI4 f z ∧
    let fbar := s * χ z + ψ z
    totalDeriv f η z = -invJ3 f z * fbar ∧
    partialU η z =
      ((s + invI5 f z ^ 2) / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * a₁ z - invI7 f z * fbar ∧
    partialP η z =
      (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * a₁ z - invI4 f z * fbar ∧
    partialQ η z = a₁ z / invJ3 f z ^ 2 ∧
    totalDeriv f χ z = -invJ3 f z * η z ∧
    partialU χ z = -invI5 f z * a₁ z - invI7 f z * η z ∧
    partialP χ z = -a₁ z / invJ3 f z - invI4 f z * η z ∧
    invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) ∧
    partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
    partialP ψ z = -invI4 f z * χ z)

private theorem prop41_pointwise_iff {f : Jet2 → ℝ} {s : ℝ} {a₁ φ ψ χ η : Jet2 → ℝ} {z : Jet2}
    (ha₁ : DifferentiableAt ℝ a₁ z) (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) (hχ : DifferentiableAt ℝ χ z) (hη : DifferentiableAt ℝ η z)
    (hqa : partialQ a₁ z = 0) (hqφ : partialQ φ z = 0)
    (hqψ : partialQ ψ z = 0) (hqχ : partialQ χ z = 0)
    (ha₁ne : a₁ z ≠ 0) (hi3ne : invI3 f z ≠ 0) :
    (∀ v : Jet2, prop41PullbackLhs s φ ψ χ η z v =
      (prop41TargetMat f z s (a₁ z)).mulVec (coframe5 f a₁ z v)) ↔
      (χ z = totalDeriv f ψ z / totalDeriv f φ z ∧
      η z = totalDeriv f χ z / totalDeriv f φ z ∧
      totalDeriv f a₁ z = invJ3 f z * invI5 f z * a₁ z ∧
      partialU a₁ z = -invQ f z * a₁ z ∧
      partialP a₁ z = (invI4 f z * invI5 f z - invI7 f z / invJ3 f z) * a₁ z ∧
      totalDeriv f φ z = -invJ3 f z ∧
      partialU φ z = -invI7 f z ∧
      partialP φ z = -invI4 f z ∧
      let fbar := s * χ z + ψ z
      totalDeriv f η z = -invJ3 f z * fbar ∧
      partialU η z =
        ((s + invI5 f z ^ 2) / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * a₁ z - invI7 f z * fbar ∧
      partialP η z =
        (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * a₁ z - invI4 f z * fbar ∧
      partialQ η z = a₁ z / invJ3 f z ^ 2 ∧
      totalDeriv f χ z = -invJ3 f z * η z ∧
      partialU χ z = -invI5 f z * a₁ z - invI7 f z * η z ∧
      partialP χ z = -a₁ z / invJ3 f z - invI4 f z * η z ∧
      invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) ∧
      partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
      partialP ψ z = -invI4 f z * χ z) := by
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3ne
  let Φ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
  have hΦ : ∀ i : Fin 4, DifferentiableAt ℝ (fun y ↦ Φ y i) z := by
    intro i; fin_cases i <;> simpa [Φ, mkJet2_eq]
  have hcomp : ∀ v : Jet2,
      fderiv ℝ Φ z v = ![fderiv ℝ φ z v, fderiv ℝ ψ z v, fderiv ℝ χ z v, fderiv ℝ η z v] := by
    intro v; ext i; rw [fderiv_pi hΦ, ContinuousLinearMap.pi_apply]; fin_cases i <;> rfl
  have hrow_iff :
      (∀ v : Jet2, prop41PullbackLhs s φ ψ χ η z v =
        (prop41TargetMat f z s (a₁ z)).mulVec (coframe5 f a₁ z v)) ↔
      (partialU ψ z - χ z * partialU φ z = a₁ z ∧
       partialP ψ z - χ z * partialP φ z = 0 ∧
       partialQ ψ z - χ z * partialQ φ z = 0 ∧
       totalDeriv f ψ z - χ z * totalDeriv f φ z = 0) ∧
      (partialU χ z - η z * partialU φ z = -invI5 f z * a₁ z ∧
       partialP χ z - η z * partialP φ z = -a₁ z / invJ3 f z ∧
       partialQ χ z - η z * partialQ φ z = 0 ∧
       totalDeriv f χ z - η z * totalDeriv f φ z = 0) ∧
      (partialU η z - (s * χ z + ψ z) * partialU φ z =
          ((s + invI5 f z ^ 2) / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * a₁ z ∧
       partialP η z - (s * χ z + ψ z) * partialP φ z =
          (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * a₁ z ∧
       partialQ η z - (s * χ z + ψ z) * partialQ φ z = a₁ z / invJ3 f z ^ 2 ∧
       totalDeriv f η z - (s * χ z + ψ z) * totalDeriv f φ z = 0) ∧
      (partialU φ z = -invI7 f z ∧ partialP φ z = -invI4 f z ∧
       partialQ φ z = 0 ∧ totalDeriv f φ z = -invJ3 f z) ∧
      (0 = invQ f z + 1 / a₁ z * partialU a₁ z ∧
       0 = (invI7 f z / invJ3 f z - invI4 f z * invI5 f z) + 1 / a₁ z * partialP a₁ z ∧
       0 = 1 / a₁ z * partialQ a₁ z ∧
       0 = -invJ3 f z * invI5 f z + 1 / a₁ z * totalDeriv f a₁ z) := by
    simp only [funext_iff, Fin.forall_fin_succ, Fin.isValue, prop41PullbackLhs, prop41TargetMat,
      coframe5, mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.head_cons, Matrix.tail_cons, baseCoframe_apply_vec, canonicalL51_def, mkJet2_u,
      mkJet2_p, mkJet2_q]
    simp only [Φ, hcomp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, forall_and,
      Fin.forall_fin_zero, and_true]
    simp only [fderiv_jet2_eq_coframe (f := f) hφ, fderiv_jet2_eq_coframe (f := f) hψ,
      fderiv_jet2_eq_coframe (f := f) hχ, fderiv_jet2_eq_coframe (f := f) hη,
      fderiv_jet2_eq_coframe (f := f) ha₁]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;>
      · refine Iff.trans (forall_congr' fun v ↦ ?_) (coframe_basis_unique (f := f) (z := z))
        simp only [baseCoframe_apply_vec, one_div]
        constructor <;> intro h <;> linear_combination h
  rw [hrow_iff]
  constructor
  · rintro ⟨⟨huψ, hpψ, _, hdψ⟩, ⟨huχ, hpχ, _, hdχ⟩, ⟨huη, hpη, hqη, hdη⟩,
      ⟨huφ, hpφ, _, hdφ⟩, ⟨hua, hpa, _, hda⟩⟩
    have hχeq : χ z = totalDeriv f ψ z / totalDeriv f φ z := by
      rw [hdφ] at hdψ ⊢
      have : totalDeriv f ψ z = -invJ3 f z * χ z := by linarith
      rw [this]; field_simp
    have hηeq : η z = totalDeriv f χ z / totalDeriv f φ z := by
      rw [hdφ] at hdχ ⊢
      have : totalDeriv f χ z = -invJ3 f z * η z := by linarith
      rw [this]; field_simp
    have hxψ : partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z := by
      have htot := hdψ
      rw [totalDeriv_def, totalDeriv_def, hqψ, hqφ] at htot
      linear_combination htot - pCoord z * huψ - qCoord z * hpψ
    have hψu_rel : invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) := by
      have hdψ' : totalDeriv f ψ z = -invJ3 f z * χ z := by rw [hdφ] at hdψ; linarith
      rw [huφ] at huψ
      rw [hdψ']
      linear_combination -invJ3 f z * huψ
    refine ⟨hχeq, hηeq, ?_, ?_, ?_, hdφ, huφ, hpφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hψu_rel, hxψ, ?_⟩
    · field_simp at hda; linarith
    · field_simp at hua; linarith
    · have hpa' : 1 / a₁ z * partialP a₁ z =
          invI4 f z * invI5 f z - invI7 f z / invJ3 f z := by linarith
      calc partialP a₁ z = a₁ z * (1 / a₁ z * partialP a₁ z) := by field_simp
        _ = (invI4 f z * invI5 f z - invI7 f z / invJ3 f z) * a₁ z := by rw [hpa']; ring
    · rw [hdφ] at hdη; linarith
    · rw [huφ] at huη; linarith
    · rw [hpφ] at hpη; linarith
    · rw [hqφ] at hqη; linarith
    · rw [hdφ] at hdχ; linarith
    · rw [huφ] at huχ; linarith
    · rw [hpφ] at hpχ; linarith
    · rw [hpφ] at hpψ; linarith
  · rintro ⟨hχeq, hηeq, hda, hua, hpa, hdφ, huφ, hpφ,
      hdη, huη, hpη, hqη, hdχ, huχ, hpχ, hψu_rel, _, hpψ⟩
    have hdψ : totalDeriv f ψ z = -invJ3 f z * χ z := by
      rw [hχeq, hdφ]; field_simp
    have huψ : partialU ψ z - a₁ z = -invI7 f z * χ z := by
      rw [hdψ] at hψu_rel
      apply mul_left_cancel₀ hj3ne
      linarith
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨huφ, hpφ, hqφ, hdφ⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [huφ]; linarith
    · rw [hpφ]; linarith
    · rw [hqψ, hqφ]; ring
    · rw [hdψ, hdφ]; ring
    · rw [huφ]; linarith
    · rw [hpφ]; linarith
    · rw [hqχ, hqφ]; ring
    · rw [hdχ, hdφ]; ring
    · rw [huφ]; linarith
    · rw [hpφ]; linarith
    · rw [hqη, hqφ]; ring
    · rw [hdη, hdφ]; ring
    · rw [hua]; field_simp; ring
    · rw [hpa]; field_simp; ring
    · rw [hqa]; ring
    · rw [hda]; field_simp; ring

/-- **Proposition 4.1 (coframe pullback equivalence)**: on an open set `U ⊆ Jet2` where
`a₁ z ≠ 0` and `invI3 f z ≠ 0`, the $5 \times 5$ invariant coframe pullback identity `(4.7)`
holds if and only if `(a₁, φ, ψ, χ, η)` satisfies the first-order PDE system `(4.3)`, `(4.4)`,
and `(4.5)`. -/
theorem prop41_coframe_system_iff_pde {U : Set Jet2} (hU : IsOpen U) {f : Jet2 → ℝ} {s : ℝ}
    {a₁ φ ψ χ η : Jet2 → ℝ}
    (ha₁ : ContDiffOn ℝ ∞ a₁ U) (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hχ : ContDiffOn ℝ ∞ χ U) (hη : ContDiffOn ℝ ∞ η U)
    (hq : ∀ z ∈ U, partialQ a₁ z = 0 ∧ partialQ φ z = 0 ∧ partialQ ψ z = 0 ∧ partialQ χ z = 0)
    (hne : ∀ z ∈ U, a₁ z ≠ 0 ∧ invI3 f z ≠ 0) :
    (∀ z ∈ U, ∀ v : Jet2, prop41PullbackLhs s φ ψ χ η z v =
      (prop41TargetMat f z s (a₁ z)).mulVec (coframe5 f a₁ z v)) ↔
      IsProp41PdeSolutionOn U f s a₁ φ ψ χ η := by
  have hd : ∀ {g : Jet2 → ℝ}, ContDiffOn ℝ ∞ g U → ∀ z ∈ U, DifferentiableAt ℝ g z :=
    fun hg z hz ↦ (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  constructor
  · intro hsys
    refine ⟨ha₁, hφ, hψ, hχ, hη, fun z hz ↦ ?_⟩
    obtain ⟨hqa, hqφ, hqψ, hqχ⟩ := hq z hz
    obtain ⟨ha₁ne, hi3ne⟩ := hne z hz
    refine ⟨hqa, hqφ, hqψ, hqχ, ha₁ne, hi3ne, ?_⟩
    exact (prop41_pointwise_iff (hd ha₁ z hz) (hd hφ z hz) (hd hψ z hz) (hd hχ z hz)
      (hd hη z hz) hqa hqφ hqψ hqχ ha₁ne hi3ne).mp (hsys z hz)
  · rintro ⟨_, _, _, _, _, hsol⟩ z hz
    obtain ⟨hqa, hqφ, hqψ, hqχ, ha₁ne, hi3ne, hrest⟩ := hsol z hz
    exact (prop41_pointwise_iff (hd ha₁ z hz) (hd hφ z hz) (hd hψ z hz) (hd hχ z hz)
      (hd hη z hz) hqa hqφ hqψ hqχ ha₁ne hi3ne).mpr hrest

private lemma submatrix_mulVec_eq_of_col4_zero (M : Matrix (Fin 5) (Fin 5) ℝ)
    (x₀ x₁ x₂ x₃ x₄ : ℝ) (i : Fin 4) (h4 : M i.castSucc 4 = 0) :
    (M.submatrix Fin.castSucc Fin.castSucc).mulVec (fun j ↦ ![x₀, x₁, x₂, x₃] j) i =
    M.mulVec ![x₀, x₁, x₂, x₃, x₄] i.castSucc := by
  have h0 : (0 : Fin 4).castSucc = 0 := rfl
  have h1 : (1 : Fin 4).castSucc = 1 := rfl
  have h2 : (2 : Fin 4).castSucc = 2 := rfl
  have h3 : (3 : Fin 4).castSucc = 3 := rfl
  simp only [mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_four,
    Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, h4]
  ring

/-- **Proposition 4.1 (constructive contact equivalence to `L_{5;1}`)**: if smooth functions
`(a₁₀, φ₀, ψ₀, χ₀ : Jet1 → ℝ)` on `U₁` lift to `U ⊆ Jet2` and together with `η` solve the
PDE system `(4.3)`–`(4.5)` of Proposition 4.1, then `(φ₀, ψ₀, χ₀)` is a non-degenerate contact
transformation on `U₁' := {w ∈ U₁ | ∃ z ∈ U, projJet1 z = w}` (with $3 \times 3$ Jacobian
determinant $a_1^2 \neq 0$ and prolonged $4 \times 4$ Jacobian determinant $a_1^3 / J_3^2 \neq 0$)
and establishes contact equivalence `IsContactEquivOn U f (canonicalL51 s) φ₀ ψ₀ χ₀`. -/
theorem prop41_construct_contact_equiv {U₁ : Set Jet1} {U : Set Jet2}
    (hU₁ : IsOpen U₁) (hU : IsOpen U) {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {s : ℝ}
    {a₁₀ φ₀ ψ₀ χ₀ : Jet1 → ℝ} {η : Jet2 → ℝ}
    (ha₁₀ : ContDiffOn ℝ ∞ a₁₀ U₁) (hφ₀ : ContDiffOn ℝ ∞ φ₀ U₁)
    (hψ₀ : ContDiffOn ℝ ∞ ψ₀ U₁) (hχ₀ : ContDiffOn ℝ ∞ χ₀ U₁)
    (hproj : ∀ z ∈ U, projJet1 z ∈ U₁)
    (hsol : IsProp41PdeSolutionOn U f s
      (fun z ↦ a₁₀ (projJet1 z)) (fun z ↦ φ₀ (projJet1 z))
      (fun z ↦ ψ₀ (projJet1 z)) (fun z ↦ χ₀ (projJet1 z)) η) :
    let U₁' := {w ∈ U₁ | ∃ z ∈ U, projJet1 z = w}
    IsContactTransOn U₁' φ₀ ψ₀ χ₀ a₁₀ ∧
      IsContactEquivOn U f (canonicalL51 s) φ₀ ψ₀ χ₀ := by
  intro U₁'
  let a₁ : Jet2 → ℝ := fun z ↦ a₁₀ (projJet1 z)
  let φ : Jet2 → ℝ := fun z ↦ φ₀ (projJet1 z)
  let ψ : Jet2 → ℝ := fun z ↦ ψ₀ (projJet1 z)
  let χ : Jet2 → ℝ := fun z ↦ χ₀ (projJet1 z)
  obtain ⟨ha₁, hφ, hψ, hχ, hη, hpt⟩ := hsol
  have hbuild := build_contact_trans_and_jac hU₁ hU ha₁₀ hφ₀ hψ₀ hχ₀ hφ hψ hχ hη fun z hz ↦ by
    obtain ⟨_, hqφ, hqψ, hqχ, ha₁ne, hi3ne, hχeq, hηeq, _, _, _, hdφ, huφ, hpφ,
      _, _, _, hqη, hdχ, _, hpχ, hψu, hxψ, hpψ⟩ := hpt z hz
    have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3ne
    have hdφne : totalDeriv f φ z ≠ 0 := by rw [hdφ]; exact neg_ne_zero.mpr hj3ne
    have hdψ : totalDeriv f (fun z ↦ ψ₀ (projJet1 z)) z =
        -invJ3 f z * (fun z ↦ χ₀ (projJet1 z)) z := by
      rw [hχeq, hdφ]; field_simp
    refine ⟨hqφ, hqψ, hqχ, ha₁ne, hdφne, ?_, hηeq, ?_, hxψ, ?_, ?_⟩
    · rw [hqη]; exact div_ne_zero ha₁ne (pow_ne_zero 2 hj3ne)
    · dsimp only
      rw [hdψ] at hψu
      have h1 : partialU (fun z ↦ ψ₀ (projJet1 z)) z - (fun z ↦ a₁₀ (projJet1 z)) z =
          -invI7 f z * (fun z ↦ χ₀ (projJet1 z)) z := by
        apply mul_left_cancel₀ hj3ne; linarith
      rw [huφ]; linarith
    · rw [hpφ, hpψ]; ring
    · rw [hdφ, hpχ, hpφ, hdχ]; field_simp; ring
  obtain ⟨htrans, hprolong_smooth, hdet4⟩ := hbuild
  obtain ⟨h1s, h2s, hj3, h4, h5, h7⟩ := contDiffOn_invariants hU hf
    (fun z hz ↦ (hpt z hz).2.2.2.2.2.1)
  have hS_smooth : ∀ z ∈ U, ∀ i j : Fin 4,
      ContDiffAt ℝ ∞ (fun y ↦ prop41CoframeMat f s a₁ y i j) z := by
    intro z hz i j
    have ha₁z := ha₁.contDiffAt (hU.mem_nhds hz)
    have hj3z := hj3.contDiffAt (hU.mem_nhds hz)
    have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr (hpt z hz).2.2.2.2.2.1
    have h4z := h4.contDiffAt (hU.mem_nhds hz)
    have h5z := h5.contDiffAt (hU.mem_nhds hz)
    have h7z := h7.contDiffAt (hU.mem_nhds hz)
    fin_cases i <;> fin_cases j <;>
      dsimp only [prop41CoframeMat, prop41TargetMat, Matrix.submatrix_apply, Fin.castSucc_zero,
        Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · exact ha₁z
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact h5z.neg.mul ha₁z
    · exact ha₁z.neg.div hj3z hj3ne
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact (((contDiffAt_const.add (h5z.pow 2)).div contDiffAt_const (by norm_num)).add
        ((h2s.contDiffAt (hU.mem_nhds hz)).div (contDiffAt_const.mul (hj3z.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))).mul ha₁z
    · exact ((h5z.div hj3z hj3ne).add
        ((h1s.contDiffAt (hU.mem_nhds hz)).div (contDiffAt_const.mul (hj3z.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))).mul ha₁z
    · exact ha₁z.div (hj3z.pow 2) (pow_ne_zero 2 hj3ne)
    · exact contDiffAt_const
    · exact h7z.neg
    · exact h4z.neg
    · exact contDiffAt_const
    · exact hj3z.neg
  have hsys := ((prop41_coframe_system_iff_pde hU ha₁ hφ hψ hχ hη
    (fun z hz ↦ ⟨(hpt z hz).1, (hpt z hz).2.1, (hpt z hz).2.2.1, (hpt z hz).2.2.2.1⟩)
    (fun z hz ↦ ⟨(hpt z hz).2.2.2.2.1, (hpt z hz).2.2.2.2.2.1⟩)).mpr
    ⟨ha₁, hφ, hψ, hχ, hη, hpt⟩)
  refine ⟨htrans, U₁', a₁₀, prop41CoframeMat f s a₁, htrans,
    fun z hz ↦ ⟨hproj z hz, z, hz, rfl⟩, ?_, hU, hprolong_smooth, hS_smooth, ?_, hdet4, ?_⟩
  · intro z hz
    obtain ⟨_, _, _, _, _, hi3ne, _, _, _, _, _, hdφ, _⟩ := hpt z hz
    rw [hdφ]; exact neg_ne_zero.mpr ((invJ3_ne_zero_iff f z).mpr hi3ne)
  · intro z hz
    obtain ⟨_, _, _, _, ha₁ne, hi3ne, _⟩ := hpt z hz
    have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3ne
    have hdiag : ∀ k : Fin 4, prop41CoframeMat f s a₁ z k k =
        ![a₁ z, -a₁ z / invJ3 f z, a₁ z / invJ3 f z ^ 2, -invJ3 f z] k := by
      intro k; fin_cases k <;> rfl
    rw [inStructureGroupG_eq, hdiag 0, hdiag 1, hdiag 2, hdiag 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hprod : a₁ z * (-a₁ z / invJ3 f z) * (a₁ z / invJ3 f z ^ 2) * -invJ3 f z =
        a₁ z ^ 3 / invJ3 f z ^ 2 := by field_simp
    rw [hprod]
    exact div_ne_zero (pow_ne_zero 3 ha₁ne) (pow_ne_zero 2 hj3ne)
  · intro z hz i v
    let Φ₀ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
    have hprolong_eq : ∀ y ∈ U, prolongContact f φ ψ χ y = Φ₀ y := by
      intro y hy; rw [prolongContact_def, ← (hpt y hy).2.2.2.2.2.2.2.1]
    have hev : prolongContact f φ ψ χ =ᶠ[𝓝 z] Φ₀ := by
      filter_upwards [hU.mem_nhds hz] with y hy; exact hprolong_eq y hy
    rw [hprolong_eq z hz, hev.fderiv_eq]
    have hfun1 : ∀ w : Jet2, (fun _ : Fin 1 ↦ w) = ![w] :=
      fun _ ↦ funext fun k ↦ by fin_cases k; rfl
    rw [hfun1 ((fderiv ℝ Φ₀ z) v), hfun1 v]
    have hrow := congrFun (hsys z hz v) (Fin.castSucc i)
    have hlhs : prop41PullbackLhs s φ ψ χ η z v (Fin.castSucc i) =
        baseCoframe (canonicalL51 s) i (Φ₀ z) ![(fderiv ℝ Φ₀ z) v] := by
      fin_cases i <;> rfl
    have hcol4 : ∀ a₁' : ℝ,
        prop41TargetMat f z s a₁' (Fin.castSucc i) 4 = 0 := by
      intro _; fin_cases i <;> rfl
    have hmat : prop41CoframeMat f s a₁ z =
        (prop41TargetMat f z s (a₁ z)).submatrix Fin.castSucc Fin.castSucc := rfl
    have hcof5 : coframe5 f a₁ z v =
        ![baseCoframe f 0 z ![v], baseCoframe f 1 z ![v], baseCoframe f 2 z ![v],
          baseCoframe f 3 z ![v], (fderiv ℝ a₁ z) v] := rfl
    rw [hlhs, hcof5] at hrow
    rw [hmat]
    exact hrow.trans (submatrix_mulVec_eq_of_col4_zero
      (prop41TargetMat f z s (a₁ z)) (baseCoframe f 0 z ![v]) (baseCoframe f 1 z ![v])
      (baseCoframe f 2 z ![v]) (baseCoframe f 3 z ![v]) ((fderiv ℝ a₁ z) v) i (hcol4 _)).symm

/-! ### 3. Proposition 4.2: construction of contact transformations to `L_{4;1}` -/

/-- Target $5 \times 5$ invariant coframe matrix of equation `(4.19)` in Proposition 4.2
reducing the third-order ODE $u''' = f(x, u, p, q)$ to the four-symmetry canonical form
$L_{4;1}: \bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$. -/
def prop42TargetMat (f : Jet2 → ℝ) (z : Jet2) (H b a₁ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![a₁, 0, 0, 0, 0],
    ![-(H + invI5 f z) * b * a₁, -b * a₁ / invJ3 f z, 0, 0, 0],
    ![((H + invI5 f z) ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * b ^ 2 * a₁,
      ((H + invI5 f z) / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * b ^ 2 * a₁,
      b ^ 2 * a₁ / invJ3 f z ^ 2, 0, 0],
    ![-invI7 f z / b, -invI4 f z / b, 0, -invJ3 f z / b, 0],
    ![invQ f z - H * invI7 f z, invI7 f z / invJ3 f z - invI4 f z * (H + invI5 f z),
      0, -invJ3 f z * (H + invI5 f z), 1 / a₁]]

/-- Reduced $4 \times 4$ coframe transition matrix $S \in G_5$ extracted from the upper-left block
of `prop42TargetMat`. -/
def prop42CoframeMat (f : Jet2 → ℝ) (H b a₁ : Jet2 → ℝ) (z : Jet2) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.submatrix (prop42TargetMat f z (H z) (b z) (a₁ z)) Fin.castSucc Fin.castSucc

/-- Left-hand side $(\Phi^*\bar{\omega}^1(v), \Phi^*\bar{\omega}^2(v), \Phi^*\bar{\omega}^3(v),
\Phi^*\bar{\omega}^4(v), 0)$ of equation `(4.19)` for `L_{4;1}` at `z` along `v`. -/
def prop42PullbackLhs (abar : ℝ → ℝ) (φ ψ χ η : Jet2 → ℝ) (z v : Jet2) : Fin 5 → ℝ :=
  let Φ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
  ![baseCoframe (canonicalL41 abar) 0 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    baseCoframe (canonicalL41 abar) 1 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    baseCoframe (canonicalL41 abar) 2 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    baseCoframe (canonicalL41 abar) 3 (Φ z) (fun _ ↦ fderiv ℝ Φ z v),
    0]

/-- First-order PDE system of Steps 1 through 5 (equations `(4.10)`–`(4.14)`) of Proposition 4.2
constructing a contact transformation linearizing $u''' = f$ to $L_{4;1}$. -/
def IsProp42PdeSolutionOn (U : Set Jet2) (f : Jet2 → ℝ) (abar : ℝ → ℝ)
    (H b a₁ φ ψ χ η : Jet2 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ H U ∧
  ContDiffOn ℝ ∞ b U ∧
  ContDiffOn ℝ ∞ a₁ U ∧
  ContDiffOn ℝ ∞ φ U ∧
  ContDiffOn ℝ ∞ ψ U ∧
  ContDiffOn ℝ ∞ χ U ∧
  ContDiffOn ℝ ∞ η U ∧
  (∀ z ∈ U,
    ContDiffAt ℝ ∞ abar (φ z) ∧
    partialQ H z = 0 ∧ partialQ b z = 0 ∧ partialQ a₁ z = 0 ∧
    partialQ φ z = 0 ∧ partialQ ψ z = 0 ∧ partialQ χ z = 0 ∧
    a₁ z ≠ 0 ∧ b z ≠ 0 ∧ invI3 f z ≠ 0 ∧
    b z = abar (φ z) ∧
    H z = deriv abar (φ z) / abar (φ z) ^ 2 ∧
    χ z = totalDeriv f ψ z / totalDeriv f φ z ∧
    η z = totalDeriv f χ z / totalDeriv f φ z ∧
    -(2 / invJ3 f z) * totalDeriv f H z + H z ^ 2 = invK f z ∧
    totalDeriv f b z = -(invJ3 f z * H z) * b z ∧
    totalDeriv f a₁ z = invJ3 f z * (H z + invI5 f z) * a₁ z ∧
    partialU a₁ z = (H z * invI7 f z - invQ f z) * a₁ z ∧
    partialP a₁ z = (invI4 f z * (H z + invI5 f z) - invI7 f z / invJ3 f z) * a₁ z ∧
    totalDeriv f φ z = -invJ3 f z / b z ∧
    partialU φ z = -invI7 f z / b z ∧
    partialP φ z = -invI4 f z / b z ∧
    let fbar := abar (φ z) ^ 3 * ψ z
    totalDeriv f η z = -(invJ3 f z / b z) * fbar ∧
    partialU η z =
      ((H z + invI5 f z) ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z -
        (invI7 f z / b z) * fbar ∧
    partialP η z =
      ((H z + invI5 f z) / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z -
        (invI4 f z / b z) * fbar ∧
    partialQ η z = b z ^ 2 * a₁ z / invJ3 f z ^ 2 ∧
    totalDeriv f χ z = -(invJ3 f z / b z) * η z ∧
    partialU χ z = -(H z + invI5 f z) * b z * a₁ z - (invI7 f z / b z) * η z ∧
    partialP χ z = -(b z * a₁ z / invJ3 f z) - (invI4 f z / b z) * η z ∧
    invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) ∧
    partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
    partialP ψ z = -(invI4 f z / b z) * χ z)

private theorem prop42_pointwise_iff {f : Jet2 → ℝ} {abar : ℝ → ℝ}
    {H b a₁ φ ψ χ η : Jet2 → ℝ} {z : Jet2}
    (ha₁ : DifferentiableAt ℝ a₁ z) (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) (hχ : DifferentiableAt ℝ χ z) (hη : DifferentiableAt ℝ η z)
    (hqa : partialQ a₁ z = 0) (hqφ : partialQ φ z = 0)
    (hqψ : partialQ ψ z = 0) (hqχ : partialQ χ z = 0)
    (ha₁ne : a₁ z ≠ 0) (hbne : b z ≠ 0) (hi3ne : invI3 f z ≠ 0) :
    (∀ v : Jet2, prop42PullbackLhs abar φ ψ χ η z v =
      (prop42TargetMat f z (H z) (b z) (a₁ z)).mulVec (coframe5 f a₁ z v)) ↔
      (χ z = totalDeriv f ψ z / totalDeriv f φ z ∧
      η z = totalDeriv f χ z / totalDeriv f φ z ∧
      totalDeriv f a₁ z = invJ3 f z * (H z + invI5 f z) * a₁ z ∧
      partialU a₁ z = (H z * invI7 f z - invQ f z) * a₁ z ∧
      partialP a₁ z = (invI4 f z * (H z + invI5 f z) - invI7 f z / invJ3 f z) * a₁ z ∧
      totalDeriv f φ z = -invJ3 f z / b z ∧
      partialU φ z = -invI7 f z / b z ∧
      partialP φ z = -invI4 f z / b z ∧
      let fbar := abar (φ z) ^ 3 * ψ z
      totalDeriv f η z = -(invJ3 f z / b z) * fbar ∧
      partialU η z =
        ((H z + invI5 f z) ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z -
          (invI7 f z / b z) * fbar ∧
      partialP η z =
        ((H z + invI5 f z) / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z -
          (invI4 f z / b z) * fbar ∧
      partialQ η z = b z ^ 2 * a₁ z / invJ3 f z ^ 2 ∧
      totalDeriv f χ z = -(invJ3 f z / b z) * η z ∧
      partialU χ z = -(H z + invI5 f z) * b z * a₁ z - (invI7 f z / b z) * η z ∧
      partialP χ z = -(b z * a₁ z / invJ3 f z) - (invI4 f z / b z) * η z ∧
      invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) ∧
      partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z ∧
      partialP ψ z = -(invI4 f z / b z) * χ z) := by
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3ne
  let Φ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
  have hΦ : ∀ i : Fin 4, DifferentiableAt ℝ (fun y ↦ Φ y i) z := by
    intro i; fin_cases i <;> simpa [Φ, mkJet2_eq]
  have hcomp : ∀ v : Jet2,
      fderiv ℝ Φ z v = ![fderiv ℝ φ z v, fderiv ℝ ψ z v, fderiv ℝ χ z v, fderiv ℝ η z v] := by
    intro v; ext i; rw [fderiv_pi hΦ, ContinuousLinearMap.pi_apply]; fin_cases i <;> rfl
  have hrow_iff :
      (∀ v : Jet2, prop42PullbackLhs abar φ ψ χ η z v =
        (prop42TargetMat f z (H z) (b z) (a₁ z)).mulVec (coframe5 f a₁ z v)) ↔
      (partialU ψ z - χ z * partialU φ z = a₁ z ∧
       partialP ψ z - χ z * partialP φ z = 0 ∧
       partialQ ψ z - χ z * partialQ φ z = 0 ∧
       totalDeriv f ψ z - χ z * totalDeriv f φ z = 0) ∧
      (partialU χ z - η z * partialU φ z = -(H z + invI5 f z) * b z * a₁ z ∧
       partialP χ z - η z * partialP φ z = -b z * a₁ z / invJ3 f z ∧
       partialQ χ z - η z * partialQ φ z = 0 ∧
       totalDeriv f χ z - η z * totalDeriv f φ z = 0) ∧
      (partialU η z - (abar (φ z) ^ 3 * ψ z) * partialU φ z =
          ((H z + invI5 f z) ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z ∧
       partialP η z - (abar (φ z) ^ 3 * ψ z) * partialP φ z =
          ((H z + invI5 f z) / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * b z ^ 2 * a₁ z ∧
       partialQ η z - (abar (φ z) ^ 3 * ψ z) * partialQ φ z = b z ^ 2 * a₁ z / invJ3 f z ^ 2 ∧
       totalDeriv f η z - (abar (φ z) ^ 3 * ψ z) * totalDeriv f φ z = 0) ∧
      (partialU φ z = -invI7 f z / b z ∧ partialP φ z = -invI4 f z / b z ∧
       partialQ φ z = 0 ∧ totalDeriv f φ z = -invJ3 f z / b z) ∧
      (0 = invQ f z - H z * invI7 f z + 1 / a₁ z * partialU a₁ z ∧
       0 = (invI7 f z / invJ3 f z - invI4 f z * (H z + invI5 f z)) + 1 / a₁ z * partialP a₁ z ∧
       0 = 1 / a₁ z * partialQ a₁ z ∧
       0 = -invJ3 f z * (H z + invI5 f z) + 1 / a₁ z * totalDeriv f a₁ z) := by
    simp only [funext_iff, Fin.forall_fin_succ, Fin.isValue, prop42PullbackLhs, prop42TargetMat,
      coframe5, mulVec, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.head_cons, Matrix.tail_cons, baseCoframe_apply_vec, canonicalL41_def, mkJet2_x,
      mkJet2_u, mkJet2_p, mkJet2_q]
    simp only [Φ, hcomp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, forall_and,
      Fin.forall_fin_zero, and_true]
    simp only [fderiv_jet2_eq_coframe (f := f) hφ, fderiv_jet2_eq_coframe (f := f) hψ,
      fderiv_jet2_eq_coframe (f := f) hχ, fderiv_jet2_eq_coframe (f := f) hη,
      fderiv_jet2_eq_coframe (f := f) ha₁]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;>
      · refine Iff.trans (forall_congr' fun v ↦ ?_) (coframe_basis_unique (f := f) (z := z))
        simp only [baseCoframe_apply_vec, one_div]
        constructor <;> intro h <;> linear_combination h
  rw [hrow_iff]
  constructor
  · rintro ⟨⟨huψ, hpψ, _, hdψ⟩, ⟨huχ, hpχ, _, hdχ⟩, ⟨huη, hpη, hqη, hdη⟩,
      ⟨huφ, hpφ, _, hdφ⟩, ⟨hua, hpa, _, hda⟩⟩
    have hdφne : totalDeriv f φ z ≠ 0 := by
      rw [hdφ]; exact div_ne_zero (neg_ne_zero.mpr hj3ne) hbne
    have hχeq : χ z = totalDeriv f ψ z / totalDeriv f φ z := by
      have : totalDeriv f ψ z = χ z * totalDeriv f φ z := by linarith
      rw [this]; field_simp
    have hηeq : η z = totalDeriv f χ z / totalDeriv f φ z := by
      have : totalDeriv f χ z = η z * totalDeriv f φ z := by linarith
      rw [this]; field_simp
    have hxψ : partialX ψ z = χ z * partialX φ z - pCoord z * a₁ z := by
      have htot := hdψ
      rw [totalDeriv_def, totalDeriv_def, hqψ, hqφ] at htot
      linear_combination htot - pCoord z * huψ - qCoord z * hpψ
    have hψu_rel : invI7 f z * totalDeriv f ψ z = invJ3 f z * (partialU ψ z - a₁ z) := by
      have hdψ' : totalDeriv f ψ z = χ z * (-invJ3 f z / b z) := by rw [hdφ] at hdψ; linarith
      rw [huφ] at huψ
      rw [hdψ']
      have huψ' : partialU ψ z - a₁ z = -(invI7 f z / b z) * χ z := by linear_combination huψ
      rw [huψ']
      field_simp
    refine ⟨hχeq, hηeq, ?_, ?_, ?_, hdφ, huφ, hpφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hψu_rel, hxψ, ?_⟩
    · field_simp at hda; linarith
    · field_simp at hua; linarith
    · have hpa' : 1 / a₁ z * partialP a₁ z =
          invI4 f z * (H z + invI5 f z) - invI7 f z / invJ3 f z := by linarith
      calc partialP a₁ z = a₁ z * (1 / a₁ z * partialP a₁ z) := by field_simp
        _ = (invI4 f z * (H z + invI5 f z) - invI7 f z / invJ3 f z) * a₁ z := by rw [hpa']; ring
    · rw [hdφ] at hdη; linear_combination hdη
    · rw [huφ] at huη; linear_combination huη
    · rw [hpφ] at hpη; linear_combination hpη
    · rw [hqφ] at hqη; linarith
    · rw [hdφ] at hdχ; linear_combination hdχ
    · rw [huφ] at huχ; linear_combination huχ
    · rw [hpφ] at hpχ; linear_combination hpχ
    · rw [hpφ] at hpψ; linear_combination hpψ
  · rintro ⟨hχeq, hηeq, hda, hua, hpa, hdφ, huφ, hpφ,
      hdη, huη, hpη, hqη, hdχ, huχ, hpχ, hψu_rel, _, hpψ⟩
    have hdφne : totalDeriv f φ z ≠ 0 := by
      rw [hdφ]; exact div_ne_zero (neg_ne_zero.mpr hj3ne) hbne
    have hdψ : totalDeriv f ψ z = (-invJ3 f z / b z) * χ z := by
      rw [hχeq, hdφ]; field_simp
    have huψ : partialU ψ z - a₁ z = (-invI7 f z / b z) * χ z := by
      rw [hdψ] at hψu_rel
      apply mul_left_cancel₀ hj3ne
      rw [← hψu_rel]; ring
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨huφ, hpφ, hqφ, hdφ⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [huφ]; linear_combination huψ
    · rw [hpφ]; linear_combination hpψ
    · rw [hqψ, hqφ]; ring
    · rw [hdψ, hdφ]; ring
    · rw [huφ]; linear_combination huχ
    · rw [hpφ]; linear_combination hpχ
    · rw [hqχ, hqφ]; ring
    · rw [hdχ, hdφ]; ring
    · rw [huφ]; linear_combination huη
    · rw [hpφ]; linear_combination hpη
    · rw [hqη, hqφ]; ring
    · rw [hdη, hdφ]; ring
    · rw [hua]; field_simp; ring
    · rw [hpa]; field_simp; ring
    · rw [hqa]; ring
    · rw [hda]; field_simp; ring

/-- **Proposition 4.2 (coframe pullback equivalence)**: on an open set `U ⊆ Jet2` where
`H, b, a₁, φ, ψ, χ, η` are smooth, `b = abar ∘ φ`, `H = abar'(φ) / abar(φ)²` solves `(4.10)`,
and `a₁, b, I₃` are non-vanishing, the $5 \times 5$ invariant coframe pullback identity `(4.19)`
holds if and only if `(H, b, a₁, φ, ψ, χ, η)` satisfies the PDE system `(4.10)`–`(4.14)`. -/
theorem prop42_coframe_system_iff_pde {U : Set Jet2} (hU : IsOpen U) {f : Jet2 → ℝ}
    {abar : ℝ → ℝ} {H b a₁ φ ψ χ η : Jet2 → ℝ}
    (hH : ContDiffOn ℝ ∞ H U) (hb : ContDiffOn ℝ ∞ b U)
    (ha₁ : ContDiffOn ℝ ∞ a₁ U) (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hχ : ContDiffOn ℝ ∞ χ U) (hη : ContDiffOn ℝ ∞ η U)
    (habar : ∀ z ∈ U, ContDiffAt ℝ ∞ abar (φ z))
    (hq : ∀ z ∈ U, partialQ H z = 0 ∧ partialQ b z = 0 ∧ partialQ a₁ z = 0 ∧
      partialQ φ z = 0 ∧ partialQ ψ z = 0 ∧ partialQ χ z = 0)
    (haux : ∀ z ∈ U, a₁ z ≠ 0 ∧ b z ≠ 0 ∧ invI3 f z ≠ 0 ∧
      b z = abar (φ z) ∧ H z = deriv abar (φ z) / abar (φ z) ^ 2 ∧
      -(2 / invJ3 f z) * totalDeriv f H z + H z ^ 2 = invK f z) :
    (∀ z ∈ U, ∀ v : Jet2, prop42PullbackLhs abar φ ψ χ η z v =
      (prop42TargetMat f z (H z) (b z) (a₁ z)).mulVec (coframe5 f a₁ z v)) ↔
      IsProp42PdeSolutionOn U f abar H b a₁ φ ψ χ η := by
  have hd : ∀ {g : Jet2 → ℝ}, ContDiffOn ℝ ∞ g U → ∀ z ∈ U, DifferentiableAt ℝ g z :=
    fun hg z hz ↦ (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  constructor
  · intro hsys
    refine ⟨hH, hb, ha₁, hφ, hψ, hχ, hη, fun z hz ↦ ?_⟩
    obtain ⟨hqH, hqb, hqa, hqφ, hqψ, hqχ⟩ := hq z hz
    obtain ⟨ha₁ne, hbne, hi3ne, hbabar, hHabar, hstep1⟩ := haux z hz
    have hrest := (prop42_pointwise_iff (hd ha₁ z hz) (hd hφ z hz) (hd hψ z hz) (hd hχ z hz)
      (hd hη z hz) hqa hqφ hqψ hqχ ha₁ne hbne hi3ne).mp (hsys z hz)
    obtain ⟨hχeq, hηeq, hda, hua, hpa, hdφ, huφ, hpφ, hstep5⟩ := hrest
    have hstep2 : totalDeriv f b z = -(invJ3 f z * H z) * b z := by
      have hev : b =ᶠ[𝓝 z] fun y ↦ abar (φ y) := by
        filter_upwards [hU.mem_nhds hz] with y hy; exact (haux y hy).2.2.2.1
      have hdabar : DifferentiableAt ℝ abar (φ z) := (habar z hz).differentiableAt (by decide)
      have hcompd : DifferentiableAt ℝ (abar ∘ φ) z := hdabar.comp z (hd hφ z hz)
      rw [totalDeriv_congr_nhds hev]
      change totalDeriv f (abar ∘ φ) z = _
      rw [totalDeriv_eq_fderiv_vec hcompd, fderiv_comp z hdabar (hd hφ z hz),
        ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul,
        ← totalDeriv_eq_fderiv_vec (hd hφ z hz), hdφ]
      have hder : deriv abar (φ z) = H z * b z ^ 2 := by
        rw [hHabar, ← hbabar]; field_simp
      rw [hder]; field_simp
    exact ⟨habar z hz, hqH, hqb, hqa, hqφ, hqψ, hqχ, ha₁ne, hbne, hi3ne, hbabar, hHabar,
      hχeq, hηeq, hstep1, hstep2, hda, hua, hpa, hdφ, huφ, hpφ, hstep5⟩
  · rintro ⟨_, _, _, _, _, _, _, hsol⟩ z hz
    obtain ⟨_, _, _, hqa, hqφ, hqψ, hqχ, ha₁ne, hbne, hi3ne, _, _,
      hχeq, hηeq, _, _, hda, hua, hpa, hdφ, huφ, hpφ, hstep5⟩ := hsol z hz
    exact (prop42_pointwise_iff (hd ha₁ z hz) (hd hφ z hz) (hd hψ z hz) (hd hχ z hz)
      (hd hη z hz) hqa hqφ hqψ hqχ ha₁ne hbne hi3ne).mpr
      ⟨hχeq, hηeq, hda, hua, hpa, hdφ, huφ, hpφ, hstep5⟩

/-- **Proposition 4.2 (constructive contact equivalence to `L_{4;1}`)**: if smooth functions
`(H₀, b₀, a₁₀, φ₀, ψ₀, χ₀ : Jet1 → ℝ)` on `U₁` lift to `U ⊆ Jet2` and together with `η` solve the
PDE system `(4.10)`–`(4.14)` of Proposition 4.2 with `b z ≠ 0`, then `(φ₀, ψ₀, χ₀)` is a
non-degenerate contact transformation on `U₁' := {w ∈ U₁ | ∃ z ∈ U, projJet1 z = w}` (with
$3 \times 3$ Jacobian determinant $a_1^2 \neq 0$ and prolonged $4 \times 4$ Jacobian determinant
$b^2 a_1^3 / J_3^2 \neq 0$) and establishes contact equivalence
`IsContactEquivOn U f (canonicalL41 abar) φ₀ ψ₀ χ₀`. -/
theorem prop42_construct_contact_equiv {U₁ : Set Jet1} {U : Set Jet2}
    (hU₁ : IsOpen U₁) (hU : IsOpen U) {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {abar : ℝ → ℝ} {H₀ b₀ a₁₀ φ₀ ψ₀ χ₀ : Jet1 → ℝ} {η : Jet2 → ℝ}
    (hH₀ : ContDiffOn ℝ ∞ H₀ U₁) (hb₀ : ContDiffOn ℝ ∞ b₀ U₁) (ha₁₀ : ContDiffOn ℝ ∞ a₁₀ U₁)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ U₁) (hψ₀ : ContDiffOn ℝ ∞ ψ₀ U₁) (hχ₀ : ContDiffOn ℝ ∞ χ₀ U₁)
    (hproj : ∀ z ∈ U, projJet1 z ∈ U₁)
    (hsol : IsProp42PdeSolutionOn U f abar
      (fun z ↦ H₀ (projJet1 z)) (fun z ↦ b₀ (projJet1 z)) (fun z ↦ a₁₀ (projJet1 z))
      (fun z ↦ φ₀ (projJet1 z)) (fun z ↦ ψ₀ (projJet1 z)) (fun z ↦ χ₀ (projJet1 z)) η) :
    let U₁' := {w ∈ U₁ | ∃ z ∈ U, projJet1 z = w}
    IsContactTransOn U₁' φ₀ ψ₀ χ₀ a₁₀ ∧
      IsContactEquivOn U f (canonicalL41 abar) φ₀ ψ₀ χ₀ := by
  intro U₁'
  let H : Jet2 → ℝ := fun z ↦ H₀ (projJet1 z)
  let b : Jet2 → ℝ := fun z ↦ b₀ (projJet1 z)
  let a₁ : Jet2 → ℝ := fun z ↦ a₁₀ (projJet1 z)
  let φ : Jet2 → ℝ := fun z ↦ φ₀ (projJet1 z)
  let ψ : Jet2 → ℝ := fun z ↦ ψ₀ (projJet1 z)
  let χ : Jet2 → ℝ := fun z ↦ χ₀ (projJet1 z)
  have hproj_smooth : ContDiff ℝ ∞ projJet1 :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i <;>
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).contDiff
  have hH : ContDiffOn ℝ ∞ H U := hH₀.comp hproj_smooth.contDiffOn hproj
  have hb : ContDiffOn ℝ ∞ b U := hb₀.comp hproj_smooth.contDiffOn hproj
  obtain ⟨_, _, ha₁, hφ, hψ, hχ, hη, hpt⟩ := hsol
  have hbuild := build_contact_trans_and_jac hU₁ hU ha₁₀ hφ₀ hψ₀ hχ₀ hφ hψ hχ hη fun z hz ↦ by
    obtain ⟨_, _, _, _, hqφ, hqψ, hqχ, ha₁ne, hbne, hi3ne, _, _, hχeq, hηeq,
      _, _, _, _, _, hdφ, huφ, hpφ, _, _, _, hqη, hdχ, _, hpχ, hψu, hxψ, hpψ⟩ := hpt z hz
    have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3ne
    have hdφne : totalDeriv f φ z ≠ 0 := by
      rw [hdφ]; exact div_ne_zero (neg_ne_zero.mpr hj3ne) hbne
    have hdψ : totalDeriv f (fun z ↦ ψ₀ (projJet1 z)) z =
        (-invJ3 f z / (fun z ↦ b₀ (projJet1 z)) z) * (fun z ↦ χ₀ (projJet1 z)) z := by
      rw [hχeq, hdφ]; field_simp
    refine ⟨hqφ, hqψ, hqχ, ha₁ne, hdφne, ?_, hηeq, ?_, hxψ, ?_, ?_⟩
    · rw [hqη]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hbne) ha₁ne) (pow_ne_zero 2 hj3ne)
    · dsimp only
      rw [hdψ] at hψu
      have h1 : partialU (fun z ↦ ψ₀ (projJet1 z)) z - (fun z ↦ a₁₀ (projJet1 z)) z =
          (-invI7 f z / (fun z ↦ b₀ (projJet1 z)) z) * (fun z ↦ χ₀ (projJet1 z)) z := by
        apply mul_left_cancel₀ hj3ne
        calc invJ3 f z * (partialU (fun z ↦ ψ₀ (projJet1 z)) z - (fun z ↦ a₁₀ (projJet1 z)) z)
            = invI7 f z * ((-invJ3 f z / (fun z ↦ b₀ (projJet1 z)) z) *
                (fun z ↦ χ₀ (projJet1 z)) z) := hψu.symm
          _ = invJ3 f z * ((-invI7 f z / (fun z ↦ b₀ (projJet1 z)) z) *
                (fun z ↦ χ₀ (projJet1 z)) z) := by field_simp
      rw [huφ]; linarith
    · rw [hpφ, hpψ]; ring
    · rw [hdφ, hpχ, hpφ, hdχ]; field_simp; ring
  obtain ⟨htrans, hprolong_smooth, hdet4⟩ := hbuild
  obtain ⟨h1s, h2s, hj3, h4, h5, h7⟩ := contDiffOn_invariants hU hf
    (fun z hz ↦ (hpt z hz).2.2.2.2.2.2.2.2.2.1)
  have hS_smooth : ∀ z ∈ U, ∀ i j : Fin 4,
      ContDiffAt ℝ ∞ (fun y ↦ prop42CoframeMat f H b a₁ y i j) z := by
    intro z hz i j
    have hHz := hH.contDiffAt (hU.mem_nhds hz)
    have hbz := hb.contDiffAt (hU.mem_nhds hz)
    have ha₁z := ha₁.contDiffAt (hU.mem_nhds hz)
    have hj3z := hj3.contDiffAt (hU.mem_nhds hz)
    have hbne : b z ≠ 0 := (hpt z hz).2.2.2.2.2.2.2.2.1
    have hj3ne : invJ3 f z ≠ 0 :=
      (invJ3_ne_zero_iff f z).mpr (hpt z hz).2.2.2.2.2.2.2.2.2.1
    have h4z := h4.contDiffAt (hU.mem_nhds hz)
    have h5z := h5.contDiffAt (hU.mem_nhds hz)
    have h7z := h7.contDiffAt (hU.mem_nhds hz)
    fin_cases i <;> fin_cases j <;>
      dsimp only [prop42CoframeMat, prop42TargetMat, Matrix.submatrix_apply, Fin.castSucc_zero,
        Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · exact ha₁z
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact ((hHz.add h5z).neg.mul hbz).mul ha₁z
    · exact (hbz.neg.mul ha₁z).div hj3z hj3ne
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact (((((hHz.add h5z).pow 2).div contDiffAt_const (by norm_num)).add
        ((h2s.contDiffAt (hU.mem_nhds hz)).div (contDiffAt_const.mul (hj3z.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))).mul (hbz.pow 2)).mul ha₁z
    · exact ((((hHz.add h5z).div hj3z hj3ne).add
        ((h1s.contDiffAt (hU.mem_nhds hz)).div (contDiffAt_const.mul (hj3z.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))).mul (hbz.pow 2)).mul ha₁z
    · exact ((hbz.pow 2).mul ha₁z).div (hj3z.pow 2) (pow_ne_zero 2 hj3ne)
    · exact contDiffAt_const
    · exact h7z.neg.div hbz hbne
    · exact h4z.neg.div hbz hbne
    · exact contDiffAt_const
    · exact hj3z.neg.div hbz hbne
  have hsys := ((prop42_coframe_system_iff_pde hU hH hb ha₁ hφ hψ hχ hη
    (fun z hz ↦ (hpt z hz).1)
    (fun z hz ↦ ⟨(hpt z hz).2.1, (hpt z hz).2.2.1, (hpt z hz).2.2.2.1,
      (hpt z hz).2.2.2.2.1, (hpt z hz).2.2.2.2.2.1, (hpt z hz).2.2.2.2.2.2.1⟩)
    (fun z hz ↦ ⟨(hpt z hz).2.2.2.2.2.2.2.1, (hpt z hz).2.2.2.2.2.2.2.2.1,
      (hpt z hz).2.2.2.2.2.2.2.2.2.1, (hpt z hz).2.2.2.2.2.2.2.2.2.2.1,
      (hpt z hz).2.2.2.2.2.2.2.2.2.2.2.1,
      (hpt z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)).mpr
    ⟨hH, hb, ha₁, hφ, hψ, hχ, hη, hpt⟩)
  refine ⟨htrans, U₁', a₁₀, prop42CoframeMat f H b a₁, htrans,
    fun z hz ↦ ⟨hproj z hz, z, hz, rfl⟩, ?_, hU, hprolong_smooth, hS_smooth, ?_, hdet4, ?_⟩
  · intro z hz
    obtain ⟨_, _, _, _, _, _, _, _, hbne, hi3ne, _, _, _, _, _, _, _, _, _, hdφ, _⟩ := hpt z hz
    rw [hdφ]; exact div_ne_zero (neg_ne_zero.mpr ((invJ3_ne_zero_iff f z).mpr hi3ne)) hbne
  · intro z hz
    obtain ⟨_, _, _, _, _, _, _, ha₁ne, hbne, hi3ne, _⟩ := hpt z hz
    have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3ne
    have hdiag : ∀ k : Fin 4, prop42CoframeMat f H b a₁ z k k =
        ![a₁ z, -b z * a₁ z / invJ3 f z, b z ^ 2 * a₁ z / invJ3 f z ^ 2,
          -invJ3 f z / b z] k := by
      intro k; fin_cases k <;> rfl
    rw [inStructureGroupG_eq, hdiag 0, hdiag 1, hdiag 2, hdiag 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hprod : a₁ z * (-b z * a₁ z / invJ3 f z) * (b z ^ 2 * a₁ z / invJ3 f z ^ 2) *
        (-invJ3 f z / b z) = b z ^ 2 * a₁ z ^ 3 / invJ3 f z ^ 2 := by field_simp
    rw [hprod]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hbne) (pow_ne_zero 3 ha₁ne))
      (pow_ne_zero 2 hj3ne)
  · intro z hz i v
    let Φ₀ : Jet2 → Jet2 := fun y ↦ mkJet2 (φ y) (ψ y) (χ y) (η y)
    have hprolong_eq : ∀ y ∈ U, prolongContact f φ ψ χ y = Φ₀ y := by
      intro y hy; rw [prolongContact_def, ← (hpt y hy).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hev : prolongContact f φ ψ χ =ᶠ[𝓝 z] Φ₀ := by
      filter_upwards [hU.mem_nhds hz] with y hy; exact hprolong_eq y hy
    rw [hprolong_eq z hz, hev.fderiv_eq]
    have hfun1 : ∀ w : Jet2, (fun _ : Fin 1 ↦ w) = ![w] :=
      fun _ ↦ funext fun k ↦ by fin_cases k; rfl
    rw [hfun1 ((fderiv ℝ Φ₀ z) v), hfun1 v]
    have hrow := congrFun (hsys z hz v) (Fin.castSucc i)
    have hlhs : prop42PullbackLhs abar φ ψ χ η z v (Fin.castSucc i) =
        baseCoframe (canonicalL41 abar) i (Φ₀ z) ![(fderiv ℝ Φ₀ z) v] := by
      fin_cases i <;> rfl
    have hcol4 : ∀ H' b' a₁' : ℝ,
        prop42TargetMat f z H' b' a₁' (Fin.castSucc i) 4 = 0 := by
      intro _ _ _; fin_cases i <;> rfl
    have hmat : prop42CoframeMat f H b a₁ z =
        (prop42TargetMat f z (H z) (b z) (a₁ z)).submatrix Fin.castSucc Fin.castSucc := rfl
    have hcof5 : coframe5 f a₁ z v =
        ![baseCoframe f 0 z ![v], baseCoframe f 1 z ![v], baseCoframe f 2 z ![v],
          baseCoframe f 3 z ![v], (fderiv ℝ a₁ z) v] := rfl
    rw [hlhs, hcof5] at hrow
    rw [hmat]
    exact hrow.trans (submatrix_mulVec_eq_of_col4_zero
      (prop42TargetMat f z (H z) (b z) (a₁ z)) (baseCoframe f 0 z ![v]) (baseCoframe f 1 z ![v])
      (baseCoframe f 2 z ![v]) (baseCoframe f 3 z ![v]) ((fderiv ℝ a₁ z) v) i (hcol4 _ _ _)).symm

end Papers.arxiv_2605_06704
