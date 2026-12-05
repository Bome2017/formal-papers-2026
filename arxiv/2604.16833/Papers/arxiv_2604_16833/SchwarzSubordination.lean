module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Vasudevarao Allu and Shobhit Kumar,
"Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions",
arXiv:2604.16833 (arXiv:2604.16833v1), https://arxiv.org/abs/2604.16833v1.
Original paper copyright (c) 2026 Vasudevarao Allu and Shobhit Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2604_16833/README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
public import Papers.arxiv_2604_16833.QuadraticMaMinda

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hankel Determinant Identities, Auxiliary Lemmas, and Subordination ODE Coefficients

This module formalizes the Section 3 preliminaries, auxiliary lemmas, rotational symmetries,
holomorphic subordination realization, and fifth-order Taylor coefficient formulas from
Vasudevarao Allu and Shobhit Kumar, *Sharp Estimates of Hankel Determinants for certain classes of
convex univalent functions* (`arXiv:2604.16833v1`):

1. **Hankel determinant expansions and rotational invariance**
(`\label{eq:3.1}`–`\label{eq:3.3}`): explicit Taylor-coefficient formulas for $H_2(2)$ and
$H_3(1)$, invariance
   of `Complex.IsMaMindaConvex Φ` and of `‖taylorHankelDet f 2 2‖` and `‖taylorHankelDet f 3 1‖`
   under unit-scalar rotations `z ↦ u⁻¹ * f (u * z)`, and reduction to a Schwarz witness `w` with
   real nonnegative first derivative `c₁ ≥ 0`.
2. **Choi–Kim–Sugawa quadratic disc maximum**: formalization of both the
   literal printed formulas (`choiKimSugawaRLiteral`, `choiKimSugawaYLiteral`) together with
   shared-carrier counterexamples on `Metric.closedBall (0 : ℂ) 1` witnessing the two transcription
   typos in the opposite-sign regime $A C < 0$, and the sharp repaired maximum theorem via
   `Complex.choiKimSugawaY`.
3. **Prokhorov–Szynal Schwarz coefficient parameterization**: exact
   representation of $c_2, c_3, c_4$ for any Schwarz function `w` on `Metric.ball (0 : ℂ) 1` with
   real $c_1 \ge 0$ in terms of closed-unit-disc parameters $\gamma, \eta, \rho$.
4. **Holomorphic subordination realization and ODE Taylor coefficients**: explicit integral
construction `subordConvexFun Φ w`
   solving $1 + z f''(z) / f'(z) = \Phi(w(z))$ on `Metric.ball (0 : ℂ) 1`, and exact formulas for
   $a_2, a_3, a_4, a_5$ when $\Phi = \varphi_t$.

## Main declarations

- `Papers.arxiv_2604_16833.taylorHankelDet_two_two`,
  `Papers.arxiv_2604_16833.taylorHankelDet_three_one_factored`: explicit expansions of $H_2(2)$
  and $H_3(1)$.
- `Papers.arxiv_2604_16833.isMaMindaConvex_conj_unit`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_conj_unit_two_two`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_conj_unit_three_one`,
  `Papers.arxiv_2604_16833.exists_rotated_schwarz_nonneg_deriv`: rotational invariance of
  $\mathcal{C}(\Phi)$, $|H_2(2)|$, and $|H_3(1)|$, and WLOG reduction to real $c_1 \ge 0$.
- `Papers.arxiv_2604_16833.choiKimSugawaRLiteral`,
  `Papers.arxiv_2604_16833.choiKimSugawaYLiteral`,
  `Papers.arxiv_2604_16833.choiKimSugawaYLiteral_counterexample_first`,
  `Papers.arxiv_2604_16833.choiKimSugawaRLiteral_counterexample_second`,
  `Papers.arxiv_2604_16833.isGreatest_quad_disc_choiKimSugawaY`,
  `Papers.arxiv_2604_16833.sSup_quad_disc_choiKimSugawaY`: literal transcription counterexamples
  and sharp repaired Choi–Kim–Sugawa theorem on `Metric.closedBall (0 : ℂ) 1`.
- `Papers.arxiv_2604_16833.exists_prokhorovSzynal_schwarz_coeff_repr`: Prokhorov–Szynal fourth
  coefficient representation for Schwarz maps with real $c_1 \ge 0$.
- `Papers.arxiv_2604_16833.subordLogKernel`, `Papers.arxiv_2604_16833.subordConvexFun`,
  `Papers.arxiv_2604_16833.isMaMindaConvex_subordConvexFun`,
  `Papers.arxiv_2604_16833.taylorCoeffZero_of_quadMaMinda_subord`: holomorphic subordination
  realization and fifth-order Taylor coefficient identities.

## Source correspondence

In `GEN_CON_H.tex` (`arXiv:2604.16833v1`):

- `\label{eq:3.1}` (`GEN_CON_H.tex:560-569`): `Complex.taylorHankelDet`.
- `\label{eq:3.2}` (`GEN_CON_H.tex:571-573`): `taylorHankelDet_two_two`.
- `\label{eq:3.3}`, `\label{eq:3.13}` (`GEN_CON_H.tex:575-578`, `969-972`):
  `taylorHankelDet_three_one_factored`.
- `\label{eq:3.4}` (`GEN_CON_H.tex:580-583`): `Complex.IsNormalizedCaratheodory`.
- `\label{lemma2}` (`GEN_CON_H.tex:586-619`): `choiKimSugawaRLiteral`, `choiKimSugawaYLiteral`,
  `choiKimSugawaYLiteral_counterexample_first`, `choiKimSugawaRLiteral_counterexample_second`,
  `not_forall_isGreatest_choiKimSugawaYLiteral`, `choiKimSugawaYLiteral_eq_of_mul_nonneg`,
  `isGreatest_quad_disc_choiKimSugawaY`, `sSup_quad_disc_choiKimSugawaY`.
- `\label{lemma3}` (`GEN_CON_H.tex:623-642`): `exists_prokhorovSzynal_schwarz_coeff_repr`.
- `\label{eq:3.7}`, `\label{eq:3.8}` (`GEN_CON_H.tex:662-673`): `subordLogKernel`,
  `subordConvexFun`, `one_add_mul_deriv_div_subordConvexFun`, `isMaMindaConvex_subordConvexFun`,
  `exists_rotated_schwarz_nonneg_deriv`.
- `\label{eq:3.14}` (`GEN_CON_H.tex:978-988`): `taylorCoeffZero_of_quadMaMinda_subord`.

## Formalization Notes

In `\label{lemma2}` (`GEN_CON_H.tex:600-617`, restating Lemma 2 of Choi, Kim, and Sugawa, 2007),
part `(ii)` ($A C < 0$) contains two transcription slips relative to Choi–Kim–Sugawa:
1. Lines 604–605 print $-4 A C (C^2 - 1)$ instead of $-4 A C (C^{-2} - 1)$ in both interior
   guards (`choiKimSugawaYLiteral_counterexample_first` refutes the printed formula at
   $(A, B, C) = (1, 0, -1 / 2)$ on `Metric.closedBall (0 : ℂ) 1`).
2. Line 613 prints $|A| + |B| + |C|$ instead of $|A| + |B| - |C|$ in the first branch of
   $R(A, B, C)$ (`choiKimSugawaRLiteral_counterexample_second` refutes the printed formula at
   $(A, B, C) = (2, 4, -1 / 4)$ on `Metric.closedBall (0 : ℂ) 1`).
Note that `\label{lemma2}` is not invoked in the proofs of the paper's main Hankel determinant
theorems, so no downstream result is affected. Both the shared-carrier counterexamples and the
sharp repaired maximum theorem (`isGreatest_quad_disc_choiKimSugawaY`) are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

/-! ### 1. Hankel determinant formulas and rotational invariance -/

section HankelAndRotation

/-- Explicit expansion of the second Hankel determinant $H_2(2)(f) = a_2 a_4 - a_3^2$ in terms of
`Complex.taylorCoeffZero`. -/
theorem taylorHankelDet_two_two (f : ℂ → ℂ) :
    taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

/-- Factored expansion of the third Hankel determinant
$H_3(1)(f) = a_3 (a_2 a_4 - a_3^2) - a_4 (a_4 - a_2 a_3) + a_5 (a_3 - a_2^2)$ for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem taylorHankelDet_three_one_factored {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorHankelDet f 3 1 =
      taylorCoeffZero f 3 *
          (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2) -
        taylorCoeffZero f 4 *
          (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3) +
        taylorCoeffZero f 5 *
          (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
  rw [taylorHankelDet_three_one_of_normalized hf.deriv_zero]
  ring

private lemma mapsTo_ball_mul_unit {u : ℂ} (hu : ‖u‖ = 1) :
    MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma isSchwarzMap_mul_unit {u : ℂ} (hu : ‖u‖ = 1) :
    IsSchwarzMap (fun z : ℂ ↦ u * z) := by
  refine isSchwarzMap_iff.mpr ⟨?_, mapsTo_ball_mul_unit hu, mul_zero u⟩
  exact (differentiableOn_const u).mul differentiableOn_id

private lemma deriv_conj_unit_eqOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) :
    Set.EqOn (deriv (fun z ↦ u⁻¹ * f (u * z))) (fun z ↦ deriv f (u * z)) (Metric.ball 0 1) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  intro z hz
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_mul_unit hu hz
  have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
    (hf.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
    simpa using (hasDerivAt_id z).const_mul u
  have hgd : HasDerivAt (fun w : ℂ ↦ u⁻¹ * f (u * w)) (u⁻¹ * (deriv f (u * z) * u)) z :=
    (hfd.comp z hlin).const_mul u⁻¹
  rw [hgd.deriv]
  calc u⁻¹ * (deriv f (u * z) * u)
      = (u⁻¹ * u) * deriv f (u * z) := by ring
    _ = deriv f (u * z) := by rw [inv_mul_cancel₀ hu0, one_mul]

/-- The Ma–Minda convex class `Complex.IsMaMindaConvex Φ` is invariant under unit-scalar
rotations `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem isMaMindaConvex_conj_unit {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    IsMaMindaConvex Φ (fun z ↦ u⁻¹ * f (u * z)) := by
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hgA : IsNormalizedAnalytic g := hf.isNormalizedAnalytic.conj_unit hu
  have hd1 : Set.EqOn (deriv g) (fun z ↦ deriv f (u * z)) (Metric.ball 0 1) :=
    deriv_conj_unit_eqOn hf.isNormalizedAnalytic.differentiableOn hu
  have hdf' : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv g) z = deriv (deriv f) (u * z) * u := fun z hz ↦ by
    have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_mul_unit hu hz
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
      hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hfd' : HasDerivAt (deriv f) (deriv (deriv f) (u * z)) (u * z) :=
      (hdf'.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    exact hev.deriv_eq.trans (hfd'.comp z hlin).deriv
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  refine isMaMindaConvex_iff.mpr ⟨hgA, fun z hz ↦ ?_, ?_⟩
  · rw [hd1 hz]
    exact hf.deriv_ne_zero (mapsTo_ball_mul_unit hu hz)
  · refine isSubordinate_iff.mpr ⟨ω ∘ fun z ↦ u * z, hω.comp (isSchwarzMap_mul_unit hu), ?_⟩
    intro z hz
    have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_mul_unit hu hz
    dsimp only [Function.comp_apply]
    rw [hd1 hz, hd2 z hz]
    have hrew : 1 + z * (deriv (deriv f) (u * z) * u) / deriv f (u * z) =
        1 + (u * z) * deriv (deriv f) (u * z) / deriv f (u * z) := by
      ring
    rw [hrew]
    exact hsub huz

/-- Normalized angle-`θ` rotations `Complex.rotateNormalized θ f` preserve
`Complex.IsMaMindaConvex Φ`. -/
theorem isMaMindaConvex_rotateNormalized {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f) (θ : ℝ) :
    IsMaMindaConvex Φ (rotateNormalized θ f) := by
  have heq : rotateNormalized θ f =
      fun z ↦ (Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ)) * z) := by
    ext z
    rw [rotateNormalized_apply, ← Complex.exp_neg, neg_mul]
  rw [heq]
  exact isMaMindaConvex_conj_unit hf (Complex.norm_exp_I_mul_ofReal θ)

/-- Weight-four rotational covariance of `taylorHankelDet · 2 2` under unit-scalar conjugation
`z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem taylorHankelDet_conj_unit_two_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 2 2 = u ^ 4 * taylorHankelDet f 2 2 := by
  rw [taylorHankelDet_two_two, taylorHankelDet_two_two,
    hf.taylorCoeffZero_conj_unit hu 1, hf.taylorCoeffZero_conj_unit hu 2,
    hf.taylorCoeffZero_conj_unit hu 3]
  ring

/-- Rotational norm invariance `‖H₂(2)(u⁻¹ f(u ·))‖ = ‖H₂(2)(f)‖` for `‖u‖ = 1` and
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem norm_taylorHankelDet_conj_unit_two_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 2 2‖ = ‖taylorHankelDet f 2 2‖ := by
  rw [taylorHankelDet_conj_unit_two_two hf hu, norm_mul, norm_pow, hu, one_pow, one_mul]

/-- Weight-six rotational covariance of `taylorHankelDet · 3 1` under unit-scalar conjugation
`z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`). -/
theorem taylorHankelDet_conj_unit_three_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 3 1 = u ^ 6 * taylorHankelDet f 3 1 := by
  have hgu : IsNormalizedAnalytic (fun z ↦ u⁻¹ * f (u * z)) := hf.conj_unit hu
  rw [taylorHankelDet_three_one_of_normalized hgu.deriv_zero,
    taylorHankelDet_three_one_of_normalized hf.deriv_zero,
    hf.taylorCoeffZero_conj_unit hu 1, hf.taylorCoeffZero_conj_unit hu 2,
    hf.taylorCoeffZero_conj_unit hu 3, hf.taylorCoeffZero_conj_unit hu 4]
  ring

/-- Rotational norm invariance `‖H₃(1)(u⁻¹ f(u ·))‖ = ‖H₃(1)(f)‖` for `‖u‖ = 1` and
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem norm_taylorHankelDet_conj_unit_three_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 3 1‖ = ‖taylorHankelDet f 3 1‖ := by
  rw [taylorHankelDet_conj_unit_three_one hf hu, norm_mul, norm_pow, hu, one_pow, one_mul]

/-- Rotational reduction for `Complex.IsMaMindaConvex Φ`: every `f ∈ IsMaMindaConvex Φ` admits a
unit scalar `u` (`‖u‖ = 1`) and a Schwarz map `w` with real nonnegative first Taylor coefficient
`taylorCoeffZero w 1 = (‖taylorCoeffZero ω 1‖ : ℂ)` realizing the subordination ODE for the rotated
function `z ↦ u⁻¹ * f (u * z)`. -/
theorem exists_rotated_schwarz_nonneg_deriv {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f) :
    ∃ (u : ℂ) (w : ℂ → ℂ),
      ‖u‖ = 1 ∧
      IsMaMindaConvex Φ (fun z ↦ u⁻¹ * f (u * z)) ∧
      IsSchwarzMap w ∧
      (taylorCoeffZero w 1).im = 0 ∧
      0 ≤ (taylorCoeffZero w 1).re ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv (fun ζ ↦ u⁻¹ * f (u * ζ))) z /
            deriv (fun ζ ↦ u⁻¹ * f (u * ζ)) z = Φ (w z) := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  let c : ℂ := deriv ω 0
  let u : ℂ := if c = 0 then 1 else starRingEnd ℂ c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    split_ifs with hc0
    · exact norm_one
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact div_self hc_pos.ne'
  have huc : c * u = (‖c‖ : ℂ) := by
    dsimp [u]
    split_ifs with hc0
    · rw [hc0, zero_mul, norm_zero, ofReal_zero]
    · have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc0).ne'
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hc_ne]
  let w : ℂ → ℂ := fun z ↦ ω (u * z)
  have hw : IsSchwarzMap w := hω.comp (isSchwarzMap_mul_unit hu)
  have hw_d0 : deriv w 0 = (‖c‖ : ℂ) := by
    have hωd : HasDerivAt ω c (u * 0) := by
      simpa only [mul_zero, c] using
        (hω.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    have hwd : HasDerivAt w (c * u) 0 := hωd.comp 0 hlin
    rw [hwd.deriv, huc]
  have hw_c1 : taylorCoeffZero w 1 = (‖c‖ : ℂ) := by
    rw [taylorCoeffZero_one, hw_d0]
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hd1 : Set.EqOn (deriv g) (fun z ↦ deriv f (u * z)) (Metric.ball 0 1) :=
    deriv_conj_unit_eqOn hf.isNormalizedAnalytic.differentiableOn hu
  have hdf' : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  refine ⟨u, w, hu, isMaMindaConvex_conj_unit hf hu, hw, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [hw_c1, ofReal_im]
  · rw [hw_c1, ofReal_re]
    exact norm_nonneg c
  · have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_mul_unit hu hz
    have hev : deriv g =ᶠ[𝓝 z] fun ζ ↦ deriv f (u * ζ) :=
      hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hfd' : HasDerivAt (deriv f) (deriv (deriv f) (u * z)) (u * z) :=
      (hdf'.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have hlin : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hd2 : deriv (deriv g) z = deriv (deriv f) (u * z) * u :=
      hev.deriv_eq.trans (hfd'.comp z hlin).deriv
    change 1 + z * deriv (deriv g) z / deriv g z = Φ (w z)
    rw [hd1 hz, hd2]
    have hrew : 1 + z * (deriv (deriv f) (u * z) * u) / deriv f (u * z) =
        1 + (u * z) * deriv (deriv f) (u * z) / deriv f (u * z) := by
      ring
    rw [hrew]
    exact hsub huz

end HankelAndRotation

/-! ### 2. Choi–Kim–Sugawa quadratic disc maximum: literal counterexamples & sharp theorem -/

section ChoiKimSugawa

/-- Literal printed auxiliary functional $R_{\mathrm{lit}}(A, B, C)$ from the source preprint
(with `|A| + |B| + |C|` in place of `|A| + |B| - |C|` in the first branch). -/
noncomputable def choiKimSugawaRLiteral (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| + |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
  else (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

/-- Literal printed piecewise functional $Y_{\mathrm{lit}}(A, B, C)$ from the source preprint
(with `-4 * A * C * (C ^ 2 - 1)` in place of `-4 * A * C * (C ^ (-2 : ℤ) - 1)` in the opposite-sign
guards and `choiKimSugawaRLiteral` in the boundary branch). -/
noncomputable def choiKimSugawaYLiteral (A B C : ℝ) : ℝ :=
  if 0 ≤ A * C then
    if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
    else 1 + |A| + B ^ 2 / (4 * (1 - |C|))
  else
    if -4 * A * C * (C ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
      1 - |A| + B ^ 2 / (4 * (1 - |C|))
    else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ 2 - 1)) then
      1 + |A| + B ^ 2 / (4 * (1 + |C|))
    else choiKimSugawaRLiteral A B C

/-- Agreement of the literal and repaired Choi–Kim–Sugawa functionals in the same-sign regime
`0 ≤ A * C`. -/
theorem choiKimSugawaYLiteral_eq_of_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choiKimSugawaYLiteral A B C = choiKimSugawaY A B C := by
  simp only [choiKimSugawaYLiteral, choiKimSugawaY_def, hAC, ↓reduceIte]

/-- Shared-carrier counterexample to the first transcription slip in the printed opposite-sign
formula (`C ^ 2 - 1` vs `C ^ (-2 : ℤ) - 1`): at `(A, B, C) = (1, 0, -1 / 2)`,
`choiKimSugawaYLiteral 1 0 (-1 / 2) = 0`, whereas at `z = 0 ∈ Metric.closedBall (0 : ℂ) 1` the
quadratic disc objective equals `2` (matching `Complex.choiKimSugawaY 1 0 (-1 / 2) = 2`). -/
theorem choiKimSugawaYLiteral_counterexample_first :
    choiKimSugawaYLiteral 1 0 (-1 / 2) = 0 ∧
      choiKimSugawaY 1 0 (-1 / 2) = 2 ∧
      ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
        choiKimSugawaYLiteral 1 0 (-1 / 2) <
          ‖(1 : ℂ) + (0 : ℂ) * z + ((-1 / 2 : ℝ) : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  have hlit : choiKimSugawaYLiteral 1 0 (-1 / 2) = 0 := by
    norm_num [choiKimSugawaYLiteral]
  have hrep : choiKimSugawaY 1 0 (-1 / 2) = 2 := by
    have hpow : ((-1 / 2 : ℝ) ^ (-2 : ℤ)) = 4 := by
      change ((-1 / 2 : ℝ) ^ (2 : ℕ))⁻¹ = 4
      norm_num
    rw [choiKimSugawaY_def, hpow]
    norm_num
  refine ⟨hlit, hrep, 0, mem_closedBall_self zero_le_one, ?_⟩
  rw [hlit]
  norm_num

/-- Shared-carrier counterexample to the second transcription slip in the printed opposite-sign
formula (`|A| + |B| + |C|` vs `|A| + |B| - |C|` in the first branch of `R(A, B, C)`): at
`(A, B, C) = (2, 4, -1 / 4)`, `choiKimSugawaYLiteral 2 4 (-1 / 4) = 25 / 4`, whereas the true
maximum over `Metric.closedBall (0 : ℂ) 1` is `choiKimSugawaY 2 4 (-1 / 4) = 23 / 4`. -/
theorem choiKimSugawaRLiteral_counterexample_second :
    choiKimSugawaYLiteral 2 4 (-1 / 4) = 25 / 4 ∧
      choiKimSugawaY 2 4 (-1 / 4) = 23 / 4 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖(2 : ℂ) + (4 : ℂ) * z + ((-1 / 4 : ℝ) : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ 23 / 4 := by
  have hlit : choiKimSugawaYLiteral 2 4 (-1 / 4) = 25 / 4 := by
    norm_num [choiKimSugawaYLiteral, choiKimSugawaRLiteral]
  have hrep : choiKimSugawaY 2 4 (-1 / 4) = 23 / 4 := by
    have hpow : ((-1 / 4 : ℝ) ^ (-2 : ℤ)) = 16 := by
      change ((-1 / 4 : ℝ) ^ (2 : ℕ))⁻¹ = 16
      norm_num
    rw [choiKimSugawaY_def, hpow, choiKimSugawaR_def]
    norm_num
  refine ⟨hlit, hrep, fun z hz ↦ ?_⟩
  rw [← hrep]
  exact norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY 2 4 (-1 / 4) hz

/-- Negation of the literal universal Choi–Kim–Sugawa maximum claim on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem not_forall_isGreatest_choiKimSugawaYLiteral :
    ¬ ∀ A B C : ℝ,
      IsGreatest
        ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
          Metric.closedBall 0 1)
        (choiKimSugawaYLiteral A B C) := by
  intro hall
  obtain ⟨_, _, z, hz, hlt⟩ := choiKimSugawaYLiteral_counterexample_first
  have hle := (hall 1 0 (-1 / 2)).2 ⟨z, hz, rfl⟩
  dsimp only at hle
  push_cast at hle hlt
  linarith

/-- **Sharp Choi–Kim–Sugawa quadratic disc maximum** (repaired form of `\label{lemma2}`): for all
`A B C : ℝ`, `Complex.choiKimSugawaY A B C` is the greatest value of
`‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2` over `Metric.closedBall (0 : ℂ) 1`. -/
theorem isGreatest_quad_disc_choiKimSugawaY (A B C : ℝ) :
    IsGreatest
      ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall 0 1)
      (choiKimSugawaY A B C) :=
  isGreatest_norm_quad_closedBall A B C

/-- Supremum formulation of the sharp Choi–Kim–Sugawa quadratic disc maximum on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem sSup_quad_disc_choiKimSugawaY (A B C : ℝ) :
    sSup ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
      Metric.closedBall 0 1) = choiKimSugawaY A B C :=
  sSup_norm_quad_closedBall A B C

end ChoiKimSugawa

/-! ### 3. Prokhorov–Szynal Schwarz coefficient parameterization -/

section ProkhorovSzynal

private lemma schwarz_moebius_step_taylorCoeffZero {ω ω' : ℂ → ℂ} {t : ℂ}
    (hω' : IsSchwarzMap ω')
    (hstep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + starRingEnd ℂ t * ω' z ≠ 0 ∧ ω z = z * ((t + ω' z) / (1 + starRingEnd ℂ t * ω' z))) :
    let ψ := fun z ↦ (t + ω' z) / (1 + starRingEnd ℂ t * ω' z)
    ψ 0 = t ∧
      (∀ n : ℕ, 1 ≤ n →
        taylorCoeffZero ψ n =
          taylorCoeffZero ω' n -
            ∑ k ∈ Finset.Ico 1 (n + 1),
              (starRingEnd ℂ t * taylorCoeffZero ω' k) * taylorCoeffZero ψ (n - k)) ∧
      ∀ n : ℕ, taylorCoeffZero ω (n + 1) = taylorCoeffZero ψ n := by
  let ψ : ℂ → ℂ := fun z ↦ (t + ω' z) / (1 + starRingEnd ℂ t * ω' z)
  have hω'_an : AnalyticAt ℂ ω' 0 :=
    hω'.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 + starRingEnd ℂ t * ω' z) 0 :=
    analyticAt_const.add (analyticAt_const.mul hω'_an)
  have hN_an : AnalyticAt ℂ (fun z ↦ t + ω' z) 0 := analyticAt_const.add hω'_an
  have hD0 : (1 + starRingEnd ℂ t * ω' 0 : ℂ) = 1 := by simp [hω'.map_zero]
  have hψ_an : AnalyticAt ℂ ψ 0 := hN_an.div hD_an (by rw [hD0]; exact one_ne_zero)
  have hψ0 : ψ 0 = t := by simp [ψ, hω'.map_zero]
  have hev_mul : (fun z ↦ (1 + starRingEnd ℂ t * ω' z) * ψ z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ t + ω' z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact mul_div_cancel₀ _ (hstep z hz).1
  have hev_ω : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * ψ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact (hstep z hz).2
  refine ⟨hψ0, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · have hrec := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hψ_an hD0 hev_mul n
    have hN_eq : taylorCoeffZero (fun z ↦ t + ω' z) n = taylorCoeffZero ω' n := by
      simp only [taylorCoeffZero_def, iteratedDeriv_const_add hn]
    have hD_eq : ∀ k : ℕ, 1 ≤ k →
        taylorCoeffZero (fun z ↦ 1 + starRingEnd ℂ t * ω' z) k =
          starRingEnd ℂ t * taylorCoeffZero ω' k := fun k hk ↦ by
      rw [taylorCoeffZero_def, iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field,
        taylorCoeffZero_def]
      ring
    rw [hN_eq] at hrec
    rw [hrec]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD_eq k (Finset.mem_Ico.mp hk).1]
  · have hev_tc : taylorCoeffZero ω (n + 1) = taylorCoeffZero (fun z ↦ z * ψ z) (n + 1) := by
      simp only [taylorCoeffZero_def, hev_ω.iteratedDeriv_eq (n + 1)]
    rw [hev_tc, taylorCoeffZero_id_mul hψ_an n]

/-- **Prokhorov–Szynal Schwarz coefficient representation** (`\label{lemma3}`, Prokhorov–Szynal
1981): for every Schwarz map `w` on `Metric.ball (0 : ℂ) 1` whose first Taylor coefficient
`c₁ = taylorCoeffZero w 1` is real and nonnegative, `c₁.re ≤ 1` and there exist `γ η ρ : ℂ` with
`‖γ‖ ≤ 1`, `‖η‖ ≤ 1`, `‖ρ‖ ≤ 1` expressing `c₂, c₃, c₄` explicitly. -/
theorem exists_prokhorovSzynal_schwarz_coeff_repr {w : ℂ → ℂ} (hw : IsSchwarzMap w)
    (hc₁_im : (taylorCoeffZero w 1).im = 0) (hc₁_re : 0 ≤ (taylorCoeffZero w 1).re) :
    (taylorCoeffZero w 1).re ≤ 1 ∧
      ∃ γ η ρ : ℂ,
        ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
        taylorCoeffZero w 2 = (1 - taylorCoeffZero w 1 ^ 2) * γ ∧
        taylorCoeffZero w 3 =
          (1 - taylorCoeffZero w 1 ^ 2) *
            (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) - taylorCoeffZero w 1 * γ ^ 2) ∧
        taylorCoeffZero w 4 =
          (1 - taylorCoeffZero w 1 ^ 2) *
            (taylorCoeffZero w 1 ^ 2 * γ ^ 3 -
              ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
                (2 * taylorCoeffZero w 1 * γ * η + starRingEnd ℂ γ * η ^ 2) +
              ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  obtain ⟨t₁, ω₁, ht₁, hω₁, hs₁⟩ := hw.exists_moebius_step
  obtain ⟨γ, ω₂, hγ, hω₂, hs₂⟩ := hω₁.exists_moebius_step
  obtain ⟨η, ω₃, hη, hω₃, hs₃⟩ := hω₂.exists_moebius_step
  let ρ : ℂ := deriv ω₃ 0
  have hρ : ‖ρ‖ ≤ 1 := by
    simpa [ρ, dslope_same] using hω₃.norm_dslope_le_one (mem_ball_self one_pos)
  obtain ⟨hψ₂0, hψ₂_rec, hω₂_shift⟩ := schwarz_moebius_step_taylorCoeffZero hω₃ hs₃
  obtain ⟨hψ₁0, hψ₁_rec, hω₁_shift⟩ := schwarz_moebius_step_taylorCoeffZero hω₂ hs₂
  obtain ⟨hψ₀0, hψ₀_rec, hw_shift⟩ := schwarz_moebius_step_taylorCoeffZero hω₁ hs₁
  let ψ₂ := fun z ↦ (η + ω₃ z) / (1 + starRingEnd ℂ η * ω₃ z)
  let ψ₁ := fun z ↦ (γ + ω₂ z) / (1 + starRingEnd ℂ γ * ω₂ z)
  let ψ₀ := fun z ↦ (t₁ + ω₁ z) / (1 + starRingEnd ℂ t₁ * ω₁ z)
  have hc1_eq : taylorCoeffZero w 1 = t₁ := by
    simpa [hw_shift 0, taylorCoeffZero_zero] using hψ₀0
  have hc1_real : taylorCoeffZero w 1 = ((taylorCoeffZero w 1).re : ℂ) :=
    Complex.ext rfl hc₁_im
  have hc1_le : (taylorCoeffZero w 1).re ≤ 1 := by
    have hn : ‖taylorCoeffZero w 1‖ ≤ 1 := hc1_eq ▸ ht₁
    rw [hc1_real, Complex.norm_real, Real.norm_of_nonneg hc₁_re] at hn
    exact hn
  have ht1_conj : starRingEnd ℂ t₁ = taylorCoeffZero w 1 := by
    rw [← hc1_eq, Complex.conj_eq_iff_im.mpr hc₁_im]
  have hω3_1 : taylorCoeffZero ω₃ 1 = ρ := by simp [taylorCoeffZero_one, ρ]
  have hψ2_1 : taylorCoeffZero ψ₂ 1 = (1 - η * starRingEnd ℂ η) * ρ := by
    have hr := hψ₂_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, taylorCoeffZero_zero, hω3_1] at hr
    rw [hr]
    simp [hω₃.map_zero]
    ring
  have hω2_1 : taylorCoeffZero ω₂ 1 = η := by
    simpa [hω₂_shift 0, taylorCoeffZero_zero] using hψ₂0
  have hω2_2 : taylorCoeffZero ω₂ 2 = (1 - η * starRingEnd ℂ η) * ρ := by
    rw [hω₂_shift 1, hψ2_1]
  have hψ1_1 : taylorCoeffZero ψ₁ 1 = (1 - γ * starRingEnd ℂ γ) * η := by
    have hr := hψ₁_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, taylorCoeffZero_zero, hω2_1] at hr
    rw [hr]
    simp [hω₂.map_zero]
    ring
  have hψ1_2 : taylorCoeffZero ψ₁ 2 =
      (1 - γ * starRingEnd ℂ γ) * (1 - η * starRingEnd ℂ η) * ρ -
        starRingEnd ℂ γ * (1 - γ * starRingEnd ℂ γ) * η ^ 2 := by
    have hr := hψ₁_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero,
      hω2_1, hω2_2] at hr
    change taylorCoeffZero ψ₁ 2 = _ - (starRingEnd ℂ γ * η * taylorCoeffZero ψ₁ 1 +
      starRingEnd ℂ γ * ((1 - η * starRingEnd ℂ η) * ρ) * ψ₁ 0) at hr
    rw [hr, hψ1_1, show ψ₁ 0 = γ from hψ₁0]
    ring
  have hω1_1 : taylorCoeffZero ω₁ 1 = γ := by
    simpa [hω₁_shift 0, taylorCoeffZero_zero] using hψ₁0
  have hω1_2 : taylorCoeffZero ω₁ 2 = taylorCoeffZero ψ₁ 1 := hω₁_shift 1
  have hω1_3 : taylorCoeffZero ω₁ 3 = taylorCoeffZero ψ₁ 2 := hω₁_shift 2
  have hψ0_1 : taylorCoeffZero ψ₀ 1 = (1 - t₁ * starRingEnd ℂ t₁) * γ := by
    have hr := hψ₀_rec 1 le_rfl
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, taylorCoeffZero_zero, hω1_1] at hr
    rw [hr]
    simp [hω₁.map_zero]
    ring
  have hψ0_2 : taylorCoeffZero ψ₀ 2 =
      (1 - t₁ * starRingEnd ℂ t₁) * taylorCoeffZero ψ₁ 1 -
        starRingEnd ℂ t₁ * (1 - t₁ * starRingEnd ℂ t₁) * γ ^ 2 := by
    have hr := hψ₀_rec 2 (by decide)
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero,
      hω1_1, hω1_2] at hr
    change taylorCoeffZero ψ₀ 2 = _ - (starRingEnd ℂ t₁ * γ * taylorCoeffZero ψ₀ 1 +
      starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 1 * ψ₀ 0) at hr
    rw [hr, hψ0_1, show ψ₀ 0 = t₁ from hψ₀0]
    ring
  have hψ0_3 : taylorCoeffZero ψ₀ 3 =
      (1 - t₁ * starRingEnd ℂ t₁) * taylorCoeffZero ψ₁ 2 -
        starRingEnd ℂ t₁ * γ * taylorCoeffZero ψ₀ 2 -
        starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 1 * taylorCoeffZero ψ₀ 1 := by
    have hr := hψ₀_rec 3 (by decide)
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      taylorCoeffZero_zero, hω1_1, hω1_2, hω1_3] at hr
    change taylorCoeffZero ψ₀ 3 = _ - (starRingEnd ℂ t₁ * γ * taylorCoeffZero ψ₀ 2 +
      (starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 1 * taylorCoeffZero ψ₀ 1 +
        starRingEnd ℂ t₁ * taylorCoeffZero ψ₁ 2 * ψ₀ 0)) at hr
    rw [hr, show ψ₀ 0 = t₁ from hψ₀0]
    ring
  have hnorm_γ : ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) = 1 - γ * starRingEnd ℂ γ := by
    push_cast
    rw [mul_comm, conj_mul']
  have hnorm_η : ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) = 1 - η * starRingEnd ℂ η := by
    push_cast
    rw [mul_comm, conj_mul']
  refine ⟨hc1_le, γ, η, ρ, hγ, hη, hρ, ?_, ?_, ?_⟩
  · rw [hw_shift 1, hψ0_1, ht1_conj, ← hc1_eq]
    ring
  · rw [hw_shift 2, hψ0_2, hψ1_1, ht1_conj, ← hc1_eq, hnorm_γ]
    ring
  · rw [hw_shift 3, hψ0_3, hψ1_2, hψ0_2, hψ1_1, hψ0_1, ht1_conj, ← hc1_eq, hnorm_γ, hnorm_η]
    ring

end ProkhorovSzynal

/-! ### 4. Holomorphic subordination realization and ODE Taylor coefficients `(3.14)` -/

section SubordinationRealizationAndCoeffs

private lemma ofReal_mul_mem_unitBall {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_mul_segment_integral {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ w * ∫ s in (0 : ℝ)..1, g ((s : ℂ) * w)) (g z) z := by
  obtain ⟨G₀, hG₀⟩ := hg.isExactOn_ball
  let G : ℂ → ℂ := fun w ↦ G₀ w - G₀ 0
  have hG : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (g w) w :=
    fun w hw ↦ (hG₀ w hw).sub_const (G₀ 0)
  have heq : Set.EqOn (fun w ↦ w * ∫ s in (0 : ℝ)..1, g ((s : ℂ) * w)) G (Metric.ball 0 1) :=
    fun w hw ↦ by
      have hd_seg : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ ↦ G ((τ : ℂ) * w)) (w * g ((s : ℂ) * w)) s := fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hc : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * w) w s := by
          simpa using (hasDerivAt_id s).ofReal_comp.mul_const w
        exact ((hG _ (ofReal_mul_mem_unitBall hs hw)).scomp s hc).congr_deriv
          (by rw [smul_eq_mul])
      have hcont : ContinuousOn (fun τ : ℝ ↦ g ((τ : ℂ) * w)) (Set.uIcc 0 1) :=
        hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          fun τ hτ ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hτ
            exact ofReal_mul_mem_unitBall hτ hw
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_seg
        (hcont.const_mul w).intervalIntegrable
      simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, G, sub_self, sub_zero] at hint
      dsimp only [G]
      rw [← intervalIntegral.integral_const_mul, hint]
  exact (hG z hz).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

/-- Logarithmic derivative primitive kernel
$Q_{\Phi,w}(z) = \int_0^z \frac{\Phi(w(\zeta)) - 1}{\zeta}\,d\zeta$ associated with a kernel
`Φ : ℂ → ℂ` and a Schwarz map `w : ℂ → ℂ`. -/
noncomputable def subordLogKernel (Φ w : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ s in (0 : ℝ)..1, dslope (Φ ∘ w) 0 ((s : ℂ) * z)

/-- Definitional formula for `subordLogKernel`. -/
theorem subordLogKernel_def (Φ w : ℂ → ℂ) :
    subordLogKernel Φ w = fun z ↦ z * ∫ s in (0 : ℝ)..1, dslope (Φ ∘ w) 0 ((s : ℂ) * z) := by
  rfl

@[simp]
theorem subordLogKernel_zero (Φ w : ℂ → ℂ) : subordLogKernel Φ w 0 = 0 := by
  simp [subordLogKernel_def]

/-- Holomorphic convex realization
$f_{\Phi,w}(z) = \int_0^z \exp(Q_{\Phi,w}(\zeta))\,d\zeta$ solving
$1 + z f''(z) / f'(z) = \Phi(w(z))$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def subordConvexFun (Φ w : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, z * Complex.exp (subordLogKernel Φ w ((s : ℂ) * z))

/-- Definitional formula for `subordConvexFun`. -/
theorem subordConvexFun_def (Φ w : ℂ → ℂ) :
    subordConvexFun Φ w =
      fun z ↦ ∫ s in (0 : ℝ)..1, z * Complex.exp (subordLogKernel Φ w ((s : ℂ) * z)) := by
  rfl

@[simp]
theorem subordConvexFun_zero (Φ w : ℂ → ℂ) : subordConvexFun Φ w 0 = 0 := by
  simp [subordConvexFun_def]

/-- Derivative of `subordLogKernel Φ w` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_subordLogKernel {Φ w : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hw : IsSchwarzMap w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (subordLogKernel Φ w) (dslope (Φ ∘ w) 0 z) z := by
  have hcomp : DifferentiableOn ℂ (Φ ∘ w) (Metric.ball 0 1) :=
    hΦ.comp hw.differentiableOn hw.mapsTo
  have hds : DifferentiableOn ℂ (dslope (Φ ∘ w) 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hcomp
  simpa [subordLogKernel_def] using hasDerivAt_mul_segment_integral hds hz

/-- Derivative of `subordConvexFun Φ w` on `Metric.ball (0 : ℂ) 1`:
`HasDerivAt (subordConvexFun Φ w) (Complex.exp (subordLogKernel Φ w z)) z`. -/
theorem hasDerivAt_subordConvexFun {Φ w : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hw : IsSchwarzMap w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (subordConvexFun Φ w) (Complex.exp (subordLogKernel Φ w z)) z := by
  have hQ_diff : DifferentiableOn ℂ (subordLogKernel Φ w) (Metric.ball 0 1) :=
    fun ζ hζ ↦ (hasDerivAt_subordLogKernel hΦ hw hζ).differentiableAt.differentiableWithinAt
  have hmul := hasDerivAt_mul_segment_integral hQ_diff.cexp hz
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)
  rw [subordConvexFun_def]
  exact intervalIntegral.integral_const_mul ζ
    (fun s : ℝ ↦ Complex.exp (subordLogKernel Φ w ((s : ℂ) * ζ)))

/-- Pointwise differential subordination identity
$1 + z f_{\Phi,w}''(z) / f_{\Phi,w}'(z) = \Phi(w(z))$ on `Metric.ball (0 : ℂ) 1`. -/
theorem one_add_mul_deriv_div_subordConvexFun {Φ w : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1) (hw : IsSchwarzMap w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv (subordConvexFun Φ w)) z / deriv (subordConvexFun Φ w) z =
      Φ (w z) := by
  have hdf : Set.EqOn (deriv (subordConvexFun Φ w))
      (fun ζ ↦ Complex.exp (subordLogKernel Φ w ζ)) (Metric.ball 0 1) :=
    fun ζ hζ ↦ (hasDerivAt_subordConvexFun hΦ hw hζ).deriv
  have hev : deriv (subordConvexFun Φ w) =ᶠ[𝓝 z]
      fun ζ ↦ Complex.exp (subordLogKernel Φ w ζ) :=
    hdf.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hd2 : deriv (deriv (subordConvexFun Φ w)) z =
      Complex.exp (subordLogKernel Φ w z) * dslope (Φ ∘ w) 0 z := by
    rw [hev.deriv_eq, ((hasDerivAt_subordLogKernel hΦ hw hz).cexp).deriv]
  rw [hdf hz, hd2]
  dsimp only
  rw [← mul_assoc, mul_comm z _, mul_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hsub := sub_smul_dslope (Φ ∘ w) 0 z
  have hcomp0 : (Φ ∘ w) 0 = 1 := by
    simp [hw.map_zero, hΦ0]
  rw [sub_zero, smul_eq_mul, hcomp0] at hsub
  dsimp only [Function.comp_apply] at hsub
  linear_combination hsub

/-- Membership of `subordConvexFun Φ w` in `Complex.IsMaMindaConvex Φ` for every holomorphic `Φ`
on `Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and every Schwarz map `w`. -/
theorem isMaMindaConvex_subordConvexFun {Φ w : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1) (hw : IsSchwarzMap w) :
    IsMaMindaConvex Φ (subordConvexFun Φ w) := by
  refine isMaMindaConvex_iff.mpr ⟨isNormalizedAnalytic_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun z hz ↦ (hasDerivAt_subordConvexFun hΦ hw hz).differentiableAt.differentiableWithinAt
  · exact subordConvexFun_zero Φ w
  · rw [(hasDerivAt_subordConvexFun hΦ hw (mem_ball_self one_pos)).deriv, subordLogKernel_zero,
      Complex.exp_zero]
  · intro z hz
    rw [(hasDerivAt_subordConvexFun hΦ hw hz).deriv]
    exact Complex.exp_ne_zero _
  · exact isSubordinate_iff.mpr ⟨w, hw, fun z hz ↦
      one_add_mul_deriv_div_subordConvexFun hΦ hΦ0 hw hz⟩

private lemma taylorCoeffZero_deriv {f : ℂ → ℂ} (k : ℕ) :
    taylorCoeffZero (deriv f) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast
  field_simp [hfac, hk1]

private lemma taylorCoeffZero_deriv_deriv {f : ℂ → ℂ} (k : ℕ) :
    taylorCoeffZero (deriv (deriv f)) k =
      ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 2) := by
  rw [taylorCoeffZero_deriv (f := deriv f) k, taylorCoeffZero_deriv (f := f) (k + 1)]
  ring

/-- **Fifth-order ODE Taylor coefficient identities**: if
`f ∈ Complex.IsNormalizedAnalytic` has nonvanishing derivative on `Metric.ball (0 : ℂ) 1` and
satisfies `1 + z * f''(z) / f'(z) = quadMaMinda t (w z)` on `Metric.ball (0 : ℂ) 1` for a Schwarz
map `w`, then `a₂, a₃, a₄, a₅` are given explicitly in terms of `c₁, c₂, c₃, c₄` and `t`. -/
theorem taylorCoeffZero_of_quadMaMinda_subord {t : ℝ} {f w : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hw : IsSchwarzMap w)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda t (w z)) :
    let c₁ := taylorCoeffZero w 1
    let c₂ := taylorCoeffZero w 2
    let c₃ := taylorCoeffZero w 3
    let c₄ := taylorCoeffZero w 4
    taylorCoeffZero f 2 = c₁ / 2 ∧
      taylorCoeffZero f 3 = (((1 + t : ℝ) : ℂ) * c₁ ^ 2 + c₂) / 6 ∧
      taylorCoeffZero f 4 =
        (((1 + 3 * t : ℝ) : ℂ) * c₁ ^ 3 + ((3 + 4 * t : ℝ) : ℂ) * c₁ * c₂ + 2 * c₃) / 24 ∧
      taylorCoeffZero f 5 =
        (((1 + 6 * t + 3 * t ^ 2 : ℝ) : ℂ) * c₁ ^ 4 +
          2 * ((3 + 11 * t : ℝ) : ℂ) * c₁ ^ 2 * c₂ +
          ((3 + 6 * t : ℝ) : ℂ) * c₂ ^ 2 +
          4 * ((2 + 3 * t : ℝ) : ℂ) * c₁ * c₃ + 6 * c₄) / 120 := by
  let c₁ := taylorCoeffZero w 1
  let c₂ := taylorCoeffZero w 2
  let c₃ := taylorCoeffZero w 3
  let c₄ := taylorCoeffZero w 4
  let q : ℂ → ℂ := fun z ↦ w z + (t : ℂ) * w z ^ 2
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hw_an : AnalyticAt ℂ w 0 :=
    hw.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hq_an : AnalyticAt ℂ q 0 := hw_an.add (analyticAt_const.mul (hw_an.pow 2))
  have hev : (fun z ↦ z * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z * deriv f z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1 := hode z hz
    rw [quadMaMinda_apply] at h1
    have h2 : z * deriv (deriv f) z / deriv f z = q z := by
      dsimp [q]
      linear_combination h1
    exact (div_eq_iff (hdf_ne z hz)).mp h2
  have hw0 : taylorCoeffZero w 0 = 0 := by
    rw [taylorCoeffZero_zero, hw.map_zero]
  have hw2_eq : ∀ n : ℕ,
      taylorCoeffZero (fun z ↦ w z ^ 2) n =
        ∑ k ∈ Finset.range (n + 1), taylorCoeffZero w k * taylorCoeffZero w (n - k) := by
    intro n
    simpa only [sq] using taylorCoeffZero_mul_of_analyticAt hw_an hw_an n
  have hq_eq : ∀ n : ℕ,
      taylorCoeffZero q n = taylorCoeffZero w n + (t : ℂ) * taylorCoeffZero (fun z ↦ w z ^ 2) n :=
    fun n ↦ by
      dsimp [q]
      simp only [taylorCoeffZero_def]
      have hcd2 : ContDiffAt ℂ n (fun z ↦ (t : ℂ) * w z ^ 2) 0 :=
        contDiffAt_const.mul (hw_an.contDiffAt.pow 2)
      rw [iteratedDeriv_fun_add hw_an.contDiffAt hcd2, iteratedDeriv_const_mul_field]
      ring
  have hq0 : taylorCoeffZero q 0 = 0 := by
    rw [hq_eq 0, hw2_eq 0, Finset.sum_range_one]
    simp [hw0]
  have hq1 : taylorCoeffZero q 1 = c₁ := by
    rw [hq_eq 1, hw2_eq 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hw0, c₁]
  have hq2 : taylorCoeffZero q 2 = c₂ + (t : ℂ) * c₁ ^ 2 := by
    rw [hq_eq 2, hw2_eq 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl, hw0]
    dsimp [c₁, c₂]
    ring
  have hq3 : taylorCoeffZero q 3 = c₃ + 2 * (t : ℂ) * c₁ * c₂ := by
    rw [hq_eq 3, hw2_eq 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show (3 - 1 : ℕ) = 2 by rfl,
      show (3 - 2 : ℕ) = 1 by rfl, hw0]
    dsimp [c₁, c₂, c₃]
    ring
  have hq4 : taylorCoeffZero q 4 = c₄ + (t : ℂ) * (2 * c₁ * c₃ + c₂ ^ 2) := by
    rw [hq_eq 4, hw2_eq 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show (4 - 1 : ℕ) = 3 by rfl,
      show (4 - 2 : ℕ) = 2 by rfl, show (4 - 3 : ℕ) = 1 by rfl, hw0]
    dsimp [c₁, c₂, c₃, c₄]
    ring
  have hrec : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 2) =
        ∑ k ∈ Finset.range (m + 2),
          taylorCoeffZero q k * (((m + 1 - k + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1 - k + 1)) :=
    fun m ↦ by
      have hlhs : taylorCoeffZero (fun z ↦ z * deriv (deriv f) z) (m + 1) =
          taylorCoeffZero (fun z ↦ q z * deriv f z) (m + 1) := by
        simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq (m + 1)]
      rw [taylorCoeffZero_id_mul hf_an.deriv.deriv m, taylorCoeffZero_deriv_deriv m,
        taylorCoeffZero_mul_of_analyticAt hq_an hf_an.deriv (m + 1)] at hlhs
      rw [hlhs]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [taylorCoeffZero_deriv (m + 1 - k)]
  have ha1 : taylorCoeffZero f 1 = 1 := by
    rw [taylorCoeffZero_one, hf.deriv_zero]
  have hr0 := hrec 0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hr0
  simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_self, hq0, hq1, ha1] at hr0
  have ha2 : taylorCoeffZero f 2 = c₁ / 2 := by
    push_cast at hr0
    linear_combination hr0 / 2
  have hr1 := hrec 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hr1
  simp only [show (1 + 2 : ℕ) = 3 by rfl, show (1 + 1 : ℕ) = 2 by rfl, Nat.sub_zero, Nat.sub_self,
    show (2 - 1 : ℕ) = 1 by rfl, hq0, hq1, hq2, ha1, ha2] at hr1
  have ha3 : taylorCoeffZero f 3 = (((1 + t : ℝ) : ℂ) * c₁ ^ 2 + c₂) / 6 := by
    push_cast at hr1 ⊢
    linear_combination hr1 / 6
  have hr2 := hrec 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hr2
  simp only [show (2 + 2 : ℕ) = 4 by rfl, show (2 + 1 : ℕ) = 3 by rfl, Nat.sub_zero, Nat.sub_self,
    show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
    hq0, hq1, hq2, hq3, ha1, ha2, ha3] at hr2
  have ha4 : taylorCoeffZero f 4 =
      (((1 + 3 * t : ℝ) : ℂ) * c₁ ^ 3 + ((3 + 4 * t : ℝ) : ℂ) * c₁ * c₂ + 2 * c₃) / 24 := by
    push_cast at hr2 ⊢
    linear_combination hr2 / 12
  have hr3 := hrec 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hr3
  simp only [show (3 + 2 : ℕ) = 5 by rfl, show (3 + 1 : ℕ) = 4 by rfl, Nat.sub_zero, Nat.sub_self,
    show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl, show (4 - 3 : ℕ) = 1 by rfl,
    hq0, hq1, hq2, hq3, hq4, ha1, ha2, ha3, ha4] at hr3
  have ha5 : taylorCoeffZero f 5 =
      (((1 + 6 * t + 3 * t ^ 2 : ℝ) : ℂ) * c₁ ^ 4 +
        2 * ((3 + 11 * t : ℝ) : ℂ) * c₁ ^ 2 * c₂ +
        ((3 + 6 * t : ℝ) : ℂ) * c₂ ^ 2 +
        4 * ((2 + 3 * t : ℝ) : ℂ) * c₁ * c₃ + 6 * c₄) / 120 := by
    push_cast at hr3 ⊢
    linear_combination hr3 / 20
  exact ⟨ha2, ha3, ha4, ha5⟩

end SubordinationRealizationAndCoeffs

end Papers.arxiv_2604_16833
