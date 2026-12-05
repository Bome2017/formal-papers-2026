module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.GlobalMesh
public import Papers.arxiv_2610_34755.Indicators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Face-Jump Oscillation Indicators and Degree-Dependent Subcell Indicator

Formalizes the oscillation-eliminating (OE) face-jump indicator channel and polynomial-degree-
dependent subcell blending indicator of Yang (`arXiv:2610.34755`) in Lean under standard Lean
axioms:
* unit-interval coordinate maps (`unitRefCoord`, `refCoordOfUnit`), normalized LGL weights
  (`normGLLWeight`), exact `ℝ[X]` chain rule (`hasDerivAt_refCoordOfUnit`,
  `hasDerivAt_unitComp_poly`), and `m`-fold nodal differentiation `unitNodalDeriv1D` with
  universal constant vanishing (`unitNodalDeriv1D_const`);
* directional interior faces and patches (`intFacesDirX`, `intFacesDirY`, `patchDirX`,
  `patchDirY`) on `CartesianDGMesh`, patch means and normalization (`patchMean`,
  `faceMagnitudeFloor`, `patchScale`), and nodal face derivative jumps
  (`faceUnitDerivJumpScalarSq`, `faceUnitDerivJumpVec3Sq`, `faceUnitDerivJumpMat3Sq`,
  `nodalNormalizedFaceJumpScalar`, `nodalNormalizedFaceJumpVec3`, `nodalNormalizedFaceJumpMat3`);
* highest-shell modal energy weight (`highShellWeight`), end-to-end element channels
  (`meshElementFaceZeroAlpha`, `meshElementFaceHighAlpha`, `meshElementIndicator`) with `[0, 1]`
  bounds, `C_OE` antitonicity, constant-patch vanishing (`constant_state_indicator_eq_zero`), and
  open `2 × 2` witness (`stiffenedGas_equilibrium_indicator_vanishes`).

## Main declarations

* `Papers.arxiv_2610_34755.unitRefCoord`, `Papers.arxiv_2610_34755.refCoordOfUnit`,
  `Papers.arxiv_2610_34755.hasDerivAt_unitComp_poly`,
  `Papers.arxiv_2610_34755.unitNodalDeriv1D`, `Papers.arxiv_2610_34755.unitNodalDeriv1D_const`.
* `Papers.arxiv_2610_34755.intFacesDirX`, `Papers.arxiv_2610_34755.intFacesDirY`,
  `Papers.arxiv_2610_34755.patchDirX`, `Papers.arxiv_2610_34755.patchDirY`,
  `Papers.arxiv_2610_34755.nodalNormalizedFaceJumpScalar`,
  `Papers.arxiv_2610_34755.nodalNormalizedFaceJumpVec3`,
  `Papers.arxiv_2610_34755.nodalNormalizedFaceJumpMat3`.
* `Papers.arxiv_2610_34755.highShellWeight`, `Papers.arxiv_2610_34755.probUnion`,
  `Papers.arxiv_2610_34755.degreeDependentIndicator`,
  `Papers.arxiv_2610_34755.meshElementFaceZeroAlpha`,
  `Papers.arxiv_2610_34755.meshElementFaceHighAlpha`,
  `Papers.arxiv_2610_34755.meshElementIndicator`,
  `Papers.arxiv_2610_34755.meshElementIndicator_antitone_cOE`,
  `Papers.arxiv_2610_34755.constant_state_indicator_eq_zero`,
  `Papers.arxiv_2610_34755.stiffenedGas_equilibrium_indicator_vanishes`.

## Source correspondence

* Section 5.2.2–5.2.3 & Remarks 5.1–5.2 of `arXiv:2610.34755`: face-jump normalization,
  unit-interval derivative jumps, directional patches, zero- and highest-order face activations,
  shell weights, degree-dependent blending `α_K`, `C_OE` monotonicity, and constant-state recovery.

## Formalization Notes

None in the scope of this module (`arXiv:2610.34755`, Section 5.2).
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Elasticity Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped Polynomial

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState

/-! ### 1. Unit-Interval Derivative Chain Rule, Normalized Weights, and Patch Normalization -/

section UnitIntervalAndPatch

/-- Unit-interval reference coordinate `\widehat ξ_d = (ξ_d + 1) / 2` on `[0, 1]`. -/
noncomputable def unitRefCoord (ξ : ℝ) : ℝ := (ξ + 1) / 2
theorem unitRefCoord_def (ξ : ℝ) : unitRefCoord ξ = (ξ + 1) / 2 := rfl
@[simp] theorem unitRefCoord_neg_one : unitRefCoord (-1) = 0 := by norm_num [unitRefCoord_def]
@[simp] theorem unitRefCoord_one : unitRefCoord 1 = 1 := by norm_num [unitRefCoord_def]

/-- Inverse affine map `ξ = 2 \widehat ξ - 1` from `[0, 1]` to `[-1, 1]`. -/
noncomputable def refCoordOfUnit (ξHat : ℝ) : ℝ := 2 * ξHat - 1
theorem refCoordOfUnit_def (ξHat : ℝ) : refCoordOfUnit ξHat = 2 * ξHat - 1 := rfl
@[simp] theorem unitRefCoord_refCoordOfUnit (ξHat : ℝ) :
    unitRefCoord (refCoordOfUnit ξHat) = ξHat := by rw [unitRefCoord_def, refCoordOfUnit_def]; ring
@[simp] theorem refCoordOfUnit_unitRefCoord (ξ : ℝ) :
    refCoordOfUnit (unitRefCoord ξ) = ξ := by rw [refCoordOfUnit_def, unitRefCoord_def]; ring

/-- Chain-rule scale factor `d(refCoordOfUnit)/d\widehat ξ = 2`. -/
theorem hasDerivAt_refCoordOfUnit (ξHat : ℝ) : HasDerivAt refCoordOfUnit 2 ξHat := by
  change HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 ξHat
  simpa [mul_one] using (((hasDerivAt_id ξHat).const_mul (2 : ℝ)).sub_const (1 : ℝ))

private noncomputable def unitPolyDerivStep (q : ℝ[X]) : ℝ[X] := Polynomial.C (2 : ℝ) * q.derivative

private theorem iterate_deriv_comp_refCoordOfUnit : ∀ (m : ℕ) (p : ℝ[X]) (ξHat : ℝ),
    (deriv^[m] (fun x ↦ p.eval (refCoordOfUnit x))) ξHat =
      (unitPolyDerivStep^[m] p).eval (refCoordOfUnit ξHat)
  | 0, p, ξHat => by simp
  | m + 1, p, ξHat => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      funext (iterate_deriv_comp_refCoordOfUnit m p)]
    set q : ℝ[X] := unitPolyDerivStep^[m] p
    have hcomp : HasDerivAt (fun x ↦ q.eval (refCoordOfUnit x))
        ((unitPolyDerivStep q).eval (refCoordOfUnit ξHat)) ξHat := by
      have hd := (q.hasDerivAt (refCoordOfUnit ξHat)).comp ξHat (hasDerivAt_refCoordOfUnit ξHat)
      have hmul : (q.derivative.eval (refCoordOfUnit ξHat)) * 2 =
          (unitPolyDerivStep q).eval (refCoordOfUnit ξHat) := by
        simp [unitPolyDerivStep, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
      exact hmul ▸ hd
    exact hcomp.deriv

private theorem natDegree_unitPolyDerivStep_le (p : ℝ[X]) :
    (unitPolyDerivStep p).natDegree ≤ p.natDegree :=
  (Polynomial.natDegree_C_mul_le (2 : ℝ) p.derivative).trans
    ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))

/-- Discrete `m`-fold unit-interval nodal differentiation `(2 D^{\mathrm{SBP}})^m u`. -/
noncomputable def unitNodalDeriv1D (N m : ℕ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  ((2 : ℝ) • gllDiffMatrix N).mulVec^[m] u
theorem unitNodalDeriv1D_def (N m : ℕ) (u : Fin (N + 1) → ℝ) :
    unitNodalDeriv1D N m u = ((2 : ℝ) • gllDiffMatrix N).mulVec^[m] u := rfl
@[simp] theorem unitNodalDeriv1D_zero (N : ℕ) (u : Fin (N + 1) → ℝ) :
    unitNodalDeriv1D N 0 u = u := rfl
theorem unitNodalDeriv1D_succ (N m : ℕ) (u : Fin (N + 1) → ℝ) :
    unitNodalDeriv1D N (m + 1) u = ((2 : ℝ) • gllDiffMatrix N).mulVec (unitNodalDeriv1D N m u) :=
  Function.iterate_succ_apply' _ m u

/-- Exact discrete-to-analytic correspondence on `ℙ_N`: iterating `deriv` `m` times on
`ξHat ↦ p.eval (refCoordOfUnit ξHat)` at `unitRefCoord (gllRefNodes N i)` equals
`unitNodalDeriv1D N m (fun k ↦ p.eval (gllRefNodes N k)) i` for `p.natDegree ≤ N`. -/
theorem hasDerivAt_unitComp_poly {N : ℕ} (m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (i : Fin (N + 1)) :
    (deriv^[m] (fun ξHat ↦ p.eval (refCoordOfUnit ξHat))) (unitRefCoord (gllRefNodes N i)) =
      unitNodalDeriv1D N m (fun k ↦ p.eval (gllRefNodes N k)) i := by
  have hiter : ∀ (k : ℕ) (q : ℝ[X]), q.natDegree ≤ N →
      unitNodalDeriv1D N k (fun j ↦ q.eval (gllRefNodes N j)) =
        fun j ↦ (unitPolyDerivStep^[k] q).eval (gllRefNodes N j) := by
    intro k; induction k with
    | zero => intro q _; rfl
    | succ k ih =>
      intro q hq
      have h1 : ((2 : ℝ) • gllDiffMatrix N).mulVec (fun j ↦ q.eval (gllRefNodes N j)) =
          fun j ↦ (unitPolyDerivStep q).eval (gllRefNodes N j) := by
        rw [Matrix.smul_mulVec, gllDiffMatrix_mulVec_eval_poly hq]
        ext j; simp [unitPolyDerivStep, Polynomial.eval_mul, Polynomial.eval_C]
      rw [unitNodalDeriv1D_def, Function.iterate_succ_apply]
      change unitNodalDeriv1D N k (((2 : ℝ) • gllDiffMatrix N).mulVec
        (fun j ↦ q.eval (gllRefNodes N j))) = _
      rw [h1, ih _ ((natDegree_unitPolyDerivStep_le q).trans hq), Function.iterate_succ_apply]
  rw [iterate_deriv_comp_refCoordOfUnit, refCoordOfUnit_unitRefCoord, hiter m p hp]

/-- Universal constant-state vanishing of `unitNodalDeriv1D` for all `N, m : ℕ`. -/
theorem unitNodalDeriv1D_const (N m : ℕ) (c : ℝ) :
    unitNodalDeriv1D N m (fun _ ↦ c) =
      if m = 0 then (fun _ ↦ c) else (0 : Fin (N + 1) → ℝ) := by
  cases m with
  | zero => simp [unitNodalDeriv1D_zero]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hstep1 : ((2 : ℝ) • gllDiffMatrix N).mulVec (fun _ ↦ c) = 0 := by
      ext i; rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
      simp_rw [← Finset.sum_mul, sum_gllDiffMatrix_row N i, zero_mul, mul_zero]; rfl
    have hstep0 : ((2 : ℝ) • gllDiffMatrix N).mulVec (0 : Fin (N + 1) → ℝ) = 0 :=
      Matrix.mulVec_zero _
    rw [unitNodalDeriv1D_def, Function.iterate_succ_apply, hstep1]; clear hstep1
    induction m with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hstep0, ih]

/-- Normalized 1D LGL quadrature weight `\widehat ω_q = ω_q / 2`. -/
noncomputable def normGLLWeight (N : ℕ) (q : Fin (N + 1)) : ℝ := gllRefWeights N q / 2
theorem normGLLWeight_def (N : ℕ) (q : Fin (N + 1)) :
    normGLLWeight N q = gllRefWeights N q / 2 := rfl
theorem normGLLWeight_pos {N : ℕ} (hN : 1 ≤ N) (q : Fin (N + 1)) : 0 < normGLLWeight N q :=
  div_pos (gllRefWeights_pos hN q) two_pos
theorem normGLLWeight_nonneg {N : ℕ} (hN : 1 ≤ N) (q : Fin (N + 1)) : 0 ≤ normGLLWeight N q :=
  (normGLLWeight_pos hN q).le
theorem sum_normGLLWeight {N : ℕ} (hN : 1 ≤ N) : ∑ q : Fin (N + 1), normGLLWeight N q = 1 := by
  simp_rw [normGLLWeight_def, div_eq_mul_inv, ← Finset.sum_mul, sum_gllRefWeights hN]; norm_num
theorem sum_normGLLWeight_prod {N : ℕ} (hN : 1 ≤ N) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), normGLLWeight N i * normGLLWeight N j) = 1 := by
  simp_rw [← Finset.mul_sum, sum_normGLLWeight hN, mul_one]; exact sum_normGLLWeight hN

/-- LGL-weighted directional patch mean `\langle Z_h \rangle_{\mathcal{P}_{d,K}}`. -/
noncomputable def patchMean {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (Z : κ → Fin (N + 1) → Fin (N + 1) → V) : V :=
  (patch.card : ℝ)⁻¹ • ∑ K' ∈ patch, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    (normGLLWeight N i * normGLLWeight N j) • Z K' i j
theorem patchMean_def {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (Z : κ → Fin (N + 1) → Fin (N + 1) → V) :
    patchMean N patch Z = (patch.card : ℝ)⁻¹ • ∑ K' ∈ patch, ∑ i : Fin (N + 1),
      ∑ j : Fin (N + 1), (normGLLWeight N i * normGLLWeight N j) • Z K' i j := rfl
theorem patchMean_const {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 1 ≤ N) {patch : Finset κ} (hp : patch.Nonempty) (z₀ : V) :
    patchMean N patch (fun _ _ _ ↦ z₀) = z₀ := by
  have hcard : (patch.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.card_pos.ne'
  have hel : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (normGLLWeight N i * normGLLWeight N j) • z₀) = z₀ := by
    simp_rw [← Finset.sum_smul, sum_normGLLWeight_prod hN, one_smul]
  rw [patchMean_def, Finset.sum_congr rfl fun _ _ ↦ hel, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
theorem patchMean_add_const {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 1 ≤ N) {patch : Finset κ} (hp : patch.Nonempty)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) (c : V) :
    patchMean N patch (fun K' i j ↦ Z K' i j + c) = patchMean N patch Z + c := by
  rw [patchMean_def]
  simp_rw [smul_add, Finset.sum_add_distrib, smul_add, ← patchMean_def, patchMean_const hN hp c]
theorem sub_patchMean_add_const {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 1 ≤ N) {patch : Finset κ} (hp : patch.Nonempty)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) (c : V) (K' : κ) (i j : Fin (N + 1)) :
    (Z K' i j + c) - patchMean N patch (fun K'' i' j' ↦ Z K'' i' j' + c) =
      Z K' i j - patchMean N patch Z := by rw [patchMean_add_const hN hp Z c]; abel
theorem sub_patchMean_const {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 1 ≤ N) {patch : Finset κ} (hp : patch.Nonempty) (z₀ : V) :
    z₀ - patchMean N patch (fun _ _ _ ↦ z₀) = 0 := by rw [patchMean_const hN hp z₀, sub_self]

/-- Nodal patch amplitude `\mathcal{A}_{d,K}^Z`. -/
noncomputable def patchAmplitude {κ V : Type*} (N : ℕ) (patch : Finset κ) (normZ : V → ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) : ℝ :=
  if h : patch.Nonempty then
    patch.sup' h fun K' ↦ elemNodalAmplitude N (fun i j ↦ normZ (Z K' i j))
  else 0
theorem patchAmplitude_def {κ V : Type*} (N : ℕ) (patch : Finset κ) (normZ : V → ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) : patchAmplitude N patch normZ Z =
      if h : patch.Nonempty then
        patch.sup' h fun K' ↦ elemNodalAmplitude N (fun i j ↦ normZ (Z K' i j)) else 0 := rfl
theorem le_patchAmplitude {κ V : Type*} (N : ℕ) {patch : Finset κ} {K' : κ}
    (hK : K' ∈ patch) (normZ : V → ℝ) (Z : κ → Fin (N + 1) → Fin (N + 1) → V)
    (i j : Fin (N + 1)) : normZ (Z K' i j) ≤ patchAmplitude N patch normZ Z := by
  rw [patchAmplitude_def]; split_ifs with hp
  · exact (le_elemNodalAmplitude N _ i j).trans
      (Finset.le_sup' (fun K'' ↦ elemNodalAmplitude N (fun i' j' ↦ normZ (Z K'' i' j'))) hK)
  · exact (hp ⟨K', hK⟩).elim

/-- Scale-aware face magnitude floor `\varepsilon_{d,K}^Z`. -/
noncomputable def faceMagnitudeFloor (epsMach sZ ampPatch : ℝ) : ℝ :=
  max (100 * epsMach * sZ) (relFloorTol * ampPatch)
theorem faceMagnitudeFloor_def (epsMach sZ ampPatch : ℝ) :
    faceMagnitudeFloor epsMach sZ ampPatch = max (100 * epsMach * sZ) (relFloorTol * ampPatch) :=
  rfl
theorem faceMagnitudeFloor_pos (epsMach sZ ampPatch : ℝ) (heps : 0 < epsMach) (hs : 0 < sZ) :
    0 < faceMagnitudeFloor epsMach sZ ampPatch := by
  rw [faceMagnitudeFloor_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Maximum nodal deviation from the patch mean. -/
noncomputable def patchDeviationMax {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (normZ : V → ℝ) (Z : κ → Fin (N + 1) → Fin (N + 1) → V) : ℝ :=
  patchAmplitude N patch normZ (fun K' i j ↦ Z K' i j - patchMean N patch Z)
theorem patchDeviationMax_def {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (normZ : V → ℝ) (Z : κ → Fin (N + 1) → Fin (N + 1) → V) :
    patchDeviationMax N patch normZ Z =
      patchAmplitude N patch normZ (fun K' i j ↦ Z K' i j - patchMean N patch Z) := rfl
theorem patchDeviationMax_add_const {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 1 ≤ N) {patch : Finset κ} (hp : patch.Nonempty) (normZ : V → ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) (c : V) :
    patchDeviationMax N patch normZ (fun K' i j ↦ Z K' i j + c) =
      patchDeviationMax N patch normZ Z := by
  rw [patchDeviationMax_def, patchDeviationMax_def]
  congr 1; ext K' i j; exact sub_patchMean_add_const hN hp Z c K' i j
theorem patchDeviationMax_const {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} (hN : 1 ≤ N) (patch : Finset κ) {normZ : V → ℝ} (hn0 : normZ 0 = 0) (z₀ : V) :
    patchDeviationMax N patch normZ (fun _ _ _ ↦ z₀) = 0 := by
  rw [patchDeviationMax_def, patchAmplitude_def]; split_ifs with hp
  · refine le_antisymm (Finset.sup'_le hp _ fun _ _ ↦ ?_) ?_
    · rw [elemNodalAmplitude_def]; exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by
        rw [sub_patchMean_const hN hp z₀, hn0]
    · have ⟨K₀, hK₀⟩ := hp
      have h0 : normZ (z₀ - patchMean N patch (fun _ _ _ ↦ z₀)) = 0 := by
        rw [sub_patchMean_const hN hp z₀, hn0]
      exact h0 ▸ (le_elemNodalAmplitude N _ 0 0).trans (Finset.le_sup' (fun _ ↦
        elemNodalAmplitude N (fun _ _ ↦ normZ (z₀ - patchMean N patch (fun _ _ _ ↦ z₀)))) hK₀)
  · rfl

/-- Patch normalization scale `\Delta_{d,K}^Z`. -/
noncomputable def patchScale {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (normZ : V → ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) (epsFloor : ℝ) : ℝ :=
  max (patchDeviationMax N patch normZ Z) epsFloor
theorem patchScale_def {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (normZ : V → ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) (epsFloor : ℝ) :
    patchScale N patch normZ Z epsFloor = max (patchDeviationMax N patch normZ Z) epsFloor := rfl
theorem patchScale_pos {κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (patch : Finset κ) (normZ : V → ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → V) {epsMach sZ ampPatch : ℝ}
    (heps : 0 < epsMach) (hs : 0 < sZ) :
    0 < patchScale N patch normZ Z (faceMagnitudeFloor epsMach sZ ampPatch) :=
  lt_of_lt_of_le (faceMagnitudeFloor_pos epsMach sZ ampPatch heps hs) (le_max_right _ _)

end UnitIntervalAndPatch

/-! ### 2. Directional `CartesianDGMesh` Patches and Face-Derivative Jump Operators -/

section MeshFaceJumps

/-- Scalar normal-slice `m`-th unit-interval derivative evaluated on boundary side `s` at `q`. -/
noncomputable def faceUnitDerivScalar (N m : ℕ) (z : Fin (N + 1) → Fin (N + 1) → ℝ) :
    RectFace2D → Fin (N + 1) → ℝ
  | .left, q => unitNodalDeriv1D N m (z · q) 0
  | .right, q => unitNodalDeriv1D N m (z · q) (Fin.last N)
  | .bottom, q => unitNodalDeriv1D N m (z q) 0
  | .top, q => unitNodalDeriv1D N m (z q) (Fin.last N)
theorem faceUnitDerivScalar_def (N m : ℕ) (z : Fin (N + 1) → Fin (N + 1) → ℝ) (s : RectFace2D)
    (q : Fin (N + 1)) : faceUnitDerivScalar N m z s q = match s with
      | .left => unitNodalDeriv1D N m (z · q) 0
      | .right => unitNodalDeriv1D N m (z · q) (Fin.last N)
      | .bottom => unitNodalDeriv1D N m (z q) 0
      | .top => unitNodalDeriv1D N m (z q) (Fin.last N) := by cases s <;> rfl
theorem faceUnitDerivScalar_const (N m : ℕ) (c : ℝ) (s : RectFace2D) (q : Fin (N + 1)) :
    faceUnitDerivScalar N m (fun _ _ ↦ c) s q = if m = 0 then c else 0 := by
  cases s <;> simp only [faceUnitDerivScalar_def, unitNodalDeriv1D_const] <;> split_ifs <;> rfl

/-- Interior-face scalar unit-interval derivative jump across `(K, s)` and `M.flip (K, s)`. -/
noncomputable def faceUnitDerivJumpScalar {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) (s : RectFace2D)
    (q : Fin (N + 1)) : ℝ :=
  faceUnitDerivScalar N m (Z (M.flip (K, s)).1) (M.flip (K, s)).2 q -
    faceUnitDerivScalar N m (Z K) s q
theorem faceUnitDerivJumpScalar_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) (s : RectFace2D)
    (q : Fin (N + 1)) : faceUnitDerivJumpScalar M K N m Z s q =
      faceUnitDerivScalar N m (Z (M.flip (K, s)).1) (M.flip (K, s)).2 q -
        faceUnitDerivScalar N m (Z K) s q := rfl

/-- Squared scalar face jump `|⟦\partial_{\widehat\xi_d}^m Z_h⟧_{f,q}|²`. -/
noncomputable def faceUnitDerivJumpScalarSq {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) (s : RectFace2D)
    (q : Fin (N + 1)) : ℝ := (faceUnitDerivJumpScalar M K N m Z s q) ^ 2
theorem faceUnitDerivJumpScalarSq_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) (s : RectFace2D)
    (q : Fin (N + 1)) : faceUnitDerivJumpScalarSq M K N m Z s q =
      (faceUnitDerivJumpScalar M K N m Z s q) ^ 2 := rfl

/-- Componentwise `3`-vector face jump `⟦\partial_{\widehat\xi_d}^m Z_h⟧_{f,q}`. -/
noncomputable def faceUnitDerivJumpVec3 {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) (s : RectFace2D)
    (q : Fin (N + 1)) (c : Fin 3) : ℝ :=
  faceUnitDerivJumpScalar M K N m (fun K' i j ↦ Z K' i j c) s q
theorem faceUnitDerivJumpVec3_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) (s : RectFace2D)
    (q : Fin (N + 1)) (c : Fin 3) : faceUnitDerivJumpVec3 M K N m Z s q c =
      faceUnitDerivJumpScalar M K N m (fun K' i j ↦ Z K' i j c) s q := rfl

/-- Squared Euclidean `3`-vector face jump `‖⟦\partial_{\widehat\xi_d}^m Z_h⟧_{f,q}‖₂²`. -/
noncomputable def faceUnitDerivJumpVec3Sq {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) (s : RectFace2D)
    (q : Fin (N + 1)) : ℝ := vecNormSq3 (faceUnitDerivJumpVec3 M K N m Z s q)
theorem faceUnitDerivJumpVec3Sq_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) (s : RectFace2D)
    (q : Fin (N + 1)) :
    faceUnitDerivJumpVec3Sq M K N m Z s q = vecNormSq3 (faceUnitDerivJumpVec3 M K N m Z s q) := rfl

/-- Entrywise `3 × 3` matrix face jump `⟦\partial_{\widehat\xi_d}^m Z_h⟧_{f,q}`. -/
noncomputable def faceUnitDerivJumpMat3 {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (s : RectFace2D) (q : Fin (N + 1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ faceUnitDerivJumpScalar M K N m (fun K' i j ↦ Z K' i j a b) s q
theorem faceUnitDerivJumpMat3_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (s : RectFace2D) (q : Fin (N + 1)) : faceUnitDerivJumpMat3 M K N m Z s q =
      Matrix.of fun a b ↦ faceUnitDerivJumpScalar M K N m (fun K' i j ↦ Z K' i j a b) s q := rfl

/-- Squared Frobenius `3 × 3` matrix face jump `‖⟦\partial_{\widehat\xi_d}^m Z_h⟧_{f,q}‖_F²`. -/
noncomputable def faceUnitDerivJumpMat3Sq {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (s : RectFace2D) (q : Fin (N + 1)) : ℝ := frobeniusNormSq (faceUnitDerivJumpMat3 M K N m Z s q)
theorem faceUnitDerivJumpMat3Sq_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (s : RectFace2D) (q : Fin (N + 1)) : faceUnitDerivJumpMat3Sq M K N m Z s q =
      frobeniusNormSq (faceUnitDerivJumpMat3 M K N m Z s q) := rfl

/-- Directional `x`-normal interior faces `\partial_x^{\mathrm{int}} K` of `K` on `M`. -/
def intFacesDirX {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    Finset RectFace2D := ({.left, .right} : Finset RectFace2D).filter (fun s ↦ (K, s) ∈ M.intFaces)
theorem intFacesDirX_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    intFacesDirX M K = ({.left, .right} : Finset RectFace2D).filter (fun s ↦ (K, s) ∈ M.intFaces) :=
  rfl

/-- Directional `y`-normal interior faces `\partial_y^{\mathrm{int}} K` of `K` on `M`. -/
def intFacesDirY {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    Finset RectFace2D :=
  ({.bottom, .top} : Finset RectFace2D).filter (fun s ↦ (K, s) ∈ M.intFaces)
theorem intFacesDirY_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    intFacesDirY M K = ({.bottom, .top} : Finset RectFace2D).filter (fun s ↦ (K, s) ∈ M.intFaces) :=
  rfl

/-- Directional `x`-neighbor patch `\mathcal{P}_{x,K}` of `K` and its `x`-interior neighbors. -/
def patchDirX {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) : Finset κ :=
  insert K ((intFacesDirX M K).image fun s ↦ (M.flip (K, s)).1)
theorem patchDirX_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    patchDirX M K = insert K ((intFacesDirX M K).image fun s ↦ (M.flip (K, s)).1) := rfl

/-- Directional `y`-neighbor patch `\mathcal{P}_{y,K}` of `K` and its `y`-interior neighbors. -/
def patchDirY {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) : Finset κ :=
  insert K ((intFacesDirY M K).image fun s ↦ (M.flip (K, s)).1)
theorem patchDirY_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    patchDirY M K = insert K ((intFacesDirY M K).image fun s ↦ (M.flip (K, s)).1) := rfl

theorem mem_patchDirX_self {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    K ∈ patchDirX M K := Finset.mem_insert_self K _
theorem mem_patchDirY_self {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    K ∈ patchDirY M K := Finset.mem_insert_self K _
theorem patchDirX_nonempty {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    (patchDirX M K).Nonempty := ⟨K, mem_patchDirX_self M K⟩
theorem patchDirY_nonempty {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (K : κ) :
    (patchDirY M K).Nonempty := ⟨K, mem_patchDirY_self M K⟩
theorem flip_mem_patchDirX {κ : Type*} [DecidableEq κ] {M : CartesianDGMesh κ} {K : κ}
    {s : RectFace2D} (hs : s ∈ intFacesDirX M K) : (M.flip (K, s)).1 ∈ patchDirX M K :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)
theorem flip_mem_patchDirY {κ : Type*} [DecidableEq κ] {M : CartesianDGMesh κ} {K : κ}
    {s : RectFace2D} (hs : s ∈ intFacesDirY M K) : (M.flip (K, s)).1 ∈ patchDirY M K :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)

/-- Prefactor `(2m + 1) / (2 (2N - 1) m!)` in the normalized face-jump formula. -/
noncomputable def faceJumpPrefactor (N m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ))
theorem faceJumpPrefactor_def (N m : ℕ) :
    faceJumpPrefactor N m = (2 * (m : ℝ) + 1) / (2 * (2 * (N : ℝ) - 1) * (m.factorial : ℝ)) := rfl
theorem faceJumpPrefactor_pos {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : 0 < faceJumpPrefactor N m := by
  rw [faceJumpPrefactor_def]; have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  exact div_pos (by positivity) (mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.factorial_pos m)))

/-- Unscaled interior-face LGL jump norm. -/
noncomputable def faceJumpUnscaledNorm {φ : Type*} (N : ℕ) (intFaces : Finset φ)
    (jumpNormSq : φ → Fin (N + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ f ∈ intFaces, ∑ q : Fin (N + 1), normGLLWeight N q * jumpNormSq f q)
theorem faceJumpUnscaledNorm_def {φ : Type*} (N : ℕ) (intFaces : Finset φ)
    (jumpNormSq : φ → Fin (N + 1) → ℝ) : faceJumpUnscaledNorm N intFaces jumpNormSq =
      Real.sqrt (∑ f ∈ intFaces, ∑ q : Fin (N + 1), normGLLWeight N q * jumpNormSq f q) := rfl
theorem faceJumpUnscaledNorm_nonneg {φ : Type*} (N : ℕ) (intFaces : Finset φ)
    (jumpNormSq : φ → Fin (N + 1) → ℝ) : 0 ≤ faceJumpUnscaledNorm N intFaces jumpNormSq :=
  Real.sqrt_nonneg _
@[simp] theorem faceJumpUnscaledNorm_zero {φ : Type*} (N : ℕ) (intFaces : Finset φ) :
    faceJumpUnscaledNorm N intFaces (fun _ _ ↦ 0) = 0 := by simp [faceJumpUnscaledNorm_def]

/-- Normalized interior-face jump `\sigma_{m,d,K}^Z` with floor zeroing. -/
noncomputable def normalizedFaceJump {φ : Type*} (N m : ℕ) (intFaces : Finset φ)
    (jumpNormSq : φ → Fin (N + 1) → ℝ) (epsFloor deltaScale : ℝ) : ℝ :=
  let jumpNorm := faceJumpUnscaledNorm N intFaces jumpNormSq
  if jumpNorm ≤ epsFloor then 0 else faceJumpPrefactor N m * (jumpNorm / deltaScale)
theorem normalizedFaceJump_def {φ : Type*} (N m : ℕ) (intFaces : Finset φ)
    (jumpNormSq : φ → Fin (N + 1) → ℝ) (epsFloor deltaScale : ℝ) :
    normalizedFaceJump N m intFaces jumpNormSq epsFloor deltaScale =
      if faceJumpUnscaledNorm N intFaces jumpNormSq ≤ epsFloor then 0
      else faceJumpPrefactor N m * (faceJumpUnscaledNorm N intFaces jumpNormSq / deltaScale) := rfl
theorem normalizedFaceJump_nonneg {φ : Type*} {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (intFaces : Finset φ) (jumpNormSq : φ → Fin (N + 1) → ℝ) (epsFloor : ℝ) {deltaScale : ℝ}
    (hdelta : 0 ≤ deltaScale) :
    0 ≤ normalizedFaceJump N m intFaces jumpNormSq epsFloor deltaScale :=
  by rw [normalizedFaceJump_def]; split_ifs
     · exact le_rfl
     · exact mul_nonneg (faceJumpPrefactor_pos hN m).le
         (div_nonneg (faceJumpUnscaledNorm_nonneg N intFaces jumpNormSq) hdelta)
theorem normalizedFaceJump_zero_jump {φ : Type*} (N m : ℕ) (intFaces : Finset φ)
    {epsFloor : ℝ} (heps : 0 ≤ epsFloor) (deltaScale : ℝ) :
    normalizedFaceJump N m intFaces (fun _ _ ↦ 0) epsFloor deltaScale = 0 := by
  rw [normalizedFaceJump_def, faceJumpUnscaledNorm_zero, ite_eq_left heps]

/-- Genuine scalar normalized face jump `\sigma_{m,d,K}^Z` on `CartesianDGMesh`. -/
noncomputable def nodalNormalizedFaceJumpScalar {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ) (epsMach sZ : ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  let fl := faceMagnitudeFloor epsMach sZ (patchAmplitude N patch (fun x ↦ |x|) Z)
  normalizedFaceJump N m dirFaces (faceUnitDerivJumpScalarSq M K N m Z) fl
    (patchScale N patch (fun x ↦ |x|) Z fl)
theorem nodalNormalizedFaceJumpScalar_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ) (epsMach sZ : ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    nodalNormalizedFaceJumpScalar M K N m dirFaces patch epsMach sZ Z =
      let fl := faceMagnitudeFloor epsMach sZ (patchAmplitude N patch (fun x ↦ |x|) Z)
      normalizedFaceJump N m dirFaces (faceUnitDerivJumpScalarSq M K N m Z) fl
        (patchScale N patch (fun x ↦ |x|) Z fl) := rfl

/-- Genuine Euclidean `3`-vector normalized face jump `\sigma_{m,d,K}^Z` on `CartesianDGMesh`. -/
noncomputable def nodalNormalizedFaceJumpVec3 {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ) (epsMach sZ : ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) : ℝ :=
  let normV : (Fin 3 → ℝ) → ℝ := fun v ↦ Real.sqrt (vecNormSq3 v)
  let fl := faceMagnitudeFloor epsMach sZ (patchAmplitude N patch normV Z)
  normalizedFaceJump N m dirFaces (faceUnitDerivJumpVec3Sq M K N m Z) fl
    (patchScale N patch normV Z fl)
theorem nodalNormalizedFaceJumpVec3_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ) (epsMach sZ : ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) :
    nodalNormalizedFaceJumpVec3 M K N m dirFaces patch epsMach sZ Z =
      let normV : (Fin 3 → ℝ) → ℝ := fun v ↦ Real.sqrt (vecNormSq3 v)
      let fl := faceMagnitudeFloor epsMach sZ (patchAmplitude N patch normV Z)
      normalizedFaceJump N m dirFaces (faceUnitDerivJumpVec3Sq M K N m Z) fl
        (patchScale N patch normV Z fl) := rfl

/-- Genuine Frobenius `3 × 3` matrix normalized face jump `\sigma_{m,d,K}^Z` on
`CartesianDGMesh`. -/
noncomputable def nodalNormalizedFaceJumpMat3 {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ) (epsMach sZ : ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let normM : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun A ↦ Real.sqrt (frobeniusNormSq A)
  let fl := faceMagnitudeFloor epsMach sZ (patchAmplitude N patch normM Z)
  normalizedFaceJump N m dirFaces (faceUnitDerivJumpMat3Sq M K N m Z) fl
    (patchScale N patch normM Z fl)
theorem nodalNormalizedFaceJumpMat3_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ) (epsMach sZ : ℝ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) :
    nodalNormalizedFaceJumpMat3 M K N m dirFaces patch epsMach sZ Z =
      let normM : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun A ↦ Real.sqrt (frobeniusNormSq A)
      let fl := faceMagnitudeFloor epsMach sZ (patchAmplitude N patch normM Z)
      normalizedFaceJump N m dirFaces (faceUnitDerivJumpMat3Sq M K N m Z) fl
        (patchScale N patch normM Z fl) := rfl

theorem nodalNormalizedFaceJumpScalar_nonneg {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    0 ≤ nodalNormalizedFaceJumpScalar M K N m dirFaces patch epsMach sZ Z :=
  normalizedFaceJump_nonneg hN m dirFaces _ _ (patchScale_pos N patch _ Z heps hs).le
theorem nodalNormalizedFaceJumpVec3_nonneg {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) :
    0 ≤ nodalNormalizedFaceJumpVec3 M K N m dirFaces patch epsMach sZ Z :=
  normalizedFaceJump_nonneg hN m dirFaces _ _ (patchScale_pos N patch _ Z heps hs).le
theorem nodalNormalizedFaceJumpMat3_nonneg {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ nodalNormalizedFaceJumpMat3 M K N m dirFaces patch epsMach sZ Z :=
  normalizedFaceJump_nonneg hN m dirFaces _ _ (patchScale_pos N patch _ Z heps hs).le

private theorem faceUnitDerivJumpScalar_eq_zero_of_const {κ : Type*} [DecidableEq κ]
    {M : CartesianDGMesh κ} {K : κ} (N m : ℕ) {dirFaces : Finset RectFace2D}
    (Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ) (z₀ : ℝ)
    (hself : ∀ i j, Z K i j = z₀) (hnbr : ∀ s ∈ dirFaces, ∀ i j, Z (M.flip (K, s)).1 i j = z₀)
    {s : RectFace2D} (hs : s ∈ dirFaces) (q : Fin (N + 1)) :
    faceUnitDerivJumpScalar M K N m Z s q = 0 := by
  have h1 : Z (M.flip (K, s)).1 = fun _ _ ↦ z₀ := funext fun i ↦ funext (hnbr s hs i)
  have h2 : Z K = fun _ _ ↦ z₀ := funext fun i ↦ funext (hself i)
  rw [faceUnitDerivJumpScalar_def, h1, h2, faceUnitDerivScalar_const, faceUnitDerivScalar_const,
    sub_self]

theorem nodalNormalizedFaceJumpScalar_const_eq_zero {κ : Type*} [DecidableEq κ]
    {M : CartesianDGMesh κ} {K : κ} (N m : ℕ) {dirFaces : Finset RectFace2D} (patch : Finset κ)
    {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    {Z : κ → Fin (N + 1) → Fin (N + 1) → ℝ} (z₀ : ℝ) (hself : ∀ i j, Z K i j = z₀)
    (hnbr : ∀ s ∈ dirFaces, ∀ i j, Z (M.flip (K, s)).1 i j = z₀) :
    nodalNormalizedFaceJumpScalar M K N m dirFaces patch epsMach sZ Z = 0 := by
  rw [nodalNormalizedFaceJumpScalar_def, normalizedFaceJump_def]
  have hsum : (∑ f ∈ dirFaces, ∑ q : Fin (N + 1),
      normGLLWeight N q * faceUnitDerivJumpScalarSq M K N m Z f q) = 0 :=
    Finset.sum_eq_zero fun s hs' ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [faceUnitDerivJumpScalarSq_def,
        faceUnitDerivJumpScalar_eq_zero_of_const N m Z z₀ hself hnbr hs' q]; norm_num
  rw [faceJumpUnscaledNorm_def, hsum, Real.sqrt_zero,
    ite_eq_left (faceMagnitudeFloor_pos epsMach sZ _ heps hs).le]

theorem nodalNormalizedFaceJumpVec3_const_eq_zero {κ : Type*} [DecidableEq κ]
    {M : CartesianDGMesh κ} {K : κ} (N m : ℕ) {dirFaces : Finset RectFace2D} (patch : Finset κ)
    {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    {Z : κ → Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)} (v₀ : Fin 3 → ℝ)
    (hself : ∀ i j, Z K i j = v₀) (hnbr : ∀ s ∈ dirFaces, ∀ i j, Z (M.flip (K, s)).1 i j = v₀) :
    nodalNormalizedFaceJumpVec3 M K N m dirFaces patch epsMach sZ Z = 0 := by
  rw [nodalNormalizedFaceJumpVec3_def, normalizedFaceJump_def]
  have hsum : (∑ f ∈ dirFaces, ∑ q : Fin (N + 1),
      normGLLWeight N q * faceUnitDerivJumpVec3Sq M K N m Z f q) = 0 :=
    Finset.sum_eq_zero fun s hs' ↦ Finset.sum_eq_zero fun q _ ↦ by
      have hv : faceUnitDerivJumpVec3 M K N m Z s q = 0 := funext fun c ↦
        faceUnitDerivJumpScalar_eq_zero_of_const N m (fun K' i j ↦ Z K' i j c) (v₀ c)
          (fun i j ↦ congrFun (hself i j) c)
          (fun s' hs'' i j ↦ congrFun (hnbr s' hs'' i j) c) hs' q
      rw [faceUnitDerivJumpVec3Sq_def, hv, vecNormSq3_zero, mul_zero]
  rw [faceJumpUnscaledNorm_def, hsum, Real.sqrt_zero,
    ite_eq_left (faceMagnitudeFloor_pos epsMach sZ _ heps hs).le]

theorem nodalNormalizedFaceJumpMat3_const_eq_zero {κ : Type*} [DecidableEq κ]
    {M : CartesianDGMesh κ} {K : κ} (N m : ℕ) {dirFaces : Finset RectFace2D} (patch : Finset κ)
    {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    {Z : κ → Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ} (M₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (hself : ∀ i j, Z K i j = M₀) (hnbr : ∀ s ∈ dirFaces, ∀ i j, Z (M.flip (K, s)).1 i j = M₀) :
    nodalNormalizedFaceJumpMat3 M K N m dirFaces patch epsMach sZ Z = 0 := by
  rw [nodalNormalizedFaceJumpMat3_def, normalizedFaceJump_def]
  have hsum : (∑ f ∈ dirFaces, ∑ q : Fin (N + 1),
      normGLLWeight N q * faceUnitDerivJumpMat3Sq M K N m Z f q) = 0 :=
    Finset.sum_eq_zero fun s hs' ↦ Finset.sum_eq_zero fun q _ ↦ by
      have hm : faceUnitDerivJumpMat3 M K N m Z s q = 0 := by
        ext a b; exact faceUnitDerivJumpScalar_eq_zero_of_const N m
          (fun K' i j ↦ Z K' i j a b) (M₀ a b)
          (fun i j ↦ congrFun (congrFun (hself i j) a) b)
          (fun s' hs'' i j ↦ congrFun (congrFun (hnbr s' hs'' i j) a) b) hs' q
      rw [faceUnitDerivJumpMat3Sq_def, hm, frobeniusNormSq_zero, mul_zero]
  rw [faceJumpUnscaledNorm_def, hsum, Real.sqrt_zero,
    ite_eq_left (faceMagnitudeFloor_pos epsMach sZ _ heps hs).le]

end MeshFaceJumps

/-! ### 3. Face-Jump Activations, Shell Weights, and Degree-Dependent `CartesianDGMesh` Indicator -/

section FaceJumpChannels

/-- Maximum over `\mathcal{Z}_F = \{m, \mathcal{E}, \det A, \mathrm{dev}(A^T A), J\}`, omitting
`J` when `activeJ = false`. -/
def combineFaceGroups (activeJ : Bool) (gM gE gDet gDev gJ : ℝ) : ℝ :=
  if activeJ then max (max (max (max gM gE) gDet) gDev) gJ else max (max (max gM gE) gDet) gDev
theorem combineFaceGroups_def (activeJ : Bool) (gM gE gDet gDev gJ : ℝ) :
    combineFaceGroups activeJ gM gE gDet gDev gJ =
      if activeJ then max (max (max (max gM gE) gDet) gDev) gJ
      else max (max (max gM gE) gDet) gDev := rfl
@[simp] theorem combineFaceGroups_zero (activeJ : Bool) :
    combineFaceGroups activeJ 0 0 0 0 0 = 0 := by cases activeJ <;> simp [combineFaceGroups_def]
theorem combineFaceGroups_mem_Icc (activeJ : Bool) {gM gE gDet gDev gJ : ℝ}
    (hM : gM ∈ Set.Icc (0 : ℝ) 1) (hE : gE ∈ Set.Icc (0 : ℝ) 1) (hDet : gDet ∈ Set.Icc (0 : ℝ) 1)
    (hDev : gDev ∈ Set.Icc (0 : ℝ) 1) (hJ : gJ ∈ Set.Icc (0 : ℝ) 1) :
    combineFaceGroups activeJ gM gE gDet gDev gJ ∈ Set.Icc (0 : ℝ) 1 := by
  cases activeJ <;> simp only [combineFaceGroups_def, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hM.1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
      max_le (max_le (max_le hM.2 hE.2) hDet.2) hDev.2⟩
  · exact ⟨hM.1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))),
      max_le (max_le (max_le (max_le hM.2 hE.2) hDet.2) hDev.2) hJ.2⟩
theorem combineFaceGroups_mono (activeJ : Bool) {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (he : e₁ ≤ e₂) :
    combineFaceGroups activeJ a₁ b₁ c₁ d₁ e₁ ≤ combineFaceGroups activeJ a₂ b₂ c₂ d₂ e₂ := by
  cases activeJ <;> simp only [combineFaceGroups_def, Bool.false_eq_true, ↓reduceIte]
  · exact max_le_max (max_le_max (max_le_max ha hb) hc) hd
  · exact max_le_max (max_le_max (max_le_max (max_le_max ha hb) hc) hd) he
private theorem combineFaceGroups_nonneg (activeJ : Bool) {gM gE gDet gDev gJ : ℝ} (hM : 0 ≤ gM) :
    0 ≤ combineFaceGroups activeJ gM gE gDet gDev gJ := by
  cases activeJ <;> simp only [combineFaceGroups_def, Bool.false_eq_true, ↓reduceIte]
  · exact hM.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hM.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _))))

/-- Zero-order face-jump sensor `I_{0,K}`. -/
def faceZeroSensor (activeJ : Bool) (σxM σxE σxDet σxDev σxJ σyM σyE σyDet σyDev σyJ : ℝ) : ℝ :=
  combineFaceGroups activeJ σxM σxE σxDet σxDev σxJ +
    combineFaceGroups activeJ σyM σyE σyDet σyDev σyJ
theorem faceZeroSensor_def (activeJ : Bool)
    (σxM σxE σxDet σxDev σxJ σyM σyE σyDet σyDev σyJ : ℝ) :
    faceZeroSensor activeJ σxM σxE σxDet σxDev σxJ σyM σyE σyDet σyDev σyJ =
      combineFaceGroups activeJ σxM σxE σxDet σxDev σxJ +
        combineFaceGroups activeJ σyM σyE σyDet σyDev σyJ := rfl

/-- Zero-order face activation `\alpha_{0,K} = \Lambda_{\mathrm{clip}}(I_{0,K} / C_{\mathrm{OE}})`.
-/
noncomputable def faceZeroAlpha (i0K cOE : ℝ) : ℝ := clippedLogistic (i0K / cOE)
theorem faceZeroAlpha_def (i0K cOE : ℝ) : faceZeroAlpha i0K cOE = clippedLogistic (i0K / cOE) := rfl
theorem faceZeroAlpha_mem_Icc (i0K cOE : ℝ) : faceZeroAlpha i0K cOE ∈ Set.Icc (0 : ℝ) 1 :=
  clippedLogistic_mem_Icc _
@[simp] theorem faceZeroAlpha_zero (cOE : ℝ) : faceZeroAlpha 0 cOE = 0 := by
  simp [faceZeroAlpha_def]

/-- Highest tensor-shell modal energy `\sum_{\max(r, s) = N} e_{rs}^Z`. -/
noncomputable def highShellEnergy (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  ∑ rs ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
    (fun rs ↦ max rs.1.1 rs.2.1 = N), e rs.1 rs.2
theorem highShellEnergy_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) : highShellEnergy N e =
    ∑ rs ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
      (fun rs ↦ max rs.1.1 rs.2.1 = N), e rs.1 rs.2 := rfl

/-- Total nonconstant modal energy `\sum_{(r, s) \ne (0, 0)} e_{rs}^Z`. -/
noncomputable def nonconstModalEnergy (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  ∑ rs ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter (fun rs ↦ rs ≠ (0, 0)),
    e rs.1 rs.2
theorem nonconstModalEnergy_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) :
    nonconstModalEnergy N e = ∑ rs ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
      (fun rs ↦ rs ≠ (0, 0)), e rs.1 rs.2 := rfl

/-- Highest-shell modal fraction `\vartheta_{N,K}^Z`. -/
noncomputable def highShellWeight (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ)
    (epsModFloor : ℝ) : ℝ :=
  if epsModFloor < nonconstModalEnergy N e then highShellEnergy N e / nonconstModalEnergy N e else 0
theorem highShellWeight_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsModFloor : ℝ) :
    highShellWeight N e epsModFloor = if epsModFloor < nonconstModalEnergy N e then
      highShellEnergy N e / nonconstModalEnergy N e else 0 := rfl
theorem highShellWeight_mem_Icc {N : ℕ} (hN : 1 ≤ N) {e : Fin (N + 1) → Fin (N + 1) → ℝ}
    (he : ∀ r s, 0 ≤ e r s) (epsModFloor : ℝ) :
    highShellWeight N e epsModFloor ∈ Set.Icc (0 : ℝ) 1 := by
  rw [highShellWeight_def]; split_ifs with hgt
  · have hnum0 : 0 ≤ highShellEnergy N e := Finset.sum_nonneg fun rs _ ↦ he rs.1 rs.2
    have hden0 : 0 ≤ nonconstModalEnergy N e := Finset.sum_nonneg fun rs _ ↦ he rs.1 rs.2
    have hle : highShellEnergy N e ≤ nonconstModalEnergy N e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun rs _ _ ↦ he rs.1 rs.2
      intro rs hrs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
      intro h00; rw [h00] at hrs; simp only [Fin.val_zero, max_self] at hrs; omega
    rcases eq_or_lt_of_le hden0 with hzero | hpos
    · rw [← hzero, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg hnum0 hpos.le, (div_le_one hpos).mpr hle⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Single-group high-derivative face term. -/
noncomputable def faceHighGroupTerm (vartheta sigma cOE : ℝ) : ℝ :=
  vartheta * clippedLogistic (sigma / cOE)
theorem faceHighGroupTerm_def (vartheta sigma cOE : ℝ) :
    faceHighGroupTerm vartheta sigma cOE = vartheta * clippedLogistic (sigma / cOE) := rfl
theorem faceHighGroupTerm_mem_Icc {vartheta : ℝ} (hv : vartheta ∈ Set.Icc (0 : ℝ) 1)
    (sigma cOE : ℝ) : faceHighGroupTerm vartheta sigma cOE ∈ Set.Icc (0 : ℝ) 1 := by
  rw [faceHighGroupTerm_def]; have hc := clippedLogistic_mem_Icc (sigma / cOE)
  exact ⟨mul_nonneg hv.1 hc.1, by nlinarith [hv.1, hv.2, hc.1, hc.2]⟩

/-- Directional high-derivative face activation `\alpha_{N,d,K}`. -/
def faceHighDirAlpha (activeJ : Bool) (tM tE tDet tDev tJ : ℝ) : ℝ :=
  combineFaceGroups activeJ tM tE tDet tDev tJ
theorem faceHighDirAlpha_def (activeJ : Bool) (tM tE tDet tDev tJ : ℝ) :
    faceHighDirAlpha activeJ tM tE tDet tDev tJ = combineFaceGroups activeJ tM tE tDet tDev tJ :=
  rfl

/-- High-derivative face activation `\alpha_{N,K} = 1 - (1 - \alpha_{N,x,K})(1 - \alpha_{N,y,K})`.
-/
def faceHighAlpha (αNx αNy : ℝ) : ℝ := 1 - (1 - αNx) * (1 - αNy)
theorem faceHighAlpha_def (αNx αNy : ℝ) : faceHighAlpha αNx αNy = 1 - (1 - αNx) * (1 - αNy) := rfl

/-- Combined face-jump indicator `\alpha_{F,K} = 1 - (1 - \alpha_{0,K})(1 - \alpha_{N,K})`. -/
def faceUnionAlpha (α0 αN : ℝ) : ℝ := 1 - (1 - α0) * (1 - αN)
theorem faceUnionAlpha_def (α0 αN : ℝ) : faceUnionAlpha α0 αN = 1 - (1 - α0) * (1 - αN) := rfl

/-- Probabilistic union `a \oplus b = 1 - (1 - a)(1 - b)` combining indicator channels. -/
def probUnion (a b : ℝ) : ℝ := 1 - (1 - a) * (1 - b)
theorem probUnion_def (a b : ℝ) : probUnion a b = 1 - (1 - a) * (1 - b) := rfl
theorem probUnion_comm (a b : ℝ) : probUnion a b = probUnion b a := by
  simp only [probUnion_def]; ring
theorem probUnion_assoc (a b c : ℝ) : probUnion (probUnion a b) c = probUnion a (probUnion b c) :=
  by simp only [probUnion_def]; ring
@[simp] theorem probUnion_zero_left (b : ℝ) : probUnion 0 b = b := by rw [probUnion_def]; ring
@[simp] theorem probUnion_zero_right (a : ℝ) : probUnion a 0 = a := by rw [probUnion_def]; ring
@[simp] theorem probUnion_one_left (b : ℝ) : probUnion 1 b = 1 := by rw [probUnion_def]; ring
@[simp] theorem probUnion_one_right (a : ℝ) : probUnion a 1 = 1 := by rw [probUnion_def]; ring
theorem probUnion_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    probUnion a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [probUnion_def]
  exact ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2], by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩
theorem max_le_probUnion {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    max a b ≤ probUnion a b := by
  rw [probUnion_def]; exact max_le (by nlinarith [ha.2, hb.1]) (by nlinarith [ha.1, hb.2])
theorem probUnion_mono {a₁ a₂ b₁ b₂ : ℝ} (ha1 : a₁ ∈ Set.Icc (0 : ℝ) 1)
    (hb2 : b₂ ∈ Set.Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    probUnion a₁ b₁ ≤ probUnion a₂ b₂ := by
  rw [probUnion_def, probUnion_def]; nlinarith [ha1.2, hb2.2]
theorem faceHighAlpha_eq_probUnion (αNx αNy : ℝ) : faceHighAlpha αNx αNy = probUnion αNx αNy := rfl
theorem faceUnionAlpha_eq_probUnion (α0 αN : ℝ) : faceUnionAlpha α0 αN = probUnion α0 αN := rfl
theorem faceHighAlpha_mem_Icc {αNx αNy : ℝ} (hx : αNx ∈ Set.Icc (0 : ℝ) 1)
    (hy : αNy ∈ Set.Icc (0 : ℝ) 1) : faceHighAlpha αNx αNy ∈ Set.Icc (0 : ℝ) 1 :=
  probUnion_mem_Icc hx hy
theorem faceUnionAlpha_mem_Icc {α0 αN : ℝ} (h0 : α0 ∈ Set.Icc (0 : ℝ) 1)
    (hN : αN ∈ Set.Icc (0 : ℝ) 1) : faceUnionAlpha α0 αN ∈ Set.Icc (0 : ℝ) 1 :=
  probUnion_mem_Icc h0 hN

/-- Implemented polynomial-degree-dependent subcell blending indicator `\alpha_K`. -/
def degreeDependentIndicator (N : ℕ) (α0 αN αMTop αMFull : ℝ) : ℝ :=
  if N = 1 then α0 else if N = 2 then 1 - (1 - α0) * (1 - αN) * (1 - αMTop)
  else 1 - (1 - α0) * (1 - αN) * (1 - αMFull)
theorem degreeDependentIndicator_def (N : ℕ) (α0 αN αMTop αMFull : ℝ) :
    degreeDependentIndicator N α0 αN αMTop αMFull =
      if N = 1 then α0 else if N = 2 then 1 - (1 - α0) * (1 - αN) * (1 - αMTop)
      else 1 - (1 - α0) * (1 - αN) * (1 - αMFull) := rfl
@[simp] theorem degreeDependentIndicator_one (α0 αN αMTop αMFull : ℝ) :
    degreeDependentIndicator 1 α0 αN αMTop αMFull = α0 := rfl
@[simp] theorem degreeDependentIndicator_two (α0 αN αMTop αMFull : ℝ) :
    degreeDependentIndicator 2 α0 αN αMTop αMFull = 1 - (1 - α0) * (1 - αN) * (1 - αMTop) := rfl
theorem degreeDependentIndicator_of_three_le {N : ℕ} (hN : 3 ≤ N) (α0 αN αMTop αMFull : ℝ) :
    degreeDependentIndicator N α0 αN αMTop αMFull = 1 - (1 - α0) * (1 - αN) * (1 - αMFull) := by
  rw [degreeDependentIndicator_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For `N ≥ 3`, `degreeDependentIndicator` coincides with the boxed face–modal union
`1 - (1 - \alpha_{F,K})(1 - \alpha_{M,K})`. -/
theorem degreeDependentIndicator_eq_face_modal_union {N : ℕ} (hN : 3 ≤ N)
    (α0 αN αMTop αMFull : ℝ) : degreeDependentIndicator N α0 αN αMTop αMFull =
      probUnion (faceUnionAlpha α0 αN) αMFull := by
  rw [degreeDependentIndicator_of_three_le hN, probUnion_def, faceUnionAlpha_def]; ring

private theorem one_sub_three_eq_probUnion (a b c : ℝ) :
    1 - (1 - a) * (1 - b) * (1 - c) = probUnion (probUnion a b) c := by
  simp only [probUnion_def]; ring

theorem degreeDependentIndicator_mem_Icc (N : ℕ) {α0 αN αMTop αMFull : ℝ}
    (h0 : α0 ∈ Set.Icc (0 : ℝ) 1) (hN : αN ∈ Set.Icc (0 : ℝ) 1)
    (hTop : αMTop ∈ Set.Icc (0 : ℝ) 1) (hFull : αMFull ∈ Set.Icc (0 : ℝ) 1) :
    degreeDependentIndicator N α0 αN αMTop αMFull ∈ Set.Icc (0 : ℝ) 1 := by
  rw [degreeDependentIndicator_def]; split_ifs
  · exact h0
  · rw [one_sub_three_eq_probUnion]; exact probUnion_mem_Icc (probUnion_mem_Icc h0 hN) hTop
  · rw [one_sub_three_eq_probUnion]; exact probUnion_mem_Icc (probUnion_mem_Icc h0 hN) hFull
@[simp] theorem degreeDependentIndicator_zero (N : ℕ) :
    degreeDependentIndicator N 0 0 0 0 = 0 := by
  rw [degreeDependentIndicator_def]; split_ifs <;> ring

theorem degreeDependentIndicator_mono (N : ℕ) {α0₁ α0₂ αN₁ αN₂ αMT₁ αMT₂ αMF₁ αMF₂ : ℝ}
    (h0₁ : α0₁ ∈ Set.Icc (0 : ℝ) 1) (hN₁ : αN₁ ∈ Set.Icc (0 : ℝ) 1)
    (hN₂ : αN₂ ∈ Set.Icc (0 : ℝ) 1) (hMT₂ : αMT₂ ∈ Set.Icc (0 : ℝ) 1)
    (hMF₂ : αMF₂ ∈ Set.Icc (0 : ℝ) 1)
    (h0 : α0₁ ≤ α0₂) (hN : αN₁ ≤ αN₂) (hMT : αMT₁ ≤ αMT₂) (hMF : αMF₁ ≤ αMF₂) :
    degreeDependentIndicator N α0₁ αN₁ αMT₁ αMF₁ ≤
      degreeDependentIndicator N α0₂ αN₂ αMT₂ αMF₂ := by
  rw [degreeDependentIndicator_def, degreeDependentIndicator_def]; split_ifs
  · exact h0
  · simp only [one_sub_three_eq_probUnion]
    exact probUnion_mono (probUnion_mem_Icc h0₁ hN₁) hMT₂ (probUnion_mono h0₁ hN₂ h0 hN) hMT
  · simp only [one_sub_three_eq_probUnion]
    exact probUnion_mono (probUnion_mem_Icc h0₁ hN₁) hMF₂ (probUnion_mono h0₁ hN₂ h0 hN) hMF

/-- Increasing `C_{\mathrm{OE}} > 0` monotonically reduces or preserves `faceZeroAlpha`. -/
theorem faceZeroAlpha_antitone_cOE {i0K cOE₁ cOE₂ : ℝ} (hi : 0 ≤ i0K)
    (hc₁ : 0 < cOE₁) (hle : cOE₁ ≤ cOE₂) : faceZeroAlpha i0K cOE₂ ≤ faceZeroAlpha i0K cOE₁ :=
  monotone_clippedLogistic (div_le_div_of_nonneg_left hi hc₁ hle)

/-- Increasing `C_{\mathrm{OE}} > 0` monotonically reduces or preserves `faceHighGroupTerm`. -/
theorem faceHighGroupTerm_antitone_cOE {vartheta sigma cOE₁ cOE₂ : ℝ}
    (hv : 0 ≤ vartheta) (hs : 0 ≤ sigma) (hc₁ : 0 < cOE₁) (hle : cOE₁ ≤ cOE₂) :
    faceHighGroupTerm vartheta sigma cOE₂ ≤ faceHighGroupTerm vartheta sigma cOE₁ :=
  mul_le_mul_of_nonneg_left (monotone_clippedLogistic (div_le_div_of_nonneg_left hs hc₁ hle)) hv

/-- Increasing `C_{\mathrm{OE}} > 0` monotonically reduces or preserves `degreeDependentIndicator`.
-/
theorem degreeDependentIndicator_antitone_cOE (N : ℕ) (activeJ : Bool)
    {i0K ϑM ϑE ϑDet ϑDev ϑJ σxM σxE σxDet σxDev σxJ σyM σyE σyDet σyDev σyJ
      αMTop αMFull cOE₁ cOE₂ : ℝ}
    (hi0 : 0 ≤ i0K) (hϑM : ϑM ∈ Set.Icc (0 : ℝ) 1) (hϑE : ϑE ∈ Set.Icc (0 : ℝ) 1)
    (hϑDet : ϑDet ∈ Set.Icc (0 : ℝ) 1) (hϑDev : ϑDev ∈ Set.Icc (0 : ℝ) 1)
    (hϑJ : ϑJ ∈ Set.Icc (0 : ℝ) 1)
    (hxM : 0 ≤ σxM) (hxE : 0 ≤ σxE) (hxDet : 0 ≤ σxDet) (hxDev : 0 ≤ σxDev) (hxJ : 0 ≤ σxJ)
    (hyM : 0 ≤ σyM) (hyE : 0 ≤ σyE) (hyDet : 0 ≤ σyDet) (hyDev : 0 ≤ σyDev) (hyJ : 0 ≤ σyJ)
    (hTop : αMTop ∈ Set.Icc (0 : ℝ) 1) (hFull : αMFull ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : 0 < cOE₁) (hle : cOE₁ ≤ cOE₂) :
    let αNx (c : ℝ) := faceHighDirAlpha activeJ (faceHighGroupTerm ϑM σxM c)
      (faceHighGroupTerm ϑE σxE c) (faceHighGroupTerm ϑDet σxDet c)
      (faceHighGroupTerm ϑDev σxDev c) (faceHighGroupTerm ϑJ σxJ c)
    let αNy (c : ℝ) := faceHighDirAlpha activeJ (faceHighGroupTerm ϑM σyM c)
      (faceHighGroupTerm ϑE σyE c) (faceHighGroupTerm ϑDet σyDet c)
      (faceHighGroupTerm ϑDev σyDev c) (faceHighGroupTerm ϑJ σyJ c)
    degreeDependentIndicator N (faceZeroAlpha i0K cOE₂) (faceHighAlpha (αNx cOE₂) (αNy cOE₂))
        αMTop αMFull ≤
      degreeDependentIndicator N (faceZeroAlpha i0K cOE₁) (faceHighAlpha (αNx cOE₁) (αNy cOE₁))
        αMTop αMFull := by
  intro αNx αNy
  have hIcc : ∀ {sM sE sDet sDev sJ c : ℝ}, faceHighDirAlpha activeJ (faceHighGroupTerm ϑM sM c)
      (faceHighGroupTerm ϑE sE c) (faceHighGroupTerm ϑDet sDet c)
      (faceHighGroupTerm ϑDev sDev c) (faceHighGroupTerm ϑJ sJ c) ∈ Set.Icc (0 : ℝ) 1 :=
    fun {_ _ _ _ _ c} ↦ combineFaceGroups_mem_Icc activeJ (faceHighGroupTerm_mem_Icc hϑM _ c)
      (faceHighGroupTerm_mem_Icc hϑE _ c) (faceHighGroupTerm_mem_Icc hϑDet _ c)
      (faceHighGroupTerm_mem_Icc hϑDev _ c) (faceHighGroupTerm_mem_Icc hϑJ _ c)
  have hNxLe : αNx cOE₂ ≤ αNx cOE₁ := combineFaceGroups_mono activeJ
    (faceHighGroupTerm_antitone_cOE hϑM.1 hxM hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑE.1 hxE hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑDet.1 hxDet hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑDev.1 hxDev hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑJ.1 hxJ hc₁ hle)
  have hNyLe : αNy cOE₂ ≤ αNy cOE₁ := combineFaceGroups_mono activeJ
    (faceHighGroupTerm_antitone_cOE hϑM.1 hyM hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑE.1 hyE hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑDet.1 hyDet hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑDev.1 hyDev hc₁ hle)
    (faceHighGroupTerm_antitone_cOE hϑJ.1 hyJ hc₁ hle)
  exact degreeDependentIndicator_mono N (faceZeroAlpha_mem_Icc i0K cOE₂)
    (faceHighAlpha_mem_Icc hIcc hIcc) (faceHighAlpha_mem_Icc hIcc hIcc) hTop hFull
    (faceZeroAlpha_antitone_cOE hi0 hc₁ hle) (probUnion_mono hIcc hIcc hNxLe hNyLe) le_rfl le_rfl

/-- Directional zero-order face-jump sensor over `dirFaces` and neighbor `patch`. -/
noncomputable def meshDirFaceZeroSensor {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    (epsMach sZ : ℝ) (U : κ → NodalField N) : ℝ :=
  combineFaceGroups activeJ
    (nodalNormalizedFaceJumpVec3 M K N 0 dirFaces patch epsMach sZ fun K' i j ↦ (U K' i j).Y.m)
    (nodalNormalizedFaceJumpScalar M K N 0 dirFaces patch epsMach sZ
      fun K' i j ↦ (U K' i j).Y.totalEnergy)
    (nodalNormalizedFaceJumpScalar M K N 0 dirFaces patch epsMach sZ
      fun K' i j ↦ recoveredDet (U K' i j))
    (nodalNormalizedFaceJumpMat3 M K N 0 dirFaces patch epsMach sZ
      fun K' i j ↦ deviatoricDistortionSensor (U K' i j))
    (nodalNormalizedFaceJumpVec3 M K N 0 dirFaces patch epsMach sZ fun K' i j ↦ (U K' i j).J)
theorem meshDirFaceZeroSensor_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    (epsMach sZ : ℝ) (U : κ → NodalField N) :
    meshDirFaceZeroSensor M K N activeJ dirFaces patch epsMach sZ U = combineFaceGroups activeJ
      (nodalNormalizedFaceJumpVec3 M K N 0 dirFaces patch epsMach sZ fun K' i j ↦ (U K' i j).Y.m)
      (nodalNormalizedFaceJumpScalar M K N 0 dirFaces patch epsMach sZ
        fun K' i j ↦ (U K' i j).Y.totalEnergy)
      (nodalNormalizedFaceJumpScalar M K N 0 dirFaces patch epsMach sZ
        fun K' i j ↦ recoveredDet (U K' i j))
      (nodalNormalizedFaceJumpMat3 M K N 0 dirFaces patch epsMach sZ
        fun K' i j ↦ deviatoricDistortionSensor (U K' i j))
      (nodalNormalizedFaceJumpVec3 M K N 0 dirFaces patch epsMach sZ
        fun K' i j ↦ (U K' i j).J) := rfl

/-- Directional highest-derivative face-jump activation `\alpha_{N,d,K}` on `CartesianDGMesh`. -/
noncomputable def meshDirFaceHighAlpha {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    (epsMach sZ cOE : ℝ) (U : κ → NodalField N) : ℝ :=
  let UK := U K
  let wM := highShellWeight N (nodalVec3ModalEnergy N fun i j ↦ (UK i j).Y.m)
    (nodalVec3ModalFloor N epsMach sZ fun i j ↦ (UK i j).Y.m)
  let wE := highShellWeight N (nodalScalarModalEnergy N fun i j ↦ (UK i j).Y.totalEnergy)
    (nodalScalarModalFloor N epsMach sZ fun i j ↦ (UK i j).Y.totalEnergy)
  let wDet := highShellWeight N (nodalScalarModalEnergy N fun i j ↦ recoveredDet (UK i j))
    (nodalScalarModalFloor N epsMach sZ fun i j ↦ recoveredDet (UK i j))
  let wDev := highShellWeight N
    (nodalMat3ModalEnergy N fun i j ↦ deviatoricDistortionSensor (UK i j))
    (nodalMat3ModalFloor N epsMach sZ fun i j ↦ deviatoricDistortionSensor (UK i j))
  let wJ := highShellWeight N (nodalVec3ModalEnergy N fun i j ↦ (UK i j).J)
    (nodalVec3ModalFloor N epsMach sZ fun i j ↦ (UK i j).J)
  faceHighDirAlpha activeJ
    (faceHighGroupTerm wM (nodalNormalizedFaceJumpVec3 M K N N dirFaces patch epsMach sZ
      fun K' i j ↦ (U K' i j).Y.m) cOE)
    (faceHighGroupTerm wE (nodalNormalizedFaceJumpScalar M K N N dirFaces patch epsMach sZ
      fun K' i j ↦ (U K' i j).Y.totalEnergy) cOE)
    (faceHighGroupTerm wDet (nodalNormalizedFaceJumpScalar M K N N dirFaces patch epsMach sZ
      fun K' i j ↦ recoveredDet (U K' i j)) cOE)
    (faceHighGroupTerm wDev (nodalNormalizedFaceJumpMat3 M K N N dirFaces patch epsMach sZ
      fun K' i j ↦ deviatoricDistortionSensor (U K' i j)) cOE)
    (faceHighGroupTerm wJ (nodalNormalizedFaceJumpVec3 M K N N dirFaces patch epsMach sZ
      fun K' i j ↦ (U K' i j).J) cOE)
theorem meshDirFaceHighAlpha_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (dirFaces : Finset RectFace2D) (patch : Finset κ)
    (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshDirFaceHighAlpha M K N activeJ dirFaces patch epsMach sZ cOE U =
      let UK := U K
      let wM := highShellWeight N (nodalVec3ModalEnergy N fun i j ↦ (UK i j).Y.m)
        (nodalVec3ModalFloor N epsMach sZ fun i j ↦ (UK i j).Y.m)
      let wE := highShellWeight N (nodalScalarModalEnergy N fun i j ↦ (UK i j).Y.totalEnergy)
        (nodalScalarModalFloor N epsMach sZ fun i j ↦ (UK i j).Y.totalEnergy)
      let wDet := highShellWeight N (nodalScalarModalEnergy N fun i j ↦ recoveredDet (UK i j))
        (nodalScalarModalFloor N epsMach sZ fun i j ↦ recoveredDet (UK i j))
      let wDev := highShellWeight N
        (nodalMat3ModalEnergy N fun i j ↦ deviatoricDistortionSensor (UK i j))
        (nodalMat3ModalFloor N epsMach sZ fun i j ↦ deviatoricDistortionSensor (UK i j))
      let wJ := highShellWeight N (nodalVec3ModalEnergy N fun i j ↦ (UK i j).J)
        (nodalVec3ModalFloor N epsMach sZ fun i j ↦ (UK i j).J)
      faceHighDirAlpha activeJ
        (faceHighGroupTerm wM (nodalNormalizedFaceJumpVec3 M K N N dirFaces patch epsMach sZ
          fun K' i j ↦ (U K' i j).Y.m) cOE)
        (faceHighGroupTerm wE (nodalNormalizedFaceJumpScalar M K N N dirFaces patch epsMach sZ
          fun K' i j ↦ (U K' i j).Y.totalEnergy) cOE)
        (faceHighGroupTerm wDet (nodalNormalizedFaceJumpScalar M K N N dirFaces patch epsMach sZ
          fun K' i j ↦ recoveredDet (U K' i j)) cOE)
        (faceHighGroupTerm wDev (nodalNormalizedFaceJumpMat3 M K N N dirFaces patch epsMach sZ
          fun K' i j ↦ deviatoricDistortionSensor (U K' i j)) cOE)
        (faceHighGroupTerm wJ (nodalNormalizedFaceJumpVec3 M K N N dirFaces patch epsMach sZ
          fun K' i j ↦ (U K' i j).J) cOE) := rfl

/-- End-to-end zero-order face-jump activation `\alpha_{0,K}` on element `K` of `CartesianDGMesh`
over the face-sensor groups `\{m, \mathcal{E}, \det A, \mathrm{dev}(A^T A), J\}`. -/
noncomputable def meshElementFaceZeroAlpha {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) : ℝ :=
  faceZeroAlpha
    (meshDirFaceZeroSensor M K N activeJ (intFacesDirX M K) (patchDirX M K) epsMach sZ U +
      meshDirFaceZeroSensor M K N activeJ (intFacesDirY M K) (patchDirY M K) epsMach sZ U) cOE
theorem meshElementFaceZeroAlpha_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshElementFaceZeroAlpha M K N activeJ epsMach sZ cOE U = faceZeroAlpha
      (meshDirFaceZeroSensor M K N activeJ (intFacesDirX M K) (patchDirX M K) epsMach sZ U +
        meshDirFaceZeroSensor M K N activeJ (intFacesDirY M K) (patchDirY M K) epsMach sZ U) cOE :=
  rfl

/-- End-to-end highest-derivative face-jump activation `\alpha_{N,K}` on element `K` of
`CartesianDGMesh`. -/
noncomputable def meshElementFaceHighAlpha {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) : ℝ :=
  faceHighAlpha
    (meshDirFaceHighAlpha M K N activeJ (intFacesDirX M K) (patchDirX M K) epsMach sZ cOE U)
    (meshDirFaceHighAlpha M K N activeJ (intFacesDirY M K) (patchDirY M K) epsMach sZ cOE U)
theorem meshElementFaceHighAlpha_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshElementFaceHighAlpha M K N activeJ epsMach sZ cOE U = faceHighAlpha
      (meshDirFaceHighAlpha M K N activeJ (intFacesDirX M K) (patchDirX M K) epsMach sZ cOE U)
      (meshDirFaceHighAlpha M K N activeJ (intFacesDirY M K) (patchDirY M K) epsMach sZ cOE U) :=
  rfl

/-- End-to-end polynomial-degree-dependent elementwise blending indicator `\alpha_K` on
`CartesianDGMesh`. -/
noncomputable def meshElementIndicator {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ)
    (U : κ → NodalField N) : ℝ :=
  degreeDependentIndicator N (meshElementFaceZeroAlpha M K N activeJ epsMach sZ cOE U)
    (meshElementFaceHighAlpha M K N activeJ epsMach sZ cOE U)
    (elementNodalModalAlphaTop C N activeJ epsMach sZ (U K))
    (elementNodalModalAlphaFull C N activeJ epsMach sZ (U K))
theorem meshElementIndicator_def {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ)
    (U : κ → NodalField N) :
    meshElementIndicator C M K N activeJ epsMach sZ cOE U = degreeDependentIndicator N
      (meshElementFaceZeroAlpha M K N activeJ epsMach sZ cOE U)
      (meshElementFaceHighAlpha M K N activeJ epsMach sZ cOE U)
      (elementNodalModalAlphaTop C N activeJ epsMach sZ (U K))
      (elementNodalModalAlphaFull C N activeJ epsMach sZ (U K)) := rfl

theorem meshElementFaceZeroAlpha_mem_Icc {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) (N : ℕ) (activeJ : Bool) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshElementFaceZeroAlpha M K N activeJ epsMach sZ cOE U ∈ Set.Icc (0 : ℝ) 1 :=
  faceZeroAlpha_mem_Icc _ cOE

private theorem meshDirFaceHighAlpha_mem_Icc {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool) (dirFaces : Finset RectFace2D)
    (patch : Finset κ) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshDirFaceHighAlpha M K N activeJ dirFaces patch epsMach sZ cOE U ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meshDirFaceHighAlpha_def, faceHighDirAlpha_def]
  exact combineFaceGroups_mem_Icc activeJ
    (faceHighGroupTerm_mem_Icc (highShellWeight_mem_Icc hN
      (fun r s ↦ nodalVec3ModalEnergy_nonneg N _ r s) _) _ cOE)
    (faceHighGroupTerm_mem_Icc (highShellWeight_mem_Icc hN
      (fun r s ↦ nodalScalarModalEnergy_nonneg N _ r s) _) _ cOE)
    (faceHighGroupTerm_mem_Icc (highShellWeight_mem_Icc hN
      (fun r s ↦ nodalScalarModalEnergy_nonneg N _ r s) _) _ cOE)
    (faceHighGroupTerm_mem_Icc (highShellWeight_mem_Icc hN
      (fun r s ↦ nodalMat3ModalEnergy_nonneg N _ r s) _) _ cOE)
    (faceHighGroupTerm_mem_Icc (highShellWeight_mem_Icc hN
      (fun r s ↦ nodalVec3ModalEnergy_nonneg N _ r s) _) _ cOE)

theorem meshElementFaceHighAlpha_mem_Icc {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (K : κ) {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool) (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshElementFaceHighAlpha M K N activeJ epsMach sZ cOE U ∈ Set.Icc (0 : ℝ) 1 :=
  faceHighAlpha_mem_Icc (meshDirFaceHighAlpha_mem_Icc M K hN activeJ _ _ epsMach sZ cOE U)
    (meshDirFaceHighAlpha_mem_Icc M K hN activeJ _ _ epsMach sZ cOE U)

theorem meshElementIndicator_mem_Icc {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (K : κ) {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool)
    (epsMach sZ cOE : ℝ) (U : κ → NodalField N) :
    meshElementIndicator C M K N activeJ epsMach sZ cOE U ∈ Set.Icc (0 : ℝ) 1 :=
  degreeDependentIndicator_mem_Icc N
    (meshElementFaceZeroAlpha_mem_Icc M K N activeJ epsMach sZ cOE U)
    (meshElementFaceHighAlpha_mem_Icc M K hN activeJ epsMach sZ cOE U)
    (elementNodalModalAlphaTop_mem_Icc C N activeJ epsMach sZ (U K))
    (elementNodalModalAlphaFull_mem_Icc C N activeJ epsMach sZ (U K))

/-- End-to-end parameter monotonicity (`C_{\mathrm{OE}} > 0`) on `meshElementIndicator`. -/
theorem meshElementIndicator_antitone_cOE {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (K : κ) {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool)
    {epsMach sZ cOE₁ cOE₂ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) (hc₁ : 0 < cOE₁)
    (hle : cOE₁ ≤ cOE₂) (U : κ → NodalField N) :
    meshElementIndicator C M K N activeJ epsMach sZ cOE₂ U ≤
      meshElementIndicator C M K N activeJ epsMach sZ cOE₁ U := by
  have hi0 : 0 ≤ meshDirFaceZeroSensor M K N activeJ (intFacesDirX M K) (patchDirX M K) epsMach sZ U
      + meshDirFaceZeroSensor M K N activeJ (intFacesDirY M K) (patchDirY M K) epsMach sZ U := by
    rw [meshDirFaceZeroSensor_def, meshDirFaceZeroSensor_def]
    exact add_nonneg
      (combineFaceGroups_nonneg activeJ (nodalNormalizedFaceJumpVec3_nonneg M K hN 0 _ _ heps hs _))
      (combineFaceGroups_nonneg activeJ (nodalNormalizedFaceJumpVec3_nonneg M K hN 0 _ _ heps hs _))
  simp only [meshElementIndicator_def, meshElementFaceZeroAlpha_def, meshElementFaceHighAlpha_def,
    meshDirFaceHighAlpha_def]
  exact degreeDependentIndicator_antitone_cOE N activeJ hi0
    (highShellWeight_mem_Icc hN (fun r s ↦ nodalVec3ModalEnergy_nonneg N _ r s) _)
    (highShellWeight_mem_Icc hN (fun r s ↦ nodalScalarModalEnergy_nonneg N _ r s) _)
    (highShellWeight_mem_Icc hN (fun r s ↦ nodalScalarModalEnergy_nonneg N _ r s) _)
    (highShellWeight_mem_Icc hN (fun r s ↦ nodalMat3ModalEnergy_nonneg N _ r s) _)
    (highShellWeight_mem_Icc hN (fun r s ↦ nodalVec3ModalEnergy_nonneg N _ r s) _)
    (nodalNormalizedFaceJumpVec3_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpScalar_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpScalar_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpMat3_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpVec3_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpVec3_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpScalar_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpScalar_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpMat3_nonneg M K hN N _ _ heps hs _)
    (nodalNormalizedFaceJumpVec3_nonneg M K hN N _ _ heps hs _)
    (elementNodalModalAlphaTop_mem_Icc C N activeJ epsMach sZ (U K))
    (elementNodalModalAlphaFull_mem_Icc C N activeJ epsMach sZ (U K)) hc₁ hle

private theorem meshDirFaceZeroSensor_const_eq_zero {κ : Type*} [DecidableEq κ]
    (M : CartesianDGMesh κ) (K : κ) (N : ℕ) (activeJ : Bool) (dirFaces : Finset RectFace2D)
    (patch : Finset κ) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (U : κ → NodalField N) (U₀ : ReducedGPRState)
    (hself : ∀ i j, U K i j = U₀) (hnbr : ∀ s ∈ dirFaces, ∀ i j, U (M.flip (K, s)).1 i j = U₀) :
    meshDirFaceZeroSensor M K N activeJ dirFaces patch epsMach sZ U = 0 := by
  rw [meshDirFaceZeroSensor_def,
    nodalNormalizedFaceJumpVec3_const_eq_zero N 0 patch heps hs U₀.Y.m
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpScalar_const_eq_zero N 0 patch heps hs U₀.Y.totalEnergy
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpScalar_const_eq_zero N 0 patch heps hs (recoveredDet U₀)
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpMat3_const_eq_zero N 0 patch heps hs (deviatoricDistortionSensor U₀)
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpVec3_const_eq_zero N 0 patch heps hs U₀.J
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    combineFaceGroups_zero]

private theorem meshDirFaceHighAlpha_const_eq_zero {κ : Type*} [DecidableEq κ]
    (M : CartesianDGMesh κ) (K : κ) (N : ℕ) (activeJ : Bool) (dirFaces : Finset RectFace2D)
    (patch : Finset κ) {epsMach sZ cOE : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) (hcOE : 0 < cOE)
    (U : κ → NodalField N) (U₀ : ReducedGPRState)
    (hself : ∀ i j, U K i j = U₀) (hnbr : ∀ s ∈ dirFaces, ∀ i j, U (M.flip (K, s)).1 i j = U₀) :
    meshDirFaceHighAlpha M K N activeJ dirFaces patch epsMach sZ cOE U = 0 := by
  rw [meshDirFaceHighAlpha_def,
    nodalNormalizedFaceJumpVec3_const_eq_zero N N patch heps hs U₀.Y.m
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpScalar_const_eq_zero N N patch heps hs U₀.Y.totalEnergy
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpScalar_const_eq_zero N N patch heps hs (recoveredDet U₀)
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpMat3_const_eq_zero N N patch heps hs (deviatoricDistortionSensor U₀)
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j]),
    nodalNormalizedFaceJumpVec3_const_eq_zero N N patch heps hs U₀.J
      (fun i j ↦ by simp [hself i j]) (fun s hs' i j ↦ by simp [hnbr s hs' i j])]
  have h0c : (0 : ℝ) / cOE = 0 := (div_eq_iff hcOE.ne').mpr (zero_mul cOE).symm
  simp [faceHighDirAlpha_def, faceHighGroupTerm_def, h0c]

/-- End-to-end constant-state vanishing of all subcell indicator channels: for any `1 ≤ N`,
`0 < epsMach`, `0 < sZ`, `0 < cOE`, and any `CartesianDGMesh` nodal field `U` equal to `U₀` on `K`
and its `x`- and `y`-patch neighbors (`patchDirX M K`, `patchDirY M K`), all indicator channels
vanish identically (`= 0`). -/
theorem constant_state_indicator_eq_zero {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (K : κ) {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool)
    {epsMach sZ cOE : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) (hcOE : 0 < cOE)
    (U : κ → NodalField N) (U₀ : ReducedGPRState)
    (hX : ∀ K' ∈ patchDirX M K, ∀ p q, U K' p q = U₀)
    (hY : ∀ K' ∈ patchDirY M K, ∀ p q, U K' p q = U₀) :
    meshElementFaceZeroAlpha M K N activeJ epsMach sZ cOE U = 0 ∧
    meshElementFaceHighAlpha M K N activeJ epsMach sZ cOE U = 0 ∧
    elementNodalModalAlphaTop C N activeJ epsMach sZ (U K) = 0 ∧
    (2 ≤ N → elementNodalModalAlphaFull C N activeJ epsMach sZ (U K) = 0) ∧
    meshElementIndicator C M K N activeJ epsMach sZ cOE U = 0 := by
  have hUK : U K = fun _ _ ↦ U₀ := funext fun p ↦ funext (hX K (mem_patchDirX_self M K) p)
  have hself : ∀ i j, U K i j = U₀ := hX K (mem_patchDirX_self M K)
  have hα0 : meshElementFaceZeroAlpha M K N activeJ epsMach sZ cOE U = 0 := by
    rw [meshElementFaceZeroAlpha_def,
      meshDirFaceZeroSensor_const_eq_zero M K N activeJ _ _ heps hs U U₀ hself
        (fun s hs' ↦ hX _ (flip_mem_patchDirX hs')),
      meshDirFaceZeroSensor_const_eq_zero M K N activeJ _ _ heps hs U U₀ hself
        (fun s hs' ↦ hY _ (flip_mem_patchDirY hs')),
      add_zero, faceZeroAlpha_def, (div_eq_iff hcOE.ne').mpr (zero_mul cOE).symm,
      clippedLogistic_zero]
  have hαN : meshElementFaceHighAlpha M K N activeJ epsMach sZ cOE U = 0 := by
    rw [meshElementFaceHighAlpha_def,
      meshDirFaceHighAlpha_const_eq_zero M K N activeJ _ _ heps hs hcOE U U₀ hself
        (fun s hs' ↦ hX _ (flip_mem_patchDirX hs')),
      meshDirFaceHighAlpha_const_eq_zero M K N activeJ _ _ heps hs hcOE U U₀ hself
        (fun s hs' ↦ hY _ (flip_mem_patchDirY hs'))]
    simp [faceHighAlpha_def]
  have hαMTop : elementNodalModalAlphaTop C N activeJ epsMach sZ (U K) = 0 := by
    rw [hUK]; exact elementNodalModalAlphaTop_const_eq_zero C U₀ hN activeJ heps hs
  have hαMFull : 2 ≤ N → elementNodalModalAlphaFull C N activeJ epsMach sZ (U K) = 0 := fun hN2 ↦
    by rw [hUK]; exact elementNodalModalAlphaFull_const_eq_zero C U₀ hN2 activeJ heps hs
  refine ⟨hα0, hαN, hαMTop, hαMFull, ?_⟩
  rw [meshElementIndicator_def, hα0, hαN, hαMTop]
  by_cases h1 : N = 1
  · subst h1; simp
  · rw [hαMFull (by omega), degreeDependentIndicator_zero]

/-- Concrete non-vacuous admissible witness on the open-boundary `2 × 2` mesh
`openCartesianDGMesh2x2`: element `(0, 0)` has nonempty `x`- and `y`-interior face sets and
constant stiffened-gas equilibrium states vanish identically under `meshElementIndicator` for
every degree `1 ≤ N` (`C_OE = 1 / 2 > 0`). -/
theorem stiffenedGas_equilibrium_indicator_vanishes (P : StiffenedGasEOS)
    (hρ₀ : 0 < P.ρ₀) (hT₀ : 0 < P.T₀) (hcv : 0 < P.c_v) {N : ℕ} (hN : 1 ≤ N) :
    let C := stiffenedGasGPRClosure P
    let Ueq : ReducedGPRState := ⟨⟨0, P.ρ₀ * P.c_v * P.T₀ + P.p_inf⟩, 1, 0⟩
    C.IsAdmissible Ueq ∧
      (intFacesDirX openCartesianDGMesh2x2 (0, 0)).Nonempty ∧
      (intFacesDirY openCartesianDGMesh2x2 (0, 0)).Nonempty ∧
      meshElementIndicator C openCartesianDGMesh2x2 (0, 0) N true (10⁻¹ ^ 16) 1 (1 / 2)
        (fun _ _ _ ↦ Ueq) = 0 := by
  intro C Ueq
  have hx : (intFacesDirX openCartesianDGMesh2x2 (0, 0)).Nonempty := by
    rcases openCartesianDGMesh2x2_horiz_intFace_mem (0, 0) with hl | hr
    · exact ⟨.left, Finset.mem_filter.mpr ⟨by simp, hl⟩⟩
    · exact ⟨.right, Finset.mem_filter.mpr ⟨by simp, hr⟩⟩
  have hy : (intFacesDirY openCartesianDGMesh2x2 (0, 0)).Nonempty := by
    rcases openCartesianDGMesh2x2_vert_intFace_mem (0, 0) with hb | ht
    · exact ⟨.bottom, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩
    · exact ⟨.top, Finset.mem_filter.mpr ⟨by simp, ht⟩⟩
  exact ⟨(isAdmissible_stiffenedGas_equilibrium P hρ₀ hT₀ hcv).1, hx, hy,
    (constant_state_indicator_eq_zero C openCartesianDGMesh2x2 (0, 0) hN true
      (by positivity : (0 : ℝ) < 10⁻¹ ^ 16) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ _ _ ↦ Ueq) Ueq (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).2.2.2.2⟩

end FaceJumpChannels
end Papers.arxiv_2610_34755
