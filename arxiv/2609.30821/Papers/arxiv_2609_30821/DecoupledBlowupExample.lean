module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30821.PeakBisection
public import Papers.arxiv_2609_30821.PolynomialObservable

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Decoupled Planar Blow-Up, Exponential Decay, and Polynomial Observable Benchmarks

This module formalizes the decoupled planar ODE `x₁' = -x₁`, `x₂' = x₂²` on blow-up and decaying
initial sets, together with an intended-domain benchmark for polynomial observable recovery,
following Section 6 (Example 6) and Section 5.3 of Sehnalová and Korda, *Bounding extreme events
in dynamical systems over an infinite time horizon* (`arXiv:2609.30821v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_30821.decoupledBlowupField`, `polyFieldDegree_decoupledBlowupField`,
  `evalPoincarePolyField_decoupledBlowupField_poincarePair`
- `Papers.arxiv_2609_30821.decoupledBlowupInitPolys`, `decoupledBlowupCurve_properties`,
  `origExtremeValue_decoupledBlowupInitPolys_eq_top`, `bisection_decoupledBlowup_convergence`,
  `reachabilityLP_and_momentSOSBound_decoupledBlowup_pos`
- `Papers.arxiv_2609_30821.decoupledDecayInitPolys`, `bisection_decoupledDecay_convergence`,
  `eq_decoupledDecayCurve_of_isFiniteTrajectory`,
  `origExtremeValue_decoupledDecayInitPolys_eq_one`,
  `observableBisection_decoupledDecay_convergence`

## Source correspondence

- `main_submitted.tex`, Section 6 Example 6 (lines 1662–1710) and
  Section 5.3 (`\label{sec:peak_general_polynomial}`, lines 1546–1606).

## Formalization Notes

None.
-/

public section

open Filter Function Metric MvPolynomial Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Decoupled Planar Vector Field and Compactified Reparameterized Dynamics -/

private theorem hasDerivWithinAt_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v s t)
    (i : Fin n) : HasDerivWithinAt (fun r ↦ γ r i) (v i) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hγ
private theorem hasDerivWithinAt_euclid_of_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hc : ∀ i : Fin n, HasDerivWithinAt (fun r ↦ γ r i) (v i) s t) : HasDerivWithinAt γ v s t :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr hc)

/-- Decoupled planar polynomial vector field `f(x) = (-x₁, x₂²)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def decoupledBlowupField : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 0, MvPolynomial.X 1 ^ 2]
theorem decoupledBlowupField_def :
    decoupledBlowupField = ![-MvPolynomial.X 0, MvPolynomial.X 1 ^ 2] := by rfl
@[simp] theorem decoupledBlowupField_zero : decoupledBlowupField 0 = -MvPolynomial.X 0 := by rfl
@[simp] theorem decoupledBlowupField_one : decoupledBlowupField 1 = MvPolynomial.X 1 ^ 2 := by rfl
@[simp] theorem evalPolyField_decoupledBlowupField_zero (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField decoupledBlowupField x 0 = -x 0 := by
  rw [evalPolyField_apply, decoupledBlowupField_zero, evalEuclid_neg, evalEuclid_X]
@[simp] theorem evalPolyField_decoupledBlowupField_one (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField decoupledBlowupField x 1 = x 1 ^ 2 := by
  rw [evalPolyField_apply, decoupledBlowupField_one, evalEuclid_pow, evalEuclid_X]

/-- The decoupled planar vector field `(-x₁, x₂²)` has effective polynomial degree `2`. -/
theorem polyFieldDegree_decoupledBlowupField : polyFieldDegree decoupledBlowupField = 2 := by
  rw [polyFieldDegree_def]
  have hd0 : (decoupledBlowupField 0).totalDegree ≤ 1 :=
    decoupledBlowupField_zero ▸ (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).neg.totalDegree_le
  have hd1 : (decoupledBlowupField 1).totalDegree = 2 := by
    rw [decoupledBlowupField_one, MvPolynomial.totalDegree_X_pow]
  refine le_antisymm (sup_le (Finset.sup_le fun i _ ↦ ?_) (by decide))
    (hd1.symm.trans_le ((Finset.le_sup (f := fun i ↦ (decoupledBlowupField i).totalDegree)
      (Finset.mem_univ 1)).trans le_sup_left))
  fin_cases i <;> [exact hd0.trans (by decide); exact hd1.le]

private theorem evalEuclid_homogenizedFieldComp_decoupled (z₁ z₂ w : ℝ) :
    evalEuclid (homogenizedFieldComp decoupledBlowupField 0) (poincarePair !₂[z₁, z₂] w) =
        -w * z₁ ∧
      evalEuclid (homogenizedFieldComp decoupledBlowupField 1) (poincarePair !₂[z₁, z₂] w) =
        z₂ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hlt : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree < 2 :=
      lt_of_le_of_lt (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).neg.totalDegree_le (by decide)
    have hh1 := MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) 2
    exact ⟨by rw [homogenizedFieldComp_def, polyFieldDegree_decoupledBlowupField,
      decoupledBlowupField_zero, evalEuclid_homogenizeAt_poincarePair_zero,
      MvPolynomial.homogeneousComponent_eq_zero 2 _ hlt, evalEuclid_zero]; ring,
      by rw [homogenizedFieldComp_def, polyFieldDegree_decoupledBlowupField,
        decoupledBlowupField_one, evalEuclid_homogenizeAt_poincarePair_zero,
        MvPolynomial.homogeneousComponent_eq_self hh1, evalEuclid_pow, evalEuclid_X]; rfl⟩
  · have hw' : poincareW (poincarePair !₂[z₁, z₂] w) ≠ 0 := by rwa [poincareW_poincarePair]
    have h0 := evalEuclid_homogenizedFieldComp_of_poincareW_ne_zero decoupledBlowupField 0 hw'
    have h1 := evalEuclid_homogenizedFieldComp_of_poincareW_ne_zero decoupledBlowupField 1 hw'
    rw [poincareW_poincarePair, poincareZ_poincarePair, polyFieldDegree_decoupledBlowupField,
      decoupledBlowupField_zero, evalEuclid_neg, evalEuclid_X] at h0
    rw [poincareW_poincarePair, poincareZ_poincarePair, polyFieldDegree_decoupledBlowupField,
      decoupledBlowupField_one, evalEuclid_pow, evalEuclid_X] at h1
    exact ⟨by rw [h0, show (w⁻¹ • (!₂[z₁, z₂] : EuclideanSpace ℝ (Fin 2))).ofLp 0 = w⁻¹ * z₁
      by simp]; field_simp [hw],
      by rw [h1, show (w⁻¹ • (!₂[z₁, z₂] : EuclideanSpace ℝ (Fin 2))).ofLp 1 = w⁻¹ * z₂
        by simp]; field_simp [hw]⟩

/-- Exact compactified time-reparameterized vector field `f_p(z₁, z₂, w)` for `(-x₁, x₂²)`. -/
theorem evalPoincarePolyField_decoupledBlowupField_poincarePair (z₁ z₂ w : ℝ) :
    evalPoincarePolyField decoupledBlowupField (poincarePair !₂[z₁, z₂] w) =
      poincarePair !₂[-z₁ * (-w * z₁ ^ 2 + z₂ ^ 3 + w), z₂ * (w * z₁ ^ 2 - z₂ ^ 3 + z₂)]
        (w * (w * z₁ ^ 2 - z₂ ^ 3)) := by
  obtain ⟨hf0, hf1⟩ := evalEuclid_homogenizedFieldComp_decoupled z₁ z₂ w
  have hQ : evalEuclid (poincareRadialPoly decoupledBlowupField) (poincarePair !₂[z₁, z₂] w) =
      -w * z₁ ^ 2 + z₂ ^ 3 := by
    rw [evalEuclid_poincareRadialPoly, Fin.sum_univ_two, poincareZ_poincarePair, hf0, hf1]
    change z₁ * (-w * z₁) + z₂ * z₂ ^ 2 = -w * z₁ ^ 2 + z₂ ^ 3; ring
  rw [← poincarePair_poincareZ_poincareW
    (evalPoincarePolyField decoupledBlowupField (poincarePair !₂[z₁, z₂] w))]
  congr 1
  · ext i; fin_cases i
    · rw [Fin.zero_eta, poincareZ_evalPoincarePolyField_apply, poincareZ_poincarePair, hf0, hQ]
      change -w * z₁ - z₁ * (-w * z₁ ^ 2 + z₂ ^ 3) = -z₁ * (-w * z₁ ^ 2 + z₂ ^ 3 + w); ring
    · rw [Fin.mk_one, poincareZ_evalPoincarePolyField_apply, poincareZ_poincarePair, hf1, hQ]
      change z₂ ^ 2 - z₂ * (-w * z₁ ^ 2 + z₂ ^ 3) = z₂ * (w * z₁ ^ 2 - z₂ ^ 3 + z₂); ring
  · rw [poincareW_evalPoincarePolyField, poincareW_poincarePair, hQ]; ring

@[simp] theorem evalPoincarePolyField_decoupledBlowupField_zero (z₁ z₂ w : ℝ) :
    evalPoincarePolyField decoupledBlowupField (poincarePair !₂[z₁, z₂] w) 0 =
      -z₁ * (-w * z₁ ^ 2 + z₂ ^ 3 + w) := by
  rw [evalPoincarePolyField_decoupledBlowupField_poincarePair]
  exact poincarePair_ofLp_castSucc _ _ 0
@[simp] theorem evalPoincarePolyField_decoupledBlowupField_one (z₁ z₂ w : ℝ) :
    evalPoincarePolyField decoupledBlowupField (poincarePair !₂[z₁, z₂] w) 1 =
      z₂ * (w * z₁ ^ 2 - z₂ ^ 3 + z₂) := by
  rw [evalPoincarePolyField_decoupledBlowupField_poincarePair]
  exact poincarePair_ofLp_castSucc _ _ 1
@[simp] theorem evalPoincarePolyField_decoupledBlowupField_two (z₁ z₂ w : ℝ) :
    evalPoincarePolyField decoupledBlowupField (poincarePair !₂[z₁, z₂] w) 2 =
      w * (w * z₁ ^ 2 - z₂ ^ 3) := by
  rw [evalPoincarePolyField_decoupledBlowupField_poincarePair]; exact poincarePair_ofLp_last _ _

/-! ### Part 2: Finite-Time Blow-Up Initial Set `{0} × [0, 1]` and Hierarchy Lower Bounds -/

private noncomputable def axisPolys (i j : Fin 2) : Fin 5 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X j, -MvPolynomial.X j, MvPolynomial.X i, 1 - MvPolynomial.X i,
    1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)]
private theorem hasBallConstraint_axisPolys (i j : Fin 2) : HasBallConstraint (axisPolys i j) 1 :=
  hasBallConstraint_iff.mpr ⟨4, by rw [axisPolys, map_one, Fin.sum_univ_two]; rfl⟩
private theorem semialgebraicSet_axisPolys (i j : Fin 2)
    (hsum : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = v j ^ 2 + v i ^ 2) :
    semialgebraicSet (axisPolys i j) =
      {x : EuclideanSpace ℝ (Fin 2) | x j = 0 ∧ x i ∈ Set.Icc 0 1} := by
  ext x; rw [axisPolys, mem_semialgebraicSet_iff]; refine ⟨fun hx ↦
    ⟨by linarith [show 0 ≤ x j by simpa using hx 0, show 0 ≤ -x j by simpa using hx 1],
      ⟨by simpa using hx 2, by linarith [show 0 ≤ 1 - x i by simpa using hx 3]⟩⟩, ?_⟩
  rintro ⟨hxj, hxi_lo, hxi_hi⟩ k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    evalEuclid_neg, evalEuclid_sub, evalEuclid_one, evalEuclid_add, evalEuclid_pow, evalEuclid_X]
  · simp [hxj]
  · simp [hxj]
  · exact hxi_lo
  · linarith
  · have hsq : x 0 ^ 2 + x 1 ^ 2 = x j ^ 2 + x i ^ 2 := hsum x.ofLp; rw [hsq, hxj]; nlinarith
private theorem nonempty_homogenized_axisPolys (i j : Fin 2)
    (hsum : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = v j ^ 2 + v i ^ 2) :
    (homogenizedInitialSet (axisPolys i j)).Nonempty :=
  ⟨poincareLift 0, by
    rw [← poincareInitialLift_eq_homogenizedInitialSet (hasBallConstraint_axisPolys i j),
      mem_poincareInitialLift_iff, semialgebraicSet_axisPolys i j hsum]
    exact ⟨0, ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩
private theorem homogenizedInitialSet_axisPolys (i j : Fin 2)
    (hsum : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = v j ^ 2 + v i ^ 2) :
    homogenizedInitialSet (axisPolys i j) =
      {y | y ∈ poincareHemisphere 2 ∧ y (Fin.castSucc j) = 0 ∧ 0 ≤ y (Fin.castSucc i) ∧
        0 ≤ poincareW y - y (Fin.castSucc i) ∧ y 0 ^ 2 + y 1 ^ 2 - (poincareW y) ^ 2 ≤ 0} := by
  rw [← poincareInitialLift_eq_homogenizedInitialSet (hasBallConstraint_axisPolys i j),
    semialgebraicSet_axisPolys i j hsum]
  have hcs : ∀ (y : EuclideanSpace ℝ (Fin 3)) (k : Fin 2), poincareZ y k = y (Fin.castSucc k) :=
    fun y k ↦ congrFun (poincareZ_ofLp y) k
  have hmul : ∀ (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      (poincareLift x) (Fin.castSucc k) = poincareW (poincareLift x) * x k := fun x k ↦ by
    rw [← hcs (poincareLift x) k, poincareZ_poincareLift, poincareW_poincareLift, PiLp.smul_apply,
      smul_eq_mul]
  ext y; rw [mem_poincareInitialLift_iff]; constructor
  · rintro ⟨x, ⟨hxj, hxi_lo, hxi_hi⟩, rfl⟩
    have hw := poincareW_poincareLift_pos x
    have hsq : (poincareLift x) 0 ^ 2 + (poincareLift x) 1 ^ 2 = _ :=
      hsum (fun k ↦ (poincareLift x) (Fin.castSucc k))
    refine ⟨poincareLift_mem_poincareHemisphere x, by rw [hmul x j, hxj, mul_zero],
      by rw [hmul x i]; exact mul_nonneg hw.le hxi_lo, by rw [hmul x i]; nlinarith [hw.le], ?_⟩
    rw [hsq, hmul x j, hmul x i, hxj]
    nlinarith [sq_nonneg (poincareW (poincareLift x)), mul_nonneg hxi_lo (sub_nonneg.mpr hxi_hi)]
  · rintro ⟨hy_hem, hyj, hyi_nn, hwyi, _⟩
    have hnorm := norm_sq_poincareZ_add_poincareW_sq y
    rw [(mem_poincareHemisphere_iff.mp hy_hem).1, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hcs y 0, hcs y 1] at hnorm
    change y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + poincareW y ^ 2 = 1 at hnorm
    have hw_pos : 0 < poincareW y := by nlinarith [(mem_poincareHemisphere_iff.mp hy_hem).2]
    refine ⟨(poincareW y)⁻¹ • poincareZ y, ⟨by simp [hcs y j, hyj], ?_, ?_⟩,
      poincareLift_inv_poincareW_smul_poincareZ hy_hem hw_pos⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, hcs y i]
      exact mul_nonneg (inv_nonneg.mpr hw_pos.le) hyi_nn
    · simp only [PiLp.smul_apply, smul_eq_mul, hcs y i]; rw [inv_mul_le_iff₀ hw_pos]; linarith

private theorem reachabilityLP_pos_of_lt_extreme {f : Fin 2 → MvPolynomial (Fin 2) ℝ}
    {Y₀ : Set (EuclideanSpace ℝ (Fin 3))} (hsub : Y₀ ⊆ poincareHemisphere 2) (hne : Y₀.Nonempty)
    {α r : ℝ} (hα : 0 < α) (hlt : r < compactExtremeValue f Y₀) :
    0 < reachabilityLP f Y₀ α r := by
  obtain ⟨y₀, hy₀⟩ := hne
  let S := {v : ℝ | ∃ τ : ℝ≥0∞, ∃ y,
    IsAdmissibleTrajectory (poincareHemisphere 2) Y₀ (evalPoincarePolyField f) τ y ∧
      ∃ t ∈ timeInterval τ, v = ‖poincareZ (y t)‖ ^ 2}
  have hS : S.Nonempty := ⟨‖poincareZ y₀‖ ^ 2, 0, fun _ ↦ y₀,
    isAdmissibleTrajectory_zero _ hsub hy₀, 0, zero_mem_timeInterval 0, rfl⟩
  obtain ⟨_, ⟨τ, y, hy, t, ht, rfl⟩, hgt⟩ :=
    exists_lt_of_lt_csSup hS (compactExtremeValue_def f Y₀ ▸ hlt)
  exact (reachabilityLP_pos_iff_exists_hit hα
    (hgt.trans_le (norm_sq_poincareZ_le_one_of_mem_poincareHemisphere (hy.mem_state ht)))
    (Or.inr (by decide))).mpr ⟨τ, y, hy, t, ht, hgt.le⟩

/-- Five-polynomial defining family for `{0} × [0, 1] ⊆ ℝ²` with closed unit-ball constraint. -/
noncomputable def decoupledBlowupInitPolys : Fin 5 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0, -MvPolynomial.X 0, MvPolynomial.X 1, 1 - MvPolynomial.X 1,
    1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)]
theorem decoupledBlowupInitPolys_def :
    decoupledBlowupInitPolys =
      ![MvPolynomial.X 0, -MvPolynomial.X 0, MvPolynomial.X 1, 1 - MvPolynomial.X 1,
        1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)] := by rfl
/-- `decoupledBlowupInitPolys` satisfies `HasBallConstraint` with radius parameter `K = 1`. -/
theorem hasBallConstraint_decoupledBlowupInitPolys :
    HasBallConstraint decoupledBlowupInitPolys 1 := hasBallConstraint_axisPolys 1 0
/-- Exact semialgebraic initial set `{0} × [0, 1]` cut out by `decoupledBlowupInitPolys`. -/
theorem semialgebraicSet_decoupledBlowupInitPolys :
    semialgebraicSet decoupledBlowupInitPolys = {x | x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1} :=
  semialgebraicSet_axisPolys 1 0 fun _ ↦ rfl
/-- Explicit coordinate description of `homogenizedInitialSet decoupledBlowupInitPolys`. -/
theorem homogenizedInitialSet_decoupledBlowupInitPolys :
    homogenizedInitialSet decoupledBlowupInitPolys =
      {y | y ∈ poincareHemisphere 2 ∧ y 0 = 0 ∧ 0 ≤ y 1 ∧ 0 ≤ poincareW y - y 1 ∧
        y 0 ^ 2 + y 1 ^ 2 - (poincareW y) ^ 2 ≤ 0} :=
  homogenizedInitialSet_axisPolys 1 0 fun _ ↦ rfl

private theorem mem_blowupInit_unit :
    (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ semialgebraicSet decoupledBlowupInitPolys := by
  rw [semialgebraicSet_decoupledBlowupInitPolys]; exact ⟨rfl, ⟨by norm_num, le_rfl⟩⟩
private theorem nonempty_homogenized_blowupInit :
    (homogenizedInitialSet decoupledBlowupInitPolys).Nonempty :=
  nonempty_homogenized_axisPolys 1 0 fun _ ↦ rfl

/-- Explicit finite-time blow-up trajectory `t ↦ (0, c / (1 - c t))` for initial height `c`. -/
noncomputable def decoupledBlowupCurve (c t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, c / (1 - c * t)]
theorem decoupledBlowupCurve_def (c t : ℝ) :
    decoupledBlowupCurve c t = !₂[0, c / (1 - c * t)] := by rfl
@[simp] theorem decoupledBlowupCurve_zero_coord (c t : ℝ) :
    decoupledBlowupCurve c t 0 = 0 := by rfl
@[simp] theorem decoupledBlowupCurve_one_coord (c t : ℝ) :
    decoupledBlowupCurve c t 1 = c / (1 - c * t) := by rfl

/-- For every `c ∈ (0, 1]`, `decoupledBlowupCurve c` starts at `(0, c) ∈ {0} × [0, 1]`, solves
`x' = evalPolyField decoupledBlowupField x` on `[0, 1 / c)`, and blows up as `t → (1 / c)⁻`. -/
theorem decoupledBlowupCurve_properties {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    decoupledBlowupCurve c 0 = !₂[0, c] ∧
      decoupledBlowupCurve c 0 ∈ semialgebraicSet decoupledBlowupInitPolys ∧
      ContDiffOn ℝ 1 (decoupledBlowupCurve c) (Set.Ico 0 (1 / c)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) (1 / c), HasDerivWithinAt (decoupledBlowupCurve c)
        (evalPolyField decoupledBlowupField (decoupledBlowupCurve c t)) (Set.Ico 0 (1 / c)) t) ∧
      Tendsto (fun t ↦ ‖decoupledBlowupCurve c t‖) (𝓝[<] (1 / c)) atTop ∧
      Tendsto (poincareReparamTime decoupledBlowupField (decoupledBlowupCurve c))
        (𝓝[<] (1 / c)) atTop := by
  have hc_pos : 0 < c := hc.1
  have hsub_pos : ∀ {t : ℝ}, t < 1 / c → 0 < 1 - c * t := fun ht ↦ by
    linarith [(lt_div_iff₀' hc_pos).mp ht]
  have hx0 : decoupledBlowupCurve c 0 = !₂[0, c] := by
    ext i; fin_cases i <;> simp [decoupledBlowupCurve_def]
  have hx0_mem : decoupledBlowupCurve c 0 ∈ semialgebraicSet decoupledBlowupInitPolys := by
    rw [hx0, semialgebraicSet_decoupledBlowupInitPolys]; exact ⟨rfl, ⟨hc_pos.le, hc.2⟩⟩
  have hx_c1 : ContDiffOn ℝ 1 (decoupledBlowupCurve c) (Set.Ico 0 (1 / c)) := by
    refine contDiffOn_piLp' 2 fun i ↦ ?_; fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
        fun _ ht ↦ (hsub_pos ht.2).ne'
  have hx_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (1 / c), HasDerivWithinAt (decoupledBlowupCurve c)
      (evalPolyField decoupledBlowupField (decoupledBlowupCurve c t)) (Set.Ico 0 (1 / c)) t :=
    fun t ht ↦ hasDerivWithinAt_euclid_of_coord fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, decoupledBlowupCurve_zero_coord,
          evalPolyField_decoupledBlowupField_zero, neg_zero]
        exact hasDerivWithinAt_const t (Set.Ico 0 (1 / c)) 0
      · simp only [Fin.mk_one, decoupledBlowupCurve_one_coord,
          evalPolyField_decoupledBlowupField_one]
        have hne : 1 - c * t ≠ 0 := (hsub_pos ht.2).ne'
        have hd := (hasDerivAt_const t c).div (((hasDerivAt_id t).const_mul c).const_sub 1) hne
        exact (hd.congr_deriv (by dsimp only [id]; field_simp [hne]; ring)).hasDerivWithinAt
  have hblow : Tendsto (fun t ↦ ‖decoupledBlowupCurve c t‖) (𝓝[<] (1 / c)) atTop := by
    have hlim : Tendsto (fun s : ℝ ↦ 1 - c * s) (𝓝[<] (1 / c)) (𝓝 (1 - c * (1 / c))) :=
      tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul c)
    rw [mul_one_div_cancel hc_pos.ne', sub_self] at hlim
    have hinv : Tendsto (fun t : ℝ ↦ (1 - c * t)⁻¹) (𝓝[<] (1 / c)) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / c) using hsub_pos ht⟩)
    refine (Tendsto.const_mul_atTop hc_pos hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / c)
    have hsq : ‖decoupledBlowupCurve c t‖ ^ 2 = (c / (1 - c * t)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    rw [← div_eq_mul_inv]
    exact ((sq_eq_sq₀ (norm_nonneg _) (div_pos hc_pos (hsub_pos ht)).le).mp hsq).symm
  exact ⟨hx0, hx0_mem, hx_c1, hx_deriv, hblow,
    tendsto_poincareReparamTime_atTop_of_blowup decoupledBlowupField (div_pos one_pos hc_pos)
      hx_c1 hx_deriv hblow⟩

/-- For `decoupledBlowupField` starting in `{0} × [0, 1]`, the original extreme value is `⊤`. -/
theorem origExtremeValue_decoupledBlowupInitPolys_eq_top :
    origExtremeValue decoupledBlowupField (semialgebraicSet decoupledBlowupInitPolys) = ⊤ := by
  obtain ⟨_, hx0_mem, hx_c1, hx_deriv, hblow, -⟩ :=
    decoupledBlowupCurve_properties (c := 1) ⟨zero_lt_one, le_rfl⟩
  rw [eq_top_iff]; refine le_of_forall_lt fun q hq ↦ ?_
  obtain ⟨τ, hτ, hgt⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 1)) (hblow.eventually_gt_atTop q.toReal))
  have hsub : Set.Icc 0 τ ⊆ Set.Ico 0 (1 / 1) := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
  rw [← ENNReal.ofReal_toReal hq.ne]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hgt)
    (le_origExtremeValue_of_isFiniteTrajectory (isFiniteTrajectory_iff.mpr
      ⟨hτ.1.le, hx_c1.mono hsub, hx0_mem, fun s hs ↦ (hx_deriv s (hsub hs)).mono hsub⟩))
/-- Starting in `{0} × [0, 1]`, the bounded-cost extreme value is `1`. -/
theorem boundedCostExtremeValue_decoupledBlowupInitPolys_eq_one :
    boundedCostExtremeValue decoupledBlowupField
      (semialgebraicSet decoupledBlowupInitPolys) = 1 :=
  (origExtremeValue_eq_top_iff ⟨!₂[0, 1], mem_blowupInit_unit⟩).mp
    origExtremeValue_decoupledBlowupInitPolys_eq_top
/-- On `homogenizedInitialSet decoupledBlowupInitPolys`, `compactExtremeValue` equals `1`. -/
theorem compactExtremeValue_decoupledBlowupInitPolys_eq_one :
    compactExtremeValue decoupledBlowupField
      (homogenizedInitialSet decoupledBlowupInitPolys) = 1 :=
  (compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue decoupledBlowupField
    hasBallConstraint_decoupledBlowupInitPolys).trans
    boundedCostExtremeValue_decoupledBlowupInitPolys_eq_one

/-- **Positive Reachability LP and Moment–SOS Lower Bounds Below `1`**: for every `α > 0`,
order `k ≥ 1`, and `r ∈ [0, 1)`, both `reachabilityLP` and `momentSOSBound` are positive. -/
theorem reachabilityLP_and_momentSOSBound_decoupledBlowup_pos {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < reachabilityLP decoupledBlowupField
        (homogenizedInitialSet decoupledBlowupInitPolys) α r ∧
      0 < momentSOSBound decoupledBlowupField decoupledBlowupInitPolys α k r := by
  have hLP := reachabilityLP_pos_of_lt_extreme
    (homogenizedInitialSet_subset_poincareHemisphere _) nonempty_homogenized_blowupInit hα
    (by rw [compactExtremeValue_decoupledBlowupInitPolys_eq_one]; exact hr.2)
  exact ⟨hLP, hLP.trans_le (reachabilityLP_le_momentSOSBound decoupledBlowupField
    nonempty_homogenized_blowupInit hα hk hr.1)⟩

/-- Exact reachability bisection on `[1 / 2, 1]` with `α = 1` for the blow-up initial set keeps
every upper iterate at `1` and drives the lower iterates monotonically to `1`. -/
theorem bisection_decoupledBlowup_convergence :
    let Y₀ := homogenizedInitialSet decoupledBlowupInitPolys
    let iter := exactBisectionIter decoupledBlowupField Y₀ 1 (1 / 2) 1
    bisectionSupremum decoupledBlowupField Y₀ 1 (1 / 2) 1 = 1 ∧
      Monotone (fun j ↦ (iter j).1) ∧ Tendsto (fun j ↦ (iter j).1) atTop (𝓝 1) ∧
      (∀ j : ℕ, (iter j).2 = 1) ∧ Tendsto (fun j ↦ (iter j).2) atTop (𝓝 1) := by
  let Y₀ := homogenizedInitialSet decoupledBlowupInitPolys
  obtain ⟨hmono, htend1, -, htend2, hsup, hub⟩ :=
    bisection_convergence (homogenizedInitialSet_subset_poincareHemisphere _) zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
      (reachabilityLP_and_momentSOSBound_decoupledBlowup_pos (r := 1 / 2) zero_lt_one le_rfl
        ⟨by norm_num, by norm_num⟩).1
      (reachabilityLP_eq_zero_of_one_le decoupledBlowupField
        (homogenizedInitialSet_subset_poincareHemisphere _) nonempty_homogenized_blowupInit
        zero_lt_one le_rfl)
  have hsup1 : bisectionSupremum decoupledBlowupField Y₀ 1 (1 / 2) 1 = 1 :=
    hsup.trans compactExtremeValue_decoupledBlowupInitPolys_eq_one
  rw [hsup1] at htend1 htend2
  refine ⟨hsup1, hmono, htend1, fun j ↦ ?_, htend2⟩
  have hj := (hub j).1; rw [compactExtremeValue_decoupledBlowupInitPolys_eq_one] at hj
  exact le_antisymm hj.2 hj.1

/-! ### Part 3: Exponentially Decaying Initial Set `[0, 1] × {0}` and Observable Benchmark -/

/-- Five-polynomial defining family for `[0, 1] × {0} ⊆ ℝ²` with closed unit-ball constraint. -/
noncomputable def decoupledDecayInitPolys : Fin 5 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 1, -MvPolynomial.X 1, MvPolynomial.X 0, 1 - MvPolynomial.X 0,
    1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)]
theorem decoupledDecayInitPolys_def :
    decoupledDecayInitPolys =
      ![MvPolynomial.X 1, -MvPolynomial.X 1, MvPolynomial.X 0, 1 - MvPolynomial.X 0,
        1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)] := by rfl
/-- `decoupledDecayInitPolys` satisfies `HasBallConstraint` with radius parameter `K = 1`. -/
theorem hasBallConstraint_decoupledDecayInitPolys :
    HasBallConstraint decoupledDecayInitPolys 1 := hasBallConstraint_axisPolys 0 1
/-- Exact semialgebraic initial set `[0, 1] × {0}` cut out by `decoupledDecayInitPolys`. -/
theorem semialgebraicSet_decoupledDecayInitPolys :
    semialgebraicSet decoupledDecayInitPolys = {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0} := by
  change semialgebraicSet (axisPolys 0 1) = _
  rw [semialgebraicSet_axisPolys 0 1 fun _ ↦ add_comm _ _]; ext x; exact and_comm
/-- Explicit coordinate description of `homogenizedInitialSet decoupledDecayInitPolys`. -/
theorem homogenizedInitialSet_decoupledDecayInitPolys :
    homogenizedInitialSet decoupledDecayInitPolys =
      {y | y ∈ poincareHemisphere 2 ∧ y 1 = 0 ∧ 0 ≤ y 0 ∧ 0 ≤ poincareW y - y 0 ∧
        y 0 ^ 2 + y 1 ^ 2 - (poincareW y) ^ 2 ≤ 0} :=
  homogenizedInitialSet_axisPolys 0 1 fun _ ↦ add_comm _ _

private theorem mem_decayInit_unit :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ semialgebraicSet decoupledDecayInitPolys := by
  rw [semialgebraicSet_decoupledDecayInitPolys]; exact ⟨⟨by norm_num, le_rfl⟩, rfl⟩
private theorem nonempty_homogenized_decayInit :
    (homogenizedInitialSet decoupledDecayInitPolys).Nonempty :=
  nonempty_homogenized_axisPolys 0 1 fun _ ↦ add_comm _ _

private lemma antitoneOn_Icc_of_hasDerivWithinAt_nonpos {τ : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt g (g' s) (Set.Icc 0 τ) s)
    (hle : ∀ s ∈ Set.Icc 0 τ, g' s ≤ 0) : AntitoneOn g (Set.Icc 0 τ) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ) (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hle s (interior_subset hs))

/-- **Trajectory Formula and Uniqueness on `[0, 1] × {0}`**: every finite-horizon trajectory `γ`
starting in `[0, 1] × {0}` satisfies `γ t = !₂[γ 0 0 * Real.exp (-t), 0]` on `[0, τ]`. -/
theorem eq_decoupledDecayCurve_of_isFiniteTrajectory {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFiniteTrajectory decoupledBlowupField (semialgebraicSet decoupledDecayInitPolys) τ γ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) : γ t = !₂[γ 0 0 * Real.exp (-t), 0] := by
  obtain ⟨hτ, hγ_c1, hγ0, hγ_d⟩ := isFiniteTrajectory_iff.mp hγ
  rw [semialgebraicSet_decoupledDecayInitPolys] at hγ0
  have hd0 : ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun r ↦ Real.exp r * γ r 0) 0 (Set.Icc 0 τ) s := fun s hs ↦ by
    have hc0 := hasDerivWithinAt_coord (hγ_d s hs) 0
    rw [evalPolyField_decoupledBlowupField_zero] at hc0
    exact ((Real.hasDerivAt_exp s).hasDerivWithinAt.mul hc0).congr_deriv (by ring)
  have hconst0 : Real.exp t * γ t 0 = Real.exp 0 * γ 0 0 := le_antisymm
    (antitoneOn_Icc_of_hasDerivWithinAt_nonpos hd0 (fun _ _ ↦ le_rfl) ⟨le_rfl, hτ⟩ ht ht.1)
    (neg_le_neg_iff.mp (antitoneOn_Icc_of_hasDerivWithinAt_nonpos
      (fun s hs ↦ (hd0 s hs).neg) (fun _ _ ↦ by norm_num) ⟨le_rfl, hτ⟩ ht ht.1))
  have hcoord0 : γ t 0 = γ 0 0 * Real.exp (-t) := by
    calc γ t 0 = Real.exp t * γ t 0 * Real.exp (-t) := by rw [Real.exp_neg]; field_simp
      _ = γ 0 0 * Real.exp (-t) := by rw [hconst0, Real.exp_zero, one_mul]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hγ_c1.continuousOn)
  let ψ : ℝ → ℝ := fun s ↦ (γ s 1) ^ 2 * Real.exp (-2 * M * s)
  have hψ_d : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt ψ
      (2 * (γ s 1) ^ 2 * (γ s 1 - M) * Real.exp (-2 * M * s)) (Set.Icc 0 τ) s := fun s hs ↦ by
    have hc1 := hasDerivWithinAt_coord (hγ_d s hs) 1
    rw [evalPolyField_decoupledBlowupField_one] at hc1
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * M * r))
        (Real.exp (-2 * M * s) * (-2 * M)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2 * M)).exp
    exact ((hc1.fun_pow 2).mul hexp.hasDerivWithinAt).congr_deriv (by ring)
  have hψ_le := antitoneOn_Icc_of_hasDerivWithinAt_nonpos hψ_d (fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hM (Set.mem_image_of_mem _ hs)))) (Real.exp_pos _).le) ⟨le_rfl, hτ⟩ ht ht.1
  have hψ0 : ψ 0 = 0 := by simp [ψ, hγ0.2]
  have hψ_eq0 : (γ t 1) ^ 2 * Real.exp (-2 * M * t) = 0 :=
    le_antisymm (hψ0 ▸ hψ_le) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  ext i; fin_cases i
  · exact hcoord0
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hψ_eq0).resolve_right (Real.exp_ne_zero _))

private theorem decay_coord_sq_le_one {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFiniteTrajectory decoupledBlowupField
      (semialgebraicSet decoupledDecayInitPolys) τ γ) : (γ 0 0 * Real.exp (-τ)) ^ 2 ≤ 1 := by
  obtain ⟨hτ, -, hγ0, -⟩ := isFiniteTrajectory_iff.mp hγ
  rw [semialgebraicSet_decoupledDecayInitPolys] at hγ0
  have hnn : 0 ≤ γ 0 0 * Real.exp (-τ) := mul_nonneg hγ0.1.1 (Real.exp_pos _).le
  have hle : γ 0 0 * Real.exp (-τ) ≤ 1 :=
    (mul_le_mul hγ0.1.2 (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  nlinarith

/-- Uniform norm confinement `‖γ τ‖ ≤ 1` for finite trajectories starting in `[0, 1] × {0}`. -/
theorem norm_le_one_of_isFiniteTrajectory_decoupledDecay (τ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hγ : IsFiniteTrajectory decoupledBlowupField
      (semialgebraicSet decoupledDecayInitPolys) τ γ) : ‖γ τ‖ ≤ 1 := by
  have hτ := (isFiniteTrajectory_iff.mp hγ).1
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [eq_decoupledDecayCurve_of_isFiniteTrajectory hγ ⟨hτ, le_rfl⟩,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simpa using decay_coord_sq_le_one hγ

private theorem norm_unit_decay :
    ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ∧
      ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  exact ⟨hsq, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])⟩

/-- Starting in `[0, 1] × {0}`, the original infinite-horizon extreme value is `1`. -/
theorem origExtremeValue_decoupledDecayInitPolys_eq_one :
    origExtremeValue decoupledBlowupField (semialgebraicSet decoupledDecayInitPolys) = 1 := by
  refine le_antisymm (by
    rw [origExtremeValue_def]; refine sSup_le ?_; rintro _ ⟨τ, γ, hγ, rfl⟩
    simpa using ENNReal.ofReal_le_ofReal
      (norm_le_one_of_isFiniteTrajectory_decoupledDecay τ γ hγ)) ?_
  simpa [norm_unit_decay.2] using le_origExtremeValue_of_isFiniteTrajectory
    (isFiniteTrajectory_zero_of_mem decoupledBlowupField mem_decayInit_unit)
/-- Starting in `[0, 1] × {0}`, the bounded-cost extreme value is `1 / 2`. -/
theorem boundedCostExtremeValue_decoupledDecayInitPolys_eq_half :
    boundedCostExtremeValue decoupledBlowupField
      (semialgebraicSet decoupledDecayInitPolys) = 1 / 2 := by
  have hbc := (origExtremeValue_attained_iff_boundedCostExtremeValue_attained
    (isFiniteTrajectory_zero_of_mem decoupledBlowupField mem_decayInit_unit)).mp
      (by rw [norm_unit_decay.2, origExtremeValue_decoupledDecayInitPolys_eq_one,
            ENNReal.ofReal_one])
  rw [← hbc, boundedNormCost_def, norm_unit_decay.1]; norm_num
/-- On `homogenizedInitialSet decoupledDecayInitPolys`, `compactExtremeValue` equals `1 / 2`. -/
theorem compactExtremeValue_decoupledDecayInitPolys_eq_half :
    compactExtremeValue decoupledBlowupField
      (homogenizedInitialSet decoupledDecayInitPolys) = 1 / 2 :=
  (compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue decoupledBlowupField
    hasBallConstraint_decoupledDecayInitPolys).trans
    boundedCostExtremeValue_decoupledDecayInitPolys_eq_half

/-- Exact reachability bisection on `[1 / 3, 1]` with `α = 1` for the decaying initial set
converges from both sides to `1 / 2`. -/
theorem bisection_decoupledDecay_convergence :
    let Y₀ := homogenizedInitialSet decoupledDecayInitPolys
    let iter := exactBisectionIter decoupledBlowupField Y₀ 1 (1 / 3) 1
    bisectionSupremum decoupledBlowupField Y₀ 1 (1 / 3) 1 = 1 / 2 ∧
      Monotone (fun j ↦ (iter j).1) ∧ Tendsto (fun j ↦ (iter j).1) atTop (𝓝 (1 / 2)) ∧
      Antitone (fun j ↦ (iter j).2) ∧ Tendsto (fun j ↦ (iter j).2) atTop (𝓝 (1 / 2)) ∧
      ∀ j : ℕ, (iter j).2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
        ∀ (τ : ℝ≥0∞) (y : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsAdmissibleTrajectory (poincareHemisphere 2) Y₀
            (evalPoincarePolyField decoupledBlowupField) τ y →
          ∀ t ∈ timeInterval τ, ‖poincareZ (y t)‖ ^ 2 ≤ (iter j).2 := by
  let Y₀ := homogenizedInitialSet decoupledDecayInitPolys
  obtain ⟨hmono, htend1, hanti, htend2, hsup, hub⟩ :=
    bisection_convergence (homogenizedInitialSet_subset_poincareHemisphere _) zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) le_rfl
      (reachabilityLP_pos_of_lt_extreme (f := decoupledBlowupField) (Y₀ := Y₀) (r := 1 / 3)
        (homogenizedInitialSet_subset_poincareHemisphere _) nonempty_homogenized_decayInit
        zero_lt_one (by rw [compactExtremeValue_decoupledDecayInitPolys_eq_half]; norm_num))
      (reachabilityLP_eq_zero_of_one_le decoupledBlowupField
        (homogenizedInitialSet_subset_poincareHemisphere _) nonempty_homogenized_decayInit
        zero_lt_one le_rfl)
  have hsup_half : bisectionSupremum decoupledBlowupField Y₀ 1 (1 / 3) 1 = 1 / 2 :=
    hsup.trans compactExtremeValue_decoupledDecayInitPolys_eq_half
  rw [hsup_half] at htend1 htend2
  refine ⟨hsup_half, hmono, htend1, hanti, htend2, fun j ↦ ?_⟩
  have hj := hub j; rwa [compactExtremeValue_decoupledDecayInitPolys_eq_half] at hj

/-- Non-constant quadratic benchmark observable `p(x) = x₁² + x₂` on `ℝ²`. -/
noncomputable def decoupledBenchmarkObservable : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
theorem decoupledBenchmarkObservable_def :
    decoupledBenchmarkObservable = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 := by rfl
@[simp] theorem evalEuclid_decoupledBenchmarkObservable (x : EuclideanSpace ℝ (Fin 2)) :
    evalEuclid decoupledBenchmarkObservable x = x 0 ^ 2 + x 1 := by
  rw [decoupledBenchmarkObservable_def, evalEuclid_add, evalEuclid_pow, evalEuclid_X,
    evalEuclid_X]

/-- On the unit ball `R = 1`, `polyBallBound (x₁² + x₂) 1 = 2`. -/
theorem polyBallBound_decoupledBenchmarkObservable_one :
    polyBallBound decoupledBenchmarkObservable 1 = 2 := by
  let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hm_ne : m₀ ≠ m₁ := fun h ↦ by have := DFunLike.congr_fun h 0; simp [m₀, m₁] at this
  have hcoeff : ∀ m, decoupledBenchmarkObservable.coeff m =
      (if m₀ = m then (1 : ℝ) else 0) + (if m₁ = m then 1 else 0) := fun m ↦ by
    have hadd := (MvPolynomial.lcoeff ℝ m).map_add
      (MvPolynomial.monomial m₀ (1 : ℝ)) (MvPolynomial.monomial m₁ (1 : ℝ))
    simp only [MvPolynomial.lcoeff_apply] at hadd
    rw [decoupledBenchmarkObservable_def, MvPolynomial.X_pow_eq_monomial,
      ← pow_one (MvPolynomial.X (1 : Fin 2)), MvPolynomial.X_pow_eq_monomial, hadd,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hsub : decoupledBenchmarkObservable.support ⊆ {m₀, m₁} := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, hcoeff m] at hm
    rw [Finset.mem_insert, Finset.mem_singleton]; by_contra! hc
    exact hm (by simp [hc.1.symm, hc.2.symm])
  rw [polyBallBound_def, Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero, zero_mul]),
    Finset.sum_pair hm_ne, hcoeff m₀, hcoeff m₁]
  simp [hm_ne, hm_ne.symm]; norm_num

/-- Exact extreme value `p⋆ = 1` of `p(x) = x₁² + x₂` along trajectories from `[0, 1] × {0}`. -/
theorem observableExtremeValue_decoupledDecay_eq_one :
    observableExtremeValue decoupledBlowupField (semialgebraicSet decoupledDecayInitPolys)
      decoupledBenchmarkObservable = 1 := by
  apply le_antisymm
  · rw [observableExtremeValue_eq_sSup_isFiniteTrajectory]
    refine csSup_le ⟨1, 0, fun _ ↦ !₂[1, 0],
      isFiniteTrajectory_zero_of_mem decoupledBlowupField mem_decayInit_unit, by simp⟩ ?_
    rintro _ ⟨τ, γ, hγ, rfl⟩
    have hτ := (isFiniteTrajectory_iff.mp hγ).1
    rw [eq_decoupledDecayCurve_of_isFiniteTrajectory hγ ⟨hτ, le_rfl⟩,
      evalEuclid_decoupledBenchmarkObservable]
    simpa using decay_coord_sq_le_one hγ
  · simpa using le_observableExtremeValue_of_isFiniteTrajectory decoupledBenchmarkObservable
      norm_le_one_of_isFiniteTrajectory_decoupledDecay
      (isFiniteTrajectory_zero_of_mem decoupledBlowupField mem_decayInit_unit)

/-- **Intended-Domain Polynomial Observable Bisection Benchmark**: on `R = 1` with `α = 1`, exact
observable reachability bisection for `p(x) = x₁² + x₂` initialized on `[-2, 2]` converges
monotonically from both sides with width `4 / 2^j` to the true extreme value `1`. -/
theorem observableBisection_decoupledDecay_convergence :
    let X₀ := semialgebraicSet decoupledDecayInitPolys
    let iter := observableBisectionIter decoupledBlowupField X₀ decoupledBenchmarkObservable
      1 1 (-2) 2
    Monotone (fun j ↦ (iter j).1) ∧ Antitone (fun j ↦ (iter j).2) ∧
      (∀ j, (iter j).2 - (iter j).1 = 4 / (2 : ℝ) ^ j) ∧
      (∀ j, 0 < observableReachabilityLP decoupledBlowupField X₀ decoupledBenchmarkObservable
          1 1 (iter j).1 ∧ (iter j).1 ≤ 1 ∧ 1 ≤ (iter j).2) ∧
      Tendsto (fun j ↦ (iter j).1) atTop (𝓝 1) ∧ Tendsto (fun j ↦ (iter j).2) atTop (𝓝 1) ∧
      ∀ j τ x, IsAdmissibleTrajectory Set.univ X₀ (evalPolyField decoupledBlowupField) τ x →
        ∀ t ∈ timeInterval τ, evalEuclid decoupledBenchmarkObservable (x t) ≤ (iter j).2 := by
  have hconv := observableBisection_convergence ⟨!₂[1, 0], mem_decayInit_unit⟩
    decoupledBenchmarkObservable (R := 1) (α := 1) zero_lt_one
    norm_le_one_of_isFiniteTrajectory_decoupledDecay
  dsimp only at hconv
  rw [polyBallBound_decoupledBenchmarkObservable_one,
    observableExtremeValue_decoupledDecay_eq_one, show (2 : ℝ) * 2 = 4 by norm_num] at hconv
  exact hconv

end Papers.arxiv_2609_30821
