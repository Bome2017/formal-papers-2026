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

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Van der Pol Oscillator Benchmark and Intended-Domain Bisection Convergence

This module formalizes the Van der Pol oscillator dynamics, its Poincaré compactification and
time-reparameterized polynomial vector field, the homogenized initial set with ball constraint,
strict transient norm growth, global forward existence, and intended-domain convergence of exact
and certified Moment–SOS reachability bisection from Sehnalová and Korda, *Bounding extreme
events in dynamical systems over an infinite time horizon* (`arXiv:2609.30821v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.vanDerPolField`,
  `Papers.arxiv_2609_30821.polyFieldDegree_vanDerPolField`,
  `Papers.arxiv_2609_30821.evalPolyField_vanDerPolField_eq_zero_iff`,
  `Papers.arxiv_2609_30821.existsUnique_globalTrajectory_vanDerPolField`,
  `Papers.arxiv_2609_30821.evalPoincarePolyField_vanDerPolField_poincarePair`
- `Papers.arxiv_2609_30821.vanDerPolInitPoint`, `Papers.arxiv_2609_30821.vanDerPolInitPolys`,
  `Papers.arxiv_2609_30821.hasBallConstraint_vanDerPolInitPolys`,
  `Papers.arxiv_2609_30821.semialgebraicSet_vanDerPolInitPolys`,
  `Papers.arxiv_2609_30821.mem_homogenizedInitialSet_vanDerPolInitPolys_iff`,
  `Papers.arxiv_2609_30821.homogenizedInitialSet_vanDerPolInitPolys_eq_singleton`
- `Papers.arxiv_2609_30821.norm_vanDerPolInitPoint`,
  `Papers.arxiv_2609_30821.boundedNormCost_vanDerPolInitPoint`,
  `Papers.arxiv_2609_30821.exists_strictGrowth_vanDerPolInitPoint`,
  `Papers.arxiv_2609_30821.one_third_lt_boundedCostExtremeValue_vanDerPol`,
  `Papers.arxiv_2609_30821.one_third_lt_compactExtremeValue_vanDerPol`
- `Papers.arxiv_2609_30821.vanDerPol_bisection_convergence`,
  `Papers.arxiv_2609_30821.vanDerPol_momentSOSOuterUpperBound_zero_soundness`

## Source correspondence

- `main_submitted.tex`, Section 2.1, Example 3 (lines 255–269):
  Van der Pol oscillator equations and trajectory starting from `x(0) = (1 / 2, 1 / 2)`.
- `main_submitted.tex`, Section 6, Example 5 (`\label{ex:vdp}`,
  lines 1626–1659): Van der Pol equations (lines 1629–1632), compactified time-reparameterized
  vector field `f_p` (lines 1635–1638), homogenized initial set `\mathcal{Y}_0` with ball
  constraint `x₁² + x₂² ≤ 1 / 2` (lines 1639–1640), initial bisection interval `[1 / 3, 1]` with
  `α = 1` (line 1641), and certified original-coordinate bound recovery (lines 1641–1656).

## Formalization Notes

None.
-/

public section

open Filter Function MvPolynomial Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Van der Pol Polynomial Vector Field and Compactified Dynamics -/

/-- Planar cubic polynomial vector field of the Van der Pol oscillator:
`f₁(x₁, x₂) = x₂` and `f₂(x₁, x₂) = -x₁ + (1 - x₁²) x₂`. -/
noncomputable def vanDerPolField : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 1, -MvPolynomial.X 0 + (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1]

theorem vanDerPolField_def :
    vanDerPolField =
      ![MvPolynomial.X 1, -MvPolynomial.X 0 + (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1] := by
  rfl
@[simp] theorem vanDerPolField_zero : vanDerPolField 0 = MvPolynomial.X 1 := by rfl
@[simp] theorem vanDerPolField_one :
    vanDerPolField 1 = -MvPolynomial.X 0 + (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1 := by rfl
@[simp] theorem evalPolyField_vanDerPolField_zero (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField vanDerPolField x 0 = x 1 := by simp [evalPolyField_apply]
@[simp] theorem evalPolyField_vanDerPolField_one (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField vanDerPolField x 1 = -x 0 + (1 - x 0 ^ 2) * x 1 := by simp [evalPolyField_apply]

/-- The Van der Pol polynomial vector field has effective polynomial degree `3`. -/
theorem polyFieldDegree_vanDerPolField : polyFieldDegree vanDerPolField = 3 := by
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℝ 0
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℝ 1
  have hdeg0 : (vanDerPolField 0).totalDegree = 1 := by
    rw [vanDerPolField_zero]; exact hx1.totalDegree fun h ↦ by
      have hev := congrArg (fun p ↦ evalEuclid p !₂[0, 1]) h; simp at hev
  let top : MvPolynomial (Fin 2) ℝ := -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)
  let rest : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 0 + MvPolynomial.X 1
  have hsplit : vanDerPolField 1 = top + rest := by
    rw [vanDerPolField_one]; dsimp [top, rest]; ring
  have htop_deg : top.totalDegree = 3 :=
    (((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).mul hx1).neg).totalDegree fun h ↦ by
      have hev := congrArg (fun p ↦ evalEuclid p !₂[1, 1]) h; simp at hev
  have hrest : rest.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hx0.neg.totalDegree_le hx1.totalDegree_le)
  have hneg_rest : (-rest).totalDegree ≤ 1 := by
    rw [show -rest = MvPolynomial.X 0 + -MvPolynomial.X 1 by dsimp [rest]; ring]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le hx0.totalDegree_le hx1.neg.totalDegree_le)
  have hdeg1_le : (vanDerPolField 1).totalDegree ≤ 3 := by
    rw [hsplit]; exact (MvPolynomial.totalDegree_add _ _).trans (by omega)
  have hdeg1_ge : 3 ≤ (vanDerPolField 1).totalDegree := by
    have h := MvPolynomial.totalDegree_add (vanDerPolField 1) (-rest)
    rw [show vanDerPolField 1 + -rest = top by rw [hsplit]; ring, htop_deg] at h; omega
  have hdeg1 : (vanDerPolField 1).totalDegree = 3 := le_antisymm hdeg1_le hdeg1_ge
  rw [polyFieldDegree_def]
  have hle : (Finset.univ.sup fun i ↦ (vanDerPolField i).totalDegree) ≤ 3 :=
    Finset.sup_le fun i _ ↦ by
      fin_cases i
      · exact (Fin.zero_eta ▸ hdeg0).le.trans (by decide)
      · exact Fin.mk_one ▸ hdeg1.le
  have hge : 3 ≤ Finset.univ.sup fun i ↦ (vanDerPolField i).totalDegree :=
    hdeg1 ▸ Finset.le_sup (f := fun i ↦ (vanDerPolField i).totalDegree) (Finset.mem_univ 1)
  omega

/-- The origin is the unique equilibrium of the Van der Pol vector field on `ℝ²`. -/
theorem evalPolyField_vanDerPolField_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField vanDerPolField x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; ext i; fin_cases i <;> simp⟩
  have h0 : evalPolyField vanDerPolField x 0 = 0 := by rw [hx]; simp
  have h1 : evalPolyField vanDerPolField x 1 = 0 := by rw [hx]; simp
  rw [evalPolyField_vanDerPolField_zero] at h0
  rw [evalPolyField_vanDerPolField_one, h0, mul_zero, add_zero, neg_eq_zero] at h1
  ext i; fin_cases i <;> simp [h0, h1]

private lemma eq_of_continuous_of_ne_zero {E : Type*} [TopologicalSpace E] [T2Space E]
    {L R : ℝ → E} (hL : Continuous L) (hR : Continuous R) (hne : ∀ w : ℝ, w ≠ 0 → L w = R w)
    (w : ℝ) : L w = R w := by
  rcases ne_or_eq w 0 with hw | rfl
  · exact hne w hw
  · let seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    have hseq : Tendsto seq atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have htL : Tendsto (L ∘ seq) atTop (𝓝 (L 0)) := (hL.tendsto 0).comp hseq
    have heq : L ∘ seq = R ∘ seq := funext fun k ↦ hne (seq k) (by dsimp [seq]; positivity)
    rw [heq] at htL
    exact tendsto_nhds_unique htL ((hR.tendsto 0).comp hseq)

/-- Full coordinate representation of the compactified time-reparameterized Van der Pol polynomial
vector field `evalPoincarePolyField vanDerPolField` at `poincarePair !₂[z₁, z₂] w`. -/
theorem evalPoincarePolyField_vanDerPolField_poincarePair (z₁ z₂ w : ℝ) :
    evalPoincarePolyField vanDerPolField (poincarePair !₂[z₁, z₂] w) =
      poincarePair
        !₂[z₂ * (-z₂ * w ^ 2 * z₁ + w ^ 2 + z₂ * z₁ ^ 3),
          -w ^ 2 * z₁ - w ^ 2 * z₂ ^ 3 + w ^ 2 * z₂ + z₁ ^ 2 * z₂ ^ 3 - z₁ ^ 2 * z₂]
        (-w * z₂ ^ 2 * (w ^ 2 - z₁ ^ 2)) := by
  let L : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ evalPoincarePolyField vanDerPolField (poincarePair !₂[z₁, z₂] u)
  let R : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ poincarePair
    !₂[z₂ * (-z₂ * u ^ 2 * z₁ + u ^ 2 + z₂ * z₁ ^ 3),
      -u ^ 2 * z₁ - u ^ 2 * z₂ ^ 3 + u ^ 2 * z₂ + z₁ ^ 2 * z₂ ^ 3 - z₁ ^ 2 * z₂]
    (-u * z₂ ^ 2 * (u ^ 2 - z₁ ^ 2))
  have hL : Continuous L := by
    have hf : Continuous (evalPoincarePolyField vanDerPolField) := by
      rw [funext (evalPoincarePolyField_def vanDerPolField)]
      exact continuous_evalPolyField (poincarePolyField vanDerPolField)
    exact hf.comp (Continuous.poincarePair continuous_const continuous_id)
  have hR : Continuous R := by
    refine Continuous.poincarePair
      ((contDiff_piLp' (𝕜 := ℝ) (n := (⊤ : ℕ∞)) 2 fun i ↦ ?_).continuous) (by fun_prop)
    fin_cases i
    · simp only [neg_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
    · simp only [neg_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  refine eq_of_continuous_of_ne_zero (L := L) (R := R) hL hR (fun u hu ↦ ?_) w
  dsimp only [L, R]
  rw [← poincarePair_poincareZ_poincareW
    (evalPoincarePolyField vanDerPolField (poincarePair !₂[z₁, z₂] u))]
  congr 1
  · ext i
    have hz := poincareZ_evalPoincarePolyField_apply_of_poincareW_ne_zero vanDerPolField
      (y := poincarePair !₂[z₁, z₂] u) (by simpa using hu) i
    rw [poincareW_poincarePair, poincareZ_poincarePair, polyFieldDegree_vanDerPolField,
      Fin.sum_univ_two] at hz
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, vanDerPolField_zero, vanDerPolField_one,
        evalEuclid_X, evalEuclid_add, evalEuclid_neg, evalEuclid_mul, evalEuclid_sub,
        evalEuclid_one, evalEuclid_pow, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hz ⊢
       rw [hz]; field_simp [hu]; ring)
  · have hw := poincareW_evalPoincarePolyField_of_poincareW_ne_zero vanDerPolField
      (y := poincarePair !₂[z₁, z₂] u) (by simpa using hu)
    rw [poincareW_poincarePair, poincareZ_poincarePair, polyFieldDegree_vanDerPolField,
      Fin.sum_univ_two] at hw
    simp only [vanDerPolField_zero, vanDerPolField_one, evalEuclid_X, evalEuclid_add,
      evalEuclid_neg, evalEuclid_mul, evalEuclid_sub, evalEuclid_one, evalEuclid_pow,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hw
    rw [hw]; field_simp [hu]; ring

/-- First coordinate `\dot z_1` of the compactified time-reparameterized Van der Pol field. -/
@[simp] theorem evalPoincarePolyField_vanDerPolField_zero (z₁ z₂ w : ℝ) :
    evalPoincarePolyField vanDerPolField (poincarePair !₂[z₁, z₂] w) 0 =
      z₂ * (-z₂ * w ^ 2 * z₁ + w ^ 2 + z₂ * z₁ ^ 3) := by
  rw [evalPoincarePolyField_vanDerPolField_poincarePair]; exact poincarePair_ofLp_castSucc _ _ 0

/-- Second coordinate `\dot z_2` of the compactified time-reparameterized Van der Pol field. -/
@[simp] theorem evalPoincarePolyField_vanDerPolField_one (z₁ z₂ w : ℝ) :
    evalPoincarePolyField vanDerPolField (poincarePair !₂[z₁, z₂] w) 1 =
      -w ^ 2 * z₁ - w ^ 2 * z₂ ^ 3 + w ^ 2 * z₂ + z₁ ^ 2 * z₂ ^ 3 - z₁ ^ 2 * z₂ := by
  rw [evalPoincarePolyField_vanDerPolField_poincarePair]; exact poincarePair_ofLp_castSucc _ _ 1

/-- Third coordinate `\dot w` of the compactified time-reparameterized Van der Pol field. -/
@[simp] theorem evalPoincarePolyField_vanDerPolField_two (z₁ z₂ w : ℝ) :
    evalPoincarePolyField vanDerPolField (poincarePair !₂[z₁, z₂] w) 2 =
      -w * z₂ ^ 2 * (w ^ 2 - z₁ ^ 2) := by
  rw [evalPoincarePolyField_vanDerPolField_poincarePair]; exact poincarePair_ofLp_last _ _

private theorem hasDerivAt_coord {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hγ : HasDerivAt γ v t) (i : Fin n) :
    HasDerivAt (fun r ↦ γ r i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

/-- Instantaneous derivative `d/dt ‖γ(t)‖² = 2 γ₂(t)² (1 - γ₁(t)²)` along any differentiable
curve solving the Van der Pol system at time `t`. -/
theorem hasDerivAt_norm_sq_of_vanDerPolField {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : HasDerivAt γ (evalPolyField vanDerPolField (γ t)) t) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2)) t := by
  have h0 : HasDerivAt (fun s ↦ γ s 0) (γ t 1) t := by simpa using hasDerivAt_coord hγ 0
  have h1 : HasDerivAt (fun s ↦ γ s 1) (-γ t 0 + (1 - (γ t 0) ^ 2) * γ t 1) t := by
    simpa using hasDerivAt_coord hγ 1
  rw [show (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ γ s 0 * γ s 0 + γ s 1 * γ s 1 by
    ext s; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq, sq]]
  exact ((h0.mul h0).add (h1.mul h1)).congr_deriv (by ring)

/-- Every initial state `x₀ ∈ ℝ²` of the Van der Pol oscillator admits a unique global forward
`C¹` trajectory on `[0, ∞)` satisfying `‖γ(t)‖² ≤ ‖x₀‖² e^{2 t}` (no finite-time blow-up),
together with an open neighborhood `J` of `0` on which `γ` is two-sided differentiable. -/
theorem existsUnique_globalTrajectory_vanDerPolField (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsOpen J ∧ (0 : ℝ) ∈ J ∧ Set.Ici (0 : ℝ) ⊆ J ∧ ContDiffOn ℝ 1 γ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, HasDerivAt γ (evalPolyField vanDerPolField (γ t)) t) ∧
      (∀ t ≥ 0, ‖γ t‖ ^ 2 ≤ ‖x₀‖ ^ 2 * Real.exp (2 * t)) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2), δ 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt δ (evalPolyField vanDerPolField (δ t)) (Set.Ici 0) t) →
        EqOn δ γ (Set.Ici 0) := by
  have hv : ContDiffOn ℝ 1 (evalPolyField vanDerPolField) Set.univ :=
    (contDiff_evalPolyField vanDerPolField).contDiffOn.of_le (by simp)
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (Set.mem_univ x₀)
  have hdiff : DifferentiableOn ℝ γ J := fun t ht ↦
    (hγ_sol t ht).2.differentiableAt.differentiableWithinAt
  have hC1_J : ContDiffOn ℝ 1 γ J := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    exact ⟨hdiff, by simp, contDiffOn_zero.mpr <|
      ((continuous_evalPolyField vanDerPolField).comp_continuousOn hdiff.continuousOn).congr
        fun t ht ↦ (hγ_sol t ht).2.deriv⟩
  let φ : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ 2 * Real.exp (-2 * s)
  have hφ_deriv : ∀ s ∈ J, HasDerivAt φ
      (-2 * Real.exp (-2 * s) * ((γ s 0) ^ 2 + (γ s 0) ^ 2 * (γ s 1) ^ 2)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (Real.exp (-2 * s) * (-2)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2)).exp
    refine ((hasDerivAt_norm_sq_of_vanDerPolField (hγ_sol s hs).2).mul hexp).congr_deriv ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hbound_J : ∀ t ∈ J, 0 ≤ t → ‖γ t‖ ^ 2 ≤ ‖x₀‖ ^ 2 * Real.exp (2 * t) := fun t ht ht0 ↦ by
    have hsub : Set.Icc 0 t ⊆ J := hJ_ord.out h0J ht
    have hanti : AntitoneOn φ (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hφ_deriv s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hφ_deriv s (hsub (Set.Ioo_subset_Icc_self hs)))
            |>.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hφ_deriv s (hsub (Set.Ioo_subset_Icc_self hs))).deriv]
          nlinarith [Real.exp_pos (-2 * s), sq_nonneg (γ s 0), sq_nonneg (γ s 0 * γ s 1)])
    have hle : φ t ≤ ‖x₀‖ ^ 2 := by simpa [φ, hγ0] using hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    calc ‖γ t‖ ^ 2 = φ t * Real.exp (2 * t) := by
          dsimp [φ]
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ ‖x₀‖ ^ 2 * Real.exp (2 * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    have hbdd : BddAbove J := by
      by_contra hunb; apply hnot; intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
      exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hb_pos : 0 < sSup J :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    let R := Real.sqrt (‖x₀‖ ^ 2 * Real.exp (2 * sSup J))
    have hesc :=
      hescape hbdd (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (Set.subset_univ _)
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos) hesc).exists
    obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht_Ioo.2
    refine ht_notK (mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le
      ((hbound_J t (hJ_ord.out h0J hs ⟨ht_Ioo.1.le, hts.le⟩) ht_Ioo.1.le).trans ?_)))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht_Ioo.2])) (sq_nonneg _)
  exact ⟨J, γ, hJ_open, h0J, hIci_sub, hC1_J, hγ0, fun t ht ↦ (hγ_sol t ht).2,
    fun t ht ↦ hbound_J t (hIci_sub ht) ht, fun δ hδ0 hδ_deriv ↦
      ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv (fun t ht ↦ ⟨Set.mem_univ _, hδ_deriv t ht⟩)
        (fun t ht ↦ ⟨Set.mem_univ _, (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
        (hδ0.trans hγ0.symm)⟩

/-! ### Part 2: Initial Set, Ball Constraint, Homogenized Initial Set, and Transient Growth -/

/-- Benchmark initial state `x₀ = (1 / 2, 1 / 2)` for the Van der Pol oscillator. -/
noncomputable def vanDerPolInitPoint : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]

theorem vanDerPolInitPoint_def : vanDerPolInitPoint = !₂[(1 / 2 : ℝ), 1 / 2] := by rfl
@[simp] theorem vanDerPolInitPoint_zero : vanDerPolInitPoint 0 = 1 / 2 := by rfl
@[simp] theorem vanDerPolInitPoint_one : vanDerPolInitPoint 1 = 1 / 2 := by rfl

/-- The benchmark initial state `(1 / 2, 1 / 2)` is not an equilibrium of `vanDerPolField`. -/
theorem evalPolyField_vanDerPolField_initPoint_ne_zero :
    evalPolyField vanDerPolField vanDerPolInitPoint ≠ 0 := by
  rw [Ne, evalPolyField_vanDerPolField_eq_zero_iff]; intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0

/-- Five-polynomial family cutting out the singleton initial set `{(1 / 2, 1 / 2)}` together with
the ball constraint `1 / 2 - (x₁² + x₂²) ≥ 0`. -/
noncomputable def vanDerPolInitPolys : Fin 5 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0 - MvPolynomial.C (1 / 2), MvPolynomial.C (1 / 2) - MvPolynomial.X 0,
    MvPolynomial.X 1 - MvPolynomial.C (1 / 2), MvPolynomial.C (1 / 2) - MvPolynomial.X 1,
    MvPolynomial.C (1 / 2) - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)]

theorem vanDerPolInitPolys_def :
    vanDerPolInitPolys =
      ![MvPolynomial.X 0 - MvPolynomial.C (1 / 2), MvPolynomial.C (1 / 2) - MvPolynomial.X 0,
        MvPolynomial.X 1 - MvPolynomial.C (1 / 2), MvPolynomial.C (1 / 2) - MvPolynomial.X 1,
        MvPolynomial.C (1 / 2) - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)] := by rfl
@[simp] theorem vanDerPolInitPolys_zero :
    vanDerPolInitPolys 0 = MvPolynomial.X 0 - MvPolynomial.C (1 / 2) := by rfl
@[simp] theorem vanDerPolInitPolys_one :
    vanDerPolInitPolys 1 = MvPolynomial.C (1 / 2) - MvPolynomial.X 0 := by rfl
@[simp] theorem vanDerPolInitPolys_two :
    vanDerPolInitPolys 2 = MvPolynomial.X 1 - MvPolynomial.C (1 / 2) := by rfl
@[simp] theorem vanDerPolInitPolys_three :
    vanDerPolInitPolys 3 = MvPolynomial.C (1 / 2) - MvPolynomial.X 1 := by rfl
@[simp] theorem vanDerPolInitPolys_four :
    vanDerPolInitPolys 4 =
      MvPolynomial.C (1 / 2) - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by rfl

/-- The defining family `vanDerPolInitPolys` satisfies `HasBallConstraint` with `K = 1 / 2`. -/
theorem hasBallConstraint_vanDerPolInitPolys : HasBallConstraint vanDerPolInitPolys (1 / 2) :=
  hasBallConstraint_iff.mpr ⟨4, by rw [vanDerPolInitPolys_four, Fin.sum_univ_two]⟩

/-- The semialgebraic set defined by `vanDerPolInitPolys` is `{vanDerPolInitPoint}`. -/
theorem semialgebraicSet_vanDerPolInitPolys :
    semialgebraicSet vanDerPolInitPolys = {vanDerPolInitPoint} := by
  ext x; rw [mem_semialgebraicSet_iff, Set.mem_singleton_iff]; constructor
  · intro hx
    have h0 : 0 ≤ x 0 - 1 / 2 := by simpa using hx 0
    have h1 : 0 ≤ 1 / 2 - x 0 := by simpa using hx 1
    have h2 : 0 ≤ x 1 - 1 / 2 := by simpa using hx 2
    have h3 : 0 ≤ 1 / 2 - x 1 := by simpa using hx 3
    ext i
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, vanDerPolInitPoint_zero, vanDerPolInitPoint_one]
       linarith)
  · rintro rfl i
    fin_cases i <;>
      norm_num [vanDerPolInitPolys_zero, vanDerPolInitPolys_one, vanDerPolInitPolys_two,
        vanDerPolInitPolys_three, vanDerPolInitPolys_four, evalEuclid_sub, evalEuclid_add,
        evalEuclid_pow, evalEuclid_C, evalEuclid_X]

/-- Nonemptiness of `semialgebraicSet vanDerPolInitPolys`. -/
theorem nonempty_semialgebraicSet_vanDerPolInitPolys :
    (semialgebraicSet vanDerPolInitPolys).Nonempty := by
  rw [semialgebraicSet_vanDerPolInitPolys]; exact Set.singleton_nonempty vanDerPolInitPoint

/-- The homogenized initial set `homogenizedInitialSet vanDerPolInitPolys` on the Poincaré
hemisphere equals the singleton `{poincareLift vanDerPolInitPoint}`. -/
theorem homogenizedInitialSet_vanDerPolInitPolys_eq_singleton :
    homogenizedInitialSet vanDerPolInitPolys = {poincareLift vanDerPolInitPoint} := by
  rw [← poincareInitialLift_eq_homogenizedInitialSet hasBallConstraint_vanDerPolInitPolys,
    semialgebraicSet_vanDerPolInitPolys, poincareInitialLift_def, Set.image_singleton]

/-- Nonemptiness of `homogenizedInitialSet vanDerPolInitPolys`. -/
theorem nonempty_homogenizedInitialSet_vanDerPolInitPolys :
    (homogenizedInitialSet vanDerPolInitPolys).Nonempty := by
  rw [homogenizedInitialSet_vanDerPolInitPolys_eq_singleton]; exact Set.singleton_nonempty _

/-- Explicit coordinate characterization of `homogenizedInitialSet vanDerPolInitPolys`:
`y ∈ ℬ` satisfies `z₁ - w / 2 = 0`, `z₂ - w / 2 = 0`, and `z₁² + z₂² ≤ w² / 2`. -/
theorem mem_homogenizedInitialSet_vanDerPolInitPolys_iff (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ homogenizedInitialSet vanDerPolInitPolys ↔
      y ∈ poincareHemisphere 2 ∧ y 0 - poincareW y / 2 = 0 ∧ y 1 - poincareW y / 2 = 0 ∧
        y 0 ^ 2 + y 1 ^ 2 ≤ poincareW y ^ 2 / 2 := by
  rw [homogenizedInitialSet_vanDerPolInitPolys_eq_singleton, Set.mem_singleton_iff]; constructor
  · rintro rfl
    have hz : ∀ i : Fin 2, poincareLift vanDerPolInitPoint (Fin.castSucc i) =
        poincareW (poincareLift vanDerPolInitPoint) / 2 := fun i ↦ by
      have h := congrFun (poincareZ_ofLp (poincareLift vanDerPolInitPoint)) i
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, poincareZ_poincareLift, PiLp.smul_apply,
          smul_eq_mul, vanDerPolInitPoint_zero, vanDerPolInitPoint_one, poincareW_poincareLift]
          at h ⊢
         linarith)
    have hz0 : poincareLift vanDerPolInitPoint 0 =
        poincareW (poincareLift vanDerPolInitPoint) / 2 := hz 0
    have hz1 : poincareLift vanDerPolInitPoint 1 =
        poincareW (poincareLift vanDerPolInitPoint) / 2 := hz 1
    exact ⟨poincareLift_mem_poincareHemisphere _, by linarith, by linarith,
      by rw [hz0, hz1]; linarith⟩
  · rintro ⟨hy, hz0, hz1, -⟩
    have hy_hem := mem_poincareHemisphere_iff.mp hy
    have hw_pos : 0 < poincareW y := lt_of_le_of_ne hy_hem.2 fun hw0 ↦ by
      have hsum := norm_sq_poincareZ_add_poincareW_sq y
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsum
      simp only [poincareZ_ofLp, Fin.castSucc_zero, Fin.castSucc_one, ← hw0, hy_hem.1] at hsum
      nlinarith
    have hx_eq : (poincareW y)⁻¹ • poincareZ y = vanDerPolInitPoint := by
      ext i; fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
          vanDerPolInitPoint_zero, vanDerPolInitPoint_one]
         rw [congrFun (poincareZ_ofLp y) _, show y _ = poincareW y / 2 by
           first | exact eq_of_sub_eq_zero hz0 | exact eq_of_sub_eq_zero hz1]
         field_simp [hw_pos.ne'])
    rw [← poincareLift_inv_poincareW_smul_poincareZ hy hw_pos, hx_eq]

/-- Squared Euclidean norm `‖(1 / 2, 1 / 2)‖² = 1 / 2` of the benchmark initial state. -/
theorem norm_sq_vanDerPolInitPoint : ‖vanDerPolInitPoint‖ ^ 2 = 1 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [vanDerPolInitPoint_zero, vanDerPolInitPoint_one]

/-- Euclidean norm `‖(1 / 2, 1 / 2)‖ = √2 / 2` of the benchmark initial state. -/
theorem norm_vanDerPolInitPoint : ‖vanDerPolInitPoint‖ = Real.sqrt 2 / 2 :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [norm_sq_vanDerPolInitPoint, div_pow, Real.sq_sqrt (by positivity)]; norm_num

/-- Bounded norm cost `boundedNormCost (1 / 2, 1 / 2) = 1 / 3` at the benchmark initial state. -/
theorem boundedNormCost_vanDerPolInitPoint : boundedNormCost vanDerPolInitPoint = 1 / 3 := by
  rw [boundedNormCost_def, norm_sq_vanDerPolInitPoint]; norm_num

/-- Squared lifted spatial norm `‖poincareZ (poincareLift (1 / 2, 1 / 2))‖² = 1 / 3`. -/
theorem norm_sq_poincareZ_poincareLift_vanDerPolInitPoint :
    ‖poincareZ (poincareLift vanDerPolInitPoint)‖ ^ 2 = 1 / 3 := by
  rw [norm_sq_poincareZ_poincareLift, boundedNormCost_vanDerPolInitPoint]

/-- Every `y ∈ homogenizedInitialSet vanDerPolInitPolys` satisfies `‖poincareZ y‖² = 1 / 3`. -/
theorem norm_sq_poincareZ_of_mem_homogenizedInitialSet_vanDerPol {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ homogenizedInitialSet vanDerPolInitPolys) : ‖poincareZ y‖ ^ 2 = 1 / 3 := by
  rw [homogenizedInitialSet_vanDerPolInitPolys_eq_singleton, Set.mem_singleton_iff] at hy
  rw [hy, norm_sq_poincareZ_poincareLift_vanDerPolInitPoint]

/-- Strict transient growth from `vanDerPolInitPoint`: along the unique trajectory `γ` starting at
`(1 / 2, 1 / 2)`, `deriv (fun t ↦ ‖γ t‖ ^ 2) 0 = 3 / 8` and there exists `τ > 0` such that `γ` is
a feasible finite trajectory on `[0, τ]` with `√2 / 2 < ‖γ τ‖` and
`1 / 3 < boundedNormCost (γ τ)`. -/
theorem exists_strictGrowth_vanDerPolInitPoint :
    ∃ (τ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < τ ∧ γ 0 = vanDerPolInitPoint ∧ HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) (3 / 8) 0 ∧
      deriv (fun t ↦ ‖γ t‖ ^ 2) 0 = 3 / 8 ∧
      IsFiniteTrajectory vanDerPolField (semialgebraicSet vanDerPolInitPolys) τ γ ∧
      Real.sqrt 2 / 2 < ‖γ τ‖ ∧ 1 / 3 < boundedNormCost (γ τ) := by
  obtain ⟨J, γ, _, h0J, hIci_sub, hC1_J, hγ0, hγ_sol, -, -⟩ :=
    existsUnique_globalTrajectory_vanDerPolField vanDerPolInitPoint
  have hd_norm : ∀ t ∈ J,
      HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2)) t :=
    fun t ht ↦ hasDerivAt_norm_sq_of_vanDerPolField (hγ_sol t ht)
  have hd0 : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (3 / 8) 0 := (hd_norm 0 h0J).congr_deriv <| by
    rw [hγ0, vanDerPolInitPoint_zero, vanDerPolInitPoint_one]; norm_num
  let rate : ℝ → ℝ := fun s ↦ 2 * (γ s 1) ^ 2 * (1 - (γ s 0) ^ 2)
  have hrate_cont : ContinuousAt rate 0 :=
    ((continuousAt_const.mul (((hasDerivAt_coord (hγ_sol 0 h0J) 1).continuousAt).pow 2)).mul
      (continuousAt_const.sub (((hasDerivAt_coord (hγ_sol 0 h0J) 0).continuousAt).pow 2)))
  have hrate0 : 0 < rate 0 := by
    dsimp [rate]; rw [hγ0, vanDerPolInitPoint_zero, vanDerPolInitPoint_one]; norm_num
  obtain ⟨δ, hδ_pos, hδ_pos_rate⟩ :=
    Metric.mem_nhds_iff.mp (hrate_cont.eventually (lt_mem_nhds hrate0))
  let τ : ℝ := δ / 2
  have hτ_pos : 0 < τ := half_pos hδ_pos
  have hmono : StrictMonoOn (fun s ↦ ‖γ s‖ ^ 2) (Set.Icc 0 τ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 τ)
      (fun s hs ↦ (hd_norm s (hIci_sub hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hd_norm s (hIci_sub hs.1.le)).deriv]
        refine hδ_pos_rate ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
        dsimp [τ] at hs; linarith [hs.2])
  have hlt := hmono ⟨le_rfl, hτ_pos.le⟩ ⟨hτ_pos.le, le_rfl⟩ hτ_pos
  dsimp only at hlt; rw [hγ0] at hlt
  have hnorm_lt : ‖vanDerPolInitPoint‖ < ‖γ τ‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  have htraj : IsFiniteTrajectory vanDerPolField (semialgebraicSet vanDerPolInitPolys) τ γ := by
    rw [isFiniteTrajectory_iff, semialgebraicSet_vanDerPolInitPolys, Set.mem_singleton_iff]
    exact ⟨hτ_pos.le, hC1_J.mono (Set.Icc_subset_Ici_self.trans hIci_sub), hγ0,
      fun s hs ↦ (hγ_sol s (hIci_sub hs.1)).hasDerivWithinAt⟩
  exact ⟨τ, γ, hτ_pos, hγ0, hd0, hd0.deriv, htraj, norm_vanDerPolInitPoint ▸ hnorm_lt, by
    rw [← boundedNormCost_vanDerPolInitPoint, boundedNormCost_lt_iff_norm_lt]; exact hnorm_lt⟩

/-- The bounded-cost extreme value from `(1 / 2, 1 / 2)` strictly exceeds `1 / 3`. -/
theorem one_third_lt_boundedCostExtremeValue_vanDerPol :
    1 / 3 < boundedCostExtremeValue vanDerPolField (semialgebraicSet vanDerPolInitPolys) := by
  obtain ⟨_, _, -, -, -, -, htraj, -, hcost_gt⟩ := exists_strictGrowth_vanDerPolInitPoint
  exact hcost_gt.trans_le (le_boundedCostExtremeValue_of_isFiniteTrajectory htraj)

/-- The compactified extreme value on `homogenizedInitialSet vanDerPolInitPolys` strictly exceeds
`1 / 3`. -/
theorem one_third_lt_compactExtremeValue_vanDerPol :
    1 / 3 < compactExtremeValue vanDerPolField (homogenizedInitialSet vanDerPolInitPolys) := by
  rw [compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue vanDerPolField
    hasBallConstraint_vanDerPolInitPolys]
  exact one_third_lt_boundedCostExtremeValue_vanDerPol

/-- The original Euclidean-norm extreme value from `(1 / 2, 1 / 2)` strictly exceeds `√2 / 2`. -/
theorem sqrt_two_div_two_lt_origExtremeValue_vanDerPol :
    ENNReal.ofReal (Real.sqrt 2 / 2) <
      origExtremeValue vanDerPolField (semialgebraicSet vanDerPolInitPolys) := by
  obtain ⟨_, _, -, -, -, -, htraj, hnorm_gt, -⟩ := exists_strictGrowth_vanDerPolInitPoint
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hnorm_gt)).mpr hnorm_gt)
    (le_origExtremeValue_of_isFiniteTrajectory htraj)

/-! ### Part 3: Intended-Domain Joint Non-Vacuity of Bisection Convergence -/

/-- Strictly positive reachability LP value `0 < β(1 / 3)` for every discount rate `α > 0`. -/
theorem reachabilityLP_pos_vanDerPol_one_third {α : ℝ} (hα : 0 < α) :
    0 < reachabilityLP vanDerPolField (homogenizedInitialSet vanDerPolInitPolys) α (1 / 3) := by
  have hy₀ : poincareLift vanDerPolInitPoint ∈ homogenizedInitialSet vanDerPolInitPolys := by
    rw [homogenizedInitialSet_vanDerPolInitPolys_eq_singleton]; exact Set.mem_singleton _
  rw [← norm_sq_poincareZ_poincareLift_vanDerPolInitPoint]
  exact reachabilityLP_pos_of_mem_init
    (homogenizedInitialSet_subset_poincareHemisphere vanDerPolInitPolys) hy₀ hα
    (by rw [norm_sq_poincareZ_poincareLift_vanDerPolInitPoint]; norm_num) (Or.inr (by decide))

/-- Vanishing reachability LP value `β(1) = 0` for every discount rate `α > 0`. -/
theorem reachabilityLP_eq_zero_vanDerPol_one {α : ℝ} (hα : 0 < α) :
    reachabilityLP vanDerPolField (homogenizedInitialSet vanDerPolInitPolys) α 1 = 0 :=
  reachabilityLP_eq_zero_of_one_le vanDerPolField
    (homogenizedInitialSet_subset_poincareHemisphere vanDerPolInitPolys)
    nonempty_homogenizedInitialSet_vanDerPolInitPolys hα le_rfl

/-- **Intended-Domain Exact Bisection Convergence for the Van der Pol Oscillator**: with
`f = vanDerPolField`, `Y₀ = homogenizedInitialSet vanDerPolInitPolys`, `α = 1`, `rLow = 1 / 3`,
and `rHigh = 1`, `exactBisectionIter` converges monotonically from `[1 / 3, 1]` to
`bisectionSupremum = compactExtremeValue = boundedCostExtremeValue ∈ (1 / 3, 1]`, and every upper
iterate bounds `‖poincareZ (y t)‖²` along all admissible compactified trajectories. -/
theorem vanDerPol_bisection_convergence :
    let Y₀ := homogenizedInitialSet vanDerPolInitPolys
    let X₀ := semialgebraicSet vanDerPolInitPolys
    Monotone (fun j ↦ (exactBisectionIter vanDerPolField Y₀ 1 (1 / 3) 1 j).1) ∧
      Tendsto (fun j ↦ (exactBisectionIter vanDerPolField Y₀ 1 (1 / 3) 1 j).1) atTop
        (𝓝 (bisectionSupremum vanDerPolField Y₀ 1 (1 / 3) 1)) ∧
      Antitone (fun j ↦ (exactBisectionIter vanDerPolField Y₀ 1 (1 / 3) 1 j).2) ∧
      Tendsto (fun j ↦ (exactBisectionIter vanDerPolField Y₀ 1 (1 / 3) 1 j).2) atTop
        (𝓝 (bisectionSupremum vanDerPolField Y₀ 1 (1 / 3) 1)) ∧
      bisectionSupremum vanDerPolField Y₀ 1 (1 / 3) 1 = compactExtremeValue vanDerPolField Y₀ ∧
      compactExtremeValue vanDerPolField Y₀ = boundedCostExtremeValue vanDerPolField X₀ ∧
      boundedCostExtremeValue vanDerPolField X₀ ∈ Set.Ioc (1 / 3) 1 ∧
      ∀ j : ℕ,
        (exactBisectionIter vanDerPolField Y₀ 1 (1 / 3) 1 j).2 ∈
          Set.Icc (compactExtremeValue vanDerPolField Y₀) 1 ∧
        ∀ (τ : ℝ≥0∞) (y : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsAdmissibleTrajectory (poincareHemisphere 2) Y₀
            (evalPoincarePolyField vanDerPolField) τ y →
          ∀ t ∈ timeInterval τ,
            ‖poincareZ (y t)‖ ^ 2 ≤ (exactBisectionIter vanDerPolField Y₀ 1 (1 / 3) 1 j).2 := by
  have hconv := bisection_convergence (f := vanDerPolField)
    (homogenizedInitialSet_subset_poincareHemisphere vanDerPolInitPolys)
    zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) le_rfl
    (reachabilityLP_pos_vanDerPol_one_third zero_lt_one)
    (reachabilityLP_eq_zero_vanDerPol_one zero_lt_one)
  have heq_bc := compactExtremeValue_homogenizedInitialSet_eq_boundedCostExtremeValue
    vanDerPolField hasBallConstraint_vanDerPolInitPolys
  have hmem_Ioc : boundedCostExtremeValue vanDerPolField (semialgebraicSet vanDerPolInitPolys) ∈
      Set.Ioc (1 / 3) 1 :=
    ⟨one_third_lt_boundedCostExtremeValue_vanDerPol,
      boundedCostExtremeValue_le_one vanDerPolField nonempty_semialgebraicSet_vanDerPolInitPolys⟩
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2.1, heq_bc, hmem_Ioc,
    hconv.2.2.2.2.2⟩

/-- **Certified Moment–SOS Outer-Loop Upper-Bound Soundness for the Van der Pol Benchmark**: with
`α = 1`, initial relaxation order `k₀ = 2`, tolerance `ε = 10⁻³`, and bracket `[1 / 3, 1]`, the
zero-threshold (`δ = 0`) warm-started sequence `r_m` is antitone, bounds `boundedCostExtremeValue`
across all stages `m : ℕ`, and when `r_m < 1` certifies `origExtremeValue ≤ √(r_m / (1 - r_m))` in
the original Euclidean coordinates. -/
theorem vanDerPol_momentSOSOuterUpperBound_zero_soundness :
    let rSeq := momentSOSOuterUpperBound vanDerPolField vanDerPolInitPolys 1 2 0 (1 / 1000)
      (1 / 3) 1
    Antitone rSeq ∧
      ∀ m : ℕ,
        boundedCostExtremeValue vanDerPolField (semialgebraicSet vanDerPolInitPolys) ≤ rSeq m ∧
        (rSeq m < 1 →
          origExtremeValue vanDerPolField (semialgebraicSet vanDerPolInitPolys) ≤
            ENNReal.ofReal (Real.sqrt (rSeq m / (1 - rSeq m)))) := by
  have houter := momentSOSOuterUpperBound_zero_soundness
    (f := vanDerPolField) (g := vanDerPolInitPolys)
    nonempty_homogenizedInitialSet_vanDerPolInitPolys zero_lt_one (by decide : 1 ≤ 2) (1 / 1000)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    (reachabilityLP_eq_zero_vanDerPol_one zero_lt_one)
  refine ⟨houter.1, fun m ↦ origExtremeValue_le_of_momentSOSOuterUpperBound_zero
    hasBallConstraint_vanDerPolInitPolys nonempty_semialgebraicSet_vanDerPolInitPolys
    zero_lt_one (by decide : 1 ≤ 2) (1 / 1000) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) ≤ 1) m⟩

end Papers.arxiv_2609_30821
