module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_02259.Defs
public import Papers.arxiv_2609_02259.DistanceAndCoverage
public import Papers.arxiv_2609_02259.GroebnerBasis
public import Papers.arxiv_2609_02259.TubularTaylor

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Estimates for Compactly Supported Multinode Shepard Operators on the Torus

This module establishes the periodic $C^k(\mathcal{T}_{R,r})$ norm, smoothness and uniform
derivative bounds for the normal extension $Ef$ on tubular neighborhoods, the ambient multivariate
Taylor approximation lemma on $\mathcal{T}_{R,r}$, Lebesgue stability factor bounds, the global
$L^\infty$ error estimate for the CSMS operator (Theorem 1), the $O(h^{d+1})$ fill-distance
convergence rate (Corollary 1), and explicit joint non-vacuity witnesses on $\mathcal{T}_{3,1}$.

## Main declarations

* `Papers.arxiv_2609_02259.periodicParamSquare`, `Papers.arxiv_2609_02259.torusCkNorm`,
  `Papers.arxiv_2609_02259.norm_iteratedFDeriv_comp_torusParamLift_le`: periodic parameter
  domain $[0, 2\pi]^2$, induced $C^k(\mathcal{T})$ norm, and global derivative bound by
  $2\pi$-periodicity.
* `Papers.arxiv_2609_02259.normalExt`, `Papers.arxiv_2609_02259.normalExt_of_mem_torusSet`,
  `Papers.arxiv_2609_02259.contDiffOn_normalExt`,
  `Papers.arxiv_2609_02259.bddAbove_iteratedFDeriv_normalExt_tubular`,
  `Papers.arxiv_2609_02259.exists_normalExt_derivSeminorm_bound`: normal extension $Ef = f \circ
  \pi$, rotated `Real.arctan` local coordinate charts, $C^m$ regularity on
  $U_{\delta_0}(\mathcal{T})$, and the uniform extension bound on $U_{\delta_1}(\mathcal{T})$.
* `Papers.arxiv_2609_02259.ambientTaylorPoly`,
  `Papers.arxiv_2609_02259.mem_torusPolySpace_of_mem_euclideanPolySubspace`,
  `Papers.arxiv_2609_02259.ambientTaylorPoly_mem_torusPolySpace`,
  `Papers.arxiv_2609_02259.exists_ambientTaylor_error_bound`: ambient Taylor polynomial
  $Q_{d,x}|_{\mathcal{T}} \in \mathcal{H}_d(\mathcal{T})$ and remainder bound.
* `Papers.arxiv_2609_02259.bddAbove_localLebesgueFactor`,
  `Papers.arxiv_2609_02259.stencilLebesgueSum_le_localLebesgueFactor`,
  `Papers.arxiv_2609_02259.one_le_localLebesgueFactor`,
  `Papers.arxiv_2609_02259.csmsOperator_error_bound`,
  `Papers.arxiv_2609_02259.csmsOperator_error_bound_of_coverage`,
  `Papers.arxiv_2609_02259.csmsOperator_fillDistance_convergence`: local Lebesgue bounds,
  Theorem 1, and Corollary 1.
* `Papers.arxiv_2609_02259.errorEstimate_nonvacuity_torus31`,
  `Papers.arxiv_2609_02259.isTorusUnisolvent_torus31_deg1_witness`: joint non-vacuity witness
  for Theorem 1 ($6 \times 24$ grid on $\mathcal{T}_{3,1}$) and degree-$1$ unisolvent stencil
  witness.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{eq:extension-bound}`, `\label{eq:fill-distance-order}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function Filter
open scoped BigOperators ContDiff Topology

/-! ### 1. Periodic Parameter Square and $C^k(\mathcal{T})$ Norm -/

/-- The fundamental periodic parameter square $[0, 2\pi]^2 \subset \mathbb{R}^2$. -/
def periodicParamSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Set.Icc 0 (2 * Real.pi) ∧ u 1 ∈ Set.Icc 0 (2 * Real.pi)}

theorem periodicParamSquare_def :
    periodicParamSquare =
      {u : EuclideanSpace ℝ (Fin 2) |
        u 0 ∈ Set.Icc 0 (2 * Real.pi) ∧ u 1 ∈ Set.Icc 0 (2 * Real.pi)} := by rfl

@[simp, grind =]
theorem mem_periodicParamSquare_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ periodicParamSquare ↔
      u 0 ∈ Set.Icc 0 (2 * Real.pi) ∧ u 1 ∈ Set.Icc 0 (2 * Real.pi) := by rfl

private lemma isCompact_periodicParamSquare : IsCompact periodicParamSquare := by
  have hclosed : IsClosed periodicParamSquare := by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨4 * Real.pi, fun u hu ↦ ?_⟩
  rw [mem_periodicParamSquare_iff] at hu
  have h0_sq : u 0 ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith [hu.1.1, hu.1.2, Real.pi_pos]
  have h1_sq : u 1 ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith [hu.2.1, hu.2.2, Real.pi_pos]
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 2, ‖u i‖ ^ 2) = u 0 ^ 2 + u 1 ^ 2 := by
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Real.sqrt_le_iff.mpr ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- The $C^k(\mathcal{T})$ norm induced by the $2\pi$-periodic lift of $f \circ \Phi$ on
$[0, 2\pi]^2$, defined as $\max_{0 \le m \le k} |f \circ \Phi_{\mathrm{lift}}|_{m, [0,2\pi]^2}$.
-/
noncomputable def torusCkNorm {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (k : ℕ)
    (f : Torus R r → ℝ) : ℝ :=
  Finset.sup' (Finset.range (k + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) fun m ↦
    Shepard.derivSeminorm m periodicParamSquare (fun u ↦ f (torusParamLift hRr hr u))

theorem torusCkNorm_def {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (k : ℕ) (f : Torus R r → ℝ) :
    torusCkNorm hRr hr k f =
      Finset.sup' (Finset.range (k + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
        fun m ↦
          Shepard.derivSeminorm m periodicParamSquare (fun u ↦ f (torusParamLift hRr hr u)) := by
  rfl

/-- Nonnegativity of `torusCkNorm`. -/
theorem torusCkNorm_nonneg {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (k : ℕ)
    (f : Torus R r → ℝ) : 0 ≤ torusCkNorm hRr hr k f := by
  rw [torusCkNorm_def]
  exact (Shepard.derivSeminorm_nonneg 0 periodicParamSquare
    (fun u ↦ f (torusParamLift hRr hr u))).trans
    (Finset.le_sup' (fun m ↦ Shepard.derivSeminorm m periodicParamSquare
      (fun u ↦ f (torusParamLift hRr hr u))) (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

private lemma torusParamLift_add_int_mul_two_pi {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    (n : Fin 2 → ℤ) (z : EuclideanSpace ℝ (Fin 2)) :
    torusParamLift hRr hr (z + WithLp.toLp 2 (fun i ↦ (n i : ℝ) * (2 * Real.pi))) =
      torusParamLift hRr hr z := by
  rw [← torusParam_periodicQuot, ← torusParam_periodicQuot]
  congr 1
  ext i
  simp only [periodicQuot_apply, PiLp.add_apply]
  rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨n i, zsmul_eq_mul _ _⟩,
    add_zero]

/-- Global derivative bound on $\mathbb{R}^2$ for the periodic pullback
`fun u ↦ f (torusParamLift hRr hr u)` via $2\pi$-periodicity and compactness of `[0, 2π]²`. -/
theorem norm_iteratedFDeriv_comp_torusParamLift_le {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    {k m : ℕ} (hm : m ≤ k) {f : Torus R r → ℝ}
    (hf : ContDiff ℝ (k : ℕ) (fun u ↦ f (torusParamLift hRr hr u)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ m (fun u ↦ f (torusParamLift hRr hr u)) u‖ ≤
      (2 : ℝ) ^ m * torusCkNorm hRr hr k f := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ f (torusParamLift hRr hr v)
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  let n : Fin 2 → ℤ := fun i ↦ -⌊u i / (2 * Real.pi)⌋
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ (n i : ℝ) * (2 * Real.pi))
  have ha_sq : u + a ∈ periodicParamSquare := by
    rw [mem_periodicParamSquare_iff]
    have hcoord (i : Fin 2) : (u + a) i ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have hfl := Int.floor_le (u i / (2 * Real.pi))
        have hmul : (⌊u i / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ u i :=
          (le_div_iff₀ h2π).mp hfl
        simp only [a, n, PiLp.add_apply, Int.cast_neg, neg_mul]
        linarith
      · have hlt := Int.lt_floor_add_one (u i / (2 * Real.pi))
        have hmul : u i < ((⌊u i / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ h2π).mp hlt
        simp only [a, n, PiLp.add_apply, Int.cast_neg, neg_mul]
        linarith
    exact ⟨hcoord 0, hcoord 1⟩
  have hper : (fun z ↦ g (z + a)) = g := by
    ext z
    simp only [g, a]
    rw [torusParamLift_add_int_mul_two_pi]
  have hshift : iteratedFDeriv ℝ m g u = iteratedFDeriv ℝ m g (u + a) := by
    calc iteratedFDeriv ℝ m g u = iteratedFDeriv ℝ m (fun z ↦ g (z + a)) u := by rw [hper]
      _ = iteratedFDeriv ℝ m g (u + a) := iteratedFDeriv_comp_add_right m a u
  have hcont : Continuous (iteratedFDeriv ℝ m g) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hm)
  have hbdd : ∀ w : Fin m → Fin 2, BddAbove
      ((fun v ↦ |iteratedFDeriv ℝ m g v (fun i ↦ EuclideanSpace.single (w i) 1)|) ''
        periodicParamSquare) := fun w ↦ by
    have hcw : ContinuousOn (fun v ↦
        |iteratedFDeriv ℝ m g v (fun i ↦ EuclideanSpace.single (w i) 1)|)
        periodicParamSquare :=
      continuous_abs.comp_continuousOn (hcont.continuousOn.eval_const _)
    exact (isCompact_periodicParamSquare.image_of_continuousOn hcw).bddAbove
  have hle_ds : ‖iteratedFDeriv ℝ m g (u + a)‖ ≤
      (2 : ℝ) ^ m * Shepard.derivSeminorm m periodicParamSquare g := by
    calc ‖iteratedFDeriv ℝ m g (u + a)‖
        ≤ ∑ w : Fin m → Fin 2,
            |iteratedFDeriv ℝ m g (u + a) (fun i ↦ EuclideanSpace.single (w i) 1)| := by
          simpa [Real.norm_eq_abs] using (iteratedFDeriv ℝ m g (u + a)).norm_le_sum_single
      _ ≤ ∑ _w : Fin m → Fin 2, Shepard.derivSeminorm m periodicParamSquare g := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          exact (Shepard.abs_le_supNormOn (hbdd w) ha_sq).trans
            (Shepard.supNormOn_iteratedFDeriv_le_derivSeminorm m periodicParamSquare g w)
      _ = (2 : ℝ) ^ m * Shepard.derivSeminorm m periodicParamSquare g := by
          simp [Fintype.card_fin]
  have hds_le : Shepard.derivSeminorm m periodicParamSquare g ≤ torusCkNorm hRr hr k f := by
    rw [torusCkNorm_def]
    exact Finset.le_sup'
      (fun j ↦ Shepard.derivSeminorm j periodicParamSquare g)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [hshift]
  exact hle_ds.trans (mul_le_mul_of_nonneg_left hds_le (by positivity))

/-! ### 2. Normal Extension $Ef$, Local Charts, Regularity, and Derivative Bound -/

/-- Normal extension $Ef(y) = f(\pi(y))$ for points whose nearest-point projection lies on
$\mathcal{T}_{R,r}$, and `0` otherwise. -/
noncomputable def normalExt (R r : ℝ) (f : Torus R r → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical
  exact if hy : nearestPointProj R r y ∈ torusSet R r then
    f ⟨nearestPointProj R r y, hy⟩
  else 0

theorem normalExt_def (R r : ℝ) (f : Torus R r → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    normalExt R r f y =
      (by classical
        exact if hy : nearestPointProj R r y ∈ torusSet R r then
          f ⟨nearestPointProj R r y, hy⟩
        else 0) := by rfl

/-- On $\mathcal{T}_{R,r}$ with $0 < r < R$, the normal extension restricts back to $f$. -/
theorem normalExt_of_mem_torusSet {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (f : Torus R r → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ torusSet R r) :
    normalExt R r f x = f ⟨x, hx⟩ := by
  classical
  have hproj : nearestPointProj R r x = x := nearestPointProj_self hRr hr hx
  have hmem : nearestPointProj R r x ∈ torusSet R r := by rw [hproj]; exact hx
  rw [normalExt_def, dite_eq_left_of_eq_true (eq_true hmem)]
  congr 1
  exact Subtype.ext hproj

private noncomputable def torusRhoLocal (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

private noncomputable def torusSigmaLocal (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((torusRhoLocal y - R) ^ 2 + y 2 ^ 2)

private lemma torusRhoLocal_sq (y : EuclideanSpace ℝ (Fin 3)) :
    torusRhoLocal y ^ 2 = y 0 ^ 2 + y 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma torusSigmaLocal_sq (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    torusSigmaLocal R y ^ 2 = (torusRhoLocal y - R) ^ 2 + y 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma rho_sigma_pos_of_mem_tubular_local {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ tubularNeighborhood R r δ₀) :
    0 < torusRhoLocal y ∧ 0 < torusSigmaLocal R y := by
  have hle : δ₀ ≤ min r (R - r) := ((isAdmissibleTubularRadius_iff hRr hr).mp hadm).2
  rw [mem_tubularNeighborhood_iff, infDist_torusSet_eq hRr hr] at hy
  change |torusSigmaLocal R y - r| < δ₀ at hy
  have hmin := lt_of_lt_of_le hy hle
  have hσ_pos : 0 < torusSigmaLocal R y := by
    have hlt := (abs_lt.mp (lt_of_lt_of_le hmin (min_le_left _ _))).1
    linarith
  have hσ_lt : torusSigmaLocal R y < R := by
    have hlt := (abs_lt.mp (lt_of_lt_of_le hmin (min_le_right _ _))).2
    linarith
  have hρ_pos : 0 < torusRhoLocal y := by
    have hsq : (torusRhoLocal y - R) ^ 2 ≤ torusSigmaLocal R y ^ 2 := by
      rw [torusSigmaLocal_sq]; linarith [sq_nonneg (y 2)]
    have habs : |torusRhoLocal y - R| ≤ torusSigmaLocal R y := by
      have hnn : 0 ≤ torusSigmaLocal R y := Real.sqrt_nonneg _
      have hsq' := sq_le_sq.mp hsq
      rwa [abs_of_nonneg hnn] at hsq'
    linarith [(neg_le_abs (torusRhoLocal y - R)).trans habs]
  exact ⟨hρ_pos, hσ_pos⟩

private lemma contDiffOn_torusRhoLocal_sigmaLocal {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) :
    ContDiffOn ℝ ⊤ torusRhoLocal (tubularNeighborhood R r δ₀) ∧
      ContDiffOn ℝ ⊤ (torusSigmaLocal R) (tubularNeighborhood R r δ₀) := by
  have hc0 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (tubularNeighborhood R r δ₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hc1 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (tubularNeighborhood R r δ₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hc2 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (tubularNeighborhood R r δ₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hρ_ne : ∀ y ∈ tubularNeighborhood R r δ₀, y 0 ^ 2 + y 1 ^ 2 ≠ 0 := fun y hy ↦ by
    have hpos := (rho_sigma_pos_of_mem_tubular_local hRr hr hadm hy).1
    rw [← torusRhoLocal_sq y]; positivity
  have hρ : ContDiffOn ℝ ⊤ torusRhoLocal (tubularNeighborhood R r δ₀) :=
    ((hc0.pow 2).add (hc1.pow 2)).sqrt hρ_ne
  have hσ_ne : ∀ y ∈ tubularNeighborhood R r δ₀, (torusRhoLocal y - R) ^ 2 + y 2 ^ 2 ≠ 0 :=
    fun y hy ↦ by
      have hpos := (rho_sigma_pos_of_mem_tubular_local hRr hr hadm hy).2
      rw [← torusSigmaLocal_sq R y]; positivity
  have hσ : ContDiffOn ℝ ⊤ (torusSigmaLocal R) (tubularNeighborhood R r δ₀) :=
    (((hρ.sub contDiffOn_const).pow 2).add (hc2.pow 2)).sqrt hσ_ne
  exact ⟨hρ, hσ⟩

private lemma exists_local_arctan_angle {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {a b : EuclideanSpace ℝ (Fin 3) → ℝ} (ha : ContDiffOn ℝ ⊤ a U) (hb : ContDiffOn ℝ ⊤ b U)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : y₀ ∈ U) (hpos : 0 < a y₀ ^ 2 + b y₀ ^ 2) :
    ∃ ε > 0, Metric.ball y₀ ε ⊆ U ∧ ∃ α : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiffOn ℝ ⊤ α (Metric.ball y₀ ε) ∧
      ∀ y ∈ Metric.ball y₀ ε,
        0 < a y ^ 2 + b y ^ 2 ∧
        Real.cos (α y) = a y / Real.sqrt (a y ^ 2 + b y ^ 2) ∧
        Real.sin (α y) = b y / Real.sqrt (a y ^ 2 + b y ^ 2) := by
  let a₀ := a y₀
  let b₀ := b y₀
  let ρ₀ := Real.sqrt (a₀ ^ 2 + b₀ ^ 2)
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hpos
  have hρ₀_sq : ρ₀ ^ 2 = a₀ ^ 2 + b₀ ^ 2 := Real.sq_sqrt hpos.le
  let z₀ : ℂ := ⟨a₀, b₀⟩
  have hz₀_norm : ‖z₀‖ = ρ₀ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z₀, ρ₀, sq]
  have hcos₀ : Real.cos z₀.arg = a₀ / ρ₀ := by
    have h := Complex.norm_mul_cos_arg z₀
    rw [hz₀_norm] at h
    exact eq_div_of_mul_eq hρ₀_pos.ne' (by simpa [z₀, mul_comm] using h)
  have hsin₀ : Real.sin z₀.arg = b₀ / ρ₀ := by
    have h := Complex.norm_mul_sin_arg z₀
    rw [hz₀_norm] at h
    exact eq_div_of_mul_eq hρ₀_pos.ne' (by simpa [z₀, mul_comm] using h)
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ a₀ * a y + b₀ * b y
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ a₀ * b y - b₀ * a y
  have hu_cont : ContDiffOn ℝ ⊤ u U := (contDiffOn_const.mul ha).add (contDiffOn_const.mul hb)
  have hv_cont : ContDiffOn ℝ ⊤ v U := (contDiffOn_const.mul hb).sub (contDiffOn_const.mul ha)
  have hu_at : ContinuousAt u y₀ := hu_cont.continuousOn.continuousAt (hU.mem_nhds hy₀)
  have hu_pos0 : 0 < u y₀ := by simpa [u, a₀, b₀, sq] using hpos
  have hev_pos : ∀ᶠ y in 𝓝 y₀, 0 < u y := hu_at.eventually (Ioi_mem_nhds hu_pos0)
  have hev_U : ∀ᶠ y in 𝓝 y₀, y ∈ U := hU.mem_nhds hy₀
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hev_pos.and hev_U)
  have hball_sub : Metric.ball y₀ ε ⊆ U := fun y hy ↦ (hε (Metric.mem_ball.mp hy)).2
  let α : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ z₀.arg + Real.arctan (v y / u y)
  have hα_cont : ContDiffOn ℝ ⊤ α (Metric.ball y₀ ε) := by
    have hu_nz : ∀ y ∈ Metric.ball y₀ ε, u y ≠ 0 := fun y hy ↦
      (hε (Metric.mem_ball.mp hy)).1.ne'
    have hdiv : ContDiffOn ℝ ⊤ (fun y ↦ v y / u y) (Metric.ball y₀ ε) :=
      (hv_cont.mono hball_sub).div (hu_cont.mono hball_sub) hu_nz
    exact contDiffOn_const.add (Real.contDiff_arctan.comp_contDiffOn hdiv)
  refine ⟨ε, hε_pos, hball_sub, α, hα_cont, fun y hy ↦ ?_⟩
  have huy : 0 < u y := (hε (Metric.mem_ball.mp hy)).1
  have hlag : (a₀ ^ 2 + b₀ ^ 2) * (a y ^ 2 + b y ^ 2) = u y ^ 2 + v y ^ 2 := by
    simp only [u, v]; ring
  have hab_pos : 0 < a y ^ 2 + b y ^ 2 := by
    have hmul_pos : 0 < (a₀ ^ 2 + b₀ ^ 2) * (a y ^ 2 + b y ^ 2) := by
      rw [hlag]; positivity
    exact pos_of_mul_pos_right hmul_pos hpos.le
  let ρ := Real.sqrt (a y ^ 2 + b y ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hab_pos
  have hρ_sq : ρ ^ 2 = a y ^ 2 + b y ^ 2 := Real.sq_sqrt hab_pos.le
  have hsqrt_eq : Real.sqrt (1 + (v y / u y) ^ 2) = ρ₀ * ρ / u y := by
    have hsq : (ρ₀ * ρ / u y) ^ 2 = 1 + (v y / u y) ^ 2 := by
      have hne : u y ≠ 0 := huy.ne'
      field_simp [hne]
      rw [hρ₀_sq, hρ_sq, hlag]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hcos_at : Real.cos (Real.arctan (v y / u y)) = u y / (ρ₀ * ρ) := by
    rw [Real.cos_arctan, hsqrt_eq, one_div, inv_div]
  have hsin_at : Real.sin (Real.arctan (v y / u y)) = v y / (ρ₀ * ρ) := by
    rw [Real.sin_arctan, hsqrt_eq]
    have hne1 : u y ≠ 0 := huy.ne'
    have hne2 : ρ₀ * ρ ≠ 0 := (mul_pos hρ₀_pos hρ_pos).ne'
    field_simp [hne1, hne2]
  refine ⟨hab_pos, ?_, ?_⟩
  · change Real.cos (z₀.arg + Real.arctan (v y / u y)) = a y / ρ
    rw [Real.cos_add, hcos₀, hsin₀, hcos_at, hsin_at]
    have hne : ρ₀ ≠ 0 := hρ₀_pos.ne'
    have hne' : ρ ≠ 0 := hρ_pos.ne'
    field_simp [hne, hne']
    simp only [u, v]
    rw [hρ₀_sq]; ring
  · change Real.sin (z₀.arg + Real.arctan (v y / u y)) = b y / ρ
    rw [Real.sin_add, hcos₀, hsin₀, hcos_at, hsin_at]
    have hne : ρ₀ ≠ 0 := hρ₀_pos.ne'
    have hne' : ρ ≠ 0 := hρ_pos.ne'
    field_simp [hne, hne']
    simp only [u, v]
    rw [hρ₀_sq]; ring

private lemma exists_local_torusParam_chart {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) {y₀ : EuclideanSpace ℝ (Fin 3)}
    (hy₀ : y₀ ∈ tubularNeighborhood R r δ₀) :
    ∃ ε > 0, Metric.ball y₀ ε ⊆ tubularNeighborhood R r δ₀ ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ ⊤ ψ (Metric.ball y₀ ε) ∧
        ∀ y ∈ Metric.ball y₀ ε, torusParamRaw R r (ψ y) = nearestPointProj R r y := by
  let U := tubularNeighborhood R r δ₀
  have hU : IsOpen U := isOpen_tubularNeighborhood R r δ₀
  obtain ⟨hρ_cd, hσ_cd⟩ := contDiffOn_torusRhoLocal_sigmaLocal hRr hr hadm
  have hc0 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hc1 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hc2 : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hpos0 := rho_sigma_pos_of_mem_tubular_local hRr hr hadm hy₀
  have hpos_xy : 0 < y₀ 0 ^ 2 + y₀ 1 ^ 2 := by
    rw [← torusRhoLocal_sq y₀]; exact pow_pos hpos0.1 2
  have hpos_rz : 0 < (torusRhoLocal y₀ - R) ^ 2 + y₀ 2 ^ 2 := by
    rw [← torusSigmaLocal_sq R y₀]; exact pow_pos hpos0.2 2
  obtain ⟨ε₁, hε₁_pos, hsub₁, φ, hφ_cd, hφ_eq⟩ :=
    exists_local_arctan_angle hU hc0 hc1 hy₀ hpos_xy
  obtain ⟨ε₂, hε₂_pos, hsub₂, θ, hθ_cd, hθ_eq⟩ :=
    exists_local_arctan_angle hU (hρ_cd.sub contDiffOn_const) hc2 hy₀ hpos_rz
  let ε := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  have hball_sub₁ : Metric.ball y₀ ε ⊆ Metric.ball y₀ ε₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_sub₂ : Metric.ball y₀ ε ⊆ Metric.ball y₀ ε₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hball_sub : Metric.ball y₀ ε ⊆ U := hball_sub₁.trans hsub₁
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![θ y, φ y]
  have hψ_eq : ψ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun y i ↦ match i with | 0 => θ y | 1 => φ y := by
    ext y i
    fin_cases i <;> simp [ψ, PiLp.coe_symm_continuousLinearEquiv]
  have hψ_cd : ContDiffOn ℝ ⊤ ψ (Metric.ball y₀ ε) := by
    rw [hψ_eq]
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hθ_cd.mono hball_sub₂
    · exact hφ_cd.mono hball_sub₁
  refine ⟨ε, hε_pos, hball_sub, ψ, hψ_cd, fun y hy ↦ ?_⟩
  have hφy := hφ_eq y (hball_sub₁ hy)
  have hθy := hθ_eq y (hball_sub₂ hy)
  ext i
  fin_cases i
  · change torusParamRaw R r (ψ y) 0 = nearestPointProj R r y 0
    rw [torusParamRaw_apply_zero, nearestPointProj_def]
    dsimp only
    change (R + r * Real.cos (θ y)) * Real.cos (φ y) =
      (R + r * ((torusRhoLocal y - R) /
          Real.sqrt ((torusRhoLocal y - R) ^ 2 + y 2 ^ 2))) *
        (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
    rw [hθy.2.1, hφy.2.1]
  · change torusParamRaw R r (ψ y) 1 = nearestPointProj R r y 1
    rw [torusParamRaw_apply_one, nearestPointProj_def]
    dsimp only
    change (R + r * Real.cos (θ y)) * Real.sin (φ y) =
      (R + r * ((torusRhoLocal y - R) /
          Real.sqrt ((torusRhoLocal y - R) ^ 2 + y 2 ^ 2))) *
        (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
    rw [hθy.2.1, hφy.2.2]
  · change torusParamRaw R r (ψ y) 2 = nearestPointProj R r y 2
    rw [torusParamRaw_apply_two, nearestPointProj_def]
    dsimp only
    change r * Real.sin (θ y) =
      r * (y 2 / Real.sqrt ((torusRhoLocal y - R) ^ 2 + y 2 ^ 2))
    rw [hθy.2.2]

private lemma normalExt_eq_comp_chart {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) (f : Torus R r → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ⊆ tubularNeighborhood R r δ₀)
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hchart : ∀ y ∈ U, torusParamRaw R r (ψ y) = nearestPointProj R r y) :
    EqOn (normalExt R r f) ((fun u ↦ f (torusParamLift hRr.le hr.le u)) ∘ ψ) U := by
  intro y hy
  have hmem : nearestPointProj R r y ∈ torusSet R r :=
    ((isAdmissibleTubularRadius_def R r δ₀).mp hadm).2.1 y (hU hy) |>.1
  classical
  rw [normalExt_def, dite_eq_left_of_eq_true (eq_true hmem), Function.comp_apply]
  congr 1
  exact Subtype.ext (by rw [coe_torusParamLift]; exact (hchart y hy).symm)

/-- Smoothness preservation: if `f ∘ torusParamLift` is $C^m$ on $\mathbb{R}^2$, then its normal
extension `normalExt R r f` is $C^m$ on the open admissible tubular neighborhood
$U_{\delta_0}(\mathcal{T})$. -/
theorem contDiffOn_normalExt {R r δ₀ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) {m : ℕ} {f : Torus R r → ℝ}
    (hf : ContDiff ℝ (m : ℕ) (fun u ↦ f (torusParamLift hRr.le hr.le u))) :
    ContDiffOn ℝ (m : ℕ) (normalExt R r f) (tubularNeighborhood R r δ₀) := by
  intro y₀ hy₀
  obtain ⟨ε, hε_pos, hball_sub, ψ, hψ_cd, hchart⟩ :=
    exists_local_torusParam_chart hRr hr hadm hy₀
  have heq : normalExt R r f =ᶠ[𝓝 y₀] (fun u ↦ f (torusParamLift hRr.le hr.le u)) ∘ ψ := by
    filter_upwards [Metric.ball_mem_nhds y₀ hε_pos] with y hy
    exact normalExt_eq_comp_chart hRr hr hadm f hball_sub hchart hy
  have hψ_at : ContDiffAt ℝ (m : ℕ) ψ y₀ :=
    (hψ_cd.contDiffAt (Metric.ball_mem_nhds y₀ hε_pos)).of_le le_top
  have hcomp_at : ContDiffAt ℝ (m : ℕ) ((fun u ↦ f (torusParamLift hRr.le hr.le u)) ∘ ψ) y₀ :=
    (hf.contDiffAt).comp y₀ hψ_at
  exact (hcomp_at.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma tubularNeighborhood_subset_tubular {R r δ₁ δ₀ : ℝ} (hδ : δ₁ ≤ δ₀) :
    tubularNeighborhood R r δ₁ ⊆ tubularNeighborhood R r δ₀ :=
  fun _ hy ↦ mem_tubularNeighborhood_iff.mpr ((mem_tubularNeighborhood_iff.mp hy).trans_le hδ)

private lemma isCompact_closedTube {R r δ₁ : ℝ} (hRr : r < R) (hr : 0 < r) (hδ₁ : 0 < δ₁) :
    IsCompact {y : EuclideanSpace ℝ (Fin 3) | Metric.infDist y (torusSet R r) ≤ δ₁} := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y : EuclideanSpace ℝ (Fin 3) | Metric.infDist y (torusSet R r) ≤ δ₁}
  have hclosed : IsClosed K :=
    isClosed_le (Metric.continuous_infDist_pt (torusSet R r)) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R + 2 * (r + δ₁), fun y hy ↦ ?_⟩
  change Metric.infDist y (torusSet R r) ≤ δ₁ at hy
  rw [infDist_torusSet_eq hRr hr y] at hy
  change |torusSigmaLocal R y - r| ≤ δ₁ at hy
  have hσ_le : torusSigmaLocal R y ≤ r + δ₁ := by linarith [(le_abs_self _).trans hy]
  have hσ_sq : (torusRhoLocal y - R) ^ 2 + y 2 ^ 2 ≤ (r + δ₁) ^ 2 := by
    rw [← torusSigmaLocal_sq R y]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hσ_le 2
  have hρ_le : torusRhoLocal y ≤ R + (r + δ₁) := by
    have h1 : (torusRhoLocal y - R) ^ 2 ≤ (r + δ₁) ^ 2 := by linarith [sq_nonneg (y 2)]
    have h2 : |torusRhoLocal y - R| ≤ r + δ₁ := by
      simpa [abs_of_nonneg (by linarith : 0 ≤ r + δ₁)] using sq_le_sq.mp h1
    linarith [(le_abs_self (torusRhoLocal y - R)).trans h2]
  have hy2_sq : y 2 ^ 2 ≤ (r + δ₁) ^ 2 := by linarith [sq_nonneg (torusRhoLocal y - R)]
  have hρ_sq : torusRhoLocal y ^ 2 ≤ (R + (r + δ₁)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_le 2
  have hnorm_sq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (R + 2 * (r + δ₁)) ^ 2 := by
    rw [← torusRhoLocal_sq y]
    nlinarith [Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2), hr, hRr, hδ₁]
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin 3, ‖y i‖ ^ 2) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hnorm_sq⟩

/-- Boundedness of the $(d+1)$-st coordinate derivatives of `normalExt R r f` on the strict
subtube $U_{\delta_1}(\mathcal{T})$ for $0 < \delta_1 < \delta_0$. -/
theorem bddAbove_iteratedFDeriv_normalExt_tubular {R r δ₀ δ₁ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀)
    {d : ℕ} {f : Torus R r → ℝ}
    (hf : ContDiff ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ f (torusParamLift hRr.le hr.le u)))
    (w : Fin (d + 1) → Fin 3) :
    BddAbove ((fun y ↦ |iteratedFDeriv ℝ (d + 1) (normalExt R r f) y
      (fun i ↦ EuclideanSpace.single (w i) 1)|) '' tubularNeighborhood R r δ₁) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y : EuclideanSpace ℝ (Fin 3) | Metric.infDist y (torusSet R r) ≤ δ₁}
  have hK_cpt : IsCompact K := isCompact_closedTube hRr hr hδ₁
  have hK_sub : K ⊆ tubularNeighborhood R r δ₀ := fun y hy ↦
    mem_tubularNeighborhood_iff.mpr (lt_of_le_of_lt hy hδ₁_lt)
  have htub_sub_K : tubularNeighborhood R r δ₁ ⊆ K := fun y hy ↦
    (mem_tubularNeighborhood_iff.mp hy).le
  have hcd := contDiffOn_normalExt hRr hr hadm (m := d + 1) hf
  have hU_open : IsOpen (tubularNeighborhood R r δ₀) := isOpen_tubularNeighborhood R r δ₀
  have hcont_K : ContinuousOn (iteratedFDeriv ℝ (d + 1) (normalExt R r f)) K := fun y hy ↦ by
    have hat : ContDiffAt ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (normalExt R r f) y :=
      hcd.contDiffAt (hU_open.mem_nhds (hK_sub hy))
    exact (hat.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  have hcont_abs : ContinuousOn (fun y ↦
      |iteratedFDeriv ℝ (d + 1) (normalExt R r f) y (fun i ↦ EuclideanSpace.single (w i) 1)|) K :=
    continuous_abs.comp_continuousOn (hcont_K.eval_const _)
  exact (hK_cpt.image_of_continuousOn hcont_abs).bddAbove.mono (Set.image_mono htub_sub_K)

/-- **Extension derivative bound (`eq:extension-bound`)**: for $0 < \delta_1 < \delta_0$ with
$\delta_0$ admissible, there exists $C_E > 0$ independent of $f$ such that
$|Ef|_{d+1, U_{\delta_1}(\mathcal{T})} \le C_E \|f\|_{C^{d+1}(\mathcal{T})}$. -/
theorem exists_normalExt_derivSeminorm_bound {R r δ₀ δ₁ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀) (d : ℕ) :
    ∃ C_E > 0, ∀ f : Torus R r → ℝ,
      ContDiff ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ f (torusParamLift hRr.le hr.le u)) →
      Shepard.derivSeminorm (d + 1) (tubularNeighborhood R r δ₁) (normalExt R r f) ≤
        C_E * torusCkNorm hRr.le hr.le (d + 1) f := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y : EuclideanSpace ℝ (Fin 3) | Metric.infDist y (torusSet R r) ≤ δ₁}
  have hK_cpt : IsCompact K := isCompact_closedTube hRr hr hδ₁
  have hK_sub : K ⊆ tubularNeighborhood R r δ₀ := fun y hy ↦
    mem_tubularNeighborhood_iff.mpr (lt_of_le_of_lt hy hδ₁_lt)
  have hchart_all : ∀ a : K, ∃ ε > 0, Metric.ball a.1 ε ⊆ tubularNeighborhood R r δ₀ ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ ⊤ ψ (Metric.ball a.1 ε) ∧
        ∀ y ∈ Metric.ball a.1 ε, torusParamRaw R r (ψ y) = nearestPointProj R r y := fun a ↦
    exists_local_torusParam_chart hRr hr hadm (hK_sub a.2)
  choose ε hε_pos hε_sub ψ hψ_cd hψ_eq using hchart_all
  have hopen : ∀ a ∈ K, IsOpen (if ha : a ∈ K then Metric.ball a (ε ⟨a, ha⟩ / 2) else ∅) := by
    intro a ha
    rw [dite_eq_left_of_eq_true (eq_true ha)]
    exact Metric.isOpen_ball
  have hcover : K ⊆ ⋃ a ∈ K, (if ha : a ∈ K then Metric.ball a (ε ⟨a, ha⟩ / 2) else ∅) := by
    intro y hy
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hy)]
    exact Metric.mem_ball_self (half_pos (hε_pos ⟨y, hy⟩))
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hK_cpt.elim_finite_subcover_image hopen hcover
  let Sf : Finset (EuclideanSpace ℝ (Fin 3)) := hS_fin.toFinset
  have hSf_sub : ∀ a ∈ Sf, a ∈ K := fun a ha ↦ hS_sub (hS_fin.mem_toFinset.mp ha)
  have hbound_chart : ∀ (a : K) (i : ℕ),
      ∃ M : ℝ, ∀ y ∈ Metric.closedBall a.1 (ε a / 2), ‖iteratedFDeriv ℝ i (ψ a) y‖ ≤ M := by
    intro a i
    have hcont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ i (ψ a) y‖)
        (Metric.closedBall a.1 (ε a / 2)) := by
      refine Continuous.comp_continuousOn continuous_norm fun y hy ↦ ?_
      have hy_ball : y ∈ Metric.ball a.1 (ε a) :=
        Metric.closedBall_subset_ball (half_lt_self (hε_pos a)) hy
      have hat : ContDiffAt ℝ ⊤ (ψ a) y :=
        (hψ_cd a).contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)
      exact (hat.continuousAt_iteratedFDeriv le_top).continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall a.1 (ε a / 2)).bddAbove_image hcont
    exact ⟨M, fun y hy ↦ hM ⟨y, hy, rfl⟩⟩
  choose M hM using hbound_chart
  let D : ℝ := 1 + ∑ a ∈ Sf, ∑ i ∈ Finset.range (d + 2),
    if ha : a ∈ K then max (M ⟨a, ha⟩ i) 0 else 0
  have hD_ge_one : 1 ≤ D := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs <;> positivity
  have hD_bound : ∀ (a : EuclideanSpace ℝ (Fin 3)) (ha : a ∈ Sf) (i : ℕ), i ≤ d + 1 →
      ∀ y ∈ Metric.closedBall a (ε ⟨a, hSf_sub a ha⟩ / 2),
      ‖iteratedFDeriv ℝ i (ψ ⟨a, hSf_sub a ha⟩) y‖ ≤ D := by
    intro a ha i hi y hy
    have haK := hSf_sub a ha
    have hi_rng : i ∈ Finset.range (d + 2) := Finset.mem_range.mpr (by omega)
    have hM_le : M ⟨a, haK⟩ i ≤ D := by
      have h1 : M ⟨a, haK⟩ i ≤ if ha' : a ∈ K then max (M ⟨a, ha'⟩ i) 0 else 0 := by
        rw [dite_eq_left_of_eq_true (eq_true haK)]; exact le_max_left _ _
      have h2 := Finset.single_le_sum (f := fun j ↦
          if ha' : a ∈ K then max (M ⟨a, ha'⟩ j) 0 else 0)
        (fun j _ ↦ by split_ifs; positivity) hi_rng
      have h3 := Finset.single_le_sum (f := fun b ↦ ∑ j ∈ Finset.range (d + 2),
          if ha' : b ∈ K then max (M ⟨b, ha'⟩ j) 0 else 0)
        (fun b _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity) ha
      linarith
    exact (hM ⟨a, haK⟩ i y hy).trans hM_le
  let C_E : ℝ := ((d + 1).factorial : ℝ) * (2 : ℝ) ^ (d + 1) * D ^ (d + 1)
  have hCE_pos : 0 < C_E := by positivity
  refine ⟨C_E, hCE_pos, fun f hf ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := normalExt R r f
  set f_lift : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ f (torusParamLift hRr.le hr.le u)
  have hg_cd := contDiffOn_normalExt hRr hr hadm (m := d + 1) hf
  have htub_sub_K : tubularNeighborhood R r δ₁ ⊆ K := fun y hy ↦
    (mem_tubularNeighborhood_iff.mp hy).le
  have hpt : ∀ y ∈ tubularNeighborhood R r δ₁,
      ‖iteratedFDeriv ℝ (d + 1) g y‖ ≤ C_E * torusCkNorm hRr.le hr.le (d + 1) f := by
    intro y hy
    have hyK : y ∈ K := htub_sub_K hy
    obtain ⟨a, haS, hy_cov⟩ := Set.mem_iUnion₂.mp (hS_cov hyK)
    have haK : a ∈ K := hS_sub haS
    have haSf : a ∈ Sf := hS_fin.mem_toFinset.mpr haS
    rw [dite_eq_left_of_eq_true (eq_true haK)] at hy_cov
    let aK : K := ⟨a, haK⟩
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball a (ε aK)
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hyB : y ∈ B := Metric.ball_subset_ball (half_lt_self (hε_pos aK)).le hy_cov
    have hy_cball : y ∈ Metric.closedBall a (ε aK / 2) := Metric.ball_subset_closedBall hy_cov
    have hg_at : ContDiffAt ℝ (d + 1 : ℕ) g y :=
      hg_cd.contDiffAt ((isOpen_tubularNeighborhood R r δ₀).mem_nhds (hK_sub hyK))
    have heq_on : EqOn g (f_lift ∘ ψ aK) B :=
      normalExt_eq_comp_chart hRr hr hadm f (hε_sub aK) (hψ_eq aK)
    have hid_eq : iteratedFDeriv ℝ (d + 1) g y =
        iteratedFDerivWithin ℝ (d + 1) (f_lift ∘ ψ aK) B y := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hB_open.uniqueDiffOn hg_at hyB,
        iteratedFDerivWithin_congr heq_on hyB]
    have hC_bound : ∀ i ≤ d + 1,
        ‖iteratedFDerivWithin ℝ i f_lift Set.univ (ψ aK y)‖ ≤
          (2 : ℝ) ^ (d + 1) * torusCkNorm hRr.le hr.le (d + 1) f := by
      intro i hi
      rw [iteratedFDerivWithin_univ]
      have h1 := norm_iteratedFDeriv_comp_torusParamLift_le hRr.le hr.le hi hf (ψ aK y)
      have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (d + 1) :=
        pow_le_pow_right₀ (by norm_num) hi
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (torusCkNorm_nonneg hRr.le hr.le (d + 1) f))
    have hD_comp : ∀ i, 1 ≤ i → i ≤ d + 1 →
        ‖iteratedFDerivWithin ℝ i (ψ aK) B y‖ ≤ D ^ i := by
      intro i hi1 hi2
      have hψ_at : ContDiffAt ℝ i (ψ aK) y :=
        ((hψ_cd aK).contDiffAt (hB_open.mem_nhds hyB)).of_le le_top
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hB_open.uniqueDiffOn hψ_at hyB]
      exact (hD_bound a haSf i hi2 y hy_cball).trans (le_self_pow₀ hD_ge_one (by omega))
    have hcomp := norm_iteratedFDerivWithin_comp_le (n := d + 1)
      (N := ((d + 1 : ℕ) : WithTop ℕ∞)) hf.contDiffOn
      ((hψ_cd aK).of_le le_top) le_rfl uniqueDiffOn_univ hB_open.uniqueDiffOn
      (mapsTo_univ _ _) hyB hC_bound hD_comp
    rw [← hid_eq] at hcomp
    calc ‖iteratedFDeriv ℝ (d + 1) g y‖
        ≤ ((d + 1).factorial : ℝ) * ((2 : ℝ) ^ (d + 1) * torusCkNorm hRr.le hr.le (d + 1) f) *
            D ^ (d + 1) := hcomp
      _ = C_E * torusCkNorm hRr.le hr.le (d + 1) f := by simp only [C_E]; ring
  have hRHS_nn : 0 ≤ C_E * torusCkNorm hRr.le hr.le (d + 1) f :=
    mul_nonneg hCE_pos.le (torusCkNorm_nonneg hRr.le hr.le (d + 1) f)
  rw [Shepard.derivSeminorm_def]
  refine Real.sSup_le ?_ hRHS_nn
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [Shepard.supNormOn_def]
  refine Real.sSup_le ?_ hRHS_nn
  rintro _ ⟨y, hy, rfl⟩
  have hop := (iteratedFDeriv ℝ (d + 1) g y).le_opNorm
    (fun i ↦ EuclideanSpace.single (w i) (1 : ℝ))
  have hprod : (∏ i : Fin (d + 1), ‖EuclideanSpace.single (w i) (1 : ℝ)‖) = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  rw [hprod, mul_one] at hop
  change |iteratedFDeriv ℝ (d + 1) g y (fun i ↦ EuclideanSpace.single (w i) 1)| ≤ _
  rw [← Real.norm_eq_abs]
  exact hop.trans (hpt y hy)

/-! ### 3. Ambient Taylor Lemma (`lem:ambient-taylor`) -/

/-- Ambient multivariate Taylor polynomial $Q_{d,x}(y) = T_x^d (Ef)(y)$ of degree $d$ centered
at $x \in \mathcal{T}_{R,r}$, restricted to $y \in \mathcal{T}_{R,r}$. -/
noncomputable def ambientTaylorPoly (R r : ℝ) (d : ℕ) (f : Torus R r → ℝ)
    (x y : Torus R r) : ℝ :=
  Shepard.taylorPoly d x.1 (normalExt R r f) y.1

theorem ambientTaylorPoly_def (R r : ℝ) (d : ℕ) (f : Torus R r → ℝ) (x y : Torus R r) :
    ambientTaylorPoly R r d f x y = Shepard.taylorPoly d x.1 (normalExt R r f) y.1 := by rfl

/-- At the expansion center `x`, `ambientTaylorPoly R r d f x x = f x` when $0 < r < R$. -/
@[simp, grind =]
theorem ambientTaylorPoly_self {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ)
    (f : Torus R r → ℝ) (x : Torus R r) :
    ambientTaylorPoly R r d f x x = f x := by
  rw [ambientTaylorPoly_def, Shepard.taylorPoly_self]
  exact normalExt_of_mem_torusSet hRr hr f x.2

/-- Every multivariate polynomial in `RadialBasis.euclideanPolySubspace 3 d` restricts to an
element of `torusPolySpace R r d`. -/
theorem mem_torusPolySpace_of_mem_euclideanPolySubspace {R r : ℝ} {d : ℕ}
    {q : EuclideanSpace ℝ (Fin 3) → ℝ} (hq : q ∈ RadialBasis.euclideanPolySubspace 3 d) :
    (fun x : Torus R r ↦ q x.1) ∈ torusPolySpace R r d := by
  rw [RadialBasis.euclideanPolySubspace_def] at hq
  induction hq using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    let m : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1
    have hdeg : m.totalDegree ≤ d := by
      refine (MvPolynomial.totalDegree_monomial_le
        (Finsupp.equivFunOnFinite.symm α.1) (1 : ℝ)).trans ?_
      have hsum : (Finsupp.equivFunOnFinite.symm α.1).sum (fun _ ↦ id) =
          ∑ j : Fin 3, α.1 j := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Finset.sum_congr rfl fun j _ ↦ rfl
      rw [hsum]
      exact α.2
    refine mem_torusPolySpace_iff.mpr ⟨m, hdeg, funext fun x ↦ ?_⟩
    dsimp only
    rw [torusEvalLM_apply, RadialBasis.euclideanMonomial_def]
    simp only [m, MvPolynomial.eval_monomial, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  | zero => exact (torusPolySpace R r d).zero_mem
  | add u v _ _ hu hv => exact (torusPolySpace R r d).add_mem hu hv
  | smul c u _ hu => exact (torusPolySpace R r d).smul_mem c hu

/-- The ambient Taylor polynomial `ambientTaylorPoly R r d f x` belongs to
$\mathcal{H}_d(\mathcal{T})$. -/
theorem ambientTaylorPoly_mem_torusPolySpace (R r : ℝ) (d : ℕ) (f : Torus R r → ℝ)
    (x : Torus R r) : ambientTaylorPoly R r d f x ∈ torusPolySpace R r d :=
  mem_torusPolySpace_of_mem_euclideanPolySubspace
    (Shepard.taylorPoly_mem_euclideanPolySubspace d x.1 (normalExt R r f))

/-- **Ambient Taylor remainder bound (`lem:ambient-taylor`, `eq:ambient-taylor-remainder`)**:
for $0 < \delta_1 < \delta_0$ with $\delta_0$ admissible, there exists $C > 0$ independent of
$f, x, y$ such that $|f(y) - Q_{d,x}(y)| \le C \|f\|_{C^{d+1}(\mathcal{T})} d_E(y, x)^{d+1}$
whenever $d_E(y, x) < \delta_1$. -/
theorem exists_ambientTaylor_error_bound {R r δ₀ δ₁ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀) (d : ℕ) :
    ∃ C > 0, ∀ f : Torus R r → ℝ,
      ContDiff ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ f (torusParamLift hRr.le hr.le u)) →
      ∀ x y : Torus R r, ambientDist y x < δ₁ →
        |f y - ambientTaylorPoly R r d f x y| ≤
          C * torusCkNorm hRr.le hr.le (d + 1) f * ambientDist y x ^ (d + 1) := by
  obtain ⟨C_E, hCE_pos, hCE⟩ :=
    exists_normalExt_derivSeminorm_bound hRr hr hadm hδ₁ hδ₁_lt d
  let C : ℝ := ((3 : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) * C_E
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f hf x y hxy ↦ ?_⟩
  let Rxy : ℝ := ambientDist y x
  have hR_nn : 0 ≤ Rxy := by dsimp only [Rxy]; rw [ambientDist_eq_dist]; exact dist_nonneg
  have hcball_sub : Metric.closedBall x.1 Rxy ⊆ tubularNeighborhood R r δ₁ := by
    intro z hz
    rw [mem_tubularNeighborhood_iff]
    have hz_x : dist z x.1 ≤ Rxy := Metric.mem_closedBall.mp hz
    exact ((Metric.infDist_le_dist_of_mem x.2).trans hz_x).trans_lt hxy
  have hcd_δ₀ : ContDiffOn ℝ (d + 1) (normalExt R r f) (tubularNeighborhood R r δ₀) := by
    have h1 := contDiffOn_normalExt hRr hr hadm (m := d + 1) hf
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have hcd_δ₁ : ContDiffOn ℝ (d + 1) (normalExt R r f) (tubularNeighborhood R r δ₁) :=
    hcd_δ₀.mono (tubularNeighborhood_subset_tubular hδ₁_lt.le)
  have hy_cball : y.1 ∈ Metric.closedBall x.1 Rxy := by
    rw [Metric.mem_closedBall]
    exact (ambientDist_eq_dist y x).symm.le
  have htay := Shepard.abs_sub_taylorPoly_le_closedBall hR_nn
    (isOpen_tubularNeighborhood R r δ₁) hcball_sub hcd_δ₁ hy_cball
  rw [normalExt_of_mem_torusSet hRr hr f y.2] at htay
  change |f y - ambientTaylorPoly R r d f x y| ≤ _ at htay
  have hmono : Shepard.derivSeminorm (d + 1) (Metric.ball x.1 Rxy) (normalExt R r f) ≤
      Shepard.derivSeminorm (d + 1) (tubularNeighborhood R r δ₁) (normalExt R r f) :=
    Shepard.derivSeminorm_mono (d + 1)
      (Metric.ball_subset_closedBall.trans hcball_sub) (normalExt R r f)
      (bddAbove_iteratedFDeriv_normalExt_tubular hRr hr hadm hδ₁ hδ₁_lt hf)
  have hsemi := hmono.trans (hCE f hf)
  have hcoeff_nn : 0 ≤ (3 : ℝ) ^ (d + 1) * Rxy ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    positivity
  calc |f y - ambientTaylorPoly R r d f x y|
      ≤ ((3 : ℝ) ^ (d + 1) * Rxy ^ (d + 1) / ((d + 1).factorial : ℝ)) *
          Shepard.derivSeminorm (d + 1) (Metric.ball x.1 Rxy) (normalExt R r f) := htay
    _ ≤ ((3 : ℝ) ^ (d + 1) * Rxy ^ (d + 1) / ((d + 1).factorial : ℝ)) *
          (C_E * torusCkNorm hRr.le hr.le (d + 1) f) :=
        mul_le_mul_of_nonneg_left hsemi hcoeff_nn
    _ = C * torusCkNorm hRr.le hr.le (d + 1) f * ambientDist y x ^ (d + 1) := by
        dsimp only [C, Rxy]; ring

/-! ### 4. Lebesgue Bounds, Theorem 1 (`thm:csms-error`), and Corollary 1 -/

private lemma continuous_stencilLebesgueSum {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) : Continuous (stencilLebesgueSum h) := by
  have heq : stencilLebesgueSum h = fun x ↦
      ∑ k : σ, |(Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x| := by
    ext x; exact stencilLebesgueSum_def h x
  rw [heq]
  have hk : ∀ k : σ, Continuous (fun x ↦
      |(Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x|) := fun k ↦
    (continuous_of_mem_torusPolySpace (Submodule.IsUnisolvent.nodalBasis h k).2).abs
  fun_prop

/-- Boundedness of the active nodal Lebesgue sums defining `localLebesgueFactor`. -/
theorem bddAbove_localLebesgueFactor {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {σ : κ → Finset (Torus R r)}
    (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j)) (rad : κ → ℝ) :
    BddAbove {v : ℝ | ∃ (x : Torus R r) (j : κ),
      j ∈ torusActiveStencils σ rad x ∧ v = stencilLebesgueSum (huni j) x} := by
  have : CompactSpace (Torus R r) := compactSpace_torus hRr hr
  have hbound : ∀ j : κ, ∃ M : ℝ, ∀ x : Torus R r, stencilLebesgueSum (huni j) x ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image
      (continuous_stencilLebesgueSum (huni j)).continuousOn
    exact ⟨M, fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩⟩
  choose M hM using hbound
  refine ⟨∑ j : κ, max (M j) 0, ?_⟩
  rintro _ ⟨x, j, -, rfl⟩
  have hj_le : stencilLebesgueSum (huni j) x ≤ max (M j) 0 := (hM j x).trans (le_max_left _ _)
  exact hj_le.trans (Finset.single_le_sum (fun k _ ↦ le_max_right (M k) 0) (Finset.mem_univ j))

/-- Every active stencil Lebesgue sum is bounded above by `localLebesgueFactor`. -/
theorem stencilLebesgueSum_le_localLebesgueFactor {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {σ : κ → Finset (Torus R r)}
    (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j)) {rad : κ → ℝ} {x : Torus R r} {j : κ}
    (hj : j ∈ torusActiveStencils σ rad x) :
    stencilLebesgueSum (huni j) x ≤ localLebesgueFactor huni rad := by
  rw [localLebesgueFactor_def]
  exact le_csSup (bddAbove_localLebesgueFactor hRr hr huni rad) ⟨x, j, hj, rfl⟩

private lemma one_le_stencilLebesgueSum {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (x : Torus R r) : 1 ≤ stencilLebesgueSum h x := by
  have h1_mem : (fun _ : Torus R r ↦ (1 : ℝ)) ∈ torusPolySpace R r d :=
    mem_torusPolySpace_iff.mpr ⟨MvPolynomial.C 1, by simp, funext fun _ ↦ by simp⟩
  have hrep : (1 : ℝ) = ∑ k : σ, (Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x := by
    have hloc := congrFun (localTorusInterp_eq_self_of_mem h h1_mem) x
    rw [localTorusInterp_eq_sum_nodalBasis h] at hloc
    simpa only [one_mul] using hloc.symm
  calc (1 : ℝ) = |(1 : ℝ)| := (abs_one).symm
    _ = |∑ k : σ, (Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x| := by rw [hrep]
    _ ≤ ∑ k : σ, |(Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = stencilLebesgueSum h x := (stencilLebesgueSum_def h x).symm

/-- Whenever at least one stencil is active at some point of $\mathcal{T}_{R,r}$, the local
stability factor satisfies $1 \le \Lambda_h$. -/
theorem one_le_localLebesgueFactor {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {σ : κ → Finset (Torus R r)}
    (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j)) {rad : κ → ℝ}
    (hact : ∃ (x : Torus R r) (j : κ), j ∈ torusActiveStencils σ rad x) :
    1 ≤ localLebesgueFactor huni rad := by
  obtain ⟨x, j, hj⟩ := hact
  exact (one_le_stencilLebesgueSum (huni j) x).trans
    (stencilLebesgueSum_le_localLebesgueFactor hRr hr huni hj)

/-- **Theorem 1 (`thm:csms-error`, `eq:csms-error-bound`)**: global $L^\infty(\mathcal{T})$ error
estimate for the compactly supported multinode Shepard operator with uniform constant $C > 0$
independent of the discretization, exponent $\mu > 0$, and function $f \in C^{d+1}(\mathcal{T})$.
-/
theorem csmsOperator_error_bound {R r δ₀ δ₁ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀) (d : ℕ) :
    ∃ C > 0, ∀ {κ : Type*} [Fintype κ]
      (X : Finset (Torus R r)) (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ),
      (∀ j : κ, σ j ⊆ X) →
      (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j)) →
      (∀ j : κ, 0 < rad j) →
      (∀ x : Torus R r, (torusActiveStencils σ rad x).Nonempty) →
      maxSupportRadius rad < δ₁ →
      0 < μ →
      ∀ f : Torus R r → ℝ,
        ContDiff ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ f (torusParamLift hRr.le hr.le u)) →
        torusLInfNorm (fun x ↦ f x - csmsOperator d X σ rad μ f x) ≤
          C * localLebesgueFactor huni rad * maxSupportRadius rad ^ (d + 1) *
            torusCkNorm hRr.le hr.le (d + 1) f := by
  obtain ⟨C, hC_pos, hC_tay⟩ := exists_ambientTaylor_error_bound hRr hr hadm hδ₁ hδ₁_lt d
  refine ⟨C, hC_pos, fun {κ} _ X σ rad μ hsub huni hrad hact hρ hμ f hf ↦ ?_⟩
  obtain ⟨x₀⟩ := nonempty_torus hRr.le hr.le
  obtain ⟨j₀, hj₀⟩ := hact x₀
  have hΛ_ge_one : 1 ≤ localLebesgueFactor huni rad :=
    one_le_localLebesgueFactor hRr hr huni ⟨x₀, j₀, hj₀⟩
  have hρ_pos : 0 < maxSupportRadius rad := by
    rw [maxSupportRadius_def]
    exact (hrad j₀).trans_le
      (le_csSup (Set.finite_range rad).bddAbove (Set.mem_range_self j₀))
  have hrad_le_ρ : ∀ j : κ, rad j ≤ maxSupportRadius rad := fun j ↦ by
    rw [maxSupportRadius_def]
    exact le_csSup (Set.finite_range rad).bddAbove (Set.mem_range_self j)
  have hδ₀_le : δ₀ ≤ min r (R - r) := ((isAdmissibleTubularRadius_iff hRr hr).mp hadm).2
  have hrad_lt : ∀ j : κ, 0 < rad j ∧ rad j < 2 * (R - r) := fun j ↦ by
    refine ⟨hrad j, ?_⟩
    have h1 : rad j < δ₁ := (hrad_le_ρ j).trans_lt hρ
    have h2 : δ₀ ≤ R - r := hδ₀_le.trans (min_le_right _ _)
    linarith [sub_pos.mpr hRr]
  let B : ℝ := C * localLebesgueFactor huni rad * maxSupportRadius rad ^ (d + 1) *
    torusCkNorm hRr.le hr.le (d + 1) f
  have hB_nn : 0 ≤ B := by
    have hck := torusCkNorm_nonneg hRr.le hr.le (d + 1) f
    have hΛ_nn : 0 ≤ localLebesgueFactor huni rad := zero_le_one.trans hΛ_ge_one
    positivity
  rw [torusLInfNorm_def, Shepard.supNormOn_def]
  refine Real.sSup_le ?_ hB_nn
  rintro _ ⟨x, -, rfl⟩
  by_cases hx : x ∈ X
  · dsimp only
    rw [csmsOperator_of_mem d σ rad μ f hx, sub_self, abs_zero]
    exact hB_nn
  · have hdenom : 0 < ∑ k ∈ torusActiveStencils σ rad x,
        csmsUnnormWeight (σ k) (rad k) μ x :=
      csmsDenom_pos_of_active_nonempty hRr hr (hact x) hsub hrad_lt hμ hx
    have hw_sum := sum_csmsWeight_active_eq_one hdenom
    have hloc_err : ∀ j ∈ torusActiveStencils σ rad x,
        |f x - localTorusInterp R r d (σ j) f x| ≤ B := by
      intro j hj
      let Q := ambientTaylorPoly R r d f x
      have hQ_mem : Q ∈ torusPolySpace R r d := ambientTaylorPoly_mem_torusPolySpace R r d f x
      have hQ_rep := congrFun (localTorusInterp_eq_self_of_mem (huni j) hQ_mem) x
      have hQ_at : Q x = f x := ambientTaylorPoly_self hRr hr d f x
      have hdiff_eq : f x - localTorusInterp R r d (σ j) f x =
          localTorusInterp R r d (σ j) (Q - f) x := by
        rw [localTorusInterp_sub, Pi.sub_apply, hQ_rep, hQ_at]
      rw [hdiff_eq, localTorusInterp_eq_sum_nodalBasis (huni j)]
      have hnode_err : ∀ k : σ j, |Q k.1 - f k.1| ≤
          C * torusCkNorm hRr.le hr.le (d + 1) f * maxSupportRadius rad ^ (d + 1) := by
        intro k
        have hkx : ambientDist k.1 x < rad j := by
          have hx_k := ambientDist_lt_of_mem_torusActiveStencils hRr hr
            (hrad_lt j).1 (hrad_lt j).2 hj k.1 k.2
          simpa [ambientDist_eq_dist, dist_comm] using hx_k
        have hkx_δ₁ : ambientDist k.1 x < δ₁ := hkx.trans ((hrad_le_ρ j).trans_lt hρ)
        have htay := hC_tay f hf x k.1 hkx_δ₁
        rw [abs_sub_comm] at htay
        have hkx_nn : 0 ≤ ambientDist k.1 x := by
          rw [ambientDist_eq_dist]; exact dist_nonneg
        have hpow : ambientDist k.1 x ^ (d + 1) ≤ maxSupportRadius rad ^ (d + 1) :=
          pow_le_pow_left₀ hkx_nn (hkx.le.trans (hrad_le_ρ j)) (d + 1)
        have hck_nn : 0 ≤ C * torusCkNorm hRr.le hr.le (d + 1) f :=
          mul_nonneg hC_pos.le (torusCkNorm_nonneg hRr.le hr.le (d + 1) f)
        exact htay.trans (mul_le_mul_of_nonneg_left hpow hck_nn)
      calc |∑ k : σ j, (Q - f) k.1 * (Submodule.IsUnisolvent.nodalBasis (huni j) k :
              Torus R r → ℝ) x|
          ≤ ∑ k : σ j, |(Q - f) k.1 * (Submodule.IsUnisolvent.nodalBasis (huni j) k :
              Torus R r → ℝ) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : σ j, |Q k.1 - f k.1| *
              |(Submodule.IsUnisolvent.nodalBasis (huni j) k : Torus R r → ℝ) x| := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, Pi.sub_apply]
        _ ≤ ∑ k : σ j, (C * torusCkNorm hRr.le hr.le (d + 1) f * maxSupportRadius rad ^ (d + 1)) *
              |(Submodule.IsUnisolvent.nodalBasis (huni j) k : Torus R r → ℝ) x| :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hnode_err k) (abs_nonneg _)
        _ = (C * torusCkNorm hRr.le hr.le (d + 1) f * maxSupportRadius rad ^ (d + 1)) *
              stencilLebesgueSum (huni j) x := by
            rw [← Finset.mul_sum, stencilLebesgueSum_def]
        _ ≤ (C * torusCkNorm hRr.le hr.le (d + 1) f * maxSupportRadius rad ^ (d + 1)) *
              localLebesgueFactor huni rad := by
            have hfac_nn : 0 ≤ C * torusCkNorm hRr.le hr.le (d + 1) f *
                maxSupportRadius rad ^ (d + 1) := by
              have hck := torusCkNorm_nonneg hRr.le hr.le (d + 1) f
              positivity
            exact mul_le_mul_of_nonneg_left
              (stencilLebesgueSum_le_localLebesgueFactor hRr hr huni hj) hfac_nn
        _ = B := by simp only [B]; ring
    have hsplit : f x - csmsOperator d X σ rad μ f x =
        ∑ j ∈ torusActiveStencils σ rad x,
          csmsWeight σ rad μ j x * (f x - localTorusInterp R r d (σ j) f x) := by
      rw [csmsOperator_of_not_mem d σ rad μ f hx]
      calc f x - ∑ j ∈ torusActiveStencils σ rad x,
              csmsWeight σ rad μ j x * localTorusInterp R r d (σ j) f x
          = (∑ j ∈ torusActiveStencils σ rad x, csmsWeight σ rad μ j x) * f x -
              ∑ j ∈ torusActiveStencils σ rad x,
                csmsWeight σ rad μ j x * localTorusInterp R r d (σ j) f x := by
              rw [hw_sum, one_mul]
        _ = ∑ j ∈ torusActiveStencils σ rad x,
              (csmsWeight σ rad μ j x * f x -
                csmsWeight σ rad μ j x * localTorusInterp R r d (σ j) f x) := by
              rw [Finset.sum_mul, Finset.sum_sub_distrib]
        _ = ∑ j ∈ torusActiveStencils σ rad x,
              csmsWeight σ rad μ j x * (f x - localTorusInterp R r d (σ j) f x) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only
    rw [hsplit]
    calc |∑ j ∈ torusActiveStencils σ rad x,
            csmsWeight σ rad μ j x * (f x - localTorusInterp R r d (σ j) f x)|
        ≤ ∑ j ∈ torusActiveStencils σ rad x,
            |csmsWeight σ rad μ j x * (f x - localTorusInterp R r d (σ j) f x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ torusActiveStencils σ rad x,
            csmsWeight σ rad μ j x * |f x - localTorusInterp R r d (σ j) f x| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (csmsWeight_nonneg σ rad μ j x)]
      _ ≤ ∑ j ∈ torusActiveStencils σ rad x, csmsWeight σ rad μ j x * B :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hloc_err j hj) (csmsWeight_nonneg σ rad μ j x)
      _ = B := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Coverage-based specialization of Theorem 1 (`csmsOperator_error_bound`) for practical support
radii $R_j = \mathrm{diam}_E(\sigma_j) + H$ with $h_{X,\mathcal{T}} < H$. -/
theorem csmsOperator_error_bound_of_coverage {R r δ₀ δ₁ : ℝ} (hRr : r < R) (hr : 0 < r)
    (hadm : IsAdmissibleTubularRadius R r δ₀) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀) (d : ℕ) :
    ∃ C > 0, ∀ {κ : Type*} [Fintype κ]
      (X : Finset (Torus R r)) (σ : κ → Finset (Torus R r)) (H μ : ℝ),
      X.Nonempty → (∀ y ∈ X, ∃ j : κ, y ∈ σ j) → (∀ j : κ, σ j ⊆ X) →
      (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j)) →
      torusFillDist X < H →
      maxSupportRadius (fun j ↦ torusSupportRadius H (σ j)) < δ₁ →
      0 < μ →
      ∀ f : Torus R r → ℝ,
        ContDiff ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ f (torusParamLift hRr.le hr.le u)) →
        torusLInfNorm (fun x ↦ f x -
            csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ f x) ≤
          C * localLebesgueFactor huni (fun j ↦ torusSupportRadius H (σ j)) *
            maxSupportRadius (fun j ↦ torusSupportRadius H (σ j)) ^ (d + 1) *
            torusCkNorm hRr.le hr.le (d + 1) f := by
  obtain ⟨C, hC_pos, hC⟩ := csmsOperator_error_bound hRr hr hadm hδ₁ hδ₁_lt d
  refine ⟨C, hC_pos, fun {κ} _ X σ H μ hX hcov hsub huni hH hρ hμ f hf ↦ ?_⟩
  have hH_pos : 0 < H := (torusFillDist_nonneg X).trans_lt hH
  have hrad : ∀ j : κ, 0 < torusSupportRadius H (σ j) := fun j ↦ by
    rw [torusSupportRadius_def]
    linarith [torusStencilDiam_nonneg (σ j)]
  have hact : ∀ x : Torus R r,
      (torusActiveStencils σ (fun j ↦ torusSupportRadius H (σ j)) x).Nonempty :=
    fun x ↦ torusActiveStencils_nonempty_of_coverage hRr hr hX hcov hH x
  exact hC X σ (fun j ↦ torusSupportRadius H (σ j)) μ hsub huni hrad hact hρ hμ f hf

/-- **Corollary 1 (`cor:fill-distance-convergence`, `eq:fill-distance-order`)**: under vanishing
fill distance $h_{X_n, \mathcal{T}} \to 0$, $h < H_n \le C_H h$, bounded stencil diameters
$\mathrm{diam}_E(\sigma_{j,n}) \le C_\sigma h$, and uniformly bounded stability factor
$\Lambda_n \le \Lambda$, the CSMS operator achieves convergence order $O(h^{d+1})$. -/
theorem csmsOperator_fillDistance_convergence {R r : ℝ} (hRr : r < R) (hr : 0 < r) (d : ℕ)
    {ι : Type*} {l : Filter ι} (X : ι → Finset (Torus R r))
    (κ : ι → Type*) [∀ n, Fintype (κ n)]
    (σ : ∀ n, κ n → Finset (Torus R r)) (H : ι → ℝ) {C_H C_σ Λ : ℝ}
    (hCH : 0 < C_H) (hCσ : 0 < C_σ) (hΛ : 0 < Λ)
    (huni : ∀ n (j : κ n), IsTorusUnisolvent R r d (σ n j))
    (htend : Filter.Tendsto (fun n ↦ torusFillDist (X n)) l (𝓝 0))
    (hX_ne : ∀ᶠ n in l, (X n).Nonempty)
    (hcov : ∀ᶠ n in l, ∀ y ∈ X n, ∃ j : κ n, y ∈ σ n j)
    (hsub : ∀ᶠ n in l, ∀ j : κ n, σ n j ⊆ X n)
    (hH_gt : ∀ᶠ n in l, torusFillDist (X n) < H n)
    (hH_le : ∀ᶠ n in l, H n ≤ C_H * torusFillDist (X n))
    (hdiam : ∀ᶠ n in l, ∀ j : κ n, torusStencilDiam (σ n j) ≤ C_σ * torusFillDist (X n))
    (hΛ_le : ∀ᶠ n in l,
      localLebesgueFactor (huni n) (fun j ↦ torusSupportRadius (H n) (σ n j)) ≤ Λ) :
    ∃ C > 0, ∀ {μ : ℝ}, 0 < μ → ∀ f : Torus R r → ℝ,
      ContDiff ℝ ((d + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ f (torusParamLift hRr.le hr.le u)) →
      ∀ᶠ n in l,
        torusLInfNorm (fun x ↦ f x -
            csmsOperator d (X n) (σ n) (fun j ↦ torusSupportRadius (H n) (σ n j)) μ f x) ≤
          C * torusFillDist (X n) ^ (d + 1) * torusCkNorm hRr.le hr.le (d + 1) f := by
  let δ₀ : ℝ := min r (R - r)
  let δ₁ : ℝ := δ₀ / 2
  have hδ₀_pos : 0 < δ₀ := lt_min hr (sub_pos.mpr hRr)
  have hadm : IsAdmissibleTubularRadius R r δ₀ :=
    (isAdmissibleTubularRadius_iff hRr hr).mpr ⟨hδ₀_pos, le_rfl⟩
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  have hδ₁_lt : δ₁ < δ₀ := half_lt_self hδ₀_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    csmsOperator_error_bound_of_coverage hRr hr hadm hδ₁_pos hδ₁_lt d
  let C : ℝ := C₀ * Λ * (C_σ + C_H) ^ (d + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {μ} hμ f hf ↦ ?_⟩
  have hsmall : ∀ᶠ n in l, (C_σ + C_H) * torusFillDist (X n) < δ₁ := by
    have ht : Filter.Tendsto (fun n ↦ (C_σ + C_H) * torusFillDist (X n)) l (𝓝 0) := by
      simpa only [mul_zero] using htend.const_mul (C_σ + C_H)
    exact ht.eventually (Iio_mem_nhds hδ₁_pos)
  filter_upwards [hsmall, hX_ne, hcov, hsub, hH_gt, hH_le, hdiam, hΛ_le] with
    n hn_sm hn_ne hn_cov hn_sub hn_Hgt hn_Hle hn_diam hn_Λ
  have ⟨y₀, hy₀⟩ := hn_ne
  obtain ⟨j₀, -⟩ := hn_cov y₀ hy₀
  have hκ_ne : Nonempty (κ n) := ⟨j₀⟩
  let rad : κ n → ℝ := fun j ↦ torusSupportRadius (H n) (σ n j)
  have hrad_le : ∀ j : κ n, rad j ≤ (C_σ + C_H) * torusFillDist (X n) := fun j ↦ by
    simp only [rad, torusSupportRadius_def]
    linarith [hn_diam j]
  have hρ_le : maxSupportRadius rad ≤ (C_σ + C_H) * torusFillDist (X n) := by
    rw [maxSupportRadius_def]
    exact csSup_le (Set.range_nonempty rad) fun _ ⟨j, hj⟩ ↦ hj ▸ hrad_le j
  have hρ_nn : 0 ≤ maxSupportRadius rad := by
    rw [maxSupportRadius_def]
    have h0 : 0 ≤ rad j₀ := by
      simp only [rad, torusSupportRadius_def]
      linarith [torusStencilDiam_nonneg (σ n j₀), (torusFillDist_nonneg (X n)).trans_lt hn_Hgt]
    exact h0.trans (le_csSup (Set.finite_range rad).bddAbove (Set.mem_range_self j₀))
  have hρ_lt : maxSupportRadius rad < δ₁ := hρ_le.trans_lt hn_sm
  have h_err := hC₀ (X n) (σ n) (H n) μ hn_ne hn_cov hn_sub (huni n) hn_Hgt hρ_lt hμ f hf
  have hpow_le : maxSupportRadius rad ^ (d + 1) ≤
      ((C_σ + C_H) * torusFillDist (X n)) ^ (d + 1) :=
    pow_le_pow_left₀ hρ_nn hρ_le (d + 1)
  have hΛ_nn : 0 ≤ localLebesgueFactor (huni n) rad := by
    obtain ⟨x_pt⟩ := nonempty_torus hRr.le hr.le
    obtain ⟨j_pt, hj_pt⟩ :=
      torusActiveStencils_nonempty_of_coverage hRr hr hn_ne hn_cov hn_Hgt x_pt
    exact zero_le_one.trans (one_le_localLebesgueFactor hRr hr (huni n) ⟨x_pt, j_pt, hj_pt⟩)
  have h1 : C₀ * localLebesgueFactor (huni n) rad * maxSupportRadius rad ^ (d + 1) ≤
      C₀ * Λ * ((C_σ + C_H) * torusFillDist (X n)) ^ (d + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hn_Λ hC₀_pos.le) hpow_le
      (pow_nonneg hρ_nn _) (by positivity)
  have hck_nn := torusCkNorm_nonneg hRr.le hr.le (d + 1) f
  calc torusLInfNorm (fun x ↦ f x -
          csmsOperator d (X n) (σ n) (fun j ↦ torusSupportRadius (H n) (σ n j)) μ f x)
      ≤ C₀ * localLebesgueFactor (huni n) rad * maxSupportRadius rad ^ (d + 1) *
          torusCkNorm hRr.le hr.le (d + 1) f := h_err
    _ ≤ C₀ * Λ * ((C_σ + C_H) * torusFillDist (X n)) ^ (d + 1) *
          torusCkNorm hRr.le hr.le (d + 1) f :=
        mul_le_mul_of_nonneg_right h1 hck_nn
    _ = C * torusFillDist (X n) ^ (d + 1) * torusCkNorm hRr.le hr.le (d + 1) f := by
        simp only [C, mul_pow]; ring

/-! ### 5. Joint Non-Vacuity Witnesses on $\mathcal{T}_{3,1}$ -/

private lemma isTorusUnisolvent_zero_singleton {R r : ℝ} (x₀ : Torus R r) :
    IsTorusUnisolvent R r 0 {x₀} := by
  rw [isTorusUnisolvent_iff, Submodule.isUnisolvent_iff]
  constructor
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    apply Subtype.ext
    ext x
    obtain ⟨p, hp_deg, rfl⟩ := mem_torusPolySpace_iff.mp hf
    obtain ⟨q, hq_deg, rfl⟩ := mem_torusPolySpace_iff.mp hg
    have hconst : ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ 0 →
        ∀ y : Torus R r, torusEvalLM R r P y = P.coeff 0 := fun P hP y ↦ by
      have hP0 : ∀ α ∈ P.support, α = 0 := fun α hα ↦ by
        have hdeg := (MvPolynomial.le_totalDegree hα).trans_eq (Nat.le_zero.mp hP)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
        ext i
        have hi : α i ≤ ∑ j : Fin 3, α j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [torusEvalLM_apply]
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      rcases P.support.eq_empty_or_nonempty with hPe | ⟨α₀, hα₀⟩
      · have h0 : P.coeff 0 = 0 :=
          MvPolynomial.notMem_support_iff.mp (by rw [hPe]; exact Finset.notMem_empty 0)
        simp [hPe, h0]
      · have hsup : P.support = {0} := by
          ext α
          refine ⟨fun hα ↦ Finset.mem_singleton.mpr (hP0 α hα), fun hα ↦ ?_⟩
          rw [Finset.mem_singleton.mp hα, ← hP0 α₀ hα₀]
          exact hα₀
        simp [hsup]
    have hx₀ := congrFun hfg ⟨x₀, Finset.mem_singleton_self x₀⟩
    simp only [Submodule.nodalEvalMap_apply, torusPointEvalLM_apply] at hx₀
    dsimp only
    rw [hconst p hp_deg x, hconst q hq_deg x]
    rw [hconst p hp_deg x₀, hconst q hq_deg x₀] at hx₀
    exact hx₀
  · intro y
    let c : ℝ := y ⟨x₀, Finset.mem_singleton_self x₀⟩
    have hc_mem : (fun _ : Torus R r ↦ c) ∈ torusPolySpace R r 0 :=
      mem_torusPolySpace_iff.mpr ⟨MvPolynomial.C c, by simp, funext fun _ ↦ by simp⟩
    refine ⟨⟨fun _ ↦ c, hc_mem⟩, funext fun z ↦ ?_⟩
    have hz : z = ⟨x₀, Finset.mem_singleton_self x₀⟩ :=
      Subtype.ext (Finset.mem_singleton.mp z.2)
    simp [hz, c]

/-- **Joint non-vacuity witness on $\mathcal{T}_{3,1}$**: an explicit $6 \times 24$ angular grid
with singleton stencils ($d = 0$), support radii $4/5$, tubular radii $\delta_1 = 9/10 < 1 =
\delta_0$, and $\mu = 4$ jointly satisfies every hypothesis of Theorem 1
(`csmsOperator_error_bound`), $1 \le \Lambda_h$, constant reproduction, and the $L^\infty$ bound.
-/
theorem errorEstimate_nonvacuity_torus31 :
    let grid : Fin 6 × Fin 24 → Torus 3 1 := fun p ↦
      torusParamLift (by norm_num) (by norm_num)
        (WithLp.toLp 2 ![(p.1 : ℝ) * (Real.pi / 3), (p.2 : ℝ) * (Real.pi / 12)])
    let X : Finset (Torus 3 1) := Finset.univ.image grid
    let σ : Fin 6 × Fin 24 → Finset (Torus 3 1) := fun p ↦ {grid p}
    let rad : Fin 6 × Fin 24 → ℝ := fun _ ↦ 4 / 5
    let μ : ℝ := 4
    ∃ C > 0,
      IsAdmissibleTubularRadius 3 1 1 ∧
      (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧
      (∀ j, σ j ⊆ X) ∧
      (∀ j, IsTorusUnisolvent 3 1 0 (σ j)) ∧
      (∀ j, 0 < rad j) ∧
      (∀ x, (torusActiveStencils σ rad x).Nonempty) ∧
      maxSupportRadius rad < 9 / 10 ∧
      (0 : ℝ) < μ ∧
      ∀ (huni : ∀ j, IsTorusUnisolvent 3 1 0 (σ j)),
        1 ≤ localLebesgueFactor huni rad ∧
        (∀ p ∈ torusPolySpace 3 1 0, csmsOperator 0 X σ rad μ p = p) ∧
        ∀ f : Torus 3 1 → ℝ,
          ContDiff ℝ ((0 + 1 : ℕ) : WithTop ℕ∞)
            (fun u ↦ f (torusParamLift (by norm_num) (by norm_num) u)) →
          torusLInfNorm (fun x ↦ f x - csmsOperator 0 X σ rad μ f x) ≤
            C * localLebesgueFactor huni rad * maxSupportRadius rad ^ (0 + 1) *
              torusCkNorm (by norm_num) (by norm_num) (0 + 1) f := by
  intro grid X σ rad μ
  have hRr : (1 : ℝ) < 3 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hadm : IsAdmissibleTubularRadius 3 1 1 :=
    (isAdmissibleTubularRadius_iff hRr hr).mpr ⟨by norm_num, by norm_num⟩
  have hδ₁ : (0 : ℝ) < 9 / 10 := by norm_num
  have hδ₁_lt : (9 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨C, hC_pos, hC⟩ := csmsOperator_error_bound hRr hr hadm hδ₁ hδ₁_lt 0
  have hsub : ∀ j, σ j ⊆ X := fun j ↦
    Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have huni0 : ∀ j, IsTorusUnisolvent 3 1 0 (σ j) := fun j ↦
    isTorusUnisolvent_zero_singleton (grid j)
  have hrad : ∀ j, 0 < rad j := fun _ ↦ by norm_num
  have hact : ∀ x, (torusActiveStencils σ rad x).Nonempty := fun x ↦ by
    obtain ⟨u, hu⟩ := torusParamLift_surjective hRr hr x
    let k₀ : ℤ := round (u 0 / (Real.pi / 3))
    let k₁ : ℤ := round (u 1 / (Real.pi / 12))
    let i₀ : Fin 6 := ⟨Int.toNat (k₀ % 6), by omega⟩
    let j₀ : Fin 24 := ⟨Int.toNat (k₁ % 24), by omega⟩
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(k₀ : ℝ) * (Real.pi / 3), (k₁ : ℝ) * (Real.pi / 12)]
    have hi₀_eq : ((i₀ : ℕ) : ℤ) = k₀ % 6 := Int.toNat_of_nonneg (by omega)
    have hj₀_eq : ((j₀ : ℕ) : ℤ) = k₁ % 24 := Int.toNat_of_nonneg (by omega)
    have hk₀_eq : (k₀ : ℝ) = (i₀ : ℝ) + 6 * ((k₀ / 6 : ℤ) : ℝ) := by
      have hz : k₀ = k₀ % 6 + 6 * (k₀ / 6) := by omega
      exact_mod_cast (by rw [hi₀_eq]; exact hz)
    have hk₁_eq : (k₁ : ℝ) = (j₀ : ℝ) + 24 * ((k₁ / 24 : ℤ) : ℝ) := by
      have hz : k₁ = k₁ % 24 + 24 * (k₁ / 24) := by omega
      exact_mod_cast (by rw [hj₀_eq]; exact hz)
    have hshift_eq : v =
        WithLp.toLp 2 ![(i₀ : ℝ) * (Real.pi / 3), (j₀ : ℝ) * (Real.pi / 12)] +
          WithLp.toLp 2 (fun idx : Fin 2 ↦
            ((match idx with | 0 => k₀ / 6 | 1 => k₁ / 24 : ℤ) : ℝ) * (2 * Real.pi)) := by
      ext idx
      fin_cases idx
      · dsimp only [v]
        change (k₀ : ℝ) * (Real.pi / 3) =
          (i₀ : ℝ) * (Real.pi / 3) + ((k₀ / 6 : ℤ) : ℝ) * (2 * Real.pi)
        rw [hk₀_eq]; ring
      · dsimp only [v]
        change (k₁ : ℝ) * (Real.pi / 12) =
          (j₀ : ℝ) * (Real.pi / 12) + ((k₁ / 24 : ℤ) : ℝ) * (2 * Real.pi)
        rw [hk₁_eq]; ring
    have hgrid_eq : grid (i₀, j₀) = torusParamLift hRr.le hr.le v := by
      dsimp only [grid]
      rw [hshift_eq, torusParamLift_add_int_mul_two_pi]
    have hπ3 : 0 < Real.pi / 3 := by positivity
    have hπ12 : 0 < Real.pi / 12 := by positivity
    have hdiff0 : |v 0 - u 0| ≤ Real.pi / 6 := by
      have h1 : v 0 - u 0 = ((k₀ : ℝ) - u 0 / (Real.pi / 3)) * (Real.pi / 3) := by
        dsimp only [v]
        change (k₀ : ℝ) * (Real.pi / 3) - u 0 = ((k₀ : ℝ) - u 0 / (Real.pi / 3)) * (Real.pi / 3)
        field_simp [hπ3.ne']
      rw [h1, abs_mul, abs_of_pos hπ3]
      have hround : |(k₀ : ℝ) - u 0 / (Real.pi / 3)| ≤ 1 / 2 := by
        simpa [k₀, abs_sub_comm] using abs_sub_round (u 0 / (Real.pi / 3))
      linarith [mul_le_mul_of_nonneg_right hround hπ3.le]
    have hdiff1 : |v 1 - u 1| ≤ Real.pi / 24 := by
      have h1 : v 1 - u 1 = ((k₁ : ℝ) - u 1 / (Real.pi / 12)) * (Real.pi / 12) := by
        dsimp only [v]
        change (k₁ : ℝ) * (Real.pi / 12) - u 1 =
          ((k₁ : ℝ) - u 1 / (Real.pi / 12)) * (Real.pi / 12)
        field_simp [hπ12.ne']
      rw [h1, abs_mul, abs_of_pos hπ12]
      have hround : |(k₁ : ℝ) - u 1 / (Real.pi / 12)| ≤ 1 / 2 := by
        simpa [k₁, abs_sub_comm] using abs_sub_round (u 1 / (Real.pi / 12))
      linarith [mul_le_mul_of_nonneg_right hround hπ12.le]
    have hsin0 : Real.sin ((v 0 - u 0) / 2) ^ 2 ≤ (Real.pi / 12) ^ 2 := by
      have ha : |Real.sin ((v 0 - u 0) / 2)| ≤ Real.pi / 12 := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hsin1 : Real.sin ((v 1 - u 1) / 2) ^ 2 ≤ (Real.pi / 48) ^ 2 := by
      have ha : |Real.sin ((v 1 - u 1) / 2)| ≤ Real.pi / 48 := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hc_v : 0 ≤ 3 + 1 * Real.cos (v 0) ∧ 3 + 1 * Real.cos (v 0) ≤ 4 :=
      ⟨by linarith [Real.neg_one_le_cos (v 0)], by linarith [Real.cos_le_one (v 0)]⟩
    have hc_u : 0 ≤ 3 + 1 * Real.cos (u 0) ∧ 3 + 1 * Real.cos (u 0) ≤ 4 :=
      ⟨by linarith [Real.neg_one_le_cos (u 0)], by linarith [Real.cos_le_one (u 0)]⟩
    have hdist_sq : ambientDist x (grid (i₀, j₀)) ^ 2 < (4 / 5 : ℝ) ^ 2 := by
      rw [← hu, hgrid_eq, ambientDist_eq_norm_sub, coe_torusParamLift, coe_torusParamLift,
        norm_sub_rev, norm_torusParamRaw_sub_sq 3 1 v u]
      have hterm0 : 4 * (1 : ℝ) ^ 2 * Real.sin ((v 0 - u 0) / 2) ^ 2 ≤ Real.pi ^ 2 / 36 := by
        have h := mul_le_mul_of_nonneg_left hsin0 (by norm_num : (0 : ℝ) ≤ 4 * (1 : ℝ) ^ 2)
        linarith
      have hterm1 : 4 * (3 + 1 * Real.cos (v 0)) * (3 + 1 * Real.cos (u 0)) *
          Real.sin ((v 1 - u 1) / 2) ^ 2 ≤ Real.pi ^ 2 / 36 := by
        have hprod : 4 * (3 + 1 * Real.cos (v 0)) * (3 + 1 * Real.cos (u 0)) ≤ 64 := by
          nlinarith [hc_v.1, hc_v.2, hc_u.1, hc_u.2]
        have h := mul_le_mul hprod hsin1 (sq_nonneg _) (by norm_num)
        linarith
      have hπ_sq : Real.pi ^ 2 < 3.15 ^ 2 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le two_ne_zero
      nlinarith
    have hdist_lt : ambientDist x (grid (i₀, j₀)) < 4 / 5 := by
      have hdist_nn : 0 ≤ ambientDist x (grid (i₀, j₀)) := by
        rw [ambientDist_eq_dist]; exact dist_nonneg
      nlinarith [hdist_sq, hdist_nn]
    refine ⟨(i₀, j₀), mem_torusActiveStencils_iff.mpr
      (mem_interior_torusStencilSupport_of_forall_lt fun y hy ↦ ?_)⟩
    rw [Finset.mem_singleton.mp hy]
    exact hdist_lt
  have hρ_lt : maxSupportRadius rad < 9 / 10 := by
    rw [maxSupportRadius_def]
    have hle : sSup (Set.range rad) ≤ 4 / 5 :=
      Real.sSup_le (fun _ ⟨_, hj⟩ ↦ hj ▸ le_rfl) (by norm_num)
    linarith
  refine ⟨C, hC_pos, hadm, hδ₁, hδ₁_lt, hsub, huni0, hrad, hact, hρ_lt, by norm_num,
    fun huni ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨j₀, hj₀⟩ := hact (grid (0, 0))
    exact one_le_localLebesgueFactor hRr hr huni ⟨grid (0, 0), j₀, hj₀⟩
  · intro p hp
    refine csmsOperator_reproduce_poly huni (fun x hx ↦ ?_) hp
    exact csmsDenom_pos_of_active_nonempty hRr hr (hact x) hsub
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num) hx
  · intro f hf
    exact hC X σ rad μ hsub huni hrad hact hρ_lt (by norm_num) f hf

/-- **Degree-1 unisolvency witness on $\mathcal{T}_{3,1}$**: the 4-point stencil
`{(4,0,0), (0,4,0), (3,0,1), (2,0,0)}` has cardinality `torusDimFormula 1 = 4` and is
unisolvent for $\mathcal{H}_1(\mathcal{T}_{3,1})$. -/
theorem isTorusUnisolvent_torus31_deg1_witness :
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 1]
    let p₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    have hp₀ : p₀ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (4 ^ 2 + 0 ^ 2) - 3) ^ 2 + 0 ^ 2 = 1 ^ 2
      rw [show (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    have hp₁ : p₁ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (0 ^ 2 + 4 ^ 2) - 3) ^ 2 + 0 ^ 2 = 1 ^ 2
      rw [show (0 : ℝ) ^ 2 + 4 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    have hp₂ : p₂ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (3 ^ 2 + 0 ^ 2) - 3) ^ 2 + 1 ^ 2 = 1 ^ 2
      rw [show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    have hp₃ : p₃ ∈ torusSet 3 1 := by
      rw [mem_torusSet_iff]; change (Real.sqrt (2 ^ 2 + 0 ^ 2) - 3) ^ 2 + 0 ^ 2 = 1 ^ 2
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
    let x₀ : Torus 3 1 := ⟨p₀, hp₀⟩
    let x₁ : Torus 3 1 := ⟨p₁, hp₁⟩
    let x₂ : Torus 3 1 := ⟨p₂, hp₂⟩
    let x₃ : Torus 3 1 := ⟨p₃, hp₃⟩
    let σ : Finset (Torus 3 1) := {x₀, x₁, x₂, x₃}
    σ.card = torusDimFormula 1 ∧ IsTorusUnisolvent 3 1 1 σ := by
  intro p₀ p₁ p₂ p₃ hp₀ hp₁ hp₂ hp₃ x₀ x₁ x₂ x₃ σ
  have hne0 : ∀ {a b : Torus 3 1}, (a : EuclideanSpace ℝ (Fin 3)) 0 ≠
      (b : EuclideanSpace ℝ (Fin 3)) 0 → a ≠ b := fun hne h ↦
    hne (congrArg (fun x : Torus 3 1 ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) h)
  have h01 : x₀ ≠ x₁ := hne0 (by change (4 : ℝ) ≠ 0; norm_num)
  have h02 : x₀ ≠ x₂ := hne0 (by change (4 : ℝ) ≠ 3; norm_num)
  have h03 : x₀ ≠ x₃ := hne0 (by change (4 : ℝ) ≠ 2; norm_num)
  have h12 : x₁ ≠ x₂ := hne0 (by change (0 : ℝ) ≠ 3; norm_num)
  have h13 : x₁ ≠ x₃ := hne0 (by change (0 : ℝ) ≠ 2; norm_num)
  have h23 : x₂ ≠ x₃ := hne0 (by change (3 : ℝ) ≠ 2; norm_num)
  have hcard : σ.card = 4 := by
    dsimp only [σ]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hdim_form : torusDimFormula 1 = 4 := torusDimFormula_table.2.1
  refine ⟨hcard.trans hdim_form.symm, ?_⟩
  have hRr : (1 : ℝ) < 3 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have := moduleFinite_torusPolySpace hRr hr 1
  have hdim : Module.finrank ℝ (torusPolySpace 3 1 1) = Fintype.card σ := by
    rw [finrank_torusPolySpace hRr hr 1, hdim_form, Fintype.card_coe, hcard]
  rw [isTorusUnisolvent_iff,
    Submodule.isUnisolvent_iff_forall_eq_zero (fun y : σ ↦ torusPointEvalLM y.1) hdim]
  intro f hf hzero
  obtain ⟨q, hq_deg, rfl⟩ := mem_torusPolySpace_iff.mp hf
  let s₁ : Finset (Fin 3 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1}
  have hs₁ : ∀ α ∈ q.support, α ∈ s₁ := fun α hα ↦ by
    have hdeg : α 0 + α 1 + α 2 ≤ 1 := by
      have h1 := (MvPolynomial.le_totalDegree hα).trans hq_deg
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
      exact h1
    have hcases : (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) ∨ (α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0) ∨
        (α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 0) ∨ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 1) := by omega
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have h0 : α = 0 := by ext i; fin_cases i <;> simp [a, b, c]
      simp [s₁, h0]
    · have h0 : α = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [a, b, c]
      simp [s₁, h0]
    · have h0 : α = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [a, b, c]
      simp [s₁, h0]
    · have h0 : α = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [a, b, c]
      simp [s₁, h0]
  let c₀ := q.coeff 0
  let c₁ := q.coeff (Finsupp.single 0 1)
  let c₂ := q.coeff (Finsupp.single 1 1)
  let c₃ := q.coeff (Finsupp.single 2 1)
  have heval_eq : ∀ y : Torus 3 1, torusEvalLM 3 1 q y =
      c₀ + c₁ * (y : EuclideanSpace ℝ (Fin 3)) 0 +
        c₂ * (y : EuclideanSpace ℝ (Fin 3)) 1 +
        c₃ * (y : EuclideanSpace ℝ (Fin 3)) 2 := fun y ↦ by
    rw [torusEvalLM_apply]
    conv_lhs => rw [q.as_sum]
    rw [Finset.sum_subset hs₁ (fun α _ hna ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hna, map_zero])]
    have hd0 : ∀ i : Fin 3, (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := fun i h ↦ by
      have := congrFun (congrArg DFunLike.coe h) i; simp at this
    have hd : ∀ i j : Fin 3, i ≠ j → Finsupp.single i 1 ≠ Finsupp.single j 1 := fun i j hij h ↦
      hij ((Finsupp.single_left_inj (one_ne_zero)).mp h)
    dsimp only [s₁]
    rw [Finset.sum_insert (by simp [hd0]),
      Finset.sum_insert (by simp [hd 0 1 (by decide), hd 0 2 (by decide)]),
      Finset.sum_insert (by simp [hd 1 2 (by decide)]), Finset.sum_singleton]
    have heval_mon : ∀ (α : Fin 3 →₀ ℕ) (c : ℝ),
        MvPolynomial.eval (y : EuclideanSpace ℝ (Fin 3)).ofLp
          (MvPolynomial.monomial α c) =
          c * ((y : EuclideanSpace ℝ (Fin 3)) 0 ^ α 0 * (y : EuclideanSpace ℝ (Fin 3)) 1 ^ α 1 *
            (y : EuclideanSpace ℝ (Fin 3)) 2 ^ α 2) := fun α c ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
    simp only [map_add]
    simp_rw [heval_mon]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, Finsupp.single_eq_same,
      pow_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), one_mul]
    dsimp only [c₀, c₁, c₂, c₃]
    ring
  have hz0 := hzero ⟨x₀, by simp [σ]⟩
  have hz1 := hzero ⟨x₁, by simp [σ]⟩
  have hz2 := hzero ⟨x₂, by simp [σ]⟩
  have hz3 := hzero ⟨x₃, by simp [σ]⟩
  simp only [torusPointEvalLM_apply, heval_eq] at hz0 hz1 hz2 hz3
  have e0 : c₀ + c₁ * 4 + c₂ * 0 + c₃ * 0 = 0 := by simpa [x₀, p₀] using hz0
  have e1 : c₀ + c₁ * 0 + c₂ * 4 + c₃ * 0 = 0 := by simpa [x₁, p₁] using hz1
  have e2 : c₀ + c₁ * 3 + c₂ * 0 + c₃ * 1 = 0 := by simpa [x₂, p₂] using hz2
  have e3 : c₀ + c₁ * 2 + c₂ * 0 + c₃ * 0 = 0 := by simpa [x₃, p₃] using hz3
  have hc0 : c₀ = 0 := by linarith
  have hc1 : c₁ = 0 := by linarith
  have hc2 : c₂ = 0 := by linarith
  have hc3 : c₃ = 0 := by linarith
  ext y
  rw [heval_eq y, hc0, hc1, hc2, hc3]
  simp

end Papers.arxiv_2609_02259

end
