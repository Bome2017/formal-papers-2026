module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tao, "Counterexamples to Whole-Sequence
   Convergence of Variable-Smoothing Full-Splitting Methods", arXiv:2608.20859,
   https://arxiv.org/abs/2608.20859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.GlaeserWhitney
public import Papers.arxiv_2608_20859.Algorithm
public import Papers.arxiv_2608_20859.SpiralEstimates
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries

/-!
# Basic Spiral Counterexample to Whole-Sequence Convergence of S-FSPS

This module formalizes Section 4.1 (`\label{thm:main-counterexample}` and the square-summability
remark at lines 1826–1838) of Min Tao, *Counterexamples to Whole-Sequence Convergence of
Variable-Smoothing Full-Splitting Methods*, `arXiv:2608.20859`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_20859.lift3`, `Papers.arxiv_2608_20859.proj23`,
  `Papers.arxiv_2608_20859.proj23CLM`, `Papers.arxiv_2608_20859.liftedUnitCircle`:
  coordinate embedding `(t, p) ↦ (t, p_1, p_2)`, projection `(x_1, x_2, x_3) ↦ (x_2, x_3)`,
  gradient chain rule on `ℝ³`, and asymptotic cluster/divergence properties of `{1} × {p^k}`.
- `Papers.arxiv_2608_20859.l1Norm2`, `Papers.arxiv_2608_20859.unitBoxSymm2`,
  `Papers.arxiv_2608_20859.fenchelConjugate_l1Norm2`,
  `Papers.arxiv_2608_20859.proximalOp_fenchelConjugate_l1Norm2`:
  two-dimensional `ℓ₁` norm, conjugate indicator `ι_{[-1, 1]²}`, proximal projection identity, and
  subdifferential / minimum-norm distance formulas.
- `Papers.arxiv_2608_20859.gammaSeq_isSFSPSSchedule`,
  `Papers.arxiv_2608_20859.gammaSeq_sq_summable`,
  `Papers.arxiv_2608_20859.exists_spiral_whitney_potential`:
  smoothing-schedule admissibility, square-summability `∑ γ_k² < +∞`, and `C^{1,1}` Glaeser–Whitney
  realization of the spiral jet with gradient Lipschitz constant at most `1`.
- `Papers.arxiv_2608_20859.basicSet`, `Papers.arxiv_2608_20859.basicOpA`,
  `Papers.arxiv_2608_20859.basicOpK`, `Papers.arxiv_2608_20859.basicFuncF`,
  `Papers.arxiv_2608_20859.exists_basic_counterexample_instance`,
  `Papers.arxiv_2608_20859.main_counterexample`:
  concrete `n = 3, s = 2, p = 3` instance and main counterexample theorem.

## Source correspondence

Anchored to `FGCounter20260827f.tex` (Section 4.1, L1405–1838):

- `\label{thm:main-counterexample}` (L1407–1813): `exists_spiral_whitney_potential`,
  `exists_basic_counterexample_instance`, `main_counterexample`.
- Remark on square-summable smoothing schedules (L1826–1838): `gammaSeq_sq_summable`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2608_20859

/-! ### 3D/2D coordinate lift, projection, and lifted spiral asymptotics -/

section LiftAndProjection

/-- Coordinate embedding `(t, p) ↦ (t, p 0, p 1)` from `ℝ × ℝ²` into `ℝ³`. -/
noncomputable def lift3 (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t, p 0, p 1]

/-- Definitional unfolding of `lift3`. -/
theorem lift3_def (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lift3 t p = WithLp.toLp 2 ![t, p 0, p 1] := by rfl

@[simp, grind =]
theorem lift3_apply_zero (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : lift3 t p 0 = t := by rfl

@[simp, grind =]
theorem lift3_apply_one (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : lift3 t p 1 = p 0 := by rfl

@[simp, grind =]
theorem lift3_apply_two (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : lift3 t p 2 = p 1 := by rfl

@[simp]
theorem lift3_zero_zero : lift3 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

theorem lift3_add (t₁ t₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    lift3 (t₁ + t₂) (p₁ + p₂) = lift3 t₁ p₁ + lift3 t₂ p₂ := by
  ext i
  fin_cases i <;> simp

theorem lift3_sub (t₁ t₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    lift3 (t₁ - t₂) (p₁ - p₂) = lift3 t₁ p₁ - lift3 t₂ p₂ := by
  ext i
  fin_cases i <;> simp

theorem lift3_neg (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lift3 (-t) (-p) = -lift3 t p := by
  ext i
  fin_cases i <;> simp

theorem lift3_smul (c t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lift3 (c * t) (c • p) = c • lift3 t p := by
  ext i
  fin_cases i <;> simp

/-- Injectivity of `p ↦ lift3 t p` for every `t : ℝ`. -/
theorem lift3_injective (t : ℝ) : Function.Injective (lift3 t) := by
  intro p q hpq
  ext i
  fin_cases i
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hpq
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hpq

/-- Inner-product decomposition for `lift3`. -/
theorem inner_lift3 (t₁ t₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪lift3 t₁ p₁, lift3 t₂ p₂⟫_ℝ = t₁ * t₂ + ⟪p₁, p₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, lift3_apply_zero,
    lift3_apply_one, lift3_apply_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Squared-norm decomposition `‖lift3 t p‖² = t² + ‖p‖²`. -/
theorem norm_lift3_sq (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖lift3 t p‖ ^ 2 = t ^ 2 + ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp [add_assoc]

@[simp]
theorem norm_lift3_zero (p : EuclideanSpace ℝ (Fin 2)) : ‖lift3 0 p‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_lift3_sq]
  ring

@[simp]
theorem norm_lift3_sub_lift3_same (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖lift3 t p - lift3 t q‖ = ‖p - q‖ := by
  rw [← lift3_sub, sub_self, norm_lift3_zero]

/-- Continuity of `p ↦ lift3 t p`. -/
theorem continuous_lift3 (t : ℝ) : Continuous (lift3 t) := by
  refine continuous_iff_continuousAt.2 fun p ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, ?_⟩
  intro q hqp
  simpa only [dist_eq_norm, norm_lift3_sub_lift3_same] using hqp

/-- Coordinate projection `(x 0, x 1, x 2) ↦ (x 1, x 2)` from `ℝ³` onto `ℝ²`. -/
noncomputable def proj23 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 2]

/-- Definitional unfolding of `proj23`. -/
theorem proj23_def (x : EuclideanSpace ℝ (Fin 3)) :
    proj23 x = WithLp.toLp 2 ![x 1, x 2] := by rfl

@[simp, grind =]
theorem proj23_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : proj23 x 0 = x 1 := by rfl

@[simp, grind =]
theorem proj23_apply_one (x : EuclideanSpace ℝ (Fin 3)) : proj23 x 1 = x 2 := by rfl

@[simp]
theorem proj23_lift3 (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : proj23 (lift3 t p) = p := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem lift3_proj23 (x : EuclideanSpace ℝ (Fin 3)) : lift3 (x 0) (proj23 x) = x := by
  ext i
  fin_cases i <;> simp

theorem proj23_add (x y : EuclideanSpace ℝ (Fin 3)) : proj23 (x + y) = proj23 x + proj23 y := by
  ext i
  fin_cases i <;> simp

theorem proj23_sub (x y : EuclideanSpace ℝ (Fin 3)) : proj23 (x - y) = proj23 x - proj23 y := by
  ext i
  fin_cases i <;> simp

theorem proj23_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : proj23 (c • x) = c • proj23 x := by
  ext i
  fin_cases i <;> simp

/-- Norm contraction `‖proj23 x‖ ≤ ‖x‖`. -/
theorem norm_proj23_le (x : EuclideanSpace ℝ (Fin 3)) : ‖proj23 x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hdecomp : ‖x‖ ^ 2 = x 0 ^ 2 + ‖proj23 x‖ ^ 2 := by
    conv_lhs => rw [← lift3_proj23 x, norm_lift3_sq]
  linarith [sq_nonneg (x 0)]

/-- Continuous linear map packaging of `proj23 : ℝ³ →L[ℝ] ℝ²`. -/
noncomputable def proj23CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := proj23
      map_add' := proj23_add
      map_smul' := proj23_smul }
    1 (fun x ↦ by
      change ‖proj23 x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_proj23_le x)

@[simp]
theorem proj23CLM_apply (x : EuclideanSpace ℝ (Fin 3)) : proj23CLM x = proj23 x := by rfl

/-- Adjoint identity `proj23CLM.adjoint v = (0, v 0, v 1)`. -/
@[simp]
theorem proj23CLM_adjoint_apply (v : EuclideanSpace ℝ (Fin 2)) :
    proj23CLM.adjoint v = lift3 0 v := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, proj23CLM_apply]
  conv_rhs => rw [← lift3_proj23 x, inner_lift3, zero_mul, zero_add]

/-- Gradient chain rule for `x ↦ φ (proj23 x)` on `ℝ³`. -/
theorem hasGradientAt_comp_proj23 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : HasGradientAt φ g (proj23 x)) :
    HasGradientAt (fun y ↦ φ (proj23 y)) (lift3 0 g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hφ ⊢
  have hcomp : HasFDerivAt (fun y ↦ φ (proj23CLM y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g).comp proj23CLM) x :=
    hφ.comp x proj23CLM.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, proj23CLM_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [← proj23CLM_apply, ← ContinuousLinearMap.adjoint_inner_left, proj23CLM_adjoint_apply]

/-- Gradient formula `∇(φ ∘ proj23)(x) = lift3 0 (∇φ(proj23 x))` when `φ` is differentiable at
`proj23 x`. -/
theorem gradient_comp_proj23 {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : DifferentiableAt ℝ φ (proj23 x)) :
    gradient (fun y ↦ φ (proj23 y)) x = lift3 0 (gradient φ (proj23 x)) :=
  (hasGradientAt_comp_proj23 hφ.hasGradientAt).gradient

/-- Identification of `closedUnitBall2` with `Metric.closedBall 0 1`. -/
theorem closedUnitBall2_eq_closedBall :
    closedUnitBall2 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p
  simp [dist_zero_right]

theorem closedUnitBall2_nonempty : closedUnitBall2.Nonempty :=
  ⟨0, by simp⟩

theorem convex_closedUnitBall2 : Convex ℝ closedUnitBall2 := by
  rw [closedUnitBall2_eq_closedBall]
  exact convex_closedBall 0 1

theorem isCompact_closedUnitBall2 : IsCompact closedUnitBall2 := by
  rw [closedUnitBall2_eq_closedBall]
  exact isCompact_closedBall 0 1

theorem isClosed_closedUnitBall2 : IsClosed closedUnitBall2 :=
  isCompact_closedUnitBall2.isClosed

theorem unitCircle2_subset_closedUnitBall2 : unitCircle2 ⊆ closedUnitBall2 := by
  intro p hp
  simp [mem_unitCircle2.mp hp]

/-- Infinitude of the planar unit circle `S¹`. -/
theorem unitCircle2_infinite : unitCircle2.Infinite := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    let t : ℝ := 1 / ((n : ℝ) + 2)
    WithLp.toLp 2 ![t, Real.sqrt (1 - t ^ 2)]
  have hmem : ∀ n, f n ∈ unitCircle2 := fun n ↦ by
    set t : ℝ := 1 / ((n : ℝ) + 2)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      dsimp only [t]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [mem_unitCircle2]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hinj : Function.Injective f := fun m n hmn ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hmn
    simp only [f, Matrix.cons_val_zero, one_div] at h0
    have h1 := inv_injective h0
    have h2 : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective h2
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- The lifted unit circle `{1} × S¹ ⊆ ℝ³`. -/
def liftedUnitCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = 1 ∧ proj23 x ∈ unitCircle2}

/-- Definitional unfolding of `liftedUnitCircle`. -/
theorem liftedUnitCircle_def :
    liftedUnitCircle = {x | x 0 = 1 ∧ proj23 x ∈ unitCircle2} := by rfl

@[simp, grind =]
theorem mem_liftedUnitCircle_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ liftedUnitCircle ↔ x 0 = 1 ∧ proj23 x ∈ unitCircle2 := by rfl

theorem lift3_mem_liftedUnitCircle_iff {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    lift3 t p ∈ liftedUnitCircle ↔ t = 1 ∧ p ∈ unitCircle2 := by
  simp

/-- Image characterization `liftedUnitCircle = lift3 1 '' unitCircle2`. -/
theorem liftedUnitCircle_eq_image : liftedUnitCircle = lift3 1 '' unitCircle2 := by
  ext x
  refine ⟨fun ⟨hx0, hxp⟩ ↦ ⟨proj23 x, hxp, ?_⟩, ?_⟩
  · conv_rhs => rw [← lift3_proj23 x, hx0]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rfl, by simpa using hp⟩

/-- Infinitude of `liftedUnitCircle = {1} × S¹`. -/
theorem liftedUnitCircle_infinite : liftedUnitCircle.Infinite := by
  rw [liftedUnitCircle_eq_image]
  exact unitCircle2_infinite.image (lift3_injective 1).injOn

/-- The cluster set of the lifted spiral `k ↦ lift3 1 (spiralPt η K₀ k)` equals `{1} × S¹`. -/
theorem clusterPts_lift3_spiralPt_eq {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hK : HasValidK0 η K₀) :
    {x_bar | MapClusterPt x_bar atTop (fun k ↦ lift3 1 (spiralPt η K₀ k))} =
      liftedUnitCircle := by
  ext x_bar
  rw [mem_ofPred_eq, mem_liftedUnitCircle_iff]
  constructor
  · intro hx
    have hx0 : x_bar 0 = 1 := by
      have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | y 0 = 1} :=
        isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
      exact hcl.mem_of_mapClusterPt hx (Eventually.of_forall fun _ ↦ rfl)
    have hproj : MapClusterPt (proj23 x_bar) atTop (spiralPt η K₀) := by
      have hm := hx.continuousAt_comp proj23CLM.continuous.continuousAt
      simpa only [Function.comp_def, proj23CLM_apply, proj23_lift3] using hm
    have hmem : proj23 x_bar ∈ unitCircle2 := by
      rw [← clusterPts_spiralPt_eq_unitCircle hη₀ hK]
      exact hproj
    exact ⟨hx0, hmem⟩
  · rintro ⟨hx0, hproj⟩
    have hcl2 : MapClusterPt (proj23 x_bar) atTop (spiralPt η K₀) := by
      have hmem : proj23 x_bar ∈ {q | MapClusterPt q atTop (spiralPt η K₀)} := by
        rwa [clusterPts_spiralPt_eq_unitCircle hη₀ hK]
      exact hmem
    have hm := hcl2.continuousAt_comp (continuous_lift3 1).continuousAt
    have hx_eq : lift3 1 (proj23 x_bar) = x_bar := by
      conv_rhs => rw [← lift3_proj23 x_bar, hx0]
    simpa only [Function.comp_def, hx_eq] using hm

/-- Nonsummability of consecutive steps along the lifted spiral `k ↦ lift3 1 (spiralPt η K₀ k)`. -/
theorem not_summable_norm_lift3_spiralPt_succ_sub {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) :
    ¬ Summable (fun k ↦ ‖lift3 1 (spiralPt η K₀ (k + 1)) - lift3 1 (spiralPt η K₀ k)‖) := by
  simp only [norm_lift3_sub_lift3_same]
  exact not_summable_norm_spiralPt_succ_sub hη₀ hK

/-- Divergence `∑_{k < N} ‖x^{k+1} - x^k‖ → +∞` along the lifted spiral. -/
theorem tendsto_sum_norm_lift3_spiralPt_succ_sub_atTop {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        ‖lift3 1 (spiralPt η K₀ (k + 1)) - lift3 1 (spiralPt η K₀ k)‖)
      atTop atTop := by
  simp only [norm_lift3_sub_lift3_same]
  exact tendsto_sum_norm_spiralPt_succ_sub_atTop hη₀ hK

/-- Whole-sequence nonconvergence of the lifted spiral `k ↦ lift3 1 (spiralPt η K₀ k)`. -/
theorem not_exists_tendsto_lift3_spiralPt {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) :
    ¬ ∃ x_lim, Tendsto (fun k ↦ lift3 1 (spiralPt η K₀ k)) atTop (𝓝 x_lim) := by
  rintro ⟨x_lim, hlim⟩
  let a : EuclideanSpace ℝ (Fin 3) := lift3 1 (unitVec 0)
  let b : EuclideanSpace ℝ (Fin 3) := lift3 1 (unitVec Real.pi)
  have ha_mem : a ∈ {x_bar | MapClusterPt x_bar atTop (fun k ↦ lift3 1 (spiralPt η K₀ k))} := by
    rw [clusterPts_lift3_spiralPt_eq hη₀ hK]
    exact ⟨rfl, by simp [a, mem_unitCircle2]⟩
  have hb_mem : b ∈ {x_bar | MapClusterPt x_bar atTop (fun k ↦ lift3 1 (spiralPt η K₀ k))} := by
    rw [clusterPts_lift3_spiralPt_eq hη₀ hK]
    exact ⟨rfl, by simp [b, mem_unitCircle2]⟩
  have ha_eq : a = x_lim := eq_of_nhds_neBot (ha_mem.clusterPt.mono hlim)
  have hb_eq : b = x_lim := eq_of_nhds_neBot (hb_mem.clusterPt.mono hlim)
  have hab : a 1 = b 1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (ha_eq.trans hb_eq.symm)
  simp [a, b] at hab
  linarith

end LiftAndProjection

/-! ### 2D `ℓ₁` norm, `[-1, 1]²` conjugate, proximal operator, and subdifferentials -/

section L1NormAndUnitBox

/-- Extended-real two-dimensional `ℓ₁` norm `g(u) = |u 0| + |u 1|`. -/
noncomputable def l1Norm2 (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((|u 0| + |u 1| : ℝ) : EReal)

/-- Definitional unfolding of `l1Norm2`. -/
theorem l1Norm2_def (u : EuclideanSpace ℝ (Fin 2)) :
    l1Norm2 u = ((|u 0| + |u 1| : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem l1Norm2_apply (u : EuclideanSpace ℝ (Fin 2)) :
    l1Norm2 u = ((|u 0| + |u 1| : ℝ) : EReal) := by rfl

theorem toReal_l1Norm2 (u : EuclideanSpace ℝ (Fin 2)) :
    (l1Norm2 u).toReal = |u 0| + |u 1| := by
  rw [l1Norm2_def, EReal.toReal_coe]

theorem l1Norm2_ne_bot (u : EuclideanSpace ℝ (Fin 2)) : l1Norm2 u ≠ ⊥ := by
  rw [l1Norm2_def]
  exact EReal.coe_ne_bot _

theorem l1Norm2_ne_top (u : EuclideanSpace ℝ (Fin 2)) : l1Norm2 u ≠ ⊤ := by
  rw [l1Norm2_def]
  exact EReal.coe_ne_top _

/-- Symmetric unit box `[-1, 1]² ⊆ ℝ²`. -/
def unitBoxSymm2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Optimization.productSet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `unitBoxSymm2`. -/
theorem unitBoxSymm2_def :
    unitBoxSymm2 = Optimization.productSet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by rfl

@[simp, grind =]
theorem mem_unitBoxSymm2_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ unitBoxSymm2 ↔ v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [unitBoxSymm2_def, Optimization.mem_productSet_iff, Fin.forall_fin_two]

theorem unitBoxSymm2_nonempty : unitBoxSymm2.Nonempty :=
  ⟨0, by simp⟩

theorem isClosed_unitBoxSymm2 : IsClosed unitBoxSymm2 := by
  rw [unitBoxSymm2_def]
  exact Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

theorem convex_unitBoxSymm2 : Convex ℝ unitBoxSymm2 := by
  rw [unitBoxSymm2_def]
  exact Optimization.convex_productSet fun _ ↦ convex_Icc (-1 : ℝ) 1

/-- Properness of `l1Norm2`. -/
theorem isProperPotential_l1Norm2 : VariationalAnalysis.IsProperPotential l1Norm2 :=
  ⟨l1Norm2_ne_bot, ⟨0, l1Norm2_ne_top 0⟩⟩

/-- Convexity of the real two-dimensional `ℓ₁` norm on `ℝ²`. -/
theorem convexOn_l1Norm2_real :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin 2) ↦ |u 0| + |u 1|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : |a * u 1 + b * v 1| ≤ a * |u 1| + b * |v 1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

/-- Epigraphical convexity of `l1Norm2`. -/
theorem convex_epigraph_l1Norm2 :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | l1Norm2 q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change l1Norm2 _ ≤ _ at hq₁ hq₂ ⊢
  rw [l1Norm2_apply, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  have hconv := convexOn_l1Norm2_real.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
  dsimp only [smul_eq_mul] at hconv
  change |(a • q₁.1 + b • q₂.1) 0| + |(a • q₁.1 + b • q₂.1) 1| ≤ a * q₁.2 + b * q₂.2
  nlinarith

/-- Continuity of `l1Norm2 : ℝ² → EReal`. -/
theorem continuous_l1Norm2 : Continuous l1Norm2 := by
  have hreal : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ |u 0| + |u 1|) :=
    (PiLp.continuous_apply 2 _ 0).abs.add (PiLp.continuous_apply 2 _ 1).abs
  exact EReal.continuous_coe_iff.2 hreal

/-- Lower semicontinuity of `l1Norm2`. -/
theorem lowerSemicontinuous_l1Norm2 : LowerSemicontinuous l1Norm2 :=
  continuous_l1Norm2.lowerSemicontinuous

private theorem inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private theorem ereal_eq_top_of_forall_coe_le {z : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ z) :
    z = ⊤ := by
  rcases eq_or_ne z ⊤ with rfl | htop
  · rfl
  · rcases eq_or_ne z ⊥ with rfl | hbot
    · exact absurd (h 0) (not_le.2 (EReal.bot_lt_coe 0))
    · have hle := h (z.toReal + 1)
      conv_rhs at hle => rw [← EReal.coe_toReal htop hbot]
      rw [EReal.coe_le_coe_iff] at hle
      linarith

/-- Fenchel conjugate identity `(‖·‖₁)* = ι_{[-1, 1]²}` on `ℝ²`. -/
@[simp]
theorem fenchelConjugate_l1Norm2 :
    TauCeti.fenchelConjugate (innerₗ _) l1Norm2 = Optimization.erealIndicator unitBoxSymm2 := by
  ext v
  by_cases hv : v ∈ unitBoxSymm2
  · rw [Optimization.erealIndicator_of_mem hv]
    obtain ⟨hv0, hv1⟩ := mem_unitBoxSymm2_iff.1 hv
    have hv0_abs : |v 0| ≤ 1 := abs_le.2 hv0
    have hv1_abs : |v 1| ≤ 1 := abs_le.2 hv1
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
    · rw [innerₗ_apply_apply, inner_fin2_eq, l1Norm2_def, ← EReal.coe_sub, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      have h0 : x 0 * v 0 ≤ |x 0| :=
        (le_abs_self _).trans
          ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) hv0_abs))
      have h1 : x 1 * v 1 ≤ |x 1| :=
        (le_abs_self _).trans
          ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) hv1_abs))
      linarith
    · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ _) l1Norm2 0 v)
      simp
  · rw [Optimization.erealIndicator_of_notMem hv]
    have hgt : 1 < |v 0| ∨ 1 < |v 1| := by
      rw [mem_unitBoxSymm2_iff, Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le, not_and_or] at hv
      exact hv.imp lt_of_not_ge lt_of_not_ge
    refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
    rcases hgt with hv0 | hv1
    · set c : ℝ := |v 0| * (|v 0| - 1)
      have hc : 0 < c := mul_pos (zero_lt_one.trans hv0) (sub_pos.2 hv0)
      set t : ℝ := max 0 (r / c)
      have ht0 : 0 ≤ t := le_max_left _ _
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t * v 0, 0]
      refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ _) l1Norm2 x v)
      rw [innerₗ_apply_apply, inner_fin2_eq, l1Norm2_def, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero,
        add_zero, zero_mul]
      rw [abs_mul, abs_of_nonneg ht0]
      have hval : t * v 0 * v 0 - t * |v 0| = t * c := by
        dsimp only [c]
        have hsq : v 0 * v 0 = |v 0| * |v 0| := (abs_mul_abs_self (v 0)).symm
        linarith [congrArg (t * ·) hsq]
      rw [hval]
      exact (div_le_iff₀ hc).1 (le_max_right _ _)
    · set c : ℝ := |v 1| * (|v 1| - 1)
      have hc : 0 < c := mul_pos (zero_lt_one.trans hv1) (sub_pos.2 hv1)
      set t : ℝ := max 0 (r / c)
      have ht0 : 0 ≤ t := le_max_left _ _
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t * v 1]
      refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ _) l1Norm2 x v)
      rw [innerₗ_apply_apply, inner_fin2_eq, l1Norm2_def, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero,
        zero_add, zero_mul]
      rw [abs_mul, abs_of_nonneg ht0]
      have hval : t * v 1 * v 1 - t * |v 1| = t * c := by
        dsimp only [c]
        have hsq : v 1 * v 1 = |v 1| * |v 1| := (abs_mul_abs_self (v 1)).symm
        linarith [congrArg (t * ·) hsq]
      rw [hval]
      exact (div_le_iff₀ hc).1 (le_max_right _ _)

/-- Proximal operator of the indicator function of any nonempty closed convex set equals metric
projection onto that set. -/
theorem proximalOp_erealIndicator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω)
    {τ : ℝ≥0} (hτ : 0 < τ) (u : H) :
    VariationalAnalysis.proximalOp (Optimization.erealIndicator Ω) τ u =
      Optimization.metricProj Ω u := by
  have hprop : VariationalAnalysis.IsProperPotential (Optimization.erealIndicator Ω) := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨Optimization.erealIndicator_ne_bot Ω,
      ⟨x₀, by simp [Optimization.erealIndicator_of_mem hx₀]⟩⟩
  have hepi : Convex ℝ {q : H × ℝ | Optimization.erealIndicator Ω q.1 ≤ q.2} := by
    have hset : {q : H × ℝ | Optimization.erealIndicator Ω q.1 ≤ q.2} =
        {q : H × ℝ | q.1 ∈ Ω ∧ 0 ≤ q.2} := by
      ext ⟨x, r⟩
      by_cases hx : x ∈ Ω <;>
        simp [hx, Optimization.erealIndicator_of_mem, Optimization.erealIndicator_of_notMem]
    rw [hset]
    intro q₁ ⟨hx₁, hr₁⟩ q₂ ⟨hx₂, hr₂⟩ a b ha hb hab
    exact ⟨hconv hx₁ hx₂ ha hb hab, add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)⟩
  have hlsc : LowerSemicontinuous (Optimization.erealIndicator Ω) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    by_cases hat : a = ⊤
    · subst hat
      convert isOpen_empty
      ext x
      simp
    · have hlt_top : a < ⊤ := lt_top_iff_ne_top.2 hat
      by_cases ha0 : a < 0
      · convert isOpen_univ
        ext x
        by_cases hx : x ∈ Ω <;>
          simp [hx, ha0, hlt_top, Optimization.erealIndicator_of_mem,
            Optimization.erealIndicator_of_notMem]
      · push Not at ha0
        convert hcl.isOpen_compl
        ext x
        by_cases hx : x ∈ Ω <;>
          simp [hx, ha0.not_gt, hlt_top, Optimization.erealIndicator_of_mem,
            Optimization.erealIndicator_of_notMem]
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hepi hlsc hτ,
    ← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
  refine Optimization.smul_mem_normalCone (by positivity) ?_
  rw [Optimization.mem_normalCone_iff]
  exact ⟨Optimization.metricProj_mem hne hcl hconv u,
    fun y hy ↦ Optimization.inner_sub_metricProj_le_zero hne hcl hconv u hy⟩

/-- Proximal identity `prox_{τ g*}(u) = Proj_{[-1, 1]²}(u)` for `g = l1Norm2` and `τ > 0`. -/
theorem proximalOp_fenchelConjugate_l1Norm2 {τ : ℝ≥0} (hτ : 0 < τ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) l1Norm2) τ u =
      Optimization.metricProj unitBoxSymm2 u := by
  rw [fenchelConjugate_l1Norm2]
  exact proximalOp_erealIndicator unitBoxSymm2_nonempty isClosed_unitBoxSymm2 convex_unitBoxSymm2
    hτ u

/-- Coordinate evaluation of metric projection onto `[-1, 1]²`. -/
@[simp]
theorem metricProj_unitBoxSymm2_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Optimization.metricProj unitBoxSymm2 u i =
      Optimization.metricProj (Set.Icc (-1 : ℝ) 1) (u i) := by
  rw [unitBoxSymm2_def]
  exact Optimization.metricProj_productSet (fun _ ↦ ⟨0, by norm_num⟩) (fun _ ↦ isClosed_Icc)
    (fun _ ↦ convex_Icc (-1 : ℝ) 1) u i

/-- Metric projection onto `[a, b]` clamps inputs `t ≤ a` to `a`. -/
theorem metricProj_Icc_of_le_left {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) :
    Optimization.metricProj (Set.Icc a b) t = a := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  symm
  rw [Optimization.eq_metricProj_iff hne isClosed_Icc (convex_Icc a b)]
  refine ⟨⟨le_rfl, hab⟩, fun y hy ↦ ?_⟩
  rw [RCLike.inner_apply, conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hy.1) (sub_nonpos.2 ht)

/-- Metric projection onto `[a, b]` clamps inputs `b ≤ t` to `b`. -/
theorem metricProj_Icc_of_le_right {a b t : ℝ} (hab : a ≤ b) (ht : b ≤ t) :
    Optimization.metricProj (Set.Icc a b) t = b := by
  have hne : (Set.Icc a b).Nonempty := ⟨b, hab, le_rfl⟩
  symm
  rw [Optimization.eq_metricProj_iff hne isClosed_Icc (convex_Icc a b)]
  refine ⟨⟨hab, le_rfl⟩, fun y hy ↦ ?_⟩
  rw [RCLike.inner_apply, conj_trivial]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy.2) (sub_nonneg.2 ht)

/-- General coordinate characterization of `∂ l1Norm2 u` on `ℝ²`. -/
theorem mem_subdifferential_l1Norm2_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ TauCeti.subdifferential (innerₗ _) l1Norm2 u ↔
      v ∈ unitBoxSymm2 ∧ u 0 * v 0 = |u 0| ∧ u 1 * v 1 = |u 1| := by
  have hl1 : l1Norm2 = fun w : EuclideanSpace ℝ (Fin 2) ↦ ((|w 0| + |w 1| : ℝ) : EReal) := rfl
  rw [hl1, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hv
    have h0 (t : ℝ) : |u 0| + (t - u 0) * v 0 ≤ |t| := by
      have h := hv (WithLp.toLp 2 ![t, u 1])
      rw [innerₗ_apply_apply, inner_fin2_eq] at h
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_self, zero_mul, add_zero] at h
      linarith
    have h1 (t : ℝ) : |u 1| + (t - u 1) * v 1 ≤ |t| := by
      have h := hv (WithLp.toLp 2 ![u 0, t])
      rw [innerₗ_apply_apply, inner_fin2_eq] at h
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_self, zero_mul, zero_add] at h
      linarith
    have hv0_le : v 0 ≤ 1 := by
      have := (h0 (u 0 + 1)).trans (abs_add_le (u 0) 1)
      norm_num at this
      linarith
    have hv0_ge : -1 ≤ v 0 := by
      have := (h0 (u 0 - 1)).trans (abs_sub (u 0) 1)
      norm_num at this
      linarith
    have hv1_le : v 1 ≤ 1 := by
      have := (h1 (u 1 + 1)).trans (abs_add_le (u 1) 1)
      norm_num at this
      linarith
    have hv1_ge : -1 ≤ v 1 := by
      have := (h1 (u 1 - 1)).trans (abs_sub (u 1) 1)
      norm_num at this
      linarith
    have hu0_eq : u 0 * v 0 = |u 0| := by
      have hge : |u 0| ≤ u 0 * v 0 := by
        have := h0 0
        simp only [zero_sub, abs_zero] at this
        linarith
      have hle : u 0 * v 0 ≤ |u 0| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨hv0_ge, hv0_le⟩)))
      exact le_antisymm hle hge
    have hu1_eq : u 1 * v 1 = |u 1| := by
      have hge : |u 1| ≤ u 1 * v 1 := by
        have := h1 0
        simp only [zero_sub, abs_zero] at this
        linarith
      have hle : u 1 * v 1 ≤ |u 1| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨hv1_ge, hv1_le⟩)))
      exact le_antisymm hle hge
    exact ⟨mem_unitBoxSymm2_iff.2 ⟨⟨hv0_ge, hv0_le⟩, ⟨hv1_ge, hv1_le⟩⟩, hu0_eq, hu1_eq⟩
  · rintro ⟨hv, hu0, hu1⟩ w
    obtain ⟨hv0, hv1⟩ := mem_unitBoxSymm2_iff.1 hv
    rw [innerₗ_apply_apply, inner_fin2_eq]
    simp only [PiLp.sub_apply]
    have hw0 : w 0 * v 0 ≤ |w 0| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hv0)))
    have hw1 : w 1 * v 1 ≤ |w 1| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hv1)))
    linarith

/-- Subdifferential characterization `∂ l1Norm2 (1, 0) = {1} × [-1, 1]`. -/
theorem mem_subdifferential_l1Norm2_one_zero_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ TauCeti.subdifferential (innerₗ _) l1Norm2 (WithLp.toLp 2 ![1, 0]) ↔
      v 0 = 1 ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_subdifferential_l1Norm2_iff, mem_unitBoxSymm2_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, abs_one, zero_mul, abs_zero, and_true]
  refine ⟨fun ⟨⟨_, hv1⟩, hv0⟩ ↦ ⟨hv0, hv1⟩, fun ⟨hv0, hv1⟩ ↦ ⟨⟨?_, hv1⟩, hv0⟩⟩
  rw [hv0]
  exact ⟨by norm_num, le_rfl⟩

/-- Minimum-norm subgradient distance `dist(0, ∂ l1Norm2 (1, 0)) = 1`. -/
@[simp]
theorem infDist_zero_subdifferential_l1Norm2_one_zero :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      (TauCeti.subdifferential (innerₗ _) l1Norm2 (WithLp.toLp 2 ![1, 0])) = 1 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv₀ : v₀ ∈ TauCeti.subdifferential (innerₗ _) l1Norm2 (WithLp.toLp 2 ![1, 0]) := by
    rw [mem_subdifferential_l1Norm2_one_zero_iff]
    exact ⟨rfl, by simp [v₀]⟩
  have hnorm₀ : ‖v₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [v₀]
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem hv₀).trans_eq (by rw [dist_zero_left, hnorm₀])
  · refine (Metric.le_infDist ⟨v₀, hv₀⟩).2 fun v hv ↦ ?_
    rw [dist_zero_left]
    obtain ⟨hv0, -⟩ := mem_subdifferential_l1Norm2_one_zero_iff.1 hv
    refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv0]
    nlinarith [sq_nonneg (v 1)]

/-- Subdifferential singleton `∂ l1Norm2 u = {(1, 1)}` whenever `0 < u 0` and `0 < u 1`. -/
theorem subdifferential_l1Norm2_of_pos {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    TauCeti.subdifferential (innerₗ _) l1Norm2 u = {WithLp.toLp 2 ![1, 1]} := by
  ext v
  rw [mem_subdifferential_l1Norm2_iff, Set.mem_singleton_iff, abs_of_pos hu0, abs_of_pos hu1]
  constructor
  · rintro ⟨_, h0, h1⟩
    have hv0 : v 0 = 1 := mul_left_cancel₀ hu0.ne' (h0.trans (mul_one (u 0)).symm)
    have hv1 : v 1 = 1 := mul_left_cancel₀ hu1.ne' (h1.trans (mul_one (u 1)).symm)
    ext i
    fin_cases i <;> simp [hv0, hv1]
  · rintro rfl
    refine ⟨mem_unitBoxSymm2_iff.2 ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩, ?_, ?_⟩ <;> simp

/-- Minimum-norm subgradient distance `dist(0, ∂ l1Norm2 u) = √2` whenever `0 < u 0` and `0 < u 1`.
-/
theorem infDist_zero_subdifferential_l1Norm2_of_pos {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : 0 < u 0) (hu1 : 0 < u 1) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      (TauCeti.subdifferential (innerₗ _) l1Norm2 u) = Real.sqrt 2 := by
  rw [subdifferential_l1Norm2_of_pos hu0 hu1, Metric.infDist_singleton, dist_zero_left]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
  norm_num

end L1NormAndUnitBox

/-! ### Smoothing schedule `gammaSeq` and 2D Whitney-extended spiral potential -/

section WhitneySpiralPotential

/-- For any positive shift `K₀ > 0`, `gammaSeq K₀` (`γ_k = 1 / (k + K₀)`) is an admissible S-FSPS
smoothing schedule. -/
theorem gammaSeq_isSFSPSSchedule_of_pos {K₀ : ℕ} (hK₀ : 0 < K₀) :
    IsSFSPSSchedule (gammaSeq K₀) := by
  have hKpos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, ?_, ?_⟩
  · rw [gammaSeq_def]
    positivity
  · rw [gammaSeq_def, gammaSeq_def]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · have htend :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (K₀ : ℝ)))).inv_tendsto_atTop
    exact htend.congr fun k ↦ (one_div _).symm
  · intro hsum
    have hshift : Summable (fun k : ℕ ↦ 1 / ((k + K₀ : ℕ) : ℝ)) :=
      hsum.congr fun k ↦ by simp [gammaSeq_def]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff K₀).1 hshift)

/-- Under `HasValidK0 η K₀`, `gammaSeq K₀` is an admissible S-FSPS smoothing schedule. -/
theorem gammaSeq_isSFSPSSchedule {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) :
    IsSFSPSSchedule (gammaSeq K₀) := by
  have hpos : (0 : ℝ) < K₀ := (Real.exp_pos 4).trans hK.1
  exact gammaSeq_isSFSPSSchedule_of_pos (Nat.cast_pos.1 hpos)

/-- Square-summability `∑_{k=0}^∞ γ_k² < +∞` of the shifted harmonic smoothing schedule
`gammaSeq K₀`. -/
theorem gammaSeq_sq_summable (K₀ : ℕ) :
    Summable (fun k ↦ (gammaSeq K₀ k) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k + K₀ : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff K₀).2 hbase
  exact hshift.congr fun k ↦ by simp [gammaSeq_def]

/-- **2D Whitney-extended spiral potential**: existence of `0 < η ≤ 1 / 2`, admissible `K₀`, and a
globally `C^{1,1}` function `h₀ : ℝ² → ℝ` interpolating `(jetVal η K₀ k, jetGrad η K₀ k)` at every
spiral point `spiralPt η K₀ k` and `(0, 0)` on `unitCircle2` with `1`-Lipschitz gradient. -/
theorem exists_spiral_whitney_potential :
    ∃ (η : ℝ) (K₀ : ℕ) (h₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧ HasValidK0 η K₀ ∧
      (∀ k, h₀ (spiralPt η K₀ k) = jetVal η K₀ k ∧
        HasGradientAt h₀ (jetGrad η K₀ k) (spiralPt η K₀ k)) ∧
      (∀ q ∈ unitCircle2, h₀ q = 0 ∧ HasGradientAt h₀ 0 q) ∧
      (∀ u, HasGradientAt h₀ (gradient h₀ u) u) ∧
      (∀ u v, ‖gradient h₀ u - gradient h₀ v‖ ≤ 1 * ‖u - v‖) := by
  have hCW : 0 < Convex.cWConstant := Convex.cWConstant_pos
  have hCS : 0 < whitneySpiralConst := whitneySpiralConst_pos
  let η : ℝ := min (1 / 2) (1 / (Convex.cWConstant * whitneySpiralConst))
  have hη₀ : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 / 2 := min_le_left _ _
  have hη_bound : η ≤ 1 / (Convex.cWConstant * whitneySpiralConst) := min_le_right _ _
  obtain ⟨K₀, hK⟩ := exists_K0_valid hη₀
  have hEne : (spiralJetSet η K₀).Nonempty :=
    ⟨spiralPt η K₀ 0, mem_spiralJetSet.2 (Or.inr ⟨0, rfl⟩)⟩
  have hM_nn : 0 ≤ whitneySpiralConst * η := by positivity
  obtain ⟨h₀, hinterp, hLip, hlip_norm⟩ :=
    Convex.practical_whitney_extension_euclidean hEne (spiralJetVal η K₀) (spiralJetGrad η K₀)
      hM_nn (fun p hp q hq ↦ jet_whitney_bounds hη₀ hη₁ hK hp hq)
  have hLip_one : Convex.cWConstant * (whitneySpiralConst * η) ≤ 1 := by
    have hprod_pos : 0 < Convex.cWConstant * whitneySpiralConst := mul_pos hCW hCS
    calc Convex.cWConstant * (whitneySpiralConst * η)
        = (Convex.cWConstant * whitneySpiralConst) * η := by ring
      _ ≤ (Convex.cWConstant * whitneySpiralConst) *
            (1 / (Convex.cWConstant * whitneySpiralConst)) :=
          mul_le_mul_of_nonneg_left hη_bound hprod_pos.le
      _ = 1 := mul_one_div_cancel hprod_pos.ne'
  refine ⟨η, K₀, h₀, hη₀, hη₁, hK, fun k ↦ ?_, fun q hq ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨hval, hgrad⟩ := hinterp (spiralPt η K₀ k) (mem_spiralJetSet.2 (Or.inr ⟨k, rfl⟩))
    rw [spiralJetVal_spiralPt hK k] at hval
    rw [spiralJetGrad_spiralPt hK k] at hgrad
    exact ⟨hval, hgrad⟩
  · obtain ⟨hval, hgrad⟩ := hinterp q (mem_spiralJetSet.2 (Or.inl hq))
    rw [spiralJetVal_unitCircle2 hK hq] at hval
    rw [spiralJetGrad_unitCircle2 hK hq] at hgrad
    exact ⟨hval, hgrad⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    exact hLip.hasFDerivAt u
  · exact (hlip_norm u v).trans (mul_le_mul_of_nonneg_right hLip_one (norm_nonneg _))

end WhitneySpiralPotential

/-! ### Concrete basic counterexample data and `main_counterexample` -/

section BasicCounterexampleConstruction

/-- Feasible set `S = {1} × B̄_{ℝ²}` of the basic counterexample (`n = 3`). -/
def basicSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = 1 ∧ proj23 x ∈ closedUnitBall2}

/-- Definitional unfolding of `basicSet`. -/
theorem basicSet_def : basicSet = {x | x 0 = 1 ∧ proj23 x ∈ closedUnitBall2} := by rfl

@[simp, grind =]
theorem mem_basicSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ basicSet ↔ x 0 = 1 ∧ proj23 x ∈ closedUnitBall2 := by rfl

theorem lift3_mem_basicSet_iff {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    lift3 t p ∈ basicSet ↔ t = 1 ∧ p ∈ closedUnitBall2 := by
  simp

theorem basicSet_eq_image : basicSet = lift3 1 '' closedUnitBall2 := by
  ext x
  refine ⟨fun ⟨hx0, hxp⟩ ↦ ⟨proj23 x, hxp, ?_⟩, ?_⟩
  · conv_rhs => rw [← lift3_proj23 x, hx0]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rfl, by simpa using hp⟩

theorem liftedUnitCircle_subset_basicSet : liftedUnitCircle ⊆ basicSet := by
  intro x ⟨hx0, hxp⟩
  exact ⟨hx0, unitCircle2_subset_closedUnitBall2 hxp⟩

theorem basicSet_nonempty : basicSet.Nonempty :=
  ⟨lift3 1 0, by simp⟩

theorem convex_basicSet : Convex ℝ basicSet := by
  intro x ⟨hx0, hxp⟩ y ⟨hy0, hyp⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hy0, mul_one, hab]
  · rw [proj23_add, proj23_smul, proj23_smul]
    exact convex_closedUnitBall2 hxp hyp ha hb hab

theorem isCompact_basicSet : IsCompact basicSet := by
  rw [basicSet_eq_image]
  exact isCompact_closedUnitBall2.image (continuous_lift3 1)

theorem isClosed_basicSet : IsClosed basicSet :=
  isCompact_basicSet.isClosed

/-- Metric projection onto `basicSet = {1} × B̄_{ℝ²}` splits as `(1, Proj_{B̄_{ℝ²}}(proj23 x))`. -/
theorem metricProj_basicSet (x : EuclideanSpace ℝ (Fin 3)) :
    Optimization.metricProj basicSet x =
      lift3 1 (Optimization.metricProj closedUnitBall2 (proj23 x)) := by
  set q := Optimization.metricProj closedUnitBall2 (proj23 x)
  have hq_mem : q ∈ closedUnitBall2 :=
    Optimization.metricProj_mem closedUnitBall2_nonempty isClosed_closedUnitBall2
      convex_closedUnitBall2 (proj23 x)
  symm
  rw [Optimization.eq_metricProj_iff basicSet_nonempty isClosed_basicSet convex_basicSet]
  refine ⟨by simp [hq_mem], fun y ⟨hy0, hyp⟩ ↦ ?_⟩
  have hx_eq : x - lift3 1 q = lift3 (x 0 - 1) (proj23 x - q) := by
    conv_lhs => rw [← lift3_proj23 x, ← lift3_sub]
  have hy_eq : y - lift3 1 q = lift3 0 (proj23 y - q) := by
    conv_lhs => rw [← lift3_proj23 y, hy0, ← lift3_sub, sub_self]
  rw [hx_eq, hy_eq, inner_lift3, mul_zero, zero_add]
  exact Optimization.inner_sub_metricProj_le_zero closedUnitBall2_nonempty isClosed_closedUnitBall2
    convex_closedUnitBall2 (proj23 x) hyp

/-- When `p ∈ closedUnitBall2`, projecting `lift3 t p` onto `basicSet` gives `lift3 1 p`. -/
@[simp]
theorem metricProj_basicSet_lift3_of_mem (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closedUnitBall2) :
    Optimization.metricProj basicSet (lift3 t p) = lift3 1 p := by
  rw [metricProj_basicSet, proj23_lift3, Optimization.metricProj_eq_self hp]

/-- Every normal vector `(c, 0, 0)` belongs to `Optimization.normalCone basicSet x` for `x ∈
basicSet`. -/
theorem lift3_zero_mem_normalCone_basicSet {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ basicSet)
    (c : ℝ) : lift3 c 0 ∈ Optimization.normalCone basicSet x := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hsub : y - x = lift3 0 (proj23 y - proj23 x) := by
    conv_lhs => rw [← lift3_proj23 y, ← lift3_proj23 x, hx.1, hy.1, ← lift3_sub, sub_self]
  rw [hsub, inner_lift3]
  simp

/-- Rank-one linear operator `A : ℝ³ →L[ℝ] ℝ²` given by `A(x_1, x_2, x_3) = (x_1, 0)`. -/
noncomputable def basicOpA : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1 (fun x ↦ by
      change ‖WithLp.toLp 2 ![x 0, (0 : ℝ)]‖ ≤ 1 * ‖x‖
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])

/-- Definitional unfolding of `basicOpA`. -/
theorem basicOpA_def (x : EuclideanSpace ℝ (Fin 3)) :
    basicOpA x = WithLp.toLp 2 ![x 0, 0] := by rfl

@[simp, grind =]
theorem basicOpA_apply (x : EuclideanSpace ℝ (Fin 3)) :
    basicOpA x = WithLp.toLp 2 ![x 0, 0] := by rfl

theorem basicOpA_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : basicOpA x 0 = x 0 := by rfl

theorem basicOpA_apply_one (x : EuclideanSpace ℝ (Fin 3)) : basicOpA x 1 = 0 := by rfl

theorem basicOpA_lift3 (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    basicOpA (lift3 t p) = WithLp.toLp 2 ![t, 0] := by rfl

theorem basicOpA_eq_on_basicSet {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ basicSet) :
    basicOpA x = WithLp.toLp 2 ![1, 0] := by
  ext i
  fin_cases i <;> simp [hx.1]

/-- Adjoint formula `basicOpA.adjoint z = (z 0, 0, 0)`. -/
@[simp]
theorem basicOpA_adjoint_apply (z : EuclideanSpace ℝ (Fin 2)) :
    basicOpA.adjoint z = lift3 (z 0) 0 := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fin2_eq]
  conv_rhs => rw [← lift3_proj23 x, inner_lift3]
  simp [mul_comm]

theorem basicOpA_ne_zero : basicOpA ≠ 0 := by
  intro h0
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    T (lift3 1 0) 0) h0
  simp at h

/-- Operator norm identity `‖basicOpA‖ = 1`. -/
@[simp]
theorem norm_basicOpA : ‖basicOpA‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound basicOpA zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp only [basicOpA_apply_zero, basicOpA_apply_one]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · have he_norm : ‖lift3 1 0‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [norm_lift3_sq]
      simp
    have hAe_norm : ‖basicOpA (lift3 1 0)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    have hle := basicOpA.le_opNorm (lift3 1 0)
    rwa [he_norm, mul_one, hAe_norm] at hle

/-- Rank identity `rank(basicOpA) = 1`. -/
theorem finrank_range_basicOpA :
    Module.finrank ℝ (LinearMap.range basicOpA.toLinearMap) = 1 := by
  let e : LinearMap.range basicOpA.toLinearMap ≃ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u.1 0
      invFun := fun t ↦ ⟨WithLp.toLp 2 ![t, 0], ⟨lift3 t 0, rfl⟩⟩
      map_add' := fun u v ↦ rfl
      map_smul' := fun c u ↦ rfl
      left_inv := fun ⟨u, x, hx⟩ ↦ by
        ext i
        fin_cases i <;> simp [← hx]
      right_inv := fun t ↦ rfl }
  exact e.finrank_eq.trans (CommSemiring.finrank_self ℝ)

/-- Step-size denominator identity `sfspsDelta basicOpA 1 2 (gammaSeq K₀) k = deltaSeq K₀ k`. -/
theorem sfspsDelta_basicOpA (K₀ k : ℕ) :
    sfspsDelta basicOpA 1 2 (gammaSeq K₀) k = deltaSeq K₀ k := by
  rw [sfspsDelta_def, norm_basicOpA, gammaSeq_def, deltaSeq_def]
  rcases ne_or_eq ((k : ℝ) + K₀) 0 with hne | h0
  · field_simp [hne]
    ring
  · rw [h0]
    norm_num

/-- Identity operator `K = I_3` of the basic counterexample. -/
noncomputable def basicOpK : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))

/-- Definitional unfolding of `basicOpK`. -/
theorem basicOpK_def :
    basicOpK = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by rfl

@[simp, grind =]
theorem basicOpK_apply (x : EuclideanSpace ℝ (Fin 3)) : basicOpK x = x := by rfl

theorem basicOpK_ne_zero : basicOpK ≠ 0 := by
  intro h0
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
    T (lift3 1 0) 0) h0
  simp at h

/-- Constant denominator `f ≡ 1` of the basic counterexample. -/
noncomputable def basicFuncF : EuclideanSpace ℝ (Fin 3) → EReal :=
  fun _ ↦ (1 : EReal)

/-- Definitional unfolding of `basicFuncF`. -/
theorem basicFuncF_def (x : EuclideanSpace ℝ (Fin 3)) : basicFuncF x = (1 : EReal) := by rfl

theorem basicFuncF_eq : basicFuncF = fun _ ↦ (1 : EReal) := by rfl

@[simp, grind =]
theorem basicFuncF_apply (x : EuclideanSpace ℝ (Fin 3)) : basicFuncF x = (1 : EReal) := by rfl

/-- Concrete rank-one counterexample realization on `(basicSet, basicOpA, basicOpK, l1Norm2,
basicFuncF)` with `L_h = 1`, `ℓ = 1`, `χ = 2`, and `γ = gammaSeq K₀`. -/
theorem exists_basic_counterexample_instance :
    ∃ (η : ℝ) (K₀ : ℕ) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (y : ℕ → EuclideanSpace ℝ (Fin 3))
      (z : ℕ → EuclideanSpace ℝ (Fin 2))
      (θ : ℕ → ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧ HasValidK0 η K₀ ∧
      (∀ k, x k = lift3 1 (spiralPt η K₀ k)) ∧
      (∀ k, z k = WithLp.toLp 2 ![1, 0]) ∧
      (∀ k, z k ≠ 0) ∧
      StandingAssumption basicSet basicOpA basicOpK l1Norm2 basicFuncF h 1 1 ∧
      IsSFSPSOrbit basicSet basicOpA basicOpK l1Norm2 basicFuncF h 1 2
        (gammaSeq K₀) x y z θ ∧
      {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle ∧
      ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) atTop atTop ∧
      (¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim)) ∧
      (∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
        IsLimitingLiftedStationary basicSet basicOpA basicOpK l1Norm2 basicFuncF h x_bar) ∧
      Summable (fun k ↦ (gammaSeq K₀ k) ^ 2) := by
  obtain ⟨η, K₀, h₀, hη₀, hη₁, hK, h₀_spiral, h₀_circle, h₀_grad, h₀_lip⟩ :=
    exists_spiral_whitney_potential
  have h₀_cont : Continuous h₀ :=
    continuous_iff_continuousAt.2 fun u ↦ (h₀_grad u).differentiableAt.continuousAt
  obtain ⟨p_min, _, hp_min⟩ :=
    isCompact_closedUnitBall2.exists_isMinOn closedUnitBall2_nonempty h₀_cont.continuousOn
  let c₀ : ℝ := 1 - h₀ p_min
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ h₀ (proj23 w) + c₀
  have hh_ge_one : ∀ w ∈ basicSet, 1 ≤ h w := fun w hw ↦ by
    have hle : h₀ p_min ≤ h₀ (proj23 w) := hp_min hw.2
    dsimp only [h, c₀]
    linarith
  have hh_hasGrad : ∀ w, HasGradientAt h (lift3 0 (gradient h₀ (proj23 w))) w := fun w ↦ by
    have hbase := hasGradientAt_comp_proj23 (h₀_grad (proj23 w))
    rw [hasGradientAt_iff_hasFDerivAt] at hbase ⊢
    exact hbase.add_const c₀
  have hh_grad_eq : ∀ w, gradient h w = lift3 0 (gradient h₀ (proj23 w)) :=
    fun w ↦ (hh_hasGrad w).gradient
  have hh_lip : ∀ u v, ‖gradient h u - gradient h v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    rw [hh_grad_eq u, hh_grad_eq v, norm_lift3_sub_lift3_same]
    exact (h₀_lip (proj23 u) (proj23 v)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [proj23_sub] using norm_proj23_le (u - v))
        zero_le_one)
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ lift3 1 (spiralPt η K₀ k)
  let y : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let θ : ℕ → ℝ := Nat.rec 1 fun k _ ↦
    smoothedPotentialReal basicOpA l1Norm2 h (x (k + 1)) (z (k + 1)) (gammaSeq K₀ k)
  have hz_ne : ∀ k, z k ≠ 0 := fun k hk ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk
    simp [z] at h0
  have hStanding : StandingAssumption basicSet basicOpA basicOpK l1Norm2 basicFuncF h 1 1 := by
    refine
      { S_nonempty := basicSet_nonempty
        S_convex := convex_basicSet
        S_compact := isCompact_basicSet
        A_ne_zero := basicOpA_ne_zero
        K_ne_zero := basicOpK_ne_zero
        g_proper := isProperPotential_l1Norm2
        g_convex := convex_epigraph_l1Norm2
        g_lsc := lowerSemicontinuous_l1Norm2
        f_proper := ⟨fun _ ↦ EReal.coe_ne_bot 1, ⟨0, EReal.coe_ne_top 1⟩⟩
        f_convex := fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
          change basicFuncF _ ≤ _ at hq₁ hq₂ ⊢
          rw [basicFuncF_apply, ← EReal.coe_one, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
          change 1 ≤ a * q₁.2 + b * q₂.2
          nlinarith
        f_lsc := continuous_const.lowerSemicontinuous
        L_h_nonneg := zero_le_one
        h_smooth_nbhd := ⟨Set.univ, isOpen_univ, subset_univ _,
          fun w _ ↦ by rw [hh_grad_eq w]; exact hh_hasGrad w, fun u _ v _ ↦ hh_lip u v⟩
        K_image_subset_interior := by
          have hdom : {w : EuclideanSpace ℝ (Fin 3) | basicFuncF w ≠ ⊤} = Set.univ :=
            Set.eq_univ_of_forall fun w ↦ by
              change basicFuncF w ≠ ⊤
              rw [basicFuncF_apply, ← EReal.coe_one]
              exact EReal.coe_ne_top 1
          rw [hdom, interior_univ]
          exact subset_univ _
        f_pos_on_KS := fun _ _ ↦ by simp
        S_inter_dom_g_nonempty := by
          obtain ⟨w₀, hw₀⟩ := basicSet_nonempty
          exact ⟨w₀, hw₀, l1Norm2_ne_top (basicOpA w₀)⟩
        inf_numer_pos := by
          refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num : (0 : ℝ) < 2))
            (le_iInf fun w ↦ ?_)
          rw [basicOpA_eq_on_basicSet w.2, l1Norm2_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hw1 := hh_ge_one w.1 w.2
          norm_num
          linarith
        A_image_subset_dom_subdiff := fun w hw ↦ by
          rw [basicOpA_eq_on_basicSet hw]
          exact ⟨WithLp.toLp 2 ![1, 0], mem_subdifferential_l1Norm2_one_zero_iff.2
            ⟨rfl, by simp⟩⟩
        ell_pos := zero_lt_one
        dist_subdiff_le := fun w hw ↦ by
          rw [basicOpA_eq_on_basicSet hw, infDist_zero_subdifferential_l1Norm2_one_zero] }
  have hOrbit : IsSFSPSOrbit basicSet basicOpA basicOpK l1Norm2 basicFuncF h 1 2
      (gammaSeq K₀) x y z θ := by
    have hKpos : (0 : ℝ) < K₀ := (Real.exp_pos 4).trans hK.1
    have hKge1 : (1 : ℝ) ≤ K₀ := by
      linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0), hK.1]
    refine
      { schedule := gammaSeq_isSFSPSSchedule hK
        one_lt_chi := one_lt_two
        theta_zero_pos := zero_lt_one
        L_h_pos := zero_lt_one
        x_zero_mem := by simp [x, spiralPt_mem_closedUnitBall2 hK 0]
        y_succ_mem := fun k ↦ by
          rw [basicFuncF_eq, ← EReal.coe_one, TauCeti.mem_subdifferential_coe_iff]
          intro x'
          simp [y]
        x_succ_eq := fun k ↦ by
          have hgrad_k : gradient h (x k) = lift3 0 (jetGrad η K₀ k) := by
            rw [hh_grad_eq (x k), proj23_lift3, (h₀_spiral k).2.gradient]
          have hδ_pos : 0 < deltaSeq K₀ k := by rw [deltaSeq_def]; positivity
          have hα_ne : alphaSeq K₀ k ≠ 0 := by rw [alphaSeq_def]; exact inv_ne_zero hδ_pos.ne'
          have hstep2 : spiralPt η K₀ k - alphaSeq K₀ k • jetGrad η K₀ k =
              spiralPt η K₀ (k + 1) := by
            rw [jetGrad_def, smul_inv_smul₀ hα_ne]
            abel
          have harg : x k + (θ k / sfspsDelta basicOpA 1 2 (gammaSeq K₀) k) •
                basicOpK.adjoint (y (k + 1)) -
              (1 / sfspsDelta basicOpA 1 2 (gammaSeq K₀) k) • gradient h (x k) -
              (1 / sfspsDelta basicOpA 1 2 (gammaSeq K₀) k) • basicOpA.adjoint (z k) =
              lift3 (1 - alphaSeq K₀ k) (spiralPt η K₀ (k + 1)) := by
            have hy0 : y (k + 1) = 0 := rfl
            have hz0 : z k 0 = 1 := rfl
            rw [hy0, map_zero, smul_zero, add_zero, sfspsDelta_basicOpA, one_div, ← alphaSeq_def,
              hgrad_k, basicOpA_adjoint_apply, hz0, ← lift3_smul, ← lift3_smul, mul_zero,
              mul_one, smul_zero]
            dsimp only [x]
            rw [← lift3_sub, ← lift3_sub, sub_zero, sub_zero, hstep2]
          rw [harg, metricProj_basicSet_lift3_of_mem _ (spiralPt_mem_closedUnitBall2 hK (k + 1))]
        z_succ_eq := fun k ↦ by
          have hγ_pos : 0 < gammaSeq K₀ k := (gammaSeq_isSFSPSSchedule hK).pos k
          have hτ_pos : 0 < (Real.toNNReal (gammaSeq K₀ k))⁻¹ :=
            inv_pos.2 (Real.toNNReal_pos.2 hγ_pos)
          rw [proximalOp_fenchelConjugate_l1Norm2 hτ_pos]
          ext i
          rw [metricProj_unitBoxSymm2_apply]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
          · have hinv : (gammaSeq K₀ k)⁻¹ = (k : ℝ) + K₀ := by
              rw [gammaSeq_def, one_div, inv_inv]
            have hge1 : 1 ≤ ((gammaSeq K₀ k)⁻¹ • basicOpA (x (k + 1))) 0 := by
              simp only [x, basicOpA_lift3, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
                mul_one, hinv]
              linarith [Nat.cast_nonneg (α := ℝ) k]
            rw [metricProj_Icc_of_le_right (a := -1) (by norm_num) hge1]
            rfl
          · have h0 : ((gammaSeq K₀ k)⁻¹ • basicOpA (x (k + 1))) 1 = 0 := by simp [x]
            rw [h0, Optimization.metricProj_eq_self (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)]
            rfl
        theta_succ_eq := fun k ↦ by simp [θ] }
  have hclust : {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle :=
    clusterPts_lift3_spiralPt_eq hη₀ hK
  have hstat : ∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
      IsLimitingLiftedStationary basicSet basicOpA basicOpK l1Norm2 basicFuncF h x_bar := by
    intro x_bar hx_bar
    rw [hclust] at hx_bar
    have hx_mem : x_bar ∈ basicSet := liftedUnitCircle_subset_basicSet hx_bar
    rw [basicFuncF_eq, isLimitingLiftedStationary_const_one_iff, isCompositeStationary_iff]
    have hgrad0 : gradient h x_bar = 0 := by
      rw [hh_grad_eq x_bar, (h₀_circle (proj23 x_bar) hx_bar.2).2.gradient, lift3_zero_zero]
    refine ⟨hx_mem, WithLp.toLp 2 ![1, 0], ?_, lift3 (-1) 0,
      lift3_zero_mem_normalCone_basicSet hx_mem (-1), ?_⟩
    · rw [basicOpA_eq_on_basicSet hx_mem, mem_subdifferential_l1Norm2_one_zero_iff]
      exact ⟨rfl, by simp⟩
    · rw [hgrad0, zero_add, basicOpA_adjoint_apply]
      ext i
      fin_cases i <;> simp
  exact ⟨η, K₀, h, x, y, z, θ, hη₀, hη₁, hK, fun _ ↦ rfl, fun _ ↦ rfl, hz_ne, hStanding, hOrbit,
    hclust, not_summable_norm_lift3_spiralPt_succ_sub hη₀ hK,
    tendsto_sum_norm_lift3_spiralPt_succ_sub_atTop hη₀ hK,
    not_exists_tendsto_lift3_spiralPt hη₀ hK, hstat, gammaSeq_sq_summable K₀⟩

/-- **Main Counterexample Theorem**: there exists a structured fractional problem instance
`(S, A, K, g, f, h)` satisfying `StandingAssumption` with `rank(A) = 1` and `‖A‖ = 1`, together with
a square-summable S-FSPS schedule `γ` and S-FSPS orbit `(x, y, z, θ)` such that `z^k ≠ 0` for all
`k`, the cluster set of `{x^k}` is `{1} × S¹`, `∑_{k=0}^∞ ‖x^{k+1} - x^k‖ = +∞` (so `{x^k}`
diverges), and every point in the cluster set is a limiting lifted stationary point. -/
theorem main_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3)))
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (f : EuclideanSpace ℝ (Fin 3) → EReal)
      (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (γ : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (y : ℕ → EuclideanSpace ℝ (Fin 3))
      (z : ℕ → EuclideanSpace ℝ (Fin 2))
      (θ : ℕ → ℝ),
      StandingAssumption S A K g f h 1 1 ∧
      Module.finrank ℝ (LinearMap.range A.toLinearMap) = 1 ∧
      ‖A‖ = 1 ∧
      IsSFSPSOrbit S A K g f h 1 2 γ x y z θ ∧
      (∀ k, z k ≠ 0) ∧
      {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle ∧
      ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) atTop atTop ∧
      (¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim)) ∧
      (∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
        IsLimitingLiftedStationary S A K g f h x_bar) ∧
      Summable (fun k ↦ (γ k) ^ 2) := by
  obtain ⟨_, K₀, h, x, y, z, θ, _, _, _, _, _, hz_ne, hStanding, hOrbit, hclust, hnsum, hsum_top,
    hdiv, hstat, hγ2⟩ := exists_basic_counterexample_instance
  exact ⟨basicSet, basicOpA, basicOpK, l1Norm2, basicFuncF, h, gammaSeq K₀, x, y, z, θ, hStanding,
    finrank_range_basicOpA, norm_basicOpA, hOrbit, hz_ne, hclust, hnsum, hsum_top, hdiv, hstat,
    hγ2⟩

end BasicCounterexampleConstruction

end Papers.arxiv_2608_20859

end
