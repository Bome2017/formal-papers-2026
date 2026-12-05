module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2604_02858.NetworkMatrix
public import Papers.arxiv_2604_02858.ProblemSetup

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 4 Scenario-Based EV Charging Game and Joint Satisfiability

Formalizes Section 4 (`autosam1.tex`, `arXiv:2604.02858v2`)
under standard Lean axioms: multi-period scenario EV game, ring communication graph
(`N = 20, T = 24, m = 128`), 1D scalar bridge (`evCharging1DCost`), and joint witness
`exists_nontrivial_joint_assumptions` verifying all game and network regularity assumptions.
-/

public section
open Filter Set Topology
open scoped Matrix
namespace Papers.arxiv_2604_02858

private lemma inner_affine_coupling_ge {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : Fin n → ℝ} {tau rhoBar μ : ℝ} (hμ : ∀ i, μ ≤ a i + tau)
    (hrho : 0 ≤ rhoBar) (d g : PiLp 2 (fun _ : Fin n ↦ E))
    (hg : ∀ i, g i = (a i + tau) • d i + rhoBar • ∑ j : Fin n, d j) :
    μ * ‖d‖ ^ 2 ≤ inner ℝ g d := by
  have hi : inner ℝ g d = (∑ i, (a i + tau) * ‖d i‖ ^ 2) + rhoBar * ‖∑ j, d j‖ ^ 2 := by
    rw [PiLp.inner_apply]; simp_rw [hg, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
      real_inner_self_eq_norm_sq]
  have hd : μ * ‖d‖ ^ 2 ≤ ∑ i : Fin n, (a i + tau) * ‖d i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)
  linarith [mul_nonneg hrho (sq_nonneg ‖∑ j : Fin n, d j‖)]
private lemma norm_affine_coupling_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a c : Fin n → ℝ} {tau A R D : ℝ} (hA_nn : 0 ≤ A) (hR_nn : 0 ≤ R)
    (hD : 0 ≤ D) (hA : ∀ i, |a i + tau| ≤ A) (hc : ∀ i, |c i| ≤ R) {d s : Fin n → E}
    (hd : ∑ i : Fin n, ‖d i‖ ^ 2 ≤ D ^ 2) (hs : ∑ i : Fin n, ‖s i‖ ^ 2 ≤ (n : ℝ) ^ 2 * D ^ 2) :
    ‖WithLp.toLp 2 fun i : Fin n ↦ (a i + tau) • d i + c i • s i‖ ≤ (A + (n : ℝ) * R) * D := by
  have hb (w : Fin n → ℝ) (B : ℝ) (u : Fin n → E) (S : ℝ) (hB : 0 ≤ B) (hS : 0 ≤ S)
      (hw : ∀ i, |w i| ≤ B) (hu : ∑ i, ‖u i‖ ^ 2 ≤ S ^ 2) :
      ‖WithLp.toLp 2 fun i : Fin n ↦ w i • u i‖ ≤ B * S := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hB hS) ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg B)))
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)
  rw [show (WithLp.toLp 2 fun i : Fin n ↦ (a i + tau) • d i + c i • s i) = (WithLp.toLp 2 fun i ↦
      (a i + tau) • d i) + (WithLp.toLp 2 fun i ↦ c i • s i) by ext; rfl]
  linarith [norm_add_le (WithLp.toLp 2 fun i ↦ (a i + tau) • d i) (WithLp.toLp 2 fun i ↦
    c i • s i), hb (fun i ↦ a i + tau) A d D hA_nn hD hA hd, hb c R s ((n : ℝ) * D) hR_nn
    (by positivity) hc (by simpa only [mul_pow] using hs)]
private lemma sum_sq_coord_sum_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] (v : Fin n → E) :
    ∑ _i : Fin n, ‖∑ j : Fin n, v j‖ ^ 2 ≤ (n : ℝ) ^ 2 * ∑ j : Fin n, ‖v j‖ ^ 2 := by
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ v) 2).trans <| by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ ‖v j‖)
  simpa [mul_assoc, sq] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
private lemma sum_update_add_group_eq {n : ℕ} {G : Type*} [AddCommGroup G] (x : Fin n → G)
    (i : Fin n) (u : G) : ∑ j : Fin n, Function.update x i u j = u - x i + ∑ j : Fin n, x j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ
    x (Finset.mem_univ i), Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne
    (Finset.ne_of_mem_erase hj) u x, Function.update_self]; abel
private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {v x : E} (c : ℝ) (hf : HasGradientAt f v x) :
    HasGradientAt (fun y ↦ c * f y) (c • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; convert hf.const_smul c using 1; ext; simp

/-! ### Multi-Period Scenario-Based EV Charging Game -/
section ScenarioEvGame
/-- Multi-period EV charging feasible strategy set in `EuclideanSpace ℝ (Fin T)`. -/
def scenarioEvActionSet {n T : ℕ} (pBar E : Fin n → ℝ) : Fin n → Set (EuclideanSpace ℝ (Fin T)) :=
  fun i ↦ {x | (∀ t : Fin T, 0 ≤ x t ∧ x t ≤ pBar i) ∧ ∑ t : Fin T, x t = E i}
theorem scenarioEvActionSet_def {n T : ℕ} (pBar E : Fin n → ℝ) : scenarioEvActionSet (T := T)
    pBar E = fun i ↦ {x | (∀ t : Fin T, 0 ≤ x t ∧ x t ≤ pBar i) ∧ ∑ t, x t = E i} := by rfl
@[grind =] theorem scenarioEvActionSet_apply {n T : ℕ} (pBar E : Fin n → ℝ) (i : Fin n) :
    scenarioEvActionSet (T := T) pBar E i =
      {x | (∀ t : Fin T, 0 ≤ x t ∧ x t ≤ pBar i) ∧ ∑ t, x t = E i} := by rfl
@[simp, grind =] theorem mem_scenarioEvActionSet_iff {n T : ℕ} {pBar E : Fin n → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin T)} : x ∈ scenarioEvActionSet (T := T) pBar E i ↔
      (∀ t : Fin T, 0 ≤ x t ∧ x t ≤ pBar i) ∧ ∑ t : Fin T, x t = E i := by exact Iff.rfl
/-- Nonemptiness of `scenarioEvActionSet pBar E i` when `0 < T` and `0 ≤ E i ≤ T * pBar i`. -/
theorem nonempty_scenarioEvActionSet {n : ℕ} (T : ℕ) (pBar E : Fin n → ℝ) (hT : 0 < T) (i : Fin n)
    (hE0 : 0 ≤ E i) (hET : E i ≤ (T : ℝ) * pBar i) :
    (scenarioEvActionSet (T := T) pBar E i).Nonempty :=
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  ⟨WithLp.toLp 2 (fun _ : Fin T ↦ E i / (T : ℝ)), fun _ ↦ ⟨div_nonneg hE0 hTp.le,
    (div_le_iff₀ hTp).mpr (by linarith)⟩, by simp [nsmul_eq_mul, mul_div_cancel₀ _ hTp.ne']⟩
/-- Convexity of `scenarioEvActionSet pBar E i` in `EuclideanSpace ℝ (Fin T)`. -/
theorem convex_scenarioEvActionSet {n : ℕ} (T : ℕ) (pBar E : Fin n → ℝ) (i : Fin n) :
    Convex ℝ (scenarioEvActionSet (T := T) pBar E i) := by
  rintro x hx y hy a b ha hb hab; rw [mem_scenarioEvActionSet_iff] at hx hy ⊢
  refine ⟨fun t ↦ ⟨add_nonneg (mul_nonneg ha (hx.1 t).1) (mul_nonneg hb (hy.1 t).1), ?_⟩, ?_⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← add_mul, hab] using
      add_le_add (mul_le_mul_of_nonneg_left (hx.1 t).2 ha)
        (mul_le_mul_of_nonneg_left (hy.1 t).2 hb)
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, ← add_mul, hab]
/-- Closedness of `scenarioEvActionSet pBar E i` in `EuclideanSpace ℝ (Fin T)`. -/
theorem isClosed_scenarioEvActionSet {n : ℕ} (T : ℕ) (pBar E : Fin n → ℝ) (i : Fin n) :
    IsClosed (scenarioEvActionSet (T := T) pBar E i) := by
  have ht := fun t : Fin T ↦ PiLp.continuous_apply 2 (fun _ : Fin T ↦ ℝ) t
  rw [show scenarioEvActionSet (T := T) pBar E i = (⋂ t, {x | 0 ≤ x t} ∩ {x | x t ≤ pBar i}) ∩
      {x | ∑ t : Fin T, x t = E i} by ext; simp]
  exact (isClosed_iInter fun t ↦ (isClosed_le continuous_const (ht t)).inter
    (isClosed_le (ht t) continuous_const)).inter (isClosed_eq (by fun_prop) continuous_const)
/-- Compactness of `scenarioEvActionSet pBar E i` in `EuclideanSpace ℝ (Fin T)`. -/
theorem isCompact_scenarioEvActionSet {n : ℕ} (T : ℕ) (pBar E : Fin n → ℝ) (i : Fin n) :
    IsCompact (scenarioEvActionSet (T := T) pBar E i) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_scenarioEvActionSet T pBar E i)
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨Real.sqrt ((T : ℝ) * (max (pBar i) 0) ^ 2),
      fun x hx ↦ ?_⟩)
  rw [mem_scenarioEvActionSet_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (hx.1 t).1
    ((hx.1 t).2.trans (le_max_left (pBar i) 0)) 2).trans (by simp)

section ScenarioEvParams
variable {n m T : ℕ} (a : Fin n → ℝ) (tau : ℝ) (pref : Fin n → EuclideanSpace ℝ (Fin T))
  (lam b c : Fin m → EuclideanSpace ℝ (Fin T)) (rho : Fin m → ℝ)

/-- Multi-period scenario component cost $f_i(\mathbf{x}; \ell)$. -/
noncomputable def scenarioEvCost (i : Fin n) (ℓ : Fin m)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : ℝ := (a i / 2) * ‖x i - pref i‖ ^ 2 +
  inner ℝ (lam ℓ) (x i) + (rho ℓ / 2) * ‖(∑ j : Fin n, x j) + b ℓ - c ℓ‖ ^ 2 +
  (tau / 2) * ‖x i‖ ^ 2
theorem scenarioEvCost_def (i : Fin n) (ℓ : Fin m) (x : Fin n → EuclideanSpace ℝ (Fin T)) :
    scenarioEvCost a tau pref lam b c rho i ℓ x = (a i / 2) * ‖x i - pref i‖ ^ 2 +
      inner ℝ (lam ℓ) (x i) + (rho ℓ / 2) * ‖(∑ j, x j) + b ℓ - c ℓ‖ ^ 2 +
      (tau / 2) * ‖x i‖ ^ 2 := by rfl
@[simp, grind =] theorem scenarioEvCost_apply (i : Fin n) (ℓ : Fin m)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : scenarioEvCost a tau pref lam b c rho i ℓ x =
    (a i / 2) * ‖x i - pref i‖ ^ 2 + inner ℝ (lam ℓ) (x i) +
      (rho ℓ / 2) * ‖(∑ j, x j) + b ℓ - c ℓ‖ ^ 2 + (tau / 2) * ‖x i‖ ^ 2 := by rfl
/-- Sample-average cost $f_i(\mathbf{x}) = \frac{1}{m}\sum_{\ell=1}^m f_i(\mathbf{x}; \ell)$. -/
noncomputable def scenarioEvAvgCost (i : Fin n) (x : Fin n → EuclideanSpace ℝ (Fin T)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ ℓ : Fin m, scenarioEvCost a tau pref lam b c rho i ℓ x
theorem scenarioEvAvgCost_def (i : Fin n) (x : Fin n → EuclideanSpace ℝ (Fin T)) :
    scenarioEvAvgCost a tau pref lam b c rho i x =
      (m : ℝ)⁻¹ * ∑ ℓ : Fin m, scenarioEvCost a tau pref lam b c rho i ℓ x := by rfl
@[simp, grind =] theorem scenarioEvAvgCost_apply (i : Fin n)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : scenarioEvAvgCost a tau pref lam b c rho i x =
    (m : ℝ)⁻¹ * ∑ ℓ : Fin m, scenarioEvCost a tau pref lam b c rho i ℓ x := by rfl
/-- Multi-period component partial gradient $\nabla_{x_i} f_i(\mathbf{x}; \ell)$. -/
noncomputable def scenarioEvPartialGrad (i : Fin n) (ℓ : Fin m)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  a i • (x i - pref i) + lam ℓ + rho ℓ • ((∑ j : Fin n, x j) + b ℓ - c ℓ) + tau • x i
theorem scenarioEvPartialGrad_def (i : Fin n) (ℓ : Fin m)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : scenarioEvPartialGrad a tau pref lam b c rho i ℓ x =
    a i • (x i - pref i) + lam ℓ + rho ℓ • ((∑ j : Fin n, x j) + b ℓ - c ℓ) + tau • x i := by rfl
@[simp, grind =] theorem scenarioEvPartialGrad_apply (i : Fin n) (ℓ : Fin m)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : scenarioEvPartialGrad a tau pref lam b c rho i ℓ x =
    a i • (x i - pref i) + lam ℓ + rho ℓ • ((∑ j : Fin n, x j) + b ℓ - c ℓ) + tau • x i := by rfl
/-- Full averaged pseudo-gradient $\nabla F(\mathbf{x})$ of the multi-period EV game. -/
noncomputable def scenarioEvPseudoGrad (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T)) := WithLp.toLp 2 fun i ↦
  (m : ℝ)⁻¹ • ∑ ℓ : Fin m, scenarioEvPartialGrad a tau pref lam b c rho i ℓ (WithLp.ofLp x)
theorem scenarioEvPseudoGrad_def (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) :
    scenarioEvPseudoGrad a tau pref lam b c rho x = WithLp.toLp 2 fun i ↦ (m : ℝ)⁻¹ •
      ∑ ℓ : Fin m, scenarioEvPartialGrad a tau pref lam b c rho i ℓ (WithLp.ofLp x) := by rfl
@[simp, grind =] theorem scenarioEvPseudoGrad_apply
    (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) (i : Fin n) :
    scenarioEvPseudoGrad a tau pref lam b c rho x i = (m : ℝ)⁻¹ •
      ∑ ℓ : Fin m, scenarioEvPartialGrad a tau pref lam b c rho i ℓ (WithLp.ofLp x) := by rfl

/-- Exact unilateral Fréchet gradient of `scenarioEvCost` at `x i`. -/
theorem hasGradientAt_unilateral_scenarioEvCost (i : Fin n) (ℓ : Fin m)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) :
    HasGradientAt (fun u ↦ scenarioEvCost a tau pref lam b c rho i ℓ (Function.update x i u))
      (scenarioEvPartialGrad a tau pref lam b c rho i ℓ x) (x i) := by
  let s : EuclideanSpace ℝ (Fin T) := (∑ j : Fin n, x j) - x i + b ℓ - c ℓ
  have hq (p : EuclideanSpace ℝ (Fin T)) (d : ℝ) :
      HasGradientAt (fun u ↦ (d / 2) * ‖u - p‖ ^ 2) (d • (x i - p)) (x i) := by
    have hns : HasGradientAt (fun y : EuclideanSpace ℝ (Fin T) ↦ ‖y - p‖ ^ 2) ((2 : ℝ) •
        (x i - p)) (x i) := hasGradientAt_iff_hasFDerivAt.mpr <| (HasFDerivAt.norm_sq
      ((hasFDerivAt_id (x i)).sub_const p)).congr_fderiv (by ext v; simp [two_smul])
    convert hasGradientAt_const_mul (d / 2) hns using 1; rw [smul_smul]; ring_nf
  have h2 : HasGradientAt (fun u ↦ inner ℝ (lam ℓ) u) (lam ℓ) (x i) :=
    hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ _ (lam ℓ)).hasFDerivAt
  have hf : (fun u ↦ scenarioEvCost a tau pref lam b c rho i ℓ (Function.update x i u)) =
      fun u ↦ ((a i / 2) * ‖u - pref i‖ ^ 2 + inner ℝ (lam ℓ) u) +
        ((rho ℓ / 2) * ‖u - (-s)‖ ^ 2 + (tau / 2) * ‖u - 0‖ ^ 2) := by
    ext u; simp only [scenarioEvCost_apply, Function.update_self, sum_update_add_group_eq,
      sub_neg_eq_add, sub_zero]
    rw [show u - x i + ∑ j : Fin n, x j + b ℓ - c ℓ = u + s by dsimp [s]; abel]; ring
  have hg : scenarioEvPartialGrad a tau pref lam b c rho i ℓ x = (a i • (x i - pref i) + lam ℓ) +
      (rho ℓ • (x i - (-s)) + tau • (x i - 0)) := by
    dsimp [scenarioEvPartialGrad, s]; rw [sub_neg_eq_add, sub_zero]; abel_nf
  rw [hf, hg, hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_add]
  exact ((hq (pref i) (a i)).hasFDerivAt.add h2.hasFDerivAt).add
    ((hq (-s) (rho ℓ)).hasFDerivAt.add (hq 0 tau).hasFDerivAt)
/-- Unilateral Fréchet gradient of `scenarioEvAvgCost` at `x i`. -/
theorem hasGradientAt_unilateral_scenarioEvAvgCost (i : Fin n)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) :
    HasGradientAt (fun u ↦ scenarioEvAvgCost a tau pref lam b c rho i (Function.update x i u))
      (scenarioEvPseudoGrad a tau pref lam b c rho (WithLp.toLp 2 x) i) (x i) := by
  have hs : HasGradientAt (fun u ↦ ∑ ℓ : Fin m, scenarioEvCost a tau pref lam b c rho i ℓ
      (Function.update x i u)) (∑ ℓ : Fin m, scenarioEvPartialGrad a tau pref lam b c rho i ℓ x)
      (x i) := by rw [hasGradientAt_iff_hasFDerivAt, map_sum]; convert HasFDerivAt.fun_sum fun ℓ _ ↦
    (hasGradientAt_unilateral_scenarioEvCost a tau pref lam b c rho i ℓ x).hasFDerivAt
  exact hasGradientAt_const_mul (m : ℝ)⁻¹ hs
/-- Unilateral `(a i + tau + rho ℓ)`-strong convexity of `scenarioEvCost` on convex sets. -/
theorem strongConvexOn_unilateral_scenarioEvCost (i : Fin n) (ℓ : Fin m)
    {S : Set (EuclideanSpace ℝ (Fin T))} (hS : Convex ℝ S)
    (x : Fin n → EuclideanSpace ℝ (Fin T)) : StrongConvexOn S (a i + tau + rho ℓ)
      (fun u ↦ scenarioEvCost a tau pref lam b c rho i ℓ (Function.update x i u)) := by
  rw [strongConvexOn_iff_convex]
  let s := (∑ j : Fin n, x j) - x i + b ℓ - c ℓ; let v := lam ℓ - a i • pref i + rho ℓ • s
  let c0 : ℝ := (a i / 2) * ‖pref i‖ ^ 2 + (rho ℓ / 2) * ‖s‖ ^ 2
  rw [show (fun u ↦ scenarioEvCost a tau pref lam b c rho i ℓ (Function.update x i u) -
      (a i + tau + rho ℓ) / 2 * ‖u‖ ^ 2) = fun u ↦ inner ℝ v u + c0 by
    ext u; simp only [scenarioEvCost_apply, Function.update_self, sum_update_add_group_eq]
    rw [show u - x i + ∑ j : Fin n, x j + b ℓ - c ℓ = u + s by dsimp [s]; abel]
    dsimp [v, c0]; simp only [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq
      (u - pref i), ← real_inner_self_eq_norm_sq (u + s), ← real_inner_self_eq_norm_sq (pref i),
      ← real_inner_self_eq_norm_sq s, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left]; rw [real_inner_comm u (pref i), real_inner_comm u s]
    ring]
  exact ((innerSL ℝ v).toLinearMap.convexOn hS).add_const c0

private lemma scenarioEvPartialGrad_sub (i : Fin n) (ℓ : Fin m)
    (x y : Fin n → EuclideanSpace ℝ (Fin T)) : scenarioEvPartialGrad a tau pref lam b c rho i ℓ
      x - scenarioEvPartialGrad a tau pref lam b c rho i ℓ y =
      (a i + tau) • (x i - y i) + rho ℓ • ∑ j : Fin n, (x j - y j) := by
  ext t; simp only [scenarioEvPartialGrad_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_sub_distrib]; ring
private lemma scenarioEvPseudoGrad_sub_apply (hm : 0 < m)
    (x y : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) (i : Fin n) :
    (scenarioEvPseudoGrad a tau pref lam b c rho x -
        scenarioEvPseudoGrad a tau pref lam b c rho y) i = (a i + tau) • (x i - y i) +
      ((m : ℝ)⁻¹ * ∑ ℓ : Fin m, rho ℓ) • ∑ j : Fin n, (x j - y j) := by
  simp only [PiLp.sub_apply, scenarioEvPseudoGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [scenarioEvPartialGrad_sub]; rw [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_smul, smul_add, ← Nat.cast_smul_eq_nsmul ℝ m]
  simp_rw [smul_smul]; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]
/-- Strong monotonicity of `scenarioEvPseudoGrad` with modulus `μ`. -/
theorem stronglyMonotoneOn_pseudoGrad_scenarioEvCost (hm : 0 < m) {μ : ℝ}
    (hμ : ∀ i, μ ≤ a i + tau) (hrho : ∀ ℓ, 0 ≤ rho ℓ)
    (S : Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T)))) :
    GameTheory.IsStronglyMonotoneOperatorOn S μ (scenarioEvPseudoGrad a tau pref lam b c rho) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  exact inner_affine_coupling_ge hμ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun ℓ _ ↦ hrho ℓ)) (x - y) _
    (scenarioEvPseudoGrad_sub_apply a tau pref lam b c rho hm x y)
/-- Global Lipschitz continuity of `scenarioEvPartialGrad`. -/
theorem lipschitz_scenarioEvPartialGrad (i : Fin n) (ℓ : Fin m) {L : ℝ}
    (hL : |a i + tau| + (n : ℝ) * |rho ℓ| ≤ L)
    (x z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) :
    ‖scenarioEvPartialGrad a tau pref lam b c rho i ℓ (WithLp.ofLp x) -
      scenarioEvPartialGrad a tau pref lam b c rho i ℓ (WithLp.ofLp z)‖ ≤ L * ‖x - z‖ := by
  have hc (j : Fin n) : ‖x j - z j‖ ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) j
  have hs : ‖∑ j : Fin n, (x j - z j)‖ ≤ (n : ℝ) * ‖x - z‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hc j).trans (by simp))
  rw [scenarioEvPartialGrad_sub]; refine (norm_add_le _ _).trans ?_
  simpa only [norm_smul, Real.norm_eq_abs] using (add_le_add (mul_le_mul_of_nonneg_left (hc i)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left hs (abs_nonneg _))).trans
    (by nlinarith [norm_nonneg (x - z)])
/-- Global Lipschitz continuity of `scenarioEvPseudoGrad`. -/
theorem lipschitz_scenarioEvPseudoGrad (hm : 0 < m) {A R : ℝ} (hA : ∀ i, |a i + tau| ≤ A)
    (hR : ∀ ℓ, |rho ℓ| ≤ R) (x z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) :
    ‖scenarioEvPseudoGrad a tau pref lam b c rho x -
      scenarioEvPseudoGrad a tau pref lam b c rho z‖ ≤ (A + (n : ℝ) * R) * ‖x - z‖ := by
  by_cases hn : n = 0; · subst hn; rw [show x = z by ext i; exact Fin.elim0 i]; simp
  let rhoBar : ℝ := (m : ℝ)⁻¹ * ∑ ℓ : Fin m, rho ℓ
  have hrb : |rhoBar| ≤ R := by
    rw [show |rhoBar| = (m : ℝ)⁻¹ * |∑ ℓ : Fin m, rho ℓ| by
      dsimp [rhoBar]; rw [abs_mul, abs_of_nonneg (by positivity)]]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ℓ _ ↦ hR ℓ)) (by positivity)).trans (by simp [hm.ne'])
  have hxz : ∑ j : Fin n, ‖x j - z j‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, le_rfl]
  rw [show scenarioEvPseudoGrad a tau pref lam b c rho x - scenarioEvPseudoGrad a tau pref lam b c
      rho z = WithLp.toLp 2 fun i ↦ (a i + tau) • (x i - z i) + rhoBar • ∑ j, (x j - z j) by
    ext i t; exact congrArg (fun w : EuclideanSpace ℝ (Fin T) ↦ w t)
      (scenarioEvPseudoGrad_sub_apply a tau pref lam b c rho hm x z i)]
  exact norm_affine_coupling_le ((abs_nonneg _).trans (hA ⟨0, Nat.pos_of_ne_zero hn⟩))
    ((abs_nonneg _).trans (hR ⟨0, hm⟩)) (norm_nonneg _) hA (fun _ ↦ hrb) hxz
    ((sum_sq_coord_sum_le fun j ↦ x j - z j).trans (mul_le_mul_of_nonneg_left hxz (sq_nonneg _)))
/-- Variational inequality equivalence for the multi-period scenario EV charging game. -/
theorem isNashEquilibriumOn_neg_scenarioEv_iff_vi (pBar E : Fin n → ℝ)
    (hconv_cost : ∀ i (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))),
      ConvexOn ℝ (scenarioEvActionSet (T := T) pBar E i) (fun u ↦ scenarioEvAvgCost a tau pref
        lam b c rho i (Function.update (WithLp.ofLp x) i u)))
    (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) :
    GameTheory.IsNashEquilibriumOn (scenarioEvActionSet (T := T) pBar E)
        (fun i y ↦ -scenarioEvAvgCost a tau pref lam b c rho i y) (WithLp.ofLp x) ↔
      GameTheory.IsVariationalInequalitySol
        (GameTheory.piLpStrategySet (scenarioEvActionSet (T := T) pBar E))
        (scenarioEvPseudoGrad a tau pref lam b c rho) x := by
  rw [GameTheory.isNashEquilibriumOn_iff,
    GameTheory.isVariationalInequalitySol_piLpStrategySet_iff, ← forall_and]
  refine forall_congr' fun i ↦ and_congr_right fun hxi ↦ ?_
  have hg := hasGradientAt_unilateral_scenarioEvAvgCost a tau pref lam b c rho i (WithLp.ofLp x)
  rw [WithLp.toLp_ofLp] at hg
  simpa only [neg_le_neg_iff, isMinOn_iff, Function.update_eq_self,
    GameTheory.isVariationalInequalitySol_iff, hxi, true_and] using
    GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn (hconv_cost i x) hxi
      (g := fun _ ↦ scenarioEvPseudoGrad a tau pref lam b c rho x i) hg
/-- Existence and uniqueness of the constrained Nash equilibrium for the multi-period EV game. -/
theorem existsUnique_nashEquilibrium_scenarioEvGame (pBar E : Fin n → ℝ) (hT : 0 < T) (hm : 0 < m)
    (hE0 : ∀ i, 0 ≤ E i) (hET : ∀ i, E i ≤ (T : ℝ) * pBar i) {μ : ℝ} (hμ : 0 < μ)
    (ha : ∀ i, μ ≤ a i + tau) (hrho : ∀ ℓ, 0 ≤ rho ℓ) :
    ∃! xStar : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T)),
      GameTheory.IsNashEquilibriumOn (scenarioEvActionSet (T := T) pBar E)
        (fun i y ↦ -scenarioEvAvgCost a tau pref lam b c rho i y) (WithLp.ofLp xStar) := by
  have hne := fun i ↦ nonempty_scenarioEvActionSet T pBar E hT i (hE0 i) (hET i)
  have hconv := convex_scenarioEvActionSet T pBar E
  have hcc (i) (x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin T))) :
      ConvexOn ℝ (scenarioEvActionSet (T := T) pBar E i) (fun u ↦ scenarioEvAvgCost a tau pref
        lam b c rho i (Function.update x.ofLp i u)) :=
    ⟨hconv i, fun u hu v hv α β hα hβ hαβ ↦ by
      have hs : ∑ ℓ : Fin m, scenarioEvCost a tau pref lam b c rho i ℓ (Function.update x.ofLp i
          (α • u + β • v)) ≤ ∑ ℓ : Fin m, (α * scenarioEvCost a tau pref lam b c rho i ℓ
          (Function.update x.ofLp i u) + β * scenarioEvCost a tau pref lam b c rho i ℓ
          (Function.update x.ofLp i v)) := Finset.sum_le_sum fun ℓ _ ↦ by
        have hnn : 0 ≤ a i + tau + rho ℓ := by linarith [hμ, ha i, hrho ℓ]
        simpa only [smul_eq_mul] using ((strongConvexOn_unilateral_scenarioEvCost a tau pref lam
          b c rho i ℓ (hconv i) x.ofLp).convexOn (fun _ ↦ by positivity)).2 hu hv hα hβ hαβ
      simpa only [scenarioEvAvgCost_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hs (by positivity)⟩
  let A : ℝ := ∑ i : Fin n, |a i + tau|; let R : ℝ := ∑ ℓ : Fin m, |rho ℓ|
  have hA i : |a i + tau| ≤ A :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j + tau)) (Finset.mem_univ i)
  have hR ℓ : |rho ℓ| ≤ R :=
    Finset.single_le_sum (fun q _ ↦ abs_nonneg (rho q)) (Finset.mem_univ ℓ)
  obtain ⟨xStar, hxStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet (isClosed_scenarioEvActionSet T pBar E))
      (GameTheory.convex_piLpStrategySet hconv) hμ (le_max_left μ (A + (n : ℝ) * R))
      (stronglyMonotoneOn_pseudoGrad_scenarioEvCost a tau pref lam b c rho hm ha hrho _)
      fun x _ z _ ↦ (lipschitz_scenarioEvPseudoGrad a tau pref lam b c rho hm hA hR x z).trans
        (mul_le_mul_of_nonneg_right (le_max_right μ (A + (n : ℝ) * R)) (norm_nonneg _))
  exact ⟨xStar, (isNashEquilibriumOn_neg_scenarioEv_iff_vi a tau pref lam b c rho pBar E hcc
    xStar).mpr hxStar, fun y hy ↦ huniq y ((isNashEquilibriumOn_neg_scenarioEv_iff_vi a tau pref
    lam b c rho pBar E hcc y).mp hy)⟩
end ScenarioEvParams
end ScenarioEvGame

/-! ### Communication Ring Graph and Metropolis Weights -/
section RingGraphMetropolis
/-- Undirected `n`-node ring adjacency matrix with weight `w` on cyclic nearest neighbors. -/
def ringAdjMatrix (n : ℕ) (w : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
  if i ≠ j ∧ (j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) then w else 0
theorem ringAdjMatrix_def (n : ℕ) (w : ℝ) : ringAdjMatrix n w = Matrix.of fun i j ↦
    if i ≠ j ∧ (j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) then w else 0 := by rfl
@[simp, grind =] theorem ringAdjMatrix_apply (n : ℕ) (w : ℝ) (i j : Fin n) : ringAdjMatrix n w i j =
    if i ≠ j ∧ (j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) then w else 0 := by rfl
/-- Symmetry of `ringAdjMatrix n w`. -/
theorem isSymm_ringAdjMatrix (n : ℕ) (w : ℝ) : (ringAdjMatrix n w)ᵀ = ringAdjMatrix n w := by
  ext i j; simp only [Matrix.transpose_apply, ringAdjMatrix_apply, ne_comm, or_comm]
/-- Entrywise nonnegativity of `ringAdjMatrix n w` for `0 ≤ w`. -/
theorem nonneg_ringAdjMatrix (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (i j : Fin n) :
    0 ≤ ringAdjMatrix n w i j := by simp only [ringAdjMatrix_apply]; split_ifs <;> [exact hw; rfl]
private lemma ring_succ_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ≠ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp only at hv
  by_cases hi1 : i.val + 1 < n <;> [rw [Nat.mod_eq_of_lt hi1] at hv;
    rw [show i.val + 1 = n by omega, Nat.mod_self] at hv] <;> omega
/-- Connectivity of `(ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive` for `3 ≤ n` and
`0 < w`. -/
theorem connected_supportDigraph_ringAdjMatrix {n : ℕ} (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    (ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.Connected := by
  let step : Fin n → Fin n := fun k ↦ ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hstep (k : Fin n) :
      (ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.Adj k (step k) := by
    have hne := ring_succ_ne (by omega : 2 ≤ n) k
    simp [supportDigraph_toSimpleGraphInclusive_adj (isSymm_ringAdjMatrix n w),
      ringAdjMatrix_apply, step, hne, hw]
  have hreach (d : ℕ) :
      (ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.Reachable ⟨0, by omega⟩
        ⟨d % n, Nat.mod_lt _ (by omega)⟩ := by
    induction d with | zero => simp | succ d ih =>
      rw [show (⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = step ⟨d % n,
        Nat.mod_lt _ (by omega)⟩ by ext; simp [step, Nat.add_mod]]
      exact ih.trans (SimpleGraph.Adj.reachable (hstep _))
  have h0 (u : Fin n) :
      (ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.Reachable ⟨0, by omega⟩ u :=
    (show (⟨u.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u by
      ext; exact Nat.mod_eq_of_lt u.isLt) ▸ hreach u.val
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
/-- Positive definiteness of `networkMatrix (ringAdjMatrix n w)` for `3 ≤ n` and `0 < w`. -/
theorem posDef_networkMatrix_ringAdjMatrix {n : ℕ} (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    (networkMatrix (ringAdjMatrix n w)).PosDef :=
  posDef_networkMatrix_of_connected_edges (by omega : 2 ≤ n) (isSymm_ringAdjMatrix n w)
    (nonneg_ringAdjMatrix n hw.le) (connected_supportDigraph_ringAdjMatrix hn hw)
/-- Exact two-neighbor adjacency characterization and degree-`2` row sum on the `n`-node ring. -/
theorem neighborSet_supportDigraph_ringAdjMatrix {n : ℕ} (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w)
    (i : Fin n) :
    let fwd : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let bwd : Fin n := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
    fwd ≠ bwd ∧
      (ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.neighborSet i = {fwd, bwd} ∧
      ∑ j : Fin n, ringAdjMatrix n w i j = 2 * w := by
  intro fwd bwd
  have hmb : i.val = (bwd.val + 1) % n := by dsimp [bwd]; rw [Nat.mod_add_mod,
    show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hnf : i ≠ fwd := ring_succ_ne (by omega) i
  have hnb : i ≠ bwd := fun h ↦ hnf (Fin.ext (by rw [← h] at hmb; exact hmb))
  have hfb : fwd ≠ bwd := fun h ↦ by
    have h1 := congrArg Fin.val h; dsimp [fwd] at h1; rw [← h1, Nat.mod_add_mod] at hmb
    by_cases h2 : i.val + 2 < n <;> [rw [Nat.mod_eq_of_lt h2] at hmb;
      rw [show i.val + 1 + 1 = n + (i.val + 2 - n) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at hmb] <;> omega
  have hwf : ringAdjMatrix n w i fwd = w := by simp [ringAdjMatrix_apply, hnf, fwd]
  have hwb : ringAdjMatrix n w i bwd = w := by simp [ringAdjMatrix_apply, hnb, hmb]
  have hset :
      (ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.neighborSet i = {fwd, bwd} := by
    ext j
    simp only [SimpleGraph.mem_neighborSet,
      supportDigraph_toSimpleGraphInclusive_adj (isSymm_ringAdjMatrix n w),
      Set.mem_insert_iff, Set.mem_singleton_iff, ringAdjMatrix_apply]
    refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
      [exact ⟨hnf, by simp [hnf, fwd, hw]⟩; exact ⟨hnb, by simp [hnb, hmb, hw]⟩]⟩
    split_ifs at hp with hc
    · exact hc.2.elim (fun hf ↦ Or.inl (Fin.ext hf)) fun hb ↦ Or.inr (Fin.ext <| by
        dsimp [bwd]; rw [hb, Nat.mod_add_mod, show j.val + 1 + (n - 1) = j.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
    · exact absurd hp (lt_irrefl 0)
  refine ⟨hfb, hset, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ ({fwd, bwd} : Finset (Fin n))) fun j _ hj ↦ ?_,
    Finset.sum_pair hfb, hwf, hwb]; · ring
  have hjn : ¬(ringAdjMatrix n w).supportDigraph.toSimpleGraphInclusive.Adj i j := by
    rw [← SimpleGraph.mem_neighborSet, hset]; simpa using hj
  rw [supportDigraph_toSimpleGraphInclusive_adj (isSymm_ringAdjMatrix n w)] at hjn
  rw [ringAdjMatrix_apply]
  split_ifs with hc <;> [exact absurd ⟨hc.1, by simp [ringAdjMatrix_apply, hc, hw]⟩ hjn; rfl]
/-- Specialization to `N = 20` and Metropolis weight `w = 1 / 3` on the communication ring. -/
theorem posDef_networkMatrix_ring20 : (networkMatrix (ringAdjMatrix 20 (1 / 3))).PosDef :=
  posDef_networkMatrix_ringAdjMatrix (by decide) (by norm_num)
/-- Well-posedness and Nash uniqueness for the 20-player, 24-hour, 128-scenario EV game. -/
theorem existsUnique_nashEquilibrium_scenarioEv20 (pBar E a : Fin 20 → ℝ)
    (pref : Fin 20 → EuclideanSpace ℝ (Fin 24)) (lam b c : Fin 128 → EuclideanSpace ℝ (Fin 24))
    (rho : Fin 128 → ℝ) (hpBar : ∀ i, pBar i ∈ Icc (9 / 2 : ℝ) (15 / 2))
    (hE : ∀ i, E i ∈ Icc (10 : ℝ) 20) (ha : ∀ i, a i ∈ Icc (2 / 5 : ℝ) (4 / 5))
    (hrho : ∀ ℓ, 0 ≤ rho ℓ) :
    (∀ i, (scenarioEvActionSet (T := 24) pBar E i).Nonempty ∧
        Convex ℝ (scenarioEvActionSet (T := 24) pBar E i) ∧
        IsCompact (scenarioEvActionSet (T := 24) pBar E i)) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ (2 / 5 + 1 / 50)
        (scenarioEvPseudoGrad a (1 / 50) pref lam b c rho) ∧
      (networkMatrix (ringAdjMatrix 20 (1 / 3))).PosDef ∧
      ∃! xStar : PiLp 2 (fun _ : Fin 20 ↦ EuclideanSpace ℝ (Fin 24)),
        GameTheory.IsNashEquilibriumOn (scenarioEvActionSet (T := 24) pBar E)
          (fun i y ↦ -scenarioEvAvgCost a (1 / 50) pref lam b c rho i y) (WithLp.ofLp xStar) :=
  have hE0 : ∀ i, 0 ≤ E i := fun i ↦ by linarith [(hE i).1]
  have hET : ∀ i, E i ≤ ((24 : ℕ) : ℝ) * pBar i := fun i ↦ by
    push_cast; linarith [(hE i).2, (hpBar i).1]
  have ha' : ∀ i, 2 / 5 + 1 / 50 ≤ a i + 1 / 50 := fun i ↦ by linarith [(ha i).1]
  ⟨fun i ↦ ⟨nonempty_scenarioEvActionSet 24 pBar E (by decide) i (hE0 i) (hET i),
      convex_scenarioEvActionSet 24 pBar E i, isCompact_scenarioEvActionSet 24 pBar E i⟩,
    stronglyMonotoneOn_pseudoGrad_scenarioEvCost a (1 / 50) pref lam b c rho (by decide) ha' hrho
      Set.univ, posDef_networkMatrix_ring20, existsUnique_nashEquilibrium_scenarioEvGame a (1 / 50)
      pref lam b c rho pBar E (by decide) (by decide) hE0 hET (μ := 2 / 5 + 1 / 50) (by norm_num)
      ha' hrho⟩
/-- Non-vacuous parameter instantiation for the 20-player, 24-hour, 128-scenario EV game. -/
theorem scenarioEv20Params :
    ∃ (pBar E a : Fin 20 → ℝ) (pref : Fin 20 → EuclideanSpace ℝ (Fin 24))
      (lam b c : Fin 128 → EuclideanSpace ℝ (Fin 24)) (rho : Fin 128 → ℝ),
      (∀ i, pBar i ∈ Icc (9 / 2 : ℝ) (15 / 2)) ∧ (∀ i, E i ∈ Icc (10 : ℝ) 20) ∧
      (∀ i, a i ∈ Icc (2 / 5 : ℝ) (4 / 5)) ∧ (∀ ℓ, 0 < rho ℓ) ∧
      (networkMatrix (ringAdjMatrix 20 (1 / 3))).PosDef ∧
      ∃! xStar : PiLp 2 (fun _ : Fin 20 ↦ EuclideanSpace ℝ (Fin 24)),
        GameTheory.IsNashEquilibriumOn (scenarioEvActionSet (T := 24) pBar E)
          (fun i y ↦ -scenarioEvAvgCost a (1 / 50) pref lam b c rho i y)
          (WithLp.ofLp xStar) := by
  obtain ⟨_, _, hpos, huniq⟩ := existsUnique_nashEquilibrium_scenarioEv20 (fun _ ↦ 6) (fun _ ↦ 15)
    (fun _ ↦ 3 / 5) 0 0 0 0 (fun _ ↦ 3 / 200) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  exact ⟨_, _, _, _, _, _, _, _, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, hpos, huniq⟩
end RingGraphMetropolis

/-! ### 1D (`T = 1`) Scalar Bridge and Joint Assumption Satisfiability Witness -/
section ScalarBridge1D
variable {n m : ℕ} (a : Fin n → ℝ) (tau : ℝ) (pref : Fin n → ℝ) (lam b c rho : Fin m → ℝ)

/-- Exact `T = 1` scalar specialization of `scenarioEvCost`. -/
noncomputable def evCharging1DCost (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) : ℝ :=
  (a i / 2) * (x i - pref i) ^ 2 + lam ℓ * x i +
    (rho ℓ / 2) * ((∑ j : Fin n, x j) + b ℓ - c ℓ) ^ 2 + (tau / 2) * x i ^ 2
theorem evCharging1DCost_def (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) :
    evCharging1DCost a tau pref lam b c rho i ℓ x = (a i / 2) * (x i - pref i) ^ 2 +
      lam ℓ * x i + (rho ℓ / 2) * ((∑ j, x j) + b ℓ - c ℓ) ^ 2 + (tau / 2) * x i ^ 2 := by rfl
@[simp, grind =] theorem evCharging1DCost_apply (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) :
    evCharging1DCost a tau pref lam b c rho i ℓ x = (a i / 2) * (x i - pref i) ^ 2 +
      lam ℓ * x i + (rho ℓ / 2) * ((∑ j, x j) + b ℓ - c ℓ) ^ 2 + (tau / 2) * x i ^ 2 := by rfl
/-- Exact identification of `evCharging1DCost` with the `T = 1` case of `scenarioEvCost`. -/
theorem evCharging1DCost_eq_scenarioEvCost (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) :
    evCharging1DCost a tau pref lam b c rho i ℓ x = scenarioEvCost a tau
      (fun j ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ pref j) (fun k ↦ WithLp.toLp 2 fun _ ↦ lam k)
      (fun k ↦ WithLp.toLp 2 fun _ ↦ b k) (fun k ↦ WithLp.toLp 2 fun _ ↦ c k)
      rho i ℓ (fun j ↦ WithLp.toLp 2 fun _ ↦ x j) := by
  simp [evCharging1DCost_apply, scenarioEvCost_apply, EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply, WithLp.ofLp_sum, mul_comm]
/-- Explicit unilateral derivative of `evCharging1DCost`. -/
theorem hasDerivAt_unilateralCost_evCharging1DCost (i : Fin n) (ℓ : Fin m)
    (x : Fin n → ℝ) (u : ℝ) : HasDerivAt (unilateralCost (evCharging1DCost a tau pref lam b c
      rho) i ℓ x) (a i * (u - pref i) + lam ℓ + rho ℓ * ((∑ j : Fin n, Function.update x i u
      j) + b ℓ - c ℓ) + tau * u) u := by
  let r : ℝ := (∑ j : Fin n, x j) - x i + b ℓ - c ℓ
  rw [show unilateralCost (evCharging1DCost a tau pref lam b c rho) i ℓ x = fun t ↦ (a i / 2) *
      (t - pref i) ^ 2 + lam ℓ * t + (rho ℓ / 2) * (t + r) ^ 2 + (tau / 2) * t ^ 2 by
    ext t; simp only [unilateralCost_apply, evCharging1DCost_apply, Function.update_self,
      sum_update_add_group_eq]
    rw [show t - x i + ∑ j, x j + b ℓ - c ℓ = t + r by dsimp [r]; ring]]
  convert (((((HasDerivAt.fun_pow ((hasDerivAt_id' u).sub_const _) 2).const_mul _).add
    ((hasDerivAt_id' u).const_mul _)).add ((HasDerivAt.fun_pow ((hasDerivAt_id' u).add_const r)
    2).const_mul _)).add ((HasDerivAt.fun_pow (hasDerivAt_id' u) 2).const_mul _)) using 1
  rw [sum_update_add_group_eq]; dsimp [r]; norm_num; ring
/-- Unilateral differentiability of `evCharging1DCost` at every joint profile `x`. -/
theorem differentiableAt_unilateralCost_evCharging1DCost (i : Fin n) (ℓ : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (unilateralCost
      (evCharging1DCost a tau pref lam b c rho) i ℓ (WithLp.ofLp x)) (x i) :=
  (hasDerivAt_unilateralCost_evCharging1DCost
    a tau pref lam b c rho i ℓ x.ofLp (x i)).differentiableAt
/-- Closed-form component partial derivative of `evCharging1DCost`. -/
theorem partialGrad_evCharging1DCost (i : Fin n) (ℓ : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ x =
      a i * (x i - pref i) + lam ℓ + rho ℓ * ((∑ j : Fin n, x j) + b ℓ - c ℓ) + tau * x i := by
  rw [partialGrad_apply, (hasDerivAt_unilateralCost_evCharging1DCost a tau pref lam b c rho i ℓ
    x.ofLp (x i)).deriv, Function.update_eq_self]
/-- Continuity of `partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ` on `ℝ^n`. -/
theorem continuous_partialGrad_evCharging1DCost (i : Fin n) (ℓ : Fin m) :
    Continuous (partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ) := by
  rw [funext (partialGrad_evCharging1DCost a tau pref lam b c rho i ℓ)]
  have := fun j : Fin n ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j; fun_prop
/-- Unilateral `μ`-strong convexity of `evCharging1DCost` on convex `S ⊆ ℝ`. -/
theorem strongConvexOn_unilateralCost_evCharging1DCost {S : Set ℝ} (hS : Convex ℝ S) (i : Fin n)
    (ℓ : Fin m) {μ : ℝ} (hμ : μ ≤ a i + tau + rho ℓ) (x : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn S μ
      (unilateralCost (evCharging1DCost a tau pref lam b c rho) i ℓ (WithLp.ofLp x)) := by
  rw [strongConvexOn_iff_convex]
  let A := (a i + tau + rho ℓ - μ) / 2
  let B := -a i * pref i + lam ℓ + rho ℓ * ((∑ j, x j) - x i + b ℓ - c ℓ)
  have hd (u : ℝ) : HasDerivAt (fun t ↦ unilateralCost (evCharging1DCost a tau pref lam b c rho)
      i ℓ x.ofLp t - μ / 2 * ‖t‖ ^ 2) (2 * A * u + B) u := by
    convert ((hasDerivAt_unilateralCost_evCharging1DCost a tau pref lam b c rho i ℓ x.ofLp
      u).sub ((HasDerivAt.fun_pow (hasDerivAt_id' u) 2).const_mul (μ / 2))) using 1
    · ext t; simp [Real.norm_eq_abs, sq_abs]
    · rw [sum_update_add_group_eq]; dsimp [A, B]; norm_num; ring
  have hA0 : 0 ≤ 2 * A := by dsimp [A]; linarith [hμ]
  refine MonotoneOn.convexOn_of_deriv hS (continuous_iff_continuousAt.mpr fun u ↦
    (hd u).continuousAt).continuousOn (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    fun u _ v _ huv ↦ by rw [(hd u).deriv, (hd v).deriv]; nlinarith [hA0]
private lemma partialGrad_evCharging1DCost_sub (i : Fin n) (ℓ : Fin m)
    (x z : EuclideanSpace ℝ (Fin n)) : partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ
      x - partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ z =
      (a i + tau) * (x i - z i) + rho ℓ * ∑ j : Fin n, (x j - z j) := by
  rw [partialGrad_evCharging1DCost, partialGrad_evCharging1DCost,
    ← (Finset.sum_sub_distrib _ _).symm]; ring
/-- Global Lipschitz continuity of `partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ`. -/
theorem lipschitz_partialGrad_evCharging1DCost (i : Fin n) (ℓ : Fin m) {L : ℝ}
    (hL : |a i + tau| + (n : ℝ) * |rho ℓ| ≤ L) (x z : EuclideanSpace ℝ (Fin n)) :
    |partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ x -
      partialGrad (evCharging1DCost a tau pref lam b c rho) i ℓ z| ≤ L * ‖x - z‖ := by
  have hc (j : Fin n) : |x j - z j| ≤ ‖x - z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) j
  have hs : |∑ j : Fin n, (x j - z j)| ≤ (n : ℝ) * ‖x - z‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hc j).trans (by simp))
  rw [partialGrad_evCharging1DCost_sub]; refine (abs_add_le _ _).trans ?_
  simpa only [abs_mul] using (add_le_add (mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))).trans (by nlinarith [norm_nonneg (x - z)])
private lemma lipschitz_rowwise_ev1D {A R D : ℝ} (hA_nn : 0 ≤ A) (hR_nn : 0 ≤ R) (hD : 0 ≤ D)
    (hA : ∀ i, |a i + tau| ≤ A) (hR : ∀ ℓ, |rho ℓ| ≤ R) (q : Fin n → Fin m)
    (xs zs : Fin n → EuclideanSpace ℝ (Fin n)) (hd : ∑ i : Fin n, ‖xs i i - zs i i‖ ^ 2 ≤ D ^ 2)
    (hs : ∑ i : Fin n, ‖∑ j : Fin n, (xs i j - zs i j)‖ ^ 2 ≤ (n : ℝ) ^ 2 * D ^ 2) :
    ‖(WithLp.toLp 2 fun i ↦ partialGrad (evCharging1DCost a tau pref lam b c rho) i (q i)
        (xs i)) - (WithLp.toLp 2 fun i ↦ partialGrad (evCharging1DCost a tau pref lam b c rho) i
        (q i) (zs i))‖ ≤ (A + (n : ℝ) * R) * D := by
  have hsub : (WithLp.toLp 2 fun i ↦ partialGrad (evCharging1DCost a tau pref lam b c rho) i (q i)
      (xs i)) - (WithLp.toLp 2 fun i ↦ partialGrad (evCharging1DCost a tau pref lam b c rho) i
      (q i) (zs i)) = WithLp.toLp 2 fun i ↦ (a i + tau) • (xs i i - zs i i) +
      rho (q i) • ∑ j : Fin n, (xs i j - zs i j) := by
    ext i; simp only [PiLp.sub_apply, smul_eq_mul]
    exact partialGrad_evCharging1DCost_sub a tau pref lam b c rho i (q i) (xs i) (zs i)
  rw [hsub]; exact norm_affine_coupling_le hA_nn hR_nn hD hA (fun i ↦ hR (q i)) hd hs
/-- Global Lipschitz continuity of `compPseudoGrad (evCharging1DCost ...) q`. -/
theorem lipschitz_compPseudoGrad_evCharging1DCost {A R : ℝ} (hA : ∀ i, |a i + tau| ≤ A)
    (hR : ∀ ℓ, |rho ℓ| ≤ R) (q : Fin n → Fin m) (x z : EuclideanSpace ℝ (Fin n)) :
    ‖compPseudoGrad (evCharging1DCost a tau pref lam b c rho) q x -
      compPseudoGrad (evCharging1DCost a tau pref lam b c rho) q z‖ ≤
        (A + (n : ℝ) * R) * ‖x - z‖ := by
  by_cases hn : n = 0; · subst hn; rw [show x = z by ext i; exact Fin.elim0 i]; simp
  have hi0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hxz : ∑ j : Fin n, ‖x j - z j‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, le_rfl]
  exact lipschitz_rowwise_ev1D a tau pref lam b c rho ((abs_nonneg _).trans (hA hi0))
    ((abs_nonneg _).trans (hR (q hi0))) (norm_nonneg _) hA hR q (fun _ ↦ x) (fun _ ↦ z) hxz
    ((sum_sq_coord_sum_le fun j ↦ x j - z j).trans (mul_le_mul_of_nonneg_left hxz (sq_nonneg _)))
/-- Global Lipschitz continuity of the local-estimate pseudo-gradient on `ℝ^(n × n)`. -/
theorem lipschitz_estPseudoGrad_evCharging1DCost {A R : ℝ} (hA : ∀ i, |a i + tau| ≤ A)
    (hR : ∀ ℓ, |rho ℓ| ≤ R) (q : Fin n → Fin m) (y z : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖(WithLp.toLp 2 fun i : Fin n ↦ partialGrad (evCharging1DCost a tau pref lam b c rho) i (q i)
          (WithLp.toLp 2 fun j : Fin n ↦ y (i, j))) -
      (WithLp.toLp 2 fun i : Fin n ↦ partialGrad (evCharging1DCost a tau pref lam b c rho) i (q i)
          (WithLp.toLp 2 fun j : Fin n ↦ z (i, j)))‖ ≤ (A + (n : ℝ) * R) * ‖y - z‖ := by
  by_cases hn : n = 0; · subst hn; rw [show y = z by ext p; exact Fin.elim0 p.1]; simp
  have hi0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hyz : ‖y - z‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (y (i, j) - z (i, j)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl
  have hdiag : ∑ i : Fin n, ‖y (i, i) - z (i, i)‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]; rw [hyz]; exact Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (y (i, j) - z (i, j))) (Finset.mem_univ i)
  have hrow : ∑ i : Fin n, ‖∑ j : Fin n, (y (i, j) - z (i, j))‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ‖y - z‖ ^ 2 := (Finset.sum_le_sum fun i _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin n ↦ y (i, j) - z (i, j))).trans <| by
    rw [← Finset.mul_sum, ← hyz]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide) n) (sq_nonneg _)
  simpa using lipschitz_rowwise_ev1D a tau pref lam b c rho ((abs_nonneg _).trans (hA hi0))
    ((abs_nonneg _).trans (hR (q hi0))) (norm_nonneg _) hA hR q
    (fun i ↦ WithLp.toLp 2 fun j ↦ y (i, j)) (fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)) hdiag hrow
/-- Strong monotonicity of `pseudoGrad (evCharging1DCost a tau pref lam b c rho)` on `S`. -/
theorem stronglyMonotoneOn_pseudoGrad_evCharging1DCost (S : Set (EuclideanSpace ℝ (Fin n)))
    (hm : 0 < m) {μ_F : ℝ} (ha : ∀ i, μ_F ≤ a i + tau) (hrho : ∀ ℓ, 0 ≤ rho ℓ) :
    GameTheory.IsStronglyMonotoneOperatorOn S μ_F
      (pseudoGrad (evCharging1DCost a tau pref lam b c rho)) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  refine inner_affine_coupling_ge (rhoBar := (m : ℝ)⁻¹ * ∑ ℓ : Fin m, rho ℓ) ha
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun ℓ _ ↦ hrho ℓ))
    (x - y) _ fun i ↦ ?_
  simp only [PiLp.sub_apply, pseudoGrad_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [partialGrad_evCharging1DCost_sub]; rw [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne'), ← mul_assoc]
/-- Existence and uniqueness of the constrained Nash equilibrium for the 1D EV charging game. -/
theorem existsUnique_nashEquilibrium_evCharging1DGame {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (hm : 0 < m) {μ_F : ℝ} (hμ_F : 0 < μ_F) (ha : ∀ i, μ_F ≤ a i + tau) (hrho : ∀ ℓ, 0 ≤ rho ℓ) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      GameTheory.IsNashEquilibriumOn Ω
        (fun i y ↦ -avgCost (evCharging1DCost a tau pref lam b c rho) i y) xStar.ofLp :=
  existsUnique_nashEquilibrium hne hcomp hconv
    (fun i ℓ x _ ↦ differentiableAt_unilateralCost_evCharging1DCost a tau pref lam b c rho i ℓ x)
    (fun i ℓ x _ ↦ (strongConvexOn_unilateralCost_evCharging1DCost a tau pref lam b c rho
      (hconv i) i ℓ (by linarith [ha i, hrho ℓ] : 0 ≤ a i + tau + rho ℓ) x).convexOn
      (fun _ ↦ by positivity))
    (fun i ℓ ↦ (continuous_partialGrad_evCharging1DCost a tau pref lam b c rho i ℓ).continuousOn)
    hμ_F (stronglyMonotoneOn_pseudoGrad_evCharging1DCost a tau pref lam b c rho _ hm ha hrho)
end ScalarBridge1D

/-! ### Intended-Domain Joint Satisfiability Witness -/
section JointWitness
/-- Joint satisfiability witness on a coupled 2-player, 2-sample EV charging game on `[-2, 2]^2`
over a connected symmetric graph verifying all game, regularity, and network hypotheses. -/
theorem exists_nontrivial_joint_assumptions :
    ∃ (Ω : Fin 2 → Set ℝ) (f : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      (jointActionSet Ω).Nonempty ∧ Convex ℝ (jointActionSet Ω) ∧ IsCompact (jointActionSet Ω) ∧
      (∀ i ℓ (x : EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp x)) (x i)) ∧
      (∀ i ℓ (x : EuclideanSpace ℝ (Fin 2)),
        StrongConvexOn (Ω i) 2 (unilateralCost f i ℓ (WithLp.ofLp x))) ∧
      (∀ i ℓ (x z : EuclideanSpace ℝ (Fin 2)),
        |partialGrad f i ℓ x - partialGrad f i ℓ z| ≤ 4 * ‖x - z‖) ∧
      GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) 2 (pseudoGrad f) ∧
      (Aᵀ = A ∧ (∀ i j, 0 ≤ A i j) ∧ A.supportDigraph.toSimpleGraphInclusive.Connected) ∧
      (networkMatrix A).PosDef ∧ (∀ s : Fin 2 → Fin 2, ∀ x z : EuclideanSpace ℝ (Fin 2),
        ‖compPseudoGrad f s x - compPseudoGrad f s z‖ ≤ 4 * ‖x - z‖) ∧
      (∀ s : Fin 2 → Fin 2, ∀ y z : EuclideanSpace ℝ (Fin 2 × Fin 2), ‖(WithLp.toLp 2 fun i ↦
          partialGrad f i (s i) (WithLp.toLp 2 fun j ↦ y (i, j))) - (WithLp.toLp 2 fun i ↦
          partialGrad f i (s i) (WithLp.toLp 2 fun j ↦ z (i, j)))‖ ≤ 4 * ‖y - z‖) ∧
      (∀ s : Fin 2 → Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
        (WithLp.toLp 2 fun i : Fin 2 ↦ partialGrad f i (s i) (WithLp.toLp 2 fun j : Fin 2 ↦
          (WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ x p.2) (i, j))) = compPseudoGrad f s x) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (jointActionSet Ω) ∧ pseudoGrad f 0 = 0 ∧
      GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y)
        (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        GameTheory.IsNashEquilibriumOn Ω (fun i z ↦ -avgCost f i z) (WithLp.ofLp y) → y = 0) ∧
      partialGrad f 0 0 (WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1)) ≠
        partialGrad f 0 0 0 ∧ partialGrad f 0 0 0 ≠ partialGrad f 0 1 0 := by
  let Ω : Fin 2 → Set ℝ := fun _ ↦ Icc (-2) 2; let a : Fin 2 → ℝ := fun _ ↦ 7 / 4
  let rho : Fin 2 → ℝ := fun _ ↦ 1 / 4; let lam : Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then 1 else -1
  let f := evCharging1DCost a (1 / 4) 0 lam 0 0 rho
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hne : ∀ i, (Ω i).Nonempty := fun _ ↦ ⟨0, by norm_num [Ω]⟩
  have hconv : ∀ i, Convex ℝ (Ω i) := fun _ ↦ convex_Icc (-2) 2
  have hAs : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAp : ∀ j, ∃ s, 0 < A j s := fun j ↦ by
    fin_cases j <;> [exact ⟨1, by norm_num [A]⟩; exact ⟨0, by norm_num [A]⟩]
  have hAc : A.supportDigraph.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v <;> first | exact SimpleGraph.Reachable.refl _ |
      exact SimpleGraph.Adj.reachable
        (by simp [supportDigraph_toSimpleGraphInclusive_adj hAs, A])⟩
  have hz_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (jointActionSet Ω) :=
    mem_interior.mpr ⟨⋂ i, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo (-2) 2,
      fun _ h ↦ mem_jointActionSet_iff.mpr fun i ↦ Ioo_subset_Icc_self (mem_iInter.mp h i),
      isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i),
      mem_iInter.mpr fun _ ↦ by simp⟩
  have hpg := partialGrad_evCharging1DCost a (1 / 4) 0 lam 0 0 rho
  have hdiff := differentiableAt_unilateralCost_evCharging1DCost a (1 / 4) 0 lam 0 0 rho
  have hsc (i : Fin 2) :=
    strongConvexOn_unilateralCost_evCharging1DCost a (1 / 4) 0 lam 0 0 rho (hconv i) i
  have hz_grad : pseudoGrad f 0 = 0 := by
    ext i; rw [PiLp.zero_apply, pseudoGrad_apply, Fin.sum_univ_two]; dsimp only [f]
    rw [hpg, hpg]; fin_cases i <;> norm_num [a, lam, rho]
  have hat : ∀ i, |a i + 1 / 4| ≤ 2 ∧ (2 : ℝ) ≤ a i + 1 / 4 := fun _ ↦ by norm_num [a]
  have hrh : ∀ ℓ, |rho ℓ| ≤ 1 / 4 ∧ 0 ≤ rho ℓ := fun _ ↦ by norm_num [rho]
  have huniq := existsUnique_nashEquilibrium_evCharging1DGame a (1 / 4) 0 lam 0 0 rho hne
    (fun _ ↦ isCompact_Icc) hconv (by decide) (by norm_num : (0 : ℝ) < 2) (fun i ↦ (hat i).2)
    (fun ℓ ↦ (hrh ℓ).2)
  have hz_nash : GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y)
      (WithLp.ofLp (0 : EuclideanSpace ℝ _)) := by
    rw [isNashEquilibriumOn_neg_avgCost_iff_vi hconv (fun i ℓ _ ↦ hdiff i ℓ 0) (fun i ℓ _ ↦
      (hsc i ℓ (μ := 9 / 4) (by norm_num [a, rho]) 0).convexOn (fun _ ↦ by positivity)),
      GameTheory.isVariationalInequalitySol_iff]
    exact ⟨interior_subset hz_int, fun y _ ↦ by rw [hz_grad, inner_zero_left]⟩
  refine ⟨Ω, f, A, nonempty_jointActionSet hne, convex_jointActionSet hconv,
    isCompact_jointActionSet fun _ ↦ isCompact_Icc, fun i ℓ x ↦ hdiff i ℓ x,
    fun i ℓ x ↦ hsc i ℓ (by norm_num [a, rho]) x, fun i ℓ x z ↦
      lipschitz_partialGrad_evCharging1DCost a (1 / 4) 0 lam 0 0 rho i ℓ
        (by norm_num [a, rho]) x z,
    stronglyMonotoneOn_pseudoGrad_evCharging1DCost a (1 / 4) 0 lam 0 0 rho (jointActionSet Ω)
      (by decide) (fun i ↦ (hat i).2) (fun ℓ ↦ (hrh ℓ).2), ⟨hAs, hAn, hAc⟩,
    posDef_networkMatrix hAs hAn hAp hAc, fun q x z ↦
      (lipschitz_compPseudoGrad_evCharging1DCost (A := 2) (R := 1 / 4) a (1 / 4) 0 lam 0 0 rho
        (fun i ↦ (hat i).1) (fun ℓ ↦ (hrh ℓ).1) q x z).trans (by nlinarith [norm_nonneg (x - z)]),
    fun q y z ↦ (lipschitz_estPseudoGrad_evCharging1DCost (A := 2) (R := 1 / 4) a (1 / 4) 0 lam
      0 0 rho (fun i ↦ (hat i).1) (fun ℓ ↦ (hrh ℓ).1) q y z).trans
      (by nlinarith [norm_nonneg (y - z)]), fun _ _ ↦ rfl, hz_int, hz_grad, hz_nash,
    fun y hy ↦ huniq.unique hy hz_nash, by
      dsimp only [f]; rw [hpg, hpg]; simp only [Fin.sum_univ_two, PiLp.zero_apply]
      norm_num [a, lam, rho],
    by dsimp only [f]; rw [hpg, hpg]; norm_num [a, lam, rho]⟩
end JointWitness
end Papers.arxiv_2604_02858
