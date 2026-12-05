module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2602_24225.ORAOptimization

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# KKT Theory, Active-Layer Bounds, and Global/Local Algorithms for ORA Optimization

Smooth nonlinear programming formulation of Orthogonal Resource Allocation (ORA) on
`Optimization.NonlinearProgram`, LICQ, KKT multiplier positivity and uniqueness, active-layer
bounds, global candidate reduction and Algorithm 4, and strict local optimality via SSOSC for
Algorithm 5 (plus heuristic SLSQP initializations) from Sections IV and VII of Adeel Mahmood,
*"Weighted Unequal Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.oraNLP`, `oraNLP_isKKTPoint_iff`, `oraNLP_hasLICQ_of_pos`,
  `oraNLP_hasLICQ_of_mem_probSimplex`: canonical `NonlinearProgram` on `EuclideanSpace ℝ (Fin K)`.
* `Papers.arxiv_2602_24225.oraC`, `oraLambdaLow`, `oraLambdaUpp`, `oraMaxActiveLayers`,
  `oraKKT_lam_pos`, `IsFirstOrderOptORASplit.existsUnique_isKKTPoint`,
  `IsFirstOrderOptORASplit.oraC_bounds_and_lam_mem_Icc`,
  `IsFirstOrderOptORASplit.active_layer_bound`, `IsFirstOrderOptORASplit.oraPeakV_lt_first`.
* `Papers.arxiv_2602_24225.oraSumPlus`, `oraSumMinus`, `oraGlobalCandSet`, `oraGlobalAlgOutput`,
  `isFirstOrderOptORASplit_oraGlobalAlgOutput`: global candidate sets and global solver.
* `Papers.arxiv_2602_24225.oraLocalIndexSet`, `oraLocalCand`, `oraLocalAlgOutput`,
  `oraLocalAlgOutput_theorem`, `oraHeuristicInit`: SSOSC strict local solver and initializations.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`): Theorems 11--13
  (`\label{active_layer_theoremORA}`, lines 1357--1429), Algorithms 4--5
  (`\label{algorithmglobalmaxORA}`, lines 1490--1604),
  `\label{reasonablevis}` (line 1466), and Section VII Lemmas 10--13 (`\label{lambda_posi}`,
  lines 2163--2337).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2602_24225

open Filter Real Set Matrix Optimization
open scoped BigOperators Topology ContDiff

/-! ### 1. Canonical `Optimization.NonlinearProgram`, calculus, KKT, Hessian, and LICQ -/

section NonlinearProgramFormulation

private lemma continuous_sum_finset {ι X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by fun_prop

private lemma continuousOn_sum_finset {ι X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {t : Set X} (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_toLp {K : ℕ} :
    Continuous (fun v : Fin K → ℝ ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K))) := by
  rw [show (fun v : Fin K → ℝ ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K))) =
    fun v ↦ ∑ i : Fin K, v i • EuclideanSpace.single i (1 : ℝ) by ext v j; simp [Pi.single_apply]]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    (continuous_apply i).smul (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))

/-- Canonical smooth nonlinear program $\min \{ -T(\vec{v}) \mid \sum_i v_i - 1 = 0,\ v_j \ge 0 \}$
for first-order asymptotic ORA on `EuclideanSpace ℝ (Fin K)`. -/
def oraNLP {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin K)) (Fin 1) (Fin K) where
  obj x := -oraAsympObj R θ d (fun i ↦ x i)
  eqCon _ x := (∑ i : Fin K, x i) - 1
  ineqCon j x := x j

@[simp] theorem oraNLP_obj {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    (oraNLP R θ d).obj x = -oraAsympObj R θ d (fun i ↦ x i) := rfl
@[simp] theorem oraNLP_eqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (a : Fin 1)
    (x : EuclideanSpace ℝ (Fin K)) : (oraNLP R θ d).eqCon a x = (∑ i : Fin K, x i) - 1 := rfl
@[simp] theorem oraNLP_ineqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K)
    (x : EuclideanSpace ℝ (Fin K)) : (oraNLP R θ d).ineqCon j x = x j := rfl

theorem oraNLP_isFeasible_toLp_iff {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) :
    (oraNLP R θ d).IsFeasible (WithLp.toLp 2 v) ↔ v ∈ probSimplex K := by
  rw [(oraNLP R θ d).isFeasible_iff, mem_probSimplex_iff]
  exact ⟨fun ⟨heq, hnn⟩ ↦ ⟨hnn, sub_eq_zero.mp (heq 0)⟩,
    fun ⟨hnn, hsum⟩ ↦ ⟨fun _ ↦ sub_eq_zero.mpr hsum, hnn⟩⟩

theorem oraNLP_mem_feasibleSet_toLp_iff {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) :
    WithLp.toLp 2 v ∈ (oraNLP R θ d).feasibleSet ↔ v ∈ probSimplex K :=
  ((oraNLP R θ d).mem_feasibleSet_iff).trans (oraNLP_isFeasible_toLp_iff R θ d v)

theorem oraNLP_ofLp_mem_probSimplex {K : ℕ} {R θ : ℝ} {d : Fin K → ℝ}
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ (oraNLP R θ d).feasibleSet) :
    (fun i ↦ x i) ∈ probSimplex K :=
  (oraNLP_mem_feasibleSet_toLp_iff R θ d (fun i ↦ x i)).mp hx

theorem oraNLP_feasibleSet_eq_image {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    (oraNLP R θ d).feasibleSet = (fun v : Fin K → ℝ ↦ WithLp.toLp 2 v) '' probSimplex K := by
  ext x; refine ⟨fun hx ↦ ⟨fun i ↦ x i, oraNLP_ofLp_mem_probSimplex hx, rfl⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩; exact (oraNLP_mem_feasibleSet_toLp_iff R θ d v).mpr hv

theorem contDiff_oraNLP_obj {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (d : Fin K → ℝ) :
    ContDiff ℝ 2 (oraNLP R θ d).obj := by
  change ContDiff ℝ 2
    (fun x : EuclideanSpace ℝ (Fin K) ↦ -∑ i : Fin K, oraLayerGain R θ (x i) * d i)
  exact (ContDiff.sum fun i _ ↦
    ((contDiff_oraLayerGain hR hθ).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
      contDiff_const).neg

theorem contDiff_oraNLP_eqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (a : Fin 1) :
    ContDiff ℝ 2 ((oraNLP R θ d).eqCon a) :=
  (ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const

theorem contDiff_oraNLP_ineqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) :
    ContDiff ℝ 2 ((oraNLP R θ d).ineqCon j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem hasFDerivAt_oraNLP_obj {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (oraNLP R θ d).obj
      (∑ i : Fin K, (-oraLayerGainDeriv R θ (x i) * d i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hterm : ∀ i : Fin K, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin K) ↦ -(oraLayerGain R θ (y i) * d i))
      ((-oraLayerGainDeriv R θ (x i) * d i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    let pr := EuclideanSpace.proj (𝕜 := ℝ) i
    have h0 : HasDerivAt (oraLayerGain R θ) (oraLayerGainDeriv R θ (x i)) (pr x) :=
      hasDerivAt_oraLayerGain hR hθ (x i)
    have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ oraLayerGain R θ (y i))
        (oraLayerGainDeriv R θ (x i) • pr) x :=
      HasDerivAt.comp_hasFDerivAt x h0 pr.hasFDerivAt
    exact ((HasFDerivAt.mul_const hc (d i)).neg).congr_fderiv (by ext u; simp [pr]; ring)
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      simp only [oraNLP_obj, oraAsympObj_def, Finset.sum_neg_distrib])

theorem fderiv_oraNLP_obj {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ (oraNLP R θ d).obj x =
      ∑ i : Fin K, (-oraLayerGainDeriv R θ (x i) * d i) • EuclideanSpace.proj (𝕜 := ℝ) i :=
  (hasFDerivAt_oraNLP_obj hR hθ d x).fderiv

theorem fderiv_oraNLP_eqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (a : Fin 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ ((oraNLP R θ d).eqCon a) x = ∑ i : Fin K, EuclideanSpace.proj (𝕜 := ℝ) i :=
  ((HasFDerivAt.fun_sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).sub_const 1).fderiv

theorem fderiv_oraNLP_ineqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K)
    (x : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ ((oraNLP R θ d).ineqCon j) x = EuclideanSpace.proj (𝕜 := ℝ) j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv

/-- Coordinate characterization of KKT points of `oraNLP` with equality multiplier
`fun _ ↦ -lam`. -/
theorem oraNLP_isKKTPoint_iff {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (d v : Fin K → ℝ)
    (lam : ℝ) (μ : Fin K → ℝ) :
    (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -lam) μ ↔
      v ∈ probSimplex K ∧ (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * v i = 0) ∧
        ∀ i, -oraLayerGainDeriv R θ (v i) * d i + lam - μ i = 0 := by
  rw [(oraNLP R θ d).isKKTPoint_iff, oraNLP_isFeasible_toLp_iff,
    fderiv_oraNLP_obj hR hθ d (WithLp.toLp 2 v)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hstat i
    have hi := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin K)) ↦
      L (EuclideanSpace.single i (1 : ℝ))) hstat
    simp [fderiv_oraNLP_eqCon, fderiv_oraNLP_ineqCon] at hi
    linarith
  · intro hcoord; ext w
    simp only [fderiv_oraNLP_eqCon, fderiv_oraNLP_ineqCon, FunLike.coe_sub,
      Pi.sub_apply, FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_one, PiLp.proj_apply]
    calc (∑ i : Fin K, (-oraLayerGainDeriv R θ (v i) * d i) * w i) -
          (-lam * ∑ i : Fin K, w i) - ∑ i : Fin K, μ i * w i
        = ∑ i : Fin K, (-oraLayerGainDeriv R θ (v i) * d i + lam - μ i) * w i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hcoord i, zero_mul]

/-- Explicit diagonal evaluation of `lagrangianSecondDeriv` for `oraNLP`. -/
theorem oraNLP_lagrangianSecondDeriv_apply {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (d : Fin K → ℝ) (x p q : EuclideanSpace ℝ (Fin K)) (μEq : Fin 1 → ℝ) (μ : Fin K → ℝ) :
    (oraNLP R θ d).lagrangianSecondDeriv x μEq μ p q =
      ∑ i : Fin K, (-oraLayerGainSecondDeriv R θ (x i) * d i) * p i * q i := by
  let pr := fun i : Fin K ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hLd : (fun y : EuclideanSpace ℝ (Fin K) ↦
      fderiv ℝ (fun z ↦ (oraNLP R θ d).lagrangian z μEq μ) y) =
      fun y ↦ (∑ i : Fin K, (-oraLayerGainDeriv R θ (y i) * d i) • pr i) -
        (∑ a : Fin 1, μEq a • ∑ i : Fin K, pr i) - (∑ j : Fin K, μ j • pr j) := by
    ext y w
    rw [(oraNLP R θ d).fderiv_lagrangian μEq μ
      ((contDiff_oraNLP_obj hR hθ d).differentiable (by norm_num) y)
      (fun a ↦ (contDiff_oraNLP_eqCon R θ d a).differentiable (by norm_num) y)
      (fun j ↦ (contDiff_oraNLP_ineqCon R θ d j).differentiable (by norm_num) y),
      fderiv_oraNLP_obj hR hθ d y]
    simp [fderiv_oraNLP_eqCon, fderiv_oraNLP_ineqCon, pr]
  have hsum_d : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin K) ↦
        ∑ i : Fin K, (-oraLayerGainDeriv R θ (y i) * d i) • pr i)
      (∑ i : Fin K, ((-oraLayerGainSecondDeriv R θ (x i) * d i) • pr i).smulRight (pr i)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
      have h0 : HasDerivAt (oraLayerGainDeriv R θ) (oraLayerGainSecondDeriv R θ (x i)) (pr i x) :=
        hasDerivAt_oraLayerGainDeriv hR hθ (x i)
      have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ oraLayerGainDeriv R θ (y i))
          (oraLayerGainSecondDeriv R θ (x i) • pr i) x :=
        HasDerivAt.comp_hasFDerivAt x h0 (pr i).hasFDerivAt
      have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ -oraLayerGainDeriv R θ (y i) * d i)
          ((-oraLayerGainSecondDeriv R θ (x i) * d i) • pr i) x :=
        (HasFDerivAt.mul_const hc.neg (d i)).congr_fderiv (by ext u; simp [pr]; ring)
      exact HasFDerivAt.smul_const hsc (pr i)
  have hL2 : (oraNLP R θ d).lagrangianSecondDeriv x μEq μ =
      ∑ i : Fin K, ((-oraLayerGainSecondDeriv R θ (x i) * d i) • pr i).smulRight (pr i) := by
    rw [(oraNLP R θ d).lagrangianSecondDeriv_def, hLd]
    simpa using ((hsum_d.sub_const _).sub_const _).fderiv
  rw [hL2]; simp [pr, mul_assoc]

/-- Diagonal entries of `lagrangianHessianMatrix` for `oraNLP`. -/
theorem oraNLP_lagrangianHessianMatrix_apply {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (d : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K)) (μEq : Fin 1 → ℝ) (μ : Fin K → ℝ)
    (j k : Fin K) :
    (oraNLP R θ d).lagrangianHessianMatrix x μEq μ j k =
      if j = k then -oraLayerGainSecondDeriv R θ (x j) * d j else 0 := by
  rw [(oraNLP R θ d).lagrangianHessianMatrix_apply,
    oraNLP_lagrangianSecondDeriv_apply hR hθ d x _ _ μEq μ]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Ne.symm hjk]
    · simp [hij]

/-- Quadratic-form formula $p^\top \nabla_{vv}^2 \mathcal{L}(x, \mu_{\mathrm{eq}}, \mu) p =
\sum_i (-t''(x_i) d_i) p_i^2$. -/
theorem oraNLP_dotProduct_lagrangianHessianMatrix_mulVec {K : ℕ} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) (d : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K)) (μEq : Fin 1 → ℝ)
    (μ p : Fin K → ℝ) :
    p ⬝ᵥ ((oraNLP R θ d).lagrangianHessianMatrix x μEq μ *ᵥ p) =
      ∑ i : Fin K, (-oraLayerGainSecondDeriv R θ (x i) * d i) * p i ^ 2 := by
  have h := (oraNLP R θ d).lagrangianSecondDeriv_eq_dotProduct_mulVec x
    (WithLp.toLp 2 p) (WithLp.toLp 2 p) μEq μ
  rw [oraNLP_lagrangianSecondDeriv_apply hR hθ d] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (-oraLayerGainSecondDeriv R θ (x i) * d i) * p i * p i = _; ring

/-- Coordinate characterization of `(oraNLP R θ d).activeKernel`. -/
theorem oraNLP_mem_activeKernel_toLp_iff {K : ℕ} (R θ : ℝ) (d v p : Fin K → ℝ) :
    WithLp.toLp 2 p ∈ (oraNLP R θ d).activeKernel (WithLp.toLp 2 v) ↔
      (∑ i : Fin K, p i = 0) ∧ ∀ j : Fin K, v j = 0 → p j = 0 := by
  rw [(oraNLP R θ d).mem_activeKernel_iff]
  simp [fderiv_oraNLP_eqCon, fderiv_oraNLP_ineqCon, (oraNLP R θ d).mem_activeSet_iff]

/-- LICQ holds for `oraNLP` at any point $v$ with a nonzero coordinate $v_{i_0} \ne 0$. -/
theorem oraNLP_hasLICQ_of_ne_zero {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {v : Fin K → ℝ} {i₀ : Fin K}
    (hi₀ : v i₀ ≠ 0) : (oraNLP R θ d).HasLICQ (WithLp.toLp 2 v) := by
  rw [(oraNLP R θ d).hasLICQ_iff_forall_sum_eq_zero]
  intro μEq lam hzero hsum
  have hcoord : ∀ j : Fin K, μEq 0 + lam j = 0 := fun j ↦ by
    have hj := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin K)) ↦
      L (EuclideanSpace.single j (1 : ℝ))) hsum
    simpa [fderiv_oraNLP_eqCon, fderiv_oraNLP_ineqCon] using hj
  have hlam0 : lam i₀ = 0 := hzero i₀ (by simpa [(oraNLP R θ d).mem_activeSet_iff] using hi₀)
  have hμ0 : μEq 0 = 0 := by linarith [hcoord i₀]
  exact ⟨funext fun a ↦ by rw [Subsingleton.elim a 0, Pi.zero_apply, hμ0],
    funext fun j ↦ by simp only [Pi.zero_apply]; linarith [hcoord j]⟩

theorem oraNLP_hasLICQ_of_pos {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {v : Fin K → ℝ} {i₀ : Fin K}
    (hi₀ : 0 < v i₀) : (oraNLP R θ d).HasLICQ (WithLp.toLp 2 v) :=
  oraNLP_hasLICQ_of_ne_zero R θ d hi₀.ne'

/-- LICQ holds at every point of $\Delta^{K-1}$. -/
theorem oraNLP_hasLICQ_of_mem_probSimplex {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ)
    {v : Fin K → ℝ} (hv : v ∈ probSimplex K) : (oraNLP R θ d).HasLICQ (WithLp.toLp 2 v) := by
  obtain ⟨_, hsum⟩ := mem_probSimplex_iff.mp hv
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ i, v i ≠ 0)
  exact oraNLP_hasLICQ_of_ne_zero R θ d hi₀

end NonlinearProgramFormulation

/-! ### 2. Multiplier bounds, active-layer bound, and peak lower bound -/

section MultiplierAndActiveLayerTheory

/-- Scaled multiplier $\mathscr{C}_i(\lambda) = \lambda (2^R - 1) / (\theta d_i R \ln 2)$. -/
def oraC {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) (lam : ℝ) : ℝ :=
  (lam * ((2 : ℝ) ^ R - 1)) / (θ * d i * R * Real.log 2)
theorem oraC_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) (lam : ℝ) :
    oraC R θ d i lam = (lam * ((2 : ℝ) ^ R - 1)) / (θ * d i * R * Real.log 2) := rfl

/-- Lower multiplier bound $\lambda_{\mathrm{low}}$ ($0$ when $K = 0$). -/
def oraLambdaLow {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : ℝ :=
  if hK : 0 < K then
    ((2 : ℝ) ^ R * Real.exp (-θ) * θ * d ⟨0, hK⟩ * R * Real.log 2) / ((2 : ℝ) ^ R - 1)
  else 0
theorem oraLambdaLow_of_pos {K : ℕ} (hK : 0 < K) (R θ : ℝ) (d : Fin K → ℝ) :
    oraLambdaLow R θ d =
      ((2 : ℝ) ^ R * Real.exp (-θ) * θ * d ⟨0, hK⟩ * R * Real.log 2) / ((2 : ℝ) ^ R - 1) := by
  rw [oraLambdaLow, dite_eq_left_of_eq_true (eq_true hK)]

/-- Layer-$j$ upper multiplier bound $\lambda_{\mathrm{upp}}(j)$. -/
def oraLambdaUpp {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) : ℝ :=
  (oraMaxU R θ * θ * d j * R * Real.log 2) / ((2 : ℝ) ^ R - 1)
theorem oraLambdaUpp_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) :
    oraLambdaUpp R θ d j = (oraMaxU R θ * θ * d j * R * Real.log 2) / ((2 : ℝ) ^ R - 1) := rfl

/-- Upper bound $\ell_{\mathrm{ORA}} \in \{1, \dots, K\}$ on active layers ($0$ when $K = 0$). -/
def oraMaxActiveLayers {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin K ↦
    ((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) * d ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ≤ d i).sup
    fun i ↦ i.1 + 1
theorem oraMaxActiveLayers_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    oraMaxActiveLayers R θ d = (Finset.univ.filter fun i : Fin K ↦
      ((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) * d ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ≤ d i).sup
      fun i ↦ i.1 + 1 := rfl

theorem oraLambdaLow_pos {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) : 0 < oraLambdaLow R θ d := by
  rw [oraLambdaLow_of_pos hK]
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : 0 < d ⟨0, hK⟩ := hd.pos ⟨0, hK⟩
  positivity

theorem oraC_first_oraLambdaLow {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    oraC R θ d ⟨0, hK⟩ (oraLambdaLow R θ d) = (2 : ℝ) ^ R * Real.exp (-θ) := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hd0 : d ⟨0, hK⟩ ≠ 0 := (hd.pos ⟨0, hK⟩).ne'
  rw [oraC_def, oraLambdaLow_of_pos hK]; field_simp [hden, hlog, hR.ne', hθ.ne', hd0]

theorem oraC_oraLambdaUpp {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (j : Fin K) :
    oraC R θ d j (oraLambdaUpp R θ d j) = oraMaxU R θ := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdj : d j ≠ 0 := (hd.pos j).ne'
  rw [oraC_def, oraLambdaUpp_def]; field_simp [hden, hlog, hR.ne', hθ.ne', hdj]

theorem oraLambdaLow_le_iff {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (lam : ℝ) :
    oraLambdaLow R θ d ≤ lam ↔ (2 : ℝ) ^ R * Real.exp (-θ) ≤ oraC R θ d ⟨0, hK⟩ lam := by
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hc : 0 < θ * d ⟨0, hK⟩ * R * Real.log 2 :=
    mul_pos (mul_pos (mul_pos hθ (hd.pos ⟨0, hK⟩)) hR) (Real.log_pos (by norm_num))
  rw [oraLambdaLow_of_pos hK, oraC_def, div_le_iff₀ hden, le_div_iff₀ hc]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem le_oraLambdaUpp_iff {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (j : Fin K) (lam : ℝ) :
    lam ≤ oraLambdaUpp R θ d j ↔ oraC R θ d j lam ≤ oraMaxU R θ := by
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hc : 0 < θ * d j * R * Real.log 2 :=
    mul_pos (mul_pos (mul_pos hθ (hd.pos j)) hR) (Real.log_pos (by norm_num))
  rw [oraLambdaUpp_def, oraC_def, le_div_iff₀ hden, div_le_iff₀ hc]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem oraC_strictMono_index {K : ℕ} {R θ lam : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hlam : 0 < lam)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {i j : Fin K} (hij : i < j) :
    oraC R θ d i lam < oraC R θ d j lam := by
  have hnum : 0 < lam * ((2 : ℝ) ^ R - 1) :=
    mul_pos hlam (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR))
  have hlog : 0 < R * Real.log 2 := mul_pos hR (Real.log_pos (by norm_num))
  have hden_j : 0 < θ * d j * R * Real.log 2 := by
    simpa [mul_assoc] using mul_pos (mul_pos hθ (hd.pos j)) hlog
  have hlt : θ * d j * R * Real.log 2 < θ * d i * R * Real.log 2 := by
    simpa [mul_assoc] using
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hd.strictAnti hij) hθ) hlog
  rw [oraC_def, oraC_def]; exact div_lt_div_of_pos_left hnum hden_j hlt

theorem oraC_strictMono_lam {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (i : Fin K) : StrictMono (oraC R θ d i) := by
  intro a b hab; rw [oraC_def, oraC_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right hab (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)))
    (mul_pos (mul_pos (mul_pos hθ (hd.pos i)) hR) (Real.log_pos (by norm_num)))

theorem le_oraMaxActiveLayers_iff {K : ℕ} {R θ : ℝ} {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (j : Fin K) :
    j.1 + 1 ≤ oraMaxActiveLayers R θ d ↔
      ((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) * d ⟨0, Nat.zero_lt_of_lt j.isLt⟩ ≤ d j := by
  let p : Fin K → Prop := fun i ↦
    ((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) * d ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ≤ d i
  change j.1 + 1 ≤ (Finset.univ.filter p).sup (fun i : Fin K ↦ i.1 + 1) ↔ p j
  refine ⟨fun hle ↦ ?_, fun hj ↦ Finset.le_sup (f := fun i : Fin K ↦ i.1 + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  by_contra hnot
  have hnot' : d j < ((2 : ℝ) ^ R * Real.exp (-θ) / oraMaxU R θ) *
      d ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := lt_of_not_ge hnot
  have hsup : (Finset.univ.filter p).sup (fun i : Fin K ↦ i.1 + 1) ≤ j.1 :=
    Finset.sup_le fun i hi ↦ by
      have hip : p i := (Finset.mem_filter.mp hi).2
      have hij : i.1 < j.1 := Fin.lt_def.mp <| by
        by_contra hge
        exact absurd (hd.strictAnti.antitone (not_lt.mp hge)) (not_le.mpr (hnot'.trans_le hip))
      omega
  omega

theorem oraMaxActiveLayers_pos {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    1 ≤ oraMaxActiveLayers R θ d ∧ oraMaxActiveLayers R θ d ≤ K := by
  have h0 : (⟨0, hK⟩ : Fin K).1 + 1 ≤ oraMaxActiveLayers R θ d := by
    rw [le_oraMaxActiveLayers_iff hd]
    have hle1 := (div_le_one (oraMaxU_pos hR hθ)).mpr (two_rpow_mul_exp_neg_le_oraMaxU hR hθ)
    nlinarith [hd.pos ⟨0, hK⟩]
  exact ⟨h0, Finset.sup_le fun i _ ↦ i.isLt⟩

theorem oraLambdaLow_le_oraLambdaUpp_iff {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) (j : Fin K) :
    oraLambdaLow R θ d ≤ oraLambdaUpp R θ d j ↔ j.1 + 1 ≤ oraMaxActiveLayers R θ d := by
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hc : 0 < θ * R * Real.log 2 := mul_pos (mul_pos hθ hR) (Real.log_pos (by norm_num))
  have hm : 0 < oraMaxU R θ := oraMaxU_pos hR hθ
  rw [le_oraMaxActiveLayers_iff hd, oraLambdaLow_of_pos hK, oraLambdaUpp_def,
    div_le_div_iff_of_pos_right hden, div_mul_eq_mul_div, div_le_iff₀ hm]
  rw [show (2 : ℝ) ^ R * Real.exp (-θ) * θ * d ⟨0, hK⟩ * R * Real.log 2 =
      ((2 : ℝ) ^ R * Real.exp (-θ) * d ⟨0, hK⟩) * (θ * R * Real.log 2) by ring,
    show oraMaxU R θ * θ * d j * R * Real.log 2 =
      (d j * oraMaxU R θ) * (θ * R * Real.log 2) by ring]
  exact mul_le_mul_iff_left₀ hc

theorem oraMaxActiveLayers_eq_one_of_ge {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : oraCriticalTheta R ≤ θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    oraMaxActiveLayers R θ d = 1 := by
  refine le_antisymm ?_ (oraMaxActiveLayers_pos hK hR hθ hd).1
  rw [oraMaxActiveLayers_def]; refine Finset.sup_le fun i hi ↦ ?_
  have hip := (Finset.mem_filter.mp hi).2
  rw [oraMaxU_eq_of_ge_oraCriticalTheta hR hθ hθc,
    div_self (mul_pos (Real.rpow_pos_of_pos two_pos R) (Real.exp_pos _)).ne', one_mul] at hip
  by_contra hgt
  have h0i : (⟨0, hK⟩ : Fin K) < i := Fin.lt_def.mpr (by simp; omega)
  linarith [hd.strictAnti h0i]

theorem oraC_mem_Icc {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i ≤ ℓ)
    {lam : ℝ} (hlam : lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :
    oraC R θ d i lam ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ) := by
  have hpos : 0 < lam := lt_of_lt_of_le (oraLambdaLow_pos hK hR hθ hd) hlam.1
  have hlow := (oraLambdaLow_le_iff hK hR hθ hd lam).mp hlam.1
  have hupp := (le_oraLambdaUpp_iff hR hθ hd ℓ lam).mp hlam.2
  have h0i : oraC R θ d ⟨0, hK⟩ lam ≤ oraC R θ d i lam := by
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le i.1) : (⟨0, hK⟩ : Fin K) ≤ i) with rfl | hlt
    · exact le_rfl
    · exact (oraC_strictMono_index hR hθ hpos hd hlt).le
  have hiℓ : oraC R θ d i lam ≤ oraC R θ d ℓ lam := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · exact (oraC_strictMono_index hR hθ hpos hd hlt).le
  exact ⟨hlow.trans h0i, hiℓ.trans hupp⟩

private lemma oraAuxU_eq_oraC_of_kkt {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d v : Fin K → ℝ} (hd : IsImportanceVec d) {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -lam) μ)
    {i : Fin K} (hvi : 0 < v i) : oraAuxU R θ (v i) = oraC R θ d i lam := by
  obtain ⟨_, _, hcs, hstat⟩ := (oraNLP_isKKTPoint_iff hR hθ d v lam μ).mp hkkt
  have hμ0 : μ i = 0 := (mul_eq_zero.mp (hcs i)).resolve_right hvi.ne'
  have hs := hstat i; rw [hμ0, sub_zero, oraLayerGainDeriv_eq_mul_oraAuxU] at hs
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdi : d i ≠ 0 := (hd.pos i).ne'
  rw [oraC_def]; field_simp [hden, hlog, hR.ne', hθ.ne', hdi] at hs ⊢; linarith

private lemma eq_single_zero_of_cutoff_eq_zero {K : ℕ} (hK : 0 < K) {v : Fin K → ℝ}
    (hv : v ∈ probSimplex K) (hant : Antitone v) (hcut : oraActiveCutoff hK v = ⟨0, hK⟩) :
    v = Pi.single ⟨0, hK⟩ 1 := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hv
  have hv0 : 0 < v ⟨0, hK⟩ := by
    by_contra hle; push Not at hle
    have hall : ∀ j : Fin K, v j = 0 := fun j ↦
      le_antisymm ((hant (Fin.le_def.mpr (Nat.zero_le j.1))).trans hle) (hnn j)
    linarith [show ∑ j : Fin K, v j = 0 from Finset.sum_eq_zero fun j _ ↦ hall j]
  have hzero : ∀ j : Fin K, j ≠ ⟨0, hK⟩ → v j = 0 := fun j hj ↦ by
    by_contra hne
    have hjle := (pos_iff_le_oraActiveCutoff hant hv0 j).mp (lt_of_le_of_ne (hnn j) (Ne.symm hne))
    exact hj (le_antisymm (hjle.trans_eq hcut) (Fin.le_def.mpr (Nat.zero_le j.1)))
  have h1 : v ⟨0, hK⟩ = 1 := by
    rw [← hsum]; symm
    exact Finset.sum_eq_single (⟨0, hK⟩ : Fin K) (fun j _ hj ↦ hzero j hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  ext j; by_cases hj : j = ⟨0, hK⟩
  · subst hj; simp [h1]
  · simp [Pi.single_eq_of_ne hj, hzero j hj]

/-- Strictly positive KKT equality multiplier $\lambda > 0$ at every KKT point of `oraNLP`. -/
theorem oraKKT_lam_pos {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d v : Fin K → ℝ} (hd : IsImportanceVec d) {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -lam) μ) : 0 < lam := by
  obtain ⟨hv, _, hcs, hstat⟩ := (oraNLP_isKKTPoint_iff hR hθ d v lam μ).mp hkkt
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hv
  obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ i, v i ≠ 0)
  have hvi : 0 < v i := lt_of_le_of_ne (hnn i) (Ne.symm hne)
  have hμ0 : μ i = 0 := (mul_eq_zero.mp (hcs i)).resolve_right hvi.ne'
  linarith [hstat i, hμ0, mul_pos (oraLayerGainDeriv_pos hR hθ hvi) (hd.pos i)]

/-- Existence and uniqueness of KKT multipliers $(\lambda, \vec{\mu})$ at every first-order
optimal ORA resource split. -/
theorem IsFirstOrderOptORASplit.existsUnique_isKKTPoint {K : ℕ} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d v : Fin K → ℝ} (hv : IsFirstOrderOptORASplit R θ d v) :
    ∃! p : ℝ × (Fin K → ℝ),
      (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -p.1) p.2 := by
  have hfeas : (oraNLP R θ d).IsFeasible (WithLp.toLp 2 v) :=
    (oraNLP_isFeasible_toLp_iff R θ d v).mpr hv.mem_probSimplex
  have hmin : IsMinOn (oraNLP R θ d).obj (oraNLP R θ d).feasibleSet (WithLp.toLp 2 v) :=
    fun y hy ↦ neg_le_neg (hv.isMaxOn (oraNLP_ofLp_mem_probSimplex hy))
  have hlicq := oraNLP_hasLICQ_of_mem_probSimplex R θ d hv.mem_probSimplex
  obtain ⟨⟨μEq, μ⟩, hkkt, hunique⟩ :=
    (oraNLP R θ d).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hfeas
      hmin.isLocalMinOn ((contDiff_oraNLP_obj hR hθ d).contDiffAt.differentiableAt (by norm_num))
      (fun a ↦ (contDiff_oraNLP_eqCon R θ d a).contDiffAt.of_le one_le_two)
      (fun j ↦ (contDiff_oraNLP_ineqCon R θ d j).contDiffAt.of_le one_le_two) hlicq
  have hμEq : (fun _ : Fin 1 ↦ -(-μEq 0)) = μEq := funext fun a ↦ by
    rw [Subsingleton.elim a 0, neg_neg]
  refine ⟨(-μEq 0, μ), by dsimp only; rwa [hμEq], fun ⟨lam', μ'⟩ hk' ↦ ?_⟩
  have heq := hunique (fun _ ↦ -lam', μ') hk'
  have h1 : -lam' = μEq 0 := congr_fun (congr_arg Prod.fst heq) 0
  exact Prod.ext_iff.mpr ⟨by linarith, (Prod.mk.inj heq).2⟩

/-- Multiplier bounds for optimal ORA splits:
$2^R e^{-\theta} \le \mathscr{C}_1(\lambda) < \dots < \mathscr{C}_\ell(\lambda) \le
M_{\mathrm{int}}^*$ and $\lambda \in [\lambda_{\mathrm{low}}, \lambda_{\mathrm{upp}}(\ell)]$. -/
theorem IsFirstOrderOptORASplit.oraC_bounds_and_lam_mem_Icc {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d v : Fin K → ℝ}
    (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v) {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -lam) μ) :
    let ℓ := oraActiveCutoff hK v
    (2 : ℝ) ^ R * Real.exp (-θ) ≤ oraC R θ d ⟨0, hK⟩ lam ∧
      (∀ i j : Fin K, i < j → j ≤ ℓ → oraC R θ d i lam < oraC R θ d j lam) ∧
      oraC R θ d ℓ lam ≤ oraMaxU R θ ∧
      lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) := by
  intro ℓ
  obtain ⟨hnn, _⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hant := hv.antitone hR hθ hd
  have hv0 := hv.first_pos hK hR hθ hd
  have hpos_lam := oraKKT_lam_pos hR hθ hd hkkt
  have hCℓ_le : oraC R θ d ℓ lam ≤ oraMaxU R θ := by
    rw [← oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt (pos_oraActiveCutoff_of_first_pos hv0)]
    exact oraAuxU_le_oraMaxU hR hθ ⟨hnn ℓ, le_one_of_mem_probSimplex hv.mem_probSimplex ℓ⟩
  have hC0_ge : (2 : ℝ) ^ R * Real.exp (-θ) ≤ oraC R θ d ⟨0, hK⟩ lam := by
    by_contra hlt; push Not at hlt
    have hU0 := oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hv0
    have hv0_lt_peak : v ⟨0, hK⟩ < oraPeakV R θ := by
      by_contra hge; push Not at hge
      have hge1 := (strictAntiOn_oraAuxU_oraPeakV_Icc hR hθ).antitoneOn
        ⟨hge, le_one_of_mem_probSimplex hv.mem_probSimplex _⟩ ⟨oraPeakV_le_one R θ, le_rfl⟩
        (le_one_of_mem_probSimplex hv.mem_probSimplex _)
      rw [oraAuxU_one hR θ, hU0] at hge1; linarith
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le ℓ.1) : (⟨0, hK⟩ : Fin K) ≤ ℓ) with heq | h0ℓ
    · have hv_eq := eq_single_zero_of_cutoff_eq_zero hK hv.mem_probSimplex hant heq.symm
      have hv01 : v ⟨0, hK⟩ = 1 := by rw [hv_eq]; simp
      linarith [oraPeakV_le_one R θ]
    · have hvℓ_pos := pos_oraActiveCutoff_of_first_pos hv0
      have hvℓ_lt : v ℓ < v ⟨0, hK⟩ := hv.strictAntiOn_oraActiveCutoff hK hR hθ hd
        (Fin.le_def.mpr (Nat.zero_le _)) (le_rfl : ℓ ≤ oraActiveCutoff hK v) h0ℓ
      have hU_lt := strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ
        ⟨hnn ℓ, (hvℓ_lt.trans hv0_lt_peak).le⟩ ⟨hnn _, hv0_lt_peak.le⟩ hvℓ_lt
      rw [oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hvℓ_pos, hU0] at hU_lt
      linarith [oraC_strictMono_index hR hθ hpos_lam hd h0ℓ]
  exact ⟨hC0_ge, fun i j hij _ ↦ oraC_strictMono_index hR hθ hpos_lam hd hij, hCℓ_le,
    ⟨(oraLambdaLow_le_iff hK hR hθ hd lam).mpr hC0_ge,
      (le_oraLambdaUpp_iff hR hθ hd ℓ lam).mpr hCℓ_le⟩⟩

/-- Degenerate-regime collapse: when $\theta \ge \theta_c$, the unique first-order optimal ORA
split is $(1, 0, \dots, 0)$ with $\ell = 1$. -/
theorem IsFirstOrderOptORASplit.eq_single_of_oraCriticalTheta_le {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθc : oraCriticalTheta R ≤ θ) {d v : Fin K → ℝ}
    (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v) :
    oraActiveCutoff hK v = ⟨0, hK⟩ ∧ oraMaxActiveLayers R θ d = 1 ∧ v = Pi.single ⟨0, hK⟩ 1 := by
  obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hv.existsUnique_isKKTPoint hR hθ
  have hpos_lam := oraKKT_lam_pos hR hθ hd hkkt
  obtain ⟨hnn, _⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hant := hv.antitone hR hθ hd
  have hv0 := hv.first_pos hK hR hθ hd
  set ℓ := oraActiveCutoff hK v
  have hℓ0 : ℓ = ⟨0, hK⟩ := by
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le ℓ.1) : (⟨0, hK⟩ : Fin K) ≤ ℓ) with heq | hlt
    · exact heq.symm
    · have hvℓ_pos := pos_oraActiveCutoff_of_first_pos hv0
      have hvℓ_lt : v ℓ < v ⟨0, hK⟩ := hv.strictAntiOn_oraActiveCutoff hK hR hθ hd
        (Fin.le_def.mpr (Nat.zero_le _)) (le_rfl : ℓ ≤ oraActiveCutoff hK v) hlt
      have hU_lt := strictMonoOn_oraAuxU_Icc_of_ge_oraCriticalTheta hR hθ hθc
        ⟨hnn ℓ, le_one_of_mem_probSimplex hv.mem_probSimplex ℓ⟩
        ⟨hnn _, le_one_of_mem_probSimplex hv.mem_probSimplex _⟩ hvℓ_lt
      rw [oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hvℓ_pos,
        oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hv0] at hU_lt
      linarith [oraC_strictMono_index hR hθ hpos_lam hd hlt]
  exact ⟨hℓ0, oraMaxActiveLayers_eq_one_of_ge hK hR hθ hθc hd,
    eq_single_zero_of_cutoff_eq_zero hK hv.mem_probSimplex hant hℓ0⟩

/-- Active-layer upper bound for first-order optimal ORA splits. -/
theorem IsFirstOrderOptORASplit.active_layer_bound {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d v : Fin K → ℝ} (hd : IsImportanceVec d)
    (hv : IsFirstOrderOptORASplit R θ d v) :
    let ℓ := oraActiveCutoff hK v
    (∀ i : Fin K, 0 < v i ↔ i ≤ ℓ) ∧ (∀ i : Fin K, ℓ < i → v i = 0) ∧
      ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d := by
  intro ℓ
  obtain ⟨hnn, _⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hiff := pos_iff_le_oraActiveCutoff (hv.antitone hR hθ hd) (hv.first_pos hK hR hθ hd)
  have hzero : ∀ i : Fin K, ℓ < i → v i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp (mt (hiff i).mp (not_le_of_gt hi))) (hnn i)
  refine ⟨hiff, hzero, ?_⟩
  rcases lt_or_ge θ (oraCriticalTheta R) with hθc | hθc
  · obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hv.existsUnique_isKKTPoint hR hθ
    obtain ⟨_, _, _, hlam⟩ := hv.oraC_bounds_and_lam_mem_Icc hK hR hθ hd hkkt
    exact (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mp (hlam.1.trans hlam.2)
  · obtain ⟨hℓ0, hmax1, _⟩ := hv.eq_single_of_oraCriticalTheta_le hK hR hθ hθc hd
    simp [ℓ, hℓ0, hmax1]

/-- In the unimodal regime $0 < \theta < \theta_c$, every optimal split satisfies
$v_1^\star > v_{\mathrm{int}}^*$. -/
theorem IsFirstOrderOptORASplit.oraPeakV_lt_first {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθc : θ < oraCriticalTheta R) {d v : Fin K → ℝ}
    (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v) :
    oraPeakV R θ < v ⟨0, hK⟩ := by
  obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hv.existsUnique_isKKTPoint hR hθ
  obtain ⟨_, hstrictC, _, _⟩ := hv.oraC_bounds_and_lam_mem_Icc hK hR hθ hd hkkt
  obtain ⟨hnn, _⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hant := hv.antitone hR hθ hd
  have hv0 := hv.first_pos hK hR hθ hd
  set ℓ := oraActiveCutoff hK v
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le ℓ.1) : (⟨0, hK⟩ : Fin K) ≤ ℓ) with heq | h0ℓ
  · have hv_eq := eq_single_zero_of_cutoff_eq_zero hK hv.mem_probSimplex hant heq.symm
    have hv01 : v ⟨0, hK⟩ = 1 := by rw [hv_eq]; simp
    linarith [(oraPeakV_mem_Ioo hR hθ hθc).2]
  · have hvℓ_pos := pos_oraActiveCutoff_of_first_pos hv0
    have hvℓ_lt : v ℓ < v ⟨0, hK⟩ := hv.strictAntiOn_oraActiveCutoff hK hR hθ hd
      (Fin.le_def.mpr (Nat.zero_le _)) (le_rfl : ℓ ≤ oraActiveCutoff hK v) h0ℓ
    have hU_lt := strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ
      ⟨hnn ℓ, (hvℓ_lt.trans_le hle).le⟩ ⟨hnn _, hle⟩ hvℓ_lt
    rw [oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hvℓ_pos,
      oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hv0] at hU_lt
    linarith [hstrictC ⟨0, hK⟩ ℓ h0ℓ le_rfl]

end MultiplierAndActiveLayerTheory

/-! ### 3. Global candidate sets, Algorithm 4, and global optimality -/

section GlobalAlgorithm

/-- Upper-branch candidate vector $\vec{v}^+(\lambda)$ on active prefix $i \le \ell$. -/
def oraCandPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : Fin K → ℝ :=
  fun i ↦ if i ≤ ℓ then oraUpperBranch R θ (oraC R θ d i lam) else 0

/-- Mixed-branch candidate vector $\vec{v}^-(\lambda)$ using $V_{R,\theta}^+$ for $i < \ell$ and
$V_{R,\theta}^-$ at $i = \ell$. -/
def oraCandMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : Fin K → ℝ :=
  fun i ↦ if i < ℓ then oraUpperBranch R θ (oraC R θ d i lam)
    else if i = ℓ then oraLowerBranch R θ (oraC R θ d ℓ lam) else 0

/-- Upper-branch prefix sum $S_\ell^+(\lambda)$. -/
def oraSumPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ ℓ), oraUpperBranch R θ (oraC R θ d i lam)
theorem oraSumPlus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    oraSumPlus R θ d ℓ lam =
      ∑ i ∈ Finset.univ.filter (· ≤ ℓ), oraUpperBranch R θ (oraC R θ d i lam) := rfl

/-- Mixed-branch prefix sum $S_\ell^-(\lambda)$. -/
def oraSumMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) : ℝ :=
  oraLowerBranch R θ (oraC R θ d ℓ lam) +
    ∑ i ∈ Finset.univ.filter (· < ℓ), oraUpperBranch R θ (oraC R θ d i lam)
theorem oraSumMinus_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    oraSumMinus R θ d ℓ lam = oraLowerBranch R θ (oraC R θ d ℓ lam) +
      ∑ i ∈ Finset.univ.filter (· < ℓ), oraUpperBranch R θ (oraC R θ d i lam) := rfl

theorem sum_oraCandPlus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    ∑ i : Fin K, oraCandPlus R θ d ℓ lam i = oraSumPlus R θ d ℓ lam := by
  simp [oraCandPlus, oraSumPlus_def, Finset.sum_filter]

theorem sum_oraCandMinus {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) (lam : ℝ) :
    ∑ i : Fin K, oraCandMinus R θ d ℓ lam i = oraSumMinus R θ d ℓ lam := by
  have hmem : ℓ ∉ Finset.univ.filter (· < ℓ) := by simp
  have hset : insert ℓ (Finset.univ.filter (· < ℓ)) = Finset.univ.filter (· ≤ ℓ) := by
    ext i; simp [le_iff_eq_or_lt, eq_comm]
  calc ∑ i : Fin K, oraCandMinus R θ d ℓ lam i
      = ∑ i ∈ Finset.univ.filter (· ≤ ℓ), oraCandMinus R θ d ℓ lam i := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hle : i ≤ ℓ
        · simp [hle]
        · simp [oraCandMinus, hle, show ¬ i < ℓ from fun h ↦ hle h.le,
            show i ≠ ℓ from fun h ↦ hle h.le]
    _ = ∑ i ∈ insert ℓ (Finset.univ.filter (· < ℓ)), oraCandMinus R θ d ℓ lam i := by rw [hset]
    _ = oraSumMinus R θ d ℓ lam := by
        rw [Finset.sum_insert hmem, oraSumMinus_def]
        congr 1
        · simp [oraCandMinus]
        · exact Finset.sum_congr rfl fun i hi ↦ by
            simp [oraCandMinus, (Finset.mem_filter.mp hi).2]

private lemma continuousOn_oraC_comp_upper {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i ≤ ℓ) :
    ContinuousOn (fun lam ↦ oraUpperBranch R θ (oraC R θ d i lam))
      (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
  (continuousOn_oraUpperBranch hR hθ).comp
    (((continuous_id.mul continuous_const).div_const _).continuousOn)
    fun _ hlam ↦ oraC_mem_Icc hK hR hθ hd hi hlam

private lemma continuousOn_oraC_comp_lower {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (fun lam ↦ oraLowerBranch R θ (oraC R θ d ℓ lam))
      (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :=
  (continuousOn_oraLowerBranch hR hθ).comp
    (((continuous_id.mul continuous_const).div_const _).continuousOn)
    fun _ hlam ↦ oraC_mem_Icc hK hR hθ hd le_rfl hlam

theorem continuousOn_oraSumPlus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (oraSumPlus R θ d ℓ) (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) := by
  rw [funext (oraSumPlus_def R θ d ℓ)]
  exact continuousOn_sum_finset _ fun i hi ↦
    continuousOn_oraC_comp_upper hK hR hθ hd (Finset.mem_filter.mp hi).2

theorem continuousOn_oraSumMinus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    ContinuousOn (oraSumMinus R θ d ℓ) (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) := by
  rw [funext (oraSumMinus_def R θ d ℓ)]
  exact (continuousOn_oraC_comp_lower hK hR hθ hd ℓ).add <|
    continuousOn_sum_finset _ fun i hi ↦
      continuousOn_oraC_comp_upper hK hR hθ hd (Finset.mem_filter.mp hi).2.le

theorem strictAntiOn_oraSumPlus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    StrictAntiOn (oraSumPlus R θ d ℓ) (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) := by
  intro a ha b hb hab; rw [oraSumPlus_def, oraSumPlus_def]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_)
    ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, le_rfl⟩, ?_⟩
  · have hiℓ := (Finset.mem_filter.mp hi).2
    exact (strictAntiOn_oraUpperBranch hR hθ
      (oraC_mem_Icc hK hR hθ hd hiℓ ha) (oraC_mem_Icc hK hR hθ hd hiℓ hb)
      (oraC_strictMono_lam hR hθ hd i hab)).le
  · exact strictAntiOn_oraUpperBranch hR hθ
      (oraC_mem_Icc hK hR hθ hd le_rfl ha) (oraC_mem_Icc hK hR hθ hd le_rfl hb)
      (oraC_strictMono_lam hR hθ hd ℓ hab)

theorem oraSumMinus_le_oraSumPlus {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) {lam : ℝ}
    (hlam : lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) :
    oraSumMinus R θ d ℓ lam ≤ oraSumPlus R θ d ℓ lam := by
  have hmem : ℓ ∉ Finset.univ.filter (· < ℓ) := by simp
  have hset : insert ℓ (Finset.univ.filter (· < ℓ)) = Finset.univ.filter (· ≤ ℓ) := by
    ext i; simp [le_iff_eq_or_lt, eq_comm]
  rw [oraSumPlus_def, ← hset, Finset.sum_insert hmem, oraSumMinus_def]
  have hC := oraC_mem_Icc hK hR hθ hd le_rfl hlam
  linarith [(oraLowerBranch_mem_Icc hR hθ hC).2, (oraUpperBranch_mem_Icc hR hθ hC).1]

/-- Candidate set $\mathcal{C}_\ell$ for layer index $\ell$ in Algorithm 4. -/
def oraGlobalCandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Set (Fin K → ℝ) :=
  if ℓ.1 = 0 then {Pi.single ℓ 1}
  else
    (oraCandPlus R θ d ℓ '' {lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) |
      oraSumPlus R θ d ℓ lam = 1}) ∪
    (oraCandMinus R θ d ℓ '' {lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) |
      1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) ∧ oraSumMinus R θ d ℓ lam = 1})

theorem oraGlobalCandSet_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) :
    oraGlobalCandSet R θ d ℓ = if ℓ.1 = 0 then {Pi.single ℓ 1} else
      (oraCandPlus R θ d ℓ '' {lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) |
        oraSumPlus R θ d ℓ lam = 1}) ∪
      (oraCandMinus R θ d ℓ '' {lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) |
        1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) ∧ oraSumMinus R θ d ℓ lam = 1}) := rfl

private lemma isCompact_Icc_sep_eq {a b c : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : IsCompact {x ∈ Icc a b | f x = c} := by
  obtain ⟨u, hu, heq⟩ := continuousOn_iff_isClosed.mp hf {c} isClosed_singleton
  have hset : {x ∈ Icc a b | f x = c} = u ∩ Icc a b := by
    ext x
    exact ⟨fun hx ↦ (Set.ext_iff.mp heq x).mp ⟨hx.2, hx.1⟩,
      fun hx ↦ let h := (Set.ext_iff.mp heq x).mpr hx; ⟨h.2, h.1⟩⟩
  rw [hset]
  exact isCompact_Icc.of_isClosed_subset (hu.inter isClosed_Icc) inter_subset_right

/-- Compactness of each per-$\ell$ candidate set $\mathcal{C}_\ell$. -/
theorem isCompact_oraGlobalCandSet {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    IsCompact (oraGlobalCandSet R θ d ℓ) := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  rw [oraGlobalCandSet_def]; split_ifs with h0
  · exact isCompact_singleton
  · have hc_plus : ContinuousOn (oraCandPlus R θ d ℓ)
        (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) := continuousOn_pi.mpr fun i ↦ by
      dsimp [oraCandPlus]; split_ifs with hi
      · exact continuousOn_oraC_comp_upper hK hR hθ hd hi
      · exact continuousOn_const
    have hc_minus : ContinuousOn (oraCandMinus R θ d ℓ)
        (Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ)) := continuousOn_pi.mpr fun i ↦ by
      dsimp [oraCandMinus]; split_ifs with hlt heq
      · exact continuousOn_oraC_comp_upper hK hR hθ hd hlt.le
      · subst heq; exact continuousOn_oraC_comp_lower hK hR hθ hd i
      · exact continuousOn_const
    have hK1 := isCompact_Icc_sep_eq (continuousOn_oraSumPlus hK hR hθ hd ℓ) (c := 1)
    have hK2 : IsCompact {lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) |
        1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) ∧ oraSumMinus R θ d ℓ lam = 1} := by
      by_cases hguard : 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d)
      · convert isCompact_Icc_sep_eq (continuousOn_oraSumMinus hK hR hθ hd ℓ) (c := 1) using 1
        ext x; simp [hguard]
      · convert isCompact_empty using 1; ext x; simp [hguard]
    exact (hK1.image_of_continuousOn (hc_plus.mono fun _ h ↦ h.1)).union
      (hK2.image_of_continuousOn (hc_minus.mono fun _ h ↦ h.1))

theorem oraGlobalCandSet_subset_probSimplex {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (ℓ : Fin K) :
    oraGlobalCandSet R θ d ℓ ⊆ probSimplex K := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  intro v hv; rw [oraGlobalCandSet_def] at hv; split_ifs at hv with h0
  · rw [mem_singleton_iff.mp hv, mem_probSimplex_iff]
    exact ⟨fun i ↦ by by_cases h : i = ℓ <;> simp [h], by simp⟩
  · rcases hv with ⟨lam, ⟨hlam, hsum⟩, rfl⟩ | ⟨lam, ⟨hlam, _, hsum⟩, rfl⟩
    · refine mem_probSimplex_iff.mpr ⟨fun i ↦ ?_, (sum_oraCandPlus R θ d ℓ lam).trans hsum⟩
      dsimp [oraCandPlus]; split_ifs with hi
      · exact le_trans (oraPeakV_pos R θ).le
          (oraUpperBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd hi hlam)).1
      · exact le_rfl
    · refine mem_probSimplex_iff.mpr ⟨fun i ↦ ?_, (sum_oraCandMinus R θ d ℓ lam).trans hsum⟩
      dsimp [oraCandMinus]; split_ifs with hlt heq
      · exact le_trans (oraPeakV_pos R θ).le
          (oraUpperBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd hlt.le hlam)).1
      · exact (oraLowerBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd le_rfl hlam)).1
      · exact le_rfl

/-- Every first-order optimal ORA split belongs to $\mathcal{C}_\ell$ at its active cutoff $\ell$
with $\ell + 1 \le \ell_{\mathrm{ORA}}$. -/
theorem IsFirstOrderOptORASplit.mem_oraGlobalCandSet {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d v : Fin K → ℝ} (hd : IsImportanceVec d)
    (hv : IsFirstOrderOptORASplit R θ d v) :
    (oraActiveCutoff hK v).1 + 1 ≤ oraMaxActiveLayers R θ d ∧
      v ∈ oraGlobalCandSet R θ d (oraActiveCutoff hK v) := by
  set ℓ := oraActiveCutoff hK v
  obtain ⟨hpos_iff, hzero_gt, hℓ_le⟩ := hv.active_layer_bound hK hR hθ hd
  refine ⟨hℓ_le, ?_⟩
  rcases lt_or_ge θ (oraCriticalTheta R) with hθc | hθc
  · obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hv.existsUnique_isKKTPoint hR hθ
    obtain ⟨_, hstrictC, _, hlam⟩ := hv.oraC_bounds_and_lam_mem_Icc hK hR hθ hd hkkt
    obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
    rw [oraGlobalCandSet_def]; split_ifs with h0
    · have hℓ0 : ℓ = ⟨0, hK⟩ := Fin.ext h0
      have hv_eq :=
        eq_single_zero_of_cutoff_eq_zero hK hv.mem_probSimplex (hv.antitone hR hθ hd) hℓ0
      exact mem_singleton_iff.mpr (hℓ0 ▸ hv_eq)
    · have hlt_upper : ∀ i : Fin K, i < ℓ → v i = oraUpperBranch R θ (oraC R θ d i lam) := by
        intro i hi
        have hvi_pos := (hpos_iff i).mpr hi.le
        have hvℓ_pos := (hpos_iff ℓ).mpr le_rfl
        have hvℓ_lt : v ℓ < v i :=
          hv.strictAntiOn_oraActiveCutoff hK hR hθ hd hi.le (le_rfl : ℓ ≤ oraActiveCutoff hK v) hi
        have hge_peak : oraPeakV R θ ≤ v i := by
          by_contra hlt_p; push Not at hlt_p
          have hU := strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ
            ⟨hnn ℓ, (hvℓ_lt.trans hlt_p).le⟩ ⟨hnn i, hlt_p.le⟩ hvℓ_lt
          rw [oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hvℓ_pos,
            oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hvi_pos] at hU
          linarith [hstrictC i ℓ hi le_rfl]
        rw [← oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt hvi_pos]
        exact (oraUpperBranch_oraAuxU hR hθ
          ⟨hge_peak, le_one_of_mem_probSimplex hv.mem_probSimplex i⟩).symm
      have hvℓ_cases : v ℓ = oraUpperBranch R θ (oraC R θ d ℓ lam) ∨
          v ℓ = oraLowerBranch R θ (oraC R θ d ℓ lam) :=
        (oraAuxU_eq_iff_eq_oraUpperBranch_or_oraLowerBranch hR hθ
          (oraC_mem_Icc hK hR hθ hd le_rfl hlam)
          ⟨(hpos_iff ℓ).mpr le_rfl, le_one_of_mem_probSimplex hv.mem_probSimplex ℓ⟩).mp
          (oraAuxU_eq_oraC_of_kkt hR hθ hd hkkt ((hpos_iff ℓ).mpr le_rfl))
      rcases hvℓ_cases with hvℓ_up | hvℓ_lo
      · have hv_eq : v = oraCandPlus R θ d ℓ lam := funext fun i ↦ by
          dsimp [oraCandPlus]; split_ifs with hi
          · rcases eq_or_lt_of_le hi with rfl | hlt <;> [exact hvℓ_up; exact hlt_upper i hlt]
          · exact hzero_gt i (not_le.mp hi)
        exact Or.inl ⟨lam, ⟨hlam, by rw [← sum_oraCandPlus, ← hv_eq, hsum]⟩, hv_eq.symm⟩
      · have hv_eq : v = oraCandMinus R θ d ℓ lam := funext fun i ↦ by
          dsimp [oraCandMinus]; split_ifs with hlt heq
          · exact hlt_upper i hlt
          · subst heq; exact hvℓ_lo
          · exact hzero_gt i (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))
        have hsm1 : oraSumMinus R θ d ℓ lam = 1 := by rw [← sum_oraCandMinus, ← hv_eq, hsum]
        have hguard : 1 ≤ oraSumPlus R θ d ℓ (oraLambdaLow R θ d) := by
          have h1 := oraSumMinus_le_oraSumPlus hK hR hθ hd ℓ hlam
          have h2 := (strictAntiOn_oraSumPlus hK hR hθ hd ℓ).antitoneOn
            ⟨le_rfl, hlam.1.trans hlam.2⟩ hlam hlam.1
          linarith
        exact Or.inr ⟨lam, ⟨hlam, hguard, hsm1⟩, hv_eq.symm⟩
  · obtain ⟨hℓ0, _, hv_eq⟩ := hv.eq_single_of_oraCriticalTheta_le hK hR hθ hθc hd
    rw [oraGlobalCandSet_def]; simp [ℓ, hℓ0, hv_eq]

/-- Per-$\ell$ best candidate $\vec{v}^{(\ell)}$ in Algorithm 4 ($0$ when $\mathcal{C}_\ell$ is
empty). -/
def oraGlobalLayerBest {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Fin K → ℝ :=
  @dite _ (∃ v ∈ oraGlobalCandSet R θ d ℓ,
      IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSet R θ d ℓ) v)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Output of Algorithm 4: early return $(1, 0, \dots, 0)$ when $\theta \ge \theta_c$, otherwise
maximizing $T(\vec{v}^{(\ell)})$ across $1 \le \ell + 1 \le \ell_{\mathrm{ORA}}$. -/
def oraGlobalAlgOutput {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Fin K → ℝ :=
  if hK : 0 < K then
    if oraCriticalTheta R ≤ θ then Pi.single ⟨0, hK⟩ 1
    else
      let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d
      if hS : S.Nonempty then
        oraGlobalLayerBest R θ d
          (S.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBest R θ d ℓ)) hS).choose
      else Pi.single ⟨0, hK⟩ 1
  else 0

private lemma oraAsympObj_zero {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    oraAsympObj R θ d 0 = 0 := by simp [oraAsympObj_def, oraLayerGain_of_nonpos]

private lemma oraAsympObj_single_pos {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    0 < oraAsympObj R θ d (Pi.single ⟨0, hK⟩ 1) := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  rw [oraAsympObj_def, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)
    (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj, oraLayerGain_of_nonpos])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, oraLayerGain_of_pos zero_lt_one, div_one, div_self hden]
  exact mul_pos (Real.exp_pos _) (hd.pos ⟨0, hK⟩)

/-- Algorithm 4 always computes a globally optimal first-order ORA resource split. -/
theorem isFirstOrderOptORASplit_oraGlobalAlgOutput {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    IsFirstOrderOptORASplit R θ d (oraGlobalAlgOutput R θ d) := by
  obtain ⟨vStar, hvStar⟩ := exists_isFirstOrderOptORASplit hK hR hθ d
  rw [oraGlobalAlgOutput, dite_eq_left_of_eq_true (eq_true hK)]
  split_ifs with hθc
  · obtain ⟨_, _, hv_eq⟩ := hvStar.eq_single_of_oraCriticalTheta_le hK hR hθ hθc hd
    exact hv_eq ▸ hvStar
  · let S := Finset.univ.filter fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ oraMaxActiveLayers R θ d
    have h0S : ⟨0, hK⟩ ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (oraMaxActiveLayers_pos hK hR hθ hd).1⟩
    have hS : S.Nonempty := ⟨⟨0, hK⟩, h0S⟩
    rw [dite_eq_left_of_eq_true (eq_true hS)]
    set ℓMax :=
      (S.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBest R θ d ℓ)) hS).choose
    have hℓMax_spec :=
      (S.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraGlobalLayerBest R θ d ℓ)) hS).choose_spec
    have hBest0 : oraGlobalLayerBest R θ d ⟨0, hK⟩ = Pi.single ⟨0, hK⟩ 1 := by
      have hex0 : ∃ v ∈ oraGlobalCandSet R θ d ⟨0, hK⟩,
          IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSet R θ d ⟨0, hK⟩) v := by
        refine ⟨Pi.single ⟨0, hK⟩ 1, by simp [oraGlobalCandSet_def], fun y hy ↦ ?_⟩
        have hy_eq : y = Pi.single ⟨0, hK⟩ 1 := by simpa [oraGlobalCandSet_def] using hy
        change oraAsympObj R θ d y ≤ oraAsympObj R θ d (Pi.single ⟨0, hK⟩ 1)
        rw [hy_eq]
      rw [oraGlobalLayerBest, dite_eq_left_of_eq_true (eq_true hex0)]
      simpa [oraGlobalCandSet_def] using hex0.choose_spec.1
    have hpos_max : 0 < oraAsympObj R θ d (oraGlobalLayerBest R θ d ℓMax) :=
      lt_of_lt_of_le (hBest0 ▸ oraAsympObj_single_pos hK hR hd) (hℓMax_spec.2 ⟨0, hK⟩ h0S)
    have hex_ℓMax : ∃ v ∈ oraGlobalCandSet R θ d ℓMax,
        IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSet R θ d ℓMax) v := by
      by_contra hnot
      have hz : oraGlobalLayerBest R θ d ℓMax = 0 := by
        classical
        rw [oraGlobalLayerBest, dite_eq_right_iff]; exact fun h ↦ absurd h hnot
      rw [hz, oraAsympObj_zero] at hpos_max; exact lt_irrefl 0 hpos_max
    have hmem_prob : oraGlobalLayerBest R θ d ℓMax ∈ probSimplex K := by
      rw [oraGlobalLayerBest, dite_eq_left_of_eq_true (eq_true hex_ℓMax)]
      exact oraGlobalCandSet_subset_probSimplex hR hθ hd ℓMax hex_ℓMax.choose_spec.1
    obtain ⟨hℓStar_le, hvStar_cand⟩ := hvStar.mem_oraGlobalCandSet hK hR hθ hd
    set ℓStar := oraActiveCutoff hK vStar
    have hex_ℓStar : ∃ v ∈ oraGlobalCandSet R θ d ℓStar,
        IsMaxOn (oraAsympObj R θ d) (oraGlobalCandSet R θ d ℓStar) v :=
      (isCompact_oraGlobalCandSet hR hθ hd ℓStar).exists_isMaxOn ⟨vStar, hvStar_cand⟩
        (continuous_oraAsympObj hR hθ d).continuousOn
    have hvStar_le : oraAsympObj R θ d vStar ≤
        oraAsympObj R θ d (oraGlobalLayerBest R θ d ℓStar) := by
      rw [oraGlobalLayerBest, dite_eq_left_of_eq_true (eq_true hex_ℓStar)]
      exact hex_ℓStar.choose_spec.2 hvStar_cand
    have hℓStar_S : ℓStar ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓStar_le⟩
    have hge : oraAsympObj R θ d vStar ≤ oraAsympObj R θ d (oraGlobalLayerBest R θ d ℓMax) :=
      hvStar_le.trans (hℓMax_spec.2 ℓStar hℓStar_S)
    exact ⟨hmem_prob, fun w hw ↦ (hvStar.isMaxOn hw).trans hge⟩

end GlobalAlgorithm

/-! ### 4. Algorithm 5, strict local optimality via SSOSC, and heuristic initializations -/

section LocalAlgorithmAndHeuristics

/-- Admissible active-layer index set $\mathcal{X}_p(\theta, R, \vec{d})$ for Algorithm 5. -/
def oraLocalIndexSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun j : Fin K ↦
    j.1 + 1 ≤ oraMaxActiveLayers R θ d ∧
      oraSumPlus R θ d j (oraLambdaUpp R θ d j) ≤ 1 ∧
      1 ≤ oraSumPlus R θ d j (oraLambdaLow R θ d)

@[simp] theorem mem_oraLocalIndexSet_iff {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) :
    j ∈ oraLocalIndexSet R θ d ↔
      j.1 + 1 ≤ oraMaxActiveLayers R θ d ∧
        oraSumPlus R θ d j (oraLambdaUpp R θ d j) ≤ 1 ∧
        1 ≤ oraSumPlus R θ d j (oraLambdaLow R θ d) := by
  simp [oraLocalIndexSet]

/-- Nonemptiness of $\mathcal{X}_p(\theta, R, \vec{d})$: $\langle 0, hK \rangle \in
\mathcal{X}_p(\theta, R, \vec{d})$ for all $R > 0$ and $\theta > 0$. -/
theorem zero_mem_oraLocalIndexSet {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) : ⟨0, hK⟩ ∈ oraLocalIndexSet R θ d := by
  have hfilt : Finset.univ.filter (· ≤ (⟨0, hK⟩ : Fin K)) = {⟨0, hK⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp h)), fun h ↦ h ▸ le_rfl⟩
  rw [mem_oraLocalIndexSet_iff]
  refine ⟨(oraMaxActiveLayers_pos hK hR hθ hd).1, ?_, ?_⟩
  · rw [oraSumPlus_def, hfilt, Finset.sum_singleton, oraC_oraLambdaUpp hR hθ hd,
      oraUpperBranch_oraMaxU hR hθ]
    exact oraPeakV_le_one R θ
  · rw [oraSumPlus_def, hfilt, Finset.sum_singleton, oraC_first_oraLambdaLow hK hR hθ hd,
      oraUpperBranch_two_rpow_mul_exp_neg hR hθ]

theorem oraLocalIndexSet_nonempty {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) : (oraLocalIndexSet R θ d).Nonempty :=
  ⟨⟨0, hK⟩, zero_mem_oraLocalIndexSet hK hR hθ hd⟩

/-- Existence of $\lambda^+ \in [\lambda_{\mathrm{low}}, \lambda_{\mathrm{upp}}(\ell)]$ solving
$S_\ell^+(\lambda^+) = 1$ for every $\ell \in \mathcal{X}_p(\theta, R, \vec{d})$. -/
theorem exists_oraSumPlus_eq_one_of_mem_oraLocalIndexSet {K : ℕ} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ ∈ oraLocalIndexSet R θ d) :
    ∃ lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ), oraSumPlus R θ d ℓ lam = 1 := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  obtain ⟨hℓ_le, hupp, hlow⟩ := (mem_oraLocalIndexSet_iff R θ d ℓ).mp hℓ
  exact intermediate_value_Icc'
    ((oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr hℓ_le)
    (continuousOn_oraSumPlus hK hR hθ hd ℓ) ⟨hupp, hlow⟩

/-- Existence and uniqueness of
$\lambda^+ \in [\lambda_{\mathrm{low}}, \lambda_{\mathrm{upp}}(\ell)]$ solving
$S_\ell^+(\lambda^+) = 1$ for every $\ell \in \mathcal{X}_p(\theta, R, \vec{d})$. -/
theorem existsUnique_oraSumPlus_eq_one_of_mem_oraLocalIndexSet {K : ℕ} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ ∈ oraLocalIndexSet R θ d) :
    ∃! lam : ℝ, lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) ∧
      oraSumPlus R θ d ℓ lam = 1 := by
  have hK : 0 < K := Nat.zero_lt_of_lt ℓ.isLt
  obtain ⟨lam, hmem, heq⟩ := exists_oraSumPlus_eq_one_of_mem_oraLocalIndexSet hR hθ hd hℓ
  exact ⟨lam, ⟨hmem, heq⟩, fun lam' ⟨hmem', heq'⟩ ↦
    (strictAntiOn_oraSumPlus hK hR hθ hd ℓ).injOn hmem' hmem (heq'.trans heq.symm)⟩

/-- Selected root $\lambda^+(\ell)$ solving $S_\ell^+(\lambda^+) = 1$ on
$[\lambda_{\mathrm{low}}, \lambda_{\mathrm{upp}}(\ell)]$. -/
def oraLocalPlusRoot {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : ℝ :=
  @dite _ (∃ lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ), oraSumPlus R θ d ℓ lam = 1)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ oraLambdaLow R θ d)

/-- Per-$\ell$ candidate $\vec{v}^{(\ell)}$ in Algorithm 5. -/
def oraLocalCand {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (ℓ : Fin K) : Fin K → ℝ :=
  if ℓ.1 = 0 then Pi.single ℓ 1 else oraCandPlus R θ d ℓ (oraLocalPlusRoot R θ d ℓ)

/-- Output $\vec{v}_{\mathrm{loc}}^\star$ of Algorithm 5. -/
def oraLocalAlgOutput {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Fin K → ℝ :=
  if hK : 0 < K then
    if oraCriticalTheta R ≤ θ then Pi.single ⟨0, hK⟩ 1
    else
      let X := oraLocalIndexSet R θ d
      if hX : X.Nonempty then
        oraLocalCand R θ d
          (X.exists_max_image (fun ℓ ↦ oraAsympObj R θ d (oraLocalCand R θ d ℓ)) hX).choose
      else Pi.single ⟨0, hK⟩ 1
  else 0

theorem oraLocalAlgOutput_mem_oraLocalCand {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    ∃ ℓ ∈ oraLocalIndexSet R θ d,
      oraLocalAlgOutput R θ d = oraLocalCand R θ d ℓ ∧
        ∀ j ∈ oraLocalIndexSet R θ d,
          oraAsympObj R θ d (oraLocalCand R θ d j) ≤
            oraAsympObj R θ d (oraLocalAlgOutput R θ d) := by
  rw [oraLocalAlgOutput, dite_eq_left_of_eq_true (eq_true hK)]
  split_ifs with hθc
  · refine ⟨⟨0, hK⟩, zero_mem_oraLocalIndexSet hK hR hθ hd, by simp [oraLocalCand], fun j hj ↦ ?_⟩
    have hj_le := ((mem_oraLocalIndexSet_iff R θ d j).mp hj).1
    rw [oraMaxActiveLayers_eq_one_of_ge hK hR hθ hθc hd] at hj_le
    have hj0 : j = ⟨0, hK⟩ := Fin.ext (by simp; omega)
    subst hj0; simp [oraLocalCand]
  · have hX := oraLocalIndexSet_nonempty hK hR hθ hd
    rw [dite_eq_left_of_eq_true (eq_true hX)]
    let c := (oraLocalIndexSet R θ d).exists_max_image
      (fun ℓ ↦ oraAsympObj R θ d (oraLocalCand R θ d ℓ)) hX
    exact ⟨c.choose, c.choose_spec.1, rfl, c.choose_spec.2⟩

/-- Every per-$\ell$ Algorithm 5 candidate $\vec{v}^{(\ell)}$ ($\ell \in \mathcal{X}_p$) satisfies
KKT, LICQ, strict complementarity, SSOSC, strict and isolated local optimality, structural
optimality properties (1)--(4), and exact active support $i \le \ell$. -/
theorem oraLocalCand_properties {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K} (hℓ : ℓ ∈ oraLocalIndexSet R θ d) :
    let v := oraLocalCand R θ d ℓ
    v ∈ probSimplex K ∧
      oraActiveCutoff hK v = ℓ ∧
      (∀ i : Fin K, 0 < v i ↔ i ≤ ℓ) ∧
      HasORAOptStructure hK v ∧
      (oraNLP R θ d).HasLICQ (WithLp.toLp 2 v) ∧
      (∃ lam : ℝ, ∃ μ : Fin K → ℝ,
        0 < lam ∧
          (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -lam) μ ∧
          (oraNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 v) μ ∧
          (oraNLP R θ d).HasSSOSC (WithLp.toLp 2 v) (fun _ ↦ -lam) μ) ∧
      IsStrictLocalMinOn (oraNLP R θ d).obj (oraNLP R θ d).feasibleSet (WithLp.toLp 2 v) ∧
      IsIsolatedLocalMinOn (oraNLP R θ d).obj (oraNLP R θ d).feasibleSet (WithLp.toLp 2 v) := by
  intro v
  have hex_lam : ∃ lam ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ),
      oraSumPlus R θ d ℓ lam = 1 ∧ v = oraCandPlus R θ d ℓ lam := by
    by_cases h0 : ℓ.1 = 0
    · have hℓ0 : ℓ = ⟨0, hK⟩ := Fin.ext h0
      have hv_eq : oraCandPlus R θ d ℓ (oraLambdaLow R θ d) = Pi.single ℓ 1 := funext fun i ↦ by
        rw [hℓ0]; dsimp [oraCandPlus]; split_ifs with hi
        · have hi0 : i = ⟨0, hK⟩ := le_antisymm hi (Fin.le_def.mpr (Nat.zero_le i.1))
          subst hi0; simp [oraC_first_oraLambdaLow hK hR hθ hd,
            oraUpperBranch_two_rpow_mul_exp_neg hR hθ]
        · have hne : i ≠ ⟨0, hK⟩ := fun h ↦ hi (h ▸ le_rfl)
          simp [Pi.single_eq_of_ne hne]
      refine ⟨oraLambdaLow R θ d,
        ⟨le_rfl, (oraLambdaLow_le_oraLambdaUpp_iff hK hR hθ hd ℓ).mpr
          ((mem_oraLocalIndexSet_iff R θ d ℓ).mp hℓ).1⟩, ?_, ?_⟩
      · rw [← sum_oraCandPlus, hv_eq]; simp
      · simp [v, oraLocalCand, h0, hv_eq]
    · have hex := exists_oraSumPlus_eq_one_of_mem_oraLocalIndexSet hR hθ hd hℓ
      have hspec : oraLocalPlusRoot R θ d ℓ ∈ Icc (oraLambdaLow R θ d) (oraLambdaUpp R θ d ℓ) ∧
          oraSumPlus R θ d ℓ (oraLocalPlusRoot R θ d ℓ) = 1 := by
        rw [oraLocalPlusRoot, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
      exact ⟨oraLocalPlusRoot R θ d ℓ, hspec.1, hspec.2, by simp [v, oraLocalCand, h0]⟩
  obtain ⟨lam, hlam, hsum1, hv_eq⟩ := hex_lam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (oraLambdaLow_pos hK hR hθ hd) hlam.1
  have hv_ge_peak : ∀ i : Fin K, i ≤ ℓ → oraPeakV R θ ≤ v i := fun i hi ↦ by
    rw [hv_eq]; simp only [oraCandPlus, hi, ↓reduceIte]
    exact (oraUpperBranch_mem_Icc hR hθ (oraC_mem_Icc hK hR hθ hd hi hlam)).1
  have hv_pos : ∀ i : Fin K, 0 < v i ↔ i ≤ ℓ := fun i ↦ by
    refine ⟨fun hp ↦ ?_, fun hi ↦ lt_of_lt_of_le (oraPeakV_pos R θ) (hv_ge_peak i hi)⟩
    by_contra hgt; rw [hv_eq] at hp; simp [oraCandPlus, hgt] at hp
  have hv_mem : v ∈ probSimplex K := mem_probSimplex_iff.mpr ⟨fun i ↦
    if hi : i ≤ ℓ then ((hv_pos i).mpr hi).le else by rw [hv_eq]; simp [oraCandPlus, hi],
    by rw [hv_eq, sum_oraCandPlus, hsum1]⟩
  have hstrict_prefix : StrictAntiOn v {i : Fin K | i ≤ ℓ} := fun a ha b hb hab ↦ by
    rw [hv_eq]; simp only [oraCandPlus, show a ≤ ℓ from ha, show b ≤ ℓ from hb, ↓reduceIte]
    exact strictAntiOn_oraUpperBranch hR hθ (oraC_mem_Icc hK hR hθ hd ha hlam)
      (oraC_mem_Icc hK hR hθ hd hb hlam) (oraC_strictMono_index hR hθ hlam_pos hd hab)
  have hant : Antitone v := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    by_cases hb : b ≤ ℓ
    · exact (hstrict_prefix (hlt.le.trans hb) hb hlt).le
    · rw [show v b = 0 by rw [hv_eq]; simp [oraCandPlus, hb]]
      exact (mem_probSimplex_iff.mp hv_mem).1 a
  have hv0_pos : 0 < v ⟨0, hK⟩ := (hv_pos _).mpr (Fin.le_def.mpr (Nat.zero_le ℓ.1))
  have hcut : oraActiveCutoff hK v = ℓ := le_antisymm
    ((hv_pos _).mp (pos_oraActiveCutoff_of_first_pos hv0_pos))
    ((pos_iff_le_oraActiveCutoff hant hv0_pos ℓ).mp ((hv_pos ℓ).mpr le_rfl))
  have hstruct : HasORAOptStructure hK v := ⟨hant, hv0_pos,
    fun i _ ↦ ⟨fun hvi j hij ↦ le_antisymm ((hant hij).trans_eq hvi)
      ((mem_probSimplex_iff.mp hv_mem).1 j), fun h ↦ h i le_rfl⟩, hcut ▸ hstrict_prefix⟩
  let μ : Fin K → ℝ := fun i ↦ if i ≤ ℓ then 0 else lam
  have hkkt : (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 v) (fun _ ↦ -lam) μ := by
    rw [oraNLP_isKKTPoint_iff hR hθ d v lam μ]
    refine ⟨hv_mem, fun i ↦ by dsimp [μ]; split_ifs <;> linarith,
      fun i ↦ by dsimp [μ]; rw [hv_eq]; dsimp [oraCandPlus]; split_ifs <;> simp, fun i ↦ ?_⟩
    dsimp [μ]; rw [hv_eq]; dsimp [oraCandPlus]; split_ifs with hi
    · rw [oraLayerGainDeriv_eq_mul_oraAuxU,
        oraAuxU_oraUpperBranch hR hθ (oraC_mem_Icc hK hR hθ hd hi hlam), oraC_def, sub_zero]
      have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hdi : d i ≠ 0 := (hd.pos i).ne'
      field_simp [hden, hlog, hR.ne', hθ.ne', hdi]; ring
    · simp [oraLayerGainDeriv_of_nonpos]
  have hsc : (oraNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 v) μ := by
    rw [(oraNLP R θ d).hasStrictComplementarity_iff_ineqCon]; intro j hj
    have hjnot : ¬ j ≤ ℓ := fun hle ↦ by linarith [(hv_pos j).mpr hle, show v j = 0 from hj]
    simpa [μ, hjnot] using hlam_pos
  have hssosc : (oraNLP R θ d).HasSSOSC (WithLp.toLp 2 v) (fun _ ↦ -lam) μ := by
    rw [(oraNLP R θ d).hasSSOSC_iff_matrix]; intro p hp hne
    obtain ⟨hsum_p, hzero_p⟩ := (oraNLP_mem_activeKernel_toLp_iff R θ d v p).mp hp
    have hp_gt : ∀ i : Fin K, ¬ i ≤ ℓ → p i = 0 := fun i hi ↦
      hzero_p i (by rw [hv_eq]; simp [oraCandPlus, hi])
    have hex_lt : ∃ i₀ : Fin K, i₀ < ℓ ∧ p i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hp_other : ∀ i : Fin K, i ≠ ℓ → p i = 0 := fun i hi ↦
        if hle : i ≤ ℓ then hall i (lt_of_le_of_ne hle hi) else hp_gt i hle
      have hpℓ : p ℓ = 0 := by
        rw [← Finset.sum_eq_single ℓ (fun i _ hi ↦ hp_other i hi)
          (fun h ↦ absurd (Finset.mem_univ _) h), hsum_p]
      exact hne (funext fun i ↦ if hi : i = ℓ then hi ▸ hpℓ else hp_other i hi)
    obtain ⟨i₀, hi₀_lt, hpi₀_ne⟩ := hex_lt
    have hθc : θ < oraCriticalTheta R := by
      by_contra hge; push Not at hge
      have hℓ_le := ((mem_oraLocalIndexSet_iff R θ d ℓ).mp hℓ).1
      rw [oraMaxActiveLayers_eq_one_of_ge hK hR hθ hge hd] at hℓ_le
      have : i₀.1 < ℓ.1 := hi₀_lt; omega
    have hv_gt : oraPeakV R θ < v i₀ := by
      rw [hv_eq]; simp only [oraCandPlus, hi₀_lt.le, ↓reduceIte, ← oraUpperBranch_oraMaxU hR hθ]
      exact strictAntiOn_oraUpperBranch hR hθ (oraC_mem_Icc hK hR hθ hd hi₀_lt.le hlam)
        ⟨two_rpow_mul_exp_neg_le_oraMaxU hR hθ, le_rfl⟩
        (lt_of_lt_of_le (oraC_strictMono_index hR hθ hlam_pos hd hi₀_lt)
          (oraC_mem_Icc hK hR hθ hd le_rfl hlam).2)
    rw [oraNLP_dotProduct_lagrangianHessianMatrix_mulVec hR hθ d]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i ≤ ℓ
      · exact mul_nonneg (mul_nonneg (neg_nonneg.mpr
          (oraLayerGainSecondDeriv_nonpos_of_oraPeakV_le hR hθ hθc (hv_ge_peak i hi)))
          (hd.nonneg i)) (sq_nonneg _)
      · rw [hp_gt i hi]; simp
    · exact mul_pos (mul_pos (neg_pos.mpr
        (oraLayerGainSecondDeriv_neg_of_oraPeakV_lt hR hθ hθc hv_gt)) (hd.pos i₀))
        (sq_pos_of_ne_zero hpi₀_ne)
  have hlicq := oraNLP_hasLICQ_of_mem_probSimplex R θ d hv_mem
  have hstrict_min := (oraNLP R θ d).isStrictLocalMinOn_of_ssosc
    (contDiff_oraNLP_obj hR hθ d).contDiffAt (fun a ↦ (contDiff_oraNLP_eqCon R θ d a).contDiffAt)
    (fun j ↦ (contDiff_oraNLP_ineqCon R θ d j).contDiffAt) hkkt hsc hssosc
  have hisol_min := (oraNLP R θ d).isIsolatedLocalMinOn_of_ssosc
    (contDiff_oraNLP_obj hR hθ d).contDiffAt (fun a ↦ (contDiff_oraNLP_eqCon R θ d a).contDiffAt)
    (fun j ↦ (contDiff_oraNLP_ineqCon R θ d j).contDiffAt) hlicq hkkt hsc hssosc
  exact ⟨hv_mem, hcut, hv_pos, hstruct, hlicq, ⟨lam, μ, hlam_pos, hkkt, hsc, hssosc⟩,
    hstrict_min, hisol_min⟩

/-- Complete strict local optimality theorem for Algorithm 5 (`oraLocalAlgOutput`). -/
theorem oraLocalAlgOutput_theorem {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    let vLoc := oraLocalAlgOutput R θ d
    vLoc ∈ probSimplex K ∧
      HasORAOptStructure hK vLoc ∧
      (oraNLP R θ d).HasLICQ (WithLp.toLp 2 vLoc) ∧
      (∃ lam : ℝ, ∃ μ : Fin K → ℝ,
        0 < lam ∧
          (oraNLP R θ d).IsKKTPoint (WithLp.toLp 2 vLoc) (fun _ ↦ -lam) μ ∧
          (oraNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 vLoc) μ ∧
          (oraNLP R θ d).HasSSOSC (WithLp.toLp 2 vLoc) (fun _ ↦ -lam) μ) ∧
      IsStrictLocalMinOn (oraNLP R θ d).obj (oraNLP R θ d).feasibleSet (WithLp.toLp 2 vLoc) ∧
      IsIsolatedLocalMinOn (oraNLP R θ d).obj (oraNLP R θ d).feasibleSet (WithLp.toLp 2 vLoc) ∧
      (∀ᶠ v in 𝓝 vLoc, v ∈ probSimplex K → v ≠ vLoc →
        oraAsympObj R θ d v < oraAsympObj R θ d vLoc) ∧
      ∃ ℓ ∈ oraLocalIndexSet R θ d, ∀ i : Fin K, 0 < vLoc i ↔ i ≤ ℓ := by
  intro vLoc
  obtain ⟨ℓ, hℓ, hv_eq, _⟩ := oraLocalAlgOutput_mem_oraLocalCand hK hR hθ hd
  have hcand := oraLocalCand_properties hK hR hθ hd hℓ
  dsimp only at hcand; rw [← hv_eq] at hcand
  obtain ⟨hmem, _, hpos, hstruct, hlicq, hkkt, hstrict_min, hisol_min⟩ := hcand
  have hmax_prob : ∀ᶠ v in 𝓝 vLoc, v ∈ probSimplex K → v ≠ vLoc →
      oraAsympObj R θ d v < oraAsympObj R θ d vLoc := by
    have hev := (continuous_toLp.tendsto vLoc).eventually
      ((isStrictLocalMinOn_iff _ _ _).mp hstrict_min).2
    filter_upwards [hev] with v hv hw hne
    have hlt := hv ((oraNLP_mem_feasibleSet_toLp_iff R θ d v).mpr hw) fun heq ↦
      hne (funext fun i ↦ congr_arg (fun z : EuclideanSpace ℝ (Fin K) ↦ z i) heq)
    simp only [oraNLP_obj] at hlt; linarith
  exact ⟨hmem, hstruct, hlicq, hkkt, hstrict_min, hisol_min, hmax_prob, ⟨ℓ, hℓ, hpos⟩⟩

/-- Proportional-importance heuristic initialization $\vec{v}_i \in \Delta^{K-1}$ assigning
$d_j / \sum_{n \le i} d_n$ to layers $j \le i$ and $0$ to layers $j > i$. -/
def oraHeuristicInit {K : ℕ} (d : Fin K → ℝ) (i : Fin K) : Fin K → ℝ :=
  fun j ↦ if j ≤ i then d j / (∑ n ∈ Finset.univ.filter (· ≤ i), d n) else 0

theorem oraHeuristicInit_def {K : ℕ} (d : Fin K → ℝ) (i j : Fin K) :
    oraHeuristicInit d i j =
      if j ≤ i then d j / (∑ n ∈ Finset.univ.filter (· ≤ i), d n) else 0 := rfl

/-- Membership $\vec{v}_i \in \Delta^{K-1}$ of each heuristic initialization vector. -/
theorem oraHeuristicInit_mem_probSimplex {K : ℕ} {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (i : Fin K) : oraHeuristicInit d i ∈ probSimplex K := by
  set S : ℝ := ∑ n ∈ Finset.univ.filter (· ≤ i), d n
  have hS_pos : 0 < S := Finset.sum_pos (fun n _ ↦ hd.pos n)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  refine mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [oraHeuristicInit_def]; split_ifs
    · exact div_nonneg (hd.nonneg j) hS_pos.le
    · exact le_rfl
  · calc ∑ j : Fin K, oraHeuristicInit d i j
        = ∑ j ∈ Finset.univ.filter (· ≤ i), d j / S := by
          simp [oraHeuristicInit_def, S, Finset.sum_filter]
      _ = S / S := by rw [← Finset.sum_div]
      _ = 1 := div_self hS_pos.ne'

end LocalAlgorithmAndHeuristics

end Papers.arxiv_2602_24225
