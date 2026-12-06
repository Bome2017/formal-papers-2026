module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Zhou, Guangyu Hu, Hongce Zhang,
   Wei Zhang, "A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model
   Checking", arXiv:2604.21688, https://arxiv.org/abs/2604.21688. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Proof-Aware Context Vector and PA-LinUCB Linear Algebra

Formalizes Section 3.2 ("Contextual MAB formulation", context vector design) and Section 3.3
("PA-LinUCB Algorithm for Strategy Selection", Equations (3)–(7)) of Zhou, Hu, Zhang, and Zhang
(`arXiv:2604.21688`, `main.tex`, lines 363–480).

## Main definitions

- `ProofContext`, `ProofContext.toVec`, `ProofContext.ofRaw`: the 8-dimensional proof-aware
  context vector `xₜ = [x̂_d, x̂_c, x̂_q, x̂_cf, x̂_s, x̂_qr, x̂_a, b] ∈ ℝ⁸` with bias `b = 1`
  (`main.tex:376-398`).
- `ArmState`, `ArmState.init`, `ArmState.theta`, `ArmState.quadForm`, `ArmState.ucbScore`,
  `ArmState.update`, `ArmState.foldUpdates`: per-arm regularized covariance `Aₐ`, weighted
  reward vector `bₐ`, linear parameter `θₐ = Aₐ⁻¹ bₐ`, PA-LinUCB score
  `θₐᵀ xₜ + α √(xₜᵀ Aₐ⁻¹ xₜ)` (`eq:pa_linucb`, `main.tex:459`), and rank-1 updates
  (`main.tex:471-473`).
- `ArmState.ridgeLoss`: ridge-regularized least-squares objective associated with `Aₐ` and `bₐ`.
- `PALinUCBAgent`, `PALinUCBAgent.selectArm`, `PALinUCBAgent.updateArm`: multi-arm PA-LinUCB
  controller implementing `aₜ = argmax_a PA-LinUCBₐ(xₜ)` (`main.tex:465`).

## Main results

- `ArmState.init_posDef`, `ArmState.update_posDef`, `ArmState.foldUpdates_posDef`: positive
  definiteness (hence invertibility) of `Aₐ` is preserved under all rank-1 updates.
- `ArmState.quadForm_nonneg`, `ArmState.quadForm_pos`: well-posedness of the square root in
  `eq:pa_linucb` (`main.tex:459`).
- `ArmState.sherman_morrison_update_inv`: exact rank-1 inverse update via
  `PaperLib.LinearAlgebra.Matrix.Woodbury` (`Matrix.sherman_morrison_inv`).
- `ArmState.update_quadForm_eq`, `ArmState.update_quadForm_le`, `ArmState.update_quadForm_self`:
  exact uncertainty reduction and Loewner monotonicity after observing context `x`.
- `ArmState.det_update_eq`, `ArmState.ellipticalPotential_eq_log_det_ratio`: matrix determinant
  update (via `Matrix.det_add_vecMulVec`) and elliptical-potential log-determinant telescoping.
- `ArmState.ridgeLoss_eq_min_add_quad`, `ArmState.ridgeLoss_min`: exact global ridge-regression
  optimality and uniqueness of `θₐ = Aₐ⁻¹ bₐ`.
- `ArmState.ucbScore_ge_true_of_ellipsoid`: optimism in the face of uncertainty under the
  `Aₐ`-ellipsoid confidence condition.
- `PALinUCBAgent.selectArm_spec`, `PALinUCBAgent.updateArm_posDef`: optimality of arm selection
  and multi-arm positive-definiteness preservation.
-/

public section

namespace Papers.arxiv_2604_21688

open Matrix

/-- Proof-aware context features extracted from IC3's proof state (`main.tex:376-398`). -/
@[ext]
structure ProofContext where
  /-- Normalized CTI blocking depth `x̂_d` (`main.tex:387`). -/
  normDepth : ℝ
  /-- Normalized CTI cube size `x̂_c` (`main.tex:387`). -/
  normCubeSize : ℝ
  /-- Normalized proof-obligation queue length `x̂_q` (`main.tex:387`). -/
  normPOQueueLen : ℝ
  /-- Current frame level normalized against the frontier `x̂_cf` (`main.tex:395`). -/
  normFrameRatio : ℝ
  /-- Frame saturation normalized by `100`, `x̂_s` (`main.tex:395`). -/
  normFrameSat : ℝ
  /-- Normalized PO-queue growth rate `x̂_qr` (`main.tex:395`). -/
  normPOQueueGrowth : ℝ
  /-- Normalized CTI activity score `x̂_a` (`main.tex:378-379`). -/
  normActivity : ℝ
  /-- Bias term `b` (set to `1.0` in A-IC3, `main.tex:397`). -/
  bias : ℝ := 1

namespace ProofContext

/-- Embed `ProofContext` into `ℝ⁸` in the exact coordinate order
`[x̂_d, x̂_c, x̂_q, x̂_cf, x̂_s, x̂_qr, x̂_a, b]` (`main.tex:378-397`). -/
def toVec (ctx : ProofContext) : Fin 8 → ℝ
  | ⟨0, _⟩ => ctx.normDepth
  | ⟨1, _⟩ => ctx.normCubeSize
  | ⟨2, _⟩ => ctx.normPOQueueLen
  | ⟨3, _⟩ => ctx.normFrameRatio
  | ⟨4, _⟩ => ctx.normFrameSat
  | ⟨5, _⟩ => ctx.normPOQueueGrowth
  | ⟨6, _⟩ => ctx.normActivity
  | ⟨7, _⟩ => ctx.bias

/-- Construct a `ProofContext` using the explicit global normalizations in `main.tex:395, 397`:
`x̂_cf = currFrame / frontier`, `x̂_s = clauseCount / 100`, and `b = 1`
(intended regime `0 < frontier`). -/
noncomputable def ofRaw
    (normDepth normCubeSize normPOQueueLen normPOQueueGrowth normActivity : ℝ)
    (currFrame frontier clauseCount : ℕ) : ProofContext where
  normDepth := normDepth
  normCubeSize := normCubeSize
  normPOQueueLen := normPOQueueLen
  normFrameRatio := (currFrame : ℝ) / (frontier : ℝ)
  normFrameSat := (clauseCount : ℝ) / 100
  normPOQueueGrowth := normPOQueueGrowth
  normActivity := normActivity
  bias := 1

/-- Any context with nonzero bias (in particular the A-IC3 default `b = 1`) maps to a nonzero
vector in `ℝ⁸`. -/
theorem toVec_ne_zero_of_bias_ne_zero {ctx : ProofContext} (hb : ctx.bias ≠ 0) :
    ctx.toVec ≠ 0 := by
  intro h
  have h7 : ctx.toVec ⟨7, by omega⟩ = 0 := congrFun h ⟨7, by omega⟩
  exact hb h7

/-- `ofRaw` sets the bias coordinate to `1` (`main.tex:397`). -/
@[simp]
theorem ofRaw_bias (nd nc nq nqr na : ℝ) (currFrame frontier clauseCount : ℕ) :
    (ofRaw nd nc nq nqr na currFrame frontier clauseCount).bias = 1 := by
  simp [ofRaw]

/-- For `currFrame ≤ frontier` with `0 < frontier`, the normalized frame ratio lies in `[0, 1]`. -/
theorem ofRaw_frameRatio_mem_Icc (nd nc nq nqr na : ℝ) {currFrame frontier : ℕ}
    (hf : 0 < frontier) (hle : currFrame ≤ frontier) (clauseCount : ℕ) :
    0 ≤ (ofRaw nd nc nq nqr na currFrame frontier clauseCount).normFrameRatio ∧
      (ofRaw nd nc nq nqr na currFrame frontier clauseCount).normFrameRatio ≤ 1 := by
  simp only [ofRaw]
  have hf' : (0 : ℝ) < frontier := Nat.cast_pos.mpr hf
  have hle' : (currFrame : ℝ) ≤ frontier := Nat.cast_le.mpr hle
  exact ⟨div_nonneg (Nat.cast_nonneg _) hf'.le, (div_le_one hf').mpr hle'⟩

end ProofContext

/-- Per-arm linear model state `(Aₐ, bₐ)` maintained by PA-LinUCB (`main.tex:456-476`). -/
@[ext]
structure ArmState (d : Type*) where
  /-- Regularized design/covariance matrix `Aₐ`. -/
  cov : Matrix d d ℝ
  /-- Reward-weighted context sum `bₐ`. -/
  rhs : d → ℝ

namespace ArmState

variable {d : Type*}

private theorem isSymm_of_posDef {A : Matrix d d ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

private theorem posDef_dotProduct_mulVec_nonneg [Fintype d] {A : Matrix d d ℝ} (hA : A.PosDef)
    (x : d → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact le_of_lt (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx)

private theorem vecMulVec_mulVec_eq [Fintype d] (u v w : d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Initialize an arm with ridge-regularized covariance `Aₐ = λ I` and `bₐ = 0`. -/
def init [DecidableEq d] (lam : ℝ) : ArmState d where
  cov := lam • (1 : Matrix d d ℝ)
  rhs := 0

/-- Learned parameter vector `θₐ = Aₐ⁻¹ bₐ` (`main.tex:473`). -/
noncomputable def theta [Fintype d] [DecidableEq d] (st : ArmState d) : d → ℝ :=
  st.cov⁻¹ *ᵥ st.rhs

/-- Inverse-covariance quadratic form `xᵀ Aₐ⁻¹ x` appearing inside the exploration bonus of
Equation (3) (`eq:pa_linucb`, `main.tex:459`). -/
noncomputable def quadForm [Fintype d] [DecidableEq d] (st : ArmState d) (x : d → ℝ) : ℝ :=
  x ⬝ᵥ (st.cov⁻¹ *ᵥ x)

/-- PA-LinUCB upper confidence bound score `θₐᵀ x + α √(xᵀ Aₐ⁻¹ x)` (Equation (3),
`eq:pa_linucb`, `main.tex:459`). -/
noncomputable def ucbScore [Fintype d] [DecidableEq d] (st : ArmState d) (alpha : ℝ)
    (x : d → ℝ) : ℝ :=
  st.theta ⬝ᵥ x + alpha * Real.sqrt (st.quadForm x)

/-- Online PA-LinUCB update (`main.tex:471-472`): `Aₐ ← Aₐ + x xᵀ`, `bₐ ← bₐ + r x`. -/
def update (st : ArmState d) (x : d → ℝ) (r : ℝ) : ArmState d where
  cov := st.cov + Matrix.vecMulVec x x
  rhs := st.rhs + r • x

/-- Iterated arm state after applying a sequence of `(context, reward)` observations starting
from `init lam`. -/
def foldUpdates [DecidableEq d] (lam : ℝ) (obs : List ((d → ℝ) × ℝ)) : ArmState d :=
  obs.foldl (fun st p ↦ st.update p.1 p.2) (init lam)

/-- Ridge-regularized squared-error objective `∑ᵢ (θᵀ xᵢ - rᵢ)² + λ ‖θ‖₂²`. -/
def ridgeLoss [Fintype d] (lam : ℝ) (obs : List ((d → ℝ) × ℝ)) (θ : d → ℝ) : ℝ :=
  (obs.map fun p ↦ (θ ⬝ᵥ p.1 - p.2) ^ 2).sum + lam * (θ ⬝ᵥ θ)

/-- Elliptical potential sum `∑ᵢ log(1 + xᵢᵀ Aᵢ⁻¹ xᵢ)` along a stream of updates starting from
state `st`. -/
noncomputable def ellipticalPotential [Fintype d] [DecidableEq d] :
    ArmState d → List ((d → ℝ) × ℝ) → ℝ
  | _, [] => 0
  | st, p :: ps => Real.log (1 + st.quadForm p.1) + ellipticalPotential (st.update p.1 p.2) ps

/-- For `λ > 0`, the initialized covariance matrix `λ I` is positive definite. -/
theorem init_posDef [DecidableEq d] {lam : ℝ} (hlam : 0 < lam) :
    (init (d := d) lam).cov.PosDef := by
  simpa only [init] using (Matrix.PosDef.one (n := d) (R := ℝ)).smul hlam

/-- Rank-1 PA-LinUCB update `A + x xᵀ` preserves positive definiteness (`main.tex:471`). -/
theorem update_posDef {st : ArmState d} (hA : st.cov.PosDef) (x : d → ℝ) (r : ℝ) :
    (st.update x r).cov.PosDef := by
  have hpsd : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  exact hA.add_posSemidef hpsd

/-- Positive definiteness is preserved along any finite sequence of observations. -/
theorem foldUpdates_posDef [DecidableEq d] {lam : ℝ} (hlam : 0 < lam)
    (obs : List ((d → ℝ) × ℝ)) : (foldUpdates lam obs).cov.PosDef := by
  have aux : ∀ (l : List ((d → ℝ) × ℝ)) (st : ArmState d),
      st.cov.PosDef → (l.foldl (fun s p ↦ s.update p.1 p.2) st).cov.PosDef := by
    intro l
    induction l with
    | nil => intro st hst; exact hst
    | cons p ps ih => intro st hst; exact ih (st.update p.1 p.2) (update_posDef hst p.1 p.2)
  exact aux obs (init lam) (init_posDef hlam)

/-- If `Aₐ` is positive definite, `xᵀ Aₐ⁻¹ x ≥ 0` for all `x`, so `√(xᵀ Aₐ⁻¹ x)` in
Equation (3) (`main.tex:459`) is evaluated on a nonnegative real number. -/
theorem quadForm_nonneg [Fintype d] [DecidableEq d] {st : ArmState d} (hA : st.cov.PosDef)
    (x : d → ℝ) : 0 ≤ st.quadForm x :=
  posDef_dotProduct_mulVec_nonneg hA.inv x

/-- For nonzero context `x ≠ 0` and positive definite `Aₐ`, `xᵀ Aₐ⁻¹ x > 0`. -/
theorem quadForm_pos [Fintype d] [DecidableEq d] {st : ArmState d} (hA : st.cov.PosDef)
    {x : d → ℝ} (hx : x ≠ 0) : 0 < st.quadForm x := by
  simpa only [quadForm, star_trivial] using hA.inv.dotProduct_mulVec_pos hx

/-- Exact Sherman–Morrison inverse covariance update for PA-LinUCB (`main.tex:471, 473`),
derived from `PaperLib.LinearAlgebra.Matrix.Woodbury` (`Matrix.sherman_morrison_inv`). -/
theorem sherman_morrison_update_inv [Fintype d] [DecidableEq d] {st : ArmState d}
    (hA : st.cov.PosDef) (x : d → ℝ) (r : ℝ) :
    (st.update x r).cov⁻¹ =
      st.cov⁻¹ -
        (1 + st.quadForm x)⁻¹ • Matrix.vecMulVec (st.cov⁻¹ *ᵥ x) (x ᵥ* st.cov⁻¹) := by
  have hunit : IsUnit st.cov := hA.isUnit
  have hden : 1 + x ⬝ᵥ (st.cov⁻¹ *ᵥ x) ≠ 0 := by
    have hnn : 0 ≤ st.quadForm x := quadForm_nonneg hA x
    linarith [show st.quadForm x = x ⬝ᵥ (st.cov⁻¹ *ᵥ x) from rfl]
  simpa only [update, quadForm] using Matrix.sherman_morrison_inv hunit hden

/-- Exact uncertainty drop identity: after updating arm `a` on context `x`, the inverse
quadratic form at any query context `y` drops by `(yᵀ Aₐ⁻¹ x)² / (1 + xᵀ Aₐ⁻¹ x)`. -/
theorem update_quadForm_eq [Fintype d] [DecidableEq d] {st : ArmState d}
    (hA : st.cov.PosDef) (x y : d → ℝ) (r : ℝ) :
    (st.update x r).quadForm y =
      st.quadForm y - (y ⬝ᵥ (st.cov⁻¹ *ᵥ x)) ^ 2 / (1 + st.quadForm x) := by
  have hinv_symm : st.cov⁻¹ᵀ = st.cov⁻¹ := isSymm_of_posDef hA.inv
  have hvec : x ᵥ* st.cov⁻¹ = st.cov⁻¹ *ᵥ x := by
    rw [← Matrix.mulVec_transpose, hinv_symm]
  have hrank1 :
      y ⬝ᵥ (Matrix.vecMulVec (st.cov⁻¹ *ᵥ x) (x ᵥ* st.cov⁻¹) *ᵥ y) =
        (y ⬝ᵥ (st.cov⁻¹ *ᵥ x)) ^ 2 := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, hvec, dotProduct_comm (st.cov⁻¹ *ᵥ x),
      sq]
  simp only [quadForm]
  rw [sherman_morrison_update_inv hA x r, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hrank1, div_eq_inv_mul]
  rfl

/-- Loewner monotonicity of PA-LinUCB exploration uncertainty: observing `(x, r)` never
increases `yᵀ Aₐ⁻¹ y` for any context `y`. -/
theorem update_quadForm_le [Fintype d] [DecidableEq d] {st : ArmState d}
    (hA : st.cov.PosDef) (x y : d → ℝ) (r : ℝ) :
    (st.update x r).quadForm y ≤ st.quadForm y := by
  rw [update_quadForm_eq hA x y r]
  have hden : 0 < 1 + st.quadForm x := by linarith [quadForm_nonneg hA x]
  have hdrop : 0 ≤ (y ⬝ᵥ (st.cov⁻¹ *ᵥ x)) ^ 2 / (1 + st.quadForm x) := by positivity
  linarith

/-- Self-context uncertainty contraction: at the observed context `x`, the inverse quadratic form
becomes `q / (1 + q) < 1`, strictly decreasing whenever `x ≠ 0`. -/
theorem update_quadForm_self [Fintype d] [DecidableEq d] {st : ArmState d}
    (hA : st.cov.PosDef) (x : d → ℝ) (r : ℝ) :
    (st.update x r).quadForm x = st.quadForm x / (1 + st.quadForm x) ∧
      (st.update x r).quadForm x < 1 := by
  have hnn : 0 ≤ st.quadForm x := quadForm_nonneg hA x
  have hden : 0 < 1 + st.quadForm x := by linarith
  have heq : (st.update x r).quadForm x = st.quadForm x / (1 + st.quadForm x) := by
    rw [update_quadForm_eq hA x x r]
    change st.quadForm x - st.quadForm x ^ 2 / (1 + st.quadForm x) =
      st.quadForm x / (1 + st.quadForm x)
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq, div_lt_one hden]
  linarith

/-- Rank-1 determinant update (`PaperLib.LinearAlgebra.Matrix.Woodbury`
`Matrix.det_add_vecMulVec`): `det(Aₐ + x xᵀ) = det(Aₐ) · (1 + xᵀ Aₐ⁻¹ x)`. -/
theorem det_update_eq [Fintype d] [DecidableEq d] {st : ArmState d}
    (hA : st.cov.PosDef) (x : d → ℝ) (r : ℝ) :
    (st.update x r).cov.det = st.cov.det * (1 + st.quadForm x) := by
  simpa only [update, quadForm] using Matrix.det_add_vecMulVec hA.isUnit x x

/-- Elliptical potential telescoping identity: along any sequence of observations starting from
a positive-definite covariance `st`,
`∑ᵢ log(1 + xᵢᵀ Aᵢ⁻¹ xᵢ) = log(det(A_final) / det(A_init))`. -/
theorem ellipticalPotential_eq_log_det_ratio [Fintype d] [DecidableEq d]
    (obs : List ((d → ℝ) × ℝ)) (st : ArmState d) (hA : st.cov.PosDef) :
    ellipticalPotential st obs =
      Real.log ((obs.foldl (fun s p ↦ s.update p.1 p.2) st).cov.det / st.cov.det) := by
  induction obs generalizing st with
  | nil =>
    have hdet : st.cov.det ≠ 0 := ne_of_gt hA.det_pos
    simp [ellipticalPotential, div_self hdet]
  | cons p ps ih =>
    have hA' : (st.update p.1 p.2).cov.PosDef := update_posDef hA p.1 p.2
    have hdet0 : 0 < st.cov.det := hA.det_pos
    have hdet1 : 0 < (st.update p.1 p.2).cov.det := hA'.det_pos
    have hdetF : 0 < (ps.foldl (fun s q ↦ s.update q.1 q.2) (st.update p.1 p.2)).cov.det := by
      have aux : ∀ (l : List ((d → ℝ) × ℝ)) (s : ArmState d),
          s.cov.PosDef → (l.foldl (fun u q ↦ u.update q.1 q.2) s).cov.PosDef := by
        intro l
        induction l with
        | nil => intro s hs; exact hs
        | cons q qs ih' => intro s hs; exact ih' (s.update q.1 q.2) (update_posDef hs q.1 q.2)
      exact (aux ps (st.update p.1 p.2) hA').det_pos
    have hfac : 0 < 1 + st.quadForm p.1 := by linarith [quadForm_nonneg hA p.1]
    simp only [ellipticalPotential, List.foldl_cons]
    rw [ih (st.update p.1 p.2) hA', ← Real.log_mul (ne_of_gt hfac) (ne_of_gt (div_pos hdetF hdet1))]
    congr 1
    rw [det_update_eq hA p.1 p.2]
    field_simp [ne_of_gt hdet0, ne_of_gt hfac]

private theorem ridgeLoss_expand [Fintype d] [DecidableEq d] (lam : ℝ)
    (obs : List ((d → ℝ) × ℝ)) (θ : d → ℝ) :
    ridgeLoss lam obs θ =
      θ ⬝ᵥ ((foldUpdates lam obs).cov *ᵥ θ) - 2 * (θ ⬝ᵥ (foldUpdates lam obs).rhs) +
        (obs.map fun p ↦ p.2 ^ 2).sum := by
  have aux : ∀ (l : List ((d → ℝ) × ℝ)) (st : ArmState d),
      (l.map fun p ↦ (θ ⬝ᵥ p.1 - p.2) ^ 2).sum +
        (θ ⬝ᵥ (st.cov *ᵥ θ) - 2 * (θ ⬝ᵥ st.rhs)) =
      θ ⬝ᵥ ((l.foldl (fun s p ↦ s.update p.1 p.2) st).cov *ᵥ θ) -
        2 * (θ ⬝ᵥ (l.foldl (fun s p ↦ s.update p.1 p.2) st).rhs) +
        (l.map fun p ↦ p.2 ^ 2).sum := by
    intro l
    induction l with
    | nil =>
      intro st
      simp
    | cons p ps ih =>
      intro st
      have hstep :
          (θ ⬝ᵥ p.1 - p.2) ^ 2 + (θ ⬝ᵥ (st.cov *ᵥ θ) - 2 * (θ ⬝ᵥ st.rhs)) =
            (θ ⬝ᵥ ((st.update p.1 p.2).cov *ᵥ θ) -
              2 * (θ ⬝ᵥ (st.update p.1 p.2).rhs)) + p.2 ^ 2 := by
        simp only [update, Matrix.add_mulVec, dotProduct_add, vecMulVec_mulVec_eq,
          dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm p.1 θ]
        ring
      have hih := ih (st.update p.1 p.2)
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      linarith
  have h0 : θ ⬝ᵥ ((init (d := d) lam).cov *ᵥ θ) - 2 * (θ ⬝ᵥ (init (d := d) lam).rhs) =
      lam * (θ ⬝ᵥ θ) := by
    simp [init, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmain := aux obs (init lam)
  rw [h0] at hmain
  simpa only [ridgeLoss, foldUpdates] using hmain

/-- Exact completion-of-the-square identity for the ridge-regularized objective:
`L(θ) = L(θₐ) + (θ - θₐ)ᵀ Aₐ (θ - θₐ)` (`main.tex:471-473`). -/
theorem ridgeLoss_eq_min_add_quad [Fintype d] [DecidableEq d] {lam : ℝ} (hlam : 0 < lam)
    (obs : List ((d → ℝ) × ℝ)) (θ : d → ℝ) :
    ridgeLoss lam obs θ =
      ridgeLoss lam obs (foldUpdates lam obs).theta +
        (θ - (foldUpdates lam obs).theta) ⬝ᵥ
          ((foldUpdates lam obs).cov *ᵥ (θ - (foldUpdates lam obs).theta)) := by
  set st := foldUpdates lam obs
  have hA : st.cov.PosDef := foldUpdates_posDef hlam obs
  have hsymm : st.covᵀ = st.cov := isSymm_of_posDef hA
  have hmul : st.cov *ᵥ st.theta = st.rhs := by
    simp only [theta, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv st.cov hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hcross : st.theta ⬝ᵥ (st.cov *ᵥ θ) = θ ⬝ᵥ st.rhs := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm, hmul]
  have hquad :
      (θ - st.theta) ⬝ᵥ (st.cov *ᵥ (θ - st.theta)) =
        θ ⬝ᵥ (st.cov *ᵥ θ) - 2 * (θ ⬝ᵥ st.rhs) + st.theta ⬝ᵥ st.rhs := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hmul, hcross]
    ring
  rw [ridgeLoss_expand lam obs θ, ridgeLoss_expand lam obs st.theta, hmul, hquad]
  ring

/-- Global optimality and uniqueness of `θₐ = Aₐ⁻¹ bₐ` (`main.tex:473`): `θₐ` is the unique
minimizer of the ridge-regularized squared loss. -/
theorem ridgeLoss_min [Fintype d] [DecidableEq d] {lam : ℝ} (hlam : 0 < lam)
    (obs : List ((d → ℝ) × ℝ)) (θ : d → ℝ) :
    ridgeLoss lam obs (foldUpdates lam obs).theta ≤ ridgeLoss lam obs θ ∧
      (ridgeLoss lam obs θ = ridgeLoss lam obs (foldUpdates lam obs).theta ↔
        θ = (foldUpdates lam obs).theta) := by
  set st := foldUpdates lam obs
  have hA : st.cov.PosDef := foldUpdates_posDef hlam obs
  have hex := ridgeLoss_eq_min_add_quad hlam obs θ
  have hnn : 0 ≤ (θ - st.theta) ⬝ᵥ (st.cov *ᵥ (θ - st.theta)) :=
    posDef_dotProduct_mulVec_nonneg hA (θ - st.theta)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  by_contra hne
  have hpos : 0 < (θ - st.theta) ⬝ᵥ (st.cov *ᵥ (θ - st.theta)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Optimism in the face of uncertainty (`main.tex:459`): if `Aₐ` is positive definite, `α ≥ 0`,
and the true linear parameter `θ*` lies in the `Aₐ`-confidence ellipsoid
`(θ* - θₐ)ᵀ Aₐ (θ* - θₐ) ≤ α²`, then `PA-LinUCBₐ(x) ≥ θ*ᵀ x` for every context `x`. -/
theorem ucbScore_ge_true_of_ellipsoid [Fintype d] [DecidableEq d] {st : ArmState d}
    (hA : st.cov.PosDef) {alpha : ℝ} (halpha : 0 ≤ alpha) {θStar : d → ℝ}
    (hell : (θStar - st.theta) ⬝ᵥ (st.cov *ᵥ (θStar - st.theta)) ≤ alpha ^ 2) (x : d → ℝ) :
    θStar ⬝ᵥ x ≤ st.ucbScore alpha x := by
  let u : d → ℝ := θStar - st.theta
  let v : d → ℝ := st.cov⁻¹ *ᵥ x
  have hsymm : st.covᵀ = st.cov := isSymm_of_posDef hA
  have hAv : st.cov *ᵥ v = x := by
    simp only [v, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv st.cov hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hvu : v ⬝ᵥ (st.cov *ᵥ u) = u ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm, hAv]
  have hvx : v ⬝ᵥ x = st.quadForm x := by
    rw [dotProduct_comm, quadForm]
  have hcs : (u ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ (st.cov *ᵥ u)) * st.quadForm x := by
    have hq_nonneg : ∀ t : ℝ, 0 ≤ (u + t • v) ⬝ᵥ (st.cov *ᵥ (u + t • v)) := fun t ↦
      posDef_dotProduct_mulVec_nonneg hA (u + t • v)
    have hexpand : ∀ t : ℝ,
        (u + t • v) ⬝ᵥ (st.cov *ᵥ (u + t • v)) =
          u ⬝ᵥ (st.cov *ᵥ u) + 2 * t * (u ⬝ᵥ x) + t ^ 2 * st.quadForm x := by
      intro t
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hAv, hvu, hvx]
      ring
    by_cases hq0 : st.quadForm x = 0
    · by_contra hgt
      push Not at hgt
      have hux_ne : u ⬝ᵥ x ≠ 0 := by
        intro h0
        rw [h0, hq0] at hgt
        norm_num at hgt
      let t0 : ℝ := -(u ⬝ᵥ (st.cov *ᵥ u) + 1) / (2 * (u ⬝ᵥ x))
      have hneg := hq_nonneg t0
      rw [hexpand t0, hq0] at hneg
      have h2ne : 2 * (u ⬝ᵥ x) ≠ 0 := mul_ne_zero two_ne_zero hux_ne
      have hsimp : u ⬝ᵥ (st.cov *ᵥ u) + 2 * t0 * (u ⬝ᵥ x) + t0 ^ 2 * 0 = -1 := by
        simp only [t0]
        field_simp [h2ne]
        ring
      linarith
    · have hqpos : 0 < st.quadForm x := lt_of_le_of_ne (quadForm_nonneg hA x) (Ne.symm hq0)
      have hmin := hq_nonneg (-(u ⬝ᵥ x) / st.quadForm x)
      rw [hexpand] at hmin
      have hmul_pos := mul_nonneg hmin hqpos.le
      have halg :
          (u ⬝ᵥ (st.cov *ᵥ u) + 2 * (-(u ⬝ᵥ x) / st.quadForm x) * (u ⬝ᵥ x) +
            (-(u ⬝ᵥ x) / st.quadForm x) ^ 2 * st.quadForm x) * st.quadForm x =
            (u ⬝ᵥ (st.cov *ᵥ u)) * st.quadForm x - (u ⬝ᵥ x) ^ 2 := by
        field_simp [ne_of_gt hqpos]
        ring
      linarith
  have hsq : (u ⬝ᵥ x) ^ 2 ≤ (alpha * Real.sqrt (st.quadForm x)) ^ 2 := by
    have hqnn : 0 ≤ st.quadForm x := quadForm_nonneg hA x
    calc (u ⬝ᵥ x) ^ 2
        ≤ (u ⬝ᵥ (st.cov *ᵥ u)) * st.quadForm x := hcs
      _ ≤ alpha ^ 2 * st.quadForm x := mul_le_mul_of_nonneg_right hell hqnn
      _ = (alpha * Real.sqrt (st.quadForm x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hqnn]
  have hbound : u ⬝ᵥ x ≤ alpha * Real.sqrt (st.quadForm x) := by
    have hrhs : 0 ≤ alpha * Real.sqrt (st.quadForm x) := by positivity
    nlinarith [sq_nonneg (alpha * Real.sqrt (st.quadForm x) - u ⬝ᵥ x)]
  have hsplit : θStar ⬝ᵥ x = st.theta ⬝ᵥ x + u ⬝ᵥ x := by
    simp only [u, sub_dotProduct]
    ring
  simp only [ucbScore]
  linarith

end ArmState

/-- Multi-arm PA-LinUCB agent maintaining an `ArmState d` per generalization strategy
`a : Arm` (`main.tex:449-480`). -/
@[ext]
structure PALinUCBAgent (Arm d : Type*) where
  /-- Per-arm regularized covariance and weighted reward vector `(Aₐ, bₐ)`. -/
  arms : Arm → ArmState d
  /-- Exploration parameter `α` (set to `1.0` in `main.tex:563`). -/
  alpha : ℝ

namespace PALinUCBAgent

variable {Arm d : Type*}

/-- Initialize all arms to `(λ I, 0)` with exploration parameter `α`. -/
def init [DecidableEq d] (lam alpha : ℝ) : PALinUCBAgent Arm d where
  arms := fun _ ↦ ArmState.init lam
  alpha := alpha

/-- PA-LinUCB score `PA-LinUCBₐ(x)` for arm `a` at context `x` (Equation (3), `main.tex:459`). -/
noncomputable def score [Fintype d] [DecidableEq d] (ag : PALinUCBAgent Arm d) (a : Arm)
    (x : d → ℝ) : ℝ :=
  (ag.arms a).ucbScore ag.alpha x

/-- Arm selection rule `aₜ = argmax_{a ∈ A} PA-LinUCBₐ(xₜ)` (Equation (4), `main.tex:465`). -/
noncomputable def selectArm [Fintype Arm] [Nonempty Arm] [Fintype d] [DecidableEq d]
    (ag : PALinUCBAgent Arm d) (x : d → ℝ) : Arm :=
  (Finset.exists_max_image Finset.univ (fun a ↦ ag.score a x) Finset.univ_nonempty).choose

/-- Optimality of `selectArm`: no arm has strictly larger PA-LinUCB score at `x`
(`main.tex:465`). -/
theorem selectArm_spec [Fintype Arm] [Nonempty Arm] [Fintype d] [DecidableEq d]
    (ag : PALinUCBAgent Arm d) (x : d → ℝ) (a : Arm) :
    ag.score a x ≤ ag.score (ag.selectArm x) x :=
  (Finset.exists_max_image Finset.univ (fun b ↦ ag.score b x)
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

/-- Update only the selected arm `a` with observation `(x, r)` (`main.tex:471-473`). -/
def updateArm [DecidableEq Arm] (ag : PALinUCBAgent Arm d) (a : Arm) (x : d → ℝ) (r : ℝ) :
    PALinUCBAgent Arm d where
  arms := fun b ↦ if b = a then (ag.arms a).update x r else ag.arms b
  alpha := ag.alpha

/-- All initialized arms have positive-definite covariance when `λ > 0`. -/
theorem init_posDef [DecidableEq d] {lam : ℝ} (hlam : 0 < lam) (alpha : ℝ)
    (a : Arm) : ((init (Arm := Arm) (d := d) lam alpha).arms a).cov.PosDef :=
  ArmState.init_posDef hlam

/-- Updating a selected arm preserves positive definiteness of every arm's covariance matrix. -/
theorem updateArm_posDef [DecidableEq Arm] {ag : PALinUCBAgent Arm d}
    (hpd : ∀ b, (ag.arms b).cov.PosDef) (a : Arm) (x : d → ℝ) (r : ℝ) (b : Arm) :
    ((ag.updateArm a x r).arms b).cov.PosDef := by
  simp only [updateArm]
  by_cases hba : b = a
  · simp only [hba, ↓reduceIte]
    exact ArmState.update_posDef (hpd a) x r
  · simp only [hba, ↓reduceIte]
    exact hpd b

/-- The selected arm `a` is updated via `ArmState.update`. -/
@[simp]
theorem updateArm_self [DecidableEq Arm] (ag : PALinUCBAgent Arm d) (a : Arm) (x : d → ℝ)
    (r : ℝ) : (ag.updateArm a x r).arms a = (ag.arms a).update x r := by
  change (if a = a then (ag.arms a).update x r else ag.arms a) = (ag.arms a).update x r
  simp

/-- Unselected arms retain their exact covariance and reward vectors. -/
theorem updateArm_of_ne [DecidableEq Arm] (ag : PALinUCBAgent Arm d) {a b : Arm} (hne : b ≠ a)
    (x : d → ℝ) (r : ℝ) : (ag.updateArm a x r).arms b = ag.arms b := by
  change (if b = a then (ag.arms a).update x r else ag.arms b) = ag.arms b
  simp [hne]

end PALinUCBAgent

end Papers.arxiv_2604_21688
