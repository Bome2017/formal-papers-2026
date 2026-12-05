module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhyun Jeong, Sangmok Shin, Seungnyun
   Kim, Jiao Wu, Byonghyo Shim, "Large Multimodal Model-Based Environment-Aware Mobility
   Management", arXiv:2607.09795 (v1), https://arxiv.org/abs/2607.09795. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.WithBot
public import Papers.arxiv_2607_09795.ChannelModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Camera Blockage Geometry and Dynamic Programming Handover Optimization

This module formalizes the camera coordinate transformation, perspective image-plane projection,
forward-hemisphere 2D bounding-box obstacle blockage geometry, handover interruption and effective
channel capacity, and the dynamic programming (DP) Bellman recurrence, concrete reverse argmax
backtracking, and global optimality theorems for proactive handover decision optimization under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_09795.cameraRotMatrix`: $3 \times 3$ camera matrix $\mathbf{R}$, proved
  orthogonal (`cameraRotMatrix_mem_orthogonalGroup`) with $\det \mathbf{R} = -1$ and
  $-\mathbf{R} \in \mathrm{SO}(3)$.
* `Papers.arxiv_2607_09795.cameraRelVec`, `cameraImageCoords`, `cameraImageCoords_mul_depth`,
  `ObstacleBox`, `inObstacleBox`, `isBlockedByObstacle`,
  `not_isBlockedByObstacle_of_nonpos_depth`, `losIndicator`, `losIndicator_empty`,
  `losIndicator_mono`, `losIndicator_of_nonpos_depth`: perspective projection and forward-depth
  2D bounding-box LoS blockage indicator.
* `Papers.arxiv_2607_09795.handoverIndicator`, `handoverCostCoeff`, `effectiveCapacity`,
  `effectiveCapacity_two_phase`, `effectiveTransitionRate`: handover interruption and two-phase
  weighted-time effective capacity.
* `Papers.arxiv_2607_09795.stepScore`, `dpValue`, `dpOptimalValue`, `dpTerminalArgmax`,
  `dpPrevArgmax`, `dpBacktrack`, `dpBacktrack_terminal`, `dpBacktrack_step`,
  `dpBacktrack_feasible_and_eq_optimal`, `dpBacktrack_maximizes_seqScore`,
  `proactiveHandoverSchedule`, `proactiveHandoverSchedule_solves_problemP`: Bellman DP table,
  concrete reverse-chronological argmax schedule, and global optimality over QoS-feasible
  handover trajectories.

## Source correspondence

* Section II-B and Section II-D: effective handover capacity and proactive handover problem
  $\mathscr{P}$.
* Section III-C and Section III-D (Eq. (25)): 2D bounding-box blockage geometry, camera matrix
  $\mathbf{R}$, Bellman recurrence, and reverse-chronological argmax trajectory retrieval.
  See `README.md` (Formalization Notes) for mathematical conventions and adjustments.
-/

public section

namespace Papers.arxiv_2607_09795

open scoped Matrix

/-! ### Camera coordinate transformation and blockage geometry -/

/-- Camera coordinate transformation matrix $\mathbf{R}(\theta, \phi) \in \mathbb{R}^{3 \times 3}$
for camera yaw angle $\theta$ and pitch angle $\phi$. -/
noncomputable def cameraRotMatrix (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.sin θ, -Real.cos θ, 0],
              ![-Real.sin φ * Real.cos θ, -Real.sin φ * Real.sin θ, Real.cos φ],
              ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, Real.sin φ]]

theorem cameraRotMatrix_def (θ φ : ℝ) : cameraRotMatrix θ φ =
    Matrix.of ![![Real.sin θ, -Real.cos θ, 0],
                ![-Real.sin φ * Real.cos θ, -Real.sin φ * Real.sin θ, Real.cos φ],
                ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, Real.sin φ]] := by rfl

/-- Columns of `cameraRotMatrix θ φ` are orthonormal:
$\mathbf{R}(\theta, \phi)^{\mathrm{T}} \mathbf{R}(\theta, \phi) = \mathbf{I}_3$. -/
theorem cameraRotMatrix_transpose_mul_self (θ φ : ℝ) :
    (cameraRotMatrix θ φ)ᵀ * cameraRotMatrix θ φ = 1 := by
  ext i j
  have hθ : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hφ : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  fin_cases i <;> fin_cases j <;>
    simp [cameraRotMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
    simp only [hθ, hφ] <;> ring

/-- `cameraRotMatrix θ φ` belongs to the 3D orthogonal group $\mathrm{O}(3)$. -/
theorem cameraRotMatrix_mem_orthogonalGroup (θ φ : ℝ) :
    cameraRotMatrix θ φ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; exact cameraRotMatrix_transpose_mul_self θ φ

/-- Rows of `cameraRotMatrix θ φ` are orthonormal:
$\mathbf{R}(\theta, \phi) \mathbf{R}(\theta, \phi)^{\mathrm{T}} = \mathbf{I}_3$. -/
theorem cameraRotMatrix_mul_transpose_self (θ φ : ℝ) :
    cameraRotMatrix θ φ * (cameraRotMatrix θ φ)ᵀ = 1 := by
  rw [← Matrix.mem_orthogonalGroup_iff]; exact cameraRotMatrix_mem_orthogonalGroup θ φ

/-- Because its `(right, up, depth)` camera axes form a left-handed orthonormal frame,
`cameraRotMatrix θ φ` has determinant $-1$. -/
theorem cameraRotMatrix_det (θ φ : ℝ) : (cameraRotMatrix θ φ).det = -1 := by
  have hθ : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hφ : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  rw [Matrix.det_fin_three]; simp [cameraRotMatrix]; ring_nf; simp only [hθ, hφ]; ring

/-- `cameraRotMatrix θ φ` has determinant $-1$, hence does not belong to $\mathrm{SO}(3)$. -/
theorem cameraRotMatrix_notMem_specialOrthogonalGroup (θ φ : ℝ) :
    cameraRotMatrix θ φ ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, cameraRotMatrix_det]; intro h; linarith [h.2]

/-- Negating `cameraRotMatrix θ φ` reverses parity in $\mathbb{R}^3$ and lies in
$\mathrm{SO}(3)$. -/
theorem neg_cameraRotMatrix_mem_specialOrthogonalGroup (θ φ : ℝ) :
    -cameraRotMatrix θ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff',
    Matrix.transpose_neg, neg_mul_neg, Matrix.det_neg, Fintype.card_fin, cameraRotMatrix_det]
  exact ⟨cameraRotMatrix_transpose_mul_self θ φ, by norm_num⟩

/-- Relative UE position $[x_r, y_r, z_r]^{\mathrm{T}} =
\mathbf{R}(\theta, \phi)(\mathbf{p}_{\mathrm{ue}} - \mathbf{p}_{\mathrm{sbs}})$. -/
noncomputable def cameraRelVec (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  cameraRotMatrix θ φ *ᵥ (pUE - pSBS).ofLp

theorem cameraRelVec_def (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    cameraRelVec θ φ pUE pSBS = cameraRotMatrix θ φ *ᵥ (pUE - pSBS).ofLp := by rfl

/-- Orthogonality of `cameraRotMatrix` preserves squared Euclidean distance:
$x_r^2 + y_r^2 + z_r^2 = \Vert \mathbf{p}_{\mathrm{ue}} - \mathbf{p}_{\mathrm{sbs}} \Vert_2^2$. -/
theorem cameraRelVec_sum_sq (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, (cameraRelVec θ φ pUE pSBS i) ^ 2) = ‖pUE - pSBS‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hdot : (cameraRelVec θ φ pUE pSBS) ⬝ᵥ (cameraRelVec θ φ pUE pSBS) =
      (pUE - pSBS).ofLp ⬝ᵥ (pUE - pSBS).ofLp := by
    rw [cameraRelVec_def, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      cameraRotMatrix_transpose_mul_self, Matrix.vecMul_one]
  simpa only [dotProduct, sq] using hdot

/-- Normalized perspective image-plane coordinates $(\bar{x}_{\mathrm{ue}},
\bar{y}_{\mathrm{ue}}) = (x_r / z_r, y_r / z_r)$ of the UE in the SBS camera frame. -/
noncomputable def cameraImageCoords (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (cameraRelVec θ φ pUE pSBS 0 / cameraRelVec θ φ pUE pSBS 2,
   cameraRelVec θ φ pUE pSBS 1 / cameraRelVec θ φ pUE pSBS 2)

theorem cameraImageCoords_def (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    cameraImageCoords θ φ pUE pSBS =
      (cameraRelVec θ φ pUE pSBS 0 / cameraRelVec θ φ pUE pSBS 2,
       cameraRelVec θ φ pUE pSBS 1 / cameraRelVec θ φ pUE pSBS 2) := by rfl

@[simp] theorem cameraImageCoords_fst (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    (cameraImageCoords θ φ pUE pSBS).1 =
      cameraRelVec θ φ pUE pSBS 0 / cameraRelVec θ φ pUE pSBS 2 := by rfl

@[simp] theorem cameraImageCoords_snd (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    (cameraImageCoords θ φ pUE pSBS).2 =
      cameraRelVec θ φ pUE pSBS 1 / cameraRelVec θ φ pUE pSBS 2 := by rfl

/-- When $z_r > 0$, multiplying `cameraImageCoords` by $z_r$ recovers $(x_r, y_r)$. -/
theorem cameraImageCoords_mul_depth {θ φ : ℝ} {pUE pSBS : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 < cameraRelVec θ φ pUE pSBS 2) :
    (cameraImageCoords θ φ pUE pSBS).1 * cameraRelVec θ φ pUE pSBS 2 =
      cameraRelVec θ φ pUE pSBS 0 ∧
    (cameraImageCoords θ φ pUE pSBS).2 * cameraRelVec θ φ pUE pSBS 2 =
      cameraRelVec θ φ pUE pSBS 1 := by
  rw [cameraImageCoords_fst, cameraImageCoords_snd]
  exact ⟨div_mul_cancel₀ _ hz.ne', div_mul_cancel₀ _ hz.ne'⟩

/-- Camera-frame bounding-box parameters $(x_{\mathrm{obs}}, y_{\mathrm{obs}}, d_{\mathrm{obs}},
w_{\mathrm{obs}}, h_{\mathrm{obs}})$ of an obstacle near an SBS. -/
@[ext]
structure ObstacleBox where
  /-- Horizontal image centroid coordinate $x_{\mathrm{obs}}$. -/
  xObs : ℝ
  /-- Vertical image centroid coordinate $y_{\mathrm{obs}}$. -/
  yObs : ℝ
  /-- Obstacle centroid depth $d_{\mathrm{obs}}$ from the SBS. -/
  dObs : ℝ
  /-- Image-plane bounding-box width $w_{\mathrm{obs}}$. -/
  wObs : ℝ
  /-- Image-plane bounding-box height $h_{\mathrm{obs}}$. -/
  hObs : ℝ

/-- Membership of `uv` in the closed rectangular bounding box $[x_{\mathrm{obs}} -
w_{\mathrm{obs}} / 2, x_{\mathrm{obs}} + w_{\mathrm{obs}} / 2] \times [y_{\mathrm{obs}} -
h_{\mathrm{obs}} / 2, y_{\mathrm{obs}} + h_{\mathrm{obs}} / 2]$. -/
def inObstacleBox (obs : ObstacleBox) (uv : ℝ × ℝ) : Prop :=
  obs.xObs - obs.wObs / 2 ≤ uv.1 ∧ uv.1 ≤ obs.xObs + obs.wObs / 2 ∧
    obs.yObs - obs.hObs / 2 ≤ uv.2 ∧ uv.2 ≤ obs.yObs + obs.hObs / 2

@[simp] theorem inObstacleBox_iff (obs : ObstacleBox) (uv : ℝ × ℝ) :
    inObstacleBox obs uv ↔ obs.xObs - obs.wObs / 2 ≤ uv.1 ∧ uv.1 ≤ obs.xObs + obs.wObs / 2 ∧
      obs.yObs - obs.hObs / 2 ≤ uv.2 ∧ uv.2 ≤ obs.yObs + obs.hObs / 2 := by rfl

/-- An obstacle blocks the UE-SBS LoS path when the UE lies in the forward camera hemisphere
($z_r > 0$), its projected image coordinates fall inside `obs`, and $d_{\mathrm{obs}} <
\Vert \mathbf{p}_{\mathrm{ue}} - \mathbf{p}_{\mathrm{sbs}} \Vert_2$. -/
def isBlockedByObstacle (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3))
    (obs : ObstacleBox) : Prop :=
  0 < cameraRelVec θ φ pUE pSBS 2 ∧
    inObstacleBox obs (cameraImageCoords θ φ pUE pSBS) ∧
    obs.dObs < ‖pUE - pSBS‖

@[simp] theorem isBlockedByObstacle_iff (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3))
    (obs : ObstacleBox) : isBlockedByObstacle θ φ pUE pSBS obs ↔
      0 < cameraRelVec θ φ pUE pSBS 2 ∧ inObstacleBox obs (cameraImageCoords θ φ pUE pSBS) ∧
        obs.dObs < ‖pUE - pSBS‖ := by rfl

/-- UEs at $90^\circ$ off-axis ($z_r = 0$) or in the rear camera hemisphere ($z_r < 0$) never
trigger a forward camera-frame obstacle blockage. -/
theorem not_isBlockedByObstacle_of_nonpos_depth {θ φ : ℝ}
    {pUE pSBS : EuclideanSpace ℝ (Fin 3)} (hz : cameraRelVec θ φ pUE pSBS 2 ≤ 0)
    (obs : ObstacleBox) : ¬ isBlockedByObstacle θ φ pUE pSBS obs := by
  rw [isBlockedByObstacle_iff]; intro h; linarith [h.1]

/-- Boolean LoS visibility indicator $c_{\mathrm{los}}$: `true` when no obstacle in `obstacles`
blocks the LoS link, and `false` otherwise. -/
noncomputable def losIndicator (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3))
    (obstacles : Finset ObstacleBox) : Bool :=
  @decide (¬ ∃ obs ∈ obstacles, isBlockedByObstacle θ φ pUE pSBS obs) (Classical.propDecidable _)

@[simp] theorem losIndicator_eq_true_iff (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3))
    (obstacles : Finset ObstacleBox) : losIndicator θ φ pUE pSBS obstacles = true ↔
      ∀ obs ∈ obstacles, ¬ isBlockedByObstacle θ φ pUE pSBS obs := by
  simp only [losIndicator, decide_eq_true_eq, not_exists, not_and]

@[simp] theorem losIndicator_eq_false_iff (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3))
    (obstacles : Finset ObstacleBox) : losIndicator θ φ pUE pSBS obstacles = false ↔
      ∃ obs ∈ obstacles, isBlockedByObstacle θ φ pUE pSBS obs := by
  simp only [losIndicator, decide_eq_false_iff_not, not_not]

/-- When there are zero obstacles, the LoS link is unblocked (`losIndicator = true`). -/
@[simp] theorem losIndicator_empty (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3)) :
    losIndicator θ φ pUE pSBS ∅ = true := by rw [losIndicator_eq_true_iff]; simp

/-- `losIndicator` is antitone with respect to obstacle-set inclusion. -/
theorem losIndicator_mono (θ φ : ℝ) (pUE pSBS : EuclideanSpace ℝ (Fin 3))
    {obstacles₁ obstacles₂ : Finset ObstacleBox} (hsub : obstacles₁ ⊆ obstacles₂) :
    losIndicator θ φ pUE pSBS obstacles₂ ≤ losIndicator θ φ pUE pSBS obstacles₁ := by
  cases h₂ : losIndicator θ φ pUE pSBS obstacles₂
  · exact Bool.false_le _
  · rw [losIndicator_eq_true_iff] at h₂
    rw [(losIndicator_eq_true_iff θ φ pUE pSBS obstacles₁).mpr fun obs hobs ↦ h₂ obs (hsub hobs)]

/-- When $z_r \le 0$, no forward camera-frame obstacle box blocks the link. -/
theorem losIndicator_of_nonpos_depth {θ φ : ℝ} {pUE pSBS : EuclideanSpace ℝ (Fin 3)}
    (hz : cameraRelVec θ φ pUE pSBS 2 ≤ 0) (obstacles : Finset ObstacleBox) :
    losIndicator θ φ pUE pSBS obstacles = true := by
  rw [losIndicator_eq_true_iff]; exact fun obs _ ↦ not_isBlockedByObstacle_of_nonpos_depth hz obs

/-! ### Handover interruption and effective channel capacity -/

/-- Binary handover indicator $\mathbbm{1}_{\mathrm{ho}}(m_{\mathrm{prev}}, m_{\mathrm{curr}})
\in \{0, 1\}$, equal to $1$ if $m_{\mathrm{prev}} \neq m_{\mathrm{curr}}$ and $0$ otherwise. -/
def handoverIndicator {M : ℕ} (mPrev mCurr : Fin M) : ℝ := if mPrev ≠ mCurr then 1 else 0

theorem handoverIndicator_def {M : ℕ} (mPrev mCurr : Fin M) :
    handoverIndicator mPrev mCurr = if mPrev ≠ mCurr then 1 else 0 := by rfl

@[simp] theorem handoverIndicator_self {M : ℕ} (m : Fin M) :
    handoverIndicator m m = 0 := by simp [handoverIndicator]

theorem handoverIndicator_of_ne {M : ℕ} {mPrev mCurr : Fin M} (hne : mPrev ≠ mCurr) :
    handoverIndicator mPrev mCurr = 1 := by simp [handoverIndicator, hne]

theorem handoverIndicator_nonneg {M : ℕ} (mPrev mCurr : Fin M) :
    0 ≤ handoverIndicator mPrev mCurr := by rw [handoverIndicator_def]; split_ifs <;> norm_num

theorem handoverIndicator_le_one {M : ℕ} (mPrev mCurr : Fin M) :
    handoverIndicator mPrev mCurr ≤ 1 := by rw [handoverIndicator_def]; split_ifs <;> norm_num

/-- Handover cost coefficient $\mu = \tau_{\mathrm{ho}} / (\tau_s - \tau_{\mathrm{ce}})$. -/
noncomputable def handoverCostCoeff (τs τce τho : ℝ) : ℝ := τho / (τs - τce)

theorem handoverCostCoeff_def (τs τce τho : ℝ) :
    handoverCostCoeff τs τce τho = τho / (τs - τce) := by rfl

/-- Effective single-slot channel capacity $R_{\mathrm{eff}} = \frac{\tau_s - \tau_{\mathrm{ce}}}
{\tau_s}(1 - \mu \, \mathbbm{1}_{\mathrm{ho}}(m_{\mathrm{prev}}, m_{\mathrm{curr}}))
R_{\mathrm{curr}}$. -/
noncomputable def effectiveCapacity {M : ℕ} (τs τce τho rCurr : ℝ) (mPrev mCurr : Fin M) : ℝ :=
  (τs - τce) / τs * (1 - handoverCostCoeff τs τce τho * handoverIndicator mPrev mCurr) * rCurr

theorem effectiveCapacity_def {M : ℕ} (τs τce τho rCurr : ℝ) (mPrev mCurr : Fin M) :
    effectiveCapacity τs τce τho rCurr mPrev mCurr = (τs - τce) / τs *
      (1 - handoverCostCoeff τs τce τho * handoverIndicator mPrev mCurr) * rCurr := by rfl

@[simp] theorem effectiveCapacity_self {M : ℕ} (τs τce τho rCurr : ℝ) (m : Fin M) :
    effectiveCapacity τs τce τho rCurr m m = (τs - τce) / τs * rCurr := by
  simp [effectiveCapacity]

/-- Equivalence between `effectiveCapacity` and the two-phase weighted-time decomposition
$\frac{1}{\tau_s}\bigl(\tau_{\mathrm{ho}} R_{\mathrm{curr}} (1 - \mathbbm{1}_{\mathrm{ho}}) +
(\tau_s - \tau_{\mathrm{ho}} - \tau_{\mathrm{ce}}) R_{\mathrm{curr}}\bigr)$. -/
theorem effectiveCapacity_two_phase {M : ℕ} {τs τce τho rCurr : ℝ}
    (hτs : τs ≠ 0) (hτ : τs - τce ≠ 0) (mPrev mCurr : Fin M) :
    effectiveCapacity τs τce τho rCurr mPrev mCurr =
      (τho * rCurr * (1 - handoverIndicator mPrev mCurr) +
        (τs - τho - τce) * rCurr) / τs := by
  rw [effectiveCapacity_def, handoverCostCoeff_def]; field_simp [hτs, hτ]; ring

/-! ### Proactive handover optimization and dynamic programming -/

/-- QoS-compliant single-step score in `WithBot ℝ`: `(R_eff mPrev mCurr : WithBot ℝ)` when
`R_min mPrev mCurr ≤ R_eff mPrev mCurr`, and `⊥` (`-∞`) otherwise. -/
noncomputable def stepScore {M : ℕ} (R_eff R_min : Fin M → Fin M → ℝ)
    (mPrev mCurr : Fin M) : WithBot ℝ :=
  if R_min mPrev mCurr ≤ R_eff mPrev mCurr then (R_eff mPrev mCurr : WithBot ℝ) else ⊥

theorem stepScore_def {M : ℕ} (R_eff R_min : Fin M → Fin M → ℝ) (mPrev mCurr : Fin M) :
    stepScore R_eff R_min mPrev mCurr =
      if R_min mPrev mCurr ≤ R_eff mPrev mCurr then (R_eff mPrev mCurr : WithBot ℝ) else ⊥ := by
  rfl

theorem stepScore_of_le {M : ℕ} {R_eff R_min : Fin M → Fin M → ℝ} {mPrev mCurr : Fin M}
    (h : R_min mPrev mCurr ≤ R_eff mPrev mCurr) :
    stepScore R_eff R_min mPrev mCurr = (R_eff mPrev mCurr : WithBot ℝ) := by
  rw [stepScore_def]; exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

theorem stepScore_of_lt {M : ℕ} {R_eff R_min : Fin M → Fin M → ℝ} {mPrev mCurr : Fin M}
    (h : R_eff mPrev mCurr < R_min mPrev mCurr) : stepScore R_eff R_min mPrev mCurr = ⊥ := by
  rw [stepScore_def]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le_of_gt h)

@[simp] theorem stepScore_ne_bot_iff {M : ℕ} (R_eff R_min : Fin M → Fin M → ℝ)
    (mPrev mCurr : Fin M) :
    stepScore R_eff R_min mPrev mCurr ≠ ⊥ ↔ R_min mPrev mCurr ≤ R_eff mPrev mCurr := by
  rw [stepScore_def]; split_ifs with h <;> simp [h]

/-- Dynamic programming value table $g(T + t, m)$ giving the maximum cumulative effective
capacity over relative slots $0, \dots, t$ ending at SBS $m$ from initial SBS `mInit`. -/
noncomputable def dpValue (M : ℕ) [NeZero M] (R_eff R_min : ℕ → Fin M → Fin M → ℝ)
    (mInit : Fin M) : ℕ → Fin M → WithBot ℝ
  | 0, m => stepScore (R_eff 0) (R_min 0) mInit m
  | t + 1, m => Finset.univ.sup fun mPrev ↦
      dpValue M R_eff R_min mInit t mPrev + stepScore (R_eff (t + 1)) (R_min (t + 1)) mPrev m

@[simp] theorem dpValue_zero (M : ℕ) [NeZero M] (R_eff R_min : ℕ → Fin M → Fin M → ℝ)
    (mInit m : Fin M) :
    dpValue M R_eff R_min mInit 0 m = stepScore (R_eff 0) (R_min 0) mInit m := by rfl

/-- Bellman recurrence decomposing the DP value table at slot $t + 1$ in terms of slot $t$. -/
@[simp] theorem dpValue_recurrence (M : ℕ) [NeZero M] (R_eff R_min : ℕ → Fin M → Fin M → ℝ)
    (mInit : Fin M) (t : ℕ) (m : Fin M) : dpValue M R_eff R_min mInit (t + 1) m =
      Finset.univ.sup fun mPrev ↦ dpValue M R_eff R_min mInit t mPrev +
        stepScore (R_eff (t + 1)) (R_min (t + 1)) mPrev m := by rfl

/-- Previous serving SBS at relative slot `k` along trajectory `seq` from initial SBS `mInit`. -/
def prevSBS {M : ℕ} (mInit : Fin M) (seq : ℕ → Fin M) : ℕ → Fin M
  | 0 => mInit
  | k + 1 => seq k

@[simp] theorem prevSBS_zero {M : ℕ} (mInit : Fin M) (seq : ℕ → Fin M) :
    prevSBS mInit seq 0 = mInit := by rfl

@[simp] theorem prevSBS_succ {M : ℕ} (mInit : Fin M) (seq : ℕ → Fin M) (k : ℕ) :
    prevSBS mInit seq (k + 1) = seq k := by rfl

/-- Cumulative effective capacity achieved by `seq` over relative slots $0, \dots, t$. -/
noncomputable def seqScore {M : ℕ} (R_eff : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M)
    (seq : ℕ → Fin M) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), R_eff k (prevSBS mInit seq k) (seq k)

theorem seqScore_def {M : ℕ} (R_eff : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M)
    (seq : ℕ → Fin M) (t : ℕ) : seqScore R_eff mInit seq t =
      ∑ k ∈ Finset.range (t + 1), R_eff k (prevSBS mInit seq k) (seq k) := by rfl

@[simp] theorem seqScore_zero {M : ℕ} (R_eff : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M)
    (seq : ℕ → Fin M) : seqScore R_eff mInit seq 0 = R_eff 0 mInit (seq 0) := by simp [seqScore]

theorem seqScore_succ {M : ℕ} (R_eff : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M)
    (seq : ℕ → Fin M) (t : ℕ) : seqScore R_eff mInit seq (t + 1) =
      seqScore R_eff mInit seq t + R_eff (t + 1) (seq t) (seq (t + 1)) := by
  simp [seqScore, Finset.sum_range_succ]

/-- Per-slot QoS feasibility of SBS trajectory `seq` on relative slots $0, \dots, t$. -/
def IsQoSFeasible {M : ℕ} (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M)
    (seq : ℕ → Fin M) (t : ℕ) : Prop :=
  ∀ k ≤ t, R_min k (prevSBS mInit seq k) (seq k) ≤ R_eff k (prevSBS mInit seq k) (seq k)

@[simp] theorem isQoSFeasible_iff {M : ℕ} (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M)
    (seq : ℕ → Fin M) (t : ℕ) : IsQoSFeasible R_eff R_min mInit seq t ↔ ∀ k ≤ t,
      R_min k (prevSBS mInit seq k) (seq k) ≤ R_eff k (prevSBS mInit seq k) (seq k) := by rfl

/-- Every QoS-feasible SBS sequence `seq` over slots $0, \dots, t$ has cumulative effective
capacity bounded above by `dpValue M R_eff R_min mInit t (seq t)`. -/
theorem seqScore_le_dpValue (M : ℕ) [NeZero M] (R_eff R_min : ℕ → Fin M → Fin M → ℝ)
    (mInit : Fin M) (seq : ℕ → Fin M) (t : ℕ) (hfeas : IsQoSFeasible R_eff R_min mInit seq t) :
    (seqScore R_eff mInit seq t : WithBot ℝ) ≤ dpValue M R_eff R_min mInit t (seq t) := by
  induction t with
  | zero =>
    have h0 : R_min 0 mInit (seq 0) ≤ R_eff 0 mInit (seq 0) := hfeas 0 (le_refl 0)
    rw [seqScore_zero, dpValue_zero, stepScore_of_le h0]
  | succ t ih =>
    have hlast : R_min (t + 1) (seq t) (seq (t + 1)) ≤ R_eff (t + 1) (seq t) (seq (t + 1)) :=
      hfeas (t + 1) (le_refl (t + 1))
    rw [seqScore_succ, WithBot.coe_add, dpValue_recurrence]
    refine le_trans ?_ (Finset.le_sup (f := fun mPrev ↦ dpValue M R_eff R_min mInit t mPrev +
      stepScore (R_eff (t + 1)) (R_min (t + 1)) mPrev (seq (t + 1))) (Finset.mem_univ (seq t)))
    rw [stepScore_of_le hlast]
    exact add_le_add (ih fun k hk ↦ hfeas k (Nat.le_succ_of_le hk)) le_rfl

/-- Terminal-state maximization $\max_{m \in \mathcal{M}} g(T + t, m)$ over all SBSs. -/
noncomputable def dpOptimalValue (M : ℕ) [NeZero M] (R_eff R_min : ℕ → Fin M → Fin M → ℝ)
    (mInit : Fin M) (t : ℕ) : WithBot ℝ := Finset.univ.sup (dpValue M R_eff R_min mInit t)

theorem dpOptimalValue_def (M : ℕ) [NeZero M] (R_eff R_min : ℕ → Fin M → Fin M → ℝ)
    (mInit : Fin M) (t : ℕ) : dpOptimalValue M R_eff R_min mInit t =
      Finset.univ.sup (dpValue M R_eff R_min mInit t) := by rfl

/-! ### Concrete reverse-chronological Bellman argmax trajectory -/

/-- Terminal serving SBS $\hat{m}^{(T + T_{\mathrm{p}})} \in
\arg\max_{m \in \mathcal{M}} g(T + T_{\mathrm{p}}, m)$ at horizon `Tp`. -/
noncomputable def dpTerminalArgmax (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) : Fin M :=
  (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (dpValue M R_eff R_min mInit Tp)).choose

/-- `dpTerminalArgmax` attains the terminal DP maximum `dpOptimalValue`. -/
theorem dpValue_dpTerminalArgmax (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) :
    dpValue M R_eff R_min mInit Tp (dpTerminalArgmax M R_eff R_min mInit Tp) =
      dpOptimalValue M R_eff R_min mInit Tp := by
  exact (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (dpValue M R_eff R_min mInit Tp)).choose_spec.2.symm

/-- Every candidate terminal SBS `m` has DP value bounded above by `dpTerminalArgmax`. -/
theorem le_dpTerminalArgmax (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) (m : Fin M) :
    dpValue M R_eff R_min mInit Tp m ≤
      dpValue M R_eff R_min mInit Tp (dpTerminalArgmax M R_eff R_min mInit Tp) := by
  rw [dpValue_dpTerminalArgmax, dpOptimalValue_def]; exact Finset.le_sup (Finset.mem_univ m)

/-- One-step reverse Bellman argmax $\hat{m}^{(T+k)}$ given next-slot SBS `mNext`. -/
noncomputable def dpPrevArgmax (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (k : ℕ) (mNext : Fin M) : Fin M :=
  (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun m ↦
    dpValue M R_eff R_min mInit k m + stepScore (R_eff (k + 1)) (R_min (k + 1)) m mNext)).choose

/-- `dpPrevArgmax` attains the Bellman transition maximum in `dpValue ... (k + 1) mNext`. -/
theorem dpValue_succ_eq_dpPrevArgmax (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (k : ℕ) (mNext : Fin M) :
    dpValue M R_eff R_min mInit (k + 1) mNext =
      dpValue M R_eff R_min mInit k (dpPrevArgmax M R_eff R_min mInit k mNext) +
        stepScore (R_eff (k + 1)) (R_min (k + 1))
          (dpPrevArgmax M R_eff R_min mInit k mNext) mNext := by
  rw [dpValue_recurrence]
  exact (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun m ↦
    dpValue M R_eff R_min mInit k m +
      stepScore (R_eff (k + 1)) (R_min (k + 1)) m mNext)).choose_spec.2

/-- Every candidate previous SBS `m` has Bellman transition score bounded by `dpPrevArgmax`. -/
theorem le_dpPrevArgmax (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (k : ℕ) (m mNext : Fin M) :
    dpValue M R_eff R_min mInit k m + stepScore (R_eff (k + 1)) (R_min (k + 1)) m mNext ≤
      dpValue M R_eff R_min mInit k (dpPrevArgmax M R_eff R_min mInit k mNext) +
        stepScore (R_eff (k + 1)) (R_min (k + 1))
          (dpPrevArgmax M R_eff R_min mInit k mNext) mNext := by
  rw [← dpValue_succ_eq_dpPrevArgmax, dpValue_recurrence]
  exact Finset.le_sup (f := fun mPrev ↦ dpValue M R_eff R_min mInit k mPrev +
    stepScore (R_eff (k + 1)) (R_min (k + 1)) mPrev mNext) (Finset.mem_univ m)

/-- Auxiliary reverse-chronological Bellman backtracker stepping `rem` slots backward from `mEnd`
at horizon `t`. -/
noncomputable def dpBacktrackAux (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (t : ℕ) (mEnd : Fin M) : ℕ → Fin M
  | 0 => mEnd
  | rem + 1 => dpPrevArgmax M R_eff R_min mInit (t - (rem + 1))
      (dpBacktrackAux M R_eff R_min mInit t mEnd rem)

@[simp] theorem dpBacktrackAux_zero (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (t : ℕ) (mEnd : Fin M) :
    dpBacktrackAux M R_eff R_min mInit t mEnd 0 = mEnd := by rfl

@[simp] theorem dpBacktrackAux_succ (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (t : ℕ) (mEnd : Fin M) (rem : ℕ) :
    dpBacktrackAux M R_eff R_min mInit t mEnd (rem + 1) = dpPrevArgmax M R_eff R_min mInit
      (t - (rem + 1)) (dpBacktrackAux M R_eff R_min mInit t mEnd rem) := by rfl

/-- Concrete reverse-chronological DP handover trajectory $\hat{m}^{(T:T+T_{\mathrm{p}})}$
retrieved from `dpValue`. -/
noncomputable def dpBacktrack (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) : ℕ → Fin M :=
  fun k ↦ dpBacktrackAux M R_eff R_min mInit Tp (dpTerminalArgmax M R_eff R_min mInit Tp) (Tp - k)

theorem dpBacktrack_def (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) :
    dpBacktrack M R_eff R_min mInit Tp = fun k ↦ dpBacktrackAux M R_eff R_min mInit Tp
      (dpTerminalArgmax M R_eff R_min mInit Tp) (Tp - k) := by rfl

/-- At terminal slot `Tp`, `dpBacktrack` selects `dpTerminalArgmax`. -/
@[simp] theorem dpBacktrack_terminal (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) :
    dpBacktrack M R_eff R_min mInit Tp Tp = dpTerminalArgmax M R_eff R_min mInit Tp := by
  simp [dpBacktrack]

/-- For every slot `k < Tp`, `dpBacktrack` satisfies the exact reverse-chronological Bellman
argmax recursion `dpBacktrack ... k = dpPrevArgmax ... k (dpBacktrack ... (k + 1))`. -/
theorem dpBacktrack_step (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp k : ℕ) (hk : k < Tp) :
    dpBacktrack M R_eff R_min mInit Tp k =
      dpPrevArgmax M R_eff R_min mInit k (dpBacktrack M R_eff R_min mInit Tp (k + 1)) := by
  have hsub : Tp - k = (Tp - (k + 1)) + 1 := by omega
  have hk_eq : Tp - ((Tp - (k + 1)) + 1) = k := by omega
  rw [dpBacktrack_def]; dsimp only; rw [hsub, dpBacktrackAux_succ, hk_eq]

private theorem bellman_step_achieves_dpValue (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) (seq : ℕ → Fin M)
    (hStep : ∀ k < Tp, dpValue M R_eff R_min mInit (k + 1) (seq (k + 1)) =
      dpValue M R_eff R_min mInit k (seq k) +
        stepScore (R_eff (k + 1)) (R_min (k + 1)) (seq k) (seq (k + 1))) :
    ∀ t ≤ Tp, dpValue M R_eff R_min mInit t (seq t) ≠ ⊥ → IsQoSFeasible R_eff R_min mInit seq t ∧
      (seqScore R_eff mInit seq t : WithBot ℝ) = dpValue M R_eff R_min mInit t (seq t) := by
  intro t ht; induction t with
  | zero =>
    intro h0_ne; rw [dpValue_zero] at h0_ne
    have h0 := (stepScore_ne_bot_iff _ _ _ _).mp h0_ne
    refine ⟨fun k hk ↦ ?_, by rw [seqScore_zero, dpValue_zero, stepScore_of_le h0]⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk; exact h0
  | succ t ih =>
    intro hsucc_ne
    have hstep_t := hStep t (Nat.lt_of_succ_le ht)
    rw [hstep_t] at hsucc_ne
    have hnb : dpValue M R_eff R_min mInit t (seq t) ≠ ⊥ ∧
        stepScore (R_eff (t + 1)) (R_min (t + 1)) (seq t) (seq (t + 1)) ≠ ⊥ := by
      rwa [Ne, WithBot.add_eq_bot, not_or] at hsucc_ne
    have hlast := (stepScore_ne_bot_iff _ _ _ _).mp hnb.2
    obtain ⟨hfeas_t, hscore_t⟩ := ih (Nat.le_of_succ_le ht) hnb.1
    refine ⟨fun k hk ↦ ?_, by
      rw [seqScore_succ, WithBot.coe_add, hscore_t, hstep_t, stepScore_of_le hlast]⟩
    rcases Nat.of_le_succ hk with hkt | rfl
    · exact hfeas_t k hkt
    · exact hlast

/-- Whenever `dpValue M R_eff R_min mInit t m ≠ ⊥`, there exists a QoS-feasible SBS trajectory
`seq` ending at `seq t = m` whose cumulative effective capacity equals `dpValue`. -/
theorem exists_seq_achieving_dpValue (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (t : ℕ) (m : Fin M)
    (hne : dpValue M R_eff R_min mInit t m ≠ ⊥) :
    ∃ seq : ℕ → Fin M, seq t = m ∧ IsQoSFeasible R_eff R_min mInit seq t ∧
      (seqScore R_eff mInit seq t : WithBot ℝ) = dpValue M R_eff R_min mInit t m := by
  let seq : ℕ → Fin M := fun k ↦ dpBacktrackAux M R_eff R_min mInit t m (t - k)
  have hEnd : seq t = m := by simp [seq]
  have hStep : ∀ k < t, dpValue M R_eff R_min mInit (k + 1) (seq (k + 1)) =
      dpValue M R_eff R_min mInit k (seq k) +
        stepScore (R_eff (k + 1)) (R_min (k + 1)) (seq k) (seq (k + 1)) := by
    intro k hk
    have hsub : t - k = (t - (k + 1)) + 1 := by omega
    have hk_eq : t - ((t - (k + 1)) + 1) = k := by omega
    have hseq : seq k = dpPrevArgmax M R_eff R_min mInit k (seq (k + 1)) := by
      dsimp only [seq]; rw [hsub, dpBacktrackAux_succ, hk_eq]
    rw [hseq, dpValue_succ_eq_dpPrevArgmax]
  obtain ⟨hfeas, hscore⟩ :=
    bellman_step_achieves_dpValue M R_eff R_min mInit t seq hStep t (le_refl t) (hEnd.symm ▸ hne)
  exact ⟨seq, hEnd, hfeas, hEnd ▸ hscore⟩

/-- Any trajectory `seq` retrieved by reverse-chronological Bellman argmax backtracking is
QoS-feasible and globally optimal whenever `dpOptimalValue ≠ ⊥`. -/
theorem dpBacktrack_achieves_optimal (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ) (seq : ℕ → Fin M)
    (hTerm : dpOptimalValue M R_eff R_min mInit Tp = dpValue M R_eff R_min mInit Tp (seq Tp))
    (hStep : ∀ k < Tp, dpValue M R_eff R_min mInit (k + 1) (seq (k + 1)) =
      dpValue M R_eff R_min mInit k (seq k) +
        stepScore (R_eff (k + 1)) (R_min (k + 1)) (seq k) (seq (k + 1)))
    (hne : dpOptimalValue M R_eff R_min mInit Tp ≠ ⊥) :
    IsQoSFeasible R_eff R_min mInit seq Tp ∧
      (seqScore R_eff mInit seq Tp : WithBot ℝ) = dpOptimalValue M R_eff R_min mInit Tp := by
  rw [hTerm] at hne ⊢
  exact bellman_step_achieves_dpValue M R_eff R_min mInit Tp seq hStep Tp (le_refl Tp) hne

/-- The concrete reverse-chronological Bellman trajectory `dpBacktrack` is QoS-feasible and
attains `dpOptimalValue` whenever `dpOptimalValue ≠ ⊥`. -/
theorem dpBacktrack_feasible_and_eq_optimal (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ)
    (hne : dpOptimalValue M R_eff R_min mInit Tp ≠ ⊥) :
    IsQoSFeasible R_eff R_min mInit (dpBacktrack M R_eff R_min mInit Tp) Tp ∧
      (seqScore R_eff mInit (dpBacktrack M R_eff R_min mInit Tp) Tp : WithBot ℝ) =
        dpOptimalValue M R_eff R_min mInit Tp := by
  refine dpBacktrack_achieves_optimal M R_eff R_min mInit Tp
    (dpBacktrack M R_eff R_min mInit Tp) (by rw [dpBacktrack_terminal, dpValue_dpTerminalArgmax])
    (fun k hk ↦ by
      rw [dpBacktrack_step M R_eff R_min mInit Tp k hk, dpValue_succ_eq_dpPrevArgmax]) hne

/-- Global optimality of the DP value table: whenever `dpOptimalValue ≠ ⊥`, there exists a
QoS-feasible trajectory `seqOpt` maximizing `seqScore` over all QoS-feasible trajectories. -/
theorem exists_optimal_seq_of_dpOptimalValue_ne_bot (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (t : ℕ)
    (hne : dpOptimalValue M R_eff R_min mInit t ≠ ⊥) :
    ∃ seqOpt : ℕ → Fin M, IsQoSFeasible R_eff R_min mInit seqOpt t ∧
      (seqScore R_eff mInit seqOpt t : WithBot ℝ) = dpOptimalValue M R_eff R_min mInit t ∧
      ∀ seq : ℕ → Fin M, IsQoSFeasible R_eff R_min mInit seq t →
        seqScore R_eff mInit seq t ≤ seqScore R_eff mInit seqOpt t := by
  obtain ⟨hfeas_bt, hscore_bt⟩ := dpBacktrack_feasible_and_eq_optimal M R_eff R_min mInit t hne
  refine ⟨dpBacktrack M R_eff R_min mInit t, hfeas_bt, hscore_bt, fun seq hfeas ↦ ?_⟩
  rw [← WithBot.coe_le_coe, hscore_bt, dpOptimalValue_def]
  exact le_trans (seqScore_le_dpValue M R_eff R_min mInit seq t hfeas)
    (Finset.le_sup (Finset.mem_univ (seq t)))

/-- `dpOptimalValue` is non-`⊥` if and only if at least one QoS-feasible SBS sequence exists. -/
theorem dpOptimalValue_ne_bot_iff (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (t : ℕ) :
    dpOptimalValue M R_eff R_min mInit t ≠ ⊥ ↔
      ∃ seq : ℕ → Fin M, IsQoSFeasible R_eff R_min mInit seq t := by
  refine ⟨fun hne ↦ ⟨dpBacktrack M R_eff R_min mInit t,
    (dpBacktrack_feasible_and_eq_optimal M R_eff R_min mInit t hne).1⟩, ?_⟩
  rintro ⟨seq, hfeas⟩ hbot
  have hle : (seqScore R_eff mInit seq t : WithBot ℝ) ≤ dpOptimalValue M R_eff R_min mInit t :=
    le_trans (seqScore_le_dpValue M R_eff R_min mInit seq t hfeas)
      (Finset.le_sup (Finset.mem_univ (seq t)))
  rw [hbot, le_bot_iff] at hle; exact WithBot.coe_ne_bot hle

/-- Whenever at least one QoS-feasible SBS sequence exists over horizon `Tp`, `dpBacktrack`
is QoS-feasible and globally maximizes `seqScore` over all QoS-feasible SBS trajectories. -/
theorem dpBacktrack_maximizes_seqScore (M : ℕ) [NeZero M]
    (R_eff R_min : ℕ → Fin M → Fin M → ℝ) (mInit : Fin M) (Tp : ℕ)
    (hfeas_exists : ∃ seq : ℕ → Fin M, IsQoSFeasible R_eff R_min mInit seq Tp) :
    IsQoSFeasible R_eff R_min mInit (dpBacktrack M R_eff R_min mInit Tp) Tp ∧
      ∀ seq : ℕ → Fin M, IsQoSFeasible R_eff R_min mInit seq Tp →
        seqScore R_eff mInit seq Tp ≤
          seqScore R_eff mInit (dpBacktrack M R_eff R_min mInit Tp) Tp := by
  have hne := (dpOptimalValue_ne_bot_iff M R_eff R_min mInit Tp).mpr hfeas_exists
  obtain ⟨hfeas_bt, hscore_bt⟩ := dpBacktrack_feasible_and_eq_optimal M R_eff R_min mInit Tp hne
  refine ⟨hfeas_bt, fun seq hfeas ↦ ?_⟩
  rw [← WithBot.coe_le_coe, hscore_bt, dpOptimalValue_def]
  exact le_trans (seqScore_le_dpValue M R_eff R_min mInit seq Tp hfeas)
    (Finset.le_sup (Finset.mem_univ (seq Tp)))

/-- Slot-indexed effective transition capacity $R_{\mathrm{eff}}^{(T+k)}(m_{\mathrm{prev}},
m_{\mathrm{curr}})$ induced by per-slot SBS capacities `rPred k mCurr`. -/
noncomputable def effectiveTransitionRate {M : ℕ} (τs τce τho : ℝ)
    (rPred : ℕ → Fin M → ℝ) (k : ℕ) (mPrev mCurr : Fin M) : ℝ :=
  effectiveCapacity τs τce τho (rPred k mCurr) mPrev mCurr

theorem effectiveTransitionRate_def {M : ℕ} (τs τce τho : ℝ) (rPred : ℕ → Fin M → ℝ) :
    effectiveTransitionRate τs τce τho rPred =
      fun k mPrev mCurr ↦ effectiveCapacity τs τce τho (rPred k mCurr) mPrev mCurr := by rfl

@[simp] theorem effectiveTransitionRate_apply {M : ℕ} (τs τce τho : ℝ)
    (rPred : ℕ → Fin M → ℝ) (k : ℕ) (mPrev mCurr : Fin M) :
    effectiveTransitionRate τs τce τho rPred k mPrev mCurr =
      effectiveCapacity τs τce τho (rPred k mCurr) mPrev mCurr := by rfl

/-- Concrete DP-optimal proactive handover schedule $\hat{m}^{(T:T+T_{\mathrm{p}})}$ solving
problem $\mathscr{P}$ for per-slot SBS capacities `rPred` and QoS thresholds `rMin`. -/
noncomputable def proactiveHandoverSchedule (M : ℕ) [NeZero M] (τs τce τho : ℝ)
    (rPred : ℕ → Fin M → ℝ) (rMin : ℕ → ℝ) (mInit : Fin M) (Tp : ℕ) : ℕ → Fin M :=
  dpBacktrack M (effectiveTransitionRate τs τce τho rPred) (fun k _ _ ↦ rMin k) mInit Tp

theorem proactiveHandoverSchedule_def (M : ℕ) [NeZero M] (τs τce τho : ℝ)
    (rPred : ℕ → Fin M → ℝ) (rMin : ℕ → ℝ) (mInit : Fin M) (Tp : ℕ) :
    proactiveHandoverSchedule M τs τce τho rPred rMin mInit Tp =
      dpBacktrack M (effectiveTransitionRate τs τce τho rPred) (fun k _ _ ↦ rMin k) mInit Tp := by
  rfl

/-- Whenever at least one SBS trajectory satisfies $R_{\mathrm{min}}^{(T+k)} \le
R_{\mathrm{eff}}^{(T+k)}(m^{(T+k-1:T+k)})$ for all $k \le T_{\mathrm{p}}$,
`proactiveHandoverSchedule` satisfies all QoS constraints and globally maximizes the cumulative
effective capacity of problem $\mathscr{P}$. -/
theorem proactiveHandoverSchedule_solves_problemP (M : ℕ) [NeZero M] (τs τce τho : ℝ)
    (rPred : ℕ → Fin M → ℝ) (rMin : ℕ → ℝ) (mInit : Fin M) (Tp : ℕ)
    (hfeas_exists : ∃ seq : ℕ → Fin M, ∀ k ≤ Tp,
      rMin k ≤ effectiveCapacity τs τce τho (rPred k (seq k)) (prevSBS mInit seq k) (seq k)) :
    let sched := proactiveHandoverSchedule M τs τce τho rPred rMin mInit Tp
    (∀ k ≤ Tp, rMin k ≤ effectiveCapacity τs τce τho (rPred k (sched k))
      (prevSBS mInit sched k) (sched k)) ∧
    ∀ seq : ℕ → Fin M,
      (∀ k ≤ Tp, rMin k ≤
        effectiveCapacity τs τce τho (rPred k (seq k)) (prevSBS mInit seq k) (seq k)) →
      (∑ k ∈ Finset.range (Tp + 1),
        effectiveCapacity τs τce τho (rPred k (seq k)) (prevSBS mInit seq k) (seq k)) ≤
      ∑ k ∈ Finset.range (Tp + 1),
        effectiveCapacity τs τce τho (rPred k (sched k)) (prevSBS mInit sched k) (sched k) := by
  have hfeas_exists' : ∃ seq : ℕ → Fin M, IsQoSFeasible (effectiveTransitionRate τs τce τho rPred)
      (fun k _ _ ↦ rMin k) mInit seq Tp := by simpa [IsQoSFeasible] using hfeas_exists
  obtain ⟨hfeas_opt, hmax_opt⟩ := dpBacktrack_maximizes_seqScore M
    (effectiveTransitionRate τs τce τho rPred) (fun k _ _ ↦ rMin k) mInit Tp hfeas_exists'
  rw [← proactiveHandoverSchedule_def] at hfeas_opt hmax_opt
  refine ⟨by simpa [IsQoSFeasible] using hfeas_opt, fun seq hfeas ↦ ?_⟩
  have hfeas' : IsQoSFeasible (effectiveTransitionRate τs τce τho rPred)
      (fun k _ _ ↦ rMin k) mInit seq Tp := by simpa [IsQoSFeasible] using hfeas
  simpa [seqScore_def] using hmax_opt seq hfeas'

end Papers.arxiv_2607_09795
