module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20866.Defs

/-!
# LOSCAR-SGD Stochastic Trajectory, Disagreement, and Filtrations

Formalizes the multi-round and within-round LOSCAR-SGD iterates, worker drift vectors,
disagreement sums, stochastic gradient noise and averages, and history sub-$\sigma$-algebras
(`arXiv:2605.20866v1`, Sections 2–4 and Appendix A).

## Main declarations

- **Trajectories & round averages**: `localTraj`, `xRound`, `wLocal`, `yRound`, `zRound`,
  `xAvg`, `yAvg`, `zAvg`, `uDrift`, `vDrift`, `uAvg`, `vAvg`.
- **Empirical disagreement**: `disagreementVec`, `disagreementVec_le_sum_norm_sq`,
  `disagreementX`, `disagreementY`, `disagreementZ`, `disagreementU`, `disagreementV`.
- **Gradient averages & noise**: `epsNoise`, `avgNoise`, `avgTrueGrad`, `avgStochGrad`,
  `roundStochGrad`, `avgStochGrad_eq_avgTrueGrad_add_avgNoise`.
- **Filtrations & sub-$\sigma$-algebras**: `xRoundSigma`, `yzRoundSigma`, `xyzRoundSigma`,
  `filtrationRT`, `filtrationRT_mono`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`):
- `\label{eq:j099u0f9d8y98gfg}`,
  `\label{eq:4_defs}`: `localTraj`, `wLocal`, `xRound`, `yRound`, `zRound`, `xAvg`, `yAvg`,
  `zAvg`, `uDrift`, `vDrift`, `uAvg`, `vAvg`.
- `\label{eq:-09y9yf8dy8fy098f+-0=-9g}`, `\label{eq:-9b0fdyfdg}`:
  `disagreementVec`, `disagreementVec_le_sum_norm_sq`, `disagreementX`–`disagreementV`.
- `\label{eq:-0-89u09980gf_0fgg}`, `Section 2` (`\cF_{r,t}`): `epsNoise`, `avgNoise`, `avgTrueGrad`,
  `avgStochGrad`, `roundStochGrad`, `filtrationRT`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Within-round and multi-round LOSCAR-SGD trajectory -/

/-- Local SGD trajectory from starting point `xStart` in round `r` for worker `i`:
$w_{i,0}^r = x_i^r$ and $w_{i,t+1}^r = w_{i,t}^r - \eta_r g_i(w_{i,t}^r, \xi_{i,t}^r)$. -/
def localTraj {Ω Ξ : Type*} {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (η : ℕ → ℝ) (r : ℕ) (i : Fin n)
    (xStart : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => xStart
  | t + 1, ω =>
      let w := localTraj g ξ η r i xStart t ω
      w - η r • g i w (ξ r i t ω)

@[simp, grind =]
theorem localTraj_zero {Ω Ξ : Type*} {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (η : ℕ → ℝ) (r : ℕ) (i : Fin n)
    (xStart : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    localTraj g ξ η r i xStart 0 ω = xStart := by
  simp only [localTraj]

@[simp, grind =]
theorem localTraj_succ {Ω Ξ : Type*} {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (η : ℕ → ℝ) (r : ℕ) (i : Fin n)
    (xStart : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    localTraj g ξ η r i xStart (t + 1) ω =
      localTraj g ξ η r i xStart t ω -
        η r • g i (localTraj g ξ η r i xStart t ω) (ξ r i t ω) := by
  simp only [localTraj]

/-- Multi-round worker starting models $x_i^r$ of LOSCAR-SGD, evolving via
pre-communication local SGD ($N_i$ steps), overlap local SGD ($Q_i$ additional steps), shared
Rand-$K$ server aggregation, and delay-corrected merging. -/
def xRound {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, _ => xInit
  | r + 1, ω =>
      let x := xRound τWorker M ζ g ξ S η xInit r ω
      let y : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ localTraj g ξ η r i (x i) (preCommSteps τWorker M i) ω
      let z : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ localTraj g ξ η r i (x i) (totalLocalSteps τWorker M ζ i) ω
      let m := serverMessage (S r ω) y
      fun i ↦ delayCorrectedMerge (S r ω) m (y i) (z i)

@[simp, grind =]
theorem xRound_zero {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    xRound τWorker M ζ g ξ S η xInit 0 ω = xInit := by
  simp only [xRound]

/-- Within-round local iterate $w_{i,t}^r$ of worker $i$ at local step $t$ in round $r$. -/
def wLocal {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  localTraj g ξ η r i (xRound τWorker M ζ g ξ S η xInit r ω i) t ω

theorem wLocal_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ) (ω : Ω) :
    wLocal τWorker M ζ g ξ S η xInit r i t ω =
      localTraj g ξ η r i (xRound τWorker M ζ g ξ S η xInit r ω i) t ω := by
  rw [wLocal]

@[simp, grind =]
theorem wLocal_zero {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (ω : Ω) :
    wLocal τWorker M ζ g ξ S η xInit r i 0 ω = xRound τWorker M ζ g ξ S η xInit r ω i := by
  rw [wLocal_def, localTraj_zero]

@[simp, grind =]
theorem wLocal_succ {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ) (ω : Ω) :
    wLocal τWorker M ζ g ξ S η xInit r i (t + 1) ω =
      wLocal τWorker M ζ g ξ S η xInit r i t ω -
        η r • g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω) := by
  rw [wLocal_def, localTraj_succ, ← wLocal_def]

/-- Pre-communication worker models $y_i^r = w_{i, N_i}^r$. -/
def yRound {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  wLocal τWorker M ζ g ξ S η xInit r i (preCommSteps τWorker M i) ω

@[simp, grind =]
theorem yRound_apply {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    yRound τWorker M ζ g ξ S η xInit r ω i =
      wLocal τWorker M ζ g ξ S η xInit r i (preCommSteps τWorker M i) ω := by
  rw [yRound]

/-- Post-overlap worker models $z_i^r = w_{i, H_i}^r$. -/
def zRound {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  wLocal τWorker M ζ g ξ S η xInit r i (totalLocalSteps τWorker M ζ i) ω

@[simp, grind =]
theorem zRound_apply {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    zRound τWorker M ζ g ξ S η xInit r ω i =
      wLocal τWorker M ζ g ξ S η xInit r i (totalLocalSteps τWorker M ζ i) ω := by
  rw [zRound]

@[simp, grind =]
theorem xRound_succ {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    xRound τWorker M ζ g ξ S η xInit (r + 1) ω i =
      delayCorrectedMerge (S r ω)
        (serverMessage (S r ω) (yRound τWorker M ζ g ξ S η xInit r ω))
        (yRound τWorker M ζ g ξ S η xInit r ω i)
        (zRound τWorker M ζ g ξ S η xInit r ω i) := by
  simp only [xRound, yRound_apply, zRound_apply, wLocal_def]
  rfl

/-- Round-start average iterate $\bar x^r = \frac{1}{n} \sum_{i=1}^n x_i^r$. -/
def xAvg {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  workerAvg (xRound τWorker M ζ g ξ S η xInit r ω)

theorem xAvg_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    xAvg τWorker M ζ g ξ S η xInit r ω = workerAvg (xRound τWorker M ζ g ξ S η xInit r ω) := by
  rw [xAvg]

/-- Pre-communication average iterate $\bar y^r = \frac{1}{n} \sum_{i=1}^n y_i^r$. -/
def yAvg {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  workerAvg (yRound τWorker M ζ g ξ S η xInit r ω)

theorem yAvg_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    yAvg τWorker M ζ g ξ S η xInit r ω = workerAvg (yRound τWorker M ζ g ξ S η xInit r ω) := by
  rw [yAvg]

/-- Post-overlap average iterate $\bar z^r = \frac{1}{n} \sum_{i=1}^n z_i^r$. -/
def zAvg {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  workerAvg (zRound τWorker M ζ g ξ S η xInit r ω)

theorem zAvg_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    zAvg τWorker M ζ g ξ S η xInit r ω = workerAvg (zRound τWorker M ζ g ξ S η xInit r ω) := by
  rw [zAvg]

/-- Pre-communication worker drift $u_i^r = y_i^r - x_i^r$. -/
def uDrift {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  yRound τWorker M ζ g ξ S η xInit r ω i - xRound τWorker M ζ g ξ S η xInit r ω i

@[simp, grind =]
theorem uDrift_apply {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    uDrift τWorker M ζ g ξ S η xInit r ω i =
      yRound τWorker M ζ g ξ S η xInit r ω i - xRound τWorker M ζ g ξ S η xInit r ω i := by
  rw [uDrift]

/-- Overlap worker drift $v_i^r = z_i^r - y_i^r$. -/
def vDrift {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  zRound τWorker M ζ g ξ S η xInit r ω i - yRound τWorker M ζ g ξ S η xInit r ω i

@[simp, grind =]
theorem vDrift_apply {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    vDrift τWorker M ζ g ξ S η xInit r ω i =
      zRound τWorker M ζ g ξ S η xInit r ω i - yRound τWorker M ζ g ξ S η xInit r ω i := by
  rw [vDrift]

/-- Average pre-communication drift $\bar u^r = \frac{1}{n} \sum_{i=1}^n u_i^r$. -/
def uAvg {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  workerAvg (uDrift τWorker M ζ g ξ S η xInit r ω)

theorem uAvg_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    uAvg τWorker M ζ g ξ S η xInit r ω = workerAvg (uDrift τWorker M ζ g ξ S η xInit r ω) := by
  rw [uAvg]

/-- Average overlap drift $\bar v^r = \frac{1}{n} \sum_{i=1}^n v_i^r$. -/
def vAvg {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  workerAvg (vDrift τWorker M ζ g ξ S η xInit r ω)

theorem vAvg_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    vAvg τWorker M ζ g ξ S η xInit r ω = workerAvg (vDrift τWorker M ζ g ξ S η xInit r ω) := by
  rw [vAvg]

/-- Empirical disagreement $\sum_{i=1}^n \|v_i - \bar v\|^2$ of a worker tuple $v$. -/
def disagreementVec {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ‖v i - workerAvg v‖ ^ 2

theorem disagreementVec_def {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    disagreementVec v = ∑ i : Fin n, ‖v i - workerAvg v‖ ^ 2 := by
  rw [disagreementVec]

theorem disagreementVec_nonneg {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ disagreementVec v := by
  rw [disagreementVec_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem disagreementVec_const {n d : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin d)) :
    disagreementVec (fun _ : Fin n ↦ x) = 0 := by
  simp [disagreementVec_def, workerAvg_const hn]

/-- Variance-bounded-by-second-moment inequality:
$\sum_{i=1}^n \|v_i - \bar v\|^2 \le \sum_{i=1}^n \|v_i\|^2$. -/
theorem disagreementVec_le_sum_norm_sq {n d : ℕ} (hn : 1 ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    disagreementVec v ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • workerAvg v := by
    rw [workerAvg_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hid : disagreementVec v =
      (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖workerAvg v‖ ^ 2 := by
    rw [disagreementVec_def]
    have hexp : ∀ i : Fin n,
        ‖v i - workerAvg v‖ ^ 2 =
          ‖v i‖ ^ 2 - 2 * ⟪v i, workerAvg v⟫ + ‖workerAvg v‖ ^ 2 := fun i ↦
      norm_sub_sq_real (v i) (workerAvg v)
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hsum_v,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hid]
  nlinarith [sq_nonneg ‖workerAvg v‖, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Round-start disagreement $X^r = \sum_{i=1}^n \|x_i^r - \bar x^r\|^2$. -/
def disagreementX {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : ℝ :=
  disagreementVec (xRound τWorker M ζ g ξ S η xInit r ω)

theorem disagreementX_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    disagreementX τWorker M ζ g ξ S η xInit r ω =
      disagreementVec (xRound τWorker M ζ g ξ S η xInit r ω) := by
  rw [disagreementX]

/-- Pre-communication disagreement $Y^r = \sum_{i=1}^n \|y_i^r - \bar y^r\|^2$. -/
def disagreementY {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : ℝ :=
  disagreementVec (yRound τWorker M ζ g ξ S η xInit r ω)

theorem disagreementY_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    disagreementY τWorker M ζ g ξ S η xInit r ω =
      disagreementVec (yRound τWorker M ζ g ξ S η xInit r ω) := by
  rw [disagreementY]

/-- Post-overlap disagreement $Z^r = \sum_{i=1}^n \|z_i^r - \bar z^r\|^2$. -/
def disagreementZ {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : ℝ :=
  disagreementVec (zRound τWorker M ζ g ξ S η xInit r ω)

theorem disagreementZ_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    disagreementZ τWorker M ζ g ξ S η xInit r ω =
      disagreementVec (zRound τWorker M ζ g ξ S η xInit r ω) := by
  rw [disagreementZ]

/-- Pre-communication drift disagreement $U^r = \sum_{i=1}^n \|u_i^r - \bar u^r\|^2$. -/
def disagreementU {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : ℝ :=
  disagreementVec (uDrift τWorker M ζ g ξ S η xInit r ω)

theorem disagreementU_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    disagreementU τWorker M ζ g ξ S η xInit r ω =
      disagreementVec (uDrift τWorker M ζ g ξ S η xInit r ω) := by
  rw [disagreementU]

/-- Overlap drift disagreement $V^r = \sum_{i=1}^n \|v_i^r - \bar v^r\|^2$. -/
def disagreementV {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : ℝ :=
  disagreementVec (vDrift τWorker M ζ g ξ S η xInit r ω)

theorem disagreementV_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    disagreementV τWorker M ζ g ξ S η xInit r ω =
      disagreementVec (vDrift τWorker M ζ g ξ S η xInit r ω) := by
  rw [disagreementV]

/-! ### Gradient averages, stochastic noise, and history sigma-algebras -/

/-- Worker stochastic-gradient noise
$\varepsilon_{i,t}^r = g_i(w_{i,t}^r, \xi_{i,t}^r) - \nabla f(w_{i,t}^r)$. -/
def epsNoise {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  let w := wLocal τWorker M ζ g ξ S η xInit r i t ω
  g i w (ξ r i t ω) - gradient f w

theorem epsNoise_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ) (ω : Ω) :
    epsNoise τWorker M ζ f g ξ S η xInit r i t ω =
      g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω) -
        gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω) := by
  rw [epsNoise]

/-- Active-worker noise average $\bar\varepsilon_t^r = \frac{1}{n} \sum_{i \in A_t}
\varepsilon_{i,t}^r$. -/
def avgNoise {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ))⁻¹ • ∑ i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t,
    epsNoise τWorker M ζ f g ξ S η xInit r i t ω

theorem avgNoise_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    avgNoise τWorker M ζ f g ξ S η xInit r t ω =
      ((n : ℝ))⁻¹ • ∑ i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t,
        epsNoise τWorker M ζ f g ξ S η xInit r i t ω := by
  rw [avgNoise]

/-- Active-worker true-gradient average
$\bar\nabla_t^r = \frac{1}{n} \sum_{i \in A_t} \nabla f(w_{i,t}^r)$. -/
def avgTrueGrad {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ))⁻¹ • ∑ i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t,
    gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω)

theorem avgTrueGrad_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω =
      ((n : ℝ))⁻¹ • ∑ i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t,
        gradient f (wLocal τWorker M ζ g ξ S η xInit r i t ω) := by
  rw [avgTrueGrad]

/-- Active-worker stochastic-gradient average
$\bar g_t^r = \frac{1}{n} \sum_{i \in A_t} g_i(w_{i,t}^r, \xi_{i,t}^r)$. -/
def avgStochGrad {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ))⁻¹ • ∑ i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t,
    g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω)

theorem avgStochGrad_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    avgStochGrad τWorker M ζ g ξ S η xInit r t ω =
      ((n : ℝ))⁻¹ • ∑ i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t,
        g i (wLocal τWorker M ζ g ξ S η xInit r i t ω) (ξ r i t ω) := by
  rw [avgStochGrad]

/-- Cumulative round stochastic gradient $G_r = \sum_{t=0}^{H_{\max}-1} \bar g_t^r$. -/
def roundStochGrad {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
    avgStochGrad τWorker M ζ g ξ S η xInit r t ω

theorem roundStochGrad_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    roundStochGrad τWorker M ζ g ξ S η xInit r ω =
      ∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
        avgStochGrad τWorker M ζ g ξ S η xInit r t ω := by
  rw [roundStochGrad]

theorem avgStochGrad_eq_avgTrueGrad_add_avgNoise {Ω Ξ : Type*} {n d : ℕ}
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) (ω : Ω) :
    avgStochGrad τWorker M ζ g ξ S η xInit r t ω =
      avgTrueGrad τWorker M ζ f g ξ S η xInit r t ω +
        avgNoise τWorker M ζ f g ξ S η xInit r t ω := by
  rw [avgStochGrad_def, avgTrueGrad_def, avgNoise_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [epsNoise_def, add_sub_cancel]

/-- Sub-$\sigma$-algebra $\sigma(\{x_i^r\}_{i=1}^n)$ generated by the round-$r$ starting
models. -/
@[instance_reducible]
def xRoundSigma {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (xRound τWorker M ζ g ξ S η xInit r) inferInstance

theorem xRoundSigma_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ)
    (M ζ : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    xRoundSigma τWorker M ζ g ξ S η xInit r =
      MeasurableSpace.comap (xRound τWorker M ζ g ξ S η xInit r) inferInstance := by
  rw [xRoundSigma]

/-- Sub-$\sigma$-algebra $\sigma(\{y_i^r, z_i^r\}_{i=1}^n)$ generated by the pre-communication
and post-overlap models of round $r$. -/
@[instance_reducible]
def yzRoundSigma {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω ↦ (yRound τWorker M ζ g ξ S η xInit r ω, zRound τWorker M ζ g ξ S η xInit r ω))
    inferInstance

theorem yzRoundSigma_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ)
    (M ζ : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    yzRoundSigma τWorker M ζ g ξ S η xInit r =
      MeasurableSpace.comap
        (fun ω ↦ (yRound τWorker M ζ g ξ S η xInit r ω, zRound τWorker M ζ g ξ S η xInit r ω))
        inferInstance := by
  rw [yzRoundSigma]

/-- Joint sub-$\sigma$-algebra $\sigma(\{x_i^r, y_i^r, z_i^r\}_{i=1}^n)$ generated by round-$r$
starting, pre-communication, and post-overlap models. -/
@[instance_reducible]
def xyzRoundSigma {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) : MeasurableSpace Ω :=
  xRoundSigma τWorker M ζ g ξ S η xInit r ⊔ yzRoundSigma τWorker M ζ g ξ S η xInit r

theorem xyzRoundSigma_def {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ)
    (M ζ : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    xyzRoundSigma τWorker M ζ g ξ S η xInit r =
      xRoundSigma τWorker M ζ g ξ S η xInit r ⊔
        yzRoundSigma τWorker M ζ g ξ S η xInit r := by
  rw [xyzRoundSigma]

theorem xRoundSigma_le_xyzRoundSigma {Ω Ξ : Type*} {n d : ℕ}
    (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    xRoundSigma τWorker M ζ g ξ S η xInit r ≤ xyzRoundSigma τWorker M ζ g ξ S η xInit r := by
  rw [xyzRoundSigma_def]
  exact le_sup_left

theorem yzRoundSigma_le_xyzRoundSigma {Ω Ξ : Type*} {n d : ℕ}
    (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    yzRoundSigma τWorker M ζ g ξ S η xInit r ≤ xyzRoundSigma τWorker M ζ g ξ S η xInit r := by
  rw [xyzRoundSigma_def]
  exact le_sup_right

/-- Within-round history $\sigma$-algebra $\mathcal{F}_{r,t}$ (`Section 2`, line 396):
$\sigma(\{x_i^r\}_{i=1}^n,\; \{w_{i,s}^r, \xi_{i,s}^r : i \in A_s, s < t\},\;
\{w_{i,t}^r : i \in A_t\})$. -/
@[instance_reducible]
def filtrationRT {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) : MeasurableSpace Ω :=
  let H := totalLocalSteps τWorker M ζ
  xRoundSigma τWorker M ζ g ξ S η xInit r ⊔
    (⨆ (s : Fin t) (i : { i : Fin n // i ∈ activeWorkers H s }),
      MeasurableSpace.comap (wLocal τWorker M ζ g ξ S η xInit r i.1 s) inferInstance ⊔
        MeasurableSpace.comap (ξ r i.1 s) inferInstance) ⊔
    (⨆ (i : { i : Fin n // i ∈ activeWorkers H t }),
      MeasurableSpace.comap (wLocal τWorker M ζ g ξ S η xInit r i.1 t) inferInstance)

theorem filtrationRT_def {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ} (τWorker : Fin n → ℕ)
    (M ζ : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) :
    filtrationRT τWorker M ζ g ξ S η xInit r t =
      (xRoundSigma τWorker M ζ g ξ S η xInit r ⊔
        (⨆ (s : Fin t) (i : { i : Fin n // i ∈ activeWorkers (totalLocalSteps τWorker M ζ) s }),
          MeasurableSpace.comap (wLocal τWorker M ζ g ξ S η xInit r i.1 s) inferInstance ⊔
            MeasurableSpace.comap (ξ r i.1 s) inferInstance) ⊔
        (⨆ (i : { i : Fin n // i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t }),
          MeasurableSpace.comap (wLocal τWorker M ζ g ξ S η xInit r i.1 t) inferInstance)) := by
  rw [filtrationRT]

theorem xRoundSigma_le_filtrationRT {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ}
    (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) :
    xRoundSigma τWorker M ζ g ξ S η xInit r ≤ filtrationRT τWorker M ζ g ξ S η xInit r t := by
  rw [filtrationRT_def]
  exact le_sup_of_le_left le_sup_left

theorem filtrationRT_mono {Ω Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ}
    (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) {s t : ℕ} (hst : s ≤ t) :
    filtrationRT τWorker M ζ g ξ S η xInit r s ≤ filtrationRT τWorker M ζ g ξ S η xInit r t := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [filtrationRT_def, filtrationRT_def]
    refine sup_le ?_ ?_
    · refine sup_le (le_sup_of_le_left le_sup_left) ?_
      refine iSup_le fun u ↦ iSup_le fun i ↦ ?_
      refine le_sup_of_le_left (le_sup_of_le_right ?_)
      exact le_iSup_of_le ⟨u.1, lt_trans u.2 hlt⟩ (le_iSup_of_le i le_rfl)
    · refine iSup_le fun i ↦ ?_
      refine le_sup_of_le_left (le_sup_of_le_right ?_)
      exact le_iSup_of_le ⟨s, hlt⟩ (le_iSup_of_le i le_sup_left)

end Papers.arxiv_2605_20866
