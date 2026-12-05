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

public import Papers.arxiv_2607_09795.BlockageAndHandover
public import Papers.arxiv_2607_09795.CapacityMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Environment-Aware Mobility Management Pipeline

This module wires the four-step environment-aware mobility management (LMM-EMM) pipeline
end-to-end across all $M$ small base stations (SBSs) and prediction horizon $0, \dots,
T_{\mathrm{p}}$, and constructs a concrete non-degenerate multi-SBS, multi-slot 3D urban
scenario verifying joint satisfiability of all physical domain hypotheses under standard Lean
axioms:

1. **UE trajectory input**: predicted 3D positions `pUE : ℕ → EuclideanSpace ℝ (Fin 3)`.
2. **Static channel capacity estimation via CCM (`envStaticCCM`)**: evaluates
   `ccmMap` at `(pUE k, pSBS m, reflectors m)` to obtain
   $(R_{\mathrm{ideal}}^{(T+k)}(m), R_{\mathrm{nlos}}^{(T+k)}(m))$.
3. **Blockage prediction and dynamic capacity refinement (`envLosIndicator`,
   `envAchievableCapacity`)**: evaluates forward-hemisphere camera-frame 2D bounding-box LoS
   visibility `losIndicator` and refines capacity via `achievableCapacity`.
4. **Proactive handover optimization (`envEffectiveRate`, `lmmEmmHandoverSchedule`)**: accounts
   for channel estimation and handover interruption via `effectiveTransitionRate` and retrieves
   the globally optimal QoS-compliant SBS schedule via reverse-chronological Bellman dynamic
   programming `proactiveHandoverSchedule`.

## Main declarations

* `Papers.arxiv_2607_09795.envStaticCCM`, `envLosIndicator`, `envAchievableCapacity`,
  `envEffectiveRate`, `lmmEmmHandoverSchedule`: end-to-end 4-step pipeline definitions.
* `Papers.arxiv_2607_09795.envAchievableCapacity_nonneg_and_bounds` and
  `effectiveCapacity_nonneg`: physical-domain nonnegativity and NLoS/ideal sandwich bounds.
* `Papers.arxiv_2607_09795.lmmEmmHandoverSchedule_globally_optimal`: global cumulative
  effective-capacity optimality and per-slot QoS compliance of `lmmEmmHandoverSchedule`.
* `Papers.arxiv_2607_09795.intendedDomain_witness_joint_nonvacuity`: concrete 2-SBS, 2-slot
  3D scenario with dielectric reflectors ($\varepsilon = 4 > 1$), interior handover timing
  $0 < \tau_{\mathrm{ho}} < \tau_s - \tau_{\mathrm{ce}}$, dynamic camera-frame LoS blockage at
  slot $1$, positive QoS threshold, and `dpOptimalValue ≠ ⊥`.

## Source correspondence

* `Technical-Inputs/Section-II.tex`: QoS-constrained
  proactive handover optimization problem $\mathscr{P}$.
* `Technical-Inputs/Section-III.tex` (`\label{sec:III}`, lines 13–22, 355–358, 474–484):
  four-step LMM-EMM procedure, dynamic achievable capacity refinement, and Bellman DP schedule
  retrieval.
-/

public section

namespace Papers.arxiv_2607_09795

/-! ### Four-step LMM-EMM proactive handover pipeline -/

/-- Static channel capacity map evaluation $(R_{\mathrm{ideal}}^{(T+k)}(m),
R_{\mathrm{nlos}}^{(T+k)}(m))$ along the predicted UE trajectory `pUE` for SBS `m`. -/
noncomputable def envStaticCCM {M : ℕ} (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (m : Fin M) : ℝ × ℝ :=
  ccmMap c fc B Pt σnSq S L kAbs (pUE k) (pSBS m) (reflectors m)

theorem envStaticCCM_def {M : ℕ} (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3)) :
    envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE =
      fun k m ↦ ccmMap c fc B Pt σnSq S L kAbs (pUE k) (pSBS m) (reflectors m) := by rfl

@[simp]
theorem envStaticCCM_apply {M : ℕ} (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (m : Fin M) :
    envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m =
      ccmMap c fc B Pt σnSq S L kAbs (pUE k) (pSBS m) (reflectors m) := by rfl

/-- Predicted camera-frame LoS visibility indicator $c_{\mathrm{los}}^{(T+k)}(m)$ for SBS `m` at
relative slot `k`. -/
noncomputable def envLosIndicator {M : ℕ} (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3)) (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) (k : ℕ) (m : Fin M) : Bool :=
  losIndicator (camYaw m) (camPitch m) (pUE k) (pSBS m) (obstacles k m)

theorem envLosIndicator_def {M : ℕ} (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3)) (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) :
    envLosIndicator camYaw camPitch pSBS pUE obstacles =
      fun k m ↦ losIndicator (camYaw m) (camPitch m) (pUE k) (pSBS m) (obstacles k m) := by rfl

@[simp]
theorem envLosIndicator_apply {M : ℕ} (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3)) (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) (k : ℕ) (m : Fin M) :
    envLosIndicator camYaw camPitch pSBS pUE obstacles k m =
      losIndicator (camYaw m) (camPitch m) (pUE k) (pSBS m) (obstacles k m) := by rfl

/-- Dynamic achievable channel capacity $R^{(T+k)}(m)$ combining the static channel capacity map
`envStaticCCM` with the predicted LoS visibility indicator `envLosIndicator`. -/
noncomputable def envAchievableCapacity {M : ℕ} (c fc B Pt σnSq : ℝ) (S L : ℕ)
    (kAbs : Fin S → ℝ) (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) (k : ℕ) (m : Fin M) : ℝ :=
  achievableCapacity (envLosIndicator camYaw camPitch pSBS pUE obstacles k m)
    (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).1
    (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).2

theorem envAchievableCapacity_def {M : ℕ} (c fc B Pt σnSq : ℝ) (S L : ℕ)
    (kAbs : Fin S → ℝ) (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) :
    envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE obstacles =
      fun k m ↦ achievableCapacity (envLosIndicator camYaw camPitch pSBS pUE obstacles k m)
        (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).1
        (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).2 := by rfl

@[simp]
theorem envAchievableCapacity_apply {M : ℕ} (c fc B Pt σnSq : ℝ) (S L : ℕ)
    (kAbs : Fin S → ℝ) (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) (k : ℕ) (m : Fin M) :
    envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE obstacles
        k m =
      achievableCapacity (envLosIndicator camYaw camPitch pSBS pUE obstacles k m)
        (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).1
        (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).2 := by rfl

/-- End-to-end per-slot effective transition capacity $R_{\mathrm{eff}}^{(T+k)}(m_{\mathrm{prev}},
m_{\mathrm{curr}})$ induced by `envAchievableCapacity` and timing parameters
$(\tau_s, \tau_{\mathrm{ce}}, \tau_{\mathrm{ho}})$. -/
noncomputable def envEffectiveRate {M : ℕ} (c fc B Pt σnSq τs τce τho : ℝ) (S L : ℕ)
    (kAbs : Fin S → ℝ) (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) (k : ℕ) (mPrev mCurr : Fin M) : ℝ :=
  effectiveTransitionRate τs τce τho
    (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE obstacles)
    k mPrev mCurr

theorem envEffectiveRate_def {M : ℕ} (c fc B Pt σnSq τs τce τho : ℝ) (S L : ℕ)
    (kAbs : Fin S → ℝ) (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) :
    envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch pSBS reflectors pUE
        obstacles =
      effectiveTransitionRate τs τce τho
        (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
          obstacles) := by rfl

@[simp]
theorem envEffectiveRate_apply {M : ℕ} (c fc B Pt σnSq τs τce τho : ℝ) (S L : ℕ)
    (kAbs : Fin S → ℝ) (camYaw camPitch : Fin M → ℝ)
    (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) (k : ℕ) (mPrev mCurr : Fin M) :
    envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch pSBS reflectors pUE
        obstacles k mPrev mCurr =
      effectiveCapacity τs τce τho
        (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
          obstacles k mCurr) mPrev mCurr := by
  rw [envEffectiveRate_def, effectiveTransitionRate_apply]

/-- End-to-end DP proactive handover schedule $\hat{m}^{(T:T+T_{\mathrm{p}})}$ computed by
combining `envStaticCCM`, `envLosIndicator`, `envAchievableCapacity`, `envEffectiveRate`, and
reverse-chronological Bellman backtracking `proactiveHandoverSchedule`. -/
noncomputable def lmmEmmHandoverSchedule (M : ℕ) [NeZero M]
    (c fc B Pt σnSq τs τce τho : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (camYaw camPitch : Fin M → ℝ) (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox)
    (rMin : ℕ → ℝ) (mInit : Fin M) (Tp : ℕ) : ℕ → Fin M :=
  proactiveHandoverSchedule M τs τce τho
    (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE obstacles)
    rMin mInit Tp

theorem lmmEmmHandoverSchedule_def (M : ℕ) [NeZero M]
    (c fc B Pt σnSq τs τce τho : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (camYaw camPitch : Fin M → ℝ) (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox)
    (rMin : ℕ → ℝ) (mInit : Fin M) (Tp : ℕ) :
    lmmEmmHandoverSchedule M c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch pSBS reflectors
        pUE obstacles rMin mInit Tp =
      proactiveHandoverSchedule M τs τce τho
        (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
          obstacles) rMin mInit Tp := by rfl

/-- On the non-coincident physical domain, static NLoS capacity is nonnegative and sandwiches
`envAchievableCapacity` from below while static ideal capacity bounds it from above. -/
theorem envAchievableCapacity_nonneg_and_bounds {M : ℕ} {c fc B Pt σnSq : ℝ} {S L : ℕ}
    (hB : 0 ≤ B) (hPt : 0 ≤ Pt) (hσ : 0 < σnSq) (hc : 0 < c)
    (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s) (kAbs : Fin S → ℝ)
    (camYaw camPitch : Fin M → ℝ) (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox) {k : ℕ} {m : Fin M}
    (hUE : pUE k ≠ pSBS m)
    (href : ∀ l : Fin L, mirrorImagePoint (reflectors m l) (pUE k) ≠ pSBS m) :
    0 ≤ (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).2 ∧
    (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).2 ≤
      envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
        obstacles k m ∧
    envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
        obstacles k m ≤
      (envStaticCCM c fc B Pt σnSq S L kAbs pSBS reflectors pUE k m).1 := by
  simp only [envAchievableCapacity_apply, envStaticCCM_apply, envLosIndicator_apply]
  exact ⟨ccmMap_snd_nonneg hB hPt hσ hc hfs kAbs (pUE k) (pSBS m) href,
    ccmMap_snd_le_achievableCapacity _ hB hPt hσ hc hfs kAbs hUE href,
    achievableCapacity_ccmMap_le_fst _ hB hPt hσ hc hfs kAbs hUE href⟩

/-- Under physical slot timing $0 < \tau_s$ and $0 \le \tau_{\mathrm{ho}} \le \tau_s -
\tau_{\mathrm{ce}}$, any nonnegative link capacity $r_{\mathrm{curr}} \ge 0$ produces a
nonnegative `effectiveCapacity`. -/
theorem effectiveCapacity_nonneg {M : ℕ} {τs τce τho rCurr : ℝ} (hτs : 0 < τs)
    (hτho : 0 ≤ τho) (hdt : τho ≤ τs - τce) (hr : 0 ≤ rCurr) (mPrev mCurr : Fin M) :
    0 ≤ effectiveCapacity τs τce τho rCurr mPrev mCurr := by
  rw [effectiveCapacity_def, handoverCostCoeff_def]
  rcases eq_or_lt_of_le (le_trans hτho hdt) with hzero | hpos
  · rw [← hzero]
    simp
  · have hμ_le : τho / (τs - τce) ≤ 1 := (div_le_one hpos).mpr hdt
    have hμ_nn : 0 ≤ τho / (τs - τce) := div_nonneg hτho hpos.le
    have hprod_le : τho / (τs - τce) * handoverIndicator mPrev mCurr ≤ 1 := by
      calc τho / (τs - τce) * handoverIndicator mPrev mCurr
          ≤ 1 * 1 := mul_le_mul hμ_le (handoverIndicator_le_one mPrev mCurr)
              (handoverIndicator_nonneg mPrev mCurr) zero_le_one
        _ = 1 := one_mul 1
    exact mul_nonneg (mul_nonneg (div_nonneg hpos.le hτs.le) (by linarith)) hr

/-- Global optimality of the 4-step LMM-EMM handover pipeline: whenever at least one SBS
sequence satisfies the per-slot QoS constraints over horizon $0, \dots, T_{\mathrm{p}}$,
`lmmEmmHandoverSchedule` is QoS-compliant at every slot $k \le T_{\mathrm{p}}$ and maximizes
the cumulative effective capacity over all QoS-feasible SBS trajectories. -/
theorem lmmEmmHandoverSchedule_globally_optimal (M : ℕ) [NeZero M]
    (c fc B Pt σnSq τs τce τho : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (camYaw camPitch : Fin M → ℝ) (pSBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin M → Fin L → PlanarReflector)
    (pUE : ℕ → EuclideanSpace ℝ (Fin 3))
    (obstacles : ℕ → Fin M → Finset ObstacleBox)
    (rMin : ℕ → ℝ) (mInit : Fin M) (Tp : ℕ)
    (hfeas_exists : ∃ seq : ℕ → Fin M, ∀ k ≤ Tp,
      rMin k ≤ envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch pSBS
        reflectors pUE obstacles k (prevSBS mInit seq k) (seq k)) :
    let sched := lmmEmmHandoverSchedule M c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch
      pSBS reflectors pUE obstacles rMin mInit Tp
    (∀ k ≤ Tp, rMin k ≤ envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch
      pSBS reflectors pUE obstacles k (prevSBS mInit sched k) (sched k)) ∧
    ∀ seq : ℕ → Fin M,
      (∀ k ≤ Tp, rMin k ≤ envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch
        pSBS reflectors pUE obstacles k (prevSBS mInit seq k) (seq k)) →
      (∑ k ∈ Finset.range (Tp + 1),
        envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch pSBS reflectors pUE
          obstacles k (prevSBS mInit seq k) (seq k)) ≤
      ∑ k ∈ Finset.range (Tp + 1),
        envEffectiveRate c fc B Pt σnSq τs τce τho S L kAbs camYaw camPitch pSBS reflectors pUE
          obstacles k (prevSBS mInit sched k) (sched k) := by
  have hfeas_exists' : ∃ seq : ℕ → Fin M, ∀ k ≤ Tp,
      rMin k ≤ effectiveCapacity τs τce τho
        (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
          obstacles k (seq k)) (prevSBS mInit seq k) (seq k) := by
    simpa only [envEffectiveRate_apply] using hfeas_exists
  have hsol := proactiveHandoverSchedule_solves_problemP M τs τce τho
    (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE obstacles)
    rMin mInit Tp hfeas_exists'
  dsimp only at hsol ⊢
  rw [← lmmEmmHandoverSchedule_def] at hsol
  refine ⟨fun k hk ↦ by simpa only [envEffectiveRate_apply] using hsol.1 k hk, fun seq hseq ↦ ?_⟩
  have hseq' : ∀ k ≤ Tp, rMin k ≤ effectiveCapacity τs τce τho
      (envAchievableCapacity c fc B Pt σnSq S L kAbs camYaw camPitch pSBS reflectors pUE
        obstacles k (seq k)) (prevSBS mInit seq k) (seq k) := by
    simpa only [envEffectiveRate_apply] using hseq
  simpa only [envEffectiveRate_apply] using hsol.2 seq hseq'

/-! ### Multi-SBS, multi-slot intended-domain joint non-vacuity witness -/

/-- Dielectric planar reflectors ($\varepsilon = 4 > 1$) for the 2-SBS urban scenario:
horizontal planes $x_2 = -2$ for SBS `0` and $x_2 = -3$ for SBS `1`. -/
noncomputable def witnessReflector (m : Fin 2) (_ : Fin 1) : PlanarReflector where
  normal := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]
  offset := if m = 0 then -2 else -3
  roughness := 0
  permittivity := 4
  normal_norm := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

@[simp]
theorem witnessReflector_permittivity (m : Fin 2) (l : Fin 1) :
    (witnessReflector m l).permittivity = 4 := by rfl

/-- Positions of SBS `0` at $(0, 0, 0)$ and SBS `1` at $(0, 4, 0)$. -/
noncomputable def witnessSBSPos (m : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if m = 0 then (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 0]
  else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 4, 0]

theorem witnessSBSPos_def (m : Fin 2) :
    witnessSBSPos m =
      if m = 0 then (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 0]
      else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 4, 0] := by rfl

/-- Predicted UE trajectory moving from $(3, 0, 0)$ at slot $0$ to $(3, 4, 0)$ at slots
$k \ge 1$. -/
noncomputable def witnessUEPos (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3, 0, 0]
  else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3, 4, 0]

theorem witnessUEPos_def (k : ℕ) :
    witnessUEPos k =
      if k = 0 then (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3, 0, 0]
      else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3, 4, 0] := by rfl

/-- Dynamic obstacle in front of SBS `0` at slot $1$ occluding the UE at $(3, 4, 0)$ (camera
image coordinates $(-4 / 3, 0)$, obstacle depth $2 < 5$). -/
noncomputable def witnessBlockingBox : ObstacleBox :=
  ⟨-4 / 3, 0, 2, 1, 1⟩

/-- Non-occluding obstacle in SBS `1`'s field of view at slot $1$ (offset laterally at
$x_{\mathrm{obs}} = 2$, away from the UE's projected image coordinate $(0, 0)$). -/
noncomputable def witnessClearBox : ObstacleBox :=
  ⟨2, 0, 2, 1, 1⟩

/-- Predicted per-slot, per-SBS obstacle bounding-box sets in the 2-SBS urban scenario. -/
noncomputable def witnessObstacles (k : ℕ) (m : Fin 2) : Finset ObstacleBox :=
  if k = 1 then (if m = 0 then {witnessBlockingBox} else {witnessClearBox}) else ∅

theorem witnessObstacles_def (k : ℕ) (m : Fin 2) :
    witnessObstacles k m =
      if k = 1 then (if m = 0 then {witnessBlockingBox} else {witnessClearBox}) else ∅ := by rfl

private theorem witness_noncoincident (k : ℕ) (m : Fin 2) :
    witnessUEPos k ≠ witnessSBSPos m ∧
    ∀ l : Fin 1, mirrorImagePoint (witnessReflector m l) (witnessUEPos k) ≠ witnessSBSPos m := by
  have hue0 : witnessUEPos k 0 = 3 := by
    rw [witnessUEPos_def]; split_ifs <;> rfl
  have hsbs0 : witnessSBSPos m 0 = 0 := by
    rw [witnessSBSPos_def]; split_ifs <;> rfl
  refine ⟨fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; linarith, fun l h ↦ ?_⟩
  have hmir0 : mirrorImagePoint (witnessReflector m l) (witnessUEPos k) 0 = 3 := by
    rw [mirrorImagePoint_def, PiLp.sub_apply, PiLp.smul_apply, hue0]
    simp [witnessReflector]
  have h0 := congrArg (fun v ↦ v 0) h
  linarith

private theorem witness_los_slot1 :
    0 < cameraRelVec 0 0 (witnessUEPos 1) (witnessSBSPos 0) 2 ∧
    envLosIndicator (fun _ ↦ 0) (fun _ ↦ 0) witnessSBSPos witnessUEPos witnessObstacles 1 0 =
      false ∧
    envLosIndicator (fun _ ↦ 0) (fun _ ↦ 0) witnessSBSPos witnessUEPos witnessObstacles 1 1 =
      true := by
  have hrel0 : cameraRelVec 0 0 (witnessUEPos 1) (witnessSBSPos 0) = ![-4, 0, 3] := by
    ext i
    fin_cases i <;>
      simp [cameraRelVec_def, cameraRotMatrix_def, witnessUEPos_def, witnessSBSPos_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrel1 : cameraRelVec 0 0 (witnessUEPos 1) (witnessSBSPos 1) = ![0, 0, 3] := by
    ext i
    fin_cases i <;>
      simp [cameraRelVec_def, cameraRotMatrix_def, witnessUEPos_def, witnessSBSPos_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdist0 : ‖witnessUEPos 1 - witnessSBSPos 0‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [witnessUEPos_def, witnessSBSPos_def, ↓reduceIte, Fin.isValue, PiLp.sub_apply,
      WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [hrel0]; simp, ?_, ?_⟩
  · rw [envLosIndicator_apply, losIndicator_eq_false_iff]
    refine ⟨witnessBlockingBox, by simp [witnessObstacles_def], ?_⟩
    rw [isBlockedByObstacle_iff, inObstacleBox_iff, cameraImageCoords_fst, cameraImageCoords_snd,
      hrel0, hdist0]
    simp [witnessBlockingBox]
    norm_num
  · rw [envLosIndicator_apply, losIndicator_eq_true_iff]
    intro obs hobs
    have hobs_eq : obs = witnessClearBox := by
      simpa [witnessObstacles_def] using hobs
    subst hobs_eq
    rw [isBlockedByObstacle_iff, inObstacleBox_iff, cameraImageCoords_fst, hrel1]
    simp [witnessClearBox]
    norm_num

private theorem logb_two_eleven_tenths_gt : (1 / 8 : ℝ) < Real.logb 2 (11 / 10) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Real.log 2 < 8 * Real.log (11 / 10) := by
    have hlt : Real.log 2 < Real.log ((11 / 10 : ℝ) ^ 8) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at hlt
  rw [Real.logb, lt_div_iff₀ hlog2]
  linarith

private theorem witness_ideal_ge_one_eighth {k : ℕ} {m : Fin 2}
    (hdist : ‖witnessUEPos k - witnessSBSPos m‖ = 3) :
    (1 / 8 : ℝ) ≤
      (ccmMap 1 10 1 100 1 1 1 (fun _ ↦ 0) (witnessUEPos k) (witnessSBSPos m)
        (witnessReflector m)).1 := by
  rw [ccmMap_fst, idealCapacity_succ, Fin.sum_univ_one, Fin.sum_univ_one, one_mul]
  have hfs : subcarrierFreq 10 1 1 0 = 21 / 2 := by
    rw [subcarrierFreq_def]; norm_num
  have hβ0 : (1 / 1000 : ℝ) ≤ geometricLSFC 1 10 1 1 1 (fun _ ↦ 0) (witnessUEPos k)
      (witnessSBSPos m) (witnessReflector m) 0 0 := by
    rw [geometricLSFC_zero, pathGain_def, hfs, hdist]
    norm_num
    have hpi_inv : (1 / 4 : ℝ) < 1 / Real.pi :=
      one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_four
    rw [inv_eq_one_div]
    linarith
  have hβ1 : 0 ≤ geometricLSFC 1 10 1 1 1 (fun _ ↦ 0) (witnessUEPos k)
      (witnessSBSPos m) (witnessReflector m) (0 : Fin 1).succ 0 :=
    geometricLSFC_nonneg zero_lt_one (by rw [hfs]; norm_num) (fun _ ↦ 0)
      (witness_noncoincident k m).1 (witness_noncoincident k m).2 (0 : Fin 1).succ
  have harg : (11 / 10 : ℝ) ≤
      1 + 100 / 1 * (geometricLSFC 1 10 1 1 1 (fun _ ↦ 0) (witnessUEPos k) (witnessSBSPos m)
        (witnessReflector m) 0 0 +
        geometricLSFC 1 10 1 1 1 (fun _ ↦ 0) (witnessUEPos k) (witnessSBSPos m)
          (witnessReflector m) (0 : Fin 1).succ 0) := by linarith
  exact logb_two_eleven_tenths_gt.le.trans
    ((Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr harg)

/-- Intended-domain joint non-vacuity theorem on the 2-SBS, 2-slot (`M = 2`, `Tp = 1`, `S = 1`,
`L = 1`) 3D scenario with positive QoS threshold $R_{\min} = 1 / 20$: simultaneously verifies
(1) physical dielectric permittivities $\varepsilon > 1$, (2) strictly interior handover timing
$0 < \tau_{\mathrm{ho}} < \tau_s - \tau_{\mathrm{ce}}$, (3) UE–SBS and mirror-image
non-coincidence across all slots and SBSs, (4) dynamic camera-frame blockage of SBS `0` at slot
$1$ while SBS `1` remains unblocked, and (5) `dpOptimalValue ≠ ⊥` together with per-slot QoS
feasibility and global cumulative-rate optimality of `lmmEmmHandoverSchedule`. -/
theorem intendedDomain_witness_joint_nonvacuity :
    let rEff := envEffectiveRate 1 10 1 100 1 10 1 2 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      witnessSBSPos witnessReflector witnessUEPos witnessObstacles
    let sched := lmmEmmHandoverSchedule 2 1 10 1 100 1 10 1 2 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) witnessSBSPos witnessReflector witnessUEPos witnessObstacles
      (fun _ ↦ 1 / 20) 0 1
    (∀ m : Fin 2, ∀ l : Fin 1, 1 < (witnessReflector m l).permittivity) ∧
    ((0 : ℝ) < 2 ∧ (2 : ℝ) < 10 - 1) ∧
    (∀ k : ℕ, ∀ m : Fin 2, witnessUEPos k ≠ witnessSBSPos m ∧
      ∀ l : Fin 1, mirrorImagePoint (witnessReflector m l) (witnessUEPos k) ≠ witnessSBSPos m) ∧
    (0 < cameraRelVec 0 0 (witnessUEPos 1) (witnessSBSPos 0) 2 ∧
      envLosIndicator (fun _ ↦ 0) (fun _ ↦ 0) witnessSBSPos witnessUEPos witnessObstacles 1 0 =
        false ∧
      envLosIndicator (fun _ ↦ 0) (fun _ ↦ 0) witnessSBSPos witnessUEPos witnessObstacles 1 1 =
        true) ∧
    dpOptimalValue 2 rEff (fun _ _ _ ↦ 1 / 20) 0 1 ≠ ⊥ ∧
    (∀ k ≤ 1, (1 / 20 : ℝ) ≤ rEff k (prevSBS 0 sched k) (sched k)) ∧
    ∀ seq : ℕ → Fin 2, (∀ k ≤ 1, (1 / 20 : ℝ) ≤ rEff k (prevSBS 0 seq k) (seq k)) →
      (∑ k ∈ Finset.range 2, rEff k (prevSBS 0 seq k) (seq k)) ≤
        ∑ k ∈ Finset.range 2, rEff k (prevSBS 0 sched k) (sched k) := by
  intro rEff sched
  let seqHo : ℕ → Fin 2 := fun k ↦ if k = 0 then 0 else 1
  have hdist00 : ‖witnessUEPos 0 - witnessSBSPos 0‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [witnessUEPos_def, witnessSBSPos_def, ↓reduceIte, Fin.isValue, PiLp.sub_apply,
      WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist11 : ‖witnessUEPos 1 - witnessSBSPos 1‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [witnessUEPos_def, witnessSBSPos_def, (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, Fin.isValue, PiLp.sub_apply, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfeas_seqHo : ∀ k ≤ 1, (1 / 20 : ℝ) ≤ rEff k (prevSBS 0 seqHo k) (seqHo k) := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have hlos00 : envLosIndicator (fun _ ↦ 0) (fun _ ↦ 0) witnessSBSPos witnessUEPos
          witnessObstacles 0 0 = true := by
        rw [envLosIndicator_apply, witnessObstacles_def]; simp
      have hcap00 : (1 / 8 : ℝ) ≤ envAchievableCapacity 1 10 1 100 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) witnessSBSPos witnessReflector witnessUEPos witnessObstacles 0 0 := by
        rw [envAchievableCapacity_apply, hlos00, achievableCapacity_true, envStaticCCM_apply]
        exact witness_ideal_ge_one_eighth hdist00
      have hp0 : prevSBS 0 seqHo 0 = 0 := prevSBS_zero 0 seqHo
      have hs0 : seqHo 0 = 0 := rfl
      rw [hp0, hs0]
      simp only [rEff, envEffectiveRate_apply, effectiveCapacity_self]
      linarith
    · have hcap11 : (1 / 8 : ℝ) ≤ envAchievableCapacity 1 10 1 100 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) witnessSBSPos witnessReflector witnessUEPos witnessObstacles 1 1 := by
        rw [envAchievableCapacity_apply, witness_los_slot1.2.2, achievableCapacity_true,
          envStaticCCM_apply]
        exact witness_ideal_ge_one_eighth hdist11
      have hp1 : prevSBS 0 seqHo 1 = 0 := by rw [prevSBS_succ]; rfl
      have hs1 : seqHo 1 = 1 := rfl
      rw [hp1, hs1]
      simp only [rEff, envEffectiveRate_apply, effectiveCapacity_def, handoverCostCoeff_def,
        handoverIndicator_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      linarith
  have hne_bot : dpOptimalValue 2 rEff (fun _ _ _ ↦ 1 / 20) 0 1 ≠ ⊥ :=
    (dpOptimalValue_ne_bot_iff 2 rEff (fun _ _ _ ↦ 1 / 20) 0 1).mpr
      ⟨seqHo, (isQoSFeasible_iff _ _ _ _ _).mpr hfeas_seqHo⟩
  have hopt := lmmEmmHandoverSchedule_globally_optimal 2 1 10 1 100 1 10 1 2 1 1 (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) witnessSBSPos witnessReflector witnessUEPos witnessObstacles
    (fun _ ↦ 1 / 20) 0 1 ⟨seqHo, hfeas_seqHo⟩
  exact ⟨fun m l ↦ by simp, by norm_num, witness_noncoincident, witness_los_slot1,
    hne_bot, hopt.1, hopt.2⟩

end Papers.arxiv_2607_09795
