module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_10632.LowOrderStrangIDP

/-!
# Monolithic Convex Limiting (MCL) and Strang-MCL Invariant Domain Preservation

Raw antidiffusive fluxes `f_{ij}` and recovery of the consistent Galerkin semi-discretization,
componentwise local discrete maximum principle (DMP) bounding fluxes `f_{ij}^{\phi,*}`,
quadratic realizability correction factor `\alpha_{ij}^{\mathrm{IDP}}`, proof that the
flux-corrected bar states `\bar{u}_{ij}^{\mathrm{IDP}}, \bar{u}_{ji}^{\mathrm{IDP}}` belong to
`\mathcal{R}_1`, and end-to-end invariant-domain preservation (IDP) of the full Strang-MCL
backward-in-energy scheme.

## Main declarations

* Raw antidiffusive fluxes & CG recovery: `lumpedEnergyDeriv`, `consistentGalerkinRHS`,
  `consistentEnergyDeriv`, `consistentEnergyDeriv_solves_galerkin`, `rawAntidiffusiveFlux`,
  `rawAntidiffusiveFlux_skew`, `highOrderBarState`, `highOrderBarState_flux_identity`,
  `cg_recovery_from_rawAntidiffusiveFlux`, `cg_exact_from_consistentEnergyDeriv`.
* Componentwise DMP flux limiting: `scalarLocalMax`, `scalarLocalMin`,
  `scalarBoundingFluxMin`, `scalarBoundingFluxMax`, `limitedScalarFlux`,
  `scalarBoundingFluxMin_skew`, `scalarBoundingFluxMax_skew`, `limitedScalarFlux_skew`,
  `scalarBoundingFlux_signs`, `limitedScalarBarState_mem_bounds`, `scalarLocalMin_pos`,
  `assembledScalarLimitedFlux`, `assembledScalarLimitedFlux_skew`,
  `assembledScalarLimitedFlux_mem_bounds`, `assembledLimitedFlux`, `assembledLimitedFlux_skew`.
* Realizable velocity limiting, assembled MCL operator & Strang-MCL IDP: `mclSafetyEps`,
  `mclQuadPoly`, `mclMarginQ`, `mclReducedMarginQ`, `mclUpperBoundR`, `mclCorrectionFactor`,
  `mclBarState`, `mclCorrectionFactor_symm`, `mclCorrectionFactor_pos_and_le_one`,
  `mclQuadPoly_le_mul_upperBoundR`, `mclQuadPoly_lt_marginQ`, `mclBarState_mem_realizable`,
  `assembledMCLBarState`, `assembledMCLBarState_mem_realizable`, `lumpedMCLBarState`,
  `consistentMCLBarState`, `lumpedMCLBarState_mem_realizable`,
  `consistentMCLBarState_mem_realizable`, `lumpedEulerMCLStage`, `consistentEulerMCLStage`,
  `strangMCL_step_mem_realizable`, `backwardEnergyTrajectory`, `strangMCLTrajectory`,
  `strangMCLTrajectory_mem_realizable`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:MCL}`, lines 533–676 of
  `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2603_10632

/-! ### 1. Raw Antidiffusive Fluxes and Consistent Galerkin Recovery -/

/-- Lumped-mass approximation `\mathrm{d}_E(Su)_i^L = \frac{1}{m_i}(m_i^\sigma u_i -
\sum_{j \in \mathcal{N}_i^*} [d_{ij}(u_j - u_i) - (\mathbf{f}_j - \mathbf{f}_i) \cdot
\mathbf{c}_{ij}])` (`0` when `m_i = 0`). -/
def lumpedEnergyDeriv {d N_h : ℕ} (m mT : Fin N_h → ℝ)
    (dMat : Fin N_h → Fin N_h → ℝ) (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d))
    (stencilPunc : Fin N_h → Finset (Fin N_h)) (u : Fin N_h → M1State d)
    (i : Fin N_h) : M1State d :=
  if m i = 0 then 0
  else (1 / m i) •
    (scatteringDiagApply (mT i) (u i) -
      ∑ j ∈ stencilPunc i,
        (dMat i j • (u j - u i) - (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j))))

theorem lumpedEnergyDeriv_def {d N_h : ℕ} (m mT : Fin N_h → ℝ)
    (dMat : Fin N_h → Fin N_h → ℝ) (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d))
    (stencilPunc : Fin N_h → Finset (Fin N_h)) (u : Fin N_h → M1State d)
    (i : Fin N_h) :
    lumpedEnergyDeriv m mT dMat cMat stencilPunc u i =
      if m i = 0 then 0
      else (1 / m i) •
        (scatteringDiagApply (mT i) (u i) -
          ∑ j ∈ stencilPunc i,
            (dMat i j • (u j - u i) -
              (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j)))) := by rfl

/-- Raw antidiffusive flux
`f_{ij} = -m_{ij} (\mathrm{d}_E(Su)_i - \mathrm{d}_E(Su)_j) +
(d_{ij} + m_{ij}^\sigma)(u_i - u_j)`. -/
def rawAntidiffusiveFlux {d : ℕ} (m_ij d_ij mT_ij : ℝ)
    (dESu_i dESu_j u_i u_j : M1State d) : M1State d :=
  (-m_ij) • (dESu_i - dESu_j) + d_ij • (u_i - u_j) + scatteringDiagApply mT_ij (u_i - u_j)

theorem rawAntidiffusiveFlux_def {d : ℕ} (m_ij d_ij mT_ij : ℝ)
    (dESu_i dESu_j u_i u_j : M1State d) :
    rawAntidiffusiveFlux m_ij d_ij mT_ij dESu_i dESu_j u_i u_j =
      (-m_ij) • (dESu_i - dESu_j) + d_ij • (u_i - u_j) +
        scatteringDiagApply mT_ij (u_i - u_j) := by rfl

/-- Skew-symmetry `f_{ij} = -f_{ji}` of raw antidiffusive fluxes under symmetric mass and
viscosity matrices (`m_{ij} = m_{ji}`, `d_{ij} = d_{ji}`, `m_{ij}^T = m_{ji}^T`). -/
theorem rawAntidiffusiveFlux_skew {d : ℕ} {m_ij m_ji d_ij d_ji mT_ij mT_ji : ℝ}
    (hm : m_ij = m_ji) (hd : d_ij = d_ji) (hmT : mT_ij = mT_ji)
    (dESu_i dESu_j u_i u_j : M1State d) :
    rawAntidiffusiveFlux m_ij d_ij mT_ij dESu_i dESu_j u_i u_j =
      -rawAntidiffusiveFlux m_ji d_ji mT_ji dESu_j dESu_i u_j u_i := by
  rw [rawAntidiffusiveFlux_def, rawAntidiffusiveFlux_def, hm, hd, hmT]
  refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_)
  · simp [scatteringDiagApply_def]; ring
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_sub, Prod.smul_snd, WithLp.ofLp_add,
      WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.neg_apply,
      Pi.sub_apply, Pi.smul_apply, scatteringDiagApply_def, smul_eq_mul]
    ring

/-- High-order bar state `\bar{u}_{ij}^H = \bar{u}_{ij} + \frac{f_{ij}}{2 d_{ij}}`
(`0` when `d_{ij} = 0`). -/
def highOrderBarState {d : ℕ} (d_ij : ℝ) (uBar_ij f_ij : M1State d) : M1State d :=
  if d_ij = 0 then 0 else uBar_ij + (1 / (2 * d_ij)) • f_ij

theorem highOrderBarState_def {d : ℕ} (d_ij : ℝ) (uBar_ij f_ij : M1State d) :
    highOrderBarState d_ij uBar_ij f_ij =
      if d_ij = 0 then 0 else uBar_ij + (1 / (2 * d_ij)) • f_ij := by rfl

/-- Target high-order flux identity:
`d_{ij}(u_j - u_i) - (\mathbf{f}_j - \mathbf{f}_i) \cdot \mathbf{c}_{ij} + f_{ij} =
2 d_{ij} (\bar{u}_{ij}^H - u_i)` for `d_{ij} ≠ 0`. -/
theorem highOrderBarState_flux_identity {d : ℕ} {d_ij : ℝ} (hd : d_ij ≠ 0)
    (c_ij : EuclideanSpace ℝ (Fin d)) (u_i u_j f_ij : M1State d) :
    d_ij • (u_j - u_i) - (m1FluxVec u_j c_ij - m1FluxVec u_i c_ij) + f_ij =
      (2 * d_ij) •
        (highOrderBarState d_ij (lowOrderBarState d_ij c_ij u_i u_j) f_ij - u_i) := by
  rw [highOrderBarState_def, lowOrderBarState_def, ite_eq_right hd, ite_eq_right hd]
  refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_)
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp [hd]; ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hd]; ring

/-- Recovery of the consistent Galerkin semi-discretization from the low-order GLF scheme plus
raw antidiffusive fluxes: using row-sum lumping `∑_{j ∈ \mathcal{N}_i} m_{ij} = m_i`,
`∑_{j ∈ \mathcal{N}_i} m_{ij}^T = m_i^T`, `∑_{j ∈ \mathcal{N}_i} d_{ij} = 0`, and
`∑_{j ∈ \mathcal{N}_i} \mathbf{c}_{ij} = 0`, adding `∑_{j ∈ \mathcal{N}_i^*} f_{ij}` to the
low-order operator reproduces the consistent Galerkin right-hand side. -/
theorem cg_recovery_from_rawAntidiffusiveFlux {d N_h : ℕ}
    (mMat mTMat : Fin N_h → Fin N_h → ℝ) (m mT : Fin N_h → ℝ)
    (dMat : Fin N_h → Fin N_h → ℝ) (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d))
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h)
    (hsplit : ∀ g : Fin N_h → M1State d,
      ∑ j ∈ stencil i, g j = g i + ∑ j ∈ stencilPunc i, g j)
    (hm_sum : ∑ j ∈ stencil i, mMat i j = m i)
    (hmT_sum : ∑ j ∈ stencil i, mTMat i j = mT i)
    (hc_sum : ∑ j ∈ stencil i, cMat i j = 0)
    (dESu u : Fin N_h → M1State d) :
    (lowOrderSemiDiscreteRHS dMat cMat mT stencilPunc u i +
        ∑ j ∈ stencilPunc i,
          rawAntidiffusiveFlux (mMat i j) (dMat i j) (mTMat i j) (dESu i) (dESu j) (u i) (u j)) +
      m i • dESu i =
    ∑ j ∈ stencil i,
      (mMat i j • dESu j - m1FluxVec (u j) (cMat i j) -
        scatteringDiagApply (mTMat i j) (u j)) := by
  have hdiag_f :
      rawAntidiffusiveFlux (mMat i i) (dMat i i) (mTMat i i) (dESu i) (dESu i) (u i) (u i) = 0 := by
    ext <;> simp [rawAntidiffusiveFlux_def, scatteringDiagApply_def]
  have hf_sum :
      ∑ j ∈ stencilPunc i,
        rawAntidiffusiveFlux (mMat i j) (dMat i j) (mTMat i j) (dESu i) (dESu j) (u i) (u j) =
      ∑ j ∈ stencil i,
        rawAntidiffusiveFlux (mMat i j) (dMat i j) (mTMat i j) (dESu i) (dESu j) (u i) (u j) := by
    rw [hsplit, hdiag_f, zero_add]
  have hlo_diag :
      dMat i i • (u i - u i) - (m1FluxVec (u i) (cMat i i) - m1FluxVec (u i) (cMat i i)) = 0 := by
    ext <;> simp
  have hlo_sum :
      ∑ j ∈ stencilPunc i,
        (dMat i j • (u j - u i) - (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j))) =
      ∑ j ∈ stencil i,
        (dMat i j • (u j - u i) - (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j))) := by
    rw [hsplit, hlo_diag, zero_add]
  have hc_flux_const : ∑ j ∈ stencil i, m1FluxVec (u i) (cMat i j) = 0 := by
    refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_)
    · simp only [Prod.fst_sum, m1FluxVec_def, Prod.fst_zero]
      rw [← inner_sum, hc_sum, inner_zero_right]
    · simp only [Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply, Prod.snd_zero,
        WithLp.ofLp_zero, Pi.zero_apply, m1FluxVec_def]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← Finset.mul_sum]
      have hcoord : ∑ j ∈ stencil i, (cMat i j).ofLp l = 0 := by
        have h0 : (∑ j ∈ stencil i, cMat i j).ofLp l = 0 := by rw [hc_sum]; rfl
        simpa using h0
      rw [hcoord, mul_zero]
  have hm_smul : ∑ j ∈ stencil i, (-mMat i j) • dESu i = -(m i • dESu i) := by
    rw [← Finset.sum_smul, Finset.sum_neg_distrib, hm_sum, neg_smul]
  have hmT_scat :
      ∑ j ∈ stencil i, scatteringDiagApply (mTMat i j) (u i) =
        scatteringDiagApply (mT i) (u i) := by
    refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_)
    · simp [Prod.fst_sum, scatteringDiagApply_def]
    · simp only [Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        scatteringDiagApply_def, smul_eq_mul]
      rw [← Finset.sum_mul, hmT_sum]
  rw [lowOrderSemiDiscreteRHS_def, hf_sum, hlo_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  have hterm :
      ∑ j ∈ stencil i,
        ((dMat i j • (u j - u i) - (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j))) +
          rawAntidiffusiveFlux (mMat i j) (dMat i j) (mTMat i j) (dESu i) (dESu j) (u i) (u j)) =
      ∑ j ∈ stencil i,
        ((-mMat i j) • dESu i + m1FluxVec (u i) (cMat i j) +
          scatteringDiagApply (mTMat i j) (u i) +
          (mMat i j • dESu j - m1FluxVec (u j) (cMat i j) -
            scatteringDiagApply (mTMat i j) (u j))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_) <;>
      simp [rawAntidiffusiveFlux_def, scatteringDiagApply_def] <;> ring
  rw [hterm]
  simp_rw [Finset.sum_add_distrib]
  rw [hm_smul, hc_flux_const, hmT_scat]
  abel

/-! ### 2. Scalar Local Bounds and Componentwise MCL Flux Limiting -/

/-- Local upper bound `\phi_i^{\max} = \max\{\max_{j \in \mathcal{N}_i} \phi_j,
\max_{j \in \mathcal{N}_i^*} \bar{\phi}_{ij}\}` anchored at `\phi_i`. -/
def scalarLocalMax {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h) : ℝ :=
  max ((stencil i).fold max (φ i) φ) ((stencilPunc i).fold max (φ i) (fun j ↦ φBar i j))

theorem scalarLocalMax_def {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h) :
    scalarLocalMax φ φBar stencil stencilPunc i =
      max ((stencil i).fold max (φ i) φ) ((stencilPunc i).fold max (φ i) (fun j ↦ φBar i j)) := by
  rfl

/-- Local lower bound `\phi_i^{\min} = \min\{\min_{j \in \mathcal{N}_i} \phi_j,
\min_{j \in \mathcal{N}_i^*} \bar{\phi}_{ij}\}` anchored at `\phi_i`. -/
def scalarLocalMin {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h) : ℝ :=
  min ((stencil i).fold min (φ i) φ) ((stencilPunc i).fold min (φ i) (fun j ↦ φBar i j))

theorem scalarLocalMin_def {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h) :
    scalarLocalMin φ φBar stencil stencilPunc i =
      min ((stencil i).fold min (φ i) φ) ((stencilPunc i).fold min (φ i) (fun j ↦ φBar i j)) := by
  rfl

private lemma le_fold_max_self {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private lemma mem_le_fold_max {α : Type*} {s : Finset α} (b : ℝ) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : f x ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private lemma fold_min_le_self {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    s.fold min b f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact (min_le_right _ _).trans ih

private lemma fold_min_le_mem {α : Type*} {s : Finset α} (b : ℝ) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : s.fold min b f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxs)

theorem self_le_scalarLocalMax {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h) :
    φ i ≤ scalarLocalMax φ φBar stencil stencilPunc i :=
  (le_fold_max_self _ _ _).trans (le_max_left _ _)

theorem scalarLocalMin_le_self {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) (i : Fin N_h) :
    scalarLocalMin φ φBar stencil stencilPunc i ≤ φ i :=
  (min_le_left _ _).trans (fold_min_le_self _ _ _)

theorem bar_le_scalarLocalMax {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) {i j : Fin N_h}
    (hj : j ∈ stencilPunc i) :
    φBar i j ≤ scalarLocalMax φ φBar stencil stencilPunc i :=
  (mem_le_fold_max _ _ hj).trans (le_max_right _ _)

theorem scalarLocalMin_le_bar {N_h : ℕ} (φ : Fin N_h → ℝ) (φBar : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h)) {i j : Fin N_h}
    (hj : j ∈ stencilPunc i) :
    scalarLocalMin φ φBar stencil stencilPunc i ≤ φBar i j :=
  (min_le_right _ _).trans (fold_min_le_mem _ _ hj)

/-- Lower bounding flux `f_{ij}^{\phi,\min} = 2 d_{ij} \max\{\phi_i^{\min} - \bar{\phi}_{ij},
\bar{\phi}_{ji} - \phi_j^{\max}\}`. -/
def scalarBoundingFluxMin (d_ij φMin_i φMax_j φBar_ij φBar_ji : ℝ) : ℝ :=
  2 * d_ij * max (φMin_i - φBar_ij) (φBar_ji - φMax_j)

theorem scalarBoundingFluxMin_def (d_ij φMin_i φMax_j φBar_ij φBar_ji : ℝ) :
    scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji =
      2 * d_ij * max (φMin_i - φBar_ij) (φBar_ji - φMax_j) := by rfl

/-- Upper bounding flux `f_{ij}^{\phi,\max} = 2 d_{ij} \min\{\phi_i^{\max} - \bar{\phi}_{ij},
\bar{\phi}_{ji} - \phi_j^{\min}\}`. -/
def scalarBoundingFluxMax (d_ij φMax_i φMin_j φBar_ij φBar_ji : ℝ) : ℝ :=
  2 * d_ij * min (φMax_i - φBar_ij) (φBar_ji - φMin_j)

theorem scalarBoundingFluxMax_def (d_ij φMax_i φMin_j φBar_ij φBar_ji : ℝ) :
    scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji =
      2 * d_ij * min (φMax_i - φBar_ij) (φBar_ji - φMin_j) := by rfl

/-- Componentwise MCL limited antidiffusive flux
`f_{ij}^{\phi,*} = \max\{f_{ij}^{\phi,\min}, \min\{f_{ij}^{\phi,\max}, f_{ij}^\phi\}\}`. -/
def limitedScalarFlux (fMin fMax fRaw : ℝ) : ℝ :=
  max fMin (min fMax fRaw)

theorem limitedScalarFlux_def (fMin fMax fRaw : ℝ) :
    limitedScalarFlux fMin fMax fRaw = max fMin (min fMax fRaw) := by rfl

/-- Skew-symmetry `f_{ij}^{\phi,\min} = -f_{ji}^{\phi,\max}` when `d_{ij} = d_{ji}`. -/
theorem scalarBoundingFluxMin_skew {d_ij d_ji : ℝ} (hd : d_ij = d_ji)
    (φMin_i φMax_j φBar_ij φBar_ji : ℝ) :
    scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji =
      -scalarBoundingFluxMax d_ji φMax_j φMin_i φBar_ji φBar_ij := by
  rw [scalarBoundingFluxMin_def, scalarBoundingFluxMax_def, hd]
  rcases le_total (φMin_i - φBar_ij) (φBar_ji - φMax_j) with h | h
  · have h' : φBar_ij - φMin_i ≥ φMax_j - φBar_ji := by linarith
    rw [max_eq_right h, min_eq_left h']
    ring
  · have h' : φBar_ij - φMin_i ≤ φMax_j - φBar_ji := by linarith
    rw [max_eq_left h, min_eq_right h']
    ring

/-- Skew-symmetry `f_{ij}^{\phi,\max} = -f_{ji}^{\phi,\min}` when `d_{ij} = d_{ji}`. -/
theorem scalarBoundingFluxMax_skew {d_ij d_ji : ℝ} (hd : d_ij = d_ji)
    (φMax_i φMin_j φBar_ij φBar_ji : ℝ) :
    scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji =
      -scalarBoundingFluxMin d_ji φMin_j φMax_i φBar_ji φBar_ij := by
  rw [scalarBoundingFluxMin_skew hd.symm, neg_neg]

/-- Discrete conservation / skew-symmetry `f_{ij}^{\phi,*} = -f_{ji}^{\phi,*}` of the MCL
limited scalar flux when `d_{ij} = d_{ji}`, `f_{ij}^\phi = -f_{ji}^\phi`, and
`f_{ji}^{\phi,\min} ≤ f_{ji}^{\phi,\max}`. -/
theorem limitedScalarFlux_skew {d_ij d_ji : ℝ} (hd : d_ij = d_ji)
    (φMin_i φMax_i φMin_j φMax_j φBar_ij φBar_ji fRaw_ij fRaw_ji : ℝ)
    (hf : fRaw_ij = -fRaw_ji)
    (hBA : scalarBoundingFluxMin d_ji φMin_j φMax_i φBar_ji φBar_ij ≤
      scalarBoundingFluxMax d_ji φMax_j φMin_i φBar_ji φBar_ij) :
    limitedScalarFlux
      (scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji)
      (scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji) fRaw_ij =
    -limitedScalarFlux
      (scalarBoundingFluxMin d_ji φMin_j φMax_i φBar_ji φBar_ij)
      (scalarBoundingFluxMax d_ji φMax_j φMin_i φBar_ji φBar_ij) fRaw_ji := by
  rw [limitedScalarFlux_def, limitedScalarFlux_def,
    scalarBoundingFluxMin_skew hd, scalarBoundingFluxMax_skew hd, hf]
  set A := scalarBoundingFluxMax d_ji φMax_j φMin_i φBar_ji φBar_ij
  set B := scalarBoundingFluxMin d_ji φMin_j φMax_i φBar_ji φBar_ij
  have hneg_min : ∀ x y : ℝ, -min x y = max (-x) (-y) := fun x y ↦ by
    rcases le_total x y with h | h <;> simp [h]
  have hneg_max : ∀ x y : ℝ, -max x y = min (-x) (-y) := fun x y ↦ by
    rcases le_total x y with h | h <;> simp [h]
  have hAB : -A ≤ -B := neg_le_neg hBA
  rw [hneg_max, hneg_min]
  rcases le_total (-A) (-fRaw_ji) with h1 | h1 <;>
    rcases le_total (-B) (-fRaw_ji) with h2 | h2
  · rw [min_eq_left h2, max_eq_right hAB, max_eq_right h1, min_eq_left h2]
  · rw [min_eq_right h2, max_eq_right h1, min_eq_right h2]
  · rw [min_eq_left h2, max_eq_right hAB, max_eq_left h1, min_eq_right hAB]; linarith
  · rw [min_eq_right h2, max_eq_left h1, min_eq_right hAB]

/-- Sign bounds `f_{ij}^{\phi,\min} ≤ 0 ≤ f_{ij}^{\phi,\max}` when `0 ≤ d_{ij}` and
`\bar{\phi}_{ij} \in [\phi_i^{\min}, \phi_i^{\max}]`,
`\bar{\phi}_{ji} \in [\phi_j^{\min}, \phi_j^{\max}]`. -/
theorem scalarBoundingFlux_signs {d_ij φMin_i φMax_i φMin_j φMax_j φBar_ij φBar_ji : ℝ}
    (hd : 0 ≤ d_ij) (h1 : φMin_i ≤ φBar_ij) (h2 : φBar_ij ≤ φMax_i)
    (h3 : φMin_j ≤ φBar_ji) (h4 : φBar_ji ≤ φMax_j) :
    scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji ≤ 0 ∧
      0 ≤ scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji := by
  rw [scalarBoundingFluxMin_def, scalarBoundingFluxMax_def]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) (max_le (by linarith) (by linarith)),
    mul_nonneg (by linarith) (le_min (by linarith) (by linarith))⟩

/-- Local discrete maximum principle (DMP) for scalar MCL bar states: for `0 < d_{ij}`,
`\bar{\phi}_{ij}^* = \bar{\phi}_{ij} + f_{ij}^{\phi,*} / (2 d_{ij})
\in [\phi_i^{\min}, \phi_i^{\max}]` and
`\bar{\phi}_{ji}^* = \bar{\phi}_{ji} - f_{ij}^{\phi,*} / (2 d_{ij})
\in [\phi_j^{\min}, \phi_j^{\max}]`. -/
theorem limitedScalarBarState_mem_bounds
    {d_ij φMin_i φMax_i φMin_j φMax_j φBar_ij φBar_ji fRaw_ij : ℝ}
    (hd : 0 < d_ij) (h1 : φMin_i ≤ φBar_ij) (h2 : φBar_ij ≤ φMax_i)
    (h3 : φMin_j ≤ φBar_ji) (h4 : φBar_ji ≤ φMax_j) :
    let fStar := limitedScalarFlux
      (scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji)
      (scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji) fRaw_ij
    φMin_i ≤ φBar_ij + fStar / (2 * d_ij) ∧ φBar_ij + fStar / (2 * d_ij) ≤ φMax_i ∧
      φMin_j ≤ φBar_ji - fStar / (2 * d_ij) ∧ φBar_ji - fStar / (2 * d_ij) ≤ φMax_j := by
  intro fStar
  have hsigns := scalarBoundingFlux_signs hd.le h1 h2 h3 h4
  have hf_ge : scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji ≤ fStar :=
    le_max_left _ _
  have hf_le : fStar ≤ scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji :=
    max_le (hsigns.1.trans hsigns.2) (min_le_left _ _)
  have h2d : 0 < 2 * d_ij := by linarith
  have hlo1 : φMin_i - φBar_ij ≤ fStar / (2 * d_ij) := by
    rw [le_div_iff₀ h2d]
    have hm := (le_max_left (φMin_i - φBar_ij) (φBar_ji - φMax_j))
    have hm2 : 2 * d_ij * (φMin_i - φBar_ij) ≤
        scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji :=
      mul_le_mul_of_nonneg_left hm h2d.le
    linarith
  have hlo2 : φBar_ji - φMax_j ≤ fStar / (2 * d_ij) := by
    rw [le_div_iff₀ h2d]
    have hm := (le_max_right (φMin_i - φBar_ij) (φBar_ji - φMax_j))
    have hm2 : 2 * d_ij * (φBar_ji - φMax_j) ≤
        scalarBoundingFluxMin d_ij φMin_i φMax_j φBar_ij φBar_ji :=
      mul_le_mul_of_nonneg_left hm h2d.le
    linarith
  have hhi1 : fStar / (2 * d_ij) ≤ φMax_i - φBar_ij := by
    rw [div_le_iff₀ h2d]
    have hm := (min_le_left (φMax_i - φBar_ij) (φBar_ji - φMin_j))
    have hm2 : scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji ≤
        2 * d_ij * (φMax_i - φBar_ij) :=
      mul_le_mul_of_nonneg_left hm h2d.le
    linarith
  have hhi2 : fStar / (2 * d_ij) ≤ φBar_ji - φMin_j := by
    rw [div_le_iff₀ h2d]
    have hm := (min_le_right (φMax_i - φBar_ij) (φBar_ji - φMin_j))
    have hm2 : scalarBoundingFluxMax d_ij φMax_i φMin_j φBar_ij φBar_ji ≤
        2 * d_ij * (φBar_ji - φMin_j) :=
      mul_le_mul_of_nonneg_left hm h2d.le
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Strict positivity of the local lower bound `\psi_i^{(0),\min} > 0` whenever all nodal
zeroth moments in `\mathcal{N}_i` and low-order bar zeroth moments in `\mathcal{N}_i^*` are
strictly positive. -/
theorem scalarLocalMin_pos {N_h : ℕ} {φ : Fin N_h → ℝ} {φBar : Fin N_h → Fin N_h → ℝ}
    {stencil stencilPunc : Fin N_h → Finset (Fin N_h)} {i : Fin N_h}
    (hφ_i : 0 < φ i) (hφ_st : ∀ j ∈ stencil i, 0 < φ j)
    (hφBar_st : ∀ j ∈ stencilPunc i, 0 < φBar i j) :
    0 < scalarLocalMin φ φBar stencil stencilPunc i := by
  rw [scalarLocalMin_def, lt_min_iff]
  have hfold_pos : ∀ (s : Finset (Fin N_h)) (f : Fin N_h → ℝ),
      (∀ x ∈ s, 0 < f x) → 0 < s.fold min (φ i) f := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hφ_i
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, lt_min_iff]
      exact ⟨hf a (Finset.mem_insert_self a s),
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)⟩
  exact ⟨hfold_pos _ _ hφ_st, hfold_pos _ _ hφBar_st⟩

/-! ### 3. Realizable Velocity IDP Correction Factor and Final Bar States -/

/-- Default safety tolerance `\varepsilon = 10^{-15}` enforcing strict realizability margins. -/
def mclSafetyEps : ℝ := (10 : ℝ) ^ (-(15 : ℤ))

theorem mclSafetyEps_def : mclSafetyEps = (10 : ℝ) ^ (-(15 : ℤ)) := by rfl

theorem mclSafetyEps_pos_and_lt_one : 0 < mclSafetyEps ∧ mclSafetyEps < 1 := by
  rw [mclSafetyEps_def]; constructor <;> norm_num

/-- Quadratic velocity constraint polynomial
`P_{ij}(\alpha) = (\|\mathbf{f}_{ij}^{*(1)}\|^2 - (f_{ij}^{*(0)})^2)\alpha^2 +
4 d_{ij}(\bar{\boldsymbol{\psi}}_{ij}^{(1)} \cdot \mathbf{f}_{ij}^{*(1)} -
\bar{\psi}_{ij}^{(0)} f_{ij}^{*(0)})\alpha`. -/
def mclQuadPoly {d : ℕ} (d_ij : ℝ) (uBar_ij fStar_ij : M1State d) (α : ℝ) : ℝ :=
  (‖fStar_ij.2‖ ^ 2 - fStar_ij.1 ^ 2) * α ^ 2 +
    4 * d_ij * (⟪uBar_ij.2, fStar_ij.2⟫_ℝ - uBar_ij.1 * fStar_ij.1) * α

theorem mclQuadPoly_def {d : ℕ} (d_ij : ℝ) (uBar_ij fStar_ij : M1State d) (α : ℝ) :
    mclQuadPoly d_ij uBar_ij fStar_ij α =
      (‖fStar_ij.2‖ ^ 2 - fStar_ij.1 ^ 2) * α ^ 2 +
        4 * d_ij * (⟪uBar_ij.2, fStar_ij.2⟫_ℝ - uBar_ij.1 * fStar_ij.1) * α := by rfl

/-- Realizability margin `Q_{ij} = (2 d_{ij})^2 ((\bar{\psi}_{ij}^{(0)})^2 -
\|\bar{\boldsymbol{\psi}}_{ij}^{(1)}\|^2)`. -/
def mclMarginQ {d : ℕ} (d_ij : ℝ) (uBar_ij : M1State d) : ℝ :=
  (2 * d_ij) ^ 2 * (uBar_ij.1 ^ 2 - ‖uBar_ij.2‖ ^ 2)

theorem mclMarginQ_def {d : ℕ} (d_ij : ℝ) (uBar_ij : M1State d) :
    mclMarginQ d_ij uBar_ij = (2 * d_ij) ^ 2 * (uBar_ij.1 ^ 2 - ‖uBar_ij.2‖ ^ 2) := by rfl

/-- Strict positivity `Q_{ij} > 0` whenever `d_{ij} ≠ 0` and `\bar{u}_{ij} ∈ \mathcal{R}_1`. -/
theorem mclMarginQ_pos {d : ℕ} {d_ij : ℝ} (hd : d_ij ≠ 0) {uBar_ij : M1State d}
    (hu : IsRealizable uBar_ij) : 0 < mclMarginQ d_ij uBar_ij := by
  rw [mclMarginQ_def]
  have hsq := (isRealizable_iff_sq uBar_ij).mp hu
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hd)) (sub_pos.mpr hsq.2)

/-- Reduced margin `\tilde{Q}_{ij} = (1 - \varepsilon) Q_{ij}`. -/
def mclReducedMarginQ {d : ℕ} (eps d_ij : ℝ) (uBar_ij : M1State d) : ℝ :=
  (1 - eps) * mclMarginQ d_ij uBar_ij

theorem mclReducedMarginQ_def {d : ℕ} (eps d_ij : ℝ) (uBar_ij : M1State d) :
    mclReducedMarginQ eps d_ij uBar_ij = (1 - eps) * mclMarginQ d_ij uBar_ij := by rfl

/-- Linear majorant coefficient
`R_{ij} = \max\{0, \|\mathbf{f}_{ij}^{*(1)}\|^2 - (f_{ij}^{*(0)})^2\} +
4 d_{ij}(\bar{\boldsymbol{\psi}}_{ij}^{(1)} \cdot \mathbf{f}_{ij}^{*(1)} -
\bar{\psi}_{ij}^{(0)} f_{ij}^{*(0)})`. -/
def mclUpperBoundR {d : ℕ} (d_ij : ℝ) (uBar_ij fStar_ij : M1State d) : ℝ :=
  max 0 (‖fStar_ij.2‖ ^ 2 - fStar_ij.1 ^ 2) +
    4 * d_ij * (⟪uBar_ij.2, fStar_ij.2⟫_ℝ - uBar_ij.1 * fStar_ij.1)

theorem mclUpperBoundR_def {d : ℕ} (d_ij : ℝ) (uBar_ij fStar_ij : M1State d) :
    mclUpperBoundR d_ij uBar_ij fStar_ij =
      max 0 (‖fStar_ij.2‖ ^ 2 - fStar_ij.1 ^ 2) +
        4 * d_ij * (⟪uBar_ij.2, fStar_ij.2⟫_ℝ - uBar_ij.1 * fStar_ij.1) := by rfl

/-- Symmetric IDP correction factor `\alpha_{ij}^{\mathrm{IDP}} \in (0, 1]` enforcing
`\alpha_{ij}^{\mathrm{IDP}} R_{ij} \le \tilde{Q}_{ij}` and
`\alpha_{ij}^{\mathrm{IDP}} R_{ji} \le \tilde{Q}_{ji}`. -/
def mclCorrectionFactor (Qtilde_ij R_ij Qtilde_ji R_ji : ℝ) : ℝ :=
  if R_ij > Qtilde_ij ∧ R_ji > Qtilde_ji then min (Qtilde_ij / R_ij) (Qtilde_ji / R_ji)
  else if R_ij > Qtilde_ij ∧ R_ji ≤ Qtilde_ji then Qtilde_ij / R_ij
  else if R_ij ≤ Qtilde_ij ∧ R_ji > Qtilde_ji then Qtilde_ji / R_ji
  else 1

theorem mclCorrectionFactor_def (Qtilde_ij R_ij Qtilde_ji R_ji : ℝ) :
    mclCorrectionFactor Qtilde_ij R_ij Qtilde_ji R_ji =
      if R_ij > Qtilde_ij ∧ R_ji > Qtilde_ji then min (Qtilde_ij / R_ij) (Qtilde_ji / R_ji)
      else if R_ij > Qtilde_ij ∧ R_ji ≤ Qtilde_ji then Qtilde_ij / R_ij
      else if R_ij ≤ Qtilde_ij ∧ R_ji > Qtilde_ji then Qtilde_ji / R_ji
      else 1 := by rfl

/-- Symmetry `\alpha_{ij}^{\mathrm{IDP}} = \alpha_{ji}^{\mathrm{IDP}}`. -/
theorem mclCorrectionFactor_symm (Qtilde_ij R_ij Qtilde_ji R_ji : ℝ) :
    mclCorrectionFactor Qtilde_ij R_ij Qtilde_ji R_ji =
      mclCorrectionFactor Qtilde_ji R_ji Qtilde_ij R_ij := by
  rw [mclCorrectionFactor_def, mclCorrectionFactor_def]
  by_cases h1 : R_ij > Qtilde_ij <;> by_cases h2 : R_ji > Qtilde_ji
  · simp [h1, h2, min_comm]
  · have h2' : R_ji ≤ Qtilde_ji := not_lt.mp h2
    simp [h1, h2, h2']
  · have h1' : R_ij ≤ Qtilde_ij := not_lt.mp h1
    simp [h1, h2, h1']
  · have h1' : R_ij ≤ Qtilde_ij := not_lt.mp h1
    have h2' : R_ji ≤ Qtilde_ji := not_lt.mp h2
    simp [h1, h2, h1', h2']

/-- Bounds `0 < \alpha_{ij}^{\mathrm{IDP}} ≤ 1` whenever `\tilde{Q}_{ij} > 0` and
`\tilde{Q}_{ji} > 0`. -/
theorem mclCorrectionFactor_pos_and_le_one {Qtilde_ij R_ij Qtilde_ji R_ji : ℝ}
    (hQ1 : 0 < Qtilde_ij) (hQ2 : 0 < Qtilde_ji) :
    0 < mclCorrectionFactor Qtilde_ij R_ij Qtilde_ji R_ji ∧
      mclCorrectionFactor Qtilde_ij R_ij Qtilde_ji R_ji ≤ 1 := by
  rw [mclCorrectionFactor_def]
  split_ifs with h1 h2 h3
  · have hR1 : 0 < R_ij := hQ1.trans h1.1
    have hR2 : 0 < R_ji := hQ2.trans h1.2
    refine ⟨lt_min (div_pos hQ1 hR1) (div_pos hQ2 hR2), ?_⟩
    exact (min_le_left _ _).trans ((div_le_one hR1).mpr h1.1.le)
  · have hR1 : 0 < R_ij := hQ1.trans h2.1
    exact ⟨div_pos hQ1 hR1, (div_le_one hR1).mpr h2.1.le⟩
  · have hR2 : 0 < R_ji := hQ2.trans h3.2
    exact ⟨div_pos hQ2 hR2, (div_le_one hR2).mpr h3.2.le⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Linear majorant bound `P_{ij}(\alpha) ≤ \alpha R_{ij}` for all `\alpha ∈ [0, 1]`. -/
theorem mclQuadPoly_le_mul_upperBoundR {d : ℕ} (d_ij : ℝ) (uBar_ij fStar_ij : M1State d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    mclQuadPoly d_ij uBar_ij fStar_ij α ≤ α * mclUpperBoundR d_ij uBar_ij fStar_ij := by
  rw [mclQuadPoly_def, mclUpperBoundR_def]
  set A := ‖fStar_ij.2‖ ^ 2 - fStar_ij.1 ^ 2
  set B := 4 * d_ij * (⟪uBar_ij.2, fStar_ij.2⟫_ℝ - uBar_ij.1 * fStar_ij.1)
  have hαsq : α ^ 2 ≤ α := by nlinarith
  have hA : A * α ^ 2 ≤ max 0 A * α := by
    calc A * α ^ 2 ≤ max 0 A * α ^ 2 := mul_le_mul_of_nonneg_right (le_max_right 0 A) (sq_nonneg α)
      _ ≤ max 0 A * α := mul_le_mul_of_nonneg_left hαsq (le_max_left 0 A)
  linarith

/-- Strict quadratic bound `P_{ij}(\alpha_{ij}^{\mathrm{IDP}}) < Q_{ij}` and
`P_{ji}(\alpha_{ij}^{\mathrm{IDP}}) < Q_{ji}` whenever `0 < \varepsilon < 1` and
`Q_{ij}, Q_{ji} > 0`. -/
theorem mclQuadPoly_lt_marginQ {d : ℕ} {eps d_ij d_ji : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (uBar_ij fStar_ij uBar_ji fStar_ji : M1State d)
    (hQij : 0 < mclMarginQ d_ij uBar_ij) (hQji : 0 < mclMarginQ d_ji uBar_ji) :
    let Qtilde_ij := mclReducedMarginQ eps d_ij uBar_ij
    let Qtilde_ji := mclReducedMarginQ eps d_ji uBar_ji
    let Rij := mclUpperBoundR d_ij uBar_ij fStar_ij
    let Rji := mclUpperBoundR d_ji uBar_ji fStar_ji
    let α := mclCorrectionFactor Qtilde_ij Rij Qtilde_ji Rji
    mclQuadPoly d_ij uBar_ij fStar_ij α < mclMarginQ d_ij uBar_ij ∧
      mclQuadPoly d_ji uBar_ji fStar_ji α < mclMarginQ d_ji uBar_ji := by
  intro Qtilde_ij Qtilde_ji Rij Rji α
  have hQt1_pos : 0 < Qtilde_ij := mul_pos (sub_pos.mpr heps1) hQij
  have hQt2_pos : 0 < Qtilde_ji := mul_pos (sub_pos.mpr heps1) hQji
  have hQt1_lt : Qtilde_ij < mclMarginQ d_ij uBar_ij := by
    dsimp [Qtilde_ij]; rw [mclReducedMarginQ_def]; nlinarith
  have hQt2_lt : Qtilde_ji < mclMarginQ d_ji uBar_ji := by
    dsimp [Qtilde_ji]; rw [mclReducedMarginQ_def]; nlinarith
  have hα_bounds := mclCorrectionFactor_pos_and_le_one (R_ij := Rij) (R_ji := Rji) hQt1_pos hQt2_pos
  have hαR1 : α * Rij ≤ Qtilde_ij := by
    dsimp [α]; rw [mclCorrectionFactor_def]
    split_ifs with h1 h2 h3
    · have hR1 : 0 < Rij := hQt1_pos.trans h1.1
      calc min (Qtilde_ij / Rij) (Qtilde_ji / Rji) * Rij
          ≤ (Qtilde_ij / Rij) * Rij := mul_le_mul_of_nonneg_right (min_le_left _ _) hR1.le
        _ = Qtilde_ij := div_mul_cancel₀ _ hR1.ne'
    · have hR1 : 0 < Rij := hQt1_pos.trans h2.1
      exact (div_mul_cancel₀ _ hR1.ne').le
    · have hR2 : 0 < Rji := hQt2_pos.trans h3.2
      have hle1 : Qtilde_ji / Rji ≤ 1 := (div_le_one hR2).mpr h3.2.le
      have hpos : 0 < Qtilde_ji / Rji := div_pos hQt2_pos hR2
      have hR1_le : Rij ≤ Qtilde_ij := h3.1
      by_cases hR1_nn : 0 ≤ Rij
      · calc (Qtilde_ji / Rji) * Rij ≤ 1 * Rij := mul_le_mul_of_nonneg_right hle1 hR1_nn
          _ = Rij := one_mul _
          _ ≤ Qtilde_ij := hR1_le
      · push Not at hR1_nn
        have hneg : (Qtilde_ji / Rji) * Rij < 0 := mul_neg_of_pos_of_neg hpos hR1_nn
        linarith
    · have hR1_le : Rij ≤ Qtilde_ij := not_lt.mp (fun h ↦ by
        by_cases hR2 : Rji > Qtilde_ji
        · exact h1 ⟨h, hR2⟩
        · exact h2 ⟨h, not_lt.mp hR2⟩)
      linarith
  have hαR2 : α * Rji ≤ Qtilde_ji := by
    have hsym : α = mclCorrectionFactor Qtilde_ji Rji Qtilde_ij Rij :=
      mclCorrectionFactor_symm Qtilde_ij Rij Qtilde_ji Rji
    rw [hsym, mclCorrectionFactor_def]
    split_ifs with h1 h2 h3
    · have hR2 : 0 < Rji := hQt2_pos.trans h1.1
      calc min (Qtilde_ji / Rji) (Qtilde_ij / Rij) * Rji
          ≤ (Qtilde_ji / Rji) * Rji := mul_le_mul_of_nonneg_right (min_le_left _ _) hR2.le
        _ = Qtilde_ji := div_mul_cancel₀ _ hR2.ne'
    · have hR2 : 0 < Rji := hQt2_pos.trans h2.1
      exact (div_mul_cancel₀ _ hR2.ne').le
    · have hR1 : 0 < Rij := hQt1_pos.trans h3.2
      have hle1 : Qtilde_ij / Rij ≤ 1 := (div_le_one hR1).mpr h3.2.le
      have hpos : 0 < Qtilde_ij / Rij := div_pos hQt1_pos hR1
      have hR2_le : Rji ≤ Qtilde_ji := h3.1
      by_cases hR2_nn : 0 ≤ Rji
      · calc (Qtilde_ij / Rij) * Rji ≤ 1 * Rji := mul_le_mul_of_nonneg_right hle1 hR2_nn
          _ = Rji := one_mul _
          _ ≤ Qtilde_ji := hR2_le
      · push Not at hR2_nn
        have hneg : (Qtilde_ij / Rij) * Rji < 0 := mul_neg_of_pos_of_neg hpos hR2_nn
        linarith
    · have hR2_le : Rji ≤ Qtilde_ji := not_lt.mp (fun h ↦ by
        by_cases hR1 : Rij > Qtilde_ij
        · exact h1 ⟨h, hR1⟩
        · exact h2 ⟨h, not_lt.mp hR1⟩)
      linarith
  have hp1 := mclQuadPoly_le_mul_upperBoundR d_ij uBar_ij fStar_ij hα_bounds.1.le hα_bounds.2
  have hp2 := mclQuadPoly_le_mul_upperBoundR d_ji uBar_ji fStar_ji hα_bounds.1.le hα_bounds.2
  exact ⟨by linarith, by linarith⟩

/-- Final IDP flux-corrected bar state
`\bar{u}_{ij}^{\mathrm{IDP}} = \bar{u}_{ij} + \frac{\alpha_{ij}^{\mathrm{IDP}}}{2 d_{ij}}
f_{ij}^*` (`0` when `d_{ij} = 0`). -/
def mclBarState {d : ℕ} (d_ij α_ij : ℝ) (uBar_ij fStar_ij : M1State d) : M1State d :=
  if d_ij = 0 then 0 else uBar_ij + (α_ij / (2 * d_ij)) • fStar_ij

theorem mclBarState_def {d : ℕ} (d_ij α_ij : ℝ) (uBar_ij fStar_ij : M1State d) :
    mclBarState d_ij α_ij uBar_ij fStar_ij =
      if d_ij = 0 then 0 else uBar_ij + (α_ij / (2 * d_ij)) • fStar_ij := by rfl

/-- Exact quadratic norm identity connecting `\bar{u}_{ij}^{\mathrm{IDP}}` to `Q_{ij} - P_{ij}(α)`:
`(2 d_{ij})^2 ((\bar{\psi}_{ij}^{(0),\mathrm{IDP}})^2 -
\|\bar{\boldsymbol{\psi}}_{ij}^{(1),\mathrm{IDP}}\|^2) = Q_{ij} - P_{ij}(α)`. -/
theorem mclBarState_quad_identity {d : ℕ} {d_ij : ℝ} (hd : d_ij ≠ 0) (α : ℝ)
    (uBar_ij fStar_ij : M1State d) :
    (2 * d_ij) ^ 2 *
      ((mclBarState d_ij α uBar_ij fStar_ij).1 ^ 2 -
        ‖(mclBarState d_ij α uBar_ij fStar_ij).2‖ ^ 2) =
    mclMarginQ d_ij uBar_ij - mclQuadPoly d_ij uBar_ij fStar_ij α := by
  rw [mclBarState_def, ite_eq_right hd, mclMarginQ_def, mclQuadPoly_def]
  have h2d : 2 * d_ij ≠ 0 := mul_ne_zero (by norm_num) hd
  have hfst : (uBar_ij + (α / (2 * d_ij)) • fStar_ij).1 =
      uBar_ij.1 + (α / (2 * d_ij)) * fStar_ij.1 := rfl
  have hsnd_sq :
      ‖(uBar_ij + (α / (2 * d_ij)) • fStar_ij).2‖ ^ 2 =
        ‖uBar_ij.2‖ ^ 2 + 2 * ((α / (2 * d_ij)) * ⟪uBar_ij.2, fStar_ij.2⟫_ℝ) +
          (α / (2 * d_ij)) ^ 2 * ‖fStar_ij.2‖ ^ 2 := by
    change ‖uBar_ij.2 + (α / (2 * d_ij)) • fStar_ij.2‖ ^ 2 = _
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hfst, hsnd_sq]
  field_simp [h2d]; ring

/-- Realizability theorem for MCL flux-corrected bar states: under `0 < d_{ij}`, `d_{ij} = d_{ji}`,
`\bar{u}_{ij}, \bar{u}_{ji} ∈ \mathcal{R}_1`, strict positivity of the scalar-limited bar zeroth
moments `\bar{\psi}_{ij}^{(0),*} > 0` and `\bar{\psi}_{ji}^{(0),*} > 0`, skew-symmetry
`f_{ji}^* = -f_{ij}^*`, and `0 < \varepsilon < 1`, both `\bar{u}_{ij}^{\mathrm{IDP}}` and
`\bar{u}_{ji}^{\mathrm{IDP}}` belong to `\mathcal{R}_1`. -/
theorem mclBarState_mem_realizable {d : ℕ} {eps d_ij d_ji : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hd_pos : 0 < d_ij) (hd_symm : d_ij = d_ji)
    {uBar_ij uBar_ji fStar_ij fStar_ji : M1State d}
    (huBar_ij : IsRealizable uBar_ij) (huBar_ji : IsRealizable uBar_ji)
    (hf_skew : fStar_ji = -fStar_ij)
    (h0_ij : 0 < uBar_ij.1 + fStar_ij.1 / (2 * d_ij))
    (h0_ji : 0 < uBar_ji.1 - fStar_ij.1 / (2 * d_ij)) :
    let Qtilde_ij := mclReducedMarginQ eps d_ij uBar_ij
    let Qtilde_ji := mclReducedMarginQ eps d_ji uBar_ji
    let Rij := mclUpperBoundR d_ij uBar_ij fStar_ij
    let Rji := mclUpperBoundR d_ji uBar_ji fStar_ji
    let α := mclCorrectionFactor Qtilde_ij Rij Qtilde_ji Rji
    IsRealizable (mclBarState d_ij α uBar_ij fStar_ij) ∧
      IsRealizable (mclBarState d_ji α uBar_ji fStar_ji) := by
  intro Qtilde_ij Qtilde_ji Rij Rji α
  have hd_ji_pos : 0 < d_ji := hd_symm ▸ hd_pos
  have hQij := mclMarginQ_pos hd_pos.ne' huBar_ij
  have hQji := mclMarginQ_pos hd_ji_pos.ne' huBar_ji
  have hQt1_pos : 0 < Qtilde_ij := mul_pos (sub_pos.mpr heps1) hQij
  have hQt2_pos : 0 < Qtilde_ji := mul_pos (sub_pos.mpr heps1) hQji
  have hα_bounds := mclCorrectionFactor_pos_and_le_one (R_ij := Rij) (R_ji := Rji) hQt1_pos hQt2_pos
  have hquad_lt := mclQuadPoly_lt_marginQ heps0 heps1 uBar_ij fStar_ij uBar_ji fStar_ji hQij hQji
  have h2d_ij_sq : 0 < (2 * d_ij) ^ 2 := sq_pos_of_pos (by linarith)
  have h2d_ji_sq : 0 < (2 * d_ji) ^ 2 := sq_pos_of_pos (by linarith)
  refine ⟨?_, ?_⟩
  · rw [isRealizable_iff_sq]
    refine ⟨?_, ?_⟩
    · rw [mclBarState_def, ite_eq_right hd_pos.ne']
      change 0 < uBar_ij.1 + (α / (2 * d_ij)) * fStar_ij.1
      have hconv : uBar_ij.1 + (α / (2 * d_ij)) * fStar_ij.1 =
          (1 - α) * uBar_ij.1 + α * (uBar_ij.1 + fStar_ij.1 / (2 * d_ij)) := by ring
      rw [hconv]
      have huBar_ij_1 : 0 < uBar_ij.1 := ((isRealizable_iff _).mp huBar_ij).1
      nlinarith [hα_bounds.1, hα_bounds.2]
    · have hid := mclBarState_quad_identity hd_pos.ne' α uBar_ij fStar_ij
      have hdiff_pos : 0 < (2 * d_ij) ^ 2 *
          ((mclBarState d_ij α uBar_ij fStar_ij).1 ^ 2 -
            ‖(mclBarState d_ij α uBar_ij fStar_ij).2‖ ^ 2) := by
        linarith [hquad_lt.1]
      exact sub_pos.mp (pos_of_mul_pos_right hdiff_pos h2d_ij_sq.le)
  · rw [isRealizable_iff_sq]
    refine ⟨?_, ?_⟩
    · rw [mclBarState_def, ite_eq_right hd_ji_pos.ne']
      change 0 < uBar_ji.1 + (α / (2 * d_ji)) * fStar_ji.1
      have hskew0 : fStar_ji.1 = -fStar_ij.1 := by rw [hf_skew]; rfl
      rw [hskew0, ← hd_symm]
      have hconv : uBar_ji.1 + (α / (2 * d_ij)) * (-fStar_ij.1) =
          (1 - α) * uBar_ji.1 + α * (uBar_ji.1 - fStar_ij.1 / (2 * d_ij)) := by ring
      rw [hconv]
      have huBar_ji_1 : 0 < uBar_ji.1 := ((isRealizable_iff _).mp huBar_ji).1
      nlinarith [hα_bounds.1, hα_bounds.2]
    · have hid := mclBarState_quad_identity hd_ji_pos.ne' α uBar_ji fStar_ji
      have hdiff_pos : 0 < (2 * d_ji) ^ 2 *
          ((mclBarState d_ji α uBar_ji fStar_ji).1 ^ 2 -
            ‖(mclBarState d_ji α uBar_ji fStar_ji).2‖ ^ 2) := by
        linarith [hquad_lt.2]
      exact sub_pos.mp (pos_of_mul_pos_right hdiff_pos h2d_ji_sq.le)

/-! ### 4. Consistent-Mass Energy Derivative and Assembled Nodal MCL Operator -/

/-- Interior semi-discrete consistent Galerkin right-hand side at node `i` (Eq. (13) with
`b_i = 0`):
`\sum_{j \in \mathcal{N}_i} [\mathbf{f}(u_j) \cdot \mathbf{c}_{ij} + m_{ij}^\sigma u_j]`. -/
def consistentGalerkinRHS {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : Fin N_h → M1State d) (i : Fin N_h) : M1State d :=
  ∑ j ∈ nodeStencil φ i,
    (m1FluxVec (u j) (convectionMatrix D φ gradφ i j) +
      scatteringDiagApply (scatteringMass D T φ i j) (u j))

theorem consistentGalerkinRHS_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : Fin N_h → M1State d) (i : Fin N_h) :
    consistentGalerkinRHS D T φ gradφ u i =
      ∑ j ∈ nodeStencil φ i,
        (m1FluxVec (u j) (convectionMatrix D φ gradφ i j) +
          scatteringDiagApply (scatteringMass D T φ i j) (u j)) := by rfl

/-- Consistent-mass nodal energy derivative `\mathrm{d}_E(Su) = M^{-1} R(u)` inverting
`massMatrix D φ` componentwise across all `d + 1` components of `M1State d`. -/
def consistentEnergyDeriv {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : Fin N_h → M1State d) (i : Fin N_h) : M1State d :=
  let R := consistentGalerkinRHS D T φ gradφ u
  let M_inv := (massMatrix D φ)⁻¹
  (∑ j : Fin N_h, M_inv i j * (R j).1,
   WithLp.toLp 2 fun r ↦ ∑ j : Fin N_h, M_inv i j * (R j).2 r)

theorem consistentEnergyDeriv_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : Fin N_h → M1State d) (i : Fin N_h) :
    consistentEnergyDeriv D T φ gradφ u i =
      let R := consistentGalerkinRHS D T φ gradφ u
      let M_inv := (massMatrix D φ)⁻¹
      (∑ j : Fin N_h, M_inv i j * (R j).1,
       WithLp.toLp 2 fun r ↦ ∑ j : Fin N_h, M_inv i j * (R j).2 r) := by rfl

/-- When `massMatrix D φ` is positive definite, `consistentEnergyDeriv` solves the interior
consistent Galerkin linear system `\sum_{j \in \mathcal{N}_i} m_{ij} \mathrm{d}_E(Su)_j =
R_i(u)` at every node `i`. -/
theorem consistentEnergyDeriv_solves_galerkin {d N_h : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpd : (massMatrix D φ).PosDef) (u : Fin N_h → M1State d) (i : Fin N_h) :
    ∑ j ∈ nodeStencil φ i, consistentMass D φ i j • consistentEnergyDeriv D T φ gradφ u j =
      consistentGalerkinRHS D T φ gradφ u i := by
  have hdet : IsUnit (massMatrix D φ).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hmul : massMatrix D φ * (massMatrix D φ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (massMatrix D φ) hdet
  have hscalar : ∀ w : Fin N_h → ℝ,
      ∑ j ∈ nodeStencil φ i,
        consistentMass D φ i j * (∑ k : Fin N_h, (massMatrix D φ)⁻¹ j k * w k) = w i := by
    intro w
    have hfull : ∑ j : Fin N_h,
        consistentMass D φ i j * (∑ k : Fin N_h, (massMatrix D φ)⁻¹ j k * w k) = w i := by
      have hmv : (massMatrix D φ *ᵥ ((massMatrix D φ)⁻¹ *ᵥ w)) i = w i := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using hmv
    rw [← hfull]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [consistentMass_eq_zero_of_notMem hj, zero_mul]
  refine Prod.ext ?_ (PiLp.ext fun r ↦ ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, consistentEnergyDeriv_def]
    exact hscalar fun k ↦ (consistentGalerkinRHS D T φ gradφ u k).1
  · simp only [Prod.snd_sum, Prod.smul_snd, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, consistentEnergyDeriv_def]
    exact hscalar fun k ↦ (consistentGalerkinRHS D T φ gradφ u k).2 r

/-- Exact consistent-Galerkin recovery with `consistentEnergyDeriv`: adding the raw antidiffusive
fluxes built from `consistentEnergyDeriv` to the low-order GLF operator yields
`-m_i \mathrm{d}_E(Su)_i` identically at every node `i`. -/
theorem cg_exact_from_consistentEnergyDeriv {d N_h : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {nodes : Fin N_h → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsConformingLagrangeBasis D nodes φ gradφ]
    (hpd : (massMatrix D φ).PosDef)
    (hT_meas : AEStronglyMeasurable T (volume.restrict D))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict D, |T x| ≤ C)
    (lamMax : ℝ) (u : Fin N_h → M1State d) (i : Fin N_h) :
    let dESu := consistentEnergyDeriv D T φ gradφ u
    lowOrderSemiDiscreteRHS (graphViscosity lamMax D φ gradφ) (convectionMatrix D φ gradφ)
        (lumpedScatteringMass D T φ) (puncturedStencil φ) u i +
      ∑ j ∈ puncturedStencil φ i,
        rawAntidiffusiveFlux (consistentMass D φ i j) (graphViscosity lamMax D φ gradφ i j)
          (scatteringMass D T φ i j) (dESu i) (dESu j) (u i) (u j) =
      -(lumpedMass D φ i • dESu i) := by
  intro dESu
  have hsplit : ∀ g : Fin N_h → M1State d,
      ∑ j ∈ nodeStencil φ i, g j = g i + ∑ j ∈ puncturedStencil φ i, g j := fun g ↦ by
    rw [puncturedStencil_def, ← Finset.add_sum_erase _ _
      (self_mem_nodeStencil (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i)]
  have hrec := cg_recovery_from_rawAntidiffusiveFlux
    (consistentMass D φ) (scatteringMass D T φ) (lumpedMass D φ) (lumpedScatteringMass D T φ)
    (graphViscosity lamMax D φ gradφ) (convectionMatrix D φ gradφ)
    (nodeStencil φ) (puncturedStencil φ) i hsplit
    (sum_consistentMass_eq_lumpedMass (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i)
    (sum_scatteringMass_eq_lumpedScatteringMass (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ)
      hT_meas hT_bdd i)
    (sum_convectionMatrix_eq_zero (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) i)
    dESu u
  have hrhs_zero :
      ∑ j ∈ nodeStencil φ i,
        (consistentMass D φ i j • dESu j - m1FluxVec (u j) (convectionMatrix D φ gradφ i j) -
          scatteringDiagApply (scatteringMass D T φ i j) (u j)) = 0 := by
    have hsol := consistentEnergyDeriv_solves_galerkin (T := T) (gradφ := gradφ) hpd u i
    rw [consistentGalerkinRHS_def] at hsol
    have hrew : ∑ j ∈ nodeStencil φ i,
        (consistentMass D φ i j • dESu j - m1FluxVec (u j) (convectionMatrix D φ gradφ i j) -
          scatteringDiagApply (scatteringMass D T φ i j) (u j)) =
      (∑ j ∈ nodeStencil φ i, consistentMass D φ i j • dESu j) -
        ∑ j ∈ nodeStencil φ i,
          (m1FluxVec (u j) (convectionMatrix D φ gradφ i j) +
            scatteringDiagApply (scatteringMass D T φ i j) (u j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    rw [hrew, hsol, sub_self]
  rw [hrhs_zero] at hrec
  exact eq_neg_of_add_eq_zero_left hrec

/-- Assembled scalar DMP-limited antidiffusive flux combining `scalarLocalMin`, `scalarLocalMax`,
`scalarBoundingFluxMin`, `scalarBoundingFluxMax`, and `limitedScalarFlux` (Eqs. (25)–(29)). -/
def assembledScalarLimitedFlux {N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h))
    (φ : Fin N_h → ℝ) (φBar fRaw : Fin N_h → Fin N_h → ℝ) (i j : Fin N_h) : ℝ :=
  let φMin := scalarLocalMin φ φBar stencil stencilPunc
  let φMax := scalarLocalMax φ φBar stencil stencilPunc
  limitedScalarFlux
    (scalarBoundingFluxMin (dMat i j) (φMin i) (φMax j) (φBar i j) (φBar j i))
    (scalarBoundingFluxMax (dMat i j) (φMax i) (φMin j) (φBar i j) (φBar j i))
    (fRaw i j)

theorem assembledScalarLimitedFlux_def {N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h))
    (φ : Fin N_h → ℝ) (φBar fRaw : Fin N_h → Fin N_h → ℝ) (i j : Fin N_h) :
    assembledScalarLimitedFlux dMat stencil stencilPunc φ φBar fRaw i j =
      let φMin := scalarLocalMin φ φBar stencil stencilPunc
      let φMax := scalarLocalMax φ φBar stencil stencilPunc
      limitedScalarFlux
        (scalarBoundingFluxMin (dMat i j) (φMin i) (φMax j) (φBar i j) (φBar j i))
        (scalarBoundingFluxMax (dMat i j) (φMax i) (φMin j) (φBar i j) (φBar j i))
        (fRaw i j) := by rfl

/-- Skew-symmetry `f_{ij}^{\phi,*} = -f_{ji}^{\phi,*}` of `assembledScalarLimitedFlux` for every
interior stencil edge `(i, j)`. -/
theorem assembledScalarLimitedFlux_skew {N_h : ℕ} {dMat : Fin N_h → Fin N_h → ℝ}
    {stencil stencilPunc : Fin N_h → Finset (Fin N_h)}
    {φ : Fin N_h → ℝ} {φBar fRaw : Fin N_h → Fin N_h → ℝ} {i j : Fin N_h}
    (hj : j ∈ stencilPunc i) (hi : i ∈ stencilPunc j)
    (hd_nn : 0 ≤ dMat i j) (hd_symm : dMat i j = dMat j i)
    (hf_skew : fRaw i j = -fRaw j i) :
    assembledScalarLimitedFlux dMat stencil stencilPunc φ φBar fRaw i j =
      -assembledScalarLimitedFlux dMat stencil stencilPunc φ φBar fRaw j i := by
  rw [assembledScalarLimitedFlux_def, assembledScalarLimitedFlux_def]
  have h1 := scalarLocalMin_le_bar φ φBar stencil stencilPunc hj
  have h2 := bar_le_scalarLocalMax φ φBar stencil stencilPunc hj
  have h3 := scalarLocalMin_le_bar φ φBar stencil stencilPunc hi
  have h4 := bar_le_scalarLocalMax φ φBar stencil stencilPunc hi
  have hd_ji : 0 ≤ dMat j i := hd_symm ▸ hd_nn
  have hsigns := scalarBoundingFlux_signs hd_ji h3 h4 h1 h2
  exact limitedScalarFlux_skew hd_symm _ _ _ _ _ _ _ _ hf_skew (hsigns.1.trans hsigns.2)

/-- Local discrete maximum principle bounds for `assembledScalarLimitedFlux` on any stencil edge
with `0 < d_{ij}`. -/
theorem assembledScalarLimitedFlux_mem_bounds {N_h : ℕ} {dMat : Fin N_h → Fin N_h → ℝ}
    {stencil stencilPunc : Fin N_h → Finset (Fin N_h)}
    {φ : Fin N_h → ℝ} {φBar fRaw : Fin N_h → Fin N_h → ℝ} {i j : Fin N_h}
    (hd_pos : 0 < dMat i j) (hj : j ∈ stencilPunc i) (hi : i ∈ stencilPunc j) :
    let φMin := scalarLocalMin φ φBar stencil stencilPunc
    let φMax := scalarLocalMax φ φBar stencil stencilPunc
    let fStar := assembledScalarLimitedFlux dMat stencil stencilPunc φ φBar fRaw i j
    φMin i ≤ φBar i j + fStar / (2 * dMat i j) ∧
      φBar i j + fStar / (2 * dMat i j) ≤ φMax i ∧
      φMin j ≤ φBar j i - fStar / (2 * dMat i j) ∧
      φBar j i - fStar / (2 * dMat i j) ≤ φMax j :=
  limitedScalarBarState_mem_bounds hd_pos
    (scalarLocalMin_le_bar φ φBar stencil stencilPunc hj)
    (bar_le_scalarLocalMax φ φBar stencil stencilPunc hj)
    (scalarLocalMin_le_bar φ φBar stencil stencilPunc hi)
    (bar_le_scalarLocalMax φ φBar stencil stencilPunc hi)

/-- Assembled vector-valued DMP-limited antidiffusive flux `f_{ij}^* = (f_{ij}^{*(0)},
\mathbf{f}_{ij}^{*(1)}) ∈ M1State d` applying `assembledScalarLimitedFlux` across all `d + 1`
components of `M1State d`. -/
def assembledLimitedFlux {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h))
    (u : Fin N_h → M1State d) (uBar fRaw : Fin N_h → Fin N_h → M1State d)
    (i j : Fin N_h) : M1State d :=
  (assembledScalarLimitedFlux dMat stencil stencilPunc
      (fun k ↦ (u k).1) (fun k l ↦ (uBar k l).1) (fun k l ↦ (fRaw k l).1) i j,
   WithLp.toLp 2 fun r ↦
     assembledScalarLimitedFlux dMat stencil stencilPunc
       (fun k ↦ (u k).2 r) (fun k l ↦ (uBar k l).2 r) (fun k l ↦ (fRaw k l).2 r) i j)

theorem assembledLimitedFlux_def {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h))
    (u : Fin N_h → M1State d) (uBar fRaw : Fin N_h → Fin N_h → M1State d)
    (i j : Fin N_h) :
    assembledLimitedFlux dMat stencil stencilPunc u uBar fRaw i j =
      (assembledScalarLimitedFlux dMat stencil stencilPunc
          (fun k ↦ (u k).1) (fun k l ↦ (uBar k l).1) (fun k l ↦ (fRaw k l).1) i j,
       WithLp.toLp 2 fun r ↦
         assembledScalarLimitedFlux dMat stencil stencilPunc
           (fun k ↦ (u k).2 r) (fun k l ↦ (uBar k l).2 r) (fun k l ↦ (fRaw k l).2 r) i j) := by
  rfl

/-- Skew-symmetry `f_{ji}^* = -f_{ij}^*` of `assembledLimitedFlux` across all `d + 1` components. -/
theorem assembledLimitedFlux_skew {d N_h : ℕ} {dMat : Fin N_h → Fin N_h → ℝ}
    {stencil stencilPunc : Fin N_h → Finset (Fin N_h)}
    {u : Fin N_h → M1State d} {uBar fRaw : Fin N_h → Fin N_h → M1State d} {i j : Fin N_h}
    (hj : j ∈ stencilPunc i) (hi : i ∈ stencilPunc j)
    (hd_nn : 0 ≤ dMat i j) (hd_symm : dMat i j = dMat j i)
    (hf_skew : fRaw i j = -fRaw j i) :
    assembledLimitedFlux dMat stencil stencilPunc u uBar fRaw j i =
      -assembledLimitedFlux dMat stencil stencilPunc u uBar fRaw i j := by
  have hd_ji : 0 ≤ dMat j i := hd_symm ▸ hd_nn
  have hf_ji : fRaw j i = -fRaw i j := by rw [hf_skew, neg_neg]
  rw [assembledLimitedFlux_def, assembledLimitedFlux_def]
  refine Prod.ext ?_ (PiLp.ext fun r ↦ ?_)
  · exact assembledScalarLimitedFlux_skew (fRaw := fun k l ↦ (fRaw k l).1) hi hj hd_ji
      hd_symm.symm (by rw [hf_ji]; rfl)
  · exact assembledScalarLimitedFlux_skew (fRaw := fun k l ↦ (fRaw k l).2 r) hi hj hd_ji
      hd_symm.symm (by rw [hf_ji]; rfl)

/-- Concrete assembled nodal Monolithic Convex Limiting (MCL) bar-state operator mapping conserved
nodal states `U_k = (Su)_k` to `\bar{u}_{ij}^{\mathrm{IDP}}` via Eqs. (20)–(32):
1. nodal state recovery `u_k = (1 / S_k) • U_k` and low-order GLF bar states `\bar{u}_{kl}`,
2. raw antidiffusive fluxes `f_{kl}` from `energyDeriv u`,
3. componentwise local DMP flux limiting `f_{kl}^*` across all `d + 1` components, and
4. symmetric quadratic velocity IDP limiting `\alpha_{ij}^{\mathrm{IDP}}` and `mclBarState`. -/
def assembledMCLBarState {d N_h : ℕ} (eps : ℝ) (S : Fin N_h → ℝ)
    (mMat dMat mTMat : Fin N_h → Fin N_h → ℝ)
    (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d))
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h))
    (energyDeriv : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    (U : Fin N_h → M1State d) (i j : Fin N_h) : M1State d :=
  let u : Fin N_h → M1State d := fun k ↦ (1 / S k) • U k
  let uBar : Fin N_h → Fin N_h → M1State d :=
    fun k l ↦ lowOrderBarState (dMat k l) (cMat k l) (u k) (u l)
  let dESu := energyDeriv u
  let fRaw : Fin N_h → Fin N_h → M1State d :=
    fun k l ↦ rawAntidiffusiveFlux (mMat k l) (dMat k l) (mTMat k l)
      (dESu k) (dESu l) (u k) (u l)
  let fStar := assembledLimitedFlux dMat stencil stencilPunc u uBar fRaw
  let α := mclCorrectionFactor
    (mclReducedMarginQ eps (dMat i j) (uBar i j))
    (mclUpperBoundR (dMat i j) (uBar i j) (fStar i j))
    (mclReducedMarginQ eps (dMat j i) (uBar j i))
    (mclUpperBoundR (dMat j i) (uBar j i) (fStar j i))
  mclBarState (dMat i j) α (uBar i j) (fStar i j)

theorem assembledMCLBarState_def {d N_h : ℕ} (eps : ℝ) (S : Fin N_h → ℝ)
    (mMat dMat mTMat : Fin N_h → Fin N_h → ℝ)
    (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d))
    (stencil stencilPunc : Fin N_h → Finset (Fin N_h))
    (energyDeriv : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    (U : Fin N_h → M1State d) (i j : Fin N_h) :
    assembledMCLBarState eps S mMat dMat mTMat cMat stencil stencilPunc energyDeriv U i j =
      let u : Fin N_h → M1State d := fun k ↦ (1 / S k) • U k
      let uBar : Fin N_h → Fin N_h → M1State d :=
        fun k l ↦ lowOrderBarState (dMat k l) (cMat k l) (u k) (u l)
      let dESu := energyDeriv u
      let fRaw : Fin N_h → Fin N_h → M1State d :=
        fun k l ↦ rawAntidiffusiveFlux (mMat k l) (dMat k l) (mTMat k l)
          (dESu k) (dESu l) (u k) (u l)
      let fStar := assembledLimitedFlux dMat stencil stencilPunc u uBar fRaw
      let α := mclCorrectionFactor
        (mclReducedMarginQ eps (dMat i j) (uBar i j))
        (mclUpperBoundR (dMat i j) (uBar i j) (fStar i j))
        (mclReducedMarginQ eps (dMat j i) (uBar j i))
        (mclUpperBoundR (dMat j i) (uBar j i) (fStar j i))
      mclBarState (dMat i j) α (uBar i j) (fStar i j) := by rfl

/-- Unconditional realizability of the concrete assembled MCL bar state: whenever `U_k ∈
\mathcal{R}_1` for all `k`, `0 < S_k`, `0 < eps < 1`, mass/viscosity/stencil matrices are symmetric,
and off-diagonal GLF viscosities satisfy `0 < d_{kl}` and `‖\mathbf{c}_{kl}‖ ≤ d_{kl}` on punctured
stencils, `assembledMCLBarState ... U i j ∈ \mathcal{R}_1` holds for every `j ∈ \mathcal{N}_i^*`
and every nodal energy-derivative operator `energyDeriv`. -/
theorem assembledMCLBarState_mem_realizable {d N_h : ℕ} {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1)
    {S : Fin N_h → ℝ} (hS : ∀ k, 0 < S k)
    {mMat dMat mTMat : Fin N_h → Fin N_h → ℝ}
    (hm_symm : ∀ k l, mMat k l = mMat l k)
    (hd_symm : ∀ k l, dMat k l = dMat l k)
    (hmT_symm : ∀ k l, mTMat k l = mTMat l k)
    {cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d)}
    {stencil stencilPunc : Fin N_h → Finset (Fin N_h)}
    (hpunc_symm : ∀ k l, l ∈ stencilPunc k ↔ k ∈ stencilPunc l)
    (hd_pos : ∀ k, ∀ l ∈ stencilPunc k, 0 < dMat k l)
    (hc_le : ∀ k, ∀ l ∈ stencilPunc k, ‖cMat k l‖ ≤ dMat k l)
    (energyDeriv : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    {U : Fin N_h → M1State d} (hU : ∀ k, IsRealizable (U k))
    {i j : Fin N_h} (hj : j ∈ stencilPunc i) :
    IsRealizable
      (assembledMCLBarState eps S mMat dMat mTMat cMat stencil stencilPunc energyDeriv U i j) := by
  rw [assembledMCLBarState_def]
  set u : Fin N_h → M1State d := fun k ↦ (1 / S k) • U k
  set uBar : Fin N_h → Fin N_h → M1State d :=
    fun k l ↦ lowOrderBarState (dMat k l) (cMat k l) (u k) (u l)
  set dESu := energyDeriv u
  set fRaw : Fin N_h → Fin N_h → M1State d :=
    fun k l ↦ rawAntidiffusiveFlux (mMat k l) (dMat k l) (mTMat k l)
      (dESu k) (dESu l) (u k) (u l)
  set fStar := assembledLimitedFlux dMat stencil stencilPunc u uBar fRaw
  have hu : ∀ k, IsRealizable (u k) := fun k ↦ isRealizable_smul (one_div_pos.mpr (hS k)) (hU k)
  have huBar : ∀ k, ∀ l ∈ stencilPunc k, IsRealizable (uBar k l) := fun k l hl ↦
    lowOrderBarState_mem_realizable (hd_pos k l hl) (hc_le k l hl) (hu k) (hu l)
  have hi : i ∈ stencilPunc j := (hpunc_symm i j).mp hj
  have hfRaw_skew : fRaw i j = -fRaw j i :=
    rawAntidiffusiveFlux_skew (hm_symm i j) (hd_symm i j) (hmT_symm i j)
      (dESu i) (dESu j) (u i) (u j)
  have hfStar_skew : fStar j i = -fStar i j :=
    assembledLimitedFlux_skew hj hi (hd_pos i j hj).le (hd_symm i j) hfRaw_skew
  have hmin_i : 0 < scalarLocalMin (fun k ↦ (u k).1) (fun k l ↦ (uBar k l).1)
      stencil stencilPunc i :=
    scalarLocalMin_pos ((isRealizable_iff _).mp (hu i)).1
      (fun l _ ↦ ((isRealizable_iff _).mp (hu l)).1)
      (fun l hl ↦ ((isRealizable_iff _).mp (huBar i l hl)).1)
  have hmin_j : 0 < scalarLocalMin (fun k ↦ (u k).1) (fun k l ↦ (uBar k l).1)
      stencil stencilPunc j :=
    scalarLocalMin_pos ((isRealizable_iff _).mp (hu j)).1
      (fun l _ ↦ ((isRealizable_iff _).mp (hu l)).1)
      (fun l hl ↦ ((isRealizable_iff _).mp (huBar j l hl)).1)
  have hbds := assembledScalarLimitedFlux_mem_bounds (stencil := stencil)
    (φ := fun k ↦ (u k).1) (φBar := fun k l ↦ (uBar k l).1) (fRaw := fun k l ↦ (fRaw k l).1)
    (hd_pos i j hj) hj hi
  exact (mclBarState_mem_realizable heps0 heps1 (hd_pos i j hj) (hd_symm i j)
    (huBar i j hj) (huBar j i hi) hfStar_skew
    (hmin_i.trans_le hbds.1) (hmin_j.trans_le hbds.2.2.1)).1

/-- Concrete conforming-mesh MCL bar-state operator with lumped-mass stabilized energy derivative
`lumpedEnergyDeriv` (`M1Dose_MCL.tex` Eqs. (20)–(32) with `\mathrm{d}_E(Su)_i^L`). -/
def lumpedMCLBarState {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (i j : Fin N_h) : M1State d :=
  assembledMCLBarState mclSafetyEps S (consistentMass D φ) (graphViscosity 1 D φ gradφ)
    (scatteringMass D T φ) (convectionMatrix D φ gradφ) (nodeStencil φ) (puncturedStencil φ)
    (lumpedEnergyDeriv (lumpedMass D φ) (lumpedScatteringMass D T φ)
      (graphViscosity 1 D φ gradφ) (convectionMatrix D φ gradφ) (puncturedStencil φ))
    U i j

theorem lumpedMCLBarState_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (i j : Fin N_h) :
    lumpedMCLBarState D T φ gradφ S U i j =
      assembledMCLBarState mclSafetyEps S (consistentMass D φ) (graphViscosity 1 D φ gradφ)
        (scatteringMass D T φ) (convectionMatrix D φ gradφ) (nodeStencil φ) (puncturedStencil φ)
        (lumpedEnergyDeriv (lumpedMass D φ) (lumpedScatteringMass D T φ)
          (graphViscosity 1 D φ gradφ) (convectionMatrix D φ gradφ) (puncturedStencil φ))
        U i j := by rfl

/-- Concrete conforming-mesh MCL bar-state operator with consistent-mass inverse energy derivative
`consistentEnergyDeriv` (`\mathrm{d}_E(Su) = (massMatrix D φ)⁻¹ R(u)`). -/
def consistentMCLBarState {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (i j : Fin N_h) : M1State d :=
  assembledMCLBarState mclSafetyEps S (consistentMass D φ) (graphViscosity 1 D φ gradφ)
    (scatteringMass D T φ) (convectionMatrix D φ gradφ) (nodeStencil φ) (puncturedStencil φ)
    (consistentEnergyDeriv D T φ gradφ) U i j

theorem consistentMCLBarState_def {d N_h : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (i j : Fin N_h) :
    consistentMCLBarState D T φ gradφ S U i j =
      assembledMCLBarState mclSafetyEps S (consistentMass D φ) (graphViscosity 1 D φ gradφ)
        (scatteringMass D T φ) (convectionMatrix D φ gradφ) (nodeStencil φ) (puncturedStencil φ)
        (consistentEnergyDeriv D T φ gradφ) U i j := by rfl

/-- Unconditional realizability of `lumpedMCLBarState` on any finite element basis with positive
off-diagonal GLF viscosities. -/
theorem lumpedMCLBarState_mem_realizable {d N_h : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    {S : Fin N_h → ℝ} (hS : ∀ k, 0 < S k)
    (hd_pos : ∀ k, ∀ l ∈ puncturedStencil φ k, 0 < graphViscosity 1 D φ gradφ k l)
    {U : Fin N_h → M1State d} (hU : ∀ k, IsRealizable (U k))
    {i j : Fin N_h} (hj : j ∈ puncturedStencil φ i) :
    IsRealizable (lumpedMCLBarState D T φ gradφ S U i j) :=
  assembledMCLBarState_mem_realizable mclSafetyEps_pos_and_lt_one.1 mclSafetyEps_pos_and_lt_one.2
    hS consistentMass_symm (graphViscosity_symm 1) (scatteringMass_symm T)
    (mem_puncturedStencil_comm φ) hd_pos
    (fun _ _ hl ↦ norm_convectionMatrix_le_graphViscosity_one hl) _ hU hj

/-- Unconditional realizability of `consistentMCLBarState` on any finite element basis with
positive off-diagonal GLF viscosities. -/
theorem consistentMCLBarState_mem_realizable {d N_h : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    {S : Fin N_h → ℝ} (hS : ∀ k, 0 < S k)
    (hd_pos : ∀ k, ∀ l ∈ puncturedStencil φ k, 0 < graphViscosity 1 D φ gradφ k l)
    {U : Fin N_h → M1State d} (hU : ∀ k, IsRealizable (U k))
    {i j : Fin N_h} (hj : j ∈ puncturedStencil φ i) :
    IsRealizable (consistentMCLBarState D T φ gradφ S U i j) :=
  assembledMCLBarState_mem_realizable mclSafetyEps_pos_and_lt_one.1 mclSafetyEps_pos_and_lt_one.2
    hS consistentMass_symm (graphViscosity_symm 1) (scatteringMass_symm T)
    (mem_puncturedStencil_comm φ) hd_pos
    (fun _ _ hl ↦ norm_convectionMatrix_le_graphViscosity_one hl) _ hU hj

/-- Concrete forward Euler MCL transport stage using `lumpedMCLBarState`. -/
def lumpedEulerMCLStage {d N_h : ℕ} (ΔE : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (k : Fin N_h) : M1State d :=
  forwardEulerTransportStage ΔE (lumpedMass D φ k) (S k) (graphViscosity 1 D φ gradφ k)
    (lumpedMCLBarState D T φ gradφ S U k) (puncturedStencil φ k) (U k)

theorem lumpedEulerMCLStage_def {d N_h : ℕ} (ΔE : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (k : Fin N_h) :
    lumpedEulerMCLStage ΔE D T φ gradφ S U k =
      forwardEulerTransportStage ΔE (lumpedMass D φ k) (S k) (graphViscosity 1 D φ gradφ k)
        (lumpedMCLBarState D T φ gradφ S U k) (puncturedStencil φ k) (U k) := by rfl

/-- Concrete forward Euler MCL transport stage using `consistentMCLBarState`. -/
def consistentEulerMCLStage {d N_h : ℕ} (ΔE : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (k : Fin N_h) : M1State d :=
  forwardEulerTransportStage ΔE (lumpedMass D φ k) (S k) (graphViscosity 1 D φ gradφ k)
    (consistentMCLBarState D T φ gradφ S U k) (puncturedStencil φ k) (U k)

theorem consistentEulerMCLStage_def {d N_h : ℕ} (ΔE : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Fin N_h → ℝ) (U : Fin N_h → M1State d) (k : Fin N_h) :
    consistentEulerMCLStage ΔE D T φ gradφ S U k =
      forwardEulerTransportStage ΔE (lumpedMass D φ k) (S k) (graphViscosity 1 D φ gradφ k)
        (consistentMCLBarState D T φ gradφ S U k) (puncturedStencil φ k) (U k) := by rfl

/-- End-to-end Strang-MCL invariant domain preservation (IDP) theorem on the concrete assembled
nodal MCL operators (`lumpedMCLBarState` and `consistentMCLBarState`): on any conforming Lagrange
mesh with positive off-diagonal GLF viscosities, positive nodal stopping powers `0 < S_i`,
nonnegative scattering half-step rates, and CFL-compliant step `ΔE`, both the forward Euler
Strang-MCL step and the second-order Heun Strang-MCL step unconditionally preserve nodal
realizability `(Su)_i^{n+1} ∈ \mathcal{R}_1 → (Su)_i^n ∈ \mathcal{R}_1` across all nodes. -/
theorem strangMCL_step_mem_realizable {d N_h : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {nodes : Fin N_h → EuclideanSpace ℝ (Fin d)}
    {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsConformingLagrangeBasis D nodes φ gradφ]
    {ΔE : ℝ} (hΔE : 0 ≤ ΔE) (T : EuclideanSpace ℝ (Fin d) → ℝ)
    {S intRateHalf1 intRateHalf2 : Fin N_h → ℝ}
    (hS : ∀ i, 0 < S i) (hr1 : ∀ i, 0 ≤ intRateHalf1 i) (hr2 : ∀ i, 0 ≤ intRateHalf2 i)
    (hd_pos : ∀ i, ∀ j ∈ puncturedStencil φ i, 0 < graphViscosity 1 D φ gradφ i j)
    (hcfl : ∀ i, (2 * ΔE / (lumpedMass D φ i * S i)) *
      ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1)
    {Su : Fin N_h → M1State d} (hSu : ∀ i, IsRealizable (Su i)) (i : Fin N_h) :
    let m := lumpedMass D φ
    let eulerL := lumpedEulerMCLStage ΔE D T φ gradφ S
    let eulerC := consistentEulerMCLStage ΔE D T φ gradφ S
    IsRealizable (strangStep m intRateHalf1 intRateHalf2 eulerL Su i) ∧
      IsRealizable (strangStep m intRateHalf1 intRateHalf2 (heunTransportStep eulerL) Su i) ∧
      IsRealizable (strangStep m intRateHalf1 intRateHalf2 eulerC Su i) ∧
      IsRealizable (strangStep m intRateHalf1 intRateHalf2 (heunTransportStep eulerC) Su i) := by
  intro m eulerL eulerC
  have hm : ∀ k, 0 < m k := fun k ↦
    lumpedMass_pos (D := D) (nodes := nodes) (φ := φ) (gradφ := gradφ) k
  have hd_nn : ∀ k, ∀ j ∈ puncturedStencil φ k, 0 ≤ graphViscosity 1 D φ gradφ k j :=
    fun k j hj ↦ (hd_pos k j hj).le
  have heulerL_idp : ∀ U : Fin N_h → M1State d, (∀ k, IsRealizable (U k)) →
      ∀ k, IsRealizable (eulerL U k) := fun U hU k ↦
    forwardEulerTransportStage_mem_realizable hΔE (hm k) (hS k) (hd_nn k) (hcfl k) (hU k)
      fun j hj ↦ lumpedMCLBarState_mem_realizable T hS hd_pos hU hj
  have heulerC_idp : ∀ U : Fin N_h → M1State d, (∀ k, IsRealizable (U k)) →
      ∀ k, IsRealizable (eulerC U k) := fun U hU k ↦
    forwardEulerTransportStage_mem_realizable hΔE (hm k) (hS k) (hd_nn k) (hcfl k) (hU k)
      fun j hj ↦ consistentMCLBarState_mem_realizable T hS hd_pos hU hj
  exact ⟨strangStep_mem_realizable hm hr1 hr2 heulerL_idp hSu i,
    strangStep_mem_realizable hm hr1 hr2
      (fun U hU k ↦ heunTransportStep_mem_realizable heulerL_idp hU k) hSu i,
    strangStep_mem_realizable hm hr1 hr2 heulerC_idp hSu i,
    strangStep_mem_realizable hm hr1 hr2
      (fun U hU k ↦ heunTransportStep_mem_realizable heulerC_idp hU k) hSu i⟩

/-- Multi-step backward-in-energy trajectory over `N` steps indexed in ascending energy order
`0, 1, ..., N`: equals `u_top` at `Fin.last N` (`E_{\max}`) and evolves backward via
`traj n.castSucc = step n (traj n.succ)` down to `0` (`E_{\min}`). -/
def backwardEnergyTrajectory {α : Type*} :
    (N : ℕ) → (Fin N → α → α) → α → Fin (N + 1) → α
  | 0, _, u_top => fun _ ↦ u_top
  | N + 1, step, u_top =>
    Fin.cases
      (step 0 (backwardEnergyTrajectory N (fun n ↦ step n.succ) u_top 0))
      (backwardEnergyTrajectory N (fun n ↦ step n.succ) u_top)

@[simp, grind =]
theorem backwardEnergyTrajectory_last {α : Type*} :
    ∀ (N : ℕ) (step : Fin N → α → α) (u_top : α),
      backwardEnergyTrajectory N step u_top (Fin.last N) = u_top
  | 0, _, _ => rfl
  | N + 1, step, u_top => by
    rw [backwardEnergyTrajectory, ← Fin.succ_last]
    dsimp only
    rw [Fin.cases_succ]
    exact backwardEnergyTrajectory_last N (fun n ↦ step n.succ) u_top

@[simp, grind =]
theorem backwardEnergyTrajectory_castSucc {α : Type*} :
    ∀ (N : ℕ) (step : Fin N → α → α) (u_top : α) (n : Fin N),
      backwardEnergyTrajectory N step u_top n.castSucc =
        step n (backwardEnergyTrajectory N step u_top n.succ)
  | 0, _, _, n => Fin.elim0 n
  | N + 1, step, u_top, n => by
    cases n using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, backwardEnergyTrajectory]
      dsimp only
      rw [Fin.cases_zero, Fin.cases_succ]
    | succ m =>
      rw [← Fin.succ_castSucc, backwardEnergyTrajectory]
      dsimp only
      rw [Fin.cases_succ, Fin.cases_succ]
      exact backwardEnergyTrajectory_castSucc N (fun k ↦ step k.succ) u_top m

/-- Invariant preservation along `backwardEnergyTrajectory`: if `P u_top` holds at `E_{\max}` and
every backward step `step n` preserves `P`, then `P` holds at every discrete energy level
`k : Fin (N + 1)`. -/
theorem backwardEnergyTrajectory_mem_invariant {α : Type*} {P : α → Prop} :
    ∀ (N : ℕ) {step : Fin N → α → α} {u_top : α},
      P u_top → (∀ n u, P u → P (step n u)) →
      ∀ k : Fin (N + 1), P (backwardEnergyTrajectory N step u_top k)
  | 0, _, _, htop, _, k => by fin_cases k; exact htop
  | N + 1, step, u_top, htop, hstep, k => by
    have ih := backwardEnergyTrajectory_mem_invariant N (step := fun n ↦ step n.succ) htop
      (fun n u hu ↦ hstep n.succ u hu)
    cases k using Fin.cases with
    | zero => exact hstep 0 _ (ih 0)
    | succ m => exact ih m

/-- Concrete multi-step Heun Strang-MCL energy trajectory advancing `(Su)_i` backward from
`E^N = E_{\max}` (`k = Fin.last N`) down to `E^0 = E_{\min}` (`k = 0`) over an increasing energy
grid `E : Fin (N + 1) → ℝ`. -/
def strangMCLTrajectory {d N_h N : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (E : Fin (N + 1) → ℝ)
    (S_step : Fin N → Fin N_h → ℝ)
    (T_step : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (intRateHalf1 intRateHalf2 : Fin N → Fin N_h → ℝ)
    (Su_max : Fin N_h → M1State d) : Fin (N + 1) → Fin N_h → M1State d :=
  backwardEnergyTrajectory N
    (fun n U ↦ strangStep (lumpedMass D φ) (intRateHalf1 n) (intRateHalf2 n)
      (heunTransportStep (lumpedEulerMCLStage (E n.succ - E n.castSucc) D (T_step n) φ gradφ
        (S_step n))) U)
    Su_max

theorem strangMCLTrajectory_def {d N_h N : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (E : Fin (N + 1) → ℝ)
    (S_step : Fin N → Fin N_h → ℝ)
    (T_step : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (intRateHalf1 intRateHalf2 : Fin N → Fin N_h → ℝ)
    (Su_max : Fin N_h → M1State d) :
    strangMCLTrajectory D φ gradφ E S_step T_step intRateHalf1 intRateHalf2 Su_max =
      backwardEnergyTrajectory N
        (fun n U ↦ strangStep (lumpedMass D φ) (intRateHalf1 n) (intRateHalf2 n)
          (heunTransportStep (lumpedEulerMCLStage (E n.succ - E n.castSucc) D (T_step n) φ gradφ
            (S_step n))) U)
        Su_max := by rfl

/-- Multi-step realizability theorem for `strangMCLTrajectory`: if `Su_max` is realizable at
`E_{\max}` and every energy subinterval `[E^n, E^{n+1}]` satisfies the CFL bound, then every nodal
state along the entire backward-in-energy Strang-MCL trajectory belongs to `\mathcal{R}_1`. -/
theorem strangMCLTrajectory_mem_realizable {d N_h N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {nodes : Fin N_h → EuclideanSpace ℝ (Fin d)}
    {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsConformingLagrangeBasis D nodes φ gradφ]
    {E : Fin (N + 1) → ℝ} (hE_mono : Monotone E)
    {S_step : Fin N → Fin N_h → ℝ} (hS : ∀ n i, 0 < S_step n i)
    (T_step : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {intRateHalf1 intRateHalf2 : Fin N → Fin N_h → ℝ}
    (hr1 : ∀ n i, 0 ≤ intRateHalf1 n i) (hr2 : ∀ n i, 0 ≤ intRateHalf2 n i)
    (hd_pos : ∀ i, ∀ j ∈ puncturedStencil φ i, 0 < graphViscosity 1 D φ gradφ i j)
    (hcfl : ∀ n : Fin N, ∀ i : Fin N_h,
      (2 * (E n.succ - E n.castSucc) / (lumpedMass D φ i * S_step n i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1)
    {Su_max : Fin N_h → M1State d} (hSu_max : ∀ i, IsRealizable (Su_max i))
    (k : Fin (N + 1)) (i : Fin N_h) :
    IsRealizable
      (strangMCLTrajectory D φ gradφ E S_step T_step intRateHalf1 intRateHalf2 Su_max k i) := by
  rw [strangMCLTrajectory_def]
  exact backwardEnergyTrajectory_mem_invariant (P := fun U : Fin N_h → M1State d ↦
      ∀ j, IsRealizable (U j)) N hSu_max
    (fun n U hU j ↦ (strangMCL_step_mem_realizable (nodes := nodes)
      (sub_nonneg.mpr (hE_mono n.castSucc_lt_succ.le)) (T_step n) (hS n) (hr1 n) (hr2 n)
      hd_pos (hcfl n) hU j).2.1)
    k i

end Papers.arxiv_2603_10632
