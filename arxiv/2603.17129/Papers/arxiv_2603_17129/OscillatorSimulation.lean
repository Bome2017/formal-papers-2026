module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zelazo, Louis Theran, "Combinatorial
   Admissibility in Control-Affine Networks", arXiv:2603.17129v2,
   https://arxiv.org/abs/2603.17129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17129.CombinatorialAdmissibility

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Nonlinear Limit-Cycle Oscillator Simulation Benchmark

This module formalizes Section V (`\label{sec:simulation}`, lines 785–1047) and Figure 1
(`\label{fig:matching_side_by_side}`, lines 925–1024) of `main.tex`
(`arXiv:2603.17129v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17129.path3Graph`, `Papers.arxiv_2603_17129.path3Orientation`,
  `Papers.arxiv_2603_17129.path3Graph_isSpanningTree`: the 3-node undirected path graph
  `0 — 1 — 2` with oriented edges `e₀ = (0, 1)` and `e₁ = (1, 2)`.
* `Papers.arxiv_2603_17129.oscillatorDrift`, `Papers.arxiv_2603_17129.oscillatorOutput`,
  `Papers.arxiv_2603_17129.oscillatorOutputJacMat`: polar limit-cycle drift
  `f_i(r_i, \theta_i) = [(1 - r_i^2) r_i, \omega]^T`, Cartesian planar output
  `h_i(r_i, \theta_i) = [r_i \cos \theta_i, r_i \sin \theta_i]^T`, and Jacobian `J_i = Dh_i`.
* `Papers.arxiv_2603_17129.oscillatorNetworkCaseA`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseB`: full radial-and-tangential actuation
  `G_i^{(A)} = I_2` (Case A) vs. radial-only actuation `G_i^{(B)} = \mathrm{diag}(1, 0)` (Case B).
* `Papers.arxiv_2603_17129.caseASparsityGraph`, `Papers.arxiv_2603_17129.caseBSparsityGraph`,
  `Papers.arxiv_2603_17129.maxMatchingCard_caseASparsityGraph`,
  `Papers.arxiv_2603_17129.maxMatchingCard_caseBSparsityGraph`: bipartite sparsity graphs of
  Figure 1(a)–(b) with maximum matching sizes `\nu(\mathcal{H}_\tau^{(A)}) = 4 = (N - 1) d` and
  `\nu(\mathcal{H}_\tau^{(B)}) = 3 < 4`.
* `Papers.arxiv_2603_17129.positiveRadiusSet`,
  `Papers.arxiv_2603_17129.isOpen_positiveRadiusSet`,
  `Papers.arxiv_2603_17129.positiveRadiusSet_subset_nonzeroRadiusSet`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseA_isExactlyAdmissibleOn`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseA_isExactlyAdmissibleOn_positiveRadiusSet`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseA_reachesOutputAgreement`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseA_reachesOutputAgreement_positiveRadiusSet`,
  `Papers.arxiv_2603_17129.oscillatorLimitCycleState_mem_positiveRadiusSet`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseA_limitCycle_witness`: exact admissibility on
  `nonzeroRadiusSet` and the physical positive-radius domain `positiveRadiusSet`, exponential
  synchronization, and explicit closed-loop limit-cycle trajectory witness in Case A.
* `Papers.arxiv_2603_17129.not_oscillatorNetworkCaseB_isExactlyAdmissibleAt`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseB_norm_sub_sq_ge`,
  `Papers.arxiv_2603_17129.not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge`,
  `Papers.arxiv_2603_17129.not_oscillatorNetworkCaseB_reachesOutputAgreement`,
  `Papers.arxiv_2603_17129.ae_cos_phase_diff_lt_one`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseB_limitCycle_witness`: rank deficiency,
  radial-bound persistent phase-offset obstruction under arbitrary radial control `u(t)`, almost
  everywhere initial phase separation, and explicit phase-shifted limit-cycle trajectory witness in
  Case B.
* `Papers.arxiv_2603_17129.oscillatorNetworkCaseA_not_hasGenericEntryIndependence`,
  `Papers.arxiv_2603_17129.oscillatorNetworkCaseB_not_hasGenericEntryIndependence`: failure of
  literal entrywise generic independence `HasGenericEntryIndependence` at shared vertex `1` in both
  Case A and Case B.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.17129v2`), Section V
(`\label{sec:simulation}`, lines 785–1047):
* Line 796 (`r_i > 0`): `positiveRadiusSet`, `isOpen_positiveRadiusSet`,
  `positiveRadiusSet_subset_nonzeroRadiusSet`.
* `\label{eq:sim_drift_control_affine}`: `oscillatorDrift`, `oscillatorDrift_isAnalytic`.
* `\label{eq:sim_output_map}`: `oscillatorOutput`, `oscillatorOutput_isAnalytic`.
* `\label{eq:sim_J}`: `oscillatorOutputJacMat`, `hasFDerivAt_oscillatorOutput`,
  `det_oscillatorOutputJacMat`.
* `\label{eq:Atau_caseA}`: `oscillatorNetworkCaseA`, `treeLiftMatrix_oscillatorNetworkCaseA_apply`,
  `oscillatorNetworkCaseA_isExactlyAdmissibleOn`,
  `oscillatorNetworkCaseA_isExactlyAdmissibleOn_positiveRadiusSet`,
  `oscillatorNetworkCaseA_reachesOutputAgreement`,
  `oscillatorNetworkCaseA_reachesOutputAgreement_positiveRadiusSet`,
  `oscillatorLimitCycleState_mem_positiveRadiusSet`,
  `oscillatorNetworkCaseA_limitCycle_witness`,
  `oscillatorNetworkCaseA_not_hasGenericEntryIndependence`.
* `\label{eq:Atau_caseB}` and line 843: `oscillatorNetworkCaseB`,
  `treeLiftMatrix_oscillatorNetworkCaseB_apply`, `rank_liftMatrix_oscillatorNetworkCaseB_le`,
  `not_oscillatorNetworkCaseB_isExactlyAdmissibleAt`,
  `oscillatorNetworkCaseB_norm_sub_sq_ge`,
  `not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge`,
  `not_oscillatorNetworkCaseB_reachesOutputAgreement`,
  `ae_cos_phase_diff_lt_one`,
  `oscillatorNetworkCaseB_limitCycle_witness`,
  `oscillatorNetworkCaseB_not_hasGenericEntryIndependence`.
* `\label{fig:match_caseA_side}`, `\label{fig:match_caseB_side}`,
  `\label{fig:matching_side_by_side}`: `caseASparsityGraph`, `caseBSparsityGraph`,
  `maxMatchingCard_caseASparsityGraph`, `caseA_isCoordinateVertexInjectiveMatching`,
  `maxMatchingCard_caseBSparsityGraph`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17129

open scoped Matrix

/-! ### 1. Three-Node Path Graph `1 — 2 — 3` and Orientation -/

section Path3Graph

/-- Undirected 3-node path graph `0 — 1 — 2` on `Fin 3` (line 794). -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

@[simp] theorem path3Graph_adj_iff (i j : Fin 3) :
    path3Graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

instance : DecidableRel path3Graph.Adj := fun i j ↦
  decidable_of_iff _ (path3Graph_adj_iff i j).symm

/-- Orientation of `path3Graph` with edges `e₀ = (0, 1)` and `e₁ = (1, 2)`, matching the tree
edge map and `\label{eq:Atau_caseA}` (lines 864, 882–889). -/
def path3Orientation : GraphOrientation path3Graph (Fin 2) where
  src
    | 0 => 0
    | 1 => 1
  tgt
    | 0 => 1
    | 1 => 2
  adj e := by fin_cases e <;> simp
  bij := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · fin_cases e₁ <;> fin_cases e₂ <;> simp_all
    · revert s
      refine Sym2.ind fun a b hs ↦ ?_
      rw [SimpleGraph.mem_edgeSet, path3Graph_adj_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, Subtype.ext (Sym2.eq_swap)⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, Subtype.ext (Sym2.eq_swap)⟩

@[simp] theorem path3Orientation_src_zero : path3Orientation.src 0 = 0 := rfl
@[simp] theorem path3Orientation_tgt_zero : path3Orientation.tgt 0 = 1 := rfl
@[simp] theorem path3Orientation_src_one : path3Orientation.src 1 = 1 := rfl
@[simp] theorem path3Orientation_tgt_one : path3Orientation.tgt 1 = 2 := rfl

theorem path3Graph_connected : path3Graph.Connected where
  preconnected i j := by
    have h01 : path3Graph.Adj 0 1 := by simp
    have h12 : path3Graph.Adj 1 2 := by simp
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  nonempty := ⟨0⟩

theorem path3Graph_isAcyclic : path3Graph.IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w z hadj q =>
    cases q with
    | nil => exact hadj.ne' rfl
    | @cons _ w₂ _ hadj₂ q₂ =>
      cases q₂ with
      | nil =>
        have hlen := hp.three_le_length
        simp at hlen
      | @cons _ w₃ _ hadj₃ q₃ =>
        have hw₃_mem : w₃ ∈ q₃.support := SimpleGraph.Walk.start_mem_support q₃
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
        fin_cases v <;> fin_cases w <;> fin_cases w₂ <;> fin_cases w₃ <;>
          first
          | exact absurd hadj (by decide)
          | exact absurd hadj₂ (by decide)
          | exact absurd hadj₃ (by decide)
          | simp_all

/-- `path3Graph` is a tree (`|E| = 2 = 3 - 1`). -/
theorem path3Graph_isTree : path3Graph.IsTree :=
  ⟨path3Graph_connected, path3Graph_isAcyclic⟩

/-- `path3Graph` is a spanning tree of itself. -/
theorem path3Graph_isSpanningTree : path3Graph.IsSpanningTree path3Graph.edgeSet :=
  (SimpleGraph.isSpanningTree_edgeSet_iff).mpr ⟨le_rfl, path3Graph_isTree⟩

/-- Equivalence between `TreeEdge path3Orientation path3Graph` and `Fin 2`. -/
def path3TreeEdgeEquiv : TreeEdge path3Orientation path3Graph ≃ Fin 2 where
  toFun e := e.1
  invFun e := ⟨e, path3Orientation.adj e⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem path3TreeEdgeEquiv_apply (e : TreeEdge path3Orientation path3Graph) :
    path3TreeEdgeEquiv e = e.1 := rfl

@[simp] theorem path3TreeEdgeEquiv_symm_apply (e : Fin 2) :
    (path3TreeEdgeEquiv.symm e).1 = e := rfl

noncomputable instance instFintypePath3TreeEdge :
    Fintype (TreeEdge path3Orientation path3Graph) :=
  Fintype.ofEquiv (Fin 2) path3TreeEdgeEquiv.symm

end Path3Graph

/-! ### 2. Nonlinear Limit-Cycle Oscillator Dynamics, Output Map, and Jacobian -/

section OscillatorDynamics

/-- Limit-cycle oscillator drift `f_i(r_i, \theta_i) = [(1 - r_i^2) r_i, \omega]^T`
(`\label{eq:sim_drift_control_affine}`, lines 798–805). -/
noncomputable def oscillatorDrift (ω : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - xi 0 ^ 2) * xi 0, ω]

@[simp] theorem oscillatorDrift_apply_zero (ω : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorDrift ω xi 0 = (1 - xi 0 ^ 2) * xi 0 := rfl

@[simp] theorem oscillatorDrift_apply_one (ω : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorDrift ω xi 1 = ω := rfl

/-- Planar Cartesian output map `h_i(r_i, \theta_i) = [r_i \cos \theta_i, r_i \sin \theta_i]^T`
(`\label{eq:sim_output_map}`, lines 812–819). -/
noncomputable def oscillatorOutput (xi : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![xi 0 * Real.cos (xi 1), xi 0 * Real.sin (xi 1)]

@[simp] theorem oscillatorOutput_apply_zero (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorOutput xi 0 = xi 0 * Real.cos (xi 1) := rfl

@[simp] theorem oscillatorOutput_apply_one (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorOutput xi 1 = xi 0 * Real.sin (xi 1) := rfl

/-- Output Jacobian `J_i = Dh_i(r_i, \theta_i)` (`\label{eq:sim_J}`, lines 870–877). -/
noncomputable def oscillatorOutputJacMat (xi : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then Real.cos (xi 1) else -xi 0 * Real.sin (xi 1))
    else (if c = 0 then Real.sin (xi 1) else xi 0 * Real.cos (xi 1))

@[simp] theorem oscillatorOutputJacMat_zero_zero (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorOutputJacMat xi 0 0 = Real.cos (xi 1) := rfl

@[simp] theorem oscillatorOutputJacMat_zero_one (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorOutputJacMat xi 0 1 = -xi 0 * Real.sin (xi 1) := rfl

@[simp] theorem oscillatorOutputJacMat_one_zero (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorOutputJacMat xi 1 0 = Real.sin (xi 1) := rfl

@[simp] theorem oscillatorOutputJacMat_one_one (xi : EuclideanSpace ℝ (Fin 2)) :
    oscillatorOutputJacMat xi 1 1 = xi 0 * Real.cos (xi 1) := rfl

/-- Determinant `\det(Dh_i(r_i, \theta_i)) = r_i (\cos^2 \theta_i + \sin^2 \theta_i) = r_i`. -/
theorem det_oscillatorOutputJacMat (xi : EuclideanSpace ℝ (Fin 2)) :
    (oscillatorOutputJacMat xi).det = xi 0 := by
  rw [Matrix.det_fin_two]
  simp only [oscillatorOutputJacMat_zero_zero, oscillatorOutputJacMat_one_one,
    oscillatorOutputJacMat_zero_one, oscillatorOutputJacMat_one_zero]
  have hcs : Real.cos (xi 1) ^ 2 + Real.sin (xi 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (xi 1)
  calc Real.cos (xi 1) * (xi 0 * Real.cos (xi 1)) - -xi 0 * Real.sin (xi 1) * Real.sin (xi 1)
      = xi 0 * (Real.cos (xi 1) ^ 2 + Real.sin (xi 1) ^ 2) := by ring
    _ = xi 0 := by rw [hcs, mul_one]

/-- `Dh_i(r_i, \theta_i)` is invertible whenever `r_i ≠ 0`. -/
theorem isUnit_oscillatorOutputJacMat {xi : EuclideanSpace ℝ (Fin 2)} (hr : xi 0 ≠ 0) :
    IsUnit (oscillatorOutputJacMat xi) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_oscillatorOutputJacMat]
  exact isUnit_iff_ne_zero.mpr hr

private theorem analyticOnNhd_euclid_iff' {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype ι] {Φ : H → EuclideanSpace ℝ ι} {s : Set H} :
    AnalyticOnNhd ℝ Φ s ↔ ∀ i : ι, AnalyticOnNhd ℝ (fun z ↦ Φ z i) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  exact ⟨fun hΦ ↦ analyticOnNhd_pi_iff.mp (e.toContinuousLinearMap.comp_analyticOnNhd hΦ),
    fun hΦ ↦ e.symm.toContinuousLinearMap.comp_analyticOnNhd (analyticOnNhd_pi_iff.mpr hΦ)⟩

private theorem hasFDerivAt_euclid_iff' {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Finite ι] {Φ : H → EuclideanSpace ℝ ι} {Φ' : H →L[ℝ] EuclideanSpace ℝ ι} {x : H} :
    (let _ := Fintype.ofFinite ι; HasFDerivAt Φ Φ' x) ↔
      ∀ i : ι, HasFDerivAt (fun z ↦ Φ z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp Φ') x := by
  let _ := Fintype.ofFinite ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  exact ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h,
    fun h ↦ e.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.mpr h)⟩

theorem oscillatorDrift_isAnalytic (ω : ℝ) : AnalyticOnNhd ℝ (oscillatorDrift ω) Set.univ := by
  rw [analyticOnNhd_euclid_iff']
  intro k
  fin_cases k
  · have h0 : AnalyticOnNhd ℝ (fun xi : EuclideanSpace ℝ (Fin 2) ↦ xi 0) Set.univ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticOnNhd Set.univ
    exact ((analyticOnNhd_const.sub (h0.pow 2)).mul h0)
  · exact analyticOnNhd_const

theorem oscillatorOutput_isAnalytic : AnalyticOnNhd ℝ oscillatorOutput Set.univ := by
  rw [analyticOnNhd_euclid_iff']
  intro k
  have h0 : AnalyticOnNhd ℝ (fun xi : EuclideanSpace ℝ (Fin 2) ↦ xi 0) Set.univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticOnNhd Set.univ
  have h1 : AnalyticOnNhd ℝ (fun xi : EuclideanSpace ℝ (Fin 2) ↦ xi 1) Set.univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).analyticOnNhd Set.univ
  fin_cases k
  · exact h0.mul (fun xi _ ↦ Real.analyticAt_cos.comp (h1 xi trivial))
  · exact h0.mul (fun xi _ ↦ Real.analyticAt_sin.comp (h1 xi trivial))

/-- Fréchet derivative of `oscillatorOutput` is `euclidCLM (oscillatorOutputJacMat xi)`. -/
theorem hasFDerivAt_oscillatorOutput (xi : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt oscillatorOutput (euclidCLM (oscillatorOutputJacMat xi)) xi := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 xi := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 xi := p1.hasFDerivAt
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oscillatorOutput x 0)
      ((oscillatorOutputJacMat xi 0 0) • p0 + (oscillatorOutputJacMat xi 0 1) • p1) xi := by
    have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1))
        (-Real.sin (xi 1) • p1) xi :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) xi (Real.hasDerivAt_cos (xi 1)) h1
    exact (h0.mul hcos).congr_fderiv (by
      ext v
      simp [p0, p1, PiLp.proj_apply]
      ring)
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oscillatorOutput x 1)
      ((oscillatorOutputJacMat xi 1 0) • p0 + (oscillatorOutputJacMat xi 1 1) • p1) xi := by
    have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1))
        (Real.cos (xi 1) • p1) xi :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) xi (Real.hasDerivAt_sin (xi 1)) h1
    exact (h0.mul hsin).congr_fderiv (by
      ext v
      simp [p0, p1, PiLp.proj_apply]
      ring)
  rw [hasFDerivAt_euclid_iff']
  intro k
  fin_cases k
  · exact hc0.congr_fderiv (by
      ext v
      simp [p0, p1, PiLp.proj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · exact hc1.congr_fderiv (by
      ext v
      simp [p0, p1, PiLp.proj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

end OscillatorDynamics

/-! ### 3. Case A vs. Case B Networks and Explicit Tree Lift Matrices -/

section CaseACaseBNetworks

/-- Case A local input matrix `G_i^{(A)} = I_2` (line 825). -/
def caseAInputMat : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Case B local input matrix `G_i^{(B)} = \mathrm{diag}(1, 0)` (line 833). -/
def caseBInputMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

@[simp] theorem caseBInputMat_zero_zero : caseBInputMat 0 0 = 1 := rfl
@[simp] theorem caseBInputMat_zero_one : caseBInputMat 0 1 = 0 := rfl
@[simp] theorem caseBInputMat_one_zero : caseBInputMat 1 0 = 0 := rfl
@[simp] theorem caseBInputMat_one_one : caseBInputMat 1 1 = 0 := rfl

/-- Three-oscillator network under Case A actuation `G_i^{(A)} = I_2`. -/
noncomputable def oscillatorNetworkCaseA (ω : ℝ) :
    ControlAffineNetwork (Fin 3) (fun _ ↦ 2) (fun _ ↦ 2) 2 where
  drift _ := oscillatorDrift ω
  inputMat _ _ := caseAInputMat
  outputMap _ := oscillatorOutput

/-- Three-oscillator network under Case B actuation `G_i^{(B)} = \mathrm{diag}(1, 0)`. -/
noncomputable def oscillatorNetworkCaseB (ω : ℝ) :
    ControlAffineNetwork (Fin 3) (fun _ ↦ 2) (fun _ ↦ 2) 2 where
  drift _ := oscillatorDrift ω
  inputMat _ _ := caseBInputMat
  outputMap _ := oscillatorOutput

theorem oscillatorNetworkCaseA_isAnalytic (ω : ℝ) :
    (oscillatorNetworkCaseA ω).IsAnalytic := by
  rw [ControlAffineNetwork.isAnalytic_iff_entrywise]
  exact ⟨fun _ ↦ oscillatorDrift_isAnalytic ω, fun _ _ _ ↦ analyticOnNhd_const,
    fun _ ↦ oscillatorOutput_isAnalytic⟩

theorem oscillatorNetworkCaseB_isAnalytic (ω : ℝ) :
    (oscillatorNetworkCaseB ω).IsAnalytic := by
  rw [ControlAffineNetwork.isAnalytic_iff_entrywise]
  exact ⟨fun _ ↦ oscillatorDrift_isAnalytic ω, fun _ _ _ ↦ analyticOnNhd_const,
    fun _ ↦ oscillatorOutput_isAnalytic⟩

theorem agentOutputJacobian_oscillatorNetworkCaseA (ω : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    (oscillatorNetworkCaseA ω).agentOutputJacobian i xi = oscillatorOutputJacMat xi := by
  ext r c
  rw [ControlAffineNetwork.agentOutputJacobian_apply]
  dsimp only [oscillatorNetworkCaseA]
  rw [(hasFDerivAt_oscillatorOutput xi).fderiv, euclidCLM_apply, euclidLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

theorem agentOutputJacobian_oscillatorNetworkCaseB (ω : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    (oscillatorNetworkCaseB ω).agentOutputJacobian i xi = oscillatorOutputJacMat xi := by
  ext r c
  rw [ControlAffineNetwork.agentOutputJacobian_apply]
  dsimp only [oscillatorNetworkCaseB]
  rw [(hasFDerivAt_oscillatorOutput xi).fderiv, euclidCLM_apply, euclidLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Explicit agent block `Dh_i(x_i) G_i^{(A)} = J_i` in Case A (`\label{eq:Atau_caseA}`). -/
theorem agentBlockMatrix_oscillatorNetworkCaseA (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) (i : Fin 3) :
    (oscillatorNetworkCaseA ω).agentBlockMatrix x i = oscillatorOutputJacMat (agentState x i) := by
  rw [ControlAffineNetwork.agentBlockMatrix_def, agentOutputJacobian_oscillatorNetworkCaseA]
  exact Matrix.mul_one _

/-- Explicit agent block `Dh_i(x_i) G_i^{(B)} = [a_i \;\; 0]` in Case B
(`\label{eq:Atau_caseB}`, line 912), where `a_i = [\cos \theta_i, \sin \theta_i]^T`. -/
theorem agentBlockMatrix_oscillatorNetworkCaseB (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) (i : Fin 3) :
    (oscillatorNetworkCaseB ω).agentBlockMatrix x i =
      Matrix.of fun r c ↦
        if c = 0 then (if r = 0 then Real.cos (agentState x i 1) else Real.sin (agentState x i 1))
        else 0 := by
  rw [ControlAffineNetwork.agentBlockMatrix_def, agentOutputJacobian_oscillatorNetworkCaseB]
  dsimp only [oscillatorNetworkCaseB]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise formula for `A_\tau^{(A)}(x)` (`\label{eq:Atau_caseA}`, lines 882–889). -/
theorem treeLiftMatrix_oscillatorNetworkCaseA_apply (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)))
    (ek : EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2)
    (il : InputCoord (fun _ : Fin 3 ↦ 2)) :
    (oscillatorNetworkCaseA ω).treeLiftMatrix path3Orientation path3Graph le_rfl x ek il =
      (path3Orientation.restrictSpanningTree path3Graph le_rfl).incidenceMatrix il.1 ek.1 *
        oscillatorOutputJacMat (agentState x il.1) ek.2 il.2 := by
  rw [ControlAffineNetwork.treeLiftMatrix_apply_of_differentiableOutputAt _ _ _ _
    ((oscillatorNetworkCaseA_isAnalytic ω).differentiableOutputAt x),
    agentBlockMatrix_oscillatorNetworkCaseA]

/-- Entrywise formula for `A_\tau^{(B)}(x)` (`\label{eq:Atau_caseB}`, lines 904–911). -/
theorem treeLiftMatrix_oscillatorNetworkCaseB_apply (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)))
    (ek : EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2)
    (il : InputCoord (fun _ : Fin 3 ↦ 2)) :
    (oscillatorNetworkCaseB ω).treeLiftMatrix path3Orientation path3Graph le_rfl x ek il =
      (path3Orientation.restrictSpanningTree path3Graph le_rfl).incidenceMatrix il.1 ek.1 *
        (Matrix.of fun r c ↦
          if c = 0 then
            (if r = 0 then Real.cos (agentState x il.1 1) else Real.sin (agentState x il.1 1))
          else 0) ek.2 il.2 := by
  rw [ControlAffineNetwork.treeLiftMatrix_apply_of_differentiableOutputAt _ _ _ _
    ((oscillatorNetworkCaseB_isAnalytic ω).differentiableOutputAt x),
    agentBlockMatrix_oscillatorNetworkCaseB]

end CaseACaseBNetworks

/-! ### 4. Bipartite Sparsity Graphs and Matchings of Figure 1 -/

section Figure1Matchings

/-- Structural sparsity pattern of `Dh_i G_i^{(A)} = J_i` in Case A (all `2 × 2` entries active). -/
def caseASparsityPattern : ∀ _ : Fin 3, Fin 2 → Fin 2 → Prop := fun _ _ _ ↦ True

/-- Structural sparsity pattern of `Dh_i G_i^{(B)} = [a_i \;\; 0]` in Case B (only radial
channel `l = 0` active; angular channel `l = 1` structurally zero). -/
def caseBSparsityPattern : ∀ _ : Fin 3, Fin 2 → Fin 2 → Prop := fun _ _ l ↦ l = 0

/-- Bipartite sparsity graph `\mathcal{H}_\tau^{(A)}` of Figure 1(a)
(`\label{fig:match_caseA_side}`). -/
def caseASparsityGraph :
    BipartiteGraph (EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2)
      (InputCoord (fun _ : Fin 3 ↦ 2)) :=
  treeSparsityGraph path3Orientation path3Graph caseASparsityPattern

/-- Bipartite sparsity graph `\mathcal{H}_\tau^{(B)}` of Figure 1(b)
(`\label{fig:match_caseB_side}`). -/
def caseBSparsityGraph :
    BipartiteGraph (EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2)
      (InputCoord (fun _ : Fin 3 ↦ 2)) :=
  treeSparsityGraph path3Orientation path3Graph caseBSparsityPattern

private def caseAMatchFun :
    EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 →
      InputCoord (fun _ : Fin 3 ↦ 2)
  | ⟨⟨0, _⟩, 0⟩ => ⟨0, 0⟩
  | ⟨⟨0, _⟩, 1⟩ => ⟨0, 1⟩
  | ⟨⟨1, _⟩, 0⟩ => ⟨1, 0⟩
  | ⟨⟨1, _⟩, 1⟩ => ⟨2, 1⟩

private def caseAMatchEmb :
    EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 ↪
      InputCoord (fun _ : Fin 3 ↦ 2) where
  toFun := caseAMatchFun
  inj' a b h := by
    rcases a with ⟨⟨ea, ha⟩, ka⟩
    rcases b with ⟨⟨eb, hb⟩, kb⟩
    fin_cases ea <;> fin_cases ka <;> fin_cases eb <;> fin_cases kb <;>
      simp_all [caseAMatchFun]

/-- **Figure 1(a) (`\label{fig:match_caseA_side}`)** left-saturating matching of size
`\nu(\mathcal{H}_\tau^{(A)}) = 4 = (3 - 1) \cdot 2` with coordinatewise vertex-injectivity. -/
theorem caseA_isCoordinateVertexInjectiveMatching :
    IsCoordinateVertexInjectiveMatching path3Orientation
      path3Graph caseASparsityPattern := by
  refine ⟨caseAMatchEmb, fun ek ↦ (treeSparsityGraph_adj _ _ _ _ _).mpr ?_,
    fun k te₁ te₂ hv ↦ ?_⟩
  · rcases ek with ⟨⟨e, he⟩, k⟩
    fin_cases e <;> fin_cases k
    · exact ⟨Or.inl (by dsimp only; rfl), trivial⟩
    · exact ⟨Or.inl (by dsimp only; rfl), trivial⟩
    · exact ⟨Or.inl (by dsimp only; rfl), trivial⟩
    · exact ⟨Or.inr (by dsimp only; rfl), trivial⟩
  · rcases te₁ with ⟨e₁, he₁⟩
    rcases te₂ with ⟨e₂, he₂⟩
    fin_cases k <;> fin_cases e₁ <;> fin_cases e₂ <;>
      dsimp only [caseAMatchEmb, caseAMatchFun] at hv <;>
      first | rfl | cases hv

/-- **Figure 1(a) (`\label{fig:match_caseA_side}`)**: maximum matching cardinality is `4`. -/
theorem maxMatchingCard_caseASparsityGraph :
    maxMatchingCard caseASparsityGraph = (Fintype.card (Fin 3) - 1) * 2 := by
  rw [show (Fintype.card (Fin 3) - 1) * 2 =
      Fintype.card (EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2) by
    rw [card_edgeOutCoord_treeEdge path3Orientation path3Graph path3Graph_isSpanningTree]]
  rw [maxMatchingCard_eq_card_left_iff_exists_embedding]
  obtain ⟨σ, hσ, _⟩ := caseA_isCoordinateVertexInjectiveMatching
  exact ⟨σ, hσ⟩

/-- In Case B, every angular input channel `(i, u_{\theta, i})` is an isolated vertex in
`\mathcal{H}_\tau^{(B)}` (lines 913–914). -/
@[simp] private theorem caseBSparsityGraph_adj_iff
    (ek : EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2)
    (il : InputCoord (fun _ : Fin 3 ↦ 2)) :
    caseBSparsityGraph.Adj ek il ↔
      (il.1 = path3Orientation.src ek.1.1 ∨ il.1 = path3Orientation.tgt ek.1.1) ∧ il.2 = 0 :=
  Iff.rfl

theorem not_caseBSparsityGraph_adj_angular
    (ek : EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2) (i : Fin 3) :
    ¬ caseBSparsityGraph.Adj ek ⟨i, 1⟩ := by
  simp

/-- Every matching in `\mathcal{H}_\tau^{(B)}` has cardinality at most `3`. -/
theorem BipartiteMatching.card_le_three_caseB (M : BipartiteMatching caseBSparsityGraph) :
    M.1.card ≤ 3 := by
  classical
  let radialSet : Finset (InputCoord (fun _ : Fin 3 ↦ 2)) :=
    ({⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩} : Finset (InputCoord (fun _ : Fin 3 ↦ 2)))
  have hsub : M.1.image Prod.snd ⊆ radialSet := by
    intro il hil
    obtain ⟨⟨ek, ⟨i, l⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hil
    have hadj := M.2.adj (Finset.mem_coe.mpr hp)
    simp only [caseBSparsityGraph_adj_iff] at hadj
    dsimp only at hadj ⊢
    rcases hadj with ⟨_, hl⟩
    rw [hl]
    fin_cases i <;> simp [radialSet]
  have hcard : radialSet.card ≤ 3 := by
    let s1 : Finset (InputCoord (fun _ : Fin 3 ↦ 2)) := {⟨2, 0⟩}
    let s2 : Finset (InputCoord (fun _ : Fin 3 ↦ 2)) := insert ⟨1, 0⟩ s1
    calc radialSet.card
        = (insert (⟨0, 0⟩ : InputCoord (fun _ : Fin 3 ↦ 2)) s2).card := rfl
      _ ≤ s2.card + 1 := Finset.card_insert_le _ _
      _ ≤ (s1.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp [s1]
  have hinj : Set.InjOn Prod.snd
      (M.1 : Set (EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 ×
        InputCoord (fun _ : Fin 3 ↦ 2))) := by
    rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    dsimp only at h
    subst h
    exact Prod.ext (M.2.eq_of_right hp₁ hp₂) rfl
  calc M.1.card
      = (M.1.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ radialSet.card := Finset.card_le_card hsub
    _ ≤ 3 := hcard

private def caseBMatchTriple :
    Fin 3 → EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 ×
      InputCoord (fun _ : Fin 3 ↦ 2)
  | 0 => (⟨⟨0, path3Orientation.adj 0⟩, 0⟩, ⟨0, 0⟩)
  | 1 => (⟨⟨1, path3Orientation.adj 1⟩, 0⟩, ⟨1, 0⟩)
  | 2 => (⟨⟨1, path3Orientation.adj 1⟩, 1⟩, ⟨2, 0⟩)

private def caseBMatchEdges :
    Finset (EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 ×
      InputCoord (fun _ : Fin 3 ↦ 2)) :=
  Finset.univ.image caseBMatchTriple

private def caseBMatching3 : BipartiteMatching caseBSparsityGraph := by
  refine ⟨caseBMatchEdges, ?_, ?_, ?_⟩
  · rintro ⟨ek, il⟩ hp
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have h1 : ek = (caseBMatchTriple m).1 := (Prod.mk.inj hm).1.symm
    have h2 : il = (caseBMatchTriple m).2 := (Prod.mk.inj hm).2.symm
    rw [BipartiteGraph.mem_edgeSet_iff, h1, h2]
    fin_cases m <;> simp [caseBMatchTriple]
  · rintro ek il₁ il₂ h₁ h₂
    obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    have hleft : (caseBMatchTriple m₁).1 = (caseBMatchTriple m₂).1 :=
      (Prod.mk.inj hm₁).1.trans (Prod.mk.inj hm₂).1.symm
    fin_cases m₁ <;> fin_cases m₂ <;> first
      | exact (Prod.mk.inj (hm₁.symm.trans hm₂)).2
      | exact absurd (congrArg (fun q ↦ q.1.1) hleft) (by decide)
      | exact absurd (congrArg (fun q ↦ q.2) hleft) (by decide)
  · rintro ek₁ ek₂ il h₁ h₂
    obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    have hright : (caseBMatchTriple m₁).2 = (caseBMatchTriple m₂).2 :=
      (Prod.mk.inj hm₁).2.trans (Prod.mk.inj hm₂).2.symm
    fin_cases m₁ <;> fin_cases m₂ <;> first
      | exact (Prod.mk.inj (hm₁.symm.trans hm₂)).1
      | exact absurd (congrArg (fun q ↦ q.1) hright) (by decide)

/-- **Figure 1(b) (`\label{fig:match_caseB_side}`)**: maximum matching cardinality is `3 < 4`. -/
theorem maxMatchingCard_caseBSparsityGraph :
    maxMatchingCard caseBSparsityGraph = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := exists_bipartiteMatching_card_eq_maxMatchingCard caseBSparsityGraph
    rw [← hM]; exact BipartiteMatching.card_le_three_caseB M
  · have hcard3 : caseBMatching3.1.card = 3 := by
      dsimp only [caseBMatching3, caseBMatchEdges]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [caseBMatchTriple]), Finset.card_fin]
    calc 3
        = caseBMatching3.1.card := hcard3.symm
      _ ≤ maxMatchingCard caseBSparsityGraph :=
          BipartiteMatching.card_le_maxMatchingCard caseBMatching3

end Figure1Matchings

/-! ### 5. Admissibility in Case A vs. Rank Obstruction & Phase Offset in Case B -/

section CaseACaseBBehavior

/-- Open region `\{x : r_i \ne 0 \text{ for all } i\}` away from polar-coordinate singularities. -/
def nonzeroRadiusSet : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) :=
  {x | ∀ i : Fin 3, agentState x i 0 ≠ 0}

theorem isOpen_nonzeroRadiusSet : IsOpen nonzeroRadiusSet := by
  have heq : nonzeroRadiusSet = ⋂ i : Fin 3, {x | agentState x i 0 ≠ 0} := by
    ext x; simp [nonzeroRadiusSet]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) ↦
      p0 (agentStateCLM i x)) :=
    p0.continuous.comp (agentStateCLM i).continuous
  exact isOpen_ne.preimage hcont

/-- Physical positive-radius domain `\{x : r_i > 0 \text{ for all } i\}` (line 796). -/
def positiveRadiusSet : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) :=
  {x | ∀ i : Fin 3, 0 < agentState x i 0}

theorem isOpen_positiveRadiusSet : IsOpen positiveRadiusSet := by
  have heq : positiveRadiusSet = ⋂ i : Fin 3, {x | 0 < agentState x i 0} := by
    ext x; simp [positiveRadiusSet]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) ↦
      p0 (agentStateCLM i x)) :=
    p0.continuous.comp (agentStateCLM i).continuous
  exact isOpen_Ioi.preimage hcont

theorem positiveRadiusSet_subset_nonzeroRadiusSet :
    positiveRadiusSet ⊆ nonzeroRadiusSet :=
  fun _ hx i ↦ (hx i).ne'

private def caseAColEmbed :
    EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 ↪
      InputCoord (fun _ : Fin 3 ↦ 2) where
  toFun ek := ⟨if ek.1.1 = 0 then 0 else 2, ek.2⟩
  inj' a b h := by
    rcases a with ⟨⟨ea, ha⟩, ka⟩
    rcases b with ⟨⟨eb, hb⟩, kb⟩
    fin_cases ea <;> fin_cases ka <;> fin_cases eb <;> fin_cases kb <;> simp_all

@[simp] private theorem caseAColEmbed_apply
    (ek : EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2) :
    caseAColEmbed ek = ⟨if ek.1.1 = 0 then 0 else 2, ek.2⟩ := rfl

private def fourToEdgeOut :
    Fin 4 → EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2
  | 0 => (⟨0, path3Orientation.adj 0⟩, 0)
  | 1 => (⟨0, path3Orientation.adj 0⟩, 1)
  | 2 => (⟨1, path3Orientation.adj 1⟩, 0)
  | 3 => (⟨1, path3Orientation.adj 1⟩, 1)

private def edgeOutToFour :
    EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 → Fin 4
  | ⟨⟨0, _⟩, 0⟩ => 0
  | ⟨⟨0, _⟩, 1⟩ => 1
  | ⟨⟨1, _⟩, 0⟩ => 2
  | ⟨⟨1, _⟩, 1⟩ => 3

private def caseARowEquiv :
    Fin 4 ≃ EdgeOutCoord (TreeEdge path3Orientation path3Graph) 2 where
  toFun := fourToEdgeOut
  invFun := edgeOutToFour
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with ⟨⟨e, he⟩, k⟩; fin_cases e <;> fin_cases k <;> rfl

private def caseAColFin4 : Fin 4 ↪ InputCoord (fun _ : Fin 3 ↦ 2) :=
  caseARowEquiv.toEmbedding.trans caseAColEmbed

private def sum2To4 : Fin 2 ⊕ Fin 2 → Fin 4
  | .inl 0 => 0
  | .inl 1 => 1
  | .inr 0 => 2
  | .inr 1 => 3

private def fourToSum2 : Fin 4 → Fin 2 ⊕ Fin 2
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inr 0
  | 3 => .inr 1

private def sum2Equiv4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := sum2To4
  invFun := fourToSum2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

private theorem treeLiftMatrix_caseA_submatrix_apply (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) (a b : Fin 4) :
    (oscillatorNetworkCaseA ω).treeLiftMatrix
        path3Orientation path3Graph le_rfl x (caseARowEquiv a) (caseAColFin4 b) =
      (path3Orientation.restrictSpanningTree path3Graph le_rfl).incidenceMatrix
          (caseAColFin4 b).1 (caseARowEquiv a).1 *
        oscillatorOutputJacMat (agentState x (caseAColFin4 b).1)
          (caseARowEquiv a).2 (caseAColFin4 b).2 :=
  treeLiftMatrix_oscillatorNetworkCaseA_apply ω x (caseARowEquiv a) (caseAColFin4 b)

private theorem det_submatrix_treeLiftMatrix_caseA (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) :
    (((oscillatorNetworkCaseA ω).treeLiftMatrix
        path3Orientation path3Graph le_rfl x).submatrix
      caseARowEquiv caseAColFin4).det = agentState x 0 0 * agentState x 2 0 := by
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    ((oscillatorNetworkCaseA ω).treeLiftMatrix
        path3Orientation path3Graph le_rfl x).submatrix
      caseARowEquiv caseAColFin4
  let J0 : Matrix (Fin 2) (Fin 2) ℝ := oscillatorOutputJacMat (agentState x 0)
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := oscillatorOutputJacMat (agentState x 2)
  have hblk : N.submatrix sum2Equiv4 sum2Equiv4 =
      Matrix.fromBlocks (-J0) 0 0 J2 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      · simp only [N, J0, J2, sum2Equiv4, sum2To4, Matrix.submatrix_apply, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂]
        rw [treeLiftMatrix_caseA_submatrix_apply, GraphOrientation.incidenceMatrix_def,
          Matrix.of_apply]
        simp [caseAColFin4, caseARowEquiv, fourToEdgeOut]
  have hdet_eq : N.det = (N.submatrix sum2Equiv4 sum2Equiv4).det := by
    rw [← Matrix.det_reindex_self sum2Equiv4.symm N]
    rfl
  rw [hdet_eq, hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Fintype.card_fin]
  simp only [J0, J2, det_oscillatorOutputJacMat]
  norm_num

/-- **Case A full rank and exact admissibility** (`\label{eq:Atau_caseA}`): at every state
`x ∈ nonzeroRadiusSet`, `\mathrm{rk}(A_\tau^{(A)}(x)) = \mathrm{rk}(A^{(A)}(x)) =
\mathrm{rk}(J(x)) = 4`, so Case A is exactly admissible on `nonzeroRadiusSet` and generically
admissible on all of `\mathbb{R}^6`. -/
theorem rank_oscillatorNetworkCaseA_eq_four (ω : ℝ)
    {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))} (hx : x ∈ nonzeroRadiusSet) :
    ((oscillatorNetworkCaseA ω).treeLiftMatrix path3Orientation path3Graph le_rfl x).rank = 4 ∧
      ((oscillatorNetworkCaseA ω).liftMatrix path3Orientation x).rank = 4 ∧
      ((oscillatorNetworkCaseA ω).edgeJacobian path3Orientation x).rank = 4 ∧
      (oscillatorNetworkCaseA ω).IsExactlyAdmissibleAt path3Orientation x := by
  have hdiff := (oscillatorNetworkCaseA_isAnalytic ω).differentiableOutputAt x
  have hdet :
      (((oscillatorNetworkCaseA ω).treeLiftMatrix
        path3Orientation path3Graph le_rfl x).submatrix
        caseARowEquiv caseAColFin4).det ≠ 0 := by
    rw [det_submatrix_treeLiftMatrix_caseA]
    exact mul_ne_zero (hx 0) (hx 2)
  have h4 : (Fintype.card (Fin 3) - 1) * 2 = 4 := by simp
  have h1 :
      4 ≤ ((oscillatorNetworkCaseA ω).treeLiftMatrix
        path3Orientation path3Graph le_rfl x).rank := by
    calc 4
        = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
      _ = (((oscillatorNetworkCaseA ω).treeLiftMatrix
            path3Orientation path3Graph le_rfl x).submatrix
            caseARowEquiv caseAColFin4).rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ ((oscillatorNetworkCaseA ω).treeLiftMatrix
            path3Orientation path3Graph le_rfl x).rank := Matrix.rank_submatrix_le _ _ _
  have h2 :=
    (oscillatorNetworkCaseA ω).rank_treeLiftMatrix_le_rank_liftMatrix
      path3Orientation path3Graph le_rfl hdiff
  have h3 := (oscillatorNetworkCaseA ω).rank_liftMatrix_le_rank_edgeJacobian path3Orientation x
  have h5 :=
    (oscillatorNetworkCaseA ω).rank_edgeJacobian_le_of_spanningTree
      path3Orientation path3Graph path3Graph_isSpanningTree hdiff
  rw [h4] at h5
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [ControlAffineNetwork.isExactlyAdmissibleAt_iff_rank_eq]
  omega

theorem oscillatorNetworkCaseA_isExactlyAdmissibleOn (ω : ℝ) :
    (oscillatorNetworkCaseA ω).IsExactlyAdmissibleOn path3Orientation nonzeroRadiusSet :=
  fun _ hx ↦ (rank_oscillatorNetworkCaseA_eq_four ω hx).2.2.2

theorem oscillatorNetworkCaseA_isExactlyAdmissibleOn_positiveRadiusSet (ω : ℝ) :
    (oscillatorNetworkCaseA ω).IsExactlyAdmissibleOn path3Orientation positiveRadiusSet :=
  fun _ hx ↦ oscillatorNetworkCaseA_isExactlyAdmissibleOn ω _
    (positiveRadiusSet_subset_nonzeroRadiusSet hx)

private theorem measure_agentState_zero_eq_zero (i : Fin 3) :
    MeasureTheory.volume
      {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) | agentState x i 0 = 0} = 0 := by
  let φCLM : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp (agentStateCLM i)
  have hφ : AnalyticOnNhd ℝ φCLM Set.univ := φCLM.analyticOnNhd Set.univ
  have hset :
      {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) | agentState x i 0 = 0} =
        {x ∈ (Set.univ : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)))) |
          φCLM x = 0} := by
    ext x
    simp [φCLM]
  rw [hset]
  exact hφ.measure_setOf_eq_zero isPreconnected_univ
    ⟨WithLp.toLp 2 fun _ ↦ 1, trivial, one_ne_zero⟩

theorem oscillatorNetworkCaseA_isGenericallyAdmissible (ω : ℝ) :
    (oscillatorNetworkCaseA ω).IsGenericallyAdmissible path3Orientation := by
  rw [ControlAffineNetwork.isGenericallyAdmissible_iff, MeasureTheory.ae_iff]
  have hsub : {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) |
      ¬ (oscillatorNetworkCaseA ω).IsExactlyAdmissibleAt path3Orientation x} ⊆
      ⋃ i : Fin 3,
        {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) | agentState x i 0 = 0} := by
    intro x hnot
    by_contra hmem
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hmem
    exact hnot (rank_oscillatorNetworkCaseA_eq_four ω hmem).2.2.2
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.measure_iUnion_null measure_agentState_zero_eq_zero)

/-- In Case A, for every `x ∈ nonzeroRadiusSet`, the feasible edge tangent space is all of
`\mathbb{R}^4`, `\Pi(x) = I_4`, and the desired edge velocity reduces to the Euclidean
gradient flow `v^\star(F(x)) = -F(x)` (lines 850–851). -/
theorem desiredEdgeVelocity_oscillatorNetworkCaseA (ω : ℝ)
    {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))} (hx : x ∈ nonzeroRadiusSet) :
    (oscillatorNetworkCaseA ω).edgeTangentSubspace path3Orientation x = ⊤ ∧
      (oscillatorNetworkCaseA ω).desiredEdgeVelocity path3Orientation x =
        -(oscillatorNetworkCaseA ω).edgeMap path3Orientation x := by
  have hJrank : ((oscillatorNetworkCaseA ω).edgeJacobian path3Orientation x).rank = 4 :=
    (rank_oscillatorNetworkCaseA_eq_four ω hx).2.2.1
  have htop : (oscillatorNetworkCaseA ω).edgeTangentSubspace path3Orientation x = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [ControlAffineNetwork.finrank_edgeTangentSubspace, hJrank]
    simp
  refine ⟨htop, ?_⟩
  rw [ControlAffineNetwork.desiredEdgeVelocity_def,
    ((oscillatorNetworkCaseA ω).euclidLin_edgeOrthProjector_eq_self_iff
      path3Orientation x _).mpr (htop ▸ Submodule.mem_top)]

/-- **Case A closed-loop output agreement**: along any trajectory of `oscillatorNetworkCaseA ω`
on `[t₀, \infty)` remaining in `nonzeroRadiusSet` under `modelController`, the edge disagreement
satisfies `\|z(t)\| = e^{-(t - t₀)} \|z(t₀)\|` and reaches asymptotic output agreement. -/
theorem oscillatorNetworkCaseA_reachesOutputAgreement (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))} {t₀ : ℝ}
    (htraj : (oscillatorNetworkCaseA ω).IsTrajectoryOn x
      (fun t ↦ (oscillatorNetworkCaseA ω).modelController path3Orientation (x t))
      (Set.Ici t₀))
    (hr : ∀ t ∈ Set.Ici t₀, x t ∈ nonzeroRadiusSet) :
    (oscillatorNetworkCaseA ω).ReachesOutputAgreement path3Orientation x :=
  (oscillatorNetworkCaseA ω).reachesOutputAgreement_modelController path3Orientation htraj
    (fun t _ ↦ (oscillatorNetworkCaseA_isAnalytic ω).differentiableOutputAt (x t))
    (fun t ht ↦ oscillatorNetworkCaseA_isExactlyAdmissibleOn ω (x t) (hr t ht))
    (fun t ht ↦ (desiredEdgeVelocity_oscillatorNetworkCaseA ω (hr t ht)).1 ▸ Submodule.mem_top)

theorem oscillatorNetworkCaseA_reachesOutputAgreement_positiveRadiusSet (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))} {t₀ : ℝ}
    (htraj : (oscillatorNetworkCaseA ω).IsTrajectoryOn x
      (fun t ↦ (oscillatorNetworkCaseA ω).modelController path3Orientation (x t))
      (Set.Ici t₀))
    (hr : ∀ t ∈ Set.Ici t₀, x t ∈ positiveRadiusSet) :
    (oscillatorNetworkCaseA ω).ReachesOutputAgreement path3Orientation x :=
  oscillatorNetworkCaseA_reachesOutputAgreement ω htraj fun t ht ↦
    positiveRadiusSet_subset_nonzeroRadiusSet (hr t ht)

/-- Synchronized rotating limit-cycle state `x_i(t) = [1, \omega t]^T` (`i = 0, 1, 2`). -/
noncomputable def oscillatorLimitCycleState (ω t : ℝ) :
    EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) :=
  colState fun _ ↦ WithLp.toLp 2 ![1, ω * t]

@[simp] theorem agentState_oscillatorLimitCycleState (ω t : ℝ) (i : Fin 3) :
    agentState (oscillatorLimitCycleState ω t) i = WithLp.toLp 2 ![1, ω * t] :=
  agentState_colState _ i

theorem oscillatorLimitCycleState_mem_positiveRadiusSet (ω t : ℝ) :
    oscillatorLimitCycleState ω t ∈ positiveRadiusSet := by
  intro i
  simp [oscillatorLimitCycleState]

/-- **Case A explicit closed-loop trajectory witness**: for every `\omega \in \mathbb{R}` (in
particular `\omega > 0`), `t \mapsto oscillatorLimitCycleState \omega t` is an exact closed-loop
trajectory of `oscillatorNetworkCaseA ω` under `modelController` on `[0, \infty)` remaining in
`nonzeroRadiusSet` and satisfying `ReachesOutputAgreement` (with non-constant planar rotation
whenever `\omega \ne 0`). -/
theorem oscillatorNetworkCaseA_limitCycle_witness (ω : ℝ) :
    (∀ t ∈ Set.Ici (0 : ℝ), oscillatorLimitCycleState ω t ∈ nonzeroRadiusSet) ∧
      (oscillatorNetworkCaseA ω).IsTrajectoryOn (oscillatorLimitCycleState ω)
        (fun t ↦ (oscillatorNetworkCaseA ω).modelController path3Orientation
          (oscillatorLimitCycleState ω t))
        (Set.Ici 0) ∧
      (oscillatorNetworkCaseA ω).ReachesOutputAgreement path3Orientation
        (oscillatorLimitCycleState ω) ∧
      (ω ≠ 0 →
        (oscillatorNetworkCaseA ω).outputMap 0
            (agentState (oscillatorLimitCycleState ω (Real.pi / ω)) 0) ≠
          (oscillatorNetworkCaseA ω).outputMap 0
            (agentState (oscillatorLimitCycleState ω 0) 0)) := by
  have hnon : ∀ t ∈ Set.Ici (0 : ℝ), oscillatorLimitCycleState ω t ∈ nonzeroRadiusSet := by
    intro t _ i
    simp [oscillatorLimitCycleState]
  have hedge0 : ∀ t : ℝ,
      (oscillatorNetworkCaseA ω).edgeMap path3Orientation (oscillatorLimitCycleState ω t) = 0 := by
    intro t
    apply ext_edgeSlice
    intro e
    simp [oscillatorNetworkCaseA]
  have hctrl0 : ∀ t : ℝ,
      (oscillatorNetworkCaseA ω).modelController path3Orientation
        (oscillatorLimitCycleState ω t) = 0 := by
    intro t
    have hdes0 :
        (oscillatorNetworkCaseA ω).desiredEdgeVelocity path3Orientation
          (oscillatorLimitCycleState ω t) = 0 := by
      have ht_non : oscillatorLimitCycleState ω t ∈ nonzeroRadiusSet :=
        positiveRadiusSet_subset_nonzeroRadiusSet
          (oscillatorLimitCycleState_mem_positiveRadiusSet ω t)
      rw [(desiredEdgeVelocity_oscillatorNetworkCaseA ω ht_non).2, hedge0 t, neg_zero]
    have hJdrift0 :
        euclidLin ((oscillatorNetworkCaseA ω).edgeJacobian path3Orientation
            (oscillatorLimitCycleState ω t))
          ((oscillatorNetworkCaseA ω).stackedDrift (oscillatorLimitCycleState ω t)) = 0 := by
      rw [(oscillatorNetworkCaseA ω).edgeJacobian_eq_mul path3Orientation
          ((oscillatorNetworkCaseA_isAnalytic ω).differentiableOutputAt _),
        euclidLin_mul_apply]
      apply ext_edgeSlice
      intro e
      simp [agentOutputJacobian_oscillatorNetworkCaseA]
      simp [oscillatorNetworkCaseA]
    rw [ControlAffineNetwork.modelController_def, ControlAffineNetwork.liftRhs_def, hdes0,
      hJdrift0, sub_zero, map_zero]
  have htraj : (oscillatorNetworkCaseA ω).IsTrajectoryOn (oscillatorLimitCycleState ω)
      (fun t ↦ (oscillatorNetworkCaseA ω).modelController path3Orientation
        (oscillatorLimitCycleState ω t))
      (Set.Ici 0) := by
    rw [(oscillatorNetworkCaseA ω).isTrajectoryOn_iff_agent]
    intro t _ i
    rw [hctrl0 t]
    have hcurve :
        (fun s ↦ agentState (oscillatorLimitCycleState ω s) i) =
          fun s ↦ WithLp.toLp 2 ![1, ω * s] :=
      funext fun s ↦ agentState_oscillatorLimitCycleState ω s i
    rw [hcurve]
    have hd0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hd1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hd : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![1, ω * s]) (WithLp.toLp 2 ![0, ω]) t := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
      have hpi : HasDerivAt (fun s : ℝ ↦ (![1, ω * s] : Fin 2 → ℝ)) ![0, ω] t := by
        rw [hasDerivAt_pi]
        intro k
        fin_cases k
        · exact hd0
        · exact hd1
      simpa [e, Function.comp_def] using
        e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    convert hd using 1
    ext k
    fin_cases k <;> simp [oscillatorNetworkCaseA, oscillatorDrift]
  refine ⟨hnon, htraj, oscillatorNetworkCaseA_reachesOutputAgreement ω htraj hnon, ?_⟩
  intro hω heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp only [oscillatorNetworkCaseA, oscillatorOutput_apply_zero,
    agentState_oscillatorLimitCycleState, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_div_cancel₀ _ hω, Real.cos_pi, mul_zero, Real.cos_zero] at h0
  linarith

/-- **Case B combinatorial rank obstruction** (`\label{eq:Atau_caseB}`, lines 913–915): for
every state `x \in \mathbb{R}^6`, `\mathrm{rk}(A_\tau^{(B)}(x)) = \mathrm{rk}(A^{(B)}(x)) \le
\nu(\mathcal{H}_\tau^{(B)}) = 3 < 4`. -/
theorem rank_liftMatrix_oscillatorNetworkCaseB_le (ω : ℝ)
    (x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))) :
    ((oscillatorNetworkCaseB ω).treeLiftMatrix path3Orientation path3Graph le_rfl x).rank ≤ 3 ∧
      ((oscillatorNetworkCaseB ω).liftMatrix path3Orientation x).rank ≤ 3 := by
  have hdiff := (oscillatorNetworkCaseB_isAnalytic ω).differentiableOutputAt x
  have hsupp : ∀ ek il, ¬ caseBSparsityGraph.Adj ek il →
      (oscillatorNetworkCaseB ω).treeLiftMatrix path3Orientation path3Graph le_rfl x ek il = 0 := by
    intro ek il hnot
    rw [treeLiftMatrix_oscillatorNetworkCaseB_apply]
    simp only [caseBSparsityGraph_adj_iff, not_and] at hnot
    by_cases hinc : il.1 = path3Orientation.src ek.1.1 ∨ il.1 = path3Orientation.tgt ek.1.1
    · have hl : il.2 ≠ 0 := hnot hinc
      rcases ek with ⟨e, k⟩
      rcases il with ⟨i, l⟩
      dsimp only at hl ⊢
      fin_cases k <;> fin_cases l <;> simp_all
    · push Not at hinc
      have h0 :
          (path3Orientation.restrictSpanningTree path3Graph le_rfl).incidenceMatrix il.1 ek.1 =
            0 :=
        (path3Orientation.restrictSpanningTree path3Graph le_rfl).incidenceMatrix_of_ne
          hinc.1 hinc.2
      rw [h0, zero_mul]
  have htree :
      ((oscillatorNetworkCaseB ω).treeLiftMatrix path3Orientation path3Graph le_rfl x).rank ≤ 3 :=
    (rank_le_maxMatchingCard_of_supported caseBSparsityGraph _ hsupp).trans_eq
      maxMatchingCard_caseBSparsityGraph
  have hsub :=
    (oscillatorNetworkCaseB ω).treeLiftMatrix_eq_submatrix
      path3Orientation path3Graph le_rfl hdiff
  have hfull : ((oscillatorNetworkCaseB ω).liftMatrix path3Orientation x).rank ≤ 3 := by
    have heq : (oscillatorNetworkCaseB ω).liftMatrix path3Orientation x =
        ((oscillatorNetworkCaseB ω).treeLiftMatrix
            path3Orientation path3Graph le_rfl x).submatrix
          (fun ek : EdgeOutCoord (Fin 2) 2 ↦ (⟨ek.1, path3Orientation.adj ek.1⟩, ek.2)) id := by
      ext ⟨e, k⟩ il
      have h1 := congrFun (congrFun hsub (⟨e, path3Orientation.adj e⟩, k)) il
      simpa using h1.symm
    rw [heq]
    exact (Matrix.rank_submatrix_le _ _ _).trans htree
  exact ⟨htree, hfull⟩

/-- **Case B fails exact admissibility everywhere on `nonzeroRadiusSet`**. -/
theorem not_oscillatorNetworkCaseB_isExactlyAdmissibleAt (ω : ℝ)
    {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))} (hx : x ∈ nonzeroRadiusSet) :
    ¬ (oscillatorNetworkCaseB ω).IsExactlyAdmissibleAt path3Orientation x := by
  rw [ControlAffineNetwork.isExactlyAdmissibleAt_iff_rank_eq]
  have hA : ((oscillatorNetworkCaseB ω).liftMatrix path3Orientation x).rank ≤ 3 :=
    (rank_liftMatrix_oscillatorNetworkCaseB_le ω x).2
  have hJ : ((oscillatorNetworkCaseB ω).edgeJacobian path3Orientation x).rank = 4 :=
    (rank_oscillatorNetworkCaseA_eq_four ω hx).2.2.1
  omega

/-- **Case B fails generic admissibility**. -/
theorem not_oscillatorNetworkCaseB_isGenericallyAdmissible (ω : ℝ) :
    ¬ (oscillatorNetworkCaseB ω).IsGenericallyAdmissible path3Orientation := by
  intro hgen
  have hae : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ nonzeroRadiusSet ∧
        (oscillatorNetworkCaseB ω).IsExactlyAdmissibleAt path3Orientation x := by
    have hnon : ∀ᵐ x ∂MeasureTheory.volume, x ∈ nonzeroRadiusSet := by
      rw [MeasureTheory.ae_iff]
      have hcompl : {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) |
          ¬ x ∈ nonzeroRadiusSet} =
          ⋃ i : Fin 3,
            {x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) | agentState x i 0 = 0} := by
        ext x; simp [nonzeroRadiusSet]
      rw [hcompl]
      exact MeasureTheory.measure_iUnion_null measure_agentState_zero_eq_zero
    exact hnon.and hgen
  obtain ⟨x, hx_non, hx_adm⟩ := hae.exists
  exact not_oscillatorNetworkCaseB_isExactlyAdmissibleAt ω hx_non hx_adm

/-- **Case B invariant phase evolution** (line 842): along ANY trajectory of
`oscillatorNetworkCaseB ω` on `[t₀, \infty)` under ANY control input `u(t)`, `\dot \theta_i(t) =
\omega` and `\theta_i(t) = \theta_i(t₀) + \omega (t - t₀)` for all `i : Fin 3`. -/
theorem oscillatorNetworkCaseB_angle_eq (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))}
    {u : ℝ → EuclideanSpace ℝ (InputCoord (fun _ : Fin 3 ↦ 2))} {t₀ : ℝ}
    (htraj : (oscillatorNetworkCaseB ω).IsTrajectoryOn x u (Set.Ici t₀))
    (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    agentState (x t) i 1 = agentState (x t₀) i 1 + ω * (t - t₀) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hθ : ∀ s ∈ Set.Ici t₀, HasDerivAt (fun τ ↦ p1 (agentState (x τ) i)) ω s := by
    intro s hs
    have hxi := ((oscillatorNetworkCaseB ω).isTrajectoryOn_iff_agent x u (Set.Ici t₀)).mp
      htraj s hs i
    convert p1.hasFDerivAt.comp_hasDerivAt s hxi using 1
    · rfl
    · dsimp only [p1, PiLp.proj_apply]
      simp [oscillatorNetworkCaseB, caseBInputMat, euclidLin_apply, Matrix.mulVec, dotProduct]
  let g : ℝ → ℝ := fun s ↦ p1 (agentState (x s) i) - ω * (s - t₀)
  have hg : ∀ s ∈ Set.Ici t₀, HasDerivAt g 0 s := fun s hs ↦ by
    have hlin : HasDerivAt (fun τ ↦ ω * (τ - t₀)) ω s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ω
    convert (hθ s hs).sub hlin using 1
    simp
  have hconst := (convex_Ici t₀).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      ext
      simp only [zero_apply]
      exact (hg s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ s hs))
    ht Set.self_mem_Ici
  dsimp only [g, p1] at hconst
  simp only [PiLp.proj_apply, agentState_def, WithLp.ofLp_toLp] at hconst ⊢
  linarith

/-- **Case B planar distance lower bound from invariant phase difference** (lines 842–843 &
916): along ANY trajectory of `oscillatorNetworkCaseB ω` on `[t₀, \infty)` under ANY control
input `u(t)`, since `\theta_0(t) - \theta_1(t) = \theta_0(t₀) - \theta_1(t₀)`, the squared planar
distance satisfies `\|y_0(t) - y_1(t)\|^2 = (r_0(t) - r_1(t))^2 + 2 r_0(t) r_1(t) (1 -
\cos(\theta_0(t₀) - \theta_1(t₀))) \ge 2 r_0(t) r_1(t) (1 - \cos(\theta_0(t₀) - \theta_1(t₀)))`. -/
theorem oscillatorNetworkCaseB_norm_sub_sq_ge (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))}
    {u : ℝ → EuclideanSpace ℝ (InputCoord (fun _ : Fin 3 ↦ 2))} {t₀ : ℝ}
    (htraj : (oscillatorNetworkCaseB ω).IsTrajectoryOn x u (Set.Ici t₀))
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    2 * agentState (x t) 0 0 * agentState (x t) 1 0 *
        (1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1)) ≤
      ‖(oscillatorNetworkCaseB ω).outputMap 0 (agentState (x t) 0) -
        (oscillatorNetworkCaseB ω).outputMap 1 (agentState (x t) 1)‖ ^ 2 := by
  have hθ0 := oscillatorNetworkCaseB_angle_eq ω htraj 0 ht
  have hθ1 := oscillatorNetworkCaseB_angle_eq ω htraj 1 ht
  have hΔ : agentState (x t) 0 1 - agentState (x t) 1 1 =
      agentState (x t₀) 0 1 - agentState (x t₀) 1 1 := by
    linarith
  set r0 : ℝ := agentState (x t) 0 0
  set r1 : ℝ := agentState (x t) 1 0
  set θ0 : ℝ := agentState (x t) 0 1
  set θ1 : ℝ := agentState (x t) 1 1
  have hcs0 : Real.cos θ0 ^ 2 + Real.sin θ0 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ0
  have hcs1 : Real.cos θ1 ^ 2 + Real.sin θ1 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ1
  have hsub_cos : Real.cos θ0 * Real.cos θ1 + Real.sin θ0 * Real.sin θ1 = Real.cos (θ0 - θ1) :=
    (Real.cos_sub θ0 θ1).symm
  have hnorm_sq :
      ‖(oscillatorNetworkCaseB ω).outputMap 0 (agentState (x t) 0) -
        (oscillatorNetworkCaseB ω).outputMap 1 (agentState (x t) 1)‖ ^ 2 =
      (r0 - r1) ^ 2 + 2 * r0 * r1 * (1 - Real.cos (θ0 - θ1)) := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      oscillatorNetworkCaseB, oscillatorOutput_apply_zero, oscillatorOutput_apply_one, r0, r1,
      θ0, θ1]
    calc (r0 * Real.cos θ0 - r1 * Real.cos θ1) ^ 2 + (r0 * Real.sin θ0 - r1 * Real.sin θ1) ^ 2
        = r0 ^ 2 * (Real.cos θ0 ^ 2 + Real.sin θ0 ^ 2) +
            r1 ^ 2 * (Real.cos θ1 ^ 2 + Real.sin θ1 ^ 2) -
            2 * r0 * r1 * (Real.cos θ0 * Real.cos θ1 + Real.sin θ0 * Real.sin θ1) := by ring
      _ = r0 ^ 2 * 1 + r1 ^ 2 * 1 - 2 * r0 * r1 * Real.cos (θ0 - θ1) := by
          rw [hcs0, hcs1, hsub_cos]
      _ = (r0 - r1) ^ 2 + 2 * r0 * r1 * (1 - Real.cos (θ0 - θ1)) := by ring
  rw [hnorm_sq, hΔ]
  linarith [sq_nonneg (r0 - r1)]

/-- **Case B persistent phase-offset obstruction under arbitrary radial control** (lines 842–843
& 916): along ANY trajectory of `oscillatorNetworkCaseB ω` on `[t₀, \infty)` under ANY control
input `u(t)` whose radii stay bounded below by `r_{\min} > 0` (`r_0(t), r_1(t) \ge r_{\min}`),
whenever the initial phase difference is not an integer multiple of `2\pi`
(`\cos(\theta_0(t₀) - \theta_1(t₀)) < 1`), `\|y_0(t) - y_1(t)\|^2 \ge 2 r_{\min}^2
(1 - \cos(\theta_0(t₀) - \theta_1(t₀))) > 0` for all `t \ge t₀`, so planar synchronization fails
(`¬ ReachesOutputAgreement`). -/
theorem not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))}
    {u : ℝ → EuclideanSpace ℝ (InputCoord (fun _ : Fin 3 ↦ 2))} {t₀ rmin : ℝ}
    (htraj : (oscillatorNetworkCaseB ω).IsTrajectoryOn x u (Set.Ici t₀))
    (hrmin : 0 < rmin)
    (hr : ∀ t ∈ Set.Ici t₀, rmin ≤ agentState (x t) 0 0 ∧ rmin ≤ agentState (x t) 1 0)
    (hphase : Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1) < 1) :
    ¬ (oscillatorNetworkCaseB ω).ReachesOutputAgreement path3Orientation x := by
  intro hagree
  have hedge0 :=
    ((oscillatorNetworkCaseB ω).reachesOutputAgreement_iff_edge path3Orientation x).mp
      hagree (0 : Fin 2)
  have hlim0 : Filter.Tendsto
      (fun t ↦ ‖(oscillatorNetworkCaseB ω).outputMap 0 (agentState (x t) 0) -
        (oscillatorNetworkCaseB ω).outputMap 1 (agentState (x t) 1)‖)
      Filter.atTop (nhds 0) := by
    have hnorm := hedge0.norm
    simpa only [path3Orientation_src_zero, path3Orientation_tgt_zero, norm_sub_rev,
      norm_zero] using hnorm
  have hlim_sq : Filter.Tendsto
      (fun t ↦ ‖(oscillatorNetworkCaseB ω).outputMap 0 (agentState (x t) 0) -
        (oscillatorNetworkCaseB ω).outputMap 1 (agentState (x t) 1)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using hlim0.pow 2
  set c : ℝ := 2 * rmin ^ 2 * (1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1))
  have hc_pos : 0 < c := by
    have h1m : 0 < 1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1) :=
      sub_pos.mpr hphase
    positivity
  have hle : c ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_sq ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    have h1m : 0 ≤ 1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1) :=
      sub_nonneg.mpr hphase.le
    have hr0 := (hr t ht).1
    have hr1 := (hr t ht).2
    have hprod : rmin ^ 2 ≤ agentState (x t) 0 0 * agentState (x t) 1 0 := by
      nlinarith
    calc c
        = 2 * rmin ^ 2 * (1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1)) := rfl
      _ ≤ 2 * (agentState (x t) 0 0 * agentState (x t) 1 0) *
            (1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1)) := by
          gcongr
      _ = 2 * agentState (x t) 0 0 * agentState (x t) 1 0 *
            (1 - Real.cos (agentState (x t₀) 0 1 - agentState (x t₀) 1 1)) := by ring
      _ ≤ ‖(oscillatorNetworkCaseB ω).outputMap 0 (agentState (x t) 0) -
            (oscillatorNetworkCaseB ω).outputMap 1 (agentState (x t) 1)‖ ^ 2 :=
          oscillatorNetworkCaseB_norm_sub_sq_ge ω htraj ht
  linarith

/-- **Case B persistent phase-offset obstruction on the unit limit cycle** (lines 842–843 &
916): specialization of `not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge` to
the unit limit cycle `r_i(t) = 1`. -/
theorem not_oscillatorNetworkCaseB_reachesOutputAgreement (ω : ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2))}
    {u : ℝ → EuclideanSpace ℝ (InputCoord (fun _ : Fin 3 ↦ 2))} {t₀ : ℝ}
    (htraj : (oscillatorNetworkCaseB ω).IsTrajectoryOn x u (Set.Ici t₀))
    (hr : ∀ t ∈ Set.Ici t₀, ∀ i : Fin 3, agentState (x t) i 0 = 1)
    (hphase : (oscillatorNetworkCaseB ω).outputMap 0 (agentState (x t₀) 0) ≠
      (oscillatorNetworkCaseB ω).outputMap 1 (agentState (x t₀) 1)) :
    ¬ (oscillatorNetworkCaseB ω).ReachesOutputAgreement path3Orientation x := by
  refine not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge ω htraj zero_lt_one
    (fun t ht ↦ ⟨by rw [hr t ht 0], by rw [hr t ht 1]⟩) ?_
  set θ0 : ℝ := agentState (x t₀) 0 1
  set θ1 : ℝ := agentState (x t₀) 1 1
  refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos1 ↦ hphase ?_
  have hsq : (Real.cos θ0 - Real.cos θ1) ^ 2 + (Real.sin θ0 - Real.sin θ1) ^ 2 = 0 := by
    have hcs0 : Real.cos θ0 ^ 2 + Real.sin θ0 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ0
    have hcs1 : Real.cos θ1 ^ 2 + Real.sin θ1 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ1
    have hsub_cos : Real.cos θ0 * Real.cos θ1 + Real.sin θ0 * Real.sin θ1 = Real.cos (θ0 - θ1) :=
      (Real.cos_sub θ0 θ1).symm
    calc (Real.cos θ0 - Real.cos θ1) ^ 2 + (Real.sin θ0 - Real.sin θ1) ^ 2
        = (Real.cos θ0 ^ 2 + Real.sin θ0 ^ 2) + (Real.cos θ1 ^ 2 + Real.sin θ1 ^ 2) -
            2 * (Real.cos θ0 * Real.cos θ1 + Real.sin θ0 * Real.sin θ1) := by ring
      _ = 1 + 1 - 2 * Real.cos (θ0 - θ1) := by rw [hcs0, hcs1, hsub_cos]
      _ = 0 := by rw [hcos1]; ring
  have hcos_eq : Real.cos θ0 = Real.cos θ1 := by nlinarith [sq_nonneg (Real.sin θ0 - Real.sin θ1)]
  have hsin_eq : Real.sin θ0 = Real.sin θ1 := by nlinarith [sq_nonneg (Real.cos θ0 - Real.cos θ1)]
  ext k
  fin_cases k
  · change oscillatorOutput (agentState (x t₀) 0) 0 = oscillatorOutput (agentState (x t₀) 1) 0
    rw [oscillatorOutput_apply_zero, oscillatorOutput_apply_zero, hr t₀ Set.self_mem_Ici 0,
      hr t₀ Set.self_mem_Ici 1, one_mul, one_mul]
    exact hcos_eq
  · change oscillatorOutput (agentState (x t₀) 0) 1 = oscillatorOutput (agentState (x t₀) 1) 1
    rw [oscillatorOutput_apply_one, oscillatorOutput_apply_one, hr t₀ Set.self_mem_Ici 0,
      hr t₀ Set.self_mem_Ici 1, one_mul, one_mul]
    exact hsin_eq

/-- For Lebesgue-almost every initial state `x ∈ ℝ⁶`, `\cos(\theta_0 - \theta_1) < 1`
(line 843). -/
theorem ae_cos_phase_diff_lt_one :
    ∀ᵐ x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) ∂MeasureTheory.volume,
      Real.cos (agentState x 0 1 - agentState x 1 1) < 1 := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let θ0 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) →L[ℝ] ℝ := p1.comp (agentStateCLM 0)
  let θ1 : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) →L[ℝ] ℝ := p1.comp (agentStateCLM 1)
  let φ : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) → ℝ :=
    fun x ↦ 1 - Real.cos (θ0 x - θ1 x)
  have hθ : AnalyticOnNhd ℝ (fun x ↦ θ0 x - θ1 x) Set.univ :=
    (θ0.analyticOnNhd Set.univ).sub (θ1.analyticOnNhd Set.univ)
  have hφ : AnalyticOnNhd ℝ φ Set.univ :=
    analyticOnNhd_const.sub (fun x _ ↦ Real.analyticAt_cos.comp (hθ x trivial))
  let x₀ : EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) :=
    colState fun i ↦ WithLp.toLp 2 ![0, if i = 0 then Real.pi else 0]
  have hx₀ : φ x₀ ≠ 0 := by
    simp [φ, θ0, θ1, p1, x₀]
  have hzero :
      MeasureTheory.volume
        {x ∈ (Set.univ : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)))) |
          φ x = 0} = 0 :=
    hφ.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, Set.mem_univ x₀, hx₀⟩
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hzero
  refine ⟨Set.mem_univ x, ?_⟩
  simp only [Set.mem_ofPred_eq, not_lt] at hx
  have heq : Real.cos (agentState x 0 1 - agentState x 1 1) = 1 :=
    le_antisymm (Real.cos_le_one _) hx
  simp only [φ, θ0, θ1, p1, ContinuousLinearMap.comp_apply, agentStateCLM_apply, PiLp.proj_apply]
  rw [heq, sub_self]

/-- Phase-shifted rotating limit-cycle state `x_i(t) = [1, \omega t + i \pi / 2]^T`
(`i = 0, 1, 2`). -/
noncomputable def oscillatorShiftedLimitCycleState (ω t : ℝ) :
    EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)) :=
  colState fun i ↦ WithLp.toLp 2 ![1, ω * t + (i : ℝ) * (Real.pi / 2)]

@[simp] theorem agentState_oscillatorShiftedLimitCycleState (ω t : ℝ) (i : Fin 3) :
    agentState (oscillatorShiftedLimitCycleState ω t) i =
      WithLp.toLp 2 ![1, ω * t + (i : ℝ) * (Real.pi / 2)] :=
  agentState_colState _ i

/-- **Case B explicit non-synchronizing trajectory witness**: for every `\omega \in \mathbb{R}`,
`t \mapsto oscillatorShiftedLimitCycleState \omega t` is an exact open-loop (`u = 0`) trajectory
of `oscillatorNetworkCaseB ω` on `[0, \infty)` with unit radii `r_i(t) = 1` and persistent
`\pi/2` phase separation (`\cos(\theta_0(0) - \theta_1(0)) = 0 < 1`), certifying non-vacuity of
`not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge` and
`not_oscillatorNetworkCaseB_reachesOutputAgreement`. -/
theorem oscillatorNetworkCaseB_limitCycle_witness (ω : ℝ) :
    (oscillatorNetworkCaseB ω).IsTrajectoryOn (oscillatorShiftedLimitCycleState ω)
        (fun _ ↦ 0) (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin 3,
        agentState (oscillatorShiftedLimitCycleState ω t) i 0 = 1) ∧
      Real.cos (agentState (oscillatorShiftedLimitCycleState ω 0) 0 1 -
        agentState (oscillatorShiftedLimitCycleState ω 0) 1 1) < 1 ∧
      ¬ (oscillatorNetworkCaseB ω).ReachesOutputAgreement path3Orientation
        (oscillatorShiftedLimitCycleState ω) := by
  have htraj : (oscillatorNetworkCaseB ω).IsTrajectoryOn (oscillatorShiftedLimitCycleState ω)
      (fun _ ↦ 0) (Set.Ici 0) := by
    rw [(oscillatorNetworkCaseB ω).isTrajectoryOn_iff_agent]
    intro t _ i
    have hcurve :
        (fun s ↦ agentState (oscillatorShiftedLimitCycleState ω s) i) =
          fun s ↦ WithLp.toLp 2 ![1, ω * s + (i : ℝ) * (Real.pi / 2)] :=
      funext fun s ↦ agentState_oscillatorShiftedLimitCycleState ω s i
    rw [hcurve]
    have hd0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hd1 : HasDerivAt (fun s : ℝ ↦ ω * s + (i : ℝ) * (Real.pi / 2)) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const ((i : ℝ) * (Real.pi / 2))
    have hd :
        HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![1, ω * s + (i : ℝ) * (Real.pi / 2)])
          (WithLp.toLp 2 ![0, ω]) t := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
      have hpi :
          HasDerivAt (fun s : ℝ ↦ (![1, ω * s + (i : ℝ) * (Real.pi / 2)] : Fin 2 → ℝ))
            ![0, ω] t := by
        rw [hasDerivAt_pi]
        intro k
        fin_cases k
        · exact hd0
        · exact hd1
      simpa [e, Function.comp_def] using
        e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    convert hd using 1
    ext k
    fin_cases k <;> simp [oscillatorNetworkCaseB, oscillatorDrift]
  have hr : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin 3,
      agentState (oscillatorShiftedLimitCycleState ω t) i 0 = 1 := by
    intro t _ i
    simp [oscillatorShiftedLimitCycleState]
  have hphase :
      Real.cos (agentState (oscillatorShiftedLimitCycleState ω 0) 0 1 -
        agentState (oscillatorShiftedLimitCycleState ω 0) 1 1) < 1 := by
    simp [oscillatorShiftedLimitCycleState, Real.cos_neg]
  exact ⟨htraj, hr, hphase,
    not_oscillatorNetworkCaseB_reachesOutputAgreement_of_radius_ge ω htraj zero_lt_one
      (fun t ht ↦ ⟨by rw [hr t ht 0], by rw [hr t ht 1]⟩) hphase⟩

/-- Literal entrywise generic independence `HasGenericEntryIndependence` fails for Case A at the
shared vertex `1` between edges `e₀ = (0, 1)` and `e₁ = (1, 2)`. -/
theorem oscillatorNetworkCaseA_not_hasGenericEntryIndependence (ω : ℝ)
    {Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)))} :
    ¬ (oscillatorNetworkCaseA ω).HasGenericEntryIndependence path3Orientation
      path3Graph le_rfl caseASparsityGraph Ω :=
  (oscillatorNetworkCaseA ω).not_hasGenericEntryIndependence_of_shared_vertex path3Orientation
    path3Graph le_rfl caseASparsityGraph
    (fun x _ ↦ (oscillatorNetworkCaseA_isAnalytic ω).differentiableOutputAt x)
    (e₁ := ⟨0, path3Orientation.adj 0⟩) (e₂ := ⟨1, path3Orientation.adj 1⟩)
    (by intro h; cases congrArg Subtype.val h) (v := 1) (Or.inr rfl) (Or.inl rfl) 0 0
    ((treeSparsityGraph_adj _ _ _ _ _).mpr ⟨Or.inr rfl, trivial⟩)
    ((treeSparsityGraph_adj _ _ _ _ _).mpr ⟨Or.inl rfl, trivial⟩)

/-- Literal entrywise generic independence `HasGenericEntryIndependence` fails for Case B at the
shared vertex `1` between edges `e₀ = (0, 1)` and `e₁ = (1, 2)`. -/
theorem oscillatorNetworkCaseB_not_hasGenericEntryIndependence (ω : ℝ)
    {Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 2)))} :
    ¬ (oscillatorNetworkCaseB ω).HasGenericEntryIndependence path3Orientation
      path3Graph le_rfl caseBSparsityGraph Ω :=
  (oscillatorNetworkCaseB ω).not_hasGenericEntryIndependence_of_shared_vertex path3Orientation
    path3Graph le_rfl caseBSparsityGraph
    (fun x _ ↦ (oscillatorNetworkCaseB_isAnalytic ω).differentiableOutputAt x)
    (e₁ := ⟨0, path3Orientation.adj 0⟩) (e₂ := ⟨1, path3Orientation.adj 1⟩)
    (by intro h; cases congrArg Subtype.val h) (v := 1) (Or.inr rfl) (Or.inl rfl) 0 0
    ((caseBSparsityGraph_adj_iff _ _).mpr ⟨Or.inr rfl, rfl⟩)
    ((caseBSparsityGraph_adj_iff _ _).mpr ⟨Or.inl rfl, rfl⟩)

end CaseACaseBBehavior

end Papers.arxiv_2603_17129
