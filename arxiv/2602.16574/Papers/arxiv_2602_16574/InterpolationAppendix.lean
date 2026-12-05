module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16574.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall

/-!
# Control Interpolation Stability and Cost Comparison (Appendix Lemma 2)

Formalizes Appendix Lemma 2 (`\eqref{prin_apen}`) for the semi-Lagrangian $P_1$ finite element
scheme from `Papers/arxiv_2602_16574/Defs.lean`, proved under standard Lean axioms:

1. **Discrete nodal-control Lipschitz constant (`\eqref{laLu}`)**: `discreteCtrlLip`,
   `discreteCtrlLip_nonneg`, `norm_sub_le_discreteCtrlLip_mul`, `discreteCtrlLip_const_space`,
   `discreteCtrlLip_const_time`, `discreteCtrlLip_congr`.
2. **Induced feedback control sequence**: `discreteFeedbackCtrlSeq` and
   `discreteFeedbackCtrlSeq_mem`.
3. **Trajectory stability (`\eqref{lay}`)**: `feedbackTrajLipConst`, `interpFeedbackLipConst`,
   and `norm_discreteTraj_feedback_sub_le` via `discrete_gronwall_step_affine_exp`.
4. **Lemma 2 (`\eqref{prin_apen}`)**: `abs_discreteCost_feedback_sub_le` and
   `abs_discreteCostPaper_feedback_sub_le` for both `discreteCost` and `discreteCostPaper`.

## Source correspondence

* `finite_horizon_rev.tex`: Appendix, Lemma 2
  (`\eqref{prin_apen}`, `\eqref{lay}`), and `\eqref{laLu}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Discrete Nodal-Control Lipschitz Constant (`\eqref{laLu}`) -/

section DiscreteCtrlLip

/-- Discrete nodal-control Lipschitz constant `L_u` (`\eqref{laLu}`) over time indices
`n ≤ l < N` and mesh vertex pairs `(P, Q)`. Defaults to `0` when `n ≥ N` or `mesh` is empty. -/
def discreteCtrlLip {d m : ℕ} (mesh : Finset MeshSimplex[d]) (n N : ℕ)
    (uArr : ℕ → Euc[d] → Euc[m]) : ℝ :=
  let S := Finset.Ico n N ×ˢ (meshVertices mesh ×ˢ meshVertices mesh)
  if h : S.Nonempty then
    max 0 (S.sup' h fun q ↦
      if q.2.1 = q.2.2 then 0 else ‖uArr q.1 q.2.1 - uArr q.1 q.2.2‖ / ‖q.2.1 - q.2.2‖)
  else 0

theorem discreteCtrlLip_def {d m : ℕ} (mesh : Finset MeshSimplex[d]) (n N : ℕ)
    (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteCtrlLip mesh n N uArr =
      let S := Finset.Ico n N ×ˢ (meshVertices mesh ×ˢ meshVertices mesh)
      if h : S.Nonempty then
        max 0 (S.sup' h fun q ↦
          if q.2.1 = q.2.2 then 0 else ‖uArr q.1 q.2.1 - uArr q.1 q.2.2‖ / ‖q.2.1 - q.2.2‖)
      else 0 := by rfl

theorem discreteCtrlLip_nonneg {d m : ℕ} (mesh : Finset MeshSimplex[d]) (n N : ℕ)
    (uArr : ℕ → Euc[d] → Euc[m]) : 0 ≤ discreteCtrlLip mesh n N uArr := by
  rw [discreteCtrlLip_def]; dsimp only
  split_ifs <;> [exact le_max_left _ _; exact le_rfl]

theorem norm_sub_le_discreteCtrlLip_mul {d m : ℕ} {mesh : Finset MeshSimplex[d]} {n N l : ℕ}
    {uArr : ℕ → Euc[d] → Euc[m]} (hnl : n ≤ l) (hlN : l < N) {P Q : Euc[d]}
    (hP : P ∈ meshVertices mesh) (hQ : Q ∈ meshVertices mesh) :
    ‖uArr l P - uArr l Q‖ ≤ discreteCtrlLip mesh n N uArr * ‖P - Q‖ := by
  by_cases hPQ : P = Q
  · simp [hPQ]
  · let S := Finset.Ico n N ×ˢ (meshVertices mesh ×ˢ meshVertices mesh)
    let fS : ℕ × Euc[d] × Euc[d] → ℝ := fun q ↦
      if q.2.1 = q.2.2 then 0 else ‖uArr q.1 q.2.1 - uArr q.1 q.2.2‖ / ‖q.2.1 - q.2.2‖
    have hmem : (l, (P, Q)) ∈ S :=
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hnl, hlN⟩, Finset.mem_product.mpr ⟨hP, hQ⟩⟩
    refine (div_le_iff₀ (norm_sub_pos_iff.mpr hPQ)).mp ?_
    rw [discreteCtrlLip_def]; dsimp only; rw [dite_eq_left ⟨_, hmem⟩]
    refine le_trans ?_ (le_max_right _ _)
    have hsup := Finset.le_sup' fS hmem; dsimp only [fS] at hsup
    rwa [ite_eq_right_iff.mpr fun h ↦ (hPQ h).elim] at hsup

private lemma discreteCtrlLip_eq_zero_of {d m : ℕ} {mesh : Finset MeshSimplex[d]} {n N : ℕ}
    {uArr : ℕ → Euc[d] → Euc[m]}
    (h : ∀ l, n ≤ l → l < N → ∀ P ∈ meshVertices mesh, ∀ Q ∈ meshVertices mesh,
      uArr l P = uArr l Q) :
    discreteCtrlLip mesh n N uArr = 0 := by
  rw [discreteCtrlLip_def]; dsimp only
  split_ifs with hS
  · let fS : ℕ × Euc[d] × Euc[d] → ℝ := fun q ↦
      if q.2.1 = q.2.2 then 0 else ‖uArr q.1 q.2.1 - uArr q.1 q.2.2‖ / ‖q.2.1 - q.2.2‖
    have hq0 : ∀ q ∈ Finset.Ico n N ×ˢ (meshVertices mesh ×ˢ meshVertices mesh), fS q = 0 := by
      intro q hq; obtain ⟨hl, hp⟩ := Finset.mem_product.mp hq
      obtain ⟨hnl, hlN⟩ := Finset.mem_Ico.mp hl; obtain ⟨hP₁, hP₂⟩ := Finset.mem_product.mp hp
      simp [fS, h q.1 hnl hlN q.2.1 hP₁ q.2.2 hP₂]
    have ⟨q₀, hq₀⟩ := hS
    rw [le_antisymm (Finset.sup'_le hS fS fun q hq ↦ (hq0 q hq).le)
      ((hq0 q₀ hq₀).ge.trans (Finset.le_sup' fS hq₀)), max_self]
  · rfl

theorem discreteCtrlLip_const_space {d m : ℕ} (mesh : Finset MeshSimplex[d]) (n N : ℕ)
    (c : Euc[m]) : discreteCtrlLip mesh n N (fun _ _ ↦ c) = 0 :=
  discreteCtrlLip_eq_zero_of fun _ _ _ _ _ _ _ ↦ rfl

theorem discreteCtrlLip_const_time {d m : ℕ} (mesh : Finset MeshSimplex[d]) {n N : ℕ}
    (hn : n < N) (uNode : Euc[d] → Euc[m]) :
    discreteCtrlLip mesh n N (fun _ ↦ uNode) =
      let V := meshVertices mesh ×ˢ meshVertices mesh
      if h : V.Nonempty then
        max 0 (V.sup' h fun p ↦
          if p.1 = p.2 then 0 else ‖uNode p.1 - uNode p.2‖ / ‖p.1 - p.2‖)
      else 0 := by
  rw [discreteCtrlLip_def]; dsimp only
  let V := meshVertices mesh ×ˢ meshVertices mesh
  let fV : Euc[d] × Euc[d] → ℝ := fun p ↦
    if p.1 = p.2 then 0 else ‖uNode p.1 - uNode p.2‖ / ‖p.1 - p.2‖
  let fS : ℕ × Euc[d] × Euc[d] → ℝ := fun q ↦ fV q.2
  by_cases hV : V.Nonempty
  · have ⟨p₀, hp₀⟩ := hV
    have hS : (Finset.Ico n N ×ˢ V).Nonempty :=
      ⟨(n, p₀), Finset.mem_product.mpr ⟨Finset.left_mem_Ico.mpr hn, hp₀⟩⟩
    rw [dite_eq_left hS, dite_eq_left hV]; congr 1
    exact le_antisymm
      (Finset.sup'_le hS fS fun q hq ↦ Finset.le_sup' fV (Finset.mem_product.mp hq).2)
      (Finset.sup'_le hV fV fun p hp ↦ (Finset.le_sup' fS
        (Finset.mem_product.mpr ⟨Finset.left_mem_Ico.mpr hn, hp⟩) : fS (n, p) ≤ _))
  · have hS : ¬ (Finset.Ico n N ×ˢ V).Nonempty :=
      fun ⟨q, hq⟩ ↦ hV ⟨q.2, (Finset.mem_product.mp hq).2⟩
    rw [dite_eq_right hS, dite_eq_right hV]

theorem discreteCtrlLip_congr {d m : ℕ} {mesh : Finset MeshSimplex[d]} {n N : ℕ}
    {u₁ u₂ : ℕ → Euc[d] → Euc[m]}
    (h : ∀ l, n ≤ l → l < N → ∀ P ∈ meshVertices mesh, u₁ l P = u₂ l P) :
    discreteCtrlLip mesh n N u₁ = discreteCtrlLip mesh n N u₂ := by
  rw [discreteCtrlLip_def, discreteCtrlLip_def]; dsimp only
  split_ifs with hS
  · refine congrArg (max 0) (Finset.sup'_congr hS rfl fun q hq ↦ ?_)
    obtain ⟨hl, hp⟩ := Finset.mem_product.mp hq; obtain ⟨hnl, hlN⟩ := Finset.mem_Ico.mp hl
    obtain ⟨hP₁, hP₂⟩ := Finset.mem_product.mp hp
    rw [h q.1 hnl hlN q.2.1 hP₁, h q.1 hnl hlN q.2.2 hP₂]
  · rfl

end DiscreteCtrlLip

/-! ### 2. Induced Discrete Feedback Control Sequence -/

section FeedbackControlSequence

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Discrete feedback control sequence `u_l = ∑_P μ_P(ŷ_l) uArr l P` induced by interpolating the
nodal array `uArr l` at the discrete trajectory point `ŷ_l`. -/
def discreteFeedbackCtrlSeq (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (t₀ T : ℝ) (N n : ℕ) (x : Euc[d]) (uArr : ℕ → Euc[d] → Euc[m]) (l : ℕ) : Euc[m] :=
  p1NodalInterp hmesh htri (uArr l) (discreteTraj f hmesh htri t₀ T N n x uArr l)

theorem discreteFeedbackCtrlSeq_def (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (t₀ T : ℝ) (N n : ℕ) (x : Euc[d]) (uArr : ℕ → Euc[d] → Euc[m]) (l : ℕ) :
    discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr l =
      p1NodalInterp hmesh htri (uArr l) (discreteTraj f hmesh htri t₀ T N n x uArr l) := by rfl

theorem discreteFeedbackCtrlSeq_mem {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {U : Set Euc[m]} {t₀ T : ℝ} {N n : ℕ} {x : Euc[d]} {uArr : ℕ → Euc[d] → Euc[m]}
    (ht : t₀ ≤ T) (hN : 0 < N) (hconvΩ : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) (hU_conv : Convex ℝ U)
    (hx : x ∈ closure Ω) (huArr : IsDiscreteCtrl mesh U n N uArr) :
    ∀ l, n ≤ l → l < N → discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr l ∈ U := by
  intro l hnl hlN; rw [discreteFeedbackCtrlSeq_def]
  exact p1NodalInterp_mem_convex hU_conv
    (fun P hP ↦ isDiscreteCtrl_iff.mp huArr l hnl hlN P hP)
    (discreteTraj_mem_closure hmesh htri ht hN hconvΩ hinw hx huArr l hnl hlN.le)

end FeedbackControlSequence

/-! ### 3. Simplex-Level Interpolation Bounds and Trajectory Stability (`\eqref{lay}`) -/

section TrajectoryAndStepBounds

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Trajectory stability constant `exp(σ L_{fx} (T - t₀)) (T - t₀) L_{fu}` in `\eqref{lay}`. -/
def feedbackTrajLipConst (σ t₀ T Lfx Lfu : ℝ) : ℝ :=
  Real.exp (σ * Lfx * (T - t₀)) * (T - t₀) * Lfu

theorem feedbackTrajLipConst_def (σ t₀ T Lfx Lfu : ℝ) : feedbackTrajLipConst σ t₀ T Lfx Lfu =
    Real.exp (σ * Lfx * (T - t₀)) * (T - t₀) * Lfu := by rfl

/-- Cost comparison constant appearing in Appendix Lemma 2 (`\eqref{prin_apen}`). -/
def interpFeedbackLipConst (σ t₀ T Lfx Lfu LLx LLu Lg : ℝ) : ℝ :=
  (T - t₀) * (σ * LLx * feedbackTrajLipConst σ t₀ T Lfx Lfu + LLu) +
    (σ * Lg) * feedbackTrajLipConst σ t₀ T Lfx Lfu

theorem interpFeedbackLipConst_def (σ t₀ T Lfx Lfu LLx LLu Lg : ℝ) :
    interpFeedbackLipConst σ t₀ T Lfx Lfu LLx LLu Lg =
      (T - t₀) * (σ * LLx * feedbackTrajLipConst σ t₀ T Lfx Lfu + LLu) +
        (σ * Lg) * feedbackTrajLipConst σ t₀ T Lfx Lfu := by rfl

private lemma norm_sub_p1NodalInterp_le_on_simplex
    {hmesh : IsConformingMesh Ω mesh σ Q} {htri : IsTriangulationSimplicialComplex Ω mesh}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Euc[d] → G} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ P ∈ meshVertices mesh, ∀ Q ∈ meshVertices mesh, ‖g P - g Q‖ ≤ L * ‖P - Q‖)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) {y : Euc[d]} (hy : y ∈ T.closedInterior)
    {P : Euc[d]} (hP : P ∈ Set.range T.points) :
    ‖g P - p1NodalInterp hmesh htri g y‖ ≤ L * simplexMeshDiam mesh := by
  obtain ⟨j, rfl⟩ := hP
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T y).mp hy
  have hsub : g (T.points j) - p1NodalInterp hmesh htri g y =
      ∑ i : Fin (d + 1), barycentricCoord T i y • (g (T.points j) - g (T.points i)) := by
    rw [p1NodalInterp_eq_sum_on_simplex g hT hy]
    conv_lhs => arg 1; rw [← one_smul ℝ (g (T.points j)), ← sum_barycentricCoord T y,
      Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]; simp_rw [← smul_sub]
  rw [hsub]
  calc ‖∑ i : Fin (d + 1), barycentricCoord T i y • (g (T.points j) - g (T.points i))‖
      ≤ ∑ i : Fin (d + 1), barycentricCoord T i y * ‖g (T.points j) - g (T.points i)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hnn i)])
    _ ≤ ∑ i : Fin (d + 1), barycentricCoord T i y * (L * simplexMeshDiam mesh) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hlip _
          (mem_meshVertices_of_point hT j) _ (mem_meshVertices_of_point hT i)).trans
          (mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.trans_le
            ((Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
              (T.point_mem_closedInterior j) (T.point_mem_closedInterior i)).trans
              (le_simplexMeshDiam hT))) hL)) (hnn i)
    _ = L * simplexMeshDiam mesh := by rw [← Finset.sum_mul, sum_barycentricCoord, one_mul]

private lemma ctrlLip_nonneg_of_nontrivial {G : Type*} [NormedAddCommGroup G]
    {F : Euc[d] → Euc[m] → ℝ → G} {U : Set Euc[m]} {t₀ T LF : ℝ} (ht : t₀ ≤ T)
    (hU : ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂)
    (hFlip : ∀ x : Euc[d], ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ Set.Icc t₀ T,
      ‖F x u₁ s - F x u₂ s‖ ≤ LF * ‖u₁ - u₂‖) : 0 ≤ LF := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hU
  exact nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hFlip 0 u₁ hu₁ u₂ hu₂ t₀ (left_mem_Icc.mpr ht)))
    (norm_sub_pos_iff.mpr hne)

private lemma norm_p1NodalInterp_ctrl_sub_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {F : Euc[d] → Euc[m] → ℝ → G}
    {hmesh : IsConformingMesh Ω mesh σ Q} {htri : IsTriangulationSimplicialComplex Ω mesh}
    {U : Set Euc[m]} {t₀ T LF : ℝ} {N n : ℕ} {x : Euc[d]} {uArr : ℕ → Euc[d] → Euc[m]}
    (ht : t₀ ≤ T) (hN : 0 < N) (hconvΩ : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) (hU_conv : Convex ℝ U) (hx : x ∈ closure Ω)
    (hLF0 : 0 ≤ LF) (hFlip : ∀ P : Euc[d], ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ Set.Icc t₀ T,
      ‖F P u₁ s - F P u₂ s‖ ≤ LF * ‖u₁ - u₂‖)
    (huArr : IsDiscreteCtrl mesh U n N uArr) {l : ℕ} (hnl : n ≤ l) (hlN : l < N) :
    ‖p1NodalInterp hmesh htri (fun P ↦ F P (uArr l P) (gridTime t₀ T N l))
        (discreteTraj f hmesh htri t₀ T N n x uArr l) -
      p1NodalInterp hmesh htri (fun P ↦ F P (discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x
        uArr l) (gridTime t₀ T N l)) (discreteTraj f hmesh htri t₀ T N n x uArr l)‖ ≤
      LF * discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh := by
  let y := discreteTraj f hmesh htri t₀ T N n x uArr l
  let uSeq := discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr l; let t := gridTime t₀ T N l
  obtain ⟨Ts, hTs, hyTs⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸
    discreteTraj_mem_closure hmesh htri ht hN hconvΩ hinw hx huArr l hnl hlN.le)
  have huSeq_mem : uSeq ∈ U :=
    discreteFeedbackCtrlSeq_mem hmesh htri ht hN hconvΩ hinw hU_conv hx huArr l hnl hlN
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg Ts y).mp hyTs
  rw [p1NodalInterp_eq_sum_on_simplex _ hTs hyTs, p1NodalInterp_eq_sum_on_simplex _ hTs hyTs,
    ← Finset.sum_sub_distrib]; simp_rw [← smul_sub]
  calc ‖∑ i : Fin (d + 1), barycentricCoord Ts i y •
        (F (Ts.points i) (uArr l (Ts.points i)) t - F (Ts.points i) uSeq t)‖
      ≤ ∑ i : Fin (d + 1), barycentricCoord Ts i y *
          ‖F (Ts.points i) (uArr l (Ts.points i)) t - F (Ts.points i) uSeq t‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hnn i)])
    _ ≤ ∑ i : Fin (d + 1), barycentricCoord Ts i y *
          (LF * discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
        have hF_i := hFlip (Ts.points i) (uArr l (Ts.points i))
          (isDiscreteCtrl_iff.mp huArr l hnl hlN _ (mem_meshVertices_of_point hTs i))
          uSeq huSeq_mem t (gridTime_mem_Icc ht hN hlN.le)
        have hu_i : ‖uArr l (Ts.points i) - uSeq‖ ≤
            discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh := by
          simpa only [uSeq, discreteFeedbackCtrlSeq_def, y] using
            norm_sub_p1NodalInterp_le_on_simplex (hmesh := hmesh) (htri := htri)
              (discreteCtrlLip_nonneg mesh n N uArr)
              (fun P hP Q hQ ↦ norm_sub_le_discreteCtrlLip_mul hnl hlN hP hQ) hTs hyTs ⟨i, rfl⟩
        exact hF_i.trans ((mul_le_mul_of_nonneg_left hu_i hLF0).trans_eq (by ring))
    _ = LF * discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh := by
        rw [← Finset.sum_mul, sum_barycentricCoord, one_mul]

private lemma subsingleton_U_eq_zero {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {U : Set Euc[m]} (hU_sub : U.Subsingleton) {t₀ T : ℝ} (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hU_conv : Convex ℝ U) {x : Euc[d]} (hx : x ∈ closure Ω) {uArr : ℕ → Euc[d] → Euc[m]}
    (huArr : IsDiscreteCtrl mesh U n N uArr) :
    discreteCtrlLip mesh n N uArr = 0 ∧
      ∀ l, n ≤ l → l < N → ∀ P ∈ meshVertices mesh,
        discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr l = uArr l P :=
  ⟨discreteCtrlLip_eq_zero_of fun l hnl hlN P hP Q hQ ↦
      hU_sub (isDiscreteCtrl_iff.mp huArr l hnl hlN P hP)
        (isDiscreteCtrl_iff.mp huArr l hnl hlN Q hQ),
   fun l hnl hlN P hP ↦ hU_sub
     (discreteFeedbackCtrlSeq_mem hmesh htri ht hN hconvΩ hinw hU_conv hx huArr l hnl hlN)
     (isDiscreteCtrl_iff.mp huArr l hnl hlN P hP)⟩

/-- Trajectory difference bound (`\eqref{lay}`) between the discrete trajectory under the induced
feedback sequence `uSeq` and the original nodal control array `uArr`. -/
theorem norm_discreteTraj_feedback_sub_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {U : Set Euc[m]} {t₀ T Lfx Lfu : ℝ} {N n : ℕ} {x : Euc[d]} (ht : t₀ ≤ T) (hN : 0 < N)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hU_conv : Convex ℝ U) (hx : x ∈ closure Ω) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu) {uArr : ℕ → Euc[d] → Euc[m]}
    (huArr : IsDiscreteCtrl mesh U n N uArr) :
    ∀ j, n ≤ j → j ≤ N →
      ‖discreteTraj f hmesh htri t₀ T N n x
          (fun l _ ↦ discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr l) j -
        discreteTraj f hmesh htri t₀ T N n x uArr j‖ ≤
        feedbackTrajLipConst σ t₀ T Lfx Lfu *
          discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh := by
  intro j hnj hjN
  by_cases hsub : U.Subsingleton
  · obtain ⟨hL0, hcongr⟩ :=
      subsingleton_U_eq_zero hmesh htri hsub ht hN hconvΩ hinw hU_conv hx huArr
    rw [discreteTraj_congr (f := f) (hmesh := hmesh) (htri := htri) hcongr j hjN,
      sub_self, norm_zero, hL0, mul_zero, zero_mul]
  · have hU_nt : ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂ := by
      rw [Set.Subsingleton] at hsub; push Not at hsub; exact hsub
    have ⟨u₁, hu₁, _⟩ := hU_nt
    have hLfx0 : 0 ≤ Lfx := hf_lip_x.nonneg ⟨u₁, hu₁⟩ ht
    have hLfu0 : 0 ≤ Lfu := ctrlLip_nonneg_of_nontrivial ht hU_nt (isDynCtrlLip_iff.mp hf_lip_u)
    have hσ0 : 0 ≤ σ := by linarith [hmesh.two_le_σ]
    have hh0 : 0 ≤ hstep t₀ T N := by
      rw [hstep_def]; exact div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)
    let uSeq := discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr
    let uFb : ℕ → Euc[d] → Euc[m] := fun l _ ↦ uSeq l
    let zT := discreteTraj f hmesh htri t₀ T N n x uFb
    let yT := discreteTraj f hmesh htri t₀ T N n x uArr
    have huFb_ctrl : IsDiscreteCtrl mesh U n N uFb := isDiscreteCtrl_iff.mpr fun l hnl hlN _ _ ↦
      discreteFeedbackCtrlSeq_mem hmesh htri ht hN hconvΩ hinw hU_conv hx huArr l hnl hlN
    let D := discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh
    let E : ℕ → ℝ := fun k ↦ ‖zT (n + k) - yT (n + k)‖
    let a : ℝ := hstep t₀ T N * (σ * Lfx); let b : ℝ := hstep t₀ T N * (Lfu * D)
    have hD0 : 0 ≤ D := mul_nonneg (discreteCtrlLip_nonneg mesh n N uArr)
      (simplexMeshDiam_nonneg mesh)
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hstep_E : ∀ k < N - n, E (k + 1) ≤ (1 + a) * E k + b := by
      intro k hk
      have hnl : n ≤ n + k := Nat.le_add_right n k
      have hlN : n + k < N := by omega
      let l := n + k; let t := gridTime t₀ T N l
      have hlip_zy : ‖interpDyn f hmesh htri (uFb l) t (zT l) -
            interpDyn f hmesh htri (uFb l) t (yT l)‖ ≤ (σ * Lfx) * ‖zT l - yT l‖ := by
        rw [interpDyn_def, interpDyn_def]
        exact norm_p1NodalInterp_sub_le hconvΩ hLfx0
          (fun P _ Q _ ↦ (isDynStateLip_iff.mp hf_lip_x) P Q (uSeq l)
            (discreteFeedbackCtrlSeq_mem hmesh htri ht hN hconvΩ hinw hU_conv hx huArr l hnl hlN)
            t (gridTime_mem_Icc ht hN hlN.le))
          (discreteTraj_mem_closure hmesh htri ht hN hconvΩ hinw hx huFb_ctrl l hnl hlN.le)
          (discreteTraj_mem_closure hmesh htri ht hN hconvΩ hinw hx huArr l hnl hlN.le)
      have hlip_ul : ‖interpDyn f hmesh htri (uFb l) t (yT l) -
            interpDyn f hmesh htri (uArr l) t (yT l)‖ ≤ Lfu * D := by
        rw [norm_sub_rev, interpDyn_def, interpDyn_def]
        exact (norm_p1NodalInterp_ctrl_sub_le ht hN hconvΩ hinw hU_conv hx hLfu0
          (isDynCtrlLip_iff.mp hf_lip_u) huArr hnl hlN).trans_eq (mul_assoc _ _ _)
      have hdiff_eq : zT (l + 1) - yT (l + 1) = (zT l - yT l) + hstep t₀ T N •
          ((interpDyn f hmesh htri (uFb l) t (zT l) - interpDyn f hmesh htri (uFb l) t (yT l)) +
            (interpDyn f hmesh htri (uFb l) t (yT l) -
              interpDyn f hmesh htri (uArr l) t (yT l))) := by
        dsimp only [zT, yT]
        rw [discreteTraj_succ _ _ _ _ _ _ hnl, discreteTraj_succ _ _ _ _ _ _ hnl]; module
      rw [show E (k + 1) = ‖zT (l + 1) - yT (l + 1)‖ by simp only [E, l, Nat.add_assoc], hdiff_eq]
      calc ‖(zT l - yT l) + hstep t₀ T N • _‖
          ≤ ‖zT l - yT l‖ + hstep t₀ T N *
              (‖interpDyn f hmesh htri (uFb l) t (zT l) -
                  interpDyn f hmesh htri (uFb l) t (yT l)‖ +
                ‖interpDyn f hmesh htri (uFb l) t (yT l) -
                  interpDyn f hmesh htri (uArr l) t (yT l)‖) := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, Real.norm_of_nonneg hh0]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hh0
        _ ≤ E k + hstep t₀ T N * ((σ * Lfx) * E k + Lfu * D) := by dsimp only [E, l]; gcongr
        _ = (1 + a) * E k + b := by dsimp only [a, b]; ring
    have hgron := discrete_gronwall_step_affine_exp (norm_nonneg _ : 0 ≤ E 0) ha0 hb0 hstep_E
      (j - n) (by omega)
    have hm_mul_h : ((j - n : ℕ) : ℝ) * hstep t₀ T N ≤ T - t₀ := by
      have hm_le_N : ((j - n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j - n ≤ N)
      have hN_mul_h : (N : ℝ) * hstep t₀ T N = T - t₀ := by
        rw [hstep_def]; exact mul_div_cancel₀ (T - t₀) (Nat.cast_ne_zero.mpr hN.ne')
      exact (mul_le_mul_of_nonneg_right hm_le_N hh0).trans_eq hN_mul_h
    have hexp_le : Real.exp (((j - n : ℕ) : ℝ) * a) ≤ Real.exp (σ * Lfx * (T - t₀)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show ((j - n : ℕ) : ℝ) * a = (((j - n : ℕ) : ℝ) * hstep t₀ T N) * (σ * Lfx) by
        dsimp only [a]; ring]
      exact (mul_le_mul_of_nonneg_right hm_mul_h (mul_nonneg hσ0 hLfx0)).trans_eq (by ring)
    have hb_le : ((j - n : ℕ) : ℝ) * b ≤ (T - t₀) * (Lfu * D) := by
      rw [show ((j - n : ℕ) : ℝ) * b = (((j - n : ℕ) : ℝ) * hstep t₀ T N) * (Lfu * D) by
        dsimp only [b]; ring]
      exact mul_le_mul_of_nonneg_right hm_mul_h (mul_nonneg hLfu0 hD0)
    rw [show E (j - n) = ‖zT j - yT j‖ by simp only [E, Nat.add_sub_cancel' hnj],
      show E 0 = 0 by simp [E, zT, yT], zero_add] at hgron
    refine hgron.trans ((mul_le_mul hexp_le hb_le (mul_nonneg (Nat.cast_nonneg _) hb0)
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [feedbackTrajLipConst_def]; dsimp only [D]; ring

end TrajectoryAndStepBounds

/-! ### 4. Appendix Lemma 2 (`\eqref{prin_apen}`) for `discreteCost` and `discreteCostPaper` -/

section AppendixLemma2

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

private lemma abs_weighted_discreteCost_feedback_sub_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T lam : ℝ} {N n : ℕ} {x : Euc[d]} {Lfx Lfu LLx LLu Lg : ℝ}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hx : x ∈ closure Ω)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_u : IsCostCtrlLip L U t₀ T LLu)
    (hg_lip : IsFinalCostLip g Lg) {uArr : ℕ → Euc[d] → Euc[m]}
    (huArr : IsDiscreteCtrl mesh U n N uArr) {w : ℝ} (hw : |w| ≤ 1) :
    let uFb : ℕ → Euc[d] → Euc[m] :=
      fun l _ ↦ discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr l
    |(hstep t₀ T N * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uFb j) (gridTime t₀ T N j)
            (discreteTraj f hmesh htri t₀ T N n x uFb j) +
        w * interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uFb N)) -
      (hstep t₀ T N * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
            (discreteTraj f hmesh htri t₀ T N n x uArr j) +
        w * interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uArr N))| ≤
      interpFeedbackLipConst σ t₀ T Lfx Lfu LLx LLu Lg *
        discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh := by
  intro uFb
  let uSeq := discreteFeedbackCtrlSeq f hmesh htri t₀ T N n x uArr
  let zT := discreteTraj f hmesh htri t₀ T N n x uFb
  let yT := discreteTraj f hmesh htri t₀ T N n x uArr
  let c := interpCost L hmesh htri; let t := gridTime t₀ T N; let δ := deltaH t₀ T N lam
  let S₁ := hstep t₀ T N * ∑ j ∈ Finset.Ico n N, δ ^ (j - n) * c (uFb j) (t j) (zT j)
  let S₂ := hstep t₀ T N * ∑ j ∈ Finset.Ico n N, δ ^ (j - n) * c (uArr j) (t j) (yT j)
  change |(S₁ + w * interpFinal g hmesh htri (zT N)) -
    (S₂ + w * interpFinal g hmesh htri (yT N))| ≤ _
  by_cases hsub : U.Subsingleton
  · obtain ⟨hL0, hcongr⟩ :=
      subsingleton_U_eq_zero hmesh htri hsub ht.le hN hconvΩ hinw hU_conv hx huArr
    have htraj : ∀ j ≤ N, zT j = yT j :=
      discreteTraj_congr (f := f) (hmesh := hmesh) (htri := htri) hcongr
    have hS_eq : S₁ = S₂ := congrArg (hstep t₀ T N * ·) (Finset.sum_congr rfl fun j hj ↦ by
      obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp hj
      rw [show zT j = yT j from htraj j hjN.le]; congr 1
      dsimp only [c]; rw [interpCost_def, interpCost_def]
      exact p1NodalInterp_congr (fun P hP ↦ by dsimp only [uFb]; rw [hcongr j hnj hjN P hP]) _)
    rw [show zT N = yT N from htraj N le_rfl, hS_eq, sub_self, abs_zero, hL0, mul_zero, zero_mul]
  · have hU_nt : ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂ := by
      rw [Set.Subsingleton] at hsub; push Not at hsub; exact hsub
    have hLfx0 : 0 ≤ Lfx := hf_lip_x.nonneg hU_ne ht.le
    have hLfu0 : 0 ≤ Lfu := ctrlLip_nonneg_of_nontrivial ht.le hU_nt (isDynCtrlLip_iff.mp hf_lip_u)
    have hLLx0 : 0 ≤ LLx := hc_lip_x.nonneg hU_ne ht.le
    have hLLu0 : 0 ≤ LLu := ctrlLip_nonneg_of_nontrivial (G := ℝ) (F := L) ht.le hU_nt
      fun x u₁ hu₁ u₂ hu₂ s hs ↦ by
        simpa only [Real.norm_eq_abs] using (isCostCtrlLip_iff.mp hc_lip_u) x u₁ hu₁ u₂ hu₂ s hs
    have hLg0 : 0 ≤ Lg := hg_lip.nonneg; have hσ0 : 0 ≤ σ := by linarith [hmesh.two_le_σ]
    have hh0 : 0 ≤ hstep t₀ T N := (hstep_pos ht hN).le
    have hδpow : ∀ k : ℕ, |δ ^ k| ≤ 1 := fun k ↦ (abs_of_nonneg (pow_nonneg hδ0 k)).symm ▸
      pow_le_one₀ hδ0 (by rw [deltaH_def]; linarith [mul_nonneg hlam0 hh0])
    let D := discreteCtrlLip mesh n N uArr * simplexMeshDiam mesh
    let K := feedbackTrajLipConst σ t₀ T Lfx Lfu
    have hD0 : 0 ≤ D := mul_nonneg (discreteCtrlLip_nonneg _ _ _ _) (simplexMeshDiam_nonneg _)
    have hK0 : 0 ≤ K := by
      dsimp only [K]; rw [feedbackTrajLipConst_def]; have := sub_nonneg.mpr ht.le; positivity
    have huSeq_mem := discreteFeedbackCtrlSeq_mem hmesh htri ht.le hN hconvΩ hinw hU_conv hx huArr
    have huFb_ctrl : IsDiscreteCtrl mesh U n N uFb := isDiscreteCtrl_iff.mpr fun l hnl hlN _ _ ↦
      huSeq_mem l hnl hlN
    have hfb_mem := discreteTraj_mem_closure hmesh htri ht.le hN hconvΩ hinw hx huFb_ctrl
    have hy_mem := discreteTraj_mem_closure hmesh htri ht.le hN hconvΩ hinw hx huArr
    have htraj_est := norm_discreteTraj_feedback_sub_le hmesh htri ht.le hN hconvΩ hinw hU_conv hx
      hf_lip_x hf_lip_u huArr
    have hrun_step : ∀ j ∈ Finset.Ico n N, |δ ^ (j - n) *
        (c (uFb j) (t j) (zT j) - c (uArr j) (t j) (yT j))| ≤ (σ * LLx * K + LLu) * D := by
      intro j hj; obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp hj
      have hL_zy : |c (uFb j) (t j) (zT j) - c (uFb j) (t j) (yT j)| ≤ (σ * LLx) * (K * D) := by
        dsimp only [c]; rw [interpCost_def, interpCost_def, ← Real.norm_eq_abs]
        refine (norm_p1NodalInterp_sub_le (hmesh := hmesh) (htri := htri)
          (g := fun P ↦ L P (uSeq j) (t j)) hconvΩ hLLx0 (fun P _ Q _ ↦ by
            simpa only [Real.norm_eq_abs] using (isCostStateLip_iff.mp hc_lip_x) P Q (uSeq j)
              (huSeq_mem j hnj hjN) _ (gridTime_mem_Icc ht.le hN hjN.le))
          (hfb_mem j hnj hjN.le) (hy_mem j hnj hjN.le)).trans (mul_le_mul_of_nonneg_left
          ((htraj_est j hnj hjN.le).trans_eq (mul_assoc _ _ _)) (mul_nonneg hσ0 hLLx0))
      have hL_u : |c (uFb j) (t j) (yT j) - c (uArr j) (t j) (yT j)| ≤ LLu * D := by
        dsimp only [c]; rw [abs_sub_comm, interpCost_def, interpCost_def, ← Real.norm_eq_abs]
        exact (norm_p1NodalInterp_ctrl_sub_le (hmesh := hmesh) (htri := htri) (G := ℝ) (F := L)
          ht.le hN hconvΩ hinw hU_conv hx hLLu0 (fun P u₁ hu₁ u₂ hu₂ s hs ↦ by
            simpa only [Real.norm_eq_abs] using
              (isCostCtrlLip_iff.mp hc_lip_u) P u₁ hu₁ u₂ hu₂ s hs)
          huArr hnj hjN).trans_eq (mul_assoc _ _ _)
      have hL_tot : |c (uFb j) (t j) (zT j) - c (uArr j) (t j) (yT j)| ≤
          (σ * LLx * K + LLu) * D :=
        (abs_sub_le _ (c (uFb j) (t j) (yT j)) _).trans (by linarith)
      rw [abs_mul]
      exact (mul_le_mul (hδpow (j - n)) hL_tot (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hrun_sum : |S₁ - S₂| ≤ (T - t₀) * (σ * LLx * K + LLu) * D := by
      have hdiff_eq : S₁ - S₂ = hstep t₀ T N * ∑ j ∈ Finset.Ico n N, δ ^ (j - n) *
          (c (uFb j) (t j) (zT j) - c (uArr j) (t j) (yT j)) := by
        dsimp only [S₁, S₂]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg (hstep t₀ T N * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
      have hcard : ((Finset.Ico n N).card : ℝ) ≤ (N : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le N n
      have hN_mul_h : hstep t₀ T N * (N : ℝ) = T - t₀ := by
        rw [hstep_def]; exact div_mul_cancel₀ (T - t₀) (Nat.cast_ne_zero.mpr hN.ne')
      have hC0 : 0 ≤ (σ * LLx * K + LLu) * D := by positivity
      have hsum_abs : |∑ j ∈ Finset.Ico n N, δ ^ (j - n) * (c (uFb j) (t j) (zT j) -
            c (uArr j) (t j) (yT j))| ≤ (N : ℝ) * ((σ * LLx * K + LLu) * D) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrun_step).trans (by
          simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hC0))
      rw [hdiff_eq, abs_mul, abs_of_nonneg hh0]
      exact (mul_le_mul_of_nonneg_left hsum_abs hh0).trans_eq (by rw [← mul_assoc, hN_mul_h]; ring)
    have hterm : |w * interpFinal g hmesh htri (zT N) - w * interpFinal g hmesh htri (yT N)| ≤
        (σ * Lg) * K * D := by
      have hg_diff : |interpFinal g hmesh htri (zT N) - interpFinal g hmesh htri (yT N)| ≤
          (σ * Lg) * (K * D) := by
        rw [interpFinal_def, interpFinal_def, ← Real.norm_eq_abs]
        refine (norm_p1NodalInterp_sub_le (hmesh := hmesh) (htri := htri) (g := g) hconvΩ hLg0
          (fun P _ Q _ ↦ by
            simpa only [Real.norm_eq_abs] using (isFinalCostLip_iff.mp hg_lip) P Q)
          (hfb_mem N hn.le le_rfl) (hy_mem N hn.le le_rfl)).trans
          (mul_le_mul_of_nonneg_left ((htraj_est N hn.le le_rfl).trans_eq (mul_assoc _ _ _))
            (mul_nonneg hσ0 hLg0))
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul hw hg_diff (abs_nonneg _) zero_le_one).trans_eq (by ring)
    rw [show (S₁ + w * interpFinal g hmesh htri (zT N)) -
        (S₂ + w * interpFinal g hmesh htri (yT N)) =
      (S₁ - S₂) + (w * interpFinal g hmesh htri (zT N) - w * interpFinal g hmesh htri (yT N)) by
        ring]
    exact (abs_add_le _ _).trans ((add_le_add hrun_sum hterm).trans_eq (by
      rw [interpFeedbackLipConst_def]; dsimp only [K, D]; ring))

/-- Appendix Lemma 2 (`\eqref{prin_apen}`) for the geometrically consistent discrete cost
`discreteCost` (`\delta_h^{N-n}` terminal weight). -/
theorem abs_discreteCost_feedback_sub_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]} {t₀ T lam : ℝ} {N n : ℕ}
    {x : Euc[d]} {Lfx Lfu LLx LLu Lg : ℝ} (ht : t₀ < T) (hN : 0 < N) (hn : n < N)
    (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (hconvΩ : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hx : x ∈ closure Ω) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_u : IsCostCtrlLip L U t₀ T LLu) (hg_lip : IsFinalCostLip g Lg)
    {uArr : ℕ → Euc[d] → Euc[m]} (huArr : IsDiscreteCtrl mesh U n N uArr) :
    |discreteCost f L g hmesh htri t₀ T lam N n x (fun l _ ↦ discreteFeedbackCtrlSeq f hmesh htri
          t₀ T N n x uArr l) - discreteCost f L g hmesh htri t₀ T lam N n x uArr| ≤
      interpFeedbackLipConst σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr *
        simplexMeshDiam mesh := by
  have hw : |(deltaH t₀ T N lam) ^ (N - n)| ≤ 1 := (abs_of_nonneg (pow_nonneg hδ0 _)).symm ▸
    pow_le_one₀ hδ0 (by rw [deltaH_def]; linarith [mul_nonneg hlam0 (hstep_pos ht hN).le])
  rw [discreteCost_def, discreteCost_def]
  exact abs_weighted_discreteCost_feedback_sub_le ht hN hn hlam0 hδ0 hmesh htri hconvΩ hinw
    hU_ne hU_conv hx hf_lip_x hf_lip_u hc_lip_x hc_lip_u hg_lip huArr hw

/-- Appendix Lemma 2 (`\eqref{prin_apen}`) for the literal paper discrete cost
`discreteCostPaper` (`e^{-\lambda(T - t_n)}` terminal weight). -/
theorem abs_discreteCostPaper_feedback_sub_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]} {t₀ T lam : ℝ} {N n : ℕ}
    {x : Euc[d]} {Lfx Lfu LLx LLu Lg : ℝ} (ht : t₀ < T) (hN : 0 < N) (hn : n < N)
    (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (hconvΩ : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N)) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hx : x ∈ closure Ω) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_u : IsDynCtrlLip f U t₀ T Lfu) (hc_lip_x : IsCostStateLip L U t₀ T LLx)
    (hc_lip_u : IsCostCtrlLip L U t₀ T LLu) (hg_lip : IsFinalCostLip g Lg)
    {uArr : ℕ → Euc[d] → Euc[m]} (huArr : IsDiscreteCtrl mesh U n N uArr) :
    |discreteCostPaper f L g hmesh htri t₀ T lam N n x (fun l _ ↦ discreteFeedbackCtrlSeq f hmesh
          htri t₀ T N n x uArr l) - discreteCostPaper f L g hmesh htri t₀ T lam N n x uArr| ≤
      interpFeedbackLipConst σ t₀ T Lfx Lfu LLx LLu Lg * discreteCtrlLip mesh n N uArr *
        simplexMeshDiam mesh := by
  have hw : |Real.exp (-lam * (T - gridTime t₀ T N n))| ≤ 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith [sub_nonneg.mpr (gridTime_mem_Icc ht.le hN hn.le).2]
  rw [discreteCostPaper_def, discreteCostPaper_def]
  exact abs_weighted_discreteCost_feedback_sub_le ht hN hn hlam0 hδ0 hmesh htri hconvΩ hinw
    hU_ne hU_conv hx hf_lip_x hf_lip_u hc_lip_x hc_lip_u hg_lip huArr hw

end AppendixLemma2

end Papers.arxiv_2602_16574

end
