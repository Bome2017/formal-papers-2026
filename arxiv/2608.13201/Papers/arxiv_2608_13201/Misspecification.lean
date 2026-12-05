module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.FisherHessian
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Misspecified Cross-Entropy Projection Bounds, Attainment, and ULLN (Section 8)

OT model manifold, projection and KL residuals, Gibbs nonnegativity and definitional residual
bounds (`obs:T5(2)`), compactness and attainment of projection minimizers, and uniform law of
large numbers in probability (`obs:T5(1)`) for `arXiv:2608.13201v1` under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2608_13201

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {L F K : ℕ} {a b : Fin K → ℝ} {ε : ℝ} {Φ : Fin F → Mat K}

private theorem pair_left_pos (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).1 i

private theorem pair_left_le_one (hab : IsPositiveMarginalPair a b) (i : Fin K) : a i ≤ 1 := by
  rw [← (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).2]
  exact Finset.single_le_sum (fun j _ ↦ (pair_left_pos hab j).le) (Finset.mem_univ i)

private theorem pair_left_vecMin_pos (hab : IsPositiveMarginalPair a b) : 0 < vecMin a := by
  have := hab.neZero_K
  simp [vecMin_def, Finset.univ_nonempty, Finset.lt_inf'_iff, pair_left_pos hab]

private theorem paramCondOp_pos (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) (i j : Fin K) :
    0 < paramCondOp Φ a b θ ε i j := by
  rw [paramCondOp_apply]
  exact div_pos (sinkhornPlan_pos (paramCost Φ θ) hab hε i j) (pair_left_pos hab i)

private theorem paramCondOp_le_one (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (θ : ParamSpace F) (i j : Fin K) :
    paramCondOp Φ a b θ ε i j ≤ 1 := by
  rw [paramCondOp_apply]
  exact div_le_one_of_le₀
    (entry_le_left (sinkhornPlan_mem_transportPolytope (paramCost Φ θ) hab ε) i j)
    (pair_left_pos hab i).le

/-! ### 4. Misspecification Analysis: Projection Bounds, ULLN, Consistency,
  and Stability (Observation 8.1) -/

section ObservationT5

/-- Entrywise strictly positive row-stochastic transition matrix on `Fin K`. -/
def IsPositiveTransitionMatrix (Q : Mat K) : Prop :=
  (∀ i j, 0 < Q i j) ∧ ∀ i, ∑ j, Q i j = 1

@[simp, grind =] theorem isPositiveTransitionMatrix_iff (Q : Mat K) :
    IsPositiveTransitionMatrix Q ↔ (∀ i j, 0 < Q i j) ∧ ∀ i, ∑ j, Q i j = 1 := by rfl

/-- Entropic OT conditional transition model manifold `ℳ_OT = {Q_θ(a, b) : θ ∈ Θ}`. -/
def otModelSet (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) : Set (Mat K) :=
  {Q | ∃ θ ∈ Θ, Q = paramCondOp Φ a b θ ε}

theorem otModelSet_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) :
    otModelSet Φ a b ε Θ = {Q | ∃ θ ∈ Θ, Q = paramCondOp Φ a b θ ε} := by rfl

@[simp, grind =] theorem mem_otModelSet_iff (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) (Q : Mat K) :
    Q ∈ otModelSet Φ a b ε Θ ↔ ∃ θ ∈ Θ, Q = paramCondOp Φ a b θ ε := by rfl

theorem otModelSet_eq_image (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) :
    otModelSet Φ a b ε Θ = (fun θ ↦ paramCondOp Φ a b θ ε) '' Θ := by
  ext Q; simp [eq_comm]

/-- Misspecified cross-entropy projection residual `Res(Q*) = inf_{Q' ∈ ℳ_OT} CE(Q* ‖ Q')`. -/
noncomputable def projResidual (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) (QStar : Mat K) : ℝ :=
  sInf ((fun Q' ↦ crossEntropy QStar Q') '' otModelSet Φ a b ε Θ)

theorem projResidual_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) (QStar : Mat K) :
    projResidual Φ a b ε Θ QStar =
      sInf ((fun Q' ↦ crossEntropy QStar Q') '' otModelSet Φ a b ε Θ) := by rfl

/-- Row-summed Kullback–Leibler divergence `∑_{i,j} Qhat_{ij} log(Qhat_{ij} / Q_{ij})`. -/
noncomputable def klDivRowSum (Qhat Q : Mat K) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, Qhat i j * Real.log (Qhat i j / Q i j)

theorem klDivRowSum_def (Qhat Q : Mat K) :
    klDivRowSum Qhat Q = ∑ i : Fin K, ∑ j : Fin K, Qhat i j * Real.log (Qhat i j / Q i j) := by
  rfl

@[simp, grind =] theorem klDivRowSum_apply (Qhat Q : Mat K) :
    klDivRowSum Qhat Q = ∑ i : Fin K, ∑ j : Fin K, Qhat i j * Real.log (Qhat i j / Q i j) := by
  rfl

/-- Minimum row-summed KL divergence projection residual onto `otModelSet`. -/
noncomputable def minKLResidual (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) (QStar : Mat K) : ℝ :=
  sInf ((fun Q' ↦ klDivRowSum QStar Q') '' otModelSet Φ a b ε Θ)

theorem minKLResidual_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F)) (QStar : Mat K) :
    minKLResidual Φ a b ε Θ QStar =
      sInf ((fun Q' ↦ klDivRowSum QStar Q') '' otModelSet Φ a b ε Θ) := by rfl

private theorem klDivRowSum_eq_relEntropy {QStar Q' : Mat K}
    (hQs : ∀ i j, 0 < QStar i j) (hQ' : ∀ i j, 0 < Q' i j) :
    klDivRowSum QStar Q' = relEntropy QStar Q' := by
  simp only [klDivRowSum_def, relEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_div (hQs i j).ne' (hQ' i j).ne', mul_sub]

private theorem crossEntropy_sub_entropy_eq_relEntropy (QStar Q' : Mat K) :
    crossEntropy QStar Q' - (-∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (QStar i j)) =
      relEntropy QStar Q' := by
  simp only [crossEntropy_def, relEntropy_def, Finset.sum_sub_distrib]; ring

private theorem relEntropy_nonneg_of_posTransition {QStar Q' : Mat K}
    (hQs : IsPositiveTransitionMatrix QStar) (hQ' : IsPositiveTransitionMatrix Q') :
    0 ≤ relEntropy QStar Q' := by
  have hmass : ∑ i : Fin K, ∑ j : Fin K, QStar i j = ∑ i : Fin K, ∑ j : Fin K, Q' i j := by
    simp_rw [hQs.2, hQ'.2]
  exact relEntropy_nonneg (fun i j ↦ (hQs.1 i j).le) hQ'.1 hmass

private theorem paramCondOp_isPositiveTransition (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    IsPositiveTransitionMatrix (paramCondOp Φ a b θ ε) := by
  refine ⟨paramCondOp_pos Φ hab hε θ, fun i ↦ ?_⟩
  simp_rw [paramCondOp_def]
  exact condOp_rowSum_eq_one (pair_left_pos hab)
    (sinkhornPlan_hasMarginals (paramCost Φ θ) hab ε) i

/-- Nonnegativity of equal-row-weight cross-entropy `CE(Qhat ‖ Q) ≥ 0` for row-stochastic
`Qhat` and positive transition `Q`. -/
theorem crossEntropy_nonneg_of_transition {Qhat Q : Mat K}
    (hQhat_nn : ∀ i j, 0 ≤ Qhat i j) (hQ : IsPositiveTransitionMatrix Q) :
    0 ≤ crossEntropy Qhat Q := by
  rw [crossEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have hQ_le : Q i j ≤ 1 := by
    rw [← hQ.2 i]
    exact Finset.single_le_sum (fun j' _ ↦ (hQ.1 i j').le) (Finset.mem_univ j)
  exact mul_nonpos_of_nonneg_of_nonpos (hQhat_nn i j) (Real.log_nonpos (hQ.1 i j).le hQ_le)

/-- **Observation 8.1(2) Gibbs nonnegativity (`obs:T5(2)`)**:
for positive transition `QStar` and `Q' ∈ otModelSet`, `0 ≤ CE(Q* ‖ Q') - H(Q*)`,
`0 ≤ klDivRowSum QStar Q'`, and `0 ≤ CE(Q* ‖ Q')`. -/
theorem obs_T5_gibbs_nonneg (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (Θ : Set (ParamSpace F)) {QStar Q' : Mat K}
    (hQs : IsPositiveTransitionMatrix QStar) (hQ' : Q' ∈ otModelSet Φ a b ε Θ) :
    0 ≤ crossEntropy QStar Q' - (-∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (QStar i j)) ∧
      0 ≤ klDivRowSum QStar Q' ∧
      0 ≤ crossEntropy QStar Q' := by
  obtain ⟨θ, _, rfl⟩ := (mem_otModelSet_iff Φ a b ε Θ Q').mp hQ'
  have hQpos := paramCondOp_isPositiveTransition Φ hab hε θ
  have hrel := relEntropy_nonneg_of_posTransition hQs hQpos
  exact ⟨(crossEntropy_sub_entropy_eq_relEntropy QStar _).symm ▸ hrel,
    (klDivRowSum_eq_relEntropy hQs.1 hQpos.1).symm ▸ hrel,
    crossEntropy_nonneg_of_transition (fun i j ↦ (hQs.1 i j).le) hQpos⟩

/-- **Observation 8.1(2) Definitional residual bound
(`obs:T5(2)`, `sections/t5_misspecification.tex:26–33`)**:
`Res(Q*)` is nonnegative (and bounded below by the Shannon entropy of `QStar`), and for any
feasible model `Q_rand ∈ otModelSet`, `Res(Q*) ≤ CE(Q* ‖ Q_rand)` and
`minKLResidual ≤ klDivRowSum QStar Q_rand`. -/
theorem obs_T5_residual_bounds (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) {Θ : Set (ParamSpace F)} (hΘ : Θ.Nonempty) {QStar : Mat K}
    (hQs : IsPositiveTransitionMatrix QStar) :
    0 ≤ projResidual Φ a b ε Θ QStar -
        (-∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (QStar i j)) ∧
      0 ≤ projResidual Φ a b ε Θ QStar ∧
      0 ≤ minKLResidual Φ a b ε Θ QStar ∧
      (∀ Q_rand ∈ otModelSet Φ a b ε Θ,
        projResidual Φ a b ε Θ QStar ≤ crossEntropy QStar Q_rand ∧
          minKLResidual Φ a b ε Θ QStar ≤ klDivRowSum QStar Q_rand) := by
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  let Q₀ := paramCondOp Φ a b θ₀ ε
  have hQ₀ : Q₀ ∈ otModelSet Φ a b ε Θ := ⟨θ₀, hθ₀, rfl⟩
  have hne_ce : ((fun Q' ↦ crossEntropy QStar Q') '' otModelSet Φ a b ε Θ).Nonempty :=
    ⟨_, mem_image_of_mem _ hQ₀⟩
  have hne_kl : ((fun Q' ↦ klDivRowSum QStar Q') '' otModelSet Φ a b ε Θ).Nonempty :=
    ⟨_, mem_image_of_mem _ hQ₀⟩
  have hbdd_ce0 : BddBelow ((fun Q' ↦ crossEntropy QStar Q') '' otModelSet Φ a b ε Θ) :=
    ⟨0, by rintro _ ⟨Q', hQ', rfl⟩; exact (obs_T5_gibbs_nonneg Φ hab hε Θ hQs hQ').2.2⟩
  have hbdd_kl : BddBelow ((fun Q' ↦ klDivRowSum QStar Q') '' otModelSet Φ a b ε Θ) :=
    ⟨0, by rintro _ ⟨Q', hQ', rfl⟩; exact (obs_T5_gibbs_nonneg Φ hab hε Θ hQs hQ').2.1⟩
  refine ⟨?_, le_csInf hne_ce fun _ ⟨Q', hQ', hEq⟩ ↦
      hEq ▸ (obs_T5_gibbs_nonneg Φ hab hε Θ hQs hQ').2.2,
    le_csInf hne_kl fun _ ⟨Q', hQ', hEq⟩ ↦
      hEq ▸ (obs_T5_gibbs_nonneg Φ hab hε Θ hQs hQ').2.1,
    fun Q_rand hQ_rand ↦ ⟨csInf_le hbdd_ce0 (mem_image_of_mem _ hQ_rand),
      csInf_le hbdd_kl (mem_image_of_mem _ hQ_rand)⟩⟩
  have hle : -∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (QStar i j) ≤
      projResidual Φ a b ε Θ QStar :=
    le_csInf hne_ce fun _ ⟨Q', hQ', hEq⟩ ↦ by
      linarith [(obs_T5_gibbs_nonneg Φ hab hε Θ hQs hQ').1]
  linarith

private theorem continuous_paramCondOp_l2 (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Continuous (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε) := by
  have hpi : Continuous (fun θ : ParamSpace F ↦ fun p : Fin K × Fin K ↦
      paramCondOp Φ a b θ ε p.1 p.2) :=
    continuous_pi fun p ↦ (contDiff_paramCondOp_entry Φ hab hε p.1 p.2).continuous
  have hvec : Continuous (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) := by
    have heq : (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) =
        ⇑(EuclideanSpace.equiv (Fin K × Fin K) ℝ).symm ∘
          fun θ : ParamSpace F ↦ fun p : Fin K × Fin K ↦ paramCondOp Φ a b θ ε p.1 p.2 := by
      ext θ p
      rw [vecEquiv_apply]
      simp [EuclideanSpace.equiv]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin K × Fin K) ℝ).symm.continuous.comp hpi
  have hsymm : Continuous (fun v : VecMat K ↦ (vecEquiv K).symm v) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [vecEquiv_symm_apply]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (i, j) : VecMat K →L[ℝ] ℝ).continuous
  have hcomp_eq : (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε) =
      (fun v : VecMat K ↦ (vecEquiv K).symm v) ∘
        (fun θ : ParamSpace F ↦ vecEquiv K (paramCondOp Φ a b θ ε)) := by
    ext θ i j; simp
  rw [hcomp_eq]
  exact hsymm.comp hvec

private theorem continuous_finset_sum_local {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuousOn_finset_sum_local {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (S : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Compactness of the OT model manifold `otModelSet` under a compact parameter domain `Θ`. -/
theorem isCompact_otModelSet (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ) :
    IsCompact (otModelSet Φ a b ε Θ) := by
  rw [otModelSet_eq_image]
  exact hΘ.image (continuous_paramCondOp_l2 Φ hab hε)

/-- Continuity of `θ ↦ crossEntropy Q_obs (paramCondOp Φ a b θ ε)` on `ParamSpace F`. -/
theorem continuous_crossEntropy_paramCondOp (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (Q_obs : Mat K) :
    Continuous (fun θ : ParamSpace F ↦ crossEntropy Q_obs (paramCondOp Φ a b θ ε)) := by
  have hrew : (fun θ : ParamSpace F ↦ crossEntropy Q_obs (paramCondOp Φ a b θ ε)) =
      fun θ ↦ -∑ i : Fin K, ∑ j : Fin K,
        Q_obs i j * Real.log (paramCondOp Φ a b θ ε i j) := by
    ext θ; rw [crossEntropy_def]
  rw [hrew]
  refine Continuous.neg (continuous_finset_sum_local _ _ fun i _ ↦
    continuous_finset_sum_local _ _ fun j _ ↦
      continuous_const.mul (Continuous.log
        ((contDiff_paramCondOp_entry Φ hab hε i j).continuous)
        fun θ ↦ (paramCondOp_pos Φ hab hε θ i j).ne'))

/-- Attainment of the cross-entropy projection residual on compact nonempty `Θ` (`obs:T5`). -/
theorem exists_isMinOn_projResidual (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (QStar : Mat K) :
    ∃ Q_proj ∈ otModelSet Φ a b ε Θ,
      crossEntropy QStar Q_proj = projResidual Φ a b ε Θ QStar ∧
        IsMinOn (crossEntropy QStar) (otModelSet Φ a b ε Θ) Q_proj := by
  have hcont : ContinuousOn (crossEntropy QStar) (otModelSet Φ a b ε Θ) := by
    have hrew : crossEntropy QStar = fun Q' : Mat K ↦
        -∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (Q' i j) := by
      ext Q'; rw [crossEntropy_def]
    rw [hrew]
    refine ContinuousOn.neg (continuousOn_finset_sum_local _ _ _ fun i _ ↦
      continuousOn_finset_sum_local _ _ _ fun j _ ↦ continuousOn_const.mul (ContinuousOn.log
        ((continuous_apply j).comp
          (continuous_apply i : Continuous fun M : Mat K ↦ M i)).continuousOn
        fun Q' hQ' ↦ ?_))
    obtain ⟨θ, _, rfl⟩ := (mem_otModelSet_iff Φ a b ε Θ Q').mp hQ'
    exact (paramCondOp_pos Φ hab hε θ i j).ne'
  obtain ⟨Q_proj, hmem, hmin⟩ := (isCompact_otModelSet Φ hab hε hΘ).exists_isMinOn
    (otModelSet_eq_image Φ a b ε Θ ▸ hΘ_ne.image _) hcont
  have hbdd : BddBelow ((fun Q' ↦ crossEntropy QStar Q') '' otModelSet Φ a b ε Θ) :=
    ⟨crossEntropy QStar Q_proj, by rintro _ ⟨Q', hQ', rfl⟩; exact hmin hQ'⟩
  have heq : crossEntropy QStar Q_proj = projResidual Φ a b ε Θ QStar :=
    le_antisymm (le_csInf ⟨_, mem_image_of_mem _ hmem⟩ fun _ ⟨Q', hQ', hE⟩ ↦ hE ▸ hmin hQ')
      (csInf_le hbdd (mem_image_of_mem _ hmem))
  exact ⟨Q_proj, hmem, heq, hmin⟩

/-- Attainment of the KL divergence projection residual on compact nonempty `Θ`. -/
theorem exists_isMinOn_minKLResidual (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (QStar : Mat K) :
    ∃ Q_proj ∈ otModelSet Φ a b ε Θ,
      klDivRowSum QStar Q_proj = minKLResidual Φ a b ε Θ QStar ∧
        IsMinOn (klDivRowSum QStar) (otModelSet Φ a b ε Θ) Q_proj := by
  have hcont : ContinuousOn (klDivRowSum QStar) (otModelSet Φ a b ε Θ) := by
    have hrew : klDivRowSum QStar = fun Q' : Mat K ↦
        ∑ i : Fin K, ∑ j : Fin K, QStar i j * Real.log (QStar i j / Q' i j) := by
      ext Q'; rw [klDivRowSum_def]
    rw [hrew]
    refine continuousOn_finset_sum_local _ _ _ fun i _ ↦
      continuousOn_finset_sum_local _ _ _ fun j _ ↦ ?_
    by_cases h0 : QStar i j = 0
    · simp only [h0, zero_mul]; exact continuousOn_const
    · refine continuousOn_const.mul (ContinuousOn.log (continuousOn_const.div
        ((continuous_apply j).comp
          (continuous_apply i : Continuous fun M : Mat K ↦ M i)).continuousOn
        fun Q' hQ' ↦ ?_) fun Q' hQ' ↦ ?_)
      · obtain ⟨θ, _, rfl⟩ := (mem_otModelSet_iff Φ a b ε Θ Q').mp hQ'
        exact (paramCondOp_pos Φ hab hε θ i j).ne'
      · obtain ⟨θ, _, rfl⟩ := (mem_otModelSet_iff Φ a b ε Θ Q').mp hQ'
        exact div_ne_zero h0 (paramCondOp_pos Φ hab hε θ i j).ne'
  obtain ⟨Q_proj, hmem, hmin⟩ := (isCompact_otModelSet Φ hab hε hΘ).exists_isMinOn
    (otModelSet_eq_image Φ a b ε Θ ▸ hΘ_ne.image _) hcont
  have hbdd : BddBelow ((fun Q' ↦ klDivRowSum QStar Q') '' otModelSet Φ a b ε Θ) :=
    ⟨klDivRowSum QStar Q_proj, by rintro _ ⟨Q', hQ', rfl⟩; exact hmin hQ'⟩
  have heq : klDivRowSum QStar Q_proj = minKLResidual Φ a b ε Θ QStar :=
    le_antisymm (le_csInf ⟨_, mem_image_of_mem _ hmem⟩ fun _ ⟨Q', hQ', hE⟩ ↦ hE ▸ hmin hQ')
      (csInf_le hbdd (mem_image_of_mem _ hmem))
  exact ⟨Q_proj, hmem, heq, hmin⟩

private theorem frobNorm_sub_entry_le (A B : Mat K) (i j : Fin K) :
    |A i j - B i j| ≤ frobNorm (A - B) := by
  refine nonneg_le_nonneg_of_sq_le_sq (frobNorm_nonneg _) ?_
  have hsq1 : |A i j - B i j| * |A i j - B i j| = (A - B) i j ^ 2 := by
    rw [← sq, sq_abs]; rfl
  have hsq2 : frobNorm (A - B) * frobNorm (A - B) =
      ∑ i' : Fin K, ∑ j' : Fin K, (A - B) i' j' ^ 2 := by
    rw [← sq, sq_frobNorm, frobNormSq_eq_sum]
  rw [hsq1, hsq2]
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg ((A - B) i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

private theorem frobNorm_le_card_mul_opNorm (A : Mat K) :
    frobNorm A ≤ (K : ℝ) * ‖A‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Nat.cast_nonneg K) (norm_nonneg A)) ?_
  have hsq1 : frobNorm A * frobNorm A = ∑ i : Fin K, ∑ j : Fin K, A i j ^ 2 := by
    rw [← sq, sq_frobNorm, frobNormSq_eq_sum]
  have hsq2 : (K : ℝ) * ‖A‖ * ((K : ℝ) * ‖A‖) = ((K : ℝ) * ‖A‖) ^ 2 := by ring
  rw [hsq1, hsq2]
  have hentry : ∀ i j : Fin K, A i j ^ 2 ≤ ‖A‖ ^ 2 := fun i j ↦ by
    let ei : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Pi.single i 1)
    let ej : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Pi.single j 1)
    have hei : ‖ei‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [ei, Pi.single_apply]
    have hej : ‖ej‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [ej, Pi.single_apply]
    have hin : ⟪ei, Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A ej⟫_ℝ = A i j := by
      rw [Matrix.inner_toEuclideanCLM]
      simp [ei, ej, dotProduct, mulVec, Pi.single_apply]
    have habs : |A i j| ≤ ‖A‖ := by
      rw [← hin]
      calc |⟪ei, Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A ej⟫_ℝ|
          ≤ ‖ei‖ * ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A ej‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖ei‖ * (‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A‖ * ‖ej‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A).le_opNorm ej) (norm_nonneg _)
        _ = ‖A‖ := by rw [hei, hej, one_mul, mul_one]; rfl
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg A)])
  calc ∑ i : Fin K, ∑ j : Fin K, A i j ^ 2
      ≤ ∑ _i : Fin K, ∑ _j : Fin K, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = ((K : ℝ) * ‖A‖) ^ 2 := by simp; ring

private theorem opNorm_le_frobNorm (A : Mat K) : ‖A‖ ≤ frobNorm A := by
  change ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A‖ ≤ frobNorm A
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x)) ?_
  have hsq1 : ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x‖ *
      ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x‖ =
      ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x‖ ^ 2 := by ring
  have hsq2 : frobNorm A * ‖x‖ * (frobNorm A * ‖x‖) = (frobNorm A * ‖x‖) ^ 2 := by ring
  rw [hsq1, hsq2, EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin K, ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) A x i‖ ^ 2
      = ∑ i : Fin K, (∑ j : Fin K, A i j * x.ofLp j) ^ 2 := by
        simp [mulVec, dotProduct]
    _ ≤ ∑ i : Fin K, (∑ j : Fin K, A i j ^ 2) * (∑ j : Fin K, x.ofLp j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x.ofLp
    _ = (∑ i : Fin K, ∑ j : Fin K, A i j ^ 2) * (∑ j : Fin K, ‖x j‖ ^ 2) := by
        simp [← Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    _ = frobNorm A ^ 2 * ‖x‖ ^ 2 := by
        rw [sq_frobNorm, frobNormSq_eq_sum, EuclideanSpace.norm_sq_eq]
    _ = (frobNorm A * ‖x‖) ^ 2 := by ring

private theorem exists_uniform_log_bound_on_compact (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ) :
    ∃ M_log ≥ (0 : ℝ), ∀ θ ∈ Θ, ∀ i j : Fin K,
      |Real.log (paramCondOp Φ a b θ ε i j)| ≤ M_log := by
  by_cases hΘ_ne : Θ.Nonempty
  · obtain ⟨θ₀, hθ₀, hmin⟩ := hΘ.exists_isMinOn hΘ_ne
      (continuous_planMin_sinkhornPlan_paramCost Φ hab hε).continuousOn
    let c₀ := planMin (sinkhornPlan (paramCost Φ θ₀) a b ε)
    have hc₀_pos : 0 < c₀ := planMin_sinkhornPlan_pos (paramCost Φ θ₀) hab hε
    have hc₀_le : c₀ ≤ 1 := by
      have := hab.neZero_K
      exact (matMin_le _ ⟨0, hab.pos_K⟩ ⟨0, hab.pos_K⟩).trans
        (entry_le_one hab (sinkhornPlan_mem_transportPolytope (paramCost Φ θ₀) hab ε) _ _)
    refine ⟨Real.log (1 / c₀), Real.log_nonneg ((one_le_div hc₀_pos).mpr hc₀_le), fun θ hθ i j ↦ ?_⟩
    have hpi_le : c₀ ≤ paramCondOp Φ a b θ ε i j := by
      rw [paramCondOp_apply]
      exact (hmin hθ).trans ((matMin_le _ i j).trans ((le_div_iff₀ (pair_left_pos hab i)).mpr
        (mul_le_of_le_one_right (sinkhornPlan_pos (paramCost Φ θ) hab hε i j).le
          (pair_left_le_one hab i))))
    rw [abs_of_nonpos (Real.log_nonpos (paramCondOp_pos Φ hab hε θ i j).le
      (paramCondOp_le_one Φ hab θ i j)), one_div, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hc₀_pos hpi_le
  · rw [Set.not_nonempty_iff_eq_empty] at hΘ_ne
    subst hΘ_ne
    exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩

/-- **Observation 8.1(1) Equal-row-weight ULLN in probability (`obs:T5(1)`,
`sections/t5_misspecification.tex:73–78`)**: if `QHat n →_p QStar`, then
`sup_{θ ∈ Θ} |CE(QHat_n ‖ Q_θ) - CE(Q* ‖ Q_θ)| →_p 0`. -/
theorem tendstoInMeasure_ulln_crossEntropy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    {Θ : Set (ParamSpace F)} (hΘ : IsCompact Θ)
    {QHat : ℕ → Ω → Mat K} {QStar : Mat K}
    (hQHat_tendsto : TendstoInMeasure P QHat atTop (fun _ ↦ QStar)) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun θ : ParamSpace F ↦
        |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
          crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ))
      atTop 0 := by
  obtain ⟨M_log, hM_nn, hM_bound⟩ := exists_uniform_log_bound_on_compact Φ hab hε hΘ
  let C_U : ℝ := (K : ℝ) ^ 2 * M_log * (K : ℝ)
  have hC_nn : 0 ≤ C_U := by positivity
  have hpoint : ∀ n ω, ∀ θ ∈ Θ,
      |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
        crossEntropy QStar (paramCondOp Φ a b θ ε)| ≤ C_U * ‖QHat n ω - QStar‖ := fun n ω θ hθ ↦ by
    have hdiff_eq : crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
        crossEntropy QStar (paramCondOp Φ a b θ ε) =
        -∑ i : Fin K, ∑ j : Fin K,
          (QHat n ω i j - QStar i j) * Real.log (paramCondOp Φ a b θ ε i j) := by
      simp only [crossEntropy_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff_eq, abs_neg]
    calc |∑ i : Fin K, ∑ j : Fin K,
          (QHat n ω i j - QStar i j) * Real.log (paramCondOp Φ a b θ ε i j)|
        ≤ ∑ i : Fin K, |∑ j : Fin K,
            (QHat n ω i j - QStar i j) * Real.log (paramCondOp Φ a b θ ε i j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, ∑ j : Fin K,
            |(QHat n ω i j - QStar i j) * Real.log (paramCondOp Φ a b θ ε i j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin K, ∑ j : Fin K,
            |QHat n ω i j - QStar i j| * |Real.log (paramCondOp Φ a b θ ε i j)| := by
          simp_rw [abs_mul]
      _ ≤ ∑ _i : Fin K, ∑ _j : Fin K, frobNorm (QHat n ω - QStar) * M_log :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul (frobNorm_sub_entry_le (QHat n ω) QStar i j) (hM_bound θ hθ i j)
              (abs_nonneg _) (frobNorm_nonneg _)
      _ = (K : ℝ) ^ 2 * M_log * frobNorm (QHat n ω - QStar) := by simp; ring
      _ ≤ (K : ℝ) ^ 2 * M_log * ((K : ℝ) * ‖QHat n ω - QStar‖) :=
          mul_le_mul_of_nonneg_left (frobNorm_le_card_mul_opNorm (QHat n ω - QStar)) (by positivity)
      _ = C_U * ‖QHat n ω - QStar‖ := by dsimp [C_U]; ring
  have hsup_le : ∀ n ω,
      0 ≤ sSup ((fun θ : ParamSpace F ↦
        |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
          crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ) ∧
      sSup ((fun θ : ParamSpace F ↦
        |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
          crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ) ≤ C_U * ‖QHat n ω - QStar‖ := by
    intro n ω
    by_cases hΘ_ne : Θ.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
      have hne : ((fun θ : ParamSpace F ↦
          |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
            crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ).Nonempty :=
        ⟨_, mem_image_of_mem _ hθ₀⟩
      have hbdd : BddAbove ((fun θ : ParamSpace F ↦
          |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
            crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ) :=
        ⟨C_U * ‖QHat n ω - QStar‖, by rintro _ ⟨θ, hθ, rfl⟩; exact hpoint n ω θ hθ⟩
      exact ⟨(abs_nonneg _).trans (le_csSup hbdd (mem_image_of_mem _ hθ₀)),
        csSup_le hne (by rintro _ ⟨θ, hθ, rfl⟩; exact hpoint n ω θ hθ)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hΘ_ne
      simp [hΘ_ne, mul_nonneg hC_nn (norm_nonneg _)]
  rw [tendstoInMeasure_iff_norm] at hQHat_tendsto ⊢
  intro η hη
  rcases hC_nn.eq_or_lt with hC0 | hCpos
  · have hemp : ∀ n, {ω | η ≤ ‖sSup ((fun θ : ParamSpace F ↦
        |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
          crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ) - (0 : Ω → ℝ) ω‖} = ∅ := fun n ↦ by
      ext ω
      simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, mem_empty_iff_false, iff_false, not_le]
      obtain ⟨h0, hle⟩ := hsup_le n ω
      rw [← hC0, zero_mul] at hle
      rw [le_antisymm hle h0, norm_zero]
      exact hη
    simp only [hemp, measure_empty]
    exact tendsto_const_nhds
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hQHat_tendsto (η / C_U) (div_pos hη hCpos)) (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω hω ↦ ?_
    rw [mem_ofPred_eq] at hω ⊢
    change η ≤ ‖sSup ((fun θ : ParamSpace F ↦
        |crossEntropy (QHat n ω) (paramCondOp Φ a b θ ε) -
          crossEntropy QStar (paramCondOp Φ a b θ ε)|) '' Θ) - 0‖ at hω
    obtain ⟨h0, hle⟩ := hsup_le n ω
    rw [sub_zero, Real.norm_of_nonneg h0] at hω
    exact (div_le_iff₀' hCpos).mpr (hω.trans hle)

end ObservationT5

end Papers.arxiv_2608_13201
