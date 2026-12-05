module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Marieke Heidema, Henk J. van
   Waarde, "Robust stabilization of discrete-time linear systems requires nonlinear dynamic
   feedback", arXiv:2608.19010, https://arxiv.org/abs/2608.19010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19010.PolytopicCovering

/-!
# Numerical Example: Robust Stabilization of a Two-Wheeled Inverted Pendulum

This module formalizes the six-state, two-input, five-parameter uncertain discrete-time linear
system model of a two-wheeled inverted pendulum mobile platform discretized with forward Euler
sampling step $0.01$ and $\pm 5\%$ parameter uncertainty around the unstable upright equilibrium.

Specifically, we define the nominal matrices, perturbation generators, parameter box, and
evaluation initial conditions (`twoWheeledNominalA`, `twoWheeledNominalB`, `twoWheeledPerturbA`,
`twoWheeledPerturbB`, `twoWheeledThetaMin`, `twoWheeledThetaMax`, `twoWheeledPolytope`,
`twoWheeledEvalTheta`, `twoWheeledEvalX₀`, `twoWheeledEvalZ₀`), and prove:

* Nonemptiness and compactness of the two-wheeled inverted pendulum uncertainty polytope
  (`twoWheeledThetaMin_le_max`, `isCompact_twoWheeledPolytope`).
* Membership of every uncertain realization in $\Sigma_{\mathrm{stab}}(0.9)$ via the complex
  Popov–Belevitch–Hautus left-eigenvector test (`twoWheeledPolytope_subset_alphaStabilizableSet`).
* Existence of a robust $0.9$-exponentially stabilizing two-state ($p = 2$) nonlinear switching
  dynamic controller (`enablesRobustAlphaExpStabilization_twoWheeledPolytope`) and finite
  termination of Algorithm 1 on `twoWheeledPolytope` (`exists_polytopeCover_twoWheeledPolytope`).

## Main declarations

* `twoWheeledNominalA`, `twoWheeledNominalB`, `twoWheeledPerturbA`, `twoWheeledPerturbB`,
  `twoWheeledThetaMax`, `twoWheeledThetaMin`, `twoWheeledPolytope`, `twoWheeledEvalTheta`,
  `twoWheeledEvalX₀`, `twoWheeledEvalZ₀`.
* `twoWheeledThetaMin_le_max`, `isCompact_twoWheeledPolytope`,
  `twoWheeledPolytope_subset_alphaStabilizableSet`,
  `enablesRobustAlphaExpStabilization_twoWheeledPolytope`,
  `exists_polytopeCover_twoWheeledPolytope`.

## Source correspondence

Corresponds to Section VIII (`examples.tex`) of Amir Shakouri, Marieke Heidema, and Henk J. van
Waarde, *Robust
Stabilization of Discrete-Time Linear Systems Requires Nonlinear Dynamic Feedback*
(`arXiv:2608.19010`):
* Forward-Euler discretized two-wheeled inverted pendulum model and $\pm 5\%$ polytopic
  uncertainty set with $n = 6$, $m = 2$, $\ell = 5$, $\alpha = 0.9$ (`lines 2–30, 87`):
  `twoWheeledNominalA`, `twoWheeledNominalB`, `twoWheeledPerturbA`, `twoWheeledPerturbB`,
  `twoWheeledThetaMax`, `twoWheeledThetaMin`, `twoWheeledPolytope`.
* Benchmark parameter realization $\theta = \theta_{\min} + \tfrac{1}{10}(\theta_{\max} -
  \theta_{\min})$ and initial conditions $x(0), z(0)$ (`lines 87–94`):
  `twoWheeledEvalTheta`, `twoWheeledEvalX₀`, `twoWheeledEvalZ₀`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2608_19010

open scoped Matrix

/-! ### 1. Two-Wheeled Inverted Pendulum Polytopic Model -/

section TwoWheeledInvertedPendulum

/-- Nominal discrete-time state matrix $A_0 \in \mathbb{R}^{6 \times 6}$ of the forward-Euler
discretized two-wheeled inverted pendulum ($a_1 = -0.0332$, $a_2 = 0.2732$, $\Delta t = 0.01$). -/
noncomputable def twoWheeledNominalA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then 1 / 100
    else if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then -332 / 10000
    else if i = 2 ∧ j = 2 then 1
    else if i = 2 ∧ j = 3 then 1 / 100
    else if i = 3 ∧ j = 2 then 2732 / 10000
    else if i = 3 ∧ j = 3 then 1
    else if i = 4 ∧ j = 4 then 1
    else if i = 4 ∧ j = 5 then 1 / 100
    else if i = 5 ∧ j = 5 then 1
    else 0

/-- Nominal discrete-time input matrix $B_0 \in \mathbb{R}^{6 \times 2}$ of the forward-Euler
discretized two-wheeled inverted pendulum ($b_1 = 0.0019$, $b_2 = -0.0073$, $b_3 = -0.0085$). -/
noncomputable def twoWheeledNominalB : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 1 then 19 / 10000
    else if i = 3 then -73 / 10000
    else if i = 5 ∧ j = 0 then -85 / 10000
    else if i = 5 ∧ j = 1 then 85 / 10000
    else 0

/-- State perturbation matrices $A_1, \dots, A_5 \in \mathbb{R}^{6 \times 6}$ for the two-wheeled
inverted pendulum ($A_1 = [0_{6\times 2}\; e_2\; 0_{6\times 3}]$,
$A_2 = [0_{6\times 2}\; e_4\; 0_{6\times 3}]$, $A_3 = A_4 = A_5 = 0$). -/
def twoWheeledPerturbA : Fin 5 → Matrix (Fin 6) (Fin 6) ℝ
  | ⟨0, _⟩ => Matrix.single 1 2 1
  | ⟨1, _⟩ => Matrix.single 3 2 1
  | ⟨_ + 2, _⟩ => 0

/-- Input perturbation matrices $B_1, \dots, B_5 \in \mathbb{R}^{6 \times 2}$ for the two-wheeled
inverted pendulum ($B_1 = B_2 = 0$, $B_3 = [e_2\; e_2]$, $B_4 = [e_4\; e_4]$,
$B_5 = [e_6\; -e_6]$). -/
def twoWheeledPerturbB : Fin 5 → Matrix (Fin 6) (Fin 2) ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => Matrix.single 1 0 1 + Matrix.single 1 1 1
  | ⟨3, _⟩ => Matrix.single 3 0 1 + Matrix.single 3 1 1
  | ⟨4, _⟩ => Matrix.single 5 0 1 + Matrix.single 5 1 (-1)

/-- Upper parameter bound $\theta_{\max} = 0.05 [-a_1, a_2, b_1, -b_2, -b_3]^\top \in \mathbb{R}^5$
representing $+5\%$ uncertainty on the five physical parameters. -/
noncomputable def twoWheeledThetaMax : Fin 5 → ℝ :=
  ![332 / 200000, 2732 / 200000, 19 / 200000, 73 / 200000, 85 / 200000]

/-- Lower parameter bound $\theta_{\min} = -\theta_{\max} \in \mathbb{R}^5$ representing $-5\%$
uncertainty on the five physical parameters. -/
noncomputable def twoWheeledThetaMin : Fin 5 → ℝ :=
  -twoWheeledThetaMax

/-- The five-parameter $\pm 5\%$ polytopic uncertainty set $\Sigma_{\mathrm{pk}} \subset
\mathbb{R}^{6 \times 6} \times \mathbb{R}^{6 \times 2}$ for the two-wheeled inverted pendulum. -/
noncomputable def twoWheeledPolytope : Set (Matrix (Fin 6) (Fin 6) ℝ × Matrix (Fin 6) (Fin 2) ℝ) :=
  polytopicSystemSet twoWheeledNominalA twoWheeledNominalB
    twoWheeledPerturbA twoWheeledPerturbB twoWheeledThetaMin twoWheeledThetaMax

/-- Benchmark parameter vector $\theta = \theta_{\min} + \tfrac{1}{10}(\theta_{\max} -
\theta_{\min}) \in \Theta(\theta_{\min}, \theta_{\max})$. -/
noncomputable def twoWheeledEvalTheta : Fin 5 → ℝ :=
  twoWheeledThetaMin + (1 / 10 : ℝ) • (twoWheeledThetaMax - twoWheeledThetaMin)

/-- Benchmark plant initial state $x(0) = 0.01 [-2, 0.5, 1, 3, 0.2, 7]^\top \in \mathbb{R}^6$. -/
noncomputable def twoWheeledEvalX₀ : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-2 / 100, 5 / 1000, 1 / 100, 3 / 100, 2 / 1000, 7 / 100]

/-- Benchmark dynamic controller initial state $z(0) = [0, 0]^\top \in \mathbb{R}^2$. -/
noncomputable def twoWheeledEvalZ₀ : EuclideanSpace ℝ (Fin 2) := 0

/-- The parameter bounds satisfy $\theta_{\min} \preceq \theta_{\max}$. -/
theorem twoWheeledThetaMin_le_max : ∀ i : Fin 5, twoWheeledThetaMin i ≤ twoWheeledThetaMax i := by
  intro i
  fin_cases i <;> norm_num [twoWheeledThetaMin, twoWheeledThetaMax]

/-- The benchmark parameter $\theta_{\mathrm{eval}}$ lies inside the parameter hyper-rectangle
$\Theta(\theta_{\min}, \theta_{\max})$. -/
theorem twoWheeledEvalTheta_mem_paramHyperRect :
    twoWheeledEvalTheta ∈ paramHyperRect twoWheeledThetaMin twoWheeledThetaMax := by
  intro i
  have hle := twoWheeledThetaMin_le_max i
  simp only [twoWheeledEvalTheta, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  constructor <;> linarith

/-- The two-wheeled inverted pendulum polytopic uncertainty set `twoWheeledPolytope` is compact. -/
theorem isCompact_twoWheeledPolytope : IsCompact twoWheeledPolytope :=
  isCompact_polytopicSystemSet _ _ _ _ _ _

/-- Every uncertain realization in the $\pm 5\%$ two-wheeled inverted pendulum polytope is
$0.9$-stabilizable ($\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(0.9)$). -/
theorem twoWheeledPolytope_subset_alphaStabilizableSet :
    twoWheeledPolytope ⊆ alphaStabilizableSet 6 2 (9 / 10) := by
  rintro _ ⟨θ, hθ, rfl⟩
  rw [mem_alphaStabilizableSet_iff_forall_rank_fromCols (by norm_num : (0 : ℝ) < 9 / 10)]
  intro μ _
  have hrank := Matrix.rank_fromCols_sub_smul_one_eq_card_iff
    (A := (polytopeMatrixA twoWheeledNominalA twoWheeledPerturbA θ).map (algebraMap ℝ ℂ))
    (B := (polytopeMatrixB twoWheeledNominalB twoWheeledPerturbB θ).map (algebraMap ℝ ℂ))
    (μ := μ)
  rw [Fintype.card_fin] at hrank
  rw [polytopicPair_def]
  rw [hrank]
  intro v hv hAv hBv
  apply hv
  have hb0 := congrFun hBv 0
  have hb1 := congrFun hBv 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Fin.sum_univ_six, polytopeMatrixB_apply, Fin.sum_univ_five,
    twoWheeledNominalB, twoWheeledPerturbB, Matrix.of_apply, Matrix.single_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply, smul_eq_mul] at hb0 hb1
  norm_num at hb0 hb1
  have ha0 := congrFun hAv 0
  have ha1 := congrFun hAv 1
  have ha2 := congrFun hAv 2
  have ha3 := congrFun hAv 3
  have ha4 := congrFun hAv 4
  have ha5 := congrFun hAv 5
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Fin.sum_univ_six, polytopeMatrixA_apply, Fin.sum_univ_five,
    twoWheeledNominalA, twoWheeledPerturbA, Matrix.of_apply, Matrix.single_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.smul_apply, smul_eq_mul]
    at ha0 ha1 ha2 ha3 ha4 ha5
  norm_num at ha0 ha1 ha2 ha3 ha4 ha5
  have hθ0 := hθ 0
  have hθ1 := hθ 1
  have hθ2 := hθ 2
  have hθ3 := hθ 3
  have hθ4 := hθ 4
  simp only [twoWheeledThetaMin, twoWheeledThetaMax, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
    at hθ0 hθ1 hθ2 hθ3 hθ4
  let a₁ : ℝ := -332 / 10000 + θ 0
  let a₂ : ℝ := 2732 / 10000 + θ 1
  let b₁ : ℝ := 19 / 10000 + θ 2
  let b₂ : ℝ := -73 / 10000 + θ 3
  let b₃ : ℝ := -85 / 10000 + θ 4
  have hb₁_ne : (b₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [b₁]; linarith)
  have hb₂_ne : (b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [b₂]; linarith)
  have hb₃_ne : (b₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [b₃]; linarith)
  have hdet_ne : ((a₁ * b₂ - a₂ * b₁ : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    dsimp [a₁, a₂, b₁, b₂]
    nlinarith
  have hv5 : v 5 = 0 := by
    have hsum : (2 : ℂ) * (b₃ : ℂ) * v 5 = 0 := by
      dsimp [b₃]; push_cast; linear_combination hb0 - hb1
    rcases mul_eq_zero.mp hsum with h0 | hv5
    · exact False.elim (mul_ne_zero two_ne_zero hb₃_ne h0)
    · exact hv5
  have hv4 : v 4 = 0 := by
    have h4 : (1 / 100 : ℂ) * v 4 = 0 := by linear_combination ha5 + (μ - 1) * hv5
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hb_rel : (b₁ : ℂ) * v 1 + (b₂ : ℂ) * v 3 = 0 := by
    dsimp [b₁, b₂]; push_cast; linear_combination hb0 - (-(17 / 2000) + ↑(θ 4)) * hv5
  by_cases hμ1 : μ = 1
  · subst hμ1
    have hv0 : v 0 = 0 := by
      have h0 : (1 / 100 : ℂ) * v 0 = 0 := by linear_combination ha1
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hv2 : v 2 = 0 := by
      have h2 : (1 / 100 : ℂ) * v 2 = 0 := by linear_combination ha3
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have ha_rel : (a₁ : ℂ) * v 1 + (a₂ : ℂ) * v 3 = 0 := by
      dsimp [a₁, a₂]; push_cast; linear_combination ha2
    have hv1 : v 1 = 0 := by
      have h1 : ((a₁ * b₂ - a₂ * b₁ : ℝ) : ℂ) * v 1 = 0 := by
        push_cast; linear_combination (b₂ : ℂ) * ha_rel - (a₂ : ℂ) * hb_rel
      exact (mul_eq_zero.mp h1).resolve_left hdet_ne
    have hv3 : v 3 = 0 := by
      have h3 : ((a₁ * b₂ - a₂ * b₁ : ℝ) : ℂ) * v 3 = 0 := by
        push_cast; linear_combination (a₁ : ℂ) * hb_rel - (b₁ : ℂ) * ha_rel
      exact (mul_eq_zero.mp h3).resolve_left hdet_ne
    ext i; fin_cases i <;> assumption
  · have h1m_ne : (1 - μ : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
    have hv0 : v 0 = 0 := by
      have h0 : (1 - μ : ℂ) * v 0 = 0 := by linear_combination ha0
      exact (mul_eq_zero.mp h0).resolve_left h1m_ne
    have hv1 : v 1 = 0 := by
      have h1 : (1 - μ : ℂ) * v 1 = 0 := by linear_combination ha1 - (1 / 100 : ℂ) * hv0
      exact (mul_eq_zero.mp h1).resolve_left h1m_ne
    have hv3 : v 3 = 0 := by
      have h3 : (b₂ : ℂ) * v 3 = 0 := by linear_combination hb_rel - (b₁ : ℂ) * hv1
      exact (mul_eq_zero.mp h3).resolve_left hb₂_ne
    have hv2 : v 2 = 0 := by
      have h2 : (1 / 100 : ℂ) * v 2 = 0 := by linear_combination ha3 + (μ - 1) * hv3
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    ext i; fin_cases i <;> assumption

/-- The $\pm 5\%$ two-wheeled inverted pendulum polytope enables robust $0.9$-exponential
stabilization via a $p = 2$ nonlinear switching dynamic state-feedback controller. -/
theorem enablesRobustAlphaExpStabilization_twoWheeledPolytope :
    EnablesRobustAlphaExpStabilization (9 / 10) twoWheeledPolytope :=
  (enablesRobustAlphaExpStabilization_iff_subset ⟨by norm_num, by norm_num⟩
    isCompact_twoWheeledPolytope).mpr twoWheeledPolytope_subset_alphaStabilizableSet

/-- Algorithm 1 (`PolytopeCoverStep`) terminates in finitely many steps on the two-wheeled
inverted pendulum polytope `twoWheeledPolytope` at decay rate $\alpha = 0.9$. -/
theorem exists_polytopeCover_twoWheeledPolytope :
    ∃ st : PolytopeCoverState 6 2 5,
      Relation.ReflTransGen
        (PolytopeCoverStep (9 / 10) twoWheeledNominalA twoWheeledNominalB
          twoWheeledPerturbA twoWheeledPerturbB)
        (PolytopeCoverState.init twoWheeledThetaMin twoWheeledThetaMax) st ∧ st.active = [] :=
  exists_polytopeCover_terminates ⟨by norm_num, by norm_num⟩
    twoWheeledNominalA twoWheeledNominalB twoWheeledPerturbA twoWheeledPerturbB
    twoWheeledThetaMin_le_max twoWheeledPolytope_subset_alphaStabilizableSet

end TwoWheeledInvertedPendulum

end Papers.arxiv_2608_19010
