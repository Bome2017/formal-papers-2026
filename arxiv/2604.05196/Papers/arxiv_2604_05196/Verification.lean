module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Aneesh Raghavan, Michael T.
   Schaub, Karl H. Johansson, "Approximate Simulation-Based Verification of Compatibility of the
   Friedkin-Johnsen Model with Binary Observations", arXiv:2604.05196 (v1),
   https://arxiv.org/abs/2604.05196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05196.Abstraction

/-!
# Section III (Part 2) and Section IV: Verification of FJ Observation Compatibility

This module formalizes the second half of Section III (*Main Results*: configuration sets
$\Pi_1, \Pi_2(\delta), \Pi_3, \Pi$, Proposition 1, the covering abstraction set
$[\Pi_*]_{(d_x, d_\lambda)}$, and Proposition 2), the mathematical formulations from Section IV
(*Numerical Experiments*), and concrete intended-domain non-vacuity witnesses of Yu Xing, Aneesh
Raghavan, Michael T. Schaub, and Karl H. Johansson, *Approximate Simulation-Based Verification of
Compatibility of the Friedkin–Johnsen Model with Binary Observations* (arXiv:2604.05196v1), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_05196.FJConfig`, `Papers.arxiv_2604_05196.AdmissibleConfigs`:
  initial-state and parameter configurations $(\check{x}_{\mathrm{init}}, \theta)$ and the
  admissible configuration domain $\mathrm{dup}(\mathcal{I}^n) \times (\mathcal{I}^n \times
  \mathcal{S}_n)$.
* `Papers.arxiv_2604_05196.Pi1`, `Papers.arxiv_2604_05196.Pi2`,
  `Papers.arxiv_2604_05196.Pi3`, `Papers.arxiv_2604_05196.Pi`: the contraction configuration
  set $\Pi_1$, the threshold-margin configuration set $\Pi_2(\delta)$, the abstraction
  neighborhood $\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$,
  and their intersection $\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}},
  \delta) = \Pi_1 \cap \Pi_2(\delta) \cap
  \Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$.
* `Papers.arxiv_2604_05196.approxSimulates_of_mem_pi`,
  `Papers.arxiv_2604_05196.prop_trans`: Proposition 1 establishing that refutation
  $\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
  \not\models \Phi^{\kappa + \delta}$ on the abstract system implies refutation
  $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \not\models \Phi^\kappa$ for all concrete
  configurations in $\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$.
* `Papers.arxiv_2604_05196.absCoverSet`,
  `Papers.arxiv_2604_05196.finite_absCoverSet`,
  `Papers.arxiv_2604_05196.exists_mem_absCoverSet_of_mem`,
  `Papers.arxiv_2604_05196.eps_w_lt_of_apprx_condition`,
  `Papers.arxiv_2604_05196.prop_verification_part1`,
  `Papers.arxiv_2604_05196.prop_verification_part2`,
  `Papers.arxiv_2604_05196.prop_verification`: the finite abstract covering set
  $[\Pi_*]_{(d_x, d_\lambda)}$ and Proposition 2 establishing both sound refutation over
  $[\Pi_*]_{(d_x, d_\lambda)}$ and witness transfer under $\Phi^{\kappa - \delta}$.
* `Papers.arxiv_2604_05196.interpState`, `Papers.arxiv_2604_05196.interpStubborn`,
  `Papers.arxiv_2604_05196.constrainedSolutionSet`,
  `Papers.arxiv_2604_05196.finite_constrainedSolutionSet`,
  `Papers.arxiv_2604_05196.constrainedSolutionSet_mono`,
  `Papers.arxiv_2604_05196.constrainedSolutionSet_ncard_mono`,
  `Papers.arxiv_2604_05196.fjTrajectory_apply_eq_init_of_stubborn_eq_one`: Section IV
  mathematical formulations for linear state/parameter interpolation, stubbornness-constrained
  solution set finiteness and cardinality monotonicity, and stationarity of totally stubborn agents
  ($\lambda_i = 1$).
* `Papers.arxiv_2604_05196.concrete_intended_domain_nonvacuity`: concrete non-stationary
  interacting 2-agent polarized Friedkin–Johnsen model witness with distinct perturbed
  $W^{\mathrm{ab}} \ne W$ demonstrating joint satisfiability of `AbsDiscretization`,
  $\Pi_1 \cap \Pi_2(\delta)$, $\Pi$, $[\{c\}]_{(d_x, d_\lambda)}$, `ThresholdMargin` for both
  concrete and abstract systems, and bidirectional $\delta$-approximate simulation.

## Source correspondence

* Section III, Configuration Sets and Proposition 1 (`root.tex`, lines 436–460):
  `FJConfig`, `AdmissibleConfigs`, `Pi1`, `Pi2`, `Pi3`, `Pi`, `approxSimulates_of_mem_pi`,
  `prop_trans`.
* Section III, Covering Set and Proposition 2 (`root.tex`, lines 473–491):
  `absCoverSet`, `finite_absCoverSet`, `exists_mem_absCoverSet_of_mem`,
  `eps_w_lt_of_apprx_condition`, `prop_verification_part1`, `prop_verification_part2`,
  `prop_verification`.
* Section IV, Numerical Experiments (`root.tex`, lines 495–577):
  `interpState`, `interpStubborn`, `norm_fstHalf_interpState_sub_le`,
  `norm_diagonal_interpStubborn_sub_le`, `constrainedSolutionSet`, `finite_constrainedSolutionSet`,
  `constrainedSolutionSet_mono`, `constrainedSolutionSet_ncard_mono`,
  `fjTrajectory_apply_eq_init_of_stubborn_eq_one`.

## Formalization Notes

No mathematical errors were found in the second half of Section III or Section IV of the source
paper.
-/

@[expose] public section

namespace Papers.arxiv_2604_05196

open Finset
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Configuration Sets $\Pi_1, \Pi_2(\delta), \Pi_3, \Pi$ -/

/-- A state-parameter configuration $(\check{x}_{\mathrm{init}}, \theta)$ of the lifted $n$-agent
Friedkin–Johnsen model, consisting of an initial lifted state
$\check{x}_{\mathrm{init}} \in \mathbb{R}^{2n}$ and a parameter pair
$\theta = (\lambda, W) \in \mathbb{R}^n \times \mathbb{R}^{n \times n}$. -/
abbrev FJConfig (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n ⊕ Fin n) × FJParams n

/-- The set $\mathrm{dup}(\mathcal{I}^n) \times (\mathcal{I}^n \times \mathcal{S}_n)$ of admissible
state-parameter configurations of the $n$-agent Friedkin–Johnsen transition model. -/
def AdmissibleConfigs (n : ℕ) : Set (FJConfig n) :=
  dupSet (UnitCube n) ×ˢ FJParamSet n

theorem admissibleConfigs_def (n : ℕ) :
    AdmissibleConfigs n = dupSet (UnitCube n) ×ˢ FJParamSet n := rfl

@[simp, grind =]
theorem mem_admissibleConfigs_iff {n : ℕ} {c : FJConfig n} :
    c ∈ AdmissibleConfigs n ↔ c.1 ∈ dupSet (UnitCube n) ∧ c.2 ∈ FJParamSet n := Iff.rfl

/-- The set $\Pi_1 = \{(\check{x}_{\mathrm{init}}, \theta) \in \mathrm{dup}(\mathcal{I}^n) \times
(\mathcal{I}^n \times \mathcal{S}_n) : \|(I - \Lambda) W\| < 1\}$ of admissible FJ configurations
satisfying the contraction condition $\|(I - \Lambda) W\| < 1$. -/
def Pi1 (n : ℕ) : Set (FJConfig n) :=
  {c ∈ AdmissibleConfigs n | ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ < 1}

theorem pi1_def (n : ℕ) :
    Pi1 n = {c ∈ AdmissibleConfigs n | ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ < 1} := rfl

@[simp, grind =]
theorem mem_pi1_iff {n : ℕ} {c : FJConfig n} :
    c ∈ Pi1 n ↔ c ∈ AdmissibleConfigs n ∧ ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ < 1 := Iff.rfl

/-- The set $\Pi_2(\delta) = \{(\check{x}_{\mathrm{init}}, \theta) \in \mathrm{dup}(\mathcal{I}^n)
\times (\mathcal{I}^n \times \mathcal{S}_n) : \mathcal{T}(\check{x}_{\mathrm{init}}, \theta)
\text{ satisfies the threshold margin condition}\}$ of admissible FJ configurations whose reachable
trajectories satisfy the near-threshold cardinality bound at tolerance $\delta$. -/
def Pi2 {n : ℕ} (γ δ : ℝ) : Set (FJConfig n) :=
  {c ∈ AdmissibleConfigs n | ThresholdMargin γ c.1 c.2 δ}

theorem pi2_def {n : ℕ} (γ δ : ℝ) :
    Pi2 γ δ = {c ∈ AdmissibleConfigs n | ThresholdMargin γ c.1 c.2 δ} := rfl

@[simp, grind =]
theorem mem_pi2_iff {n : ℕ} {γ δ : ℝ} {c : FJConfig n} :
    c ∈ Pi2 γ δ ↔ c ∈ AdmissibleConfigs n ∧ ThresholdMargin γ c.1 c.2 δ := Iff.rfl

/-- The set $\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ of
admissible concrete FJ configurations $(\check{x}_{\mathrm{init}}, \theta)$ that are represented
within resolution $(d_x, d_\lambda, \varepsilon_w)$ by the abstract configuration
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ at precision $\delta$. -/
def Pi3 {n : ℕ} (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ_ab : FJParams n)
    (δ : ℝ) : Set (FJConfig n) :=
  {c ∈ AdmissibleConfigs n |
    ∃ dx dlambda : ℕ, ∃ eps_w : ℝ,
      1 / (2 * δ) ≤ (dx : ℝ) ∧
      1 ≤ dlambda ∧
      0 ≤ eps_w ∧
      epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ ∧
      ‖θ_ab.2 - c.2.2‖ ≤ eps_w ∧
      ‖fstHalf c.1 - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
        1 / (2 * (dlambda : ℝ))}

theorem pi3_def {n : ℕ} (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ_ab : FJParams n)
    (δ : ℝ) :
    Pi3 xchk_ab_init θ_ab δ =
      {c ∈ AdmissibleConfigs n |
        ∃ dx dlambda : ℕ, ∃ eps_w : ℝ,
          1 / (2 * δ) ≤ (dx : ℝ) ∧
          1 ≤ dlambda ∧
          0 ≤ eps_w ∧
          epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ ∧
          ‖θ_ab.2 - c.2.2‖ ≤ eps_w ∧
          ‖fstHalf c.1 - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
          ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
            1 / (2 * (dlambda : ℝ))} := rfl

@[simp, grind =]
theorem mem_pi3_iff {n : ℕ} {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ_ab : FJParams n} {δ : ℝ} {c : FJConfig n} :
    c ∈ Pi3 xchk_ab_init θ_ab δ ↔
      c ∈ AdmissibleConfigs n ∧
      ∃ dx dlambda : ℕ, ∃ eps_w : ℝ,
        1 / (2 * δ) ≤ (dx : ℝ) ∧
        1 ≤ dlambda ∧
        0 ≤ eps_w ∧
        epsX c.2.2 dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ ∧
        ‖θ_ab.2 - c.2.2‖ ≤ eps_w ∧
        ‖fstHalf c.1 - fstHalf xchk_ab_init‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
        ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal θ_ab.1‖ ≤
          1 / (2 * (dlambda : ℝ)) := Iff.rfl

/-- The combined configuration set
$\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta) =
\Pi_1 \cap \Pi_2(\delta) \cap
\Pi_3(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ of concrete FJ
configurations $\delta$-approximately simulated by
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
def Pi {n : ℕ} (γ : ℝ) (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (θ_ab : FJParams n)
    (δ : ℝ) : Set (FJConfig n) :=
  Pi1 n ∩ Pi2 γ δ ∩ Pi3 xchk_ab_init θ_ab δ

theorem pi_def {n : ℕ} (γ : ℝ) (xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (θ_ab : FJParams n) (δ : ℝ) :
    Pi γ xchk_ab_init θ_ab δ = Pi1 n ∩ Pi2 γ δ ∩ Pi3 xchk_ab_init θ_ab δ := rfl

@[simp, grind =]
theorem mem_pi_iff {n : ℕ} {γ : ℝ} {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {θ_ab : FJParams n} {δ : ℝ} {c : FJConfig n} :
    c ∈ Pi γ xchk_ab_init θ_ab δ ↔
      (c ∈ Pi1 n ∧ c ∈ Pi2 γ δ) ∧ c ∈ Pi3 xchk_ab_init θ_ab δ := Iff.rfl

/-! ### Proposition 1: Observation Refutation Transfer via $\Pi$ -/

/-- Any abstract configuration $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in
\mathcal{X}^{\mathrm{ab}}_0(d_{x,0}) \times \Theta^{\mathrm{ab}}(d_{\lambda,0}, W^{\mathrm{ab}})$
with $d_{\lambda,0} \ge 1$ and $W^{\mathrm{ab}} \in \mathcal{S}_n$ belongs to the admissible
configuration set $\mathrm{dup}(\mathcal{I}^n) \times (\mathcal{I}^n \times \mathcal{S}_n)$. -/
theorem mem_admissibleConfigs_of_mem_abs {n dx₀ dlambda₀ : ℕ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n) :
    (xchk_ab_init, θ_ab) ∈ AdmissibleConfigs n :=
  ⟨absInitStates_subset_dupSet_unitCube hxchk_ab,
    absParamSet_subset_fjParamSet hdlambda₀ hW_ab hθ_ab⟩

/-- For any admissible abstract configuration
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ and any concrete configuration
$c = (\check{x}_{\mathrm{init}}, \theta) \in
\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$, the concrete and
abstract opinion trajectories remain within $\delta \sqrt{n}$ at all times $t \in \mathbb{N}$. -/
theorem norm_fstHalf_fjStatePath_sub_le_of_mem_pi {n : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {c : FJConfig n}
    (hab : (xchk_ab_init, θ_ab) ∈ AdmissibleConfigs n)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) (t : ℕ) :
    ‖fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) -
        fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)‖ ≤
      δ * Real.sqrt (n : ℝ) := by
  rcases hc with ⟨⟨⟨hc_adm, h_contr⟩, ⟨_, hmargin⟩⟩,
    ⟨_, dx, dlambda, eps_w, hdx_δ, _, _, heps_δ, hW_dist, hx0_dist, hlam_dist⟩⟩
  have hδ : 0 < δ := hmargin.1
  rw [fstHalf_fjStatePath_of_mem_dupSet c.2.1 c.2.2 hc_adm.1 t,
    fstHalf_fjStatePath_of_mem_dupSet θ_ab.1 θ_ab.2 hab.1 t]
  induction t with
  | zero =>
    simp only [fjTrajectory_zero]
    have h2δ_pos : 0 < 2 * δ := by positivity
    have hdx_pos : (0 : ℝ) < (dx : ℝ) := lt_of_lt_of_le (by positivity) hdx_δ
    have h2dx_pos : (0 : ℝ) < 2 * (dx : ℝ) := by positivity
    have hinv : 1 / (2 * (dx : ℝ)) ≤ δ := by
      rw [div_le_iff₀ h2dx_pos]
      have h1 : 1 ≤ (dx : ℝ) * (2 * δ) := (div_le_iff₀ h2δ_pos).mp hdx_δ
      linarith
    calc ‖fstHalf c.1 - fstHalf xchk_ab_init‖
        ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) := hx0_dist
      _ = (1 / (2 * (dx : ℝ))) * Real.sqrt (n : ℝ) := by ring
      _ ≤ δ * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
  | succ t ih =>
    have hstep := norm_fjTrajectory_succ_sub_le
      (fstHalf_mem_of_mem_dupSet hc_adm.1)
      (fstHalf_mem_of_mem_dupSet hab.1)
      hab.2.1 hab.2.2 hW_dist hx0_dist hlam_dist t
    calc ‖fjTrajectory c.2.1 c.2.2 (fstHalf c.1) (t + 1) -
            fjTrajectory θ_ab.1 θ_ab.2 (fstHalf xchk_ab_init) (t + 1)‖
        ≤ ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖ * (δ * Real.sqrt (n : ℝ)) +
            Real.sqrt (n : ℝ) * ((1 - ‖(1 - Matrix.diagonal c.2.1) * c.2.2‖) * δ) := by
          refine hstep.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left heps_δ (Real.sqrt_nonneg _)
      _ = δ * Real.sqrt (n : ℝ) := by ring

/-- Every concrete configuration $c = (\check{x}_{\mathrm{init}}, \theta) \in
\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ is
$\delta$-approximately simulated by any admissible abstract configuration
$(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
theorem approxSimulates_of_mem_pi_admissible {n : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {c : FJConfig n}
    (hab : (xchk_ab_init, θ_ab) ∈ AdmissibleConfigs n)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) :
    ApproxSimulates (fjTransition γ c.1 c.2) (fjTransition γ xchk_ab_init θ_ab) δ := by
  have hmargin : ThresholdMargin γ c.1 c.2 δ := hc.1.2.2
  rcases (thresholdMargin_iff_forall_time γ c.1 c.2 δ).mp hmargin with ⟨hδ, hV⟩
  let R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    Set.range fun t : ℕ ↦
      (fjStatePath c.2.1 c.2.2 c.1 t, fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t)
  refine ⟨R, le_of_lt hδ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  · intro xchka0 ha0
    rw [fjTransition_initStates, Set.mem_singleton_iff] at ha0
    subst ha0
    exact ⟨xchk_ab_init, rfl, ⟨0, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    have hdist := norm_fstHalf_fjStatePath_sub_le_of_mem_pi hab hc t
    exact ⟨hdist, normHammingDist_quantize_le_of_norm_sub_le hδ (hV t) hdist⟩
  · rintro _ ⟨t, rfl⟩ xchka' hrel
    rw [fjTransition_rel, fjRel_iff] at hrel
    subst hrel
    exact ⟨fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init (t + 1), rfl, ⟨t + 1, rfl⟩⟩

/-- If $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in
\mathcal{X}^{\mathrm{ab}}_0(d_{x,0}) \times \Theta^{\mathrm{ab}}(d_{\lambda,0}, W^{\mathrm{ab}})$
with $d_{\lambda,0} \ge 1$ and $W^{\mathrm{ab}} \in \mathcal{S}_n$, then every concrete
configuration $c \in \Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$
satisfies $\mathcal{T}(c.1, c.2) \preceq_\delta
\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$. -/
theorem approxSimulates_of_mem_pi {n dx₀ dlambda₀ : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c : FJConfig n}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) :
    ApproxSimulates (fjTransition γ c.1 c.2) (fjTransition γ xchk_ab_init θ_ab) δ :=
  approxSimulates_of_mem_pi_admissible
    (mem_admissibleConfigs_of_mem_abs hxchk_ab hθ_ab hdlambda₀ hW_ab) hc

/-- Reverse $\delta$-approximate simulation for configurations in $\Pi$: if the abstract
configuration $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ satisfies the
threshold margin condition `ThresholdMargin γ xchk_ab_init θ_ab δ` and
$c \in \Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$, then
$\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
\preceq_\delta \mathcal{T}(c.1, c.2)$. -/
theorem approxSimulates_abs_to_concrete_of_mem_pi {n dx₀ dlambda₀ : ℕ} {γ δ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c : FJConfig n}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (hmargin_ab : ThresholdMargin γ xchk_ab_init θ_ab δ)
    (hc : c ∈ Pi γ xchk_ab_init θ_ab δ) :
    ApproxSimulates (fjTransition γ xchk_ab_init θ_ab) (fjTransition γ c.1 c.2) δ := by
  have hab := mem_admissibleConfigs_of_mem_abs hxchk_ab hθ_ab hdlambda₀ hW_ab
  rcases (thresholdMargin_iff_forall_time γ xchk_ab_init θ_ab δ).mp hmargin_ab with ⟨hδ, hV_ab⟩
  let R : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n) × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    Set.range fun t : ℕ ↦
      (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t, fjStatePath c.2.1 c.2.2 c.1 t)
  refine ⟨R, le_of_lt hδ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  · intro xchka0 ha0
    rw [fjTransition_initStates, Set.mem_singleton_iff] at ha0
    subst ha0
    exact ⟨c.1, rfl, ⟨0, rfl⟩⟩
  · rintro _ ⟨t, rfl⟩
    have hdist : ‖fstHalf (fjStatePath θ_ab.1 θ_ab.2 xchk_ab_init t) -
        fstHalf (fjStatePath c.2.1 c.2.2 c.1 t)‖ ≤ δ * Real.sqrt (n : ℝ) := by
      rw [norm_sub_rev]
      exact norm_fstHalf_fjStatePath_sub_le_of_mem_pi hab hc t
    exact ⟨hdist, normHammingDist_quantize_le_of_norm_sub_le hδ (hV_ab t) hdist⟩
  · rintro _ ⟨t, rfl⟩ xchka' hrel
    rw [fjTransition_rel, fjRel_iff] at hrel
    subst hrel
    exact ⟨fjStatePath c.2.1 c.2.2 c.1 (t + 1), rfl, ⟨t + 1, rfl⟩⟩

/-- If the abstract transition model
$\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})$ fails
to satisfy the relaxed observation specification $\Phi^{\kappa + \delta}$, then no concrete
system $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta)$ with
$(\check{x}_{\mathrm{init}}, \theta) \in
\Pi(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}, \delta)$ satisfies
$\Phi^\kappa$. -/
theorem prop_trans {n dx₀ dlambda₀ : ℕ} {γ δ κ : ℝ}
    {xchk_ab_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {θ_ab : FJParams n}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hxchk_ab : xchk_ab_init ∈ absInitStates n dx₀)
    (hθ_ab : θ_ab ∈ absParamSet n dlambda₀ W_ab)
    (hdlambda₀ : 1 ≤ dlambda₀)
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (h_not_sat : ¬ sysSatObs γ xchk_ab_init θ_ab y_obs T (κ + δ)) :
    ∀ c ∈ Pi γ xchk_ab_init θ_ab δ, ¬ sysSatObs γ c.1 c.2 y_obs T κ := by
  intro c hc hsat
  apply h_not_sat
  rw [sysSatObs_iff] at hsat ⊢
  have hsim := approxSimulates_of_mem_pi hxchk_ab hθ_ab hdlambda₀ hW_ab hc
  intro t ht
  have h_out := (approxSimulates_fjTransition_bound γ c.1 xchk_ab_init c.2 θ_ab δ hsim t).2
  have h_obs := hsat t ht
  calc normHammingDist (fjOutputSeq γ xchk_ab_init θ_ab t) (y_obs t)
      ≤ normHammingDist (fjOutputSeq γ xchk_ab_init θ_ab t) (fjOutputSeq γ c.1 c.2 t) +
          normHammingDist (fjOutputSeq γ c.1 c.2 t) (y_obs t) :=
        normHammingDist_triangle _ _ _
    _ = normHammingDist (fjOutputSeq γ c.1 c.2 t) (fjOutputSeq γ xchk_ab_init θ_ab t) +
          normHammingDist (fjOutputSeq γ c.1 c.2 t) (y_obs t) := by
        rw [normHammingDist_comm]
    _ ≤ δ + κ := add_le_add h_out h_obs
    _ = κ + δ := add_comm δ κ

/-! ### Covering Set $[\Pi_*]_{(d_x, d_\lambda)}$ and Proposition 2 -/

/-- The discretized covering configuration set $[\Pi_*]_{(d_x, d_\lambda)} \subseteq
\mathcal{X}^{\mathrm{ab}}_0(d_x) \times (\mathcal{L}(d_\lambda)^n \times \{W^{\mathrm{ab}}\})$
consisting of all abstract configurations $(\check{x}^{\mathrm{ab}}_{\mathrm{init}},
\theta^{\mathrm{ab}})$ that lie within the grid discretization bounds of at least one concrete
configuration $(\check{x}_{\mathrm{init}}, \theta) \in \Pi_*$. -/
def absCoverSet {n : ℕ} (Pi_star : Set (FJConfig n)) (dx dlambda : ℕ)
    (W_ab : Matrix (Fin n) (Fin n) ℝ) : Set (FJConfig n) :=
  {c_ab ∈ absInitStates n dx ×ˢ absParamSet n dlambda W_ab |
    ∃ c ∈ Pi_star,
      ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
        1 / (2 * (dlambda : ℝ))}

theorem absCoverSet_def {n : ℕ} (Pi_star : Set (FJConfig n)) (dx dlambda : ℕ)
    (W_ab : Matrix (Fin n) (Fin n) ℝ) :
    absCoverSet Pi_star dx dlambda W_ab =
      {c_ab ∈ absInitStates n dx ×ˢ absParamSet n dlambda W_ab |
        ∃ c ∈ Pi_star,
          ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
          ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
            1 / (2 * (dlambda : ℝ))} := rfl

@[simp, grind =]
theorem mem_absCoverSet_iff {n : ℕ} {Pi_star : Set (FJConfig n)} {dx dlambda : ℕ}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c_ab : FJConfig n} :
    c_ab ∈ absCoverSet Pi_star dx dlambda W_ab ↔
      (c_ab.1 ∈ absInitStates n dx ∧ c_ab.2 ∈ absParamSet n dlambda W_ab) ∧
      ∃ c ∈ Pi_star,
        ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
        ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
          1 / (2 * (dlambda : ℝ)) := Iff.rfl

/-- The discretized covering abstraction set $[\Pi_*]_{(d_x, d_\lambda)}$ is finite. -/
theorem finite_absCoverSet {n : ℕ} (Pi_star : Set (FJConfig n)) (dx dlambda : ℕ)
    (W_ab : Matrix (Fin n) (Fin n) ℝ) :
    (absCoverSet Pi_star dx dlambda W_ab).Finite :=
  ((finite_absInitStates n dx).prod (finite_absParamSet n dlambda W_ab)).subset fun _ hc ↦ hc.1

/-- Every concrete configuration $c \in \Pi_* \subseteq \mathrm{dup}(\mathcal{I}^n) \times
(\mathcal{I}^n \times \mathcal{S}_n)$ is covered by some abstract configuration
$c^{\mathrm{ab}} \in [\Pi_*]_{(d_x, d_\lambda)}$ whenever $d_x, d_\lambda \ge 1$. -/
theorem exists_mem_absCoverSet_of_mem {n dx dlambda : ℕ} {Pi_star : Set (FJConfig n)}
    {W_ab : Matrix (Fin n) (Fin n) ℝ} {c : FJConfig n}
    (hdx : 1 ≤ dx) (hdlambda : 1 ≤ dlambda)
    (hPi_star : Pi_star ⊆ AdmissibleConfigs n) (hc : c ∈ Pi_star) :
    ∃ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
      ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)) ∧
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
        1 / (2 * (dlambda : ℝ)) := by
  have hc_adm := hPi_star hc
  obtain ⟨xchk_ab, hxchk_ab, hx0_dist⟩ :=
    exists_mem_absInitStates_norm_sub_le hdx hc_adm.1
  obtain ⟨lam_ab, hlam_ab, hlam_dist⟩ :=
    exists_mem_absStubbornSet_norm_diagonal_sub_le hdlambda hc_adm.2.1
  refine ⟨(xchk_ab, (lam_ab, W_ab)), ?_, hx0_dist, hlam_dist⟩
  exact ⟨⟨hxchk_ab, hlam_ab, rfl⟩, ⟨c, hc, hx0_dist, hlam_dist⟩⟩

/-- For $\delta > 0$ and $(d_x : \mathbb{R}) \ge \frac{1}{2\delta}$, the resolution parameter $d_x$
satisfies $d_x \ge 1$. -/
theorem one_le_dx_of_one_div_two_mul_le {dx : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ)) : 1 ≤ dx := by
  have hpos : (0 : ℝ) < (dx : ℝ) := lt_of_lt_of_le (by positivity) hdx_δ
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

/-- If $d_x, d_\lambda \ge 1$ and $\varepsilon_x \le (1 - \|(I - \Lambda) W\|)\delta$, then the
matrix perturbation bound satisfies $\varepsilon_w < (1 - \|(I - \Lambda) W\|)\delta$. -/
theorem eps_w_lt_of_apprx_condition {n dx dlambda : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {eps_w δ : ℝ}
    (hdx : 1 ≤ dx) (hdlambda : 1 ≤ dlambda)
    (heps_δ : epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal lam) * W‖) * δ) :
    eps_w < (1 - ‖(1 - Matrix.diagonal lam) * W‖) * δ := by
  have hdx_pos : (0 : ℝ) < 1 / (2 * (dx : ℝ)) := by positivity
  have hdlambda_pos : (0 : ℝ) < (‖W‖ + 1) / (2 * (dlambda : ℝ)) := by
    have : 0 ≤ ‖W‖ := norm_nonneg W
    positivity
  rw [epsX_def] at heps_δ
  linarith

/-- Any concrete configuration $c \in \Pi_*$ that lies within the grid distance bounds of an
abstract configuration $c^{\mathrm{ab}}$ with $c^{\mathrm{ab}}.2.2 = W^{\mathrm{ab}}$ belongs to
$\Pi(c^{\mathrm{ab}}.1, c^{\mathrm{ab}}.2, \delta)$ under the hypotheses of Proposition 2. -/
theorem mem_pi_of_mem_pi_star {n dx dlambda : ℕ} {γ δ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {c c_ab : FJConfig n}
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ)
    (hc : c ∈ Pi_star)
    (hc_ab_W : c_ab.2.2 = W_ab)
    (hx0_dist : ‖fstHalf c.1 - fstHalf c_ab.1‖ ≤ Real.sqrt (n : ℝ) / (2 * (dx : ℝ)))
    (hlam_dist :
      ‖(Matrix.diagonal c.2.1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c_ab.2.1‖ ≤
        1 / (2 * (dlambda : ℝ))) :
    c ∈ Pi γ c_ab.1 c_ab.2 δ := by
  rcases hPi_star hc with ⟨⟨⟨hc_adm, hc_W⟩, hc_pi1⟩, hc_pi2⟩
  refine ⟨⟨hc_pi1, hc_pi2⟩, hc_adm, dx, dlambda, eps_w, hdx_δ, hdlambda, heps_w, ?_, ?_,
    hx0_dist, hlam_dist⟩
  · rw [hc_W]
    exact h_apprx c hc
  · rw [hc_ab_W, hc_W, norm_sub_rev]
    exact hW_dist

/-- Sound refutation of observation compatibility over a configuration set $\Pi_*$: if every
abstract configuration in the discretized covering set $[\Pi_*]_{(d_x, d_\lambda)}$ fails to
satisfy $\Phi^{\kappa + \delta}$, then no concrete configuration in $\Pi_*$ satisfies
$\Phi^\kappa$. -/
theorem prop_verification_part1 {n dx dlambda : ℕ} {γ δ κ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hδ : 0 < δ)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ)
    (h_not_sat : ∀ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
      ¬ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ + δ)) :
    ∀ c ∈ Pi_star, ¬ sysSatObs γ c.1 c.2 y_obs T κ := by
  intro c hc
  have hdx : 1 ≤ dx := one_le_dx_of_one_div_two_mul_le hδ hdx_δ
  have hPi_adm : Pi_star ⊆ AdmissibleConfigs n :=
    fun x hx ↦ (hPi_star hx).1.1.1
  obtain ⟨c_ab, hc_ab, hx0_dist, hlam_dist⟩ :=
    exists_mem_absCoverSet_of_mem hdx hdlambda hPi_adm hc
  have hc_pi : c ∈ Pi γ c_ab.1 c_ab.2 δ :=
    mem_pi_of_mem_pi_star heps_w hW_dist hPi_star hdx_δ hdlambda h_apprx hc
      hc_ab.1.2.2 hx0_dist hlam_dist
  exact prop_trans hc_ab.1.1 hc_ab.1.2 hdlambda hW_ab (h_not_sat c_ab hc_ab) c hc_pi

/-- Witness transfer from the covering abstraction $[\Pi_*]_{(d_x, d_\lambda)}$ to $\Pi_*$: if some
abstract configuration $c^{\mathrm{ab}} \in [\Pi_*]_{(d_x, d_\lambda)}$ satisfies the threshold
margin condition and the tightened specification $\Phi^{\kappa - \delta}$, then there exists a
concrete configuration $c \in \Pi_*$ satisfying $\Phi^\kappa$. -/
theorem prop_verification_part2 {n dx dlambda : ℕ} {γ δ κ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ)
    (h_ex : ∃ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
      ThresholdMargin γ c_ab.1 c_ab.2 δ ∧ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ - δ)) :
    ∃ c ∈ Pi_star, sysSatObs γ c.1 c.2 y_obs T κ := by
  rcases h_ex with ⟨c_ab, ⟨⟨hc_ab_init, hc_ab_param⟩, ⟨c, hc, hx0_dist, hlam_dist⟩⟩,
    hmargin_ab, hsat_ab⟩
  have hc_pi : c ∈ Pi γ c_ab.1 c_ab.2 δ :=
    mem_pi_of_mem_pi_star heps_w hW_dist hPi_star hdx_δ hdlambda h_apprx hc
      hc_ab_param.2 hx0_dist hlam_dist
  have hsim := approxSimulates_abs_to_concrete_of_mem_pi hc_ab_init hc_ab_param
    hdlambda hW_ab hmargin_ab hc_pi
  refine ⟨c, hc, ?_⟩
  rw [sysSatObs_iff] at hsat_ab ⊢
  intro t ht
  have h_out := (approxSimulates_fjTransition_bound γ c_ab.1 c.1 c_ab.2 c.2 δ hsim t).2
  have h_obs := hsat_ab t ht
  calc normHammingDist (fjOutputSeq γ c.1 c.2 t) (y_obs t)
      ≤ normHammingDist (fjOutputSeq γ c.1 c.2 t) (fjOutputSeq γ c_ab.1 c_ab.2 t) +
          normHammingDist (fjOutputSeq γ c_ab.1 c_ab.2 t) (y_obs t) :=
        normHammingDist_triangle _ _ _
    _ = normHammingDist (fjOutputSeq γ c_ab.1 c_ab.2 t) (fjOutputSeq γ c.1 c.2 t) +
          normHammingDist (fjOutputSeq γ c_ab.1 c_ab.2 t) (y_obs t) := by
        rw [normHammingDist_comm]
    _ ≤ δ + (κ - δ) := add_le_add h_out h_obs
    _ = κ := by ring

/-- Combined simulation-based verification theorem over a configuration set $\Pi_*$ covered by
$[\Pi_*]_{(d_x, d_\lambda)}$:
1. if $\mathcal{T}^{\mathrm{ab}}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}})
   \not\models \Phi^{\kappa + \delta}$ for all
   $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in [\Pi_*]_{(d_x, d_\lambda)}$,
   then $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \not\models \Phi^\kappa$ for all
   $(\check{x}_{\mathrm{init}}, \theta) \in \Pi_*$;
2. if some $(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \in
   [\Pi_*]_{(d_x, d_\lambda)}$ satisfies the threshold margin condition and
   $\mathcal{T}(\check{x}^{\mathrm{ab}}_{\mathrm{init}}, \theta^{\mathrm{ab}}) \models
   \Phi^{\kappa - \delta}$, then some $(\check{x}_{\mathrm{init}}, \theta) \in \Pi_*$ satisfies
   $\mathcal{T}(\check{x}_{\mathrm{init}}, \theta) \models \Phi^\kappa$. -/
theorem prop_verification {n dx dlambda : ℕ} {γ δ κ eps_w : ℝ}
    {W W_ab : Matrix (Fin n) (Fin n) ℝ} {Pi_star : Set (FJConfig n)}
    {y_obs : ℕ → Fin n → ℝ} {T : ℕ}
    (hW_ab : W_ab ∈ StochasticMatrices n)
    (heps_w : 0 ≤ eps_w)
    (hW_dist : ‖W - W_ab‖ ≤ eps_w)
    (hδ : 0 < δ)
    (hPi_star : Pi_star ⊆ {c ∈ AdmissibleConfigs n | c.2.2 = W} ∩ Pi1 n ∩ Pi2 γ δ)
    (hdx_δ : 1 / (2 * δ) ≤ (dx : ℝ))
    (hdlambda : 1 ≤ dlambda)
    (h_apprx : ∀ c ∈ Pi_star,
      epsX W dx dlambda eps_w ≤ (1 - ‖(1 - Matrix.diagonal c.2.1) * W‖) * δ) :
    ((∀ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
        ¬ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ + δ)) →
      ∀ c ∈ Pi_star, ¬ sysSatObs γ c.1 c.2 y_obs T κ) ∧
    ((∃ c_ab ∈ absCoverSet Pi_star dx dlambda W_ab,
        ThresholdMargin γ c_ab.1 c_ab.2 δ ∧ sysSatObs γ c_ab.1 c_ab.2 y_obs T (κ - δ)) →
      ∃ c ∈ Pi_star, sysSatObs γ c.1 c.2 y_obs T κ) :=
  ⟨prop_verification_part1 hW_ab heps_w hW_dist hδ hPi_star hdx_δ hdlambda h_apprx,
    prop_verification_part2 hW_ab heps_w hW_dist hPi_star hdx_δ hdlambda h_apprx⟩

/-! ### Section IV: Mathematical Formulations for Numerical Experiments -/

/-- Linear convex combination $\check{x}(\alpha) = (1 - \alpha)\check{x}^{\mathrm{ab}} +
\alpha \check{x}$ interpolating between an abstract initial state $\check{x}^{\mathrm{ab}}$ and a
concrete initial state $\check{x}$ for $\alpha \in [0, 1]$. -/
noncomputable def interpState {n : ℕ} (α : ℝ)
    (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  (1 - α) • xchk_ab + α • xchk

theorem interpState_def {n : ℕ} (α : ℝ)
    (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    interpState α xchk_ab xchk = (1 - α) • xchk_ab + α • xchk := rfl

@[simp]
theorem interpState_zero {n : ℕ} (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    interpState 0 xchk_ab xchk = xchk_ab := by
  simp [interpState]

@[simp]
theorem interpState_one {n : ℕ} (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    interpState 1 xchk_ab xchk = xchk := by
  simp [interpState]

/-- Linear convex combination $\lambda^{\mathrm{ab}}(\alpha) = (1 - \alpha)\lambda^{\mathrm{ab}} +
\alpha \lambda$ interpolating between an abstract stubbornness vector $\lambda^{\mathrm{ab}}$ and
a concrete stubbornness vector $\lambda$ for $\alpha \in [0, 1]$. -/
def interpStubborn {n : ℕ} (α : ℝ) (lam_ab lam : Fin n → ℝ) : Fin n → ℝ :=
  (1 - α) • lam_ab + α • lam

theorem interpStubborn_def {n : ℕ} (α : ℝ) (lam_ab lam : Fin n → ℝ) :
    interpStubborn α lam_ab lam = (1 - α) • lam_ab + α • lam := rfl

@[simp]
theorem interpStubborn_zero {n : ℕ} (lam_ab lam : Fin n → ℝ) :
    interpStubborn 0 lam_ab lam = lam_ab := by
  simp [interpStubborn]

@[simp]
theorem interpStubborn_one {n : ℕ} (lam_ab lam : Fin n → ℝ) :
    interpStubborn 1 lam_ab lam = lam := by
  simp [interpStubborn]

/-- For $\alpha \in [0, 1]$, the initial-opinion distance between the interpolated state
$\check{x}(\alpha)$ and the abstract initial state $\check{x}^{\mathrm{ab}}$ scales linearly as
$\alpha \|\check{x}_{1:n} - \check{x}^{\mathrm{ab}}_{1:n}\|$. -/
theorem norm_fstHalf_interpState_sub_le {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (xchk_ab xchk : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖fstHalf (interpState α xchk_ab xchk) - fstHalf xchk_ab‖ =
      α * ‖fstHalf xchk - fstHalf xchk_ab‖ := by
  have hsub : fstHalf (interpState α xchk_ab xchk) - fstHalf xchk_ab =
      α • (fstHalf xchk - fstHalf xchk_ab) := by
    ext i
    change ((1 - α) * xchk_ab (Sum.inl i) + α * xchk (Sum.inl i)) - xchk_ab (Sum.inl i) =
      α * (xchk (Sum.inl i) - xchk_ab (Sum.inl i))
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]

/-- For $\alpha \in [0, 1]$, the $L^2$ operator norm distance between the interpolated diagonal
stubbornness matrix $\mathrm{diag}(\lambda^{\mathrm{ab}}(\alpha))$ and
$\mathrm{diag}(\lambda^{\mathrm{ab}})$ scales linearly as
$\alpha \|\mathrm{diag}(\lambda) - \mathrm{diag}(\lambda^{\mathrm{ab}})\|$. -/
theorem norm_diagonal_interpStubborn_sub_le {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (lam_ab lam : Fin n → ℝ) :
    ‖(Matrix.diagonal (interpStubborn α lam_ab lam) : Matrix (Fin n) (Fin n) ℝ) -
        Matrix.diagonal lam_ab‖ =
      α * ‖(Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab‖ := by
  have hsub : (Matrix.diagonal (interpStubborn α lam_ab lam) : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.diagonal lam_ab =
      α • ((Matrix.diagonal lam : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam_ab) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [interpStubborn, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]

/-- The set of discretized abstract configurations $(\check{x}, \hat{\theta}) \in
\mathcal{X}^{\mathrm{ab}}_0(d_x) \times \Theta^{\mathrm{ab}}(d_\lambda, W)$ that both satisfy the
binary observation specification $\Phi^\kappa$ over horizon $T$ and satisfy the parameter proximity
constraint $\|\Lambda - \hat{\Lambda}\| \le \varepsilon_\Lambda$ relative to the true stubbornness
matrix $\Lambda = \mathrm{diag}(\lambda_{\mathrm{true}})$. -/
def constrainedSolutionSet {n : ℕ} (γ : ℝ) (dx dlambda : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ) (lam_true : Fin n → ℝ)
    (eps_Lambda : ℝ) : Set (FJConfig n) :=
  {c ∈ absInitStates n dx ×ˢ absParamSet n dlambda W |
    sysSatObs γ c.1 c.2 y_obs T κ ∧
    ‖(Matrix.diagonal lam_true : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c.2.1‖ ≤ eps_Lambda}

theorem constrainedSolutionSet_def {n : ℕ} (γ : ℝ) (dx dlambda : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ)
    (lam_true : Fin n → ℝ) (eps_Lambda : ℝ) :
    constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps_Lambda =
      {c ∈ absInitStates n dx ×ˢ absParamSet n dlambda W |
        sysSatObs γ c.1 c.2 y_obs T κ ∧
        ‖(Matrix.diagonal lam_true : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c.2.1‖ ≤
          eps_Lambda} := rfl

@[simp, grind =]
theorem mem_constrainedSolutionSet_iff {n : ℕ} {γ : ℝ} {dx dlambda : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ : ℝ}
    {lam_true : Fin n → ℝ} {eps_Lambda : ℝ} {c : FJConfig n} :
    c ∈ constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps_Lambda ↔
      (c.1 ∈ absInitStates n dx ∧ c.2 ∈ absParamSet n dlambda W) ∧
      sysSatObs γ c.1 c.2 y_obs T κ ∧
      ‖(Matrix.diagonal lam_true : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal c.2.1‖ ≤
        eps_Lambda := Iff.rfl

/-- The constrained discretized verification solution set is finite. -/
theorem finite_constrainedSolutionSet {n : ℕ} (γ : ℝ) (dx dlambda : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y_obs : ℕ → Fin n → ℝ) (T : ℕ) (κ : ℝ)
    (lam_true : Fin n → ℝ) (eps_Lambda : ℝ) :
    (constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps_Lambda).Finite :=
  ((finite_absInitStates n dx).prod (finite_absParamSet n dlambda W)).subset fun _ hc ↦ hc.1

/-- Monotonicity of the constrained verification solution set with respect to the stubbornness
constraint bound $\varepsilon_\Lambda$: relaxing $\varepsilon_1 \le \varepsilon_2$ enlarges the set
of admissible solutions. -/
theorem constrainedSolutionSet_mono {n : ℕ} {γ : ℝ} {dx dlambda : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ : ℝ}
    {lam_true : Fin n → ℝ} {eps₁ eps₂ : ℝ} (heps : eps₁ ≤ eps₂) :
    constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₁ ⊆
      constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₂ := by
  rintro c ⟨hgrid, hsat, hdist⟩
  exact ⟨hgrid, hsat, hdist.trans heps⟩

/-- Cardinality monotonicity of the constrained verification solution set: the number of valid
abstract solutions is nondecreasing in the stubbornness constraint radius $\varepsilon_\Lambda$. -/
theorem constrainedSolutionSet_ncard_mono {n : ℕ} {γ : ℝ} {dx dlambda : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {y_obs : ℕ → Fin n → ℝ} {T : ℕ} {κ : ℝ}
    {lam_true : Fin n → ℝ} {eps₁ eps₂ : ℝ} (heps : eps₁ ≤ eps₂) :
    (constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₁).ncard ≤
      (constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₂).ncard :=
  Set.ncard_le_ncard (constrainedSolutionSet_mono heps)
    (finite_constrainedSolutionSet γ dx dlambda W y_obs T κ lam_true eps₂)

/-- Any totally stubborn agent ($\lambda_i = 1$) in the Friedkin–Johnsen model maintains its
initial opinion $x_i(t) = x_i(0)$ for all time steps $t \in \mathbb{N}$, justifying the state-space
dimension reduction for known opinion leaders. -/
theorem fjTrajectory_apply_eq_init_of_stubborn_eq_one {n : ℕ} {lam : Fin n → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {x0 : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hlam : lam i = 1) (t : ℕ) :
    fjTrajectory lam W x0 t i = x0 i := by
  induction t with
  | zero => rfl
  | succ t _ =>
    rw [fjTrajectory_succ, fjStep_apply, hlam]
    ring

/-! ### Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Spectral ($L^2$ operator) norm bound for a $2 \times 2$ symmetric matrix
$\begin{pmatrix} a & b \\ b & a \end{pmatrix}$: $\|A\| \le |a| + |b|$. -/
private theorem norm_symm_two_by_two_le (a b : ℝ) :
    ‖(Matrix.of ![![a, b], ![b, a]] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ |a| + |b| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, a]]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hAv_sq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v‖ ^ 2 =
      (a * v 0 + b * v 1) ^ 2 + (b * v 0 + a * v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v 0 =
        a * v 0 + b * v 1 := by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v 1 =
        b * v 0 + a * v 1 := by
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hcross : 4 * a * b * v 0 * v 1 ≤ 2 * |a| * |b| * ((v 0) ^ 2 + (v 1) ^ 2) := by
    have h1 : a * b * (v 0 * v 1) ≤ |a * b * (v 0 * v 1)| := le_abs_self _
    have h2 : |a * b * (v 0 * v 1)| = |a| * |b| * (|v 0| * |v 1|) := by
      rw [abs_mul, abs_mul, abs_mul]
    have h3 : 2 * (|v 0| * |v 1|) ≤ (v 0) ^ 2 + (v 1) ^ 2 := by
      have : 0 ≤ (|v 0| - |v 1|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v 0), sq_abs (v 1)]
    have hab : 0 ≤ |a| * |b| := by positivity
    nlinarith
  have hsq_le : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v‖ ^ 2 ≤
      ((|a| + |b|) * ‖v‖) ^ 2 := by
    rw [hAv_sq, mul_pow, hv_sq]
    nlinarith [sq_abs a, sq_abs b, hcross]
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) v),
    mul_nonneg (show 0 ≤ |a| + |b| by positivity) (norm_nonneg v)]

/-- Concrete non-degenerate interacting 2-agent polarized Friedkin–Johnsen system ($n = 2$,
threshold $\gamma = 1/2$, initial opinions $x_0 = (0, 1)$, stubbornness $\lambda = (3/4, 3/4)$,
non-identity symmetric mixing influence matrix
$W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$, distinct perturbed abstract matrix
$W^{\mathrm{ab}} = \begin{pmatrix} 767/1024 & 257/1024 \\ 257/1024 & 767/1024 \end{pmatrix} \ne W$
with $\varepsilon_w = 1/512 > 0$, error tolerance $\delta = 1/128$, and grid resolutions
$d_x = 512$, $d_\lambda = 1024$). This witness has a genuinely non-stationary trajectory
($x(0) \ne x(1)$) and jointly inhabits `AbsDiscretization`, $\Pi_1 \cap \Pi_2(\delta)$,
$\Pi$, $[\{c\}]_{(d_x, d_\lambda)}$, `ThresholdMargin` for both concrete and abstract trajectories,
and bidirectional $\delta$-approximate simulation. -/
theorem concrete_intended_domain_nonvacuity :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let lam : Fin 2 → ℝ := fun _ ↦ 3 / 4
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let W_ab : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![767 / 1024, 257 / 1024], ![257 / 1024, 767 / 1024]]
    let c : FJConfig 2 := (dupVec x0, (lam, W))
    W_ab ≠ W ∧
    fjTrajectory lam W x0 1 ≠ fjTrajectory lam W x0 0 ∧
    AbsDiscretization 512 1024 (1 / 512) W W_ab (absInitStates 2 512) ∧
    c ∈ Pi1 2 ∩ Pi2 (1 / 2) (1 / 128) ∧
    ∃ c_ab ∈ absCoverSet {c} 512 1024 W_ab,
      c ∈ Pi (1 / 2) c_ab.1 c_ab.2 (1 / 128) ∧
      ThresholdMargin (1 / 2) c_ab.1 c_ab.2 (1 / 128) ∧
      ApproxSimulates (fjTransition (1 / 2) c.1 c.2)
        (fjTransition (1 / 2) c_ab.1 c_ab.2) (1 / 128) ∧
      ApproxSimulates (fjTransition (1 / 2) c_ab.1 c_ab.2)
        (fjTransition (1 / 2) c.1 c.2) (1 / 128) := by
  intro x0 lam W W_ab c
  have hW_ne : W_ab ≠ W := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [W, W_ab] at h00
    norm_num at h00
  have hnonstat : fjTrajectory lam W x0 1 ≠ fjTrajectory lam W x0 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [fjTrajectory_succ, fjTrajectory_zero, fjStep_apply, lam, W, x0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  have hx0 : x0 ∈ UnitCube 2 := by
    intro i
    fin_cases i <;> simp [x0, Set.mem_Icc]
  have hlam : ∀ i : Fin 2, lam i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    simp only [lam, Set.mem_Icc]
    norm_num
  have hW : W ∈ StochasticMatrices 2 := by
    rw [mem_stochasticMatrices_iff]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
    · intro i
      fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hW_ab : W_ab ∈ StochasticMatrices 2 := by
    rw [mem_stochasticMatrices_iff]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W_ab] <;> norm_num
    · intro i
      fin_cases i <;> simp [W_ab, Fin.sum_univ_two] <;> norm_num
  have hW_norm : ‖W‖ ≤ 1 :=
    (norm_symm_two_by_two_le (3 / 4) (1 / 4)).trans (by norm_num)
  have hW_dist : ‖W_ab - W‖ ≤ 1 / 512 := by
    have hdiff : W_ab - W =
        Matrix.of ![![-(1 / 1024 : ℝ), (1 / 1024 : ℝ)], ![(1 / 1024 : ℝ), -(1 / 1024 : ℝ)]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [W, W_ab] <;> norm_num
    rw [hdiff]
    exact (norm_symm_two_by_two_le (-(1 / 1024 : ℝ)) (1 / 1024 : ℝ)).trans (by norm_num)
  have hAbs : AbsDiscretization 512 1024 (1 / 512) W W_ab (absInitStates 2 512) :=
    ⟨by norm_num, by norm_num, by norm_num, Set.Subset.rfl, hW_ab, hW_dist⟩
  have hc_adm : c ∈ AdmissibleConfigs 2 :=
    ⟨⟨x0, hx0, rfl⟩, hlam, hW⟩
  have h_norm_contr : ‖(1 - Matrix.diagonal lam) * W‖ ≤ 1 / 4 := by
    have hdiag : (1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lam] <;> norm_num
    have hdn : ‖(1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 / 4 := by
      rw [hdiag, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      intro i
      simp
    calc ‖(1 - Matrix.diagonal lam) * W‖
        ≤ ‖(1 - Matrix.diagonal lam : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ (1 / 4) * 1 := mul_le_mul hdn hW_norm (norm_nonneg W) (by norm_num)
      _ = 1 / 4 := mul_one _
  have hc_pi1 : c ∈ Pi1 2 := ⟨hc_adm, lt_of_le_of_lt h_norm_contr (by norm_num)⟩
  have htraj_polar : ∀ t : ℕ,
      (0 ≤ fjTrajectory lam W x0 t 0 ∧ fjTrajectory lam W x0 t 0 ≤ 1 / 8) ∧
      (7 / 8 ≤ fjTrajectory lam W x0 t 1 ∧ fjTrajectory lam W x0 t 1 ≤ 1) := by
    intro t
    induction t with
    | zero =>
      simp only [fjTrajectory_zero, x0]
      norm_num
    | succ t ih =>
      rcases ih with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      have hs0 : fjTrajectory lam W x0 (t + 1) 0 =
          (1 / 4) * ((3 / 4) * fjTrajectory lam W x0 t 0 +
            (1 / 4) * fjTrajectory lam W x0 t 1) := by
        rw [fjTrajectory_succ, fjStep_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, W, x0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (1 - 3 / 4) * (3 / 4 * fjTrajectory lam W x0 t 0 +
            1 / 4 * fjTrajectory lam W x0 t 1) + 3 / 4 * 0 = _
        ring
      have hs1 : fjTrajectory lam W x0 (t + 1) 1 =
          (1 / 4) * ((1 / 4) * fjTrajectory lam W x0 t 0 +
            (3 / 4) * fjTrajectory lam W x0 t 1) + 3 / 4 := by
        rw [fjTrajectory_succ, fjStep_apply]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lam, W, x0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (1 - 3 / 4) * (1 / 4 * fjTrajectory lam W x0 t 0 +
            3 / 4 * fjTrajectory lam W x0 t 1) + 3 / 4 * 1 = _
        ring
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsqrt_val : Real.sqrt (2 * (1 / 128 : ℝ)) = 1 / 8 := by
    have : (2 * (1 / 128 : ℝ)) = (1 / 8 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hmargin : ThresholdMargin (1 / 2) c.1 c.2 (1 / 128) := by
    rw [thresholdMargin_iff_forall_time]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    have hpath : fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) = fjTrajectory lam W x0 t :=
      fstHalf_fjStatePath_dupVec lam W x0 t
    rw [hpath]
    have hempty : nearThresholdFinset (1 / 2) (fjTrajectory lam W x0 t)
        (Real.sqrt (2 * (1 / 128))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_nearThresholdFinset_iff, hsqrt_val, not_le]
      rcases htraj_polar t with ⟨⟨_, h0u⟩, ⟨h1l, _⟩⟩
      fin_cases i
      · rw [lt_abs]; right; change 1 / 8 < -(fjTrajectory lam W x0 t 0 - 1 / 2); linarith
      · rw [lt_abs]; left; change 1 / 8 < fjTrajectory lam W x0 t 1 - 1 / 2; linarith
    rw [hempty]
    simp
  have hc_pi2 : c ∈ Pi2 (1 / 2) (1 / 128) := ⟨hc_adm, hmargin⟩
  refine ⟨hW_ne, hnonstat, hAbs, ⟨hc_pi1, hc_pi2⟩, ?_⟩
  obtain ⟨xchk_ab, hxchk_ab, hx0_dist⟩ :=
    exists_mem_absInitStates_norm_sub_le (by norm_num : 1 ≤ 512) hc_adm.1
  obtain ⟨lam_ab, hlam_ab, hlam_dist⟩ :=
    exists_mem_absStubbornSet_norm_diagonal_sub_le (by norm_num : 1 ≤ 1024) hlam
  let c_ab : FJConfig 2 := (xchk_ab, (lam_ab, W_ab))
  have hc_ab_cover : c_ab ∈ absCoverSet {c} 512 1024 W_ab :=
    ⟨⟨hxchk_ab, hlam_ab, rfl⟩, ⟨c, rfl, hx0_dist, hlam_dist⟩⟩
  have heps_δ : epsX W 512 1024 (1 / 512) ≤
      (1 - ‖(1 - Matrix.diagonal lam) * W‖) * (1 / 128) := by
    rw [epsX_def]
    nlinarith [hW_norm, h_norm_contr]
  have hc_pi : c ∈ Pi (1 / 2) c_ab.1 c_ab.2 (1 / 128) :=
    ⟨⟨hc_pi1, hc_pi2⟩, hc_adm, 512, 1024, 1 / 512, by norm_num, by norm_num, by norm_num,
      heps_δ, hW_dist, hx0_dist, hlam_dist⟩
  have hab_adm : (c_ab.1, c_ab.2) ∈ AdmissibleConfigs 2 :=
    mem_admissibleConfigs_of_mem_abs hxchk_ab hc_ab_cover.1.2 (by norm_num) hW_ab
  have hmargin_ab : ThresholdMargin (1 / 2) c_ab.1 c_ab.2 (1 / 128) := by
    rw [thresholdMargin_iff_forall_time]
    refine ⟨by norm_num, fun t ↦ ?_⟩
    have hdist_t := norm_fstHalf_fjStatePath_sub_le_of_mem_pi hab_adm hc_pi t
    have hsqrt2_lt : Real.sqrt (2 : ℝ) < 2 := by
      have hsq : Real.sqrt (2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    have hdist_lt : ‖fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) -
        fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t)‖ < 1 / 64 := by
      have : (1 / 128 : ℝ) * Real.sqrt (2 : ℝ) < 1 / 64 := by linarith
      exact lt_of_le_of_lt (by simpa using hdist_t) this
    have hempty : nearThresholdFinset (1 / 2)
        (fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t))
        (Real.sqrt (2 * (1 / 128))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_nearThresholdFinset_iff, hsqrt_val, not_le]
      have hcoord : |fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) i -
          fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) i| < 1 / 64 := by
        have hle := PiLp.norm_apply_le
          (fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) -
            fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t)) i
        rw [Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hdist_lt
      have hpath : fstHalf (fjStatePath c.2.1 c.2.2 c.1 t) = fjTrajectory lam W x0 t :=
        fstHalf_fjStatePath_dupVec lam W x0 t
      rw [hpath, abs_lt] at hcoord
      rcases htraj_polar t with ⟨⟨_, h0u⟩, ⟨h1l, _⟩⟩
      fin_cases i
      · rw [lt_abs]
        right
        change 1 / 8 < -(fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 0 - 1 / 2)
        have hc0 : fjTrajectory lam W x0 t 0 -
            fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 0 > -(1 / 64) := hcoord.1
        linarith
      · rw [lt_abs]
        left
        change 1 / 8 < fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 1 - 1 / 2
        have hc1 : fjTrajectory lam W x0 t 1 -
            fstHalf (fjStatePath c_ab.2.1 c_ab.2.2 c_ab.1 t) 1 < 1 / 64 := hcoord.2
        linarith
    rw [hempty]
    simp
  refine ⟨c_ab, hc_ab_cover, hc_pi, hmargin_ab, ?_, ?_⟩
  · exact approxSimulates_of_mem_pi hxchk_ab hc_ab_cover.1.2 (by norm_num) hW_ab hc_pi
  · exact approxSimulates_abs_to_concrete_of_mem_pi hxchk_ab hc_ab_cover.1.2 (by norm_num) hW_ab
      hmargin_ab hc_pi

end Papers.arxiv_2604_05196
