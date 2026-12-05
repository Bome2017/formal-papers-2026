module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanakorn Udomworarat, Ignacio Brevis,
   Kristoffer G. van der Zee, Sergio Rojas, "Neural network approximation in discrete dual norms
   with adaptive test spaces", arXiv:2606.20972, https://arxiv.org/abs/2606.20972. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20972.DiscreteRieszAndLoss
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Theoretical Adaptivity Strategies and Two-Level Refinement Indicator

This module formalizes the convergence theory for adaptive RVPINNs and the equivalence of the
two-level refinement indicator under standard Lean axioms:

1. **Riesz discrepancy and tolerance decay**: `rieszDiscrepancy b l V_k w =
   ‖rieszRep b l w - discreteRieszRep b l V_k w‖` (`η_k(w)`) and geometric tolerance decay
   `tolSeq ε₀ δ k = δ ^ k * ε₀`, together with the two-term error upper bound in terms of the
   discrete Riesz norm and the Riesz discrepancy.
2. **Idealized adaptivity strategy (Section 5.1)**: finite-step error estimate
   `idealized_step_error_bound` and asymptotic error bound `idealized_strategy_error_bound`
   `‖exactSolution b hα hnd l - u_limit‖ ≤ (2 / α) * δ ^ k * ε₀` as inner iterations `i → ∞`.
3. **Sequential adaptivity strategy and quasi-minimizers (Section 5.2)**: single-step error
   bound `sequential_strategy_error_bound`, the quasi-minimizer predicate `IsQuasiMinimizer`,
   and the neural-network error bound `quasiMinimizer_sub_sequential_iterate_norm_le`.
4. **Two-level refinement indicator (Section 5.3)**: global two-level indicator
   `twoLevelGlobalIndicator b l V_k Vhat_k w`, elementwise sum-of-squares decomposition
   `twoLevelGlobalIndicator_eq_sqrt_sum`, saturation assumption `SatisfiesSaturation`, and the
   two-sided reliability/efficiency equivalence `twoLevelIndicator_equivalence`.
5. **Non-degenerate witness**: explicit verification on `EuclideanSpace ℝ (Fin 3)` with nested
   subspaces `span {e₀} ≤ span {e₀, e₁}` and saturation constant `β = 1 / 2`.

## Main declarations

* `Papers.arxiv_2606_20972.rieszDiscrepancy`, `Papers.arxiv_2606_20972.tolSeq`: Riesz
  discrepancy `η_k(w)` and tolerance sequence `ε_k = δ ^ k * ε₀`.
* `Papers.arxiv_2606_20972.idealized_step_error_bound`,
  `Papers.arxiv_2606_20972.idealized_strategy_error_bound`: finite-step and limiting error
  estimates for the idealized adaptive strategy.
* `Papers.arxiv_2606_20972.sequential_strategy_error_bound`,
  `Papers.arxiv_2606_20972.IsQuasiMinimizer`,
  `Papers.arxiv_2606_20972.quasiMinimizer_sub_sequential_iterate_norm_le`: sequential adaptive
  error estimate and distance bound to a quasi-minimizer.
* `Papers.arxiv_2606_20972.twoLevelGlobalIndicator`,
  `Papers.arxiv_2606_20972.twoLevelGlobalIndicator_eq_sqrt_sum`,
  `Papers.arxiv_2606_20972.SatisfiesSaturation`,
  `Papers.arxiv_2606_20972.twoLevelIndicator_equivalence`: two-level refinement indicator and
  its two-sided equivalence with the Riesz discrepancy.

## Source correspondence

Corresponds to `ex_article.tex`, Section 5
(`\label{sec: ideal adap}`, lines 574–771):
* Section 5.1 (`\eqref{eq: ADAPT condition}`, `\eqref{eq: LEARN condition}`, Proposition "Error
  bound for idealized strategy"): `rieszDiscrepancy`, `tolSeq`, `idealized_step_error_bound`,
  `idealized_strategy_error_bound`.
* Section 5.2 (`\label{sec: post-training adap}`, Proposition "Error bound for sequential
  strategy", Definition `\eqref{minimizer of phi}`, Theorem `\ref{Thm: norm of nn error}`):
  `sequential_strategy_error_bound`, `IsQuasiMinimizer`,
  `quasiMinimizer_sub_sequential_iterate_norm_le`.
* Section 5.3 (`\label{sec: refinement indicator}`, `\eqref{Eq: two-grid indicator}`,
  `\eqref{Eq: global estimator}`, Theorem "Equivalence of the two-level indicator"):
  `twoLevelGlobalIndicator`, `twoLevelGlobalIndicator_eq_sqrt_sum`, `SatisfiesSaturation`,
  `twoLevelIndicator_equivalence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20972

section DiscrepancyAndTolerance

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Riesz discrepancy `η_k(w) := ‖ϕ(w) - ϕ_k(w)‖_V` between the continuous and discrete Riesz
representatives of the residual at `w : U`. -/
def rieszDiscrepancy (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) : ℝ :=
  ‖rieszRep b l w - discreteRieszRep b l V_k w‖

/-- Definitional unfolding of `rieszDiscrepancy`. -/
lemma rieszDiscrepancy_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    rieszDiscrepancy b l V_k w = ‖rieszRep b l w - discreteRieszRep b l V_k w‖ := by rfl

/-- The Riesz discrepancy `rieszDiscrepancy b l V_k w` is nonnegative. -/
theorem rieszDiscrepancy_nonneg (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    0 ≤ rieszDiscrepancy b l V_k w := by
  rw [rieszDiscrepancy_def]
  exact norm_nonneg _

/-- Geometric tolerance sequence `ε_k = δ ^ k * ε₀` for adaptive refinement steps `k : ℕ`. -/
def tolSeq (ε₀ δ : ℝ) (k : ℕ) : ℝ :=
  δ ^ k * ε₀

/-- Definitional unfolding of `tolSeq`. -/
lemma tolSeq_def (ε₀ δ : ℝ) (k : ℕ) :
    tolSeq ε₀ δ k = δ ^ k * ε₀ := by rfl

/-- At `k = 0`, the tolerance sequence equals `ε₀`. -/
@[simp]
theorem tolSeq_zero (ε₀ δ : ℝ) : tolSeq ε₀ δ 0 = ε₀ := by
  simp [tolSeq_def]

/-- Inductive recurrence `ε_{k+1} = δ * ε_k` for the tolerance sequence. -/
@[simp]
theorem tolSeq_succ (ε₀ δ : ℝ) (k : ℕ) : tolSeq ε₀ δ (k + 1) = δ * tolSeq ε₀ δ k := by
  simp [tolSeq_def, pow_succ', mul_assoc]

end DiscrepancyAndTolerance

section ErrorDecomposition

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Two-term error upper bound decomposing the continuous Riesz norm into the discrete Riesz norm
and the Riesz discrepancy: `‖exactSolution b hα hnd l - w‖ ≤
(1 / α) * (‖discreteRieszRep b l V_k w‖ + rieszDiscrepancy b l V_k w)`. -/
theorem error_le_discreteRieszRep_add_rieszDiscrepancy {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    ‖exactSolution b hα hnd l - w‖ ≤
      (1 / α) * (‖discreteRieszRep b l V_k w‖ + rieszDiscrepancy b l V_k w) := by
  have htri : ‖rieszRep b l w‖ ≤
      ‖discreteRieszRep b l V_k w‖ + rieszDiscrepancy b l V_k w := by
    rw [rieszDiscrepancy_def]
    calc ‖rieszRep b l w‖
        = ‖discreteRieszRep b l V_k w + (rieszRep b l w - discreteRieszRep b l V_k w)‖ := by
            rw [add_sub_cancel]
      _ ≤ ‖discreteRieszRep b l V_k w‖ + ‖rieszRep b l w - discreteRieszRep b l V_k w‖ :=
            norm_add_le _ _
  calc ‖exactSolution b hα hnd l - w‖
      ≤ (1 / α) * ‖rieszRep b l w‖ := (robust_error_bounds hb hα hnd l w).2
    _ ≤ (1 / α) * (‖discreteRieszRep b l V_k w‖ + rieszDiscrepancy b l V_k w) :=
          mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hα.pos.le)

end ErrorDecomposition

section IdealizedStrategy

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Finite-step error bound for the idealized adaptivity strategy: at each inner iteration `i`,
the error after `LEARN` is controlled by `2 * tolSeq ε₀ δ k` plus the step-change term
`2 * μ * ‖u_iter (i + 1) - u_iter i‖`. -/
theorem idealized_step_error_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (ε₀ δ : ℝ) (k : ℕ) (u_iter : ℕ → U) (V_iter : ℕ → Submodule ℝ V)
    [∀ i, (V_iter i).HasOrthogonalProjection]
    (h_adapt : ∀ i, rieszDiscrepancy b l (V_iter (i + 1)) (u_iter i) ≤ tolSeq ε₀ δ k)
    (h_learn : ∀ i, ‖discreteRieszRep b l (V_iter (i + 1)) (u_iter (i + 1))‖ ≤ tolSeq ε₀ δ k) :
    ∀ i, ‖exactSolution b hα hnd l - u_iter (i + 1)‖ ≤
      (1 / α) * (2 * tolSeq ε₀ δ k + 2 * μ * ‖u_iter (i + 1) - u_iter i‖) := by
  intro i
  set Vᵢ := V_iter (i + 1)
  set w₀ := u_iter i
  set w₁ := u_iter (i + 1)
  have hsplit : rieszRep b l w₁ =
      discreteRieszRep b l Vᵢ w₁ +
        (rieszRep b l w₁ - rieszRep b l w₀) +
        (rieszRep b l w₀ - discreteRieszRep b l Vᵢ w₀) +
        (discreteRieszRep b l Vᵢ w₀ - discreteRieszRep b l Vᵢ w₁) := by
    abel
  have h1 : ‖discreteRieszRep b l Vᵢ w₁‖ ≤ tolSeq ε₀ δ k := h_learn i
  have h2 : ‖rieszRep b l w₁ - rieszRep b l w₀‖ ≤ μ * ‖w₁ - w₀‖ :=
    norm_rieszRep_sub_le hb l w₁ w₀
  have h3 : ‖rieszRep b l w₀ - discreteRieszRep b l Vᵢ w₀‖ ≤ tolSeq ε₀ δ k := by
    rw [← rieszDiscrepancy_def]
    exact h_adapt i
  have h4 : ‖discreteRieszRep b l Vᵢ w₀ - discreteRieszRep b l Vᵢ w₁‖ ≤ μ * ‖w₁ - w₀‖ := by
    rw [norm_sub_rev w₁ w₀]
    exact norm_discreteRieszRep_sub_le hb l Vᵢ w₀ w₁
  have hriesz : ‖rieszRep b l w₁‖ ≤
      2 * tolSeq ε₀ δ k + 2 * μ * ‖w₁ - w₀‖ := by
    calc ‖rieszRep b l w₁‖
        = ‖discreteRieszRep b l Vᵢ w₁ +
            (rieszRep b l w₁ - rieszRep b l w₀) +
            (rieszRep b l w₀ - discreteRieszRep b l Vᵢ w₀) +
            (discreteRieszRep b l Vᵢ w₀ - discreteRieszRep b l Vᵢ w₁)‖ := by
            rw [← hsplit]
      _ ≤ ‖discreteRieszRep b l Vᵢ w₁ +
            (rieszRep b l w₁ - rieszRep b l w₀) +
            (rieszRep b l w₀ - discreteRieszRep b l Vᵢ w₀)‖ +
            ‖discreteRieszRep b l Vᵢ w₀ - discreteRieszRep b l Vᵢ w₁‖ := norm_add_le _ _
      _ ≤ ‖discreteRieszRep b l Vᵢ w₁ + (rieszRep b l w₁ - rieszRep b l w₀)‖ +
            ‖rieszRep b l w₀ - discreteRieszRep b l Vᵢ w₀‖ +
            ‖discreteRieszRep b l Vᵢ w₀ - discreteRieszRep b l Vᵢ w₁‖ := by
            gcongr
            exact norm_add_le _ _
      _ ≤ ‖discreteRieszRep b l Vᵢ w₁‖ + ‖rieszRep b l w₁ - rieszRep b l w₀‖ +
            ‖rieszRep b l w₀ - discreteRieszRep b l Vᵢ w₀‖ +
            ‖discreteRieszRep b l Vᵢ w₀ - discreteRieszRep b l Vᵢ w₁‖ := by
            gcongr
            exact norm_add_le _ _
      _ ≤ tolSeq ε₀ δ k + μ * ‖w₁ - w₀‖ + tolSeq ε₀ δ k + μ * ‖w₁ - w₀‖ := by
            gcongr
      _ = 2 * tolSeq ε₀ δ k + 2 * μ * ‖w₁ - w₀‖ := by ring
  calc ‖exactSolution b hα hnd l - w₁‖
      ≤ (1 / α) * ‖rieszRep b l w₁‖ := (robust_error_bounds hb hα hnd l w₁).2
    _ ≤ (1 / α) * (2 * tolSeq ε₀ δ k + 2 * μ * ‖w₁ - w₀‖) :=
          mul_le_mul_of_nonneg_left hriesz (one_div_nonneg.mpr hα.pos.le)

/-- Proposition ("Error bound for idealized strategy"): if `u_iter i → u_limit` as `i → ∞`
under the ADAPT and LEARN tolerance conditions at outer stage `k`, then
`‖exactSolution b hα hnd l - u_limit‖ ≤ (2 / α) * δ ^ k * ε₀`. -/
theorem idealized_strategy_error_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (ε₀ δ : ℝ) (k : ℕ) (u_iter : ℕ → U) (V_iter : ℕ → Submodule ℝ V)
    [∀ i, (V_iter i).HasOrthogonalProjection]
    (h_adapt : ∀ i, rieszDiscrepancy b l (V_iter (i + 1)) (u_iter i) ≤ tolSeq ε₀ δ k)
    (h_learn : ∀ i, ‖discreteRieszRep b l (V_iter (i + 1)) (u_iter (i + 1))‖ ≤ tolSeq ε₀ δ k)
    {u_limit : U} (h_lim : Filter.Tendsto u_iter Filter.atTop (nhds u_limit)) :
    ‖exactSolution b hα hnd l - u_limit‖ ≤ (2 / α) * δ ^ k * ε₀ := by
  have h_lim_succ : Filter.Tendsto (fun i ↦ u_iter (i + 1)) Filter.atTop (nhds u_limit) :=
    h_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have h_lhs : Filter.Tendsto (fun i ↦ ‖exactSolution b hα hnd l - u_iter (i + 1)‖)
      Filter.atTop (nhds ‖exactSolution b hα hnd l - u_limit‖) :=
    (tendsto_const_nhds.sub h_lim_succ).norm
  have h_diff_norm : Filter.Tendsto (fun i ↦ ‖u_iter (i + 1) - u_iter i‖)
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using (h_lim_succ.sub h_lim).norm
  have h_rhs : Filter.Tendsto
      (fun i ↦ (1 / α) * (2 * tolSeq ε₀ δ k + 2 * μ * ‖u_iter (i + 1) - u_iter i‖))
      Filter.atTop (nhds ((1 / α) * (2 * tolSeq ε₀ δ k + 2 * μ * 0))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul h_diff_norm))
  have h_bound := le_of_tendsto_of_tendsto h_lhs h_rhs
    (Filter.Eventually.of_forall (idealized_step_error_bound hb hα hnd l ε₀ δ k
      u_iter V_iter h_adapt h_learn))
  have heq : (1 / α) * (2 * tolSeq ε₀ δ k + 2 * μ * 0) = (2 / α) * δ ^ k * ε₀ := by
    rw [tolSeq_def]
    ring
  rwa [heq] at h_bound

end IdealizedStrategy

section SequentialStrategy

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Proposition ("Error bound for sequential strategy"): under the ADAPT condition on `u_prev`,
the LEARN condition `Real.sqrt (rvpinnLoss₀ b l V_k u_curr) ≤ tolSeq ε₀ δ k` on `u_curr`, and
monotonicity `rieszDiscrepancy b l V_k u_curr ≤ rieszDiscrepancy b l V_k u_prev`, the error of
`u_curr` satisfies `‖exactSolution b hα hnd l - u_curr‖ ≤ (2 / α) * δ ^ k * ε₀`. -/
theorem sequential_strategy_error_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    (ε₀ δ : ℝ) (k : ℕ) (u_prev u_curr : U)
    (h_adapt : rieszDiscrepancy b l V_k u_prev ≤ tolSeq ε₀ δ k)
    (h_learn : Real.sqrt (rvpinnLoss₀ b l V_k u_curr) ≤ tolSeq ε₀ δ k)
    (h_mono : rieszDiscrepancy b l V_k u_curr ≤ rieszDiscrepancy b l V_k u_prev) :
    ‖exactSolution b hα hnd l - u_curr‖ ≤ (2 / α) * δ ^ k * ε₀ := by
  have hdisc : ‖discreteRieszRep b l V_k u_curr‖ ≤ tolSeq ε₀ δ k := by
    have hsqrt : Real.sqrt (rvpinnLoss₀ b l V_k u_curr) = ‖discreteRieszRep b l V_k u_curr‖ := by
      rw [rvpinnLoss₀_def, Real.sqrt_sq (norm_nonneg _)]
    rwa [hsqrt] at h_learn
  have hη : rieszDiscrepancy b l V_k u_curr ≤ tolSeq ε₀ δ k := h_mono.trans h_adapt
  calc ‖exactSolution b hα hnd l - u_curr‖
      ≤ (1 / α) * (‖discreteRieszRep b l V_k u_curr‖ + rieszDiscrepancy b l V_k u_curr) :=
          error_le_discreteRieszRep_add_rieszDiscrepancy hb hα hnd l V_k u_curr
    _ ≤ (1 / α) * (tolSeq ε₀ δ k + tolSeq ε₀ δ k) :=
          mul_le_mul_of_nonneg_left (add_le_add hdisc hη) (one_div_nonneg.mpr hα.pos.le)
    _ = (2 / α) * δ ^ k * ε₀ := by
          rw [tolSeq_def]
          ring

end SequentialStrategy

section QuasiMinimizerDefs

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Quasi-minimizer predicate `\eqref{minimizer of phi}`: for tolerance `δ_NN > 0`, `u_tilde : U`
is a quasi-minimizer over the parameterized family `net : Θ → U` if
`‖rieszRep b l u_tilde‖ ≤ sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) + δ_NN`. -/
def IsQuasiMinimizer {Θ : Type*} (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (net : Θ → U) (δ_NN : ℝ) (u_tilde : U) : Prop :=
  0 < δ_NN ∧ ‖rieszRep b l u_tilde‖ ≤ sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) + δ_NN

/-- Definitional unfolding of `IsQuasiMinimizer`. -/
lemma isQuasiMinimizer_def {Θ : Type*} (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (net : Θ → U) (δ_NN : ℝ) (u_tilde : U) :
    IsQuasiMinimizer b l net δ_NN u_tilde =
      (0 < δ_NN ∧
        ‖rieszRep b l u_tilde‖ ≤ sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) + δ_NN) := by
  rfl

/-- Equivalence characterization of `IsQuasiMinimizer`. -/
@[simp]
lemma isQuasiMinimizer_iff {Θ : Type*} {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {net : Θ → U} {δ_NN : ℝ} {u_tilde : U} :
    IsQuasiMinimizer b l net δ_NN u_tilde ↔
      0 < δ_NN ∧
        ‖rieszRep b l u_tilde‖ ≤ sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) + δ_NN := by
  rfl

end QuasiMinimizerDefs

section QuasiMinimizerError

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Theorem `\ref{Thm: norm of nn error}`: distance between a quasi-minimizer `u_tilde` and the
`k`-th sequential adaptive iterate `u_curr` is bounded by best approximation error, quasi-minimizer
slack `δ_NN`, and discretization-optimization tolerance `2 * δ ^ k * ε₀`. -/
theorem quasiMinimizer_sub_sequential_iterate_norm_le {Θ : Type*} [Nonempty Θ]
    {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (net : Θ → U) (δ_NN : ℝ) (u_tilde : U)
    (hqm : IsQuasiMinimizer b l net δ_NN u_tilde)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    (ε₀ δ : ℝ) (k : ℕ) (u_prev u_curr : U)
    (h_adapt : rieszDiscrepancy b l V_k u_prev ≤ tolSeq ε₀ δ k)
    (h_learn : Real.sqrt (rvpinnLoss₀ b l V_k u_curr) ≤ tolSeq ε₀ δ k)
    (h_mono : rieszDiscrepancy b l V_k u_curr ≤ rieszDiscrepancy b l V_k u_prev) :
    ‖u_tilde - u_curr‖ ≤
      (1 / α) * (μ * sInf (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖) +
        δ_NN + 2 * δ ^ k * ε₀) := by
  have h_infsup : ‖u_tilde - u_curr‖ ≤
      (1 / α) * ‖rieszRep b l u_tilde - rieszRep b l u_curr‖ := by
    have hnorm_eq : ‖rieszRep b l u_tilde - rieszRep b l u_curr‖ =
        ‖b (u_tilde - u_curr)‖ := by
      rw [norm_rieszRep_sub_eq b l u_tilde u_curr, ← neg_sub u_tilde u_curr, map_neg, norm_neg]
    rw [one_div, le_inv_mul_iff₀ hα.pos, hnorm_eq]
    exact hα.mul_norm_le (u_tilde - u_curr)
  have hdisc : ‖discreteRieszRep b l V_k u_curr‖ ≤ tolSeq ε₀ δ k := by
    have hsqrt : Real.sqrt (rvpinnLoss₀ b l V_k u_curr) = ‖discreteRieszRep b l V_k u_curr‖ := by
      rw [rvpinnLoss₀_def, Real.sqrt_sq (norm_nonneg _)]
    rwa [hsqrt] at h_learn
  have hη : rieszDiscrepancy b l V_k u_curr ≤ tolSeq ε₀ δ k := h_mono.trans h_adapt
  have h_tri : ‖rieszRep b l u_tilde - rieszRep b l u_curr‖ ≤
      ‖rieszRep b l u_tilde‖ + rieszDiscrepancy b l V_k u_curr +
        ‖discreteRieszRep b l V_k u_curr‖ := by
    rw [rieszDiscrepancy_def]
    have h_id : rieszRep b l u_tilde - rieszRep b l u_curr =
        rieszRep b l u_tilde - (rieszRep b l u_curr - discreteRieszRep b l V_k u_curr) -
          discreteRieszRep b l V_k u_curr := by
      abel
    calc ‖rieszRep b l u_tilde - rieszRep b l u_curr‖
        = ‖rieszRep b l u_tilde - (rieszRep b l u_curr - discreteRieszRep b l V_k u_curr) -
            discreteRieszRep b l V_k u_curr‖ := by rw [← h_id]
      _ ≤ ‖rieszRep b l u_tilde - (rieszRep b l u_curr - discreteRieszRep b l V_k u_curr)‖ +
            ‖discreteRieszRep b l V_k u_curr‖ := norm_sub_le _ _
      _ ≤ ‖rieszRep b l u_tilde‖ + ‖rieszRep b l u_curr - discreteRieszRep b l V_k u_curr‖ +
            ‖discreteRieszRep b l V_k u_curr‖ := by
            gcongr
            exact norm_sub_le _ _
  have h_sInf : sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) ≤
      μ * sInf (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖) := by
    have hbdd : BddBelow (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) :=
      ⟨0, by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _⟩
    have hne : (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖).Nonempty :=
      Set.range_nonempty _
    have hdiv : (1 / μ) * sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) ≤
        sInf (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖) := by
      refine le_csInf hne ?_
      rintro _ ⟨θ, rfl⟩
      calc (1 / μ) * sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖)
          ≤ (1 / μ) * ‖rieszRep b l (net θ)‖ :=
              mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨θ, rfl⟩) (one_div_nonneg.mpr hb.pos.le)
        _ ≤ ‖exactSolution b hα hnd l - net θ‖ := (robust_error_bounds hb hα hnd l (net θ)).1
    rwa [one_div, inv_mul_le_iff₀ hb.pos] at hdiv
  have h_riesz_le : ‖rieszRep b l u_tilde - rieszRep b l u_curr‖ ≤
      μ * sInf (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖) +
        δ_NN + 2 * δ ^ k * ε₀ := by
    calc ‖rieszRep b l u_tilde - rieszRep b l u_curr‖
        ≤ ‖rieszRep b l u_tilde‖ + rieszDiscrepancy b l V_k u_curr +
            ‖discreteRieszRep b l V_k u_curr‖ := h_tri
      _ ≤ (sInf (Set.range fun θ ↦ ‖rieszRep b l (net θ)‖) + δ_NN) +
            tolSeq ε₀ δ k + tolSeq ε₀ δ k := by
            gcongr
            exact hqm.2
      _ ≤ (μ * sInf (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖) + δ_NN) +
            tolSeq ε₀ δ k + tolSeq ε₀ δ k := by
            gcongr
      _ = μ * sInf (Set.range fun θ ↦ ‖exactSolution b hα hnd l - net θ‖) +
            δ_NN + 2 * δ ^ k * ε₀ := by
            rw [tolSeq_def]
            ring
  exact h_infsup.trans (mul_le_mul_of_nonneg_left h_riesz_le (one_div_nonneg.mpr hα.pos.le))

end QuasiMinimizerError

section RefinementIndicator

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Global two-level refinement indicator
`ι_k(𝒯_k; w) := ‖discreteRieszRep b l Vhat_k w - discreteRieszRep b l V_k w‖` comparing the
discrete Riesz representatives on a coarse space `V_k` and an enriched space `Vhat_k`. -/
def twoLevelGlobalIndicator (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] (w : U) : ℝ :=
  ‖discreteRieszRep b l Vhat_k w - discreteRieszRep b l V_k w‖

/-- Definitional unfolding of `twoLevelGlobalIndicator`. -/
lemma twoLevelGlobalIndicator_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] (w : U) :
    twoLevelGlobalIndicator b l V_k Vhat_k w =
      ‖discreteRieszRep b l Vhat_k w - discreteRieszRep b l V_k w‖ := by rfl

/-- The global two-level indicator `twoLevelGlobalIndicator b l V_k Vhat_k w` is nonnegative. -/
theorem twoLevelGlobalIndicator_nonneg (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] (w : U) :
    0 ≤ twoLevelGlobalIndicator b l V_k Vhat_k w := by
  rw [twoLevelGlobalIndicator_def]
  exact norm_nonneg _

/-- Elementwise square-root decomposition `\eqref{Eq: global estimator}`: when
`twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 = ∑ T ∈ 𝒯_k, localSq T`, the global indicator
equals `Real.sqrt (∑ T ∈ 𝒯_k, localSq T)`. -/
theorem twoLevelGlobalIndicator_eq_sqrt_sum {ι : Type*} (𝒯_k : Finset ι)
    (localSq : ι → ℝ) (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] (w : U)
    (hdecomp : twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 = ∑ T ∈ 𝒯_k, localSq T) :
    twoLevelGlobalIndicator b l V_k Vhat_k w = Real.sqrt (∑ T ∈ 𝒯_k, localSq T) := by
  rw [← hdecomp, Real.sqrt_sq (twoLevelGlobalIndicator_nonneg b l V_k Vhat_k w)]

/-- Saturation assumption for nested test spaces `V_k ≤ Vhat_k`: there exists `0 ≤ β < 1` such
that `rieszDiscrepancy b l Vhat_k w ≤ β * rieszDiscrepancy b l V_k w`. -/
def SatisfiesSaturation (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] (β : ℝ) (w : U) : Prop :=
  0 ≤ β ∧ β < 1 ∧ rieszDiscrepancy b l Vhat_k w ≤ β * rieszDiscrepancy b l V_k w

/-- Definitional unfolding of `SatisfiesSaturation`. -/
lemma satisfiesSaturation_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] (β : ℝ) (w : U) :
    SatisfiesSaturation b l V_k Vhat_k β w =
      (0 ≤ β ∧ β < 1 ∧ rieszDiscrepancy b l Vhat_k w ≤ β * rieszDiscrepancy b l V_k w) := by
  rfl

/-- Equivalence characterization of `SatisfiesSaturation`. -/
@[simp]
lemma satisfiesSaturation_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {V_k Vhat_k : Submodule ℝ V}
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection] {β : ℝ} {w : U} :
    SatisfiesSaturation b l V_k Vhat_k β w ↔
      0 ≤ β ∧ β < 1 ∧ rieszDiscrepancy b l Vhat_k w ≤ β * rieszDiscrepancy b l V_k w := by
  rfl

/-- Pythagorean identity for nested test subspaces `V_k ≤ Vhat_k`:
`rieszDiscrepancy b l V_k w ^ 2 =
  rieszDiscrepancy b l Vhat_k w ^ 2 + twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2`. -/
theorem rieszDiscrepancy_sq_eq_add_twoLevelGlobalIndicator_sq
    (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection]
    (hsub : V_k ≤ Vhat_k) (w : U) :
    rieszDiscrepancy b l V_k w ^ 2 =
      rieszDiscrepancy b l Vhat_k w ^ 2 + twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 := by
  have hmem : discreteRieszRep b l Vhat_k w - discreteRieszRep b l V_k w ∈ Vhat_k :=
    Vhat_k.sub_mem (discreteRieszRep_mem b l Vhat_k w)
      (hsub (discreteRieszRep_mem b l V_k w))
  have horth : ⟪rieszRep b l w - discreteRieszRep b l Vhat_k w,
      discreteRieszRep b l Vhat_k w - discreteRieszRep b l V_k w⟫_ℝ = 0 :=
    inner_rieszRep_sub_discreteRieszRep_eq_zero b l Vhat_k w hmem
  have hdecomp : rieszRep b l w - discreteRieszRep b l V_k w =
      (rieszRep b l w - discreteRieszRep b l Vhat_k w) +
        (discreteRieszRep b l Vhat_k w - discreteRieszRep b l V_k w) := by
    abel
  rw [rieszDiscrepancy_def, rieszDiscrepancy_def, twoLevelGlobalIndicator_def, hdecomp,
    norm_add_sq_real, horth]
  ring

/-- Theorem ("Equivalence of the two-level indicator"): for nested test subspaces `V_k ≤ Vhat_k`
satisfying `SatisfiesSaturation b l V_k Vhat_k β w`, the global two-level indicator satisfies
`twoLevelGlobalIndicator b l V_k Vhat_k w ≤ rieszDiscrepancy b l V_k w` (efficiency) and
`rieszDiscrepancy b l V_k w ≤`
`(1 / Real.sqrt (1 - β ^ 2)) * twoLevelGlobalIndicator b l V_k Vhat_k w` (reliability). -/
theorem twoLevelIndicator_equivalence (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k Vhat_k : Submodule ℝ V)
    [V_k.HasOrthogonalProjection] [Vhat_k.HasOrthogonalProjection]
    (hsub : V_k ≤ Vhat_k) {β : ℝ} {w : U}
    (hsat : SatisfiesSaturation b l V_k Vhat_k β w) :
    twoLevelGlobalIndicator b l V_k Vhat_k w ≤ rieszDiscrepancy b l V_k w ∧
      rieszDiscrepancy b l V_k w ≤
        (1 / Real.sqrt (1 - β ^ 2)) * twoLevelGlobalIndicator b l V_k Vhat_k w := by
  have hpyth := rieszDiscrepancy_sq_eq_add_twoLevelGlobalIndicator_sq b l V_k Vhat_k hsub w
  have hι_nn := twoLevelGlobalIndicator_nonneg b l V_k Vhat_k w
  have hη_nn := rieszDiscrepancy_nonneg b l V_k w
  have hηhat_nn := rieszDiscrepancy_nonneg b l Vhat_k w
  refine ⟨?_, ?_⟩
  · have hsq : twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 ≤
        rieszDiscrepancy b l V_k w ^ 2 := by
      have hnonneg : 0 ≤ rieszDiscrepancy b l Vhat_k w ^ 2 := sq_nonneg _
      linarith
    nlinarith
  · obtain ⟨hβ0, hβ1, hsat_le⟩ := hsat
    have hsq_hat : rieszDiscrepancy b l Vhat_k w ^ 2 ≤
        β ^ 2 * rieszDiscrepancy b l V_k w ^ 2 := by
      have hmul : rieszDiscrepancy b l Vhat_k w ^ 2 ≤
          (β * rieszDiscrepancy b l V_k w) ^ 2 := by
        nlinarith
      linarith [show (β * rieszDiscrepancy b l V_k w) ^ 2 =
        β ^ 2 * rieszDiscrepancy b l V_k w ^ 2 by ring]
    have h1mβ : 0 < 1 - β ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr h1mβ
    have hsqrt_sq : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt h1mβ.le
    have hrel_sq : (Real.sqrt (1 - β ^ 2) * rieszDiscrepancy b l V_k w) ^ 2 ≤
        twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 := by
      have hlin : (1 - β ^ 2) * rieszDiscrepancy b l V_k w ^ 2 ≤
          twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 := by
        linarith
      calc (Real.sqrt (1 - β ^ 2) * rieszDiscrepancy b l V_k w) ^ 2
          = Real.sqrt (1 - β ^ 2) ^ 2 * rieszDiscrepancy b l V_k w ^ 2 := by ring
        _ = (1 - β ^ 2) * rieszDiscrepancy b l V_k w ^ 2 := by rw [hsqrt_sq]
        _ ≤ twoLevelGlobalIndicator b l V_k Vhat_k w ^ 2 := hlin
    have hrel_prod : Real.sqrt (1 - β ^ 2) * rieszDiscrepancy b l V_k w ≤
        twoLevelGlobalIndicator b l V_k Vhat_k w := by
      have hprod_nn : 0 ≤ Real.sqrt (1 - β ^ 2) * rieszDiscrepancy b l V_k w :=
        mul_nonneg hsqrt_pos.le hη_nn
      nlinarith
    rwa [one_div, le_inv_mul_iff₀ hsqrt_pos]

end RefinementIndicator

section Witness

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 3)` with nested subspaces
`V_k = span {e₀} ≤ Vhat_k = span {e₀, e₁}` verifying `SatisfiesSaturation` with `β = 1 / 2` and
strict positivity of both `twoLevelGlobalIndicator` and `rieszDiscrepancy`. -/
theorem exists_nondegenerate_two_level_indicator_witness :
    ∃ (b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (l : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
      (V_k Vhat_k : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (_ : V_k.HasOrthogonalProjection)
      (_ : Vhat_k.HasOrthogonalProjection)
      (w : EuclideanSpace ℝ (Fin 3)),
      V_k = Submodule.span ℝ {EuclideanSpace.single 0 1} ∧
      Vhat_k = Submodule.span ℝ {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} ∧
      V_k ≤ Vhat_k ∧
      SatisfiesSaturation b l V_k Vhat_k (1 / 2) w ∧
      0 < twoLevelGlobalIndicator b l V_k Vhat_k w ∧
      0 < rieszDiscrepancy b l V_k w := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let e₂ : E := EuclideanSpace.single 2 1
  let y : E := e₀ + (2 : ℝ) • e₁ + e₂
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let l : StrongDual ℝ E := InnerProductSpace.toDual ℝ E y
  let V_k : Submodule ℝ E := Submodule.span ℝ {e₀}
  let Vhat_k : Submodule ℝ E := Submodule.span ℝ {e₀, e₁}
  have hsub : V_k ≤ Vhat_k := Submodule.span_mono (by simp)
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [PiLp.inner_apply]; simp [e₀]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply]; simp [e₁]
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [PiLp.inner_apply]; simp [e₂]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [e₀, e₁]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have h02 : ⟪e₀, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [e₀, e₂]
  have h20 : ⟪e₂, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h02]
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [e₁, e₂]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have hres0 : ∀ v : E, residual b l 0 v = ⟪y, v⟫_ℝ := by
    intro v
    have hl : l v = ⟪y, v⟫_ℝ := rfl
    have hb : b 0 v = ⟪(0 : E), v⟫_ℝ := rfl
    rw [residual_apply, hl, hb, inner_zero_left, sub_zero]
  have hriesz : rieszRep b l 0 = y :=
    (eq_rieszRep b l 0 fun v ↦ (hres0 v).symm).symm
  have hdisc_k : discreteRieszRep b l V_k 0 = e₀ := by
    refine (eq_discreteRieszRep b l V_k 0 (Submodule.subset_span (Set.mem_singleton e₀))
      fun v hv ↦ ?_).symm
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hv
    rw [hres0, inner_smul_right, inner_smul_right]
    simp only [y, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      h00, h10, h20]
    ring
  have hdisc_hat : discreteRieszRep b l Vhat_k 0 = e₀ + (2 : ℝ) • e₁ := by
    have hmem : e₀ + (2 : ℝ) • e₁ ∈ Vhat_k :=
      Vhat_k.add_mem (Submodule.subset_span (by simp))
        (Vhat_k.smul_mem _ (Submodule.subset_span (by simp)))
    refine (eq_discreteRieszRep b l Vhat_k 0 hmem fun v hv ↦ ?_).symm
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, c, rfl⟩ := hv
    rw [hres0]
    simp only [y, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h00, h01, h10, h11, h20, h21]
    ring
  have hn1 : ‖e₁‖ = 1 := by
    nlinarith [real_inner_self_eq_norm_sq e₁, norm_nonneg e₁]
  have hn2 : ‖e₂‖ = 1 := by
    nlinarith [real_inner_self_eq_norm_sq e₂, norm_nonneg e₂]
  have hι_eq : twoLevelGlobalIndicator b l V_k Vhat_k 0 = 2 := by
    rw [twoLevelGlobalIndicator_def, hdisc_hat, hdisc_k, add_sub_cancel_left,
      norm_smul, Real.norm_ofNat, hn1, mul_one]
  have hηhat_eq : rieszDiscrepancy b l Vhat_k 0 = 1 := by
    have hdiff : y - (e₀ + (2 : ℝ) • e₁) = e₂ := by
      dsimp only [y]
      abel
    rw [rieszDiscrepancy_def, hriesz, hdisc_hat, hdiff, hn2]
  have hη_sq : rieszDiscrepancy b l V_k 0 ^ 2 = 5 := by
    have hdiff : y - e₀ = (2 : ℝ) • e₁ + e₂ := by
      dsimp only [y]
      abel
    rw [rieszDiscrepancy_def, hriesz, hdisc_k, hdiff, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h11, h12, h21, h22]
    norm_num
  have hη_eq : rieszDiscrepancy b l V_k 0 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (rieszDiscrepancy_nonneg b l V_k 0), hη_sq]
  have hη_pos : 0 < rieszDiscrepancy b l V_k 0 := by
    rw [hη_eq]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hsat : SatisfiesSaturation b l V_k Vhat_k (1 / 2) 0 := by
    rw [satisfiesSaturation_iff, hηhat_eq, hη_eq]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have h2_le : (2 : ℝ) ≤ Real.sqrt 5 := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine ⟨b, l, V_k, Vhat_k, inferInstance, inferInstance, 0, rfl, rfl, hsub, hsat, ?_, hη_pos⟩
  rw [hι_eq]
  norm_num

end Witness

end Papers.arxiv_2606_20972
