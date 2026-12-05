module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_18342.Defs

import Papers.arxiv_2609_18342.MainTheorem

/-!
# Oracle Error Models and Generalizations of the Robust Perceptron Cycling Theorem

Formalization of Appendix C (oracle error models) and the two direct generalizations in Section 5
(sublinear score perturbations and finite update sets in real Hilbert spaces) of Tobias Harks,
*A Robust Perceptron Cycling Theorem and Applications* (`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».combinedOracleError`,
  `Papers.«arxiv-2609.18342».IsImperfectOracleTrajectory`,
  `Papers.«arxiv-2609.18342».isApproxTrajectory_of_imperfect_oracle_clm`,
  `Papers.«arxiv-2609.18342».isApproxTrajectory_of_imperfect_oracle`,
  `Papers.«arxiv-2609.18342».isApproxTrajectory_of_quantized_scores`,
  `Papers.«arxiv-2609.18342».isApproxTrajectory_of_delayed_state`,
  `Papers.«arxiv-2609.18342».isApproxTrajectory_of_perturbed_state`,
  `Papers.«arxiv-2609.18342».imperfect_oracle_bounds_of_hasCyclingBound`,
  `Papers.«arxiv-2609.18342».exists_imperfect_oracle_bounds`:
  Appendix C combined imperfect-oracle reduction, its three displayed specializations, and the
  resulting Theorem 1 state bound and unit-weight Corollary 2 `O(T⁻¹)` average-update bound.
* `Papers.«arxiv-2609.18342».locallyBounded_iff_isBounded_image_closedBall`,
  `Papers.«arxiv-2609.18342».exists_norm_le_add_mul_of_sublinear`,
  `Papers.«arxiv-2609.18342».score_le_of_add_perturbation`,
  `Papers.«arxiv-2609.18342».isApproxTrajectorySegment_of_perturbed_score`,
  `Papers.«arxiv-2609.18342».exists_cycling_bound_of_sublinear_perturbation`,
  `Papers.«arxiv-2609.18342».exists_cycling_bound_of_sublinear_perturbation_ciSup`:
  Section 5 Generalization 1 for scores `F(z) = A z + r(z)` with locally bounded sublinear `r`.
* `Papers.«arxiv-2609.18342».spanLiftFinset`,
  `Papers.«arxiv-2609.18342».subspaceProjectedOperator`,
  `Papers.«arxiv-2609.18342».isApproxTrajectory_orthogonalProjection_span`,
  `Papers.«arxiv-2609.18342».exists_hasCyclingBound_hilbert`,
  `Papers.«arxiv-2609.18342».hilbert_robust_perceptron_cycling`,
  `Papers.«arxiv-2609.18342».hilbert_robust_perceptron_cycling_ciSup`:
  Section 5 Generalization 2 for finite update sets in real Hilbert spaces.

## Source correspondence

Formalized from `arXiv:2609.18342v2`:
* Appendix C (`\label{app:oracle-errors}`, `\label{prop:robustness-mechanisms}`,
  `\label{eq:combined-oracle-error}`): `combinedOracleError`, `IsImperfectOracleTrajectory`,
  `isApproxTrajectory_of_imperfect_oracle`, `isApproxTrajectory_of_quantized_scores`,
  `isApproxTrajectory_of_delayed_state`, `isApproxTrajectory_of_perturbed_state`,
  `exists_imperfect_oracle_bounds`.
* Section 5 (`\label{sec:limitations}`, *Sublinear perturbations of the score*):
  `exists_norm_le_add_mul_of_sublinear`, `exists_cycling_bound_of_sublinear_perturbation`,
  `exists_cycling_bound_of_sublinear_perturbation_ciSup`.
* Section 5 (`\label{sec:limitations}`, *Finite update sets in Hilbert spaces*):
  `spanLiftFinset`, `subspaceProjectedOperator`, `isApproxTrajectory_orthogonalProjection_span`,
  `exists_hasCyclingBound_hilbert`, `hilbert_robust_perceptron_cycling`,
  `hilbert_robust_perceptron_cycling_ciSup`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_18342

/-! ### Appendix C: Oracle error models -/

section OracleErrorModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Combined additive error tolerance `B = η + 2ε + 2‖A‖ R_U (τ R_U + ν)` arising from bounded
delay `τ`, score accuracy error `ε`, minimization tolerance `η`, and state perturbation bound `ν`
(`\label{eq:combined-oracle-error}`). -/
noncomputable def combinedOracleError [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E)
    (τ : ℕ) (ε η ν : ℝ) : ℝ :=
  η + 2 * ε +
    2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ((τ : ℝ) * maxNormFinset U + ν)

theorem combinedOracleError_def [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E)
    (τ : ℕ) (ε η ν : ℝ) :
    combinedOracleError U A τ ε η ν =
      η + 2 * ε +
        2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ((τ : ℝ) * maxNormFinset U + ν) := by
  unfold combinedOracleError; rfl

@[simp, grind =] theorem combinedOracleError_apply [FiniteDimensional ℝ E] (U : Finset E)
    (A : E →ₗ[ℝ] E) (τ : ℕ) (ε η ν : ℝ) :
    combinedOracleError U A τ ε η ν =
      η + 2 * ε +
        2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ((τ : ℝ) * maxNormFinset U + ν) := by
  unfold combinedOracleError; rfl

/-- `combinedOracleError` is nonnegative whenever `ε, η, ν ≥ 0`. -/
theorem combinedOracleError_nonneg [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E)
    (τ : ℕ) {ε η ν : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hν : 0 ≤ ν) :
    0 ≤ combinedOracleError U A τ ε η ν := by
  rw [combinedOracleError_def]
  have hRU : 0 ≤ maxNormFinset U := maxNormFinset_nonneg U
  have hA : 0 ≤ ‖A.toContinuousLinearMap‖ := norm_nonneg _
  positivity

/-- A `U`-valued trajectory driven by an imperfect score oracle with delay bound `τ`, score error
`ε`, minimization tolerance `η`, and state perturbation bound `ν`
(`\label{prop:robustness-mechanisms}`). -/
def IsImperfectOracleTrajectory (U : Finset E) (A : E →ₗ[ℝ] E) (τ : ℕ) (ε η ν : ℝ)
    (z u : ℕ → E) : Prop :=
  IsPerceptronTrajectory U z u ∧
    ∀ k : ℕ, ∃ (τk : ℕ) (nk : E) (ℓk : E → ℝ),
      τk ≤ min τ k ∧ ‖nk‖ ≤ ν ∧
      (∀ v ∈ U, |ℓk v - ⟪A (z (k - τk) + nk), v⟫_ℝ| ≤ ε) ∧
      (∀ v ∈ U, ℓk (u k) ≤ ℓk v + η)

theorem isImperfectOracleTrajectory_def (U : Finset E) (A : E →ₗ[ℝ] E) (τ : ℕ) (ε η ν : ℝ)
    (z u : ℕ → E) :
    IsImperfectOracleTrajectory U A τ ε η ν z u =
      (IsPerceptronTrajectory U z u ∧
        ∀ k : ℕ, ∃ (τk : ℕ) (nk : E) (ℓk : E → ℝ),
          τk ≤ min τ k ∧ ‖nk‖ ≤ ν ∧
          (∀ v ∈ U, |ℓk v - ⟪A (z (k - τk) + nk), v⟫_ℝ| ≤ ε) ∧
          (∀ v ∈ U, ℓk (u k) ≤ ℓk v + η)) := by
  unfold IsImperfectOracleTrajectory; rfl

@[simp, grind =] theorem isImperfectOracleTrajectory_iff (U : Finset E) (A : E →ₗ[ℝ] E)
    (τ : ℕ) (ε η ν : ℝ) (z u : ℕ → E) :
    IsImperfectOracleTrajectory U A τ ε η ν z u ↔
      IsPerceptronTrajectory U z u ∧
        ∀ k : ℕ, ∃ (τk : ℕ) (nk : E) (ℓk : E → ℝ),
          τk ≤ min τ k ∧ ‖nk‖ ≤ ν ∧
          (∀ v ∈ U, |ℓk v - ⟪A (z (k - τk) + nk), v⟫_ℝ| ≤ ε) ∧
          (∀ v ∈ U, ℓk (u k) ≤ ℓk v + η) := by
  unfold IsImperfectOracleTrajectory; rfl

/-- Construct `IsImperfectOracleTrajectory` from explicit delay, perturbation, and score
sequences. -/
theorem IsImperfectOracleTrajectory.of_sequences {U : Finset E} {A : E →ₗ[ℝ] E} {τ : ℕ}
    {ε η ν : ℝ} {z u : ℕ → E} (htraj : IsPerceptronTrajectory U z u)
    {τk : ℕ → ℕ} {n : ℕ → E} {ℓ : ℕ → E → ℝ}
    (hτ : ∀ k : ℕ, τk k ≤ min τ k) (hn : ∀ k : ℕ, ‖n k‖ ≤ ν)
    (hscore : ∀ k : ℕ, ∀ v ∈ U, |ℓ k v - ⟪A (z (k - τk k) + n k), v⟫_ℝ| ≤ ε)
    (hopt : ∀ k : ℕ, ∀ v ∈ U, ℓ k (u k) ≤ ℓ k v + η) :
    IsImperfectOracleTrajectory U A τ ε η ν z u :=
  (isImperfectOracleTrajectory_iff U A τ ε η ν z u).mpr
    ⟨htraj, fun k ↦ ⟨τk k, n k, ℓ k, hτ k, hn k, hscore k, hopt k⟩⟩

/-- Construct `IsImperfectOracleTrajectory` from the `Finset.sup'`/`Finset.inf'` score-error
and approximate-minimization inequalities as displayed in `\label{prop:robustness-mechanisms}`. -/
theorem IsImperfectOracleTrajectory.of_sup'_inf' {U : Finset E} (hU : U.Nonempty)
    {A : E →ₗ[ℝ] E} {τ : ℕ} {ε η ν : ℝ} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {τk : ℕ → ℕ} {n : ℕ → E} {ℓ : ℕ → E → ℝ}
    (hτ : ∀ k : ℕ, τk k ≤ min τ k) (hn : ∀ k : ℕ, ‖n k‖ ≤ ν)
    (hscore : ∀ k : ℕ, U.sup' hU (fun v ↦ |ℓ k v - ⟪A (z (k - τk k) + n k), v⟫_ℝ|) ≤ ε)
    (hopt : ∀ k : ℕ, ℓ k (u k) ≤ U.inf' hU (ℓ k) + η) :
    IsImperfectOracleTrajectory U A τ ε η ν z u :=
  IsImperfectOracleTrajectory.of_sequences htraj hτ hn
    (fun k v hv ↦ (Finset.sup'_le_iff hU _).mp (hscore k) v hv)
    (fun k v hv ↦ by linarith [hopt k, Finset.inf'_le (ℓ k) hv])

/-- Bounded-operator version of Appendix C (`\label{prop:robustness-mechanisms}`): works on any
real inner product space without `[FiniteDimensional ℝ E]`. -/
theorem isApproxTrajectory_of_imperfect_oracle_clm {U : Finset E} {A : E →L[ℝ] E} {τ : ℕ}
    {ε η ν : ℝ} {z u : ℕ → E}
    (h : IsImperfectOracleTrajectory U A.toLinearMap τ ε η ν z u) :
    IsApproxTrajectory U A.toLinearMap
      (η + 2 * ε + 2 * ‖A‖ * maxNormFinset U * ((τ : ℝ) * maxNormFinset U + ν)) z u := by
  rcases (isImperfectOracleTrajectory_iff U A.toLinearMap τ ε η ν z u).mp h with ⟨htraj, horacle⟩
  rw [isApproxTrajectory_iff_forall_mem ⟨u 0, htraj.mem 0⟩]
  refine ⟨htraj, fun k v hv ↦ ?_⟩
  rcases horacle k with ⟨τk, nk, ℓk, hτk, hnk, hscore, hopt⟩
  let zt : E := z (k - τk) + nk
  let R_U : ℝ := maxNormFinset U
  have hRU_nonneg : 0 ≤ R_U := maxNormFinset_nonneg U
  have hzt_opt : ⟪A zt, u k - v⟫_ℝ ≤ η + 2 * ε := by
    have h1 := abs_le.mp (hscore (u k) (htraj.mem k))
    have h2 := abs_le.mp (hscore v hv)
    change -ε ≤ ℓk (u k) - ⟪A zt, u k⟫_ℝ ∧ ℓk (u k) - ⟪A zt, u k⟫_ℝ ≤ ε at h1
    change -ε ≤ ℓk v - ⟪A zt, v⟫_ℝ ∧ ℓk v - ⟪A zt, v⟫_ℝ ≤ ε at h2
    rw [inner_sub_right]; linarith [hopt v hv]
  have hdelay : ‖z k - z (k - τk)‖ ≤ (τ : ℝ) * R_U := by
    have hstep := htraj.norm_sub_le_mul_maxNormFinset (Nat.sub_le k τk)
    have hsub_cast : (k : ℝ) - ((k - τk : ℕ) : ℝ) = (τk : ℝ) := by
      rw [Nat.cast_sub (hτk.trans (min_le_right τ k))]; ring
    rw [hsub_cast] at hstep
    exact hstep.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hτk.trans (min_le_left τ k))) hRU_nonneg)
  have hstate : ‖z k - zt‖ ≤ (τ : ℝ) * R_U + ν := by
    have hrew : z k - zt = (z k - z (k - τk)) - nk := by
      dsimp [zt]; exact sub_add_eq_sub_sub (z k) (z (k - τk)) nk
    rw [hrew]; exact (norm_sub_le _ _).trans (add_le_add hdelay hnk)
  have hinc : ‖u k - v‖ ≤ 2 * R_U :=
    (norm_sub_le _ _).trans
      (by linarith [norm_le_maxNormFinset (htraj.mem k), norm_le_maxNormFinset hv])
  have hcs : ⟪A (z k - zt), u k - v⟫_ℝ ≤ 2 * ‖A‖ * R_U * ((τ : ℝ) * R_U + ν) := by
    calc
      ⟪A (z k - zt), u k - v⟫_ℝ ≤ |⟪A (z k - zt), u k - v⟫_ℝ| := le_abs_self _
      _ ≤ ‖A (z k - zt)‖ * ‖u k - v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖z k - zt‖) * (2 * R_U) := mul_le_mul (A.le_opNorm _) hinc (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖A‖ * ((τ : ℝ) * R_U + ν)) * (2 * R_U) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstate (norm_nonneg _))
          (by linarith)
      _ = 2 * ‖A‖ * R_U * ((τ : ℝ) * R_U + ν) := by ring
  have hsplit : ⟪A.toLinearMap (z k), u k⟫_ℝ - ⟪A.toLinearMap (z k), v⟫_ℝ =
      ⟪A zt, u k - v⟫_ℝ + ⟪A (z k - zt), u k - v⟫_ℝ := by
    change ⟪A (z k), u k⟫_ℝ - ⟪A (z k), v⟫_ℝ = _
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  linarith

/-- Finite-dimensional `IsImperfectOracleTrajectory` reduction to `IsApproxTrajectory` with error
`combinedOracleError U A τ ε η ν` (`\label{prop:robustness-mechanisms}`). -/
theorem IsImperfectOracleTrajectory.isApproxTrajectory [FiniteDimensional ℝ E] {U : Finset E}
    {A : E →ₗ[ℝ] E} {τ : ℕ} {ε η ν : ℝ} {z u : ℕ → E}
    (h : IsImperfectOracleTrajectory U A τ ε η ν z u) :
    IsApproxTrajectory U A (combinedOracleError U A τ ε η ν) z u := by
  have hA_eq : A.toContinuousLinearMap.toLinearMap = A := by ext x; rfl
  rw [← hA_eq] at h ⊢
  simpa only [combinedOracleError_apply, hA_eq] using
    isApproxTrajectory_of_imperfect_oracle_clm (A := A.toContinuousLinearMap) h

/-- **Proposition (Combined oracle imperfections, Appendix C,
`\label{prop:robustness-mechanisms}`):** under delay bound `τ`, state perturbations `‖n k‖ ≤ ν`,
score accuracy `ε`, and `η`-optimal selection, `(z, u)` is a `B`-approximate trajectory with
`B = η + 2ε + 2‖A‖ R_U (τ R_U + ν)` (`\label{eq:combined-oracle-error}`). -/
theorem isApproxTrajectory_of_imperfect_oracle [FiniteDimensional ℝ E] {U : Finset E}
    {A : E →ₗ[ℝ] E} {τ : ℕ} {ε η ν : ℝ} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {τk : ℕ → ℕ} {n : ℕ → E} {ℓ : ℕ → E → ℝ}
    (hτ : ∀ k : ℕ, τk k ≤ min τ k) (hn : ∀ k : ℕ, ‖n k‖ ≤ ν)
    (hscore : ∀ k : ℕ, ∀ v ∈ U, |ℓ k v - ⟪A (z (k - τk k) + n k), v⟫_ℝ| ≤ ε)
    (hopt : ∀ k : ℕ, ∀ v ∈ U, ℓ k (u k) ≤ ℓ k v + η) :
    IsApproxTrajectory U A
      (η + 2 * ε +
        2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ((τ : ℝ) * maxNormFinset U + ν))
      z u :=
  (IsImperfectOracleTrajectory.of_sequences htraj hτ hn hscore hopt).isApproxTrajectory

/-- **Appendix C, Special Case 1 (Inaccurate or quantized scores at the current state):**
`τ = 0` and `ν = 0` yield a `(η + 2ε)`-approximate trajectory (holding on any real inner product
space). -/
theorem isApproxTrajectory_of_quantized_scores {U : Finset E} {A : E →ₗ[ℝ] E} {ε η : ℝ}
    {z u : ℕ → E} (htraj : IsPerceptronTrajectory U z u) {ℓ : ℕ → E → ℝ}
    (hscore : ∀ k : ℕ, ∀ v ∈ U, |ℓ k v - ⟪A (z k), v⟫_ℝ| ≤ ε)
    (hopt : ∀ k : ℕ, ∀ v ∈ U, ℓ k (u k) ≤ ℓ k v + η) :
    IsApproxTrajectory U A (η + 2 * ε) z u := by
  rw [isApproxTrajectory_iff_forall_mem ⟨u 0, htraj.mem 0⟩]
  refine ⟨htraj, fun k v hv ↦ ?_⟩
  have h1 := abs_le.mp (hscore k (u k) (htraj.mem k))
  have h2 := abs_le.mp (hscore k v hv)
  linarith [hopt k v hv]

/-- **Appendix C, Special Case 2 (Delayed state):**
an `η`-optimal update computed at a state delayed by at most `τ` steps gives a
`(η + 2 τ ‖A‖ R_U ^ 2)`-approximate trajectory. -/
theorem isApproxTrajectory_of_delayed_state [FiniteDimensional ℝ E] {U : Finset E}
    {A : E →ₗ[ℝ] E} {τ : ℕ} {η : ℝ} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {τk : ℕ → ℕ} (hτ : ∀ k : ℕ, τk k ≤ min τ k)
    (hopt : ∀ k : ℕ, ⟪A (z (k - τk k)), u k⟫_ℝ ≤ minLinearScore U (A (z (k - τk k))) + η) :
    IsApproxTrajectory U A
      (η + 2 * (τ : ℝ) * ‖A.toContinuousLinearMap‖ * maxNormFinset U ^ 2) z u := by
  have h := isApproxTrajectory_of_imperfect_oracle (A := A) (τ := τ) (ε := 0) (η := η) (ν := 0)
    htraj (τk := τk) (n := fun _ ↦ 0) (ℓ := fun k v ↦ ⟪A (z (k - τk k)), v⟫_ℝ) hτ
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun k v hv ↦ by linarith [hopt k, minLinearScore_le_inner hv (A (z (k - τk k)))])
  have hB : η + 2 * 0 +
      2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ((τ : ℝ) * maxNormFinset U + 0) =
      η + 2 * (τ : ℝ) * ‖A.toContinuousLinearMap‖ * maxNormFinset U ^ 2 := by ring
  rwa [hB] at h

/-- **Appendix C, Special Case 3 (Perturbed or quantized current state):**
an `η`-optimal update computed at a state perturbed by at most `ν` gives a
`(η + 2 ‖A‖ R_U ν)`-approximate trajectory. -/
theorem isApproxTrajectory_of_perturbed_state [FiniteDimensional ℝ E] {U : Finset E}
    {A : E →ₗ[ℝ] E} {η ν : ℝ} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {n : ℕ → E} (hn : ∀ k : ℕ, ‖n k‖ ≤ ν)
    (hopt : ∀ k : ℕ, ⟪A (z k + n k), u k⟫_ℝ ≤ minLinearScore U (A (z k + n k)) + η) :
    IsApproxTrajectory U A
      (η + 2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ν) z u := by
  have h := isApproxTrajectory_of_imperfect_oracle (A := A) (τ := 0) (ε := 0) (η := η) (ν := ν)
    htraj (τk := fun _ ↦ 0) (n := n) (ℓ := fun k v ↦ ⟪A (z k + n k), v⟫_ℝ) (fun _ ↦ by simp) hn
    (fun _ _ _ ↦ by simp)
    (fun k v hv ↦ by linarith [hopt k, minLinearScore_le_inner hv (A (z k + n k))])
  have hB : η + 2 * 0 +
      2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * (((0 : ℕ) : ℝ) * maxNormFinset U + ν) =
      η + 2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ν := by simp
  rwa [hB] at h

/-- State bound and unit-weight `O(T⁻¹)` average-update bound derived from any `HasCyclingBound`
constant `C` for an imperfect-oracle trajectory. -/
theorem imperfect_oracle_bounds_of_hasCyclingBound [FiniteDimensional ℝ E] {U : Finset E}
    {A : E →ₗ[ℝ] E} {C : ℝ} (hC : HasCyclingBound E U A C) {τ : ℕ} {ε η ν : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hν : 0 ≤ ν) {z u : ℕ → E}
    (h : IsImperfectOracleTrajectory U A τ ε η ν z u) :
    let B := combinedOracleError U A τ ε η ν
    (∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)) ∧
    (∀ T : ℕ, 1 ≤ T →
      ‖(T : ℝ)⁻¹ • (∑ k ∈ Finset.range T, u k)‖ ≤
        (C * (1 + ‖z 0‖ + B) + ‖z 0‖) / (T : ℝ)) := by
  intro B
  have hB : 0 ≤ B := combinedOracleError_nonneg U A τ hε hη hν
  have happrox : IsApproxTrajectory U A B z u := h.isApproxTrajectory
  exact ⟨fun k ↦ hC.norm_le hB happrox k, fun T hT ↦ unit_average_norm_le hC hB happrox hT⟩

/-- **Appendix C (Combined state and `O(T⁻¹)` average-update bounds):**
combining Proposition `\label{prop:robustness-mechanisms}` with Theorem 1 and the unit-weight case
of Corollary 2 yields a uniform constant `C ≥ 1` (`HasCyclingBound E U A C`) bounding both every
iterate norm `‖z k‖` and every average update norm `‖T⁻¹ • ∑ k < T, u k‖` with numerator linear
in the error parameters `τ, ε, η, ν`. -/
theorem exists_imperfect_oracle_bounds [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C : ℝ, HasCyclingBound E U A C ∧
      ∀ (τ : ℕ) (ε η ν : ℝ), 0 ≤ ε → 0 ≤ η → 0 ≤ ν →
        ∀ (z u : ℕ → E), IsImperfectOracleTrajectory U A τ ε η ν z u →
          let B := combinedOracleError U A τ ε η ν
          (∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)) ∧
          (∀ T : ℕ, 1 ≤ T →
            ‖(T : ℝ)⁻¹ • (∑ k ∈ Finset.range T, u k)‖ ≤
              (C * (1 + ‖z 0‖ + B) + ‖z 0‖) / (T : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U hU h0 A hA
  exact ⟨C, hC, fun _ _ _ _ hε hη hν _ _ h ↦
    imperfect_oracle_bounds_of_hasCyclingBound hC hε hη hν h⟩

end OracleErrorModels

/-! ### Section 5, Generalization 1: Sublinear perturbations of the score -/

section SublinearPerturbation

section LocalBoundedness

variable {E : Type*} [NormedAddCommGroup E]

/-- Local boundedness on norm balls is equivalent to `Bornology.IsBounded` of the images of closed
balls `Metric.closedBall 0 R` for all `R ≥ 0`. -/
theorem locallyBounded_iff_isBounded_image_closedBall (r : E → E) :
    (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖z‖ ≤ R → ‖r z‖ ≤ M) ↔
      ∀ R : ℝ, 0 ≤ R → Bornology.IsBounded (r '' Metric.closedBall (0 : E) R) := by
  constructor
  · intro h R hR; obtain ⟨M, _, hM⟩ := h R hR
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨M, fun _ ⟨z, hz, hy⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢; exact hy ▸ hM z hz
  · intro h R hR
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp (h R hR)
    refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hmem : r z ∈ Metric.closedBall (0 : E) M :=
      hM ⟨z, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; exact hmem.trans (le_max_left _ _)

/-- A locally bounded map `r : E → E` satisfying `‖r z‖ / ‖z‖ → 0` as `‖z‖ → ∞` obeys a global
linear bound `‖r z‖ ≤ M + ε * ‖z‖` for every `ε > 0` and a suitable constant `M ≥ 0`. -/
theorem exists_norm_le_add_mul_of_sublinear {r : E → E}
    (hr_loc : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖z‖ ≤ R → ‖r z‖ ≤ M)
    (hr_sub : Tendsto (fun z : E ↦ ‖r z‖ / ‖z‖) (comap norm atTop) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖r z‖ ≤ M + ε * ‖z‖ := by
  have hev : ∀ᶠ z : E in comap norm atTop, ‖r z‖ / ‖z‖ < ε := hr_sub.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_comap] at hev
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let R : ℝ := max R₀ 1
  obtain ⟨M, hM_nonneg, hM⟩ := hr_loc R (by linarith [le_max_right R₀ 1])
  refine ⟨M, hM_nonneg, fun z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · linarith [hM z hz, mul_nonneg hε.le (norm_nonneg z)]
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith [le_max_right R₀ 1]) hz.le
    have hlt : ‖r z‖ / ‖z‖ < ε := hR₀ ‖z‖ ((le_max_left R₀ 1).trans hz.le) z rfl
    linarith [(div_lt_iff₀ hz_pos).mp hlt]

end LocalBoundedness

section PerturbedScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Score comparison between perturbed direction `c + d` and unperturbed direction `c`: a
`B`-approximate minimizer for `c + d` is a `(B + 2 R_U ‖d‖)`-approximate minimizer for `c`. -/
theorem score_le_of_add_perturbation {U : Finset E} (hU : U.Nonempty) {c d u : E} {B : ℝ}
    (hu : u ∈ U) (hopt : ⟪c + d, u⟫_ℝ ≤ minLinearScore U (c + d) + B) :
    ⟪c, u⟫_ℝ ≤ minLinearScore U c + (B + 2 * maxNormFinset U * ‖d‖) := by
  obtain ⟨v, hv, hveq⟩ := exists_mem_minLinearScore_eq hU c
  rw [← hveq]
  have hcomp : ⟪c + d, u⟫_ℝ ≤ ⟪c + d, v⟫_ℝ + B := by
    linarith [hopt, minLinearScore_le_inner hv (c + d)]
  rw [inner_add_left, inner_add_left] at hcomp
  have hvu : ‖v - u‖ ≤ 2 * maxNormFinset U :=
    (norm_sub_le _ _).trans (by linarith [norm_le_maxNormFinset hv, norm_le_maxNormFinset hu])
  have hcs : ⟪d, v - u⟫_ℝ ≤ 2 * maxNormFinset U * ‖d‖ := by
    calc
      ⟪d, v - u⟫_ℝ ≤ |⟪d, v - u⟫_ℝ| := le_abs_self _
      _ ≤ ‖d‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖d‖ * (2 * maxNormFinset U) := mul_le_mul_of_nonneg_left hvu (norm_nonneg d)
      _ = 2 * maxNormFinset U * ‖d‖ := by ring
  rw [inner_sub_right] at hcs; linarith

/-- Finite prefix of a trajectory driven by `A z + r z` forms an `IsApproxTrajectorySegment` for
`A` with constant error `B + 2 R_U (M + ε M_N)` whenever `‖r z‖ ≤ M + ε ‖z‖`. -/
theorem isApproxTrajectorySegment_of_perturbed_score {U : Finset E} (hU : U.Nonempty)
    {A : E →ₗ[ℝ] E} {r : E → E} {M ε B : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ z : E, ‖r z‖ ≤ M + ε * ‖z‖) {z u : ℕ → E} (htraj : IsPerceptronTrajectory U z u)
    (hopt : ∀ k : ℕ, ⟪A (z k) + r (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k) + r (z k)) + B)
    (N : ℕ) :
    let M_N := (Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      (fun i ↦ ‖z i‖)
    IsApproxTrajectorySegment U A (B + 2 * maxNormFinset U * (M + ε * M_N)) 0 N z u := by
  intro M_N
  refine (isApproxTrajectorySegment_iff _ _ _ _ _ _ _).mpr
    ⟨(isTrajectorySegment_iff _ _ _ _ _).mpr
      ⟨Nat.zero_le N, fun k _ _ ↦ ⟨htraj.mem k, htraj.step k⟩⟩, fun k _ hkN ↦ ?_⟩
  have hzk_le : ‖z k‖ ≤ M_N :=
    Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN))
  have hrk : ‖r (z k)‖ ≤ M + ε * M_N := (hr (z k)).trans (by nlinarith)
  have hstep := score_le_of_add_perturbation hU (htraj.mem k) (hopt k)
  have hmul : 2 * maxNormFinset U * ‖r (z k)‖ ≤ 2 * maxNormFinset U * (M + ε * M_N) :=
    mul_le_mul_of_nonneg_left hrk (by linarith [maxNormFinset_nonneg U])
  linarith

/-- **Section 5, Generalization 1 (Sublinear score perturbations, `\label{sec:limitations}`):**
replacing `A z_k` by `F(z_k) = A z_k + r(z_k)` with locally bounded `r : E → E` satisfying
`‖r z‖ / ‖z‖ → 0` as `‖z‖ → ∞` yields a constant `C_F ≥ 1` (depending only on `E, U, A, r`) such
that every perturbed `B`-approximate trajectory (`B ≥ 0`) satisfies
`‖z k‖ ≤ C_F * (1 + ‖z 0‖ + B)` for all `k`. -/
theorem exists_cycling_bound_of_sublinear_perturbation [FiniteDimensional ℝ E] (U : Finset E)
    (hU : U.Nonempty) (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E)
    (hA : IsCoerciveLinearMap A) (r : E → E)
    (hr_loc : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖z‖ ≤ R → ‖r z‖ ≤ M)
    (hr_sub : Tendsto (fun z : E ↦ ‖r z‖ / ‖z‖) (comap norm atTop) (𝓝 0)) :
    ∃ C_F : ℝ, 1 ≤ C_F ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E,
      IsPerceptronTrajectory U z u →
      (∀ k : ℕ, ⟪A (z k) + r (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k) + r (z k)) + B) →
      ∀ k : ℕ, ‖z k‖ ≤ C_F * (1 + ‖z 0‖ + B) := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U hU h0 A hA
  have hC_one : 1 ≤ C := hC.one_le
  let R_U : ℝ := maxNormFinset U
  by_cases hRU0 : R_U = 0
  · refine ⟨1, le_rfl, fun B hB z u htraj _ k ↦ ?_⟩
    have hU0 : ∀ v ∈ U, v = 0 := (maxNormFinset_eq_zero_iff U).mp hRU0
    have hconst : z k = z 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [htraj.step k, hU0 (u k) (htraj.mem k), add_zero, ih]
    rw [hconst, one_mul]; linarith
  · have hRU_pos : 0 < R_U := lt_of_le_of_ne (maxNormFinset_nonneg U) (Ne.symm hRU0)
    let ε : ℝ := (4 * C * R_U)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have h2CRUε : 2 * C * R_U * ε = 1 / 2 := by
      dsimp [ε]; field_simp [hRU_pos.ne', (show (0 : ℝ) < C by linarith).ne']; norm_num
    obtain ⟨M, hM_nonneg, hM_bound⟩ := exists_norm_le_add_mul_of_sublinear hr_loc hr_sub hε_pos
    let C_F : ℝ := 2 * C * (1 + 2 * R_U * M)
    have hCF_one : 1 ≤ C_F := by
      dsimp [C_F]; have : 0 ≤ 2 * R_U * M := by positivity
      nlinarith
    refine ⟨C_F, hCF_one, fun B hB z u htraj hopt k ↦ ?_⟩
    have hne : (Finset.range (k + 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)
    let M_k : ℝ := (Finset.range (k + 1)).sup' hne (fun i ↦ ‖z i‖)
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ‖z i‖)
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    have hMk_nonneg : 0 ≤ M_k := by
      change 0 ≤ (Finset.range (k + 1)).sup' hne (fun i ↦ ‖z i‖)
      rw [hi₀_eq]; exact norm_nonneg (z i₀)
    have hseg := isApproxTrajectorySegment_of_perturbed_score hU hε_pos.le hM_bound htraj hopt k
    let B_k : ℝ := B + 2 * R_U * (M + ε * M_k)
    have hBk_nonneg : 0 ≤ B_k := by dsimp [B_k]; positivity
    have hbound_i₀ : M_k ≤ C * (1 + ‖z 0‖ + B_k) := by
      change (Finset.range (k + 1)).sup' hne (fun i ↦ ‖z i‖) ≤ _
      rw [hi₀_eq]
      exact hC.norm_le_of_segment hU hBk_nonneg hseg (Nat.zero_le i₀) hi₀_le
    have hMk_ineq : M_k ≤ C * (1 + ‖z 0‖ + B + 2 * R_U * M) + (1 / 2 : ℝ) * M_k := by
      have hrew : C * (1 + ‖z 0‖ + B_k) =
          C * (1 + ‖z 0‖ + B + 2 * R_U * M) + (2 * C * R_U * ε) * M_k := by dsimp [B_k]; ring
      rwa [hrew, h2CRUε] at hbound_i₀
    have hMk_le : M_k ≤ C_F * (1 + ‖z 0‖ + B) := by
      have h1 : 0 ≤ 2 * R_U * M := by positivity
      have h2 : 0 ≤ ‖z 0‖ + B := add_nonneg (norm_nonneg (z 0)) hB
      have hcmp : 1 + ‖z 0‖ + B + 2 * R_U * M ≤ (1 + 2 * R_U * M) * (1 + ‖z 0‖ + B) := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hcmp (show (0 : ℝ) ≤ 2 * C by linarith)
      have hCF_eq : C_F * (1 + ‖z 0‖ + B) = 2 * C * ((1 + 2 * R_U * M) * (1 + ‖z 0‖ + B)) := by
        dsimp [C_F]; ring
      linarith
    have hzk_le : ‖z k‖ ≤ M_k :=
      Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hzk_le.trans hMk_le

/-- **Section 5, Generalization 1 (Supremum / `ciSup` form):**
`BddAbove` and `⨆ k, ‖z k‖ ≤ C_F * (1 + ‖z 0‖ + B)` under sublinear score perturbations. -/
theorem exists_cycling_bound_of_sublinear_perturbation_ciSup [FiniteDimensional ℝ E]
    (U : Finset E) (hU : U.Nonempty) (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E)
    (hA : IsCoerciveLinearMap A) (r : E → E)
    (hr_loc : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖z‖ ≤ R → ‖r z‖ ≤ M)
    (hr_sub : Tendsto (fun z : E ↦ ‖r z‖ / ‖z‖) (comap norm atTop) (𝓝 0)) :
    ∃ C_F : ℝ, 1 ≤ C_F ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E,
      IsPerceptronTrajectory U z u →
      (∀ k : ℕ, ⟪A (z k) + r (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k) + r (z k)) + B) →
      BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
        (⨆ k : ℕ, ‖z k‖) ≤ C_F * (1 + ‖z 0‖ + B) := by
  obtain ⟨C_F, hCF, hbound⟩ :=
    exists_cycling_bound_of_sublinear_perturbation U hU h0 A hA r hr_loc hr_sub
  refine ⟨C_F, hCF, fun B hB z u htraj hopt ↦ ?_⟩
  have hle : ∀ k : ℕ, ‖z k‖ ≤ C_F * (1 + ‖z 0‖ + B) := hbound B hB z u htraj hopt
  exact ⟨⟨C_F * (1 + ‖z 0‖ + B), Set.forall_mem_range.mpr hle⟩, ciSup_le hle⟩

end PerturbedScore

end SublinearPerturbation

/-! ### Section 5, Generalization 2: Finite update sets in infinite-dimensional Hilbert spaces -/

section HilbertExtension

section SpanLift

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Canonical lift of a finite set `U : Finset H` into its finite-dimensional real linear span
`Submodule.span ℝ (U : Set H)`. -/
def spanLiftFinset (U : Finset H) : Finset (Submodule.span ℝ (U : Set H)) :=
  U.attach.map
    ⟨fun (u : {x // x ∈ U}) ↦ (⟨u.1, Submodule.subset_span u.2⟩ : Submodule.span ℝ (U : Set H)),
      fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : Submodule.span ℝ (U : Set H) → H) hab)⟩

theorem spanLiftFinset_def (U : Finset H) :
    spanLiftFinset U = U.attach.map
      ⟨fun (u : {x // x ∈ U}) ↦
          (⟨u.1, Submodule.subset_span u.2⟩ : Submodule.span ℝ (U : Set H)),
        fun _ _ hab ↦
          Subtype.ext (congrArg (Subtype.val : Submodule.span ℝ (U : Set H) → H) hab)⟩ := by
  unfold spanLiftFinset; rfl

@[simp, grind =] theorem mem_spanLiftFinset_iff {U : Finset H}
    {y : Submodule.span ℝ (U : Set H)} : y ∈ spanLiftFinset U ↔ (y : H) ∈ U := by
  rw [spanLiftFinset_def, Finset.mem_map]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ?_,
    fun hy ↦ ⟨(⟨(y : H), hy⟩ : {x // x ∈ U}), Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  have hval : a.1 = (y : H) := congrArg (Subtype.val : Submodule.span ℝ (U : Set H) → H) ha
  exact hval ▸ a.2

/-- If `U` is nonempty, its lift `spanLiftFinset U` into `Submodule.span ℝ (U : Set H)` is
nonempty. -/
theorem spanLiftFinset_nonempty {U : Finset H} (hU : U.Nonempty) :
    (spanLiftFinset U).Nonempty := by
  obtain ⟨u, hu⟩ := hU
  exact ⟨⟨u, Submodule.subset_span hu⟩, mem_spanLiftFinset_iff.mpr hu⟩

/-- If `0 ∈ convexHull ℝ (U : Set H)`, then `0 ∈ convexHull ℝ (spanLiftFinset U : Set L)`. -/
theorem zero_mem_convexHull_spanLiftFinset {U : Finset H}
    (h0 : (0 : H) ∈ convexHull ℝ (U : Set H)) :
    (0 : Submodule.span ℝ (U : Set H)) ∈
      convexHull ℝ (spanLiftFinset U : Set (Submodule.span ℝ (U : Set H))) := by
  rw [Finset.mem_convexHull] at h0 ⊢
  rcases h0 with ⟨w, hw0, hw1, hsum⟩
  have hsum_eq : ∑ u ∈ U, w u • u = 0 := by
    simpa [Finset.centerMass_eq_of_sum_1 U id hw1] using hsum
  have hw1_lift : ∑ y ∈ spanLiftFinset U, w (y : H) = 1 := by
    rw [spanLiftFinset_def, Finset.sum_map]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans ((Finset.sum_attach U w).trans hw1)
  refine ⟨fun y ↦ w (y : H), fun y hy ↦ hw0 (y : H) (mem_spanLiftFinset_iff.mp hy), hw1_lift, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hw1_lift]; apply Subtype.ext
  simp only [id_eq, Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
  rw [spanLiftFinset_def, Finset.sum_map]
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans
    ((Finset.sum_attach U (fun u ↦ w u • u)).trans hsum_eq)

end SpanLift

section HilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonal compression `A_K = P_K ∘ A|_K : K →ₗ[ℝ] K` of a continuous linear operator
`A : H →L[ℝ] H` onto a subspace `K` admitting an orthogonal projection. -/
noncomputable def subspaceProjectedOperator (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (A : H →L[ℝ] H) : K →ₗ[ℝ] K :=
  K.orthogonalProjectionOnto.toLinearMap.comp (A.toLinearMap.comp K.subtype)

theorem subspaceProjectedOperator_def (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (A : H →L[ℝ] H) :
    subspaceProjectedOperator K A =
      K.orthogonalProjectionOnto.toLinearMap.comp (A.toLinearMap.comp K.subtype) := by
  unfold subspaceProjectedOperator; rfl

@[simp, grind =] theorem subspaceProjectedOperator_apply (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (A : H →L[ℝ] H) (y : K) :
    subspaceProjectedOperator K A y = K.orthogonalProjectionOnto (A (y : H)) := by
  rw [subspaceProjectedOperator_def]; rfl

/-- Inner product identity `⟪A_K y, y'⟫_ℝ = ⟪A y, y'⟫_ℝ` for `y, y' ∈ K`. -/
@[grind =] theorem inner_subspaceProjectedOperator (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (A : H →L[ℝ] H) (y y' : K) :
    ⟪subspaceProjectedOperator K A y, y'⟫_ℝ = ⟪A (y : H), (y' : H)⟫_ℝ := by
  rw [subspaceProjectedOperator_apply]
  change ⟪(K.orthogonalProjectionOnto (A (y : H)) : H), (y' : H)⟫_ℝ = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have horth := Submodule.starProjection_inner_eq_zero (K := K) (A (y : H)) (y' : H) y'.2
  rw [inner_sub_left] at horth; linarith

/-- The orthogonal compression `subspaceProjectedOperator K A` inherits coercivity from `A`. -/
theorem isCoerciveLinearMap_subspaceProjectedOperator (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] {A : H →L[ℝ] H} (hA : IsCoerciveCLM A) :
    IsCoerciveLinearMap (subspaceProjectedOperator K A) := by
  rcases (isCoerciveCLM_iff A).mp hA with ⟨μ, hμ, hcoer⟩
  exact (isCoerciveLinearMap_iff _).mpr
    ⟨μ, hμ, fun y ↦ by rw [inner_subspaceProjectedOperator]; exact hcoer (y : H)⟩

/-- Score decomposition `⟪A (p + q), v⟫_ℝ = ⟪A_K p + P_K (A q), v⟫_ℝ` for `p, v ∈ K`
(Section 5, Generalization 2). -/
theorem inner_add_orthogonal_eq (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (A : H →L[ℝ] H) (p v : K) (q : H) :
    ⟪A ((p : H) + q), (v : H)⟫_ℝ =
      ⟪subspaceProjectedOperator K A p + K.orthogonalProjectionOnto (A q), v⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_left, inner_subspaceProjectedOperator]
  congr 1
  change _ = ⟪(K.orthogonalProjectionOnto (A q) : H), (v : H)⟫_ℝ
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have horth := Submodule.starProjection_inner_eq_zero (K := K) (A q) (v : H) v.2
  rw [inner_sub_left] at horth; linarith

/-- The orthogonal residual `x - P_K x` has norm at most `‖x‖`. -/
theorem norm_sub_coe_orthogonalProjectionOnto_le (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (x : H) : ‖x - (K.orthogonalProjectionOnto x : H)‖ ≤ ‖x‖ := by
  have heq : x - (K.orthogonalProjectionOnto x : H) = (Kᗮ.orthogonalProjectionOnto x : H) := by
    rw [Submodule.orthogonalProjectionOnto_orthogonal]; rfl
  rw [heq]; exact Submodule.norm_orthogonalProjectionOnto_apply_le Kᗮ x

/-- Orthogonal projection of a `B`-approximate trajectory `(z, u)` onto `L = span ℝ U` decomposes
`z k = p k + q` with constant `q = z 0 - P_L (z 0)` and produces a
`(B + 2 R_U ‖A‖ ‖q‖)`-approximate trajectory `(p, u_L)` on `(L, spanLiftFinset U, A_L)`. -/
theorem isApproxTrajectory_orthogonalProjection_span {U : Finset H} (hU : U.Nonempty)
    [(Submodule.span ℝ (U : Set H)).HasOrthogonalProjection] {A : H →L[ℝ] H} {B : ℝ}
    {z u : ℕ → H} (htraj : IsApproxTrajectory U A.toLinearMap B z u) :
    let L := Submodule.span ℝ (U : Set H)
    let p : ℕ → L := fun k ↦ L.orthogonalProjectionOnto (z k)
    let q : H := z 0 - (L.orthogonalProjectionOnto (z 0) : H)
    let uL : ℕ → L := fun k ↦ ⟨u k, Submodule.subset_span (htraj.traj.mem k)⟩
    (∀ k : ℕ, z k = (p k : H) + q) ∧
      IsApproxTrajectory (spanLiftFinset U) (subspaceProjectedOperator L A)
        (B + 2 * maxNormFinset U * ‖A‖ * ‖q‖) p uL := by
  intro L p q uL
  have hp_step : ∀ k : ℕ, p (k + 1) = p k + uL k := fun k ↦ by
    dsimp [p, uL]; rw [htraj.traj.step k, map_add]; congr 1
    exact L.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨u k, Submodule.subset_span (htraj.traj.mem k)⟩
  have hdecomp : ∀ k : ℕ, z k = (p k : H) + q := fun k ↦ by
    induction k with
    | zero => dsimp [p, q]; exact (add_sub_cancel _ _).symm
    | succ k ih => rw [htraj.traj.step k, hp_step k, Submodule.coe_add, ih]; dsimp [uL]; abel
  refine ⟨hdecomp, ?_⟩
  rw [isApproxTrajectory_iff_forall_mem (spanLiftFinset_nonempty hU)]
  refine ⟨(isPerceptronTrajectory_iff _ _ _).mpr fun k ↦
      ⟨mem_spanLiftFinset_iff.mpr (htraj.traj.mem k), hp_step k⟩, fun k v hv ↦ ?_⟩
  have hvU : (v : H) ∈ U := mem_spanLiftFinset_iff.mp hv
  have hscore_z : ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), (v : H)⟫_ℝ + B := by
    have h1 := htraj.score_le k
    change ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B at h1
    linarith [minLinearScore_le_inner hvU (A (z k))]
  have huk_eq :
      ⟪A (z k), u k⟫_ℝ = ⟪subspaceProjectedOperator L A (p k), uL k⟫_ℝ + ⟪A q, u k⟫_ℝ := by
    rw [hdecomp k, map_add, inner_add_left]
    have h1 := inner_subspaceProjectedOperator L A (p k) (uL k)
    dsimp [uL] at h1 ⊢; rw [h1]
  have hv_eq : ⟪A (z k), (v : H)⟫_ℝ =
      ⟪subspaceProjectedOperator L A (p k), v⟫_ℝ + ⟪A q, (v : H)⟫_ℝ := by
    rw [hdecomp k, map_add, inner_add_left, inner_subspaceProjectedOperator]
  have huv_norm : ‖(v : H) - u k‖ ≤ 2 * maxNormFinset U :=
    (norm_sub_le _ _).trans
      (by linarith [norm_le_maxNormFinset hvU, norm_le_maxNormFinset (htraj.traj.mem k)])
  have hcs : ⟪A q, (v : H) - u k⟫_ℝ ≤ 2 * maxNormFinset U * ‖A‖ * ‖q‖ := by
    calc
      ⟪A q, (v : H) - u k⟫_ℝ ≤ |⟪A q, (v : H) - u k⟫_ℝ| := le_abs_self _
      _ ≤ ‖A q‖ * ‖(v : H) - u k‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖q‖) * (2 * maxNormFinset U) :=
        mul_le_mul (A.le_opNorm q) huv_norm (norm_nonneg _)
          (mul_nonneg (norm_nonneg A) (norm_nonneg q))
      _ = 2 * maxNormFinset U * ‖A‖ * ‖q‖ := by ring
  rw [inner_sub_right] at hcs; linarith

/-- **Section 5, Generalization 2 (Infinite-dimensional real Hilbert spaces — `HasCyclingBound`
form):** for any real Hilbert space `H` (without `[FiniteDimensional ℝ H]`), nonempty finite
`U ⊆ H` with `0 ∈ convexHull ℝ (U : Set H)`, and bounded coercive linear operator `A : H →L[ℝ] H`,
there exists `C ≥ 1` satisfying `HasCyclingBound H U A.toLinearMap C`. -/
theorem exists_hasCyclingBound_hilbert [CompleteSpace H] (U : Finset H) (hU : U.Nonempty)
    (h0 : (0 : H) ∈ convexHull ℝ (U : Set H)) (A : H →L[ℝ] H) (hA : IsCoerciveCLM A) :
    ∃ C : ℝ, HasCyclingBound H U A.toLinearMap C := by
  let L : Submodule ℝ H := Submodule.span ℝ (U : Set H)
  have : CompleteSpace L := (Submodule.isClosed_of_finiteDimensional L).completeSpace_coe
  obtain ⟨C_L, hCL⟩ := exists_hasCyclingBound (spanLiftFinset U) (spanLiftFinset_nonempty hU)
    (zero_mem_convexHull_spanLiftFinset h0) (subspaceProjectedOperator L A)
    (isCoerciveLinearMap_subspaceProjectedOperator L hA)
  let R_U : ℝ := maxNormFinset U
  let C : ℝ := C_L * (1 + 2 * R_U * ‖A‖) + 1
  have hCL_one : 1 ≤ C_L := hCL.one_le
  have hCL_le_C : C_L ≤ C := by
    dsimp [C]; have hprod : 0 ≤ 2 * R_U * ‖A‖ := mul_nonneg (mul_nonneg two_pos.le
      (maxNormFinset_nonneg U)) (norm_nonneg A)
    nlinarith
  refine ⟨C, (hasCyclingBound_iff H U A.toLinearMap C).mpr
    ⟨by linarith, fun B hB z u htraj k ↦ ?_⟩⟩
  obtain ⟨hdecomp, hp_traj⟩ := isApproxTrajectory_orthogonalProjection_span hU htraj
  let p : ℕ → L := fun i ↦ L.orthogonalProjectionOnto (z i)
  let q : H := z 0 - (L.orthogonalProjectionOnto (z 0) : H)
  have hq_le : ‖q‖ ≤ ‖z 0‖ := norm_sub_coe_orthogonalProjectionOnto_le L (z 0)
  have hp0_le : ‖p 0‖ ≤ ‖z 0‖ := Submodule.norm_orthogonalProjectionOnto_apply_le L (z 0)
  have hRU_nonneg : 0 ≤ R_U := maxNormFinset_nonneg U
  have hA_nonneg : 0 ≤ ‖A‖ := norm_nonneg A
  have hpk_le : ‖p k‖ ≤ C_L * (1 + ‖p 0‖ + (B + 2 * R_U * ‖A‖ * ‖q‖)) :=
    hCL.norm_le (by positivity) hp_traj k
  have hzk_tri : ‖z k‖ ≤ ‖p k‖ + ‖q‖ := by rw [hdecomp k]; exact norm_add_le (p k : H) q
  have hq_term : 2 * R_U * ‖A‖ * ‖q‖ ≤ 2 * R_U * ‖A‖ * ‖z 0‖ :=
    mul_le_mul_of_nonneg_left hq_le (by positivity)
  have hCL_mul : C_L * (1 + ‖p 0‖ + (B + 2 * R_U * ‖A‖ * ‖q‖)) ≤
      C_L * ((1 + B) + (1 + 2 * R_U * ‖A‖) * ‖z 0‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hC_alg : C_L * ((1 + B) + (1 + 2 * R_U * ‖A‖) * ‖z 0‖) + ‖z 0‖ =
      C_L * (1 + B) + C * ‖z 0‖ := by dsimp [C]; ring
  have hCL_B : C_L * (1 + B) ≤ C * (1 + B) := mul_le_mul_of_nonneg_right hCL_le_C (by linarith)
  linarith

/-- **Section 5, Generalization 2 (Finite update sets in infinite-dimensional real Hilbert spaces,
`\label{sec:limitations}`):**
on any real Hilbert space `H` (without `[FiniteDimensional ℝ H]`), for nonempty finite `U ⊆ H`
with `0 ∈ convexHull ℝ (U : Set H)` and bounded coercive linear operator `A : H →L[ℝ] H`, there
exists `C ≥ 1` such that every `B`-approximate `U`-valued trajectory (`B ≥ 0`) satisfies
`‖z k‖ ≤ C * (1 + ‖z 0‖ + B)` for all `k`. -/
theorem hilbert_robust_perceptron_cycling [CompleteSpace H] (U : Finset H) (hU : U.Nonempty)
    (h0 : (0 : H) ∈ convexHull ℝ (U : Set H)) (A : H →L[ℝ] H) (hA : IsCoerciveCLM A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → H,
      IsPerceptronTrajectory U z u →
      (∀ k : ℕ, ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B) →
      ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B) := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound_hilbert U hU h0 A hA
  exact ⟨C, hC.one_le, fun B hB z u htraj hopt k ↦
    hC.norm_le hB ((isApproxTrajectory_iff U A.toLinearMap B z u).mpr ⟨htraj, hopt⟩) k⟩

/-- **Section 5, Generalization 2 (Supremum / `ciSup` form on real Hilbert spaces):**
`BddAbove` and `⨆ k, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)` on any real Hilbert space `H`. -/
theorem hilbert_robust_perceptron_cycling_ciSup [CompleteSpace H] (U : Finset H) (hU : U.Nonempty)
    (h0 : (0 : H) ∈ convexHull ℝ (U : Set H)) (A : H →L[ℝ] H) (hA : IsCoerciveCLM A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → H,
      IsPerceptronTrajectory U z u →
      (∀ k : ℕ, ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B) →
      BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
        (⨆ k : ℕ, ‖z k‖) ≤ C * (1 + ‖z 0‖ + B) := by
  obtain ⟨C, hC_one, hbound⟩ := hilbert_robust_perceptron_cycling U hU h0 A hA
  refine ⟨C, hC_one, fun B hB z u htraj hopt ↦ ?_⟩
  have hle : ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B) := hbound B hB z u htraj hopt
  exact ⟨⟨C * (1 + ‖z 0‖ + B), Set.forall_mem_range.mpr hle⟩, ciSup_le hle⟩

end HilbertProjection

end HilbertExtension

end Papers.arxiv_2609_18342
