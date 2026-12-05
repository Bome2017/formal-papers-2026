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

public import Papers.arxiv_2605_20866.StochasticProps
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Average Evolution, Variance Reduction, and Within-Round Drift for LOSCAR-SGD

Formalizes the three within-round auxiliary lemmas of LOSCAR-SGD (`arXiv:2605.20866v1`,
Appendix A.2–A.4): the exact evolution of the round-averaged model $\bar x^r$, variance reduction
across active workers for the averaged stochastic gradient noise $\bar\varepsilon_t^r$, and
conditional $L^2$ bounds on local within-round drift and pre-communication and overlap drift
disagreements $U^r$ and $V^r$.

## Main declarations

- **Exact evolution of the average (`lem:avg_evol_09vdf`)**: `xAvg_succ_eq_zAvg`,
  `localTraj_eq_xStart_sub_sum`, `wLocal_eq_xRound_sub_sum`,
  `zAvg_eq_xAvg_sub_smul_roundStochGrad`, `xAvg_succ_eq_xAvg_sub_smul_roundStochGrad`.
- **Variance reduction (`lem:variance_reduction`)**:
  `condExp_inner_epsNoise_filtrationRT_ae_eq_zero`,
  `condExp_norm_sq_avgNoise_filtrationRT_le`, `sum_condExp_norm_sq_avgNoise_xRoundSigma_le`.
- **Within-round drift (`lem:within-round-drift`)**:
  `condExp_norm_sq_stochGrad_xRoundSigma_le`, `condExp_norm_sq_wLocal_sub_xRound_le`,
  `condExp_disagreementU_le`, `condExp_disagreementV_le`,
  `sum_condExp_norm_sq_wLocal_sub_xRound_le`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`, Appendix A.2–A.4):
- `\label{lem:avg_evol_09vdf}`, `\label{eq:no8yfd9y89fd08ygf}`
- `\label{lem:variance_reduction}`
- `\label{lem:within-round-drift}`, `\label{eq:double_W_bound_delay}`

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Private algebraic and almost-everywhere finite-sum helpers -/

section Helpers

private lemma eventuallyEq_finset_sum {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [AddCommMonoid E] {ι : Type*} (s : Finset ι) {f g : ι → Ω → E}
    (h : ∀ i ∈ s, f i =ᵐ[P] g i) : (∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Filter.EventuallyEq.rfl
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    simp only [Finset.sum_apply, Finset.sum_insert ha] at h2 ⊢
    rw [h1, h2]

private lemma eventuallyLE_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f g : ι → Ω → ℝ} (h : ∀ i ∈ s, f i ≤ᵐ[P] g i) :
    (∑ i ∈ s, f i) ≤ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Filter.EventuallyLE.rfl
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω h1 h2
    simp only [Finset.sum_apply, Finset.sum_insert ha] at h2 ⊢
    exact add_le_add h1 h2

private lemma norm_sum_sq_le_card_mul_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖f i‖)
  exact h1.trans (by simpa [nsmul_eq_mul] using h2)

end Helpers

/-! ### Exact evolution of the average -/

section AvgEvolution

/-- Delay-corrected sparse merging preserves the post-overlap average iterate:
$\bar x^{r+1} = \bar z^r$. -/
theorem xAvg_succ_eq_zAvg {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    xAvg τWorker M ζ g ξ S η xInit (r + 1) ω = zAvg τWorker M ζ g ξ S η xInit r ω := by
  rw [xAvg_def, zAvg_def]
  have hcoord : xRound τWorker M ζ g ξ S η xInit (r + 1) ω =
      fun i ↦ zRound τWorker M ζ g ξ S η xInit r ω i +
        maskProj (S r ω) (yAvg τWorker M ζ g ξ S η xInit r ω -
          yRound τWorker M ζ g ξ S η xInit r ω i) := by
    funext i
    rw [xRound_succ, delayCorrectedMerge_serverMessage_eq, yAvg_def]
  have hzero :
      workerAvg (fun i ↦ maskProj (S r ω) (yAvg τWorker M ζ g ξ S η xInit r ω -
        yRound τWorker M ζ g ξ S η xInit r ω i)) = 0 := by
    rw [workerAvg_def, ← maskProj_sum, ← maskProj_smul]
    suffices hdiff :
        ((n : ℝ))⁻¹ • ∑ i : Fin n,
          (yAvg τWorker M ζ g ξ S η xInit r ω - yRound τWorker M ζ g ξ S η xInit r ω i) = 0 by
      rw [hdiff, maskProj_zero]
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, yAvg_def, workerAvg_def, smul_smul, mul_inv_cancel₀ hn_ne,
        one_smul, sub_self, smul_zero]
  rw [hcoord, workerAvg_add, hzero, add_zero]

/-- Telescoping representation of a local SGD trajectory:
$w_{t} = x_{\mathrm{start}} - \eta_r \sum_{s=0}^{t-1} g_i(w_s, \xi_{i,s}^r)$. -/
theorem localTraj_eq_xStart_sub_sum {Ω Ξ : Type*} {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (η : ℕ → ℝ) (r : ℕ) (i : Fin n)
    (xStart : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    localTraj g ξ η r i xStart t ω =
      xStart - η r • ∑ s ∈ Finset.range t,
        g i (localTraj g ξ η r i xStart s ω) (ξ r i s ω) := by
  induction t with
  | zero => simp [localTraj_zero]
  | succ t ih =>
    rw [localTraj_succ, Finset.sum_range_succ, ih, smul_add, sub_sub]

/-- Telescoping representation of the within-round local iterate:
$w_{i,t}^r = x_i^r - \eta_r \sum_{s=0}^{t-1} g_i(w_{i,s}^r, \xi_{i,s}^r)$. -/
theorem wLocal_eq_xRound_sub_sum {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (i : Fin n) (t : ℕ) (ω : Ω) :
    wLocal τWorker M ζ g ξ S η xInit r i t ω =
      xRound τWorker M ζ g ξ S η xInit r ω i -
        η r • ∑ s ∈ Finset.range t,
          g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω) := by
  simp_rw [wLocal_def]
  exact localTraj_eq_xStart_sub_sum g ξ η r i _ t ω

/-- Post-overlap average evolution in terms of the cumulative active-worker stochastic gradient:
$\bar z^r = \bar x^r - \eta_r G_r$. -/
theorem zAvg_eq_xAvg_sub_smul_roundStochGrad {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ)
    (M ζ : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    zAvg τWorker M ζ g ξ S η xInit r ω =
      xAvg τWorker M ζ g ξ S η xInit r ω -
        η r • roundStochGrad τWorker M ζ g ξ S η xInit r ω := by
  rw [zAvg_def, xAvg_def, workerAvg_def, workerAvg_def, roundStochGrad_def]
  have hsum :
      ∑ i : Fin n, zRound τWorker M ζ g ξ S η xInit r ω i =
        ∑ i : Fin n, (xRound τWorker M ζ g ξ S η xInit r ω i -
          η r • ∑ s ∈ Finset.range (totalLocalSteps τWorker M ζ i),
            g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zRound_apply, wLocal_eq_xRound_sub_sum]
  rw [hsum, Finset.sum_sub_distrib, smul_sub]
  congr 1
  rw [← Finset.smul_sum, smul_comm,
    sum_worker_range_eq_sum_activeWorkers (totalLocalSteps τWorker M ζ)
      (fun i s ↦ g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)),
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← avgStochGrad_def]

/-- Exact round-to-round evolution of the worker average:
$\bar x^{r+1} = \bar x^r - \eta_r G_r$. -/
theorem xAvg_succ_eq_xAvg_sub_smul_roundStochGrad {Ω Ξ : Type*} {n d : ℕ}
    (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    xAvg τWorker M ζ g ξ S η xInit (r + 1) ω =
      xAvg τWorker M ζ g ξ S η xInit r ω -
        η r • roundStochGrad τWorker M ζ g ξ S η xInit r ω := by
  rw [xAvg_succ_eq_zAvg, zAvg_eq_xAvg_sub_smul_roundStochGrad]

end AvgEvolution

/-! ### Variance reduction by worker averaging -/

section VarianceReduction

/-- Distinct active workers $i \ne j$ in $A_t$ have conditionally uncorrelated stochastic
gradient noise given $\mathcal{F}_{r,t}$:
$\mathbb{E}[\langle \varepsilon_{i,t}^r, \varepsilon_{j,t}^r \rangle \mid \mathcal{F}_{r,t}] = 0$
almost surely. -/
theorem condExp_inner_epsNoise_filtrationRT_ae_eq_zero {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) {i j : Fin n}
    (hi : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) t)
    (hj : j ∈ activeWorkers (totalLocalSteps τWorker M ζ) t) (hij : i ≠ j) :
    P[fun ω ↦ ⟪epsNoise τWorker M ζ f g ξ S η xInit r i t ω,
        epsNoise τWorker M ζ f g ξ S η xInit r j t ω⟫ |
      filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P] 0 := by
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have hg_m := (hasBoundedVariance_iff.mp hvar).1
  have h𝒢_le : filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
      MeasurableSpace.comap (ξ r j t) inferInstance ≤ mΩ :=
    sup_le (filtrationRT_le τWorker M ζ hg_m hξ_m hS_m η xInit r t)
      (measurable_iff_comap_le.mp (hξ_m r j t))
  have hmem_i := memLp_epsNoise hindep hvar τWorker M ζ η xInit r i t
  have hmem_j := memLp_epsNoise hindep hvar τWorker M ζ η xInit r j t
  have h𝒢_zero :
      P[fun ω ↦ ⟪epsNoise τWorker M ζ f g ξ S η xInit r i t ω,
          epsNoise τWorker M ζ f g ξ S η xInit r j t ω⟫ |
        filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
          MeasurableSpace.comap (ξ r j t) inferInstance] =ᵐ[P] 0 := by
    have hcomm :
        (fun ω ↦ ⟪epsNoise τWorker M ζ f g ξ S η xInit r i t ω,
          epsNoise τWorker M ζ f g ξ S η xInit r j t ω⟫) =
        fun ω ↦ ⟪epsNoise τWorker M ζ f g ξ S η xInit r j t ω,
          epsNoise τWorker M ζ f g ξ S η xInit r i t ω⟫ :=
      funext fun ω ↦ real_inner_comm _ _
    rw [hcomm]
    exact condExp_inner_ae_eq_zero_of_condExp_eq_zero
      (stronglyMeasurable_epsNoise_filtrationRT_sup_sample τWorker M ζ hg_m ξ S η xInit f r t hj)
      (hmem_i.integrable one_le_two)
      (integrable_inner_of_memLp_two hmem_j hmem_i)
      (condExp_epsNoise_filtrationRT_sup_sample_ae_eq_zero hindep hunb hvar τWorker M ζ η xInit
        r t hi hij)
  have htower := condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ ⟪epsNoise τWorker M ζ f g ξ S η xInit r i t ω,
      epsNoise τWorker M ζ f g ξ S η xInit r j t ω⟫)
    (le_sup_left :
      filtrationRT τWorker M ζ g ξ S η xInit r t ≤
        filtrationRT τWorker M ζ g ξ S η xInit r t ⊔
          MeasurableSpace.comap (ξ r j t) inferInstance)
    h𝒢_le
  refine htower.symm.trans ((condExp_congr_ae h𝒢_zero).trans ?_)
  rw [condExp_zero]

/-- Conditional variance reduction at local time $t$:
$\mathbb{E}[\|\bar\varepsilon_t^r\|^2 \mid \mathcal{F}_{r,t}] \le \frac{m_t}{n^2} \sigma^2$
almost surely. -/
theorem condExp_norm_sq_avgNoise_filtrationRT_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r t : ℕ) :
    P[fun ω ↦ ‖avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
        filtrationRT τWorker M ζ g ξ S η xInit r t] ≤ᵐ[P]
      fun _ ↦ (activeWorkerCount (totalLocalSteps τWorker M ζ) t : ℝ) / (n : ℝ) ^ 2 * σ ^ 2 := by
  let A := activeWorkers (totalLocalSteps τWorker M ζ) t
  let ε : Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ epsNoise τWorker M ζ f g ξ S η xInit r i t ω
  let diag : Ω → ℝ := fun ω ↦ ∑ i ∈ A, ‖ε i ω‖ ^ 2
  let off : Ω → ℝ := fun ω ↦ ∑ i ∈ A, ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫
  have hmem (i : Fin n) := memLp_epsNoise hindep hvar τWorker M ζ η xInit r i t
  have hint_sq (i : Fin n) : Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hmem i).aestronglyMeasurable).mp (hmem i)
  have hint_diag : Integrable diag P := integrable_finsetSum A fun i _ ↦ hint_sq i
  have hint_inn (i j : Fin n) : Integrable (fun ω ↦ ⟪ε i ω, ε j ω⟫) P :=
    integrable_inner_of_memLp_two (hmem i) (hmem j)
  have hint_off_row (i : Fin n) : Integrable (fun ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫) P :=
    integrable_finsetSum (A.erase i) fun j _ ↦ hint_inn i j
  have hint_off : Integrable off P := integrable_finsetSum A fun i _ ↦ hint_off_row i
  have hsum_sq : ∀ ω, ‖∑ i ∈ A, ε i ω‖ ^ 2 = diag ω + off ω := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hrow : ∀ i ∈ A, ⟪ε i ω, ∑ j ∈ A, ε j ω⟫ =
        ‖ε i ω‖ ^ 2 + ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫ := by
      intro i hi
      rw [inner_sum, ← Finset.add_sum_erase A (fun j ↦ ⟪ε i ω, ε j ω⟫) hi,
        real_inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have havg_sq : (fun ω ↦ ‖avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2) =
      ((n : ℝ) ^ 2)⁻¹ • (diag + off) := by
    funext ω
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [avgNoise_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      mul_pow, inv_pow, hsum_sq ω]
  have hce_diag :
      P[diag | filtrationRT τWorker M ζ g ξ S η xInit r t] ≤ᵐ[P]
        fun _ ↦ (A.card : ℝ) * σ ^ 2 := by
    have h1 :
        P[diag | filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
          ∑ i ∈ A, P[fun ω ↦ ‖ε i ω‖ ^ 2 | filtrationRT τWorker M ζ g ξ S η xInit r t] := by
      rw [show diag = ∑ i ∈ A, fun ω ↦ ‖ε i ω‖ ^ 2 from
        (funext fun ω ↦ Finset.sum_apply ω A (fun i ω ↦ ‖ε i ω‖ ^ 2)).symm]
      exact condExp_finsetSum (fun i _ ↦ hint_sq i) _
    have h2 :
        (∑ i ∈ A, P[fun ω ↦ ‖ε i ω‖ ^ 2 | filtrationRT τWorker M ζ g ξ S η xInit r t]) ≤ᵐ[P]
          fun _ ↦ (A.card : ℝ) * σ ^ 2 := by
      refine (eventuallyLE_finset_sum A fun i hi ↦
        condExp_epsNoise_norm_sq_filtrationRT_ae_le hindep hvar τWorker M ζ η xInit r t hi).trans
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [nsmul_eq_mul]
    exact h1.trans_le h2
  have hce_off : P[off | filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P] 0 := by
    have h1 :
        P[off | filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
          ∑ i ∈ A, P[fun ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫ |
            filtrationRT τWorker M ζ g ξ S η xInit r t] := by
      rw [show off = ∑ i ∈ A, fun ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫ from
        (funext fun ω ↦ Finset.sum_apply ω A (fun i ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫)).symm]
      exact condExp_finsetSum (fun i _ ↦ hint_off_row i) _
    have h2 : ∀ i ∈ A,
        P[fun ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫ |
          filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P] 0 := by
      intro i hi
      have hrow_sum :
          P[fun ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫ |
            filtrationRT τWorker M ζ g ξ S η xInit r t] =ᵐ[P]
            ∑ j ∈ A.erase i,
              P[fun ω ↦ ⟪ε i ω, ε j ω⟫ | filtrationRT τWorker M ζ g ξ S η xInit r t] := by
        rw [show (fun ω ↦ ∑ j ∈ A.erase i, ⟪ε i ω, ε j ω⟫) =
            ∑ j ∈ A.erase i, fun ω ↦ ⟪ε i ω, ε j ω⟫ from
          (funext fun ω ↦ Finset.sum_apply ω (A.erase i) (fun j ω ↦ ⟪ε i ω, ε j ω⟫)).symm]
        exact condExp_finsetSum (fun j _ ↦ hint_inn i j) _
      have hrow_zero :
          (∑ j ∈ A.erase i,
            P[fun ω ↦ ⟪ε i ω, ε j ω⟫ | filtrationRT τWorker M ζ g ξ S η xInit r t]) =ᵐ[P]
            fun ω ↦ ∑ _j ∈ A.erase i, (0 : ℝ) :=
        eventuallyEq_finset_sum (A.erase i) fun j hj ↦
          condExp_inner_epsNoise_filtrationRT_ae_eq_zero hindep hunb hvar τWorker M ζ η xInit r t
            hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      refine hrow_sum.trans (hrow_zero.trans (Filter.Eventually.of_forall fun ω ↦ ?_))
      simp
    refine h1.trans ((eventuallyEq_finset_sum A h2).trans
      (Filter.Eventually.of_forall fun ω ↦ ?_))
    simp
  rw [havg_sq]
  have hce_smul := condExp_smul (m₀ := mΩ) (μ := P) (((n : ℝ) ^ 2)⁻¹) (diag + off)
    (filtrationRT τWorker M ζ g ξ S η xInit r t)
  have hce_add := condExp_add hint_diag hint_off (filtrationRT τWorker M ζ g ξ S η xInit r t)
  filter_upwards [hce_smul, hce_add, hce_diag, hce_off] with ω hsm hadd hd ho
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hsm hadd hd ho ⊢
  rw [hsm, hadd, ho, add_zero]
  have hinv_nn : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  calc
    ((n : ℝ) ^ 2)⁻¹ * P[diag | filtrationRT τWorker M ζ g ξ S η xInit r t] ω
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((A.card : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left hd hinv_nn
    _ = (activeWorkerCount (totalLocalSteps τWorker M ζ) t : ℝ) / (n : ℝ) ^ 2 * σ ^ 2 := by
      rw [activeWorkerCount_def]
      ring

/-- Round-aggregated variance reduction given the round-start models $\{x_i^r\}_{i=1}^n$:
$\sum_{t=0}^{H_{\max}-1} \mathbb{E}[\|\bar\varepsilon_t^r\|^2 \mid \{x_i^r\}_{i=1}^n] \le
\frac{\bar H}{n} \sigma^2$ almost surely. -/
theorem sum_condExp_norm_sq_avgNoise_xRoundSigma_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {σ : ℝ}
    (hn : 1 ≤ n) (hindep : AreSamplesAndMasksIndep P ξ S) (hunb : IsUnbiasedGrad P f g ξ)
    (hvar : HasBoundedVariance P f g ξ σ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∑ t ∈ Finset.range (maxSteps (totalLocalSteps τWorker M ζ)),
        P[fun ω ↦ ‖avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ avgSteps (totalLocalSteps τWorker M ζ) / (n : ℝ) * σ ^ 2 := by
  let H := totalLocalSteps τWorker M ζ
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have hg_m := (hasBoundedVariance_iff.mp hvar).1
  have h𝒳_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  have hterm : ∀ t ∈ Finset.range (maxSteps H),
      P[fun ω ↦ ‖avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
        fun _ ↦ (activeWorkerCount H t : ℝ) / (n : ℝ) ^ 2 * σ ^ 2 := by
    intro t _
    have hℱ_le : filtrationRT τWorker M ζ g ξ S η xInit r t ≤ mΩ :=
      filtrationRT_le τWorker M ζ hg_m hξ_m hS_m η xInit r t
    have htower := condExp_condExp_of_le (μ := P)
      (f := fun ω ↦ ‖avgNoise τWorker M ζ f g ξ S η xInit r t ω‖ ^ 2)
      (xRoundSigma_le_filtrationRT τWorker M ζ g ξ S η xInit r t) hℱ_le
    have hmono := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r)
      integrable_condExp (integrable_const _)
      (condExp_norm_sq_avgNoise_filtrationRT_le hindep hunb hvar τWorker M ζ η xInit r t)
    rw [condExp_const h𝒳_le] at hmono
    exact htower.symm.trans_le hmono
  refine (eventuallyLE_finset_sum (Finset.range (maxSteps H)) hterm).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_activeWorkerCount_eq_mul_avgSteps hn H]
  field_simp [hn_ne]
  dsimp only [H]
  exact le_of_eq (mul_comm _ _)

end VarianceReduction

/-! ### Within-round drift bounds -/

section WithinRoundDrift

private lemma condExp_norm_sq_smul_sum_stochGrad_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (r : ℕ) (i : Fin n) (A : Finset ℕ) (hA : ∀ s ∈ A, s < totalLocalSteps τWorker M ζ i)
    (hint_lhs : Integrable
      (fun ω ↦ ‖η r • ∑ s ∈ A, g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2)
      P) :
    P[fun ω ↦ ‖η r • ∑ s ∈ A, g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ (η r) ^ 2 * (A.card : ℝ) ^ 2 * G ^ 2 := by
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have h𝒳_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  let gsq : ℕ → Ω → ℝ :=
    fun s ω ↦ ‖g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2
  have hint_gsq (s : ℕ) : Integrable (gsq s) P := by
    have hm := memLp_stochGrad_eval hindep hbdd τWorker M ζ η xInit r i s
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hint_sum : Integrable (fun ω ↦ ∑ s ∈ A, gsq s ω) P :=
    integrable_finsetSum A fun s _ ↦ hint_gsq s
  have hint_rhs :
      Integrable (((η r) ^ 2 * (A.card : ℝ)) • fun ω ↦ ∑ s ∈ A, gsq s ω) P :=
    hint_sum.smul ((η r) ^ 2 * (A.card : ℝ))
  have hpt :
      (fun ω ↦ ‖η r • ∑ s ∈ A,
          g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2) ≤ᵐ[P]
        ((η r) ^ 2 * (A.card : ℝ)) • fun ω ↦ ∑ s ∈ A, gsq s ω := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_mul_sum_sq A _) (sq_nonneg _)
  have hmono := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r) hint_lhs hint_rhs hpt
  have hsmul := condExp_smul (m₀ := mΩ) (μ := P) ((η r) ^ 2 * (A.card : ℝ))
    (fun ω ↦ ∑ s ∈ A, gsq s ω) (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hcsum :
      P[fun ω ↦ ∑ s ∈ A, gsq s ω | xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        ∑ s ∈ A, P[gsq s | xRoundSigma τWorker M ζ g ξ S η xInit r] := by
    rw [show (fun ω ↦ ∑ s ∈ A, gsq s ω) = ∑ s ∈ A, gsq s from
      (funext fun ω ↦ Finset.sum_apply ω A gsq).symm]
    exact condExp_finsetSum (fun s _ ↦ hint_gsq s) _
  have hbound : ∀ s ∈ A,
      P[gsq s | xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P] fun _ ↦ G ^ 2 := by
    intro s hs
    have hℱ_le : filtrationRT τWorker M ζ g ξ S η xInit r s ≤ mΩ :=
      filtrationRT_le τWorker M ζ hg_m hξ_m hS_m η xInit r s
    have htower := condExp_condExp_of_le (μ := P) (f := gsq s)
      (xRoundSigma_le_filtrationRT τWorker M ζ g ξ S η xInit r s) hℱ_le
    have hact : i ∈ activeWorkers (totalLocalSteps τWorker M ζ) s :=
      mem_activeWorkers.mpr (hA s hs)
    have hm := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r)
      integrable_condExp (integrable_const _)
      (condExp_stochGrad_norm_sq_filtrationRT_ae_le hindep hbdd τWorker M ζ η xInit r s hact)
    rw [condExp_const h𝒳_le] at hm
    exact htower.symm.trans_le hm
  have hsum_le := eventuallyLE_finset_sum A hbound
  filter_upwards [hmono, hsmul, hcsum, hsum_le] with ω h1 h2 h3 h4
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h2, h3] at h1
  have hnn : 0 ≤ (η r) ^ 2 * (A.card : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h4' : (∑ s ∈ A, P[gsq s | xRoundSigma τWorker M ζ g ξ S η xInit r] ω) ≤
      (A.card : ℝ) * G ^ 2 := by
    simpa [nsmul_eq_mul] using h4
  calc
    P[fun ω ↦ ‖η r • ∑ s ∈ A, g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ (η r) ^ 2 * (A.card : ℝ) *
            (∑ s ∈ A, P[gsq s | xRoundSigma τWorker M ζ g ξ S η xInit r] ω) := h1
    _ ≤ (η r) ^ 2 * (A.card : ℝ) * ((A.card : ℝ) * G ^ 2) := mul_le_mul_of_nonneg_left h4' hnn
    _ = (η r) ^ 2 * (A.card : ℝ) ^ 2 * G ^ 2 := by ring

/-- Conditional second-moment bound on an active worker's stochastic gradient given the round
starting models $\{x_j^r\}_{j=1}^n$:
$\mathbb{E}[\|g_i(w_{i,s}^r, \xi_{i,s}^r)\|^2 \mid \{x_j^r\}_{j=1}^n] \le G^2$ almost surely
for $s < H_i$. -/
theorem condExp_norm_sq_stochGrad_xRoundSigma_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (r : ℕ) {i : Fin n} {s : ℕ} (hs : s < totalLocalSteps τWorker M ζ i) :
    P[fun ω ↦ ‖g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ G ^ 2 := by
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have h𝒳_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  have hℱ_le : filtrationRT τWorker M ζ g ξ S η xInit r s ≤ mΩ :=
    filtrationRT_le τWorker M ζ hg_m hξ_m hS_m η xInit r s
  have htower := condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ ‖g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2)
    (xRoundSigma_le_filtrationRT τWorker M ζ g ξ S η xInit r s) hℱ_le
  have hmono := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r)
    integrable_condExp (integrable_const _)
    (condExp_stochGrad_norm_sq_filtrationRT_ae_le hindep hbdd τWorker M ζ η xInit r s
      (mem_activeWorkers.mpr hs))
  rw [condExp_const h𝒳_le] at hmono
  exact htower.symm.trans_le hmono

/-- Conditional within-round local drift bound:
$\mathbb{E}[\|w_{i,t}^r - x_i^r\|^2 \mid \{x_j^r\}_{j=1}^n] \le \eta_r^2 t^2 G^2$ almost surely
for $t \le H_i$. -/
theorem condExp_norm_sq_wLocal_sub_xRound_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (r : ℕ) (i : Fin n) (t : ℕ) (ht_le : t ≤ totalLocalSteps τWorker M ζ i) :
    P[fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
        xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ (η r) ^ 2 * (t : ℝ) ^ 2 * G ^ 2 := by
  have heq :
      (fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
        xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) =
      fun ω ↦ ‖η r • ∑ s ∈ Finset.range t,
        g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2 := by
    funext ω
    rw [wLocal_eq_xRound_sub_sum, sub_sub_cancel_left, norm_neg]
  have hmem : MemLp (fun ω ↦ wLocal τWorker M ζ g ξ S η xInit r i t ω -
      xRound τWorker M ζ g ξ S η xInit r ω i) 2 P :=
    (memLp_wLocal hindep hbdd τWorker M ζ η xInit r i t).sub
      (memLp_xRound hindep hbdd τWorker M ζ η xInit r i)
  have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [heq] at hint ⊢
  have hbound := condExp_norm_sq_smul_sum_stochGrad_le hindep hbdd τWorker M ζ η xInit r i
    (Finset.range t) (fun s hs ↦ lt_of_lt_of_le (Finset.mem_range.mp hs) ht_le) hint
  simpa only [Finset.card_range] using hbound

/-- Conditional pre-communication drift disagreement bound:
$\mathbb{E}[U^r \mid \{x_j^r\}_{j=1}^n] \le \eta_r^2 G^2 S_N$ almost surely. -/
theorem condExp_disagreementU_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hn : 1 ≤ n) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[disagreementU τWorker M ζ g ξ S η xInit r |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ (η r) ^ 2 * G ^ 2 * sumSqSteps (preCommSteps τWorker M) := by
  have hint_lhs : Integrable (disagreementU τWorker M ζ g ξ S η xInit r) P :=
    integrable_disagreementU hindep hbdd τWorker M ζ η xInit r
  have hint_u (i : Fin n) : Integrable (fun ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_uDrift hindep hbdd τWorker M ζ η xInit r i).aestronglyMeasurable).mp
      (memLp_uDrift hindep hbdd τWorker M ζ η xInit r i)
  have hint_rhs : Integrable (fun ω ↦ ∑ i : Fin n, ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2)
      P := integrable_finsetSum Finset.univ fun i _ ↦ hint_u i
  have hpt :
      disagreementU τWorker M ζ g ξ S η xInit r ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n, ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [disagreementU_def]
      exact disagreementVec_le_sum_norm_sq hn _
  have hmono := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r) hint_lhs hint_rhs hpt
  have hcsum :
      P[fun ω ↦ ∑ i : Fin n, ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        ∑ i : Fin n, P[fun ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] := by
    rw [show (fun ω ↦ ∑ i : Fin n, ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) =
        ∑ i : Fin n, fun ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 from
      (funext fun ω ↦ Finset.sum_apply ω Finset.univ
        (fun i ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2)).symm]
    exact condExp_finsetSum (fun i _ ↦ hint_u i) _
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      P[fun ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
        fun _ ↦ (η r) ^ 2 * ((preCommSteps τWorker M i : ℝ)) ^ 2 * G ^ 2 := by
    intro i _
    have hu_eq :
        (fun ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) =
          fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i (preCommSteps τWorker M i) ω -
            xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 := by
      funext ω; rw [uDrift_apply, yRound_apply]
    rw [hu_eq]
    refine condExp_norm_sq_wLocal_sub_xRound_le hindep hbdd τWorker M ζ η xInit r i
      (preCommSteps τWorker M i) ?_
    rw [totalLocalSteps_apply]
    exact Nat.le_add_right _ _
  have hsum_le := eventuallyLE_finset_sum Finset.univ hcoord
  filter_upwards [hmono, hcsum, hsum_le] with ω h1 h2 h3
  simp only [Finset.sum_apply] at h2 h3 ⊢
  rw [h2] at h1
  calc
    P[disagreementU τWorker M ζ g ξ S η xInit r | xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ ∑ i : Fin n,
            P[fun ω ↦ ‖uDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
              xRoundSigma τWorker M ζ g ξ S η xInit r] ω := h1
    _ ≤ ∑ i : Fin n, (η r) ^ 2 * ((preCommSteps τWorker M i : ℝ)) ^ 2 * G ^ 2 := h3
    _ = (η r) ^ 2 * G ^ 2 * sumSqSteps (preCommSteps τWorker M) := by
      rw [sumSqSteps_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Conditional overlap drift disagreement bound:
$\mathbb{E}[V^r \mid \{x_j^r\}_{j=1}^n] \le \eta_r^2 G^2 S_Q$ almost surely. -/
theorem condExp_disagreementV_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hn : 1 ≤ n) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[disagreementV τWorker M ζ g ξ S η xInit r |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ (η r) ^ 2 * G ^ 2 * sumSqSteps (overlapSteps τWorker ζ) := by
  have hint_lhs : Integrable (disagreementV τWorker M ζ g ξ S η xInit r) P :=
    integrable_disagreementV hindep hbdd τWorker M ζ η xInit r
  have hint_v (i : Fin n) : Integrable (fun ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_vDrift hindep hbdd τWorker M ζ η xInit r i).aestronglyMeasurable).mp
      (memLp_vDrift hindep hbdd τWorker M ζ η xInit r i)
  have hint_rhs : Integrable (fun ω ↦ ∑ i : Fin n, ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2)
      P := integrable_finsetSum Finset.univ fun i _ ↦ hint_v i
  have hpt :
      disagreementV τWorker M ζ g ξ S η xInit r ≤ᵐ[P]
        fun ω ↦ ∑ i : Fin n, ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [disagreementV_def]
      exact disagreementVec_le_sum_norm_sq hn _
  have hmono := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r) hint_lhs hint_rhs hpt
  have hcsum :
      P[fun ω ↦ ∑ i : Fin n, ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
        ∑ i : Fin n, P[fun ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] := by
    rw [show (fun ω ↦ ∑ i : Fin n, ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) =
        ∑ i : Fin n, fun ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 from
      (funext fun ω ↦ Finset.sum_apply ω Finset.univ
        (fun i ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2)).symm]
    exact condExp_finsetSum (fun i _ ↦ hint_v i) _
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      P[fun ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
        fun _ ↦ (η r) ^ 2 * ((overlapSteps τWorker ζ i : ℝ)) ^ 2 * G ^ 2 := by
    intro i _
    let N_i := preCommSteps τWorker M i
    let H_i := totalLocalSteps τWorker M ζ i
    have hNH : N_i ≤ H_i := by
      dsimp only [N_i, H_i]
      rw [totalLocalSteps_apply]
      exact Nat.le_add_right _ _
    have hv_eq :
        (fun ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2) =
          fun ω ↦ ‖η r • ∑ s ∈ Finset.Ico N_i H_i,
            g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2 := by
      funext ω
      rw [vDrift_apply, zRound_apply, yRound_apply, wLocal_eq_xRound_sub_sum,
        wLocal_eq_xRound_sub_sum, sub_sub_sub_cancel_left, ← neg_sub (η r • _), norm_neg,
        ← smul_sub, ← Finset.sum_Ico_eq_sub _ hNH]
    have hint_vi : Integrable (fun ω ↦ ‖η r • ∑ s ∈ Finset.Ico N_i H_i,
        g i (wLocal τWorker M ζ g ξ S η xInit r i s ω) (ξ r i s ω)‖ ^ 2) P := by
      rw [← hv_eq]; exact hint_v i
    rw [hv_eq]
    have hbound := condExp_norm_sq_smul_sum_stochGrad_le hindep hbdd τWorker M ζ η xInit r i
      (Finset.Ico N_i H_i) (fun s hs ↦ (Finset.mem_Ico.mp hs).2) hint_vi
    have hcard : (Finset.Ico N_i H_i).card = overlapSteps τWorker ζ i := by
      rw [Nat.card_Ico,
        show H_i = N_i + overlapSteps τWorker ζ i from totalLocalSteps_apply _ _ _ _,
        Nat.add_sub_cancel_left]
    simpa only [hcard] using hbound
  have hsum_le := eventuallyLE_finset_sum Finset.univ hcoord
  filter_upwards [hmono, hcsum, hsum_le] with ω h1 h2 h3
  simp only [Finset.sum_apply] at h2 h3 ⊢
  rw [h2] at h1
  calc
    P[disagreementV τWorker M ζ g ξ S η xInit r | xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ ∑ i : Fin n,
            P[fun ω ↦ ‖vDrift τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
              xRoundSigma τWorker M ζ g ξ S η xInit r] ω := h1
    _ ≤ ∑ i : Fin n, (η r) ^ 2 * ((overlapSteps τWorker ζ i : ℝ)) ^ 2 * G ^ 2 := h3
    _ = (η r) ^ 2 * G ^ 2 * sumSqSteps (overlapSteps τWorker ζ) := by
      rw [sumSqSteps_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Summed within-round local drift bound:
$\sum_{i=1}^n \sum_{t=0}^{H_i - 1}
\mathbb{E}[\|w_{i,t}^r - x_i^r\|^2 \mid \{x_j^r\}_{j=1}^n] \le \eta_r^2 G^2 \Psi_H$
almost surely. -/
theorem sum_condExp_norm_sq_wLocal_sub_xRound_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hindep : AreSamplesAndMasksIndep P ξ S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (r : ℕ) :
    ∑ i : Fin n, ∑ t ∈ Finset.range (totalLocalSteps τWorker M ζ i),
        P[fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
            xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun _ ↦ (η r) ^ 2 * G ^ 2 * psiDrift (totalLocalSteps τWorker M ζ) := by
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∑ t ∈ Finset.range (totalLocalSteps τWorker M ζ i),
        P[fun ω ↦ ‖wLocal τWorker M ζ g ξ S η xInit r i t ω -
            xRound τWorker M ζ g ξ S η xInit r ω i‖ ^ 2 |
          xRoundSigma τWorker M ζ g ξ S η xInit r]) ≤ᵐ[P]
        fun _ ↦ ∑ t ∈ Finset.range (totalLocalSteps τWorker M ζ i),
          (η r) ^ 2 * (t : ℝ) ^ 2 * G ^ 2 := by
    intro i _
    refine eventuallyLE_finset_sum _ fun t ht ↦ ?_
    exact condExp_norm_sq_wLocal_sub_xRound_le hindep hbdd τWorker M ζ η xInit r i t
      (Finset.mem_range.mp ht).le
  refine (eventuallyLE_finset_sum Finset.univ hrow).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  refine le_of_eq ?_
  rw [psiDrift_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

end WithinRoundDrift

end Papers.arxiv_2605_20866
