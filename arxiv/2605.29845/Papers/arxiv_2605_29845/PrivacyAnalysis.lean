module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.PrivacyComposition
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.StochasticSequences

/-!
# Local Differential Privacy Analysis (Theorem 2, Remarks 3–4, and Erratum 6)

Formalizes the finite-horizon and infinite-horizon $(0, \delta^i)$-local differential privacy
guarantees for Algorithm 1 in `arXiv:2605.29845` (Section 3.2), built on top of
`PrivacyComposition`, `GraphConsensus`, and `StochasticSequences`:

1. **Canonical Lemma 4 tracker constants (`trackerBoundConst`, `trackerDecayRate`,
   `eigenvectorTracker_inv_sub_le`, `theorem2SensConst`)**: extracts canonical $(C_z, P_z)$ from
   `lemma4_eigenvectorTracker_inv_bound` under `HasSpanningTreeWeights` and
   `HasPositiveLeftEigenvector` (Erratum 1).
2. **Theorem 2(1) (`theorem2_finite_horizon_ldp`)**: finite-horizon $(0, \delta^i)$-LDP under the
   threshold condition on $d_0^i$.
3. **Theorem 2(2) and Remarks 3–4 (`sensitivityDecayConst`,
   `localAgent_infinite_sensitivity_bound`, `localAgentInfiniteSensitivity`,
   `localAgentInfiniteSensitivity_le`, `theorem2_infinite_horizon_ldp`,
   `remark3_infinite_horizon_achievable_and_monotone`, `remark4_unified_dp_budget`)**: coupled
   polynomial sensitivity decay $O((t+1)^{-(1+\nu)})$ via Lemma 5, Definition 4 infinite-horizon
   sensitivity bound, infinite-horizon $(0, \delta^i)$-LDP, achievability and strict monotonicity
   in $d_0^i$, and unified privacy budgets.
4. **Erratum 6 counterexamples (`erratum6_finite_sum_T1_delta_gt_one`,
   `erratum6_finite_sum_T0_counterexample`)**: formalizes the counterexamples showing that
   replacing the infinite sum $\sum_{t=0}^\infty$ in Theorem 2(2) by the printed finite sum
   $\sum_{t=0}^{T-1}$ fails both at $T = 1$ ($\delta_{\mathrm{inf}} > 1$) and at $T = 0$
   (violating $(0, \delta)$-LDP for every $\delta < 1$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `...tex`: Section 3.2 Definition 4 (`definition 4`,
  `definition_sensitivity`), Theorem 2 (`theorem 2`), Remark 3, and Remark 4.
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

noncomputable section

section TrackerBounds

/-- Canonical prefactor $C_z > 0$ from Lemma 4 (`lemma4_eigenvectorTracker_inv_bound`). -/
def trackerBoundConst {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) : ℝ :=
  Classical.choose (lemma4_eigenvectorTracker_inv_bound hRC hPos).2

/-- Defining equation for `trackerBoundConst`. -/
lemma trackerBoundConst_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) :
    trackerBoundConst R C hRC hPos =
      Classical.choose (lemma4_eigenvectorTracker_inv_bound hRC hPos).2 := by
  rfl

/-- Strict positivity of the canonical Lemma 4 prefactor `trackerBoundConst`. -/
lemma trackerBoundConst_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) :
    0 < trackerBoundConst R C hRC hPos :=
  (Classical.choose_spec (lemma4_eigenvectorTracker_inv_bound hRC hPos).2).1

/-- Canonical geometric decay base $P_z \in (0, 1)$ from Lemma 4
(`lemma4_eigenvectorTracker_inv_bound`). -/
def trackerDecayRate {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) : ℝ :=
  Classical.choose (Classical.choose_spec (lemma4_eigenvectorTracker_inv_bound hRC hPos).2).2

/-- Defining equation for `trackerDecayRate`. -/
lemma trackerDecayRate_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) :
    trackerDecayRate R C hRC hPos =
      Classical.choose
        (Classical.choose_spec (lemma4_eigenvectorTracker_inv_bound hRC hPos).2).2 := by
  rfl

/-- Membership of `trackerDecayRate` in the open interval `(0, 1)`. -/
lemma trackerDecayRate_mem_Ioo {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) :
    trackerDecayRate R C hRC hPos ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec
    (Classical.choose_spec (lemma4_eigenvectorTracker_inv_bound hRC hPos).2).2).1

/-- Geometric convergence bound $|(m [z_t^i]_i)^{-1} - u_i^{-1}| \le C_z P_z^t$ with the
canonical Lemma 4 constants `trackerBoundConst` and `trackerDecayRate`. -/
lemma eigenvectorTracker_inv_sub_le {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (i : Fin m) (t : ℕ) :
    |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤
      trackerBoundConst R C hRC hPos * trackerDecayRate R C hRC hPos ^ t :=
  (Classical.choose_spec
    (Classical.choose_spec (lemma4_eigenvectorTracker_inv_bound hRC hPos).2).2).2 i t

end TrackerBounds

section FiniteHorizonLDP

/-- **Theorem 2(1) (Finite-Horizon $(0, \delta^i)$-LDP)**: For any finite horizon $T$, if
$\sum_{t=0}^{T-1} (\varrho_{t,\psi}^i + \varrho_{t,\theta}^i)(t+1)^{\varsigma^i} \le d_0^i$,
then agent $i$'s $T$-step quantized release mechanism achieves $(0, \delta^i)$-LDP with
$\delta^i = \sum_{t=0}^{T-1} (\varrho_{t,\psi}^i + \varrho_{t,\theta}^i) / d_t^i \le 1$. -/
theorem theorem2_finite_horizon_ldp {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hGrad : HasBoundedGradL1 gradL d_l)
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ} (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (dflt : Data) (T : ℕ)
    (hd0_bound : ∑ t ∈ Finset.range T,
      (varrhoPsi C d_l lam0 nu i t +
        varrhoTheta R C d_l lam0 nu
          (trackerBoundConst R C hRC hPos) (trackerDecayRate R C hRC hPos)
          (leftPerronVec R C hRC i) i t) *
        ((t : ℝ) + 1) ^ sigma i ≤ d0 i) :
    let C_z := trackerBoundConst R C hRC hPos
    let P_z := trackerDecayRate R C hRC hPos
    let δ_i : ℝ := ∑ t ∈ Finset.range T,
      (varrhoPsi C d_l lam0 nu i t +
        varrhoTheta R C d_l lam0 nu C_z P_z (leftPerronVec R C hRC i) i t) /
        quantStepsize (d0 i) (sigma i) t
    0 ≤ δ_i ∧ δ_i ≤ 1 ∧
      IsZeroDeltaLDP IsAdjacentDataset
        (localReleaseLawFinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in dflt T) δ_i := by
  obtain ⟨hlam0, _, _, hd0, _, _, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  have hCz : 0 < trackerBoundConst R C hRC hPos := trackerBoundConst_pos hRC hPos
  have hPz : trackerDecayRate R C hRC hPos ∈ Set.Ioo (0 : ℝ) 1 :=
    trackerDecayRate_mem_Ioo hRC hPos
  have hu_pos := leftPerronVec_pos_of_hasPositiveLeftEigenvector hRC hPos i
  set C_z := trackerBoundConst R C hRC hPos
  set P_z := trackerDecayRate R C hRC hPos
  set u_i := leftPerronVec R C hRC i
  set ρ : ℕ → ℝ := fun t ↦
    varrhoPsi C d_l lam0 nu i t + varrhoTheta R C d_l lam0 nu C_z P_z u_i i t
  have hρ_nn : ∀ t, 0 ≤ ρ t := fun t ↦
    add_nonneg (varrhoPsi_nonneg hRC hdl.le hlam0.le i t)
      (varrhoTheta_nonneg hRC hdl.le hlam0.le hCz.le hPz.1.le i t)
  have hd_pos : ∀ t, 0 < quantStepsize (d0 i) (sigma i) t := fun t ↦ by
    rw [quantStepsize_apply]; exact div_pos (hd0 i) (by positivity)
  set δ_i : ℝ := ∑ t ∈ Finset.range T, ρ t / quantStepsize (d0 i) (sigma i) t
  have hδ_nn : 0 ≤ δ_i := Finset.sum_nonneg fun t _ ↦ div_nonneg (hρ_nn t) (hd_pos t).le
  have hδ_le_one : δ_i ≤ 1 := by
    have hδ_eq : δ_i = (∑ t ∈ Finset.range T, ρ t * ((t : ℝ) + 1) ^ sigma i) / d0 i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [quantStepsize_apply, div_div_eq_mul_div]
    rw [hδ_eq, div_le_one (hd0 i)]; exact hd0_bound
  have hstep_fin (D : Fin T → Data) : ∀ t : Fin T, IsProbabilityMeasure
      (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in
        (extendDataset dflt D) t.1) := fun t ↦
    isProbabilityMeasure_localReleaseLawStep R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in
      (extendDataset dflt D) t.1
  have hprob : ∀ D : Fin T → Data, IsProbabilityMeasure
      (localReleaseLawFinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in dflt T D) := fun D ↦
    isProbabilityMeasure_localReleaseLawFinite R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in dflt T D
  refine ⟨hδ_nn, hδ_le_one, ?_⟩
  rw [isZeroDeltaLDP_iff_isApproxIndistinguishable (Adj := IsAdjacentDataset) fun _ _ h ↦ by
    obtain ⟨k, hne, heq⟩ := isAdjacentDataset_iff.mp h
    exact isAdjacentDataset_iff.mpr ⟨k, hne.symm, fun p hp ↦ (heq p hp).symm⟩]
  refine ⟨hδ_nn, hδ_le_one, hprob, fun D D' _ ↦ ?_⟩
  have := hstep_fin D
  have := hstep_fin D'
  rw [localReleaseLawFinite_def, localReleaseLawFinite_def]
  have hfin := isApproxIndistinguishable_pi_zero
    (P := fun t : Fin T ↦ localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in
      (extendDataset dflt D) t.1)
    (Q := fun t : Fin T ↦ localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in
      (extendDataset dflt D') t.1)
    (fun t : Fin T ↦ div_nonneg (hρ_nn t.1) (hd_pos t.1).le)
    (fun t : Fin T ↦ ?_)
  · rwa [Fin.sum_univ_eq_sum_range (fun t ↦ ρ t / quantStepsize (d0 i) (sigma i) t)] at hfin
  · have hsens := localAgent_sensitivity_bounds hRC hGrad hlam0 (nu := nu) hCz.le hPz.1.le
      hu_pos.ne' i (eigenvectorTracker_inv_sub_le hRC hPos i) θ₀ ψ₀ qθ_in qψ_in
      (extendDataset dflt D) (extendDataset dflt D') t.1
    rw [localReleaseLawStep_def, localReleaseLawStep_def]
    have hpair := isApproxIndistinguishable_quantizerPair (hd_pos t.1)
      (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in (extendDataset dflt D) t.1)
      (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in (extendDataset dflt D') t.1)
      (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in (extendDataset dflt D) t.1)
      (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in (extendDataset dflt D') t.1)
    refine hpair.mono le_rfl (div_le_div_of_nonneg_right ?_ (hd_pos t.1).le)
    linarith [hsens.1, hsens.2]

end FiniteHorizonLDP

section InfiniteHorizonLDPAndRemarks

private lemma localAgent_psi_coupled_bound {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l L : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) (hL_pos : 0 < L)
    (hLip : ∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    {lam0 nu : ℝ} (hlam0 : 0 < lam0) (i : Fin m)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    {D D' : ℕ → Data} {k : ℕ} (hadj : ∀ p : ℕ, p ≠ k → D p = D' p) (t : ℕ) :
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1)) ≤
      (1 - |C i i|) * vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
        localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) +
        (Real.sqrt (d : ℝ) * L * (t : ℝ) * algoStepSize lam0 nu t / ((t : ℝ) + 1)) *
          vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
            localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) +
        2 * d_l * algoStepSize lam0 nu t / ((t : ℝ) + 1) := by
  classical
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have h1C_eq : |1 + C i i| = 1 - |C i i| := by rw [abs_of_pos hC.2, abs_of_neg hC.1]; ring
  have hlam_pos : 0 < algoStepSize lam0 nu t := by rw [algoStepSize_apply]; positivity
  obtain ⟨_, hbd⟩ := hasBoundedGradL1_iff.mp hGrad
  set ψt := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t
  set ψt' := localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t
  set θt := localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t
  set θt' := localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t
  let gdiff := onlineLocalGrad gradL (fun _ ↦ D) i t θt -
    onlineLocalGrad gradL (fun _ ↦ D') i t θt'
  have hdiff : localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D (t + 1) -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' (t + 1) =
      (1 + C i i) • (ψt - ψt') + algoStepSize lam0 nu t • gdiff := by
    simp only [localAgentPsi_succ, ψt, ψt', θt, θt', gdiff, smul_sub]; abel
  have hsum_split :
      ∑ p ∈ Finset.range (t + 1), vecL1Norm (gradL i θt (D p) - gradL i θt' (D' p)) ≤
        (t : ℝ) * (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) + 2 * d_l := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (t + 1)) (fun p ↦ p = k)]
    have hneq_bound :
        ∑ p ∈ (Finset.range (t + 1)).filter (fun p ↦ ¬ p = k),
          vecL1Norm (gradL i θt (D p) - gradL i θt' (D' p)) ≤
          (t : ℝ) * (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) := by
      calc ∑ p ∈ (Finset.range (t + 1)).filter (fun p ↦ ¬ p = k),
              vecL1Norm (gradL i θt (D p) - gradL i θt' (D' p))
          ≤ ∑ _p ∈ (Finset.range (t + 1)).filter (fun p ↦ ¬ p = k),
              (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) := Finset.sum_le_sum fun p hp ↦ by
            rw [hadj p (Finset.mem_filter.mp hp).2]
            calc vecL1Norm (gradL i θt (D' p) - gradL i θt' (D' p))
                ≤ Real.sqrt (d : ℝ) * ‖gradL i θt (D' p) - gradL i θt' (D' p)‖ :=
                  vecL1Norm_le_sqrt_mul_norm _
              _ ≤ Real.sqrt (d : ℝ) * (L * ‖θt - θt'‖) :=
                  mul_le_mul_of_nonneg_left (hLip i (D' p) θt θt') (Real.sqrt_nonneg _)
              _ ≤ Real.sqrt (d : ℝ) * (L * vecL1Norm (θt - θt')) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (norm_le_vecL1Norm _) hL_pos.le) (Real.sqrt_nonneg _)
              _ = Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt') := by ring
        _ = (((Finset.range (t + 1)).filter (fun p ↦ ¬ p = k)).card : ℝ) *
              (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (t : ℝ) * (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) := by
            by_cases hk_lt : k < t + 1
            · refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL_pos.le) (vecL1Norm_nonneg _))
              have hfilt : (Finset.range (t + 1)).filter (fun p ↦ ¬ p = k) =
                  (Finset.range (t + 1)).erase k := by ext p; simp [and_comm]
              rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr hk_lt), Finset.card_range]
              simp
            · have hθ_eq : θt = θt' :=
                (localAgent_eq_of_prefix_eq R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in
                  fun p hp ↦ hadj p (by omega)).1
              rw [hθ_eq, sub_self]; simp [vecL1Norm_apply]
    have heq_bound :
        ∑ p ∈ (Finset.range (t + 1)).filter (fun p ↦ p = k),
          vecL1Norm (gradL i θt (D p) - gradL i θt' (D' p)) ≤ 2 * d_l := by
      have hcard_le : ((Finset.range (t + 1)).filter (fun p ↦ p = k)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
          rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      calc ∑ p ∈ (Finset.range (t + 1)).filter (fun p ↦ p = k),
              vecL1Norm (gradL i θt (D p) - gradL i θt' (D' p))
          ≤ ∑ _p ∈ (Finset.range (t + 1)).filter (fun p ↦ p = k), (2 * d_l) :=
            Finset.sum_le_sum fun p _ ↦ by
              linarith [vecL1Norm_sub_le (gradL i θt (D p)) (gradL i θt' (D' p)),
                hbd i (D p) θt, hbd i (D' p) θt']
        _ = (((Finset.range (t + 1)).filter (fun p ↦ p = k)).card : ℝ) * (2 * d_l) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (2 * d_l) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = 2 * d_l := one_mul _
    linarith
  have hgrad_bound :
      vecL1Norm gdiff ≤
        ((t : ℝ) * (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) + 2 * d_l) / ((t : ℝ) + 1) := by
    simp only [gdiff, onlineLocalGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [vecL1Norm_smul, abs_of_pos (by positivity), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((vecL1Norm_sum_le _ _).trans hsum_split) (by positivity)
  rw [hdiff]
  calc vecL1Norm ((1 + C i i) • (ψt - ψt') + algoStepSize lam0 nu t • gdiff)
      ≤ vecL1Norm ((1 + C i i) • (ψt - ψt')) + vecL1Norm (algoStepSize lam0 nu t • gdiff) :=
        vecL1Norm_add_le _ _
    _ = (1 - |C i i|) * vecL1Norm (ψt - ψt') + algoStepSize lam0 nu t * vecL1Norm gdiff := by
        rw [vecL1Norm_smul, vecL1Norm_smul, h1C_eq, abs_of_pos hlam_pos]
    _ ≤ (1 - |C i i|) * vecL1Norm (ψt - ψt') +
          algoStepSize lam0 nu t *
            (((t : ℝ) * (Real.sqrt (d : ℝ) * L * vecL1Norm (θt - θt')) + 2 * d_l) /
              ((t : ℝ) + 1)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hgrad_bound hlam_pos.le) _
    _ = (1 - |C i i|) * vecL1Norm (ψt - ψt') +
          (Real.sqrt (d : ℝ) * L * (t : ℝ) * algoStepSize lam0 nu t / ((t : ℝ) + 1)) *
            vecL1Norm (θt - θt') +
          2 * d_l * algoStepSize lam0 nu t / ((t : ℝ) + 1) := by ring

private def sensitivityDecayAux {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (d : ℕ) (d_l L lam0 nu C_z P_z u_i : ℝ) (i : Fin m) :
    ℝ × ℝ × ℕ × ℝ :=
  let c1 : ℝ := min (|R i i| / 4) (|C i i| / 4)
  let c0 : ℝ := (4 - 2 * c1) / (|u_i| * (|C i i| - 2 * c1))
  let t0 : ℕ :=
    @dite ℕ (∃ N : ℕ, ∀ t ≥ N,
        (C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu t ≤ |R i i| / 2 ∧
        (2 - |C i i|) * C_z * P_z ^ t ≤ c0 * |C i i| / 2)
      (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)
  let η0 : ℝ := 2 * d_l * lam0 * (C_z + c0)
  let vBound (t : ℕ) : ℝ :=
    varrhoTheta R C d_l lam0 nu C_z P_z u_i i t +
      (c0 - 1 / |u_i|) * varrhoPsi C d_l lam0 nu i t
  let cTail : ℝ := lemma5RepairedConst c1 (1 + nu) η0 (vBound t0) t0 * η0
  let cInit : ℝ := ∑ t ∈ Finset.range (t0 + 1), vBound t * ((t : ℝ) + 1) ^ (1 + nu)
  let cV : ℝ := max cTail (cInit + 1)
  let cSens : ℝ := (1 + 1 / (c0 - 1 / |u_i|)) * cV
  (c1, c0, t0, cSens)

/-- Uniform polynomial sensitivity decay constant `C_sens > 0` in Theorem 2(2) such that
$\|\theta_t^i(D) - \theta_t^i(D')\|_1 + \|\psi_t^i(D) - \psi_t^i(D')\|_1 \le
C_{\mathrm{sens}} / (t + 1)^{1 + \nu}$ for all $t \in \mathbb{N}$ and adjacent dataset streams. -/
def sensitivityDecayConst {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (d : ℕ) (d_l L lam0 nu C_z P_z u_i : ℝ) (i : Fin m) : ℝ :=
  (sensitivityDecayAux R C d d_l L lam0 nu C_z P_z u_i i).2.2.2

/-- Strict lower bound `1 < sensitivityDecayConst ...` under Assumption 4 and nonnegative
parameters. -/
lemma one_lt_sensitivityDecayConst {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (d : ℕ) {d_l L lam0 nu C_z P_z u_i : ℝ}
    (hdl : 0 ≤ d_l) (hlam0 : 0 ≤ lam0) (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z)
    (hu_ne : u_i ≠ 0) (i : Fin m) :
    1 < sensitivityDecayConst R C d d_l L lam0 nu C_z P_z u_i i := by
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have hC_abs_lt : |C i i| < 1 := by rw [abs_of_neg hC.1]; linarith
  have hu_abs_pos : 0 < |u_i| := abs_pos.mpr hu_ne
  set c1 : ℝ := min (|R i i| / 4) (|C i i| / 4)
  have hC_sub_pos : 0 < |C i i| - 2 * c1 := by
    have hC_pos : 0 < |C i i| := abs_pos.mpr hC.1.ne
    linarith [min_le_right (|R i i| / 4) (|C i i| / 4)]
  set c0 : ℝ := (4 - 2 * c1) / (|u_i| * (|C i i| - 2 * c1))
  have hcoeff_psi_pos : 0 < c0 - 1 / |u_i| := by
    have heq : c0 - 1 / |u_i| = (4 - |C i i|) / (|u_i| * (|C i i| - 2 * c1)) := by
      dsimp [c0]; field_simp [hu_abs_pos.ne', hC_sub_pos.ne']; ring
    rw [heq]; exact div_pos (by linarith) (mul_pos hu_abs_pos hC_sub_pos)
  let vBound : ℕ → ℝ := fun t ↦
    varrhoTheta R C d_l lam0 nu C_z P_z u_i i t +
      (c0 - 1 / |u_i|) * varrhoPsi C d_l lam0 nu i t
  have hvBound_nn : ∀ t, 0 ≤ vBound t := fun t ↦
    add_nonneg (varrhoTheta_nonneg hRC hdl hlam0 hCz hPz i t)
      (mul_nonneg hcoeff_psi_pos.le (varrhoPsi_nonneg hRC hdl hlam0 i t))
  rw [sensitivityDecayConst, sensitivityDecayAux]
  dsimp only
  set t0 : ℕ := @dite ℕ (∃ N : ℕ, ∀ t ≥ N,
      (C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu t ≤ |R i i| / 2 ∧
      (2 - |C i i|) * C_z * P_z ^ t ≤ c0 * |C i i| / 2)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)
  set cInit : ℝ := ∑ t ∈ Finset.range (t0 + 1), vBound t * ((t : ℝ) + 1) ^ (1 + nu)
  have hcInit_nn : 0 ≤ cInit :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hvBound_nn t) (by positivity)
  have hcV_ge_one : 1 ≤ max (lemma5RepairedConst c1 (1 + nu)
      (2 * d_l * lam0 * (C_z + c0)) (vBound t0) t0 * (2 * d_l * lam0 * (C_z + c0))) (cInit + 1) :=
    (by linarith : (1 : ℝ) ≤ cInit + 1).trans (le_max_right _ _)
  have hfac_gt_one : 1 < 1 + 1 / (c0 - 1 / |u_i|) := by
    have : 0 < 1 / (c0 - 1 / |u_i|) := one_div_pos.mpr hcoeff_psi_pos
    linarith
  exact one_lt_mul_of_lt_of_le hfac_gt_one hcV_ge_one

/-- Positivity of `sensitivityDecayConst` under Assumption 4 and nonnegative parameters. -/
lemma sensitivityDecayConst_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (d : ℕ) {d_l L lam0 nu C_z P_z u_i : ℝ}
    (hdl : 0 ≤ d_l) (hlam0 : 0 ≤ lam0) (hCz : 0 ≤ C_z) (hPz : 0 ≤ P_z)
    (hu_ne : u_i ≠ 0) (i : Fin m) :
    0 < sensitivityDecayConst R C d d_l L lam0 nu C_z P_z u_i i :=
  zero_lt_one.trans (one_lt_sensitivityDecayConst hRC d hdl hlam0 hCz hPz hu_ne i)

/-- Canonical Theorem 2(2) polynomial sensitivity decay constant instantiated with the Lemma 4
tracker constants `trackerBoundConst` and `trackerDecayRate`. -/
def theorem2SensConst {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (d : ℕ) (d_l L lam0 nu : ℝ) (i : Fin m) : ℝ :=
  sensitivityDecayConst R C d d_l L lam0 nu
    (trackerBoundConst R C hRC hPos) (trackerDecayRate R C hRC hPos)
    (leftPerronVec R C hRC i) i

/-- Defining equation for `theorem2SensConst`. -/
lemma theorem2SensConst_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (d : ℕ) (d_l L lam0 nu : ℝ) (i : Fin m) :
    theorem2SensConst R C hRC hPos d d_l L lam0 nu i =
      sensitivityDecayConst R C d d_l L lam0 nu
        (trackerBoundConst R C hRC hPos) (trackerDecayRate R C hRC hPos)
        (leftPerronVec R C hRC i) i := by
  rfl

/-- Strict lower bound `1 < theorem2SensConst ...` under Assumption 4, positive left Perron
eigenvector, and nonnegative `d_l, lam0`. -/
lemma one_lt_theorem2SensConst {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (d : ℕ) {d_l lam0 : ℝ} (hdl : 0 ≤ d_l) (hlam0 : 0 ≤ lam0) (L nu : ℝ) (i : Fin m) :
    1 < theorem2SensConst R C hRC hPos d d_l L lam0 nu i :=
  one_lt_sensitivityDecayConst hRC d hdl hlam0
    (trackerBoundConst_pos hRC hPos).le (trackerDecayRate_mem_Ioo hRC hPos).1.le
    (leftPerronVec_pos_of_hasPositiveLeftEigenvector hRC hPos i).ne' i

/-- Positivity of `theorem2SensConst`. -/
lemma theorem2SensConst_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (d : ℕ) {d_l lam0 : ℝ} (hdl : 0 ≤ d_l) (hlam0 : 0 ≤ lam0) (L nu : ℝ) (i : Fin m) :
    0 < theorem2SensConst R C hRC hPos d d_l L lam0 nu i :=
  zero_lt_one.trans (one_lt_theorem2SensConst hRC hPos d hdl hlam0 L nu i)

/-- Coupled polynomial decay of sensitivity over the infinite horizon (Eqs. (32)–(36)). -/
theorem localAgent_infinite_sensitivity_bound {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l L : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) (hL_pos : 0 < L)
    (hLip : ∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    (lam0 nu : ℝ) (hlam0 : 0 < lam0) (hnu_pos : 0 < nu)
    (C_z P_z u_i : ℝ) (hCz : 0 < C_z) (hPz : P_z ∈ Set.Ioo (0 : ℝ) 1) (hu_ne : u_i ≠ 0)
    (i : Fin m)
    (hz : ∀ t : ℕ, |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - u_i⁻¹| ≤ C_z * P_z ^ t)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) :
    0 < sensitivityDecayConst R C d d_l L lam0 nu C_z P_z u_i i ∧
    ∀ {D D' : ℕ → Data}, (∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p) →
      ∀ t : ℕ,
        vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
          localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) +
        vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
          localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t) ≤
          sensitivityDecayConst R C d d_l L lam0 nu C_z P_z u_i i / ((t : ℝ) + 1) ^ (1 + nu) := by
  classical
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  have hR := (hasSpanningTreeWeights_iff.mp hRC).2.2.1 i
  have hC := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.1 i
  have hR_abs_pos : 0 < |R i i| := abs_pos.mpr hR.1.ne
  have hC_abs_pos : 0 < |C i i| := abs_pos.mpr hC.1.ne
  have hC_abs_lt : |C i i| < 1 := by rw [abs_of_neg hC.1]; linarith
  have hu_abs_pos : 0 < |u_i| := abs_pos.mpr hu_ne
  set c1 : ℝ := min (|R i i| / 4) (|C i i| / 4)
  have hc1_pos : 0 < c1 := lt_min (by linarith) (by linarith)
  have hc1_lt_half : c1 < 1 / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hc1_in : c1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc1_pos, by linarith⟩
  have hC_sub_pos : 0 < |C i i| - 2 * c1 := by linarith [min_le_right (|R i i| / 4) (|C i i| / 4)]
  set c0 : ℝ := (4 - 2 * c1) / (|u_i| * (|C i i| - 2 * c1))
  have hc0_pos : 0 < c0 := div_pos (by linarith) (mul_pos hu_abs_pos hC_sub_pos)
  have hcoeff_psi_pos : 0 < c0 - 1 / |u_i| := by
    have heq : c0 - 1 / |u_i| = (4 - |C i i|) / (|u_i| * (|C i i| - 2 * c1)) := by
      dsimp [c0]; field_simp [hu_abs_pos.ne', hC_sub_pos.ne']; ring
    rw [heq]; exact div_pos (by linarith) (mul_pos hu_abs_pos hC_sub_pos)
  have hex_T0 : ∃ N : ℕ, ∀ t ≥ N,
      (C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu t ≤ |R i i| / 2 ∧
      (2 - |C i i|) * C_z * P_z ^ t ≤ c0 * |C i i| / 2 := by
    have hlim1 : Tendsto (fun t : ℕ ↦ (C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu t)
        atTop (𝓝 0) := by
      simpa using (tendsto_algoStepSize_zero hnu_pos).const_mul ((C_z + c0) * Real.sqrt (d : ℝ) * L)
    have hlim2 : Tendsto (fun t : ℕ ↦ (2 - |C i i|) * C_z * P_z ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hPz.1.le hPz.2).const_mul
        ((2 - |C i i|) * C_z)
    obtain ⟨N1, hN1⟩ :=
      (hlim1.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < |R i i| / 2))).exists_forall_of_atTop
    obtain ⟨N2, hN2⟩ :=
      (hlim2.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < c0 * |C i i| / 2))).exists_forall_of_atTop
    exact ⟨max N1 N2, fun t ht ↦
      ⟨(hN1 t ((le_max_left _ _).trans ht)).le, (hN2 t ((le_max_right _ _).trans ht)).le⟩⟩
  set t0 : ℕ := Nat.find hex_T0
  have ht0_spec : ∀ t ≥ t0,
      (C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu t ≤ |R i i| / 2 ∧
      (2 - |C i i|) * C_z * P_z ^ t ≤ c0 * |C i i| / 2 := Nat.find_spec hex_T0
  set η0 : ℝ := 2 * d_l * lam0 * (C_z + c0)
  have hη0_pos : 0 < η0 := by positivity
  set vBound : ℕ → ℝ := fun t ↦
    varrhoTheta R C d_l lam0 nu C_z P_z u_i i t +
      (c0 - 1 / |u_i|) * varrhoPsi C d_l lam0 nu i t
  have hvBound_nn : ∀ t, 0 ≤ vBound t := fun t ↦
    add_nonneg (varrhoTheta_nonneg hRC hdl.le hlam0.le hCz.le hPz.1.le i t)
      (mul_nonneg hcoeff_psi_pos.le (varrhoPsi_nonneg hRC hdl.le hlam0.le i t))
  set cTail : ℝ := lemma5RepairedConst c1 (1 + nu) η0 (vBound t0) t0 * η0
  set cInit : ℝ := ∑ t ∈ Finset.range (t0 + 1), vBound t * ((t : ℝ) + 1) ^ (1 + nu)
  set cV : ℝ := max cTail (cInit + 1)
  set cSens : ℝ := (1 + 1 / (c0 - 1 / |u_i|)) * cV
  have hcInit_nn : 0 ≤ cInit :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hvBound_nn t) (by positivity)
  have hcV_pos : 0 < cV := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcSens_eq : sensitivityDecayConst R C d d_l L lam0 nu C_z P_z u_i i = cSens := by
    rw [sensitivityDecayConst, sensitivityDecayAux]
    exact congrArg (fun n ↦ (1 + 1 / (c0 - 1 / |u_i|)) *
      max (lemma5RepairedConst c1 (1 + nu) η0 (vBound n) n * η0)
        ((∑ t ∈ Finset.range (n + 1), vBound t * ((t : ℝ) + 1) ^ (1 + nu)) + 1))
      (dite_eq_left hex_T0)
  rw [hcSens_eq]
  refine ⟨mul_pos (by positivity) hcV_pos, fun {D D'} ⟨k, _, hadj⟩ t ↦ ?_⟩
  set Δθ : ℕ → ℝ := fun s ↦ vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D s -
    localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' s)
  set Δψ : ℕ → ℝ := fun s ↦ vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D s -
    localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' s)
  set V : ℕ → ℝ := fun s ↦ Δθ s + (c0 - 1 / |u_i|) * Δψ s
  have hV_nn : ∀ s, 0 ≤ V s := fun s ↦
    add_nonneg (vecL1Norm_nonneg _) (mul_nonneg hcoeff_psi_pos.le (vecL1Norm_nonneg _))
  have hV_le_vBound : ∀ s, V s ≤ vBound s := fun s ↦ by
    have hsens := localAgent_sensitivity_bounds hRC hGrad hlam0 (nu := nu) hCz.le hPz.1.le hu_ne
      i hz θ₀ ψ₀ qθ_in qψ_in D D' s
    exact add_le_add hsens.2 (mul_le_mul_of_nonneg_left hsens.1 hcoeff_psi_pos.le)
  have hV_rec : ∀ s ≥ t0, V (s + 1) ≤ (1 - c1) * V s + η0 / ((s : ℝ) + 1) ^ (1 + nu) := by
    intro s hs
    have hψ_step := localAgent_psi_coupled_bound hRC hGrad hL_pos hLip hlam0 (nu := nu) i θ₀ ψ₀
      qθ_in qψ_in hadj s
    have hθ_step := localAgent_theta_step_bound hRC gradL lam0 nu hCz.le hPz.1.le hu_ne i hz θ₀ ψ₀
      qθ_in qψ_in D D' s
    change Δψ (s + 1) ≤ (1 - |C i i|) * Δψ s +
      (Real.sqrt (d : ℝ) * L * (s : ℝ) * algoStepSize lam0 nu s / ((s : ℝ) + 1)) * Δθ s +
      2 * d_l * algoStepSize lam0 nu s / ((s : ℝ) + 1) at hψ_step
    change Δθ (s + 1) ≤ (1 - |R i i|) * Δθ s +
      (C_z * P_z ^ s + 1 / |u_i|) * (Δψ (s + 1) + Δψ s) at hθ_step
    have hPz_le1 : P_z ^ s ≤ 1 := pow_le_one₀ hPz.1.le hPz.2.le
    have hs_div_le1 : (s : ℝ) / ((s : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hlam_nn : 0 ≤ algoStepSize lam0 nu s := by rw [algoStepSize_apply]; positivity
    have hθ_coeff : (1 - |R i i|) + (C_z + c0) * (Real.sqrt (d : ℝ) * L * (s : ℝ) *
        algoStepSize lam0 nu s / ((s : ℝ) + 1)) ≤ 1 - c1 := by
      have h1 : (C_z + c0) * (Real.sqrt (d : ℝ) * L * (s : ℝ) *
          algoStepSize lam0 nu s / ((s : ℝ) + 1)) ≤
          (C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu s := by
        rw [show (C_z + c0) * (Real.sqrt (d : ℝ) * L * (s : ℝ) *
              algoStepSize lam0 nu s / ((s : ℝ) + 1)) =
            ((C_z + c0) * Real.sqrt (d : ℝ) * L * algoStepSize lam0 nu s) *
              ((s : ℝ) / ((s : ℝ) + 1)) by ring]
        exact (mul_le_mul_of_nonneg_left hs_div_le1 (by positivity)).trans_eq (mul_one _)
      have hc1_leR : c1 ≤ |R i i| / 4 := min_le_left _ _
      linarith [(ht0_spec s hs).1]
    have hψ_coeff : (2 - |C i i|) * C_z * P_z ^ s + c0 * (1 - |C i i|) + 1 / |u_i| ≤
        (1 - c1) * (c0 - 1 / |u_i|) := by
      have hid : c0 * (1 - |C i i| / 2) + 1 / |u_i| = (1 - c1) * (c0 - 1 / |u_i|) := by
        dsimp [c0]; field_simp [hu_abs_pos.ne', hC_sub_pos.ne']; ring
      linarith [(ht0_spec s hs).2]
    have hnoise : (C_z * P_z ^ s + c0) * (2 * d_l * algoStepSize lam0 nu s / ((s : ℝ) + 1)) ≤
        η0 / ((s : ℝ) + 1) ^ (1 + nu) := by
      have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have hlam_div : algoStepSize lam0 nu s / ((s : ℝ) + 1) = lam0 / ((s : ℝ) + 1) ^ (1 + nu) := by
        rw [algoStepSize_apply, div_div, Real.rpow_add hs1_pos, Real.rpow_one, mul_comm]
      calc (C_z * P_z ^ s + c0) * (2 * d_l * algoStepSize lam0 nu s / ((s : ℝ) + 1))
          ≤ (C_z * 1 + c0) * (2 * d_l * algoStepSize lam0 nu s / ((s : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right
              (add_le_add_left (mul_le_mul_of_nonneg_left hPz_le1 hCz.le) c0) (by positivity)
        _ = η0 / ((s : ℝ) + 1) ^ (1 + nu) := by
            rw [show 2 * d_l * algoStepSize lam0 nu s / ((s : ℝ) + 1) =
              2 * d_l * (algoStepSize lam0 nu s / ((s : ℝ) + 1)) by ring, hlam_div]
            dsimp [η0]; ring
    have hPz_term : C_z * P_z ^ s * (Real.sqrt (d : ℝ) * L * (s : ℝ) *
        algoStepSize lam0 nu s / ((s : ℝ) + 1)) ≤
        C_z * (Real.sqrt (d : ℝ) * L * (s : ℝ) * algoStepSize lam0 nu s / ((s : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hPz_le1 hCz.le).trans_eq (mul_one C_z))
        (by positivity)
    have hcomb : V (s + 1) ≤
        ((1 - |R i i|) + (C_z + c0) * (Real.sqrt (d : ℝ) * L * (s : ℝ) *
          algoStepSize lam0 nu s / ((s : ℝ) + 1))) * Δθ s +
        ((2 - |C i i|) * C_z * P_z ^ s + c0 * (1 - |C i i|) + 1 / |u_i|) * Δψ s +
        (C_z * P_z ^ s + c0) * (2 * d_l * algoStepSize lam0 nu s / ((s : ℝ) + 1)) := by
      have hmul_ψ := mul_le_mul_of_nonneg_left hψ_step
        (add_nonneg (mul_nonneg hCz.le (pow_nonneg hPz.1.le s)) hc0_pos.le)
      have hPz_mul := mul_le_mul_of_nonneg_right hPz_term
        (vecL1Norm_nonneg (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D s -
          localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' s))
      dsimp [V]; linarith
    calc V (s + 1)
        ≤ (1 - c1) * Δθ s + ((1 - c1) * (c0 - 1 / |u_i|)) * Δψ s +
            η0 / ((s : ℝ) + 1) ^ (1 + nu) :=
          hcomb.trans (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right hθ_coeff (vecL1Norm_nonneg _))
            (mul_le_mul_of_nonneg_right hψ_coeff (vecL1Norm_nonneg _))) hnoise)
      _ = (1 - c1) * V s + η0 / ((s : ℝ) + 1) ^ (1 + nu) := by dsimp [V]; ring
  have hV_bound : V t ≤ cV / ((t : ℝ) + 1) ^ (1 + nu) := by
    by_cases ht : t0 ≤ t
    · have hl5 := lemma5_linear_decay_bound V hV_nn hc1_in hη0_pos (by linarith) t0 hV_rec t ht
      have hconst_mono : lemma5RepairedConst c1 (1 + nu) η0 (V t0) t0 * η0 ≤ cTail := by
        dsimp [cTail]; refine mul_le_mul_of_nonneg_right ?_ hη0_pos.le
        simp only [lemma5RepairedConst_apply]
        have hr_pos : 0 < 1 - c1 := sub_pos.mpr hc1_in.2
        have hlog : 0 < -Real.log (1 - c1) :=
          neg_pos.mpr (Real.log_neg hr_pos (sub_lt_self 1 hc1_in.1))
        gcongr; exact hV_le_vBound t0
      calc V t
          ≤ (lemma5RepairedConst c1 (1 + nu) η0 (V t0) t0 * η0) / ((t : ℝ) + 1) ^ (1 + nu) := by
            convert hl5 using 1; ring
        _ ≤ cTail / ((t : ℝ) + 1) ^ (1 + nu) :=
            div_le_div_of_nonneg_right hconst_mono (by positivity)
        _ ≤ cV / ((t : ℝ) + 1) ^ (1 + nu) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hterm : vBound t * ((t : ℝ) + 1) ^ (1 + nu) ≤ cInit :=
        Finset.single_le_sum (f := fun s : ℕ ↦ vBound s * ((s : ℝ) + 1) ^ (1 + nu))
          (fun s _ ↦ mul_nonneg (hvBound_nn s) (by positivity))
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.not_le.mp ht)))
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (hV_le_vBound t) (by positivity)).trans
        (hterm.trans ((by linarith : cInit ≤ cInit + 1).trans (le_max_right _ _)))
  have hΔθ_le : Δθ t ≤ V t := by
    dsimp [V]; linarith [mul_nonneg hcoeff_psi_pos.le (vecL1Norm_nonneg
      (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
        localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t))]
  have hΔψ_le : Δψ t ≤ V t / (c0 - 1 / |u_i|) := by
    rw [le_div_iff₀ hcoeff_psi_pos]; dsimp [V]; linarith [vecL1Norm_nonneg
      (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t -
        localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t)]
  calc Δθ t + Δψ t ≤ V t + V t / (c0 - 1 / |u_i|) := add_le_add hΔθ_le hΔψ_le
    _ = (1 + 1 / (c0 - 1 / |u_i|)) * V t := by ring
    _ ≤ (1 + 1 / (c0 - 1 / |u_i|)) * (cV / ((t : ℝ) + 1) ^ (1 + nu)) :=
        mul_le_mul_of_nonneg_left hV_bound (by positivity)
    _ = cSens / ((t : ℝ) + 1) ^ (1 + nu) := by dsimp [cSens]; ring

private lemma summable_and_tsum_quantized_poly_decay {C_sens d0_i nu sigma_i : ℝ}
    (hd0_pos : 0 < d0_i) (hsig_nu : sigma_i < nu) :
    Summable (fun t : ℕ ↦ (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize d0_i sigma_i t) ∧
    (∑' t : ℕ, (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize d0_i sigma_i t) =
      (∑' t : ℕ, C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma_i)) / d0_i := by
  have hterm_eq (t : ℕ) : (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize d0_i sigma_i t =
      (C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma_i)) * d0_i⁻¹ := by
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [quantStepsize_apply, Real.rpow_sub ht1_pos]
    field_simp [hd0_pos.ne', (Real.rpow_pos_of_pos ht1_pos (1 + nu)).ne',
      (Real.rpow_pos_of_pos ht1_pos sigma_i).ne']
  have hsumm_base : Summable (fun t : ℕ ↦ C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma_i)) :=
    (((summable_polyStepSize_iff (p := 1 + nu - sigma_i) one_pos one_pos).mpr
      (by linarith)).mul_left C_sens).congr fun t ↦ by rw [polyStepSize_apply]; ring
  refine ⟨(hsumm_base.mul_right d0_i⁻¹).congr fun t ↦ (hterm_eq t).symm, ?_⟩
  rw [funext hterm_eq, tsum_mul_right, div_eq_mul_inv]

/-- **Theorem 2(2) (Infinite-Horizon $(0, \delta^i)$-LDP)**: Under Assumptions 2–4 and
$\sum_{t=0}^\infty C_{\mathrm{sens}} / (t + 1)^{1 + \nu - \varsigma^i} \le d_0^i$, agent $i$'s
infinite-horizon quantized release mechanism achieves $(0, \delta^i)$-LDP with $\delta^i \le 1$. -/
theorem theorem2_infinite_horizon_ldp {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l L : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) (hL_pos : 0 < L)
    (hLip : ∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ} (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (hd0_bound : ∑' t : ℕ,
      theorem2SensConst R C hRC hPos d d_l L lam0 nu i /
        ((t : ℝ) + 1) ^ (1 + nu - sigma i) ≤ d0 i) :
    let C_sens := theorem2SensConst R C hRC hPos d d_l L lam0 nu i
    let δ_inf : ℝ := ∑' t : ℕ,
      (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize (d0 i) (sigma i) t
    0 < C_sens ∧
      Summable (fun t : ℕ ↦ (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) /
        quantStepsize (d0 i) (sigma i) t) ∧
      0 ≤ δ_inf ∧ δ_inf ≤ 1 ∧
      IsZeroDeltaLDP
        (fun D D' : ℕ → Data ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
        (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in) δ_inf := by
  obtain ⟨hlam0, hnu1, _, hd0, _, _, hsigma_nu⟩ := isValidAlgoParams_iff.mp hParams
  have hCz : 0 < trackerBoundConst R C hRC hPos := trackerBoundConst_pos hRC hPos
  have hPz : trackerDecayRate R C hRC hPos ∈ Set.Ioo (0 : ℝ) 1 :=
    trackerDecayRate_mem_Ioo hRC hPos
  have hu_pos := leftPerronVec_pos_of_hasPositiveLeftEigenvector hRC hPos i
  obtain ⟨hCsens_pos, hsens_all⟩ := localAgent_infinite_sensitivity_bound hRC hGrad hL_pos hLip
    lam0 nu hlam0 (by linarith) (trackerBoundConst R C hRC hPos) (trackerDecayRate R C hRC hPos)
    (leftPerronVec R C hRC i) hCz hPz hu_pos.ne' i (eigenvectorTracker_inv_sub_le hRC hPos i)
    θ₀ ψ₀ qθ_in qψ_in
  rw [← theorem2SensConst_def R C hRC hPos d d_l L lam0 nu i] at hCsens_pos hsens_all
  set C_sens := theorem2SensConst R C hRC hPos d d_l L lam0 nu i
  obtain ⟨hsumm, hδ_eq⟩ := summable_and_tsum_quantized_poly_decay
    (C_sens := C_sens) (hd0 i) (hsigma_nu i)
  set δ_inf : ℝ := ∑' t : ℕ,
    (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize (d0 i) (sigma i) t
  have hd_pos : ∀ t, 0 < quantStepsize (d0 i) (sigma i) t := fun t ↦ by
    rw [quantStepsize_apply]; exact div_pos (hd0 i) (by positivity)
  have hδ_nn : 0 ≤ δ_inf :=
    tsum_nonneg fun t ↦ div_nonneg (div_nonneg hCsens_pos.le (by positivity)) (hd_pos t).le
  have hδ_le_one : δ_inf ≤ 1 := by rw [hδ_eq, div_le_one (hd0 i)]; exact hd0_bound
  have hstep_prob (D : ℕ → Data) : ∀ t : ℕ, IsProbabilityMeasure
      (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t) :=
    isProbabilityMeasure_localReleaseLawStep R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in D
  have hprob : ∀ D : ℕ → Data, IsProbabilityMeasure
      (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D) := fun D ↦
    isProbabilityMeasure_localReleaseLawInfinite R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in D
  refine ⟨hCsens_pos, hsumm, hδ_nn, hδ_le_one, ?_⟩
  rw [isZeroDeltaLDP_iff_isApproxIndistinguishable
    (Adj := fun D D' : ℕ → Data ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
    (fun _ _ ⟨k, hne, heq⟩ ↦ ⟨k, hne.symm, fun p hp ↦ (heq p hp).symm⟩)]
  refine ⟨hδ_nn, hδ_le_one, hprob, fun D D' hAdj ↦ ?_⟩
  have := hstep_prob D; have := hstep_prob D'
  rw [localReleaseLawInfinite_def, localReleaseLawInfinite_def]
  refine isApproxIndistinguishable_infinitePi_zero
    (fun t ↦ div_nonneg (div_nonneg hCsens_pos.le (by positivity)) (hd_pos t).le) hsumm fun t ↦ ?_
  rw [localReleaseLawStep_def, localReleaseLawStep_def]
  have hpair := isApproxIndistinguishable_quantizerPair (hd_pos t)
    (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)
    (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t)
    (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)
    (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D' t)
  exact hpair.mono le_rfl (div_le_div_of_nonneg_right (hsens_all hAdj t) (hd_pos t).le)

/-- **Remark 3**: For any target privacy budget $\delta_{\mathrm{target}} \in (0, 1]$, there
exists an initial quantization stepsize $d_0^i > 0$ achieving infinite-horizon
$(0, \delta_{\mathrm{target}})$-LDP, and the infinite-horizon privacy bound $\delta_{\mathrm{inf}}$
is strictly decreasing in $d_0^i > 0$. -/
theorem remark3_infinite_horizon_achievable_and_monotone {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l L : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) (hL_pos : 0 < L)
    (hLip : ∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ} (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) :
    let C_sens := theorem2SensConst R C hRC hPos d d_l L lam0 nu i
    let S_i : ℝ := ∑' t : ℕ, C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma i)
    0 < S_i ∧
      (∀ δ_target ∈ Set.Ioc (0 : ℝ) 1, ∃ d0_i > 0,
        S_i / d0_i = δ_target ∧
        IsZeroDeltaLDP
          (fun D D' : ℕ → Data ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
          (localReleaseLawInfinite R C gradL lam0 nu
            (Function.update d0 i d0_i) sigma i θ₀ ψ₀ qθ_in qψ_in) δ_target) ∧
      (∀ d0_1 d0_2 : ℝ, 0 < d0_1 → d0_1 < d0_2 → S_i / d0_2 < S_i / d0_1) := by
  classical
  obtain ⟨hlam0, hnu1, hnu2, hd0, hsig1, hsig2, hsig_nu⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  have hCsens_pos : 0 < theorem2SensConst R C hRC hPos d d_l L lam0 nu i :=
    theorem2SensConst_pos hRC hPos d hdl.le hlam0.le L nu i
  set C_sens := theorem2SensConst R C hRC hPos d d_l L lam0 nu i
  have hsumm_S : Summable (fun t : ℕ ↦ C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma i)) :=
    (((summable_polyStepSize_iff (p := 1 + nu - sigma i) one_pos one_pos).mpr
      (by linarith [hsig_nu i])).mul_left C_sens).congr fun t ↦ by rw [polyStepSize_apply]; ring
  set S_i : ℝ := ∑' t : ℕ, C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma i)
  have hSi_pos : 0 < S_i := by
    have h0 : 0 < C_sens / (((0 : ℕ) : ℝ) + 1) ^ (1 + nu - sigma i) := by
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]; exact hCsens_pos
    exact h0.trans_le (hsumm_S.le_tsum 0 fun t _ ↦ div_nonneg hCsens_pos.le (by positivity))
  refine ⟨hSi_pos, fun δ_target ⟨hδ0, hδ1⟩ ↦ ?_,
    fun d0_1 d0_2 hd1 h12 ↦ div_lt_div_of_pos_left hSi_pos hd1 h12⟩
  refine ⟨S_i / δ_target, div_pos hSi_pos hδ0, div_div_cancel₀ hSi_pos.ne', ?_⟩
  have hParams' : IsValidAlgoParams lam0 nu (Function.update d0 i (S_i / δ_target)) sigma := by
    rw [isValidAlgoParams_iff]; refine ⟨hlam0, hnu1, hnu2, fun j ↦ ?_, hsig1, hsig2, hsig_nu⟩
    by_cases hji : j = i
    · subst hji; simp [div_pos hSi_pos hδ0]
    · simp [hji, hd0 j]
  obtain ⟨_, _, _, _, hldp⟩ := theorem2_infinite_horizon_ldp hRC hPos hGrad hL_pos hLip hParams'
    i θ₀ ψ₀ qθ_in qψ_in (by simpa [Function.update_self] using le_div_self hSi_pos.le hδ0 hδ1)
  have hδ_eq := (summable_and_tsum_quantized_poly_decay
    (C_sens := C_sens) (div_pos hSi_pos hδ0) (hsig_nu i)).2
  simp only [Function.update_self] at hldp; rw [div_div_cancel₀ hSi_pos.ne'] at hδ_eq
  rwa [hδ_eq] at hldp

/-- **Remark 4 (Unified Privacy Budget)**: When all agents adopt a uniform quantization stepsize
$d_t^i = d_{0,\mathrm{unif}} / (t + 1)^{\varsigma_{\mathrm{unif}}}$ exceeding every agent's
threshold, all agents simultaneously achieve $(0, \delta)$-LDP over the infinite horizon with a
unified privacy budget $\delta \le 1$. -/
theorem remark4_unified_dp_budget {m d : ℕ} [Nonempty (Fin m)] {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l L : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) (hL_pos : 0 < L)
    (hLip : ∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    {lam0 nu d0_unif sigma_unif : ℝ} (hlam0 : 0 < lam0) (hnu1 : 1 / 2 < nu) (hnu2 : nu < 1)
    (hsig1 : 1 / 2 < sigma_unif) (hsig2 : sigma_unif < 1) (hsig_nu : sigma_unif < nu)
    (hd0_unif_pos : 0 < d0_unif)
    (hd0_unif : ∀ i : Fin m, ∑' t : ℕ,
      theorem2SensConst R C hRC hPos d d_l L lam0 nu i /
        ((t : ℝ) + 1) ^ (1 + nu - sigma_unif) ≤ d0_unif)
    (θ₀ ψ₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : Fin m → ℕ → Fin m → EuclideanSpace ℝ (Fin d)) :
    let δ_unif : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦
      ∑' t : ℕ, (theorem2SensConst R C hRC hPos d d_l L lam0 nu i /
        ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize d0_unif sigma_unif t
    0 ≤ δ_unif ∧ δ_unif ≤ 1 ∧
      ∀ i : Fin m, IsZeroDeltaLDP
        (fun D D' : ℕ → Data ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
        (localReleaseLawInfinite R C gradL lam0 nu (fun _ ↦ d0_unif) (fun _ ↦ sigma_unif)
          i (θ₀ i) (ψ₀ i) (qθ_in i) (qψ_in i)) δ_unif := by
  have hParams : IsValidAlgoParams lam0 nu (fun _ : Fin m ↦ d0_unif) (fun _ ↦ sigma_unif) :=
    isValidAlgoParams_iff.mpr ⟨hlam0, hnu1, hnu2, fun _ ↦ hd0_unif_pos, fun _ ↦ hsig1,
      fun _ ↦ hsig2, fun _ ↦ hsig_nu⟩
  let δ_agent : Fin m → ℝ := fun i ↦
    ∑' t : ℕ, (theorem2SensConst R C hRC hPos d d_l L lam0 nu i /
      ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize d0_unif sigma_unif t
  have hagent : ∀ i : Fin m, 0 ≤ δ_agent i ∧ δ_agent i ≤ 1 ∧
      IsZeroDeltaLDP
        (fun D D' : ℕ → Data ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
        (localReleaseLawInfinite R C gradL lam0 nu (fun _ ↦ d0_unif) (fun _ ↦ sigma_unif)
          i (θ₀ i) (ψ₀ i) (qθ_in i) (qψ_in i)) (δ_agent i) := by
    intro i
    obtain ⟨_, _, h0, h1, hldp⟩ := theorem2_infinite_horizon_ldp hRC hPos hGrad hL_pos hLip hParams
      i (θ₀ i) (ψ₀ i) (qθ_in i) (qψ_in i) (hd0_unif i)
    exact ⟨h0, h1, hldp⟩
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  set δ_unif : ℝ := Finset.univ.sup' Finset.univ_nonempty δ_agent
  have hδ_nn : 0 ≤ δ_unif :=
    (hagent i₀).1.trans (Finset.le_sup' δ_agent (Finset.mem_univ i₀))
  have hδ_le_one : δ_unif ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty δ_agent fun i _ ↦ (hagent i).2.1
  refine ⟨hδ_nn, hδ_le_one, fun i ↦ ?_⟩
  obtain ⟨_, _, hprob, hldp⟩ := isZeroDeltaLDP_iff.mp (hagent i).2.2
  rw [isZeroDeltaLDP_iff]
  refine ⟨hδ_nn, hδ_le_one, hprob, fun D D' hAdj S hS ↦ (hldp hAdj S hS).trans ?_⟩
  exact add_le_add_right (Finset.le_sup' δ_agent (Finset.mem_univ i))
    ((localReleaseLawInfinite R C gradL lam0 nu (fun _ ↦ d0_unif) (fun _ ↦ sigma_unif)
      i (θ₀ i) (ψ₀ i) (qθ_in i) (qψ_in i) D').real S)

/-- **Definition 4 (Infinite-horizon algorithm sensitivity)**: Total $\ell_1$-sensitivity
$\Delta_t^i = \sup_{\mathrm{Adj}(\mathcal{D}^i, \mathcal{D}'^i)}
(\|\theta_t^i(\mathcal{D}^i) - \theta_t^i(\mathcal{D}'^i)\|_1 +
\|\psi_t^i(\mathcal{D}^i) - \psi_t^i(\mathcal{D}'^i)\|_1 + \|z_t^i - z_t^i\|_1)$
of agent `i`'s state at iteration `t` over infinite-horizon adjacent dataset streams. -/
def localAgentInfiniteSensitivity {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : ℝ :=
  sSup ((fun p : (ℕ → Data) × (ℕ → Data) ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.1 t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.2 t) +
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.1 t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.2 t) +
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
    {p : (ℕ → Data) × (ℕ → Data) |
      ∃ k : ℕ, p.1 k ≠ p.2 k ∧ ∀ q : ℕ, q ≠ k → p.1 q = p.2 q})

/-- Defining equation for `localAgentInfiniteSensitivity`. -/
lemma localAgentInfiniteSensitivity_def {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (lam0 nu : ℝ) (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    localAgentInfiniteSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in t =
      sSup ((fun p : (ℕ → Data) × (ℕ → Data) ↦
        vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.1 t -
          localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.2 t) +
        vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.1 t -
          localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.2 t) +
        ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
        {p : (ℕ → Data) × (ℕ → Data) |
          ∃ k : ℕ, p.1 k ≠ p.2 k ∧ ∀ q : ℕ, q ≠ k → p.1 q = p.2 q}) := by
  rfl

/-- Polynomial decay bound on `localAgentInfiniteSensitivity` in terms of `theorem2SensConst`. -/
theorem localAgentInfiniteSensitivity_le {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l L : ℝ} (hGrad : HasBoundedGradL1 gradL d_l) (hL_pos : 0 < L)
    (hLip : ∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ} (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    localAgentInfiniteSensitivity R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in t ≤
      theorem2SensConst R C hRC hPos d d_l L lam0 nu i / ((t : ℝ) + 1) ^ (1 + nu) := by
  obtain ⟨hlam0, hnu1, _, _, _, _, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hGrad
  have hCsens_pos : 0 < theorem2SensConst R C hRC hPos d d_l L lam0 nu i :=
    theorem2SensConst_pos hRC hPos d hdl.le hlam0.le L nu i
  have hCz : 0 < trackerBoundConst R C hRC hPos := trackerBoundConst_pos hRC hPos
  have hPz : trackerDecayRate R C hRC hPos ∈ Set.Ioo (0 : ℝ) 1 :=
    trackerDecayRate_mem_Ioo hRC hPos
  have hu_pos := leftPerronVec_pos_of_hasPositiveLeftEigenvector hRC hPos i
  obtain ⟨_, hsens_all⟩ := localAgent_infinite_sensitivity_bound hRC hGrad hL_pos hLip
    lam0 nu hlam0 (by linarith) (trackerBoundConst R C hRC hPos) (trackerDecayRate R C hRC hPos)
    (leftPerronVec R C hRC i) hCz hPz hu_pos.ne' i (eigenvectorTracker_inv_sub_le hRC hPos i)
    θ₀ ψ₀ qθ_in qψ_in
  rw [← theorem2SensConst_def R C hRC hPos d d_l L lam0 nu i] at hsens_all
  rw [localAgentInfiniteSensitivity_def]
  set S : Set ℝ := (fun p : (ℕ → Data) × (ℕ → Data) ↦
    vecL1Norm (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.1 t -
      localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.2 t) +
    vecL1Norm (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.1 t -
      localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in p.2 t) +
    ∑ j : Fin m, |eigenvectorTracker R t i j - eigenvectorTracker R t i j|) ''
    {p : (ℕ → Data) × (ℕ → Data) |
      ∃ k : ℕ, p.1 k ≠ p.2 k ∧ ∀ q : ℕ, q ≠ k → p.1 q = p.2 q}
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [sub_self, abs_zero, Finset.sum_const_zero, add_zero]
    exact hsens_all hp t
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact div_nonneg hCsens_pos.le (by positivity)

end InfiniteHorizonLDPAndRemarks

section Erratum6Counterexamples

/-- **Erratum 6 ($T = 1$ budget overflow)**: When the infinite sum in Theorem 2(2) is replaced by
the printed finite sum $\sum_{t=0}^{T-1}$ at $T = 1$ with $d_0^i = C_{\mathrm{sens}}$, the printed
condition holds with equality while the true infinite-horizon series satisfies
$\delta_{\mathrm{inf}} > 1$, so $(0, \delta_{\mathrm{inf}})$-LDP cannot hold. -/
theorem erratum6_finite_sum_T1_delta_gt_one {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    {d_l L lam0 nu : ℝ} (hdl : 0 < d_l) (hlam0 : 0 < lam0)
    {d0 sigma : Fin m → ℝ} (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (i : Fin m) (hd0_eq : d0 i = theorem2SensConst R C hRC hPos d d_l L lam0 nu i)
    (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) :
    let C_sens := theorem2SensConst R C hRC hPos d d_l L lam0 nu i
    let δ_inf : ℝ := ∑' t : ℕ,
      (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize (d0 i) (sigma i) t
    (∑ t ∈ Finset.range 1, C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma i) ≤ d0 i) ∧
      1 < δ_inf ∧
      ¬ IsZeroDeltaLDP
        (fun D D' : ℕ → Data ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
        (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in) δ_inf := by
  obtain ⟨_, _, _, hd0, _, _, hsigma_nu⟩ := isValidAlgoParams_iff.mp hParams
  have hCsens_pos : 0 < theorem2SensConst R C hRC hPos d d_l L lam0 nu i :=
    theorem2SensConst_pos hRC hPos d hdl.le hlam0.le L nu i
  set C_sens := theorem2SensConst R C hRC hPos d d_l L lam0 nu i
  set f : ℕ → ℝ := fun t ↦
    (C_sens / ((t : ℝ) + 1) ^ (1 + nu)) / quantStepsize (d0 i) (sigma i) t
  have hfin_le : ∑ t ∈ Finset.range 1, C_sens / ((t : ℝ) + 1) ^ (1 + nu - sigma i) ≤ d0 i := by
    rw [Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    exact hd0_eq.symm.le
  obtain ⟨hsumm, _⟩ := summable_and_tsum_quantized_poly_decay
    (C_sens := C_sens) (hd0 i) (hsigma_nu i)
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t ↦ by
    dsimp [f]; rw [quantStepsize_apply]
    exact div_nonneg (div_nonneg hCsens_pos.le (by positivity))
      (div_nonneg (hd0 i).le (by positivity))
  have hf0 : f 0 = 1 := by
    dsimp [f]; rw [quantStepsize_apply]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    rw [hd0_eq]; exact div_self hCsens_pos.ne'
  have hf1_pos : 0 < f 1 := by
    dsimp [f]; rw [quantStepsize_apply]
    exact div_pos (div_pos hCsens_pos (by positivity)) (div_pos (hd0 i) (by positivity))
  have hsum2_le : f 0 + f 1 ≤ ∑' t : ℕ, f t := by
    simpa [Finset.sum_range_succ] using
      hsumm.sum_le_tsum (Finset.range 2) fun t _ ↦ hf_nn t
  have hgt_one : 1 < ∑' t : ℕ, f t := by linarith
  refine ⟨hfin_le, hgt_one, fun hldp ↦ ?_⟩
  exact not_le_of_gt hgt_one (isZeroDeltaLDP_iff.mp hldp).2.1

private def erratum6R : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℝ) else 1 / 2

private lemma erratum6_hasSpanningTreeWeights :
    HasSpanningTreeWeights erratum6R erratum6R := by
  rw [hasSpanningTreeWeights_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_, ?_⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [erratum6R]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [erratum6R]
  · intro i; fin_cases i <;> simp [erratum6R] <;> norm_num
  · intro i; fin_cases i <;> simp [erratum6R] <;> norm_num
  · intro i; (fin_cases i <;> simp [erratum6R, Fin.sum_univ_two]) <;> norm_num
  · intro i; (fin_cases i <;> simp [erratum6R, Fin.sum_univ_two]) <;> norm_num
  · rw [hasDirectedSpanningTree_iff]; intro i; fin_cases i
    · exact ⟨0, fun _ ↦ 0, by omega, rfl, rfl, fun s ↦ Fin.elim0 s⟩
    · exact ⟨1, ![0, 1], by omega, rfl, rfl, fun s ↦ by fin_cases s; norm_num [erratum6R]⟩
  · rw [hasDirectedSpanningTree_iff]; intro i; fin_cases i
    · exact ⟨0, fun _ ↦ 0, by omega, rfl, rfl, fun s ↦ Fin.elim0 s⟩
    · exact ⟨1, ![0, 1], by omega, rfl, rfl, fun s ↦ by fin_cases s; norm_num [erratum6R]⟩

private lemma erratum6_hasPositiveLeftEigenvector :
    HasPositiveLeftEigenvector erratum6R := by
  rw [hasPositiveLeftEigenvector_iff]
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp, fun j ↦ ?_⟩
  fin_cases j <;> simp [Fin.sum_univ_two, Matrix.add_apply, erratum6R] <;> norm_num

private def erratum6GradL :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ b ↦ WithLp.toLp 2 fun _ ↦ if b then (1 : ℝ) else (-1 : ℝ)

private lemma localReleaseLawInfinite_map_coord0_psi {m d : ℕ} {Data : Type*}
    (R C : Matrix (Fin m) (Fin m) ℝ)
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ} (hd0 : ∀ j, 0 < d0 j)
    (i : Fin m) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin d))
    (qθ_in qψ_in : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (D : ℕ → Data) (t : ℕ) (ℓ : Fin d) :
    (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D).map
        (fun ω ↦ (ω t).2.ofLp ℓ) =
      quantizerMeasure (quantStepsize (d0 i) (sigma i) t)
        ((localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t).ofLp ℓ) := by
  let φ₁ : (ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦ ω t
  let φ₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) := Prod.snd
  let φ₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ q.ofLp ℓ
  have hφ₁ : Measurable φ₁ := measurable_pi_apply t
  have hφ₂ : Measurable φ₂ := measurable_snd
  have hφ₃ : Measurable φ₃ := (measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  have hstep : ∀ s : ℕ, IsProbabilityMeasure
      (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D s) :=
    isProbabilityMeasure_localReleaseLawStep R C gradL hd0 i θ₀ ψ₀ qθ_in qψ_in D
  have h1 : (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D).map φ₁ =
      localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t := by
    rw [localReleaseLawInfinite_def]
    exact Measure.infinitePi_map_eval _ t
  have hd_pos : 0 < quantStepsize (d0 i) (sigma i) t := by
    rw [quantStepsize_apply]; exact div_pos (hd0 i) (by positivity)
  have h2 : (localReleaseLawStep R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in D t).map φ₂ =
      quantizerVecMeasure (quantStepsize (d0 i) (sigma i) t)
        (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t) := by
    have := isProbabilityMeasure_quantizerVecMeasure hd_pos
      (localAgentTheta R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)
    have := isProbabilityMeasure_quantizerVecMeasure hd_pos
      (localAgentPsi R C gradL lam0 nu i θ₀ ψ₀ qθ_in qψ_in D t)
    rw [localReleaseLawStep_def]
    exact Measure.snd_prod
  have h3 : ∀ y : EuclideanSpace ℝ (Fin d),
      (quantizerVecMeasure (quantStepsize (d0 i) (sigma i) t) y).map φ₃ =
        quantizerMeasure (quantStepsize (d0 i) (sigma i) t) (y.ofLp ℓ) := by
    intro y
    have : ∀ k : Fin d,
        IsProbabilityMeasure (quantizerMeasure (quantStepsize (d0 i) (sigma i) t) (y.ofLp k)) :=
      fun k ↦ isProbabilityMeasure_quantizerMeasure hd_pos (y.ofLp k)
    rw [quantizerVecMeasure_def]
    have heq : (⇑(WithLp.equiv 2 (Fin d → ℝ)).symm) = WithLp.toLp 2 := rfl
    rw [heq, Measure.map_map hφ₃ (WithLp.measurable_toLp 2 (Fin d → ℝ))]
    have hcomp : φ₃ ∘ WithLp.toLp 2 = Function.eval ℓ := by ext x; rfl
    rw [hcomp, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
  have hφ_comp : (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ω t).2.ofLp ℓ) = φ₃ ∘ (φ₂ ∘ φ₁) := rfl
  rw [hφ_comp, ← Measure.map_map hφ₃ (hφ₂.comp hφ₁), ← Measure.map_map hφ₂ hφ₁, h1, h2, h3]

/-- **Erratum 6 ($T = 0$ concrete counterexample)**: On a valid $2$-agent network with
`d = 1`, `Data = Bool`, `lam0 = 1`, `nu = 3 / 4`, `sigma = fun _ ↦ 3 / 5`, and
`d0 = fun _ ↦ 1 / 4`, all hypotheses of Theorem 2(2) together with the printed finite-sum
condition at $T = 0$ hold, yet the infinite-horizon series satisfies $\delta_{\mathrm{inf}} > 1$
and `localReleaseLawInfinite` violates $(0, \delta)$-LDP for every $\delta < 1$ (in particular
for $\delta = 1 / 2$). -/
theorem erratum6_finite_sum_T0_counterexample :
    ∃ (R C : Matrix (Fin 2) (Fin 2) ℝ)
      (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
      (gradL : Fin 2 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (d_l L lam0 nu : ℝ) (d0 sigma : Fin 2 → ℝ)
      (i : Fin 2) (θ₀ ψ₀ : EuclideanSpace ℝ (Fin 1))
      (qθ_in qψ_in : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      HasBoundedGradL1 gradL d_l ∧ 0 < L ∧
      (∀ j data θ₁ θ₂, ‖gradL j θ₁ data - gradL j θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖) ∧
      IsValidAlgoParams lam0 nu d0 sigma ∧
      (∑ t ∈ Finset.range 0,
        theorem2SensConst R C hRC hPos 1 d_l L lam0 nu i /
          ((t : ℝ) + 1) ^ (1 + nu - sigma i) ≤ d0 i) ∧
      1 < (∑' t : ℕ,
        (theorem2SensConst R C hRC hPos 1 d_l L lam0 nu i / ((t : ℝ) + 1) ^ (1 + nu)) /
          quantStepsize (d0 i) (sigma i) t) ∧
      ¬ IsZeroDeltaLDP
        (fun D D' : ℕ → Bool ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
        (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in)
        (1 / 2) ∧
      ∀ δ < 1, ¬ IsZeroDeltaLDP
        (fun D D' : ℕ → Bool ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
        (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i θ₀ ψ₀ qθ_in qψ_in) δ := by
  classical
  let d0 : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let sigma : Fin 2 → ℝ := fun _ ↦ 3 / 5
  have hd0_pos : ∀ j : Fin 2, 0 < d0 j := fun _ ↦ by norm_num [d0]
  have hGrad : HasBoundedGradL1 erratum6GradL 1 := by
    rw [hasBoundedGradL1_iff]
    refine ⟨one_pos, fun _ b _ ↦ ?_⟩
    simp only [erratum6GradL, vecL1Norm_apply, Fin.sum_univ_one]
    cases b <;> norm_num
  have hLip : ∀ (j : Fin 2) (data : Bool) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)),
      ‖erratum6GradL j θ₁ data - erratum6GradL j θ₂ data‖ ≤ 1 * ‖θ₁ - θ₂‖ := by
    intro j data θ₁ θ₂
    simp only [erratum6GradL, sub_self, norm_zero, one_mul, norm_nonneg]
  have hParams : IsValidAlgoParams 1 (3 / 4) d0 sigma := by
    rw [isValidAlgoParams_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, hd0_pos,
      fun _ ↦ by norm_num [sigma], fun _ ↦ by norm_num [sigma], fun _ ↦ by norm_num [sigma]⟩
  have hfin0 : ∑ t ∈ Finset.range 0,
      theorem2SensConst erratum6R erratum6R erratum6_hasSpanningTreeWeights
        erratum6_hasPositiveLeftEigenvector 1 1 1 1 (3 / 4) 0 /
        ((t : ℝ) + 1) ^ (1 + (3 / 4 : ℝ) - sigma 0) ≤ d0 0 := by
    simp [d0]
  set C_sens := theorem2SensConst erratum6R erratum6R erratum6_hasSpanningTreeWeights
    erratum6_hasPositiveLeftEigenvector 1 1 1 1 (3 / 4) 0
  have hCsens_gt1 : 1 < C_sens :=
    one_lt_theorem2SensConst erratum6_hasSpanningTreeWeights
      erratum6_hasPositiveLeftEigenvector 1 zero_le_one zero_le_one 1 (3 / 4) 0
  let f : ℕ → ℝ := fun t ↦
    (C_sens / ((t : ℝ) + 1) ^ (1 + (3 / 4 : ℝ))) / quantStepsize (d0 0) (sigma 0) t
  obtain ⟨hsumm, _⟩ := summable_and_tsum_quantized_poly_decay
    (C_sens := C_sens) (hd0_pos 0) (by norm_num [sigma] : sigma 0 < 3 / 4)
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t ↦ by
    dsimp [f]; rw [quantStepsize_apply]
    exact div_nonneg (div_nonneg (by positivity) (by positivity))
      (div_nonneg (hd0_pos 0).le (by positivity))
  have hf0 : f 0 = 4 * C_sens := by
    dsimp [f]; rw [quantStepsize_apply]
    simp only [d0, Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    ring
  have hδ_gt1 : 1 < ∑' t : ℕ, f t := by
    have h0_le : f 0 ≤ ∑' t : ℕ, f t := hsumm.le_tsum 0 fun t _ ↦ hf_nn t
    linarith
  let D : ℕ → Bool := fun _ ↦ true
  let D' : ℕ → Bool := fun k ↦ if k = 0 then false else true
  have hAdj : ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p :=
    ⟨0, by simp [D, D'], fun p hp ↦ by simp [D, D', hp]⟩
  let M := localReleaseLawInfinite erratum6R erratum6R erratum6GradL 1 (3 / 4) d0 sigma 0
    0 0 0 0
  let φ : (ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ := fun ω ↦ (ω 1).2.ofLp 0
  have hφ_meas : Measurable φ :=
    ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))).comp
      (measurable_snd.comp (measurable_pi_apply 1))
  let E : Set (ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := φ ⁻¹' Set.Ioi (0 : ℝ)
  have hE_meas : MeasurableSet E := hφ_meas measurableSet_Ioi
  have hpsi_eval (X : ℕ → Bool) :
      (localAgentPsi erratum6R erratum6R erratum6GradL 1 (3 / 4) 0 0 0 0 0 X 1).ofLp 0 =
        if X 0 then (1 : ℝ) else (-1 : ℝ) := by
    rw [localAgentPsi_succ, localAgentPsi_zero, localAgentTheta_zero, smul_zero, zero_add]
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add, algoStepSize_apply,
      onlineLocalGrad_apply, Nat.cast_zero, zero_add, Real.one_rpow, div_one, Finset.range_one,
      Finset.sum_singleton, one_smul, erratum6GradL]
  set d₁ : ℝ := quantStepsize (d0 0) (sigma 0) 1
  have hd1_pos : 0 < d₁ := by
    dsimp [d₁]; rw [quantStepsize_apply]; exact div_pos (hd0_pos 0) (by positivity)
  have hd1_le : d₁ ≤ 1 / 4 := by
    dsimp [d₁]; rw [quantStepsize_apply]
    have hpow_ge : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) ^ sigma 0 :=
      Real.one_le_rpow (by norm_num) (by norm_num [sigma])
    exact div_le_self (by norm_num [d0]) hpow_ge |>.trans (by norm_num [d0])
  have hMD : (M D).real E = 1 := by
    rw [show E = φ ⁻¹' Set.Ioi 0 from rfl, ← map_measureReal_apply hφ_meas measurableSet_Ioi,
      localReleaseLawInfinite_map_coord0_psi erratum6R erratum6R erratum6GradL hd0_pos 0 0 0 0 0 D
        1 0,
      hpsi_eval D]
    simp only [D, ↓reduceIte]
    have hb := quantizer_grid_bounds hd1_pos 1
    push_cast at hb
    have hn0 : 0 < (quantizerFloorIdx d₁ 1 : ℝ) * d₁ := by linarith
    have hn1 : 0 < ((quantizerFloorIdx d₁ 1 + 1 : ℤ) : ℝ) * d₁ := by push_cast; linarith
    rw [quantizerMeasure_real_apply hd1_pos 1 measurableSet_Ioi]
    change (if 0 < (quantizerFloorIdx d₁ 1 : ℝ) * d₁ then quantizerLowerProb d₁ 1 else 0) +
      (if 0 < ((quantizerFloorIdx d₁ 1 + 1 : ℤ) : ℝ) * d₁ then quantizerUpperProb d₁ 1 else 0) = 1
    rw [ite_eq_left hn0, ite_eq_left hn1, quantizerLowerProb_apply]
    ring
  have hMD' : (M D').real E = 0 := by
    rw [show E = φ ⁻¹' Set.Ioi 0 from rfl, ← map_measureReal_apply hφ_meas measurableSet_Ioi,
      localReleaseLawInfinite_map_coord0_psi erratum6R erratum6R erratum6GradL hd0_pos 0 0 0 0 0 D'
        1 0,
      hpsi_eval D']
    simp only [D', Bool.false_eq_true, ↓reduceIte]
    have hb := quantizer_grid_bounds hd1_pos (-1)
    have hn0 : ¬ 0 < (quantizerFloorIdx d₁ (-1) : ℝ) * d₁ := by linarith
    have hn1 : ¬ 0 < ((quantizerFloorIdx d₁ (-1) + 1 : ℤ) : ℝ) * d₁ := by
      push_cast; linarith
    rw [quantizerMeasure_real_apply hd1_pos (-1) measurableSet_Ioi]
    change (if 0 < (quantizerFloorIdx d₁ (-1) : ℝ) * d₁ then quantizerLowerProb d₁ (-1) else 0) +
      (if 0 < ((quantizerFloorIdx d₁ (-1) + 1 : ℤ) : ℝ) * d₁ then
        quantizerUpperProb d₁ (-1) else 0) = 0
    rw [ite_eq_right hn0, ite_eq_right hn1, add_zero]
  have hnot_lt_one : ∀ δ < 1, ¬ IsZeroDeltaLDP
      (fun A B : ℕ → Bool ↦ ∃ k : ℕ, A k ≠ B k ∧ ∀ p : ℕ, p ≠ k → A p = B p) M δ := by
    intro δ hδ hldp
    have hle := (isZeroDeltaLDP_iff.mp hldp).2.2.2 hAdj E hE_meas
    rw [hMD, hMD'] at hle
    linarith
  exact ⟨erratum6R, erratum6R, erratum6_hasSpanningTreeWeights, erratum6_hasPositiveLeftEigenvector,
    erratum6GradL, 1, 1, 1, 3 / 4, d0, sigma, 0, 0, 0, 0, 0,
    hGrad, one_pos, hLip, hParams, hfin0, hδ_gt1, hnot_lt_one (1 / 2) (by norm_num), hnot_lt_one⟩

end Erratum6Counterexamples

end

end Papers.arxiv_2605_29845
