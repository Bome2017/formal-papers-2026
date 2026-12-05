module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04638.MainBounds

/-!
# Density-Weighted Surrogate and Action Sampling Mismatch

Formalizes Appendix F.7 (Corollary F.12) of Peng, Gordon, and Brantley (`arXiv:2610.04638v1`):

- Exact identity between the windowed product-space RDA surrogate and the single inner product
  against `densityWeightedWindowScore` under `densityWeightedWindowDist`.
- Softmax readout optimality for `densityWeightedWindowScore` on the windowed product-space
  surrogate.
- Action sampling mismatch bound
  $\|Z_t^A - \bar Z_t^W\|_{2, \mu_t} \le 2 C_{\mathrm{loc}} t^{\zeta - 1}$.
- Value bound of Theorem 5.1 restated against the density-weighted surrogate $\bar Z_t^W$,
  incurring an additional $O(T^{\zeta - 1})$ mismatch term.

## Main declarations

- `Papers.«arxiv-2610.04638».window_surrogate_eq`,
  `Papers.«arxiv-2610.04638».densityWeightedWindowScore_softmaxPolicy_maximizes`.
- `Papers.«arxiv-2610.04638».windowL2Norm_replayBayesTarget_sub_densityWeightedWindowScore_le`,
  `Papers.«arxiv-2610.04638».fitted_replay_value_bound_densityWeightedWindowScore`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2610.04638v1`):
- Appendix F.7: `window_surrogate_eq`, `densityWeightedWindowScore_softmaxPolicy_maximizes`.
- Corollary F.12 (Appendix F.7): `windowL2Norm_replayBayesTarget_sub_densityWeightedWindowScore_le`,
  `fitted_replay_value_bound_densityWeightedWindowScore`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2610_04638

section DensityWeightedSurrogate

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Windowed product-space surrogate identity (Appendix F.7):
averaging the advantage inner products over `windowSet ζ t` equals the single inner product
against `densityWeightedWindowScore` under `densityWeightedWindowDist`. -/
theorem window_surrogate_eq (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) (ζ α : ℝ) (t : ℕ) (π : S → PMF A) :
    (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t,
        policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
          (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) π -
      α * policyNegEntropy (densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t) π =
      policyScoreInner (densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t)
          (fun s a ↦ densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) π -
        α * policyNegEntropy (densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t) π := by
  congr 1
  simp only [policyScoreInner_def, densityWeightedWindowDist_apply]
  have hswap : (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t, ∑ s : S,
      stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal =
      ∑ s : S, ∑ k ∈ windowSet ζ t, (windowLen ζ t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set denom := ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s
  by_cases hpos : 0 < denom
  · have hsum_a : ∑ k ∈ windowSet ζ t, (windowLen ζ t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal) =
        ∑ a : A, (windowLen ζ t : ℝ)⁻¹ * (∑ k ∈ windowSet ζ t,
          stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) *
          (π s a).toReal := by
      calc
        ∑ k ∈ windowSet ζ t, (windowLen ζ t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
            ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal)
          = ∑ k ∈ windowSet ζ t, ∑ a : A, (windowLen ζ t : ℝ)⁻¹ *
              (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
                randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) * (π s a).toReal := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : A, ∑ k ∈ windowSet ζ t, (windowLen ζ t : ℝ)⁻¹ *
              (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
                randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) * (π s a).toReal := Finset.sum_comm
        _ = ∑ a : A, (windowLen ζ t : ℝ)⁻¹ * (∑ k ∈ windowSet ζ t,
              stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) *
              (π s a).toReal := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum_a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [densityWeightedWindowScore_def]
    dsimp only
    rw [ite_eq_left hpos]
    have hw_ne : (windowLen ζ t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_windowLen ζ t)).ne'
    have hne : denom ≠ 0 := hpos.ne'
    change (windowLen ζ t : ℝ)⁻¹ * (∑ k ∈ windowSet ζ t,
        stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) *
        (π s a).toReal =
      (windowLen ζ t : ℝ)⁻¹ * denom * ((∑ k ∈ windowSet ζ t,
        stateDist P hγ₀ hγ₁ ρ₀ (πs k) s * randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) / denom *
        (π s a).toReal)
    field_simp [hne, hw_ne]
  · have hnn : ∀ k ∈ windowSet ζ t, 0 ≤ stateDist P hγ₀ hγ₁ ρ₀ (πs k) s :=
      fun k _ ↦ stateDist_nonneg P hγ₀ hγ₁ ρ₀ (πs k) s
    have hden0 : denom = 0 := le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg hnn)
    have hzero : ∀ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hden0
    have hlhs : ∑ k ∈ windowSet ζ t, (windowLen ζ t : ℝ)⁻¹ * (stateDist P hγ₀ hγ₁ ρ₀ (πs k) s *
        ∑ a : A, randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a * (π s a).toReal) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_mul, mul_zero]
    rw [hlhs, hden0, mul_zero, zero_mul]

/-- The softmax readout of `densityWeightedWindowScore` maximizes the windowed product-space
surrogate (Appendix F.7). -/
theorem densityWeightedWindowScore_softmaxPolicy_maximizes [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A)
    (ζ : ℝ) {α : ℝ} (hα : 0 < α) (t : ℕ) (π : S → PMF A) :
    let dW := densityWeightedWindowDist P hγ₀ hγ₁ ρ₀ πs ζ t
    let Zbar := fun s a ↦ densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)
    (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t,
        policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
          (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) π -
      α * policyNegEntropy dW π ≤
      (windowLen ζ t : ℝ)⁻¹ * ∑ k ∈ windowSet ζ t,
          policyScoreInner (stateDist P hγ₀ hγ₁ ρ₀ (πs k))
            (fun s a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) (softmaxPolicy α Zbar) -
        α * policyNegEntropy dW (softmaxPolicy α Zbar) := by
  dsimp only
  rw [window_surrogate_eq, window_surrogate_eq]
  exact softmaxPolicy_maximizes_rda hα (densityWeightedWindowDist_nonneg P hγ₀ hγ₁ ρ₀ πs ζ t) _ π

/-- Corollary F.12 (Part 1, action sampling mismatch bound):
for every `2 ≤ t`,
$\|Z_t^A - \bar Z_t^W\|_{2, \mu_t} \le 2 C_{\mathrm{loc}} t^{\zeta - 1}$. -/
theorem windowL2Norm_replayBayesTarget_sub_densityWeightedWindowScore_le (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi ζ : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {πs : ℕ → S → PMF A}
    (hstab : PathStability πs Cpi) {t : ℕ} (ht : 2 ≤ t) :
    windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
      (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t -
        densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) ≤
      2 * locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) := by
  have : Nonempty S := let ⟨s₀, _⟩ := ρ₀.support_nonempty; ⟨s₀⟩
  have hCloc_nn : 0 ≤ locDriftConst γ Rmax Cpi ζ :=
    locDriftConst_nonneg_of_stability r hγ₀ hζ₁ ρ₀ hRmax hstab
  set B : ℝ := locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1)
  have hB_nn : 0 ≤ B := mul_nonneg hCloc_nn (by positivity)
  have hpt : ∀ sa : S × A,
      |replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa -
        densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t sa| ≤ 2 * B := by
    intro ⟨s, a⟩
    have hmem_bd : ∀ k ∈ windowSet ζ t,
        |randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
          randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a| ≤ B := fun k hk ↦ by
      have h := norm_advantage_sub_of_mem_windowSet P r hγ₀ hγ₁ hRmax hζ₀ hζ₁ hstab ht hk
      have hn := norm_le_pi_norm
        ((fun x : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) x.1 x.2) -
          (fun x : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) x.1 x.2)) (s, a)
      rw [Pi.sub_apply, Real.norm_eq_abs] at hn
      exact hn.trans h
    have h1 := abs_sub_replayBayesTarget_le_max P r hγ₀ hγ₁ ρ₀ πs hζ₀ hζ₁ ht
      (fun x ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) x.1 x.2) s a hmem_bd
    have h2 := abs_sub_densityWeightedWindowScore_le_max P r hγ₀ hγ₁ ρ₀ πs hζ₀ hζ₁ ht
      (fun x ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) x.1 x.2) s a hmem_bd
    have htri : |replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a) -
        densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)| ≤
        |randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
          replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)| +
        |randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
          densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)| := by
      have heq : replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a) -
          densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a) =
          -(randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) +
          (randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
            densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  rw [windowL2Norm_def]
  refine (Real.sqrt_le_iff).mpr ⟨by linarith [hB_nn], ?_⟩
  have hsum : ∑ sa : S × A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t sa *
      (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa -
        densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t sa) ^ 2 ≤ (2 * B) ^ 2 := by
    calc
      ∑ sa : S × A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t sa *
          (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa -
            densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t sa) ^ 2
        ≤ ∑ sa : S × A, replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t sa * (2 * B) ^ 2 := by
            refine Finset.sum_le_sum fun sa _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (replayMarginal_nonneg P hγ₀ hγ₁ ρ₀ πs ζ t sa)
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa -
              densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t sa), hpt sa]) (hpt sa)
      _ = (2 * B) ^ 2 := by
            rw [← Finset.sum_mul, sum_replayMarginal_eq_one P hγ₀ hγ₁ ρ₀ πs hζ₀ hζ₁ ht, one_mul]
  simpa only [Pi.sub_apply, B, mul_assoc] using hsum

/-- Corollary F.12 (Part 2): replacing `replayBayesTarget` by
`densityWeightedWindowScore` in the replay score error assumptions adds at most
$\frac{2\sqrt{C_{\mathrm{cov}}}}{1 - \gamma} \cdot \frac{2 C_{\mathrm{loc}}}{\zeta}
\frac{T^\zeta}{T - 1}$ to the bound of Theorem 5.1. -/
theorem fitted_replay_value_bound_densityWeightedWindowScore [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S)
    {Rmax Cpi ζ lam beta Ccov epsFitBar eps0 Cvar : ℝ} (hRmax : ∀ s a, |r s a| ≤ Rmax)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hlam : 0 < lam) (hbeta : 0 ≤ beta) (hCcov : 0 ≤ Ccov)
    (hCvar : 0 ≤ Cvar) (Z : ℕ → S → A → ℝ) (Ztilde Zcrit : ℕ → S × A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t)
    (hstab : PathStability πs Cpi)
    (hrepW : ReplayErrorBounds ζ epsFitBar eps0 Cvar (fun k sa ↦ Z k sa.1 sa.2) Ztilde Zcrit
      (densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ)
      (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ))
    (πStar : S → PMF A) {T : ℕ} (hT : 2 ≤ T)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t) ≤ ENNReal.ofReal Ccov) :
    regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T ≤
      fittedReplayBound γ Rmax Cpi ζ beta (Fintype.card A) Ccov epsFitBar eps0 Cvar T +
        (2 * Real.sqrt Ccov / (1 - γ)) *
          ((2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1))) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  have hCloc_nn : 0 ≤ locDriftConst γ Rmax Cpi ζ :=
    locDriftConst_nonneg_of_stability r hγ₀ hζ₁ ρ₀ hRmax hstab
  have htransfer := windowed_learned_readout_value_transfer_uniform P r hγ₀ hγ₁ ρ₀ hlam hbeta Z πs
    hread πStar hT hCcov hcov
  have hharm : (beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
      ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ ≤
      beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) := by
    calc
      (beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
          ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹
        ≤ (beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pred_le_one_add_log hT)
              (div_nonneg (mul_nonneg hbeta hlogA_nn) hT1_pos.le)
      _ = beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) := by ring
  have hdrift := avg_norm_advantage_sub_replayBayesTarget_le P r hγ₀ hγ₁ ρ₀ hRmax hζ₀ hζ₁ hstab hT
  have hscoreW := averaged_windowed_score_error_le hζ₀ hζ₁ hCvar
    (replayMarginal_nonneg P hγ₀ hγ₁ ρ₀ πs ζ) hrepW hT
  have htri_avg : ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
      windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
        (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
          replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa) ≤
      epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) +
        (2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) := by
    have hpt_tri : ∀ t ∈ Finset.Icc 2 T,
        windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
          (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa) ≤
        windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
          ((fun sa : S × A ↦ Z (t - 1) sa.1 sa.2) -
            densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) +
          2 * locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) := by
      intro t ht
      have hsplit : (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa) =
          ((fun sa : S × A ↦ Z (t - 1) sa.1 sa.2) -
            densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) +
          -(replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t -
            densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) := by
        ext sa
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
        ring
      have hneg_eq : windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
          (-(replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t -
            densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t)) =
          windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
            (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t -
              densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) := by
        rw [windowL2Norm_def, windowL2Norm_def]
        congr 1
        refine Finset.sum_congr rfl fun sa _ ↦ ?_
        simp only [Pi.neg_apply, neg_sq]
      rw [hsplit]
      refine (windowL2Norm_add_le (replayMarginal_nonneg P hγ₀ hγ₁ ρ₀ πs ζ t) _ _).trans ?_
      rw [hneg_eq]
      exact add_le_add le_rfl
        (windowL2Norm_replayBayesTarget_sub_densityWeightedWindowScore_le P r hγ₀ hγ₁ ρ₀ hRmax
          hζ₀ hζ₁ hstab (Finset.mem_Icc.mp ht).1)
    have hmis_avg : ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
        (2 * locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1)) ≤
        (2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) := by
      rw [← Finset.mul_sum]
      calc
        ((T : ℝ) - 1)⁻¹ * (2 * locDriftConst γ Rmax Cpi ζ *
            ∑ t ∈ Finset.Icc 2 T, (t : ℝ) ^ (ζ - 1))
          ≤ ((T : ℝ) - 1)⁻¹ * (2 * locDriftConst γ Rmax Cpi ζ * ((T : ℝ) ^ ζ / ζ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_div hζ₀ hζ₁.le hT)
                  (mul_nonneg (by norm_num) hCloc_nn)) (inv_nonneg.mpr hT1_pos.le)
        _ = (2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) := by ring
    calc
      ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
          windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
            (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
              replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa)
        ≤ ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
            (windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
              ((fun sa : S × A ↦ Z (t - 1) sa.1 sa.2) -
                densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) +
              2 * locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_tri) (inv_nonneg.mpr hT1_pos.le)
      _ = ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
            windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
              ((fun sa : S × A ↦ Z (t - 1) sa.1 sa.2) -
                densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t) +
          ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
            (2 * locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1)) := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) +
          (2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) :=
          add_le_add hscoreW hmis_avg
  have hscore_mul := mul_le_mul_of_nonneg_left htri_avg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg Ccov))
  rw [fittedReplayBound_def]
  have hcomb := htransfer.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hharm hdrift) hscore_mul) (inv_nonneg.mpr hpos.le))
  refine hcomb.trans_eq ?_
  ring

end DensityWeightedSurrogate

end Papers.arxiv_2610_04638

end
end
