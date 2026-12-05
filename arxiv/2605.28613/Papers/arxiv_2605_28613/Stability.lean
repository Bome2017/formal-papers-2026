module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.GeneralRatesConvergence
public import Papers.arxiv_2605_28613.StabilityTwo

/-!
# General-`N` Stability of Low-Rank Implicit Regularization (`arXiv:2605.28613`, Thms 2.1 & 5.1)

Formalizes the matrix-level effective-rank plateau guarantee and Theorem 5.1 of Wang and Chou
(2026) for all depths `N ≥ 2` under standard Lean axioms:
- `prop_EffectiveRankDiscretePSD` (`main.tex` Theorem 2.1; Chou et al. 2024, Theorem 3.5):
  discrete low-rank effective-rank plateau on `[T_0, T_1]` for all `N ≥ 2`.
- `thm_gd_dp_ib` and `thm_gd_dp_ib_simplified` (`main.tex` Theorem 5.1): persistence of the
  low-rank effective-rank plateau on `[T̃_0, T̃_1]` under additive symmetric perturbation `E` for
  all `N ≥ 2`.

Also publicly re-exports `StabilityTwo` (the explicit `N = 2` versions on `t0Threshold` /
`t1Threshold` and shared helpers) and `PlateauTimeBounds` (`thm_noise_ib_time_sharp`,
`thm_noise_ib_time`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open intervalIntegral

namespace Papers.arxiv_2605_28613

/-! ### 1. Matrix-Level Discrete Effective-Rank Plateau (`prop:EffectiveRankDiscretePSD`) -/

private lemma effectiveRank_perturbed_traj_bound_N {N n L : ℕ} (hN : 2 ≤ N)
    (hL1 : 1 ≤ L) (hLn : L < n)
    {Wtilde : Matrix (Fin n) (Fin n) ℝ} (hWtilde : Wtilde.IsHermitian)
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < cConst N)
    (hα : 0 < α) (hα_lt : α ^ N < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η)
    (hη_spec : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    {k : ℕ}
    (hk0 : t0ThresholdN N (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1ThresholdN N (max (sortedEig hWtilde ⟨L, hLn⟩) 0) ε' α η) :
    let L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ N < ε' * max (sortedEig hWtilde i) 0)).card
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rTop := (∑ i : Fin L, max (sortedEig hWtilde (Fin.castLE (by omega) i)) 0) / mu0
    |nuclearEffectiveRank (dmfProdTraj N n α η Wtilde k) - rTop| ≤
      ε * rTop + (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (muL / mu0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * mu0)) := by
  intro L' mu0 muL rTop
  have hn : 0 < n := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N_pos : (0 : ℝ) < 3 * (N : ℝ) - 2 := by linarith
  have hc₀ : 0 < cConst N := cConst_pos hN
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have hanti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hmuL_pos : 0 < muL :=
    pos_of_mul_pos_right (lt_trans (pow_pos hα N) hα_lt) hε'₀.le
  have hmu_anti : Antitone (fun i : Fin n ↦ max (sortedEig hWtilde i) 0) :=
    fun _ _ hab ↦ max_le_max_right 0 (hanti hab)
  have hmu0_ge_muL : muL ≤ mu0 := hmu_anti (Fin.le_def.mpr (by omega : (0 : ℕ) ≤ L))
  have hmu0_pos : 0 < mu0 := lt_of_lt_of_le hmuL_pos hmu0_ge_muL
  have hdiv_lt : α ^ N / ε' < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
    (div_lt_iff₀' hε'₀).mpr hα_lt
  have hfilt_eq_div :
      L' = (Finset.univ.filter
        (fun i : Fin n ↦ α ^ N / ε' < max (sortedEig hWtilde i) 0)).card := by
    dsimp only [L']; congr 2; ext i; exact (div_lt_iff₀' hε'₀).symm
  obtain ⟨hLL'_lt, hL'n⟩ := antitone_filter_card_range hLn hmu_anti hdiv_lt
  rw [← hfilt_eq_div] at hLL'_lt hL'n
  have hspec_ge : ∀ i : Fin n, |sortedEig hWtilde i| ≤ Matrix.spectralNorm Wtilde :=
    spectralNorm_sortedEig_le hWtilde
  have hspec_nn : 0 ≤ Matrix.spectralNorm Wtilde := Matrix.spectralNorm_nonneg Wtilde
  set M := max α ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)))
  have hαM : α ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hα hαM
  have hMN_ge_spec : Matrix.spectralNorm Wtilde ≤ M ^ N := by
    calc
      Matrix.spectralNorm Wtilde
          = ((Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ))) ^ N :=
            (rpow_one_div_pow_nat hspec_nn hN1).symm
      _ ≤ M ^ N := pow_le_pow_left₀ (Real.rpow_nonneg hspec_nn _) (le_max_right _ _) N
  have hlam_M : ∀ i : Fin n, |sortedEig hWtilde i| ≤ M ^ N :=
    fun i ↦ le_trans (hspec_ge i) hMN_ge_spec
  have hη_i : ∀ i : Fin n,
      η < 1 / ((3 * (N : ℝ) - 2) *
        (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := fun i ↦ by
    have hpow_le : |sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ)) ≤
        (Matrix.spectralNorm Wtilde) ^ ((1 : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg _) (hspec_ge i) (by positivity)
    have hmax_le : max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ))) ≤ M :=
      max_le hαM (le_trans hpow_le (le_max_right _ _))
    have hmax_pos : 0 < max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / (N : ℝ))) :=
      lt_of_lt_of_le hα (le_max_left _ _)
    refine lt_of_lt_of_le hη_spec (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hmax_pos.le hmax_le (2 * N - 2)) h3N_pos.le
  set d : Fin n → ℝ := fun i ↦ scalarRec N α η (sortedEig hWtilde i) k
  have hd_pos : ∀ i : Fin n, 0 < d i ∧ d i ≤ M :=
    fun i ↦ scalarRec_pos_all hN hα hαM (hlam_M i) hη₀ hη_spec k
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ (hd_pos i).1.le
  have hd_anti : Antitone d :=
    fun _ _ hij ↦ scalarRec_mono_mu hN hα hαM (hlam_M _) (hlam_M _) (hanti hij) hη₀ hη_spec k
  have heff_eq :
      nuclearEffectiveRank (dmfProdTraj N n α η Wtilde k) =
        (∑ i : Fin n, (d i) ^ N) / (d ⟨0, hn⟩) ^ N := by
    rw [nuclearEffectiveRank_def, lemma_dp_dynamics_prod N n α η hWtilde k,
      nuclearNorm_conj_diagonal (eigMatrix_transpose_mul_self hWtilde)
        (fun i ↦ pow_nonneg (hd_nn i) N),
      spectralNorm_conj_diagonal hn (eigMatrix_transpose_mul_self hWtilde)
        (fun i ↦ pow_nonneg (hd_nn i) N)
        (fun _ _ hij ↦ pow_le_pow_left₀ (hd_nn _) (hd_anti hij) N)]
  rw [heff_eq]
  have hlamL_pos : 0 < sortedEig hWtilde ⟨L, hLn⟩ := by
    by_contra hle; push Not at hle
    have hmuL0 : muL = 0 := max_eq_right hle
    linarith
  have hmuL_eq : muL = sortedEig hWtilde ⟨L, hLn⟩ := max_eq_left hlamL_pos.le
  have hα_lt_muL : α ^ N < muL :=
    lt_trans hα_lt (mul_lt_of_lt_one_left hmuL_pos (lt_trans hε'₁ hc₁))
  have htop : ∀ i : Fin L,
      |(d ⟨i.1, by omega⟩) ^ N - max (sortedEig hWtilde ⟨i.1, by omega⟩) 0| ≤
        (ε / 4) * max (sortedEig hWtilde ⟨i.1, by omega⟩) 0 := by
    intro i
    set lam := sortedEig hWtilde ⟨i.1, by omega⟩
    have hmui_ge : muL ≤ max lam 0 := hmu_anti (Fin.le_def.mpr i.2.le)
    have hmui_pos : 0 < max lam 0 := lt_of_lt_of_le hmuL_pos hmui_ge
    have hlami_pos : 0 < lam := by
      by_contra hle; push Not at hle; rw [max_eq_right hle] at hmui_pos; linarith
    have hmui_eq : max lam 0 = lam := max_eq_left hlami_pos.le
    have hα_lti : α ^ N < lam := by linarith
    set eps := lam ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε
    have heps_pos : 0 < eps := by positivity
    have hk_tNId : tNId N lam eps α η ≤ (k : ℝ) := by
      have h1 := t0ThresholdN_mode_le N (by omega : 0 < L)
        (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η i
      dsimp only [eps]
      rw [← hmui_eq]
      exact le_trans h1 hk0
    have hclose := scalarRec_pow_close_of_ge_tNId hN hα heps_pos hη₀ (hη_i ⟨i.1, by omega⟩)
      (fun _ ↦ hα_lti.le) hk_tNId
    rw [ite_eq_left hlami_pos] at hclose
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_mul : lam ^ ((1 : ℝ) / (N : ℝ)) * lam ^ (1 - 1 / (N : ℝ)) = lam := by
      rw [← rpow_one_div_pow_sub_one hlami_pos.le hN1, ← pow_succ',
        Nat.sub_add_cancel hN1, rpow_one_div_pow_nat hlami_pos.le hN1]
    have hrhs_eq : eps * (N : ℝ) * lam ^ (1 - 1 / (N : ℝ)) = (ε / 4) * max lam 0 := by
      dsimp only [eps]
      rw [hmui_eq]
      calc
        lam ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε * (N : ℝ) * lam ^ (1 - 1 / (N : ℝ))
            = (ε / 4) * ((N : ℝ) / (N : ℝ)) *
                (lam ^ ((1 : ℝ) / (N : ℝ)) * lam ^ (1 - 1 / (N : ℝ))) := by ring
        _ = (ε / 4) * lam := by rw [div_self hN0, hpow_mul, mul_one]
    exact le_trans hclose hrhs_eq.le
  have hmid : ∀ i : Fin n, L ≤ i.1 → i.1 < L' →
      (d i) ^ N ≤ (ε' / cConst N) * muL := by
    intro i hLi _
    have hdi_pow : (d i) ^ N ≤ (d ⟨L, hLn⟩) ^ N :=
      pow_le_pow_left₀ (hd_nn i) (hd_anti (Fin.le_def.mpr hLi)) N
    have hη_L : η < 1 / ((N : ℝ) * muL ^ (2 - 2 / (N : ℝ))) := by
      have hmuL_le_spec : muL ≤ Matrix.spectralNorm Wtilde := by
        rw [hmuL_eq]; exact le_trans (le_abs_self _) (hspec_ge ⟨L, hLn⟩)
      have hmuL_rpow_le : muL ^ ((1 : ℝ) / (N : ℝ)) ≤ M :=
        le_trans (Real.rpow_le_rpow hmuL_pos.le hmuL_le_spec (by positivity)) (le_max_right _ _)
      have hpow_le : muL ^ (2 - 2 / (N : ℝ)) ≤ M ^ (2 * N - 2) := by
        rw [← rpow_one_div_pow_two_sub hmuL_pos.le hN]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hmuL_pos.le _) hmuL_rpow_le (2 * N - 2)
      refine lt_of_lt_of_le hη_spec (one_div_le_one_div_of_le (by positivity) ?_)
      exact mul_le_mul (by linarith) hpow_le (by positivity) (by linarith)
    have hdL_pow : (d ⟨L, hLn⟩) ^ N ≤ ε' * muL := by
      have hα_ltL : α ^ N < ε' * sortedEig hWtilde ⟨L, hLn⟩ := by rwa [← hmuL_eq]
      have hη_L' : η < 1 / ((N : ℝ) * (sortedEig hWtilde ⟨L, hLn⟩) ^ (2 - 2 / (N : ℝ))) := by
        rwa [← hmuL_eq]
      have hk1' : (k : ℝ) ≤ t1ThresholdN N (sortedEig hWtilde ⟨L, hLn⟩) ε' α η := by
        rwa [← hmuL_eq]
      have hres := scalarRec_pow_le_of_le_t1ThresholdN hN hα hε'₀ hε'₁ hα_ltL hη₀ hη_L' hk1'
      change (d ⟨L, hLn⟩) ^ N ≤ ε' * sortedEig hWtilde ⟨L, hLn⟩ at hres
      rwa [← hmuL_eq] at hres
    have hε'_div : ε' ≤ ε' / cConst N := le_div_self hε'₀.le hc₀ hc₁.le
    exact le_trans hdi_pow (le_trans hdL_pow (mul_le_mul_of_nonneg_right hε'_div hmuL_pos.le))
  have htail : ∀ i : Fin n, L' ≤ i.1 → (d i) ^ N ≤ α ^ N / ε' := by
    intro i hL'i
    have hnot : ¬ α ^ N < ε' * max (sortedEig hWtilde i) 0 := by
      intro hlt
      have h1 : i.1 < L' := by
        rw [hfilt_eq_div]
        exact (antitone_filter_card_lt_iff hmu_anti (α ^ N / ε') i).mpr
          ((div_lt_iff₀' hε'₀).mpr hlt)
      omega
    push Not at hnot
    exact (scalarRec_pow_le_tail hN hα hη₀ hε'₀ (le_trans hε'₁.le hc₁.le) (hη_i i) hnot k).2
  exact chou_thm35_sum_bound hN hL1 hLn hLL'_lt.le hL'n hε₀ hε₁ hε'₀ hmu0_pos hd_nn htop
    hmid htail

/-- **Discrete low-rank effective-rank plateau** (`main.tex` Theorem 2.1; Chou et al. 2024,
Theorem 3.5, general `N ≥ 2` on `t0ThresholdN` and `t1ThresholdN`): for a symmetric positive
semidefinite ground-truth matrix `What` with nonincreasing sorted eigenvalues
`λ_0 ≥ ... ≥ λ_{n-1} ≥ 0` and `λ_L > 0`, `N ≥ 2`, `1 ≤ L < n`, `ε ∈ (0, 1)`, `ε' ∈ (0, c_N)`,
`α^N < ε' λ_L`, and `0 < η < [(3N - 2) max{α, λ_0^{1/N}}^{2N - 2}]^{-1}`, every iterate
`k ∈ [T_0, T_1]` satisfies
`|r(What_L) - r(W(k))| ≤ ε r(What_L) + (2 (L' - L) / c_N) (λ_{L+1} / λ_1) ε' +`
`(n - L') (2 α^N / (ε' λ_1))`. -/
theorem prop_EffectiveRankDiscretePSD {N n L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hLn : L < n)
    {What : Matrix (Fin n) (Fin n) ℝ} (hWhat : What.IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlamL_pos : 0 < sortedEig hWhat ⟨L, hLn⟩)
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < cConst N)
    (hα : 0 < α) (hα_lt : α ^ N < ε' * sortedEig hWhat ⟨L, hLn⟩)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((sortedEig hWhat ⟨0, by omega⟩) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    {k : ℕ}
    (hk0 : t0ThresholdN N (by omega : 0 < L)
      (fun j : Fin L ↦ sortedEig hWhat (Fin.castLE (by omega) j)) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1ThresholdN N (sortedEig hWhat ⟨L, hLn⟩) ε' α η) :
    let L' := (Finset.univ.filter (fun i : Fin n ↦ α ^ N < ε' * sortedEig hWhat i)).card
    let lam0 := sortedEig hWhat ⟨0, by omega⟩
    let lamL := sortedEig hWhat ⟨L, hLn⟩
    |nuclearEffectiveRank (rankLTrunc hWhat L) -
        nuclearEffectiveRank (dmfProdTraj N n α η What k)| ≤
      ε * nuclearEffectiveRank (rankLTrunc hWhat L) +
        (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (lamL / lam0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * lam0)) := by
  intro L' lam0 lamL
  have hanti : Antitone (sortedEig hWhat) := sortedEig_antitone hWhat
  have hspec_eq : Matrix.spectralNorm What = lam0 := by
    rw [spectral_decomp_eigMatrix hWhat,
      spectralNorm_conj_diagonal (by omega) (eigMatrix_transpose_mul_self hWhat) hnonneg hanti]
  have hmax_eq : ∀ i : Fin n, max (sortedEig hWhat i) 0 = sortedEig hWhat i :=
    fun i ↦ max_eq_left (hnonneg i)
  have hr_eq :
      nuclearEffectiveRank (rankLTrunc hWhat L) =
        (∑ i : Fin L, sortedEig hWhat (Fin.castLE (by omega) i)) / lam0 :=
    nuclearEffectiveRank_rankLTrunc hL1 (by omega) hWhat hnonneg
  have hmaxL : max (sortedEig hWhat ⟨L, hLn⟩) 0 = sortedEig hWhat ⟨L, hLn⟩ :=
    max_eq_left hlamL_pos.le
  have hb := effectiveRank_perturbed_traj_bound_N hN hL1 hLn hWhat hε₀ hε₁ hε'₀ hε'₁
    hα (by rwa [hmaxL]) hη₀ (by rwa [hspec_eq])
    (by simpa [hmax_eq] using hk0) (by rwa [hmaxL])
  dsimp only at hb
  simp only [hmax_eq] at hb
  rw [hr_eq, abs_sub_comm]
  exact hb

/-! ### 2. Stability of Low-Rank Implicit Regularization (`thm:gd-dp-ib`) -/

/-- **Stability of low-rank implicit regularization under additive perturbation** (`main.tex`
Theorem 5.1, `thm:gd-dp-ib`, eq. (48), all `N ≥ 2`): for `N ≥ 2`, `1 ≤ L < n`, `0 < λ_1`,
`0 < (λ̃_{L+1})_+`, `ε ∈ (0, 1)`, `ε' ∈ (0, c_N)`, `α^N < ε' (λ̃_{L+1})_+`, and
`0 < η < [(3N - 2) max{α, ‖W̃‖^{1/N}}^{2N - 2}]^{-1}`, for every `k ∈ [T̃_0, T̃_1]`,
`|r(Ŵ_L) - r(W(k))| ≤ 2 L (‖E‖ / λ_1) + ε r(W̃^+_L) + (2 (L' - L) / c_N) ((λ̃_{L+1})_+ /`
`(λ̃_1)_+) ε' + (n - L') (2 α^N / (ε' (λ̃_1)_+))`. -/
theorem thm_gd_dp_ib {N n L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlam0_pos : 0 < sortedEig hWhat ⟨0, by omega⟩)
    (hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < cConst N)
    (hα : 0 < α) (hα_lt : α ^ N < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η)
    (hη_spec : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    {k : ℕ}
    (hk0 : t0ThresholdN N (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1ThresholdN N (max (sortedEig hWtilde ⟨L, hLn⟩) 0) ε' α η) :
    let L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ N < ε' * max (sortedEig hWtilde i) 0)).card
    let lam0 := sortedEig hWhat ⟨0, by omega⟩
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)
    |nuclearEffectiveRank (rankLTrunc hWhat L) -
        nuclearEffectiveRank (dmfProdTraj N n α η (What + E) k)| ≤
      2 * (L : ℝ) * (Matrix.spectralNorm E / lam0) +
        ε * rWtildeL +
        (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (muL / mu0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * mu0)) := by
  intro L' lam0 mu0 muL rWtildeL
  have hmu0_pos : 0 < mu0 :=
    lt_of_lt_of_le hmuL_pos
      (max_le_max_right 0 ((sortedEig_antitone hWtilde) (Fin.le_def.mpr (by omega : 0 ≤ L))))
  have hrWtilde_eq : rWtildeL =
      (∑ i : Fin L, max (sortedEig hWtilde (Fin.castLE (by omega) i)) 0) / mu0 :=
    nuclearEffectiveRank_posPart_rankLTrunc hL1 (by omega) hWtilde
  have hA1 := effectiveRank_rankLTrunc_sub_posPart_le hL1 (by omega) hWhat hE hWtilde
    hnonneg hlam0_pos hmu0_pos
  have hA2 := effectiveRank_perturbed_traj_bound_N hN hL1 hLn hWtilde
    hε₀ hε₁ hε'₀ hε'₁ hα hα_lt hη₀ hη_spec hk0 hk1
  dsimp only at hA2
  rw [← hrWtilde_eq, abs_sub_comm] at hA2
  have htri :
      |nuclearEffectiveRank (rankLTrunc hWhat L) -
          nuclearEffectiveRank (dmfProdTraj N n α η (What + E) k)| ≤
        |nuclearEffectiveRank (rankLTrunc hWhat L) -
            nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)| +
          |nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L) -
            nuclearEffectiveRank (dmfProdTraj N n α η (What + E) k)| := abs_sub_le _ _ _
  linarith

/-- Simplified effective-rank perturbation bound (`main.tex` Theorem 5.1, eq. (49)–(50), all
`N ≥ 2`): under the parameter choice
`ε' = c_N min{ ((λ̃_1)_+ / (λ̃_{L+1})_+) (ε r(W̃^+_L) / (2(n - L))), 1 }` and
`α = min{ (ε' (λ̃_1)_+ (ε r(W̃^+_L) / (2(n - L))))^{1/N}, (ε' (λ̃_{L+1})_+)^{1/N} }`, the upper
bound in `thm_gd_dp_ib` simplifies to `2 L (‖E‖ / λ_1) + 3 ε r(W̃^+_L)`. -/
theorem thm_gd_dp_ib_simplified {N n L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlam0_pos : 0 < sortedEig hWhat ⟨0, by omega⟩)
    (hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {η : ℝ} (hη₀ : 0 < η)
    (hη_spec : η < 1 / ((3 * (N : ℝ) - 2) *
      (Matrix.spectralNorm (What + E)) ^ (2 - 2 / (N : ℝ)))) :
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)
    let ε' := cConst N * min ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) 1
    let α := min ((ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) ^ ((1 : ℝ) / (N : ℝ)))
      ((ε' * muL) ^ ((1 : ℝ) / (N : ℝ)))
    ∀ k : ℕ,
      t0ThresholdN N (by omega : 0 < L)
        (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ) →
      (k : ℝ) ≤ t1ThresholdN N muL ε' α η →
      |nuclearEffectiveRank (rankLTrunc hWhat L) -
          nuclearEffectiveRank (dmfProdTraj N n α η (What + E) k)| ≤
        2 * (L : ℝ) * (Matrix.spectralNorm E / sortedEig hWhat ⟨0, by omega⟩) +
          3 * ε * rWtildeL := by
  intro mu0 muL rWtildeL ε' α k hk0 hk1
  have hn : 0 < n := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnL_pos : (0 : ℝ) < (n : ℝ) - (L : ℝ) := by
    have : (L : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hLn; linarith
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hmuL_le_mu0 : muL ≤ mu0 :=
    max_le_max_right 0 (hWtilde_anti (Fin.le_def.mpr (by omega : 0 ≤ L)))
  have hmu0_pos : 0 < mu0 := lt_of_lt_of_le hmuL_pos hmuL_le_mu0
  have hrWtilde_pos : 0 < rWtildeL := by
    dsimp only [rWtildeL]
    rw [nuclearEffectiveRank_posPart_rankLTrunc hL1 (by omega) hWtilde]
    refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hL1⟩, Finset.mem_univ _⟩) hmu0_pos
    exact lt_of_lt_of_le hmuL_pos
      (max_le_max_right 0 (hWtilde_anti (Fin.le_def.mpr i.2.le)))
  have hc₀ : 0 < cConst N := cConst_pos hN
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have hmu0_le_spec : mu0 ≤ Matrix.spectralNorm (What + E) := by
    have hlam0_pos' : 0 < sortedEig hWtilde ⟨0, hn⟩ := by
      by_contra hle; push Not at hle
      have h0 : mu0 = 0 := max_eq_right hle
      linarith
    have h0_eq : mu0 = sortedEig hWtilde ⟨0, hn⟩ := max_eq_left hlam0_pos'.le
    rw [h0_eq]
    exact le_trans (le_abs_self _) (spectralNorm_sortedEig_le hWtilde ⟨0, hn⟩)
  have hspec_nn : 0 ≤ Matrix.spectralNorm (What + E) := Matrix.spectralNorm_nonneg (What + E)
  by_cases hregime : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) < 1
  · have hmin_eq : min ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) 1 =
        (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) :=
      min_eq_left hregime.le
    have hε'_eq :
        ε' = cConst N * ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) := by
      dsimp only [ε']; rw [hmin_eq]
    have hε'₀ : 0 < ε' := by rw [hε'_eq]; positivity
    have hε'₁ : ε' < cConst N := by
      rw [hε'_eq]; exact mul_lt_of_lt_one_right hc₀ hregime
    have hbranch_lt : ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) < ε' * muL := by
      have hmul : mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) < muL := by
        have h1 : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL < 1 * muL :=
          (mul_lt_mul_iff_of_pos_right hmuL_pos).mpr hregime
        have hmuL_ne : muL ≠ 0 := hmuL_pos.ne'
        have heq : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL =
            mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
          field_simp [hmuL_ne]
        linarith
      nlinarith
    have hα_eq : α = (ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) ^
        ((1 : ℝ) / (N : ℝ)) :=
      min_eq_left (Real.rpow_le_rpow (by positivity) hbranch_lt.le (by positivity))
    have hα : 0 < α := by rw [hα_eq]; exact Real.rpow_pos_of_pos (by positivity) _
    have hα_pow : α ^ N = ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
      rw [hα_eq]; exact rpow_one_div_pow_nat (by positivity) hN1
    have hα_lt : α ^ N < ε' * muL := by linarith
    have hη_spec' : η < 1 / ((3 * (N : ℝ) - 2) *
        (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
      have hα_le_spec : α ≤ (Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)) := by
        refine le_of_pow_le hN1 (Real.rpow_nonneg hspec_nn _) ?_
        rw [rpow_one_div_pow_nat hspec_nn hN1]
        have h1 : ε' * muL < 1 * muL := mul_lt_mul_of_pos_right (lt_trans hε'₁ hc₁) hmuL_pos
        linarith
      rw [max_eq_right hα_le_spec, rpow_one_div_pow_two_sub hspec_nn hN]
      exact hη_spec
    have hmain := thm_gd_dp_ib hN hL1 hLn hWhat hE hWtilde hnonneg hlam0_pos hmuL_pos
      hε₀ hε₁ hε'₀ hε'₁ hα hα_lt hη₀ hη_spec' hk0 hk1
    dsimp only at hmain
    set L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ N < ε' * max (sortedEig hWtilde i) 0)).card
    have hmu_anti : Antitone (fun i : Fin n ↦ max (sortedEig hWtilde i) 0) :=
      fun _ _ hab ↦ max_le_max_right 0 (hWtilde_anti hab)
    have hdiv_lt : α ^ N / ε' < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
      (div_lt_iff₀' hε'₀).mpr hα_lt
    have hfilt_eq_div :
        L' = (Finset.univ.filter
          (fun i : Fin n ↦ α ^ N / ε' < max (sortedEig hWtilde i) 0)).card := by
      dsimp only [L']; congr 2; ext i; exact (div_lt_iff₀' hε'₀).symm
    obtain ⟨hLL'_lt, hL'n⟩ := antitone_filter_card_range hLn hmu_anti hdiv_lt
    rw [← hfilt_eq_div] at hLL'_lt hL'n
    have hL'_sub : (L' : ℝ) - (L : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
      have : (L' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hL'n; linarith
    have hn_sub : (n : ℝ) - (L' : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
      have : (L : ℝ) ≤ (L' : ℝ) := Nat.cast_le.mpr hLL'_lt.le; linarith
    have hterm1 : (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (muL / mu0) * ε' ≤ ε * rWtildeL := by
      calc
        (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (muL / mu0) * ε'
            ≤ (2 * ((n : ℝ) - (L : ℝ)) / cConst N) * (muL / mu0) * ε' := by
              have hdiv : 2 * ((L' : ℝ) - (L : ℝ)) / cConst N ≤
                  2 * ((n : ℝ) - (L : ℝ)) / cConst N :=
                div_le_div_of_nonneg_right (by linarith) hc₀.le
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ε * rWtildeL := by
              have hmuL_ne : muL ≠ 0 := hmuL_pos.ne'
              rw [hε'_eq]
              field_simp [hc₀.ne', hmu0_pos.ne', hmuL_ne, hnL_pos.ne']
    have hterm2 : ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * mu0)) ≤ ε * rWtildeL := by
      have hnn2 : 0 ≤ 2 * α ^ N / (ε' * mu0) := by positivity
      calc
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * mu0))
            ≤ ((n : ℝ) - (L : ℝ)) * (2 * α ^ N / (ε' * mu0)) :=
              mul_le_mul_of_nonneg_right hn_sub hnn2
        _ = ε * rWtildeL := by
              rw [hα_pow]
              field_simp [hε'₀.ne', hmu0_pos.ne', hnL_pos.ne']
    linarith
  · push Not at hregime
    have hmin_eq : min ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) 1 = 1 :=
      min_eq_right hregime
    have hε'_eq : ε' = cConst N := by dsimp only [ε']; rw [hmin_eq, mul_one]
    have hbranch_ge : ε' * muL ≤ ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
      have h1 : 1 * muL ≤ (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL :=
        mul_le_mul_of_nonneg_right hregime hmuL_pos.le
      have hmuL_ne : muL ≠ 0 := hmuL_pos.ne'
      have heq : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL =
          mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
        field_simp [hmuL_ne]
      rw [one_mul, heq] at h1
      have hε'₀ : 0 < ε' := by rw [hε'_eq]; exact hc₀
      nlinarith
    have hα_eq : α = (ε' * muL) ^ ((1 : ℝ) / (N : ℝ)) :=
      min_eq_right (Real.rpow_le_rpow (by rw [hε'_eq]; positivity) hbranch_ge (by positivity))
    have hα_pos : 0 < α := by
      rw [hα_eq, hε'_eq]; exact Real.rpow_pos_of_pos (mul_pos hc₀ hmuL_pos) _
    have hα_pow : α ^ N = cConst N * muL := by
      rw [hα_eq, hε'_eq]; exact rpow_one_div_pow_nat (mul_pos hc₀ hmuL_pos).le hN1
    have hT1_zero : t1ThresholdN N muL ε' α η = 0 := by
      rw [t1ThresholdN_def, ← hα_eq, tNPlus_def, intervalIntegral.integral_same, mul_zero]
    have hα_lt_mu0 : α ^ N < mu0 := by
      rw [hα_pow]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmuL_le_mu0 hc₀.le)
        (mul_lt_of_lt_one_left hmu0_pos hc₁)
    have hη_lt0 : η * (N : ℝ) * cConst N * mu0 ^ (2 - 2 / (N : ℝ)) < 1 := by
      have hexp_nn : 0 ≤ 2 - 2 / (N : ℝ) := by
        have hdiv_le : 2 / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hN2
        linarith
      have hpow_le : mu0 ^ (2 - 2 / (N : ℝ)) ≤
          (Matrix.spectralNorm (What + E)) ^ (2 - 2 / (N : ℝ)) :=
        Real.rpow_le_rpow hmu0_pos.le hmu0_le_spec hexp_nn
      have hcoef_le : (N : ℝ) * cConst N ≤ 3 * (N : ℝ) - 2 := by
        calc
          (N : ℝ) * cConst N ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hc₁.le (by linarith)
          _ ≤ 3 * (N : ℝ) - 2 := by linarith
      have hprod_le : (N : ℝ) * cConst N * mu0 ^ (2 - 2 / (N : ℝ)) ≤
          (3 * (N : ℝ) - 2) * (Matrix.spectralNorm (What + E)) ^ (2 - 2 / (N : ℝ)) :=
        mul_le_mul hcoef_le hpow_le (Real.rpow_nonneg hmu0_pos.le _) (by linarith)
      have hden_pos : 0 < (3 * (N : ℝ) - 2) *
          (Matrix.spectralNorm (What + E)) ^ (2 - 2 / (N : ℝ)) := by
        have hspec_pos : 0 < Matrix.spectralNorm (What + E) := lt_of_lt_of_le hmu0_pos hmu0_le_spec
        have h3N : 0 < 3 * (N : ℝ) - 2 := by linarith
        positivity
      have hη_mul : η * ((3 * (N : ℝ) - 2) *
          (Matrix.spectralNorm (What + E)) ^ (2 - 2 / (N : ℝ))) < 1 :=
        (lt_div_iff₀ hden_pos).mp hη_spec
      nlinarith [mul_le_mul_of_nonneg_left hprod_le hη₀.le]
    have hT0_pos : 0 < t0ThresholdN N (by omega : 0 < L)
        (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η :=
      t0ThresholdN_pos hN (by omega : 0 < L) hε₀ hε₁ hα_pos hη₀ hα_lt_mu0 hη_lt0
    exfalso; linarith

end Papers.arxiv_2605_28613
