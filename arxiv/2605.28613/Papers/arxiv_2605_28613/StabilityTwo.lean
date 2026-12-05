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

public import Papers.arxiv_2605_28613.Convergence
public import Papers.arxiv_2605_28613.LowRankIntervals
public import Papers.arxiv_2605_28613.PlateauTimeBounds

/-!
# Explicit `N = 2` Stability of Low-Rank Implicit Regularization (`arXiv:2605.28613`)

Formalizes the explicit `N = 2` matrix-level effective-rank plateau guarantee, perturbation
stability bounds, and shared antitone-filter / positive-part rank-truncation helpers of Wang and
Chou (2026) under standard Lean axioms:
- `antitone_filter_card_lt_iff` and `antitone_filter_card_range`: cardinality characterization of
  superlevel sets of antitone `Fin n → ℝ` sequences.
- `effectiveRank_rankLTrunc_sub_posPart_le` (`main.tex` eq. (67)): effective-rank perturbation
  bound `|r(Ŵ_L) - r(W̃^+_L)| ≤ 2 L ‖E‖ / λ_1`.
- `prop_EffectiveRankDiscretePSD_two` (`main.tex` Theorem 2.1; Chou et al. 2024, Theorem 3.5,
  `N = 2`): discrete low-rank effective-rank plateau on `[T_0, T_1]`.
- `thm_gd_dp_ib_two` and `thm_gd_dp_ib_two_simplified` (`main.tex` Theorem 5.1, `N = 2`):
  persistence of the low-rank effective-rank plateau on `[T̃_0, T̃_1]` under additive symmetric
  perturbation `E`.

Also publicly re-exports `PlateauTimeBounds` (`thm_noise_ib_time_sharp`, `thm_noise_ib_time`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_28613

/-! ### 1. Matrix-Level Discrete Effective-Rank Plateau (`N = 2`) -/

private lemma scalarRec_two_mono_mu {α η M μ₁ μ₂ : ℝ} (hα : 0 < α) (hη₀ : 0 < η)
    (hM : 0 < M) (hηM : η < 1 / (4 * M)) (hαM : α ^ 2 ≤ M)
    (hμ₁ : 0 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂M : μ₂ ≤ M) (k : ℕ) :
    0 ≤ scalarRec 2 α η μ₁ k ∧ scalarRec 2 α η μ₁ k ≤ scalarRec 2 α η μ₂ k := by
  have h4ηM : 4 * η * M < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp hηM; linarith
  have hstep_α : η < 1 / ((2 : ℕ) * α ^ (2 * 2 - 2)) := by
    have hpos : 0 < ((2 : ℕ) : ℝ) * α ^ (2 * 2 - 2) := by norm_num; positivity
    exact (lt_div_iff₀ hpos).mpr (by norm_num; nlinarith)
  have hstep_mu : ∀ μ : ℝ, α ^ 2 < μ → μ ≤ M →
      η < 1 / ((2 : ℕ) * μ ^ (2 - 2 / ((2 : ℕ) : ℝ))) := fun μ hgt hle ↦ by
    have hμ_pos : 0 < μ := lt_trans (sq_pos_of_pos hα) hgt
    have hexp : (2 : ℝ) - 2 / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    have hpos : 0 < ((2 : ℕ) : ℝ) * μ := by positivity
    exact (lt_div_iff₀ hpos).mpr (by norm_num; nlinarith)
  have hb1 : ∀ j : ℕ, 0 ≤ scalarRec 2 α η μ₁ j ∧ scalarRec 2 α η μ₁ j ^ 2 ≤ M := fun j ↦ by
    rcases le_or_gt μ₁ (α ^ 2) with hle | hgt
    · have hinv := scalarRec_mem_Icc_of_nonneg_le le_rfl hα hμ₁ hle hη₀ hstep_α j
      have hpos : 0 ≤ scalarRec 2 α η μ₁ j := le_trans (Real.rpow_nonneg hμ₁ _) hinv.1
      exact ⟨hpos, le_trans (pow_le_pow_left₀ hpos hinv.2.2 2) hαM⟩
    · have hinv :=
        scalarRec_mem_Icc_of_gt le_rfl hα hgt hη₀ (hstep_mu μ₁ hgt (le_trans hμ₁₂ hμ₂M)) j
      have hpos : 0 ≤ scalarRec 2 α η μ₁ j := le_trans hα.le hinv.1
      have hsq : scalarRec 2 α η μ₁ j ^ 2 ≤ μ₁ := by
        have := pow_le_pow_left₀ hpos hinv.2.2 2
        rwa [rpow_one_div_pow_nat hμ₁ (by omega : 1 ≤ 2)] at this
      exact ⟨hpos, le_trans hsq (le_trans hμ₁₂ hμ₂M)⟩
  have hb2 : ∀ j : ℕ, 0 ≤ scalarRec 2 α η μ₂ j ∧ scalarRec 2 α η μ₂ j ^ 2 ≤ M := fun j ↦ by
    have hμ₂ := le_trans hμ₁ hμ₁₂
    rcases le_or_gt μ₂ (α ^ 2) with hle | hgt
    · have hinv := scalarRec_mem_Icc_of_nonneg_le le_rfl hα hμ₂ hle hη₀ hstep_α j
      have hpos : 0 ≤ scalarRec 2 α η μ₂ j := le_trans (Real.rpow_nonneg hμ₂ _) hinv.1
      exact ⟨hpos, le_trans (pow_le_pow_left₀ hpos hinv.2.2 2) hαM⟩
    · have hinv := scalarRec_mem_Icc_of_gt le_rfl hα hgt hη₀ (hstep_mu μ₂ hgt hμ₂M) j
      have hpos : 0 ≤ scalarRec 2 α η μ₂ j := le_trans hα.le hinv.1
      have hsq : scalarRec 2 α η μ₂ j ^ 2 ≤ μ₂ := by
        have := pow_le_pow_left₀ hpos hinv.2.2 2
        rwa [rpow_one_div_pow_nat hμ₂ (by omega : 1 ≤ 2)] at this
      exact ⟨hpos, le_trans hsq hμ₂M⟩
  induction k with
  | zero => simp [scalarRec_zero, hα.le]
  | succ k ih =>
    refine ⟨(hb1 (k + 1)).1, ?_⟩
    set x₁ := scalarRec 2 α η μ₁ k
    set x₂ := scalarRec 2 α η μ₂ k
    have hx₁_sq : x₁ ^ 2 ≤ M := (hb1 k).2
    have hx₂_sq : x₂ ^ 2 ≤ M := (hb2 k).2
    have hx₁x₂_sq : x₁ * x₂ ≤ M := by nlinarith [sq_nonneg (x₂ - x₁)]
    have hfac : 0 ≤ 1 + η * μ₁ - η * (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2) := by
      nlinarith [mul_nonneg hη₀.le hμ₁]
    have hid :
        scalarRec 2 α η μ₂ (k + 1) - scalarRec 2 α η μ₁ (k + 1) =
          η * x₂ * (μ₂ - μ₁) + (x₂ - x₁) * (1 + η * μ₁ - η * (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2)) := by
      simp only [scalarRec_succ, Nat.reduceSubDiff, pow_one]; ring
    have hterm1 : 0 ≤ η * x₂ * (μ₂ - μ₁) :=
      mul_nonneg (mul_nonneg hη₀.le (hb2 k).1) (sub_nonneg.mpr hμ₁₂)
    have hterm2 : 0 ≤ (x₂ - x₁) * (1 + η * μ₁ - η * (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr ih.2) hfac
    linarith

private lemma scalarRec_two_pow_le_tail {α η ε' μ : ℝ} (hα : 0 < α) (hη₀ : 0 < η)
    (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3) (hη_tail : η < 1 / (4 * max (α ^ 2) |μ|))
    (hμ_ub : ε' * max μ 0 ≤ α ^ 2) (k : ℕ) :
    0 ≤ scalarRec 2 α η μ k ∧ (scalarRec 2 α η μ k) ^ 2 ≤ α ^ 2 / ε' := by
  have h4η : 4 * η * max (α ^ 2) |μ| < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max (α ^ 2) |μ|)).mp hη_tail; linarith
  rcases lt_or_ge μ 0 with hneg | hnn
  · have hstep :
        η < 1 / ((3 * ((2 : ℕ) : ℝ) - 2) * (max α (|μ| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^
          (2 * 2 - 2)) := by
      have hsq : (max α (|μ| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ 2 ≤ max (α ^ 2) |μ| := by
        rcases le_total α (|μ| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) with hle | hge
        · rw [max_eq_right hle, rpow_one_div_pow_nat (abs_nonneg μ) (by omega : 1 ≤ 2)]
          exact le_max_right _ _
        · rw [max_eq_left hge]; exact le_max_left _ _
      have hpos :
          0 < (3 * ((2 : ℕ) : ℝ) - 2) *
            (max α (|μ| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2) := by
        norm_num; positivity
      have hmul :
          η * ((3 * ((2 : ℕ) : ℝ) - 2) *
            (max α (|μ| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2)) < 1 := by
        norm_num; nlinarith
      exact (lt_div_iff₀ hpos).mpr hmul
    have hinv := scalarRec_mem_Ioc_of_neg le_rfl hα hneg hη₀ hstep k
    have hα_le : α ^ 2 ≤ α ^ 2 / ε' := by
      rw [le_div_iff₀ hε'₀]; nlinarith [sq_nonneg α]
    exact ⟨hinv.1.le, le_trans (pow_le_pow_left₀ hinv.1.le hinv.2.2 2) hα_le⟩
  · rcases le_or_gt μ (α ^ 2) with hle | hgt
    · have hstep_α : η < 1 / ((2 : ℕ) * α ^ (2 * 2 - 2)) := by
        have hpos : 0 < ((2 : ℕ) : ℝ) * α ^ (2 * 2 - 2) := by norm_num; positivity
        exact (lt_div_iff₀ hpos).mpr (by norm_num; nlinarith [le_max_left (α ^ 2) |μ|])
      have hinv := scalarRec_mem_Icc_of_nonneg_le le_rfl hα hnn hle hη₀ hstep_α k
      have hpos : 0 ≤ scalarRec 2 α η μ k := le_trans (Real.rpow_nonneg hnn _) hinv.1
      have hα_le : α ^ 2 ≤ α ^ 2 / ε' := by
        rw [le_div_iff₀ hε'₀]; nlinarith [sq_nonneg α]
      exact ⟨hpos, le_trans (pow_le_pow_left₀ hpos hinv.2.2 2) hα_le⟩
    · have hstep_mu : η < 1 / ((2 : ℕ) * μ ^ (2 - 2 / ((2 : ℕ) : ℝ))) := by
        have hμ_pos : 0 < μ := lt_trans (sq_pos_of_pos hα) hgt
        have hexp : (2 : ℝ) - 2 / ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
        have hpos : 0 < ((2 : ℕ) : ℝ) * μ := by positivity
        have hμ_le : μ ≤ max (α ^ 2) |μ| := le_trans (le_abs_self μ) (le_max_right _ _)
        exact (lt_div_iff₀ hpos).mpr (by norm_num; nlinarith)
      have hinv := scalarRec_mem_Icc_of_gt le_rfl hα hgt hη₀ hstep_mu k
      have hpos : 0 ≤ scalarRec 2 α η μ k := le_trans hα.le hinv.1
      have hsq : scalarRec 2 α η μ k ^ 2 ≤ μ := by
        have := pow_le_pow_left₀ hpos hinv.2.2 2
        rwa [rpow_one_div_pow_nat hnn (by omega : 1 ≤ 2)] at this
      have hμ_le : μ ≤ α ^ 2 / ε' := by
        rw [le_div_iff₀ hε'₀, mul_comm]
        rwa [max_eq_left hnn] at hμ_ub
      exact ⟨hpos, le_trans hsq hμ_le⟩

/-- For an antitone sequence `f : Fin n → ℝ`, `i` lies strictly below the cardinality of the
superlevel set `{j : c < f j}` if and only if `c < f i`. -/
theorem antitone_filter_card_lt_iff {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) (c : ℝ)
    (i : Fin n) :
    i.1 < (Finset.univ.filter (fun j : Fin n ↦ c < f j)).card ↔ c < f i := by
  set S := Finset.univ.filter (fun j : Fin n ↦ c < f j)
  constructor
  · intro hi
    by_contra hle; push Not at hle
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := by
      intro j hj
      have hjc : c < f j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hji; push Not at hji
      exact absurd (lt_of_lt_of_le hjc (hf (Fin.le_def.mpr hji))) (not_lt.mpr hle)
    have hcard_le : S.card ≤ (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)).card :=
      Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)).card = i.1 := by
      have : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) =
          (Finset.range i.1).attachFin (fun x hx ↦ lt_trans (Finset.mem_range.mp hx) i.2) := by
        ext j; simp [Finset.mem_range]
      rw [this, Finset.card_attachFin, Finset.card_range]
    omega
  · intro hi
    have hsub : (Finset.range (i.1 + 1)).attachFin
        (fun x hx ↦ Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) i.2) ⊆ S := by
      intro j hj
      have hj_lt : j.1 < i.1 + 1 := by simpa using hj
      have hj_le : j.1 ≤ i.1 := Nat.lt_succ_iff.mp hj_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hi (hf (Fin.le_def.mpr hj_le))⟩
    have hcard_ge := Finset.card_le_card hsub
    rw [Finset.card_attachFin, Finset.card_range] at hcard_ge
    omega

/-- Range bounds `L < |{j : c < f j}| ≤ n` for an antitone sequence `f : Fin n → ℝ` satisfying
`c < f L`. -/
theorem antitone_filter_card_range {n L : ℕ} (hLn : L < n) {f : Fin n → ℝ}
    (hf : Antitone f) {c : ℝ} (hcL : c < f ⟨L, hLn⟩) :
    L < (Finset.univ.filter (fun j : Fin n ↦ c < f j)).card ∧
      (Finset.univ.filter (fun j : Fin n ↦ c < f j)).card ≤ n := by
  have h1 : L < (Finset.univ.filter (fun j : Fin n ↦ c < f j)).card :=
    (antitone_filter_card_lt_iff hf c ⟨L, hLn⟩).mpr hcL
  have h2 : (Finset.univ.filter (fun j : Fin n ↦ c < f j)).card ≤ n := by
    calc
      (Finset.univ.filter (fun j : Fin n ↦ c < f j)).card ≤
          (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  exact ⟨h1, h2⟩

private lemma effectiveRank_perturbed_traj_bound {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {Wtilde : Matrix (Fin n) (Fin n) ℝ} (hWtilde : Wtilde.IsHermitian)
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3)
    (hα : 0 < α) (hα_lt : α ^ 2 < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η) (hη_spec : η < 1 / (4 * max 1 (Matrix.spectralNorm Wtilde)))
    {k : ℕ}
    (hk0 : t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1Threshold (max (sortedEig hWtilde ⟨L, hLn⟩) 0) ε' α η) :
    let L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rTop := (∑ i : Fin L, max (sortedEig hWtilde (Fin.castLE (by omega) i)) 0) / mu0
    |nuclearEffectiveRank (dmfProdTraj 2 n α η Wtilde k) - rTop| ≤
      ε * rTop + (2 * ((L' : ℝ) - (L : ℝ)) / cConst 2) * (muL / mu0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) := by
  intro L' mu0 muL rTop
  have hn : 0 < n := by omega
  have hanti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hmuL_pos : 0 < muL :=
    pos_of_mul_pos_right (lt_trans (sq_pos_of_pos hα) hα_lt) hε'₀.le
  have hmu_anti : Antitone (fun i : Fin n ↦ max (sortedEig hWtilde i) 0) :=
    fun a b hab ↦ max_le_max_right 0 (hanti hab)
  have hmu0_ge_muL : muL ≤ mu0 := hmu_anti (Fin.le_def.mpr (by omega : (0 : ℕ) ≤ L))
  have hmu0_pos : 0 < mu0 := lt_of_lt_of_le hmuL_pos hmu0_ge_muL
  have hdiv_lt : α ^ 2 / ε' < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
    (div_lt_iff₀' hε'₀).mpr hα_lt
  have hfilt_eq_div :
      L' = (Finset.univ.filter
        (fun i : Fin n ↦ α ^ 2 / ε' < max (sortedEig hWtilde i) 0)).card := by
    dsimp only [L']; congr 2; ext i; exact (div_lt_iff₀' hε'₀).symm
  obtain ⟨hLL'_lt, hL'n⟩ := antitone_filter_card_range hLn hmu_anti hdiv_lt
  rw [← hfilt_eq_div] at hLL'_lt hL'n
  have hspec_ge : ∀ i : Fin n, |sortedEig hWtilde i| ≤ Matrix.spectralNorm Wtilde :=
    spectralNorm_sortedEig_le hWtilde
  have h4η_spec : 4 * η * max 1 (Matrix.spectralNorm Wtilde) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (Matrix.spectralNorm Wtilde))).mp hη_spec
    linarith
  have hα_lt_muL : α ^ 2 < muL :=
    lt_trans hα_lt (mul_lt_of_lt_one_left hmuL_pos (by linarith))
  have hα_le_spec : α ^ 2 ≤ Matrix.spectralNorm Wtilde := by
    have hle0 : sortedEig hWtilde ⟨L, hLn⟩ ≤ |sortedEig hWtilde ⟨L, hLn⟩| := le_abs_self _
    have hmuL_le : muL ≤ Matrix.spectralNorm Wtilde :=
      max_le (le_trans hle0 (hspec_ge ⟨L, hLn⟩)) (Matrix.spectralNorm_nonneg Wtilde)
    linarith
  have hη_tail_all : ∀ i : Fin n, η < 1 / (4 * max (α ^ 2) |sortedEig hWtilde i|) := fun i ↦ by
    have hmax_le : max (α ^ 2) |sortedEig hWtilde i| ≤ max 1 (Matrix.spectralNorm Wtilde) :=
      le_trans (max_le hα_le_spec (hspec_ge i)) (le_max_right _ _)
    have hpos : 0 < 4 * max (α ^ 2) |sortedEig hWtilde i| := by positivity
    exact (lt_div_iff₀ hpos).mpr (by nlinarith)
  set d : Fin n → ℝ := fun i ↦ scalarRec 2 α η (sortedEig hWtilde i) k
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by
    rcases lt_or_ge (sortedEig hWtilde i) 0 with hneg | hnn
    · exact (scalarRec_two_pow_le_tail hα hη₀ hε'₀ hε'₁ (hη_tail_all i)
        (by rw [max_eq_right hneg.le, mul_zero]; exact sq_nonneg α) k).1
    · exact (scalarRec_two_mono_mu hα hη₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        hη_spec (le_trans hα_le_spec (le_max_right _ _)) hnn le_rfl
        (le_trans (le_abs_self _) (le_trans (hspec_ge i) (le_max_right _ _))) k).1
  have hd_anti_pos : ∀ {i j : Fin n}, i ≤ j → 0 ≤ sortedEig hWtilde j → d j ≤ d i := by
    intro i j hij hj_nn
    exact (scalarRec_two_mono_mu hα hη₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      hη_spec (le_trans hα_le_spec (le_max_right _ _)) hj_nn (hanti hij)
      (le_trans (le_abs_self _) (le_trans (hspec_ge i) (le_max_right _ _))) k).2
  have hlamL_pos : 0 < sortedEig hWtilde ⟨L, hLn⟩ := by
    by_contra hle; push Not at hle
    have hmuL0 : muL = 0 := max_eq_right hle
    linarith
  have hd0_ge_α : α ≤ d ⟨0, hn⟩ := by
    have hlam0_pos : 0 < sortedEig hWtilde ⟨0, hn⟩ :=
      lt_of_lt_of_le hlamL_pos (hanti (Fin.le_def.mpr (by omega : (0 : ℕ) ≤ L)))
    have hα_lt0 : α ^ 2 < sortedEig hWtilde ⟨0, hn⟩ := by
      have : muL ≤ sortedEig hWtilde ⟨0, hn⟩ := by
        simpa [muL, max_eq_left hlamL_pos.le] using
          hanti (Fin.le_def.mpr (by omega : (0 : ℕ) ≤ L))
      linarith
    have hstep0 :
        η < 1 / ((2 : ℕ) * (sortedEig hWtilde ⟨0, hn⟩) ^ (2 - 2 / ((2 : ℕ) : ℝ))) := by
      have hexp : (2 : ℝ) - 2 / ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
      have hpos : 0 < ((2 : ℕ) : ℝ) * sortedEig hWtilde ⟨0, hn⟩ := by positivity
      have hle_spec : sortedEig hWtilde ⟨0, hn⟩ ≤ max 1 (Matrix.spectralNorm Wtilde) :=
        le_trans (le_abs_self _) (le_trans (hspec_ge ⟨0, hn⟩) (le_max_right _ _))
      exact (lt_div_iff₀ hpos).mpr (by norm_num; nlinarith)
    exact (scalarRec_mem_Icc_of_gt le_rfl hα hα_lt0 hη₀ hstep0 k).1
  have hd_max_le : ∀ i : Fin n, d i ≤ d ⟨0, hn⟩ := fun i ↦ by
    rcases lt_or_ge (sortedEig hWtilde i) 0 with hneg | hnn
    · have hstep : η < 1 / ((3 * ((2 : ℕ) : ℝ) - 2) * (max α (|sortedEig hWtilde i| ^
          ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2)) := by
        have hsq : (max α (|sortedEig hWtilde i| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ 2 ≤
            max 1 (Matrix.spectralNorm Wtilde) := by
          rcases le_total α (|sortedEig hWtilde i| ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) with hle | hge
          · rw [max_eq_right hle, rpow_one_div_pow_nat (abs_nonneg _) (by omega : 1 ≤ 2)]
            exact le_trans (hspec_ge i) (le_max_right _ _)
          · rw [max_eq_left hge]; exact le_trans hα_le_spec (le_max_right _ _)
        have hpos : 0 < (3 * ((2 : ℕ) : ℝ) - 2) * (max α (|sortedEig hWtilde i| ^
            ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2) := by norm_num; positivity
        have hmul : η * ((3 * ((2 : ℕ) : ℝ) - 2) * (max α (|sortedEig hWtilde i| ^
            ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2)) < 1 := by norm_num; nlinarith
        exact (lt_div_iff₀ hpos).mpr hmul
      exact le_trans (scalarRec_mem_Ioc_of_neg le_rfl hα hneg hη₀ hstep k).2.2 hd0_ge_α
    · exact hd_anti_pos (Fin.le_def.mpr (Nat.zero_le _)) hnn
  have heff_eq :
      nuclearEffectiveRank (dmfProdTraj 2 n α η Wtilde k) =
        (∑ i : Fin n, (d i) ^ 2) / (d ⟨0, hn⟩) ^ 2 := by
    rw [nuclearEffectiveRank_def, lemma_dp_dynamics_prod 2 n α η hWtilde k,
      nuclearNorm_conj_diagonal (eigMatrix_transpose_mul_self hWtilde) (fun i ↦ sq_nonneg (d i))]
    have hVorth : (eigMatrix hWtilde).IsOrthonormalCols := eigMatrix_isOrthonormalCols hWtilde
    rw [hVorth.spectralNorm_mul_transpose_right, hVorth.spectralNorm_mul_left]
    have hdiag_norm :
        Matrix.spectralNorm (Matrix.diagonal (fun i : Fin n ↦ (d i) ^ 2)) = (d ⟨0, hn⟩) ^ 2 := by
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hd_nn i) (hd_max_le i) 2
      · have h1 := norm_le_pi_norm (fun i : Fin n ↦ (d i) ^ 2) ⟨0, hn⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    rw [hdiag_norm]
  rw [heff_eq]
  have htop : ∀ i : Fin L,
      |(d ⟨i.1, by omega⟩) ^ 2 - max (sortedEig hWtilde ⟨i.1, by omega⟩) 0| ≤
        (ε / 4) * max (sortedEig hWtilde ⟨i.1, by omega⟩) 0 := by
    intro i
    have hi_le_L : (⟨i.1, by omega⟩ : Fin n) ≤ ⟨L, hLn⟩ := Fin.le_def.mpr i.2.le
    have hmui_ge : muL ≤ max (sortedEig hWtilde ⟨i.1, by omega⟩) 0 := hmu_anti hi_le_L
    have hmui_pos : 0 < max (sortedEig hWtilde ⟨i.1, by omega⟩) 0 :=
      lt_of_lt_of_le hmuL_pos hmui_ge
    have hlami_pos : 0 < sortedEig hWtilde ⟨i.1, by omega⟩ := by
      by_contra hle; push Not at hle; rw [max_eq_right hle] at hmui_pos; linarith
    have hmui_eq : max (sortedEig hWtilde ⟨i.1, by omega⟩) 0 =
        sortedEig hWtilde ⟨i.1, by omega⟩ :=
      max_eq_left hlami_pos.le
    have hα_lti : α ^ 2 < sortedEig hWtilde ⟨i.1, by omega⟩ := by linarith
    have hη_lti : η < 1 / (4 * sortedEig hWtilde ⟨i.1, by omega⟩) := by
      have hle_spec : sortedEig hWtilde ⟨i.1, by omega⟩ ≤ max 1 (Matrix.spectralNorm Wtilde) :=
        le_trans (le_abs_self _) (le_trans (hspec_ge ⟨i.1, by omega⟩) (le_max_right _ _))
      exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hk_le_sup : t2Id (max (sortedEig hWtilde ⟨i.1, by omega⟩) 0)
        (Real.sqrt (max (sortedEig hWtilde ⟨i.1, by omega⟩) 0) / 8 * ε) α η ≤ (k : ℝ) := by
      have hle_sup : t2Id (max (sortedEig hWtilde ⟨i.1, by omega⟩) 0)
          (Real.sqrt (max (sortedEig hWtilde ⟨i.1, by omega⟩) 0) / 8 * ε) α η ≤
          t0Threshold (by omega : 0 < L)
            (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η := by
        rw [t0Threshold_def]
        exact le_trans (Finset.le_sup'
          (fun j : Fin L ↦ t2Id (max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0)
            (Real.sqrt (max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) / 8 * ε) α η)
          (Finset.mem_univ i)) (le_max_right _ _)
      exact le_trans hle_sup hk0
    rw [hmui_eq] at hk_le_sup ⊢
    exact ((t2Id_mode_bounds hα hα_lti hε₀ hε₁ hε'₀ hε'₁ hη₀ hη_lti).1 k hk_le_sup).2
  have hmid : ∀ i : Fin n, L ≤ i.1 → i.1 < L' →
      (d i) ^ 2 ≤ (ε' / cConst 2) * muL := by
    intro i hLi hiL'
    rw [hfilt_eq_div] at hiL'
    have hi_pos : 0 < max (sortedEig hWtilde i) 0 :=
      lt_of_le_of_lt (by positivity : 0 ≤ α ^ 2 / ε')
        ((antitone_filter_card_lt_iff hmu_anti (α ^ 2 / ε') i).mp hiL')
    have hlami_nn : 0 ≤ sortedEig hWtilde i := by
      by_contra hlt; push Not at hlt; rw [max_eq_right hlt.le] at hi_pos; linarith
    have hdi_le_dL : d i ≤ d ⟨L, hLn⟩ := hd_anti_pos (Fin.le_def.mpr hLi) hlami_nn
    have hη_ltL : η < 1 / (4 * max (sortedEig hWtilde ⟨L, hLn⟩) 0) := by
      have hle_spec : muL ≤ max 1 (Matrix.spectralNorm Wtilde) :=
        max_le (le_trans (le_abs_self _) (le_trans (hspec_ge ⟨L, hLn⟩) (le_max_right _ _)))
          (le_trans zero_le_one (le_max_left _ _))
      exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hdL_sq : (d ⟨L, hLn⟩) ^ 2 ≤ (ε' / (1 - ε')) * muL := by
      have h2 := (t2Id_mode_bounds hα hα_lt_muL hε₀ hε₁ hε'₀ hε'₁ hη₀ hη_ltL).2 k hα_lt hk1
      have hmuL_eq : max (sortedEig hWtilde ⟨L, hLn⟩) 0 = sortedEig hWtilde ⟨L, hLn⟩ :=
        max_eq_left hlamL_pos.le
      dsimp only [muL] at h2 ⊢
      rw [hmuL_eq] at h2 ⊢
      exact h2
    have hdi_sq : (d i) ^ 2 ≤ (d ⟨L, hLn⟩) ^ 2 := pow_le_pow_left₀ (hd_nn i) hdi_le_dL 2
    have hc2_le : ε' / (1 - ε') ≤ ε' / cConst 2 := by
      have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
      rw [hc2]
      exact div_le_div_of_nonneg_left hε'₀.le (by norm_num) (by linarith)
    exact le_trans hdi_sq (le_trans hdL_sq (mul_le_mul_of_nonneg_right hc2_le hmuL_pos.le))
  have htail : ∀ i : Fin n, L' ≤ i.1 → (d i) ^ 2 ≤ α ^ 2 / ε' := by
    intro i hL'i
    have hnot : ¬ α ^ 2 < ε' * max (sortedEig hWtilde i) 0 := by
      intro hlt
      have h1 : i.1 < L' := by
        rw [hfilt_eq_div]
        exact (antitone_filter_card_lt_iff hmu_anti (α ^ 2 / ε') i).mpr
          ((div_lt_iff₀' hε'₀).mpr hlt)
      omega
    push Not at hnot
    exact (scalarRec_two_pow_le_tail hα hη₀ hε'₀ hε'₁ (hη_tail_all i) hnot k).2
  exact chou_thm35_sum_bound le_rfl hL1 hLn (by omega) hL'n hε₀ hε₁ hε'₀ hmu0_pos hd_nn htop
    hmid htail

/-- **Discrete low-rank effective-rank plateau** (`main.tex` Theorem 2.1; Chou et al. 2024,
Theorem 3.5, explicit `N = 2` on `t0Threshold` and `t1Threshold`): for a symmetric positive
semidefinite ground-truth matrix `What` with nonincreasing sorted eigenvalues
`λ_0 ≥ ... ≥ λ_{n-1} ≥ 0` and `λ_L > 0`, `1 ≤ L < n`, `ε ∈ (0, 1)`, `ε' ∈ (0, 1/3)`,
`α^2 < ε' λ_L`, and `0 < η < [4 max{1, λ_0}]^{-1}`, every iterate `k ∈ [T_0, T_1]` satisfies
`|r(What_L) - r(W(k))| ≤ ε r(What_L) + 6 (L' - L) (λ_{L+1} / λ_1) ε' +`
`(n - L') (2 α^2 / (ε' λ_1))`. -/
theorem prop_EffectiveRankDiscretePSD_two {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {What : Matrix (Fin n) (Fin n) ℝ} (hWhat : What.IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlamL_pos : 0 < sortedEig hWhat ⟨L, hLn⟩)
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3)
    (hα : 0 < α) (hα_lt : α ^ 2 < ε' * sortedEig hWhat ⟨L, hLn⟩)
    (hη₀ : 0 < η) (hη₁ : η < 1 / (4 * max 1 (sortedEig hWhat ⟨0, by omega⟩)))
    {k : ℕ}
    (hk0 : t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ sortedEig hWhat (Fin.castLE (by omega) j)) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1Threshold (sortedEig hWhat ⟨L, hLn⟩) ε' α η) :
    let L' := (Finset.univ.filter (fun i : Fin n ↦ α ^ 2 < ε' * sortedEig hWhat i)).card
    let lam0 := sortedEig hWhat ⟨0, by omega⟩
    let lamL := sortedEig hWhat ⟨L, hLn⟩
    |nuclearEffectiveRank (rankLTrunc hWhat L) -
        nuclearEffectiveRank (dmfProdTraj 2 n α η What k)| ≤
      ε * nuclearEffectiveRank (rankLTrunc hWhat L) +
        (2 * ((L' : ℝ) - (L : ℝ)) / cConst 2) * (lamL / lam0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * lam0)) := by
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
  have hb := effectiveRank_perturbed_traj_bound hL1 hLn hWhat hε₀ hε₁ hε'₀ hε'₁
    hα (by rwa [hmaxL]) hη₀ (by rwa [hspec_eq])
    (by simpa [hmax_eq] using hk0) (by rwa [hmaxL])
  dsimp only at hb
  simp only [hmax_eq] at hb
  rw [hr_eq, abs_sub_comm]
  exact hb

/-! ### 2. Stability of Low-Rank Implicit Regularization (`N = 2`) -/

/-- Effective-rank perturbation bound between `Ŵ_L` and `W̃^+_L` (`main.tex` eq. (67)):
`|r(Ŵ_L) - r(W̃^+_L)| ≤ 2 L ‖E‖ / λ_1`. -/
theorem effectiveRank_rankLTrunc_sub_posPart_le {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlam0_pos : 0 < sortedEig hWhat ⟨0, by omega⟩)
    (hmu0_pos : 0 < max (sortedEig hWtilde ⟨0, by omega⟩) 0) :
    |nuclearEffectiveRank (rankLTrunc hWhat L) -
        nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)| ≤
      2 * (L : ℝ) * (Matrix.spectralNorm E / sortedEig hWhat ⟨0, by omega⟩) := by
  have hn : 0 < n := by omega
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  rw [nuclearEffectiveRank_rankLTrunc hL1 hLn hWhat hnonneg,
    nuclearEffectiveRank_posPart_rankLTrunc hL1 hLn hWtilde]
  set lam0 := sortedEig hWhat ⟨0, hn⟩
  set mu0 := max (sortedEig hWtilde ⟨0, hn⟩) 0
  set S_hat := ∑ i : Fin L, sortedEig hWhat (Fin.castLE hLn i)
  set S_tilde := ∑ i : Fin L, max (sortedEig hWtilde (Fin.castLE hLn i)) 0
  have hA11 : |S_hat / lam0 - S_tilde / lam0| ≤ (L : ℝ) * Matrix.spectralNorm E / lam0 := by
    rw [← sub_div, abs_div, abs_of_pos hlam0_pos]
    refine div_le_div_of_nonneg_right ?_ hlam0_pos.le
    dsimp only [S_hat, S_tilde]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin L, (sortedEig hWhat (Fin.castLE hLn i) -
          max (sortedEig hWtilde (Fin.castLE hLn i)) 0)|
          ≤ ∑ i : Fin L, |sortedEig hWhat (Fin.castLE hLn i) -
              max (sortedEig hWtilde (Fin.castLE hLn i)) 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin L, Matrix.spectralNorm E := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_sub_comm, ← max_eq_left (hnonneg (Fin.castLE hLn i))]
            exact weyl_posPart_eigenvalue_bound hWhat hE hWtilde (Fin.castLE hLn i)
      _ = (L : ℝ) * Matrix.spectralNorm E := by simp
  have hS_tilde_le : S_tilde ≤ (L : ℝ) * mu0 := by
    calc
      S_tilde ≤ ∑ _i : Fin L, mu0 := Finset.sum_le_sum fun i _ ↦
        max_le_max_right 0 (hWtilde_anti (Fin.le_def.mpr (Nat.zero_le _)))
      _ = (L : ℝ) * mu0 := by simp
  have hS_tilde_nn : 0 ≤ S_tilde := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hA12 : |S_tilde / lam0 - S_tilde / mu0| ≤ (L : ℝ) * Matrix.spectralNorm E / lam0 := by
    have hid : S_tilde / lam0 - S_tilde / mu0 = S_tilde * (mu0 - lam0) / (lam0 * mu0) := by
      field_simp [hlam0_pos.ne', hmu0_pos.ne']
    rw [hid, abs_div, abs_mul, abs_of_nonneg hS_tilde_nn, abs_of_pos (mul_pos hlam0_pos hmu0_pos)]
    have hdiff0 : |mu0 - lam0| ≤ Matrix.spectralNorm E := by
      have hw := weyl_posPart_eigenvalue_bound hWhat hE hWtilde ⟨0, hn⟩
      rwa [max_eq_left (hnonneg ⟨0, hn⟩)] at hw
    calc
      S_tilde * |mu0 - lam0| / (lam0 * mu0)
          ≤ ((L : ℝ) * mu0 * Matrix.spectralNorm E) / (lam0 * mu0) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hS_tilde_le hdiff0 (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg L) hmu0_pos.le))
              (mul_pos hlam0_pos hmu0_pos).le
      _ = (L : ℝ) * Matrix.spectralNorm E / lam0 := by field_simp [hlam0_pos.ne', hmu0_pos.ne']
  have htri : |S_hat / lam0 - S_tilde / mu0| ≤
      |S_hat / lam0 - S_tilde / lam0| + |S_tilde / lam0 - S_tilde / mu0| := abs_sub_le _ _ _
  linarith [show (L : ℝ) * Matrix.spectralNorm E / lam0 + (L : ℝ) * Matrix.spectralNorm E / lam0 =
    2 * (L : ℝ) * (Matrix.spectralNorm E / lam0) by ring]

/-- **Stability of low-rank implicit regularization under additive perturbation** (`main.tex`
Theorem 5.1, `thm:gd-dp-ib`, eq. (48), explicit `N = 2` on `t0Threshold` and `t1Threshold`): for
`1 ≤ L < n`, `0 < λ_1`, `0 < (λ̃_{L+1})_+`, `ε ∈ (0, 1)`, `ε' ∈ (0, 1/3)`, `α^2 < ε' (λ̃_{L+1})_+`,
and `0 < η < [4 max{1, ‖W̃‖}]^{-1}`, for every `k ∈ [T̃_0, T̃_1]`,
`|r(Ŵ_L) - r(W(k))| ≤ 2 L (‖E‖ / λ_1) + ε r(W̃^+_L) + 6 (L' - L) ((λ̃_{L+1})_+ / (λ̃_1)_+) ε' +`
`(n - L') (2 α^2 / (ε' (λ̃_1)_+))`. -/
theorem thm_gd_dp_ib_two {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlam0_pos : 0 < sortedEig hWhat ⟨0, by omega⟩)
    (hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3)
    (hα : 0 < α) (hα_lt : α ^ 2 < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η) (hη_spec : η < 1 / (4 * max 1 (Matrix.spectralNorm (What + E))))
    {k : ℕ}
    (hk0 : t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1Threshold (max (sortedEig hWtilde ⟨L, hLn⟩) 0) ε' α η) :
    let L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    let lam0 := sortedEig hWhat ⟨0, by omega⟩
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)
    |nuclearEffectiveRank (rankLTrunc hWhat L) -
        nuclearEffectiveRank (dmfProdTraj 2 n α η (What + E) k)| ≤
      2 * (L : ℝ) * (Matrix.spectralNorm E / lam0) +
        ε * rWtildeL +
        (2 * ((L' : ℝ) - (L : ℝ)) / cConst 2) * (muL / mu0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) := by
  intro L' lam0 mu0 muL rWtildeL
  have hmu0_pos : 0 < mu0 :=
    lt_of_lt_of_le hmuL_pos
      (max_le_max_right 0 ((sortedEig_antitone hWtilde) (Fin.le_def.mpr (by omega : 0 ≤ L))))
  have hrWtilde_eq : rWtildeL =
      (∑ i : Fin L, max (sortedEig hWtilde (Fin.castLE (by omega) i)) 0) / mu0 :=
    nuclearEffectiveRank_posPart_rankLTrunc hL1 (by omega) hWtilde
  have hA1 := effectiveRank_rankLTrunc_sub_posPart_le hL1 (by omega) hWhat hE hWtilde
    hnonneg hlam0_pos hmu0_pos
  have hA2 := effectiveRank_perturbed_traj_bound hL1 hLn hWtilde
    hε₀ hε₁ hε'₀ hε'₁ hα hα_lt hη₀ hη_spec hk0 hk1
  dsimp only at hA2
  rw [← hrWtilde_eq, abs_sub_comm] at hA2
  have htri :
      |nuclearEffectiveRank (rankLTrunc hWhat L) -
          nuclearEffectiveRank (dmfProdTraj 2 n α η (What + E) k)| ≤
        |nuclearEffectiveRank (rankLTrunc hWhat L) -
            nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)| +
          |nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L) -
            nuclearEffectiveRank (dmfProdTraj 2 n α η (What + E) k)| := abs_sub_le _ _ _
  linarith

/-- Simplified effective-rank perturbation bound (`main.tex` Theorem 5.1, eq. (49)–(50), explicit
`N = 2` on `t0Threshold` and `t1Threshold`): under the parameter choice
`ε' = c_2 min{ ((λ̃_1)_+ / (λ̃_{L+1})_+) (ε r(W̃^+_L) / (2(n - L))), 1 }` and
`α^2 = min{ ε' (λ̃_1)_+ (ε r(W̃^+_L) / (2(n - L))), ε' (λ̃_{L+1})_+ }`, the upper bound in
`thm_gd_dp_ib_two` simplifies to `2 L (‖E‖ / λ_1) + 3 ε r(W̃^+_L)`. -/
theorem thm_gd_dp_ib_two_simplified {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hlam0_pos : 0 < sortedEig hWhat ⟨0, by omega⟩)
    (hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {η : ℝ} (hη₀ : 0 < η) (hη_spec : η < 1 / (4 * max 1 (Matrix.spectralNorm (What + E)))) :
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)
    let ε' := cConst 2 * min ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) 1
    let α := min (Real.sqrt (ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))))
      (Real.sqrt (ε' * muL))
    ∀ k : ℕ,
      t0Threshold (by omega : 0 < L)
        (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ) →
      (k : ℝ) ≤ t1Threshold muL ε' α η →
      |nuclearEffectiveRank (rankLTrunc hWhat L) -
          nuclearEffectiveRank (dmfProdTraj 2 n α η (What + E) k)| ≤
        2 * (L : ℝ) * (Matrix.spectralNorm E / sortedEig hWhat ⟨0, by omega⟩) +
          3 * ε * rWtildeL := by
  intro mu0 muL rWtildeL ε' α k hk0 hk1
  have hnL_pos : (0 : ℝ) < (n : ℝ) - (L : ℝ) := by
    have : (L : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hLn; linarith
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hmu0_pos : 0 < mu0 :=
    lt_of_lt_of_le hmuL_pos (max_le_max_right 0 (hWtilde_anti (Fin.le_def.mpr (by omega : 0 ≤ L))))
  have hrWtilde_pos : 0 < rWtildeL := by
    dsimp only [rWtildeL]
    rw [nuclearEffectiveRank_posPart_rankLTrunc hL1 (by omega) hWtilde]
    refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hL1⟩, Finset.mem_univ _⟩) hmu0_pos
    exact lt_of_lt_of_le hmuL_pos
      (max_le_max_right 0 (hWtilde_anti (Fin.le_def.mpr i.2.le)))
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  by_cases hregime : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) < 1
  · have hmin_eq : min ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) 1 =
        (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) :=
      min_eq_left hregime.le
    have hε'_eq :
        ε' = (1 / 3) * ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) := by
      dsimp only [ε']; rw [hc2, hmin_eq]
    have hε'₀ : 0 < ε' := by rw [hε'_eq]; positivity
    have hε'₁ : ε' < 1 / 3 := by rw [hε'_eq]; nlinarith
    have hbranch_lt : ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) < ε' * muL := by
      have hmul : mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) < muL := by
        have h1 : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL < 1 * muL :=
          (mul_lt_mul_iff_of_pos_right hmuL_pos).mpr hregime
        have heq : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL =
            mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
          have hmuL_ne : muL ≠ 0 := hmuL_pos.ne'
          field_simp [hmuL_ne]
        linarith
      nlinarith
    have hα_eq : α = Real.sqrt (ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) :=
      min_eq_left (Real.sqrt_le_sqrt hbranch_lt.le)
    have hα : 0 < α := by rw [hα_eq]; exact Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
      rw [hα_eq]; exact Real.sq_sqrt (by positivity)
    have hα_lt : α ^ 2 < ε' * muL := by linarith
    have hmain := thm_gd_dp_ib_two hL1 hLn hWhat hE hWtilde hnonneg hlam0_pos hmuL_pos
      hε₀ hε₁ hε'₀ hε'₁ hα hα_lt hη₀ hη_spec hk0 hk1
    dsimp only at hmain
    set L' :=
      (Finset.univ.filter (fun i : Fin n ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    have hmu_anti : Antitone (fun i : Fin n ↦ max (sortedEig hWtilde i) 0) :=
      fun a b hab ↦ max_le_max_right 0 (hWtilde_anti hab)
    have hdiv_lt : α ^ 2 / ε' < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
      (div_lt_iff₀' hε'₀).mpr hα_lt
    have hfilt_eq_div :
        L' = (Finset.univ.filter
          (fun i : Fin n ↦ α ^ 2 / ε' < max (sortedEig hWtilde i) 0)).card := by
      dsimp only [L']; congr 2; ext i; exact (div_lt_iff₀' hε'₀).symm
    obtain ⟨hLL'_lt, hL'n⟩ := antitone_filter_card_range hLn hmu_anti hdiv_lt
    rw [← hfilt_eq_div] at hLL'_lt hL'n
    have hL'_sub : (L' : ℝ) - (L : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
      have : (L' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hL'n; linarith
    have hn_sub : (n : ℝ) - (L' : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
      have : (L : ℝ) ≤ (L' : ℝ) := Nat.cast_le.mpr hLL'_lt.le; linarith
    have hterm1 : (2 * ((L' : ℝ) - (L : ℝ)) / cConst 2) * (muL / mu0) * ε' ≤ ε * rWtildeL := by
      calc
        (2 * ((L' : ℝ) - (L : ℝ)) / cConst 2) * (muL / mu0) * ε'
            ≤ (2 * ((n : ℝ) - (L : ℝ)) / cConst 2) * (muL / mu0) * ε' := by
              have hc2_pos : 0 < cConst 2 := by rw [hc2]; norm_num
              have hdiv : 2 * ((L' : ℝ) - (L : ℝ)) / cConst 2 ≤
                  2 * ((n : ℝ) - (L : ℝ)) / cConst 2 :=
                div_le_div_of_nonneg_right (by linarith) hc2_pos.le
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ε * rWtildeL := by
              rw [hc2, hε'_eq]
              have hmuL_ne : muL ≠ 0 := hmuL_pos.ne'
              have hmu0_ne : mu0 ≠ 0 := hmu0_pos.ne'
              have hnL_ne : (n : ℝ) - (L : ℝ) ≠ 0 := hnL_pos.ne'
              field_simp [hmu0_ne, hmuL_ne, hnL_ne]
    have hterm2 : ((n : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) ≤ ε * rWtildeL := by
      have hnn2 : 0 ≤ 2 * α ^ 2 / (ε' * mu0) := by positivity
      calc
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * mu0))
            ≤ ((n : ℝ) - (L : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) :=
              mul_le_mul_of_nonneg_right hn_sub hnn2
        _ = ε * rWtildeL := by
              rw [hα_sq]
              field_simp [hε'₀.ne', hmu0_pos.ne', hnL_pos.ne']
    linarith
  · push Not at hregime
    have hmin_eq : min ((mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ))))) 1 = 1 :=
      min_eq_right hregime
    have hε'_eq : ε' = 1 / 3 := by dsimp only [ε']; rw [hc2, hmin_eq, mul_one]
    have hε'₀ : 0 < ε' := by rw [hε'_eq]; norm_num
    have hbranch_ge : ε' * muL ≤ ε' * mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
      have h1 : 1 * muL ≤ (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL :=
        mul_le_mul_of_nonneg_right hregime hmuL_pos.le
      have heq : (mu0 / muL) * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) * muL =
          mu0 * (ε * rWtildeL / (2 * ((n : ℝ) - (L : ℝ)))) := by
        have hmuL_ne : muL ≠ 0 := hmuL_pos.ne'
        field_simp [hmuL_ne]
      rw [one_mul, heq] at h1
      nlinarith
    have hα_eq : α = Real.sqrt (ε' * muL) := min_eq_right (Real.sqrt_le_sqrt hbranch_ge)
    have hα_pos : 0 < α := by rw [hα_eq]; exact Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = muL / 3 := by
      rw [hα_eq, Real.sq_sqrt (by positivity), hε'_eq]; ring
    have hT1_zero : t1Threshold muL ε' α η = 0 := by
      rw [t1Threshold_def, hε'_eq]
      have h1 : 1 / (1 / 3 : ℝ) - 1 = 2 := by norm_num
      have h2 : muL / α ^ 2 - 1 = 2 := by
        rw [hα_sq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hmuL_pos.ne']
        norm_num
      rw [h1, h2, sub_self, mul_zero]
    have hT0_ge : 1 ≤ t0Threshold (by omega : 0 < L)
        (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η := by
      have hle_sup : t2Id mu0 (Real.sqrt mu0 / 8 * ε) α η ≤ t0Threshold (by omega : 0 < L)
          (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η := by
        rw [t0Threshold_def]
        exact le_trans (Finset.le_sup'
          (fun j : Fin L ↦ t2Id (max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0)
            (Real.sqrt (max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) / 8 * ε) α η)
          (Finset.mem_univ ⟨0, hL1⟩)) (le_max_right _ _)
      have hmuL_le_mu0 : muL ≤ mu0 :=
        max_le_max_right 0 (hWtilde_anti (Fin.le_def.mpr (by omega : 0 ≤ L)))
      have ht1_nn : 0 ≤ 1 / (2 * η * mu0) * (Real.log (mu0 / α ^ 2 - 1) - Real.log 2) := by
        have hgt2 : 2 ≤ mu0 / α ^ 2 - 1 := by
          rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hα_pos)]; linarith [hα_sq]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log zero_lt_two hgt2))
      have ht2_ge1 : (1 : ℝ) ≤ (⌈Real.sqrt (mu0 / 3) * (1 / α)⌉ : ℝ) := by
        exact_mod_cast Int.one_le_ceil_iff.mpr (by positivity)
      have ht3_nn : 0 ≤ (Real.log (Real.sqrt mu0 / (Real.sqrt mu0 / 8 * ε)) -
          |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - 2 * η * mu0 / 3)| := by
        have hsq_ne : Real.sqrt mu0 ≠ 0 := (Real.sqrt_pos.mpr hmu0_pos).ne'
        rw [show Real.sqrt mu0 / (Real.sqrt mu0 / 8 * ε) = 8 / ε by field_simp [hsq_ne, hε₀.ne']]
        exact div_nonneg (kEps_pos ⟨hε₀, hε₁⟩).le (abs_nonneg _)
      rw [t2Id_def] at hle_sup
      linarith
    exfalso; linarith

end Papers.arxiv_2605_28613
