module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanie Schreiber, Tyrus Berry, Zeeshan
   Ahmed, "Orthogonal Dendritic Intrinsic Networks: An Architecture for Significance-Ordered,
   Orthogonal Latent Spaces", arXiv:2607.05653 (v1), https://arxiv.org/abs/2607.05653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05653.OrderedPCA
public import Papers.arxiv_2607_05653.MseOrthogonality

/-!
# Combined Linear ODIN Loss Equivalence, Latent Mode Alignment, and Solution Hierarchy

Formalizes Section 3.2 (`\label{thm:odin_loss}`, lines 252–263), Section 4.1 (`Latent Modes` and
cross-correlation alignment, lines 283–288, 300–313), Table 1 (`\label{tab:solutions}`, lines
714–726), and Appendix B.3 (lines 818–844) of `arXiv:2607.05653v1`:
1. Frobenius off-diagonal representation of `odinLoss X W 1` and universal lower bound / exact
   attainment of `odinLoss X W lam` for every `0 ≤ lam`.
2. Appendix B.3 signed-permutation reduction: exact formula for `dendriticLoss` on any unordered
   PCA basis `W = V_{[k]} * (σ.permMatrix ℝ * diagonal ε)` and strict rearrangement optimality
   exclusively at `σ = 1`.
3. Complete global-minimizer characterization for `odinLoss X · lam` (`0 ≤ lam`, specialized to
   `lam = 1` for `\label{thm:odin_loss}`): `W` minimizes `odinLoss` iff `W = V_{[k]} * Σ` for
   some sign-diagonal matrix `Σ`.
4. Exact latent-mode identity `linearLatentModes X W = diagonal (ε_i s_i^2) * V_{[k]}ᵀ` and
   principal-axis cross-correlation alignment.
5. Nested solution-set hierarchy (`ODIN = Dendrites ⊆ MSE + Orth ⊆ MSE / PCA`) and strict
   separation at both inclusions whenever `2 ≤ k`.

## Main declarations

* `odinLoss_one_eq_dendriticLoss_add_half_frobenius`: off-diagonal Frobenius form of `odinLoss`.
* `dendriticLoss_prefixCols_mul_signedPerm_eq`,
  `dendriticLoss_prefixCols_mul_signedPerm_eq_opt_iff`: Appendix B.3 rearrangement identity and
  uniqueness at the identity permutation.
* `odinLoss_ge_opt`, `odinLoss_prefixCols_mul_signDiagonal`, `isLeast_odinLoss`,
  `odinLoss_eq_min_iff_exists_signDiagonal`, `odinLoss_one_eq_min_iff_exists_signDiagonal`,
  `odinLoss_eq_min_iff_of_distinct_pos_singularValues`: Theorem `\label{thm:odin_loss}`.
* `linearLatentModes_prefixCols_mul_signDiagonal`,
  `linearLatentModes_crossCorrelation_eq_diagonal`,
  `normalizedLatentModes_crossCorrelation_error_zero`: Section 4.1 latent-mode alignment.
* `odin_solution_hierarchy`, `strict_separation_mseOrth_not_dendritic`,
  `strict_separation_mse_not_mseOrth`: Table 1 (`\label{tab:solutions}`) hierarchy and strict
  inclusions for `2 ≤ k`.

## Source correspondence

* `ODIN_JMLR.tex` (`arXiv:2607.05653v1`), lines 252–263
  (`\label{thm:odin_loss}`), 283–313 (`\label{eq:correlation_error}`), 714–726
  (`\label{tab:solutions}`), and 818–844.

## Formalization notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for the optimal-value
complementary formula `(k : ℝ) * ‖X‖ ^ 2 - ∑ (k - j) s_j^2` and the boundary singular-value
gap `s_k > s_{k+1}` when `k < n` (Theorems 4 and 13).
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Combined ODIN Objective and Appendix B.3 Rearrangement Proof -/

section CombinedOdinLoss

/-- Off-diagonal squared Frobenius form of the linear ODIN objective (`ODIN_JMLR.tex:254`). -/
theorem odinLoss_one_eq_dendriticLoss_add_half_frobenius {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    odinLoss X W 1 =
      dendriticLoss X W +
        (1 / 2 : ℝ) *
          ‖Wᵀ * (Xᵀ * X) * W - Matrix.diagonal (Matrix.diag (Wᵀ * (Xᵀ * X) * W))‖ ^ 2 := by
  have hgram : (X * W)ᵀ * (X * W) = Wᵀ * (Xᵀ * X) * W := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [odinLoss_def, one_mul, orthPenalty_eq_half_frobenius, hgram]

/-- Appendix B.3 explicit formula (`ODIN_JMLR.tex:831–842`): on any signed-permutation basis
`W = V_{[k]} * (σ.permMatrix ℝ * diagonal ε)`, `orthPenalty (X * W) = 0` and
`dendriticLoss X W` equals `(k : ℝ) * ‖X‖ ^ 2 - ∑ j, (k - j.1) * s_{σ⁻¹ j}^2`. -/
theorem dendriticLoss_prefixCols_mul_signedPerm_eq {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (σ : Equiv.Perm (Fin k)) {ε : Fin k → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    let A := σ.permMatrix ℝ * Matrix.diagonal ε
    let W := prefixCols D.V hk * A
    orthPenalty (X * W) = 0 ∧
      nestedPcaVariance X W =
        ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue (σ⁻¹ j) ^ 2 ∧
      dendriticLoss X W =
        (k : ℝ) * ‖X‖ ^ 2 -
          ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue (σ⁻¹ j) ^ 2 := by
  intro A W
  have hA : IsSignedPermMatrix A := (isSignedPermMatrix_iff A).mpr ⟨σ, ε, hε, rfl⟩
  obtain ⟨horth, _⟩ := mseOrthLoss_prefixCols_mul_signedPerm hk hD hA
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hVcols : (prefixCols D.V hk).IsOrthonormalCols :=
    isOrthonormalCols_prefixCols_of_mem_orthogonalGroup hVmem hk
  have hAcols : A.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hA.mem_orthogonalGroup
  have hWcols : W.IsOrthonormalCols := hVcols.mul hAcols
  have hgram : Wᵀ * (Xᵀ * X) * W =
      Matrix.diagonal (fun j : Fin k ↦ X.singularValue (σ⁻¹ j) ^ 2) := by
    have h1 : Wᵀ * (Xᵀ * X) * W =
        Aᵀ * ((X * prefixCols D.V hk)ᵀ * (X * prefixCols D.V hk)) * A := by
      simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, gram_mul_prefixCols_eq_diagonal hk hD]
    exact signedPerm_transpose_mul_diagonal_mul (fun i : Fin k ↦ X.singularValue i ^ 2) σ hε
  have hnest :
      nestedPcaVariance X W =
        ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue (σ⁻¹ j) ^ 2 := by
    rw [nestedPcaVariance_eq_weighted_sum_diag, hgram]
    simp
  refine ⟨horth, hnest, ?_⟩
  rw [dendriticLoss_eq_sub_nestedPcaVariance_of_isOrthonormalCols X hWcols, hnest]

/-- Appendix B.3 strict rearrangement optimality (`ODIN_JMLR.tex:842–844`): when the top `k`
singular values are strictly decreasing, a signed-permutation basis
`W = V_{[k]} * (σ.permMatrix ℝ * diagonal ε)` achieves the minimum `dendriticLoss` iff `σ = 1`. -/
theorem dendriticLoss_prefixCols_mul_signedPerm_eq_opt_iff {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (σ : Equiv.Perm (Fin k)) {ε : Fin k → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    dendriticLoss X (prefixCols D.V hk * (σ.permMatrix ℝ * Matrix.diagonal ε)) =
      (k : ℝ) * ‖X‖ ^ 2 - ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2 ↔
      σ = 1 := by
  obtain ⟨_, hnest, hdend⟩ := dendriticLoss_prefixCols_mul_signedPerm_eq hk hD σ hε
  constructor
  · intro heq
    by_contra hne
    have hinv_ne : σ⁻¹ ≠ 1 := fun h ↦ hne (inv_eq_one.mp h)
    have hex : ∃ j : Fin k, σ⁻¹ j ≠ j := by
      by_contra hall
      push Not at hall
      exact hinv_ne (Equiv.ext hall)
    let bad : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ σ⁻¹ j ≠ j)
    have hbad_ne : bad.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin k := bad.min' hbad_ne
    have hj₀_mem : j₀ ∈ bad := Finset.min'_mem bad hbad_ne
    have hj₀_ne : σ⁻¹ j₀ ≠ j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_fix : ∀ r : Fin k, r < j₀ → σ⁻¹ r = r := by
      intro r hr
      by_contra hr_ne
      have hr_mem : r ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_ne⟩
      exact not_le_of_gt hr (Finset.min'_le bad r hr_mem)
    have hj₀_lt : j₀ < σ⁻¹ j₀ := by
      rcases lt_trichotomy j₀ (σ⁻¹ j₀) with hlt | heq' | hgt
      · exact hlt
      · exact absurd heq'.symm hj₀_ne
      · have hfix := hj₀_fix (σ⁻¹ j₀) hgt
        have hinj := σ⁻¹.injective hfix
        exact absurd hinj hj₀_ne
    let W := prefixCols D.V hk * (σ.permMatrix ℝ * Matrix.diagonal ε)
    have hsum_eq : nestedPcaVariance X W =
        ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2 := by
      linarith [hdend, heq, hnest]
    have hterm_le : ∀ i : Fin k,
        pcaVariance X (prefixCols W (Nat.succ_le_of_lt i.2)) ≤
          ∑ r : Fin (i.1 + 1), X.singularValue r ^ 2 := by
      intro i
      obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
      have hA : IsSignedPermMatrix (σ.permMatrix ℝ * Matrix.diagonal ε) :=
        (isSignedPermMatrix_iff _).mpr ⟨σ, ε, hε, rfl⟩
      have hWcols : W.IsOrthonormalCols :=
        (isOrthonormalCols_prefixCols_of_mem_orthogonalGroup hVmem hk).mul
          (Matrix.isOrthonormalCols_iff.mpr
            ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hA.mem_orthogonalGroup))
      exact pcaVariance_le_sum_sq_singularValues X
        (isOrthonormalCols_prefixCols hWcols (Nat.succ_le_of_lt i.2))
    have hj₀_strict :
        pcaVariance X (prefixCols W (Nat.succ_le_of_lt j₀.2)) <
          ∑ r : Fin (j₀.1 + 1), X.singularValue r ^ 2 := by
      have hpref_var :
          pcaVariance X (prefixCols W (Nat.succ_le_of_lt j₀.2)) =
            ∑ r : Fin (j₀.1 + 1),
              (Wᵀ * (Xᵀ * X) * W) (Fin.castLE (Nat.succ_le_of_lt j₀.2) r)
                (Fin.castLE (Nat.succ_le_of_lt j₀.2) r) := by
        rw [pcaVariance_def, Matrix.trace]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [prefixCols_def, Matrix.mul_apply]
      have hgram : Wᵀ * (Xᵀ * X) * W =
          Matrix.diagonal (fun j : Fin k ↦ X.singularValue (σ⁻¹ j) ^ 2) := by
        have h1 : Wᵀ * (Xᵀ * X) * W =
            (σ.permMatrix ℝ * Matrix.diagonal ε)ᵀ *
              ((X * prefixCols D.V hk)ᵀ * (X * prefixCols D.V hk)) *
              (σ.permMatrix ℝ * Matrix.diagonal ε) := by
          simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [h1, gram_mul_prefixCols_eq_diagonal hk hD]
        exact signedPerm_transpose_mul_diagonal_mul (fun i : Fin k ↦ X.singularValue i ^ 2) σ hε
      rw [hpref_var, hgram]
      simp only [Matrix.diagonal_apply, ↓reduceIte]
      refine Finset.sum_lt_sum ?_ ⟨⟨j₀.1, Nat.lt_succ_self j₀.1⟩, Finset.mem_univ _, ?_⟩
      · intro r _
        by_cases hr : r.1 < j₀.1
        · have hlt_r : Fin.castLE (Nat.succ_le_of_lt j₀.2) r < j₀ := hr
          rw [hj₀_fix _ hlt_r]
          exact le_rfl
        · have hr_eq : r.1 = j₀.1 := by omega
          have hcast_eq : Fin.castLE (Nat.succ_le_of_lt j₀.2) r = j₀ := Fin.ext hr_eq
          rw [hcast_eq, hr_eq]
          exact (pow_lt_pow_left₀ (hstrict j₀ (σ⁻¹ j₀) hj₀_lt)
            (Matrix.singularValue_nonneg X _) two_ne_zero).le
      · have hcast_eq :
            Fin.castLE (Nat.succ_le_of_lt j₀.2) ⟨j₀.1, Nat.lt_succ_self j₀.1⟩ = j₀ :=
          Fin.ext rfl
        rw [hcast_eq]
        exact pow_lt_pow_left₀ (hstrict j₀ (σ⁻¹ j₀) hj₀_lt)
          (Matrix.singularValue_nonneg X _) two_ne_zero
    have htot_lt :
        nestedPcaVariance X W <
          ∑ i : Fin k, ∑ r : Fin (i.1 + 1), X.singularValue r ^ 2 := by
      rw [nestedPcaVariance_def]
      exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j₀, Finset.mem_univ j₀, hj₀_strict⟩
    have hdouble_eq :
        (∑ i : Fin k, ∑ r : Fin (i.1 + 1), X.singularValue r ^ 2) =
          ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2 := by
      have hopt := dendriticLoss_opt_eq_sub_weighted_sum (k := k) X
      have hsub :
          (∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) =
            (k : ℝ) * ‖X‖ ^ 2 - ∑ i : Fin k, ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      linarith [hopt, hsub]
    linarith [hsum_eq, htot_lt, hdouble_eq]
  · rintro rfl
    rw [hdend]
    simp

/-- Universal lower bound for `odinLoss X W lam` whenever `0 ≤ lam`. -/
theorem odinLoss_ge_opt {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) ≤
      odinLoss X W lam := by
  rw [odinLoss_def]
  have hdend := dendriticLoss_ge_opt X W
  have horth : 0 ≤ lam * orthPenalty (X * W) := mul_nonneg hlam (orthPenalty_nonneg (X * W))
  linarith

/-- Exact attainment of the `odinLoss` lower bound at `W = V_{[k]} * Σ` for any sign-diagonal `Σ`
and any `lam : ℝ`. -/
theorem odinLoss_prefixCols_mul_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiagonal S) (lam : ℝ) :
    orthPenalty (X * (prefixCols D.V hk * S)) = 0 ∧
      odinLoss X (prefixCols D.V hk * S) lam =
        ∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2) := by
  obtain ⟨horth, _⟩ := mseOrthLoss_prefixCols_mul_signedPerm hk hD hS.isSignedPermMatrix
  refine ⟨horth, ?_⟩
  rw [odinLoss_def, horth, mul_zero, add_zero, dendriticLoss_prefixCols_mul_signDiagonal hk hD hS]

/-- Global minimum (`IsLeast`) of `odinLoss X · lam` for `k ≤ n` and `0 ≤ lam`. -/
theorem isLeast_odinLoss {N n k : ℕ} (hk : k ≤ n) (X : Matrix (Fin N) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLeast (Set.range (fun W : Matrix (Fin n) (Fin k) ℝ ↦ odinLoss X W lam))
      (∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  obtain ⟨_, hval⟩ := odinLoss_prefixCols_mul_signDiagonal hk hD isSignDiagonal_one lam
  refine ⟨⟨prefixCols D.V hk * 1, hval⟩, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact odinLoss_ge_opt X W hlam

/-- Repaired Theorem `\label{thm:odin_loss}` for general `0 ≤ lam`: under `k ≤ n`, `D.IsFullSVD X`,
strict ordering `s_1 > ⋯ > s_k > 0`, and boundary gap `s_k > s_{k+1}` (when `k < n`), `W` globally
minimizes `odinLoss X · lam` iff `W = V_{[k]} * Σ` for some sign-diagonal matrix `Σ`. -/
theorem odinLoss_eq_min_iff_exists_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1))
    {lam : ℝ} (hlam : 0 ≤ lam) {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, odinLoss X W lam ≤ odinLoss X W' lam) ↔
      ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiagonal S ∧ W = prefixCols D.V hk * S := by
  rw [← dendriticLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap]
  constructor
  · intro hmin
    obtain ⟨_, hV_odin⟩ := odinLoss_prefixCols_mul_signDiagonal hk hD isSignDiagonal_one lam
    have hW_le := hV_odin ▸ hmin (prefixCols D.V hk * 1)
    have horth_nonneg : 0 ≤ lam * orthPenalty (X * W) :=
      mul_nonneg hlam (orthPenalty_nonneg (X * W))
    have hdend_le :
        dendriticLoss X W ≤
          ∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2) := by
      rw [odinLoss_def] at hW_le
      linarith
    intro W'
    exact hdend_le.trans (dendriticLoss_ge_opt X W')
  · intro hmin_dend
    have hex := (dendriticLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap).mp hmin_dend
    rcases hex with ⟨S, hS, rfl⟩
    obtain ⟨_, hval⟩ := odinLoss_prefixCols_mul_signDiagonal hk hD hS lam
    intro W'
    exact hval.symm ▸ odinLoss_ge_opt X W' hlam

/-- Repaired Theorem `\label{thm:odin_loss}` (`ODIN_JMLR.tex:257–263, 822–826`) specialized to
unit orthogonality weight `lam = 1`
(`\mathcal{L}_{\mathrm{Dend}} + \mathcal{L}_{\mathrm{orth}}`). -/
theorem odinLoss_one_eq_min_iff_exists_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, odinLoss X W 1 ≤ odinLoss X W' 1) ↔
      ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiagonal S ∧ W = prefixCols D.V hk * S :=
  odinLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap zero_le_one

/-- Distinct-positive-spectrum corollary of Theorem `\label{thm:odin_loss}` (`0 ≤ lam`). -/
theorem odinLoss_eq_min_iff_of_distinct_pos_singularValues {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hdist : ∀ i j : Fin n, i < j → 0 < X.singularValue i → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    {lam : ℝ} (hlam : 0 ≤ lam) {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, odinLoss X W lam ≤ odinLoss X W' lam) ↔
      ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiagonal S ∧ W = prefixCols D.V hk * S := by
  have hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i := by
    intro i j hij
    exact hdist (Fin.castLE hk i) (Fin.castLE hk j) hij (hpos i)
  have hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1) := by
    intro hkn hk1
    exact hdist ⟨k - 1, by omega⟩ ⟨k, hkn⟩ (by simp; omega) (hpos ⟨k - 1, by omega⟩)
  exact odinLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap hlam

end CombinedOdinLoss

/-! ### 2. Latent Mode Alignment and Cross-Correlation Error (Section 4.1) -/

section LatentModeAlignment

/-- Exact formula for `linearLatentModes X W = Zᵀ * X` at any ODIN / ordered-PCA minimizer
`W = V_{[k]} * diagonal ε` (`ODIN_JMLR.tex:285–288`): each `i`-th row of `R` is `ε_i s_i^2 v_iᵀ`. -/
theorem linearLatentModes_prefixCols_mul_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (ε : Fin k → ℝ) :
    linearLatentModes X (prefixCols D.V hk * Matrix.diagonal ε) =
      Matrix.diagonal (fun i : Fin k ↦ ε i * X.singularValue i ^ 2) * (prefixCols D.V hk)ᵀ := by
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hVV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem
  have hprefT_V : (prefixCols D.V hk)ᵀ * D.V = (truncEye n k)ᵀ := by
    rw [prefixCols_eq_mul_truncEye D.V hk, Matrix.transpose_mul, Matrix.mul_assoc, hVV,
      Matrix.mul_one]
  have htrunc_diag :
      (truncEye n k)ᵀ * Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) =
        Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) * (truncEye n k)ᵀ := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, truncEye_apply]
    split_ifs with hij
    · simp [hij]
    · simp
  rw [linearLatentModes_eq, fullSVD_transpose_mul_self_eq hD, Matrix.transpose_mul,
    Matrix.diagonal_transpose]
  calc
    Matrix.diagonal ε * (prefixCols D.V hk)ᵀ *
        (D.V * Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * D.Vᵀ)
        = Matrix.diagonal ε * ((prefixCols D.V hk)ᵀ * D.V) *
            Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ε * ((truncEye n k)ᵀ *
          Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2)) * D.Vᵀ := by
          rw [hprefT_V]
          simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal ε * Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2)) *
          ((truncEye n k)ᵀ * D.Vᵀ) := by
          rw [htrunc_diag]
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i : Fin k ↦ ε i * X.singularValue i ^ 2) *
          (prefixCols D.V hk)ᵀ := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.transpose_mul,
            ← prefixCols_eq_mul_truncEye D.V hk]

/-- Cross-correlation between `linearLatentModes X (V_{[k]} * diagonal ε)` and the principal-axis
matrix `V_{[k]}` is strictly diagonal with entries `ε_i s_i^2` (`ODIN_JMLR.tex:305–307`). -/
theorem linearLatentModes_crossCorrelation_eq_diagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (ε : Fin k → ℝ) :
    linearLatentModes X (prefixCols D.V hk * Matrix.diagonal ε) * prefixCols D.V hk =
      Matrix.diagonal (fun i : Fin k ↦ ε i * X.singularValue i ^ 2) := by
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hVcols : (prefixCols D.V hk).IsOrthonormalCols :=
    isOrthonormalCols_prefixCols_of_mem_orthogonalGroup hVmem hk
  rw [linearLatentModes_prefixCols_mul_signDiagonal hk hD ε, Matrix.mul_assoc,
    Matrix.isOrthonormalCols_iff.mp hVcols, Matrix.mul_one]

/-- Variance-normalized latent-mode cross-correlation matrix `M` satisfies `M = diagonal ε`, and
for positive sign orientation `ε = 1` achieves zero Frobenius alignment error `‖M - 1‖ = 0`
(`ODIN_JMLR.tex:309–313`, `\label{eq:correlation_error}`). -/
theorem normalizedLatentModes_crossCorrelation_error_zero {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i) :
    let scale := Matrix.diagonal (fun i : Fin k ↦ (X.singularValue i ^ 2)⁻¹)
    let M := scale * linearLatentModes X (prefixCols D.V hk) * prefixCols D.V hk
    M = 1 ∧ ‖M - 1‖ = 0 := by
  intro scale M
  have hM : M = 1 := by
    dsimp only [M, scale]
    have hcorr :
        linearLatentModes X (prefixCols D.V hk) * prefixCols D.V hk =
          Matrix.diagonal (fun i : Fin k ↦ 1 * X.singularValue i ^ 2) := by
      have h := linearLatentModes_crossCorrelation_eq_diagonal hk hD (fun _ ↦ (1 : ℝ))
      rwa [Matrix.diagonal_one, Matrix.mul_one] at h
    rw [Matrix.mul_assoc, hcorr, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : X.singularValue i ^ 2 ≠ 0 := (sq_pos_of_pos (hpos i)).ne'
      simp [hne]
    · simp [hij]
  exact ⟨hM, by rw [hM, sub_self, norm_zero]⟩

end LatentModeAlignment

/-! ### 3. Table 1 (`\label{tab:solutions}`) Solution-Set Hierarchy and Strict Separation -/

section SolutionHierarchy

private lemma sum_fin_zero_one {k : ℕ} (hk2 : 2 ≤ k) (f : Fin k → ℝ)
    (hz : ∀ x : Fin k, x.1 ≠ 0 → x.1 ≠ 1 → f x = 0) :
    ∑ x : Fin k, f x = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩]
  · intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  · rintro x _ ⟨hx0, hx1⟩
    exact hz x (fun h ↦ hx0 (Fin.ext h)) (fun h ↦ hx1 (Fin.ext h))
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Nested solution-set hierarchy across all four linear objectives in Table 1
(`\label{tab:solutions}`, `ODIN_JMLR.tex:714–726`):
`argmin(odinLoss 1) = argmin(dendriticLoss) ⊆ argmin(mseOrthLoss) ⊆ argmin(mseLoss)`. -/
theorem odin_solution_hierarchy {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1)) :
    {W : Matrix (Fin n) (Fin k) ℝ | ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        odinLoss X W 1 ≤ odinLoss X W' 1} =
      {W : Matrix (Fin n) (Fin k) ℝ | ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        dendriticLoss X W ≤ dendriticLoss X W'} ∧
    {W : Matrix (Fin n) (Fin k) ℝ | ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        dendriticLoss X W ≤ dendriticLoss X W'} ⊆
      {W : Matrix (Fin n) (Fin k) ℝ | ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        mseOrthLoss X W ≤ mseOrthLoss X W'} ∧
    {W : Matrix (Fin n) (Fin k) ℝ | ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        mseOrthLoss X W ≤ mseOrthLoss X W'} ⊆
      {W : Matrix (Fin n) (Fin k) ℝ | ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        mseLoss X W ≤ mseLoss X W'} := by
  refine ⟨?_, ?_, ?_⟩
  · ext W
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      odinLoss_one_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap,
      dendriticLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap]
  · intro W hW
    rw [Set.mem_ofPred_eq, dendriticLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap]
      at hW
    rw [Set.mem_ofPred_eq, mseOrthLoss_eq_min_iff_exists_signedPerm hk hD hstrict hpos hgap]
    rcases hW with ⟨S, hS, rfl⟩
    exact ⟨S, hS.isSignedPermMatrix, rfl⟩
  · intro W hW
    exact (mseOrthLoss_minimizer_iff_mseLoss_minimizer_and_orthPenalty_eq_zero X W).mp hW |>.1

/-- Strict separation `argmin(dendriticLoss) ⊂ argmin(mseOrthLoss)` whenever `2 ≤ k`: permuting
the first two principal components minimizes `mseOrthLoss` (`V_{[k]} P`) while failing to minimize
`dendriticLoss` (and `odinLoss · 1`). -/
theorem strict_separation_mseOrth_not_dendritic {N n k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1)) :
    ∃ W : Matrix (Fin n) (Fin k) ℝ,
      (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ∧
        ¬ (∀ W' : Matrix (Fin n) (Fin k) ℝ, dendriticLoss X W ≤ dendriticLoss X W') := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap i₀ i₁
  let P : Matrix (Fin k) (Fin k) ℝ := σ.permMatrix ℝ
  let W : Matrix (Fin n) (Fin k) ℝ := prefixCols D.V hk * P
  have hP_signed : IsSignedPermMatrix P :=
    isSignedPermMatrix_of_isPermutationMatrix ((Matrix.isPermutationMatrix_def P).mpr ⟨σ, rfl⟩)
  refine ⟨W, ?_, ?_⟩
  · rw [mseOrthLoss_eq_min_iff_exists_signedPerm hk hD hstrict hpos hgap]
    exact ⟨P, hP_signed, rfl⟩
  · rw [dendriticLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap]
    rintro ⟨S, hS, hW_eq⟩
    obtain ⟨ε, _, rfl⟩ := (isSignDiagonal_iff S).mp hS
    obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
    have hVcols : (prefixCols D.V hk).IsOrthonormalCols :=
      isOrthonormalCols_prefixCols_of_mem_orthogonalGroup hVmem hk
    have hP_eq : P = Matrix.diagonal ε := by
      calc
        P = 1 * P := (Matrix.one_mul P).symm
        _ = (prefixCols D.V hk)ᵀ * (prefixCols D.V hk * P) := by
              rw [← Matrix.isOrthonormalCols_iff.mp hVcols, Matrix.mul_assoc]
        _ = (prefixCols D.V hk)ᵀ * (prefixCols D.V hk * Matrix.diagonal ε) := by rw [← hW_eq]
        _ = 1 * Matrix.diagonal ε := by
              rw [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVcols]
        _ = Matrix.diagonal ε := Matrix.one_mul _
    have h01 := congrFun (congrFun hP_eq i₀) i₁
    have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    have hP01 : P i₀ i₁ = 1 := by
      simp [P, σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [hP01, Matrix.diagonal_apply_ne _ hne01] at h01
    norm_num at h01

/-- Strict separation `argmin(mseOrthLoss) ⊂ argmin(mseLoss)` whenever `2 ≤ k`: rotating the first
two principal components by a `(3/5, -4/5; 4/5, 3/5)` orthogonal rotation minimizes `mseLoss`
(`V_{[k]} Q`) while failing to minimize `mseOrthLoss` because `Q` is not a signed permutation. -/
theorem strict_separation_mse_not_mseOrth {N n k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1)) :
    ∃ W : Matrix (Fin n) (Fin k) ℝ,
      (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') ∧
        ¬ (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') := by
  let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then (3 / 5 : ℝ)
    else if i.1 = 0 ∧ j.1 = 1 then (-4 / 5 : ℝ)
    else if i.1 = 1 ∧ j.1 = 0 then (4 / 5 : ℝ)
    else if i.1 = 1 ∧ j.1 = 1 then (3 / 5 : ℝ)
    else if i = j then 1 else 0
  have hQ_high_col : ∀ x b : Fin k, b.1 ≠ 0 → b.1 ≠ 1 → Q x b = if x = b then 1 else 0 := by
    intro x b hb0 hb1
    by_cases hx0 : x.1 = 0
    · have hxb : x ≠ b := fun h ↦ hb0 (h ▸ hx0)
      simp [Q, hx0, hb0, hb1, hxb]
    · by_cases hx1 : x.1 = 1
      · have hxb : x ≠ b := fun h ↦ hb1 (h ▸ hx1)
        simp [Q, hx1, hb0, hb1, hxb]
      · simp [Q, hx0, hx1]
  have hQ_low_zero : ∀ x a : Fin k, (a.1 = 0 ∨ a.1 = 1) → x.1 ≠ 0 → x.1 ≠ 1 → Q x a = 0 := by
    intro x a ha hx0 hx1
    have hxa : x ≠ a := by
      rcases ha with ha0 | ha1
      · exact fun h ↦ hx0 (h ▸ ha0)
      · exact fun h ↦ hx1 (h ▸ ha1)
    simp [Q, hx0, hx1, hxa]
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha0 : a.1 = 0
    · by_cases hb0 : b.1 = 0
      · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
        subst hab
        rw [sum_fin_zero_one hk2]
        · simp [Q, ha0]; norm_num
        · intro x hx0 hx1; simp [hQ_low_zero x a (Or.inl ha0) hx0 hx1]
      · by_cases hb1 : b.1 = 1
        · have hab : a ≠ b := fun h ↦ by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), sum_fin_zero_one hk2]
          · simp [Q, ha0, hb1]; norm_num
          · intro x hx0 hx1; simp [hQ_low_zero x a (Or.inl ha0) hx0 hx1]
        · have hab : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [Matrix.transpose_apply, hQ_high_col x b hb0 hb1]
          split_ifs with hxb
          · subst hxb; simp [hQ_low_zero x a (Or.inl ha0) hb0 hb1]
          · simp
    · by_cases ha1 : a.1 = 1
      · by_cases hb0 : b.1 = 0
        · have hab : a ≠ b := fun h ↦ by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), sum_fin_zero_one hk2]
          · simp [Q, ha1, hb0]; norm_num
          · intro x hx0 hx1; simp [hQ_low_zero x a (Or.inr ha1) hx0 hx1]
        · by_cases hb1 : b.1 = 1
          · have hab : a = b := Fin.ext (ha1.trans hb1.symm)
            subst hab
            rw [sum_fin_zero_one hk2]
            · simp [Q, ha1]; norm_num
            · intro x hx0 hx1; simp [hQ_low_zero x a (Or.inr ha1) hx0 hx1]
          · have hab : a ≠ b := fun h ↦ hb1 (h ▸ ha1)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [Matrix.transpose_apply, hQ_high_col x b hb0 hb1]
            split_ifs with hxb
            · subst hxb; simp [hQ_low_zero x a (Or.inr ha1) hb0 hb1]
            · simp
      · rw [Finset.sum_eq_single a]
        · rw [Matrix.transpose_apply, hQ_high_col a a ha0 ha1]
          simp only [↓reduceIte, one_mul]
          by_cases hb0 : b.1 = 0
          · have hab : a ≠ b := fun h ↦ ha0 (h ▸ hb0)
            simp [hab, hQ_low_zero a b (Or.inl hb0) ha0 ha1]
          · by_cases hb1 : b.1 = 1
            · have hab : a ≠ b := fun h ↦ ha1 (h ▸ hb1)
              simp [hab, hQ_low_zero a b (Or.inr hb1) ha0 ha1]
            · rw [hQ_high_col a b hb0 hb1]
        · intro x _ hxa
          rw [Matrix.transpose_apply, hQ_high_col x a ha0 ha1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxa), zero_mul]
        · intro h
          exact absurd (Finset.mem_univ a) h
  let W : Matrix (Fin n) (Fin k) ℝ := prefixCols D.V hk * Q
  refine ⟨W, ?_, ?_⟩
  · have hmin := mseLoss_prefixCols_mul_orthogonal hk hD hQ_orth
    intro W'
    exact hmin.symm ▸ mseLoss_ge_tail_sum_sq_singularValues X W'
  · rw [mseOrthLoss_eq_min_iff_exists_signedPerm hk hD hstrict hpos hgap]
    rintro ⟨A, hA, hW_eq⟩
    obtain ⟨σ, ε, hε, rfl⟩ := (isSignedPermMatrix_iff A).mp hA
    obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
    have hVcols : (prefixCols D.V hk).IsOrthonormalCols :=
      isOrthonormalCols_prefixCols_of_mem_orthogonalGroup hVmem hk
    have hQ_eq : Q = σ.permMatrix ℝ * Matrix.diagonal ε := by
      calc
        Q = 1 * Q := (Matrix.one_mul Q).symm
        _ = (prefixCols D.V hk)ᵀ * (prefixCols D.V hk * Q) := by
              rw [← Matrix.isOrthonormalCols_iff.mp hVcols, Matrix.mul_assoc]
        _ = (prefixCols D.V hk)ᵀ * (prefixCols D.V hk * (σ.permMatrix ℝ * Matrix.diagonal ε)) := by
              rw [← hW_eq]
        _ = 1 * (σ.permMatrix ℝ * Matrix.diagonal ε) := by
              rw [← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVcols]
        _ = σ.permMatrix ℝ * Matrix.diagonal ε := Matrix.one_mul _
    let z : Fin k := ⟨0, by omega⟩
    have h00 := congrFun (congrFun hQ_eq z) z
    have hQ00 : Q z z = 3 / 5 := by simp [Q, z]
    have hA00 : (σ.permMatrix ℝ * Matrix.diagonal ε) z z = if σ z = z then ε z else 0 := by
      simp [Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply]
    rw [hQ00, hA00] at h00
    split_ifs at h00
    · rcases hε z with h1 | hm1 <;> linarith
    · norm_num at h00

end SolutionHierarchy

end Papers.arxiv_2607_05653
