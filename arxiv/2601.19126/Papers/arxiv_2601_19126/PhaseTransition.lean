module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.VariationalBounds

/-!
# Phase Transitions of Extremal Privacy Energies (Theorems 4 and 5)

Formalization of Section 3.3 (`\label{thm:max-product}` and `\label{thm:min-product}`),
Appendix D, and Appendix E of `arXiv:2601.19126v2` (`main.tex:447-541`):

1. **Theorem 4 (`theorem_max_product`, `jMax_strictAntiOn`)**:
   closed-form evaluation of $J_{\max}(\mathcal{K}_\phi, s)$ in the low-entanglement regime
   $s \le \log d_{\max}$ ($J_{\max} = \mu_1 = \sigma_{\max}(\mathcal{K}_\phi)$), the
   high-entanglement Gibbs regime $\log d_{\max} < s < \log N$ ($J_{\max} = E(\gamma) < \mu_1$),
   strict monotonicity on $(\log d_{\max}, \log N]$ (Theorem 4(iii), `jMax_strictAntiOn`),
   and the maximally entangled regime $s = \log N$ ($J_{\max} = \frac{1}{N}\sum_j \mu_j$).
2. **Theorem 5 (`theorem_min_product`, `jMinRelaxed_strictMonoOn`)**:
   phase transition of the relaxed minimal energy $\widetilde{J}_{\min}(\mathcal{K}_\phi, s) \le
   J_{\min}(\mathcal{K}_\phi, s)$ in the low-entanglement regime ($s \le \log d_{\min}$,
   Theorem 5(i)) and high-entanglement Gibbs regime ($\log d_{\min} < s < \log N$, Theorem 5(ii)),
   strict monotonicity of `jMinRelaxed` ($\widetilde{J}_{\min}(\mathcal{K}_\phi, s_1) <
   \widetilde{J}_{\min}(\mathcal{K}_\phi, s_2)$ for $\log d_{\min} < s_1 < s_2 \le \log N$,
   Theorem 5(iii), `main.tex:524-529`), and the exact maximally entangled evaluation
   $J_{\min}(\mathcal{K}_\phi, \log N) = \frac{1}{N}\sum_j \alpha_j \beta_{N-j+1}$ (`main.tex:540`).

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`, `main.tex:447-541`):
- Theorem 4 & Appendix D: `theorem_max_product`, `jMax_strictAntiOn`.
- Theorem 5 & Appendix E: `jMinRelaxed_strictMonoOn`,
  `jMinRelaxed_inducedObsAB_strictMonoOn`, `theorem_min_product`,
  `theorem_min_product_relaxed_log_card`, `dMinOrth`.

## Formalization Notes

In `arXiv:2601.19126v2`, Theorem 5(iii) (`main.tex:524-529`) asserts strict monotonicity of the
relaxed lower bound `jMinRelaxed`, while `main.tex:533-541` notes the strict relaxation gap at
$s = \log N$ between $\widetilde{J}_{\min}(\mathcal{K}_\phi, \log N) = \frac{1}{N}\sum_j \alpha_j
\beta_N$ (`theorem_min_product_relaxed_log_card`) and $J_{\min}(\mathcal{K}_\phi, \log N) =
\frac{1}{N}\sum_j \alpha_j \beta_{N-j+1}$ (witnessed by `thm5_iii_counterexample` in
`BlockDepolarizingBounds.lean`). See also `Papers/arxiv_2601_19126/README.md` (`## Formalization
Notes`).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2601_19126

/-! ### Phase Transitions of Extremal Privacy Energies (Theorems 4, 5, and 1) -/

section MainTheorems

/-- Reversed-order unitary spectral diagonalization: every Hermitian matrix `K` is unitarily
conjugate to `diag(sortedEigvals K (Fin.rev j))`. -/
lemma exists_unitary_diagonalize_rev {M : ℕ}
    {K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ} (hK : K.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ,
      U.1 * K * U.1ᴴ =
        Matrix.diagonal fun j : Fin (M + 1) ↦ (sortedEigvals K hK (Fin.rev j) : ℂ) := by
  obtain ⟨U0, hU0⟩ := exists_unitary_diagonalize_sortedEigvals hK
  let P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    Matrix.of fun j k ↦ if k = Fin.rev j then 1 else 0
  have hP : P ∈ Matrix.unitaryGroup (Fin (M + 1)) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.rev j)]
    · by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    · intro r _ hr; simp [hr]
    · intro hu; exact absurd (Finset.mem_univ _) hu
  refine ⟨⟨P * U0.1, Submonoid.mul_mem _ hP U0.2⟩, ?_⟩
  have hconj : (P * U0.1) * K * (P * U0.1)ᴴ = P * (U0.1 * K * U0.1ᴴ) * Pᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj, hU0]
  ext j k
  rw [Matrix.mul_apply]
  simp only [P, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Fin.rev k)]
  · rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (Fin.rev k)]
    · by_cases hjk : j = k
      · subst hjk; simp
      · have hrev : Fin.rev k ≠ Fin.rev j := fun h ↦ hjk (Fin.rev_injective h).symm
        simp [hjk, hrev]
    · intro r _ hr; simp [hr]
    · intro hu; exact absurd (Finset.mem_univ _) hu
  · intro r _ hr
    simp [hr]
  · intro hu; exact absurd (Finset.mem_univ _) hu

/-- Joint orthogonal-marginal degeneracy `d_min^orth = #{j : α_j β_j = α_M β_M}` of the minimal
eigenvalue `σ_min(K_a ⊗ K_b) = α_M β_M` across orthogonal local eigenstates. -/
@[expose] def dMinOrth {M : ℕ} (α β : Fin (M + 1) → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin (M + 1) ↦ α j * β j = α (Fin.last M) * β (Fin.last M)).card

theorem dMinOrth_def {M : ℕ} (α β : Fin (M + 1) → ℝ) :
    dMinOrth α β =
      (Finset.univ.filter fun j : Fin (M + 1) ↦
        α j * β j = α (Fin.last M) * β (Fin.last M)).card := rfl

theorem one_le_dMinOrth {M : ℕ} (α β : Fin (M + 1) → ℝ) : 1 ≤ dMinOrth α β :=
  Finset.card_pos.mpr ⟨Fin.last M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma unif_sum_fin (M : ℕ) :
    ∑ _ : Fin (M + 1), (1 : ℝ) / (M + 1 : ℝ) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  push_cast
  exact mul_inv_cancel₀ (by positivity : (M + 1 : ℝ) ≠ 0)

private lemma unif_ent_ge_log (M : ℕ) :
    Real.log (M + 1 : ℝ) ≤
      shannonEntropyVec fun _ : Fin (M + 1) ↦ (1 : ℝ) / (M + 1 : ℝ) := by
  have hcast : ((M + 1 : ℕ) : ℝ) = (M + 1 : ℝ) := by push_cast; rfl
  simpa only [hcast, one_div] using (shannonEntropyVec_uniform (Nat.succ_pos M)).ge

/-- Any probability distribution `lam : Fin (M + 1) → ℝ` satisfying
`Real.log (M + 1) ≤ shannonEntropyVec lam` is uniform (`lam j = 1 / (M + 1 : ℝ)`). -/
lemma eq_unif_of_log_le_shannonEntropyVec {M : ℕ} {lam : Fin (M + 1) → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1)
    (hent : Real.log (M + 1) ≤ shannonEntropyVec lam) :
    ∀ j : Fin (M + 1), lam j = 1 / (M + 1 : ℝ) := by
  by_contra hne
  push Not at hne
  have hkl_pos := klDiv_pos_of_ne hlam0 hlam1
    (fun _ ↦ by positivity : ∀ _ : Fin (M + 1), (0 : ℝ) < 1 / (M + 1 : ℝ))
    (unif_sum_fin M) (Function.ne_iff.mpr hne)
  have hrew :
      ∑ j : Fin (M + 1), (if lam j = 0 then 0 else
        lam j * Real.log (lam j / (1 / (M + 1 : ℝ)))) =
        Real.log (M + 1 : ℝ) - shannonEntropyVec lam := by
    have ht (j : Fin (M + 1)) :
        (if lam j = 0 then 0 else lam j * Real.log (lam j / (1 / (M + 1 : ℝ)))) =
          -Real.negMulLog (lam j) + lam j * Real.log (M + 1 : ℝ) := by
      rcases eq_or_lt_of_le (hlam0 j) with h0 | hpos
      · simp [← h0]
      · simp only [hpos.ne', ↓reduceIte, one_div, div_inv_eq_mul,
          Real.log_mul hpos.ne' (by positivity : (M + 1 : ℝ) ≠ 0),
          Real.negMulLog_def]
        ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hlam1,
      one_mul, shannonEntropyVec_def]
    ring
  linarith

/-- **Theorem 4 (`\label{thm:max-product}`, Phase-transition of Maximal Privacy Energy)**:
for local quantum channels `ℰ_A, ℰ_B` on `Fin (M + 1)` and unit probe states `φ_A, φ_B`
(`main.tex:447-491`; see `jMax_strictAntiOn` for Theorem 4(iii)):
- **(i) Low-entanglement regime (`s ≤ log d_max`, `main.tex:450-460`)**:
  `J_max(K_φ, s) = μ_0 = σ_max(K_φ)`, attained at uniform Schmidt weights on the `d_max`
  maximal eigenstates.
- **(ii) High-entanglement regime (`log d_max < s < log (M + 1)`, `main.tex:462-476`)**:
  there is a unique `γ > 0` with `H(λ(γ)) = s`, and
  `J_max(K_φ, s) = E(γ) < μ_0`.
- **Maximally entangled regime (`s = log (M + 1)`, `main.tex:491`)**:
  `J_max(K_φ, log (M + 1)) = (1 / (M + 1)) ∑ j, μ_j`. -/
theorem theorem_max_product {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    let μ : Fin (M + 1) → ℝ := muVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)
    (∀ s : ℝ, s ≤ Real.log (dMax μ) →
      jMax (inducedObsAB ℰA ℰB φA φB) s = μ 0) ∧
    (∀ s : ℝ, Real.log (dMax μ) < s → s < Real.log (M + 1) →
      ∃! γ : ℝ, 0 < γ ∧ gibbsEntropy μ γ = s ∧
        jMax (inducedObsAB ℰA ℰB φA φB) s = gibbsEnergy μ γ ∧
        jMax (inducedObsAB ℰA ℰB φA φB) s < μ 0) ∧
    (jMax (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) =
      (∑ j : Fin (M + 1), μ j) / (M + 1 : ℝ)) := by
  intro μ
  have hKA := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hKB := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    simp only [μ, muVec_def]
    exact mul_le_mul (sortedEigvals_antitone hKA.1 hij) (sortedEigvals_antitone hKB.1 hij)
      (sortedEigvals_nonneg_of_posSemidef hKB j) (sortedEigvals_nonneg_of_posSemidef hKA i)
  have hcard_dmax : dMax μ ≤ M + 1 := (Finset.card_filter_le _ _).trans (by simp)
  have hlog_cast : Real.log ((M + 1 : ℕ) : ℝ) = Real.log (M + 1 : ℝ) := by push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hs_hi : s ≤ Real.log (M + 1 : ℝ) :=
      hs.trans (Real.log_le_log (Nat.cast_pos.mpr (one_le_dMax μ)) (by exact_mod_cast hcard_dmax))
    have hle : jMax (inducedObsAB ℰA ℰB φA φB) s ≤ μ 0 := by
      rw [jMax_def]
      refine csSup_le ((nonempty_entangledPureSet_fin (Nat.succ_pos M)
        (hlog_cast ▸ hs_hi)).image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨lam, hlam0, _, hlam1, _, hle_sum⟩ :=
        privacyEnergy_inducedObsAB_le_sum_mu ℰA ℰB φA φB hψ
      refine hle_sum.trans ?_
      calc ∑ j : Fin (M + 1), μ j * lam j
          ≤ ∑ j : Fin (M + 1), μ 0 * lam j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hμ_anti (Fin.zero_le j)) (hlam0 j)
        _ = μ 0 := by rw [← Finset.mul_sum, hlam1, mul_one]
    let lamStar : Fin (M + 1) → ℝ := fun j ↦
      if μ j = μ 0 then (1 : ℝ) / (dMax μ : ℝ) else 0
    have hd_pos : (0 : ℝ) < (dMax μ : ℝ) := Nat.cast_pos.mpr (one_le_dMax μ)
    have hlamStar0 : ∀ j, 0 ≤ lamStar j := fun j ↦ by
      dsimp only [lamStar]; split_ifs <;> positivity
    have hlamStar1 : ∑ j : Fin (M + 1), lamStar j = 1 := by
      simp only [lamStar, ← Finset.sum_filter, dMax_def, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd_pos.ne'
    have hlamStar_ent : shannonEntropyVec lamStar = Real.log (dMax μ : ℝ) := by
      simp only [shannonEntropyVec_def, lamStar]
      have hterm (j : Fin (M + 1)) :
          Real.negMulLog (if μ j = μ 0 then (1 : ℝ) / (dMax μ : ℝ) else 0) =
            if μ j = μ 0 then Real.log (dMax μ : ℝ) / (dMax μ : ℝ) else 0 := by
        by_cases hj : μ j = μ 0
        · simp only [hj, ite_true, Real.negMulLog_def, one_div, Real.log_inv]; ring
        · simp [hj]
      simp_rw [hterm, ← Finset.sum_filter, dMax_def, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd_pos.ne'
    obtain ⟨ψStar, hψStar_mem, hψStar_eq⟩ :=
      exists_entangledPureSet_privacyEnergy_eq_sum_mu ℰA ℰB φA φB
        hlamStar0 hlamStar1 (hlamStar_ent ▸ hs)
    have hsum_eq : ∑ j : Fin (M + 1), μ j * lamStar j = μ 0 := by
      have hterm (j : Fin (M + 1)) :
          μ j * lamStar j = if μ j = μ 0 then μ 0 / (dMax μ : ℝ) else 0 := by
        dsimp only [lamStar]
        split_ifs with hj
        · simp only [hj, mul_one_div]
        · simp only [mul_zero]
      simp_rw [hterm, ← Finset.sum_filter, dMax_def, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd_pos.ne'
    have hge : μ 0 ≤ jMax (inducedObsAB ℰA ℰB φA φB) s := by
      rw [← hsum_eq, ← hψStar_eq, jMax_def]
      exact le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s) ⟨ψStar, hψStar_mem, rfl⟩
    exact le_antisymm hle hge
  · intro s hs_lo hs_hi
    obtain ⟨γ, ⟨hγ_pos, hγ_ent⟩, hγ_uniq⟩ := exists_unique_gibbs_param hμ_anti hs_lo hs_hi
    have hle : jMax (inducedObsAB ℰA ℰB φA φB) s ≤ gibbsEnergy μ γ := by
      rw [jMax_def]
      refine csSup_le ((nonempty_entangledPureSet_fin (Nat.succ_pos M)
        (hlog_cast ▸ hs_hi.le)).image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨lam, hlam0, _, hlam1, hent, hle_sum⟩ :=
        privacyEnergy_inducedObsAB_le_sum_mu ℰA ℰB φA φB hψ
      exact hle_sum.trans (gibbsEnergy_ge_of_entropy_le μ hγ_pos hlam0 hlam1 (hγ_ent ▸ hent))
    obtain ⟨ψStar, hψStar_mem, hψStar_eq⟩ :=
      exists_entangledPureSet_privacyEnergy_eq_sum_mu ℰA ℰB φA φB
        (gibbsWeight_nonneg μ γ) (sum_gibbsWeight μ γ) hγ_ent.symm.le
    have hge : gibbsEnergy μ γ ≤ jMax (inducedObsAB ℰA ℰB φA φB) s := by
      rw [gibbsEnergy_def, ← hψStar_eq, jMax_def]
      exact le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s) ⟨ψStar, hψStar_mem, rfl⟩
    have hj_eq : jMax (inducedObsAB ℰA ℰB φA φB) s = gibbsEnergy μ γ := le_antisymm hle hge
    have hd_lt : dMax μ < M + 1 := by
      by_contra hge_d
      push Not at hge_d
      have hlog_le : Real.log (M + 1 : ℝ) ≤ Real.log (dMax μ : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hge_d)
      linarith
    have hμ_last_lt : μ (Fin.last M) < μ 0 := by
      by_contra hge0
      push Not at hge0
      have hd_eq : dMax μ = M + 1 := by
        rw [dMax_def, Finset.filter_true_of_mem (fun j _ ↦
          le_antisymm (hμ_anti (Fin.zero_le j)) (hge0.trans (hμ_anti (Fin.le_last j)))),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hj_lt : gibbsEnergy μ γ < μ 0 := by
      have hsum_eq : μ 0 = ∑ j : Fin (M + 1), μ 0 * gibbsWeight μ γ j := by
        rw [← Finset.mul_sum, sum_gibbsWeight, mul_one]
      rw [gibbsEnergy_def, hsum_eq]
      exact Finset.sum_lt_sum
        (fun j _ ↦ mul_le_mul_of_nonneg_right (hμ_anti (Fin.zero_le j))
          (gibbsWeight_nonneg μ γ j))
        ⟨Fin.last M, Finset.mem_univ _,
          mul_lt_mul_of_pos_right hμ_last_lt (gibbsWeight_pos μ γ (Fin.last M))⟩
    refine ⟨γ, ⟨hγ_pos, hγ_ent, hj_eq, hj_eq ▸ hj_lt⟩, ?_⟩
    rintro γ' ⟨hγ'pos, hγ'ent, _, _⟩
    exact hγ_uniq γ' ⟨hγ'pos, hγ'ent⟩
  · have hle : jMax (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) ≤
        (∑ j : Fin (M + 1), μ j) / (M + 1 : ℝ) := by
      rw [jMax_def]
      refine csSup_le ((nonempty_entangledPureSet_fin (Nat.succ_pos M)
        (hlog_cast ▸ le_rfl)).image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨lam, hlam0, _, hlam1, hent, hle_sum⟩ :=
        privacyEnergy_inducedObsAB_le_sum_mu ℰA ℰB φA φB hψ
      have hunif := eq_unif_of_log_le_shannonEntropyVec hlam0 hlam1 hent
      refine hle_sum.trans_eq ?_
      simp_rw [hunif, ← Finset.sum_mul, mul_one_div]
      rfl
    obtain ⟨ψStar, hψStar_mem, hψStar_eq⟩ :=
      exists_entangledPureSet_privacyEnergy_eq_sum_mu ℰA ℰB φA φB
        (fun _ ↦ by positivity) (unif_sum_fin M) (unif_ent_ge_log M)
    have hge : (∑ j : Fin (M + 1), μ j) / (M + 1 : ℝ) ≤
        jMax (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) := by
      have hsum : ∑ j : Fin (M + 1), μ j * ((1 : ℝ) / (M + 1 : ℝ)) =
          (∑ j : Fin (M + 1), μ j) / (M + 1 : ℝ) := by
        rw [← Finset.sum_mul, mul_one_div]
      rw [← hsum, ← hψStar_eq, jMax_def]
      exact le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB _) ⟨ψStar, hψStar_mem, rfl⟩
    exact le_antisymm hle hge

private lemma jMinRelaxed_bddBelow {M : ℕ} (μt : Fin (M + 1) → ℝ) (s : ℝ) :
    BddBelow { x : ℝ | ∃ lam : Fin (M + 1) → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
      s ≤ shannonEntropyVec lam ∧ x = ∑ j, μt j * lam j } := by
  refine ⟨∑ j : Fin (M + 1), (-|μt j|), ?_⟩
  rintro _ ⟨l, hl0, hl1, _, rfl⟩
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlj : l j ≤ 1 := by
    have h := Finset.single_le_sum (fun i _ ↦ hl0 i) (Finset.mem_univ j)
    linarith
  have habs : -|μt j| ≤ μt j := neg_abs_le _
  nlinarith [abs_nonneg (μt j), hl0 j]

private lemma dMax_revNeg {M : ℕ} (μt : Fin (M + 1) → ℝ) :
    dMax (fun j : Fin (M + 1) ↦ -μt (Fin.rev j)) = dMin μt := by
  simp only [dMax_def, dMin_def, Fin.rev_zero]
  refine Finset.card_nbij Fin.rev ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, neg_inj.mp hj.2⟩
  · intro _ _ _ _ h; exact Fin.rev_injective h
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    refine ⟨Fin.rev j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
      Fin.rev_rev j⟩
    simp [hj.2]

private lemma gibbsZ_rev {M : ℕ} (μt : Fin (M + 1) → ℝ) (γ : ℝ) :
    gibbsZ (fun j ↦ -μt (Fin.rev j)) γ = gibbsZ (fun j ↦ -μt j) γ := by
  simp only [gibbsZ_def]
  exact Equiv.sum_comp Fin.revPerm (fun j ↦ Real.exp (γ * (-μt j)))

private lemma gibbsWeight_rev {M : ℕ} (μt : Fin (M + 1) → ℝ) (γ : ℝ) (j : Fin (M + 1)) :
    gibbsWeight (fun k ↦ -μt (Fin.rev k)) γ j = gibbsWeight (fun k ↦ -μt k) γ (Fin.rev j) := by
  simp only [gibbsWeight_def, gibbsZ_rev]

private lemma gibbsEntropy_rev {M : ℕ} (μt : Fin (M + 1) → ℝ) (γ : ℝ) :
    gibbsEntropy (fun j ↦ -μt (Fin.rev j)) γ = gibbsEntropy (fun j ↦ -μt j) γ := by
  simp only [gibbsEntropy_def, shannonEntropyVec_def, gibbsWeight_rev]
  exact Equiv.sum_comp Fin.revPerm
    (fun j ↦ Real.negMulLog (gibbsWeight (fun k ↦ -μt k) γ j))

private lemma gibbsEnergy_rev {M : ℕ} (μt : Fin (M + 1) → ℝ) (γ : ℝ) :
    gibbsEnergy (fun j ↦ -μt (Fin.rev j)) γ = gibbsEnergy (fun j ↦ -μt j) γ := by
  simp only [gibbsEnergy_def, gibbsWeight_rev]
  exact Equiv.sum_comp Fin.revPerm
    (fun j ↦ -μt j * gibbsWeight (fun k ↦ -μt k) γ j)

/-- Low-entanglement evaluation of the relaxed minimal privacy energy: for antitone `μt` and
`s ≤ log d_min(μt)`, `J̃_min(μt, s) = μt (Fin.last M)`. -/
lemma jMinRelaxed_of_le_log_dMin {M : ℕ} {μt : Fin (M + 1) → ℝ} (hμt : Antitone μt)
    {s : ℝ} (hs : s ≤ Real.log (dMin μt)) :
    jMinRelaxed μt s = μt (Fin.last M) := by
  have hcard_dmin : dMin μt ≤ M + 1 := (Finset.card_filter_le _ _).trans (by simp)
  have hs_hi : s ≤ Real.log (M + 1 : ℝ) :=
    hs.trans (Real.log_le_log (Nat.cast_pos.mpr (one_le_dMin μt)) (by exact_mod_cast hcard_dmin))
  have hge_rel : μt (Fin.last M) ≤ jMinRelaxed μt s := by
    rw [jMinRelaxed_def]
    refine le_csInf ?_ ?_
    · exact ⟨_, ⟨fun _ ↦ (1 : ℝ) / (M + 1 : ℝ), fun _ ↦ by positivity, unif_sum_fin M,
        (unif_ent_ge_log M).trans' hs_hi, rfl⟩⟩
    · rintro _ ⟨lam, hlam0, hlam1, _, rfl⟩
      calc μt (Fin.last M)
          = ∑ j : Fin (M + 1), μt (Fin.last M) * lam j := by
              rw [← Finset.mul_sum, hlam1, mul_one]
        _ ≤ ∑ j : Fin (M + 1), μt j * lam j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hμt (Fin.le_last j)) (hlam0 j)
  let lamStar : Fin (M + 1) → ℝ := fun j ↦
    if μt j = μt (Fin.last M) then (1 : ℝ) / (dMin μt : ℝ) else 0
  have hd_pos : (0 : ℝ) < (dMin μt : ℝ) := Nat.cast_pos.mpr (one_le_dMin μt)
  have hlamStar0 : ∀ j, 0 ≤ lamStar j := fun j ↦ by
    dsimp only [lamStar]; split_ifs <;> positivity
  have hlamStar1 : ∑ j : Fin (M + 1), lamStar j = 1 := by
    simp only [lamStar, ← Finset.sum_filter, dMin_def, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd_pos.ne'
  have hlamStar_ent : shannonEntropyVec lamStar = Real.log (dMin μt : ℝ) := by
    simp only [shannonEntropyVec_def, lamStar]
    have hterm (j : Fin (M + 1)) :
        Real.negMulLog (if μt j = μt (Fin.last M) then (1 : ℝ) / (dMin μt : ℝ) else 0) =
          if μt j = μt (Fin.last M) then Real.log (dMin μt : ℝ) / (dMin μt : ℝ) else 0 := by
      by_cases hj : μt j = μt (Fin.last M)
      · simp only [hj, ite_true, Real.negMulLog_def, one_div, Real.log_inv]; ring
      · simp [hj]
    simp_rw [hterm, ← Finset.sum_filter, dMin_def, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd_pos.ne'
  have hsum_eq : ∑ j : Fin (M + 1), μt j * lamStar j = μt (Fin.last M) := by
    have hterm (j : Fin (M + 1)) :
        μt j * lamStar j =
          if μt j = μt (Fin.last M) then μt (Fin.last M) / (dMin μt : ℝ) else 0 := by
      dsimp only [lamStar]
      split_ifs with hj
      · simp only [hj, mul_one_div]
      · simp only [mul_zero]
    simp_rw [hterm, ← Finset.sum_filter, dMin_def, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd_pos.ne'
  have hle_rel : jMinRelaxed μt s ≤ μt (Fin.last M) := by
    rw [← hsum_eq, jMinRelaxed_def]
    exact csInf_le (jMinRelaxed_bddBelow μt s)
      ⟨lamStar, hlamStar0, hlamStar1, hlamStar_ent ▸ hs, rfl⟩
  exact le_antisymm hle_rel hge_rel

/-- Gibbs-energy evaluation of `jMinRelaxed` in the high-entanglement regime: for any `γ > 0`
satisfying `gibbsEntropy (fun j ↦ -μt (Fin.rev j)) γ = s`, `jMinRelaxed μt s` equals
`-gibbsEnergy (fun j ↦ -μt (Fin.rev j)) γ`. -/
lemma jMinRelaxed_eq_neg_gibbsEnergy {M : ℕ} (μt : Fin (M + 1) → ℝ) {s γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_ent : gibbsEntropy (fun j ↦ -μt (Fin.rev j)) γ = s) :
    jMinRelaxed μt s = -gibbsEnergy (fun j ↦ -μt (Fin.rev j)) γ := by
  have hγ_ent' : gibbsEntropy (fun j ↦ -μt j) γ = s := by
    rw [← gibbsEntropy_rev]; exact hγ_ent
  let w : Fin (M + 1) → ℝ := gibbsWeight (fun k ↦ -μt k) γ
  have hsum_neg :
      ∑ j : Fin (M + 1), μt j * w j = -gibbsEnergy (fun j ↦ -μt (Fin.rev j)) γ := by
    rw [gibbsEnergy_rev, gibbsEnergy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    ring
  have hge_rel : -gibbsEnergy (fun j ↦ -μt (Fin.rev j)) γ ≤ jMinRelaxed μt s := by
    rw [← hsum_neg, jMinRelaxed_def]
    refine le_csInf ⟨_, ⟨w, gibbsWeight_nonneg _ _, sum_gibbsWeight _ _, hγ_ent'.ge, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam0, hlam1, hent, rfl⟩
    have hmax_le := gibbsEnergy_ge_of_entropy_le (fun j ↦ -μt j) hγ_pos hlam0 hlam1
      (hγ_ent' ▸ hent)
    simp only [gibbsEnergy_def, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hmax_le
    exact hmax_le
  have hle_rel : jMinRelaxed μt s ≤ -gibbsEnergy (fun j ↦ -μt (Fin.rev j)) γ := by
    rw [← hsum_neg, jMinRelaxed_def]
    exact csInf_le (jMinRelaxed_bddBelow μt s)
      ⟨w, gibbsWeight_nonneg _ _, sum_gibbsWeight _ _, hγ_ent'.ge, rfl⟩
  exact le_antisymm hle_rel hge_rel

/-- Maximally entangled evaluation of `jMinRelaxed`:
`jMinRelaxed μt (Real.log (M + 1)) = (∑ j, μt j) / (M + 1 : ℝ)`. -/
lemma jMinRelaxed_log_card {M : ℕ} (μt : Fin (M + 1) → ℝ) :
    jMinRelaxed μt (Real.log (M + 1)) = (∑ j : Fin (M + 1), μt j) / (M + 1 : ℝ) := by
  have hset :
      { x : ℝ | ∃ lam : Fin (M + 1) → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
          Real.log (M + 1 : ℝ) ≤ shannonEntropyVec lam ∧ x = ∑ j, μt j * lam j } =
        { (∑ j : Fin (M + 1), μt j) / (M + 1 : ℝ) } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hlam0, hlam1, hent, rfl⟩
      have hunif := eq_unif_of_log_le_shannonEntropyVec hlam0 hlam1 hent
      simp_rw [hunif, ← Finset.sum_mul, mul_one_div]
    · rintro rfl
      refine ⟨fun _ ↦ (1 : ℝ) / (M + 1 : ℝ), fun _ ↦ by positivity, unif_sum_fin M,
        unif_ent_ge_log M, ?_⟩
      simp_rw [← Finset.sum_mul, mul_one_div]
  rw [jMinRelaxed_def, hset, csInf_singleton]

private lemma neg_gibbsEnergy_revNeg_zero {M : ℕ} (μt : Fin (M + 1) → ℝ) :
    -gibbsEnergy (fun j ↦ -μt (Fin.rev j)) 0 = (∑ j : Fin (M + 1), μt j) / (M + 1 : ℝ) := by
  have hw0 : ∀ j : Fin (M + 1), gibbsWeight (fun k ↦ -μt (Fin.rev k)) 0 j = 1 / (M + 1 : ℝ) :=
    fun j ↦ by simp [gibbsWeight_def, gibbsZ_def]
  simp only [gibbsEnergy_def, hw0, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [← Finset.sum_mul,
    show (∑ i : Fin (M + 1), μt i.rev) = ∑ j : Fin (M + 1), μt j from
      Equiv.sum_comp Fin.revPerm μt,
    mul_one_div]

/-- Strict monotonicity of the relaxed minimal privacy energy `J̃_min(μ̃, s)` on the
high-entanglement interval `[log d_min(μ̃), log (M + 1)]` for any antitone spectrum `μ̃`
(`main.tex:524-529` and Appendix E, `main.tex:1184-1210`). -/
theorem jMinRelaxed_strictMonoOn {M : ℕ} {μt : Fin (M + 1) → ℝ} (hμt : Antitone μt)
    {s₁ s₂ : ℝ} (hs1_lo : Real.log (dMin μt) ≤ s₁) (hs12 : s₁ < s₂)
    (hs2_hi : s₂ ≤ Real.log (M + 1)) :
    jMinRelaxed μt s₁ < jMinRelaxed μt s₂ := by
  let ν : Fin (M + 1) → ℝ := fun j ↦ -μt (Fin.rev j)
  have hν_anti : Antitone ν := fun i j hij ↦
    neg_le_neg (hμt (Fin.rev_le_rev.mpr hij))
  have hd_eq : dMax ν = dMin μt := dMax_revNeg μt
  have hs2_gt : Real.log (dMin μt) < s₂ := lt_of_le_of_lt hs1_lo hs12
  have hμt_ne : ∃ j k : Fin (M + 1), μt j ≠ μt k := by
    by_contra hconst
    push Not at hconst
    have hd_eq_all : dMin μt = M + 1 := by
      rw [dMin_def, Finset.filter_true_of_mem (fun j _ ↦ hconst j (Fin.last M)),
        Finset.card_univ, Fintype.card_fin]
    have hlog_eq : Real.log (dMin μt : ℝ) = Real.log (M + 1 : ℝ) := by
      rw [hd_eq_all]; push_cast; rfl
    linarith [hs2_gt, hs2_hi, hlog_eq]
  have hν_ne : ∃ j k : Fin (M + 1), ν j ≠ ν k := by
    obtain ⟨j, k, hjk⟩ := hμt_ne
    refine ⟨Fin.rev j, Fin.rev k, ?_⟩
    simp only [ν, Fin.rev_rev, ne_eq, neg_inj]
    exact hjk
  have hμt_last_lt : μt (Fin.last M) < μt 0 := by
    by_contra hle0
    push Not at hle0
    obtain ⟨j, k, hjk⟩ := hμt_ne
    have hj : μt j = μt (Fin.last M) :=
      le_antisymm ((hμt (Fin.zero_le j)).trans hle0) (hμt (Fin.le_last j))
    have hk : μt k = μt (Fin.last M) :=
      le_antisymm ((hμt (Fin.zero_le k)).trans hle0) (hμt (Fin.le_last k))
    exact hjk (hj.trans hk.symm)
  rcases eq_or_lt_of_le hs1_lo with hs1_eq | hs1_gt
  · rw [jMinRelaxed_of_le_log_dMin hμt hs1_eq.ge]
    rcases lt_or_eq_of_le hs2_hi with hs2_lt | hs2_eq
    · have hs2_gt' : Real.log (dMax ν) < s₂ := hd_eq.symm ▸ hs2_gt
      obtain ⟨γ, ⟨hγ_pos, hγ_ent⟩, _⟩ := exists_unique_gibbs_param hν_anti hs2_gt' hs2_lt
      rw [jMinRelaxed_eq_neg_gibbsEnergy μt hγ_pos hγ_ent]
      have hsum_last : μt (Fin.last M) =
        ∑ j : Fin (M + 1), μt (Fin.last M) * gibbsWeight ν γ j := by
        rw [← Finset.mul_sum, sum_gibbsWeight, mul_one]
      have hE_eq : -gibbsEnergy ν γ = ∑ j : Fin (M + 1), μt (Fin.rev j) * gibbsWeight ν γ j := by
        simp only [gibbsEnergy_def, ν, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rw [hsum_last, hE_eq]
      exact Finset.sum_lt_sum
        (fun j _ ↦ mul_le_mul_of_nonneg_right (hμt (Fin.le_last _)) (gibbsWeight_nonneg ν γ j))
        ⟨Fin.rev 0, Finset.mem_univ _, by
          simpa only [Fin.rev_rev] using
            mul_lt_mul_of_pos_right hμt_last_lt (gibbsWeight_pos ν γ (Fin.rev 0))⟩
    · rw [hs2_eq, jMinRelaxed_log_card]
      have hsum_lt : ∑ _ : Fin (M + 1), μt (Fin.last M) < ∑ j : Fin (M + 1), μt j :=
        Finset.sum_lt_sum (fun j _ ↦ hμt (Fin.le_last j)) ⟨0, Finset.mem_univ 0, hμt_last_lt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      push_cast at hsum_lt
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mpr (by linarith)
  · have hs1_gt' : Real.log (dMax ν) < s₁ := by rwa [hd_eq]
    obtain ⟨γ₁, ⟨hγ1_pos, hγ1_ent⟩, _⟩ :=
      exists_unique_gibbs_param hν_anti hs1_gt' (hs12.trans_le hs2_hi)
    rw [jMinRelaxed_eq_neg_gibbsEnergy μt hγ1_pos hγ1_ent]
    rcases lt_or_eq_of_le hs2_hi with hs2_lt | hs2_eq
    · have hs2_gt' : Real.log (dMax ν) < s₂ := hd_eq.symm ▸ hs2_gt
      obtain ⟨γ₂, ⟨hγ2_pos, hγ2_ent⟩, _⟩ := exists_unique_gibbs_param hν_anti hs2_gt' hs2_lt
      rw [jMinRelaxed_eq_neg_gibbsEnergy μt hγ2_pos hγ2_ent]
      have hγ21 : γ₂ < γ₁ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · linarith
        · have := gibbsEntropy_strictAnti_of_ne hν_ne hγ1_pos.le hlt
          linarith
      exact neg_lt_neg (gibbsEnergy_strictMono_of_ne hν_ne hγ21)
    · rw [hs2_eq, jMinRelaxed_log_card, ← neg_gibbsEnergy_revNeg_zero μt]
      exact neg_lt_neg (gibbsEnergy_strictMono_of_ne hν_ne hγ1_pos)

/-- **Theorem 5(iii) (`main.tex:524-529`)**: strict monotonicity of the relaxed minimal privacy
energy `J̃_min(μ̃, s)` on `[log d_min(μ̃), log (M + 1)]` for local quantum channels `ℰ_A, ℰ_B`
and unit probe states `φ_A, φ_B`. -/
theorem jMinRelaxed_inducedObsAB_strictMonoOn {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (_ : IsUnitVec φA) (_ : IsUnitVec φB)
    {s₁ s₂ : ℝ}
    (hs1_lo : Real.log (dMin (muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)))
      ≤ s₁)
    (hs12 : s₁ < s₂) (hs2_hi : s₂ ≤ Real.log (M + 1)) :
    let μt : Fin (M + 1) → ℝ := muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)
    jMinRelaxed μt s₁ < jMinRelaxed μt s₂ := by
  have hKA := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hKB := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  have hμt_anti : Antitone (muTildeVec (sortedEigvals _ hKA.1) (sortedEigvals _ hKB.1)) :=
    fun _ _ hij ↦ by
      simp only [muTildeVec_def]
      exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hKA.1 hij)
        (sortedEigvals_nonneg_of_posSemidef hKB _)
  exact jMinRelaxed_strictMonoOn hμt_anti hs1_lo hs12 hs2_hi

/-- **Theorem 5 (`\label{thm:min-product}`, Phase-transition of Relaxed Minimal Privacy Energy)**:
for local quantum channels `ℰ_A, ℰ_B` on `Fin (M + 1)` and unit probe states `φ_A, φ_B`
(`main.tex:500-529` and `540`):
- **(i) Low-entanglement regime (`s ≤ log d_min`, `main.tex:504-506`)**:
  `J_min(K_φ, s) ≥ J̃_min(μ̃, s) = μ̃_M`.
- **(ii) High-entanglement regime (`log d_min < s < log (M + 1)`, `main.tex:507-523`)**:
  there is a unique `γ̃ > 0` with `H(λ̃(γ̃)) = s` for `λ̃_j(γ̃) = exp(-γ̃ μ̃_j) / Z̃(γ̃)`, and
  `J_min(K_φ, s) ≥ J̃_min(μ̃, s) = ∑ j, μ̃_j λ̃_j(γ̃) > μ̃_M`.
- **(iii) Strict monotonicity (`log d_min < s₁ < s₂ ≤ log (M + 1)`, `main.tex:524-529`)**:
  `J̃_min(μ̃, s₁) < J̃_min(μ̃, s₂)`.
- **Maximally entangled exact minimum (`s = log (M + 1)`, `main.tex:540`)**:
  `J_min(K_φ, log (M + 1)) = (1 / (M + 1)) ∑ j, α_j β_{M - j}`. -/
theorem theorem_min_product {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (_ : IsUnitVec φA) (_ : IsUnitVec φB) :
    let α : Fin (M + 1) → ℝ :=
      sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1
    let β : Fin (M + 1) → ℝ :=
      sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1
    let μt : Fin (M + 1) → ℝ := muTildeVec α β
    (∀ s : ℝ, s ≤ Real.log (dMin μt) →
      jMinRelaxed μt s = μt (Fin.last M) ∧
      μt (Fin.last M) ≤ jMin (inducedObsAB ℰA ℰB φA φB) s) ∧
    (∀ s : ℝ, Real.log (dMin μt) < s → s < Real.log (M + 1) →
      ∃! γt : ℝ, 0 < γt ∧ gibbsEntropy (fun j ↦ -μt j) γt = s ∧
        jMinRelaxed μt s = ∑ j : Fin (M + 1), μt j * gibbsWeight (fun k ↦ -μt k) γt j ∧
        μt (Fin.last M) < jMinRelaxed μt s ∧
        jMinRelaxed μt s ≤ jMin (inducedObsAB ℰA ℰB φA φB) s) ∧
    (∀ {s₁ s₂ : ℝ}, Real.log (dMin μt) < s₁ → s₁ < s₂ → s₂ ≤ Real.log (M + 1) →
      jMinRelaxed μt s₁ < jMinRelaxed μt s₂) ∧
    (jMin (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) =
      (∑ j : Fin (M + 1), α j * β (Fin.rev j)) / (M + 1 : ℝ)) := by
  intro α β μt
  let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
  let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
  have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  have hα_anti : Antitone α := sortedEigvals_antitone hKA.1
  have hβ_anti : Antitone β := sortedEigvals_antitone hKB.1
  have hβ_last_nonneg : 0 ≤ β (Fin.last M) := sortedEigvals_nonneg_of_posSemidef hKB _
  have hμt_anti : Antitone μt := fun i j hij ↦ by
    simp only [μt, muTildeVec_def]
    exact mul_le_mul_of_nonneg_right (hα_anti hij) hβ_last_nonneg
  let ν : Fin (M + 1) → ℝ := fun j ↦ -μt (Fin.rev j)
  have hν_anti : Antitone ν := fun i j hij ↦
    neg_le_neg (hμt_anti (Fin.rev_le_rev.mpr hij))
  have hd_eq : dMax ν = dMin μt := dMax_revNeg μt
  have hcard_dmax : dMax ν ≤ M + 1 := (Finset.card_filter_le _ _).trans (by simp)
  have hlog_cast : Real.log ((M + 1 : ℕ) : ℝ) = Real.log (M + 1 : ℝ) := by push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s ≤ Real.log (dMax ν) := by rwa [hd_eq]
    have hs_hi : s ≤ Real.log (M + 1 : ℝ) :=
      hs'.trans (Real.log_le_log (Nat.cast_pos.mpr (one_le_dMax ν)) (by exact_mod_cast hcard_dmax))
    have hrel_eq := jMinRelaxed_of_le_log_dMin hμt_anti hs
    exact ⟨hrel_eq, hrel_eq ▸ jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA φB hs_hi⟩
  · intro s hs_lo hs_hi
    have hs_lo' : Real.log (dMax ν) < s := by rwa [hd_eq]
    obtain ⟨γt, ⟨hγt_pos, hγt_ent_ν⟩, hγt_uniq⟩ :=
      exists_unique_gibbs_param hν_anti hs_lo' hs_hi
    have hγt_ent : gibbsEntropy (fun j ↦ -μt j) γt = s := by
      rw [← gibbsEntropy_rev]; exact hγt_ent_ν
    let w : Fin (M + 1) → ℝ := gibbsWeight (fun k ↦ -μt k) γt
    have hrel_eq : jMinRelaxed μt s = ∑ j : Fin (M + 1), μt j * w j := by
      rw [jMinRelaxed_eq_neg_gibbsEnergy μt hγt_pos hγt_ent_ν, gibbsEnergy_rev, gibbsEnergy_def,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]
      ring
    have hd_lt : dMin μt < M + 1 := by
      by_contra hge_d
      push Not at hge_d
      have hlog_le : Real.log (M + 1 : ℝ) ≤ Real.log (dMin μt : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hge_d)
      linarith
    have hμt_0_gt : μt (Fin.last M) < μt 0 := by
      by_contra hle0
      push Not at hle0
      have hd_eq_all : dMin μt = M + 1 := by
        rw [dMin_def, Finset.filter_true_of_mem (fun j _ ↦
          le_antisymm ((hμt_anti (Fin.zero_le j)).trans hle0) (hμt_anti (Fin.le_last j))),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hstrict : μt (Fin.last M) < jMinRelaxed μt s := by
      rw [hrel_eq]
      have hsum_last : μt (Fin.last M) = ∑ j : Fin (M + 1), μt (Fin.last M) * w j := by
        rw [← Finset.mul_sum, sum_gibbsWeight, mul_one]
      rw [hsum_last]
      exact Finset.sum_lt_sum
        (fun j _ ↦ mul_le_mul_of_nonneg_right (hμt_anti (Fin.le_last j))
          (gibbsWeight_nonneg _ _ j))
        ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_right hμt_0_gt (gibbsWeight_pos _ _ 0)⟩
    refine ⟨γt, ⟨hγt_pos, hγt_ent, hrel_eq, hstrict,
      jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA φB hs_hi.le⟩, ?_⟩
    rintro γt' ⟨hγt'pos, hγt'ent, _, _, _⟩
    exact hγt_uniq γt' ⟨hγt'pos, by rw [gibbsEntropy_rev]; exact hγt'ent⟩
  · exact fun {_ _} hs1 hs12 hs2 ↦ jMinRelaxed_strictMonoOn hμt_anti hs1.le hs12 hs2
  · have hge : (∑ j : Fin (M + 1), α j * β (Fin.rev j)) / (M + 1 : ℝ) ≤
        jMin (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) := by
      rw [jMin_def]
      refine le_csInf ((nonempty_entangledPureSet_fin (Nat.succ_pos M)
        (hlog_cast ▸ le_rfl)).image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨lam, UA, UB, hlam0, _, hlam1, hent, hψ_eq⟩ :=
        exists_schmidt_parametrization hψ.1
      have hunif := eq_unif_of_log_le_shannonEntropyVec hlam0 hlam1 (hent ▸ hψ.2)
      rw [hψ_eq, privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB]
      let S : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
        Matrix.diagonal fun j ↦ (Real.sqrt (lam j) : ℂ)
      let KA' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := UA.1 * KA * UA.1ᴴ
      let KB' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := (UB.1 * KB * UB.1ᴴ)ᵀ
      have hKA' : KA'.PosSemidef := by
        simpa only [Matrix.conjTranspose_conjTranspose] using hKA.conjTranspose_mul_mul_same UA.1ᴴ
      have hKB' : KB'.PosSemidef := posSemidef_transpose (by
        simpa only [Matrix.conjTranspose_conjTranspose] using hKB.conjTranspose_mul_mul_same UB.1ᴴ)
      have hS_eq : S = (Real.sqrt (1 / (M + 1 : ℝ)) : ℂ) •
          (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [S, hunif i]
        · simp [S, hij]
      have hX_eq : S * KA' * S = ((1 / (M + 1 : ℝ) : ℝ) : ℂ) • KA' := by
        rw [hS_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
        congr 1
        exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 / (M + 1 : ℝ))
      have htr_eq :
          (S * KA' * S * KB').trace.re = (1 / (M + 1 : ℝ)) * (KA' * KB').trace.re := by
        rw [hX_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [htr_eq]
      have hvn := sum_sortedEigvals_rev_le_re_trace_mul hKA' hKB'
      rw [sortedEigvals_mul_mul_conjTranspose hKA.1 UA,
        (sortedEigvals_transpose (isHermitian_mul_mul_conjTranspose UB.1 hKB.1)).trans
          (sortedEigvals_mul_mul_conjTranspose hKB.1 UB)] at hvn
      calc (∑ j : Fin (M + 1), α j * β (Fin.rev j)) / (M + 1 : ℝ)
          = (1 / (M + 1 : ℝ)) * ∑ j : Fin (M + 1), α j * β (Fin.rev j) := by ring
        _ ≤ (1 / (M + 1 : ℝ)) * (KA' * KB').trace.re :=
            mul_le_mul_of_nonneg_left hvn (by positivity)
    obtain ⟨UA, hUA⟩ := exists_unitary_diagonalize_sortedEigvals hKA.1
    obtain ⟨UB, hUB⟩ := exists_unitary_diagonalize_rev hKB.1
    let ψStar := schmidtVec (fun _ ↦ (1 : ℝ) / (M + 1 : ℝ)) UA UB
    have hψStar_mem : ψStar ∈ entangledPureSet (Fin (M + 1)) (Fin (M + 1)) (Real.log (M + 1)) := by
      refine ⟨isUnitVec_schmidtVec (fun _ ↦ by positivity) (unif_sum_fin M) UA UB, ?_⟩
      rw [entanglementEntropy_schmidtVec (fun _ ↦ by positivity) UA UB]
      exact unif_ent_ge_log M
    have hψStar_val : privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψStar =
        (∑ j : Fin (M + 1), α j * β (Fin.rev j)) / (M + 1 : ℝ) := by
      rw [privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB,
        hUA, hUB, Matrix.diagonal_transpose]
      have hdiag := schmidtEnergyObj_diagonal_eye α (fun j ↦ β (Fin.rev j))
        (fun _ ↦ (1 : ℝ) / (M + 1 : ℝ)) (fun _ ↦ by positivity)
      simp only [schmidtEnergyObj_def, rotatedObs_def, sqrtDiag_def, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one] at hdiag
      rw [hdiag, ← Finset.sum_mul, mul_one_div]
    have hle : jMin (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) ≤
        (∑ j : Fin (M + 1), α j * β (Fin.rev j)) / (M + 1 : ℝ) := by
      rw [← hψStar_val, jMin_def]
      exact csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φA φB _) ⟨ψStar, hψStar_mem, rfl⟩
    exact le_antisymm hle hge

/-- **Theorem 4(iii) (`main.tex:478-483`)**: strict antitonicity of maximal privacy energy
`J_max(K_φ, s)` on the high-entanglement interval `[log d_max(μ), log (M + 1)]`. -/
theorem jMax_strictAntiOn {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {s₁ s₂ : ℝ}
    (hs1_lo : Real.log (dMax (muVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)))
      ≤ s₁)
    (hs12 : s₁ < s₂) (hs2_hi : s₂ ≤ Real.log (M + 1)) :
    jMax (inducedObsAB ℰA ℰB φA φB) s₂ < jMax (inducedObsAB ℰA ℰB φA φB) s₁ := by
  have hKA := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hKB := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  let μ : Fin (M + 1) → ℝ := muVec (sortedEigvals _ hKA.1) (sortedEigvals _ hKB.1)
  have hs1_lo' : Real.log (dMax μ) ≤ s₁ := hs1_lo
  have hs2_gt : Real.log (dMax μ) < s₂ := lt_of_le_of_lt hs1_lo' hs12
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    simp only [μ, muVec_def]
    exact mul_le_mul (sortedEigvals_antitone hKA.1 hij) (sortedEigvals_antitone hKB.1 hij)
      (sortedEigvals_nonneg_of_posSemidef hKB _) (sortedEigvals_nonneg_of_posSemidef hKA _)
  have hμ_ne : ∃ j k : Fin (M + 1), μ j ≠ μ k := by
    by_contra hconst
    push Not at hconst
    have hd_eq : dMax μ = M + 1 := by
      rw [dMax_def, Finset.filter_true_of_mem (fun j _ ↦ hconst j 0), Finset.card_univ,
        Fintype.card_fin]
    have hlog_eq : Real.log (dMax μ : ℝ) = Real.log (M + 1 : ℝ) := by
      rw [hd_eq]; push_cast; rfl
    linarith
  have hμ_last_lt : μ (Fin.last M) < μ 0 := by
    by_contra hge0
    push Not at hge0
    obtain ⟨j, k, hjk⟩ := hμ_ne
    have hj0 : μ j = μ 0 :=
      le_antisymm (hμ_anti (Fin.zero_le j)) (hge0.trans (hμ_anti (Fin.le_last j)))
    have hk0 : μ k = μ 0 :=
      le_antisymm (hμ_anti (Fin.zero_le k)) (hge0.trans (hμ_anti (Fin.le_last k)))
    exact hjk (hj0.trans hk0.symm)
  rcases eq_or_lt_of_le hs1_lo' with hs1_eq | hs1_gt
  · rw [(theorem_max_product ℰA ℰB hφA hφB).1 s₁ hs1_eq.ge]
    rcases lt_or_eq_of_le hs2_hi with hs2_lt | hs2_eq
    · obtain ⟨γ, ⟨_, _, hj_eq, hj_lt⟩, _⟩ :=
        (theorem_max_product ℰA ℰB hφA hφB).2.1 s₂ hs2_gt hs2_lt
      exact hj_eq ▸ hj_lt
    · rw [hs2_eq, (theorem_max_product ℰA ℰB hφA hφB).2.2]
      have hsum_lt : ∑ j : Fin (M + 1), μ j < ∑ _ : Fin (M + 1), μ 0 :=
        Finset.sum_lt_sum (fun j _ ↦ hμ_anti (Fin.zero_le j))
          ⟨Fin.last M, Finset.mem_univ _, hμ_last_lt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      push_cast at hsum_lt
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < M + 1)).mpr (by linarith)
  · obtain ⟨γ₁, ⟨hγ1_pos, hγ1_ent, hj1_eq, _⟩, _⟩ :=
      (theorem_max_product ℰA ℰB hφA hφB).2.1 s₁ hs1_gt (hs12.trans_le hs2_hi)
    rw [hj1_eq]
    rcases lt_or_eq_of_le hs2_hi with hs2_lt | hs2_eq
    · obtain ⟨γ₂, ⟨hγ2_pos, hγ2_ent, hj2_eq, _⟩, _⟩ :=
        (theorem_max_product ℰA ℰB hφA hφB).2.1 s₂ hs2_gt hs2_lt
      rw [hj2_eq]
      have hγ21 : γ₂ < γ₁ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · linarith
        · have := gibbsEntropy_strictAnti_of_ne hμ_ne hγ1_pos.le hlt
          linarith
      exact gibbsEnergy_strictMono_of_ne hμ_ne hγ21
    · rw [hs2_eq, (theorem_max_product ℰA ℰB hφA hφB).2.2]
      have hE0 : gibbsEnergy μ 0 = (∑ j : Fin (M + 1), μ j) / (M + 1 : ℝ) := by
        have hw0 : ∀ j : Fin (M + 1), gibbsWeight μ 0 j = 1 / (M + 1 : ℝ) := fun j ↦ by
          simp [gibbsWeight_def, gibbsZ_def]
        simp [gibbsEnergy_def, hw0, ← Finset.sum_mul, div_eq_mul_inv]
      rw [← hE0]
      exact gibbsEnergy_strictMono_of_ne hμ_ne hγ1_pos

/-- Evaluation of the relaxed minimal privacy energy `J̃_min(μ̃, log (M + 1))` at maximal
entanglement `s = log (M + 1)` as the arithmetic mean `(1 / (M + 1)) ∑ j, μ̃_j`, together with
its lower bound on `J_min(K_φ, log (M + 1))` (`main.tex:540`). -/
theorem theorem_min_product_relaxed_log_card {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (_ : IsUnitVec φA) (_ : IsUnitVec φB) :
    let μt : Fin (M + 1) → ℝ := muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)
    jMinRelaxed μt (Real.log (M + 1)) = (∑ j : Fin (M + 1), μt j) / (M + 1 : ℝ) ∧
      jMinRelaxed μt (Real.log (M + 1)) ≤
        jMin (inducedObsAB ℰA ℰB φA φB) (Real.log (M + 1)) := by
  intro μt
  exact ⟨jMinRelaxed_log_card μt, jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA φB le_rfl⟩

end MainTheorems

end Papers.arxiv_2601_19126
