module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18232.PermPairCorrespondence

import Papers.arxiv_2601_18232.AllOneExact

/-!
# Algebraic & Symmetric-Group Combinatorics for Complex Double Covers (`arXiv:2601.18232`)

This module develops the row-monomial expansions of $Z^2$ and $Z_{\mathrm{B},2}^2$ for
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$, the row-moment weight associated to i.i.d.
zero-mean complex random matrices, and the cycle-index collapse identities over $\mathcal{S}_n^4$
needed for Theorem 3 (`thm:double:cover:complex`) and Appendix J
(`appx:double:cover:complex:equal`) of Zhou and Vontobel (`arXiv:2601.18232v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.rowQuadProd`: row-indexed monomial
  $\prod_i \theta_{i,\sigma_1(i)}\theta_{i,\sigma_2(i)}
  \overline{\theta_{i,\tau_1(i)}\theta_{i,\tau_2(i)}}$.
* `Papers.arxiv_2601_18232.denfgPartitionSumReal_sq_eq_sum_rowQuadProd`:
  row-monomial expansion of $Z^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$.
* `Papers.arxiv_2601_18232.denfgBethe2PartitionSumSq_eq_sum_weighted_rowQuadProd`:
  weighted row-monomial expansion of
  $Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$.
* `Papers.arxiv_2601_18232.rowMomentWeight`: single-row fourth-moment weight function.
* `Papers.arxiv_2601_18232.sum_perm_four_weight_eq_psiFun_two` and
  `Papers.arxiv_2601_18232.sum_perm_four_zb2_weight_eq_psiFun_one`:
  cycle-index collapse identities evaluating the $\mathcal{S}_n^4$ sums to
  $\psi_n(\mu_{2,2}, \mu_{1,1}^2, 2, |\mu_{2,0}|^2)$ and
  $\psi_n(\mu_{2,2}, \mu_{1,1}^2, 1, |\mu_{2,0}|^2)$.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate

/-! ### Row-Monomial Expansions of $Z^2$ and $Z_{\mathrm{B},2}^2$ -/

/-- Row-indexed four-permutation monomial
$\prod_{i=1}^n \theta_{i,\sigma_1(i)} \theta_{i,\sigma_2(i)}
\overline{\theta_{i,\tau_1(i)}} \overline{\theta_{i,\tau_2(i)}}$. -/
def rowQuadProd {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) : ℂ :=
  ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) * star (θ i (τ₁ i)) * star (θ i (τ₂ i))

lemma rowQuadProd_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) :
    rowQuadProd θ σ₁ σ₂ τ₁ τ₂ =
      ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) * star (θ i (τ₁ i)) * star (θ i (τ₂ i)) := by rfl

private lemma rowQuadProd_eq_prod_mul {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i)) *
      star (∏ i : Fin n, θ i (τ₁ i) * θ i (τ₂ i)) =
    rowQuadProd θ σ₁ σ₂ τ₁ τ₂ := by
  rw [rowQuadProd_def, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [star_mul']
  ring

/-- Row-monomial expansion of $Z^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$. -/
theorem denfgPartitionSumReal_sq_eq_sum_rowQuadProd {n : ℕ}
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    (denfgPartitionSumReal θ : ℂ) ^ 2 =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          rowQuadProd θ σ₁ σ₂ τ₁ τ₂ := by
  have hsq : (denfgPartitionSumReal θ : ℂ) = θ.permanent * star θ.permanent := by
    rw [denfgPartitionSumReal_eq_normSq_permanent, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← Complex.star_def]
  let P : ℂ := ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, θ i (σ i)
  have hP : θ.permanent = P := permanent_eq_sum_row θ
  have hprod :
      P * P = ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) := by
    dsimp only [P]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ₂ _ => (Finset.prod_mul_distrib).symm
  have hstar :
      star (P * P) = ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        star (∏ i : Fin n, θ i (τ₁ i) * θ i (τ₂ i)) := by
    rw [hprod, star_sum]; exact Finset.sum_congr rfl fun _ _ => star_sum _ _
  calc (denfgPartitionSumReal θ : ℂ) ^ 2
      = (P * star P) ^ 2 := by rw [hsq, hP]
    _ = (P * P) * star (P * P) := by rw [sq, star_mul]; ring
    _ = (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
            ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i)) *
          (∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            star (∏ i : Fin n, θ i (τ₁ i) * θ i (τ₂ i))) := by rw [hstar, hprod]
    _ = ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            (∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i)) *
              star (∏ i : Fin n, θ i (τ₁ i) * θ i (τ₂ i)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ σ₁, ∑ σ₂, ∑ τ₁, ∑ τ₂, rowQuadProd θ σ₁ σ₂ τ₁ τ₂ := by
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
          Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
            rowQuadProd_eq_prod_mul θ σ₁ σ₂ τ₁ τ₂

/-- Weighted row-monomial expansion of
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$. -/
theorem denfgBethe2PartitionSumSq_eq_sum_weighted_rowQuadProd {n : ℕ}
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    (denfgBethe2PartitionSumSq θ : ℂ) =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
            ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
            ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
              ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
                if (∀ i j : Fin n,
                    hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                    hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
                then rowQuadProd θ σ₁ σ₂ τ₁ τ₂ else 0 := by
  classical
  rw [denfgBethe2PartitionSumSq_eq_double_sum]
  have hre : ((∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n, ∑ c : Fin n → Fin n → Bool,
        hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂)).re : ℂ) =
      ∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n, ∑ c : Fin n → Fin n → Bool,
        hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂) := by
    rw [← sum_hatNfgPartitionSum_mul_conj_eq]
    have him : (∑ c : Fin n → Fin n → Bool,
        hatNfgPartitionSum c θ * star (hatNfgPartitionSum c θ)).im = 0 := by
      rw [Complex.im_sum]; exact Finset.sum_eq_zero fun c _ => by simp [Complex.mul_conj]
    exact Complex.ext rfl him.symm
  push_cast; rw [hre]
  have havg : ((2 : ℂ)⁻¹) ^ (n ^ 2) * (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
        ∑ c : Fin n → Fin n → Bool, hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂)) =
      ∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n, hatConfigPairAvg θ x₁ x₂ := by
    simp_rw [hatConfigPairAvg_def, Finset.mul_sum]
  rw [havg]
  have hpair_eval : ∀ x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2, hatConfigPairAvg θ x₁ x₂ =
      if (∀ i j : Fin n, x₁ i j = (1, 0) ↔ x₂ i j = (1, 0)) then
        hatNfgGlobal (fun _ _ => false) θ x₁ * star (hatNfgGlobal (fun _ _ => false) θ x₂)
      else 0 := fun x₁ x₂ => by
    split_ifs with hsame
    · exact hatConfigPairAvg_eq_mul_conj_of_same_one_zero θ hsame
    · refine hatConfigPairAvg_eq_zero_of_one_zero_diff θ ?_
      push Not at hsame; obtain ⟨i, j, hij⟩ := hsame
      exact ⟨i, j, by by_cases h1 : x₁ i j = (1, 0) <;> simp_all⟩
  simp_rw [hpair_eval]; rw [sum_validHatConfigs_eq]
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
  have hinner : ∀ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
      (∑ x₂ ∈ validHatConfigs n,
        if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔ x₂ i j = (1, 0)) then
          hatNfgGlobal (fun _ _ => false) θ (hatConfigOfPermPair σ₁ σ₂ b₁) *
            star (hatNfgGlobal (fun _ _ => false) θ x₂)
        else 0) =
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
          ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
            if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
            then rowQuadProd θ σ₁ σ₂ τ₁ τ₂ else 0 := fun b₁ => by
    rw [sum_validHatConfigs_eq]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
    congr 1; refine Finset.sum_congr rfl fun b₂ _ => ?_
    split_ifs with hsame
    · rw [hatNfgGlobal_false_hatConfigOfPermPair, hatNfgGlobal_false_hatConfigOfPermPair]
      exact rowQuadProd_eq_prod_mul θ σ₁ σ₂ τ₁ τ₂
    · rfl
  simp_rw [hinner]; rw [Finset.sum_comm]
  have hswap2 :
      (∑ τ₁ : Equiv.Perm (Fin n), ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
        ∑ τ₂ : Equiv.Perm (Fin n), ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
          ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
            if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
            then rowQuadProd θ σ₁ σ₂ τ₁ τ₂ else 0) =
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
          ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
            ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
              if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                  hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
              then rowQuadProd θ σ₁ σ₂ τ₁ τ₂ else 0 :=
    Finset.sum_congr rfl fun _ _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap2, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### Row Moment Weight and Four-Permutation Compatibility -/

/-- Single-row fourth-moment weight of `(a, b, c, d)` corresponding to
$\mathbb{E}[\theta_{i,a}\theta_{i,b}\overline{\theta_{i,c}\theta_{i,d}}]$. -/
def rowMomentWeight {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) (a b c d : Fin n) : ℝ :=
  if a = b then
    if c = d then (if c = a then μ₂₂ else μ₂₀_sq) else 0
  else
    if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then μ₁₁_sq else 0

lemma rowMomentWeight_def {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) (a b c d : Fin n) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a b c d =
      if a = b then
        if c = d then (if c = a then μ₂₂ else μ₂₀_sq) else 0
      else
        if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then μ₁₁_sq else 0 := by rfl

@[simp]
lemma rowMomentWeight_self {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) (a : Fin n) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a a a a = μ₂₂ := by simp [rowMomentWeight_def]

lemma rowMomentWeight_diag_ne {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) {a c : Fin n} (hca : c ≠ a) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a a c c = μ₂₀_sq := by simp [rowMomentWeight_def, hca]

lemma rowMomentWeight_eq_zero_of_eq_ne {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) {a c d : Fin n}
    (hcd : c ≠ d) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a a c d = 0 := by simp [rowMomentWeight_def, hcd]

lemma rowMomentWeight_pair_left {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) {a b : Fin n} (hab : a ≠ b) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a b a b = μ₁₁_sq := by simp [rowMomentWeight_def, hab]

lemma rowMomentWeight_pair_right {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) {a b : Fin n} (hab : a ≠ b) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a b b a = μ₁₁_sq := by simp [rowMomentWeight_def, hab]

lemma rowMomentWeight_eq_zero_of_ne_not_pair {n : ℕ} (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ)
    {a b c d : Fin n} (hab : a ≠ b) (hnot : ¬ ((c = a ∧ d = b) ∨ (c = b ∧ d = a))) :
    rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq a b c d = 0 := by simp [rowMomentWeight_def, hab, hnot]

/-- Structural compatibility predicate for four permutations `(σ₁, σ₂, τ₁, τ₂)` yielding a
potentially nonzero row-moment product. -/
def RowQuadCompatible {n : ℕ} (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n,
    (σ₁ i ≠ σ₂ i → (τ₁ i = σ₁ i ∧ τ₂ i = σ₂ i) ∨ (τ₁ i = σ₂ i ∧ τ₂ i = σ₁ i)) ∧
    (σ₁ i = σ₂ i → τ₁ i = τ₂ i)

lemma rowQuadCompatible_def {n : ℕ} (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) :
    RowQuadCompatible σ₁ σ₂ τ₁ τ₂ ↔
      ∀ i : Fin n,
        (σ₁ i ≠ σ₂ i → (τ₁ i = σ₁ i ∧ τ₂ i = σ₂ i) ∨ (τ₁ i = σ₂ i ∧ τ₂ i = σ₁ i)) ∧
        (σ₁ i = σ₂ i → τ₁ i = τ₂ i) := by rfl

private lemma prod_rowMomentWeight_eq_zero_of_not_compatible {n : ℕ}
    (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) {σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)}
    (hnot : ¬ RowQuadCompatible σ₁ σ₂ τ₁ τ₂) :
    (∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_cases hσ : σ₁ i = σ₂ i
  · rw [hσ]
    exact rowMomentWeight_eq_zero_of_eq_ne μ₂₂ μ₁₁_sq μ₂₀_sq
      fun h => hi ⟨fun hne => absurd hσ hne, fun _ => h⟩
  · exact rowMomentWeight_eq_zero_of_ne_not_pair μ₂₂ μ₁₁_sq μ₂₀_sq hσ
      fun h => hi ⟨fun _ => h, fun heq => absurd heq hσ⟩

/-! ### Four-Permutation Decomposition via `matchingPermPairs` -/

private lemma mem_support_sigma_ne_left {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ₁ i ∈ (σ₁ * σ₂⁻¹).support ↔ σ₁ i ≠ σ₂ i := by
  rw [← Equiv.Perm.support_inv, Equiv.Perm.mem_support, ne_eq, ne_eq]
  refine not_congr ?_
  have h : (σ₁ * σ₂⁻¹)⁻¹ (σ₁ i) = σ₂ i := by simp
  rw [h]; exact eq_comm

private lemma mem_support_sigma_ne_right {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ₂ i ∈ (σ₁ * σ₂⁻¹).support ↔ σ₁ i ≠ σ₂ i := by
  rw [Equiv.Perm.mem_support, ne_eq, ne_eq]
  have h : (σ₁ * σ₂⁻¹) (σ₂ i) = σ₁ i := by simp
  rw [h]

private lemma sigma_ne_of_inv_mem_support' {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j ∈ (σ₁ * σ₂⁻¹).support) : σ₁ (σ₁⁻¹ j) ≠ σ₂ (σ₁⁻¹ j) :=
  (mem_support_sigma_ne_left σ₁ σ₂ (σ₁⁻¹ j)).mp (by simpa using hj)

private noncomputable def baseHatConfig {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Fin n → Fin n → Fin 2 × Fin 2 :=
  hatConfigOfPermPair σ₁ σ₂ (fun _ => false)

private lemma baseHatConfig_isValid {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsValidHatConfig (baseHatConfig σ₁ σ₂) :=
  hatConfigOfPermPair_isValid σ₁ σ₂ (fun _ => false)

private lemma baseHatConfig_matches {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    MatchesPermPair (baseHatConfig σ₁ σ₂) σ₁ σ₂ :=
  hatConfigOfPermPair_matchesPermPair σ₁ σ₂ (fun _ => false)

private noncomputable def liftCompatPair {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  (α.1 * Equiv.Perm.ofSubtype ρ, α.2 * Equiv.Perm.ofSubtype ρ)

private lemma liftCompatPair_mul_inv {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) :
    (liftCompatPair σ₁ σ₂ α ρ).1 * (liftCompatPair σ₁ σ₂ α ρ).2⁻¹ = α.1 * α.2⁻¹ := by
  dsimp only [liftCompatPair]; group

private lemma liftCompatPair_apply_ne {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) {i : Fin n} (hne : σ₁ i ≠ σ₂ i) :
    (liftCompatPair σ₁ σ₂ α ρ).1 i = α.1 i ∧ (liftCompatPair σ₁ σ₂ α ρ).2 i = α.2 i := by
  classical
  dsimp only [liftCompatPair, Equiv.Perm.mul_apply]
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ hne]; exact ⟨rfl, rfl⟩

private lemma liftCompatPair_apply_eq {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    {α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hα : α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) {i : Fin n} (heq : σ₁ i = σ₂ i) :
    (liftCompatPair σ₁ σ₂ α ρ).1 i = σ₁ (ρ ⟨i, heq⟩).1 ∧
    (liftCompatPair σ₁ σ₂ α ρ).2 i = σ₁ (ρ ⟨i, heq⟩).1 := by
  classical
  dsimp only [liftCompatPair, Equiv.Perm.mul_apply]
  rw [Equiv.Perm.ofSubtype_apply_coe ρ ⟨i, heq⟩]
  let k := (ρ ⟨i, heq⟩).1
  have hk11 : baseHatConfig σ₁ σ₂ k (σ₁ k) = (1, 1) :=
    ((matchesPermPair_def _ _ _).mp (baseHatConfig_matches σ₁ σ₂) k (σ₁ k)).2.mpr
      (Or.inl rfl) |> fun _ =>
      ((matchesPermPair_def _ _ _).mp (baseHatConfig_matches σ₁ σ₂) k (σ₁ k)).1.mpr
        ⟨rfl, (ρ ⟨i, heq⟩).2⟩
  have hm := ((matchesPermPair_def _ _ _).mp (mem_matchingPermPairs.mp hα) k (σ₁ k)).1.mp hk11
  exact ⟨hm.1.symm, hm.2.symm⟩

private lemma liftCompatPair_compatible {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    {α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hα : α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) :
    RowQuadCompatible σ₁ σ₂ (liftCompatPair σ₁ σ₂ α ρ).1 (liftCompatPair σ₁ σ₂ α ρ).2 := by
  rw [rowQuadCompatible_def]; intro i
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · obtain ⟨h1, h2⟩ := liftCompatPair_apply_ne σ₁ σ₂ α ρ hne
    have hm := (matchesPermPair_def (baseHatConfig σ₁ σ₂) α.1 α.2).mp (mem_matchingPermPairs.mp hα)
    have hσ := (matchesPermPair_def (baseHatConfig σ₁ σ₂) σ₁ σ₂).mp (baseHatConfig_matches σ₁ σ₂)
    have hαne : α.1 i ≠ α.2 i := fun he => hne (by
      have := (hσ i (α.1 i)).1.mp ((hm i (α.1 i)).1.mpr ⟨rfl, he⟩)
      exact this.1.symm.trans this.2)
    have hor1 : α.1 i = σ₁ i ∨ α.1 i = σ₂ i :=
      (hσ i (α.1 i)).2.mp ((hm i (α.1 i)).2.mpr (Or.inl rfl))
    have hor2 : α.2 i = σ₁ i ∨ α.2 i = σ₂ i :=
      (hσ i (α.2 i)).2.mp ((hm i (α.2 i)).2.mpr (Or.inr rfl))
    rw [h1, h2]
    rcases hor1 with h1' | h1' <;> rcases hor2 with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hαne
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exact absurd (h1'.trans h2'.symm) hαne
  · obtain ⟨h1, h2⟩ := liftCompatPair_apply_eq hα ρ heq; exact h1.trans h2.symm

private lemma liftCompatPair_injOn {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ∀ q₁ ∈ (matchingPermPairs (baseHatConfig σ₁ σ₂)) ×ˢ (Finset.univ : Finset _),
    ∀ q₂ ∈ (matchingPermPairs (baseHatConfig σ₁ σ₂)) ×ˢ (Finset.univ : Finset _),
      liftCompatPair σ₁ σ₂ q₁.1 q₁.2 = liftCompatPair σ₁ σ₂ q₂.1 q₂.2 → q₁ = q₂ := by
  classical
  rintro ⟨α₁, ρ₁⟩ h1 ⟨α₂, ρ₂⟩ h2 heq
  have ha1 : α₁ ∈ matchingPermPairs (baseHatConfig σ₁ σ₂) := (Finset.mem_product.mp h1).1
  have ha2 : α₂ ∈ matchingPermPairs (baseHatConfig σ₁ σ₂) := (Finset.mem_product.mp h2).1
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  have hρ : ρ₁ = ρ₂ := by
    ext ⟨i, hi⟩
    have hv := Equiv.Perm.ext_iff.mp hfst i
    rw [(liftCompatPair_apply_eq ha1 ρ₁ hi).1, (liftCompatPair_apply_eq ha2 ρ₂ hi).1] at hv
    exact congrArg Fin.val (σ₁.injective hv)
  subst hρ
  exact Prod.ext (Prod.ext (mul_right_cancel hfst) (mul_right_cancel hsnd)) rfl

private lemma liftCompatPair_surj {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    {τ₁ τ₂ : Equiv.Perm (Fin n)} (hcompat : RowQuadCompatible σ₁ σ₂ τ₁ τ₂) :
    ∃ α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂),
      ∃ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }, liftCompatPair σ₁ σ₂ α ρ = (τ₁, τ₂) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => σ₁ i ≠ σ₂ i
  have himage_σ : S.image σ₁ = (σ₁ * σ₂⁻¹).support := by
    ext j; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ (mem_support_sigma_ne_left σ₁ σ₂ i).mpr hi,
      fun hj => ⟨σ₁⁻¹ j, sigma_ne_of_inv_mem_support' σ₁ σ₂ hj, Equiv.apply_symm_apply σ₁ j⟩⟩
  have himage_τ : S.image τ₁ = (σ₁ * σ₂⁻¹).support := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hj
      have hne : σ₁ i ≠ σ₂ i := (Finset.mem_filter.mp hiS).2
      rcases (hcompat i).1 hne with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1 ▸ (mem_support_sigma_ne_left σ₁ σ₂ i).mpr hne
      · exact h1 ▸ (mem_support_sigma_ne_right σ₁ σ₂ i).mpr hne
    · rw [Finset.card_image_of_injective _ τ₁.injective, ← himage_σ,
        Finset.card_image_of_injective _ σ₁.injective]
  have hfix_map : ∀ i : Fin n, σ₁ i = σ₂ i → σ₁ (σ₁⁻¹ (τ₁ i)) = σ₂ (σ₁⁻¹ (τ₁ i)) := fun i heq => by
    have hnotS : i ∉ S := by simp [S, heq]
    have hnot_img : τ₁ i ∉ S.image τ₁ := fun h => by
      obtain ⟨k, hkS, hk_eq⟩ := Finset.mem_image.mp h
      exact hnotS (τ₁.injective hk_eq ▸ hkS)
    rw [himage_τ] at hnot_img; by_contra hne
    have hmem : σ₁ (σ₁⁻¹ (τ₁ i)) ∈ (σ₁ * σ₂⁻¹).support :=
      (mem_support_sigma_ne_left σ₁ σ₂ (σ₁⁻¹ (τ₁ i))).mpr hne
    rw [show σ₁ (σ₁⁻¹ (τ₁ i)) = τ₁ i from Equiv.apply_symm_apply σ₁ _] at hmem
    exact hnot_img hmem
  let ρ_fun : { i : Fin n // σ₁ i = σ₂ i } → { i : Fin n // σ₁ i = σ₂ i } :=
    fun x => ⟨σ₁⁻¹ (τ₁ x.1), hfix_map x.1 x.2⟩
  let ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i } := Equiv.ofBijective ρ_fun
    (Finite.injective_iff_bijective.mp fun x₁ x₂ h =>
      Subtype.ext (τ₁.injective (σ₁⁻¹.injective (congrArg Subtype.val h))))
  let r := Equiv.Perm.ofSubtype ρ
  let τ₁' := τ₁ * r⁻¹; let τ₂' := τ₂ * r⁻¹
  have hmatch : (τ₁', τ₂') ∈ matchingPermPairs (baseHatConfig σ₁ σ₂) := by
    rw [mem_matchingPermPairs, matchesPermPair_def]; intro i j
    have hm := (matchesPermPair_def _ _ _).mp (baseHatConfig_matches σ₁ σ₂) i j
    by_cases hne : σ₁ i ≠ σ₂ i
    · have hr : r⁻¹ i = i := r.symm_apply_eq.mpr (Equiv.Perm.ofSubtype_apply_of_not_mem ρ hne).symm
      have hτ₁ : τ₁' i = τ₁ i := by change τ₁ (r⁻¹ i) = τ₁ i; rw [hr]
      have hτ₂ : τ₂' i = τ₂ i := by change τ₂ (r⁻¹ i) = τ₂ i; rw [hr]
      rw [hτ₁, hτ₂]
      rcases (hcompat i).1 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨hm.1.trans ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩, hm.2⟩
      · exact ⟨hm.1.trans ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩, hm.2.trans or_comm⟩
    · push Not at hne
      have hr : r⁻¹ i = (ρ⁻¹ ⟨i, hne⟩).1 := by
        rw [show r⁻¹ = Equiv.Perm.ofSubtype ρ⁻¹ from (Equiv.Perm.ofSubtype.map_inv ρ).symm]
        exact Equiv.Perm.ofSubtype_apply_coe ρ⁻¹ ⟨i, hne⟩
      let k := ρ⁻¹ ⟨i, hne⟩
      have hτ₁_k : τ₁ k.1 = σ₁ i := by
        have hk : (ρ k).1 = σ₁⁻¹ (τ₁ k.1) := rfl
        have hk_eq : (ρ k).1 = i := congrArg Subtype.val (Equiv.apply_symm_apply ρ ⟨i, hne⟩)
        calc τ₁ k.1 = σ₁ (σ₁⁻¹ (τ₁ k.1)) := (Equiv.apply_symm_apply σ₁ _).symm
          _ = σ₁ (ρ k).1 := by rw [← hk]
          _ = σ₁ i := by rw [hk_eq]
      have hτ₁ : τ₁' i = σ₁ i := by change τ₁ (r⁻¹ i) = σ₁ i; rw [hr]; exact hτ₁_k
      have hτ₂ : τ₂' i = σ₂ i := by
        change τ₂ (r⁻¹ i) = σ₂ i; rw [hr]
        exact ((hcompat k.1).2 k.2).symm.trans (hτ₁_k.trans hne)
      rw [hτ₁, hτ₂]; exact hm
  exact ⟨(τ₁', τ₂'), hmatch, ρ, Prod.ext (inv_mul_cancel_right τ₁ r) (inv_mul_cancel_right τ₂ r)⟩

private lemma matchesPermPair_trans {n : ℕ} {x y : Fin n → Fin n → Fin 2 × Fin 2}
    {σ₁ σ₂ α₁ α₂ : Equiv.Perm (Fin n)} (hxσ : MatchesPermPair x σ₁ σ₂)
    (hxα : MatchesPermPair x α₁ α₂) (hyα : MatchesPermPair y α₁ α₂) :
    MatchesPermPair y σ₁ σ₂ := by
  rw [matchesPermPair_def] at *; intro i j
  exact ⟨(hyα i j).1.trans ((hxα i j).1.symm.trans (hxσ i j).1),
    (hyα i j).2.trans ((hxα i j).2.symm.trans (hxσ i j).2)⟩

private lemma eq_of_same_one_zero_of_matchesPermPair {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {y₁ y₂ : Fin n → Fin n → Fin 2 × Fin 2}
    (hy₁ : IsValidHatConfig y₁) (hy₂ : IsValidHatConfig y₂)
    (hm₁ : MatchesPermPair y₁ σ₁ σ₂) (hm₂ : MatchesPermPair y₂ σ₁ σ₂)
    (hsame : ∀ i j : Fin n, y₁ i j = (1, 0) ↔ y₂ i j = (1, 0)) : y₁ = y₂ := by
  funext i j
  have h11 : y₁ i j = (1, 1) ↔ y₂ i j = (1, 1) :=
    ((matchesPermPair_def _ _ _).mp hm₁ i j).1.trans
      ((matchesPermPair_def _ _ _).mp hm₂ i j).1.symm
  have hnz : y₁ i j ≠ (0, 0) ↔ y₂ i j ≠ (0, 0) :=
    ((matchesPermPair_def _ _ _).mp hm₁ i j).2.trans
      ((matchesPermPair_def _ _ _).mp hm₂ i j).2.symm
  have h10 := hsame i j
  have hfour : ∀ (y : Fin n → Fin n → Fin 2 × Fin 2), IsValidHatConfig y →
      y i j = (1, 1) ∨ y i j = (0, 0) ∨ y i j = (0, 1) ∨ y i j = (1, 0) := fun y hy => by
    rcases (isValidVertexProfile_iff (y i)).mp (hy.left_vertex_cases i) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h j with h' | h' <;> simp [h']
  rcases hfour y₁ hy₁ with h | h | h | h <;> rcases hfour y₂ hy₂ with g | g | g | g <;>
    simp_all

private lemma hatConfigOfPermPair_ne_one_zero_of_eq {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) {i j : Fin n} (heq : σ₁ i = σ₂ i) :
    hatConfigOfPermPair σ₁ σ₂ b i j ≠ (1, 0) := by
  by_cases hj : j = σ₁ i
  · rw [hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b hj (hj.trans heq)]; decide
  · rw [hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b hj (heq ▸ hj)]; decide

private lemma sum_sameOneZero_card_of_liftCompatPair {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hα : α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) :
    (∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
      ∑ b₂ : ((liftCompatPair σ₁ σ₂ α ρ).1 *
          (liftCompatPair σ₁ σ₂ α ρ).2⁻¹).cycleFactorsFinset → Bool,
        if (∀ i j : Fin n,
            hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
            hatConfigOfPermPair (liftCompatPair σ₁ σ₂ α ρ).1 (liftCompatPair σ₁ σ₂ α ρ).2
              b₂ i j = (1, 0))
        then (1 : ℝ) else 0) =
      (2 : ℝ) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹) := by
  classical
  let τ₁ := (liftCompatPair σ₁ σ₂ α ρ).1; let τ₂ := (liftCompatPair σ₁ σ₂ α ρ).2
  have hmul : τ₁ * τ₂⁻¹ = α.1 * α.2⁻¹ := liftCompatPair_mul_inv σ₁ σ₂ α ρ
  let castB : ((τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool) →
      ((α.1 * α.2⁻¹).cycleFactorsFinset → Bool) := fun b₂ x => b₂ ⟨x.1, hmul.symm ▸ x.2⟩
  have hsame_shift : ∀ b₂ i j,
      (hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0) ↔
       hatConfigOfPermPair α.1 α.2 (castB b₂) i j = (1, 0)) := fun b₂ i j => by
    have hm := (matchesPermPair_def _ _ _).mp (mem_matchingPermPairs.mp hα)
    have hσm := (matchesPermPair_def _ _ _).mp (baseHatConfig_matches σ₁ σ₂)
    by_cases hσ : σ₁ i = σ₂ i
    · have hτ : τ₁ i = τ₂ i := by
        obtain ⟨h1, h2⟩ := liftCompatPair_apply_eq hα ρ hσ; exact h1.trans h2.symm
      have hαeq : α.1 i = α.2 i := by
        have ha := (hm i (σ₁ i)).1.mp ((hσm i (σ₁ i)).1.mpr ⟨rfl, hσ⟩)
        exact ha.1.symm.trans ha.2
      exact ⟨fun h => absurd h (hatConfigOfPermPair_ne_one_zero_of_eq τ₁ τ₂ b₂ hτ),
        fun h => absurd h (hatConfigOfPermPair_ne_one_zero_of_eq α.1 α.2 (castB b₂) hαeq)⟩
    · have hpair := liftCompatPair_apply_ne σ₁ σ₂ α ρ hσ
      have hαne : α.1 i ≠ α.2 i := fun he => hσ (by
        have := (hσm i (α.1 i)).1.mp ((hm i (α.1 i)).1.mpr ⟨rfl, he⟩)
        exact this.1.symm.trans this.2)
      have hτne : τ₁ i ≠ τ₂ i := by rw [hpair.1, hpair.2]; exact hαne
      by_cases hj : j = α.1 i ∨ j = α.2 i
      · have hj' : j = τ₁ i ∨ j = τ₂ i := by rw [hpair.1, hpair.2]; exact hj
        rw [hatConfigOfPermPair_apply_of_ne τ₁ τ₂ b₂ hτne hj',
          hatConfigOfPermPair_apply_of_ne α.1 α.2 (castB b₂) hαne hj]
        let hm1 := cycleOf_mem_cycleFactorsFinset_of_sigma_ne τ₁ τ₂ hτne hj'
        let hm2 := cycleOf_mem_cycleFactorsFinset_of_sigma_ne α.1 α.2 hαne hj
        have hce : (⟨(τ₁ * τ₂⁻¹).cycleOf j, hm1⟩ : (τ₁ * τ₂⁻¹).cycleFactorsFinset) =
            ⟨(α.1 * α.2⁻¹).cycleOf j, hmul.symm ▸ hm2⟩ :=
          Subtype.ext (congrArg (fun π => Equiv.Perm.cycleOf π j) hmul)
        have hval : b₂ ⟨(τ₁ * τ₂⁻¹).cycleOf j, hm1⟩ =
            castB b₂ ⟨(α.1 * α.2⁻¹).cycleOf j, hm2⟩ := by
          dsimp only [castB]; rw [← hce]
        rw [hval]
      · have hj' : ¬ (j = τ₁ i ∨ j = τ₂ i) := by rw [hpair.1, hpair.2]; exact hj
        push Not at hj hj'
        rw [hatConfigOfPermPair_apply_eq_zero_zero τ₁ τ₂ b₂ hj'.1 hj'.2,
          hatConfigOfPermPair_apply_eq_zero_zero α.1 α.2 (castB b₂) hj.1 hj.2]
  change (∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
      ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
        if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
            hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0)) then (1 : ℝ) else 0) =
    (2 : ℝ) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)
  rw [Finset.sum_comm]
  have hinner : ∀ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
      (∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
        if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
            hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0)) then (1 : ℝ) else 0) = 1 := fun b₂ => by
    let y₂ := hatConfigOfPermPair α.1 α.2 (castB b₂)
    have hy₂_val : IsValidHatConfig y₂ := hatConfigOfPermPair_isValid α.1 α.2 (castB b₂)
    have hy₂_match : MatchesPermPair y₂ σ₁ σ₂ :=
      matchesPermPair_trans (baseHatConfig_matches σ₁ σ₂) (mem_matchingPermPairs.mp hα)
        (hatConfigOfPermPair_matchesPermPair α.1 α.2 (castB b₂))
    obtain ⟨b₁_uniq, hb₁_eq, hb₁_uniq⟩ :=
      existsUnique_coloring_of_matchesPermPair hy₂_val hy₂_match
    have hiff : ∀ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
        (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
            hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0)) ↔ b₁ = b₁_uniq := fun b₁ => by
      constructor
      · intro h
        have hsame : ∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔ y₂ i j = (1, 0) :=
          fun i j => (h i j).trans (hsame_shift b₂ i j)
        exact hb₁_uniq b₁ (eq_of_same_one_zero_of_matchesPermPair
          (hatConfigOfPermPair_isValid σ₁ σ₂ b₁) hy₂_val
          (hatConfigOfPermPair_matchesPermPair σ₁ σ₂ b₁) hy₂_match hsame)
      · rintro rfl i j
        rw [congrFun (congrFun hb₁_eq i) j]
        exact (hsame_shift b₂ i j).symm
    have hcong :
        (∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
          if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
              hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0)) then (1 : ℝ) else 0) =
        ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
          if b₁ = b₁_uniq then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun b₁ _ => by simp only [hiff b₁]
    rw [hcong, Finset.sum_ite_eq']; simp
  have hcnt : nontrivialCycleCount (τ₁ * τ₂⁻¹) = nontrivialCycleCount (σ₁ * σ₂⁻¹) := by
    rw [hmul, nontrivialCycleCount_eq_numCyclesOfValidConfig (baseHatConfig_isValid σ₁ σ₂)
        (mem_matchingPermPairs.mp hα),
      ← nontrivialCycleCount_eq_numCyclesOfValidConfig (baseHatConfig_isValid σ₁ σ₂)
        (baseHatConfig_matches σ₁ σ₂)]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, ← nontrivialCycleCount_eq_card_cycleFactorsFinset, hcnt, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Cycle-Index Collapse Identities -/

private lemma prod_rowMomentWeight_liftCompatPair {n : ℕ}
    (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    {α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hα : α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂))
    (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }) :
    (∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i)
      ((liftCompatPair σ₁ σ₂ α ρ).1 i) ((liftCompatPair σ₁ σ₂ α ρ).2 i)) =
      μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
        (μ₂₂ ^ (Finset.univ.filter fun j : { i : Fin n // σ₁ i = σ₂ i } => ρ j = j).card *
         μ₂₀_sq ^ (Finset.univ.filter fun j : { i : Fin n // σ₁ i = σ₂ i } => ρ j ≠ j).card) := by
  classical
  let τ₁ := (liftCompatPair σ₁ σ₂ α ρ).1; let τ₂ := (liftCompatPair σ₁ σ₂ α ρ).2
  let S : Finset (Fin n) := Finset.univ.filter fun i => σ₁ i ≠ σ₂ i
  have hsplit :
      (∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      (∏ i ∈ S, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) *
      (∏ i ∈ Sᶜ, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) :=
    (Finset.prod_mul_prod_compl S _).symm
  have hS_prod :
      (∏ i ∈ S, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) := by
    have hterm : ∀ i ∈ S,
        rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) = μ₁₁_sq := fun i hi => by
      have hne : σ₁ i ≠ σ₂ i := (Finset.mem_filter.mp hi).2
      rcases (liftCompatPair_compatible hα ρ i).1 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact rowMomentWeight_pair_left μ₂₂ μ₁₁_sq μ₂₀_sq hne
      · exact rowMomentWeight_pair_right μ₂₂ μ₁₁_sq μ₂₀_sq hne
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    congr 1
    have hcard_eq : S.card = (σ₁ * σ₂⁻¹).support.card :=
      Finset.card_bij (fun i _ => σ₁ i)
        (fun i hi => (mem_support_sigma_ne_left σ₁ σ₂ i).mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => σ₁.injective h)
        (fun j hj => ⟨σ₁⁻¹ j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, sigma_ne_of_inv_mem_support' σ₁ σ₂ hj⟩,
          Equiv.apply_symm_apply σ₁ j⟩)
    have hc1 : cycleCount 1 (σ₁ * σ₂⁻¹) = n - (σ₁ * σ₂⁻¹).support.card := by
      rw [cycleCount_one]
      have hcompl : (Finset.univ.filter fun k : Fin n => (σ₁ * σ₂⁻¹) k = k) =
          (σ₁ * σ₂⁻¹).supportᶜ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
          Equiv.Perm.mem_support, not_not]
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
    have hle : (σ₁ * σ₂⁻¹).support.card ≤ n := by simpa using (σ₁ * σ₂⁻¹).support.card_le_univ
    rw [hcard_eq, hc1]; omega
  have hSc_prod :
      (∏ i ∈ Sᶜ, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      μ₂₂ ^ (Finset.univ.filter fun j : { i : Fin n // σ₁ i = σ₂ i } => ρ j = j).card *
        μ₂₀_sq ^ (Finset.univ.filter fun j : { i : Fin n // σ₁ i = σ₂ i } => ρ j ≠ j).card := by
    have hbij :
        (∏ i ∈ Sᶜ, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
        ∏ j : { i : Fin n // σ₁ i = σ₂ i }, if ρ j = j then μ₂₂ else μ₂₀_sq := by
      symm
      refine Finset.prod_bij (fun j _ => j.1)
        (fun j _ => by simp [S, j.2]) (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, by simpa [S] using hi⟩, Finset.mem_univ _, rfl⟩) (fun j _ => ?_)
      have hpair := liftCompatPair_apply_eq hα ρ j.2
      change (if ρ j = j then μ₂₂ else μ₂₀_sq) =
        rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ j.1) (σ₂ j.1) (τ₁ j.1) (τ₂ j.1)
      rw [hpair.1, hpair.2, j.2]
      by_cases hρ : ρ j = j
      · simp only [hρ, ↓reduceIte]; rw [← j.2, rowMomentWeight_self]
      · have hval : (ρ j).1 ≠ j.1 := fun h => hρ (Subtype.ext h)
        have hne : σ₁ (ρ ⟨j.1, j.2⟩).1 ≠ σ₂ j.1 :=
          fun h => hval (σ₁.injective (h.trans j.2.symm))
        simp only [hρ, ↓reduceIte]; exact (rowMomentWeight_diag_ne μ₂₂ μ₁₁_sq μ₂₀_sq hne).symm
    rw [hbij, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  rw [hsplit, hS_prod, hSc_prod]

private lemma sum_perm_four_split_cycles {n : ℕ}
    (μ₂₂ μ₁₁_sq μ₂₀_sq m : ℝ)
    (W : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ)
    (hW : ∀ (σ₁ σ₂ : Equiv.Perm (Fin n)) {α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
        (_ : α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂))
        (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }),
        W σ₁ σ₂ (liftCompatPair σ₁ σ₂ α ρ).1 (liftCompatPair σ₁ σ₂ α ρ).2 =
          (m / 2) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) :
    (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        W σ₁ σ₂ τ₁ τ₂ *
          ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      (n.factorial : ℝ) *
        ∑ σ : Equiv.Perm (Fin n),
          m ^ nontrivialCycleCount σ * μ₁₁_sq ^ (n - cycleCount 1 σ) *
            ∑ ρ : Equiv.Perm { j : Fin n // σ j = j },
              μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
                μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card := by
  classical
  have hinner_σ : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      (∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        W σ₁ σ₂ τ₁ τ₂ *
          ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      m ^ nontrivialCycleCount (σ₁ * σ₂⁻¹) * μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
        ∑ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i },
          μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
            μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card := fun σ₁ σ₂ => by
    let compat : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun p => RowQuadCompatible σ₁ σ₂ p.1 p.2
    have hpair :
        (∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          W σ₁ σ₂ τ₁ τ₂ *
            ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
        ∑ p ∈ compat,
          W σ₁ σ₂ p.1 p.2 *
            ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (p.1 i) (p.2 i) := by
      rw [← Fintype.sum_prod_type']; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      rw [prod_rowMomentWeight_eq_zero_of_not_compatible μ₂₂ μ₁₁_sq μ₂₀_sq
        (by simpa [compat] using hp), mul_zero]
    rw [hpair]
    have hbij :
        (∑ p ∈ compat,
          W σ₁ σ₂ p.1 p.2 *
            ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (p.1 i) (p.2 i)) =
        ∑ α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂),
          ∑ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i },
            ((m / 2) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
              μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
              (μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
               μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun q _ => liftCompatPair σ₁ σ₂ q.1 q.2)
        (fun q hq => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, liftCompatPair_compatible (Finset.mem_product.mp hq).1 q.2⟩)
        (liftCompatPair_injOn σ₁ σ₂)
        (fun p hp => by
          obtain ⟨α, hα, ρ, hlift⟩ := liftCompatPair_surj σ₁ σ₂ (Finset.mem_filter.mp hp).2
          exact ⟨(α, ρ), Finset.mem_product.mpr ⟨hα, Finset.mem_univ _⟩, hlift⟩)
        (fun q hq => by
          have hα := (Finset.mem_product.mp hq).1
          rw [hW σ₁ σ₂ hα q.2, prod_rowMomentWeight_liftCompatPair μ₂₂ μ₁₁_sq μ₂₀_sq hα q.2,
            mul_assoc])
    rw [hbij]
    have hpull :
        (∑ _α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂),
          ∑ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i },
            ((m / 2) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
              μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
              (μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
               μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card)) =
        ((matchingPermPairs (baseHatConfig σ₁ σ₂)).card : ℝ) *
          ((m / 2) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
            μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
              ∑ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i },
                μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
                  μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card := by
      simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hpull, card_matchingPermPairs (baseHatConfig_isValid σ₁ σ₂),
      ← nontrivialCycleCount_eq_numCyclesOfValidConfig (baseHatConfig_isValid σ₁ σ₂)
        (baseHatConfig_matches σ₁ σ₂)]
    push_cast
    rw [← mul_pow, show (2 : ℝ) * (m / 2) = m by ring]
  simp_rw [hinner_σ]
  rw [Finset.sum_comm]
  have hshift : ∀ σ₂ : Equiv.Perm (Fin n),
      (∑ σ₁ : Equiv.Perm (Fin n),
        m ^ nontrivialCycleCount (σ₁ * σ₂⁻¹) * μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
          ∑ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i },
            μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
              μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card) =
      ∑ σ : Equiv.Perm (Fin n),
        m ^ nontrivialCycleCount σ * μ₁₁_sq ^ (n - cycleCount 1 σ) *
          ∑ ρ : Equiv.Perm { j : Fin n // σ j = j },
            μ₂₂ ^ (Finset.univ.filter fun j => ρ j = j).card *
              μ₂₀_sq ^ (Finset.univ.filter fun j => ρ j ≠ j).card := fun σ₂ => by
    refine Fintype.sum_equiv (Equiv.mulRight σ₂⁻¹) _ _ fun σ₁ => ?_
    change m ^ nontrivialCycleCount (σ₁ * σ₂⁻¹) * μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
        (∑ ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }, _) =
      m ^ nontrivialCycleCount (σ₁ * σ₂⁻¹) * μ₁₁_sq ^ (n - cycleCount 1 (σ₁ * σ₂⁻¹)) *
        (∑ ρ' : Equiv.Perm { j : Fin n // (σ₁ * σ₂⁻¹) j = j }, _)
    congr 1
    let e : { i : Fin n // σ₁ i = σ₂ i } ≃ { j : Fin n // (σ₁ * σ₂⁻¹) j = j } :=
      { toFun := fun x => ⟨σ₂ x.1, by simpa using x.2⟩
        invFun := fun y => ⟨σ₂⁻¹ y.1, by simpa using y.2⟩
        left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ₂ x.1)
        right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ₂ y.1) }
    refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun ρ => ?_
    have heq : ∀ x, e.permCongr ρ (e x) = e x ↔ ρ x = x := fun x => by
      rw [Equiv.permCongr_apply, e.symm_apply_apply]; exact e.injective.eq_iff
    have hcard : ∀ (p : { i : Fin n // σ₁ i = σ₂ i } → Prop) [DecidablePred p]
        (q : { j : Fin n // (σ₁ * σ₂⁻¹) j = j } → Prop) [DecidablePred q],
        (∀ x, q (e x) ↔ p x) →
        (Finset.univ.filter p).card = (Finset.univ.filter q).card := fun p _ q _ hpq =>
      Finset.card_bij (fun x _ => e x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hpq x).mpr (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun y hy => ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hpq (e.symm y)).mp (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)⟩,
          e.apply_symm_apply y⟩)
    change μ₂₂ ^ (Finset.univ.filter fun x => ρ x = x).card *
        μ₂₀_sq ^ (Finset.univ.filter fun x => ρ x ≠ x).card =
      μ₂₂ ^ (Finset.univ.filter fun y => e.permCongr ρ y = y).card *
        μ₂₀_sq ^ (Finset.univ.filter fun y => e.permCongr ρ y ≠ y).card
    rw [hcard (fun x => ρ x = x) (fun y => e.permCongr ρ y = y) heq,
      hcard (fun x => ρ x ≠ x) (fun y => e.permCongr ρ y ≠ y) fun x => (heq x).not]
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma prod_cycleType_eq_prod_cycleFactorsFinset {n : ℕ} (τ : Equiv.Perm (Fin n))
    (a : ℝ) (g : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 1 n, (if k = 1 then a else g k) ^ cycleCount k τ) =
      a ^ cycleCount 1 τ * ∏ γ ∈ τ.cycleFactorsFinset, g γ.support.card := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hc1 : cycleCount 1 τ = 0 := by rw [cycleCount_one]; simp
    have hcf : τ.cycleFactorsFinset = ∅ :=
      Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mpr (Subsingleton.elim τ 1)
    simp [hc1, hcf]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    congr 1
    have hIcc : (∏ k ∈ Finset.Icc 2 n, (if k = 1 then a else g k) ^ cycleCount k τ) =
        ∏ k ∈ Finset.Icc 2 n, g k ^ τ.cycleType.count k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hk1), cycleCount_of_ne_one hk1]
    rw [hIcc]
    have hmaps : ∀ γ ∈ τ.cycleFactorsFinset, γ.support.card ∈ Finset.Icc 2 n := fun γ hγ => by
      have hmem : γ.support.card ∈ τ.cycleType := by
        rw [Equiv.Perm.cycleType_def]; exact Multiset.mem_map.mpr ⟨γ, hγ, rfl⟩
      refine Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hmem, ?_⟩
      simpa using γ.support.card_le_univ
    rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun γ => g γ.support.card)]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hconst : ∀ γ ∈ τ.cycleFactorsFinset.filter (fun γ => γ.support.card = k),
        g γ.support.card = g k := fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [Equiv.Perm.cycleType_def, Multiset.count_map]
    simp only [Function.comp_apply]
    rw [show Multiset.filter (fun a : Equiv.Perm (Fin n) => k = a.support.card)
          τ.cycleFactorsFinset.val =
        (τ.cycleFactorsFinset.filter fun γ => γ.support.card = k).val from by
      rw [Finset.filter_val]; congr 1; ext γ; exact eq_comm]
    rfl

private noncomputable def subsetCycleProd {n : ℕ} (τ : Equiv.Perm (Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (hS : S ⊆ τ.cycleFactorsFinset) : Equiv.Perm (Fin n) :=
  S.noncommProd id
    (Set.Pairwise.mono (Finset.coe_subset.mpr hS)
      (Equiv.Perm.cycleFactorsFinset_mem_commute (f := τ)))

private lemma subsetCycleProd_cycleFactorsFinset {n : ℕ} (τ : Equiv.Perm (Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (hS : S ⊆ τ.cycleFactorsFinset) :
    (subsetCycleProd τ S hS).cycleFactorsFinset = S :=
  Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
    ⟨fun _γ hγ => (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hS hγ)).1,
      Set.Pairwise.mono (Finset.coe_subset.mpr hS)
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ),
      rfl⟩

private lemma subsetCycleProd_disjoint {n : ℕ} (τ : Equiv.Perm (Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (hS : S ⊆ τ.cycleFactorsFinset) :
    (subsetCycleProd τ S hS).Disjoint
      (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset) := by
  rw [Equiv.Perm.disjoint_iff_disjoint_support]
  dsimp only [subsetCycleProd]
  rw [Equiv.Perm.support_noncommProd (k := id)
      (Set.Pairwise.mono (Finset.coe_subset.mpr hS)
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ)),
    Equiv.Perm.support_noncommProd (k := id)
      (Set.Pairwise.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ)),
    Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨γ₁, hγ1, hxγ1⟩ := Finset.mem_biUnion.mp hx1
  obtain ⟨γ₂, hγ2, hxγ2⟩ := Finset.mem_biUnion.mp hx2
  have hne : γ₁ ≠ γ₂ := fun h => (Finset.mem_sdiff.mp hγ2).2 (h ▸ hγ1)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ (hS hγ1)
    (Finset.mem_sdiff.mp hγ2).1 hne
  rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left] at hdisj
  exact hdisj hxγ1 hxγ2

private lemma subsetCycleProd_mul_sdiff {n : ℕ} (τ : Equiv.Perm (Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (hS : S ⊆ τ.cycleFactorsFinset) :
    subsetCycleProd τ S hS *
      subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset = τ := by
  apply Equiv.Perm.cycleFactorsFinset_injective
  rw [(subsetCycleProd_disjoint τ S hS).cycleFactorsFinset_mul_eq_union,
    subsetCycleProd_cycleFactorsFinset, subsetCycleProd_cycleFactorsFinset,
    Finset.union_sdiff_of_subset hS]

private lemma subsetCycleProd_pres {n : ℕ} (τ : Equiv.Perm (Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (hS : S ⊆ τ.cycleFactorsFinset) :
    (∀ x : Fin n,
      (subsetCycleProd τ S hS)
          ((subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset) x) =
        (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset) x ↔
      (subsetCycleProd τ S hS) x = x) ∧
    (∀ x : Fin n,
      (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset) x ≠ x →
        (subsetCycleProd τ S hS) x = x) := by
  have hd := subsetCycleProd_disjoint τ S hS
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · have hc := congrArg (fun p : Equiv.Perm (Fin n) => p x) hd.commute.eq
    change (subsetCycleProd τ S hS)
        ((subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset) x) =
      (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset)
        ((subsetCycleProd τ S hS) x) at hc
    rw [hc]
    exact (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset).injective.eq_iff
  · rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_right] at hd
    by_contra hbad; exact hd (Equiv.Perm.mem_support.mpr hx) (Equiv.Perm.mem_support.mpr hbad)

private lemma perm_disjoint_ofSubtype {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ρ : Equiv.Perm { j : Fin n // σ j = j }) : σ.Disjoint (Equiv.Perm.ofSubtype ρ) := by
  rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
  intro x hxσ hxρ; rw [Equiv.Perm.mem_support] at hxσ hxρ
  exact hxρ (Equiv.Perm.ofSubtype_apply_of_not_mem ρ hxσ)

private noncomputable def splitPermEquiv (n : ℕ) :
    (Σ τ : Equiv.Perm (Fin n), { S : Finset (Equiv.Perm (Fin n)) // S ⊆ τ.cycleFactorsFinset }) ≃
      Σ σ : Equiv.Perm (Fin n), Equiv.Perm { j : Fin n // σ j = j } :=
  let toT₂ : (Σ τ : Equiv.Perm (Fin n),
        { S : Finset (Equiv.Perm (Fin n)) // S ⊆ τ.cycleFactorsFinset }) →
      Σ σ : Equiv.Perm (Fin n), Equiv.Perm { j : Fin n // σ j = j } := fun ⟨τ, ⟨S, hS⟩⟩ =>
    ⟨subsetCycleProd τ S hS,
      Equiv.Perm.subtypePerm (p := fun j : Fin n => subsetCycleProd τ S hS j = j)
        (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset)
        (subsetCycleProd_pres τ S hS).1⟩
  let toT₁ : (Σ σ : Equiv.Perm (Fin n), Equiv.Perm { j : Fin n // σ j = j }) →
      Σ τ : Equiv.Perm (Fin n),
        { S : Finset (Equiv.Perm (Fin n)) // S ⊆ τ.cycleFactorsFinset } := fun ⟨σ, ρ⟩ =>
    ⟨σ * Equiv.Perm.ofSubtype ρ,
      ⟨σ.cycleFactorsFinset,
        (perm_disjoint_ofSubtype σ ρ).cycleFactorsFinset_mul_eq_union ▸ Finset.subset_union_left⟩⟩
  { toFun := toT₂
    invFun := toT₁
    left_inv := fun ⟨τ, ⟨S, hS⟩⟩ => by
      dsimp only [toT₁, toT₂]
      have hof : Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm
          (p := fun j : Fin n => subsetCycleProd τ S hS j = j)
          (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset)
          (subsetCycleProd_pres τ S hS).1) =
          subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset :=
        Equiv.Perm.ofSubtype_subtypePerm (subsetCycleProd_pres τ S hS).1
          (subsetCycleProd_pres τ S hS).2
      have hτ_eq : subsetCycleProd τ S hS * Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm
          (p := fun j : Fin n => subsetCycleProd τ S hS j = j)
          (subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset)
          (subsetCycleProd_pres τ S hS).1) = τ := by
        rw [hof]; exact subsetCycleProd_mul_sdiff τ S hS
      refine Sigma.ext hτ_eq ?_; dsimp only
      refine (Subtype.heq_iff_coe_eq (fun S' => by rw [hτ_eq])).mpr ?_
      exact subsetCycleProd_cycleFactorsFinset τ S hS
    right_inv := fun ⟨σ, ρ⟩ => by
      dsimp only [toT₂, toT₁]
      have hdisj := perm_disjoint_ofSubtype σ ρ
      have hσ_eq : subsetCycleProd (σ * Equiv.Perm.ofSubtype ρ) σ.cycleFactorsFinset
          (hdisj.cycleFactorsFinset_mul_eq_union ▸ Finset.subset_union_left) = σ := by
        dsimp only [subsetCycleProd]; exact Equiv.Perm.cycleFactorsFinset_noncommProd σ
      have hρ_eq : subsetCycleProd (σ * Equiv.Perm.ofSubtype ρ)
          ((σ * Equiv.Perm.ofSubtype ρ).cycleFactorsFinset \ σ.cycleFactorsFinset)
          Finset.sdiff_subset = Equiv.Perm.ofSubtype ρ := by
        apply Equiv.Perm.cycleFactorsFinset_injective
        rw [subsetCycleProd_cycleFactorsFinset, hdisj.cycleFactorsFinset_mul_eq_union,
          Finset.union_sdiff_cancel_left hdisj.disjoint_cycleFactorsFinset]
      refine Sigma.ext hσ_eq ?_; dsimp only
      have hsub : ∀ (σ' : Equiv.Perm (Fin n)) (h : σ' = σ)
          (r : Equiv.Perm (Fin n)) (hr : r = Equiv.Perm.ofSubtype ρ)
          (hp : ∀ x : Fin n, σ' (r x) = r x ↔ σ' x = x),
          HEq (Equiv.Perm.subtypePerm (p := fun j => σ' j = j) r hp) ρ := by
        intro σ' h r hr hp; subst h; subst hr; exact heq_of_eq (Equiv.Perm.subtypePerm_ofSubtype ρ)
      exact hsub _ hσ_eq _ hρ_eq _ }

private lemma splitPermEquiv_weight (n : ℕ) (a b m c : ℝ)
    (q : Σ τ : Equiv.Perm (Fin n),
      { S : Finset (Equiv.Perm (Fin n)) // S ⊆ τ.cycleFactorsFinset }) :
    (m ^ nontrivialCycleCount (splitPermEquiv n q).1 *
      b ^ (n - cycleCount 1 (splitPermEquiv n q).1) *
      (a ^ (Finset.univ.filter fun j => (splitPermEquiv n q).2 j = j).card *
       c ^ (Finset.univ.filter fun j => (splitPermEquiv n q).2 j ≠ j).card)) =
    a ^ cycleCount 1 q.1 *
      ((∏ γ ∈ q.2.1, m * b ^ γ.support.card) *
       ∏ γ ∈ q.1.cycleFactorsFinset \ q.2.1, c ^ γ.support.card) := by
  classical
  rcases q with ⟨τ, ⟨S, hS⟩⟩
  let σ := subsetCycleProd τ S hS
  let rhoTilde := subsetCycleProd τ (τ.cycleFactorsFinset \ S) Finset.sdiff_subset
  let ρ : Equiv.Perm { j : Fin n // σ j = j } :=
    Equiv.Perm.subtypePerm (p := fun j : Fin n => σ j = j) rhoTilde (subsetCycleProd_pres τ S hS).1
  change m ^ nontrivialCycleCount σ * b ^ (n - cycleCount 1 σ) *
      (a ^ (Finset.univ.filter fun j => ρ j = j).card *
       c ^ (Finset.univ.filter fun j => ρ j ≠ j).card) =
    a ^ cycleCount 1 τ *
      ((∏ γ ∈ S, m * b ^ γ.support.card) * ∏ γ ∈ τ.cycleFactorsFinset \ S, c ^ γ.support.card)
  have hcnt : nontrivialCycleCount σ = S.card := by
    rw [nontrivialCycleCount_eq_card_cycleFactorsFinset, subsetCycleProd_cycleFactorsFinset]
  have hdisj_S := Set.Pairwise.mono (Finset.coe_subset.mpr hS)
    (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ)
  have hdisj_Sc := Set.Pairwise.mono
    (Finset.coe_subset.mpr (Finset.sdiff_subset : τ.cycleFactorsFinset \ S ⊆ _))
    (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ)
  have hsuppσ : n - cycleCount 1 σ = ∑ γ ∈ S, γ.support.card := by
    have hc1 : cycleCount 1 σ = n - σ.support.card := by
      rw [cycleCount_one]
      have hcompl : (Finset.univ.filter fun k : Fin n => σ k = k) = σ.supportᶜ := by
        ext k; simp [Equiv.Perm.mem_support]
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
    have hle : σ.support.card ≤ n := by simpa using σ.support.card_le_univ
    rw [hc1, show n - (n - σ.support.card) = σ.support.card by omega]
    dsimp only [σ, subsetCycleProd]
    rw [Equiv.Perm.support_noncommProd (k := id) hdisj_S]
    exact Finset.card_biUnion fun γ₁ h1 γ₂ h2 hne =>
      (Equiv.Perm.disjoint_iff_disjoint_support).mp (hdisj_S h1 h2 hne)
  have hfix_card :
      (Finset.univ.filter fun j : { j : Fin n // σ j = j } => ρ j = j).card = cycleCount 1 τ := by
    rw [cycleCount_one]
    refine Finset.card_bij (fun j _ => j.1)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hρj : rhoTilde j.1 = j.1 := congrArg Subtype.val hj
        rw [← subsetCycleProd_mul_sdiff τ S hS, Equiv.Perm.mul_apply, hρj, j.2])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => by
        have hτi : τ i = i := (Finset.mem_filter.mp hi).2
        have hσi : σ i = i := by
          by_contra hne
          have hdisj := subsetCycleProd_disjoint τ S hS
          rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left] at hdisj
          have hρi : rhoTilde i = i :=
            Equiv.Perm.notMem_support.mp (hdisj (Equiv.Perm.mem_support.mpr hne))
          have hτval : τ i = σ i := by
            rw [← subsetCycleProd_mul_sdiff τ S hS, Equiv.Perm.mul_apply, hρi]
          exact hne (hτval.symm.trans hτi)
        refine ⟨⟨i, hσi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, rfl⟩
        change rhoTilde i = i
        have hτi' : σ (rhoTilde i) = i := by
          rw [← Equiv.Perm.mul_apply, subsetCycleProd_mul_sdiff τ S hS, hτi]
        rwa [(subsetCycleProd_pres τ S hS).1 i |>.mpr hσi] at hτi')
  have hmove_card :
      (Finset.univ.filter fun j : { j : Fin n // σ j = j } => ρ j ≠ j).card =
      ∑ γ ∈ τ.cycleFactorsFinset \ S, γ.support.card := by
    have hcard_supp :
        (Finset.univ.filter fun j : { j : Fin n // σ j = j } => ρ j ≠ j).card =
        rhoTilde.support.card :=
      Finset.card_bij (fun j _ => j.1)
        (fun j hj => by
          rw [Equiv.Perm.mem_support]; exact fun h => (Finset.mem_filter.mp hj).2 (Subtype.ext h))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => by
          have hρi : rhoTilde i ≠ i := Equiv.Perm.mem_support.mp hi
          exact ⟨⟨i, (subsetCycleProd_pres τ S hS).2 i hρi⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h => hρi (congrArg Subtype.val h)⟩, rfl⟩)
    rw [hcard_supp]; dsimp only [rhoTilde, subsetCycleProd]
    rw [Equiv.Perm.support_noncommProd (k := id) hdisj_Sc]
    exact Finset.card_biUnion fun γ₁ h1 γ₂ h2 hne =>
      (Equiv.Perm.disjoint_iff_disjoint_support).mp (hdisj_Sc h1 h2 hne)
  rw [hcnt, hsuppσ, hfix_card, hmove_card, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  ring

private lemma sum_sigma_perm_fixed_eq_psiFun (n : ℕ) (a b m c : ℝ) :
    (n.factorial : ℝ) *
      ∑ σ : Equiv.Perm (Fin n),
        m ^ nontrivialCycleCount σ * b ^ (n - cycleCount 1 σ) *
          ∑ ρ : Equiv.Perm { j : Fin n // σ j = j },
            a ^ (Finset.univ.filter fun j => ρ j = j).card *
              c ^ (Finset.univ.filter fun j => ρ j ≠ j).card =
      psiFun n a b m c := by
  classical
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin n), m ^ nontrivialCycleCount σ * b ^ (n - cycleCount 1 σ) *
          ∑ ρ : Equiv.Perm { j : Fin n // σ j = j },
            a ^ (Finset.univ.filter fun j => ρ j = j).card *
              c ^ (Finset.univ.filter fun j => ρ j ≠ j).card) =
      ∑ τ : Equiv.Perm (Fin n),
        ∏ k ∈ Finset.Icc 1 n, (if k = 1 then a else m * b ^ k + c ^ k) ^ cycleCount k τ := by
    calc (∑ σ : Equiv.Perm (Fin n), m ^ nontrivialCycleCount σ * b ^ (n - cycleCount 1 σ) *
            ∑ ρ : Equiv.Perm { j : Fin n // σ j = j },
              a ^ (Finset.univ.filter fun j => ρ j = j).card *
                c ^ (Finset.univ.filter fun j => ρ j ≠ j).card)
        = ∑ p : Σ σ : Equiv.Perm (Fin n), Equiv.Perm { j : Fin n // σ j = j },
            m ^ nontrivialCycleCount p.1 * b ^ (n - cycleCount 1 p.1) *
              (a ^ (Finset.univ.filter fun j => p.2 j = j).card *
               c ^ (Finset.univ.filter fun j => p.2 j ≠ j).card) := by
          rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ q, m ^ nontrivialCycleCount (splitPermEquiv n q).1 *
              b ^ (n - cycleCount 1 (splitPermEquiv n q).1) *
              (a ^ (Finset.univ.filter fun j => (splitPermEquiv n q).2 j = j).card *
               c ^ (Finset.univ.filter fun j => (splitPermEquiv n q).2 j ≠ j).card) :=
          (Fintype.sum_equiv (splitPermEquiv n) _ _ fun _ => rfl).symm
      _ = ∑ q, a ^ cycleCount 1 q.1 *
            ((∏ γ ∈ q.2.1, m * b ^ γ.support.card) *
             ∏ γ ∈ q.1.cycleFactorsFinset \ q.2.1, c ^ γ.support.card) :=
          Finset.sum_congr rfl fun q _ => splitPermEquiv_weight n a b m c q
      _ = ∑ τ : Equiv.Perm (Fin n), a ^ cycleCount 1 τ *
              ∑ S ∈ τ.cycleFactorsFinset.powerset, (∏ γ ∈ S, m * b ^ γ.support.card) *
                ∏ γ ∈ τ.cycleFactorsFinset \ S, c ^ γ.support.card := by
          rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine (Fintype.sum_equiv (Equiv.subtypeEquivRight fun S => Finset.mem_powerset.symm)
            _ (fun S => a ^ cycleCount 1 τ * ((∏ γ ∈ S.1, m * b ^ γ.support.card) *
              ∏ γ ∈ τ.cycleFactorsFinset \ S.1, c ^ γ.support.card)) (fun _ => rfl)).trans ?_
          exact Finset.sum_coe_sort τ.cycleFactorsFinset.powerset
            (fun S => a ^ cycleCount 1 τ * ((∏ γ ∈ S, m * b ^ γ.support.card) *
              ∏ γ ∈ τ.cycleFactorsFinset \ S, c ^ γ.support.card))
      _ = ∑ τ : Equiv.Perm (Fin n), a ^ cycleCount 1 τ *
              ∏ γ ∈ τ.cycleFactorsFinset, (m * b ^ γ.support.card + c ^ γ.support.card) :=
          Finset.sum_congr rfl fun τ _ => by rw [Finset.prod_add]
      _ = ∑ τ : Equiv.Perm (Fin n),
            ∏ k ∈ Finset.Icc 1 n, (if k = 1 then a else m * b ^ k + c ^ k) ^ cycleCount k τ :=
          Finset.sum_congr rfl fun τ _ =>
            (prod_cycleType_eq_prod_cycleFactorsFinset τ a (fun k => m * b ^ k + c ^ k)).symm
  rw [hsum_eq, psiFun_def, cycleIndex_def]
  have hfac : ((n.factorial : ℝ) ^ 2) * ((n.factorial : ℝ)⁻¹) = (n.factorial : ℝ) := by
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  rw [← mul_assoc, hfac]

/-- Cycle-index collapse theorem for $Z^2$: summing the row-moment weights over
$\mathcal{S}_n^4$ yields $\psi_n(\mu_{2,2}, \mu_{1,1}^2, 2, \mu_{2,0}^2)$. -/
theorem sum_perm_four_weight_eq_psiFun_two (n : ℕ) (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) :
    (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      psiFun n μ₂₂ μ₁₁_sq 2 μ₂₀_sq := by
  have h := sum_perm_four_split_cycles (n := n) μ₂₂ μ₁₁_sq μ₂₀_sq 2
    (fun _ _ _ _ => (1 : ℝ)) (fun _ _ _ _ _ => by simp)
  simpa using h.trans (sum_sigma_perm_fixed_eq_psiFun n μ₂₂ μ₁₁_sq 2 μ₂₀_sq)

/-- Complex-cast version of `sum_perm_four_weight_eq_psiFun_two`. -/
theorem sum_perm_four_weight_eq_psiFun_two_complex (n : ℕ) (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) :
    (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ)) =
      (psiFun n μ₂₂ μ₁₁_sq 2 μ₂₀_sq : ℂ) := by
  exact_mod_cast sum_perm_four_weight_eq_psiFun_two n μ₂₂ μ₁₁_sq μ₂₀_sq

/-- Cycle-index collapse theorem for $Z_{\mathrm{B},2}^2$: summing the row-moment weights over
$\mathcal{S}_n^4$ weighted by the $(1,0)$-matching factor yields
$\psi_n(\mu_{2,2}, \mu_{1,1}^2, 1, \mu_{2,0}^2)$. -/
theorem sum_perm_four_zb2_weight_eq_psiFun_one (n : ℕ) (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) :
    (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        ((2 : ℝ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
          ((2 : ℝ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
          (∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
            ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
              if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                  hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0)) then (1 : ℝ) else 0) *
          ∏ i : Fin n, rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)) =
      psiFun n μ₂₂ μ₁₁_sq 1 μ₂₀_sq := by
  classical
  let W : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      ℝ := fun σ₁ σ₂ τ₁ τ₂ =>
    ((2 : ℝ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
      ((2 : ℝ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
      (∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
        ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
          if (∀ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
              hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0)) then (1 : ℝ) else 0)
  have hW : ∀ (σ₁ σ₂ : Equiv.Perm (Fin n)) {α : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
      (hα : α ∈ matchingPermPairs (baseHatConfig σ₁ σ₂))
      (ρ : Equiv.Perm { i : Fin n // σ₁ i = σ₂ i }),
      W σ₁ σ₂ (liftCompatPair σ₁ σ₂ α ρ).1 (liftCompatPair σ₁ σ₂ α ρ).2 =
        (1 / 2 : ℝ) ^ nontrivialCycleCount (σ₁ * σ₂⁻¹) := fun σ₁ σ₂ α hα ρ => by
    dsimp only [W]
    have hmul := liftCompatPair_mul_inv σ₁ σ₂ α ρ
    have hcnt : nontrivialCycleCount
        ((liftCompatPair σ₁ σ₂ α ρ).1 * (liftCompatPair σ₁ σ₂ α ρ).2⁻¹) =
        nontrivialCycleCount (σ₁ * σ₂⁻¹) := by
      rw [hmul, nontrivialCycleCount_eq_numCyclesOfValidConfig (baseHatConfig_isValid σ₁ σ₂)
          (mem_matchingPermPairs.mp hα),
        ← nontrivialCycleCount_eq_numCyclesOfValidConfig (baseHatConfig_isValid σ₁ σ₂)
          (baseHatConfig_matches σ₁ σ₂)]
    rw [sum_sameOneZero_card_of_liftCompatPair hα ρ, hcnt, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one, one_div]
  exact (sum_perm_four_split_cycles (n := n) μ₂₂ μ₁₁_sq μ₂₀_sq 1 W hW).trans
    (sum_sigma_perm_fixed_eq_psiFun n μ₂₂ μ₁₁_sq 1 μ₂₀_sq)

/-- Complex-cast version of `sum_perm_four_zb2_weight_eq_psiFun_one`, with the row-moment
product placed inside the `(1,0)`-matching conditional sum. -/
theorem sum_perm_four_zb2_weight_eq_psiFun_one_complex (n : ℕ) (μ₂₂ μ₁₁_sq μ₂₀_sq : ℝ) :
    (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
      ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
        ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
          ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
          ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
            ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
              if (∀ i j : Fin n,
                  hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                  hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
              then (∏ i : Fin n,
                (rowMomentWeight μ₂₂ μ₁₁_sq μ₂₀_sq (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ))
              else 0) =
      (psiFun n μ₂₂ μ₁₁_sq 1 μ₂₀_sq : ℂ) := by
  have hreal := congrArg (fun x : ℝ => (x : ℂ))
    (sum_perm_four_zb2_weight_eq_psiFun_one n μ₂₂ μ₁₁_sq μ₂₀_sq)
  push_cast at hreal
  refine Eq.trans ?_ hreal
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
    Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
  rw [mul_assoc (_ * _)]; congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

end

end Papers.arxiv_2601_18232
