module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Shilton, "A General Multiplication
   Theorem for Multivariate Hermite Polynomials", arXiv:2601.19954 (v1),
   https://arxiv.org/abs/2601.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19954.MultiplicationTheorem

/-!
# Special Cases of the Multivariate Hermite Multiplication Theorem

This module formalizes Section 2.1 (`paper.tex:952–1068`), Section 1 Eq. `(6)`
(`\label{eq:mainsubresult}`, `paper.tex:209–250`), and Section 1 Eq. `(1)`
(`\label{eq:standard_mult}`, `paper.tex:152–170, 901–905`) of Alistair Shilton,
*A General Multiplication Theorem for Multivariate Hermite Polynomials* (`arXiv:2601.19954v1`):

1. Isotropic equal covariances `\Sigma = \sigma^2 I_n`, `\Upsilon = \sigma^2 I_m`
   (`mvHermite_mul_transpose_isotropic`), with repaired matrix order `(\Lambda^T)^{\mkron q}` and
   `\Lambda^T \Lambda - I_n` and an explicit counterexample
   (`isoMultCoeff_erratum_transpose_counterexample`) to the un-transposed expression
   `\Lambda^{\mkron q}` and `\Lambda \Lambda^T - I_m` written in `paper.tex:977–979`.
2. Rank-one (`n = 1`) inner-product projection `\lambda^T x` for general isotropic covariance
   `\sigma^2` (`mvHermite_dotProduct_isotropic`).
3. Specialization to univariate probabilists' (`\sigma^2 = 1`) and physicists'
   (`\sigma^2 = \frac{1}{2}`) Hermite polynomials applied to inner products `\lambda^T x`
   (`probHermite_dotProduct`, `physHermite_dotProduct`, Eq. `(6)`).
4. Recovery of the classical univariate multiplication theorems for `\He_k(\lambda x)` and
   `H_k(\lambda x)` at `n = m = 1` (`probHermite_mul`, `physHermite_mul`, Eq. `(1)`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19954

open Matrix Polynomial
open scoped BigOperators Nat

/-! ### 1. Isotropic Equal-Covariance Specialization (`paper.tex:956–983`) -/

/-- Repaired isotropic multiplication coefficient `T_{k,q}(\Lambda^T; \sigma^2)` for
`\Sigma = \sigma^2 I_n`, `\Upsilon = \sigma^2 I_m` (`paper.tex:971–982`), using
`(\Lambda^T)^{\mkron q}` and `\Lambda^T \Lambda - I_n` summed over all tuples of histogram `k`. -/
noncomputable def isoMultCoeff {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (L : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) : ℝ :=
  if h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q) then
    let i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
    ((multiIndexFactorial k : ℝ) /
      (((2 * σ ^ 2) ^ i) * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
      ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
        tupleCount α = k},
        kronVecProd (colKronPow Lᵀ q) (vecMatKronPow (Lᵀ * L - 1) i)
          (α ∘ finCongr (multCoeff_index_eq h))
  else 0

/-- Definitional equation for `isoMultCoeff`. -/
theorem isoMultCoeff_def {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (L : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    isoMultCoeff k q L σ =
      if h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q) then
        let i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
        ((multiIndexFactorial k : ℝ) /
          (((2 * σ ^ 2) ^ i) * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
            tupleCount α = k},
            kronVecProd (colKronPow Lᵀ q) (vecMatKronPow (Lᵀ * L - 1) i)
              (α ∘ finCongr (multCoeff_index_eq h))
      else 0 := by
  delta isoMultCoeff
  rfl

/-- `isoMultCoeff` vanishes outside `|q| ≤ |k|` with `|k| - |q|` even. -/
@[simp]
theorem isoMultCoeff_of_not {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (L : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (h : ¬ (multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q))) :
    isoMultCoeff k q L σ = 0 := by
  rw [isoMultCoeff_def, dite_eq_right_iff]
  exact fun h' ↦ False.elim (h h')

/-- Evaluation of `isoMultCoeff` when `|q| ≤ |k|` and `|k| - |q|` is even. -/
theorem isoMultCoeff_of_even {n m : ℕ} (k : Fin n → ℕ) (q : Fin m → ℕ)
    (L : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q)) :
    isoMultCoeff k q L σ =
      ((multiIndexFactorial k : ℝ) /
        (((2 * σ ^ 2) ^ ((multiIndexAbs k - multiIndexAbs q) / 2)) *
          (multiIndexFactorial q : ℝ) *
          (((multiIndexAbs k - multiIndexAbs q) / 2).factorial : ℝ))) *
        ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
          tupleCount α = k},
          kronVecProd (colKronPow Lᵀ q)
            (vecMatKronPow (Lᵀ * L - 1) ((multiIndexAbs k - multiIndexAbs q) / 2))
            (α ∘ finCongr (multCoeff_index_eq h)) := by
  rw [isoMultCoeff_def, dite_eq_left_of_eq_true (eq_true h)]

private theorem posDef_smul_one_real {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, dotProduct]
    have hcomm : (∑ i : Fin n, v i * (c * v i)) = c * ∑ i : Fin n, v i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomm]
    have hsum : 0 < ∑ i : Fin n, v i * v i :=
      Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀,
        mul_self_pos.mpr hi₀⟩
    exact mul_pos hc hsum

private theorem inv_smul_one_real' {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hmul :
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    rw [smul_mul_smul, mul_inv_cancel₀ hc, one_mul, one_smul]
  have hdet : IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
    Matrix.isUnit_det_of_right_inverse hmul
  calc
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
          ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
      rw [hmul, mul_one]
    _ = ((c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * (c • (1 : Matrix (Fin n) (Fin n) ℝ))) *
          (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [Matrix.mul_assoc]
    _ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

private theorem vecMatKronPow_smul {n : ℕ} (a : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : ℕ) (γ : Fin (2 * i) → Fin n) :
    vecMatKronPow (a • B) i γ = a ^ i * vecMatKronPow B i γ := by
  simp only [vecMatKronPow_apply, vecKronPow_apply, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private theorem multCoeff_smul_one_eq_isoMultCoeff {n m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (k : Fin n → ℕ) (q : Fin m → ℕ) (L : Matrix (Fin m) (Fin n) ℝ) :
    let S : Matrix (Fin n) (Fin n) ℝ := σ ^ 2 • 1
    let U : Matrix (Fin m) (Fin m) ℝ := σ ^ 2 • 1
    multCoeff k q (S⁻¹ * Lᵀ * U) S U = isoMultCoeff k q L σ := by
  dsimp only
  by_cases h : multiIndexAbs q ≤ multiIndexAbs k ∧ Even (multiIndexAbs k - multiIndexAbs q)
  · rw [multCoeff_of_even k q _ _ _ h, isoMultCoeff_of_even k q L σ h]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hLtilde :
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Lᵀ *
          (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) = Lᵀ := by
      rw [inv_smul_one_real' hσ2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, mul_inv_cancel₀ hσ2, one_smul]
    rw [hLtilde]
    have hC :
        Lᵀ * (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * Lᵀᵀ -
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        (σ ^ 2)⁻¹ • (Lᵀ * L - 1) := by
      rw [Matrix.transpose_transpose, inv_smul_one_real' hσ2, inv_smul_one_real' hσ2,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← smul_sub]
    rw [hC]
    set i : ℕ := (multiIndexAbs k - multiIndexAbs q) / 2
    have hsum :
        (∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
          tupleCount α = k},
          kronVecProd (colKronPow Lᵀ q) (vecMatKronPow ((σ ^ 2)⁻¹ • (Lᵀ * L - 1)) i)
            (α ∘ finCongr (multCoeff_index_eq h))) =
        ((σ ^ 2)⁻¹) ^ i *
          ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
            tupleCount α = k},
            kronVecProd (colKronPow Lᵀ q) (vecMatKronPow (Lᵀ * L - 1) i)
              (α ∘ finCongr (multCoeff_index_eq h)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [kronVecProd_apply, vecMatKronPow_smul]
      ring
    rw [hsum]
    have hscal :
        ((multiIndexFactorial k : ℝ) /
            ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          (((σ ^ 2)⁻¹) ^ i *
            ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
              tupleCount α = k},
              kronVecProd (colKronPow Lᵀ q) (vecMatKronPow (Lᵀ * L - 1) i)
                (α ∘ finCongr (multCoeff_index_eq h))) =
        ((multiIndexFactorial k : ℝ) /
            (((2 * σ ^ 2) ^ i) * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          ∑ α ∈ {α ∈ (Finset.univ : Finset (Fin (multiIndexAbs k) → Fin n)) |
            tupleCount α = k},
            kronVecProd (colKronPow Lᵀ q) (vecMatKronPow (Lᵀ * L - 1) i)
              (α ∘ finCongr (multCoeff_index_eq h)) := by
      rw [mul_pow, inv_pow, ← mul_assoc]
      congr 1
      field_simp [hσ2]
    exact hscal
  · rw [multCoeff_of_not k q _ _ _ h, isoMultCoeff_of_not k q L σ h]

/-- **Isotropic Equal-Covariance Multiplication Theorem (`paper.tex:960–983`):**
for `\Sigma = \sigma^2 I_n` and `\Upsilon = \sigma^2 I_m` (`\sigma \neq 0`),
`H_k(\Lambda^T x; \sigma^2 I_n) = \sum_q T_{k,q}(\Lambda^T; \sigma^2) H_q(x; \sigma^2 I_m)`. -/
theorem mvHermite_mul_transpose_isotropic {n m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (k : Fin n → ℕ) :
    mvHermite (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) k (Lᵀ *ᵥ x) =
      ∑ q ∈ multSumIndexFinset m (multiIndexAbs k),
        isoMultCoeff k q L σ *
          mvHermite (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) q x := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    posDef_smul_one_real (sq_pos_of_ne_zero hσ)
  have hU : (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    posDef_smul_one_real (sq_pos_of_ne_zero hσ)
  rw [mvHermite_mul_transpose hS hU L x k]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [multCoeff_smul_one_eq_isoMultCoeff hσ k q L]

/-! ### 2. Rank-One (`n = 1`) Inner-Product Multiplication Theorems (`paper.tex:984–1067`) -/

/-- Inner-product isotropic multiplication coefficient `T_{k,q}(\lambda; \sigma^2)`
(`paper.tex:998–1005`): for `i = (k - |q|) / 2`,
`T_{k,q}(\lambda; \sigma^2) = \frac{k!}{(2\sigma^2)^i q! i!} \lambda^q (\|\lambda\|_2^2 - 1)^i`. -/
noncomputable def innerProdIsoMultCoeff {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) (σ : ℝ) : ℝ :=
  if multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q) then
    let i : ℕ := (k - multiIndexAbs q) / 2
    ((k.factorial : ℝ) /
      (((2 * σ ^ 2) ^ i) * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
      multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ i
  else 0

/-- Definitional equation for `innerProdIsoMultCoeff`. -/
theorem innerProdIsoMultCoeff_def {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) (σ : ℝ) :
    innerProdIsoMultCoeff k q lam σ =
      if multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q) then
        let i : ℕ := (k - multiIndexAbs q) / 2
        ((k.factorial : ℝ) /
          (((2 * σ ^ 2) ^ i) * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ i
      else 0 := by
  delta innerProdIsoMultCoeff
  rfl

/-- `innerProdIsoMultCoeff` vanishes outside `|q| ≤ k` with `k - |q|` even. -/
@[simp]
theorem innerProdIsoMultCoeff_of_not {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) (σ : ℝ)
    (h : ¬ (multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q))) :
    innerProdIsoMultCoeff k q lam σ = 0 := by
  rw [innerProdIsoMultCoeff_def, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- Evaluation of `innerProdIsoMultCoeff` when `|q| ≤ k` and `k - |q|` is even. -/
theorem innerProdIsoMultCoeff_of_even {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) (σ : ℝ)
    (h : multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q)) :
    innerProdIsoMultCoeff k q lam σ =
      ((k.factorial : ℝ) /
        (((2 * σ ^ 2) ^ ((k - multiIndexAbs q) / 2)) *
          (multiIndexFactorial q : ℝ) * (((k - multiIndexAbs q) / 2).factorial : ℝ))) *
        multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ ((k - multiIndexAbs q) / 2) := by
  rw [innerProdIsoMultCoeff_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]

private theorem isoMultCoeff_finOne_eq_innerProdIsoMultCoeff {m : ℕ} (k : ℕ)
    (q : Fin m → ℕ) (lam : Fin m → ℝ) (σ : ℝ) :
    isoMultCoeff (fun _ : Fin 1 ↦ k) q (Matrix.replicateCol (Fin 1) lam) σ =
      innerProdIsoMultCoeff k q lam σ := by
  have habs_k : multiIndexAbs (fun _ : Fin 1 ↦ k) = k := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
  have hfac_k : multiIndexFactorial (fun _ : Fin 1 ↦ k) = k.factorial := by
    rw [multiIndexFactorial_def, Fin.prod_univ_one]
  by_cases h : multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q)
  · have h1 :
        multiIndexAbs q ≤ multiIndexAbs (fun _ : Fin 1 ↦ k) ∧
          Even (multiIndexAbs (fun _ : Fin 1 ↦ k) - multiIndexAbs q) := by
      simpa [habs_k] using h
    rw [isoMultCoeff_of_even _ q _ σ h1, innerProdIsoMultCoeff_of_even k q lam σ h]
    have hfilter :
        ({α ∈ (Finset.univ : Finset (Fin (multiIndexAbs (fun _ : Fin 1 ↦ k)) → Fin 1)) |
          tupleCount α = (fun _ : Fin 1 ↦ k)}) = Finset.univ := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h0 : tupleCount α 0 = k := by
        calc
          tupleCount α 0 = multiIndexAbs (tupleCount α) := by
            rw [multiIndexAbs_def (tupleCount α), Fin.sum_univ_one]
          _ = multiIndexAbs (fun _ : Fin 1 ↦ k) := multiIndexAbs_tupleCount α
          _ = k := habs_k
      ext j
      fin_cases j
      exact h0
    rw [hfilter, Finset.univ_unique, Finset.sum_singleton]
    have hcol : ∀ β : Fin (multiIndexAbs q) → Fin 1,
        colKronPow (Matrix.replicateCol (Fin 1) lam)ᵀ q β = multiIndexPow lam q := by
      intro β
      rw [colKronPow_apply, multiIndexPow_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [vecKronPow_apply]
    have hmat :
        ((Matrix.replicateCol (Fin 1) lam)ᵀ * Matrix.replicateCol (Fin 1) lam -
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = (∑ j : Fin m, lam j ^ 2) - 1 := by
      simp [Matrix.mul_apply, sq]
    have hvecmat : ∀ (r : ℕ) (γ : Fin (2 * r) → Fin 1),
        vecMatKronPow
            ((Matrix.replicateCol (Fin 1) lam)ᵀ * Matrix.replicateCol (Fin 1) lam - 1) r γ =
          ((∑ j : Fin m, lam j ^ 2) - 1) ^ r := by
      intro r γ
      rw [vecMatKronPow_apply, vecKronPow_apply]
      have hterm : ∀ s : Fin r,
          ((Matrix.replicateCol (Fin 1) lam)ᵀ * Matrix.replicateCol (Fin 1) lam -
            (1 : Matrix (Fin 1) (Fin 1) ℝ)).vec ((pairTupleEquiv r).symm γ s) =
            (∑ j : Fin m, lam j ^ 2) - 1 := by
        intro s
        have hp : (pairTupleEquiv r).symm γ s = (0, 0) := Subsingleton.elim _ _
        rw [hp]
        exact hmat
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [habs_k, hfac_k, kronVecProd_apply, hcol, hvecmat]
    ring
  · have h1 :
        ¬ (multiIndexAbs q ≤ multiIndexAbs (fun _ : Fin 1 ↦ k) ∧
          Even (multiIndexAbs (fun _ : Fin 1 ↦ k) - multiIndexAbs q)) := by
      simpa [habs_k] using h
    rw [isoMultCoeff_of_not _ q _ σ h1, innerProdIsoMultCoeff_of_not k q lam σ h]

/-- **Isotropic Inner-Product Multiplication Theorem (`paper.tex:987–1006`):**
for `\sigma \neq 0`, `\lambda, x \in \mathbb{R}^m`, and `k \in \mathbb{N}`,
`H_k(\lambda^T x; \sigma^2) = \sum_q T_{k,q}(\lambda; \sigma^2) H_q(x; \sigma^2)`. -/
theorem mvHermite_dotProduct_isotropic {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (lam x : Fin m → ℝ) (k : ℕ) :
    mvHermite (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ k) (fun _ ↦ lam ⬝ᵥ x) =
      ∑ q ∈ multSumIndexFinset m k,
        innerProdIsoMultCoeff k q lam σ *
          mvHermite (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) q x := by
  let L : Matrix (Fin m) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) lam
  have hLx : (Lᵀ *ᵥ x) = fun _ : Fin 1 ↦ lam ⬝ᵥ x := by
    ext j
    fin_cases j
    simp [L, Matrix.mulVec, dotProduct]
  have habs_k : multiIndexAbs (fun _ : Fin 1 ↦ k) = k := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
  have hmain := mvHermite_mul_transpose_isotropic hσ L x (fun _ : Fin 1 ↦ k)
  rw [hLx, habs_k] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [isoMultCoeff_finOne_eq_innerProdIsoMultCoeff]

/-- Probabilists' inner-product multiplication coefficient `Te_{k,q}(\lambda)`
(`paper.tex:233–239, 1050–1056`): for `i = (k - |q|) / 2`,
`Te_{k,q}(\lambda) = \frac{k!}{2^i q! i!} \lambda^q (\|\lambda\|_2^2 - 1)^i`. -/
noncomputable def innerProdProbMultCoeff {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) : ℝ :=
  if multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q) then
    let i : ℕ := (k - multiIndexAbs q) / 2
    ((k.factorial : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
      multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ i
  else 0

/-- Definitional equation for `innerProdProbMultCoeff`. -/
theorem innerProdProbMultCoeff_def {m : ℕ} (k : ℕ) (q : Fin m → ℕ) (lam : Fin m → ℝ) :
    innerProdProbMultCoeff k q lam =
      if multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q) then
        let i : ℕ := (k - multiIndexAbs q) / 2
        ((k.factorial : ℝ) / ((2 : ℝ) ^ i * (multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ i
      else 0 := by
  delta innerProdProbMultCoeff
  rfl

/-- `innerProdProbMultCoeff` vanishes outside `|q| ≤ k` with `k - |q|` even. -/
@[simp]
theorem innerProdProbMultCoeff_of_not {m : ℕ} (k : ℕ) (q : Fin m → ℕ) (lam : Fin m → ℝ)
    (h : ¬ (multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q))) :
    innerProdProbMultCoeff k q lam = 0 := by
  rw [innerProdProbMultCoeff_def, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- Evaluation of `innerProdProbMultCoeff` when `|q| ≤ k` and `k - |q|` is even. -/
theorem innerProdProbMultCoeff_of_even {m : ℕ} (k : ℕ) (q : Fin m → ℕ) (lam : Fin m → ℝ)
    (h : multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q)) :
    innerProdProbMultCoeff k q lam =
      ((k.factorial : ℝ) /
        ((2 : ℝ) ^ ((k - multiIndexAbs q) / 2) *
          (multiIndexFactorial q : ℝ) * (((k - multiIndexAbs q) / 2).factorial : ℝ))) *
        multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ ((k - multiIndexAbs q) / 2) := by
  rw [innerProdProbMultCoeff_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]

private theorem innerProdProbMultCoeff_eq_iso {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) :
    innerProdProbMultCoeff k q lam = innerProdIsoMultCoeff k q lam 1 := by
  by_cases h : multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q)
  · rw [innerProdProbMultCoeff_of_even k q lam h, innerProdIsoMultCoeff_of_even k q lam 1 h]
    norm_num
  · rw [innerProdProbMultCoeff_of_not k q lam h, innerProdIsoMultCoeff_of_not k q lam 1 h]

/-- **Probabilists' Hermite Inner-Product Expansion (`paper.tex:1011–1016`):**
`He_k(\lambda^T x) = \sum_q Te_{k,q}(\lambda) He_q(x)`. -/
theorem probHermite_dotProduct_eq_sum_mvProbHermite {m : ℕ} (lam x : Fin m → ℝ) (k : ℕ) :
    Polynomial.aeval (lam ⬝ᵥ x) (Polynomial.hermite k) =
      ∑ q ∈ multSumIndexFinset m k, innerProdProbMultCoeff k q lam * mvProbHermite q x := by
  have h1 := mvHermite_dotProduct_isotropic one_ne_zero lam x k
  have hlhs :
      mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ k) (fun _ ↦ lam ⬝ᵥ x) =
        Polynomial.aeval (lam ⬝ᵥ x) (Polynomial.hermite k) := by
    have hfin := mvHermite_finOne_eq_hermite zero_lt_one k (lam ⬝ᵥ x)
    simpa using hfin
  rw [hlhs] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [innerProdProbMultCoeff_eq_iso]
  simp [mvProbHermite_apply]

/-- **Probabilists' Hermite Inner-Product Multiplication Theorem (Eq. `(6)` /
`\label{eq:mainsubresult}`, `paper.tex:213–219, 1030–1035`):**
`He_k(\lambda^T x) = \sum_q Te_{k,q}(\lambda) \prod_j He_{q_j}(x_j)`. -/
theorem probHermite_dotProduct {m : ℕ} (lam x : Fin m → ℝ) (k : ℕ) :
    Polynomial.aeval (lam ⬝ᵥ x) (Polynomial.hermite k) =
      ∑ q ∈ multSumIndexFinset m k,
        innerProdProbMultCoeff k q lam *
          ∏ j, Polynomial.aeval (x j) (Polynomial.hermite (q j)) := by
  rw [probHermite_dotProduct_eq_sum_mvProbHermite]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mvProbHermite_eq_prod_hermite]

/-- Physicists' inner-product multiplication coefficient `T_{k,q}(\lambda)`
(`paper.tex:241–248, 1058–1065`):
`T_{k,q}(\lambda) = \frac{k!}{q! i!} \lambda^q (\|\lambda\|_2^2 - 1)^i` for `i = (k - |q|) / 2`. -/
noncomputable def innerProdPhysMultCoeff {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) : ℝ :=
  if multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q) then
    let i : ℕ := (k - multiIndexAbs q) / 2
    ((k.factorial : ℝ) / ((multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
      multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ i
  else 0

/-- Definitional equation for `innerProdPhysMultCoeff`. -/
theorem innerProdPhysMultCoeff_def {m : ℕ} (k : ℕ) (q : Fin m → ℕ) (lam : Fin m → ℝ) :
    innerProdPhysMultCoeff k q lam =
      if multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q) then
        let i : ℕ := (k - multiIndexAbs q) / 2
        ((k.factorial : ℝ) / ((multiIndexFactorial q : ℝ) * (i.factorial : ℝ))) *
          multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ i
      else 0 := by
  delta innerProdPhysMultCoeff
  rfl

/-- `innerProdPhysMultCoeff` vanishes outside `|q| ≤ k` with `k - |q|` even. -/
@[simp]
theorem innerProdPhysMultCoeff_of_not {m : ℕ} (k : ℕ) (q : Fin m → ℕ) (lam : Fin m → ℝ)
    (h : ¬ (multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q))) :
    innerProdPhysMultCoeff k q lam = 0 := by
  rw [innerProdPhysMultCoeff_def, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- Evaluation of `innerProdPhysMultCoeff` when `|q| ≤ k` and `k - |q|` is even. -/
theorem innerProdPhysMultCoeff_of_even {m : ℕ} (k : ℕ) (q : Fin m → ℕ) (lam : Fin m → ℝ)
    (h : multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q)) :
    innerProdPhysMultCoeff k q lam =
      ((k.factorial : ℝ) /
        ((multiIndexFactorial q : ℝ) * (((k - multiIndexAbs q) / 2).factorial : ℝ))) *
        multiIndexPow lam q * ((∑ j, lam j ^ 2) - 1) ^ ((k - multiIndexAbs q) / 2) := by
  rw [innerProdPhysMultCoeff_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]

private theorem innerProdPhysMultCoeff_eq_iso {m : ℕ} (k : ℕ) (q : Fin m → ℕ)
    (lam : Fin m → ℝ) :
    innerProdPhysMultCoeff k q lam = innerProdIsoMultCoeff k q lam (Real.sqrt 2)⁻¹ := by
  by_cases h : multiIndexAbs q ≤ k ∧ Even (k - multiIndexAbs q)
  · rw [innerProdPhysMultCoeff_of_even k q lam h,
      innerProdIsoMultCoeff_of_even k q lam (Real.sqrt 2)⁻¹ h]
    have hsq : 2 * ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    rw [hsq, one_pow, one_mul]
  · rw [innerProdPhysMultCoeff_of_not k q lam h,
      innerProdIsoMultCoeff_of_not k q lam (Real.sqrt 2)⁻¹ h]

/-- **Physicists' Hermite Inner-Product Expansion (`paper.tex:1019–1024`):**
`H_k(\lambda^T x) = \sum_q T_{k,q}(\lambda) H_q(x)`. -/
theorem physHermite_dotProduct_eq_sum_mvPhysHermite {m : ℕ} (lam x : Fin m → ℝ) (k : ℕ) :
    Polynomial.aeval (lam ⬝ᵥ x) (Polynomial.physicistsHermite k) =
      ∑ q ∈ multSumIndexFinset m k, innerProdPhysMultCoeff k q lam * mvPhysHermite q x := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have h1 := mvHermite_dotProduct_isotropic hpos.ne' lam x k
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hlhs :
      mvHermite (((Real.sqrt 2)⁻¹) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ k) (fun _ ↦ lam ⬝ᵥ x) =
        Polynomial.aeval (lam ⬝ᵥ x) (Polynomial.physicistsHermite k) := by
    rw [mvHermite_finOne_eq_hermite hpos k (lam ⬝ᵥ x), _root_.zpow_neg, zpow_natCast, inv_pow,
      inv_inv, div_inv_eq_mul, Polynomial.aeval_physicistsHermite_eq_hermite_real,
      mul_comm (Real.sqrt 2) (lam ⬝ᵥ x), mul_comm]
  rw [hlhs] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [innerProdPhysMultCoeff_eq_iso, hsq, mvPhysHermite_apply]

/-- **Physicists' Hermite Inner-Product Multiplication Theorem (Eq. `(6)` /
`\label{eq:mainsubresult}`, `paper.tex:221–227, 1038–1043`):**
`H_k(\lambda^T x) = \sum_q T_{k,q}(\lambda) \prod_j H_{q_j}(x_j)`. -/
theorem physHermite_dotProduct {m : ℕ} (lam x : Fin m → ℝ) (k : ℕ) :
    Polynomial.aeval (lam ⬝ᵥ x) (Polynomial.physicistsHermite k) =
      ∑ q ∈ multSumIndexFinset m k,
        innerProdPhysMultCoeff k q lam *
          ∏ j, Polynomial.aeval (x j) (Polynomial.physicistsHermite (q j)) := by
  rw [physHermite_dotProduct_eq_sum_mvPhysHermite]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mvPhysHermite_eq_prod_physicistsHermite]

/-! ### 3. Classical Univariate Multiplication Theorems (`paper.tex:152–170, 901–905`) -/

private theorem sum_multSumIndexFinset_finOne (k : ℕ) (f : (Fin 1 → ℕ) → ℝ) :
    (∑ q ∈ multSumIndexFinset 1 k, f q) =
      ∑ i ∈ Finset.range (k / 2 + 1), f (fun _ ↦ k - 2 * i) := by
  refine (Finset.sum_bij (fun i _ ↦ (fun _ : Fin 1 ↦ k - 2 * i)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [mem_multSumIndexFinset, multiIndexAbs_def, Fin.sum_univ_one]
    refine ⟨Nat.sub_le k (2 * i), ⟨i, ?_⟩⟩
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    have hval : k - 2 * i₁ = k - 2 * i₂ := congrFun heq 0
    omega
  · intro q hq
    rw [mem_multSumIndexFinset, multiIndexAbs_def, Fin.sum_univ_one] at hq
    rcases hq with ⟨hqle, r, hr⟩
    refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    ext j
    fin_cases j
    change k - 2 * r = q 0
    omega
  · intro _ _
    rfl

/-- **Classical Univariate Probabilists' Hermite Multiplication Theorem (Eq. `(1)` /
`\label{eq:standard_mult}`, `paper.tex:154–160, 901–905`):**
`He_k(\lambda x) = \sum_{i=0}^{\lfloor k/2 \rfloor} \frac{(\lambda^2 - 1)^i}{i! 2^i}
\frac{k!}{(k - 2i)!} \lambda^{k-2i} He_{k-2i}(x)`. -/
theorem probHermite_mul (k : ℕ) (l x : ℝ) :
    Polynomial.aeval (l * x) (Polynomial.hermite k) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        ((l ^ 2 - 1) ^ i / ((i.factorial : ℝ) * (2 : ℝ) ^ i)) *
          ((k.factorial : ℝ) / ((k - 2 * i).factorial : ℝ)) *
          l ^ (k - 2 * i) * Polynomial.aeval x (Polynomial.hermite (k - 2 * i)) := by
  have h := probHermite_dotProduct (fun _ : Fin 1 ↦ l) (fun _ : Fin 1 ↦ x) k
  have hdot : (fun _ : Fin 1 ↦ l) ⬝ᵥ (fun _ : Fin 1 ↦ x) = l * x := by
    simp [dotProduct]
  rw [hdot, sum_multSumIndexFinset_finOne] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have heven :
      multiIndexAbs (fun _ : Fin 1 ↦ k - 2 * i) ≤ k ∧
        Even (k - multiIndexAbs (fun _ : Fin 1 ↦ k - 2 * i)) := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
    exact ⟨Nat.sub_le k (2 * i), ⟨i, by omega⟩⟩
  rw [innerProdProbMultCoeff_of_even k _ _ heven]
  have hdiff : (k - multiIndexAbs (fun _ : Fin 1 ↦ k - 2 * i)) / 2 = i := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
    omega
  rw [hdiff]
  simp only [Fin.prod_univ_one, multiIndexFactorial_def, multiIndexPow_def,
    Fin.sum_univ_one]
  ring

/-- **Classical Univariate Physicists' Hermite Multiplication Theorem (Eq. `(1)` /
`\label{eq:standard_mult}`, `paper.tex:161–168, 901–905`):**
`H_k(\lambda x) = \sum_{i=0}^{\lfloor k/2 \rfloor} \frac{(\lambda^2 - 1)^i}{i!}
\frac{k!}{(k - 2i)!} \lambda^{k-2i} H_{k-2i}(x)`. -/
theorem physHermite_mul (k : ℕ) (l x : ℝ) :
    Polynomial.aeval (l * x) (Polynomial.physicistsHermite k) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        ((l ^ 2 - 1) ^ i / (i.factorial : ℝ)) *
          ((k.factorial : ℝ) / ((k - 2 * i).factorial : ℝ)) *
          l ^ (k - 2 * i) * Polynomial.aeval x (Polynomial.physicistsHermite (k - 2 * i)) := by
  have h := physHermite_dotProduct (fun _ : Fin 1 ↦ l) (fun _ : Fin 1 ↦ x) k
  have hdot : (fun _ : Fin 1 ↦ l) ⬝ᵥ (fun _ : Fin 1 ↦ x) = l * x := by
    simp [dotProduct]
  rw [hdot, sum_multSumIndexFinset_finOne] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have heven :
      multiIndexAbs (fun _ : Fin 1 ↦ k - 2 * i) ≤ k ∧
        Even (k - multiIndexAbs (fun _ : Fin 1 ↦ k - 2 * i)) := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
    exact ⟨Nat.sub_le k (2 * i), ⟨i, by omega⟩⟩
  rw [innerProdPhysMultCoeff_of_even k _ _ heven]
  have hdiff : (k - multiIndexAbs (fun _ : Fin 1 ↦ k - 2 * i)) / 2 = i := by
    rw [multiIndexAbs_def, Fin.sum_univ_one]
    omega
  rw [hdiff]
  simp only [Fin.prod_univ_one, multiIndexFactorial_def, multiIndexPow_def,
    Fin.sum_univ_one]
  ring

/-! ### 4. Counterexample to Un-Transposed Isotropic Formula (`paper.tex:977–979`) -/

private theorem filter_tupleCount_two_zero_eq_singleton :
    ({α ∈ (Finset.univ :
        Finset (Fin (multiIndexAbs (fun i : Fin 2 ↦ if i = 0 then 2 else 0)) → Fin 2)) |
      tupleCount α = fun i : Fin 2 ↦ if i = 0 then 2 else 0}) = {fun _ ↦ 0} := by
  let k : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 0
  have habs_k : multiIndexAbs k = 2 := by
    rw [multiIndexAbs_def, Fin.sum_univ_two]
    simp [k]
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hα
    have hc1 : tupleCount α 1 = 0 := by
      have := congrFun hα 1
      simpa [k] using this
    ext r
    have hne1 : α r ≠ 1 := by
      intro hr1
      have hmem : r ∈ {s ∈ (Finset.univ : Finset (Fin (multiIndexAbs k))) | α s = 1} :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1⟩
      have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
      rw [← tupleCount_apply, hc1] at hpos
      omega
    have hlt := (α r).isLt
    have hne1' : (α r).1 ≠ 1 := fun h1 ↦ hne1 (Fin.ext h1)
    simp only [Fin.val_zero]
    omega
  · rintro rfl
    ext j
    fin_cases j
    · simp [tupleCount_apply, habs_k, k]
    · simp [tupleCount_apply]

private theorem multiIndexTupleEquiv_symm_zero_finTwo (q : Fin 2 → ℕ) :
    (multiIndexTupleEquiv q).symm (fun _ ↦ (0 : Fin 2)) = fun _ _ ↦ (0 : Fin 2) := by
  rw [Equiv.symm_apply_eq]
  ext r
  congr 1
  rw [multiIndexTupleEquiv_succ_apply]
  generalize hx :
      (finCongr
        (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
          multiIndexAbs q = multiIndexAbs (q ∘ Fin.castSucc) + q (Fin.last 1)) r) = x
  refine Fin.addCases
    (fun a ↦ by
      rw [Fin.append_left, multiIndexTupleEquiv_succ_apply]
      generalize hy :
          (finCongr
            (by rw [multiIndexAbs_def, multiIndexAbs_def, Fin.sum_univ_castSucc]; rfl :
              multiIndexAbs (q ∘ Fin.castSucc) =
                multiIndexAbs ((q ∘ Fin.castSucc) ∘ Fin.castSucc) +
                  (q ∘ Fin.castSucc) (Fin.last 0)) a) = y
      refine Fin.addCases
        (fun b ↦ by
          rw [Fin.append_left]
          have h0 : multiIndexAbs ((q ∘ Fin.castSucc) ∘ Fin.castSucc) = 0 := by
            rw [multiIndexAbs_def, Finset.univ_eq_empty, Finset.sum_empty]
          exact Fin.elim0 (finCongr h0 b))
        (fun _ ↦ by rw [Fin.append_right])
        y)
    (fun _ ↦ by rw [Fin.append_right])
    x

/-- **Disproof of un-transposed `L^{\mkron q}` and `L L^T - I_m` in `paper.tex:977–979`:**
for `n = m = 2`, `\sigma = 1`, `L = [[0, 1], [0, 0]]`, `x = (0, 1)`, and `k = (2, 0)`, the true
left-hand side is `He_{(2,0)}(L^T x) = He_2(0) He_0(0) = -1`, whereas replacing `L^T` by `L` in
the isotropic formula (`L^{\mkron q}` and `L L^T - I_2`) evaluates to `0`. -/
theorem isoMultCoeff_erratum_transpose_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
    let x : Fin 2 → ℝ := fun j : Fin 2 ↦ if j = 1 then 1 else 0
    let k : Fin 2 → ℕ := fun i : Fin 2 ↦ if i = 0 then 2 else 0
    mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) k (Lᵀ *ᵥ x) = -1 ∧
      (∑ q ∈ multSumIndexFinset 2 (multiIndexAbs k),
        isoMultCoeff k q Lᵀ 1 *
          mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q x) = 0 ∧
      mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) k (Lᵀ *ᵥ x) ≠
        ∑ q ∈ multSumIndexFinset 2 (multiIndexAbs k),
          isoMultCoeff k q Lᵀ 1 *
            mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q x := by
  dsimp only
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let x : Fin 2 → ℝ := fun j : Fin 2 ↦ if j = 1 then 1 else 0
  let k : Fin 2 → ℕ := fun i : Fin 2 ↦ if i = 0 then 2 else 0
  have hLx : Lᵀ *ᵥ x = 0 := by
    ext j
    fin_cases j <;> simp [L, x, Matrix.mulVec, dotProduct]
  have hlhs :
      mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) k (Lᵀ *ᵥ x) = -1 := by
    rw [hLx, one_pow, one_smul, ← mvProbHermite_apply, mvProbHermite_eq_prod_hermite,
      Fin.prod_univ_two]
    have hh2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]
      ring
    dsimp only [k]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (by decide), hh2]
    simp
  have habs_k : multiIndexAbs k = 2 := by
    rw [multiIndexAbs_def, Fin.sum_univ_two]
    simp [k]
  have hterm_zero : ∀ q ∈ multSumIndexFinset 2 (multiIndexAbs k),
      isoMultCoeff k q Lᵀ 1 *
        mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q x = 0 := by
    intro q hq
    rw [habs_k, mem_multSumIndexFinset] at hq
    rcases hq with ⟨hqle, r, hr⟩
    have hcases : multiIndexAbs q = 0 ∨ multiIndexAbs q = 2 := by omega
    rcases hcases with hq0 | hq2
    · have heven :
          multiIndexAbs q ≤ multiIndexAbs k ∧
            Even (multiIndexAbs k - multiIndexAbs q) := by
        rw [hq0, habs_k]
        exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
      rw [isoMultCoeff_of_even k q Lᵀ 1 heven, filter_tupleCount_two_zero_eq_singleton,
        Finset.sum_singleton]
      have hi1 : (multiIndexAbs k - multiIndexAbs q) / 2 = 1 := by
        rw [hq0, habs_k]
      simp only [kronVecProd_apply, vecMatKronPow_apply, vecKronPow_apply,
        Matrix.transpose_transpose, Function.comp_apply]
      rw [hi1, Fin.prod_univ_one, pairTupleEquiv_symm_apply,
        Matrix.vec_eq_uncurry]
      simp only [Function.uncurry, finTwoArrowEquiv_apply]
      dsimp only [piFinTwoEquiv]
      have hmat00 : ((L * Lᵀ - (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) = 0 := by
        simp [L, Matrix.sub_apply, Matrix.mul_apply]
      rw [hmat00]
      ring
    · rw [multiIndexAbs_def, Fin.sum_univ_two] at hq2
      have hqcases :
          (q 0 = 2 ∧ q 1 = 0) ∨ (q 0 = 1 ∧ q 1 = 1) ∨ (q 0 = 0 ∧ q 1 = 2) := by omega
      rcases hqcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have heven :
            multiIndexAbs q ≤ multiIndexAbs k ∧
              Even (multiIndexAbs k - multiIndexAbs q) := by
          rw [multiIndexAbs_def, Fin.sum_univ_two, habs_k]
          exact ⟨by omega, ⟨0, by omega⟩⟩
        rw [isoMultCoeff_of_even k q Lᵀ 1 heven, filter_tupleCount_two_zero_eq_singleton,
          Finset.sum_singleton]
        have hcol0 : colKronPow Lᵀᵀ q (fun _ ↦ 0) = 0 := by
          rw [colKronPow_apply, Fin.prod_univ_two, vecKronPow_apply, vecKronPow_apply,
            multiIndexTupleEquiv_symm_zero_finTwo]
          dsimp only
          rw [h0, Fin.prod_univ_two]
          have hL00 : Lᵀᵀ 0 0 = 0 := by simp [L]
          rw [hL00]
          ring
        simp only [kronVecProd_apply, Function.comp_apply, hcol0, zero_mul, mul_zero]
      · have heven :
            multiIndexAbs q ≤ multiIndexAbs k ∧
              Even (multiIndexAbs k - multiIndexAbs q) := by
          rw [multiIndexAbs_def, Fin.sum_univ_two, habs_k]
          exact ⟨by omega, ⟨0, by omega⟩⟩
        rw [isoMultCoeff_of_even k q Lᵀ 1 heven, filter_tupleCount_two_zero_eq_singleton,
          Finset.sum_singleton]
        have hcol0 : colKronPow Lᵀᵀ q (fun _ ↦ 0) = 0 := by
          rw [colKronPow_apply, Fin.prod_univ_two, vecKronPow_apply, vecKronPow_apply,
            multiIndexTupleEquiv_symm_zero_finTwo]
          dsimp only
          rw [h0, Fin.prod_univ_one]
          have hL00 : Lᵀᵀ 0 0 = 0 := by simp [L]
          rw [hL00]
          ring
        simp only [kronVecProd_apply, Function.comp_apply, hcol0, zero_mul, mul_zero]
      · have hHq :
            mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q x = 0 := by
          rw [one_pow, one_smul, ← mvProbHermite_apply, mvProbHermite_eq_prod_hermite,
            Fin.prod_univ_two]
          have hh2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
            rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]
            ring
          have hx1 : x 1 = 1 := by simp [x]
          rw [h1, hx1, hh2]
          simp
        rw [hHq, mul_zero]
  have hrhs :
      (∑ q ∈ multSumIndexFinset 2 (multiIndexAbs k),
        isoMultCoeff k q Lᵀ 1 *
          mvHermite ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q x) = 0 :=
    Finset.sum_eq_zero hterm_zero
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2601_19954
