module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Cacchiò, "Local Bifurcations from
   Single-Mode Traveling Waves in the Filamentation Equation", arXiv:2609.23145 (v1),
   https://arxiv.org/abs/2609.23145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23145.Defs

/-!
# Critical Values, Tail Gap, and Non-Resonance Criteria

This module establishes the spectral threshold analysis for the linearized filamentation operator
in *"Local Bifurcations from Single-Mode Traveling Waves in the Filamentation Equation"*
(`arXiv:2609.23145`).

## Main declarations

- `Papers.arxiv_2609_23145.det_blockMatrix_eq_expanded`,
  `Papers.arxiv_2609_23145.det_blockMatrix_eq_neg_sq_mul_quadPn`: determinant expansion and
  factorization $\det M^{(n)}(\lambda) = -(k - n)^2 P_n(\lambda)$.
- `Papers.arxiv_2609_23145.polyDetQInt_pos`, `Papers.arxiv_2609_23145.polyDetQ_pos`,
  `Papers.arxiv_2609_23145.quadPn_eq_mul_roots`: positivity of the discriminant polynomial
  $Q(k, n, \sigma)$ and factorization of $P_n(\lambda)$ via $\lambda_\pm^{(n)}$.
- `Papers.arxiv_2609_23145.lambdaMinus_pos`, `Papers.arxiv_2609_23145.lambdaPlus_pos`,
  `Papers.arxiv_2609_23145.quadPn_pos_of_omega_pos_of_pos`,
  `Papers.arxiv_2609_23145.quadPn_omega_zero`: root positivity for $\omega < 0$ and absence of
  positive simple roots for $\omega \ge 0$.
- `Papers.arxiv_2609_23145.deriv_det_blockMatrix_lambdaMinus`,
  `Papers.arxiv_2609_23145.deriv_det_blockMatrix_lambdaPlus`: determinant transversality
  $\partial_\lambda \det M^{(n)}(\lambda_\pm^{(n)}) \neq 0$ for $\omega < 0$.
- `Papers.arxiv_2609_23145.lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus`,
  `Papers.arxiv_2609_23145.exists_tailGap_lambdaMinus`,
  `Papers.arxiv_2609_23145.exists_tailGap_lambdaPlus`: threshold ordering and uniform tail gap
  $\inf_{r \ge 2k} |\mathcal{D}_r(\lambda_c)| > 0$ outside $(k, n, \sigma) = (2, 1, 1)$ at
  $\lambda_+^{(1)}$.
- `Papers.arxiv_2609_23145.det_blockMatrix_ne_zero_of_not_isSquare_polyDetQInt`: irrationality
  non-resonance criterion when $Q(k, n, \sigma)$ is not a perfect square.
- `Papers.arxiv_2609_23145.det_blockMatrix_seven_zero_eq_zero_iff`: resonant double-root
  example at $k = 7$, $\sigma = 0$, $\lambda_c = -\omega / 14$.

## Source correspondence (`arXiv:2609.23145`, `filamentation.tex`, Section )

- `\eqref{eq:det-expanded}`–`\eqref{eq:det-transverse-explicit}`:
  `det_blockMatrix_eq_expanded`, `det_blockMatrix_eq_neg_sq_mul_quadPn`,
  `polyDetQInt_zero`, `polyDetQInt_one`, `polyDetQInt_pos`, `polyDetQ_zero`, `polyDetQ_one`,
  `polyDetQ_pos`, `polyDetQ_lt_sq_sum`, `quadPn_discriminant`, `quadPn_eq_mul_roots`,
  `lambdaMinus_pos`, `lambdaPlus_pos`, `lambdaMinus_lt_lambdaPlus`, `quadPn_lt_zero_iff`,
  `quadPn_pos_of_omega_pos_of_pos`, `quadPn_omega_zero`,
  `deriv_det_blockMatrix_lambdaMinus`, `deriv_det_blockMatrix_lambdaPlus`.
- `\eqref{eq:lambda-tail}`–`\eqref{eq:tail-accumulation}` and :
  `tailSymbol_lambdaTail`, `tailSymbol_eq_tailLimitSymbol_add`, `tailSymbol_lambdaInf`,
  `tendsto_lambdaTail_lambdaInf`, `quadPn_lambdaTail_two_mul`, `quadPn_lambdaInf`,
  `lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus`, `lambdaInf_eq_lambdaPlus_iff`,
  `exists_tailGap_lambdaMinus`, `exists_tailGap_lambdaPlus`,
  `tailGap_iInf_pos_lambdaMinus`, `tailGap_iInf_pos_lambdaPlus`.
-  and :
  `det_blockMatrix_ne_zero_of_not_isSquare_polyDetQInt`,
  `polyDetQInt_seven_four_zero`, `polyDetQInt_seven_six_zero`,
  `lambdaPlus_seven_four_zero`, `lambdaPlus_seven_six_zero`, `scaledQuadPn_seven_zero`,
  `quadPn_seven_zero`, `det_blockMatrix_seven_zero_eq_zero_iff`, `lambdaInf_lt_seven_zero`,
  `tailGap_iInf_pos_seven_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23145

open Filter Topology

noncomputable section

/-! ### 1. Block Determinant Factorization and Discriminant -/

private lemma cast_two_mul_sub {k n : ℕ} (hnk : n < k) :
    ((2 * k - n : ℕ) : ℝ) = 2 * (k : ℝ) - (n : ℝ) := by
  have hle : n ≤ 2 * k := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

private lemma omegaSymbol_nat {ω : ℝ} {k q : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) :
    OmegaSymbol ω k (q : ℤ) = ω * ((k : ℝ) - q) / ((q : ℝ) * k) := by
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [OmegaSymbol_apply hq0, Int.cast_natCast]
  field

private lemma omegaSymbol_reflect {ω : ℝ} {k q : ℕ} (hqk : q < k) :
    OmegaSymbol ω k ((2 * k - q : ℕ) : ℤ) =
      -ω * ((k : ℝ) - q) / ((k : ℝ) * (2 * k - q)) := by
  have hp0 : ((2 * k - q : ℕ) : ℤ) ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpr : (2 * (k : ℝ) - q) ≠ 0 := by
    have : (q : ℝ) < (k : ℝ) := by exact_mod_cast hqk
    linarith
  rw [OmegaSymbol_apply hp0, Int.cast_natCast, cast_two_mul_sub hqk]
  field

private lemma denom_parts_ne_zero {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) :
    (k : ℝ) ≠ 0 ∧ (n : ℝ) ≠ 0 ∧ 2 * (k : ℝ) - n ≠ 0 ∧ (k : ℝ) * 2 - n ≠ 0 := by
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
  exact ⟨hkr, hnr, by linarith, by linarith⟩

/-- Expansion of $\det M^{(n)}(\lambda)$ in powers of $\lambda$. -/
theorem det_blockMatrix_eq_expanded (ω σ : ℝ) (k n : ℕ) (lam : ℝ) :
    (blockMatrix ω σ k n lam).det =
      lam ^ 2 * (((k : ℝ) - 2 * n + σ) * (σ - k) - (n - σ) ^ 2) +
        lam * (OmegaSymbol ω k (n : ℤ) * (σ - k) +
          OmegaSymbol ω k ((2 * k - n : ℕ) : ℤ) * ((k : ℝ) - 2 * n + σ)) +
        OmegaSymbol ω k (n : ℤ) * OmegaSymbol ω k ((2 * k - n : ℕ) : ℤ) := by
  rw [Matrix.det_fin_two, blockMatrix_00, blockMatrix_11, blockMatrix_01, blockMatrix_10]
  ring

/-- Factorization of the $n$-th block determinant as
$\det M^{(n)}(\lambda) = -(k - n)^2 P_n(\lambda)$ for $1 \le n < k$. -/
theorem det_blockMatrix_eq_neg_sq_mul_quadPn {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k)
    (lam : ℝ) :
    (blockMatrix ω σ k n lam).det = -((k : ℝ) - n) ^ 2 * quadPn ω σ k n lam := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hkr, hnr, hpr, hpr'⟩ := denom_parts_ne_zero hn hnk
  rw [det_blockMatrix_eq_expanded, quadPn_def, omegaSymbol_nat hn hk, omegaSymbol_reflect hnk]
  field

/-- Explicit value $Q(k, n, 0) = k^2 + 2n^2$ over `ℤ`. -/
theorem polyDetQInt_zero (k n : ℤ) : polyDetQInt k n 0 = k ^ 2 + 2 * n ^ 2 := by
  rw [polyDetQInt_def]
  ring

/-- Explicit value $Q(k, n, 1) = (k - 1)^2 + 2n(n - 1)$ over `ℤ`. -/
theorem polyDetQInt_one (k n : ℤ) : polyDetQInt k n 1 = (k - 1) ^ 2 + 2 * n * (n - 1) := by
  rw [polyDetQInt_def]
  ring

private lemma polyDetQInt_pos_of_lt {k n σ : ℤ} (hn : 1 ≤ n) (hσ : σ ∈ ({0, 1} : Set ℤ))
    (hkσ : σ < k) : 0 < polyDetQInt k n σ := by
  rcases hσ with rfl | rfl
  · rw [polyDetQInt_zero]
    nlinarith
  · rw [polyDetQInt_one]
    nlinarith

/-- Positivity of the integer discriminant expression $Q(k, n, \sigma)$ for $1 \le n < k$ and
$\sigma \in \{0, 1\}$. -/
theorem polyDetQInt_pos {k n σ : ℤ} (hn : 1 ≤ n) (hnk : n < k) (hσ : σ ∈ ({0, 1} : Set ℤ)) :
    0 < polyDetQInt k n σ := by
  rcases hσ with rfl | rfl
  · rw [polyDetQInt_zero]
    nlinarith
  · rw [polyDetQInt_one]
    nlinarith

/-- Compatibility of `polyDetQInt` and `polyDetQ` under coercion `ℤ → ℝ`. -/
theorem polyDetQ_cast (k n : ℕ) (σ : ℤ) :
    (polyDetQInt (k : ℤ) (n : ℤ) σ : ℝ) = polyDetQ k n (σ : ℝ) := by
  rw [polyDetQInt_def, polyDetQ_def]
  push_cast
  ring

/-- Explicit value $Q(k, n, 0) = k^2 + 2n^2$ over `ℝ`. -/
theorem polyDetQ_zero (k n : ℕ) : polyDetQ k n 0 = (k : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 := by
  rw [polyDetQ_def]
  ring

/-- Explicit value $Q(k, n, 1) = (k - 1)^2 + 2n(n - 1)$ over `ℝ`. -/
theorem polyDetQ_one (k n : ℕ) :
    polyDetQ k n 1 = ((k : ℝ) - 1) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) := by
  rw [polyDetQ_def]
  ring

/-- Positivity of $Q(k, n, \sigma)$ over `ℝ` for $1 \le n < k$ and $\sigma \in \{0, 1\}$. -/
theorem polyDetQ_pos {k n : ℕ} {σ : ℝ} (hn : 1 ≤ n) (hnk : n < k)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) : 0 < polyDetQ k n σ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
  rcases hσ with rfl | rfl
  · rw [polyDetQ_zero]
    nlinarith
  · rw [polyDetQ_one]
    nlinarith

/-- Strict inequality $Q(k, n, \sigma) < (k + n - \sigma)^2$ for $1 \le n < k$. -/
theorem polyDetQ_lt_sq_sum {k n : ℕ} {σ : ℝ} (hn : 1 ≤ n) (hnk : n < k) :
    polyDetQ k n σ < ((k : ℝ) + n - σ) ^ 2 := by
  rw [polyDetQ_def]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
  nlinarith

/-- Strict bound $\sqrt{Q(k, n, \sigma)} < k + n - \sigma$ for $1 \le n < k$ and
$\sigma \in \{0, 1\}$. -/
theorem sqrt_polyDetQ_lt {k n : ℕ} {σ : ℝ} (hn : 1 ≤ n) (hnk : n < k)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) : Real.sqrt (polyDetQ k n σ) < (k : ℝ) + n - σ := by
  have hsum : 0 < (k : ℝ) + n - σ := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
    rcases hσ with rfl | rfl <;> linarith
  exact (Real.sqrt_lt' hsum).2 (polyDetQ_lt_sq_sum hn hnk)

/-- Completing-the-square discriminant identity for $P_n(\lambda)$. -/
theorem quadPn_discriminant {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) (lam : ℝ) :
    quadPn ω σ k n lam =
      (lam + ω * ((k : ℝ) + n - σ) / ((k : ℝ) * n * (2 * k - n))) ^ 2 -
        ω ^ 2 * polyDetQ k n σ / ((k : ℝ) * n * (2 * k - n)) ^ 2 := by
  obtain ⟨hkr, hnr, hpr, hpr'⟩ := denom_parts_ne_zero hn hnk
  rw [quadPn_def, polyDetQ_def]
  field

/-- Vieta sum identity $\lambda_-^{(n)} + \lambda_+^{(n)} =
\frac{2\omega(\sigma - k - n)}{kn(2k - n)}$. -/
theorem lambdaMinus_add_lambdaPlus (ω σ : ℝ) (k n : ℕ) :
    lambdaMinus ω σ k n + lambdaPlus ω σ k n =
      2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n)) := by
  rw [lambdaMinus_def, lambdaPlus_def]
  ring

/-- Vieta product identity $\lambda_-^{(n)} \lambda_+^{(n)} =
\frac{\omega^2}{k^2 n(2k - n)}$ for $1 \le n < k$ and $\sigma \in \{0, 1\}$. -/
theorem lambdaMinus_mul_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) :
    lambdaMinus ω σ k n * lambdaPlus ω σ k n =
      ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n)) := by
  have hq : 0 ≤ polyDetQ k n σ := (polyDetQ_pos hn hnk hσ).le
  obtain ⟨hkr, hnr, hpr, hpr'⟩ := denom_parts_ne_zero hn hnk
  rw [lambdaMinus_def, lambdaPlus_def]
  have hsq : Real.sqrt (polyDetQ k n σ) ^ 2 = polyDetQ k n σ := Real.sq_sqrt hq
  calc
    (-ω / ((k : ℝ) * n * (2 * k - n))) * ((k : ℝ) + n - σ - Real.sqrt (polyDetQ k n σ)) *
        ((-ω / ((k : ℝ) * n * (2 * k - n))) *
          ((k : ℝ) + n - σ + Real.sqrt (polyDetQ k n σ)))
      = ω ^ 2 * (((k : ℝ) + n - σ) ^ 2 - Real.sqrt (polyDetQ k n σ) ^ 2) /
          ((k : ℝ) * n * (2 * k - n)) ^ 2 := by field
    _ = ω ^ 2 * (((k : ℝ) + n - σ) ^ 2 - polyDetQ k n σ) /
          ((k : ℝ) * n * (2 * k - n)) ^ 2 := by rw [hsq]
    _ = ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n)) := by
          rw [polyDetQ_def]
          field

/-- Factorization $P_n(\lambda) = (\lambda - \lambda_-^{(n)})(\lambda - \lambda_+^{(n)})$ for
$1 \le n < k$ and $\sigma \in \{0, 1\}$. -/
theorem quadPn_eq_mul_roots {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (lam : ℝ) :
    quadPn ω σ k n lam =
      (lam - lambdaMinus ω σ k n) * (lam - lambdaPlus ω σ k n) := by
  calc
    quadPn ω σ k n lam
      = lam ^ 2 - (2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) * lam +
          ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n)) := quadPn_def ω σ k n lam
    _ = lam ^ 2 - (lambdaMinus ω σ k n + lambdaPlus ω σ k n) * lam +
          lambdaMinus ω σ k n * lambdaPlus ω σ k n := by
          rw [lambdaMinus_add_lambdaPlus, lambdaMinus_mul_lambdaPlus hn hnk hσ]
    _ = (lam - lambdaMinus ω σ k n) * (lam - lambdaPlus ω σ k n) := by ring

/-! ### 2. Root Positivity, Sign Dichotomy, and Determinant Transversality -/

private lemma denom_pos {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) :
    0 < (k : ℝ) * n * (2 * k - n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- Positivity of $\lambda_-^{(n)}$ for $\omega < 0$, $\sigma \in \{0, 1\}$, and $1 \le n < k$. -/
theorem lambdaMinus_pos {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) : 0 < lambdaMinus ω σ k n := by
  rw [lambdaMinus_def]
  have hpref : 0 < -ω / ((k : ℝ) * n * (2 * k - n)) :=
    div_pos (neg_pos.mpr hω) (denom_pos hn hnk)
  have hdiff : 0 < (k : ℝ) + n - σ - Real.sqrt (polyDetQ k n σ) :=
    sub_pos.mpr (sqrt_polyDetQ_lt hn hnk hσ)
  exact mul_pos hpref hdiff

/-- Positivity of $\lambda_+^{(n)}$ for $\omega < 0$, $\sigma \in \{0, 1\}$, and $1 \le n < k$. -/
theorem lambdaPlus_pos {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) : 0 < lambdaPlus ω σ k n := by
  rw [lambdaPlus_def]
  have hpref : 0 < -ω / ((k : ℝ) * n * (2 * k - n)) :=
    div_pos (neg_pos.mpr hω) (denom_pos hn hnk)
  have hsqrt : 0 < Real.sqrt (polyDetQ k n σ) := Real.sqrt_pos.mpr (polyDetQ_pos hn hnk hσ)
  have hsum : 0 < (k : ℝ) + n - σ := by
    have := sqrt_polyDetQ_lt hn hnk hσ
    linarith
  exact mul_pos hpref (add_pos hsum hsqrt)

/-- Strict ordering $\lambda_-^{(n)} < \lambda_+^{(n)}$ for $\omega < 0$, $\sigma \in \{0, 1\}$,
and $1 \le n < k$. -/
theorem lambdaMinus_lt_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) :
    lambdaMinus ω σ k n < lambdaPlus ω σ k n := by
  rw [lambdaMinus_def, lambdaPlus_def]
  have hpref : 0 < -ω / ((k : ℝ) * n * (2 * k - n)) :=
    div_pos (neg_pos.mpr hω) (denom_pos hn hnk)
  have hsqrt : 0 < Real.sqrt (polyDetQ k n σ) := Real.sqrt_pos.mpr (polyDetQ_pos hn hnk hσ)
  exact mul_lt_mul_of_pos_left (by linarith) hpref

/-- Vanishing of $P_n$ at $\lambda_-^{(n)}$. -/
theorem quadPn_lambdaMinus {ω σ : ℝ} {k n : ℕ} (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n)
    (hnk : n < k) : quadPn ω σ k n (lambdaMinus ω σ k n) = 0 := by
  rw [quadPn_eq_mul_roots hn hnk hσ, sub_self, zero_mul]

/-- Vanishing of $P_n$ at $\lambda_+^{(n)}$. -/
theorem quadPn_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n)
    (hnk : n < k) : quadPn ω σ k n (lambdaPlus ω σ k n) = 0 := by
  rw [quadPn_eq_mul_roots hn hnk hσ, sub_self, mul_zero]

/-- Vanishing of $\det M^{(n)}$ at $\lambda_-^{(n)}$. -/
theorem det_blockMatrix_lambdaMinus {ω σ : ℝ} {k n : ℕ} (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) : (blockMatrix ω σ k n (lambdaMinus ω σ k n)).det = 0 := by
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk, quadPn_lambdaMinus hσ hn hnk, mul_zero]

/-- Vanishing of $\det M^{(n)}$ at $\lambda_+^{(n)}$. -/
theorem det_blockMatrix_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) : (blockMatrix ω σ k n (lambdaPlus ω σ k n)).det = 0 := by
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk, quadPn_lambdaPlus hσ hn hnk, mul_zero]

/-- Characterization of the roots of $P_n$. -/
theorem quadPn_eq_zero_iff {ω σ : ℝ} {k n : ℕ} (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n)
    (hnk : n < k) (lam : ℝ) :
    quadPn ω σ k n lam = 0 ↔ lam = lambdaMinus ω σ k n ∨ lam = lambdaPlus ω σ k n := by
  rw [quadPn_eq_mul_roots hn hnk hσ, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Characterization of the roots of $\det M^{(n)}$ for $1 \le n < k$. -/
theorem det_blockMatrix_eq_zero_iff {ω σ : ℝ} {k n : ℕ} (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) (lam : ℝ) :
    (blockMatrix ω σ k n lam).det = 0 ↔
      lam = lambdaMinus ω σ k n ∨ lam = lambdaPlus ω σ k n := by
  have hkn : -((k : ℝ) - n) ^ 2 ≠ 0 := by
    have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
    nlinarith
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk, mul_eq_zero, or_iff_right hkn,
    quadPn_eq_zero_iff hσ hn hnk]

/-- Sign rule $P_n(x) < 0 \iff \lambda_-^{(n)} < x < \lambda_+^{(n)}$ for $\omega < 0$. -/
theorem quadPn_lt_zero_iff {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) (x : ℝ) :
    quadPn ω σ k n x < 0 ↔ lambdaMinus ω σ k n < x ∧ x < lambdaPlus ω σ k n := by
  have hlt := lambdaMinus_lt_lambdaPlus hω hσ hn hnk
  rw [quadPn_eq_mul_roots hn hnk hσ]
  constructor
  · intro hmul
    rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)

/-- For $\omega > 0$, the lower-formula root $\lambda_-^{(n)}$ is negative. -/
theorem lambdaMinus_neg_of_omega_pos {ω σ : ℝ} {k n : ℕ} (hω : 0 < ω)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) :
    lambdaMinus ω σ k n < 0 := by
  rw [lambdaMinus_def]
  have hpref : -ω / ((k : ℝ) * n * (2 * k - n)) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hω) (denom_pos hn hnk)
  have hdiff : 0 < (k : ℝ) + n - σ - Real.sqrt (polyDetQ k n σ) :=
    sub_pos.mpr (sqrt_polyDetQ_lt hn hnk hσ)
  exact mul_neg_of_neg_of_pos hpref hdiff

/-- For $\omega > 0$, the upper-formula root $\lambda_+^{(n)}$ is negative. -/
theorem lambdaPlus_neg_of_omega_pos {ω σ : ℝ} {k n : ℕ} (hω : 0 < ω)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) :
    lambdaPlus ω σ k n < 0 := by
  rw [lambdaPlus_def]
  have hpref : -ω / ((k : ℝ) * n * (2 * k - n)) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hω) (denom_pos hn hnk)
  have hsqrt : 0 < Real.sqrt (polyDetQ k n σ) := Real.sqrt_pos.mpr (polyDetQ_pos hn hnk hσ)
  have hsum : 0 < (k : ℝ) + n - σ := by
    have := sqrt_polyDetQ_lt hn hnk hσ
    linarith
  exact mul_neg_of_neg_of_pos hpref (add_pos hsum hsqrt)

/-- For $\omega > 0$, $\sigma \in \{0, 1\}$, and $1 \le n < k$, $P_n(\lambda) > 0$ for all
$\lambda > 0$. -/
theorem quadPn_pos_of_omega_pos_of_pos {ω σ : ℝ} {k n : ℕ} (hω : 0 < ω)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) {lam : ℝ} (hlam : 0 < lam) :
    0 < quadPn ω σ k n lam := by
  rw [quadPn_eq_mul_roots hn hnk hσ]
  have hm := lambdaMinus_neg_of_omega_pos hω hσ hn hnk
  have hp := lambdaPlus_neg_of_omega_pos hω hσ hn hnk
  exact mul_pos (by linarith) (by linarith)

/-- For $\omega > 0$, $\sigma \in \{0, 1\}$, and $1 \le n < k$, $\det M^{(n)}(\lambda) < 0$ for
all $\lambda > 0$. -/
theorem det_blockMatrix_neg_of_omega_pos_of_pos {ω σ : ℝ} {k n : ℕ} (hω : 0 < ω)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) {lam : ℝ} (hlam : 0 < lam) :
    (blockMatrix ω σ k n lam).det < 0 := by
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk]
  have hsq : 0 < ((k : ℝ) - n) ^ 2 := by
    have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
    nlinarith
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hsq)
    (quadPn_pos_of_omega_pos_of_pos hω hσ hn hnk hlam)

/-- At $\omega = 0$, $P_n(\lambda) = \lambda^2$. -/
theorem quadPn_omega_zero (σ : ℝ) (k n : ℕ) (lam : ℝ) : quadPn 0 σ k n lam = lam ^ 2 := by
  rw [quadPn_def]
  ring

/-- At $\omega = 0$, $\det M^{(n)}(\lambda) \neq 0$ for every $\lambda > 0$ and $1 \le n < k$. -/
theorem det_blockMatrix_omega_zero_ne_zero (σ : ℝ) {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k)
    {lam : ℝ} (hlam : 0 < lam) : (blockMatrix 0 σ k n lam).det ≠ 0 := by
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk, quadPn_omega_zero]
  have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
  have hkn : -((k : ℝ) - n) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hnk'.ne'))
  exact mul_ne_zero hkn (pow_ne_zero 2 hlam.ne')

/-- Derivative of $P_n$ at $\lambda = 0$ vanishes when $\omega = 0$. -/
theorem deriv_quadPn_omega_zero_at_zero (σ : ℝ) (k n : ℕ) :
    deriv (quadPn 0 σ k n) 0 = 0 := by
  have heq : quadPn 0 σ k n = fun lam : ℝ ↦ lam ^ 2 := funext (quadPn_omega_zero σ k n)
  rw [heq]
  have hd : HasDerivAt (fun lam : ℝ ↦ lam ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).pow 2
  rw [hd.deriv]
  norm_num

/-- Derivative of $\lambda \mapsto \det M^{(n)}(\lambda)$ at $\lambda = 0$ vanishes when
$\omega = 0$. -/
theorem deriv_det_blockMatrix_omega_zero_at_zero (σ : ℝ) {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) :
    deriv (fun lam ↦ (blockMatrix 0 σ k n lam).det) 0 = 0 := by
  have heq : (fun lam ↦ (blockMatrix 0 σ k n lam).det) =
      fun lam ↦ -((k : ℝ) - n) ^ 2 * quadPn 0 σ k n lam := by
    ext lam
    exact det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk lam
  rw [heq, deriv_const_mul]
  · rw [deriv_quadPn_omega_zero_at_zero, mul_zero]
  · have heq2 : quadPn 0 σ k n = fun lam : ℝ ↦ lam ^ 2 := funext (quadPn_omega_zero σ k n)
    rw [heq2]
    exact differentiableAt_id.pow 2

/-- For $\omega \ge 0$, $\det M^{(n)}(\lambda)$ has no positive roots (and in particular no
positive simple roots). -/
theorem det_blockMatrix_ne_zero_of_omega_nonneg_of_pos {ω σ : ℝ} {k n : ℕ} (hω : 0 ≤ ω)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) {lam : ℝ} (hlam : 0 < lam) :
    (blockMatrix ω σ k n lam).det ≠ 0 := by
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · exact det_blockMatrix_omega_zero_ne_zero σ hn hnk hlam
  · exact (det_blockMatrix_neg_of_omega_pos_of_pos hω_pos hσ hn hnk hlam).ne

/-- Derivative formula (`HasDerivAt`) for $P_n$. -/
theorem hasDerivAt_quadPn (ω σ : ℝ) (k n : ℕ) (lam : ℝ) :
    HasDerivAt (quadPn ω σ k n)
      (2 * lam - 2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) lam := by
  have heq : quadPn ω σ k n = fun x : ℝ ↦
      x ^ 2 - (2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) * x +
        ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n)) := funext (quadPn_def ω σ k n)
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * lam ^ (2 - 1) * 1) lam :=
    (hasDerivAt_id lam).pow 2
  have h2 : HasDerivAt (fun x : ℝ ↦ (2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) * x)
      ((2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n))) * 1) lam :=
    (hasDerivAt_id lam).const_mul _
  have h3 : HasDerivAt (fun _ : ℝ ↦ ω ^ 2 / ((k : ℝ) ^ 2 * n * (2 * k - n))) 0 lam :=
    hasDerivAt_const lam _
  convert (h1.sub h2).add h3 using 1
  simp [pow_one]

/-- Derivative formula (`HasDerivAt`) for $\lambda \mapsto \det M^{(n)}(\lambda)$. -/
theorem hasDerivAt_det_blockMatrix {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) (lam : ℝ) :
    HasDerivAt (fun x ↦ (blockMatrix ω σ k n x).det)
      (-((k : ℝ) - n) ^ 2 *
        (2 * lam - 2 * ω * (σ - k - n) / ((k : ℝ) * n * (2 * k - n)))) lam := by
  have heq : (fun x ↦ (blockMatrix ω σ k n x).det) =
      fun x ↦ -((k : ℝ) - n) ^ 2 * quadPn ω σ k n x :=
    funext (det_blockMatrix_eq_neg_sq_mul_quadPn hn hnk)
  rw [heq]
  exact (hasDerivAt_quadPn ω σ k n lam).const_mul _

/-- Explicit derivative of $P_n$ at $\lambda_-^{(n)}$ for $\omega < 0$. -/
theorem deriv_quadPn_lambdaMinus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hn : 1 ≤ n) (hnk : n < k) :
    deriv (quadPn ω σ k n) (lambdaMinus ω σ k n) =
      -(2 * |ω| * Real.sqrt (polyDetQ k n σ) / ((k : ℝ) * n * (2 * k - n))) := by
  rw [(hasDerivAt_quadPn ω σ k n (lambdaMinus ω σ k n)).deriv, lambdaMinus_def, abs_of_neg hω]
  have hd : (k : ℝ) * n * (2 * k - n) ≠ 0 := (denom_pos hn hnk).ne'
  field_simp
  ring

/-- Explicit derivative of $P_n$ at $\lambda_+^{(n)}$ for $\omega < 0$. -/
theorem deriv_quadPn_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hn : 1 ≤ n) (hnk : n < k) :
    deriv (quadPn ω σ k n) (lambdaPlus ω σ k n) =
      2 * |ω| * Real.sqrt (polyDetQ k n σ) / ((k : ℝ) * n * (2 * k - n)) := by
  rw [(hasDerivAt_quadPn ω σ k n (lambdaPlus ω σ k n)).deriv, lambdaPlus_def, abs_of_neg hω]
  have hd : (k : ℝ) * n * (2 * k - n) ≠ 0 := (denom_pos hn hnk).ne'
  field_simp
  ring

/-- Explicit transversality formula at $\lambda_-^{(n)}$ for $\omega < 0$ and $1 \le n < k$. -/
theorem deriv_det_blockMatrix_lambdaMinus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hn : 1 ≤ n)
    (hnk : n < k) :
    deriv (fun lam ↦ (blockMatrix ω σ k n lam).det) (lambdaMinus ω σ k n) =
      2 * ((k : ℝ) - n) ^ 2 * |ω| * Real.sqrt (polyDetQ k n σ) /
        ((k : ℝ) * n * (2 * k - n)) := by
  rw [(hasDerivAt_det_blockMatrix hn hnk (lambdaMinus ω σ k n)).deriv,
    ← (hasDerivAt_quadPn ω σ k n (lambdaMinus ω σ k n)).deriv,
    deriv_quadPn_lambdaMinus hω hn hnk]
  ring

/-- Non-vanishing transversality $\partial_\lambda \det M^{(n)}(\lambda_-^{(n)}) \neq 0$ for
$\omega < 0$, $\sigma \in \{0, 1\}$, and $1 \le n < k$. -/
theorem deriv_det_blockMatrix_lambdaMinus_ne_zero {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) :
    deriv (fun lam ↦ (blockMatrix ω σ k n lam).det) (lambdaMinus ω σ k n) ≠ 0 := by
  rw [deriv_det_blockMatrix_lambdaMinus hω hn hnk]
  have hkn : ((k : ℝ) - n) ^ 2 ≠ 0 := by
    have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
    nlinarith
  have hq : Real.sqrt (polyDetQ k n σ) ≠ 0 := (Real.sqrt_pos.mpr (polyDetQ_pos hn hnk hσ)).ne'
  have hd : (k : ℝ) * n * (2 * k - n) ≠ 0 := (denom_pos hn hnk).ne'
  have ha : |ω| ≠ 0 := (abs_pos.mpr hω.ne).ne'
  positivity

/-- Explicit transversality formula at $\lambda_+^{(n)}$ for $\omega < 0$ and $1 \le n < k$. -/
theorem deriv_det_blockMatrix_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hn : 1 ≤ n)
    (hnk : n < k) :
    deriv (fun lam ↦ (blockMatrix ω σ k n lam).det) (lambdaPlus ω σ k n) =
      -(2 * ((k : ℝ) - n) ^ 2 * |ω| * Real.sqrt (polyDetQ k n σ) /
        ((k : ℝ) * n * (2 * k - n))) := by
  rw [(hasDerivAt_det_blockMatrix hn hnk (lambdaPlus ω σ k n)).deriv,
    ← (hasDerivAt_quadPn ω σ k n (lambdaPlus ω σ k n)).deriv,
    deriv_quadPn_lambdaPlus hω hn hnk]
  ring

/-- Non-vanishing transversality $\partial_\lambda \det M^{(n)}(\lambda_+^{(n)}) \neq 0$ for
$\omega < 0$, $\sigma \in \{0, 1\}$, and $1 \le n < k$. -/
theorem deriv_det_blockMatrix_lambdaPlus_ne_zero {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) :
    deriv (fun lam ↦ (blockMatrix ω σ k n lam).det) (lambdaPlus ω σ k n) ≠ 0 := by
  rw [deriv_det_blockMatrix_lambdaPlus hω hn hnk]
  have hkn : ((k : ℝ) - n) ^ 2 ≠ 0 := by
    have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
    nlinarith
  have hq : Real.sqrt (polyDetQ k n σ) ≠ 0 := (Real.sqrt_pos.mpr (polyDetQ_pos hn hnk hσ)).ne'
  have hd : (k : ℝ) * n * (2 * k - n) ≠ 0 := (denom_pos hn hnk).ne'
  have ha : |ω| ≠ 0 := (abs_pos.mpr hω.ne).ne'
  exact neg_ne_zero.mpr (by positivity)

/-! ### 3. Tail Thresholds and the Uniform Tail Gap -/

/-- Vanishing of the tail symbol $\mathcal{D}_r(\lambda_r^{\mathrm{tail}}) = 0$. -/
theorem tailSymbol_lambdaTail {ω σ : ℝ} {k r : ℕ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hkσ : (k : ℝ) ≠ σ) :
    tailSymbol ω σ k (r : ℤ) (lambdaTail ω σ k r) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  have hrz : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr
  rw [tailSymbol_def, OmegaSymbol_apply hrz, Int.cast_natCast, lambdaTail_def]
  field

/-- Positivity of $\lambda_r^{\mathrm{tail}}$ for $\omega < 0$, $k > \sigma$, and $r > k$. -/
theorem lambdaTail_pos {ω σ : ℝ} {k r : ℕ} (hω : ω < 0) (hk : 1 ≤ k) (hkσ : σ < (k : ℝ))
    (hr : k < r) : 0 < lambdaTail ω σ k r := by
  rw [lambdaTail_def]
  have hnum : 0 < -ω * ((r : ℝ) - k) := by
    have hkr : (k : ℝ) < r := by exact_mod_cast hr
    exact mul_pos (neg_pos.mpr hω) (sub_pos.mpr hkr)
  have hden : 0 < (k : ℝ) * r * ((k : ℝ) - σ) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hr0 : (0 : ℝ) < r := by
      have : 1 ≤ r := by omega
      exact_mod_cast this
    exact mul_pos (mul_pos hk0 hr0) (sub_pos.mpr hkσ)
  exact div_pos hnum hden

/-- Expression $\lambda_r^{\mathrm{tail}} = \lambda_\infty (1 - k / r)$. -/
theorem lambdaTail_eq_lambdaInf_mul {ω σ : ℝ} {k r : ℕ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hkσ : (k : ℝ) ≠ σ) :
    lambdaTail ω σ k r = lambdaInf ω σ k * (1 - (k : ℝ) / r) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  rw [lambdaTail_def, lambdaInf_def]
  field_simp

/-- Relation $\lambda_{2k}^{\mathrm{tail}} = \frac{1}{2}\lambda_\infty$. -/
theorem lambdaTail_two_mul {ω σ : ℝ} {k : ℕ} (hk : k ≠ 0) (hkσ : (k : ℝ) ≠ σ) :
    lambdaTail ω σ k (2 * k) = lambdaInf ω σ k / 2 := by
  have hk2 : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [lambdaTail_eq_lambdaInf_mul hk hk2 hkσ]
  push_cast
  field_simp
  ring

/-- Positivity of $\lambda_\infty$ for $\omega < 0$, $k \ge 1$, and $k > \sigma$. -/
theorem lambdaInf_pos {ω σ : ℝ} {k : ℕ} (hω : ω < 0) (hk : 1 ≤ k) (hkσ : σ < (k : ℝ)) :
    0 < lambdaInf ω σ k := by
  rw [lambdaInf_def]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (neg_pos.mpr hω) (mul_pos hk0 (sub_pos.mpr hkσ))

/-- Decomposition $\mathcal{D}_r(\lambda) = \mathcal{D}_\infty(\lambda) + \omega / r$ for
$r \neq 0$. -/
theorem tailSymbol_eq_tailLimitSymbol_add {ω σ : ℝ} {k : ℕ} {r : ℤ} (hr : r ≠ 0) (lam : ℝ) :
    tailSymbol ω σ k r lam = tailLimitSymbol ω σ k lam + ω / r := by
  rw [tailSymbol_def, OmegaSymbol_apply hr, tailLimitSymbol_def]
  ring

/-- Vanishing of the limiting tail symbol $\mathcal{D}_\infty(\lambda_\infty) = 0$. -/
theorem tailLimitSymbol_lambdaInf {ω σ : ℝ} {k : ℕ} (hkσ : (k : ℝ) ≠ σ) :
    tailLimitSymbol ω σ k (lambdaInf ω σ k) = 0 := by
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  rw [tailLimitSymbol_def, lambdaInf_def]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp
    ring

/-- Evaluation $\mathcal{D}_r(\lambda_\infty) = \omega / r$ for $r \neq 0$ and $k \neq \sigma$. -/
theorem tailSymbol_lambdaInf {ω σ : ℝ} {k : ℕ} {r : ℤ} (hr : r ≠ 0) (hkσ : (k : ℝ) ≠ σ) :
    tailSymbol ω σ k r (lambdaInf ω σ k) = ω / r := by
  rw [tailSymbol_eq_tailLimitSymbol_add hr, tailLimitSymbol_lambdaInf hkσ, zero_add]

/-- Characterization $\mathcal{D}_r(\lambda) = 0 \iff \lambda = \lambda_r^{\mathrm{tail}}$
for $k \neq 0$, $r \neq 0$, and $k \neq \sigma$. -/
theorem tailSymbol_eq_zero_iff {ω σ : ℝ} {k r : ℕ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hkσ : (k : ℝ) ≠ σ) (lam : ℝ) :
    tailSymbol ω σ k (r : ℤ) lam = 0 ↔ lam = lambdaTail ω σ k r := by
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  have hsub : tailSymbol ω σ k (r : ℤ) lam =
      ((k : ℝ) - σ) * (lambdaTail ω σ k r - lam) := by
    have h := tailSymbol_lambdaTail (ω := ω) hk hr hkσ
    rw [tailSymbol_def] at h ⊢
    linarith
  rw [hsub, mul_eq_zero, or_iff_right hks0, sub_eq_zero, eq_comm]

/-- Characterization $\mathcal{D}_\infty(\lambda) = 0 \iff \lambda = \lambda_\infty$
for $k \neq \sigma$. -/
theorem tailLimitSymbol_eq_zero_iff {ω σ : ℝ} {k : ℕ} (hkσ : (k : ℝ) ≠ σ) (lam : ℝ) :
    tailLimitSymbol ω σ k lam = 0 ↔ lam = lambdaInf ω σ k := by
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  have hsub : tailLimitSymbol ω σ k lam = ((k : ℝ) - σ) * (lambdaInf ω σ k - lam) := by
    have h := tailLimitSymbol_lambdaInf (ω := ω) hkσ
    rw [tailLimitSymbol_def] at h ⊢
    linarith
  rw [hsub, mul_eq_zero, or_iff_right hks0, sub_eq_zero, eq_comm]

/-- Convergence $\lambda_r^{\mathrm{tail}} \to \lambda_\infty$ as $r \to \infty$. -/
theorem tendsto_lambdaTail_lambdaInf (ω σ : ℝ) (k : ℕ) :
    Tendsto (lambdaTail ω σ k) atTop (𝓝 (lambdaInf ω σ k)) := by
  by_cases hdeg : k = 0 ∨ (k : ℝ) = σ
  · have hzero : lambdaInf ω σ k = 0 := by
      rw [lambdaInf_def]
      rcases hdeg with rfl | hks
      · simp
      · simp [hks]
    have hfun : lambdaTail ω σ k = fun _ ↦ 0 := by
      ext r
      rw [lambdaTail_def]
      rcases hdeg with rfl | hks
      · simp
      · simp [hks]
    rw [hzero, hfun]
    exact tendsto_const_nhds
  · push Not at hdeg
    have hinv : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun r : ℕ ↦ lambdaInf ω σ k * (1 - (k : ℝ) * (r : ℝ)⁻¹)) atTop
        (𝓝 (lambdaInf ω σ k * (1 - (k : ℝ) * 0))) :=
      (tendsto_const_nhds.sub (hinv.const_mul (k : ℝ))).const_mul (lambdaInf ω σ k)
    simp only [mul_zero, sub_zero, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : r ≠ 0 := by omega
    rw [lambdaTail_eq_lambdaInf_mul hdeg.1 hr0 hdeg.2, div_eq_mul_inv]

/-- Convergence $\mathcal{D}_r(\lambda) \to \mathcal{D}_\infty(\lambda)$ as $r \to \infty$. -/
theorem tendsto_tailSymbol_tailLimitSymbol (ω σ : ℝ) (k : ℕ) (lam : ℝ) :
    Tendsto (fun r : ℤ ↦ tailSymbol ω σ k r lam) atTop (𝓝 (tailLimitSymbol ω σ k lam)) := by
  have hinv : Tendsto (fun r : ℤ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  have hadd : Tendsto (fun r : ℤ ↦ tailLimitSymbol ω σ k lam + ω * (r : ℝ)⁻¹) atTop
      (𝓝 (tailLimitSymbol ω σ k lam + ω * 0)) :=
    tendsto_const_nhds.add (hinv.const_mul ω)
  simp only [mul_zero, add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℤ)] with r hr
  rw [tailSymbol_eq_tailLimitSymbol_add (by omega : r ≠ 0), div_eq_mul_inv]

/-- Monotonicity of $r \mapsto \lambda_r^{\mathrm{tail}}$ for $r \ge 1$ when $\omega < 0$,
$k \ge 1$, and $k > \sigma$. -/
theorem lambdaTail_mono {ω σ : ℝ} {k r₁ r₂ : ℕ} (hω : ω < 0) (hk : 1 ≤ k) (hkσ : σ < (k : ℝ))
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    lambdaTail ω σ k r₁ ≤ lambdaTail ω σ k r₂ := by
  have hk0 : k ≠ 0 := by omega
  have hr10 : r₁ ≠ 0 := by omega
  have hr20 : r₂ ≠ 0 := by omega
  have hks0 : (k : ℝ) ≠ σ := hkσ.ne'
  rw [lambdaTail_eq_lambdaInf_mul hk0 hr10 hks0, lambdaTail_eq_lambdaInf_mul hk0 hr20 hks0]
  have hinf := lambdaInf_pos hω hk hkσ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hr1pos : (0 : ℝ) < r₁ := by exact_mod_cast hr₁
  have hle : (r₁ : ℝ) ≤ r₂ := by exact_mod_cast hr
  have hdiv : (k : ℝ) / r₂ ≤ (k : ℝ) / r₁ :=
    div_le_div_of_nonneg_left hkpos.le hr1pos hle
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) hinf.le

/-- Strict upper bound $\lambda_r^{\mathrm{tail}} < \lambda_\infty$ for $r \ge 1$ when $\omega < 0$,
$k \ge 1$, and $k > \sigma$. -/
theorem lambdaTail_lt_lambdaInf {ω σ : ℝ} {k r : ℕ} (hω : ω < 0) (hk : 1 ≤ k)
    (hkσ : σ < (k : ℝ)) (hr : 1 ≤ r) :
    lambdaTail ω σ k r < lambdaInf ω σ k := by
  have hk0 : k ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hks0 : (k : ℝ) ≠ σ := hkσ.ne'
  rw [lambdaTail_eq_lambdaInf_mul hk0 hr0 hks0]
  have hinf := lambdaInf_pos hω hk hkσ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdiv : 0 < (k : ℝ) / r := div_pos hkpos hrpos
  nlinarith

/-- Explicit evaluation of $P_n(\lambda_{2k}^{\mathrm{tail}})$. -/
theorem quadPn_lambdaTail_two_mul {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k)
    (hkσ : (k : ℝ) ≠ σ) :
    quadPn ω σ k n (lambdaTail ω σ k (2 * k)) =
      -(ω ^ 2 * (2 * (k : ℝ) + n - 4 * σ)) /
        (4 * (k : ℝ) ^ 2 * ((k : ℝ) - σ) ^ 2 * (2 * k - n)) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hkr, hnr, hpr, hpr'⟩ := denom_parts_ne_zero hn hnk
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  rw [lambdaTail_two_mul hk0 hkσ, lambdaInf_def, quadPn_def]
  field

/-- Explicit evaluation of $P_n(\lambda_\infty)$. -/
theorem quadPn_lambdaInf {ω σ : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) (hkσ : (k : ℝ) ≠ σ) :
    quadPn ω σ k n (lambdaInf ω σ k) =
      -(ω ^ 2 * (((k : ℝ) - σ) ^ 2 + n * (n - 2 * σ))) /
        ((k : ℝ) ^ 2 * n * (2 * k - n) * ((k : ℝ) - σ) ^ 2) := by
  obtain ⟨hkr, hnr, hpr, hpr'⟩ := denom_parts_ne_zero hn hnk
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  rw [lambdaInf_def, quadPn_def]
  field

/-- Strict negativity $P_n(\lambda_{2k}^{\mathrm{tail}}) < 0$ for $\omega \neq 0$,
$\sigma \in \{0, 1\}$, $1 \le n < k$, and $k > \sigma$. -/
theorem quadPn_lambdaTail_two_mul_neg {ω σ : ℝ} {k n : ℕ} (hω : ω ≠ 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ)) :
    quadPn ω σ k n (lambdaTail ω σ k (2 * k)) < 0 := by
  rw [quadPn_lambdaTail_two_mul hn hnk hkσ.ne']
  have hnum : 0 < ω ^ 2 * (2 * (k : ℝ) + n - 4 * σ) := by
    have hw2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have hlin : 0 < 2 * (k : ℝ) + n - 4 * σ := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rcases hσ with rfl | rfl
      · have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
        linarith
      · have hk1 : 1 < k := Nat.cast_lt.mp (by simpa only [Nat.cast_one] using hkσ)
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        linarith
    exact mul_pos hw2 hlin
  have hden : 0 < 4 * (k : ℝ) ^ 2 * ((k : ℝ) - σ) ^ 2 * (2 * k - n) := by
    have hk0 : (0 : ℝ) < k := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have hks : 0 < ((k : ℝ) - σ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hkσ)
    have hpr : 0 < 2 * (k : ℝ) - n := by
      have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
      linarith
    positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- Non-positivity $P_n(\lambda_\infty) \le 0$ for $\omega \neq 0$, $\sigma \in \{0, 1\}$,
$1 \le n < k$, and $k > \sigma$, with vanishing iff $(k, n, \sigma) = (2, 1, 1)$. -/
theorem quadPn_lambdaInf_nonpos_and_eq_zero_iff {ω σ : ℝ} {k n : ℕ} (hω : ω ≠ 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ)) :
    quadPn ω σ k n (lambdaInf ω σ k) ≤ 0 ∧
      (quadPn ω σ k n (lambdaInf ω σ k) = 0 ↔ k = 2 ∧ n = 1 ∧ σ = 1) := by
  rw [quadPn_lambdaInf hn hnk hkσ.ne']
  have hw2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have hden : 0 < (k : ℝ) ^ 2 * n * (2 * k - n) * ((k : ℝ) - σ) ^ 2 := by
    have hk0 : (0 : ℝ) < k := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hks : 0 < ((k : ℝ) - σ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hkσ)
    have hpr : 0 < 2 * (k : ℝ) - n := by
      have hnk' : (n : ℝ) < k := by exact_mod_cast hnk
      linarith
    positivity
  have hbrack : 0 ≤ ((k : ℝ) - σ) ^ 2 + n * (n - 2 * σ) ∧
      (((k : ℝ) - σ) ^ 2 + n * (n - 2 * σ) = 0 ↔ k = 2 ∧ n = 1 ∧ σ = 1) := by
    rcases hσ with rfl | rfl
    · have hk0 : (0 : ℝ) < k := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hpos : 0 < ((k : ℝ) - 0) ^ 2 + n * (n - 2 * 0) := by nlinarith
      refine ⟨hpos.le, ?_⟩
      constructor
      · intro h
        linarith
      · rintro ⟨_, _, h01⟩
        norm_num at h01
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · have hk1 : 1 < k := Nat.cast_lt.mp (by simpa only [Nat.cast_one] using hkσ)
        have hk2 : 2 ≤ k := by omega
        rcases eq_or_lt_of_le hk2 with rfl | hk3
        · norm_num
        · have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          have hpos : 0 < ((k : ℝ) - 1) ^ 2 + ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 2 * 1) := by
            push_cast
            nlinarith
          refine ⟨hpos.le, ?_⟩
          constructor
          · intro h
            push_cast at hpos h
            linarith
          · rintro ⟨rfl, _, _⟩
            omega
      · have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hk3' : (3 : ℝ) ≤ k := by
          have : 3 ≤ k := by omega
          exact_mod_cast this
        have hpos : 0 < ((k : ℝ) - 1) ^ 2 + n * (n - 2 * 1) := by nlinarith
        refine ⟨hpos.le, ?_⟩
        constructor
        · intro h
          linarith
        · rintro ⟨_, rfl, _⟩
          omega
  constructor
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hw2.le hbrack.1)) hden.le
  · rw [div_eq_zero_iff, or_iff_left hden.ne', neg_eq_zero, mul_eq_zero,
      or_iff_right hw2.ne', hbrack.2]

/-- Ordering $\lambda_-^{(n)} < \lambda_{2k}^{\mathrm{tail}} \le \lambda_r^{\mathrm{tail}} <
\lambda_\infty \le \lambda_+^{(n)}$ for $\omega < 0$, $\sigma \in \{0, 1\}$, $1 \le n < k$,
$k > \sigma$, and every $r \ge 2k$. -/
theorem lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus {ω σ : ℝ} {k n r : ℕ}
    (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ))
    (hr : 2 * k ≤ r) :
    lambdaMinus ω σ k n < lambdaTail ω σ k (2 * k) ∧
      lambdaTail ω σ k (2 * k) ≤ lambdaTail ω σ k r ∧
      lambdaTail ω σ k r < lambdaInf ω σ k ∧
      lambdaInf ω σ k ≤ lambdaPlus ω σ k n := by
  have hk : 1 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  have h2k : 1 ≤ 2 * k := by omega
  have hP2k : quadPn ω σ k n (lambdaTail ω σ k (2 * k)) < 0 :=
    quadPn_lambdaTail_two_mul_neg hω.ne hσ hn hnk hkσ
  have h1 : lambdaMinus ω σ k n < lambdaTail ω σ k (2 * k) :=
    ((quadPn_lt_zero_iff hω hσ hn hnk _).mp hP2k).1
  have h2 : lambdaTail ω σ k (2 * k) ≤ lambdaTail ω σ k r :=
    lambdaTail_mono hω hk hkσ h2k hr
  have h3 : lambdaTail ω σ k r < lambdaInf ω σ k :=
    lambdaTail_lt_lambdaInf hω hk hkσ hr1
  have hPinf := (quadPn_lambdaInf_nonpos_and_eq_zero_iff hω.ne hσ hn hnk hkσ).1
  have h4 : lambdaInf ω σ k ≤ lambdaPlus ω σ k n := by
    rcases lt_or_eq_of_le hPinf with hlt | heq
    · exact ((quadPn_lt_zero_iff hω hσ hn hnk _).mp hlt).2.le
    · rcases (quadPn_eq_zero_iff hσ hn hnk _).mp heq with hmin | hpl
      · exfalso
        have hlt_inf : lambdaMinus ω σ k n < lambdaInf ω σ k :=
          lt_trans h1 (lt_of_le_of_lt h2 h3)
        linarith
      · exact hpl.le
  exact ⟨h1, h2, h3, h4⟩

/-- Exact characterization $\lambda_\infty = \lambda_+^{(n)} \iff (k, n, \sigma) = (2, 1, 1)$
when $\omega < 0$, $\sigma \in \{0, 1\}$, $1 \le n < k$, and $k > \sigma$. -/
theorem lambdaInf_eq_lambdaPlus_iff {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ)) :
    lambdaInf ω σ k = lambdaPlus ω σ k n ↔ k = 2 ∧ n = 1 ∧ σ = 1 := by
  have hzero_iff := (quadPn_lambdaInf_nonpos_and_eq_zero_iff hω.ne hσ hn hnk hkσ).2
  rw [← hzero_iff]
  constructor
  · intro heq
    rw [heq]
    exact quadPn_lambdaPlus hσ hn hnk
  · intro hP0
    rcases (quadPn_eq_zero_iff hσ hn hnk _).mp hP0 with hmin | hpl
    · exfalso
      have hord := lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus
        hω hσ hn hnk hkσ (le_refl (2 * k))
      linarith
    · exact hpl

/-- Strict inequality $\lambda_\infty < \lambda_+^{(n)}$ away from $(k, n, \sigma) = (2, 1, 1)$. -/
theorem lambdaInf_lt_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℝ))
    (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ)) (hnot : ¬ (k = 2 ∧ n = 1 ∧ σ = 1)) :
    lambdaInf ω σ k < lambdaPlus ω σ k n := by
  have hle := (lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus
    hω hσ hn hnk hkσ (le_refl (2 * k))).2.2.2
  have hne : lambdaInf ω σ k ≠ lambdaPlus ω σ k n :=
    mt (lambdaInf_eq_lambdaPlus_iff hω hσ hn hnk hkσ).mp hnot
  exact lt_of_le_of_ne hle hne

private lemma tailSymbol_sub_eq {ω σ : ℝ} {k : ℕ} {r : ℤ} (hr : r ≠ 0) (hk : k ≠ 0)
    (hkσ : (k : ℝ) ≠ σ) (lam : ℝ) :
    tailSymbol ω σ k r lam =
      ((k : ℝ) - σ) * (lambdaInf ω σ k * (1 - (k : ℝ) / r) - lam) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hr0 : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hks0 : (k : ℝ) - σ ≠ 0 := sub_ne_zero.mpr hkσ
  rw [tailSymbol_def, OmegaSymbol_apply hr, lambdaInf_def]
  field_simp
  ring

private lemma tailTailBound {ω σ : ℝ} {k : ℕ} {r : ℤ} (hω : ω < 0) (hk : 1 ≤ k)
    (hkσ : σ < (k : ℝ)) (hr : (2 * k : ℤ) ≤ r) :
    lambdaTail ω σ k (2 * k) ≤ lambdaInf ω σ k * (1 - (k : ℝ) / r) ∧
      lambdaInf ω σ k * (1 - (k : ℝ) / r) < lambdaInf ω σ k := by
  have hk0 : k ≠ 0 := by omega
  have hks0 : (k : ℝ) ≠ σ := hkσ.ne'
  rw [lambdaTail_two_mul hk0 hks0]
  have hinf := lambdaInf_pos hω hk hkσ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hr2k : 2 * (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hdiv_pos : 0 < (k : ℝ) / r := div_pos hkpos hrpos
  have hdiv_le : (k : ℝ) / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hrpos two_pos]
    linarith
  constructor <;> nlinarith

/-- Uniform tail gap $\exists \gamma > 0, \forall r \ge 2k,\ \gamma \le
|\mathcal{D}_r(\lambda_-^{(n)})|$ for $\omega < 0$, $\sigma \in \{0, 1\}$, $1 \le n < k$,
and $k > \sigma$. -/
theorem exists_tailGap_lambdaMinus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ)) :
    ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r →
      γ ≤ |tailSymbol ω σ k r (lambdaMinus ω σ k n)| := by
  have hk : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hord := (lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus
    hω hσ hn hnk hkσ (le_refl (2 * k))).1
  have hks : 0 < (k : ℝ) - σ := sub_pos.mpr hkσ
  refine ⟨((k : ℝ) - σ) * (lambdaTail ω σ k (2 * k) - lambdaMinus ω σ k n),
    mul_pos hks (sub_pos.mpr hord), fun r hr ↦ ?_⟩
  have hrz : r ≠ 0 := by omega
  rw [tailSymbol_sub_eq hrz hk0 hkσ.ne']
  have htb := (tailTailBound hω hk hkσ hr).1
  have hpos : 0 < ((k : ℝ) - σ) * (lambdaInf ω σ k * (1 - (k : ℝ) / r) - lambdaMinus ω σ k n) :=
    mul_pos hks (by linarith)
  rw [abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (by linarith) hks.le

/-- Infimum form of the uniform tail gap at $\lambda_-^{(n)}$. -/
theorem tailGap_iInf_pos_lambdaMinus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ)) :
    0 < ⨅ r : {r : ℤ // (2 * k : ℤ) ≤ r},
      |tailSymbol ω σ k r.1 (lambdaMinus ω σ k n)| := by
  rcases exists_tailGap_lambdaMinus hω hσ hn hnk hkσ with ⟨γ, hγ_pos, hγ⟩
  have : Nonempty {r : ℤ // (2 * k : ℤ) ≤ r} := ⟨⟨2 * k, le_rfl⟩⟩
  exact lt_of_lt_of_le hγ_pos (le_ciInf fun r ↦ hγ r.1 r.2)

/-- Uniform tail gap $\exists \gamma > 0, \forall r \ge 2k,\ \gamma \le
|\mathcal{D}_r(\lambda_+^{(n)})|$ for $\omega < 0$, $\sigma \in \{0, 1\}$, $1 \le n < k$,
$k > \sigma$, outside the exceptional case $(k, n, \sigma) = (2, 1, 1)$. -/
theorem exists_tailGap_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ))
    (hnot : ¬ (k = 2 ∧ n = 1 ∧ σ = 1)) :
    ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r →
      γ ≤ |tailSymbol ω σ k r (lambdaPlus ω σ k n)| := by
  have hk : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hlt := lambdaInf_lt_lambdaPlus hω hσ hn hnk hkσ hnot
  have hks : 0 < (k : ℝ) - σ := sub_pos.mpr hkσ
  refine ⟨((k : ℝ) - σ) * (lambdaPlus ω σ k n - lambdaInf ω σ k),
    mul_pos hks (sub_pos.mpr hlt), fun r hr ↦ ?_⟩
  have hrz : r ≠ 0 := by omega
  rw [tailSymbol_sub_eq hrz hk0 hkσ.ne']
  have htb := (tailTailBound hω hk hkσ hr).2
  have hneg : ((k : ℝ) - σ) * (lambdaInf ω σ k * (1 - (k : ℝ) / r) - lambdaPlus ω σ k n) < 0 :=
    mul_neg_of_pos_of_neg hks (by linarith)
  rw [abs_of_neg hneg]
  nlinarith

/-- Infimum form of the uniform tail gap at $\lambda_+^{(n)}$ away from $(2, 1, 1)$. -/
theorem tailGap_iInf_pos_lambdaPlus {ω σ : ℝ} {k n : ℕ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ))
    (hnot : ¬ (k = 2 ∧ n = 1 ∧ σ = 1)) :
    0 < ⨅ r : {r : ℤ // (2 * k : ℤ) ≤ r},
      |tailSymbol ω σ k r.1 (lambdaPlus ω σ k n)| := by
  rcases exists_tailGap_lambdaPlus hω hσ hn hnk hkσ hnot with ⟨γ, hγ_pos, hγ⟩
  have : Nonempty {r : ℤ // (2 * k : ℤ) ≤ r} := ⟨⟨2 * k, le_rfl⟩⟩
  exact lt_of_lt_of_le hγ_pos (le_ciInf fun r ↦ hγ r.1 r.2)

/-- Uniform tail gap for any $\lambda_c \in \{\lambda_-^{(n)}, \lambda_+^{(n)}\}$ away from
the single exception $\lambda_c = \lambda_+^{(1)}$ at $(k, n, \sigma) = (2, 1, 1)$. -/
theorem exists_tailGap_of_mem_roots {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ))
    (hlam : lam_c ∈ ({lambdaMinus ω σ k n, lambdaPlus ω σ k n} : Set ℝ))
    (hnot : ¬ (k = 2 ∧ n = 1 ∧ σ = 1 ∧ lam_c = lambdaPlus ω σ k n)) :
    ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r → γ ≤ |tailSymbol ω σ k r lam_c| := by
  rcases hlam with rfl | rfl
  · exact exists_tailGap_lambdaMinus hω hσ hn hnk hkσ
  · exact exists_tailGap_lambdaPlus hω hσ hn hnk hkσ fun ⟨hk2, hn1, hσ1⟩ ↦
      hnot ⟨hk2, hn1, hσ1, rfl⟩

/-- Infimum form of the uniform tail gap for $\lambda_c \in \{\lambda_-^{(n)}, \lambda_+^{(n)}\}$
outside $(k, n, \sigma) = (2, 1, 1)$ at $\lambda_+^{(1)}$. -/
theorem tailGap_iInf_pos_of_mem_roots {ω σ : ℝ} {k n : ℕ} {lam_c : ℝ} (hω : ω < 0)
    (hσ : σ ∈ ({0, 1} : Set ℝ)) (hn : 1 ≤ n) (hnk : n < k) (hkσ : σ < (k : ℝ))
    (hlam : lam_c ∈ ({lambdaMinus ω σ k n, lambdaPlus ω σ k n} : Set ℝ))
    (hnot : ¬ (k = 2 ∧ n = 1 ∧ σ = 1 ∧ lam_c = lambdaPlus ω σ k n)) :
    0 < ⨅ r : {r : ℤ // (2 * k : ℤ) ≤ r}, |tailSymbol ω σ k r.1 lam_c| := by
  rcases exists_tailGap_of_mem_roots hω hσ hn hnk hkσ hlam hnot with ⟨γ, hγ_pos, hγ⟩
  have : Nonempty {r : ℤ // (2 * k : ℤ) ≤ r} := ⟨⟨2 * k, le_rfl⟩⟩
  exact lt_of_lt_of_le hγ_pos (le_ciInf fun r ↦ hγ r.1 r.2)

/-- General uniform tail gap from pointwise non-vanishing and
$\mathcal{D}_\infty(\lambda) \neq 0$. -/
theorem exists_tailGap_of_forall_ne_of_tailLimit_ne {ω σ : ℝ} {k : ℕ} {lam : ℝ}
    (hlim : tailLimitSymbol ω σ k lam ≠ 0)
    (hpt : ∀ r : ℤ, (2 * k : ℤ) ≤ r → tailSymbol ω σ k r lam ≠ 0) :
    ∃ γ > 0, ∀ r : ℤ, (2 * k : ℤ) ≤ r → γ ≤ |tailSymbol ω σ k r lam| := by
  have hlim_pos : 0 < |tailLimitSymbol ω σ k lam| := abs_pos.mpr hlim
  have htend := (tendsto_tailSymbol_tailLimitSymbol ω σ k lam).abs
  have hev : ∀ᶠ r : ℤ in atTop,
      |tailLimitSymbol ω σ k lam| / 2 ≤ |tailSymbol ω σ k r lam| := by
    have hmem : Set.Ici (|tailLimitSymbol ω σ k lam| / 2) ∈ 𝓝 (|tailLimitSymbol ω σ k lam|) :=
      Ici_mem_nhds (by linarith)
    exact htend.eventually hmem
  rcases eventually_atTop.mp hev with ⟨R, hR⟩
  let M : ℤ := max (2 * k : ℤ) R
  have hM : (2 * k : ℤ) ≤ M := le_max_left _ _
  let S : Finset ℤ := Finset.Ico (2 * k : ℤ) M
  by_cases hS : S.Nonempty
  · have hpos : ∀ r ∈ S, 0 < |tailSymbol ω σ k r lam| := fun r hr ↦
      abs_pos.mpr (hpt r (Finset.mem_Ico.mp hr).1)
    let γ : ℝ := min (|tailLimitSymbol ω σ k lam| / 2)
      (S.inf' hS fun r ↦ |tailSymbol ω σ k r lam|)
    have hγ_pos : 0 < γ :=
      lt_min (by linarith) ((Finset.lt_inf'_iff hS).mpr hpos)
    refine ⟨γ, hγ_pos, fun r hr ↦ ?_⟩
    by_cases hlt : r < M
    · have hrS : r ∈ S := Finset.mem_Ico.mpr ⟨hr, hlt⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le _ hrS)
    · have hrM : R ≤ r := le_trans (le_max_right _ _) (not_lt.mp hlt)
      exact le_trans (min_le_left _ _) (hR r hrM)
  · refine ⟨|tailLimitSymbol ω σ k lam| / 2, by linarith, fun r hr ↦ ?_⟩
    have hnot : ¬ r < M := fun hlt ↦ hS ⟨r, Finset.mem_Ico.mpr ⟨hr, hlt⟩⟩
    exact hR r (le_trans (le_max_right _ _) (not_lt.mp hnot))

/-! ### 4. Non-Resonance Criterion and Resonant Example -/

/-- The rescaled monic quadratic $\widetilde{P}_n(\mu) =
\mu^2 - \frac{2(k + n - \sigma)}{kn(2k - n)}\mu + \frac{1}{k^2 n(2k - n)}$ for
$\lambda = |\omega|\mu$. -/
def scaledQuadPn (k n : ℕ) (σ μ : ℝ) : ℝ :=
  μ ^ 2 - (2 * ((k : ℝ) + n - σ) / ((k : ℝ) * n * (2 * k - n))) * μ +
    1 / ((k : ℝ) ^ 2 * n * (2 * k - n))

theorem scaledQuadPn_def (k n : ℕ) (σ μ : ℝ) :
    scaledQuadPn k n σ μ =
      μ ^ 2 - (2 * ((k : ℝ) + n - σ) / ((k : ℝ) * n * (2 * k - n))) * μ +
        1 / ((k : ℝ) ^ 2 * n * (2 * k - n)) := (rfl)

/-- Scaling relation $P_n(-\omega \mu) = \omega^2 \widetilde{P}_n(\mu)$. -/
theorem quadPn_neg_mul (ω σ : ℝ) (k n : ℕ) (μ : ℝ) :
    quadPn ω σ k n (-ω * μ) = ω ^ 2 * scaledQuadPn k n σ μ := by
  rw [quadPn_def, scaledQuadPn_def]
  ring

private lemma isSquare_of_rat_sq {m : ℤ} {r : ℚ} (hr : r ^ 2 = (m : ℚ)) : IsSquare m := by
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = (m : ℚ) := by
    rwa [Rat.num_div_den]
  have hint : (r.num : ℤ) ^ 2 = m * (r.den : ℤ) ^ 2 := by
    have hq' : ((r.num : ℤ) : ℚ) ^ 2 = ((m * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      rw [div_pow] at hq
      have h2 : (r.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
      field_simp at hq ⊢
      push_cast
      linarith
    exact Int.cast_injective hq'
  have hnat : r.num.natAbs ^ 2 = m.natAbs * r.den ^ 2 := by
    have := congr_arg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd : r.den ∣ r.num.natAbs ^ 2 := by
    refine ⟨m.natAbs * r.den, ?_⟩
    rw [hnat]
    ring
  have hcop : r.den.Coprime (r.num.natAbs ^ 2) := (r.reduced.symm).pow_right 2
  have hden1 : r.den = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  refine ⟨r.num, ?_⟩
  rw [hden1] at hint
  simp only [Nat.cast_one, one_pow, mul_one] at hint
  nlinarith

/-- If $Q(k, n, \sigma)$ is not a perfect square, then every critical root
$\lambda_c \in \{\lambda_-^{(n)}, \lambda_+^{(n)}\}$ is non-resonant with all other
$2 \times 2$ blocks $M^{(q)}(\lambda_c)$ ($1 \le q < k$, $q \neq n$). -/
theorem det_blockMatrix_ne_zero_of_not_isSquare_polyDetQInt {ω : ℝ} {σ : ℤ} {k n q : ℕ}
    {lam_c : ℝ} (hω : ω < 0) (hσ : σ ∈ ({0, 1} : Set ℤ)) (hn : 1 ≤ n) (hnk : n < k)
    (hkσ : σ < (k : ℤ)) (hnsq : ¬ IsSquare (polyDetQInt (k : ℤ) (n : ℤ) σ))
    (hq : 1 ≤ q) (hqk : q < k) (hqn : q ≠ n)
    (hlam : lam_c ∈ ({lambdaMinus ω (σ : ℝ) k n, lambdaPlus ω (σ : ℝ) k n} : Set ℝ)) :
    (blockMatrix ω (σ : ℝ) k q lam_c).det ≠ 0 := by
  intro hdet
  have hσr : (σ : ℝ) ∈ ({0, 1} : Set ℝ) := by
    rcases hσ with rfl | rfl <;> simp
  have hq0 : quadPn ω (σ : ℝ) k q lam_c = 0 := by
    have hkn : -((k : ℝ) - q) ^ 2 ≠ 0 := by
      have hqk' : (q : ℝ) < k := by exact_mod_cast hqk
      nlinarith
    have hdet_eq : (blockMatrix ω (σ : ℝ) k q lam_c).det =
        -((k : ℝ) - q) ^ 2 * quadPn ω (σ : ℝ) k q lam_c :=
      det_blockMatrix_eq_neg_sq_mul_quadPn hq hqk lam_c
    rw [hdet, eq_comm, mul_eq_zero, or_iff_right hkn] at hdet_eq
    exact hdet_eq
  have hn0 : quadPn ω (σ : ℝ) k n lam_c = 0 := by
    rcases hlam with rfl | rfl
    · exact quadPn_lambdaMinus hσr hn hnk
    · exact quadPn_lambdaPlus hσr hn hnk
  let mu : ℝ := lam_c / (-ω)
  have hmu_eq : -ω * mu = lam_c := by
    dsimp [mu]
    exact mul_div_cancel₀ lam_c (neg_ne_zero.mpr hω.ne)
  have hsn : scaledQuadPn k n (σ : ℝ) mu = 0 := by
    have h := quadPn_neg_mul ω (σ : ℝ) k n mu
    rw [hmu_eq, hn0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hω.ne)
  have hsq : scaledQuadPn k q (σ : ℝ) mu = 0 := by
    have h := quadPn_neg_mul ω (σ : ℝ) k q mu
    rw [hmu_eq, hq0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hω.ne)
  let bn : ℚ := 2 * ((k : ℚ) + n - σ) / ((k : ℚ) * n * (2 * k - n))
  let cn : ℚ := 1 / ((k : ℚ) ^ 2 * n * (2 * k - n))
  let bq : ℚ := 2 * ((k : ℚ) + q - σ) / ((k : ℚ) * q * (2 * k - q))
  let cq : ℚ := 1 / ((k : ℚ) ^ 2 * q * (2 * k - q))
  have hmn_r : mu ^ 2 - (bn : ℝ) * mu + (cn : ℝ) = 0 := by
    simpa [scaledQuadPn_def, bn, cn] using hsn
  have hmq_r : mu ^ 2 - (bq : ℝ) * mu + (cq : ℝ) = 0 := by
    simpa [scaledQuadPn_def, bq, cq] using hsq
  have hdiff : ((bq - bn : ℚ) : ℝ) * mu = ((cq - cn : ℚ) : ℝ) := by
    push_cast
    linarith
  by_cases hbeq : bq = bn
  · have hceq_r : ((cq - cn : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
      rw [hbeq, sub_self, Rat.cast_zero, zero_mul] at hdiff
      rw [Rat.cast_zero]
      exact hdiff.symm
    have hceq : cq = cn := sub_eq_zero.mp (Rat.cast_injective hceq_r)
    dsimp [cq, cn] at hceq
    have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 1 ≤ k)
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq
    have hqk' : (q : ℚ) < k := by exact_mod_cast hqk
    have hkq_pos : (0 : ℚ) < (k : ℚ) ^ 2 * q * (2 * k - q) :=
      mul_pos (mul_pos (pow_pos hk0 2) hq0') (by linarith)
    have hn0' : (0 : ℚ) < n := by exact_mod_cast hn
    have hnk' : (n : ℚ) < k := by exact_mod_cast hnk
    have hkn_pos : (0 : ℚ) < (k : ℚ) ^ 2 * n * (2 * k - n) :=
      mul_pos (mul_pos (pow_pos hk0 2) hn0') (by linarith)
    have hden_eq : (k : ℚ) ^ 2 * q * (2 * k - q) = (k : ℚ) ^ 2 * n * (2 * k - n) := by
      have hinv : ((k : ℚ) ^ 2 * q * (2 * k - q))⁻¹ = ((k : ℚ) ^ 2 * n * (2 * k - n))⁻¹ := by
        simpa only [one_div] using hceq
      exact inv_inj.mp hinv
    have hk2 : (k : ℚ) ^ 2 ≠ 0 := (pow_pos hk0 2).ne'
    have hprod_q : (q : ℤ) * (2 * k - q) = (n : ℤ) * (2 * k - n) := by
      have h1 : (q : ℚ) * (2 * k - q) = (n : ℚ) * (2 * k - n) := by
        exact mul_left_cancel₀ hk2 (by linear_combination hden_eq)
      exact_mod_cast h1
    have hfac : ((q : ℤ) - n) * (2 * k - q - n) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  · have hbne_r : (bq : ℝ) - bn ≠ 0 := by
      have : bq - bn ≠ 0 := sub_ne_zero.mpr hbeq
      exact_mod_cast this
    let r : ℚ := (cq - cn) / (bq - bn)
    have hmu_rat : mu = (r : ℝ) := by
      dsimp [r]
      push_cast
      have hdiff' : ((bq : ℝ) - bn) * mu = (cq : ℝ) - cn := by
        push_cast at hdiff
        exact hdiff
      exact eq_div_of_mul_eq hbne_r (by rw [mul_comm]; exact hdiff')
    obtain ⟨hkr, hnr, hpr, hpr'⟩ := denom_parts_ne_zero hn hnk
    have hω0 : ω ≠ 0 := hω.ne
    have hwn : -ω ≠ 0 := (neg_pos.mpr hω).ne'
    have hmu_sqrt :
        ∃ s : ℚ, (s : ℝ) = Real.sqrt (polyDetQ k n (σ : ℝ)) := by
      rcases hlam with hlam_eq | hlam_eq
      · have hmu_f : mu = ((k : ℝ) + n - σ - Real.sqrt (polyDetQ k n (σ : ℝ))) /
            ((k : ℝ) * n * (2 * k - n)) := by
          dsimp [mu]
          rw [hlam_eq, lambdaMinus_def]
          field
        refine ⟨((k : ℚ) + n - σ) - r * ((k : ℚ) * n * (2 * k - n)), ?_⟩
        push_cast
        have h1 : ((k : ℝ) + n - σ - Real.sqrt (polyDetQ k n (σ : ℝ))) =
            mu * ((k : ℝ) * n * (2 * k - n)) := by
          rw [hmu_f]
          field
        rw [← hmu_rat]
        linarith
      · have hmu_f : mu = ((k : ℝ) + n - σ + Real.sqrt (polyDetQ k n (σ : ℝ))) /
            ((k : ℝ) * n * (2 * k - n)) := by
          dsimp [mu]
          rw [hlam_eq, lambdaPlus_def]
          field
        refine ⟨r * ((k : ℚ) * n * (2 * k - n)) - ((k : ℚ) + n - σ), ?_⟩
        push_cast
        have h1 : ((k : ℝ) + n - σ + Real.sqrt (polyDetQ k n (σ : ℝ))) =
            mu * ((k : ℝ) * n * (2 * k - n)) := by
          rw [hmu_f]
          field
        rw [← hmu_rat]
        linarith
    rcases hmu_sqrt with ⟨s, hs⟩
    have hq_pos : 0 < polyDetQInt (k : ℤ) (n : ℤ) σ :=
      polyDetQInt_pos_of_lt (by exact_mod_cast hn) hσ hkσ
    have hq_nonneg : 0 ≤ polyDetQ k n (σ : ℝ) := by
      rw [← polyDetQ_cast]
      exact_mod_cast hq_pos.le
    have hsq_r : (s : ℝ) ^ 2 = ((polyDetQInt (k : ℤ) (n : ℤ) σ : ℤ) : ℝ) := by
      rw [hs, Real.sq_sqrt hq_nonneg, polyDetQ_cast]
    have hsq_q : s ^ 2 = (polyDetQInt (k : ℤ) (n : ℤ) σ : ℚ) := by
      exact_mod_cast hsq_r
    exact hnsq (isSquare_of_rat_sq hsq_q)

/-- In Example $k = 7, \sigma = 0$, $Q(7, 4, 0) = 9^2$. -/
theorem polyDetQInt_seven_four_zero : polyDetQInt 7 4 0 = 9 ^ 2 := by
  rw [polyDetQInt_def]
  norm_num

/-- In Example $k = 7, \sigma = 0$, $Q(7, 6, 0) = 11^2$. -/
theorem polyDetQInt_seven_six_zero : polyDetQInt 7 6 0 = 11 ^ 2 := by
  rw [polyDetQInt_def]
  norm_num

/-- Coincidence $\lambda_+^{(4)} = -\omega / 14$ at $k = 7, \sigma = 0$. -/
theorem lambdaPlus_seven_four_zero (ω : ℝ) : lambdaPlus ω 0 7 4 = -ω / 14 := by
  rw [lambdaPlus_def]
  have hq : polyDetQ 7 4 0 = 9 ^ 2 := by
    rw [polyDetQ_def]
    norm_num
  rw [hq, Real.sqrt_sq (by norm_num)]
  norm_num
  ring

/-- Coincidence $\lambda_+^{(6)} = -\omega / 14$ at $k = 7, \sigma = 0$. -/
theorem lambdaPlus_seven_six_zero (ω : ℝ) : lambdaPlus ω 0 7 6 = -ω / 14 := by
  rw [lambdaPlus_def]
  have hq : polyDetQ 7 6 0 = 11 ^ 2 := by
    rw [polyDetQ_def]
    norm_num
  rw [hq, Real.sqrt_sq (by norm_num)]
  norm_num
  ring

/-- Explicit factored value $\widetilde{P}_q(1 / 14) = -\frac{(q - 4)(q - 6)}{196 q (14 - q)}$
for $1 \le q < 7$ at $k = 7, \sigma = 0$. -/
theorem scaledQuadPn_seven_zero {q : ℕ} (hq : 1 ≤ q) (hq7 : q < 7) :
    scaledQuadPn 7 q 0 (1 / 14) = -(((q : ℝ) - 4) * ((q : ℝ) - 6)) / (196 * q * (14 - q)) := by
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq7' : (q : ℝ) < 7 := by exact_mod_cast hq7
  have hpr : (14 : ℝ) - q ≠ 0 := by linarith
  have hpr2 : 2 * (7 : ℝ) - q ≠ 0 := by linarith
  rw [scaledQuadPn_def]
  push_cast
  field

/-- Explicit factored value of $P_q(-\omega / 14)$ for $1 \le q < 7$ at $k = 7, \sigma = 0$. -/
theorem quadPn_seven_zero {q : ℕ} (hq : 1 ≤ q) (hq7 : q < 7) (ω : ℝ) :
    quadPn ω 0 7 q (-ω / 14) =
      -(ω ^ 2 * ((q : ℝ) - 4) * ((q : ℝ) - 6)) / (196 * q * (14 - q)) := by
  have h := quadPn_neg_mul ω 0 7 q (1 / 14)
  have harg : -ω * (1 / 14) = -ω / 14 := by ring
  rw [harg, scaledQuadPn_seven_zero hq hq7] at h
  rw [h]
  ring

/-- At $k = 7, \sigma = 0, \lambda_c = -\omega / 14$ with $\omega < 0$, precisely the two blocks
$q = 4$ and $q = 6$ are singular among $1 \le q < 7$. -/
theorem det_blockMatrix_seven_zero_eq_zero_iff {ω : ℝ} (hω : ω < 0) {q : ℕ} (hq : 1 ≤ q)
    (hq7 : q < 7) :
    (blockMatrix ω 0 7 q (-ω / 14)).det = 0 ↔ q = 4 ∨ q = 6 := by
  rw [det_blockMatrix_eq_neg_sq_mul_quadPn hq hq7, quadPn_seven_zero hq hq7]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h14q : (14 : ℝ) - q ≠ 0 := by
    have : (q : ℝ) < 7 := by exact_mod_cast hq7
    linarith
  have h7q : (7 : ℝ) - q ≠ 0 := by
    have : (q : ℝ) < 7 := by exact_mod_cast hq7
    linarith
  constructor
  · intro h
    have hmul : -((7 : ℝ) - q) ^ 2 * (-(ω ^ 2 * ((q : ℝ) - 4) * ((q : ℝ) - 6))) = 0 := by
      have hd : (196 * (q : ℝ) * (14 - q)) ≠ 0 := by positivity
      rwa [mul_div_assoc', div_eq_zero_iff, or_iff_left hd] at h
    have hw2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω.ne
    have hsq : ((7 : ℝ) - q) ^ 2 ≠ 0 := pow_ne_zero 2 h7q
    rw [neg_mul_neg, mul_eq_zero] at hmul
    rcases hmul with hq0' | hrem
    · exact False.elim (hsq hq0')
    · rcases mul_eq_zero.mp hrem with h1 | h6
      · left
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hw2)
      · right
        exact_mod_cast sub_eq_zero.mp h6
  · rintro (rfl | rfl) <;> norm_num

/-- Simplicity (transversality) of the $q = 4$ root at $\lambda_c = -\omega / 14$ for $k = 7$,
$\sigma = 0$, and $\omega < 0$. -/
theorem deriv_det_blockMatrix_seven_four_zero_ne_zero {ω : ℝ} (hω : ω < 0) :
    deriv (fun lam ↦ (blockMatrix ω 0 7 4 lam).det) (-ω / 14) ≠ 0 := by
  rw [← lambdaPlus_seven_four_zero ω]
  exact deriv_det_blockMatrix_lambdaPlus_ne_zero hω (by simp) (by omega) (by omega)

/-- Simplicity (transversality) of the $q = 6$ root at $\lambda_c = -\omega / 14$ for $k = 7$,
$\sigma = 0$, and $\omega < 0$. -/
theorem deriv_det_blockMatrix_seven_six_zero_ne_zero {ω : ℝ} (hω : ω < 0) :
    deriv (fun lam ↦ (blockMatrix ω 0 7 6 lam).det) (-ω / 14) ≠ 0 := by
  rw [← lambdaPlus_seven_six_zero ω]
  exact deriv_det_blockMatrix_lambdaPlus_ne_zero hω (by simp) (by omega) (by omega)

/-- Evaluation $\lambda_\infty = -\omega / 49$ for $k = 7, \sigma = 0$. -/
theorem lambdaInf_seven_zero (ω : ℝ) : lambdaInf ω 0 7 = -ω / 49 := by
  rw [lambdaInf_def]
  norm_num

/-- Separation $\lambda_\infty < -\omega / 14$ for $k = 7, \sigma = 0$, and $\omega < 0$. -/
theorem lambdaInf_lt_seven_zero {ω : ℝ} (hω : ω < 0) : lambdaInf ω 0 7 < -ω / 14 := by
  rw [lambdaInf_seven_zero]
  linarith

/-- Uniform tail gap at $\lambda_c = -\omega / 14$ for $k = 7, \sigma = 0$, and $\omega < 0$. -/
theorem tailGap_iInf_pos_seven_zero {ω : ℝ} (hω : ω < 0) :
    0 < ⨅ r : {r : ℤ // (2 * 7 : ℤ) ≤ r}, |tailSymbol ω 0 7 r.1 (-ω / 14)| := by
  rw [← lambdaPlus_seven_four_zero ω]
  exact tailGap_iInf_pos_lambdaPlus (k := 7) (n := 4) hω (by simp) (by omega) (by omega)
    (by norm_num) (by simp)

end

end Papers.arxiv_2609_23145
end
