module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
public import Papers.arxiv_2602_15079.Definitions

/-!
# Linear Loss Decomposition and Quantum Cross-Class Trade-Offs

Formalization of the linear loss robust/non-robust decomposition, observable difference theorems
(Theorem 4 and two-perturbation extensions), single-qubit trade-off witnesses (Example 9), and
two-qubit cross-class proximity trade-offs and tie-boundary counterexamples (Example 10)
(`arXiv:2602.15079v1`, Section 3.2, `main.tex` L693--832) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex`, Section 3.2
(`\subsection{Linear loss}`, L693--832):
- Empirical linear loss and robust/non-robust decomposition (L696--734, Eqs. 702--703, 709--732):
  `empiricalLinearLoss`, `robustPartLinearLoss`, `nonRobustPartLinearLoss`,
  `empiricalLinearLoss_eq_weighted_sum`, `perturbed_empiricalLinearLoss_eq_weighted_sub`,
  `half_sub_empiricalLinearLoss_eq_nonRobustPart`, `half_sub_empiricalLinearLoss_eq_sum_compl`,
  `counterexample_literal_nonRobustPart_prefactor`.
- Theorem 4 and two-perturbation extension (L737--775, Eqs. 740, 744, 751--752, 765, 773):
  `quantumBinaryLinearLoss`, `quantumBinaryLinearLoss_eq_neg_half_re_trace`,
  `quantum_linearLoss_sub_eq`, `quantum_linearLoss_complex_sub_eq`,
  `twoPerturbation_empiricalLinearLoss_sub_eq`, `quantum_twoPerturbation_linearLoss_sub_eq`.
- Example 9 (L779--806, Eqs. 782--804): `qubitZeroProj`, `qubitOneProj`, `qubitCleanPos`,
  `qubitCleanNeg`, `qubitLiteralPertPos`, `qubitLiteralPertNeg`, `qubitSwappedPertPos`,
  `qubitSwappedPertNeg`, `qubit_example_states_are_densityMatrices`, `qubit_ensemble_averages_eq`,
  `qubit_literal_losses_eq`, `counterexample_qubit_literal_sign_minimizes_both`,
  `qubit_swapped_tradeoff`.
- Example 10 (L808--831, Eqs. 813--827, L830): `unnormSignLinearLoss`,
  `binaryPovmSignClassifier`, `binaryPovmConfidence`,
  `quantum_fourState_crossClass_signLinearLoss_neg`,
  `exists_twoQubit_nonAdversarial_crossClass_tradeoff`,
  `counterexample_example10_tie_boundary`.

## Formalization Notes

Discrepancies in `arXiv:2602.15079v1` documented with compiling counterexamples and sharp repairs
(see `README.md#formalization-notes`):
1. **Linear loss non-robust component Eqs. (723, 769) (L723, L769)**: literal prefactor
   $-(M - K)/M$ is a typographical slip for $-1/(M - K)$
   (`counterexample_literal_nonRobustPart_prefactor`).
2. **Example 9 perturbed loss Eq. (804) (L804--806)**: literal perturbed states give $+83/120$
   rather than $-83/120$ (`counterexample_qubit_literal_sign_minimizes_both`); swapping
   $|0\rangle\langle 0| \leftrightarrow |1\rangle\langle 1|$ in the perturbed states restores the
   intended trade-off (`qubit_swapped_tradeoff`).
3. **Example 10 tie boundary Eq. (818) (L816--828)**: non-strict proximity
   $\tau(\sigma_i^\pm, N(\sigma_i^\mp)) \le p(\sigma_i^\pm) - 1/2$ allows equality at the
   measurement tie boundary $\mathrm{Re}\,\mathrm{Tr}(E_1 N(\sigma_i)) = 1/2$, where
   $\tilde{L} = 0 \neq 4$ under any threshold tie-breaking rule
   (`counterexample_example10_tie_boundary`); strict inequality `<` restores $\tilde{L} = 4$
   (`quantum_fourState_crossClass_signLinearLoss_neg`,
   `exists_twoQubit_nonAdversarial_crossClass_tradeoff`).
-/

public section

open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2602_15079

/-! ### 1. Linear Loss Decomposition and Quantum Observable Difference Identities -/

section LinearLoss

/-- Empirical linear loss $L = -M^{-1} \sum_{i=1}^M c_i H(\sigma_i)$ on $M$ labeled examples. -/
noncomputable def empiricalLinearLoss (M : ℕ) (c Hσ : Fin M → ℝ) : ℝ :=
  -(M : ℝ)⁻¹ * ∑ i : Fin M, c i * Hσ i

lemma empiricalLinearLoss_def (M : ℕ) (c Hσ : Fin M → ℝ) :
    empiricalLinearLoss M c Hσ = -(M : ℝ)⁻¹ * ∑ i : Fin M, c i * Hσ i := by rfl

@[simp, grind =]
lemma empiricalLinearLoss_apply (M : ℕ) (c Hσ : Fin M → ℝ) :
    empiricalLinearLoss M c Hσ = -(M : ℝ)⁻¹ * ∑ i : Fin M, c i * Hσ i := by rfl

/-- Normalized linear loss on the subset $R$ of prediction-invariant (`robust') training examples:
$L_R = -|R|^{-1} \sum_{i \in R} c_i H(\sigma_i)$. -/
noncomputable def robustPartLinearLoss (M : ℕ) (R : Finset (Fin M)) (c Hσ : Fin M → ℝ) : ℝ :=
  -(R.card : ℝ)⁻¹ * ∑ i ∈ R, c i * Hσ i

lemma robustPartLinearLoss_def (M : ℕ) (R : Finset (Fin M)) (c Hσ : Fin M → ℝ) :
    robustPartLinearLoss M R c Hσ = -(R.card : ℝ)⁻¹ * ∑ i ∈ R, c i * Hσ i := by rfl

@[simp, grind =]
lemma robustPartLinearLoss_apply (M : ℕ) (R : Finset (Fin M)) (c Hσ : Fin M → ℝ) :
    robustPartLinearLoss M R c Hσ = -(R.card : ℝ)⁻¹ * ∑ i ∈ R, c i * Hσ i := by rfl

/-- Normalized linear loss on the complementary subset $R^c$ of sign-flipping (`non-robust')
training examples: $L_{\bar{R}} = -(M - |R|)^{-1} \sum_{i \in R^c} c_i H(\sigma_i)$. -/
noncomputable def nonRobustPartLinearLoss (M : ℕ) (R : Finset (Fin M)) (c Hσ : Fin M → ℝ) : ℝ :=
  -((M - R.card : ℕ) : ℝ)⁻¹ * ∑ i ∈ Rᶜ, c i * Hσ i

lemma nonRobustPartLinearLoss_def (M : ℕ) (R : Finset (Fin M)) (c Hσ : Fin M → ℝ) :
    nonRobustPartLinearLoss M R c Hσ = -((M - R.card : ℕ) : ℝ)⁻¹ * ∑ i ∈ Rᶜ, c i * Hσ i := by rfl

@[simp, grind =]
lemma nonRobustPartLinearLoss_apply (M : ℕ) (R : Finset (Fin M)) (c Hσ : Fin M → ℝ) :
    nonRobustPartLinearLoss M R c Hσ = -((M - R.card : ℕ) : ℝ)⁻¹ * ∑ i ∈ Rᶜ, c i * Hσ i := by rfl

/-- Weighted convex decomposition $L = (|R|/M) L_R + ((M - |R|)/M) L_{\bar{R}}$ when both $R$ and
$R^c$ are nonempty. -/
theorem empiricalLinearLoss_eq_weighted_sum {M : ℕ} (R : Finset (Fin M)) (c Hσ : Fin M → ℝ)
    (hK : 0 < R.card) (hKM : R.card < M) :
    empiricalLinearLoss M c Hσ =
      (R.card : ℝ) / M * robustPartLinearLoss M R c Hσ +
        ((M - R.card : ℕ) : ℝ) / M * nonRobustPartLinearLoss M R c Hσ := by
  have hKne : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hMKne : ((M - R.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hKM)
  have hsplit : (∑ i : Fin M, c i * Hσ i) =
      (∑ i ∈ R, c i * Hσ i) + ∑ i ∈ Rᶜ, c i * Hσ i :=
    (Finset.sum_add_sum_compl R fun i ↦ c i * Hσ i).symm
  rw [empiricalLinearLoss_def, robustPartLinearLoss_def, nonRobustPartLinearLoss_def, hsplit]
  field_simp [hKne, hMKne]
  ring

/-- Perturbed empirical linear loss decomposition
$\tilde{L} = (|R|/M) L_R - ((M - |R|)/M) L_{\bar{R}}$ when $H(\tilde{\sigma}_i) = H(\sigma_i)$
on $R$ and $H(\tilde{\sigma}_i) = -H(\sigma_i)$ on $R^c$. -/
theorem perturbed_empiricalLinearLoss_eq_weighted_sub {M : ℕ} (R : Finset (Fin M))
    (c Hσ Hpert : Fin M → ℝ) (hK : 0 < R.card) (hKM : R.card < M)
    (hR : ∀ i ∈ R, Hpert i = Hσ i) (hRc : ∀ i ∈ Rᶜ, Hpert i = -Hσ i) :
    empiricalLinearLoss M c Hpert =
      (R.card : ℝ) / M * robustPartLinearLoss M R c Hσ -
        ((M - R.card : ℕ) : ℝ) / M * nonRobustPartLinearLoss M R c Hσ := by
  have hKne : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hMKne : ((M - R.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hKM)
  have hsplit : (∑ i : Fin M, c i * Hpert i) =
      (∑ i ∈ R, c i * Hσ i) - ∑ i ∈ Rᶜ, c i * Hσ i := by
    rw [← Finset.sum_add_sum_compl R (fun i ↦ c i * Hpert i)]
    have h1 : ∑ i ∈ R, c i * Hpert i = ∑ i ∈ R, c i * Hσ i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hR i hi]
    have h2 : ∑ i ∈ Rᶜ, c i * Hpert i = -∑ i ∈ Rᶜ, c i * Hσ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hRc i hi, mul_neg]
    rw [h1, h2, sub_eq_add_neg]
  rw [empiricalLinearLoss_def, robustPartLinearLoss_def, nonRobustPartLinearLoss_def, hsplit]
  field_simp [hKne, hMKne]
  ring

/-- Non-robust loss gap $(L - \tilde{L}) / 2 = ((M - |R|) / M) L_{\bar{R}}$ for $0 < |R| < M$. -/
theorem half_sub_empiricalLinearLoss_eq_nonRobustPart {M : ℕ} (R : Finset (Fin M))
    (c Hσ Hpert : Fin M → ℝ) (hK : 0 < R.card) (hKM : R.card < M)
    (hR : ∀ i ∈ R, Hpert i = Hσ i) (hRc : ∀ i ∈ Rᶜ, Hpert i = -Hσ i) :
    (empiricalLinearLoss M c Hσ - empiricalLinearLoss M c Hpert) / 2 =
      ((M - R.card : ℕ) : ℝ) / M * nonRobustPartLinearLoss M R c Hσ := by
  rw [empiricalLinearLoss_eq_weighted_sum R c Hσ hK hKM,
    perturbed_empiricalLinearLoss_eq_weighted_sub R c Hσ Hpert hK hKM hR hRc]
  ring

/-- Division-free sum form $(L - \tilde{L}) / 2 = -M^{-1} \sum_{i \in R^c} c_i H(\sigma_i)$, valid
unconditionally for all $0 \le |R| \le M$ including boundary cases $R = \emptyset$ and
$R = \mathrm{univ}$. -/
theorem half_sub_empiricalLinearLoss_eq_sum_compl {M : ℕ} (R : Finset (Fin M))
    (c Hσ Hpert : Fin M → ℝ)
    (hR : ∀ i ∈ R, Hpert i = Hσ i) (hRc : ∀ i ∈ Rᶜ, Hpert i = -Hσ i) :
    (empiricalLinearLoss M c Hσ - empiricalLinearLoss M c Hpert) / 2 =
      -(M : ℝ)⁻¹ * ∑ i ∈ Rᶜ, c i * Hσ i := by
  have h1 : (∑ i : Fin M, c i * Hσ i) = (∑ i ∈ R, c i * Hσ i) + ∑ i ∈ Rᶜ, c i * Hσ i :=
    (Finset.sum_add_sum_compl R fun i ↦ c i * Hσ i).symm
  have h2 : (∑ i : Fin M, c i * Hpert i) = (∑ i ∈ R, c i * Hσ i) - ∑ i ∈ Rᶜ, c i * Hσ i := by
    rw [← Finset.sum_add_sum_compl R (fun i ↦ c i * Hpert i)]
    have hr : ∑ i ∈ R, c i * Hpert i = ∑ i ∈ R, c i * Hσ i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hR i hi]
    have hrc : ∑ i ∈ Rᶜ, c i * Hpert i = -∑ i ∈ Rᶜ, c i * Hσ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hRc i hi, mul_neg]
    rw [hr, hrc, sub_eq_add_neg]
  rw [empiricalLinearLoss_def, empiricalLinearLoss_def, h1, h2]
  ring

/-- Two-state counterexample ($M = 2, |R| = 1$) demonstrating that the unnormalized prefactor
$-((M - |R|)/M)$ on the non-robust sum violates the convex decomposition
$L = (|R|/M) L_R + ((M - |R|)/M) L_{\bar{R}}$, whereas `nonRobustPartLinearLoss` satisfies it. -/
theorem counterexample_literal_nonRobustPart_prefactor :
    let R : Finset (Fin 2) := {0}
    let c : Fin 2 → ℝ := ![1, 1]
    let Hσ : Fin 2 → ℝ := ![1, 1]
    let literalLbar : ℝ := -(((2 - R.card : ℕ) : ℝ) / 2) * ∑ i ∈ Rᶜ, c i * Hσ i
    0 < R.card ∧ R.card < 2 ∧
      empiricalLinearLoss 2 c Hσ = -1 ∧
      (R.card : ℝ) / 2 * robustPartLinearLoss 2 R c Hσ +
        ((2 - R.card : ℕ) : ℝ) / 2 * literalLbar = -3 / 4 ∧
      empiricalLinearLoss 2 c Hσ ≠
        (R.card : ℝ) / 2 * robustPartLinearLoss 2 R c Hσ +
          ((2 - R.card : ℕ) : ℝ) / 2 * literalLbar ∧
      empiricalLinearLoss 2 c Hσ =
        (R.card : ℝ) / 2 * robustPartLinearLoss 2 R c Hσ +
          ((2 - R.card : ℕ) : ℝ) / 2 * nonRobustPartLinearLoss 2 R c Hσ := by
  dsimp only
  let R : Finset (Fin 2) := {0}
  let c : Fin 2 → ℝ := ![1, 1]
  let Hσ : Fin 2 → ℝ := ![1, 1]
  have hcard : R.card = 1 := rfl
  have hcompl : Rᶜ = ({1} : Finset (Fin 2)) := by decide
  have hL : empiricalLinearLoss 2 c Hσ = -1 := by
    simp [Fin.sum_univ_two, c, Hσ]
    norm_num
  have hLR : robustPartLinearLoss 2 R c Hσ = -1 := by
    simp [R, c, Hσ]
  have hLit : -(((2 - R.card : ℕ) : ℝ) / 2) * ∑ i ∈ Rᶜ, c i * Hσ i = -1 / 2 := by
    rw [hcard, hcompl]
    simp [c, Hσ]
    norm_num
  have hRep : empiricalLinearLoss 2 c Hσ =
      (R.card : ℝ) / 2 * robustPartLinearLoss 2 R c Hσ +
        ((2 - R.card : ℕ) : ℝ) / 2 * nonRobustPartLinearLoss 2 R c Hσ :=
    empiricalLinearLoss_eq_weighted_sum R c Hσ (by decide) (by decide)
  refine ⟨by decide, by decide, hL, ?_, ?_, hRep⟩
  · change (R.card : ℝ) / 2 * robustPartLinearLoss 2 R c Hσ +
        ((2 - R.card : ℕ) : ℝ) / 2 * (-(((2 - R.card : ℕ) : ℝ) / 2) * ∑ i ∈ Rᶜ, c i * Hσ i) =
      -3 / 4
    rw [hLit, hcard, hLR]; norm_num
  · change empiricalLinearLoss 2 c Hσ ≠
      (R.card : ℝ) / 2 * robustPartLinearLoss 2 R c Hσ +
        ((2 - R.card : ℕ) : ℝ) / 2 * (-(((2 - R.card : ℕ) : ℝ) / 2) * ∑ i ∈ Rᶜ, c i * Hσ i)
    rw [hL, hLit, hcard, hLR]; norm_num

/-- Two-perturbation linear loss difference $L_1 - L_2 = 2 ((M - |R|) / M) L_{1, \bar{R}}$ when
perturbations $N_1$ and $N_2$ yield identical scores on $R$ and opposite scores on $R^c$. -/
theorem twoPerturbation_empiricalLinearLoss_sub_eq {M : ℕ} (R : Finset (Fin M))
    (c H₁ H₂ : Fin M → ℝ) (hKM : R.card < M)
    (hR : ∀ i ∈ R, H₁ i = H₂ i) (hRc : ∀ i ∈ Rᶜ, H₁ i = -H₂ i) :
    empiricalLinearLoss M c H₁ - empiricalLinearLoss M c H₂ =
      2 * (((M - R.card : ℕ) : ℝ) / M) * nonRobustPartLinearLoss M R c H₁ := by
  have hR' : ∀ i ∈ R, H₂ i = H₁ i := fun i hi ↦ (hR i hi).symm
  have hRc' : ∀ i ∈ Rᶜ, H₂ i = -H₁ i := fun i hi ↦ by linarith [hRc i hi]
  have hsum := half_sub_empiricalLinearLoss_eq_sum_compl R c H₁ H₂ hR' hRc'
  have hMKne : ((M - R.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hKM)
  rw [nonRobustPartLinearLoss_def]
  have hdiff : empiricalLinearLoss M c H₁ - empiricalLinearLoss M c H₂ =
      2 * (-(M : ℝ)⁻¹ * ∑ i ∈ Rᶜ, c i * H₁ i) := by linarith
  rw [hdiff]
  field_simp [hMKne]

/-- Balanced binary quantum linear loss on $K_{\mathrm{half}}$ positive states ($c = +1$) and
$K_{\mathrm{half}}$ negative states ($c = -1$) for observable $\mathcal{M}$:
$L = -(2 K_{\mathrm{half}})^{-1} (\sum_i \mathrm{Re}\,\mathrm{Tr}(\mathcal{M}\sigma_i^+) -
\sum_i \mathrm{Re}\,\mathrm{Tr}(\mathcal{M}\sigma_i^-))$. -/
noncomputable def quantumBinaryLinearLoss {m : Type*} [Fintype m]
    (K_half : ℕ) (obs : Matrix m m ℂ) (σpos σneg : Fin K_half → Matrix m m ℂ) : ℝ :=
  -((2 * K_half : ℕ) : ℝ)⁻¹ *
    ((∑ i : Fin K_half, RCLike.re (obs * σpos i).trace) -
      ∑ i : Fin K_half, RCLike.re (obs * σneg i).trace)

lemma quantumBinaryLinearLoss_def {m : Type*} [Fintype m]
    (K_half : ℕ) (obs : Matrix m m ℂ) (σpos σneg : Fin K_half → Matrix m m ℂ) :
    quantumBinaryLinearLoss K_half obs σpos σneg =
      -((2 * K_half : ℕ) : ℝ)⁻¹ *
        ((∑ i : Fin K_half, RCLike.re (obs * σpos i).trace) -
          ∑ i : Fin K_half, RCLike.re (obs * σneg i).trace) := by rfl

@[simp, grind =]
lemma quantumBinaryLinearLoss_apply {m : Type*} [Fintype m]
    (K_half : ℕ) (obs : Matrix m m ℂ) (σpos σneg : Fin K_half → Matrix m m ℂ) :
    quantumBinaryLinearLoss K_half obs σpos σneg =
      -((2 * K_half : ℕ) : ℝ)⁻¹ *
        ((∑ i : Fin K_half, RCLike.re (obs * σpos i).trace) -
          ∑ i : Fin K_half, RCLike.re (obs * σneg i).trace) := by rfl

private lemma trace_mul_real_smul {m : Type*} [Fintype m]
    (obs A : Matrix m m ℂ) (r : ℝ) :
    (obs * (r • A)).trace = (r : ℂ) * (obs * A).trace := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rfl

private lemma re_trace_mul_real_smul {m : Type*} [Fintype m]
    (obs A : Matrix m m ℂ) (r : ℝ) :
    RCLike.re (obs * (r • A)).trace = r * RCLike.re (obs * A).trace := by
  rw [trace_mul_real_smul]
  simp [RCLike.mul_re]

/-- Ensemble-average representation
$L = -(1/2)\,\mathrm{Re}\,\mathrm{Tr}(\mathcal{M}(\Sigma^+ - \Sigma^-))$ for
$\Sigma^\pm = K_{\mathrm{half}}^{-1} \sum_i \sigma_i^\pm$. -/
theorem quantumBinaryLinearLoss_eq_neg_half_re_trace {m : Type*} [Fintype m]
    {K_half : ℕ} (hK : K_half ≠ 0) (obs : Matrix m m ℂ)
    (σpos σneg : Fin K_half → Matrix m m ℂ) :
    let avgPos : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σpos i
    let avgNeg : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σneg i
    quantumBinaryLinearLoss K_half obs σpos σneg =
      -(1 / 2 : ℝ) * RCLike.re (obs * (avgPos - avgNeg)).trace := by
  dsimp only
  have hKne : (K_half : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hsum_tr (f : Fin K_half → Matrix m m ℂ) :
      ∑ i : Fin K_half, RCLike.re (obs * f i).trace =
        RCLike.re (obs * ∑ i : Fin K_half, f i).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
  rw [quantumBinaryLinearLoss_def, hsum_tr σpos, hsum_tr σneg, Matrix.mul_sub, Matrix.trace_sub,
    map_sub, re_trace_mul_real_smul, re_trace_mul_real_smul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hKne]

/-- Quantum binary linear loss difference identity
$L - \tilde{L} = \mathrm{Re}\,\mathrm{Tr}(\mathcal{M}(T^- - T^+))$ where
$T^\pm = (\Sigma^\pm + \tilde{\Sigma}^\mp)/2$. -/
theorem quantum_linearLoss_sub_eq {m : Type*} [Fintype m]
    {K_half : ℕ} (hK : K_half ≠ 0) (obs : Matrix m m ℂ)
    (σpos σneg σposPert σnegPert : Fin K_half → Matrix m m ℂ) :
    let avgPos : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σpos i
    let avgNeg : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σneg i
    let avgPosPert : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σposPert i
    let avgNegPert : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σnegPert i
    let Tpos : Matrix m m ℂ := (1 / 2 : ℝ) • (avgPos + avgNegPert)
    let Tneg : Matrix m m ℂ := (1 / 2 : ℝ) • (avgNeg + avgPosPert)
    quantumBinaryLinearLoss K_half obs σpos σneg -
        quantumBinaryLinearLoss K_half obs σposPert σnegPert =
      RCLike.re (obs * (Tneg - Tpos)).trace := by
  dsimp only
  rw [quantumBinaryLinearLoss_eq_neg_half_re_trace hK obs σpos σneg,
    quantumBinaryLinearLoss_eq_neg_half_re_trace hK obs σposPert σnegPert]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, map_sub, map_add,
    re_trace_mul_real_smul]
  ring

/-- Complex-valued trace identity underlying `quantum_linearLoss_sub_eq`:
$-(2 K_{\mathrm{half}})^{-1} (\mathrm{Tr}(\mathcal{M}\sum \sigma^+) -
\mathrm{Tr}(\mathcal{M}\sum \sigma^-)) - (\text{perturbed}) =
\mathrm{Tr}(\mathcal{M}(T^- - T^+))$. -/
theorem quantum_linearLoss_complex_sub_eq {m : Type*} [Fintype m]
    {K_half : ℕ} (hK : K_half ≠ 0) (obs : Matrix m m ℂ)
    (σpos σneg σposPert σnegPert : Fin K_half → Matrix m m ℂ) :
    let avgPos : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σpos i
    let avgNeg : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σneg i
    let avgPosPert : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σposPert i
    let avgNegPert : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, σnegPert i
    let Tpos : Matrix m m ℂ := (1 / 2 : ℝ) • (avgPos + avgNegPert)
    let Tneg : Matrix m m ℂ := (1 / 2 : ℝ) • (avgNeg + avgPosPert)
    let Lc : ℂ := -((2 * K_half : ℕ) : ℂ)⁻¹ *
      ((∑ i : Fin K_half, (obs * σpos i).trace) - ∑ i : Fin K_half, (obs * σneg i).trace)
    let LcPert : ℂ := -((2 * K_half : ℕ) : ℂ)⁻¹ *
      ((∑ i : Fin K_half, (obs * σposPert i).trace) -
        ∑ i : Fin K_half, (obs * σnegPert i).trace)
    Lc - LcPert = (obs * (Tneg - Tpos)).trace := by
  dsimp only
  have hKne : (K_half : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hsum_tr (f : Fin K_half → Matrix m m ℂ) :
      ∑ i : Fin K_half, (obs * f i).trace = (obs * ∑ i : Fin K_half, f i).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [hsum_tr, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    trace_mul_real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hKne]
  ring

/-- Two-perturbation quantum linear loss difference
$L_1 - L_2 = \mathrm{Re}\,\mathrm{Tr}(\mathcal{M}(N^- - N^+))$ for
$N^\pm = (\Omega_1^\pm + \Omega_2^\mp)/2$. -/
theorem quantum_twoPerturbation_linearLoss_sub_eq {m : Type*} [Fintype m]
    {K_half : ℕ} (hK : K_half ≠ 0) (obs : Matrix m m ℂ)
    (N₁ N₂ : Matrix m m ℂ → Matrix m m ℂ)
    (σpos σneg : Fin K_half → Matrix m m ℂ) :
    let Ω₁pos : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, N₁ (σpos i)
    let Ω₁neg : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, N₁ (σneg i)
    let Ω₂pos : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, N₂ (σpos i)
    let Ω₂neg : Matrix m m ℂ := (K_half : ℝ)⁻¹ • ∑ i : Fin K_half, N₂ (σneg i)
    let Npos : Matrix m m ℂ := (1 / 2 : ℝ) • (Ω₁pos + Ω₂neg)
    let Nneg : Matrix m m ℂ := (1 / 2 : ℝ) • (Ω₁neg + Ω₂pos)
    quantumBinaryLinearLoss K_half obs (N₁ ∘ σpos) (N₁ ∘ σneg) -
        quantumBinaryLinearLoss K_half obs (N₂ ∘ σpos) (N₂ ∘ σneg) =
      RCLike.re (obs * (Nneg - Npos)).trace :=
  quantum_linearLoss_sub_eq hK obs (N₁ ∘ σpos) (N₁ ∘ σneg) (N₂ ∘ σpos) (N₂ ∘ σneg)

end LinearLoss

/-! ### 2. Single-Qubit Linear Loss Ensemble Averages and Trade-Off Analysis -/

section SingleQubitLinearLoss

/-- Computational-basis $|0\rangle\langle 0|$ projector on `Fin 2`. -/
noncomputable def qubitZeroProj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ![1, 0]

lemma qubitZeroProj_def : qubitZeroProj = Matrix.pureVecDensity ![1, 0] := by rfl

/-- Computational-basis $|1\rangle\langle 1|$ projector on `Fin 2`. -/
noncomputable def qubitOneProj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ![0, 1]

lemma qubitOneProj_def : qubitOneProj = Matrix.pureVecDensity ![0, 1] := by rfl

/-- Clean positive single-qubit training pair $(\sigma^+_1, \sigma^+_2)$. -/
noncomputable def qubitCleanPos : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![qubitZeroProj, qubitOneProj]

lemma qubitCleanPos_def : qubitCleanPos = ![qubitZeroProj, qubitOneProj] := by rfl

/-- Clean negative single-qubit training pair $(\sigma^-_1, \sigma^-_2)$. -/
noncomputable def qubitCleanNeg : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(5 / 6 : ℝ) • qubitZeroProj + (1 / 6 : ℝ) • qubitOneProj,
    (1 / 3 : ℝ) • qubitZeroProj + (2 / 3 : ℝ) • qubitOneProj]

lemma qubitCleanNeg_def : qubitCleanNeg =
    ![(5 / 6 : ℝ) • qubitZeroProj + (1 / 6 : ℝ) • qubitOneProj,
      (1 / 3 : ℝ) • qubitZeroProj + (2 / 3 : ℝ) • qubitOneProj] := by rfl

/-- Perturbed positive single-qubit pair $(\tilde{\sigma}^+_1, \tilde{\sigma}^+_2)$ with literal
computational-basis weights. -/
noncomputable def qubitLiteralPertPos : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![qubitOneProj, (1 / 4 : ℝ) • qubitZeroProj + (3 / 4 : ℝ) • qubitOneProj]

lemma qubitLiteralPertPos_def : qubitLiteralPertPos =
    ![qubitOneProj, (1 / 4 : ℝ) • qubitZeroProj + (3 / 4 : ℝ) • qubitOneProj] := by rfl

/-- Perturbed negative single-qubit pair $(\tilde{\sigma}^-_1, \tilde{\sigma}^-_2)$ with literal
computational-basis weights. -/
noncomputable def qubitLiteralPertNeg : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(5 / 6 : ℝ) • qubitZeroProj + (1 / 6 : ℝ) • qubitOneProj,
    (4 / 5 : ℝ) • qubitZeroProj + (1 / 5 : ℝ) • qubitOneProj]

lemma qubitLiteralPertNeg_def : qubitLiteralPertNeg =
    ![(5 / 6 : ℝ) • qubitZeroProj + (1 / 6 : ℝ) • qubitOneProj,
      (4 / 5 : ℝ) • qubitZeroProj + (1 / 5 : ℝ) • qubitOneProj] := by rfl

/-- Basis-swapped perturbed positive single-qubit pair exchanging $|0\rangle\langle 0|$ and
$|1\rangle\langle 1|$. -/
noncomputable def qubitSwappedPertPos : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![qubitZeroProj, (3 / 4 : ℝ) • qubitZeroProj + (1 / 4 : ℝ) • qubitOneProj]

lemma qubitSwappedPertPos_def : qubitSwappedPertPos =
    ![qubitZeroProj, (3 / 4 : ℝ) • qubitZeroProj + (1 / 4 : ℝ) • qubitOneProj] := by rfl

/-- Basis-swapped perturbed negative single-qubit pair exchanging $|0\rangle\langle 0|$ and
$|1\rangle\langle 1|$. -/
noncomputable def qubitSwappedPertNeg : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(1 / 6 : ℝ) • qubitZeroProj + (5 / 6 : ℝ) • qubitOneProj,
    (1 / 5 : ℝ) • qubitZeroProj + (4 / 5 : ℝ) • qubitOneProj]

lemma qubitSwappedPertNeg_def : qubitSwappedPertNeg =
    ![(1 / 6 : ℝ) • qubitZeroProj + (5 / 6 : ℝ) • qubitOneProj,
      (1 / 5 : ℝ) • qubitZeroProj + (4 / 5 : ℝ) • qubitOneProj] := by rfl

private lemma isDensityMatrix_qubitZeroProj : qubitZeroProj.IsDensityMatrix := by
  rw [qubitZeroProj_def]
  exact Matrix.isDensityMatrix_pureVecDensity (by simp [Fin.sum_univ_two])

private lemma isDensityMatrix_qubitOneProj : qubitOneProj.IsDensityMatrix := by
  rw [qubitOneProj_def]
  exact Matrix.isDensityMatrix_pureVecDensity (by simp [Fin.sum_univ_two])

private lemma isDensityMatrix_qubit_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • qubitZeroProj + b • qubitOneProj).IsDensityMatrix :=
  Matrix.convex_setOf_isDensityMatrix isDensityMatrix_qubitZeroProj
    isDensityMatrix_qubitOneProj ha hb hab

/-- All clean, literal-perturbed, and basis-swapped single-qubit training states are genuine
density matrices. -/
theorem qubit_example_states_are_densityMatrices :
    (∀ i, (qubitCleanPos i).IsDensityMatrix) ∧ (∀ i, (qubitCleanNeg i).IsDensityMatrix) ∧
      (∀ i, (qubitLiteralPertPos i).IsDensityMatrix) ∧
      (∀ i, (qubitLiteralPertNeg i).IsDensityMatrix) ∧
      (∀ i, (qubitSwappedPertPos i).IsDensityMatrix) ∧
      (∀ i, (qubitSwappedPertNeg i).IsDensityMatrix) := by
  have h0 : qubitZeroProj.IsDensityMatrix := isDensityMatrix_qubitZeroProj
  have h1 : qubitOneProj.IsDensityMatrix := isDensityMatrix_qubitOneProj
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · match i with | 0 => exact h0 | 1 => exact h1
  · match i with
    | 0 | 1 => exact isDensityMatrix_qubit_comb (by norm_num) (by norm_num) (by norm_num)
  · match i with
    | 0 => exact h1
    | 1 => exact isDensityMatrix_qubit_comb (by norm_num) (by norm_num) (by norm_num)
  · match i with
    | 0 | 1 => exact isDensityMatrix_qubit_comb (by norm_num) (by norm_num) (by norm_num)
  · match i with
    | 0 => exact h0
    | 1 => exact isDensityMatrix_qubit_comb (by norm_num) (by norm_num) (by norm_num)
  · match i with
    | 0 | 1 => exact isDensityMatrix_qubit_comb (by norm_num) (by norm_num) (by norm_num)

/-- Exact ensemble averages $\Sigma^+, \Sigma^-, \tilde{\Sigma}^+, \tilde{\Sigma}^-$ for the
single-qubit dataset. -/
theorem qubit_ensemble_averages_eq :
    ((2 : ℝ)⁻¹ • ∑ i, qubitCleanPos i) =
        (1 / 2 : ℝ) • (qubitZeroProj + qubitOneProj) ∧
      ((2 : ℝ)⁻¹ • ∑ i, qubitCleanNeg i) =
        (1 / 36 : ℝ) • ((21 : ℝ) • qubitZeroProj + (15 : ℝ) • qubitOneProj) ∧
      ((2 : ℝ)⁻¹ • ∑ i, qubitLiteralPertPos i) =
        (1 / 8 : ℝ) • (qubitZeroProj + (7 : ℝ) • qubitOneProj) ∧
      ((2 : ℝ)⁻¹ • ∑ i, qubitLiteralPertNeg i) =
        (1 / 60 : ℝ) • ((49 : ℝ) • qubitZeroProj + (11 : ℝ) • qubitOneProj) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext r s; fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_two, qubitCleanPos_def, qubitCleanNeg_def, qubitLiteralPertPos_def,
        qubitLiteralPertNeg_def, qubitZeroProj_def, qubitOneProj_def, Matrix.pureVecDensity_apply,
        Complex.real_smul] <;>
      norm_num)

/-- Exact clean and literal-perturbed linear losses on the single-qubit states: both carry positive
multiples $+1/24$ and $+83/240$ of $\mathrm{Re}\,\mathrm{Tr}(\mathcal{M}(|0\rangle\langle 0| -
|1\rangle\langle 1|))$. -/
theorem qubit_literal_losses_eq (obs : Matrix (Fin 2) (Fin 2) ℂ) :
    quantumBinaryLinearLoss 2 obs qubitCleanPos qubitCleanNeg =
        (1 / 24 : ℝ) * RCLike.re (obs * (qubitZeroProj - qubitOneProj)).trace ∧
      quantumBinaryLinearLoss 2 obs qubitLiteralPertPos qubitLiteralPertNeg =
        (83 / 240 : ℝ) * RCLike.re (obs * (qubitZeroProj - qubitOneProj)).trace := by
  have hdiff1 : ((2 : ℝ)⁻¹ • ∑ i, qubitCleanPos i) - ((2 : ℝ)⁻¹ • ∑ i, qubitCleanNeg i) =
      (-1 / 12 : ℝ) • (qubitZeroProj - qubitOneProj) := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_two, qubitCleanPos_def, qubitCleanNeg_def, qubitZeroProj_def,
        qubitOneProj_def, Matrix.pureVecDensity_apply, Complex.real_smul] <;>
      norm_num
  have hdiff2 :
      ((2 : ℝ)⁻¹ • ∑ i, qubitLiteralPertPos i) - ((2 : ℝ)⁻¹ • ∑ i, qubitLiteralPertNeg i) =
        (-83 / 120 : ℝ) • (qubitZeroProj - qubitOneProj) := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_two, qubitLiteralPertPos_def, qubitLiteralPertNeg_def, qubitZeroProj_def,
        qubitOneProj_def, Matrix.pureVecDensity_apply, Complex.real_smul] <;>
      norm_num
  refine ⟨?_, ?_⟩
  · rw [quantumBinaryLinearLoss_eq_neg_half_re_trace (by decide) obs qubitCleanPos qubitCleanNeg,
      Nat.cast_ofNat, hdiff1, re_trace_mul_real_smul]; ring
  · rw [quantumBinaryLinearLoss_eq_neg_half_re_trace (by decide) obs qubitLiteralPertPos
      qubitLiteralPertNeg, Nat.cast_ofNat, hdiff2, re_trace_mul_real_smul]; ring

private lemma abs_re_trace_pauliZ_neg_le_one {ψ : Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    |RCLike.re ((qubitOneProj - qubitZeroProj) * Matrix.pureVecDensity ψ).trace| ≤ 1 := by
  have hnorm : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
    have hr := congrArg Complex.re hψ
    simpa [dotProduct, Fin.sum_univ_two, Complex.conj_mul', ← Complex.ofReal_pow] using hr
  have htr : RCLike.re ((qubitOneProj - qubitZeroProj) * Matrix.pureVecDensity ψ).trace =
      ‖ψ 1‖ ^ 2 - ‖ψ 0‖ ^ 2 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, map_sub, qubitOneProj_def, qubitZeroProj_def,
      Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
      Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
    have h0 : ‖star (![1, (0 : ℂ)] : Fin 2 → ℂ) ⬝ᵥ ψ‖ = ‖ψ 0‖ := by
      simp [dotProduct, Fin.sum_univ_two]
    have h1 : ‖star (![0, (1 : ℂ)] : Fin 2 → ℂ) ⬝ᵥ ψ‖ = ‖ψ 1‖ := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
  rw [htr, abs_le]
  exact ⟨by linarith [sq_nonneg ‖ψ 0‖, sq_nonneg ‖ψ 1‖],
    by linarith [sq_nonneg ‖ψ 0‖, sq_nonneg ‖ψ 1‖]⟩

private lemma re_trace_diff_mem_Icc_of_bounded {obs : Matrix (Fin 2) (Fin 2) ℂ}
    (hBdd : ∀ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
      |RCLike.re (obs * Matrix.pureVecDensity ψ).trace| ≤ 1) :
    RCLike.re (obs * (qubitZeroProj - qubitOneProj)).trace ∈ Set.Icc (-2 : ℝ) 2 := by
  have hb0 := abs_le.mp (hBdd ![1, 0] (by simp [dotProduct, Fin.sum_univ_two]))
  have hb1 := abs_le.mp (hBdd ![0, 1] (by simp [dotProduct, Fin.sum_univ_two]))
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, qubitZeroProj_def, qubitOneProj_def]
  exact ⟨by linarith, by linarith⟩

/-- Disproof of simultaneous-minimization failure on the literal perturbed states: the observable
$\mathcal{M}^* = |1\rangle\langle 1| - |0\rangle\langle 0|$ yields $L = -1/12$ and
$\tilde{L} = -83/120$, simultaneously minimizing both $L$ and literal $\tilde{L}$ over all unit-norm
observables. -/
theorem counterexample_qubit_literal_sign_minimizes_both :
    let obsStar : Matrix (Fin 2) (Fin 2) ℂ := qubitOneProj - qubitZeroProj
    let unitObs : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
      {obs | ∀ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
        |RCLike.re (obs * Matrix.pureVecDensity ψ).trace| ≤ 1}
    obsStar ∈ unitObs ∧
      quantumBinaryLinearLoss 2 obsStar qubitCleanPos qubitCleanNeg = -1 / 12 ∧
      quantumBinaryLinearLoss 2 obsStar qubitLiteralPertPos qubitLiteralPertNeg = -83 / 120 ∧
      ∀ obs ∈ unitObs,
        quantumBinaryLinearLoss 2 obsStar qubitCleanPos qubitCleanNeg ≤
            quantumBinaryLinearLoss 2 obs qubitCleanPos qubitCleanNeg ∧
          quantumBinaryLinearLoss 2 obsStar qubitLiteralPertPos qubitLiteralPertNeg ≤
            quantumBinaryLinearLoss 2 obs qubitLiteralPertPos qubitLiteralPertNeg := by
  dsimp only
  let obsStar : Matrix (Fin 2) (Fin 2) ℂ := qubitOneProj - qubitZeroProj
  have hMem : ∀ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
      |RCLike.re (obsStar * Matrix.pureVecDensity ψ).trace| ≤ 1 := fun ψ hψ ↦
    abs_re_trace_pauliZ_neg_le_one hψ
  have hTrStar : RCLike.re (obsStar * (qubitZeroProj - qubitOneProj)).trace = -2 := by
    have hmat : obsStar * (qubitZeroProj - qubitOneProj) = Matrix.diagonal ![(-1 : ℂ), -1] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [obsStar, qubitZeroProj_def, qubitOneProj_def, Matrix.pureVecDensity_apply,
          Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hLStar : quantumBinaryLinearLoss 2 obsStar qubitCleanPos qubitCleanNeg = -1 / 12 := by
    rw [(qubit_literal_losses_eq obsStar).1, hTrStar]; norm_num
  have hLPertStar :
      quantumBinaryLinearLoss 2 obsStar qubitLiteralPertPos qubitLiteralPertNeg = -83 / 120 := by
    rw [(qubit_literal_losses_eq obsStar).2, hTrStar]; norm_num
  refine ⟨hMem, hLStar, hLPertStar, fun obs hObs ↦ ?_⟩
  have hIcc := re_trace_diff_mem_Icc_of_bounded hObs
  rw [hLStar, hLPertStar, (qubit_literal_losses_eq obs).1, (qubit_literal_losses_eq obs).2]
  exact ⟨by linarith [hIcc.1], by linarith [hIcc.1]⟩

/-- Repaired single-qubit trade-off via $|0\rangle\langle 0| \leftrightarrow |1\rangle\langle 1|$
swap in the perturbed states: $\tilde{L} = -(83/240)\,\mathrm{Re}\,\mathrm{Tr}(\mathcal{M}
(|0\rangle\langle 0| - |1\rangle\langle 1|))$, so $\mathcal{M}^* = |1\rangle\langle 1| -
|0\rangle\langle 0|$ minimizes clean loss $L$ ($-1/12$) while maximizing perturbed loss $\tilde{L}$
($+83/120$) over all unit-norm observables. -/
theorem qubit_swapped_tradeoff :
    let obsStar : Matrix (Fin 2) (Fin 2) ℂ := qubitOneProj - qubitZeroProj
    let unitObs : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
      {obs | ∀ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
        |RCLike.re (obs * Matrix.pureVecDensity ψ).trace| ≤ 1}
    (∀ obs, quantumBinaryLinearLoss 2 obs qubitSwappedPertPos qubitSwappedPertNeg =
      -(83 / 240 : ℝ) * RCLike.re (obs * (qubitZeroProj - qubitOneProj)).trace) ∧
      obsStar ∈ unitObs ∧ (-obsStar) ∈ unitObs ∧
      quantumBinaryLinearLoss 2 obsStar qubitCleanPos qubitCleanNeg = -1 / 12 ∧
      quantumBinaryLinearLoss 2 obsStar qubitSwappedPertPos qubitSwappedPertNeg = 83 / 120 ∧
      quantumBinaryLinearLoss 2 (-obsStar) qubitSwappedPertPos qubitSwappedPertNeg = -83 / 120 ∧
      ∀ obs ∈ unitObs,
        quantumBinaryLinearLoss 2 obsStar qubitCleanPos qubitCleanNeg ≤
            quantumBinaryLinearLoss 2 obs qubitCleanPos qubitCleanNeg ∧
          quantumBinaryLinearLoss 2 obs qubitSwappedPertPos qubitSwappedPertNeg ≤
            quantumBinaryLinearLoss 2 obsStar qubitSwappedPertPos qubitSwappedPertNeg := by
  dsimp only
  let obsStar : Matrix (Fin 2) (Fin 2) ℂ := qubitOneProj - qubitZeroProj
  have hSwap (obs : Matrix (Fin 2) (Fin 2) ℂ) :
      quantumBinaryLinearLoss 2 obs qubitSwappedPertPos qubitSwappedPertNeg =
        -(83 / 240 : ℝ) * RCLike.re (obs * (qubitZeroProj - qubitOneProj)).trace := by
    have hdiff :
        ((2 : ℝ)⁻¹ • ∑ i, qubitSwappedPertPos i) - ((2 : ℝ)⁻¹ • ∑ i, qubitSwappedPertNeg i) =
          (83 / 120 : ℝ) • (qubitZeroProj - qubitOneProj) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Fin.sum_univ_two, qubitSwappedPertPos_def, qubitSwappedPertNeg_def,
          qubitZeroProj_def, qubitOneProj_def, Matrix.pureVecDensity_apply, Complex.real_smul] <;>
        norm_num
    rw [quantumBinaryLinearLoss_eq_neg_half_re_trace (by decide) obs qubitSwappedPertPos
      qubitSwappedPertNeg, Nat.cast_ofNat, hdiff, re_trace_mul_real_smul]; ring
  have hMem : ∀ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
      |RCLike.re (obsStar * Matrix.pureVecDensity ψ).trace| ≤ 1 := fun ψ hψ ↦
    abs_re_trace_pauliZ_neg_le_one hψ
  have hMemNeg : ∀ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 →
      |RCLike.re ((-obsStar) * Matrix.pureVecDensity ψ).trace| ≤ 1 := by
    intro ψ hψ
    rw [Matrix.neg_mul, Matrix.trace_neg, map_neg, abs_neg]
    exact hMem ψ hψ
  have hTrStar : RCLike.re (obsStar * (qubitZeroProj - qubitOneProj)).trace = -2 := by
    have hmat : obsStar * (qubitZeroProj - qubitOneProj) =
        Matrix.diagonal ![(-1 : ℂ), -1] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [obsStar, qubitZeroProj_def, qubitOneProj_def, Matrix.pureVecDensity_apply,
          Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hLStar : quantumBinaryLinearLoss 2 obsStar qubitCleanPos qubitCleanNeg = -1 / 12 := by
    rw [(qubit_literal_losses_eq obsStar).1, hTrStar]; norm_num
  have hSwapStar :
      quantumBinaryLinearLoss 2 obsStar qubitSwappedPertPos qubitSwappedPertNeg = 83 / 120 := by
    rw [hSwap obsStar, hTrStar]; norm_num
  have hSwapNegStar :
      quantumBinaryLinearLoss 2 (-obsStar) qubitSwappedPertPos qubitSwappedPertNeg =
        -83 / 120 := by
    rw [hSwap (-obsStar), Matrix.neg_mul, Matrix.trace_neg, map_neg, hTrStar]; norm_num
  refine ⟨hSwap, hMem, hMemNeg, hLStar, hSwapStar, hSwapNegStar, fun obs hObs ↦ ?_⟩
  have hIcc := re_trace_diff_mem_Icc_of_bounded hObs
  rw [hLStar, hSwapStar, (qubit_literal_losses_eq obs).1, hSwap obs]
  exact ⟨by linarith [hIcc.1], by linarith [hIcc.1]⟩

end SingleQubitLinearLoss

/-! ### 3. Cross-Class Trace-Distance Proximity and Non-Adversarial Two-Qubit Trade-Off -/

section CrossClassTradeOff

/-- Unnormalized sign-linear loss $L = -\sum_{i=1}^M c_i h(\sigma_i)$. -/
noncomputable def unnormSignLinearLoss (M : ℕ) (c hσ : Fin M → ℝ) : ℝ :=
  -∑ i : Fin M, c i * hσ i

lemma unnormSignLinearLoss_def (M : ℕ) (c hσ : Fin M → ℝ) :
    unnormSignLinearLoss M c hσ = -∑ i : Fin M, c i * hσ i := by rfl

@[simp, grind =]
lemma unnormSignLinearLoss_apply (M : ℕ) (c hσ : Fin M → ℝ) :
    unnormSignLinearLoss M c hσ = -∑ i : Fin M, c i * hσ i := by rfl

/-- Binary POVM sign classifier $h(\sigma) = \mathrm{sgn}(\mathrm{Re}\,\mathrm{Tr}(E_1 \sigma) -
1/2) \in \{-1, +1\}$, assigning $+1$ when $\mathrm{Re}\,\mathrm{Tr}(E_1 \sigma) \ge 1/2$ and $-1$
otherwise. -/
noncomputable def binaryPovmSignClassifier {m : Type*} [Fintype m]
    (E₁ : Matrix m m ℂ) (σ : Matrix m m ℂ) : ℝ :=
  if 1 / 2 ≤ RCLike.re (E₁ * σ).trace then 1 else -1

lemma binaryPovmSignClassifier_def {m : Type*} [Fintype m]
    (E₁ : Matrix m m ℂ) (σ : Matrix m m ℂ) :
    binaryPovmSignClassifier E₁ σ =
      if 1 / 2 ≤ RCLike.re (E₁ * σ).trace then 1 else -1 := by rfl

@[simp, grind =]
lemma binaryPovmSignClassifier_apply {m : Type*} [Fintype m]
    (E₁ : Matrix m m ℂ) (σ : Matrix m m ℂ) :
    binaryPovmSignClassifier E₁ σ =
      if 1 / 2 ≤ RCLike.re (E₁ * σ).trace then 1 else -1 := by rfl

/-- Predicted-class Born-rule confidence
$p(\sigma) = \max(\mathrm{Re}\,\mathrm{Tr}(E_1 \sigma), 1 - \mathrm{Re}\,\mathrm{Tr}(E_1 \sigma))$
of a binary quantum measurement $\{E_1, I - E_1\}$. -/
noncomputable def binaryPovmConfidence {m : Type*} [Fintype m]
    (E₁ : Matrix m m ℂ) (σ : Matrix m m ℂ) : ℝ :=
  max (RCLike.re (E₁ * σ).trace) (1 - RCLike.re (E₁ * σ).trace)

lemma binaryPovmConfidence_def {m : Type*} [Fintype m]
    (E₁ : Matrix m m ℂ) (σ : Matrix m m ℂ) :
    binaryPovmConfidence E₁ σ =
      max (RCLike.re (E₁ * σ).trace) (1 - RCLike.re (E₁ * σ).trace) := by rfl

@[simp, grind =]
lemma binaryPovmConfidence_apply {m : Type*} [Fintype m]
    (E₁ : Matrix m m ℂ) (σ : Matrix m m ℂ) :
    binaryPovmConfidence E₁ σ =
      max (RCLike.re (E₁ * σ).trace) (1 - RCLike.re (E₁ * σ).trace) := by rfl

private lemma binaryPovmSignClassifier_eq_of_traceDist_lt {m : Type*} [Fintype m] [DecidableEq m]
    {E₁ σ ρ : Matrix m m ℂ} (hE₁ : E₁.IsEffect)
    (hσ : σ.IsDensityMatrix) (hρ : ρ.IsDensityMatrix)
    (hlt : Matrix.traceDist σ ρ < binaryPovmConfidence E₁ σ - 1 / 2) :
    binaryPovmSignClassifier E₁ ρ = binaryPovmSignClassifier E₁ σ := by
  by_cases hge : 1 / 2 ≤ RCLike.re (E₁ * σ).trace
  · have hconf : binaryPovmConfidence E₁ σ = RCLike.re (E₁ * σ).trace :=
      max_eq_left (by linarith)
    rw [hconf] at hlt
    have hh := hσ.re_trace_mul_sub_le_traceDist hρ hE₁
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub] at hh
    have hge_ρ : 1 / 2 ≤ RCLike.re (E₁ * ρ).trace := by linarith
    rw [binaryPovmSignClassifier_def, binaryPovmSignClassifier_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hge_ρ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hge h]
  · have hconf : binaryPovmConfidence E₁ σ = 1 - RCLike.re (E₁ * σ).trace :=
      max_eq_right (by linarith)
    rw [hconf] at hlt
    have hh := hρ.re_trace_mul_sub_le_traceDist hσ hE₁
    rw [Matrix.traceDist_comm, Matrix.mul_sub, Matrix.trace_sub, map_sub] at hh
    have hlt_ρ : ¬ (1 / 2 ≤ RCLike.re (E₁ * ρ).trace) := by linarith
    rw [binaryPovmSignClassifier_def, binaryPovmSignClassifier_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt_ρ,
      ite_eq_right_iff.mpr fun h ↦ absurd h hge]

/-- Four-state cross-class proximity trade-off: when a binary POVM classifier $h$ achieves optimal
clean sign-linear loss $L = -4$ on $(\sigma^+_1, \sigma^+_2, \sigma^-_3, \sigma^-_4)$ and an
irrelevant perturbation $N$ maps each state within trace distance $p(\sigma^{\mp}) - 1/2$ of an
opposite-class training state, every perturbed prediction flips ($h(N(\sigma_i)) = -c(\sigma_i)$)
and $\tilde{L} = +4 = -L$. -/
theorem quantum_fourState_crossClass_signLinearLoss_neg {m : Type*} [Fintype m] [DecidableEq m]
    {E₁ : Matrix m m ℂ} (hE₁ : E₁.IsEffect)
    {cLabel : Matrix m m ℂ → ℝ} {N : Matrix m m ℂ → Matrix m m ℂ}
    {σ : Fin 4 → Matrix m m ℂ}
    (hCleanDM : ∀ i, (σ i).IsDensityMatrix)
    (hPertDM : ∀ i, (N (σ i)).IsDensityMatrix)
    (hIrr : ∀ i, IsIrrelevantPerturbation cLabel N (σ i))
    (hc0 : cLabel (σ 0) = 1) (hc1 : cLabel (σ 1) = 1)
    (hc2 : cLabel (σ 2) = -1) (hc3 : cLabel (σ 3) = -1)
    (hh0 : binaryPovmSignClassifier E₁ (σ 0) = 1)
    (hh1 : binaryPovmSignClassifier E₁ (σ 1) = 1)
    (hh2 : binaryPovmSignClassifier E₁ (σ 2) = -1)
    (hh3 : binaryPovmSignClassifier E₁ (σ 3) = -1)
    (hd0 : Matrix.traceDist (σ 2) (N (σ 0)) < binaryPovmConfidence E₁ (σ 2) - 1 / 2)
    (hd1 : Matrix.traceDist (σ 3) (N (σ 1)) < binaryPovmConfidence E₁ (σ 3) - 1 / 2)
    (hd2 : Matrix.traceDist (σ 0) (N (σ 2)) < binaryPovmConfidence E₁ (σ 0) - 1 / 2)
    (hd3 : Matrix.traceDist (σ 1) (N (σ 3)) < binaryPovmConfidence E₁ (σ 1) - 1 / 2) :
    (∀ i : Fin 4, cLabel (N (σ i)) = cLabel (σ i)) ∧
      (∀ i : Fin 4, binaryPovmSignClassifier E₁ (N (σ i)) = -cLabel (σ i)) ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ σ) = -4 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) = 4 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) =
        -unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ σ) := by
  have hp0 : binaryPovmSignClassifier E₁ (N (σ 0)) = -1 :=
    (binaryPovmSignClassifier_eq_of_traceDist_lt hE₁ (hCleanDM 2) (hPertDM 0) hd0).trans hh2
  have hp1 : binaryPovmSignClassifier E₁ (N (σ 1)) = -1 :=
    (binaryPovmSignClassifier_eq_of_traceDist_lt hE₁ (hCleanDM 3) (hPertDM 1) hd1).trans hh3
  have hp2 : binaryPovmSignClassifier E₁ (N (σ 2)) = 1 :=
    (binaryPovmSignClassifier_eq_of_traceDist_lt hE₁ (hCleanDM 0) (hPertDM 2) hd2).trans hh0
  have hp3 : binaryPovmSignClassifier E₁ (N (σ 3)) = 1 :=
    (binaryPovmSignClassifier_eq_of_traceDist_lt hE₁ (hCleanDM 1) (hPertDM 3) hd3).trans hh1
  have hFlip : ∀ i : Fin 4, binaryPovmSignClassifier E₁ (N (σ i)) = -cLabel (σ i) := by
    intro i
    match i with
    | 0 => rw [hp0, hc0]
    | 1 => rw [hp1, hc1]
    | 2 => rw [hp2, hc2]; norm_num
    | 3 => rw [hp3, hc3]; norm_num
  have hCleanLoss :
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ σ) = -4 := by
    simp only [unnormSignLinearLoss_def, Fin.sum_univ_four, Function.comp_apply,
      hc0, hc1, hc2, hc3, hh0, hh1, hh2, hh3]
    norm_num
  have hPertLoss :
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) = 4 := by
    simp only [unnormSignLinearLoss_def, Fin.sum_univ_four, Function.comp_apply,
      hc0, hc1, hc2, hc3, hp0, hp1, hp2, hp3]
    norm_num
  exact ⟨fun i ↦ isIrrelevantPerturbation_iff.mp (hIrr i), hFlip, hCleanLoss, hPertLoss,
    by rw [hCleanLoss, hPertLoss]; norm_num⟩

private def embedRealVec4 (v : Fin 4 → ℝ) : Fin 4 → ℂ := fun k ↦ (v k : ℂ)

private lemma star_embedRealVec4_dotProduct (v w : Fin 4 → ℝ) :
    star (embedRealVec4 v) ⬝ᵥ embedRealVec4 w = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp [embedRealVec4, dotProduct, Fin.sum_univ_four]

private lemma pureVecDensity_embedRealVec4_ne {v w : Fin 4 → ℝ} {r s : Fin 4}
    (hne : v r * v s ≠ w r * w s) :
    Matrix.pureVecDensity (embedRealVec4 v) ≠ Matrix.pureVecDensity (embedRealVec4 w) :=
  fun heq ↦ hne (by
    simpa [Matrix.pureVecDensity_apply, embedRealVec4] using
      congrArg Complex.re (congrFun (congrFun heq r) s))

/-- Explicit two-qubit (`Matrix (Fin 4) (Fin 4) ℂ`) witness of four pairwise-distinct pure states,
an effect $E_1$, a ground-truth labeling $c$, and an everywhere-irrelevant state-preserving map $N$
that is **non-adversarial** ($\tau(\sigma_i, N(\sigma_i)) = 1$ for all $i$) yet satisfies all four
cross-class proximity bounds, flipping clean sign-linear loss $-4$ to $+4$. -/
theorem exists_twoQubit_nonAdversarial_crossClass_tradeoff :
    ∃ (E₁ : Matrix (Fin 4) (Fin 4) ℂ) (cLabel : Matrix (Fin 4) (Fin 4) ℂ → ℝ)
      (N : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (σ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      E₁.IsEffect ∧ Function.Injective σ ∧ (∀ i, (σ i).IsDensityMatrix) ∧
      (∀ τ, τ.IsDensityMatrix → (N τ).IsDensityMatrix) ∧
      (∀ τ, IsIrrelevantPerturbation cLabel N τ) ∧
      (∀ i, Matrix.traceDist (σ i) (N (σ i)) = 1) ∧
      Matrix.traceDist (σ 2) (N (σ 0)) < binaryPovmConfidence E₁ (σ 2) - 1 / 2 ∧
      Matrix.traceDist (σ 3) (N (σ 1)) < binaryPovmConfidence E₁ (σ 3) - 1 / 2 ∧
      Matrix.traceDist (σ 0) (N (σ 2)) < binaryPovmConfidence E₁ (σ 0) - 1 / 2 ∧
      Matrix.traceDist (σ 1) (N (σ 3)) < binaryPovmConfidence E₁ (σ 1) - 1 / 2 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ σ) = -4 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) = 4 := by
  classical
  let v0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let v1 : Fin 4 → ℝ := ![4 / 5, 0, 0, 3 / 5]
  let v2 : Fin 4 → ℝ := ![0, 0, 1, 0]
  let v3 : Fin 4 → ℝ := ![0, 3 / 5, 4 / 5, 0]
  let wPos : Fin 4 → ℝ := ![0, 5 / 13, 12 / 13, 0]
  let wNeg : Fin 4 → ℝ := ![12 / 13, 0, 0, 5 / 13]
  let e3 : Fin 4 → ℝ := ![0, 0, 0, 1]
  let P0 := Matrix.pureVecDensity (embedRealVec4 v0)
  let P1 := Matrix.pureVecDensity (embedRealVec4 v1)
  let P2 := Matrix.pureVecDensity (embedRealVec4 v2)
  let P3 := Matrix.pureVecDensity (embedRealVec4 v3)
  let QPos := Matrix.pureVecDensity (embedRealVec4 wPos)
  let QNeg := Matrix.pureVecDensity (embedRealVec4 wNeg)
  let σ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![P0, P1, P2, P3]
  let E₁ : Matrix (Fin 4) (Fin 4) ℂ := P0 + Matrix.pureVecDensity (embedRealVec4 e3)
  let posSet : Set (Matrix (Fin 4) (Fin 4) ℂ) := {P0, P1, QPos}
  let cLabel : Matrix (Fin 4) (Fin 4) ℂ → ℝ := fun τ ↦ if τ ∈ posSet then 1 else -1
  let N : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun τ ↦
    if τ = P0 ∨ τ = P1 then QPos else if τ = P2 ∨ τ = P3 then QNeg else τ
  have hUnit (v : Fin 4 → ℝ) (hv : v ⬝ᵥ v = 1) :
      star (embedRealVec4 v) ⬝ᵥ embedRealVec4 v = 1 := by
    rw [star_embedRealVec4_dotProduct, hv, Complex.ofReal_one]
  have hUnit0 := hUnit v0 (by norm_num [v0, dotProduct, Fin.sum_univ_four])
  have hUnit1 := hUnit v1 (by norm_num [v1, dotProduct, Fin.sum_univ_four])
  have hUnit2 := hUnit v2 (by norm_num [v2, dotProduct, Fin.sum_univ_four])
  have hUnit3 := hUnit v3 (by norm_num [v3, dotProduct, Fin.sum_univ_four])
  have hUnitUPos := hUnit wPos (by norm_num [wPos, dotProduct, Fin.sum_univ_four])
  have hUnitUNeg := hUnit wNeg (by norm_num [wNeg, dotProduct, Fin.sum_univ_four])
  have hE₁ : E₁.IsEffect := by
    refine Matrix.isEffect_iff.mpr ⟨(Matrix.pureVecDensity_posSemidef _).add
      (Matrix.pureVecDensity_posSemidef _), ?_⟩
    have hcomp : (1 : Matrix (Fin 4) (Fin 4) ℂ) - E₁ =
        Matrix.pureVecDensity (embedRealVec4 ![0, 1, 0, 0]) + P2 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [E₁, P0, P2, embedRealVec4, v0, v2, e3, Matrix.pureVecDensity_apply]
    rw [hcomp]
    exact (Matrix.pureVecDensity_posSemidef _).add (Matrix.pureVecDensity_posSemidef _)
  have h01 : P0 ≠ P1 := pureVecDensity_embedRealVec4_ne (r := 0) (s := 0) (by norm_num [v0, v1])
  have h02 : P0 ≠ P2 := pureVecDensity_embedRealVec4_ne (r := 0) (s := 0) (by norm_num [v0, v2])
  have h03 : P0 ≠ P3 := pureVecDensity_embedRealVec4_ne (r := 0) (s := 0) (by norm_num [v0, v3])
  have h12 : P1 ≠ P2 := pureVecDensity_embedRealVec4_ne (r := 0) (s := 0) (by norm_num [v1, v2])
  have h13 : P1 ≠ P3 := pureVecDensity_embedRealVec4_ne (r := 0) (s := 0) (by norm_num [v1, v3])
  have h23 : P2 ≠ P3 := pureVecDensity_embedRealVec4_ne (r := 1) (s := 1) (by norm_num [v2, v3])
  have h2QPos : P2 ≠ QPos :=
    pureVecDensity_embedRealVec4_ne (r := 1) (s := 1) (by norm_num [v2, wPos])
  have h3QPos : P3 ≠ QPos :=
    pureVecDensity_embedRealVec4_ne (r := 1) (s := 1) (by norm_num [v3, wPos])
  have h0QNeg : P0 ≠ QNeg :=
    pureVecDensity_embedRealVec4_ne (r := 3) (s := 3) (by norm_num [v0, wNeg])
  have h1QNeg : P1 ≠ QNeg :=
    pureVecDensity_embedRealVec4_ne (r := 3) (s := 3) (by norm_num [v1, wNeg])
  have hQNegPos : QNeg ≠ QPos :=
    pureVecDensity_embedRealVec4_ne (r := 0) (s := 0) (by norm_num [wNeg, wPos])
  have hInj : Function.Injective σ := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hij h01 | 1, 0 => exact absurd hij.symm h01
    | 0, 2 => exact absurd hij h02 | 2, 0 => exact absurd hij.symm h02
    | 0, 3 => exact absurd hij h03 | 3, 0 => exact absurd hij.symm h03
    | 1, 2 => exact absurd hij h12 | 2, 1 => exact absurd hij.symm h12
    | 1, 3 => exact absurd hij h13 | 3, 1 => exact absurd hij.symm h13
    | 2, 3 => exact absurd hij h23 | 3, 2 => exact absurd hij.symm h23
  have hCleanDM : ∀ i, (σ i).IsDensityMatrix := fun i ↦ match i with
    | 0 => Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hUnit0
    | 1 => Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hUnit1
    | 2 => Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hUnit2
    | 3 => Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hUnit3
  have hPresDM : ∀ τ, τ.IsDensityMatrix → (N τ).IsDensityMatrix := by
    intro τ hτ; dsimp only [N]; split_ifs
    · exact Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hUnitUPos
    · exact Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hUnitUNeg
    · exact hτ
  have hQNeg_notMem : QNeg ∉ posSet := by simp [posSet, h0QNeg.symm, h1QNeg.symm, hQNegPos]
  have hP2_notMem : P2 ∉ posSet := by simp [posSet, h02.symm, h12.symm, h2QPos]
  have hP3_notMem : P3 ∉ posSet := by simp [posSet, h03.symm, h13.symm, h3QPos]
  have hQPos_mem : QPos ∈ posSet := by simp [posSet]
  have hIrrAll : ∀ τ, IsIrrelevantPerturbation cLabel N τ := by
    intro τ; rw [isIrrelevantPerturbation_iff]; dsimp only [N, cLabel]
    by_cases hpos : τ = P0 ∨ τ = P1
    · have hmem : τ ∈ posSet := by rcases hpos with rfl | rfl <;> simp [posSet]
      simp [hpos, hQPos_mem, hmem]
    · by_cases hneg : τ = P2 ∨ τ = P3
      · have hnot : τ ∉ posSet := by rcases hneg with rfl | rfl <;> assumption
        simp [hpos, hneg, hQNeg_notMem, hnot]
      · simp [hpos, hneg]
  have hN0 : N (σ 0) = QPos := by simp [N, σ]
  have hN1 : N (σ 1) = QPos := by simp [N, σ]
  have hN2 : N (σ 2) = QNeg := by simp [N, σ, h02.symm, h12.symm]
  have hN3 : N (σ 3) = QNeg := by simp [N, σ, h03.symm, h13.symm]
  have hσ0 : σ 0 = P0 := rfl; have hσ1 : σ 1 = P1 := rfl
  have hσ2 : σ 2 = P2 := rfl; have hσ3 : σ 3 = P3 := rfl
  have hdist4 {u w : Fin 4 → ℝ} (hu : star (embedRealVec4 u) ⬝ᵥ embedRealVec4 u = 1)
      (hw : star (embedRealVec4 w) ⬝ᵥ embedRealVec4 w = 1) (r s : ℝ) (hs : 0 ≤ s)
      (hdot : u ⬝ᵥ w = r) (hsq : 1 - r ^ 2 = s ^ 2) :
      Matrix.traceDist (Matrix.pureVecDensity (embedRealVec4 u))
        (Matrix.pureVecDensity (embedRealVec4 w)) = s := by
    rw [Matrix.traceDist_pureVecDensity_eq ((Matrix.star_dotProduct_self_eq_one_iff _).mp hu)
        ((Matrix.star_dotProduct_self_eq_one_iff _).mp hw),
      star_embedRealVec4_dotProduct, hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq,
      Real.sqrt_sq hs]
  have hNonAdv : ∀ i, Matrix.traceDist (σ i) (N (σ i)) = 1 := by
    intro i; match i with
    | 0 =>
      rw [hN0, hσ0]; exact hdist4 hUnit0 hUnitUPos 0 1 zero_le_one
        (by norm_num [v0, wPos, dotProduct, Fin.sum_univ_four]) (by norm_num)
    | 1 =>
      rw [hN1, hσ1]; exact hdist4 hUnit1 hUnitUPos 0 1 zero_le_one
        (by norm_num [v1, wPos, dotProduct, Fin.sum_univ_four]) (by norm_num)
    | 2 =>
      rw [hN2, hσ2]; exact hdist4 hUnit2 hUnitUNeg 0 1 zero_le_one
        (by norm_num [v2, wNeg, dotProduct, Fin.sum_univ_four]) (by norm_num)
    | 3 =>
      rw [hN3, hσ3]; exact hdist4 hUnit3 hUnitUNeg 0 1 zero_le_one
        (by norm_num [v3, wNeg, dotProduct, Fin.sum_univ_four]) (by norm_num)
  have hTrE (v : Fin 4 → ℝ) :
      RCLike.re (E₁ * Matrix.pureVecDensity (embedRealVec4 v)).trace =
        |v0 ⬝ᵥ v| ^ 2 + |e3 ⬝ᵥ v| ^ 2 := by
    dsimp only [E₁, P0]
    rw [Matrix.add_mul, Matrix.trace_add, map_add,
      Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
      Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
      star_embedRealVec4_dotProduct, star_embedRealVec4_dotProduct,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hTr0 : RCLike.re (E₁ * σ 0).trace = 1 := by
    rw [hσ0, hTrE]; norm_num [v0, e3, dotProduct, Fin.sum_univ_four]
  have hTr1 : RCLike.re (E₁ * σ 1).trace = 1 := by
    rw [hσ1, hTrE]; norm_num [v0, v1, e3, dotProduct, Fin.sum_univ_four]
  have hTr2 : RCLike.re (E₁ * σ 2).trace = 0 := by
    rw [hσ2, hTrE]; norm_num [v0, v2, e3, dotProduct, Fin.sum_univ_four]
  have hTr3 : RCLike.re (E₁ * σ 3).trace = 0 := by
    rw [hσ3, hTrE]; norm_num [v0, v3, e3, dotProduct, Fin.sum_univ_four]
  have hd0 : Matrix.traceDist (σ 2) (N (σ 0)) < binaryPovmConfidence E₁ (σ 2) - 1 / 2 := by
    rw [hN0, binaryPovmConfidence_def, hTr2, hσ2, hdist4 hUnit2 hUnitUPos (12 / 13) (5 / 13)
      (by norm_num) (by norm_num [v2, wPos, dotProduct, Fin.sum_univ_four]) (by norm_num)]
    norm_num
  have hd1 : Matrix.traceDist (σ 3) (N (σ 1)) < binaryPovmConfidence E₁ (σ 3) - 1 / 2 := by
    rw [hN1, binaryPovmConfidence_def, hTr3, hσ3, hdist4 hUnit3 hUnitUPos (63 / 65) (16 / 65)
      (by norm_num) (by norm_num [v3, wPos, dotProduct, Fin.sum_univ_four]) (by norm_num)]
    norm_num
  have hd2 : Matrix.traceDist (σ 0) (N (σ 2)) < binaryPovmConfidence E₁ (σ 0) - 1 / 2 := by
    rw [hN2, binaryPovmConfidence_def, hTr0, hσ0, hdist4 hUnit0 hUnitUNeg (12 / 13) (5 / 13)
      (by norm_num) (by norm_num [v0, wNeg, dotProduct, Fin.sum_univ_four]) (by norm_num)]
    norm_num
  have hd3 : Matrix.traceDist (σ 1) (N (σ 3)) < binaryPovmConfidence E₁ (σ 1) - 1 / 2 := by
    rw [hN3, binaryPovmConfidence_def, hTr1, hσ1, hdist4 hUnit1 hUnitUNeg (63 / 65) (16 / 65)
      (by norm_num) (by norm_num [v1, wNeg, dotProduct, Fin.sum_univ_four]) (by norm_num)]
    norm_num
  have hc0 : cLabel (σ 0) = 1 := by simp [cLabel, posSet, σ]
  have hc1 : cLabel (σ 1) = 1 := by simp [cLabel, posSet, σ]
  have hc2 : cLabel (σ 2) = -1 := by simp [cLabel, σ, hP2_notMem]
  have hc3 : cLabel (σ 3) = -1 := by simp [cLabel, σ, hP3_notMem]
  have hh0 : binaryPovmSignClassifier E₁ (σ 0) = 1 := by
    rw [binaryPovmSignClassifier_def, hTr0]; norm_num
  have hh1 : binaryPovmSignClassifier E₁ (σ 1) = 1 := by
    rw [binaryPovmSignClassifier_def, hTr1]; norm_num
  have hh2 : binaryPovmSignClassifier E₁ (σ 2) = -1 := by
    rw [binaryPovmSignClassifier_def, hTr2]; norm_num
  have hh3 : binaryPovmSignClassifier E₁ (σ 3) = -1 := by
    rw [binaryPovmSignClassifier_def, hTr3]; norm_num
  obtain ⟨-, -, hCleanLoss, hPertLoss, -⟩ :=
    quantum_fourState_crossClass_signLinearLoss_neg hE₁ hCleanDM
      (fun i ↦ hPresDM (σ i) (hCleanDM i)) (fun i ↦ hIrrAll (σ i))
      hc0 hc1 hc2 hc3 hh0 hh1 hh2 hh3 hd0 hd1 hd2 hd3
  exact ⟨E₁, cLabel, N, σ, hE₁, hInj, hCleanDM, hPresDM, hIrrAll, hNonAdv,
    hd0, hd1, hd2, hd3, hCleanLoss, hPertLoss⟩

open scoped Matrix MatrixOrder in
/-- Tie-boundary counterexample showing strict inequality `<` is necessary in Example 10
(`main.tex` L818): under the weak bound $\tau(\sigma_i^\pm, N(\sigma_i^\mp)) \le
p(\sigma_i^\pm) - 1/2$, an irrelevant perturbation on `Matrix (Fin 4) (Fin 4) ℂ` attains equality
$= 1/2$ in all four cross-class proximity conditions while $L = -4$, yet every perturbed state
sits on the tie boundary $\mathrm{Re}\,\mathrm{Tr}(E_1 N(\sigma_i)) = 1/2$, yielding
$\tilde{L} = 0 \neq 4$ under `binaryPovmSignClassifier` and under any threshold tie-breaking rule
`sgn : ℝ → ℝ`. -/
theorem counterexample_example10_tie_boundary :
    ∃ (E₁ : Matrix (Fin 4) (Fin 4) ℂ) (cLabel : Matrix (Fin 4) (Fin 4) ℂ → ℝ)
      (N : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (σ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      E₁.IsEffect ∧ Function.Injective σ ∧ (∀ i, (σ i).IsDensityMatrix) ∧
      (∀ τ, τ.IsDensityMatrix → (N τ).IsDensityMatrix) ∧
      (∀ τ, IsIrrelevantPerturbation cLabel N τ) ∧
      cLabel (σ 0) = 1 ∧ cLabel (σ 1) = 1 ∧ cLabel (σ 2) = -1 ∧ cLabel (σ 3) = -1 ∧
      (∀ i, binaryPovmConfidence E₁ (σ i) = 1) ∧
      Matrix.traceDist (σ 2) (N (σ 0)) = binaryPovmConfidence E₁ (σ 2) - 1 / 2 ∧
      Matrix.traceDist (σ 3) (N (σ 1)) = binaryPovmConfidence E₁ (σ 3) - 1 / 2 ∧
      Matrix.traceDist (σ 0) (N (σ 2)) = binaryPovmConfidence E₁ (σ 0) - 1 / 2 ∧
      Matrix.traceDist (σ 1) (N (σ 3)) = binaryPovmConfidence E₁ (σ 1) - 1 / 2 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ σ) = -4 ∧
      (∀ i, RCLike.re (E₁ * N (σ i)).trace = 1 / 2) ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) = 0 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) ≠ 4 ∧
      (∀ sgn : ℝ → ℝ,
        unnormSignLinearLoss 4 (cLabel ∘ σ)
          (fun i ↦ sgn (RCLike.re (E₁ * N (σ i)).trace - 1 / 2)) = 0 ∧
        unnormSignLinearLoss 4 (cLabel ∘ σ)
          (fun i ↦ sgn (RCLike.re (E₁ * N (σ i)).trace - 1 / 2)) ≠ 4) := by
  classical
  let σ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun i ↦ Matrix.pureVecDensity (Pi.single i 1)
  let ψ : Fin 4 → ℂ := ![3 / 5, 4 / 5, 0, 0]
  let Q : Matrix (Fin 4) (Fin 4) ℂ := Matrix.pureVecDensity ψ
  let E₁ : Matrix (Fin 4) (Fin 4) ℂ := σ 0 + σ 1
  let N0 : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (σ 0 + σ 2)
  let N1 : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (Q + σ 3)
  let N2 : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (σ 0 + σ 3)
  let N3 : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (σ 1 + σ 3)
  let N : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun τ ↦
    if τ = σ 0 then N0 else if τ = σ 1 then N1
    else if τ = σ 2 then N2 else if τ = σ 3 then N3 else τ
  let posSet : Set (Matrix (Fin 4) (Fin 4) ℂ) := {σ 0, σ 1, N0, N1}
  let cLabel : Matrix (Fin 4) (Fin 4) ℂ → ℝ := fun τ ↦ if τ ∈ posSet then 1 else -1
  have hInj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h := congrFun (congrFun hij i) i
    simp [σ, Matrix.pureVecDensity_apply, hne] at h
  have hCleanDM : ∀ i, (σ i).IsDensityMatrix := by
    intro i
    refine Matrix.isDensityMatrix_pureVecDensity ?_
    fin_cases i <;> simp [Fin.sum_univ_four]
  have hQ_norm : ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_four, ψ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Complex.norm_div, Complex.norm_ofNat]
    norm_num
  have hQ_dm : Q.IsDensityMatrix := Matrix.isDensityMatrix_pureVecDensity hQ_norm
  have hmix {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
      ((1 / 2 : ℝ) • (A + B)).IsDensityMatrix := by
    rw [smul_add]
    exact Matrix.convex_setOf_isDensityMatrix hA hB (by norm_num) (by norm_num) (by norm_num)
  have hN0_dm : N0.IsDensityMatrix := hmix (hCleanDM 0) (hCleanDM 2)
  have hN1_dm : N1.IsDensityMatrix := hmix hQ_dm (hCleanDM 3)
  have hN2_dm : N2.IsDensityMatrix := hmix (hCleanDM 0) (hCleanDM 3)
  have hN3_dm : N3.IsDensityMatrix := hmix (hCleanDM 1) (hCleanDM 3)
  have hPresDM : ∀ τ, τ.IsDensityMatrix → (N τ).IsDensityMatrix := by
    intro τ hτ; dsimp only [N]; split_ifs
    · exact hN0_dm
    · exact hN1_dm
    · exact hN2_dm
    · exact hN3_dm
    · exact hτ
  have hE₁ : E₁.IsEffect := by
    refine Matrix.isEffect_iff.mpr ⟨(Matrix.pureVecDensity_posSemidef _).add
      (Matrix.pureVecDensity_posSemidef _), ?_⟩
    have hcomp : (1 : Matrix (Fin 4) (Fin 4) ℂ) - E₁ = σ 2 + σ 3 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [E₁, σ, Matrix.pureVecDensity_apply]
    rw [hcomp]
    exact (Matrix.pureVecDensity_posSemidef _).add (Matrix.pureVecDensity_posSemidef _)
  have hpos_mem_props {τ : Matrix (Fin 4) (Fin 4) ℂ} (h : τ ∈ posSet) :
      (τ 3 3 = 0 ∨ τ 0 1 = (6 / 25 : ℂ)) ∧ (τ 2 2 = 0 ∨ τ 2 2 = (1 / 2 : ℂ)) := by
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (by simp [σ, Matrix.pureVecDensity_apply]),
        Or.inl (by simp [σ, Matrix.pureVecDensity_apply])⟩
    · exact ⟨Or.inl (by simp [σ, Matrix.pureVecDensity_apply]),
        Or.inl (by simp [σ, Matrix.pureVecDensity_apply])⟩
    · exact ⟨Or.inl (by simp [N0, σ, Matrix.pureVecDensity_apply]),
        Or.inr (by simp [N0, σ, Matrix.pureVecDensity_apply, Complex.real_smul])⟩
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · simp [N1, Q, ψ, σ, Matrix.pureVecDensity_apply, Complex.real_smul]; norm_num
      · simp [N1, Q, ψ, σ, Matrix.pureVecDensity_apply]
  have hσ2_notMem : σ 2 ∉ posSet := by
    intro h
    have h2 := (hpos_mem_props h).2
    have hval : (σ 2) 2 2 = 1 := by simp [σ, Matrix.pureVecDensity_apply]
    rw [hval] at h2
    rcases h2 with h0 | hhalf
    · norm_num at h0
    · norm_num at hhalf
  have hσ3_notMem : σ 3 ∉ posSet := by
    intro h
    have h1 := (hpos_mem_props h).1
    have hv3 : (σ 3) 3 3 = 1 := by simp [σ, Matrix.pureVecDensity_apply]
    have hv01 : (σ 3) 0 1 = 0 := by simp [σ, Matrix.pureVecDensity_apply]
    rw [hv3, hv01] at h1
    rcases h1 with h0 | h6
    · norm_num at h0
    · norm_num at h6
  have hN2_notMem : N2 ∉ posSet := by
    intro h
    have h1 := (hpos_mem_props h).1
    have hv3 : N2 3 3 = (1 / 2 : ℂ) := by
      simp [N2, σ, Matrix.pureVecDensity_apply, Complex.real_smul]
    have hv01 : N2 0 1 = 0 := by
      simp [N2, σ, Matrix.pureVecDensity_apply]
    rw [hv3, hv01] at h1
    rcases h1 with h0 | h6
    · norm_num at h0
    · norm_num at h6
  have hN3_notMem : N3 ∉ posSet := by
    intro h
    have h1 := (hpos_mem_props h).1
    have hv3 : N3 3 3 = (1 / 2 : ℂ) := by
      simp [N3, σ, Matrix.pureVecDensity_apply, Complex.real_smul]
    have hv01 : N3 0 1 = 0 := by
      simp [N3, σ, Matrix.pureVecDensity_apply]
    rw [hv3, hv01] at h1
    rcases h1 with h0 | h6
    · norm_num at h0
    · norm_num at h6
  have hIrr : ∀ τ, IsIrrelevantPerturbation cLabel N τ := by
    intro τ; rw [isIrrelevantPerturbation_iff]; dsimp only [N, cLabel]
    by_cases h0 : τ = σ 0
    · subst h0; simp [posSet]
    · by_cases h1 : τ = σ 1
      · subst h1; simp [posSet, h0]
      · by_cases h2 : τ = σ 2
        · subst h2; simp [h0, h1, hσ2_notMem, hN2_notMem]
        · by_cases h3 : τ = σ 3
          · subst h3; simp [h0, h1, h2, hσ3_notMem, hN3_notMem]
          · simp [h0, h1, h2, h3]
  have hN0 : N (σ 0) = N0 := by simp [N]
  have hN1 : N (σ 1) = N1 := by simp [N, hInj.ne (by decide : (1 : Fin 4) ≠ 0)]
  have hN2 : N (σ 2) = N2 := by
    simp [N, hInj.ne (by decide : (2 : Fin 4) ≠ 0), hInj.ne (by decide : (2 : Fin 4) ≠ 1)]
  have hN3 : N (σ 3) = N3 := by
    simp [N, hInj.ne (by decide : (3 : Fin 4) ≠ 0), hInj.ne (by decide : (3 : Fin 4) ≠ 1),
      hInj.ne (by decide : (3 : Fin 4) ≠ 2)]
  have hc0 : cLabel (σ 0) = 1 := by simp [cLabel, posSet]
  have hc1 : cLabel (σ 1) = 1 := by simp [cLabel, posSet]
  have hc2 : cLabel (σ 2) = -1 := by simp [cLabel, hσ2_notMem]
  have hc3 : cLabel (σ 3) = -1 := by simp [cLabel, hσ3_notMem]
  have hE_σ (i : Fin 4) :
      RCLike.re (E₁ * σ i).trace = if i = 0 ∨ i = 1 then 1 else 0 := by
    fin_cases i <;>
      simp [E₁, σ, Matrix.add_mul, Matrix.trace_add, dotProduct, Fin.sum_univ_four]
  have hConf : ∀ i, binaryPovmConfidence E₁ (σ i) = 1 := by
    intro i; fin_cases i <;> simp [hE_σ]
  have hdiag_dist {A B : Matrix (Fin 4) (Fin 4) ℂ}
      (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) (d : Fin 4 → ℝ)
      (hsub : A - B = Matrix.diagonal fun k ↦ (d k : ℂ)) (hsum : ∑ k : Fin 4, max (d k) 0 = 1 / 2) :
      Matrix.traceDist A B = 1 / 2 := by
    rw [← Matrix.posPartTrace_sub_eq_traceDist hA.isHermitian hB.isHermitian
      (hA.re_trace.trans hB.re_trace.symm), hsub]
    have hdiag := Matrix.posPartTrace_diagonal (𝕜 := ℂ) d
    simpa [RCLike.ofReal_real_eq_id] using hdiag.trans hsum
  have hd20 : Matrix.traceDist (σ 2) (N (σ 0)) = binaryPovmConfidence E₁ (σ 2) - 1 / 2 := by
    rw [hN0, hConf 2]
    have hsub : σ 2 - N0 =
        Matrix.diagonal fun k : Fin 4 ↦ ((![(-1 / 2 : ℝ), 0, 1 / 2, 0] k : ℝ) : ℂ) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [σ, N0, Matrix.pureVecDensity_apply, Complex.real_smul] <;> norm_num
    rw [hdiag_dist (hCleanDM 2) hN0_dm _ hsub (by simp [Fin.sum_univ_four]; norm_num)]
    norm_num
  have hd02 : Matrix.traceDist (σ 0) (N (σ 2)) = binaryPovmConfidence E₁ (σ 0) - 1 / 2 := by
    rw [hN2, hConf 0]
    have hsub : σ 0 - N2 =
        Matrix.diagonal fun k : Fin 4 ↦ ((![(1 / 2 : ℝ), 0, 0, -1 / 2] k : ℝ) : ℂ) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [σ, N2, Matrix.pureVecDensity_apply, Complex.real_smul] <;> norm_num
    rw [hdiag_dist (hCleanDM 0) hN2_dm _ hsub (by simp [Fin.sum_univ_four]; norm_num)]
    norm_num
  have hd13 : Matrix.traceDist (σ 1) (N (σ 3)) = binaryPovmConfidence E₁ (σ 1) - 1 / 2 := by
    rw [hN3, hConf 1]
    have hsub : σ 1 - N3 =
        Matrix.diagonal fun k : Fin 4 ↦ ((![(0 : ℝ), 1 / 2, 0, -1 / 2] k : ℝ) : ℂ) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [σ, N3, Matrix.pureVecDensity_apply, Complex.real_smul] <;> norm_num
    rw [hdiag_dist (hCleanDM 1) hN3_dm _ hsub (by simp [Fin.sum_univ_four]; norm_num)]
    norm_num
  have hd31 : Matrix.traceDist (σ 3) (N (σ 1)) = binaryPovmConfidence E₁ (σ 3) - 1 / 2 := by
    rw [hN1, hConf 3]
    have hQ_mul_Q : Q * Q = Q := Matrix.pureVecDensity_mul_self_of_norm_eq_one hQ_norm
    have hσ3_mul_σ3 : σ 3 * σ 3 = σ 3 :=
      Matrix.pureVecDensity_mul_self_of_norm_eq_one (by simp [Fin.sum_univ_four])
    have hQ_mul_σ3 : Q * σ 3 = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Q, ψ, σ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.pureVecDensity_apply]
    have hσ3_mul_Q : σ 3 * Q = 0 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Q, ψ, σ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.pureVecDensity_apply]
    let Δ : Matrix (Fin 4) (Fin 4) ℂ := σ 3 - N1
    let S : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (σ 3 + Q)
    have hΔ_eq : Δ = (1 / 2 : ℝ) • (σ 3 - Q) := by
      ext r s; simp only [Δ, N1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]
      push_cast; ring
    have hS_psd : S.PosSemidef :=
      ((hCleanDM 3).posSemidef.add hQ_dm.posSemidef).smul (by norm_num)
    have hΔ_herm : Δ.IsHermitian := (hCleanDM 3).isHermitian.sub hN1_dm.isHermitian
    have hSS : S * S = Δᴴ * Δ := by
      rw [hΔ_herm.eq, hΔ_eq]
      simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, hσ3_mul_σ3, hQ_mul_Q, hQ_mul_σ3, hσ3_mul_Q,
        add_zero, zero_add, sub_zero, zero_sub]
      simp [smul_neg]
    have hsqrt : CFC.sqrt (Δᴴ * Δ) = S := CFC.sqrt_unique hSS hS_psd.nonneg
    have hdist31 : Matrix.traceDist (σ 3) N1 = 1 / 2 := by
      rw [Matrix.traceDist_def, show σ 3 - N1 = Δ from rfl,
        Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt]
      simp only [S, Matrix.trace_smul, Matrix.trace_add, (hCleanDM 3).trace, hQ_dm.trace,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
      norm_num
    rw [hdist31]; norm_num
  have hCleanLoss :
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ σ) = -4 := by
    simp only [unnormSignLinearLoss_def, Fin.sum_univ_four, Function.comp_apply,
      hc0, hc1, hc2, hc3, binaryPovmSignClassifier_def, hE_σ]
    norm_num
  have hTie : ∀ i, RCLike.re (E₁ * N (σ i)).trace = 1 / 2 := by
    intro i
    have hE_diag : ∀ j : Fin 4, RCLike.re (E₁ * σ j).trace = if j = 0 ∨ j = 1 then 1 else 0 :=
      hE_σ
    match i with
    | 0 =>
      rw [hN0, Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, Matrix.mul_add, Matrix.trace_add, map_add, hE_diag 0, hE_diag 2]
      norm_num
    | 1 =>
      have hEQ : RCLike.re (E₁ * Q).trace = 1 := by
        dsimp only [E₁, σ, Q]
        rw [Matrix.add_mul, Matrix.trace_add, map_add,
          Matrix.re_trace_pureVecDensity_mul_pureVecDensity,
          Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
        simp [ψ, dotProduct, Fin.sum_univ_four]
        norm_num
      rw [hN1, Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, Matrix.mul_add, Matrix.trace_add, map_add, hEQ, hE_diag 3]
      norm_num
    | 2 =>
      rw [hN2, Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, Matrix.mul_add, Matrix.trace_add, map_add, hE_diag 0, hE_diag 3]
      norm_num
    | 3 =>
      rw [hN3, Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, Matrix.mul_add, Matrix.trace_add, map_add, hE_diag 1, hE_diag 3]
      norm_num
  have hPertLoss :
      unnormSignLinearLoss 4 (cLabel ∘ σ) (binaryPovmSignClassifier E₁ ∘ N ∘ σ) = 0 := by
    simp only [unnormSignLinearLoss_def, Fin.sum_univ_four, Function.comp_apply,
      hc0, hc1, hc2, hc3, binaryPovmSignClassifier_def, hTie]
    norm_num
  have hGen : ∀ sgn : ℝ → ℝ,
      unnormSignLinearLoss 4 (cLabel ∘ σ)
        (fun i ↦ sgn (RCLike.re (E₁ * N (σ i)).trace - 1 / 2)) = 0 ∧
      unnormSignLinearLoss 4 (cLabel ∘ σ)
        (fun i ↦ sgn (RCLike.re (E₁ * N (σ i)).trace - 1 / 2)) ≠ 4 := by
    intro sgn
    have h0 : unnormSignLinearLoss 4 (cLabel ∘ σ)
        (fun i ↦ sgn (RCLike.re (E₁ * N (σ i)).trace - 1 / 2)) = 0 := by
      simp only [unnormSignLinearLoss_def, Fin.sum_univ_four, Function.comp_apply,
        hc0, hc1, hc2, hc3, hTie, sub_self]
      ring
    exact ⟨h0, by rw [h0]; norm_num⟩
  exact ⟨E₁, cLabel, N, σ, hE₁, hInj, hCleanDM, hPresDM, hIrr, hc0, hc1, hc2, hc3, hConf,
    hd20, hd31, hd02, hd13, hCleanLoss, hTie, hPertLoss, by rw [hPertLoss]; norm_num, hGen⟩

end CrossClassTradeOff

end Papers.arxiv_2602_15079
