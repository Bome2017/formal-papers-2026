module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Azuma
public import Papers.arxiv_2608_18536.ChainLumpability

import Mathlib.Tactic.Positivity

/-!
# Azuma–Hoeffding Martingale Wrappers and Expected Weight Drift (Lemmas 3.5 & 3.7)

Formalizes the Azuma–Hoeffding martingale wrappers (Lemma 3.5),
random-matching pair-averaging identities, and the exact one-step expected drift identity and
bounds for the weight Markov chain $P$ (Lemma 3.7) from Section 3.1
of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from
Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.martingale_azuma_hoeffding_upper`,
  `Papers.arxiv_2608_18536.martingale_azuma_hoeffding_lower`: Lemma 3.5.
* `Papers.arxiv_2608_18536.expectedTwoBitWeight`,
  `Papers.arxiv_2608_18536.sum_perm_pair_avg`,
  `Papers.arxiv_2608_18536.sum_canonicalWeight_offDiag`: pair-averaging utilities on random
  ordered perfect matchings.
* `Papers.arxiv_2608_18536.oneStepExpectedWeight`,
  `Papers.arxiv_2608_18536.driftPoly`,
  `Papers.arxiv_2608_18536.oneStepExpectedWeight_sub_eq`,
  `Papers.arxiv_2608_18536.n_mul_driftPoly_le_oneStepExpectedWeight`,
  `Papers.arxiv_2608_18536.oneStepExpectedWeight_le_n_mul_driftPoly_add_one`: Lemma 3.7.

## Source correspondence

* `arxiv_ver.tex`, Section 3.1 (lines 760–769 and 800–819).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Azuma–Hoeffding Inequality for Martingales (Lemma 3.5) -/

private lemma azuma_nnreal_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {c : ℕ → ℝ} (N : ℕ)
    (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ c k) :
    let b : ℕ → ℝ≥0 := fun k ↦ ⟨max (c k) 0, le_max_right _ _⟩
    (∀ k < N, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ (b k : ℝ)) ∧
    ∑ k ∈ Finset.range N, (b k : ℝ) ^ 2 = ∑ k ∈ Finset.range N, c k ^ 2 := by
  intro b
  refine ⟨fun k hk ↦ (hbound k hk).mono fun _ hω ↦ hω.trans (le_max_left _ _),
    Finset.sum_congr rfl fun k hk ↦ ?_⟩
  obtain ⟨_, hω⟩ := (hbound k (Finset.mem_range.mp hk)).exists
  rw [show (b k : ℝ) = c k from max_eq_left ((abs_nonneg _).trans hω)]

/-- **Lemma 3.5 (Azuma–Hoeffding upper tail)**: if $(Y_k)$ is a
martingale on a probability space with $|Y_{k+1} - Y_k| \le c_k$ $\mu$-a.e. for $k < N$, then
for $\lambda \ge 0$, $\mu\{Y_N - Y_0 \ge \lambda\} \le \exp(-\lambda^2 / (2 \sum_{k<N} c_k^2))$. -/
theorem martingale_azuma_hoeffding_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} (hY : Martingale Y ℱ μ)
    {c : ℕ → ℝ} (N : ℕ) (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ c k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ Y N ω - Y 0 ω} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
  obtain ⟨hb, hsum⟩ := azuma_nnreal_bounds N hbound
  simpa only [hsum] using hY.supermartingale.measureReal_sub_ge_le_exp N hb hlam

/-- **Lemma 3.5 (Azuma–Hoeffding lower tail)**: dual lower-tail bound
$\mu\{Y_N - Y_0 \le -\lambda\} \le \exp(-\lambda^2 / (2 \sum_{k<N} c_k^2))$ for $\lambda \ge 0$.
-/
theorem martingale_azuma_hoeffding_lower {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} (hY : Martingale Y ℱ μ)
    {c : ℕ → ℝ} (N : ℕ) (hbound : ∀ k < N, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ c k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | Y N ω - Y 0 ω ≤ -lam} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range N, c k ^ 2)) := by
  obtain ⟨hb, hsum⟩ := azuma_nnreal_bounds N hbound
  simpa only [hsum] using hY.submartingale.measureReal_sub_le_neg_le_exp N hb hlam

/-! ### 2. One-Step Expected Weight and Drift Identity (Lemma 3.7) -/

/-- One-step expected Hamming weight $\mathbb{E}[X_{t+1} \mid X_t = w] =
\sum_{\ell = 0}^n \ell \, P(w, \ell)$ of the weight Markov chain $P$. -/
noncomputable def oneStepExpectedWeight (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (w : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (n + 1), (ℓ : ℝ) * weightChainKernel n K w ℓ

/-- Unfolding lemma for `oneStepExpectedWeight`. -/
lemma oneStepExpectedWeight_def (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ) (w : ℕ) :
    oneStepExpectedWeight n K w =
      ∑ ℓ ∈ Finset.range (n + 1), (ℓ : ℝ) * weightChainKernel n K w ℓ := rfl

/-- Expected drift polynomial $E(\alpha) = \alpha + 2 \frac{n}{n - 1} (1 - p_{11 \to 11}) \alpha
(\frac{3}{4} - \alpha)$ (Lemma 3.7, line 802). -/
noncomputable def driftPoly (n : ℕ) (p11 alpha : ℝ) : ℝ :=
  alpha + 2 * ((n : ℝ) / ((n : ℝ) - 1)) * (1 - p11) * alpha * (3 / 4 - alpha)

/-- Unfolding lemma for `driftPoly`. -/
lemma driftPoly_def (n : ℕ) (p11 alpha : ℝ) :
    driftPoly n p11 alpha =
      alpha + 2 * ((n : ℝ) / ((n : ℝ) - 1)) * (1 - p11) * alpha * (3 / 4 - alpha) := rfl

/-- One-step expected output Hamming weight of a single two-bit kernel step from pair `p`. -/
noncomputable def expectedTwoBitWeight (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (p : Bool × Bool) : ℝ :=
  ∑ q : Bool × Bool, (twoBitWeight q : ℝ) * K p q

/-- Unfolding lemma for `expectedTwoBitWeight`. -/
lemma expectedTwoBitWeight_def (K : (Bool × Bool) → (Bool × Bool) → ℝ) (p : Bool × Bool) :
    expectedTwoBitWeight K p = ∑ q : Bool × Bool, (twoBitWeight q : ℝ) * K p q := rfl

/-- Nonnegativity of `expectedTwoBitWeight`. -/
lemma expectedTwoBitWeight_nonneg {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (p : Bool × Bool) : 0 ≤ expectedTwoBitWeight K p :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hK.nonneg p q)

/-- Upper bound `expectedTwoBitWeight K p ≤ 2`. -/
lemma expectedTwoBitWeight_le_two {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (p : Bool × Bool) : expectedTwoBitWeight K p ≤ 2 := by
  have hle : expectedTwoBitWeight K p ≤ ∑ q : Bool × Bool, (2 : ℝ) * K p q :=
    Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
      (by rcases q with ⟨_ | _, _ | _⟩ <;> norm_num) (hK.nonneg p q)
  exact hle.trans_eq (by rw [← Finset.mul_sum, hK.row_sum p, mul_one])

/-- Pairwise difference bound `|expectedTwoBitWeight K p₁ - expectedTwoBitWeight K p₂| ≤ 2`. -/
lemma abs_expectedTwoBitWeight_sub_le_two {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (p₁ p₂ : Bool × Bool) :
    |expectedTwoBitWeight K p₁ - expectedTwoBitWeight K p₂| ≤ 2 :=
  abs_le.mpr ⟨by linarith [expectedTwoBitWeight_nonneg hK p₁, expectedTwoBitWeight_le_two hK p₂],
    by linarith [expectedTwoBitWeight_nonneg hK p₂, expectedTwoBitWeight_le_two hK p₁]⟩

private lemma expectedTwoBitWeight_sub_values {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) :
    (expectedTwoBitWeight K (false, false) - (twoBitWeight (false, false) : ℝ) = 0) ∧
    (expectedTwoBitWeight K (false, true) - (twoBitWeight (false, true) : ℝ) =
      K (false, true) (true, true)) ∧
    (expectedTwoBitWeight K (true, false) - (twoBitWeight (true, false) : ℝ) =
      K (true, false) (true, true)) ∧
    (expectedTwoBitWeight K (true, true) - (twoBitWeight (true, true) : ℝ) =
      -(1 - K (true, true) (true, true))) := by
  have hexp (p : Bool × Bool) : expectedTwoBitWeight K p =
      2 * K p (true, true) + K p (true, false) + K p (false, true) := by
    simp only [expectedTwoBitWeight_def, Fintype.sum_prod_type, Fintype.sum_bool,
      twoBitWeight_false_false, twoBitWeight_false_true, twoBitWeight_true_false,
      twoBitWeight_true_true]
    norm_num
  have hrow (p : Bool × Bool) : K p (true, true) + K p (true, false) +
      K p (false, true) + K p (false, false) = 1 := by
    have h := hK.row_sum p; rw [Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool] at h; linarith
  simp only [hexp, twoBitWeight_false_false, twoBitWeight_false_true,
    twoBitWeight_true_false, twoBitWeight_true_true, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK.zero_to_nonzero (by decide), hK.zero_to_nonzero (by decide),
      hK.zero_to_nonzero (by decide)]; norm_num
  · linarith [hrow (false, true), hK.nonzero_to_zero (false, true) (by decide)]
  · linarith [hrow (true, false), hK.nonzero_to_zero (true, false) (by decide)]
  · linarith [hrow (true, true), hK.nonzero_to_zero (true, true) (by decide)]

private lemma sum_bitStringWeight_mul_stringChainCondProb {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → Bool) :
    ∑ z : Fin n → Bool, (bitStringWeight z : ℝ) * stringChainCondProb K σ y z =
      ∑ k : Fin (n / 2),
        expectedTwoBitWeight K (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k))) := by
  rw [← Equiv.sum_comp (stringToPairsEquiv hn σ).symm
    (fun z ↦ (bitStringWeight z : ℝ) * stringChainCondProb K σ y z)]
  have hw : ∀ q : Fin (n / 2) → Bool × Bool,
      (bitStringWeight ((stringToPairsEquiv hn σ).symm q) : ℝ) =
        ∑ k : Fin (n / 2), (twoBitWeight (q k) : ℝ) := fun q ↦ by
    rw [← sum_twoBitWeight_pairs hn σ ((stringToPairsEquiv hn σ).symm q)]; push_cast
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa only [stringToPairsEquiv_apply] using congrArg (fun p ↦ (twoBitWeight p : ℝ))
        (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) k)
  have hp : ∀ q : Fin (n / 2) → Bool × Bool,
      stringChainCondProb K σ y ((stringToPairsEquiv hn σ).symm q) =
        ∏ j : Fin (n / 2), K (y (σ (pairFirstIdx j)), y (σ (pairSecondIdx j))) (q j) := fun q ↦ by
    rw [stringChainCondProb_def]
    exact Finset.prod_congr rfl fun j _ ↦
      congrArg (K _) (congrFun ((stringToPairsEquiv hn σ).apply_symm_apply q) j)
  simp_rw [hw, hp, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : ∀ q : Fin (n / 2) → Bool × Bool,
      (twoBitWeight (q k) : ℝ) *
          ∏ j : Fin (n / 2), K (y (σ (pairFirstIdx j)), y (σ (pairSecondIdx j))) (q j) =
        ∏ j : Fin (n / 2), (if j = k then (twoBitWeight (q j) : ℝ) else 1) *
          K (y (σ (pairFirstIdx j)), y (σ (pairSecondIdx j))) (q j) := fun q ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j b ↦ (if j = k then (twoBitWeight b : ℝ) else 1) *
    K (y (σ (pairFirstIdx j)), y (σ (pairSecondIdx j))) b),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Finset.prod_eq_one (fun j hj ↦ by
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, one_mul, hK.row_sum]),
    mul_one]
  simp only [↓reduceIte, expectedTwoBitWeight_def]

private lemma exists_perm_map_pair {α : Type*} {a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    ∃ τ : Equiv.Perm α, τ a₁ = a₂ ∧ τ b₁ = b₂ := by
  classical
  by_cases ha : a₁ = a₂
  · subst ha
    exact ⟨Equiv.swap b₁ b₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_left b₁ b₂⟩
  · let τ₁ := Equiv.swap a₁ a₂
    have hτ₁b : τ₁ b₁ ≠ a₂ := fun heq ↦
      h₁ (τ₁.injective (heq.trans (Equiv.swap_apply_left a₁ a₂).symm)).symm
    refine ⟨Equiv.swap (τ₁ b₁) b₂ * τ₁, ?_, by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩
    simp only [Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁b.symm h₂

/-- Uniform permutation averaging identity for any two distinct positions `i₀ ≠ j₀`:
`n!⁻¹ ∑ σ, g (σ i₀, σ j₀) = (n (n - 1))⁻¹ ∑ a, ∑ b ≠ a, g (a, b)`. -/
theorem sum_perm_pair_avg {n : ℕ} (hn2 : 2 ≤ n) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀)
    (g : Fin n × Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), g (σ i₀, σ j₀)) / (n.factorial : ℝ) =
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g (a, b)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let fiber : Fin n → Fin n → Finset (Equiv.Perm (Fin n)) := fun a b ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i₀ = a ∧ σ j₀ = b
  let c : ℕ := (fiber ⟨0, by omega⟩ ⟨1, by omega⟩).card
  have hcard : ∀ a b : Fin n, a ≠ b → (fiber a b).card = c := fun a b hab ↦ by
    obtain ⟨τ, hτa, hτb⟩ := exists_perm_map_pair
      (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp only [ne_eq, Fin.ext_iff]; omega) hab
    symm
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hσ.2.1, hτa],
        by simp [Equiv.Perm.mul_apply, hσ.2.2, hτb]⟩
    · intro σ hσ; rw [Finset.mem_filter] at hσ
      exact ⟨τ⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [Equiv.Perm.mul_apply, hσ.2.1, ← hτa],
        by simp [Equiv.Perm.mul_apply, hσ.2.2, ← hτb]⟩, by simp⟩
  let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hoff_eq (h : Fin n × Fin n → ℝ) :
      ∑ p ∈ offDiag, h p = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, h (a, b) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext b; simp [ne_comm]) fun _ _ ↦ rfl
  have hoff_sum (h : Fin n × Fin n → ℝ) :
      ∑ σ : Equiv.Perm (Fin n), h (σ i₀, σ j₀) = (c : ℝ) * ∑ p ∈ offDiag, h p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := offDiag)
      (g := fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ j₀))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective.ne hij⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [show Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ j₀) = p) = fiber p.1 p.2
      from by ext σ; simp [fiber, Prod.ext_iff],
      Finset.sum_congr rfl fun σ hσ ↦ congrArg h
        (Prod.ext (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2),
      Finset.sum_const, hcard p.1 p.2 (Finset.mem_filter.mp hp).2, nsmul_eq_mul]
  have hoff_card : (offDiag.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 := hoff_eq (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    rw [h1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hfact := hoff_sum (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hoff_card] at hfact
  have hc_ne : (c : ℝ) ≠ 0 := fun hc0 ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) (by rw [hc0, zero_mul] at hfact; exact hfact)
  have hnn1_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  rw [hoff_sum g, hoff_eq g, hfact]; field_simp [hc_ne, hnn1_ne]

/-- Exact off-diagonal pair sum over `canonicalWeightString n w` for any two-bit function `f` with
`f (false, false) = 0`. -/
theorem sum_canonicalWeight_offDiag {n w : ℕ} (hw : w ≤ n) (f : Bool × Bool → ℝ)
    (hf00 : f (false, false) = 0) :
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        f (canonicalWeightString n w a, canonicalWeightString n w b) =
      ((w : ℝ) ^ 2 - (w : ℝ)) * f (true, true) +
        (w : ℝ) * ((n : ℝ) - (w : ℝ)) * (f (true, false) + f (false, true)) := by
  let y₀ := canonicalWeightString n w
  have hT : (Finset.univ.filter fun a : Fin n ↦ y₀ a = true).card = w := by
    simpa only [bitStringWeight_def] using bitStringWeight_canonicalWeightString hw
  have hF : (Finset.univ.filter fun a : Fin n ↦ y₀ a = false).card = n - w := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun a ↦ y₀ a = true)
    have hnot : Finset.univ.filter (fun a : Fin n ↦ ¬(y₀ a = true)) =
        Finset.univ.filter (fun a : Fin n ↦ y₀ a = false) := by ext a; simp
    rw [hT, hnot, Finset.card_univ, Fintype.card_fin] at hpart; omega
  have hsingle (h : Bool → ℝ) :
      ∑ a : Fin n, h (y₀ a) = (w : ℝ) * h true + ((n : ℝ) - (w : ℝ)) * h false := by
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun a : Fin n ↦ y₀ a = true) ∪
          (Finset.univ.filter fun a : Fin n ↦ y₀ a = false) := by
      ext a; cases y₀ a <;> simp
    have hdisj : Disjoint (Finset.univ.filter fun a : Fin n ↦ y₀ a = true)
        (Finset.univ.filter fun a : Fin n ↦ y₀ a = false) := by
      rw [Finset.disjoint_filter]; intro a _ h1 h2; simp [h1] at h2
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const, hT,
      nsmul_eq_mul, Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, hF, nsmul_eq_mul, Nat.cast_sub hw]
  rw [← Finset.sum_congr rfl fun a _ ↦ (Finset.sum_erase_eq_sub (Finset.mem_univ a)).symm,
    Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ ↦ hsingle (fun b ↦ f (y₀ a, b)),
    hsingle (fun a ↦ (w : ℝ) * f (a, true) + ((n : ℝ) - (w : ℝ)) * f (a, false)),
    hsingle (fun a ↦ f (a, a)), hf00]
  ring

/-- **Lemma 3.7 (Exact one-step drift identity)**: for even $n \ge 2$,
a reversible two-bit kernel $K$, and $w \le n$,
$\mathbb{E}[X_{t+1} \mid X_t = w] - w = \frac{w}{2(n-1)}(1 - p_{11 \to 11})(3n - 4w + 1)$. -/
theorem oneStepExpectedWeight_sub_eq {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : ℕ} (hw : w ≤ n) :
    oneStepExpectedWeight n K w - (w : ℝ) =
      ((w : ℝ) / (2 * ((n : ℝ) - 1))) * (1 - K (true, true) (true, true)) *
        (3 * (n : ℝ) - 4 * (w : ℝ) + 1) := by
  let y₀ := canonicalWeightString n w
  have hy₀ : bitStringWeight y₀ = w := bitStringWeight_canonicalWeightString hw
  have hsum_w : oneStepExpectedWeight n K w =
      ∑ z : Fin n → Bool, (bitStringWeight z : ℝ) * stringChainKernel K y₀ z := by
    rw [oneStepExpectedWeight_def]
    have hrew : ∀ ℓ ∈ Finset.range (n + 1),
        (ℓ : ℝ) * weightChainKernel n K w ℓ =
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
            (bitStringWeight z : ℝ) * stringChainKernel K y₀ z := fun ℓ _ ↦ by
      rw [weightChainKernel_def]; simp only [hw, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hrew, Finset.sum_fiberwise_of_maps_to
      (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitStringWeight_le z)))]
  have hsub : oneStepExpectedWeight n K w - (w : ℝ) =
      (∑ k : Fin (n / 2), ∑ σ : Equiv.Perm (Fin n),
        (expectedTwoBitWeight K (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k))) -
          (twoBitWeight (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k))) : ℝ))) /
        (n.factorial : ℝ) := by
    rw [hsum_w]
    simp_rw [stringChainKernel_def, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [sum_bitStringWeight_mul_stringChainCondProb hn hK]
    have hw_avg : (w : ℝ) =
        (∑ _σ : Equiv.Perm (Fin n), (bitStringWeight y₀ : ℝ)) / (n.factorial : ℝ) := by
      rw [hy₀, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    nth_rw 1 [hw_avg]; rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
    simp_rw [fun σ : Equiv.Perm (Fin n) ↦ show
      (∑ k : Fin (n / 2),
          expectedTwoBitWeight K (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k)))) -
        (bitStringWeight y₀ : ℝ) =
      ∑ k : Fin (n / 2),
        (expectedTwoBitWeight K (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k))) -
          (twoBitWeight (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k))) : ℝ)) from by
      rw [← sum_twoBitWeight_pairs hn σ y₀]; push_cast; rw [Finset.sum_sub_distrib]]
    exact Finset.sum_comm
  rw [hsub, Finset.sum_div]
  simp_rw [fun k : Fin (n / 2) ↦ sum_perm_pair_avg hn2 (pairFirstIdx_ne_pairSecondIdx k)
    (fun ab ↦ expectedTwoBitWeight K (y₀ ab.1, y₀ ab.2) - (twoBitWeight (y₀ ab.1, y₀ ab.2) : ℝ))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨m, hm⟩ := hn
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    have : n / 2 = m := by omega
    rw [this, hm]; push_cast; ring
  have ⟨hf00, hf01, hf10, hf11⟩ := expectedTwoBitWeight_sub_values hK
  rw [hhalf, sum_canonicalWeight_offDiag hw
    (fun p ↦ expectedTwoBitWeight K p - (twoBitWeight p : ℝ)) hf00,
    hf01, hf10, hf11, add_comm (K (true, false) (true, true)), hK.add_transition_to_11]
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn0, hn1]; ring

private lemma n_mul_driftPoly_sub_eq {n : ℕ} (hn2 : 2 ≤ n) (p11 : ℝ) (w : ℕ) :
    (n : ℝ) * driftPoly n p11 ((w : ℝ) / n) - (w : ℝ) =
      ((w : ℝ) / (2 * ((n : ℝ) - 1))) * (1 - p11) * (3 * (n : ℝ) - 4 * (w : ℝ)) := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [driftPoly_def]; field_simp [hn0, hn1]; ring

/-- **Lemma 3.7 (Expected drift lower bound)**: for even $n \ge 2$,
a reversible two-bit kernel $K$, and $w \le n$,
$n \, E(w / n) \le \mathbb{E}[X_{t+1} \mid X_t = w]$. -/
theorem n_mul_driftPoly_le_oneStepExpectedWeight {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : ℕ} (hw : w ≤ n) :
    (n : ℝ) * driftPoly n (K (true, true) (true, true)) ((w : ℝ) / n) ≤
      oneStepExpectedWeight n K w := by
  have h1 := oneStepExpectedWeight_sub_eq hn hn2 hK hw
  have h2 := n_mul_driftPoly_sub_eq hn2 (K (true, true) (true, true)) w
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnonneg : 0 ≤ ((w : ℝ) / (2 * ((n : ℝ) - 1))) * (1 - K (true, true) (true, true)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg w) (by linarith)) (sub_nonneg.mpr hK.p11_lt_one.le)
  linarith

/-- **Lemma 3.7 (Expected drift upper bound)**: for even $n \ge 2$,
a reversible two-bit kernel $K$, and $w \le n$,
$\mathbb{E}[X_{t+1} \mid X_t = w] \le n \, E(w / n) + 1$. -/
theorem oneStepExpectedWeight_le_n_mul_driftPoly_add_one {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : ℕ} (hw : w ≤ n) :
    oneStepExpectedWeight n K w ≤
      (n : ℝ) * driftPoly n (K (true, true) (true, true)) ((w : ℝ) / n) + 1 := by
  have h1 := oneStepExpectedWeight_sub_eq hn hn2 hK hw
  have h2 := n_mul_driftPoly_sub_eq hn2 (K (true, true) (true, true)) w
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hwr : (w : ℝ) ≤ n := by exact_mod_cast hw
  have hdiv : (w : ℝ) / (2 * ((n : ℝ) - 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hle1 : ((w : ℝ) / (2 * ((n : ℝ) - 1))) * (1 - K (true, true) (true, true)) ≤ 1 :=
    (mul_le_mul hdiv (by linarith [hK.p11_pos]) (sub_nonneg.mpr hK.p11_lt_one.le)
      (by norm_num)).trans_eq (one_mul 1)
  linarith

end Papers.arxiv_2608_18536
