module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.CompositionRoutes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Chained Composition Reductions and Fixed-Message Bound (`arXiv:2609.38668v1`)

Formalizes Theorem 8.3 (`\label{thm:composition}`, `\eqref{eq:advpr}`, `\eqref{eq:advcpa}`) and
the Section 8.2 fixed-message improvement and numerical loss identities of Andrea Rondelli,
*"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice
Keys"* (`arXiv:2609.38668v1`), building on the uniform-key hybrid games in
`CompositionHybrids` and the Route 1 / Route 2 per-block reductions in `CompositionRoutes`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* `prUniformHybridGame_distAdv_le_route1`, `prUniformHybridGame_distAdv_le_route2`,
  `prUniformHybridGame_distAdv_le`: uniform-key hybrid telescoping bounds across all `ν + ℓ`
  ciphertext pairs.
* `prAdv_le_route1`, `prAdv_le_route2`, `prAdv_le`, `prAdv_le_of_avg`, `cpaAdv_le_route1`,
  `cpaAdv_le_route2`, `cpaAdv_le`, `cpaAdv_le_of_avg`, `cpaBitGuessAdv_le`, `framedPrAdv_le`,
  `framedCpaAdv_le`, `prAdv_le_of_le_blocks`, `cpaAdv_le_of_le_blocks`:
  Theorem 8.3 (`\label{thm:composition}`) confidentiality reductions.
* `prRoute1FixedDist`, `prAdv_fixedMessage_le`, `composition_default_factors`,
  `default_composition_nonvacuous`:
  Section 8.2 fixed-message improvement, numerical loss factors, and non-vacuity witness.

## Source correspondence

* Section 8.1, Theorem 8.3 (`\label{thm:composition}`, `\eqref{eq:advpr}`, `\eqref{eq:advcpa}`,
  lines 769–793): telescoping hybrid bounds and all PR / IND-CPA composition bounds.
* Section 8.2 (lines 800–803): `composition_default_factors`, `prRoute1FixedDist`,
  `prAdv_fixedMessage_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

open scoped Papers.arxiv_2609_38668

/-! ### Theorem 8.3 (`\label{thm:composition}`): adaptive PR and IND-CPA bounds -/

section CompositionTheorem83

private lemma abs_sub_le_three (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |d - c| :=
  calc |a - d| ≤ |a - c| + |c - d| := abs_sub_le a c d
    _ ≤ (|a - b| + |b - c|) + |c - d| := add_le_add_left (abs_sub_le a b c) _
    _ = |a - b| + |b - c| + |d - c| := by rw [abs_sub_comm c d]

private lemma abs_sub_le_four (a b m c d : ℝ) :
    |a - d| ≤ |a - b| + |b - m| + |c - m| + |d - c| :=
  calc |a - d| ≤ |a - m| + |m - d| := abs_sub_le a m d
    _ ≤ (|a - b| + |b - m|) + (|m - c| + |c - d|) :=
        add_le_add (abs_sub_le a b m) (abs_sub_le m c d)
    _ = |a - b| + |b - m| + |c - m| + |d - c| := by rw [abs_sub_comm m c, abs_sub_comm c d]; ring

private lemma le_add_min {a b c d : ℝ} (h1 : a ≤ b + c) (h2 : a ≤ b + d) : a ≤ b + min c d := by
  cases le_total c d <;> simp_all

private lemma prAdv_le_of_pk_and_unif (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) {B_pk B_unif : ℝ}
    (h1 : pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T)
      (prRunReal q n k T η ν ℓ H A₁ A₂) ≤ B_pk)
    (h2 : |pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H A₁ A₂)) -
      pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ A₁ A₂))| ≤ B_unif)
    (h3 : pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T)
      (prRunIdeal q n k T ν ℓ A₁ A₂) ≤ B_pk) :
    prAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * B_pk + B_unif := by
  rw [prAdv_def, prRealExp_def, prIdealExp_def]; rw [pmfDistAdv_def] at h1 h3
  linarith [abs_sub_le_three
    (pmfAcceptProb ((pkRealPMF q n k T η).bind (prRunReal q n k T η ν ℓ H A₁ A₂)))
    (pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H A₁ A₂)))
    (pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ A₁ A₂)))
    (pmfAcceptProb ((pkRealPMF q n k T η).bind (prRunIdeal q n k T ν ℓ A₁ A₂)))]

/-- Route 1 uniform-key hybrid telescoping bound across all `ν + ℓ` ciphertext pairs. -/
theorem prUniformHybridGame_distAdv_le_route1 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    [NeZero T] {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂) :
    |pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H A₁ A₂)) -
      pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ A₁ A₂))| ≤
      ((ν + ℓ : ℕ) : ℝ) * ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂) := by
  rw [← prUniformHybridGame_zero q n k T η ν ℓ H A₁ A₂,
    ← prUniformHybridGame_last q n k T η ν ℓ H A₁ A₂,
    ← sum_fin_sub (fun i ↦ pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
    prUniformHybridGame_adj_le_route1 q n k T η ν ℓ H A₁ A₂ i (h𝒟₂ i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Route 2 uniform-key hybrid telescoping bound across all `ν + ℓ` ciphertext pairs. -/
theorem prUniformHybridGame_distAdv_le_route2 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    |pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H A₁ A₂)) -
      pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ A₁ A₂))| ≤
      ((ν + ℓ : ℕ) : ℝ) * mlweAdv q n (k + T) k η 𝒟₃ := by
  rw [← prUniformHybridGame_zero q n k T η ν ℓ H A₁ A₂,
    ← prUniformHybridGame_last q n k T η ν ℓ H A₁ A₂,
    ← sum_fin_sub (fun i ↦ pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
    prUniformHybridGame_adj_le_route2 q n k T η ν ℓ H A₁ A₂ i (h𝒟₃ i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Combined uniform-key hybrid telescoping bound yielding `(ν + ℓ) * min (T * ε₂) ε₃`. -/
theorem prUniformHybridGame_distAdv_le (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    |pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H A₁ A₂)) -
      pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ A₁ A₂))| ≤
      ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg (ν + ℓ))]
  exact le_min (prUniformHybridGame_distAdv_le_route1 q n k T η ν ℓ H A₁ A₂ h𝒟₂)
    (prUniformHybridGame_distAdv_le_route2 q n k T η ν ℓ H A₁ A₂ h𝒟₃)

/-- Route 1 adaptive pseudorandomness composition bound `2 * T * ε₁ + (ν + ℓ) * (T * ε₂)`. -/
theorem prAdv_le_route1 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H A₁ A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunIdeal q n k T ν ℓ A₁ A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂) :
    prAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      ((ν + ℓ : ℕ) : ℝ) * ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂) := by
  rw [mul_assoc (2 : ℝ)]
  exact prAdv_le_of_pk_and_unif q n k T η ν ℓ H A₁ A₂
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).1)
    (prUniformHybridGame_distAdv_le_route1 q n k T η ν ℓ H A₁ A₂ h𝒟₂)
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).2)

/-- Route 2 adaptive pseudorandomness composition bound `2 * T * ε₁ + (ν + ℓ) * ε₃`, valid for
all `T : ℕ`. -/
theorem prAdv_le_route2 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H A₁ A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunIdeal q n k T ν ℓ A₁ A₂) j ∈ 𝒟₁)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    prAdv q n k T η ν ℓ H A₁ A₂ ≤
      2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ + ((ν + ℓ : ℕ) : ℝ) * mlweAdv q n (k + T) k η 𝒟₃ := by
  rw [mul_assoc (2 : ℝ)]
  exact prAdv_le_of_pk_and_unif q n k T η ν ℓ H A₁ A₂
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).1)
    (prUniformHybridGame_distAdv_le_route2 q n k T η ν ℓ H A₁ A₂ h𝒟₃)
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).2)

/-- Combined adaptive pseudorandomness composition bound `2 * T * ε₁ + (ν + ℓ) * min (T * ε₂) ε₃`
using step public-key hybrid distinguishers. -/
theorem prAdv_le (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H A₁ A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunIdeal q n k T ν ℓ A₁ A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    prAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg (ν + ℓ))]
  exact le_add_min (prAdv_le_route1 q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₂)
    (prAdv_le_route2 q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₃)

/-- Average-distinguisher variant of the combined pseudorandomness composition bound using
`pkHybridAvgDist`. -/
theorem prAdv_le_of_avg (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : pkHybridAvgDist q n k T η (prRunReal q n k T η ν ℓ H A₁ A₂) ∈ 𝒟₁ ∧
      pkHybridAvgDist q n k T η (prRunIdeal q n k T ν ℓ A₁ A₂) ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    prAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  rw [mul_assoc (2 : ℝ)]
  exact prAdv_le_of_pk_and_unif q n k T η ν ℓ H A₁ A₂
    (shared_matrix_hybrid_of_avg q n k T η _ h𝒟₁.1)
    (prUniformHybridGame_distAdv_le q n k T η ν ℓ H A₁ A₂ h𝒟₂ h𝒟₃)
    (shared_matrix_hybrid_of_avg q n k T η _ h𝒟₁.2)

/-- Left-challenge stage-1 adversary projecting `(m₀, m₁, st)` to `(m₀, st)`. -/
@[expose] def cpaLeftA1 {q n k T ℓ : ℕ} {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (pk : PublicKey q n k T) : PMF ((Fin ℓ → Fin n → Bool) × St) :=
  (A₁ pk).map fun (m₀, _, st) ↦ (m₀, st)

/-- Definitional expansion of `cpaLeftA1`. -/
theorem cpaLeftA1_def {q n k T ℓ : ℕ} {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (pk : PublicKey q n k T) :
    cpaLeftA1 A₁ pk = (A₁ pk).map fun (m₀, _, st) ↦ (m₀, st) := by rfl

/-- Right-challenge stage-1 adversary projecting `(m₀, m₁, st)` to `(m₁, st)`. -/
@[expose] def cpaRightA1 {q n k T ℓ : ℕ} {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (pk : PublicKey q n k T) : PMF ((Fin ℓ → Fin n → Bool) × St) :=
  (A₁ pk).map fun (_, m₁, st) ↦ (m₁, st)

/-- Definitional expansion of `cpaRightA1`. -/
theorem cpaRightA1_def {q n k T ℓ : ℕ} {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (pk : PublicKey q n k T) :
    cpaRightA1 A₁ pk = (A₁ pk).map fun (_, m₁, st) ↦ (m₁, st) := by rfl

/-- Left IND-CPA experiment equals `prRealExp` with `cpaLeftA1 A₁`. -/
theorem cpaExp_false_eq_prRealExp (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    cpaExp q n k T η ν ℓ H A₁ A₂ false = prRealExp q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ := by
  rw [cpaExp_def, prRealExp_def]; refine congrArg (PMF.bind _) (funext fun _ ↦ ?_)
  rw [prRunReal_def, cpaLeftA1_def, PMF.bind_map]; rfl

/-- Right IND-CPA experiment equals `prRealExp` with `cpaRightA1 A₁`. -/
theorem cpaExp_true_eq_prRealExp (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    cpaExp q n k T η ν ℓ H A₁ A₂ true = prRealExp q n k T η ν ℓ H (cpaRightA1 A₁) A₂ := by
  rw [cpaExp_def, prRealExp_def]; refine congrArg (PMF.bind _) (funext fun _ ↦ ?_)
  rw [prRunReal_def, cpaRightA1_def, PMF.bind_map]; rfl

/-- Shared middle-game equality: `prRunIdeal` depends on `(m₀, m₁)` only through common length
`ℓ`, so the left and right ideal executions are identical for every `pk`. -/
theorem prRunIdeal_cpa_eq (q n k T ν ℓ : ℕ) [NeZero q] [NeZero n] {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) :
    prRunIdeal q n k T ν ℓ (cpaLeftA1 A₁) A₂ pk =
      prRunIdeal q n k T ν ℓ (cpaRightA1 A₁) A₂ pk := by
  rw [prRunIdeal_def, prRunIdeal_def, cpaLeftA1_def, cpaRightA1_def, PMF.bind_map, PMF.bind_map]
  rfl

/-- Uniform-key shared middle game equality for IND-CPA left and right branches. -/
theorem pkUniformPMF_bind_prRunIdeal_cpa_eq (q n k T ν ℓ : ℕ) [NeZero q] [NeZero n] {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    (pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ (cpaLeftA1 A₁) A₂) =
      (pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ (cpaRightA1 A₁) A₂) :=
  congrArg (PMF.bind _) (funext (prRunIdeal_cpa_eq q n k T ν ℓ A₁ A₂))

private lemma cpaAdv_le_of_pk_and_unif (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) {B_pk B_unif : ℝ}
    (hpkL : pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T)
      (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) ≤ B_pk)
    (hblkL : |pmfAcceptProb ((pkUniformPMF q n k T).bind
        (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂)) -
      pmfAcceptProb ((pkUniformPMF q n k T).bind
        (prRunIdeal q n k T ν ℓ (cpaLeftA1 A₁) A₂))| ≤ B_unif)
    (hblkR : |pmfAcceptProb ((pkUniformPMF q n k T).bind
        (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂)) -
      pmfAcceptProb ((pkUniformPMF q n k T).bind
        (prRunIdeal q n k T ν ℓ (cpaRightA1 A₁) A₂))| ≤ B_unif)
    (hpkR : pmfDistAdv (pkRealPMF q n k T η) (pkUniformPMF q n k T)
      (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) ≤ B_pk) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * B_pk + 2 * B_unif := by
  rw [cpaAdv_def, cpaExp_false_eq_prRealExp, cpaExp_true_eq_prRealExp, prRealExp_def,
    prRealExp_def]
  rw [pmfDistAdv_def] at hpkL hpkR
  rw [← pkUniformPMF_bind_prRunIdeal_cpa_eq q n k T ν ℓ A₁ A₂] at hblkR
  linarith [abs_sub_le_four
    (pmfAcceptProb ((pkRealPMF q n k T η).bind (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂)))
    (pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂)))
    (pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ (cpaLeftA1 A₁) A₂)))
    (pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂)))
    (pmfAcceptProb ((pkRealPMF q n k T η).bind (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂)))]

/-- Route 1 IND-CPA composition bound `2 * T * ε₁ + 2 * (ν + ℓ) * (T * ε₂)` using only two
public-key hybrid transitions. -/
theorem cpaAdv_le_route1 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ),
      prRoute1AvgDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₂ ∧
      prRoute1AvgDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₂) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      2 * ((ν + ℓ : ℕ) : ℝ) * ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂) := by
  rw [mul_assoc (2 : ℝ) (T : ℝ), mul_assoc (2 : ℝ) ((ν + ℓ : ℕ) : ℝ)]
  exact cpaAdv_le_of_pk_and_unif q n k T η ν ℓ H A₁ A₂
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).1)
    (prUniformHybridGame_distAdv_le_route1 q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ fun i ↦ (h𝒟₂ i).1)
    (prUniformHybridGame_distAdv_le_route1 q n k T η ν ℓ H (cpaRightA1 A₁) A₂ fun i ↦ (h𝒟₂ i).2)
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).2)

/-- Route 2 IND-CPA composition bound `2 * T * ε₁ + 2 * (ν + ℓ) * ε₃`, using only two
public-key hybrid transitions and valid for all `T : ℕ`. -/
theorem cpaAdv_le_route2 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) j ∈ 𝒟₁)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ),
      prRoute2StepDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₃ ∧
      prRoute2StepDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₃) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ ≤
      2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ + 2 * ((ν + ℓ : ℕ) : ℝ) * mlweAdv q n (k + T) k η 𝒟₃ := by
  rw [mul_assoc (2 : ℝ) (T : ℝ), mul_assoc (2 : ℝ) ((ν + ℓ : ℕ) : ℝ)]
  exact cpaAdv_le_of_pk_and_unif q n k T η ν ℓ H A₁ A₂
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).1)
    (prUniformHybridGame_distAdv_le_route2 q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ fun i ↦ (h𝒟₃ i).1)
    (prUniformHybridGame_distAdv_le_route2 q n k T η ν ℓ H (cpaRightA1 A₁) A₂ fun i ↦ (h𝒟₃ i).2)
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).2)

/-- Combined IND-CPA composition bound `2 * T * ε₁ + 2 * (ν + ℓ) * min (T * ε₂) ε₃` using step
public-key hybrid distinguishers and only two public-key transitions. -/
theorem cpaAdv_le (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ),
      prRoute1AvgDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₂ ∧
      prRoute1AvgDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ),
      prRoute2StepDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₃ ∧
      prRoute2StepDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₃) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      2 * ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_add_min (cpaAdv_le_route1 q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₂)
    (cpaAdv_le_route2 q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₃)

/-- Average-distinguisher variant of the combined IND-CPA composition bound using
`pkHybridAvgDist`. -/
theorem cpaAdv_le_of_avg (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : pkHybridAvgDist q n k T η (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) ∈ 𝒟₁ ∧
      pkHybridAvgDist q n k T η (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ),
      prRoute1AvgDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₂ ∧
      prRoute1AvgDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ),
      prRoute2StepDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₃ ∧
      prRoute2StepDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₃) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      2 * ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  rw [mul_assoc (2 : ℝ) (T : ℝ), mul_assoc (2 : ℝ) ((ν + ℓ : ℕ) : ℝ)]
  exact cpaAdv_le_of_pk_and_unif q n k T η ν ℓ H A₁ A₂
    (shared_matrix_hybrid_of_avg q n k T η _ h𝒟₁.1)
    (prUniformHybridGame_distAdv_le q n k T η ν ℓ H (cpaLeftA1 A₁) A₂
      (fun i ↦ (h𝒟₂ i).1) (fun i ↦ (h𝒟₃ i).1))
    (prUniformHybridGame_distAdv_le q n k T η ν ℓ H (cpaRightA1 A₁) A₂
      (fun i ↦ (h𝒟₂ i).2) (fun i ↦ (h𝒟₃ i).2))
    (shared_matrix_hybrid_of_avg q n k T η _ h𝒟₁.2)

/-- Bit-guessing IND-CPA advantage bound `T * ε₁ + (ν + ℓ) * min (T * ε₂) ε₃`. -/
theorem cpaBitGuessAdv_le (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ),
      prRoute1AvgDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₂ ∧
      prRoute1AvgDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ),
      prRoute2StepDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₃ ∧
      prRoute2StepDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₃) :
    cpaBitGuessAdv q n k T η ν ℓ H A₁ A₂ ≤ (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  rw [cpaBitGuessAdv_eq_half_cpaAdv]
  linarith [cpaAdv_le q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₂ h𝒟₃]

/-- Byte-framed pseudorandomness composition bound lifted from `prAdv_le`. -/
theorem framedPrAdv_le (q k T η ν ℓ : ℕ) [NeZero q] [NeZero T] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T → PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q defaultN k k → PMF Bool)}
    {𝒟₂ : Set (MlweSample q defaultN (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q defaultN (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q defaultN k T η (prRunReal q defaultN k T η ν ℓ H
        (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q defaultN k T η (prRunIdeal q defaultN k T ν ℓ
        (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q defaultN k T η ν ℓ H
      (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q defaultN k T η ν ℓ H
      (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂ i ∈ 𝒟₃) :
    framedPrAdv q k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q defaultN k k η 𝒟₁ +
      ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q defaultN (k + 1) k η 𝒟₂)
        (mlweAdv q defaultN (k + T) k η 𝒟₃) := by
  rw [framedPrAdv_eq_prAdv]; exact prAdv_le q defaultN k T η ν ℓ H _ A₂ h𝒟₁ h𝒟₂ h𝒟₃

/-- Byte-framed IND-CPA composition bound lifted from `cpaAdv_le`. -/
theorem framedCpaAdv_le (q k T η ν ℓ : ℕ) [NeZero q] [NeZero T] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T → PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } ×
      { m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q defaultN k k → PMF Bool)}
    {𝒟₂ : Set (MlweSample q defaultN (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q defaultN (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q defaultN k T η (prRunReal q defaultN k T η ν ℓ H (cpaLeftA1 fun pk ↦
        (A₁ pk).map fun (m₀, m₁, st) ↦ (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂) j
        ∈ 𝒟₁ ∧
      pkHybridStepDist q defaultN k T η (prRunReal q defaultN k T η ν ℓ H (cpaRightA1 fun pk ↦
        (A₁ pk).map fun (m₀, m₁, st) ↦ (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂) j
        ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ),
      prRoute1AvgDist q defaultN k T η ν ℓ H (cpaLeftA1 fun pk ↦ (A₁ pk).map
        fun (m₀, m₁, st) ↦ (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂ i ∈ 𝒟₂ ∧
      prRoute1AvgDist q defaultN k T η ν ℓ H (cpaRightA1 fun pk ↦ (A₁ pk).map
        fun (m₀, m₁, st) ↦ (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ),
      prRoute2StepDist q defaultN k T η ν ℓ H (cpaLeftA1 fun pk ↦ (A₁ pk).map
        fun (m₀, m₁, st) ↦ (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂ i ∈ 𝒟₃ ∧
      prRoute2StepDist q defaultN k T η ν ℓ H (cpaRightA1 fun pk ↦ (A₁ pk).map
        fun (m₀, m₁, st) ↦ (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂ i ∈ 𝒟₃) :
    framedCpaAdv q k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q defaultN k k η 𝒟₁ +
      2 * ((ν + ℓ : ℕ) : ℝ) * min ((T : ℝ) * mlweAdv q defaultN (k + 1) k η 𝒟₂)
        (mlweAdv q defaultN (k + T) k η 𝒟₃) := by
  rw [framedCpaAdv_eq_cpaAdv]; exact cpaAdv_le q defaultN k T η ν ℓ H _ A₂ h𝒟₁ h𝒟₂ h𝒟₃

/-- Monotonicity in maximum block count: replacing `ν + ℓ` by any upper bound `L` in
`prAdv_le`. -/
theorem prAdv_le_of_le_blocks (q n k T η ν ℓ L : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (hL : ν + ℓ ≤ L)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H A₁ A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunIdeal q n k T ν ℓ A₁ A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ), prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    prAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      (L : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂) (mlweAdv q n (k + T) k η 𝒟₃) := by
  have hmin : 0 ≤ min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂) (mlweAdv q n (k + T) k η 𝒟₃) :=
    le_min (mul_nonneg (Nat.cast_nonneg T) (mlweAdv_nonneg _ _ _ _ _ _))
      (mlweAdv_nonneg _ _ _ _ _ _)
  have hblk := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hL) hmin
  linarith [prAdv_le q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₂ h𝒟₃]

/-- Monotonicity in maximum block count: replacing `ν + ℓ` by any upper bound `L` in
`cpaAdv_le`. -/
theorem cpaAdv_le_of_le_blocks (q n k T η ν ℓ L : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (hL : ν + ℓ ≤ L)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaLeftA1 A₁) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (cpaRightA1 A₁) A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ),
      prRoute1AvgDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₂ ∧
      prRoute1AvgDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₂)
    (h𝒟₃ : ∀ i : Fin (ν + ℓ),
      prRoute2StepDist q n k T η ν ℓ H (cpaLeftA1 A₁) A₂ i ∈ 𝒟₃ ∧
      prRoute2StepDist q n k T η ν ℓ H (cpaRightA1 A₁) A₂ i ∈ 𝒟₃) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ ≤ 2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ +
      2 * (L : ℝ) * min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂)
        (mlweAdv q n (k + T) k η 𝒟₃) := by
  have hmin : 0 ≤ min ((T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂) (mlweAdv q n (k + T) k η 𝒟₃) :=
    le_min (mul_nonneg (Nat.cast_nonneg T) (mlweAdv_nonneg _ _ _ _ _ _))
      (mlweAdv_nonneg _ _ _ _ _ _)
  have hblk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hL) zero_le_two) hmin
  linarith [cpaAdv_le q n k T η ν ℓ H A₁ A₂ h𝒟₁ h𝒟₂ h𝒟₃]

end CompositionTheorem83

/-! ### Section 8.2: Fixed-message improvement, default factors, and non-vacuity witness -/

section FixedMessageAndFactors

private def route1FixedBody (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (i : Fin (ν + ℓ)) (m : Fin ℓ → Fin n → Bool) (st : St) (iv : Fin 32 → UInt8)
    (pad : Fin ν → Fin n → Bool) (s : MlweSample q n (k + 1) k) : PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let full := prependBlocks pad m
  route1Core q n k T (blockSelector H iv full i)
    (fun pk u_i v_raw ↦ prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
      (u_i, v_raw + encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))) s

/-- Fixed-message `(k + 1, k)`-Module-LWE distinguisher when the plaintext distribution `msgDist`
is independent of `pk`: samples `(m, st)`, `iv`, `pad`, determines `t_i`, and plants the challenge
at `b t_i` with zero guessing loss. -/
def prRoute1FixedDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + 1) k) : PMF Bool :=
  msgDist.bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
    (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
      route1FixedBody q n k T η ν ℓ H A₂ i m st iv pad s

/-- Definitional expansion of `prRoute1FixedDist`. -/
theorem prRoute1FixedDist_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + 1) k) :
    prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i s =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      let A : Matrix (Fin k) (Fin k) (NegacyclicRing q n) := (s.1.submatrix Fin.castSucc id)ᵀ
      let z : Fin k → NegacyclicRing q n := s.1 (Fin.last k)
      msgDist.bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
          let full := prependBlocks pad m
          (finPiPMF (Function.update (fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n))
            (blockSelector H iv full i) (PMF.pure z))).bind fun b ↦
            prHybridTail q n k T η ν ℓ H A₂ i (A, b) st iv full
              ((fun a ↦ s.2 a.castSucc), s.2 (Fin.last k) +
                encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c))) := by
  dsimp only [prRoute1FixedDist, route1FixedBody]
  simp only [route1Core_def]

private lemma route1Fixed_bind_eq (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (P : PMF (MlweSample q n (k + 1) k)) (cutoff : ℕ)
    (hstep : ∀ m st iv pad, P.bind (route1FixedBody q n k T η ν ℓ H A₂ i m st iv pad) =
      (pkUniformPMF q n k T).bind fun pk ↦
        hybridBlockRun q n k T η ν ℓ H A₂ cutoff pk st iv (prependBlocks pad m)) :
    P.bind (prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i) =
      prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ cutoff := by
  have hfun : prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i = fun s ↦
      msgDist.bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
          route1FixedBody q n k T η ν ℓ H A₂ i m st iv pad s := rfl
  rw [hfun, pmf_bind_comm_three P msgDist (uniformPMF (Fin 32 → UInt8))
    (uniformPMF (Fin ν → Fin n → Bool))]
  simp_rw [hstep, ← pmf_bind_comm_three (pkUniformPMF q n k T) msgDist
    (uniformPMF (Fin 32 → UInt8)) (uniformPMF (Fin ν → Fin n → Bool)), prUniformHybridGame_def]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  rw [prHybridRun_def]
  simp_rw [hybridBlockRun_def]

/-- On real `(k + 1, k)`-Module-LWE samples, `prRoute1FixedDist ... i` simulates
`prUniformHybridGame ... i.val` exactly. -/
theorem mlweRealPMF_bind_prRoute1FixedDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    (mlweRealPMF q n (k + 1) k η).bind (prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i) =
      prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ i.val :=
  route1Fixed_bind_eq q n k T η ν ℓ H msgDist A₂ i _ i.val fun m st iv pad ↦ by
    have hbody : route1FixedBody q n k T η ν ℓ H A₂ i m st iv pad =
        route1Core q n k T (blockSelector H iv (prependBlocks pad m) i) _ := rfl
    rw [hbody, mlweRealPMF_bind_route1Core]
    exact congrArg (PMF.bind _) (funext fun pk ↦
      encBlockCoins_bind_prHybridTail q n k T η ν ℓ H A₂ i pk st iv (prependBlocks pad m))

/-- On uniform `(k + 1, k)`-Module-LWE samples, `prRoute1FixedDist ... i` simulates
`prUniformHybridGame ... (i.val + 1)` exactly. -/
theorem mlweUniformPMF_bind_prRoute1FixedDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    (mlweUniformPMF q n (k + 1) k).bind (prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i) =
      prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ (i.val + 1) :=
  route1Fixed_bind_eq q n k T η ν ℓ H msgDist A₂ i _ (i.val + 1) fun m st iv pad ↦ by
    have hbody : route1FixedBody q n k T η ν ℓ H A₂ i m st iv pad =
        route1Core q n k T (blockSelector H iv (prependBlocks pad m) i) _ := rfl
    rw [hbody, mlweUniformPMF_bind_route1Core]
    exact congrArg (PMF.bind _) (funext fun pk ↦
      uniform_bind_prHybridTail q n k T η ν ℓ H A₂ i pk st iv (prependBlocks pad m))

/-- Exact `(k + 1, k)`-Module-LWE advantage identity for `prRoute1FixedDist`:
`|Pr[G_i = true] - Pr[G_{i+1} = true]|` with zero `1 / T` guessing loss. -/
theorem mlweDistAdv_prRoute1FixedDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    mlweDistAdv q n (k + 1) k η (prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i) =
      |pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ i.val) -
        pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ (i.val + 1))| := by
  rw [mlweDistAdv_def, pmfDistAdv_def, mlweRealPMF_bind_prRoute1FixedDist,
    mlweUniformPMF_bind_prRoute1FixedDist]

/-- Fixed-message pseudorandomness improvement: when the stage-1 message distribution is
independent of `pk`, `prAdv` is bounded by `2 * T * ε₁ + (ν + ℓ) * ε₂` without the factor of
`T` on `ε₂`. -/
theorem prAdv_fixedMessage_le (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (msgDist : PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    {𝒟₁ : Set (MlweSample q n k k → PMF Bool)} {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    (h𝒟₁ : ∀ j : Fin T,
      pkHybridStepDist q n k T η (prRunReal q n k T η ν ℓ H (fun _ ↦ msgDist) A₂) j ∈ 𝒟₁ ∧
      pkHybridStepDist q n k T η (prRunIdeal q n k T ν ℓ (fun _ ↦ msgDist) A₂) j ∈ 𝒟₁)
    (h𝒟₂ : ∀ i : Fin (ν + ℓ), prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i ∈ 𝒟₂) :
    prAdv q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ ≤
      2 * (T : ℝ) * mlweAdv q n k k η 𝒟₁ + ((ν + ℓ : ℕ) : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂ := by
  have hunif :
      |pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H (fun _ ↦ msgDist) A₂))
        - pmfAcceptProb ((pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ (fun _ ↦ msgDist) A₂))|
        ≤ ((ν + ℓ : ℕ) : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂ := by
    rw [← prUniformHybridGame_zero q n k T η ν ℓ H (fun _ ↦ msgDist) A₂,
      ← prUniformHybridGame_last q n k T η ν ℓ H (fun _ ↦ msgDist) A₂,
      ← sum_fin_sub (fun i ↦
        pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ i))]
    have hstep : ∀ i : Fin (ν + ℓ),
        |pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ i.val) -
          pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H (fun _ ↦ msgDist) A₂ (i.val + 1))| ≤
          mlweAdv q n (k + 1) k η 𝒟₂ := fun i ↦ by
      rw [← mlweDistAdv_prRoute1FixedDist q n k T η ν ℓ H msgDist A₂ i]
      exact mlweDistAdv_le_mlweAdv q n (k + 1) k η (h𝒟₂ i)
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq <| by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [mul_assoc (2 : ℝ)]
  exact prAdv_le_of_pk_and_unif q n k T η ν ℓ H (fun _ ↦ msgDist) A₂
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).1) hunif
    (shared_matrix_hybrid q n k T η _ fun j ↦ (h𝒟₁ j).2)

/-- Concrete reduction-loss arithmetic identities at default `T = 16`, `k = 3`, `L = 64`, and
`L = 32768`. -/
theorem composition_default_factors :
    2 * defaultT = 32 ∧ 2 * defaultT = 2 ^ 5 ∧ 2 * 64 * defaultT = 2048 ∧
      2 * 64 * defaultT = 2 ^ 11 ∧ 2 * 64 = 128 ∧ 2 * 64 = 2 ^ 7 ∧
      defaultK + defaultT = 19 ∧ 2 * 32768 * defaultT = 2 ^ 20 ∧ 2 * 32768 = 2 ^ 16 := by
  decide

/-- Non-vacuity witness instantiating the composition bounds at default parameters with
`xorDomainHash`, a genuinely public-key-dependent adversary, distinct CPA challenge messages, and
nonempty distinguisher families. -/
theorem default_composition_nonvacuous :
    let H := xorDomainHash defaultN defaultT
    let hn : 1 ≤ defaultN := by decide
    let pkBit (pk : PublicKey defaultQ defaultN defaultK defaultT) : Bool :=
      decide ((coeffEquiv defaultQ defaultN hn (pk.2 0 0) 0).val % 2 = 1)
    let A₁_pr (pk : PublicKey defaultQ defaultN defaultK defaultT) :
        PMF ((Fin 1 → Fin defaultN → Bool) × Bool) := PMF.pure (fun _ _ ↦ pkBit pk, pkBit pk)
    let A₁_cpa (pk : PublicKey defaultQ defaultN defaultK defaultT) :
        PMF ((Fin 1 → Fin defaultN → Bool) × (Fin 1 → Fin defaultN → Bool) × Bool) :=
      PMF.pure (fun _ _ ↦ pkBit pk, fun _ _ ↦ !pkBit pk, pkBit pk)
    let A₂ : Bool × StreamCT defaultQ defaultN defaultK (1 + 1) → PMF Bool :=
      fun (st, iv, pairs) ↦ PMF.pure (xor st (xor (decide ((iv 0).toNat % 2 = 1))
        (decide ((coeffEquiv defaultQ defaultN hn (pairs 0).2 0).val % 2 = 1))))
    let 𝒟₁ : Set (MlweSample defaultQ defaultN defaultK defaultK → PMF Bool) :=
      {D | ∃ j : Fin defaultT,
        D = pkHybridStepDist defaultQ defaultN defaultK defaultT defaultEta
              (prRunReal defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_pr A₂) j ∨
        D = pkHybridStepDist defaultQ defaultN defaultK defaultT defaultEta
              (prRunIdeal defaultQ defaultN defaultK defaultT 1 1 A₁_pr A₂) j ∨
        D = pkHybridStepDist defaultQ defaultN defaultK defaultT defaultEta
              (prRunReal defaultQ defaultN defaultK defaultT defaultEta 1 1 H
                (cpaLeftA1 A₁_cpa) A₂) j ∨
        D = pkHybridStepDist defaultQ defaultN defaultK defaultT defaultEta
              (prRunReal defaultQ defaultN defaultK defaultT defaultEta 1 1 H
                (cpaRightA1 A₁_cpa) A₂) j}
    let 𝒟₂ : Set (MlweSample defaultQ defaultN (defaultK + 1) defaultK → PMF Bool) :=
      {D | ∃ i : Fin (1 + 1),
        D = prRoute1AvgDist defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_pr A₂ i ∨
        D = prRoute1AvgDist defaultQ defaultN defaultK defaultT defaultEta 1 1 H
              (cpaLeftA1 A₁_cpa) A₂ i ∨
        D = prRoute1AvgDist defaultQ defaultN defaultK defaultT defaultEta 1 1 H
              (cpaRightA1 A₁_cpa) A₂ i}
    let 𝒟₃ : Set (MlweSample defaultQ defaultN (defaultK + defaultT) defaultK → PMF Bool) :=
      {D | ∃ i : Fin (1 + 1),
        D = prRoute2StepDist defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_pr A₂ i ∨
        D = prRoute2StepDist defaultQ defaultN defaultK defaultT defaultEta 1 1 H
              (cpaLeftA1 A₁_cpa) A₂ i ∨
        D = prRoute2StepDist defaultQ defaultN defaultK defaultT defaultEta 1 1 H
              (cpaRightA1 A₁_cpa) A₂ i}
    A₁_pr (0, 0) ≠ A₁_pr (0, fun _ _ ↦ 1) ∧ A₁_cpa (0, 0) ≠ A₁_cpa (0, fun _ _ ↦ 1) ∧
      (∀ pk, (fun (_ : Fin 1) (_ : Fin defaultN) ↦ pkBit pk) ≠
        (fun (_ : Fin 1) (_ : Fin defaultN) ↦ !pkBit pk)) ∧
      𝒟₁.Nonempty ∧ 𝒟₂.Nonempty ∧ 𝒟₃.Nonempty ∧
      prAdv defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_pr A₂ ≤
        2 * (defaultT : ℝ) * mlweAdv defaultQ defaultN defaultK defaultK defaultEta 𝒟₁ +
          ((1 + 1 : ℕ) : ℝ) * min ((defaultT : ℝ) *
              mlweAdv defaultQ defaultN (defaultK + 1) defaultK defaultEta 𝒟₂)
            (mlweAdv defaultQ defaultN (defaultK + defaultT) defaultK defaultEta 𝒟₃) ∧
      cpaAdv defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_cpa A₂ ≤
        2 * (defaultT : ℝ) * mlweAdv defaultQ defaultN defaultK defaultK defaultEta 𝒟₁ +
          2 * ((1 + 1 : ℕ) : ℝ) * min ((defaultT : ℝ) *
              mlweAdv defaultQ defaultN (defaultK + 1) defaultK defaultEta 𝒟₂)
            (mlweAdv defaultQ defaultN (defaultK + defaultT) defaultK defaultEta 𝒟₃) := by
  intro H hn pkBit A₁_pr A₁_cpa A₂ 𝒟₁ 𝒟₂ 𝒟₃
  have hbit0 : pkBit (0, 0) = false := by simp [pkBit, coeffEquiv_zero]
  have hbit1 : pkBit (0, fun _ _ ↦ 1) = true := by
    simp only [pkBit, coeffEquiv_one]; simp only [Fin.val_zero, ↓reduceIte]; decide
  refine ⟨?_, ?_, ?_, ⟨_, ⟨0, Or.inl rfl⟩⟩, ⟨_, ⟨0, Or.inl rfl⟩⟩, ⟨_, ⟨0, Or.inl rfl⟩⟩, ?_, ?_⟩
  · intro heq
    have hp := congrArg (fun f : PMF ((Fin 1 → Fin defaultN → Bool) × Bool) ↦
      f (fun _ _ ↦ false, false)) heq
    simp [A₁_pr, hbit0, hbit1] at hp
  · intro heq
    have hp := congrArg (fun f : PMF ((Fin 1 → Fin defaultN → Bool) ×
        (Fin 1 → Fin defaultN → Bool) × Bool) ↦
      f (fun _ _ ↦ false, fun _ _ ↦ true, false)) heq
    simp [A₁_cpa, hbit0, hbit1] at hp
  · intro pk heq; have h0 := congrFun (congrFun heq 0) 0; cases pkBit pk <;> simp at h0
  · exact prAdv_le defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_pr A₂
      (fun j ↦ ⟨⟨j, Or.inl rfl⟩, ⟨j, Or.inr (Or.inl rfl)⟩⟩)
      (fun i ↦ ⟨i, Or.inl rfl⟩) (fun i ↦ ⟨i, Or.inl rfl⟩)
  · exact cpaAdv_le defaultQ defaultN defaultK defaultT defaultEta 1 1 H A₁_cpa A₂
      (fun j ↦ ⟨⟨j, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩⟩)
      (fun i ↦ ⟨⟨i, Or.inr (Or.inl rfl)⟩, ⟨i, Or.inr (Or.inr rfl)⟩⟩)
      (fun i ↦ ⟨⟨i, Or.inr (Or.inl rfl)⟩, ⟨i, Or.inr (Or.inr rfl)⟩⟩)

end FixedMessageAndFactors

end Papers.arxiv_2609_38668
