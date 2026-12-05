module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13087.GeneralSetting
public import Papers.arxiv_2606_13087.SymmetricExistence
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Scalar Discounted LQ Games: Non-Symmetric Profiles and Outer-Root Bijection

This module establishes the bipartition characterization of non-symmetric feedback Nash equilibria
(FNE) in symmetric scalar discounted $N$-player linear-quadratic games under standard Lean axioms:

1. **Non-symmetric profiles and hyperbolic bipartitions**: `IsNonSymmProfile`,
   `symmBranchProfile`, aggregate sum `policySum_symmBranchProfile`, complement symmetry
   `symmBranchProfile_compl`, and non-symmetry characterization
   `isNonSymmProfile_symmBranchProfile_iff`.
2. **Characteristic function $\Phi_p$ and algebraic identities**: `symmPhi`, `symmPhi_neg_a`,
   `branchHMinus_add_sub_eq_symmPhi`, `symmPhi_succ_sub`, `symmPhi_div_eq`,
   `symmPhi_at_neg_sqrt_pos_a`, `symmPhi_at_neg_sign_sqrt`, and `symmPhi_ne_zero_of_mul_nonneg`.
3. **Bijection between non-symmetric FNE and outer roots**: `OuterSymmBranchTriple`,
   `isFNE_symmBranchProfile_of_symmPhi_eq_zero`,
   `isStableFNE_symmBranchProfile_of_symmPhi_eq_zero`,
   `existsUnique_symmBranchProfile_of_isFNE`, `nonSymmFNEEquivOuterTriple`, and
   `nonSymmStableFNEEquivOuterTriple`.

## Main declarations

- `IsNonSymmProfile`, `symmBranchProfile`, `policySum_symmBranchProfile`, `symmBranchProfile_compl`,
  `isNonSymmProfile_symmBranchProfile_iff`: non-symmetric feedback profiles and hyperbolic
  two-value assignments.
- `symmPhi`, `symmPhi_neg_a`, `branchHMinus_add_sub_eq_symmPhi`, `symmPhi_succ_sub`,
  `symmPhi_div_eq`, `symmPhi_at_neg_sign_sqrt`, `symmPhi_ne_zero_of_mul_nonneg`: characteristic
  scalar function $\Phi_p$ and its shift/inversion symmetries.
- `OuterSymmBranchTriple`, `nonSymmFNEEquivOuterTriple`, `nonSymmStableFNEEquivOuterTriple`:
  exact bijection between non-symmetric equilibria and outer roots $\sqrt{\sigma_0} < |k|$.

## Source correspondence

Anchored to Section 4 (`\label{sec:symmetric_setting}`, Eqs. `\ref{eq:S_p}`--`\ref{eq:prop_phi}`)
of `LQ_N_player.tex` (`arXiv:2606.13087v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Non-symmetric profiles and hyperbolic bipartitions -/

section Profiles

/-- A feedback profile `k : Fin N → ℝ` is non-symmetric if at least two players use distinct
feedback gains. -/
def IsNonSymmProfile {N : ℕ} (k : Fin N → ℝ) : Prop :=
  ∃ i j : Fin N, k i ≠ k j

/-- Definitional identity for `IsNonSymmProfile`. -/
theorem isNonSymmProfile_def {N : ℕ} (k : Fin N → ℝ) :
    IsNonSymmProfile k = (∃ i j : Fin N, k i ≠ k j) :=
  rfl

/-- Logical characterization of `IsNonSymmProfile`. -/
@[simp, grind =]
theorem isNonSymmProfile_iff {N : ℕ} (k : Fin N → ℝ) :
    IsNonSymmProfile k ↔ ∃ i j : Fin N, k i ≠ k j :=
  Iff.rfl

/-- A feedback profile fails to be non-symmetric if and only if it is constant across players. -/
theorem not_isNonSymmProfile_iff_exists_const {N : ℕ} (k : Fin N → ℝ) :
    ¬ IsNonSymmProfile k ↔ ∃ c : ℝ, k = fun _ ↦ c := by
  rw [isNonSymmProfile_iff]
  push Not
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ i j ↦ by rw [hc]⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
  · exact ⟨k ⟨0, hN⟩, funext fun i ↦ h i ⟨0, hN⟩⟩

/-- Constant profiles are never non-symmetric. -/
lemma not_isNonSymmProfile_const (N : ℕ) (c : ℝ) : ¬ IsNonSymmProfile (fun _ : Fin N ↦ c) :=
  (not_isNonSymmProfile_iff_exists_const _).mpr ⟨c, rfl⟩

/-- Every zero-player profile fails `IsNonSymmProfile`. -/
lemma not_isNonSymmProfile_zero_players (k : Fin 0 → ℝ) : ¬ IsNonSymmProfile k := by
  rw [isNonSymmProfile_iff]; rintro ⟨i, _⟩; exact Fin.elim0 i

/-- Two-value hyperbolic bipartition profile assigning `k` to players in `I` and `σ₀ / k` to
players outside `I`. -/
def symmBranchProfile (N : ℕ) (σ₀ : ℝ) (I : Finset (Fin N)) (k : ℝ) : Fin N → ℝ :=
  fun i ↦ if i ∈ I then k else σ₀ / k

/-- Definitional identity for `symmBranchProfile`. -/
theorem symmBranchProfile_def (N : ℕ) (σ₀ : ℝ) (I : Finset (Fin N)) (k : ℝ) :
    symmBranchProfile N σ₀ I k = fun i ↦ if i ∈ I then k else σ₀ / k := rfl

/-- Pointwise evaluation of `symmBranchProfile`. -/
@[simp, grind =]
lemma symmBranchProfile_apply (N : ℕ) (σ₀ : ℝ) (I : Finset (Fin N)) (k : ℝ) (i : Fin N) :
    symmBranchProfile N σ₀ I k i = if i ∈ I then k else σ₀ / k := rfl

private lemma card_univ_sdiff {N : ℕ} (I : Finset (Fin N)) :
    (Finset.univ \ I).card = N - I.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Aggregate feedback gain of `symmBranchProfile N σ₀ I k`. -/
theorem policySum_symmBranchProfile (N : ℕ) (σ₀ : ℝ) (I : Finset (Fin N)) (k : ℝ) :
    policySum (symmBranchProfile N σ₀ I k) =
      (I.card : ℝ) * k + ((N : ℝ) - (I.card : ℝ)) * (σ₀ / k) := by
  rw [policySum_def]
  simp only [symmBranchProfile_apply]
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ_sdiff]
  rw [Nat.cast_sub (by simpa using Finset.card_le_univ I)]

/-- Complementing the index subset `I` swaps `k` and `σ₀ / k` in `symmBranchProfile` when
$\sigma_0 \ne 0$. -/
theorem symmBranchProfile_compl (N : ℕ) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (I : Finset (Fin N)) (k : ℝ) :
    symmBranchProfile N σ₀ (Finset.univ \ I) (σ₀ / k) = symmBranchProfile N σ₀ I k := by
  ext i
  simp only [symmBranchProfile_apply, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hi : i ∈ I
  · simp [hi, div_div_eq_mul_div, mul_div_cancel_left₀ k hσ₀]
  · simp [hi]

/-- When $k \ne \sigma_0 / k$, `symmBranchProfile N σ₀ I k` is non-symmetric if and only if
$1 \le |I| \le N - 1$. -/
theorem isNonSymmProfile_symmBranchProfile_iff (N : ℕ) (σ₀ : ℝ) (I : Finset (Fin N)) {k : ℝ}
    (hk : k ≠ σ₀ / k) :
    IsNonSymmProfile (symmBranchProfile N σ₀ I k) ↔ 1 ≤ I.card ∧ I.card ≤ N - 1 := by
  rw [isNonSymmProfile_iff]
  have hle : I.card ≤ N := by simpa using Finset.card_le_univ I
  have hcompl : (Finset.univ \ I).card = N - I.card := card_univ_sdiff I
  refine ⟨fun ⟨i, j, hij⟩ ↦ ?_, fun ⟨h1, hN1⟩ ↦ ?_⟩
  · have hmem : (i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I) := by
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
        simp [symmBranchProfile_apply, hi, hj] at hij ⊢
    rcases hmem with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have h1 : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      have h2 : 0 < (Finset.univ \ I).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    · have h1 : 0 < I.card := Finset.card_pos.mpr ⟨j, hj⟩
      have h2 : 0 < (Finset.univ \ I).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hcompl]; omega : 0 < (Finset.univ \ I).card)
    exact ⟨i, j, by simp [symmBranchProfile_apply, hi, (Finset.mem_sdiff.mp hj).2, hk]⟩

end Profiles

/-! ### Characteristic function `symmPhi` and algebraic identities -/

section SymmPhi

/-- Characteristic scalar function $\Phi_p(k)$ whose nonzero roots determine $p$-bipartition
non-symmetric feedback Nash equilibria. -/
def symmPhi (N p : ℕ) (a γ σ₀ k : ℝ) : ℝ :=
  (-2 * (N : ℝ) * γ * σ₀ - 2 * a * γ * k + γ * (σ₀ + k ^ 2) +
      (p : ℝ) * (2 * γ * σ₀ - 2 * γ * k ^ 2) -
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) /
    (2 * γ * k)

/-- Definitional identity for `symmPhi`. -/
theorem symmPhi_def (N p : ℕ) (a γ σ₀ k : ℝ) :
    symmPhi N p a γ σ₀ k =
      (-2 * (N : ℝ) * γ * σ₀ - 2 * a * γ * k + γ * (σ₀ + k ^ 2) +
          (p : ℝ) * (2 * γ * σ₀ - 2 * γ * k ^ 2) -
          √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) /
        (2 * γ * k) := rfl

/-- At $k = 0$, `symmPhi` evaluates to `0` by totalized division. -/
@[simp]
lemma symmPhi_zero (N p : ℕ) (a γ σ₀ : ℝ) : symmPhi N p a γ σ₀ 0 = 0 := by simp [symmPhi_def]

/-- Odd sign symmetry of `symmPhi` under simultaneous negation of $a$ and $k$. -/
theorem symmPhi_neg_a (N p : ℕ) (a γ σ₀ k : ℝ) :
    symmPhi N p (-a) γ σ₀ (-k) = -symmPhi N p a γ σ₀ k := by
  rw [symmPhi_def, symmPhi_def]
  have hrad : γ ^ 2 * ((-k) ^ 2 + σ₀) ^ 2 + 4 * γ * (-k) ^ 2 =
      γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2 := by ring
  have hnum : -2 * (N : ℝ) * γ * σ₀ - 2 * (-a) * γ * (-k) + γ * (σ₀ + (-k) ^ 2) +
      (p : ℝ) * (2 * γ * σ₀ - 2 * γ * (-k) ^ 2) -
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) =
      -2 * (N : ℝ) * γ * σ₀ - 2 * a * γ * k + γ * (σ₀ + k ^ 2) +
      (p : ℝ) * (2 * γ * σ₀ - 2 * γ * k ^ 2) -
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) := by ring
  have hden : 2 * γ * (-k) = -(2 * γ * k) := by ring
  rw [hrad, hnum, hden, div_neg]

/-- Relation between player `i`'s lower best-response branch and `symmPhi` in a symmetric game
with state weight $\sigma_0$ for $k \ne 0$. -/
theorem branchHMinus_add_sub_eq_symmPhi {N : ℕ} (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (p : ℕ) (i : Fin N) {k : ℝ} (hk : k ≠ 0) :
    G.branchHMinus i k + k - ((p : ℝ) * k + ((N : ℝ) - p) * (σ₀ / k)) =
      symmPhi N p G.a G.γ σ₀ k := by
  rw [G.branchHMinus_def i k, symmPhi_def, hσ i, add_comm σ₀ (k ^ 2)]
  have hγ : G.γ ≠ 0 := G.γ_ne_zero
  field_simp [hk, hγ]
  ring

/-- Index shift identity $\Phi_{p+1}(k) - \Phi_p(k) = \sigma_0 / k - k$ for $\gamma \ne 0$ and
$k \ne 0$. -/
theorem symmPhi_succ_sub (N p : ℕ) (a γ σ₀ k : ℝ) (hγ : γ ≠ 0) (hk : k ≠ 0) :
    symmPhi N (p + 1) a γ σ₀ k - symmPhi N p a γ σ₀ k = σ₀ / k - k := by
  rw [symmPhi_def, symmPhi_def, Nat.cast_add, Nat.cast_one]
  field_simp [hγ, hk]
  ring

/-- Hyperbolic inversion symmetry $\Phi_p(\sigma_0 / k) = \Phi_{N - p}(k)$ for $p \le N$,
$\gamma > 0$, $\sigma_0 > 0$, and $k \ne 0$. -/
theorem symmPhi_div_eq {N p : ℕ} (hp : p ≤ N) (a : ℝ) {γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hk : k ≠ 0) :
    symmPhi N p a γ σ₀ (σ₀ / k) = symmPhi N (N - p) a γ σ₀ k := by
  rw [symmPhi_def, symmPhi_def, Nat.cast_sub hp]
  set R : ℝ := γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2
  have hsk_pos : 0 < σ₀ / k ^ 2 := div_pos hσ₀ (sq_pos_of_ne_zero hk)
  have hrad_eq : γ ^ 2 * ((σ₀ / k) ^ 2 + σ₀) ^ 2 + 4 * γ * (σ₀ / k) ^ 2 = (σ₀ / k ^ 2) ^ 2 * R := by
    dsimp only [R]; field_simp [hk]; ring
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsk_pos.le]
  field_simp [hγ.ne', hσ₀.ne', hk]
  ring

/-- Closed-form evaluation of `symmPhi` at $k = -\sqrt{\sigma_0}$ when $a > 0$, $\gamma > 0$, and
$\sigma_0 > 0$. -/
theorem symmPhi_at_neg_sqrt_pos_a (N p : ℕ) {a γ σ₀ : ℝ}
    (_ha : 0 < a) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhi N p a γ σ₀ (-√σ₀) = -a + √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / γ) := by
  rw [symmPhi_def]
  have hs : √σ₀ ^ 2 = σ₀ := Real.sq_sqrt hσ₀.le
  have hsq : (-√σ₀) ^ 2 = σ₀ := by rw [neg_sq, hs]
  have hsqrt_σ : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
  have hrad_eq : γ ^ 2 * ((-√σ₀) ^ 2 + σ₀) ^ 2 + 4 * γ * (-√σ₀) ^ 2 =
      (2 * γ * √σ₀) ^ 2 * (σ₀ + 1 / γ) := by rw [hsq]; field_simp [hγ.ne']; rw [hs]; ring
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hsq]
  have hden : 2 * γ * -√σ₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne') (neg_ne_zero.mpr hsqrt_σ.ne')
  rw [div_eq_iff hden]
  have hsub : 2 * γ * √σ₀ * √σ₀ = 2 * γ * σ₀ := by
    calc 2 * γ * √σ₀ * √σ₀ = 2 * γ * √σ₀ ^ 2 := by ring
      _ = 2 * γ * σ₀ := by rw [hs]
  linear_combination ((N : ℝ) - 1) * hsub

/-- Closed-form evaluation of $\Phi_p(-\mathrm{sign}(a)\sqrt{\sigma_0})\,\mathrm{sign}(-a)$ for
$a \ne 0$, $\gamma > 0$, and $\sigma_0 > 0$. -/
theorem symmPhi_at_neg_sign_sqrt (N p : ℕ) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhi N p a γ σ₀ (-Real.sign a * √σ₀) * Real.sign (-a) =
      |a| - √σ₀ * ((N : ℝ) - 1) - √(σ₀ + 1 / γ) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [Real.sign_of_neg ha_neg, Real.sign_of_pos (neg_pos.mpr ha_neg), neg_neg, one_mul, mul_one,
      abs_of_neg ha_neg]
    have hpos := symmPhi_at_neg_sqrt_pos_a N p (neg_pos.mpr ha_neg) hγ hσ₀
    have hneg : symmPhi N p a γ σ₀ (√σ₀) = -symmPhi N p (-a) γ σ₀ (-√σ₀) := by
      have h := symmPhi_neg_a N p (-a) γ σ₀ (-√σ₀)
      rwa [neg_neg, neg_neg] at h
    linarith
  · rw [Real.sign_of_pos ha_pos, Real.sign_of_neg (neg_neg_of_pos ha_pos), neg_mul, one_mul,
      abs_of_pos ha_pos]
    linarith [symmPhi_at_neg_sqrt_pos_a N p ha_pos hγ hσ₀]

/-- For $N \ge 2$ and $1 \le p \le N - 1$, `symmPhi N p a γ σ₀ k` cannot vanish when $k \ne 0$
and $k a \ge 0$. -/
theorem symmPhi_ne_zero_of_mul_nonneg {N p : ℕ} (_hN : 2 ≤ N) (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ k : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hk : k ≠ 0) (hka : 0 ≤ k * a) :
    symmPhi N p a γ σ₀ k ≠ 0 := by
  intro hzero
  rw [symmPhi_def, div_eq_zero_iff] at hzero
  rcases hzero with hnum | hden
  · have hka_pos : 0 < k * a := lt_of_le_of_ne hka (Ne.symm (mul_ne_zero hk ha))
    have hp1' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
    have hpN' : (p : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
      linarith
    have h1 : (2 * (p : ℝ) + 1 - 2 * (N : ℝ)) * σ₀ < 0 := mul_neg_of_neg_of_pos (by linarith) hσ₀
    have h2 : (1 - 2 * (p : ℝ)) * k ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hk)
    have h3 : -2 * a * k < 0 := by linarith
    have hlin : γ * ((2 * (p : ℝ) + 1 - 2 * (N : ℝ)) * σ₀ +
        (1 - 2 * (p : ℝ)) * k ^ 2 - 2 * a * k) < 0 := mul_neg_of_pos_of_neg hγ (by linarith)
    linarith [Real.sqrt_nonneg (γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)]
  · exact absurd hden (mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne') hk)

/-- Strict-product variant of `symmPhi_ne_zero_of_mul_nonneg`: for $N \ge 2$ and
$1 \le p \le N - 1$, if $k a > 0$, then `symmPhi N p a γ σ₀ k ≠ 0`. -/
theorem symmPhi_ne_zero_of_mul_pos {N p : ℕ} (hN : 2 ≤ N) (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ k : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (hka : 0 < k * a) :
    symmPhi N p a γ σ₀ k ≠ 0 :=
  symmPhi_ne_zero_of_mul_nonneg hN hp1 hpN (right_ne_zero_of_mul hka.ne') hγ hσ₀
    (left_ne_zero_of_mul hka.ne') hka.le

end SymmPhi

/-! ### Bijection between non-symmetric FNE and outer roots -/

section Bijection

private lemma σ₀_pos_of_symm {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) : 0 < σ₀ :=
  hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩

private lemma sqrt_add_inv_sub_sqrt_lt_inv_sqrt' {γ σ₀ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    √(σ₀ + 1 / γ) - √σ₀ < 1 / √γ := by
  have hsqrt_γ : 0 < √γ := Real.sqrt_pos.mpr hγ
  have h1 : 1 / √γ < √(σ₀ + 1 / γ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [one_div_pow, Real.sq_sqrt hγ.le]
    exact lt_add_of_pos_left (1 / γ) hσ₀
  have hlt : 1 / √γ < √(σ₀ + 1 / γ) + √σ₀ := by linarith [Real.sqrt_pos.mpr hσ₀]
  have hsum_pos : 0 < √(σ₀ + 1 / γ) + √σ₀ := by positivity
  have hmul_id : (√(σ₀ + 1 / γ) - √σ₀) * (√(σ₀ + 1 / γ) + √σ₀) = 1 / γ := by
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ σ₀ + 1 / γ) - Real.sq_sqrt hσ₀.le
  have hdiv := div_lt_div_of_pos_left (one_div_pos.mpr hγ) (one_div_pos.mpr hsqrt_γ) hlt
  have hL : √(σ₀ + 1 / γ) - √σ₀ = (1 / γ) / (√(σ₀ + 1 / γ) + √σ₀) := by
    rw [eq_div_iff hsum_pos.ne', hmul_id]
  have hR : (1 / γ) / (1 / √γ) = 1 / √γ := by
    rw [div_eq_div_iff (one_div_ne_zero hsqrt_γ.ne') hsqrt_γ.ne', one_mul]
    calc 1 / γ * √γ = 1 / (√γ * √γ) * √γ := by rw [Real.mul_self_sqrt hγ.le]
      _ = 1 / √γ := by field_simp
  rwa [← hL, hR] at hdiv

private lemma otherPolicySum_symmBranchProfile_eq {N : ℕ} (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (hσ₀ : 0 < σ₀) (I : Finset (Fin N)) {k : ℝ} (hk : k ≠ 0)
    (hphi : symmPhi N I.card G.a G.γ σ₀ k = 0) (i : Fin N) :
    otherPolicySum (symmBranchProfile N σ₀ I k) i =
      G.branchHMinus i (symmBranchProfile N σ₀ I k i) := by
  have hmem_case : ∀ (J : Finset (Fin N)) (x : ℝ), x ≠ 0 →
      symmPhi N J.card G.a G.γ σ₀ x = 0 → ∀ j ∈ J,
      otherPolicySum (symmBranchProfile N σ₀ J x) j = G.branchHMinus j x := by
    intro J x hx hphiJ j hj
    have hsum := policySum_eq_add_otherPolicySum (symmBranchProfile N σ₀ J x) j
    rw [symmBranchProfile_apply] at hsum
    simp only [hj, ↓reduceIte] at hsum
    rw [policySum_symmBranchProfile] at hsum
    have hbr := branchHMinus_add_sub_eq_symmPhi G hσ J.card j hx
    rw [hphiJ] at hbr
    linarith
  by_cases hi : i ∈ I
  · rw [symmBranchProfile_apply]; simp only [hi, ↓reduceIte]; exact hmem_case I k hk hphi i hi
  · rw [← symmBranchProfile_compl N hσ₀.ne' I k]
    have hi' : i ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hphi' : symmPhi N (Finset.univ \ I).card G.a G.γ σ₀ (σ₀ / k) = 0 := by
      rw [card_univ_sdiff I, symmPhi_div_eq (Nat.sub_le N I.card) G.a G.γ_pos hσ₀ hk,
        Nat.sub_sub_self (by simpa using Finset.card_le_univ I), hphi]
    rw [symmBranchProfile_apply]; simp only [hi', ↓reduceIte]
    exact hmem_case (Finset.univ \ I) (σ₀ / k) (div_ne_zero hσ₀.ne' hk) hphi' i hi'

/-- An outer value $\sqrt{\sigma_0} < |k|$ is nonzero and distinct from $\sigma_0 / k$. -/
theorem ne_div_of_sqrt_lt_abs {σ₀ k : ℝ} (hσ₀ : 0 < σ₀) (hk : √σ₀ < |k|) :
    k ≠ 0 ∧ k ≠ σ₀ / k := by
  have hk_ne : k ≠ 0 := abs_pos.mp ((Real.sqrt_nonneg σ₀).trans_lt hk)
  refine ⟨hk_ne, fun heq ↦ ?_⟩
  have hlt : σ₀ / |k| < √σ₀ := by
    rw [div_lt_iff₀ (abs_pos.mpr hk_ne)]
    calc σ₀ = √σ₀ * √σ₀ := (Real.mul_self_sqrt hσ₀.le).symm
      _ < √σ₀ * |k| := mul_lt_mul_of_pos_left hk (Real.sqrt_pos.mpr hσ₀)
  have habs_eq : |k| = σ₀ / |k| := by
    have h1 : |k| = |σ₀ / k| := congrArg abs heq
    rwa [abs_div, abs_of_pos hσ₀] at h1
  linarith

/-- Membership in `I` is characterized by having outer magnitude $\sqrt{\sigma_0} < |k_i|$ in
`symmBranchProfile N σ₀ I k`. -/
theorem mem_symmBranchProfile_iff_sqrt_lt_abs {N : ℕ} {σ₀ k : ℝ} (hσ₀ : 0 < σ₀)
    (hk : √σ₀ < |k|) (I : Finset (Fin N)) (i : Fin N) :
    i ∈ I ↔ √σ₀ < |symmBranchProfile N σ₀ I k i| := by
  rw [symmBranchProfile_apply]
  split_ifs with hi
  · exact iff_of_true hi hk
  · refine iff_of_false hi (not_lt.mpr ?_)
    rw [abs_div, abs_of_pos hσ₀, div_le_iff₀ ((Real.sqrt_nonneg σ₀).trans_lt hk)]
    calc σ₀ = √σ₀ * √σ₀ := (Real.mul_self_sqrt hσ₀.le).symm
      _ ≤ √σ₀ * |k| := mul_le_mul_of_nonneg_left hk.le (Real.sqrt_nonneg σ₀)

/-- Forward construction: any outer root $\sqrt{\sigma_0} < |k|$ of `symmPhi N p G.a G.γ σ₀ k = 0`
with $1 \le p \le N - 1$ and any $p$-element subset `I : Finset (Fin N)` yields a non-symmetric
feedback Nash equilibrium `symmBranchProfile N σ₀ I k`. -/
theorem isFNE_symmBranchProfile_of_symmPhi_eq_zero {N p : ℕ} (hN : 2 ≤ N)
    (G : DiscountedLQGame N) {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀)
    (hp1 : 1 ≤ p) (hpN : p ≤ N - 1) (I : Finset (Fin N)) (hI : I.card = p)
    {k : ℝ} (hk_outer : √σ₀ < |k|) (hphi : symmPhi N p G.a G.γ σ₀ k = 0) :
    G.IsFNE (symmBranchProfile N σ₀ I k) ∧ IsNonSymmProfile (symmBranchProfile N σ₀ I k) := by
  have hσ₀ : 0 < σ₀ := σ₀_pos_of_symm hN G hσ
  obtain ⟨hk_ne, hk_div⟩ := ne_div_of_sqrt_lt_abs hσ₀ hk_outer
  have hnon : IsNonSymmProfile (symmBranchProfile N σ₀ I k) :=
    (isNonSymmProfile_symmBranchProfile_iff N σ₀ I hk_div).mpr ⟨hI ▸ hp1, hI ▸ hpN⟩
  have hother : ∀ i, otherPolicySum (symmBranchProfile N σ₀ I k) i =
      G.branchHMinus i (symmBranchProfile N σ₀ I k i) :=
    otherPolicySum_symmBranchProfile_eq G hσ hσ₀ I hk_ne (hI ▸ hphi)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hI ▸ (by omega : 0 < p))
  have hcl_eq : G.closedLoopGain (symmBranchProfile N σ₀ I k) =
      G.a + k + G.branchHMinus i₀ k := by
    rw [G.closedLoopGain_eq_add_otherPolicySum _ i₀, hother i₀, symmBranchProfile_apply]
    simp only [hi₀, ↓reduceIte]
  have habs_le : |G.closedLoopGain (symmBranchProfile N σ₀ I k)| ≤ √(σ₀ + 1 / G.γ) - √σ₀ := by
    rw [hcl_eq, ← hσ i₀]
    exact G.abs_add_branchHMinus_le i₀ k hk_ne
  have habs_conv : |G.closedLoopGain (symmBranchProfile N σ₀ I k)| < 1 / √G.γ :=
    habs_le.trans_lt (sqrt_add_inv_sub_sqrt_lt_inv_sqrt' G.γ_pos hσ₀)
  refine ⟨(G.isFNE_iff_forall_bestResponseFOC_of_abs_lt _ habs_conv).mpr fun i ↦ ?_, hnon⟩
  have hki_ne : symmBranchProfile N σ₀ I k i ≠ 0 := by
    rw [symmBranchProfile_apply]
    split_ifs
    · exact hk_ne
    · exact div_ne_zero hσ₀.ne' hk_ne
  rw [G.bestResponseFOC_eq_factorization i _ hki_ne, hother i, sub_self, mul_zero, zero_mul]

/-- Under the stabilizing-weight condition $(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$, every outer
root of `symmPhi` yields a non-symmetric stable FNE. -/
theorem isStableFNE_symmBranchProfile_of_symmPhi_eq_zero {N p : ℕ} (hN : 2 ≤ N)
    (G : DiscountedLQGame N) {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    (hp1 : 1 ≤ p) (hpN : p ≤ N - 1) (I : Finset (Fin N)) (hI : I.card = p)
    {k : ℝ} (hk_outer : √σ₀ < |k|) (hphi : symmPhi N p G.a G.γ σ₀ k = 0) :
    G.IsStableFNE (symmBranchProfile N σ₀ I k) ∧
      IsNonSymmProfile (symmBranchProfile N σ₀ I k) := by
  obtain ⟨hfne, hnon⟩ :=
    isFNE_symmBranchProfile_of_symmPhi_eq_zero hN G hσ hp1 hpN I hI hk_outer hphi
  have hstab_w : G.HasStabilizingWeights :=
    (G.hasStabilizingWeights_iff).mpr ⟨⟨0, by omega⟩, by rwa [hσ ⟨0, by omega⟩]⟩
  exact ⟨G.isStableFNE_of_isFNE_of_hasStabilizingWeights (by omega) hstab_w _ hfne, hnon⟩

private lemma exists_outer_pair_of_mul_eq {σ₀ u v : ℝ} (hσ₀ : 0 < σ₀)
    (huv : u * v = σ₀) (hne : u ≠ v) :
    ∃ k : ℝ, √σ₀ < |k| ∧ (u = k ∨ u = σ₀ / k) ∧ (v = k ∨ v = σ₀ / k) := by
  have habs_ne : |u| ≠ |v| := by
    intro habs
    rcases abs_eq_abs.mp habs with heq | heq
    · exact hne heq
    · have hsq_neg : u * v = -(v ^ 2) := by rw [heq]; ring
      linarith [sq_nonneg v]
  have habs_prod : |u| * |v| = √σ₀ * √σ₀ := by
    rw [← abs_mul, huv, abs_of_pos hσ₀, Real.mul_self_sqrt hσ₀.le]
  by_cases hu : √σ₀ < |u|
  · have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at huv; linarith
    exact ⟨u, hu, Or.inl rfl, Or.inr (eq_div_of_mul_eq hu_ne (mul_comm u v ▸ huv))⟩
  · have hu_lt : |u| < √σ₀ := lt_of_le_of_ne (not_lt.mp hu) fun heq ↦ habs_ne <| by
      have hv_eq : |v| = √σ₀ := mul_left_cancel₀ (Real.sqrt_pos.mpr hσ₀).ne' <| by
        calc √σ₀ * |v| = |u| * |v| := by rw [heq]
          _ = √σ₀ * √σ₀ := habs_prod
      rw [heq, hv_eq]
    have hv_gt : √σ₀ < |v| := by
      by_contra! hv_le
      have hlt : |u| * |v| < √σ₀ * √σ₀ := by
        calc |u| * |v| ≤ |u| * √σ₀ := mul_le_mul_of_nonneg_left hv_le (abs_nonneg u)
          _ < √σ₀ * √σ₀ := mul_lt_mul_of_pos_right hu_lt (Real.sqrt_pos.mpr hσ₀)
      linarith
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at huv; linarith
    exact ⟨v, hv_gt, Or.inr (eq_div_of_mul_eq hv_ne huv), Or.inl rfl⟩

/-- Backward classification and uniqueness: every non-symmetric FNE `kStar` in a symmetric game
with $N \ge 2$ and $a \ne 0$ arises from a unique triple `(p, I, k)` with $1 \le p \le N - 1$,
$|I| = p$, $\Phi_p(k) = 0$, and $\sqrt{\sigma_0} < |k|$. -/
theorem existsUnique_symmBranchProfile_of_isFNE {N : ℕ} (hN : 2 ≤ N)
    (G : DiscountedLQGame N) {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) (hnon : IsNonSymmProfile kStar) :
    ∃! x : Σ p : ℕ, {I : Finset (Fin N) // I.card = p} × ℝ,
      1 ≤ x.1 ∧ x.1 ≤ N - 1 ∧ symmPhi N x.1 G.a G.γ σ₀ x.2.2 = 0 ∧
        √σ₀ < |x.2.2| ∧ kStar = symmBranchProfile N σ₀ x.2.1.1 x.2.2 := by
  have hN_pos : 0 < N := by omega
  have hσ₀ : 0 < σ₀ := σ₀_pos_of_symm hN G hσ
  let i₀ : Fin N := ⟨0, hN_pos⟩
  set S : ℝ := policySum kStar
  have hSa : S + G.a ≠ 0 := by
    have hcl := G.closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero hN_pos ha kStar hfne
    rwa [closedLoopGain_def, add_comm] at hcl
  have hk_ne := G.ne_zero_of_isFNE_of_a_ne_zero hN_pos ha kStar hfne
  have hΔ : 0 ≤ G.hyperbolicDiscr i₀ S := by
    refine G.hyperbolicDiscr_nonneg_of_abs_le i₀ S ?_
    have hother := G.otherPolicySum_eq_branchHMinus_of_isFNE hN_pos ha kStar hfne i₀
    have hsum_eq : S + G.a = G.a + kStar i₀ + G.branchHMinus i₀ (kStar i₀) := by
      dsimp only [S]
      rw [policySum_eq_add_otherPolicySum kStar i₀, hother]
      ring
    rw [hsum_eq, hσ i₀]
    have hle := G.abs_add_branchHMinus_le i₀ (kStar i₀) (hk_ne i₀)
    rwa [hσ i₀] at hle
  obtain ⟨ε, _, hε_eq⟩ := G.exists_canonAggregateMap_eq_of_isFNE hN_pos ha kStar hfne
  set u : ℝ := G.hyperbolicRoot i₀ false S
  set v : ℝ := G.hyperbolicRoot i₀ true S
  have hk_uv : ∀ i : Fin N, kStar i = u ∨ kStar i = v := fun i ↦ by
    have hsame : G.hyperbolicRoot i (ε i) S = G.hyperbolicRoot i₀ (ε i) S := by
      simp only [hyperbolicRoot_def, hyperbolicDiscr_def, hσ i, hσ i₀]
    rw [hε_eq i, hsame]
    cases ε i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have huv_prod : u * v = σ₀ := by
    have hp := G.hyperbolicRoot_mul i₀ S hSa hΔ
    rwa [hσ i₀] at hp
  have huv_ne : u ≠ v := by
    intro heq
    obtain ⟨i, j, hij⟩ := (isNonSymmProfile_iff kStar).mp hnon
    rcases hk_uv i with hi | hi <;> rcases hk_uv j with hj | hj <;> apply hij <;>
      simp [hi, hj, heq]
  obtain ⟨k, hk_outer, hu_pair, hv_pair⟩ := exists_outer_pair_of_mul_eq hσ₀ huv_prod huv_ne
  have hk_pair : ∀ i : Fin N, kStar i = k ∨ kStar i = σ₀ / k := fun i ↦ by
    rcases hk_uv i with hi | hi
    · rcases hu_pair with hu_eq | hu_eq
      · exact Or.inl (hi.trans hu_eq)
      · exact Or.inr (hi.trans hu_eq)
    · rcases hv_pair with hv_eq | hv_eq
      · exact Or.inl (hi.trans hv_eq)
      · exact Or.inr (hi.trans hv_eq)
  let I : Finset (Fin N) := Finset.univ.filter (fun i ↦ kStar i = k)
  have hprof : kStar = symmBranchProfile N σ₀ I k := by
    ext i
    rw [symmBranchProfile_apply]
    split_ifs with hi
    · exact (Finset.mem_filter.mp hi).2
    · exact (hk_pair i).resolve_left fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
  obtain ⟨hk_ne0, hk_div⟩ := ne_div_of_sqrt_lt_abs hσ₀ hk_outer
  have hcard_bounds : 1 ≤ I.card ∧ I.card ≤ N - 1 :=
    (isNonSymmProfile_symmBranchProfile_iff N σ₀ I hk_div).mp (hprof ▸ hnon)
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hkStar_i₁ : kStar i₁ = k := (Finset.mem_filter.mp hi₁).2
  have hphi : symmPhi N I.card G.a G.γ σ₀ k = 0 := by
    rw [← branchHMinus_add_sub_eq_symmPhi G hσ I.card i₁ hk_ne0]
    have hother := G.otherPolicySum_eq_branchHMinus_of_isFNE hN_pos ha kStar hfne i₁
    have hsum1 := policySum_eq_add_otherPolicySum kStar i₁
    have hsum2 : policySum kStar =
        (I.card : ℝ) * k + ((N : ℝ) - (I.card : ℝ)) * (σ₀ / k) := by
      conv_lhs => rw [hprof]
      exact policySum_symmBranchProfile N σ₀ I k
    rw [hkStar_i₁] at hother hsum1
    linarith
  refine ⟨⟨I.card, ⟨I, rfl⟩, k⟩, ⟨hcard_bounds.1, hcard_bounds.2, hphi, hk_outer, hprof⟩, ?_⟩
  rintro ⟨p', ⟨I', hp'⟩, k'⟩ ⟨_, _, _, hk'_outer, hprof'⟩
  have hI_eq : I' = I := by
    ext i
    exact (hprof' ▸ mem_symmBranchProfile_iff_sqrt_lt_abs hσ₀ hk'_outer I' i).trans
      (hprof ▸ mem_symmBranchProfile_iff_sqrt_lt_abs hσ₀ hk_outer I i).symm
  subst hI_eq
  have hp_eq : p' = I.card := hp'.symm
  subst hp_eq
  have hk_eq : k' = k := by
    have h1 : kStar i₁ = k' := by
      rw [hprof', symmBranchProfile_apply]
      simp only [hi₁, ↓reduceIte]
    linarith
  subst hk_eq
  rfl

/-- Stable-FNE version of `existsUnique_symmBranchProfile_of_isFNE`: every non-symmetric stable FNE
arises from a unique outer root triple `(p, I, k)`. -/
theorem existsUnique_symmBranchProfile_of_isStableFNE {N : ℕ} (hN : 2 ≤ N)
    (G : DiscountedLQGame N) {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (kStar : Fin N → ℝ) (hstab : G.IsStableFNE kStar) (hnon : IsNonSymmProfile kStar) :
    ∃! x : Σ p : ℕ, {I : Finset (Fin N) // I.card = p} × ℝ,
      1 ≤ x.1 ∧ x.1 ≤ N - 1 ∧ symmPhi N x.1 G.a G.γ σ₀ x.2.2 = 0 ∧
        √σ₀ < |x.2.2| ∧ kStar = symmBranchProfile N σ₀ x.2.1.1 x.2.2 :=
  existsUnique_symmBranchProfile_of_isFNE hN G hσ ha kStar hstab.1 hnon

/-- Parameter space of outer hyperbolic bipartition triples `(p, I, k)` with $1 \le p \le N - 1$,
$|I| = p$, $\Phi_p(k) = 0$, and $\sqrt{\sigma_0} < |k|$. -/
abbrev OuterSymmBranchTriple (N : ℕ) (a γ σ₀ : ℝ) : Type :=
  {x : Σ p : ℕ, {I : Finset (Fin N) // I.card = p} × ℝ //
    1 ≤ x.1 ∧ x.1 ≤ N - 1 ∧ symmPhi N x.1 a γ σ₀ x.2.2 = 0 ∧ √σ₀ < |x.2.2|}

/-- Explicit bijection between non-symmetric FNE of a symmetric $N$-player game ($N \ge 2$,
$a \ne 0$) and `OuterSymmBranchTriple N G.a G.γ σ₀`. -/
def nonSymmFNEEquivOuterTriple {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} ≃
      OuterSymmBranchTriple N G.a G.γ σ₀ where
  toFun k :=
    let hex := existsUnique_symmBranchProfile_of_isFNE hN G hσ ha k.1 k.2.1 k.2.2
    let x := hex.exists.choose
    let hx := hex.exists.choose_spec
    ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  invFun x :=
    ⟨symmBranchProfile N σ₀ x.1.2.1.1 x.1.2.2,
      isFNE_symmBranchProfile_of_symmPhi_eq_zero hN G hσ x.2.1 x.2.2.1 x.1.2.1.1
        x.1.2.1.2 x.2.2.2.2 x.2.2.2.1⟩
  left_inv k := by
    ext1
    exact (existsUnique_symmBranchProfile_of_isFNE hN G hσ ha k.1 k.2.1
      k.2.2).exists.choose_spec.2.2.2.2.symm
  right_inv x := by
    ext1
    have hprof := isFNE_symmBranchProfile_of_symmPhi_eq_zero hN G hσ x.2.1 x.2.2.1
      x.1.2.1.1 x.1.2.1.2 x.2.2.2.2 x.2.2.2.1
    have hex := existsUnique_symmBranchProfile_of_isFNE hN G hσ ha
      (symmBranchProfile N σ₀ x.1.2.1.1 x.1.2.2) hprof.1 hprof.2
    exact hex.unique hex.exists.choose_spec
      ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, rfl⟩

/-- Explicit bijection between non-symmetric stable FNE of a symmetric $N$-player game ($N \ge 2$,
$a \ne 0$, $(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$) and `OuterSymmBranchTriple N G.a G.γ σ₀`. -/
def nonSymmStableFNEEquivOuterTriple {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀) :
    {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} ≃
      OuterSymmBranchTriple N G.a G.γ σ₀ where
  toFun k :=
    let hex := existsUnique_symmBranchProfile_of_isStableFNE hN G hσ ha k.1 k.2.1 k.2.2
    let x := hex.exists.choose
    let hx := hex.exists.choose_spec
    ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  invFun x :=
    ⟨symmBranchProfile N σ₀ x.1.2.1.1 x.1.2.2,
      isStableFNE_symmBranchProfile_of_symmPhi_eq_zero hN G hσ hstab x.2.1 x.2.2.1 x.1.2.1.1
        x.1.2.1.2 x.2.2.2.2 x.2.2.2.1⟩
  left_inv k := by
    ext1
    exact (existsUnique_symmBranchProfile_of_isStableFNE hN G hσ ha k.1 k.2.1
      k.2.2).exists.choose_spec.2.2.2.2.symm
  right_inv x := by
    ext1
    have hprof := isStableFNE_symmBranchProfile_of_symmPhi_eq_zero hN G hσ hstab x.2.1 x.2.2.1
      x.1.2.1.1 x.1.2.1.2 x.2.2.2.2 x.2.2.2.1
    have hex := existsUnique_symmBranchProfile_of_isStableFNE hN G hσ ha
      (symmBranchProfile N σ₀ x.1.2.1.1 x.1.2.2) hprof.1 hprof.2
    exact hex.unique hex.exists.choose_spec
      ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, rfl⟩

end Bijection

end Papers.arxiv_2606_13087
