module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Simone Warzel, "Lower
   bound on the mixing time of $p$-spin glasses", arXiv:2605.14681,
   https://arxiv.org/abs/2605.14681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14681.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Probability.ConfigurationModel.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic Bottleneck Bound for Mixing of $p$-Spin Glasses

Deterministic Jerrum–Sinclair–Diaconis–Stroock bottleneck lower bound on mixing time, binomial
entropy estimates for Hamming spheres, single-spin-flip Gibbs cut-ratio bounds via the Gaussian
energy decomposition, the deterministic good-event mixing-time bound, the uniform hypercube
Glauber spectral-gap lower bound, and a counterexample showing the necessity of the integrality
hypothesis $r N \in \mathbb{N}$ in the deterministic good-event estimate (`arXiv:2605.14681`,
Kouraich–Warzel), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14681.bottleneck_mixingTime_pos`,
  `Papers.arxiv_2605_14681.inv_four_mul_mixingTime_le_cutRatio`:
  Jerrum–Sinclair–Diaconis–Stroock bottleneck lower bound for finite primitive stochastic chains.
- `Papers.arxiv_2605_14681.choose_le_exp_mul_binEntropy`,
  `Papers.arxiv_2605_14681.card_hammingSphere_le_exp_mul_binEntropy`:
  binary-entropy binomial bound and Hamming-sphere cardinality bound.
- `Papers.arxiv_2605_14681.sum_hammingBall_gibbsDist_mul_le`,
  `Papers.arxiv_2605_14681.cutRatio_hammingBall_le_card_hammingSphere_mul_exp`,
  `Papers.arxiv_2605_14681.cutRatio_hammingBall_le_exp_gaussianDecomp`:
  single-spin-flip cut-flow bounds for Hamming balls via `gaussianDecomp`.
- `Papers.arxiv_2605_14681.exists_mem_largeFluctuationSet_gibbsDist_hammingBall_le_half`,
  `Papers.arxiv_2605_14681.four_mul_mixingTime_ge_of_inGoodEvent`:
  deterministic bottleneck bound on the good event `inGoodEvent`.
- `Papers.arxiv_2605_14681.one_div_le_one_sub_secondEigenvalue_uniformGlauber`:
  uniform hypercube Glauber spectral-gap lower bound $1 / N \le 1 - \lambda_2$.
- `Papers.arxiv_2605_14681.not_four_mul_mixingTime_ge_without_nat_mul`:
  counterexample to the deterministic good-event mixing-time bound when $r N \notin \mathbb{N}$.

## Source correspondence

In `main.tex` (`arXiv:2605.14681`, Section 2.1, lines 290–346):
- Eq. `(2.1)` (`\label{eq:JSDS}`, `main.tex:293-295`):
  `bottleneck_mixingTime_pos`, `inv_four_mul_mixingTime_le_cutRatio`.
- Eq. `(2.4)` (`\label{eq:binom}`, `main.tex:308-310`):
  `choose_le_exp_mul_binEntropy`, `card_hammingSphere_le_exp_mul_binEntropy`.
- Eq. `(2.2)`–`(2.3)` (`\label{eq:JSDS2}`, `main.tex:302-306`):
  `sum_hammingBall_gibbsDist_mul_le`, `cutRatio_hammingBall_le_card_hammingSphere_mul_exp`,
  `cutRatio_hammingBall_le_exp_gaussianDecomp`.
- Lemma `2.1` (`\label{lem:bottlesum}`, `main.tex:332-346`):
  `exists_mem_largeFluctuationSet_gibbsDist_hammingBall_le_half`,
  `four_mul_mixingTime_ge_of_inGoodEvent`.

## Formalization Notes

- **Missing integrality condition $r N \in \mathbb{N}$ in `main.tex` (`\label{def:G}`, lines
  298–337)**:
  In `main.tex` Eq. , Eq. , Definition `\label{def:G}`,
  and Lemma `\label{lem:bottlesum}`, the sphere
  $S_r(\sigma_0) = \{\tau \mid d(\tau, \sigma_0) = r N\}$ and binomial identity
  $|S_r(\sigma_0)| = \binom{N}{rN}$ require $r N \in \mathbb{N}$, whereas Definition `\label{def:G}`
  (`main.tex:324`) allows arbitrary $r \in [N^{-1}, 2^{-1})$. When $r N \notin \mathbb{N}$ (for
  instance $N = 4$, $p = 2$, $r = 3 / 8$, $\varepsilon = \delta = 1 / 10$, $\beta = 10$, and
  constant Hamiltonian $H(\sigma) = -4 \beta_c$), $S_r(\sigma_0)$ is empty, so condition (2) of
  `\label{def:G}` holds vacuously, while $|\mathcal{L}_\varepsilon| = 16 > 15 = |B_{2r}|$ and
  $4 t_{\mathrm{mix}} < \exp(N[\beta \beta_c (1 - \varepsilon)(1 - \delta)(1 - c_p(r)) -
  \gamma(r)])$ (`not_four_mul_mixingTime_ge_without_nat_mul`). Adding the hypothesis
  $r N \in \mathbb{N}$ (`∃ k : ℕ, (k : ℝ) = r * (N : ℝ)`) restores the bound
  (`four_mul_mixingTime_ge_of_inGoodEvent`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14681

open Finset ProbabilityTheory Matrix
open scoped BigOperators

/-! ### 1. Jerrum–Sinclair–Diaconis–Stroock bottleneck bound -/

section BottleneckBound

/-- Jerrum–Sinclair–Diaconis–Stroock bottleneck lower bound: for any finite irreducible aperiodic
stochastic chain with stationary distribution $\pi$ and any subset $A$ satisfying
$0 < \pi(A) \le 1/2$, the $1/4$-mixing time is strictly positive and
$1 \le 4\, t_{\mathrm{mix}} \cdot \frac{\sum_{x \in A, y \notin A} \pi(x) P(x, y)}{\pi(A)}$. -/
theorem bottleneck_mixingTime_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) {A : Finset S}
    (hA_pos : 0 < ∑ x ∈ A, π x) (hA_le : ∑ x ∈ A, π x ≤ 1 / 2) :
    0 < P.mixingTime π (1 / 4) ∧
      1 ≤ 4 * (P.mixingTime π (1 / 4) : ℝ) *
        ((∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y) / ∑ x ∈ A, π x) := by
  set t : ℕ := P.mixingTime π (1 / 4)
  have hPrim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  have htv_t : P.maxTvDist π t ≤ 1 / 4 :=
    hPrim.maxTvDist_mixingTime_le hP hstat hπ (by norm_num)
  set mA : ℝ := ∑ x ∈ A, π x
  let πA : S → ℝ := fun x ↦ if x ∈ A then π x / mA else 0
  have hπA : IsProbDist πA := by
    rw [isProbDist_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only [πA]
      split_ifs
      · exact div_nonneg (hπ.nonneg x) hA_pos.le
      · exact le_rfl
    · dsimp only [πA]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      exact div_self hA_pos.ne'
  let f : ℕ → S → ℝ := fun k y ↦ (πA ᵥ* P ^ k) y * mA
  have hstep_eq : ∀ k : ℕ, ∀ y : S, f (k + 1) y = ∑ x : S, f k x * P x y := fun k y ↦ by
    dsimp only [f]
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have hf_le : ∀ k : ℕ, ∀ y : S, 0 ≤ f k y ∧ f k y ≤ π y := by
    intro k
    induction k with
    | zero =>
      intro y
      dsimp only [f]
      rw [pow_zero, Matrix.vecMul_one]
      dsimp only [πA]
      split_ifs
      · rw [div_mul_cancel₀ _ hA_pos.ne']
        exact ⟨hπ.nonneg y, le_rfl⟩
      · rw [zero_mul]
        exact ⟨le_rfl, hπ.nonneg y⟩
    | succ k ih =>
      intro y
      rw [hstep_eq k y]
      refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x).1 (hP.nonneg x y), ?_⟩
      calc ∑ x : S, f k x * P x y
          ≤ ∑ x : S, π x * P x y :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (ih x).2 (hP.nonneg x y)
        _ = (π ᵥ* P) y := rfl
        _ = π y := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  have hf_step : ∀ k : ℕ,
      ∑ y ∈ Aᶜ, f (k + 1) y ≤ ∑ y ∈ Aᶜ, f k y + ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by
    intro k
    simp_rw [hstep_eq k]
    rw [Finset.sum_comm, ← Finset.sum_add_sum_compl A, add_comm]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      calc f k x * ∑ y ∈ Aᶜ, P x y
          ≤ f k x * ∑ y : S, P x y :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (hP.nonneg x))
              (hf_le k x).1
        _ = f k x := by rw [hP.row_sum x, mul_one]
    · exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hf_le k x).2 (hP.nonneg x y)
  have hf_bound : ∀ k : ℕ, ∑ y ∈ Aᶜ, f k y ≤ (k : ℝ) * ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by
    intro k
    induction k with
    | zero =>
      have h0 : ∑ y ∈ Aᶜ, f 0 y = 0 := Finset.sum_eq_zero fun y hy ↦ by
        have hyA : y ∉ A := Finset.mem_compl.mp hy
        simp [f, πA, hyA]
      rw [h0, Nat.cast_zero, zero_mul]
    | succ k ih =>
      calc ∑ y ∈ Aᶜ, f (k + 1) y
          ≤ ∑ y ∈ Aᶜ, f k y + ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := hf_step k
        _ ≤ (k : ℝ) * ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y +
            ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := add_le_add ih le_rfl
        _ = ((k + 1 : ℕ) : ℝ) * ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by push_cast; ring
  have hpush : IsProbDist (πA ᵥ* P ^ t) := (hP.pow t).vecMul_isProbDist hπA
  have hsum_eq : ∑ y : S, (πA ᵥ* P ^ t) y = ∑ y : S, π y := by
    rw [hpush.sum_eq_one, hπ.sum_eq_one]
  have habs : |∑ y ∈ Aᶜ, ((πA ᵥ* P ^ t) y - π y)| ≤ 1 / 4 := by
    calc |∑ y ∈ Aᶜ, ((πA ᵥ* P ^ t) y - π y)|
        ≤ tvDistVec (πA ᵥ* P ^ t) π := abs_sum_sub_le_tvDistVec hsum_eq Aᶜ
      _ ≤ P.maxTvDist π t := tvDistVec_vecMul_pow_le_maxTvDist P π t hπA
      _ ≤ 1 / 4 := htv_t
  have hπ_compl : 1 / 2 ≤ ∑ y ∈ Aᶜ, π y := by
    have hsum := Finset.sum_add_sum_compl A π
    rw [hπ.sum_eq_one] at hsum
    linarith
  have hpush_compl : 1 / 4 ≤ ∑ y ∈ Aᶜ, (πA ᵥ* P ^ t) y := by
    rw [Finset.sum_sub_distrib, abs_le] at habs
    linarith [habs.1]
  have hmain : (1 / 4 : ℝ) * mA ≤ (t : ℝ) * ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by
    calc (1 / 4 : ℝ) * mA
        ≤ (∑ y ∈ Aᶜ, (πA ᵥ* P ^ t) y) * mA := mul_le_mul_of_nonneg_right hpush_compl hA_pos.le
      _ = ∑ y ∈ Aᶜ, f t y := by rw [Finset.sum_mul]
      _ ≤ (t : ℝ) * ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := hf_bound t
  have ht_pos : 0 < t := by
    by_contra ht0
    have h0 : t = 0 := Nat.eq_zero_of_not_pos ht0
    rw [h0, Nat.cast_zero, zero_mul] at hmain
    linarith
  refine ⟨ht_pos, ?_⟩
  rw [mul_div_assoc', le_div_iff₀ hA_pos]
  linarith

/-- Reciprocal form of the Jerrum–Sinclair–Diaconis–Stroock bottleneck bound:
$\frac{1}{4\, t_{\mathrm{mix}}} \le \frac{\sum_{x \in A, y \notin A} \pi(x) P(x, y)}{\pi(A)}$. -/
theorem inv_four_mul_mixingTime_le_cutRatio {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) {A : Finset S}
    (hA_pos : 0 < ∑ x ∈ A, π x) (hA_le : ∑ x ∈ A, π x ≤ 1 / 2) :
    (4 * (P.mixingTime π (1 / 4) : ℝ))⁻¹ ≤
      (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y) / ∑ x ∈ A, π x := by
  have ⟨ht_pos, hle⟩ := bottleneck_mixingTime_pos hP hIrr hAp hstat hπ hA_pos hA_le
  have h4t : 0 < 4 * (P.mixingTime π (1 / 4) : ℝ) := by positivity
  exact (inv_le_iff_one_le_mul₀ h4t).mpr (by rw [mul_comm]; exact hle)

end BottleneckBound

/-! ### 2. Binomial binary-entropy and Hamming-sphere cardinality bounds -/

section BinomialEntropy

/-- Binary-entropy upper bound on binomial coefficients:
$\binom{N}{k} \le \exp(N \, H_2(k / N))$ for all $N, k \in \mathbb{N}$. -/
theorem choose_le_exp_mul_binEntropy (N k : ℕ) :
    (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases k with _ | k <;> simp
  rcases lt_or_ge N k with hlt | hkN
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    exact (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases eq_or_lt_of_le hkN with hEq | hk_lt
  · subst hEq
    have hN0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp [div_self hN0]
  have hbd := ProbabilityTheory.ConfigurationModel.choose_le_inv_binaryEntropyFactor_pow hk hk_lt
  set x : ℝ := (k : ℝ) / (N : ℝ)
  have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hN)
  have hx1 : x < 1 := (div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr hk_lt)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hbf_pos : 0 < ProbabilityTheory.ConfigurationModel.binaryEntropyFactor x :=
    ProbabilityTheory.ConfigurationModel.binaryEntropyFactor_pos hx0.le hx1
  have hlog : -Real.log (ProbabilityTheory.ConfigurationModel.binaryEntropyFactor x) =
      Real.binEntropy x := by
    rw [ProbabilityTheory.ConfigurationModel.binaryEntropyFactor_def,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_rpow h1x,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    ring
  have hexp_eq : 1 / (ProbabilityTheory.ConfigurationModel.binaryEntropyFactor x) ^ N =
      Real.exp ((N : ℝ) * Real.binEntropy x) := by
    rw [one_div, ← Real.exp_log hbf_pos, ← Real.exp_nat_mul, ← Real.exp_neg, ← hlog]
    congr 1
    ring
  exact hbd.trans_eq hexp_eq

/-- Hamming-sphere cardinality bound: when $r N = k \in \mathbb{N}$,
$|S_r(\sigma_0)| \le \exp(N \, H_2(r))$. -/
theorem card_hammingSphere_le_exp_mul_binEntropy {N k : ℕ} {r : ℝ}
    (hkr : (k : ℝ) = r * (N : ℝ)) (σ₀ : Fin N → Bool) :
    ((hammingSphere r σ₀).card : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy r) := by
  rw [card_hammingSphere_eq_choose hkr σ₀]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using choose_le_exp_mul_binEntropy 0 k
  · have hr : r = (k : ℝ) / (N : ℝ) :=
      eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hN.ne') hkr.symm
    rw [hr]
    exact choose_le_exp_mul_binEntropy N k

end BinomialEntropy

/-! ### 3. Cut-flow and Gaussian-decomposition estimates for Hamming balls -/

section HammingCutBounds

/-- For a single-spin-flip stochastic chain and integer sphere radius $r N \in \mathbb{N}$, the
boundary cut flow out of $B_r(\sigma_0)$ is bounded by the Gibbs mass of the sphere $S_r(\sigma_0)$.
-/
theorem sum_hammingBall_gibbsDist_mul_le {N : ℕ} {H : (Fin N → Bool) → ℝ} {β r : ℝ}
    (σ₀ : Fin N → Bool) {P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ}
    (hkr : ∃ k : ℕ, (k : ℝ) = r * (N : ℝ))
    (hP : IsStochasticMatrix P) (hwalk : IsSingleSpinFlipWalk P) :
    ∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ ≤
      ∑ σ ∈ hammingSphere r σ₀, gibbsDist H β σ := by
  obtain ⟨k, hk⟩ := hkr
  have houter :
      ∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ =
        ∑ σ ∈ hammingSphere r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ := by
    refine (Finset.sum_subset (hammingSphere_subset_hammingBall r σ₀) ?_).symm
    intro σ hσ hnot
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hσ_le : hammingDist σ σ₀ ≤ k := by
      exact_mod_cast (mem_hammingBall_iff.mp hσ).trans_eq hk.symm
    have hσ_ne : hammingDist σ σ₀ ≠ k := fun heq ↦
      hnot (mem_hammingSphere_iff.mpr (by rw [← hk]; exact_mod_cast heq))
    have hτ_gt : k < hammingDist τ σ₀ := by
      rw [Finset.mem_compl, mem_hammingBall_iff, not_le, ← hk] at hτ
      exact_mod_cast hτ
    have htri : hammingDist τ σ₀ ≤ hammingDist σ τ + hammingDist σ σ₀ := by
      simpa [hammingDist_comm] using hammingDist_triangle τ σ σ₀
    have hgt1 : 1 < hammingDist σ τ := by omega
    rw [hwalk σ τ hgt1, mul_zero]
  rw [houter]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [← Finset.mul_sum]
  calc gibbsDist H β σ * ∑ τ ∈ (hammingBall r σ₀)ᶜ, P σ τ
      ≤ gibbsDist H β σ * ∑ τ : Fin N → Bool, P σ τ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (hP.nonneg σ))
          (gibbsDist_nonneg H β σ)
    _ = gibbsDist H β σ := by rw [hP.row_sum σ, mul_one]

/-- Cut-ratio upper bound in terms of the sphere cardinality and minimum Hamiltonian value on
$S_r(\sigma_0)$ for $\beta \ge 0$ and $r N \in \mathbb{N}$. -/
theorem cutRatio_hammingBall_le_card_hammingSphere_mul_exp {N : ℕ} {H : (Fin N → Bool) → ℝ}
    {β r : ℝ} (hβ : 0 ≤ β) (hkr : ∃ k : ℕ, (k : ℝ) = r * (N : ℝ)) (σ₀ : Fin N → Bool)
    {P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ} (hP : IsStochasticMatrix P)
    (hwalk : IsSingleSpinFlipWalk P) (hne : (hammingSphere r σ₀).Nonempty) :
    (∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ) /
        ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ ≤
      ((hammingSphere r σ₀).card : ℝ) *
        Real.exp (β * (H σ₀ - (hammingSphere r σ₀).inf' hne H)) := by
  obtain ⟨k, hk⟩ := hkr
  have hσ₀_ball : σ₀ ∈ hammingBall r σ₀ := by
    rw [mem_hammingBall_iff, hammingDist_self, Nat.cast_zero, ← hk]
    exact Nat.cast_nonneg k
  have hball_ge : gibbsDist H β σ₀ ≤ ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ :=
    Finset.single_le_sum (fun σ _ ↦ gibbsDist_nonneg H β σ) hσ₀_ball
  have hnum :
      ∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ ≤
        ∑ τ ∈ hammingSphere r σ₀, gibbsDist H β τ :=
    sum_hammingBall_gibbsDist_mul_le σ₀ ⟨k, hk⟩ hP hwalk
  calc (∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ) /
          ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ
      ≤ (∑ τ ∈ hammingSphere r σ₀, gibbsDist H β τ) / gibbsDist H β σ₀ :=
        div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ gibbsDist_nonneg H β _) hnum
          (gibbsDist_pos H β σ₀) hball_ge
    _ = ∑ τ ∈ hammingSphere r σ₀, gibbsDist H β τ / gibbsDist H β σ₀ := Finset.sum_div _ _ _
    _ = ∑ τ ∈ hammingSphere r σ₀, Real.exp (β * (H σ₀ - H τ)) :=
        Finset.sum_congr rfl fun τ _ ↦ gibbsDist_div_gibbsDist H β σ₀ τ
    _ ≤ ∑ _τ ∈ hammingSphere r σ₀, Real.exp (β * (H σ₀ - (hammingSphere r σ₀).inf' hne H)) := by
        refine Finset.sum_le_sum fun τ hτ ↦ Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Finset.inf'_le H hτ) (H σ₀)) hβ
    _ = ((hammingSphere r σ₀).card : ℝ) *
          Real.exp (β * (H σ₀ - (hammingSphere r σ₀).inf' hne H)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Cut-ratio upper bound expressed via binary entropy and the Gaussian decomposition
`gaussianDecomp p H σ₀` for $N > 0$, $\beta \ge 0$, and $r N \in \mathbb{N}$. -/
theorem cutRatio_hammingBall_le_exp_gaussianDecomp {N : ℕ} (hN : 0 < N)
    {H : (Fin N → Bool) → ℝ} {β r : ℝ} (hβ : 0 ≤ β) (hkr : ∃ k : ℕ, (k : ℝ) = r * (N : ℝ))
    (σ₀ : Fin N → Bool) {P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ}
    (hP : IsStochasticMatrix P) (hwalk : IsSingleSpinFlipWalk P)
    (hne : (hammingSphere r σ₀).Nonempty) (p : ℕ) :
    (∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ) /
        ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ ≤
      Real.exp ((N : ℝ) * Real.binEntropy r + β * (H σ₀ * (1 - covarianceProfile p r) -
        (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀))) := by
  obtain ⟨k, hk⟩ := hkr
  have hstep :=
    cutRatio_hammingBall_le_card_hammingSphere_mul_exp (H := H) hβ ⟨k, hk⟩ σ₀ hP hwalk hne
  have hcard := card_hammingSphere_le_exp_mul_binEntropy hk σ₀
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hG_eq : ∀ τ ∈ hammingSphere r σ₀,
      H τ = H σ₀ * covarianceProfile p r + gaussianDecomp p H σ₀ τ := by
    intro τ hτ
    have hd : (hammingDist σ₀ τ : ℝ) / (N : ℝ) = r := by
      rw [hammingDist_comm, mem_hammingSphere_iff.mp hτ, mul_div_cancel_right₀ _ hNne]
    rw [gaussianDecomp_def, hd]
    ring
  have hinf_eq : (hammingSphere r σ₀).inf' hne H =
      H σ₀ * covarianceProfile p r + (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨τ, hτ, hmin⟩ := Finset.exists_mem_eq_inf' hne (gaussianDecomp p H σ₀)
      rw [hmin, ← hG_eq τ hτ]
      exact Finset.inf'_le H hτ
    · obtain ⟨τ, hτ, hmin⟩ := Finset.exists_mem_eq_inf' hne H
      rw [hmin, hG_eq τ hτ]
      exact add_le_add le_rfl (Finset.inf'_le (gaussianDecomp p H σ₀) hτ)
  have hexp_eq : H σ₀ - (hammingSphere r σ₀).inf' hne H =
      H σ₀ * (1 - covarianceProfile p r) -
        (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀) := by
    rw [hinf_eq]
    ring
  calc (∑ σ ∈ hammingBall r σ₀, ∑ τ ∈ (hammingBall r σ₀)ᶜ, gibbsDist H β σ * P σ τ) /
          ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ
      ≤ ((hammingSphere r σ₀).card : ℝ) *
          Real.exp (β * (H σ₀ - (hammingSphere r σ₀).inf' hne H)) := hstep
    _ ≤ Real.exp ((N : ℝ) * Real.binEntropy r) *
          Real.exp (β * (H σ₀ - (hammingSphere r σ₀).inf' hne H)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * Real.binEntropy r + β * (H σ₀ * (1 - covarianceProfile p r) -
          (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀))) := by
        rw [← Real.exp_add, hexp_eq]

end HammingCutBounds

/-! ### 4. Deterministic good-event bottleneck theorem -/

section GoodEventBottleneck

/-- On the good event `inGoodEvent p ε δ r H` with $N > 0$ and $N^{-1} \le r$, there exists a
configuration $\sigma_0 \in \mathcal{L}_\varepsilon$ whose $r N$-ball has Gibbs probability at
most $1/2$. -/
theorem exists_mem_largeFluctuationSet_gibbsDist_hammingBall_le_half {N p : ℕ}
    (hN : 0 < N) {ε δ r : ℝ} {H : (Fin N → Bool) → ℝ}
    (hr_inv : (N : ℝ)⁻¹ ≤ r) (hgood : inGoodEvent p ε δ r H) (β : ℝ) :
    ∃ σ₀ ∈ largeFluctuationSet ε H, ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr2 : (N : ℝ)⁻¹ ≤ 2 * r := by linarith [inv_pos.mpr hNpos]
  have hcard2 : 2 ≤ hammingBallCard N (2 * r) := two_le_hammingBallCard hN hr2
  have hlt1 : 1 < (largeFluctuationSet ε H).card := by linarith [hgood.1]
  obtain ⟨σ₀, hσ₀, _, _, _⟩ := Finset.one_lt_card.mp hlt1
  have hcard_lt : (hammingBall (2 * r) σ₀).card < (largeFluctuationSet ε H).card := by
    simpa [card_hammingBall] using hgood.1
  have hnot_sub : ¬ (largeFluctuationSet ε H ⊆ hammingBall (2 * r) σ₀) := fun hsub ↦
    absurd (Finset.card_le_card hsub) hcard_lt.not_ge
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨τ₀, hτ₀, hτ₀_not⟩ := hnot_sub
  have hdist : 2 * r * (N : ℝ) < (hammingDist σ₀ τ₀ : ℝ) := by
    rw [mem_hammingBall_iff, not_le, hammingDist_comm] at hτ₀_not
    exact hτ₀_not
  have hdisj : Disjoint (hammingBall r σ₀) (hammingBall r τ₀) :=
    disjoint_hammingBall_of_two_mul_lt hdist
  have hsum_le :
      ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ +
          ∑ σ ∈ hammingBall r τ₀, gibbsDist H β σ ≤ 1 := by
    rw [← Finset.sum_union hdisj]
    calc ∑ σ ∈ hammingBall r σ₀ ∪ hammingBall r τ₀, gibbsDist H β σ
        ≤ ∑ σ : Fin N → Bool, gibbsDist H β σ :=
          Finset.sum_le_univ_sum_of_nonneg (gibbsDist_nonneg H β)
      _ = 1 := sum_gibbsDist_eq_one H β
  by_cases hle : ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ ≤ 1 / 2
  · exact ⟨σ₀, hσ₀, hle⟩
  · exact ⟨τ₀, hτ₀, by linarith⟩

/-- Deterministic bottleneck mixing-time lower bound on the good event `inGoodEvent p ε δ r H`
when $N > 0$, $\beta \ge 0$, $r \in [N^{-1}, 1/2)$, and $r N \in \mathbb{N}$:
$\exp(N [\beta \beta_c (1 - \varepsilon)(1 - \delta)(1 - c_p(r)) - H_2(r)]) \le
4\, t_{\mathrm{mix}}$. -/
theorem four_mul_mixingTime_ge_of_inGoodEvent {N p : ℕ} (hN : 0 < N)
    {ε δ r β : ℝ} {H : (Fin N → Bool) → ℝ}
    {P : Matrix (Fin N → Bool) (Fin N → Bool) ℝ}
    (hβ : 0 ≤ β) (hr_inv : (N : ℝ)⁻¹ ≤ r) (hr_lt : r < 1 / 2)
    (hkr : ∃ k : ℕ, (k : ℝ) = r * (N : ℝ))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    (hstat : IsStationaryMeasure P (gibbsDist H β))
    (hwalk : IsSingleSpinFlipWalk P) (hgood : inGoodEvent p ε δ r H) :
    Real.exp ((N : ℝ) * (β * criticalBeta * (1 - ε) * (1 - δ) *
      (1 - covarianceProfile p r) - Real.binEntropy r)) ≤
      4 * (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ) := by
  obtain ⟨σ₀, hσ₀_mem, hball_le⟩ :=
    exists_mem_largeFluctuationSet_gibbsDist_hammingBall_le_half hN hr_inv hgood β
  obtain ⟨k, hk⟩ := hkr
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkN : k ≤ N := by
    have hlt : (k : ℝ) < (N : ℝ) := by rw [hk]; nlinarith
    exact (Nat.cast_lt.mp hlt).le
  have hne : (hammingSphere r σ₀).Nonempty := hammingSphere_nonempty_of_eq_nat hkN hk σ₀
  have hcut_le :=
    cutRatio_hammingBall_le_exp_gaussianDecomp hN (H := H) hβ ⟨k, hk⟩ σ₀ hP hwalk hne p
  have hball_pos : 0 < ∑ σ ∈ hammingBall r σ₀, gibbsDist H β σ := by
    have hσ₀_ball : σ₀ ∈ hammingBall r σ₀ := by
      rw [mem_hammingBall_iff, hammingDist_self, Nat.cast_zero, ← hk]
      exact Nat.cast_nonneg k
    exact lt_of_lt_of_le (gibbsDist_pos H β σ₀)
      (Finset.single_le_sum (fun σ _ ↦ gibbsDist_nonneg H β σ) hσ₀_ball)
  have hmix := bottleneck_mixingTime_pos hP hIrr hAp hstat (isProbDist_gibbsDist H β)
    hball_pos hball_le
  have hmix_inv := inv_four_mul_mixingTime_le_cutRatio hP hIrr hAp hstat
    (isProbDist_gibbsDist H β) hball_pos hball_le
  have hr_nonneg : 0 ≤ r := le_trans (inv_nonneg.mpr hNpos.le) hr_inv
  have hc_le : covarianceProfile p r ≤ 1 := by
    rw [covarianceProfile_def]
    exact pow_le_one₀ (by linarith) (by linarith)
  have h1c_nonneg : 0 ≤ 1 - covarianceProfile p r := sub_nonneg.mpr hc_le
  have hHσ₀ : H σ₀ ≤ -(N : ℝ) * criticalBeta * (1 - ε) := by
    have hL := mem_largeFluctuationSet_iff.mp hσ₀_mem
    linarith
  have hGinf : -((N : ℝ) * criticalBeta * (1 - ε) * δ * (1 - covarianceProfile p r)) ≤
      (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀) :=
    (Finset.le_inf'_iff hne (gaussianDecomp p H σ₀)).mpr (hgood.2 σ₀ hσ₀_mem)
  have hdiff_le : H σ₀ * (1 - covarianceProfile p r) -
        (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀) ≤
      -((N : ℝ) * (criticalBeta * (1 - ε) * (1 - δ) * (1 - covarianceProfile p r))) := by
    have h1 : H σ₀ * (1 - covarianceProfile p r) ≤
        (-(N : ℝ) * criticalBeta * (1 - ε)) * (1 - covarianceProfile p r) :=
      mul_le_mul_of_nonneg_right hHσ₀ h1c_nonneg
    linarith
  have hexp_le : (N : ℝ) * Real.binEntropy r + β * (H σ₀ * (1 - covarianceProfile p r) -
        (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀)) ≤
      -((N : ℝ) * (β * criticalBeta * (1 - ε) * (1 - δ) *
        (1 - covarianceProfile p r) - Real.binEntropy r)) := by
    have h2 : β * (H σ₀ * (1 - covarianceProfile p r) -
          (hammingSphere r σ₀).inf' hne (gaussianDecomp p H σ₀)) ≤
        β * (-((N : ℝ) * (criticalBeta * (1 - ε) * (1 - δ) *
          (1 - covarianceProfile p r)))) :=
      mul_le_mul_of_nonneg_left hdiff_le hβ
    linarith
  have hle_inv : (4 * (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ))⁻¹ ≤
      (Real.exp ((N : ℝ) * (β * criticalBeta * (1 - ε) * (1 - δ) *
        (1 - covarianceProfile p r) - Real.binEntropy r)))⁻¹ := by
    rw [← Real.exp_neg]
    exact hmix_inv.trans (hcut_le.trans (Real.exp_le_exp.mpr hexp_le))
  have h4t : 0 < 4 * (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ) := by
    have := hmix.1
    positivity
  exact (inv_le_inv₀ h4t (Real.exp_pos _)).mp hle_inv

end GoodEventBottleneck

/-! ### 5. Uniform hypercube spectral gap and non-integer radius counterexample -/

section UniformGapAndCounterexample

/-- Spectral-gap lower bound for the uniform random-scan Glauber chain on $\{0, 1\}^N$ ($N > 0$):
$1 / N \le 1 - \lambda_2(P_{0, 0})$. -/
theorem one_div_le_one_sub_secondEigenvalue_uniformGlauber {N : ℕ} (hN : 0 < N) :
    1 / (N : ℝ) ≤
      1 - (standardGlauberMatrix (fun _ : Fin N → Bool ↦ (0 : ℝ)) 0).secondEigenvalue := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : Nontrivial (Fin N → Bool) := by
    refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩⟩
    have h0 := congrFun h ⟨0, hN⟩
    simp at h0
  let H0 : (Fin N → Bool) → ℝ := fun _ ↦ 0
  let u : (Fin N → Bool) → ℝ := fun _ ↦ ((2 : ℝ) ^ N)⁻¹
  have hpart : gibbsPartition H0 0 = (2 : ℝ) ^ N := by
    rw [gibbsPartition_def]
    simp [H0]
  have hgibbs_eq : gibbsDist H0 0 = u := by
    ext σ
    rw [gibbsDist_def, hpart]
    simp [H0, u]
  have hu_prob : IsProbDist u := hgibbs_eq ▸ isProbDist_gibbsDist H0 0
  have hu_pos : ∀ σ : Fin N → Bool, 0 < u σ := fun _ ↦ by positivity
  have hsite : ∀ (i : Fin N) (z : Fin N → Bool), siteCondDist u i z true = 1 / 2 := by
    intro i z
    rw [siteCondDist_def, siteCondMass_def, Fintype.sum_bool]
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    simp only [u]
    field_simp
    norm_num
  have hdob : dobrushinMatrix u = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [dobrushinMatrix_bool_eq_sup'_abs_flip hu_pos hij]
      simp [hsite]
  have hperron : Matrix.perronRoot (dobrushinMatrix u) = 0 := by
    rw [hdob]
    exact le_antisymm (perronRoot_le_of_row_sum_le (fun _ _ ↦ le_rfl) fun _ ↦ by simp)
      (Matrix.perronRoot_nonneg _)
  have hgap := one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan hu_prob hu_pos
  rw [hperron, sub_zero, Fintype.card_fin] at hgap
  rw [standardGlauberMatrix_eq_heatBathScan hN H0 0, hgibbs_eq]
  exact hgap

private lemma pSpinHamiltonian_diag_const_fin4 (σ : Fin 4 → Bool) :
    pSpinHamiltonian (fun j : Fin 2 → Fin 4 ↦ if j 0 = j 1 then 2 * criticalBeta else 0) σ =
      -4 * criticalBeta := by
  let g : (Fin 2 → Fin 4) → ℝ := fun j ↦ if j 0 = j 1 then 2 * criticalBeta else 0
  change pSpinHamiltonian g σ = -4 * criticalBeta
  rw [pSpinHamiltonian_def]
  let e : (Fin 4 × Fin 4) ≃ (Fin 2 → Fin 4) :=
    { toFun := fun p k ↦ if k = 0 then p.1 else p.2
      invFun := fun j ↦ (j 0, j 1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun j ↦ funext fun k ↦ by fin_cases k <;> simp }
  have hsum :
      (∑ j : Fin 2 → Fin 4, g j * ∏ k : Fin 2, isingSpin (σ (j k))) = 8 * criticalBeta := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner (a : Fin 4) :
        (∑ b : Fin 4, g (e (a, b)) * ∏ k : Fin 2, isingSpin (σ (e (a, b) k))) =
          2 * criticalBeta := by
      have hterm (b : Fin 4) :
          g (e (a, b)) * ∏ k : Fin 2, isingSpin (σ (e (a, b) k)) =
            if a = b then 2 * criticalBeta else 0 := by
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two, Fin.isValue, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide, g]
        split_ifs with hab
        · subst hab
          rw [← sq, isingSpin_sq, mul_one]
        · rw [zero_mul]
      simp_rw [hterm]
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : ((4 : ℕ) : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) = 2 := by
    rw [Nat.cast_ofNat, Nat.cast_ofNat,
      show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsum, h4]
  ring

/-- Counterexample showing that without the integrality hypothesis $r N \in \mathbb{N}$
(`∃ k : ℕ, (k : ℝ) = r * (N : ℝ)`), the deterministic good-event bound fails even for a genuine
$p$-spin Hamiltonian (`N = 4`, `p = 2`, `r = 3 / 8`) and its standard Glauber dynamics. -/
theorem not_four_mul_mixingTime_ge_without_nat_mul :
    ∃ (ε δ r β : ℝ) (g : (Fin 2 → Fin 4) → ℝ),
      let H := pSpinHamiltonian g
      let P := standardGlauberMatrix H β
      ε ∈ Set.Ioo 0 1 ∧ δ ∈ Set.Ioo 0 1 ∧ r ∈ Set.Ico ((4 : ℝ)⁻¹) (1 / 2) ∧ 0 ≤ β ∧
        IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic ∧
        IsStationaryMeasure P (gibbsDist H β) ∧ IsSingleSpinFlipWalk P ∧
        inGoodEvent 2 ε δ r H ∧
        ¬ (Real.exp ((4 : ℝ) * (β * criticalBeta * (1 - ε) * (1 - δ) *
          (1 - covarianceProfile 2 r) - Real.binEntropy r)) ≤
          4 * (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ)) := by
  let ε : ℝ := 1 / 10
  let δ : ℝ := 1 / 10
  let r : ℝ := 3 / 8
  let β : ℝ := 10
  let g : (Fin 2 → Fin 4) → ℝ := fun j ↦ if j 0 = j 1 then 2 * criticalBeta else 0
  let H := pSpinHamiltonian g
  let P := standardGlauberMatrix H β
  have hH_const : ∀ σ : Fin 4 → Bool, H σ = -4 * criticalBeta :=
    pSpinHamiltonian_diag_const_fin4
  refine ⟨ε, δ, r, β, g, by norm_num [ε], by norm_num [δ], by norm_num [r], by norm_num [β],
    isStochasticMatrix_standardGlauberMatrix H β, isIrreducible_standardGlauberMatrix H β,
    isAperiodic_standardGlauberMatrix H β, isStationaryMeasure_standardGlauberMatrix H β,
    isSingleSpinFlipWalk_standardGlauberMatrix H β, ?_, ?_⟩
  · rw [inGoodEvent_iff]
    refine ⟨?_, ?_⟩
    · have hL_univ : largeFluctuationSet ε H = Finset.univ := by
        ext σ
        simp only [mem_largeFluctuationSet_iff, Finset.mem_univ, iff_true, hH_const σ]
        have hc := criticalBeta_pos
        dsimp only [ε]
        linarith
      rw [hL_univ, Finset.card_univ, ← card_hammingBall (2 * r) (fun _ : Fin 4 ↦ false)]
      have hsub : hammingBall (2 * r) (fun _ : Fin 4 ↦ false) ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro huniv
        have hmem : (fun _ : Fin 4 ↦ true) ∈ hammingBall (2 * r) (fun _ : Fin 4 ↦ false) := by
          rw [huniv]
          exact Finset.mem_univ _
        rw [mem_hammingBall_iff] at hmem
        have hd : hammingDist (fun _ : Fin 4 ↦ true) (fun _ : Fin 4 ↦ false) = 4 := by
          simp [hammingDist]
        rw [hd] at hmem
        dsimp only [r] at hmem
        norm_num at hmem
      exact Finset.card_lt_card hsub
    · intro σ₀ _ τ hτ
      exfalso
      rw [mem_hammingSphere_iff] at hτ
      dsimp only [r] at hτ
      have h2 : 2 * hammingDist τ σ₀ = 3 := by
        have hreal : (2 * (hammingDist τ σ₀ : ℝ)) = 3 := by linarith
        exact_mod_cast hreal
      omega
  · have hgibbs_eq : ∀ σ : Fin 4 → Bool, gibbsDist H β σ = 1 / 16 := by
      intro σ
      have hpart : gibbsPartition H β = 16 * Real.exp (-β * (-4 * criticalBeta)) := by
        rw [gibbsPartition_def]
        simp_rw [hH_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [gibbsDist_def, hpart, hH_const σ]
      have hexp0 : Real.exp (-β * (-4 * criticalBeta)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    have hP_eq : P = standardGlauberMatrix (fun _ : Fin 4 → Bool ↦ (0 : ℝ)) 0 := by
      ext σ τ
      dsimp only [P]
      rw [standardGlauberMatrix_apply, standardGlauberMatrix_apply]
      simp_rw [hH_const]
      simp
    have hgap : 1 / (4 : ℝ) ≤ 1 - P.secondEigenvalue := by
      rw [hP_eq]
      exact one_div_le_one_sub_secondEigenvalue_uniformGlauber (by norm_num)
    have hmix_le := mixingTime_standardGlauberMatrix_quarter_le H β
    have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β) = 1 / 16 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le _ (Finset.mem_univ (fun _ ↦ false))).trans_eq (hgibbs_eq _)
      · exact Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ (hgibbs_eq σ).ge
    have hlog_num :
        Real.log 4 - Real.log (Finset.univ.inf' Finset.univ_nonempty (gibbsDist H β)) =
          6 * Real.log 2 := by
      rw [hinf_eq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow,
        Real.log_pow]
      push_cast
      ring
    have hmix_num : (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ) ≤ 24 * Real.log 2 := by
      dsimp only [P]
      calc ((standardGlauberMatrix H β).mixingTime (gibbsDist H β) (1 / 4) : ℝ)
          ≤ (6 * Real.log 2) / (1 - (standardGlauberMatrix H β).secondEigenvalue) := by
            simpa [hlog_num] using hmix_le
        _ ≤ (6 * Real.log 2) / (1 / 4) := by
            refine div_le_div_of_nonneg_left ?_ (by norm_num) hgap
            exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
        _ = 24 * Real.log 2 := by ring
    have hrhs_lt : 4 * (P.mixingTime (gibbsDist H β) (1 / 4) : ℝ) < 67 := by
      linarith [hmix_num, Real.log_two_lt_d9]
    have hc_beta : (117 / 100 : ℝ) < criticalBeta := by
      have hsq : (117 / 100 : ℝ) ^ 2 < criticalBeta ^ 2 := by
        rw [criticalBeta_sq]
        linarith [Real.log_two_gt_d9]
      nlinarith [criticalBeta_pos]
    have hcov : covarianceProfile 2 r = 1 / 16 := by
      rw [covarianceProfile_def]
      dsimp only [r]
      norm_num
    have hent : Real.binEntropy r < 7 / 10 := by
      have hle := Real.binEntropy_le_log_two (p := r)
      linarith [Real.log_two_lt_d9]
    have hexp_arg :
        (5 : ℝ) < (4 : ℝ) * (β * criticalBeta * (1 - ε) * (1 - δ) *
          (1 - covarianceProfile 2 r) - Real.binEntropy r) := by
      rw [hcov]
      dsimp only [ε, δ, β]
      linarith [hc_beta, hent]
    have hexp5 : (67 : ℝ) < Real.exp 5 := by
      have h27 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      have hpow : (Real.exp 1) ^ 5 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith [show (67 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num, h27, hpow]
    have hlhs_gt : (67 : ℝ) < Real.exp ((4 : ℝ) * (β * criticalBeta * (1 - ε) * (1 - δ) *
        (1 - covarianceProfile 2 r) - Real.binEntropy r)) :=
      hexp5.trans (Real.exp_lt_exp.mpr hexp_arg)
    intro hle
    exact absurd ((hlhs_gt.trans_le hle).trans hrhs_lt) (lt_irrefl 67)

end UniformGapAndCounterexample

end Papers.arxiv_2605_14681
