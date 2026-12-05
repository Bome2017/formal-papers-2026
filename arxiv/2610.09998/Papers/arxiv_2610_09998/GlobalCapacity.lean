module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2610_09998.TypeCardinality

/-!
# Global Probabilistic GC Capacity (Theorem 13)

This module formalizes Section III.B (Theorem 13 and the Note following Theorem 13) and the
corresponding proof in Appendix A of H. Bodur, F. Walter, and A. Wachter-Zeh,
*"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`):

1. **Empirical bin distributions, entropy, and rate objective**: `empiricalBinDist`,
   `IsBinDistribution`, `binEntropy`, `binRateObjective`, `typeRateObjective`, and the
   unconstrained maximizer `uniformAlphabetBinDist`.
2. **Note after Theorem 13 (alphabet entropy interpretation and Gibbs' upper bound)**:
   `binUniformAlphabetDist`, `binRateObjective_eq_alphabetEntropy`,
   `typeRateObjective_eq_alphabetEntropy`, `binRateObjective_le_logb_card`,
   `binRateObjective_eq_logb_card_iff`, `typeRateObjective_le_logb_card`, and
   `typeRateObjective_eq_logb_card_iff`.
3. **Cover–Thomas Theorem 11.1.3 bounds and Theorem 13**:
   `multinomial_le_two_rpow_binEntropy`, `two_rpow_binEntropy_div_le_multinomial`,
   `card_typeClass_le_two_rpow`, `two_rpow_div_le_card_typeClass`, `maxAllowedTypeRate`,
   `abs_logb_card_validGlobalGCSeqs_div_sub_maxAllowedTypeRate_le`,
   `hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate`,
   `tendsto_global_capacity_iff_tendsto_maxAllowedTypeRate`, and
   `globalGCCapacity_eq_lim_maxAllowedTypeRate`.

## Source correspondence

* Section III.B & Appendix A:
  * Theorem 13 & Eq. (8):
    `multinomial_le_two_rpow_binEntropy`, `two_rpow_binEntropy_div_le_multinomial`,
    `card_typeClass_le_two_rpow`, `two_rpow_div_le_card_typeClass`, `maxAllowedTypeRate`,
    `abs_logb_card_validGlobalGCSeqs_div_sub_maxAllowedTypeRate_le`,
    `hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate`,
    `tendsto_global_capacity_iff_tendsto_maxAllowedTypeRate`,
    `globalGCCapacity_eq_lim_maxAllowedTypeRate`.
  * Note after Theorem 13: `binUniformAlphabetDist`, `binRateObjective_eq_alphabetEntropy`,
    `typeRateObjective_eq_alphabetEntropy`, `binRateObjective_le_logb_card`,
    `binRateObjective_eq_logb_card_iff`, `typeRateObjective_le_logb_card`,
    `typeRateObjective_eq_logb_card_iff`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_09998

open Filter
open scoped Nat Topology

/-! ### 1. Empirical Bin Distributions, Base-2 Entropy, and Rate Objective (Section III.B) -/

/-- The empirical bin distribution $\mathbf{p}_{\mathbf{t}} = (t_0 / n, \dots, t_k / n)$
associated with a composition type $\mathbf{t}$ of length $n$. -/
noncomputable def empiricalBinDist {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℝ :=
  (t i : ℝ) / (n : ℝ)

/-- Definitional formula for `empiricalBinDist`. -/
theorem empiricalBinDist_def {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    empiricalBinDist n t i = (t i : ℝ) / (n : ℝ) := by rfl

@[simp]
theorem empiricalBinDist_apply {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    empiricalBinDist n t i = (t i : ℝ) / (n : ℝ) := by rfl

/-- Every coordinate of `empiricalBinDist n t` is nonnegative. -/
theorem empiricalBinDist_nonneg {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    0 ≤ empiricalBinDist n t i := by
  rw [empiricalBinDist_def]; positivity

/-- For a valid length-$n$ composition type $\mathbf{t}$, each coordinate of
`empiricalBinDist n t` is at most $1$. -/
theorem empiricalBinDist_le_one {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t)
    (i : Fin (k + 1)) :
    empiricalBinDist n t i ≤ 1 := by
  rw [empiricalBinDist_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (ht.le i))

/-- For $n > 0$ and a valid length-$n$ composition type $\mathbf{t}$, the coordinates of
`empiricalBinDist n t` sum to $1$. -/
theorem sum_empiricalBinDist_eq_one {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    ∑ i : Fin (k + 1), empiricalBinDist n t i = 1 := by
  simp only [empiricalBinDist_def, ← Finset.sum_div]
  have hsum : (∑ i : Fin (k + 1), (t i : ℝ)) = (n : ℝ) := by exact_mod_cast ht
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- A vector $\mathbf{p} = (p_0, \dots, p_k) \in \mathbb{R}^{k+1}$ is a valid probability
distribution over the $k + 1$ probability bins if $p_i \ge 0$ for all $i$ and
$\sum_{i=0}^k p_i = 1$. -/
def IsBinDistribution (k : ℕ) (p : Fin (k + 1) → ℝ) : Prop :=
  (∀ i : Fin (k + 1), 0 ≤ p i) ∧ ∑ i : Fin (k + 1), p i = 1

/-- Definitional expansion of `IsBinDistribution`. -/
theorem isBinDistribution_def (k : ℕ) (p : Fin (k + 1) → ℝ) :
    IsBinDistribution k p = ((∀ i : Fin (k + 1), 0 ≤ p i) ∧ ∑ i : Fin (k + 1), p i = 1) := by rfl

@[simp, grind =]
theorem isBinDistribution_iff {k : ℕ} {p : Fin (k + 1) → ℝ} :
    IsBinDistribution k p ↔ (∀ i : Fin (k + 1), 0 ≤ p i) ∧ ∑ i : Fin (k + 1), p i = 1 := by rfl

/-- Every coordinate of a valid bin probability distribution is nonnegative. -/
theorem IsBinDistribution.nonneg {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p)
    (i : Fin (k + 1)) : 0 ≤ p i := hp.1 i

/-- The coordinates of a valid bin probability distribution sum to $1$. -/
theorem IsBinDistribution.sum_eq_one {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    ∑ i : Fin (k + 1), p i = 1 := hp.2

/-- Every coordinate of a valid bin probability distribution is at most $1$. -/
theorem IsBinDistribution.le_one {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p)
    (i : Fin (k + 1)) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)

/-- For $n > 0$ and any valid length-$n$ composition type $\mathbf{t}$, the empirical bin
distribution $\mathbf{p}_{\mathbf{t}}$ is a valid bin probability distribution. -/
theorem isBinDistribution_empiricalBinDist {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    IsBinDistribution k (empiricalBinDist n t) :=
  ⟨empiricalBinDist_nonneg n t, sum_empiricalBinDist_eq_one hn ht⟩

/-- The base-$2$ Shannon entropy $H(\mathbf{p}) = -\sum_{i=0}^k p_i \log_2 p_i$ of a bin
distribution (with the convention $0 \log_2 0 = 0$). -/
noncomputable def binEntropy {k : ℕ} (p : Fin (k + 1) → ℝ) : ℝ :=
  - ∑ i : Fin (k + 1), p i * Real.logb 2 (p i)

/-- Definitional formula for `binEntropy`. -/
theorem binEntropy_def {k : ℕ} (p : Fin (k + 1) → ℝ) :
    binEntropy p = - ∑ i : Fin (k + 1), p i * Real.logb 2 (p i) := by rfl

/-- The base-$2$ Shannon entropy of a bin distribution written in terms of `Real.negMulLog`. -/
theorem binEntropy_eq_sum_negMulLog_div {k : ℕ} (p : Fin (k + 1) → ℝ) :
    binEntropy p = ∑ i : Fin (k + 1), Real.negMulLog (p i) / Real.log 2 := by
  rw [binEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.negMulLog, Real.logb]; ring

/-- The base-$2$ Shannon entropy $H(\mathbf{p})$ is continuous on $\mathbb{R}^{k+1}$. -/
theorem continuous_binEntropy (k : ℕ) : Continuous (binEntropy (k := k)) := by
  rw [show binEntropy (k := k) = fun p : Fin (k + 1) → ℝ ↦
      ∑ i : Fin (k + 1), Real.negMulLog (p i) / Real.log 2 from
    funext binEntropy_eq_sum_negMulLog_div]
  fun_prop

/-- The base-$2$ Shannon entropy $H(\mathbf{p})$ of any valid bin distribution is nonnegative. -/
theorem binEntropy_nonneg {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    0 ≤ binEntropy p := by
  rw [binEntropy_eq_sum_negMulLog_div]
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (Real.negMulLog_nonneg (hp.nonneg i) (hp.le_one i)) (Real.log_pos one_lt_two).le

/-- The global rate objective
$F(\mathbf{p}) = H(\mathbf{p}) + \sum_{i=0}^k p_i \log_2 |\mathcal{B}_i|$
for a bin probability distribution $\mathbf{p}$. -/
noncomputable def binRateObjective (k : ℕ) (p : Fin (k + 1) → ℝ) : ℝ :=
  binEntropy p + ∑ i : Fin (k + 1), p i * Real.logb 2 ((probabilityBin k i).card : ℝ)

/-- Definitional formula for `binRateObjective`. -/
theorem binRateObjective_def (k : ℕ) (p : Fin (k + 1) → ℝ) :
    binRateObjective k p =
      binEntropy p + ∑ i : Fin (k + 1), p i * Real.logb 2 ((probabilityBin k i).card : ℝ) := by rfl

/-- The bin rate objective $F(\mathbf{p})$ is continuous on $\mathbb{R}^{k+1}$. -/
theorem continuous_binRateObjective (k : ℕ) : Continuous (binRateObjective k) := by
  have h : binRateObjective k = fun p ↦
      binEntropy p + ∑ i : Fin (k + 1), p i * Real.logb 2 ((probabilityBin k i).card : ℝ) :=
    funext (binRateObjective_def k)
  rw [h]
  exact (continuous_binEntropy k).add (by fun_prop)

/-- The bin rate objective $F(\mathbf{p})$ is nonnegative for any valid bin distribution. -/
theorem binRateObjective_nonneg {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    0 ≤ binRateObjective k p := by
  rw [binRateObjective_def]
  refine add_nonneg (binEntropy_nonneg hp) (Finset.sum_nonneg fun i _ ↦ ?_)
  refine mul_nonneg (hp.nonneg i) (Real.logb_nonneg one_lt_two ?_)
  exact_mod_cast Nat.succ_le_of_lt (card_probabilityBin_pos k i)

/-- The type rate objective
$F(\mathbf{t}) = H(\mathbf{p}_{\mathbf{t}}) + \sum_{i=0}^k \frac{t_i}{n} \log_2 |\mathcal{B}_i|$
from Theorem 13. -/
noncomputable def typeRateObjective (k n : ℕ) (t : Fin (k + 1) → ℕ) : ℝ :=
  binRateObjective k (empiricalBinDist n t)

/-- Definitional formula for `typeRateObjective`. -/
theorem typeRateObjective_def (k n : ℕ) (t : Fin (k + 1) → ℕ) :
    typeRateObjective k n t = binRateObjective k (empiricalBinDist n t) := by rfl

/-- Explicit expansion of `typeRateObjective k n t`. -/
theorem typeRateObjective_eq (k n : ℕ) (t : Fin (k + 1) → ℕ) :
    typeRateObjective k n t =
      binEntropy (empiricalBinDist n t) +
        ∑ i : Fin (k + 1), ((t i : ℝ) / (n : ℝ)) * Real.logb 2 ((probabilityBin k i).card : ℝ) :=
  by rfl

/-- For $n > 0$ and a valid length-$n$ composition type $\mathbf{t}$, $F(\mathbf{t}) \ge 0$. -/
theorem typeRateObjective_nonneg {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) : 0 ≤ typeRateObjective k n t :=
  binRateObjective_nonneg (isBinDistribution_empiricalBinDist hn ht)

/-- The composite alphabet $\mathcal{A}_k$ is nonempty for every resolution $k \in \mathbb{N}$. -/
theorem card_compositeAlphabet_pos (k : ℕ) : 0 < (compositeAlphabet k).card := by
  rw [card_compositeAlphabet, ← sum_card_probabilityBin]
  exact Finset.sum_pos (fun i _ ↦ card_probabilityBin_pos k i) Finset.univ_nonempty

/-- The unconstrained optimal bin distribution $p^*_i = |\mathcal{B}_i| / |\mathcal{A}_k|$
induced by the uniform distribution on $\mathcal{A}_k$. -/
noncomputable def uniformAlphabetBinDist (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  ((probabilityBin k i).card : ℝ) / ((compositeAlphabet k).card : ℝ)

/-- Definitional formula for `uniformAlphabetBinDist`. -/
theorem uniformAlphabetBinDist_def (k : ℕ) (i : Fin (k + 1)) :
    uniformAlphabetBinDist k i =
      ((probabilityBin k i).card : ℝ) / ((compositeAlphabet k).card : ℝ) := by rfl

@[simp]
theorem uniformAlphabetBinDist_apply (k : ℕ) (i : Fin (k + 1)) :
    uniformAlphabetBinDist k i =
      ((probabilityBin k i).card : ℝ) / ((compositeAlphabet k).card : ℝ) := by rfl

/-- Each coordinate of `uniformAlphabetBinDist k` is strictly positive. -/
theorem uniformAlphabetBinDist_pos (k : ℕ) (i : Fin (k + 1)) :
    0 < uniformAlphabetBinDist k i :=
  div_pos (Nat.cast_pos.mpr (card_probabilityBin_pos k i))
    (Nat.cast_pos.mpr (card_compositeAlphabet_pos k))

/-- Each coordinate of `uniformAlphabetBinDist k` is nonnegative. -/
theorem uniformAlphabetBinDist_nonneg (k : ℕ) (i : Fin (k + 1)) :
    0 ≤ uniformAlphabetBinDist k i := (uniformAlphabetBinDist_pos k i).le

/-- `uniformAlphabetBinDist k` is a valid probability distribution over the $k + 1$ bins. -/
theorem isBinDistribution_uniformAlphabetBinDist (k : ℕ) :
    IsBinDistribution k (uniformAlphabetBinDist k) := by
  refine ⟨uniformAlphabetBinDist_nonneg k, ?_⟩
  simp only [uniformAlphabetBinDist_def, ← Finset.sum_div]
  have hsum :
      (∑ i : Fin (k + 1), ((probabilityBin k i).card : ℝ)) = ((compositeAlphabet k).card : ℝ) := by
    exact_mod_cast (sum_card_probabilityBin k).trans (card_compositeAlphabet k).symm
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (card_compositeAlphabet_pos k).ne')]

/-- The distribution over the composite alphabet $\mathcal{A}_k$ that assigns total mass $p_i$ to
bin $\mathcal{B}_i$ and distributes that mass uniformly among the $|\mathcal{B}_i|$ symbols in
$\mathcal{B}_i$ (Note after Theorem 13). -/
noncomputable def binUniformAlphabetDist (k : ℕ) (p : Fin (k + 1) → ℝ)
    (S : CompositeSymbol k) : ℝ :=
  p S.binIndex / ((probabilityBin k S.binIndex).card : ℝ)

/-- Definitional formula for `binUniformAlphabetDist`. -/
theorem binUniformAlphabetDist_def (k : ℕ) (p : Fin (k + 1) → ℝ) (S : CompositeSymbol k) :
    binUniformAlphabetDist k p S = p S.binIndex / ((probabilityBin k S.binIndex).card : ℝ) := by rfl

@[simp]
theorem binUniformAlphabetDist_apply (k : ℕ) (p : Fin (k + 1) → ℝ) (S : CompositeSymbol k) :
    binUniformAlphabetDist k p S = p S.binIndex / ((probabilityBin k S.binIndex).card : ℝ) := by rfl

/-- If every bin mass $p_i$ is nonnegative, then `binUniformAlphabetDist k p S` is nonnegative for
every symbol $S \in \mathcal{A}_k$. -/
theorem binUniformAlphabetDist_nonneg {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : ∀ i : Fin (k + 1), 0 ≤ p i) (S : CompositeSymbol k) :
    0 ≤ binUniformAlphabetDist k p S :=
  div_nonneg (hp S.binIndex) (Nat.cast_nonneg _)

/-- For any valid bin distribution $\mathbf{p}$, `binUniformAlphabetDist k p` sums to $1$ over the
composite alphabet $\mathcal{A}_k$. -/
theorem sum_binUniformAlphabetDist_eq_one {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : IsBinDistribution k p) :
    ∑ S : CompositeSymbol k, binUniformAlphabetDist k p S = 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : CompositeSymbol k ↦ S.binIndex)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  calc
    ∑ i : Fin (k + 1), ∑ S ∈ Finset.univ.filter (fun S : CompositeSymbol k ↦ S.binIndex = i),
        binUniformAlphabetDist k p S
      = ∑ i : Fin (k + 1), p i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hBi : ((probabilityBin k i).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (card_probabilityBin_pos k i).ne'
          calc
            ∑ S ∈ Finset.univ.filter (fun S : CompositeSymbol k ↦ S.binIndex = i),
                binUniformAlphabetDist k p S
              = ∑ _S ∈ Finset.univ.filter (fun S : CompositeSymbol k ↦ S.binIndex = i),
                  (p i / ((probabilityBin k i).card : ℝ)) :=
                  Finset.sum_congr rfl fun S hS ↦ by
                    rw [binUniformAlphabetDist_def, (Finset.mem_filter.mp hS).2]
            _ = ((probabilityBin k i).card : ℝ) * (p i / ((probabilityBin k i).card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, probabilityBin_def]
            _ = p i := mul_div_cancel₀ _ hBi
    _ = 1 := hp.sum_eq_one

/-- **Note after Theorem 13 (Alphabet Entropy Identity for `binRateObjective`)**:
For any nonnegative bin weight vector $\mathbf{p}$, the objective
$F(\mathbf{p}) = H(\mathbf{p}) + \sum_{i=0}^k p_i \log_2 |\mathcal{B}_i|$ equals the base-$2$
Shannon entropy of the within-bin uniform alphabet distribution `binUniformAlphabetDist k p` over
$\mathcal{A}_k$. -/
theorem binRateObjective_eq_alphabetEntropy {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : ∀ i : Fin (k + 1), 0 ≤ p i) :
    binRateObjective k p =
      - ∑ S : CompositeSymbol k,
          binUniformAlphabetDist k p S * Real.logb 2 (binUniformAlphabetDist k p S) := by
  have hsum :
      ∑ S : CompositeSymbol k,
          binUniformAlphabetDist k p S * Real.logb 2 (binUniformAlphabetDist k p S) =
        ∑ i : Fin (k + 1),
          (p i * Real.logb 2 (p i) - p i * Real.logb 2 ((probabilityBin k i).card : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : CompositeSymbol k ↦ S.binIndex)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi_pos : (0 : ℝ) < ((probabilityBin k i).card : ℝ) :=
      Nat.cast_pos.mpr (card_probabilityBin_pos k i)
    calc
      ∑ S ∈ Finset.univ.filter (fun S : CompositeSymbol k ↦ S.binIndex = i),
          binUniformAlphabetDist k p S * Real.logb 2 (binUniformAlphabetDist k p S)
        = ∑ _S ∈ Finset.univ.filter (fun S : CompositeSymbol k ↦ S.binIndex = i),
            ((p i / ((probabilityBin k i).card : ℝ)) *
              Real.logb 2 (p i / ((probabilityBin k i).card : ℝ))) :=
            Finset.sum_congr rfl fun S hS ↦ by
              rw [binUniformAlphabetDist_def, (Finset.mem_filter.mp hS).2]
      _ = ((probabilityBin k i).card : ℝ) *
            ((p i / ((probabilityBin k i).card : ℝ)) *
              Real.logb 2 (p i / ((probabilityBin k i).card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, probabilityBin_def]
      _ = p i * Real.logb 2 (p i / ((probabilityBin k i).card : ℝ)) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hBi_pos.ne']
      _ = p i * Real.logb 2 (p i) - p i * Real.logb 2 ((probabilityBin k i).card : ℝ) := by
            rcases eq_or_lt_of_le (hp i) with h0 | hpos
            · rw [← h0]; simp
            · rw [Real.logb_div hpos.ne' hBi_pos.ne', mul_sub]
  rw [hsum, binRateObjective_def, binEntropy_def, Finset.sum_sub_distrib]
  ring

/-- **Note after Theorem 13 (Alphabet Entropy Identity for `typeRateObjective`)**:
$F(\mathbf{t})$ equals the base-$2$ Shannon entropy of the distribution over $\mathcal{A}_k$ that
assigns mass $t_i / n$ to bin $\mathcal{B}_i$ and is uniform within each bin. -/
theorem typeRateObjective_eq_alphabetEntropy (k n : ℕ) (t : Fin (k + 1) → ℕ) :
    typeRateObjective k n t =
      - ∑ S : CompositeSymbol k,
          binUniformAlphabetDist k (empiricalBinDist n t) S *
            Real.logb 2 (binUniformAlphabetDist k (empiricalBinDist n t) S) :=
  binRateObjective_eq_alphabetEntropy (empiricalBinDist_nonneg n t)

/-- Elementary log-sum inequality $-p \ln p + p \ln q \le q - p$ for $p \ge 0$ and $q > 0$, used
in Gibbs' upper bound and the deterministic KKT analysis. -/
theorem neg_mul_log_add_mul_log_le_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    - (p * Real.log p) + p * Real.log q ≤ q - p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp_pos))
      hp_pos.le
    have h1 : - (p * Real.log p) + p * Real.log q = p * Real.log (q / p) := by
      rw [Real.log_div hq.ne' hp_pos.ne']; ring
    have h2 : p * (q / p - 1) = q - p := by rw [mul_sub, mul_div_cancel₀ q hp_pos.ne', mul_one]
    linarith

private lemma neg_mul_log_add_mul_log_eq_sub_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    - (p * Real.log p) + p * Real.log q = q - p ↔ p = q := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; ring⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_mul, neg_zero, add_zero, sub_zero] at heq; linarith
  · have h1 : - (p * Real.log p) + p * Real.log q = p * Real.log (q / p) := by
      rw [Real.log_div hq.ne' hp_pos.ne']; ring
    have h2 : q - p = p * (q / p - 1) := by rw [mul_sub, mul_div_cancel₀ q hp_pos.ne', mul_one]
    rw [h1, h2] at heq
    have hlog : Real.log (q / p) = q / p - 1 := mul_left_cancel₀ hp_pos.ne' heq
    have hqp_eq : q / p = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (div_pos hq hp_pos) hne).ne hlog
    exact ((div_eq_one_iff_eq hp_pos.ne').mp hqp_eq).symm

private lemma binRateObjective_sub_logb_card_eq {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : IsBinDistribution k p) :
    binRateObjective k p - Real.logb 2 ((compositeAlphabet k).card : ℝ) =
      (∑ i : Fin (k + 1),
        (- (p i * Real.log (p i)) + p i * Real.log (uniformAlphabetBinDist k i))) / Real.log 2 := by
  have hA : (0 : ℝ) < ((compositeAlphabet k).card : ℝ) :=
    Nat.cast_pos.mpr (card_compositeAlphabet_pos k)
  have hlogA : Real.logb 2 ((compositeAlphabet k).card : ℝ) =
      ∑ i : Fin (k + 1), p i * Real.logb 2 ((compositeAlphabet k).card : ℝ) := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [binRateObjective_def, binEntropy_def, hlogA, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : (0 : ℝ) < ((probabilityBin k i).card : ℝ) :=
    Nat.cast_pos.mpr (card_probabilityBin_pos k i)
  rw [uniformAlphabetBinDist_def, Real.log_div hBi.ne' hA.ne', Real.logb, Real.logb, Real.logb]
  ring

/-- The unconstrained optimal bin distribution achieves
$F(\mathbf{p}^*) = \log_2 |\mathcal{A}_k|$. -/
theorem binRateObjective_uniformAlphabetBinDist (k : ℕ) :
    binRateObjective k (uniformAlphabetBinDist k) =
      Real.logb 2 ((compositeAlphabet k).card : ℝ) := by
  have h := binRateObjective_sub_logb_card_eq (isBinDistribution_uniformAlphabetBinDist k)
  simp only [neg_add_cancel, Finset.sum_const_zero, zero_div, sub_eq_zero] at h
  exact h

/-- **Gibbs' Upper Bound on the Bin Rate Objective**: every valid bin probability distribution
$\mathbf{p}$ satisfies $F(\mathbf{p}) \le \log_2 |\mathcal{A}_k|$. -/
theorem binRateObjective_le_logb_card {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    binRateObjective k p ≤ Real.logb 2 ((compositeAlphabet k).card : ℝ) := by
  rw [← sub_nonpos, binRateObjective_sub_logb_card_eq hp]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.log_pos one_lt_two).le
  calc
    ∑ i : Fin (k + 1), (- (p i * Real.log (p i)) + p i * Real.log (uniformAlphabetBinDist k i))
      ≤ ∑ i : Fin (k + 1), (uniformAlphabetBinDist k i - p i) :=
          Finset.sum_le_sum fun i _ ↦
            neg_mul_log_add_mul_log_le_sub (hp.nonneg i) (uniformAlphabetBinDist_pos k i)
    _ = 0 := by
          rw [Finset.sum_sub_distrib, (isBinDistribution_uniformAlphabetBinDist k).sum_eq_one,
            hp.sum_eq_one, sub_self]

/-- **Equality Characterization for the Bin Rate Objective**: a valid bin probability distribution
$\mathbf{p}$ attains $F(\mathbf{p}) = \log_2 |\mathcal{A}_k|$ if and only if
$p_i = |\mathcal{B}_i| / |\mathcal{A}_k|$ for all $i$. -/
theorem binRateObjective_eq_logb_card_iff {k : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : IsBinDistribution k p) :
    binRateObjective k p = Real.logb 2 ((compositeAlphabet k).card : ℝ) ↔
      p = uniformAlphabetBinDist k := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact binRateObjective_uniformAlphabetBinDist k⟩
  have hsub := (binRateObjective_sub_logb_card_eq hp).symm
  rw [heq, sub_self, div_eq_zero_iff] at hsub
  have hsum0 := hsub.resolve_right (Real.log_pos one_lt_two).ne'
  have hsum_rhs : ∑ i : Fin (k + 1), (uniformAlphabetBinDist k i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, (isBinDistribution_uniformAlphabetBinDist k).sum_eq_one,
      hp.sum_eq_one, sub_self]
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      - (p i * Real.log (p i)) + p i * Real.log (uniformAlphabetBinDist k i) =
        uniformAlphabetBinDist k i - p i := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun i _ ↦
      neg_mul_log_add_mul_log_le_sub (hp.nonneg i) (uniformAlphabetBinDist_pos k i)),
      hsum0, hsum_rhs]
  exact funext fun i ↦
    (neg_mul_log_add_mul_log_eq_sub_iff (hp.nonneg i) (uniformAlphabetBinDist_pos k i)).mp
      (hall i (Finset.mem_univ i))

/-- **Note after Theorem 13 (Upper Bound on Type Rate Objective)**: for $n > 0$ and any valid
length-$n$ composition type $\mathbf{t}$, $F(\mathbf{t}) \le \log_2 |\mathcal{A}_k|$. -/
theorem typeRateObjective_le_logb_card {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    typeRateObjective k n t ≤ Real.logb 2 ((compositeAlphabet k).card : ℝ) :=
  binRateObjective_le_logb_card (isBinDistribution_empiricalBinDist hn ht)

/-- **Note after Theorem 13 (Equality Characterization for Type Rate Objective)**: for $n > 0$ and
any valid length-$n$ composition type $\mathbf{t}$, $F(\mathbf{t}) = \log_2 |\mathcal{A}_k|$ if
and only if $t_i / n = |\mathcal{B}_i| / |\mathcal{A}_k|$ for all $i$. -/
theorem typeRateObjective_eq_logb_card_iff {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    typeRateObjective k n t = Real.logb 2 ((compositeAlphabet k).card : ℝ) ↔
      ∀ i : Fin (k + 1),
        (t i : ℝ) / (n : ℝ) =
          ((probabilityBin k i).card : ℝ) / ((compositeAlphabet k).card : ℝ) := by
  rw [typeRateObjective_def,
    binRateObjective_eq_logb_card_iff (isBinDistribution_empiricalBinDist hn ht), funext_iff]
  simp only [empiricalBinDist_apply, uniformAlphabetBinDist_apply]

/-! ### 2. Global Probabilistic GC Capacity (Theorem 13 & Appendix A Proof) -/

private lemma self_pow_pos (m : ℕ) : 0 < m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> [simp; exact pow_pos hm m]

private lemma prod_self_pow_pos {k : ℕ} (t : Fin (k + 1) → ℕ) :
    0 < ∏ i : Fin (k + 1), (t i : ℝ) ^ t i :=
  Finset.prod_pos fun i _ ↦ by exact_mod_cast self_pow_pos (t i)

private lemma two_rpow_mul_logb_div_eq_div_pow (n m : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 ((m : ℝ) / (n : ℝ))) = ((m : ℝ) ^ m) / ((n : ℝ) ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hdiv_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    rw [mul_comm (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hdiv_pos,
      Real.rpow_natCast, div_pow]

private lemma two_rpow_neg_mul_binEntropy_empiricalBinDist {k n : ℕ} (hn : 0 < n)
    {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t) :
    (2 : ℝ) ^ (- ((n : ℝ) * binEntropy (empiricalBinDist n t))) =
      (∏ i : Fin (k + 1), (t i : ℝ) ^ t i) / (n : ℝ) ^ n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp : - ((n : ℝ) * binEntropy (empiricalBinDist n t)) =
      ∑ i : Fin (k + 1), (t i : ℝ) * Real.logb 2 ((t i : ℝ) / (n : ℝ)) := by
    rw [binEntropy_def, mul_neg, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [empiricalBinDist_def, ← mul_assoc, mul_div_cancel₀ _ hn_ne]
  rw [hexp, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    ∏ i : Fin (k + 1), (2 : ℝ) ^ ((t i : ℝ) * Real.logb 2 ((t i : ℝ) / (n : ℝ)))
      = ∏ i : Fin (k + 1), ((t i : ℝ) ^ t i) / ((n : ℝ) ^ t i) :=
          Finset.prod_congr rfl fun i _ ↦ two_rpow_mul_logb_div_eq_div_pow n (t i) hn
    _ = (∏ i : Fin (k + 1), (t i : ℝ) ^ t i) / (n : ℝ) ^ n := by
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, isCompositionType_iff.mp ht]

/-- For $n > 0$ and a valid length-$n$ composition type $\mathbf{t}$,
$2^{n H(\mathbf{p}_{\mathbf{t}})} = n^n / \prod_{i=0}^k t_i^{t_i}$. -/
theorem two_rpow_mul_binEntropy_empiricalBinDist {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    (2 : ℝ) ^ ((n : ℝ) * binEntropy (empiricalBinDist n t)) =
      (n : ℝ) ^ n / ∏ i : Fin (k + 1), (t i : ℝ) ^ t i := by
  have h := two_rpow_neg_mul_binEntropy_empiricalBinDist hn ht
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [← inv_inv ((2 : ℝ) ^ ((n : ℝ) * binEntropy (empiricalBinDist n t))), h, inv_div]

/-- For $n > 0$ and any composition type $\mathbf{t}$,
$2^{n F(\mathbf{t})} = 2^{n H(\mathbf{p}_{\mathbf{t}})} \prod_{i=0}^k |\mathcal{B}_i|^{t_i}$. -/
theorem two_rpow_mul_typeRateObjective {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ} :
    (2 : ℝ) ^ ((n : ℝ) * typeRateObjective k n t) =
      (2 : ℝ) ^ ((n : ℝ) * binEntropy (empiricalBinDist n t)) *
        ∏ i : Fin (k + 1), ((probabilityBin k i).card : ℝ) ^ t i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [typeRateObjective_eq, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hsum :
      (n : ℝ) * (∑ i : Fin (k + 1),
          ((t i : ℝ) / (n : ℝ)) * Real.logb 2 ((probabilityBin k i).card : ℝ)) =
        ∑ i : Fin (k + 1), (t i : ℝ) * Real.logb 2 ((probabilityBin k i).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hn_ne]
  rw [hsum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hBi : (0 : ℝ) < ((probabilityBin k i).card : ℝ) :=
    Nat.cast_pos.mpr (card_probabilityBin_pos k i)
  rw [mul_comm (t i : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hBi,
    Real.rpow_natCast]

private lemma multinomial_mul_prod_self_pow_le_pow {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), t i ^ t i ≤ n ^ n := by
  have hsum := Finset.sum_pow_eq_sum_piAntidiag Finset.univ t n
  simp only [isCompositionType_iff.mp ht, Nat.cast_id] at hsum
  rw [hsum]
  exact Finset.single_le_sum
    (f := fun x ↦ Nat.multinomial Finset.univ x * ∏ i : Fin (k + 1), t i ^ x i)
    (fun _ _ ↦ Nat.zero_le _) (by rw [← compositionTypes_def, mem_compositionTypes]; exact ht)

private lemma isCompositionType_update_sub_one' {k n : ℕ} {u : Fin (k + 1) → ℕ}
    (hu : IsCompositionType k (n + 1) u) {m : Fin (k + 1)} (hm : 0 < u m) :
    IsCompositionType k n (Function.update u m (u m - 1)) := by
  rw [isCompositionType_iff] at hu ⊢
  have hsum := Finset.add_sum_erase Finset.univ (Function.update u m (u m - 1)) (Finset.mem_univ m)
  have hsum_u := Finset.add_sum_erase Finset.univ u (Finset.mem_univ m)
  have herase :
      ∑ j ∈ Finset.univ.erase m, Function.update u m (u m - 1) j =
        ∑ j ∈ Finset.univ.erase m, u j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [← hsum, Function.update_self, herase]
  omega

private lemma prod_fact_mul_multinomial_mul_prod_pow_update_sub_one {k n : ℕ} (t : Fin (k + 1) → ℕ)
    {u : Fin (k + 1) → ℕ} (hu : IsCompositionType k (n + 1) u) {m : Fin (k + 1)} (hm : 0 < u m) :
    (∏ j : Fin (k + 1), (u j)!) * t m *
        (Nat.multinomial Finset.univ (Function.update u m (u m - 1)) *
          ∏ i : Fin (k + 1), t i ^ Function.update u m (u m - 1) i) =
      u m * (n ! * ∏ i : Fin (k + 1), t i ^ u i) := by
  have h1 :
      ∏ j : Fin (k + 1), (u j)! =
        u m * ∏ j : Fin (k + 1), (Function.update u m (u m - 1) j)! := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (u j)!) (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update u m (u m - 1) j)!)
        (Finset.mem_univ m), Function.update_self]
    have herase :
        ∏ j ∈ Finset.univ.erase m, (Function.update u m (u m - 1) j)! =
          ∏ j ∈ Finset.univ.erase m, (u j)! :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, ← mul_assoc, Nat.mul_factorial_pred hm.ne']
  have h2 :
      (∏ i : Fin (k + 1), t i ^ Function.update u m (u m - 1) i) * t m =
        ∏ i : Fin (k + 1), t i ^ u i := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ t i ^ Function.update u m (u m - 1) i)
        (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ t i ^ u i) (Finset.mem_univ m),
      Function.update_self]
    have herase :
        ∏ i ∈ Finset.univ.erase m, t i ^ Function.update u m (u m - 1) i =
          ∏ i ∈ Finset.univ.erase m, t i ^ u i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hm]
  have h3 := Nat.multinomial_spec Finset.univ (Function.update u m (u m - 1))
  rw [isCompositionType_update_sub_one' hu hm] at h3
  calc
    (∏ j : Fin (k + 1), (u j)!) * t m *
        (Nat.multinomial Finset.univ (Function.update u m (u m - 1)) *
          ∏ i : Fin (k + 1), t i ^ Function.update u m (u m - 1) i)
      = ((∏ j : Fin (k + 1), (u j)!) *
            Nat.multinomial Finset.univ (Function.update u m (u m - 1))) *
          ((∏ i : Fin (k + 1), t i ^ Function.update u m (u m - 1) i) * t m) := by ring
    _ = (u m * ((∏ j : Fin (k + 1), (Function.update u m (u m - 1) j)!) *
            Nat.multinomial Finset.univ (Function.update u m (u m - 1)))) *
          (∏ i : Fin (k + 1), t i ^ u i) := by rw [h1, mul_assoc (u m), h2]
    _ = u m * (n ! * ∏ i : Fin (k + 1), t i ^ u i) := by rw [h3, mul_assoc]

private lemma multinomial_mul_prod_pow_le_self_aux {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    ∀ (d : ℕ) (s : Fin (k + 1) → ℕ), IsCompositionType k n s →
      ∑ i : Fin (k + 1), (t i - s i) = d →
      Nat.multinomial Finset.univ s * ∏ i : Fin (k + 1), t i ^ s i ≤
        Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), t i ^ t i := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s hs hd
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [Finset.sum_eq_zero_iff] at hd
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), t i ≤ s i := fun i hi ↦ by
        have := hd i hi; omega
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), t i = s i := by
        rw [← Finset.sum_eq_sum_iff_of_le hle, ht, hs]
      rw [show s = t from funext fun i ↦ (heq i (Finset.mem_univ i)).symm]
    · have hex_i : ∃ i₀ ∈ (Finset.univ : Finset (Fin (k + 1))), 0 < t i₀ - s i₀ := by
        by_contra! hall
        have := Finset.sum_eq_zero fun i hi ↦ Nat.le_zero.mp (hall i hi)
        omega
      obtain ⟨i₀, _, hi₀_sub⟩ := hex_i
      have hi₀ : s i₀ < t i₀ := by omega
      have hex_j : ∃ j₀ ∈ (Finset.univ : Finset (Fin (k + 1))), t j₀ < s j₀ := by
        by_contra! hall
        have hlt := Finset.sum_lt_sum hall ⟨i₀, Finset.mem_univ i₀, hi₀⟩
        rw [hs, ht] at hlt
        exact lt_irrefl n hlt
      obtain ⟨j₀, _, hj₀⟩ := hex_j
      have hij : i₀ ≠ j₀ := by rintro rfl; omega
      rcases Nat.eq_zero_or_pos (t j₀) with htj0 | htj_pos
      · have hsj_pos : 0 < s j₀ := by omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [htj0, zero_pow hsj_pos.ne']),
          mul_zero]
        exact Nat.zero_le _
      · have hti_pos : 0 < t i₀ := by omega
        have hsj_pos : 0 < s j₀ := by omega
        let u : Fin (k + 1) → ℕ := Function.update s i₀ (s i₀ + 1)
        have hui₀ : u i₀ = s i₀ + 1 := Function.update_self i₀ (s i₀ + 1) s
        have huj₀ : u j₀ = s j₀ := Function.update_of_ne hij.symm (s i₀ + 1) s
        have hu_sum : IsCompositionType k (n + 1) u := by
          rw [isCompositionType_iff]
          have hsum := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₀)
          have hsum_s := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)
          have herase : ∑ j ∈ Finset.univ.erase i₀, u j = ∑ j ∈ Finset.univ.erase i₀, s j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp only [u, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hs' : ∑ i : Fin (k + 1), s i = n := hs
          rw [← hsum, hui₀, herase]; omega
        have hui₀_pos : 0 < u i₀ := by omega
        have huj₀_pos : 0 < u j₀ := by omega
        have hu_sub_i₀ : Function.update u i₀ (u i₀ - 1) = s := by
          funext m; by_cases hm : m = i₀ <;> simp [u, hm]
        let s' : Fin (k + 1) → ℕ := Function.update u j₀ (u j₀ - 1)
        have hs' : IsCompositionType k n s' := isCompositionType_update_sub_one' hu_sum huj₀_pos
        have hd' : ∑ i : Fin (k + 1), (t i - s' i) = d - 1 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ t i - s' i) (Finset.mem_univ i₀)
          have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ t i - s i) (Finset.mem_univ i₀)
          have herase :
              ∑ m ∈ Finset.univ.erase i₀, (t m - s' m) =
                ∑ m ∈ Finset.univ.erase i₀, (t m - s m) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmi : m ≠ i₀ := Finset.ne_of_mem_erase hm
            by_cases hmj : m = j₀
            · subst hmj; simp only [s', Function.update_self, huj₀]; omega
            · simp only [s', u, Function.update_of_ne hmj, Function.update_of_ne hmi]
          have hs'i₀ : s' i₀ = s i₀ + 1 := by simp only [s', Function.update_of_ne hij, hui₀]
          rw [← h1, hs'i₀, herase]; omega
        have hstep :
            Nat.multinomial Finset.univ s * ∏ i : Fin (k + 1), t i ^ s i ≤
              Nat.multinomial Finset.univ s' * ∏ i : Fin (k + 1), t i ^ s' i := by
          have hEq1 := prod_fact_mul_multinomial_mul_prod_pow_update_sub_one t hu_sum hui₀_pos
          rw [hu_sub_i₀, hui₀] at hEq1
          have hEq2 := prod_fact_mul_multinomial_mul_prod_pow_update_sub_one t hu_sum huj₀_pos
          change (∏ j : Fin (k + 1), (u j)!) * t j₀ *
              (Nat.multinomial Finset.univ s' * ∏ i : Fin (k + 1), t i ^ s' i) =
            u j₀ * (n ! * ∏ i : Fin (k + 1), t i ^ u i) at hEq2
          rw [huj₀] at hEq2
          have hF_pos : 0 < (∏ j : Fin (k + 1), (u j)!) * t i₀ * t j₀ :=
            Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (u j)) hti_pos)
              htj_pos
          apply Nat.le_of_mul_le_mul_left _ hF_pos
          calc
            (∏ j : Fin (k + 1), (u j)!) * t i₀ * t j₀ *
                (Nat.multinomial Finset.univ s * ∏ i : Fin (k + 1), t i ^ s i)
              = t j₀ * ((∏ j : Fin (k + 1), (u j)!) * t i₀ *
                  (Nat.multinomial Finset.univ s * ∏ i : Fin (k + 1), t i ^ s i)) := by ring
            _ = ((s i₀ + 1) * t j₀) * (n ! * ∏ i : Fin (k + 1), t i ^ u i) := by rw [hEq1]; ring
            _ ≤ (t i₀ * s j₀) * (n ! * ∏ i : Fin (k + 1), t i ^ u i) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul hi₀ (Nat.le_of_lt hj₀))
            _ = t i₀ * ((∏ j : Fin (k + 1), (u j)!) * t j₀ *
                  (Nat.multinomial Finset.univ s' * ∏ i : Fin (k + 1), t i ^ s' i)) := by
                  rw [mul_assoc (t i₀), ← hEq2]
            _ = (∏ j : Fin (k + 1), (u j)!) * t i₀ * t j₀ *
                  (Nat.multinomial Finset.univ s' * ∏ i : Fin (k + 1), t i ^ s' i) := by ring
        exact hstep.trans (ih (d - 1) (Nat.sub_lt hd_pos Nat.one_pos) s' hs' hd')

private lemma pow_le_card_compositionTypes_mul_multinomial_mul_prod {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    n ^ n ≤ (n + 1) ^ (k + 1) * (Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), t i ^ t i) := by
  have hsum := Finset.sum_pow_eq_sum_piAntidiag Finset.univ t n
  simp only [isCompositionType_iff.mp ht, ← compositionTypes_def, Nat.cast_id] at hsum
  calc
    n ^ n = ∑ s ∈ compositionTypes k n,
        Nat.multinomial Finset.univ s * ∏ i : Fin (k + 1), t i ^ s i := hsum
    _ ≤ ∑ _s ∈ compositionTypes k n,
          (Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), t i ^ t i) :=
        Finset.sum_le_sum fun s hs ↦
          multinomial_mul_prod_pow_le_self_aux ht _ s (mem_compositionTypes.mp hs) rfl
    _ = (compositionTypes k n).card *
          (Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), t i ^ t i) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1) ^ (k + 1) *
          (Nat.multinomial Finset.univ t * ∏ i : Fin (k + 1), t i ^ t i) :=
        Nat.mul_le_mul_right _ (card_compositionTypes_le k n)

/-- **Cover & Thomas Theorem 11.1.3 (Multinomial Upper Bound)**: for $n > 0$ and a valid
length-$n$ composition type $\mathbf{t}$,
$\frac{n!}{\prod_{i=0}^k t_i!} \le 2^{n H(\mathbf{p}_{\mathbf{t}})}$. -/
theorem multinomial_le_two_rpow_binEntropy {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    ((n.factorial / ∏ i : Fin (k + 1), (t i).factorial : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropy (empiricalBinDist n t)) := by
  have hnat := multinomial_mul_prod_self_pow_le_pow ht
  rw [Nat.multinomial, ht] at hnat
  rw [two_rpow_mul_binEntropy_empiricalBinDist hn ht, le_div_iff₀ (prod_self_pow_pos t)]
  exact_mod_cast hnat

/-- **Cover & Thomas Theorem 11.1.3 (Multinomial Lower Bound)**: for $n > 0$ and a valid
length-$n$ composition type $\mathbf{t}$,
$\frac{1}{(n + 1)^{k + 1}} 2^{n H(\mathbf{p}_{\mathbf{t}})} \le
\frac{n!}{\prod_{i=0}^k t_i!}$. -/
theorem two_rpow_binEntropy_div_le_multinomial {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    (2 : ℝ) ^ ((n : ℝ) * binEntropy (empiricalBinDist n t)) / ((n + 1 : ℝ) ^ (k + 1)) ≤
      ((n.factorial / ∏ i : Fin (k + 1), (t i).factorial : ℕ) : ℝ) := by
  have hnat := pow_le_card_compositionTypes_mul_multinomial_mul_prod ht
  rw [Nat.multinomial, ht] at hnat
  have hreal : (n : ℝ) ^ n ≤ ((n + 1 : ℝ) ^ (k + 1)) *
      (((n.factorial / ∏ i : Fin (k + 1), (t i).factorial : ℕ) : ℝ) *
        ∏ i : Fin (k + 1), (t i : ℝ) ^ t i) := by exact_mod_cast hnat
  rw [two_rpow_mul_binEntropy_empiricalBinDist hn ht,
    div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ) ^ (k + 1)),
    div_le_iff₀ (prod_self_pow_pos t)]
  linarith

/-- **Type-Class Cardinality Upper Bound (Appendix A)**:
$|\mathcal{T}_{\mathbf{t}}| \le 2^{n F(\mathbf{t})}$ for $n > 0$ and valid $\mathbf{t}$. -/
theorem card_typeClass_le_two_rpow {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    ((typeClass (n := n) t).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * typeRateObjective k n t) := by
  rw [card_typeClass ht, Nat.cast_mul, Nat.cast_prod, two_rpow_mul_typeRateObjective hn]
  simp only [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (multinomial_le_two_rpow_binEntropy hn ht) (by positivity)

/-- **Type-Class Cardinality Lower Bound (Appendix A)**:
$\frac{1}{(n + 1)^{k + 1}} 2^{n F(\mathbf{t})} \le |\mathcal{T}_{\mathbf{t}}|$ for $n > 0$ and
valid $\mathbf{t}$. -/
theorem two_rpow_div_le_card_typeClass {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    (2 : ℝ) ^ ((n : ℝ) * typeRateObjective k n t) / ((n + 1 : ℝ) ^ (k + 1)) ≤
      ((typeClass (n := n) t).card : ℝ) := by
  rw [card_typeClass ht, Nat.cast_mul, Nat.cast_prod, two_rpow_mul_typeRateObjective hn,
    mul_div_right_comm]
  simp only [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (two_rpow_binEntropy_div_le_multinomial hn ht) (by positivity)

/-- The finite-length maximum allowed type rate
$F^*_n = \max_{\mathbf{t} \in \mathcal{P}_\epsilon} F(\mathbf{t})$ (or $0$ when
$\mathcal{P}_\epsilon = \emptyset$). -/
noncomputable def maxAllowedTypeRate (k n : ℕ) (α β ε : ℝ) : ℝ :=
  if h : (allowedTypeSet k n α β ε).Nonempty then
    (allowedTypeSet k n α β ε).sup' h (typeRateObjective k n)
  else 0

/-- Definitional formula for `maxAllowedTypeRate`. -/
theorem maxAllowedTypeRate_def (k n : ℕ) (α β ε : ℝ) :
    maxAllowedTypeRate k n α β ε =
      if h : (allowedTypeSet k n α β ε).Nonempty then
        (allowedTypeSet k n α β ε).sup' h (typeRateObjective k n)
      else 0 := by rfl

/-- When $\mathcal{P}_\epsilon$ is nonempty, `maxAllowedTypeRate` equals `Finset.sup'` of
`typeRateObjective k n` over `allowedTypeSet k n α β ε`. -/
theorem maxAllowedTypeRate_eq_sup' {k n : ℕ} {α β ε : ℝ}
    (hne : (allowedTypeSet k n α β ε).Nonempty) :
    maxAllowedTypeRate k n α β ε = (allowedTypeSet k n α β ε).sup' hne (typeRateObjective k n) := by
  simp [maxAllowedTypeRate_def, hne]

/-- Every allowed composition type $\mathbf{t} \in \mathcal{P}_\epsilon$ satisfies
$F(\mathbf{t}) \le F^*_n$. -/
theorem typeRateObjective_le_maxAllowedTypeRate {k n : ℕ} {α β ε : ℝ} {t : Fin (k + 1) → ℕ}
    (ht : t ∈ allowedTypeSet k n α β ε) :
    typeRateObjective k n t ≤ maxAllowedTypeRate k n α β ε := by
  rw [maxAllowedTypeRate_eq_sup' ⟨t, ht⟩]
  exact Finset.le_sup' (typeRateObjective k n) ht

/-- When $\mathcal{P}_\epsilon$ is nonempty, there exists an allowed type
$\mathbf{t}^* \in \mathcal{P}_\epsilon$ achieving $F(\mathbf{t}^*) = F^*_n$. -/
theorem exists_mem_allowedTypeSet_eq_maxAllowedTypeRate {k n : ℕ} {α β ε : ℝ}
    (hne : (allowedTypeSet k n α β ε).Nonempty) :
    ∃ t ∈ allowedTypeSet k n α β ε, typeRateObjective k n t = maxAllowedTypeRate k n α β ε := by
  rw [maxAllowedTypeRate_eq_sup' hne]
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup' hne (typeRateObjective k n)
  exact ⟨t, ht, heq.symm⟩

/-- For $n > 0$ and $\mathcal{P}_\epsilon \neq \emptyset$,
$\frac{1}{(n + 1)^{k + 1}} 2^{n F^*_n} \le |\mathcal{V}_{\text{global-GC}}|$. -/
theorem two_rpow_maxAllowedTypeRate_div_le_card_validGlobalGCSeqs {k n : ℕ} {α β ε : ℝ}
    (hn : 0 < n) (hne : (allowedTypeSet k n α β ε).Nonempty) :
    (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) / ((n + 1 : ℝ) ^ (k + 1)) ≤
      ((validGlobalGCSeqs k n α β ε).card : ℝ) := by
  obtain ⟨t, ht_mem, ht_eq⟩ := exists_mem_allowedTypeSet_eq_maxAllowedTypeRate hne
  rw [← ht_eq]
  refine (two_rpow_div_le_card_typeClass hn (mem_allowedTypeSet.mp ht_mem).1).trans ?_
  have hsub : typeClass (n := n) t ⊆ validGlobalGCSeqs k n α β ε := by
    rw [validGlobalGCSeqs_eq_biUnion_typeClass]
    exact Finset.subset_biUnion_of_mem typeClass ht_mem
  exact_mod_cast Finset.card_le_card hsub

/-- For $n > 0$, $|\mathcal{V}_{\text{global-GC}}| \le (n + 1)^{k + 1} 2^{n F^*_n}$. -/
theorem card_validGlobalGCSeqs_le_mul_two_rpow_maxAllowedTypeRate {k n : ℕ} {α β ε : ℝ}
    (hn : 0 < n) :
    ((validGlobalGCSeqs k n α β ε).card : ℝ) ≤
      ((n + 1 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) := by
  rw [validGlobalGCSeqs_eq_biUnion_typeClass,
    Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_typeClass hne), Nat.cast_sum]
  calc
    ∑ t ∈ allowedTypeSet k n α β ε, ((typeClass (n := n) t).card : ℝ)
      ≤ ∑ _t ∈ allowedTypeSet k n α β ε, (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) :=
        Finset.sum_le_sum fun t ht ↦
          (card_typeClass_le_two_rpow hn (mem_allowedTypeSet.mp ht).1).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left
              (typeRateObjective_le_maxAllowedTypeRate ht) (Nat.cast_nonneg n)))
    _ = ((allowedTypeSet k n α β ε).card : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_card
          (allowedTypeSet_subset_compositionTypes k n α β ε)).trans (card_compositionTypes_le k n)

/-- **Theorem 13 Finite-Length Lower Bound (Appendix A)**:
$F^*_n - \frac{(k + 1) \log_2(n + 1)}{n} \le
\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}|$. -/
theorem maxAllowedTypeRate_sub_le {k n : ℕ} {α β ε : ℝ} (hn : 0 < n)
    (hne : (allowedTypeSet k n α β ε).Nonempty) :
    maxAllowedTypeRate k n α β ε - ((k + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ)) / (n : ℝ) ≤
      Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpoly_pos : 0 < (n + 1 : ℝ) ^ (k + 1) := by positivity
  have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hrpow_pos hpoly_pos)
    (two_rpow_maxAllowedTypeRate_div_le_card_validGlobalGCSeqs hn hne)
  rw [Real.logb_div hrpow_pos.ne' hpoly_pos.ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1), Real.logb_pow] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  push_cast at hdiv
  exact hdiv

/-- **Theorem 13 Finite-Length Upper Bound (Appendix A)**:
$\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}| \le
F^*_n + \frac{(k + 1) \log_2(n + 1)}{n}$. -/
theorem logb_card_validGlobalGCSeqs_div_le {k n : ℕ} {α β ε : ℝ} (hn : 0 < n)
    (hne : (allowedTypeSet k n α β ε).Nonempty) :
    Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) ≤
      maxAllowedTypeRate k n α β ε + ((k + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpoly_pos : 0 < (n + 1 : ℝ) ^ (k + 1) := by positivity
  have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * maxAllowedTypeRate k n α β ε) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hcard_pos : 0 < ((validGlobalGCSeqs k n α β ε).card : ℝ) :=
    (div_pos hrpow_pos hpoly_pos).trans_le
      (two_rpow_maxAllowedTypeRate_div_le_card_validGlobalGCSeqs hn hne)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos
    (card_validGlobalGCSeqs_le_mul_two_rpow_maxAllowedTypeRate hn)
  rw [Real.logb_mul hpoly_pos.ne' hrpow_pos.ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
    Real.logb_pow, add_comm] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  push_cast at hdiv
  exact hdiv

/-- **Theorem 13 Finite-Length Sandwich Bound (Appendix A)**:
$\left|\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}| - F^*_n\right| \le
\frac{(k + 1) \log_2(n + 1)}{n}$. -/
theorem abs_logb_card_validGlobalGCSeqs_div_sub_maxAllowedTypeRate_le {k n : ℕ} {α β ε : ℝ}
    (hn : 0 < n) (hne : (allowedTypeSet k n α β ε).Nonempty) :
    |Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) -
        maxAllowedTypeRate k n α β ε| ≤
      ((k + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ)) / (n : ℝ) :=
  abs_sub_le_iff.mpr
    ⟨by linarith [logb_card_validGlobalGCSeqs_div_le hn hne],
     by linarith [maxAllowedTypeRate_sub_le hn hne]⟩

/-- The polynomial overhead rate $\frac{(k + 1) \log_2(n + 1)}{n}$ tends to $0$ as
$n \to \infty$. -/
theorem tendsto_poly_logb_div_atTop (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((k + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  have hlog_succ : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlog_succ.const_mul (2 : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      rw [mul_div_assoc', le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 1), div_mul_eq_mul_div,
        div_le_iff₀ hn_pos]
      nlinarith
  have hconst := hlog_div.const_mul ((k + 1 : ℝ) / Real.log 2)
  rw [mul_zero] at hconst
  exact hconst.congr fun n ↦ by rw [Real.logb]; ring

/-- **Theorem 13 (Global Probabilistic GC Capacity, Constrained Capacity Equivalence)**:
whenever $\mathcal{P}_\epsilon$ is eventually nonempty, the global probabilistic GC codebook family
has constrained capacity $C$ if and only if $F^*_n \to C$ as $n \to \infty$. -/
theorem hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate
    {k : ℕ} {α β ε C : ℝ} (hne : ∀ᶠ n in atTop, (allowedTypeSet k n α β ε).Nonempty) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε) C ↔
      Tendsto (fun n : ℕ ↦ maxAllowedTypeRate k n α β ε) atTop (nhds C) := by
  rw [hasConstrainedCapacity_iff]
  have hdiff :
      Tendsto (fun n : ℕ ↦
          Real.logb 2 ((validGlobalGCSeqs k n α β ε).card : ℝ) / (n : ℝ) -
            maxAllowedTypeRate k n α β ε) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_poly_logb_div_atTop k)
    filter_upwards [eventually_gt_atTop 0, hne] with n hn hne_n
    rw [Real.norm_eq_abs]
    exact abs_logb_card_validGlobalGCSeqs_div_sub_maxAllowedTypeRate_le hn hne_n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := h.sub hdiff
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by ring
  · have hadd := h.add hdiff
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring

/-- **Theorem 13 (Global Probabilistic GC Capacity, Summed Multinomial Form)**:
explicit equivalence between Eq. (8)'s summed multinomial-product limit and the limit of
$\max_{\mathbf{t} \in \mathcal{P}_\epsilon} F(\mathbf{t})$. -/
theorem tendsto_global_capacity_iff_tendsto_maxAllowedTypeRate {k : ℕ} {α β ε C : ℝ}
    (hne : ∀ᶠ n in atTop, (allowedTypeSet k n α β ε).Nonempty) :
    Tendsto (fun n : ℕ ↦
        Real.logb 2 (∑ t ∈ allowedTypeSet k n α β ε,
          ((n.factorial / ∏ i : Fin (k + 1), (t i).factorial : ℕ) : ℝ) *
            ∏ i : Fin (k + 1), ((probabilityBin k i).card : ℝ) ^ t i) / (n : ℝ))
      atTop (nhds C) ↔
      Tendsto (fun n : ℕ ↦ maxAllowedTypeRate k n α β ε) atTop (nhds C) := by
  rw [← hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate hne,
    hasConstrainedCapacity_iff]
  exact tendsto_congr fun n ↦ by rw [card_validGlobalGCSeqs]; push_cast; rfl

/-- **Theorem 13 (Global Probabilistic GC Capacity Equality)**:
if $\mathcal{P}_\epsilon$ is eventually nonempty and $F^*_n \to C$, then
$C_{\text{global-GC}}(\epsilon) = C$. -/
theorem globalGCCapacity_eq_lim_maxAllowedTypeRate {k : ℕ} {α β ε C : ℝ}
    (hne : ∀ᶠ n in atTop, (allowedTypeSet k n α β ε).Nonempty)
    (hlim : Tendsto (fun n : ℕ ↦ maxAllowedTypeRate k n α β ε) atTop (nhds C)) :
    globalGCCapacity k α β ε = C :=
  ((hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate hne).mpr
    hlim).globalGCCapacity_eq

end Papers.arxiv_2610_09998
end
