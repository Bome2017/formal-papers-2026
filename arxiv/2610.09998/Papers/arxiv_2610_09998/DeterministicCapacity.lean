module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09998.AsymptoticCapacity

/-!
# Deterministic Global GC Capacity (Appendix B, Corollary 18)

This module formalizes Appendix B (Corollary 18) of H. Bodur, F. Walter, and A. Wachter-Zeh,
*"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`), including the sharp
boundary-attainment repair and an explicit counterexample showing that the literal hypothesis
$\alpha \le \beta$ fails when $0 < \alpha = \beta < 1$:

1. **Mixed symbols and three-bin objective**: `mixedSymbolCount`, `mixedBins`,
   `sum_card_probabilityBin_mixedBins`, `mixedSymbolCount_pos`, `threeTermEntropy`,
   `detGlobalObjective`, `detOptimalBinDist`, `binRateObjective_le_detGlobalObjective`, and
   `binRateObjective_detOptimalBinDist`.
2. **KKT boundary attainment**: `detGlobalObjective_le_boundary`, `detFeasibleRegion`, and
   `sSup_detGlobalObjective_eq_boundary`.
3. **Sharp repair of Corollary 18**: `tendsto_det_global_capacity` (under
   $\alpha < \beta \vee \alpha = 0 \vee \beta = 1$), `tendsto_det_global_capacity_eq_boundary`,
   and `globalGCCapacity_zero_eq_boundary`.
4. **Benchmark $k = 4, \alpha = 0.4, \beta = 0.6$**: `mixedSymbolCount_four`,
   `sSup_detGlobalObjective_four_benchmark`,
   `detGlobalObjective_four_benchmark_lt_unconstrained`, and
   `tendsto_det_global_capacity_four_benchmark`.
5. **Corollary 18 erratum counterexample ($\alpha = \beta = 1/2$)**:
   `allowedTypeSet_zero_empty_of_half_odd`, `validGlobalGCSeqs_zero_empty_of_half_odd`,
   `allowedTypeSet_zero_nonempty_of_half_even`, and `not_hasConstrainedCapacity_det_half`.

## Source correspondence

* Appendix B:
  * Corollary 18 & Eq. (9): `mixedSymbolCount`, `threeTermEntropy`,
    `detGlobalObjective`, `binRateObjective_le_detGlobalObjective`,
    `detGlobalObjective_le_boundary`, `sSup_detGlobalObjective_eq_boundary`,
    `tendsto_det_global_capacity`, `tendsto_det_global_capacity_eq_boundary`,
    `globalGCCapacity_zero_eq_boundary`, `tendsto_det_global_capacity_four_benchmark`.

## Formalization Notes

Corollary 18 (`arxiv.tex:565-579`) states $\alpha \le \beta$ without excluding $0 < \alpha = \beta
< 1$. When $\alpha = \beta = 1/2$, no valid sequence exists for any odd length $n = 2m + 1$
(`validGlobalGCSeqs_zero_empty_of_half_odd`), while even lengths are nonempty
(`allowedTypeSet_zero_nonempty_of_half_even`), so `HasConstrainedCapacity` fails at the claimed
limit (`not_hasConstrainedCapacity_det_half`). The sharp hypothesis is
$\alpha < \beta \vee \alpha = 0 \vee \beta = 1$ (`tendsto_det_global_capacity`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_09998

open Filter
open scoped Nat Topology

/-! ### 1. Mixed Symbols and Three-Bin Deterministic Objective -/

/-- The number of mixed composite symbols $m_k = |\mathcal{A}_k| - 2(k + 1)$ belonging to the
intermediate bins $\mathcal{B}_1, \dots, \mathcal{B}_{k - 1}$. -/
def mixedSymbolCount (k : ℕ) : ℕ := (compositeAlphabet k).card - 2 * (k + 1)

/-- Definitional formula for `mixedSymbolCount`. -/
theorem mixedSymbolCount_def (k : ℕ) :
    mixedSymbolCount k = (compositeAlphabet k).card - 2 * (k + 1) := by rfl

/-- The finite set of intermediate (mixed) probability-bin indices $\{1, \dots, k - 1\}$. -/
def mixedBins (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i : Fin (k + 1) ↦ i ≠ 0 ∧ i ≠ Fin.last k

/-- Definitional formula for `mixedBins`. -/
theorem mixedBins_def (k : ℕ) :
    mixedBins k = Finset.univ.filter fun i : Fin (k + 1) ↦ i ≠ 0 ∧ i ≠ Fin.last k := by rfl

@[simp]
theorem mem_mixedBins {k : ℕ} {i : Fin (k + 1)} : i ∈ mixedBins k ↔ i ≠ 0 ∧ i ≠ Fin.last k := by
  simp [mixedBins_def]

private lemma sum_univ_eq_add_mixedBins {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 0 < k)
    (f : Fin (k + 1) → M) :
    ∑ i : Fin (k + 1), f i = f 0 + f (Fin.last k) + ∑ i ∈ mixedBins k, f i := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; exact hk.ne
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
    ← Finset.add_sum_erase (Finset.univ.erase 0) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    add_assoc]
  congr 2; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp [mixedBins_def, and_comm]

/-- For $k > 0$, the sum of the cardinalities of the intermediate bins
$\mathcal{B}_1, \dots, \mathcal{B}_{k - 1}$ equals $m_k = \mathrm{mixedSymbolCount}(k)$. -/
theorem sum_card_probabilityBin_mixedBins {k : ℕ} (hk : 0 < k) :
    ∑ i ∈ mixedBins k, (probabilityBin k i).card = mixedSymbolCount k := by
  have h := sum_univ_eq_add_mixedBins hk (fun i ↦ (probabilityBin k i).card)
  rw [sum_card_probabilityBin, ← card_compositeAlphabet, card_probabilityBin_zero,
    card_probabilityBin_last] at h
  rw [mixedSymbolCount_def]; omega

/-- For $k \ge 2$, the number of mixed symbols $m_k$ is strictly positive. -/
theorem mixedSymbolCount_pos {k : ℕ} (hk : 2 ≤ k) : 0 < mixedSymbolCount k := by
  rw [← sum_card_probabilityBin_mixedBins (by omega)]
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  have hi₁ : i₁ ∈ mixedBins k := by
    rw [mem_mixedBins]; refine ⟨?_, ?_⟩ <;> { rw [ne_eq, Fin.ext_iff]; dsimp [i₁]; omega }
  exact lt_of_lt_of_le (card_probabilityBin_pos k i₁)
    (Finset.single_le_sum (f := fun i ↦ (probabilityBin k i).card) (fun _ _ ↦ Nat.zero_le _) hi₁)

/-- The three-term base-$2$ Shannon entropy
$H(p_0, p_k, p_m) = -(p_0 \log_2 p_0 + p_k \log_2 p_k + p_m \log_2 p_m)$. -/
noncomputable def threeTermEntropy (p₀ pₖ pₘ : ℝ) : ℝ :=
  - (p₀ * Real.logb 2 p₀ + pₖ * Real.logb 2 pₖ + pₘ * Real.logb 2 pₘ)

/-- Definitional formula for `threeTermEntropy`. -/
theorem threeTermEntropy_def (p₀ pₖ pₘ : ℝ) :
    threeTermEntropy p₀ pₖ pₘ =
      - (p₀ * Real.logb 2 p₀ + pₖ * Real.logb 2 pₖ + pₘ * Real.logb 2 pₘ) := by rfl

/-- The deterministic global GC rate objective
$G(p_0, p_k) = H(p_0, p_k, 1 - p_0 - p_k) + (p_0 + p_k)\log_2(k + 1) + (1 - p_0 - p_k)\log_2 m_k$
from Corollary 18. -/
noncomputable def detGlobalObjective (k : ℕ) (p₀ pₖ : ℝ) : ℝ :=
  threeTermEntropy p₀ pₖ (1 - p₀ - pₖ) + (p₀ + pₖ) * Real.logb 2 (k + 1 : ℝ) +
    (1 - p₀ - pₖ) * Real.logb 2 (mixedSymbolCount k : ℝ)

/-- Definitional formula for `detGlobalObjective`. -/
theorem detGlobalObjective_def (k : ℕ) (p₀ pₖ : ℝ) :
    detGlobalObjective k p₀ pₖ =
      threeTermEntropy p₀ pₖ (1 - p₀ - pₖ) + (p₀ + pₖ) * Real.logb 2 (k + 1 : ℝ) +
        (1 - p₀ - pₖ) * Real.logb 2 (mixedSymbolCount k : ℝ) := by rfl

/-- `detGlobalObjective k` is continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_detGlobalObjective (k : ℕ) :
    Continuous (fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) := by
  have h : (fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) = fun q : ℝ × ℝ ↦
      (Real.negMulLog q.1 + Real.negMulLog q.2 + Real.negMulLog (1 - q.1 - q.2)) / Real.log 2 +
        (q.1 + q.2) * Real.logb 2 (k + 1 : ℝ) +
        (1 - q.1 - q.2) * Real.logb 2 (mixedSymbolCount k : ℝ) := by
    funext q; simp only [detGlobalObjective_def, threeTermEntropy_def, Real.negMulLog, Real.logb]
    ring
  rw [h]; fun_prop

/-- The bin distribution assigning mass $p_0$ to $\mathcal{B}_0$, mass $p_k$ to $\mathcal{B}_k$,
and distributing the remaining mass $1 - p_0 - p_k$ uniformly over all $m_k$ mixed symbols in
$\mathcal{B}_1, \dots, \mathcal{B}_{k - 1}$. -/
noncomputable def detOptimalBinDist (k : ℕ) (p₀ pₖ : ℝ) (i : Fin (k + 1)) : ℝ :=
  if i = 0 then p₀
  else if i = Fin.last k then pₖ
  else (1 - p₀ - pₖ) * ((probabilityBin k i).card : ℝ) / (mixedSymbolCount k : ℝ)

/-- Definitional formula for `detOptimalBinDist`. -/
theorem detOptimalBinDist_def (k : ℕ) (p₀ pₖ : ℝ) (i : Fin (k + 1)) :
    detOptimalBinDist k p₀ pₖ i =
      if i = 0 then p₀
      else if i = Fin.last k then pₖ
      else (1 - p₀ - pₖ) * ((probabilityBin k i).card : ℝ) / (mixedSymbolCount k : ℝ) := by rfl

/-- For $k \ge 2$ and $p_0, p_k \ge 0$ with $p_0 + p_k \le 1$, `detOptimalBinDist k p₀ pₖ` is a
valid bin probability distribution. -/
theorem isBinDistribution_detOptimalBinDist {k : ℕ} (hk : 2 ≤ k) {p₀ pₖ : ℝ} (hp₀ : 0 ≤ p₀)
    (hpₖ : 0 ≤ pₖ) (hsum : p₀ + pₖ ≤ 1) :
    IsBinDistribution k (detOptimalBinDist k p₀ pₖ) := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  have hmk_pos : (0 : ℝ) < (mixedSymbolCount k : ℝ) := Nat.cast_pos.mpr (mixedSymbolCount_pos hk)
  rw [isBinDistribution_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [detOptimalBinDist_def]; split_ifs
    · exact hp₀
    · exact hpₖ
    · exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hmk_pos.le
  · rw [sum_univ_eq_add_mixedBins (by omega)]
    have h0 : detOptimalBinDist k p₀ pₖ 0 = p₀ := by simp [detOptimalBinDist_def]
    have hlast : detOptimalBinDist k p₀ pₖ (Fin.last k) = pₖ := by
      simp [detOptimalBinDist_def, hne.symm]
    have hmix : ∑ i ∈ mixedBins k, detOptimalBinDist k p₀ pₖ i = 1 - p₀ - pₖ := by
      calc
        ∑ i ∈ mixedBins k, detOptimalBinDist k p₀ pₖ i
          = ∑ i ∈ mixedBins k,
              (1 - p₀ - pₖ) * ((probabilityBin k i).card : ℝ) / (mixedSymbolCount k : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [mem_mixedBins] at hi; simp [detOptimalBinDist_def, hi.1, hi.2]
        _ = 1 - p₀ - pₖ := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
            have hsum_mix :
                (∑ i ∈ mixedBins k, ((probabilityBin k i).card : ℝ)) = (mixedSymbolCount k : ℝ) :=
              by exact_mod_cast sum_card_probabilityBin_mixedBins (by omega)
            rw [hsum_mix, mul_div_cancel_right₀ _ hmk_pos.ne']
    rw [h0, hlast, hmix]; ring

private lemma binRateObjective_detGlobalObjective_aux {k : ℕ} (hk : 2 ≤ k)
    {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    binRateObjective k p ≤ detGlobalObjective k (p 0) (p (Fin.last k)) ∧
      ((∀ i ∈ mixedBins k, p i = (1 - p 0 - p (Fin.last k)) *
        ((probabilityBin k i).card : ℝ) / (mixedSymbolCount k : ℝ)) →
        binRateObjective k p = detGlobalObjective k (p 0) (p (Fin.last k))) := by
  have hk_pos : 0 < k := by omega
  have hmk_pos : (0 : ℝ) < (mixedSymbolCount k : ℝ) := Nat.cast_pos.mpr (mixedSymbolCount_pos hk)
  have hpm_eq : ∑ i ∈ mixedBins k, p i = 1 - p 0 - p (Fin.last k) := by
    have h := sum_univ_eq_add_mixedBins hk_pos p; rw [hp.sum_eq_one] at h; linarith
  have hpm_nonneg : 0 ≤ 1 - p 0 - p (Fin.last k) := by
    rw [← hpm_eq]; exact Finset.sum_nonneg fun i _ ↦ hp.nonneg i
  let A : ℝ := ∑ i ∈ mixedBins k,
    (- (p i * Real.logb 2 (p i)) + p i * Real.logb 2 ((probabilityBin k i).card : ℝ))
  let B : ℝ := - ((1 - p 0 - p (Fin.last k)) * Real.logb 2 (1 - p 0 - p (Fin.last k))) +
    (1 - p 0 - p (Fin.last k)) * Real.logb 2 (mixedSymbolCount k : ℝ)
  have hbase : binRateObjective k p - detGlobalObjective k (p 0) (p (Fin.last k)) = A - B := by
    rw [binRateObjective_def, binEntropy_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      sum_univ_eq_add_mixedBins hk_pos, card_probabilityBin_zero, card_probabilityBin_last,
      Nat.cast_add, Nat.cast_one, detGlobalObjective_def, threeTermEntropy_def]
    dsimp [A, B]; ring
  rcases eq_or_lt_of_le hpm_nonneg with hpm0 | hpm_pos
  · have hzero : ∀ i ∈ mixedBins k, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hp.nonneg i).mp (hpm_eq.trans hpm0.symm)
    have hA0 : A = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
    have hB0 : B = 0 := by dsimp [B]; rw [← hpm0]; simp
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · let q : Fin (k + 1) → ℝ := fun i ↦ (1 - p 0 - p (Fin.last k)) *
      ((probabilityBin k i).card : ℝ) / (mixedSymbolCount k : ℝ)
    have hq_pos : ∀ i : Fin (k + 1), 0 < q i := fun i ↦
      div_pos (mul_pos hpm_pos (Nat.cast_pos.mpr (card_probabilityBin_pos k i))) hmk_pos
    have hq_sum : ∑ i ∈ mixedBins k, q i = 1 - p 0 - p (Fin.last k) := by
      dsimp [q]; rw [← Finset.sum_div, ← Finset.mul_sum]
      have hsum_mix :
          (∑ i ∈ mixedBins k, ((probabilityBin k i).card : ℝ)) = (mixedSymbolCount k : ℝ) := by
        exact_mod_cast sum_card_probabilityBin_mixedBins hk_pos
      rw [hsum_mix, mul_div_cancel_right₀ _ hmk_pos.ne']
    have hdiff : A - B =
        (∑ i ∈ mixedBins k, (- (p i * Real.log (p i)) + p i * Real.log (q i))) / Real.log 2 := by
      have hB : B = ∑ i ∈ mixedBins k, p i * (- Real.logb 2 (1 - p 0 - p (Fin.last k)) +
          Real.logb 2 (mixedSymbolCount k : ℝ)) := by dsimp [B]; rw [← Finset.sum_mul, hpm_eq]; ring
      dsimp [A]; rw [hB, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hBi : (0 : ℝ) < ((probabilityBin k i).card : ℝ) :=
        Nat.cast_pos.mpr (card_probabilityBin_pos k i)
      dsimp [q]
      rw [Real.log_div (mul_pos hpm_pos hBi).ne' hmk_pos.ne', Real.log_mul hpm_pos.ne' hBi.ne',
        Real.logb, Real.logb, Real.logb, Real.logb]
      ring
    refine ⟨?_, fun hpq ↦ ?_⟩
    · rw [← sub_nonpos, hbase, hdiff]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.log_pos one_lt_two).le
      calc
        ∑ i ∈ mixedBins k, (- (p i * Real.log (p i)) + p i * Real.log (q i))
          ≤ ∑ i ∈ mixedBins k, (q i - p i) :=
              Finset.sum_le_sum fun i _ ↦ neg_mul_log_add_mul_log_le_sub (hp.nonneg i) (hq_pos i)
        _ = 0 := by rw [Finset.sum_sub_distrib, hq_sum, hpm_eq, sub_self]
    · rw [← sub_eq_zero, hbase, hdiff,
        Finset.sum_eq_zero fun i hi ↦ by dsimp [q]; rw [hpq i hi]; ring, zero_div]

/-- **Maximization over Mixed Bins (Proof of Corollary 18)**:
for $k \ge 2$ and any valid bin distribution $\mathbf{p}$,
$F(\mathbf{p}) \le G(p_0, p_k)$. -/
theorem binRateObjective_le_detGlobalObjective {k : ℕ} (hk : 2 ≤ k) {p : Fin (k + 1) → ℝ}
    (hp : IsBinDistribution k p) :
    binRateObjective k p ≤ detGlobalObjective k (p 0) (p (Fin.last k)) :=
  (binRateObjective_detGlobalObjective_aux hk hp).1

/-- Evaluating `binRateObjective k` on `detOptimalBinDist k p₀ pₖ` yields
`detGlobalObjective k p₀ pₖ`. -/
theorem binRateObjective_detOptimalBinDist {k : ℕ} (hk : 2 ≤ k) {p₀ pₖ : ℝ} (hp₀ : 0 ≤ p₀)
    (hpₖ : 0 ≤ pₖ) (hsum : p₀ + pₖ ≤ 1) :
    binRateObjective k (detOptimalBinDist k p₀ pₖ) = detGlobalObjective k p₀ pₖ := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  have h0 : detOptimalBinDist k p₀ pₖ 0 = p₀ := by simp [detOptimalBinDist_def]
  have hlast : detOptimalBinDist k p₀ pₖ (Fin.last k) = pₖ := by
    simp [detOptimalBinDist_def, hne.symm]
  have h := (binRateObjective_detGlobalObjective_aux hk
    (isBinDistribution_detOptimalBinDist hk hp₀ hpₖ hsum)).2 fun i hi ↦ by
    rw [mem_mixedBins] at hi; rw [h0, hlast]; simp [detOptimalBinDist_def, hi.1, hi.2]
  rwa [h0, hlast] at h

/-! ### 2. KKT Boundary Attainment and Sharp Repair of Corollary 18 -/

/-- **Corollary 18 (Boundary Attainment of Deterministic Global GC Objective)**:
under the KKT per-symbol probability conditions
$\frac{\beta - \alpha}{m_k} \le \frac{\alpha}{k + 1}$ and
$\frac{\beta - \alpha}{m_k} \le \frac{1 - \beta}{k + 1}$, every feasible pair
$(p_0, p_k)$ with $p_0 \ge 1 - \beta$, $p_k \ge \alpha$, and $p_0 + p_k \le 1$ satisfies
$G(p_0, p_k) \le G(1 - \beta, \alpha)$. -/
theorem detGlobalObjective_le_boundary {k : ℕ} (hk : 2 ≤ k) {α β p₀ pₖ : ℝ} (hαβ : α ≤ β)
    (hKKT_α : (β - α) / (mixedSymbolCount k : ℝ) ≤ α / (k + 1 : ℝ))
    (hKKT_β : (β - α) / (mixedSymbolCount k : ℝ) ≤ (1 - β) / (k + 1 : ℝ))
    (hp₀ : 1 - β ≤ p₀) (hpₖ : α ≤ pₖ) (hsum : p₀ + pₖ ≤ 1) :
    detGlobalObjective k p₀ pₖ ≤ detGlobalObjective k (1 - β) α := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · rw [show p₀ = 1 - α by linarith, show pₖ = α by linarith]
  · have hmk_pos : (0 : ℝ) < (mixedSymbolCount k : ℝ) := Nat.cast_pos.mpr (mixedSymbolCount_pos hk)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hqₘ_pos : 0 < β - α := by linarith
    have hqₖ_pos : 0 < α :=
      (div_pos_iff_of_pos_right hk1_pos).mp ((div_pos hqₘ_pos hmk_pos).trans_le hKKT_α)
    have hq₀_pos : 0 < 1 - β :=
      (div_pos_iff_of_pos_right hk1_pos).mp ((div_pos hqₘ_pos hmk_pos).trans_le hKKT_β)
    have hkl₀ := neg_mul_log_add_mul_log_le_sub (hq₀_pos.le.trans hp₀) hq₀_pos
    have hklₖ := neg_mul_log_add_mul_log_le_sub (hqₖ_pos.le.trans hpₖ) hqₖ_pos
    have hklₘ := neg_mul_log_add_mul_log_le_sub (by linarith : 0 ≤ 1 - p₀ - pₖ) hqₘ_pos
    have hkl_div := div_nonpos_of_nonpos_of_nonneg (by linarith :
      (- (p₀ * Real.log p₀) + p₀ * Real.log (1 - β)) +
        (- (pₖ * Real.log pₖ) + pₖ * Real.log α) +
        (- ((1 - p₀ - pₖ) * Real.log (1 - p₀ - pₖ)) + (1 - p₀ - pₖ) * Real.log (β - α)) ≤ 0)
      (Real.log_pos one_lt_two).le
    have hlog_β : Real.log ((β - α) / (mixedSymbolCount k : ℝ)) ≤
        Real.log ((1 - β) / (k + 1 : ℝ)) :=
      Real.log_le_log (div_pos hqₘ_pos hmk_pos) hKKT_β
    have hlog_α : Real.log ((β - α) / (mixedSymbolCount k : ℝ)) ≤ Real.log (α / (k + 1 : ℝ)) :=
      Real.log_le_log (div_pos hqₘ_pos hmk_pos) hKKT_α
    rw [Real.log_div hqₘ_pos.ne' hmk_pos.ne', Real.log_div hq₀_pos.ne' hk1_pos.ne'] at hlog_β
    rw [Real.log_div hqₘ_pos.ne' hmk_pos.ne', Real.log_div hqₖ_pos.ne' hk1_pos.ne'] at hlog_α
    have hterm_β : (p₀ - (1 - β)) * ((Real.log (β - α) - Real.log (mixedSymbolCount k : ℝ)) -
        (Real.log (1 - β) - Real.log (k + 1 : ℝ))) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (Real.log_pos one_lt_two).le
    have hterm_α : (pₖ - α) * ((Real.log (β - α) - Real.log (mixedSymbolCount k : ℝ)) -
        (Real.log α - Real.log (k + 1 : ℝ))) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (Real.log_pos one_lt_two).le
    have hident : detGlobalObjective k p₀ pₖ - detGlobalObjective k (1 - β) α =
        ((- (p₀ * Real.log p₀) + p₀ * Real.log (1 - β)) +
          (- (pₖ * Real.log pₖ) + pₖ * Real.log α) +
          (- ((1 - p₀ - pₖ) * Real.log (1 - p₀ - pₖ)) +
            (1 - p₀ - pₖ) * Real.log (β - α))) / Real.log 2 +
        (p₀ - (1 - β)) * ((Real.log (β - α) - Real.log (mixedSymbolCount k : ℝ)) -
          (Real.log (1 - β) - Real.log (k + 1 : ℝ))) / Real.log 2 +
        (pₖ - α) * ((Real.log (β - α) - Real.log (mixedSymbolCount k : ℝ)) -
          (Real.log α - Real.log (k + 1 : ℝ))) / Real.log 2 := by
      simp only [detGlobalObjective_def, threeTermEntropy_def, Real.logb,
        show 1 - (1 - β) - α = β - α by ring]
      ring
    linarith

/-- The feasible triangle $\{(p_0, p_k) : p_0 \ge 1 - \beta,\, p_k \ge \alpha,\,
p_0 + p_k \le 1\}$ for the deterministic global GC optimization in Corollary 18. -/
def detFeasibleRegion (α β : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 1 - β ≤ q.1 ∧ α ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Definitional expansion of `detFeasibleRegion`. -/
theorem detFeasibleRegion_def (α β : ℝ) :
    detFeasibleRegion α β = {q : ℝ × ℝ | 1 - β ≤ q.1 ∧ α ≤ q.2 ∧ q.1 + q.2 ≤ 1} := by rfl

@[simp]
theorem mem_detFeasibleRegion {α β : ℝ} {q : ℝ × ℝ} :
    q ∈ detFeasibleRegion α β ↔ 1 - β ≤ q.1 ∧ α ≤ q.2 ∧ q.1 + q.2 ≤ 1 := by rfl

private lemma isCompact_detFeasibleRegion {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) :
    IsCompact (detFeasibleRegion α β) := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · rw [detFeasibleRegion_def]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨p₀, pₖ⟩ ⟨hp₀, hpₖ, hsum⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma detFeasibleRegion_nonempty {α β : ℝ} (hαβ : α ≤ β) :
    (detFeasibleRegion α β).Nonempty :=
  ⟨(1 - β, α), ⟨le_rfl, le_rfl, by linarith⟩⟩

/-- **Corollary 18 (Boundary Supremum Formula)**:
when $k \ge 2$, $0 \le \alpha \le \beta \le 1$, and the KKT conditions
$\frac{\beta - \alpha}{m_k} \le \frac{\alpha}{k + 1}$ and
$\frac{\beta - \alpha}{m_k} \le \frac{1 - \beta}{k + 1}$ hold, the supremum of $G(p_0, p_k)$ over
the feasible triangle is attained at $(1 - \beta, \alpha)$. -/
theorem sSup_detGlobalObjective_eq_boundary {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hKKT_α : (β - α) / (mixedSymbolCount k : ℝ) ≤ α / (k + 1 : ℝ))
    (hKKT_β : (β - α) / (mixedSymbolCount k : ℝ) ≤ (1 - β) / (k + 1 : ℝ)) :
    sSup ((fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) ''
        {q : ℝ × ℝ | 1 - β ≤ q.1 ∧ α ≤ q.2 ∧ q.1 + q.2 ≤ 1}) =
      detGlobalObjective k (1 - β) α := by
  have hmem : ((1 - β, α) : ℝ × ℝ) ∈ detFeasibleRegion α β := ⟨le_rfl, le_rfl, by linarith⟩
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_image_of_mem _ hmem⟩ ?_
    rintro _ ⟨⟨p₀, pₖ⟩, ⟨hp₀, hpₖ, hsum⟩, rfl⟩
    exact detGlobalObjective_le_boundary hk hαβ hKKT_α hKKT_β hp₀ hpₖ hsum
  · exact le_csSup ((isCompact_detFeasibleRegion hα hβ).image
      (continuous_detGlobalObjective k)).bddAbove
      (Set.mem_image_of_mem (fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) hmem)

private lemma eq_pointMassType_of_ge {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) {i₀ : Fin (k + 1)} (hge : n ≤ t i₀) :
    t = fun i ↦ if i = i₀ then n else 0 := by
  have hsum := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)
  rw [isCompositionType_iff.mp ht] at hsum
  have hti₀ : t i₀ = n := by omega
  have herase : ∑ j ∈ Finset.univ.erase i₀, t j = 0 := by omega
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [hti₀]
  · simp only [hi, ↓reduceIte]
    exact (Finset.sum_eq_zero_iff.mp herase) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

private lemma typeRateObjective_pointMassType {k n : ℕ} (hn : 0 < n) (i₀ : Fin (k + 1)) :
    typeRateObjective k n (fun i ↦ if i = i₀ then n else 0) =
      Real.logb 2 ((probabilityBin k i₀).card : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hemp : ∀ i : Fin (k + 1),
      empiricalBinDist n (fun j ↦ if j = i₀ then n else 0) i = if i = i₀ then 1 else 0 := by
    intro i; rw [empiricalBinDist_def]; split_ifs <;> simp [hn_ne]
  rw [typeRateObjective_def, binRateObjective_def, binEntropy_def]
  have hent : ∑ i : Fin (k + 1),
      empiricalBinDist n (fun j ↦ if j = i₀ then n else 0) i *
        Real.logb 2 (empiricalBinDist n (fun j ↦ if j = i₀ then n else 0) i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hemp i]; split_ifs <;> simp
  have hlin : ∑ i : Fin (k + 1),
      empiricalBinDist n (fun j ↦ if j = i₀ then n else 0) i *
        Real.logb 2 ((probabilityBin k i).card : ℝ) =
      Real.logb 2 ((probabilityBin k i₀).card : ℝ) := by
    simp_rw [hemp]; simp
  rw [hent, neg_zero, zero_add, hlin]

private lemma tendsto_det_global_capacity_zero_zero {k : ℕ} (hk : 0 < k) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n 0 0 0)
      (sSup ((fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) ''
        {q : ℝ × ℝ | 1 - (0 : ℝ) ≤ q.1 ∧ (0 : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ 1})) := by
  have hset : {q : ℝ × ℝ | 1 - (0 : ℝ) ≤ q.1 ∧ (0 : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ 1} = {(1, 0)} := by
    ext ⟨p₀, pₖ⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  have hG : detGlobalObjective k 1 0 = Real.logb 2 (k + 1 : ℝ) := by
    simp [detGlobalObjective_def, threeTermEntropy_def]
  rw [hset, Set.image_singleton, csSup_singleton, hG]
  have hall : ∀ n : ℕ, allowedTypeSet k n 0 0 0 = {fun i ↦ if i = 0 then n else 0} := by
    intro n; ext t; simp only [Finset.mem_singleton]
    constructor
    · intro ht
      have hcomp : IsCompositionType k n t := (mem_allowedTypeSet.mp ht).1
      have hdet := (mem_allowedTypeSet_zero_iff hk 0 0 (mem_compositionTypes.mpr hcomp)).mp ht
      have hle : n ≤ t 0 := by exact_mod_cast (by linarith [hdet.2] : (n : ℝ) ≤ (t 0 : ℝ))
      exact eq_pointMassType_of_ge hcomp hle
    · rintro rfl
      have hcomp : IsCompositionType k n (fun i ↦ if i = 0 then n else 0) := by
        rw [isCompositionType_iff]; simp
      rw [mem_allowedTypeSet_zero_iff hk 0 0 (mem_compositionTypes.mpr hcomp)]
      exact ⟨by simp [hk.ne'], by simp⟩
  have hev_ne : ∀ᶠ n : ℕ in atTop, (allowedTypeSet k n 0 0 0).Nonempty :=
    Filter.Eventually.of_forall fun n ↦ by rw [hall n]; exact Finset.singleton_nonempty _
  rw [hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate hev_ne]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (allowedTypeSet k n 0 0 0).Nonempty := by
    rw [hall n]; exact Finset.singleton_nonempty _
  rw [maxAllowedTypeRate_eq_sup' hne]
  simp only [hall n, Finset.sup'_singleton, typeRateObjective_pointMassType hn 0,
    card_probabilityBin_zero, Nat.cast_add, Nat.cast_one]

private lemma tendsto_det_global_capacity_one_one {k : ℕ} (hk : 0 < k) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n 1 1 0)
      (sSup ((fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) ''
        {q : ℝ × ℝ | 1 - (1 : ℝ) ≤ q.1 ∧ (1 : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ 1})) := by
  have hset : {q : ℝ × ℝ | 1 - (1 : ℝ) ≤ q.1 ∧ (1 : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ 1} = {(0, 1)} := by
    ext ⟨p₀, pₖ⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  have hG : detGlobalObjective k 0 1 = Real.logb 2 (k + 1 : ℝ) := by
    simp [detGlobalObjective_def, threeTermEntropy_def]
  rw [hset, Set.image_singleton, csSup_singleton, hG]
  have hall : ∀ n : ℕ, allowedTypeSet k n 1 1 0 = {fun i ↦ if i = Fin.last k then n else 0} := by
    intro n; ext t; simp only [Finset.mem_singleton]
    constructor
    · intro ht
      have hcomp : IsCompositionType k n t := (mem_allowedTypeSet.mp ht).1
      have hdet := (mem_allowedTypeSet_zero_iff hk 1 1 (mem_compositionTypes.mpr hcomp)).mp ht
      have hle : n ≤ t (Fin.last k) := by
        exact_mod_cast (by linarith [hdet.1] : (n : ℝ) ≤ (t (Fin.last k) : ℝ))
      exact eq_pointMassType_of_ge hcomp hle
    · rintro rfl
      have hcomp : IsCompositionType k n (fun i ↦ if i = Fin.last k then n else 0) := by
        rw [isCompositionType_iff]; simp
      rw [mem_allowedTypeSet_zero_iff hk 1 1 (mem_compositionTypes.mpr hcomp)]
      exact ⟨by simp, by simp [hk.ne']⟩
  have hev_ne : ∀ᶠ n : ℕ in atTop, (allowedTypeSet k n 1 1 0).Nonempty :=
    Filter.Eventually.of_forall fun n ↦ by rw [hall n]; exact Finset.singleton_nonempty _
  rw [hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate hev_ne]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (allowedTypeSet k n 1 1 0).Nonempty := by
    rw [hall n]; exact Finset.singleton_nonempty _
  rw [maxAllowedTypeRate_eq_sup' hne]
  simp only [hall n, Finset.sup'_singleton, typeRateObjective_pointMassType hn (Fin.last k),
    card_probabilityBin_last, Nat.cast_add, Nat.cast_one]

/-- **Corollary 18 (Sharp Repair of Deterministic Global GC Capacity)**:
for $k \ge 2$, $0 \le \alpha \le \beta \le 1$, and $\alpha < \beta \vee \alpha = 0 \vee \beta = 1$,
the deterministic ($\epsilon = 0$) global GC capacity exists and equals
$\max_{p_0 \ge 1 - \beta,\, p_k \ge \alpha,\, p_0 + p_k \le 1} G(p_0, p_k)$.
The non-degeneracy hypothesis $\alpha < \beta \vee \alpha = 0 \vee \beta = 1$ is sharp: see
`not_hasConstrainedCapacity_det_half` for the failure at $\alpha = \beta = 1/2$. -/
theorem tendsto_det_global_capacity {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (hnondeg : α < β ∨ α = 0 ∨ β = 1) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β 0)
      (sSup ((fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) ''
        {q : ℝ × ℝ | 1 - β ≤ q.1 ∧ α ≤ q.2 ∧ q.1 + q.2 ≤ 1})) := by
  have hk_pos : 0 < k := by omega
  rcases lt_or_eq_of_le hαβ with hlt | rfl
  · have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
      rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    let S : Set ℝ := (fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) '' detFeasibleRegion α β
    have hS_compact : IsCompact S :=
      (isCompact_detFeasibleRegion hα hβ).image (continuous_detGlobalObjective k)
    obtain ⟨q_star, hq_star_mem, hmax_eq⟩ :=
      hS_compact.sSup_mem ((detFeasibleRegion_nonempty hlt.le).image _)
    rcases q_star with ⟨p₀_star, pₖ_star⟩
    rcases hq_star_mem with ⟨hp₀_star, hpₖ_star, hsum_star⟩
    dsimp at hp₀_star hpₖ_star hsum_star hmax_eq
    have hround_mem : ∀ (q : Fin (k + 1) → ℝ), IsBinDistribution k q → 1 - β ≤ q 0 →
        α < q (Fin.last k) →
        ∀ᶠ n : ℕ in atTop, roundToCompositionType n q ∈ allowedTypeSet k n α β 0 := by
      intro q hq hq₀ hqₖ
      have hlast := (tendsto_pi_nhds.mp (tendsto_empiricalBinDist_roundToCompositionType hq))
        (Fin.last k)
      filter_upwards [eventually_gt_atTop 0, hlast.eventually (eventually_gt_nhds hqₖ)]
        with n hn hlast_n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [mem_allowedTypeSet_zero_iff hk_pos α β
        (mem_compositionTypes.mpr (isCompositionType_roundToCompositionType hq))]
      rw [empiricalBinDist_def, lt_div_iff₀ hn_pos] at hlast_n
      exact ⟨by linarith [mul_comm (n : ℝ) α],
        (mul_le_mul_of_nonneg_left hq₀ hn_pos.le).trans (roundToCompositionType_zero_ge hq)⟩
    let p_mid : Fin (k + 1) → ℝ := twoPointBinDist k β
    have hp_mid : IsBinDistribution k p_mid := isBinDistribution_twoPointBinDist (by linarith) hβ
    have hmid₀ : p_mid 0 = 1 - β := by simp [p_mid, hne]
    have hmidₖ : p_mid (Fin.last k) = β := by simp [p_mid, hne.symm]
    have hev_ne : ∀ᶠ n : ℕ in atTop, (allowedTypeSet k n α β 0).Nonempty := by
      filter_upwards [hround_mem p_mid hp_mid (by linarith) (by linarith)] with n hn
      exact ⟨_, hn⟩
    rw [hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate hev_ne]
    change Tendsto (fun n : ℕ ↦ maxAllowedTypeRate k n α β 0) atTop (nhds (sSup S))
    rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · let p_star : Fin (k + 1) → ℝ := detOptimalBinDist k p₀_star pₖ_star
      have hp_star : IsBinDistribution k p_star :=
        isBinDistribution_detOptimalBinDist hk (by linarith) (by linarith) hsum_star
      have hp_star_obj : binRateObjective k p_star = sSup S :=
        (binRateObjective_detOptimalBinDist hk (by linarith) (by linarith) hsum_star).trans hmax_eq
      obtain ⟨θ, hθ_pos, hθ_lt, hq_dist, hF_q⟩ :=
        exists_convexComb_binRateObjective_gt hp_star hp_mid (hp_star_obj.symm ▸ hc)
      let q : Fin (k + 1) → ℝ := fun i ↦ (1 - θ) * p_star i + θ * p_mid i
      have hq₀ : 1 - β ≤ q 0 := by
        have hp0 : p_star 0 = p₀_star := by simp [p_star, detOptimalBinDist_def]
        dsimp [q]; rw [hp0, hmid₀]
        linarith [mul_le_mul_of_nonneg_left hp₀_star (by linarith : 0 ≤ 1 - θ)]
      have hqₖ : α < q (Fin.last k) := by
        have hpk : p_star (Fin.last k) = pₖ_star := by
          simp [p_star, detOptimalBinDist_def, hne.symm]
        dsimp [q]; rw [hpk, hmidₖ]
        have := mul_le_mul_of_nonneg_left hpₖ_star (by linarith : 0 ≤ 1 - θ)
        have : θ * α < θ * β := mul_lt_mul_of_pos_left hlt hθ_pos
        linarith
      have hF_tendsto :
          Tendsto (fun n : ℕ ↦ typeRateObjective k n (roundToCompositionType n q)) atTop
            (nhds (binRateObjective k q)) := by
        simp only [typeRateObjective_def]
        exact ((continuous_binRateObjective k).tendsto q).comp
          (tendsto_empiricalBinDist_roundToCompositionType hq_dist)
      filter_upwards [hround_mem q hq_dist hq₀ hqₖ, hF_tendsto.eventually (eventually_gt_nhds hF_q)]
        with n hmem_n hF_n
      exact hF_n.trans_le (typeRateObjective_le_maxAllowedTypeRate hmem_n)
    · filter_upwards [eventually_gt_atTop 0, hev_ne] with n hn_pos hne_n
      obtain ⟨t_max, ht_max_mem, ht_max_eq⟩ :=
        exists_mem_allowedTypeSet_eq_maxAllowedTypeRate hne_n
      have ht_max_comp : IsCompositionType k n t_max := (mem_allowedTypeSet.mp ht_max_mem).1
      have ht_det := (mem_allowedTypeSet_zero_iff hk_pos α β
        (mem_compositionTypes.mpr ht_max_comp)).mp ht_max_mem
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hp_max_dist := isBinDistribution_empiricalBinDist hn_pos ht_max_comp
      have hfeas_max : (empiricalBinDist n t_max 0, empiricalBinDist n t_max (Fin.last k)) ∈
          detFeasibleRegion α β := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only; rw [empiricalBinDist_apply, le_div_iff₀ hn_real]; linarith [ht_det.2]
        · dsimp only; rw [empiricalBinDist_apply, le_div_iff₀ hn_real]; linarith [ht_det.1]
        · change empiricalBinDist n t_max 0 + empiricalBinDist n t_max (Fin.last k) ≤ 1
          have h := sum_univ_eq_add_mixedBins hk_pos (empiricalBinDist n t_max)
          rw [hp_max_dist.sum_eq_one] at h
          have hmix_nonneg : 0 ≤ ∑ i ∈ mixedBins k, empiricalBinDist n t_max i :=
            Finset.sum_nonneg fun i _ ↦ hp_max_dist.nonneg i
          linarith
      have hhigh_n : maxAllowedTypeRate k n α β 0 ≤ sSup S := by
        rw [← ht_max_eq, typeRateObjective_def]
        exact (binRateObjective_le_detGlobalObjective hk hp_max_dist).trans
          (le_csSup hS_compact.bddAbove
            (Set.mem_image_of_mem (fun q : ℝ × ℝ ↦ detGlobalObjective k q.1 q.2) hfeas_max))
      exact hhigh_n.trans_lt hc
  · rcases hnondeg with hlt | rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · exact tendsto_det_global_capacity_zero_zero hk_pos
    · exact tendsto_det_global_capacity_one_one hk_pos

/-- **Corollary 18 (Combined Boundary-Attainment Constrained Capacity)**:
when $k \ge 2$, $0 \le \alpha \le \beta \le 1$, $\alpha < \beta \vee \alpha = 0 \vee \beta = 1$,
and the KKT conditions hold, the deterministic global GC codebook family has constrained capacity
$G(1 - \beta, \alpha)$. -/
theorem tendsto_det_global_capacity_eq_boundary {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1) (hnondeg : α < β ∨ α = 0 ∨ β = 1)
    (hKKT_α : (β - α) / (mixedSymbolCount k : ℝ) ≤ α / (k + 1 : ℝ))
    (hKKT_β : (β - α) / (mixedSymbolCount k : ℝ) ≤ (1 - β) / (k + 1 : ℝ)) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β 0)
      (detGlobalObjective k (1 - β) α) := by
  rw [← sSup_detGlobalObjective_eq_boundary hk hα hαβ hβ hKKT_α hKKT_β]
  exact tendsto_det_global_capacity hk hα hαβ hβ hnondeg

/-- **Corollary 18 (Deterministic Global GC Capacity Boundary Value)**:
under the hypotheses of `tendsto_det_global_capacity_eq_boundary`,
$C_{\text{global-GC}}(0) = G(1 - \beta, \alpha)$. -/
theorem globalGCCapacity_zero_eq_boundary {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1) (hnondeg : α < β ∨ α = 0 ∨ β = 1)
    (hKKT_α : (β - α) / (mixedSymbolCount k : ℝ) ≤ α / (k + 1 : ℝ))
    (hKKT_β : (β - α) / (mixedSymbolCount k : ℝ) ≤ (1 - β) / (k + 1 : ℝ)) :
    globalGCCapacity k α β 0 = detGlobalObjective k (1 - β) α :=
  (tendsto_det_global_capacity_eq_boundary hk hα hαβ hβ hnondeg hKKT_α hKKT_β).globalGCCapacity_eq

/-! ### 3. Benchmark Evaluation ($k = 4, \alpha = 0.4, \beta = 0.6$) -/

/-- At resolution $k = 4$, the number of mixed composite symbols is $m_4 = 35 - 10 = 25$. -/
@[simp]
theorem mixedSymbolCount_four : mixedSymbolCount 4 = 25 := by
  rw [mixedSymbolCount_def, card_compositeAlphabet]; decide

/-- For $k = 4, \alpha = 0.4, \beta = 0.6$, the deterministic maximum is attained at
$(p_0, p_4) = (0.4, 0.4)$. -/
theorem sSup_detGlobalObjective_four_benchmark :
    sSup ((fun q : ℝ × ℝ ↦ detGlobalObjective 4 q.1 q.2) ''
        {q : ℝ × ℝ | 1 - (0.6 : ℝ) ≤ q.1 ∧ (0.4 : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ 1}) =
      detGlobalObjective 4 (0.4 : ℝ) (0.4 : ℝ) := by
  have h := sSup_detGlobalObjective_eq_boundary (k := 4) (by decide) (α := (0.4 : ℝ))
    (β := (0.6 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by rw [mixedSymbolCount_four]; norm_num) (by rw [mixedSymbolCount_four]; norm_num)
  rw [show (1 - (0.6 : ℝ)) = (0.4 : ℝ) by norm_num] at h ⊢
  exact h

/-- For $k = 4, \alpha = 0.4, \beta = 0.6$, the deterministic global GC capacity is strictly less
than the unconstrained capacity $\log_2 |\mathcal{A}_4| = \log_2 35$. -/
theorem detGlobalObjective_four_benchmark_lt_unconstrained :
    detGlobalObjective 4 (0.4 : ℝ) (0.4 : ℝ) < Real.logb 2 ((compositeAlphabet 4).card : ℝ) := by
  rw [← binRateObjective_detOptimalBinDist (by decide) (by norm_num) (by norm_num) (by norm_num)]
  have hdist := isBinDistribution_detOptimalBinDist (k := 4) (by decide) (p₀ := (0.4 : ℝ))
    (pₖ := (0.4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_le_of_ne (binRateObjective_le_logb_card hdist) ?_
  rw [ne_eq, binRateObjective_eq_logb_card_iff hdist]; intro heq
  have h0 := congrFun heq 0
  simp only [detOptimalBinDist_def, ↓reduceIte, uniformAlphabetBinDist_def,
    card_probabilityBin_zero, card_compositeAlphabet] at h0
  norm_num [Nat.choose] at h0

/-- Deterministic global-GC capacity at the benchmark $k = 4, \alpha = 0.4, \beta = 0.6$. -/
theorem tendsto_det_global_capacity_four_benchmark :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs 4 n (0.4 : ℝ) (0.6 : ℝ) 0)
      (detGlobalObjective 4 (0.4 : ℝ) (0.4 : ℝ)) := by
  rw [← sSup_detGlobalObjective_four_benchmark]
  exact tendsto_det_global_capacity (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))

/-! ### 4. Corollary 18 Erratum Counterexample ($\alpha = \beta = 1/2$) -/

/-- **Corollary 18 Erratum (Odd-Length Empty Allowed Type Set)**:
for $k > 0$, $\alpha = \beta = 1/2$, $\epsilon = 0$, and any odd length $n = 2m + 1$, no
composition type satisfies $t_0 \ge n / 2$ and $t_k \ge n / 2$, so
$\mathcal{P}_0 = \emptyset$. -/
theorem allowedTypeSet_zero_empty_of_half_odd {k : ℕ} (hk : 0 < k) (m : ℕ) :
    allowedTypeSet k (2 * m + 1) (1 / 2) (1 / 2) 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have hcomp : IsCompositionType k (2 * m + 1) t := (mem_allowedTypeSet.mp ht).1
  have hdet :=
    (mem_allowedTypeSet_zero_iff hk (1 / 2) (1 / 2) (mem_compositionTypes.mpr hcomp)).mp ht
  have htk : m + 1 ≤ t (Fin.last k) := by
    have h1 : (2 * m + 1 : ℝ) ≤ 2 * (t (Fin.last k) : ℝ) := by
      have := hdet.1; push_cast at this; linarith
    have h2 : 2 * m + 1 ≤ 2 * t (Fin.last k) := by exact_mod_cast h1
    omega
  have ht0 : m + 1 ≤ t 0 := by
    have h1 : (2 * m + 1 : ℝ) ≤ 2 * (t 0 : ℝ) := by
      have := hdet.2; push_cast at this; linarith
    have h2 : 2 * m + 1 ≤ 2 * t 0 := by exact_mod_cast h1
    omega
  have hsum := sum_univ_eq_add_mixedBins hk t
  rw [isCompositionType_iff.mp hcomp] at hsum
  omega

/-- **Corollary 18 Erratum (Odd-Length Empty Codebook)**:
for $k > 0$, $\alpha = \beta = 1/2$, $\epsilon = 0$, and any odd length $n = 2m + 1$, the set of
valid deterministic global-GC sequences is empty. -/
theorem validGlobalGCSeqs_zero_empty_of_half_odd {k : ℕ} (hk : 0 < k) (m : ℕ) :
    validGlobalGCSeqs k (2 * m + 1) (1 / 2) (1 / 2) 0 = ∅ := by
  rw [validGlobalGCSeqs_eq_biUnion_typeClass, allowedTypeSet_zero_empty_of_half_odd hk m,
    Finset.biUnion_empty]

/-- **Corollary 18 Erratum (Even-Length Nonemptiness Witness)**:
for $k > 0$, $\alpha = \beta = 1/2$, $\epsilon = 0$, and every even length $n = 2m$, the allowed
type set $\mathcal{P}_0$ is nonempty, demonstrating parity oscillation. -/
theorem allowedTypeSet_zero_nonempty_of_half_even {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (allowedTypeSet k (2 * m) (1 / 2) (1 / 2) 0).Nonempty := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; exact hk.ne
  let t : Fin (k + 1) → ℕ := fun i ↦ if i = 0 then m else if i = Fin.last k then m else 0
  have hcomp : IsCompositionType k (2 * m) t := by
    rw [isCompositionType_iff, sum_univ_eq_add_mixedBins hk]
    have h0 : t 0 = m := by simp [t]
    have hlast : t (Fin.last k) = m := by simp [t, hne.symm]
    have hmix : ∑ i ∈ mixedBins k, t i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [mem_mixedBins] at hi; simp [t, hi.1, hi.2]
    rw [h0, hlast, hmix]; omega
  refine ⟨t, ?_⟩
  rw [mem_allowedTypeSet_zero_iff hk (1 / 2) (1 / 2) (mem_compositionTypes.mpr hcomp)]
  have h0 : t 0 = m := by simp [t]
  have hlast : t (Fin.last k) = m := by simp [t, hne.symm]
  rw [h0, hlast]; push_cast; constructor <;> linarith

/-- **Corollary 18 Erratum (Failure of Literal $\alpha \le \beta$ at $\alpha = \beta = 1/2$)**:
for every $k \ge 2$, the sequence of rates
$\frac{1}{n} \log_2 |\mathcal{V}_{\text{global-GC}}(n)|$ at $\alpha = \beta = 1/2$, $\epsilon = 0$
does not converge to $G(1/2, 1/2) = 1 + \log_2(k + 1)$, because all odd-length codebooks are
empty while $G(1/2, 1/2) > 1 > 0$. -/
theorem not_hasConstrainedCapacity_det_half {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n (1 / 2) (1 / 2) 0)
      (detGlobalObjective k (1 / 2) (1 / 2)) := by
  intro hcap
  rw [hasConstrainedCapacity_iff] at hcap
  have hodd_tendsto : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id
  have hsub := hcap.comp hodd_tendsto
  have hsub_zero :
      Tendsto (fun m : ℕ ↦
          Real.logb 2 ((validGlobalGCSeqs k (2 * m + 1) (1 / 2) (1 / 2) 0).card : ℝ) /
            ((2 * m + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    rw [validGlobalGCSeqs_zero_empty_of_half_odd (by omega) m]
    simp
  have hG_zero : detGlobalObjective k (1 / 2) (1 / 2) = 0 := tendsto_nhds_unique hsub hsub_zero
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have hG_val : detGlobalObjective k (1 / 2) (1 / 2) = 1 + Real.logb 2 (k + 1 : ℝ) := by
    rw [detGlobalObjective_def, threeTermEntropy_def, show (1 : ℝ) - 1 / 2 - 1 / 2 = 0 by norm_num,
      hlog_half]
    simp; ring
  have hlog_pos : 0 ≤ Real.logb 2 (k + 1 : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ k + 1))
  linarith

end Papers.arxiv_2610_09998
end
