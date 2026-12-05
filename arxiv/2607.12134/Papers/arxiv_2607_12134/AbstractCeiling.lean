module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Lecomte, "The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling
and Its Breakdown", arXiv:2607.12134 (v1), https://arxiv.org/abs/2607.12134. Original paper
copyright (c) 2026 Guillaume Lecomte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_12134/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_12134.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Universal Square-Root Ceiling and Endpoint Breakdown for Layer Relaxations

This module proves the universal $O(\sqrt{N})$ deficit ceiling for separable bilinear layer
relaxations with singleton cost $\gamma > -1/2$ on configuration spaces admitting the adjacent-pair
and chain-with-arm witnesses, together with the general two-pile crossing engine at inter-pile
distance $r \in \{1, 2\}$, monotonicity and uniform capping of the rate constant for $\gamma \ge 0$,
and sharpness of the abstract threshold $\gamma = -1/2$ via an explicit sound system whose certified
deficit equals $N - 1$ for every $N \ge 2$.

## Main declarations

- `Papers.arxiv_2607_12134.BilinearLayerRelaxation.layerCost_le_armPotential`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.layerCost_le_upperArmPotential`: linear
  intra-layer cost
  bounds derived from validity against the chain-with-arm witness family.
- `Papers.arxiv_2607_12134.BilinearLayerRelaxation.nearestBound_le_kernel_one`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.kernel_one_pos_of_gt_neg_half`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.one_le_kernel_one_of_isNormalized`:
  nearest-neighbour
  kernel lower bound $\kappa(1) \ge 1 + 2\gamma = \kappa_0$.
- `Papers.arxiv_2607_12134.BilinearLayerRelaxation.allOnesCoupling_lt_of_isExcludedSpan`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.pos_add_singletonCost_of_isExcludedSpan`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.sum_kernel_half_lt_of_isExcludedSpan`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.sum_kernel_half_lt_two_mul_ceilingBudget`:
  full-span
  exclusion dichotomy inequalities $B_N < (u_N + \gamma) N$ and
  $\sum_{1 \le d \le N/2} \kappa(d) < 2w$.
- `BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget_of_ge_neg_four_thirds`,
  `BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget`: linear ceiling
  $g(n) \le 8 w n$ for $2 \le n \le N/4$ under full-span exclusion.
- `BilinearLayerRelaxation.deficit_le_explicit_of_kernel_ge`: general two-pile
  crossing bound at layer distance $r \in \{1, 2\}$.
- `Papers.arxiv_2607_12134.BilinearLayerRelaxation.deficit_le_explicit_of_ge`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.deficit_le_explicit_of_lt`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.deficit_le_two_mul_sqrt_add_const`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.deficit_isBigO_sqrt`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.deficit_isLittleO_rpow_one_sub`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.not_exists_frequently_rpow_one_sub_le_deficit`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_refSup_add`:
  universal
  square-root deficit ceiling above $\gamma = -1/2$ and its normalized specialization.
- `Papers.arxiv_2607_12134.antitoneOn_ceilingRate_of_half_le`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.ceilingRate_le_max_refSup_half`: behaviour of
  the ceiling
  rate constant on $\gamma \ge 0$.
- `Papers.arxiv_2607_12134.ThresholdCluster`, `Papers.arxiv_2607_12134.thresholdRelaxation`,
  `Papers.arxiv_2607_12134.thresholdRefSeq`,
  `Papers.arxiv_2607_12134.relaxationSpan_thresholdRelaxation`,
  `Papers.arxiv_2607_12134.exists_sharp_threshold_linear_deficit`: sharp linear-deficit
  counterexample at the
  threshold $\gamma = -1/2$.

## Source correspondence

- , , : universal square-root ceiling
  (`BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add`,
  `BilinearLayerRelaxation.deficit_isBigO_sqrt`,
  `BilinearLayerRelaxation.deficit_isLittleO_rpow_one_sub`,
  `BilinearLayerRelaxation.not_exists_frequently_rpow_one_sub_le_deficit`).
- : normalized specialization $\gamma = 0$
  (`BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_refSup_add`).
- : explicit non-asymptotic bounds and general distance-$r$ crossing engine
  (`BilinearLayerRelaxation.deficit_le_explicit_of_kernel_ge`,
  `BilinearLayerRelaxation.deficit_le_explicit_of_ge`,
  `BilinearLayerRelaxation.deficit_le_explicit_of_lt`,
  `BilinearLayerRelaxation.deficit_le_two_mul_sqrt_add_const`).
- : monotonicity for $\bar{u} \ge 1/2$ and uniform bound
  $v \le \max(\bar{u}, 1/2)$ on $\gamma \ge 0$ (`antitoneOn_ceilingRate_of_half_le`,
  `BilinearLayerRelaxation.ceilingRate_le_max_refSup_half`).
- : linear intra-layer ceiling
  (`BilinearLayerRelaxation.layerCost_le_armPotential`,
  `BilinearLayerRelaxation.layerCost_le_upperArmPotential`).
- : nearest-neighbour weight bound
  (`BilinearLayerRelaxation.nearestBound_le_kernel_one`,
  `BilinearLayerRelaxation.kernel_one_pos_of_gt_neg_half`,
  `BilinearLayerRelaxation.one_le_kernel_one_of_isNormalized`).
- , : exclusion dichotomy kernel bounds
  (`BilinearLayerRelaxation.allOnesCoupling_lt_of_isExcludedSpan`,
  `BilinearLayerRelaxation.pos_add_singletonCost_of_isExcludedSpan`,
  `BilinearLayerRelaxation.sum_kernel_half_lt_of_isExcludedSpan`,
  `BilinearLayerRelaxation.sum_kernel_half_lt_two_mul_ceilingBudget`).
- : linear layer-cost bound under full-span exclusion
  (`BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget_of_ge_neg_four_thirds`,
  `BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget`).
- , : linear-deficit breakdown at $\gamma = -1/2$
  (`ThresholdCluster`, `thresholdRelaxation`, `thresholdRefSeq`,
  `relaxationSpan_thresholdRelaxation`, `exists_sharp_threshold_linear_deficit`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12134

universe u

/-! ### Intra-Layer Cost and Nearest-Neighbour Kernel Estimates -/

/-- Under validity on a configuration space admitting the chain-with-arm witnesses, for every
$n \ge 2$ the per-layer cost satisfies
$g(n) \le B_{2n} + (n - 1)\Phi_{2n}(n) - (3n - 2) - (2n - 1)\gamma$. -/
theorem BilinearLayerRelaxation.layerCost_le_armPotential {X : Type u} [LayerSpace X]
    [HasChainArmWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X)
    {n : ℕ} (hn : 2 ≤ n) :
    R.layerCost n ≤
      R.allOnesCoupling (2 * n) + ((n - 1 : ℕ) : ℝ) * R.armPotential (2 * n) n -
        (3 * (n : ℝ) - 2) - (2 * (n : ℝ) - 1) * R.singletonCost := by
  obtain ⟨x, hSpan, hPop, hEnergy⟩ := HasChainArmWitness.exists_chain_arm_witness (X := X) n hn
  have hFun : (fun k : Fin (2 * n) ↦ LayerSpace.layerPop x (k.cast hSpan.symm)) = chainArmPop n :=
    funext hPop
  have hRel : R.relaxationEnergy (LayerSpace.layerPop x) =
      (2 * (n : ℝ) - 1) * R.singletonCost + R.layerCost n -
        R.allOnesCoupling (2 * n) - ((n : ℝ) - 1) * R.armPotential (2 * n) n := by
    rw [← R.relaxationEnergy_cast hSpan.symm (LayerSpace.layerPop x), hFun,
      R.relaxationEnergy_chainArmPop hn]
  have hSub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hBound : R.relaxationEnergy (LayerSpace.layerPop x) ≤ -(3 * (n : ℝ) - 2) :=
    (hValid.relaxationEnergy_le x).trans hEnergy
  rw [hRel, ← hSub] at hBound
  linarith

/-- Under validity on a configuration space admitting the chain-with-arm witnesses, for every
$n \ge 2$ the per-layer cost satisfies
$g(n) \le B_{2n} + (n - 1)\overline{\Phi}_{2n} - (3n - 2) - (2n - 1)\gamma$. -/
theorem BilinearLayerRelaxation.layerCost_le_upperArmPotential {X : Type u} [LayerSpace X]
    [HasChainArmWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X)
    {n : ℕ} (hn : 2 ≤ n) :
    R.layerCost n ≤
      R.allOnesCoupling (2 * n) + ((n - 1 : ℕ) : ℝ) * R.upperArmPotential (2 * n) -
        (3 * (n : ℝ) - 2) - (2 * (n : ℝ) - 1) * R.singletonCost := by
  have hArm := R.layerCost_le_armPotential hValid hn
  have hPhi := R.armPotential_le_upperArmPotential (m := 2 * n) (c := n) (by omega) (by omega)
  have hMul : ((n - 1 : ℕ) : ℝ) * R.armPotential (2 * n) n ≤
      ((n - 1 : ℕ) : ℝ) * R.upperArmPotential (2 * n) :=
    mul_le_mul_of_nonneg_left hPhi (Nat.cast_nonneg _)
  linarith

/-- Under validity on a configuration space admitting the adjacent-pair witness,
$1 + 2\gamma = \kappa_0 \le \kappa(1)$. -/
theorem BilinearLayerRelaxation.nearestBound_le_kernel_one {X : Type u} [LayerSpace X]
    [HasPairWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X) :
    R.nearestBound ≤ R.kernel 1 := by
  obtain ⟨x, hSpan, hPop, hEnergy⟩ := HasPairWitness.exists_pair_witness (X := X)
  have hFun : (fun k : Fin 2 ↦ LayerSpace.layerPop x (k.cast hSpan.symm)) = fun _ : Fin 2 ↦ 1 :=
    funext hPop
  have hRel : R.relaxationEnergy (LayerSpace.layerPop x) = 2 * R.singletonCost - R.kernel 1 := by
    rw [← R.relaxationEnergy_cast hSpan.symm (LayerSpace.layerPop x), hFun,
      R.relaxationEnergy_allOnes 2, R.allOnesCoupling_two]
    norm_num
  have hBound : R.relaxationEnergy (LayerSpace.layerPop x) ≤ -1 :=
    (hValid.relaxationEnergy_le x).trans hEnergy
  rw [hRel] at hBound
  rw [R.nearestBound_def]
  linarith

/-- Above the threshold $\gamma > -1/2$, validity against the adjacent-pair witness forces
$\kappa(1) > 0$. -/
theorem BilinearLayerRelaxation.kernel_one_pos_of_gt_neg_half {X : Type u} [LayerSpace X]
    [HasPairWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X)
    (hγ : -1 / 2 < R.singletonCost) :
    0 < R.kernel 1 :=
  (R.nearestBound_pos (by linarith)).trans_le (R.nearestBound_le_kernel_one hValid)

/-- For a normalized valid relaxation on a space admitting the adjacent-pair witness,
$1 \le \kappa(1)$. -/
theorem BilinearLayerRelaxation.one_le_kernel_one_of_isNormalized {X : Type u} [LayerSpace X]
    [HasPairWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X)
    (hNorm : R.IsNormalized) :
    1 ≤ R.kernel 1 := by
  simpa [R.nearestBound_of_isNormalized hNorm] using R.nearestBound_le_kernel_one hValid

/-! ### Full-Span Exclusion Dichotomy and Finite-Range Kernel Mass -/

/-- Exclusion of the full span $D = N$ ($N \ge 1$) against $V_{\mathrm{ref}}(N) = -u_N N$ implies
$B_N < (u_N + \gamma) N$. -/
theorem BilinearLayerRelaxation.allOnesCoupling_lt_of_isExcludedSpan {R : BilinearLayerRelaxation}
    {u : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hExcl : R.IsExcludedSpan (refFromSeq u) N N) :
    R.allOnesCoupling N < (u N + R.singletonCost) * (N : ℝ) := by
  have hne : (layerCompositions N N).Nonempty :=
    (layerCompositions_nonempty_iff hN).mpr ⟨hN, le_rfl⟩
  rw [R.isExcludedSpan_iff_lt_minRelaxationEnergy hne] at hExcl
  have hmem : (fun _ : Fin N ↦ 1) ∈ layerCompositions N N := by
    rw [layerCompositions_self]
    exact Finset.mem_singleton_self _
  have hlt : refFromSeq u N < R.relaxationEnergy (fun _ : Fin N ↦ 1) :=
    hExcl.trans_le (R.minRelaxationEnergy_le hne hmem)
  rw [refFromSeq_apply, R.relaxationEnergy_allOnes] at hlt
  linarith

/-- Exclusion of the full span $D = N$ ($N \ge 1$) forces $u_N + \gamma > 0$. -/
theorem BilinearLayerRelaxation.pos_add_singletonCost_of_isExcludedSpan
    {R : BilinearLayerRelaxation} {u : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hExcl : R.IsExcludedSpan (refFromSeq u) N N) :
    0 < u N + R.singletonCost := by
  have hlt : 0 < (u N + R.singletonCost) * (N : ℝ) :=
    (R.allOnesCoupling_nonneg N).trans_lt (R.allOnesCoupling_lt_of_isExcludedSpan hN hExcl)
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact (mul_pos_iff_of_pos_right hNpos).mp hlt

/-- Exclusion of the full span $D = N$ ($N \ge 1$) bounds the half-range kernel mass by
$\sum_{1 \le d \le N/2} \kappa(d) < 2(u_N + \gamma)$. -/
theorem BilinearLayerRelaxation.sum_kernel_half_lt_of_isExcludedSpan
    {R : BilinearLayerRelaxation} {u : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hExcl : R.IsExcludedSpan (refFromSeq u) N N) :
    ∑ d ∈ Finset.Icc 1 (N / 2), R.kernel d < 2 * (u N + R.singletonCost) := by
  have hSub : Finset.Icc 1 (N / 2) ⊆ Finset.Ico 1 N := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
    exact Finset.mem_Ico.mpr ⟨hd1, by omega⟩
  have hHalf : ((N : ℝ) / 2) * ∑ d ∈ Finset.Icc 1 (N / 2), R.kernel d ≤ R.allOnesCoupling N := by
    rw [Finset.mul_sum, R.allOnesCoupling_def]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hSub fun d hd _ ↦
      mul_nonneg (Nat.cast_nonneg _) (R.kernel_nonneg d (Finset.mem_Ico.mp hd).1))
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
    have hnd : N ≤ 2 * (N - d) := by omega
    have hndR : (N : ℝ) / 2 ≤ ((N - d : ℕ) : ℝ) := by
      have hcast : (N : ℝ) ≤ ((2 * (N - d) : ℕ) : ℝ) := Nat.cast_le.mpr hnd
      rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
      linarith
    exact mul_le_mul_of_nonneg_right hndR (R.kernel_nonneg d hd1)
  have hAll := R.allOnesCoupling_lt_of_isExcludedSpan hN hExcl
  have hStrict : ((N : ℝ) / 2) * ∑ d ∈ Finset.Icc 1 (N / 2), R.kernel d <
      ((N : ℝ) / 2) * (2 * (u N + R.singletonCost)) := by
    linarith
  have hNpos : 0 < (N : ℝ) / 2 := by
    have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    linarith
  exact (mul_lt_mul_iff_right₀ hNpos).mp hStrict

/-- Under a bounded-above reference sequence $(u_N)_{N \ge 1}$, exclusion of $D = N$ ($N \ge 1$)
implies $\sum_{1 \le d \le N/2} \kappa(d) < 2w$. -/
theorem BilinearLayerRelaxation.sum_kernel_half_lt_two_mul_ceilingBudget
    {R : BilinearLayerRelaxation} {u : ℕ → ℝ} (hu_bdd : BddAbove (u '' Set.Ici 1)) {N : ℕ}
    (hN : 1 ≤ N) (hExcl : R.IsExcludedSpan (refFromSeq u) N N) :
    ∑ d ∈ Finset.Icc 1 (N / 2), R.kernel d < 2 * R.ceilingBudget u := by
  have h1 := R.sum_kernel_half_lt_of_isExcludedSpan hN hExcl
  have h2 := R.add_singletonCost_le_ceilingBudget hu_bdd hN
  linarith

/-! ### Linear Intra-Layer Cost Ceiling Under Full-Span Exclusion -/

/-- Under full-span exclusion at size $N \ge 1$ and singleton cost $\gamma \ge -4/3$, every pile
size $2 \le n \le N/4$ satisfies $g(n) \le 8 w n$. -/
theorem BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget_of_ge_neg_four_thirds
    {X : Type u} [LayerSpace X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -(4 / 3 : ℝ) ≤ R.singletonCost) {u : ℕ → ℝ}
    (hu_bdd : BddAbove (u '' Set.Ici 1)) {N n : ℕ} (hN : 1 ≤ N)
    (hExcl : R.IsExcludedSpan (refFromSeq u) N N) (hn2 : 2 ≤ n) (hn4 : 4 * n ≤ N) :
    R.layerCost n ≤ 8 * R.ceilingBudget u * (n : ℝ) := by
  have hSub : Finset.Ico 1 (2 * n) ⊆ Finset.Icc 1 (N / 2) := by
    intro d hd
    rcases Finset.mem_Ico.mp hd with ⟨hd1, hd2⟩
    exact Finset.mem_Icc.mpr ⟨hd1, by omega⟩
  have hMassLt := R.sum_kernel_half_lt_two_mul_ceilingBudget hu_bdd hN hExcl
  have hSumLe : ∑ d ∈ Finset.Ico 1 (2 * n), R.kernel d ≤ ∑ d ∈ Finset.Icc 1 (N / 2), R.kernel d :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub fun d hd _ ↦
      R.kernel_nonneg d (Finset.mem_Icc.mp hd).1
  have hSumNonneg : 0 ≤ ∑ d ∈ Finset.Ico 1 (2 * n), R.kernel d :=
    Finset.sum_nonneg fun d hd ↦ R.kernel_nonneg d (Finset.mem_Ico.mp hd).1
  have hwPos : 0 < R.ceilingBudget u := by linarith
  have hPhi : R.upperArmPotential (2 * n) ≤ 4 * R.ceilingBudget u := by
    rw [R.upperArmPotential_def]
    linarith
  have hBm : R.allOnesCoupling (2 * n) ≤ 4 * R.ceilingBudget u * (n : ℝ) := by
    have hCoeff : R.allOnesCoupling (2 * n) ≤
        (2 * (n : ℝ)) * ∑ d ∈ Finset.Ico 1 (2 * n), R.kernel d := by
      rw [R.allOnesCoupling_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hle : ((2 * n - d : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have hnat : 2 * n - d ≤ 2 * n := Nat.sub_le _ _
        simpa [Nat.cast_mul] using (Nat.cast_le.mpr hnat : ((2 * n - d : ℕ) : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_right hle (R.kernel_nonneg d (Finset.mem_Ico.mp hd).1)
    have hnNonneg : 0 ≤ 2 * (n : ℝ) := by positivity
    have hMul : (2 * (n : ℝ)) * ∑ d ∈ Finset.Ico 1 (2 * n), R.kernel d ≤
        (2 * (n : ℝ)) * (2 * R.ceilingBudget u) :=
      mul_le_mul_of_nonneg_left (hSumLe.trans hMassLt.le) hnNonneg
    linarith
  have hIntra := R.layerCost_le_upperArmPotential hValid hn2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hSubCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hSubCast] at hIntra
  have hPhiMul : ((n : ℝ) - 1) * R.upperArmPotential (2 * n) ≤
      ((n : ℝ) - 1) * (4 * R.ceilingBudget u) :=
    mul_le_mul_of_nonneg_left hPhi (by linarith)
  have hGammaAbsorb : -(2 * (n : ℝ) - 1) * R.singletonCost ≤ 3 * (n : ℝ) - 2 := by
    have hpos : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
    have h1 : (2 * (n : ℝ) - 1) * (-R.singletonCost) ≤ (2 * (n : ℝ) - 1) * (4 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos
    linarith
  linarith

/-- Under full-span exclusion at size $N \ge 1$ and singleton cost $\gamma > -1/2$, every pile
size $2 \le n \le N/4$ satisfies $g(n) \le 8 w n$. -/
theorem BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget
    {X : Type u} [LayerSpace X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_bdd : BddAbove (u '' Set.Ici 1)) {N n : ℕ} (hN : 1 ≤ N)
    (hExcl : R.IsExcludedSpan (refFromSeq u) N N) (hn2 : 2 ≤ n) (hn4 : 4 * n ≤ N) :
    R.layerCost n ≤ 8 * R.ceilingBudget u * (n : ℝ) :=
  R.layerCost_le_eight_mul_ceilingBudget_of_ge_neg_four_thirds hValid (by linarith) hu_bdd hN
    hExcl hn2 hn4

/-! ### General Two-Pile Crossing Engine at Distance $r \in \{1, 2\}$ -/

private lemma sqrt_add_one_le_sqrt_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  rw [Real.sqrt_le_left (by positivity)]
  have hring : (Real.sqrt x + 1) ^ 2 = (Real.sqrt x) ^ 2 + 2 * Real.sqrt x + 1 := by ring
  rw [hring, Real.sq_sqrt hx]
  linarith

private lemma twoPile_excess_bounds {v : ℝ} {N : ℕ} (hv : 0 ≤ v)
    (hN : 300 * (v + 1) ≤ (N : ℝ)) :
    let e : ℕ := ⌈2 * Real.sqrt (v * (N : ℝ) + 1)⌉₊ + ⌈34 * v⌉₊ + 5
    5 ≤ e ∧ 2 * e + 10 ≤ N ∧
      2 * Real.sqrt (v * (N : ℝ) + 1) + (34 * v + 5) ≤ (e : ℝ) ∧
      (e : ℝ) ≤ 2 * Real.sqrt (v * (N : ℝ) + 1) + (34 * v + 5) + 2 ∧
      (e : ℝ) ≤ 2 * Real.sqrt (v * (N : ℝ)) + 34 * v + 9 := by
  intro e
  have hN300 : (300 : ℝ) ≤ (N : ℝ) := by linarith
  have hvN_nonneg : 0 ≤ v * (N : ℝ) := mul_nonneg hv (Nat.cast_nonneg N)
  let a : ℝ := 2 * Real.sqrt (v * (N : ℝ) + 1)
  have ha_nonneg : 0 ≤ a := by positivity
  have hCeil1_lo : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hCeil1_hi : (⌈a⌉₊ : ℝ) ≤ a + 1 := (Nat.ceil_lt_add_one ha_nonneg).le
  have hCeil2_lo : 34 * v ≤ (⌈34 * v⌉₊ : ℝ) := Nat.le_ceil (34 * v)
  have hCeil2_hi : (⌈34 * v⌉₊ : ℝ) ≤ 34 * v + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he_cast : (e : ℝ) = (⌈a⌉₊ : ℝ) + (⌈34 * v⌉₊ : ℝ) + 5 := by
    dsimp [e, a]
    push_cast
    ring
  have hLo : a + (34 * v + 5) ≤ (e : ℝ) := by linarith
  have hHi1 : (e : ℝ) ≤ a + (34 * v + 5) + 2 := by linarith
  have ha_le : a ≤ 2 * Real.sqrt (v * (N : ℝ)) + 2 := by
    have hsq := sqrt_add_one_le_sqrt_add_one hvN_nonneg
    dsimp [a]
    linarith
  have hHi2 : (e : ℝ) ≤ 2 * Real.sqrt (v * (N : ℝ)) + 34 * v + 9 := by linarith
  have hSqrt_le : Real.sqrt (v * (N : ℝ)) ≤ (N : ℝ) / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hv_le : v ≤ (N : ℝ) / 300 := by linarith
    have hmul : v * (N : ℝ) ≤ ((N : ℝ) / 300) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hv_le (Nat.cast_nonneg N)
    have hsq_nn : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
    have h1 : ((N : ℝ) / 300) * (N : ℝ) = (N : ℝ) ^ 2 / 300 := by ring
    have h2 : ((N : ℝ) / 16) ^ 2 = (N : ℝ) ^ 2 / 256 := by ring
    linarith
  have he_quarter : 2 * (e : ℝ) + 10 ≤ (N : ℝ) := by
    have hv_le : v ≤ (N : ℝ) / 300 := by linarith
    linarith
  have he_nat : 2 * e + 10 ≤ N := by
    exact_mod_cast he_quarter
  exact ⟨by omega, he_nat, hLo, hHi1, hHi2⟩

private lemma twoPile_quadratic_crossing {v e : ℝ} {N : ℕ} (hv : 0 ≤ v)
    (hLo : 2 * Real.sqrt (v * (N : ℝ) + 1) + (34 * v + 5) ≤ e)
    (hHi : e ≤ 2 * Real.sqrt (v * (N : ℝ) + 1) + (34 * v + 5) + 2) :
    v * (N : ℝ) ≤ (e ^ 2 - 1) / 4 - 8 * v * (e + 2) := by
  let a : ℝ := 2 * Real.sqrt (v * (N : ℝ) + 1)
  let b : ℝ := 34 * v + 5
  have ha_nonneg : 0 ≤ a := by positivity
  have hb_nonneg : 0 ≤ b := by positivity
  have hab_sq : (a + b) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by positivity) hLo 2
  have ha_sq : a ^ 2 = 4 * (v * (N : ℝ) + 1) := by
    dsimp [a]
    have hpos : 0 ≤ v * (N : ℝ) + 1 := by
      have : 0 ≤ v * (N : ℝ) := mul_nonneg hv (Nat.cast_nonneg N)
      linarith
    calc
      (2 * Real.sqrt (v * (N : ℝ) + 1)) ^ 2 = 4 * (Real.sqrt (v * (N : ℝ) + 1)) ^ 2 := by ring
      _ = 4 * (v * (N : ℝ) + 1) := by rw [Real.sq_sqrt hpos]
  have h1 : 8 * v * (e + 2) ≤ 8 * v * (a + b + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hPoly : ((a + b) ^ 2 - 1) / 4 - 8 * v * (a + b + 4) =
      v * (N : ℝ) + (9 * v + 5 / 2) * a + 17 * v ^ 2 + 13 * v + 7 := by
    calc
      ((a + b) ^ 2 - 1) / 4 - 8 * v * (a + b + 4) =
          a ^ 2 / 4 + (b / 2 - 8 * v) * a + (b ^ 2 / 4 - 8 * v * b - 32 * v - 1 / 4) := by ring
      _ = v * (N : ℝ) + (9 * v + 5 / 2) * a + 17 * v ^ 2 + 13 * v + 7 := by
          rw [ha_sq]
          dsimp [b]
          ring
  have hNonnegTerm : 0 ≤ (9 * v + 5 / 2) * a := mul_nonneg (by positivity) ha_nonneg
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  linarith

private lemma quarter_sq_sub_one_le_pile_prod (e : ℕ) :
    (((e : ℝ) ^ 2 - 1) / 4) ≤ ((1 + e / 2 : ℕ) : ℝ) * ((1 + (e + 1) / 2 : ℕ) : ℝ) := by
  have hNat : e ^ 2 ≤ 4 * (1 + e / 2) * (1 + (e + 1) / 2) := by
    rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · have h1 : 2 * k / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2]
      have hring : 4 * (1 + k) * (1 + k) = (2 * k) ^ 2 + 8 * k + 4 := by ring
      omega
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2]
      have hring : 4 * (1 + k) * (1 + (k + 1)) = (2 * k + 1) ^ 2 + 8 * k + 7 := by ring
      omega
  have hCast : ((e : ℝ) ^ 2) ≤ 4 * ((1 + e / 2 : ℕ) : ℝ) * ((1 + (e + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hNat
  linarith

private lemma twoPile_relaxationEnergy_le_refFromSeq {X : Type u} [LayerSpace X]
    [HasChainArmWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X)
    (hγ : -(4 / 3 : ℝ) ≤ R.singletonCost) {u : ℕ → ℝ} (hu_bdd : BddAbove (u '' Set.Ici 1))
    {r N e : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hκr_pos : 0 < R.kernel r)
    (hExcl : R.IsExcludedSpan (refFromSeq u) N N) (he5 : 5 ≤ e) (heN : 2 * e + 10 ≤ N)
    (hQuad : (R.ceilingBudget u / R.kernel r) * (N : ℝ) ≤
      (((e : ℝ) ^ 2 - 1) / 4) - 8 * (R.ceilingBudget u / R.kernel r) * ((e : ℝ) + 2)) :
    ∃ P ∈ layerCompositions N (N - e), R.relaxationEnergy P ≤ refFromSeq u N := by
  let D : ℕ := N - e
  have hN1 : 1 ≤ N := by omega
  have hrD : r < D := by omega
  let i₀ : Fin D := ⟨0, by omega⟩
  let ir : Fin D := ⟨r, hrD⟩
  have hi₀_lt : i₀ < ir := Fin.lt_def.mpr hr1
  have hi₀_ne : i₀ ≠ ir := ne_of_lt hi₀_lt
  let P : Fin D → ℕ := fun k ↦
    if k = i₀ then 1 + e / 2 else if k = ir then 1 + (e + 1) / 2 else 1
  have hP_mem : P ∈ layerCompositions N D := by
    rw [mem_layerCompositions_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp [P]
      split_ifs <;> omega
    · have hSplit : ∀ k : Fin D, P k =
          1 + (if k = i₀ then e / 2 else 0) + (if k = ir then (e + 1) / 2 else 0) := by
        intro k
        dsimp [P]
        by_cases hk0 : k = i₀
        · subst hk0
          simp [hi₀_ne]
        · by_cases hkr : k = ir
          · subst hkr
            simp [hk0]
          · simp [hk0, hkr]
      calc
        ∑ k : Fin D, P k = ∑ k : Fin D,
            (1 + (if k = i₀ then e / 2 else 0) + (if k = ir then (e + 1) / 2 else 0)) :=
          Finset.sum_congr rfl fun k _ ↦ hSplit k
        _ = D + e / 2 + (e + 1) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        _ = N := by omega
  have hCostSum : (∑ k : Fin D, R.layerCost (P k)) ≤
      (N : ℝ) * max R.singletonCost 0 + 8 * R.ceilingBudget u * ((e : ℝ) + 2) := by
    have hir_mem : ir ∈ (Finset.univ : Finset (Fin D)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀_ne.symm, Finset.mem_univ ir⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hir_mem]
    have hPi₀ : P i₀ = 1 + e / 2 := by simp [P]
    have hPir : P ir = 1 + (e + 1) / 2 := by simp [P, hi₀_ne.symm]
    have hRest : (∑ k ∈ (Finset.univ.erase i₀).erase ir, R.layerCost (P k)) =
        ((D - 2 : ℕ) : ℝ) * R.singletonCost := by
      have hCongr : (∑ k ∈ (Finset.univ.erase i₀).erase ir, R.layerCost (P k)) =
          ∑ _k ∈ (Finset.univ.erase i₀).erase ir, R.singletonCost := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k ≠ ir := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [P, hk0, hkr, R.singletonCost_def]
      rw [hCongr, Finset.sum_const, Finset.card_erase_of_mem hir_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rfl
    have hBg : ((D - 2 : ℕ) : ℝ) * R.singletonCost ≤ (N : ℝ) * max R.singletonCost 0 := by
      calc
        ((D - 2 : ℕ) : ℝ) * R.singletonCost ≤ ((D - 2 : ℕ) : ℝ) * max R.singletonCost 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) * max R.singletonCost 0 := by
          refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
          exact Nat.cast_le.mpr (by omega)
    have hp1 : R.layerCost (1 + e / 2) ≤ 8 * R.ceilingBudget u * ((1 + e / 2 : ℕ) : ℝ) :=
      R.layerCost_le_eight_mul_ceilingBudget_of_ge_neg_four_thirds hValid hγ hu_bdd hN1 hExcl
        (by omega) (by omega)
    have hp2 : R.layerCost (1 + (e + 1) / 2) ≤
        8 * R.ceilingBudget u * ((1 + (e + 1) / 2 : ℕ) : ℝ) :=
      R.layerCost_le_eight_mul_ceilingBudget_of_ge_neg_four_thirds hValid hγ hu_bdd hN1 hExcl
        (by omega) (by omega)
    have hpSum : ((1 + e / 2 : ℕ) : ℝ) + ((1 + (e + 1) / 2 : ℕ) : ℝ) = (e : ℝ) + 2 := by
      have hNat : (1 + e / 2) + (1 + (e + 1) / 2) = e + 2 := by omega
      exact_mod_cast hNat
    have hpBoth : R.layerCost (1 + e / 2) + R.layerCost (1 + (e + 1) / 2) ≤
        8 * R.ceilingBudget u * ((e : ℝ) + 2) := by
      calc
        R.layerCost (1 + e / 2) + R.layerCost (1 + (e + 1) / 2) ≤
            8 * R.ceilingBudget u * ((1 + e / 2 : ℕ) : ℝ) +
              8 * R.ceilingBudget u * ((1 + (e + 1) / 2 : ℕ) : ℝ) :=
          add_le_add hp1 hp2
        _ = 8 * R.ceilingBudget u * (((1 + e / 2 : ℕ) : ℝ) + ((1 + (e + 1) / 2 : ℕ) : ℝ)) := by
          ring
        _ = 8 * R.ceilingBudget u * ((e : ℝ) + 2) := by rw [hpSum]
    rw [hPi₀, hPir, hRest]
    linarith
  have hPairLB : R.kernel r * (((e : ℝ) ^ 2 - 1) / 4) ≤
      ∑ i : Fin D, ∑ j ∈ Finset.Ioi i, R.kernel ((j : ℕ) - (i : ℕ)) * (P i : ℝ) * (P j : ℝ) := by
    have hTermNonneg : ∀ (i : Fin D), ∀ j ∈ Finset.Ioi i,
        0 ≤ R.kernel ((j : ℕ) - (i : ℕ)) * (P i : ℝ) * (P j : ℝ) := by
      intro i j hj
      have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      have hk_nn : 0 ≤ R.kernel ((j : ℕ) - (i : ℕ)) := R.kernel_nonneg _ (by omega)
      exact mul_nonneg (mul_nonneg hk_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hSingleI : ∑ j ∈ Finset.Ioi i₀,
        R.kernel ((j : ℕ) - (i₀ : ℕ)) * (P i₀ : ℝ) * (P j : ℝ) ≤
          ∑ i : Fin D, ∑ j ∈ Finset.Ioi i,
            R.kernel ((j : ℕ) - (i : ℕ)) * (P i : ℝ) * (P j : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg (hTermNonneg i)) (Finset.mem_univ i₀)
    have hSingleJ : R.kernel ((ir : ℕ) - (i₀ : ℕ)) * (P i₀ : ℝ) * (P ir : ℝ) ≤
        ∑ j ∈ Finset.Ioi i₀, R.kernel ((j : ℕ) - (i₀ : ℕ)) * (P i₀ : ℝ) * (P j : ℝ) :=
      Finset.single_le_sum (hTermNonneg i₀) (Finset.mem_Ioi.mpr hi₀_lt)
    have hEval : R.kernel ((ir : ℕ) - (i₀ : ℕ)) * (P i₀ : ℝ) * (P ir : ℝ) =
        R.kernel r * (((1 + e / 2 : ℕ) : ℝ) * ((1 + (e + 1) / 2 : ℕ) : ℝ)) := by
      have hPi₀ : P i₀ = 1 + e / 2 := by simp [P]
      have hPir : P ir = 1 + (e + 1) / 2 := by simp [P, hi₀_ne.symm]
      have hSubIdx : (ir : ℕ) - (i₀ : ℕ) = r := by simp [i₀, ir]
      rw [hSubIdx, hPi₀, hPir, mul_assoc]
    have hProd := mul_le_mul_of_nonneg_left (quarter_sq_sub_one_le_pile_prod e) hκr_pos.le
    linarith
  refine ⟨P, hP_mem, ?_⟩
  have hMulQuad := mul_le_mul_of_nonneg_left hQuad hκr_pos.le
  have hCancel : R.kernel r * (R.ceilingBudget u / R.kernel r) = R.ceilingBudget u :=
    mul_div_cancel₀ _ (ne_of_gt hκr_pos)
  have hQuadScaled : R.ceilingBudget u * (N : ℝ) ≤
      R.kernel r * (((e : ℝ) ^ 2 - 1) / 4) - 8 * R.ceilingBudget u * ((e : ℝ) + 2) := by
    calc
      R.ceilingBudget u * (N : ℝ) =
          R.kernel r * ((R.ceilingBudget u / R.kernel r) * (N : ℝ)) := by
        rw [← mul_assoc, hCancel]
      _ ≤ R.kernel r *
            ((((e : ℝ) ^ 2 - 1) / 4) - 8 * (R.ceilingBudget u / R.kernel r) * ((e : ℝ) + 2)) :=
        hMulQuad
      _ = R.kernel r * (((e : ℝ) ^ 2 - 1) / 4) - 8 * R.ceilingBudget u * ((e : ℝ) + 2) := by
        calc
          R.kernel r *
              ((((e : ℝ) ^ 2 - 1) / 4) - 8 * (R.ceilingBudget u / R.kernel r) * ((e : ℝ) + 2)) =
            R.kernel r * (((e : ℝ) ^ 2 - 1) / 4) -
              8 * (R.kernel r * (R.ceilingBudget u / R.kernel r)) * ((e : ℝ) + 2) := by ring
          _ = R.kernel r * (((e : ℝ) ^ 2 - 1) / 4) - 8 * R.ceilingBudget u * ((e : ℝ) + 2) := by
            rw [hCancel]
  have hRef := neg_refSup_mul_le_refFromSeq hu_bdd hN1
  rw [R.relaxationEnergy_def]
  have hBudgetExpand : R.ceilingBudget u * (N : ℝ) =
      refSup u * (N : ℝ) + (N : ℝ) * max R.singletonCost 0 := by
    rw [R.ceilingBudget_def]
    ring
  linarith

/-- General two-pile crossing bound at layer distance $r \in \{1, 2\}$: whenever $\gamma \ge -4/3$,
$(u_N)_{N \ge 1}$ is nonnegative and bounded above, and $\kappa(r) \ge \kappa_{\mathrm{lb}} > 0$,
setting $v' := w / \kappa_{\mathrm{lb}}$ yields
$N - \rho(N) \le 2\sqrt{v' N} + 35(v' + 1)$ for every $N \ge 300(v' + 1)$. -/
theorem BilinearLayerRelaxation.deficit_le_explicit_of_kernel_ge {X : Type u} [LayerSpace X]
    [HasChainArmWitness X] {R : BilinearLayerRelaxation} (hValid : R.IsLowerBoundOn X)
    (hγ : -(4 / 3 : ℝ) ≤ R.singletonCost) {u : ℕ → ℝ} (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N)
    (hu_bdd : BddAbove (u '' Set.Ici 1)) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {κ_lb : ℝ}
    (hκ_pos : 0 < κ_lb) (hκ : κ_lb ≤ R.kernel r) {N : ℕ}
    (hN_ge : 300 * (R.ceilingBudget u / κ_lb + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt ((R.ceilingBudget u / κ_lb) * (N : ℝ)) +
        35 * (R.ceilingBudget u / κ_lb + 1) := by
  let w : ℝ := R.ceilingBudget u
  let v' : ℝ := w / κ_lb
  have hw_nn : 0 ≤ w := R.ceilingBudget_nonneg (hu_nonneg 1 le_rfl) hu_bdd
  have hv'_nn : 0 ≤ v' := div_nonneg hw_nn hκ_pos.le
  have hκr_pos : 0 < R.kernel r := hκ_pos.trans_le hκ
  have hN1 : 1 ≤ N := by
    have : (300 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  by_cases hExcl : R.IsExcludedSpan (refFromSeq u) N N
  · let vr : ℝ := w / R.kernel r
    have hvr_nn : 0 ≤ vr := div_nonneg hw_nn hκr_pos.le
    have hvr_le : vr ≤ v' := div_le_div_of_nonneg_left hw_nn hκ_pos hκ
    have hN_vr : 300 * (vr + 1) ≤ (N : ℝ) := by linarith
    obtain ⟨he5, heN, hLo, hHi1, hHi2⟩ := twoPile_excess_bounds hvr_nn hN_vr
    let e : ℕ := ⌈2 * Real.sqrt (vr * (N : ℝ) + 1)⌉₊ + ⌈34 * vr⌉₊ + 5
    have hQuad : vr * (N : ℝ) ≤ (((e : ℝ) ^ 2 - 1) / 4) - 8 * vr * ((e : ℝ) + 2) :=
      twoPile_quadratic_crossing hvr_nn hLo hHi1
    obtain ⟨P, hP_mem, hP_le⟩ :=
      twoPile_relaxationEnergy_le_refFromSeq hValid hγ hu_bdd hr1 hr2 hκr_pos hExcl he5 heN hQuad
    have hNotExclD : ¬ R.IsExcludedSpan (refFromSeq u) N (N - e) :=
      R.not_isExcludedSpan_iff_exists.mpr ⟨P, hP_mem, hP_le⟩
    have hD_le_rho : N - e ≤ R.relaxationSpan (refFromSeq u) N :=
      R.le_relaxationSpan_of_not_isExcludedSpan (by omega) (Nat.sub_le N e) hNotExclD
    have hDef_le_e : ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤ (e : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hSqrt_mono : Real.sqrt (vr * (N : ℝ)) ≤ Real.sqrt (v' * (N : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvr_le (Nat.cast_nonneg N))
    linarith
  · rw [(R.relaxationSpan_eq_self_iff hN1).mpr hExcl, Nat.sub_self, Nat.cast_zero]
    have : 0 ≤ Real.sqrt (v' * (N : ℝ)) := Real.sqrt_nonneg _
    linarith

/-! ### Universal Square-Root Ceiling Above the Threshold -/

/-- Explicit square-root deficit bound above the threshold $\gamma > -1/2$ in the regime
$N \ge 300(v + 1)$: $N - \rho(N) \le 2\sqrt{v N} + 35(v + 1)$. -/
theorem BilinearLayerRelaxation.deficit_le_explicit_of_ge {X : Type u} [LayerSpace X]
    [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) {N : ℕ}
    (hN_ge : 300 * (R.ceilingRate u + 1) ≤ (N : ℝ)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + 35 * (R.ceilingRate u + 1) := by
  have hκ0_pos : 0 < R.nearestBound := R.nearestBound_pos (by linarith)
  have hκ1 : R.nearestBound ≤ R.kernel 1 := R.nearestBound_le_kernel_one hValid
  rw [R.ceilingRate_def] at hN_ge ⊢
  exact R.deficit_le_explicit_of_kernel_ge hValid (by linarith) hu_nonneg hu_bdd le_rfl
    (by decide) hκ0_pos hκ1 hN_ge

/-- Below the threshold size $N < 300(v + 1)$, the relaxation deficit trivially satisfies
$N - \rho(N) \le 300(v + 1)$. -/
theorem BilinearLayerRelaxation.deficit_le_explicit_of_lt {R : BilinearLayerRelaxation}
    {u : ℕ → ℝ} {N : ℕ} (hN_lt : (N : ℝ) < 300 * (R.ceilingRate u + 1)) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤ 300 * (R.ceilingRate u + 1) := by
  have hSub : ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le N _)
  exact hSub.trans hN_lt.le

/-- Uniform explicit ceiling across all sizes $N \in \mathbb{N}$ when $\gamma > -1/2$:
$N - \rho(N) \le 2\sqrt{v N} + 300(v + 1)$. -/
theorem BilinearLayerRelaxation.deficit_le_two_mul_sqrt_add_const {X : Type u} [LayerSpace X]
    [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) (N : ℕ) :
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
      2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + 300 * (R.ceilingRate u + 1) := by
  rcases le_or_gt (300 * (R.ceilingRate u + 1)) (N : ℝ) with hGe | hLt
  · have hExp := R.deficit_le_explicit_of_ge hValid hγ hu_nonneg hu_bdd hGe
    have hv_nn : 0 ≤ R.ceilingRate u :=
      R.ceilingRate_nonneg (by linarith) (hu_nonneg 1 le_rfl) hu_bdd
    linarith
  · have hTriv := R.deficit_le_explicit_of_lt hLt
    have hSqrt : 0 ≤ Real.sqrt (R.ceilingRate u * (N : ℝ)) := Real.sqrt_nonneg _
    linarith

/-- Above the threshold $\gamma > -1/2$, there exists a constant $C \in \mathbb{R}$ depending only
on $v$ such that $N - \rho(N) \le 2\sqrt{v N} + C$ for every $N \in \mathbb{N}$. -/
theorem BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add {X : Type u} [LayerSpace X]
    [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    ∃ C : ℝ, ∀ N : ℕ,
      ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + C :=
  ⟨300 * (R.ceilingRate u + 1), R.deficit_le_two_mul_sqrt_add_const hValid hγ hu_nonneg hu_bdd⟩

/-- Above the threshold $\gamma > -1/2$, the certified span deficit satisfies
$N - \rho(N) = O(\sqrt{N})$ as $N \to \infty$. -/
theorem BilinearLayerRelaxation.deficit_isBigO_sqrt {X : Type u} [LayerSpace X]
    [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.sqrt (N : ℝ)) := by
  obtain ⟨C, hC⟩ := R.exists_deficit_le_two_mul_sqrt_add hValid hγ hu_nonneg hu_bdd
  have hv_nn : 0 ≤ R.ceilingRate u :=
    R.ceilingRate_nonneg (by linarith) (hu_nonneg 1 le_rfl) hu_bdd
  refine Asymptotics.IsBigO.of_bound (2 * Real.sqrt (R.ceilingRate u) + max C 0) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hDef_nn : 0 ≤ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hN1)
  rw [Real.norm_of_nonneg hDef_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
        2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + C := hC N
    _ = 2 * Real.sqrt (R.ceilingRate u) * Real.sqrt (N : ℝ) + C := by
      rw [Real.sqrt_mul hv_nn, mul_assoc]
    _ ≤ 2 * Real.sqrt (R.ceilingRate u) * Real.sqrt (N : ℝ) + max C 0 * Real.sqrt (N : ℝ) := by
      have hCmax : C ≤ max C 0 * 1 := by simp
      have hMul : max C 0 * 1 ≤ max C 0 * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hSqrt_ge1 (le_max_right C 0)
      linarith
    _ = (2 * Real.sqrt (R.ceilingRate u) + max C 0) * Real.sqrt (N : ℝ) := by ring

/-- Above the threshold $\gamma > -1/2$, for every $0 < \delta < 1/2$ the certified span deficit
satisfies $N - \rho(N) = o(N^{1 - \delta})$ as $N \to \infty$. -/
theorem BilinearLayerRelaxation.deficit_isLittleO_rpow_one_sub {X : Type u} [LayerSpace X]
    [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    (fun N : ℕ ↦ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - δ)) := by
  obtain ⟨C, hC⟩ := R.exists_deficit_le_two_mul_sqrt_add hValid hγ hu_nonneg hu_bdd
  have hv_nn : 0 ≤ R.ceilingRate u :=
    R.ceilingRate_nonneg (by linarith) (hu_nonneg 1 le_rfl) hu_bdd
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hUpperTendsto : Filter.Tendsto
        (fun N : ℕ ↦ 2 * Real.sqrt (R.ceilingRate u) * (N : ℝ) ^ (-(1 / 2 - δ)) +
          max C 0 * (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
      have hT1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 - δ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - δ)).comp tendsto_natCast_atTop_atTop
      have hT2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-δ)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
      simpa using (hT1.const_mul (2 * Real.sqrt (R.ceilingRate u))).add (hT2.const_mul (max C 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTendsto ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hNpos _).le
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      have hDenPos : 0 < (N : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hNpos _
      have hTerm1 : Real.sqrt (N : ℝ) / (N : ℝ) ^ (1 - δ) = (N : ℝ) ^ (-(1 / 2 - δ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hNpos]
        congr 1
        ring
      have hTerm2 : (1 : ℝ) / (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) ^ (-δ) := by
        rw [one_div, ← Real.rpow_neg hNpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
      calc
        ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) / (N : ℝ) ^ (1 - δ) ≤
            (2 * Real.sqrt (R.ceilingRate u * (N : ℝ)) + max C 0) / (N : ℝ) ^ (1 - δ) := by
          refine div_le_div_of_nonneg_right ?_ hDenPos.le
          have hCmax : C ≤ max C 0 := le_max_left C 0
          linarith [hC N]
        _ = 2 * Real.sqrt (R.ceilingRate u) * (Real.sqrt (N : ℝ) / (N : ℝ) ^ (1 - δ)) +
              max C 0 * ((1 : ℝ) / (N : ℝ) ^ (1 - δ)) := by
          rw [Real.sqrt_mul hv_nn]
          ring
        _ ≤ 2 * Real.sqrt (R.ceilingRate u) * (N : ℝ) ^ (-(1 / 2 - δ)) +
              max C 0 * (N : ℝ) ^ (-δ) := by
          rw [hTerm1]
          have hMul := mul_le_mul_of_nonneg_left hTerm2 (le_max_right C 0)
          linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1 hZero
    exact absurd hZero (ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _))

/-- Above the threshold $\gamma > -1/2$, for every $0 < \delta < 1/2$ no positive constant $c > 0$
can satisfy $N - \rho(N) \ge c N^{1 - \delta}$ infinitely often. -/
theorem BilinearLayerRelaxation.not_exists_frequently_rpow_one_sub_le_deficit {X : Type u}
    [LayerSpace X] [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hγ : -1 / 2 < R.singletonCost) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ N : ℕ in Filter.atTop,
        c * (N : ℝ) ^ (1 - δ) ≤ ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) := by
  rintro ⟨c, hc_pos, hFreq⟩
  have hLittleO := R.deficit_isLittleO_rpow_one_sub hValid hγ hu_nonneg hu_bdd hδ0 hδ
  have hEv := hLittleO.bound (by positivity : 0 < c / 2)
  have hCombined : ∃ᶠ N : ℕ in Filter.atTop, False := by
    refine hFreq.mp ?_
    filter_upwards [hEv, Filter.eventually_ge_atTop 1] with N hSmall hN1 hLarge
    have hRpowPos : 0 < (N : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hRpowPos.le] at hSmall
    have : c * (N : ℝ) ^ (1 - δ) ≤ (c / 2) * (N : ℝ) ^ (1 - δ) := hLarge.trans hSmall
    have : c ≤ c / 2 := le_of_mul_le_mul_right this hRpowPos
    linarith
  exact (Filter.frequently_false Filter.atTop) hCombined

/-- For a normalized valid relaxation ($\gamma = 0$), $v = \bar{u}$ and there exists
$C \in \mathbb{R}$ with $N - \rho(N) \le 2\sqrt{\bar{u}\, N} + C$ for every $N \in \mathbb{N}$. -/
theorem BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_refSup_add {X : Type u}
    [LayerSpace X] [HasPairWitness X] [HasChainArmWitness X] {R : BilinearLayerRelaxation}
    (hValid : R.IsLowerBoundOn X) (hNorm : R.IsNormalized) {u : ℕ → ℝ}
    (hu_nonneg : ∀ N, 1 ≤ N → 0 ≤ u N) (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    R.ceilingRate u = refSup u ∧
      ∃ C : ℝ, ∀ N : ℕ,
        ((N - R.relaxationSpan (refFromSeq u) N : ℕ) : ℝ) ≤
          2 * Real.sqrt (refSup u * (N : ℝ)) + C := by
  have hv : R.ceilingRate u = refSup u := R.ceilingRate_of_isNormalized hNorm u
  have hγ : -1 / 2 < R.singletonCost := by
    rw [R.isNormalized_iff.mp hNorm]
    norm_num
  obtain ⟨C, hC⟩ := R.exists_deficit_le_two_mul_sqrt_add hValid hγ hu_nonneg hu_bdd
  exact ⟨hv, C, fun N ↦ hv ▸ hC N⟩

/-! ### Behaviour of the Rate Constant on $\gamma \ge 0$ -/

/-- Whenever $\bar{u} \ge 1/2$, the map $\gamma \mapsto (\bar{u} + \gamma) / (1 + 2\gamma)$
is antitone on $[0, \infty)$. -/
theorem antitoneOn_ceilingRate_of_half_le {ub : ℝ} (hub : 1 / 2 ≤ ub) :
    AntitoneOn (fun γ : ℝ ↦ (ub + γ) / (1 + 2 * γ)) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  have h1 : 0 < 1 + 2 * γ₁ := by
    have : 0 ≤ γ₁ := Set.mem_Ici.mp hγ₁
    linarith
  have h2 : 0 < 1 + 2 * γ₂ := by
    have : 0 ≤ γ₂ := Set.mem_Ici.mp hγ₂
    linarith
  rw [div_le_div_iff₀ h2 h1]
  have hId : (ub + γ₁) * (1 + 2 * γ₂) - (ub + γ₂) * (1 + 2 * γ₁) =
      (2 * ub - 1) * (γ₂ - γ₁) := by ring
  have hProd : 0 ≤ (2 * ub - 1) * (γ₂ - γ₁) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- For every nonnegative singleton cost $\gamma \ge 0$ and bounded-above reference sequence with
$u_1 \ge 0$, the ceiling rate satisfies $v \le \max(\bar{u}, 1/2)$. -/
theorem BilinearLayerRelaxation.ceilingRate_le_max_refSup_half {R : BilinearLayerRelaxation}
    {u : ℕ → ℝ} (hγ : 0 ≤ R.singletonCost) (hu1 : 0 ≤ u 1)
    (hu_bdd : BddAbove (u '' Set.Ici 1)) :
    R.ceilingRate u ≤ max (refSup u) (1 / 2) := by
  have hv_nn : 0 ≤ R.ceilingRate u := R.ceilingRate_nonneg (by linarith) hu1 hu_bdd
  rw [← abs_of_nonneg hv_nn]
  refine abs_le.mpr ⟨by linarith [le_max_right (refSup u) (1 / 2)], ?_⟩
  rw [R.ceilingRate_def, R.ceilingBudget_def, R.nearestBound_def, max_eq_left hγ]
  have hDenPos : 0 < 1 + 2 * R.singletonCost := by linarith
  rw [div_le_iff₀ hDenPos]
  have hM1 : refSup u ≤ max (refSup u) (1 / 2) := le_max_left _ _
  have hM2 : 1 / 2 ≤ max (refSup u) (1 / 2) := le_max_right _ _
  have hMul : R.singletonCost ≤ max (refSup u) (1 / 2) * (2 * R.singletonCost) := by
    calc
      R.singletonCost = (1 / 2) * (2 * R.singletonCost) := by ring
      _ ≤ max (refSup u) (1 / 2) * (2 * R.singletonCost) :=
        mul_le_mul_of_nonneg_right hM2 (by positivity)
  linarith

/-! ### Sharpness at the Threshold $\gamma = -1/2$ -/

/-- Concrete configuration space realizing the endpoint breakdown at $\gamma = -1/2$:
single-layer configurations $A_N$ ($N \ge 1$) of energy $-2N + 3/2$, the adjacent-pair witness
of profile $(1, 1)$ and energy $-1$, and for each $n \ge 2$ the $2n$-layer chain-with-arm witness
of profile `chainArmPop n` and energy $-(3n - 2)$. -/
inductive ThresholdCluster : Type
  /-- Single-layer configuration $A_N$ ($N \ge 1$) with population $(N)$ and energy $-2N + 3/2$. -/
  | singleLayer (N : ℕ) (hN : 1 ≤ N)
  /-- Two-layer singleton pair with profile $(1, 1)$ and energy $-1$. -/
  | pairWitness
  /-- Chain-with-arm configuration ($n \ge 2$) on $2n$ layers with profile `chainArmPop n` and
  energy $-(3n - 2)$. -/
  | chainArm (n : ℕ) (hn : 2 ≤ n)

/-- Configuration-space instance on `ThresholdCluster`. -/
noncomputable instance instLayerSpaceThresholdCluster : LayerSpace ThresholdCluster where
  energy
    | .singleLayer N _ => -2 * (N : ℝ) + 3 / 2
    | .pairWitness => -1
    | .chainArm n _ => -(3 * (n : ℝ) - 2)
  span
    | .singleLayer _ _ => 1
    | .pairWitness => 2
    | .chainArm n _ => 2 * n
  layerPop
    | .singleLayer N _ => fun _ ↦ N
    | .pairWitness => fun _ ↦ 1
    | .chainArm n _ => chainArmPop n
  span_pos
    | .singleLayer _ _ => le_rfl
    | .pairWitness => by decide
    | .chainArm _ hn => by dsimp; omega
  layerPop_pos
    | .singleLayer _ hN => fun _ ↦ hN
    | .pairWitness => fun _ ↦ le_rfl
    | .chainArm _ hn => one_le_chainArmPop hn

/-- `ThresholdCluster` satisfies the adjacent-pair witness axiom `(W1)`. -/
instance instHasPairWitnessThresholdCluster : HasPairWitness ThresholdCluster where
  exists_pair_witness := by
    exact ⟨.pairWitness, rfl, fun _ ↦ rfl, le_rfl⟩

/-- `ThresholdCluster` satisfies the chain-with-arm witness axiom `(W2)`. -/
instance instHasChainArmWitnessThresholdCluster : HasChainArmWitness ThresholdCluster where
  exists_chain_arm_witness := by
    intro n hn
    exact ⟨.chainArm n hn, rfl, fun _ ↦ rfl, le_rfl⟩

/-- Endpoint relaxation $(g, \kappa)$ with $g(n) = -2n + 3/2$ and $\kappa \equiv 0$, having
singleton cost $\gamma = -1/2$. -/
noncomputable def thresholdRelaxation : BilinearLayerRelaxation where
  layerCost n := -2 * (n : ℝ) + 3 / 2
  kernel _ := 0
  kernel_nonneg _ _ := le_rfl

/-- Unfolding equation for `thresholdRelaxation`. -/
theorem thresholdRelaxation_def :
    thresholdRelaxation =
      { layerCost := fun n ↦ -2 * (n : ℝ) + 3 / 2
        kernel := fun _ ↦ 0
        kernel_nonneg := fun _ _ ↦ le_rfl } := by
  rfl

/-- The singleton cost of `thresholdRelaxation` equals $-1/2$. -/
@[simp, grind =]
theorem singletonCost_thresholdRelaxation :
    thresholdRelaxation.singletonCost = -1 / 2 := by
  rw [BilinearLayerRelaxation.singletonCost_def, thresholdRelaxation_def]
  norm_num

/-- On any profile $n : \mathrm{Fin}\, D \to \mathbb{N}$, `thresholdRelaxation` evaluates to
$-2 \sum_k n_k + \frac{3}{2} D$. -/
theorem relaxationEnergy_thresholdRelaxation {D : ℕ} (n : Fin D → ℕ) :
    thresholdRelaxation.relaxationEnergy n =
      -2 * ((∑ k : Fin D, n k : ℕ) : ℝ) + (3 / 2 : ℝ) * (D : ℝ) := by
  rw [BilinearLayerRelaxation.relaxationEnergy_def, thresholdRelaxation_def]
  simp only [zero_mul, Finset.sum_const_zero, sub_zero]
  calc
    (∑ k : Fin D, (-2 * (n k : ℝ) + 3 / 2)) =
        (∑ k : Fin D, (-2 * (n k : ℝ))) + ∑ _k : Fin D, (3 / 2 : ℝ) := Finset.sum_add_distrib
    _ = -2 * (∑ k : Fin D, (n k : ℝ)) + (3 / 2 : ℝ) * (D : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = -2 * ((∑ k : Fin D, n k : ℕ) : ℝ) + (3 / 2 : ℝ) * (D : ℝ) := by
      rw [Nat.cast_sum]

/-- `thresholdRelaxation` is valid (with equality) on `ThresholdCluster`. -/
theorem isLowerBoundOn_thresholdRelaxation :
    thresholdRelaxation.IsLowerBoundOn ThresholdCluster := by
  rw [BilinearLayerRelaxation.isLowerBoundOn_iff]
  rintro (⟨N, hN⟩ | _ | ⟨n, hn⟩)
  · change thresholdRelaxation.relaxationEnergy (fun _ : Fin 1 ↦ N) ≤ -2 * (N : ℝ) + 3 / 2
    rw [relaxationEnergy_thresholdRelaxation]
    simp
  · change thresholdRelaxation.relaxationEnergy (fun _ : Fin 2 ↦ 1) ≤ -1
    rw [relaxationEnergy_thresholdRelaxation]
    norm_num
  · change thresholdRelaxation.relaxationEnergy (chainArmPop n) ≤ -(3 * (n : ℝ) - 2)
    rw [relaxationEnergy_thresholdRelaxation, sum_chainArmPop hn]
    have h1 : 1 ≤ 3 * n := by omega
    rw [Nat.cast_sub h1]
    push_cast
    linarith

/-- Per-unit-size reference sequence $u_N = 2 - \frac{3}{2N}$ ($N \ge 1$) and $u_0 = 0$ realizing
$V_{\mathrm{ref}}(N) = -2N + 3/2$ at the endpoint $\gamma = -1/2$. -/
noncomputable def thresholdRefSeq (N : ℕ) : ℝ :=
  if N = 0 then 0 else 2 - 3 / (2 * (N : ℝ))

/-- Unfolding equation for `thresholdRefSeq`. -/
theorem thresholdRefSeq_def (N : ℕ) :
    thresholdRefSeq N = if N = 0 then 0 else 2 - 3 / (2 * (N : ℝ)) := by
  rfl

/-- For every $N \ge 1$, $V_{\mathrm{ref}}(N) = -u_N N = -2N + 3/2$. -/
theorem refFromSeq_thresholdRefSeq {N : ℕ} (hN : 1 ≤ N) :
    refFromSeq thresholdRefSeq N = -2 * (N : ℝ) + 3 / 2 := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  rw [refFromSeq_apply]
  simp only [thresholdRefSeq_def, hN0, ↓reduceIte]
  field_simp
  ring

/-- Every term of `thresholdRefSeq` on $N \ge 1$ is nonnegative. -/
theorem thresholdRefSeq_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ thresholdRefSeq N := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  simp only [thresholdRefSeq_def, hN0, ↓reduceIte]
  have hDiv : 3 / (2 * (N : ℝ)) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- The sequence `thresholdRefSeq` is bounded above by $2$ on $\{N \ge 1\}$. -/
theorem bddAbove_thresholdRefSeq : BddAbove (thresholdRefSeq '' Set.Ici 1) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  have hN1 : 1 ≤ N := Set.mem_Ici.mp hN
  have hN0 : N ≠ 0 := by omega
  simp only [thresholdRefSeq_def, hN0, ↓reduceIte]
  have hPos : 0 < 3 / (2 * (N : ℝ)) := by
    have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    positivity
  linarith

/-- The reference $V_{\mathrm{ref}}(N) = -u_N N$ associated with `thresholdRefSeq` is sound on
`ThresholdCluster`. -/
theorem isSoundRefOn_thresholdRefSeq :
    IsSoundRefOn ThresholdCluster (refFromSeq thresholdRefSeq) := by
  refine isSoundRefOn_of_exists_energy_le fun N hN ↦ ⟨.singleLayer N hN, ?_, ?_⟩
  · rw [configSize_def]
    change (∑ _ : Fin 1, N) = N
    simp
  · rw [refFromSeq_thresholdRefSeq hN]
    change -2 * (N : ℝ) + 3 / 2 ≤ -2 * (N : ℝ) + 3 / 2
    exact le_rfl

/-- For every size $N \ge 1$, `thresholdRelaxation` excludes all spans $D \ge 2$ and leaves only
$D = 1$, giving $\rho(N) = 1$. -/
theorem relaxationSpan_thresholdRelaxation {N : ℕ} (hN : 1 ≤ N) :
    thresholdRelaxation.relaxationSpan (refFromSeq thresholdRefSeq) N = 1 := by
  have hNot1 : ¬ thresholdRelaxation.IsExcludedSpan (refFromSeq thresholdRefSeq) N 1 := by
    rw [BilinearLayerRelaxation.not_isExcludedSpan_iff_exists]
    refine ⟨fun _ : Fin 1 ↦ N, ?_, ?_⟩
    · rw [layerCompositions_one hN]
      exact Finset.mem_singleton_self _
    · rw [relaxationEnergy_thresholdRelaxation, refFromSeq_thresholdRefSeq hN]
      simp
  have hGe1 : 1 ≤ thresholdRelaxation.relaxationSpan (refFromSeq thresholdRefSeq) N :=
    thresholdRelaxation.le_relaxationSpan_of_not_isExcludedSpan le_rfl hN hNot1
  have hExclGe2 : ∀ D : ℕ, 2 ≤ D →
      thresholdRelaxation.IsExcludedSpan (refFromSeq thresholdRefSeq) N D := by
    intro D hD2
    rw [BilinearLayerRelaxation.isExcludedSpan_iff]
    intro n hn
    have hsum : ∑ k : Fin D, n k = N := (mem_layerCompositions_iff.mp hn).2
    rw [refFromSeq_thresholdRefSeq hN, relaxationEnergy_thresholdRelaxation, hsum]
    have hDR : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD2
    linarith
  refine le_antisymm ?_ hGe1
  by_contra! hGt1
  exact (thresholdRelaxation.not_isExcludedSpan_relaxationSpan hGe1) (hExclGe2 _ hGt1)

/-- Sharpness of the singleton-cost threshold $\gamma = -1/2$ in the abstract witness-axiom class:
there exist a configuration space satisfying `(W1)` and `(W2)`, a valid separable bilinear layer
relaxation with $\gamma = -1/2$, and a nonnegative bounded-above sound reference sequence for which
the relaxation deficit is $N - \rho(N) = N - 1$ for every $N \ge 2$. -/
theorem exists_sharp_threshold_linear_deficit :
    ∃ (X : Type) (_ : LayerSpace X) (R : BilinearLayerRelaxation) (u : ℕ → ℝ),
      HasPairWitness X ∧ HasChainArmWitness X ∧
      R.IsLowerBoundOn X ∧ R.singletonCost = -1 / 2 ∧
      (∀ N : ℕ, 1 ≤ N → 0 ≤ u N) ∧ BddAbove (u '' Set.Ici 1) ∧
      IsSoundRefOn X (refFromSeq u) ∧
      ∀ N : ℕ, 2 ≤ N → N - R.relaxationSpan (refFromSeq u) N = N - 1 := by
  refine ⟨ThresholdCluster, inferInstance, thresholdRelaxation, thresholdRefSeq,
    inferInstance, inferInstance, isLowerBoundOn_thresholdRelaxation,
    singletonCost_thresholdRelaxation, fun _ hN ↦ thresholdRefSeq_nonneg hN,
    bddAbove_thresholdRefSeq, isSoundRefOn_thresholdRefSeq, fun N hN2 ↦ ?_⟩
  rw [relaxationSpan_thresholdRelaxation (by omega : 1 ≤ N)]

end Papers.arxiv_2607_12134
