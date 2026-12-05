module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamdi Joudeh, Vincent Y. F. Tan, "On the
   Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity",
   arXiv:2610.05791 (v1), https://arxiv.org/abs/2610.05791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05791.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV-A: Modulo-Additive Channels

Formalizes Section IV-A of Hamdi Joudeh and Vincent Y. F. Tan,
*"On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity"*
(`arXiv:2610.05791v1`).

For a finite abelian group `G` of order $q = |G|$ and a noise distribution `N : PMF G`, the
modulo-additive channel $W(y \mid x) = N(y - x)$ (`moduloAdditiveChannel N`) has maximum noise
probability $N_{\max} = \max_{a \in G} N(a)$ (`noiseMax N`), mode set
$A = \{ a \in G : N(a) = N_{\max} \}$ (`noiseModeSet N`), and mode count $m = |A|$
(`noiseModeCount N`).

## Main results

- Basic properties of `noiseMax`, `noiseModeSet`, and `noiseModeCount`:
  - `Papers.arxiv_2610_05791.toReal_apply_le_noiseMax`,
    `Papers.arxiv_2610_05791.exists_mem_noiseModeSet`,
    `Papers.arxiv_2610_05791.noiseModeCount_pos`,
    `Papers.arxiv_2610_05791.one_le_card_mul_noiseMax`,
    `Papers.arxiv_2610_05791.noiseMax_pos`,
    `Papers.arxiv_2610_05791.noiseModeCount_mul_noiseMax_le_one`.
- Channel structure (`colMax`, $C_\infty(W)$, $Q^\star = U_G$, $\mathcal{Y}_x = x + A$, and
  $\mathcal{M}$):
  - `Papers.arxiv_2610_05791.colMax_moduloAdditiveChannel`:
    $\max_{x \in G} W(y \mid x) = N_{\max}$.
  - `Papers.arxiv_2610_05791.sumColMax_moduloAdditiveChannel`:
    $\sum_{y \in G} \max_{x \in G} W(y \mid x) = |G| N_{\max}$.
  - `Papers.arxiv_2610_05791.renyiCapacityInf_moduloAdditiveChannel`:
    $C_\infty(W) = \log(|G| N_{\max})$.
  - `Papers.arxiv_2610_05791.optimalOutputPMF_moduloAdditiveChannel`:
    $Q^\star = U_G$ (`PMF.uniformFintype G`).
  - `Papers.arxiv_2610_05791.mlOutputs_moduloAdditiveChannel`:
    $\mathcal{Y}_x = \{ y \in G : y - x \in A \}$.
  - `Papers.arxiv_2610_05791.mem_mlMinimizerSet_moduloAdditiveChannel_iff`:
    characterization of $(P, V) \in \mathcal{M}$.
- Mode-shift maximum-likelihood map and equal-mass condition:
  - `Papers.arxiv_2610_05791.isMLMap_sub_mode`,
    `Papers.arxiv_2610_05791.isEqualMassMLMap_sub_mode`,
    `Papers.arxiv_2610_05791.hasEqualMassMLMap_moduloAdditiveChannel`.
- Critical and threshold rates $R_\star = \log(q / m)$ and $R^\star = \log q$:
  - `Papers.arxiv_2610_05791.lowerCriticalRate_moduloAdditiveChannel`:
    $R_\star = \log(|G| / m)$.
  - `Papers.arxiv_2610_05791.upperThresholdRate_moduloAdditiveChannel`:
    $R^\star = \log |G|$.
  - `Papers.arxiv_2610_05791.upperThresholdRate_sub_lowerCriticalRate_moduloAdditiveChannel`:
    $R^\star - R_\star = \log m$.
  - `Papers.arxiv_2610_05791.lowerCriticalRate_eq_upperThresholdRate_of_noiseModeCount_eq_one`:
    unique-mode special case $m = 1 \Rightarrow R_\star = R^\star = \log |G|$ and
    $K_\infty(\log |G|) = \log(1 / N_{\max})$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_05791

variable {G : Type*}

/-! ### Part 1: Basic properties of `noiseMax`, `noiseModeSet`, and `noiseModeCount` -/

/-- For every element `a : G`, `(N a).toReal ≤ noiseMax N`. -/
theorem toReal_apply_le_noiseMax (N : PMF G) (a : G) :
    (N a).toReal ≤ noiseMax N := by
  rw [noiseMax_def]
  have htop : (⨆ a' : G, N a') ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun a' ↦ PMF.coe_le_one N a')
  exact ENNReal.toReal_mono htop (le_iSup (fun a' : G ↦ N a') a)

/-- `0 ≤ noiseMax N`. -/
@[simp]
theorem noiseMax_nonneg (N : PMF G) : 0 ≤ noiseMax N := by
  rw [noiseMax_def]
  exact ENNReal.toReal_nonneg

/-- On a finite type `G`, `noiseMax N` is attained at some element `a : G`. -/
theorem exists_toReal_apply_eq_noiseMax [Finite G] (N : PMF G) :
    ∃ a : G, (N a).toReal = noiseMax N := by
  cases nonempty_fintype G
  have : Nonempty G := N.support_nonempty.nonempty
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : G ↦ N a)
  refine ⟨a, ?_⟩
  rw [noiseMax_def]
  congr 1
  rw [← ha, Finset.sup'_univ_eq_ciSup]

/-- The mode set $A = \mathrm{noiseModeSet}\; N$ of any noise PMF `N` on a finite type `G` is
nonempty. -/
theorem exists_mem_noiseModeSet [Fintype G] (N : PMF G) :
    (noiseModeSet N).Nonempty := by
  obtain ⟨a, ha⟩ := exists_toReal_apply_eq_noiseMax N
  exact ⟨a, mem_noiseModeSet_iff.mpr ha⟩

/-- The number of modes $m = \mathrm{noiseModeCount}\; N$ is strictly positive. -/
theorem noiseModeCount_pos [Fintype G] (N : PMF G) :
    0 < noiseModeCount N := by
  rw [noiseModeCount_def]
  exact Finset.card_pos.mpr (exists_mem_noiseModeSet N)

/-- `noiseModeCount N ≠ 0`. -/
theorem noiseModeCount_ne_zero [Fintype G] (N : PMF G) :
    noiseModeCount N ≠ 0 :=
  (noiseModeCount_pos N).ne'

/-- The number of modes is at most $|G|$. -/
theorem noiseModeCount_le_card [Fintype G] (N : PMF G) :
    noiseModeCount N ≤ Fintype.card G := by
  rw [noiseModeCount_def]
  exact Finset.card_le_univ (noiseModeSet N)

/-- Since $\sum_{a \in G} N(a) = 1 \le |G| N_{\max}$, we have $1 \le |G| N_{\max}$. -/
theorem one_le_card_mul_noiseMax [Fintype G] (N : PMF G) :
    1 ≤ (Fintype.card G : ℝ) * noiseMax N := by
  calc
    (1 : ℝ) = ∑ a : G, (N a).toReal := (PMF.sum_toReal_eq_one N).symm
    _ ≤ ∑ _a : G, noiseMax N := Finset.sum_le_sum fun a _ ↦ toReal_apply_le_noiseMax N a
    _ = (Fintype.card G : ℝ) * noiseMax N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The maximum noise probability $N_{\max}$ is strictly positive. -/
theorem noiseMax_pos [Finite G] (N : PMF G) : 0 < noiseMax N := by
  cases nonempty_fintype G
  have : Nonempty G := N.support_nonempty.nonempty
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (one_le_card_mul_noiseMax N)) hcard.le

/-- Since $\sum_{a \in A} N(a) = m N_{\max} \le \sum_{a \in G} N(a) = 1$, we have
$m N_{\max} \le 1$. -/
theorem noiseModeCount_mul_noiseMax_le_one [Fintype G] (N : PMF G) :
    (noiseModeCount N : ℝ) * noiseMax N ≤ 1 := by
  calc
    (noiseModeCount N : ℝ) * noiseMax N
      = ∑ a ∈ noiseModeSet N, noiseMax N := by
          rw [Finset.sum_const, ← noiseModeCount_def, nsmul_eq_mul]
    _ = ∑ a ∈ noiseModeSet N, (N a).toReal :=
          Finset.sum_congr rfl fun a ha ↦ (mem_noiseModeSet_iff.mp ha).symm
    _ ≤ ∑ a ∈ (Finset.univ : Finset G), (N a).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := PMF.sum_toReal_eq_one N

/-! ### Part 2: Channel structure: `colMax`, $C_\infty(W)$, $Q^\star = U_G$, and $\mathcal{Y}_x$ -/

/-- Real transition probability `(moduloAdditiveChannel N x y).toReal = (N (y - x)).toReal`. -/
@[grind =]
theorem toReal_moduloAdditiveChannel_apply [AddGroup G] (N : PMF G) (x y : G) :
    (moduloAdditiveChannel N x y).toReal = (N (y - x)).toReal := by
  rw [moduloAdditiveChannel_apply]

/-- For every output $y \in G$, $\max_{x \in G} W(y \mid x) = N_{\max}$
(Section IV-A, line 521). -/
@[simp, grind =]
theorem colMax_moduloAdditiveChannel [AddGroup G] (N : PMF G) (y : G) :
    colMax (moduloAdditiveChannel N) y = noiseMax N := by
  rw [colMax_def, noiseMax_def]
  congr 1
  simp_rw [moduloAdditiveChannel_apply]
  exact (Equiv.subLeft y).iSup_comp (g := fun a : G ↦ N a)

/-- The sum of column maxima of `moduloAdditiveChannel N` equals $|G| N_{\max}$. -/
@[simp, grind =]
theorem sumColMax_moduloAdditiveChannel [AddGroup G] [Fintype G] (N : PMF G) :
    sumColMax (moduloAdditiveChannel N) = (Fintype.card G : ℝ) * noiseMax N := by
  rw [sumColMax_def]
  simp [colMax_moduloAdditiveChannel, nsmul_eq_mul]

/-- Order-infinity Rényi capacity $C_\infty(W) = \log(|G| N_{\max})$ of a modulo-additive channel
(Section IV-A, line 521). -/
theorem renyiCapacityInf_moduloAdditiveChannel [AddGroup G] [Fintype G] (N : PMF G) :
    renyiCapacityInf (moduloAdditiveChannel N) =
      Real.log ((Fintype.card G : ℝ) * noiseMax N) := by
  rw [renyiCapacityInf_def, sumColMax_moduloAdditiveChannel]

/-- For a modulo-additive channel on a finite group `G`, the optimal output distribution $Q^\star$
is the uniform distribution $U_G$ (`PMF.uniformFintype G`) (Section IV-A, line 521). -/
@[simp]
theorem optimalOutputPMF_moduloAdditiveChannel [AddGroup G] [Fintype G] (N : PMF G) :
    optimalOutputPMF (moduloAdditiveChannel N) = PMF.uniformFintype G := by
  ext y
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmax : noiseMax N ≠ 0 := (noiseMax_pos N).ne'
  have hval : Real.exp (-renyiCapacityInf (moduloAdditiveChannel N)) *
      colMax (moduloAdditiveChannel N) y = (Fintype.card G : ℝ)⁻¹ := by
    rw [Real.exp_neg, exp_renyiCapacityInf, sumColMax_moduloAdditiveChannel,
      colMax_moduloAdditiveChannel]
    field_simp [hcard, hmax]
  rw [optimalOutputPMF_apply, hval, PMF.uniformFintype_apply,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- For a modulo-additive channel, $\mathcal{Y}_x = \{ y \in G : y - x \in A \} = x + A$
(Section IV-A, line 521). -/
theorem mlOutputs_moduloAdditiveChannel [AddGroup G] [Fintype G]
    (N : PMF G) (x : G) :
    mlOutputs (moduloAdditiveChannel N) x = {y : G | y - x ∈ noiseModeSet N} := by
  ext y
  simp [mem_mlOutputs_iff, colMax_moduloAdditiveChannel, mem_noiseModeSet_iff]

/-- Membership in `mlOutputs (moduloAdditiveChannel N) x`. -/
@[grind =]
theorem mem_mlOutputs_moduloAdditiveChannel_iff [AddGroup G] [Fintype G]
    {N : PMF G} {x y : G} :
    y ∈ mlOutputs (moduloAdditiveChannel N) x ↔ y - x ∈ noiseModeSet N := by
  simp only [mlOutputs_moduloAdditiveChannel]
  rfl

/-- Characterization of the endpoint-line minimizer set $\mathcal{M}$ for a modulo-additive channel:
$(P, V) \in \mathcal{M}$ if and only if $PV = U_G$ and
$P(x) V(y \mid x) > 0 \Rightarrow y - x \in A$ (Section IV-A, line 521). -/
theorem mem_mlMinimizerSet_moduloAdditiveChannel_iff [AddGroup G] [Fintype G]
    {N : PMF G} {P : PMF G} {V : DiscreteChannel G G} :
    (P, V) ∈ mlMinimizerSet (moduloAdditiveChannel N) ↔
      channelOutputPMF P V = PMF.uniformFintype G ∧
        ∀ x y, 0 < (P x).toReal * (V x y).toReal → y - x ∈ noiseModeSet N := by
  simp [mem_mlMinimizerSet_iff, optimalOutputPMF_moduloAdditiveChannel]

/-! ### Part 3: Mode-shift ML map and equal-mass condition -/

/-- For any noise mode $a_0 \in A$, the shift map $\phi(y) = y - a_0$ is a maximum-likelihood map
for `moduloAdditiveChannel N` (Section IV-A, line 523). -/
theorem isMLMap_sub_mode [AddCommGroup G] [Fintype G]
    {N : PMF G} {a₀ : G} (ha₀ : a₀ ∈ noiseModeSet N) :
    IsMLMap (moduloAdditiveChannel N) (fun y ↦ y - a₀) := by
  rw [isMLMap_iff]
  intro y
  rw [toReal_moduloAdditiveChannel_apply, colMax_moduloAdditiveChannel, sub_sub_cancel]
  exact mem_noiseModeSet_iff.mp ha₀

/-- For any noise mode $a_0 \in A$, the shift map $\phi(y) = y - a_0$ satisfies the equal-mass
maximum-likelihood condition for `moduloAdditiveChannel N`
(Section IV-A, lines 523–524). -/
theorem isEqualMassMLMap_sub_mode [AddCommGroup G] [Fintype G]
    {N : PMF G} {a₀ : G} (ha₀ : a₀ ∈ noiseModeSet N) :
    IsEqualMassMLMap (moduloAdditiveChannel N) (fun y ↦ y - a₀) := by
  rw [isEqualMassMLMap_iff]
  refine ⟨isMLMap_sub_mode ha₀, fun x ↦ ?_⟩
  have hsum : (∑ y : G, ({y' : G | y' - a₀ = x}.indicator
      (colMax (moduloAdditiveChannel N)) y)) = noiseMax N := by
    rw [Finset.sum_eq_single (x + a₀)]
    · have hmem : x + a₀ ∈ {y' : G | y' - a₀ = x} := by simp [add_sub_cancel_right]
      rw [Set.indicator_of_mem hmem, colMax_moduloAdditiveChannel]
    · intro y _ hy
      have hnot : y ∉ {y' : G | y' - a₀ = x} := by
        intro h
        exact hy (eq_add_of_sub_eq h)
      exact Set.indicator_of_notMem hnot _
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, exp_renyiCapacityInf, sumColMax_moduloAdditiveChannel,
    mul_div_cancel_left₀ _ hcard]

/-- Every modulo-additive channel on a finite abelian group satisfies the equal-mass
maximum-likelihood condition `HasEqualMassMLMap` (Section IV-A, lines 523–524). -/
theorem hasEqualMassMLMap_moduloAdditiveChannel [AddCommGroup G] [Fintype G]
    (N : PMF G) :
    HasEqualMassMLMap (moduloAdditiveChannel N) := by
  rw [hasEqualMassMLMap_def]
  obtain ⟨a₀, ha₀⟩ := exists_mem_noiseModeSet N
  exact ⟨fun y ↦ y - a₀, isEqualMassMLMap_sub_mode ha₀⟩

/-! ### Part 4: Threshold rates $R_\star = \log(q / m)$ and $R^\star = \log q$ -/

/-- A probability mass function `p : PMF Y` supported on a subset `S : Finset Y` (in the sense that
`(p y).toReal = 0` for all `y ∉ S`) has Shannon entropy at most $\log |S|$. -/
theorem pmfShannonEntropyReal_le_log_card_of_support_subset {Y : Type*} [Fintype Y]
    {p : PMF Y} {S : Finset Y} (hS : ∀ y : Y, y ∉ S → (p y).toReal = 0) :
    pmfShannonEntropyReal p ≤ Real.log (S.card : ℝ) := by
  classical
  have hsumS : ∑ y ∈ S, (p y).toReal = 1 := by
    rw [← PMF.sum_toReal_eq_one p]
    exact Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ hS y hy
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    simp [hEmpty] at hsumS
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  let q : Y → ℝ := fun y ↦ if y ∈ S then (S.card : ℝ)⁻¹ else 0
  have hq0 : ∀ y : Y, 0 ≤ q y := fun y ↦ by
    dsimp [q]
    split_ifs <;> positivity
  have hq1 : ∑ y : Y, q y = 1 := by
    dsimp [q]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hsupp : ∀ y : Y, q y = 0 → (p y).toReal = 0 := fun y hqy ↦ by
    dsimp [q] at hqy
    by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte] at hqy
      exact False.elim (inv_ne_zero hcard_pos.ne' hqy)
    · exact hS y hy
  have hkl : 0 ≤ discreteKLDiv (fun y ↦ (p y).toReal) q :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hq0
      (PMF.sum_toReal_eq_one p) hq1 hsupp
  have hkl_eq : discreteKLDiv (fun y ↦ (p y).toReal) q =
      Real.log (S.card : ℝ) - pmfShannonEntropyReal p := by
    rw [discreteKLDiv_eq_sum, pmfShannonEntropyReal_def]
    have hterm : ∀ y : Y,
        (p y).toReal * Real.log ((p y).toReal / q y) =
          (p y).toReal * Real.log (S.card : ℝ) - Real.negMulLog (p y).toReal := by
      intro y
      by_cases hpy : (p y).toReal = 0
      · simp [hpy]
      · have hyS : y ∈ S := by
          by_contra hyS
          exact hpy (hS y hyS)
        have hpy_pos : 0 < (p y).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpy)
        dsimp [q]
        simp only [hyS, ↓reduceIte]
        rw [div_inv_eq_mul, Real.log_mul hpy_pos.ne' hcard_pos.ne', Real.negMulLog]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
  linarith

/-- For each input $x \in G$, the shifted mode finset $\{ y \in G : y - x \in A \}$ has cardinality
`noiseModeCount N`. -/
theorem card_filter_sub_mem_noiseModeSet [AddGroup G] [Fintype G] [DecidableEq G]
    (N : PMF G) (x : G) :
    (Finset.univ.filter (fun y : G ↦ y - x ∈ noiseModeSet N)).card = noiseModeCount N := by
  rw [noiseModeCount_def]
  refine Finset.card_bij (fun y _ ↦ y - x)
    (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    (fun y₁ _ y₂ _ h ↦ sub_left_injective h)
    (fun a ha ↦ ⟨a + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩,
      add_sub_cancel_right a x⟩)

/-- For any minimizer pair $(P, V) \in \mathcal{M}$ of `moduloAdditiveChannel N` and any input
$x \in G$ with $P(x) \ne 0$, the conditional output entropy satisfies
$H(V(\cdot \mid x)) \le \log m$. -/
theorem pmfShannonEntropyReal_le_log_noiseModeCount_of_mem_mlMinimizerSet
    [AddGroup G] [Fintype G]
    {N : PMF G} {P : PMF G} {V : DiscreteChannel G G}
    (hPV : (P, V) ∈ mlMinimizerSet (moduloAdditiveChannel N))
    {x : G} (hPx : P x ≠ 0) :
    pmfShannonEntropyReal (V x) ≤ Real.log (noiseModeCount N : ℝ) := by
  classical
  rw [← card_filter_sub_mem_noiseModeSet N x]
  refine pmfShannonEntropyReal_le_log_card_of_support_subset fun y hy ↦ ?_
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y)] at hy
  by_contra hVy
  have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
  have hVpos : 0 < (V x y).toReal :=
     lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hVy)
  have hmem := (mem_mlMinimizerSet_moduloAdditiveChannel_iff.mp hPV).2 x y (mul_pos hPpos hVpos)
  exact hy hmem

/-- Every pair $(P, V) \in \mathcal{M}$ for `moduloAdditiveChannel N` satisfies
$\log(|G| / m) \le I(P, V)$ (Section IV-A, lines 526–527). -/
theorem log_card_div_noiseModeCount_le_channelMutualInfoNat_of_mem_mlMinimizerSet
    [AddGroup G] [Fintype G]
    {N : PMF G} {P : PMF G} {V : DiscreteChannel G G}
    (hPV : (P, V) ∈ mlMinimizerSet (moduloAdditiveChannel N)) :
    Real.log ((Fintype.card G : ℝ) / (noiseModeCount N : ℝ)) ≤ channelMutualInfoNat P V := by
  have hPV' := mem_mlMinimizerSet_moduloAdditiveChannel_iff.mp hPV
  have hHout : pmfShannonEntropyReal (channelOutputPMF P V) = Real.log (Fintype.card G : ℝ) := by
    rw [hPV'.1]
    exact (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype G)).mpr rfl
  have hHcond : ∑ x : G, (P x).toReal * pmfShannonEntropyReal (V x) ≤
      Real.log (noiseModeCount N : ℝ) := by
    calc
      ∑ x : G, (P x).toReal * pmfShannonEntropyReal (V x)
        ≤ ∑ x : G, (P x).toReal * Real.log (noiseModeCount N : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            by_cases hPx : P x = 0
            · simp [hPx]
            · exact mul_le_mul_of_nonneg_left
                (pmfShannonEntropyReal_le_log_noiseModeCount_of_mem_mlMinimizerSet hPV hPx)
                ENNReal.toReal_nonneg
      _ = Real.log (noiseModeCount N : ℝ) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one P, one_mul]
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmode : (0 : ℝ) < (noiseModeCount N : ℝ) := Nat.cast_pos.mpr (noiseModeCount_pos N)
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hHout,
    Real.log_div hcard.ne' hmode.ne']
  linarith


/-- For any modulo-additive channel `moduloAdditiveChannel M` on a finite group `G`, a uniform
input distribution `PMF.uniformFintype G` induces a uniform output distribution
`PMF.uniformFintype G`. -/
@[simp]
theorem channelOutputPMF_uniformFintype_moduloAdditiveChannel
    [AddGroup G] [Fintype G] (M : PMF G) :
    channelOutputPMF (PMF.uniformFintype G) (moduloAdditiveChannel M) =
      PMF.uniformFintype G := by
  ext y
  rw [channelOutputPMF_apply_fintype, PMF.uniformFintype_apply]
  simp_rw [PMF.uniformFintype_apply, moduloAdditiveChannel_apply, ← Finset.mul_sum]
  have hsum : (∑ x : G, M (y - x)) = 1 := by
    change (∑ x : G, M (Equiv.subLeft y x)) = 1
    rw [(Equiv.subLeft y).sum_comp M]
    exact (tsum_fintype _).symm.trans M.tsum_coe
  rw [hsum, mul_one]

/-- Each row `moduloAdditiveChannel M x` of a modulo-additive channel has the same Shannon entropy
as the noise distribution `M`. -/
@[simp]
theorem pmfShannonEntropyReal_moduloAdditiveChannel
    [AddGroup G] [Fintype G] (M : PMF G) (x : G) :
    pmfShannonEntropyReal (moduloAdditiveChannel M x) = pmfShannonEntropyReal M := by
  rw [moduloAdditiveChannel_def]
  exact pmfShannonEntropyReal_map_of_injective M (add_left_injective x)

/-- Mutual information of `moduloAdditiveChannel M` under uniform input `PMF.uniformFintype G`:
$I(U_G, W_M) = \log |G| - H(M)$. -/
theorem channelMutualInfoNat_uniformFintype_moduloAdditiveChannel
    [AddGroup G] [Fintype G] (M : PMF G) :
    channelMutualInfoNat (PMF.uniformFintype G) (moduloAdditiveChannel M) =
      Real.log (Fintype.card G : ℝ) - pmfShannonEntropyReal M := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_uniformFintype_moduloAdditiveChannel,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype G)).mpr rfl]
  simp_rw [pmfShannonEntropyReal_moduloAdditiveChannel, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]

/-- The uniform weights $\frac{1}{m} \mathbf{1}_{a \in A}$ on the mode set $A$ sum to $1$ in
`ℝ≥0∞`. -/
theorem sum_modeUniform_weights [Fintype G] [DecidableEq G] (N : PMF G) :
    (∑ a : G, if a ∈ noiseModeSet N then (noiseModeCount N : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, ← noiseModeCount_def, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (noiseModeCount_ne_zero N))
      (ENNReal.natCast_ne_top _)]

/-- Uniform noise distribution on the mode set $A = \mathrm{noiseModeSet}\; N$, assigning mass
$1 / m$ to each $a \in A$ and $0$ outside $A$ (Section IV-A, line 528). -/
def modeUniformPMF [Fintype G] [DecidableEq G] (N : PMF G) : PMF G :=
  PMF.ofFintype
    (fun a : G ↦ if a ∈ noiseModeSet N then (noiseModeCount N : ℝ≥0∞)⁻¹ else 0)
    (sum_modeUniform_weights N)

/-- Definitional unfolding of `modeUniformPMF`. -/
lemma modeUniformPMF_def [Fintype G] [DecidableEq G] (N : PMF G) :
    modeUniformPMF N =
      PMF.ofFintype
        (fun a : G ↦ if a ∈ noiseModeSet N then (noiseModeCount N : ℝ≥0∞)⁻¹ else 0)
        (sum_modeUniform_weights N) := by rfl

/-- Evaluation of `modeUniformPMF N a`. -/
@[simp, grind =]
theorem modeUniformPMF_apply [Fintype G] [DecidableEq G] (N : PMF G) (a : G) :
    modeUniformPMF N a =
      if a ∈ noiseModeSet N then (noiseModeCount N : ℝ≥0∞)⁻¹ else 0 := by rfl

/-- Real evaluation of `(modeUniformPMF N a).toReal`. -/
@[grind =]
theorem toReal_modeUniformPMF_apply [Fintype G] [DecidableEq G] (N : PMF G) (a : G) :
    (modeUniformPMF N a).toReal =
      if a ∈ noiseModeSet N then (noiseModeCount N : ℝ)⁻¹ else 0 := by
  rw [modeUniformPMF_apply]
  split_ifs <;> simp

/-- The Shannon entropy of `modeUniformPMF N` is $\log m$. -/
@[simp]
theorem pmfShannonEntropyReal_modeUniformPMF [Fintype G] [DecidableEq G] (N : PMF G) :
    pmfShannonEntropyReal (modeUniformPMF N) = Real.log (noiseModeCount N : ℝ) := by
  rw [pmfShannonEntropyReal_def]
  have hterm : ∀ a : G,
      Real.negMulLog (modeUniformPMF N a).toReal =
        if a ∈ noiseModeSet N then
          (noiseModeCount N : ℝ)⁻¹ * Real.log (noiseModeCount N : ℝ)
        else 0 := by
    intro a
    rw [toReal_modeUniformPMF_apply]
    split_ifs with ha
    · rw [Real.negMulLog, Real.log_inv]
      ring
    · simp
  have hmode_ne : (noiseModeCount N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (noiseModeCount_ne_zero N)
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, ← noiseModeCount_def, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hmode_ne, one_mul]

/-- The lower-threshold auxiliary channel
$V_\star(y \mid x) = \frac{1}{m} \mathbf{1}\{ y - x \in A \}$
(Section IV-A, line 528). -/
def modeUniformChannel [AddGroup G] [Fintype G] [DecidableEq G] (N : PMF G) :
    DiscreteChannel G G :=
  moduloAdditiveChannel (modeUniformPMF N)

/-- Definitional unfolding of `modeUniformChannel`. -/
lemma modeUniformChannel_def [AddGroup G] [Fintype G] [DecidableEq G] (N : PMF G) :
    modeUniformChannel N = moduloAdditiveChannel (modeUniformPMF N) := by rfl

/-- Transition probability of `modeUniformChannel N`. -/
@[simp, grind =]
theorem modeUniformChannel_apply [AddGroup G] [Fintype G] [DecidableEq G]
    (N : PMF G) (x y : G) :
    modeUniformChannel N x y =
      if y - x ∈ noiseModeSet N then (noiseModeCount N : ℝ≥0∞)⁻¹ else 0 := by
  rw [modeUniformChannel_def, moduloAdditiveChannel_apply, modeUniformPMF_apply]

/-- The pair `(PMF.uniformFintype G, modeUniformChannel N)` belongs to the minimizer set
$\mathcal{M}$ of `moduloAdditiveChannel N` (Section IV-A, line 528). -/
theorem uniformFintype_modeUniformChannel_mem_mlMinimizerSet
    [AddGroup G] [Fintype G] [DecidableEq G] (N : PMF G) :
    (PMF.uniformFintype G, modeUniformChannel N) ∈
      mlMinimizerSet (moduloAdditiveChannel N) := by
  rw [mem_mlMinimizerSet_moduloAdditiveChannel_iff, modeUniformChannel_def]
  refine ⟨channelOutputPMF_uniformFintype_moduloAdditiveChannel (modeUniformPMF N), ?_⟩
  intro x y hpos
  rw [toReal_moduloAdditiveChannel_apply, toReal_modeUniformPMF_apply] at hpos
  by_contra hnot
  simp only [hnot, ↓reduceIte, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The pair `(PMF.uniformFintype G, modeUniformChannel N)` achieves mutual information
$\log(|G| / m)$ (Section IV-A, lines 527–528). -/
theorem channelMutualInfoNat_uniformFintype_modeUniformChannel
    [AddGroup G] [Fintype G] [DecidableEq G] (N : PMF G) :
    channelMutualInfoNat (PMF.uniformFintype G) (modeUniformChannel N) =
      Real.log ((Fintype.card G : ℝ) / (noiseModeCount N : ℝ)) := by
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmode : (0 : ℝ) < (noiseModeCount N : ℝ) := Nat.cast_pos.mpr (noiseModeCount_pos N)
  rw [modeUniformChannel_def, channelMutualInfoNat_uniformFintype_moduloAdditiveChannel,
    pmfShannonEntropyReal_modeUniformPMF, Real.log_div hcard.ne' hmode.ne']

/-- For any noise mode $a_0 \in A$, the deterministic mode-shift channel
$V^\star(x) = \mathrm{PMF.pure}(x + a_0)$ coincides with `moduloAdditiveChannel (PMF.pure a₀)`. -/
theorem moduloAdditiveChannel_pure_eq [AddCommGroup G] (a₀ : G) :
    moduloAdditiveChannel (PMF.pure a₀) = fun x : G ↦ PMF.pure (x + a₀) := by
  funext x
  rw [moduloAdditiveChannel_def]
  dsimp only
  rw [PMF.pure_map, add_comm]

/-- For any noise mode $a_0 \in A$, the pair `(PMF.uniformFintype G, fun x ↦ PMF.pure (x + a₀))`
belongs to the minimizer set $\mathcal{M}$ of `moduloAdditiveChannel N`. -/
theorem uniformFintype_pure_add_mem_mlMinimizerSet
    [AddCommGroup G] [Fintype G]
    {N : PMF G} {a₀ : G} (ha₀ : a₀ ∈ noiseModeSet N) :
    (PMF.uniformFintype G, fun x : G ↦ PMF.pure (x + a₀)) ∈
      mlMinimizerSet (moduloAdditiveChannel N) := by
  classical
  rw [← moduloAdditiveChannel_pure_eq a₀, mem_mlMinimizerSet_moduloAdditiveChannel_iff]
  refine ⟨channelOutputPMF_uniformFintype_moduloAdditiveChannel (PMF.pure a₀), ?_⟩
  intro x y hpos
  rw [toReal_moduloAdditiveChannel_apply, PMF.pure_apply] at hpos
  by_cases hya : y - x = a₀
  · rwa [hya]
  · simp only [hya, ↓reduceIte, ENNReal.toReal_zero, mul_zero] at hpos
    exact False.elim (lt_irrefl 0 hpos)

/-- For any $a_0 \in G$, the deterministic shift channel `fun x ↦ PMF.pure (x + a₀)` under uniform
input `PMF.uniformFintype G` achieves mutual information $\log |G|$. -/
theorem channelMutualInfoNat_uniformFintype_pure_add
    [AddCommGroup G] [Fintype G] (a₀ : G) :
    channelMutualInfoNat (PMF.uniformFintype G) (fun x : G ↦ PMF.pure (x + a₀)) =
      Real.log (Fintype.card G : ℝ) := by
  rw [← moduloAdditiveChannel_pure_eq a₀,
    channelMutualInfoNat_uniformFintype_moduloAdditiveChannel,
    pmfShannonEntropyReal_pure, sub_zero]

/-- Lower critical rate $R_\star = \log(|G| / m)$ of a modulo-additive channel
(Section IV-A, line 530). -/
theorem lowerCriticalRate_moduloAdditiveChannel
    [AddCommGroup G] [Fintype G] (N : PMF G) :
    lowerCriticalRate (moduloAdditiveChannel N) =
      Real.log ((Fintype.card G : ℝ) / (noiseModeCount N : ℝ)) := by
  classical
  rw [lowerCriticalRate_def]
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨(PMF.uniformFintype G, modeUniformChannel N),
      uniformFintype_modeUniformChannel_mem_mlMinimizerSet N,
      channelMutualInfoNat_uniformFintype_modeUniformChannel N⟩
    rintro _ ⟨PV, -, rfl⟩
    exact channelMutualInfoNat_nonneg PV.1 PV.2
  · refine le_csInf ⟨_, ⟨(PMF.uniformFintype G, modeUniformChannel N),
      uniformFintype_modeUniformChannel_mem_mlMinimizerSet N, rfl⟩⟩ ?_
    rintro _ ⟨⟨P, V⟩, hPV, rfl⟩
    exact log_card_div_noiseModeCount_le_channelMutualInfoNat_of_mem_mlMinimizerSet hPV

/-- Upper threshold rate $R^\star = \log |G|$ of a modulo-additive channel
(Section IV-A, line 530). -/
theorem upperThresholdRate_moduloAdditiveChannel
    [AddCommGroup G] [Fintype G] (N : PMF G) :
    upperThresholdRate (moduloAdditiveChannel N) = Real.log (Fintype.card G : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := exists_mem_noiseModeSet N
  rw [upperThresholdRate_def]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨(PMF.uniformFintype G, fun x : G ↦ PMF.pure (x + a₀)),
      uniformFintype_pure_add_mem_mlMinimizerSet ha₀, rfl⟩⟩ ?_
    rintro _ ⟨⟨P, V⟩, _, rfl⟩
    exact channelMutualInfoNat_le_log_card_left P V
  · refine le_csSup ⟨Real.log (Fintype.card G : ℝ), ?_⟩
      ⟨(PMF.uniformFintype G, fun x : G ↦ PMF.pure (x + a₀)),
        uniformFintype_pure_add_mem_mlMinimizerSet ha₀,
        channelMutualInfoNat_uniformFintype_pure_add a₀⟩
    rintro _ ⟨⟨P, V⟩, _, rfl⟩
    exact channelMutualInfoNat_le_log_card_left P V

/-- The length of the common linear segment $[R_\star, R^\star]$ of a modulo-additive channel is
$R^\star - R_\star = \log m$ (Section IV-A, line 538). -/
theorem upperThresholdRate_sub_lowerCriticalRate_moduloAdditiveChannel
    [AddCommGroup G] [Fintype G] (N : PMF G) :
    upperThresholdRate (moduloAdditiveChannel N) -
      lowerCriticalRate (moduloAdditiveChannel N) =
        Real.log (noiseModeCount N : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmode : (0 : ℝ) < (noiseModeCount N : ℝ) := Nat.cast_pos.mpr (noiseModeCount_pos N)
  rw [upperThresholdRate_moduloAdditiveChannel, lowerCriticalRate_moduloAdditiveChannel,
    Real.log_div hcard.ne' hmode.ne']
  ring

/-- The common linear segment $[R_\star, R^\star]$ of a modulo-additive channel is nondegenerate
($R_\star < R^\star$) if and only if the noise distribution `N` has more than one mode
(`1 < noiseModeCount N`) (Section IV-A, line 538). -/
theorem lowerCriticalRate_lt_upperThresholdRate_moduloAdditiveChannel_iff
    [AddCommGroup G] [Fintype G] (N : PMF G) :
    lowerCriticalRate (moduloAdditiveChannel N) <
      upperThresholdRate (moduloAdditiveChannel N) ↔ 1 < noiseModeCount N := by
  rw [← sub_pos, upperThresholdRate_sub_lowerCriticalRate_moduloAdditiveChannel]
  have hmode : (0 : ℝ) < (noiseModeCount N : ℝ) := Nat.cast_pos.mpr (noiseModeCount_pos N)
  rw [Real.log_pos_iff hmode.le, Nat.one_lt_cast]

/-- If the noise distribution `N` has a unique mode (`noiseModeCount N = 1`), then
$R_\star = R^\star = \log |G|$ and the endpoint line at $R = \log |G|$ takes the value
$K_\infty(\log |G|) = \log(1 / N_{\max})$ (Section IV-A, line 540). -/
theorem lowerCriticalRate_eq_upperThresholdRate_of_noiseModeCount_eq_one
    [AddCommGroup G] [Fintype G]
    {N : PMF G} (h : noiseModeCount N = 1) :
    lowerCriticalRate (moduloAdditiveChannel N) = Real.log (Fintype.card G : ℝ) ∧
      upperThresholdRate (moduloAdditiveChannel N) = Real.log (Fintype.card G : ℝ) ∧
      endpointLine (moduloAdditiveChannel N) (Real.log (Fintype.card G : ℝ)) =
        Real.log (1 / noiseMax N) := by
  have hlow : lowerCriticalRate (moduloAdditiveChannel N) = Real.log (Fintype.card G : ℝ) := by
    rw [lowerCriticalRate_moduloAdditiveChannel, h, Nat.cast_one, div_one]
  have hup : upperThresholdRate (moduloAdditiveChannel N) = Real.log (Fintype.card G : ℝ) :=
    upperThresholdRate_moduloAdditiveChannel N
  have hend : endpointLine (moduloAdditiveChannel N) (Real.log (Fintype.card G : ℝ)) =
      Real.log (1 / noiseMax N) := by
    have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmax : 0 < noiseMax N := noiseMax_pos N
    rw [endpointLine_def, renyiCapacityInf_moduloAdditiveChannel,
      Real.log_mul hcard.ne' hmax.ne', one_div, Real.log_inv]
    ring
  exact ⟨hlow, hup, hend⟩

end Papers.arxiv_2610_05791
