module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Wanrong Zhang, Weitong Ruan,
Lav R. Varshney, Daniel Alabi, "SimpleMark: Fast Multi-Bit Text Watermarking under f-Divergence
Constraints", arXiv:2610.05712 (v1), https://arxiv.org/abs/2610.05712. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_05712.ConstrainedCapacity
public import Papers.arxiv_2610_05712.Preliminaries

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Concrete Token-Level and Finite-Blocklength Examples for TV-Constrained Watermarking

This module formalizes Appendix C.2 (`sections/appendix_theory.tex`, lines 538–1246) of SimpleMark
(`arXiv:2610.05712v1`), connecting the concrete token-level and finite-blocklength examples to the
definitions and theorems in `Preliminaries.lean`, `TiltEmbedding.lean`, and
`ConstrainedCapacity.lean`:

1. **Example 1: Binary symmetric perturbation** (`sections/appendix_theory.tex`, lines 567–681):
   `binaryPerturbationChannel` on `Bool` for $\varepsilon \in [0, 1/2]$, exact realization as a
   SimpleMark `twoScalarTilt`, exact TV distance $\varepsilon$, mutual information
   $I(Z; X) = 1 - h_2(1/2 + \varepsilon)$, capacity lower bounds, numerical specializations at
   $\varepsilon = 1/10, 1/5$, the Pinsker quadratic lower bound, and the small-$\varepsilon$ Taylor
   expansion $1 - h_2(1/2 + \varepsilon) = \frac{2}{\ln 2} \varepsilon^2 + o(\varepsilon^2)$.
2. **Example 2: Exact distortion-freeness** (`sections/appendix_theory.tex`, lines 682–710):
   row-wise collapse $W(z) = Q$ and product independence at $\varepsilon = 0$, and asymptotic
   zero-rate converse $\limsup_{n \to \infty} R_n \le 0$.
3. **Example 3: Ternary perturbation** (`sections/appendix_theory.tex`, lines 712–793):
   `fin3PMF` and `ternaryPerturbationChannel` for $\varepsilon \in [0, 1/3]$, exact TV distance
   $\varepsilon$, mutual information
   $I(Z; X) = \log_2 3 - H(1/3 + \varepsilon, 1/3, 1/3 - \varepsilon)$, and universal capacity
   lower bound.
4. **Examples 4 & 5: SimpleMark on $Q_t = (0.5, 0.3, 0.2)$** (`sections/appendix_theory.tex`,
   lines 794–956): `exampleBasePMF`, `exampleAsymmetricChannel` for $\delta \in [0, 1/5]$,
   uniformity of $Z_t = (c + V_t) \bmod 2$, marginal preservation, boxed mutual-information
   formula, and capacity lower bound.
5. **Finite-blocklength instantiations of $R_n$ and $P_e^{(n)}$** (`sections/appendix_theory.tex`,
   lines 961–1246): one-shot binary model ($P_e^{(1)} = 1/2 - \varepsilon$), odd-length repetition
   with majority-vote decoding (exact binomial tail and exponential decay $P_e^{(2m+1)} \to 0$),
   2-bit 2-step decoding ($P_e^{(2)} = 1 - (1/2 + \varepsilon)^2$), the $k = 100, n = 1000$
   numerical Fano converse bound, and a joint end-to-end non-vacuity witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2610_05712`: `binaryPerturbationChannel`,
`binaryPerturbationChannel_eq_twoScalarTilt`, `pmfTVDist_binaryPerturbationChannel`,
`channelMutualInfo_uniformFintype_binaryPerturbationChannel`,
`le_tvConstrainedCapacity_binaryPerturbation`,
`le_universalTvConstrainedCapacity_binaryPerturbation`,
`quadratic_le_one_sub_binEntropy_div_log_two`, `isLittleO_one_sub_binEntropy_div_log_two`,
`eq_of_mem_tvFeasibleChannels_zero`, `limsup_watermarkRate_le_zero_of_zero_tv`, `fin3PMF`,
`ternaryPerturbationChannel`, `channelMutualInfo_uniformFintype_ternaryPerturbationChannel`,
`le_universalTvConstrainedCapacity_ternaryPerturbation`, `exampleBasePMF`,
`exampleAsymmetricChannel`, `channelMutualInfo_uniformFintype_exampleAsymmetricChannel`,
`le_universalTvConstrainedCapacity_exampleAsymmetricChannel`, `oneShotBinaryDecoder`,
`watermarkBlockError_oneShotBinary`, `majorityVoteDecoder`, `watermarkBlockError_repetition_odd`,
`tendsto_watermarkBlockError_repetition_odd`, `watermarkBlockError_twoBitTwoStep`,
`one_tenth_le_avg_universalTvConstrainedCapacity_add_100_1000`,
`lower_bound_avg_universalTvConstrainedCapacity_100_1000`, and
`nonvacuity_binary_simpleMark_pipeline`.

## Source correspondence

- `sections/appendix_theory.tex` (Appendix C.2, lines 538–1246).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_05712

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### 1. Example 1: Binary Symmetric Perturbation (`appendix_theory.tex`, lines 567–681) -/

section BinarySymmetricPerturbation

/-- Binary symmetric perturbation channel on `Bool` for $\varepsilon \in [0, 1/2]$, keeping the
input state $z \in \mathrm{Bool}$ with probability $1/2 + \varepsilon$ and flipping it to $!z$ with
probability $1/2 - \varepsilon$ (`sections/appendix_theory.tex`, lines 580–591). -/
def binaryPerturbationChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 / 2 - ε) (by linarith) (by linarith)

/-- Definitional unfolding of `binaryPerturbationChannel`. -/
theorem binaryPerturbationChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    binaryPerturbationChannel ε hε0 hε1 =
      binarySymmetricChannel (1 / 2 - ε) (by linarith) (by linarith) := by rfl

/-- Pointwise `ℝ≥0∞` transition probability of `binaryPerturbationChannel`. -/
theorem binaryPerturbationChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (z x : Bool) :
    binaryPerturbationChannel ε hε0 hε1 z x =
      ENNReal.ofReal (if x = z then 1 / 2 + ε else 1 / 2 - ε) := by
  rw [binaryPerturbationChannel_def, binarySymmetricChannel_apply]
  congr 1
  split_ifs <;> ring

/-- Pointwise real transition probability of `binaryPerturbationChannel`. -/
theorem toReal_binaryPerturbationChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (z x : Bool) :
    (binaryPerturbationChannel ε hε0 hε1 z x).toReal =
      if x = z then 1 / 2 + ε else 1 / 2 - ε := by
  rw [binaryPerturbationChannel_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- Under `binaryPerturbationChannel`, the probability of emitting $x = z$ given state $z$ equals
$1/2 + \varepsilon$ (`sections/appendix_theory.tex`, lines 582 and 590). -/
@[simp, grind =]
theorem toReal_binaryPerturbationChannel_self (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (z : Bool) :
    (binaryPerturbationChannel ε hε0 hε1 z z).toReal = 1 / 2 + ε := by
  rw [toReal_binaryPerturbationChannel_apply, ite_eq_left rfl]

/-- Under `binaryPerturbationChannel`, the probability of emitting $x = !z$ given state $z$ equals
$1/2 - \varepsilon$ (`sections/appendix_theory.tex`, lines 584 and 588). -/
@[simp, grind =]
theorem toReal_binaryPerturbationChannel_not (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (z : Bool) :
    (binaryPerturbationChannel ε hε0 hε1 z (!z)).toReal = 1 / 2 - ε := by
  rw [toReal_binaryPerturbationChannel_apply]
  cases z <;> simp

/-- For the identity coloring `id : Bool → Bool` and uniform base distribution
`PMF.uniformFintype Bool`, every target vertex $z \in \mathrm{Bool}$ has base target-bin mass
$B = 1/2$. -/
@[simp, grind =]
theorem targetBinMass_id_uniformFintype_bool (z : Bool) :
    targetBinMass id z (PMF.uniformFintype Bool) = 1 / 2 := by
  rw [targetBinMass_def, Finset.sum_filter]
  cases z <;> simp

/-- For base target-bin mass $B = 1/2$ and budget $\varepsilon \le 1/2$, the TV-optimal target mass
equals $1/2 + \varepsilon$. -/
theorem tvOptimalTargetMass_half {ε : ℝ} (hε1 : ε ≤ 1 / 2) :
    tvOptimalTargetMass (1 / 2) ε = 1 / 2 + ε := by
  rw [tvOptimalTargetMass_def, min_eq_left (by linarith)]

/-- **Exact SimpleMark `twoScalarTilt` realization of `binaryPerturbationChannel`**: for each target
state $z \in \mathrm{Bool}$, `binaryPerturbationChannel ε hε0 hε1 z` is the closed-form two-scalar
tilt of `PMF.uniformFintype Bool` under the identity coloring `id` with TV-optimal target mass
`tvOptimalTargetMass (targetBinMass id z (PMF.uniformFintype Bool)) ε = 1 / 2 + ε`. -/
theorem binaryPerturbationChannel_eq_twoScalarTilt (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (z : Bool) :
    binaryPerturbationChannel ε hε0 hε1 z =
      twoScalarTilt id z (PMF.uniformFintype Bool)
        (tvOptimalTargetMass (targetBinMass id z (PMF.uniformFintype Bool)) ε)
        (by rw [targetBinMass_id_uniformFintype_bool]; norm_num)
        (by rw [targetBinMass_id_uniformFintype_bool]; norm_num)
        (by rw [targetBinMass_id_uniformFintype_bool, tvOptimalTargetMass_half hε1]; linarith)
        (by rw [targetBinMass_id_uniformFintype_bool, tvOptimalTargetMass_half hε1]; linarith) := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff'
    ((binaryPerturbationChannel ε hε0 hε1 z).apply_ne_top x)
    ((twoScalarTilt _ _ _ _ _ _ _ _).apply_ne_top x)).mp
  rw [toReal_binaryPerturbationChannel_apply, toReal_twoScalarTilt_apply]
  simp only [id_eq, targetBinMass_id_uniformFintype_bool, tvOptimalTargetMass_half hε1,
    tiltAlpha_def, tiltBeta_def, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  split_ifs <;> ring

/-- **Exact TV distance of `binaryPerturbationChannel` from `PMF.uniformFintype Bool`**
(`sections/appendix_theory.tex`, lines 593–609): for every state $z \in \mathrm{Bool}$,
$d_{\mathrm{TV}}(P_{X \mid Z=z}, \mathrm{Unif}(\mathrm{Bool})) = \varepsilon$. -/
@[simp, grind =]
theorem pmfTVDist_binaryPerturbationChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (z : Bool) :
    pmfTVDist (binaryPerturbationChannel ε hε0 hε1 z) (PMF.uniformFintype Bool) = ε := by
  rw [binaryPerturbationChannel_eq_twoScalarTilt ε hε0 hε1 z,
    pmfTVDist_twoScalarTilt_tvOptimalTargetMass _ _ _ _ _ hε0,
    targetBinMass_id_uniformFintype_bool, min_eq_left (by linarith)]

/-- The binary perturbation channel family belongs to
`tvFeasibleChannels Bool (PMF.uniformFintype Bool) ε` (`sections/appendix_theory.tex`, line 610). -/
theorem binaryPerturbationChannel_mem_tvFeasibleChannels (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    binaryPerturbationChannel ε hε0 hε1 ∈
      tvFeasibleChannels Bool (PMF.uniformFintype Bool) ε := by
  rw [mem_tvFeasibleChannels_iff]
  intro z
  rw [pmfTVDist_binaryPerturbationChannel]

/-- Under a uniform state prior $Z \sim \mathrm{Unif}(\mathrm{Bool})$, the output marginal of
`binaryPerturbationChannel` is `PMF.uniformFintype Bool` (`sections/appendix_theory.tex`,
lines 612–626). -/
@[simp, grind =]
theorem channelOutputPMF_uniformFintype_binaryPerturbationChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    channelOutputPMF (PMF.uniformFintype Bool) (binaryPerturbationChannel ε hε0 hε1) =
      PMF.uniformFintype Bool := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF _ _).apply_ne_top x)
    ((PMF.uniformFintype Bool).apply_ne_top x)).mp
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_binaryPerturbationChannel_apply]
  cases x <;> simp <;> ring

/-- The base-$2$ Shannon entropy of `PMF.uniformFintype Bool` equals $1$ bit
(`sections/appendix_theory.tex`, line 628). -/
theorem pmfEntropyBase_two_uniformFintype_bool :
    pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hent : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
    simpa [Fintype.card_bool] using
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, hent, Nat.cast_ofNat, div_self hlog2]

/-- Base-$2$ binary entropy symmetry around $1/2$:
`Real.qaryEntropyBase 2 (1 / 2 - ε) = Real.binEntropy (1 / 2 + ε) / Real.log 2`
(`sections/appendix_theory.tex`, lines 632–638). -/
theorem qaryEntropyBase_two_half_sub (ε : ℝ) :
    Real.qaryEntropyBase 2 (1 / 2 - ε) = Real.binEntropy (1 / 2 + ε) / Real.log 2 := by
  rw [Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat,
    show (1 / 2 - ε : ℝ) = 1 - (1 / 2 + ε) by ring, Real.binEntropy_one_sub]

/-- Conditional Shannon entropy (in nats) of `binaryPerturbationChannel ε hε0 hε1 z` equals
`Real.binEntropy (1 / 2 + ε)` for each $z \in \mathrm{Bool}$
(`sections/appendix_theory.tex`, lines 631–635). -/
theorem pmfShannonEntropyReal_binaryPerturbationChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (z : Bool) :
    pmfShannonEntropyReal (binaryPerturbationChannel ε hε0 hε1 z) =
      Real.binEntropy (1 / 2 + ε) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binaryPerturbationChannel_def, pmfShannonEntropyReal_binarySymmetricChannel_apply,
    qaryEntropyBase_two_half_sub, mul_div_cancel₀ _ hlog2]

/-- Mutual information of `binaryPerturbationChannel` under uniform state input in terms of
`Real.qaryEntropyBase 2 (1 / 2 - ε)`. -/
theorem channelMutualInfo_uniformFintype_binaryPerturbationChannel_eq_qaryEntropyBase
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    channelMutualInfo (PMF.uniformFintype Bool) (binaryPerturbationChannel ε hε0 hε1) =
      1 - Real.qaryEntropyBase 2 (1 / 2 - ε) := by
  rw [binaryPerturbationChannel_def, channelMutualInfo_uniformFintype_binarySymmetricChannel]

/-- **Mutual information of `binaryPerturbationChannel` under uniform state input**
(`sections/appendix_theory.tex`, lines 641–647):
$I(Z; X) = 1 - h_2(1/2 + \varepsilon)$. -/
theorem channelMutualInfo_uniformFintype_binaryPerturbationChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    channelMutualInfo (PMF.uniformFintype Bool) (binaryPerturbationChannel ε hε0 hε1) =
      1 - Real.binEntropy (1 / 2 + ε) / Real.log 2 := by
  rw [channelMutualInfo_uniformFintype_binaryPerturbationChannel_eq_qaryEntropyBase,
    qaryEntropyBase_two_half_sub]

/-- **Fixed-input TV-constrained capacity lower bound from Example 1**
(`sections/appendix_theory.tex`, line 650):
$1 - h_2(1/2 + \varepsilon) \le C(\varepsilon)$ for $Q = P_Z = \mathrm{Unif}(\mathrm{Bool})$. -/
theorem le_tvConstrainedCapacity_binaryPerturbation
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    1 - Real.binEntropy (1 / 2 + ε) / Real.log 2 ≤
      tvConstrainedCapacity (PMF.uniformFintype Bool) (PMF.uniformFintype Bool) ε := by
  rw [← channelMutualInfo_uniformFintype_binaryPerturbationChannel ε hε0 hε1]
  exact channelMutualInfo_le_tvConstrainedCapacity (PMF.uniformFintype Bool)
    (binaryPerturbationChannel_mem_tvFeasibleChannels ε hε0 hε1)

/-- **Universal TV-constrained capacity lower bound from Example 1**
(`sections/appendix_theory.tex`, line 650):
$1 - h_2(1/2 + \varepsilon) \le \widetilde{C}(\varepsilon)$ for $Q = \mathrm{Unif}(\mathrm{Bool})$.
-/
theorem le_universalTvConstrainedCapacity_binaryPerturbation
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    1 - Real.binEntropy (1 / 2 + ε) / Real.log 2 ≤
      universalTvConstrainedCapacity Bool (PMF.uniformFintype Bool) ε := by
  rw [← channelMutualInfo_uniformFintype_binaryPerturbationChannel ε hε0 hε1]
  exact channelMutualInfo_le_universalTvConstrainedCapacity (PMF.uniformFintype Bool)
    (binaryPerturbationChannel_mem_tvFeasibleChannels ε hε0 hε1)

/-- **Numerical specialization at $\varepsilon = 0.1 = 1 / 10$**
(`sections/appendix_theory.tex`, lines 655–657):
$I(Z; X) = 1 - h_2(3/5)$. -/
theorem channelMutualInfo_binaryPerturbation_one_tenth :
    channelMutualInfo (PMF.uniformFintype Bool)
        (binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num)) =
      1 - Real.binEntropy (3 / 5) / Real.log 2 := by
  rw [channelMutualInfo_uniformFintype_binaryPerturbationChannel]
  norm_num

/-- At $\varepsilon = 1/10$, the mutual information $1 - h_2(3/5)$ is strictly positive
(`sections/appendix_theory.tex`, line 657). -/
theorem channelMutualInfo_binaryPerturbation_one_tenth_pos :
    0 < channelMutualInfo (PMF.uniformFintype Bool)
        (binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num)) := by
  rw [channelMutualInfo_uniformFintype_binaryPerturbationChannel_eq_qaryEntropyBase]
  have hlt : Real.qaryEntropyBase 2 (1 / 2 - (1 / 10 : ℝ)) < 1 :=
    Real.qaryEntropyBase_lt_one (q := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Numerical specialization at $\varepsilon = 0.2 = 1 / 5$**
(`sections/appendix_theory.tex`, lines 659–661):
$I(Z; X) = 1 - h_2(7/10)$. -/
theorem channelMutualInfo_binaryPerturbation_one_fifth :
    channelMutualInfo (PMF.uniformFintype Bool)
        (binaryPerturbationChannel (1 / 5) (by norm_num) (by norm_num)) =
      1 - Real.binEntropy (7 / 10) / Real.log 2 := by
  rw [channelMutualInfo_uniformFintype_binaryPerturbationChannel]
  norm_num

/-- Increasing the distortion budget from $\varepsilon = 1/10$ to $\varepsilon = 1/5$ strictly
increases the mutual information of the binary perturbation channel
(`sections/appendix_theory.tex`, lines 655–663). -/
theorem channelMutualInfo_binaryPerturbation_one_tenth_lt_one_fifth :
    channelMutualInfo (PMF.uniformFintype Bool)
        (binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num)) <
      channelMutualInfo (PMF.uniformFintype Bool)
        (binaryPerturbationChannel (1 / 5) (by norm_num) (by norm_num)) := by
  rw [channelMutualInfo_uniformFintype_binaryPerturbationChannel_eq_qaryEntropyBase,
    channelMutualInfo_uniformFintype_binaryPerturbationChannel_eq_qaryEntropyBase]
  have hmono : Real.qaryEntropyBase 2 (1 / 2 - (1 / 5 : ℝ)) <
      Real.qaryEntropyBase 2 (1 / 2 - (1 / 10 : ℝ)) :=
    Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  linarith

/-- At $\varepsilon = 1/10$, the fixed-input TV-constrained capacity on `PMF.uniformFintype Bool`
is strictly positive. -/
theorem tvConstrainedCapacity_uniformFintype_bool_one_tenth_pos :
    0 < tvConstrainedCapacity (PMF.uniformFintype Bool) (PMF.uniformFintype Bool) (1 / 10) :=
  channelMutualInfo_binaryPerturbation_one_tenth_pos.trans_le
    (channelMutualInfo_le_tvConstrainedCapacity (PMF.uniformFintype Bool)
      (binaryPerturbationChannel_mem_tvFeasibleChannels (1 / 10) (by norm_num) (by norm_num)))

/-- At $\varepsilon = 1/10$, the universal TV-constrained capacity on `PMF.uniformFintype Bool` is
strictly positive. -/
theorem universalTvConstrainedCapacity_bool_one_tenth_pos :
    0 < universalTvConstrainedCapacity Bool (PMF.uniformFintype Bool) (1 / 10) :=
  tvConstrainedCapacity_uniformFintype_bool_one_tenth_pos.trans_le
    (tvConstrainedCapacity_le_universalTvConstrainedCapacity
      (PMF.uniformFintype Bool) (PMF.uniformFintype Bool) (1 / 10))

/-- For $\varepsilon \in [0, 1/2]$, the canonical binary KL divergence
`binaryKLDiv (1 / 2 + ε) (1 / 2)` equals `Real.log 2 - Real.binEntropy (1 / 2 + ε)`. -/
theorem binaryKLDiv_half_add_eq_log_two_sub_binEntropy {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    binaryKLDiv (1 / 2 + ε) (1 / 2) = Real.log 2 - Real.binEntropy (1 / 2 + ε) := by
  rw [binaryKLDiv_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog,
    show (1 - (1 / 2 + ε) : ℝ) = 1 / 2 - ε by ring,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring]
  have hp_pos : 0 < 1 / 2 + ε := by linarith
  have h1 : (1 / 2 + ε) * Real.log ((1 / 2 + ε) / (1 / 2)) =
      (1 / 2 + ε) * Real.log (1 / 2 + ε) + (1 / 2 + ε) * Real.log 2 := by
    rw [Real.log_div hp_pos.ne' (by norm_num), one_div, Real.log_inv]
    ring
  have h2 : (1 / 2 - ε) * Real.log ((1 / 2 - ε) / (1 / 2)) =
      (1 / 2 - ε) * Real.log (1 / 2 - ε) + (1 / 2 - ε) * Real.log 2 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hε1) with hq0 | hq_pos
    · rw [← hq0]
      simp
    · rw [Real.log_div hq_pos.ne' (by norm_num), one_div, Real.log_inv]
      ring
  rw [h1, h2]
  ring

private lemma four_mul_sub_half_le_log_sub_log_one_sub {p : ℝ}
    (hp0 : 1 / 2 ≤ p) (hp1 : p < 1) :
    4 * (p - 1 / 2) ≤ Real.log p - Real.log (1 - p) := by
  let h : ℝ → ℝ := fun z ↦ Real.log z - Real.log (1 - z) - (4 * z - 2)
  have hderiv : ∀ z ∈ Set.Icc (1 / 2) p,
      HasDerivAt h (z⁻¹ - (0 - 1) / (1 - z) - (4 * 1 - 0)) z := fun z hz ↦ by
    have hz1 : z ≠ 0 := by linarith [hz.1]
    have hz2 : 1 - z ≠ 0 := by linarith [hz.2, hp1]
    have hd1 : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz1
    have hd2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) ((0 - 1) / (1 - z)) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).log hz2
    have hd3 : HasDerivAt (fun w : ℝ ↦ 4 * w - 2) (4 * 1 - 0) z :=
      ((hasDerivAt_id z).const_mul 4).sub (hasDerivAt_const z 2)
    exact (hd1.sub hd2).sub hd3
  have hcont : ContinuousOn h (Set.Icc (1 / 2) p) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc (1 / 2) p)) := fun z hz ↦
    (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) p) hcont hdiff fun z hz ↦ by
    have hz_mem : z ∈ Set.Icc (1 / 2) p := interior_subset hz
    rw [(hderiv z hz_mem).deriv]
    have hz_pos : 0 < z := by linarith [hz_mem.1]
    have h1z_pos : 0 < 1 - z := by linarith [hz_mem.2, hp1]
    have heq : z⁻¹ - (0 - 1) / (1 - z) - (4 * 1 - 0) =
        (2 * z - 1) ^ 2 / (z * (1 - z)) := by
      rw [inv_eq_one_div]
      field_simp [hz_pos.ne', h1z_pos.ne']
      ring
    rw [heq]
    positivity
  have h0p := hmono ⟨le_rfl, hp0⟩ ⟨hp0, le_rfl⟩ hp0
  have hhalf : h (1 / 2) = 0 := by
    dsimp [h]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring]
    ring
  rw [hhalf] at h0p
  dsimp [h] at h0p
  linarith

/-- **Pinsker's quadratic lower bound for binary KL divergence around $1/2$**:
$2 \varepsilon^2 \le D_{\mathrm{KL}}(\mathrm{Bern}(1/2 + \varepsilon) \Vert \mathrm{Bern}(1/2)) =
\ln 2 - h_e(1/2 + \varepsilon)$ for all $\varepsilon \in [0, 1/2]$
(`sections/appendix_theory.tex`, lines 665–680). -/
theorem two_mul_sq_le_binaryKLDiv_half_add {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    2 * ε ^ 2 ≤ binaryKLDiv (1 / 2 + ε) (1 / 2) := by
  rw [binaryKLDiv_half_add_eq_log_two_sub_binEntropy hε0 hε1]
  let g : ℝ → ℝ := fun z ↦
    Real.log 2 - Real.binEntropy z - (2 * (z * z) - 2 * z + 1 / 2)
  have hg_cont : Continuous g := by
    have h1 : Continuous Real.binEntropy := Real.binEntropy_continuous
    dsimp [g]
    fun_prop
  have hg_deriv : ∀ z ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivAt g (0 - (Real.log (1 - z) - Real.log z) -
        (2 * (1 * z + z * 1) - 2 * 1 + 0)) z := fun z hz ↦ by
    have hp0 : z ≠ 0 := by linarith [hz.1]
    have hp1 : z ≠ 1 := hz.2.ne
    have hd_bin : HasDerivAt Real.binEntropy (Real.log (1 - z) - Real.log z) z :=
      Real.hasDerivAt_binEntropy hp0 hp1
    have hd_quad : HasDerivAt (fun w : ℝ ↦ 2 * (w * w) - 2 * w + 1 / 2)
        (2 * (1 * z + z * 1) - 2 * 1 + 0) z :=
      ((((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul 2).sub
        ((hasDerivAt_id z).const_mul 2)).add (hasDerivAt_const z (1 / 2))
    exact ((hasDerivAt_const z (Real.log 2)).sub hd_bin).sub hd_quad
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (1 / 2 : ℝ) 1)) := fun z hz ↦ by
    rw [interior_Icc] at hz
    exact (hg_deriv z hz).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) 1)
    hg_cont.continuousOn hdiff fun z hz ↦ by
      rw [interior_Icc] at hz
      rw [(hg_deriv z hz).deriv]
      linarith [four_mul_sub_half_le_log_sub_log_one_sub hz.1.le hz.2]
  have hp_mem : 1 / 2 + ε ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0ε := hmono ⟨le_rfl, by norm_num⟩ hp_mem (by linarith)
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring, one_div, Real.log_inv]
    ring
  rw [hg_half] at h0ε
  dsimp [g] at h0ε
  linarith

/-- **Quadratic lower bound on $1 - h_2(1/2 + \varepsilon)$ for Example 1**
(`sections/appendix_theory.tex`, lines 665–680):
$\frac{2}{\ln 2} \varepsilon^2 \le 1 - h_2(1/2 + \varepsilon)$ for all
$\varepsilon \in [0, 1/2]$. -/
theorem quadratic_le_one_sub_binEntropy_div_log_two {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (2 / Real.log 2) * ε ^ 2 ≤ 1 - Real.binEntropy (1 / 2 + ε) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl := two_mul_sq_le_binaryKLDiv_half_add hε0 hε1
  rw [binaryKLDiv_half_add_eq_log_two_sub_binEntropy hε0 hε1] at hkl
  have hdiv := div_le_div_of_nonneg_right hkl hlog2.le
  rwa [sub_div, div_self hlog2.ne', mul_div_right_comm] at hdiv

private lemma log_half_add_sub_log_half_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.log (1 / 2 + t) - Real.log (1 / 2 - t) - 4 * t ≤ 8 * t ^ 3 := by
  let h : ℝ → ℝ := fun u ↦ 8 * u ^ 3 - (Real.log (1 / 2 + u) - Real.log (1 / 2 - u) - 4 * u)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt h
        (8 * (3 * u ^ 2) - ((0 + 1) / (1 / 2 + u) - (0 - 1) / (1 / 2 - u) - 4 * 1)) u :=
    fun u hu ↦ by
      have hu1 : 1 / 2 + u ≠ 0 := by linarith [hu.1]
      have hu2 : 1 / 2 - u ≠ 0 := by linarith [hu.2]
      have hd0 : HasDerivAt (fun w : ℝ ↦ 8 * w ^ 3) (8 * (3 * u ^ 2)) u := by
        simpa using (hasDerivAt_pow 3 u).const_mul 8
      have hd1 : HasDerivAt (fun w : ℝ ↦ Real.log (1 / 2 + w)) ((0 + 1) / (1 / 2 + u)) u :=
        ((hasDerivAt_const u (1 / 2 : ℝ)).add (hasDerivAt_id u)).log hu1
      have hd2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 / 2 - w)) ((0 - 1) / (1 / 2 - u)) u :=
        ((hasDerivAt_const u (1 / 2 : ℝ)).sub (hasDerivAt_id u)).log hu2
      have hd3 : HasDerivAt (fun w : ℝ ↦ 4 * w) (4 * 1) u := (hasDerivAt_id u).const_mul 4
      exact hd0.sub ((hd1.sub hd2).sub hd3)
  have hcont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 4)) :=
    fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc (0 : ℝ) (1 / 4))) := fun u hu ↦
    (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 4)) hcont hdiff fun u hu ↦ by
    have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 4) := interior_subset hu
    rw [(hderiv u hu_mem).deriv]
    have hu1 : 0 < 1 / 2 + u := by linarith [hu_mem.1]
    have hu2 : 0 < 1 / 2 - u := by linarith [hu_mem.2]
    have hprod : 0 < (1 / 2 + u) * (1 / 2 - u) := mul_pos hu1 hu2
    have h1 : (0 + 1) / (1 / 2 + u) - (0 - 1) / (1 / 2 - u) = 1 / ((1 / 2 + u) * (1 / 2 - u)) := by
      rw [div_sub_div _ _ hu1.ne' hu2.ne']
      congr 1; ring
    have heq : 8 * (3 * u ^ 2) - ((0 + 1) / (1 / 2 + u) - (0 - 1) / (1 / 2 - u) - 4 * 1) =
        u ^ 2 * (2 - 24 * u ^ 2) / ((1 / 2 + u) * (1 / 2 - u)) := by
      rw [h1, eq_div_iff hprod.ne']
      have hmul : (1 / ((1 / 2 + u) * (1 / 2 - u))) * ((1 / 2 + u) * (1 / 2 - u)) = 1 :=
        one_div_mul_cancel hprod.ne'
      linear_combination -hmul
    rw [heq]
    have hnum : 0 ≤ 2 - 24 * u ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
    positivity
  have h0t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have h0 : h 0 = 0 := by dsimp [h]; ring
  rw [h0] at h0t
  dsimp [h] at h0t
  linarith

private lemma log_two_sub_binEntropy_sub_two_sq_le_two_pow_four {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.log 2 - Real.binEntropy (1 / 2 + t) - 2 * t ^ 2 ≤ 2 * t ^ 4 := by
  let k : ℝ → ℝ := fun u ↦ 2 * u ^ 4 - (Real.log 2 - Real.binEntropy (1 / 2 + u) - 2 * u ^ 2)
  have hk_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt k
        (2 * (4 * u ^ 3) - (0 - (Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u)) * (0 + 1) -
          2 * (2 * u ^ 1))) u := fun u hu ↦ by
    have hp0 : 1 / 2 + u ≠ 0 := by linarith [hu.1]
    have hp1 : 1 / 2 + u ≠ 1 := by linarith [hu.2]
    have hd0 : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 4) (2 * (4 * u ^ 3)) u := by
      simpa using (hasDerivAt_pow 4 u).const_mul 2
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 / 2 + w) (0 + 1) u :=
      (hasDerivAt_const u (1 / 2 : ℝ)).add (hasDerivAt_id u)
    have hd_bin : HasDerivAt (fun w : ℝ ↦ Real.binEntropy (1 / 2 + w))
        ((Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u)) * (0 + 1)) u :=
      (Real.hasDerivAt_binEntropy hp0 hp1).comp u hlin
    have hd_sq : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 2) (2 * (2 * u ^ 1)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul 2
    exact hd0.sub (((hasDerivAt_const u (Real.log 2)).sub hd_bin).sub hd_sq)
  have hcont : ContinuousOn k (Set.Icc (0 : ℝ) (1 / 4)) :=
    fun u hu ↦ (hk_deriv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ k (interior (Set.Icc (0 : ℝ) (1 / 4))) := fun u hu ↦
    (hk_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 4)) hcont hdiff fun u hu ↦ by
    have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 4) := interior_subset hu
    rw [(hk_deriv u hu_mem).deriv]
    have hsub : (1 - (1 / 2 + u) : ℝ) = 1 / 2 - u := by ring
    rw [hsub]
    linarith [log_half_add_sub_log_half_sub_le hu_mem.1 hu_mem.2]
  have h0t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hk0 : k 0 = 0 := by
    dsimp [k]
    simp only [add_zero, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring, one_div, Real.log_inv]
    ring
  rw [hk0] at h0t
  dsimp [k] at h0t
  linarith

/-- **Non-asymptotic fourth-order Taylor remainder bound for Example 1**
(`sections/appendix_theory.tex`, lines 665–680): for all $|\varepsilon| \le 1/4$,
$|(1 - h_2(1/2 + \varepsilon)) - \frac{2}{\ln 2} \varepsilon^2| \le
\frac{2}{\ln 2} \varepsilon^4$. -/
theorem abs_one_sub_binEntropy_div_log_two_sub_quadratic_le {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    |(1 - Real.binEntropy (1 / 2 + ε) / Real.log 2) - (2 / Real.log 2) * ε ^ 2| ≤
      (2 / Real.log 2) * ε ^ 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heven : Real.binEntropy (1 / 2 + ε) = Real.binEntropy (1 / 2 + |ε|) := by
    rcases le_or_gt 0 ε with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, show (1 / 2 + -ε : ℝ) = 1 - (1 / 2 + ε) by ring,
        Real.binEntropy_one_sub]
  have hlo : (2 / Real.log 2) * |ε| ^ 2 ≤ 1 - Real.binEntropy (1 / 2 + |ε|) / Real.log 2 :=
    quadratic_le_one_sub_binEntropy_div_log_two (abs_nonneg ε) (hε.trans (by norm_num))
  have hhi_nat : Real.log 2 - Real.binEntropy (1 / 2 + |ε|) - 2 * |ε| ^ 2 ≤ 2 * |ε| ^ 4 :=
    log_two_sub_binEntropy_sub_two_sq_le_two_pow_four (abs_nonneg ε) hε
  have hhi : (1 - Real.binEntropy (1 / 2 + |ε|) / Real.log 2) - (2 / Real.log 2) * |ε| ^ 2 ≤
      (2 / Real.log 2) * |ε| ^ 4 := by
    have hdiv := div_le_div_of_nonneg_right hhi_nat hlog2.le
    rw [sub_div, sub_div, div_self hlog2.ne'] at hdiv
    linarith [mul_div_right_comm (2 : ℝ) (|ε| ^ 2) (Real.log 2),
      mul_div_right_comm (2 : ℝ) (|ε| ^ 4) (Real.log 2)]
  have hsq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
  have hfour : |ε| ^ 4 = ε ^ 4 := by
    calc |ε| ^ 4 = (|ε| ^ 2) ^ 2 := by ring
      _ = (ε ^ 2) ^ 2 := by rw [sq_abs]
      _ = ε ^ 4 := by ring
  rw [heven, ← hsq, ← hfour, abs_of_nonneg (by linarith)]
  exact hhi

/-- **Small-$\varepsilon$ Taylor asymptotic for Example 1**
(`sections/appendix_theory.tex`, lines 665–680):
$1 - h_2(1/2 + \varepsilon) = \frac{2}{\ln 2} \varepsilon^2 + o(\varepsilon^2)$ as
$\varepsilon \to 0$. -/
theorem isLittleO_one_sub_binEntropy_div_log_two :
    (fun ε : ℝ ↦ (1 - Real.binEntropy (1 / 2 + ε) / Real.log 2) - (2 / Real.log 2) * ε ^ 2)
      =o[nhds 0] (fun ε : ℝ ↦ ε ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := min (1 / 4) (Real.sqrt (c * Real.log 2 / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have hε_le : |ε| ≤ 1 / 4 := (hε.le).trans (min_le_left _ _)
  have hε_rt : |ε| ≤ Real.sqrt (c * Real.log 2 / 2) := (hε.le).trans (min_le_right _ _)
  have hε_sq : ε ^ 2 ≤ c * Real.log 2 / 2 := by
    have hsq := mul_self_le_mul_self (abs_nonneg ε) hε_rt
    rwa [← sq, sq_abs, Real.mul_self_sqrt (by positivity)] at hsq
  have hbound := abs_one_sub_binEntropy_div_log_two_sub_quadratic_le hε_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  have hstep : (2 / Real.log 2) * ε ^ 4 ≤ c * ε ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε_sq (show 0 ≤ 2 / Real.log 2 by positivity)
    have hsimp : (2 / Real.log 2) * (c * Real.log 2 / 2) = c := by
      field_simp [hlog2.ne']
    calc (2 / Real.log 2) * ε ^ 4
        = ((2 / Real.log 2) * ε ^ 2) * ε ^ 2 := by ring
      _ ≤ c * ε ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
          linarith
  exact hbound.trans hstep

/-- **Quadratic scaling of mutual information in Example 1**
(`sections/appendix_theory.tex`, lines 674–680):
$\frac{2}{\ln 2} \varepsilon^2 \le I(Z; X)$ for `binaryPerturbationChannel ε hε0 hε1`. -/
theorem quadratic_le_channelMutualInfo_binaryPerturbation
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (2 / Real.log 2) * ε ^ 2 ≤
      channelMutualInfo (PMF.uniformFintype Bool) (binaryPerturbationChannel ε hε0 hε1) := by
  rw [channelMutualInfo_uniformFintype_binaryPerturbationChannel]
  exact quadratic_le_one_sub_binEntropy_div_log_two hε0 hε1

/-- **Quadratic lower bound on `universalTvConstrainedCapacity Bool (PMF.uniformFintype Bool) ε`**
for $\varepsilon \in [0, 1/2]$ (`sections/appendix_theory.tex`, lines 650 and 674–680). -/
theorem quadratic_le_universalTvConstrainedCapacity_bool
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (2 / Real.log 2) * ε ^ 2 ≤
      universalTvConstrainedCapacity Bool (PMF.uniformFintype Bool) ε :=
  (quadratic_le_one_sub_binEntropy_div_log_two hε0 hε1).trans
    (le_universalTvConstrainedCapacity_binaryPerturbation ε hε0 hε1)

end BinarySymmetricPerturbation

/-! ### 2. Example 2: Exact Distortion-Freeness (`appendix_theory.tex`, lines 682–710) -/

section ExactDistortionFreeness

variable {Z X : Type*}

/-- **Example 2: Exact per-key distortion-freeness collapses conditional laws to $Q$ and forces
independence** (`sections/appendix_theory.tex`, lines 683–696): if $W \in \mathcal{F}(0)$, then
$W(z) = Q$ for every $z \in Z$, the joint law `channelJointPMF P_Z W` factors as the independent
product `P_Z.bind (fun z ↦ Q.map (Prod.mk z))`, and `channelJointPMF P_Z W (z, x) = P_Z z * Q x`. -/
theorem eq_of_mem_tvFeasibleChannels_zero [Fintype X] (P_Z : PMF Z) {Q : PMF X}
    {W : DiscreteChannel Z X} (hW : W ∈ tvFeasibleChannels Z Q 0) :
    (∀ z : Z, W z = Q) ∧
      channelJointPMF P_Z W = P_Z.bind (fun z ↦ Q.map (Prod.mk z)) ∧
      ∀ (z : Z) (x : X), channelJointPMF P_Z W (z, x) = P_Z z * Q x := by
  have hWQ : W = fun _ ↦ Q := mem_tvFeasibleChannels_zero_iff.mp hW
  refine ⟨fun z ↦ congrFun hWQ z, ?_, fun z x ↦ ?_⟩
  · rw [channelJointPMF_def, hWQ]
  · rw [channelJointPMF_apply, congrFun hWQ z]

/-- **Example 2: Asymptotic zero-rate converse under exact per-key distortion-freeness**
(`sections/appendix_theory.tex`, lines 703–710): for any sequence of conditional-memoryless
watermarking schemes satisfying the exact per-key TV distortion-freeness constraint ($\varepsilon =
0$, i.e. $W_{n, t} \in \mathcal{F}_{n, t}(0)$ for all $n$ and $t$) with bounded embedding rates
$R_n = k_n / n \le B$ and vanishing block decoding error $P_e^{(n)} \to 0$,
$\limsup_{n \to \infty} (k_n / n) \le 0$. -/
theorem limsup_watermarkRate_le_zero_of_zero_tv {V : Type*}
    [Fintype V] [Finite Z] [Fintype X]
    {M : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {k : ℕ → ℕ} (hcard : ∀ n, Fintype.card (M n) = 2 ^ k n)
    (P_V : ∀ n, PMF (Fin n → V)) (z : ∀ n, Fin n → M n → V → Z)
    {Q : ∀ n, Fin n → PMF X}
    {W : ∀ n, Fin n → DiscreteChannel Z X}
    (hW : ∀ n (t : Fin n), W n t ∈ tvFeasibleChannels Z (Q n t) 0)
    (dec : ∀ n, (Fin n → X) × (Fin n → V) → M n)
    {B : ℝ} (hR_bdd : ∀ n, (k n : ℝ) / (n : ℝ) ≤ B)
    (hPe : Filter.Tendsto (fun n ↦ watermarkBlockError (P_V n) (z n) (W n) (dec n))
      Filter.atTop (nhds 0)) :
    Filter.limsup (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop ≤ 0 := by
  let _ : Fintype Z := Fintype.ofFinite Z
  have hbound := limsup_watermarkRate_le_limsup_avg_universalTvConstrainedCapacity
    hcard P_V z hW dec hR_bdd hPe
  simpa [universalTvConstrainedCapacity_zero] using hbound

end ExactDistortionFreeness

/-! ### 3. Example 3: Ternary Perturbation (`appendix_theory.tex`, lines 712–793) -/

section TernaryPerturbation

/-- Three-point probability mass function on `Fin 3` with real probabilities $(p_0, p_1, p_2)$
satisfying $p_i \ge 0$ and $p_0 + p_1 + p_2 = 1$. -/
def fin3PMF (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) : PMF (Fin 3) :=
  PMF.ofFintype
    ![ENNReal.ofReal p₀, ENNReal.ofReal p₁, ENNReal.ofReal p₂]
    (by
      rw [Fin.sum_univ_three]
      change ENNReal.ofReal p₀ + ENNReal.ofReal p₁ + ENNReal.ofReal p₂ = 1
      rw [← ENNReal.ofReal_add hp₀ hp₁, ← ENNReal.ofReal_add (add_nonneg hp₀ hp₁) hp₂,
        hsum, ENNReal.ofReal_one])

/-- Evaluation of `fin3PMF` at `0 : Fin 3`. -/
theorem fin3PMF_apply_zero (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum 0 = ENNReal.ofReal p₀ := by rfl

/-- Evaluation of `fin3PMF` at `1 : Fin 3`. -/
theorem fin3PMF_apply_one (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum 1 = ENNReal.ofReal p₁ := by rfl

/-- Evaluation of `fin3PMF` at `2 : Fin 3`. -/
theorem fin3PMF_apply_two (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum 2 = ENNReal.ofReal p₂ := by rfl

/-- Real probability of `fin3PMF` at `0 : Fin 3`. -/
@[simp, grind =]
theorem toReal_fin3PMF_zero (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    (fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum 0).toReal = p₀ := by
  rw [fin3PMF_apply_zero, ENNReal.toReal_ofReal hp₀]

/-- Real probability of `fin3PMF` at `1 : Fin 3`. -/
@[simp, grind =]
theorem toReal_fin3PMF_one (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    (fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum 1).toReal = p₁ := by
  rw [fin3PMF_apply_one, ENNReal.toReal_ofReal hp₁]

/-- Real probability of `fin3PMF` at `2 : Fin 3`. -/
@[simp, grind =]
theorem toReal_fin3PMF_two (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    (fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum 2).toReal = p₂ := by
  rw [fin3PMF_apply_two, ENNReal.toReal_ofReal hp₂]

/-- Shannon entropy (in nats) of `fin3PMF p₀ p₁ p₂`. -/
@[simp, grind =]
theorem pmfShannonEntropyReal_fin3PMF (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    pmfShannonEntropyReal (fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum) =
      Real.negMulLog p₀ + Real.negMulLog p₁ + Real.negMulLog p₂ := by
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_three, toReal_fin3PMF_zero, toReal_fin3PMF_one,
    toReal_fin3PMF_two]

/-- Total-variation distance between `fin3PMF p₀ p₁ p₂` and any distribution `Q : PMF (Fin 3)`. -/
theorem pmfTVDist_fin3PMF_left (p₀ p₁ p₂ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) (Q : PMF (Fin 3)) :
    pmfTVDist (fin3PMF p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum) Q =
      (1 / 2 : ℝ) * (|p₀ - (Q 0).toReal| + |p₁ - (Q 1).toReal| + |p₂ - (Q 2).toReal|) := by
  rw [pmfTVDist_eq_half_pmfL1Dist, pmfL1Dist_def, Fin.sum_univ_three, toReal_fin3PMF_zero,
    toReal_fin3PMF_one, toReal_fin3PMF_two]

/-- Ternary perturbation channel on `Bool → PMF (Fin 3)` for $\varepsilon \in [0, 1/3]$, mapping
state `false` ($0$) to $(1/3 + \varepsilon, 1/3, 1/3 - \varepsilon)$ and state `true` ($1$) to
$(1/3 - \varepsilon, 1/3, 1/3 + \varepsilon)$ (`sections/appendix_theory.tex`, lines 725–735). -/
def ternaryPerturbationChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    DiscreteChannel Bool (Fin 3) :=
  fun z ↦
    if z = false then
      fin3PMF (1 / 3 + ε) (1 / 3) (1 / 3 - ε) (by linarith) (by norm_num) (by linarith) (by ring)
    else
      fin3PMF (1 / 3 - ε) (1 / 3) (1 / 3 + ε) (by linarith) (by norm_num) (by linarith) (by ring)

/-- Definitional unfolding of `ternaryPerturbationChannel`. -/
theorem ternaryPerturbationChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    ternaryPerturbationChannel ε hε0 hε1 =
      fun z ↦
        if z = false then
          fin3PMF (1 / 3 + ε) (1 / 3) (1 / 3 - ε)
            (by linarith) (by norm_num) (by linarith) (by ring)
        else
          fin3PMF (1 / 3 - ε) (1 / 3) (1 / 3 + ε)
            (by linarith) (by norm_num) (by linarith) (by ring) := by rfl

/-- Evaluation of `ternaryPerturbationChannel` at state `false` ($Z = 0$). -/
@[simp, grind =]
theorem ternaryPerturbationChannel_false (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    ternaryPerturbationChannel ε hε0 hε1 false =
      fin3PMF (1 / 3 + ε) (1 / 3) (1 / 3 - ε)
        (by linarith) (by norm_num) (by linarith) (by ring) := by rfl

/-- Evaluation of `ternaryPerturbationChannel` at state `true` ($Z = 1$). -/
@[simp, grind =]
theorem ternaryPerturbationChannel_true (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    ternaryPerturbationChannel ε hε0 hε1 true =
      fin3PMF (1 / 3 - ε) (1 / 3) (1 / 3 + ε)
        (by linarith) (by norm_num) (by linarith) (by ring) := by rfl

/-- **Exact TV distance of `ternaryPerturbationChannel` from `PMF.uniformFintype (Fin 3)`**
(`sections/appendix_theory.tex`, lines 736–755): for every state $z \in \mathrm{Bool}$,
$d_{\mathrm{TV}}(P_{X \mid Z=z}, \mathrm{Unif}(\mathrm{Fin}\,3)) = \varepsilon$. -/
@[simp, grind =]
theorem pmfTVDist_ternaryPerturbationChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (z : Bool) :
    pmfTVDist (ternaryPerturbationChannel ε hε0 hε1 z) (PMF.uniformFintype (Fin 3)) = ε := by
  have hunif : ∀ i : Fin 3, (PMF.uniformFintype (Fin 3) i).toReal = 1 / 3 := fun _ ↦ by
    simp [PMF.uniformFintype_apply]
  have h1 : |1 / 3 + ε - 1 / 3| = ε := by
    rw [show (1 / 3 + ε - 1 / 3 : ℝ) = ε by ring, abs_of_nonneg hε0]
  have h2 : |1 / 3 - ε - 1 / 3| = ε := by
    rw [show (1 / 3 - ε - 1 / 3 : ℝ) = -ε by ring, abs_neg, abs_of_nonneg hε0]
  cases z <;>
    simp only [ternaryPerturbationChannel_false, ternaryPerturbationChannel_true,
      pmfTVDist_fin3PMF_left, hunif, sub_self, abs_zero, h1, h2] <;>
    ring

/-- The ternary perturbation channel family belongs to
`tvFeasibleChannels Bool (PMF.uniformFintype (Fin 3)) ε`
(`sections/appendix_theory.tex`, line 756). -/
theorem ternaryPerturbationChannel_mem_tvFeasibleChannels
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    ternaryPerturbationChannel ε hε0 hε1 ∈
      tvFeasibleChannels Bool (PMF.uniformFintype (Fin 3)) ε := by
  rw [mem_tvFeasibleChannels_iff]
  intro z
  rw [pmfTVDist_ternaryPerturbationChannel]

/-- Under a uniform state prior $Z \sim \mathrm{Unif}(\mathrm{Bool})$, the output marginal of
`ternaryPerturbationChannel` is `PMF.uniformFintype (Fin 3)`
(`sections/appendix_theory.tex`, lines 758–767). -/
@[simp, grind =]
theorem channelOutputPMF_uniformFintype_ternaryPerturbationChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    channelOutputPMF (PMF.uniformFintype Bool) (ternaryPerturbationChannel ε hε0 hε1) =
      PMF.uniformFintype (Fin 3) := by
  ext i
  apply (ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF _ _).apply_ne_top i)
    ((PMF.uniformFintype (Fin 3)).apply_ne_top i)).mp
  rw [toReal_channelOutputPMF_apply]
  fin_cases i <;> simp <;> ring

/-- Conditional Shannon entropy (in nats) of `ternaryPerturbationChannel ε hε0 hε1 z` equals
`Real.negMulLog (1 / 3 + ε) + Real.negMulLog (1 / 3) + Real.negMulLog (1 / 3 - ε)` for both
$z = \mathrm{false}$ and $z = \mathrm{true}$ (`sections/appendix_theory.tex`, lines 772–783). -/
theorem pmfShannonEntropyReal_ternaryPerturbationChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (z : Bool) :
    pmfShannonEntropyReal (ternaryPerturbationChannel ε hε0 hε1 z) =
      Real.negMulLog (1 / 3 + ε) + Real.negMulLog (1 / 3) + Real.negMulLog (1 / 3 - ε) := by
  cases z <;> simp [ternaryPerturbationChannel_false, ternaryPerturbationChannel_true]; ring

/-- **Mutual information of `ternaryPerturbationChannel` under uniform state input**
(`sections/appendix_theory.tex`, lines 785–791):
$I(Z; X) = \log_2 3 - H(1/3 + \varepsilon, 1/3, 1/3 - \varepsilon)$. -/
theorem channelMutualInfo_uniformFintype_ternaryPerturbationChannel
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    channelMutualInfo (PMF.uniformFintype Bool) (ternaryPerturbationChannel ε hε0 hε1) =
      Real.logb 2 3 -
        (Real.negMulLog (1 / 3 + ε) + Real.negMulLog (1 / 3) + Real.negMulLog (1 / 3 - ε)) /
          Real.log 2 := by
  have hent_out : pmfShannonEntropyReal (PMF.uniformFintype (Fin 3)) = Real.log 3 := by
    simpa [Fintype.card_fin] using
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 3))).mpr rfl
  have hcond : (∑ z : Bool, (PMF.uniformFintype Bool z).toReal *
      pmfShannonEntropyReal (ternaryPerturbationChannel ε hε0 hε1 z)) =
      Real.negMulLog (1 / 3 + ε) + Real.negMulLog (1 / 3) + Real.negMulLog (1 / 3 - ε) := by
    simp_rw [pmfShannonEntropyReal_ternaryPerturbationChannel, ← Finset.sum_mul,
      (PMF.uniformFintype Bool).sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_def, channelOutputPMF_uniformFintype_ternaryPerturbationChannel,
    hent_out, hcond, sub_div, Real.logb]

/-- **Universal TV-constrained capacity lower bound from Example 3**
(`sections/appendix_theory.tex`, lines 785–792):
$\log_2 3 - H(1/3 + \varepsilon, 1/3, 1/3 - \varepsilon) \le \widetilde{C}(\varepsilon)$ for
$Q = \mathrm{Unif}(\mathrm{Fin}\,3)$ and $Z = \mathrm{Bool}$. -/
theorem le_universalTvConstrainedCapacity_ternaryPerturbation
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    Real.logb 2 3 -
        (Real.negMulLog (1 / 3 + ε) + Real.negMulLog (1 / 3) + Real.negMulLog (1 / 3 - ε)) /
          Real.log 2 ≤
      universalTvConstrainedCapacity Bool (PMF.uniformFintype (Fin 3)) ε := by
  rw [← channelMutualInfo_uniformFintype_ternaryPerturbationChannel ε hε0 hε1]
  exact channelMutualInfo_le_universalTvConstrainedCapacity (PMF.uniformFintype Bool)
    (ternaryPerturbationChannel_mem_tvFeasibleChannels ε hε0 hε1)

end TernaryPerturbation

/-! ### 4. Examples 4 & 5: SimpleMark on $Q_t = (0.5, 0.3, 0.2)$ (`appendix_theory.tex`, 794–956) -/

section AsymmetricSimpleMarkExample

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : (∑ z : ZMod 2, f z) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Base three-token distribution $Q_t = (0.5, 0.3, 0.2) = (1/2, 3/10, 1/5)$ on `Fin 3` in
Examples 4 and 5 (`sections/appendix_theory.tex`, lines 797 and 899). -/
def exampleBasePMF : PMF (Fin 3) :=
  fin3PMF (1 / 2) (3 / 10) (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `exampleBasePMF`. -/
theorem exampleBasePMF_def :
    exampleBasePMF =
      fin3PMF (1 / 2) (3 / 10) (1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) :=
  by rfl

/-- Real probability of `exampleBasePMF` at `0 : Fin 3` is $1/2 = 0.5$. -/
@[simp, grind =]
theorem toReal_exampleBasePMF_zero : (exampleBasePMF 0).toReal = 1 / 2 := by
  rw [exampleBasePMF_def, toReal_fin3PMF_zero]

/-- Real probability of `exampleBasePMF` at `1 : Fin 3` is $3/10 = 0.3$. -/
@[simp, grind =]
theorem toReal_exampleBasePMF_one : (exampleBasePMF 1).toReal = 3 / 10 := by
  rw [exampleBasePMF_def, toReal_fin3PMF_one]

/-- Real probability of `exampleBasePMF` at `2 : Fin 3` is $1/5 = 0.2$. -/
@[simp, grind =]
theorem toReal_exampleBasePMF_two : (exampleBasePMF 2).toReal = 1 / 5 := by
  rw [exampleBasePMF_def, toReal_fin3PMF_two]

/-- Perturbed token distribution $P_{X_t \mid Z_t = z_0} = (0.5 + \delta, 0.3, 0.2 - \delta)$ for
$\delta \in [0, 1/5]$ (`sections/appendix_theory.tex`, lines 810 and 903). -/
def exampleAsymmetricPMFZero (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) : PMF (Fin 3) :=
  fin3PMF (1 / 2 + δ) (3 / 10) (1 / 5 - δ) (by linarith) (by norm_num) (by linarith) (by ring)

/-- Definitional unfolding of `exampleAsymmetricPMFZero`. -/
theorem exampleAsymmetricPMFZero_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    exampleAsymmetricPMFZero δ hδ0 hδ1 =
      fin3PMF (1 / 2 + δ) (3 / 10) (1 / 5 - δ)
        (by linarith) (by norm_num) (by linarith) (by ring) := by rfl

/-- Perturbed token distribution $P_{X_t \mid Z_t = z_1} = (0.5 - \delta, 0.3, 0.2 + \delta)$ for
$\delta \in [0, 1/5]$ (`sections/appendix_theory.tex`, lines 814 and 905). -/
def exampleAsymmetricPMFOne (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) : PMF (Fin 3) :=
  fin3PMF (1 / 2 - δ) (3 / 10) (1 / 5 + δ) (by linarith) (by norm_num) (by linarith) (by ring)

/-- Definitional unfolding of `exampleAsymmetricPMFOne`. -/
theorem exampleAsymmetricPMFOne_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    exampleAsymmetricPMFOne δ hδ0 hδ1 =
      fin3PMF (1 / 2 - δ) (3 / 10) (1 / 5 + δ)
        (by linarith) (by norm_num) (by linarith) (by ring) := by rfl

/-- State-conditioned channel family on `ZMod 2 → PMF (Fin 3)` for Examples 4 and 5, mapping vertex
$z_0 = 0$ to $(0.5 + \delta, 0.3, 0.2 - \delta)$ and vertex $z_1 = 1$ to
$(0.5 - \delta, 0.3, 0.2 + \delta)$ (`sections/appendix_theory.tex`, lines 809–815 and 901–906). -/
def exampleAsymmetricChannel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    DiscreteChannel (ZMod 2) (Fin 3) :=
  fun z ↦ if z = 0 then exampleAsymmetricPMFZero δ hδ0 hδ1 else exampleAsymmetricPMFOne δ hδ0 hδ1

/-- Definitional unfolding of `exampleAsymmetricChannel`. -/
theorem exampleAsymmetricChannel_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    exampleAsymmetricChannel δ hδ0 hδ1 =
      fun z ↦
        if z = 0 then exampleAsymmetricPMFZero δ hδ0 hδ1
        else exampleAsymmetricPMFOne δ hδ0 hδ1 := by rfl

/-- Evaluation of `exampleAsymmetricChannel` at vertex $z_0 = 0 \in \mathrm{ZMod}\,2$. -/
@[simp, grind =]
theorem exampleAsymmetricChannel_zero (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    exampleAsymmetricChannel δ hδ0 hδ1 0 = exampleAsymmetricPMFZero δ hδ0 hδ1 := by rfl

/-- Evaluation of `exampleAsymmetricChannel` at vertex $z_1 = 1 \in \mathrm{ZMod}\,2$. -/
@[simp, grind =]
theorem exampleAsymmetricChannel_one (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    exampleAsymmetricChannel δ hδ0 hδ1 1 = exampleAsymmetricPMFOne δ hδ0 hδ1 := by rfl

/-- **Exact TV distance of `exampleAsymmetricChannel` from `exampleBasePMF`**
(`sections/appendix_theory.tex`, lines 817–828 and 907–910): for every state
$z \in \mathrm{ZMod}\,2$, $d_{\mathrm{TV}}(P_{X_t \mid Z_t=z}, Q_t) = \delta$. -/
@[simp, grind =]
theorem pmfTVDist_exampleAsymmetricChannel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) (z : ZMod 2) :
    pmfTVDist (exampleAsymmetricChannel δ hδ0 hδ1 z) exampleBasePMF = δ := by
  have h1 : |1 / 2 + δ - 1 / 2| = δ := by
    rw [show (1 / 2 + δ - 1 / 2 : ℝ) = δ by ring, abs_of_nonneg hδ0]
  have h2 : |1 / 5 - δ - 1 / 5| = δ := by
    rw [show (1 / 5 - δ - 1 / 5 : ℝ) = -δ by ring, abs_neg, abs_of_nonneg hδ0]
  have h3 : |1 / 2 - δ - 1 / 2| = δ := by
    rw [show (1 / 2 - δ - 1 / 2 : ℝ) = -δ by ring, abs_neg, abs_of_nonneg hδ0]
  have h4 : |1 / 5 + δ - 1 / 5| = δ := by
    rw [show (1 / 5 + δ - 1 / 5 : ℝ) = δ by ring, abs_of_nonneg hδ0]
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · simp only [exampleAsymmetricChannel_zero, exampleAsymmetricPMFZero_def,
      pmfTVDist_fin3PMF_left, toReal_exampleBasePMF_zero, toReal_exampleBasePMF_one,
      toReal_exampleBasePMF_two, sub_self, abs_zero, h1, h2]
    ring
  · simp only [exampleAsymmetricChannel_one, exampleAsymmetricPMFOne_def,
      pmfTVDist_fin3PMF_left, toReal_exampleBasePMF_zero, toReal_exampleBasePMF_one,
      toReal_exampleBasePMF_two, sub_self, abs_zero, h3, h4]
    ring

/-- When $\delta \le \varepsilon$, `exampleAsymmetricChannel δ hδ0 hδ1` belongs to
`tvFeasibleChannels (ZMod 2) exampleBasePMF ε`
(`sections/appendix_theory.tex`, lines 823–829 and 907–910). -/
theorem exampleAsymmetricChannel_mem_tvFeasibleChannels {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) (hδε : δ ≤ ε) :
    exampleAsymmetricChannel δ hδ0 hδ1 ∈
      tvFeasibleChannels (ZMod 2) exampleBasePMF ε := by
  rw [mem_tvFeasibleChannels_iff]
  intro z
  rw [pmfTVDist_exampleAsymmetricChannel]
  exact hδε

/-- **Example 5: Uniformity of the SimpleMark state variable $Z_t = (C_M(t) + V_t) \bmod 2$**
(`sections/appendix_theory.tex`, lines 888–912): for any codeword symbol $c \in \mathrm{ZMod}\,2$,
when the secret key $V_t \sim \mathrm{Unif}(\mathrm{ZMod}\,2)$, the induced state distribution of
`simpleMarkTargetVertex c V_t` is `PMF.uniformFintype (ZMod 2)`. -/
theorem map_simpleMarkTargetVertex_zmod_two (c : ZMod 2) :
    (PMF.uniformFintype (ZMod 2)).map (simpleMarkTargetVertex c) =
      PMF.uniformFintype (ZMod 2) :=
  map_simpleMarkTargetVertex_uniformFintype c

/-- Under a uniform state distribution on `ZMod 2`, the output marginal of
`exampleAsymmetricChannel δ hδ0 hδ1` equals `exampleBasePMF`
(`sections/appendix_theory.tex`, lines 831–842 and 912–921). -/
@[simp, grind =]
theorem channelOutputPMF_uniformFintype_exampleAsymmetricChannel
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    channelOutputPMF (PMF.uniformFintype (ZMod 2)) (exampleAsymmetricChannel δ hδ0 hδ1) =
      exampleBasePMF := by
  ext i
  apply (ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF _ _).apply_ne_top i)
    (exampleBasePMF.apply_ne_top i)).mp
  rw [toReal_channelOutputPMF_apply, sum_zmod_two]
  fin_cases i <;>
    simp [exampleAsymmetricPMFZero_def, exampleAsymmetricPMFOne_def] <;>
    ring

/-- **Examples 4 & 5: Boxed mutual-information formula for `exampleAsymmetricChannel`**
(`sections/appendix_theory.tex`, lines 857–865 and 936–944):
$I(Z_t; X_t) = H(0.5, 0.3, 0.2) - \frac{1}{2} H(0.5 + \delta, 0.3, 0.2 - \delta) -
\frac{1}{2} H(0.5 - \delta, 0.3, 0.2 + \delta)$ (in bits). -/
theorem channelMutualInfo_uniformFintype_exampleAsymmetricChannel
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    channelMutualInfo (PMF.uniformFintype (ZMod 2)) (exampleAsymmetricChannel δ hδ0 hδ1) =
      (pmfShannonEntropyReal exampleBasePMF -
        (1 / 2 : ℝ) * pmfShannonEntropyReal (exampleAsymmetricChannel δ hδ0 hδ1 0) -
        (1 / 2 : ℝ) * pmfShannonEntropyReal (exampleAsymmetricChannel δ hδ0 hδ1 1)) /
      Real.log 2 := by
  rw [channelMutualInfo_def, channelOutputPMF_uniformFintype_exampleAsymmetricChannel,
    sum_zmod_two]
  simp only [PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **Example 5: Mutual information under the SimpleMark state variable
$Z_t = (c + V_t) \bmod 2$** (`sections/appendix_theory.tex`, lines 888–945): for any code symbol
$c \in \mathrm{ZMod}\,2$ and uniform key $V_t \sim \mathrm{Unif}(\mathrm{ZMod}\,2)$, the induced
single-letter mutual information equals the boxed formula of Examples 4 and 5. -/
theorem channelMutualInfo_simpleMarkTargetVertex_exampleAsymmetricChannel
    (c : ZMod 2) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    channelMutualInfo ((PMF.uniformFintype (ZMod 2)).map (simpleMarkTargetVertex c))
        (exampleAsymmetricChannel δ hδ0 hδ1) =
      (pmfShannonEntropyReal exampleBasePMF -
        (1 / 2 : ℝ) * pmfShannonEntropyReal (exampleAsymmetricChannel δ hδ0 hδ1 0) -
        (1 / 2 : ℝ) * pmfShannonEntropyReal (exampleAsymmetricChannel δ hδ0 hδ1 1)) /
      Real.log 2 := by
  rw [map_simpleMarkTargetVertex_zmod_two,
    channelMutualInfo_uniformFintype_exampleAsymmetricChannel]

/-- **Examples 4 & 5: Universal TV-constrained capacity lower bound on `exampleBasePMF`**
(`sections/appendix_theory.tex`, lines 876–884 and 954–955): for any
$\delta \in [0, \min(\varepsilon, 1/5)]$, the boxed mutual information lower-bounds
$\widetilde{C}_t(\varepsilon)$. -/
theorem le_universalTvConstrainedCapacity_exampleAsymmetricChannel {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) (hδε : δ ≤ ε) :
    (pmfShannonEntropyReal exampleBasePMF -
        (1 / 2 : ℝ) * pmfShannonEntropyReal (exampleAsymmetricChannel δ hδ0 hδ1 0) -
        (1 / 2 : ℝ) * pmfShannonEntropyReal (exampleAsymmetricChannel δ hδ0 hδ1 1)) /
      Real.log 2 ≤
      universalTvConstrainedCapacity (ZMod 2) exampleBasePMF ε := by
  rw [← channelMutualInfo_uniformFintype_exampleAsymmetricChannel δ hδ0 hδ1]
  exact channelMutualInfo_le_universalTvConstrainedCapacity (PMF.uniformFintype (ZMod 2))
    (exampleAsymmetricChannel_mem_tvFeasibleChannels hδ0 hδ1 hδε)

end AsymmetricSimpleMarkExample

/-! ### 5. Finite-Blocklength Instantiations (`appendix_theory.tex`, lines 961–1246) -/

section FiniteBlocklengthExamples

private lemma watermarkCodewordError_of_key_indep {n : ℕ} {M V Z X : Type*}
    [Fintype V] [Fintype X] [DecidableEq M]
    (P_V : PMF (Fin n → V)) (z : Fin n → M → Z) (W : Fin n → DiscreteChannel Z X)
    (dec_X : (Fin n → X) → M) (m : M) :
    watermarkCodewordError P_V (fun t m' _ ↦ z t m') W (fun xv ↦ dec_X xv.1) m =
      ∑ x : Fin n → X,
        if dec_X x ≠ m then ∏ t : Fin n, (W t (z t m) (x t)).toReal else 0 := by
  rw [watermarkCodewordError_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hdec : dec_X x = m
  · simp [hdec]
  · simp only [ne_eq, hdec, not_false_eq_true, ↓reduceIte, watermarkObservationChannel_apply,
      watermarkSeqCondPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_prod, ← Finset.sum_mul,
      P_V.sum_toReal_eq_one, one_mul]

/-- Maximum-likelihood one-shot decoder $\widehat{M}(x, v) = x_0$ for Example 1 of the
finite-blocklength instantiations (`sections/appendix_theory.tex`, lines 1011–1018). -/
def oneShotBinaryDecoder {V : Type*} (xv : (Fin 1 → Bool) × (Fin 1 → V)) : Bool :=
  xv.1 0

/-- Definitional unfolding of `oneShotBinaryDecoder`. -/
theorem oneShotBinaryDecoder_def {V : Type*} (xv : (Fin 1 → Bool) × (Fin 1 → V)) :
    oneShotBinaryDecoder xv = xv.1 0 := by rfl

/-- Conditional codeword error probability in the one-shot binary model ($k = 1, n = 1$) equals
$1/2 - \varepsilon$ for both messages $m \in \mathrm{Bool}$
(`sections/appendix_theory.tex`, lines 1031–1046). -/
theorem watermarkCodewordError_oneShotBinary {V : Type*} [Fintype V]
    (P_V : PMF (Fin 1 → V)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (m : Bool) :
    watermarkCodewordError P_V (fun (_ : Fin 1) (b : Bool) (_ : V) ↦ b)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) (fun xv ↦ xv.1 0) m = 1 / 2 - ε := by
  rw [watermarkCodewordError_of_key_indep P_V (fun (_ : Fin 1) (b : Bool) ↦ b)
    (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) (fun x ↦ x 0) m]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e.symm.sum_comp]
  have hprod : ∀ b : Bool,
      (∏ t : Fin 1, (binaryPerturbationChannel ε hε0 hε1 m (e.symm b t)).toReal) =
        (binaryPerturbationChannel ε hε0 hε1 m b).toReal := fun b ↦ by
    rw [Fin.prod_univ_one]
    rfl
  have heval : ∀ b : Bool, e.symm b 0 = b := fun b ↦ rfl
  simp_rw [hprod, heval]
  cases m <;> simp [toReal_binaryPerturbationChannel_apply]

/-- **Finite-blocklength Example 1: One-shot binary model ($k = 1, n = 1$) block error
probability** (`sections/appendix_theory.tex`, lines 976–1056):
$P_e^{(1)} = 1/2 - \varepsilon$. -/
theorem watermarkBlockError_oneShotBinary {V : Type*} [Fintype V]
    (P_V : PMF (Fin 1 → V)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    watermarkBlockError P_V (fun (_ : Fin 1) (m : Bool) (_ : V) ↦ m)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) (fun xv ↦ xv.1 0) = 1 / 2 - ε := by
  rw [watermarkBlockError_def]
  simp_rw [watermarkCodewordError_oneShotBinary]
  simp [Fintype.card_bool]
  ring

/-- Majority-vote decoder $\widehat{M}(x, v) = \mathbf{1}\{\sum_{t=1}^n \mathbf{1}\{x_t = 1\} >
n / 2\}$ for the $n$-step repetition scheme (`sections/appendix_theory.tex`, lines 1076–1083). -/
def majorityVoteDecoder {n : ℕ} {V : Type*} (xv : (Fin n → Bool) × (Fin n → V)) : Bool :=
  decide (n < 2 * (Finset.univ.filter fun t : Fin n ↦ xv.1 t = true).card)

/-- Definitional unfolding of `majorityVoteDecoder`. -/
theorem majorityVoteDecoder_def {n : ℕ} {V : Type*} (xv : (Fin n → Bool) × (Fin n → V)) :
    majorityVoteDecoder xv =
      decide (n < 2 * (Finset.univ.filter fun t : Fin n ↦ xv.1 t = true).card) := by rfl

private def flipFinset {n : ℕ} (b : Bool) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦ x t ≠ b

private def flipEquiv (n : ℕ) (b : Bool) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := flipFinset b
  invFun S t := if t ∈ S then !b else b
  left_inv x := by
    funext t
    simp only [flipFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b <;> cases hxt : x t <;> simp
  right_inv S := by
    ext t
    simp [flipFinset]

private lemma prod_toReal_binaryPerturbationChannel_eq_pow_flipFinset {n : ℕ}
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (b : Bool) (x : Fin n → Bool) :
    (∏ t : Fin n, (binaryPerturbationChannel ε hε0 hε1 b (x t)).toReal) =
      (1 / 2 - ε) ^ (flipFinset b x).card * (1 / 2 + ε) ^ (n - (flipFinset b x).card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n ↦ x t ≠ b)]
  have h1 : (∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ x t ≠ b),
      (binaryPerturbationChannel ε hε0 hε1 b (x t)).toReal) =
      (1 / 2 - ε) ^ (flipFinset b x).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [toReal_binaryPerturbationChannel_apply, ite_eq_right (Finset.mem_filter.mp ht).2]
  have h2 : (∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬x t ≠ b),
      (binaryPerturbationChannel ε hε0 hε1 b (x t)).toReal) =
      (1 / 2 + ε) ^ (n - (flipFinset b x).card) := by
    have hcard : (Finset.univ.filter (fun t : Fin n ↦ ¬x t ≠ b)).card =
        n - (flipFinset b x).card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun t : Fin n ↦ x t ≠ b)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      change (flipFinset b x).card +
        (Finset.univ.filter (fun t : Fin n ↦ ¬x t ≠ b)).card = n at hadd
      omega
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hxt : x t = b := not_ne_iff.mp (Finset.mem_filter.mp ht).2
    rw [toReal_binaryPerturbationChannel_apply, ite_eq_left hxt]
  rw [h1, h2]

private lemma majorityVote_ne_iff_card_flipFinset (m : ℕ) (b : Bool)
    (x : Fin (2 * m + 1) → Bool) :
    decide (2 * m + 1 < 2 * (Finset.univ.filter fun t : Fin (2 * m + 1) ↦ x t = true).card) ≠ b ↔
      m + 1 ≤ (flipFinset b x).card := by
  cases b with
  | false =>
    have eq_set : (Finset.univ.filter fun t : Fin (2 * m + 1) ↦ x t = true) =
        flipFinset false x := by
      ext t; simp [flipFinset]
    rw [eq_set]
    simp only [ne_eq, decide_eq_false_iff_not, not_not]
    omega
  | true =>
    have hadd : (Finset.univ.filter fun t : Fin (2 * m + 1) ↦ x t = true).card +
        (flipFinset true x).card = 2 * m + 1 := by
      simpa [flipFinset] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m + 1))))
          (p := fun t : Fin (2 * m + 1) ↦ x t = true)
    simp only [ne_eq, decide_eq_true_eq]
    omega

private lemma sum_finset_card_eq_sum_range {n : ℕ} (g : ℕ → ℝ) :
    (∑ S : Finset (Fin n), g S.card) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * g j := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (n + 1))
    (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
    Finset.sum_const, hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Conditional codeword error probability of the odd-length repetition scheme ($n = 2m + 1$)
under majority-vote decoding equals the binomial tail sum for both messages $b \in \mathrm{Bool}$
(`sections/appendix_theory.tex`, lines 1090–1109). -/
theorem watermarkCodewordError_repetition_odd {V : Type*} [Fintype V]
    (m : ℕ) (P_V : PMF (Fin (2 * m + 1) → V))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (b : Bool) :
    watermarkCodewordError P_V (fun (_ : Fin (2 * m + 1)) (b' : Bool) (_ : V) ↦ b')
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) majorityVoteDecoder b =
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
        (Nat.choose (2 * m + 1) j : ℝ) * (1 / 2 - ε) ^ j *
          (1 / 2 + ε) ^ ((2 * m + 1) - j) := by
  rw [show (majorityVoteDecoder : (Fin (2 * m + 1) → Bool) × (Fin (2 * m + 1) → V) → Bool) =
      fun xv ↦ decide (2 * m + 1 <
        2 * (Finset.univ.filter fun t : Fin (2 * m + 1) ↦ xv.1 t = true).card) from
      funext majorityVoteDecoder_def,
    watermarkCodewordError_of_key_indep P_V (fun (_ : Fin (2 * m + 1)) (b' : Bool) ↦ b')
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1)
      (fun x ↦ decide (2 * m + 1 <
        2 * (Finset.univ.filter fun t : Fin (2 * m + 1) ↦ x t = true).card)) b]
  simp_rw [majorityVote_ne_iff_card_flipFinset,
    prod_toReal_binaryPerturbationChannel_eq_pow_flipFinset]
  rw [Fintype.sum_equiv (flipEquiv (2 * m + 1) b)
    (fun x : Fin (2 * m + 1) → Bool ↦
      if m + 1 ≤ (flipFinset b x).card then
        (1 / 2 - ε) ^ (flipFinset b x).card * (1 / 2 + ε) ^ (2 * m + 1 - (flipFinset b x).card)
      else 0)
    (fun S : Finset (Fin (2 * m + 1)) ↦
      if m + 1 ≤ S.card then (1 / 2 - ε) ^ S.card * (1 / 2 + ε) ^ (2 * m + 1 - S.card) else 0)
    (fun _ ↦ rfl)]
  rw [sum_finset_card_eq_sum_range
    (fun j ↦ if m + 1 ≤ j then (1 / 2 - ε) ^ j * (1 / 2 + ε) ^ (2 * m + 1 - j) else 0)]
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun j _ ↦ by ring
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- **Finite-blocklength Example 2: Repetition over $n = 2m + 1$ time steps with $k = 1$**
(`sections/appendix_theory.tex`, lines 1059–1124): under majority-vote decoding, the block error
probability equals the exact binomial tail sum
$P_e^{(2m+1)} = \sum_{j=m+1}^{2m+1} \binom{2m+1}{j} (1/2 - \varepsilon)^j
(1/2 + \varepsilon)^{2m+1-j}$. -/
theorem watermarkBlockError_repetition_odd {V : Type*} [Fintype V]
    (m : ℕ) (P_V : PMF (Fin (2 * m + 1) → V))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    watermarkBlockError P_V (fun (_ : Fin (2 * m + 1)) (b : Bool) (_ : V) ↦ b)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) majorityVoteDecoder =
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
        (Nat.choose (2 * m + 1) j : ℝ) * (1 / 2 - ε) ^ j *
          (1 / 2 + ε) ^ ((2 * m + 1) - j) := by
  rw [watermarkBlockError_def]
  simp_rw [watermarkCodewordError_repetition_odd]
  simp [Fintype.card_bool]

/-- Exponential upper bound on the odd-length repetition block error:
$P_e^{(2m+1)} \le (1 - 2 \varepsilon) (1 - 4 \varepsilon^2)^m$ for all
$\varepsilon \in [0, 1/2]$ (`sections/appendix_theory.tex`, line 1123). -/
theorem watermarkBlockError_repetition_odd_le {V : Type*} [Fintype V]
    (m : ℕ) (P_V : PMF (Fin (2 * m + 1) → V))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    watermarkBlockError P_V (fun (_ : Fin (2 * m + 1)) (b : Bool) (_ : V) ↦ b)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) majorityVoteDecoder ≤
      (1 - 2 * ε) * (1 - 4 * ε ^ 2) ^ m := by
  rw [watermarkBlockError_repetition_odd]
  have hterm : ∀ j ∈ Finset.Icc (m + 1) (2 * m + 1),
      (Nat.choose (2 * m + 1) j : ℝ) * (1 / 2 - ε) ^ j * (1 / 2 + ε) ^ ((2 * m + 1) - j) ≤
        (Nat.choose (2 * m + 1) j : ℝ) * ((1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m) := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hlo, hhi⟩
    have hsplit : j = (m + 1) + (j - (m + 1)) := by omega
    have hexp : (j - (m + 1)) + ((2 * m + 1) - j) = m := by omega
    have hpow_le : (1 / 2 - ε) ^ (j - (m + 1)) ≤ (1 / 2 + ε) ^ (j - (m + 1)) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hprod : (1 / 2 - ε) ^ j * (1 / 2 + ε) ^ ((2 * m + 1) - j) ≤
        (1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m := by
      calc (1 / 2 - ε) ^ j * (1 / 2 + ε) ^ ((2 * m + 1) - j)
          = (1 / 2 - ε) ^ (m + 1) * (1 / 2 - ε) ^ (j - (m + 1)) *
              (1 / 2 + ε) ^ ((2 * m + 1) - j) := by rw [← pow_add, ← hsplit]
        _ ≤ (1 / 2 - ε) ^ (m + 1) * (1 / 2 + ε) ^ (j - (m + 1)) *
              (1 / 2 + ε) ^ ((2 * m + 1) - j) := by
            have h1 : 0 ≤ (1 / 2 - ε) ^ (m + 1) := pow_nonneg (by linarith) _
            have h2 : 0 ≤ (1 / 2 + ε) ^ ((2 * m + 1) - j) := pow_nonneg (by linarith) _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1) h2
        _ = (1 / 2 - ε) ^ (m + 1) * (1 / 2 + ε) ^ m := by rw [mul_assoc, ← pow_add, hexp]
        _ = (1 / 2 - ε) * ((1 / 2 - ε) * (1 / 2 + ε)) ^ m := by rw [pow_succ', mul_assoc, ← mul_pow]
        _ = (1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m := by ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
  have hsub : Finset.Icc (m + 1) (2 * m + 1) ⊆ Finset.range ((2 * m + 1) + 1) := fun j hj ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
  have hsum_choose :
      (∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ)) ≤
        (2 : ℝ) ^ (2 * m + 1) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.choose (2 * m + 1) j))
    have htot : (∑ j ∈ Finset.range ((2 * m + 1) + 1), (Nat.choose (2 * m + 1) j : ℝ)) =
        (2 : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast Nat.sum_range_choose (2 * m + 1)
    exact hle.trans_eq htot
  have hbase_nn : 0 ≤ (1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m :=
    mul_nonneg (by linarith) (pow_nonneg (by nlinarith) m)
  calc ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (1 / 2 - ε) ^ j * (1 / 2 + ε) ^ ((2 * m + 1) - j)
      ≤ ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * ((1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ)) *
          ((1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m) := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ (2 * m + 1) * ((1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_right hsum_choose hbase_nn
    _ = (1 - 2 * ε) * (1 - 4 * ε ^ 2) ^ m := by
        rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        calc (4 : ℝ) ^ m * 2 * ((1 / 2 - ε) * (1 / 4 - ε ^ 2) ^ m)
            = (2 * (1 / 2 - ε)) * ((4 : ℝ) ^ m * (1 / 4 - ε ^ 2) ^ m) := by ring
          _ = (1 - 2 * ε) * (4 * (1 / 4 - ε ^ 2)) ^ m := by rw [← mul_pow]; ring
          _ = (1 - 2 * ε) * (1 - 4 * ε ^ 2) ^ m := by ring

/-- **Finite-blocklength Example 2 (Asymptotic decay)**: for any fixed $\varepsilon \in (0, 1/2]$,
the majority-vote block error $P_e^{(2m+1)}$ vanishes as $m \to \infty$
(`sections/appendix_theory.tex`, line 1123). -/
theorem tendsto_watermarkBlockError_repetition_odd {V : Type*} [Fintype V]
    (P_V : ∀ m : ℕ, PMF (Fin (2 * m + 1) → V))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Filter.Tendsto
      (fun m : ℕ ↦
        watermarkBlockError (P_V m) (fun (_ : Fin (2 * m + 1)) (b : Bool) (_ : V) ↦ b)
          (fun _ ↦ binaryPerturbationChannel ε hε0.le hε1) majorityVoteDecoder)
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - 4 * ε ^ 2) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 - 2 * ε) * (1 - 4 * ε ^ 2) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 1 - 2 * ε)).mul hpow
  exact squeeze_zero (fun m ↦ watermarkBlockError_nonneg _ _ _ _)
    (fun m ↦ watermarkBlockError_repetition_odd_le m (P_V m) ε hε0.le hε1) hlim

/-- Conditional codeword error probability for transmitting two independent message bits across
two time steps ($k = 2, n = 2$) with coordinate-wise ML decoding `Prod.fst`
(`sections/appendix_theory.tex`, lines 1125–1177). -/
theorem watermarkCodewordError_twoBitTwoStep {V : Type*} [Fintype V]
    (P_V : PMF (Fin 2 → V)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (m : Fin 2 → Bool) :
    watermarkCodewordError P_V
      (fun (t : Fin 2) (m' : Fin 2 → Bool) (_ : V) ↦ m' t)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) Prod.fst m =
      1 - (1 / 2 + ε) ^ 2 := by
  rw [show (Prod.fst : (Fin 2 → Bool) × (Fin 2 → V) → (Fin 2 → Bool)) = fun xv ↦ xv.1 from rfl,
    watermarkCodewordError_of_key_indep P_V
      (fun (t : Fin 2) (m' : Fin 2 → Bool) ↦ m' t)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) (fun x ↦ x) m]
  have htot : (∑ x : Fin 2 → Bool,
      ∏ t : Fin 2, (binaryPerturbationChannel ε hε0 hε1 (m t) (x t)).toReal) = 1 := by
    have hpi := (PMF.pi fun t : Fin 2 ↦ binaryPerturbationChannel ε hε0 hε1 (m t)).sum_toReal_eq_one
    simpa [PMF.pi_apply, ENNReal.toReal_prod] using hpi
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 2 → Bool))
    (fun x : Fin 2 → Bool ↦ ∏ t : Fin 2, (binaryPerturbationChannel ε hε0 hε1 (m t) (x t)).toReal)
    (Finset.mem_univ m)
  have hself : (∏ t : Fin 2, (binaryPerturbationChannel ε hε0 hε1 (m t) (m t)).toReal) =
      (1 / 2 + ε) ^ 2 := by
    rw [Fin.prod_univ_two, toReal_binaryPerturbationChannel_self,
      toReal_binaryPerturbationChannel_self, sq]
  have herase : (∑ x : Fin 2 → Bool,
      if x ≠ m then ∏ t : Fin 2, (binaryPerturbationChannel ε hε0 hε1 (m t) (x t)).toReal else 0) =
      ∑ x ∈ Finset.univ.erase m,
        ∏ t : Fin 2, (binaryPerturbationChannel ε hε0 hε1 (m t) (x t)).toReal := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp [Finset.mem_erase]
  rw [herase]
  linarith

/-- **Finite-blocklength Example 3: Four messages over two time steps ($k = 2, n = 2$) block error
probability** (`sections/appendix_theory.tex`, lines 1125–1190):
$P_e^{(2)} = 1 - (1/2 + \varepsilon)^2$. -/
theorem watermarkBlockError_twoBitTwoStep {V : Type*} [Fintype V]
    (P_V : PMF (Fin 2 → V)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    watermarkBlockError P_V
      (fun (t : Fin 2) (m : Fin 2 → Bool) (_ : V) ↦ m t)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) Prod.fst =
      1 - (1 / 2 + ε) ^ 2 := by
  rw [watermarkBlockError_def]
  simp_rw [watermarkCodewordError_twoBitTwoStep]
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

/-- Equivalent form of `watermarkBlockError_twoBitTwoStep` in terms of the per-coordinate flip
probability $1/2 - \varepsilon$ (`sections/appendix_theory.tex`, lines 1179–1183):
$P_e^{(2)} = 1 - (1 - (1/2 - \varepsilon))^2$. -/
theorem watermarkBlockError_twoBitTwoStep_eq_sub_one_sub_sq {V : Type*} [Fintype V]
    (P_V : PMF (Fin 2 → V)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    watermarkBlockError P_V
      (fun (t : Fin 2) (m : Fin 2 → Bool) (_ : V) ↦ m t)
      (fun _ ↦ binaryPerturbationChannel ε hε0 hε1) Prod.fst =
      1 - (1 - (1 / 2 - ε)) ^ 2 := by
  rw [watermarkBlockError_twoBitTwoStep]
  ring

/-- **Finite-blocklength Example 4 (Part 1): General finite-blocklength numerical specialization at
$k = 100, n = 1000, P_e^{(1000)} \le 10^{-3}$** (`sections/appendix_theory.tex`, lines 1213–1236):
if $|M| = 2^{100}$, $W_t \in \mathcal{F}_t(\varepsilon)$ for all $t \in \mathrm{Fin}\,1000$, and
$P_e^{(1000)} \le 1/1000$, then
$1/10 \le \frac{1}{1000} \sum_{t=1}^{1000} \widetilde{C}_t(\varepsilon) + 11/10000$. -/
theorem one_tenth_le_avg_universalTvConstrainedCapacity_add_100_1000
    {M V Z X : Type*} [Fintype M] [DecidableEq M] [Fintype V] [Fintype Z] [Fintype X]
    (hcard : Fintype.card M = 2 ^ 100)
    (P_V : PMF (Fin 1000 → V)) (z : Fin 1000 → M → V → Z)
    {Q : Fin 1000 → PMF X} {ε : ℝ} {W : Fin 1000 → DiscreteChannel Z X}
    (hW : ∀ t : Fin 1000, W t ∈ tvFeasibleChannels Z (Q t) ε)
    (dec : (Fin 1000 → X) × (Fin 1000 → V) → M)
    (hPe : watermarkBlockError P_V z W dec ≤ 1 / 1000) :
    (1 / 10 : ℝ) ≤
      (1 / 1000 : ℝ) * (∑ t : Fin 1000, universalTvConstrainedCapacity Z (Q t) ε) +
        11 / 10000 := by
  have hconv := rate_le_avg_universalTvConstrainedCapacity_add
    (n := 1000) (k := 100) (by decide) hcard P_V z hW dec
  norm_num at hconv
  linarith

/-- **Finite-blocklength Example 4 (Part 2): Numerical lower bound $0.0989 = 989 / 10000$ on the
average single-letter constrained capacity** (`sections/appendix_theory.tex`, lines 1237–1243):
under the hypotheses of Example 4 ($k = 100, n = 1000, P_e^{(1000)} \le 10^{-3}$),
$989 / 10000 \le \frac{1}{1000} \sum_{t=1}^{1000} \widetilde{C}_t(\varepsilon)$. -/
theorem lower_bound_avg_universalTvConstrainedCapacity_100_1000
    {M V Z X : Type*} [Fintype M] [DecidableEq M] [Fintype V] [Fintype Z] [Fintype X]
    (hcard : Fintype.card M = 2 ^ 100)
    (P_V : PMF (Fin 1000 → V)) (z : Fin 1000 → M → V → Z)
    {Q : Fin 1000 → PMF X} {ε : ℝ} {W : Fin 1000 → DiscreteChannel Z X}
    (hW : ∀ t : Fin 1000, W t ∈ tvFeasibleChannels Z (Q t) ε)
    (dec : (Fin 1000 → X) × (Fin 1000 → V) → M)
    (hPe : watermarkBlockError P_V z W dec ≤ 1 / 1000) :
    (989 / 10000 : ℝ) ≤
      (1 / 1000 : ℝ) * ∑ t : Fin 1000, universalTvConstrainedCapacity Z (Q t) ε := by
  linarith [one_tenth_le_avg_universalTvConstrainedCapacity_add_100_1000
    hcard P_V z hW dec hPe]

/-- **Joint end-to-end non-vacuity witness**: on the non-degenerate binary alphabet `Bool` at
$\varepsilon = 1 / 10$, `binaryPerturbationChannel` simultaneously satisfies the TV feasibility
constraint (`tvFeasibleChannels`), realizes the closed-form SimpleMark `twoScalarTilt`, attains
strictly positive mutual information bounded by `tvConstrainedCapacity`, admits a strictly positive
achievable DMC rate (`IsAchievableMaxRate`), and satisfies the exact one-shot block-error and
Fano converse bounds. -/
theorem nonvacuity_binary_simpleMark_pipeline :
    let Q := PMF.uniformFintype Bool
    let W := binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num)
    W ∈ tvFeasibleChannels Bool Q (1 / 10) ∧
      0 < channelMutualInfo Q W ∧
      (∃ R : ℝ, 0 < R ∧ IsAchievableMaxRate W R) ∧
      watermarkBlockError (PMF.uniformFintype (Fin 1 → Bool))
        (fun (_ : Fin 1) (m : Bool) (_ : Bool) ↦ m) (fun _ ↦ W) oneShotBinaryDecoder = 2 / 5 ∧
      0 < universalTvConstrainedCapacity Bool Q (1 / 10) := by
  dsimp only
  have hmem := binaryPerturbationChannel_mem_tvFeasibleChannels (1 / 10) (by norm_num) (by norm_num)
  have hpos := channelMutualInfo_binaryPerturbation_one_tenth_pos
  have hR : ∃ R : ℝ, 0 < R ∧
      IsAchievableMaxRate (binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num)) R := by
    refine ⟨channelMutualInfo (PMF.uniformFintype Bool)
      (binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num)) / 2, half_pos hpos, ?_⟩
    exact isAchievableMaxRate_of_lt_channelMutualInfo (PMF.uniformFintype Bool)
      (half_pos hpos).le (half_lt_self hpos)
  have herr : watermarkBlockError (PMF.uniformFintype (Fin 1 → Bool))
      (fun (_ : Fin 1) (m : Bool) (_ : Bool) ↦ m)
      (fun _ ↦ binaryPerturbationChannel (1 / 10) (by norm_num) (by norm_num))
      oneShotBinaryDecoder = 2 / 5 := by
    have h1 := watermarkBlockError_oneShotBinary (PMF.uniformFintype (Fin 1 → Bool))
      (1 / 10) (by norm_num) (by norm_num)
    have hdec : (oneShotBinaryDecoder : (Fin 1 → Bool) × (Fin 1 → Bool) → Bool) =
        fun xv ↦ xv.1 0 := funext oneShotBinaryDecoder_def
    rw [hdec, h1]
    norm_num
  exact ⟨hmem, hpos, hR, herr, universalTvConstrainedCapacity_bool_one_tenth_pos⟩

end FiniteBlocklengthExamples

end Papers.arxiv_2610_05712

end
