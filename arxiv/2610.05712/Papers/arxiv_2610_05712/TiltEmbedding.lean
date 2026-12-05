module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Wanrong Zhang, Weitong Ruan,
Lav R. Varshney, Daniel Alabi, "SimpleMark: Fast Multi-Bit Text Watermarking under f-Divergence
Constraints", arXiv:2610.05712 (v1), https://arxiv.org/abs/2610.05712. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_05712.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Closed-Form Two-Scalar Tilt Watermark Embedding and Maximum-Likelihood Decoding

This module formalizes Section 3.1 (`sections/theory.tex`, lines 1–124) and Appendix B
(`sections/appendix_theory.tex`, Algorithms 1 and 2, lines 1–96) of SimpleMark
(`arXiv:2610.05712v1`):

1. **Message encoding and modular target-vertex shift** (`\label{eq:simplemark_channel_input}`,
   Algorithm `\label{alg:pk-tv-encoder}`): linear generator-matrix encoding `linearCodeword` over
   $\mathbb{Z}/q\mathbb{Z}$, keyed modular vertex shift `simpleMarkTargetVertex`, bijectivity in
   the shared key symbol, and uniformity preservation on `PMF.uniformFintype (ZMod q)`.
2. **Indicator embedding cost, target-bin mass, and two-scalar tilt**
   (`\label{eq:simplemark_embedding}`, Figure `\label{fig:diagram}`):
   vertex-mismatch cost `simpleMarkCost`, target-bin mass `targetBinMass` (including the
   one-token-per-vertex bijection identity `targetBinMass_equiv` of Figure 1(b)), expected
   embedding cost `expectedSimpleMarkCost = 1 - targetBinMass`, tilt multipliers `tiltAlpha` and
   `tiltBeta`, and the two-scalar tilted distribution `twoScalarTilt`.
3. **Bernoulli data-processing reduction and closed-form TV optimality**: using canonical
   `InformationTheory.pmfTVDist`, TV data-processing bound
   `|targetBinMass σ z P - targetBinMass σ z Q| ≤ pmfTVDist P Q`, exact attainment by
   `twoScalarTilt`, closed-form TV-optimal target mass `tvOptimalTargetMass` and its $\alpha$-capped
   variant `cappedTvOptimalTargetMass`, and global constrained optimality of `twoScalarTilt` under
   the TV budget $\varepsilon$.
4. **Bernoulli data-processing reduction and closed-form KL optimality**
   (`\label{eq:simplemark_embedding}`, Footnote 1, Algorithm 1):
   using canonical `InformationTheory.binaryKLDiv`
   (`PaperLib.Statistics.Sequential.InformationBound`), exact attainment
   `discreteKLDiv_twoScalarTilt`, fiberwise log-sum data-processing inequality
   `binaryKLDiv_targetBinMass_le_discreteKLDiv`, continuity and strict monotonicity on $[B, 1]$,
   intermediate-value root construction `klOptimalTargetMass` with uniqueness and saturation at $1$
   when $\varepsilon \ge \log(1 / B)$, global constrained optimality of `twoScalarTilt` under the
   KL budget $\varepsilon$, and the $\alpha$-capped KL target mass `cappedKlOptimalTargetMass`
   preserving both the multiplier cap $\alpha \le \alpha_{\max}$ and KL budget $\le \varepsilon$.
5. **Log-likelihood message decoding** (`sections/theory.tex` lines 75–117,
   Algorithm `\label{alg:pk-tv-decoder}`): per-symbol log-likelihood `symbolLogLikelihood`,
   additive block codeword score `codewordLogLikelihoodScore`, exponential product-channel bridge
   `exp_codewordLogLikelihoodScore` / `exp_codewordLogLikelihoodScore_eq_pi`, order equivalence
   `codewordLogLikelihoodScore_le_iff`, and explicit maximum-likelihood message decoding
   (`mlMessageScore`, `IsMLDecodedMessage`, `mlDecoder`, `prod_likelihood_le_mlDecoder`).

## Main declarations

- `Papers.arxiv_2610_05712.linearCodeword`,
  `Papers.arxiv_2610_05712.simpleMarkTargetVertex`,
  `Papers.arxiv_2610_05712.map_simpleMarkTargetVertex_uniformFintype`.
- `Papers.arxiv_2610_05712.simpleMarkCost`,
  `Papers.arxiv_2610_05712.targetBinMass`,
  `Papers.arxiv_2610_05712.targetBinMass_equiv`,
  `Papers.arxiv_2610_05712.expectedSimpleMarkCost`,
  `Papers.arxiv_2610_05712.expectedSimpleMarkCost_eq_one_sub_targetBinMass`,
  `Papers.arxiv_2610_05712.tiltAlpha`, `Papers.arxiv_2610_05712.tiltBeta`,
  `Papers.arxiv_2610_05712.twoScalarTilt`,
  `Papers.arxiv_2610_05712.targetBinMass_twoScalarTilt`,
  `Papers.arxiv_2610_05712.expectedSimpleMarkCost_twoScalarTilt`,
  `Papers.arxiv_2610_05712.twoScalarTilt_self`.
- `Papers.arxiv_2610_05712.abs_targetBinMass_sub_le_pmfTVDist`,
  `Papers.arxiv_2610_05712.pmfTVDist_twoScalarTilt`,
  `Papers.arxiv_2610_05712.tvOptimalTargetMass`,
  `Papers.arxiv_2610_05712.cappedTvOptimalTargetMass`,
  `Papers.arxiv_2610_05712.targetBinMass_le_tvOptimalTargetMass_of_pmfTVDist_le`,
  `Papers.arxiv_2610_05712.expectedSimpleMarkCost_twoScalarTilt_tvOptimalTargetMass_le`.
- `Papers.arxiv_2610_05712.discreteKLDiv_twoScalarTilt`,
  `Papers.arxiv_2610_05712.binaryKLDiv_targetBinMass_le_discreteKLDiv`,
  `Papers.arxiv_2610_05712.continuousOn_binaryKLDiv_Icc`,
  `Papers.arxiv_2610_05712.strictMonoOn_binaryKLDiv_Icc`,
  `Papers.arxiv_2610_05712.klOptimalTargetMass`,
  `Papers.arxiv_2610_05712.cappedKlOptimalTargetMass`,
  `Papers.arxiv_2610_05712.targetBinMass_le_klOptimalTargetMass_of_discreteKLDiv_le`,
  `Papers.arxiv_2610_05712.expectedSimpleMarkCost_twoScalarTilt_klOptimalTargetMass_le`.
- `Papers.arxiv_2610_05712.symbolLogLikelihood`,
  `Papers.arxiv_2610_05712.codewordLogLikelihoodScore`,
  `Papers.arxiv_2610_05712.exp_codewordLogLikelihoodScore`,
  `Papers.arxiv_2610_05712.exp_codewordLogLikelihoodScore_eq_pi`,
  `Papers.arxiv_2610_05712.codewordLogLikelihoodScore_le_iff`,
  `Papers.arxiv_2610_05712.mlMessageScore`,
  `Papers.arxiv_2610_05712.IsMLDecodedMessage`,
  `Papers.arxiv_2610_05712.mlDecoder`,
  `Papers.arxiv_2610_05712.isMLDecodedMessage_mlDecoder`,
  `Papers.arxiv_2610_05712.prod_likelihood_le_mlDecoder`.

## Source correspondence

- `sections/theory.tex` (Section 3.1, Footnote 1, Figure `\label{fig:diagram}`, lines 1–124).
- `sections/appendix_theory.tex` (Appendix B, Algorithm `\label{alg:pk-tv-encoder}`,
  Algorithm `\label{alg:pk-tv-decoder}`, lines 1–96).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_05712

/-! ### 1. Message Encoding and Keyed Modular Target Vertex -/

section EncodingAndTargetVertex

/-- Linear block codeword $C = m G \in (\mathbb{Z}/q\mathbb{Z})^n$ encoding a length-$k$ message
vector $m$ with a $k \times n$ generator matrix $G$ over $\mathbb{Z}/q\mathbb{Z}$
(`sections/theory.tex`, line 16; Algorithm `\label{alg:pk-tv-encoder}`, line 22). -/
def linearCodeword {k n q : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod q))
    (m : Fin k → ZMod q) : Fin n → ZMod q :=
  Matrix.vecMul m G

/-- Definitional unfolding of `linearCodeword`. -/
theorem linearCodeword_def {k n q : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod q))
    (m : Fin k → ZMod q) :
    linearCodeword G m = Matrix.vecMul m G := by rfl

/-- Coordinate evaluation of `linearCodeword G m` at time index $t \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
theorem linearCodeword_apply {k n q : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod q))
    (m : Fin k → ZMod q) (t : Fin n) :
    linearCodeword G m t = ∑ i : Fin k, m i * G i t := by
  rfl

/-- Target simplex vertex $Z_t = (C_t + V_t) \bmod q$ formed by combining the codeword symbol
$c \in \mathbb{Z}/q\mathbb{Z}$ with the shared key symbol $v \in \mathbb{Z}/q\mathbb{Z}$. -/
def simpleMarkTargetVertex {q : ℕ} (c v : ZMod q) : ZMod q :=
  c + v

/-- Definitional unfolding of `simpleMarkTargetVertex`. -/
theorem simpleMarkTargetVertex_def {q : ℕ} (c v : ZMod q) :
    simpleMarkTargetVertex c v = c + v := by rfl

/-- Evaluating `simpleMarkTargetVertex c` at `z - c` recovers `z`. -/
@[simp, grind =]
theorem simpleMarkTargetVertex_sub_cancel {q : ℕ} (c z : ZMod q) :
    simpleMarkTargetVertex c (z - c) = z := by
  rw [simpleMarkTargetVertex_def, add_sub_cancel]

/-- For any fixed code symbol $c \in \mathbb{Z}/q\mathbb{Z}$, the target-vertex map
$v \mapsto (c + v) \bmod q$ is injective. -/
theorem injective_simpleMarkTargetVertex {q : ℕ} (c : ZMod q) :
    Function.Injective (simpleMarkTargetVertex c) := by
  intro v₁ v₂ h
  rw [simpleMarkTargetVertex_def, simpleMarkTargetVertex_def] at h
  exact add_left_cancel h

/-- For any fixed code symbol $c \in \mathbb{Z}/q\mathbb{Z}$, the target-vertex map
$v \mapsto (c + v) \bmod q$ is surjective. -/
theorem surjective_simpleMarkTargetVertex {q : ℕ} (c : ZMod q) :
    Function.Surjective (simpleMarkTargetVertex c) :=
  fun z ↦ ⟨z - c, simpleMarkTargetVertex_sub_cancel c z⟩

/-- For any fixed code symbol $c \in \mathbb{Z}/q\mathbb{Z}$, the target-vertex map
$v \mapsto (c + v) \bmod q$ is a bijection on $\mathbb{Z}/q\mathbb{Z}$. -/
theorem bijective_simpleMarkTargetVertex {q : ℕ} (c : ZMod q) :
    Function.Bijective (simpleMarkTargetVertex c) :=
  ⟨injective_simpleMarkTargetVertex c, surjective_simpleMarkTargetVertex c⟩

/-- When the shared key $V_t$ is uniform on $\mathbb{Z}/q\mathbb{Z}$, the target vertex
$Z_t = (c + V_t) \bmod q$ is also uniform on $\mathbb{Z}/q\mathbb{Z}$ for every code symbol $c$. -/
@[simp, grind =]
theorem map_simpleMarkTargetVertex_uniformFintype {q : ℕ} [NeZero q] (c : ZMod q) :
    (PMF.uniformFintype (ZMod q)).map (simpleMarkTargetVertex c) =
      PMF.uniformFintype (ZMod q) := by
  ext z
  rw [PMF.map_apply, tsum_eq_single (z - c)]
  · simp [simpleMarkTargetVertex_def]
  · intro v hv
    have hne : z ≠ simpleMarkTargetVertex c v := by
      rw [simpleMarkTargetVertex_def]
      intro h
      exact hv (eq_sub_of_add_eq' h.symm)
    simp [hne]

end EncodingAndTargetVertex

/-! ### 2. Indicator Embedding Cost, Target-Bin Mass, and Two-Scalar Tilt -/

section TiltConstruction

variable {X Z : Type*}

/-- Indicator vertex-mismatch embedding cost $d(x) = \mathbf{1}[\sigma(x) \ne z]$ for token
coloring $\sigma : X \to Z$ and target vertex $z \in Z$ (`sections/theory.tex`, line 31). -/
def simpleMarkCost [DecidableEq Z] (σ : X → Z) (z : Z) (x : X) : ℝ :=
  if σ x ≠ z then 1 else 0

/-- Definitional unfolding of `simpleMarkCost`. -/
theorem simpleMarkCost_def [DecidableEq Z] (σ : X → Z) (z : Z) (x : X) :
    simpleMarkCost σ z x = if σ x ≠ z then 1 else 0 := by rfl

/-- On the target fiber $\sigma(x) = z$, the embedding cost vanishes. -/
@[simp, grind =]
theorem simpleMarkCost_of_eq [DecidableEq Z] {σ : X → Z} {z : Z} {x : X} (h : σ x = z) :
    simpleMarkCost σ z x = 0 := by
  simp [simpleMarkCost_def, h]

/-- Outside the target fiber ($\sigma(x) \ne z$), the embedding cost equals $1$. -/
@[simp, grind =]
theorem simpleMarkCost_of_ne [DecidableEq Z] {σ : X → Z} {z : Z} {x : X} (h : σ x ≠ z) :
    simpleMarkCost σ z x = 1 := by
  simp [simpleMarkCost_def, h]

/-- The indicator embedding cost is always nonnegative. -/
theorem simpleMarkCost_nonneg [DecidableEq Z] (σ : X → Z) (z : Z) (x : X) :
    0 ≤ simpleMarkCost σ z x := by
  rw [simpleMarkCost_def]
  split_ifs <;> norm_num

/-- The indicator embedding cost never exceeds $1$. -/
theorem simpleMarkCost_le_one [DecidableEq Z] (σ : X → Z) (z : Z) (x : X) :
    simpleMarkCost σ z x ≤ 1 := by
  rw [simpleMarkCost_def]
  split_ifs <;> norm_num

/-- Total probability mass $B = \sum_{x : \sigma(x) = z} P(x)$ placed by $P : \mathrm{PMF}\,X$ on
the target vertex $z \in Z$ under coloring $\sigma : X \to Z$ (`sections/theory.tex`, line 51). -/
def targetBinMass [Fintype X] [DecidableEq Z] (σ : X → Z) (z : Z) (P : PMF X) : ℝ :=
  ∑ x with σ x = z, (P x).toReal

/-- Definitional unfolding of `targetBinMass`. -/
theorem targetBinMass_def [Fintype X] [DecidableEq Z] (σ : X → Z) (z : Z) (P : PMF X) :
    targetBinMass σ z P = ∑ x with σ x = z, (P x).toReal := by rfl

/-- In the one-token-per-vertex simplex bijection regime $\sigma : X \simeq Z$ (Figure 1(b)),
the target-bin probability mass at target vertex $z$ is the probability of
the unique target token $x^\star = \sigma^{-1}(z)$. -/
theorem targetBinMass_equiv [Fintype X] [DecidableEq Z] (σ : X ≃ Z) (z : Z) (P : PMF X) :
    targetBinMass σ z P = (P (σ.symm z)).toReal := by
  rw [targetBinMass_def, Finset.sum_filter, Finset.sum_eq_single (σ.symm z)]
  · simp
  · intro x _ hx
    have hne : σ x ≠ z := fun h ↦ hx (σ.injective (h.trans (σ.apply_symm_apply z).symm))
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Target-bin probability mass is nonnegative. -/
theorem targetBinMass_nonneg [Fintype X] [DecidableEq Z] (σ : X → Z) (z : Z) (P : PMF X) :
    0 ≤ targetBinMass σ z P := by
  rw [targetBinMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Complementary non-target bin probability mass identity:
$\sum_{x : \sigma(x) \ne z} P(x) = 1 - \mathrm{targetBinMass}\,\sigma\,z\,P$. -/
theorem sum_toReal_filter_ne_eq_one_sub_targetBinMass [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (P : PMF X) :
    (∑ x with σ x ≠ z, (P x).toReal) = 1 - targetBinMass σ z P := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ σ x = z)
    (fun x : X ↦ (P x).toReal)
  rw [P.sum_toReal_eq_one, ← targetBinMass_def] at hsplit
  linarith

/-- Target-bin probability mass never exceeds $1$. -/
theorem targetBinMass_le_one [Fintype X] [DecidableEq Z] (σ : X → Z) (z : Z) (P : PMF X) :
    targetBinMass σ z P ≤ 1 := by
  have hne : 0 ≤ ∑ x with σ x ≠ z, (P x).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  linarith [sum_toReal_filter_ne_eq_one_sub_targetBinMass σ z P]

/-- Expected indicator embedding cost $\sum_{x \in X} P(x) d(x)$ of a distribution
$P : \mathrm{PMF}\,X$. -/
def expectedSimpleMarkCost [Fintype X] [DecidableEq Z] (σ : X → Z) (z : Z) (P : PMF X) : ℝ :=
  ∑ x : X, (P x).toReal * simpleMarkCost σ z x

/-- Definitional unfolding of `expectedSimpleMarkCost`. -/
theorem expectedSimpleMarkCost_def [Fintype X] [DecidableEq Z] (σ : X → Z) (z : Z) (P : PMF X) :
    expectedSimpleMarkCost σ z P = ∑ x : X, (P x).toReal * simpleMarkCost σ z x := by rfl

/-- The expected indicator embedding cost equals $1 - \mathrm{targetBinMass}\,\sigma\,z\,P$
(`sections/theory.tex`, line 51). -/
theorem expectedSimpleMarkCost_eq_one_sub_targetBinMass [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (P : PMF X) :
    expectedSimpleMarkCost σ z P = 1 - targetBinMass σ z P := by
  rw [expectedSimpleMarkCost_def, ← sum_toReal_filter_ne_eq_one_sub_targetBinMass,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [simpleMarkCost_def]
  split_ifs <;> ring

/-- Target-bin tilt multiplier $\alpha = s / B$. -/
def tiltAlpha (B s : ℝ) : ℝ :=
  s / B

/-- Definitional unfolding of `tiltAlpha`. -/
theorem tiltAlpha_def (B s : ℝ) : tiltAlpha B s = s / B := by rfl

/-- Non-target-bin tilt multiplier $\beta = (1 - s) / (1 - B)$. -/
def tiltBeta (B s : ℝ) : ℝ :=
  (1 - s) / (1 - B)

/-- Definitional unfolding of `tiltBeta`. -/
theorem tiltBeta_def (B s : ℝ) : tiltBeta B s = (1 - s) / (1 - B) := by rfl

/-- At $s = B \ne 0$, the target-bin multiplier $\alpha(B, B)$ equals $1$. -/
@[simp, grind =]
theorem tiltAlpha_self {B : ℝ} (hB : B ≠ 0) : tiltAlpha B B = 1 := by
  rw [tiltAlpha_def, div_self hB]

/-- At $s = B < 1$, the non-target-bin multiplier $\beta(B, B)$ equals $1$. -/
@[simp, grind =]
theorem tiltBeta_self {B : ℝ} (hB : B < 1) : tiltBeta B B = 1 := by
  rw [tiltBeta_def, div_self (sub_ne_zero.mpr hB.ne')]

/-- For $B > 0$ and $s \ge 0$, the target-bin tilt multiplier $\alpha(B, s)$ is nonnegative. -/
theorem tiltAlpha_nonneg {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) : 0 ≤ tiltAlpha B s := by
  rw [tiltAlpha_def]
  exact div_nonneg hs hB.le

/-- For $B < 1$ and $s \le 1$, the non-target-bin tilt multiplier $\beta(B, s)$ is nonnegative. -/
theorem tiltBeta_nonneg {B s : ℝ} (hB : B < 1) (hs : s ≤ 1) : 0 ≤ tiltBeta B s := by
  rw [tiltBeta_def]
  exact div_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr hB).le

private lemma twoScalarTilt_weight_nonneg [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) {s : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : X) :
    0 ≤ (if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
      else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal) := by
  split_ifs
  · exact mul_nonneg (tiltAlpha_nonneg hB0 hs0) ENNReal.toReal_nonneg
  · exact mul_nonneg (tiltBeta_nonneg hB1 hs1) ENNReal.toReal_nonneg

private lemma sum_twoScalarTilt_weights [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) {s : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) :
    (∑ x : X, if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
      else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal) = 1 := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ σ x = z)
    (fun x : X ↦ if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
      else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal)).symm
  have h1 : (∑ x with σ x = z,
      (if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
        else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal)) =
      tiltAlpha (targetBinMass σ z Q) s * targetBinMass σ z Q := by
    rw [targetBinMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ite_eq_left (Finset.mem_filter.mp hx).2]
  have h2 : (∑ x with σ x ≠ z,
      (if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
        else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal)) =
      tiltBeta (targetBinMass σ z Q) s * (1 - targetBinMass σ z Q) := by
    rw [← sum_toReal_filter_ne_eq_one_sub_targetBinMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ite_eq_right (Finset.mem_filter.mp hx).2]
  rw [hsplit, h1, h2, tiltAlpha_def, tiltBeta_def, div_mul_cancel₀ _ hB0.ne',
    div_mul_cancel₀ _ (sub_pos.mpr hB1).ne', add_sub_cancel]

/-- Closed-form two-scalar tilt distribution $Q^\star$ assigning
probability mass $(s / B) Q(x)$ on the target fiber $\sigma(x) = z$ and
$((1 - s) / (1 - B)) Q(x)$ on the complement $\sigma(x) \ne z$, where
$B = \mathrm{targetBinMass}\,\sigma\,z\,Q \in (0, 1)$ and $s \in [0, 1]$. -/
def twoScalarTilt [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : PMF X :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal
      (if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
        else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
        twoScalarTilt_weight_nonneg σ z Q hB0 hB1 hs0 hs1 x,
        sum_twoScalarTilt_weights σ z Q hB0 hB1, ENNReal.ofReal_one])

/-- Pointwise `ℝ≥0∞` evaluation of `twoScalarTilt`. -/
theorem twoScalarTilt_apply [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : X) :
    twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x =
      ENNReal.ofReal
        (if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
          else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal) := by
  rfl

/-- Pointwise real probability evaluation of `twoScalarTilt`. -/
theorem toReal_twoScalarTilt_apply [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : X) :
    (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal =
      if σ x = z then tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal
        else tiltBeta (targetBinMass σ z Q) s * (Q x).toReal := by
  rw [twoScalarTilt_apply,
    ENNReal.toReal_ofReal (twoScalarTilt_weight_nonneg σ z Q hB0 hB1 hs0 hs1 x)]

/-- On the target fiber $\sigma(x) = z$, `twoScalarTilt` scales $Q(x)$ by
$\alpha(B, s) = s / B$. -/
@[simp, grind =]
theorem toReal_twoScalarTilt_of_eq [Fintype X] [DecidableEq Z]
    {σ : X → Z} {z : Z} (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x : X} (hx : σ x = z) :
    (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal =
      tiltAlpha (targetBinMass σ z Q) s * (Q x).toReal := by
  rw [toReal_twoScalarTilt_apply, ite_eq_left hx]

/-- Outside the target fiber ($\sigma(x) \ne z$), `twoScalarTilt` scales $Q(x)$ by
$\beta(B, s) = (1 - s) / (1 - B)$. -/
@[simp, grind =]
theorem toReal_twoScalarTilt_of_ne [Fintype X] [DecidableEq Z]
    {σ : X → Z} {z : Z} (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x : X} (hx : σ x ≠ z) :
    (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal =
      tiltBeta (targetBinMass σ z Q) s * (Q x).toReal := by
  rw [toReal_twoScalarTilt_apply, ite_eq_right hx]

/-- The target-bin mass of `twoScalarTilt σ z Q s` equals $s$. -/
@[simp, grind =]
theorem targetBinMass_twoScalarTilt [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    targetBinMass σ z (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1) = s := by
  rw [targetBinMass_def]
  have hsum : (∑ x with σ x = z, (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal) =
      tiltAlpha (targetBinMass σ z Q) s * targetBinMass σ z Q := by
    rw [targetBinMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact toReal_twoScalarTilt_of_eq Q s hB0 hB1 hs0 hs1 (Finset.mem_filter.mp hx).2
  rw [hsum, tiltAlpha_def, div_mul_cancel₀ _ hB0.ne']

/-- The expected indicator embedding cost of `twoScalarTilt σ z Q s` equals $1 - s$. -/
@[simp, grind =]
theorem expectedSimpleMarkCost_twoScalarTilt [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    expectedSimpleMarkCost σ z (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1) = 1 - s := by
  rw [expectedSimpleMarkCost_eq_one_sub_targetBinMass, targetBinMass_twoScalarTilt]

/-- Tilting $Q$ to its own target-bin mass $s = \mathrm{targetBinMass}\,\sigma\,z\,Q$ recovers
$Q$. -/
@[simp, grind =]
theorem twoScalarTilt_self [Fintype X] [DecidableEq Z]
    (σ : X → Z) (z : Z) (Q : PMF X)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) :
    twoScalarTilt σ z Q (targetBinMass σ z Q) hB0 hB1 hB0.le hB1.le = Q := by
  ext x
  rw [twoScalarTilt_apply, tiltAlpha_self hB0.ne', tiltBeta_self hB1, one_mul, ite_self,
    ENNReal.ofReal_toReal (Q.apply_ne_top x)]

end TiltConstruction

/-! ### 3. Bernoulli Data-Processing Reduction and Closed-Form TV Optimality -/

section TVOptimality

variable {X Z : Type*} [Fintype X] [DecidableEq Z]

/-- **TV Bernoulli data-processing contraction**: the difference in target-bin probability mass
between any $P, Q : \mathrm{PMF}\,X$ is bounded above by the total-variation distance
$d_{\mathrm{TV}}(P, Q)$ (`sections/theory.tex`, lines 51–52). -/
theorem abs_targetBinMass_sub_le_pmfTVDist
    (σ : X → Z) (z : Z) (P Q : PMF X) :
    |targetBinMass σ z P - targetBinMass σ z Q| ≤ pmfTVDist P Q := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ σ x = z)
    (fun x : X ↦ |(P x).toReal - (Q x).toReal|)).symm
  have h1 : |targetBinMass σ z P - targetBinMass σ z Q| ≤
      ∑ x with σ x = z, |(P x).toReal - (Q x).toReal| := by
    rw [targetBinMass_def, targetBinMass_def, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |targetBinMass σ z P - targetBinMass σ z Q| ≤
      ∑ x with σ x ≠ z, |(P x).toReal - (Q x).toReal| := by
    have hsub : targetBinMass σ z P - targetBinMass σ z Q =
        -((∑ x with σ x ≠ z, (P x).toReal) - ∑ x with σ x ≠ z, (Q x).toReal) := by
      rw [sum_toReal_filter_ne_eq_one_sub_targetBinMass,
        sum_toReal_filter_ne_eq_one_sub_targetBinMass]
      ring
    rw [hsub, abs_neg, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [pmfTVDist_def, hsplit]
  linarith

/-- The $\ell_1$ distance between `twoScalarTilt σ z Q s` and $Q$ equals
$2 |s - \mathrm{targetBinMass}\,\sigma\,z\,Q|$. -/
@[simp, grind =]
theorem pmfL1Dist_twoScalarTilt
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pmfL1Dist (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1) Q =
      2 * |s - targetBinMass σ z Q| := by
  set B := targetBinMass σ z Q
  have hB_ne : B ≠ 0 := hB0.ne'
  have h1B_pos : 0 < 1 - B := sub_pos.mpr hB1
  have h1B_ne : 1 - B ≠ 0 := h1B_pos.ne'
  rw [pmfL1Dist_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ σ x = z)]
  have h1 : (∑ x with σ x = z,
      |(twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal - (Q x).toReal|) = |s - B| := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : X ↦ σ x = z),
        |(twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal - (Q x).toReal| =
          (|s - B| / B) * (Q x).toReal := fun x hx ↦ by
      rw [toReal_twoScalarTilt_of_eq Q s hB0 hB1 hs0 hs1 (Finset.mem_filter.mp hx).2,
        tiltAlpha_def]
      have hfactor : s / B * (Q x).toReal - (Q x).toReal = ((s - B) / B) * (Q x).toReal := by
        field_simp [hB_ne]
      rw [hfactor, abs_mul, abs_div, abs_of_pos hB0, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← targetBinMass_def,
      div_mul_cancel₀ _ hB_ne]
  have h2 : (∑ x with σ x ≠ z,
      |(twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal - (Q x).toReal|) = |s - B| := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : X ↦ σ x ≠ z),
        |(twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal - (Q x).toReal| =
          (|s - B| / (1 - B)) * (Q x).toReal := fun x hx ↦ by
      rw [toReal_twoScalarTilt_of_ne Q s hB0 hB1 hs0 hs1 (Finset.mem_filter.mp hx).2,
        tiltBeta_def]
      have hfactor :
          (1 - s) / (1 - B) * (Q x).toReal - (Q x).toReal =
            (-(s - B) / (1 - B)) * (Q x).toReal := by
        field_simp [h1B_ne]; ring
      rw [hfactor, abs_mul, abs_div, abs_neg, abs_of_pos h1B_pos,
        abs_of_nonneg ENNReal.toReal_nonneg]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_toReal_filter_ne_eq_one_sub_targetBinMass, div_mul_cancel₀ _ h1B_ne]
  rw [h1, h2, two_mul]

/-- **TV Bernoulli tilt attainment**: the total-variation distance
$d_{\mathrm{TV}}(Q^\star, Q)$ of `twoScalarTilt` from $Q$ attains the Bernoulli lower bound
$|s - \mathrm{targetBinMass}\,\sigma\,z\,Q|$ with equality (`sections/theory.tex`, line 52). -/
@[simp, grind =]
theorem pmfTVDist_twoScalarTilt
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pmfTVDist (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1) Q =
      |s - targetBinMass σ z Q| := by
  rw [pmfTVDist_eq_half_pmfL1Dist, pmfL1Dist_twoScalarTilt]
  ring

/-- Closed-form TV-optimal target probability mass
$s^\star_{\mathrm{TV}} = B + \min(\varepsilon, 1 - B)$
(`sections/theory.tex`, line 66; Algorithm `\label{alg:pk-tv-encoder}`, line 37). -/
def tvOptimalTargetMass (B ε : ℝ) : ℝ :=
  B + min ε (1 - B)

/-- Definitional unfolding of `tvOptimalTargetMass`. -/
theorem tvOptimalTargetMass_def (B ε : ℝ) :
    tvOptimalTargetMass B ε = B + min ε (1 - B) := by rfl

/-- Increment identity `tvOptimalTargetMass B ε - B = min ε (1 - B)`. -/
@[simp, grind =]
theorem tvOptimalTargetMass_sub_self (B ε : ℝ) :
    tvOptimalTargetMass B ε - B = min ε (1 - B) := by
  rw [tvOptimalTargetMass_def, add_sub_cancel_left]

/-- When $B \le 1$ and $\varepsilon \ge 0$, `B ≤ tvOptimalTargetMass B ε`. -/
theorem le_tvOptimalTargetMass {B ε : ℝ} (hB1 : B ≤ 1) (hε : 0 ≤ ε) :
    B ≤ tvOptimalTargetMass B ε := by
  rw [tvOptimalTargetMass_def]
  exact le_add_of_nonneg_right (le_min hε (sub_nonneg.mpr hB1))

/-- For all $B, \varepsilon \in \mathbb{R}$, `tvOptimalTargetMass B ε ≤ 1`. -/
theorem tvOptimalTargetMass_le_one (B ε : ℝ) :
    tvOptimalTargetMass B ε ≤ 1 := by
  rw [tvOptimalTargetMass_def]
  linarith [min_le_right ε (1 - B)]

/-- When $0 \le B \le 1$ and $\varepsilon \ge 0$, `0 ≤ tvOptimalTargetMass B ε`. -/
theorem tvOptimalTargetMass_nonneg {B ε : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hε : 0 ≤ ε) :
    0 ≤ tvOptimalTargetMass B ε :=
  hB0.trans (le_tvOptimalTargetMass hB1 hε)

/-- The TV distance of the TV-optimal two-scalar tilt from $Q$ equals
$\min(\varepsilon, 1 - B)$. -/
theorem pmfTVDist_twoScalarTilt_tvOptimalTargetMass
    (σ : X → Z) (z : Z) (Q : PMF X) {ε : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) (hε : 0 ≤ ε) :
    pmfTVDist
        (twoScalarTilt σ z Q (tvOptimalTargetMass (targetBinMass σ z Q) ε) hB0 hB1
          (tvOptimalTargetMass_nonneg hB0.le hB1.le hε)
          (tvOptimalTargetMass_le_one (targetBinMass σ z Q) ε))
        Q =
      min ε (1 - targetBinMass σ z Q) := by
  rw [pmfTVDist_twoScalarTilt, tvOptimalTargetMass_sub_self,
    abs_of_nonneg (le_min hε (sub_pos.mpr hB1).le)]

/-- **TV feasibility of the closed-form two-scalar tilt**: the TV-optimal tilt satisfies the
divergence budget $d_{\mathrm{TV}}(Q^\star, Q) \le \varepsilon$. -/
theorem pmfTVDist_twoScalarTilt_tvOptimalTargetMass_le
    (σ : X → Z) (z : Z) (Q : PMF X) {ε : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) (hε : 0 ≤ ε) :
    pmfTVDist
        (twoScalarTilt σ z Q (tvOptimalTargetMass (targetBinMass σ z Q) ε) hB0 hB1
          (tvOptimalTargetMass_nonneg hB0.le hB1.le hε)
          (tvOptimalTargetMass_le_one (targetBinMass σ z Q) ε))
        Q ≤ ε := by
  rw [pmfTVDist_twoScalarTilt_tvOptimalTargetMass σ z Q hB0 hB1 hε]
  exact min_le_left ε (1 - targetBinMass σ z Q)

/-- **Global TV-constrained maximization of target-bin mass**: every distribution
$P : \mathrm{PMF}\,X$ within TV distance $\varepsilon$ of $Q$ assigns target-bin mass at most
`tvOptimalTargetMass (targetBinMass σ z Q) ε`. -/
theorem targetBinMass_le_tvOptimalTargetMass_of_pmfTVDist_le
    (σ : X → Z) (z : Z) {P Q : PMF X} {ε : ℝ}
    (hTV : pmfTVDist P Q ≤ ε) :
    targetBinMass σ z P ≤ tvOptimalTargetMass (targetBinMass σ z Q) ε := by
  have habs := (abs_targetBinMass_sub_le_pmfTVDist σ z P Q).trans hTV
  have hdiff_ε : targetBinMass σ z P - targetBinMass σ z Q ≤ ε :=
    (le_abs_self _).trans habs
  have hdiff_one : targetBinMass σ z P - targetBinMass σ z Q ≤ 1 - targetBinMass σ z Q :=
    sub_le_sub_right (targetBinMass_le_one σ z P) _
  rw [tvOptimalTargetMass_def]
  linarith [le_min hdiff_ε hdiff_one]

/-- **Global TV-constrained optimality of `twoScalarTilt` for problem
\eqref{eq:simplemark_embedding}**: among all $P : \mathrm{PMF}\,X$ satisfying
$d_{\mathrm{TV}}(P, Q) \le \varepsilon$, the closed-form two-scalar tilt with target mass
`tvOptimalTargetMass (targetBinMass σ z Q) ε` achieves the minimum expected embedding cost. -/
theorem expectedSimpleMarkCost_twoScalarTilt_tvOptimalTargetMass_le
    (σ : X → Z) (z : Z) {P Q : PMF X} {ε : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) (hε : 0 ≤ ε)
    (hTV : pmfTVDist P Q ≤ ε) :
    expectedSimpleMarkCost σ z
        (twoScalarTilt σ z Q (tvOptimalTargetMass (targetBinMass σ z Q) ε) hB0 hB1
          (tvOptimalTargetMass_nonneg hB0.le hB1.le hε)
          (tvOptimalTargetMass_le_one (targetBinMass σ z Q) ε)) ≤
      expectedSimpleMarkCost σ z P := by
  rw [expectedSimpleMarkCost_twoScalarTilt, expectedSimpleMarkCost_eq_one_sub_targetBinMass]
  exact sub_le_sub_left (targetBinMass_le_tvOptimalTargetMass_of_pmfTVDist_le σ z hTV) 1

/-- Multiplier-capped TV-optimal target mass
$s^\star_{\mathrm{cap}} = \min(B + \min(\varepsilon, 1 - B),\, \alpha_{\max} B)$
(`sections/theory.tex`, line 67; Algorithm `\label{alg:pk-tv-encoder}`, line 37). -/
def cappedTvOptimalTargetMass (B ε α_max : ℝ) : ℝ :=
  min (tvOptimalTargetMass B ε) (α_max * B)

/-- Definitional unfolding of `cappedTvOptimalTargetMass`. -/
theorem cappedTvOptimalTargetMass_def (B ε α_max : ℝ) :
    cappedTvOptimalTargetMass B ε α_max = min (tvOptimalTargetMass B ε) (α_max * B) := by rfl

/-- When $0 \le B \le 1$, $\varepsilon \ge 0$, and $\alpha_{\max} \ge 1$, the capped target mass
satisfies $B \le \mathrm{cappedTvOptimalTargetMass}\,B\,\varepsilon\,\alpha_{\max}$. -/
theorem le_cappedTvOptimalTargetMass {B ε α_max : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    B ≤ cappedTvOptimalTargetMass B ε α_max := by
  rw [cappedTvOptimalTargetMass_def]
  exact le_min (le_tvOptimalTargetMass hB1 hε) (by nlinarith)

/-- The capped TV target mass never exceeds `tvOptimalTargetMass B ε`. -/
theorem cappedTvOptimalTargetMass_le_tvOptimalTargetMass (B ε α_max : ℝ) :
    cappedTvOptimalTargetMass B ε α_max ≤ tvOptimalTargetMass B ε := by
  rw [cappedTvOptimalTargetMass_def]
  exact min_le_left _ _

/-- The capped TV target mass never exceeds $1$. -/
theorem cappedTvOptimalTargetMass_le_one (B ε α_max : ℝ) :
    cappedTvOptimalTargetMass B ε α_max ≤ 1 :=
  (cappedTvOptimalTargetMass_le_tvOptimalTargetMass B ε α_max).trans
    (tvOptimalTargetMass_le_one B ε)

/-- When $0 \le B \le 1$, $\varepsilon \ge 0$, and $\alpha_{\max} \ge 1$, the capped TV target
mass is nonnegative. -/
theorem cappedTvOptimalTargetMass_nonneg {B ε α_max : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    0 ≤ cappedTvOptimalTargetMass B ε α_max :=
  hB0.trans (le_cappedTvOptimalTargetMass hB0 hB1 hε hα)

/-- The target-bin tilt multiplier $\alpha(B, s^\star_{\mathrm{cap}})$ is bounded above by
$\alpha_{\max}$ whenever $B > 0$. -/
theorem tiltAlpha_cappedTvOptimalTargetMass_le {B ε α_max : ℝ} (hB0 : 0 < B) :
    tiltAlpha B (cappedTvOptimalTargetMass B ε α_max) ≤ α_max := by
  rw [tiltAlpha_def, cappedTvOptimalTargetMass_def, div_le_iff₀ hB0]
  exact min_le_right _ _

/-- The $\alpha$-capped two-scalar tilt satisfies the TV budget
$d_{\mathrm{TV}}(Q^\star_{\mathrm{cap}}, Q) \le \varepsilon$. -/
theorem pmfTVDist_twoScalarTilt_cappedTvOptimalTargetMass_le
    (σ : X → Z) (z : Z) (Q : PMF X) {ε α_max : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    pmfTVDist
        (twoScalarTilt σ z Q
          (cappedTvOptimalTargetMass (targetBinMass σ z Q) ε α_max) hB0 hB1
          (cappedTvOptimalTargetMass_nonneg hB0.le hB1.le hε hα)
          (cappedTvOptimalTargetMass_le_one (targetBinMass σ z Q) ε α_max))
        Q ≤ ε := by
  rw [pmfTVDist_twoScalarTilt,
    abs_of_nonneg (sub_nonneg.mpr (le_cappedTvOptimalTargetMass hB0.le hB1.le hε hα))]
  have hle := sub_le_sub_right
    (cappedTvOptimalTargetMass_le_tvOptimalTargetMass (targetBinMass σ z Q) ε α_max)
    (targetBinMass σ z Q)
  rw [tvOptimalTargetMass_sub_self] at hle
  exact hle.trans (min_le_left ε (1 - targetBinMass σ z Q))

end TVOptimality

/-! ### 4. Bernoulli Data-Processing Reduction and Closed-Form KL Optimality -/

section KLOptimality

variable {X Z : Type*} [Fintype X] [DecidableEq Z]

private lemma kl_summand_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ u * Real.log (u / v) - (u - v) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [hv.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

/-- **KL Bernoulli tilt attainment**: the discrete KL divergence of `twoScalarTilt σ z Q s` from $Q$
equals the canonical binary KL divergence `binaryKLDiv s (targetBinMass σ z Q)`
(`sections/theory.tex`, line 52). -/
theorem discreteKLDiv_twoScalarTilt
    (σ : X → Z) (z : Z) (Q : PMF X) (s : ℝ)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    discreteKLDiv (fun x ↦ (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal)
        (fun x ↦ (Q x).toReal) =
      binaryKLDiv s (targetBinMass σ z Q) := by
  set B := targetBinMass σ z Q
  rw [discreteKLDiv_eq_sum, binaryKLDiv_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ σ x = z)]
  have h1 : (∑ x with σ x = z,
      (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal *
        Real.log ((twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal / (Q x).toReal)) =
      s * Real.log (s / B) := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : X ↦ σ x = z),
        (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal *
          Real.log ((twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal / (Q x).toReal) =
        (s / B * Real.log (s / B)) * (Q x).toReal := fun x hx ↦ by
      rw [toReal_twoScalarTilt_of_eq Q s hB0 hB1 hs0 hs1 (Finset.mem_filter.mp hx).2,
        tiltAlpha_def]
      by_cases hQx : (Q x).toReal = 0
      · simp [hQx]
      · rw [mul_div_cancel_right₀ _ hQx]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← targetBinMass_def]
    have hB_ne : B ≠ 0 := hB0.ne'
    change s / B * Real.log (s / B) * B = s * Real.log (s / B)
    field_simp [hB_ne]
  have h2 : (∑ x with σ x ≠ z,
      (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal *
        Real.log ((twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal / (Q x).toReal)) =
      (1 - s) * Real.log ((1 - s) / (1 - B)) := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : X ↦ σ x ≠ z),
        (twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal *
          Real.log ((twoScalarTilt σ z Q s hB0 hB1 hs0 hs1 x).toReal / (Q x).toReal) =
        ((1 - s) / (1 - B) * Real.log ((1 - s) / (1 - B))) * (Q x).toReal := fun x hx ↦ by
      rw [toReal_twoScalarTilt_of_ne Q s hB0 hB1 hs0 hs1 (Finset.mem_filter.mp hx).2,
        tiltBeta_def]
      by_cases hQx : (Q x).toReal = 0
      · simp [hQx]
      · rw [mul_div_cancel_right₀ _ hQx]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_toReal_filter_ne_eq_one_sub_targetBinMass]
    have h1B_ne : 1 - B ≠ 0 := (sub_pos.mpr hB1).ne'
    change (1 - s) / (1 - B) * Real.log ((1 - s) / (1 - B)) * (1 - B) =
      (1 - s) * Real.log ((1 - s) / (1 - B))
    field_simp [h1B_ne]
  rw [h1, h2]

omit [Fintype X] in
private lemma fiber_sum_mul_log_div_le
    (T : Finset X) {p q : X → ℝ}
    (hp : ∀ x ∈ T, 0 ≤ p x) (hq : ∀ x ∈ T, 0 ≤ q x)
    (hsupp : ∀ x ∈ T, q x = 0 → p x = 0) (hSq : 0 < ∑ x ∈ T, q x) :
    (∑ x ∈ T, p x) * Real.log ((∑ x ∈ T, p x) / (∑ x ∈ T, q x)) ≤
      ∑ x ∈ T, p x * Real.log (p x / q x) := by
  set Sp := ∑ x ∈ T, p x
  set Sq := ∑ x ∈ T, q x
  have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg hp
  rcases eq_or_lt_of_le hSp_nn with hSp0 | hSp_pos
  · rw [← hSp0, zero_mul]
    have hp0 : ∀ x ∈ T, p x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hp).mp hSp0.symm
    exact le_of_eq (Finset.sum_eq_zero fun x hx ↦ by simp [hp0 x hx]).symm
  · have hratio_pos : 0 < Sp / Sq := div_pos hSp_pos hSq
    have hterm : ∀ x ∈ T,
        p x * Real.log (Sp / Sq) + (p x - (Sp / Sq) * q x) ≤
          p x * Real.log (p x / q x) := fun x hx ↦ by
      rcases eq_or_lt_of_le (hp x hx) with hpx0 | hpx_pos
      · have hqx_nn := hq x hx
        rw [← hpx0]
        linarith [mul_nonneg hratio_pos.le hqx_nn]
      · have hqx_ne : q x ≠ 0 := fun hq0 ↦ hpx_pos.ne' (hsupp x hx hq0)
        have hqx_pos : 0 < q x := lt_of_le_of_ne (hq x hx) (Ne.symm hqx_ne)
        have hv_pos : 0 < (Sp / Sq) * q x := mul_pos hratio_pos hqx_pos
        have hkl := kl_summand_nonneg hpx_pos.le hv_pos
        have hlog : Real.log (p x / ((Sp / Sq) * q x)) =
            Real.log (p x / q x) - Real.log (Sp / Sq) := by
          rw [div_mul_eq_div_div_swap, Real.log_div (div_ne_zero hpx_pos.ne' hqx_ne) hratio_pos.ne']
        rw [hlog, mul_sub] at hkl
        linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      div_mul_cancel₀ _ hSq.ne', sub_self, add_zero] at hsum_le
    exact hsum_le

/-- **KL Bernoulli data-processing inequality**: for every $P : \mathrm{PMF}\,X$ absolutely
continuous with respect to $Q$ (`∀ x, Q x = 0 → P x = 0`), the canonical binary KL divergence
between their target-bin masses is at most the full discrete KL divergence
$D_{\mathrm{KL}}(P \Vert Q)$ (`sections/theory.tex`, line 51). -/
theorem binaryKLDiv_targetBinMass_le_discreteKLDiv
    (σ : X → Z) (z : Z) (P Q : PMF X)
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hsupp : ∀ x, Q x = 0 → P x = 0) :
    binaryKLDiv (targetBinMass σ z P) (targetBinMass σ z Q) ≤
      discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) := by
  have hsupp_real : ∀ x : X, (Q x).toReal = 0 → (P x).toReal = 0 := fun x hQx ↦ by
    have hQ0 : Q x = 0 :=
      ((ENNReal.toReal_eq_zero_iff (Q x)).mp hQx).resolve_right (Q.apply_ne_top x)
    simp [hsupp x hQ0]
  have h1 := fiber_sum_mul_log_div_le
    (Finset.univ.filter fun x : X ↦ σ x = z)
    (p := fun x ↦ (P x).toReal) (q := fun x ↦ (Q x).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun x _ ↦ hsupp_real x) hB0
  have h2 := fiber_sum_mul_log_div_le
    (Finset.univ.filter fun x : X ↦ σ x ≠ z)
    (p := fun x ↦ (P x).toReal) (q := fun x ↦ (Q x).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun x _ ↦ hsupp_real x)
    (by rw [sum_toReal_filter_ne_eq_one_sub_targetBinMass]; exact sub_pos.mpr hB1)
  rw [← targetBinMass_def, ← targetBinMass_def] at h1
  rw [sum_toReal_filter_ne_eq_one_sub_targetBinMass,
    sum_toReal_filter_ne_eq_one_sub_targetBinMass] at h2
  rw [binaryKLDiv_def, discreteKLDiv_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ σ x = z)]
  linarith

/-- For any $B \in (0, 1)$, `s ↦ binaryKLDiv s B` is continuous on $[B, 1]$. -/
theorem continuousOn_binaryKLDiv_Icc {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) :
    ContinuousOn (fun s ↦ binaryKLDiv s B) (Set.Icc B 1) := by
  have hcomp : ContinuousOn (fun s : ℝ ↦ Function.uncurry binaryKLDiv (s, B)) (Set.Icc B 1) :=
    continuousOn_binaryKLDiv_prod.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s _ ↦ ⟨trivial, ⟨hB0, hB1⟩⟩
  exact hcomp

/-- **Bregman three-point identity for `binaryKLDiv`**: for $B, s_1 \in (0, 1)$ and
$s_2 \in (0, 1]$,
$D_{\mathrm{KL}}(s_2 \Vert B) - D_{\mathrm{KL}}(s_1 \Vert B) =
D_{\mathrm{KL}}(s_2 \Vert s_1) + (s_2 - s_1) (\log(s_1 / B) - \log((1 - s_1) / (1 - B)))$. -/
theorem binaryKLDiv_sub_binaryKLDiv {B s₁ s₂ : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1)
    (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ ≤ 1) :
    binaryKLDiv s₂ B - binaryKLDiv s₁ B =
      binaryKLDiv s₂ s₁ +
        (s₂ - s₁) * (Real.log (s₁ / B) - Real.log ((1 - s₁) / (1 - B))) := by
  rw [binaryKLDiv_def, binaryKLDiv_def, binaryKLDiv_def]
  have hlog₁ : Real.log (s₂ / B) = Real.log (s₂ / s₁) + Real.log (s₁ / B) := by
    rw [← Real.log_mul (div_ne_zero hs₂0.ne' hs₁0.ne') (div_ne_zero hs₁0.ne' hB0.ne'),
      div_mul_div_cancel₀ hs₁0.ne']
  have hterm₂ : (1 - s₂) * Real.log ((1 - s₂) / (1 - B)) -
      (1 - s₁) * Real.log ((1 - s₁) / (1 - B)) =
      (1 - s₂) * Real.log ((1 - s₂) / (1 - s₁)) -
        (s₂ - s₁) * Real.log ((1 - s₁) / (1 - B)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hs₂1) with h1s₂0 | h1s₂_pos
    · have hs₂_eq : s₂ = 1 := by linarith
      subst hs₂_eq; simp
    · have hlog₂ : Real.log ((1 - s₂) / (1 - B)) =
          Real.log ((1 - s₂) / (1 - s₁)) + Real.log ((1 - s₁) / (1 - B)) := by
        rw [← Real.log_mul (div_ne_zero h1s₂_pos.ne' (sub_pos.mpr hs₁1).ne')
          (div_ne_zero (sub_pos.mpr hs₁1).ne' (sub_pos.mpr hB1).ne'),
          div_mul_div_cancel₀ (sub_pos.mpr hs₁1).ne']
      rw [hlog₂]; ring
  calc
    s₂ * Real.log (s₂ / B) + (1 - s₂) * Real.log ((1 - s₂) / (1 - B)) -
        (s₁ * Real.log (s₁ / B) + (1 - s₁) * Real.log ((1 - s₁) / (1 - B)))
      = (s₂ * Real.log (s₂ / B) - s₁ * Real.log (s₁ / B)) +
          ((1 - s₂) * Real.log ((1 - s₂) / (1 - B)) -
            (1 - s₁) * Real.log ((1 - s₁) / (1 - B))) := by ring
    _ = s₂ * Real.log (s₂ / s₁) + (1 - s₂) * Real.log ((1 - s₂) / (1 - s₁)) +
          (s₂ - s₁) * (Real.log (s₁ / B) - Real.log ((1 - s₁) / (1 - B))) := by
        rw [hterm₂, hlog₁]; ring

/-- For any $B \in (0, 1)$, `s ↦ binaryKLDiv s B` is strictly increasing on $[B, 1]$. -/
theorem strictMonoOn_binaryKLDiv_Icc {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) :
    StrictMonoOn (fun s ↦ binaryKLDiv s B) (Set.Icc B 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  set m := (s₁ + s₂) / 2
  have hs₁_lt_m : s₁ < m := by dsimp [m]; linarith
  have hm_lt_s₂ : m < s₂ := by dsimp [m]; linarith
  have hB_lt_m : B < m := lt_of_le_of_lt hs₁.1 hs₁_lt_m
  have hm_lt_one : m < 1 := lt_of_lt_of_le hm_lt_s₂ hs₂.2
  have hm_pos : 0 < m := hB0.trans hB_lt_m
  have hs₂_pos : 0 < s₂ := hm_pos.trans hm_lt_s₂
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hB0 hs₁.1
  have hs₁_lt_one : s₁ < 1 := lt_of_lt_of_le hlt hs₂.2
  have hstep₁ : binaryKLDiv s₁ B ≤ binaryKLDiv m B := by
    have hdiff := binaryKLDiv_sub_binaryKLDiv hB0 hB1 hs₁_pos hs₁_lt_one hm_pos hm_lt_one.le
    have hkl_nn : 0 ≤ binaryKLDiv m s₁ :=
      binaryKLDiv_nonneg ⟨hm_pos.le, hm_lt_one.le⟩ ⟨hs₁_pos, hs₁_lt_one⟩
    have hlog₁_nn : 0 ≤ Real.log (s₁ / B) :=
      Real.log_nonneg ((one_le_div hB0).mpr hs₁.1)
    have hlog₂_np : Real.log ((1 - s₁) / (1 - B)) ≤ 0 :=
      Real.log_nonpos (div_nonneg (sub_pos.mpr hs₁_lt_one).le (sub_pos.mpr hB1).le)
        ((div_le_one (sub_pos.mpr hB1)).mpr (sub_le_sub_left hs₁.1 1))
    have hprod_nn : 0 ≤ (m - s₁) * (Real.log (s₁ / B) - Real.log ((1 - s₁) / (1 - B))) :=
      mul_nonneg (sub_pos.mpr hs₁_lt_m).le (by linarith)
    linarith
  have hstep₂ : binaryKLDiv m B < binaryKLDiv s₂ B := by
    have hdiff := binaryKLDiv_sub_binaryKLDiv hB0 hB1 hm_pos hm_lt_one hs₂_pos hs₂.2
    have hkl_nn : 0 ≤ binaryKLDiv s₂ m :=
      binaryKLDiv_nonneg ⟨hs₂_pos.le, hs₂.2⟩ ⟨hm_pos, hm_lt_one⟩
    have hlog₁_pos : 0 < Real.log (m / B) :=
      Real.log_pos ((one_lt_div hB0).mpr hB_lt_m)
    have hlog₂_np : Real.log ((1 - m) / (1 - B)) ≤ 0 :=
      Real.log_nonpos (div_nonneg (sub_pos.mpr hm_lt_one).le (sub_pos.mpr hB1).le)
        ((div_le_one (sub_pos.mpr hB1)).mpr (sub_le_sub_left hB_lt_m.le 1))
    have hprod_pos : 0 < (s₂ - m) * (Real.log (m / B) - Real.log ((1 - m) / (1 - B))) :=
      mul_pos (sub_pos.mpr hm_lt_s₂) (by linarith)
    linarith
  exact lt_of_le_of_lt hstep₁ hstep₂

private lemma binaryKLDiv_one_eq_log_one_div (B : ℝ) :
    binaryKLDiv 1 B = Real.log (1 / B) := by
  rw [binaryKLDiv_one_left, one_div, Real.log_inv]

/-- Existence of a root $s \in [B, 1]$ solving `binaryKLDiv s B = ε` whenever
$0 \le \varepsilon \le \log(1 / B)$. -/
theorem exists_binaryKLDiv_eq {B ε : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ Real.log (1 / B)) :
    ∃ s ∈ Set.Icc B 1, binaryKLDiv s B = ε := by
  have hivt := intermediate_value_Icc hB1.le (continuousOn_binaryKLDiv_Icc hB0 hB1)
  rw [binaryKLDiv_self, binaryKLDiv_one_eq_log_one_div] at hivt
  exact hivt ⟨hε0, hε1⟩

/-- Closed-form KL-optimal target probability mass $s^\star_{\mathrm{KL}} \in [B, 1]$
(`sections/theory.tex`, line 66 and Footnote 1; Algorithm `\label{alg:pk-tv-encoder}`, line 37):
the unique root in $[B, 1]$ of
$D_{\mathrm{KL}}(\mathrm{Bern}(s) \Vert \mathrm{Bern}(B)) = \varepsilon$
when $\varepsilon < \log(1 / B)$, and $1$ when $\varepsilon \ge \log(1 / B)$. -/
def klOptimalTargetMass (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) : ℝ :=
  if h : ε < Real.log (1 / B) then
    (exists_binaryKLDiv_eq hB0 hB1 hε h.le).choose
  else 1

/-- Definitional unfolding of `klOptimalTargetMass`. -/
theorem klOptimalTargetMass_def (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    klOptimalTargetMass B ε hB0 hB1 hε =
      if h : ε < Real.log (1 / B) then
        (exists_binaryKLDiv_eq hB0 hB1 hε h.le).choose
      else 1 := by rfl

/-- The KL-optimal target mass lies in $[B, 1]$. -/
theorem klOptimalTargetMass_mem_Icc (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    klOptimalTargetMass B ε hB0 hB1 hε ∈ Set.Icc B 1 := by
  rw [klOptimalTargetMass_def]
  split_ifs with h
  · exact (exists_binaryKLDiv_eq hB0 hB1 hε h.le).choose_spec.1
  · exact ⟨hB1.le, le_rfl⟩

/-- Lower bound $B \le \mathrm{klOptimalTargetMass}\,B\,\varepsilon$. -/
theorem le_klOptimalTargetMass (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    B ≤ klOptimalTargetMass B ε hB0 hB1 hε :=
  (klOptimalTargetMass_mem_Icc B ε hB0 hB1 hε).1

/-- Upper bound $\mathrm{klOptimalTargetMass}\,B\,\varepsilon \le 1$. -/
theorem klOptimalTargetMass_le_one (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    klOptimalTargetMass B ε hB0 hB1 hε ≤ 1 :=
  (klOptimalTargetMass_mem_Icc B ε hB0 hB1 hε).2

/-- Nonnegativity $0 \le \mathrm{klOptimalTargetMass}\,B\,\varepsilon$. -/
theorem klOptimalTargetMass_nonneg (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    0 ≤ klOptimalTargetMass B ε hB0 hB1 hε :=
  hB0.le.trans (le_klOptimalTargetMass B ε hB0 hB1 hε)

/-- When $\varepsilon < \log(1 / B)$, `klOptimalTargetMass B ε` solves
`binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B = ε` (`sections/theory.tex`, line 66). -/
theorem binaryKLDiv_klOptimalTargetMass_eq_of_lt {B ε : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) (h : ε < Real.log (1 / B)) :
    binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B = ε := by
  rw [klOptimalTargetMass_def, dite_eq_left h]
  exact (exists_binaryKLDiv_eq hB0 hB1 hε h.le).choose_spec.2

/-- When $\varepsilon \ge \log(1 / B)$, the KL-optimal target mass saturates at $1$
(`sections/theory.tex`, Footnote 1). -/
theorem klOptimalTargetMass_eq_one_of_ge {B ε : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) (h : Real.log (1 / B) ≤ ε) :
    klOptimalTargetMass B ε hB0 hB1 hε = 1 := by
  rw [klOptimalTargetMass_def, dite_eq_right (not_lt.mpr h)]

/-- When $\varepsilon \le \log(1 / B)$, `klOptimalTargetMass B ε` meets the KL budget with
equality: `binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B = ε`. -/
theorem binaryKLDiv_klOptimalTargetMass_eq_of_le {B ε : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) (h : ε ≤ Real.log (1 / B)) :
    binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B = ε := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact binaryKLDiv_klOptimalTargetMass_eq_of_lt hB0 hB1 hε hlt
  · rw [klOptimalTargetMass_eq_one_of_ge hB0 hB1 hε le_rfl, binaryKLDiv_one_eq_log_one_div]

/-- **Uniqueness of the KL-optimal target mass in $[B, 1]$**: any $s \in [B, 1]$ solving
`binaryKLDiv s B = ε` coincides with `klOptimalTargetMass B ε hB0 hB1 hε`. -/
theorem eq_klOptimalTargetMass_of_binaryKLDiv_eq {B ε s : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε)
    (hs : s ∈ Set.Icc B 1) (heq : binaryKLDiv s B = ε) :
    s = klOptimalTargetMass B ε hB0 hB1 hε := by
  have hle : ε ≤ Real.log (1 / B) := by
    rw [← heq, ← binaryKLDiv_one_eq_log_one_div B]
    exact (strictMonoOn_binaryKLDiv_Icc hB0 hB1).monotoneOn hs ⟨hB1.le, le_rfl⟩ hs.2
  exact (strictMonoOn_binaryKLDiv_Icc hB0 hB1).injOn hs
    (klOptimalTargetMass_mem_Icc B ε hB0 hB1 hε)
    (heq.trans (binaryKLDiv_klOptimalTargetMass_eq_of_le hB0 hB1 hε hle).symm)

/-- For every $\varepsilon \ge 0$, `binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B ≤ ε`. -/
theorem binaryKLDiv_klOptimalTargetMass_le
    (B ε : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B ≤ ε := by
  rcases lt_or_ge ε (Real.log (1 / B)) with hlt | hge
  · exact (binaryKLDiv_klOptimalTargetMass_eq_of_lt hB0 hB1 hε hlt).le
  · rw [klOptimalTargetMass_eq_one_of_ge hB0 hB1 hε hge, binaryKLDiv_one_eq_log_one_div]
    exact hge

/-- **KL feasibility of the closed-form two-scalar tilt**: the two-scalar tilt with target mass
`klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε` satisfies
$D_{\mathrm{KL}}(Q^\star \Vert Q) \le \varepsilon$. -/
theorem discreteKLDiv_twoScalarTilt_klOptimalTargetMass_le
    (σ : X → Z) (z : Z) (Q : PMF X) {ε : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) (hε : 0 ≤ ε) :
    discreteKLDiv
        (fun x ↦ (twoScalarTilt σ z Q
          (klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε) hB0 hB1
          (klOptimalTargetMass_nonneg (targetBinMass σ z Q) ε hB0 hB1 hε)
          (klOptimalTargetMass_le_one (targetBinMass σ z Q) ε hB0 hB1 hε) x).toReal)
        (fun x ↦ (Q x).toReal) ≤ ε := by
  rw [discreteKLDiv_twoScalarTilt]
  exact binaryKLDiv_klOptimalTargetMass_le (targetBinMass σ z Q) ε hB0 hB1 hε

/-- **Global KL-constrained maximization of target-bin mass**: every distribution
$P : \mathrm{PMF}\,X$ with $P.\mathrm{support} \subseteq Q.\mathrm{support}$
(`∀ x, Q x = 0 → P x = 0`) and $D_{\mathrm{KL}}(P \Vert Q) \le \varepsilon$ assigns target-bin
mass at most `klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε`. -/
theorem targetBinMass_le_klOptimalTargetMass_of_discreteKLDiv_le
    (σ : X → Z) (z : Z) {P Q : PMF X} {ε : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) (hε : 0 ≤ ε)
    (hsupp : ∀ x, Q x = 0 → P x = 0)
    (hKL : discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) ≤ ε) :
    targetBinMass σ z P ≤ klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε := by
  set B := targetBinMass σ z Q
  set s := targetBinMass σ z P
  rcases le_or_gt s B with hsB | hBs
  · exact hsB.trans (le_klOptimalTargetMass B ε hB0 hB1 hε)
  · rcases lt_or_ge ε (Real.log (1 / B)) with hlt | hge
    · have hs_mem : s ∈ Set.Icc B 1 := ⟨hBs.le, targetBinMass_le_one σ z P⟩
      have hstar_mem : klOptimalTargetMass B ε hB0 hB1 hε ∈ Set.Icc B 1 :=
        klOptimalTargetMass_mem_Icc B ε hB0 hB1 hε
      have hkl_le : binaryKLDiv s B ≤
          binaryKLDiv (klOptimalTargetMass B ε hB0 hB1 hε) B := by
        rw [binaryKLDiv_klOptimalTargetMass_eq_of_lt hB0 hB1 hε hlt]
        exact (binaryKLDiv_targetBinMass_le_discreteKLDiv σ z P Q hB0 hB1 hsupp).trans hKL
      exact ((strictMonoOn_binaryKLDiv_Icc hB0 hB1).le_iff_le hs_mem hstar_mem).mp hkl_le
    · rw [klOptimalTargetMass_eq_one_of_ge hB0 hB1 hε hge]
      exact targetBinMass_le_one σ z P

/-- **Global KL-constrained optimality of `twoScalarTilt` for problem
\eqref{eq:simplemark_embedding}**: among all $P : \mathrm{PMF}\,X$ with
$P.\mathrm{support} \subseteq Q.\mathrm{support}$ satisfying
$D_{\mathrm{KL}}(P \Vert Q) \le \varepsilon$, the closed-form two-scalar tilt with target mass
`klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε` achieves the minimum expected embedding
cost. -/
theorem expectedSimpleMarkCost_twoScalarTilt_klOptimalTargetMass_le
    (σ : X → Z) (z : Z) {P Q : PMF X} {ε : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1) (hε : 0 ≤ ε)
    (hsupp : ∀ x, Q x = 0 → P x = 0)
    (hKL : discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) ≤ ε) :
    expectedSimpleMarkCost σ z
        (twoScalarTilt σ z Q
          (klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε) hB0 hB1
          (klOptimalTargetMass_nonneg (targetBinMass σ z Q) ε hB0 hB1 hε)
          (klOptimalTargetMass_le_one (targetBinMass σ z Q) ε hB0 hB1 hε)) ≤
      expectedSimpleMarkCost σ z P := by
  rw [expectedSimpleMarkCost_twoScalarTilt, expectedSimpleMarkCost_eq_one_sub_targetBinMass]
  exact sub_le_sub_left
    (targetBinMass_le_klOptimalTargetMass_of_discreteKLDiv_le σ z hB0 hB1 hε hsupp hKL) 1

/-- Multiplier-capped KL-optimal target mass
$s^\star_{\mathrm{KL,cap}} = \min(s^\star_{\mathrm{KL}},\, \alpha_{\max} B)$
(`sections/theory.tex`, line 67; Algorithm `\label{alg:pk-tv-encoder}`, line 37). -/
def cappedKlOptimalTargetMass (B ε α_max : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) : ℝ :=
  min (klOptimalTargetMass B ε hB0 hB1 hε) (α_max * B)

/-- Definitional unfolding of `cappedKlOptimalTargetMass`. -/
theorem cappedKlOptimalTargetMass_def (B ε α_max : ℝ) (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    cappedKlOptimalTargetMass B ε α_max hB0 hB1 hε =
      min (klOptimalTargetMass B ε hB0 hB1 hε) (α_max * B) := by rfl

/-- When $\alpha_{\max} \ge 1$, $B \le \mathrm{cappedKlOptimalTargetMass}\,B\,\varepsilon\,
\alpha_{\max}$. -/
theorem le_cappedKlOptimalTargetMass {B ε α_max : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    B ≤ cappedKlOptimalTargetMass B ε α_max hB0 hB1 hε := by
  rw [cappedKlOptimalTargetMass_def]
  exact le_min (le_klOptimalTargetMass B ε hB0 hB1 hε) (by nlinarith)

/-- The capped KL target mass never exceeds `klOptimalTargetMass B ε hB0 hB1 hε`. -/
theorem cappedKlOptimalTargetMass_le_klOptimalTargetMass (B ε α_max : ℝ)
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    cappedKlOptimalTargetMass B ε α_max hB0 hB1 hε ≤ klOptimalTargetMass B ε hB0 hB1 hε := by
  rw [cappedKlOptimalTargetMass_def]
  exact min_le_left _ _

/-- The capped KL target mass never exceeds $1$. -/
theorem cappedKlOptimalTargetMass_le_one (B ε α_max : ℝ)
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    cappedKlOptimalTargetMass B ε α_max hB0 hB1 hε ≤ 1 :=
  (cappedKlOptimalTargetMass_le_klOptimalTargetMass B ε α_max hB0 hB1 hε).trans
    (klOptimalTargetMass_le_one B ε hB0 hB1 hε)

/-- When $\alpha_{\max} \ge 1$, the capped KL target mass is nonnegative. -/
theorem cappedKlOptimalTargetMass_nonneg {B ε α_max : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    0 ≤ cappedKlOptimalTargetMass B ε α_max hB0 hB1 hε :=
  hB0.le.trans (le_cappedKlOptimalTargetMass hB0 hB1 hε hα)

/-- The target-bin tilt multiplier $\alpha(B, s^\star_{\mathrm{KL,cap}})$ is bounded above by
$\alpha_{\max}$ (Algorithm `\label{alg:pk-tv-encoder}`, line 37). -/
theorem tiltAlpha_cappedKlOptimalTargetMass_le {B ε α_max : ℝ}
    (hB0 : 0 < B) (hB1 : B < 1) (hε : 0 ≤ ε) :
    tiltAlpha B (cappedKlOptimalTargetMass B ε α_max hB0 hB1 hε) ≤ α_max := by
  rw [tiltAlpha_def, cappedKlOptimalTargetMass_def, div_le_iff₀ hB0]
  exact min_le_right _ _

/-- The $\alpha$-capped KL two-scalar tilt satisfies the KL divergence budget
$D_{\mathrm{KL}}(Q^\star_{\mathrm{KL,cap}} \Vert Q) \le \varepsilon$
(Algorithm `\label{alg:pk-tv-encoder}`, line 37). -/
theorem discreteKLDiv_twoScalarTilt_cappedKlOptimalTargetMass_le
    (σ : X → Z) (z : Z) (Q : PMF X) {ε α_max : ℝ}
    (hB0 : 0 < targetBinMass σ z Q) (hB1 : targetBinMass σ z Q < 1)
    (hε : 0 ≤ ε) (hα : 1 ≤ α_max) :
    discreteKLDiv
        (fun x ↦ (twoScalarTilt σ z Q
          (cappedKlOptimalTargetMass (targetBinMass σ z Q) ε α_max hB0 hB1 hε) hB0 hB1
          (cappedKlOptimalTargetMass_nonneg hB0 hB1 hε hα)
          (cappedKlOptimalTargetMass_le_one (targetBinMass σ z Q) ε α_max hB0 hB1 hε) x).toReal)
        (fun x ↦ (Q x).toReal) ≤ ε := by
  rw [discreteKLDiv_twoScalarTilt]
  have hmem₁ : cappedKlOptimalTargetMass (targetBinMass σ z Q) ε α_max hB0 hB1 hε ∈
      Set.Icc (targetBinMass σ z Q) 1 :=
    ⟨le_cappedKlOptimalTargetMass hB0 hB1 hε hα,
      cappedKlOptimalTargetMass_le_one (targetBinMass σ z Q) ε α_max hB0 hB1 hε⟩
  have hmem₂ : klOptimalTargetMass (targetBinMass σ z Q) ε hB0 hB1 hε ∈
      Set.Icc (targetBinMass σ z Q) 1 :=
    klOptimalTargetMass_mem_Icc (targetBinMass σ z Q) ε hB0 hB1 hε
  have hmono := (strictMonoOn_binaryKLDiv_Icc hB0 hB1).monotoneOn hmem₁ hmem₂
    (cappedKlOptimalTargetMass_le_klOptimalTargetMass (targetBinMass σ z Q) ε α_max hB0 hB1 hε)
  exact hmono.trans (binaryKLDiv_klOptimalTargetMass_le (targetBinMass σ z Q) ε hB0 hB1 hε)

end KLOptimality

/-! ### 5. Log-Likelihood Message Decoding -/

section MessageDecoding

variable {X : Type*}

/-- Per-symbol log-likelihood $L_t(a) = \log Q^\star_{t, z_t(a)}(x_t)$ scoring a candidate code
symbol $a \in \mathbb{Z}/q\mathbb{Z}$ given shared key symbol $v \in \mathbb{Z}/q\mathbb{Z}$,
observed token $x \in X$, and per-vertex watermarked channel law $Q^\star : \mathbb{Z}/q\mathbb{Z}
\to \mathrm{PMF}\,X$ (`sections/theory.tex`, line 108;
Algorithm `\label{alg:pk-tv-decoder}`, line 74). -/
def symbolLogLikelihood {q : ℕ} (QStar : ZMod q → PMF X) (v : ZMod q) (x : X)
    (a : ZMod q) : ℝ :=
  Real.log ((QStar (simpleMarkTargetVertex a v) x).toReal)

/-- Definitional unfolding of `symbolLogLikelihood`. -/
theorem symbolLogLikelihood_def {q : ℕ} (QStar : ZMod q → PMF X) (v : ZMod q) (x : X)
    (a : ZMod q) :
    symbolLogLikelihood QStar v x a =
      Real.log ((QStar (simpleMarkTargetVertex a v) x).toReal) := by rfl

/-- Additive block log-likelihood score $\Lambda(c) = \sum_{t=1}^n L_t(c_t)$ for a candidate
codeword $c \in (\mathbb{Z}/q\mathbb{Z})^n$ given key sequence $v$ and observed token sequence $x$
(`sections/theory.tex`, line 112; Algorithm `\label{alg:pk-tv-decoder}`, line 87). -/
def codewordLogLikelihoodScore {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (v : Fin n → ZMod q) (x : Fin n → X) (c : Fin n → ZMod q) : ℝ :=
  ∑ t : Fin n, symbolLogLikelihood (QStar t) (v t) (x t) (c t)

/-- Definitional unfolding of `codewordLogLikelihoodScore`. -/
theorem codewordLogLikelihoodScore_def {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (v : Fin n → ZMod q) (x : Fin n → X) (c : Fin n → ZMod q) :
    codewordLogLikelihoodScore QStar v x c =
      ∑ t : Fin n, symbolLogLikelihood (QStar t) (v t) (x t) (c t) := by rfl

/-- Exponentiating the additive log-likelihood score `codewordLogLikelihoodScore` recovers the
product watermark channel likelihood $\prod_{t=1}^n Q^\star_{t, z_t(c_t)}(x_t)$ whenever each
observed token has positive likelihood under $c$. -/
theorem exp_codewordLogLikelihoodScore {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (v : Fin n → ZMod q) (x : Fin n → X) (c : Fin n → ZMod q)
    (hpos : ∀ t : Fin n, 0 < (QStar t (simpleMarkTargetVertex (c t) (v t)) (x t)).toReal) :
    Real.exp (codewordLogLikelihoodScore QStar v x c) =
      ∏ t : Fin n, (QStar t (simpleMarkTargetVertex (c t) (v t)) (x t)).toReal := by
  rw [codewordLogLikelihoodScore_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [symbolLogLikelihood_def, Real.exp_log (hpos t)]

/-- Product-PMF form of `exp_codewordLogLikelihoodScore`: exponentiating the additive
log-likelihood score recovers the joint sequence probability under `PMF.pi`. -/
theorem exp_codewordLogLikelihoodScore_eq_pi {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (v : Fin n → ZMod q) (x : Fin n → X) (c : Fin n → ZMod q)
    (hpos : ∀ t : Fin n, 0 < (QStar t (simpleMarkTargetVertex (c t) (v t)) (x t)).toReal) :
    Real.exp (codewordLogLikelihoodScore QStar v x c) =
      (PMF.pi (fun t : Fin n ↦ QStar t (simpleMarkTargetVertex (c t) (v t))) x).toReal := by
  rw [exp_codewordLogLikelihoodScore QStar v x c hpos, PMF.pi_apply, ENNReal.toReal_prod]

/-- Comparing candidate codewords $c_1, c_2$ by their additive log-likelihood score
`codewordLogLikelihoodScore` in Algorithm `\label{alg:pk-tv-decoder}` is equivalent to comparing
their exact product watermark channel likelihoods
$\prod_{t=1}^n Q^\star_{t, z_t(c_t)}(x_t)$. -/
theorem codewordLogLikelihoodScore_le_iff {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (v : Fin n → ZMod q) (x : Fin n → X) {c₁ c₂ : Fin n → ZMod q}
    (hpos₁ : ∀ t : Fin n, 0 < (QStar t (simpleMarkTargetVertex (c₁ t) (v t)) (x t)).toReal)
    (hpos₂ : ∀ t : Fin n, 0 < (QStar t (simpleMarkTargetVertex (c₂ t) (v t)) (x t)).toReal) :
    codewordLogLikelihoodScore QStar v x c₁ ≤ codewordLogLikelihoodScore QStar v x c₂ ↔
      (∏ t : Fin n, (QStar t (simpleMarkTargetVertex (c₁ t) (v t)) (x t)).toReal) ≤
        ∏ t : Fin n, (QStar t (simpleMarkTargetVertex (c₂ t) (v t)) (x t)).toReal := by
  rw [← exp_codewordLogLikelihoodScore QStar v x c₁ hpos₁,
    ← exp_codewordLogLikelihoodScore QStar v x c₂ hpos₂, Real.exp_le_exp]

/-- Message-level additive log-likelihood score $\Lambda(C_m) = \sum_{t=1}^n L_t(C_m(t))$ for a
codebook `C : M → Fin n → ZMod q` (`sections/theory.tex`, lines 110–116;
Algorithm `\label{alg:pk-tv-decoder}`, lines 84–90). -/
def mlMessageScore {M : Type*} {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (C : M → Fin n → ZMod q) (v : Fin n → ZMod q) (x : Fin n → X) (m : M) : ℝ :=
  codewordLogLikelihoodScore QStar v x (C m)

/-- Definitional unfolding of `mlMessageScore`. -/
theorem mlMessageScore_def {M : Type*} {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (C : M → Fin n → ZMod q) (v : Fin n → ZMod q) (x : Fin n → X) (m : M) :
    mlMessageScore QStar C v x m = codewordLogLikelihoodScore QStar v x (C m) := by rfl

/-- Predicate asserting that `m : M` maximizes the additive log-likelihood score over the codebook
`C` (`sections/theory.tex`, line 112; Algorithm `\label{alg:pk-tv-decoder}`, line 90). -/
def IsMLDecodedMessage {M : Type*} {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (C : M → Fin n → ZMod q) (v : Fin n → ZMod q) (x : Fin n → X) (m : M) : Prop :=
  ∀ m' : M, mlMessageScore QStar C v x m' ≤ mlMessageScore QStar C v x m

/-- Definitional unfolding of `IsMLDecodedMessage`. -/
theorem isMLDecodedMessage_def {M : Type*} {n q : ℕ} (QStar : Fin n → ZMod q → PMF X)
    (C : M → Fin n → ZMod q) (v : Fin n → ZMod q) (x : Fin n → X) (m : M) :
    IsMLDecodedMessage QStar C v x m ↔
      ∀ m' : M, mlMessageScore QStar C v x m' ≤ mlMessageScore QStar C v x m := Iff.rfl

/-- Explicit maximum-likelihood message decoder
$\widehat{m} \in \arg\max_{m \in M} \sum_{t=1}^n \log Q^\star_{t, z_t(C_m(t))}(x_t)$ on any
finite nonempty message alphabet `M` (`sections/theory.tex`, lines 110–116;
Algorithm `\label{alg:pk-tv-decoder}`, lines 84–90). Intended on observations with positive
per-step channel probabilities (see `prod_likelihood_le_mlDecoder`), since `Real.log 0 = 0` in
Mathlib. -/
def mlDecoder {M : Type*} [Fintype M] [Nonempty M] {n q : ℕ}
    (QStar : Fin n → ZMod q → PMF X) (C : M → Fin n → ZMod q)
    (xv : (Fin n → X) × (Fin n → ZMod q)) : M :=
  (Finset.exists_max_image Finset.univ (mlMessageScore QStar C xv.2 xv.1)
    Finset.univ_nonempty).choose

/-- `mlDecoder` returns a global maximizer of the additive log-likelihood score
`mlMessageScore` over `M`. -/
theorem isMLDecodedMessage_mlDecoder {M : Type*} [Fintype M] [Nonempty M] {n q : ℕ}
    (QStar : Fin n → ZMod q → PMF X) (C : M → Fin n → ZMod q)
    (xv : (Fin n → X) × (Fin n → ZMod q)) :
    IsMLDecodedMessage QStar C xv.2 xv.1 (mlDecoder QStar C xv) := fun m' ↦
  (Finset.exists_max_image Finset.univ (mlMessageScore QStar C xv.2 xv.1)
    Finset.univ_nonempty).choose_spec.2 m' (Finset.mem_univ m')

/-- **Maximum-likelihood optimality of `mlDecoder`**: whenever all candidate codewords assign
positive per-step probability to the observed token sequence $x$, `mlDecoder` maximizes the exact
product-channel likelihood $\prod_{t=1}^n Q^\star_{t, z_t(C_m(t))}(x_t)$ over all $m \in M$
(`sections/theory.tex`, lines 110–116; Algorithm `\label{alg:pk-tv-decoder}`, lines 84–90). -/
theorem prod_likelihood_le_mlDecoder {M : Type*} [Fintype M] [Nonempty M] {n q : ℕ}
    (QStar : Fin n → ZMod q → PMF X) (C : M → Fin n → ZMod q)
    (xv : (Fin n → X) × (Fin n → ZMod q))
    (hpos : ∀ (m : M) (t : Fin n),
      0 < (QStar t (simpleMarkTargetVertex (C m t) (xv.2 t)) (xv.1 t)).toReal)
    (m : M) :
    (∏ t : Fin n, (QStar t (simpleMarkTargetVertex (C m t) (xv.2 t)) (xv.1 t)).toReal) ≤
      ∏ t : Fin n,
        (QStar t (simpleMarkTargetVertex (C (mlDecoder QStar C xv) t) (xv.2 t)) (xv.1 t)).toReal :=
  (codewordLogLikelihoodScore_le_iff QStar xv.2 xv.1 (hpos m)
    (hpos (mlDecoder QStar C xv))).mp (isMLDecodedMessage_mlDecoder QStar C xv m)

end MessageDecoding

end Papers.arxiv_2610_05712

end
