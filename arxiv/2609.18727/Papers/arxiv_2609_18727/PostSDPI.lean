module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chun Hei Michael Shiu,
"Counterexample to a Proposed Capacity Characterization of the Relay Channel",
arXiv:2609.18727 (v1), https://arxiv.org/abs/2609.18727v1.
Original paper copyright (c) 2026 Chun Hei Michael Shiu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_18727/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BinarySymmetricSDPI

/-!
# Post-Processing Strong Data-Processing Inequality for Binary Symmetric Channels

Paper-namespace interface to Theorem 3 and its $\mathrm{BSC}(1/4)$
conditional contraction corollary from Section 3.3 of
Chun Hei Michael Shiu, *"Counterexample to a Proposed Capacity Characterization of the Relay
Channel"* (`arXiv:2609.18727v1`).

The paper-independent theory—serial channel composition, Markov triples $X \to Y \to U$,
fixed-alphabet and alphabet-independent input-free post-processing contraction coefficients
$\eta_{\mathrm{KL}}^{(p)}(W; U)$ and $\eta_{\mathrm{KL}}^{(p)}(W)$, and the exact
$\mathrm{BSC}(\delta)$ post-processing strong data-processing inequality
$$I(p, \mathrm{BSC}(\delta) \circ V) \le (1 - 2\delta)^2\, I(p\,\mathrm{BSC}(\delta), V), \qquad
  \eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta)) = (1 - 2\delta)^2$$
(Polyanskiy and Wu 2025)—is proved under standard Lean axioms in
`PaperLib.InformationTheory.KullbackLeibler.PostSDPI` and
`PaperLib.InformationTheory.KullbackLeibler.BinarySymmetricSDPI`. This module transparently
recalls those definitions and theorems inside `namespace Papers.arxiv_2609_18727`.

## Source correspondence

In `main.tex` (Section 3.3, lines 376–399):
- Theorem 3 (`\label{thm: SDPI}`, lines 377–386):
  - Line 380 (input-free contraction coefficient $\eta_{\mathrm{KL}}^{(p)}(P_{Y \mid X})$ over
    Markov chains $X \to Y \to U$): `channelComp`, `markovTriplePMF`, `postSDPICoeff`,
    `postSDPICoeffSup`.
  - Line 384 ($\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta)) = (1 - 2\delta)^2$):
    `channelMutualInfo_channelComp_binarySymmetricChannel_le`,
    `postSDPICoeff_binarySymmetricChannel_le`, `postSDPICoeff_binarySymmetricChannel`,
    `postSDPICoeffSup_binarySymmetricChannel`.
- Eq. (14) (`\label{eq: contraction from SDPI}`, lines 388–399, $\delta = 1/4$ specialization and
  conditional expectation bound):
  `channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le`,
  `sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_le`,
  `sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le`,
  `postSDPICoeff_binarySymmetricChannel_quarter`,
  `postSDPICoeffSup_binarySymmetricChannel_quarter`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2609_18727

/-! ### Channel composition, Markov triples $X \to Y \to U$, and contraction coefficients -/

section ChannelCompositionAndMarkovTriples

variable {X Y U : Type*}

/-- Serial composition `(W ∘ V)(u | x) = ∑_y W(y | x) V(u | y)` of discrete channels
`W : DiscreteChannel X Y` and `V : DiscreteChannel Y U`. -/
abbrev channelComp (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) : DiscreteChannel X U :=
  InformationTheory.channelComp W V

/-- Definitional unfolding of `channelComp`. -/
theorem channelComp_def (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) :
    channelComp W V = fun x ↦ (W x).bind V :=
  InformationTheory.channelComp_def W V

/-- Evaluating `channelComp W V` at input `x` yields `(W x).bind V`. -/
theorem channelComp_apply (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) (x : X) :
    channelComp W V x = (W x).bind V :=
  InformationTheory.channelComp_apply W V x

/-- On a finite intermediate alphabet `Y`, `channelComp W V x u = ∑ y : Y, W x y * V y u`. -/
theorem channelComp_apply_fintype [Fintype Y] (W : DiscreteChannel X Y) (V : DiscreteChannel Y U)
    (x : X) (u : U) : channelComp W V x u = ∑ y : Y, W x y * V y u :=
  InformationTheory.channelComp_apply_fintype W V x u

/-- Real-valued transition probability formula for `(channelComp W V x u).toReal` across a finite
intermediate alphabet `Y`. -/
theorem toReal_channelComp_apply [Fintype Y] (W : DiscreteChannel X Y) (V : DiscreteChannel Y U)
    (x : X) (u : U) :
    (channelComp W V x u).toReal = ∑ y : Y, (W x y).toReal * (V y u).toReal :=
  InformationTheory.toReal_channelComp_apply W V x u

/-- Associativity of output distributions under channel composition:
`channelOutputPMF p (channelComp W V) = channelOutputPMF (channelOutputPMF p W) V`. -/
theorem channelOutputPMF_channelComp (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    channelOutputPMF p (channelComp W V) = channelOutputPMF (channelOutputPMF p W) V :=
  InformationTheory.channelOutputPMF_channelComp p W V

/-- Equivariance of serial channel composition under deterministic post-processing of the output
alphabet. -/
theorem channelComp_map_right {U' : Type*} (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) (f : U → U') :
    channelComp W (fun y ↦ (V y).map f) = fun x ↦ (channelComp W V x).map f :=
  InformationTheory.channelComp_map_right W V f

/-- Joint probability mass function $P_{X, Y, U}(x, y, u) = p(x) W(y \mid x) V(u \mid y)$ of a
three-stage Markov chain $X \to Y \to U$. -/
abbrev markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) :
    PMF (X × Y × U) :=
  InformationTheory.markovTriplePMF p W V

/-- Definitional unfolding of `markovTriplePMF`. -/
theorem markovTriplePMF_def (p : PMF X) (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) :
    markovTriplePMF p W V =
      p.bind fun x ↦ (W x).bind fun y ↦ (V y).map fun u ↦ (x, y, u) :=
  InformationTheory.markovTriplePMF_def p W V

/-- Pointwise evaluation of `markovTriplePMF p W V` at `(x, y, u)` equals
`p x * W x y * V y u`. -/
theorem markovTriplePMF_apply (p : PMF X) (W : DiscreteChannel X Y) (V : DiscreteChannel Y U)
    (x : X) (y : Y) (u : U) :
    markovTriplePMF p W V (x, y, u) = p x * W x y * V y u :=
  InformationTheory.markovTriplePMF_apply p W V x y u

/-- Marginal of `markovTriplePMF p W V` on `(X, Y)` equals `channelJointPMF p W`. -/
theorem map_fst_snd_markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    (markovTriplePMF p W V).map (fun z ↦ (z.1, z.2.1)) = channelJointPMF p W :=
  InformationTheory.map_fst_snd_markovTriplePMF p W V

/-- Marginal of `markovTriplePMF p W V` on `(X, U)` equals
`channelJointPMF p (channelComp W V)`. -/
theorem map_fst_trd_markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    (markovTriplePMF p W V).map (fun z ↦ (z.1, z.2.2)) =
      channelJointPMF p (channelComp W V) :=
  InformationTheory.map_fst_trd_markovTriplePMF p W V

/-- Marginal of `markovTriplePMF p W V` on `(Y, U)` equals
`channelJointPMF (channelOutputPMF p W) V`. -/
theorem map_snd_trd_markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    (markovTriplePMF p W V).map (fun z ↦ (z.2.1, z.2.2)) =
      channelJointPMF (channelOutputPMF p W) V :=
  InformationTheory.map_snd_trd_markovTriplePMF p W V

/-- Post-composing a discrete channel with an injective deterministic map preserves
`channelMutualInfo`. -/
theorem channelMutualInfo_map_of_injective {U' : Type*} [Fintype X] [Fintype Y] [Fintype U']
    (p : PMF X) (W : DiscreteChannel X Y) {f : Y → U'} (hf : Function.Injective f) :
    channelMutualInfo p (fun x ↦ (W x).map f) = channelMutualInfo p W :=
  InformationTheory.channelMutualInfo_map_of_injective p W hf

/-- Input-free post-processing contraction coefficient $\eta_{\mathrm{KL}}^{(p)}(W; U)$ of a
discrete channel `W : DiscreteChannel X Y` over a finite auxiliary alphabet `U`. -/
abbrev postSDPICoeff [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (U : Type*) [Fintype U] : ℝ :=
  InformationTheory.postSDPICoeff W U

/-- Definitional unfolding of `postSDPICoeff`. -/
theorem postSDPICoeff_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (U : Type*) [Fintype U] :
    postSDPICoeff W U =
      sSup {r : ℝ | ∃ (p : PMF X) (V : DiscreteChannel Y U),
        0 < channelMutualInfo (channelOutputPMF p W) V ∧
          r = channelMutualInfo p (channelComp W V) /
            channelMutualInfo (channelOutputPMF p W) V} :=
  InformationTheory.postSDPICoeff_def W U

/-- The fixed-alphabet post-processing contraction coefficient `postSDPICoeff W U` depends on the
auxiliary alphabet `U` only up to bijection. -/
theorem postSDPICoeff_congr_equiv {U' : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype U']
    (W : DiscreteChannel X Y) (e : U ≃ U') :
    postSDPICoeff W U = postSDPICoeff W U' :=
  InformationTheory.postSDPICoeff_congr_equiv W e

/-- Alphabet-independent input-free post-processing contraction coefficient
$\eta_{\mathrm{KL}}^{(p)}(W) =
  \sup_{k \in \mathbb{N}} \eta_{\mathrm{KL}}^{(p)}(W; \mathrm{Fin}\,k)$. -/
abbrev postSDPICoeffSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  InformationTheory.postSDPICoeffSup W

/-- Definitional unfolding of `postSDPICoeffSup`. -/
theorem postSDPICoeffSup_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    postSDPICoeffSup W = sSup (Set.range fun k : ℕ ↦ postSDPICoeff W (Fin k)) :=
  InformationTheory.postSDPICoeffSup_def W

/-- For every finite auxiliary alphabet `U`, `postSDPICoeff W U ≤ postSDPICoeffSup W` whenever the
family `k ↦ postSDPICoeff W (Fin k)` is bounded above. -/
theorem postSDPICoeff_le_postSDPICoeffSup [Fintype X] [Fintype Y] [Fintype U]
    (W : DiscreteChannel X Y)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ postSDPICoeff W (Fin k))) :
    postSDPICoeff W U ≤ postSDPICoeffSup W :=
  InformationTheory.postSDPICoeff_le_postSDPICoeffSup W hbdd

end ChannelCompositionAndMarkovTriples

/-! ### Theorem 3: Post-Processing Strong Data-Processing Inequality for $\mathrm{BSC}(\delta)$ -/

section PostSDPITheorem

/-- Serial composition of `binarySymmetricChannel δ hδ0 hδ1` and
`binarySymmetricChannel ε hε0 hε1` is a binary symmetric channel with crossover probability
`δ * (1 - ε) + (1 - δ) * ε`. -/
theorem channelComp_binarySymmetricChannel (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelComp (binarySymmetricChannel δ hδ0 hδ1) (binarySymmetricChannel ε hε0 hε1) =
      binarySymmetricChannel (δ * (1 - ε) + (1 - δ) * ε)
        (by nlinarith) (by nlinarith) :=
  InformationTheory.channelComp_binarySymmetricChannel δ ε hδ0 hδ1 hε0 hε1

/-- **Post-processing strong data-processing inequality for $\mathrm{BSC}(\delta)$**
(Theorem 3): for every $\delta \in [0, 1]$, input distribution
`p : PMF Bool`, and post-processing channel `V : DiscreteChannel Bool U`,
$I(p, \mathrm{BSC}(\delta) \circ V) \le (1 - 2\delta)^2\, I(p\,\mathrm{BSC}(\delta), V)$. -/
theorem channelMutualInfo_channelComp_binarySymmetricChannel_le
    {U : Type*} [Fintype U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : PMF Bool) (V : DiscreteChannel Bool U) :
    channelMutualInfo p (channelComp (binarySymmetricChannel δ hδ0 hδ1) V) ≤
      (1 - 2 * δ) ^ 2 *
        channelMutualInfo (channelOutputPMF p (binarySymmetricChannel δ hδ0 hδ1)) V :=
  InformationTheory.channelMutualInfo_channelComp_binarySymmetricChannel_le δ hδ0 hδ1 p V

/-- **Specialization of Post-SDPI at $\delta = 1/4$**:
$I(p, \mathrm{BSC}(1/4) \circ V) \le \frac{1}{4}\, I(p\,\mathrm{BSC}(1/4), V)$. -/
theorem channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le
    {U : Type*} [Fintype U] (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1)
    (p : PMF Bool) (V : DiscreteChannel Bool U) :
    channelMutualInfo p (channelComp (binarySymmetricChannel (1 / 4) h0 h1) V) ≤
      (1 / 4 : ℝ) *
        channelMutualInfo (channelOutputPMF p (binarySymmetricChannel (1 / 4) h0 h1)) V :=
  InformationTheory.channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le h0 h1 p V

/-- **Averaged (conditional) Post-SDPI for $\mathrm{BSC}(\delta)$**: averaging over any finite
conditioning index type `Θ` with nonnegative weights `w : Θ → ℝ` preserves the $(1 - 2\delta)^2$
contraction bound. -/
theorem sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_le
    {Θ U : Type*} [Fintype Θ] [Fintype U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (p : Θ → PMF Bool) (V : Θ → DiscreteChannel Bool U) :
    (∑ θ : Θ, w θ *
      channelMutualInfo (p θ) (channelComp (binarySymmetricChannel δ hδ0 hδ1) (V θ))) ≤
      (1 - 2 * δ) ^ 2 * ∑ θ : Θ, w θ *
        channelMutualInfo (channelOutputPMF (p θ) (binarySymmetricChannel δ hδ0 hδ1)) (V θ) :=
  InformationTheory.sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_le
    δ hδ0 hδ1 w hw p V

/-- **Averaged (conditional) Post-SDPI for $\mathrm{BSC}(1/4)$**: averaging over any finite
conditioning index type `Θ` with
nonnegative weights `w : Θ → ℝ` preserves the contraction factor $1/4$. -/
theorem sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le
    {Θ U : Type*} [Fintype Θ] [Fintype U] (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1)
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (p : Θ → PMF Bool) (V : Θ → DiscreteChannel Bool U) :
    (∑ θ : Θ, w θ *
      channelMutualInfo (p θ) (channelComp (binarySymmetricChannel (1 / 4) h0 h1) (V θ))) ≤
      (1 / 4 : ℝ) * ∑ θ : Θ, w θ *
        channelMutualInfo
          (channelOutputPMF (p θ) (binarySymmetricChannel (1 / 4) h0 h1)) (V θ) :=
  InformationTheory.sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le
    h0 h1 w hw p V

/-- Upper bound $\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta); U) \le (1 - 2\delta)^2$ on any
finite auxiliary alphabet `U`. -/
theorem postSDPICoeff_binarySymmetricChannel_le
    {U : Type*} [Fintype U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    postSDPICoeff (binarySymmetricChannel δ hδ0 hδ1) U ≤ (1 - 2 * δ) ^ 2 :=
  InformationTheory.postSDPICoeff_binarySymmetricChannel_le δ hδ0 hδ1

/-- **Exact fixed-alphabet post-processing contraction coefficient of $\mathrm{BSC}(\delta)$**
(Theorem 3): $\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta); U) =
(1 - 2\delta)^2$ on every finite nontrivial auxiliary alphabet `U`. -/
theorem postSDPICoeff_binarySymmetricChannel
    {U : Type*} [Fintype U] [Nontrivial U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    postSDPICoeff (binarySymmetricChannel δ hδ0 hδ1) U = (1 - 2 * δ) ^ 2 :=
  InformationTheory.postSDPICoeff_binarySymmetricChannel δ hδ0 hδ1

/-- **Exact alphabet-independent post-processing contraction coefficient of $\mathrm{BSC}(\delta)$**
(Theorem 3): $\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta)) =
(1 - 2\delta)^2$. -/
theorem postSDPICoeffSup_binarySymmetricChannel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    postSDPICoeffSup (binarySymmetricChannel δ hδ0 hδ1) = (1 - 2 * δ) ^ 2 :=
  InformationTheory.postSDPICoeffSup_binarySymmetricChannel δ hδ0 hδ1

/-- **Fixed-alphabet post-processing contraction coefficient of $\mathrm{BSC}(1/4)$**:
$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(1/4); U) = 1/4$ on any finite nontrivial auxiliary alphabet
`U`. -/
theorem postSDPICoeff_binarySymmetricChannel_quarter
    {U : Type*} [Fintype U] [Nontrivial U] (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    postSDPICoeff (binarySymmetricChannel (1 / 4) h0 h1) U = 1 / 4 :=
  InformationTheory.postSDPICoeff_binarySymmetricChannel_quarter h0 h1

/-- **Alphabet-independent post-processing contraction coefficient of $\mathrm{BSC}(1/4)$**:
$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(1/4)) = 1/4$. -/
theorem postSDPICoeffSup_binarySymmetricChannel_quarter
    (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    postSDPICoeffSup (binarySymmetricChannel (1 / 4) h0 h1) = 1 / 4 :=
  InformationTheory.postSDPICoeffSup_binarySymmetricChannel_quarter h0 h1

end PostSDPITheorem

end Papers.arxiv_2609_18727

end
