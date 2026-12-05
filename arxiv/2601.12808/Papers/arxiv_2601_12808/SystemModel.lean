module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Guo Lu, Li Song,
   Feng Yang, Meixia Tao, Wenjun Zhang, "Joint Source-Channel-Generation Coding: From
   Distortion-oriented Reconstruction to Semantic-consistent Generation", arXiv:2601.12808 (v1),
   https://arxiv.org/abs/2601.12808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# System Model and Perceptually Constrained Mutual-Information Formulation for JSCGC

Formalizes Section II (`\label{CMC}`, `\label{training_objective}`, Remark 1) and the opening of
Section III.A of Wu et al., *Joint Source-Channel-Generation Coding: From Distortion-oriented
Reconstruction to Semantic-consistent Generation* (`arXiv:2601.12808v1`), under standard Lean
axioms:

1. **Communication Markov chain and data processing** (`\label{CMC}`): channel bandwidth ratio
   `channelBandwidthRatio`, general stochastic mutual-information DPI along
   $\mathbf{X} \to \mathbf{Y} \to \hat{\mathbf{Y}} \to \hat{\mathbf{X}}$ via both
   `condMutualInfoRV = 0` and `CondIndepFun`, discrete stochastic conditional-entropy DPI via
   `condMutualInfoRVReal = 0`, and deterministic-stage corollaries.
2. **Discrete base-2 and continuous-density fixed-source equivalence**: `shannonEntropyBits`,
   `condEntropyBits`, `mutualInfoBits` with stochastic Markov DPI in bits, together with
   continuous-density `densityCondEntropyBits` and `densityMutualInfoBits` proving fixed-source
   equivalence between maximizing mutual information and minimizing conditional entropy.
3. **Perceptually constrained JSCGC optimization problem** (`\label{training_objective}`,
   Remark 1): `generatedLaw`, `perceptualFeasibleSet`, `IsJSCGCOptimal`, and
   `IsCondEntropyOptimal` coupled directly to a stochastic Markov kernel generator
   `G : Θ → Kernel β α` and received signal `YHat : Φ → Ω → β`, with equivalence
   `isJSCGCOptimal_iff_isCondEntropyOptimal` and intended-domain witness
   `exists_perceptually_constrained_jscgc_optimal`.

## Source correspondence

- `JSCGC-arxiv.tex`, Section II, lines 64–72 (`\label{CMC}`):
  `channelBandwidthRatio`, `channelBandwidthRatio_pos`, `channelBandwidthRatio_lt_one`,
  stochastic Markov-chain DPI theorems (`*_of_condMutualInfoRV_eq_zero`, `*_of_condIndepFun`,
  `*_of_condMutualInfoRVReal_eq_zero`), and deterministic-stage corollaries
  (`mutualInfoRV_received_le_encoded`, `mutualInfoRV_generated_le_received`,
  `mutualInfoRV_chain_le`).
- `JSCGC-arxiv.tex`, Section II, lines 76–87
  (`\label{training_objective}`, Remark 1) and Section III.A, line 94:
  base-2 entropy/MI API, `densityCondEntropyBits`, `densityMutualInfoBits`,
  `densityMutualInfoBits_le_iff_condDensityDiffEntropy_le`, `generatedLaw`,
  `perceptualFeasibleSet`, `IsJSCGCOptimal`, `IsCondEntropyOptimal`,
  `isJSCGCOptimal_iff_isCondEntropyOptimal`, `exists_perceptually_constrained_jscgc_optimal`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2601_12808

/-! ### 1. Channel bandwidth ratio and stochastic communication Markov chain -/

section CommunicationChain

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- Channel bandwidth ratio $\mathrm{CBR} = l / m$ for $\mathbf{x} \in \mathbb{R}^m$ and
$\mathbf{y} \in \mathbb{C}^l$. -/
def channelBandwidthRatio (m l : ℕ) : ℝ := (l : ℝ) / (m : ℝ)

/-- Definitional unfolding of `channelBandwidthRatio`. -/
lemma channelBandwidthRatio_def (m l : ℕ) :
    channelBandwidthRatio m l = (l : ℝ) / (m : ℝ) := by rfl

/-- For $0 < m$ and $0 < l$, the channel bandwidth ratio is strictly positive. -/
theorem channelBandwidthRatio_pos {m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    0 < channelBandwidthRatio m l := by
  rw [channelBandwidthRatio_def]
  exact div_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr hm)

/-- Under compression $l < m$, the channel bandwidth ratio satisfies $\mathrm{CBR} = l / m < 1$. -/
theorem channelBandwidthRatio_lt_one {m l : ℕ} (hlm : l < m) :
    channelBandwidthRatio m l < 1 := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlm)
  rw [channelBandwidthRatio_def, div_lt_one hm]
  exact Nat.cast_lt.mpr hlm

/-- **Stochastic channel DPI** (`condMutualInfoRV = 0` form): if
$I_P(\mathbf{X}; \hat{\mathbf{Y}} \mid \mathbf{Y}) = 0$, then
$I_P(\mathbf{X}; \hat{\mathbf{Y}}) \le I_P(\mathbf{X}; \mathbf{Y})$. -/
theorem mutualInfoRV_received_le_encoded_of_condMutualInfoRV_eq_zero
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYHat : AEMeasurable YHat P)
    (hmarkov : condMutualInfoRV X YHat Y P = 0) :
    mutualInfoRV X YHat P ≤ mutualInfoRV X Y P := by
  have h := mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hY hX hYHat hmarkov
  rwa [mutualInfoRV_comm hYHat hX, mutualInfoRV_comm hY hX] at h

/-- **Stochastic generator DPI** (`condMutualInfoRV = 0` form): if
$I_P(\mathbf{X}; \hat{\mathbf{X}} \mid \hat{\mathbf{Y}}) = 0$, then
$I_P(\mathbf{X}; \hat{\mathbf{X}}) \le I_P(\mathbf{X}; \hat{\mathbf{Y}})$. -/
theorem mutualInfoRV_generated_le_received_of_condMutualInfoRV_eq_zero
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {YHat : Ω → γ} {XHat : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hYHat : AEMeasurable YHat P) (hXHat : AEMeasurable XHat P)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) :
    mutualInfoRV X XHat P ≤ mutualInfoRV X YHat P :=
  mutualInfoRV_received_le_encoded_of_condMutualInfoRV_eq_zero hX hYHat hXHat hmarkov

/-- **Full stochastic communication-chain DPI** (`condMutualInfoRV = 0` form, `\label{CMC}`):
across any stochastic Markov chain $\mathbf{X} \to \mathbf{Y} \to \hat{\mathbf{Y}} \to
\hat{\mathbf{X}}$ with $I_P(\mathbf{X}; \hat{\mathbf{Y}} \mid \mathbf{Y}) = 0$ and
$I_P(\mathbf{X}; \hat{\mathbf{X}} \mid \hat{\mathbf{Y}}) = 0$,
$I_P(\mathbf{X}; \hat{\mathbf{X}}) \le I_P(\mathbf{X}; \hat{\mathbf{Y}}) \le
I_P(\mathbf{X}; \mathbf{Y}) \le I_P(\mathbf{X}; \mathbf{X})$. -/
theorem mutualInfoRV_chain_le_of_condMutualInfoRV_eq_zero
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {XHat : Ω → δ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hYHat : AEMeasurable YHat P) (hXHat : AEMeasurable XHat P)
    (hchan : condMutualInfoRV X YHat Y P = 0)
    (hgen : condMutualInfoRV X XHat YHat P = 0) :
    mutualInfoRV X XHat P ≤ mutualInfoRV X YHat P ∧
      mutualInfoRV X YHat P ≤ mutualInfoRV X Y P ∧
      mutualInfoRV X Y P ≤ mutualInfoRV X X P := by
  have hself : mutualInfoRV Y (id ∘ X) P ≤ mutualInfoRV X (id ∘ X) P :=
    mutualInfoRV_comp_left_le_self hX measurable_id hY
  have hid : (id ∘ X : Ω → α) = X := rfl
  rw [hid, mutualInfoRV_comm hY hX] at hself
  exact ⟨mutualInfoRV_generated_le_received_of_condMutualInfoRV_eq_zero hX hYHat hXHat hgen,
    mutualInfoRV_received_le_encoded_of_condMutualInfoRV_eq_zero hX hY hYHat hchan, hself⟩

/-- **Stochastic channel DPI** (`CondIndepFun` form): if
$\mathbf{X} \perp\!\!\!\perp_P \hat{\mathbf{Y}} \mid \mathbf{Y}$, then
$I_P(\mathbf{X}; \hat{\mathbf{Y}}) \le I_P(\mathbf{X}; \mathbf{Y})$. -/
theorem mutualInfoRV_received_le_encoded_of_condIndepFun
    [StandardBorelSpace Ω] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hYHat : Measurable YHat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap Y inferInstance) hY.comap_le X YHat P) :
    mutualInfoRV X YHat P ≤ mutualInfoRV X Y P :=
  mutualInfoRV_received_le_encoded_of_condMutualInfoRV_eq_zero
    hX.aemeasurable hY.aemeasurable hYHat.aemeasurable
    (condMutualInfoRV_eq_zero_of_condIndepFun hY hX hYHat hmarkov)

/-- **Stochastic generator DPI** (`CondIndepFun` form): if
$\mathbf{X} \perp\!\!\!\perp_P \hat{\mathbf{X}} \mid \hat{\mathbf{Y}}$, then
$I_P(\mathbf{X}; \hat{\mathbf{X}}) \le I_P(\mathbf{X}; \hat{\mathbf{Y}})$. -/
theorem mutualInfoRV_generated_le_received_of_condIndepFun
    [StandardBorelSpace Ω] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {YHat : Ω → γ} {XHat : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hYHat : Measurable YHat) (hXHat : Measurable XHat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap YHat inferInstance) hYHat.comap_le X XHat P) :
    mutualInfoRV X XHat P ≤ mutualInfoRV X YHat P :=
  mutualInfoRV_received_le_encoded_of_condIndepFun hX hYHat hXHat hmarkov

/-- **Full stochastic communication-chain DPI** (`CondIndepFun` form, `\label{CMC}`):
for a general stochastic Markov chain $\mathbf{X} \to \mathbf{Y} \to \hat{\mathbf{Y}} \to
\hat{\mathbf{X}}$ with $\mathbf{X} \perp\!\!\!\perp_P \hat{\mathbf{Y}} \mid \mathbf{Y}$ and
$\mathbf{X} \perp\!\!\!\perp_P \hat{\mathbf{X}} \mid \hat{\mathbf{Y}}$,
$I_P(\mathbf{X}; \hat{\mathbf{X}}) \le I_P(\mathbf{X}; \hat{\mathbf{Y}}) \le
I_P(\mathbf{X}; \mathbf{Y}) \le I_P(\mathbf{X}; \mathbf{X})$. -/
theorem mutualInfoRV_chain_le_of_condIndepFun
    [StandardBorelSpace Ω] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {XHat : Ω → δ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hYHat : Measurable YHat) (hXHat : Measurable XHat)
    (hchan : CondIndepFun (MeasurableSpace.comap Y inferInstance) hY.comap_le X YHat P)
    (hgen : CondIndepFun (MeasurableSpace.comap YHat inferInstance) hYHat.comap_le X XHat P) :
    mutualInfoRV X XHat P ≤ mutualInfoRV X YHat P ∧
      mutualInfoRV X YHat P ≤ mutualInfoRV X Y P ∧
      mutualInfoRV X Y P ≤ mutualInfoRV X X P :=
  mutualInfoRV_chain_le_of_condMutualInfoRV_eq_zero
    hX.aemeasurable hY.aemeasurable hYHat.aemeasurable hXHat.aemeasurable
    (condMutualInfoRV_eq_zero_of_condIndepFun hY hX hYHat hchan)
    (condMutualInfoRV_eq_zero_of_condIndepFun hYHat hX hXHat hgen)

/-- **Deterministic channel transition DPI**: specialization to $\hat{\mathbf{Y}} = W(\mathbf{Y})$,
giving $I_P(\mathbf{X}; W(\mathbf{Y})) \le I_P(\mathbf{X}; \mathbf{Y})$. -/
theorem mutualInfoRV_received_le_encoded {X : Ω → α} {Y : Ω → β} {W : β → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hW : Measurable W) :
    mutualInfoRV X (W ∘ Y) P ≤ mutualInfoRV X Y P := by
  simpa only [Function.id_comp] using mutualInfoRV_comp_le hX hY measurable_id hW

/-- **Deterministic generative decoding DPI**: specialization to
$\hat{\mathbf{X}} = G_\theta(\hat{\mathbf{Y}})$, giving
$I_P(\mathbf{X}; G_\theta(\hat{\mathbf{Y}})) \le I_P(\mathbf{X}; \hat{\mathbf{Y}})$. -/
theorem mutualInfoRV_generated_le_received {X : Ω → α} {YHat : Ω → γ} {G : γ → δ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hYHat : AEMeasurable YHat P) (hG : Measurable G) :
    mutualInfoRV X (G ∘ YHat) P ≤ mutualInfoRV X YHat P := by
  simpa only [Function.id_comp] using mutualInfoRV_comp_le hX hYHat measurable_id hG

/-- **Deterministic communication-chain DPI**: specialization across four deterministic stages
$\mathbf{X} \to E_\phi(\mathbf{X}) \to W(E_\phi(\mathbf{X})) \to
G_\theta(W(E_\phi(\mathbf{X})))$. -/
theorem mutualInfoRV_chain_le {X : Ω → α} {E : α → β} {W : β → γ} {G : γ → δ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hE : Measurable E) (hW : Measurable W) (hG : Measurable G) :
    mutualInfoRV X (G ∘ W ∘ E ∘ X) P ≤ mutualInfoRV X (W ∘ E ∘ X) P ∧
      mutualInfoRV X (W ∘ E ∘ X) P ≤ mutualInfoRV X (E ∘ X) P ∧
      mutualInfoRV X (E ∘ X) P ≤ mutualInfoRV X X P := by
  have hEX : AEMeasurable (E ∘ X) P := hE.comp_aemeasurable hX
  have hWEX : AEMeasurable (W ∘ E ∘ X) P := hW.comp_aemeasurable hEX
  exact ⟨mutualInfoRV_generated_le_received hX hWEX hG,
    mutualInfoRV_received_le_encoded hX hEX hW,
    mutualInfoRV_received_le_encoded hX hX hE⟩

end CommunicationChain

section DiscreteCommunicationChain

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [MeasurableSpace δ] [MeasurableSingletonClass δ]

/-- **Discrete stochastic channel conditional-entropy DPI**: if
$I_{P,\mathbb{R}}(\mathbf{X}; \hat{\mathbf{Y}} \mid \mathbf{Y}) = 0$, then
$H_{P,\mathbb{R}}(\mathbf{X} \mid \mathbf{Y}) \le
H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{Y}})$. -/
theorem condEntropyRVReal_encoded_le_received_of_condMutualInfoRVReal_eq_zero
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYHat : AEMeasurable YHat P)
    (hmarkov : condMutualInfoRVReal X YHat Y P = 0) :
    condEntropyRVReal X Y P ≤ condEntropyRVReal X YHat P := by
  have hsub := condMutualInfoRVReal_eq_cond_sub hX hYHat hY
  have hdrop : condEntropyRVReal X (fun ω ↦ (YHat ω, Y ω)) P ≤
      condEntropyRVReal X (Prod.fst ∘ fun ω ↦ (YHat ω, Y ω)) P :=
    condEntropyRVReal_le_comp_right hX (hYHat.prodMk hY) measurable_fst
  change condEntropyRVReal X (fun ω ↦ (YHat ω, Y ω)) P ≤ condEntropyRVReal X YHat P at hdrop
  linarith

/-- **Discrete stochastic generator conditional-entropy DPI**: if
$I_{P,\mathbb{R}}(\mathbf{X}; \hat{\mathbf{X}} \mid \hat{\mathbf{Y}}) = 0$, then
$H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{Y}}) \le
H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{X}})$. -/
theorem condEntropyRVReal_received_le_generated_of_condMutualInfoRVReal_eq_zero
    {X : Ω → α} {YHat : Ω → γ} {XHat : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hYHat : AEMeasurable YHat P) (hXHat : AEMeasurable XHat P)
    (hmarkov : condMutualInfoRVReal X XHat YHat P = 0) :
    condEntropyRVReal X YHat P ≤ condEntropyRVReal X XHat P :=
  condEntropyRVReal_encoded_le_received_of_condMutualInfoRVReal_eq_zero hX hYHat hXHat hmarkov

/-- **Full discrete stochastic conditional-entropy chain DPI**: along
$\mathbf{X} \to \mathbf{Y} \to \hat{\mathbf{Y}} \to \hat{\mathbf{X}}$ with
$I_{P,\mathbb{R}}(\mathbf{X}; \hat{\mathbf{Y}} \mid \mathbf{Y}) = 0$ and
$I_{P,\mathbb{R}}(\mathbf{X}; \hat{\mathbf{X}} \mid \hat{\mathbf{Y}}) = 0$,
$H_{P,\mathbb{R}}(\mathbf{X} \mid \mathbf{Y}) \le
H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{Y}}) \le
H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{X}})$. -/
theorem condEntropyRVReal_chain_le_of_condMutualInfoRVReal_eq_zero
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {XHat : Ω → δ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hYHat : AEMeasurable YHat P) (hXHat : AEMeasurable XHat P)
    (hchan : condMutualInfoRVReal X YHat Y P = 0)
    (hgen : condMutualInfoRVReal X XHat YHat P = 0) :
    condEntropyRVReal X Y P ≤ condEntropyRVReal X YHat P ∧
      condEntropyRVReal X YHat P ≤ condEntropyRVReal X XHat P :=
  ⟨condEntropyRVReal_encoded_le_received_of_condMutualInfoRVReal_eq_zero hX hY hYHat hchan,
    condEntropyRVReal_received_le_generated_of_condMutualInfoRVReal_eq_zero hX hYHat hXHat hgen⟩

/-- **Deterministic channel conditional-entropy growth**:
$H_{P,\mathbb{R}}(\mathbf{X} \mid \mathbf{Y}) \le
H_{P,\mathbb{R}}(\mathbf{X} \mid W(\mathbf{Y}))$. -/
theorem condEntropyRVReal_encoded_le_received {X : Ω → α} {Y : Ω → β} {W : β → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hW : Measurable W) :
    condEntropyRVReal X Y P ≤ condEntropyRVReal X (W ∘ Y) P :=
  condEntropyRVReal_le_comp_right hX hY hW

/-- **Deterministic generator conditional-entropy growth**:
$H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{Y}}) \le
H_{P,\mathbb{R}}(\mathbf{X} \mid G_\theta(\hat{\mathbf{Y}}))$. -/
theorem condEntropyRVReal_received_le_generated {X : Ω → α} {YHat : Ω → γ} {G : γ → δ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hYHat : AEMeasurable YHat P) (hG : Measurable G) :
    condEntropyRVReal X YHat P ≤ condEntropyRVReal X (G ∘ YHat) P :=
  condEntropyRVReal_le_comp_right hX hYHat hG

end DiscreteCommunicationChain

/-! ### 2. Base-2 discrete entropy, mutual information, and continuous density equivalence -/

section BaseTwoDefinitions

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

/-- Base-2 discrete Shannon entropy $H_2(\mathbf{X}) = H_{P,\mathbb{R}}(\mathbf{X}) / \log 2$. -/
def shannonEntropyBits [Fintype α] [MeasurableSpace α] (X : Ω → α) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal X P / Real.log 2

/-- Definitional unfolding of `shannonEntropyBits`. -/
lemma shannonEntropyBits_def [Fintype α] [MeasurableSpace α] (X : Ω → α) (P : Measure Ω) :
    shannonEntropyBits X P = shannonEntropyRVReal X P / Real.log 2 := by rfl

/-- Base-2 conditional Shannon entropy
$H_2(\mathbf{X} \mid \hat{\mathbf{Y}}) = H_{P,\mathbb{R}}(\mathbf{X} \mid \hat{\mathbf{Y}}) /
\log 2$. -/
def condEntropyBits [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (YHat : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyRVReal X YHat P / Real.log 2

/-- Definitional unfolding of `condEntropyBits`. -/
lemma condEntropyBits_def [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (YHat : Ω → β) (P : Measure Ω) :
    condEntropyBits X YHat P = condEntropyRVReal X YHat P / Real.log 2 := by rfl

/-- Base-2 mutual information
$I_2(\mathbf{X}; \hat{\mathbf{Y}}) = (I_P(\mathbf{X}; \hat{\mathbf{Y}})).\mathrm{toReal} /
\log 2$. -/
def mutualInfoBits [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (YHat : Ω → β) (P : Measure Ω) : ℝ :=
  (mutualInfoRV X YHat P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (YHat : Ω → β) (P : Measure Ω) :
    mutualInfoBits X YHat P = (mutualInfoRV X YHat P).toReal / Real.log 2 := by rfl

/-- Base-2 mutual information is always nonnegative. -/
theorem mutualInfoBits_nonneg [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (YHat : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoBits X YHat P := by
  rw [mutualInfoBits_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- Base-2 Shannon entropy of a random variable under a probability measure is nonnegative. -/
theorem shannonEntropyBits_nonneg [Fintype α] [MeasurableSpace α]
    {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    0 ≤ shannonEntropyBits X P := by
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]⟩
  rw [shannonEntropyBits_def, shannonEntropyRVReal_def]
  exact div_nonneg (shannonEntropyReal_nonneg (P.map X)) (Real.log_pos (by norm_num)).le

/-- **Stochastic Markov DPI in bits** (`condMutualInfoRV = 0` form): when
$I_P(\mathbf{X}; \hat{\mathbf{Y}} \mid \mathbf{Y}) = 0$ and $I_P(\mathbf{X}; \mathbf{Y}) < \infty$,
$I_2(\mathbf{X}; \hat{\mathbf{Y}}) \le I_2(\mathbf{X}; \mathbf{Y})$. -/
theorem mutualInfoBits_le_of_condMutualInfoRV_eq_zero
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYHat : AEMeasurable YHat P)
    (hmarkov : condMutualInfoRV X YHat Y P = 0) (hfin : mutualInfoRV X Y P ≠ ⊤) :
    mutualInfoBits X YHat P ≤ mutualInfoBits X Y P := by
  rw [mutualInfoBits_def, mutualInfoBits_def]
  have hle := mutualInfoRV_received_le_encoded_of_condMutualInfoRV_eq_zero hX hY hYHat hmarkov
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hle) (Real.log_pos (by norm_num)).le

/-- **Stochastic Markov DPI in bits** (`CondIndepFun` form): when
$\mathbf{X} \perp\!\!\!\perp_P \hat{\mathbf{Y}} \mid \mathbf{Y}$ and
$I_P(\mathbf{X}; \mathbf{Y}) < \infty$,
$I_2(\mathbf{X}; \hat{\mathbf{Y}}) \le I_2(\mathbf{X}; \mathbf{Y})$. -/
theorem mutualInfoBits_le_of_condIndepFun
    [StandardBorelSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {YHat : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hYHat : Measurable YHat)
    (hmarkov : CondIndepFun (MeasurableSpace.comap Y inferInstance) hY.comap_le X YHat P)
    (hfin : mutualInfoRV X Y P ≠ ⊤) :
    mutualInfoBits X YHat P ≤ mutualInfoBits X Y P :=
  mutualInfoBits_le_of_condMutualInfoRV_eq_zero
    hX.aemeasurable hY.aemeasurable hYHat.aemeasurable
    (condMutualInfoRV_eq_zero_of_condIndepFun hY hX hYHat hmarkov) hfin

end BaseTwoDefinitions

section BaseTwoProperties

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Base-2 conditional Shannon entropy under a probability measure is nonnegative. -/
theorem condEntropyBits_nonneg (X : Ω → α) (YHat : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ condEntropyBits X YHat P := by
  rw [condEntropyBits_def]
  exact div_nonneg (condEntropyRVReal_nonneg X YHat P) (Real.log_pos (by norm_num)).le

/-- If $\mathbf{X}$ is uniformly distributed on finite $\alpha$, then
$H_2(\mathbf{X}) = \log_2 |\alpha|$. -/
theorem shannonEntropyBits_eq_logb_card {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hunif : ∀ x : α, (P.map X) {x} = (Fintype.card α : ℝ≥0∞)⁻¹) :
    shannonEntropyBits X P = Real.logb 2 (Fintype.card α) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]⟩
  rw [shannonEntropyBits_def, shannonEntropyRVReal_def,
    (shannonEntropyReal_eq_log_card_iff (P.map X)).mpr hunif, Real.logb]

/-- **Entropy-reduction decomposition**:
$I_2(\mathbf{X}; \hat{\mathbf{Y}}) = H_2(\mathbf{X}) - H_2(\mathbf{X} \mid \hat{\mathbf{Y}})$. -/
theorem mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits {X : Ω → α} {YHat : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hYHat : AEMeasurable YHat P) :
    mutualInfoBits X YHat P = shannonEntropyBits X P - condEntropyBits X YHat P := by
  rw [mutualInfoBits_def, shannonEntropyBits_def, condEntropyBits_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hYHat, sub_div]

/-- **Fixed-source equivalence**: for fixed $\mathbf{X}$,
$I_2(\mathbf{X}; \hat{\mathbf{Y}}_1) \le I_2(\mathbf{X}; \hat{\mathbf{Y}}_2) \iff
H_2(\mathbf{X} \mid \hat{\mathbf{Y}}_2) \le H_2(\mathbf{X} \mid \hat{\mathbf{Y}}_1)$. -/
theorem mutualInfoBits_le_iff_condEntropyBits_le {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    {X : Ω → α} {YHat₁ : Ω → β₁} {YHat₂ : Ω → β₂} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY₁ : AEMeasurable YHat₁ P) (hY₂ : AEMeasurable YHat₂ P) :
    mutualInfoBits X YHat₁ P ≤ mutualInfoBits X YHat₂ P ↔
      condEntropyBits X YHat₂ P ≤ condEntropyBits X YHat₁ P := by
  rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hX hY₁,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hX hY₂]
  constructor <;> intro h <;> linarith

/-- **Strict fixed-source equivalence**: for fixed $\mathbf{X}$,
$I_2(\mathbf{X}; \hat{\mathbf{Y}}_1) < I_2(\mathbf{X}; \hat{\mathbf{Y}}_2) \iff
H_2(\mathbf{X} \mid \hat{\mathbf{Y}}_2) < H_2(\mathbf{X} \mid \hat{\mathbf{Y}}_1)$. -/
theorem mutualInfoBits_lt_iff_condEntropyBits_lt {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    {X : Ω → α} {YHat₁ : Ω → β₁} {YHat₂ : Ω → β₂} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY₁ : AEMeasurable YHat₁ P) (hY₂ : AEMeasurable YHat₂ P) :
    mutualInfoBits X YHat₁ P < mutualInfoBits X YHat₂ P ↔
      condEntropyBits X YHat₂ P < condEntropyBits X YHat₁ P := by
  rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hX hY₁,
    mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hX hY₂]
  constructor <;> intro h <;> linarith

end BaseTwoProperties

section ContinuousDensityEquivalence

/-- Base-2 conditional differential entropy
$h_2(\mathbf{X} \mid \hat{\mathbf{Y}}) = h(\mathbf{X} \mid \hat{\mathbf{Y}}) / \log 2$. -/
def densityCondEntropyBits {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (mY : Measure Y) (mX : Measure X) (p : Y × X → ℝ) : ℝ :=
  condDensityDiffEntropy mY mX p / Real.log 2

/-- Definitional unfolding of `densityCondEntropyBits`. -/
lemma densityCondEntropyBits_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (mY : Measure Y) (mX : Measure X) (p : Y × X → ℝ) :
    densityCondEntropyBits mY mX p = condDensityDiffEntropy mY mX p / Real.log 2 := by rfl

/-- Base-2 continuous mutual information of a joint density $p(\hat{y}, x)$ on $Y \times X$:
$\frac{1}{\log 2}\iint p(\hat{y}, x)
\log \frac{p(\hat{y}, x)}{p(\hat{y}) p(x)}\, d(m_Y \otimes m_X)$. -/
def densityMutualInfoBits {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (mY : Measure Y) (mX : Measure X) (p : Y × X → ℝ) : ℝ :=
  (∫ z, p z * Real.log (p z / (marginalFstDensity mX p z.1 *
    marginalSndDensity mY p z.2)) ∂(mY.prod mX)) / Real.log 2

/-- Definitional unfolding of `densityMutualInfoBits`. -/
lemma densityMutualInfoBits_def {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (mY : Measure Y) (mX : Measure X) (p : Y × X → ℝ) :
    densityMutualInfoBits mY mX p =
      (∫ z, p z * Real.log (p z / (marginalFstDensity mX p z.1 *
        marginalSndDensity mY p z.2)) ∂(mY.prod mX)) / Real.log 2 := by rfl

/-- **Continuous differential-entropy decomposition of mutual information**:
$I_2(\mathbf{X}; \hat{\mathbf{Y}}) = h_2(\mathbf{X}) - h_2(\mathbf{X} \mid \hat{\mathbf{Y}})$. -/
theorem densityMutualInfoBits_eq_diffEntropy_sub_condEntropy
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {mY : Measure Y} {mX : Measure X} [SigmaFinite mY] [SigmaFinite mX] {p : Y × X → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_one : ∫ z, p z ∂(mY.prod mX) = 1)
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mY.prod mX))
    (hp1_log : Integrable (fun y ↦ marginalFstDensity mX p y *
      Real.log (marginalFstDensity mX p y)) mY)
    (hp2_log : Integrable (fun x ↦ marginalSndDensity mY p x *
      Real.log (marginalSndDensity mY p x)) mX) :
    densityMutualInfoBits mY mX p =
      PaperLib.InformationTheory.densityDiffEntropy mX (marginalSndDensity mY p) / Real.log 2 -
        densityCondEntropyBits mY mX p := by
  rw [densityMutualInfoBits_def, densityCondEntropyBits_def,
    ← mutualInfo_density_eq_integral hp_nonneg hp_one hp_log hp1_log hp2_log, sub_div]

/-- **Continuous fixed-source equivalence** (Section III.A): for two joint densities $p_1, p_2$
sharing the same source marginal density `marginalSndDensity mY₁ p₁ = marginalSndDensity mY₂ p₂`,
maximizing `densityMutualInfoBits` is equivalent to minimizing `condDensityDiffEntropy`. -/
theorem densityMutualInfoBits_le_iff_condDensityDiffEntropy_le
    {Y₁ Y₂ X : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace X]
    {mY₁ : Measure Y₁} {mY₂ : Measure Y₂} {mX : Measure X}
    [SigmaFinite mY₁] [SigmaFinite mY₂] [SigmaFinite mX]
    {p₁ : Y₁ × X → ℝ} {p₂ : Y₂ × X → ℝ}
    (hp₁_nonneg : ∀ z, 0 ≤ p₁ z) (hp₁_one : ∫ z, p₁ z ∂(mY₁.prod mX) = 1)
    (hp₁_log : Integrable (fun z ↦ p₁ z * Real.log (p₁ z)) (mY₁.prod mX))
    (hp₁_fst : Integrable (fun y ↦ marginalFstDensity mX p₁ y *
      Real.log (marginalFstDensity mX p₁ y)) mY₁)
    (hp₁_snd : Integrable (fun x ↦ marginalSndDensity mY₁ p₁ x *
      Real.log (marginalSndDensity mY₁ p₁ x)) mX)
    (hp₂_nonneg : ∀ z, 0 ≤ p₂ z) (hp₂_one : ∫ z, p₂ z ∂(mY₂.prod mX) = 1)
    (hp₂_log : Integrable (fun z ↦ p₂ z * Real.log (p₂ z)) (mY₂.prod mX))
    (hp₂_fst : Integrable (fun y ↦ marginalFstDensity mX p₂ y *
      Real.log (marginalFstDensity mX p₂ y)) mY₂)
    (hp₂_snd : Integrable (fun x ↦ marginalSndDensity mY₂ p₂ x *
      Real.log (marginalSndDensity mY₂ p₂ x)) mX)
    (hmarg : marginalSndDensity mY₁ p₁ = marginalSndDensity mY₂ p₂) :
    densityMutualInfoBits mY₁ mX p₁ ≤ densityMutualInfoBits mY₂ mX p₂ ↔
      condDensityDiffEntropy mY₂ mX p₂ ≤ condDensityDiffEntropy mY₁ mX p₁ := by
  rw [densityMutualInfoBits_eq_diffEntropy_sub_condEntropy hp₁_nonneg hp₁_one hp₁_log hp₁_fst
      hp₁_snd,
    densityMutualInfoBits_eq_diffEntropy_sub_condEntropy hp₂_nonneg hp₂_one hp₂_log hp₂_fst
      hp₂_snd,
    hmarg, densityCondEntropyBits_def, densityCondEntropyBits_def,
    sub_le_sub_iff_left, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]

end ContinuousDensityEquivalence

/-! ### 3. Perceptually constrained JSCGC optimization problem -/

section PerceptualOptimization

variable {Θ Φ Ω α β : Type*} [MeasurableSpace Ω]

/-- The **generated output distribution** $p(G_\theta(\hat{\mathbf{Y}}_\phi)) =
(G_\theta) \circ_m (P.\mathrm{map}\;\hat{\mathbf{Y}}_\phi)$ produced by feeding the received
signal $\hat{\mathbf{Y}}_\phi$ into the stochastic generator Markov kernel $G_\theta$. -/
def generatedLaw [MeasurableSpace α] [MeasurableSpace β]
    (G : Θ → Kernel β α) (YHat : Φ → Ω → β) (P : Measure Ω) (θ : Θ) (ϕ : Φ) : Measure α :=
  (G θ) ∘ₘ (P.map (YHat ϕ))

/-- Definitional unfolding of `generatedLaw`. -/
lemma generatedLaw_def [MeasurableSpace α] [MeasurableSpace β]
    (G : Θ → Kernel β α) (YHat : Φ → Ω → β) (P : Measure Ω) (θ : Θ) (ϕ : Φ) :
    generatedLaw G YHat P θ ϕ = (G θ) ∘ₘ (P.map (YHat ϕ)) := by rfl

/-- When $P$ is a probability measure and $G_\theta$ is a Markov kernel, `generatedLaw` is a
probability measure. -/
theorem isProbabilityMeasure_generatedLaw [MeasurableSpace α] [MeasurableSpace β]
    (G : Θ → Kernel β α) [∀ θ, IsMarkovKernel (G θ)]
    (YHat : Φ → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Θ) (ϕ : Φ) (hYHat : AEMeasurable (YHat ϕ) P) :
    IsProbabilityMeasure (generatedLaw G YHat P θ ϕ) := by
  have _ : IsProbabilityMeasure (P.map (YHat ϕ)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hYHat MeasurableSet.univ]⟩
  rw [generatedLaw_def]
  infer_instance

/-- The **perceptually feasible parameter set** for `\label{training_objective}`:
pairs $(\theta, \phi) \in \Theta \times \Phi$ satisfying
$d_p(P.\mathrm{map}\;X, (G_\theta) \circ_m (P.\mathrm{map}\;\hat{Y}_\phi)) \le \zeta$. -/
def perceptualFeasibleSet [MeasurableSpace α] [MeasurableSpace β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) (ζ : ℝ) : Set (Θ × Φ) :=
  {p : Θ × Φ | d_p (P.map X) (generatedLaw G YHat P p.1 p.2) ≤ ζ}

/-- Membership characterization for `perceptualFeasibleSet`. -/
@[simp, grind =]
theorem mem_perceptualFeasibleSet_iff [MeasurableSpace α] [MeasurableSpace β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) (ζ : ℝ) (θ : Θ) (ϕ : Φ) :
    (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ ↔
      d_p (P.map X) (generatedLaw G YHat P θ ϕ) ≤ ζ := by rfl

/-- A parameter pair $(\theta^*, \phi^*)$ is **JSCGC-optimal** (`\label{training_objective}`) if
it is perceptually feasible and maximizes $I(\mathbf{X}; \hat{\mathbf{Y}}_\phi)$
(in $\mathbb{R}_{\ge 0}^\infty$) over `perceptualFeasibleSet`. -/
def IsJSCGCOptimal [MeasurableSpace α] [MeasurableSpace β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) (ζ : ℝ)
    (θ_opt : Θ) (ϕ_opt : Φ) : Prop :=
  (θ_opt, ϕ_opt) ∈ perceptualFeasibleSet d_p X YHat G P ζ ∧
    ∀ θ ϕ, (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ →
      mutualInfoRV X (YHat ϕ) P ≤ mutualInfoRV X (YHat ϕ_opt) P

/-- Definitional unfolding of `IsJSCGCOptimal`. -/
lemma isJSCGCOptimal_def [MeasurableSpace α] [MeasurableSpace β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) (ζ : ℝ)
    (θ_opt : Θ) (ϕ_opt : Φ) :
    IsJSCGCOptimal d_p X YHat G P ζ θ_opt ϕ_opt ↔
      (θ_opt, ϕ_opt) ∈ perceptualFeasibleSet d_p X YHat G P ζ ∧
        ∀ θ ϕ, (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ →
          mutualInfoRV X (YHat ϕ) P ≤ mutualInfoRV X (YHat ϕ_opt) P := by rfl

/-- A parameter pair $(\theta^*, \phi^*)$ is **conditional-entropy optimal** if it is perceptually
feasible and minimizes $H_2(\mathbf{X} \mid \hat{\mathbf{Y}}_\phi)$ over `perceptualFeasibleSet`.
-/
def IsCondEntropyOptimal [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) (ζ : ℝ)
    (θ_opt : Θ) (ϕ_opt : Φ) : Prop :=
  (θ_opt, ϕ_opt) ∈ perceptualFeasibleSet d_p X YHat G P ζ ∧
    ∀ θ ϕ, (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ →
      condEntropyBits X (YHat ϕ_opt) P ≤ condEntropyBits X (YHat ϕ) P

/-- Definitional unfolding of `IsCondEntropyOptimal`. -/
lemma isCondEntropyOptimal_def [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) (ζ : ℝ)
    (θ_opt : Θ) (ϕ_opt : Φ) :
    IsCondEntropyOptimal d_p X YHat G P ζ θ_opt ϕ_opt ↔
      (θ_opt, ϕ_opt) ∈ perceptualFeasibleSet d_p X YHat G P ζ ∧
        ∀ θ ϕ, (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ →
          condEntropyBits X (YHat ϕ_opt) P ≤ condEntropyBits X (YHat ϕ) P := by rfl

/-- **Equivalence of perceptually constrained MI maximization and conditional-entropy minimization**
(Section II `\label{training_objective}` and Section III.A): for a fixed source $\mathbf{X}$,
`IsJSCGCOptimal` holds if and only if `IsCondEntropyOptimal` holds. -/
theorem isJSCGCOptimal_iff_isCondEntropyOptimal
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (d_p : Measure α → Measure α → ℝ) (X : Ω → α) (YHat : Φ → Ω → β)
    (G : Θ → Kernel β α) (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℝ)
    (hX : AEMeasurable X P) (hYHat : ∀ ϕ, AEMeasurable (YHat ϕ) P)
    (θ_opt : Θ) (ϕ_opt : Φ) :
    IsJSCGCOptimal d_p X YHat G P ζ θ_opt ϕ_opt ↔
      IsCondEntropyOptimal d_p X YHat G P ζ θ_opt ϕ_opt := by
  rw [isJSCGCOptimal_def, isCondEntropyOptimal_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun θ ϕ ↦ imp_congr_right fun _ ↦ ?_
  rw [← ENNReal.toReal_le_toReal (mutualInfoRV_ne_top_of_fintype X (YHat ϕ) P)
      (mutualInfoRV_ne_top_of_fintype X (YHat ϕ_opt) P),
    ← div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
    ← mutualInfoBits_def, ← mutualInfoBits_def]
  exact mutualInfoBits_le_iff_condEntropyBits_le hX (hYHat ϕ) (hYHat ϕ_opt)

/-- **Intended-domain non-vacuity witness for perceptually constrained JSCGC optimization**: on
`Bool × Bool` with independent uniform measure $P = u \otimes u$, source $X(\omega) = \omega_1$,
received signals $\hat{Y}_{\mathrm{false}}(\omega) = \omega_2$ and
$\hat{Y}_{\mathrm{true}}(\omega) = \omega_1$, stochastic generator Markov kernels
$G_{\mathrm{true}} = \mathrm{Kernel.id}$ and a biased full-support constant Bernoulli kernel
$G_{\mathrm{false}}$, and $d_p(\mu, \nu) = (D_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal}$
with tolerance $\zeta = 0$: $(\mathrm{true}, \mathrm{true})$ is both `IsJSCGCOptimal` and
`IsCondEntropyOptimal`, $(\mathrm{true}, \mathrm{false})$ is perceptually feasible with strictly
smaller mutual information ($0 < 1$ bit), and $(\mathrm{false}, \mathrm{true})$ is perceptually
infeasible. -/
theorem exists_perceptually_constrained_jscgc_optimal :
    ∃ (P : Measure (Bool × Bool)) (X : Bool × Bool → Bool)
      (YHat : Bool → Bool × Bool → Bool)
      (G : Bool → Kernel Bool Bool)
      (d_p : Measure Bool → Measure Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ θ, IsMarkovKernel (G θ)) ∧
      IsJSCGCOptimal d_p X YHat G P 0 true true ∧
      IsCondEntropyOptimal d_p X YHat G P 0 true true ∧
      (true, false) ∈ perceptualFeasibleSet d_p X YHat G P 0 ∧
      (false, true) ∉ perceptualFeasibleSet d_p X YHat G P 0 ∧
      mutualInfoBits X (YHat false) P < mutualInfoBits X (YHat true) P := by
  let u : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let μb : Measure Bool :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false
  have hμb_prob : IsProbabilityMeasure μb := ⟨by
    simp only [μb, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  let P : Measure (Bool × Bool) := u.prod u
  let X : Bool × Bool → Bool := Prod.fst
  let YHat : Bool → Bool × Bool → Bool := fun ϕ ω ↦ if ϕ then ω.1 else ω.2
  let G : Bool → Kernel Bool Bool := fun θ ↦ if θ then Kernel.id else Kernel.const Bool μb
  let d_p : Measure Bool → Measure Bool → ℝ := fun μ ν ↦ (klDiv μ ν).toReal
  have hX_map : P.map X = u := Measure.fst_prod
  have hYHat_false_map : P.map (YHat false) = u := Measure.snd_prod
  have hYHat_meas : ∀ ϕ, Measurable (YHat ϕ) := fun _ ↦ Measurable.of_discrete
  have hG_markov : ∀ θ, IsMarkovKernel (G θ) := by
    intro θ; cases θ
    · change IsMarkovKernel (Kernel.const Bool μb); infer_instance
    · change IsMarkovKernel Kernel.id; infer_instance
  have hmi_false : mutualInfoBits X (YHat false) P = 0 := by
    rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits measurable_fst.aemeasurable
      (hYHat_meas false).aemeasurable, shannonEntropyBits_def, condEntropyBits_def]
    have hindep : IndepFun X (YHat false) P :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        (hYHat_meas false).aemeasurable).mpr
        (by rw [hX_map, hYHat_false_map]; exact Measure.map_id)
    rw [(condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
      (hYHat_meas false).aemeasurable).mpr hindep, sub_self]
  have hmi_true : mutualInfoBits X (YHat true) P = 1 := by
    rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits measurable_fst.aemeasurable
      (hYHat_meas true).aemeasurable]
    have hzero : condEntropyBits X (YHat true) P = 0 := by
      have hid : YHat true = X := rfl
      rw [condEntropyBits_def, hid, show X = id ∘ X from rfl]
      nth_rw 2 [show id ∘ X = X from rfl]
      rw [condEntropyRVReal_comp_self measurable_id measurable_fst.aemeasurable, zero_div]
    have hunif : shannonEntropyBits X P = 1 := by
      rw [shannonEntropyBits_eq_logb_card measurable_fst.aemeasurable, Fintype.card_bool,
        Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
      intro b
      rw [hX_map, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
        PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [hunif, hzero, sub_zero]
  have hfeas_tt : (true, true) ∈ perceptualFeasibleSet d_p X YHat G P 0 := by
    rw [mem_perceptualFeasibleSet_iff, generatedLaw_def]
    change (klDiv (P.map X) (Kernel.id ∘ₘ P.map X)).toReal ≤ 0
    rw [Measure.id_comp, klDiv_self, ENNReal.toReal_zero]
  have hfeas_tf : (true, false) ∈ perceptualFeasibleSet d_p X YHat G P 0 := by
    rw [mem_perceptualFeasibleSet_iff, generatedLaw_def]
    change (klDiv (P.map X) (Kernel.id ∘ₘ P.map (YHat false))).toReal ≤ 0
    rw [Measure.id_comp, hX_map, hYHat_false_map, klDiv_self, ENNReal.toReal_zero]
  have hinfeas_ft : (false, true) ∉ perceptualFeasibleSet d_p X YHat G P 0 := by
    rw [mem_perceptualFeasibleSet_iff, generatedLaw_def]
    change ¬ (klDiv (P.map X) ((Kernel.const Bool μb) ∘ₘ P.map X)).toReal ≤ 0
    have hconst : (Kernel.const Bool μb) ∘ₘ u = μb := by
      change u.bind (fun _ ↦ μb) = μb
      rw [Measure.bind_const, measure_univ, one_smul]
    rw [hX_map, hconst]
    have hμb_pos : ∀ b : Bool, μb {b} ≠ 0 := by
      intro b; cases b <;> simp [μb]
    have hac : u ≪ μb := Measure.AbsolutelyContinuous.mk fun s _ hμbs ↦ by
      have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦
        hμb_pos b (measure_mono_null (Set.singleton_subset_iff.mpr hb) hμbs)
      rw [hs_empty, measure_empty]
    have hne : u ≠ μb := by
      intro heq
      have htrue := congrArg (fun m : Measure Bool ↦ (m {true}).toReal) heq
      simp only [u, μb, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
        PMF.uniformFintype_apply, Fintype.card_bool, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton true), indicator_of_mem,
        mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, indicator_of_notMem,
        Pi.one_apply, mul_one, mul_zero, add_zero] at htrue
      norm_num at htrue
    exact not_le.mpr (ENNReal.toReal_pos (fun h0 ↦ hne (klDiv_eq_zero_iff.mp h0))
      (klDiv_ne_top hac Integrable.of_finite))
  have hopt : IsJSCGCOptimal d_p X YHat G P 0 true true := by
    refine ⟨hfeas_tt, fun _ ϕ _ ↦ ?_⟩
    cases ϕ
    · rw [← ENNReal.toReal_le_toReal (mutualInfoRV_ne_top_of_fintype X (YHat false) P)
          (mutualInfoRV_ne_top_of_fintype X (YHat true) P),
        ← div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
        ← mutualInfoBits_def, ← mutualInfoBits_def, hmi_false, hmi_true]
      norm_num
    · exact le_rfl
  refine ⟨P, X, YHat, G, d_p, inferInstance, hG_markov, hopt,
    (isJSCGCOptimal_iff_isCondEntropyOptimal d_p X YHat G P 0 measurable_fst.aemeasurable
      (fun ϕ ↦ (hYHat_meas ϕ).aemeasurable) true true).mp hopt,
    hfeas_tf, hinfeas_ft, ?_⟩
  rw [hmi_false, hmi_true]; norm_num

end PerceptualOptimization

end Papers.arxiv_2601_12808

end
